// Independent counterexample hunter for 4-reaction networks declared "not bistable".
// Searches for two distinct positive steady states x=(1,1,1), y=l>0 with k,u,d>0
// and det(J(x)-D) < 0 AND det(J(y)-D) < 0 (strictly weaker than bistability, and
// exactly what cones, polynomial, and midpoint certificates claim is impossible!).
// Also runs a positive control on known bistable networks to report detector sensitivity.
//
// Input text file format (one network per line):
//   tag id r0 r1 r2 r3
// Usage: ./hunt_ce4 <input.txt> <restarts_per_net> <seed>
#include <array>
#include <cmath>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <vector>

struct Rx {
    std::array<int, 3> a, d;
};

static std::vector<Rx> RX;

static void init_rx() {
    std::vector<std::array<int, 3>> cx = {
        {0,0,0},{1,0,0},{0,1,0},{0,0,1},
        {2,0,0},{1,1,0},{1,0,1},{0,2,0},{0,1,1},{0,0,2}
    };
    for (auto& a : cx) {
        for (auto& b : cx) {
            if (a == b) continue;
            int sa = a[0]+a[1]+a[2], sb = b[0]+b[1]+b[2];
            if ((sa == 0 && sb == 1) || (sa == 1 && sb == 0)) continue;
            RX.push_back({a, {b[0]-a[0], b[1]-a[1], b[2]-a[2]}});
        }
    }
}

static inline double det3(const double J[3][3]) {
    return J[0][0]*(J[1][1]*J[2][2]-J[1][2]*J[2][1])
         - J[0][1]*(J[1][0]*J[2][2]-J[1][2]*J[2][0])
         + J[0][2]*(J[1][0]*J[2][1]-J[1][1]*J[2][0]);
}

static inline double mono(const std::array<int, 3>& a, const double z[3]) {
    double v = 1.0;
    for (int i = 0; i < 3; i++) {
        if (a[i] == 1) v *= z[i];
        else if (a[i] == 2) v *= z[i] * z[i];
    }
    return v;
}

static double eval_net(const std::array<int, 4>& net, const double p[7],
                       double& d0_out, double& d1_out, bool& feasible) {
    double l[3] = {std::exp(p[0]), std::exp(p[1]), std::exp(p[2])};
    double k[4] = {std::exp(p[3]), std::exp(p[4]), std::exp(p[5]), std::exp(p[6])};
    double u[3], d[3];
    double pen = 0.0;
    feasible = true;
    for (int i = 0; i < 3; i++) {
        double w = l[i] - 1.0;
        if (std::fabs(w) < 1e-6) return -1e9;
        double f1 = 0.0, f2 = 0.0;
        double scale = 1e-30;
        for (int t = 0; t < 4; t++) {
            int di = RX[net[t]].d[i];
            if (!di) continue;
            double m = mono(RX[net[t]].a, l);
            f1 += k[t] * di;
            f2 += k[t] * di * m;
            scale += std::fabs(k[t] * di) * (1.0 + m);
        }
        d[i] = (f2 - f1) / w;
        u[i] = d[i] - f1;
        if (d[i] <= 0.0) { feasible = false; pen = std::min(pen, d[i] / (scale / std::fabs(w))); }
        if (u[i] <= 0.0) { feasible = false; pen = std::min(pen, u[i] / (scale / std::fabs(w) + scale)); }
    }
    if (!feasible) return pen - 1.0;

    double z1[3] = {1.0, 1.0, 1.0};
    double J1[3][3] = {}, J2[3][3] = {};
    for (int i = 0; i < 3; i++) { J1[i][i] = -d[i]; J2[i][i] = -d[i]; }
    for (int t = 0; t < 4; t++) {
        const auto& r = RX[net[t]];
        for (int j = 0; j < 3; j++) {
            if (!r.a[j]) continue;
            std::array<int, 3> ex = r.a;
            ex[j]--;
            double dr1 = k[t] * r.a[j] * mono(ex, z1);
            double dr2 = k[t] * r.a[j] * mono(ex, l);
            for (int i = 0; i < 3; i++) {
                if (r.d[i]) {
                    J1[i][j] += r.d[i] * dr1;
                    J2[i][j] += r.d[i] * dr2;
                }
            }
        }
    }
    d0_out = det3(J1);
    d1_out = det3(J2);
    // Normalize determinants by scale^3 so objective is scale-invariant
    auto norm_det = [](const double J[3][3], double dt) {
        double s = 0.0;
        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) s = std::max(s, std::fabs(J[i][j]));
        s = std::max(s, 1e-12);
        return -dt / (s * s * s);
    };
    return std::min(norm_det(J1, d0_out), norm_det(J2, d1_out));
}

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "usage: hunt_ce4 <input.txt> <restarts> <seed>\n";
        return 1;
    }
    init_rx();
    std::ifstream in(argv[1]);
    int restarts = std::atoi(argv[2]);
    uint64_t seed = std::stoull(argv[3]);
    std::mt19937_64 rng(seed);
    std::normal_distribution<double> N01(0.0, 1.0);

    std::map<std::string, int> total_by_tag, hit_by_tag;
    int total = 0, hits_neg = 0;
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        std::string tag;
        int id;
        std::array<int, 4> net;
        iss >> tag >> id >> net[0] >> net[1] >> net[2] >> net[3];
        total++;
        total_by_tag[tag]++;
        double best = -1e9;
        double best_p[7] = {};
        double best_d0 = 0, best_d1 = 0;
        bool found = false;

        for (int r = 0; r < restarts; r++) {
            double sd = (r % 3 == 0) ? 1.5 : ((r % 3 == 1) ? 3.0 : 5.0);
            double p[7];
            for (int i = 0; i < 7; i++) p[i] = sd * N01(rng);
            double d0 = 0, d1 = 0; bool feas = false;
            double sc = eval_net(net, p, d0, d1, feas);
            if (sc <= -0.9 && r % 2 == 0) continue; // skip deeply infeasible quick starts
            // Simple pattern/coordinate-random local search (60 steps)
            double step = 0.6;
            for (int it = 0; it < 60 && sc <= 0.0; it++) {
                double q[7];
                for (int i = 0; i < 7; i++) q[i] = p[i] + step * N01(rng);
                double qd0 = 0, qd1 = 0; bool qfeas = false;
                double qsc = eval_net(net, q, qd0, qd1, qfeas);
                if (qsc > sc) {
                    sc = qsc; d0 = qd0; d1 = qd1; feas = qfeas;
                    for (int i = 0; i < 7; i++) p[i] = q[i];
                } else {
                    step *= 0.96;
                }
            }
            if (sc > best) {
                best = sc; best_d0 = d0; best_d1 = d1;
                for (int i = 0; i < 7; i++) best_p[i] = p[i];
            }
            if (feas && d0 < -1e-12 && d1 < -1e-12 && sc > 1e-9) {
                found = true;
                break;
            }
        }
        if (found) {
            hit_by_tag[tag]++;
            hits_neg++;
            if (tag != "ctrl_bist") {
                std::cout << "CANDIDATE! tag=" << tag << " id=" << id
                          << " net=[" << net[0] << "," << net[1] << "," << net[2] << "," << net[3] << "]"
                          << " det1=" << best_d0 << " det2=" << best_d1
                          << " p=[";
                for (int i = 0; i < 7; i++) std::cout << best_p[i] << (i < 6 ? "," : "");
                std::cout << "]\n";
            }
        }
    }
    std::cout << "BALANCE hunt_ce4: entran=" << total << " | hits_neg=" << hits_neg << "\n";
    for (auto& kv : total_by_tag) {
        std::cout << "  tag=" << kv.first << ": tested=" << kv.second << " | hits_neg=" << hit_by_tag[kv.first] << "\n";
    }
    return 0;
}
