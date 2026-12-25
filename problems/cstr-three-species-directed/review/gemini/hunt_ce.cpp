// Independent C++ counterexample hunter for Claims A and C.
// Does NOT import or link anything from src/ or scripts/.
// Reads reaction indices directly from catalog/atomos.json (converted via tiny stdin/file).
//
// Mode:
//   ./hunt_ce atoms_file bist_ids_file num_trials_per_net
//
// 1. Control check for Claim A: detects MS (Two N l) on sample atoms.
// 2. Counterexample hunt for Claim A: generates random atom-free networks (incl. greedy maximal
//    atom-free networks up to 48 reactions!) and searches for (k > 0, l > 0, l != 1) with u,d > 0.
// 3. Control check for Claim C: detects Bistable on sample bistable atoms.
// 4. Counterexample hunt for Claim C: searches ALL 940 non-bistable atoms for (k > 0, l > 0, l != 1)
//    with u, d > 0 and Hurwitz stability at BOTH (1,1,1) and l.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <vector>

struct Cx { int a[3]; };
struct Rx { Cx s, t; int d[3]; };

static std::vector<Cx> CX;
static std::vector<Rx> RX;
static std::vector<std::array<int, 84>> PRX;

static void init_rx() {
    for (int sz = 0; sz <= 2; ++sz)
        for (int a = sz; a >= 0; --a)
            for (int b = sz - a; b >= 0; --b) {
                int c = sz - a - b;
                CX.push_back({{a, b, c}});
            }
    for (auto &s : CX) {
        int ss = s.a[0] + s.a[1] + s.a[2];
        for (auto &t : CX) {
            int st = t.a[0] + t.a[1] + t.a[2];
            if (s.a[0] == t.a[0] && s.a[1] == t.a[1] && s.a[2] == t.a[2]) continue;
            if ((ss == 0 && st == 1) || (ss == 1 && st == 0)) continue;
            RX.push_back({s, t, {t.a[0] - s.a[0], t.a[1] - s.a[1], t.a[2] - s.a[2]}});
        }
    }
    int perm[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    auto find_rx = [](Cx s, Cx t) {
        for (int i = 0; i < 84; ++i)
            if (RX[i].s.a[0]==s.a[0] && RX[i].s.a[1]==s.a[1] && RX[i].s.a[2]==s.a[2] &&
                RX[i].t.a[0]==t.a[0] && RX[i].t.a[1]==t.a[1] && RX[i].t.a[2]==t.a[2])
                return i;
        return -1;
    };
    PRX.resize(6);
    for (int p = 0; p < 6; ++p)
        for (int r = 0; r < 84; ++r) {
            Cx s2 = {{RX[r].s.a[perm[p][0]], RX[r].s.a[perm[p][1]], RX[r].s.a[perm[p][2]]}};
            Cx t2 = {{RX[r].t.a[perm[p][0]], RX[r].t.a[perm[p][1]], RX[r].t.a[perm[p][2]]}};
            PRX[p][r] = find_rx(s2, t2);
        }
}

static inline double mono(const double z[3], const Cx &c) {
    double v = 1.0;
    for (int i = 0; i < 3; ++i)
        for (int k = 0; k < c.a[i]; ++k) v *= z[i];
    return v;
}

static inline double dmono(const double z[3], const Cx &c, int j) {
    int e = c.a[j];
    if (e == 0) return 0.0;
    double v = (double)e;
    for (int i = 0; i < 3; ++i) {
        int ex = c.a[i] - (i == j ? 1 : 0);
        for (int k = 0; k < ex; ++k) v *= z[i];
    }
    return v;
}

static bool hurwitz3(const double J[3][3], double &min_margin) {
    double a1 = -(J[0][0] + J[1][1] + J[2][2]);
    double m01 = J[0][0]*J[1][1] - J[0][1]*J[1][0];
    double m02 = J[0][0]*J[2][2] - J[0][2]*J[2][0];
    double m12 = J[1][1]*J[2][2] - J[1][2]*J[2][1];
    double a2 = m01 + m02 + m12;
    double det = J[0][0]*(J[1][1]*J[2][2] - J[1][2]*J[2][1])
               - J[0][1]*(J[1][0]*J[2][2] - J[1][2]*J[2][0])
               + J[0][2]*(J[1][0]*J[2][1] - J[1][1]*J[2][0]);
    double a3 = -det;
    double rh = a1 * a2 - a3;
    min_margin = std::min({a1, a2, a3, rh});
    return (a1 > 1e-12 && a2 > 1e-12 && a3 > 1e-12 && rh > 1e-12);
}

static bool check_point(const std::vector<int> &net, const double l[3], const double K[],
                        bool need_bist, double &out_margin) {
    double u[3], d[3];
    for (int i = 0; i < 3; ++i) {
        double v = l[i] - 1.0;
        if (std::fabs(v) < 1e-9) return false;
        double sA = 0.0, sB = 0.0;
        for (size_t t = 0; t < net.size(); ++t) {
            int r = net[t];
            double m = mono(l, RX[r].s);
            double kd = K[t] * RX[r].d[i];
            sA += kd * (m - 1.0);
            sB += kd * (m - l[i]);
        }
        d[i] = sA / v;
        u[i] = sB / v;
        if (!(d[i] > 1e-9 && u[i] > 1e-9)) return false;
    }
    if (!need_bist) return true;
    double Jx[3][3] = {}, Jy[3][3] = {};
    double one[3] = {1.0, 1.0, 1.0};
    for (int i = 0; i < 3; ++i) { Jx[i][i] = -d[i]; Jy[i][i] = -d[i]; }
    for (size_t t = 0; t < net.size(); ++t) {
        int r = net[t];
        for (int i = 0; i < 3; ++i) {
            double kd = K[t] * RX[r].d[i];
            if (kd == 0.0) continue;
            for (int j = 0; j < 3; ++j) {
                Jx[i][j] += kd * dmono(one, RX[r].s, j);
                Jy[i][j] += kd * dmono(l, RX[r].s, j);
            }
        }
    }
    double mx = 0.0, my = 0.0;
    if (hurwitz3(Jx, mx) && hurwitz3(Jy, my)) {
        out_margin = std::min(mx, my);
        return true;
    }
    return false;
}

static void print_hit(const char *tag, int id, const std::vector<int> &net,
                      const double l[3], const double K[]) {
    std::cout << "  [" << tag << "] id=" << id << " r=[";
    for (size_t i = 0; i < net.size(); ++i) std::cout << (i?",":"") << net[i];
    std::cout << "] l=(" << l[0] << "," << l[1] << "," << l[2] << ") K=(";
    for (size_t i = 0; i < net.size(); ++i) std::cout << (i?",":"") << K[i];
    std::cout << ")\n";
}

struct Mask128 {
    uint64_t lo = 0, hi = 0;
    void set(int b) { if (b < 64) lo |= (1ULL << b); else hi |= (1ULL << (b - 64)); }
    bool sub(const Mask128 &big) const { return (lo & ~big.lo) == 0 && (hi & ~big.hi) == 0; }
};

int main(int argc, char **argv) {
    init_rx();
    if (argc < 4) {
        std::cerr << "usage: hunt_ce atoms.txt bist_ids.txt trials\n";
        return 2;
    }
    int trials = std::stoi(argv[3]);
    std::vector<std::vector<int>> atoms;
    std::vector<Mask128> atom_masks;
    {
        std::ifstream fin(argv[1]);
        std::string line;
        while (std::getline(fin, line)) {
            if (line.empty()) continue;
            std::istringstream iss(line);
            std::vector<int> net;
            int r;
            while (iss >> r) net.push_back(r);
            atoms.push_back(net);
            for (int p = 0; p < 6; ++p) {
                Mask128 m;
                for (int x : net) m.set(PRX[p][x]);
                atom_masks.push_back(m);
            }
        }
    }
    std::vector<char> is_bist(atoms.size(), 0);
    {
        std::ifstream fin(argv[2]);
        int id;
        while (fin >> id) if (id >= 1 && id <= (int)atoms.size()) is_bist[id - 1] = 1;
    }
    std::mt19937_64 rng(20261225ULL);
    std::uniform_real_distribution<double> ulog(-4.5, 4.5);
    std::uniform_real_distribution<double> uk(-4.5, 4.5);
    auto has_atom = [&](const Mask128 &m) {
        for (const auto &a : atom_masks) if (a.sub(m)) return true;
        return false;
    };

    // 1. Control check for Claim A: first 50 atoms (mix of sizes)
    int ctrlA_hits = 0, ctrlA_n = 0;
    std::vector<int> ctrlA_ids = {1,2,3,13,14,15,23,24,100,113,200,300,400,500,600,700,800,900,1000,1100,1200,1292};
    for (int id : ctrlA_ids) {
        ++ctrlA_n;
        const auto &net = atoms[id - 1];
        std::vector<double> K(net.size());
        double l[3], mar = 0;
        bool found = false;
        for (int t = 0; t < trials; ++t) {
            for (int i = 0; i < 3; ++i) l[i] = std::exp(ulog(rng));
            for (size_t i = 0; i < net.size(); ++i) K[i] = std::exp(uk(rng));
            if (check_point(net, l, K.data(), false, mar)) { found = true; break; }
        }
        if (found) ++ctrlA_hits;
    }
    std::cout << "[CONTROL A] MS detected on " << ctrlA_hits << "/" << ctrlA_n << " atoms (" << trials << " trials each)\n";

    // 2. Counterexample hunt for Claim A: 600 greedy-maximal atom-free networks + 400 random sizes
    int ceA_hits = 0, max_sz = 0, total_nets_A = 0;
    double Kbuf[84];
    for (int s = 0; s < 1000; ++s) {
        std::vector<int> order(84);
        for (int i = 0; i < 84; ++i) order[i] = i;
        std::shuffle(order.begin(), order.end(), rng);
        int target = (s < 600) ? 84 : (2 + (int)(rng() % 30));
        std::vector<int> net;
        Mask128 mk;
        for (int r : order) {
            if ((int)net.size() >= target) break;
            Mask128 m2 = mk; m2.set(r);
            if (!has_atom(m2)) { mk = m2; net.push_back(r); }
        }
        if (net.empty()) continue;
        ++total_nets_A;
        max_sz = std::max(max_sz, (int)net.size());
        double l[3], mar = 0;
        int n_tr = (s < 200) ? trials : (trials / 5 + 1);
        for (int t = 0; t < n_tr; ++t) {
            for (int i = 0; i < 3; ++i) l[i] = std::exp(ulog(rng));
            for (size_t i = 0; i < net.size(); ++i) Kbuf[i] = std::exp(uk(rng));
            if (check_point(net, l, Kbuf, false, mar)) {
                ++ceA_hits;
                print_hit("CE_A!", s, net, l, Kbuf);
                break;
            }
        }
    }
    std::cout << "[HUNT A] Atom-free networks tested: " << total_nets_A << " (max size seen: " << max_sz << "), MS hits: " << ceA_hits << "\n";

    // 3. Control check for Claim C: 30 bistable atoms across sizes
    int ctrlC_hits = 0, ctrlC_n = 0;
    for (int id = 1; id <= (int)atoms.size() && ctrlC_n < 30; ++id) {
        if (!is_bist[id - 1]) continue;
        ++ctrlC_n;
        const auto &net = atoms[id - 1];
        std::vector<double> K(net.size());
        double l[3], mar = 0;
        bool found = false;
        for (int t = 0; t < trials * 2; ++t) {
            for (int i = 0; i < 3; ++i) l[i] = std::exp(ulog(rng));
            for (size_t i = 0; i < net.size(); ++i) K[i] = std::exp(uk(rng));
            if (check_point(net, l, K.data(), true, mar)) { found = true; break; }
        }
        if (found) ++ctrlC_hits;
    }
    std::cout << "[CONTROL C] Bistability detected on " << ctrlC_hits << "/" << ctrlC_n << " bistable atoms (" << trials*2 << " trials each)\n";

    // 4. Counterexample hunt for Claim C: ALL 940 non-bistable atoms
    int ceC_hits = 0, tested_C = 0;
    for (int id = 1; id <= (int)atoms.size(); ++id) {
        if (is_bist[id - 1]) continue;
        ++tested_C;
        const auto &net = atoms[id - 1];
        std::vector<double> K(net.size());
        double l[3], mar = 0;
        for (int t = 0; t < trials; ++t) {
            for (int i = 0; i < 3; ++i) l[i] = std::exp(ulog(rng));
            for (size_t i = 0; i < net.size(); ++i) K[i] = std::exp(uk(rng));
            if (check_point(net, l, K.data(), true, mar)) {
                ++ceC_hits;
                print_hit("CE_C!", id, net, l, K.data());
                break;
            }
        }
    }
    std::cout << "[HUNT C] Non-bistable atoms tested: " << tested_C << " (" << trials << " trials each), Bistable hits: " << ceC_hits << "\n";
    return (ceA_hits > 0 || ceC_hits > 0) ? 1 : 0;
}
