"""Turn a witness catalog file into its nondegenerate version: same witnesses, statement
NondegMultistationary (determinants of the Jacobian checked by the kernel)."""
import re, sys
src, dst = sys.argv[1], sys.argv[2]
s = open(src).read()
s = s.replace("import CSTR.Basic", "import CSTR.Nondeg")
s = re.sub(r"namespace (CSTR\.\w+)", r"namespace \1.Nondeg", s)
s = re.sub(r"end (CSTR\.\w+)", r"end \1.Nondeg", s)
s = s.replace(": Multistationary ", ": NondegMultistationary ")
open(dst, "w").write(s)
