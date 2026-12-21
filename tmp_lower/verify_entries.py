"""Verify the entry facts needed for the minimal no-shift counterexample and
the realness of the diag/target tables (for the main identity transport)."""
import sys, os
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.uvj_psd import (PLUS0, MINUS0, pair_op, ip)
from experiments.uvj_gram import D_OP, M_OP, SS, N_OP

N = 16
diagPL = [pair_op(j, j, -1) for j in PLUS0]
diagML = [pair_op(j, j, +1) for j in MINUS0]
tgtL = [N_OP, D_OP, M_OP, SS[0], SS[1], SS[2]]

print("(15,15) entries (real part):")
print("diagPL:", [str(diagPL[i][0][15][15]) for i in range(6)])
print("diagML:", [str(diagML[j][0][15][15]) for j in range(10)])
print("tgtL :", [str(tgtL[b][0][15][15]) for b in range(6)])
pp = [[pair_op(PLUS0[i], PLUS0[j], -1) if i < j else None for j in range(6)] for i in range(6)]
mm = [[pair_op(MINUS0[i], MINUS0[j], +1) if i < j else None for j in range(10)] for i in range(10)]
okp = all(pp[i][j] is None or (pp[i][j][0][15][15] == 0 and pp[i][j][1][15][15] == 0)
          for i in range(6) for j in range(6))
okm = all(mm[i][j] is None or (mm[i][j][0][15][15] == 0 and mm[i][j][1][15][15] == 0)
          for i in range(10) for j in range(10))
print("pairP (15,15) all zero:", okp)
print("pairM (15,15) all zero:", okm)

print("imaginary parts of diag/target tables all zero:")
print("diagPL:", all(diagPL[i][1][r][c] == 0 for i in range(6) for r in range(N) for c in range(N)))
print("diagML:", all(diagML[j][1][r][c] == 0 for j in range(10) for r in range(N) for c in range(N)))
print("tgtL  :", all(tgtL[b][1][r][c] == 0 for b in range(6) for r in range(N) for c in range(N)))

# also: (i,i)-diagonal of pair tables is zero (for the diagonal-G reduction)
okpd = all(pair_op(PLUS0[i], PLUS0[i], -1)[0][r][c] == 0 and pair_op(PLUS0[i], PLUS0[i], -1)[1][r][c] == 0
           for i in range(6) for r in range(N) for c in range(N))
okmd = all(pair_op(MINUS0[i], MINUS0[i], +1)[0][r][c] == 0 and pair_op(MINUS0[i], MINUS0[i], +1)[1][r][c] == 0
           for i in range(10) for r in range(N) for c in range(N))
print("pairP self (i,i) matrices zero:", okpd)
print("pairM self (i,i) matrices zero:", okmd)
