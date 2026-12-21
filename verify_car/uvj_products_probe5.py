# Full (real+imag) uniform-scaling check: parse BOTH !![..] blocks per case.
import re, importlib.util, sys
from fractions import Fraction as F

src = open(r"D:\lean\detmc\verify_car\uvj_products_probe3.py", encoding="utf-8").read()
src = src.split('print("diagPL exact')[0]
g = {}
exec(src, g)
pairCross, plusLab, minusLab, N, cscale = g["pairCross"], g["plusLab"], g["minusLab"], g["N"], g["cscale"]
parse_matrix_blocks = g["parse_matrix_blocks"]

def parse_pair_full(path, defname):
    s = open(path, encoding="utf-8").read()
    idx = s.index("def %s" % defname)
    nxt = s.find("\ndef ", idx + 1)
    body = s[idx:nxt if nxt != -1 else len(s)]
    parts = re.split(r"\|\s*(\d+)\s*,\s*(\d+)\s*=>", body)
    cases = {}
    for k in range(1, len(parts) - 2, 3):
        cases[(int(parts[k]), int(parts[k + 1]))] = parts[k + 2]
    out = {}
    for key, chunk in cases.items():
        blocks = []
        for mt in re.finditer(r"!!\[", chunk):
            start = mt.end()
            depth = 1; i = start
            while depth > 0:
                ch = chunk[i]
                if ch == '[': depth += 1
                elif ch == ']': depth -= 1
                i += 1
            block = chunk[start:i - 1]
            rows = [r.strip() for r in block.split(';') if r.strip()]
            mat = []
            for row in rows:
                entries = []
                for tok in re.findall(r"\(?-?\d+\s*/\s*\d+\)?|-?\d+", row.replace(' ', '')):
                    tok = tok.strip('()')
                    if '/' in tok:
                        a, b = tok.split('/')
                        entries.append(F(int(a), int(b)))
                    else:
                        entries.append(F(int(tok)))
                mat.append(entries)
            blocks.append(mat)
        out[key] = blocks
    return out

def dense_full(A):
    Ar = A[0] if A[0] is not None else [[F(0)] * N for _ in range(N)]
    Ai = A[1] if A[1] is not None else [[F(0)] * N for _ in range(N)]
    return Ar, Ai

def cmpeq(A, B):
    return all(A[i][j] == B[i][j] for i in range(N) for j in range(N))

pairP0 = parse_pair_full(r"D:\lean\detmc\Detmc\UVJGramData.lean", "pairP0")
pairM0 = parse_pair_full(r"D:\lean\detmc\Detmc\UVJGramData.lean", "pairM0")
print("pairP0 cases:", len(pairP0), " pairM0:", len(pairM0))
bad = 0
for (a, b), blocks in sorted(pairP0.items()):
    reR, imR = dense_full(cscale(F(-1, 2), pairCross(plusLab[a], plusLab[b])))
    reL = blocks[0]
    imL = blocks[1] if len(blocks) > 1 else [[F(0)] * N for _ in range(N)]
    if not cmpeq(reL, reR) or not cmpeq(imL, imR):
        bad += 1
        print("pairP0 FAIL", a, b, "nblocks", len(blocks))
for (a, b), blocks in sorted(pairM0.items()):
    reR, imR = dense_full(cscale(F(1, 2), pairCross(minusLab[a], minusLab[b])))
    reL = blocks[0]
    imL = blocks[1] if len(blocks) > 1 else [[F(0)] * N for _ in range(N)]
    if not cmpeq(reL, reR) or not cmpeq(imL, imR):
        bad += 1
        print("pairM0 FAIL", a, b, "nblocks", len(blocks))
print("uniform FULL failures:", bad)
