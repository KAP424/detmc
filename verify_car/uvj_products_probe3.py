# Parse the literal diagPL / diagML / pairP0 / pairM0 tables from UVJGramLiterals.lean /
# UVJGramData.lean and compare with the pairCross forms (operator-level exactness).
import re, importlib.util, sys
from fractions import Fraction as F

spec = importlib.util.spec_from_file_location("probe", r"D:\lean\detmc\verify_car\uvj_products_probe.py")
m = importlib.util.module_from_spec(spec); sys.modules["probe"] = m; spec.loader.exec_module(m)
from probe import N, QQ, cadd, cmul, cscale, pairCross, plusLab, minusLab

def parse_matrix_blocks(path, defname, ncases):
    """Return list of ncases real-matrix (16x16 fractions) for `def <defname>`.
    Handles | i => (!![...], !![...]) taking the FIRST !![...] block of each case."""
    src = open(path, encoding="utf-8").read()
    idx = src.index("def %s" % defname)
    endmark = "\ndef "
    nxt = src.find(endmark, idx + 1)
    body = src[idx:nxt if nxt != -1 else len(src)]
    # split on case markers "| n =>"
    parts = re.split(r"\|\s*(\d+)\s*=>", body)
    # parts: [pre, num, chunk, num, chunk, ...]
    cases = {}
    for k in range(1, len(parts) - 1, 2):
        cases[int(parts[k])] = parts[k + 1]
    out = []
    for c in range(ncases):
        chunk = cases.get(c, "")
        # first !![ ... ] block
        mt = re.search(r"!!\[", chunk)
        if mt is None:
            out.append(None); continue
        start = mt.end()
        depth = 1; i = start
        while depth > 0:
            ch = chunk[i]
            if ch == '[': depth += 1
            elif ch == ']': depth -= 1
            i += 1
        block = chunk[start:i-1]
        rows = [r.strip() for r in block.split(';') if r.strip()]
        mat = []
        for row in rows:
            entries = []
            # tokens like 0, -1, (1/4), -2/11, (3/11)
            for tok in re.findall(r"\(?-?\d+\s*/\s*\d+\)?|-?\d+", row.replace(' ', '')):
                tok = tok.strip('()')
                if '/' in tok:
                    a, b = tok.split('/')
                    entries.append(F(int(a), int(b)))
                else:
                    entries.append(F(int(tok)))
            mat.append(entries)
        out.append(mat)
    return out

diagPL = parse_matrix_blocks(r"D:\lean\detmc\Detmc\UVJGramLiterals.lean", "diagPL", 6)
diagML = parse_matrix_blocks(r"D:\lean\detmc\Detmc\UVJGramLiterals.lean", "diagML", 10)

src_data = open(r"D:\lean\detmc\Detmc\UVJGramData.lean", encoding="utf-8").read()

def parse_pair_tables(path, defname, ncases):
    src = open(path, encoding="utf-8").read()
    idx = src.index("def %s" % defname)
    nxt = src.find("\ndef ", idx + 1)
    body = src[idx:nxt if nxt != -1 else len(src)]
    parts = re.split(r"\|\s*(\d+)\s*,\s*(\d+)\s*=>", body)
    cases = {}
    for k in range(1, len(parts) - 2, 3):
        cases[(int(parts[k]), int(parts[k+1]))] = parts[k + 2]
    out = {}
    for key, chunk in cases.items():
        mt = re.search(r"!!\[", chunk)
        if mt is None:
            out[key] = None; continue
        start = mt.end()
        depth = 1; i = start
        while depth > 0:
            ch = chunk[i]
            if ch == '[': depth += 1
            elif ch == ']': depth -= 1
            i += 1
        block = chunk[start:i-1]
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
        out[key] = mat
    return out

pairP0 = parse_pair_tables(r"D:\lean\detmc\Detmc\UVJGramData.lean", "pairP0", 15)
pairM0 = parse_pair_tables(r"D:\lean\detmc\Detmc\UVJGramData.lean", "pairM0", 45)

print("parsed:", len(diagPL), len(diagML), len(pairP0), len(pairM0))
print("diagPL[0] row1:", diagPL[0][1][:6] if diagPL[0] else None)

def cmpeq(A, B):
    return all(A[i][j] == B[i][j] for i in range(N) for j in range(N))

def dense(A):
    Ar = A[0]
    Ai = A[1] if A[1] is not None else [[F(0)]*N for _ in range(N)]
    return [[Ar[i][j] for j in range(N)] for i in range(N)], [[Ai[i][j] for j in range(N)] for i in range(N)]

okP = okM = okP0 = okM0 = True
for i in range(6):
    lhs = diagPL[i]
    rhsR, rhsI = dense(cscale(F(-1, 2), pairCross(plusLab[i], plusLab[i])))
    if lhs is None or not cmpeq(lhs, rhsR) or any(v != 0 for row in rhsI for v in row):
        okP = False
        print("diagPL mismatch", i, [(r, c, str(lhs[r][c]), str(rhsR[r][c])) for r in range(N) for c in range(N) if lhs[r][c] != rhsR[r][c]][:8])
for j in range(10):
    lhs = diagML[j]
    rhsR, rhsI = dense(cscale(F(1, 2), pairCross(minusLab[j], minusLab[j])))
    if lhs is None or not cmpeq(lhs, rhsR) or any(v != 0 for row in rhsI for v in row):
        okM = False
        print("diagML mismatch", j, [(r, c, str(lhs[r][c]), str(rhsR[r][c])) for r in range(N) for c in range(N) if lhs[r][c] != rhsR[r][c]][:8])
for (a, b), lhs in sorted(pairP0.items()):
    rhsR, rhsI = dense(pairCross(plusLab[a], plusLab[b]))
    if lhs is None or not cmpeq(lhs, rhsR) or any(v != 0 for row in rhsI for v in row):
        okP0 = False
        print("pairP0 mismatch", a, b, [(r, c, str(lhs[r][c]), str(rhsR[r][c])) for r in range(N) for c in range(N) if lhs[r][c] != rhsR[r][c]][:8])
for (a, b), lhs in sorted(pairM0.items()):
    rhsR, rhsI = dense(pairCross(minusLab[a], minusLab[b]))
    if lhs is None or not cmpeq(lhs, rhsR) or any(v != 0 for row in rhsI for v in row):
        okM0 = False
        print("pairM0 mismatch", a, b, [(r, c, str(lhs[r][c]), str(rhsR[r][c])) for r in range(N) for c in range(N) if lhs[r][c] != rhsR[r][c]][:8])
print("diagPL exact:", okP, " diagML exact:", okM, " pairP0 exact:", okP0, " pairM0 exact:", okM0)
