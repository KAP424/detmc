"""Exact finite certificates for the one-rung UVJ Gram cone.

Third-stage question: let G_+ >= 0 and G_- >= 0 be arbitrary real symmetric
Gram matrices on the even/odd Pauli-bilinear channels of one Kramers class.
Does the projected one-rung target always lie in the ray cone of
UVJRayCone.lean?  For one rung and number-preserving bilinears the answer is
yes; this module writes the exact rational certificates.

Conventions match experiments/uvj_gram.py:
  * BASIS4 index = 4*a+b is tau_a (x) sigma_b, a,b in 0..3;
  * a Pauli bilinear Q_M is the 16-state lifting of M;
  * class 0 has R_0 = X (x) iY, parity sectors
        V_+ = {I0,X0,Y0,ZX,ZY,ZZ}
        V_- = {IX,IY,IZ,XX,XY,XZ,YX,YY,YZ,Z0};
  * the channel operator is
        - sum_{i,j in V+} Gp[i,j] Q_i Q_j
        + sum_{i,j in V-} Gm[i,j] Q_i Q_j.

Four Kramers classes differ by a permutation pi_c of the 16 Pauli labels
(preserving V+/V-), and J is read after the diagonal sign change
J'_k = d_{c,k} J_k, d_c = (1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1).

Output: experiments/uvj_psd_cert.json
All arithmetic in the certificate is exact (fractions.Fraction).
"""

from __future__ import annotations

import json
import os
import sys
from fractions import Fraction as F
from typing import Dict, List, Sequence, Tuple

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.uvj_gram import (  # noqa: E402
    BASIS4,
    D_OP,
    M_OP,
    N_OP,
    SS,
    TAU,
    lift,
    padd,
    pmul,
    preal,
    s0,
    sx,
    sy,
    sz,
)

TARGETS = [N_OP, D_OP, M_OP, SS[0], SS[1], SS[2]]
TARGET_NAMES = ["N", "D", "M", "SSx", "SSy", "SSz"]
N = 16

PLUS0 = [0, 4, 8, 13, 14, 15]
MINUS0 = [1, 2, 3, 5, 6, 7, 9, 10, 11, 12]
PLUS_NAMES = ["I0", "X0", "Y0", "ZX", "ZY", "ZZ"]
MINUS_NAMES = ["IX", "IY", "IZ", "XX", "XY", "XZ", "YX", "YY", "YZ", "Z0"]

# d_c as in RungSymmetry.lean: class 0,1,2,3.
D_SIGNS = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]

# Pauli permutations pi_c: class-0 label -> class-c label.  These are *not*
# induced by a Clifford automorphism; they are the unique (modulo duplicated
# diagonal vectors) relabellings that match the target projections.
LABEL_PERM = {
    0: [
        "t0s0", "txs0", "tys0", "tzsx", "tzsy", "tzsz",
        "t0sx", "t0sy", "t0sz", "txsx", "txsy", "txsz",
        "tysx", "tysy", "tysz", "tzs0",
    ],
    1: [
        "t0s0", "txsx", "tysx", "tzsx", "t0sy", "t0sz",
        "t0sx", "tzsy", "tzsz", "txs0", "txsz", "txsy",
        "tys0", "tysz", "tysy", "tzs0",
    ],
    2: [
        "t0s0", "txsy", "tysy", "t0sx", "tzsy", "t0sz",
        "tzsx", "t0sy", "tzsz", "txsz", "txs0", "txsx",
        "tysz", "tys0", "tysx", "tzs0",
    ],
    3: [
        "t0s0", "txsz", "tysz", "t0sx", "t0sy", "tzsz",
        "tzsx", "tzsy", "t0sz", "txsy", "txsx", "txs0",
        "tysy", "tysx", "tys0", "tzs0",
    ],
}


def _idx(label: str) -> int:
    """'tza sxb' style Pauli label -> BASIS4 index."""
    a = "0xyz".index(label[1])
    b = "0xyz".index(label[3])
    return 4 * a + b


PAULI_PERM = {
    c: {_idx(LABEL_PERM[0][i]): _idx(LABEL_PERM[c][i]) for i in range(16)}
    for c in range(4)
}

# Parity sectors for classes 1..3, transported from class 0 by pi_c.
PLUS = {
    c: [PAULI_PERM[c][j] for j in PLUS0]
    for c in range(1, 4)
}
PLUS[0] = PLUS0[:]
MINUS = {
    c: [PAULI_PERM[c][j] for j in MINUS0]
    for c in range(1, 4)
}
MINUS[0] = MINUS0[:]


def ip(A, B) -> F:
    """Real Frobenius inner product Re Tr(A^dagger B)."""
    ar, ai = A
    br, bi = B
    return sum(
        ar[i][j] * br[i][j] + ai[i][j] * bi[i][j]
        for i in range(N)
        for j in range(N)
    )


def mat_inv(A: Sequence[Sequence[F]]) -> List[List[F]]:
    n = len(A)
    W = [list(row) + [F(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if W[r][c] != 0)
        W[c], W[p] = W[p], W[c]
        q = W[c][c]
        W[c] = [x / q for x in W[c]]
        for r in range(n):
            if r != c and W[r][c] != 0:
                f = W[r][c]
                W[r] = [W[r][k] - f * W[c][k] for k in range(2 * n)]
    return [row[n:] for row in W]


def mat_vec(A: Sequence[Sequence[F]], v: Sequence[F]) -> List[F]:
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def label_name(j: int) -> str:
    a, b = divmod(j, 4)
    return "t" + "0xyz"[a] + "s" + "0xyz"[b]


def sector_names(c: int) -> Tuple[List[str], List[str]]:
    return (
        [label_name(j) for j in PLUS[c]],
        [label_name(j) for j in MINUS[c]],
    )


def pair_op(j: int, k: int, sign: int):
    """Q_j Q_k symmetrized for j<k, with sign (-1 on V+, +1 on V-)."""
    Qj = lift(BASIS4[j])
    Qk = lift(BASIS4[k])
    if j == k:
        op = pmul(Qj, Qj)
    else:
        op = padd(pmul(Qj, Qk), pmul(Qk, Qj))
    return ([[sign * x for x in row] for row in op[0]],
            [[sign * x for x in row] for row in op[1]])


def gram_variables(c: int):
    """List of (sector, i, j, diag?, signed pair operator, name)."""
    out = []
    for S, sign, names, sec in (
        (PLUS[c], -1, sector_names(c)[0], "p"),
        (MINUS[c], +1, sector_names(c)[1], "m"),
    ):
        for ia in range(len(S)):
            for ib in range(ia, len(S)):
                j, k = S[ia], S[ib]
                out.append((sec, ia, ib, ia == ib, pair_op(j, k, sign),
                            f"{sec}:{names[ia]},{names[ib]}"))
    return out


FACET_NAMES = [
    "Jx-4V", "Jy-4V", "Jz-4V",
    "Jx+Jy", "Jx+Jz", "Jy+Jz",
    "s-4V+4U", "s-4V-4U",
    "s-12V+4U", "s-12V-4U",
    "s+2J1-4V+4U", "s+2J1-4V-4U",
    "s+2J2-4V+4U", "s+2J2-4V-4U",
    "s+2J3-4V+4U", "s+2J3-4V-4U",
]


def facet_vectors() -> List[List[int]]:
    """a = [aN,aU,aV,aJx,aJy,aJz] for the 16 RayCond inequalities."""
    fs = [
        [0, 0, -4, 1, 0, 0], [0, 0, -4, 0, 1, 0], [0, 0, -4, 0, 0, 1],
        [0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 1],
        [0, 4, -4, 1, 1, 1], [0, -4, -4, 1, 1, 1],
        [0, 4, -12, 1, 1, 1], [0, -4, -12, 1, 1, 1],
    ]
    for i in range(3):
        for s in (1, -1):
            a = [0, 4 * s, -4, 1, 1, 1]
            a[3 + i] += 2
            fs.append(a)
    return fs


def frac_list(v: Sequence[F]) -> List[str]:
    return [str(x) for x in v]


def main() -> None:
    gram = [[ip(TARGETS[a], TARGETS[b]) for b in range(6)] for a in range(6)]
    inv_gram = mat_inv(gram)

    # --- class-0 76 variables: target coordinates and 76x6 table ---
    vars0 = gram_variables(0)
    tb = []
    diag_entries = []
    for sec, ia, ib, isdiag, op, name in vars0:
        bvec = [ip(TARGETS[a], op) for a in range(6)]
        coord = mat_vec(inv_gram, bvec)
        tb.append(coord)
        if isdiag:
            diag_entries.append({"name": name, "coords": frac_list(coord)})

    # --- 16 facet functional weight matrices on the 76 variables ---
    facets0 = []
    for fname, av in zip(FACET_NAMES, facet_vectors()):
        coeffs = [sum(av[k] * coord[k] for k in range(6)) for coord in tb]
        full = frac_list(coeffs)
        diag_w = [coeffs[i] for i, v in enumerate(vars0) if v[3]]
        off_nonzero = [
            i for i, v in enumerate(vars0) if not v[3] and coeffs[i] != 0
        ]
        facets0.append({
            "name": fname,
            "a": av,
            "weights_full": full,
            "diag_weights": frac_list(diag_w),
            "diag_entries": [v[5] for v in vars0 if v[3]],
            "offdiag_nonzero_indices": off_nonzero,
        })

    # --- class c: 76 target coords in *original* J coordinates, diag vectors,
    #     facet weights for the functional a_f(D_c J), and projection check ---
    class_data = []
    for c in range(4):
        vars_c = gram_variables(c)
        tb_c = []
        diag_c = []
        for sec, ia, ib, isdiag, op, name in vars_c:
            bvec = [ip(TARGETS[a], op) for a in range(6)]
            coord = mat_vec(inv_gram, bvec)
            tb_c.append(coord)
            if isdiag:
                diag_c.append({"name": name, "coords": frac_list(coord)})
        # facet weights for a_f on J' = d_c J
        facets_c = []
        for fname, av in zip(FACET_NAMES, facet_vectors()):
            av2 = list(av)
            for k in range(3):
                av2[3 + k] *= D_SIGNS[c][k]
            coeffs = [sum(av2[k] * coord[k] for k in range(6)) for coord in tb_c]
            facets_c.append({
                "name": fname,
                "a_on_J": av2,
                "weights_full": frac_list(coeffs),
                "diag_weights": frac_list(
                    [coeffs[i] for i, v in enumerate(vars_c) if v[3]]
                ),
                "offdiag_nonzero_indices": [
                    i for i, v in enumerate(vars_c)
                    if not v[3] and coeffs[i] != 0
                ],
            })
        # projection isomorphism: for every pair (including off-diagonal),
        # inner products with targets transform by d_a:
        #   <T_a, pair_c(pi_c i, pi_c j)> = d_a <T_a, pair_0(i,j)>.
        # Equivalently c_c = D_c c_0 after the same permutation.
        iso = True
        d_a = [1, 1, 1, D_SIGNS[c][0], D_SIGNS[c][1], D_SIGNS[c][2]]
        for (sec0, ia, ib, isdiag, op0, name0), row0 in zip(vars0, tb):
            j, k = PAULI_PERM[c][PLUS0[ia] if sec0 == "p" else MINUS0[ia]], \
                   PAULI_PERM[c][PLUS0[ib] if sec0 == "p" else MINUS0[ib]]
            sign = -1 if sec0 == "p" else 1
            opc = pair_op(j, k, sign)
            for a in range(6):
                if ip(TARGETS[a], opc) != d_a[a] * ip(TARGETS[a], op0):
                    iso = False
                    break
            if not iso:
                break
        class_data.append({
            "class": c,
            "d": D_SIGNS[c],
            "plus": [label_name(j) for j in PLUS[c]],
            "minus": [label_name(j) for j in MINUS[c]],
            "perm": [PAULI_PERM[c][j] for j in range(16)],
            "diag_targets": diag_c,
            "facets": facets_c,
            "projection_isomorphism": iso,
            "tb": [frac_list(row) for row in tb_c],
        })

    # --- four uniform package identities for every class ---
    # Q(pi_c(I sigma_k))^2 = N - 2D + 8 d_k SS_k
    # Q(pi_c(Z sigma_k))^2 = N - 2D - 8 d_k SS_k
    # Q(pi_c(X0))^2 + Q(pi_c(Y0))^2 = 2N - 2M - 8 sum d_j SS_j
    # Q(pi_c(X sigma_k))^2 + Q(pi_c(Y sigma_k))^2
    #   = 2N - 2M + 8 sum d_j SS_j - 16 d_k SS_k
    def lincomb(coeffs: Sequence[F]):
        out = [[[F(0)] * N for _ in range(N)], [[F(0)] * N for _ in range(N)]]
        for co, T in zip(coeffs, TARGETS):
            out[0] = [[out[0][i][j] + co * T[0][i][j] for j in range(N)]
                      for i in range(N)]
            out[1] = [[out[1][i][j] + co * T[1][i][j] for j in range(N)]
                      for i in range(N)]
        return out

    def eqop(A, B):
        return all(A[0][i][j] == B[0][i][j] and A[1][i][j] == B[1][i][j]
                   for i in range(N) for j in range(N))

    package_checks = []
    for c in range(4):
        d = D_SIGNS[c]
        for k in range(3):
            a_rhs = [F(1), F(-2), F(0), 8 * d[k] if k == 0 else F(0),
                     8 * d[k] if k == 1 else F(0), 8 * d[k] if k == 2 else F(0)]
            b_rhs = [F(1), F(-2), F(0), -8 * d[k] if k == 0 else F(0),
                     -8 * d[k] if k == 1 else F(0), -8 * d[k] if k == 2 else F(0)]
            h_rhs = [F(2), F(0), F(-2)] + [-8 * d[j] for j in range(3)]
            r_rhs = [F(2), F(0), F(-2)] + [8 * d[j] - (16 * d[k] if j == k else 0)
                                           for j in range(3)]
            # sign does not matter for a single square; use the + operator
            Aop = pair_op(PAULI_PERM[c][1 + k], PAULI_PERM[c][1 + k], 1)
            Bop = pair_op(PAULI_PERM[c][13 + k], PAULI_PERM[c][13 + k], 1)
            hop = [[[F(0)] * N for _ in range(N)], [[F(0)] * N for _ in range(N)]]
            for j in (PAULI_PERM[c][4], PAULI_PERM[c][8]):
                O = pair_op(j, j, 1)
                hop[0] = [[hop[0][i][l] + O[0][i][l] for l in range(N)]
                          for i in range(N)]
                hop[1] = [[hop[1][i][l] + O[1][i][l] for l in range(N)]
                          for i in range(N)]
            rop = [[[F(0)] * N for _ in range(N)], [[F(0)] * N for _ in range(N)]]
            for j in (PAULI_PERM[c][5 + k], PAULI_PERM[c][9 + k]):
                O = pair_op(j, j, 1)
                rop[0] = [[rop[0][i][l] + O[0][i][l] for l in range(N)]
                          for i in range(N)]
                rop[1] = [[rop[1][i][l] + O[1][i][l] for l in range(N)]
                          for i in range(N)]
            package_checks.append({
                "class": c, "k": k,
                "A": eqop(Aop, lincomb(a_rhs)),
                "B": eqop(Bop, lincomb(b_rhs)),
                "h": eqop(hop, lincomb(h_rhs)),
                "r": eqop(rop, lincomb(r_rhs)),
            })

    cert = {
        "format": "uvj-psd-cert-1",
        "target_order": TARGET_NAMES,
        "target_gram": [[str(x) for x in row] for row in gram],
        "target_gram_inverse": [[str(x) for x in row] for row in inv_gram],
        "class0": {
            "plus": PLUS_NAMES, "minus": MINUS_NAMES,
            "diag_targets": diag_entries,
            "tb": [frac_list(row) for row in tb],
            "facets": facets0,
        },
        "classes": class_data,
        "package_identities": package_checks,
        "all_package_identities": all(
            q["A"] and q["B"] and q["h"] and q["r"] for q in package_checks
        ),
        "all_projection_isomorphisms": all(
            cd["projection_isomorphism"] for cd in class_data
        ),
        "all_facet_weights_nonnegative": all(
            all(F(x) >= 0 for x in f["diag_weights"])
            and not f["offdiag_nonzero_indices"]
            for cd in [{"facets": facets0}] + class_data for f in cd["facets"]
        ),
    }

    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "uvj_psd_cert.json")
    with open(out, "w", encoding="utf-8") as fh:
        json.dump(cert, fh, indent=1, ensure_ascii=False)
    print(f"wrote {out}")
    print("diag entries:", len(diag_entries), "facets:", len(facets0))
    print("all projection isomorphisms:", cert["all_projection_isomorphisms"])
    print("all package identities:", cert["all_package_identities"])
    print("all facet weights nonnegative:",
          cert["all_facet_weights_nonnegative"])


if __name__ == "__main__":
    main()
