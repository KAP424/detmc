import Detmc.UVJGramUpper

open DQMC.UVJGram
open scoped BigOperators

-- Exactness probe: are the literal class-0 tables exactly the pairCross forms?
#eval (diagPL 0 == cmatScale (-1/2) (pairCross (plusLab 0) (plusLab 0)),
       diagPL 1 == cmatScale (-1/2) (pairCross (plusLab 1) (plusLab 1)),
       diagPL 2 == cmatScale (-1/2) (pairCross (plusLab 2) (plusLab 2)),
       diagPL 3 == cmatScale (-1/2) (pairCross (plusLab 3) (plusLab 3)),
       diagPL 4 == cmatScale (-1/2) (pairCross (plusLab 4) (plusLab 4)),
       diagPL 5 == cmatScale (-1/2) (pairCross (plusLab 5) (plusLab 5)))
#eval (diagML 0 == cmatScale (1/2) (pairCross (minusLab 0) (minusLab 0)),
       diagML 1 == cmatScale (1/2) (pairCross (minusLab 1) (minusLab 1)),
       diagML 2 == cmatScale (1/2) (pairCross (minusLab 2) (minusLab 2)),
       diagML 3 == cmatScale (1/2) (pairCross (minusLab 3) (minusLab 3)),
       diagML 4 == cmatScale (1/2) (pairCross (minusLab 4) (minusLab 4)),
       diagML 5 == cmatScale (1/2) (pairCross (minusLab 5) (minusLab 5)),
       diagML 6 == cmatScale (1/2) (pairCross (minusLab 6) (minusLab 6)),
       diagML 7 == cmatScale (1/2) (pairCross (minusLab 7) (minusLab 7)),
       diagML 8 == cmatScale (1/2) (pairCross (minusLab 8) (minusLab 8)),
       diagML 9 == cmatScale (1/2) (pairCross (minusLab 9) (minusLab 9)))
#eval (pairP0 0 1 == pairCross (plusLab 0) (plusLab 1),
       pairP0 0 2 == pairCross (plusLab 0) (plusLab 2),
       pairP0 0 3 == pairCross (plusLab 0) (plusLab 3),
       pairP0 0 4 == pairCross (plusLab 0) (plusLab 4),
       pairP0 0 5 == pairCross (plusLab 0) (plusLab 5),
       pairP0 1 2 == pairCross (plusLab 1) (plusLab 2),
       pairP0 1 3 == pairCross (plusLab 1) (plusLab 3),
       pairP0 1 4 == pairCross (plusLab 1) (plusLab 4),
       pairP0 1 5 == pairCross (plusLab 1) (plusLab 5),
       pairP0 2 3 == pairCross (plusLab 2) (plusLab 3),
       pairP0 2 4 == pairCross (plusLab 2) (plusLab 4),
       pairP0 2 5 == pairCross (plusLab 2) (plusLab 5),
       pairP0 3 4 == pairCross (plusLab 3) (plusLab 4),
       pairP0 3 5 == pairCross (plusLab 3) (plusLab 5),
       pairP0 4 5 == pairCross (plusLab 4) (plusLab 5))
