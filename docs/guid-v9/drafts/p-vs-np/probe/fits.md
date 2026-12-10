
### Core refutation lines after the cone trim (drat-trim backward core, LRAT lines)

| family | sizes N (vars) | points | metric at largest N (mean) | poly R² (exponent) | quasi-poly R² | exp R² (rate/var) | best by R² | last-point pred. error, log10: poly / quasi / exp |
|---|---|---|---|---|---|---|---|---|
| PHP_n | 12–90 | 7 | 243,650 | 0.967 (5.2) | 0.989 | 0.988 (0.135) | quasi | -0.68 / -0.40 / +0.39 |
| Tseitin torus | 18–72 | 4 | 1,491,196 | 0.968 (5.5) | 0.982 | 0.993 (0.143) | exp | -0.75 / -0.58 / -0.03 |
| random 3-CNF 4.26n | 30–290 | 12 | 284,165 | 0.936 (4.2) | 0.967 | 0.992 (0.035) | exp | -0.61 / -0.43 / +0.24 |
| Tseitin 3-regular | 15–99 | 15 | 290,677 | 0.953 (4.6) | 0.972 | 0.976 (0.099) | exp | -0.48 / -0.33 / +0.06 |

### Binary resolution steps in the trimmed refutation

| family | sizes N (vars) | points | metric at largest N (mean) | poly R² (exponent) | quasi-poly R² | exp R² (rate/var) | best by R² | last-point pred. error, log10: poly / quasi / exp |
|---|---|---|---|---|---|---|---|---|
| PHP_n | 12–90 | 7 | 4,519,691 | 0.975 (5.6) | 0.994 | 0.983 (0.143) | quasi | -0.64 / -0.34 / +0.50 |
| Tseitin torus | 18–72 | 4 | 9,804,759 | 0.974 (5.9) | 0.986 | 0.992 (0.152) | exp | -0.72 / -0.53 / +0.06 |
| random 3-CNF 4.26n | 30–290 | 12 | 8,317,095 | 0.952 (4.7) | 0.978 | 0.987 (0.039) | exp | -0.60 / -0.40 / +0.33 |
| Tseitin 3-regular | 15–99 | 15 | 2,050,414 | 0.951 (4.6) | 0.966 | 0.963 (0.098) | quasi | -0.47 / -0.33 / +0.06 |

### Cone trim: solver output before, core after (the shortening)

| instance | N vars | CaDiCaL lemmas (DRUP lines) | core lines after trim | kept | binary res. steps after trim | reduction: edges before→after (LRAT graph) | lines losing a premise |
|---|---|---|---|---|---|---|---|
| PHP_n, 1 inst. | 12 | 15 | 6 | 40% | 54 | 60→30 | 5 of 6 |
| PHP_n, 1 inst. | 20 | 48 | 29 | 60% | 300 | 329→123 | 26 of 29 |
| PHP_n, 1 inst. | 30 | 156 | 122 | 78% | 1,776 | 1,898→527 | 106 of 122 |
| PHP_n, 1 inst. | 42 | 1,099 | 944 | 86% | 15,279 | 16,223→2,649 | 872 of 944 |
| PHP_n, 1 inst. | 56 | 7,474 | 6,579 | 88% | 111,490 | 118,069→19,033 | 6,016 of 6,579 |
| PHP_n, 1 inst. | 72 | 35,250 | 28,784 | 82% | 493,847 | 522,631→66,850 | 27,236 of 28,784 |
| PHP_n, 1 inst. | 90 | 297,342 | 243,650 | 82% | 4,519,691 | not computed (>60k nodes) |  |
| Tseitin torus, 1 inst. | 18 | 545 | 542 | 99% | 2,123 | 2,665→1,505 | 170 of 542 |
| Tseitin torus, 1 inst. | 32 | 7,589 | 7,127 | 94% | 37,217 | 44,344→16,203 | 4,167 of 7,127 |
| Tseitin torus, 1 inst. | 50 | 58,439 | 52,169 | 89% | 310,575 | 362,744→125,441 | 36,497 of 52,169 |
| Tseitin torus, 1 inst. | 72 | 1,856,682 | 1,491,196 | 80% | 9,804,759 | not computed (>60k nodes) |  |
| random 3-CNF 4.26n, 3 inst. | 30 | 48 | 31 | 63% | 264 | 294→142 | 21 of 31 |
| random 3-CNF 4.26n, 3 inst. | 50 | 96 | 66 | 69% | 769 | 836→312 | 48 of 66 |
| random 3-CNF 4.26n, 3 inst. | 70 | 189 | 136 | 72% | 2,048 | 2,183→655 | 99 of 136 |
| random 3-CNF 4.26n, 3 inst. | 90 | 544 | 422 | 78% | 7,010 | 7,432→2,427 | 296 of 422 |
| random 3-CNF 4.26n, 3 inst. | 110 | 1,341 | 999 | 74% | 17,682 | 18,681→6,640 | 678 of 999 |
| random 3-CNF 4.26n, 3 inst. | 130 | 1,934 | 1,575 | 81% | 31,020 | 32,595→10,096 | 1,158 of 1,575 |
| random 3-CNF 4.26n, 3 inst. | 150 | 3,463 | 2,827 | 82% | 61,010 | 63,837→18,708 | 2,096 of 2,827 |
| random 3-CNF 4.26n, 3 inst. | 170 | 8,910 | 6,366 | 71% | 141,786 | 148,153→44,244 | 4,883 of 6,366 |
| random 3-CNF 4.26n, 3 inst. | 200 | 32,238 | 22,415 | 70% | 557,877 | 580,293→156,590 | 17,983 of 22,415 |
| random 3-CNF 4.26n, 3 inst. | 230 | 103,381 | 68,275 | 66% | 1,801,888 | 1,106,893→256,909 | 33,845 of 40,435 |
| random 3-CNF 4.26n, 3 inst. | 260 | 147,376 | 99,866 | 68% | 2,699,976 | not computed (>60k nodes) |  |
| random 3-CNF 4.26n, 3 inst. | 290 | 432,059 | 284,165 | 66% | 8,317,095 | not computed (>60k nodes) |  |
| Tseitin 3-regular, 3 inst. | 15 | 56 | 53 | 94% | 306 | 358→169 | 28 of 53 |
| Tseitin 3-regular, 3 inst. | 21 | 100 | 95 | 95% | 663 | 758→308 | 57 of 95 |
| Tseitin 3-regular, 3 inst. | 27 | 327 | 300 | 92% | 2,538 | 2,838→1,134 | 162 of 300 |
| Tseitin 3-regular, 3 inst. | 33 | 343 | 334 | 97% | 3,739 | 4,074→730 | 241 of 334 |
| Tseitin 3-regular, 3 inst. | 39 | 1,530 | 1,187 | 78% | 11,981 | 13,168→4,196 | 689 of 1,187 |
| Tseitin 3-regular, 3 inst. | 45 | 1,649 | 1,633 | 99% | 8,920 | 10,553→6,584 | 480 of 1,633 |
| Tseitin 3-regular, 3 inst. | 51 | 4,244 | 3,369 | 79% | 24,750 | 28,118→13,774 | 1,531 of 3,369 |
| Tseitin 3-regular, 3 inst. | 57 | 10,464 | 6,823 | 65% | 42,794 | 49,617→17,709 | 4,078 of 6,823 |
| Tseitin 3-regular, 3 inst. | 63 | 22,043 | 16,756 | 76% | 147,735 | 164,491→36,535 | 12,270 of 16,756 |
| Tseitin 3-regular, 3 inst. | 69 | 27,844 | 22,030 | 79% | 157,943 | 179,973→54,474 | 14,319 of 22,030 |
| Tseitin 3-regular, 3 inst. | 75 | 41,501 | 33,593 | 81% | 234,799 | 268,393→72,781 | 23,233 of 33,593 |
| Tseitin 3-regular, 3 inst. | 81 | 25,634 | 18,024 | 70% | 106,246 | 124,270→41,968 | 11,666 of 18,024 |
| Tseitin 3-regular, 3 inst. | 87 | 134,318 | 108,071 | 80% | 743,459 | 398,096→131,294 | 32,846 of 54,337 |
| Tseitin 3-regular, 3 inst. | 93 | 183,794 | 160,133 | 87% | 1,276,209 | 340,510→107,970 | 33,586 of 53,557 |
| Tseitin 3-regular, 3 inst. | 99 | 351,027 | 290,677 | 83% | 2,050,414 | 338,034→106,542 | 30,653 of 49,173 |

Aggregate over 77 instances with the reduction computed: nodes before = nodes after in every one: True; LRAT edges kept after reduction: median 0.33, range 0.11–0.76.
Binary-resolution graph: edges kept median 0.88; instances where the reduced graph is no longer a valid refutation (some line lost a premise): 52 of 52.
All proofs verified by drat-trim and lrat-check: True (92 instances).
