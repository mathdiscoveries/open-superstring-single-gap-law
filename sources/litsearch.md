# Search log

> This package omits the external script described here.

Claim: Single-Row and Odd-Column Gap Law for the Open Superstring Character Family
Written with the external script (the literature-search skill).

## Restatements

Original: let V be the (2r+1)-dimensional defining representation of SO(2r+1), D = 2r+2 >= 4 even. Z_NS(u,g) = prod_m (1-u^{2m})/det(1-u^{2m}g) * det(1+u^{2m-1}g)/(1+u^{2m-1}). For each fixed irreducible character, at which odd u-degrees after the first positive one does the multiplicity vanish? Claim: only at the second one, and only for the listed weights. The Ramond multiplicities increase weakly for N >= 1.

### Restatement A (algebraic combinatorics / symmetric functions)
Z_NS is a specialization of a supersymmetric Cauchy kernel, with bosonic alphabet {u^2,u^4,...} and fermionic alphabet {u,u^3,...}, expanded in odd orthogonal Schur functions so_lambda(x_1..x_r) of fixed rank r. The coefficient of so_lambda is a u-series. Claim: for every r >= 1 and every partition lambda with at most r parts, that series is a finite-exponent infinite product (leading exponent E, nonnegative exponents alpha, beta), and its odd-degree support is an interval except for the hole {1} in the listed cases. Normalization: the scalar factor prod (1-u^{2m})/(1+u^{2m-1}) is retained. Own terms: orthogonal Schur function, Cauchy identity, principal specialization, Cauchy determinant, internal zeros of a coefficient sequence.

### Restatement B (affine Lie superalgebras / vertex algebras, branching functions)
2r+1 free bosons with 2r+1 free Neveu-Schwarz (or Ramond) fermions carry a commuting SO(2r+1) action. M_D(lambda;u) is, up to the scalar factor, the graded character of the multiplicity space of the irreducible V_lambda, that is, of a module of the SO(2r+1)-orbifold vertex superalgebra. Claim: for every r and lambda these branching functions are infinite products with the listed zero coefficients only. A dictionary to a particular osp-type denominator identity is UNCERTAIN and is used only as a search lead.

### Outcome of the restatement searches
- A: keyed Scholar "orthogonal Schur functions Cauchy identity principal specialization infinite product ..." (10 records), keyed CORE "theta function Cauchy determinant odd orthogonal characters ..." (10 records), zbMATH "orthogonal characters theta functions product formula" (8 records). Titles gave no theorem expanding this kernel in B_r characters with infinite-product coefficients.
- B: keyed CORE "branching functions free bosons fermions orthogonal group orbifold ..." (10 records), keyed Scholar "Howe duality orthosymplectic osp infinite rank SO(2n+1) ..." (10 records). Nearest is Cheng-Zhang (O(d), spo(2m|2n)) duality: general module characters as signed sums over a Weyl-group subset, no string specialization, no positivity or vanishing by degree. The transfer to this claim is a search lead only.

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T10:50:59Z | arxiv |  |  | id:2405.18467 OR id:2609.04107 OR id:1211.1018 OR id:1007.2622 OR id:2511.07524 | 5 | 5 | records/20261225T105059Z-arxiv-id-2405-18467-or-id-2609-04107-or-id-121.json |
| 2026-12-25T10:51:27Z | arxiv |  |  | abs:"superstring" AND abs:"spectrum" AND abs:"characters" AND abs:"little group" | 0 | 0 | records/20261225T105127Z-arxiv-abs-superstring-and-abs-spectrum-and-abs.json |
| 2026-12-25T10:54:50Z | openalex |  |  | Symmetry patterns in the mass spectra of dual string models | 7746 | 10 | records/20261225T105450Z-openalex-symmetry-patterns-in-the-mass-spectra-of.json |
| 2026-12-25T10:54:51Z | oeis |  |  | 1,8,128,1152,7680,42112 | 0 | 0 | records/20261225T105451Z-oeis-1-8-128-1152-7680-42112.json |
| 2026-12-25T10:54:51Z | hexagon |  |  | open superstring spectrum SO(9) characters multiplicity generating function | 0 | 0 | records/20261225T105451Z-hexagon-open-superstring-spectrum-so-9-character.json |
| 2026-12-25T10:54:51Z | scholar |  |  | orthogonal Schur functions Cauchy identity principal specialization infinite product odd orthogonal characters multiplicity |  | 10 | records/20261225T105451Z-scholar-orthogonal-schur-functions-cauchy-identi.json |
| 2026-12-25T10:54:50Z | core |  |  | branching functions free bosons fermions orthogonal group orbifold vertex superalgebra infinite product multiplicity | 22577261 | 10 | records/20261225T105450Z-core-branching-functions-free-bosons-fermions.json |
| 2026-12-25T10:54:52Z | oeis |  |  | Curtright Thorn string | 10+ | 10 | records/20261225T105452Z-oeis-curtright-thorn-string.json |
| 2026-12-25T10:54:53Z | hexagon |  |  | orthogonal Schur functions Cauchy identity infinite product multiplicity | 0 | 0 | records/20261225T105453Z-hexagon-orthogonal-schur-functions-cauchy-identi.json |
| 2026-12-25T10:54:51Z | zbmath |  |  | Curtright Thorn mass spectra dual string |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T10:55:08Z | zbmath |  |  | spin content string models | 19 | 10 | records/20261225T105508Z-zbmath-spin-content-string-models.json |
| 2026-12-25T10:54:50Z | datacite |  |  | Hanany AND (superstring OR "little group") | 9 | 9 | records/20261225T105450Z-datacite-hanany-and-superstring-or-little-group.json |
| 2026-12-25T10:55:33Z | datacite |  |  | Curtright AND (string OR spin) |  | 0 | error: HTTP 500: {'status': 400, 'title': '[429] {"error":{"root_cause":[],"type":"search_phase_execution_exception","reason":"","phase":"fetch","grouped":true,"failed_shards":[],"caused_by":{"type":"rejected_executio |
| 2026-12-25T10:58:52Z | openalex |  |  | Spin content of string models | 75531 | 10 | records/20261225T105852Z-openalex-spin-content-of-string-models.json |
| 2026-12-25T10:58:52Z | oeis |  |  | Representation degeneracies for Neveu-Schwarz strings | 8 | 8 | records/20261225T105852Z-oeis-representation-degeneracies-for-neveu-sc.json |
| 2026-12-25T10:58:52Z | hexagon |  |  | superstring spectrum | 0 | 0 | records/20261225T105852Z-hexagon-superstring-spectrum.json |
| 2026-12-25T10:58:52Z | arxiv |  |  | all:"string spectrum" AND abs:multiplicity AND abs:representations AND cat:hep-th | 0 | 0 | records/20261225T105852Z-arxiv-all-string-spectrum-and-abs-multiplicity.json |
| 2026-12-25T10:58:54Z | openalex |  |  | Spectrum-generating functions for strings and superstrings | 12901 | 10 | records/20261225T105854Z-openalex-spectrum-generating-functions-for-string.json |
| 2026-12-25T10:58:52Z | scholar |  |  | open superstring spectrum multiplicity SO(9) representations vanishing at mass level infinite product generating function Neveu-Schwarz |  | 10 | records/20261225T105852Z-scholar-open-superstring-spectrum-multiplicity-s.json |
| 2026-12-25T10:58:55Z | openalex |  |  | cites:W2058321098 | 37 | 37 | records/20261225T105855Z-openalex-cites-w2058321098.json |
| 2026-12-25T10:58:52Z | zbmath |  |  | Curtright spin content | 1 | 1 | records/20261225T105852Z-zbmath-curtright-spin-content.json |
| 2026-12-25T10:58:54Z | arxiv |  |  | abs:"Regge trajectories" AND abs:superstring AND abs:"little group" | 2 | 2 | records/20261225T105854Z-arxiv-abs-regge-trajectories-and-abs-superstri.json |
| 2026-12-25T10:58:52Z | datacite |  |  | Curtright AND (string OR spin) | 21 | 10 | records/20261225T105852Z-datacite-curtright-and-string-or-spin.json |
| 2026-12-25T10:58:54Z | hexagon |  |  | orthogonal characters product formula | 1 | 1 | records/20261225T105854Z-hexagon-orthogonal-characters-product-formula.json |
| 2026-12-25T10:59:00Z | zbmath |  |  | spectrum-generating functions strings superstrings | 2 | 2 | records/20261225T105900Z-zbmath-spectrum-generating-functions-strings-su.json |
| 2026-12-25T10:59:00Z | arxiv |  |  | abs:"non-critical" AND abs:fermionic AND abs:"spin spectrum" | 1 | 1 | records/20261225T105900Z-arxiv-abs-non-critical-and-abs-fermionic-and-a.json |
| 2026-12-25T10:59:04Z | hexagon |  |  | string spectrum multiplicities | 0 | 0 | records/20261225T105904Z-hexagon-string-spectrum-multiplicities.json |
| 2026-12-25T11:02:56Z | openalex |  |  | cites:W4400912976 | 21 | 21 | records/20261225T110256Z-openalex-cites-w4400912976.json |
| 2026-12-25T11:02:56Z | datacite |  |  | Georgoudis AND (superstring OR representations) | 6 | 6 | records/20261225T110256Z-datacite-georgoudis-and-superstring-or-representa.json |
| 2026-12-25T11:02:58Z | openalex |  |  | cites:W2059918785 | 8 | 8 | records/20261225T110258Z-openalex-cites-w2059918785.json |
| 2026-12-25T11:02:56Z | scholar |  |  | Howe duality orthosymplectic osp infinite rank SO(2n+1) oscillator modules character specialization infinite product formula |  | 10 | records/20261225T110256Z-scholar-howe-duality-orthosymplectic-osp-infinit.json |
| 2026-12-25T11:02:56Z | core |  |  | theta function Cauchy determinant odd orthogonal characters expansion product formula branching superstring multiplicity | 13414751 | 10 | records/20261225T110256Z-core-theta-function-cauchy-determinant-odd-or.json |
| 2026-12-25T11:03:00Z | scholar |  |  | Farmer King Wybourne spectrum generating functions strings superstrings |  | 1 | records/20261225T110300Z-scholar-farmer-king-wybourne-spectrum-generating.json |
| 2026-12-25T11:02:56Z | zbmath |  |  | Howe duality orthosymplectic character formula | 2 | 2 | records/20261225T110256Z-zbmath-howe-duality-orthosymplectic-character-f.json |
| 2026-12-25T11:03:13Z | zbmath |  |  | orthogonal characters theta functions product formula | 8 | 8 | records/20261225T110313Z-zbmath-orthogonal-characters-theta-functions-pr.json |
| 2026-12-25T11:02:56Z | arxiv |  |  | abs:"Howe duality" AND abs:orthosymplectic AND abs:character AND abs:infinite | 0 | 0 | records/20261225T110256Z-arxiv-abs-howe-duality-and-abs-orthosymplectic.json |
| 2026-12-25T11:03:41Z | arxiv |  |  | abs:"string spectrum" AND abs:trajectories AND abs:"Howe" |  | 0 | error: export.arxiv.org stopped until 2026-12-25T11:14:52Z: HTTP 429 stating no period: 640 s; nothing sent |
| 2026-12-25T11:04:13Z | arxiv |  |  | abs:superstring AND abs:multiplicities AND abs:"SO(9)" |  | 0 | error: export.arxiv.org stopped until 2026-12-25T11:14:52Z: HTTP 429 stating no period: 640 s; nothing sent |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | arxiv | arXiv:2405.18467 | On the deep superstring spectrum | relative | The leading Regge cannot namely be uplifted to w = 1 and this is in accordance with the fact that we see no states of spin s = 0, 1, 2 at w = 1 in table 2. [...] For p-forms of height h = p, we find that f = 0: like the leading Regge, p-forms cannot be uplifted to w = 1 (Sec. 4.3) |
| C2 | arxiv | arXiv:2609.04107 | The growth of SO(9) super-representations in Type II string theory | relative | we find an empirical rule similar to that in (3.6), although somewhat more involved. The rule is that a representation [l, m, r, s] at level n >= 3 is present provided all seven of the following are true: (6.1) [...] The exception is representation [n, 0, 0, 0] at level n, which satisfies all conditions in (6.1), but has zero multiplicity. (Sec. 6.1) |
| C3 | arxiv | arXiv:1211.1018 | Refined Partition Functions for Open Superstrings with 4, 8 and 16 Supercharges | relative | Various asymptotic limits of the partition functions and their associated quantities, such as the leading and subleading Regge trajectories, are studied empirically and analytically. (abstract); The mass level where some multiplet firstly occurs can be studied by inspecting the leading power of the multiplicity generating function (Sec. 6.2.1, tables to level 25) |
| C4 | arxiv | arXiv:1007.2622 | The covariant perturbative string spectrum | relative | Our construction makes it very plausible that the generating function has positive integer coefficients for each SO(9) character at each mass level. It is a challenge to prove this explicitly. (Sec. 3.1) |
| C5 | openalex | doi:10.1016/0550-3213(86)90525-0 | Symmetry patterns in the mass spectra of dual string models | relative | We also derive generating functions that give exactly the degeneracy of a representation at any mass level. Finally, we numerically study these results in several cases, and then abstract from the numerical data some simple empirical rules relating different representations. (abstract; full text not opened) |
| C6 | arxiv | arXiv:2511.07524 | Unraveling the Spectrum of the Open String | relative | We construct a large portion of the massive spectrum of the open bosonic string using light-cone quantization, providing explicit oscillator realizations for individual single-particle states as well as for full Regge trajectories. (abstract) |
| C7 | web | https://inspirehep.net/files/078f4fa7bd8c58b1ff353fb16c15581f | Counting symmetry patterns in the spectra of strings | relative | Similar lattice sums give the representation distributions of the spinning string (see the results in Ref. [1]). (Sec. III, after eq. 3.2) [...] The result may be expressed as a very nice generalization of Weyl's formula, for instance as it appears in (3.11). We find[3] (eq. 3.14) [...] where for all sectors the sums involve the same sets (Sec. III, after eqs. 3.33-3.35) |
| C8 | openalex | doi:10.1016/0370-2693(86)91076-2 | Spin content of string models | relative | For the case of the spinning string, the O(D-1) representation counting functions are expanded in terms of GL(infinity/infinity) supergroup characters. (abstract; full text not opened) |
| C9 | openalex | doi:10.1088/0305-4470/21/21/009 | Spectrum-generating functions for strings and superstrings | relative | The expansions involve principal specialisations of characters of both GL(N) and GL(M/N) in the limit as M and N tend to infinity. (abstract; full text not opened) |
| C10 | zbmath | https://zbmath.org/4073237 | Review of Spectrum-generating functions for strings and superstrings | relative | Exploiting S-function methods (mainly due to Littlewood), infinite series of S-functions (or Schur-functions), and applying modification rules for SO(D-1), the authors succeed in performing this expansion [...] For all string models discussed, the authors tabulate the relevant dimensions and the number of states at each level up to level 6. (Zbl 0657.17015, J. Van der Jeugt) |
| C11 | web | doi:10.1016/0370-2693(86)90329-1 | Spin Content of the Bosonic String | relative | which counts the number of times that the irreducible O(D-1) rotation group representation [lambda] appears at the nth mass level for the bosonic string (abstract) |
| C12 | arxiv | arXiv:hep-th/9902109 | Light-cone formulation and spin spectrum of non-critical fermionic string | relative | The expansions of chi(t, g) in terms of irreducible characters can be found using the techniques developed by Curtright and Thorn [7] for strings with only transverse excitations. In the case of d = 4 one gets: (alternating double sum, Sec. 4) |
| C13 | scholar | arXiv:math/0206036 | Howe duality and combinatorial character formula for orthosymplectic Lie superalgebras | relative | We also use these dualities to derive a character formula for these irreducible representations of spo(2m/2n) and osp(2m/2n) that appear in these decompositions. (abstract) |
| C14 | web | arXiv:2309.15988 | An excursion into the string spectrum | relative | The last example covers all possible trajectories at w = 1. We observe that the set of principally embedded trajectories represented by Young diagrams with n rows can be shifted in n - 1 different ways one level up, which determines the multiplicity. (Sec. 4.3, bosonic string) |
| C15 | web | https://www.diva-portal.org/smash/get/diva2:2084246/FULLTEXT01.pdf | Growth of so(9) massive representations in string theory | relative | The resulting data reveal previously unseen patterns, an empirical rule, and allow the derivation of numerical formulas with strong predictive power at higher mass levels. (abstract) |
| C16 | oeis | oeis:A005295 | Representation degeneracies for Neveu-Schwarz strings | relative | T. L. Curtright and C. B. Thorn, Symmetry patterns in the mass spectra of dual string models (finite numerical table, no formula or zero statement) |
| C17 | openalex | arXiv:2606.04088 | Closed string trajectories from a new tiling | irrelevant | we propose an algorithmic method of constructing the largely unknown closed string trajectories (abstract) |

## arXiv (web search fallback)

export.arxiv.org entered a cooldown of about 640 s during the run; two queries were rerun as web searches restricted to arxiv.org.

| time_utc | query | returned | outcome |
|---|---|---|---|
| 2026-12-25T11:05:00Z | string spectrum trajectories Howe duality symplectic algebra superstring physical states depth (domain:arxiv.org) | 10 | ok |
| 2026-12-25T11:05:00Z | superstring multiplicities SO(9) representations massive levels partition function characters (domain:arxiv.org) | 10 | ok |

## Unavailable

## Not searched

- Full texts of Curtright-Thorn (Nucl. Phys. B 274, 520), Curtright-Ghandour-Thorn (Phys. Lett. B 182, 45) and Goldstone-Curtright-Thorn (Phys. Lett. B 175, 47): closed at the publisher; INSPIRE lists KEK scans, but lib-extopc.kek.jp dropped the connection on robots.txt, so nothing was fetched. They were judged from abstracts and from Curtright's own open review, which writes out the formulas and cites them.
- Full text of Farmer-King-Wybourne (J. Phys. A 21, 3979): the publisher site refuses automated agents; OpenAlex lists no open copy. Judged from its abstract and the zbMATH review.
- R. C. King, "String and Superstring Spectra" (1989 Plenum proceedings chapter, doi:10.1007/978-1-4613-0787-7_36): Springer returned HTTP 503 twice and no abstract or review was found. Its content is unknown here; it is a known gap of this screen, not a work found to contain the claim.
- The long arXiv papers (2405.18467, 2609.04107, 1211.1018, 2511.07524, 2309.15988, 2505.00177, the Zoumis thesis) were read in the sections on spectrum, first appearance, depth and outlook, plus term searches of the whole text; appendix tables were not checked line by line.
- export.arxiv.org API was in cooldown for the last two queries (see the fallback table). Print monographs, theses without open text, and unindexed seminar notes were not searched. Two DataCite/zbMATH requests failed once; a DataCite rerun succeeded.
