# Problem selection and priority review

Review date **12 December 2026**. This is an AI-assisted research note. The final searches were repeated after the mathematical Lean modules compiled. Source dates below refer to records or specific versions. A deposit timestamp alone does not establish when a moderator made a manuscript visible.

## Why this problem

The comparison started from the scope of the questions, their documented age and existing results. The last column records the subsequent proof assessment.

| Candidate | Documentary basis and previous progress | Scope available here |
|---|---|---|
| Syntactic characterization of identities in full transformation semigroups | [Pöschel et al., 1994](https://doi.org/10.1007/BF01236507), [§2.7(b)](https://www.academia.edu/20837706/Identities_in_full_transformation_semigroups), asks for a criterion and gives restricted identities. [Bulatov et al., 2016](https://arxiv.org/abs/1609.03199) study short identities and automata. | A restricted word shape appeared tractable. The full criterion remained out of reach. |
| General Sprague–Grundy values of Moore's Nim | [Jenkyns and Mayberry, 1980](https://doi.org/10.1007/BF01784796) treated values zero and one and the case of one more heap than the move limit. [Boros et al., §4](https://arxiv.org/pdf/1508.04484) revisit the low values. [Gurvich et al., 2023](https://arxiv.org/abs/2311.18772) identify an unresolved low-value case. | A restricted region appeared accessible. Exact Nim and Moore's Nim have different move rules. |
| Two-distance coloring for steps $1,t,t+1$ | The [2016 problem, §6](https://arxiv.org/pdf/1602.09111#page=12) asks for the entire family. The paper's own partial result leaves the 8/9 boundary. | A complete answer, a classification with two free steps and a quantitative obstruction for multicoloring appeared accessible. |

Only the third topic is claimed here. **One direct research effort** on this exact question was verified. A second independent paper advancing its remaining cases could not be established. That is the exception to the preference for two or more attempts. The reason to take it is the completeness and generality available on a specific long-standing question. The two-parameter and quantitative extensions are dated to this project for purposes of selection. They do not inherit the original question's age.

## Earliest specific problem record

B. Benmedjdoub, É. Sopena and I. Bouchemakh, *2-Distance Colorings of Integer Distance Graphs*.

- The [HAL deposit](https://hal.science/hal-01279943) bears a submission date of **28 February 2016** in the [archival copy](https://www.academia.edu/91395006/2_DISTANCE_Colorings_of_Integer_Distance_Graphs). Direct HAL access was blocked or timed out. The exact first public release time remains unverified.
- [arXiv v1](https://arxiv.org/abs/1602.09111) records **29 February 2016 at 19:32:14 UTC**. [§4, Theorems 7–8 and Corollary 9](https://arxiv.org/pdf/1602.09111#page=5) characterize seven colors and bound all other cases by eight and nine from below and above respectively. [§6, p. 12](https://arxiv.org/pdf/1602.09111#page=12) explicitly leaves complete determination open. This is the earliest independently timestamped arXiv version found. The date printed inside the rendered PDF differs from the submission history.
- The [laboratory bulletin](https://liforce.usthb.dz/wp-content/uploads/2023/07/article072016.pdf#page=15) is marked 2016. [Benmedjdoub's dissertation](https://www.labri.fr/perso/sopena/pmwiki/uploads/PhDStudents/PhD_thesis_Benmedjdoub.pdf#page=56), defended 30 June 2018, §3.1.2.2, Theorems 3.9–3.10 and Corollary 3.11, retains the gap. The [journal article](https://doi.org/10.7151/dmgt.2040) appeared in volume 39 (2019), pp. 589–603. See [Theorems 9–10, Corollary 11 and §6](https://www.labri.fr/perso/sopena/pmwiki/uploads/Publications/DMGT_2296_BSB.pdf#page=13). These records count once.

## Citation chain checked after formalization

The [OpenAlex query](https://api.openalex.org/works?filter=cites:W2291905958&select=id,title,doi,publication_date) returned seven citing records. The [Semantic Scholar query](https://api.semanticscholar.org/graph/v1/paper/DOI:10.7151/dmgt.2040?fields=title,citations.title,citations.year) returned six. Five overlapped. These are database snapshots. Titles, abstracts and available texts were screened, with no presumption that every citation attempts the problem.

| Citing work | Difference from the question |
|---|---|
| [Brešar et al., 21 May 2020](https://arxiv.org/abs/2005.10491) | Distance set $\{2,t\}$ |
| [Hongu and Hagiya, 2021](https://www.complex-systems.com/abstracts/v30_i02_a03/) | Distributed algorithms using cellular systems |
| [On d₂-Coloring of Certain Families of Graphs, 2022](https://doi.org/10.1007/978-981-19-0471-4_8) | Other graph families and graph operations |
| [Holub and Hofman, 2023](https://doi.org/10.1016/j.amc.2023.127855) | Steps $\{1,t\}$ and $\{1,2,t\}$ |
| [Brešar et al., May 2024](https://arxiv.org/abs/2405.18904) | Arbitrary two-element distance sets |
| [Babai numbers and spectra, 2024](https://arxiv.org/abs/2409.04869) | Paths and cycles, a different invariant |
| [S-packing and d-distance coloring, 2025](https://doi.org/10.61091/jcmcc127-17) | Steps $\{1,t\}$ |
| [On S-packing total colorings, 9 September 2026](https://arxiv.org/abs/2609.10107) | Labels on vertices and edges |

## Comparison by conclusion

### 1. Original table and full two-parameter classification

The seven-color subcase of `original` was known in 2016. The same paper also gives the scaling reduction. Its general nine-color upper bound alone does not decide when eight colors work. The two exceptional nine-color cases follow immediately by inspecting the differences and are not treated as independent discoveries.

The candidate contribution is the **uniform eight-color upper bound outside those exceptions**, including the original open cases. The resulting classification `all_pairs` includes pairs that cannot be obtained by multiplying the original three steps by a common factor. No prior full classification was located. [Cervantes and Krebs, March 2023](https://arxiv.org/abs/2303.06262) give general methods for abelian Cayley graphs. Their [six-valent study](https://arxiv.org/abs/2303.06276) and [2025 period bounds](https://doi.org/10.1016/j.disc.2025.114496) concern ordinary coloring with three distances. In the square there can be nine distinct positive forbidden differences.

### 2. Seven-color criterion, rigidity and the proof method

Theorem 16 and Remark 17 of [Horak and Kim, 29 February 2016](https://arxiv.org/pdf/1603.00051#page=9) and Theorems 33–34 of their [2017 survey, v3 of 20 January 2018](https://arxiv.org/pdf/1706.03589#page=10) are direct antecedents. They credit Szegedy, [FOCS 1998](https://ieee-focs.org/focs1998/program.pdf), for the prime-cardinality period theorem. A color class gives a translational tiling by the seven offsets. The general theorem already forces periods seven times their differences. [Kari and Szabados, 1 October 2015, Example 2](https://arxiv.org/pdf/1510.00177#page=4) also use the modular polynomial method. The global principle and its Frobenius proof have clear prior art.

Related viewpoints include [Dejter, 21 March 2009, Theorem 1](https://arxiv.org/pdf/0903.3685#page=4) on perfect domination in the triangular lattice and [Feng, Huang and Zhou, 25 March 2017](https://arxiv.org/pdf/1703.08652#page=2) on perfect codes in finite circulants. Neither comparison yields the remaining eight-color construction in the sources inspected.

### 3. Slopes and the short period

The multiplier method is classical. See [D. D.-F. Liu, 2008](https://doi.org/10.11650/twjm/1500404981), especially [the author's version, Proposition 2 and pp. 8–9](https://www.calstatela.edu/sites/default/files/surveyrevisionnew.pdf#page=8). Rounding a separated circular placement to give ordinary colors is also standard. The specific segment, residue choice and two certificates in `slope_exists` cover all the relevant pairs. No identical coverage argument was found. The bound in `short_period` describes the exhibited construction only. Liu's Proposition 2 already provides a general denominator bound for optimized multipliers, which limits the significance of a separate period estimate.

### 4. Local defect

The exponent six in `local_seven_shift` is implicit in the earlier seventh-power proof. The finite-word step `window_period` is covered by the more general [Fine–Wilf theorem, 1965](https://doi.org/10.1090/S0002-9939-1965-0174934-9). A qualitative uniform hole for a finite non-tiling shape follows by compactness, as explained in [Sagdeev's public question, September 2023](https://mathoverflow.net/questions/454946/can-the-optimal-packing-density-in-mathbbzd-be-irrational). The new candidate is the **explicit linear window** $12a+19b$ for this particular family and the derivation by combining the local congruence with a finite rotation. The search found no earlier statement of the same or a universally stronger window for these steps.

### 5. Multicoloring bounds

[Carraher et al., 28 January 2014, preprint Theorems 1–2](https://arxiv.org/pdf/1401.7183#page=1) treat periodic attainment of independence density and its relation to fractional coloring. A general finite-state period bound does not supply the linear obstruction used here. The window count in `multi_lower` gives an explicit bound for every labeling, including nonperiodic ones.

The construction in `multi_upper` uses Liu's classical multiplier and consecutive-residue approach. The modulus $2a+3b$, displacements $3q,-2q$, and paired inequalities in `multi_bounds` are the family-specific content. No stronger general estimate implying both inequalities was located. The constants are not asserted to be sharp.

[Natalchenko and Sagdeev, 1 July 2024](https://arxiv.org/abs/2407.01101) and [Davis, November 2026, public proof with Lean material](https://itsdavis.com/solved-conjectures/results/nonmixed-gap-packing/proof/) address tiles with two contiguous runs of gaps. The ordered offsets here have successive gaps $a,b-a,a,a,b-a,a$. The two-run result does not address this family in general. [Davis's other distance-graph results](https://itsdavis.com/solved-conjectures/results/distance-graph-densities/proof/) concern different sets of excluded differences.

## Formalization and search limits

Selected GitHub REST code searches on the review date, before public release of this repository, included

| Search | Indexed hits and inspection |
|---|---|
| `"1602.09111" extension:lean` and `"Benmedjdoub" extension:lean` | 0 each |
| `"2-distance colorings of integer distance graphs"` | 3, all apparently bibliographic data |
| `"integer distance graphs" extension:lean` | 4 files, on [lacunary distances](https://arxiv.org/abs/2606.22539), [Erdős 130](https://www.erdosproblems.com/130), and [Cayley graph examples](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2303.06262/Papers/arxiv_2303_06262/DistanceCirculantExamples.lean) |
| `"Golomb" "Welch" extension:lean` | 29, related work such as [formal-papers](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Grid/GolombWelch.lean) |
| `"distance graph" "chromatic" extension:lean` | 310, only a sample inspected. The surname Sopena alone also gave many substring matches. |

The existing [Mathlib proof of `List.HasPeriod.gcd`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Data/List/PeriodicityLemma.lean#L171) is an important formal precedent for the finite-word step. It is not imported here. Repository and README searches also found [a project on Erdős 130](https://github.com/cat-stack-boop/erdos-130-lean). Earlier QingCaiA projects on [packing coloring](https://github.com/QingCaiA/packing-distance-graphs) and [circular coloring](https://github.com/QingCaiA/circular-four-distances) have different distance sets and different optimization problems. This project concerns the square of a three-step graph.

Other searches included arXiv, journal and author pages, dissertation records, MathOverflow, web-indexed proofs and code. Terms included *2-distance coloring*, *square coloring*, *L(1,1)-labeling*, *S-packing*, *triangular lattice quotient*, *cylinder*, *circulant*, *perfect code*, *prime tile*, *finite-window tiling*, *packing density*, *Motzkin*, *lonely runner*, *multicoloring*, *independence ratio*, *fractional chromatic number*, the two step sets and the linear forms in the bounds. The citations and source versions above identify the strongest comparisons found.

Index coverage, language, changing repositories, query tokenization and paywalls limit this review. Some matches were screened only by metadata or abstracts. The full 1998 proof was not checked independently. No complete prior Lean proof of these tables and quantitative bounds was identified. Neither global mathematical priority, originality of the underlying techniques, nor first formalization is established by this search.
