# A Proof of the Riemann Hypothesis

Nicholas G. Polson (Booth School of Business, University of Chicago) and Vadim Sokolov (George Mason University)

Version 95, 14 December 2026, DOI [10.5281/zenodo.25197882](https://doi.org/10.5281/zenodo.25197882). Previous version 94: DOI [10.5281/zenodo.25174542](https://doi.org/10.5281/zenodo.25174542)

## Status

This is a preprint and has not been peer reviewed. It proves the Riemann Hypothesis relative to one cited input, stated as an existence statement (D½) about values of theta lifts (sizes carrying √x copies of a twisted prime remainder against one budget, covolume bounded below by divisibility), which mentions no zero of any L function. In Alpöge's method (D½) is what his Theorems A, B and C and the local divisibility establish; (M♭) is the conclusion the Gram squeeze draws from it. Everything from (D½) to the Riemann Hypothesis is proved in the paper. Since version 91 (Section 8, with full proofs in the chapter "The Depth Input: Our Route to the Star Inequality") parts of (D½) itself are proved by the authors, and what remains of Alpöge's method is listed in Table B of the appendix: parts of the lemmas (R1) to (R4) and the statements behind his Theorem C. The depth of the construction lies among these inputs; the proof is relative to them. None of the sources (Alpöge's note, the Lean editions, Seo's account, our accounts) has been refereed.

## Files

- `a_proof_rh.pdf`: the paper (57 pages). Source `src/a_short_proof.tex`.
- `statement/`: a note, *The Weakened Depth Inequality (M♭)* (6 pages, PDF and LaTeX): the statement of the one cited input in full, in what sense its data exist, what the twisted Chebyshev inequality does, and the status of the reduction of (M♭) to the remaining inputs.
- `src/`: the LaTeX sources. `a_short_proof.tex` inputs `matching_min.tex` (Section 6), `depth_min.tex` (Section 7) and `deep_family.tex` (Section 8); compile with pdflatex, twice.
- `lean/`: seven Lean 4 files built on Mathlib, and their compile output. `ShortProof.lean` and `Bridge.lean` check the deduction of the Riemann Hypothesis from (M♭) and compile against the readable edition of grh-lean at commit 72fead1 and its Mathlib, with the compile outputs `ShortProof_compile_output.txt` and `Bridge_compile_output.txt`. `GramSqueeze.lean` checks the Gram squeeze and Proposition c:squeeze of the paper from its covolume bound; `RamanujanSystem.lean`, `SharedBudget.lean`, `SevenPoints.lean` and `BoundaryCircle.lean` check algebraic and finite steps of results on the chain of CM lifts over Q(i) that are in Volume III of the book (`compile_output.txt`). All compile with Lean v4.35.0 and Mathlib commit 56a00585, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. Not formalised: Theorem A on windows, Lemma heat, case (W), Theorem c:weak, Propositions anyq, elemtwist and anyqdense (the good prime is taken from the edition), the means with k ≥ 1, and the input (M) itself, which is taken from the edition and has not been refereed; the continuation of the transform of R_d with its residues (Lemma rand (iii), (iv)) and Landau's theorem are lemmas of the edition. To check one file, run `lake env lean FILE.lean` in a Lean project with that Mathlib (for `ShortProof.lean` and `Bridge.lean`, inside the readable edition).

## Version 95

Built on version 94. New: Table B printed whole as nine rows in a longtable (the table of version 94 was cut off after its first page); (Br) proved on N. G. Polson's construction; the seesaw cut; (C2) in its Lean form; (Sq) for the commuting squares; the kernel at d, given the normal form at d; Theorem C with three inputs (the summability is ours, and the first lift is reduced to Weil's formula with a nonzero constant); (CM) in the edition's form; the Weyl Gram matrix; Route 2, a main inequality without the twisting input, proved in Lean together with its dependency closure; the references 50 and 14 restored; and a certifying review applied. The seven Lean files of this directory are unchanged from version 94; the Lean checks of Table B and of Route 2 are in the authors' book repository (code/round21).

## Version 94

Built on version 93. New: an interface corollary (any source of the one sided bound for twisted prime sums, with the stated quantifiers, suffices for the deduction; the Gram squeeze and Landau's theorem do not care where the bound comes from); comparisons, written on 13 December 2026, with the OpenAI preprint on the Extended Riemann Hypothesis dated 11 December 2026 (not refereed); Table B annotated with the Lean axiom checks of 13 December 2026 at the edition commit 72fead1. The seven Lean files are unchanged from version 93 (recompiled on 10 December 2026).

## Version 93

Built on version 92. New: a section "Five ideas of method" after the introduction that names the methods of the paper and cites their antecedents (the Thorin form of the hypothesis is in the first author's preprints of 2017 and 2018; Nair's and Diamond's elementary Chebyshev methods, Nakamura and Suzuki, Sra, Larson and Smith, Ingham, Bombieri and Pila, Heath-Brown's determinant method, Laurent's interpolation determinants, Kowalski and Michel, Jutila), with sixteen new references; the equivalence of depth and a zero free half plane is cited as Theorems c:graded and c:converse throughout; depth one is stated only for complex multiplication by Q(sqrt -7). In Table B, (R3): the identification of the kernel at the ramified prime with the kernel of the edition is open (a difference of lattice of d adic valuation 1/4 is recorded as an unchecked reading), so the kernel at d stays among the items taken; the fact on Schur algebras, the saturation of the ideals of upper sets of dominant weights, has left the items taken: it is classical and cited from Green (1993) and from Kleshchev and Muth (2020), whose based quasi hereditary structure on the Schur algebra over the integers gives the ideal as a direct summand with free quotient. The seven Lean files are those of version 92, recompiled for this version.

## Version 92

Built on version 91 with the coauthor's additions of 8 December 2026, refereed and corrected. New: Proposition anyqdense, a count of good twists for any modulus with the exponent of Theorem B, which gives Theorem c:weak with a set of prime twists of exponent θ_η = 3η/(1+η) (about X^0.03 twists up to X at η = 0.01, in place of almost all); Proposition elemtwist, an elementary proof of the twist with saving (β − ½)/4; the subsection "How little depth is needed" with its table; a worked instance at level two over Q(i); the front matter "The proof in brief", "Our minimal findings" and two contribution tables; a paragraph on other expositions of the Lean developments. Both propositions were checked by a second reader; Volume III of the book has the same count and, with a smaller saving, the same elementary argument. The companion chapters and the seven Lean files are those of version 91; the Lean files were recompiled for this version (on Hopper on 8 December 2026, all seven with no errors or warnings and only the standard axioms).

Errata for version 91: in Section 7, x_1 is the larger cutoff, not "the fixed small scale"; and "one side of the inequality" was listed as a weakening of (M), which is already one sided.

## Version 91

Changes: title "A Proof of the Riemann Hypothesis"; the paper is now stated relative to one existence statement (D½) about values of theta lifts, which mentions no zero of any L function, and the new Section 8 proves parts of (D½) with the authors' own techniques and lists what is still taken from Alpöge's construction (Table B of the appendix: parts of the lemmas (R1) to (R4) and the statements behind his Theorem C). The depth of the construction lies among these inputs, and the proof is relative to them. Full proofs of the Section 8 results are in two companion chapters of the authors (cited as drafts, not refereed); results that no second reader has checked are marked in the paper. Sections 1 to 7 and the Lean files are as in version 90.4.

Erratum for version 90.4: in Section 7, Theorem c:tcm and the remark after it should have 129 in place of 7; the sources give B = 3faL^4 and δ ≤ 10 d_T log(1+2b²) faL^3, not B = faL^4 and δ ≤ d_T faL^4. Theorem c:tcm as stated is correct as an implication; (M), (M♭), Corollary c:RH and the Lean files do not use it and are unchanged.

## Version 90.4

Changes: `Bridge.lean` and `ShortProof.lean` are deposited (seven Lean files in all); the Formal checks paragraph of the paper now describes them and lists what is not formalised; the account of the last step is corrected: the deduction of the Riemann Hypothesis (Corollary c:RH, through Corollary liuform, whose proof is that of the Main Theorem in case (P)) uses Proposition means (i) with k = 0 (Landau's theorem, all large x), and Theorem A on windows is not on that route: it is used in case (W), for Theorem c:weak, and in the classical case for the converse of Theorem sharp; the bibliography entry for Sernau names the readable and the compact editions (commit 72fead1); the Sources paragraph states that (M♭) is cited from Alpöge's note, that it follows from statements formally verified in the Lean editions, that neither has been refereed, and which zero free region the paper uses (Vinogradov and Korobov for the unconditional depth, otherwise only the classical region through the prime number theorem). The mathematics is unchanged.

## Version history

- Version 90.3, 4 December 2026 (DOI [10.5281/zenodo.24849441](https://doi.org/10.5281/zenodo.24849441)): This version is built on the coauthor's latest draft of 4 December 2026, refereed and corrected. New: Theorem c:weak, the weakest form of (M♭) the deduction uses (a set of prime twists with X^{1−o(1)} elements up to X, one scale in every interval [y, y + y^{3/4}] on windows of scales); the converse, that depth x^η read as a numerical inequality is equivalent to a zero free half plane Re s > 1 − η, and the unconditional depth from the zero free region of Vinogradov and Korobov; the twisted Legendre identity with a bound for its error proved by hand; the twisted Chebyshev inequality at dyadic levels with error ½ j log log j + O(j); and a map of (M) to the declarations of the Lean editions (commit 72fead1), checked against the edition. Two companion notes of the authors are cited as unpublished and not refereed. Version 90.2 (doi:10.5281/zenodo.24811425), the 17 page minimal form, called R₁ "the classical remainder"; it is the remainder for the modulus 1 with weights Λ(n)(1 − ψ_d(n)), and no proof changes. Version 90.1 (doi:10.5281/zenodo.24803210) stated the one curve normal form for the translated theta function, which is false; it holds for the theta function corrected by the quadratic exponential of complex multiplication, and the appendix proves it in that form.

## Licence

Text, PDF and Lean files: Creative Commons Attribution 4.0 International (see `LICENSE`).

## Citation

N. G. Polson and V. Sokolov, A Proof of the Riemann Hypothesis, version 95, Zenodo, 2026, doi:10.5281/zenodo.25197882.
