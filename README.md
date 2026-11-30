# AI-Assisted Notes, Preprint, and Lean 4 Formalization on the Open Problems in *Locally Presentable and Accessible Categories*

**Preprint:** *Sixteen Problems on Locally Presentable and Accessible Categories* — [`hexagon:2611.01442`](https://hexagonmath.org/2611.01442) (submitted to Hexagon; pending moderation).

> [!NOTE]
> **Partial machine verification in Lean 4:** The object-level proofs across Problems I–XV (22 `lake comparator`-verified targets, zero `sorry`s, standard Lean axioms only) have now been formally verified in [`lean/`](lean/README.md). However, the raw exploratory notes in `No.N/`, the metamathematical/forcing arguments (e.g., $`L[A]`$, Easton class forcing, extendible embeddings $`V_\alpha \to V_\beta`$, Lévy-hierarchy reflection, and Gödel incompleteness separations), and the literature survey have **not** yet undergone independent human peer review.
>
> **No priority or novelty is claimed at this stage.** The literature review is still incomplete, so some results may already be known in published work.

This repository is an open-notebook record of ongoing work on the open problems listed in:

> J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*,
> London Mathematical Society Lecture Note Series 189, Cambridge University Press, 1994,
> Open Problems, pp. 295–297. [doi:10.1017/CBO9780511600579](https://doi.org/10.1017/CBO9780511600579)

The problem summaries below are informal paraphrases provided solely as an index to the notes; readers should consult the original monograph for exact statements, definitions, and context.

### Why this is published now

These notes are published at an early stage, together with failed attempts and abandoned directions, so that the record of how they were produced is complete.
I plan to do the literature review and verification myself; a paper will be written only for results that turn out to be correct and new.

Pointers to published work, especially where a problem or partial result is already known, are very welcome.

## Status at a glance

*Last updated: 2026-11-30.*

$P_n$ denotes a positive answer to Problem $n$. "Known before" lists published results; "Claimed in the notes" lists what the AI-generated notes add, which is unverified.

| No. | Claimed answer | Known before | Claimed in the notes (unverified) |
|---|---|---|---|
| 1 | Independent of ZFC | VP $\Rightarrow P_1$ | $`\mathrm{ASC}_\infty`$, $`\Pi_2\text{-}\mathrm{strong}_\infty \Rightarrow P_1 \Rightarrow M_\infty`$ |
| 2(a) | Independent of ZFC | VP $`\Rightarrow P_{2a} \Rightarrow M_\infty`$ | WVP $`\Rightarrow P_{2a}`$ |
| 2(b) | Independent of ZFC | VP $`\Rightarrow P_{2b}`$ | WVP $`\Rightarrow P_{2b} \Rightarrow M_\infty`$ |
| 3 | False | — | $`\neg P_3`$ in ZFC |
| 4 | Independent of ZFC | WVP $`\Rightarrow P_4`$ | $`M_\infty \Rightarrow P_4`$; $`\neg P_4`$ in $L$ without inaccessibles |
| 5(a) | Equivalent to WVP | $`P_{5a} \Leftrightarrow`$ WVP (Przeździecki) | — |
| 5(b) | Equivalent to WVP | WVP $`\Rightarrow P_{5b}`$ | $`P_{5b} \Rightarrow P_{5a}`$ (elementary), so $`P_{5b} \Leftrightarrow`$ WVP |
| 6 | Equivalent to VP | VP $\Rightarrow P_6 \Rightarrow$ WVP | $P_6 \Rightarrow$ VP |
| 7 | Independent of ZFC | WVP $\Rightarrow P_7$ (book, Wilson) | $`\mathrm{ASC}_\infty \Rightarrow P_7 \Rightarrow M_\infty`$ |
| 8(a) | False | $\neg P_{8a}$ follows from AHS, Rem. 9.26 | — |
| 8(b) | False | — | $\neg P_{8b}$ in ZFC; CompHaus version $\Leftrightarrow$ VP |
| 9 | Duplicate of No.5 | authors' errata | — |
| 10 | Equivalent to WVP | WVP $\Rightarrow P_{10}$ | $P_{10} \Rightarrow$ WVP |
| 11(a) | True | VP $\Rightarrow P_{11a}$ | $P_{11a}$ in ZFC (directly from the book's Prop. 2.29) |
| 11(b) | Independent of ZFC | $`\mathrm{SC}_\infty \Rightarrow P_{11b} \Rightarrow M_\infty`$ | $`\mathrm{ASC}_\infty \Rightarrow P_{11b}`$ |
| 12 | False | $\neg P_{12}$ (Adámek–Hu–Tholen 1996) | — |
| 13 | True | VP, $`\mathrm{SC}_\infty \Rightarrow P_{13}`$ (book; Rosický 1994) | $P_{13}$ in ZFC |
| 14 | Independent of ZFC | — | extendible $\Rightarrow P_{14}$; $\neg P_{14}$ in $L$, $L[A]$ |
| 15 | Equivalent to "no uncountable measurable cardinal" | $P_{15} \Leftrightarrow$ no uncountable measurable (Adámek–Rosický 1995; AJMR 1997) | — |
| 16(1) | False | WVP $\not\Rightarrow$ VP (Wilson) | — |
| 16(2) | False | WVP $\Leftrightarrow$ "Ord is Woodin" (Wilson), so $M_\infty \not\Rightarrow$ WVP | — |

In $A \Rightarrow P_n \Rightarrow B$, the hypothesis $A$ is an upper bound (it gives a positive answer) and $B$ is a lower bound (a positive answer implies it).
Implications that follow from others in the same row are omitted; for example, WVP $\Rightarrow P_1$ follows from $`\Pi_2\text{-}\mathrm{strong}_\infty \Rightarrow P_1`$, since WVP implies $`\Pi_2\text{-}\mathrm{strong}_\infty`$.
$M_\infty$, $`\mathrm{SC}_\infty`$, $`\mathrm{ASC}_\infty`$, $`\Pi_2\text{-}\mathrm{strong}_\infty`$: a proper class of measurable, strongly compact, almost strongly compact, $\Pi_2$-strong cardinals.
VP = Vopěnka's principle, WVP = weak Vopěnka's principle, LP = locally presentable, AHS = Adámek–Herrlich–Strecker, AJMR = Adámek–Johnstone–Makowsky–Rosický.
The literature review is incomplete: some items in the last column may already be known, and some may be wrong.

## Problem by problem

*Note: Bibliographic references below are still being compiled and may be incomplete.*

**No.1.** *(Summary)* Is every small-orthogonality class in the dual of an LP category reflective? Equivalently, is the class of objects coorthogonal to a *set* of morphisms always coreflective?
- **Literature:** "Yes under VP" is remarked in the book (p. 295).
- **AI notes (unverified):** Claim independence from ZFC, with a lower bound of a proper class of measurable cardinals (giving a negative answer in $V=L$ and $L[U]$) and upper bounds of WVP, a proper class of almost strongly compact cardinals, or a proper class of $\Pi_2$-strong cardinals. Exact strength remains open in the notes.

**No.2.** *(Summary)* Is each orthogonality class in the dual of an LP category (a) reflective, or (b) an intersection of two full reflective subcategories? (Test morphisms may form a proper class.) Subcategories are read as replete (closed under isomorphisms). Without this, (b) holds trivially; see [No.2/README.md](No.2/README.md).
- **Literature:** The book (p. 295) notes that the affirmative answer to (a) lies between VP and $\neg$(M), where (M) says the measurable cardinals form a set: under (M), $`\mathbf{Gra}^{op}`$ has a non-reflective orthogonality class. So (a) is already known to be independent of ZFC, and "yes under VP" holds for both (a) and (b).
- **AI notes (unverified):** Address (b), and claim independence from ZFC with a lower bound of a proper class of measurable cardinals (claiming a counterexample when no uncountable measurable cardinal exists) and an upper bound of WVP (obtained by claiming (a) under WVP).

**No.3.** *(Summary)* Can the definition of a locally generated category be stated without co-wellpoweredness? More precisely, is every cocomplete category with a strong generator formed by generated objects LP?
- **Literature:** Börger–Tholen (1990), Ex. 4.3, is a related construction; a full literature check is pending.
- **AI notes (unverified):** Claim that the answer is no in ZFC, by a counterexample: a category of ordinal-ranked bi-pointed sets. It is cocomplete and has a generated strong generator, but its initial object has a proper class of strong quotients.
  - The counterexample contradicts a density step on p. 296 of the book. The notes therefore labelled it only a candidate.
  - A second AI-generated analysis (2026-11-20) supports the proposed counterexample and identifies a possible gap in the book's argument at that step; neither has been independently verified.
  - If both are right, the book's remark that the answer is yes under VP (p. 295) also fails for the literal statement.
  - The reformulation on p. 296 in terms of reflective subcategories is not refuted; under VP it is true.
  - The notes also give positive answers in some definable special cases.

  None of this has been checked by a human.

**No.4.** *(Summary)* Is every full subcategory of an LP category closed under limits and directed unions reflective?
- **Literature:** "Yes under WVP" is in the book.
- **AI notes (unverified):**
  - A positive answer if there are arbitrarily large measurable cardinals.
  - A definable counterexample in $V=L$ without inaccessible cardinals.
  - A counterexample when "small" is interpreted relative to the first inaccessible universe.

  Together, the first two give independence from ZFC relative to large cardinals. The exact strength remains open. The individual notes do not state the independence explicitly; it is summarized in [No.4/README.md](No.4/README.md).

**No.5.** *(Summary)* In $`\mathbf{Ab}`$: (a) is every full subcategory closed under limits reflective? (b) Is every full subcategory closed under products and split subobjects weakly reflective?
- **Literature:** Known; both (a) and (b) are equivalent to WVP. Part (a) is Przeździecki's solution to Isbell's problem. Part (b) follows by combining published results (the book's Thm 6.26 and Rem. 6.27, Wilson, and Casacuberta–Gutiérrez–Rosický) with an elementary step.
- **AI notes (unverified):** Assemble the published results and write out the elementary step for (b).

**No.6.** *(Summary)* In a locally $\lambda$-presentable category, is every full subcategory closed under $\lambda$-directed colimits cone-reflective?
- **Literature:** The book gives "yes under VP" (Cor. 6.7) and "no if WVP fails" (Exercise 6.f).
- **AI notes (unverified):** Upgrade the negative direction to "no if VP fails", by checking that the discrete subcategory in the remark following Cor. 6.7 satisfies the closure condition. This is a short check; with it, the statement is equivalent to VP.

**No.7.** *(Summary)* Is every full subcategory of an LP category closed under products and split subobjects an injectivity class?
- **Literature:** "Yes under WVP" follows from the book (Thm 6.26, Rem. 6.27) together with Wilson's results.
- **AI notes (unverified):** Claim independence from ZFC (exact strength open), proposing a lower bound of arbitrarily large measurable cardinals and an upper bound of arbitrarily large almost strongly compact cardinals. The lower bound comes from a counterexample built on $`\mathrm{End}(\Omega)`$-sets. The $`\mathbf{Ab}`$ example of No.5(b) only gives a counterexample when there is no uncountable measurable cardinal.

**No.8.** *(Summary)* In $`\mathbf{Top}`$: (a) is every full subcategory closed under products and directed colimits an injectivity class? (b) Is every full subcategory closed under limits an orthogonality class?
- **Literature:** Adámek–Herrlich–Strecker, *Abstract and Concrete Categories* (1990), Rem. 9.26, states that every injectivity class containing all connected spaces is all of $`\mathbf{Top}`$. Since connected spaces are closed under products and directed colimits, (a) is false. Whether this has been stated as an answer to the problem has not been checked. A literature check for (b) is pending.
- **AI notes (unverified):** Claim (b) is false in ZFC using a construction based on Koubek's stiff spaces, and claim that the restriction of (b) to compact Hausdorff spaces is equivalent to VP.

**No.9.** Duplicate of No.5, as noted in the authors' [errata](https://math.fel.cvut.cz/en/people/adamekj/corrections.pdf) (last line). See [No.5](No.5/).

**No.10.** *(Summary)* In an LP category, is every injectivity class closed under equalizers an orthogonality class?
- **Literature:** "Yes under WVP" follows from the book's Thm 6.22.
- **AI notes (unverified):** Claim equivalence to WVP, attempting the converse via Przeździecki's non-reflective orthogonality class in $`\mathbf{Ab}`$.

**No.11.** *(Summary)* (a) Is each accessible category co-wellpowered with respect to strong epimorphisms? (b) What is the precise status of the statement "every accessible category is co-wellpowered"?
- **Literature:** For (a), the book only notes "yes under VP" (Cor. 6.8). For (b), known bounds are a proper class of measurable cardinals from below (the book, Ex. A.19) and a proper class of strongly compact cardinals from above (Makkai–Paré; Bagaria–Casacuberta–Mathias–Rosický).
- **AI notes (unverified):** Observe that (a) is true in ZFC, following directly from the book's Prop. 2.29 and the remark after Thm 2.33; whether this is stated in the literature has not been checked. For (b), independence from ZFC already follows from the known bounds; the exact strength remains open. The notes claim an improved upper bound of arbitrarily large almost strongly compact cardinals.

**No.12.** *(Summary)* In a $\lambda$-accessible category, is every $\lambda$-pure morphism a regular monomorphism?
- **Literature:** Known to be false in ZFC (Adámek–Hu–Tholen, 1996).
- **AI notes (unverified):** Record the known negative answer.

**No.13.** *(Summary)* Is every complete, axiomatizable category LP? (Here axiomatizable means equivalent to the category of models of a theory in some $L_{\lambda\lambda}$, with all homomorphisms.)
- **Literature:** The book notes that the answer is yes under VP, and yes under arbitrarily large compact cardinals (Rosický, 1994).
- **AI notes (unverified):** Claim a proof in ZFC.
  - The proof reduces the problem to a statement about presheaf categories: a full subcategory that is closed under limits and axiomatizable in some $L_{\lambda\lambda}$ is closed under $\kappa$-directed colimits for some $\kappa$. No large cardinals, ultrafilters, or compactness are used.

**No.14.** *(Summary)* Find a large accessible category $T$ that has a faithful accessible functor into an arbitrary accessible category.
- **Literature:** Literature check pending.
- **AI notes (unverified):** Interpret the target categories as large accessible categories and ask whether such a $T$ exists. Based on two unverified proof drafts, the notes claim independence from ZFC—specifically, no in $L$, in $L[A]$ for any set $A$, and in certain forcing extensions, and yes from one extendible cardinal.

**No.15.** *(Summary)* Is every finitely accessible category sketchable by a finite sketch? (Following later papers, "finite sketch" is read as a finitary sketch, where every specified diagram is finite; if the entire sketch must be finite data, the answer is no in ZFC by counting.)
- **Literature:** Known to be equivalent to "there is no uncountable measurable cardinal" (Adámek–Rosický, 1995; Adámek–Johnstone–Makowsky–Rosický, 1997).
- **AI notes (unverified):** Include an unverified attempt at an alternative derivation of the negative direction.

**No.16.** *(Summary)* (1) Is VP equivalent to WVP? (2) Is the existence of arbitrarily large measurable cardinals equivalent to WVP?
- **Literature:** Known to be no to both questions. (1) is answered in T. M. Wilson, *Weak Vopěnka's Principle does not imply Vopěnka's Principle* (Adv. Math., 2020). (2) is answered in T. M. Wilson, *The large cardinal strength of Weak Vopěnka's Principle* (arXiv:1907.00284), which shows that WVP is equivalent to "$`\mathrm{Ord}`$ is Woodin".
- **AI notes:** None. [No.16](No.16/) only lists the published references.

## Repository layout

- **`lean/`**: Lean 4 (`v4.36.0`) + Mathlib formalization of 22 `lake comparator`-verified targets covering the object-level results of Problems I–XV (zero `sorry`s, standard axioms only); see [`lean/README.md`](lean/README.md) for the exact scope, external `Prop` hypotheses, and metamathematical exclusions.
- `No.N/`: raw notes generated while prompting AI systems on Problem $N$. They are kept as originally generated (mostly in Japanese) for full disclosure of the initial AI-assisted phase, before translation, filtering, or human verification. Where present, `No.N/README.md` summarizes the state of that folder. Older files may be superseded by newer ones.
- Some folders contain small Python scripts used for finite checks.

## AI Usage and How This Was Produced

- **AI systems used** (many problems involved multiple systems across stages):
  - **Mathematical exploration & proof drafting:**
    - ChatGPT Pro: No.1–4
    - Codex (`GPT-6`, `GPT-6.2 Astra`): No.1, 2, 4–8, 10–14, and literature summary for No.15
    - Claude (`Fable 5.2`, `Opus 5.5`): No.14, literature summary for No.16, initial README draft, and cross-checking arguments for gaps
  - **Preprint synthesis & LaTeX editing:** Claude and Gemini (unifying shared lemmas, English/Japanese exposition, tables, diagrams, and typography)
  - **Lean 4 formalization (`lean/`, 22/22 `lake comparator` targets PASS):** Gemini (architecture, `LPAC/Defs/`, frozen `LPAC/Challenges/`, proof blueprints, and `lake comparator` auditing) orchestrating Codex (`gpt-6.2-sol`, reasoning effort `high`, writing proof implementations in `LPAC/Solutions/` and `LPAC/Shared/`)
- **Human role:** Problem framing, prompting, deciding research/verification priorities and exposition choices, and curating the repository. Independent line-by-line human peer review of the unformalized metamathematical/forcing arguments and a complete literature check are still pending.
- **Verification & transparency:** Raw exploratory notes (`No.N/`), Lean 4 proof sources (`lean/`), and revision history are archived openly. All 22 object-level Lean targets are kernel-checked by `lake comparator` against only Lean's standard three axioms (`propext`, `Quot.sound`, `Classical.choice`) with zero `sorry`s; see [`lean/README.md`](lean/README.md) for the exact external `Prop` hypotheses and metamathematical exclusions.

## Roadmap

- [ ] Complete the literature survey for all 16 problems and ensure all published results are properly credited
- [ ] Complete bibliographic details
- [ ] Carry out thorough human verification (or refutation) of the main AI-generated arguments
- [x] Formalize the object-level results in Lean 4 with `lake comparator` verification ([`lean/`](lean/README.md), 22/22 targets PASS)
- [ ] Prepare a paper (in English) **only** for results that survive full human verification and are confirmed to be new

## License and third-party rights

Original content generated for this repository (notes, scripts, and repository documentation, to the extent eligible) is dedicated to the public domain under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/). See [LICENSE](LICENSE).

**Exclusion:** Problem statements, quotations, and summaries derived from J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories* (Cambridge University Press, 1994), as well as references to other cited publications, are **not** covered by CC0 1.0. All rights to those works remain with their respective authors and publishers.
