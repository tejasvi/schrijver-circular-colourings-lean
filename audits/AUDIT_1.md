# Audit 1: `SGCirc` (Lean) vs. Section 5 of "Circular chromatic numbers of some small iterated Mycielskians and Schrijver graphs" (version 2)

This is an independent, read-only text review, done on 2026-12-22. I built nothing. I ran no `lake`, no `lean`, no Python and no project scripts, and I downloaded nothing. No statement from these files went to any external service. Apart from reading and searching files, I used only `md5sum`/`sha256sum`, which are read-only checksum tools. I used them to pin the files I reviewed and to compare the sha256 values cited in `Data.lean` with the JSON files. As instructed, I took Lean's acceptance of the proofs and the reported axiom output as given.

Files reviewed (md5; unchanged between 13:31 and 13:34 UTC):

| file | md5 |
|---|---|
| `main.tex` | `f389b25dc666649694cfeea5f1e56e54` |
| `SGCrit/Spec.lean` (vendored) | `2c388571c10fd189b7e51f46977546d8` |
| `SGCrit/Basic.lean` (vendored) | `927a3b75097ad3f461beedd305e874d4` |
| `SGCirc/Spec.lean` | `8c3dfb5094bcd968cf5b4ff2827609be` |
| `SGCirc/Data.lean` | `461d6ad619754084746be3a2f7a53cc9` |
| `SGCirc/Circ.lean` | `372de79a2b829b5992efaf1b7b9ca8aa` |
| `SGCirc/Delta.lean` | `6ed4d7fd37da036d4778031c1dfacbc5` |
| `SGCirc/PQ.lean` | `087b73016d8053b4501830a99629ac19` |
| `SGCirc/Check.lean` | `fb1b69a72f787aa935b7c58b079f1ac2` |
| `SGCirc/Colourings.lean` | `225833e26aab061aa39603a30277ff33` |
| `SGCirc/Main.lean` | `173e88d4a05a10184bf34174065973ad` |
| `SGCirc.lean` | `7fa35e77d2d6c424516e568942c0083a` |
| `AxiomsCheck/SGCircAxioms.lean` | `0ed2fd55953a1749408a5a00112e77ab` |
| `lakefile.toml` / `lean-toolchain` | `53b98250aeef26148bdfbea92318aee4` / `e5eec29c8fde3c9ce64c115f675e21a3` |

## Summary

**Verdict: SOUND WITH FIXES.** There are no MUST findings. The three SHOULD fixes are docstring and packaging wording only. No statement or proof needs to change.

- **Definitions (Q1).** `circDist`, `IsCircColouring`/`CircColourable`, `circChromaticNumber`, `tightArc`, `TightAcyclic`, `CircEqChrom` and `IsThreshold` match the paper (main.tex:46, :80, :153) and the standard notions. Degenerate cases (p = 0, `sInf ∅`, edgeless or empty graphs, p = 2q) are never reached by any statement, or they are handled. No statement is vacuous or true for a wrong reason.
- **Statements (Q2).** All six items match the paper. Apart from the agreed exclusions, none is weaker. None is stronger, except that the docstring label "Theorem 5.4" overstates what is covered (finding 1).
- **Checker (Q3).** It is sound. `coverOK` ranges over every m < 2^n. Soundness needs only "every vertex mask passes `validMask`", and that is proved. `tableColouring` is total. Duplicate or extra table entries and colours ≥ p cannot break soundness.
- **Named input (Q4).** `premise_LS` is used only as the lower bound χ ≥ t, for (2k+3, k) with k ≥ 3 and (2k+5, k) with k ≥ 4. Both are instances of Schrijver's theorem, so the input is true in every case where it is used.
- **Documentation (Q5).** No internal vocabulary, names, AI references or local paths appear in any `SGCirc` file. "premise-free" and "named premise" do not occur. Findings 1–3 are wording fixes.
- **Release (Q6).** Packaging files are missing (finding 10).

### Checked by hand

- **Table 2 = `table93`.** I decoded all 30 entries of `Data.lean:15-19` (bitmask over positions 0..8, paper +1) against main.tex:167-185. They are identical, colour by colour. So the kernel checks the paper's own Table 2, not just some (9,2)-colouring.
- **The other tables.** I spot-checked `table134`, `table114` and `table135` against the JSON files (0-based sets) and found no mismatch. The entry counts are 30, 182, 55 and 91, which equal |V(SG(n,k))| = n/(n−k)·C(n−k,k). Every colour is below p.
- **sha256 values.** The values cited at `Data.lean:13-14, 21-22, 48-49, 59-60` match `sha256sum` of the four JSON files.
- **"83 arcs" (`Data.lean:75`).** I counted the disjoint pairs between colour classes a and a+9 (mod 38) of the SG(13,5) colouring by hand. There are 83, so the docstring is correct.
- **Vendored files.** `SGCrit/Spec.lean` and `SGCrit/Basic.lean` are byte-identical to the SGCrit release copies (sha256 `8afebd3c…` and `c0faea48…`, as listed in that record's `SHA256SUMS`). `Spec.lean` differs from the file set frozen in that record's audit response (`065c18e7…`) only by the release rewording ("named input"), which that response documents. `SGCirc` uses only `SG`, `SGVert`, `CycIndep`, `cycSucc`, `premise_LS`, `cycSucc_val_of_lt` and `cycSucc_val_of_eq`, and it uses them correctly. Adjacency is `U ≠ W ∧ Disjoint`: `delta_adj` proves both parts, and the checker needs only `Disjoint`.

### Q1: definitions in detail

- **`circDist` (`Spec.lean:22`).** For a, b < p it equals |a−b|_p. Every use has a, b < p: colours are `Fin p` values, and the checker reduces table colours mod p with p > 0 (`Check.lean:153,158`). For p = 0 the formula is degenerate, but `Fin 0` is empty, and every theorem has either p ≥ 2q ≥ 2 or `hp : 0 < p`.
- **`CircColourable` (`Spec.lean:29-30`).** It has no p ≥ 2q condition of its own. Every use either adds that condition (`Spec.lean:35, 63`) or uses the concrete pairs (9,2), (13,2), (13,3) and (38,9).
- **`circChromaticNumber` (`Spec.lean:34-35`).** It is the infimum over exactly the paper's set.
  - The set is bounded below by 0 (`Circ.lean:137`).
  - It is nonempty for every finite graph, by a (2N+2,1)-colouring (`Circ.lean:142`). `SGVert n k` is finite and `stmt_pq_if` assumes `Fintype`, so on every graph that a statement involves this is the usual χ_c (min = inf).
  - The junk value `sInf ∅ = 0` occurs only for graphs with no (p,q)-colouring at all, and no statement involves one.
  - Every upper bound is proved by exhibiting a member of the set (`csInf_le`, `Circ.lean:149`), never through the junk value.
  - An edgeless graph gets 2, as under the paper's definition. The edge hypothesis of `stmt_pq_if` is therefore necessary (an edgeless G with (p,q) = (2,1) would otherwise give 2 < 2), and it is present.
- **`tightArc` and `TightAcyclic` (`Spec.lean:39-44`).**
  - `tightArc` is the paper's D_c, and for q = 1 it is the tight digraph of Lemma 2.1.
  - "Acyclic" means that no vertex has a nonempty `TransGen` path to itself.
  - For p = 2q, an edge at distance q gives arcs both ways. `two_mul_lt_of_acyclic` (`PQ.lean:125`) handles this, as main.tex:160 does.
- **`CircEqChrom` and `IsThreshold` (`Spec.lean:89-95`).** For n < 2k, SG(n,k) is empty (χ = 0, χ_c = 2), so `CircEqChrom` fails there. This cannot move the least threshold for k ≥ 2, which exceeds 2k+1 anyway because SG(2k+1,k) = C_{2k+1}. So the least n₀ with `IsThreshold k n₀` is the paper's n(k).

### Q2: statement fidelity in detail

- **Lemma 5.1 (`Spec.lean:49-53`).**
  - Reindexing (n, k) ↦ (n+2, k+1) turns the paper's k ≥ 2 and n ≥ 2k into `1 ≤ k` and `2 * k ≤ n`.
  - In the image formula, `Fin.castLEEmb` preserves values and `max'` uses the order of `Fin`. Under the shift by one of both 1..n and 1..n−2, the formula is exactly δ(S) = S∖{max S} (main.tex:146).
  - Every U is nonempty, so the formula determines δ. The existential is therefore not weaker than the paper.
  - The stability claim of the paper's proof is the typing `δ U : SGVert n k`.
  - `delta_thm` never uses `2k ≤ n` (`Delta.lean:132`). This is harmless, because the domain is empty when n < 2k.
- **Monotonicity of Lemma 5.1 (`Spec.lean:56-58`).** This is exactly "non-increasing in k ≥ 1 for fixed t ≥ 2". Since t ≥ 2, the natural-number subtraction in `2 * k + t - 2` never truncates.
- **Lemma 5.2 "if" (`Spec.lean:62-64`).** The hypotheses are those of main.tex:156: at least one edge and p ≥ 2q ≥ 2, with finiteness made explicit. The proof follows main.tex:160: F = Mc + ρ, giving an (Mp, Mq+1)-colouring, where ρ(v) is the number of vertices from which v is reachable.
- **Theorem 5.3, upper part, and Table 2 (`Spec.lean:68-70`).** These match main.tex:188, minus the agreed exclusions. The step "< 5" is arithmetic.
- **Theorem 5.4 (`Spec.lean:74-76`).** This matches main.tex:199 except for the excluded clause "= 7 for k ≤ 2" (see finding 1).
- **After Theorem 5.4 (`Spec.lean:81-86`).** All claims of main.tex:206 are present:
  - the (13,3)-colouring of SG(11,4) = SG(2·4+3, 4);
  - the (38,9)-colouring of SG(13,5) = SG(2·5+3, 5) with acyclic D_c;
  - χ_c(SG(11,4)) ≤ 13/3 and χ_c(SG(13,5)) < 38/9;
  - the families k ≥ 4 (≤ 13/3) and k ≥ 5 (< 38/9). The strict bound is carried along the family by `delta_mono` at t = 5 (`Main.lean:79-87`).
- **Corollary 5.5 (`Spec.lean:99-101`).** The statement says that every threshold satisfies the paper's bound. This is equivalent to the paper's bound on n(k) whenever n(k) exists. The proof (`Main.lean:90-116`) is the paper's argument (main.tex:213), with χ ≥ t supplied by `premise_LS`.
- **Numerals.** All numerals (`9 / 2`, `13 / 3`, `38 / 9`, …) are elaborated in ℝ against a real left-hand side. With ℕ division every one of these bounds would be false, since each is at most t−1.

## Findings

**1. SHOULD: the "Theorem 5.4" docstrings do not say that its k ≤ 2 clause is not formalized.**
- **Where.** `SGCirc/Spec.lean:72` ("Theorem 5.4: …") and `SGCirc/Main.lean:50` ("Theorem 5.4.").
- **Problem.** The paper's Theorem 5.4 (main.tex:199) also asserts χ_c(SG(2k+5,k)) = 7 for k ≤ 2. `stmt_thm54` does not contain this clause, by the agreed exclusion. The parallel result is labelled "upper bounds" (`Spec.lean:66`, `Main.lean:38`) and named `stmt_thm53_upper`. The asymmetry suggests that Theorem 5.4 is covered in full.
- **Fix.**
  - `Spec.lean:72`: "Theorem 5.4, upper bounds (the clause χ_c(SG(2k+5,k)) = 7 for k ≤ 2 is not formalized): …".
  - `Main.lean:50`: "Theorem 5.4, upper bounds."
  - Optionally, rename the pair to `stmt_thm54_upper`/`thm54_upper` and update `Main.lean:10` and `AxiomsCheck/SGCircAxioms.lean:9`.

**2. SHOULD: the module header of `Spec.lean` should give the exact title, the scope, and where the proofs are.**
- **Where.** `SGCirc/Spec.lean:9-10`.
- **Problem (a), title.** The header calls the paper "the paper on the circular chromatic number of Mycielski graphs and Schrijver graphs (version 2)". Its title is "Circular chromatic numbers of some small iterated Mycielskians and Schrijver graphs" (main.tex:30).
- **Problem (b), scope.** Nothing in the Lean says what is not formalized. A reader can learn this only by comparing the statements with the paper.
- **Problem (c), proofs.** The header says "The proofs are in `SGCirc.Main`". In fact `delta_thm` and `delta_mono` are in `SGCirc.Delta` and `pq_if` is in `SGCirc.PQ`, as `Main.lean:8-9` says.
- **Fix.**
  - Cite the exact title and its version.
  - Add: "Not formalized: the equality χ_c(SG(9,3)) = 9/2, which needs the refutation of (22,5)-colourings, certified by a DRAT proof; the clauses for k ≤ 2 in Theorems 5.3 and 5.4 (K_5, K_7 and Lih–Liu); the 'only if' direction of Lemma 5.2; Conjecture 5.6."
  - Replace the last sentence with "The proofs are in `SGCirc.Delta`, `SGCirc.PQ` and `SGCirc.Main`."

**3. SHOULD: the vendored `SGCrit` files point to material that is not in this package.**
- **Where.** `SGCrit/Spec.lean:7-8` says "This file states Theorem 1.1 of the note … The proofs are in `SGCrit.Main`". `SGCrit.Main` is not shipped: `lakefile.toml:16` includes only `SGCrit.Spec` and `SGCrit.Basic`.
- **Problem.** Several definitions are unused here, and the statements among them are not proved here:
  - `stmt_colouring`, `stmt_critical`, `SchrijverBound`, `IsRegular` and `IsCriticalEdge` (`SGCrit/Spec.lean:41-70`);
  - `rot` and `Edge` (`SGCrit/Basic.lean:67-141`, where `Edge` cites "Section 2 of the note").

  A reader of this release therefore meets a dangling module reference and unproved statements from another paper.
- **Fix.** Keep the vendored bytes unchanged. In the header of `SGCirc/Spec.lean` and in the release README, add: "`SGCrit/Spec.lean` and `SGCrit/Basic.lean` are reproduced unchanged from the Lean formalization of the note 'Edges at regular vertices of Schrijver graphs are critical'. This package uses only `SG`, `SGVert`, `CycIndep`, `cycSucc`, `premise_LS` and two `cycSucc` lemmas. The statements `stmt_colouring` and `stmt_critical`, and the module `SGCrit.Main` mentioned there, belong to that formalization and are not part of this package."

**4. NOTE: say when `circChromaticNumber` is the usual χ_c.**
- **Where.** `SGCirc/Spec.lean:32-33`.
- **Suggestion.** Add: "For finite G the set is nonempty (`circSet_nonempty`), and this is the usual χ_c. If G has no (p,q)-colouring at all, the value is `sInf ∅ = 0`. An edgeless G gets 2." No statement reaches these cases (see Q1), but the docstring is where a reader looks for them.

**5. NOTE: `cor55` reads as a bound on n(k) only because thresholds exist.**
- **Where.** `SGCirc/Spec.lean:92-101`.
- **Point.** `∀ n₀, IsThreshold k n₀ → …` would be vacuous if no threshold existed. Existence is the theorem of Hajiabolhassan and Zhu (main.tex:143), which is cited and not formalized. The paper's n(k) presupposes it in the same way. The `premise_LS` hypotheses are true, so they do not make the statement vacuous.
- **Suggestion.** Add to the docstring of `IsThreshold`: "Thresholds exist by Hajiabolhassan and Zhu (2003); this is not formalized here."

**6. NOTE: the `validMask` docstring states an exact characterization, but only one direction is proved.**
- **Where.** `SGCirc/Check.lean:119`.
- **Point.** Only `validMask_maskOf` is proved: every vertex mask passes. That is the only direction soundness needs. The converse is true (I checked by hand: `rotl` is the cyclic rotation of n bits when m < 2^n), but it is not proved.
- **Suggestion.** Append "(only the direction used for soundness, `validMask_maskOf`, is proved)".

**7. NOTE: where `rank135` comes from.**
- **Where.** `SGCirc/Data.lean:4-8`.
- **Point.** "Generated from the four colourings in the ancillary files" also seems to cover `rank135`. That table is not in the ancillary files: it is a topological order of D_c, computed from `table135`.
- **Suggestion.** Add a sentence saying so. The "83 arcs" in `Data.lean:75` is correct by my hand count, but nothing checks it by machine.

**8. NOTE: coverage wording for the README.**
- **Point.** The agreed exclusion "= 5 iff k ≤ 2" is broader than necessary.
  - "χ_c(SG(2k+3,k)) = 5 ⇒ k ≤ 2" is the contrapositive of "k ≥ 3 ⇒ χ_c ≤ 9/2 < 5", and `thm53_upper` proves that.
  - Only "k ≤ 2 ⇒ χ_c = 5" rests on K_5 and Lih–Liu.
  - Likewise, n(3) ≥ 10 and n(4) ≥ 14 (main.tex:216) are the instances k = 3 and k = 4 of `cor55`.
- **Suggestion.** The README may say both.

**9. NOTE: the universe in `stmt_pq_if`.**
- **Where.** `SGCirc/Spec.lean:63`.
- **Point.** It quantifies over `V : Type`, while the other definitions use `Type*`. This is slightly less general than Lemma 5.2, but harmless, since `SGVert n k : Type`.
- **Suggestion.** Either generalize with a universe variable or leave it.

**10. NOTE: release packaging.**
- **Point.** The reviewed folder has no README, LICENSE or `lake-manifest.json`. The SGCrit release ships README, LICENSE, CITATION.cff, SHA256SUMS and VERIFICATION.md.
- **Suggestion.** Ship the same kind of files here.
  - The README should give the coverage (finding 2) and the origin of the vendored files (finding 3).
  - A manifest would pin Mathlib's dependencies, beyond the Mathlib commit already pinned in `lakefile.toml:12`.
