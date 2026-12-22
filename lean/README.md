# Lean proof: graphs with lexicographic cliques, and hypergraph Ramsey numbers

Lean 4 and Mathlib v4.37.0-rc2. Everything stated in [Statement.lean](LexicographicCliques/Statement.lean) and [RemarksStatement.lean](LexicographicCliques/RemarksStatement.lean) is proved.

| Lean theorem | Says |
| --- | --- |
| `hostTheorem` | For a finite set `Q` of at least two roles there are graphs with roles on `exp (c (log n)² / log log n)` points in which every `n` points contain a complete graph with all roles, and every clique is lexicographic |
| `hypergraphTheorem` | For an `r`-uniform template `F` there are `r`-uniform hypergraphs of this size, locally lexicographic over `F`, in which every `n` points contain an induced copy of `F`. Every `H` that covers pairs and has a copy in them embeds in a lexicographic power of `F` |
| `ramseyTheorem` | `R(H, n) ≥ exp (c (log n)² / log log n)` for every `H` that is not locally lexicographic over one edge, uniformly in `H` |
| `pairTheorem` | The same for every `H` that covers pairs and embeds in no lexicographic power of one edge |
| `fanoTheorem` | The same for the Fano plane minus a line |
| `tenPointTheorem` | The triple system `T` of Section 5 covers pairs and embeds in no lexicographic power of an edge. It arises by one doubling from a triple system that does |
| `steinerTheorem` | A Steiner system with edges of size `r ≥ 3` that embeds in a lexicographic power of an edge has `r ^ k` points for some `k` |
| `affinePlaneTheorem` | The affine plane of order three is a Steiner system that embeds in such a power |
| `elevenPointTheorem` | The triple system on eleven points in Section 5 embeds in no such power, but is locally lexicographic |

The upper bounds of Conlon, He, Nie and Post, for the Fano plane minus a line, for the Fano plane and for `T`, are not part of the formal proof.

## What to read

`Statement.lean` and `RemarksStatement.lean` have definitions only. They were written before the proofs and have not changed since. `H.Arrows n N` says that every `r`-uniform hypergraph on `N` points contains a copy of `H` or `n` points without an edge. `R(H, n)` is the least such `N`, so `ramseyTheorem`, `pairTheorem` and `fanoTheorem` bound it from below.

## What is trusted

The definitions in `Statement.lean` and `RemarksStatement.lean`, the Lean kernel and Mathlib. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`. Some finite checks are evaluated by the kernel itself (`decide +kernel`).

## Files

| File | Contents |
| --- | --- |
| `LexicographicCliques/Cliques` | The clique lemma and the host theorem |
| `LexicographicCliques/Hypergraphs` | The hypergraph theorems and the Fano plane minus a line |
| `LexicographicCliques/Remarks` | The remarks of Section 5 |
| `LexicographicCliques/Audit`, `LexicographicCliques/RemarksAudit` | Statements and axioms |
| `ErdosHajnal/` | The random construction, `constructionTheorem`, copied without changes from the paper on the Erdős–Hajnal problems by the same author |

## Check

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
```

This is a clean build with warnings as errors, a comparison with [audit.txt](audit.txt) and a second pass through the kernel. Without a prebuilt Mathlib use `lake exe cache get && lake build`.

AI systems wrote this proof. No person has checked it. The code is under the [MIT license](LICENSE).
