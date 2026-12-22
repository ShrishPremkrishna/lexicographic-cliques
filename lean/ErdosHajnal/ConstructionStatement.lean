import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The construction: statement

This file has definitions only. It joins the two halves of the proof and was committed before both.
`ConstructionTheorem` contains everything that is random. The theorems in `Statement.lean` follow
from it without any further use of probability.
-/

open Filter

namespace ErdosHajnal

/-- A partial labelling of the pairs of points with `s` labels. The label of `(y, x)` is obtained from the
label of `(x, y)` by the map `bar`. The value `none` means that the pair has no label. Edge colourings
have `bar = id`. For oriented graphs `bar` exchanges two labels, the two directions of an arc. -/
structure Labelling {s : ℕ} (bar : Fin s → Fin s) (V : Type*) where
  label : V → V → Option (Fin s)
  symm : ∀ x y, label y x = (label x y).map bar
  loopless : ∀ x, label x x = none

/-- **The construction.** Let `Q` be a labelling of `q ≥ 2` points. For some `c > 0` and all large `n`
there are `N ≥ exp (c (log n)² / log log n)` points `x`, each with

* a word `b x` of length `L` over an alphabet of `m` letters,
* a role `ρ S x` among the points of `Q`, for every set `S` of positions,
* a symbol `ξ i v x`, which is a label, for every position `i` and letter `v`,

such that every `n` points contain points `x a`, for the points `a` of `Q`, with the following property
for some set `S`. The words of any two of them agree exactly in the positions in `S`. The role of `x a`
for `S` is `a`. If the pair `(a, a')` has the label `σ` in `Q`, then in every position `i` outside `S` the
symbol of `x a'` for the letter of `x a` is `σ`. -/
def ConstructionTheorem : Prop :=
  ∀ (s q : ℕ) (bar : Fin s → Fin s) (Q : Labelling bar (Fin q)), 1 ≤ s → 2 ≤ q →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ (N L m : ℕ) (b : Fin N → Fin L → Fin m)
      (ρ : Finset (Fin L) → Fin N → Fin q) (ξ : Fin L → Fin m → Fin N → Fin s),
      Real.exp (c * Real.log n ^ 2 / Real.log (Real.log n)) ≤ N ∧
      ∀ A : Finset (Fin N), A.card = n → ∃ (S : Finset (Fin L)) (x : Fin q → Fin N),
        (∀ a, x a ∈ A ∧ ρ S (x a) = a) ∧
        (∀ a a', a ≠ a' → ∀ i, b (x a) i = b (x a') i ↔ i ∈ S) ∧
        ∀ a a' σ, Q.label a a' = some σ → ∀ i ∉ S, ξ i (b (x a) i) (x a') = σ

end ErdosHajnal
