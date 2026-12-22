import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Graphs with lexicographic cliques, and hypergraph Ramsey numbers: statements

This file has definitions only. It was committed before any proof. The theorems of the paper are
`HostTheorem`, `HypergraphTheorem`, `RamseyTheorem`, `PairTheorem` and `FanoTheorem`. All logarithms
are natural. "For all large `n`" is `∀ᶠ n in atTop`.
-/

open Filter

namespace LexicographicCliques

/-! ## Graphs with roles -/

/-- A graph on `V` in which the two points of every edge have different roles in `Q`. The value
`label x y = some (a, c)` means that `x` and `y` are adjacent and that, on this edge, `x` has the role
`a` and `y` has the role `c`. A point may have different roles on different edges. The value `none` means
that `x` and `y` are not adjacent. -/
structure RoleGraph (Q V : Type*) where
  label : V → V → Option (Q × Q)
  symm : ∀ x y a c, label x y = some (a, c) → label y x = some (c, a)
  ne : ∀ x y a c, label x y = some (a, c) → a ≠ c

namespace RoleGraph

variable {Q V : Type*}

/-- Every two points of `C` are adjacent. -/
def IsClique (R : RoleGraph Q V) (C : Set V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ p, R.label x y = some p

/-- `C` is a lexicographic clique: its points have words of some length `m` over `Q` such that, for any
two of them, the roles are the letters in the first position in which the words differ. -/
def IsLexicographic (R : RoleGraph Q V) (C : Set V) : Prop :=
  ∃ (m : ℕ) (word : V → Fin m → Q), ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
    ∃ i : Fin m, (∀ j < i, word x j = word y j) ∧ R.label x y = some (word x i, word y i)

end RoleGraph

/-- **The host.** Let `Q` be a finite set of at least two roles. For some `c > 0` and all large `n` there
is a graph with roles in `Q` on at least `exp (c (log n)² / log log n)` points such that every `n` points
contain a complete graph on points `x a`, `a ∈ Q`, in which `x a` always has the role `a`, and every
clique, of any size, is lexicographic. -/
def HostTheorem : Prop :=
  ∀ (Q : Type) [Finite Q] [Nontrivial Q], ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (N : ℕ) (R : RoleGraph Q (Fin N)),
      Real.exp (c * Real.log n ^ 2 / Real.log (Real.log n)) ≤ N ∧
      (∀ A : Finset (Fin N), A.card = n → ∃ x : Q → Fin N, (∀ a, x a ∈ A) ∧
        ∀ a c, a ≠ c → R.label (x a) (x c) = some (a, c)) ∧
      ∀ C : Set (Fin N), R.IsClique C → R.IsLexicographic C

/-! ## Uniform hypergraphs -/

/-- An `r`-uniform hypergraph: a set of edges, each of which is a set of `r` points. -/
structure Hypergraph (r : ℕ) (V : Type*) where
  edges : Set (Finset V)
  card_edge : ∀ e ∈ edges, e.card = r

namespace Hypergraph

variable {r : ℕ} {U V W : Type*}

/-- `φ` is a copy of `H` in `G`: it maps every edge of `H` to an edge of `G`. -/
def IsCopy (G : Hypergraph r V) (H : Hypergraph r W) (φ : W ↪ V) : Prop :=
  ∀ e ∈ H.edges, e.map φ ∈ G.edges

/-- `φ` is an induced copy of `H` in `G`. -/
def IsInducedCopy (G : Hypergraph r V) (H : Hypergraph r W) (φ : W ↪ V) : Prop :=
  ∀ e : Finset W, e ∈ H.edges ↔ e.map φ ∈ G.edges

/-- Every two points lie in a common edge. Steiner systems are examples. -/
def CoversPairs (H : Hypergraph r W) : Prop :=
  ∀ v w : W, v ≠ w → ∃ e ∈ H.edges, v ∈ e ∧ w ∈ e

/-- `H` embeds in a lexicographic power of `F`: the points of `H` have different words of some length
`m`, whose letters are points of `F`, such that for every edge of `H` the words agree up to some
position, and there the letters form an edge of `F`. -/
def IsLexicographic (H : Hypergraph r W) (F : Hypergraph r U) : Prop :=
  ∃ (m : ℕ) (word : W → Fin m → U), Function.Injective word ∧
    ∀ e ∈ H.edges, ∃ i : Fin m, (∀ x ∈ e, ∀ y ∈ e, ∀ j < i, word x j = word y j) ∧
      ∃ f ∈ F.edges, ∀ u, u ∈ f ↔ ∃ x ∈ e, word x i = u

/-- `H` is locally lexicographic over `F`: there is a graph with roles in `F` on the points of `H` whose
cliques are all lexicographic, such that every edge of `H` is a clique of this graph in which the points
have fixed roles, and these roles form an edge of `F`. -/
def IsLocallyLexicographic (H : Hypergraph r W) (F : Hypergraph r U) : Prop :=
  ∃ R : RoleGraph U W, (∀ C : Set W, R.IsClique C → R.IsLexicographic C) ∧
    ∀ e ∈ H.edges, ∃ g : W → U, (∀ x ∈ e, ∀ y ∈ e, x ≠ y → R.label x y = some (g x, g y)) ∧
      ∃ f ∈ F.edges, ∀ u, u ∈ f ↔ ∃ x ∈ e, g x = u

/-- The hypergraph with `r` points and one edge. -/
def edge (r : ℕ) : Hypergraph r (Fin r) where
  edges := {Finset.univ}
  card_edge := by rintro e rfl; simp

/-- Every `r`-uniform hypergraph on `N` points contains a copy of `H`, or `n` points without an edge.
The Ramsey number `R(H, n)` is the least such `N`. -/
def Arrows (H : Hypergraph r W) (n N : ℕ) : Prop :=
  ∀ G : Hypergraph r (Fin N), (∃ φ : W ↪ Fin N, G.IsCopy H φ) ∨
    ∃ A : Finset (Fin N), A.card = n ∧ ∀ e ∈ G.edges, ¬ e ⊆ A

end Hypergraph

/-- **The hypergraph theorem.** Let `r ≥ 2` and let `F` be a finite `r`-uniform hypergraph with an edge.
For some `c > 0` and all large `n` there is an `r`-uniform hypergraph `G` on at least
`exp (c (log n)² / log log n)` points such that every `n` points contain an induced copy of `F`, and `G`
is locally lexicographic over `F`. Every `H` that covers pairs and has a copy in `G` embeds in a
lexicographic power of `F`. -/
def HypergraphTheorem : Prop :=
  ∀ (r : ℕ) (U : Type) [Finite U] (F : Hypergraph r U), 2 ≤ r → F.edges.Nonempty →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ (N : ℕ) (G : Hypergraph r (Fin N)),
      Real.exp (c * Real.log n ^ 2 / Real.log (Real.log n)) ≤ N ∧
      (∀ A : Finset (Fin N), A.card = n → ∃ φ : U ↪ Fin N, (∀ u, φ u ∈ A) ∧ G.IsInducedCopy F φ) ∧
      G.IsLocallyLexicographic F ∧
      ∀ (W : Type) (H : Hypergraph r W), H.CoversPairs → (∃ φ : W ↪ Fin N, G.IsCopy H φ) →
        H.IsLexicographic F

/-- **Ramsey numbers.** For every `r ≥ 2` there is `c > 0` such that, for all large `n`, every
`r`-uniform `H` that is not locally lexicographic over a single edge satisfies
`R(H, n) ≥ exp (c (log n)² / log log n)`. The bound is uniform in `H`. -/
def RamseyTheorem : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (W : Type) (H : Hypergraph r W),
    ¬ H.IsLocallyLexicographic (Hypergraph.edge r) → ∀ N : ℕ, H.Arrows n N →
      Real.exp (c * Real.log n ^ 2 / Real.log (Real.log n)) ≤ N

/-- **Hypergraphs that cover pairs.** The same bound for every `H` that covers pairs and does not embed in
a lexicographic power of a single edge. -/
def PairTheorem : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (W : Type) (H : Hypergraph r W),
    H.CoversPairs → ¬ H.IsLexicographic (Hypergraph.edge r) → ∀ N : ℕ, H.Arrows n N →
      Real.exp (c * Real.log n ^ 2 / Real.log (Real.log n)) ≤ N

/-- The Fano plane minus a line, with six edges. The points are `1, …, 7`, written as numbers modulo
`7`, so that `7 = 0`. The missing line is `{2, 5, 6}`. -/
def fanoMinus : Hypergraph 3 (Fin 7) where
  edges := {{1, 2, 3}, {1, 4, 5}, {1, 6, 7}, {2, 4, 7}, {3, 4, 6}, {3, 5, 7}}
  card_edge := by
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- **The Fano plane minus a line.** For some `c > 0` and all large `n`,
`R(F⁻, n) ≥ exp (c (log n)² / log log n)`. -/
def FanoTheorem : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, fanoMinus.Arrows n N →
    Real.exp (c * Real.log n ^ 2 / Real.log (Real.log n)) ≤ N

end LexicographicCliques
