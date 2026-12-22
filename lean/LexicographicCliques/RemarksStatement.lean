import LexicographicCliques.Statement
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# The remarks in Section 5 of the paper: statements

This file has definitions only. It was committed before the proofs. The remarks are `TenPointTheorem`,
`SteinerTheorem`, `AffinePlaneTheorem` and `ElevenPointTheorem`.
-/

namespace LexicographicCliques

namespace Hypergraph

variable {r : ℕ} {W : Type*}

/-! ## A triple system on ten points -/

/-- The second lexicographic power of a single edge with three points. Three words of length two form an
edge if their first letters are all different, or if they are all equal. (Then the second letters
are all different.) -/
def square : Hypergraph 3 (Fin 3 × Fin 3) where
  edges := {e | e.card = 3 ∧ ((∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.1 ≠ y.1) ∨ ∀ x ∈ e, ∀ y ∈ e, x.1 = y.1)}
  card_edge _ h := h.1

/-- The doubling of the pair `u, v` in a triple system `H`, as in Definition 3.5 of Conlon, He, Nie and
Post, arXiv:2610.14829. The edges with both `u` and `v` are deleted, `u` gets a copy `u'`, and `u u' v`
becomes an edge. The new point `u'` is `none`. -/
def doubling [DecidableEq W] (H : Hypergraph 3 W) (u v : W) (huv : u ≠ v) :
    Hypergraph 3 (Option W) where
  edges := {e | (∃ f ∈ H.edges, ¬ (u ∈ f ∧ v ∈ f) ∧
      (e = f.map .some ∨ u ∈ f ∧ e = insert none ((f.erase u).map .some))) ∨
    e = {some u, none, some v}}
  card_edge := by
    rintro e (⟨f, hf, -, rfl | ⟨hu, rfl⟩⟩ | rfl)
    · rw [Finset.card_map, H.card_edge f hf]
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_erase_of_mem hu,
        H.card_edge f hf]
    · simp [Finset.card_insert_of_notMem, huv]

/-- The triple system `T` on ten points. In the paper the words `(0, 0)` and `(1, 0)` are `11` and `21`. -/
def tenPoints : Hypergraph 3 (Option (Fin 3 × Fin 3)) :=
  square.doubling (0, 0) (1, 0) (by decide)

/-! ## Steiner systems -/

/-- A Steiner system: every two points lie in exactly one common edge. -/
def IsSteiner (H : Hypergraph r W) : Prop :=
  ∀ v w : W, v ≠ w → ∃! e, e ∈ H.edges ∧ v ∈ e ∧ w ∈ e

/-- The affine plane of order three. Three points form a line if their sum is zero. -/
def affinePlane : Hypergraph 3 (Fin 3 × Fin 3) where
  edges := {e | e.card = 3 ∧ ∑ x ∈ e, x = 0}
  card_edge _ h := h.1

/-! ## A triple system on eleven points -/

/-- The triple system on the points `0, …, 10` in the paper. -/
def elevenPoints : Hypergraph 3 (Fin 11) where
  edges := {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {4, 5, 6}, {3, 5, 7}, {1, 6, 8}, {0, 7, 9}, {5, 9, 10},
    {2, 6, 9}, {7, 8, 10}}
  card_edge := by
    rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

end Hypergraph

open Hypergraph

/-- **Ten points.** `T` arises by one doubling from a triple system that embeds in a lexicographic power of
an edge. It covers pairs and does not embed in such a power itself. -/
def TenPointTheorem : Prop :=
  square.IsLexicographic (edge 3) ∧ tenPoints.CoversPairs ∧ ¬ tenPoints.IsLexicographic (edge 3)

/-- **Steiner systems.** If a Steiner system with edges of size `r ≥ 3` embeds in a lexicographic power of an
edge, then the number of its points is a power of `r`. -/
def SteinerTheorem : Prop :=
  ∀ (r : ℕ) (W : Type) [Finite W] [Nonempty W] (H : Hypergraph r W), 3 ≤ r → H.IsSteiner →
    H.IsLexicographic (edge r) → ∃ k : ℕ, Nat.card W = r ^ k

/-- **The affine plane of order three** is a Steiner system that embeds in a lexicographic power of an
edge. -/
def AffinePlaneTheorem : Prop :=
  affinePlane.IsSteiner ∧ affinePlane.IsLexicographic (edge 3)

/-- **Eleven points.** This triple system does not embed in a lexicographic power of an edge, but it is
locally lexicographic. -/
def ElevenPointTheorem : Prop :=
  ¬ elevenPoints.IsLexicographic (edge 3) ∧ elevenPoints.IsLocallyLexicographic (edge 3)

end LexicographicCliques
