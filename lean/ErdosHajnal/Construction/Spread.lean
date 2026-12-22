import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spread sets -/

open Finset

namespace ErdosHajnal

variable {L : ℕ} {V X : Type*} [DecidableEq X]

/-- `W` is spread outside `S`: its words are constant in each coordinate of `S`, and at most a
fraction `D ^ (-|J|)` of them has prescribed letters in the coordinates of `J`, for every `J` disjoint
from `S`. -/
def SpreadSet (b : V → Fin L → X) (D : ℕ) (S : Finset (Fin L)) (W : Finset V) : Prop :=
  (∀ i ∈ S, ∀ x ∈ W, ∀ y ∈ W, b x i = b y i) ∧
    ∀ J, Disjoint J S → ∀ v : Fin L → X, D ^ #J * #{x ∈ W | ∀ i ∈ J, b x i = v i} ≤ #W

variable {b : V → Fin L → X}

/-- Every nonempty set `R` with constant words on `S` contains a large set that is spread outside some
`S' ⊇ S`. -/
lemma exists_spread {D : ℕ} (hD : 1 ≤ D) {S : Finset (Fin L)} {R : Finset V} (hR : R.Nonempty)
    (hS : ∀ i ∈ S, ∀ x ∈ R, ∀ y ∈ R, b x i = b y i) :
    ∃ S', S ⊆ S' ∧ ∃ W ⊆ R, W.Nonempty ∧ SpreadSet b D S' W ∧ #R ≤ D ^ (#S' - #S) * #W := by
  classical
  let cls : Finset (Fin L) → V → Finset V := fun S x => {y ∈ R | ∀ i ∈ S, b y i = b x i}
  obtain ⟨x₀, hx₀⟩ := hR
  -- maximise `D ^ |S'| * |class|`
  obtain ⟨⟨S', x₁⟩, hS', hmax⟩ := ((univ.filter fun S' => S ⊆ S') ×ˢ R).exists_max_image
    (fun z => D ^ #z.1 * #(cls z.1 z.2)) ⟨(S, x₀), by simp [hx₀]⟩
  simp only [mem_product, mem_filter, mem_univ, true_and] at hS' hmax
  refine ⟨S', hS'.1, cls S' x₁, filter_subset _ _, ⟨x₁, mem_filter.mpr ⟨hS'.2, fun _ _ => rfl⟩⟩,
    ⟨?_, ?_⟩, ?_⟩
  · intro i hi x hx y hy
    exact ((mem_filter.mp hx).2 i hi).trans ((mem_filter.mp hy).2 i hi).symm
  · intro J hJ v
    rcases ({x ∈ cls S' x₁ | ∀ i ∈ J, b x i = v i} : Finset V).eq_empty_or_nonempty with h | ⟨x₂, hx₂⟩
    · rw [h]; simp
    obtain ⟨h2, h2v⟩ := mem_filter.mp hx₂
    obtain ⟨h2R, h2S⟩ := mem_filter.mp h2
    have h3 := hmax (S' ∪ J, x₂) ⟨hS'.1.trans subset_union_left, h2R⟩
    have h4 : #{x ∈ cls S' x₁ | ∀ i ∈ J, b x i = v i} ≤ #(cls (S' ∪ J) x₂) := by
      refine card_le_card fun x hx => ?_
      obtain ⟨h5, h5v⟩ := mem_filter.mp hx
      obtain ⟨h5R, h5S⟩ := mem_filter.mp h5
      refine mem_filter.mpr ⟨h5R, fun i hi => ?_⟩
      rcases mem_union.mp hi with hi | hi
      · exact (h5S i hi).trans (h2S i hi).symm
      · exact (h5v i hi).trans (h2v i hi).symm
    simp only [card_union_of_disjoint hJ.symm] at h3
    refine Nat.le_of_mul_le_mul_left (c := D ^ #S') ?_ (Nat.pow_pos hD)
    calc _ = D ^ (#S' + #J) * #{x ∈ cls S' x₁ | ∀ i ∈ J, b x i = v i} := by rw [pow_add]; ring
      _ ≤ D ^ (#S' + #J) * #(cls (S' ∪ J) x₂) := Nat.mul_le_mul_left _ h4
      _ ≤ _ := h3
  · have h2 := hmax (S, x₀) ⟨Subset.rfl, hx₀⟩
    have h3 : cls S x₀ = R := filter_true_of_mem fun x hx i hi => hS i hi x hx x₀ hx₀
    simp only [h3] at h2
    refine Nat.le_of_mul_le_mul_left (c := D ^ #S) ?_ (Nat.pow_pos hD)
    calc D ^ #S * #R ≤ D ^ #S' * #(cls S' x₁) := h2
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (card_le_card hS'.1)]

/-- A partition of most of `Z` into spread sets. Each piece `W` is spread outside some `S' ⊇ S`, and the
fraction `1 / (E D ^ |S' \ S|)` of `Z` at least. At most a fraction `1 / E` of `Z` is left over. -/
lemma exists_coordinate_partition [Fintype V] [DecidableEq V] {D E : ℕ} (hD : 1 ≤ D)
    {S : Finset (Fin L)} {Z : Finset V} (hS : ∀ i ∈ S, ∀ x ∈ Z, ∀ y ∈ Z, b x i = b y i) :
    ∃ 𝒞 : Finset (Finset (Fin L) × Finset V),
      (∀ β ∈ 𝒞, S ⊆ β.1 ∧ β.2 ⊆ Z ∧ SpreadSet b D β.1 β.2 ∧ β.2.Nonempty ∧
        #Z ≤ E * D ^ (#β.1 - #S) * #β.2) ∧
      (∀ β ∈ 𝒞, ∀ β' ∈ 𝒞, β ≠ β' → Disjoint β.2 β'.2) ∧
      E * #Z ≤ E * ∑ β ∈ 𝒞, #β.2 + #Z := by
  classical
  let P : Finset (Finset (Fin L) × Finset V) → Prop := fun 𝒞 =>
    (∀ β ∈ 𝒞, S ⊆ β.1 ∧ β.2 ⊆ Z ∧ SpreadSet b D β.1 β.2 ∧ β.2.Nonempty ∧
        #Z ≤ E * D ^ (#β.1 - #S) * #β.2) ∧
      ∀ β ∈ 𝒞, ∀ β' ∈ 𝒞, β ≠ β' → Disjoint β.2 β'.2
  obtain ⟨𝒞, h𝒞, hmax⟩ := (univ.filter P).exists_max_image card ⟨∅, by simp [P]⟩
  have hP : P 𝒞 := (mem_filter.mp h𝒞).2
  refine ⟨𝒞, hP.1, hP.2, ?_⟩
  set U := 𝒞.biUnion Prod.snd with hU
  have hUZ : U ⊆ Z := biUnion_subset.mpr fun β hβ => (hP.1 β hβ).2.1
  have hUc : #U = ∑ β ∈ 𝒞, #β.2 := card_biUnion hP.2
  have hsplit : #(Z \ U) + #U = #Z := card_sdiff_add_card_eq_card hUZ
  rw [← hUc]
  by_contra! hcon
  have hR : #Z < E * #(Z \ U) := by
    have : E * #Z = E * #(Z \ U) + E * #U := by rw [← mul_add, hsplit]
    omega
  have hRne : (Z \ U).Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h => by rw [h] at hR; omega)
  obtain ⟨S', hSS', W, hWR, hWne, hW, hWc⟩ := exists_spread (b := b) hD hRne
    fun i hi x hx y hy => hS i hi x (sdiff_subset hx) y (sdiff_subset hy)
  have hdisj : ∀ β ∈ 𝒞, Disjoint β.2 W := by
    intro β hβ
    rw [disjoint_left]
    intro x hx hxW
    exact (mem_sdiff.mp (hWR hxW)).2 (mem_biUnion.mpr ⟨β, hβ, hx⟩)
  have hnew : (S', W) ∉ 𝒞 := by
    intro h
    obtain ⟨x, hx⟩ := hWne
    exact disjoint_left.mp (hdisj _ h) hx hx
  have hP' : P (insert (S', W) 𝒞) := by
    constructor
    · intro β hβ
      rcases mem_insert.mp hβ with rfl | hβ
      · refine ⟨hSS', hWR.trans sdiff_subset, hW, hWne, ?_⟩
        calc #Z ≤ E * #(Z \ U) := hR.le
          _ ≤ E * (D ^ (#S' - #S) * #W) := Nat.mul_le_mul_left _ hWc
          _ = _ := by ring
      · exact hP.1 β hβ
    · intro β hβ β' hβ' hne
      rcases mem_insert.mp hβ with h | hβ <;> rcases mem_insert.mp hβ' with h' | hβ'
      · exact absurd (h.trans h'.symm) hne
      · subst h; exact (hdisj β' hβ').symm
      · subst h'; exact hdisj β hβ
      · exact hP.2 β hβ β' hβ' hne
  have := hmax _ (mem_filter.mpr ⟨mem_univ _, hP'⟩)
  rw [card_insert_of_notMem hnew] at this
  omega

end ErdosHajnal
