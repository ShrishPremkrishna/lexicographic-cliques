import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Counting lemmas

They replace probabilities on finite product spaces: a tail bound for the number of hits, also when
the hit sets depend on some revealed coordinates, and a bound for prescribed bits. -/

open Finset

namespace ErdosHajnal

/-- Tail bound. Choose `x u ∈ X` uniformly and independently for `u ∈ ι`, and call `u` a hit if
`x u ∈ A u`. If the expected number of hits is at most `μ`, there are at least `a` hits with
probability at most `exp (z μ) / z ^ a`. -/
lemma card_hits_le {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    [DecidableEq X] (A : ι → Finset X) (a : ℕ) {z μ : ℝ} (hz : 1 ≤ z)
    (hA : (∑ u, (#(A u) : ℝ)) ≤ Fintype.card X * μ) :
    (#{x : ι → X | a ≤ #{u | x u ∈ A u}} : ℝ) * z ^ a
      ≤ Real.exp (z * μ) * Fintype.card (ι → X) := by
  have hM : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hz0 : 0 < z := by linarith
  calc (#{x : ι → X | a ≤ #{u | x u ∈ A u}} : ℝ) * z ^ a
      = ∑ x : ι → X with a ≤ #{u | x u ∈ A u}, z ^ a := by simp
    _ ≤ ∑ x : ι → X with a ≤ #{u | x u ∈ A u}, z ^ #{u | x u ∈ A u} :=
        sum_le_sum fun x hx => pow_le_pow_right₀ hz (mem_filter.mp hx).2
    _ ≤ ∑ x : ι → X, z ^ #{u | x u ∈ A u} :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ∑ x : ι → X, ∏ u, (if x u ∈ A u then z else 1) := by
        refine sum_congr rfl fun x _ => ?_
        rw [prod_ite]; simp
    _ = ∏ u, ∑ c : X, (if c ∈ A u then z else 1) := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ ∏ u : ι, Fintype.card X * Real.exp (z * (#(A u) / Fintype.card X)) := by
        gcongr with u _
        have h1 : ∑ c : X, (if c ∈ A u then z else 1) = #(A u) * z + (Fintype.card X - #(A u)) := by
          rw [sum_ite, sum_const, sum_const, filter_mem_eq_inter, univ_inter]
          have : #(univ.filter (· ∉ A u)) = Fintype.card X - #(A u) := by
            rw [← card_compl]; congr 1; ext; simp
          rw [this, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (card_le_univ _), mul_one]
        rw [h1]
        have h2 := Real.add_one_le_exp (z * (#(A u) / Fintype.card X))
        have h3 := mul_le_mul_of_nonneg_left h2 hM.le
        have h4 : (Fintype.card X : ℝ) * (z * (#(A u) / Fintype.card X) + 1)
            = #(A u) * z + Fintype.card X := by field_simp
        have h5 : (0 : ℝ) ≤ #(A u) := by positivity
        linarith
    _ = Real.exp (z * ((∑ u, (#(A u) : ℝ)) / Fintype.card X)) * Fintype.card (ι → X) := by
        rw [prod_mul_distrib, ← Real.exp_sum, Fintype.card_fun, ← mul_sum, ← sum_div]
        simp [mul_comm]
    _ ≤ Real.exp (z * μ) * Fintype.card (ι → X) := by
        gcongr
        rw [div_le_iff₀ hM]
        linarith

/-- The tail bound when the hit sets depend on some revealed coordinates, those with `p u`. -/
lemma card_hits_le_of_revealed {κ X : Type*} [Fintype κ] [DecidableEq κ] [Fintype X] [Nonempty X]
    [DecidableEq X] (p : κ → Prop) [DecidablePred p] (A : (κ → X) → κ → Finset X) (a : ℕ)
    {z μ : ℝ} (hz : 1 ≤ z) (hA : ∀ x, (∑ u, (#(A x u) : ℝ)) ≤ Fintype.card X * μ)
    (hp : ∀ x u, p u → A x u = ∅) (hdep : ∀ x y, (∀ u, p u → x u = y u) → A x = A y) :
    (#{x : κ → X | a ≤ #{u | x u ∈ A x u}} : ℝ) * z ^ a
      ≤ Real.exp (z * μ) * Fintype.card (κ → X) := by
  classical
  let E := Equiv.piEquivPiSubtypeProd p (fun _ : κ => X)
  -- the hit sets, given the revealed part
  let x₀ : X := Classical.arbitrary X
  let B : ({u // p u} → X) → {u // ¬ p u} → Finset X := fun r u => A (E.symm (r, fun _ => x₀)) u
  have hB : ∀ r s u, A (E.symm (r, s)) u = A (E.symm (r, fun _ => x₀)) u := fun r s u => by
    rw [hdep (E.symm (r, s)) (E.symm (r, fun _ => x₀))]
    intro u hu
    simp [E, Equiv.piEquivPiSubtypeProd, hu]
  have hcount : ∀ r s, #{u | E.symm (r, s) u ∈ A (E.symm (r, s)) u} = #{u | s u ∈ B r u} := by
    intro r s
    symm
    refine card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and, B] at hu ⊢
      rw [hB]
      simpa [E, Equiv.piEquivPiSubtypeProd, u.2] using hu
    · intro u _ v _ h
      exact Subtype.ext h
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      have hnp : ¬ p u := fun h => by rw [hp _ _ h] at hu; simp at hu
      refine ⟨⟨u, hnp⟩, ?_, rfl⟩
      rw [hB] at hu
      simpa [B, E, Equiv.piEquivPiSubtypeProd, hnp] using hu
  have hsplit : #{x : κ → X | a ≤ #{u | x u ∈ A x u}}
      = ∑ r : {u // p u} → X, #{s : {u // ¬ p u} → X | a ≤ #{u | s u ∈ B r u}} := by
    rw [← card_sigma]
    refine card_bij (fun x _ => ⟨(E x).1, (E x).2⟩) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, mem_sigma] at hx ⊢
      have := hcount (E x).1 (E x).2
      simp only [Prod.mk.eta, Equiv.symm_apply_apply] at this
      rwa [← this]
    · intro x _ y _ h
      apply E.injective
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨r, s⟩ hs
      simp only [mem_filter, mem_univ, true_and, mem_sigma] at hs
      refine ⟨E.symm (r, s), ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and]
      rwa [hcount]
  have hsum : ∀ r, (∑ u, (#(B r u) : ℝ)) ≤ Fintype.card X * μ := fun r => by
    refine le_trans ?_ (hA (E.symm (r, fun _ => x₀)))
    have := Fintype.sum_subtype_add_sum_subtype p
      (fun u => (#(A (E.symm (r, fun _ => x₀)) u) : ℝ))
    have h0 : (0 : ℝ) ≤ ∑ i : {u // p u}, (#(A (E.symm (r, fun _ => x₀)) i) : ℝ) :=
      sum_nonneg fun _ _ => by positivity
    simp only [B]
    linarith
  have hcard : (Fintype.card (κ → X) : ℝ)
      = Fintype.card ({u // p u} → X) * Fintype.card ({u // ¬ p u} → X) := by
    rw [Fintype.card_congr E, Fintype.card_prod]; push_cast; ring
  rw [hsplit, hcard]
  push_cast
  rw [sum_mul]
  calc ∑ r : {u // p u} → X, (#{s : {u // ¬ p u} → X | a ≤ #{u | s u ∈ B r u}} : ℝ) * z ^ a
      ≤ ∑ _r : {u // p u} → X, Real.exp (z * μ) * Fintype.card ({u // ¬ p u} → X) :=
        sum_le_sum fun r _ => card_hits_le (B r) a hz (hsum r)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; ring

/-- Overwriting the values on `B` is at most `2 ^ #B` to one. -/
lemma card_le_two_pow_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (N : Finset (κ → Bool))
    (B : Finset κ) (g : κ → Bool)
    (hN : ∀ T ∈ N, (fun x => if x ∈ B then g x else T x) ∈ N) :
    #N ≤ 2 ^ #B * #{T ∈ N | ∀ x ∈ B, T x = g x} := by
  refine card_le_mul_card_image_of_maps_to (f := fun T x => if x ∈ B then g x else T x) ?_ _ ?_
  · intro T hT
    rw [mem_filter]
    exact ⟨hN T hT, fun x hx => by simp [hx]⟩
  · intro T' _
    have h1 : #(univ : Finset (B → Bool)) = 2 ^ #B := by simp
    rw [← h1]
    refine card_le_card_of_injOn (fun T x => T x) (fun _ _ => by simp) ?_
    intro T hT S hS h
    simp only [coe_filter, Set.mem_ofPred_eq] at hT hS
    funext x
    by_cases hx : x ∈ B
    · exact congrFun h ⟨x, hx⟩
    · have := congrFun (hT.2.trans hS.2.symm) x
      simpa [hx] using this

end ErdosHajnal
