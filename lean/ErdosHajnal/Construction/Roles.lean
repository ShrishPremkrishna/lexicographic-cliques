import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! # Random roles -/

open Finset

namespace ErdosHajnal

/-- Lower tail: a random `ρ : κ → Fin q` agrees with `Q` on at most `|H| / (4 q)` points of `H` with
probability at most `exp (- |H| / (4 q))`. -/
lemma card_few_le {κ : Type*} [Fintype κ] [DecidableEq κ] {q : ℕ} (hq : 1 ≤ q) (H : Finset κ)
    (Q : κ → Fin q) :
    (#{ρ : κ → Fin q | 4 * q * #{a ∈ H | ρ a = Q a} ≤ #H} : ℝ)
      ≤ Real.exp (-(#H / (4 * q))) * Fintype.card (κ → Fin q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h
  have hsum : ∑ ρ : κ → Fin q, (1 / 2 : ℝ) ^ #{a ∈ H | ρ a = Q a}
      ≤ Real.exp (-(#H / (2 * q))) * Fintype.card (κ → Fin q) := by
    calc ∑ ρ : κ → Fin q, (1 / 2 : ℝ) ^ #{a ∈ H | ρ a = Q a}
        = ∑ ρ : κ → Fin q, ∏ a, (if a ∈ H ∧ ρ a = Q a then (1 / 2 : ℝ) else 1) := by
          refine sum_congr rfl fun ρ _ => ?_
          rw [prod_ite, prod_const_one, mul_one, prod_const]
          congr 2
          ext a; simp
      _ = ∏ a, ∑ c : Fin q, (if a ∈ H ∧ c = Q a then (1 / 2 : ℝ) else 1) := by
          rw [prod_univ_sum, Fintype.piFinset_univ]
      _ ≤ ∏ a, (if a ∈ H then Real.exp (-(1 / (2 * q))) else 1) * q := by
          refine prod_le_prod₀ (fun a _ => sum_nonneg fun c _ => by split_ifs <;> norm_num) fun a _ => ?_
          by_cases ha : a ∈ H
          · simp only [ha, true_and, ite_true]
            have h3 : ∑ c : Fin q, (if c = Q a then (1 / 2 : ℝ) else 1) = q - 1 / 2 := by
              have : ∀ c : Fin q, (if c = Q a then (1 / 2 : ℝ) else 1)
                  = 1 - if c = Q a then 1 / 2 else 0 := fun c => by split_ifs <;> norm_num
              rw [sum_congr rfl fun c _ => this c, sum_sub_distrib]
              simp
            rw [h3]
            have h4 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1 / (2 * q)) : ℝ)) hq0.le
            have h5 : (-(1 / (2 * q)) + 1 : ℝ) * q = q - 1 / 2 := by field_simp; ring
            linarith
          · simp [ha]
      _ = _ := by
          rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, ← Real.exp_natCast_mul]
          simp only [prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
          push_cast
          congr 2; ring
  have hlow : (#{ρ : κ → Fin q | 4 * q * #{a ∈ H | ρ a = Q a} ≤ #H} : ℝ) * Real.exp (-(#H / (4 * q)))
      ≤ ∑ ρ : κ → Fin q, (1 / 2 : ℝ) ^ #{a ∈ H | ρ a = Q a} := by
    calc _ = ∑ ρ : κ → Fin q with 4 * q * #{a ∈ H | ρ a = Q a} ≤ #H, Real.exp (-(#H / (4 * q))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ρ : κ → Fin q with 4 * q * #{a ∈ H | ρ a = Q a} ≤ #H,
            (1 / 2 : ℝ) ^ #{a ∈ H | ρ a = Q a} := by
          refine sum_le_sum fun ρ hρ => ?_
          have h3 : (4 * q * #{a ∈ H | ρ a = Q a} : ℝ) ≤ #H := by exact_mod_cast (mem_filter.mp hρ).2
          have h4 : (#{a ∈ H | ρ a = Q a} : ℝ) ≤ #H / (4 * q) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          calc Real.exp (-(#H / (4 * q))) ≤ Real.exp (#{a ∈ H | ρ a = Q a} * -1) := by
                apply Real.exp_le_exp.mpr; linarith
            _ = Real.exp (-1) ^ #{a ∈ H | ρ a = Q a} := Real.exp_natCast_mul _ _
            _ ≤ _ := by gcongr
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hexp := Real.exp_pos (-(#H / (4 * q)) : ℝ)
  refine le_of_mul_le_mul_right ((hlow.trans hsum).trans (le_of_eq ?_)) hexp
  have h4 : Real.exp (-(#H / (2 * q) : ℝ))
      = Real.exp (-(#H / (4 * q))) * Real.exp (-(#H / (4 * q))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [h4]; ring

/-- Let `𝓑` be a family of pairs `(T, W)` with `|W| ≥ 8 q²`, such that the sets `W` belonging to the same
`T` are disjoint. With probability at most `exp (- ∑ |W| / (8 q))`, random roles `ρ (T, x)` have the
property that in every `W` some role is taken by less than a fraction `1 / (4 q)` of the points. -/
lemma card_all_deficient_le {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    {q : ℕ} (hq : 1 ≤ q) (𝓑 : Finset (I × Finset V)) (hw : ∀ β ∈ 𝓑, 8 * q ^ 2 ≤ #β.2)
    (hdis : ∀ β ∈ 𝓑, ∀ β' ∈ 𝓑, β.1 = β'.1 → β ≠ β' → Disjoint β.2 β'.2) :
    (#{ρ : I × V → Fin q | ∀ β ∈ 𝓑, ∃ c, 4 * q * #{x ∈ β.2 | ρ (β.1, x) = c} < #β.2} : ℝ)
      ≤ Real.exp (-((∑ β ∈ 𝓑, #β.2 : ℕ) / (8 * q))) * Fintype.card (I × V → Fin q) := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  let H : Finset (I × V) := 𝓑.biUnion fun β => {β.1} ×ˢ β.2
  have huniq : ∀ β ∈ 𝓑, ∀ β' ∈ 𝓑, β.1 = β'.1 → ∀ x, x ∈ β.2 → x ∈ β'.2 → β = β' := by
    intro β hβ β' hβ' hS x hx hx'
    by_contra hne
    exact disjoint_left.mp (hdis β hβ β' hβ' hS hne) hx hx'
  have hpd : ∀ β ∈ 𝓑, ∀ β' ∈ 𝓑, β ≠ β' → Disjoint ({β.1} ×ˢ β.2 : Finset (I × V)) ({β'.1} ×ˢ β'.2) := by
    intro β hβ β' hβ' hne
    rw [disjoint_left]
    rintro ⟨i, x⟩ h h'
    simp only [mem_product, mem_singleton] at h h'
    exact hne (huniq β hβ β' hβ' (h.1.symm.trans h'.1) x h.2 h'.2)
  have hH : #H = ∑ β ∈ 𝓑, #β.2 := by
    rw [card_biUnion hpd]; exact sum_congr rfl fun β _ => by simp
  -- the missing role of the set that contains `(T, x)`
  let Q : (𝓑 → Fin q) → I × V → Fin q := fun c a =>
    if h : ∃ β : 𝓑, β.1.1 = a.1 ∧ a.2 ∈ β.1.2 then c h.choose else ⟨0, hq⟩
  have hQ : ∀ c (β : 𝓑), ∀ x ∈ β.1.2, Q c (β.1.1, x) = c β := by
    intro c β x hx
    have h : ∃ β' : 𝓑, β'.1.1 = β.1.1 ∧ x ∈ β'.1.2 := ⟨β, rfl, hx⟩
    simp only [Q, dite_eq_left h]
    congr 1
    exact Subtype.ext (huniq _ h.choose.2 _ β.2 h.choose_spec.1 x h.choose_spec.2 hx)
  have hcover : ({ρ : I × V → Fin q | ∀ β ∈ 𝓑, ∃ c, 4 * q * #{x ∈ β.2 | ρ (β.1, x) = c} < #β.2} :
        Finset _)
      ⊆ univ.biUnion fun c : 𝓑 → Fin q => {ρ | 4 * q * #{a ∈ H | ρ a = Q c a} ≤ #H} := by
    intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ
    choose c hc using fun β : 𝓑 => hρ β.1 β.2
    refine mem_biUnion.mpr ⟨c, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have h1 : #{a ∈ H | ρ a = Q c a} = ∑ β : 𝓑, #{x ∈ β.1.2 | ρ (β.1.1, x) = c β} := by
      rw [filter_biUnion, card_biUnion fun β hβ β' hβ' hne =>
        disjoint_filter_filter (hpd β hβ β' hβ' hne), ← sum_coe_sort 𝓑]
      refine sum_congr rfl fun β _ => ?_
      refine (card_bij (fun x _ => (β.1.1, x)) ?_ ?_ ?_).symm
      · intro x hx
        obtain ⟨hx, h⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨by simp [hx], by rw [h, hQ c β x hx]⟩
      · intro x _ y _ h; exact (Prod.mk.inj h).2
      · rintro ⟨i, x⟩ hx
        simp only [mem_filter, mem_product, mem_singleton] at hx
        obtain ⟨⟨rfl, hx⟩, h⟩ := hx
        exact ⟨x, mem_filter.mpr ⟨hx, by rw [h, hQ c β x hx]⟩, rfl⟩
    rw [h1, hH, ← sum_coe_sort 𝓑, mul_sum]
    exact sum_le_sum fun β _ => (hc β).le
  have hnum : (q : ℝ) ^ #𝓑 ≤ Real.exp (#H / (8 * q)) := by
    have h1 : 8 * q ^ 2 * #𝓑 ≤ #H := by
      rw [hH, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum hw
    have h2 : (8 * (q : ℝ) ^ 2 * #𝓑) ≤ #H := by exact_mod_cast h1
    calc (q : ℝ) ^ #𝓑 ≤ Real.exp q ^ #𝓑 := by
          gcongr; linarith [Real.add_one_le_exp (q : ℝ)]
      _ = Real.exp (#𝓑 * q) := (Real.exp_natCast_mul _ _).symm
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [le_div_iff₀ (by positivity)]
          linarith
  calc _ ≤ ∑ c : 𝓑 → Fin q, (#{ρ : I × V → Fin q | 4 * q * #{a ∈ H | ρ a = Q c a} ≤ #H} : ℝ) := by
        exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ _c : 𝓑 → Fin q, Real.exp (-(#H / (4 * q))) * Fintype.card (I × V → Fin q) :=
        sum_le_sum fun c _ => card_few_le hq H (Q c)
    _ = q ^ #𝓑 * (Real.exp (-(#H / (4 * q))) * Fintype.card (I × V → Fin q)) := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun]; simp
    _ ≤ Real.exp (#H / (8 * q)) * (Real.exp (-(#H / (4 * q))) * Fintype.card (I × V → Fin q)) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, ← hH]; congr 2; field_simp; ring

end ErdosHajnal
