import ErdosHajnal.Construction.Counting
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The choice of the words

A system of lists guesses letters: for every set `T` of three positions, all letters on `T` and every
position `j`, it contains a list of `f` letters. The letter of a word `u` at `j` is predicted if it is in
the list for some `T` with `j ∉ T` and the letters of `u` on `T`. We choose the words so that, whatever
the lists, at least half of any `n` words have fewer than `L / 2` predicted positions.
-/

open Finset

namespace ErdosHajnal

/-- The sets of three positions. -/
abbrev Triple (L : ℕ) := {T : Finset (Fin L) // #T = 3}

/-- A system of lists. -/
abbrev Lists (L : ℕ) (X : Type) (f : ℕ) := (T : Triple L) → (T.1 → X) → Fin L → Fin f → X

variable {L f : ℕ} {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The positions at which the letter of the word `u` is predicted by the lists `σ`. -/
def predicted (σ : Lists L X f) (u : Fin L → X) : Finset (Fin L) :=
  {j | ∃ T : Triple L, j ∉ T.1 ∧ ∃ k, σ T (fun i => u i) j k = u j}

lemma card_triple_le (L : ℕ) : 6 * Fintype.card (Triple L) ≤ L ^ 3 := by
  rw [Fintype.card_finset_len, Fintype.card_fin]
  have h := Nat.descFactorial_eq_factorial_mul_choose L 3
  have h2 := Nat.descFactorial_le_pow L 3
  have h3 : Nat.factorial 3 = 6 := rfl
  rw [h3] at h
  omega

/-- For fixed lists, few words have `L / 2` predicted positions. -/
lemma card_predicted_le [Nonempty X] (σ : Lists L X f) {g r : ℕ} (hg : 1 ≤ g)
    (hX : Fintype.card X = g ^ 2) (hf : L * (Fintype.card (Triple L) * f) ≤ g) (hr : 32 * r ≤ L) :
    (#{u : Fin L → X | L ≤ 2 * #(predicted σ u)} : ℝ) * g ^ r
      ≤ 2 ^ L * 3 * Fintype.card (Fin L → X) := by
  classical
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  -- a colouring `χ` of the positions; the positions with `χ j = true` are to be guessed from the others
  let A : (Fin L → Bool) → (Fin L → X) → Fin L → Finset X := fun χ u j =>
    if χ j = true then (univ.filter fun z : Triple L × Fin f => ∀ i ∈ z.1.1, χ i = false).image
      fun z => σ z.1 (fun i => u i) j z.2 else ∅
  have hA : ∀ χ, (#{u : Fin L → X | r ≤ #{j | u j ∈ A χ u j}} : ℝ) * g ^ r
      ≤ Real.exp (g * (1 / g)) * Fintype.card (Fin L → X) := by
    intro χ
    refine card_hits_le_of_revealed (fun j => χ j = false) (A χ) r hg1 ?_ ?_ ?_
    · intro u
      have h1 : ∀ j, #(A χ u j) ≤ Fintype.card (Triple L) * f := by
        intro j
        simp only [A]
        split_ifs
        · refine card_image_le.trans ((card_filter_le _ _).trans ?_)
          rw [card_univ, Fintype.card_prod, Fintype.card_fin]
        · simp
      have h2 : ∑ j, #(A χ u j) ≤ g := by
        calc _ ≤ ∑ _j : Fin L, Fintype.card (Triple L) * f := sum_le_sum fun j _ => h1 j
          _ = L * (Fintype.card (Triple L) * f) := by simp
          _ ≤ g := hf
      have h3 : (Fintype.card X : ℝ) * (1 / g) = g := by
        rw [hX]; push_cast; field_simp
      rw [h3]
      exact_mod_cast h2
    · intro u j hj
      exact ite_eq_right (by rw [hj]; simp)
    · intro u u' h
      funext j
      simp only [A]
      congr 1
      refine image_congr fun z hz => ?_
      have hz' := (mem_filter.mp (mem_coe.mp hz)).2
      have : (fun i : z.1.1 => u i) = fun i : z.1.1 => u' i := funext fun i => h i (hz' i i.2)
      simp only [this]
  have hcover : ({u : Fin L → X | L ≤ 2 * #(predicted σ u)} : Finset _)
      ⊆ univ.biUnion fun χ => {u | r ≤ #{j | u j ∈ A χ u j}} := by
    intro u hu
    have hJ := (mem_filter.mp hu).2
    set J := predicted σ u with hJdef
    have hex : ∀ j, ∃ T : Triple L, j ∈ J → j ∉ T.1 ∧ ∃ k, σ T (fun i => u i) j k = u j := by
      intro j
      by_cases hj : j ∈ J
      · obtain ⟨T, hT⟩ := (mem_filter.mp hj).2
        exact ⟨T, fun _ => hT⟩
      · have : Nonempty (Triple L) := by
          have : J.Nonempty := by
            by_contra hne
            rw [not_nonempty_iff_eq_empty] at hne
            rw [hne] at hJ
            have := j.2
            simp at hJ
            omega
          obtain ⟨j', hj'⟩ := this
          exact ⟨(mem_filter.mp hj').2.choose⟩
        exact ⟨Classical.arbitrary _, fun h => absurd h hj⟩
    choose T hT using hex
    let good : (Fin L → Bool) → Finset (Fin L) := fun χ =>
      {j ∈ J | χ j = true ∧ ∀ i ∈ (T j).1, χ i = false}
    -- on average a sixteenth of the predicted positions is good
    obtain ⟨χ, hχ⟩ : ∃ χ, #J ≤ 16 * #(good χ) := by
      by_contra! hcon
      have h1 : ∀ j ∈ J, 2 ^ L ≤ 16 * #{χ : Fin L → Bool | j ∈ good χ} := by
        intro j hj
        have h2 := card_le_two_pow_mul (univ : Finset (Fin L → Bool)) (insert j (T j).1)
          (fun i => decide (i = j)) (fun _ _ => mem_univ _)
        rw [card_insert_of_notMem (hT j hj).1, (T j).2] at h2
        calc 2 ^ L = #(univ : Finset (Fin L → Bool)) := by simp
          _ ≤ _ := h2
          _ ≤ _ := by
            refine Nat.mul_le_mul_left 16 (card_le_card fun χ hχ => ?_)
            simp only [mem_filter, mem_univ, true_and] at hχ
            have h3 := hχ
            refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hj, ?_, fun i hi => ?_⟩⟩
            · simpa using h3 j (mem_insert_self _ _)
            · have hne : i ≠ j := by rintro rfl; exact (hT i hj).1 hi
              simpa [hne] using h3 i (mem_insert_of_mem hi)
      have h2 : ∑ χ : Fin L → Bool, 16 * #(good χ) < ∑ _χ : Fin L → Bool, #J :=
        sum_lt_sum_of_nonempty univ_nonempty fun χ _ => hcon χ
      have h3 : ∑ χ : Fin L → Bool, #(good χ) = ∑ j ∈ J, #{χ : Fin L → Bool | j ∈ good χ} := by
        have h4 : ∀ χ, #(good χ) = ∑ j ∈ J, if j ∈ good χ then 1 else 0 := by
          intro χ
          rw [← card_filter]
          congr 1
          ext j
          simp only [good, mem_filter]
          tauto
        rw [sum_congr rfl fun χ _ => h4 χ, sum_comm]
        exact sum_congr rfl fun j _ => (card_filter _ _).symm
      rw [← mul_sum, h3, mul_sum] at h2
      have h4 : ∑ _j ∈ J, 2 ^ L ≤ ∑ j ∈ J, 16 * #{χ : Fin L → Bool | j ∈ good χ} := sum_le_sum h1
      simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at h2 h4
      rw [mul_comm] at h4
      exact absurd h2 (not_lt.mpr h4)
    refine mem_biUnion.mpr ⟨χ, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have h1 : good χ ⊆ ({j | u j ∈ A χ u j} : Finset (Fin L)) := by
      intro j hj
      obtain ⟨hj, hχj, hχT⟩ := mem_filter.mp hj
      obtain ⟨-, k, hk⟩ := hT j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [A, ite_eq_left hχj]
      exact mem_image.mpr ⟨(T j, k), mem_filter.mpr ⟨mem_univ _, hχT⟩, hk⟩
    have := card_le_card h1
    omega
  have hexp : Real.exp (g * (1 / g)) ≤ 3 := by
    have : (g : ℝ) * (1 / g) = 1 := by field_simp
    rw [this]
    linarith [Real.exp_one_lt_d9]
  calc _ ≤ (∑ χ, (#{u : Fin L → X | r ≤ #{j | u j ∈ A χ u j}} : ℝ)) * g ^ r := by
        gcongr
        exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    _ = ∑ χ, (#{u : Fin L → X | r ≤ #{j | u j ∈ A χ u j}} : ℝ) * g ^ r := sum_mul _ _ _
    _ ≤ ∑ _χ : Fin L → Bool, 3 * (Fintype.card (Fin L → X) : ℝ) :=
        sum_le_sum fun χ _ => (hA χ).trans (by gcongr)
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast; ring

/-- **The words.** There are `N` different words such that, for any lists, at least half of any `n` of the
words have fewer than `L / 2` predicted positions. -/
theorem exists_words [Nonempty X] {N n g r : ℕ} (hg : 1 ≤ g) (hn : 3 ≤ n) (hX : Fintype.card X = g ^ 2)
    (hf : L * (Fintype.card (Triple L) * f) ≤ g) (hr : 32 * r ≤ L)
    (hN : N * (12 * 2 ^ L) ≤ g ^ r) (hN2 : 4 * N ^ 2 ≤ Fintype.card (Fin L → X))
    (hlists : Fintype.card (Lists L X f) ≤ 2 ^ ((n + 1) / 2)) :
    ∃ b : Fin N → Fin L → X, Function.Injective b ∧ ∀ (σ : Lists L X f) (Y : Finset (Fin N)),
      #Y = n → n ≤ 2 * #{x ∈ Y | 2 * #(predicted σ (b x)) < L} := by
  classical
  set n' := (n + 1) / 2 with hn'
  let Wd := Fin L → X
  let Ω := Fin N → Wd
  have hWd : (0 : ℝ) < Fintype.card Wd := by exact_mod_cast Fintype.card_pos
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hg0 : (0 : ℝ) < (g : ℝ) ^ r := by
    have : (0 : ℝ) < g := by exact_mod_cast hg
    positivity
  let Bad : Lists L X f → Finset Wd := fun σ => {u | L ≤ 2 * #(predicted σ u)}
  set δ : ℝ := 2 ^ L * 3 / g ^ r with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hBad : ∀ σ, (#(Bad σ) : ℝ) ≤ δ * Fintype.card Wd := by
    intro σ
    have := card_predicted_le σ hg hX hf hr
    rw [hδ, div_mul_eq_mul_div, le_div_iff₀ hg0]
    exact this
  have hNδ : (N : ℝ) * δ ≤ 1 / 4 := by
    rw [hδ, ← mul_div_assoc, div_le_iff₀ hg0]
    have : (N * (12 * 2 ^ L) : ℝ) ≤ g ^ r := by exact_mod_cast hN
    linarith
  -- two equal words
  let E₁ : Fin N × Fin N → Finset Ω := fun z => if z.1 = z.2 then ∅ else
    univ.filter fun b : Ω => b z.1 = b z.2
  have h1 : ∀ z, (#(E₁ z) : ℝ) * Fintype.card Wd ≤ Fintype.card Ω := by
    rintro ⟨x, y⟩
    simp only [E₁]
    split_ifs with hxy
    · simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
    · have : #(({b | b x = b y} : Finset Ω) ×ˢ (univ : Finset Wd)) ≤ #(univ : Finset Ω) := by
        refine card_le_card_of_injOn (fun z => Function.update z.1 y z.2) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
        rintro ⟨c, u⟩ hc ⟨c', u'⟩ hc' h
        have e1 : c x = c y := (mem_filter.mp (mem_product.mp (mem_coe.mp hc)).1).2
        have e2 : c' x = c' y := (mem_filter.mp (mem_product.mp (mem_coe.mp hc')).1).2
        have hu : u = u' := by simpa using congrFun h y
        have hrest : ∀ z ≠ y, c z = c' z := fun z hz => by simpa [hz] using congrFun h z
        have hc : c = c' := by
          funext z
          by_cases hz : z = y
          · rw [hz, ← e1, ← e2]; exact hrest x hxy
          · exact hrest z hz
        rw [hc, hu]
      rw [card_product, card_univ, card_univ] at this
      exact_mod_cast this
  -- `n'` words with many predicted positions
  let E₂ : Lists L X f × {Y : Finset (Fin N) // #Y = n'} → Finset Ω := fun z =>
    Fintype.piFinset fun x => if x ∈ z.2.1 then Bad z.1 else univ
  have h2 : ∀ z, (#(E₂ z) : ℝ) ≤ δ ^ n' * Fintype.card Ω := by
    rintro ⟨σ, Y, hY⟩
    simp only [E₂]
    rw [Fintype.card_piFinset]
    push_cast
    calc ∏ x : Fin N, (#(if x ∈ Y then Bad σ else univ) : ℝ)
        ≤ ∏ x : Fin N, (if x ∈ Y then δ else 1) * (Fintype.card Wd : ℝ) := by
          refine prod_le_prod₀ (fun _ _ => by positivity) fun x _ => ?_
          split_ifs
          · exact hBad σ
          · rw [card_univ, one_mul]
      _ = _ := by
          rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_const, card_univ, hY]
          simp only [Ω, Fintype.card_fun, Fintype.card_fin]
          push_cast; rfl
  obtain ⟨b, hb⟩ : ∃ b : Ω, b ∉ univ.biUnion E₁ ∪ univ.biUnion E₂ := by
    by_contra! hcon
    have h3 : (Fintype.card Ω : ℝ) ≤ ∑ z, (#(E₁ z) : ℝ) + ∑ z, (#(E₂ z) : ℝ) := by
      have h4 : #(univ : Finset Ω) ≤ ∑ z, #(E₁ z) + ∑ z, #(E₂ z) :=
        (card_le_card fun b _ => hcon b).trans ((card_union_le _ _).trans
          (Nat.add_le_add card_biUnion_le card_biUnion_le))
      rw [card_univ] at h4
      exact_mod_cast h4
    have h4 : ∑ z, (#(E₁ z) : ℝ) ≤ Fintype.card Ω / 4 := by
      have h5 : (∑ z, (#(E₁ z) : ℝ)) * Fintype.card Wd ≤ (N : ℝ) ^ 2 * Fintype.card Ω := by
        rw [sum_mul]
        calc _ ≤ ∑ _z : Fin N × Fin N, (Fintype.card Ω : ℝ) := sum_le_sum fun z _ => h1 z
          _ = _ := by
            rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin]
            push_cast; ring
      have h6 : (4 * (N : ℝ) ^ 2) ≤ Fintype.card Wd := by exact_mod_cast hN2
      refine le_of_mul_le_mul_right (h5.trans ?_) hWd
      nlinarith
    have h5 : ∑ z, (#(E₂ z) : ℝ) ≤ Fintype.card Ω / 4 := by
      have h6 : (Fintype.card (Lists L X f × {Y : Finset (Fin N) // #Y = n'}) : ℝ)
          ≤ 2 ^ n' * (N : ℝ) ^ n' := by
        rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin]
        push_cast
        gcongr
        · exact_mod_cast hlists
        · exact_mod_cast Nat.choose_le_pow _ _
      have h7 : 2 ≤ n' := by omega
      calc ∑ z, (#(E₂ z) : ℝ)
          ≤ ∑ _z : Lists L X f × {Y : Finset (Fin N) // #Y = n'}, δ ^ n' * Fintype.card Ω :=
            sum_le_sum fun z _ => h2 z
        _ = Fintype.card (Lists L X f × {Y : Finset (Fin N) // #Y = n'})
              * (δ ^ n' * Fintype.card Ω) := by rw [sum_const, nsmul_eq_mul, card_univ]
        _ ≤ 2 ^ n' * (N : ℝ) ^ n' * (δ ^ n' * Fintype.card Ω) := by gcongr
        _ = (2 * (N * δ)) ^ n' * Fintype.card Ω := by rw [mul_pow, mul_pow]; ring
        _ ≤ (1 / 2) ^ n' * Fintype.card Ω := by
            gcongr
            linarith
        _ ≤ (1 / 2) ^ 2 * Fintype.card Ω := by
            gcongr ?_ * _
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h7
        _ = _ := by ring
    linarith
  rw [mem_union, not_or] at hb
  refine ⟨b, fun x y hxy => ?_, fun σ Y hY => ?_⟩
  · by_contra hne
    exact hb.1 (mem_biUnion.mpr ⟨(x, y), mem_univ _, by
      simp only [E₁, ite_eq_right hne]; exact mem_filter.mpr ⟨mem_univ _, hxy⟩⟩)
  · by_contra! hcon
    have h3 : #{x ∈ Y | 2 * #(predicted σ (b x)) < L} + #{x ∈ Y | ¬ 2 * #(predicted σ (b x)) < L} = n := by
      rw [card_filter_add_card_filter_not, hY]
    have h4 : n' ≤ #{x ∈ Y | ¬ 2 * #(predicted σ (b x)) < L} := by omega
    obtain ⟨Y', hY', hYc⟩ := exists_subset_card_eq h4
    refine hb.2 (mem_biUnion.mpr ⟨(σ, ⟨Y', hYc⟩), mem_univ _, ?_⟩)
    refine Fintype.mem_piFinset.mpr fun x => ?_
    split_ifs with hx
    · exact mem_filter.mpr ⟨mem_univ _, not_lt.mp (mem_filter.mp (hY' hx)).2⟩
    · exact mem_univ _

end ErdosHajnal
