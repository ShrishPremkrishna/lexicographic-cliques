import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A dependency inequality for prescribed symbols

Let `ω : κ → K` be uniformly random. For each `t ∈ 𝒯` prescribe the symbols in a set `B t` of size
`s`. If the prescriptions for `t` and `u` interact only a little on average, then some prescription
is met with probability at least `1 - exp (- |𝒯| / (8 Γ))`. This is an inequality of Janson–Suen
type. The prescriptions need not be monotone, and may contradict each other.
-/

open Finset

namespace ErdosHajnal

variable {κ σ K : Type*} [DecidableEq K]

/-- `1` if `ω` agrees with `g` on `B`, and `0` otherwise. -/
def cyl (B : Finset κ) (g ω : κ → K) : ℝ := if ∀ a ∈ B, ω a = g a then 1 else 0

lemma cyl_nonneg (B : Finset κ) (g ω : κ → K) : 0 ≤ cyl B g ω := by
  unfold cyl; split_ifs <;> norm_num

lemma cyl_le_one (B : Finset κ) (g ω : κ → K) : cyl B g ω ≤ 1 := by
  unfold cyl; split_ifs <;> norm_num

lemma cyl_congr {B : Finset κ} {g g' ω ω' : κ → K}
    (h : (∀ a ∈ B, ω a = g a) ↔ ∀ a ∈ B, ω' a = g' a) : cyl B g ω = cyl B g' ω' := by
  unfold cyl
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.mp h1) h2
  · exact absurd (h.mpr h2) h1
  · rfl

/-- `cyl` for one more prescribed symbol. -/
lemma cyl_insert [DecidableEq κ] {B : Finset κ} {b : κ} (g ω : κ → K) :
    cyl (insert b B) g ω = (if ω b = g b then 1 else 0) * cyl B g ω := by
  simp only [cyl, forall_mem_insert]
  by_cases h : ω b = g b <;> simp [h]

/-- A function that does not depend on the symbols in `B` is independent of them. -/
lemma sum_cyl_mul [Fintype κ] [DecidableEq κ] [Fintype K] [Nonempty K] (B : Finset κ) (g : κ → K) (f : (κ → K) → ℝ)
    (hf : ∀ ω ω' : κ → K, (∀ a ∉ B, ω a = ω' a) → f ω = f ω') :
    ∑ ω, cyl B g ω * f ω = (1 / Fintype.card K) ^ #B * ∑ ω, f ω := by
  have hd : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  induction B using Finset.induction_on with
  | empty => simp [cyl]
  | insert b B hb ih =>
    have ih' := ih fun ω ω' h => hf ω ω' fun a ha => h a fun h' => ha (mem_insert_of_mem h')
    let h : (κ → K) → ℝ := fun ω => cyl B g ω * f ω
    -- all values of the symbol at `b` contribute the same
    have hsame : ∀ c : K, ∑ ω : κ → K, (if ω b = c then 1 else 0) * h ω
        = ∑ ω : κ → K, (if ω b = g b then 1 else 0) * h ω := by
      intro c
      let flip : (κ → K) → (κ → K) := fun ω => Function.update ω b (Equiv.swap c (g b) (ω b))
      have hflip : Function.Involutive flip := by
        intro ω; funext a
        by_cases ha : a = b
        · subst ha; simp [flip]
        · simp [flip, ha]
      have hinv : ∀ ω, h (flip ω) = h ω := by
        intro ω
        simp only [h]
        congr 1
        · have : (∀ a ∈ B, flip ω a = g a) ↔ ∀ a ∈ B, ω a = g a :=
            forall₂_congr fun a ha => by
              have : a ≠ b := by rintro rfl; exact hb ha
              simp [flip, this]
          exact cyl_congr this
        · refine hf _ _ fun a ha => ?_
          have : a ≠ b := by rintro rfl; exact ha (mem_insert_self _ _)
          simp [flip, this]
      rw [← Equiv.sum_comp hflip.toPerm]
      refine sum_congr rfl fun ω _ => ?_
      change (if flip ω b = c then 1 else 0) * h (flip ω) = _
      rw [hinv]
      congr 1
      have h1 : flip ω b = c ↔ ω b = g b := by
        simp only [flip, Function.update_self]
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      simp only [h1]
    have hall : ∑ c : K, ∑ ω : κ → K, (if ω b = c then 1 else 0) * h ω = ∑ ω, h ω := by
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      rw [← sum_mul]; simp
    rw [sum_congr rfl fun c _ => hsame c, sum_const, card_univ, nsmul_eq_mul] at hall
    have h1 : ∀ ω, cyl (insert b B) g ω * f ω = (if ω b = g b then 1 else 0) * h ω := by
      intro ω
      rw [cyl_insert, mul_assoc]
    rw [sum_congr rfl fun ω _ => h1 ω, card_insert_of_notMem hb, pow_succ]
    have h2 : ∑ ω : κ → K, (if ω b = g b then 1 else 0) * h ω
        = 1 / Fintype.card K * ∑ ω, h ω := by
      rw [← hall]; field_simp
    rw [h2, ih']; ring

variable (B : σ → Finset κ) (g : σ → κ → K)

/-- `∏ (1 - lam 1_t)` over the prescriptions `t ∈ A`. For `lam = 1` it is the indicator of the event
that none of them is met. -/
def miss (lam : ℝ) (A : Finset σ) (ω : κ → K) : ℝ := ∏ t ∈ A, (1 - lam * cyl (B t) (g t) ω)

variable {B g} {lam : ℝ}

lemma factor_mem (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (t : σ) (ω : κ → K) :
    0 ≤ 1 - lam * cyl (B t) (g t) ω ∧ 1 - lam * cyl (B t) (g t) ω ≤ 1 := by
  have a := cyl_nonneg (B t) (g t) ω
  have b := cyl_le_one (B t) (g t) ω
  constructor <;> nlinarith

lemma miss_nonneg (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (A : Finset σ) (ω : κ → K) :
    0 ≤ miss B g lam A ω := prod_nonneg fun t _ => (factor_mem h0 h1 t ω).1

lemma miss_anti [DecidableEq σ] (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {A A' : Finset σ} (h : A' ⊆ A) (ω : κ → K) :
    miss B g lam A ω ≤ miss B g lam A' ω := by
  unfold miss
  rw [← prod_sdiff h]
  calc _ ≤ 1 * ∏ t ∈ A', (1 - lam * cyl (B t) (g t) ω) := by
        refine mul_le_mul_of_nonneg_right ?_ (miss_nonneg h0 h1 A' ω)
        exact prod_le_one₀ (fun t _ => (factor_mem h0 h1 t ω).1) fun t _ => (factor_mem h0 h1 t ω).2
    _ = _ := one_mul _

lemma miss_dep {A : Finset σ} {C : Finset κ} (h : ∀ u ∈ A, Disjoint C (B u)) (ω ω' : κ → K)
    (hω : ∀ a ∉ C, ω a = ω' a) : miss B g lam A ω = miss B g lam A ω' := by
  refine prod_congr rfl fun u hu => ?_
  have : (∀ a ∈ B u, ω a = g u a) ↔ ∀ a ∈ B u, ω' a = g u a :=
    forall₂_congr fun a ha => by rw [hω a fun h' => disjoint_left.mp (h u hu) h' ha]
  rw [cyl_congr this]

/-- Restoring the prescriptions in `N` costs at most the sum of their weights. -/
lemma miss_sdiff_ge [DecidableEq σ] (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {A N : Finset σ} (hN : N ⊆ A) (ω : κ → K) :
    miss B g lam (A \ N) ω - lam * ∑ u ∈ N, cyl (B u) (g u) ω * miss B g lam (A \ N) ω
      ≤ miss B g lam A ω := by
  have h : 1 - lam * ∑ u ∈ N, cyl (B u) (g u) ω ≤ ∏ u ∈ N, (1 - lam * cyl (B u) (g u) ω) := by
    clear hN
    induction N using Finset.induction_on with
    | empty => simp
    | insert b N hb ih =>
      rw [sum_insert hb, prod_insert hb]
      have a := factor_mem (B := B) (g := g) h0 h1 b ω
      have c : 0 ≤ ∑ u ∈ N, cyl (B u) (g u) ω := sum_nonneg fun u _ => cyl_nonneg _ _ _
      have d := cyl_nonneg (B b) (g b) ω
      have e := mul_le_mul_of_nonneg_left ih a.1
      have f : 0 ≤ lam * cyl (B b) (g b) ω * (lam * ∑ u ∈ N, cyl (B u) (g u) ω) := by positivity
      nlinarith
  have hs : miss B g lam A ω = miss B g lam (A \ N) ω * ∏ u ∈ N, (1 - lam * cyl (B u) (g u) ω) :=
    (prod_sdiff hN).symm
  rw [hs, ← sum_mul]
  have := mul_le_mul_of_nonneg_left h (miss_nonneg (B := B) (g := g) h0 h1 (A \ N) ω)
  nlinarith

/-- **Lemma 3.1.** -/
theorem card_miss_le [Fintype κ] [DecidableEq κ] [Fintype K] [Nonempty K] [DecidableEq σ] (𝒯 : Finset σ) {s : ℕ} (hs : 1 ≤ s) (hB : ∀ t ∈ 𝒯, #(B t) = s) {Γ : ℝ}
    (hΓ : ∀ t ∈ 𝒯, ∑ u ∈ 𝒯 with ¬ Disjoint (B t) (B u), (Fintype.card K : ℝ) ^ #(B t ∩ B u) ≤ Γ) :
    (#{ω : κ → K | ∀ t ∈ 𝒯, ∃ a ∈ B t, ω a ≠ g t a} : ℝ)
      ≤ Real.exp (-(#𝒯 / (8 * Γ))) * Fintype.card (κ → K) := by
  classical
  set d : ℝ := (Fintype.card K : ℝ) with hdef
  have hd1 : 1 ≤ d := by rw [hdef]; exact_mod_cast Fintype.card_pos (α := K)
  have hd0 : 0 < d := by linarith
  have hdd : 1 / d * d = 1 := by field_simp
  rcases 𝒯.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  set p : ℝ := (1 / d) ^ s with hp
  have hp0 : 0 < p := by positivity
  have hpp : p * d ^ s = 1 := by rw [hp, ← mul_pow, hdd, one_pow]
  have hself : ∀ t ∈ 𝒯, ¬ Disjoint (B t) (B t) := fun t ht h => by
    rw [disjoint_self_iff_empty] at h
    have := hB t ht
    rw [h] at this
    simp at this
    omega
  have hΓ1 : 1 ≤ p * Γ := by
    have h1 : d ^ s ≤ Γ := by
      refine le_trans ?_ (hΓ t₀ ht₀)
      have := single_le_sum (f := fun u => d ^ #(B t₀ ∩ B u))
        (s := {u ∈ 𝒯 | ¬ Disjoint (B t₀) (B u)}) (fun _ _ => by positivity)
        (mem_filter.mpr ⟨ht₀, hself t₀ ht₀⟩)
      simpa [hB t₀ ht₀] using this
    calc 1 = p * d ^ s := hpp.symm
      _ ≤ p * Γ := by gcongr
  have hΓ0 : 0 < Γ := by nlinarith
  set lam : ℝ := 1 / (4 * (p * Γ)) with hlam
  have hl : lam * (p * Γ) = 1 / 4 := by rw [hlam]; field_simp
  have h0 : 0 ≤ lam := by positivity
  have h1 : lam ≤ 1 := by rw [hlam, div_le_one (by positivity)]; linarith
  let E : Finset σ → ℝ := fun A => ∑ ω, miss B g lam A ω
  have hE0 : ∀ A, 0 ≤ E A := fun A => sum_nonneg fun ω _ => miss_nonneg h0 h1 A ω
  let N : Finset σ → σ → Finset σ := fun A t => {u ∈ A | ¬ Disjoint (B t) (B u)}
  have hNsub : ∀ A t, N A t ⊆ A := fun A t => filter_subset _ _
  have hNdis : ∀ A t, ∀ u ∈ A \ N A t, Disjoint (B t) (B u) := by
    intro A t u hu
    by_contra h
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, h⟩)
  have hNw : ∀ A ⊆ 𝒯, ∀ t ∈ 𝒯, ∑ u ∈ N A t, d ^ #(B t ∩ B u) ≤ Γ := fun A hA t ht =>
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hA) fun _ _ _ => by positivity).trans
      (hΓ t ht)
  have hNc : ∀ A ⊆ 𝒯, ∀ t ∈ 𝒯, (#(N A t) : ℝ) ≤ Γ := fun A hA t ht => by
    refine le_trans ?_ (hNw A hA t ht)
    rw [card_eq_sum_ones]; push_cast
    exact sum_le_sum fun u _ => one_le_pow₀ hd1
  -- after removing the neighbours of `t`, the event `t` is independent of the rest
  have hind : ∀ A, ∀ t ∈ 𝒯, ∑ ω, cyl (B t) (g t) ω * miss B g lam (A \ N A t) ω
      = p * E (A \ N A t) := fun A t ht => by
    rw [sum_cyl_mul _ _ _ fun ω ω' h => miss_dep (hNdis A t) ω ω' h, hB t ht]
  have hrestore : ∀ A t, E (A \ N A t) - lam * ∑ u ∈ N A t,
      ∑ ω, cyl (B u) (g u) ω * miss B g lam (A \ N A t) ω ≤ E A := by
    intro A t
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun ω _ => miss_sdiff_ge h0 h1 (hNsub A t) ω
  -- upper bound for one event
  have hup : ∀ A ⊆ 𝒯, ∀ t ∈ 𝒯, ∑ ω, cyl (B t) (g t) ω * miss B g lam A ω ≤ 2 * p * E A ∧
      E (A \ N A t) ≤ 2 * E A := by
    intro A
    induction A using Finset.strongInduction with
    | H A ih =>
      intro hA t ht
      have key : E (A \ N A t) ≤ 2 * E A := by
        rcases (N A t).eq_empty_or_nonempty with he | hne
        · rw [he, sdiff_empty]; linarith [hE0 A]
        · have hlt : A \ N A t ⊂ A := sdiff_ssubset (hNsub A t) hne
          have h2 := hrestore A t
          have h3 : ∑ u ∈ N A t, ∑ ω, cyl (B u) (g u) ω * miss B g lam (A \ N A t) ω
              ≤ Γ * (2 * p * E (A \ N A t)) := by
            calc _ ≤ ∑ _u ∈ N A t, 2 * p * E (A \ N A t) := sum_le_sum fun u hu =>
                  (ih _ hlt (hlt.1.trans hA) u (hA (hNsub A t hu))).1
              _ = #(N A t) * (2 * p * E (A \ N A t)) := by rw [sum_const, nsmul_eq_mul]
              _ ≤ _ := by
                  have := hE0 (A \ N A t)
                  gcongr
                  exact hNc A hA t ht
          have h4 := mul_le_mul_of_nonneg_left h3 h0
          have h5 : lam * (Γ * (2 * p * E (A \ N A t))) = 1 / 2 * E (A \ N A t) := by
            calc _ = 2 * (lam * (p * Γ)) * E (A \ N A t) := by ring
              _ = _ := by rw [hl]; ring
          linarith
      refine ⟨?_, key⟩
      calc ∑ ω, cyl (B t) (g t) ω * miss B g lam A ω
          ≤ ∑ ω, cyl (B t) (g t) ω * miss B g lam (A \ N A t) ω := sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (miss_anti h0 h1 sdiff_subset ω) (cyl_nonneg _ _ _)
        _ = p * E (A \ N A t) := hind A t ht
        _ ≤ 2 * p * E A := by nlinarith
  -- lower bound for one event
  have hlow : ∀ A ⊆ 𝒯, ∀ t ∈ 𝒯, p / 2 * E A ≤ ∑ ω, cyl (B t) (g t) ω * miss B g lam A ω := by
    intro A hA t ht
    set A₀ := A \ N A t with hA₀
    have hA₀𝒯 : A₀ ⊆ 𝒯 := sdiff_subset.trans hA
    have h2 : ∀ u ∈ N A t, ∑ ω, cyl (B t) (g t) ω * (cyl (B u) (g u) ω * miss B g lam A₀ ω)
        ≤ p ^ 2 * d ^ #(B t ∩ B u) * (2 * E A₀) := by
      intro u hu
      have hu𝒯 := hA (hNsub A t hu)
      set A₁ := A₀ \ N A₀ u with hA₁
      let g' : κ → K := fun a => if a ∈ B t then g t a else g u a
      have h3 : ∀ ω, cyl (B t) (g t) ω * (cyl (B u) (g u) ω * miss B g lam A₀ ω)
          ≤ cyl (B t ∪ B u) g' ω * miss B g lam A₁ ω := by
        intro ω
        have hm := miss_anti (B := B) (g := g) h0 h1 (sdiff_subset : A₁ ⊆ A₀) ω
        have hm0 := miss_nonneg (B := B) (g := g) h0 h1 A₀ ω
        by_cases c1 : ∀ a ∈ B t, ω a = g t a
        · by_cases c2 : ∀ a ∈ B u, ω a = g u a
          · have c3 : ∀ a ∈ B t ∪ B u, ω a = g' a := by
              intro a ha
              by_cases hat : a ∈ B t
              · simp [g', hat, c1 a hat]
              · simp [g', hat, c2 a ((mem_union.mp ha).resolve_left hat)]
            have e1 : cyl (B t) (g t) ω = 1 := ite_eq_left c1
            have e2 : cyl (B u) (g u) ω = 1 := ite_eq_left c2
            have e3 : cyl (B t ∪ B u) g' ω = 1 := ite_eq_left c3
            rw [e1, e2, e3, one_mul, one_mul, one_mul]
            exact hm
          · have : cyl (B u) (g u) ω = 0 := by simp only [cyl, c2, ite_false]
            rw [this]
            have := mul_nonneg (cyl_nonneg (B t ∪ B u) g' ω) (hm0.trans hm)
            linarith
        · have : cyl (B t) (g t) ω = 0 := by simp only [cyl, c1, ite_false]
          rw [this]
          have := mul_nonneg (cyl_nonneg (B t ∪ B u) g' ω) (hm0.trans hm)
          linarith
      have h4 : ∀ v ∈ A₁, Disjoint (B t ∪ B u) (B v) := fun v hv =>
        disjoint_union_left.mpr ⟨hNdis A t v (sdiff_subset hv), hNdis A₀ u v hv⟩
      have h5 : (1 / d) ^ #(B t ∪ B u) = p ^ 2 * d ^ #(B t ∩ B u) := by
        have h6 := card_union_add_card_inter (B t) (B u)
        rw [hB t ht, hB u hu𝒯] at h6
        have h7 : (1 / d) ^ #(B t ∪ B u) * (1 / d) ^ #(B t ∩ B u) = p ^ 2 := by
          rw [← pow_add, h6, hp, ← pow_mul]; congr 1; ring
        have h8 : (1 / d) ^ #(B t ∩ B u) * d ^ #(B t ∩ B u) = 1 := by
          rw [← mul_pow, hdd, one_pow]
        calc _ = (1 / d) ^ #(B t ∪ B u) * ((1 / d) ^ #(B t ∩ B u) * d ^ #(B t ∩ B u)) := by
              rw [h8, mul_one]
          _ = _ := by rw [← mul_assoc, h7]
      calc _ ≤ ∑ ω, cyl (B t ∪ B u) g' ω * miss B g lam A₁ ω := sum_le_sum fun ω _ => h3 ω
        _ = p ^ 2 * d ^ #(B t ∩ B u) * E A₁ := by
            rw [sum_cyl_mul _ _ _ fun ω ω' h => miss_dep h4 ω ω' h, h5]
        _ ≤ _ := by
            gcongr
            exact (hup A₀ hA₀𝒯 u hu𝒯).2
    have h3 : p * E A₀ - lam * ∑ u ∈ N A t, p ^ 2 * d ^ #(B t ∩ B u) * (2 * E A₀)
        ≤ ∑ ω, cyl (B t) (g t) ω * miss B g lam A ω := by
      calc _ ≤ ∑ ω, cyl (B t) (g t) ω * miss B g lam A₀ ω - lam * ∑ u ∈ N A t,
              ∑ ω, cyl (B t) (g t) ω * (cyl (B u) (g u) ω * miss B g lam A₀ ω) := by
            rw [hind A t ht]
            have := mul_le_mul_of_nonneg_left (sum_le_sum h2) h0
            linarith
        _ = ∑ ω, cyl (B t) (g t) ω * (miss B g lam A₀ ω
              - lam * ∑ u ∈ N A t, cyl (B u) (g u) ω * miss B g lam A₀ ω) := by
            rw [sum_comm, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun ω _ => ?_
            rw [← mul_sum]; ring
        _ ≤ _ := sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (miss_sdiff_ge h0 h1 (hNsub A t) ω) (cyl_nonneg _ _ _)
    have h4 : lam * ∑ u ∈ N A t, p ^ 2 * d ^ #(B t ∩ B u) * (2 * E A₀) ≤ p / 2 * E A₀ := by
      calc _ = lam * (p ^ 2 * (2 * E A₀)) * ∑ u ∈ N A t, d ^ #(B t ∩ B u) := by
            have : ∑ u ∈ N A t, p ^ 2 * d ^ #(B t ∩ B u) * (2 * E A₀)
                = (∑ u ∈ N A t, d ^ #(B t ∩ B u)) * (p ^ 2 * (2 * E A₀)) := by
              rw [sum_mul]; exact sum_congr rfl fun u _ => by ring
            rw [this]; ring
        _ ≤ lam * (p ^ 2 * (2 * E A₀)) * Γ := by
            have := hE0 A₀
            gcongr
            exact hNw A hA t ht
        _ = 2 * (lam * (p * Γ)) * p * E A₀ := by ring
        _ = _ := by rw [hl]; ring
    have h5 : E A ≤ E A₀ := sum_le_sum fun ω _ => miss_anti h0 h1 sdiff_subset ω
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ p / 2)
    linarith
  -- add the prescriptions one after the other
  have hprod : ∀ A ⊆ 𝒯, E A ≤ Real.exp (-(#A / (8 * Γ))) * Fintype.card (κ → K) := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro _; simp [E, miss]
    | insert t A ht ih =>
      intro hA
      have hA' : A ⊆ 𝒯 := (subset_insert _ _).trans hA
      have h2 : E (insert t A) = E A - lam * ∑ ω, cyl (B t) (g t) ω * miss B g lam A ω := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun ω _ => ?_
        rw [miss, prod_insert ht, ← miss]; ring
      have h3 := mul_le_mul_of_nonneg_left (hlow A hA' t (hA (mem_insert_self _ _))) h0
      have h4 : lam * (p / 2 * E A) = 1 / (8 * Γ) * E A := by
        have : lam * p = 1 / (4 * Γ) := by rw [hlam]; field_simp
        calc _ = lam * p / 2 * E A := by ring
          _ = _ := by rw [this]; ring
      have h5 := Real.add_one_le_exp (-(1 / (8 * Γ)))
      calc E (insert t A) ≤ (-(1 / (8 * Γ)) + 1) * E A := by rw [h2]; linarith
        _ ≤ Real.exp (-(1 / (8 * Γ))) * E A := mul_le_mul_of_nonneg_right h5 (hE0 A)
        _ ≤ Real.exp (-(1 / (8 * Γ))) * (Real.exp (-(#A / (8 * Γ))) * Fintype.card (κ → K)) := by
            gcongr
            exact ih hA'
        _ = _ := by
            rw [← mul_assoc, ← Real.exp_add, card_insert_of_notMem ht]
            congr 2; push_cast; ring
  refine le_trans ?_ (hprod 𝒯 Subset.rfl)
  calc (#{ω : κ → K | ∀ t ∈ 𝒯, ∃ a ∈ B t, ω a ≠ g t a} : ℝ)
      = ∑ ω : κ → K with ∀ t ∈ 𝒯, ∃ a ∈ B t, ω a ≠ g t a, 1 := by simp
    _ = ∑ ω : κ → K with ∀ t ∈ 𝒯, ∃ a ∈ B t, ω a ≠ g t a, miss B g lam 𝒯 ω := by
        refine sum_congr rfl fun ω hω => (prod_eq_one fun t ht => ?_).symm
        have : ¬ ∀ a ∈ B t, ω a = g t a := by
          push Not; exact (mem_filter.mp hω).2 t ht
        simp only [cyl, this, ite_false]; ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => miss_nonneg h0 h1 𝒯 ω

end ErdosHajnal
