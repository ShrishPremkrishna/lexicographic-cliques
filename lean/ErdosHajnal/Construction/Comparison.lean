import ErdosHajnal.Construction.Dependency
import Mathlib.Data.Fintype.Option

/-!
# The symbols work for all spread sets (the comparison lemma)

Disjoint sets of `u` points each are given by lists `A c`, `c : Fin q`. They are spread outside `S`:
at most a fraction `D ^ (-|J|)` of the points of each list have prescribed letters in the coordinates
of `J`, for `J` disjoint from `S`. For all `a ≠ c` a symbol `G a c` is prescribed. Then for random
symbols there are `q` points, one in each list, whose symbols outside `S` are the prescribed ones,
except with probability at most `exp (- u D / (80 B q³ L))`, where `B - 1` is the number of symbols.
-/

open Finset

namespace ErdosHajnal

variable {L u q : ℕ} {V X : Type*} [DecidableEq X]

/-- The sum over a spread list of `B ^ (number of coordinates with one of the letters `p a i`)`. -/
lemma sum_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι] {D B : ℕ} (hD : 1 ≤ D) (hB : 1 ≤ B)
    (y : Fin u → Fin L → X) (S : Finset (Fin L))
    (hy : ∀ J, Disjoint J S → ∀ v : Fin L → X, D ^ #J * #{r | ∀ i ∈ J, y r i = v i} ≤ u)
    (p : ι → Fin L → X) :
    ∑ r, (B : ℝ) ^ #{i | i ∉ S ∧ ∃ a, y r i = p a i}
      ≤ u * (1 + Fintype.card ι * (B / D)) ^ L := by
  classical
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  let w : Fin L → Option ι → Fin u → ℝ := fun i o r =>
    o.elim 1 fun a => if i ∉ S ∧ y r i = p a i then (B : ℝ) else 0
  let d : Option ι → ℝ := fun o => if o = none then 1 else B / D
  have hw0 : ∀ i o r, 0 ≤ w i o r := by
    intro i o r
    cases o with
    | none => exact zero_le_one
    | some a => change (0 : ℝ) ≤ if _ then (B : ℝ) else 0; split_ifs <;> linarith
  have hw1 : ∀ i o r, w i o r ≤ if o ≠ none then (B : ℝ) else 1 := by
    intro i o r
    cases o with
    | none => simp [w]
    | some a =>
      rw [ite_eq_left (by simp)]
      change ((if _ then (B : ℝ) else 0) : ℝ) ≤ (B : ℝ)
      split_ifs <;> linarith
  have h1 : ∀ r, (B : ℝ) ^ #{i | i ∉ S ∧ ∃ a, y r i = p a i} ≤ ∏ i, ∑ o, w i o r := by
    intro r
    have : (B : ℝ) ^ #{i | i ∉ S ∧ ∃ a, y r i = p a i}
        = ∏ i, if i ∉ S ∧ ∃ a, y r i = p a i then (B : ℝ) else 1 := by
      rw [prod_ite]; simp
    rw [this]
    refine prod_le_prod₀ (fun i _ => by split_ifs <;> linarith) fun i _ => ?_
    rw [Fintype.sum_option]
    have hnn : 0 ≤ ∑ a, w i (some a) r := sum_nonneg fun a _ => hw0 _ _ _
    have h4 : w i none r = 1 := rfl
    split_ifs with h
    · obtain ⟨hi, a, ha⟩ := h
      have h2 : w i (some a) r = B := ite_eq_left ⟨hi, ha⟩
      have h3 := single_le_sum (f := fun a => w i (some a) r) (fun a _ => hw0 i (some a) r)
        (mem_univ a)
      simp only [h2] at h3
      linarith
    · linarith
  have h2 : ∀ h : Fin L → Option ι, ∑ r, ∏ i, w i (h i) r ≤ u * ∏ i, d (h i) := by
    intro h
    have hd : ∏ i, d (h i) = (B / D : ℝ) ^ #{i | h i ≠ none} := by
      simp only [d, prod_ite, prod_const_one, one_mul, prod_const]
    by_cases hJ : Disjoint ({i | h i ≠ none} : Finset (Fin L)) S
    · rcases isEmpty_or_nonempty (Fin u) with hu | ⟨⟨r₀⟩⟩
      · have : u = 0 := by
          by_contra hne
          exact hu.false ⟨0, Nat.pos_of_ne_zero hne⟩
        subst this
        simp
      let v : Fin L → X := fun i => (h i).elim (y r₀ i) fun a => p a i
      have h3 : ∀ r, ∏ i, w i (h i) r ≤ if ∀ i ∈ ({i | h i ≠ none} : Finset (Fin L)), y r i = v i
          then (B : ℝ) ^ #{i | h i ≠ none} else 0 := by
        intro r
        split_ifs with hv
        · calc ∏ i, w i (h i) r ≤ ∏ i, if h i ≠ none then (B : ℝ) else 1 :=
                prod_le_prod₀ (fun i _ => hw0 _ _ _) fun i _ => hw1 _ _ _
            _ = _ := by rw [prod_ite]; simp
        · push Not at hv
          obtain ⟨i, hi, hne⟩ := hv
          have hi0 : h i ≠ none := (mem_filter.mp hi).2
          obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi0
          refine le_of_eq (prod_eq_zero (mem_univ i) ?_)
          have hva : v i = p a i := by simp only [v, ha, Option.elim]
          rw [hva] at hne
          rw [ha]
          exact ite_eq_right fun h' => hne h'.2
      have h4 := hy _ hJ v
      calc ∑ r, ∏ i, w i (h i) r
          ≤ ∑ r, if ∀ i ∈ ({i | h i ≠ none} : Finset (Fin L)), y r i = v i
              then (B : ℝ) ^ #{i | h i ≠ none} else 0 := sum_le_sum fun r _ => h3 r
        _ = #{r | ∀ i ∈ ({i | h i ≠ none} : Finset (Fin L)), y r i = v i}
              * (B : ℝ) ^ #{i | h i ≠ none} := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ (u / (D : ℝ) ^ #{i | h i ≠ none}) * (B : ℝ) ^ #{i | h i ≠ none} := by
            gcongr
            rw [le_div_iff₀ (by positivity), mul_comm]
            exact_mod_cast h4
        _ = _ := by rw [hd, div_pow]; ring
    · rw [not_disjoint_iff] at hJ
      obtain ⟨i, hi, hiS⟩ := hJ
      have hi0 : h i ≠ none := (mem_filter.mp hi).2
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi0
      have : ∀ r, ∏ i, w i (h i) r = 0 := fun r =>
        prod_eq_zero (mem_univ i) (by rw [ha]; exact ite_eq_right fun h' => h'.1 hiS)
      rw [sum_congr rfl fun r _ => this r, sum_const_zero, hd]
      positivity
  calc _ ≤ ∑ r, ∏ i, ∑ o, w i o r := sum_le_sum fun r _ => h1 r
    _ = ∑ r, ∑ h : Fin L → Option ι, ∏ i, w i (h i) r := by
        refine sum_congr rfl fun r _ => ?_
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ h : Fin L → Option ι, ∑ r, ∏ i, w i (h i) r := sum_comm
    _ ≤ ∑ h : Fin L → Option ι, u * ∏ i, d (h i) := sum_le_sum fun h _ => h2 h
    _ = u * ∏ _i : Fin L, ∑ o, d o := by
        rw [← mul_sum, prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by
        rw [Fintype.sum_option, prod_const, card_univ, Fintype.card_fin]
        have h3 : ∑ a : ι, d (some a) = Fintype.card ι * (B / D) := by simp [d]
        rw [h3]
        simp [d]

variable (b : V → Fin L → X) (S : Finset (Fin L)) (A : Fin q → Fin u → V)

/-- The transversals whose letters are different in every coordinate outside `S`. -/
def transversals : Finset (Fin q → Fin u) :=
  {s | ∀ i ∉ S, ∀ a c, a ≠ c → b (A a (s a)) i ≠ b (A c (s c)) i}

/-- For some transversal, outside `S` the symbol of the point in list `c` for the letter of the point in
list `a` is the prescribed symbol `G a c`. -/
def Hit {K : Type*} (G : Fin q → Fin q → K) (ξ : Fin L × X × V → K) : Prop :=
  ∃ s ∈ transversals b S A, ∀ i ∉ S, ∀ a c, a ≠ c → ξ (i, b (A a (s a)) i, A c (s c)) = G a c

variable {b S A}

lemma card_filter_eq_sum (c : Fin q) (P : (Fin q → Fin u) → Prop) [DecidablePred P] :
    #{s | P s} = ∑ t : {j // j ≠ c} → Fin u, #{r | P ((Equiv.funSplitAt c (Fin u)).symm (r, t))} := by
  simp only [card_filter]
  rw [← (Equiv.funSplitAt c (Fin u)).symm.sum_comp, Fintype.sum_prod_type, sum_comm]

/-- Few transversals have two points with the same letter in a given coordinate. -/
lemma card_collide_le {D : ℕ}
    (hspread : ∀ c, ∀ J, Disjoint J S → ∀ v : Fin L → X, D ^ #J * #{r | ∀ i ∈ J, b (A c r) i = v i} ≤ u)
    {i : Fin L} (hi : i ∉ S) {a c : Fin q} (hac : a ≠ c) :
    D * #{s : Fin q → Fin u | b (A a (s a)) i = b (A c (s c)) i} ≤ u ^ q := by
  rw [card_filter_eq_sum c, mul_sum]
  calc _ ≤ ∑ _t : {j // j ≠ c} → Fin u, u := by
        refine sum_le_sum fun t _ => ?_
        have := hspread c {i} (by simpa using hi) (fun _ => b (A a (t ⟨a, hac⟩)) i)
        simp only [card_singleton, pow_one, mem_singleton, forall_eq] at this
        refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun r hr => ?_)) this
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        simpa [hac] using hr.symm
    _ = u ^ q := by
        have h1 : Fintype.card {j : Fin q // j ≠ c} = q - 1 := by
          rw [Fintype.card_subtype_compl]; simp
        have h2 : q - 1 + 1 = q := Nat.sub_add_cancel c.pos
        rw [sum_const, card_univ, Fintype.card_fun, h1, Fintype.card_fin, smul_eq_mul, ← pow_succ, h2]

/-- The slots `(i, a, c)`: the symbol of the point in list `c` at the letter of the one in list `a`. -/
def slots (q : ℕ) (S : Finset (Fin L)) : Finset (Fin L × Fin q × Fin q) :=
  {z | z.1 ∉ S ∧ z.2.1 ≠ z.2.2}

lemma card_slots_le (S : Finset (Fin L)) : #(slots q S) ≤ q ^ 2 * L := by
  refine (card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring

lemma card_transversals_ge {D : ℕ} (hD : 2 * (q ^ 2 * L) ≤ D) (hD1 : 1 ≤ D)
    (hspread : ∀ c, ∀ J, Disjoint J S → ∀ v : Fin L → X, D ^ #J * #{r | ∀ i ∈ J, b (A c r) i = v i} ≤ u) :
    u ^ q ≤ 2 * #(transversals b S A) := by
  classical
  let bad : Fin L × Fin q × Fin q → Finset (Fin q → Fin u) := fun z =>
    {s | b (A z.2.1 (s z.2.1)) z.1 = b (A z.2.2 (s z.2.2)) z.1}
  have h1 : univ \ transversals b S A ⊆ (slots q S).biUnion bad := by
    intro s hs
    simp only [transversals, mem_sdiff, mem_univ, true_and, mem_filter] at hs
    push Not at hs
    obtain ⟨i, hi, a, c, hac, h⟩ := hs
    exact mem_biUnion.mpr ⟨(i, a, c), by simp [slots, hi, hac], by simp [bad, h]⟩
  have h2 : D * #(univ \ transversals b S A) ≤ q ^ 2 * L * u ^ q := by
    calc _ ≤ D * ∑ z ∈ slots q S, #(bad z) :=
          Nat.mul_le_mul_left _ ((card_le_card h1).trans card_biUnion_le)
      _ = ∑ z ∈ slots q S, D * #(bad z) := mul_sum _ _ _
      _ ≤ ∑ _z ∈ slots q S, u ^ q := sum_le_sum fun z hz => by
          simp only [slots, mem_filter, mem_univ, true_and] at hz
          exact card_collide_le hspread hz.1 hz.2
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_slots_le S)
  have h3 : #(univ \ transversals b S A) + #(transversals b S A) = u ^ q := by
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fun]; simp
  have h4 : D * (2 * #(univ \ transversals b S A)) ≤ D * u ^ q := by
    calc _ = 2 * (D * #(univ \ transversals b S A)) := by ring
      _ ≤ 2 * (q ^ 2 * L * u ^ q) := Nat.mul_le_mul_left _ h2
      _ = 2 * (q ^ 2 * L) * u ^ q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hD
  have h5 := Nat.le_of_mul_le_mul_left h4 hD1
  omega

/-- The symbol in a slot. -/
def bitOf (b : V → Fin L → X) (A : Fin q → Fin u → V) (s : Fin q → Fin u)
    (z : Fin L × Fin q × Fin q) : Fin L × X × V :=
  (z.1, b (A z.2.1 (s z.2.1)) z.1, A z.2.2 (s z.2.2))

variable [DecidableEq V]

/-- The symbols that a transversal uses. -/
def bitsOf (b : V → Fin L → X) (S : Finset (Fin L)) (A : Fin q → Fin u → V) (s : Fin q → Fin u) :
    Finset (Fin L × X × V) := (slots q S).image (bitOf b A s)

omit [DecidableEq V] in
lemma bitOf_injOn (hA : Function.Injective fun x : Fin q × Fin u => A x.1 x.2)
    {s : Fin q → Fin u} (hs : s ∈ transversals b S A) : Set.InjOn (bitOf b A s) (slots q S) := by
  rintro ⟨i, a, c⟩ hz ⟨i', a', c'⟩ hz' h
  simp only [bitOf, Prod.mk.injEq] at h
  obtain ⟨rfl, h1, h2⟩ := h
  have hc : c = c' := (Prod.mk.inj (hA (a₁ := (c, s c)) (a₂ := (c', s c')) h2)).1
  have ha : a = a' := by
    by_contra hne
    have hi : i ∉ S := (mem_filter.mp (mem_coe.mp hz)).2.1
    exact (mem_filter.mp hs).2 i hi a a' hne h1
  rw [ha, hc]

/-- The total interaction of one transversal `s` with all others. -/
lemma sum_interaction_le {D B : ℕ} (hD1 : 1 ≤ D) (hB : 2 ≤ B)
    (hA : Function.Injective fun x : Fin q × Fin u => A x.1 x.2)
    (hspread : ∀ c, ∀ J, Disjoint J S → ∀ v : Fin L → X, D ^ #J * #{r | ∀ i ∈ J, b (A c r) i = v i} ≤ u)
    (s : Fin q → Fin u) (𝒯 : Finset (Fin q → Fin u)) :
    ∑ s' ∈ 𝒯 with ¬ Disjoint (bitsOf b S A s) (bitsOf b S A s'),
        (B : ℝ) ^ #(bitsOf b S A s ∩ bitsOf b S A s')
      ≤ (q : ℝ) ^ 2 * (u : ℝ) ^ (q - 2) * B ^ (q ^ 2 * L)
        + 2 * q * (((u : ℝ) * (1 + q * (B / D)) ^ L) ^ (q - 1) - (u : ℝ) ^ (q - 1)) := by
  classical
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by linarith
  -- the number of coordinates in which point `r` of list `j` has a letter of a point of `s`
  let m : Fin q → Fin u → ℕ := fun j r => #{i | i ∉ S ∧ ∃ a, b (A j r) i = b (A a (s a)) i}
  let w : Fin q → Fin q → Fin u → ℝ := fun c j r =>
    if j = c then (if r = s c then 1 else 0) else (B : ℝ) ^ m j r
  let w₀ : Fin q → Fin q → Fin u → ℝ := fun c j r =>
    if j = c then (if r = s c then 1 else 0) else 1
  -- transversals that share two points with `s`
  let near : Fin q × Fin q → Finset (Fin q → Fin u) := fun z =>
    {s' | s z.1 = s' z.1 ∧ s z.2 = s' z.2}
  let I : Finset (Fin q × Fin q) := {z | z.1 ≠ z.2}
  have hww : ∀ c j r, w₀ c j r ≤ w c j r ∧ 0 ≤ w₀ c j r := by
    intro c j r
    simp only [w, w₀]
    split_ifs
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨one_le_pow₀ hB1, by norm_num⟩
  have hdiff : ∀ c (s' : Fin q → Fin u), 0 ≤ 2 * (∏ j, w c j (s' j) - ∏ j, w₀ c j (s' j)) :=
    fun c s' => mul_nonneg (by norm_num)
      (sub_nonneg.mpr (prod_le_prod₀ (fun j _ => (hww c j _).2) fun j _ => (hww c j _).1))
  have hpoint : ∀ s', ¬ Disjoint (bitsOf b S A s) (bitsOf b S A s') →
      (B : ℝ) ^ #(bitsOf b S A s ∩ bitsOf b S A s')
        ≤ ∑ z ∈ I, (if s' ∈ near z then (B : ℝ) ^ (q ^ 2 * L) else 0)
          + ∑ c, 2 * (∏ j, w c j (s' j) - ∏ j, w₀ c j (s' j)) := by
    intro s' hs'
    have hsum : 0 ≤ ∑ c, 2 * (∏ j, w c j (s' j) - ∏ j, w₀ c j (s' j)) :=
      sum_nonneg fun c _ => hdiff c s'
    have hsum' : 0 ≤ ∑ z ∈ I, (if s' ∈ near z then (B : ℝ) ^ (q ^ 2 * L) else 0) :=
      sum_nonneg fun z _ => by split_ifs <;> positivity
    -- a common symbol belongs to a common point
    have howner : ∀ x ∈ bitsOf b S A s ∩ bitsOf b S A s', ∃ i a a' c,
        x = (i, b (A a' (s' a')) i, A c (s' c)) ∧ i ∉ S ∧ a' ≠ c ∧ s c = s' c ∧
          b (A a' (s' a')) i = b (A a (s a)) i := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_inter.mp hx
      obtain ⟨⟨i, a, c⟩, hz, rfl⟩ := mem_image.mp h1
      obtain ⟨⟨i', a', c'⟩, hz', h⟩ := mem_image.mp h2
      simp only [bitOf, Prod.mk.injEq] at h
      obtain ⟨rfl, h3, h4⟩ := h
      obtain ⟨hc, hsc⟩ := Prod.mk.inj (hA (a₁ := (c', s' c')) (a₂ := (c, s c)) h4)
      subst hc
      simp only [slots, mem_filter, mem_univ, true_and] at hz hz'
      exact ⟨i', a, a', c', by simp only [bitOf, h3, h4], hz.1, hz'.2, hsc.symm, h3⟩
    obtain ⟨x₀, hx₀⟩ : (bitsOf b S A s ∩ bitsOf b S A s').Nonempty := by
      rwa [← ne_empty_iff_nonempty, Ne, ← disjoint_iff_inter_eq_empty]
    obtain ⟨-, -, -, c, -, -, -, hcs, -⟩ := howner x₀ hx₀
    by_cases hnear : ∃ c', c' ≠ c ∧ s c' = s' c'
    · obtain ⟨c', hc', hcs'⟩ := hnear
      have h1 : #(bitsOf b S A s ∩ bitsOf b S A s') ≤ q ^ 2 * L :=
        (card_le_card inter_subset_left).trans (card_image_le.trans (card_slots_le S))
      have h2 : (B : ℝ) ^ #(bitsOf b S A s ∩ bitsOf b S A s') ≤ (B : ℝ) ^ (q ^ 2 * L) :=
        pow_le_pow_right₀ hB1 h1
      have h3 := single_le_sum (s := I)
        (f := fun z => if s' ∈ near z then (B : ℝ) ^ (q ^ 2 * L) else 0)
        (fun z _ => by split_ifs <;> positivity)
        (show (c', c) ∈ I from mem_filter.mpr ⟨mem_univ _, hc'⟩)
      have h4 : s' ∈ near (c', c) := mem_filter.mpr ⟨mem_univ _, hcs', hcs⟩
      simp only [ite_eq_left h4] at h3
      linarith
    -- otherwise `c` is the only common point
    push Not at hnear
    have honly : ∀ c', s c' = s' c' → c' = c := by
      intro c' hc'
      by_contra hne
      exact hnear c' hne hc'
    have hle : #(bitsOf b S A s ∩ bitsOf b S A s') ≤ ∑ j ∈ univ.erase c, m j (s' j) := by
      let M : Finset (Σ _ : Fin q, Fin L) := (univ.erase c).sigma fun j =>
        {i | i ∉ S ∧ ∃ a, b (A j (s' j)) i = b (A a (s a)) i}
      have hM : #M = ∑ j ∈ univ.erase c, m j (s' j) := card_sigma _ _
      rw [← hM]
      refine (card_le_card fun x hx => ?_).trans (card_image_le (s := M)
        (f := fun z => (z.2, b (A z.1 (s' z.1)) z.2, A c (s' c))))
      obtain ⟨i, a, a', c', rfl, hi, hac', hc', hb⟩ := howner x hx
      obtain rfl := honly c' hc'
      refine mem_image.mpr ⟨⟨a', i⟩, ?_, rfl⟩
      simp only [M, mem_sigma, mem_erase, mem_univ, and_true, mem_filter, true_and]
      exact ⟨hac', hi, a, hb⟩
    have hw : ∏ j, w c j (s' j) = (B : ℝ) ^ ∑ j ∈ univ.erase c, m j (s' j) := by
      rw [← mul_prod_erase univ _ (mem_univ c), ← prod_pow_eq_pow_sum]
      have : w c c (s' c) = 1 := by simp [w, hcs]
      rw [this, one_mul]
      exact prod_congr rfl fun j hj => by simp [w, (mem_erase.mp hj).1]
    have hw₀ : ∏ j, w₀ c j (s' j) = 1 := by
      refine prod_eq_one fun j _ => ?_
      by_cases hj : j = c
      · subst hj; simp [w₀, hcs]
      · simp [w₀, hj]
    have hterm : 2 * (∏ j, w c j (s' j) - ∏ j, w₀ c j (s' j))
        ≤ ∑ c, 2 * (∏ j, w c j (s' j) - ∏ j, w₀ c j (s' j)) :=
      single_le_sum (f := fun c => 2 * (∏ j, w c j (s' j) - ∏ j, w₀ c j (s' j)))
        (fun c _ => hdiff c s') (mem_univ c)
    rw [hw, hw₀] at hterm
    have h1 : 1 ≤ #(bitsOf b S A s ∩ bitsOf b S A s') := card_pos.mpr ⟨x₀, hx₀⟩
    have h2 : (B : ℝ) ^ #(bitsOf b S A s ∩ bitsOf b S A s') ≤ (B : ℝ) ^ ∑ j ∈ univ.erase c, m j (s' j) :=
      pow_le_pow_right₀ hB1 hle
    have h3 : (B : ℝ) ^ 1 ≤ (B : ℝ) ^ ∑ j ∈ univ.erase c, m j (s' j) :=
      pow_le_pow_right₀ hB1 (h1.trans hle)
    rw [pow_one] at h3
    linarith
  -- sum over all `s'`
  have herase : ∀ c : Fin q, #(univ.erase c) = q - 1 := fun c => by
    rw [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]
  have hnear : ∀ z ∈ I, (#(near z) : ℝ) = (u : ℝ) ^ (q - 2) := by
    intro z hz
    have hz' : z.1 ≠ z.2 := (mem_filter.mp hz).2
    let f : Fin q → Finset (Fin u) := fun j => if j ∈ ({z.1, z.2} : Finset _) then {s j} else univ
    have h1 : near z = Fintype.piFinset f := by
      ext s'
      simp only [near, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, f]
      constructor
      · rintro ⟨h1, h2⟩ j
        split_ifs with hj
        · rcases mem_insert.mp hj with rfl | hj
          · exact mem_singleton.mpr h1.symm
          · rw [mem_singleton.mp hj]; exact mem_singleton.mpr h2.symm
        · exact mem_univ _
      · intro h
        have h1 := h z.1
        have h2 := h z.2
        rw [ite_eq_left (by simp)] at h1 h2
        exact ⟨(mem_singleton.mp h1).symm, (mem_singleton.mp h2).symm⟩
    have h2 : ∀ j, #(f j) = if j ∈ ({z.1, z.2} : Finset _) then 1 else u := by
      intro j; simp only [f]; split_ifs <;> simp
    rw [h1, Fintype.card_piFinset, prod_congr rfl fun j _ => h2 j, prod_ite, prod_const_one, one_mul,
      prod_const]
    have h3 : #({j | j ∉ ({z.1, z.2} : Finset (Fin q))} : Finset (Fin q)) = q - 2 := by
      have : ({j | j ∉ ({z.1, z.2} : Finset (Fin q))} : Finset (Fin q)) = univ \ {z.1, z.2} := by
        ext j; simp
      rw [this, card_sdiff_of_subset (subset_univ _), card_pair hz', card_univ, Fintype.card_fin]
    rw [h3]; push_cast; rfl
  have hI : (#I : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : #I ≤ q ^ 2 := (card_le_univ _).trans (by
      rw [Fintype.card_prod, Fintype.card_fin]; exact le_of_eq (sq q).symm)
    exact_mod_cast this
  have hF : ∀ c, ∑ s' : Fin q → Fin u, ∏ j, w c j (s' j) ≤ ((u : ℝ) * (1 + q * (B / D)) ^ L) ^ (q - 1) := by
    intro c
    have h1 : ∑ s' : Fin q → Fin u, ∏ j, w c j (s' j) = ∏ j, ∑ r, w c j r := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
    rw [h1, ← mul_prod_erase univ _ (mem_univ c)]
    have h2 : ∑ r, w c c r = 1 := by simp [w]
    rw [h2, one_mul, ← herase c, ← prod_const]
    refine prod_le_prod₀ (fun j _ => sum_nonneg fun r _ => (hww c j r).2.trans (hww c j r).1)
      fun j hj => ?_
    have : ∀ r, w c j r = (B : ℝ) ^ m j r := fun r => by simp [w, (mem_erase.mp hj).1]
    rw [sum_congr rfl fun r _ => this r]
    have h3 := sum_pow_le (B := B) hD1 (by omega) (fun r => b (A j r)) S (hspread j) fun a => b (A a (s a))
    rw [Fintype.card_fin] at h3
    convert h3 using 4
    ext i
    simp
  have hF₀ : ∀ c, ∑ s' : Fin q → Fin u, ∏ j, w₀ c j (s' j) = (u : ℝ) ^ (q - 1) := by
    intro c
    have h1 : ∑ s' : Fin q → Fin u, ∏ j, w₀ c j (s' j) = ∏ j, ∑ r, w₀ c j r := by
      rw [prod_univ_sum, Fintype.piFinset_univ]
    rw [h1, ← mul_prod_erase univ _ (mem_univ c)]
    have h2 : ∑ r, w₀ c c r = 1 := by simp [w₀]
    rw [h2, one_mul, ← herase c, ← prod_const]
    refine prod_congr rfl fun j hj => ?_
    simp [w₀, (mem_erase.mp hj).1]
  have hpow : (0 : ℝ) ≤ (B : ℝ) ^ (q ^ 2 * L) := by positivity
  calc _ ≤ ∑ s' ∈ 𝒯 with ¬ Disjoint (bitsOf b S A s) (bitsOf b S A s'),
        (∑ z ∈ I, (if s' ∈ near z then (B : ℝ) ^ (q ^ 2 * L) else 0)
          + ∑ c, 2 * (∏ j, w c j (s' j) - ∏ j, w₀ c j (s' j))) :=
        sum_le_sum fun s' hs' => hpoint s' (mem_filter.mp hs').2
    _ ≤ ∑ s', (∑ z ∈ I, (if s' ∈ near z then (B : ℝ) ^ (q ^ 2 * L) else 0)
          + ∑ c, 2 * (∏ j, w c j (s' j) - ∏ j, w₀ c j (s' j))) := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s' _ _ => add_nonneg ?_ ?_
        · exact sum_nonneg fun z _ => by split_ifs <;> positivity
        · exact sum_nonneg fun c _ => hdiff c s'
    _ = ∑ z ∈ I, (#(near z) : ℝ) * B ^ (q ^ 2 * L)
          + ∑ c, 2 * (∑ s' : Fin q → Fin u, ∏ j, w c j (s' j)
            - ∑ s' : Fin q → Fin u, ∏ j, w₀ c j (s' j)) := by
        rw [sum_add_distrib]
        congr 1
        · rw [sum_comm]
          refine sum_congr rfl fun z _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          congr 2
          simp
        · rw [sum_comm]
          refine sum_congr rfl fun c _ => ?_
          rw [← mul_sum, sum_sub_distrib]
    _ ≤ ∑ _z ∈ I, (u : ℝ) ^ (q - 2) * B ^ (q ^ 2 * L)
          + ∑ _c : Fin q, 2 * (((u : ℝ) * (1 + q * (B / D)) ^ L) ^ (q - 1) - (u : ℝ) ^ (q - 1)) := by
        refine add_le_add (sum_le_sum fun z hz => ?_) (sum_le_sum fun c _ => ?_)
        · rw [hnear z hz]
        · rw [hF₀ c]
          linarith [hF c]
    _ = #I * ((u : ℝ) ^ (q - 2) * B ^ (q ^ 2 * L))
          + q * (2 * (((u : ℝ) * (1 + q * (B / D)) ^ L) ^ (q - 1) - (u : ℝ) ^ (q - 1))) := by
        rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ (q : ℝ) ^ 2 * ((u : ℝ) ^ (q - 2) * B ^ (q ^ 2 * L))
          + q * (2 * (((u : ℝ) * (1 + q * (B / D)) ^ L) ^ (q - 1) - (u : ℝ) ^ (q - 1))) := by gcongr
    _ = _ := by ring

/-- **Comparison lemma.** Random symbols give no hit on `q` spread lists with probability at most
`exp (- u D / (80 B q³ L))`. -/
theorem card_not_hit_le {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype V] [Fintype X]
    {D B : ℕ} (G : Fin q → Fin q → K) (hK : Fintype.card K ≤ B) (hB : 2 ≤ B) (hq : 2 ≤ q)
    (hD : 2 * (B * q ^ 2 * L) ≤ D) (hS : #S < L) (hu : B ^ (q ^ 2 * L) * D ≤ u * L)
    (hA : Function.Injective fun x : Fin q × Fin u => A x.1 x.2)
    (hspread : ∀ c, ∀ J, Disjoint J S → ∀ v : Fin L → X, D ^ #J * #{r | ∀ i ∈ J, b (A c r) i = v i} ≤ u) :
    open Classical in
    (#{ξ : Fin L × X × V → K | ¬ Hit b S A G ξ} : ℝ)
      ≤ Real.exp (-(u * D / (80 * B * q ^ 3 * L))) * Fintype.card (Fin L × X × V → K) := by
  classical
  have hL : 0 < L := by omega
  have hqL : 0 < q ^ 2 * L := by positivity
  have hqD : 2 * (q ^ 2 * L) ≤ D := by
    refine le_trans ?_ hD
    have : q ^ 2 * L ≤ B * (q ^ 2 * L) := Nat.le_mul_of_pos_left _ (by omega)
    calc 2 * (q ^ 2 * L) ≤ 2 * (B * (q ^ 2 * L)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have hD1 : 1 ≤ D := by omega
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · have : 0 < B ^ (q ^ 2 * L) * D := Nat.mul_pos (Nat.pow_pos (by omega)) hD1
      omega
    · exact h
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD1
  have hur : (0 : ℝ) < u := by exact_mod_cast hu0
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  -- the prescribed symbols of a transversal
  let used : (Fin q → Fin u) → Fin L × X × V → Fin q × Fin q → Prop := fun s x z =>
    z.1 ≠ z.2 ∧ b (A z.1 (s z.1)) x.1 = x.2.1 ∧ A z.2 (s z.2) = x.2.2
  let g : (Fin q → Fin u) → Fin L × X × V → K := fun s x =>
    if h : ∃ z, used s x z then G h.choose.1 h.choose.2 else Classical.arbitrary K
  -- the numerical bound on the interaction
  set Γ : ℝ := 5 * B * (q : ℝ) ^ 3 * (u : ℝ) ^ (q - 1) * L / D with hΓdef
  have hΓ : (q : ℝ) ^ 2 * (u : ℝ) ^ (q - 2) * B ^ (q ^ 2 * L)
      + 2 * q * (((u : ℝ) * (1 + q * (B / D)) ^ L) ^ (q - 1) - (u : ℝ) ^ (q - 1)) ≤ Γ := by
    have h1 : (B : ℝ) ^ (q ^ 2 * L) ≤ u * L / D := by
      rw [le_div_iff₀ hDr]; exact_mod_cast hu
    have hpw : (u : ℝ) ^ (q - 1) = (u : ℝ) ^ (q - 2) * u := by
      rw [← pow_succ]; congr 1; omega
    have h2 : ((1 + q * (B / D) : ℝ) ^ L) ^ (q - 1) ≤ 1 + 2 * (B * (q : ℝ) ^ 2 * L / D) := by
      set x : ℝ := B * (q : ℝ) ^ 2 * L / D with hx
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 / 2 := by
        have : (2 * (B * (q : ℝ) ^ 2 * L)) ≤ D := by exact_mod_cast hD
        rw [hx, div_le_iff₀ hDr]; linarith
      have h3 : ((1 + q * (B / D) : ℝ) ^ L) ^ (q - 1) ≤ Real.exp x := by
        calc ((1 + q * (B / D) : ℝ) ^ L) ^ (q - 1) ≤ ((Real.exp (q * (B / D))) ^ L) ^ (q - 1) := by
              gcongr
              linarith [Real.add_one_le_exp (q * (B / D) : ℝ)]
          _ ≤ ((Real.exp (q * (B / D))) ^ L) ^ q := by
              refine pow_le_pow_right₀ ?_ (Nat.sub_le q 1)
              exact one_le_pow₀ (Real.one_le_exp (by positivity))
          _ = _ := by
              rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, hx]; congr 1; ring
      have h4 : Real.exp x ≤ 1 + 2 * x := by
        have h5 := Real.add_one_le_exp (-x)
        rw [Real.exp_neg] at h5
        have h6 : (Real.exp x) * (1 - x) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left h5 (Real.exp_pos x).le
          rw [mul_inv_cancel₀ (Real.exp_pos x).ne'] at this
          linarith
        have h7 : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
        exact le_of_mul_le_mul_right (h6.trans h7) (by linarith)
      linarith
    have hup : (0 : ℝ) < (u : ℝ) ^ (q - 1) := by positivity
    have h5 : ((u : ℝ) * (1 + q * (B / D)) ^ L) ^ (q - 1) - (u : ℝ) ^ (q - 1)
        ≤ (u : ℝ) ^ (q - 1) * (2 * (B * (q : ℝ) ^ 2 * L / D)) := by
      rw [mul_pow]; nlinarith
    calc _ ≤ (q : ℝ) ^ 2 * (u : ℝ) ^ (q - 2) * (u * L / D)
          + 2 * q * ((u : ℝ) ^ (q - 1) * (2 * (B * (q : ℝ) ^ 2 * L / D))) := by gcongr
      _ = ((q : ℝ) ^ 2 + 4 * B * q ^ 3) * ((u : ℝ) ^ (q - 1) * L / D) := by rw [hpw]; ring
      _ ≤ (5 * B * (q : ℝ) ^ 3) * ((u : ℝ) ^ (q - 1) * L / D) := by
          gcongr
          have h6 : (q : ℝ) ^ 2 * 1 ≤ q ^ 2 * (B * q) := by
            gcongr
            nlinarith
          nlinarith
      _ = _ := by rw [hΓdef]; ring
  have hmain := card_miss_le (B := bitsOf b S A) (g := g) (transversals b S A)
    (s := #(slots q S)) (Γ := Γ) ?_ ?_ ?_
  · refine le_trans ?_ (hmain.trans ?_)
    · have : (univ.filter fun ξ : Fin L × X × V → K => ¬ Hit b S A G ξ) ⊆
          univ.filter fun ω : Fin L × X × V → K =>
            ∀ t ∈ transversals b S A, ∃ a ∈ bitsOf b S A t, ω a ≠ g t a := by
        intro ξ hξ
        simp only [mem_filter, mem_univ, true_and] at hξ ⊢
        intro s hs
        by_contra! hcon
        refine hξ ⟨s, hs, fun i hi a c hac => ?_⟩
        have h0 : ξ (bitOf b A s (i, a, c)) = g s (bitOf b A s (i, a, c)) :=
          hcon _ (mem_image.mpr ⟨(i, a, c), by simp [slots, hi, hac], rfl⟩)
        change ξ (bitOf b A s (i, a, c)) = G a c
        rw [h0]
        have hex : ∃ z, used s (bitOf b A s (i, a, c)) z := ⟨(a, c), hac, rfl, rfl⟩
        have hz : hex.choose = (a, c) := by
          obtain ⟨h1, h2, h3⟩ := hex.choose_spec
          have h4 : ((i, hex.choose.1, hex.choose.2) : Fin L × Fin q × Fin q) = (i, a, c) :=
            bitOf_injOn hA hs (mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hi, h1⟩))
              (mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hi, hac⟩)) (Prod.ext rfl (Prod.ext h2 h3))
          exact (Prod.mk.inj h4).2
        simp only [g, dite_eq_left hex, hz]
      exact_mod_cast card_le_card this
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
      have h1 : (u : ℝ) ^ q ≤ 2 * #(transversals b S A) := by
        exact_mod_cast card_transversals_ge hqD hD1 hspread
      have hpw : (u : ℝ) ^ q = (u : ℝ) ^ (q - 1) * u := by
        rw [← pow_succ]; congr 1; omega
      have hΓpos : 0 < 8 * Γ := by positivity
      rw [div_le_div_iff₀ (by positivity) hΓpos]
      have h2 : (u * D : ℝ) * (8 * Γ) = u ^ q * (40 * B * q ^ 3 * L) := by
        rw [hΓdef, hpw]; field_simp; ring
      rw [h2]
      have h3 : (0 : ℝ) ≤ 40 * B * q ^ 3 * L := by positivity
      nlinarith
  · -- there is a slot
    have : ∃ i, i ∉ S := by
      by_contra! h
      have : S = univ := eq_univ_of_forall h
      rw [this, card_univ, Fintype.card_fin] at hS
      exact lt_irrefl _ hS
    obtain ⟨i, hi⟩ := this
    exact card_pos.mpr ⟨(i, ⟨0, by omega⟩, ⟨1, by omega⟩), by simp [slots, hi]⟩
  · exact fun s hs => card_image_of_injOn (bitOf_injOn hA hs)
  · intro s _
    refine le_trans (sum_le_sum fun s' _ => ?_)
      ((sum_interaction_le hD1 hB hA hspread s (transversals b S A)).trans hΓ)
    have : (Fintype.card K : ℝ) ≤ B := by exact_mod_cast hK
    gcongr

end ErdosHajnal
