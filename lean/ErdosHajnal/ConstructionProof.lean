import ErdosHajnal.Construction.Comparison
import ErdosHajnal.Construction.Extraction
import ErdosHajnal.Construction.Roles
import ErdosHajnal.ConstructionStatement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/-! # Proof of the construction theorem -/

open Finset Filter

namespace ErdosHajnal

variable {L q : ℕ} {V X : Type}

/-- **The comparison lemma for all lists at once.** Let there be at most `e^Λ` points. Some symbols hit on
any `q` lists of at least `u₀` points that are spread outside a set `S`. -/
lemma exists_symbols {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] {B D u₀ : ℕ} (b : V → Fin L → X) (G : Fin q → Fin q → K)
    (hK : Fintype.card K ≤ B) (hB : 2 ≤ B) (hq : 2 ≤ q) {Λ : ℝ} (hΛ : (L : ℝ) ≤ Λ) (hL : 1 ≤ L)
    (hV : (Fintype.card V : ℝ) ≤ Real.exp Λ) (hD : 80 * B * q ^ 3 * (q + 3) * L * Λ ≤ D)
    (hu₀ : B ^ (q ^ 2 * L) * D ≤ u₀) :
    ∃ ξ : Fin L × X × V → K, ∀ u, u₀ ≤ u → ∀ (S : Finset (Fin L)) (A : Fin q → Fin u → V),
      #S < L → (Function.Injective fun x : Fin q × Fin u => A x.1 x.2) →
      (∀ c, ∀ J, Disjoint J S → ∀ v : Fin L → X, D ^ #J * #{r | ∀ i ∈ J, b (A c r) i = v i} ≤ u) →
      Hit b S A G ξ := by
  classical
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hΛ1 : 1 ≤ Λ := hLr.trans hΛ
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hDbig : 2 * (B * q ^ 2 * L) ≤ D := by
    have h1 : (2 * (B * (q : ℝ) ^ 2 * L)) ≤ 80 * B * q ^ 3 * (q + 3) * L * Λ := by
      have h2 : (0 : ℝ) ≤ B * q ^ 2 * L := by positivity
      calc (2 * (B * (q : ℝ) ^ 2 * L)) ≤ (80 * q * 1 * 1) * (B * q ^ 2 * L) := by nlinarith
        _ ≤ (80 * q * (q + 3) * Λ) * (B * q ^ 2 * L) := by
            gcongr
            linarith
        _ = _ := by ring
    exact_mod_cast h1.trans hD
  have hu2 : 2 ≤ u₀ := by
    have h0 : 0 < q ^ 2 * L := by positivity
    have h1 : 2 ≤ B ^ (q ^ 2 * L) := hB.trans (Nat.le_self_pow h0.ne' _)
    have h2 : 1 ≤ D := by
      have : 0 < 2 * (B * q ^ 2 * L) := by positivity
      omega
    calc 2 = 2 * 1 := by norm_num
      _ ≤ B ^ (q ^ 2 * L) * D := Nat.mul_le_mul h1 h2
      _ ≤ _ := hu₀
  set N := Fintype.card V with hN
  let Ω := Fin L × X × V → K
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  let good : (u : ℕ) → Finset (Fin L) → (Fin q → Fin u → V) → Prop := fun u S A =>
    #S < L ∧ (Function.Injective fun x : Fin q × Fin u => A x.1 x.2) ∧
      ∀ c, ∀ J, Disjoint J S → ∀ v : Fin L → X, D ^ #J * #{r | ∀ i ∈ J, b (A c r) i = v i} ≤ u
  let bad : (u : ℕ) → Finset (Fin L) × (Fin q → Fin u → V) → Finset Ω := fun u z =>
    if good u z.1 z.2 then univ.filter fun ξ => ¬ Hit b z.1 z.2 G ξ else ∅
  have hbad : ∀ u, u₀ ≤ u → ∀ z,
      (#(bad u z) : ℝ) ≤ Real.exp (-((q + 3) * u * Λ)) * Fintype.card Ω := by
    intro u hu z
    simp only [bad]
    split_ifs with h
    · refine (card_not_hit_le G hK hB hq hDbig h.1 ?_ h.2.1 h.2.2).trans ?_
      · calc B ^ (q ^ 2 * L) * D ≤ u₀ := hu₀
          _ ≤ u := hu
          _ ≤ u * L := Nat.le_mul_of_pos_right _ hL
      · gcongr
        rw [le_div_iff₀ (by positivity)]
        calc ((q : ℝ) + 3) * u * Λ * (80 * B * q ^ 3 * L)
            = (u : ℝ) * (80 * B * q ^ 3 * (q + 3) * L * Λ) := by ring
          _ ≤ (u : ℝ) * D := by gcongr
    · simp only [card_empty, Nat.cast_zero]; positivity
  have hcount : ∀ u, u₀ ≤ u → (∑ z, (#(bad u z) : ℝ)) ≤ Real.exp (-(2 * Λ)) * Fintype.card Ω := by
    intro u hu
    have hur : (2 : ℝ) ≤ u := by exact_mod_cast hu2.trans hu
    have h1 : (Fintype.card (Finset (Fin L) × (Fin q → Fin u → V)) : ℝ)
        ≤ Real.exp ((q + 1) * u * Λ) := by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fun]
      simp only [Fintype.card_fin]
      push_cast
      have h2 : (2 : ℝ) ^ L ≤ Real.exp (u * Λ) := by
        calc (2 : ℝ) ^ L ≤ Real.exp 1 ^ L := by
              gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
          _ = Real.exp L := Real.exp_one_pow L
          _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
      have h3 : (((Fintype.card V : ℝ)) ^ u) ^ q ≤ Real.exp (q * u * Λ) := by
        calc _ ≤ ((Real.exp Λ) ^ u) ^ q := by gcongr
          _ = _ := by
              rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; ring
      calc _ ≤ Real.exp (u * Λ) * Real.exp (q * u * Λ) := by gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    calc (∑ z, (#(bad u z) : ℝ)) ≤ ∑ _z : Finset (Fin L) × (Fin q → Fin u → V),
          Real.exp (-((q + 3) * u * Λ)) * Fintype.card Ω := sum_le_sum fun z _ => hbad u hu z
      _ = Fintype.card (Finset (Fin L) × (Fin q → Fin u → V))
          * (Real.exp (-((q + 3) * u * Λ)) * Fintype.card Ω) := by
          rw [sum_const, nsmul_eq_mul, card_univ]
      _ ≤ Real.exp ((q + 1) * u * Λ) * (Real.exp (-((q + 3) * u * Λ)) * Fintype.card Ω) := by gcongr
      _ = Real.exp (-(2 * u * Λ)) * Fintype.card Ω := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by
          gcongr
          nlinarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Ω, ∀ u ∈ Icc u₀ N, ∀ z, ξ ∉ bad u z := by
    by_contra! hcon
    have h1 : (Fintype.card Ω : ℝ) ≤ ∑ u ∈ Icc u₀ N, ∑ z, (#(bad u z) : ℝ) := by
      have h2 : (univ : Finset Ω) ⊆ (Icc u₀ N).biUnion fun u => univ.biUnion (bad u) := by
        intro ξ _
        obtain ⟨u, hu, z, hz⟩ := hcon ξ
        exact mem_biUnion.mpr ⟨u, hu, mem_biUnion.mpr ⟨z, mem_univ _, hz⟩⟩
      have h3 := (card_le_card h2).trans card_biUnion_le
      rw [card_univ] at h3
      calc (Fintype.card Ω : ℝ) ≤ ∑ u ∈ Icc u₀ N, (#(univ.biUnion (bad u)) : ℝ) := by exact_mod_cast h3
        _ ≤ _ := sum_le_sum fun u _ => by exact_mod_cast card_biUnion_le
    have h4 : (#(Icc u₀ N) : ℝ) ≤ Real.exp Λ := by
      refine le_trans ?_ hV
      have : #(Icc u₀ N) ≤ N := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have h5 : (Fintype.card Ω : ℝ) ≤ Real.exp (-Λ) * Fintype.card Ω := by
      calc (Fintype.card Ω : ℝ) ≤ ∑ u ∈ Icc u₀ N, ∑ z, (#(bad u z) : ℝ) := h1
        _ ≤ ∑ _u ∈ Icc u₀ N, Real.exp (-(2 * Λ)) * Fintype.card Ω :=
            sum_le_sum fun u hu => hcount u (mem_Icc.mp hu).1
        _ = #(Icc u₀ N) * (Real.exp (-(2 * Λ)) * Fintype.card Ω) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ Real.exp Λ * (Real.exp (-(2 * Λ)) * Fintype.card Ω) := by gcongr
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have h6 : Real.exp (-Λ) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    nlinarith
  refine ⟨ξ, fun u hu S A h1 h2 h3 => ?_⟩
  have huN : u ≤ N := by
    have := Fintype.card_le_of_injective (A ⟨0, by omega⟩) fun r r' h =>
      (Prod.mk.inj (h2 (a₁ := (⟨0, by omega⟩, r)) (a₂ := (⟨0, by omega⟩, r')) h)).2
    simpa using this
  by_contra hnot
  apply hξ u (mem_Icc.mpr ⟨hu, huN⟩) (S, A)
  have hg : good u S A := ⟨h1, h2, h3⟩
  simp only [bad, ite_eq_left hg]
  exact mem_filter.mpr ⟨mem_univ _, hnot⟩

/-- **A copy in one spread set.** Let `W` be spread outside `S`, and let `W' ⊆ W` contain a fixed
proportion of `W`, with many points of each role. If the symbols hit on all spread lists, then `W'`
contains the points required in the construction theorem. -/
lemma exists_copy {K : Type} [Fintype V] [DecidableEq V] [DecidableEq X] {b : V → Fin L → X}
    {ξ : Fin L × X × V → K} {G : Fin q → Fin q → K} {D u₀ : ℕ} (hq : 1 ≤ q)
    (hsym : ∀ u, u₀ ≤ u → ∀ (S : Finset (Fin L)) (A : Fin q → Fin u → V),
      #S < L → (Function.Injective fun x : Fin q × Fin u => A x.1 x.2) →
      (∀ c, ∀ J, Disjoint J S → ∀ v : Fin L → X, D ^ #J * #{r | ∀ i ∈ J, b (A c r) i = v i} ≤ u) →
      Hit b S A G ξ)
    {S : Finset (Fin L)} {W W' : Finset V} (role : V → Fin q) (hS : #S < L) (hWW : W' ⊆ W)
    (hW : SpreadSet b (1024 * q * D) S W) (hWc : 1024 * q * u₀ ≤ #W) (hW' : #W ≤ 256 * #W')
    (hfull : ∀ c, #W' ≤ 4 * q * #{x ∈ W' | role x = c}) :
    ∃ x : Fin q → V, (∀ a, x a ∈ W' ∧ role (x a) = a) ∧
      (∀ a c, a ≠ c → ∀ i, b (x a) i = b (x c) i ↔ i ∈ S) ∧
      ∀ a c, a ≠ c → ∀ i ∉ S, ξ (i, b (x a) i, x c) = G a c := by
  classical
  -- `u` points of each role
  set u := (#W' + (4 * q - 1)) / (4 * q) with hu
  have hq4 : 0 < 4 * q := by omega
  have hWu : #W' ≤ 4 * q * u := by
    have h1 := Nat.div_add_mod (#W' + (4 * q - 1)) (4 * q)
    have h2 := Nat.mod_lt (#W' + (4 * q - 1)) hq4
    rw [← hu] at h1
    omega
  have hWu2 : #W ≤ 1024 * q * u := by
    calc #W ≤ 256 * #W' := hW'
      _ ≤ 256 * (4 * q * u) := Nat.mul_le_mul_left _ hWu
      _ = _ := by ring
  have hule : ∀ c, u ≤ #{x ∈ W' | role x = c} := by
    intro c
    rw [hu, Nat.div_le_iff_le_mul_add_pred hq4]
    have := hfull c
    omega
  have hq1024 : 0 < 1024 * q := by omega
  have hu₀ : u₀ ≤ u := Nat.le_of_mul_le_mul_left (hWc.trans hWu2) hq1024
  have hlist : ∀ c, ∃ A : Fin u → V, Function.Injective A ∧ ∀ r, A r ∈ W' ∧ role (A r) = c := by
    intro c
    obtain ⟨C, hC, hCc⟩ := exists_subset_card_eq (hule c)
    refine ⟨fun r => (C.equivFinOfCardEq hCc).symm r, fun r r' h => ?_, fun r => ?_⟩
    · exact (C.equivFinOfCardEq hCc).symm.injective (Subtype.ext h)
    · exact mem_filter.mp (hC ((C.equivFinOfCardEq hCc).symm r).2)
  choose A hAinj hA using hlist
  have hAinj' : Function.Injective fun x : Fin q × Fin u => A x.1 x.2 := by
    rintro ⟨a, r⟩ ⟨c, r'⟩ h
    simp only at h
    have h1 : a = c := by rw [← (hA a r).2, ← (hA c r').2, h]
    subst h1
    rw [hAinj a h]
  obtain ⟨s, hs, hhit⟩ := hsym u hu₀ S A hS hAinj' (by
    intro c J hJ v
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · simp
    have h1 := hW.2 J hJ v
    have h2 : #{r | ∀ i ∈ J, b (A c r) i = v i} ≤ #{x ∈ W | ∀ i ∈ J, b x i = v i} := by
      refine card_le_card_of_injOn (A c) (fun r hr => ?_) fun r _ r' _ h => hAinj c h
      have := (mem_filter.mp (mem_coe.mp hr)).2
      exact mem_coe.mpr (mem_filter.mpr ⟨hWW (hA c r).1, this⟩)
    have h3 : 1024 * q ≤ (1024 * q) ^ #J := Nat.le_self_pow (card_pos.mpr hJne).ne' _
    refine Nat.le_of_mul_le_mul_left (c := 1024 * q) ?_ hq1024
    calc 1024 * q * (D ^ #J * #{r | ∀ i ∈ J, b (A c r) i = v i})
        ≤ (1024 * q) ^ #J * (D ^ #J * #{x ∈ W | ∀ i ∈ J, b x i = v i}) :=
          Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ h2)
      _ = (1024 * q * D) ^ #J * #{x ∈ W | ∀ i ∈ J, b x i = v i} := by rw [mul_pow (1024 * q) D]; ring
      _ ≤ #W := h1
      _ ≤ _ := hWu2)
  refine ⟨fun c => A c (s c), fun a => hA a _, fun a c hac i => ⟨fun h => ?_, fun hi => ?_⟩,
    fun a c hac i hi => hhit i hi a c hac⟩
  · by_contra hi
    exact (mem_filter.mp hs).2 i hi a c hac h
  · exact hW.1 i hi _ (hWW (hA a _).1) _ (hWW (hA c _).1)

/-- **The construction**, under numerical conditions on the parameters. -/
theorem exists_construction {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {B D N g r n : ℕ}
    {Λ : ℝ} (G : Fin q → Fin q → K) (hK : Fintype.card K ≤ B) (hB : 2 ≤ B) (hq : 2 ≤ q) (hL : 12 ≤ L)
    (hg : 1 ≤ g) (hΛ : (L : ℝ) ≤ Λ) (hV : (N : ℝ) ≤ Real.exp Λ)
    (hD : 80 * B * q ^ 3 * (q + 3) * L * Λ ≤ D) (hroles : 8192 * q * Λ < L ^ 3)
    (hf : L * (Fintype.card (Triple L) * (256 * (1024 * q * D) ^ L)) ≤ g) (hr : 32 * r ≤ L)
    (hN : N * (12 * 2 ^ L) ≤ g ^ r) (hN2 : 4 * N ^ 2 ≤ (g ^ 2) ^ L)
    (hlists : Fintype.card (Lists L (Fin (g ^ 2)) (256 * (1024 * q * D) ^ L)) ≤ 2 ^ ((n + 1) / 2))
    (hn : 256 * (g ^ 2) ^ 3 * (256 * (1024 * q * D) ^ L) * (1024 * q * (B ^ (q ^ 2 * L) * D)) ≤ n) :
    ∃ (b : Fin N → Fin L → Fin (g ^ 2)) (ρ : Finset (Fin L) → Fin N → Fin q)
      (ξ : Fin L → Fin (g ^ 2) → Fin N → K),
      ∀ A : Finset (Fin N), #A = n → ∃ (S : Finset (Fin L)) (x : Fin q → Fin N),
        (∀ a, x a ∈ A ∧ ρ S (x a) = a) ∧
        (∀ a c, a ≠ c → ∀ i, b (x a) i = b (x c) i ↔ i ∈ S) ∧
        ∀ a c, a ≠ c → ∀ i ∉ S, ξ i (b (x a) i) (x c) = G a c := by
  classical
  have hLr : (12 : ℝ) ≤ L := by exact_mod_cast hL
  have hΛ1 : 1 ≤ Λ := by linarith
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hqD : 2 * q ≤ D := by
    have h1 : (2 * q : ℝ) ≤ 80 * B * q ^ 3 * (q + 3) * L * Λ := by
      calc (2 * q : ℝ) ≤ 80 * 1 * (q * 1) * 1 * 1 * 1 := by linarith
        _ ≤ 80 * B * (q * q ^ 2) * (q + 3) * L * Λ := by
            gcongr
            · linarith
            · nlinarith
            · linarith
            · linarith
        _ = _ := by ring
    exact_mod_cast h1.trans hD
  have hD1 : 1 ≤ D := by omega
  set u₀ := B ^ (q ^ 2 * L) * D with hu₀
  have hu₀D : D ≤ u₀ := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hcardX : Fintype.card (Fin (g ^ 2)) = g ^ 2 := Fintype.card_fin _
  have : Nonempty (Fin (g ^ 2)) := ⟨⟨0, Nat.pow_pos hg⟩⟩
  have hDD : 1 ≤ 1024 * q * D := Nat.mul_pos (by omega) hD1
  have hw₀ : 1 ≤ 1024 * q * u₀ := Nat.mul_pos (by omega) (by omega)
  have hn3 : 3 ≤ n := by
    refine le_trans ?_ hn
    have h1 : 1 ≤ 256 * (g ^ 2) ^ 3 * (256 * (1024 * q * D) ^ L) :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (Nat.pow_pos hg)))
        (Nat.mul_pos (by norm_num) (Nat.pow_pos hDD))
    calc 3 ≤ 1 * (1024 * q * u₀) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  -- the words, the symbols and the extracted sets
  obtain ⟨b, hbinj, hb⟩ := exists_words (X := Fin (g ^ 2)) (L := L) (f := 256 * (1024 * q * D) ^ L)
    (N := N) (n := n) hg hn3 hcardX hf hr hN
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact hN2) hlists
  obtain ⟨ξ, hξ⟩ := exists_symbols b G hK hB hq hΛ (by omega) (by rw [Fintype.card_fin]; exact hV) hD
    (u₀ := u₀) le_rfl
  have hext : ∀ Y : {Y : Finset (Fin N) // #Y = n}, ∃ R : Finset (Finset (Fin L) × Finset (Fin N) × Finset (Fin N)),
      (∀ r ∈ R, r.2.2 ⊆ r.2.1 ∧ r.2.1 ⊆ Y.1 ∧ SpreadSet b (1024 * q * D) r.1 r.2.1 ∧
        1024 * q * u₀ ≤ #r.2.1 ∧ #r.2.1 ≤ 256 * #r.2.2) ∧
      (∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → r.1 = r'.1 → Disjoint r.2.2 r'.2.2) ∧
      L ^ 3 * n ≤ 1024 * ∑ r ∈ R, #r.2.2 := by
    intro Y
    obtain ⟨R, h1, h2, h3⟩ := exists_extraction b hDD hw₀ hL Y.1
      (by rw [hcardX, Y.2]; exact hn) (fun σ => by rw [Y.2]; exact hb σ Y.1 Y.2)
    exact ⟨R, h1, h2, by rwa [Y.2] at h3⟩
  choose R hR hRd hRm using hext
  -- the roles
  let Ω := Finset (Fin L) × Fin N → Fin q
  have hFin : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  let 𝓑 : {Y : Finset (Fin N) // #Y = n} → Finset (Finset (Fin L) × Finset (Fin N)) := fun Y =>
    (R Y).image fun r => (r.1, r.2.2)
  let bad : {Y : Finset (Fin N) // #Y = n} → Finset Ω := fun Y =>
    {ρ | ∀ β ∈ 𝓑 Y, ∃ c, 4 * q * #{x ∈ β.2 | ρ (β.1, x) = c} < #β.2}
  have hbig : ∀ Y, ∀ r ∈ R Y, 4 * q * u₀ ≤ #r.2.2 := by
    intro Y r hr
    obtain ⟨-, -, -, h4, h5⟩ := hR Y r hr
    have : 256 * (4 * q * u₀) ≤ 256 * #r.2.2 := by
      calc _ = 1024 * q * u₀ := by ring
        _ ≤ _ := h4.trans h5
    omega
  have hbad : ∀ Y, (#(bad Y) : ℝ) ≤ Real.exp (-(L ^ 3 * n / (8192 * q))) * Fintype.card Ω := by
    intro Y
    have h1 := card_all_deficient_le (I := Finset (Fin L)) (V := Fin N) (q := q) (by omega) (𝓑 Y) (by
        intro β hβ
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hβ
        refine le_trans ?_ (hbig Y r hr)
        calc 8 * q ^ 2 = 4 * q * (2 * q) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (hqD.trans hu₀D)) (by
        intro β hβ β' hβ' hS hne
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hβ
        obtain ⟨r', hr', rfl⟩ := mem_image.mp hβ'
        exact hRd Y r hr r' hr' (fun h => hne (by rw [h])) hS)
    refine h1.trans ?_
    have h2 : ∑ β ∈ 𝓑 Y, #β.2 = ∑ r ∈ R Y, #r.2.2 := by
      refine sum_image fun r hr r' hr' h => ?_
      by_contra hne
      obtain ⟨h3, h4⟩ := Prod.mk.inj h
      have h5 := hRd Y r hr r' hr' hne h3
      rw [← h4, disjoint_self_iff_empty] at h5
      have h6 := hbig Y r hr
      rw [h5] at h6
      have : 0 < 4 * q * u₀ := Nat.mul_pos (by omega) (by omega)
      simp at h6
      omega
    rw [h2]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
    have h3 : ((L : ℝ) ^ 3 * n) ≤ 1024 * ((∑ r ∈ R Y, #r.2.2 : ℕ) : ℝ) := by exact_mod_cast hRm Y
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((L : ℝ) ^ 3 * n) * (8 * q) ≤ 1024 * ((∑ r ∈ R Y, #r.2.2 : ℕ) : ℝ) * (8 * q) := by gcongr
      _ = _ := by ring
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ω, ρ ∉ univ.biUnion bad := by
    by_contra! hcon
    have h1 : (Fintype.card Ω : ℝ) ≤ ∑ Y, (#(bad Y) : ℝ) := by
      have h2 : #(univ : Finset Ω) ≤ ∑ Y, #(bad Y) :=
        (card_le_card fun ρ _ => hcon ρ).trans card_biUnion_le
      rw [card_univ] at h2
      exact_mod_cast h2
    have h2 : (Fintype.card {Y : Finset (Fin N) // #Y = n} : ℝ) ≤ Real.exp (n * Λ) := by
      rw [Fintype.card_finset_len, Fintype.card_fin]
      calc (N.choose n : ℝ) ≤ (N : ℝ) ^ n := by exact_mod_cast Nat.choose_le_pow _ _
        _ ≤ Real.exp Λ ^ n := by gcongr
        _ = _ := (Real.exp_natCast_mul _ _).symm
    have h3 : (Fintype.card Ω : ℝ)
        ≤ Real.exp (n * Λ - L ^ 3 * n / (8192 * q)) * Fintype.card Ω := by
      calc (Fintype.card Ω : ℝ) ≤ ∑ Y, (#(bad Y) : ℝ) := h1
        _ ≤ ∑ _Y : {Y : Finset (Fin N) // #Y = n},
              Real.exp (-(L ^ 3 * n / (8192 * q))) * Fintype.card Ω := sum_le_sum fun Y _ => hbad Y
        _ = Fintype.card {Y : Finset (Fin N) // #Y = n}
              * (Real.exp (-(L ^ 3 * n / (8192 * q))) * Fintype.card Ω) := by
            rw [sum_const, nsmul_eq_mul, card_univ]
        _ ≤ Real.exp (n * Λ) * (Real.exp (-(L ^ 3 * n / (8192 * q))) * Fintype.card Ω) := by gcongr
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2
    have h4 : n * Λ < L ^ 3 * n / (8192 * q) := by
      rw [lt_div_iff₀ (by positivity)]
      calc n * Λ * (8192 * q) = n * (8192 * q * Λ) := by ring
        _ < n * L ^ 3 := by gcongr
        _ = _ := mul_comm _ _
    have h5 : Real.exp (n * Λ - L ^ 3 * n / (8192 * q)) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    nlinarith
  refine ⟨b, fun S x => ρ (S, x), fun i v x => ξ (i, v, x), fun A hA => ?_⟩
  -- some extracted set has many points of each role
  have h1 : ρ ∉ bad ⟨A, hA⟩ := fun h => hρ (mem_biUnion.mpr ⟨_, mem_univ _, h⟩)
  simp only [bad, 𝓑, mem_filter, mem_univ, true_and, forall_mem_image] at h1
  push Not at h1
  obtain ⟨r, hr, hfull⟩ := h1
  obtain ⟨h2, h3, h4, h5, h6⟩ := hR ⟨A, hA⟩ r hr
  have hSL : #r.1 < L := by
    by_contra! h
    have hS : r.1 = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa using h))
    have h7 : 2 ≤ 1024 * q * u₀ := by nlinarith
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < #r.2.1)
    exact hxy (hbinj (funext fun i => h4.1 i (by rw [hS]; exact mem_univ _) x hx y hy))
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_copy (by omega) hξ (fun x => ρ (r.1, x)) hSL h2 h4 h5 h6 hfull
  exact ⟨r.1, x, fun a => ⟨h3 (h2 (hx1 a).1), (hx1 a).2⟩, hx2, hx3⟩

/-- The construction with `L = 32 r` positions, for large `r`. All sizes are powers of two. -/
lemma exists_construction_of_large {s q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) (G : Fin q → Fin q → Fin s) :
    ∀ᶠ r : ℕ in atTop, ∀ n,
      2 ^ ((226 + 9 * q + s * q ^ 2) * (Nat.clog 2 (32 * r) * (32 * r))) ≤ n →
      ∃ (N L m : ℕ) (b : Fin N → Fin L → Fin m) (ρ : Finset (Fin L) → Fin N → Fin q)
        (ξ : Fin L → Fin m → Fin N → Fin s), 2 ^ (Nat.clog 2 (32 * r) * r ^ 2) ≤ N ∧
        ∀ A : Finset (Fin N), #A = n → ∃ (S : Finset (Fin L)) (x : Fin q → Fin N),
          (∀ a, x a ∈ A ∧ ρ S (x a) = a) ∧
          (∀ a c, a ≠ c → ∀ i, b (x a) i = b (x c) i ↔ i ∈ S) ∧
          ∀ a c, a ≠ c → ∀ i ∉ S, ξ i (b (x a) i) (x c) = G a c := by
  -- the logarithm of `L` is much smaller than `L`
  set c₁ : ℕ := 80 * (s + 1) * q ^ 3 * (q + 3) * (26 + q) + 8192 * q * (26 + q) with hc₁
  have hlog : ∀ᶠ r : ℕ in atTop, c₁ * Nat.clog 2 (32 * r) < 32 * r := by
    have h1 : ∀ᶠ m : ℕ in atTop, c₁ * (m + 6) < 2 ^ m := by
      have h2 : ∀ m : ℕ, m ^ 2 ≤ 4 * 2 ^ m := by
        intro m
        have h3 : m ^ 2 + 2 * m + 3 ≤ 3 * 2 ^ m := by
          induction m with
          | zero => norm_num
          | succ m ih => rw [pow_succ 2 m]; nlinarith
        omega
      filter_upwards [eventually_ge_atTop (8 * c₁ + 6)] with m hm
      have h3 := h2 m
      have h4 : (8 * c₁ + 6) * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm
      have h5 : (8 * c₁ + 6) * m = 8 * (c₁ * m) + 6 * m := by ring
      have h6 : c₁ * 6 ≤ c₁ * m := Nat.mul_le_mul_left _ (by omega)
      have h7 : c₁ * (m + 6) = c₁ * m + c₁ * 6 := by ring
      omega
    have h2 : Tendsto (fun r : ℕ => Nat.log 2 r) atTop atTop :=
      tendsto_atTop.mpr fun m => (eventually_ge_atTop (2 ^ m)).mono fun r hr =>
        Nat.le_log_of_pow_le (by norm_num) hr
    filter_upwards [h2.eventually h1, eventually_ge_atTop 1] with r hr hr1
    have h3 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
    have h4 : Nat.clog 2 (32 * r) ≤ Nat.log 2 r + 6 := by
      refine Nat.clog_le_of_le_pow ?_
      have h5 : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
      calc 32 * r ≤ 32 * 2 ^ (Nat.log 2 r + 1) := by omega
        _ = _ := by ring
    calc c₁ * Nat.clog 2 (32 * r) ≤ c₁ * (Nat.log 2 r + 6) := Nat.mul_le_mul_left _ h4
      _ < 2 ^ Nat.log 2 r := hr
      _ ≤ 32 * r := by omega
  filter_upwards [hlog, eventually_ge_atTop 2] with r hrlog hr2 n hn
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  -- the parameters are kept opaque, so that Lean does not try to evaluate them
  obtain ⟨L, hL⟩ : ∃ L, L = 32 * r := ⟨_, rfl⟩
  rw [← hL] at hrlog hn ⊢
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.clog 2 L := ⟨_, rfl⟩
  rw [← hℓ] at hrlog hn ⊢
  have hL1 : 1 ≤ L := by omega
  have hLℓ : L ≤ 2 ^ ℓ := by rw [hℓ]; exact Nat.le_pow_clog (by norm_num) L
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; exact Nat.clog_pos (by norm_num) (by omega)
  have hq2 : q ≤ 2 ^ q := (Nat.lt_two_pow_self).le
  have hs2 : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
  -- the square root `g` of the size of the alphabet
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (26 + q) * (ℓ * L) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 2 ^ γ := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = L ^ 4 := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f, f = 256 * (1024 * q * D) ^ L := ⟨_, rfl⟩
  have a1 : 1 ≤ ℓ * L := Nat.mul_pos hℓ1 hL1
  have a2 : ℓ ≤ ℓ * L := Nat.le_mul_of_pos_right _ hL1
  have a3 : L ≤ ℓ * L := Nat.le_mul_of_pos_left _ hℓ1
  have a4 : q * L ≤ q * (ℓ * L) := Nat.mul_le_mul_left _ a3
  have hγ' : γ = 26 * (ℓ * L) + q * (ℓ * L) := by rw [hγ]; ring
  have hγL : L + 4 ≤ γ := by omega
  have hg1 : 1 ≤ g := by rw [hg]; exact Nat.one_le_two_pow
  have hD : D ≤ 2 ^ (4 * ℓ) := by
    calc D = L ^ 4 := hDdef
      _ ≤ (2 ^ ℓ) ^ 4 := Nat.pow_le_pow_left hLℓ 4
      _ = _ := by rw [← pow_mul, mul_comm]
  have hf0 : D * f ≤ g := by
    have h1 : 1024 * q * D ≤ 2 ^ (10 + q + 4 * ℓ) := by
      calc 1024 * q * D ≤ 2 ^ 10 * 2 ^ q * 2 ^ (4 * ℓ) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hq2) hD
        _ = _ := by rw [← pow_add, ← pow_add]
    have h2 : f ≤ 2 ^ (8 + (10 + q + 4 * ℓ) * L) := by
      calc f = 256 * (1024 * q * D) ^ L := hfdef
        _ ≤ 2 ^ 8 * (2 ^ (10 + q + 4 * ℓ)) ^ L :=
            Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 L)
        _ = _ := by rw [← pow_mul, ← pow_add]
    calc D * f ≤ 2 ^ (4 * ℓ) * 2 ^ (8 + (10 + q + 4 * ℓ) * L) := Nat.mul_le_mul hD h2
      _ = 2 ^ (4 * ℓ + (8 + (10 + q + 4 * ℓ) * L)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ γ := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h3 : (10 + q + 4 * ℓ) * L = 10 * L + q * L + 4 * (ℓ * L) := by ring
          omega
      _ = g := hg.symm
  have hT : Fintype.card (Triple L) ≤ L ^ 3 := by have := card_triple_le L; omega
  have hf : L * (Fintype.card (Triple L) * f) ≤ g := by
    refine le_trans ?_ hf0
    calc L * (Fintype.card (Triple L) * f) ≤ L * (L ^ 3 * f) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hT)
      _ = D * f := by rw [hDdef]; ring
  have hγg : γ ≤ g := by rw [hg]; exact (Nat.lt_two_pow_self).le
  -- `n` is large enough
  have hnbig : 2 ^ (18 + q + s * (q ^ 2 * L) + 8 * γ) ≤ n := by
    refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hn
    have a5 : s * (q ^ 2 * L) ≤ s * (q ^ 2 * (ℓ * L)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a3)
    have a6 : q * 1 ≤ q * (ℓ * L) := Nat.mul_le_mul_left _ a1
    have a7 : (226 + 9 * q + s * q ^ 2) * (ℓ * L)
        = 226 * (ℓ * L) + 9 * (q * (ℓ * L)) + s * (q ^ 2 * (ℓ * L)) := by ring
    omega
  have hg8 : g ^ 8 = 2 ^ (8 * γ) := by rw [hg, ← pow_mul, mul_comm]
  have hn8 : 4 * g ^ 8 ≤ n := by
    refine le_trans ?_ hnbig
    calc 4 * g ^ 8 = 2 ^ 2 * 2 ^ (8 * γ) := by rw [hg8]; norm_num
      _ = 2 ^ (2 + 8 * γ) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN : g ^ (r - 1) = 2 ^ (γ * (r - 1)) := by rw [hg, ← pow_mul]
  -- the real parameter `Λ`
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = ((γ * r : ℕ) : ℝ) := ⟨_, rfl⟩
  have hΛle : Λ ≤ (26 + q) * ℓ * L ^ 2 := by
    have h1 : γ * r ≤ (26 + q) * ℓ * L ^ 2 := by
      calc γ * r ≤ γ * L := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [hγ]; ring
    rw [hΛ]
    exact_mod_cast h1
  have hc₁ℓ : (c₁ : ℝ) * ℓ < L := by exact_mod_cast hrlog
  have hc₁r : (c₁ : ℝ) = 80 * (s + 1) * q ^ 3 * (q + 3) * (26 + q) + 8192 * q * (26 + q) := by
    rw [hc₁]; push_cast; ring
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  -- the conditions of the previous theorem
  have c1 : (L : ℝ) ≤ Λ := by
    have : L ≤ γ * r := le_trans (by omega : L ≤ γ) (Nat.le_mul_of_pos_right _ (by omega))
    rw [hΛ]
    exact_mod_cast this
  have c2 : ((g ^ (r - 1) : ℕ) : ℝ) ≤ Real.exp Λ := by
    have h1 : g ^ (r - 1) ≤ 2 ^ (γ * r) := by
      rw [hN]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc ((g ^ (r - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (γ * r) := by exact_mod_cast h1
      _ ≤ Real.exp 1 ^ (γ * r) := by gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = _ := by rw [Real.exp_one_pow, hΛ]
  have c3 : 80 * ((s + 1 : ℕ) : ℝ) * q ^ 3 * (q + 3) * L * Λ ≤ D := by
    have h1 : 80 * (s + 1 : ℝ) * q ^ 3 * (q + 3) * (26 + q) * ℓ ≤ L := by
      refine le_trans ?_ hc₁ℓ.le
      rw [hc₁r]
      have : (0 : ℝ) ≤ 8192 * q * (26 + q) * ℓ := by positivity
      linarith
    rw [hDdef]
    push_cast
    calc 80 * (s + 1 : ℝ) * q ^ 3 * (q + 3) * L * Λ
        ≤ 80 * (s + 1 : ℝ) * q ^ 3 * (q + 3) * L * ((26 + q) * ℓ * L ^ 2) := by gcongr
      _ = (80 * (s + 1 : ℝ) * q ^ 3 * (q + 3) * (26 + q) * ℓ) * L ^ 3 := by ring
      _ ≤ (L : ℝ) * L ^ 3 := by gcongr
      _ = _ := by ring
  have c4 : 8192 * (q : ℝ) * Λ < L ^ 3 := by
    have h1 : 8192 * (q : ℝ) * (26 + q) * ℓ < L := by
      refine lt_of_le_of_lt ?_ hc₁ℓ
      rw [hc₁r]
      have : (0 : ℝ) ≤ 80 * (s + 1) * q ^ 3 * (q + 3) * (26 + q) * ℓ := by positivity
      linarith
    calc 8192 * (q : ℝ) * Λ ≤ 8192 * q * ((26 + q) * ℓ * L ^ 2) := by gcongr
      _ = (8192 * (q : ℝ) * (26 + q) * ℓ) * L ^ 2 := by ring
      _ < (L : ℝ) * L ^ 2 := by gcongr
      _ = _ := by ring
  have c5 : g ^ (r - 1) * (12 * 2 ^ L) ≤ g ^ r := by
    have h1 : 12 * 2 ^ L ≤ g := by
      calc 12 * 2 ^ L ≤ 2 ^ L * 2 ^ 4 := by omega
        _ = 2 ^ (L + 4) := (pow_add _ _ _).symm
        _ ≤ 2 ^ γ := Nat.pow_le_pow_right (by norm_num) hγL
        _ = g := hg.symm
    calc g ^ (r - 1) * (12 * 2 ^ L) ≤ g ^ (r - 1) * g := Nat.mul_le_mul_left _ h1
      _ = g ^ (r - 1 + 1) := (pow_succ _ _).symm
      _ = _ := by congr 1; omega
  have c6 : 4 * (g ^ (r - 1)) ^ 2 ≤ (g ^ 2) ^ L := by
    have h1 : 4 ≤ g ^ 2 := by
      have h2 : 2 ≤ g := by
        rw [hg]
        calc 2 = 2 ^ 1 := rfl
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    calc 4 * (g ^ (r - 1)) ^ 2 ≤ g ^ 2 * (g ^ (r - 1)) ^ 2 := Nat.mul_le_mul_right _ h1
      _ = (g * g ^ (r - 1)) ^ 2 := (mul_pow _ _ _).symm
      _ = (g ^ (r - 1 + 1)) ^ 2 := congrArg (· ^ 2) (pow_succ' g (r - 1)).symm
      _ = (g ^ 2) ^ (r - 1 + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have c7 : Fintype.card (Lists L (Fin (g ^ 2)) f) ≤ 2 ^ ((n + 1) / 2) := by
    have h2 : ∀ T : Triple L, Fintype.card ((T.1 → Fin (g ^ 2)) → Fin L → Fin f → Fin (g ^ 2))
        = (g ^ 2) ^ (f * L * (g ^ 2) ^ 3) := by
      intro T
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, T.2, ← pow_mul, ← pow_mul, ← mul_assoc]
    have h1 : Fintype.card (Lists L (Fin (g ^ 2)) f)
        = 2 ^ (γ * 2 * (f * L * (g ^ 2) ^ 3) * Fintype.card (Triple L)) := by
      rw [Fintype.card_pi, prod_congr rfl fun T _ => h2 T, prod_const, card_univ, ← pow_mul]
      have h4 : g ^ 2 = 2 ^ (γ * 2) := by rw [hg, ← pow_mul]
      calc (g ^ 2) ^ (f * L * (g ^ 2) ^ 3 * Fintype.card (Triple L))
          = (2 ^ (γ * 2)) ^ (f * L * (g ^ 2) ^ 3 * Fintype.card (Triple L)) :=
            congrArg (· ^ (f * L * (g ^ 2) ^ 3 * Fintype.card (Triple L))) h4
        _ = _ := by rw [← pow_mul, mul_assoc (γ * 2)]
    rw [h1]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h3 : γ * 2 * (f * L * (g ^ 2) ^ 3) * Fintype.card (Triple L) ≤ 2 * g ^ 8 := by
      calc _ = 2 * (γ * (L * (Fintype.card (Triple L) * f)) * g ^ 6) := by ring
        _ ≤ 2 * (g * g * g ^ 6) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hγg hf))
        _ = _ := by ring
    omega
  have c8 : 256 * (g ^ 2) ^ 3 * f * (1024 * q * ((s + 1) ^ (q ^ 2 * L) * D)) ≤ n := by
    refine le_trans ?_ hnbig
    have h1 : (s + 1) ^ (q ^ 2 * L) ≤ 2 ^ (s * (q ^ 2 * L)) := by
      calc _ ≤ (2 ^ s) ^ (q ^ 2 * L) := Nat.pow_le_pow_left hs2 _
        _ = _ := by rw [← pow_mul]
    calc 256 * (g ^ 2) ^ 3 * f * (1024 * q * ((s + 1) ^ (q ^ 2 * L) * D))
        = 2 ^ 18 * q * (s + 1) ^ (q ^ 2 * L) * (g ^ 6 * (D * f)) := by ring
      _ ≤ 2 ^ 18 * 2 ^ q * 2 ^ (s * (q ^ 2 * L)) * (g ^ 6 * (g * g)) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq2) h1)
            (Nat.mul_le_mul_left _ (hf0.trans (Nat.le_mul_of_pos_left _ hg1)))
      _ = 2 ^ 18 * 2 ^ q * 2 ^ (s * (q ^ 2 * L)) * 2 ^ (8 * γ) := by rw [← hg8]; ring
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]
  rw [hfdef] at hf c7 c8
  obtain ⟨b, ρ, ξ, h⟩ := exists_construction (L := L) (q := q) (B := s + 1) (D := D)
    (N := g ^ (r - 1)) (g := g) (r := r) (n := n) (Λ := Λ) G
    (by simp) (by omega) hq (by omega) hg1 c1 c2 c3 c4 hf (by omega) c5 c6 c7 c8
  refine ⟨_, _, _, b, ρ, ξ, ?_, h⟩
  rw [hN]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have h1 : r' + 2 - 1 = r' + 1 := by omega
  rw [h1, hγ, hL]
  calc ℓ * (r' + 2) ^ 2 ≤ ℓ * (26 * (32 * (r' + 2)) * (r' + 1)) := by
        refine Nat.mul_le_mul_left _ ?_
        have h2 : r' + 2 ≤ 832 * (r' + 1) := by omega
        calc (r' + 2) ^ 2 = (r' + 2) * (r' + 2) := sq _
          _ ≤ 832 * (r' + 1) * (r' + 2) := Nat.mul_le_mul_right _ h2
          _ = _ := by ring
    _ ≤ ℓ * ((26 + q) * (32 * (r' + 2)) * (r' + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    _ = _ := by ring

/-- **The construction theorem.** -/
theorem constructionTheorem : ConstructionTheorem := by
  intro s q bar Q hs hq
  let G : Fin q → Fin q → Fin s := fun a c => (Q.label a c).getD ⟨0, hs⟩
  set C : ℝ := 32 * (226 + 9 * q + s * q ^ 2) with hC
  have hC1 : 7232 ≤ C := by
    have : (0 : ℝ) ≤ 9 * q + s * q ^ 2 := by positivity
    rw [hC]; linarith
  have hC0 : 0 < C := by linarith
  refine ⟨1 / (8 * C ^ 2), by positivity, ?_⟩
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (exists_construction_of_large hs hq G)
  have hy : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- `log y` is much smaller than `√y`
  have hlog : ∀ᶠ y : ℝ in atTop, C * Real.log y ≤ 16 * √y := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (c := 16 / C) (by positivity)
    filter_upwards [h1, eventually_ge_atTop 1] with y h1 hy1
    rw [Real.norm_of_nonneg (Real.log_nonneg hy1), Real.norm_of_nonneg (by positivity),
      ← Real.sqrt_eq_rpow, div_mul_eq_mul_div, le_div_iff₀ hC0] at h1
    linarith
  filter_upwards [hy.eventually hlog, hy.eventually_ge_atTop (Real.exp 1),
    hy.eventually_ge_atTop ((16 * ((r₀ : ℝ) + 2)) ^ 2), eventually_ge_atTop 1] with n h1 h2 h3 hn1
  set y := Real.log n with hydef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hy0 : 0 < y := (Real.exp_pos 1).trans_le h2
  have hly : 1 ≤ Real.log y := by rwa [Real.le_log_iff_exp_le hy0]
  have hly0 : 0 < Real.log y := by linarith
  set z := y / (C * Real.log y) with hz
  have hz0 : 0 < z := by positivity
  have hsq : √y ≤ 16 * z := by
    rw [hz, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc √y * (C * Real.log y) ≤ √y * (16 * √y) := by gcongr
      _ = 16 * (√y * √y) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hy0.le]
  have hr₀0 : (0 : ℝ) ≤ r₀ := by positivity
  have hzr : (r₀ : ℝ) + 2 ≤ z := by
    have h4 : 16 * ((r₀ : ℝ) + 2) ≤ √y := Real.le_sqrt_of_sq_le h3
    linarith
  set r := ⌊z⌋₊ with hr
  have hrz : (r : ℝ) ≤ z := Nat.floor_le hz0.le
  have hzr1 : z < r + 1 := Nat.lt_floor_add_one z
  have hr2 : r₀ + 1 ≤ r := by
    have : ((r₀ : ℝ) + 1) ≤ r := by linarith
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hzhalf : z / 2 ≤ r := by linarith
  set ℓ := Nat.clog 2 (32 * r) with hℓ
  have h1lt : 1 < 32 * r := by omega
  -- `ℓ log 2` lies between `log y / 2` and `log y`
  have hℓup : (ℓ : ℝ) * Real.log 2 ≤ Real.log y := by
    have h4 : 2 ^ ℓ ≤ 64 * r := by
      have h5 := Nat.pow_pred_clog_lt_self 2 h1lt
      rw [← hℓ] at h5
      have h6 : 1 ≤ ℓ := Nat.clog_pos (by norm_num) h1lt
      have h7 : 2 ^ ℓ = 2 * 2 ^ ℓ.pred := by
        rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h6]
      omega
    have h5 : ((2 : ℝ) ^ ℓ) ≤ y := by
      have h6 : ((2 : ℝ) ^ ℓ) ≤ 64 * r := by exact_mod_cast h4
      have h7 : 64 * z ≤ y := by
        rw [hz, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have h8 : 64 ≤ C * Real.log y := by nlinarith
        nlinarith
      linarith
    have h6 := Real.log_le_log (by positivity) h5
    rwa [Real.log_pow] at h6
  have hℓlow : Real.log y / 2 ≤ ℓ * Real.log 2 := by
    have h4 : 32 * r ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num) _
    have h5 : √y ≤ (2 : ℝ) ^ ℓ := by
      have h6 : ((32 * r : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast h4
      push_cast at h6
      linarith
    have h6 := Real.log_le_log (Real.sqrt_pos.mpr hy0) h5
    rwa [Real.log_sqrt hy0.le, Real.log_pow] at h6
  -- the construction works at `n`
  have hsize : 2 ^ ((226 + 9 * q + s * q ^ 2) * (ℓ * (32 * r))) ≤ n := by
    have h4 : (((226 + 9 * q + s * q ^ 2) * (ℓ * (32 * r)) : ℕ) : ℝ) * Real.log 2 ≤ y := by
      push_cast
      calc (226 + 9 * (q : ℝ) + s * q ^ 2) * (ℓ * (32 * r)) * Real.log 2
          = C * r * (ℓ * Real.log 2) := by rw [hC]; ring
        _ ≤ C * z * Real.log y := by gcongr
        _ = y := by rw [hz]; field_simp
    have h5 : ((2 : ℝ) ^ ((226 + 9 * q + s * q ^ 2) * (ℓ * (32 * r)))) ≤ n := by
      rw [← Real.log_le_log_iff (by positivity) hn0, Real.log_pow]
      exact h4
    exact_mod_cast h5
  obtain ⟨N, L, m, b, ρ, ξ, hN, h⟩ := hr₀ r (by omega) n hsize
  refine ⟨N, L, m, b, ρ, ξ, ?_, fun A hA => ?_⟩
  · -- the number of points
    have h4 : (2 : ℝ) ^ (ℓ * r ^ 2) ≤ N := by exact_mod_cast hN
    refine le_trans ?_ h4
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, Real.log_pow]
    push_cast
    calc 1 / (8 * C ^ 2) * y ^ 2 / Real.log y = Real.log y / 2 * (z / 2) ^ 2 := by
          rw [hz]; field_simp; ring
      _ ≤ ℓ * Real.log 2 * r ^ 2 := by gcongr
      _ = _ := by ring
  · obtain ⟨S, x, h4, h5, h6⟩ := h A hA
    refine ⟨S, x, h4, h5, fun a c σ hσ i hi => ?_⟩
    have hac : a ≠ c := by
      rintro rfl
      rw [Q.loopless] at hσ
      exact absurd hσ (by simp)
    rw [h6 a c hac i hi]
    simp [G, hσ]

end ErdosHajnal
