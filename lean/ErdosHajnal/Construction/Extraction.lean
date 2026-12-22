import ErdosHajnal.Construction.Spread
import ErdosHajnal.Construction.Words

/-!
# Many spread sets with different constant coordinates

For every set `T` of three positions we partition most of a set `Y` of `n` points into spread sets `W`,
constant on some `S ⊇ T`. The letters on `S \ T` are then predicted by few lists. For a point with
fewer than `L / 2` predicted positions, the sets `T` that contain no predicted position therefore lead to
different sets `S`. In this way we obtain sets of total size of order `L³ n` that are disjoint whenever
they belong to the same `S`.
-/

open Finset

namespace ErdosHajnal

variable {L : ℕ} {V X : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]

/-- A set of at most `s` elements is covered by a list of length `s`. -/
lemma exists_list {X : Type*} [Nonempty X] (A : Finset X) {s : ℕ} (h : #A ≤ s) :
    ∃ c : Fin s → X, ∀ a ∈ A, ∃ i, c i = a := by
  classical
  refine ⟨fun i => if h : i.1 < #A then A.equivFin.symm ⟨i, h⟩ else Classical.arbitrary X,
    fun a ha => ?_⟩
  refine ⟨⟨A.equivFin ⟨a, ha⟩, (Fin.is_lt _).trans_le h⟩, ?_⟩
  simp

/-- The spread sets for one set `T` of three positions, and lists that predict their letters. -/
lemma exists_triple_pieces [Nonempty X] (b : V → Fin L → X) {D E w : ℕ} (hD : 1 ≤ D) (hE : 1 ≤ E)
    (Y : Finset V) (T : Triple L)
    (hY : E * Fintype.card X ^ 3 * (E * D ^ L) * w ≤ #Y) :
    ∃ (𝒬 : Finset (Finset (Fin L) × Finset V)) (σ : (T.1 → X) → Fin L → Fin (E * D ^ L) → X),
      (∀ β ∈ 𝒬, T.1 ⊆ β.1 ∧ β.2 ⊆ Y ∧ SpreadSet b D β.1 β.2 ∧ w ≤ #β.2) ∧
      (∀ β ∈ 𝒬, ∀ β' ∈ 𝒬, β ≠ β' → Disjoint β.2 β'.2) ∧
      E * #Y ≤ E * ∑ β ∈ 𝒬, #β.2 + 2 * #Y ∧
      ∀ β ∈ 𝒬, ∀ x ∈ β.2, ∀ j ∈ β.1, ∃ k, σ (fun i => b x i) j k = b x j := by
  classical
  let Z : (T.1 → X) → Finset V := fun c => {x ∈ Y | ∀ i : T.1, b x i = c i}
  have hconst : ∀ c, ∀ i ∈ T.1, ∀ x ∈ Z c, ∀ y ∈ Z c, b x i = b y i := fun c i hi x hx y hy =>
    ((mem_filter.mp hx).2 ⟨i, hi⟩).trans ((mem_filter.mp hy).2 ⟨i, hi⟩).symm
  choose 𝒞 h𝒞 h𝒞d h𝒞m using fun c => exists_coordinate_partition (E := E) hD (hconst c)
  have hZd : ∀ c c', c ≠ c' → Disjoint (Z c) (Z c') := by
    intro c c' hne
    rw [disjoint_left]
    intro x hx hx'
    exact hne (funext fun i => ((mem_filter.mp hx).2 i).symm.trans ((mem_filter.mp hx').2 i))
  -- the pieces are not small compared to `Z c`, so there are few of them
  have hsize : ∀ c, ∀ β ∈ 𝒞 c, #(Z c) ≤ E * D ^ L * #β.2 := by
    intro c β hβ
    refine (h𝒞 c β hβ).2.2.2.2.trans ?_
    have h1 : #β.1 - #T.1 ≤ L := (Nat.sub_le _ _).trans ((card_le_univ β.1).trans (by simp))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD h1))
  have hfew : ∀ c, #(𝒞 c) ≤ E * D ^ L := by
    intro c
    rcases (Z c).eq_empty_or_nonempty with h0 | hne
    · have : 𝒞 c = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro β hβ
        obtain ⟨-, h1, -, h2, -⟩ := h𝒞 c β hβ
        rw [h0] at h1
        exact h2.ne_empty (subset_empty.mp h1)
      simp [this]
    · have h1 : ∑ β ∈ 𝒞 c, #β.2 ≤ #(Z c) := by
        rw [← card_biUnion (h𝒞d c)]
        exact card_le_card (biUnion_subset.mpr fun β hβ => (h𝒞 c β hβ).2.1)
      refine Nat.le_of_mul_le_mul_right (c := #(Z c)) ?_ hne.card_pos
      calc #(𝒞 c) * #(Z c) = ∑ _β ∈ 𝒞 c, #(Z c) := by simp
        _ ≤ ∑ β ∈ 𝒞 c, E * D ^ L * #β.2 := sum_le_sum (hsize c)
        _ = E * D ^ L * ∑ β ∈ 𝒞 c, #β.2 := (mul_sum _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
  -- the lists of letters
  let letters : (T.1 → X) → Fin L → Finset X := fun c j =>
    (𝒞 c).image fun β => if h : β.2.Nonempty then b h.choose j else Classical.arbitrary X
  choose σ hσ using fun c j => exists_list (letters c j) (card_image_le.trans (hfew c))
  -- keep the large classes
  let I : Finset (T.1 → X) := {c | #Y ≤ E * Fintype.card X ^ 3 * #(Z c)}
  have hdisj : ∀ c ∈ I, ∀ c' ∈ I, c ≠ c' → Disjoint (𝒞 c) (𝒞 c') := by
    intro c _ c' _ hne
    rw [disjoint_left]
    intro β hβ hβ'
    obtain ⟨-, h1, -, ⟨x, hx⟩, -⟩ := h𝒞 c β hβ
    exact disjoint_left.mp (hZd c c' hne) (h1 hx) ((h𝒞 c' β hβ').2.1 hx)
  refine ⟨I.biUnion 𝒞, σ, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨c, hc, hβ⟩ := mem_biUnion.mp hβ
    obtain ⟨h1, h2, h3, -, -⟩ := h𝒞 c β hβ
    refine ⟨h1, h2.trans (filter_subset _ _), h3, ?_⟩
    have hXpos : 0 < Fintype.card X := Fintype.card_pos
    refine Nat.le_of_mul_le_mul_left (c := E * Fintype.card X ^ 3 * (E * D ^ L)) ?_
      (Nat.mul_pos (Nat.mul_pos hE (Nat.pow_pos hXpos)) (Nat.mul_pos hE (Nat.pow_pos hD)))
    calc _ ≤ #Y := hY
      _ ≤ E * Fintype.card X ^ 3 * #(Z c) := (mem_filter.mp hc).2
      _ ≤ E * Fintype.card X ^ 3 * (E * D ^ L * #β.2) := Nat.mul_le_mul_left _ (hsize c β hβ)
      _ = _ := by ring
  · intro β hβ β' hβ' hne
    obtain ⟨c, hc, hβ⟩ := mem_biUnion.mp hβ
    obtain ⟨c', hc', hβ'⟩ := mem_biUnion.mp hβ'
    by_cases hcc : c = c'
    · subst hcc; exact h𝒞d c β hβ β' hβ' hne
    · exact (hZd c c' hcc).mono (h𝒞 c β hβ).2.1 (h𝒞 c' β' hβ').2.1
  · rw [sum_biUnion hdisj]
    have hYsum : #Y = ∑ c, #(Z c) := by
      rw [card_eq_sum_card_fiberwise (f := fun x => fun i : T.1 => b x i) (t := univ)
        (fun _ _ => by simp)]
      refine sum_congr rfl fun c _ => congrArg card (filter_congr fun x _ => funext_iff)
    have hsplit : ∑ c, #(Z c) = ∑ c ∈ I, #(Z c)
        + ∑ c ∈ univ.filter (fun c => ¬ #Y ≤ E * Fintype.card X ^ 3 * #(Z c)), #(Z c) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    set small := univ.filter (fun c => ¬ #Y ≤ E * Fintype.card X ^ 3 * #(Z c)) with hsmall
    have h1 : E * ∑ c ∈ small, #(Z c) ≤ #Y := by
      have hXpos : 0 < Fintype.card X ^ 3 := Nat.pow_pos Fintype.card_pos
      refine Nat.le_of_mul_le_mul_left (c := Fintype.card X ^ 3) ?_ hXpos
      calc _ = ∑ c ∈ small, E * Fintype.card X ^ 3 * #(Z c) := by rw [← mul_sum]; ring
        _ ≤ ∑ _c ∈ small, #Y := sum_le_sum fun c hc => (not_le.mp (mem_filter.mp hc).2).le
        _ = #small * #Y := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := by
            refine Nat.mul_le_mul_right _ ((card_le_univ _).trans (le_of_eq ?_))
            rw [Fintype.card_fun, Fintype.card_coe, T.2]
    have h2 : E * ∑ c ∈ I, #(Z c) ≤ E * ∑ c ∈ I, ∑ β ∈ 𝒞 c, #β.2 + ∑ c ∈ I, #(Z c) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun c _ => h𝒞m c
    have h3 : ∑ c ∈ I, #(Z c) ≤ #Y := by omega
    have h4 : E * #Y = E * ∑ c ∈ I, #(Z c) + E * ∑ c ∈ small, #(Z c) := by
      rw [← mul_add, ← hsplit, ← hYsum]
    omega
  · intro β hβ x hx j hj
    obtain ⟨c, hc, hβ⟩ := mem_biUnion.mp hβ
    obtain ⟨-, h2, h3, h4, -⟩ := h𝒞 c β hβ
    have hcx : (fun i : T.1 => b x i) = c := funext fun i => (mem_filter.mp (h2 hx)).2 i
    rw [hcx]
    apply hσ c j
    refine mem_image.mpr ⟨β, hβ, ?_⟩
    rw [dite_eq_left h4]
    exact h3.1 j hj _ h4.choose_spec x hx

lemma choose_three_bounds {k : ℕ} (hk : 6 ≤ k) : k ^ 3 ≤ 12 * k.choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 3
  have h3 : Nat.factorial 3 = 6 := rfl
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
  have h2 : (m + 6).descFactorial 3 = (m + 4) * ((m + 5) * (m + 6)) := by
    simp [Nat.descFactorial]
  rw [h3, h2] at h
  nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]

/-- **Extraction.** Suppose that at least half of the words of `Y` have fewer than `L / 2` predicted
positions, for any lists. Then there are triples `(S, W, W')` with `W' ⊆ W ⊆ Y`, `W` spread outside `S`
and `|W| ≤ 256 |W'|`, such that the sets `W'` belonging to the same `S` are disjoint, and the total size
of the sets `W'` is at least `L³ |Y| / 1024`. -/
theorem exists_extraction [Nonempty X] (b : V → Fin L → X) {D w : ℕ} (hD : 1 ≤ D) (hw : 1 ≤ w)
    (hL : 12 ≤ L) (Y : Finset V) (hY : 256 * Fintype.card X ^ 3 * (256 * D ^ L) * w ≤ #Y)
    (hb : ∀ σ : Lists L X (256 * D ^ L), #Y ≤ 2 * #{x ∈ Y | 2 * #(predicted σ (b x)) < L}) :
    ∃ R : Finset (Finset (Fin L) × Finset V × Finset V),
      (∀ r ∈ R, r.2.2 ⊆ r.2.1 ∧ r.2.1 ⊆ Y ∧ SpreadSet b D r.1 r.2.1 ∧ w ≤ #r.2.1 ∧
        #r.2.1 ≤ 256 * #r.2.2) ∧
      (∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → r.1 = r'.1 → Disjoint r.2.2 r'.2.2) ∧
      L ^ 3 * #Y ≤ 1024 * ∑ r ∈ R, #r.2.2 := by
  classical
  choose 𝒬 σ h𝒬 h𝒬d h𝒬m hσ using fun T : Triple L =>
    exists_triple_pieces b hD (by norm_num : 1 ≤ 256) Y T hY
  let J : V → Finset (Fin L) := fun x => predicted σ (b x)
  let keep : Triple L → Finset V → Finset V := fun T W =>
    {x ∈ W | 2 * #(J x) < L ∧ Disjoint T.1 (J x)}
  -- `T` can be recovered from `S` and a point that is kept
  have hrec : ∀ T, ∀ β ∈ 𝒬 T, ∀ x ∈ keep T β.2, T.1 = β.1 \ J x := by
    intro T β hβ x hx
    obtain ⟨hxβ, -, hdis⟩ := mem_filter.mp hx
    ext j
    rw [mem_sdiff]
    constructor
    · exact fun hj => ⟨(h𝒬 T β hβ).1 hj, disjoint_left.mp hdis hj⟩
    · rintro ⟨hj, hjJ⟩
      by_contra hjT
      exact hjJ (mem_filter.mpr ⟨mem_univ _, T, hjT, hσ T β hβ x hxβ j hj⟩)
  let items : Finset (Σ _ : Triple L, Finset (Fin L) × Finset V) := univ.sigma 𝒬
  have hitems : ∀ z ∈ items, z.2 ∈ 𝒬 z.1 := fun z hz => (mem_sigma.mp hz).2
  have hdis : ∀ z ∈ items, ∀ z' ∈ items, z ≠ z' → z.2.1 = z'.2.1 →
      Disjoint (keep z.1 z.2.2) (keep z'.1 z'.2.2) := by
    rintro ⟨T, β⟩ hz ⟨T', β'⟩ hz' hne hS
    have hβ := hitems _ hz
    have hβ' := hitems _ hz'
    simp only at hβ hβ' hS ⊢
    rw [disjoint_left]
    intro x hx hx'
    have hT : T = T' := by
      apply Subtype.ext
      rw [hrec T β hβ x hx, hrec T' β' hβ' x hx', hS]
    subst hT
    have hββ : β ≠ β' := fun h => hne (by rw [h])
    exact disjoint_left.mp (h𝒬d T β hβ β' hβ' hββ) (mem_filter.mp hx).1 (mem_filter.mp hx').1
  let good : Finset (Σ _ : Triple L, Finset (Fin L) × Finset V) :=
    {z ∈ items | #z.2.2 ≤ 256 * #(keep z.1 z.2.2)}
  let F : (Σ _ : Triple L, Finset (Fin L) × Finset V) → Finset (Fin L) × Finset V × Finset V :=
    fun z => (z.2.1, z.2.2, keep z.1 z.2.2)
  have hkeepne : ∀ z ∈ good, (keep z.1 z.2.2).Nonempty := by
    intro z hz
    obtain ⟨hz, hc⟩ := mem_filter.mp hz
    have := (h𝒬 z.1 z.2 (hitems z hz)).2.2.2
    exact card_pos.mp (by omega)
  refine ⟨good.image F, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
    obtain ⟨hz, hc⟩ := mem_filter.mp hz
    obtain ⟨-, h2, h3, h4⟩ := h𝒬 z.1 z.2 (hitems z hz)
    exact ⟨filter_subset _ _, h2, h3, h4, hc⟩
  · intro r hr r' hr' hne hS
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hr'
    exact hdis z (mem_filter.mp hz).1 z' (mem_filter.mp hz').1 (fun h => hne (by rw [h])) hS
  · -- count
    set n := #Y with hn
    have hinj : ∀ z ∈ good, ∀ z' ∈ good, F z = F z' → z = z' := by
      intro z hz z' hz' h
      by_contra hne
      simp only [F, Prod.mk.injEq] at h
      have h1 := hdis z (mem_filter.mp hz).1 z' (mem_filter.mp hz').1 hne h.1
      rw [← h.2.2, disjoint_self_iff_empty] at h1
      exact (hkeepne z hz).ne_empty h1
    rw [sum_image hinj]
    have hsplit : ∑ z ∈ items, #(keep z.1 z.2.2) = ∑ z ∈ good, #(keep z.1 z.2.2)
        + ∑ z ∈ items with ¬ #z.2.2 ≤ 256 * #(keep z.1 z.2.2), #(keep z.1 z.2.2) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    set Mgood := ∑ z ∈ good, #(keep z.1 z.2.2) with hMgood
    set Mbad := ∑ z ∈ items with ¬ #z.2.2 ≤ 256 * #(keep z.1 z.2.2), #(keep z.1 z.2.2) with hMbad
    have hcov : ∀ T, ∑ β ∈ 𝒬 T, #β.2 ≤ n := by
      intro T
      rw [← card_biUnion (h𝒬d T)]
      exact card_le_card (biUnion_subset.mpr fun β hβ => (h𝒬 T β hβ).2.1)
    have htriples := card_triple_le L
    -- the sets of which little is kept
    have hbadsum : 256 * Mbad ≤ Fintype.card (Triple L) * n := by
      calc 256 * Mbad ≤ ∑ z ∈ items with ¬ #z.2.2 ≤ 256 * #(keep z.1 z.2.2), #z.2.2 := by
            rw [hMbad, mul_sum]
            exact sum_le_sum fun z hz => (not_le.mp (mem_filter.mp hz).2).le
        _ ≤ ∑ z ∈ items, #z.2.2 := sum_le_sum_of_subset (filter_subset _ _)
        _ = ∑ T, ∑ β ∈ 𝒬 T, #β.2 := sum_sigma _ _ _
        _ ≤ ∑ _T : Triple L, n := sum_le_sum fun T _ => hcov T
        _ = _ := by simp
    -- the points that are kept
    let G : Finset V := {x ∈ Y | 2 * #(J x) < L}
    have hG : n ≤ 2 * #G := hb σ
    let free : Triple L → Finset V := fun T => {x ∈ G | Disjoint T.1 (J x)}
    let cover : Triple L → Finset V := fun T => (𝒬 T).biUnion Prod.snd
    have hfree : ∀ T, 256 * #(free T) ≤ 256 * ∑ β ∈ 𝒬 T, #(keep T β.2) + 2 * n := by
      intro T
      have h1 : free T ⊆ ((𝒬 T).biUnion fun β => keep T β.2) ∪ (Y \ cover T) := by
        intro x hx
        obtain ⟨hxG, hxd⟩ := mem_filter.mp hx
        obtain ⟨hxY, hxJ⟩ := mem_filter.mp hxG
        by_cases hxc : x ∈ cover T
        · obtain ⟨β, hβ, hxβ⟩ := mem_biUnion.mp hxc
          exact mem_union_left _ (mem_biUnion.mpr ⟨β, hβ, mem_filter.mpr ⟨hxβ, hxJ, hxd⟩⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hxY, hxc⟩)
      have h2 : #(free T) ≤ ∑ β ∈ 𝒬 T, #(keep T β.2) + #(Y \ cover T) :=
        (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))
      have h3 : #(Y \ cover T) + #(cover T) = n :=
        card_sdiff_add_card_eq_card (biUnion_subset.mpr fun β hβ => (h𝒬 T β hβ).2.1)
      have h4 : #(cover T) = ∑ β ∈ 𝒬 T, #β.2 := card_biUnion (h𝒬d T)
      have h5 := h𝒬m T
      omega
    have hfreesum : L ^ 3 * #G ≤ 96 * ∑ T, #(free T) := by
      have h1 : ∑ T, #(free T) = ∑ x ∈ G, #{T : Triple L | Disjoint T.1 (J x)} := by
        simp only [free, card_filter]
        exact sum_comm
      rw [h1, mul_sum, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      have hJx : 2 * #(J x) < L := (mem_filter.mp hx).2
      have h2 : #{T : Triple L | Disjoint T.1 (J x)} = (L - #(J x)).choose 3 := by
        have h3 : #(univ \ J x) = L - #(J x) := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        rw [← h3, ← card_powersetCard]
        refine card_bij (fun T _ => T.1) ?_ ?_ ?_
        · intro T hT
          refine mem_powersetCard.mpr ⟨fun i hi => mem_sdiff.mpr ⟨mem_univ _, ?_⟩, T.2⟩
          exact disjoint_left.mp (mem_filter.mp hT).2 hi
        · intro T _ T' _ h; exact Subtype.ext h
        · intro T hT
          obtain ⟨h4, h5⟩ := mem_powersetCard.mp hT
          refine ⟨⟨T, h5⟩, mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr fun i hi => ?_⟩, rfl⟩
          exact (mem_sdiff.mp (h4 hi)).2
      rw [h2]
      have h3 := choose_three_bounds (k := L - #(J x)) (by omega)
      have h4 : L ≤ 2 * (L - #(J x)) := by omega
      calc L ^ 3 ≤ (2 * (L - #(J x))) ^ 3 := Nat.pow_le_pow_left h4 3
        _ = 8 * (L - #(J x)) ^ 3 := by ring
        _ ≤ 8 * (12 * (L - #(J x)).choose 3) := Nat.mul_le_mul_left _ h3
        _ = _ := by ring
    have hall : 256 * ∑ T, #(free T) ≤ 256 * (Mgood + Mbad) + Fintype.card (Triple L) * (2 * n) := by
      have h1 : ∑ z ∈ items, #(keep z.1 z.2.2) = ∑ T, ∑ β ∈ 𝒬 T, #(keep T β.2) := sum_sigma _ _ _
      rw [← hsplit, h1, mul_sum, mul_sum]
      calc _ ≤ ∑ T : Triple L, (256 * ∑ β ∈ 𝒬 T, #(keep T β.2) + 2 * n) :=
            sum_le_sum fun T _ => hfree T
        _ = _ := by rw [sum_add_distrib]; simp
    have h1 : L ^ 3 * n ≤ 2 * (L ^ 3 * #G) := by
      calc L ^ 3 * n ≤ L ^ 3 * (2 * #G) := Nat.mul_le_mul_left _ hG
        _ = _ := by ring
    have h2 : 6 * (Fintype.card (Triple L) * n) ≤ L ^ 3 * n := by
      calc _ = 6 * Fintype.card (Triple L) * n := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ htriples
    have h3 : Fintype.card (Triple L) * (2 * n) = 2 * (Fintype.card (Triple L) * n) := by ring
    omega

end ErdosHajnal
