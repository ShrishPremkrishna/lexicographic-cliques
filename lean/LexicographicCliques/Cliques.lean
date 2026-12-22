import ErdosHajnal.ConstructionProof
import LexicographicCliques.Statement
import Mathlib.Data.Finset.Max

/-! # The clique lemma and the host -/

open Finset Filter

namespace LexicographicCliques

section cliques

variable {L : ℕ} {Q V X : Type*} [DecidableEq X]

/-- The positions in which the words of `x` and `y` agree. -/
def agree (b : V → Fin L → X) (x y : V) : Finset (Fin L) := {i | b x i = b y i}

lemma agree_symm (b : V → Fin L → X) (x y : V) : agree b x y = agree b y x :=
  filter_congr fun _ _ => eq_comm

/-- The rule of the construction. The labels of the edges are the roles at the exact agreement set, and
they are prescribed by the symbols of the outside points at every letter. -/
structure Rule (R : RoleGraph Q V) (b : V → Fin L → X) (ρ : Finset (Fin L) → V → Q)
    (ξ : Fin L → X → V → Q × Q) : Prop where
  role : ∀ x y p, R.label x y = some p → p = (ρ (agree b x y) x, ρ (agree b x y) y)
  symbol : ∀ x y p, R.label x y = some p → ∀ i, b x i ≠ b y i → ξ i (b x i) y = p

/-- `M` is a module of `C`: every point of `C` outside `M` has the same label to all points of `M`. -/
def IsModule (R : RoleGraph Q V) (C M : Finset V) : Prop :=
  M ⊆ C ∧ ∀ y ∈ C, y ∉ M → ∀ x ∈ M, ∀ x' ∈ M, R.label x y = R.label x' y

variable {R : RoleGraph Q V} {b : V → Fin L → X} {ρ : Finset (Fin L) → V → Q}
  {ξ : Fin L → X → V → Q × Q}

lemma IsModule.union [DecidableEq V] {C M M' : Finset V} (h : IsModule R C M) (h' : IsModule R C M')
    {z : V} (hz : z ∈ M) (hz' : z ∈ M') : IsModule R C (M ∪ M') := by
  refine ⟨union_subset h.1 h'.1, fun y hy hyM => ?_⟩
  rw [mem_union, not_or] at hyM
  have key : ∀ x ∈ M ∪ M', R.label x y = R.label z y := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact h.2 y hy hyM.1 x hx z hz
    · exact h'.2 y hy hyM.2 x hx z hz'
  exact fun x hx x' hx' => (key x hx).trans (key x' hx').symm

/-- **The clique lemma.** Every clique with at least two points has a nonconstant map `f` to the roles
such that the labels between points with different values of `f` are given by these values. -/
lemma exists_first_letter [DecidableEq V] (hR : Rule R b ρ ξ) {C : Finset V}
    (hC : R.IsClique (C : Set V)) (h2 : 1 < #C) :
    ∃ f : V → Q, (∃ x ∈ C, ∃ y ∈ C, f x ≠ f y) ∧
      ∀ x ∈ C, ∀ y ∈ C, f x ≠ f y → R.label x y = some (f x, f y) := by
  classical
  by_cases hcut : ∃ M M' : Finset V, IsModule R C M ∧ IsModule R C M' ∧ M ≠ C ∧ M' ≠ C ∧
      M ∪ M' = C
  · -- two proper modules cover `C`: there is a cut with one constant label
    obtain ⟨M, M', hM, hM', hMC, hMC', hU⟩ := hcut
    obtain ⟨x₀, hx₀, hx₀M⟩ := not_subset.mp fun h => hMC (hM.1.antisymm h)
    obtain ⟨y₀, hy₀, hy₀M⟩ := not_subset.mp fun h => hMC' (hM'.1.antisymm h)
    have hin : ∀ x ∈ C, x ∉ M → x ∈ M' := fun x hx hxM =>
      (mem_union.mp (hU.symm ▸ hx)).resolve_left hxM
    have hy₀' : y₀ ∈ M := by
      by_contra h
      exact hy₀M (hin y₀ hy₀ h)
    obtain ⟨⟨a, c⟩, hp⟩ := hC x₀ hx₀ y₀ hy₀ fun h => hx₀M (h ▸ hy₀')
    have hac := R.ne _ _ _ _ hp
    have hlab : ∀ x ∈ C, x ∉ M → ∀ y ∈ M, R.label x y = some (a, c) := by
      intro x hx hxM y hy
      have h1 : R.label x y₀ = some (a, c) :=
        (hM'.2 y₀ hy₀ hy₀M x (hin x hx hxM) x₀ (hin x₀ hx₀ hx₀M)).trans hp
      have h3 : R.label y x = some (c, a) :=
        (hM.2 x hx hxM y hy y₀ hy₀').trans (R.symm _ _ _ _ h1)
      exact R.symm _ _ _ _ h3
    refine ⟨fun x => if x ∈ M then c else a, ⟨x₀, hx₀, y₀, hy₀, by simp [hx₀M, hy₀', hac]⟩, ?_⟩
    intro x hx y hy hne
    by_cases hxM : x ∈ M <;> by_cases hyM : y ∈ M
    · simp [hxM, hyM] at hne
    · simp only [hxM, hyM, ite_true, ite_false]
      exact R.symm _ _ _ _ (hlab y hy hyM x hxM)
    · simp only [hxM, hyM, ite_true, ite_false]
      exact hlab x hx hxM y hyM
    · simp [hxM, hyM] at hne
  · push Not at hcut
    -- every point lies in a largest proper module, which contains all proper modules that meet it
    have hmax : ∀ N, IsModule R C N → N ≠ C → ∀ x ∈ N, ∃ M, IsModule R C M ∧ M ≠ C ∧ N ⊆ M ∧
        ∀ N', IsModule R C N' → N' ≠ C → ∀ z ∈ N', z ∈ M → N' ⊆ M := by
      intro N hN hNC x hx
      obtain ⟨M, hM, hbig⟩ := (C.powerset.filter fun M => IsModule R C M ∧ M ≠ C ∧ N ⊆ M).exists_max_image
        card ⟨N, by simp [hN, hNC, hN.1]⟩
      obtain ⟨-, hM1, hM2, hM3⟩ := mem_filter.mp hM
      refine ⟨M, hM1, hM2, hM3, fun N' hN' hN'C z hz hzM => ?_⟩
      have hU := hM1.union hN' hzM hz
      have h := hbig (M ∪ N') (mem_filter.mpr ⟨mem_powerset.mpr hU.1, hU,
        hcut M N' hM1 hN' hM2 hN'C, hM3.trans subset_union_left⟩)
      have h3 : M = M ∪ N' := eq_of_subset_of_card_le subset_union_left h
      exact subset_union_right.trans h3.symm.subset
    set S₀ : Finset (Fin L) := {i | ∀ x ∈ C, ∀ y ∈ C, b x i = b y i} with hS₀
    let f : V → Q := ρ S₀
    -- points in no common proper module agree exactly in `S₀`
    have hfar : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (∀ N, IsModule R C N → N ≠ C → x ∈ N → y ∉ N) →
        R.label x y = some (f x, f y) := by
      intro x hx y hy hxy hN
      have hS : agree b x y = S₀ := by
        ext i
        simp only [agree, hS₀, mem_filter, mem_univ, true_and]
        refine ⟨fun hi => ?_, fun hi => hi x hx y hy⟩
        by_contra hcon
        push Not at hcon
        obtain ⟨u, hu, v, hv, huv⟩ := hcon
        refine hN (C.filter fun z => b z i = b x i) ⟨filter_subset _ _, ?_⟩ ?_
          (mem_filter.mpr ⟨hx, rfl⟩) (mem_filter.mpr ⟨hy, hi.symm⟩)
        · intro z hz hzM w hw w' hw'
          obtain ⟨hwC, hw⟩ := mem_filter.mp hw
          obtain ⟨hwC', hw'⟩ := mem_filter.mp hw'
          have hzi : b z i ≠ b x i := fun h => hzM (mem_filter.mpr ⟨hz, h⟩)
          have hne : ∀ w, b w i = b x i → w ≠ z := fun w h e => hzi (e ▸ h)
          obtain ⟨p, hp⟩ := hC w hwC z hz (hne w hw)
          obtain ⟨p', hp'⟩ := hC w' hwC' z hz (hne w' hw')
          have e1 := hR.symbol _ _ _ hp i (by rw [hw]; exact hzi.symm)
          have e2 := hR.symbol _ _ _ hp' i (by rw [hw']; exact hzi.symm)
          rw [hw] at e1
          rw [hw'] at e2
          rw [hp, hp', ← e1, ← e2]
        · intro h
          have e1 := (mem_filter.mp (h.symm ▸ hu)).2
          have e2 := (mem_filter.mp (h.symm ▸ hv)).2
          exact huv (e1.trans e2.symm)
      obtain ⟨p, hp⟩ := hC x hx y hy hxy
      rw [hp, hR.role _ _ _ hp, hS]
    have hsing : ∀ x ∈ C, IsModule R C {x} ∧ ({x} : Finset V) ≠ C := by
      intro x hx
      refine ⟨⟨singleton_subset_iff.mpr hx, fun y _ _ u hu v hv => ?_⟩, fun h => ?_⟩
      · rw [mem_singleton.mp hu, mem_singleton.mp hv]
      · rw [← h, card_singleton] at h2
        omega
    -- a point outside a largest proper module `M` is far from all points of `M`
    have hout : ∀ M, (∀ N', IsModule R C N' → N' ≠ C → ∀ z ∈ N', z ∈ M → N' ⊆ M) → M ⊆ C →
        ∀ x ∈ M, ∀ y ∈ C, y ∉ M → R.label x y = some (f x, f y) := fun M hM hMC x hx y hy hyM =>
      hfar x (hMC hx) y hy (fun h => hyM (h ▸ hx)) fun N hN hNC hxN hyN => hyM (hM N hN hNC x hxN hx hyN)
    refine ⟨f, ?_, fun x hx y hy hne => ?_⟩
    · obtain ⟨x, hx⟩ : C.Nonempty := card_pos.mp (by omega)
      obtain ⟨M, hM1, hM2, hM3, hM4⟩ := hmax {x} (hsing x hx).1 (hsing x hx).2 x (mem_singleton_self x)
      obtain ⟨y, hy, hyM⟩ := not_subset.mp fun h => hM2 (hM1.1.antisymm h)
      exact ⟨x, hx, y, hy, R.ne _ _ _ _
        (hout M hM4 hM1.1 x (hM3 (mem_singleton_self x)) y hy hyM)⟩
    · refine hfar x hx y hy (fun h => hne (by rw [h])) fun N hN hNC hxN hyN => hne ?_
      -- two points in a common proper module have the same role
      obtain ⟨M, hM1, hM2, hM3, hM4⟩ := hmax N hN hNC x hxN
      obtain ⟨z, hz, hzM⟩ := not_subset.mp fun h => hM2 (hM1.1.antisymm h)
      have e1 := hout M hM4 hM1.1 x (hM3 hxN) z hz hzM
      have e2 := hout M hM4 hM1.1 y (hM3 hyN) z hz hzM
      rw [hM1.2 z hz hzM x (hM3 hxN) y (hM3 hyN), e2] at e1
      exact (Prod.mk.inj (Option.some.inj e1)).1.symm

/-- Words for the points of a clique, by recursion on its size. -/
lemma exists_words [Nonempty Q] (hR : Rule R b ρ ξ) (m : ℕ) :
    ∀ C : Finset V, #C ≤ m + 1 → R.IsClique (C : Set V) →
      ∃ word : V → Fin m → Q, ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        ∃ i : Fin m, (∀ j < i, word x j = word y j) ∧ R.label x y = some (word x i, word y i) := by
  classical
  induction m with
  | zero =>
    intro C hC _
    exact ⟨fun _ i => i.elim0, fun x hx y hy hxy =>
      absurd (card_le_one.mp (by omega) x hx y hy) hxy⟩
  | succ m ih =>
    intro C hC hclique
    by_cases h2 : 1 < #C
    swap
    · exact ⟨fun _ _ => Classical.arbitrary Q, fun x hx y hy hxy =>
        absurd (card_le_one.mp (by omega) x hx y hy) hxy⟩
    obtain ⟨f, ⟨u, hu, v, hv, huv⟩, hf⟩ := exists_first_letter hR hclique h2
    have hsmall : ∀ q, #(C.filter fun x => f x = q) ≤ m + 1 := by
      intro q
      have : #(C.filter fun x => f x = q) < #C := by
        refine card_lt_card ⟨filter_subset _ _, fun h => huv ?_⟩
        exact (mem_filter.mp (h hu)).2.trans (mem_filter.mp (h hv)).2.symm
      omega
    choose w hw using fun q => ih (C.filter fun x => f x = q) (hsmall q) fun x hx y hy =>
      hclique x (filter_subset _ _ hx) y (filter_subset _ _ hy)
    refine ⟨fun x => Fin.cons (f x) (w (f x) x), fun x hx y hy hxy => ?_⟩
    by_cases hfe : f x = f y
    · obtain ⟨i, hi, hl⟩ := hw (f y) x (mem_filter.mpr ⟨hx, hfe⟩) y (mem_filter.mpr ⟨hy, rfl⟩) hxy
      refine ⟨i.succ, fun j => ?_, by simpa [hfe] using hl⟩
      refine Fin.cases (fun _ => by simpa using hfe) (fun j hj => ?_) j
      simpa [hfe] using hi j (Fin.succ_lt_succ_iff.mp hj)
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simpa using hf x hx y hy hfe⟩

end cliques

/-- **The host theorem.** -/
theorem hostTheorem : HostTheorem := by
  classical
  intro Q _ _
  have := Fintype.ofFinite Q
  set q := Fintype.card Q with hq
  let e : Q ≃ Fin q := Fintype.equivFin Q
  let k : Q × Q ≃ Fin (Fintype.card (Q × Q)) := Fintype.equivFin (Q × Q)
  -- the labels to be prescribed: the ordered pairs of different roles
  let T : ErdosHajnal.Labelling (fun s => k (k.symm s).swap) (Fin q) :=
    { label := fun a c => if a = c then none else some (k (e.symm a, e.symm c))
      symm := fun a c => by
        by_cases h : a = c
        · simp [h]
        · simp [h, Ne.symm h]
      loopless := fun a => by simp }
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨c, hc, h⟩ := ErdosHajnal.constructionTheorem _ q _ T Fintype.card_pos hq2
  refine ⟨c, hc, h.mono fun n hn => ?_⟩
  obtain ⟨N, L, m, b, ρ', ξ', hN, hfull⟩ := hn
  let ρ : Finset (Fin L) → Fin N → Q := fun S x => e.symm (ρ' S x)
  let ξ : Fin L → Fin m → Fin N → Q × Q := fun i v x => k.symm (ξ' i v x)
  let good : Fin N → Fin N → Prop := fun x y =>
    ρ (agree b x y) x ≠ ρ (agree b x y) y ∧ ∀ i, b x i ≠ b y i →
      ξ i (b x i) y = (ρ (agree b x y) x, ρ (agree b x y) y) ∧
      ξ i (b y i) x = (ρ (agree b x y) y, ρ (agree b x y) x)
  have hgood : ∀ x y, good x y → good y x := by
    intro x y h
    simp only [good, agree_symm b y x]
    exact ⟨h.1.symm, fun i hi => (h.2 i hi.symm).symm⟩
  let R : RoleGraph Q (Fin N) :=
    { label := fun x y =>
        if good x y then some (ρ (agree b x y) x, ρ (agree b x y) y) else none
      symm := by
        intro x y a c h
        split_ifs at h with hg
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [ite_eq_left (hgood x y hg), agree_symm b y x]
      ne := by
        intro x y a c h
        split_ifs at h with hg
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact hg.1 }
  have hR : Rule R b ρ ξ := by
    constructor
    · intro x y p h
      simp only [R] at h
      split_ifs at h with hg
      exact (Option.some.inj h).symm
    · intro x y p h i hi
      simp only [R] at h
      split_ifs at h with hg
      rw [(hg.2 i hi).1]
      exact Option.some.inj h
  refine ⟨N, R, hN, fun A hA => ?_, fun C hC => ?_⟩
  · obtain ⟨S, x, hx, hS, hsym⟩ := hfull A hA
    refine ⟨fun a => x (e a), fun a => (hx _).1, fun a c hac => ?_⟩
    have hne : e a ≠ e c := e.injective.ne hac
    have hag : agree b (x (e a)) (x (e c)) = S := by
      ext i; simp only [agree, mem_filter, mem_univ, true_and]; exact hS _ _ hne i
    have hrole : ∀ a, ρ S (x (e a)) = a := fun a => by simp only [ρ, (hx (e a)).2, e.symm_apply_apply]
    have hs : ∀ a c, a ≠ c → ∀ i ∉ S, ξ i (b (x (e a)) i) (x (e c)) = (a, c) := by
      intro a c hac i hi
      have h1 := hsym (e a) (e c) (k (a, c)) (by simp [T, e.injective.ne hac]) i hi
      simp only [ξ, h1, k.symm_apply_apply]
    have hg : good (x (e a)) (x (e c)) := by
      simp only [good, hag, hrole]
      refine ⟨hac, fun i hi => ?_⟩
      have hiS : i ∉ S := fun h => hi ((hS _ _ hne i).mpr h)
      exact ⟨hs a c hac i hiS, hs c a hac.symm i hiS⟩
    simp only [R, ite_eq_left hg, hag, hrole]
  · obtain ⟨w, hw⟩ := exists_words hR #C.toFinset C.toFinset (by omega) (by simpa using hC)
    exact ⟨_, w, fun x hx y hy hxy => hw x (by simpa using hx) y (by simpa using hy) hxy⟩

end LexicographicCliques
