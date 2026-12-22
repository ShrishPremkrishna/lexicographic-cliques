import LexicographicCliques.Hypergraphs
import LexicographicCliques.RemarksStatement

/-! # Proofs of the remarks in Section 5 of the paper -/

open Finset

namespace LexicographicCliques

namespace Hypergraph

variable {r : ℕ} {W : Type*}

/-- An edge whose words agree before position `i` is constant in position `i`, or has all letters there,
each of them once. -/
lemma edge_split (hr : 2 ≤ r) {m : ℕ} {w : W → Fin m → Fin r} {e : Finset W} (hcard : #e = r)
    (he : ∃ i : Fin m, (∀ x ∈ e, ∀ y ∈ e, ∀ j < i, w x j = w y j) ∧
      ∃ f ∈ (edge r).edges, ∀ u, u ∈ f ↔ ∃ x ∈ e, w x i = u)
    {i : Fin m} (hi : ∀ x ∈ e, ∀ y ∈ e, ∀ j < i, w x j = w y j) :
    (∀ x ∈ e, ∀ y ∈ e, w x i = w y i) ∨
      ((∀ u, ∃ x ∈ e, w x i = u) ∧ ∀ x ∈ e, ∀ y ∈ e, w x i = w y i → x = y) := by
  classical
  obtain ⟨i₀, h₀, f, hf, hfe⟩ := he
  obtain rfl : f = univ := hf
  have hall : ∀ u, ∃ x ∈ e, w x i₀ = u := fun u => (hfe u).mp (mem_univ u)
  rcases lt_trichotomy i i₀ with h | rfl | h
  · exact Or.inl fun x hx y hy => h₀ x hx y hy i h
  · refine Or.inr ⟨hall, ?_⟩
    have himg : e.image (fun x => w x i) = univ := by
      ext u; simpa using hall u
    have hinj : Set.InjOn (fun x => w x i) e := by
      rw [← card_image_iff, himg, card_univ, Fintype.card_fin, hcard]
    exact fun x hx y hy hxy => hinj hx hy hxy
  · obtain ⟨x, hx, hx0⟩ := hall ⟨0, by omega⟩
    obtain ⟨y, hy, hy1⟩ := hall ⟨1, by omega⟩
    have := hi x hx y hy i₀ h
    rw [hx0, hy1] at this
    simp at this

/-! ## Steiner systems -/

/-- The induction for Steiner systems, on the number of positions that are left. -/
lemma steiner_aux (hr : 3 ≤ r) (H : Hypergraph r W) {m : ℕ} (w : W → Fin m → Fin r)
    (hw : Function.Injective w)
    (hedge : ∀ e ∈ H.edges, ∃ i : Fin m, (∀ x ∈ e, ∀ y ∈ e, ∀ j < i, w x j = w y j) ∧
      ∃ f ∈ (edge r).edges, ∀ u, u ∈ f ↔ ∃ x ∈ e, w x i = u)
    (huniq : ∀ e ∈ H.edges, ∀ f ∈ H.edges, ∀ x y, x ≠ y → x ∈ e → y ∈ e → x ∈ f → y ∈ f → e = f) :
    ∀ n i, i + n = m → ∀ A : Finset W, A.Nonempty →
      (∀ x ∈ A, ∀ y ∈ A, ∀ j : Fin m, j.1 < i → w x j = w y j) →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ e ∈ H.edges, x ∈ e ∧ y ∈ e ∧ e ⊆ A) → ∃ k, #A = r ^ k := by
  classical
  intro n
  induction n with
  | zero =>
    intro i him A hA hag _
    refine ⟨0, ?_⟩
    rw [pow_zero, card_eq_one]
    obtain ⟨x, hx⟩ := hA
    exact ⟨x, eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy =>
      hw (funext fun j => hag y hy x hx j (by omega))⟩⟩
  | succ n ih =>
    intro i him A hA hag hcov
    let p : Fin m := ⟨i, by omega⟩
    by_cases hconst : ∀ x ∈ A, ∀ y ∈ A, w x p = w y p
    · refine ih (i + 1) (by omega) A hA (fun x hx y hy j hj => ?_) hcov
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact hag x hx y hy j h
      · obtain rfl : j = p := Fin.ext h
        exact hconst x hx y hy
    -- an edge inside `A` is constant in position `p`, or meets every class exactly once
    have hsplit : ∀ e ∈ H.edges, e ⊆ A → (∀ x ∈ e, ∀ y ∈ e, w x p = w y p) ∨
        ((∀ u, ∃ x ∈ e, w x p = u) ∧ ∀ x ∈ e, ∀ y ∈ e, w x p = w y p → x = y) := fun e he heA =>
      edge_split (by omega) (H.card_edge e he) (hedge e he) fun x hx y hy j hj =>
        hag x (heA hx) y (heA hy) j hj
    let cl : Fin r → Finset W := fun u => {x ∈ A | w x p = u}
    have hcl : ∀ u, (cl u).Nonempty := by
      push Not at hconst
      obtain ⟨x, hx, y, hy, hxy⟩ := hconst
      obtain ⟨e, he, hxe, hye, heA⟩ := hcov x hx y hy fun h => hxy (by rw [h])
      rcases hsplit e he heA with h | h
      · exact absurd (h x hxe y hye) hxy
      · intro u
        obtain ⟨z, hz, hzu⟩ := h.1 u
        exact ⟨z, mem_filter.mpr ⟨heA hz, hzu⟩⟩
    -- projection from a point of a third class
    have hle : ∀ u v, u ≠ v → #(cl u) ≤ #(cl v) := by
      intro u v huv
      obtain ⟨t, htu, htv⟩ : ∃ t : Fin r, t ≠ u ∧ t ≠ v := by
        obtain ⟨t, ht⟩ := exists_mem_notMem_of_card_lt_card
          (s := ({u, v} : Finset (Fin r))) (t := univ) (by
            rw [card_univ, Fintype.card_fin]; exact lt_of_le_of_lt card_le_two (by omega))
        simp only [mem_insert, mem_singleton, not_or] at ht
        exact ⟨t, ht.2⟩
      obtain ⟨z, hz⟩ := hcl t
      obtain ⟨hzA, hzt⟩ := mem_filter.mp hz
      have hproj : ∀ x ∈ cl u, ∃ y ∈ cl v, ∃ e ∈ H.edges, e ⊆ A ∧ z ∈ e ∧ x ∈ e ∧ y ∈ e := by
        intro x hx
        obtain ⟨hxA, hxu⟩ := mem_filter.mp hx
        have hne : w z p ≠ w x p := by rw [hzt, hxu]; exact htu
        obtain ⟨e, he, hze, hxe, heA⟩ := hcov z hzA x hxA fun h => hne (by rw [h])
        rcases hsplit e he heA with h | h
        · exact absurd (h z hze x hxe) hne
        · obtain ⟨y, hy, hyv⟩ := h.1 v
          exact ⟨y, mem_filter.mpr ⟨heA hy, hyv⟩, e, he, heA, hze, hxe, hy⟩
      choose! g hg hge using hproj
      refine card_le_card_of_injOn g (fun x hx => hg x hx) fun x hx x' hx' hxx => ?_
      obtain ⟨e, he, heA, hz1, hx1, hy1⟩ := hge x hx
      obtain ⟨f, hf, hfA, hz2, hx2, hy2⟩ := hge x' hx'
      have hzy : z ≠ g x := by
        intro h
        have := (mem_filter.mp (hg x hx)).2
        rw [← h, hzt] at this
        exact htv this
      have hef : e = f := huniq e he f hf z (g x) hzy hz1 hy1 hz2 (by rw [hxx]; exact hy2)
      subst hef
      have hxu := (mem_filter.mp hx).2
      have hxu' := (mem_filter.mp hx').2
      rcases hsplit e he heA with h | h
      · exact absurd ((h z hz1 x hx1).symm.trans hzt) (by rw [hxu]; exact htu.symm)
      · exact h.2 x hx1 x' hx2 (hxu.trans hxu'.symm)
    have hpow : ∀ u, ∃ k, #(cl u) = r ^ k := by
      intro u
      refine ih (i + 1) (by omega) (cl u) (hcl u) (fun x hx y hy j hj => ?_) fun x hx y hy hxy => ?_
      · obtain ⟨hxA, hxu⟩ := mem_filter.mp hx
        obtain ⟨hyA, hyu⟩ := mem_filter.mp hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact hag x hxA y hyA j h
        · obtain rfl : j = p := Fin.ext h
          exact hxu.trans hyu.symm
      · obtain ⟨hxA, hxu⟩ := mem_filter.mp hx
        obtain ⟨hyA, hyu⟩ := mem_filter.mp hy
        obtain ⟨e, he, hxe, hye, heA⟩ := hcov x hxA y hyA hxy
        rcases hsplit e he heA with h | h
        · exact ⟨e, he, hxe, hye, fun z hz => mem_filter.mpr ⟨heA hz, (h z hz x hxe).trans hxu⟩⟩
        · exact absurd (h.2 x hxe y hye (hxu.trans hyu.symm)) hxy
    obtain ⟨k, hk⟩ := hpow ⟨0, by omega⟩
    have hsize : ∀ u, #(cl u) = r ^ k := by
      intro u
      rw [← hk]
      by_cases h : u = ⟨0, by omega⟩
      · rw [h]
      · exact (hle _ _ h).antisymm (hle _ _ (Ne.symm h))
    refine ⟨k + 1, ?_⟩
    rw [card_eq_sum_card_fiberwise (f := fun x => w x p) (t := univ) fun _ _ => mem_univ _]
    calc ∑ u, #(cl u) = ∑ _u : Fin r, r ^ k := sum_congr rfl fun u _ => hsize u
      _ = r ^ (k + 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']

/-! ## Colourings -/

/-- A triple system with at least two points that embeds in a lexicographic power of an edge has a nonconstant
colouring with three colours in which every edge has one colour or three. -/
lemma IsLexicographic.exists_colouring [Nontrivial W] {H : Hypergraph 3 W}
    (hH : H.IsLexicographic (edge 3)) : ∃ f : W → Fin 3, (∃ x y, f x ≠ f y) ∧
      ∀ x y z, x ≠ y → y ≠ z → x ≠ z → (∃ e ∈ H.edges, x ∈ e ∧ y ∈ e ∧ z ∈ e) →
        OneOrThree (f x) (f y) (f z) := by
  classical
  obtain ⟨m, w, hinj, hedge⟩ := hH
  let D : Finset (Fin m) := {i | ∃ x y, w x i ≠ w y i}
  have hD : D.Nonempty := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne W
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hinj.ne hxy)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, x, y, hi⟩⟩
  have hbefore : ∀ x y, ∀ j < D.min' hD, w x j = w y j := by
    intro x y j hj
    by_contra hne
    exact absurd (D.min'_le j (mem_filter.mpr ⟨mem_univ _, x, y, hne⟩)) (not_le.mpr hj)
  refine ⟨fun x => w x (D.min' hD), (mem_filter.mp (D.min'_mem hD)).2, ?_⟩
  rintro x y z hxy hyz hxz ⟨e, he, hx, hy, hz⟩
  rcases edge_split (by norm_num) (H.card_edge e he) (hedge e he)
    (fun x _ y _ => hbefore x y) with h | ⟨-, h⟩
  · exact Or.inl ⟨h x hx y hy, h y hy z hz⟩
  · exact Or.inr ⟨fun h' => hxy (h x hx y hy h'), fun h' => hyz (h y hy z hz h'),
      fun h' => hxz (h x hx z hz h')⟩

end Hypergraph

open Hypergraph

/-- **Steiner systems.** -/
theorem steinerTheorem : SteinerTheorem := by
  classical
  intro r W _ _ H hr hS ⟨m, w, hinj, hedge⟩
  have := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, ← card_univ]
  refine steiner_aux hr H w hinj hedge ?_ m 0 (by omega) univ univ_nonempty
    (fun _ _ _ _ j hj => absurd hj (Nat.not_lt_zero _)) fun x _ y _ hxy => ?_
  · intro e he f hf x y hxy hx hy hx' hy'
    exact (hS x y hxy).unique ⟨he, hx, hy⟩ ⟨hf, hx', hy'⟩
  · obtain ⟨e, ⟨he, hx, hy⟩, -⟩ := hS x y hxy
    exact ⟨e, he, hx, hy, subset_univ _⟩

/-- The two letters of a point of the plane, as a word. -/
def pairWord (x : Fin 3 × Fin 3) : Fin 2 → Fin 3 := ![x.1, x.2]

lemma pairWord_injective : Function.Injective pairWord := by
  intro x y h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

/-- An injective map on an edge with three points takes all three values. -/
lemma all_values {V : Type*} {e : Finset V} (hcard : #e = 3) {g : V → Fin 3}
    (hg : ∀ x ∈ e, ∀ y ∈ e, x ≠ y → g x ≠ g y) (u : Fin 3) : ∃ x ∈ e, g x = u := by
  classical
  have hinj : Set.InjOn g e := fun x hx y hy hxy => by
    by_contra h
    exact hg x hx y hy h hxy
  have himg : e.image g = univ := by
    rw [← card_eq_iff_eq_univ, card_image_of_injOn hinj, hcard, Fintype.card_fin]
  have hu : u ∈ e.image g := by rw [himg]; exact mem_univ u
  simpa using hu

/-- Triples of words of length two that split at the first or at the second letter are edges of the second
power. -/
lemma isLexicographic_of_pairs {H : Hypergraph 3 (Fin 3 × Fin 3)}
    (hH : ∀ e ∈ H.edges, (∀ u, ∃ x ∈ e, x.1 = u) ∨
      ((∀ x ∈ e, ∀ y ∈ e, x.1 = y.1) ∧ ∀ u, ∃ x ∈ e, x.2 = u)) : H.IsLexicographic (edge 3) := by
  refine ⟨2, pairWord, pairWord_injective, fun e he => ?_⟩
  rcases hH e he with h | ⟨h1, h2⟩
  · exact ⟨0, fun _ _ _ _ j hj => absurd hj (Fin.not_lt_zero j), univ, rfl, fun u =>
      ⟨fun _ => h u, fun _ => mem_univ u⟩⟩
  · refine ⟨1, fun x hx y hy j hj => ?_, univ, rfl, fun u => ⟨fun _ => h2 u, fun _ => mem_univ u⟩⟩
    obtain rfl : j = 0 := by omega
    exact h1 x hx y hy

/-- **The affine plane of order three.** -/
theorem affinePlaneTheorem : AffinePlaneTheorem := by
  constructor
  · -- the third point of the line through `v` and `w` is `-(v + w)`
    intro v w hvw
    have h1 : ∀ v w : Fin 3 × Fin 3, v ≠ w → #({v, w, -(v + w)} : Finset (Fin 3 × Fin 3)) = 3 ∧
        ∑ x ∈ ({v, w, -(v + w)} : Finset (Fin 3 × Fin 3)), x = 0 := by decide +kernel
    refine ⟨{v, w, -(v + w)}, ⟨h1 v w hvw, by simp, by simp⟩, ?_⟩
    rintro e ⟨⟨hcard, hsum⟩, hv, hw⟩
    obtain ⟨z, hz⟩ : ∃ z, (e.erase v).erase w = {z} := by
      rw [← card_eq_one, card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hw⟩), card_erase_of_mem hv, hcard]
    have he : e = {v, w, z} := by
      rw [← hz, insert_erase (mem_erase.mpr ⟨hvw.symm, hw⟩), insert_erase hv]
    have hz' : z ∈ (e.erase v).erase w := by rw [hz]; exact mem_singleton_self z
    simp only [mem_erase] at hz'
    rw [he, sum_insert (by simp [hvw, hz'.2.1.symm]), sum_insert (by simp [hz'.1.symm]),
      sum_singleton, ← add_assoc] at hsum
    rw [he, eq_neg_of_add_eq_zero_right hsum]
  · refine isLexicographic_of_pairs fun e ⟨hcard, hsum⟩ => ?_
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hcard
    rw [sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton] at hsum
    have key : ∀ a b c : Fin 3, a + (b + c) = 0 → OneOrThree a b c := by decide
    rcases key _ _ _ (congrArg Prod.fst hsum) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have h : ∀ a ∈ ({x, y, z} : Finset (Fin 3 × Fin 3)), a.1 = z.1 := by
        simp [h1.trans h2, h2]
      have h' : ∀ a ∈ ({x, y, z} : Finset (Fin 3 × Fin 3)), ∀ b ∈ ({x, y, z} : Finset (Fin 3 × Fin 3)),
          a.1 = b.1 := fun a ha b hb => (h a ha).trans (h b hb).symm
      exact Or.inr ⟨h', all_values hcard fun a ha b hb hab hab' => hab (Prod.ext (h' a ha b hb) hab')⟩
    · refine Or.inl (all_values hcard ?_)
      simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]

/-! ## Ten points -/

/-- On an edge with one colour or three, two of the colours determine the third. -/
lemma oneOrThree_eq : ∀ x y z : Fin 3, OneOrThree x y z → x = -(y + z) ∧ y = -(x + z) ∧ z = -(x + y) := by
  decide

/-- The colours of all points of `T` are equal. The colour of `u'` is `u`. -/
lemma tenPoints_colouring (a₀ a₁ a₂ b₀ b₁ b₂ d₀ d₁ d₂ u : Fin 3) (h1 : OneOrThree a₁ b₁ d₀)
    (h2 : OneOrThree a₀ b₁ d₀) (h3 : OneOrThree u b₁ d₀) (h4 : OneOrThree a₁ b₀ d₀)
    (h5 : OneOrThree a₀ u b₀) (h6 : OneOrThree a₂ b₁ d₀) (h7 : OneOrThree a₁ b₂ d₀)
    (h8 : OneOrThree a₁ b₁ d₁) (h9 : OneOrThree a₁ b₁ d₂) :
    a₀ = u ∧ a₁ = u ∧ a₂ = u ∧ b₀ = u ∧ b₁ = u ∧ b₂ = u ∧ d₀ = u ∧ d₁ = u ∧ d₂ = u := by
  obtain rfl := (oneOrThree_eq _ _ _ h1).2.2
  obtain rfl := (oneOrThree_eq _ _ _ h2).1
  obtain rfl := (oneOrThree_eq _ _ _ h3).1
  obtain rfl := (oneOrThree_eq _ _ _ h4).2.1
  obtain rfl := (oneOrThree_eq _ _ _ h6).1
  obtain rfl := (oneOrThree_eq _ _ _ h7).2.1
  obtain rfl := (oneOrThree_eq _ _ _ h8).2.2
  obtain rfl := (oneOrThree_eq _ _ _ h9).2.2
  have h := (oneOrThree_eq _ _ _ h5).2.2
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9
  revert a₁ b₁
  decide

/-- The condition in the definition of the second power. -/
def Shape (e : Finset (Fin 3 × Fin 3)) : Prop :=
  #e = 3 ∧ ((∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.1 ≠ y.1) ∨ ∀ x ∈ e, ∀ y ∈ e, x.1 = y.1)

instance (e : Finset (Fin 3 × Fin 3)) : Decidable (∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.1 ≠ y.1) :=
  Finset.decidableDforallFinset

instance (e : Finset (Fin 3 × Fin 3)) : Decidable (∀ x ∈ e, ∀ y ∈ e, x.1 = y.1) :=
  Finset.decidableDforallFinset

instance (e : Finset (Fin 3 × Fin 3)) : Decidable (Shape e) := by unfold Shape; infer_instance

/-- An edge of `T` that comes from an edge of the square. -/
lemma mem_tenPoints {x y z : Fin 3 × Fin 3} (h : Shape {x, y, z})
    (huv : ¬ ((0, 0) ∈ ({x, y, z} : Finset (Fin 3 × Fin 3)) ∧
      (1, 0) ∈ ({x, y, z} : Finset (Fin 3 × Fin 3)))) :
    ∃ e ∈ tenPoints.edges, some x ∈ e ∧ some y ∈ e ∧ some z ∈ e :=
  ⟨({x, y, z} : Finset (Fin 3 × Fin 3)).map .some, Or.inl ⟨_, h, huv, Or.inl rfl⟩, by simp, by simp,
    by simp⟩

/-- An edge of `T` that contains the new point. -/
lemma mem_tenPoints' {y z : Fin 3 × Fin 3} (h : Shape {(0, 0), y, z})
    (huv : ¬ ((0, 0) ∈ ({(0, 0), y, z} : Finset (Fin 3 × Fin 3)) ∧
      (1, 0) ∈ ({(0, 0), y, z} : Finset (Fin 3 × Fin 3)))) (hy : y ≠ (0, 0)) (hz : z ≠ (0, 0)) :
    ∃ e ∈ tenPoints.edges, none ∈ e ∧ some y ∈ e ∧ some z ∈ e :=
  ⟨insert none ((({(0, 0), y, z} : Finset (Fin 3 × Fin 3)).erase (0, 0)).map .some),
    Or.inl ⟨_, h, huv, Or.inr ⟨by simp, rfl⟩⟩, by simp, by simp [hy], by simp [hz]⟩

/-- A third point for an edge of `T` through two points of the square. -/
def third (x y : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if x.1 = y.1 then (x.1, -(x.2 + y.2)) else (-(x.1 + y.1), 1)

/-- `x`, `y` and `third x y` form an edge that is not deleted. -/
def HasThird (x y : Fin 3 × Fin 3) : Prop :=
  Shape {x, y, third x y} ∧ ¬ ((0, 0) ∈ ({x, y, third x y} : Finset (Fin 3 × Fin 3)) ∧
    (1, 0) ∈ ({x, y, third x y} : Finset (Fin 3 × Fin 3)))

instance (x y : Fin 3 × Fin 3) : Decidable (HasThird x y) := by unfold HasThird; infer_instance

lemma hasThird : ∀ x y : Fin 3 × Fin 3, x ≠ y → ¬ (x = (0, 0) ∧ y = (1, 0)) →
    ¬ (x = (1, 0) ∧ y = (0, 0)) → HasThird x y := by decide +kernel

lemma new_edge : ∃ e ∈ tenPoints.edges, some (0, 0) ∈ e ∧ none ∈ e ∧ some (1, 0) ∈ e :=
  ⟨_, Or.inr rfl, by simp, by simp, by simp⟩

/-- **Ten points.** -/
theorem tenPointTheorem : TenPointTheorem := by
  refine ⟨isLexicographic_of_pairs ?_, ?_, fun hlex => ?_⟩
  · rintro e ⟨hcard, h | h⟩
    · exact Or.inl (all_values hcard h)
    · exact Or.inr ⟨h, all_values hcard fun a ha b hb hab hab' => hab (Prod.ext (h a ha b hb) hab')⟩
  · have h1 := hasThird
    have h2 : ∀ x : Fin 3 × Fin 3, ∃ e ∈ tenPoints.edges, none ∈ e ∧ some x ∈ e := by
      intro x
      by_cases hx : x = (0, 0)
      · obtain ⟨e, he, h, h', -⟩ := new_edge
        exact ⟨e, he, h', hx ▸ h⟩
      by_cases hx' : x = (1, 0)
      · obtain ⟨e, he, -, h, h'⟩ := new_edge
        exact ⟨e, he, h, hx' ▸ h'⟩
      obtain ⟨h, huv⟩ := h1 (0, 0) x (Ne.symm hx) (fun h => hx' h.2) fun h => by simp at h
      have hz : third (0, 0) x ≠ (0, 0) := by
        intro h0
        rw [h0] at h
        have := h.1.symm.trans_le (card_le_card (t := {(0, 0), x}) (by
          intro a; simp only [mem_insert, mem_singleton]; tauto)) |>.trans card_le_two
        omega
      obtain ⟨e, he, h3, h4, -⟩ := mem_tenPoints' h huv hx hz
      exact ⟨e, he, h3, h4⟩
    rintro (_ | x) (_ | y) hxy
    · exact absurd rfl hxy
    · exact h2 y
    · obtain ⟨e, he, h, h'⟩ := h2 x
      exact ⟨e, he, h', h⟩
    · by_cases h : x = (0, 0) ∧ y = (1, 0)
      · obtain ⟨e, he, h3, -, h4⟩ := new_edge
        exact ⟨e, he, h.1 ▸ h3, h.2 ▸ h4⟩
      by_cases h' : x = (1, 0) ∧ y = (0, 0)
      · obtain ⟨e, he, h3, -, h4⟩ := new_edge
        exact ⟨e, he, h'.1 ▸ h4, h'.2 ▸ h3⟩
      obtain ⟨hz, huv⟩ := h1 x y (fun h => hxy (by rw [h])) h h'
      obtain ⟨e, he, h3, h4, -⟩ := mem_tenPoints hz huv
      exact ⟨e, he, h3, h4⟩
  · obtain ⟨f, ⟨x, y, hxy⟩, hf⟩ := hlex.exists_colouring
    have key := tenPoints_colouring (f (some (0, 0))) (f (some (0, 1))) (f (some (0, 2)))
      (f (some (1, 0))) (f (some (1, 1))) (f (some (1, 2))) (f (some (2, 0))) (f (some (2, 1)))
      (f (some (2, 2))) (f none)
      (hf _ _ _ (by decide) (by decide) (by decide) (mem_tenPoints (by decide) (by decide)))
      (hf _ _ _ (by decide) (by decide) (by decide) (mem_tenPoints (by decide) (by decide)))
      (hf _ _ _ (by decide) (by decide) (by decide)
        (mem_tenPoints' (by decide) (by decide) (by decide) (by decide)))
      (hf _ _ _ (by decide) (by decide) (by decide) (mem_tenPoints (by decide) (by decide)))
      (hf _ _ _ (by decide) (by decide) (by decide) new_edge)
      (hf _ _ _ (by decide) (by decide) (by decide) (mem_tenPoints (by decide) (by decide)))
      (hf _ _ _ (by decide) (by decide) (by decide) (mem_tenPoints (by decide) (by decide)))
      (hf _ _ _ (by decide) (by decide) (by decide) (mem_tenPoints (by decide) (by decide)))
      (hf _ _ _ (by decide) (by decide) (by decide) (mem_tenPoints (by decide) (by decide)))
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := key
    have hall : ∀ x, f x = f none := by
      rintro (_ | ⟨a, b⟩)
      · rfl
      · fin_cases a <;> fin_cases b <;> assumption
    exact hxy ((hall x).trans (hall y).symm)

/-! ## Eleven points -/

/-- A colouring of the eleven points in which every edge has one colour or three is constant. -/
lemma elevenPoints_colouring (a b c d e f g h i j k : Fin 3) (h1 : OneOrThree a b d)
    (h2 : OneOrThree a c e) (h3 : OneOrThree b c f) (h4 : OneOrThree e f g) (h5 : OneOrThree d f h)
    (h6 : OneOrThree b g i) (h7 : OneOrThree a h j) (h8 : OneOrThree c g j) (h9 : OneOrThree f j k)
    (h10 : OneOrThree h i k) : b = a ∧ c = a ∧ d = a ∧ e = a ∧ f = a ∧ g = a ∧ h = a ∧ i = a ∧
      j = a ∧ k = a := by
  obtain rfl := (oneOrThree_eq _ _ _ h1).2.2
  obtain rfl := (oneOrThree_eq _ _ _ h2).2.2
  obtain rfl := (oneOrThree_eq _ _ _ h3).2.2
  obtain rfl := (oneOrThree_eq _ _ _ h4).2.2
  obtain rfl := (oneOrThree_eq _ _ _ h5).2.2
  obtain rfl := (oneOrThree_eq _ _ _ h6).2.2
  obtain rfl := (oneOrThree_eq _ _ _ h7).2.2
  obtain rfl := (oneOrThree_eq _ _ _ h9).2.2
  have e8 := (oneOrThree_eq _ _ _ h8).2.2
  have e10 := (oneOrThree_eq _ _ _ h10).2.2
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  revert a b c
  decide

namespace Eleven

/-- The words, of length one. The points of each of the last two edges have the same letter. -/
def letter : Fin 11 → Fin 11 := ![0, 1, 2, 3, 4, 5, 2, 7, 7, 2, 7]

/-- The roles for the empty agreement set. -/
def role : Fin 11 → Fin 3 := ![0, 1, 2, 2, 1, 0, 2, 1, 0, 2, 1]

/-- The roles on the last two edges. -/
def role' : Fin 11 → Fin 3 := ![0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 2]

/-- The edges in which all letters are different. -/
def cross : List (Finset (Fin 11)) :=
  [{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {4, 5, 6}, {3, 5, 7}, {1, 6, 8}, {0, 7, 9}, {5, 9, 10}]

/-- The edges in which all letters are equal. -/
def inner : List (Finset (Fin 11)) := [{2, 6, 9}, {7, 8, 10}]

/-- The label of a pair in an edge consists of its roles. -/
def label (x y : Fin 11) : Option (Fin 3 × Fin 3) :=
  if x = y then none
  else if cross.any fun e => x ∈ e ∧ y ∈ e then some (role x, role y)
  else if inner.any fun e => x ∈ e ∧ y ∈ e then some (role' x, role' y)
  else none

/-- The symbol of `y` for the letter `v` is the label of any pair `x, y` in which `x` has the letter `v`. -/
def symbol (v y : Fin 11) : Fin 3 × Fin 3 :=
  (((List.finRange 11).filter fun x => letter x = v ∧ letter y ≠ v).findSome? fun x => label x y).getD (0, 0)

/-- The role graph. -/
def graph : RoleGraph (Fin 3) (Fin 11) where
  label := label
  symm := by decide +kernel
  ne := by decide +kernel

lemma rule : Rule (L := 1) graph (fun x _ => letter x) (fun S x => if S = ∅ then role x else role' x)
    (fun _ => symbol) := by
  constructor
  · have h : ∀ x y p, label x y = some p →
        p = if letter x = letter y then (role' x, role' y) else (role x, role y) := by decide +kernel
    intro x y p hp
    rw [h x y p hp]
    by_cases hxy : letter x = letter y <;> simp [agree, hxy]
  · have h : ∀ x y p, label x y = some p → letter x ≠ letter y → symbol (letter x) y = p := by
      decide +kernel
    exact fun x y p hp _ => h x y p hp

lemma edges_ok : ∀ e ∈ cross ++ inner, ∃ g ∈ [role, role'],
    (∀ x ∈ e, ∀ y ∈ e, x ≠ y → label x y = some (g x, g y)) ∧ ∀ u, ∃ x ∈ e, g x = u := by
  decide +kernel

end Eleven

/-- **Eleven points.** -/
theorem elevenPointTheorem : ElevenPointTheorem := by
  classical
  have hmem : ∀ e, e ∈ elevenPoints.edges ↔ e ∈ Eleven.cross ++ Eleven.inner := by
    intro e
    simp [elevenPoints, Eleven.cross, Eleven.inner]
  constructor
  · intro hlex
    obtain ⟨f, ⟨x, y, hxy⟩, hf⟩ := hlex.exists_colouring
    have hf' : ∀ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ {x, y, z} ∈ Eleven.cross ++ Eleven.inner →
        OneOrThree (f x) (f y) (f z) := fun x y z ⟨h1, h2, h3, h4⟩ =>
      hf x y z h1 h2 h3 ⟨_, (hmem _).mpr h4, by simp, by simp, by simp⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := elevenPoints_colouring (f 0) (f 1) (f 2)
      (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10)
      (hf' _ _ _ (by decide)) (hf' _ _ _ (by decide)) (hf' _ _ _ (by decide)) (hf' _ _ _ (by decide))
      (hf' _ _ _ (by decide)) (hf' _ _ _ (by decide)) (hf' _ _ _ (by decide)) (hf' _ _ _ (by decide))
      (hf' _ _ _ (by decide)) (hf' _ _ _ (by decide))
    have hall : ∀ x, f x = f 0 := by
      intro x
      fin_cases x
      exacts [rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    exact hxy ((hall x).trans (hall y).symm)
  · refine ⟨Eleven.graph, fun C hC => ?_, fun e he => ?_⟩
    · obtain ⟨w, hw⟩ := exists_words Eleven.rule #C.toFinset C.toFinset (by omega) (by simpa using hC)
      exact ⟨_, w, fun x hx y hy hxy => hw x (by simpa using hx) y (by simpa using hy) hxy⟩
    · obtain ⟨g, -, hg, hu⟩ := Eleven.edges_ok e ((hmem e).mp he)
      exact ⟨g, hg, univ, rfl, fun u => ⟨fun _ => hu u, fun _ => mem_univ u⟩⟩

end LexicographicCliques
