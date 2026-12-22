import LexicographicCliques.Cliques

/-! # Consequences for hypergraphs -/

open Finset Filter

namespace LexicographicCliques

namespace RoleGraph

/-- Restriction of a role graph along an injective map. -/
def comap {Q V W : Type*} (R : RoleGraph Q V) (φ : W ↪ V) : RoleGraph Q W where
  label x y := R.label (φ x) (φ y)
  symm _ _ _ _ h := R.symm _ _ _ _ h
  ne _ _ _ _ h := R.ne _ _ _ _ h

end RoleGraph

namespace Hypergraph

variable {r : ℕ} {U V W : Type*}

/-- The hypergraph of a role graph with the template `F`. -/
def ofRoles (R : RoleGraph U V) (F : Hypergraph r U) : Hypergraph r V where
  edges := {e | #e = r ∧ ∃ g : V → U, (∀ x ∈ e, ∀ y ∈ e, x ≠ y → R.label x y = some (g x, g y)) ∧
    ∃ f ∈ F.edges, ∀ u, u ∈ f ↔ ∃ x ∈ e, g x = u}
  card_edge _ h := h.1

/-- A hypergraph with a copy in a locally lexicographic one is locally lexicographic. -/
lemma IsLocallyLexicographic.of_copy {G : Hypergraph r V} {H : Hypergraph r W} {F : Hypergraph r U}
    (hG : G.IsLocallyLexicographic F) {φ : W ↪ V} (hφ : G.IsCopy H φ) :
    H.IsLocallyLexicographic F := by
  obtain ⟨R, hR, hedge⟩ := hG
  refine ⟨R.comap φ, fun C hC => ?_, fun e he => ?_⟩
  · obtain ⟨m, w, hw⟩ := hR (φ '' C) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact hC x hx y hy fun h => hxy (by rw [h]))
    exact ⟨m, fun x => w (φ x), fun x hx y hy hxy =>
      hw _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ (φ.injective.ne hxy)⟩
  · obtain ⟨g, hg, f, hf, hfg⟩ := hedge _ (hφ e he)
    refine ⟨fun x => g (φ x), fun x hx y hy hxy => hg _ (mem_map_of_mem _ hx) _ (mem_map_of_mem _ hy)
      (φ.injective.ne hxy), f, hf, fun u => (hfg u).trans ⟨?_, ?_⟩⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨φ x, mem_map_of_mem _ hx, rfl⟩

/-- On a clique that contains an edge, a map that gives the labels between points with different values is
constant on the edge or agrees there with the roles of the edge. -/
lemma eq_roles_or_constant {R : RoleGraph U W} {e : Finset W} {g h : W → U}
    (hg : ∀ x ∈ e, ∀ y ∈ e, x ≠ y → R.label x y = some (g x, g y))
    (hh : ∀ x ∈ e, ∀ y ∈ e, h x ≠ h y → R.label x y = some (h x, h y)) :
    (∀ x ∈ e, ∀ y ∈ e, h x = h y) ∨ ∀ x ∈ e, h x = g x := by
  by_cases hc : ∀ x ∈ e, ∀ y ∈ e, h x = h y
  · exact Or.inl hc
  · push Not at hc
    obtain ⟨x, hx, y, hy, hxy⟩ := hc
    have key : ∀ x ∈ e, ∀ y ∈ e, h x ≠ h y → h x = g x := by
      intro x hx y hy hxy
      have h1 := hh x hx y hy hxy
      rw [hg x hx y hy fun h' => hxy (by rw [h'])] at h1
      exact (Prod.mk.inj (Option.some.inj h1)).1.symm
    refine Or.inr fun z hz => ?_
    by_cases hzx : h z = h x
    · exact key z hz y hy (by rw [hzx]; exact hxy)
    · exact key z hz x hx hzx

/-- A locally lexicographic hypergraph that covers pairs embeds in a lexicographic power. -/
lemma IsLocallyLexicographic.isLexicographic {H : Hypergraph r W} {F : Hypergraph r U} (hr : 2 ≤ r)
    (hH : H.IsLocallyLexicographic F) (hcov : H.CoversPairs) : H.IsLexicographic F := by
  classical
  obtain ⟨R, hR, hedge⟩ := hH
  obtain ⟨m, w, hw⟩ := hR Set.univ (by
    intro x _ y _ hxy
    obtain ⟨e, he, hx, hy⟩ := hcov x y hxy
    obtain ⟨g, hg, -⟩ := hedge e he
    exact ⟨_, hg x hx y hy hxy⟩)
  have hw' : ∀ x y, x ≠ y → ∃ i : Fin m, (∀ j < i, w x j = w y j) ∧
      R.label x y = some (w x i, w y i) := fun x y => hw x trivial y trivial
  refine ⟨m, w, fun x y hxy => ?_, fun e he => ?_⟩
  · by_contra hne
    obtain ⟨i, -, hl⟩ := hw' x y hne
    exact R.ne _ _ _ _ hl (by rw [hxy])
  · obtain ⟨g, hg, f, hf, hfg⟩ := hedge e he
    -- the first position in which the words of the edge differ
    let D : Finset (Fin m) := {i | ∃ x ∈ e, ∃ y ∈ e, w x i ≠ w y i}
    have hD : D.Nonempty := by
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by rw [H.card_edge e he]; omega : 1 < #e)
      obtain ⟨i, -, hl⟩ := hw' x y hxy
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, x, hx, y, hy, R.ne _ _ _ _ hl⟩⟩
    have hbefore : ∀ x ∈ e, ∀ y ∈ e, ∀ j < D.min' hD, w x j = w y j := by
      intro x hx y hy j hj
      by_contra hne
      exact absurd (D.min'_le j (mem_filter.mpr ⟨mem_univ _, x, hx, y, hy, hne⟩)) (not_le.mpr hj)
    refine ⟨D.min' hD, hbefore, f, hf, fun u => ?_⟩
    have h1 := eq_roles_or_constant (h := fun x => w x (D.min' hD)) hg (by
      intro x hx y hy hxy
      obtain ⟨i, hi, hl⟩ := hw' x y fun h => hxy (by rw [h])
      have : i = D.min' hD := by
        rcases lt_trichotomy i (D.min' hD) with h | h | h
        · exact absurd (hbefore x hx y hy i h) (R.ne _ _ _ _ hl)
        · exact h
        · exact absurd (hi _ h) hxy
      rw [hl, this])
    rcases h1 with h1 | h1
    · obtain ⟨x, hx, y, hy, hne⟩ := (mem_filter.mp (D.min'_mem hD)).2
      exact absurd (h1 x hx y hy) hne
    · rw [hfg u]
      exact exists_congr fun x => and_congr_right fun hx => by rw [h1 x hx]

/-- Restriction of a hypergraph along an injective map. -/
def comap (G : Hypergraph r V) (φ : W ↪ V) : Hypergraph r W where
  edges := {e | e.map φ ∈ G.edges}
  card_edge e he := by rw [← G.card_edge _ he, card_map]

end Hypergraph

open Hypergraph

/-- **The hypergraph theorem.** -/
theorem hypergraphTheorem : HypergraphTheorem := by
  classical
  intro r U _ F hr hF
  obtain ⟨f₀, hf₀⟩ := hF
  have : Nontrivial U := by
    obtain ⟨a, -, c, -, hac⟩ := one_lt_card.mp (by rw [F.card_edge f₀ hf₀]; omega : 1 < #f₀)
    exact ⟨a, c, hac⟩
  obtain ⟨c, hc, h⟩ := hostTheorem U
  refine ⟨c, hc, h.mono fun n hn => ?_⟩
  obtain ⟨N, R, hN, hfull, hcl⟩ := hn
  have hloc : (ofRoles R F).IsLocallyLexicographic F := ⟨R, hcl, fun e he => he.2⟩
  refine ⟨N, ofRoles R F, hN, fun A hA => ?_, hloc, fun W H hcov ⟨φ, hφ⟩ =>
    (hloc.of_copy hφ).isLexicographic hr hcov⟩
  obtain ⟨x, hxA, hx⟩ := hfull A hA
  have hinj : Function.Injective x := by
    intro a a' h
    by_contra hne
    obtain ⟨d, hd⟩ := exists_ne a
    have h1 := hx a d hd.symm
    by_cases hda : d = a'
    · subst hda
      have h2 := hx d a hd
      rw [h] at h1 h2
      rw [h1] at h2
      exact hd (Prod.mk.inj (Option.some.inj h2)).1.symm
    · have h2 := hx a' d (Ne.symm hda)
      rw [h, h2] at h1
      exact hne (Prod.mk.inj (Option.some.inj h1)).1.symm
  refine ⟨⟨x, hinj⟩, hxA, fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
  · refine ⟨by rw [card_map, F.card_edge e he], Function.invFun x, ?_, e, he, fun u => ?_⟩
    · intro v hv w hw hvw
      obtain ⟨a, -, rfl⟩ := mem_map.mp hv
      obtain ⟨d, -, rfl⟩ := mem_map.mp hw
      simp only [Function.Embedding.coeFn_mk, Function.leftInverse_invFun hinj _]
      exact hx a d fun h => hvw (by rw [h])
    · simp [Function.leftInverse_invFun hinj _]
  · obtain ⟨hcard, g, hg, f, hf, hfg⟩ := he
    rw [card_map] at hcard
    have hga : ∀ a ∈ e, g (x a) = a := by
      intro a ha
      obtain ⟨d, hd, hda⟩ := exists_mem_ne (by omega : 1 < #e) a
      have h1 := hg (x a) (mem_map_of_mem ⟨x, hinj⟩ ha) (x d) (mem_map_of_mem ⟨x, hinj⟩ hd)
        (hinj.ne hda.symm)
      rw [hx a d hda.symm] at h1
      exact (Prod.mk.inj (Option.some.inj h1)).1.symm
    have : e = f := by
      ext u
      rw [hfg u]
      constructor
      · exact fun hu => ⟨x u, mem_map_of_mem ⟨x, hinj⟩ hu, hga u hu⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
        rwa [Function.Embedding.coeFn_mk, hga a ha]
    rwa [this]

/-- **Ramsey numbers.** -/
theorem ramseyTheorem : RamseyTheorem := by
  intro r hr
  obtain ⟨c, hc, h⟩ := hypergraphTheorem r (Fin r) (edge r) hr ⟨univ, rfl⟩
  refine ⟨c, hc, h.mono fun n hn W H hH N hN => ?_⟩
  obtain ⟨M, G, hM, hfull, hloc, -⟩ := hn
  by_contra! hlt
  have hNM : N ≤ M := by exact_mod_cast (hlt.trans_le hM).le
  let ι : Fin N ↪ Fin M := Fin.castLEEmb hNM
  rcases hN (G.comap ι) with ⟨φ, hφ⟩ | ⟨A, hA, hind⟩
  · refine hH (hloc.of_copy (φ := φ.trans ι) fun e he => ?_)
    rw [← Finset.map_map]
    exact hφ e he
  · obtain ⟨φ, hφA, hφ⟩ := hfull (A.map ι) (by rw [card_map, hA])
    choose y hy hyφ using fun u => mem_map.mp (hφA u)
    have hyinj : Function.Injective y := fun u v h => φ.injective (by rw [← hyφ u, ← hyφ v, h])
    have hmap : ((univ : Finset (Fin r)).map ⟨y, hyinj⟩).map ι = univ.map φ := by
      rw [Finset.map_map]
      congr 1
      ext u
      exact congrArg Fin.val (hyφ u)
    refine hind (univ.map ⟨y, hyinj⟩) ?_ fun v hv => ?_
    · change _ ∈ G.edges
      rw [hmap]
      exact (hφ univ).mp rfl
    · obtain ⟨u, -, rfl⟩ := mem_map.mp hv
      exact hy u

/-- **Hypergraphs that cover pairs.** -/
theorem pairTheorem : PairTheorem := by
  intro r hr
  obtain ⟨c, hc, h⟩ := ramseyTheorem r hr
  exact ⟨c, hc, h.mono fun n hn W H hcov hH => hn W H fun hloc => hH (hloc.isLexicographic hr hcov)⟩

/-! ## The Fano plane minus a line -/

/-- One colour or three on an edge. -/
abbrev OneOrThree (x y z : Fin 3) : Prop := (x = y ∧ y = z) ∨ (x ≠ y ∧ y ≠ z ∧ x ≠ z)

/-- If both maps separate two points, they do it in the same way. -/
abbrev Fits (x y x' y' : Fin 3) : Prop := x = y ∨ x' = y' ∨ (x = x' ∧ y = y')

/-- Two maps on the points `1, 3, 4, 7`, with values `p, q, r, s` and `p', q', r', s'`, fit. -/
def AllFit (p q r s p' q' r' s' : Fin 3) : Prop :=
  Fits p q p' q' ∧ Fits p r p' r' ∧ Fits p s p' s' ∧ Fits q r q' r' ∧ Fits q s q' s' ∧ Fits r s r' s'

instance (p q r s p' q' r' s' : Fin 3) : Decidable (AllFit p q r s p' q' r' s') := by
  unfold AllFit; infer_instance

/-- Some map on the clique `1, 3, 4, 7, 5` fits to `p, q, r, s`. -/
def Fits₅ (p q r s : Fin 3) : Prop := ∃ p' q' r' s' t' : Fin 3,
  (OneOrThree p' r' t' ∧ OneOrThree q' t' s' ∧ ¬ (p' = q' ∧ q' = r')) ∧ AllFit p q r s p' q' r' s'

instance (p q r s : Fin 3) : Decidable (Fits₅ p q r s) := by unfold Fits₅; infer_instance

/-- Some map on the clique `1, 3, 4, 7, 6` fits to `p, q, r, s`. -/
def Fits₆ (p q r s : Fin 3) : Prop := ∃ p' q' r' s' t' : Fin 3,
  (OneOrThree p' t' s' ∧ OneOrThree q' r' t' ∧ ¬ (p' = q' ∧ q' = r')) ∧ AllFit p q r s p' q' r' s'

instance (p q r s : Fin 3) : Decidable (Fits₆ p q r s) := by unfold Fits₆; infer_instance

/-- The finite check. The three maps are defined on the five-point cliques that consist of the points
`1, 3, 4, 7` (values `p, q, r, s`) and one of the points `2, 5, 6` (value `t`). -/
lemma no_three_maps : ∀ p q r s t : Fin 3,
    OneOrThree p t q ∧ OneOrThree t r s ∧ ¬ (p = q ∧ q = r) → ¬ (Fits₅ p q r s ∧ Fits₆ p q r s) := by
  decide +kernel

/-- A nonconstant first letter on a finite clique. -/
lemma exists_letter {Q W : Type*} {R : RoleGraph Q W} {C : Finset W}
    (hC : R.IsLexicographic (C : Set W)) (h2 : 1 < #C) :
    ∃ f : W → Q, (∃ x ∈ C, ∃ y ∈ C, f x ≠ f y) ∧
      ∀ x ∈ C, ∀ y ∈ C, f x ≠ f y → R.label x y = some (f x, f y) := by
  classical
  obtain ⟨m, w, hw⟩ := hC
  let D : Finset (Fin m) := {i | ∃ x ∈ C, ∃ y ∈ C, w x i ≠ w y i}
  have hD : D.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h2
    obtain ⟨i, -, hl⟩ := hw x hx y hy hxy
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, x, hx, y, hy, R.ne _ _ _ _ hl⟩⟩
  refine ⟨fun x => w x (D.min' hD), (mem_filter.mp (D.min'_mem hD)).2, fun x hx y hy hxy => ?_⟩
  obtain ⟨i, hi, hl⟩ := hw x hx y hy fun h => hxy (by rw [h])
  have : i = D.min' hD := by
    rcases lt_trichotomy i (D.min' hD) with h | h | h
    · exact absurd (D.min'_le i (mem_filter.mpr ⟨mem_univ _, x, hx, y, hy, R.ne _ _ _ _ hl⟩))
        (not_le.mpr h)
    · exact h
    · exact absurd (hi _ h) hxy
  rw [hl, this]

/-- The Fano plane minus a line is not locally lexicographic over an edge. -/
theorem fanoMinus_not_local : ¬ fanoMinus.IsLocallyLexicographic (edge 3) := by
  classical
  rintro ⟨R, hR, hedge⟩
  -- the six edges, with their points in the order used below
  have hmem : ∀ e ∈ ({{1, 2, 3}, {1, 4, 5}, {1, 6, 7}, {2, 4, 7}, {3, 4, 6}, {3, 5, 7}} :
      Finset (Finset (Fin 7))), e ∈ fanoMinus.edges := by
    intro e he
    simpa [fanoMinus] using he
  have hcov : ∀ x y : Fin 7, x ≠ y → (∃ e ∈ ({{1, 2, 3}, {1, 4, 5}, {1, 6, 7}, {2, 4, 7}, {3, 4, 6},
      {3, 5, 7}} : Finset (Finset (Fin 7))), x ∈ e ∧ y ∈ e) → ∃ p, R.label x y = some p := by
    rintro x y hxy ⟨e, he, hx, hy⟩
    obtain ⟨g, hg, -⟩ := hedge e (hmem e he)
    exact ⟨_, hg x hx y hy hxy⟩
  have hthree : ∀ (f : Fin 7 → Fin 3) (x y z : Fin 7), x ≠ y → y ≠ z → x ≠ z →
      {x, y, z} ∈ fanoMinus.edges →
      (∀ u ∈ ({x, y, z} : Finset (Fin 7)), ∀ v ∈ ({x, y, z} : Finset (Fin 7)), f u ≠ f v →
        R.label u v = some (f u, f v)) → OneOrThree (f x) (f y) (f z) := by
    intro f x y z hxy hyz hxz he hf
    obtain ⟨g, hg, -⟩ := hedge _ he
    have hx : x ∈ ({x, y, z} : Finset (Fin 7)) := by simp
    have hy : y ∈ ({x, y, z} : Finset (Fin 7)) := by simp
    have hz : z ∈ ({x, y, z} : Finset (Fin 7)) := by simp
    rcases eq_roles_or_constant hg hf with h | h
    · exact Or.inl ⟨h _ hx _ hy, h _ hy _ hz⟩
    · rw [h _ hx, h _ hy, h _ hz]
      exact Or.inr ⟨R.ne _ _ _ _ (hg _ hx _ hy hxy), R.ne _ _ _ _ (hg _ hy _ hz hyz),
        R.ne _ _ _ _ (hg _ hx _ hz hxz)⟩
  have hclique : ∀ z ∈ ({2, 5, 6} : Finset (Fin 7)), ∃ f : Fin 7 → Fin 3,
      (∃ x ∈ ({1, 3, 4, 7, z} : Finset (Fin 7)), ∃ y ∈ ({1, 3, 4, 7, z} : Finset (Fin 7)), f x ≠ f y) ∧
      ∀ x ∈ ({1, 3, 4, 7, z} : Finset (Fin 7)), ∀ y ∈ ({1, 3, 4, 7, z} : Finset (Fin 7)), f x ≠ f y →
        R.label x y = some (f x, f y) := by
    intro z hz
    refine exists_letter (hR _ fun x hx y hy hxy => hcov x y hxy ?_) ?_
    · have h : ∀ z ∈ ({2, 5, 6} : Finset (Fin 7)), ∀ x ∈ ({1, 3, 4, 7, z} : Finset (Fin 7)),
          ∀ y ∈ ({1, 3, 4, 7, z} : Finset (Fin 7)), x ≠ y →
          ∃ e ∈ ({{1, 2, 3}, {1, 4, 5}, {1, 6, 7}, {2, 4, 7}, {3, 4, 6}, {3, 5, 7}} :
            Finset (Finset (Fin 7))), x ∈ e ∧ y ∈ e := by decide +kernel
      exact h z hz x (mem_coe.mp hx) y (mem_coe.mp hy) hxy
    · revert z; decide
  obtain ⟨f, hf1, hf⟩ := hclique 2 (by decide)
  obtain ⟨g, hg1, hg⟩ := hclique 5 (by decide)
  obtain ⟨h, hh1, hh⟩ := hclique 6 (by decide)
  have fits : ∀ (f g : Fin 7 → Fin 3) (z z' x y : Fin 7),
      (∀ x ∈ ({1, 3, 4, 7, z} : Finset (Fin 7)), ∀ y ∈ ({1, 3, 4, 7, z} : Finset (Fin 7)), f x ≠ f y →
        R.label x y = some (f x, f y)) →
      (∀ x ∈ ({1, 3, 4, 7, z'} : Finset (Fin 7)), ∀ y ∈ ({1, 3, 4, 7, z'} : Finset (Fin 7)), g x ≠ g y →
        R.label x y = some (g x, g y)) →
      x ∈ ({1, 3, 4, 7} : Finset (Fin 7)) → y ∈ ({1, 3, 4, 7} : Finset (Fin 7)) →
      Fits (f x) (f y) (g x) (g y) := by
    intro f g z z' x y hf hg hx hy
    have hsub : ∀ z, ({1, 3, 4, 7} : Finset (Fin 7)) ⊆ {1, 3, 4, 7, z} := by decide
    by_cases h1 : f x = f y
    · exact Or.inl h1
    by_cases h2 : g x = g y
    · exact Or.inr (Or.inl h2)
    have e1 := hf x (hsub z hx) y (hsub z hy) h1
    rw [hg x (hsub z' hx) y (hsub z' hy) h2] at e1
    obtain ⟨h3, h4⟩ := Prod.mk.inj (Option.some.inj e1)
    exact Or.inr (Or.inr ⟨h3.symm, h4.symm⟩)
  have edgeOf : ∀ (f : Fin 7 → Fin 3) (w x y z : Fin 7), ({x, y, z} : Finset (Fin 7)) ⊆ {1, 3, 4, 7, w} →
      (∀ x ∈ ({1, 3, 4, 7, w} : Finset (Fin 7)), ∀ y ∈ ({1, 3, 4, 7, w} : Finset (Fin 7)), f x ≠ f y →
        R.label x y = some (f x, f y)) → x ≠ y → y ≠ z → x ≠ z → {x, y, z} ∈
        ({{1, 2, 3}, {1, 4, 5}, {1, 6, 7}, {2, 4, 7}, {3, 4, 6}, {3, 5, 7}} : Finset (Finset (Fin 7))) →
      OneOrThree (f x) (f y) (f z) := fun f w x y z hsub hf h1 h2 h3 he =>
    hthree f x y z h1 h2 h3 (hmem _ he) fun u hu v hv => hf u (hsub hu) v (hsub hv)
  -- a map that is constant on `1, 3, 4` is constant on the clique
  have nonconst : ∀ (f : Fin 7 → Fin 3) (z : Fin 7),
      (∃ x ∈ ({1, 3, 4, 7, z} : Finset (Fin 7)), ∃ y ∈ ({1, 3, 4, 7, z} : Finset (Fin 7)), f x ≠ f y) →
      (f 1 = f 3 → f 3 = f 4 → f 7 = f 1 ∧ f z = f 1) → ¬ (f 1 = f 3 ∧ f 3 = f 4) := by
    rintro f z ⟨x, hx, y, hy, hxy⟩ hc ⟨h1, h2⟩
    obtain ⟨h7, hz⟩ := hc h1 h2
    have key : ∀ x ∈ ({1, 3, 4, 7, z} : Finset (Fin 7)), f x = f 1 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [rfl, h1.symm, (h1.trans h2).symm, h7, hz]
    exact hxy ((key x hx).trans (key y hy).symm)
  have f123 := edgeOf f 2 1 2 3 (by decide) hf (by decide) (by decide) (by decide) (by decide)
  have f247 := edgeOf f 2 2 4 7 (by decide) hf (by decide) (by decide) (by decide) (by decide)
  have g145 := edgeOf g 5 1 4 5 (by decide) hg (by decide) (by decide) (by decide) (by decide)
  have g357 := edgeOf g 5 3 5 7 (by decide) hg (by decide) (by decide) (by decide) (by decide)
  have h167 := edgeOf h 6 1 6 7 (by decide) hh (by decide) (by decide) (by decide) (by decide)
  have h346 := edgeOf h 6 3 4 6 (by decide) hh (by decide) (by decide) (by decide) (by decide)
  have cf : ∀ p q r s t : Fin 3, OneOrThree p t q → OneOrThree t r s → p = q → q = r →
      s = p ∧ t = p := by decide
  have cg : ∀ p q r s t : Fin 3, OneOrThree p r t → OneOrThree q t s → p = q → q = r →
      s = p ∧ t = p := by decide
  have ch : ∀ p q r s t : Fin 3, OneOrThree p t s → OneOrThree q r t → p = q → q = r →
      s = p ∧ t = p := by decide
  have fg : AllFit (f 1) (f 3) (f 4) (f 7) (g 1) (g 3) (g 4) (g 7) := ⟨
    fits f g 2 5 1 3 hf hg (by decide) (by decide),
    fits f g 2 5 1 4 hf hg (by decide) (by decide),
    fits f g 2 5 1 7 hf hg (by decide) (by decide),
    fits f g 2 5 3 4 hf hg (by decide) (by decide),
    fits f g 2 5 3 7 hf hg (by decide) (by decide),
    fits f g 2 5 4 7 hf hg (by decide) (by decide)⟩
  have fh : AllFit (f 1) (f 3) (f 4) (f 7) (h 1) (h 3) (h 4) (h 7) := ⟨
    fits f h 2 6 1 3 hf hh (by decide) (by decide),
    fits f h 2 6 1 4 hf hh (by decide) (by decide),
    fits f h 2 6 1 7 hf hh (by decide) (by decide),
    fits f h 2 6 3 4 hf hh (by decide) (by decide),
    fits f h 2 6 3 7 hf hh (by decide) (by decide),
    fits f h 2 6 4 7 hf hh (by decide) (by decide)⟩
  exact no_three_maps (f 1) (f 3) (f 4) (f 7) (f 2)
    ⟨f123, f247, nonconst f 2 hf1 (cf _ _ _ _ _ f123 f247)⟩
    ⟨⟨g 1, g 3, g 4, g 7, g 5, ⟨g145, g357, nonconst g 5 hg1 (cg _ _ _ _ _ g145 g357)⟩, fg⟩,
      h 1, h 3, h 4, h 7, h 6, ⟨h167, h346, nonconst h 6 hh1 (ch _ _ _ _ _ h167 h346)⟩, fh⟩

/-- **The Fano plane minus a line.** -/
theorem fanoTheorem : FanoTheorem := by
  obtain ⟨c, hc, h⟩ := ramseyTheorem 3 (by norm_num)
  exact ⟨c, hc, h.mono fun n hn => hn _ _ fanoMinus_not_local⟩

end LexicographicCliques
