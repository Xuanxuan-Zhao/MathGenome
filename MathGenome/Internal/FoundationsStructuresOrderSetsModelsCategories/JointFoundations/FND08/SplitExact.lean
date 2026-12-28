import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.ExactStructure
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SplitExact

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08
universe v u
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable {X Y Z A B : C}

private abbrev splits (C : Type u) [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] : PairClass C := fun ⦃_ _ _⦄ i p => SplitPair i p

private lemma displayPair {i : X ⟶ Y} {p : Y ⟶ Z} (h : SplitPair i p) :
    ∃ e : Y ≅ X ⊞ Z, i ≫ e.hom = biprod.inl ∧ e.hom ≫ biprod.snd = p := by
  obtain ⟨U,V,a,b,c,l,r⟩ := h
  refine ⟨b ≪≫ biprod.mapIso a.symm c.symm, ?_, ?_⟩
  · simp [← Category.assoc i, l]
  · simp only [Iso.trans_hom, biprod.mapIso_hom, Category.assoc, biprod.map_snd]
    rw [← Category.assoc, ← r]
    simp

private lemma splitFirst {i : X ⟶ Y} (e : Y ≅ X ⊞ A)
    (h : i ≫ e.hom = biprod.inl) : FirstMap (splits C) i :=
  ⟨A, e.hom ≫ biprod.snd, X, A, Iso.refl _, e, Iso.refl _, by simpa, by simp⟩

private lemma splitSecond {p : Y ⟶ Z} (e : Y ≅ A ⊞ Z)
    (h : e.hom ≫ biprod.snd = p) : SecondMap (splits C) p :=
  ⟨A, biprod.inl ≫ e.inv, A, Z, Iso.refl _, e, Iso.refl _, by simp, by simp [h]⟩

set_option backward.isDefEq.respectTransparency false in
private lemma splitShort {i : X ⟶ Y} {p : Y ⟶ Z} (h : SplitPair i p) :
    ShortExactPair i p := by
  obtain ⟨e,l,r⟩ := displayPair h
  have li : (biprod.inl : X ⟶ X ⊞ Z) ≫ e.inv = i := by rw [← l]; simp
  have ri : e.inv ≫ p = biprod.snd := by rw [← r]; simp
  refine ⟨by rw [← r, ← Category.assoc, l]; simp, ⟨Fork.IsLimit.mk' _ ?_⟩,
    ⟨Cofork.IsColimit.mk' _ ?_⟩⟩
  · intro s
    refine ⟨s.ι ≫ e.hom ≫ biprod.fst, ?_, ?_⟩
    · apply (cancel_mono e.hom).mp
      apply biprod.hom_ext <;> simp [l, r]
    · intro m hm
      change m ≫ i = s.ι at hm
      simp [← hm, ← Category.assoc i, l]
  · intro s
    refine ⟨biprod.inr ≫ e.inv ≫ s.π, ?_, ?_⟩
    · apply (cancel_epi e.inv).mp
      apply biprod.hom_ext' <;> simp [← Category.assoc, li, ri]
    · intro m hm
      change p ≫ m = s.π at hm
      simp [← hm, ← Category.assoc e.inv, ri]

private lemma splitFirstComp {i : X ⟶ Y} {j : Y ⟶ Z}
    (hi : FirstMap (splits C) i) (hj : FirstMap (splits C) j) :
    FirstMap (splits C) (i ≫ j) := by
  obtain ⟨U, p, hp⟩ := hi
  obtain ⟨V, q, hq⟩ := hj
  obtain ⟨e,l,_⟩ := displayPair hp
  obtain ⟨d,k,_⟩ := displayPair hq
  apply splitFirst (d ≪≫ biprod.mapIso e (Iso.refl V) ≪≫ biprod.associator X U V)
  simp only [Iso.trans_hom, biprod.mapIso_hom, Category.assoc]
  rw [← Category.assoc j, k, biprod.inl_map_assoc, ← Category.assoc, l]
  apply biprod.hom_ext
  · simp
  · apply biprod.hom_ext <;> simp

private lemma splitSecondComp {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : SecondMap (splits C) p) (hq : SecondMap (splits C) q) :
    SecondMap (splits C) (p ≫ q) := by
  obtain ⟨U, i, hi⟩ := hp
  obtain ⟨V, j, hj⟩ := hq
  obtain ⟨e,_,r⟩ := displayPair hi
  obtain ⟨d,_,s⟩ := displayPair hj
  apply splitSecond (e ≪≫ biprod.mapIso (Iso.refl U) d ≪≫ (biprod.associator U V Z).symm)
  simp
  rw [s, ← Category.assoc, r]

private lemma splitPushout {i : X ⟶ Y} (e : Y ≅ X ⊞ A)
    (l : i ≫ e.hom = biprod.inl) (f : X ⟶ B) :
    IsPushout i f (e.hom ≫ biprod.map f (𝟙 A)) biprod.inl := by
  have li : (biprod.inl : X ⟶ X ⊞ A) ≫ e.inv = i := by rw [← l]; simp
  have w : i ≫ e.hom ≫ biprod.map f (𝟙 A) = f ≫ biprod.inl := by
    rw [← Category.assoc, l, biprod.inl_map]
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w
    (fun s => biprod.desc s.inr (biprod.inr ≫ e.inv ≫ s.inl)) ?_ ?_ ?_⟩⟩
  · intro s
    apply (cancel_epi e.inv).mp
    apply biprod.hom_ext'
    · simpa [Category.assoc, reassoc_of% li] using s.condition.symm
    · simp
  · intro s
    simp
  · intro s m hm hn
    apply biprod.hom_ext'
    · simp [hn]
    · simp [← hm]

private lemma splitPullback {p : Y ⟶ Z} (e : Y ≅ A ⊞ Z)
    (r : e.hom ≫ biprod.snd = p) (f : B ⟶ Z) :
    IsPullback (biprod.map (𝟙 A) f ≫ e.inv) biprod.snd p f := by
  have ri : e.inv ≫ p = biprod.snd := by rw [← r]; simp
  have w : (biprod.map (𝟙 A) f ≫ e.inv) ≫ p = biprod.snd ≫ f := by
    rw [Category.assoc, ri, biprod.map_snd]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => biprod.lift (s.fst ≫ e.hom ≫ biprod.fst) s.snd) ?_ ?_ ?_⟩⟩
  · intro s
    apply (cancel_mono e.hom).mp
    apply biprod.hom_ext
    · simp
    · simpa [r] using s.condition.symm
  · intro s
    simp
  · intro s m hm hn
    apply biprod.hom_ext
    · simp [← hm]
    · simp [hn]

/-- The split pairs give the split exact structure of FND08-C04-03. -/
theorem splitExact (D : Type u) [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D] :
    IsExactStructure (C := D) (fun ⦃_ _ _⦄ i p => SplitPair i p) where
  shortExact := splitShort
  iso := by
    intro X Y Z X' Y' Z' i p j q h t
    obtain ⟨e,l,r⟩ := displayPair h
    obtain ⟨a,b,c,u,v⟩ := t
    refine ⟨X,Z,a.symm,b.symm ≪≫ e,c.symm,?_,?_⟩
    · apply (cancel_epi a.hom).mp
      simp only [Iso.trans_hom, Iso.symm_hom]
      rw [← Category.assoc, ← u]
      simp [l]
    · apply (cancel_epi b.hom).mp
      simp only [Iso.trans_hom, Iso.symm_hom]
      rw [← Category.assoc, ← v]
      simp [r]
  split := fun h => h
  first_comp := splitFirstComp
  second_comp := splitSecondComp
  pushout := by
    intro X Y B i hi f
    obtain ⟨A,p,h⟩ := hi
    obtain ⟨e,l,_⟩ := displayPair h
    have t := splitPushout e l f
    refine ⟨t.hasPushout, ?_⟩
    intro W g j s
    exact splitFirst (s.isoIsPushout _ _ t) (s.inr_isoIsPushout_hom _ _ t)
  pullback := by
    intro Y Z B p hp f
    obtain ⟨A,i,h⟩ := hp
    obtain ⟨e,_,r⟩ := displayPair h
    have t := splitPullback e r f
    refine ⟨t.hasPullback, ?_⟩
    intro W g q s
    exact splitSecond (s.isoIsPullback _ _ t) (s.isoIsPullback_hom_snd _ _ t)

end JointFoundations.FND08
