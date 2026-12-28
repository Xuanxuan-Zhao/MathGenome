import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ReflectiveGiraud
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.ReflectiveLimits
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C02_01
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Category.ULift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
namespace JointFoundations.FND08
universe w v u

theorem reflectedRepresentablesGenerate :
    Specs.JointFoundations.FND08.reflectedRepresentablesGenerate.{w,v,u} := by
  intro E _ C _ i a _ adj X Y f g h
  apply i.map_injective
  ext c x
  let t : yoneda.obj c.unop ⟶ i.obj X := yonedaEquiv.symm x
  have e := congrArg (adj.homEquiv _ Y) (h c.unop ((adj.homEquiv _ X).symm t))
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right,
    Equiv.apply_symm_apply] at e
  simpa only [yonedaEquiv_comp, t, Equiv.apply_symm_apply] using! congrArg yonedaEquiv e

private theorem mapJoint {E : Type u} [Category.{v} E] [HasFiniteLimits E]
    {R X : E} {p q : R ⟶ X} (h : JointlyMono₂ p q)
    (F : E ⥤ Type w) [PreservesFiniteLimits F] : JointlyMono₂ (F.map p) (F.map q) := by
  have : Mono (prod.lift p q) := ⟨by
    intro Z f g e
    apply h.right_cancellation f g
    · simpa using e =≫ prod.fst
    · simpa using e =≫ prod.snd⟩
  constructor
  intro Z f g e d
  apply (cancel_mono (F.map (prod.lift p q))).mp
  apply BinaryFan.IsLimit.hom_ext (isLimitOfHasBinaryProductOfPreservesLimit F X X)
  · change _ ≫ F.map prod.fst = _ ≫ F.map prod.fst
    simp [← F.map_comp, e]
  · change _ ≫ F.map prod.snd = _ ≫ F.map prod.snd
    simp [← F.map_comp, d]

private theorem typeKernel {R X Y : Type w} {p q : R ⟶ X} (e : EquivalenceRelation p q)
    {f : X ⟶ Y} (hf : p ≫ f = q ≫ f) (hc : IsColimit (Cofork.ofπ f hf)) :
    IsPullback p q f f := by
  let S : Setoid X := ⟨_, TypeCat.equivalence_of_equivalenceRelation e⟩
  let k : X ⟶ Quotient S := ↾(Quotient.mk S)
  have hk : p ≫ k = q ≫ k := by
    ext r
    exact Quotient.sound (s := S) (show TypeCat.Rel.ofPair p q (p r) (q r) from ⟨r,rfl,rfl⟩)
  have fac : f ≫ hc.desc (Cofork.ofπ k hk) = k := Cofork.IsColimit.π_desc hc
  refine (Types.isPullback_iff ..).mpr ⟨hf, ?_, ?_⟩
  · rintro x y ⟨h₁,h₂⟩
    have eq := e.right_cancellation (Y := R) (↾fun _ => x) (↾fun _ => y)
      (by ext; exact h₁) (by ext; exact h₂)
    exact ConcreteCategory.congr_hom eq x
  · intro x y h
    have eq : k x = k y := by rw [← fac]; simp [h]
    exact Quotient.exact (s := S) eq

section
variable {E : Type u} [Category.{v} E] {C : Type w} [SmallCategory C]
  {i : E ⥤ (Cᵒᵖ ⥤ Type w)} {a : (Cᵒᵖ ⥤ Type w) ⥤ E}
  [i.Full] [i.Faithful] [PreservesFiniteLimits a]

omit [i.Full] [i.Faithful] in
private theorem presheafKernel [HasFiniteLimits E] [PreservesFiniteLimits i]
    {R X : E} {p q : R ⟶ X} (e : EquivalenceRelation p q) :
    IsPullback (i.map p) (i.map q) (coequalizer.π (i.map p) (i.map q))
      (coequalizer.π (i.map p) (i.map q)) := by
  refine ⟨⟨coequalizer.condition _ _⟩, ⟨evaluationJointlyReflectsLimits _ fun c => ?_⟩⟩
  let ev := (evaluation Cᵒᵖ (Type w)).obj c
  let F := i ⋙ ev
  have : JointlyMono₂ (F.map p) (F.map q) := mapJoint e.toJointlyMono₂ F
  let r : EquivalenceRelation (F.map p) (F.map q) :=
    { e.toReflexiveRelation.map F, e.toSymmetricRelation.map F, e.toTransitiveRelation.map F with }
  refine (isLimitMapConePullbackConeEquiv ev (coequalizer.condition (i.map p) (i.map q))).symm ?_
  exact (typeKernel r _ (isColimitOfHasCoequalizerOfPreservesColimit ev (i.map p) (i.map q))).isLimit

private theorem effective [HasFiniteLimits E] (adj : a ⊣ i)
    {R X : E} {p q : R ⟶ X} (e : EquivalenceRelation p q) :
    ∃ d : Cofork p q, IsKernelPair d.π p q ∧ Nonempty (IsColimit d) := by
  let : PreservesLimits i := adj.rightAdjoint_preservesLimits
  let : PreservesColimits a := adj.leftAdjoint_preservesColimits
  let ε := asIso adj.counit
  let f := a.map (coequalizer.π (i.map p) (i.map q))
  let g : X ⟶ _ := (ε.app X).inv ≫ f
  have pb : IsPullback p q g g := by
    apply ((presheafKernel (i := i) e).map a).of_iso (ε.app R) (ε.app X) (ε.app X) (Iso.refl _)
    · exact ε.hom.naturality p
    · exact ε.hom.naturality q
    all_goals simp [g, f]
  refine ⟨Cofork.ofπ g pb.w, pb, ⟨?_⟩⟩
  exact Cofork.isColimitOfIsos _ (isColimitOfHasCoequalizerOfPreservesColimit a (i.map p) (i.map q))
    _ (ε.app R) (ε.app X) (Iso.refl _) (ε.hom.naturality p).symm
      (ε.hom.naturality q).symm (by simp [g, f])

private theorem presheafDisjoint {I : Type w} (X : I → Cᵒᵖ ⥤ Type w) :
    CoproductDisjoint X := by
  have hc (c : Cᵒᵖ) := isColimitCofanMkObjOfIsColimit
    ((evaluation Cᵒᵖ (Type w)).obj c) X (Sigma.ι X) (coproductIsCoproduct X)
  have hm (j : I) : Mono (Sigma.ι X j) := by
    have (c : Cᵒᵖ) : Mono ((Sigma.ι X j).app c) :=
      (mono_iff_injective _).mpr (Cofan.inj_injective_of_isColimit (hc c) j)
    exact NatTrans.mono_of_mono_app _
  refine CoproductDisjoint.of_hasCoproduct (fun {j k} _ =>
    pullback.cone (Sigma.ι X j) (Sigma.ι X k))
    (fun _ => pullback.isLimit _ _) ?_
  intro j k hj
  let P := pullback (Sigma.ι X j) (Sigma.ι X k)
  have empty (c : Cᵒᵖ) (z : P.obj c) : False :=
    hj (Cofan.eq_of_inj_apply_eq_of_isColimit (hc c)
      ((pullback.fst (Sigma.ι X j) (Sigma.ι X k)).app c z)
      ((pullback.snd (Sigma.ι X j) (Sigma.ι X k)).app c z)
      (ConcreteCategory.congr_hom (congr_app ((IsPullback.of_hasPullback (Sigma.ι X j) (Sigma.ι X k)).w) c) z))
  change IsInitial P
  exact IsInitial.ofUniqueHom (fun Y =>
    { app := fun c => ↾fun z => (empty c z).elim
      naturality := by intro c d f; ext z; exact (empty c z).elim })
    (by intro Y m; ext c z; exact (empty c z).elim)

private theorem reflectedDisjoint (adj : a ⊣ i) {I : Type w} (X : I → E) :
    CoproductDisjoint X := by
  let : PreservesColimitsOfSize.{w,w} a := adj.leftAdjoint_preservesColimits
  let : PreservesColimitsOfSize.{0,0} a := adj.leftAdjoint_preservesColimits
  let Y := fun j => i.obj (X j)
  have : CoproductDisjoint Y := presheafDisjoint Y
  let ε : Discrete.functor Y ⋙ a ≅ Discrete.functor X :=
    Discrete.natIso fun j => (asIso adj.counit).app (X j.as)
  let d := a.mapCocone (Cofan.mk (∐ Y) (Sigma.ι Y))
  let c : Cofan X := (Cocone.precompose ε.inv).obj d
  have hc : IsColimit c := (IsColimit.precomposeInvEquiv ε d).symm
    (isColimitOfPreserves a (coproductIsCoproduct Y))
  have hm (j : I) : Mono (c.inj j) := by
    change Mono (ε.inv.app ⟨j⟩ ≫ a.map (Sigma.ι Y j))
    infer_instance
  let L := a.obj (⊥_ (Cᵒᵖ ⥤ Type w))
  let hL : IsInitial L := IsInitial.isInitialObj a _ initialIsInitial
  have pb {j k : I} (ne : j ≠ k) :
      IsPullback (hL.to _) (hL.to _) (c.inj j) (c.inj k) := by
    have hp := CoproductDisjoint.isPullback_of_isInitial
      (coproductIsCoproduct Y) initialIsInitial ne
    apply (hp.map a).of_iso (Iso.refl L) (ε.app ⟨j⟩) (ε.app ⟨k⟩) (Iso.refl c.pt)
    · exact hL.hom_ext _ _
    · exact hL.hom_ext _ _
    · change _ ≫ 𝟙 _ = ε.hom.app ⟨j⟩ ≫ ε.inv.app ⟨j⟩ ≫ _
      simp [d]
    · change _ ≫ 𝟙 _ = ε.hom.app ⟨k⟩ ≫ ε.inv.app ⟨k⟩ ≫ _
      simp [d]
  exact CoproductDisjoint.of_cofan hc (fun ne => (pb ne).cone)
    (fun ne => (pb ne).isLimit) (fun _ => hL)
end

theorem reflectiveGiraud : Specs.JointFoundations.FND08.reflectiveGiraud.{w,v,u} := by
  intro E _ h
  obtain ⟨_, hc, hf, hu, _⟩ := reflectiveLimits E h
  obtain ⟨C, _, i, a, _, _, ⟨adj⟩, _⟩ := h
  refine ⟨hf, inferInstance, fun I X => ⟨reflectedDisjoint adj X, fun c => hu _ _ c⟩,
    ?_, C, fun c => a.obj (yoneda.obj c), reflectedRepresentablesGenerate E C i a adj⟩
  rintro R X p q ⟨⟨e⟩⟩
  obtain ⟨d, hd, ⟨t⟩⟩ := effective adj e
  refine ⟨d, hd, ?_⟩
  let u : AsSmall.{w} WalkingParallelPair ≌ WalkingParallelPair := AsSmall.equiv.symm
  exact (IsUniversalColimit.whiskerEquivalence_iff u).mp (hu _ _ _ (t.whiskerEquivalence u))

end JointFoundations.FND08
