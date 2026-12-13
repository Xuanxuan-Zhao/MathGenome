import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaStalk
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Sites.CoverPreserving

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaImages
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
@[reducible] def direct : Specs.GeoVolumeTwo.EtaImages.directType.{u} := @GeoVolumeTwo.Etale.direct.{u}
@[reducible] def inverseImage : Specs.GeoVolumeTwo.EtaImages.inverseImageType.{u} := @GeoVolumeTwo.Etale.inverseImage.{u}
@[reducible] def shriek : Specs.GeoVolumeTwo.EtaImages.shriekType.{u} := @GeoVolumeTwo.Etale.shriek.{u}
@[reducible] def restrict : Specs.GeoVolumeTwo.EtaImages.restrictType.{u} := @GeoVolumeTwo.Etale.restrict.{u}
@[reducible] def directComp : Specs.GeoVolumeTwo.EtaImages.directCompType.{u} := @GeoVolumeTwo.Etale.directComp.{u}
@[reducible] def inverseComp : Specs.GeoVolumeTwo.EtaImages.inverseCompType.{u} := @GeoVolumeTwo.Etale.inverseComp.{u}
@[reducible] def baseChange : Specs.GeoVolumeTwo.EtaImages.baseChangeType.{u} := @GeoVolumeTwo.Etale.baseChange.{u}
@[reducible] def constructibleSet : Specs.GeoVolumeTwo.EtaImages.constructibleSetType.{u} := @GeoVolumeTwo.Etale.constructibleSet.{u}
@[reducible] def constructibleAb : Specs.GeoVolumeTwo.EtaImages.constructibleAbType.{u} := @GeoVolumeTwo.Etale.constructibleAb.{u}
@[reducible] def constructibleMod : Specs.GeoVolumeTwo.EtaImages.constructibleModType.{u} := @GeoVolumeTwo.Etale.constructibleMod.{u}

open TwoSquare
theorem pasting : Specs.GeoVolumeTwo.EtaImages.pasting.{u} := by
  intro A B C D E F _ _ _ _ _ _ L R M S a b G H α
  constructor
  · intro N T d I J β
    apply (mateEquiv a d).injective
    rw [Equiv.apply_symm_apply, mateEquiv_vcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro N T P U d e I β
    apply (mateEquiv (a.comp d) (b.comp e)).injective
    rw [Equiv.apply_symm_apply, mateEquiv_hcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable {X Y : Scheme.{u}}

lemma pushCover (f : X ⟶ Y) :
    CoverPreserving Y.smallEtaleTopology X.smallEtaleTopology (change f) where
  cover_preserve {U S} hS := by
    obtain ⟨ι, V, g, rfl⟩ := S.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp (hS.symm ▸ Set.mem_univ (pullback.fst U.hom f z) :
      pullback.fst U.hom f z ∈ ⋃ i, Set.range (g i).left)
    obtain ⟨t, _, ht⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := (g i).left) (g := pullback.fst U.hom f) y z hy
    let l := pullback.lift (pullback.fst (g i).left (pullback.fst U.hom f))
      (pullback.snd (g i).left (pullback.fst U.hom f) ≫ pullback.snd U.hom f)
      (f := (V i).hom) (g := f) (by
        have hw : (g i).left ≫ U.hom = (V i).hom := MorphismProperty.Over.w (g i)
        rw [← hw, ← Category.assoc, pullback.condition, Category.assoc, pullback.condition, Category.assoc])
    have hl : l ≫ ((change f).map (g i)).left = pullback.snd _ _ := by
      apply pullback.hom_ext
      · simp [l, change, pullback.condition]
      · simp [l, change]
    exact Set.mem_iUnion.mpr ⟨i, l t, (congrArg (fun m : pullback (g i).left (pullback.fst U.hom f) ⟶ pullback U.hom f => m t) hl).trans ht⟩

theorem continuity : Specs.GeoVolumeTwo.EtaImages.continuity.{u} := by
  constructor
  · intro X Y f
    have : PreservesLimitsOfShape WalkingCospan (change f ⋙ Scheme.Etale.forget X) := by
      change PreservesLimitsOfShape WalkingCospan (Scheme.Etale.forget Y ⋙ Over.pullback f)
      infer_instance
    have := preservesLimitsOfShape_of_reflects_of_preserves (J := WalkingCospan)
      (change f) (Scheme.Etale.forget X)
    have : (change f).PreservesOneHypercovers.{u+1} Y.smallEtaleTopology X.smallEtaleTopology := Functor.PreservesOneHypercovers.of_coverPreserving (pushCover f)
    infer_instance
  · intro X Y f _
    have : PreservesLimitsOfShape WalkingCospan (post f ⋙ Scheme.Etale.forget Y ⋙ Over.forget Y) := by
      change PreservesLimitsOfShape WalkingCospan (Scheme.Etale.forget X ⋙ Over.forget X)
      infer_instance
    have := preservesLimitsOfShape_of_reflects_of_preserves (J := WalkingCospan)
      (post f) (Scheme.Etale.forget Y ⋙ Over.forget Y)
    have h : CoverPreserving X.smallEtaleTopology Y.smallEtaleTopology (post f) := by
      constructor
      intro U S hs
      obtain ⟨ι, V, g, rfl⟩ := S.exists_eq_ofArrows
      rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
      exact (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mp hs
    have : (post f).PreservesOneHypercovers.{u+1} X.smallEtaleTopology Y.smallEtaleTopology := Functor.PreservesOneHypercovers.of_coverPreserving h
    infer_instance

variable (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
variable [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A] [HasLimitsOfSize.{u,u} A]

attribute [local instance] GeoVolumeTwo.Etale.lanExists

/-- Restrict the Kan extension adjunction along the fully faithful affine presentation. -/
def extendAdj (G : X.Etale ⥤ Y.Etale) [G.IsContinuous X.smallEtaleTopology Y.smallEtaleTopology] :
    extend A G ⊣ G.sheafPushforwardContinuous A X.smallEtaleTopology Y.smallEtaleTopology :=
  (((Scheme.AffineEtale.Spec X ⋙ G).op.lanAdjunction A).comp
    (sheafificationAdjunction Y.smallEtaleTopology A)).restrictFullyFaithful
    ((Functor.FullyFaithful.ofFullyFaithful (Scheme.AffineEtale.sheafEquiv X A).inverse).comp
      (fullyFaithfulSheafToPresheaf _ _)) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

def adjoints (c : continuousChange.{u}) : Adjoints A c :=
  fun f => by
    letI := c f
    exact extendAdj A (change f)

def sliceIso (c : continuousPost.{u}) (f : X ⟶ Y) [hf : Etale f] :
    inverseImage A f ≅ restrict A c f := by
  letI := c f
  letI := continuity.1 f
  exact Adjunction.leftAdjointUniq (adjoints A continuity.1 f)
    ((MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ f hf trivial).sheafPushforwardContinuous
      X.smallEtaleTopology Y.smallEtaleTopology)

def shriekAdj (f : X ⟶ Y) [Etale f] : shriek A f ⊣ inverseImage A f := by
  letI := continuity.2 f
  exact (extendAdj A (post f)).ofNatIsoRight (sliceIso A continuity.2 f).symm

theorem coherence : Specs.GeoVolumeTwo.EtaImages.coherence.{u} := by
  intro A _ c W X Y Z p f g
  ext F U
  let E {S T V : Scheme.{u}} (r : S ⟶ T) (s : T ⟶ V) (t : S ⟶ V) (w : t = r ≫ s) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) r s t w).hom
  simp only [Etale.directComp, Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousComp, Iso.trans_hom, Iso.refl_hom, Category.id_comp, NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp]
  change F.obj.map ((E p f _ rfl).app ((change g).obj U.unop)).op ≫
      F.obj.map ((E (p ≫ f) g _ (Category.assoc ..).symm).app U.unop).op =
    F.obj.map ((change p).map ((E f g _ rfl).app U.unop)).op ≫
      F.obj.map ((E p (f ≫ g) _ rfl).app U.unop).op
  rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp]
  congr 2
  ext
  change _ = ((E p (f ≫ g) _ rfl).app U.unop).left ≫ ((change p).map ((E f g _ rfl).app U.unop)).left
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [E, change]
    · simp [E, change]
  · simp [E, change]

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
def fiberIso (f : X ⟶ Y) (s : Point X Ω) :
    change f ⋙ (Scheme.pointSmallEtale s).fiber ≅ (Scheme.pointSmallEtale (s ≫ f)).fiber :=
  NatIso.ofComponents (fun U => Equiv.toIso
    (show (Over.mk s ⟶ Over.mk (pullback.snd U.hom f)) ≃
      (Over.mk (s ≫ f) ⟶ Over.mk U.hom) from
    { toFun := fun x => Over.homMk (x.left ≫ pullback.fst _ _) (by
        simp only [Over.mk_hom, Over.mk_left, Category.assoc, pullback.condition]
        exact (Category.assoc ..).symm.trans (congrArg (fun a => a ≫ f) (Over.w x)))
      invFun := fun x => Over.homMk (pullback.lift x.left s (Over.w x)) (by simp)
      left_inv := by intro x; ext; apply pullback.hom_ext <;> simp; exact (Over.w x).symm
      right_inv := by intro x; ext; simp })) (by
        intro U V g
        ext x
        apply Over.OverMorphism.ext
        change ((x.left ≫ ((change f).map g).left) ≫ pullback.fst V.hom f) =
          (x.left ≫ pullback.fst U.hom f) ≫ g.left
        simp [change])

def skyIso (f : X ⟶ Y) (s : Point X Ω) :
    (Scheme.pointSmallEtale s).skyscraperSheafFunctor ⋙ direct A continuity.1 f ≅
      (Scheme.pointSmallEtale (s ≫ f)).skyscraperSheafFunctor := by
  let e := Functor.isoWhiskerRight (NatIso.op (fiberIso f s).symm)
    (piConst.flip : (Type u)ᵒᵖ ⥤ A ⥤ A)
  refine NatIso.ofComponents (fun M => (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerRight e ((evaluation _ _).obj M))) ?_
  intro M N h
  ext U
  exact (e.hom.app U).naturality h

def inverseFiber (f : X ⟶ Y) (s : Point X Ω) :
    inverseImage A f ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
      (Scheme.pointSmallEtale (s ≫ f)).sheafFiber :=
  (conjugateIsoEquiv (Scheme.pointSmallEtale (s ≫ f)).skyscraperSheafAdjunction
    ((adjoints A continuity.1 f).comp (Scheme.pointSmallEtale s).skyscraperSheafAdjunction)).symm
      (skyIso A f s).symm

section Dual
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u} D] {ι : Type u}
    {L : C ⥤ D} {R : D ⥤ C} {P : ι → C ⥤ D} {Q : ι → D ⥤ C}
    (a : L ⊣ R) (b : ∀ i, P i ⊣ Q i) (π : ∀ i, R ⟶ Q i)

/-- Pointwise products of right adjoints correspond to coproducts of left adjoints. -/
def dualCoproduct [HasCoproducts.{u} D]
    (h : ∀ M, IsLimit (Fan.mk (R.obj M) (fun i => (π i).app M))) :
    L ≅ ∐ P := by
  let j := fun i => (conjugateEquiv a (b i)).symm (π i)
  let t : Cofan P := Cofan.mk L j
  have w (X : C) (M : D) (i : ι) (k : L.obj X ⟶ M) :
      (b i).homEquiv X M ((j i).app X ≫ k) =
        a.homEquiv X M k ≫ (π i).app M := by
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    rw [(π i).naturality, ← Category.assoc, ← Category.assoc, unit_conjugateEquiv_symm a (b i) (π i)]
  refine IsColimit.coconePointUniqueUpToIso (s := t) ?_ (colimit.isColimit _)
  apply evaluationJointlyReflectsColimits
  intro X
  refine (Cofan.isColimitMapCoconeEquiv ((evaluation C D).obj X) _ t).symm ?_
  change IsColimit (Cofan.mk (L.obj X) (fun i => (j i).app X) :
    Cofan (fun i => (P i).obj X))
  let d := fun (s : Cofan (fun i => (P i).obj X)) =>
    Fan.mk X (fun i => (b i).homEquiv X s.pt (s.inj i))
  refine Cofan.IsColimit.mk _ (fun s => (a.homEquiv _ _).symm ((h s.pt).lift (d s))) ?_ ?_
  · intro s i
    apply ((b i).homEquiv X s.pt).injective
    rw [cofan_mk_inj, w, Equiv.apply_symm_apply]
    exact (h s.pt).fac (d s) ⟨i⟩
  · intro s m hm
    apply (a.homEquiv X s.pt).injective
    rw [Equiv.apply_symm_apply]
    apply (h s.pt).hom_ext
    rintro ⟨i⟩
    rw [(h s.pt).fac]
    exact (w X s.pt i m).symm.trans (congrArg ((b i).homEquiv X s.pt) (hm i))
end Dual

def liftFiber (f : X ⟶ Y) [Etale f] (s : Point Y Ω) (t : Lifts f s) :
    (Scheme.pointSmallEtale t.val).fiber ⟶ post f ⋙ (Scheme.pointSmallEtale s).fiber where
  app U := ↾fun x => Over.homMk x.left (by
    change x.left ≫ U.hom ≫ f = s
    rw [← Category.assoc]
    exact (congrArg (fun a => a ≫ f) (Over.w x)).trans t.property)
  naturality _ _ _ := by ext x; rfl

/-- A point over the composite factors uniquely through a lift to the intermediate scheme. -/
def splitFiber (f : X ⟶ Y) [Etale f] (s : Point Y Ω) (U : X.Etale) :
    (Σ t : Lifts f s, (Scheme.pointSmallEtale t.val).fiber.obj U) ≃
      (Scheme.pointSmallEtale s).fiber.obj ((post f).obj U) where
  toFun x := (liftFiber f s x.1).app U x.2
  invFun x := ⟨⟨x.left ≫ U.hom, by rw [Category.assoc]; exact Over.w x⟩, Over.homMk x.left rfl⟩
  left_inv := by
    rintro ⟨⟨t, ht⟩, x⟩
    have hx : x.left ≫ U.hom = t := Over.w x
    obtain ⟨l, r, w⟩ := x
    change Spec (.of Ω) ⟶ U.left at l
    change l ≫ U.hom = t at hx
    subst t
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Over.OverMorphism.ext
    rfl
  right_inv := by intro x; rfl

/-- Project onto the factors belonging to one fixed lift. -/
def skyProj (f : X ⟶ Y) [Etale f] (s : Point Y Ω) (t : Lifts f s) :
    (Scheme.pointSmallEtale s).skyscraperSheafFunctor ⋙ restrict A continuity.2 f ⟶
      (Scheme.pointSmallEtale t.val).skyscraperSheafFunctor := by
  let e := Functor.whiskerRight (NatTrans.op (liftFiber f s t))
    (piConst.flip : (Type u)ᵒᵖ ⥤ A ⥤ A)
  exact { app M := ⟨Functor.whiskerRight e ((evaluation _ _).obj M)⟩
          naturality := by intro M N h; ext U; exact (e.app U).naturality h }

def splitProduct {ι : Type u} {B : ι → Type u} {T : Type u}
    (e : (Σ i, B i) ≃ T) (M : A) :
    IsLimit (Fan.mk (∏ᶜ fun _ : T => M)
      (fun i => Pi.map' (fun b : B i => e ⟨i,b⟩) (fun _ => 𝟙 M))) := by
  refine Fan.IsLimit.mk _ (fun s => Pi.lift fun t =>
    s.proj (e.symm t).1 ≫ Pi.π _ (e.symm t).2) ?_ ?_
  · intro s i
    ext b
    simp
    exact congrArg (fun x : Σ i, B i => s.proj x.1 ≫ Pi.π _ x.2) (e.symm_apply_apply ⟨i,b⟩)
  · intro s m hm
    refine Pi.hom_ext (f := fun _ : T => M) m _ ?_
    intro t
    obtain ⟨⟨i,b⟩, rfl⟩ := e.surjective t
    have h := congrArg (fun k => k ≫ Pi.π _ b) (hm i)
    simp at h ⊢
    exact h.trans (congrArg (fun x : Σ i, B i => s.proj x.1 ≫ Pi.π _ x.2) (e.symm_apply_apply ⟨i,b⟩).symm)

def shriekFiber (f : X ⟶ Y) [Etale f] (s : Point Y Ω) :
    shriek A f ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
      ∐ fun t : Lifts f s => ((Scheme.pointSmallEtale t.val).sheafFiber : Sh X A ⥤ A) := by
  letI := continuity.2 f
  refine dualCoproduct ((extendAdj A (post f)).comp
    (Scheme.pointSmallEtale s).skyscraperSheafAdjunction)
    (fun t : Lifts f s => (Scheme.pointSmallEtale t.val).skyscraperSheafAdjunction)
    (skyProj A f s) ?_
  intro M
  apply isLimitOfReflects (sheafToPresheaf X.smallEtaleTopology A)
  apply evaluationJointlyReflectsLimits
  intro U
  let G := sheafToPresheaf X.smallEtaleTopology A ⋙ (evaluation _ _).obj U
  refine (Fan.isLimitMapConeEquiv G _ (Fan.mk _ (fun i => (skyProj A f s i).app M))).symm ?_
  exact splitProduct A (splitFiber f s U.unop) M

omit [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A] [HasLimitsOfSize.{u,u} A] in
lemma coproductLex {C : Type (u+1)} [Category.{u+1} C] {ι : Type u}
    (P : ι → C ⥤ A) [∀ i, PreservesFiniteLimits (P i)]
    [HasExactColimitsOfShape (Discrete ι) A] : PreservesFiniteLimits (∐ P) := by
  have : PreservesFiniteLimits (Discrete.functor P).flip :=
    preservesFiniteLimits_of_evaluation _ (fun i => inferInstanceAs (PreservesFiniteLimits (P i.as)))
  exact preservesFiniteLimits_of_natIso (colimitIsoFlipCompColim (Discrete.functor P)).symm


structure Geom (X : Scheme.{u}) where
  K : Type u
  [field : Field K]
  [closed : IsSepClosed K]
  pt : Point X K
attribute [instance] Geom.field Geom.closed

abbrev fiber (s : Geom X) : Sh X A ⥤ A := (Scheme.pointSmallEtale s.pt).sheafFiber

def StalkTest : Prop := ∀ T : Scheme.{u},
  JointlyReflectIsomorphisms (fun s : Geom T => fiber A s) ∧
    ∀ s : Geom T, PreservesFiniteLimits (fiber A s)

omit [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A] in
lemma lexByStalk (h : StalkTest A) (H : Sh X A ⥤ Sh Y A)
    (w : ∀ s : Geom Y, PreservesFiniteLimits (H ⋙ fiber A s)) :
    PreservesFiniteLimits H := by
  have := (h Y).2
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  exact (h Y).1.jointlyReflectsLimit (fun i => isLimitOfPreserves (H ⋙ fiber A i) hc)

lemma laws (h : StalkTest A) : imageLaws A := by
  refine ⟨fun c => ⟨adjoints A c⟩, ?_, ?_⟩
  · intro X Y f
    have := (adjoints A continuity.1 f).isLeftAdjoint
    refine ⟨lexByStalk A h _ ?_, inferInstance, fun Ω _ _ s => ⟨inverseFiber A f s⟩⟩
    intro s
    have := (h Y).2 ⟨s.K, s.pt ≫ f⟩
    exact preservesFiniteLimits_of_natIso (inverseFiber A f s.pt).symm
  · intro X Y f _
    exact ⟨fun c => ⟨sliceIso A c f⟩, ⟨shriekAdj A f⟩, fun Ω _ _ s => ⟨shriekFiber A f s⟩⟩

lemma exactLaws [AB4OfSize.{u} A] (h : StalkTest A) : exactShriek A := by
  intro X Y f _
  have := (shriekAdj A f).isLeftAdjoint
  have lex : PreservesFiniteLimits (shriek A f) := by
    apply lexByStalk A h
    intro s
    let P := fun t : Lifts f s.pt => fiber A (X := X) ⟨s.K, t.val⟩
    have : ∀ i, PreservesFiniteLimits (P i) := fun i => (h X).2 _
    have := coproductLex A P
    exact preservesFiniteLimits_of_natIso (shriekFiber A f s.pt).symm
  exact ⟨lex, inferInstance, Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (shriekAdj A f)⟩

theorem sets : Specs.GeoVolumeTwo.EtaImages.sets.{u} := by
  apply laws
  intro X
  refine ⟨⟨?_⟩, fun s => inferInstance⟩
  intro F G f h
  exact (EtaStalk.isoSet X f).mpr fun K _ _ s => h ⟨K, s⟩

theorem groups : Specs.GeoVolumeTwo.EtaImages.groups.{u} := by
  have h : StalkTest AddCommGrpCat.{u} := by
    intro X
    refine ⟨⟨?_⟩, fun s => inferInstance⟩
    intro F G f h
    exact (EtaStalk.isoAb X f).mpr fun K _ _ s => h ⟨K, s⟩
  exact ⟨laws _ h, exactLaws _ h⟩

theorem modules : Specs.GeoVolumeTwo.EtaImages.modules.{u} := by
  intro R _
  have h : StalkTest (ModuleCat.{u} R) := by
    intro X
    refine ⟨⟨?_⟩, fun s => inferInstance⟩
    intro F G f h
    exact (EtaStalk.isoMod X R f).mpr fun K _ _ s => h ⟨K, s⟩
  exact ⟨laws _ h, exactLaws _ h⟩

theorem inverseCoherence : Specs.GeoVolumeTwo.EtaImages.inverseCoherence.{u} := by
  intro A _ _ _ c a W X Y Z p f g
  apply (conjugateEquiv ((a g).comp ((a f).comp (a p))) (a (p ≫ f ≫ g))).injective
  rw [← conjugateEquiv_comp _ ((a g).comp (a (p ≫ f))),
      ← conjugateEquiv_comp _ ((a (f ≫ g)).comp (a p)),
      ← conjugateEquiv_comp _ (((a g).comp (a f)).comp (a p)),
      conjugateEquiv_whiskerLeft, conjugateEquiv_associator_hom, conjugateEquiv_whiskerRight]
  simp only [Etale.inverseComp, conjugateIsoEquiv_symm_apply_hom, Equiv.apply_symm_apply]
  rw [Category.assoc ((Functor.associator _ _ _).hom)]
  exact coherence A c p f g

section
variable {B C D E : Type (u+1)} [Category.{u+1} B] [Category.{u+1} C]
  [Category.{u+1} D] [Category.{u+1} E]
  {L : B ⥤ C} {R : C ⥤ B} {M : D ⥤ E} {S : E ⥤ D}
  {G G' : B ⥤ D} {H H' : C ⥤ E}

lemma mateSides (a : L ⊣ R) (b : M ⊣ S) (α : TwoSquare G L M H)
    (i : G' ⟶ G) (j : H ⟶ H') :
    mateEquiv a b ((α.whiskerBottom j).whiskerTop i) =
      ((mateEquiv a b α).whiskerLeft j).whiskerRight i := by
  ext X
  simp [mateEquiv, TwoSquare.whiskerLeft, TwoSquare.whiskerRight, TwoSquare.whiskerBottom,
    TwoSquare.whiskerTop]
end


omit [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A] [HasLimitsOfSize.{u,u} A]
  [HasColimitsOfSize.{u,u} A] in
lemma compApp (c : continuousChange.{u}) {U V W Z : Scheme.{u}}
    (p : U ⟶ V) (f : V ⟶ W) (g : W ⟶ Z) (F : Sh U A)
    (b : U ⟶ W) (d : V ⟶ Z) (e : U ⟶ Z)
    (wb : b = p ≫ f) (wd : d = f ≫ g) (we : e = p ≫ d) :
    (Etale.direct A c g).map ((Etale.directComp A c p f b wb).hom.app F) ≫
      (Etale.directComp A c b g e (by rw [we, wb, wd, Category.assoc])).hom.app F =
    (Etale.directComp A c f g d wd).hom.app ((Etale.direct A c p).obj F) ≫
      (Etale.directComp A c p d e we).hom.app F := by
  subst b d e
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp] using NatTrans.congr_app (coherence A c p f g) F
/-- Take mates and use associativity of direct images on the three paths through the rectangle. -/
theorem rectangles : Specs.GeoVolumeTwo.EtaImages.rectangles.{u} := by
  intro A _ _ _ c a U V W X Y Z p f q g h k m w v r
  unfold Etale.baseChange
  constructor
  · apply (mateEquiv (a p) (a m)).injective
    rw [mateEquiv_vcomp, mateSides, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext F
    simp only [TwoSquare.vComp, TwoSquare.whiskerLeft, TwoSquare.whiskerRight,
      NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.map_comp]
    have u : p ≫ f ≫ h = q ≫ g ≫ h := by rw [← Category.assoc, w, Category.assoc]
    have e₁ := compApp A c p f h F _ _ _ rfl rfl rfl
    have e₂ := compApp A c q g h F _ _ _ w rfl u
    have e₃ := compApp A c q k m F _ _ _ rfl v u
    apply (cancel_mono ((Etale.directComp A c k m _ v).hom.app ((Etale.direct A c q).obj F) ≫
      (Etale.directComp A c q _ _ u).hom.app F)).mp
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← e₂, ← e₃]
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [(Etale.direct A c m).map_id ((Etale.direct A c (q ≫ k)).obj F), Category.id_comp,
      Iso.inv_hom_id_app]
    simp only [Category.comp_id]
    exact e₁
  · apply (mateEquiv ((a k).comp (a q)) ((a h).comp (a f))).injective
    rw [mateEquiv_hcomp, conjugateEquiv_mateEquiv_vcomp _ (a (q ≫ k)),
      mateEquiv_conjugateEquiv_vcomp _ (a (f ≫ h)), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [Etale.inverseComp, conjugateIsoEquiv_symm_apply_hom,
      conjugateIsoEquiv_symm_apply_inv, Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext F
    simp only [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
      NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.map_comp]
    have u : (q ≫ k) ≫ m = q ≫ k ≫ m := Category.assoc ..
    have e₁ := compApp A c p f h F _ _ _ w.symm rfl r.symm
    have e₂ := compApp A c q g h F _ _ _ rfl v.symm u
    have e₃ := compApp A c q k m F _ _ _ rfl rfl u
    apply (cancel_mono ((Etale.direct A c h).map ((Etale.directComp A c p f _ w.symm).hom.app F) ≫
      (Etale.directComp A c (q ≫ g) h ((q ≫ k) ≫ m) (by rw [u, ← v, Category.assoc])).hom.app F)).mp
    simp only [Category.assoc]
    conv_lhs => simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [e₁, e₂]
    simp only [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact e₃.symm

def changeId (T : Scheme.{u}) : change (𝟙 T) ≅ 𝟭 T.Etale :=
  NatIso.ofComponents (fun U =>
    MorphismProperty.Over.isoMk (asIso (pullback.fst U.hom (𝟙 T)))
      (by simpa using pullback.condition (f := U.hom) (g := 𝟙 T))) (by
        intro U V g
        refine MorphismProperty.Over.Hom.ext ?_
        change ((change (𝟙 T)).map g).left ≫ pullback.fst V.hom (𝟙 T) =
          pullback.fst U.hom (𝟙 T) ≫ g.left
        simp [change])

def directId (c : continuousChange.{u}) (T : Scheme.{u}) :
    Etale.direct A c (𝟙 T) ≅ 𝟭 (Sh T A) :=
  letI := c (𝟙 T)
  Functor.sheafPushforwardContinuousId' (changeId T) A _

def inverseId {c : continuousChange.{u}} (a : Adjoints A c) (T : Scheme.{u}) :
    𝟭 (Sh T A) ≅ Etale.inverseImage A (𝟙 T) :=
  (conjugateIsoEquiv (a (𝟙 T)) Adjunction.id).symm (directId A c T)


omit [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A] [HasLimitsOfSize.{u,u} A]
  [HasColimitsOfSize.{u,u} A] in
lemma directUnits (c : continuousChange.{u}) (f : X ⟶ Y) :
    (Etale.directComp A c (𝟙 X) f f (Category.id_comp f).symm).inv =
      (Functor.leftUnitor _).inv ≫ Functor.whiskerRight (directId A c X).inv (Etale.direct A c f) ∧
    (Etale.directComp A c f (𝟙 Y) f (Category.comp_id f).symm).inv =
      (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft (Etale.direct A c f) (directId A c Y).inv := by
  constructor <;> ext F U <;>
    simp only [Etale.directComp, directId, Functor.sheafPushforwardContinuousComp',
      Functor.sheafPushforwardContinuousComp, Functor.sheafPushforwardContinuousId',
      Functor.sheafPushforwardContinuousId, Iso.trans_inv, Iso.refl_inv,
      NatTrans.id_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp, NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.rightUnitor_inv_app] <;>
    erw [Category.comp_id] <;> (conv_rhs => erw [Category.id_comp])
  · change F.obj.map (((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
      (𝟙 X) f f (Category.id_comp f).symm).inv.app U.unop).op) =
      F.obj.map (((changeId X).hom.app ((change f).obj U.unop)).op)
    congr 2
    ext
    apply pullback.hom_ext <;> simp [changeId, change, pullback.condition]
  · change F.obj.map (((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
      f (𝟙 Y) f (Category.comp_id f).symm).inv.app U.unop).op) =
      F.obj.map (((change f).map ((changeId Y).hom.app U.unop)).op)
    congr 2
    ext
    apply pullback.hom_ext <;> simp [changeId, change]

omit [HasLimitsOfSize.{u,u} A] in
lemma inverseUnits {c : continuousChange.{u}} (a : Adjoints A c) (f : X ⟶ Y) :
    (Etale.inverseComp (c := c) a (𝟙 X) f f (Category.id_comp f).symm).inv =
      Functor.whiskerLeft (Etale.inverseImage A f) (inverseId A (c := c) a X).inv ≫
        (Functor.rightUnitor _).hom ∧
    (Etale.inverseComp (c := c) a f (𝟙 Y) f (Category.comp_id f).symm).inv =
      Functor.whiskerRight (inverseId A (c := c) a Y).inv (Etale.inverseImage A f) ≫
        (Functor.leftUnitor _).hom := by
  constructor
  · apply (conjugateEquiv (a f) ((a f).comp (a (𝟙 X)))).injective
    rw [← conjugateEquiv_comp _ ((a f).comp Adjunction.id), conjugateEquiv_rightUnitor_hom,
      conjugateEquiv_whiskerLeft]
    simp only [Etale.inverseComp, inverseId, conjugateIsoEquiv_symm_apply_inv, Equiv.apply_symm_apply]
    exact (directUnits A c f).1
  · apply (conjugateEquiv (a f) ((a (𝟙 Y)).comp (a f))).injective
    rw [← conjugateEquiv_comp _ (Adjunction.id.comp (a f)), conjugateEquiv_leftUnitor_hom,
      conjugateEquiv_whiskerRight]
    simp only [Etale.inverseComp, inverseId, conjugateIsoEquiv_symm_apply_inv, Equiv.apply_symm_apply]
    exact (directUnits A c f).2
end GeoVolumeTwo.EtaImages
