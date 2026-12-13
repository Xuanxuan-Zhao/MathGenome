import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicFunctor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open SchemeFoundations.LineBundles
open GeoVolumeTwo.Rigid

universe u
noncomputable section
namespace GeoVolumeTwo.PicFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev Pair : Specs.GeoVolumeTwo.PicFunctor.PairType.{u} := @GeoVolumeTwo.Rigid.Pair.{u}
abbrev PicRigid : Specs.GeoVolumeTwo.PicFunctor.PicRigidType.{u} := @GeoVolumeTwo.Rigid.PicRigid.{u}
abbrev classOfPair : Specs.GeoVolumeTwo.PicFunctor.classOfPairType.{u} := @GeoVolumeTwo.Rigid.classOfPair.{u}
abbrev product : Specs.GeoVolumeTwo.PicFunctor.productType.{u} := @GeoVolumeTwo.Rigid.product.{u}
abbrev pull : Specs.GeoVolumeTwo.PicFunctor.pullType.{u} := @GeoVolumeTwo.Rigid.pull.{u}
abbrev lineClass : Specs.GeoVolumeTwo.PicFunctor.lineClassType.{u} := @GeoVolumeTwo.Rigid.lineClass.{u}
abbrev Representation : Specs.GeoVolumeTwo.PicFunctor.RepresentationType.{u} := @GeoVolumeTwo.Rigid.Representation.{u}

section Scalars
variable {Y Z : Scheme.{u}}

private abbrev res (U : Y.Opens) := Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op

private def scale (M : Y.Modules) (a : Γ(Y, ⊤)) : M ⟶ M where
  val :=
    { app := fun U => by
        letI : CommRing (Y.ringCatSheaf.obj.obj U) :=
          inferInstanceAs (CommRing (Y.presheaf.obj U))
        exact ModuleCat.ofHom
          (LinearMap.lsmul (Y.ringCatSheaf.obj.obj U) (M.val.obj U) (res U.unop a))
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have h : res U.unop ≫ Y.presheaf.map i = res V.unop := by
          unfold res
          rw [← Y.presheaf.map_comp]
          rfl
        have h' := congrArg (fun k : Γ(Y, ⊤) ⟶ Γ(Y, V.unop) => k a) h
        have h'' := M.val.map_smul i (res U.unop a) x
        rw [CommRingCat.comp_apply] at h'
        exact (h''.trans (congrArg (fun b : Y.ringCatSheaf.obj.obj V =>
          b • (M.val.map i x : M.val.obj V)) h')).symm }

private lemma scale_comp (M : Y.Modules) (a b : Γ(Y, ⊤)) (h : b * a = 1) :
    scale M a ≫ scale M b = 𝟙 M := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change res U b • (res U a • x) = x
  rw [← mul_smul, ← map_mul, h, map_one, one_smul]

private lemma scale_nat {M N : Y.Modules} (a : Γ(Y, ⊤)) (i : M ⟶ N) :
    scale M a ≫ i = i ≫ scale N a := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  exact i.app_smul (res U a) x

private lemma scale_pull (g : Z ⟶ Y) (M : Y.Modules) (a : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback g).map (scale M a) =
      scale _ (g.appTop a) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  apply (adj.homEquiv M _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine (adj.unit.naturality (scale M a)).symm.trans ?_
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change pullbackSection g (res U a • x) =
    res (g ⁻¹ᵁ U) (g.appTop a) • pullbackSection g x
  have h : g.app U (res U a) = res (g ⁻¹ᵁ U) (g.appTop a) := by
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (g.naturality (homOfLE (le_top : U ≤ ⊤)).op)) a
  rw [← h]
  exact (adj.unit.app M).app_smul (res U a) x

private def coeff (i : unit Y ⟶ unit Y) : Γ(Y, ⊤) := i.app ⊤ (1 : Γ(Y, ⊤))

private lemma coeff_action (i : unit Y ⟶ unit Y) (U : Y.Opens) (a : Γ(Y, U)) :
    i.app U a = (res U (coeff i) * a : Γ(Y, U)) := by
  have h : res U (coeff i) = i.app U (res U 1) := by
    exact ConcreteCategory.congr_hom
      (i.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op).symm (1 : Γ(Y, ⊤))
  rw [map_one] at h
  rw [h, mul_comm]
  have t := i.app_smul a (1 : Γ(Y, U))
  change i.app U (a * 1 : Γ(Y, U)) = _ at t
  rwa [mul_one] at t

private lemma scale_unit (i : unit Y ⟶ unit Y) : scale (unit Y) (coeff i) = i := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  exact (coeff_action i U x).symm

private lemma coeff_mul (i j : unit Y ⟶ unit Y) (h : i ≫ j = 𝟙 _) :
    coeff j * coeff i = 1 := by
  have t := coeff_action j ⊤ (coeff i)
  have ht : res (⊤ : Y.Opens) = 𝟙 _ := Y.presheaf.map_id _
  rw [ht, CommRingCat.id_apply] at t
  refine Eq.trans t.symm ?_
  change coeff (i ≫ j) = 1
  rw [h]
  rfl

private def extendUnit (p : Z ⟶ Y) (M : Z.Modules) (i : unit Y ≅ unit Y) : M ≅ M where
  hom := scale M (p.appTop (coeff i.hom))
  inv := scale M (p.appTop (coeff i.inv))
  hom_inv_id := scale_comp _ _ _ (by rw [← map_mul, coeff_mul _ _ i.hom_inv_id, map_one])
  inv_hom_id := scale_comp _ _ _ (by rw [← map_mul, coeff_mul _ _ i.inv_hom_id, map_one])

private lemma extendUnit_frame (p : Z ⟶ Y) (s : Y ⟶ Z) (h : s ≫ p = 𝟙 _)
    (M : Z.Modules) (i : unit Y ≅ unit Y)
    (b : (Scheme.Modules.pullback s).obj M ⟶ unit Y) :
    (Scheme.Modules.pullback s).map (extendUnit p M i).hom ≫ b = b ≫ i.hom := by
  change (Scheme.Modules.pullback s).map (scale M _) ≫ b = _
  rw [scale_pull, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h, Scheme.Hom.id_appTop,
    CommRingCat.id_apply, scale_nat, scale_unit]

end Scalars

variable {S : Scheme.{u}} {X : Over S} {e : Over.mk (𝟙 S) ⟶ X} {T U V : Over S}

/-- Any mismatch of frames can be corrected by a unit pulled back from the test scheme. -/
theorem sameClass {A B : Rigid.Pair e T} (i : A.line.val ≅ B.line.val) :
    Rigid.classOfPair A = Rigid.classOfPair B := by
  let d := B.frame.symm ≪≫ ((Scheme.Modules.pullback (mark e T)).mapIso i).symm ≪≫ A.frame
  apply Quotient.sound (s := relation e T)
  refine ⟨i ≪≫ extendUnit (proj X T) B.line.val d, ?_⟩
  rw [Iso.trans_hom, Functor.map_comp, Category.assoc,
    extendUnit_frame _ _ (mark_proj e T)]
  simp [d]

def forgetFrame (a : Rigid.PicRigid e T) : GeoVolumeTwo.Pic (space X T) :=
  Quotient.lift (s := relation e T) (fun A => GeoVolumeTwo.picClass A.line)
    (by
      rintro A B ⟨i,_⟩
      exact Quotient.sound ⟨i⟩) a

theorem forget_injective : Function.Injective (forgetFrame (e := e) (T := T)) := by
  intro a b
  refine Quotient.inductionOn₂ (s₁ := relation e T) (s₂ := relation e T) a b ?_
  intro A B h
  obtain ⟨i⟩ := Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _)
    (a := A.line) (b := B.line) h
  exact sameClass i

theorem forget_pull (f : U ⟶ T) (a : Rigid.PicRigid e T) :
    forgetFrame (Rigid.pull f a) = pullbackPicClass (testMap X f) (forgetFrame a) := by
  change pullbackPicClass (testMap X f)
    (forgetFrame (Rigid.classOfPair (Quotient.out (s := relation e T) a))) = _
  unfold Rigid.classOfPair
  rw [Quotient.out_eq]

theorem forget_product (a b : Rigid.PicRigid e T) :
    forgetFrame (Rigid.product a b) = forgetFrame a * forgetFrame b := by
  change forgetFrame (Rigid.classOfPair (Quotient.out (s := relation e T) a)) *
    forgetFrame (Rigid.classOfPair (Quotient.out (s := relation e T) b)) = _
  unfold Rigid.classOfPair
  rw [Quotient.out_eq, Quotient.out_eq]

theorem onPairs : Specs.GeoVolumeTwo.PicFunctor.onPairs.{u} := by
  intro S X e T U f A B
  constructor
  · apply forget_injective
    rw [forget_pull]
    rfl
  · apply forget_injective
    rw [forget_product]
    rfl

theorem functorial : Specs.GeoVolumeTwo.PicFunctor.functorial.{u} := by
  intro S X e T U V f g a
  have hi : testMap X (𝟙 T) = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [testMap, proj]
  have hc : testMap X (g ≫ f) = testMap X g ≫ testMap X f := by
    apply pullback.hom_ext <;> simp [testMap, proj]
  constructor
  · apply forget_injective
    rw [forget_pull, hi, pullbackPicClass_id]
  · apply forget_injective
    rw [forget_pull, forget_pull, forget_pull, hc, pullbackPicClass_comp]

/-- The presheaf on the entire slice. -/
def presheaf (e : Over.mk (𝟙 S) ⟶ X) : (Over S)ᵒᵖ ⥤ Type (u+1) where
  obj T := Rigid.PicRigid e T.unop
  map f := ↾(Rigid.pull f.unop)
  map_id T := by
    ext a
    exact (functorial (𝟙 T.unop) (𝟙 T.unop) a).1
  map_comp f g := by
    ext a
    exact (functorial f.unop g.unop a).2

theorem pull_product (f : U ⟶ T) (a b : Rigid.PicRigid e T) :
    Rigid.pull f (Rigid.product a b) = Rigid.product (Rigid.pull f a) (Rigid.pull f b) := by
  apply forget_injective
  rw [forget_pull, forget_product, forget_product, forget_pull, forget_pull]
  exact map_mul (pullbackPic (testMap X f)) _ _

theorem forget_lineClass (e : Over.mk (𝟙 S) ⟶ X) (T : Over S) (L : LineBundle (space X T)) :
    forgetFrame (Rigid.lineClass e T L) = GeoVolumeTwo.picClass L *
      pullbackPicClass (proj X T) (pullbackPicClass (mark e T) (GeoVolumeTwo.picClass L))⁻¹ :=
  rfl

theorem pull_lineClass (e : Over.mk (𝟙 S) ⟶ X) (f : U ⟶ T) (L : LineBundle (space X T)) :
    Rigid.pull f (Rigid.lineClass e T L) =
      Rigid.lineClass e U (pullbackLineBundle (testMap X f) L) := by
  apply forget_injective
  rw [forget_pull, forget_lineClass, forget_lineClass]
  have hp : testMap X f ≫ proj X T = proj X U ≫ f.left := pullback.lift_snd _ _ _
  have hi (b : GeoVolumeTwo.Pic T.left) :
      pullbackPicClass f.left b⁻¹ = (pullbackPicClass f.left b)⁻¹ :=
    map_inv (pullbackPic f.left) b
  have hm (a b : GeoVolumeTwo.Pic (space X T)) :
      pullbackPicClass (testMap X f) (a * b) =
        pullbackPicClass (testMap X f) a * pullbackPicClass (testMap X f) b :=
    map_mul (pullbackPic (testMap X f)) a b
  rw [hm]
  change pullbackPicClass (testMap X f) (GeoVolumeTwo.picClass L) *
    pullbackPicClass (testMap X f) (pullbackPicClass (proj X T) _) =
      pullbackPicClass (testMap X f) (GeoVolumeTwo.picClass L) *
        pullbackPicClass (proj X U)
          (pullbackPicClass (mark e U) (pullbackPicClass (testMap X f) (GeoVolumeTwo.picClass L)))⁻¹
  rw [← pullbackPicClass_comp, hp, pullbackPicClass_comp, hi,
    ← pullbackPicClass_comp (mark e U), mark_testMap, pullbackPicClass_comp]

theorem classify_eq_pull {P : Over S} (R : Rigid.Representation e P) (g : T ⟶ P) :
    R.classify T g = Rigid.classOfPair (pullPair g R.universal) := by
  simpa only [Category.comp_id, R.identity, (onPairs g R.universal R.universal).1]
    using R.natural g (𝟙 P)

end GeoVolumeTwo.PicFunctor
