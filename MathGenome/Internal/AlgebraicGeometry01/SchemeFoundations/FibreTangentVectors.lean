import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FibreTangentVectors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BaseChangeDifferentials
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Batteries.Tactic.OpenPrivate

/-! The tangent space of a scheme morphism via lifts to the fibre over dual numbers. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open Specs.SchemeFoundations.FibreTangentVectors
open scoped TensorProduct

universe u

namespace SchemeFoundations.FibreTangentVectors

noncomputable section

set_option backward.isDefEq.respectTransparency false

private instance {K : CommRingCat.{u}} [IsLocalRing K] : IsLocalRing (DualNumbers K) :=
  IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun a b hab => by
    simpa only [TrivSqZeroExt.isUnit_iff_isUnit_fst] using
      (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := a.fst) (b := b.fst)
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hab))

private instance {K : CommRingCat.{u}} [IsLocalRing K] : IsLocalHom (reduction (K := K)).hom where
  map_nonunit _ := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr

private theorem reduction_constant {K : CommRingCat.{u}} :
    constant ≫ reduction = 𝟙 K := by
  ext a
  rfl

private abbrev fromLocal {Y : Scheme.{u}} (y : Y) {R : CommRingCat.{u}}
    (j : Y.presheaf.stalk y ⟶ R) : Spec R ⟶ Y :=
  Spec.map j ≫ Y.fromSpecStalk y

private lemma fromLocal_injective {Y : Scheme.{u}} (y : Y) {R : CommRingCat.{u}} [IsLocalRing R]
    {j j' : Y.presheaf.stalk y ⟶ R} [IsLocalHom j.hom] [IsLocalHom j'.hom]
    (h : fromLocal y j = fromLocal y j') : j = j' := by
  have he := (SpecToEquivOfLocalRing Y R).symm.injective
    (a₁ := ⟨y, j, inferInstance⟩) (a₂ := ⟨y, j', inferInstance⟩) h
  obtain ⟨_, he⟩ := SpecToEquivOfLocalRing_eq_iff.mp he
  simpa using he

private lemma fromLocal_exists {Y : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
    (y : Y) (t : Spec R ⟶ Y) (h : t (closedPoint R) = y) :
    ∃ j : Y.presheaf.stalk y ⟶ R, IsLocalHom j.hom ∧ t = fromLocal y j := by
  subst y
  exact ⟨Scheme.stalkClosedPointTo t, inferInstance,
    (Scheme.Spec_stalkClosedPointTo_fromSpecStalk t).symm⟩

private lemma fromLocal_precomp {Y : Scheme.{u}} (y : Y) {R T : CommRingCat.{u}}
    (j : Y.presheaf.stalk y ⟶ R) (k : R ⟶ T) :
    Spec.map k ≫ fromLocal y j = fromLocal y (j ≫ k) := by
  simp only [fromLocal, Spec.map_comp, Category.assoc]

private lemma fromLocal_postcomp {Y Z : Scheme.{u}} (g : Y ⟶ Z) (y : Y) {R : CommRingCat.{u}}
    (j : Y.presheaf.stalk y ⟶ R) :
    fromLocal y j ≫ g = fromLocal (g y) (g.stalkMap y ≫ j) := by
  simp only [fromLocal, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]

private instance localLift_isLocal {A B K : CommRingCat.{u}} [IsLocalRing K] {a : A ⟶ B} {r : B ⟶ K}
    [IsLocalHom r.hom] (j : RingLifts a r) : IsLocalHom j.val.hom where
  map_nonunit b hb := IsLocalHom.map_nonunit (f := r.hom) b <| by
    have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom j.prop.1) b
    change (j.val b).fst = r b at he
    rw [← he]
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hb

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)

private abbrev baseLift : Spec (CommRingCat.of (DualNumbers (X.residueField x))) ⟶
    Spec (S.residueField (f x)) := Spec.map (f.residueFieldMap x ≫ constant)

private lemma baseLift_comp :
    baseLift f x ≫ S.fromSpecResidueField (f x) =
      fromLocal (f x) (f.stalkMap x ≫ X.residue x ≫ constant) := by
  simp only [baseLift, Scheme.fromSpecResidueField, fromLocal, ← Spec.map_comp,
    ← Category.assoc, Scheme.residue_residueFieldMap]

private instance residue_isLocal : IsLocalHom (X.residue x).hom := by
  change IsLocalHom (IsLocalRing.residue (X.presheaf.stalk x))
  infer_instance

private instance comp_isLocal {A B C : CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ C)
    [IsLocalHom a.hom] [IsLocalHom b.hom] : IsLocalHom (a ≫ b).hom := by
  rw [CommRingCat.hom_comp]
  infer_instance

private lemma fibreLift_injective {t t' : TangentLifts f x}
    (h : t.val ≫ f.fiberι (f x) = t'.val ≫ f.fiberι (f x)) : t = t' := by
  apply Subtype.ext
  apply pullback.hom_ext h
  exact t.prop.2.trans t'.prop.2.symm

private def liftFromStalk (j : StalkRingLifts f x) : TangentLifts f x := by
  have hp : fromLocal x j.val ≫ f = baseLift f x ≫ S.fromSpecResidueField (f x) := by
    rw [fromLocal_postcomp, j.prop.2, baseLift_comp]
  let t : Spec (CommRingCat.of (DualNumbers (X.residueField x))) ⟶ f.fiber (f x) :=
    pullback.lift (fromLocal x j.val) (baseLift f x) hp
  refine ⟨t, ?_, pullback.lift_snd ..⟩
  apply pullback.hom_ext
  · change (Spec.map reduction ≫ t) ≫ f.fiberι (f x) = _
    rw [Category.assoc, show t ≫ f.fiberι (f x) = fromLocal x j.val from pullback.lift_fst ..,
      fromLocal_precomp, j.prop.1]
    exact (f.asFiberHom_fiberι x).symm
  · change (Spec.map reduction ≫ t) ≫ f.fiberToSpecResidueField (f x) = _
    rw [Category.assoc, show t ≫ f.fiberToSpecResidueField (f x) = baseLift f x from
      pullback.lift_snd ..]
    change Spec.map reduction ≫ baseLift f x =
      f.asFiberHom x ≫ f.fiberToSpecResidueField (f x)
    simpa only [baseLift, ← Spec.map_comp, Category.assoc, reduction_constant, Category.comp_id]
      using (f.asFiberHom_fiberToSpecResidueField x).symm

private lemma liftFromStalk_projection (j : StalkRingLifts f x) :
    (liftFromStalk f x j).val ≫ f.fiberι (f x) = fromLocal x j.val :=
  pullback.lift_fst ..

private lemma liftFromStalk_bijective : Function.Bijective (liftFromStalk f x) := by
  constructor
  · intro j j' h
    apply Subtype.ext
    apply fromLocal_injective x
    rw [← liftFromStalk_projection f x j, ← liftFromStalk_projection f x j', h]
  · intro t
    let tx := t.val ≫ f.fiberι (f x)
    have htx : Spec.map reduction ≫ tx = X.fromSpecResidueField x := by
      dsimp only [tx]
      rw [ ← Category.assoc, t.prop.1, f.asFiberHom_fiberι]
    have hx : tx (closedPoint (DualNumbers (X.residueField x))) = x := by
      have he := congrArg (fun g : Spec (X.residueField x) ⟶ X =>
        g (closedPoint (X.residueField x))) htx
      change tx (Spec.map reduction (closedPoint (X.residueField x))) =
        X.fromSpecResidueField x (closedPoint (X.residueField x)) at he
      simpa only [Spec_closedPoint, Scheme.fromSpecResidueField_apply] using he
    obtain ⟨j, hj, he⟩ := fromLocal_exists x tx hx
    let _ := hj
    have hred : j ≫ reduction = X.residue x := by
      apply fromLocal_injective x
      rw [← fromLocal_precomp, ← he]
      exact htx
    have hbase : f.stalkMap x ≫ j = f.stalkMap x ≫ X.residue x ≫ constant := by
      have hloc : IsLocalHom (f.stalkMap x ≫ X.residue x ≫ constant).hom := by
        constructor
        intro b hb
        exact IsLocalHom.map_nonunit (f := (f.stalkMap x ≫ X.residue x).hom) b
          (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hb)
      have : IsLocalHom (f.stalkMap x ≫ j).hom := comp_isLocal (f.stalkMap x) j
      apply fromLocal_injective (j := f.stalkMap x ≫ j)
        (j' := f.stalkMap x ≫ X.residue x ≫ constant) (f x)
      rw [← fromLocal_postcomp, ← he, ← baseLift_comp]
      dsimp only [tx]
      rw [ Category.assoc, Scheme.Hom.fiber_fac, ← Category.assoc, t.prop.2]
    let j' : StalkRingLifts f x := ⟨j, hred, hbase⟩
    refine ⟨j', fibreLift_injective f x ?_⟩
    exact (liftFromStalk_projection f x j').trans he.symm

private def tangentLocalEquiv : TangentLifts f x ≃ StalkRingLifts f x :=
  (Equiv.ofBijective _ (liftFromStalk_bijective f x)).symm

private lemma tangentLocalEquiv_projection (t : TangentLifts f x) :
    t.val ≫ f.fiberι (f x) = fromLocal x (tangentLocalEquiv f x t).val := by
  rw [← liftFromStalk_projection]
  exact congrArg (fun l : TangentLifts f x => l.val ≫ f.fiberι (f x))
    ((tangentLocalEquiv f x).symm_apply_apply t).symm

section RingLifts

variable {A B K : CommRingCat.{u}} (a : A ⟶ B) (r : B ⟶ K)

private lemma lift_fst (j : RingLifts a r) (b : B) : (j.val b).fst = r b :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom j.prop.1) b

private lemma lift_snd_base (j : RingLifts a r) (b : A) : (j.val (a b)).snd = 0 :=
  congrArg TrivSqZeroExt.snd
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom j.prop.2) b)

private lemma ringLift_ext {j j' : RingLifts a r}
    (h : ∀ b, (j.val b).snd = (j'.val b).snd) : j = j' := by
  apply Subtype.ext
  apply ConcreteCategory.ext_apply
  intro b
  exact TrivSqZeroExt.ext (by rw [lift_fst, lift_fst]) (h b)

private abbrev coefficientModule : ModuleCat B :=
  letI : Algebra B K := r.hom.toAlgebra
  ModuleCat.of B K

private lemma lift_snd_mul (j : RingLifts a r) (b c : B) :
    (j.val (b * c)).snd = r b * (j.val c).snd + r c * (j.val b).snd := by
  simp only [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul]
  rw [lift_fst a r j b, lift_fst a r j c]

private def liftDerivation (j : RingLifts a r) : (coefficientModule r).Derivation a :=
  ModuleCat.Derivation.mk (fun b => (j.val b).snd)
    (fun b b' => by rw [map_add]; rfl)
    (lift_snd_mul a r j)
    (lift_snd_base a r j)

private def derivationLift (D : (coefficientModule r).Derivation a) : RingLifts a r := by
  let j : B →+* DualNumbers K :=
    { toFun := fun b => ⟨r b, D.d b⟩
      map_one' := by
        apply TrivSqZeroExt.ext
        · exact map_one r.hom
        · change D.d 1 = 0
          simpa only [map_one] using D.d_map (1 : A)
      map_zero' := by
        apply TrivSqZeroExt.ext
        · exact map_zero r.hom
        · change D.d 0 = 0
          simpa only [map_zero] using D.d_map (0 : A)
      map_add' := fun b b' => TrivSqZeroExt.ext (map_add r.hom b b') (D.d_add b b')
      map_mul' := fun b b' => by
        refine TrivSqZeroExt.ext ?_ ?_
        · exact map_mul r.hom b b'
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk,
            op_smul_eq_smul, smul_eq_mul]
          exact D.d_mul b b'  }
  refine ⟨CommRingCat.ofHom j, ?_, ?_⟩
  · exact ConcreteCategory.ext_apply (fun _ => rfl)
  · apply ConcreteCategory.ext_apply
    intro b
    refine TrivSqZeroExt.ext ?_ ?_
    · rfl
    · exact D.d_map b

open private differentialStalkComparison differentialStalkComparison_d
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials

private def differentialLinearEquiv (f : X ⟶ S) (x : X) :
    DifferentialStalk f x ≃ₗ[X.presheaf.stalk x]
      CommRingCat.KaehlerDifferential (f.stalkMap x) :=
  (differentialStalkComparison f x).toLinearEquiv

private def liftDerivationFromLinearMap
    (k : CommRingCat.KaehlerDifferential a ⟶ coefficientModule r) :
    (coefficientModule r).Derivation a :=
  letI : Algebra B K := r.hom.toAlgebra
  let D := CommRingCat.KaehlerDifferential.D a
  let k' : CommRingCat.KaehlerDifferential a →ₗ[B] K := k.hom
  ModuleCat.Derivation.mk (fun b => k (D.d b))
    (fun b c => by rw [D.d_add, map_add])
    (fun b c => by
      rw [D.d_mul, map_add]
      exact congrArg₂ (· + ·) (k'.map_smul b (D.d c)) (k'.map_smul c (D.d b)))
    (fun b => by rw [D.d_map, map_zero])

private def linearMapEquiv : RingLifts a r ≃
    (CommRingCat.KaehlerDifferential a ⟶ coefficientModule r) where
  toFun j := (liftDerivation a r j).desc
  invFun k := derivationLift a r (liftDerivationFromLinearMap a r k)
  left_inv j := by
    apply ringLift_ext a r
    intro b
    exact (liftDerivation a r j).desc_d b
  right_inv k := by
    apply CommRingCat.KaehlerDifferential.ext
    intro b
    exact (liftDerivation a r (derivationLift a r (liftDerivationFromLinearMap a r k))).desc_d b

private def ringDifferentialDualEquiv (f : X ⟶ S) (x : X) :
    StalkRingLifts f x ≃ DifferentialDual f x :=
  letI : Algebra (X.presheaf.stalk x) (X.residueField x) := (X.residue x).hom.toAlgebra
  (linearMapEquiv (f.stalkMap x) (X.residue x)).trans
    (ModuleCat.homEquiv.trans
      ((differentialLinearEquiv f x).arrowCongr (LinearEquiv.refl _ _)).symm.toEquiv) |>.trans
    (LinearMap.liftBaseChangeEquiv _).toEquiv

private lemma ringDifferentialDualEquiv_apply (f : X ⟶ S) (x : X)
    (j : StalkRingLifts f x) (m : DifferentialStalk f x) :
    letI : Algebra (X.presheaf.stalk x) (X.residueField x) := (X.residue x).hom.toAlgebra
    ringDifferentialDualEquiv f x j (1 ⊗ₜ[(X.presheaf.stalk x)] m) =
      (liftDerivation (f.stalkMap x) (X.residue x) j).desc (differentialLinearEquiv f x m) := by
  let _ : Algebra (X.presheaf.stalk x) (X.residueField x) := (X.residue x).hom.toAlgebra
  exact LinearMap.liftBaseChange_one_tmul _ _ _

private lemma ringDifferentialDualEquiv_apply_d (f : X ⟶ S) (x : X)
    (j : StalkRingLifts f x) (U : X.Opens) (hx : x ∈ U) (b : Γ(X, U)) :
    letI : Algebra (X.presheaf.stalk x) (X.residueField x) := (X.residue x).hom.toAlgebra
    ringDifferentialDualEquiv f x j (1 ⊗ₜ[(X.presheaf.stalk x)]
      (Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentials f).presheaf.germ U x hx
        ((Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferential f).d b)) =
      (j.val (X.presheaf.germ U x hx b)).snd := by
  rw [ringDifferentialDualEquiv_apply]
  change (liftDerivation (f.stalkMap x) (X.residue x) j).desc
    ((differentialStalkComparison f x).hom _) = _
  rw [differentialStalkComparison_d]
  exact (liftDerivation (f.stalkMap x) (X.residue x) j).desc_d _

end RingLifts

private def tangentIdentification : TangentIdentification f x := by
  let e := (tangentLocalEquiv f x).trans (ringDifferentialDualEquiv f x)
  let G := e.addCommGroup
  letI := G
  let M := (e.addEquiv).module (X.residueField x)
  letI := M
  let E : TangentLifts f x ≃ₗ[X.residueField x] DifferentialDual f x :=
    (e.addEquiv).linearEquiv _
  have he (t : TangentLifts f x) (U : X.Opens) (hx : x ∈ U) (b : Γ(X, U)) :=
    ringDifferentialDualEquiv_apply_d f x (tangentLocalEquiv f x t) U hx b
  have hzero (b : X.presheaf.stalk x) : (((tangentLocalEquiv f x) 0).val b).snd = 0 := by
    obtain ⟨U, hx, b, rfl⟩ := X.presheaf.exists_germ_eq b
    rw [← he 0]
    change E 0 _ = 0
    rw [map_zero, LinearMap.zero_apply]
  refine ⟨tangentLocalEquiv f x, tangentLocalEquiv_projection f x, G, M, E, he,
    ⟨hzero, ?_, ?_⟩, ?_⟩
  · intro t t' b
    obtain ⟨U, hx, b, rfl⟩ := X.presheaf.exists_germ_eq b
    rw [← he (t + t'), ← he t, ← he t']
    change E (t + t') _ = E t _ + E t' _
    rw [map_add, LinearMap.add_apply]
  · intro c t b
    obtain ⟨U, hx, b, rfl⟩ := X.presheaf.exists_germ_eq b
    rw [← he (c • t), ← he t]
    change E (c • t) _ = c * E t _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  · have hj : ((tangentLocalEquiv f x) 0).val = X.residue x ≫ constant := by
      apply ConcreteCategory.ext_apply
      intro b
      exact TrivSqZeroExt.ext (lift_fst _ _ _ b) (hzero b)
    apply pullback.hom_ext
    · change (0 : TangentLifts f x).val ≫ f.fiberι (f x) =
        (Spec.map constant ≫ f.asFiberHom x) ≫ f.fiberι (f x)
      rw [tangentLocalEquiv_projection, hj, ← fromLocal_precomp, Category.assoc,
        f.asFiberHom_fiberι]
      rfl
    · change (0 : TangentLifts f x).val ≫ f.fiberToSpecResidueField (f x) =
        (Spec.map constant ≫ f.asFiberHom x) ≫ f.fiberToSpecResidueField (f x)
      rw [(0 : TangentLifts f x).prop.2, Category.assoc, f.asFiberHom_fiberToSpecResidueField,
        Spec.map_comp]

theorem tangent_dual : Specs.SchemeFoundations.FibreTangentVectors.tangent_dual.{u} :=
  fun f x => ⟨tangentIdentification f x⟩

private lemma fromLocal_affine {Y : Scheme.{u}} (y : Y) {A R : CommRingCat.{u}}
    (g : Y ⟶ Spec A) (j : Y.presheaf.stalk y ⟶ R) :
    fromLocal y j ≫ g =
      Spec.map ((Scheme.ΓSpecIso A).inv ≫ g.appTop ≫ Y.presheaf.germ ⊤ y trivial ≫ j) := by
  have h : Y.fromSpecStalk y ≫ g =
      Spec.map ((Scheme.ΓSpecIso A).inv ≫ g.appTop ≫ Y.presheaf.germ ⊤ y trivial) := by
    calc
      _ = Y.fromSpecStalk y ≫ g ≫ (Spec A).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso A).inv := by
        simp only [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
      _ = (Y.fromSpecStalk y ≫ Y.toSpecΓ) ≫
          Spec.map g.appTop ≫ Spec.map (Scheme.ΓSpecIso A).inv := by
        rw [← Category.assoc g, Scheme.toSpecΓ_naturality, Category.assoc,
          ← Category.assoc (Y.fromSpecStalk y)]
      _ = _ := by
        rw [Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp]
        simp only [Category.assoc]
  rw [fromLocal, Category.assoc, h, ← Spec.map_comp]
  simp only [Category.assoc]

private lemma fromLocal_fibreResidue :
    fromLocal (f.asFiber x) (fibreLocalResidue f x) = f.asFiberHom x := by
  let Y := f.fiber (f x)
  let p := f.asFiberHom x
  have h (y : Y) (hy : p (closedPoint (X.residueField x)) = y) :
      fromLocal y ((Y.presheaf.stalkCongr (Inseparable.of_eq hy.symm)).hom ≫
        Scheme.stalkClosedPointTo p) = p := by
    subst y
    simpa only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
      Category.id_comp] using Scheme.Spec_stalkClosedPointTo_fromSpecStalk p
  exact h _ (f.asFiberHom_apply x _)

private instance fibreLocalResidue_isLocal : IsLocalHom (fibreLocalResidue f x).hom := by
  unfold fibreLocalResidue
  infer_instance

private lemma fibreLocalBase_residue :
    fibreLocalBase f x ≫ fibreLocalResidue f x = f.residueFieldMap x := by
  apply Spec.map_injective
  exact (fromLocal_affine (f.asFiber x) (f.fiberToSpecResidueField (f x))
    (fibreLocalResidue f x)).symm.trans (by
      rw [fromLocal_fibreResidue, f.asFiberHom_fiberToSpecResidueField])

private def fibreLiftFromStalk (j : RingLifts (fibreLocalBase f x) (fibreLocalResidue f x)) :
    TangentLifts f x := by
  refine ⟨fromLocal (f.asFiber x) j.val, ?_, ?_⟩
  · rw [fromLocal_precomp, j.prop.1, fromLocal_fibreResidue]
  · rw [fromLocal_affine]
    change Spec.map (fibreLocalBase f x ≫ j.val) = _
    rw [j.prop.2, ← Category.assoc, fibreLocalBase_residue]

private lemma fibreLiftFromStalk_bijective : Function.Bijective (fibreLiftFromStalk f x) := by
  constructor
  · intro j j' h
    exact Subtype.ext (fromLocal_injective (f.asFiber x) (congrArg Subtype.val h))
  · intro t
    have hy : t.val (closedPoint (DualNumbers (X.residueField x))) = f.asFiber x := by
      have he := congrArg (fun g : Spec (X.residueField x) ⟶ f.fiber (f x) =>
        g (closedPoint (X.residueField x))) t.prop.1
      change t.val (Spec.map reduction (closedPoint (X.residueField x))) =
        f.asFiberHom x (closedPoint (X.residueField x)) at he
      simpa only [Spec_closedPoint, Scheme.Hom.asFiberHom_apply] using he
    obtain ⟨j, hj, he⟩ := fromLocal_exists (f.asFiber x) t.val hy
    let _ := hj
    have hred : j ≫ reduction = fibreLocalResidue f x := by
      apply fromLocal_injective (f.asFiber x)
      rw [← fromLocal_precomp, ← he, fromLocal_fibreResidue]
      exact t.prop.1
    have hbase : fibreLocalBase f x ≫ j = fibreLocalBase f x ≫ fibreLocalResidue f x ≫ constant := by
      apply Spec.map_injective
      rw [← Category.assoc, fibreLocalBase_residue]
      exact (fromLocal_affine (f.asFiber x) (f.fiberToSpecResidueField (f x)) j).symm.trans
        (congrArg (fun l => l ≫ f.fiberToSpecResidueField (f x)) he.symm |>.trans t.prop.2)
    exact ⟨⟨j, hred, hbase⟩, Subtype.ext he.symm⟩

private def fibreLocalEquiv :
    TangentLifts f x ≃ RingLifts (fibreLocalBase f x) (fibreLocalResidue f x) :=
  (Equiv.ofBijective _ (fibreLiftFromStalk_bijective f x)).symm

private lemma fibreLocalEquiv_apply (t : TangentLifts f x) :
    t.val = fromLocal (f.asFiber x) (fibreLocalEquiv f x t).val :=
  congrArg Subtype.val ((fibreLocalEquiv f x).symm_apply_apply t).symm

private abbrev fibreInclusionStalk :
    X.presheaf.stalk x ⟶ (f.fiber (f x)).presheaf.stalk (f.asFiber x) :=
  (X.presheaf.stalkCongr (Inseparable.of_eq (f.fiberι_asFiber x).symm)).hom ≫
    (f.fiberι (f x)).stalkMap (f.asFiber x)

private lemma fibreInclusionStalk_surjective : Function.Surjective (fibreInclusionStalk f x) :=
  ((f.fiberι (f x)).stalkMap_surjective (f.asFiber x)).comp
    (ConcreteCategory.bijective_of_isIso _).2

private instance fibreInclusionStalk_isLocal : IsLocalHom (fibreInclusionStalk f x).hom := by
  unfold fibreInclusionStalk
  infer_instance

private lemma fibreLocalEquiv_projection (t : TangentLifts f x) :
    fibreInclusionStalk f x ≫ (fibreLocalEquiv f x t).val = (tangentLocalEquiv f x t).val := by
  have h (z : X) (hz : z = f.fiberι (f x) (f.asFiber x))
      (j : (f.fiber (f x)).presheaf.stalk (f.asFiber x) ⟶
        CommRingCat.of (DualNumbers (X.residueField x))) :
      fromLocal z ((X.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫
        (f.fiberι (f x)).stalkMap (f.asFiber x) ≫ j) =
      fromLocal (f.asFiber x) j ≫ f.fiberι (f x) := by
    subst z
    simpa only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
      Category.id_comp] using (fromLocal_postcomp (f.fiberι (f x)) (f.asFiber x) j).symm
  have : IsLocalHom (fibreInclusionStalk f x ≫ (fibreLocalEquiv f x t).val).hom :=
    comp_isLocal _ _
  apply fromLocal_injective x
  rw [fibreInclusionStalk, Category.assoc, h x (f.fiberι_asFiber x).symm]
  exact (congrArg (· ≫ f.fiberι (f x)) (fibreLocalEquiv_apply f x t)).symm.trans
    (tangentLocalEquiv_projection f x t)

section SplitLocalRing

variable {B K : CommRingCat.{u}} [IsLocalRing B] [Fact (IsField K)]
  (σ : K ⟶ B) (r : B ⟶ K) [hr : IsLocalHom r.hom] (h : σ ≫ r = 𝟙 K)

local notation "𝔪" => maximalIdeal B

omit [IsLocalRing B] [Fact (IsField K)] hr in
include h in
private lemma section_residue (k : K) : r (σ k) = k :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) k

include hr in
private lemma mem_maximal_iff (b : B) : b ∈ 𝔪 ↔ r b = 0 := by
  change (¬ IsUnit b) ↔ _
  let _ : Field K := (Fact.out : IsField K).toField
  exact not_congr ((isUnit_map_iff (f := r.hom) b).symm.trans isUnit_iff_ne_zero) |>.trans not_ne_iff

private def subtractConstant (b : B) : 𝔪 :=
  ⟨b - σ (r b), (mem_maximal_iff r _).mpr (by
    rw [map_sub, section_residue σ r h, sub_self])⟩

private def cotangentProjection (b : B) : (𝔪).Cotangent :=
  (𝔪).toCotangent (subtractConstant σ r h b)

private lemma cotangentProjection_ideal (b : 𝔪) :
    cotangentProjection σ r h b = (𝔪).toCotangent b := by
  apply congrArg (𝔪).toCotangent
  apply Subtype.ext
  change b.val - σ (r b.val) = b.val
  rw [(mem_maximal_iff r _).mp b.prop, map_zero, sub_zero]

private lemma cotangentProjection_add (b c : B) :
    cotangentProjection σ r h (b + c) =
      cotangentProjection σ r h b + cotangentProjection σ r h c := by
  rw [cotangentProjection, cotangentProjection, cotangentProjection, ← map_add]
  apply congrArg (𝔪).toCotangent
  apply Subtype.ext
  change b + c - σ (r (b + c)) = (b - σ (r b)) + (c - σ (r c))
  rw [map_add r.hom, map_add σ.hom]
  ring

private lemma cotangentProjection_constant (k : K) :
    cotangentProjection σ r h (σ k) = 0 := by
  unfold cotangentProjection
  rw [← map_zero (𝔪).toCotangent]
  apply congrArg (𝔪).toCotangent
  apply Subtype.ext
  change σ k - σ (r (σ k)) = 0
  rw [section_residue σ r h, sub_self]

private lemma cotangentProjection_mul (b c : B) :
    letI : Algebra K B := σ.hom.toAlgebra
    cotangentProjection σ r h (b * c) =
      r b • cotangentProjection σ r h c + r c • cotangentProjection σ r h b := by
  let _ : Algebra K B := σ.hom.toAlgebra
  change (𝔪).toCotangent (subtractConstant σ r h (b * c)) =
    (𝔪).toCotangent (σ (r b) • subtractConstant σ r h c) +
      (𝔪).toCotangent (σ (r c) • subtractConstant σ r h b)
  rw [← map_add, Ideal.toCotangent_eq, pow_two]
  have he : ((subtractConstant σ r h (b * c) -
      (σ (r b) • subtractConstant σ r h c + σ (r c) • subtractConstant σ r h b) : 𝔪) : B) =
      (subtractConstant σ r h b).val * (subtractConstant σ r h c).val := by
    change b * c - σ (r (b * c)) -
      (σ (r b) * (c - σ (r c)) + σ (r c) * (b - σ (r b))) =
      (b - σ (r b)) * (c - σ (r c))
    rw [map_mul r.hom, map_mul σ.hom]
    ring
  have he' : (subtractConstant σ r h (b * c)).val -
      ((σ (r b) • subtractConstant σ r h c + σ (r c) • subtractConstant σ r h b : 𝔪) : B) =
      (subtractConstant σ r h b).val * (subtractConstant σ r h c).val := he
  rw [he']
  exact Ideal.mul_mem_mul (subtractConstant σ r h b).prop (subtractConstant σ r h c).prop

private def cotangentFunctional (j : RingLifts σ r) :
    letI : Algebra K B := σ.hom.toAlgebra
    (𝔪).Cotangent →ₗ[K] K := by
  letI : Algebra K B := σ.hom.toAlgebra
  let l : 𝔪 →ₛₗ[r.hom] K :=
    { toFun := fun b => (j.val b.val).snd
      map_add' := fun b c => by
        change (j.val (b.val + c.val)).snd = _
        rw [map_add]; rfl
      map_smul' := fun b c => by
        change (j.val (b * c.val)).snd = r b * (j.val c.val).snd
        rw [lift_snd_mul σ r j, (mem_maximal_iff r _).mp c.prop, zero_mul, add_zero] }
  let q := (𝔪 • (⊤ : Submodule B 𝔪)).liftQ l (by
    intro b hb
    refine Submodule.smul_induction_on hb (fun a ha c _ => ?_) (fun a b ha hb => ?_)
    · change l (a • c) = 0
      rw [map_smulₛₗ, show r.hom a = 0 from (mem_maximal_iff r _).mp ha, zero_smul]
    · change l (a + b) = 0
      rw [map_add, ha, hb, add_zero])
  exact
    { toFun := q
      map_add' := map_add q
      map_smul' := fun k b => by
        change q (σ k • b) = _
        rw [map_smulₛₗ, show r.hom (σ k) = k from section_residue σ r h k]
        rfl }

private lemma cotangentFunctional_apply (j : RingLifts σ r) (b : 𝔪) :
    cotangentFunctional σ r h j ((𝔪).toCotangent b) = (j.val b.val).snd := rfl

private def liftOfCotangentFunctional :
    letI : Algebra K B := σ.hom.toAlgebra
    ((𝔪).Cotangent →ₗ[K] K) → RingLifts σ r := by
  letI : Algebra K B := σ.hom.toAlgebra
  intro l
  let j : B →+* DualNumbers K :=
    { toFun := fun b => ⟨r b, l (cotangentProjection σ r h b)⟩
      map_one' := TrivSqZeroExt.ext (map_one r.hom) (by
        change l (cotangentProjection σ r h 1) = 0
        rw [← map_one σ.hom, cotangentProjection_constant σ r h, map_zero])
      map_zero' := TrivSqZeroExt.ext (map_zero r.hom) (by
        change l (cotangentProjection σ r h 0) = 0
        rw [← map_zero σ.hom, cotangentProjection_constant σ r h, map_zero])
      map_add' := fun b c => TrivSqZeroExt.ext (map_add r.hom b c) (by
        change l (cotangentProjection σ r h (b + c)) = l (cotangentProjection σ r h b) + l (cotangentProjection σ r h c)
        rw [cotangentProjection_add, map_add])
      map_mul' := fun b c => TrivSqZeroExt.ext (map_mul r.hom b c) (by
        simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_mk,
          op_smul_eq_smul, cotangentProjection_mul σ r h, map_add, map_smul]) }
  refine ⟨CommRingCat.ofHom j, ?_, ?_⟩
  · exact ConcreteCategory.ext_apply (fun _ => rfl)
  · apply ConcreteCategory.ext_apply
    intro b
    refine TrivSqZeroExt.ext ?_ ?_
    · rfl
    · change l (cotangentProjection σ r h (σ b)) = 0
      rw [cotangentProjection_constant σ r h, map_zero]

private def splitLiftEquiv :
    letI : Algebra K B := σ.hom.toAlgebra
    RingLifts σ r ≃ ((𝔪).Cotangent →ₗ[K] K) where
  toFun := cotangentFunctional σ r h
  invFun := liftOfCotangentFunctional σ r h
  left_inv j := by
    apply ringLift_ext σ r
    intro b
    change cotangentFunctional σ r h j ((𝔪).toCotangent (subtractConstant σ r h b)) = _
    rw [cotangentFunctional_apply]
    change (j.val (b - σ (r b))).snd = _
    rw [map_sub, TrivSqZeroExt.snd_sub, lift_snd_base, sub_zero]
  right_inv l := by
    let _ : Algebra K B := σ.hom.toAlgebra
    apply LinearMap.ext
    intro b
    obtain ⟨c, rfl⟩ := (𝔪).toCotangent_surjective b
    rw [cotangentFunctional_apply]
    change l (cotangentProjection σ r h (c : B)) = l ((𝔪).toCotangent c)
    rw [cotangentProjection_ideal]

end SplitLocalRing

private def rationalBaseLiftEquiv [IsIso (f.residueFieldMap x)] :
    RingLifts (fibreLocalBase f x) (fibreLocalResidue f x) ≃
      RingLifts (rationalSection f x) (fibreLocalResidue f x) where
  toFun j := ⟨j.val, j.prop.1, by
    simp only [rationalSection, Category.assoc, j.prop.2]⟩
  invFun j := ⟨j.val, j.prop.1, by
    have hj := congrArg (fun k => f.residueFieldMap x ≫ k) j.prop.2
    simpa only [rationalSection, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp] using hj⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma rationalSection_residue [IsIso (f.residueFieldMap x)] :
    rationalSection f x ≫ fibreLocalResidue f x = 𝟙 _ := by
  change (inv (f.residueFieldMap x) ≫ fibreLocalBase f x) ≫ fibreLocalResidue f x = _
  rw [Category.assoc, fibreLocalBase_residue, IsIso.inv_hom_id]

private instance residueField_isField : Fact (IsField (X.residueField x)) :=
  ⟨Field.toIsField _⟩

private def rationalEquiv [IsIso (f.residueFieldMap x)] :
    TangentLifts f x ≃ RationalDual f x :=
  (fibreLocalEquiv f x).trans ((rationalBaseLiftEquiv f x).trans
    (splitLiftEquiv _ _ (rationalSection_residue f x)))

private lemma rationalEquiv_apply [IsIso (f.residueFieldMap x)] (t : TangentLifts f x)
    (b : maximalIdeal ((f.fiber (f x)).presheaf.stalk (f.asFiber x))) :
    letI := (rationalSection f x).hom.toAlgebra
    rationalEquiv f x t ((maximalIdeal _).toCotangent b) =
      ((fibreLocalEquiv f x t).val b.val).snd := by
  exact cotangentFunctional_apply (rationalSection f x) (fibreLocalResidue f x)
    (rationalSection_residue f x) (rationalBaseLiftEquiv f x (fibreLocalEquiv f x t)) b

private lemma rationalEquiv_apply_of_image [IsIso (f.residueFieldMap x)] (t : TangentLifts f x)
    (b : maximalIdeal ((f.fiber (f x)).presheaf.stalk (f.asFiber x))) (c : X.presheaf.stalk x)
    (hc : fibreInclusionStalk f x c = b.val) :
    letI := (rationalSection f x).hom.toAlgebra
    rationalEquiv f x t ((maximalIdeal _).toCotangent b) = ((tangentLocalEquiv f x t).val c).snd := by
  rw [rationalEquiv_apply, ← hc, ← CommRingCat.comp_apply, fibreLocalEquiv_projection]

theorem rational_tangent_dual : Specs.SchemeFoundations.FibreTangentVectors.rational_tangent_dual.{u} := by
  intro X S f x h
  let t := tangentIdentification f x
  refine ⟨t, ?_⟩
  let _ := t.group
  let _ := t.module
  let _ := (rationalSection f x).hom.toAlgebra
  let E : TangentLifts f x ≃ₗ[X.residueField x] RationalDual f x :=
    { rationalEquiv f x with
      map_add' := fun l l' => by
        ext b
        obtain ⟨b, rfl⟩ := (maximalIdeal _).toCotangent_surjective b
        obtain ⟨c, hc⟩ := fibreInclusionStalk_surjective f x b.val
        change rationalEquiv f x (l + l') _ = (rationalEquiv f x l + rationalEquiv f x l') _
        rw [LinearMap.add_apply, rationalEquiv_apply_of_image f x (l + l') b c hc,
          rationalEquiv_apply_of_image f x l b c hc, rationalEquiv_apply_of_image f x l' b c hc]
        exact t.operations.2.1 l l' c
      map_smul' := fun k l => by
        ext b
        obtain ⟨b, rfl⟩ := (maximalIdeal _).toCotangent_surjective b
        obtain ⟨c, hc⟩ := fibreInclusionStalk_surjective f x b.val
        change rationalEquiv f x (k • l) _ = (k • rationalEquiv f x l) _
        rw [LinearMap.smul_apply, rationalEquiv_apply_of_image f x (k • l) b c hc,
          rationalEquiv_apply_of_image f x l b c hc]
        exact t.operations.2.2 k l c }
  refine ⟨E, fun l => ⟨(fibreLocalEquiv f x l).val, (fibreLocalEquiv f x l).prop.1,
    (fibreLocalEquiv f x l).prop.2, fibreLocalEquiv_apply f x l, rationalEquiv_apply f x l⟩⟩

end

end SchemeFoundations.FibreTangentVectors
