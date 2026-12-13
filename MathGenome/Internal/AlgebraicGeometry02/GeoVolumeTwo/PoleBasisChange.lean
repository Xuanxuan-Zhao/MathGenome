import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PoleBasisChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HigherImageBaseChangeMap
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.AcyclicTermComparison
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Functor
open CategoryTheory.Limits
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open SchemeFoundations.HigherImageBaseChangeMap (edge_on_model_homology)
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
open private mappedStalk_ι from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedBaseChangePasting
open private chartSectionTensor from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections
noncomputable section
universe u
namespace GeoVolumeTwo.PoleBasisChange
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
local notation "H(" C ")" => DerivedCategory.Plus.homologyFunctor C 0
local notation "S(" C ")" => DerivedCategory.Plus.singleFunctor C 0
section
open HomologicalComplex
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] (M : C)

/-- On a complex concentrated in degree zero the homology edge is the identity
under the canonical single-complex identifications. -/
private lemma singleEdge :
    homologyMap ((singleMapHomologicalComplex F (.up ℤ) 0).inv.app M) 0 ≫
      (termwiseHomology F 0).app ((single C (.up ℤ) 0).obj M) ≫
      F.map (singleObjHomologySelfIso (.up ℤ) 0 M).hom =
    (singleObjHomologySelfIso (.up ℤ) 0 (F.obj M)).hom := by
  let K := (single C (.up ℤ) 0).obj M
  let L := (single D (.up ℤ) 0).obj (F.obj M)
  let v := (singleMapHomologicalComplex F (.up ℤ) 0).inv.app M
  rw [← cancel_epi (L.homologyπ 0), homologyπ_naturality_assoc]
  change cyclesMap v 0 ≫ (K.sc 0 |>.map F).homologyπ ≫ compareHomology F (K.sc 0) ≫ _ = _
  rw [compareHomology_π_assoc, ← F.map_comp]
  change _ ≫ _ ≫ F.map (K.homologyπ 0 ≫ _) = _
  simp only [K, L, homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom,
    F.map_comp]
  erw [compareCycles_i_assoc, cyclesMap_i_assoc]
  simp [v, ← F.map_comp]

variable [EnoughInjectives C]
private def norm (C : Type*) [Category* C] [Abelian C] (M : C) :
    H(C).obj (S(C).obj M) ≅ M :=
  H(C).mapIso ((stalkLocalization C).app M) ≪≫
    (localizedHomology C 0).app ((stalkComplex C).obj M) ≪≫
    singleObjHomologySelfIso (.up ℤ) 0 M

private lemma unitIso :
    IsIso (H(D).map ((unitOnStalk F).app M)) := by
  have : ((stalkComplex C).obj M).obj.IsStrictlyGE 0 := by
    change ((CochainComplex.singleFunctor C 0).obj M).IsStrictlyGE 0
    infer_instance
  have := AdvancedHomologicalAlgebra.AcyclicTermComparison.rightComparison_lowest_degree F
    ((stalkComplex C).obj M) 0
  simp only [unitOnStalk, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Functor.map_comp, associator_inv_app, associator_hom_app, id_comp]
  infer_instance

private lemma unitEdge :
    H(D).map ((unitOnStalk F).app M) ≫ (edge F 0).app (S(C).obj M) ≫
      F.map (norm C M).hom = (norm D (F.obj M)).hom := by
  let I := (stalkComplex C).obj M
  let J := (stalkComplex D).obj (F.obj M)
  let t := (mappedStalk F).hom.app M
  let e := localizedHomology D 0
  let d := localizedHomology C 0
  let l := (stalkLocalization C).app M
  have hn := (edge F 0).naturality l.inv
  change H(D).map (F.rightDerivedFunctorPlus.map l.inv) ≫ (edge F 0).app (S(C).obj M) =
    (edge F 0).app (DerivedCategory.Plus.Q.obj I) ≫ F.map (H(C).map l.inv) at hn
  have ht := e.hom.naturality t
  change H(D).map (DerivedCategory.Plus.Q.map t) ≫ e.hom.app _ =
    e.hom.app J ≫ homologyMap t.hom 0 at ht
  have he := edge_on_model_homology F 0 I
  replace he := (Iso.inv_comp_eq (e.app (F.mapCochainComplexPlus.obj I))).mp he
  simp only [unitOnStalk, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Functor.map_comp, associator_inv_app, associator_hom_app, id_comp, assoc]
  erw [reassoc_of% hn, ← F.map_comp]
  have hl : H(C).map l.inv ≫ (norm C M).hom =
      d.hom.app I ≫ (singleObjHomologySelfIso (.up ℤ) 0 M).hom := by
    dsimp only [norm, Iso.trans_hom, mapIso_hom, l]
    rw [← map_comp_assoc, Iso.inv_hom_id, map_id, id_comp]
    rfl
  rw [hl, F.map_comp]
  erw [reassoc_of% he, reassoc_of% ht]
  have hv : t.hom = (singleMapHomologicalComplex F (.up ℤ) 0).inv.app M :=
    mappedStalk_ι F M
  erw [hv, singleEdge]
  rfl

omit [EnoughInjectives C] in
private lemma norm_nat {M N : C} (v : M ⟶ N) :
    H(C).map (S(C).map v) ≫ (norm C N).hom = (norm C M).hom ≫ v := by
  dsimp only [norm, Iso.trans_hom, mapIso_hom]
  rw [← map_comp_assoc]
  erw [(stalkLocalization C).hom.naturality v]
  rw [map_comp, assoc]
  erw [reassoc_of% ((localizedHomology C 0).hom.naturality ((stalkComplex C).map v))]
  simp only [assoc]
  erw [singleObjHomologySelfIso_hom_naturality]
  rfl

private def zeroMap : (F.rightDerived 0).obj M ⟶ F.obj M :=
  (natRightDerivedIso F 0).inv.app M ≫ (edge F 0).app (S(C).obj M) ≫ F.map (norm C M).hom

private instance zeroIso : IsIso (zeroMap F M) := by
  have := unitIso F M
  have h := unitEdge F M
  unfold zeroMap
  erw [(IsIso.eq_inv_comp _).mpr h]
  infer_instance
end

local notation "P" => Scheme.Modules.pushforward
local notation "L" => Scheme.Modules.pullback
local notation "adj" => Scheme.Modules.pullbackPushforwardAdjunction
variable {X Y B T : Scheme.{u}} {a : Y ⟶ X} {p : X ⟶ B} {q : Y ⟶ T} {g : T ⟶ B}

private lemma squareEdge (h : a ≫ p = q ≫ g) (K : DerivedCategory.Plus Y.Modules) :
    H(B.Modules).map ((composePushforward a p).inv.app K ≫
      (pushforwardSquare h).hom.rightDerivedFunctorPlus.app K ≫
      (composePushforward q g).hom.app K) ≫
      (edge (P g) 0).app ((P q).rightDerivedFunctorPlus.obj K) ≫
      (P g).map ((edge (P q) 0).app K) =
    (edge (P p) 0).app ((P a).rightDerivedFunctorPlus.obj K) ≫
      (P p).map ((edge (P a) 0).app K) ≫
      (pushforwardSquare h).hom.app (H(Y.Modules).obj K) := by
  have e₁ := SchemeFoundations.RightDerivedHomologyEdgeCoherence.composition
    (P a) (P p) 0 _ _ _ (edge_on_model_homology _ _) (edge_on_model_homology _ _)
    (edge_on_model_homology _ _) K
  have e₂ := SchemeFoundations.RightDerivedHomologyEdgeCoherence.composition
    (P q) (P g) 0 _ _ _ (edge_on_model_homology _ _) (edge_on_model_homology _ _)
    (edge_on_model_homology _ _) K
  have en := SchemeFoundations.RightDerivedHomologyEdgeCoherence.naturalityIso
    _ _ (pushforwardSquare h) 0 _ _ (edge_on_model_homology _ _) (edge_on_model_homology _ _) K
  simp only [map_comp, assoc]
  erw [← e₂, en, e₁]
  simp only [assoc]
  have hc : (composePushforward a p).inv.app K ≫
      (Specs.AdvancedHomologicalAlgebra.RightDerivedComposition.comparisonValue (P a) (P p)).app K =
      𝟙 _ := Iso.inv_hom_id_app _ _
  erw [← map_comp_assoc, hc, map_id, id_comp]

/-- Under the degree-zero identifications, the adjoint comparison is the ordinary
pushforward of the pullback unit, transported around the commutative square. -/
private lemma ordinary (h : a ≫ p = q ≫ g) (M : X.Modules) :
    unadjointed h 0 M ≫ (P g).map (zeroMap (P q) ((L a).obj M)) =
    zeroMap (P p) M ≫ (P p).map ((adj a).unit.app M) ≫
      (pushforwardSquare h).hom.app ((L a).obj M) := by
  let N := (L a).obj M
  let K := S(Y.Modules).obj N
  have hn := (edge (P p) 0).naturality (pullbackUnit a M)
  have ht := (pushforwardSquare h).hom.naturality (norm Y.Modules N).hom
  have hu : H(X.Modules).map (pullbackUnit a M) ≫ (edge (P a) 0).app K ≫
      (P a).map (norm Y.Modules N).hom =
      (norm X.Modules M).hom ≫ (adj a).unit.app M := by
    unfold pullbackUnit
    rw [map_comp, assoc]
    erw [unitEdge, norm_nat]
  unfold unadjointed zeroMap derivedComparison
  simp only [assoc, ← (P g).map_comp, Iso.hom_inv_id_app_assoc]
  rw [(P g).map_comp, map_comp, assoc]
  erw [reassoc_of% (squareEdge h K), ← ht, reassoc_of% hn]
  simp only [Functor.comp_map]
  erw [← (P p).map_comp_assoc, ← (P p).map_comp_assoc, assoc, hu, (P p).map_comp, assoc]

private def direct (h : a ≫ p = q ≫ g) (M : X.Modules) :=
  ((adj g).homEquiv _ _).symm
    ((P p).map ((adj a).unit.app M) ≫ (pushforwardSquare h).hom.app ((L a).obj M))

private lemma directIso (sq : IsPullback a q p g) (M : X.Modules)
    (hi : IsIso (comparisonValueOnSquare sq 0 M)) : IsIso (direct sq.w M) := by
  let e := asIso (zeroMap (P p) M)
  let d := zeroMap (P q) ((L a).obj M)
  have he : (L g).map e.hom ≫ direct sq.w M = comparisonValueOnSquare sq 0 M ≫ d := by
    apply ((adj g).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    simp only [direct, comparisonValueOnSquare]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (ordinary sq.w M).symm
  rw [show direct sq.w M = _ from (IsIso.eq_inv_comp _).mpr he]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hi (zeroIso _ _))

open scoped TensorProduct
private lemma extendBasis {R A : Type u} [CommRing R] [CommRing A] (φ : R →+* A)
    (V : ModuleCat.{u} R) {m : ℕ} (v : Fin m → V)
    (hv : Function.Bijective (fun c : Fin m → R => ∑ i, c i • v i)) :
    let w : Fin m → (ModuleCat.extendScalars φ).obj V :=
      fun i => (ModuleCat.extendRestrictScalarsAdj φ).unit.app V (v i)
    Function.Bijective (fun c : Fin m → A => ∑ i, c i • w i) := by
  let := φ.toAlgebra
  let l : (Fin m → R) →ₗ[R] V :=
    { toFun := fun c => ∑ i, c i • v i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  let b := (Pi.basisFun R (Fin m)).map (LinearEquiv.ofBijective l hv)
  have hb (i : Fin m) : b i = v i := by
    simp [b, Pi.basisFun_apply, l, Pi.single_apply, ite_smul]
  have he := (b.baseChange A).equivFun.symm.bijective
  have heq : (⇑(b.baseChange A).equivFun.symm) =
      (fun c : Fin m → A => ∑ i, c i • ((1 : A) ⊗ₜ[R] v i)) := by
    funext c
    simp only [Module.Basis.equivFun_symm_apply, Module.Basis.baseChange_apply, hb]
  rw [heq] at he
  exact he

private lemma viaIso {A : Type u} [CommRing A] {V W : ModuleCat.{u} A}
    (e : V ⟶ W) [IsIso e] {m : ℕ} (v : Fin m → V) (w : Fin m → W)
    (h : ∀ i, e (v i) = w i) :
    Function.Bijective (fun c : Fin m → A => ∑ i, c i • v i) ↔
    Function.Bijective (fun c : Fin m → A => ∑ i, c i • w i) := by
  have he : Function.Bijective e := (asIso e).toLinearEquiv.bijective
  have hh : e ∘ (fun c : Fin m → A => ∑ i, c i • v i) =
      (fun c : Fin m → A => ∑ i, c i • w i) := by
    funext c
    simp [_root_.map_sum, h]
  rw [← hh, Function.Bijective.of_comp_iff' he]

open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
private lemma affine [IsAffine B] [IsAffine T] (g : T ⟶ B) (N : B.Modules)
    (hN : N.IsQuasicoherent) {m : ℕ} (v : Fin m → Γ(N, ⊤))
    (hv : Function.Bijective (fun c : Fin m → Γ(B, ⊤) => ∑ i, c i • v i)) :
    let w : Fin m → Γ((L g).obj N, ⊤) := fun i => pullSection g (v i)
    Function.Bijective (fun c : Fin m → Γ(T, ⊤) => ∑ i, c i • w i) := by
  obtain ⟨e,he⟩ := chartSectionTensor g (isAffineOpen_top B) N hN
  exact (viaIso e.hom (fun i => pullSection g (v i)) _ (fun i => he (v i))).mpr
    (extendBasis (g.app ⊤).hom (N.val.obj (.op ⊤)) v hv)

/-- Evaluation on a pulled-back global section computes the actual pullback on Y. -/
private lemma direct_apply (h : a ≫ p = q ≫ g) (M : X.Modules) (v : Γ(M, ⊤)) :
    (direct h M).app ⊤ (pullSection g (M := (P p).obj M) (V := ⊤) v) =
      pullSection a v := by
  have hh := ((adj g).homEquiv _ _).apply_symm_apply
    ((P p).map ((adj a).unit.app M) ≫ (pushforwardSquare h).hom.app ((L a).obj M))
  change (adj g).unit.app _ ≫ (P g).map (direct h M) = _ at hh
  have ht := congrArg (fun z => z.app ⊤) hh
  simp only [pushforwardSquare, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    comp_id] at ht
  have he := congrArg (fun z => z v) ht
  refine he.trans ?_
  let N := (L a).obj M
  change N.presheaf.map (𝟙 (Opposite.op ⊤)) (pullSection a v) = _
  rw [map_id]
  rfl

theorem transport : Specs.GeoVolumeTwo.PoleBasisChange.transport.{u} := by
  intro B X _ p _ _ M _ m _ v h hv Y T _ a q g sq hi
  have hN : ((P p).obj M).IsQuasicoherent := by
    apply SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent
    intro x
    obtain ⟨U,hx,e⟩ := h x
    exact ⟨U,hx,m,e⟩
  have := directIso sq M hi
  let N := (P p).obj M
  let Z := (P q).obj ((L a).obj M)
  let w : Fin m → Γ((L g).obj N, ⊤) := fun i => pullSection g (M := N) (V := ⊤) (v i)
  let z : Fin m → Γ(Z, ⊤) := fun i => pullSection a (v i)
  let e : (Specs.SchemeFoundations.AffineModuleOperations.sectionsOn T ⊤).obj ((L g).obj N) ⟶
      (Specs.SchemeFoundations.AffineModuleOperations.sectionsOn T ⊤).obj Z :=
    (Specs.SchemeFoundations.AffineModuleOperations.sectionsOn T ⊤).map (direct sq.w M)
  have he : IsIso e := (Specs.SchemeFoundations.AffineModuleOperations.sectionsOn T ⊤).map_isIso _
  have hsec (i : Fin m) : e (w i) = z i := direct_apply sq.w M (v i)
  have htr := viaIso (A := Γ(T, ⊤)) (m := m) e w z hsec
  exact htr.mp (affine g N hN v hv)

end GeoVolumeTwo.PoleBasisChange
