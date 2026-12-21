import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.DualRealization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricDualAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SimplyConnectedHomogeneous
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricEigenspaces
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveInfinitesimal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveTensors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieIII
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricPair
open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace GeoEleven.DualRealization

open Specs.GeoEleven AffineDefs CurvatureDefs LeviCivitaBasic
  EffectiveSymmetricAlgebra LieGroups MarkedIntegration ReductiveDefs
  ReductiveTensors SymmetricEigenspaces

open private cosetDifferential_intertwines adjointOnQuotient from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy
open private transportCorrespondence metricCorrespondence from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveTensors

section Integration

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G]
  [SimplyConnectedSpace G]

local notation "I" => 𝓘(ℝ, F)
local notation "𝔤" => GroupLieAlgebra I G
local notation "d₁" => groupHomDifferentialValue (E := F) (F := F)

private theorem integrate_involution :
    letI := TangentLie.tangentLieRingValue (E := F) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := F) (G := G)
    ∀ (a : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤), Function.Involutive a →
    ∃ σ : G ≃* G, Function.Involutive σ ∧ ContMDiff I I ∞ σ ∧
      ∀ x, d₁ σ.toMonoidHom x = a x := by
  intro a ha
  let := TangentLie.tangentLieRingValue (E := F) (G := G)
  let := TangentLie.tangentLieAlgebraValue (E := F) (G := G)
  obtain ⟨f, hf, _, _⟩ :=
    LieII.existsUnique_integratingHom (E := F) (F := F) (G := G) (H := G) a.toLieHom
  let identity : SmoothGroupHomValue (E := F) (F := F) G G := ⟨MonoidHom.id G, contMDiff_id⟩
  let square : SmoothGroupHomValue (E := F) (F := F) G G :=
    ⟨f.val.comp f.val, f.property.comp f.property⟩
  obtain ⟨k, _, _, hk⟩ :=
    LieII.existsUnique_integratingHom (E := F) (F := F) (G := G) (H := G) (LieHom.id : 𝔤 →ₗ⁅ℝ⁆ 𝔤)
  have hid : identity = k := hk identity fun x ↦
    DFunLike.congr_fun (groupHomDifferential_id (E := F) (G := G)) x
  have hsquare : square = k := hk square fun x ↦ by
    change d₁ (f.val.comp f.val) x = x
    rw [groupHomDifferential_comp f.val f.val f.property f.property]
    change d₁ f.val (d₁ f.val x) = x
    rw [hf, hf]
    exact ha x
  have hinv : Function.Involutive f.val := fun x ↦
    congrArg (fun q : SmoothGroupHomValue (E := F) (F := F) G G ↦ q.val x)
      (hsquare.trans hid.symm)
  let σ : G ≃* G :=
    { toFun := f.val
      invFun := f.val
      left_inv := hinv
      right_inv := hinv
      map_mul' := map_mul f.val }
  exact ⟨σ, hinv, f.property, hf⟩

end Integration

section Metric

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Subgroup G} [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
  [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "Q" => (G ⧸ H)
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "o" => (π 1)

private theorem metric_from_base_form (P : ReductivePresentationValue (E := E) H)
    (hp : SmoothSubmersion I J π) (hs : ContMDiffSMul I J ∞ G Q)
    (e : P.m ≃ₗ[ℝ] TangentSpace J o)
    (he : ∀ x : P.m, e x = mfderiv I J π (1 : G) x.val)
    (b : LinearMap.BilinForm ℝ P.m) (hb : IsInvariantInnerProductValue P b) :
    ∃ metric : InvariantMetric (F := F) hs, ∀ x y, metric.val.inner o (e x) (e y) = b x y := by
  let A : Submodule ℝ E := subgroupLieSubmoduleValue (E := E) H
  let N : Submodule ℝ E := P.m
  have hcompl : IsCompl A N := P.isCompl
  let c := (A.quotientEquivOfIsCompl N hcompl).symm
  have hquot (x : P.m) : c x = A.mkQ x.val := rfl
  let d : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J o := c.symm.trans e
  let ρ := adjointOnQuotient H A (fun h x hx ↦
    subgroupLieSubmodule_adjoint_mem H P.isClosed h x hx)
  let σ : H →* (P.m ≃ₗ[ℝ] P.m) :=
    { toFun := fun h ↦ (c.trans (ρ h)).trans c.symm
      map_one' := by
        apply LinearEquiv.ext
        intro x
        change c.symm (ρ 1 (c x)) = x
        rw [map_one]
        exact c.symm_apply_apply x
      map_mul' := by
        intro h k
        apply LinearEquiv.ext
        intro x
        rw [map_mul]
        change c.symm (ρ h (ρ k (c x))) = c.symm (ρ h (c (c.symm (ρ k (c x)))))
        rw [LinearEquiv.apply_symm_apply] }
  have hσ (h : H) : (σ h).trans c = c.trans (ρ h) :=
    LinearEquiv.ext fun x ↦ c.apply_symm_apply (ρ h (c x))
  have hact (h : H) : (σ h).toLinearMap = adjointOnComplementValue P h := by
    apply LinearMap.ext
    intro x
    apply c.injective
    change c (c.symm (ρ h (c x))) = c (adjointOnComplementValue P h x)
    rw [LinearEquiv.apply_symm_apply]
    rw [hquot x, hquot (adjointOnComplementValue P h x)]
    rfl
  have hbase (h : H) (x : P.m) :
      e (σ h x) = mfderiv J J (fun y : Q ↦ (h : G) • y) o (e x) := by
    change e ((σ h).toLinearMap x) = _
    rw [hact, he, he]
    exact cosetDifferential_intertwines H hp.1 hs h x.val
  have hc : c.trans d = e :=
    LinearEquiv.ext fun x ↦ congrArg e (c.symm_apply_apply x)
  have hi (h : H) (w : E ⧸ A) :
      d (ρ h w) = mfderiv J J (fun y : Q ↦ (h : G) • y) o (d w) := by
    obtain ⟨x, rfl⟩ := c.surjective w
    change e (σ h x) = mfderiv J J (fun y : Q ↦ (h : G) • y) o (e (c.symm (c x)))
    rw [LinearEquiv.symm_apply_apply]
    exact hbase h x
  have ht := transportCorrespondence P hs A d c ρ σ hσ
    (invariantTensorCorrespondence hs A d ρ hp hi 0 2)
  have htc : ComplementTensorCorrespondence P hs e σ 0 2 := hc ▸ ht
  obtain ⟨eval, hEval⟩ := metricCorrespondence P hs e σ hact hbase htc
  refine ⟨eval.symm ⟨b, hb⟩, fun x y ↦ ?_⟩
  simpa only [Equiv.apply_symm_apply] using (hEval (eval.symm ⟨b, hb⟩) x y).symm

end Metric

universe u v

set_option maxHeartbeats 1000000 in
/-- Conditional dual realization using the smooth symmetric-pair quotient and its
curvature identity. -/
theorem realization_conditional
    (symmetricPair : Specs.GeoEleven.SymmetricPair.symmetricPairType.{0,0}) :
    Specs.GeoEleven.DualRealization.realizationType.{u,v} := by
  intro E M _ _ _ _ _ _ _ _ g C R hC hR hparallel p
  let V := TangentSpace 𝓘(ℝ, E) p
  let b : V → V → ℝ := fun x y ↦ g.inner p x y
  let : FiniteDimensional ℝ V := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨original⟩ := GeoEleven.EffectiveSymmetricAlgebra.construction g C R hC hR hparallel p
  obtain ⟨dual, hdual⟩ := GeoEleven.SymmetricDualAlgebra.construction original
  refine ⟨original, dual, hdual, ?_⟩
  let := dual.lieRing
  let := dual.lieAlgebra
  obtain ⟨F, G, _, _, _, _, _, _, _, _, _, _, _, _, ⟨mark⟩⟩ :=
    GeoEleven.D02.lieIII.{0,0,0,0,u}.1 (dual.isotropy × V)
  let I := 𝓘(ℝ, F)
  let 𝔤 := GroupLieAlgebra I G
  let := TangentLie.tangentLieRingValue (E := F) (G := G)
  let := TangentLie.tangentLieAlgebraValue (E := F) (G := G)
  change (𝔤 ≃ₗ⁅ℝ⁆ (dual.isotropy × V)) at mark
  let a := (mark.trans dual.involution).trans mark.symm
  have ha : Function.Involutive a := by
    intro x
    change mark.symm (dual.involution (mark (mark.symm (dual.involution (mark x))))) = x
    rw [LieEquiv.apply_symm_apply]
    have hh : dual.involution (dual.involution (mark x)) = mark x := by
      change ((mark x).1, - -(mark x).2) = mark x
      exact Prod.ext rfl (neg_neg _)
    rw [hh, LieEquiv.symm_apply_apply]
  obtain ⟨σ, hinv, hσ, hd⟩ := integrate_involution a ha
  have hmark (x : 𝔤) :
      mark (groupHomDifferentialValue σ.toMonoidHom x) = dual.involution (mark x) := by
    rw [hd]
    exact mark.apply_symm_apply _
  let K := fixedSubgroupValue σ
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let H := (Subgroup.connectedComponentOfOne K).map K.subtype
  have hH : (H : Set G) = Subtype.val '' connectedComponent (1 : K) := rfl
  have hclosedK : IsClosed (K : Set G) :=
    GeoEleven.SymmetricEigenspaces.fixedSubgroup_isClosed σ hσ.continuous
  have hclosed : IsClosed (H : Set G) :=
    hclosedK.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have : ConnectedSpace H := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn)
  have hSC := simplyConnectedSpace_coset (E := F) H hclosed
  have hlo : ContainsFixedIdentityComponent σ H := hH.ge
  have hhi : H ≤ K := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  obtain ⟨t2, s2, hplus, P, hminus, B, c, m, hp, hs, e, he, hgeometry⟩ :=
    symmetricPair (E := F) σ hinv hσ H hlo hhi
  let := t2
  let := s2
  let := c
  let := m
  let J := 𝓘(ℝ, B)
  let o : G ⧸ H := QuotientGroup.mk (1 : G)
  have heigen (l : ℝ) (x : 𝔤) : x ∈ eigenspaceValue (E := F) σ l ↔
      dual.involution (mark x) = l • mark x := by
    unfold eigenspaceValue
    rw [Module.End.mem_eigenspace_iff]
    change groupHomDifferentialValue σ.toMonoidHom x = l • x ↔ _
    constructor
    · intro h
      exact ((hmark x).symm.trans (congrArg mark h)).trans (mark.toLinearEquiv.map_smul l x)
    · intro h
      exact mark.injective ((hmark x).trans (h.trans (mark.toLinearEquiv.map_smul l x).symm))
  have hpos (x : 𝔤) (hx : x ∈ subgroupLieSubmoduleValue (E := F) H) :
      (mark x).2 = 0 := by
    rw [hplus] at hx
    have h := congrArg Prod.snd ((heigen 1 x).mp hx)
    change -(mark x).2 = (1 : ℝ) • (mark x).2 at h
    rw [one_smul] at h
    by_contra hn
    have hsame : (-1 : ℝ) • (mark x).2 = (1 : ℝ) • (mark x).2 := by simpa using h
    exact (by norm_num : (-1 : ℝ) ≠ 1) (smul_left_injective ℝ hn hsame)
  have hneg (x : P.m) : (mark x.val).1 = 0 := by
    obtain ⟨w, hw⟩ := x
    rw [hminus] at hw
    have h := congrArg Prod.fst ((heigen (-1) w).mp hw)
    change (mark w).1 = (-1 : ℝ) • (mark w).1 at h
    rw [neg_one_smul] at h
    change (mark w).1 = 0
    by_contra hn
    have hsame : (-1 : ℝ) • (mark w).1 = (1 : ℝ) • (mark w).1 := by simpa using h.symm
    exact (by norm_num : (-1 : ℝ) ≠ 1) (smul_left_injective ℝ hn hsame)
  let i : V ≃ₗ[ℝ] P.m :=
    { toFun := fun x ↦ ⟨mark.symm (0, x), by
        rw [hminus, heigen, LieEquiv.apply_symm_apply]
        change ((0 : dual.isotropy), -x) = (-1 : ℝ) • ((0 : dual.isotropy), x)
        simp⟩
      invFun := fun x ↦ (mark x.val).2
      left_inv := fun x ↦ congrArg Prod.snd (mark.apply_symm_apply (0, x))
      right_inv := fun x ↦ Subtype.ext (by
        change mark.symm (0, (mark x.val).2) = x.val
        calc
          mark.symm (0, (mark x.val).2) = mark.symm (mark x.val) :=
            congrArg mark.symm (Prod.ext (hneg x).symm rfl)
          _ = x.val := mark.symm_apply_apply x.val)
      map_add' := fun x y ↦ Subtype.ext (by
        change mark.symm (0, x + y) = mark.symm (0, x) + mark.symm (0, y)
        rw [← map_add]
        simp)
      map_smul' := fun k x ↦ Subtype.ext (by
        change mark.symm.toLinearEquiv (0, k • x) = k • mark.symm.toLinearEquiv (0, x)
        calc
          mark.symm.toLinearEquiv (0, k • x) =
              mark.symm.toLinearEquiv (k • ((0 : dual.isotropy), x)) :=
            congrArg mark.symm.toLinearEquiv
              (Prod.ext (smul_zero k : k • (0 : dual.isotropy) = 0).symm rfl)
          _ = _ := mark.symm.toLinearEquiv.map_smul k (0, x)) }
  have hi (x : V) : mark (i x).val = (0, x) := mark.apply_symm_apply _
  have hLie (x y : 𝔤) : mark ⁅x, y⁆ = dual.bracket (mark x) (mark y) :=
    mark.map_lie x y
  have hNegMap (x : 𝔤) : mark (-x) = -mark x := mark.toLinearEquiv.toLinearMap.map_neg x
  let B₀ : LinearMap.BilinForm ℝ V :=
    LinearMap.toContinuousLinearMap.symm.toLinearMap.comp (g.inner p).toLinearMap
  let form := LinearMap.BilinForm.congr i B₀
  have hform (x y : P.m) : form x y = b (mark x.val).2 (mark y.val).2 := rfl
  have hsym : form.IsSymm := ⟨fun x y ↦ g.symm p _ _⟩
  have hpositive (x : P.m) (hx : x ≠ 0) : 0 < form x x :=
    g.pos p _ (fun hz ↦ hx (i.symm.injective (hz.trans i.symm.map_zero.symm)))
  have hskew (X : subgroupLieSubmoduleValue (E := F) H) (x y : P.m) :
      form (projMValue P ⁅X.val, x.val⁆) y + form x (projMValue P ⁅X.val, y.val⁆) = 0 := by
    have action (w : P.m) :
        (mark (projMValue P ⁅X.val, w.val⁆).val).2 = (mark X.val).1.val (mark w.val).2 := by
      rw [ReductivePresentation.coe_projM_lie P X w, hLie]
      change (dual.bracket (mark X.val) (mark w.val)).2 = _
      rw [dual.bracket_second, hpos X.val X.property, map_zero, sub_zero]
    rw [hform, hform, action, action]
    dsimp only [b]
    rw [dual.skewAdjoint]
    exact neg_add_cancel _
  have hinvariance : IsInvariantInnerProductValue P form := by
    refine ⟨hsym, hpositive, fun h ↦ ?_⟩
    exact (invariantInnerProductIdentityComponent_iff P form hsym hpositive).mpr hskew
      h (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ _)
  obtain ⟨metric, hmetric⟩ := metric_from_base_form P hp hs e he form hinvariance
  obtain ⟨hsymmetric, D, hLC, hcurv⟩ := hgeometry metric
  let t := i.trans e
  refine ⟨F, G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    mark, σ, hinv, hσ, hmark, H, hH, hclosed, hSC, t2, s2, B, c, m, hp, hs, metric, t,
    fun x ↦ he (i x), ?_, hsymmetric, D, hLC, ?_⟩
  · intro x y
    change metric.val.inner o (e (i x)) (e (i y)) = b x y
    rw [hmetric, hform, hi, hi]
  · intro x y z X Y Z hX hY hZ
    have h := hcurv (i x) (i y) (i z) X Y Z hX hY hZ
    have h' := congrArg (fun w : 𝔤 ↦ (mark w).2) h
    rw [hNegMap, hLie, hLie, hi, hi, hi] at h'
    change i.symm (e.symm (affineCurvatureValue D X Y Z o)) =
      -(dual.bracket (dual.bracket (0, x) (0, y)) (0, z)).2 at h'
    rw [dual.bracket_second, dual.bracket_first] at h'
    simp at h'
    exact t.symm_apply_eq.mp h'

end GeoEleven.DualRealization

universe v8_closure_665151920690ddd3_u0 v8_closure_665151920690ddd3_u1
theorem _root_.«GeoEleven».«DualRealization».«realization» : _root_.«Specs».«GeoEleven».«DualRealization».«realizationType».{v8_closure_665151920690ddd3_u0, v8_closure_665151920690ddd3_u1} :=
  @_root_.«GeoEleven».«DualRealization».«realization_conditional».{v8_closure_665151920690ddd3_u0, v8_closure_665151920690ddd3_u1} (@_root_.«GeoEleven».«SymmetricPair».«symmetricPair».{0, 0})
