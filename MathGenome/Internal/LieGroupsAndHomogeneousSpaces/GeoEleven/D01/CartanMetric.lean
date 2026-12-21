import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanMetric
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricPair
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NaturalGeodesics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GeodesicNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricPairIsometries
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricPair
open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven.D01.CartanMetric

open Specs.GeoEleven
open Specs.GeoEleven.D01.CartanData Specs.GeoEleven.D01.AdjointPolar
open AutomorphismLie ReductiveDefs ReductiveTensors NomizuConstruction
open AffineDefs LeviCivitaBasic CurvatureDefs InvariantTensors
open RiemannianDefs GlobalSymmetryDefs

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

open private expUnit compact_directions adEnd_injective theta_sq theta_conj_mem from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AdjointPolar
open private unitsDerivative from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL
open private polar_diffeomorph_coset localDiffeomorph_coset from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanQuotient

open private curvature_components component_at_origin from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NomizuCurvature
open private smoothField_value from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GeodesicNaturality

universe u v

section Algebra

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

private theorem killing_pairing_bracket (d : Data L) {x y : L}
    (hx : x ∈ pValue L d) (hy : y ∈ pValue L d) :
    killingFormValue L (-⁅⁅x, y⁆, y⁆) x = killingFormValue L ⁅x, y⁆ ⁅x, y⁆ ∧
      killingFormValue L ⁅x, y⁆ ⁅x, y⁆ ≤ 0 ∧
      (killingFormValue L ⁅x, y⁆ ⁅x, y⁆ = 0 ↔ ⁅x, y⁆ = 0) := by
  have hb := CartanAlgebra.bracket_pp d hx hy
  have hneg (hn : ⁅x, y⁆ ≠ 0) := CartanAlgebra.killing_negative_on_k d hb hn
  refine ⟨?_, ?_, ?_⟩
  · change killingForm ℝ L (-⁅⁅x, y⁆, y⁆) x = killingForm ℝ L ⁅x, y⁆ ⁅x, y⁆
    rw [map_neg, LinearMap.neg_apply]
    have hs : ⁅y, x⁆ = -⁅x, y⁆ := (lie_skew y x).symm
    rw [LieModule.traceForm_apply_lie_apply, hs, map_neg, neg_neg]
  · by_cases hz : ⁅x, y⁆ = 0
    · simp [hz]
    · exact (hneg hz).le
  · constructor
    · intro heq
      by_contra hn
      exact (ne_of_lt (hneg hn)) heq
    · intro hz
      simp [hz]

private theorem cartanForm_eq_killing (d : Data L) (x : L) {y : L} (hy : y ∈ pValue L d) :
    cartanFormValue L d.theta x y = killingFormValue L x y := by
  change -(killingFormValue L x (d.theta y)) = _
  rw [(CartanAlgebra.mem_p_iff d).mp hy, map_neg, neg_neg]

end Algebra

section Cover

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "L" => GroupLieAlgebra I G
local instance : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
local instance : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
local instance : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
local notation "H" => identityComponentValue L

private theorem adjointLift_unique (a a' : G →* H)
    (ha : ∀ g (x : L), (a g).val.val x =
      (show L from Adjoint.adjointLinearValue (E := E) g (show E from x)))
    (ha' : ∀ g (x : L), (a' g).val.val x =
      (show L from Adjoint.adjointLinearValue (E := E) g (show E from x))) :
    a = a' := by
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  apply Units.ext
  let topL := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  apply @ContinuousLinearMap.ext ℝ ℝ _ _ (RingHom.id ℝ) L topL _ L topL _ _ _
  intro x
  exact (ha g x).trans (ha' g x).symm

private theorem cartanDirections (d : Data L)
    (a : G →* (End L)ˣ) (ha : ContMDiff I 𝓘(ℝ, End L) ∞ a)
    (hda : ∀ x : L, LieGroups.groupHomDifferentialValue a x = adEnd x) :
    let K := (compactSubgroupValue d).comap a
    IsClosed (K : Set G) ∧ subgroupLieSubmoduleValue (E := E) K = kValue L d := by
  dsimp only
  have hc : IsClosed ((compactSubgroupValue d).comap a : Set G) := by
    letI : T2Space (End L)ˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
    exact (GeoEleven.D01.AdjointPolar.compactAndFixed d).1.isClosed.preimage ha.continuous
  refine ⟨hc, SetLike.coe_injective ?_⟩
  rw [subgroupLieSubmodule_eq_directions _ hc]
  ext X
  change (∀ t : ℝ, a (Exponential.expValue (E := E) (t • X)) ∈ compactSubgroupValue d) ↔ _
  letI : T2Space (End L)ˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  letI : SecondCountableTopology (End L)ˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  simp only [GeoEleven.Exponential.map_exp a ha, hda, map_smul]
  change adEnd X ∈ ClosedDirections.directionsValue (compactSubgroupValue d) ↔ _
  rw [compact_directions]
  exact (adEnd_injective d).mem_set_image

private theorem cartanComplement (d : Data L) (a : G →* H)
    (ha : ∀ g (x : L), (a g).val.val x =
      (show L from Adjoint.adjointLinearValue (E := E) g (show E from x)))
    (hK : IsClosed (((compactSubgroupValue d).comap ((identityComponentValue L).subtype.comp a)) : Set G))
    (hk : subgroupLieSubmoduleValue (E := E) ((compactSubgroupValue d).comap ((identityComponentValue L).subtype.comp a)) =
      kValue L d) :
    ∃ P : ReductivePresentationValue (E := E)
      ((compactSubgroupValue d).comap ((identityComponentValue L).subtype.comp a)), P.m = pValue L d := by
  refine ⟨⟨hK, pValue L d, ?_, ?_⟩, rfl⟩
  · rw [hk]
    exact CartanAlgebra.eigenspaces_complementary d
  · intro k x hx
    rw [← ha k.val x]
    apply (CartanAlgebra.mem_p_iff d).mpr
    have hmem : (a k.val).val ∈ compactSubgroupValue d := k.prop
    have hc := Subgroup.mem_centralizer_iff.mp hmem.2 (thetaUnit d) (mem_singleton _)
    have hcomm : d.theta ((a k.val).val.val x) = (a k.val).val.val (d.theta x) :=
      congrArg (fun z : (End L)ˣ => z.val x) hc
    rw [hcomm, (CartanAlgebra.mem_p_iff d).mp hx]
    letI : TopologicalSpace L := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    exact (show L →ₗ[ℝ] L from (a k.val).val.val.toLinearMap).map_neg x

private theorem cartanInner (d : Data L) (a : G →* H)
    (ha : ∀ g (x : L), (a g).val.val x =
      (show L from Adjoint.adjointLinearValue (E := E) g (show E from x)))
    {P : ReductivePresentationValue (E := E) ((compactSubgroupValue d).comap ((identityComponentValue L).subtype.comp a))}
    (hp : P.m = pValue L d) :
    ∃ b : LinearMap.BilinForm ℝ P.m, IsInvariantInnerProductValue P b ∧
      ∀ x y : P.m, b x y = killingFormValue L x.val y.val := by
  let b := (killingFormValue L).restrict P.m
  refine ⟨b, ⟨?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · exact ⟨fun x y => LieModule.traceForm_comm ℝ L L x.val y.val⟩
  · intro x hx
    exact CartanAlgebra.killing_positive_on_p d (hp ▸ x.prop)
      (fun h => hx (Subtype.ext h))
  · intro k x y
    have hm : (a k.val).val ∈ compactSubgroupValue d := k.prop
    have h := ((GeoEleven.D01.AdjointPolar.compactAndFixed d).2 (a k.val)).2.mp hm x.val y.val
    have hx : (adjointOnComplementValue P k x).val = (a k.val).val.val x.val := (ha k.val x.val).symm
    have hy : (adjointOnComplementValue P k y).val = (a k.val).val.val y.val := (ha k.val y.val).symm
    change killingFormValue L (adjointOnComplementValue P k x).val
      (adjointOnComplementValue P k y).val = killingFormValue L x.val y.val
    rw [← cartanForm_eq_killing d _ (hp ▸ (adjointOnComplementValue P k y).prop),
      ← cartanForm_eq_killing d _ (hp ▸ y.prop), hx, hy]
    exact h

private theorem cartanBracket {K : Subgroup G} (d : Data L)
    (P : ReductivePresentationValue (E := E) K)
    (hp : P.m = pValue L d) (hk : subgroupLieSubmoduleValue (E := E) K = kValue L d)
    (x y : P.m) :
    bracketMValue P x y = 0 ∧
      (bracketHValue P x y).val = ⁅(x.val : L), (y.val : L)⁆ := by
  have hb : (⁅(x.val : L), (y.val : L)⁆ : L) ∈ subgroupLieSubmoduleValue (E := E) K := by
    rw [hk]
    exact CartanAlgebra.bracket_pp d (hp ▸ x.prop) (hp ▸ y.prop)
  exact ⟨Submodule.projectionOnto_apply_of_mem_right P.isCompl.symm hb,
    congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left P.isCompl hb)⟩

end Cover


section Symmetry

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
local notation "U" => (End L)ˣ
local notation "H" => identityComponentValue L
local notation "I" => 𝓘(ℝ, End L)

private def cartanInvolution (d : Data L) : H ≃* H where
  toFun h := ⟨thetaUnit d * h.val * thetaUnit d, theta_conj_mem d h.prop⟩
  invFun h := ⟨thetaUnit d * h.val * thetaUnit d, theta_conj_mem d h.prop⟩
  left_inv h := Subtype.ext (by
    change thetaUnit d * (thetaUnit d * h.val * thetaUnit d) * thetaUnit d = h.val
    calc
      _ = (thetaUnit d * thetaUnit d) * h.val * (thetaUnit d * thetaUnit d) := by
        simp only [mul_assoc]
      _ = _ := by rw [theta_sq, one_mul, mul_one])
  right_inv h := Subtype.ext (by
    change thetaUnit d * (thetaUnit d * h.val * thetaUnit d) * thetaUnit d = h.val
    calc
      _ = (thetaUnit d * thetaUnit d) * h.val * (thetaUnit d * thetaUnit d) := by
        simp only [mul_assoc]
      _ = _ := by rw [theta_sq, one_mul, mul_one])
  map_mul' h k := Subtype.ext (by
    change thetaUnit d * (h.val * k.val) * thetaUnit d =
      (thetaUnit d * h.val * thetaUnit d) * (thetaUnit d * k.val * thetaUnit d)
    simp only [mul_assoc, ← mul_assoc (thetaUnit d) (thetaUnit d), theta_sq, one_mul])

private theorem fixed_cartanInvolution (d : Data L) :
    SymmetricEigenspaces.fixedSubgroupValue (cartanInvolution d) =
      (compactSubgroupValue d).comap (identityComponentValue L).subtype := by
  ext h
  change cartanInvolution d h = h ↔ h.val ∈ compactSubgroupValue d
  exact Subtype.ext_iff.trans (((GeoEleven.D01.AdjointPolar.compactAndFixed d).2 h).1.symm)

private theorem cartanInvolution_smooth (d : Data L)
    {B : Submodule ℝ (End L)} [b : ChartedSpace B H] [IsManifold 𝓘(ℝ, B) ∞ H]
    (hi : SmoothEmbedding 𝓘(ℝ, B) I ((identityComponentValue L).subtype : H → U)) :
    ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ (cartanInvolution d) := by
  letI : T2Space U := Units.isOpenEmbedding_val.isEmbedding.t2Space
  letI : SecondCountableTopology U := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  letI : T2Space H := IsEmbedding.subtypeVal.t2Space
  letI : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨A, _, c, m, _, _, _, lift, compare⟩ :=
    GeoEleven.closedSubgroup (E := End L) H (GeoEleven.AutomorphismLie.identityComponentClosed)
  let f (h : H) : U := thetaUnit d * h.val * thetaUnit d
  have hf : ContMDiff 𝓘(ℝ, B) I ∞ f :=
    (contMDiff_const.mul hi.1.1).mul contMDiff_const
  have hs := lift f (fun h => theta_conj_mem d h.prop) hf
  obtain ⟨D, hD⟩ := compare b ⟨inferInstance, hi⟩
  have h := D.symm.contMDiff.comp hs
  have hDs (h : H) : D.symm h = h := by
    calc
      D.symm h = D.symm (D h) := congrArg (fun x => D.symm x) (hD h).symm
      _ = h := D.symm_apply_apply h
  exact h.congr (fun h => (hDs (cartanInvolution d h)).symm)

end Symmetry


section Metric

variable {E M F N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "MetricM" => RiemannianMetricData (M := M) I
local notation "MetricN" => RiemannianMetricData (M := N) J

private theorem mfderiv_symm_apply (D : M ≃ₘ^∞⟮I, J⟯ N) (x : M) (v : E) :
    (show E from mfderiv J I D.symm (D x) (mfderiv I J D x v)) = v := by
  have h := mfderiv_comp_apply x (D.symm.contMDiff.mdifferentiableAt (by simp))
    (D.contMDiff.mdifferentiableAt (by simp)) v
  have hfun : (D.symm : N → M) ∘ D = id := funext D.symm_apply_apply
  rw [hfun, mfderiv_id] at h
  exact h.symm

private theorem conj_derivative (D : M ≃ₘ^∞⟮I, J⟯ N) (s : N ≃ₘ^∞⟮J, J⟯ N)
    (x : M) (v : E) :
    (show E from mfderiv I I ((D.trans s).trans D.symm) x v) =
      mfderiv J I D.symm (s (D x)) (mfderiv J J s (D x) (mfderiv I J D x v)) := by
  change (show E from mfderiv I I (D.symm ∘ (s ∘ D)) x v) = _
  rw [mfderiv_comp_apply x (D.symm.contMDiff.mdifferentiableAt (by simp))
    ((s.contMDiff.comp D.contMDiff).mdifferentiableAt (by simp)),
    mfderiv_comp_apply x (s.contMDiff.mdifferentiableAt (by simp))
      (D.contMDiff.mdifferentiableAt (by simp))]
  rfl

private theorem conjugate_preservesMetric (D : M ≃ₘ^∞⟮I, J⟯ N)
    (g : MetricM) (h : MetricN)
    (hD : h.inner = pullbackTangentFormValue («I» := J) («J» := I) D.symm g.inner)
    (s : N ≃ₘ^∞⟮J, J⟯ N)
    (hs : ∀ (x : N) (v w : F),
      h.inner (s x) (mfderiv J J s x v) (mfderiv J J s x w) = h.inner x v w)
    (x : M) (v w : E) :
    let t := (D.trans s).trans D.symm
    g.inner (t x) (mfderiv I I t x v) (mfderiv I I t x w) = g.inner x v w := by
  dsimp only
  have hpoint (y : N) (a b : F) :
      h.inner y a b =
        g.inner (D.symm y) (mfderiv J I D.symm y a) (mfderiv J I D.symm y b) := by
    rw [hD]
    rfl
  let v' : F := mfderiv I J D x v
  let w' : F := mfderiv I J D x w
  let y := s (D x)
  let dv : F := mfderiv J J s (D x) v'
  let dw : F := mfderiv J J s (D x) w'
  calc
    _ = g.inner (D.symm y) (mfderiv J I D.symm y dv) (mfderiv J I D.symm y dw) :=
      congrArg₂ (fun (a b : E) => g.inner (D.symm y) a b)
        (conj_derivative D s x v) (conj_derivative D s x w)
    _ = h.inner y dv dw := (hpoint y dv dw).symm
    _ = h.inner (D x) v' w' := hs (D x) v' w'
    _ = g.inner (D.symm (D x)) (mfderiv J I D.symm (D x) v')
        (mfderiv J I D.symm (D x) w') := hpoint (D x) v' w'
    _ = g.inner x v w :=
      (congrArg₂ (fun (a b : E) => g.inner (D.symm (D x)) a b)
        (mfderiv_symm_apply D x v) (mfderiv_symm_apply D x w)).trans
        (congrArg (fun y : M => g.inner y v w) (D.symm_apply_apply x))

open private tangentMap_cast from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricPairIsometries

private theorem symmetry_of_transported_metric (D : M ≃ₘ^∞⟮I, J⟯ N)
    (g : MetricM) (h : MetricN)
    (hD : h.inner = pullbackTangentFormValue («I» := J) («J» := I) D.symm g.inner)
    (hh : IsGloballySymmetricValue h) : IsGloballySymmetricValue g := by
  intro x
  obtain ⟨s, hsfix, hsderiv⟩ := hh (D x)
  let t := (D.trans s.val).trans D.symm
  have ht : pullbackTangentFormValue («I» := I) («J» := I) t g.inner = g.inner := by
    funext y
    ext v w
    exact conjugate_preservesMetric D g h hD s.val (fun z a b => by
      exact DFunLike.congr_fun (DFunLike.congr_fun (congrFun s.prop z) a) b) y v w
  have hfix : t x = x := by
    change D.symm (s.val (D x)) = x
    rw [hsfix, D.symm_apply_apply]
  refine ⟨⟨t, ht⟩, hfix, (tangentMap_cast (f := t) hfix).trans ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hds : (show F from mfderiv J J s.val (D x) (mfderiv I J D x v)) =
      -mfderiv I J D x v := by
    have h := (tangentMap_cast (f := s.val) hsfix).symm.trans hsderiv
    exact DFunLike.congr_fun h (mfderiv I J D x v)
  change (show E from mfderiv I I t x v) = -v
  refine (conj_derivative D s.val x v).trans ?_
  refine (congrArg (fun w : F =>
    (show E from mfderiv J I D.symm (s.val (D x)) w)) hds).trans ?_
  rw [map_neg]
  apply congrArg Neg.neg
  exact (congrArg (fun y : N =>
    (show E from mfderiv J I D.symm y (mfderiv I J D x v))) hsfix).trans
    (mfderiv_symm_apply D x v)

private theorem metric_gram_nonneg (g : MetricM) (x : M) (v w : E) :
    0 ≤ g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
  by_cases hv : v = 0
  · subst v
    simp
  let a := g.inner x v v
  let b := g.inner x v w
  let c := g.inner x w w
  have ha : 0 < a := g.pos x v hv
  have hnonneg (z : E) : 0 ≤ g.inner x z z := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (g.pos x z hz).le
  let B₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inner x
  have hbw : B₀ w v = b := g.symm x w v
  have h : 0 ≤ B₀ (a • w - b • v) (a • w - b • v) := hnonneg _
  simp only [map_sub, sub_apply, map_smul, smul_apply,
    smul_eq_mul, hbw] at h
  change 0 ≤ a * (a * c - b * b) - b * (a * b - b * a) at h
  have hp : 0 ≤ a * (a * c - b ^ 2) := by nlinarith only [h]
  exact nonneg_of_mul_nonneg_right hp ha

end Metric

section Curvature

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)

private theorem exists_curvature_tensor (g : RiemannianMetricData (M := M) I)
    (C : AffineConnectionValue (M := M) I) (hC : IsLeviCivitaValue g C) :
    ∃ R : CurvatureTensorData (M := M) I, RepresentsAffineCurvatureValue C R := by
  let n := Module.finrank ℝ E
  let a : E ≃L[ℝ] SmoothManifolds.ModelData.Euclidean n :=
    (Module.finBasis ℝ E).equivFunL
  obtain ⟨S, hS⟩ := GeoEleven.GenomeAtlas.toGenome (M := M) a
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := GeoEleven.GenomeCurvature.comparison a S hS
  obtain ⟨R, hR⟩ := h g C hC
  exact ⟨R, hR.represents⟩

private theorem curvature_isometry (g : RiemannianMetricData (M := M) I)
    (C : AffineConnectionValue (M := M) I) (hC : IsLeviCivitaValue g C)
    (R : CurvatureTensorData (M := M) I) (hR : RepresentsAffineCurvatureValue C R)
    (D : M ≃ₘ^∞⟮I, I⟯ M)
    (hD : pullbackTangentFormValue («I» := I) («J» := I) D g.inner = g.inner)
    (p : M) (x y z : E) :
    (show E from mfderiv I I D p (R.val p x y z)) =
      R.val (D p) (mfderiv I I D p x) (mfderiv I I D p y) (mfderiv I I D p z) := by
  obtain ⟨X, hX⟩ := smoothField_value (x := p) x
  obtain ⟨Y, hY⟩ := smoothField_value (x := p) y
  obtain ⟨Z, hZ⟩ := smoothField_value (x := p) z
  have h := GeoEleven.GeodesicNaturality.curvature hC hC D hD X Y Z
  have hp := congrArg (fun W : SmoothVectorFieldValue (M := M) I => (show E from W (D p))) h
  change (show E from mfderiv I I D (D.symm (D p))
      (affineCurvatureValue C X Y Z (D.symm (D p)))) =
    affineCurvatureValue C (pushforwardFieldValue D X) (pushforwardFieldValue D Y)
      (pushforwardFieldValue D Z) (D p) at hp
  rw [D.symm_apply_apply, ← hR X Y Z,
    ← hR (pushforwardFieldValue D X) (pushforwardFieldValue D Y) (pushforwardFieldValue D Z)] at hp
  change (show E from mfderiv I I D p (R.val p (X p) (Y p) (Z p))) =
    R.val (D p) (mfderiv I I D (D.symm (D p)) (X (D.symm (D p))))
      (mfderiv I I D (D.symm (D p)) (Y (D.symm (D p))))
      (mfderiv I I D (D.symm (D p)) (Z (D.symm (D p)))) at hp
  rwa [D.symm_apply_apply, hX, hY, hZ] at hp

end Curvature

section Quotient

variable {E G B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {K : Subgroup G}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [T2Space (G ⧸ K)] [SecondCountableTopology (G ⧸ K)]
  [ChartedSpace B (G ⧸ K)] [IsManifold 𝓘(ℝ, B) ∞ (G ⧸ K)]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, B)
local notation "L" => GroupLieAlgebra I G
local notation "Q" => G ⧸ K
local notation "q" => (QuotientGroup.mk : G → Q)
local notation "o" => q (1 : G)
local instance : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
local instance : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
local instance : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)

private theorem cartanCurvature (d : Data L) (P : ReductivePresentationValue (E := E) K)
    (hp : P.m = pValue L d) (hk : subgroupLieSubmoduleValue (E := E) K = kValue L d)
    (hq : SmoothSubmersion I J q)
    (hs : ContMDiffSMul I J ∞ G Q)
    (hb : ∀ g : G, Bijective
      ((frameValue (E := E) (H := K) (B := B) g).toLinearMap.comp P.m.subtype))
    (e : P.m ≃ₗ[ℝ] TangentSpace J o)
    (he : ∀ x : P.m, e x = mfderiv I J q (1 : G) x.val)
    (C : AffineConnectionValue (M := Q) J)
    (hC : RealizesValue P 0 hs hb C)
    (R : CurvatureTensorData (M := Q) J) (hR : RepresentsAffineCurvatureValue C R)
    (x y z : P.m) :
    (e.symm (R.val o (e x) (e y) (e z))).val = -⁅⁅x.val, y.val⁆, z.val⁆ := by
  obtain ⟨X, hX⟩ := smoothField_value (x := o) (e x)
  obtain ⟨Y, hY⟩ := smoothField_value (x := o) (e y)
  obtain ⟨Z, hZ⟩ := smoothField_value (x := o) (e z)
  have hx := (component_at_origin P hb e he X).trans (by rw [hX, e.symm_apply_apply])
  have hy := (component_at_origin P hb e he Y).trans (by rw [hY, e.symm_apply_apply])
  have hz := (component_at_origin P hb e he Z).trans (by rw [hZ, e.symm_apply_apply])
  have h := curvature_components P hb hs hq.1 0 C hC X Y Z
  dsimp only at h
  rw [hx, hy, hz] at h
  have hc := congrArg Subtype.val (component_at_origin P hb e he (affineCurvatureValue C X Y Z))
  rw [← hX, ← hY, ← hZ, hR X Y Z]
  rw [hc.symm.trans h]
  simp only [LinearMap.zero_apply, Submodule.coe_zero, sub_self, zero_sub, neg_inj]
  change ⁅(bracketHValue P x y).val, z.val⁆ = _
  rw [(cartanBracket d P hp hk x y).2]

private theorem sectional_nonpos_of_origin (hs : ContMDiffSMul I J ∞ G Q)
    (g : InvariantMetric (F := B) hs)
    (C : AffineConnectionValue (M := Q) J) (hC : IsLeviCivitaValue g.val C)
    (R : CurvatureTensorData (M := Q) J) (hR : RepresentsAffineCurvatureValue C R)
    (horigin : ∀ x y : TangentSpace J o, curvatureFormValue g.val R o x y y x ≤ 0)
    (p : Q) (x y : TangentSpace J p) (hxy : LinearIndependent ℝ ![x, y]) :
    sectionalCurvatureValue g.val R p x y hxy ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (metric_gram_nonneg g.val p x y)
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective p
  let D := cosetLeftValue K hs b
  have hDo : D o = q b := by change q (b * 1) = q b; rw [mul_one]
  have hD : pullbackTangentFormValue («I» := J) («J» := J) D g.val.inner = g.val.inner := by
    funext x
    ext v w
    exact g.prop b x v w
  let e := D.mfderivToContinuousLinearEquiv (by simp) o
  let x₀ : B := e.symm x
  let y₀ : B := e.symm y
  change g.val.inner (q b) (R.val (q b) x y y) x ≤ 0
  have hx : (show B from mfderiv J J D o x₀) = x := e.apply_symm_apply x
  have hy : (show B from mfderiv J J D o y₀) = y := e.apply_symm_apply y
  have h := curvature_isometry g.val C hC R hR D hD o x₀ y₀ y₀
  change (show B from mfderiv J J D o (R.val o x₀ y₀ y₀)) =
    R.val (D o) (mfderiv J J D o x₀) (mfderiv J J D o y₀) (mfderiv J J D o y₀) at h
  have hg : g.val.inner (D o) (mfderiv J J D o (R.val o x₀ y₀ y₀))
      (mfderiv J J D o x₀) = g.val.inner o (R.val o x₀ y₀ y₀) x₀ := g.prop b o _ _
  let Rb : B →ₗ[ℝ] B →ₗ[ℝ] B →ₗ[ℝ] B := R.val (D o)
  have hEval : Rb (mfderiv J J D o x₀) (mfderiv J J D o y₀) (mfderiv J J D o y₀) =
      Rb x y y := by
    change Rb (show B from mfderiv J J D o x₀) (show B from mfderiv J J D o y₀)
      (show B from mfderiv J J D o y₀) = _
    rw [hx, hy]
  have hg' := congrArg₂ (fun v w : B => g.val.inner (D o) v w) (h.trans hEval) hx
  have hb := congrArg (fun p : Q => g.val.inner p (R.val p x y y) x) hDo
  exact (hb.symm.trans (hg'.symm.trans hg)).le.trans (horigin x₀ y₀)

end Quotient

section Transport

variable {E G F H B B' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Group H] [TopologicalSpace H] [ChartedSpace F H]
  {K : Subgroup G} {K' : Subgroup H}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [ChartedSpace B (G ⧸ K)] [IsManifold 𝓘(ℝ, B) ∞ (G ⧸ K)]
  [NormedAddCommGroup B'] [NormedSpace ℝ B'] [FiniteDimensional ℝ B']
  [ChartedSpace B' (H ⧸ K')] [IsManifold 𝓘(ℝ, B') ∞ (H ⧸ K')]

private theorem invariantMetric_transport
    (hs : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ G (G ⧸ K))
    (hs' : ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, B') ∞ H (H ⧸ K'))
    (a : G →* H) (ha : Surjective a) (D : (G ⧸ K) ≃ₘ⟮𝓘(ℝ, B), 𝓘(ℝ, B')⟯ (H ⧸ K'))
    (hD : ∀ g : G, ∀ x : G ⧸ K, D (g • x) = a g • D x)
    (g : InvariantMetric (F := B) hs) :
    ∃ h : InvariantMetric (F := B') hs',
      h.val.inner = pullbackTangentFormValue («I» := 𝓘(ℝ, B')) («J» := 𝓘(ℝ, B)) D.symm g.val.inner := by
  let I := 𝓘(ℝ, B)
  let J := 𝓘(ℝ, B')
  obtain ⟨h, hh⟩ := exists_riemannianMetric_pullback
    («I» := J) («J» := I) (f := D.symm)
    ⟨D.symm.contMDiff, fun x => (D.symm.mfderivToContinuousLinearEquiv (by simp) x).injective⟩ g.val
  refine ⟨⟨h, ?_⟩, hh⟩
  rintro b x v w
  obtain ⟨b, rfl⟩ := ha b
  let L := cosetLeftValue K hs b
  let L' := cosetLeftValue K' hs' (a b)
  have hcomp : (D.symm : _ → _) ∘ L' = L ∘ D.symm := by
    funext x
    apply D.injective
    change D (D.symm (a b • x)) = D (b • D.symm x)
    rw [D.apply_symm_apply, hD, D.apply_symm_apply]
  have hchain (z : B') :
      (show B from mfderiv J I D.symm (L' x) (mfderiv J J L' x z)) =
        mfderiv I I L (D.symm x) (mfderiv J I D.symm x z) := by
    rw [← mfderiv_comp_apply x (D.symm.contMDiff.mdifferentiableAt (by simp))
      (L'.contMDiff.mdifferentiableAt (by simp)), hcomp,
      mfderiv_comp_apply x (L.contMDiff.mdifferentiableAt (by simp))
        (D.symm.contMDiff.mdifferentiableAt (by simp))]
  have hpt := congrFun hcomp x
  change h.inner (L' x) (mfderiv J J L' x v) (mfderiv J J L' x w) = h.inner x v w
  rw [hh]
  change g.val.inner (D.symm (L' x)) _ _ = g.val.inner (D.symm x) _ _
  let v' : B := mfderiv J I D.symm x v
  let w' : B := mfderiv J I D.symm x w
  let dv : B := mfderiv I I L (D.symm x) v'
  let dw : B := mfderiv I I L (D.symm x) w'
  calc
    _ = g.val.inner (D.symm (L' x)) dv dw :=
      congrArg₂ (fun (v w : B) => g.val.inner (D.symm (L' x)) v w) (hchain v) (hchain w)
    _ = g.val.inner (L (D.symm x)) dv dw :=
      congrArg (fun y : G ⧸ K => g.val.inner y dv dw) hpt
    _ = _ := g.prop b (D.symm x) v' w'

end Transport

open Specs.GeoEleven.D01.CartanMetric

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The Cartan metric conclusions conditional on the symmetric-pair theorem. -/
theorem cartanMetric_conditional
    (symmetricPair : Specs.GeoEleven.SymmetricPair.symmetricPairType.{u,u}) :
    cartanMetricType.{u,v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ I L
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d hZ
  let H := identityComponentValue L
  let Kbar := (compactSubgroupValue d).comap H.subtype
  let p : Submodule ℝ E := pValue L d
  obtain ⟨A, cH, mH, lH, hinc, j, hj, a, ha, haSurj, haSmooth, haLocal, _, _, _, _, hda⟩ :=
    (GeoEleven.D01.adjointCover (E := E) (G := G)) d.radical_eq_bot hZ
  let IH := 𝓘(ℝ, A)
  letI := cH
  letI := mH
  letI := lH
  letI : T2Space (End L)ˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  letI : SecondCountableTopology (End L)ˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  letI : T2Space H := IsEmbedding.subtypeVal.t2Space
  letI : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  let K := (compactSubgroupValue d).comap (H.subtype.comp a)
  let q : G → G ⧸ K := QuotientGroup.mk
  let f := H.subtype.comp a
  have hf : ContMDiff I 𝓘(ℝ, End L) ∞ f := hinc.1.1.comp haSmooth
  have hdf (X : L) : LieGroups.groupHomDifferentialValue f X = adEnd X := by
    have hc := GeoEleven.groupHomDifferential_comp a H.subtype haSmooth hinc.1.1
    have hcx := DFunLike.congr_fun hc X
    change LieGroups.groupHomDifferentialValue f X =
      LieGroups.groupHomDifferentialValue H.subtype (LieGroups.groupHomDifferentialValue a X) at hcx
    rw [hcx]
    let w := LieGroups.groupHomDifferentialValue (E := E) (F := A) a X
    have hchain := mfderiv_comp_apply («I» := IH) (I' := 𝓘(ℝ, End L)) (I'' := 𝓘(ℝ, End L))
      (f := (H.subtype : H → (End L)ˣ)) (g := (Units.val : (End L)ˣ → End L)) (1 : H)
      ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
      (hinc.1.1.mdifferentiableAt (by simp)) w
    rw [unitsDerivative] at hchain
    change (show End L from mfderiv IH 𝓘(ℝ, End L) (fun t : H => t.val.val) 1 w) =
      (show End L from mfderiv IH 𝓘(ℝ, End L) (H.subtype : H → (End L)ˣ) 1 w) at hchain
    change GeoEleven.groupHomDifferential (E := A) (F := End L) H.subtype w = adEnd X
    rw [GeoEleven.groupHomDifferential_apply]
    change (show End L from mfderiv IH 𝓘(ℝ, End L) (H.subtype : H → (End L)ˣ) 1 w) = adEnd X
    rw [← hchain]
    let topL := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    apply @ContinuousLinearMap.ext ℝ ℝ _ _ (RingHom.id ℝ) L topL _ L topL _ _ _
    intro y
    exact (hj w y).symm.trans ((congrArg (fun D : LieDerivation ℝ L L => D y) (hda X)).trans
      (DFunLike.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply (R := ℝ) X) y))
  obtain ⟨hK, hk⟩ := cartanDirections d f hf hdf
  obtain ⟨P, hp⟩ := cartanComplement d a ha hK hk
  obtain ⟨b, hbInv, hbKill⟩ := cartanInner d a ha hp
  have hNat : IsNaturallyReductiveValue P b := by
    refine ⟨hbInv, fun x y z => ?_⟩
    rw [(cartanBracket d P hp hk x y).1, (cartanBracket d P hp hk x z).1]
    simp
  obtain ⟨t2, sc, B, c, m, hq, hs, hframe, e, he, hmetric⟩ :=
    GeoEleven.NaturalGeodesics.naturalGeodesics K P
  let J := 𝓘(ℝ, B)
  letI : T2Space (G ⧸ K) := t2
  letI : SecondCountableTopology (G ⧸ K) := sc
  letI : ChartedSpace B (G ⧸ K) := c
  letI : IsManifold J ∞ (G ⧸ K) := m
  let o := q 1
  obtain ⟨g, C, α, hg, hLC, _, hReal, _, hNatC⟩ := hmetric b hbInv
  obtain ⟨hα, hgeo⟩ := hNatC hNat
  have hα₀ : α = 0 := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change α x y = 0
    rw [hα, (cartanBracket d P hp hk x y).1, smul_zero]
  have hC : RealizesValue P 0 hs hframe C := by rw [← hα₀]; exact hReal
  obtain ⟨R, hR⟩ := exists_curvature_tensor g.val C hLC
  have hcurv := cartanCurvature (K := K) d P hp hk hq hs hframe e he C hC R hR
  have horigin (x y : P.m) :
      curvatureFormValue g.val R o (e x) (e y) (e y) (e x) =
        killingFormValue L ⁅x.val, y.val⁆ ⁅x.val, y.val⁆ ∧
        killingFormValue L ⁅x.val, y.val⁆ ⁅x.val, y.val⁆ ≤ 0 ∧
        (killingFormValue L ⁅x.val, y.val⁆ ⁅x.val, y.val⁆ = 0 ↔ ⁅x.val, y.val⁆ = 0) := by
    have hx : x.val ∈ pValue L d := hp ▸ x.prop
    have hy : y.val ∈ pValue L d := hp ▸ y.prop
    have h := killing_pairing_bracket d hx hy
    refine ⟨?_, h.2⟩
    let z := e.symm (R.val o (e x) (e y) (e y))
    have hz : z.val = -⁅⁅x.val, y.val⁆, y.val⁆ := hcurv x y y
    change g.val.inner o (R.val o (e x) (e y) (e y)) (e x) = _
    have hez : e z = R.val o (e x) (e y) (e y) := e.apply_symm_apply _
    rw [← hez, hg z x, hbKill, hz]
    exact h.1
  have hsectional := sectional_nonpos_of_origin (K := K) hs g C hLC R hR (fun x y => by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [(horigin x y).1]
    exact (horigin x y).2.1)
  obtain ⟨a', ha', _, _, _, _, T, _, cK, mK, _, _, _, _, r, hr⟩ :=
    GeoEleven.D01.CartanPolar.cartanPolar (E := E) (G := G) d hZ
  have haa := adjointLift_unique a' a ha' ha
  subst a'
  let AK : Submodule ℝ E := T.toSubmodule
  letI : ChartedSpace AK K := cK
  letI : IsManifold 𝓘(ℝ, AK) ∞ K := mK
  obtain ⟨polar, hpolar⟩ := polar_diffeomorph_coset K hq
    (fun X : p => Exponential.expValue (E := E) (G := G) X.val) r hr
  have hSym : IsGloballySymmetricValue g.val := by
    let σ := cartanInvolution d
    have hsigma : ContMDiff IH IH ∞ σ := cartanInvolution_smooth d hinc
    have hfix : SymmetricEigenspaces.fixedSubgroupValue σ = Kbar := fixed_cartanInvolution d
    have hlo : SymmetricEigenspaces.ContainsFixedIdentityComponent σ Kbar := by
      rw [← hfix]
      rintro y ⟨h, _, rfl⟩
      exact h.prop
    obtain ⟨tbar, scbar, _, _, _, Fbar, cbar, mbar, hqbar, hsbar, _, _, hSymbar⟩ :=
      symmetricPair σ σ.left_inv hsigma Kbar hlo hfix.ge
    letI : T2Space (H ⧸ Kbar) := tbar
    letI : SecondCountableTopology (H ⧸ Kbar) := scbar
    letI : ChartedSpace Fbar (H ⧸ Kbar) := cbar
    letI : IsManifold 𝓘(ℝ, Fbar) ∞ (H ⧸ Kbar) := mbar
    obtain ⟨D, _, hDaction⟩ := localDiffeomorph_coset K Kbar a rfl haLocal haSurj hq hqbar
    obtain ⟨gbar, hgbar⟩ := invariantMetric_transport hs hsbar a haSurj D hDaction g
    exact symmetry_of_transported_metric D g.val gbar.val hgbar (hSymbar gbar).1
  let jP : p ≃ₗ[ℝ] P.m := LinearEquiv.ofEq _ _ hp.symm
  let ep := jP.trans e
  refine ⟨a, ha, t2, sc, B, c, m, hq, ⟨polar, hpolar⟩, hs, ep, g, C, R, ?_, ?_,
    hSym, hLC, hR, ?_, ?_, ?_, hsectional⟩
  · intro x
    exact he (jP x)
  · intro x y
    exact (hg (jP x) (jP y)).trans (hbKill (jP x) (jP y))
  · intro x
    exact hgeo (jP x)
  · intro x y z
    exact hcurv (jP x) (jP y) (jP z)
  · intro x y
    exact horigin (jP x) (jP y)

end GeoEleven.D01.CartanMetric

universe v8_closure_bf89e092283a8e94_u0 v8_closure_bf89e092283a8e94_u1
theorem _root_.«GeoEleven».«D01».«CartanMetric».«cartanMetric» : _root_.«Specs».«GeoEleven».«D01».«CartanMetric».«cartanMetricType».{v8_closure_bf89e092283a8e94_u0, v8_closure_bf89e092283a8e94_u1} :=
  @_root_.«GeoEleven».«D01».«CartanMetric».«cartanMetric_conditional».{v8_closure_bf89e092283a8e94_u0, v8_closure_bf89e092283a8e94_u1} (@_root_.«GeoEleven».«SymmetricPair».«symmetricPair».{v8_closure_bf89e092283a8e94_u0, v8_closure_bf89e092283a8e94_u0})
