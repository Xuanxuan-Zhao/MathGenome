import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ConjugateIntoTorusLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLieCentralizer
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.DenseTorusFlow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantMetric
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

open scoped ContDiff Manifold

noncomputable section

set_option linter.overlappingInstances false

namespace GeoEleven.C05

open Set
open Specs.GeoEleven.ClosedDirections (directionsValue)
open Specs.GeoEleven.TorusDefs (IsTorusValue IsMaximalTorusValue)
open Specs.GeoEleven.C06.BiInvariantMetric
open GeoEleven.C06.BiInvariantMetric

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "Ad" => adjointLinear (E := E) (G := G)

local instance : LieRing 𝔤 := Specs.GeoEleven.TangentLie.tangentLieRingValue
local instance : LieAlgebra ℝ 𝔤 := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue

/-- Push the dense flow from the torus with its embedded Lie group structure into the ambient group. -/
private theorem exists_dense_direction (T : Subgroup G) (hT : IsTorusValue T) :
    ∃ Y : 𝔤, Y ∈ directionsValue T ∧
      (T : Set G) ⊆ closure (range (fun t : ℝ => Exponential.exp (E := E) (t • Y))) := by
  let : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.2.2 }
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT.1
  let : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.2.1
  let : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨L, _, c, m, g, hEmb, _, _, _⟩ :=
    GeoEleven.closedSubgroup.{_, _, 0, 0, 0} (E := E) T hT.1.isClosed
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A T := c
  let : IsManifold 𝓘(ℝ, A) ∞ T := m
  let : LieGroup 𝓘(ℝ, A) ∞ T := g
  obtain ⟨y, hy⟩ := denseTorusFlow (E := A) (T := T)
  let D : A →L[ℝ] E := groupHomDifferential (E := A) (F := E) T.subtype
  have hMap (t : ℝ) : ((Exponential.exp (E := A) (t • y) : T) : G) =
      Exponential.exp (E := E) (t • D y) := by
    exact (Exponential.map_exp (E := A) (F := E) T.subtype hEmb.1.1 (t • y)).trans
      (congrArg (fun z : E => Exponential.exp (E := E) (G := G) z) (D.map_smul t y))
  have hMem (t : ℝ) : Exponential.exp (E := E) (t • D y) ∈ T :=
    hMap t ▸ Subtype.property (Exponential.exp (E := A) (t • y) : T)
  refine ⟨D y, hMem, ?_⟩
  intro x hx
  have hClosed : IsClosed {z : T | (z : G) ∈ closure
      (range (fun t : ℝ => Exponential.exp (E := E) (t • D y)))} :=
    isClosed_closure.preimage continuous_subtype_val
  exact isClosed_property hy hClosed (fun t => subset_closure ⟨t, (hMap t).symm⟩) ⟨x, hx⟩

private theorem adjoint_flow_eq_exp (U : 𝔤) (t : ℝ) :
    Ad (Exponential.exp (E := E) (t • U)) =
      NormedSpace.exp (t • adOperator (E := E) (G := G) U) := by
  change Specs.GeoEleven.Adjoint.adjointLinearValue (E := E)
    (Specs.GeoEleven.Exponential.expValue (E := E) (t • U)) =
      NormedSpace.exp (t • Specs.GeoEleven.AdExp.adOperatorValue (E := E) (G := G) U)
  rw [adjoint_exp]
  congr 1
  ext v
  change Specs.GeoEleven.InfinitesimalAdjoint.adValue (E := E) (G := G) (t • U) v =
    t • Specs.GeoEleven.InfinitesimalAdjoint.adValue (E := E) (G := G) U v
  rw [map_smul]
  rfl

private theorem hasDerivAt_adjoint_flow (U V : 𝔤) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Ad (Exponential.exp (E := E) (s • U)) V)
      (Ad (Exponential.exp (E := E) (t • U)) (show 𝔤 from ⁅U, V⁆) : E) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := (hasDerivAt_exp_smul_const
    (adOperator (E := E) (G := G) U) t).clm_apply (hasDerivAt_const t (show E from V))
  simp only [adjoint_flow_eq_exp]
  rw [map_zero, add_zero] at h
  exact h

private theorem adjoint_flow_fixed (U V : 𝔤) (h : ⁅U, V⁆ = 0) (t : ℝ) :
    Ad (Exponential.exp (E := E) (t • U)) V = (V : E) := by
  let f : ℝ → E := fun s => Ad (Exponential.exp (E := E) (s • U)) V
  have hderiv (s : ℝ) : HasDerivAt f 0 s := by
    refine (hasDerivAt_adjoint_flow U V s).congr_deriv ?_
    rw [h]
    exact (Ad (Exponential.exp (E := E) (s • U))).map_zero
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  calc
    f t = f 0 := hconst
    _ = (show E from V) := by
      change (adjoint (E := E) (Exponential.exp ((0 : ℝ) • U)) : E →L[ℝ] E) V = V
      rw [zero_smul, Exponential.exp_zero, map_one]
      rfl

private theorem lie_eq_zero_iff_mem_directions [CompactSpace G] [ConnectedSpace G]
    (T : Subgroup G) (hT : IsMaximalTorusValue T) (Y Z : 𝔤)
    (hY : Y ∈ directionsValue T)
    (hDense : (T : Set G) ⊆ closure (range (fun t : ℝ => Exponential.exp (E := E) (t • Y)))) :
    ⁅Y, Z⁆ = 0 ↔ Z ∈ directionsValue T := by
  obtain ⟨L, hL, hCentralizer, _⟩ := maximalTorus_lieCentralizer (E := E) T hT
  rw [← hL] at hY ⊢
  refine ⟨fun hYZ => (hCentralizer Z).mp ?_, (hCentralizer Y).mpr hY Z⟩
  -- A vector fixed along the dense one-parameter subgroup is fixed on the torus.
  have hFixClosed : IsClosed {g : G | Ad g Z = (Z : E)} :=
    isClosed_eq (contMDiff_adjointLinear.continuous.clm_apply continuous_const) continuous_const
  have hFixed : ∀ g ∈ T, Ad g Z = (Z : E) := by
    intro g hg
    exact closure_minimal (range_subset_iff.mpr (adjoint_flow_fixed Y Z hYZ))
      hFixClosed (hDense hg)
  intro W hW
  have hWt : ∀ t : ℝ, Exponential.exp (E := E) (t • W) ∈ T := by
    change W ∈ directionsValue T
    rwa [← hL]
  have hzero : HasDerivAt (fun t : ℝ => Ad (Exponential.exp (E := E) (t • W)) Z) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (show E from Z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => hFixed _ (hWt t))
  have hWZ := (hasDerivAt_adjoint_flow W Z 0).unique hzero
  change (adjoint (E := E) (Exponential.exp ((0 : ℝ) • W)) : E →L[ℝ] E) (⁅W, Z⁆ : 𝔤) = 0 at hWZ
  rw [zero_smul, Exponential.exp_zero, map_one] at hWZ
  change ⁅W, Z⁆ = 0 at hWZ
  exact (lie_skew Z W).symm.trans ((congrArg Neg.neg hWZ).trans (neg_zero))

private theorem conjugateIntoTorusLie_aux [CompactSpace G] [ConnectedSpace G]
    (T : Subgroup G) (hT : IsMaximalTorusValue T) (X : 𝔤) :
    ∃ g : G, (show 𝔤 from Ad g X) ∈ directionsValue T := by
  obtain ⟨Y, hY, hDense⟩ := exists_dense_direction (E := E) T hT.1
  obtain ⟨m, hLeft, hRight⟩ := exists_biInvariantMetric (E := E) (G := G)
  let b : E →L[ℝ] E →L[ℝ] ℝ := m.inner (1 : G)
  have hInv : AdInvariant (G := G) b :=
    (rightInvariant_iff_adInvariant (E := E) (G := G) m hLeft).mp hRight
  let f : G → ℝ := fun g => b (Ad g X) Y
  have hCont : Continuous f :=
    (b.continuous.comp (contMDiff_adjointLinear.continuous.clm_apply continuous_const)).clm_apply
      continuous_const
  obtain ⟨g, _, hg⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hCont.continuousOn
  let Z : 𝔤 := Ad g X
  refine ⟨g, (lie_eq_zero_iff_mem_directions T hT Y Z hY hDense).mp ?_⟩
  have hCritical (U : 𝔤) : b (⁅U, Z⁆ : 𝔤) Y = 0 := by
    let c : ℝ → ℝ := fun t => f (Exponential.exp (E := E) (t • U) * g)
    have hc (t : ℝ) : c t = b (Ad (Exponential.exp (E := E) (t • U)) Z) Y := by
      change b ((adjoint (E := E) (Exponential.exp (t • U) * g) : E →L[ℝ] E) X) Y = _
      rw [map_mul]
      rfl
    have hMax : IsLocalMax c 0 := by
      apply (show IsMaxOn c Set.univ 0 from ?_).isLocalMax (by simp)
      intro t _
      change f (Exponential.exp (t • U) * g) ≤ f (Exponential.exp ((0 : ℝ) • U) * g)
      rw [zero_smul, Exponential.exp_zero, one_mul]
      exact hg (mem_univ _)
    have hEval : HasDerivAt c (b (Ad (Exponential.exp ((0 : ℝ) • U)) (⁅U, Z⁆ : 𝔤)) Y) 0 := by
      let B : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (show E from Y)).comp b
      have hB := B.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_adjoint_flow U Z 0)
      exact hB.congr_of_eventuallyEq (Filter.Eventually.of_forall hc)
    have h := hMax.hasDerivAt_eq_zero hEval
    change b ((adjoint (E := E) (Exponential.exp ((0 : ℝ) • U)) : E →L[ℝ] E) (⁅U, Z⁆ : 𝔤)) Y = 0 at h
    rwa [zero_smul, Exponential.exp_zero, map_one] at h
  have hPair (U : 𝔤) : b U (⁅Z, Y⁆ : 𝔤) = 0 := by
    have hSkew := ad_skew (E := E) (G := G) b hInv Z U Y
    change b (⁅Z, U⁆ : 𝔤) Y + b U (⁅Z, Y⁆ : 𝔤) = 0 at hSkew
    have hFirst : b (⁅Z, U⁆ : 𝔤) Y = 0 := by
      calc
        b (⁅Z, U⁆ : 𝔤) Y = b (-(⁅U, Z⁆ : 𝔤)) Y :=
          congrArg (fun V : 𝔤 => b V Y) (lie_skew Z U).symm
        _ = -(b (⁅U, Z⁆ : 𝔤) Y) :=
          congrArg (fun q : E →L[ℝ] ℝ => q Y) (map_neg b (show E from (⁅U, Z⁆ : 𝔤)))
        _ = 0 := (congrArg Neg.neg (hCritical U)).trans (neg_zero)
    calc
      b U (⁅Z, Y⁆ : 𝔤) = b (⁅Z, U⁆ : 𝔤) Y + b U (⁅Z, Y⁆ : 𝔤) := by
        rw [hFirst, zero_add]
      _ = 0 := hSkew
  have hZY : ⁅Z, Y⁆ = 0 := by
    by_contra h
    exact (m.pos 1 (⁅Z, Y⁆ : 𝔤) h).ne' (hPair ⁅Z, Y⁆)
  exact (lie_skew Y Z).symm.trans ((congrArg Neg.neg hZY).trans (neg_zero))

theorem conjugateIntoTorusLie :
    Specs.GeoEleven.ConjugateIntoTorusLie.conjugateIntoTorusLieType := @conjugateIntoTorusLie_aux

end GeoEleven.C05
