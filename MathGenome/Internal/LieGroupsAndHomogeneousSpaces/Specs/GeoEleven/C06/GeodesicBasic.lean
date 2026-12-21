import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GenomeCurveDerivative
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

open Set
open scoped ContDiff Manifold
open SmoothManifolds.MaximalFlowData (CurveFamily flow flowDomain)

namespace Specs.GeoEleven.GeodesicBasic

open AffineDefs GeodesicDefs

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ E]

local notation "I" => 𝓘(ℝ, E)
local notation "TM" => TangentBundle I M

/-- The phase curve solves the initial value problem and extends every
solution through the same initial phase on an open time interval. -/
def IsMaximalThroughValue (C : AffineConnectionValue (M := M) I) (w : TM)
    (J : D13Unified.OpenTimeInterval) (q : ℝ → TM) : Prop :=
  0 ∈ J.carrier ∧ q 0 = w ∧
  IsGeodesicOnValue C (fun t => (q t).proj) (fun t => (q t).2) J.carrier ∧
  ∀ (K : D13Unified.OpenTimeInterval) (r : ℝ → TM),
    0 ∈ K.carrier → r 0 = w →
    IsGeodesicOnValue C (fun t => (r t).proj) (fun t => (r t).2) K.carrier →
    K.carrier ⊆ J.carrier ∧ EqOn q r K.carrier

/-- The family solves the original affine equation with each initial phase. -/
def IsMaximalFamilyValue (C : AffineConnectionValue (M := M) I)
    (F : CurveFamily TM) : Prop :=
  ∀ w, IsMaximalThroughValue C w (F.interval w) (F.curve w)

end

set_option linter.checkUnivs false in
def IsMaximalThroughType := type_of% @IsMaximalThroughValue

set_option linter.checkUnivs false in
def IsMaximalFamilyType := type_of% @IsMaximalFamilyValue

def maximal_uniqueType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E]
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (w : TangentBundle 𝓘(ℝ, E) M)
    (J K : D13Unified.OpenTimeInterval) (q r : ℝ → TangentBundle 𝓘(ℝ, E) M),
    IsMaximalThroughValue C w J q → IsMaximalThroughValue C w K r →
    J.carrier = K.carrier ∧ EqOn q r J.carrier

/-- Joint smoothness is in the original Mathlib structures on time, the
tangent bundle and the base. The radial identity uses the original
exponential defined by geodesic endpoints. -/
def family_existsType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)),
    ∃ F : CurveFamily (TangentBundle 𝓘(ℝ, E) M),
      IsMaximalFamilyValue C F ∧ IsOpen (flowDomain F) ∧
      ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, E).tangent)) (𝓘(ℝ, E).tangent) ∞
        (flow F) (flowDomain F) ∧
      ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, E).tangent)) 𝓘(ℝ, E) ∞
        (fun z => (flow F z).proj) (flowDomain F) ∧
      ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (t : ℝ),
        (t ∈ (F.interval ⟨p, v⟩).carrier ↔ t • v ∈ geodesicExpDomainValue C p) ∧
        ∀ ht : t • v ∈ geodesicExpDomainValue C p,
          geodesicExpValue C p ⟨t • v, ht⟩ = (F.curve ⟨p, v⟩ t).proj

end Specs.GeoEleven.GeodesicBasic
