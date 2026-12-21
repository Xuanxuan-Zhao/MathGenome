import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.BundleCharts
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.RegularFiber
import Mathlib.Geometry.Manifold.Algebra.LieGroup

open Set MulOpposite
open scoped ContDiff Manifold

namespace Specs.GeoEleven.PrincipalShear

open _root_.GeoEleven
open Specs.GeoEleven.BundleCharts

/-- The regular-fiber model of the equal-projection locus in the ambient product. -/
abbrev PairModel (EP EB : Type*) [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (EP × EP) - Module.finrank ℝ EB))

/-- The regular-fiber model of a single fiber of the projection. -/
abbrev FiberModel (EP EB : Type*) [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ EP - Module.finrank ℝ EB))

abbrev BaseCoordinates (EB : Type*) [NormedAddCommGroup EB] [NormedSpace ℝ EB] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ EB))

section

variable {EB EP EH : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
  {B P H : Type*}
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [ChartedSpace EB B]
  [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace EP P]
  [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [ChartedSpace EH H]
  [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P]
  [Group H] [LieGroup 𝓘(ℝ, EH) ∞ H] [MulAction Hᵐᵒᵖ P]

variable (π : P → B)

local notation "IB" => 𝓘(ℝ, EB)
local notation "IP" => 𝓘(ℝ, EP)
local notation "IH" => 𝓘(ℝ, EH)
local notation "IA" => 𝓘(ℝ, PairModel EP EB)
local notation "IF" => 𝓘(ℝ, FiberModel EP EB)
local notation "Principal" => SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π

/-- A principal bundle projection is a surjective submersion. -/
def principalBundleSubmersion (_hπ : Principal) : Prop :=
  Function.Surjective π ∧ SmoothSubmersion IP IB π

/-- The shear is a diffeomorphism onto the equal-projection locus with its
embedded smooth structure. The second coordinate of its inverse is division. -/
def principalBundleShear (_hπ : Principal) : Prop :=
  letI : ChartedSpace (EP × EP) (P × P) := prodChartedSpace EP P EP P
  letI : ChartedSpace (EP × EH) (P × H) := prodChartedSpace EP P EH H
  let S : Set (P × P) := {z | π z.1 = π z.2}
  ∃ c : ChartedSpace (PairModel EP EB) S,
    IsSliceAtlas (E := EP × EP) (BaseCoordinates EB) S c ∧
    (letI := c
     IsManifold IA ∞ S ∧
     SmoothEmbedding IA 𝓘(ℝ, EP × EP) (Subtype.val : S → P × P) ∧
     ∃ e : (P × H) ≃ₘ⟮(IP).prod IH, IA⟯ S,
       (∀ z : P × H, (e z).val = (z.1, op z.2 • z.1)) ∧
       ContMDiff IA IH ∞ (fun z : S => (e.symm z).2) ∧
       (∀ z : S, ∃! h : H, op h • z.val.1 = z.val.2) ∧
       (∀ z : S, op (e.symm z).2 • z.val.1 = z.val.2) ∧
       ∀ (d : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π)
         (z : S), z.val.1 ∈ d.chart.source →
           (e.symm z).2 = (d.chart z.val.1).2⁻¹ * (d.chart z.val.2).2)

/-- Each fiber is an embedded nonempty smooth right torsor. Its orbit map
based at any point is an equivariant diffeomorphism from the group. -/
def principalBundleFiber (hπ : Principal) (b : B) : Prop :=
  let S := π ⁻¹' {b}
  Nonempty S ∧
  ∃ c : ChartedSpace (FiberModel EP EB) S,
    IsSliceAtlas (E := EP) (BaseCoordinates EB) S c ∧
    (letI := c
     letI : ChartedSpace (FiberModel EP EB × EH) (S × H) :=
       prodChartedSpace (FiberModel EP EB) S EH H
     IsManifold IF ∞ S ∧ SmoothEmbedding IF IP (Subtype.val : S → P) ∧
     ContMDiff ((IF).prod IH) IF ∞
       (fun z : S × H => (⟨op z.2 • z.1.val, (hπ.2.2.2.1 _ _).trans z.1.property⟩ : S)) ∧
     (∀ p q : S, ∃! h : H, op h • p.val = q.val) ∧
     ∀ p : S, ∃ e : H ≃ₘ⟮IH, IF⟯ S,
       (∀ h, (e h).val = op h • p.val) ∧
       (∀ h k : H, (e (h * k)).val = op k • (e h).val) ∧
       ∀ (d : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π),
         b ∈ d.baseSet → ∀ q : S,
           e.symm q = (d.chart p.val).2⁻¹ * (d.chart q.val).2)


end

def principalBundleSubmersionType : Prop :=
  ∀ {EB EP EH : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
  {B P H : Type*}
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [ChartedSpace EB B]
  [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace EP P]
  [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [ChartedSpace EH H]
  [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P]
  [Group H] [LieGroup 𝓘(ℝ, EH) ∞ H] [MulAction Hᵐᵒᵖ P]
    (π : P → B) (hπ : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π),
    principalBundleSubmersion π hπ

def principalBundleShearType : Prop :=
  ∀ {EB EP EH : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
  {B P H : Type*}
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [ChartedSpace EB B]
  [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace EP P]
  [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [ChartedSpace EH H]
  [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P]
  [Group H] [LieGroup 𝓘(ℝ, EH) ∞ H] [MulAction Hᵐᵒᵖ P]
    (π : P → B) (hπ : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π),
    principalBundleShear π hπ

def principalBundleFiberType : Prop :=
  ∀ {EB EP EH : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
  {B P H : Type*}
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [ChartedSpace EB B]
  [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace EP P]
  [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [ChartedSpace EH H]
  [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P]
  [Group H] [LieGroup 𝓘(ℝ, EH) ∞ H] [MulAction Hᵐᵒᵖ P]
    (π : P → B) (hπ : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π),
    ∀ b : B, principalBundleFiber π hπ b

end Specs.GeoEleven.PrincipalShear
