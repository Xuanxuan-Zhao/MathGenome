import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Bundle
import Mathlib.Geometry.Manifold.ContMDiff.Basic

open Set MulOpposite TopologicalSpace
open scoped ContDiff Manifold

namespace Specs.GeoEleven.BundleCharts

set_option linter.checkUnivs false

section Bundles

variable {EB EP EF : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {B P : Type*}
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]

/-- A smooth trivialization on the entire inverse image of an open subset of the base. -/
structure BundleChart (π : P → B) (F : Type*) [TopologicalSpace F] [ChartedSpace EF F] where
  baseSet : Opens B
  chart : OpenPartialHomeomorph P (B × F)
  source_eq : chart.source = π ⁻¹' (baseSet : Set B)
  target_eq : chart.target = (baseSet : Set B) ×ˢ univ
  over_base : ∀ p ∈ chart.source, (chart p).1 = π p
  smooth_toFun : ContMDiffOn 𝓘(ℝ, EP) (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) ∞ chart chart.source
  smooth_invFun : ContMDiffOn (𝓘(ℝ, EB).prod 𝓘(ℝ, EF)) 𝓘(ℝ, EP) ∞ chart.symm chart.target

def BundleChartType := type_of% @BundleChart

@[inherit_doc BundleChart]
abbrev BundleChartValue : BundleChartType := @BundleChart

/-- A smooth surjection locally isomorphic over the base to a product with F. -/
def SmoothFiberBundleValue (π : P → B) (F : Type*) [TopologicalSpace F] [ChartedSpace EF F] :
    Prop :=
  ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EB) ∞ π ∧ Function.Surjective π ∧
    ∀ b : B, ∃ c : BundleChart (EB := EB) (EP := EP) (EF := EF) π F, b ∈ c.baseSet

def SmoothFiberBundleType := type_of% @SmoothFiberBundleValue

end Bundles

section Sections

variable {EB EP : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {B P : Type*}
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]

/-- A smooth right inverse of the projection. -/
def SmoothBundleSectionValue (π : P → B) (s : B → P) : Prop :=
  ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EP) ∞ s ∧ ∀ b, π (s b) = b

def SmoothBundleSectionType := type_of% @SmoothBundleSectionValue

/-- A section on an open domain, with its inherited smooth charts. -/
def SmoothLocalBundleSectionValue (π : P → B) (U : Opens B) (s : U → P) : Prop :=
  ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EP) ∞ s ∧ ∀ b : U, π (s b) = (b : B)

def SmoothLocalBundleSectionType := type_of% @SmoothLocalBundleSectionValue

end Sections

section Principal

variable {EB EP EH : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {B P : Type*}
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]

/-- The right action preserves the projection. -/
def RightActionOverValue (H : Type*) [Group H] [MulAction Hᵐᵒᵖ P] (π : P → B) : Prop :=
  ∀ (p : P) (h : H), π (op h • p) = π p

def RightActionOverType := type_of% @RightActionOverValue

/-- A principal chart sends the right action to right multiplication on the
second coordinate. The action stays in the chart domain by its source equation
and the bundle's condition that the action is over the base. -/
structure PrincipalBundleChart (H : Type*) [Group H] [TopologicalSpace H] [ChartedSpace EH H]
    [MulAction Hᵐᵒᵖ P] (π : P → B) extends BundleChart (EB := EB) (EP := EP) (EF := EH) π H where
  equivariant : ∀ p ∈ chart.source, ∀ h : H, chart (op h • p) = ((chart p).1, (chart p).2 * h)

def PrincipalBundleChartType := type_of% @PrincipalBundleChart

@[inherit_doc PrincipalBundleChart]
abbrev PrincipalBundleChartValue : PrincipalBundleChartType := @PrincipalBundleChart

/-- The chart definition of a smooth principal bundle, relative to its given right action. -/
def SmoothPrincipalBundleValue (H : Type*) [Group H] [TopologicalSpace H] [ChartedSpace EH H]
    [MulAction Hᵐᵒᵖ P] (π : P → B) : Prop :=
  ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EB) ∞ π ∧ Function.Surjective π ∧
  SmoothActions.SmoothRightActionValue (E := EH) (G := H) (M := P) 𝓘(ℝ, EP) ∧
  RightActionOverValue H π ∧
  ∀ b : B, ∃ c : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π, b ∈ c.baseSet

def SmoothPrincipalBundleType := type_of% @SmoothPrincipalBundleValue

variable {EB' EP' : Type*}
  [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  [NormedAddCommGroup EP'] [NormedSpace ℝ EP']
  {B' P' : Type*}
  [TopologicalSpace B'] [ChartedSpace EB' B']
  [TopologicalSpace P'] [ChartedSpace EP' P']

/-- A smooth equivariant map of principal bundles with group H, covering a smooth base map. -/
def SmoothPrincipalBundleMapValue (H : Type*) [Group H] [MulAction Hᵐᵒᵖ P]
    [MulAction Hᵐᵒᵖ P'] (π : P → B) (π' : P' → B') (g : B → B') (f : P → P') : Prop :=
  ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EB') ∞ g ∧ ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EP') ∞ f ∧
  (∀ p, π' (f p) = g (π p)) ∧ ∀ (p : P) (h : H), f (op h • p) = op h • f p

def SmoothPrincipalBundleMapType := type_of% @SmoothPrincipalBundleMapValue

end Principal

section Vector

variable {EB EP : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : B → Type*} [∀ b, AddCommGroup (E b)]
  [TopologicalSpace (Bundle.TotalSpace V E)] [ChartedSpace EP (Bundle.TotalSpace V E)]

/-- In a linear trivialization the coordinate map on each fiber is a linear equivalence. -/
structure VectorBundleChart (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 V]
    [IsScalarTower ℝ 𝕜 V] [∀ b, Module 𝕜 (E b)]
    extends BundleChart (EB := EB) (EP := EP) (EF := V) (Bundle.TotalSpace.proj : Bundle.TotalSpace V E → B) V where
  linear_fiber : ∀ b ∈ baseSet, ∃ e : E b ≃ₗ[𝕜] V, ∀ v : E b,
    (chart (⟨b, v⟩ : Bundle.TotalSpace V E)).2 = e v

def VectorBundleChartType := type_of% @VectorBundleChart

@[inherit_doc VectorBundleChart]
abbrev VectorBundleChartValue : VectorBundleChartType := @VectorBundleChart

/-- A finite-rank real or complex vector bundle, given by covering smooth linear trivializations. -/
def SmoothVectorBundleValue (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
    [∀ b, Module 𝕜 (E b)] : Prop :=
  FiniteDimensional 𝕜 V ∧
  ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EB) ∞ (Bundle.TotalSpace.proj : Bundle.TotalSpace V E → B) ∧
  ∀ b : B, ∃ c : VectorBundleChart (EB := EB) (EP := EP) (V := V) (E := E) 𝕜, b ∈ c.baseSet

def SmoothVectorBundleType := type_of% @SmoothVectorBundleValue

/-- Changes of coordinates over an overlap act by linear equivalences on the fibers. -/
def vectorBundleChart_transition_linearType : Prop :=
  ∀ {EB EP : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : B → Type*} [∀ b, AddCommGroup (E b)]
    [TopologicalSpace (Bundle.TotalSpace V E)] [ChartedSpace EP (Bundle.TotalSpace V E)]
    (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 V]
    [IsScalarTower ℝ 𝕜 V] [∀ b, Module 𝕜 (E b)]
    (c d : VectorBundleChart (EB := EB) (EP := EP) (V := V) (E := E) 𝕜),
    ∀ b ∈ c.baseSet, b ∈ d.baseSet → ∃ L : V ≃ₗ[𝕜] V, ∀ v : V,
      d.chart (c.chart.symm (b, v)) = (b, L v)

variable {EB' EP' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  [NormedAddCommGroup EP'] [NormedSpace ℝ EP']
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace EB' B']
  {V' : Type*} {E' : B' → Type*} [∀ b, AddCommGroup (E' b)]
  [TopologicalSpace (Bundle.TotalSpace V' E')] [ChartedSpace EP' (Bundle.TotalSpace V' E')]

/-- A smooth vector bundle map over g, linear from the fiber at b to the fiber at g b. -/
def SmoothVectorBundleMapValue (𝕜 : Type*) [RCLike 𝕜] [∀ b, Module 𝕜 (E b)]
    [∀ b, Module 𝕜 (E' b)] (g : B → B') (f : Bundle.TotalSpace V E → Bundle.TotalSpace V' E') :
    Prop :=
  ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EB') ∞ g ∧ ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EP') ∞ f ∧
  ∀ b, ∃ L : E b →ₗ[𝕜] E' (g b), ∀ v : E b, f ⟨b, v⟩ = ⟨g b, L v⟩

def SmoothVectorBundleMapType := type_of% @SmoothVectorBundleMapValue

end Vector

end Specs.GeoEleven.BundleCharts
