import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.HaarIntegration

noncomputable section
namespace IndexGeometry.AN10.CcApprox.Spec
open MeasureTheory Haar.Spec
universe u v

local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

def single : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (F : G → E), Continuous F → HasCompactSupport F →
    ∃ K : Set G, IsCompact K ∧ tsupport F ⊆ K ∧
      ∀ ε : ℝ, 0 < ε → ∃ (s : Finset G) (f : G → Cc G),
        (∀ i ∈ s, tsupport (f i) ⊆ K) ∧
        (∀ x, ‖F x - ∑ i ∈ s, f i x • F i‖ < ε) ∧
        (∫ x, ‖F x - ∑ i ∈ s, f i x • F i‖ ∂μ) < ε

def rectangle : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : G × G → E), Continuous F → HasCompactSupport F →
    ∃ K : Set G, IsCompact K ∧ tsupport F ⊆ K ×ˢ K ∧
      ∀ ε : ℝ, 0 < ε → ∃ (s t : Finset G) (f h : G → Cc G),
        (∀ i ∈ s, tsupport (f i) ⊆ K) ∧ (∀ j ∈ t, tsupport (h j) ⊆ K) ∧
        ∀ x y, ‖F (x,y) - ∑ i ∈ s, ∑ j ∈ t, (f i x * h j y) • F (i,j)‖ < ε

end IndexGeometry.AN10.CcApprox.Spec
