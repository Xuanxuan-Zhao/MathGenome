import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Covariance

noncomputable section
namespace IndexGeometry.AN10.Twist.Spec
open MeasureTheory Covariance.Spec Haar.Spec
universe u v w
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

def convolutionType := ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G], System A G → Measure G →
    CompactlySupportedContinuousMap G A → CompactlySupportedContinuousMap G A → G → A
def convolution : convolutionType.{u,v} :=
  fun α μ f g s => ∫ t, f t * α.val t (g (t⁻¹ * s)) ∂μ

def involutionType := ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G], System A G → Measure G →
    CompactlySupportedContinuousMap G A → G → A
def involution : involutionType.{u,v} :=
  fun α μ f s => (delta μ s)⁻¹ • α.val s (star (f s⁻¹))

def joint : Prop := ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G),
    Continuous (fun x : G × A => α.val x.1 x.2)

def closed : Prop := ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (μ : Measure G), LeftHaar μ → ∀ f g : CompactlySupportedContinuousMap G A,
    (∃ h : CompactlySupportedContinuousMap G A, ⇑h = convolution α μ f g) ∧
    (∃ h : CompactlySupportedContinuousMap G A, ⇑h = involution α μ f)

def integratedRep : Prop := ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) (hμ : LeftHaar μ) (p : CovariantPair α H),
    ∃ T : CompactlySupportedContinuousMap G A →ₗ[ℂ] (H →L[ℂ] H),
      (∀ f ξ, T f ξ = integrated μ hμ p f ξ) ∧
      (∀ f g h : CompactlySupportedContinuousMap G A, ⇑h = convolution α μ f g → T h = T f * T g) ∧
      (∀ f h : CompactlySupportedContinuousMap G A, ⇑h = involution α μ f → T h = star (T f)) ∧
      (∀ f, ‖T f‖ ≤ ∫ s, ‖f s‖ ∂μ)

end IndexGeometry.AN10.Twist.Spec
