import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DoubleRegular

noncomputable section
namespace IndexGeometry.AN10.TakaiSpan.Spec
open MeasureTheory Covariance.Spec FullNorm.Spec Haar.Spec Specs.FourierAN06.LCA
open scoped ZeroAtInfty
universe u v w z d
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
set_option maxHeartbeats 1800000

def identify : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
  {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (α : System A G)
  (μ : Measure G) (hμ : LeftHaar μ) [μ.IsHaarMeasure] [μ.Regular]
  (m : Measure (PontryaginDual G)) (hm : LeftHaar m), isCompatibleDualHaarValue μ m →
  ∀ {B : Type z} [NonUnitalCStarAlgebra B]
  (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B), IsFull α μ hμ j →
  ∀ (β : System B (PontryaginDual G)),
  (∀ χ (f : CompactlySupportedContinuousMap G A),
      ∃ g : CompactlySupportedContinuousMap G A,
        (∀ t, g t = (χ t : ℂ) • f t) ∧ β.val χ (j f) = j g) →
  ∀ {D : Type d} [NonUnitalCStarAlgebra D]
  (k : CompactlySupportedContinuousMap (PontryaginDual G) B →ₗ[ℂ] D), IsFull β m hm k →
  ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (p : CovariantPair α H), Function.Injective p.val.1 →
  let E := Lp H 2 μ
  ∃ (q : CovariantPair α E) (r : CovariantPair β E)
    (S : Star.Spec.Representation D E) (L : Cc G → E →L[ℂ] E)
    (N : C₀(G, ℂ) →L[ℂ] E →L[ℂ] E),
    (∀ a x, ⇑(q.val.1 a x) =ᵐ[μ] fun s => p.val.1 (α.val s⁻¹ a) (x s)) ∧
    (∀ t x, ⇑(q.val.2.val t x) =ᵐ[μ] fun s => x (t⁻¹*s)) ∧
    (∀ f x, r.val.1 (j f) x = integrated μ hμ q f x) ∧
    (∀ χ x, ⇑(r.val.2.val χ x) =ᵐ[μ] fun s => (χ s : ℂ) • x s) ∧
    (∀ g x, S (k g) x = integrated m hm r g x) ∧ Isometry S ∧
    (∀ f x, L f x = ∫ t, f t • q.val.2.val t x ∂μ) ∧
    (∀ h x, ⇑(N h x) =ᵐ[μ] fun s => h s • x s) ∧
    (∀ g : Cc (PontryaginDual G), ∃ h : C₀(G, ℂ),
      (∀ s, h s = ∫ χ, g χ * (χ s : ℂ) ∂m) ∧
      ∀ x, N h x = ∫ χ, g χ • r.val.2.val χ x ∂m) ∧
    Set.range S = (Submodule.span ℂ {T : E →L[ℂ] E |
      ∃ (a : A) (f : Cc G) (h : C₀(G, ℂ)), T = q.val.1 a * L f * N h}).topologicalClosure

end IndexGeometry.AN10.TakaiSpan.Spec
