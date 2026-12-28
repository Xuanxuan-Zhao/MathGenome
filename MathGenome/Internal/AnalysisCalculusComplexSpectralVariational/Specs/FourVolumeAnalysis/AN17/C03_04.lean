import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PerturbedSupports

open Filter Topology
open VariationalNotes.Ch04.Specs (marginalFunction)
universe u v
namespace FourVolumeAnalysis.AN17.Specs

/-- AN17 2.4. The limit is taken through positive real times, and its
finite value is attained by a dual optimizer in each direction. -/
def perturbationSensitivity : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (f : X → WithTop ℝ) (g : Y → WithTop ℝ),
    Proper f → IsConvex f → Proper g → IsConvex g →
    (∃ x₀ ∈ effectiveDomain f, A x₀ ∈ effectiveDomain g ∧ ContinuousAt g (A x₀)) →
    ∀ p : ℝ, (⨅ x, toEReal (f x + g (A x))) = (p : EReal) →
    let Φ : X × Y → WithTop ℝ := fun z => f z.1 + g (A z.1 + z.2)
    let D := fun q : Y →L[ℝ] ℝ => -conjugate f (-(q.comp A)) - conjugate g q
    let S := {q | D q = ⨆ r, D r}
    S = subdifferential (marginalFunction Φ) 0 ∧
    (∀ h : Y, ∃ q ∈ S, (∀ r ∈ S, r h ≤ q h) ∧
      Tendsto (fun t : ℝ => (marginal Φ (t • h) - marginal Φ 0) * (t⁻¹ : ℝ))
        (𝓝[>] 0) (𝓝 (q h : EReal))) ∧
    ∀ q ∈ S, ∀ y : Y, marginal Φ 0 + (q y : EReal) ≤ marginal Φ y

end FourVolumeAnalysis.AN17.Specs
