import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ParamCircle

noncomputable section
open Complex Real Metric Filter Topology
namespace FourVolumes.AN05.Division

def monicFamily {n d : ℕ} (a : Fin d → Cn n → ℂ) (p : Cn n × ℂ) : ℂ :=
  p.2 ^ d + ∑ j : Fin d, a j p.1 * p.2 ^ (j : ℕ)

def remainderFamily {n d : ℕ} (b : Fin d → Cn n → ℂ) (p : Cn n × ℂ) : ℂ :=
  ∑ j : Fin d, b j p.1 * p.2 ^ (j : ℕ)

def divideExists : Prop :=
  ∀ {n d : ℕ} (P : Polynomial (Rn n)) (g : Rn (n+1)), 1 ≤ d → Distinguished P d →
  ∃ (G : Cn (n+1) → ℂ) (a b : Fin d → Cn n → ℂ) (Q : Cn n × ℂ → ℂ)
    (U : Set (Cn n)) (r : ℝ),
    (G : Germ (𝓝 (0 : Cn (n+1))) ℂ) = g.val ∧
    (∀ j, (a j : Germ (𝓝 (0 : Cn n)) ℂ) = (P.coeff j.val).val) ∧
    IsOpen U ∧ 0 ∈ U ∧ 0 < r ∧
    (∀ j, HolomorphicOn (a j) U ∧ HolomorphicOn (b j) U) ∧
    (∀ z ∈ U, ∀ w ∈ closedBall (0 : ℂ) r,
      DifferentiableAt ℂ G (Fin.snoc z w)) ∧
    (∀ z ∈ U, ∀ w : ℂ, monicFamily a (z,w) = 0 → ‖w‖ < r) ∧
    DifferentiableOn ℂ Q (U ×ˢ ball 0 r) ∧
    DifferentiableOn ℂ (remainderFamily b) (U ×ˢ ball 0 r) ∧
    ∀ z ∈ U, ∀ w ∈ ball (0 : ℂ) r,
      G (Fin.snoc z w) = monicFamily a (z,w) * Q (z,w) + remainderFamily b (z,w) ∧
      Q (z,w) = (2 * π * I : ℂ)⁻¹ * (∮ t in C(0,r),
        G (Fin.snoc z t) / (monicFamily a (z,t) * (t-w))) ∧
      remainderFamily b (z,w) = (2 * π * I : ℂ)⁻¹ * (∮ t in C(0,r),
        (monicFamily a (z,t) - monicFamily a (z,w)) / (t-w) *
          (G (Fin.snoc z t) / monicFamily a (z,t)))

end FourVolumes.AN05.Division
