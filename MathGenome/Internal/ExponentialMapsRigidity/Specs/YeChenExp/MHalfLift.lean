import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHalfInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Set Function
open scoped ENNReal

namespace Specs.YeChenExp.MHalfLift

/-- A marked return bounded away from the boundary and puncture of the
target disk yields a normalized lift on the full left half-plane. The
compact set of permissible marks is uniform in the scale and return time. -/
def exists_normalizedHalfPlaneLift_type : Prop :=
  ∀ {lo hi : ℝ}, 0 < lo → lo ≤ hi → hi < 1 →
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ {w : ℂ | w.re < 0} ∧
      ∀ {c : ℂ}, c ≠ 0 → ∀ {r : ℝ}, 0 < r → ∀ {d : ℕ}, 1 ≤ d →
        ENNReal.ofReal r ≤ Exp.b c d →
        ∀ {ξ : ℂ} {C A B : ℝ}, 0 < A →
          ‖ξ‖ ≤ C * r →
          ‖(Exp.f c)^[d] ξ‖ / r ∈ Icc lo hi →
          A * r ≤ ‖deriv ((Exp.f c)^[d - 1]) ξ‖⁻¹ →
          ‖deriv ((Exp.f c)^[d - 1]) ξ‖⁻¹ ≤ B * r →
          ∃ (Ψ : ℂ → ℂ) (w₀ ell : ℂ),
            Base.UnivalentOn {w : ℂ | w.re < 0} Ψ ∧
            (∀ w : ℂ, w.re < 0 → Ψ w ≠ 0) ∧
            (∀ w : ℂ, w.re < 0 → (Exp.f c)^[d] ((r : ℂ) * Ψ w) =
              (r : ℂ) * Complex.exp w) ∧
            w₀ ∈ K ∧ Complex.exp ell = c ∧
            w₀ = (Exp.f c)^[d - 1] ξ + ell - (Real.log r : ℂ) ∧
            w₀.im ∈ Icc (-Real.pi) Real.pi ∧
            Ψ w₀ = ξ / (r : ℂ) ∧ ‖Ψ w₀‖ ≤ C ∧
            A ≤ ‖deriv Ψ w₀‖ ∧ ‖deriv Ψ w₀‖ ≤ B

end Specs.YeChenExp.MHalfLift
