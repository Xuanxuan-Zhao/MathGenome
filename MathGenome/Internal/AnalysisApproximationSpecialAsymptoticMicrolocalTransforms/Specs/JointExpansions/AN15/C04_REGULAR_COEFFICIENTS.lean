import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.RegularJets

namespace JointExpansions.AN15.ODE
open Set
universe u

/-- AN-15 Theorem 4.2, with positive parameters tending to zero. -/
def regularCoefficientsExpected : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : ℕ) {T : ℝ}, 0 < T → ∀ (F : ℝ → E × ℝ → E) (x : ℕ → E) (v₀ xin : ℝ → E),
    SolvesIVP 0 T 0 (fun t z => F t (z,0)) (x 0) v₀ →
    RegularField N T F v₀ →
    (∃ B > (0 : ℝ), ∃ b > (0 : ℝ), ∀ e ∈ Ioc 0 b,
      ‖xin e - ∑ j ∈ Finset.range (N+1), e^j • x j‖ ≤ B * e^(N+1)) →
    ∃ v, JetSystem N T F x v₀ v ∧
      (∀ w, JetSystem N T F x v₀ w → ∀ j ≤ N, EqOn (w j) (v j) (Icc 0 T)) ∧
      ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ e ∈ Ioc 0 δ,
        ∃ y dv, SolvesIVP 0 T 0 (fun t z => F t (z,e)) (xin e) y ∧
          c1ErrorLE 0 T y (fun t => F t (y t,e)) (jetSum v (N+1) e) dv (C * e^(N+1))

end JointExpansions.AN15.ODE
