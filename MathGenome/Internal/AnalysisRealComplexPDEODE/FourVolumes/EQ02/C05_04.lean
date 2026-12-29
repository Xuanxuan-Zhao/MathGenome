import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_04
import MathGenome.Internal.ODEDynamics.D13Unified.Ch12.MatrixLyapunov

namespace FourVolumes.EQ02.C05_04

open D13Unified.Ch12

theorem lyapunov_iff : equivalenceType := by
  intro n A
  constructor
  · intro hA Q hQ
    obtain ⟨_, _, hP, heq, hu⟩ := matrix_lyapunov_integral A Q hA hQ
    exact ⟨lyapunovIntegral A Q, ⟨hP, heq⟩, fun P h => hu P h.2⟩
  · intro h
    exact (matrix_lyapunov_iff A).mpr fun Q hQ => (h Q hQ).exists

theorem lyapunov_converse : converseType := by
  intro n A P Q hP hQ heq
  exact matrix_lyapunov_converse A P Q hP hQ heq

end FourVolumes.EQ02.C05_04
