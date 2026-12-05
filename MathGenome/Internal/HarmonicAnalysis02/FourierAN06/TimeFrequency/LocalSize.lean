import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.LocalProfile
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.LocalSize

open MeasureTheory Set

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

/-- Local size outside the strict maximal-function level set, AN06-C01-09. -/
theorem local_size : Specs.FourierAN06.TimeFrequency.LocalSizeEstimate := by
  classical
  intro φ hφ
  obtain ⟨_, C, _, hC, hProfile⟩ := localProfile_bounds φ hφ
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro E f τ hE hEfin hf hdom hτ P hOutside
  apply size_le P φ f (mul_nonneg (Real.sqrt_nonneg C) hτ.le)
  intro U hU Q hTree
  have hSubset (R : Tile) (hR : R ∈ U) : R.time.carrier ⊆ Q.time.carrier :=
    (hTree.1 R hR).1
  have hFilter : U.filter (fun R => R.time.carrier ⊆ Q.time.carrier) = U :=
    Finset.filter_eq_self.mpr hSubset
  have hEnergy := (hProfile E f τ hE hEfin hf hdom hτ U Q hTree
    (fun R hR => hOutside R (hU hR)) Q.time Subset.rfl).2
  rw [localProfile_integral φ U f Q.time, hFilter] at hEnergy
  change Real.sqrt ((∑ R ∈ U, ‖coefficient φ f R‖ ^ 2) / Q.length) ≤ Real.sqrt C * τ
  calc
    _ ≤ Real.sqrt (C * τ ^ 2) :=
      Real.sqrt_le_sqrt ((div_le_iff₀ Q.length_pos).2 hEnergy)
    _ = Real.sqrt C * τ := by rw [Real.sqrt_mul hC.le, Real.sqrt_sq hτ.le]

end FourierAN06.TimeFrequency
