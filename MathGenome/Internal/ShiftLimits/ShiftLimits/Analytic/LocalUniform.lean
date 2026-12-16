import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.LocalUniform
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalOrthogonality

open Filter OrdinaryV89
open scoped Topology BigOperators

namespace ShiftLimits.Analytic.LocalUniform

open LocalUniformity (NilpotentLieGroup FilteredNilmanifold)
open LocalUniformity.AtomSpec (localUniformity localCorrelation)

universe u v

private theorem zeroLocalLimit
    {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (b : ArithmeticSequence) (hb : ZeroOnPositive b)
    (H₀ : ℝ → ℝ) (hH₀ : ∀ᶠ X in atTop, H₀ X ≤ X) :
    Tendsto (fun X => sSup ((fun H => localUniformity F b X H / (X * H)) ''
      Set.Icc (H₀ X) X)) atTop (𝓝 0) := by
  have hzero (X H : ℝ) : localUniformity F b X H = 0 := by
    simp [localUniformity, localCorrelation, zeroExtend_of_zeroOnPositive b hb, ciSup_const]
  apply tendsto_const_nhds.congr'
  filter_upwards [hH₀] with X hX
  have hset : (fun H => localUniformity F b X H / (X * H)) '' Set.Icc (H₀ X) X =
      {(0 : ℝ)} := by
    have hnonempty : (Set.Icc (H₀ X) X).Nonempty := ⟨X, hX, le_rfl⟩
    simpa only [hzero, zero_div] using hnonempty.image_const (0 : ℝ)
  rw [hset, csSup_singleton]

theorem localOrthogonality : LocalUniformSpec.localOrthogonalityStatement.{u,v} := by
  intro b hb N k d M B F hF H₀ hH₀ hH₀X
  rcases hb with ⟨hbounded, hmul, hD⟩ | hzero
  · exact OrdinaryV89.LocalOrthogonality.localOrthogonality b hbounded hmul hD
      B F hF H₀ hH₀ hH₀X
  · exact zeroLocalLimit F b hzero H₀ hH₀X

theorem periodicLocalOrthogonality :
    LocalUniformSpec.periodicLocalOrthogonalityStatement.{u,v} := by
  intro b hb N k d M B F hF w hw H₀ hH₀ hH₀X
  rcases hb with ⟨hbounded, hmul, hD⟩ | hzero
  · exact OrdinaryV89.LocalOrthogonality.periodicLocalOrthogonality b hbounded hmul hD
      B F hF w hw H₀ hH₀ hH₀X
  · exact zeroLocalLimit F (fun n => b n * w n)
      (fun n hn => by simp [hzero n hn]) H₀ hH₀X

theorem distanceImpliesUniformity : LocalUniformSpec.distanceImpliesUniformityStatement := by
  intro b hb
  rcases hb with ⟨hbounded, hmul, hD⟩ | hzero
  · exact OrdinaryV89.LocalOrthogonality.distanceImpliesUniformity b hbounded hmul hD
  · intro s _
    have hA (m n : ℕ) : A s m b n = 0 := by
      have hcorner (c : CubeTuple s) :
          LocalUniformity.CubeSpec.cornerProduct
            (fun _ i => zeroExtend b ((n : ℤ) + i)) c.1 c.2 = 0 := by
        unfold LocalUniformity.CubeSpec.cornerProduct
        apply Finset.prod_eq_zero (Finset.mem_univ (∅ : LocalUniformity.CubeVertex s))
        simp [LocalUniformity.CubeSpec.conjugateAt, zeroExtend_of_zeroOnPositive b hzero]
      rw [A, blockGowers_formula]
      simp [hcorner, Real.zero_rpow (by positivity : ((2 ^ s : ℝ)⁻¹) ≠ 0)]
    simpa [dyadicCubeAverage, hA] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ × ℕ => (0 : ℝ)) ordinaryWindows (𝓝 0))

end ShiftLimits.Analytic.LocalUniform
