import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.StandardAdjoint
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.StandardWeakBound
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.StandardBounds
import MathGenome.Internal.FourierSobolev.P102.U2.CZLp

/-! Weak and strong bounds for the two-variable operator in AN-06, Theorem 2.4. -/

open scoped NNReal

namespace AN06.SingularIntegrals

/-- The weak bounds for the operator and its adjoint give a family of strong
extensions by interpolation and duality. Simultaneous approximation gives
agreement on the full intersections of the input spaces. -/
theorem standard_bounds : Specs.AN06.SingularIntegrals.standardBoundsType := by
  obtain ⟨C₁, hC₁⟩ := standard_weak_extension
  choose C hC using P102.U2.CZLp.extension_of_two_core_bounds
  refine ⟨C₁, fun d p α A N => C p (C₁ d α A N) N, ?_⟩
  intro d hd T K α A hK
  obtain ⟨hcore, S, hS, hweak, _, _⟩ := hC₁ d hd T K α A
    hK.alpha_pos hK.alpha_le_one hK.measurable hK.offSupport hK.size hK.secondRegularity
  have hKadj := standardKernel_adjoint hK
  have hcoreAdj : P102.U2.CZWeak.CoreBound T.adjoint (C₁ d α A ‖T‖₊) := by
    simpa using (hC₁ d hd T.adjoint (adjointKernel K) α A
      hKadj.alpha_pos hKadj.alpha_le_one hKadj.measurable hKadj.offSupport
      hKadj.size hKadj.secondRegularity).1
  have hcont := P102.U2.CZWeakExtension.MeasureTools.continuous_in_measure
    S (C₁ d α A ‖T‖₊) hweak
  have hstrong (p : Exponent) : ∃ R : StrongOperator d p,
      ‖R‖ ≤ C p (C₁ d α A ‖T‖₊) ‖T‖₊ ∧ Agrees T p R :=
    hC p (C₁ d α A ‖T‖₊) ‖T‖₊ d T hcore hcoreAdj le_rfl
  choose R hR using hstrong
  refine ⟨S, R, hS, hweak, fun p => (hR p).1, fun p => (hR p).2, ?_, ?_⟩
  · intro p q f hp hq
    exact P102.U2.CZLp.bounded_extensions_agree T p.val q.val p.lt_top.ne q.lt_top.ne
      (R p) (R q) (fun f _ h₂ hp => (hR p).2 f hp h₂) (fun f _ h₂ hq => (hR q).2 f hq h₂)
      f hp hq
  · intro p f h₁ hp
    exact P102.U2.CZLp.strong_weak_agree T p (R p) (hR p).2 S hS hcont f hp h₁

end AN06.SingularIntegrals
