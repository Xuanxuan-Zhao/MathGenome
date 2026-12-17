import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DivisorVariance

open MeasureTheory

namespace ArithmeticShiftLaws

noncomputable section

abbrev EqOnPositive := @CoreSpec.EqOnPositive
abbrev signedExtension := @CoreSpec.signedExtension
abbrev IsCutoffSequence := @CoreSpec.IsCutoffSequence
abbrev uniformPrefix := @CoreSpec.uniformPrefix
abbrev finiteAverage := @CoreSpec.finiteAverage
abbrev prefixAverage := @CoreSpec.prefixAverage
abbrev IsMultiplicative := @CoreSpec.IsMultiplicative
abbrev IsCompletelyMultiplicative := @CoreSpec.IsCompletelyMultiplicative
abbrev IsAdditive := @CoreSpec.IsAdditive
abbrev Phase := @CoreSpec.Phase
abbrev CompletePhase := @CoreSpec.CompletePhase
abbrev observe := @CoreSpec.observe
abbrev IsRepresentation := @CoreSpec.IsRepresentation
abbrev HasRepresentationOfDimension := @CoreSpec.HasRepresentationOfDimension
abbrev InScalarClass := @CoreSpec.InScalarClass
abbrev dirichletConvolution := @CoreSpec.dirichletConvolution
abbrev pointMass := @CoreSpec.pointMass
abbrev constantOne := @CoreSpec.constantOne
abbrev moebius := @CoreSpec.moebius
abbrev IsPrimeSet := @CoreSpec.IsPrimeSet
abbrev Avoids := @CoreSpec.Avoids
abbrev SupportedOnPrimes := @CoreSpec.SupportedOnPrimes
abbrev primeExponent := @CoreSpec.primeExponent
abbrev primePart := @CoreSpec.primePart
abbrev Admissible := @CoreSpec.Admissible
abbrev rectangleMatrix := @CoreSpec.rectangleMatrix
abbrev restrictedCoprimeRank := @CoreSpec.restrictedCoprimeRank
abbrev coprimeRank := @CoreSpec.coprimeRank
abbrev tailRank := @CoreSpec.tailRank
abbrev minimumDimension := @CoreSpec.minimumDimension

/-- Integration against the common sampling law gives the ordinary real prefix mean. -/
theorem prefixAverage_eq_integral (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) :
    prefixAverage N f = ∫ n, f n ∂(uniformPrefix N hN : Measure ℕ) :=
  ComplexShiftLimits.DivisorVariance.average_eq_integral ⟨N, hN⟩ f

theorem additive_one {E : Type*} [AddGroup E] (f : ℕ → E) (hf : IsAdditive f) :
    f 1 = 0 := by
  have h : f 1 = f 1 + f 1 := by
    simpa only [one_mul] using hf 1 1 Nat.one_pos Nat.one_pos (by simp)
  apply add_left_cancel (a := f 1)
  simpa only [add_zero] using h.symm

/-- Canonicalizing the value at zero gives the bundled upstream phase. -/
theorem completePhase_iff (f : Phase) :
    IsCompletelyMultiplicative f ↔ ∃ g : CompletePhase, EqOnPositive f (fun n => g n) := by
  constructor
  · rintro ⟨hone, hmul⟩
    let g : ℕ → Circle := fun n => if n = 0 then 1 else f n
    have hpos (n : ℕ) (hn : 0 < n) : g n = f n := ite_eq_right hn.ne'
    refine ⟨ShiftLimits.Phase.ofFun g (ite_eq_left rfl) ((hpos 1 Nat.one_pos).trans hone)
      (fun m n hm hn => ?_), fun n hn => (hpos n hn).symm⟩
    rw [hpos (m * n) (Nat.mul_pos hm hn), hpos m hm, hpos n hn]
    exact hmul m n hm hn
  · rintro ⟨g, hg⟩
    refine ⟨(hg 1 Nat.one_pos).trans (ShiftLimits.Phase.one_apply g), ?_⟩
    intro m n hm hn
    rw [hg (m * n) (Nat.mul_pos hm hn), hg m hm, hg n hn]
    exact ShiftLimits.Phase.map_mul g hm hn

end
end ArithmeticShiftLaws
