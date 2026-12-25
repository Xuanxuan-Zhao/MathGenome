import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace Specs.JointGeometry.GEO02_D02_05_SupportData

open PlaneCurve PlaneCurveClear PlaneCurveLines PlaneCurveRiemannRoch

abbrev DenominatorEncoder := List (Line × ℕ) → FormCode

/-- The code represents the homogeneous product of the supplied weighted lines. -/
def DenominatorCorrect (encode : DenominatorEncoder) : Prop :=
  ∀ lines, (encode lines).value = (lines.map (fun (L, n) => L.form ^ n)).prod

/-- The actual output gives a common denominator and precisely the nonzero jet lengths
of its zero divisor minus the given divisor. -/
def RawSupportCorrect (run : RawSupportAlgorithm) (encode : DenominatorEncoder) : Prop :=
  ∀ (C : Data ℚ) (hC : IsSmooth C) (hI : IsGeometricallyIntegral C) (_ : 2 ≤ C.degree)
    (M : Comparison) (input : InputCode) (d : RationalDivisorInput C) (D : Divisor C),
    RepresentsInput input C d → RepresentsDivisor C d D →
    letI : GeometricallyIntegral (structureMap C) := hI
    letI : IsIntegral (scheme C) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
    let out := run input
    let m := (out.1.map Prod.snd).sum
    let h := (encode out.1).value
    h.IsHomogeneous m ∧ (positiveSupport C D = ∅ → m = 0 ∧ h = 1) ∧
    ∃ (s : Γ(twist C M m, ⊤)) (H : Divisor C),
      RepresentsForm C M m h s ∧
      (∀ i [Nonempty (modelOpen C M i)], genericCoefficient C M m i s ≠ 0) ∧
      HasZeroDivisor C hC M m s H ∧ (∀ P, max 0 (D P) ≤ H P) ∧
      (∀ y ∈ out.2, (∃ P, representsSupport C y.1 P) ∧ 0 < y.2) ∧
      (out.2.map Prod.fst).Pairwise
        (fun x y => ∀ P, ¬ (representsSupport C x P ∧ representsSupport C y P)) ∧
      (∀ P, supportWeight C P out.2 = H P - D P) ∧
      (∀ P y, y ∈ out.2 → representsSupport C y.1 P → y.2 = (H - D) P) ∧
      ∀ P, P ∈ (H - D).support ↔ ∃ y ∈ out.2, representsSupport C y.1 P

/-- Executable denominator encoding and support computation on the input coefficient lists. -/
def SupportData : Prop :=
  ∃ (run : RawSupportAlgorithm) (encode : DenominatorEncoder),
    DenominatorCorrect encode ∧ RawSupportCorrect run encode

end Specs.JointGeometry.GEO02_D02_05_SupportData
