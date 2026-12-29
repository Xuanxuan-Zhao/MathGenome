import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FilteredExtension

noncomputable section
open MeasureTheory JointExpansions.AN19 JointExpansions.AN19.SobolevCore
namespace JointExpansions.AN16.C06_01

/-- Range of any realization with the Fourier formula furnished by Extension. -/
def Expected.range : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (s : ℝ),
    letI : NeZero n := ⟨by omega⟩
    ∀ (e : Hilbert n ≃ SobolevSpace n s) (T : Hilbert n →L[ℂ] RadonSobolev n s),
      (∀ u : SobolevSpace n s, ∀ f, isSobolevRepresentative s u.val f →
        ⇑(T (e.symm u)) =ᵐ[radonSobolevMeasure n s]
          (OffsetFilter.Expected.weighted (((n-1 : ℕ) : ℝ)/2) f) ∘
            (fun p : Direction n × ℝ => p.2 • p.1.val)) →
      Set.range T = (evenRadon n s : Set (RadonSobolev n s))

def Expected.result : Prop :=
  FilteredExtension.Expected.planes ∧ FilteredExtension.Expected.lines ∧
  FilteredExtension.Expected.radon ∧ Expected.range

end JointExpansions.AN16.C06_01
