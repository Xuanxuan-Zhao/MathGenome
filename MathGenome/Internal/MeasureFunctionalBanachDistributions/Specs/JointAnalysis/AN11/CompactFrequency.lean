import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CompactTransform

noncomputable section
namespace JointAnalysis.AN11.Expected
open P102.U4

/-- Each occurrence of j contributes one factor of -2πi x_j. -/
def moment {d : ℕ} : List (Fin d) → Space d → ℂ
  | [] => fun _ => 1
  | i :: l => fun x => (-2 * Real.pi * Complex.I * (x i : ℂ)) * moment l x

theorem moment_smooth {d : ℕ} (l : List (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (moment l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    simp only [moment]
    have hc : ContDiff ℝ (⊤ : ℕ∞) ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    fun_prop

def momentWave {d : ℕ} (l : List (Fin d)) (ξ : Space d) :
    SmoothFunctions ℂ (Ambient d) :=
  let w := planeWaveValue (WithLp.toLp 2 (fun j : Fin d => (ξ j : ℂ)))
  ⟨fun x => moment l x * w.val x, (moment_smooth l).contDiffOn.mul w.property.1,
    by simp [Ambient]⟩

def compactFrequency : Prop :=
  ∀ {d : ℕ} (u : DistributionSpace ℂ (Ambient d)) (h : IsCompact (relativeSupport u)),
    ContDiff ℝ (⊤ : ℕ∞) (compactFourierValue u h) ∧
    (∀ (l : List (Fin d)) (ξ : Space d),
      partialWord (compactFourierValue u h) l ξ =
        compactExtensionValue u h (momentWave l ξ)) ∧
    ∃ m : ℕ, ∀ l : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Space d,
      ‖partialWord (compactFourierValue u h) l ξ‖ ≤ C * (1 + ‖ξ‖)^m

end JointAnalysis.AN11.Expected
