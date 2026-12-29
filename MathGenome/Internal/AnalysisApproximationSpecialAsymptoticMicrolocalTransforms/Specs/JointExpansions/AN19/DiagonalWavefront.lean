import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseShells

noncomputable section
open Filter Topology TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.Diagonal

variable {n : ℕ} {U : Opens (E n)}

def modulate (χ : KernelTest U) (w : E n × E n) : KernelTest U := by
  let e := fun z : E n × E n =>
    Complex.exp (-Complex.I * ((dot z.1 w.1 + dot z.2 w.2 : ℝ) : ℂ))
  have hs : tsupport (e * ⇑χ) ⊆ tsupport χ := tsupport_mul_subset_right
  exact ⟨e * ⇑χ, (show ContDiff ℝ ∞ e by
      apply ContDiff.cexp
      apply contDiff_const.mul
      exact Complex.ofRealCLM.contDiff.comp ((contDiff_fst.inner ℝ contDiff_const).add
        (contDiff_snd.inner ℝ contDiff_const))).mul χ.contDiff,
    IsCompact.of_isClosed_subset χ.hasCompactSupport (isClosed_tsupport _) hs,
    hs.trans χ.tsupport_subset⟩

/-- The smooth wavefront cutoff criterion in product coordinates.
The max norm on the frequency pair gives an equivalent polynomial weight. -/
def kernelWavefront (K : Kernel U) : Set ((E n × E n) × (E n × E n)) :=
  {p | p.1 ∈ kernelDomain U ∧ p.2 ≠ 0 ∧
    ¬ ∃ χ : KernelTest U, (∀ᶠ z in 𝓝 p.1, χ z = 1) ∧
      ∃ Γ : Set (E n × E n), IsOpen Γ ∧ p.2 ∈ Γ ∧ 0 ∉ Γ ∧
        (∀ w ∈ Γ, ∀ t : ℝ, 0 < t → t • w ∈ Γ) ∧
        ∀ N : ℕ, ∃ C : ℝ, ∀ w ∈ Γ, ‖K (modulate χ w)‖ * (1 + ‖w‖)^N ≤ C}

def Expected.containment : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {K : Kernel U}, IsProperPsi m K →
    ∀ p ∈ kernelWavefront K, p.1.1 = p.1.2 ∧ p.2.2 = -p.2.1 ∧
      (p.1.1,p.2.1) ∈ kernelMicrosupport K

end JointExpansions.AN19.Diagonal
