import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05
import Mathlib.Topology.Order.Monotone

noncomputable section
universe u v
namespace JointAnalysis.AN08.Summing


def listNorm {X : Type u} [NormedAddCommGroup X] (p : ℝ) {m : ℕ} (x : Fin m → X) : ℝ :=
  (∑ i, ‖x i‖ ^ p) ^ (1 / p)

section Tests
variable (𝕜 : Type) [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def testValues (p : ℝ) {m : ℕ} (x : Fin m → X) : Set ℝ :=
  {r | ∃ φ : X →L[𝕜] 𝕜, ‖φ‖ ≤ 1 ∧ listNorm p (φ ∘ x) = r}

def weakNorm (p : ℝ) {m : ℕ} (x : Fin m → X) : ℝ :=
  sSup (testValues 𝕜 p x)

theorem weakNorm_bounds {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (x : Fin m → X) :
    (testValues 𝕜 p x).Nonempty ∧ BddAbove (testValues 𝕜 p x) ∧
    IsLUB (testValues 𝕜 p x) (weakNorm 𝕜 p x) ∧
    0 ≤ weakNorm 𝕜 p x ∧ weakNorm 𝕜 p x ≤ listNorm p x := by
  have hp0 := le_trans zero_le_one hp
  have hzero : listNorm p ((0 : X →L[𝕜] 𝕜) ∘ x) ∈ testValues 𝕜 p x :=
    ⟨0, by simp, rfl⟩
  have hn : (testValues 𝕜 p x).Nonempty := ⟨_, hzero⟩
  have hu : listNorm p x ∈ upperBounds (testValues 𝕜 p x) := by
    rintro _ ⟨φ, hφ, rfl⟩
    apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (norm_nonneg _) _) _ (div_nonneg zero_le_one hp0)
    apply Finset.sum_le_sum
    intro i _
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp0
    exact (φ.le_opNorm (x i)).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
  have hb : BddAbove (testValues 𝕜 p x) := ⟨_, hu⟩
  have hl := isLUB_csSup hn hb
  refine ⟨hn, hb, hl, le_trans ?_ (hl.1 hzero), hl.2 hu⟩
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) _

end Tests

variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

def constants (p : ℝ) (T : X →L[𝕜] Y) : Set ℝ :=
  {C | 0 ≤ C ∧ ∀ (m : ℕ) (x : Fin m → X),
    listNorm p (T ∘ x) ≤ C * weakNorm 𝕜 p x}

def AbsolutelySumming (p : ℝ) (T : X →L[𝕜] Y) : Prop :=
  (constants p T).Nonempty

def operators (p : ℝ) : Set (X →L[𝕜] Y) :=
  {T | AbsolutelySumming p T}

/-- The infimum represents the summing norm on absolutely summing maps. -/
def piNorm (p : ℝ) (T : X →L[𝕜] Y) : ℝ :=
  sInf (constants p T)

theorem isClosed_constants (p : ℝ) (T : X →L[𝕜] Y) :
    IsClosed (constants p T) := by
  unfold constants
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine isClosed_Ici.inter (isClosed_iInter fun m => isClosed_iInter fun x => ?_)
  exact isClosed_le continuous_const (continuous_id.mul continuous_const)

theorem isLeast_piNorm (p : ℝ) (T : X →L[𝕜] Y) (h : AbsolutelySumming p T) :
    IsLeast (constants p T) (piNorm p T) := by
  have hb : BddBelow (constants p T) := ⟨0, fun _ hC => hC.1⟩
  exact ⟨(isClosed_constants p T).csInf_mem h hb, fun _ hC => csInf_le hb hC⟩

end JointAnalysis.AN08.Summing
