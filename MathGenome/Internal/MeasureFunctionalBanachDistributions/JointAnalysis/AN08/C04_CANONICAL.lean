import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_CANONICAL
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_BASIS
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C15Canonical
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C15SubsetProjections
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.FunctionSpaces.SequenceDuals

noncomputable section
open scoped ENNReal Topology
open ExpandedFA.P1 ExpandedFA.P1.C01SequenceSpaces ExpandedFA.FunctionSpaces Filter
universe u
namespace JointAnalysis.AN08.Canonical

variable {𝕜 : Type u} [RCLike 𝕜]

private theorem coordBound (A : Set ℕ) (f : ℕ → 𝕜) (n : ℕ) :
    ‖A.indicator f n‖ ≤ ‖f n‖ := by
  by_cases h : n ∈ A <;> simp [h]

private theorem selection (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Set ℕ) :
    ∃ P : SequenceLp 𝕜 p →L[𝕜] SequenceLp 𝕜 p,
      ‖P‖ ≤ 1 ∧ ∀ x n, P x n = A.indicator (fun i => x i) n := by
  let L : SequenceLp 𝕜 p →ₗ[𝕜] SequenceLp 𝕜 p :=
    { toFun := fun x => ⟨A.indicator (fun i => x i), (lp.memℓp x).mono' (coordBound A x)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext n
        change A.indicator (fun i => x i + y i) n = A.indicator x n + A.indicator y n
        by_cases h : n ∈ A <;> simp [h]
      map_smul' := by
        intro c x
        apply lp.ext
        funext n
        change A.indicator (fun i => c • x i) n = c • A.indicator x n
        by_cases h : n ∈ A <;> simp [h] }
  have bound (x) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' (coordBound A x)
  exact ⟨L.mkContinuous 1 bound, L.mkContinuous_norm_le zero_le_one bound, fun _ _ => rfl⟩

theorem lpBasis : Spec.lpBasis.{u} := by
  intro K _ p _ hp
  have h := C15Canonical.canonical_lp_basis K p hp
  refine ⟨⟨h, ?_⟩, ?_, selection p⟩
  · intro x
    have eq := funext (C15Canonical.canonical_lp_coordinates K p hp h x)
    unfold C15Basis.rawCoordinates
    rw [eq]
    exact C15SubsetProjections.canonical_lp_unconditional_expansion K p hp x
  · intro n
    rw [lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), norm_one]

theorem c0Basis : Spec.c0Basis.{u} := by
  intro K _
  have h := C15Canonical.canonical_c0_basis K
  refine ⟨⟨h, ?_⟩, ?_, ?_⟩
  · intro x
    have eq := funext (C15Canonical.canonical_c0_coordinates K h x)
    unfold C15Basis.rawCoordinates
    rw [eq]
    exact C15SubsetProjections.canonical_c0_unconditional_expansion K x
  · intro n
    change ‖lp.single (E := fun _ : ℕ => K) ∞ n 1‖ = 1
    rw [lp.norm_single ENNReal.zero_lt_top, norm_one]
  · intro A
    obtain ⟨P, hP, eval⟩ := selection (𝕜 := K) ∞ A
    have preserves (x : SequenceC0 K) : P x.val ∈ sequenceC0Submodule K := by
      change Tendsto (fun i => P x.val i) atTop (𝓝 0)
      have hx : Tendsto (fun i => x.val i) atTop (𝓝 0) := x.property
      apply squeeze_zero_norm _ (tendsto_zero_iff_norm_tendsto_zero.mp hx)
      intro i
      rw [eval]
      exact coordBound A x.val i
    let L := (P.toLinearMap.comp (sequenceC0Submodule K).subtype).codRestrict
      (sequenceC0Submodule K) preserves
    have bound (x : SequenceC0 K) : ‖L x‖ ≤ 1 * ‖x‖ :=
      (P.le_opNorm x.val).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg x.val))
    exact ⟨L.mkContinuous 1 bound, L.mkContinuous_norm_le zero_le_one bound,
      fun x n => eval x.val n⟩

theorem duality : Spec.duality.{u} :=
  ⟨SequenceDuals.c0_duality, SequenceDuals.lp_sequence_duality, SequenceDuals.l1_duality⟩

theorem noBasis : Spec.noBasis.{u} := C15Canonical.linfinity_no_schauder_basis

end JointAnalysis.AN08.Canonical
