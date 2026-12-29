import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ExpBlocks
import MathGenome.Internal.ODEDynamics.D13Unified.Ch07.JordanSolutions
import MathGenome.Internal.D05.M10.JordanExistence

open Matrix Finset D13Unified.Ch07
open scoped Matrix.Norms.Operator
namespace FourVolumes.EQ02.ExpBlocks
set_option backward.isDefEq.respectTransparency false

theorem complexBlock : Types.complexBlock := by
  intro n N z m hN t
  cases m with
  | zero =>
    change matrixExp (z • 1 + N) t = _
    rw [matrixExp_scalar_add, matrixExp_nilpotent N 0 hN]
  | succ m => exact matrixExp_block N z _ (Nat.succ_pos _) hN t

theorem realBlock : Types.realBlock := by
  intro n N z m hN t
  have hc : Commute (t • (z • (1 : Matrix (Fin n) (Fin n) ℝ))) (t • N) :=
    (((Commute.one_left N).smul_left z).smul_left t).smul_right t
  rw [linearExponential, smul_add, NormedSpace.exp_add_of_commute hc]
  have hs : NormedSpace.exp (t • (z • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      Real.exp (z * t) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [smul_smul, mul_comm]
    simpa only [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ] using
      (NormedSpace.map_exp (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ))
        (continuous_algebraMap ℝ _) (z * t)).symm
  rw [hs, smul_mul_assoc, one_mul, ← matrixExp_nilpotent N m hN]
  rfl

theorem jordanBasis : Types.jordanBasis := by
  intro n A
  obtain ⟨r,a,z,ha,b,h0,hs,hd⟩ :=
    D05.M10.JordanExistence.exists_chain_basis (toLinAlgEquiv' A) (IsAlgClosed.splits _)
  simp only [toLinAlgEquiv'_apply] at h0 hs
  refine ⟨r,a,z,ha,b,h0,hs,by simpa using hd,?_⟩
  intro i j
  have hv : ((A - z i • 1) ^ (j.val + 1)) *ᵥ b ⟨i,j⟩ = 0 := by
    generalize he : j.val = d
    induction d generalizing j with
    | zero => rw [pow_one, sub_mulVec, smul_mulVec, one_mulVec, h0 i j he, sub_self]
    | succ d ih =>
      let k : Fin (a i) := ⟨d, by omega⟩
      rw [pow_succ, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
        hs i j k he, add_sub_cancel_left]
      exact ih k rfl
  refine ⟨hv, fun t => ?_⟩
  change matrixExp A t *ᵥ _ = _
  conv_lhs => rw [← add_sub_cancel (z i • (1 : Matrix (Fin n) (Fin n) ℂ)) A]
  rw [matrixExp_scalar_add, smul_mulVec, matrixExp_mulVec_of_annihilated _ _ _ hv]

variable {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (h : ℝ)

private lemma action (v : Fin n → ℂ) (m : ℕ) (hv : (N ^ m) *ᵥ v = 0) :
    linearExponential (z • 1 + N) h *ᵥ v =
      Complex.exp (z * h) • ∑ j ∈ range m, (h ^ j / (j.factorial : ℝ)) • ((N ^ j) *ᵥ v) := by
  change matrixExp (z • 1 + N) h *ᵥ v = _
  rw [matrixExp_scalar_add, smul_mulVec, matrixExp_mulVec_of_annihilated _ _ _ hv]

private lemma commShift (μ : ℂ) :
    Commute N (linearExponential (z • 1 + N) h - μ • 1) :=
  (((((Commute.one_right N).smul_right z).add_right
    (Commute.refl N)).smul_right h).exp_right).sub_right ((Commute.one_right N).smul_right μ)

private lemma firstKernel (hh : h ≠ 0) (m : ℕ) (v : Fin n → ℂ)
    (hv : (N ^ m) *ᵥ v = 0) :
    (linearExponential (z • 1 + N) h - Complex.exp (z * h) • 1) *ᵥ v = 0 ↔
      N *ᵥ v = 0 := by
  let u := Complex.exp (z * h)
  let B := linearExponential (z • 1 + N) h - u • 1
  change B *ᵥ v = 0 ↔ _
  constructor
  · intro hb
    induction m generalizing v with
    | zero =>
      simp at hv
      simp [hv]
    | succ m ih =>
      have hn : (N ^ 2) *ᵥ v = 0 := by
        rw [pow_two, ← mulVec_mulVec]
        apply ih (N *ᵥ v)
        · rwa [mulVec_mulVec, ← pow_succ]
        · rw [mulVec_mulVec, ← (commShift N z h u).eq, ← mulVec_mulVec, hb, mulVec_zero]
      have hu : u ≠ 0 := Complex.exp_ne_zero _
      have he : u • (h • (N *ᵥ v)) = 0 := by
        unfold B at hb
        rw [sub_mulVec, smul_mulVec, one_mulVec, action N z h v 2 hn] at hb
        simpa [Finset.sum_range_succ, smul_add, u] using hb
      exact (smul_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hu)).resolve_left hh
  · intro hn
    unfold B
    rw [sub_mulVec, smul_mulVec, one_mulVec, action N z h v 1 (by simpa using hn)]
    simp [u]

private lemma otherKernel (μ : ℂ) (hμ : μ ≠ Complex.exp (z * h)) (m : ℕ)
    (v : Fin n → ℂ) (hv : (N ^ m) *ᵥ v = 0) :
    (linearExponential (z • 1 + N) h - μ • 1) *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun hb => ?_, by rintro rfl; exact mulVec_zero _⟩
  induction m generalizing v with
  | zero => simpa using hv
  | succ m ih =>
    have hn : N *ᵥ v = 0 := by
      apply ih (N *ᵥ v)
      · rwa [mulVec_mulVec, ← pow_succ]
      · rw [mulVec_mulVec, ← (commShift N z h μ).eq, ← mulVec_mulVec, hb, mulVec_zero]
    rw [sub_mulVec, smul_mulVec, one_mulVec, action N z h v 1 (by simpa using hn)] at hb
    have he : (Complex.exp (z * h) - μ) • v = 0 := by
      rw [sub_smul]
      simpa using hb
    exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hμ.symm)

-- On ker(N^m), a commuting pair with equal kernels has equal power kernels
-- when both maps preserve that subspace.
private lemma liftKernel (B C : Matrix (Fin n) (Fin n) ℂ)
    (hB : Commute N B) (hC : Commute N C) (hc : Commute C B)
    (m : ℕ) (he : ∀ v, (N ^ m) *ᵥ v = 0 → (B *ᵥ v = 0 ↔ C *ᵥ v = 0))
    (k : ℕ) (v : Fin n → ℂ) (hv : (N ^ m) *ᵥ v = 0) :
    (B ^ k) *ᵥ v = 0 ↔ (C ^ k) *ᵥ v = 0 := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have hb : (N ^ m) *ᵥ ((B ^ k) *ᵥ v) = 0 := by
      rw [mulVec_mulVec, ((hB.pow_left m).pow_right k).eq, ← mulVec_mulVec, hv, mulVec_zero]
    have hv' : (N ^ m) *ᵥ (C *ᵥ v) = 0 := by
      rw [mulVec_mulVec, (hC.pow_left m).eq, ← mulVec_mulVec, hv, mulVec_zero]
    rw [pow_succ' B, ← mulVec_mulVec, he _ hb, mulVec_mulVec, (hc.pow_right k).eq,
      ← mulVec_mulVec, ih _ hv', mulVec_mulVec, ← pow_succ]

theorem powerKernels : Types.powerKernels := by
  intro n N z m h hh v hv k _
  constructor
  · exact liftKernel N _ N (commShift N z h _) (Commute.refl N)
      (commShift N z h _) m (firstKernel N z h hh m) k v hv
  · intro μ hμ
    simpa using liftKernel N _ 1 (commShift N z h μ) (Commute.one_right N)
      (Commute.one_left _) m (fun w hw => by simpa using otherKernel N z h μ hμ m w hw) k v hv

end FourVolumes.EQ02.ExpBlocks
