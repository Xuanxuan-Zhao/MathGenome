import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignKernelAction

noncomputable section
namespace IndexGeometry.GEO12.SignKernel
open JointExpansions.AN19 SignBlock Filter MeasureTheory Topology TopologicalSpace
open scoped Real ContDiff
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
open private waveExp A modes aapply from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignBlock
set_option maxHeartbeats 800000
namespace ActionProof

def coord : E 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    simp [EuclideanSpace.norm_eq,Real.sqrt_sq_eq_abs]

def scale : ℂ := ((2 * π : ℝ) : ℂ)⁻¹
variable {V U : Opens (E 1)}

def moment (v : TestSpace V) (n : ℤ) :=
  ∫ x : E 1, wave (x 0) n * v x

lemma input (u : TestSpace U) (f : C(AddCircle (2 * π), ℂ))
    (hf : ∀ t ∉ point '' (U : Set (E 1)), f t = 0)
    (hu : ∀ y ∈ U, u y = f (point y))
    (a : ℝ) (ha : ∀ y ∈ U, a < y 0 ∧ y 0 < a + 2 * π) (n : ℤ) :
    fourierCoeff f n = scale * moment u (-n) := by
  have hw (y : E 1) (hy : y ∈ U) : coord y ∈ Set.Ioc a (a+2*π) :=
    ⟨(ha y hy).1,(ha y hy).2.le⟩
  rw [fourierCoeff_eq_intervalIntegral _ _ a,intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : a ≤ a + 2*π),Complex.real_smul,one_div,Complex.ofReal_inv]
  unfold moment
  rw [← coord.symm.measurePreserving.integral_comp
    coord.symm.toHomeomorph.measurableEmbedding]
  congr 1
  have he (x : ℝ) : coord.symm x 0 = x := coord.apply_symm_apply x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioc a (a+2*π)) (f := fun x : ℝ => wave (coord.symm x 0) (-n) * u (coord.symm x))
    (by
      intro x hx
      have h : coord.symm x ∉ U := fun hh => hx (by simpa using hw _ hh)
      rw [show u (coord.symm x) = 0 from u.zero_on_compl h,mul_zero])]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [he,smul_eq_mul]
  change wave x (-n) * f ↑x = _
  by_cases h : coord.symm x ∈ U
  · rw [hu _ h,point,he]
  have hn : (↑x : AddCircle (2*π)) ∉ point '' (U : Set (E 1)) := by
    rintro ⟨y,hy,ey⟩
    have e := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hw y hy) hx).mp ey
    exact h (by rw [← e,coord.symm_apply_apply]; exact hy)
  rw [hf _ hn,show u (coord.symm x) = 0 from u.zero_on_compl h]

lemma identify (B : Op) (hB : Rays B 0 1 1 (1/2) (1/2)) (c : H) : B c = A c := by
  have hm (i : ℤ) : B (mode i) = A (mode i) := by
    rcases lt_trichotomy i 0 with hi|rfl|hi
    · rw [hB.2.1 i hi,modes.2.2.2.1 i hi]
    · rw [hB.2.2,modes.2.2.2.2]
    · rw [hB.1 i hi,modes.2.2.1 i hi]
  have h : HasSum (fun i => c i • mode i) c := by
    simp only [mode,← lp.single_smul,smul_eq_mul,mul_one]
    exact lp.hasSum_single (by simp) c
  exact (B.hasSum h).unique ((A.hasSum h).congr_fun fun i => by rw [map_smul,map_smul,hm])

lemma output (v : TestSpace V) (d : H) (hd : Summable (fun n => d n)) :
    HasSum (fun n => d n * moment v n) (testPairing (fun x : E 1 => synth d (x 0)) v) := by
  unfold moment testPairing euclideanVolume
  simp_rw [← integral_const_mul]
  apply hasSum_integral_of_dominated_convergence (fun n x => ‖d n‖ * ‖v x‖)
  · intro n
    simp_rw [waveExp]
    exact (continuous_const.mul ((by fun_prop : Continuous (fun x : E 1 =>
      Complex.exp (Complex.I * n * x 0))).mul v.contDiff.continuous)).aestronglyMeasurable
  · intro n
    filter_upwards with x
    simp [waveExp,Complex.norm_exp]
  · exact .of_forall fun x => hd.norm.mul_right _
  · simp_rw [tsum_mul_right]
    exact (v.contDiff.continuous.integrable_of_hasCompactSupport v.hasCompactSupport).norm.const_mul _
  · filter_upwards with x
    have hs : Summable (fun n => d n * wave (x 0) n) := by
      apply Summable.of_norm
      simpa [waveExp,Complex.norm_exp] using hd.norm
    simpa only [mul_assoc,synth] using hs.hasSum.mul_right (v x)

open Periodic

variable (v : TestSpace V) (u : TestSpace U) (φ : Test)
  (hφ : ∀ z : Plane, φ z = v z.1 * u z.2)
include hφ

lemma separate (g : Plane → ℂ) (i j : ℤ) (r : ℂ)
    (hg : ∀ z : Plane, g z = r * wave (z.1 0) i * wave (z.2 0) j) :
    kernelPairing g φ = r * moment v i * moment u j := by
  unfold kernelPairing moment euclideanVolume
  rw [mul_assoc,← integral_prod_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [hg,hφ]
  ring

lemma positive (n : ℕ) :
    seq twist 1 φ n = -1 * moment v n * moment u (-(n+1)) := by
  apply separate v u φ hφ
  intro z
  have ht : twist (z.1 0) * wave (z.1 0) (n+1) = -wave (z.1 0) n := by
    simpa [wave] using twistMode (z.1 0) (n+1)
  rw [neg_one_mul,← ht,mul_assoc]
  unfold part osc
  rw [waveExp,waveExp,← Complex.exp_add]
  push_cast
  ring_nf

lemma negative (n : ℕ) :
    seq (fun _ => 1) (-1) φ n = 1 * moment v (-(n+1)) * moment u (-(-(n+1))) := by
  apply separate v u φ hφ
  intro z
  unfold part osc
  rw [mul_assoc (1 : ℂ),waveExp,waveExp,← Complex.exp_add]
  push_cast
  ring_nf

lemma constantPart :
    distribution middle φ =
      1/2 * moment v 0 * moment u 0 + (-1/2) * moment v (-1) * moment u 0 := by
  let g : Plane → ℂ := fun _ => 1/2
  let k : Plane → ℂ := fun z => twist (z.1 0) / 2
  have hg : Continuous g := continuous_const
  have hk : Continuous k := by unfold k twist; fun_prop
  have hi {w : Plane → ℂ} (hw : Continuous w) : Integrable (fun z => w z * φ z) :=
    (hw.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have eg := separate v u φ hφ g 0 0 (1/2) (by intro z; simp [g,waveExp])
  have ek := separate v u φ hφ k (-1) 0 (-1/2) (by
    intro z
    simp [k,twist,waveExp]
    ring_nf)
  rw [distribution_apply middle_cont,← eg,← ek]
  change (∫ z, middle z * φ z) = (∫ z, g z * φ z) + ∫ z, k z * φ z
  rw [← integral_add (hi hg) (hi hk)]
  apply integral_congr_ae
  filter_upwards with z
  unfold middle g k
  ring

lemma evaluate (c : H) (hc : ∀ n, c n = scale * moment u (-n))
    (hd : Summable (fun n => A c n)) :
    periodic φ = testPairing (fun x : E 1 => synth (A c) (x 0)) v := by
  let F := fun i : ℤ => A c i * moment v i
  have hp : HasSum (fun n : ℕ => F n)
      (scale * half twist 1 φ + c 0 / 2 * moment v 0) := by
    apply HasSum.congr_fun (((half_sum extensionResult.2.1 (.inl rfl) φ).mul_left scale).add
      (hasSum_ite_eq (0 : ℕ) (c 0 / 2 * moment v 0)))
    intro n
    unfold F
    rw [positive v u φ hφ,aapply,if_neg (by omega : ¬(n : ℤ) < 0),hc (n+1)]
    by_cases h : n = 0
    · subst n; simp; ring
    · rw [if_neg (by omega : (n : ℤ) ≠ 0),if_neg (by omega : (n : ℤ) ≠ -1),if_neg h]
      ring
  have hm : HasSum (fun n : ℕ => F (-(n+1)))
      (scale * half (fun _ => 1) (-1) φ + -(c 0 / 2) * moment v (-1)) := by
    apply HasSum.congr_fun (((half_sum (b := fun _ => 1) contDiff_const (.inr rfl) φ).mul_left scale).add
      (hasSum_ite_eq (0 : ℕ) (-(c 0 / 2) * moment v (-1))))
    intro n
    unfold F
    rw [negative v u φ hφ,aapply,if_pos (by omega : -((n : ℤ)+1) < 0),
      if_neg (by omega : -((n : ℤ)+1) ≠ 0),hc (-(n+1))]
    by_cases h : n = 0
    · subst n; simp; ring
    · rw [if_neg (by omega : -((n : ℤ)+1) ≠ -1),if_neg h]
      ring
  rw [← (HasSum.of_nat_of_neg_add_one (f := F) hp hm).unique (output v _ hd)]
  simp only [periodic,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    smul_eq_mul,constantPart v u φ hφ,hc 0,neg_zero]
  rw [show KernelLimit.coeff 1 = scale by simp [KernelLimit.coeff,scale]]
  ring

end ActionProof

theorem action : Spec.action := by
  intro K D hK V U _ hw v u f hf hu c hc B hB _ hd
  obtain ⟨a,ha⟩ := hw
  rw [ActionProof.identify B hB c] at hd ⊢
  let ψ := productTest v u
  let φ : Periodic.Test := TestFunction.monoCLM ℂ ψ
  have h : rectangle V U ≤ kernelDomain Periodic.whole := fun _ _ => ⟨trivial,trivial⟩
  have he : ⇑φ = ψ := by
    unfold φ
    rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,h⟩]
  have hv : ∀ z : Periodic.Plane, φ z = v z.1 * u z.2 := by rw [he]; intro; rfl
  rw [← ActionProof.evaluate v u φ hv c (fun n => (hc n).trans
    (ActionProof.input u f hf hu a ha n)) hd]
  apply (Periodic.regular_limit φ).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e (z : ℂ) (hz : 0 < z.re) : K z = Periodic.geom z :=
    (hK.2.2 z hz).1.unique (Periodic.ray_data.2.2 z hz).1
  rw [← Periodic.regular_eq,kernelPairing,he]
  apply integral_congr_ae
  filter_upwards with z
  have hs' : 0 < s := hs
  unfold regular
  rw [e _ (by simp [hs']),e _ (by simp [hs'])]
  <;> rfl

end IndexGeometry.GEO12.SignKernel
