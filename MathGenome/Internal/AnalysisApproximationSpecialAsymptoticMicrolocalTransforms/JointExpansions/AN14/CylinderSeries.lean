import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_REFLECTION
import Mathlib.Analysis.SpecialFunctions.Exponential

open Complex Set Metric
noncomputable section
namespace JointExpansions.AN14

theorem cylinder_core : Specs.cylinder_core := by
  intro s ν
  refine ⟨fun z _ => ?_, ?_, fun z => ?_⟩
  · unfold cylinderCore
    exact (analyticAt_regularizedHGFun_zero _).comp (f := fun w : ℂ => s * (w/2)^2)
      (by fun_prop)
  · simp [cylinderCore, regularizedHGFunCoeff, add_comm]
  · let x := s * (z/2)^2
    let P := regularizedHGFunSeries 0 {ν+1}
    have h := (P.summable (x := x) (by simp [P])).hasSum
    change HasSum _ (P.sum x)
    convert h using 1
    funext k
    simp [P, x, coreTerm, regularizedHGFunCoeff, mul_pow, pow_mul,
      show ν + 1 + k = (k : ℂ) + ν + 1 by ring, div_eq_mul_inv, mul_assoc]
    rfl

private lemma term_factor (s ν : ℂ) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    cylinderTerm s ν k z = (z/2)^ν * coreTerm s ν k z := by
  unfold cylinderTerm coreTerm
  rw [cpow_add _ _ (div_ne_zero (slitPlane_ne_zero hz) (by norm_num)), cpow_natCast]
  ring

theorem cylinder_expansion : Specs.cylinder_expansion := by
  intro ν z hz
  have h (s : ℂ) : HasSum (fun k => cylinderTerm s ν k z)
      ((z/2)^ν * cylinderCore s ν z) := by
    simp_rw [term_factor _ _ _ hz]
    exact ((cylinder_core s ν).2.2 z).mul_left _
  have e : besselJ ν z = (z/2)^ν * cylinderCore (-1) ν z := by
    simp [besselJ, cylinderCore]
  exact ⟨e, e.symm ▸ h (-1), h 1⟩

private lemma gamma_bound (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ν ∈ K, ∀ k : ℕ, ‖(Gamma (k + ν + 1))⁻¹‖ ≤ C := by
  obtain ⟨B,hB⟩ := ((hK.image (continuous_id.add (continuous_const (y := (1 : ℂ))))).union (isCompact_closedBall (0 : ℂ) 2)).exists_bound_of_continuousOn
    (f := fun z => (Gamma z)⁻¹)
    Gamma_reciprocal.2.1.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun ν hν k => ?_⟩
  apply le_trans _ (le_max_left _ _)
  induction k with
  | zero => simpa using hB (ν+1) (.inl ⟨ν,hν,rfl⟩)
  | succ k ih =>
    rw [Nat.cast_succ, show (k : ℂ) + 1 + ν = k + ν + 1 by ring]
    by_cases h : 1 ≤ ‖(k : ℂ) + ν + 1‖
    · rw [Gamma_add_one _ (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h)), mul_inv,
        norm_mul, norm_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h)).trans ih
    · apply hB
      right
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)

private lemma core_norm (s ν : ℂ) (k : ℕ) (z : ℂ) :
    ‖coreTerm s ν k z‖ = ‖s * (z/2)^2‖^k / (k.factorial : ℝ) * ‖(Gamma (k + ν + 1))⁻¹‖ := by
  rw [coreTerm, pow_mul, ← mul_pow, norm_div, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma half_slit {z : ℂ} (hz : z ∈ slitPlane) : z/2 ∈ slitPlane := by
  simpa [slitPlane] using hz

private lemma majorant (s : ℂ) (K : Set (ℂ × ℂ)) (hK : IsCompact K)
    (h : ∀ p ∈ K, p.2 ∈ slitPlane) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ k, ∀ p ∈ K, ‖cylinderTerm s p.1 k p.2‖ ≤ M k := by
  obtain ⟨C,hC,hg⟩ := gamma_bound _ (hK.image continuous_fst)
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn
    (f := fun p => s * (p.2/2)^2) (by fun_prop)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun p => (p.2/2)^p.1)
    (ContinuousOn.cpow (by fun_prop) (by fun_prop) (fun p hp => half_slit (h p hp)))
  refine ⟨_, ((Real.summable_pow_div_factorial R).mul_right C).mul_left B, ?_⟩
  intro k p hp
  rw [term_factor _ _ _ (h p hp), norm_mul, core_norm]
  have hr := hR p hp
  have hb := hB p hp
  have hc := hg p.1 ⟨p,hp,rfl⟩ k
  have hB0 := (norm_nonneg _).trans hb
  have hR0 := (norm_nonneg _).trans hr
  gcongr

theorem cylinder_normal : Specs.cylinder_normal := by
  intro s d K hK h
  obtain ⟨r,hr,hs⟩ := hK.exists_cthickening_subset_open
    (isOpen_slitPlane.preimage (continuous_snd (X := ℂ))) (show K ⊆ Prod.snd ⁻¹' slitPlane from
      fun p hp => h p hp)
  obtain ⟨M,hM,hm⟩ := majorant s (cthickening r K) hK.cthickening (fun _ hp => hs hp)
  refine ⟨_, (hM.mul_left (d.factorial : ℝ)).div_const (r^d), ?_⟩
  intro k p hp
  have incl (z : ℂ) (hz : dist z p.2 ≤ r) : (p.1,z) ∈ cthickening r K := by
    apply mem_cthickening_of_dist_le _ p _ _ hp
    rw [Prod.dist_eq]
    exact max_le (by simp [hr.le]) hz
  apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := M k) d hr
  · apply DifferentiableOn.diffContOnCl_ball (U := slitPlane) _ (fun z hz => hs (incl z hz))
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    unfold cylinderTerm
    fun_prop (disch := exact half_slit hz)
  · exact fun z hz => hm k (p.1,z) (incl z (mem_sphere.mp hz).le)

theorem cylinder_remainder : Specs.cylinder_remainder := by
  intro s K hK
  obtain ⟨C,hC,hg⟩ := gamma_bound K hK
  let M := fun k : ℕ => ‖s‖^k / (k.factorial : ℝ) * C
  have hM : Summable M := (Real.summable_pow_div_factorial ‖s‖).mul_right C
  have ht := (summable_nat_add_iff 1).mpr hM
  refine ⟨∑' k, M (k+1), tsum_nonneg (g := fun k => M (k+1)) (fun k => by unfold M; positivity), ?_⟩
  intro ν hν z hz
  have hh := (hasSum_nat_add_iff' 1).mpr ((cylinder_core s ν).2.2 z)
  rw [Finset.sum_range_one, show coreTerm s ν 0 z = 1 / Gamma (1 + ν) by
    simp [coreTerm, add_comm]] at hh
  apply hh.norm_le_of_bounded (ht.hasSum.mul_right (‖z‖^2))
  intro k
  rw [core_norm, norm_mul, norm_pow, mul_pow]
  have hhalf : ‖z/2‖ ≤ ‖z‖ := by
    rw [norm_div, norm_ofNat]
    linarith [norm_nonneg z]
  have hp : (‖z/2‖^2)^(k+1) ≤ ‖z‖^2 :=
    (pow_le_of_le_one (by positivity) (pow_le_one₀ (norm_nonneg _) (hhalf.trans hz))
      (Nat.succ_ne_zero k)).trans (by gcongr)
  unfold M
  rw [show ∀ a b c d : ℝ, a / b * c * d = a * d / b * c by intros; ring]
  gcongr
  exact hg ν hν _
end JointExpansions.AN14
