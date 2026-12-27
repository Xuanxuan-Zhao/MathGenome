import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C03_05
import MathGenome.Internal.FourierSobolev.P102.U4.PointSupport
import MathGenome.Internal.FourierSobolev.P102.U4.SchwartzRestriction

noncomputable section
open P102.U4 MeasureTheory Laplacian LineDeriv FourierTransform
open scoped ContDiff Topology
namespace JointAnalysis.AN11.C03_05
theorem point : Expected.point := ⟨pointSupport_representation, dirac_derivative_formula⟩

variable {d : ℕ}
local notation "S" => SchwartzMap (Space d) ℂ
local notation "D" => TemperedDistribution (Space d) ℂ
local notation "B" => EuclideanSpace.basisFun (Fin d) ℝ
local notation "C" => (2 * Real.pi * Complex.I)

lemma growth {f : Space d → ℂ} (hf : f ∈ polynomials d) : f.HasTemperateGrowth := by
  unfold polynomials at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; dsimp; fun_prop
  | algebraMap r => exact Function.HasTemperateGrowth.const r
  | add _ _ _ _ h k => exact h.add k
  | mul _ _ _ _ h k => exact h.mul k

lemma integrable_poly {f : Space d → ℂ} (hf : f ∈ polynomials d) (φ : S) :
    Integrable (fun x => φ x * f x) := by
  have h := (SchwartzMap.smulLeftCLM ℂ f φ).integrable (μ := volume)
  simpa only [SchwartzMap.smulLeftCLM_apply (growth hf), smul_eq_mul, mul_comm] using h

/-- Division by the squared norm is smooth since the test vanishes near zero. -/
lemma divideTest (φ : WholeTests d ℂ) (h : (0 : Space d) ∉ tsupport φ) :
    ∃ ψ : S, ∀ x, (‖x‖ ^ 2 : ℝ) • ψ x = φ x := by
  let g := fun x : Space d => (‖x‖ ^ 2 : ℝ)⁻¹ • φ x
  have hc : HasCompactSupport g := φ.hasCompactSupport.mono (by
    intro x hx
    exact fun he => hx (by simp [g, he]))
  have hz := notMem_tsupport_iff_eventuallyEq.mp h
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      change φ y = 0 at hy
      simp [g, hy]
    · have hn : ContDiffAt ℝ ∞ (fun y : Space d => ‖y‖ ^ 2) x := ContDiffAt.norm_sq ℝ contDiffAt_id
      exact (hn.inv (by simpa using hx)).smul
        ((φ.contDiff.of_le (by simp)).contDiffAt)
  refine ⟨hc.toSchwartzMap hg, fun x => ?_⟩
  change (‖x‖ ^ 2 : ℝ) • g x = _
  by_cases hx : x = 0
  · subst x
    have e : φ 0 = 0 := hz.eq_of_nhds
    simp [e]
  · exact smul_inv_smul₀ (by positivity : (‖x‖ ^ 2 : ℝ) ≠ 0) _

lemma off_zero (u : D) (hu : Δ u = 0) (φ : WholeTests d ℂ)
    (h : (0 : Space d) ∉ tsupport φ) : 𝓕 u (testToSchwartz d ℂ φ) = 0 := by
  obtain ⟨ψ,hψ⟩ := divideTest φ h
  have he : Δ (𝓕 ψ) = 𝓕 (C ^ 2 • testToSchwartz d ℂ φ) := by
    rw [SchwartzMap.laplacian_eq_sum B]
    simp_rw [SchwartzMap.lineDerivOp_fourier_eq]
    rw [← fourier_sum]
    congr 1
    ext x
    rw [sum_apply, smul_apply]
    change _ = C ^ 2 • φ x
    rw [← hψ, ← (B).sum_sq_inner_left x, Finset.sum_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have ht : (fun y : Space d => inner ℝ y (B i)).HasTemperateGrowth := by fun_prop
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_pow]
    ring
  have e : u (Δ (𝓕 ψ)) = 0 := by rw [← TemperedDistribution.laplacian_apply_apply, hu]; rfl
  rw [he, ← TemperedDistribution.fourier_apply, map_smul, smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by simp [Real.pi_ne_zero, Complex.I_ne_zero])


/-- Moving each derivative inside the inverse transform multiplies the input by a coordinate and the Fourier constant. -/
lemma inverse_word (l : List (Fin d)) :
    ∃ f ∈ polynomials d, ∀ φ : S, ∃ ψ : S,
      partialWord (𝓕⁻ φ : S) l = ⇑(𝓕⁻ ψ : S) ∧ ∀ x, ψ x = φ x * f x := by
  induction l with
  | nil => exact ⟨1, one_mem _, fun φ => ⟨φ,rfl,fun x => (mul_one _).symm⟩⟩
  | cons i l ih =>
    obtain ⟨f,hf,h⟩ := ih
    let v := coordinateVector d i
    let g := fun x : Space d => (inner ℝ x v : ℂ)
    have hg : g ∈ polynomials d := Algebra.subset_adjoin ⟨i,rfl⟩
    refine ⟨C • (g * f), (polynomials d).smul_mem (mul_mem hg hf) _, fun φ => ?_⟩
    obtain ⟨ψ,hψ,e⟩ := h φ
    refine ⟨C • SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) ψ, ?_, fun x => ?_⟩
    · rw [← SchwartzMap.lineDerivOp_fourierInv_eq, partialWord, hψ]
      funext x
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    · have ht : (inner ℝ · v).HasTemperateGrowth := by fun_prop
      simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, e, Pi.smul_apply,
        Pi.mul_apply, g, Complex.real_smul, smul_eq_mul]
      ring

lemma inverse_jet (α : MultiIndex d) :
    ∃ f ∈ polynomials d, ∀ φ : S, multiPartial (𝓕⁻ φ : S) α 0 = ∫ x, φ x * f x := by
  obtain ⟨f,hf,h⟩ := inverse_word (α.sort (· ≤ ·))
  refine ⟨f,hf, fun φ => ?_⟩
  obtain ⟨ψ,e,hψ⟩ := h φ
  rw [multiPartial, e]
  change (𝓕 ψ) (-(0 : Space d)) = _
  simp [SchwartzMap.fourier_coe, Real.fourier_eq, hψ]

lemma wordCLM (l : List (Fin d)) :
    ∃ A : S →L[ℂ] S, ∀ φ : S, ⇑(A φ) = partialWord φ l := by
  induction l with
  | nil => exact ⟨ContinuousLinearMap.id ℂ _, fun _ => rfl⟩
  | cons i l ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨(lineDerivOpCLM ℂ S (coordinateVector d i)).comp A, fun φ => ?_⟩
    rw [partialWord, ← hA]
    rfl

lemma jet_cont (α : MultiIndex d) :
    Continuous (fun φ : S => multiPartial φ α 0) := by
  obtain ⟨A,hA⟩ := wordCLM (α.sort (· ≤ ·))
  simp_rw [multiPartial, ← hA]
  exact (TemperedDistribution.delta (0 : Space d)).continuous.comp A.continuous

/-- Obtain the finite jet on compact tests, then extend the equality by density. -/
lemma fourier_jet (u : D) (hu : Δ u = 0) :
    ∃ (m : ℕ) (a : BoundedMultiIndex d m → ℂ), ∀ φ : S,
      𝓕 u φ = ∑ α, a α * multiPartial φ α.val 0 := by
  let I : WholeTests d ℂ →L[ℂ] S :=
    ⟨testToSchwartz d ℂ, (schwartzInclusion d ℂ).1⟩
  let T : DistributionSpace ℂ (⊤ : TopologicalSpace.Opens (Space d)) :=
    ContinuousLinearMap.comp (𝓕 u : D) I
  have hs : relativeSupport T ⊆ {0} := by
    intro x hx
    by_contra h
    apply hx.2
    refine Set.mem_sUnion.mpr ⟨({0} : Set (Space d))ᶜ,
      ⟨isClosed_singleton.isOpen_compl, Set.subset_univ _, ?_⟩, h⟩
    exact fun φ hφ => off_zero u hu φ (fun he => hφ he rfl)
  obtain ⟨m,c,hc⟩ := pointSupport_representation d ℂ ⊤ 0 (Set.mem_univ _) T hs
  refine ⟨m,fun α => c α * (-1) ^ α.val.card, ?_⟩
  apply funext_iff.mp
  apply (schwartzInclusion d ℂ).2.2.equalizer (𝓕 u : D).continuous
    (continuous_finsetSum _ fun α _ => continuous_const.mul (jet_cont α.val))
  funext φ
  change T φ = ∑ α, c α * (-1) ^ α.val.card * multiPartial φ α.val 0
  rw [hc, pointDerivativeSum_apply]
  simp only [mul_assoc]

lemma polynomial_of_harmonic (u : D) (hu : Δ u = 0) :
    ∃ f ∈ polynomials d, represents u f := by
  obtain ⟨m,a,ha⟩ := fourier_jet u hu
  choose f hf he using fun α : BoundedMultiIndex d m => inverse_jet α.val
  refine ⟨∑ α, a α • f α, (polynomials d).sum_mem
    (fun α _ => (polynomials d).smul_mem (hf α) _), fun φ => ?_⟩
  have h := ha (𝓕⁻ φ)
  rw [TemperedDistribution.fourier_apply, fourier_fourierInv_eq] at h
  rw [h]
  simp_rw [he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro α _
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  · intro α _
    exact integrable_poly ((polynomials d).smul_mem (hf α) (a α)) φ

lemma lap_cont {f : Space d → ℂ} (hf : f ∈ polynomials d) : Continuous (classicalLap f) :=
  continuous_finsetSum _ fun i _ => (partialWord_contDiff (growth hf).1 [i,i]).continuous

/-- Twice integrating by parts in each coordinate identifies the two Laplacians on compact tests. -/
lemma lap_pair {u : D} {f : Space d → ℂ} (hf : f ∈ polynomials d)
    (hr : represents u f) (φ : WholeTests d ℂ) :
    (Δ u) (testToSchwartz d ℂ φ) = ∫ x, φ x * classicalLap f x := by
  rw [TemperedDistribution.laplacian_apply_apply, SchwartzMap.laplacian_eq_sum B, map_sum]
  simp_rw [classicalLap, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [hr, integral_test_mul_partialWord ⊤ [i,i] ((growth hf).1.of_le (by simp)).contDiffOn φ]
    simp only [List.length_cons, List.length_nil, zero_add, one_add_one_eq_two, neg_sq,
      one_pow, one_mul, testPartialWord_coe]
    rfl
  · intro i _
    exact (φ.continuous.mul (partialWord_contDiff (growth hf).1 [i,i]).continuous).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.mul_right)

lemma lap_iff {u : D} {f : Space d → ℂ} (hf : f ∈ polynomials d)
    (hr : represents u f) : Δ u = 0 ↔ classicalLap f = 0 := by
  constructor
  · intro hu
    apply ((lap_cont hf).ae_eq_iff_eq volume continuous_const).mp
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (lap_cont hf).locallyIntegrable
    intro g hg hc
    let η : WholeTests d ℝ := ⟨g, hg, hc, Set.subset_univ _⟩
    let φ : WholeTests d ℂ := TestFunction.postcompCLM Complex.ofRealCLM η
    have h := lap_pair hf hr φ
    rw [hu] at h
    simp_rw [Complex.real_smul]
    exact h.symm
  · intro he
    have h : ⇑(Δ u : D) = ⇑(0 : D) := by
      apply (schwartzInclusion d ℂ).2.2.equalizer (Δ u : D).continuous (0 : D).continuous
      funext φ
      change (Δ u) (testToSchwartz d ℂ φ) = 0
      rw [lap_pair hf hr, he]
      simp
    exact DFunLike.ext' h

theorem harmonic : Expected.harmonic := by
  constructor
  · intro d u
    constructor
    · intro hu
      obtain ⟨f,hf,hr⟩ := polynomial_of_harmonic u hu
      exact ⟨f,hf,(lap_iff hf hr).mp hu,hr⟩
    · rintro ⟨f,hf,he,hr⟩
      exact (lap_iff hf hr).mpr he
  · intro d f hf he
    let u : TemperedDistribution (Space d) ℂ := Function.HasTemperateGrowth.toTemperedDistribution volume (growth hf)
    have hr : represents u f := fun φ => rfl
    exact ⟨u,(lap_iff hf hr).mpr he,hr⟩

end JointAnalysis.AN11.C03_05
