import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevEmbedding
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_03
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ContDiff Topology RealInnerProductSpace FourierTransform
namespace JointExpansions.AN19.SobolevEmbedding
variable {n : ℕ}


private def decay (t : ℝ) (x : E n) := rho x ^ t

private lemma decayLp {t : ℝ} (ht : (n : ℝ) < -2*t) :
    MemLp (@decay n t) 2 volume := by
  have hc : Continuous (@decay n t) := by
    unfold decay rho
    exact Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)] at ht
  apply (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (E n))) ht).congr
  filter_upwards with x
  rw [decay, rho, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private lemma meas {s : ℝ} {f : E n → ℂ} (hf : MemLp (sobolevWeight s f) 2 volume) :
    AEStronglyMeasurable f := by
  have hc : Continuous (@decay n (-s)) := by
    unfold decay rho
    exact Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
  apply (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable).congr
  filter_upwards with x
  have h : 0 < rho x := by unfold rho; positivity
  change decay (-s) x • sobolevWeight s f x = f x
  simp only [Pi.smul_apply, decay, sobolevWeight, smul_smul, ← Real.rpow_add h,
    neg_add_cancel, Real.rpow_zero, one_smul]

private lemma cs {a b : E n → ℝ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    (∫ x, a x * b x) ≤ lpNorm a 2 volume * lpNorm b 2 volume := by
  have h := real_inner_le_norm (ha.toLp a) (hb.toLp b)
  rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp] at h
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp,hb.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]



private lemma moment {s : ℝ} {k j : ℕ} (hs : (k : ℝ) + n/2 < s) (hj : j ≤ k)
    {f : E n → ℂ} (hf : MemLp (sobolevWeight s f) 2 volume) :
    Integrable (fun x => ‖x‖ ^ j * ‖f x‖) ∧
    (∫ x, ‖x‖ ^ j * ‖f x‖) ≤ lpNorm (@decay n (k-s)) 2 volume *
      lpNorm (sobolevWeight s f) 2 volume := by
  have ha := decayLp (n := n) (t := k-s) (by linarith)
  have hb := hf.norm
  have hi := ha.integrable_mul hb
  have h (x : E n) : ‖x‖ ^ j * ‖f x‖ ≤ decay (k-s) x * ‖sobolevWeight s f x‖ := by
    have hr : 0 < rho x := by unfold rho; positivity
    rw [decay, sobolevWeight, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
      ← mul_assoc, ← Real.rpow_add hr, sub_add_cancel]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.rpow_natCast]
    have hr1 : 1 ≤ rho x := by unfold rho; exact Real.one_le_sqrt.mpr (by nlinarith)
    have hr2 : ‖x‖ ≤ rho x := by
      unfold rho
      exact Real.le_sqrt_of_sq_le (by linarith)
    exact (pow_le_pow_left₀ (norm_nonneg _) hr2 j).trans (pow_le_pow_right₀ hr1 hj)
  have hi' : Integrable (fun x => ‖x‖ ^ j * ‖f x‖) := by
    apply hi.mono' (((continuous_norm.pow j).aestronglyMeasurable).mul (meas hf).norm)
    filter_upwards with x
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ j * ‖f x‖)]
    exact h x
  have hc := cs ha hb
  rw [lpNorm_norm hf.aestronglyMeasurable] at hc
  exact ⟨hi', (integral_mono hi' hi h).trans hc⟩

private def phase (n : ℕ) : E n →L[ℝ] E n →L[ℝ] ℝ :=
  (-2 * Real.pi)⁻¹ • innerSL ℝ

private def c (n : ℕ) : ℂ := ((2 * (Real.pi : ℂ)) ^ n)⁻¹

open VectorFourier
private lemma formula (f : E n → ℂ) :
    inverseFourier f = c n • fourierIntegral Real.fourierChar volume
      (phase n).toLinearMap₁₂ f := by
  funext x
  rw [Pi.smul_apply, Real.vector_fourierIntegral_eq_integral_exp_smul, inverseFourier]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  change Complex.exp (Complex.I * ↑(inner ℝ x y)) * f y =
    Complex.exp (↑(-2 * Real.pi * ((-2 * Real.pi)⁻¹ * inner ℝ y x)) * Complex.I) * f y
  rw [mul_inv_cancel_left₀ (by exact mul_ne_zero (by norm_num) Real.pi_ne_zero),
    real_inner_comm, mul_comm Complex.I]


private def B (n k : ℕ) (s : ℝ) :=
  ‖c n‖ * ((1 + 2 * Real.pi * ‖phase n‖) ^ k * lpNorm (@decay n (k-s)) 2 volume)

private lemma estimate {s : ℝ} {k : ℕ} (hs : (k : ℝ) + n/2 < s)
    {f : E n → ℂ} (hf : MemLp (sobolevWeight s f) 2 volume) :
    ContDiff ℝ k (inverseFourier f) ∧ ∀ j : ℕ, j ≤ k → ∀ x,
      ‖iteratedFDeriv ℝ j (inverseFourier f) x‖ ≤
      B n k s * lpNorm (sobolevWeight s f) 2 volume := by
  have hi (j : ℕ) (hj : (j : ℕ∞) ≤ k) := (moment hs (j := j) (by exact_mod_cast hj) hf).1
  have hd := contDiff_fourierIntegral (phase n) hi
  rw [formula]
  refine ⟨hd.const_smul (c n), ?_⟩
  intro j hj x
  rw [iteratedFDeriv_const_smul_apply (hd.of_le (by exact_mod_cast hj) |>.contDiffAt),
    iteratedFDeriv_fourierIntegral (phase n) hi (meas hf) (by exact_mod_cast hj),
    norm_smul, B, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_fourierIntegral_le_integral_norm ..).trans
  have hm := moment hs hj hf
  let a := 2 * Real.pi * ‖phase n‖
  have ha : 0 ≤ a := by unfold a; positivity
  have hp : a ^ j ≤ (1+a) ^ k :=
    (pow_le_pow_left₀ ha (by linarith : a ≤ 1+a) j).trans (pow_le_pow_right₀ (by linarith) hj)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm.2 (pow_nonneg (by linarith : 0 ≤ 1+a) k))
  rw [← integral_const_mul]
  apply integral_mono (integrable_fourierPowSMulRight (phase n) hm.1 (meas hf)).norm
    (hm.1.const_mul _)
  intro y
  refine (norm_fourierPowSMulRight_le (phase n) f y j).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

open P102.Specs.U3.TemperedFourier
private lemma represents {s : ℝ} {u : Tempered n} {f : E n → ℂ}
    (hf : isSobolevRepresentative s u f) (hi : Integrable f) :
    Induces u (inverseFourier f) := by
  obtain ⟨ha,_,hb⟩ := TemperedTransform.l1 f hi
  let v := regularLp_value (memLp_one_iff_integrable.mpr hi).toLp
  have he : v = fourierDual u := by
    ext φ
    exact (ha φ).2.trans (hf.2 φ).2.symm
  rw [show inverseFourierDual v = u by rw [he, ((TemperedTransform.dual n).2.2 u).1]] at hb
  exact hb



private lemma lOne {s : ℝ} {k : ℕ} (hs : (k : ℝ) + n/2 < s)
    {f : E n → ℂ} (hf : MemLp (sobolevWeight s f) 2 volume) : Integrable f :=
  (integrable_norm_iff (meas hf)).mp (by simpa using (moment hs (Nat.zero_le k) hf).1)

theorem embedding : Expected.embedding := by
  intro n k s hs
  have hp : 0 < SobolevCore.factor n := by unfold SobolevCore.factor; positivity
  refine ⟨(1 + |B n k s|) / SobolevCore.factor n, by positivity, ?_⟩
  intro u
  let f := sobolevRepresentative u
  have hf : isSobolevRepresentative s u.val f := Classical.choose_spec u.property
  have hm : MemLp (sobolevWeight s f) 2 volume := hf.1
  refine ⟨inverseFourier f, (estimate hs hm).1, represents hf (lOne hs hm), ?_⟩
  intro j hj x
  apply ((estimate hs hm).2 j hj x).trans
  change _ ≤ _ / _ * (SobolevCore.factor n * lpNorm (sobolevWeight s f) 2 volume)
  rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) lpNorm_nonneg

open private scaled stretch from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TemperedTransform
open TemperedTransform
open JointAnalysis.AN11 (localize localize_spec compactFourierRepresentation)
variable {Ω : Opens (E n)}

private lemma localized (u : DistributionSpace Ω) (χ : TestSpace Ω) :
    ∃ T : Tempered n, (∀ φ : P102.U4.WholeTests n ℂ,
      T (P102.U4.testToSchwartz n ℂ φ) = localize u χ φ) ∧
      Induces (fourierDual T) (localizedFourier u χ) := by
  obtain ⟨h,he⟩ := JointAnalysis.AN11.localizedFourier_spec u χ
  obtain ⟨T,ht,_,hf,_⟩ := compactFourierRepresentation _ h
  refine ⟨T,ht,?_⟩
  unfold localizedFourier
  rw [he]
  simpa only [one_mul] using! scaled (v := fourierDual T) hf 1 (fun φ => by
    rw [one_mul, (scaling T φ (stretch φ) (fun _ => rfl)).1])

private def piece (u : DistributionSpace Ω) (χ : TestSpace Ω) :=
  inverseFourier (localizedFourier u χ)

private lemma piece_spec (u : DistributionSpace Ω) (hu : ∀ k : ℕ, memLocalSobolev k u)
    (χ : TestSpace Ω) :
    ContDiff ℝ ∞ (piece u χ) ∧ ∀ φ : P102.U4.WholeTests n ℂ,
      Integrable (fun y => piece u χ y * φ y) ∧
      localize u χ φ = ∫ y, piece u χ y * φ y := by
  have hs (k : ℕ) : (k : ℝ) + n/2 < ((k+n+1 : ℕ) : ℝ) := by push_cast; linarith
  have hm (k : ℕ) : MemLp (sobolevWeight ((k+n+1 : ℕ) : ℝ) (localizedFourier u χ)) 2 volume :=
    hu (k+n+1) χ
  refine ⟨contDiff_infty.mpr (fun k => (estimate (hs k) (hm k)).1), ?_⟩
  obtain ⟨T,ht,hf⟩ := localized u χ
  have hi := represents (u := T) ⟨hm 0,hf⟩ (lOne (hs 0) (hm 0))
  intro φ
  rw [← ht]
  exact hi (P102.U4.testToSchwartz n ℂ φ)



private def multiply (g : E n → ℝ) (hg : ContDiff ℝ ∞ g) (χ : TestSpace Ω) :
    P102.U4.WholeTests n ℂ :=
  ⟨fun x => (g x : ℂ) * χ x, (Complex.ofRealCLM.contDiff.comp hg).mul χ.contDiff,
   χ.hasCompactSupport.mul_left, Set.subset_univ _⟩

private lemma compatible (u : DistributionSpace Ω) (hu : ∀ k : ℕ, memLocalSobolev k u)
    (χ ψ : TestSpace Ω) (x : E n) : piece u χ x * ψ x = piece u ψ x * χ x := by
  have hc (a b : TestSpace Ω) : Continuous (fun y => piece u a y * b y) :=
    (piece_spec u hu a).1.continuous.mul b.contDiff.continuous
  suffices he : (fun y => piece u χ y * ψ y) = (fun y => piece u ψ y * χ y) from
    congrFun he x
  apply (Continuous.ae_eq_iff_eq volume (hc χ ψ) (hc ψ χ)).mp
  apply ae_eq_of_integral_contDiff_smul_eq (hc χ ψ).locallyIntegrable (hc ψ χ).locallyIntegrable
  intro g hg _
  have eq (a b : TestSpace Ω) :
      (∫ y, g y • (piece u a y * b y)) = localize u a (multiply g hg b) := by
    rw [((piece_spec u hu a).2 _).2]
    apply integral_congr_ae
    filter_upwards with y
    rw [Complex.real_smul]
    change _ = piece u a y * (↑(g y) * b y)
    ring
  rw [eq,eq]
  erw [(localize_spec u χ).2, (localize_spec u ψ).2]
  apply congrArg u
  ext y
  change (↑(g y) * ψ y) * χ y = (↑(g y) * χ y) * ψ y
  ring

private lemma cutoff {K : Set (E n)} (hK : IsCompact K) (h : K ⊆ Ω) :
    ∃ χ : TestSpace Ω, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨a,_,W,hw,_,ha⟩ := P102.U4.cutoff n Ω ⟨K,hK⟩ h
  refine ⟨TestFunction.postcompCLM Complex.ofRealCLM a, ?_⟩
  intro x hx
  filter_upwards [W.isOpen.mem_nhds (hw hx)] with y hy
  change (a y : ℂ) = 1
  rw [ha y hy, Complex.ofReal_one]


theorem localSmooth : Expected.localSmooth := by
  intro n Ω u hu
  classical
  have existsCut (x : E n) : ∃ a : TestSpace Ω, x ∈ Ω → ∀ᶠ y in 𝓝 x, a y = 1 := by
    by_cases hx : x ∈ Ω
    · obtain ⟨a,ha⟩ := cutoff (K := {x}) isCompact_singleton (Set.singleton_subset_iff.mpr hx)
      exact ⟨a,fun _ => ha x rfl⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose a ha using existsCut
  let f := fun x => piece u (a x) x
  have eq (x : E n) (hx : x ∈ Ω) (b : TestSpace Ω) (hb : b x = 1) :
      f x = piece u b x := by
    simpa only [f,hb,(ha x hx).self_of_nhds,mul_one] using compatible u hu (a x) b x
  refine ⟨f,?_,?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply (piece_spec u hu (a x)).1.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ω.isOpen.mem_nhds hx,ha x hx] with y hy h
    exact eq y hy _ h
  intro φ
  obtain ⟨b,hb⟩ := cutoff φ.hasCompactSupport φ.tsupport_subset
  let ψ : P102.U4.WholeTests n ℂ := ⟨φ,φ.contDiff,φ.hasCompactSupport,Set.subset_univ _⟩
  have hfun : (fun y => f y * φ y) = (fun y => piece u b y * ψ y) := by
    funext y
    change _ = piece u b y * φ y
    by_cases hy : y ∈ tsupport φ
    · rw [eq y (φ.tsupport_subset hy) b (hb y hy).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have he : localize u b ψ = u φ := by
    erw [(localize_spec u b).2]
    apply congrArg u
    apply TestFunction.ext
    intro y
    change φ y * b y = φ y
    by_cases hy : y ∈ tsupport φ
    · rw [(hb y hy).self_of_nhds,mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  unfold testPairing euclideanVolume
  rw [hfun, ← he]
  exact (piece_spec u hu b).2 ψ

end JointExpansions.AN19.SobolevEmbedding

