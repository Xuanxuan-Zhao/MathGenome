import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TorusEmbedding
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PeriodicFourier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SpectralForms
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open MeasureTheory AN06.Fourier Filter
open scoped ContDiff Topology ComplexConjugate
namespace JointExpansions.AN19.Spectral.TorusEmbedding
variable {n : ℕ} {p : FormData n} {L : ℝ} {b : Basis p}

theorem FourierGraph.closed (H : FourierGraph p L b) : IsClosed (graph p) := by
  have he : graph p = {z : Jet p | ∀ j k, inner ℂ (b k) (z.2 j) =
      Complex.I * (Periodic.freq L n k j : ℂ) * inner ℂ (b k) z.1} :=
    Set.ext H.2
  rw [he]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun k => isClosed_eq
    (continuous_const.inner ((continuous_apply j).comp continuous_snd))
    (continuous_const.mul (continuous_const.inner continuous_fst))

theorem FourierGraph.unique (H : FourierGraph p L b) (u g r)
    (hg : formJet p u g) (hr : formJet p u r) : g = r := by
  funext j
  apply b.repr.injective
  ext1
  funext k
  simp only [HilbertBasis.repr_apply_apply]
  exact ((H.2 (u,g)).mp hg j k).trans ((H.2 (u,r)).mp hr j k).symm

theorem jet_expansion (z : Jet p) (hz : ∀ j k, inner ℂ (b k) (z.2 j) = Complex.I * (Periodic.freq L n k j : ℂ) * inner ℂ (b k) z.1) :
    HasSum (fun k => inner ℂ (b k) z.1 • modeJet p L b k) z := by
  have hs (u : Space p) : HasSum (fun k => inner ℂ (b k) u • b k) u := by
    simpa only [HilbertBasis.repr_apply_apply] using b.hasSum_repr u
  rw [HasSum, Prod.tendsto_iff]
  constructor
  · simpa only [HasSum, Function.comp_def, Prod.fst_sum, Prod.smul_fst, modeJet] using (hs z.1)
  · apply tendsto_pi_nhds.mpr
    intro j
    simpa only [HasSum, Function.comp_def, Prod.snd_sum, Prod.smul_snd, modeJet,
      Finset.sum_apply, Pi.smul_apply, smul_smul, hz j, mul_comm]
      using (hs (z.2 j))

theorem finite_freq (hL : 0 < L) {R : ℝ} (hR : 0 < R) :
    {k : Frequency n | squareFreq L k ≤ R^2}.Finite := by
  let B := R * L / (2 * Real.pi)
  refine (Set.Finite.pi' (fun _ : Fin n => Set.finite_Icc (-⌈B⌉) ⌈B⌉)).subset ?_
  intro k hk j
  have hj : Periodic.freq L n k j ^ 2 ≤ R^2 :=
    (Finset.single_le_sum (f := fun i => Periodic.freq L n k i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hk
  have ha := (sq_le_sq.mp hj)
  rw [abs_of_pos hR, Periodic.freq, abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hL] at ha
  have hb : |(k j : ℝ)| ≤ B :=
    (le_div_iff₀' (by positivity)).mpr ((div_le_iff₀ hL).mp ha)
  have hc := abs_le.mp (hb.trans (Int.le_ceil B))
  constructor
  · exact Int.cast_le (R := ℝ) |>.mp (by simpa using hc.1)
  · exact Int.cast_le (R := ℝ) |>.mp hc.2

theorem parseval (b : Basis p) (u : Space p) :
    HasSum (fun k => ‖inner ℂ (b k) u‖^2) (‖u‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by simp : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr u)

theorem FourierGraph.tail (H : FourierGraph p L b) (R : ℝ)
    (s : Finset (Frequency n)) (hs : ∀ k, k ∈ s ↔ squareFreq L k ≤ R^2)
    (z : Jet p) (hz : z ∈ graph p) :
    R^2 * ‖z.1 - ∑ k ∈ s, inner ℂ (b k) z.1 • b k‖^2 ≤ ∑ j, ‖z.2 j‖^2 := by
  classical
  refine hasSum_le ?_ ((parseval b _).mul_left (R^2))
    (hasSum_sum (f := fun j k => ‖inner ℂ (b k) (z.2 j)‖^2)
      (fun j _ => parseval b (z.2 j)))
  intro k
  simp only [inner_sub_right, inner_sum, inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    (H.2 z).mp hz, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul]
  split_ifs with hk
  · simp
    positivity
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge (mt (hs k).mpr hk)) (sq_nonneg _)

theorem grad_bound (z : Jet p) : ∑ j, ‖z.2 j‖^2 ≤ n * ‖z‖^2 := by
  calc
    _ ≤ ∑ _ : Fin n, ‖z‖^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z.2 i).trans (le_max_right _ _)) _
    _ = _ := by simp

theorem FourierGraph.compact (H : FourierGraph p L b) (hL : 0 < L) : Compact p L b := by
  classical
  constructor
  · intro R hR
    let s := (finite_freq (n := n) hL hR).toFinset
    have hs : ∀ k, k ∈ s ↔ squareFreq L k ≤ R^2 := by simp [s]
    exact ⟨s, hs, H.tail R s hs⟩
  intro M
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_,
    isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  let R := (Real.sqrt (n * M^2) + 1) / (ε / 2)
  have hR : 0 < R := by unfold R; positivity
  let s := (finite_freq (n := n) hL hR).toFinset
  have hs : ∀ k, k ∈ s ↔ squareFreq L k ≤ R^2 := by simp [s]
  let W := Submodule.span ℂ (b '' (s : Set (Frequency n)))
  letI : Module.Finite ℂ W := Module.Finite.span_of_finite _ (s.finite_toSet.image b)
  have hc := (isCompact_closedBall (0 : W) (M + ε/2)).image
    (continuous_subtype_val : Continuous (fun w : W => (w : Space p)))
  obtain ⟨t,ht,hcover⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded _ he
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨z, ⟨hz,hm⟩, rfl⟩
  let w := ∑ k ∈ s, inner ℂ (b k) z.1 • b k
  have hw : w ∈ W := Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have hd : dist z.1 w < ε / 2 := by
    rw [dist_eq_norm, ← mul_lt_mul_iff_right₀ hR]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow]
    refine (H.tail R s hs z hz).trans_lt ((grad_bound z).trans_lt ?_)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hm 2) (Nat.cast_nonneg n)) ?_
    unfold R
    rw [div_mul_cancel₀ _ he.ne']
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * M^2),
      Real.sqrt_nonneg ((n : ℝ) * M^2)]
  have hmem : (⟨w, hw⟩ : W) ∈ Metric.closedBall (0 : W) (M + ε/2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖w‖ ≤ _
    have hu : ‖z.1‖ ≤ M := (le_max_left _ _).trans hm
    linarith [dist_triangle z.1 w 0, dist_triangle w z.1 0, dist_comm w z.1,
      dist_zero_right w, dist_zero_right z.1]
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcover ⟨_, hmem, rfl⟩)
  obtain ⟨hyt, hwy⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
  change dist z.1 y < ε
  change dist w y < ε/2 at hwy
  linarith [dist_triangle z.1 w y]

theorem FourierGraph.mode (H : FourierGraph p L b) (k : Frequency n) :
    modeJet p L b k ∈ graph p := by
  classical
  apply (H.2 _).mpr
  intro j l
  simp only [modeJet, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  split_ifs with he
  · rw [he]
  · simp

theorem FourierGraph.dense (H : FourierGraph p L b) : Dense (formDomain p) := by
  intro u
  refine mem_closure_of_tendsto (b.hasSum_repr u) (Eventually.of_forall fun s => ?_)
  refine ⟨fun j => ∑ k ∈ s, b.repr u k • (modeJet p L b k).2 j, ?_⟩
  apply (H.2 (_, _)).mpr
  intro j l
  change inner ℂ (b l) (∑ k ∈ s, b.repr u k • (modeJet p L b k).2 j) =
    Complex.I * (Periodic.freq L n l j : ℂ) * inner ℂ (b l) (∑ k ∈ s, b.repr u k • b k)
  simp only [inner_sum, inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [(H.2 _).mp (H.mode k) j l, mul_left_comm]
  rfl

theorem pairing_eq (u : Space p) (g : Grad p) (w : Space p) (r : Grad p)
    (hi : Integrable (fun x => (p.potential x : ℂ) * inner ℂ (w x) (u x)) (cellMeasure p)) :
    pairing p u g w r = (p.h : ℂ)^2 * (∑ j, inner ℂ (r j) (g j)) +
      ∫ x, (p.potential x : ℂ) * inner ℂ (w x) (u x) ∂cellMeasure p := by
  have hg (j : Fin n) (_ : j ∈ Finset.univ) := L2.integrable_inner (𝕜 := ℂ) (r j) (g j)
  unfold pairing hermitian
  rw [integral_add ((integrable_finsetSum _ hg).const_mul _) hi, integral_const_mul,
    integral_finsetSum _ hg]
  simp only [L2.inner_def]

theorem FourierGraph.eigen (H : FourierGraph p L b) (v : ℝ) (hv : ∀ x, p.potential x = v)
    (k : Frequency n) :
    operatorGraph p (b k) (((v + p.h^2 * squareFreq L k : ℝ) : ℂ) • b k) := by
  refine ⟨(modeJet p L b k).2, H.mode k, ?_⟩
  intro w r hw
  rw [pairing_eq _ _ _ _ (by
    simp only [hv]
    exact (L2.integrable_inner (𝕜 := ℂ) w (b k)).const_mul _)]
  have he (j : Fin n) : inner ℂ (r j) ((modeJet p L b k).2 j) =
      (Periodic.freq L n k j : ℂ)^2 * inner ℂ w (b k) := by
    have hi := congrArg (conj : ℂ → ℂ) ((H.2 (w,r)).mp hw j k)
    simp only [inner_conj_symm, map_mul, Complex.conj_I, Complex.conj_ofReal] at hi
    simp only [modeJet, inner_smul_right, hi]
    linear_combination - (Periodic.freq L n k j : ℂ)^2 * inner ℂ w (b k) * Complex.I_sq
  simp only [he, hv, integral_const_mul, ← L2.inner_def, hermitian, inner_smul_right,
    ← Finset.sum_mul, squareFreq]
  push_cast
  ring

theorem energy_bounds (hc : Continuous p.potential) (hm : MeasurableSet p.region)
    {B : ℝ} (hb : ∀ x ∈ p.region, |p.potential x| ≤ B) (z : Jet p) :
    |energy p z.1 z.2 - p.h^2 * ∑ j, ‖z.2 j‖^2| ≤ B * ‖z.1‖^2 := by
  let f := fun x => (p.potential x : ℂ) * inner ℂ (z.1 x) (z.1 x)
  have hi : Integrable (fun x => ‖z.1 x‖^2) (cellMeasure p) := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) z.1 z.1
  have hf : ∀ᵐ x ∂cellMeasure p, ‖f x‖ ≤ B * ‖z.1 x‖^2 := by
    filter_upwards [ae_restrict_mem (μ := euclideanVolume n) hm] with x hx
    simp [f, inner_self_eq_norm_sq_to_K, norm_pow]
    exact mul_le_mul_of_nonneg_right (hb x hx) (sq_nonneg _)
  have hfi : Integrable f (cellMeasure p) := (hi.const_mul B).mono'
    ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul (L2.integrable_inner (𝕜 := ℂ) z.1 z.1).1) hf
  have he : (∫ x, ‖z.1 x‖^2 ∂cellMeasure p) = ‖z.1‖^2 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (L2.inner_def z.1 z.1).symm
  have h := norm_integral_le_of_norm_le (hi.const_mul B) hf
  rw [integral_const_mul, he] at h
  unfold energy
  rw [pairing_eq _ _ _ _ hfi]
  have eq (j : Fin n) : inner ℂ (z.2 j) (z.2 j) = ((‖z.2 j‖^2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  simp only [eq, ← Complex.ofReal_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.add_re, Complex.ofReal_re, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans h

theorem comparison (hc : Continuous p.potential) (hm : MeasurableSet p.region)
    (hh : 0 < p.h) {c B : ℝ} (hb : ∀ x ∈ p.region, |p.potential x| ≤ B) (hB : B + 1 < c) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ z : Jet p,
      A * ‖z‖^2 ≤ shifted p c z ∧ shifted p c z ≤ D * ‖z‖^2 := by
  refine ⟨min 1 (p.h^2), p.h^2 * n + |B+c| + 1, by positivity, by positivity, fun z => ?_⟩
  have hu : ‖z.1‖^2 ≤ ‖z‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
  have hg : ‖z.2‖^2 ≤ ∑ j, ‖z.2 j‖^2 := by
    rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    exact Finset.single_le_sum (f := fun i => ‖z.2 i‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  obtain ⟨h1,h2⟩ := abs_le.mp (energy_bounds hc hm hb z)
  unfold shifted
  constructor
  · have ha : min 1 (p.h^2) * ‖z‖^2 ≤ ‖z.1‖^2 + p.h^2 * ∑ j, ‖z.2 j‖^2 := by
      rw [Prod.norm_def]
      rcases le_total ‖z.1‖ ‖z.2‖ with h|h
      · rw [max_eq_right h]
        exact (mul_le_mul (min_le_right _ _) hg (sq_nonneg _) (sq_nonneg _)).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      · rw [max_eq_left h]
        exact (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)).trans
          (le_add_of_nonneg_right (by positivity))
    linarith [mul_le_mul_of_nonneg_right hB.le (sq_nonneg ‖z.1‖)]
  · linarith [mul_le_mul_of_nonneg_left (grad_bound z) (sq_nonneg p.h),
      mul_le_mul (le_abs_self (B+c)) hu (sq_nonneg _) (abs_nonneg _), sq_nonneg ‖z‖]

theorem FourierGraph.domain (H : FourierGraph p L b)
    (hc : Continuous p.potential) (hm : MeasurableSet p.region) (hh : 0 < p.h)
    (hs : smooth p L ⊆ graph p)
    (ht : (Submodule.span ℂ (Set.range (modeJet p L b)) : Set (Jet p)) ⊆ smooth p L) :
    Domain p L b := by
  have ht' (z : Jet p) (s : Finset (Frequency n)) :
      (∑ k ∈ s, inner ℂ (b k) z.1 • modeJet p L b k) ∈
        Submodule.span ℂ (Set.range (modeJet p L b)) :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)
  refine ⟨H.closed.isComplete, H.dense, H.unique, Set.Subset.antisymm
    (closure_minimal hs H.closed) (fun z hz =>
      mem_closure_of_tendsto (jet_expansion z ((H.2 z).mp hz)) (Eventually.of_forall fun s => ht (ht' z s))),
    ?_⟩
  rintro c ⟨B,hb,hB⟩
  have h := comparison hc hm hh hb hB
  refine ⟨h, ?_⟩
  obtain ⟨A,D,ha,hd,hbound⟩ := h
  intro z hz ε hε
  have hlim : Tendsto (fun s : Finset (Frequency n) =>
      D * ‖z - ∑ k ∈ s, inner ℂ (b k) z.1 • modeJet p L b k‖^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := D)).mul
      (((tendsto_const_nhds (x := z)).sub (jet_expansion z ((H.2 z).mp hz))).norm.pow 2)
  obtain ⟨s,hss⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, ht (ht' z s), ht' z s, (hbound _).2.trans_lt hss⟩

theorem wave_periodic [Fact (0 < L)] (k : Frequency n) : periodicLift L (wave L k) := by
  intro x m
  unfold wave
  rw [← Periodic.phase, ← Periodic.phase]
  congr 1
  funext i
  change ((x i + L * (m i : ℝ) : ℝ) : AddCircle L) = _
  rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

theorem wave_smooth (L : ℝ) (k : Frequency n) : ContDiff ℝ ∞ (wave L k) := by
  unfold wave
  change ContDiff ℝ ∞ (fun x : E n => Complex.exp (Complex.I * Complex.ofRealCLM (∑ j, Periodic.freq L n k j * x j)))
  fun_prop

theorem wave_partial (L : ℝ) (k : Frequency n) (j : Fin n) (x : E n) :
    partialDeriv j (wave L k) x = Complex.I * (Periodic.freq L n k j : ℂ) * wave L k x := by
  let e := EuclideanSpace.single j (1 : ℝ)
  have hd : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have h := ((wave_smooth L k).differentiable (by simp) (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hd
  simp only [zero_smul, add_zero, Function.comp_def] at h
  apply h.unique
  have he (t : ℝ) : wave L k (x + t • e) =
      wave L k x * Complex.exp (Complex.I * (Periodic.freq L n k j : ℂ) * t) := by
    unfold wave
    rw [← Complex.exp_add]
    simp [e, mul_add, Finset.sum_add_distrib, PiLp.single_apply, mul_ite, mul_assoc]
  simp_rw [he]
  simpa [mul_comm] using ((((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul
    (Complex.I * (Periodic.freq L n k j : ℂ))).cexp).const_mul (wave L k x))

theorem smooth_smul {z : Jet p} (hz : z ∈ smooth p L) (a : ℂ) : a • z ∈ smooth p L := by
  obtain ⟨φ,hφ,hper,hz,hg⟩ := hz
  refine ⟨fun x => a * φ x, contDiff_const.mul hφ, fun x m => by dsimp only; rw [hper], ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul a z.1, hz] with x hx he
    exact hx.trans (by simp [he])
  intro j
  filter_upwards [Lp.coeFn_smul a (z.2 j), hg j] with x hx he
  refine hx.trans ?_
  simp [he, partialDeriv, fderiv_const_mul (hφ.differentiable (by simp) x)]

theorem smooth_add {z w : Jet p} (hz : z ∈ smooth p L) (hw : w ∈ smooth p L) :
    z + w ∈ smooth p L := by
  obtain ⟨φ,hφ,hper,hz,hg⟩ := hz
  obtain ⟨ψ,hψ,hper',hw,hr⟩ := hw
  refine ⟨fun x => φ x + ψ x, hφ.add hψ, fun x m => by dsimp only; rw [hper, hper'], ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add z.1 w.1, hz, hw] with x hx he he'
    exact hx.trans (by simp [he, he'])
  intro j
  filter_upwards [Lp.coeFn_add (z.2 j) (w.2 j), hg j, hr j] with x hx he he'
  refine hx.trans ?_
  simp [he, he', partialDeriv, fderiv_fun_add (hφ.differentiable (by simp) x)
    (hψ.differentiable (by simp) x)]

theorem smooth_mode [Fact (0 < L)] {a : ℝ} (k : Frequency n)
    (ha : ∀ᵐ x ∂cellMeasure p, b k x = a * wave L k x) :
    modeJet p L b k ∈ smooth p L := by
  refine ⟨fun x => (a : ℂ) * wave L k x, contDiff_const.mul (wave_smooth L k),
    fun x m => by dsimp only; rw [wave_periodic k], ha, ?_⟩
  intro j
  filter_upwards [Lp.coeFn_smul (Complex.I * (Periodic.freq L n k j : ℂ)) (b k), ha]
    with x hx he
  refine hx.trans ?_
  have hd := (wave_smooth L k).differentiable (by simp) x
  simp only [Pi.smul_apply, smul_eq_mul, he, partialDeriv, fderiv_const_mul hd,
    smul_apply]
  rw [show fderiv ℝ (wave L k) x _ = _ from wave_partial L k j x]
  ring

theorem smooth_span [Fact (0 < L)] {a : ℝ} (ha : ∀ k, ∀ᵐ x ∂cellMeasure p, b k x = a * wave L k x) :
    (Submodule.span ℂ (Set.range (modeJet p L b)) : Set (Jet p)) ⊆ smooth p L := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k,rfl⟩ := hz
    exact smooth_mode k (ha k)
  | zero => simpa using smooth_smul (smooth_mode (0 : Frequency n) (ha 0)) 0
  | add _ _ _ _ hx hy => exact smooth_add hx hy
  | smul c _ _ hx => exact smooth_smul hx c

def cell (L : ℝ) (n : ℕ) := {x : E n | ∀ i, 0 < x i ∧ x i < L}

theorem measurable_cell : MeasurableSet (cell L n) := by
  unfold cell
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_Ioo.preimage
    (show Measurable (fun x : E n => x i) by fun_prop))

def box (L : ℝ) (n : ℕ) := Set.Icc (0 : Fin n → ℝ) (fun _ => L)

theorem box_map (hp : p.region = cell L n) :
    MeasurePreserving (@WithLp.toLp 2 (Fin n → ℝ)) (volume.restrict (box L n)) (cellMeasure p) := by
  have h := (PiLp.volume_preserving_toLp (Fin n)).restrict_preimage
    (measurable_cell (L := L) (n := n))
  have he : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' cell L n =
      Set.univ.pi (fun _ => Set.Ioo 0 L) := by
    ext x
    simp [cell, Set.mem_pi]
  rw [he, volume_pi, Measure.restrict_congr_set (Measure.univ_pi_Ioo_ae_eq_Icc
    (f := (fun _ : Fin n => (0 : ℝ))) (g := fun _ => L))] at h
  rw [cellMeasure, hp, euclideanVolume, volume_pi, box]
  exact h

theorem cell_integrable (hp : p.region = cell L n) {φ : E n → ℂ} (hf : Continuous φ) :
    Integrable φ (cellMeasure p) := by
  apply ((box_map hp).integrable_comp hf.aestronglyMeasurable).mp
  exact (hf.comp (show Continuous (@WithLp.toLp 2 (Fin n → ℝ)) by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc

theorem partial_cont {φ : E n → ℂ} (hf : ContDiff ℝ ∞ φ) (j : Fin n) :
    Continuous (partialDeriv j φ) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem periodic_zero (hp : p.region = cell L n) (hL : 0 < L)
    {φ : E n → ℂ} (hf : ContDiff ℝ ∞ φ) (hper : periodicLift L φ) (j : Fin n) :
    (∫ x, partialDeriv j φ x ∂cellMeasure p) = 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm
    let F := fun i : Fin (n+1) => if i = j then φ ∘ T else (fun _ => (0 : ℂ))
    let D := fun (i : Fin (n+1)) x => if i = j then
      (fderiv ℝ φ (T x)).comp T.toContinuousLinearMap else 0
    have hd (x) (i) : HasFDerivAt (F i) (D i x) x := by
      unfold F D
      split
      · exact ((hf.differentiable (by simp) _).hasFDerivAt.comp x T.hasFDerivAt)
      · exact hasFDerivAt_const _ _
    have he (x) : (∑ i, D i x (Pi.single i 1)) = partialDeriv j φ (T x) := by
      rw [Finset.sum_eq_single j]
      · simp only [D, ite_true]; rfl
      · intro i _ hi; simp [D, hi]
      · simp
    have hi : IntegrableOn (fun x => ∑ i, D i x (Pi.single i 1)) (box L (n+1)) := by
      simp_rw [he]
      exact ((partial_cont hf j).comp T.continuous).continuousOn.integrableOn_compact isCompact_Icc
    have hh := integral_divergence_of_hasFDerivAt_off_countable'
      (0 : Fin (n+1) → ℝ) (fun _ => L) (fun _ => hL.le) F D ∅ Set.countable_empty
      (fun i => (show Continuous (F i) by unfold F; split; exact hf.continuous.comp T.continuous; exact continuous_const).continuousOn)
      (fun x _ => hd x) hi
    simp_rw [he] at hh
    rw [← (box_map hp).integral_comp (show MeasurableEmbedding (@WithLp.toLp 2 (Fin (n+1) → ℝ)) from
      T.toHomeomorph.measurableEmbedding)]
    refine hh.trans (Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr ?_)
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    split
    · change φ (T (i.insertNth L x)) = φ (T (i.insertNth 0 x))
      rw [← hper (T (i.insertNth 0 x)) (Pi.single i 1)]
      congr 1
      ext l
      change i.insertNth (α := fun _ => ℝ) L x l =
        i.insertNth (α := fun _ => ℝ) 0 x l + L * (((Pi.single i (1 : ℤ) : Fin (n+1) → ℤ) l : ℤ) : ℝ)
      cases l using Fin.succAboveCases i <;> simp [Fin.succAbove_ne]
    · rfl

theorem smooth_graph (hp : p.region = cell L n) (hbc : p.bc = .periodic L)
    (hL : 0 < L) : smooth p L ⊆ graph p := by
  rintro z ⟨φ,hf,hper,hz,hg⟩
  refine ⟨?_, by simp [hbc]⟩
  intro ψ hψ j
  rw [hbc] at hψ
  change ContDiff ℝ ∞ ψ ∧ periodicLift L ψ at hψ
  have h := periodic_zero hp hL (hf.mul hψ.1)
    (fun x m => by simp only [hper x m, hψ.2 x m]) j
  have he (x : E n) : partialDeriv j (fun y => φ y * ψ y) x =
      partialDeriv j φ x * ψ x + φ x * partialDeriv j ψ x := by
    simp [partialDeriv, fderiv_fun_mul (hf.differentiable (by simp) x)
      (hψ.1.differentiable (by simp) x), mul_comm, add_comm]
  change (∫ x, partialDeriv j (fun y => φ y * ψ y) x ∂cellMeasure p) = 0 at h
  simp_rw [he] at h
  rw [integral_add (cell_integrable hp (φ := fun x => partialDeriv j φ x * ψ x) ((partial_cont hf j).mul hψ.1.continuous))
    (cell_integrable hp (φ := fun x => φ x * partialDeriv j ψ x) (hf.continuous.mul (partial_cont hψ.1 j)))] at h
  refine Eq.trans (integral_congr_ae ?_) ((eq_neg_of_add_eq_zero_left h).trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hg j] with x hx; rw [hx]
  · filter_upwards [hz] with x hx; rw [hx]

theorem test_inner (hp : p.region = cell L n) {φ : E n → ℂ} (hf : Continuous φ) :
    ∃ v : Space p, ∀ u : Space p, inner ℂ v u = ∫ x, u x * φ x ∂cellMeasure p := by
  have h : MemLp (fun x => conj (φ x)) 2 (cellMeasure p) := by
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
    simp only [RCLike.norm_conj]
    apply ((box_map hp).integrable_comp (by fun_prop)).mp
    exact (show Continuous ((fun x => ‖φ x‖^2) ∘ (@WithLp.toLp 2 (Fin n → ℝ))) by
      fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨h.toLp _, fun u => ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  simp [hx, RCLike.inner_apply]

theorem weak_closed (hp : p.region = cell L n) (hbc : p.bc = .periodic L) :
    IsClosed (graph p) := by
  have he : graph p = {z : Jet p | ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → periodicLift L φ →
      ∀ j, (∫ x, z.2 j x * φ x ∂cellMeasure p) =
        -(∫ x, z.1 x * partialDeriv j φ x ∂cellMeasure p)} := by
    ext z
    simp [graph, formJet, weakGradient, hbc]
  rw [he]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun φ => isClosed_iInter fun hf => isClosed_iInter fun _ =>
    isClosed_iInter fun j => ?_
  obtain ⟨v,hv⟩ := test_inner hp hf.continuous
  obtain ⟨w,hw⟩ := test_inner hp (partial_cont hf j)
  simp_rw [← hv, ← hw]
  exact isClosed_eq (continuous_const.inner ((continuous_apply j).comp continuous_snd))
    (continuous_const.inner continuous_fst).neg

theorem wave_neg (L : ℝ) (k : Frequency n) (x : E n) :
    wave L (-k) x = conj (wave L k x) := by
  simp [wave, Periodic.freq, ← Complex.exp_conj, map_ofNat, neg_div, Finset.sum_neg_distrib]

theorem characterize [hL : Fact (0 < L)] (hp : p.region = cell L n) (hbc : p.bc = .periodic L)
    {a : ℝ} (ha : 0 < a) (hm : ∀ k, ∀ᵐ x ∂cellMeasure p, b k x = a * wave L k x) :
    FourierGraph p L b := by
  refine ⟨⟨a,ha,hm⟩, fun z => ⟨?_, ?_⟩⟩
  · intro hz j k
    have hw := hz.1 (wave L (-k)) (by
      rw [hbc]; exact ⟨wave_smooth _ _, wave_periodic _⟩) j
    have he (u : Space p) : inner ℂ (b k) u =
        (a : ℂ) * ∫ x, u x * wave L (-k) x ∂cellMeasure p := by
      rw [L2.inner_def, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hm k] with x hx
      simp [hx, RCLike.inner_apply, wave_neg]
      ring
    have hd (x : E n) : z.1 x * partialDeriv j (wave L (-k)) x =
        -(Complex.I * (Periodic.freq L n k j : ℂ)) * (z.1 x * wave L (-k) x) := by
      rw [wave_partial]
      simp [Periodic.freq, neg_div]
      ring
    simp_rw [hd] at hw
    rw [integral_const_mul] at hw
    rw [he, he, hw]
    ring
  · intro hz
    apply (weak_closed hp hbc).mem_of_tendsto (jet_expansion z hz)
    refine Eventually.of_forall fun s => smooth_graph hp hbc hL.out (smooth_span hm ?_)
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)

def wrap (L : ℝ) (x : E n) : Torus L n := fun i => (x i : AddCircle L)

theorem wrap_map [hL : Fact (0 < L)] (hp : p.region = cell L n) :
    MeasurePreserving (wrap L) (cellMeasure p) (Periodic.vol L n) := by
  have h := measurePreserving_pi (fun _ : Fin n => volume.restrict (Set.Ioc 0 (0 + L)))
    (fun _ => (volume : Measure (AddCircle L))) (fun _ => AddCircle.measurePreserving_mk L 0)
  rw [← Measure.restrict_pi_pi, Measure.restrict_congr_set Measure.univ_pi_Ioc_ae_eq_Icc] at h
  have hv : Measure.pi (fun _ : Fin n => (volume : Measure (AddCircle L))) = Periodic.vol L n := by
    apply Measure.pi_eq
    intro s hs
    simp only [Periodic.vol, Measure.smul_apply, smul_eq_mul, haar, Measure.pi_pi,
      AddCircle.volume_eq_smul_haarAddCircle, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hL.out.le]
  rw [hv, zero_add] at h
  have h' := (box_map hp)
  refine ⟨by unfold wrap; fun_prop, ?_⟩
  rw [← h'.map_eq, Measure.map_map (by unfold wrap; fun_prop) h'.measurable]
  exact h.map_eq

def unwrap (L : ℝ) [Fact (0 < L)] (y : Torus L n) : E n :=
  WithLp.toLp 2 fun i => ((AddCircle.measurableEquivIoc L 0 (y i)).val)

theorem unwrap_wrap [Fact (0 < L)] (hp : p.region = cell L n) :
    ∀ᵐ x ∂cellMeasure p, unwrap L (wrap L x) = x := by
  filter_upwards [ae_restrict_mem (μ := euclideanVolume n)
    (show MeasurableSet p.region by rw [hp]; exact measurable_cell)] with x hx
  rw [hp] at hx
  ext i
  let t : Set.Ioc (0 : ℝ) (0 + L) := ⟨x i, (hx i).1, by simpa using (hx i).2.le⟩
  exact congrArg Subtype.val ((AddCircle.measurableEquivIoc L 0).apply_symm_apply t)

theorem unwrap_map [Fact (0 < L)] (hp : p.region = cell L n) :
    MeasurePreserving (unwrap L) (Periodic.vol L n) (cellMeasure p) := by
  have hm : Measurable (unwrap L (n := n)) := by
    unfold unwrap
    fun_prop
  refine ⟨hm, ?_⟩
  rw [← (wrap_map hp).map_eq, Measure.map_map hm (wrap_map hp).measurable,
    Measure.map_congr (show unwrap L ∘ wrap L =ᵐ[cellMeasure p] id from unwrap_wrap hp),
    Measure.map_id]

section Transfer
variable [hL : Fact (0 < L)] (hp : p.region = cell L n)

def rescale (f : Periodic.Space L n) : Lp ℂ 2 (Periodic.vol L n) :=
  ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).toLp f

include hp in
theorem pull_exists (u : Space p) :
    ∃ f : Periodic.Space L n, Lp.compMeasurePreserving (wrap L) (wrap_map hp) (rescale f) = u := by
  let v := Lp.compMeasurePreserving (unwrap L) (unwrap_map hp) u
  have hv : MemLp v 2 (haar L n) := by
    have h := (Lp.memLp v).smul_measure (c := (ENNReal.ofReal (L^n))⁻¹)
      (ENNReal.inv_ne_top.mpr (by have := hL.out; positivity))
    have he : (ENNReal.ofReal (L^n))⁻¹ • Periodic.vol L n = haar L n := by
      rw [Periodic.vol, smul_smul, ENNReal.inv_mul_cancel (by have := hL.out; positivity) ENNReal.ofReal_ne_top, one_smul]
    rw [he] at h
    exact h
  let f := hv.toLp v
  have hf : rescale f = v := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    exact Measure.ae_smul_measure hv.coeFn_toLp _
  refine ⟨f, ?_⟩
  rw [hf]
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving v (wrap_map hp)).trans ?_
  refine ((wrap_map hp).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving u (unwrap_map hp))).trans ?_
  filter_upwards [unwrap_wrap hp] with x hx
  simp [hx]

def pull (hp : p.region = cell L n) (f : Periodic.Space L n) : Space p :=
  Lp.compMeasurePreserving (wrap L) (wrap_map hp) (rescale f)

theorem pull_inner (hp : p.region = cell L n) (f g : Periodic.Space L n) :
    inner ℂ (pull hp f) (pull hp g) = ((L^n : ℝ) : ℂ) * inner ℂ f g := by
  let A := Lp.compMeasurePreservingₗᵢ ℂ (wrap L) (wrap_map hp) (p := 2) (E := ℂ)
  change inner ℂ (A (rescale f)) (A (rescale g)) = _
  rw [LinearIsometry.inner_map_map, L2.inner_def, L2.inner_def]
  have he (u : Periodic.Space L n) : (rescale u : Torus L n → ℂ) =ᵐ[Periodic.vol L n] u :=
    MemLp.coeFn_toLp _
  refine (integral_congr_ae (show (fun x => inner ℂ (rescale f x) (rescale g x)) =ᵐ[Periodic.vol L n]
    (fun x => inner ℂ (f x) (g x)) from ?_)).trans ?_
  · filter_upwards [he f, he g] with x hx hy; rw [hx,hy]
  rw [Periodic.vol, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hL.out.le n),
    Complex.real_smul]

theorem pull_mode (hp : p.region = cell L n) (k : Frequency n) :
    ∀ᵐ x ∂cellMeasure p, pull hp (modeL2 L n k) x = wave L k x := by
  have h : (rescale (modeL2 L n k) : Torus L n → ℂ) =ᵐ[Periodic.vol L n] mode L n k := by
    refine (MemLp.coeFn_toLp _).trans ?_
    exact Measure.ae_smul_measure (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (haar L n) (mode L n k)) (ENNReal.ofReal (L^n))
  refine (Lp.coeFn_compMeasurePreserving _ (wrap_map hp)).trans ?_
  refine ((wrap_map hp).quasiMeasurePreserving.ae_eq_comp h).trans ?_
  exact ae_of_all _ fun x => Periodic.phase L n k x.ofLp

open scoped InnerProductSpace in
theorem cell_basis (hp : p.region = cell L n) :
    ∃ b : Basis p, ∃ a : ℝ, 0 < a ∧ ∀ k, ∀ᵐ x ∂cellMeasure p, b k x = a * wave L k x := by
  classical
  let a := (Real.sqrt (L^n))⁻¹
  have hpos := hL.out
  have ha : 0 < a := by unfold a; positivity
  have he : a * a * L^n = 1 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  let v := fun k => (a : ℂ) • pull hp (modeL2 L n k)
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [v, inner_smul_left, inner_smul_right, Complex.conj_ofReal, pull_inner,
      orthonormal_iff_ite.mp (orthonormal_modeL2 L n)]
    split
    · rw [mul_one, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, he, Complex.ofReal_one]
    · simp
  have ht : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨f,hf⟩ := pull_exists hp u
    change pull hp f = u at hf
    have hz (k : Frequency n) : inner ℂ (modeL2 L n k) f = 0 := by
      have hh := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (f := v) k)) hu
      rw [← hf] at hh
      simp only [v, inner_smul_left, Complex.conj_ofReal, pull_inner] at hh
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
        (Complex.ofReal_ne_zero.mpr ha.ne'))).resolve_left
        (Complex.ofReal_ne_zero.mpr (by positivity))
    have hzero : f = 0 := by
      apply (torusFourierBasis L n).repr.injective
      ext1
      funext k
      simp [HilbertBasis.repr_apply_apply, hz]
    rw [← hf, hzero]
    change pull hp 0 = 0
    apply Lp.ext
    have h0 : rescale (0 : Periodic.Space L n) = 0 := by
      apply Lp.ext
      refine (MemLp.coeFn_toLp _).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 (Periodic.vol L n)).symm
      exact Measure.ae_smul_measure (Lp.coeFn_zero ℂ 2 (haar L n)) (ENNReal.ofReal (L^n))
    simp [pull, h0]
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot ho ht, a, ha, fun k => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  filter_upwards [Lp.coeFn_smul (a : ℂ) (pull hp (modeL2 L n k)), pull_mode hp k] with x hx hy
  exact hx.trans (by simp [hy])

end Transfer

theorem embedding : Expected.embedding := by
  intro n hn L h hL hh V hc hp
  let : Fact (0 < L) := ⟨hL⟩
  let P := torus hn L h hL hh V hc hp
  have hr : P.region = cell L n := rfl
  have hb : P.bc = .periodic L := rfl
  obtain ⟨b,a,ha,hm⟩ := cell_basis hr
  have H := characterize hr hb ha hm
  exact ⟨b, H, H.domain hc measurable_cell hh (smooth_graph hr hb hL) (smooth_span hm),
    H.compact hL, fun v hv => H.eigen v hv⟩

end JointExpansions.AN19.Spectral.TorusEmbedding
