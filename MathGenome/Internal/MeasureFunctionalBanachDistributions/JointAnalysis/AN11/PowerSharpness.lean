import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PowerSharpness
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.P102.U4.MeyersSerrin
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionConvolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open MeasureTheory TopologicalSpace Filter Metric P102.U4 Set
open scoped ENNReal Topology ContDiff Distributions
namespace JointAnalysis.AN11
variable {d m : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Opens (Space d)}

private lemma sum_apply (f : ℕ → TestSpace 𝕜 Ω) (n : ℕ) (x : Space d) :
    (∑ i ∈ Finset.range n, f i) x = ∑ i ∈ Finset.range n, f i x := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]

private lemma layers (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    (z : Space d) (R : ℝ) (hR : 0 < R) (hΩ : ball z R ⊆ Ω) :
    ∃ f : ℕ → TestSpace 𝕜 Ω,
      (∀ i, tsupport (f i) ⊆ closedBall z (R/2)) ∧
      (∀ i x, x ∈ ball z ((R/4) / 2^i) → f i x = 1) ∧
      ∀ l : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧ ∀ i x,
        ‖testPartialWord Ω l (f i) x‖ ≤ C * ((2:ℝ)^i)^l.length ∧
        (x ∉ ball z (R / 2^i) → testPartialWord Ω l (f i) x = 0) := by
  let b : ContDiffBump (0 : Space d) := ⟨R/4, R/2, by linarith, by linarith⟩
  let U : Opens (Space d) := ⟨ball 0 R, isOpen_ball⟩
  have hs : tsupport (fun x => b x • (1:𝕜)) ⊆ closedBall 0 (R/2) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    rw [← show b.rOut = R/2 from rfl, ← b.tsupport_eq]
    apply subset_tsupport
    exact fun e => hx (by simp [e])
  let g : TestSpace 𝕜 U := ⟨fun x => b x • (1:𝕜), b.contDiff.smul contDiff_const,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (closedBall_subset_ball (by linarith))⟩
  let T (i : ℕ) (x : Space d) := (2:ℝ)^i • (-z + x)
  have ht (i : ℕ) (x : Space d) : dist (T i x) 0 = 2^i * dist x z := by
    simp [T, dist_eq_norm, norm_smul, neg_add_eq_sub]
  have hsub (i : ℕ) : tsupport (fun x => g (T i x)) ⊆ closedBall z (R/2) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    have h := mem_closedBall.mp (hs (subset_tsupport _ (show g (T i x) ≠ 0 from hx)))
    rw [ht] at h
    exact mem_closedBall.mpr ((le_mul_of_one_le_left dist_nonneg
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans h)
  let f (i : ℕ) : TestSpace 𝕜 Ω := ⟨fun x => g (T i x),
    g.contDiff.comp (by unfold T; fun_prop),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hsub i),
    (hsub i).trans ((closedBall_subset_ball (by linarith : R/2 < R)).trans hΩ)⟩
  refine ⟨f, hsub, ?_, ?_⟩
  · intro i x hx
    have h : T i x ∈ closedBall 0 b.rIn := by
      rw [mem_closedBall, ht, mul_comm]
      exact ((lt_div_iff₀ (by positivity : (0:ℝ) < 2^i)).mp (mem_ball.mp hx)).le
    change b (T i x) • (1 : 𝕜) = 1
    rw [b.one_of_mem_closedBall h, one_smul]
  intro l
  let w := testPartialWord U l g
  obtain ⟨C,hC⟩ := w.continuous.bounded_above_of_compact_support w.hasCompactSupport
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun i x => ?_⟩
  have he : testPartialWord Ω l (f i) x = ((2:ℝ)^i)^l.length • w (T i x) := by
    rw [testPartialWord_coe]
    change partialWord (fun y => (fun t => g ((2:ℝ)^i • t)) (-z + y)) l x = _
    rw [partialWord_const_add (f := fun t => g ((2:ℝ)^i • t)) (g.contDiff.comp (contDiff_id.const_smul _)),
      partialWord_dilate g.contDiff]
    simp only [w, testPartialWord_coe, T]
  rw [he]
  constructor
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
  · intro hx
    have hz : w (T i x) = 0 := by
      by_contra hn
      have h := mem_ball.mp (show T i x ∈ ball 0 R from
        w.tsupport_subset (subset_tsupport _ hn))
      rw [ht, mul_comm] at h
      exact hx (mem_ball.mpr ((lt_div_iff₀ (by positivity)).mpr h))
    rw [hz, smul_zero]

private lemma ball_vol (z : Space d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball z r) = r^d * volume.real (ball (0 : Space d) 1) := by
  simp [measureReal_def, Measure.addHaar_ball_of_pos volume z hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d), Space]

private lemma geometric_bound (w : ℕ → 𝕜) (S : ℕ → Prop) [DecidablePred S]
    {C q p : ℝ} (hC : 0 ≤ C) (hq : 2 ≤ q) (hp : 0 < p)
    (hw : ∀ i, ‖w i‖ ≤ C * q^i ∧ (¬ S i → w i = 0)) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, w i‖ ^ p ≤
      ∑ i ∈ Finset.range n, if S i then (2*C*q^i)^p else 0 := by
  have hq0 : 0 < q := by linarith
  suffices ‖∑ i ∈ Finset.range n, w i‖ ≤ C * q^n ∧
      ‖∑ i ∈ Finset.range n, w i‖ ^ p ≤
      ∑ i ∈ Finset.range n, if S i then (2*C*q^i)^p else 0 from this.2
  induction n with
  | zero => simp [hC, Real.zero_rpow hp.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := (norm_add_le _ _).trans (add_le_add ih.1 (hw n).1)
    rw [show C*q^n + C*q^n = 2*C*q^n by ring] at h
    constructor
    · refine h.trans ?_
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ C*q^n by positivity)]
    · split
      · exact (Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans
          (le_add_of_nonneg_left ((Real.rpow_nonneg (norm_nonneg _) _).trans ih.2))
      · rename_i hn
        simpa [(hw n).2 hn] using ih.2

private lemma coordinate_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (hm : 1 ≤ m) (hmp : m * p.toReal = (d : ℝ)) (z : Space d) {R : ℝ} (hR : 0 < R)
    (w : ℕ → Space d → 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i x, ‖w i x‖ ≤ C * ((2:ℝ)^i)^m ∧ (x ∉ ball z (R/2^i) → w i x = 0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (v : DomainLp 𝕜 Ω p),
      (v : Space d → 𝕜) =ᵐ[volume.restrict (Ω : Set (Space d))]
        (fun x => ∑ i ∈ Finset.range n, w i x) →
      ‖v‖ ≤ K * (n:ℝ)^p.toReal⁻¹ := by
  classical
  let q := (2:ℝ)^m
  have hq : 2 ≤ q := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
  have hq0 : 0 < q := by linarith
  let B := R^d * volume.real (ball (0 : Space d) 1) * (2*C)^p.toReal
  have hB : 0 ≤ B := by unfold B; positivity
  let G (i : ℕ) := (ball z (R / 2^i)).indicator
    (fun _ => (2*C*q^i)^p.toReal)
  have hi (i) : Integrable (G i) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (measure_ball_lt_top.ne))
  have he (i) : ∫ x, G i x = B := by
    unfold G B
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
      ball_vol z (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    have hpow : (q^i)^p.toReal = ((2:ℝ)^i)^d := by
      rw [show q^i = ((2:ℝ)^i)^m by unfold q; rw [← pow_mul, ← pow_mul, Nat.mul_comm],
        ← Real.rpow_natCast_mul (by positivity), hmp, Real.rpow_natCast]
    rw [hpow, div_pow]
    field_simp
  refine ⟨B^p.toReal⁻¹, by positivity, fun n v hv => ?_⟩
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hpt : p ≠ ⊤ := fun h => by simp [h] at hp
  have hG := integrable_finsetSum (Finset.range n) (f := G) (fun i _ => hi i)
  have hb : (∫ x in (Ω : Set (Space d)), ‖v x‖^p.toReal) ≤ B * n := by
    calc
      _ ≤ ∫ x in (Ω : Set (Space d)), ∑ i ∈ Finset.range n, G i x := by
        apply integral_mono_ae ((Lp.memLp v).integrable_norm_rpow hp0 hpt) hG.restrict
        filter_upwards [hv] with x hx
        rw [hx]
        simp only [G, Set.indicator]
        apply geometric_bound (fun i => w i x) (fun i => x ∈ ball z (R / 2^i)) hC hq hp
        intro i
        simpa only [q, ← pow_mul, Nat.mul_comm m i] using hw i x
      _ ≤ ∫ x, ∑ i ∈ Finset.range n, G i x := by
        refine integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun x => ?_) hG
        exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => hi i)]
        simp [he, mul_comm]
  rw [Lp.norm_def, (Lp.memLp v).eLpNorm_eq_integral_rpow_norm hp0 hpt,
    ENNReal.toReal_ofReal (by positivity), ← Real.mul_rpow hB (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hb (by positivity)

private lemma raw_sequence {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (hm : 1 ≤ m) (hmp : m * p.toReal = (d : ℝ)) (𝕜 : Type) [RCLike 𝕜]
    (Ω : Opens (Space d)) (z : Space d) {R : ℝ} (hR : 0 < R) (hΩ : ball z R ⊆ Ω) :
    ∃ K : ℝ, 0 < K ∧ ∃ f : ℕ → TestSpace 𝕜 Ω, ∀ n,
      tsupport (f n) ⊆ ball z R ∧
      (∀ x ∈ ball z ((R/4) / 2^n), f n x = (n:𝕜)) ∧
      ∃ u : Sobolev 𝕜 Ω m p, sobolevUnderlying u = testToDomainLp Ω p (f n) ∧
        ‖u‖ ≤ K * (n:ℝ)^p.toReal⁻¹ := by
  classical
  obtain ⟨f, hs, hone, hd⟩ := layers 𝕜 Ω z R hR hΩ
  let F (n : ℕ) := ∑ i ∈ Finset.range n, f i
  choose u hu using fun n => sobolev_test_inclusion Ω m p (F n)
  have estimates (α : SobolevIndex d m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      ‖sobolevDerivative (u n) α‖ ≤ K * (n:ℝ)^p.toReal⁻¹ := by
    let l := α.val.sort (· ≤ ·)
    have hl : l.length ≤ m := by simpa [l] using α.property
    obtain ⟨C, hC, hw⟩ := hd l
    obtain ⟨K,hK,hv⟩ := coordinate_bound (Ω := Ω) hp hm hmp z hR
      (fun i => ⇑(testPartialWord Ω l (f i))) hC (fun i x =>
        ⟨(hw i x).1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hl) hC), (hw i x).2⟩)
    refine ⟨K,hK,fun n => hv n _ ?_⟩
    refine (test_representsSobolevOn (F n) (u n) (hu n) α).trans (ae_of_all _ fun x => ?_)
    change partialWord (F n) l x = _
    rw [← testPartialWord_coe, show F n = _ from rfl, map_sum, sum_apply]
  choose K hK he using estimates
  refine ⟨1 + ∑ α, K α, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun α _ => hK α), F, fun n => ⟨?_, ?_, u n, hu n, ?_⟩⟩
  · refine Subset.trans (b := closedBall z (R/2)) (closure_minimal ?_ isClosed_closedBall)
      (closedBall_subset_ball (by linarith))
    intro x hx
    by_contra hn
    apply hx
    unfold F
    rw [sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      by_contra h
      exact hn (hs i (subset_tsupport _ h))
  · intro x hx
    unfold F
    rw [sum_apply]
    have h (i) (hi : i ∈ Finset.range n) : f i x = 1 :=
      hone i x (ball_subset_ball (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le)) hx)
    rw [Finset.sum_congr rfl h]
    simp
  · rw [sobolev_norm]
    refine (Finset.sum_le_sum fun α _ => he α n).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

private lemma growth (d : ℕ) {D b V : ℝ} (hD : 0 < D) (hb : 1 < b) (hV : 0 < V) :
    Tendsto (fun n : ℕ => V / ((2:ℝ)^n)^d * Real.exp (D * (n:ℝ)^b)) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => D * (n:ℝ)^(b-1)) atTop atTop :=
    Tendsto.const_mul_atTop hD ((tendsto_rpow_atTop (by linarith : 0 < b-1)).comp
      tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' _ ?_ (Tendsto.const_mul_atTop hV
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  filter_upwards [ht.eventually (eventually_ge_atTop (1 + d * Real.log 2)),
    eventually_gt_atTop 0] with n hn hn0
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have h : (n:ℝ) + d * (n * Real.log 2) ≤ D * (n:ℝ)^b := by
    have h' := mul_le_mul_of_nonneg_right hn hn'.le
    rw [Real.rpow_sub hn', Real.rpow_one] at h'
    field_simp at h'
    linarith
  change V * Real.exp (n:ℝ) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hV.le
  have e := Real.exp_le_exp.mpr h
  rwa [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num)] at e

private lemma blowup (z : Space d) {R K p a c : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hp : 1 < p) (ha : p / (p-1) < a) (hc : 0 < c)
    (φ : ℕ → TestSpace 𝕜 Ω)
    (hφ : ∀ n, ∀ x ∈ ball z ((R/4)/2^n), ‖φ n x‖ = (K * (n:ℝ)^p⁻¹)⁻¹ * n) :
    Tendsto (fun n => ∫ x in ball z R, Real.exp (c * ‖φ n x‖ ^ a)) atTop atTop := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have ha0 : 0 < a := lt_trans (by positivity) ha
  have hb : 1 < (1-p⁻¹)*a := by
    rw [show 1-p⁻¹ = (p-1)/p by field_simp, div_mul_eq_mul_div, lt_div_iff₀ hp0]
    linarith [(div_lt_iff₀ hp1).mp ha]
  have hV : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine tendsto_atTop_mono' _ ?_ (growth d
    (by positivity : 0 < c * (K⁻¹)^a) hb (mul_pos (pow_pos (by positivity : 0 < R/4) d) hV))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let A := ball z ((R/4)/2^n)
  have hsub : A ⊆ ball z R := ball_subset_ball
    ((div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans (by linarith))
  have hcont : Continuous (fun x => Real.exp (c * ‖φ n x‖ ^ a)) :=
    (continuous_const.mul ((φ n).continuous.norm.rpow_const (fun _ => Or.inr ha0.le))).rexp
  have hi : IntegrableOn (fun x => Real.exp (c * ‖φ n x‖ ^ a)) (ball z R) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall z R)).mono_set
      ball_subset_closedBall
  refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (ae_of_all _ hsub))
  let L := Real.exp (c * K⁻¹ ^ a * (n:ℝ) ^ ((1-p⁻¹)*a))
  have he : ∫ x in A, Real.exp (c * ‖φ n x‖ ^ a) = ∫ _ in A, L := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [hφ n x hx]
    unfold L
    rw [Real.rpow_mul hn'.le, Real.rpow_sub hn', Real.rpow_one, mul_assoc,
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    rw [mul_inv_rev, div_eq_mul_inv]
    ring
  rw [he, setIntegral_const, smul_eq_mul]
  unfold A L
  rw [ball_vol z (by positivity), div_pow (R/4) ((2:ℝ)^n) d]
  exact le_of_eq (by ring)

/-- Dyadic cutoffs give a smooth discrete logarithm. Its first n layers have
height n on the core and Sobolev norm at most K n^(1/p). -/
theorem powerSharpness : Expected.PowerSharpness := by
  intro d m hm hmd 𝕜 inst Ω z R hR hΩ p hp he
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hd : (m:ℝ) < d := by exact_mod_cast hmd
  have hp' : p.toReal = (d:ℝ)/m := by
    rw [he, ENNReal.toReal_ofReal (by positivity)]
  have hp1 : 1 < p.toReal := by rw [hp', lt_div_iff₀ hm0]; simpa using hd
  have hmp : (m:ℝ) * p.toReal = d := by rw [hp']; field_simp
  obtain ⟨K,hK,f,hf⟩ := raw_sequence (zero_lt_one.trans hp1) hm hmp 𝕜 Ω z hR hΩ
  let t (n : ℕ) : 𝕜 := ((K * (n:ℝ)^p.toReal⁻¹)⁻¹ : ℝ)
  have ht (n : ℕ) : ‖t n‖ = (K * (n:ℝ)^p.toReal⁻¹)⁻¹ := by
    unfold t
    rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  refine ⟨fun n => t n • f n, fun n => ?_, fun a c ha hc => ?_⟩
  · obtain ⟨hs,_,u,hu,hn⟩ := hf n
    refine ⟨(tsupport_smul_subset_right (fun _ => t n) (f n)).trans hs,
      t n • u, ?_, ?_⟩
    · change sobolevUnderlyingCLM Ω m p (t n • u) = _
      rw [map_smul, map_smul]
      exact congrArg (fun v => t n • v) hu
    · rw [norm_smul, ht]
      refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
      exact inv_mul_le_one_of_le₀ le_rfl (by positivity)
  · apply blowup z hR hK hp1 ha hc
    intro n x hx
    change ‖t n • f n x‖ = _
    rw [(hf n).2.1 x hx, norm_smul, ht, RCLike.norm_natCast]

end JointAnalysis.AN11
