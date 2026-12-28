import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LayerEstimate
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_TESTS
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevSupport
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevCutoff

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Set Metric Filter
open scoped NNReal Topology
namespace FourVolumeAnalysis.AN17
namespace Layer
variable {m n : ℕ} {D : Opens (Domain n)} {p : Exponent}

def depth (D : Opens (Domain n)) (x : Domain n) := infDist x (D : Set (Domain n))ᶜ

lemma lip (D : Opens (Domain n)) : LipschitzWith 1 (depth D) :=
  lipschitz_infDist_pt _

lemma strip [IsFiniteMeasure (domainMeasure D)] [NeZero n] {c : Domain n} {r δ : ℝ}
    (hb : Bornology.IsBounded (D : Set (Domain n))) (hc : Convex ℝ (D : Set (Domain n)))
    (hr : 0 < r) (hi : ball c (r/2) ⊆ (D : Set (Domain n))) (hd : 0 < δ) (hd' : δ < 1/4) :
    (domainMeasure D).real {x | depth D x < δ*r} ≤
      2 * (n : ℝ) * δ * volume.real (D : Set (Domain n)) := by
  let S := {x | δ*r ≤ depth D x}
  have hs : MeasurableSet S := (isClosed_le continuous_const (lip D).continuous).measurableSet
  have he : (D : Set (Domain n))ᶜ.Nonempty :=
    Filter.nonempty_of_mem (show (D : Set (Domain n))ᶜ ∈ Bornology.cobounded _ from hb)
  have ht : 0 < 2*δ := by positivity
  have hu : 0 < 1-2*δ := by linarith
  have sub : AffineMap.homothety c (1-2*δ) '' (D : Set (Domain n)) ⊆
      S ∩ (D : Set (Domain n)) := by
    rintro _ ⟨x,hx,rfl⟩
    let z := AffineMap.homothety c (1-2*δ) x
    have hz : z = (1-2*δ) • x + (2*δ) • c := by
      simp only [z, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module
    have hmem (y : Domain n) (hy : dist z y < δ*r) : y ∈ D := by
      let a := (2*δ)⁻¹ • (y-z) + c
      have ha : a ∈ ball c (r/2) := by
        rw [mem_ball, dist_eq_norm, show a - c = _ from add_sub_cancel_right _ _,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_lt_iff₀ ht,
          ← dist_eq_norm, dist_comm]
        linarith
      have eq : y = (1-2*δ) • x + (2*δ) • a := by
        unfold a
        rw [smul_add, smul_inv_smul₀ ht.ne', hz]
        abel
      rw [eq]
      exact hc hx (hi ha) hu.le ht.le (by ring)
    exact ⟨(le_infDist he).mpr fun y hy => le_of_not_gt fun h => hy (hmem y h),
      hmem z (by rw [dist_self]; positivity)⟩
  have h := measureReal_mono (μ := volume) sub (hb.subset inter_subset_right).measure_lt_top.ne
  rw [Measure.real, Measure.addHaar_image_homothety, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hu _)] at h
  have hn : Module.finrank ℝ (Domain n) = n := by simp [Domain, P102.U4.Space]
  rw [hn] at h
  have h' := one_add_mul_le_pow (show -2 ≤ -(2*δ) by linarith) n
  rw [← sub_eq_add_neg] at h'
  have h'' := (mul_le_mul_of_nonneg_right h' ENNReal.toReal_nonneg).trans h
  rw [show {x | depth D x < δ*r} = Sᶜ by ext; simp [S], measureReal_compl hs]
  simp only [domainMeasure, Measure.real, Measure.restrict_apply hs, Measure.restrict_apply_univ]
  unfold Measure.real at h''
  linarith

lemma selectLayer {g : Domain n → ℝ} (hg : Integrable g (domainMeasure D))
    (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) :
    ∃ a : ℝ, 0 ≤ a ∧ a+t ≤ N*t ∧
      (∫ x in {x | a ≤ depth D x ∧ depth D x < a+t}, g x ∂domainMeasure D) ≤
        (∫ x, g x ∂domainMeasure D) / N := by
  let μ := domainMeasure D
  let B := fun i : ℕ => {x | depth D x < i*t}
  let I := fun i => ∫ x in B i, g x ∂μ
  let M := (∫ x, g x ∂μ) / N
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  by_contra! bad
  have step (i : ℕ) (hi : i < N) : M < I (i+1) - I i := by
    have hi' : ((i+1:ℕ):ℝ) ≤ N := by exact_mod_cast hi
    push_cast at hi'
    have e : B (i+1) \ B i = {x | i*t ≤ depth D x ∧ depth D x < i*t+t} := by
      ext; simp [B, add_mul, and_comm]
    unfold I
    rw [← setIntegral_sdiff (show MeasurableSet (B i) from measurableSet_lt (lip D).continuous.measurable measurable_const) hg.integrableOn (show B i ⊆ B (i+1) from fun x hx =>
      lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) ht.le))
      , e]
    exact bad (i*t) (by positivity) (by nlinarith)
  have h := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega : N ≠ 0))
    (fun i hi => step i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (N:ℝ)*M = ∫ x, g x ∂μ by unfold M; field_simp] at h
  exact h.not_ge (sub_le_self _ (integral_nonneg hg0) |>.trans
    (setIntegral_le_integral hg (ae_of_all _ hg0)))

lemma cutoff {a t : ℝ} (D : Opens (Domain n)) (ht : 0 < t) :
    ∃ η : Domain n → ℝ, LipschitzWith ⟨2/t, by positivity⟩ η ∧
      (∀ x, η x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, depth D x ≤ a+t/4 → η x = 0) ∧
      (∀ x, a+3*t/4 ≤ depth D x → η x = 1) := by
  let L : ℝ≥0 := ⟨2/t, by positivity⟩
  let u := fun x => 2/t * (depth D x - (a+t/4))
  have hu : LipschitzWith L u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (lip D).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [Real.dist_eq, show u x - u y = 2/t * (depth D x - depth D y) by unfold u; ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2/t)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have c (b : ℝ) : LipschitzWith L (fun _ : Domain n => b) :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [dist_self]; positivity
  refine ⟨_, by simpa only [max_self] using ((hu.max (c 0)).min (c 1)), ?_, ?_, ?_⟩
  · intro x
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  · intro x hx
    rw [max_eq_right (show u x ≤ 0 from mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr hx)), min_eq_left zero_le_one]
  · intro x hx
    apply min_eq_right
    apply le_max_of_le_left
    unfold u
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    linarith

lemma test (hb : Bornology.IsBounded (D : Set (Domain n))) (hp : 1 < p.real)
    (w : W1p D m p) (A : Gradient m n) (T : Domain n →L[ℝ] State m) (b : State m)
    (hT : ∀ i j, T (P102.U4.coordinateVector n j) i = A (i,j))
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    (Integrable (fun x => ‖value D m p w x - (T x + b)‖ ^ p.real) (domainMeasure D)) ∧
    ∃ φ : W1pZero D m p, ∀ᵐ x ∂domainMeasure D,
      let Z := A + gradient D m p φ.val x
      let G := gradient D m p w x
      let v := value D m p w x - (T x + b)
      (depth D x < a → Z = A) ∧ (a+t ≤ depth D x → Z = G) ∧
      ∀ ij, ‖Z ij‖ ≤ 4 * max ‖A‖ (max ‖G‖ (t⁻¹ * ‖v‖)) := by
  obtain ⟨u,hu⟩ := SobolevCutoff.compact_lipschitz D p hp (fun x => T x + b)
    ‖T‖₊ (LipschitzWith.of_dist_le_mul (fun x y => by
      rw [dist_add_right]; exact T.lipschitzWith.dist_le_mul x y)).lipschitzOnWith
    _ hb.isCompact_closure (fun x hx h => (h (subset_closure hx)).elim)
  have hv : (fun x => value D m p (w-u) x) =ᵐ[domainMeasure D]
      fun x => value D m p w x - (T x + b) := by
    rw [map_sub]
    filter_upwards [hu, Lp.coeFn_sub (value D m p w) (value D m p u)] with x hx he
    rw [he, Pi.sub_apply, hx.2.2.1]
  constructor
  · have h := (Lp.memLp (value D m p (w-u))).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    rw [Exponent.toReal] at h
    exact h.congr (hv.mono fun x hx => congrArg (fun y => ‖y‖ ^ p.real) hx)
  obtain ⟨η,hη,h01,h0,h1⟩ := cutoff (a := a) D ht
  obtain ⟨ψ,hψ⟩ := SobolevCutoff.multiplier D p hp η _ hη.lipschitzOnWith 1
    (fun x _ => by rw [Real.norm_of_nonneg (h01 x).1]; exact (h01 x).2) (w-u)
  let K := {x | a+t/4 ≤ depth D x}
  have hk : K ⊆ (D : Set (Domain n)) := by
    intro x hx
    by_contra h
    have hh : depth D x ≤ dist x x := infDist_le_dist_of_mem h
    rw [dist_self] at hh
    change a+t/4 ≤ depth D x at hx
    linarith
  have hzero := Sobolev.mem_zero_of_compact_support D p ψ (K := K)
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le continuous_const (lip D).continuous, hb.subset hk⟩) hk
    (by
      filter_upwards [hψ] with x hx h
      rw [hx.2.2.1, h0 x (le_of_not_ge h), zero_smul])
  refine ⟨⟨ψ,hzero⟩, ?_⟩
  rw [map_sub] at hv
  simp only [map_sub] at hψ
  filter_upwards [hψ,hu,hv,Lp.coeFn_sub (gradient D m p w) (gradient D m p u)]
    with x h hux he hg
  let G := gradient D m p w x
  let v := value D m p w x - (T x + b)
  let Z := A + gradient D m p ψ x
  have eq (i j) : Z (i,j) = (1-η x)*A (i,j) + η x * G (i,j) +
      v i * fderiv ℝ η x (P102.U4.coordinateVector n j) := by
    have e := hux.2.2.2 i j
    rw [(T.hasFDerivAt.add_const b).fderiv, hT] at e
    simp only [Z, PiLp.add_apply, h.2.2.2 i j, hg, Pi.sub_apply, PiLp.sub_apply, e, he, G, v]
    ring
  have flat (s : ℝ) (hs : η =ᶠ[𝓝 x] fun _ => s) : fderiv ℝ η x = 0 := by
    rw [hs.fderiv_eq]; simp
  refine ⟨fun hx => ?_, fun hx => ?_, ?_⟩
  · have e : η =ᶠ[𝓝 x] fun _ => 0 :=
      ((lip D).continuous.continuousAt.eventually (gt_mem_nhds hx)).mono
        fun y hy => h0 y (by change depth D y < a at hy; linarith)
    apply PiLp.ext
    rintro ⟨i,j⟩
    change Z (i,j) = _
    simp [eq, e.eq_of_nhds, flat 0 e]
  · have e : η =ᶠ[𝓝 x] fun _ => 1 :=
      ((lip D).continuous.continuousAt.eventually
        (lt_mem_nhds (show a+3*t/4 < depth D x by linarith))).mono fun y hy => h1 y (le_of_lt hy)
    apply PiLp.ext
    rintro ⟨i,j⟩
    change Z (i,j) = G (i,j)
    simp [eq, e.eq_of_nhds, flat 1 e]
  · rintro ⟨i,j⟩
    change ‖Z (i,j)‖ ≤ _
    rw [eq]
    let R := max ‖A‖ (max ‖G‖ (t⁻¹ * ‖v‖))
    have hA : ‖A (i,j)‖ ≤ R := (PiLp.norm_apply_le _ _).trans (le_max_left _ _)
    have hG : ‖G (i,j)‖ ≤ R := (PiLp.norm_apply_le _ _).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    have hvR : t⁻¹ * ‖v‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hd := (fderiv ℝ η x).le_opNorm (P102.U4.coordinateVector n j)
    rw [show ‖P102.U4.coordinateVector n j‖ = 1 by simp [P102.U4.coordinateVector], mul_one] at hd
    have hd' : ‖fderiv ℝ η x (P102.U4.coordinateVector n j)‖ ≤ 2/t := hd.trans h.2.1
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (h01 x).1,
      Real.norm_of_nonneg (sub_nonneg.mpr (h01 x).2)]
    change _ ≤ 4 * R
    have hv' := mul_le_mul (PiLp.norm_apply_le v i) hd' (norm_nonneg _) (norm_nonneg _)
    rw [div_eq_mul_inv] at hv'
    nlinarith [(h01 x).1, (h01 x).2, norm_nonneg (A (i,j)), norm_nonneg (G (i,j))]

def factor (m n : ℕ) (p : Exponent) (C : ℝ) : ℝ :=
  (1 + |C|) * (1 + (Real.sqrt ((m:ℝ)*n) * 4) ^ p.real)

lemma factor_pos (m n : ℕ) (p : Exponent) (C : ℝ) : 0 < factor m n p C := by
  unfold factor
  positivity

lemma cost {C : ℝ} {f : Gradient m n → ℝ}
    (hf : ∀ Z, f Z ≤ C * (1 + ‖Z‖ ^ p.real)) (Z A G : Gradient m n)
    (v : State m) {t : ℝ} (ht : 0 < t)
    (hz : ∀ ij, ‖Z ij‖ ≤ 4 * max ‖A‖ (max ‖G‖ (t⁻¹ * ‖v‖))) :
    f Z ≤ factor m n p C * ((1 + ‖A‖ ^ p.real) + (1 + ‖G‖ ^ p.real) +
      t⁻¹ ^ p.real * ‖v‖ ^ p.real) := by
  let R := max ‖A‖ (max ‖G‖ (t⁻¹ * ‖v‖))
  let B := Real.sqrt ((m:ℝ)*n) * 4
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
  have hn : ‖Z‖ ≤ B * R := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun ij _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hz ij) 2)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (show 0 ≤ 4 * R by positivity)]
    unfold B R
    exact le_of_eq (by ring)
  let S := (1 + ‖A‖ ^ p.real) + (1 + ‖G‖ ^ p.real) + t⁻¹ ^ p.real * ‖v‖ ^ p.real
  have hS : 1 ≤ S := by unfold S; linarith [show 0 ≤ ‖A‖ ^ p.real by positivity,
    show 0 ≤ ‖G‖ ^ p.real by positivity, show 0 ≤ t⁻¹ ^ p.real * ‖v‖ ^ p.real by positivity]
  have hr : R ^ p.real ≤ S := by
    unfold R S
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    have h1 := Real.rpow_nonneg (norm_nonneg A) p.real
    have h2 := Real.rpow_nonneg (norm_nonneg G) p.real
    have h3 := Real.rpow_nonneg (show 0 ≤ t⁻¹ * ‖v‖ by positivity) p.real
    simp only [max_def]
    split_ifs <;> linarith
  have he := Real.rpow_le_rpow (norm_nonneg _) hn p.pos.le
  rw [Real.mul_rpow (by unfold B; positivity) hR] at he
  refine (hf Z).trans ((mul_le_mul_of_nonneg_right
    (show C ≤ 1 + |C| by linarith [le_abs_self C]) (by positivity)).trans ?_)
  change _ ≤ ((1+|C|)*(1+B^p.real))*S
  rw [mul_assoc, add_mul 1 (B ^ p.real), one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hS (he.trans
    (mul_le_mul_of_nonneg_left hr (by unfold B; positivity)))) (by positivity)

lemma combine {F E B L H W V N δ d k A q : ℝ} (hv : 0 < V) (hN : 0 < N)
    (hd : 0 ≤ d) (hk : 0 < k) (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hδ : 0 < δ) (hw : 0 ≤ W) (hh : 0 ≤ H)
    (hb : B ≤ d*δ*V) (hl : L ≤ H/N)
    (h : F ≤ (E + k * (B*A + L + q*W)) / V) :
    F ≤ E/V + k*(1+d)*(δ*A + H/V/N + q*(W/V)) := by
  have h1 := mul_le_mul_of_nonneg_right hb ha
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add h1 hl) (q*W)) hk.le
  apply h.trans
  refine (div_le_div_of_nonneg_right (add_le_add_right h2 E) hv.le).trans ?_
  have h3 : 0 ≤ k*δ*A + k*d*(H/V/N) + k*d*q*(W/V) := by positivity
  convert le_add_of_nonneg_right (a := (E+k*(d*δ*V*A+H/N+q*W))/V) h3 using 1
  field_simp
  ring

end Layer
open Layer

set_option maxHeartbeats 1200000 in
theorem layer_estimate : LayerSpecs.layer_estimate := by
  intro m n _ _ p hp C
  let k := factor m n p C
  have hk : 0 < k := factor_pos _ _ _ _
  refine ⟨k * (1 + 2*(n:ℝ)), by positivity, ?_⟩
  intro f hf hqc hC D c r hr hb hc hi w A T b hT δ hd hd' N hN
  let μ := domainMeasure D
  let V := volume.real (D : Set (Domain n))
  let : IsFiniteMeasure (domainMeasure D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hne : (D : Set (Domain n)).Nonempty := ⟨c, hi (mem_ball_self (by positivity))⟩
  have hv : 0 < V := ENNReal.toReal_pos (D.isOpen.measure_pos volume hne).ne'
    hb.measure_lt_top.ne
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let t := δ*r/N
  have ht : 0 < t := by unfold t; positivity
  let G := fun x => gradient D m p w x
  let g := fun x => 1 + ‖G x‖ ^ p.real
  have hg : Integrable g μ := by
    have h := (Lp.memLp (gradient D m p w)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    rw [Exponent.toReal] at h
    exact (integrable_const _).add h
  have hg0 : ∀ x, 0 ≤ g x := fun x => by unfold g; positivity
  obtain ⟨a,ha,hat,hl⟩ := selectLayer hg hg0 ht hN
  rw [show (N:ℝ)*t = δ*r by unfold t; field_simp] at hat
  obtain ⟨hw,φ,hφ⟩ := test hb hp w A T b hT ha ht
  have hab : ∀ Z, |f Z| ≤ C * (1 + ‖Z‖ ^ p.real) := fun Z => by
    rw [abs_of_nonneg (hC Z).1]; exact (hC Z).2
  obtain ⟨hz,hq⟩ := (quasiconvex_iff_zero_tests hp hf.upperSemicontinuous hab).mp
    hqc D hne hb A φ
  have he : Integrable (fun x => f (G x)) μ := by
    apply (hg.const_mul C).mono
      (hf.measurable.comp_aemeasurable (Lp.aestronglyMeasurable (gradient D m p w)).aemeasurable).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hab _).trans (le_abs_self _)
  let S := {x | depth D x < δ*r}
  let L := {x | a ≤ depth D x ∧ depth D x < a+t}
  let B := 1 + ‖A‖ ^ p.real
  let W := fun x => ‖value D m p w x - (T x + b)‖ ^ p.real
  let q := t⁻¹ ^ p.real
  have hs : MeasurableSet S := measurableSet_lt (lip D).continuous.measurable measurable_const
  have hm : MeasurableSet L := (measurableSet_le measurable_const (lip D).continuous.measurable).inter
    (measurableSet_lt (lip D).continuous.measurable measurable_const)
  have hB : 0 ≤ B := by unfold B; positivity
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hW : ∀ x, 0 ≤ W x := fun x => by unfold W; positivity
  have hsi : Integrable (S.indicator (fun _ => B)) μ := (integrable_const _).indicator hs
  have hli := hg.indicator hm
  have hwi : Integrable (fun x => q * W x) μ := hw.const_mul q
  have bound : (∫ x, f (A + gradient D m p φ.val x) ∂μ) ≤
      (∫ x, f (G x) ∂μ) + k * (μ.real S * B + (∫ x in L, g x ∂μ) +
        q * (∫ x, W x ∂μ)) := by
    have h := integral_mono_ae hz (he.add (((hsi.add hli).add hwi).const_mul k))
    simp only [Pi.add_apply] at h
    have hpoint : ∀ᵐ x ∂μ, f (A + gradient D m p φ.val x) ≤ f (G x) +
        k * (S.indicator (fun _ => B) x + L.indicator g x + q * W x) := by
      filter_upwards [hφ] with x hx
      have hxw := mul_nonneg hq0 (hW x)
      by_cases hinner : a+t ≤ depth D x
      · rw [hx.2.1 hinner]
        exact le_add_of_nonneg_right (mul_nonneg hk.le (add_nonneg (add_nonneg
          (indicator_nonneg (fun _ _ => hB) _) (indicator_nonneg (fun y _ => hg0 y) _)) hxw))
      have hlt := lt_of_not_ge hinner
      rw [indicator_of_mem (show x ∈ S from hlt.trans_le hat)]
      by_cases ho : depth D x < a
      · rw [hx.1 ho, indicator_of_notMem (show x ∉ L from fun h => ho.not_ge h.1)]
        have hc' : C ≤ k := by
          unfold k factor
          exact (show C ≤ 1 + |C| by linarith [le_abs_self C]).trans
            (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
        exact (hC A).2.trans ((mul_le_mul_of_nonneg_right hc' hB).trans
          (le_add_of_nonneg_of_le (hC _).1 (mul_le_mul_of_nonneg_left (by linarith) hk.le)))
      rw [indicator_of_mem (show x ∈ L from ⟨le_of_not_gt ho,hlt⟩)]
      exact le_add_of_nonneg_of_le (hC _).1 (cost (p := p) (C := C) (fun Z => (hC Z).2)
        _ A (G x) (value D m p w x - (T x + b)) ht hx.2.2)
    specialize h hpoint
    erw [integral_add he (((hsi.add hli).add hwi).const_mul k), integral_const_mul,
      integral_add (hsi.add hli) hwi, integral_add hsi hli, integral_indicator hs,
      integral_indicator hm, setIntegral_const, smul_eq_mul, integral_const_mul] at h
    exact h
  dsimp only
  rw [show (N:ℝ)/(δ*r) = t⁻¹ by unfold t; rw [inv_div]]
  exact combine hv hn (by positivity) hk hB hq0 hd (integral_nonneg hW)
    (integral_nonneg hg0) (strip hb hc hr hi hd hd') hl
    (hq.trans (div_le_div_of_nonneg_right bound hv.le))

end FourVolumeAnalysis.AN17
