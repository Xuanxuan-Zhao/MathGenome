import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_CAMPANATO
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_RELATIVE_DIFFERENTIATION
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Metric Set Filter
open scoped NNReal MeasureTheory Topology
namespace A056.Campanato
variable {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] in
lemma tail {a δ K : ℝ} (ha : 0 < a) (hd : 0 < δ) (hk : 0 ≤ K)
    (f : ℝ → F)
    (h : ∀ r, 0 < r → r < δ → ∀ s, r/2 ≤ s → s ≤ r →
      dist (f s) (f r) ≤ K * r ^ a) :
    Tendsto f (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) f)) ∧
    ∀ r, 0 < r → r < δ → dist (limUnder (𝓝[>] 0) f) (f r) ≤
      K / (1 - (1/2 : ℝ)^a) * r^a := by
  let q := (1/2 : ℝ)^a
  have hq : 0 < 1 - q := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha)
  let C := K / (1-q)
  have hc : 0 ≤ C := div_nonneg hk hq.le
  have eq : C * (1-q) = K := div_mul_cancel₀ _ hq.ne'
  have hkc : K ≤ C := by
    have h0 : 0 ≤ q := by unfold q; positivity
    nlinarith
  have step : ∀ n : ℕ, ∀ r : ℝ, 0 < r → r < δ → ∀ s : ℝ,
      (1/2 : ℝ)^n * r ≤ s → s ≤ r → dist (f s) (f r) ≤ C * r^a := by
    intro n
    induction n with
    | zero =>
      intro r hr _ s hs he
      simp only [pow_zero, one_mul] at hs
      rw [le_antisymm he hs, dist_self]
      positivity
    | succ n ih =>
      intro r hr hrδ s hs he
      by_cases ht : r/2 ≤ s
      · exact (h r hr hrδ s ht he).trans (mul_le_mul_of_nonneg_right hkc (by positivity))
      have hh := ih (r/2) (by positivity) (by linarith) s
        (by rw [pow_succ] at hs; linarith) (le_of_not_ge ht)
      have heq : (r/2)^a = r^a * q := by
        rw [show r/2 = r * (1/2) by ring, Real.mul_rpow hr.le (by norm_num)]
      rw [heq] at hh
      apply (dist_triangle _ (f (r/2)) _).trans
      linarith [h r hr hrδ (r/2) le_rfl (by linarith), congrArg (· * r^a) eq]
  have bound (r : ℝ) (hr : 0 < r) (hrδ : r < δ) (s : ℝ) (hs : 0 < s) (he : s ≤ r) :
      dist (f s) (f r) ≤ C * r^a := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hs hr) (show (1/2 : ℝ) < 1 by norm_num)
    exact step n r hr hrδ s ((lt_div_iff₀ hr).mp hn).le he
  have ht : Tendsto (fun r : ℝ => C * r^a) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using
      (tendsto_const_nhds (x := C)).mul
        ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).rpow_const (Or.inr ha.le))
  have cv : Cauchy (map f (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨r, ⟨hr, hrδ⟩, he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hd)).and (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
    refine ⟨f '' Ioo 0 r, image_mem_map (Ioo_mem_nhdsGT hr), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht', rfl⟩
    apply (dist_triangle_right _ _ (f r)).trans_lt
    linarith [bound r hr hrδ s hs.1 hs.2.le, bound r hr hrδ t ht'.1 ht'.2.le]
  have hv := tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp cv)
  refine ⟨hv, fun r hr hrδ => le_of_tendsto (hv.dist tendsto_const_nhds) ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs using bound r hr hrδ s hs.1 hs.2.le

def avg (v : E m → F) (x : E m) (r : ℝ) := ⨍ z in ball x r, v z

lemma avg_dist {v : E m → F} {x : E m} {r : ℝ} (hr : 0 < r)
    (hv : IntegrableOn v (ball x r)) (c : F) :
    dist (avg v x r) c ≤ ⨍ z in ball x r, ‖v z - c‖ := by
  have hp := (measure_ball_pos (volume : Measure (E m)) x hr).ne'
  have hf : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  unfold avg
  rw [dist_eq_norm]
  nth_rw 1 [← setAverage_const hp hf c]
  rw [← setAverage_sub hv (integrableOn_const hf)]
  exact norm_integral_le_integral_norm _

lemma compare {v : E m → F} {x y : E m} {r s A a : ℝ}
    (hr : 0 < r) (hs : r/2 ≤ s) (hsub : ball y s ⊆ ball x r)
    (hv : MemLp v 2 (volume.restrict (ball x r)))
    (h : (∫ z in ball x r, ‖v z - avg v x r‖ ^ 2) ≤ A * r ^ ((m : ℝ) + 2*a)) :
    dist (avg v y s) (avg v x r) ≤
      Real.sqrt (A * 2^m / (volume.real (ball (0 : E m) 1))) * r^a := by
  have hs' : 0 < s := by linarith
  have hp := measure_ball_pos (volume : Measure (E m)) y hs'
  have : IsFiniteMeasure (volume.restrict (ball x r)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball y s)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : NeZero (volume.restrict (ball y s)) := ⟨by
    intro he
    exact hp.ne' (Measure.restrict_eq_zero.mp he)⟩
  let g := fun z => ‖v z - avg v x r‖
  have h2 : IntegrableOn (fun z => g z ^ 2) (ball x r) := by
    have hh : MemLp (fun z => v z - avg v x r) (↑(2 : ℕ)) (volume.restrict (ball x r)) := by
      push_cast
      exact hv.sub (memLp_const _)
    exact hh.integrable_norm_pow (by decide)
  have hi : IntegrableOn v (ball y s) := IntegrableOn.mono_set (hv.integrable (by norm_num)) hsub
  have hg : IntegrableOn g (ball y s) := (hi.sub (integrableOn_const measure_ball_lt_top.ne)).norm
  have hj : (⨍ z in ball y s, g z)^2 ≤ ⨍ z in ball y s, g z^2 :=
    (convexOn_pow 2).map_average_le (continuousOn_pow 2) isClosed_Ici
      (Eventually.of_forall fun z => norm_nonneg _) hg (h2.mono_set hsub)
  have hl := (pow_le_pow_left₀ dist_nonneg (avg_dist hs' hi (avg v x r)) 2).trans hj
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul] at hl
  have hb := (setIntegral_mono_set h2 (Eventually.of_forall fun z => sq_nonneg (g z))
    (Eventually.of_forall fun _ => @hsub _)).trans h
  let W := volume.real (ball (0 : E m) 1)
  have hw : 0 < W := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have he : volume.real (ball y s) = s^m * W := by
    rw [Measure.real, Measure.addHaar_ball_of_pos _ _ hs', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    rfl
  rw [he] at hl
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hl.trans ((div_le_iff₀ (by positivity : 0 < s^m * W)).mpr (hb.trans ?_))
  rw [Real.rpow_add hr, Real.rpow_natCast, mul_comm (2 : ℝ) a, Real.rpow_mul hr.le, Real.rpow_two]
  calc
    _ = (A * 2^m / W) * (r^a)^2 * ((r/2)^m * W) := by rw [div_pow]; field_simp
    _ ≤ _ := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by rw [Real.sq_sqrt']; exact le_max_left _ _) (by positivity)
      · gcongr

def rep (v : E m → F) (x : E m) := limUnder (𝓝[>] 0) (avg v x)

lemma identify {v : E m → F} {S : Set (E m)} (ho : IsOpen S)
    (hv : IntegrableOn v S) : rep v =ᵐ[volume.restrict S] v := by
  filter_upwards [ae_tendsto_ball_average_norm_sub hv.locallyIntegrable,
    ae_restrict_mem (μ := volume) ho.measurableSet] with x hx hxs
  obtain ⟨δ, hd, hsub⟩ := Metric.isOpen_iff.mp ho x hxs
  have hh : Tendsto (avg v x) (𝓝[>] 0) (𝓝 (v x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hx
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr
    have hs := (ball_subset_ball hr.2.le).trans hsub
    simpa only [setAverage_eq', Measure.restrict_restrict_of_subset hs, Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left hs] using avg_dist hr.1 (hv.mono_set hs) (v x)
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, hh⟩) hh

lemma compactDisk (B : Disk m) : IsCompact (closure B.domain) :=
  (isCompact_closedBall B.center B.radius).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall

lemma innerDisk (D : Disk m) {x : E m} (hx : x ∈ D.domain) :
    ∃ B : Disk m, closure B.domain ⊆ D.domain ∧ x ∈ B.domain := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show D.domain ∈ 𝓝 x from isOpen_ball.mem_nhds hx)
  exact ⟨⟨D.dim_pos, x, r, hr⟩, closure_ball_subset_closedBall.trans hs, mem_ball_self hr⟩

lemma identifyDisk (D : Disk m) (v : E m → F)
    (hv : ∀ K : Set (E m), IsCompact K → K ⊆ D.domain → MemLp v 2 (volume.restrict K)) :
    rep v =ᵐ[D.measure] v := by
  let I := {B : Disk m // closure B.domain ⊆ D.domain}
  let U := fun B : I => B.val.domain
  obtain ⟨T, ht, he⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun _ => isOpen_ball)
  have hs : D.domain ⊆ ⋃ i ∈ T, U i := by
    rw [he]
    intro x hx
    obtain ⟨B,hB,hxB⟩ := innerDisk D hx
    exact mem_iUnion.mpr ⟨⟨B,hB⟩,hxB⟩
  apply ae_mono (Measure.restrict_mono hs (le_refl volume))
  apply (ae_restrict_biUnion_iff U ht _).mpr
  intro B _
  have : IsFiniteMeasure (volume.restrict (closure B.val.domain)) :=
    isFiniteMeasure_restrict.mpr (compactDisk B.val).measure_lt_top.ne
  exact identify isOpen_ball (IntegrableOn.mono_set
    ((hv _ (compactDisk B.val) B.property).integrable (by norm_num)) subset_closure)

lemma estimates (D B : Disk m) (hB : closure B.domain ⊆ D.domain) (v : E m → F)
    (hv : ∀ K : Set (E m), IsCompact K → K ⊆ D.domain → MemLp v 2 (volume.restrict K))
    {a A δ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (h : ∀ x ∈ B.domain, ∀ r : ℝ, 0 < r → r < δ → ball x r ⊆ D.domain →
        (∫ z in ball x r, ‖v z - avg v x r‖ ^ 2) ≤ A * r ^ ((m : ℝ) + 2*a)) :
    ∃ C L t : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ 0 < t ∧
      (∀ x ∈ B.domain, ∀ r : ℝ, 0 < r → r < t →
        dist (rep v x) (avg v x r) ≤ C * r^a) ∧
      ∀ x ∈ B.domain, ∀ y ∈ B.domain, dist x y < t →
        dist (rep v x) (rep v y) ≤ L * dist x y ^ a := by
  obtain ⟨ε, he, hs⟩ := (compactDisk B).exists_cthickening_subset_open
    (show IsOpen D.domain from isOpen_ball) hB
  let b := min δ ε
  have hb : 0 < b := lt_min hd he
  let K := Real.sqrt (A * 2^m / volume.real (ball (0 : E m) 1))
  have hk : 0 ≤ K := Real.sqrt_nonneg _
  have nested (x) (hx : x ∈ B.domain) (r : ℝ) (hr : 0 < r) (hrb : r < b)
      (y) (s : ℝ) (hsr : r/2 ≤ s) (hsub : ball y s ⊆ ball x r) :
      dist (avg v y s) (avg v x r) ≤ K * r^a := by
    have hh : closedBall x r ⊆ D.domain :=
      (closedBall_subset_closedBall (le_of_lt (lt_min_iff.mp hrb).2)).trans
        ((closedBall_subset_cthickening (subset_closure hx) ε).trans hs)
    exact compare hr hsr hsub ((hv _ (isCompact_closedBall x r) hh).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl))
      (h x hx r hr (lt_min_iff.mp hrb).1 (ball_subset_closedBall.trans hh))
  let C := K / (1 - (1/2 : ℝ)^a)
  have hc : 0 ≤ C := div_nonneg hk (sub_nonneg.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) ha).le)
  have H (x) (hx : x ∈ B.domain) (r : ℝ) (hr : 0 < r) (hrb : r < b) :
      dist (rep v x) (avg v x r) ≤ C * r^a :=
    (tail ha hb hk (avg v x) (fun R hR hRb s hsr hle =>
      nested x hx R hR hRb x s hsr (ball_subset_ball hle))).2 r hr hrb
  refine ⟨C, 2 * (C + K * (2 : ℝ)^a), b/2, hc, by positivity, by positivity,
    fun x hx r hr ht => H x hx r hr (by linarith), ?_⟩
  intro x hx y hy ht
  by_cases hxy : x = y
  · subst y
    rw [dist_self, dist_self]
    positivity
  let d := dist x y
  have hp : 0 < d := dist_pos.mpr hxy
  change d < b/2 at ht
  have aux (z) (hz : z ∈ B.domain) (hzx : dist z x ≤ d) :
      dist (rep v z) (avg v x (2*d)) ≤ (C + K * (2 : ℝ)^a) * d^a := by
    have hn := nested x hx (2*d) (by positivity) (by linarith) z d
      (by linarith) (ball_subset_ball' (by linarith))
    rw [Real.mul_rpow (by norm_num) hp.le] at hn
    apply (dist_triangle _ (avg v z d) _).trans
    linarith [H z hz d hp (by linarith)]
  apply (dist_triangle_right _ _ (avg v x (2*d))).trans
  change _ ≤ 2 * _ * d^a
  linarith [aux x hx (by rw [dist_self]; exact hp.le), aux y hy (dist_comm y x).le]

end A056.Campanato
open A056.Campanato

theorem A056.campanato : A056.CampanatoSpec.campanato := by
  intro m F _ _ _ D v α ha _ hv hosc
  have ha' : 0 < (α : ℝ) := ha
  have est := fun (B : A056.Disk m) (hB : closure B.domain ⊆ D.domain) =>
    (hosc B hB).elim fun A hA => hA.elim fun δ hδ =>
      estimates D B hB v hv ha' hδ.2.1 hδ.2.2
  have hc : ContinuousOn (rep v) D.domain := by
    intro x hx
    obtain ⟨B,hB,hxB⟩ := innerDisk D hx
    obtain ⟨_,L,t,_,_,ht,_,H⟩ := est B hB
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hd : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) := by
      simpa using (tendsto_id.dist (tendsto_const_nhds (x := x)) : Tendsto _ (𝓝 x) _)
    have hl : Tendsto (fun y => L * dist y x ^ (α : ℝ)) (𝓝 x) (𝓝 0) := by
      simpa [Real.zero_rpow ha'.ne'] using
        (tendsto_const_nhds (x := L)).mul (hd.rpow_const (Or.inr ha'.le))
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
    filter_upwards [(show B.domain ∈ 𝓝 x from isOpen_ball.mem_nhds hxB),
      ball_mem_nhds x ht] with y hy hxy using H y hy x hxB hxy
  have hae := identifyDisk D v hv
  refine ⟨rep v, hae, ⟨contDiffOn_zero.mpr hc, ?_⟩, ?_, ?_⟩
  · intro B hB
    obtain ⟨_,L,t,_,hL,ht,_,H⟩ := est B hB
    obtain ⟨M,hM⟩ := (compactDisk B).exists_bound_of_continuousOn (hc.mono hB)
    let R := max L (2 * M / t^(α : ℝ))
    have hR : 0 ≤ R := hL.trans (le_max_left _ _)
    refine ⟨⟨R,hR⟩, ?_⟩
    intro x hx y hy
    have hb : dist (rep v x) (rep v y) ≤ R * dist x y ^ (α : ℝ) := by
      by_cases he : dist x y < t
      · exact (H x hx y hy he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc
        _ ≤ 2 * M := by
          rw [dist_eq_norm]
          linarith [norm_sub_le (rep v x) (rep v y), hM x (subset_closure hx), hM y (subset_closure hy)]
        _ ≤ R * t^(α : ℝ) := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le (le_of_not_gt he) α.property) hR
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, edist_dist,
      (continuousMultilinearCurryFin0 ℝ (A056.E m) F).symm.isometry.dist_eq, edist_dist]
    erw [
      ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := x) (y := y)) α.property,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (show 0 ≤ ((⟨R,hR⟩ : ℝ≥0) : ℝ) from hR)]
    exact ENNReal.ofReal_le_ofReal hb
  · intro w hw hwv
    exact Measure.eqOn_of_ae_eq (μ := volume) (hwv.trans hae.symm) hw hc
      (by rw [(show IsOpen D.domain from isOpen_ball).interior_eq]; exact subset_closure)
  · intro B hB
    obtain ⟨C,_,t,hC,_,ht,H,_⟩ := est B hB
    exact ⟨C,t,hC,ht,H⟩
