import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.EllipticGradientDecay
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FrozenEllipticComparison
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FrozenInteriorBounds

noncomputable section
open MeasureTheory Metric Filter
open scoped ContDiff Topology InnerProductSpace
namespace A056.GradientDecay
open Disk FrozenInteriorBoundsSpec FrozenInteriorBounds
variable {m : ℕ} {D : Disk m}

local instance fin (B : Disk m) : IsFiniteMeasure B.measure :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

private lemma variation {v : E m → ℝ} (hv : ContDiffOn ℝ ∞ v D.domain)
    {L : ℝ} (h : ∀ z ∈ ball D.center (D.radius / 2),
      (∑ i, ‖grad (partialD v i) z‖ ^ 2) ≤ L)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ D.radius / 2) {x : E m} (hx : x ∈ ball D.center s) :
    ‖grad v x - grad v D.center‖ ^ 2 ≤ m * L * s ^ 2 := by
  have sub := ball_subset_ball (x := D.center) hs'
  have hL := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (h _ (sub (mem_ball_self hs)))
  have hi (i : Fin m) : ‖(grad v x - grad v D.center) i‖ ^ 2 ≤ L * s ^ 2 := by
    have hd (z) (hz : z ∈ ball D.center s) : DifferentiableAt ℝ (partialD v i) z :=
      ((HarmonicKernel.smoothPartial hv i).contDiffAt (isOpen_ball.mem_nhds
        (ball_subset_ball (half_le_self D.radius_pos.le) (sub hz)))).differentiableAt (by simp)
    have hb (z) (hz : z ∈ ball D.center s) : ‖fderiv ℝ (partialD v i) z‖ ≤ √L := by
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro u
      rw [← inner_grad]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le
        ((Finset.single_le_sum (f := fun j => ‖grad (partialD v j) z‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (h z (sub hz)))) (norm_nonneg _)
    have e := (convex_ball D.center s).norm_image_sub_le_of_norm_fderiv_le hd hb
      (mem_ball_self hs) hx
    have d := (mem_ball.mp hx).le
    rw [dist_eq_norm] at d
    have p := pow_le_pow_left₀ (norm_nonneg _) (e.trans
      (mul_le_mul_of_nonneg_left d (Real.sqrt_nonneg _))) 2
    rw [mul_pow, Real.sq_sqrt hL] at p
    exact p
  rw [PiLp.norm_sq_eq_of_L2]
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

private def J (μ : Measure (E m)) (f : E m → E m) (b : E m) :=
  ∫ x, ‖f x - b‖ ^ 2 ∂μ

private lemma jpos (μ : Measure (E m)) (f : E m → E m) (b : E m) : 0 ≤ J μ f b :=
  integral_nonneg fun _ => sq_nonneg _

private lemma triangle {μ : Measure (E m)} [IsFiniteMeasure μ] {f g : E m → E m}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (b : E m) :
    J μ f b ≤ 2 * (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + 2 * J μ g b := by
  have hb : MemLp (fun _ : E m => b) 2 μ := memLp_const _
  have i := (hf.sub hg).norm.integrable_sq
  have j := (hg.sub hb).norm.integrable_sq
  simp only [Pi.sub_apply] at i j
  unfold J
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i.const_mul _) (j.const_mul _)]
  apply integral_mono (hf.sub hb).norm.integrable_sq ((i.const_mul _).add (j.const_mul _))
  intro x
  change ‖f x - b‖ ^ 2 ≤ 2 * ‖f x - g x‖ ^ 2 + 2 * ‖g x - b‖ ^ 2
  have e := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (f x) (g x) b) 2
  nlinarith only [e, sq_nonneg (‖f x - g x‖ - ‖g x - b‖)]

private lemma transfer {f g : E m → E m} (hf : MemLp f 2 D.measure)
    (hg : MemLp g 2 D.measure) {t K e : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hk : 0 < K) (he : (∫ x, ‖f x - g x‖ ^ 2 ∂D.measure) ≤ e)
    (n : ℕ) (b c : E m)
    (h : ∀ᵐ x ∂D.measure, x ∈ ball D.center (t * D.radius) →
      ‖g x - c‖ ^ 2 ≤ K / D.radius ^ (m+n) * J D.measure g b * (t * D.radius) ^ n) :
    J ((euclideanVolume m).restrict (ball D.center (t * D.radius))) f c ≤
      4 * (unitMass m * K) * t ^ (m+n) * J D.measure f b + (2 + 4 * (unitMass m * K)) * e := by
  have hr := D.radius_pos
  let S : Disk m := ⟨D.dim_pos, D.center, t * D.radius, by positivity⟩
  have sub : S.measure ≤ D.measure := Measure.restrict_mono_set _
    (ball_subset_ball (mul_le_of_le_one_left hr.le ht'))
  have err := (integral_mono_measure sub (Eventually.of_forall fun x => sq_nonneg _)
    (hf.sub hg).norm.integrable_sq).trans he
  have en : 0 ≤ e := (integral_nonneg fun _ => sq_nonneg _).trans he
  have big := triangle hg hf b
  simp only [norm_sub_rev (g _) (f _)] at big
  have small : J S.measure g c ≤ unitMass m * K * t ^ (m+n) * J D.measure g b := by
    let L := K / D.radius ^ (m+n) * J D.measure g b * (t * D.radius) ^ n
    have bound : ∀ᵐ x ∂S.measure, ‖g x - c‖ ^ 2 ≤ L :=
      (Eventually.and (ae_mono sub h) (ae_restrict_mem (μ := euclideanVolume m)
        (show MeasurableSet S.domain from measurableSet_ball))).mono fun _ hx => hx.1 hx.2
    have i := ((hg.mono_measure sub).sub (memLp_const c)).norm.integrable_sq
    refine (integral_mono_ae i (integrable_const L) bound).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul]
    have vol : S.measure.real Set.univ = (t * D.radius) ^ m * unitMass m := by
      rw [Measure.real, Disk.measure, Measure.restrict_apply_univ]
      exact volumeFormula D.dim_pos D.center S.radius_pos
    rw [vol]
    unfold L
    rw [pow_add, pow_add]
    field_simp
    <;> ring
  have hu := unitMass_pos m
  have h1 := mul_le_mul_of_nonneg_left
    (show J D.measure g b ≤ 2 * e + 2 * J D.measure f b by linarith only [big, he])
    (show 0 ≤ unitMass m * K * t ^ (m+n) by positivity)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht' (n := m+n))
    (show 0 ≤ unitMass m * K * e by positivity)
  apply (triangle (hf.mono_measure sub) (hg.mono_measure sub) c).trans
  change (∫ x, ‖f x - g x‖ ^ 2 ∂S.measure) ≤ e at err
  linarith only [err, small, h1, h2]

private lemma smallPower (K : ℝ) {d ε R : ℝ} (hd : 0 < d) (he : 0 < ε) (hr : 0 < R) :
    ∃ t : ℝ, 0 < t ∧ t ≤ R ∧ ∀ r : ℝ, 0 < r → r ≤ t → K * r ^ d ≤ ε := by
  have hc : ContinuousAt (fun r : ℝ => K * r ^ d) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inr hd.le))
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, K * r ^ d < ε ∧ r < R := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (hc.eventually (gt_mem_nhds (by simpa [Real.zero_rpow hd.ne'] using he :
      K * (0 : ℝ) ^ d < ε))).and (gt_mem_nhds hr)
  obtain ⟨t, ht, h'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  exact ⟨t, ht, (h' (Set.right_mem_Ioc.mpr ht)).2.le, fun _ ha hb => (h' ⟨ha,hb⟩).1.le⟩

private lemma iteration {Y : Type} (P : Y → Prop) (f : Y → ℝ → ℝ)
    {R M p q d K L : ℝ} (hR : 0 < R) (hp : 0 < p) (hpq : p < q) (hd : 0 < d)
    (hb : ∀ y, P y → ∀ r, 0 < r → r ≤ R → 0 ≤ f y r ∧ f y r ≤ M)
    (step : ∀ y, P y → ∀ r, 0 < r → r ≤ R → r ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1/4 →
      f y (t*r) ≤ (K * t ^ q + L * r ^ d) * f y r + L * r ^ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, P y → ∀ r, 0 < r → r ≤ R → f y r ≤ C * r ^ p := by
  obtain ⟨t, ht, ht', h⟩ := smallPower K (sub_pos.mpr hpq)
    (show (0:ℝ) < 1/4 by norm_num) (show (0:ℝ) < 1/4 by norm_num)
  have hk := mul_le_mul_of_nonneg_right (h t ht le_rfl) (Real.rpow_pos_of_pos ht p).le
  rw [mul_assoc, ← Real.rpow_add ht, sub_add_cancel] at hk
  obtain ⟨s, hs, hs', hl⟩ := smallPower L hd (show 0 < t ^ p / 4 by positivity)
    (lt_min hR one_pos)
  let C := max 1 (max (M / (t*s) ^ p) (2*L / t ^ p))
  have hc : 0 < C := one_pos.trans_le (le_max_left _ _)
  have cm : M ≤ C * (t*s) ^ p := (div_le_iff₀ (by positivity)).mp
    ((le_max_left _ _).trans (le_max_right _ _))
  have cl : 2*L ≤ C * t ^ p := (div_le_iff₀ (by positivity)).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hc, ?_⟩
  intro y hy r hr hrR
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr hs) (show t < 1 by linarith)
  suffices ∀ n : ℕ, ∀ x : ℝ, 0 < x → x ≤ R → t ^ n * s ≤ x → f y x ≤ C * x ^ p from
    this n r hr hrR ((lt_div_iff₀ hs).mp hn).le
  intro k
  induction k with
  | zero =>
    intro x hx hxR hx'
    rw [pow_zero, one_mul] at hx'
    exact (hb y hy x hx hxR).2.trans (cm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ((mul_le_of_le_one_left hs.le (by linarith)).trans hx')
        hp.le) hc.le))
  | succ k ih =>
    intro x hx hxR hx'
    by_cases hxs : t*s ≤ x
    · exact (hb y hy x hx hxR).2.trans (cm.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hxs hp.le) hc.le))
    let z := x / t
    have hz := div_pos hx ht
    have hzs : z ≤ s := (div_le_iff₀' ht).mpr (le_of_not_ge hxs)
    have hzR := hzs.trans (hs'.trans (min_le_left _ _))
    have prev := ih z hz hzR ((le_div_iff₀' ht).mpr (by rw [pow_succ'] at hx'; rwa [← mul_assoc]))
    have cf : K * t ^ q + L * z ^ d ≤ t ^ p / 2 := by linarith only [hk, hl z hz hzs]
    have eq : x = t*z := (mul_div_cancel₀ x ht.ne').symm
    rw [eq, Real.mul_rpow ht.le hz.le]
    apply (step y hy z hz hzR (hzs.trans (hs'.trans (min_le_right _ _))) t ht ht').trans
    have aux := mul_le_mul cf prev (hb y hy z hz hzR).1 (by positivity)
    linarith only [aux, mul_le_mul_of_nonneg_right cl (Real.rpow_pos_of_pos hz p).le]

private lemma osc_le (w : D.Pair 1) (y : E m) (r : ℝ) (b : E m) :
    osc w y r ≤ J ((euclideanVolume m).restrict (ball y r)) (row w) b := by
  apply ciInf_le
  exact ⟨0, Set.forall_mem_range.mpr fun c => jpos _ (row w) c⟩

private lemma jzero (w : D.Pair 1) (y : E m) (r : ℝ) :
    J ((euclideanVolume m).restrict (ball y r)) (row w) 0 = U w y r := by
  simp [J, U, row, Frozen.grad]

private lemma localStep (w : D.Pair 1) (S : Disk m) (sub : S.domain ⊆ D.domain)
    (v : S.Pair 1) {K e t : ℝ} (hk : 0 < K) (ht : 0 < t) (ht' : t ≤ 1/4)
    (he : (∫ x, ‖row w x - row v x‖ ^ 2 ∂S.measure) ≤ e)
    (u : E m → ℝ) (hu : ContDiffOn ℝ ∞ u S.domain)
    (hg : row v =ᵐ[S.measure] grad u)
    (hb : ∀ x ∈ ball S.center (S.radius / 2),
      ‖grad u x‖ ^ 2 ≤ K / S.radius ^ m * (∫ z, ‖row v z‖ ^ 2 ∂S.measure) ∧
      ∀ b : E m, (∑ i, ‖grad (partialD u i) x‖ ^ 2) ≤
        K / S.radius ^ (m+2) * J S.measure (row v) b) :
    U w S.center (t*S.radius) ≤
      4 * (unitMass m * K) * t ^ m * U w S.center S.radius + (2 + 4 * (unitMass m * K)) * e ∧
    osc w S.center (t*S.radius) ≤
      4 * (unitMass m * (m*K)) * t ^ (m+2) * osc w S.center S.radius +
        (2 + 4 * (unitMass m * (m*K))) * e := by
  have hw : MemLp (row w) 2 S.measure :=
    (rowLp w).mono_measure (Measure.restrict_mono_set _ sub)
  have hr := S.radius_pos
  have hm : (0:ℝ) < m := by exact_mod_cast S.dim_pos
  have hs : t*S.radius ≤ S.radius/2 := by nlinarith
  have ht1 : t ≤ 1 := by linarith
  constructor
  · have p := transfer hw (rowLp v) ht ht1 hk he 0 0 0 (by
      filter_upwards [hg] with x hx
      intro h
      rw [hx, sub_zero]
      simpa [J] using (hb x (ball_subset_ball hs h)).1)
    change J _ (row w) 0 ≤ 4 * (unitMass m * K) * t ^ (m+0) *
      J ((euclideanVolume m).restrict (ball S.center S.radius)) (row w) 0 + _ at p
    rw [jzero, jzero, Nat.add_zero] at p
    exact p
  · apply sub_le_iff_le_add.mp
    unfold osc
    have hmass := unitMass_pos m
    rw [Real.mul_iInf_of_nonneg (by positivity : 0 ≤ 4 * (unitMass m * (m*K)) * t ^ (m+2))]
    apply le_ciInf
    intro b
    apply sub_le_iff_le_add.mpr
    refine (osc_le w _ _ (grad u S.center)).trans ?_
    apply transfer hw (rowLp v) ht ht1 (mul_pos hm hk) he 2 b (grad u S.center)
    filter_upwards [hg] with x hx
    intro h
    rw [hx]
    have p := variation hu (fun z hz => (hb z hz).2 b) (mul_pos ht hr) hs h
    exact p.trans (le_of_eq (by ring))

private lemma finish (w : D.Pair 1) {σ β δ R K L T V : ℝ}
    (hR : 0 < R) (hs : 0 < σ) (hs1 : σ < 1) (hb : 0 < β)
    (hd : 0 < δ) (hd' : δ < σ - β) (hdm : δ < (m:ℝ)/4)
    (hl : 0 < L) (hv : 0 < V)
    (step : ∀ y : E m, ball y R ⊆ D.domain → ∀ r : ℝ, 0 < r → r ≤ R →
      ∀ t : ℝ, 0 < t → t ≤ 1/4 →
      U w y (t*r) ≤ K * t ^ m * U w y r +
        L * (r ^ (2*σ) * U w y r + r ^ ((m:ℝ)+2*σ)) ∧
      osc w y (t*r) ≤ T * t ^ (m+2) * osc w y r +
        V * (r ^ (2*σ) * U w y r + r ^ ((m:ℝ)+2*σ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : E m, ball y R ⊆ D.domain → ∀ r : ℝ, 0 < r → r ≤ R →
      U w y r ≤ C * r ^ ((m:ℝ)-2*δ) ∧ osc w y r ≤ C * r ^ ((m:ℝ)+2*β) := by
  let P := fun y : E m => ball y R ⊆ D.domain
  let M := ∫ x, ‖row w x‖ ^ 2 ∂D.measure
  have hU : ∀ y, P y → ∀ r, 0 < r → r ≤ R → 0 ≤ U w y r ∧ U w y r ≤ M := by
    intro y hy r _ hr
    exact ⟨integral_nonneg fun _ => sq_nonneg _, integral_mono_measure
      (Measure.restrict_mono_set _ ((ball_subset_ball hr).trans hy))
      (Eventually.of_forall fun _ => sq_nonneg _) (rowLp w).norm.integrable_sq⟩
  have hO : ∀ y, P y → ∀ r, 0 < r → r ≤ R → 0 ≤ osc w y r ∧ osc w y r ≤ M := by
    intro y hy r hr hr'
    exact ⟨le_ciInf fun b => jpos _ (row w) b,
      (osc_le w y r 0).trans ((jzero w y r).le.trans (hU y hy r hr hr').2)⟩
  have s₁ : ∃ C : ℝ, 0 < C ∧ ∀ y, P y → ∀ r, 0 < r → r ≤ R →
      U w y r ≤ C * r ^ ((m:ℝ)-2*δ) := by
    apply iteration P (U w) (q := m) (K := K) (L := L) (d := 2*σ)
      hR (by linarith) (by linarith) (by positivity) hU
    intro y hy r hr hr' hr1 t ht ht'
    apply (step y hy r hr hr' t ht ht').1.trans
    rw [Real.rpow_natCast]
    have h := Real.rpow_le_rpow_of_exponent_ge hr hr1
      (show (m:ℝ)-2*δ ≤ m+2*σ by linarith)
    linarith only [mul_le_mul_of_nonneg_left h hl.le]
  obtain ⟨C, hc, u⟩ := s₁
  have s₂ : ∃ A : ℝ, 0 < A ∧ ∀ y, P y → ∀ r, 0 < r → r ≤ R →
      osc w y r ≤ A * r ^ ((m:ℝ)+2*β) := by
    apply iteration P (osc w) (q := ((m+2:ℕ):ℝ)) (K := T) (L := V*(C+1)) (d := 2*σ)
      hR (by positivity) (by push_cast; linarith) (by positivity) hO
    intro y hy r hr hr' hr1 t ht ht'
    apply (step y hy r hr hr' t ht ht').2.trans
    rw [Real.rpow_natCast]
    have aux : r ^ (2*σ) * U w y r ≤ C * r ^ ((m:ℝ)+2*β) := by
      apply (mul_le_mul_of_nonneg_left (u y hy r hr hr') (by positivity : 0 ≤ r ^ (2*σ))).trans
      rw [mul_left_comm, ← Real.rpow_add hr]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1
        (by linarith)) hc.le
    have aux' := Real.rpow_le_rpow_of_exponent_ge hr hr1
      (show (m:ℝ)+2*β ≤ m+2*σ by linarith)
    have extra := mul_nonneg (show 0 ≤ V*(C+1)*r^(2*σ) by positivity) (hO y hy r hr hr').1
    linarith only [extra, mul_le_mul_of_nonneg_left (add_le_add aux aux') hv.le]
  obtain ⟨A, ha, o⟩ := s₂
  refine ⟨max C A, hc.trans_le (le_max_left _ _), ?_⟩
  intro y hy r hr hr'
  exact ⟨(u y hy r hr hr').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (o y hy r hr hr').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem estimates : decay := by
  intro m D A F w a B H σ β δ ha hB hH hs hs1 hb _ hd hd' hdm sym lo up ca cf hw R hR
  obtain ⟨L, hl, comp⟩ := Frozen.compareEnergy m a H σ ha hH hs hs1
  obtain ⟨K, hk, bound⟩ := FrozenInteriorBounds.bounds m a B ha hB
  have hu := unitMass_pos m
  have hm : (0:ℝ) < m := by exact_mod_cast D.dim_pos
  apply finish w hR hs hs1 hb hd hd' hdm
    (K := 4 * (unitMass m * K)) (T := 4 * (unitMass m * (m*K)))
    (L := (2 + 4 * (unitMass m * K))*L) (V := (2 + 4 * (unitMass m * (m*K)))*L)
    (by positivity) (by positivity)
  intro y hy r hr hrR t ht ht'
  let S : Disk m := ⟨D.dim_pos, y, r, hr⟩
  have sub : S.domain ⊆ D.domain := (ball_subset_ball hrR).trans hy
  have hy' : S.center ∈ D.domain := sub (mem_ball_self hr)
  obtain ⟨_, v, _, _, _, _, _, hv, he⟩ := comp D A F w hw S sub
    (fun x hx => sym x (sub hx)) (fun x hx => lo x (sub hx))
    (fun x hx z hz => ca x (sub hx) z (sub hz))
    (fun x hx z hz => cf x (sub hx) z (sub hz))
  obtain ⟨u, hu', _, hg, h⟩ := bound S (A S.center)
    (fun x z => (sym _ hy' x z).trans (real_inner_comm _ _)) (lo _ hy') (up _ hy') v hv
  have e : (∫ x, ‖row w x - row v x‖ ^ 2 ∂S.measure) ≤
      L * (r ^ (2*σ) * U w y r + r ^ ((m:ℝ)+2*σ)) := by
    rw [mul_add, ← mul_assoc]
    exact he
  have both := localStep w S sub v hk ht ht' e u hu' hg h
  rw [mul_assoc (2 + 4 * (unitMass m * K)), mul_assoc (2 + 4 * (unitMass m * (m*K)))]
  exact both

end A056.GradientDecay
