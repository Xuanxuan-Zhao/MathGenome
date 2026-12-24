import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnLayers
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.LevelGeometry

noncomputable section

open Set Filter Function
open scoped Topology

namespace YeChenII

open EnLayersSpec
open GermSpec (Model chart chosenChart coordinateMap)

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_eq_infDist boundary_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private iterate_surjective rat_openMap from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private chart_open chart_continuous coordinate_distance_limit density_pos
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private abbrev layerMetric : MetricSpace S := sphericalSpace
attribute [local instance] layerMetric

/-- A positive limit of a distance quotient gives two-sided bounds near the center. -/
private theorem distance_bounds {D : ℂ → ℝ} {a : ℂ} {L : ℝ} (hD : D a = 0)
    (hL : 0 < L)
    (h : Tendsto (fun z => D z / ‖z - a‖) (𝓝[≠] a) (𝓝 L)) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
      ∀ᶠ z in 𝓝 a, l * ‖z - a‖ ≤ D z ∧ D z ≤ u * ‖z - a‖ := by
  have hlo := h.eventually_const_lt (show L / 2 < L by linarith)
  have hhi := h.eventually_lt_const (show L < 2 * L by linarith)
  refine ⟨L / 2, 2 * L, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp (hlo.and hhi)] with z hz
  by_cases he : z = a
  · simp [he, hD]
  · have hp : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hz' := hz (show z ∈ ({a} : Set ℂ)ᶜ from he)
    exact ⟨le_of_lt ((lt_div_iff₀ hp).mp hz'.1), le_of_lt ((div_lt_iff₀ hp).mp hz'.2)⟩

private theorem local_degree_distance_bounds {d : ℕ} (f : Rat d) (p : S) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ y in 𝓝 p,
      l * dist p y ^ localDegree f.val p ≤ dist (f.val p) (f.val y) ∧
      dist (f.val p) (f.val y) ≤ u * dist p y ^ localDegree f.val p := by
  let c := chosenChart .sphere p
  let k := chosenChart .sphere (f.val p)
  let e := localDegree f.val p
  have hc : p ∈ (chart c).source := Germs.chart_valid .sphere p
  have hk : f.val p ∈ (chart k).source := Germs.chart_valid .sphere (f.val p)
  have hnc : GermSpec.ComponentwiseNonconstant univ f.val := by
    intro x _ hx
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at hx
    exact rat_nonconstant f ⟨f.val x, funext fun y => hx (mem_univ y)⟩
  obtain ⟨r, W, φ, ψ, hr, he, hpW, hW, hpair, hφp, hpow, _, _, _⟩ :=
    Germs.power_normal_form (M := .sphere) (N := .sphere) c k
      (rat_holomorphic f) hnc (mem_univ p) hc hk
  change 0 < e at he
  let a := chart c p
  let b := chart k (f.val p)
  have hψφ : (fun z => ψ (φ z)) =ᶠ[𝓝 a] id :=
    (hpair.1.1.eventually_mem hpW).mono fun z hz => hpair.2.2.2.2.1 hz
  have hψ0 : ψ 0 = a := by simpa only [hφp] using hpair.2.2.2.2.1 hpW
  have hφ : DifferentiableAt ℂ φ a := hpair.1.2 a hpW
  have hψ : DifferentiableAt ℂ ψ 0 := hpair.2.1.2 0 (Metric.mem_ball_self hr)
  have hψ' : deriv ψ 0 ≠ 0 := by
    intro hzero
    have hder := hψφ.deriv_eq
    change deriv (ψ ∘ φ) a = deriv id a at hder
    rw [deriv_id, deriv_comp a (show DifferentiableAt ℂ ψ (φ a) by rwa [hφp]) hφ,
      hφp, hzero, zero_mul] at hder
    exact zero_ne_one hder
  -- The inverse power chart has nonzero derivative, so its parameter measures
  -- spherical distance to the source center to first order.
  let Ds : ℂ → ℝ := fun t => dist ((chart c).symm (ψ t)) p
  let Dt : ℂ → ℝ := fun t => dist ((chart k).symm (b + t)) (f.val p)
  have hbs : (chart c).symm (ψ 0) = p := hψ0 ▸ (chart c).left_inv hc
  have hbt : (chart k).symm b = f.val p := (chart k).left_inv hk
  obtain ⟨sl, su, hsl, hsu, hs⟩ := distance_bounds
    (D := Ds) (a := 0) (by simp [Ds, hbs])
    (mul_pos (norm_pos_iff.mpr hψ') (density_pos .sphere (ψ 0))) (by
      simpa only [Ds, ← sphericalSpace_dist, GermSpec.distance, hbs] using
        coordinate_distance_limit (M := .sphere) c hψ)
  have hadd : HasDerivAt (fun t : ℂ => b + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_add b
  obtain ⟨tl, tu, htl, htu, ht⟩ := distance_bounds
    (D := Dt) (a := 0) (by simp [Dt, hbt])
    (mul_pos (norm_pos_iff.mpr (one_ne_zero : (1 : ℂ) ≠ 0)) (density_pos .sphere b)) (by
      simpa only [Dt, ← sphericalSpace_dist, GermSpec.distance, hbt, add_zero, hadd.deriv] using
        coordinate_distance_limit (M := .sphere) k hadd.differentiableAt)
  have hcenter : φ (chart c p) = 0 := hφp
  have hccont : ContinuousAt (chart c) p := chart_continuous c hc
  have hparam : Tendsto (fun y => φ (chart c y)) (𝓝 p) (𝓝 0) :=
    hcenter ▸ hφ.continuousAt.tendsto.comp hccont.tendsto
  have hpower : Tendsto (fun y => φ (chart c y) ^ e) (𝓝 p) (𝓝 0) := by
    simpa only [zero_pow he.ne'] using hparam.pow e
  refine ⟨tl / su ^ e, tu / sl ^ e, by positivity, by positivity, ?_⟩
  have hsource : ∀ᶠ y in 𝓝 p, y ∈ (chart c).source :=
    (chart_open c).eventually_mem hc
  filter_upwards [hsource, hccont.tendsto.eventually (hpair.1.1.eventually_mem hpW),
    hparam.eventually hs, hpower.eventually ht] with y hy hWy hs' ht'
  have hcy : (chart c).symm (chart c y) = y := (chart c).left_inv hy
  have hky : f.val y ∈ (chart k).source := by
    have hmem := (hW hWy).2
    change (chart c).symm (chart c y) ∈ univ ∩ f.val ⁻¹' (chart k).source at hmem
    rw [hcy] at hmem
    exact hmem.2
  have hψy : (chart c).symm (ψ (φ (chart c y))) = y := by
    rw [hpair.2.2.2.2.1 hWy, hcy]
  have hφy : b + φ (chart c y) ^ e = chart k (f.val y) := by
    have hh := hpow (chart c y) hWy
    change chart k (f.val ((chart c).symm (chart c y))) - b = _ at hh
    rw [hcy] at hh
    exact (add_comm _ _).trans ((eq_sub_iff_add_eq).mp hh.symm)
  have htarget : (chart k).symm (b + φ (chart c y) ^ e) = f.val y := by
    rw [hφy, (chart k).left_inv hky]
  simp only [Ds, hψy, sub_zero, dist_comm y p] at hs'
  simp only [Dt, htarget, sub_zero, norm_pow, dist_comm (f.val y) (f.val p)] at ht'
  have hspow_l := pow_le_pow_left₀ (by positivity) hs'.1 e
  have hspow_u := pow_le_pow_left₀ dist_nonneg hs'.2 e
  rw [mul_pow] at hspow_l hspow_u
  constructor
  · calc
      tl / su ^ e * dist p y ^ e ≤ tl * ‖φ (chart c y)‖ ^ e := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hspow_u htl.le
      _ ≤ _ := ht'.1
  · calc
      _ ≤ tu * ‖φ (chart c y)‖ ^ e := ht'.2
      _ ≤ tu / sl ^ e * dist p y ^ e := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hspow_l htu.le

private theorem extend_level_comparison (a b : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (N : ℕ)
    (tail : ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ n ≥ N, l * a n ≤ b n ∧ b n ≤ u * a n) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ n, l * a n ≤ b n ∧ b n ≤ u * a n := by
  induction N with
  | zero =>
    obtain ⟨l, u, hl, hu, h⟩ := tail
    exact ⟨l, u, hl, hu, fun n => h n (Nat.zero_le _)⟩
  | succ N ih =>
    obtain ⟨l, u, hl, hu, h⟩ := tail
    have hratio : 0 < b N / a N := div_pos (hb N) (ha N)
    refine ih ⟨min l (b N / a N), max u (b N / a N),
      lt_min hl hratio, hu.trans_le (le_max_left ..), ?_⟩
    intro n hn
    by_cases hne : n = N
    · subst n
      exact ⟨(le_div_iff₀ (ha N)).mp (min_le_right ..),
        (div_le_iff₀ (ha N)).mp (le_max_right ..)⟩
    · obtain ⟨hlo, hhi⟩ := h n (Nat.lt_of_le_of_ne hn (Ne.symm hne))
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) (ha n).le).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (ha n).le)⟩

theorem levelRadius_critical : levelRadius_critical_type := by
  intro d f H hH p _ hpJ havoid
  let V := levelDomain f H
  let R := levelRadius f H
  let C : ℕ → Set S := fun n => (V n)ᶜ
  let δ (n : ℕ) (x : S) := Metric.infDist x (C n)
  let e := localDegree f.val p
  have hH' : IsLevelComplement f H := hH
  have hrel := levelDomain_relations f H hH
  have hpre (n : ℕ) : C (n + 1) = f.val ⁻¹' C n := by
    exact congrArg Set.compl (hrel n).2.1
  have hne (n : ℕ) : (C n).Nonempty := by
    obtain ⟨a, ha⟩ := hH'.2.1
    obtain ⟨y, hy⟩ := iterate_surjective f n a
    refine ⟨y, ?_⟩
    change y ∈ ((ratIterate f n ⁻¹' H)ᶜ)ᶜ
    rw [compl_compl]
    change ratIterate f n y ∈ H
    rwa [hy]
  have hopen (n : ℕ) : IsOpen (V n) := (hrel n).1
  have hp (n : ℕ) : p ∈ V n := by
    exact fun h => Set.disjoint_left.mp havoid h ⟨n, rfl⟩
  have hfp (n : ℕ) : f.val p ∈ V n := by
    have hn := hp (n + 1)
    change p ∈ LeveldefsSpec.levelDomain f H (n + 1) at hn
    rw [(hrel n).2.1] at hn
    exact hn
  have hfpJ : f.val p ∈ juliaSet f := by
    change p ∈ f.val ⁻¹' DynSpec.juliaSet f
    rwa [juliaSet_preimage f]
  obtain ⟨_, l, u, hl, hu, hthick⟩ := levelDomain_thick f H hH
  have hcompare (n : ℕ) (x : S) (hx : x ∈ V n) :
      l * R n x ≤ δ n x ∧ δ n x ≤ u * R n x := by
    change l * R n x ≤ Metric.infDist x (V n)ᶜ ∧ Metric.infDist x (V n)ᶜ ≤ u * R n x
    rw [← boundary_eq_infDist]
    exact (hthick (V n) (mem_range_self n)).2 x hx
  have hRpos (n : ℕ) (x : S) (hx : x ∈ V n) : 0 < R n x := by
    have hd : 0 < δ n x := by
      simpa only [boundary_eq_infDist] using boundary_pos (hopen n) (hne n) hx
    exact (pos_of_mul_pos_right (hd.trans_le (hcompare n x hx).2) hu.le)
  have hnear (n : ℕ) (x : S) : ∃ y ∈ C n, δ n x = dist x y :=
    (hopen n).isClosed_compl.isCompact.exists_infDist_eq_dist (hne n) x
  obtain ⟨cl, cu, hcl, hcu, hlocal⟩ := local_degree_distance_bounds f p
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff_ball.mp hlocal
  have himg := rat_openMap f (Metric.ball p s) Metric.isOpen_ball
  obtain ⟨t, ht, htarget⟩ :=
    Metric.isOpen_iff.mp himg (f.val p) (mem_image_of_mem _ (Metric.mem_ball_self hs))
  obtain ⟨N, hsmall⟩ := (levelRadius_decay f H hH).2 (min s t / u)
    (div_pos (lt_min hs ht) hu)
  have hδsmall (n : ℕ) (hn : N ≤ n) (x : S) (hx : x ∈ V n) (hxJ : x ∈ juliaSet f) :
      δ n x < min s t := by
    apply (hcompare n x hx).2.trans_lt
    rw [mul_comm, ← lt_div_iff₀ hu]
    exact hsmall n hn x hxJ
  have hdist (n : ℕ) (hn : N ≤ n) :
      cl * δ (n + 1) p ^ e ≤ δ n (f.val p) ∧
      δ n (f.val p) ≤ cu * δ (n + 1) p ^ e := by
    obtain ⟨y, hy, hdy⟩ := hnear (n + 1) p
    obtain ⟨z, hz, hdz⟩ := hnear n (f.val p)
    have hyball : y ∈ Metric.ball p s := by
      rw [Metric.mem_ball, dist_comm, ← hdy]
      exact (hδsmall (n + 1) (by omega) p (hp _) hpJ).trans_le (min_le_left ..)
    have hzball : z ∈ Metric.ball (f.val p) t := by
      rw [Metric.mem_ball, dist_comm, ← hdz]
      exact (hδsmall n hn _ (hfp _) hfpJ).trans_le (min_le_right ..)
    -- Lift a nearest target point into the neighborhood of the power estimate.
    obtain ⟨w, hw, hwz⟩ := htarget hzball
    have hwC : w ∈ C (n + 1) := by
      rw [hpre]
      exact show f.val w ∈ C n by rwa [hwz]
    have hyC : f.val y ∈ C n := by
      change y ∈ f.val ⁻¹' C n
      rwa [← hpre]
    constructor
    · calc
        cl * δ (n + 1) p ^ e ≤ cl * dist p w ^ e :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hwC) e)
            hcl.le
        _ ≤ dist (f.val p) (f.val w) := (hball w hw).1
        _ = δ n (f.val p) := by rw [hwz, hdz]
    · calc
        δ n (f.val p) ≤ dist (f.val p) (f.val y) := Metric.infDist_le_dist_of_mem hyC
        _ ≤ cu * dist p y ^ e := (hball y hyball).2
        _ = cu * δ (n + 1) p ^ e := by rw [hdy]
  refine extend_level_comparison (fun n => R (n + 1) p ^ e) (fun n => R n (f.val p))
    (fun n => pow_pos (hRpos _ _ (hp _)) _) (fun n => hRpos _ _ (hfp _)) N
    ⟨cl * l ^ e / u, cu * u ^ e / l, by positivity, by positivity, ?_⟩
  intro n hn
  have hpc := hcompare (n + 1) p (hp _)
  have hfpc := hcompare n (f.val p) (hfp _)
  have hpowl := pow_le_pow_left₀ (mul_nonneg hl.le (hRpos _ _ (hp _)).le) hpc.1 e
  have hpowu := pow_le_pow_left₀ Metric.infDist_nonneg hpc.2 e
  rw [mul_pow] at hpowl hpowu
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hu]
    calc
      cl * l ^ e * R (n + 1) p ^ e ≤ cl * δ (n + 1) p ^ e := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpowl hcl.le
      _ ≤ δ n (f.val p) := (hdist n hn).1
      _ ≤ R n (f.val p) * u := by rw [mul_comm]; exact hfpc.2
  · rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    calc
      R n (f.val p) * l ≤ δ n (f.val p) := by rw [mul_comm]; exact hfpc.1
      _ ≤ cu * δ (n + 1) p ^ e := (hdist n hn).2
      _ ≤ cu * u ^ e * R (n + 1) p ^ e := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpowu hcu.le

theorem levelLayers : levelLayers_type := by
  intro d f H hH
  obtain ⟨hanti, hdecay⟩ := levelRadius_decay f H hH
  refine ⟨levelDomain_thick f H hH, ?_, hanti, hdecay,
    levelRadius_controlledDisk f H hH, levelRadius_critical f H hH⟩
  intro n
  obtain ⟨ho, hpre, hsub⟩ := levelDomain_relations f H hH n
  exact ⟨ho, hpre, hsub, levelDomain_fullArea f H hH n⟩

end YeChenII
