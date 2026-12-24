import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRatios
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.History
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace YeChenII

open Set Filter Function GermSpec RadiusSpec MetricSpec
open CoverdefsSpec (chartLengthDistance)
open scoped Topology ENNReal

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_eq_infDist boundary_pos hyperbolic_of_triple
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private holomorphic_restrict analytic_germ chart_open chart_continuous density_pos
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private pointed_exists derivativeNorm_nonneg from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius

private abbrev historyMetric : MetricSpace S := sphericalSpace
attribute [local instance] historyMetric

private theorem history_dist_eq (x y : S) : dist x y = DiskSpec.sphericalDist x y :=
  sphericalSpace_dist x y

private theorem critical_dist_eq (E : Set S) (x : S) :
    DiskSpec.sphericalDistToSet x E = Metric.infDist x E := by
  have h := boundary_eq_infDist Eᶜ x
  change DiskSpec.sphericalDistToSet x Eᶜᶜ = Metric.infDist x Eᶜᶜ at h
  simpa only [compl_compl] using h

private theorem thick_hyperbolic {F : Set (Set S)} (h : CoverdefsSpec.IsUniformlyThick F)
    {U : Set S} (hU : U ∈ F) : IsHyperbolic U := by
  obtain ⟨σ, hσ, ht⟩ := h.1
  obtain ⟨l, r, hl, hr, ho⟩ := h.2
  exact hyperbolic_of_triple (ho U hU).1 hσ (ht U hU)

private theorem thick_compl_nonempty {F : Set (Set S)} (h : CoverdefsSpec.IsUniformlyThick F)
    {U : Set S} (hU : U ∈ F) : Uᶜ.Nonempty := by
  obtain ⟨σ, hσ, ht⟩ := h.1
  obtain ⟨a, ha, _⟩ := ht U hU
  exact ⟨a, ha⟩

private theorem radius_positive {U : Set S} (hu : IsHyperbolic U) {x : S} (hx : x ∈ U) :
    0 < CoverdefsSpec.coveringRadius U x := by
  obtain ⟨_, hp⟩ := pointed_exists (M := .sphere) hu hx
  exact (pointedDiskCover_radius hp).2

private theorem history_step_value {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (i : Fin N) :
    f.val (h.mark i.succ) = h.mark i.castSucc := by
  have hstep := h.step i
  change f.val^[1] (h.mark i.succ) = h.mark i.castSucc at hstep
  simpa only [Function.iterate_one] using hstep

private theorem history_mark_iterate {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (i : Fin (N + 1)) :
    RatdefsSpec.ratIterate f i.val (h.mark i) = h.mark 0 := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < N := by omega
    let j : Fin N := ⟨k, hk'⟩
    change f.val^[k + 1] (h.mark j.succ) = h.mark 0
    rw [Function.iterate_succ_apply, history_step_value h j]
    exact ih (by omega)

private theorem history_preimage {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (i : ℕ) : U (i + 1) = f.val ⁻¹' U i := by
  rw [h.system.2.1 (i + 1), h.system.2.1 i]
  ext x
  change f.val^[i + 1] x ∈ U 0 ↔ f.val^[i] (f.val x) ∈ U 0
  rw [Function.iterate_succ_apply]

private theorem iterate_holomorphic {d : ℕ} (f : Rat d) (n : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (RatdefsSpec.ratIterate f n) := by
  obtain ⟨p, hp⟩ := rat_iterate f n
  rw [← hp]
  exact rat_holomorphic p

theorem historyCriticalClearance : HiRatiosSpec.historyCriticalClearance_type := by
  intro d f F hF η ε hη hε
  obtain ⟨k₀, C, hk₀, hC, hsmall⟩ := thick_smallBall hF
  obtain ⟨D, hD, hcomp⟩ := thick_radiusComparable hF 1 zero_le_one
  obtain ⟨l, hl, hlog⟩ := thick_logDistance hF
  obtain ⟨b, H, hb, hH, hthick⟩ := hF.2
  -- An early critical image at the stipulated distance costs at least T.
  let T := l * Real.log (1 + η / H)
  have hT : 0 < T := mul_pos hl (Real.log_pos (by linarith [div_pos hη hH]))
  let a := min k₀ (min (1 / C) (min (T / (2 * C)) (ε / (2 * D))))
  have ha : 0 < a := lt_min hk₀ (lt_min (div_pos one_pos hC)
    (lt_min (div_pos hT (by positivity)) (div_pos hε (by positivity))))
  have ha₀ : a ≤ k₀ := min_le_left _ _
  have ha₁ : a ≤ 1 / C := (min_le_right _ _).trans (min_le_left _ _)
  have ha₂ : a ≤ T / (2 * C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha₃ : a ≤ ε / (2 * D) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCa : C * a ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp ha₁
  have hCaT : C * a < T := by
    have := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp ha₂
    linarith
  refine ⟨a, ha, ?_⟩
  intro N U h hU m s hc i hi
  have hUi : U i.val ∈ F := hU (mem_range_self _)
  have hU₀ : U 0 ∈ F := hU (mem_range_self _)
  have hx := h.mem_level i
  have hx₀ : h.mark 0 ∈ U 0 := h.mem_level 0
  have hρ := radius_positive (thick_hyperbolic hF hUi) hx
  obtain ⟨p, _, _, hp, _⟩ := rat_exists_two_critical h.degree_ge_two f
  rw [critical_dist_eq, Metric.le_infDist ⟨p, hp⟩]
  intro y hy
  rw [history_dist_eq]
  by_contra! hnear
  change DiskSpec.sphericalDist (h.mark i) y < a * CoverdefsSpec.coveringRadius (U i.val) (h.mark i) at hnear
  let c : HistoryCriticalPoint f := ⟨y, hy⟩
  obtain ⟨hsub, hdiam⟩ := hsmall (U i.val) hUi (h.mark i) hx a ha ha₀
  have hxm : h.mark i ∈ DiskSpec.sphericalDisk (h.mark i) (a * CoverdefsSpec.coveringRadius (U i.val) (h.mark i)) := by
    change DiskSpec.sphericalDist (h.mark i) (h.mark i) < _
    rw [← history_dist_eq, dist_self]
    positivity
  have hym : y ∈ DiskSpec.sphericalDisk (h.mark i) (a * CoverdefsSpec.coveringRadius (U i.val) (h.mark i)) := by
    change DiskSpec.sphericalDist (h.mark i) y < _
    exact hnear
  have hyU : y ∈ U i.val := connectedComponentIn_subset _ _ (hsub hym)
  have hdist : CoverdefsSpec.hyperbolicDistance (U i.val) (h.mark i) y ≤ ENNReal.ofReal (C * a) :=
    hdiam _ hxm _ hym
  rcases lt_or_ge (i.val : ℕ∞) (m c) with hearly | hlate
  · let g := RatdefsSpec.ratIterate f i.val
    have hmap : MapsTo g (U i.val) (U 0) := by
      rw [h.system.2.1 i.val]
      exact fun _ hz => hz
    have hg : Holomorphic (M := .sphere) (N := .sphere) (U i.val) g :=
      holomorphic_restrict (iterate_holomorphic f _) (hthick _ hUi).1 (subset_univ _)
    have hsp := distance_contract (M := .sphere) (N := .sphere)
      (thick_hyperbolic hF hUi) (thick_hyperbolic hF hU₀) hg hmap _ hx _ hyU
    change CoverdefsSpec.hyperbolicDistance (U 0) (g (h.mark i)) (g y) ≤ _ at hsp
    have hmark : g (h.mark i) = h.mark 0 := history_mark_iterate h i
    rw [hmark] at hsp
    have hendpoint := hsp.trans hdist
    have hcomponent : g y ∈ connectedComponentIn (U 0) (h.mark 0) := by
      by_contra hn
      have htop : CoverdefsSpec.hyperbolicDistance (U 0) (h.mark 0) (g y) = ⊤ := by
        simp [CoverdefsSpec.hyperbolicDistance, chartLengthDistance, hn]
      rw [htop] at hendpoint
      exact (not_le_of_gt ENNReal.ofReal_lt_top) hendpoint
    have hδ := boundary_pos (hthick _ hU₀).1 (thick_compl_nonempty hF hU₀) hx₀
    have hδy := boundary_pos (hthick _ hU₀).1 (thick_compl_nonempty hF hU₀) (hmap hyU)
    have hd := hlog _ hU₀ _ hx₀ _ hcomponent
    have hsep := (hc.2.2 i hi c).1 hearly
    change η * CoverdefsSpec.coveringRadius (U 0) (h.mark 0) ≤ DiskSpec.sphericalDist (g y) (h.mark 0) at hsep
    rw [← history_dist_eq, dist_comm, history_dist_eq] at hsep
    have hmin : min (CoverdefsSpec.boundaryDistance (U 0) (h.mark 0)) (CoverdefsSpec.boundaryDistance (U 0) (g y))
        ≤ H * CoverdefsSpec.coveringRadius (U 0) (h.mark 0) :=
      (min_le_left _ _).trans ((hthick _ hU₀).2 _ hx₀).2
    have harg : η / H ≤ DiskSpec.sphericalDist (h.mark 0) (g y) /
        min (CoverdefsSpec.boundaryDistance (U 0) (h.mark 0)) (CoverdefsSpec.boundaryDistance (U 0) (g y)) := by
      apply (div_le_div_iff₀ hH (lt_min hδ hδy)).mpr
      calc
        η * min _ _ ≤ η * (H * CoverdefsSpec.coveringRadius (U 0) (h.mark 0)) :=
          mul_le_mul_of_nonneg_left hmin hη.le
        _ = (η * CoverdefsSpec.coveringRadius (U 0) (h.mark 0)) * H := by ring
        _ ≤ DiskSpec.sphericalDist (h.mark 0) (g y) * H := mul_le_mul_of_nonneg_right hsep hH.le
    have hle : ENNReal.ofReal T ≤ CoverdefsSpec.hyperbolicDistance (U 0) (h.mark 0) (g y) := by
      apply le_trans (ENNReal.ofReal_le_ofReal ?_) hd
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith [div_pos hη hH]) (add_le_add_right harg 1)) hl.le
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hT).mpr hCaT)) (hle.trans hendpoint)
  · have hbound := (hc.2.2 i hi c).2 hlate
    have hcompare := (hcomp _ hUi _ hx _ hyU
      (hdist.trans (ENNReal.ofReal_le_ofReal hCa))).1
    change ε * (s c).val ≤ DiskSpec.sphericalDist (h.mark i) y ∧
      CoverdefsSpec.coveringRadius (U i.val) y ≤ (s c).val at hbound
    have hs : CoverdefsSpec.coveringRadius (U i.val) (h.mark i) ≤ D * (s c).val :=
      hcompare.trans (mul_le_mul_of_nonneg_left hbound.2 hD.le)
    have haD := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp ha₃
    have hscale := mul_le_mul_of_nonneg_left hs ha.le
    have hunit := mul_le_mul_of_nonneg_right haD (s c).property.le
    have hpos := mul_pos (mul_pos ha hD) (s c).property
    nlinarith [hbound.1]

open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
open private coordinate_distance_limit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private density_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

private theorem ratChartFactor {d : ℕ} (f : Rat d) (p : S) :
    ∃ c : Model.sphere.Chart, p ∈ (chart c).source ∧ ∃ g : S → ℝ,
      ContinuousAt g p ∧ 0 < g p ∧
      ∀ᶠ x in 𝓝 p, DiskSpec.sphereSphericalDeriv f.val x =
        ‖chart c x - chart c p‖ ^ (DegreeDefsSpec.localDegree f.val p - 1) * g x := by
  let c := chosenChart .sphere p
  let k := chosenChart .sphere (f.val p)
  have hc := Germs.chart_valid .sphere p
  have hk := Germs.chart_valid .sphere (f.val p)
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hg := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f.val).mp hf).2 p (mem_univ p)
  have hA := (analytic_germ.mp (hg.2 c k hc hk)).deriv
  have ho := (Germs.derivative_order c k hf (rat_componentwiseNonconstant f)
    (mem_univ p) hc hk).1
  obtain ⟨G, hG, hGne, he⟩ := hA.analyticOrderAt_eq_natCast.mp ho
  let g : S → ℝ := fun x => ‖G (chart c x)‖ * density .sphere (chart k (f.val x)) /
    density .sphere (chart c x)
  have hcC := chart_continuous c hc
  have hkC := (chart_continuous k hk).comp hg.1
  have hden := (density_continuous .sphere).continuousAt.comp hcC
  have hnum := ((hG.continuousAt.comp hcC).norm).mul
    ((density_continuous .sphere).continuousAt.comp hkC)
  refine ⟨c, hc, g, hnum.div hden (density_pos .sphere _).ne', ?_, ?_⟩
  · exact div_pos (mul_pos (norm_pos_iff.mpr hGne) (density_pos .sphere _))
      (density_pos .sphere _)
  · filter_upwards [hcC.eventually he, (chart_open c).mem_nhds hc,
      hg.1.eventually ((chart_open k).mem_nhds hk)] with x he' hcx hkx
    have hform := Germs.derivative_norm_in_charts c k hf (mem_univ x) hcx hkx
    change DiskSpec.sphereSphericalDeriv f.val x = _ at hform
    change deriv (coordinateMap c k f.val) (chart c x) =
      (chart c x - chart c p) ^ (DegreeDefsSpec.localDegree f.val p - 1) • G (chart c x) at he'
    rw [hform, he', norm_smul, norm_pow]
    simp only [g]
    ring

private theorem ratDerivContinuous {d : ℕ} (f : Rat d) :
    Continuous (DiskSpec.sphereSphericalDeriv f.val) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨c, hc, g, hg, _, he⟩ := ratChartFactor f p
  have hchart := chart_continuous c hc
  have hnorm := (hchart.sub (continuousAt_const (y := chart c p))).norm
  exact ((hnorm.pow _).mul hg).congr (he.mono fun _ h => h.symm)

private theorem ratDerivZeroIff {d : ℕ} (f : Rat d) (p : S) :
    DiskSpec.sphereSphericalDeriv f.val p = 0 ↔ p ∈ DegreeDefsSpec.criticalSet univ f.val := by
  let c := chosenChart .sphere p
  let k := chosenChart .sphere (f.val p)
  have hc := Germs.chart_valid .sphere p
  have hk := Germs.chart_valid .sphere (f.val p)
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hform := Germs.derivative_norm_in_charts c k hf (mem_univ p) hc hk
  change DiskSpec.sphereSphericalDeriv f.val p = _ at hform
  rw [hform]
  change _ ↔ p ∈ GermSpec.criticalPoints (M := .sphere) (N := .sphere) univ f.val
  rw [(Germs.derivative_order c k hf (rat_componentwiseNonconstant f) (mem_univ p) hc hk).2]
  simp [(density_pos .sphere (chart c p)).ne', (density_pos .sphere (chart k (f.val p))).ne']

private theorem chartDistanceCompare (c : Model.sphere.Chart) {p : S}
    (hc : p ∈ (chart c).source) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ x in 𝓝 p,
      l * dist x p ≤ ‖chart c x - chart c p‖ ∧
      ‖chart c x - chart c p‖ ≤ u * dist x p := by
  let ρ := density .sphere (chart c p)
  have hρ : 0 < ρ := density_pos .sphere _
  have hlim := coordinate_distance_limit c (F := id) (a := chart c p) differentiableAt_id
  simp only [deriv_id, norm_one, one_mul, id_eq] at hlim
  have hbounds : ∀ᶠ z in 𝓝[≠] chart c p, ρ / 2 <
      distance .sphere ((chart c).symm z) ((chart c).symm (chart c p)) / ‖z - chart c p‖ ∧
      distance .sphere ((chart c).symm z) ((chart c).symm (chart c p)) / ‖z - chart c p‖ <
        2 * ρ := hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  refine ⟨1 / (2 * ρ), 2 / ρ, by positivity, by positivity, ?_⟩
  filter_upwards [(chart_continuous c hc).eventually (eventually_nhdsWithin_iff.mp hbounds),
    (chart_open c).mem_nhds hc] with x hx hcx
  by_cases he : x = p
  · subst x
    simp
  have hne : chart c x ≠ chart c p := fun h => he ((chart c).injOn hcx hc h)
  have hn : 0 < ‖chart c x - chart c p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  specialize hx (show chart c x ∈ ({chart c p} : Set ℂ)ᶜ from hne)
  rw [(chart c).left_inv hcx, (chart c).left_inv hc] at hx
  change ρ / 2 < DiskSpec.sphericalDist x p / _ ∧ DiskSpec.sphericalDist x p / _ < 2 * ρ at hx
  rw [← history_dist_eq] at hx
  have hlo := (lt_div_iff₀ hn).mp hx.1
  have hhi := (div_lt_iff₀ hn).mp hx.2
  constructor
  · rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hρ).mpr (by nlinarith)

private theorem ratDerivNearCritical {d : ℕ} (f : Rat d) (p : S) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ x in 𝓝 p,
      l * dist x p ^ (DegreeDefsSpec.localDegree f.val p - 1) ≤ DiskSpec.sphereSphericalDeriv f.val x ∧
      DiskSpec.sphereSphericalDeriv f.val x ≤ u * dist x p ^ (DegreeDefsSpec.localDegree f.val p - 1) := by
  -- Fix the charts at the reference point for both the analytic factor and the metric.
  obtain ⟨c, hc, g, hg, hgp, he⟩ := ratChartFactor f p
  obtain ⟨l, u, hl, hu, hdist⟩ := chartDistanceCompare c hc
  let n := DegreeDefsSpec.localDegree f.val p - 1
  have hgb : ∀ᶠ x in 𝓝 p, g p / 2 < g x ∧ g x < 2 * g p :=
    hg.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  refine ⟨l ^ n * (g p / 2), u ^ n * (2 * g p), by positivity, by positivity, ?_⟩
  filter_upwards [hdist, hgb, he] with x hdx hgx hex
  rw [hex]
  change l ^ n * (g p / 2) * dist x p ^ n ≤ _ ∧ _ ≤ u ^ n * (2 * g p) * dist x p ^ n
  rw [mul_right_comm (l ^ n), mul_right_comm (u ^ n), ← mul_pow, ← mul_pow]
  exact ⟨mul_le_mul (pow_le_pow_left₀ (by positivity) hdx.1 _)
      hgx.1.le (by positivity) (by positivity),
    mul_le_mul (pow_le_pow_left₀ (by positivity) hdx.2 _)
      hgx.2.le (by linarith [hgx.1]) (pow_nonneg (mul_nonneg hu.le dist_nonneg) _)⟩

private theorem ratDerivNonneg {d : ℕ} (f : Rat d) (p : S) :
    0 ≤ DiskSpec.sphereSphericalDeriv f.val p :=
  derivativeNorm_nonneg (M := .sphere) (N := .sphere) f.val p

theorem ratDerivativeBoundAtScale : HiRatiosSpec.ratDerivativeBoundAtScale_type := by
  intro d f hd a L ha hL
  by_contra! h
  have hbad (n : ℕ) := h ((n : ℝ) + 1) (by positivity)
  choose x y r hr hclear hdist hfail using hbad
  let D := DiskSpec.sphereSphericalDeriv f.val
  obtain ⟨⟨p, q⟩, _, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => (x n, y n)) (fun _ => mem_univ _)
  have hx : Tendsto (x ∘ ψ) atTop (𝓝 p) := by simpa only [Function.comp_def] using (continuous_fst.tendsto (p, q)).comp hlim
  have hy : Tendsto (y ∘ ψ) atTop (𝓝 q) := by simpa only [Function.comp_def] using (continuous_snd.tendsto (p, q)).comp hlim
  have hDx := (ratDerivContinuous f).continuousAt.tendsto.comp hx
  have hDy := (ratDerivContinuous f).continuousAt.tendsto.comp hy
  have hlarge (b : ℝ) : ∀ᶠ n in atTop, b < (ψ n : ℝ) + 1 := by
    obtain ⟨k, hk⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop k] with n hn
    have hkn : (k : ℝ) ≤ ψ n := by exact_mod_cast hn.trans (hψ.id_le n)
    linarith
  -- An unbounded derivative quotient can only occur at a critical limit.
  have hzero : D p = 0 := by
    by_contra hne
    have hp : 0 < D p := lt_of_le_of_ne (ratDerivNonneg f p) (Ne.symm hne)
    let b := D q + 1
    have hb : 0 < b := by dsimp [b, D]; linarith [ratDerivNonneg f q]
    have hlo : ∀ᶠ n in atTop, D p / 2 < D (x (ψ n)) :=
      hDx.eventually (Ioi_mem_nhds (by linarith))
    have hhi : ∀ᶠ n in atTop, D (y (ψ n)) < b :=
      hDy.eventually (Iio_mem_nhds (by dsimp [b]; linarith))
    have hfalse : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hlo, hhi, hlarge (b / (D p / 2))] with n hlo hhi hbig
      have hb' := (div_lt_iff₀ (show 0 < D p / 2 by positivity)).mp hbig
      exact (not_lt_of_ge ((le_of_lt hb').trans
        (mul_le_mul_of_nonneg_left hlo.le (by positivity))))
        ((hfail (ψ n)).trans hhi)
    exact hfalse.exists.choose_spec
  have hpCrit := (ratDerivZeroIff f p).mp hzero
  let K := 1 + L / a
  have hK : 0 < K := by dsimp [K]; positivity
  have hclose (n : ℕ) : dist (y n) p ≤ K * dist (x n) p := by
    have hrad : a * r n ≤ dist (x n) p := by
      simpa only [critical_dist_eq] using (hclear n).trans
        (show DiskSpec.sphericalDistToSet (x n) (DegreeDefsSpec.criticalSet univ f.val) ≤ dist (x n) p by
          rw [critical_dist_eq]
          exact Metric.infDist_le_dist_of_mem hpCrit)
    have hxy : dist (x n) (y n) ≤ L * r n := by simpa only [history_dist_eq] using hdist n
    calc
      dist (y n) p ≤ dist (y n) (x n) + dist (x n) p := dist_triangle _ _ _
      _ ≤ L * r n + dist (x n) p := by rw [dist_comm (y n)]; linarith
      _ ≤ K * dist (x n) p := by
        have hrad' : r n ≤ dist (x n) p / a := (le_div_iff₀ ha).mpr (by rwa [mul_comm])
        have hh := mul_le_mul_of_nonneg_left hrad' hL
        dsimp [K]
        calc
          L * r n + dist (x n) p ≤ L * (dist (x n) p / a) + dist (x n) p :=
            add_le_add_left hh _
          _ = _ := by ring
  have hqp : q = p := by
    have hle := le_of_tendsto_of_tendsto (hy.dist tendsto_const_nhds)
      (tendsto_const_nhds.mul (hx.dist (tendsto_const_nhds (x := p))))
      (Eventually.of_forall fun n => hclose (ψ n))
    simpa using hle
  subst q
  obtain ⟨l, u, hl, hu, hpow⟩ := ratDerivNearCritical f p
  let e := DegreeDefsSpec.localDegree f.val p - 1
  let B := u * K ^ e / l
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hx.eventually hpow, hy.eventually hpow, hlarge B] with n hxn hyn hn
    have hcomparison : D (y (ψ n)) ≤ B * D (x (ψ n)) := by
      calc
        D (y (ψ n)) ≤ u * dist (y (ψ n)) p ^ e := hyn.2
        _ ≤ u * (K * dist (x (ψ n)) p) ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hclose _) _) hu.le
        _ = B * (l * dist (x (ψ n)) p ^ e) := by
          rw [mul_pow]
          dsimp only [B]
          field_simp
        _ ≤ B * D (x (ψ n)) := mul_le_mul_of_nonneg_left hxn.1 (by dsimp [B]; positivity)
    exact (not_lt_of_ge (hcomparison.trans
      (mul_le_mul_of_nonneg_right hn.le (ratDerivNonneg f _)))) (hfail (ψ n))
  exact hfalse.exists.choose_spec

-- The metric derivative controls right slopes of distance from the initial image.
private theorem image_distance_le {f : S → S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f) {x y : S} {B : ℝ}
    (hB : ∀ z, dist x z ≤ dist x y → DiskSpec.sphereSphericalDeriv f z ≤ B) :
    dist (f x) (f y) ≤ B * dist x y := by
  let b := dist x y
  have hb : 0 ≤ b := dist_nonneg
  obtain ⟨γ, hγ0, hγb, hγ⟩ := sphericalGeodesic x y
  rw [← history_dist_eq] at hγb hγ
  have hγd (s : ℝ) (hs : s ∈ Icc 0 b) (t : ℝ) (ht : t ∈ Icc 0 b) :
      dist (γ s) (γ t) = dist s t := by
    rw [Real.dist_eq, history_dist_eq]
    exact hγ s hs t ht
  have hγL : LipschitzOnWith 1 γ (Icc 0 b) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht => by rw [hγd s hs t ht]; simp
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f).mp hf).2 z (mem_univ z) |>.1
  let F : ℝ → ℝ := fun t => dist (f (γ t)) (f x)
  have hF : ContinuousOn F (Icc 0 b) :=
    continuous_dist.comp_continuousOn
      ((hfc.comp_continuousOn hγL.continuousOn).prodMk continuousOn_const)
  have hF0 : F 0 ≤ B * 0 := by simp [F, hγ0]
  have hbd : ∀ t ∈ Ico 0 b, ∀ R, B < R → ∃ᶠ s in 𝓝[>] t, slope F t s < R := by
    intro t ht R hBR
    have ht' : t ∈ Icc 0 b := ⟨ht.1, ht.2.le⟩
    have hmem : ∀ᶠ s in 𝓝[>] t, s ∈ Ioc t b :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds ht.2))
    have hγlim : Tendsto γ (𝓝[>] t) (𝓝[≠] γ t) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hwithin : Tendsto id (𝓝[>] t) (𝓝[Icc 0 b] t) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
            (show Tendsto id (𝓝[>] t) (𝓝 t) from nhdsWithin_le_nhds)
            (hmem.mono fun s hs => ⟨ht.1.trans hs.1.le, hs.2⟩)
        have hγcont : Tendsto γ (𝓝[Icc 0 b] t) (𝓝 (γ t)) := hγL.continuousOn t ht'
        exact hγcont.comp hwithin
      · filter_upwards [hmem] with s hs
        have hs' : s ∈ Icc 0 b := ⟨ht.1.trans hs.1.le, hs.2⟩
        show γ s ≠ γ t
        intro he
        have hh := hγd s hs' t ht'
        rw [he, dist_self, eq_comm, dist_eq_zero] at hh
        exact hs.1.ne hh.symm
    have hdx : dist x (γ t) ≤ dist x y := by
      calc
        dist x (γ t) = dist (γ 0) (γ t) := by rw [hγ0]
        _ = t := by
          rw [hγd 0 ⟨le_rfl, hb⟩ t ht', Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1]
        _ ≤ dist x y := ht.2.le
    have hlim := (Germs.derivative_norm_distance_limit hf (mem_univ (γ t))).comp hγlim
    have hlim' : ∀ᶠ s in 𝓝[>] t,
        dist (f (γ s)) (f (γ t)) / dist (γ s) (γ t) < R := by
      have hBR' : derivativeNorm (M := .sphere) (N := .sphere) f (γ t) < R :=
        (hB _ hdx).trans_lt hBR
      change Tendsto (fun s =>
        DiskSpec.sphericalDist (f (γ s)) (f (γ t)) / DiskSpec.sphericalDist (γ s) (γ t))
        (𝓝[>] t) (𝓝 (derivativeNorm (M := .sphere) (N := .sphere) f (γ t))) at hlim
      simpa only [← history_dist_eq] using hlim.eventually (Iio_mem_nhds hBR')
    apply Filter.Eventually.frequently
    filter_upwards [hlim', hmem] with s hs hs'
    have hsI : s ∈ Icc 0 b := ⟨ht.1.trans hs'.1.le, hs'.2⟩
    rw [hγd s hsI t ht', Real.dist_eq, abs_of_pos (sub_pos.mpr hs'.1)] at hs
    rw [slope_def_field]
    apply lt_of_le_of_lt _ hs
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hs'.1.le)
    dsimp [F]
    linarith [dist_triangle (f (γ s)) (f (γ t)) (f x)]
  have hMean := image_le_of_liminf_slope_right_le_deriv_boundary hF hF0
    (continuousOn_const.mul continuousOn_id) (B' := fun _ => B)
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul B).hasDerivWithinAt) hbd
    (x := b) ⟨hb, le_rfl⟩
  change γ b = y at hγb
  simpa only [F, hγb, dist_comm (f y)] using hMean

theorem historyStepRadiusRatio : HiRatiosSpec.historyStepRadiusRatio_type := by
  intro d f hd F hF a ha
  obtain ⟨l, H, hl, hH, hthick⟩ := hF.2
  obtain ⟨C, hC, hbound⟩ := ratDerivativeBoundAtScale f hd a H ha hH.le
  let β := min (1 / 2) (l / (C * H))
  refine ⟨β, ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro U V hU hV he x hx hsep
  have hmaps : MapsTo f.val U V := by
    rw [he]
    exact fun _ hz => hz
  have hxV := hmaps hx
  have hUh := thick_hyperbolic hF hU
  have hVh := thick_hyperbolic hF hV
  have hρ := radius_positive hUh hx
  have hρV := radius_positive hVh hxV
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hfu : Holomorphic (M := .sphere) (N := .sphere) U f.val :=
    holomorphic_restrict hf (hthick _ hU).1 (subset_univ _)
  have hupper := coveringRadius_comp_le (M := .sphere) (N := .sphere)
    hUh hVh hfu hmaps x hx
  obtain ⟨y, hy, hdist⟩ := ((hthick _ hU).1.isClosed_compl.isCompact).exists_infDist_eq_dist
    (thick_compl_nonempty hF hU) x
  rw [← boundary_eq_infDist] at hdist
  have hyV : f.val y ∈ Vᶜ := by
    intro hy'
    apply hy
    rw [he]
    exact hy'
  have hdistf := image_distance_le hf (x := x) (y := y)
    (B := C * DiskSpec.sphereSphericalDeriv f.val x) (fun z hz =>
      hbound x z _ hρ hsep (by
        rw [← history_dist_eq]
        exact hz.trans (hdist ▸ ((hthick _ hU).2 x hx).2)))
  have hD := ratDerivNonneg f x
  have hlo : l * CoverdefsSpec.coveringRadius V (f.val x) ≤
      (C * H) * (CoverdefsSpec.coveringRadius U x * DiskSpec.sphereSphericalDeriv f.val x) := by
    calc
      l * CoverdefsSpec.coveringRadius V (f.val x) ≤ CoverdefsSpec.boundaryDistance V (f.val x) :=
        ((hthick _ hV).2 _ hxV).1
      _ ≤ dist (f.val x) (f.val y) := by
        rw [boundary_eq_infDist]
        exact Metric.infDist_le_dist_of_mem hyV
      _ ≤ (C * DiskSpec.sphereSphericalDeriv f.val x) * dist x y := hdistf
      _ ≤ (C * DiskSpec.sphereSphericalDeriv f.val x) * (H * CoverdefsSpec.coveringRadius U x) :=
        mul_le_mul_of_nonneg_left (hdist ▸ ((hthick _ hU).2 x hx).2) (by positivity)
      _ = _ := by ring
  change β ≤ _ / CoverdefsSpec.coveringRadius V (f.val x) ∧ _ / CoverdefsSpec.coveringRadius V (f.val x) ≤ 1
  constructor
  · apply (min_le_right _ _).trans
    apply (div_le_div_iff₀ (by positivity : 0 < C * H) hρV).mpr
    linarith
  · apply (div_le_one hρV).mpr
    change DiskSpec.sphereSphericalDeriv f.val x * CoverdefsSpec.coveringRadius U x ≤
      CoverdefsSpec.coveringRadius V (f.val x) at hupper
    simpa only [mul_comm] using hupper

theorem historyWidthRatios : HiRatiosSpec.historyWidthRatios_type := by
  intro d f F hF η ε hη hε
  by_cases hd : 2 ≤ d
  · obtain ⟨a, ha, hclear⟩ := historyCriticalClearance f F hF η ε hη hε
    obtain ⟨β, hβ, hratio⟩ := historyStepRadiusRatio f hd F hF a ha
    refine ⟨β, hβ, ?_⟩
    intro N U h hU m s hc
    have hq (i : Fin N) :
        β ≤ HistorySpec.historyRadius h i.succ * DiskSpec.sphereSphericalDeriv f.val (h.mark i.succ) /
          HistorySpec.historyRadius h i.castSucc ∧
        HistorySpec.historyRadius h i.succ * DiskSpec.sphereSphericalDeriv f.val (h.mark i.succ) /
          HistorySpec.historyRadius h i.castSucc ≤ 1 := by
      have hsep := hclear h hU m s hc i.succ (by simp)
      have hr := hratio (hU (mem_range_self (i.val + 1))) (hU (mem_range_self i.val))
        (history_preimage h i.val) _ (h.mem_level i.succ) hsep
      change β ≤
        CoverdefsSpec.coveringRadius (U (i.val + 1)) (h.mark i.succ) *
          DiskSpec.sphereSphericalDeriv f.val (h.mark i.succ) /
            CoverdefsSpec.coveringRadius (U i.val) (h.mark i.castSucc) ∧
        CoverdefsSpec.coveringRadius (U (i.val + 1)) (h.mark i.succ) *
          DiskSpec.sphereSphericalDeriv f.val (h.mark i.succ) /
            CoverdefsSpec.coveringRadius (U i.val) (h.mark i.castSucc) ≤ 1
      simpa only [history_step_value h i] using hr
    have hρ (i : Fin (N + 1)) : 0 < HistorySpec.historyRadius h i :=
      radius_positive (thick_hyperbolic hF (hU (mem_range_self i.val))) (h.mem_level i)
    have hrec (i : Fin N) : HistorySpec.historyWidth h i.succ =
        (HistorySpec.historyRadius h i.succ * DiskSpec.sphereSphericalDeriv f.val (h.mark i.succ) /
          HistorySpec.historyRadius h i.castSucc) * HistorySpec.historyWidth h i.castSucc := by
      have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
      have hchain := Germs.derivative_norm_comp hf (iterate_holomorphic f i.val)
        (mapsTo_univ _ _) (mem_univ (h.mark i.succ))
      change DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (i.val + 1)) (h.mark i.succ) =
        DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f i.val) (f.val (h.mark i.succ)) *
        DiskSpec.sphereSphericalDeriv f.val (h.mark i.succ) at hchain
      rw [history_step_value h i] at hchain
      change HistorySpec.historyRadius h i.succ * DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (i.val + 1)) _ =
        _ * (HistorySpec.historyRadius h i.castSucc * DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f i.val) _)
      rw [hchain]
      field_simp [(hρ i.castSucc).ne']
    have hpos (i : Fin (N + 1)) : 0 < HistorySpec.historyWidth h i := by
      refine Fin.induction ?_ ?_ i
      · rw [historyWidth_zero]
        exact hρ 0
      · intro j hj
        rw [hrec j]
        exact mul_pos (hβ.1.trans_le (hq j).1) hj
    refine ⟨hpos, fun i => ?_⟩
    rw [hrec i, mul_div_cancel_right₀ _ (hpos i.castSucc).ne']
    exact hq i
  · refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
    intro N U h
    exact (hd h.degree_ge_two).elim

end YeChenII
