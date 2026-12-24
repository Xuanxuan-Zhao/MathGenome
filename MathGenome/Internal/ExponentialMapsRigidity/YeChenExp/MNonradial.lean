import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNonradial
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseCollapse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NullEscape
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Lebesgue
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MInverseRadius
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.Mul

noncomputable section

open D12Complex Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology InnerProductSpace

namespace YeChenExp

abbrev IsRadial := Specs.YeChenExp.MNonradial.IsRadial
abbrev HasBoundedInverseDisks := Specs.YeChenExp.MNonradial.HasBoundedInverseDisks

private abbrev chordalDisk (w : ℂ) (δ : ℝ) :=
  {z : ℂ | chordal (sphereFinite z) (sphereFinite w) < δ}

private abbrev chordalWeight (z : ℂ) := Real.sqrt (1 + ‖z‖ ^ 2)

private theorem weight_sq (z : ℂ) : chordalWeight z ^ 2 = 1 + ‖z‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem one_le_weight (z : ℂ) : 1 ≤ chordalWeight z := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖z‖))

private theorem weight_pos (z : ℂ) : 0 < chordalWeight z :=
  zero_lt_one.trans_le (one_le_weight z)

private theorem chordal_to_infty (z : ℂ) :
    Chordal.chordal (sphereFinite z) sphereInfty = 1 / chordalWeight z :=
  (Chordal.chordal_infty.2 z).1

private theorem infty_to_chordal (z : ℂ) :
    Chordal.chordal sphereInfty (sphereFinite z) = 1 / chordalWeight z :=
  (Chordal.chordal_infty.2 z).2

private theorem isOpen_chordalDisk (w : ℂ) (δ : ℝ) : IsOpen (chordalDisk w δ) := by
  have h : Continuous (fun z : ℂ =>
      ‖z - w‖ / (chordalWeight z * chordalWeight w)) :=
    (continuous_id.sub continuous_const).norm.div
      ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).mul
        continuous_const) (fun z => (mul_pos (weight_pos z) (weight_pos w)).ne')
  change IsOpen {z | Chordal.chordal (sphereFinite z) (sphereFinite w) < δ}
  simpa only [Chordal.chordal_finite] using isOpen_lt h (continuous_const (y := δ))

private theorem mem_chordalDisk_self (w : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    w ∈ chordalDisk w δ := by
  change Chordal.chordal (sphereFinite w) (sphereFinite w) < δ
  rwa [Chordal.chordal_self]

private theorem convex_chordalDisk (w : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hInf : δ ≤ chordal sphereInfty (sphereFinite w)) : Convex ℝ (chordalDisk w δ) := by
  let k := δ ^ 2 * (1 + ‖w‖ ^ 2)
  have hk : k ≤ 1 := by
    have hdiv : δ ≤ 1 / chordalWeight w := hInf
    have h := (le_div_iff₀ (weight_pos w)).mp hdiv
    have hs : (δ * chordalWeight w) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, weight_sq] at hs
    simpa [k] using hs
  have hEq : chordalDisk w δ =
      {z | (1 - k) * ‖z‖ ^ 2 - 2 * ⟪z, w⟫_ℝ < k - ‖w‖ ^ 2} := by
    ext z
    change Chordal.chordal (sphereFinite z) (sphereFinite w) < δ ↔ _
    rw [Chordal.chordal_finite, div_lt_iff₀ (mul_pos (weight_pos z) (weight_pos w))]
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ δ * (chordalWeight z * chordalWeight w))]
    rw [mul_pow, mul_pow, weight_sq, weight_sq, norm_sub_sq_real]
    change _ ↔ (1 - k) * ‖z‖ ^ 2 - 2 * ⟪z, w⟫_ℝ < k - ‖w‖ ^ 2
    dsimp only [k]
    constructor <;> intro h <;> nlinarith only [h]
  rw [hEq]
  have hsq : ConvexOn ℝ univ (fun z : ℂ => ‖z‖ ^ 2) :=
    (convexOn_univ_norm (E := ℂ)).pow (fun z _ => norm_nonneg z) 2
  have hlin : ConvexOn ℝ univ (fun z : ℂ => -(2 * ⟪z, w⟫_ℝ)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
    exact le_of_eq (by ring)
  have hconv := ((hsq.smul (sub_nonneg.mpr hk)).add hlin).convex_lt (k - ‖w‖ ^ 2)
  simpa only [sep_univ, Pi.add_apply, smul_eq_mul, sub_eq_add_neg] using hconv

private theorem ball_subset_chordalDisk (w : ℂ) (δ : ℝ) :
    ball w δ ⊆ chordalDisk w δ := by
  intro z hz
  change Chordal.chordal (sphereFinite z) (sphereFinite w) < δ
  rw [Chordal.chordal_finite]
  exact (div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
    (one_le_weight z) (one_le_weight w))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)

private theorem norm_le_of_chordal_infty {w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hInf : δ ≤ chordal sphereInfty (sphereFinite w)) : ‖w‖ ≤ 1 / δ := by
  change Chordal.chordal sphereInfty (sphereFinite w) ≥ δ at hInf
  rw [infty_to_chordal] at hInf
  have h := (le_div_iff₀ (weight_pos w)).mp hInf
  have hle : chordalWeight w ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using h)
  exact (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)).trans hle

private theorem spherical_subdisks {R r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ w : ℂ, ‖w‖ ≤ R →
      δ ≤ chordal sphereInfty (sphereFinite w) ∧ chordalDisk w δ ⊆ ball w r := by
  let a := 1 / Real.sqrt (1 + (max R 0) ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  let δ := min (a / 2) (r * (a / 2 * a))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have haw : a ≤ 1 / chordalWeight w := by
    apply one_div_le_one_div_of_le (weight_pos w)
    apply Real.sqrt_le_sqrt
    have h := hw.trans (le_max_left R 0)
    gcongr
  refine ⟨(min_le_left _ _).trans ((half_le_self ha.le).trans
    (haw.trans_eq (infty_to_chordal w).symm)), ?_⟩
  intro z hz
  change Chordal.chordal (sphereFinite z) (sphereFinite w) < δ at hz
  have htri : Chordal.chordal (sphereFinite w) sphereInfty ≤
      Chordal.chordal (sphereFinite z) (sphereFinite w) +
      Chordal.chordal (sphereFinite z) sphereInfty := by
    simp only [Chordal.chordal_half_chord]
    have := dist_triangle (Chordal.stereographic (sphereFinite w))
      (Chordal.stereographic (sphereFinite z)) (Chordal.stereographic sphereInfty)
    rw [dist_comm (Chordal.stereographic (sphereFinite w))
      (Chordal.stereographic (sphereFinite z))] at this
    linarith
  rw [chordal_to_infty, chordal_to_infty] at htri
  have haz : a / 2 ≤ 1 / chordalWeight z := by
    have := hz.trans_le (min_le_left (a / 2) (r * (a / 2 * a)))
    linarith
  rw [Chordal.chordal_finite] at hz
  have hprod : a / 2 * a ≤ 1 / (chordalWeight z * chordalWeight w) := by
    rw [← one_div_mul_one_div]
    exact mul_le_mul haz haw ha.le (by positivity)
  have hbound := (hz.trans_le (min_le_right (a / 2) (r * (a / 2 * a)))).trans_le
    (mul_le_mul_of_nonneg_left hprod hr.le)
  rw [mul_one_div] at hbound
  simpa only [mem_ball, dist_eq_norm] using
    (div_lt_div_iff_of_pos_right (mul_pos (weight_pos z) (weight_pos w))).mp hbound

private theorem restrict_inverse {F g : ℂ → ℂ} {U V : Set ℂ} (hV : IsOpen V)
    (hsub : V ⊆ U) (hg : UnivalentOn U g) (hi : RightInvOn g F U) :
    UnivalentOn V g ∧ RightInvOn g F V :=
  ⟨⟨⟨hV, fun z hz => hg.1.2 z (hsub hz)⟩, hg.2.mono hsub⟩,
    fun _ hz => hi (hsub hz)⟩

private theorem inverse_image_eq_component {F g : ℂ → ℂ} {U : Set ℂ} {x : ℂ}
    (hF : Continuous F) (hU : IsPreconnected U) (hx : F x ∈ U)
    (hg : UnivalentOn U g) (hi : RightInvOn g F U) (hmark : g (F x) = x) :
    g '' U = connectedComponentIn (F ⁻¹' U) x := by
  have hdiff : DifferentiableOn ℂ g U := fun z hz => (hg.1.2 z hz).differentiableWithinAt
  have hcont := hdiff.continuousOn
  have hx' : x ∈ g '' U := ⟨F x, hx, hmark⟩
  have hsub : g '' U ⊆ F ⁻¹' U := by
    rintro _ ⟨z, hz, rfl⟩
    change F (g z) ∈ U
    rwa [hi hz]
  have hopen : IsOpen (g '' U) := by
    rcases (hdiff.analyticOnNhd hg.1.1).is_constant_or_isOpen hU with ⟨y, hy⟩ | hopen
    · have hsing : U = {F x} := by
        ext z
        simp only [mem_singleton_iff]
        exact ⟨fun hz => hg.2 hz hx ((hy z hz).trans (hy (F x) hx).symm),
          fun hz => hz ▸ hx⟩
      exact (not_isOpen_singleton (F x) (hsing ▸ hg.1.1)).elim
    · exact hopen U Subset.rfl hg.1.1
  refine ((hU.image g hcont).subset_connectedComponentIn hx' hsub).antisymm ?_
  let V := closure (g '' U) ∩ F ⁻¹' U
  have hV : g '' U ⊆ V := fun _ hz => ⟨subset_closure hz, hsub hz⟩
  have heq : EqOn (g ∘ F) id (g '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [comp_apply, id_eq, hi hz]
  have hcont' : ContinuousOn (g ∘ F) V :=
    hcont.comp hF.continuousOn (fun _ hz => hz.2)
  have hVsub : V ⊆ g '' U := fun z hz =>
    ⟨F z, hz.2, heq.of_subset_closure hcont' continuous_id.continuousOn hV
      inter_subset_left hz⟩
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
  · exact ⟨x, mem_connectedComponentIn hx, hx'⟩
  · exact fun _ hz => hVsub ⟨hz.1, connectedComponentIn_subset _ _ hz.2⟩

theorem radial_iff_bounded_inverse_disks :
    Specs.YeChenExp.MNonradial.radial_iff_bounded_inverse_disks_type := by
  intro c x hx
  change IsRadial c x ↔ HasBoundedInverseDisks c x
  constructor
  · rintro ⟨_, δ, hδ, h⟩
    refine ⟨1 / δ, δ, hδ, fun N => ?_⟩
    obtain ⟨j, hj, g, hInf, hg, hi, hmark, _⟩ := h N
    refine ⟨j, hj, norm_le_of_chordal_infty hδ hInf, g, ?_⟩
    have hg' := restrict_inverse isOpen_ball (ball_subset_chordalDisk ((f c)^[j] x) δ) hg hi
    exact ⟨hg'.1, hg'.2, hmark⟩
  · rintro ⟨R, r, hr, h⟩
    obtain ⟨δ, hδ, hsub⟩ := spherical_subdisks (R := R) hr
    refine ⟨hx, δ, hδ, fun N => ?_⟩
    obtain ⟨j, hj, hb, g, hg, hi, hmark⟩ := h N
    let w := (f c)^[j] x
    have hw := hsub w hb
    have hg' := restrict_inverse (isOpen_chordalDisk w δ) hw.2 hg hi
    have hF : Continuous ((f c)^[j]) :=
      (continuous_const.mul Complex.continuous_exp : Continuous (f c)).iterate j
    refine ⟨j, hj, g, hw.1, hg'.1, hg'.2, hmark, ?_⟩
    exact inverse_image_eq_component hF (convex_chordalDisk w hδ hw.1).isPreconnected
      (mem_chordalDisk_self w hδ) hg'.1 hg'.2 hmark

private theorem inverse_radius_ge_of_branch {c x : ℂ} {j : ℕ} {r : ℝ}
    (hr : 0 < r) {g : ℂ → ℂ} (hg : IsMarkedInverseBranch c j x r g) :
    ENNReal.ofReal r ≤ inverseRadius c j x :=
  le_sSup ⟨r, ⟨hr, g, hg⟩, rfl⟩

private theorem exists_branch_of_lt_inverse_radius {c x : ℂ} {j : ℕ} {r : ℝ}
    (h : ENNReal.ofReal r < inverseRadius c j x) :
    ∃ g, IsMarkedInverseBranch c j x r g := by
  rw [inverseRadius, lt_sSup_iff] at h
  obtain ⟨_, ⟨s, ⟨hs, g, hg, hi, hmark⟩, rfl⟩, hlt⟩ := h
  have hrs := ((ENNReal.ofReal_lt_ofReal_iff hs).mp hlt).le
  have hg' := restrict_inverse isOpen_ball (ball_subset_ball hrs) hg hi
  exact ⟨g, hg'.1, hg'.2, hmark⟩

theorem nonradial_inverse_radius_tendsto_zero :
    Specs.YeChenExp.MNonradial.nonradial_inverse_radius_tendsto_zero_type := by
  intro c x hx hnon n hn hb
  change Tendsto (fun j => inverseRadius c (n j) x) atTop (𝓝 0) ∧
    Tendsto (fun j => truncatedInverseRadius c (n j) x) atTop (𝓝 0)
  suffices h : Tendsto (fun j => inverseRadius c (n j) x) atTop (𝓝 0) by
    exact ⟨h, tendsto_const_nhds.squeeze h (fun _ => bot_le) (fun _ => min_le_right _ _)⟩
  by_contra h
  rw [ENNReal.tendsto_nhds_zero] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  let r := (min ε 1).toReal
  have hfin : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hr := ENNReal.toReal_pos (ne_of_gt (lt_min hε zero_lt_one)) hfin
  have hre : ENNReal.ofReal r ≤ ε := by
    rw [ENNReal.ofReal_toReal hfin]
    exact min_le_left _ _
  apply hnon ((radial_iff_bounded_inverse_disks c x hx).mpr ⟨R, r, hr, ?_⟩)
  intro N
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hn.eventually (eventually_ge_atTop N))
  obtain ⟨j, hj, hbad⟩ := frequently_atTop.mp hfreq K
  exact ⟨n j, hK j hj, hR _ (mem_range_self j),
    exists_branch_of_lt_inverse_radius (hre.trans_lt hbad)⟩

private theorem bounded_inverse_disks_preclude_collapse {c x : ℂ}
    (hb : HasBoundedInverseDisks c x) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      Bornology.IsBounded (range fun j => (f c)^[n j] x) ∧
      ¬Tendsto (fun j => inverseRadius c (n j) x) atTop (𝓝 0) := by
  obtain ⟨R, r, hr, h⟩ := hb
  choose n hn hb using h
  refine ⟨n, tendsto_atTop.mpr (fun N => eventually_atTop.mpr
    ⟨N, fun j hj => hj.trans (hn j)⟩), isBounded_iff_forall_norm_le.mpr
      ⟨R, by rintro _ ⟨j, rfl⟩; exact (hb j).1⟩, ?_⟩
  intro hc
  have hlt := hc.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hr))
  obtain ⟨j, hj⟩ := hlt.exists
  obtain ⟨g, hg⟩ := (hb j).2
  exact (not_lt_of_ge (inverse_radius_ge_of_branch hr hg)) hj

theorem ae_field_nonradial : Specs.YeChenExp.MNonradial.ae_field_nonradial_type := by
  intro c hc μ hμ
  obtain ⟨hMeas, E, hE, _, _, hmod⟩ := hμ.1
  have hbound : ∀ᵐ x ∂planeArea, ‖μ x‖ ≤ 1 := by
    filter_upwards [hmod] with x hx
    change ‖μ x‖ = E.indicator (fun _ => (1 : ℝ)) x at hx
    rw [hx]
    by_cases h : x ∈ E <;> simp [h]
  have hloc : LocallyIntegrable μ planeArea := locallyIntegrable_iff.mpr fun K hK =>
    IntegrableOn.of_bound hK.measure_lt_top hMeas.aestronglyMeasurable.restrict 1
      (ae_restrict_of_ae hbound)
  have hescape : ∀ᵐ x ∂planeArea, ¬Tendsto (fun j : ℕ => ‖(f c)^[j] x‖) atTop atTop := by
    apply ae_iff.mpr
    simp only [not_not]
    exact null_escape c hc
  have hperiod := (eventually_periodic_countable hc).ae_notMem planeArea
  filter_upwards [hmod, ae_lebesgue_point μ hloc, hescape, hperiod, planeArea.ae_ne (0 : ℂ)]
    with x hmodx hLeb hesc hper hx0 hunit
  have hxE : x ∈ E := by
    by_contra h
    have hmodx' : ‖μ x‖ = E.indicator (fun _ => (1 : ℝ)) x := hmodx
    rw [indicator_of_notMem h, hunit] at hmodx'
    exact one_ne_zero hmodx'
  have hLeb' : IsLebesguePoint μ x :=
    ⟨⟨1, zero_lt_one, hloc.integrableOn_isCompact (isCompact_closedBall x 1) |>.mono_set
        ball_subset_closedBall⟩, hLeb⟩
  have hzero := inverse_radius_tendsto_zero c hc μ hμ x hLeb' hunit
  refine ⟨hE hxE, hx0, hesc, ?_, hper, hzero⟩
  intro hrad
  obtain ⟨n, hn, hb, hbad⟩ := bounded_inverse_disks_preclude_collapse
    ((radial_iff_bounded_inverse_disks c x (hE hxE)).mp hrad)
  exact hbad (hzero n hn hb).1

end YeChenExp
