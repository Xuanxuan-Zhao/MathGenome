import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthGrowth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthLocalBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthTailComparison
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthFirst
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped Manifold ContDiff Topology
open Set MeasureTheory Filter TopologicalSpace
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength
namespace IndexGeometry.GEO12.LengthFirst
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {b t T : ℝ} {p x : M}

lemma gradient_contact (h : Closed M) (k : RiemannianMetric M) {f F : M → ℝ} {r : ℝ}
    (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f x)
    (hF : MDifferentiableAt M.model 𝓘(ℝ, ℝ) F x)
    (he : F x = r * f x) (hle : ∀ᶠ y in 𝓝 x, r * f y ≤ F y) :
    gradient k F x = r • gradient k f x := by
  let e := extChartAt M.model x
  have hi : x ∈ M.model.interior M := by
    rw [← ModelWithCorners.compl_boundary, h.2]
    simp
  have hn : range M.model ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.mp hi
  have hc : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have hc : ContinuousAt e.symm (e x) :=
      (chartAt _ x).continuousAt_extend_symm (mem_chart_source _ x)
    simpa only [e, extChartAt_to_inv] using hc.tendsto
  have hd (u : M → ℝ) (hu : MDifferentiableAt M.model 𝓘(ℝ, ℝ) u x) :
      DifferentiableAt ℝ (u ∘ e.symm) (e x) :=
    ((mdifferentiableAt_iff u x).mp hu).2.differentiableAt hn
  have hm : IsLocalMin (fun z => F (e.symm z) - r * f (e.symm z)) (e x) := by
    filter_upwards [hc.eventually hle] with z hz
    rw [show e.symm (e x) = x from e.left_inv (mem_extChartAt_source x), he, sub_self]
    exact sub_nonneg.mpr hz
  have hz := hm.hasFDerivAt_eq_zero ((hd F hF).hasFDerivAt.sub
    ((hd f hf).hasFDerivAt.const_smul r))
  have hd' (u : M → ℝ) (hu : MDifferentiableAt M.model 𝓘(ℝ, ℝ) u x) (v : Tangent M x) :
      d u x v = fderiv ℝ (u ∘ e.symm) (e x) (tangentSpaceCastModel M.model x v) := by
    unfold d mfderiv
    rw [ite_eq_left hu, fderivWithin_of_mem_nhds hn]
    rfl
  have eq (v : Tangent M x) : d F x v = r * d f x v := by
    rw [hd' F hF, hd' f hf, sub_eq_zero.mp hz]
    rfl
  simp only [Geometry.gradient, sharp, eq, Finset.smul_sum, smul_smul]
  simp only [mul_left_comm r]

lemma Support.consequences {v : Tangent M x} (hs : Support g b p t x v)
    (h : Closed M) (ht : 0 ≤ t) (hb : t < b)
    (hd : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (ordinary g b p t) x) :
    gradient (g t) (ordinary g b p t) x = v ∧
      (0 < t → DifferentiableAt ℝ (fun s => ordinary g b p s x) t → Identity g b p t x) := by
  obtain ⟨F, he, hle, -, hF, hgrad, htime⟩ := hs
  have hp := sub_pos.mpr hb
  have hr := Real.sqrt_pos.2 hp
  have hn : 2 * Real.sqrt (b-t) ≠ 0 := by positivity
  have norm (s : ℝ) (y : M) (hs : s < b) :
      2 * Real.sqrt (b-s) * ordinary g b p s y = leastAction g b p s y := by
    unfold ordinary backwardTime
    exact mul_div_cancel₀ _ (by have := sub_pos.mpr hs; positivity)
  have hx : Tendsto (fun y : M => (t,y)) (𝓝 x)
      (𝓝[Ici (0:ℝ) ×ˢ (univ : Set M)] (t,x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.prodMk_nhds tendsto_id) (Eventually.of_forall fun _ => ⟨ht,trivial⟩)
  have eq := gradient_contact h (g t) hd hF (he.trans (norm t x hb).symm)
    (by filter_upwards [hx.eventually hle] with y hy; rw [norm t y hb]; exact hy)
  have hv := smul_right_injective _ hn (eq.symm.trans hgrad)
  refine ⟨hv, fun ht' dh => ?_⟩
  have hs : Tendsto (fun s : ℝ => (s,x)) (𝓝 t)
      (𝓝[Ici (0:ℝ) ×ˢ (univ : Set M)] (t,x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
      (by filter_upwards [Ici_mem_nhds ht'] with s h; exact ⟨h,trivial⟩)
  have hm : IsLocalMin (fun s => F s x - 2 * Real.sqrt (b-s) * ordinary g b p s x) t := by
    filter_upwards [hs.eventually hle, gt_mem_nhds hb] with s hle' hsb
    rw [norm t x hb, he, sub_self, norm s x hsb]
    exact sub_nonneg.mpr hle'
  have dr := (((hasDerivAt_id' t).const_sub b).sqrt hp.ne').const_mul 2
  have hz := hm.hasDerivAt_eq_zero ((htime.hasDerivAt (Ici_mem_nhds ht')).sub
    (dr.mul dh.hasDerivAt))
  unfold Identity gradSq
  rw [hv, ← Real.sq_sqrt hp.le]
  field_simp at hz ⊢
  linarith

lemma region_measurable (p a : M) (b : ℝ) : MeasurableSet (region p a b) := by
  obtain ⟨u,hu,he⟩ := continuousOn_iff_isClosed.mp
    (continuousOn_extChartAt_symm (I := M.model) a) (connectedComponent p)
      isClosed_connectedComponent
  apply measurableSet_Ioo.prod
  rw [inter_comm, he, extChartAt_target]
  exact hu.measurableSet.inter (((chartAt _ a).open_target.preimage
    M.model.continuous_symm).measurableSet.inter M.model.isClosed_range.measurableSet)

lemma pull_ae {a : M}
    (hl : ∀ z ∈ region p a b, ∃ U ∈ 𝓝 z, ∃ K, LipschitzOnWith K (pull g b p a) U) :
    ∀ᵐ z ∂volume.restrict (region p a b), DifferentiableAt ℝ (pull g b p a) z := by
  choose! U hu hK using hl
  obtain ⟨s,hs,hc,hcov⟩ := countable_cover_nhdsWithin (s := region p a b)
    (f := fun z => interior (U z)) (fun z hz =>
      mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds
        (mem_interior_iff_mem_nhds.mpr (hu z hz))))
  rw [ae_restrict_iff' (region_measurable p a b)]
  have hd : ∀ᵐ z ∂volume, ∀ i ∈ s, z ∈ U i → DifferentiableWithinAt ℝ (pull g b p a) (U i) z :=
    (ae_ball_iff hc).mpr fun i hi => (hK i (hs hi)).choose_spec.ae_differentiableWithinAt_of_mem (μ := (volume : Measure ℝ).prod (Measure.pi (fun _ : Fin M.dim => (volume : Measure ℝ))))
  filter_upwards [hd] with z hz hr
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hcov hr)
  exact (hz i hi (interior_subset hu)).differentiableAt (mem_interior_iff_mem_nhds.mp hu)

lemma pull_partials {a : M} {z : ℝ × Model M} (hz : z ∈ region p a b)
    (hd : DifferentiableAt ℝ (pull g b p a) z) :
    let x := (extChartAt M.model a).symm z.2
    MDifferentiableAt M.model 𝓘(ℝ, ℝ) (ordinary g b p z.1) x ∧
    DifferentiableAt ℝ (fun s => ordinary g b p s x) z.1 := by
  let e := extChartAt M.model a
  have hx := e.map_target hz.2.1
  have hd' : DifferentiableAt ℝ (fun y => pull g b p a (z.1,y)) z.2 :=
    hd.comp (f := fun y : Model M => (z.1,y)) z.2 ((differentiableAt_const z.1).prodMk differentiableAt_id)
  have he : MDifferentiableAt M.model 𝓘(ℝ, Model M) e (e.symm z.2) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source M.model])
  have dh : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ)
      (fun y => pull g b p a (z.1,y)) (e (e.symm z.2)) := by
    rw [e.right_inv hz.2.1]
    exact hd'.mdifferentiableAt
  refine ⟨(dh.comp _ he).congr_of_eventuallyEq ?_,
    hd.comp (f := fun s : ℝ => (s,z.2)) z.1 (differentiableAt_id.prodMk (differentiableAt_const z.2))⟩
  filter_upwards [(isOpen_extChartAt_source (I := M.model) a).mem_nhds hx] with y hy
  change ordinary g b p z.1 y = ordinary g b p z.1 (e.symm (e y))
  rw [e.left_inv hy]

theorem firstVariation_of_supports
    (att : Specs.IndexGeometry.GEO12.ActionMinimum.attainment)
    (sup : Specs.IndexGeometry.GEO12.LengthFirst.supports)
    (lip : Specs.IndexGeometry.GEO12.LengthFirst.localUniform) :
    Specs.IndexGeometry.GEO12.LengthFirst.firstVariation := by
  intro M g T C h hT hg hC
  obtain ⟨A,hA,hS⟩ := sup M g T C h hT hg hC
  refine ⟨A,hA,?_⟩
  intro b p hb
  have pointwise (t : ℝ) (x : M) (hr : RegularDomain T b p t x)
      (hd : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (ordinary g b p t) x) :
      Estimate g b p A t x ∧
        (0 < t → DifferentiableAt ℝ (fun s => ordinary g b p s x) t → Identity g b p t x) := by
    obtain ⟨γ,hγ,he,-⟩ := att M g T b p t x h hg hr
    obtain ⟨v,-,hs,hv⟩ := hS b p t x hr γ hγ he
    obtain ⟨eq,hi⟩ := hs.consequences h hr.1 hr.2.1 hd
    refine ⟨?_,hi⟩
    unfold Estimate gradSq
    rw [eq]
    exact hv
  refine ⟨pointwise, fun a => ?_⟩
  have hl := lip M g T C h hT hg hC p a b hb
  have hd := pull_ae (g := g) (p := p) (a := a) (b := b) (by
    intro z hz
    obtain ⟨U,hu,K,hK⟩ := hl z hz
    exact ⟨U,hu,K,hK b ⟨le_rfl,hb.2⟩⟩)
  filter_upwards [hd, ae_restrict_mem (region_measurable p a b)] with z hz hr
  obtain ⟨hx,ht⟩ := pull_partials hr hz
  obtain ⟨est,hi⟩ := pointwise z.1 _ ⟨hr.1.1.le,hr.1.2,hb.2,hr.2.2⟩ hx
  exact ⟨hz,hx,ht,est,hi hr.1.1 ht⟩

/-- Weight the root-time kinetic energy by the distance to the left
endpoint of the last half-interval. This avoids choosing a small-speed
point and does not require differentiating a norm at zero. -/
lemma endpoint_energy {E : ℝ → ℝ} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hc : ContinuousOn E (Icc 0 R)) (hn : ∀ r ∈ Icc 0 R, 0 ≤ E r)
    (hd : ∀ r ∈ Ioo (R/2) R, ∃ d, HasDerivAt E d r ∧ R*d ≤ K*(1+E r)) :
    R/2 * E R ≤ (1+K) * (R + ∫ r in Icc 0 R, E r) := by
  have hl : R/2 ≤ R := by linarith
  have hs : Icc (R/2) R ⊆ Icc 0 R := Icc_subset_Icc (by positivity) le_rfl
  let f := fun r => (r - R/2) * E r
  let B := fun r => (1+K) * (1+E r)
  have hi : IntegrableOn B (Icc 0 R) :=
    (continuousOn_const.mul (continuousOn_const.add hc)).integrableOn_Icc
  have hf : ContinuousOn f (Icc (R/2) R) :=
    (continuousOn_id.sub continuousOn_const).mul (hc.mono hs)
  choose! D hD hbound using hd
  have hder : ∀ r ∈ Ioo (R/2) R,
      HasDerivWithinAt f (1 * E r + (r-R/2) * D r) (Ioi r) r :=
    fun r hr => (((hasDerivAt_id' r).sub_const (R/2)).mul (hD r hr)).hasDerivWithinAt
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hl hf
    (g' := fun r => 1 * E r + (r-R/2) * D r) hder (hi.mono_set hs) (by
      intro r hr
      have h0 := hn r (hs (Ioo_subset_Icc_self hr))
      unfold B
      by_cases hp : 0 ≤ D r
      · nlinarith [hbound r hr, mul_nonneg (sub_nonneg.mpr hr.2.le) hp]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.1.le) (le_of_not_ge hp)])
  rw [intervalIntegral.integral_of_le hl, ← integral_Icc_eq_integral_Ioc] at h
  have hb := h.trans (setIntegral_mono_set hi (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have := hn r hr
    change 0 ≤ (1+K) * (1+E r)
    positivity) (Eventually.of_forall fun _ hr => hs hr))
  unfold B at hb
  rw [integral_const_mul, integral_add (integrableOn_const (by simp)) hc.integrableOn_Icc,
    setIntegral_const, Real.volume_real_Icc_of_le hR.le, sub_zero, smul_eq_mul, mul_one] at hb
  unfold f at hb
  linarith

lemma kinetic_rate_bound {r R D V S P : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hle : R/2 ≤ r) (hD : 0 ≤ D) (hv : 0 ≤ V)
    (hS : |S| ≤ D / r^3 * Real.sqrt V) (hP : |P| ≤ D / r^2 * V) :
    R * (4*r^3*(S-2*P)) ≤ 12*D*(1+2*r^2*V) := by
  have h1 : S - 2*P ≤ D / r^3 * Real.sqrt V + 2*(D / r^2 * V) := by
    linarith [(abs_le.mp hS).2, (abs_le.mp hP).1]
  calc
    _ ≤ (2*r) * (4*r^3*(D / r^3 * Real.sqrt V + 2*(D / r^2 * V))) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
        hR.le).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = D * (8*(r*Real.sqrt V) + 16*r^2*V) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_comm 12 D, mul_assoc D 12]
      apply mul_le_mul_of_nonneg_left _ hD
      have he : (r * Real.sqrt V)^2 = r^2 * V := by rw [mul_pow, Real.sq_sqrt hv]
      nlinarith [sq_nonneg (r * Real.sqrt V - 1)]

lemma speed_of_energy {R K B D d V L W : ℝ} (hR : 0 < R)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (he : R/2 * ((2*R)^2 * V / 2) ≤ (1+K)*(R+L))
    (hu : (L+W)/(2*R) ≤ B*(1+d^2/R^2)) (hw : |W| ≤ R*(2*D)) :
    Real.sqrt V ≤ Real.sqrt ((1+K)*(1+2*B+2*D)) * (R⁻¹ + d/R^2) := by
  have hl : L ≤ B*(1+d^2/R^2)*(2*R) + R*(2*D) := by
    linarith [(div_le_iff₀ (by positivity : 0 < 2*R)).mp hu, (abs_le.mp hw).1]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < R^3)
  calc
    _ = R/2 * ((2*R)^2 * V / 2) := by ring
    _ ≤ _ := he
    _ ≤ (1+K)*(R+(B*(1+d^2/R^2)*(2*R) + R*(2*D))) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc (1+K), mul_left_comm (R^3)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      ring_nf
      exact le_of_sub_nonneg (by ring_nf; positivity)

/-- Root-time version of the terminal velocity estimate. Here S and P
are the evaluations of dR and Ric on the backward-time velocity. -/
lemma terminal_speed {E : ℝ → ℝ} {R D B A d W V : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hB : 0 ≤ B) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hc : ContinuousOn E (Icc 0 R)) (hn : ∀ r ∈ Icc 0 R, 0 ≤ E r)
    (hend : E R = (2*R)^2 * V / 2)
    (hrate : ∀ r ∈ Ioo (R/2) R, ∃ v S P : ℝ, 0 ≤ v ∧ E r = (2*r)^2 * v / 2 ∧
      HasDerivAt E (4*r^3*(S-2*P)) r ∧ |S| ≤ D / r^3 * Real.sqrt v ∧
      |P| ≤ D / r^2 * v)
    (hu : ((∫ r in Icc 0 R, E r)+W)/(2*R) ≤ B*(1+d^2/R^2))
    (hw : |W| ≤ R*(2*A)) :
    Real.sqrt V ≤ Real.sqrt ((1+12*D)*(1+2*B+2*A)) * (R⁻¹ + d/R^2) := by
  apply speed_of_energy hR (by positivity) hB hA hd _ hu hw
  rw [← hend]
  apply endpoint_energy hR (by positivity) hc hn
  intro r hr
  obtain ⟨v,S,P,hv,he,he',hS,hP⟩ := hrate r hr
  refine ⟨_,he',?_⟩
  rw [he, show (2*r)^2 * v / 2 = 2*r^2*v by ring]
  exact kinetic_rate_bound (lt_trans (by positivity) hr.1) hR hr.1.le hD hv hS hP

/-- A contact comparison on a segment. Only the derivative at contact
is needed for each support, provided the value function is continuous. -/
lemma segment_comparison {f : ℝ → ℝ} {K : ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hs : ∀ t ∈ Ico (0:ℝ) 1, ∃ F : ℝ → ℝ, ∃ d : ℝ,
      F t = f t ∧ (∀ᶠ u in 𝓝 t, f u ≤ F u) ∧ HasDerivAt F d t ∧ d ≤ K) :
    f 1 - f 0 ≤ K := by
  have h := image_le_of_liminf_slope_right_le_deriv_boundary
    (B := fun t => f 0 + K*t) (B' := fun _ => K) hc (by simp) (by fun_prop)
    (fun t _ => by
      simpa using (((hasDerivAt_id' t).const_mul K).const_add (f 0)).hasDerivWithinAt
        (s := Ici t)) (by
      intro t ht r hr
      obtain ⟨F,d,he,hle,hder,hK⟩ := hs t ht
      have hd := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left
        (nhdsWithin_mono _ (show Ioi t ⊆ {t}ᶜ from fun _ h => ne_of_gt h))
      apply Eventually.frequently
      filter_upwards [hd.eventually (gt_mem_nhds (hK.trans_lt hr)),
        hle.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hfu htu
      apply lt_of_le_of_lt _ hu
      rw [slope_def_field, slope_def_field, he]
      exact div_le_div_of_nonneg_right (sub_le_sub hfu le_rfl) (sub_nonneg.mpr (le_of_lt htu)))
    (x := 1) (by simp)
  linarith

open scoped NNReal

theorem lipschitz_of_contacts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} {K : ℝ≥0} (hu : Convex ℝ U) (hc : ContinuousOn f U)
    (hs : ∀ z ∈ U, ∃ F : E → ℝ, ∃ L : E →L[ℝ] ℝ, F z = f z ∧
      (∀ᶠ w in 𝓝 z, f w ≤ F w) ∧ HasFDerivAt F L z ∧ ‖L‖ ≤ K) :
    LipschitzOnWith K f U := by
  have bound (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
      f y - f x ≤ K * dist y x := by
    let c := fun t : ℝ => x + t • (y-x)
    have hm : MapsTo c (Icc 0 1) U := by
      intro t ht
      have H := hu hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      rw [sub_smul, one_smul] at H
      simpa [c, sub_smul, smul_sub, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using H
    have hcont : Continuous c := by unfold c; fun_prop
    suffices f (c 1) - f (c 0) ≤ K * dist y x by simpa [c] using this
    apply segment_comparison (f := f ∘ c) (hc.comp hcont.continuousOn hm)
    intro t ht
    obtain ⟨F,L,he,hf,hd,hL⟩ := hs _ (hm (Ico_subset_Icc_self ht))
    have hder : HasDerivAt c (y-x) t := by
      simpa [c] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    refine ⟨F ∘ c,L (y-x),he,hcont.continuousAt.eventually hf,
      hd.comp_hasDerivAt t hder,?_⟩
    rw [dist_eq_norm]
    exact (le_abs_self _).trans ((L.le_opNorm (y-x)).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, abs_le]
  exact ⟨by rw [dist_comm x y]; linarith [bound x hx y hy],bound y hy x hx⟩

/-- The singular coefficient of the velocity equation cancels in root
time. This transfers the backward-time squared-speed derivative to the
precise derivative used by terminal_speed. -/
lemma root_rate {v E : ℝ → ℝ} {r S P : ℝ} (hr : 0 < r)
    (he : ∀ᶠ u in 𝓝 r, E u = (2*u)^2 * v (u^2) / 2)
    (hd : HasDerivAt v (S - 2*P - v (r^2) / r^2) (r^2)) :
    HasDerivAt E (4*r^3*(S-2*P)) r := by
  have h := ((((hasDerivAt_id' r).const_mul 2).pow 2).mul
    (hd.comp (h := fun s : ℝ => s^2) r ((hasDerivAt_id' r).pow 2))).div_const 2
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  · rfl
  simp only [Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- The Type-I scale at forward time b-r² dominates r². -/
lemma ricci_rate_bound {C V P r : ℝ} (hC : 0 ≤ C) (hv : 0 ≤ V) (hr : 0 < r)
    (hb : b < T) (hp : |P| ≤ C / (T-(b-r^2)) * V) :
    |P| ≤ C / r^2 * V := by
  apply hp.trans
  apply mul_le_mul_of_nonneg_right _ hv
  exact div_le_div_of_nonneg_left hC (by positivity) (by linarith)

lemma scalar_rate_bound {C V S r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hb : b < T) (hs : |S| ≤ C / (Real.sqrt (T-(b-r^2)))^3 * Real.sqrt V) :
    |S| ≤ C / r^3 * Real.sqrt V := by
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact div_le_div_of_nonneg_left hC (by positivity)
    (pow_le_pow_left₀ hr.le (Real.le_sqrt_of_sq_le (by linarith)) 3)


namespace ParabolicScale
open RicciBounds
variable {a : ℝ} (ha : 0 < a) (k : RiemannianMetric M)

/-- Scale lengths by the reciprocal square root of the time scale. -/
def metric (ha : 0 < a) (k : RiemannianMetric M) : RiemannianMetric M where
  g x := a⁻¹ • k.g x
  symm x u v := congrArg (a⁻¹ * ·) (k.symm x u v)
  positive x u hu := mul_pos (inv_pos.mpr ha) (k.positive x u hu)
  smooth U ho X Y hx hy := (contMDiffOn_const (c := a⁻¹)).mul (k.smooth U ho X Y hx hy)

lemma metric_apply (x : M) (u v : Tangent M x) :
    (metric ha k).g x u v = a⁻¹ * k.g x u v := rfl

lemma inverse_gram (x : M) :
    (gram (metric ha k) x (basis x))⁻¹ = a • (gram k x (basis x))⁻¹ := by
  let A := gram k x (basis x)
  change (a⁻¹ • A)⁻¹ = a • A⁻¹
  by_cases h : IsUnit A.det
  · let u : ℝˣ := Units.mk0 a ha.ne'
    exact A.inv_smul' u⁻¹ h |>.trans (by rw [inv_inv]; rfl)
  · have hz : A.det = 0 := by simpa [isUnit_iff_ne_zero] using h
    rw [Matrix.nonsing_inv_apply_not_isUnit A h,
      Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hz]), smul_zero]

lemma trace_factor (x : M) (B : Tangent M x → Tangent M x → ℝ) (c : ℝ) :
    traceMetric (metric ha k) x (fun v w => c * B v w) = a*c * traceMetric k x B := by
  simp only [traceMetric, inverse_gram, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

include ha in
lemma differential (f : M → ℝ) (x : M) (v : Tangent M x) :
    d (fun y => a⁻¹ * f y) x v = a⁻¹ * d f x v := by
  have iff : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (a⁻¹ • f) x ↔
      MDifferentiableAt M.model 𝓘(ℝ, ℝ) f x :=
    ⟨fun h => by simpa [smul_smul, ha.ne'] using h.const_smul a, fun h => h.const_smul _⟩
  change d (a⁻¹ • f) x v = _
  unfold d mfderiv
  by_cases h : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f x
  · rw [ite_eq_left (iff.mpr h), ite_eq_left h]
    have hu := M.model.uniqueDiffOn _ (show extChartAt M.model x x ∈ range M.model from
      ⟨chartAt _ x x, rfl⟩)
    have H := (((mdifferentiableAt_iff f x).mp h).2.hasFDerivWithinAt.const_smul a⁻¹).fderivWithin hu
    change fderivWithin ℝ (writtenInExtChartAt M.model 𝓘(ℝ, ℝ) x (a⁻¹ • f)) _ _ = _ at H
    rw [H]
    rfl
  · rw [ite_eq_right (mt iff.mp h), ite_eq_right h]
    exact (mul_zero _).symm

lemma koszul_factor (Y : TangentField M) (x : M) (u v : Tangent M x) :
    koszul (metric ha k) Y x u v = a⁻¹ * koszul k Y x u v := by
  simp only [koszul, metric_apply, differential ha]
  ring

lemma connection (Y : TangentField M) (x : M) (v : Tangent M x) :
    leviCivita (metric ha k) Y x v = leviCivita k Y x v := by
  simp only [leviCivita, sharp, inverse_gram, Matrix.smul_apply, smul_eq_mul, koszul_factor]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  field_simp

lemma curvature_factor (x : M) (u v w z : Tangent M x) :
    rm (metric ha k) x u v w z = a⁻¹ * rm k x u v w z := by
  have eq : nabla (metric ha k) = nabla k := by
    funext X Y y
    exact connection ha k Y y (X y)
  unfold rm curvature
  rw [eq, metric_apply]

lemma ricci_eq (x : M) (u v : Tangent M x) :
    ricci (metric ha k) x u v = ricci k x u v := by
  unfold ricci
  simp only [curvature_factor, trace_factor, mul_inv_cancel₀ ha.ne', one_mul]

lemma jet_factor (m : ℕ) (x : M) (v : Slots x (4+m)) :
    jet (metric ha k) m x v = a⁻¹ * jet k m x v := by
  induction m generalizing x with
  | zero => exact curvature_factor ha k x _ _ _ _
  | succ m ih =>
    simp only [jet, ih, differential ha, connection, mul_sub, Finset.mul_sum]

lemma contraction_factor (x : M) (n : ℕ) (F G : Slots x n → ℝ) :
    contraction (metric ha k) x n (fun u => a⁻¹ * F u) (fun u => a⁻¹ * G u) =
      (a^n * (a⁻¹)^2) * contraction k x n F G := by
  induction n with
  | zero => simp only [contraction]; ring
  | succ n ih =>
    simp only [contraction, ih, trace_factor]
    rw [pow_succ]
    ring

lemma first_norm (x : M) :
    jetNorm (metric ha k) 1 x = (Real.sqrt a)^3 * jetNorm k 1 x := by
  have he : jet (metric ha k) 1 x = fun v => a⁻¹ * jet k 1 x v :=
    funext (jet_factor ha k 1 x)
  unfold jetNorm
  rw [he, contraction_factor, show a^(4+1) * (a⁻¹)^2 = a^3 by field_simp,
    Real.sqrt_mul (by positivity), pow_succ a 2, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
    pow_succ (Real.sqrt a) 2, Real.sq_sqrt ha.le]

lemma curvature_norm (x : M) :
    rmNorm (metric ha k) x = a * rmNorm k x := by
  have he (u v w z u' v' w' z' : Tangent M x) :
      rm (metric ha k) x u v w z * rm (metric ha k) x u' v' w' z' =
        (a⁻¹)^2 * (rm k x u v w z * rm k x u' v' w' z') := by
    rw [curvature_factor, curvature_factor]; ring
  simp only [rmNorm, he, trace_factor]
  rw [show a * (a * (a * (a * (a⁻¹)^2))) = a^2 by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]

lemma flow {I J : Set ℝ} (hg : IsFlow g I) (s : ℝ)
    (hm : MapsTo (fun r => s+a*r) J I) :
    IsFlow (fun r => metric ha (g (s+a*r))) J := by
  constructor
  · intro U ho X Y hx hy
    have h : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) (𝓘(ℝ, ℝ).prod M.model) ∞
        (fun z : ℝ × M => (s + a*z.1,z.2)) (J ×ˢ U) :=
      (contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).contMDiffOn.prodMk
        contMDiff_snd.contMDiffOn
    exact (contMDiffOn_const (c := a⁻¹)).mul ((hg.1 U ho X Y hx hy).comp h
      (fun _ hz => ⟨hm hz.1,hz.2⟩))
  · intro r hr x v w
    simp only [metric_apply, ricci_eq]
    have hd := (((hg.2 _ (hm hr) x v w).comp r
      (((hasDerivAt_id' r).const_mul a).const_add s).hasDerivWithinAt hm).const_mul a⁻¹)
    convert hd using 1
    <;> first | rfl | field_simp

/-- The same delayed bound works on every rescaled window of length one. -/
lemma late_bound (delayed : delayedSpec) {C : ℝ} (h : Closed M)
    (hg : IsFlow g (Ico 0 T)) (hc : TypeIBound g T C) :
    ∃ B : ℝ, ∀ s ∈ Ico (T/2) T, ∀ x,
      (Real.sqrt (T-s))^3 * jetNorm (g s) 1 x ≤ B := by
  obtain ⟨B,hB⟩ := delayed M.dim 1 |C| 1 one_pos
  refine ⟨B,?_⟩
  intro s hs x
  let a := T-s
  have ha : 0 < a := sub_pos.mpr hs.2
  have hm : MapsTo (fun r => s+a*r) (Icc (-1:ℝ) 0) (Ico 0 T) := by
    intro r hr
    have lo := mul_le_mul_of_nonneg_left hr.1 ha.le
    have hi := mul_le_mul_of_nonneg_left hr.2 ha.le
    constructor
    · dsimp [a] at lo ⊢; linarith [hs.1]
    · linarith [hs.2]
  have curv : ∀ r ∈ Icc (-1:ℝ) 0, ∀ y, rmNorm (metric ha (g (s+a*r))) y ≤ |C| := by
    intro r hr y
    rw [curvature_norm]
    have den : a ≤ T - (s+a*r) := by
      have hi := mul_nonpos_of_nonneg_of_nonpos ha.le hr.2
      unfold a at *
      linarith
    apply (mul_le_mul_of_nonneg_left (hc _ (hm hr) y) ha.le).trans
    calc
      _ ≤ a * (|C| / a) := mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right (le_abs_self C) (ha.le.trans den)).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) ha den)) ha.le
      _ = _ := mul_div_cancel₀ _ ha.ne'
  have H := hB rfl h _ _ (convex_Icc _ _) (flow ha hg s hm) curv
    (-1) (by simp) 0 (by simp) (by norm_num) x
  simpa [first_norm, a] using H

lemma all_times (delayed : delayedSpec) {C : ℝ} (h : Closed M) (hT : 0 < T)
    (hg : IsFlow g (Ico 0 T)) (hc : TypeIBound g T C)
    (hj : ContinuousOn (fun z : ℝ × M => jetNorm (g z.1) 1 z.2 ^ 2) (Ico 0 T ×ˢ univ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ico 0 T, ∀ x,
      jetNorm (g s) 1 x ≤ B / (Real.sqrt (T-s))^3 := by
  let : CompactSpace M := h.1
  obtain ⟨B,hB⟩ := late_bound delayed h hg hc
  have hs : Icc 0 (T/2) ×ˢ (univ : Set M) ⊆ Ico 0 T ×ˢ univ :=
    fun _ hz => ⟨⟨hz.1.1, hz.1.2.trans_lt (half_lt_self hT)⟩, hz.2⟩
  have hw : ContinuousOn (fun z : ℝ × M =>
      (Real.sqrt (T-z.1))^3 * jetNorm (g z.1) 1 z.2) (Icc 0 (T/2) ×ˢ univ) := by
    apply ContinuousOn.mul (by fun_prop)
    apply (hj.sqrt.mono hs).congr
    intro z _
    exact (Real.sqrt_sq (show 0 ≤ jetNorm (g z.1) 1 z.2 from Real.sqrt_nonneg _)).symm
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hw
  refine ⟨max |A| B, le_max_of_le_left (abs_nonneg _), fun s hst y => ?_⟩
  rw [le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr (sub_pos.mpr hst.2)) 3), mul_comm]
  rcases le_total s (T/2) with hle | hle
  · exact le_max_of_le_left ((hA ⟨(s,y),⟨⟨hst.1,hle⟩,trivial⟩,rfl⟩).trans (le_abs_self A))
  · exact le_max_of_le_right (hB s ⟨hle,hst.2⟩ y)

end ParabolicScale

section Contractions
open RicciBounds
variable (k : RiemannianMetric M)

/-- Evaluate the two traces of the five-covariant derivative tensor.
The output is linear in the vector in its first slot. -/
lemma double_trace_bound (x : M) (e : Frame M x)
    (he : ∀ i j, k.g x (e i) (e j) = if i = j then 1 else 0)
    (tr : ∀ F : Tangent M x → Tangent M x → ℝ,
      (∀ b, ∃ L : Cotangent M x, ∀ a, F a b = L a) →
      (∀ a, ∃ L : Cotangent M x, ∀ b, F a b = L b) →
      traceMetric k x F = ∑ i, F (e i) (e i))
    (J : MultilinearMap ℝ (fun _ : Fin 5 => Tangent M x) ℝ)
    (hc : ∀ I : Fin 5 → Fin M.dim, |J (e ∘ I)| ≤ jetNorm k 1 x)
    (v : Tangent M x) (hv : v ≠ 0 → ∃ i, ∃ c : ℝ, v = c • e i) :
    |traceMetric k x (fun u w => traceMetric k x (fun y z => J ![v,y,u,w,z]))| ≤
      (M.dim : ℝ)^2 * jetNorm k 1 x * Real.sqrt (k.g x v v) := by
  have ht (u w : Tangent M x) :
      traceMetric k x (fun y z => J ![v,y,u,w,z]) =
      ∑ j, J ![v,e j,u,w,e j] := by
    apply tr
    · intro z
      refine ⟨J.toLinearMap ![v,0,u,w,z] 1, fun y => ?_⟩
      rw [MultilinearMap.toLinearMap_apply]
      congr 1; funext i; fin_cases i <;> rfl
    · intro y
      refine ⟨J.toLinearMap ![v,y,u,w,0] 4, fun z => ?_⟩
      rw [MultilinearMap.toLinearMap_apply]
      congr 1; funext i; fin_cases i <;> rfl
  simp_rw [ht]
  have pair : traceMetric k x (fun u w => ∑ j, J ![v,e j,u,w,e j]) =
      ∑ i, ∑ j, J ![v,e j,e i,e i,e j] := by
    apply tr
    · intro w
      refine ⟨∑ j, J.toLinearMap ![v,e j,0,w,e j] 2, fun u => ?_⟩
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MultilinearMap.toLinearMap_apply]
      congr 1; funext i; fin_cases i <;> rfl
    · intro u
      refine ⟨∑ j, J.toLinearMap ![v,e j,u,0,e j] 3, fun w => ?_⟩
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MultilinearMap.toLinearMap_apply]
      congr 1; funext i; fin_cases i <;> rfl
  rw [pair]
  have comp (i j : Fin M.dim) :
      |J ![v,e j,e i,e i,e j]| ≤ jetNorm k 1 x * Real.sqrt (k.g x v v) := by
    let L := J.toLinearMap ![0,e j,e i,e i,e j] 0
    have hL (w : Tangent M x) : J ![w,e j,e i,e i,e j] = L w := by
      unfold L
      rw [MultilinearMap.toLinearMap_apply]
      congr 1; funext m; fin_cases m <;> rfl
    rw [hL]
    by_cases hz : v = 0
    · simp [hz]
    obtain ⟨l,c,eq⟩ := hv hz
    have ec : L (e l) = J (e ∘ ![l,j,i,i,j]) := by
      rw [← hL]; congr 1; funext m; fin_cases m <;> rfl
    rw [eq, map_smul, smul_eq_mul, abs_mul, ec, map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, he, ite_eq_left rfl, mul_one, ← sq,
      Real.sqrt_sq_eq_abs, mul_comm (jetNorm k 1 x)]
    exact mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)
  calc
    _ ≤ ∑ i, ∑ j, |J ![v,e j,e i,e i,e j]| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin M.dim, ∑ _j : Fin M.dim, jetNorm k 1 x * Real.sqrt (k.g x v v) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => comp i j
    _ = _ := by simp; ring

end Contractions

namespace Speed
open Transport.Native
variable {γ : ℝ → M} {s : ℝ} {I : Set ℝ}

set_option backward.isDefEq.respectTransparency false in
lemma along {F : ℝ × M → ℝ} {B : ℝ}
    (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) F (s,γ s))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) M.model γ s)
    (hi : I ∈ 𝓝 s) (hd : HasDerivAt (fun r => F (r,γ s)) B s) :
    HasDerivAt (fun r => F (r,γ r)) (B + d (fun y => F (s,y)) (γ s) (velocity γ I s)) s := by
  have hp := (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := s)).prodMk hγ
  have h := (mdifferentiableAt_iff_differentiableAt.mp (hF.comp s hp)).hasDerivAt
  have he (f : ℝ → ℝ) : deriv f s = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f s (1 : ℝ) := by
    rw [mfderiv_eq_fderiv, ← fderiv_apply_one_eq_deriv]
    rfl
  rw [← hd.deriv, he]
  erw [he, mfderiv_comp s hF hp, ContinuousLinearMap.comp_apply,
    mfderiv_prod_eq_add_apply hF, mfderiv_prodMk mdifferentiableAt_id hγ, mfderiv_id] at h
  unfold velocity
  rw [mfderivWithin_of_mem_nhds hi]
  exact h

lemma frozen {U : Set M} {X Y : TangentField M}
    (hg : IsFlow g (Ico 0 T)) (ht : b-s ∈ Ioo 0 T)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) M.model γ s) (hi : I ∈ 𝓝 s)
    (ho : IsOpen U) (hu : γ s ∈ U) (hx : VectorFieldOn M U X) (hy : VectorFieldOn M U Y) :
    HasDerivAt (fun r => (g (b-r)).g (γ r) (X (γ r)) (Y (γ r)))
      (2 * ricci (g (b-s)) (γ s) (X (γ s)) (Y (γ s)) +
        d (fun y => (g (b-s)).g y (X y) (Y y)) (γ s) (velocity γ I s)) s := by
  have hn := Ico_mem_nhds ht.1 ht.2
  have h1 := ((hg.1 U ho X Y hx hy).contMDiffAt
    (prod_mem_nhds hn (ho.mem_nhds hu))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod M.model) (𝓘(ℝ, ℝ).prod M.model)
      (fun z : ℝ × M => (b-z.1,z.2)) (s,γ s) :=
    (mdifferentiableAt_const.sub mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  apply along (F := fun z : ℝ × M => (g (b-z.1)).g z.2 (X z.2) (Y z.2))
    (h1.comp (f := fun z : ℝ × M => (b-z.1,z.2)) (s,γ s) h2) hγ hi
  have h := ((hg.2 _ (mem_of_mem_nhds hn) (γ s) (X (γ s)) (Y (γ s))).hasDerivAt hn).comp
    (h := fun r => b-r) s ((hasDerivAt_id' s).const_sub b)
  simpa only [Function.comp_def, mul_neg, mul_one, neg_mul, neg_neg] using h

/-- Product rule for a family of bilinear forms given by scalar tests. -/
lemma moving_pair {n : ℕ}
    (B : ℝ → (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ u v, DifferentiableAt ℝ (fun r => B r u v) s)
    {V : ℝ → Fin n → ℝ} {D : Fin n → ℝ} {c : ℝ}
    (hv : HasDerivAt V D s)
    (hf : HasDerivAt (fun r => B r (V s) (V s)) c s) :
    HasDerivAt (fun r => B r (V r) (V r))
      (c + B s D (V s) + B s (V s) D) s := by
  let e := Pi.basisFun ℝ (Fin n)
  have exp (r : ℝ) (u v : Fin n → ℝ) :
      B r u v = ∑ i, ∑ j, B r (e i) (e j) * u i * v j := by
    conv_lhs => rw [← e.sum_repr u, ← e.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, e, Pi.basisFun_repr]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have fix := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (((hB (e i) (e j)).hasDerivAt.mul_const (V s i)).mul_const (V s j))
  have mov := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (((hB (e i) (e j)).hasDerivAt.mul (hasDerivAt_pi.mp hv i)).mul (hasDerivAt_pi.mp hv j))
  simp only [exp _ (V s) (V s)] at hf
  rw [show (fun r => B r (V r) (V r)) = _ from funext (fun r => exp r (V r) (V r)),
    exp s D (V s), exp s (V s) D]
  rw [hf.unique fix]
  simpa only [Pi.mul_apply, add_mul, Finset.sum_add_distrib, add_assoc] using! mov

def lift (a y : M) : Model M →ₗ[ℝ] Tangent M y :=
  (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) y).inverse.toLinearMap

lemma lift_components {a y : M} (hy : y ∈ (extChartAt M.model a).source) (v : Tangent M y) :
    lift a y (components a y v) = v :=
  (isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mpr rfl

lemma lift_smooth (a : M) (v : Model M) :
    VectorFieldOn M (extChartAt M.model a).source (fun y => lift a y v) := by
  have he : components a a (lift a a v) = v :=
    ((isInvertible_mfderiv_extChartAt (I := M.model)
      (mem_extChartAt_source a)).inverse_apply_eq.mp rfl).symm
  have h := extend_smooth a (lift a a v)
  unfold Geometry.extend at h
  rw [he] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
lemma speed_deriv (hg : IsFlow g (Ico 0 T)) (ht : b-s ∈ Ioo 0 T)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) M.model γ s) (hi : I ∈ 𝓝 s)
    (A : Tangent M (γ s))
    (ha : HasDerivAt (fun r => components (γ s) (γ r) (velocity γ I r))
      (components (γ s) (γ s) A) s) :
    let x := γ s
    let v := velocity γ I s
    let k := g (b-s)
    HasDerivAt (fun r => speedSq (g (b-r)) γ I r)
      (2 * ricci k x v v + d (fun y => k.g y (Geometry.extend x v y) (Geometry.extend x v y)) x v +
        2 * k.g x v A) s := by
  let x := γ s
  let V := fun r => components x (γ r) (velocity γ I r)
  let v := velocity γ I s
  let k := g (b-s)
  let B : ℝ → Model M →ₗ[ℝ] Model M →ₗ[ℝ] ℝ := fun r =>
    ((g (b-r)).g (γ r)).compl₁₂ (lift x (γ r)) (lift x (γ r))
  have hx := mem_extChartAt_source (I := M.model) x
  have test (u w : Model M) : DifferentiableAt ℝ (fun r => B r u w) s :=
    (frozen hg ht hγ hi (isOpen_extChartAt_source x) hx
      (lift_smooth x u) (lift_smooth x w)).differentiableAt
  have hf := frozen hg ht hγ hi (isOpen_extChartAt_source x) hx
    (extend_smooth x v) (extend_smooth x v)
  rw [extend_self] at hf
  have H := moving_pair B test (V := V) ha hf
  have e (u w : Tangent M x) :
      B s (components x x u) (components x x w) = k.g x u w := by
    change k.g x (lift x x _) (lift x x _) = _
    rw [lift_components hx, lift_components hx]
  have e₁ : B s (components x x A) (V s) = k.g x v A := (e A v).trans (k.symm _ _ _)
  have e₂ : B s (V s) (components x x A) = k.g x v A := e v A
  rw [e₁,e₂,add_assoc,← two_mul] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hγ.continuousAt.eventually ((isOpen_extChartAt_source x).eventually_mem hx)]
    with r hr
  change speedSq (g (b-r)) γ I r =
    (g (b-r)).g (γ r) (lift x (γ r) (V r)) (lift x (γ r) (V r))
  unfold V
  rw [lift_components hr]
  rfl

lemma smooth_interior (hc : ActionMinimum.SmoothRoot b t γ)
    (hs : s ∈ Ioo 0 (backwardTime b t)) :
    MDifferentiableAt 𝓘(ℝ, ℝ) M.model γ s := by
  have hmem : Icc 0 (Real.sqrt (backwardTime b t)) ∈ 𝓝 (Real.sqrt s) :=
    Icc_mem_nhds (Real.sqrt_pos.2 hs.1) (Real.sqrt_lt_sqrt hs.1.le hs.2)
  have h := ((hc.contMDiffAt hmem).mdifferentiableAt (by simp)).comp
    (f := Real.sqrt) s (Real.hasDerivAt_sqrt hs.1.ne').differentiableAt.mdifferentiableAt
  apply h.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hs.1] with u hu
  exact congrArg γ (Real.sq_sqrt hu).symm

lemma acceleration_pair (dual : Specs.IndexGeometry.GEO12.TensorCalculus.metricDual)
    (compat : Specs.IndexGeometry.GEO12.TensorCalculus.compatible)
    (k : RiemannianMetric M) (x : M) (v : Tangent M x)
    (ric : Cotangent M x) (hr : ∀ w, ric w = ricci k x v w) (hs : 0 < s) :
    2 * ricci k x v v + d (fun y => k.g y (Geometry.extend x v y) (Geometry.extend x v y)) x v +
      2 * k.g x v ((1/2 : ℝ) • Geometry.gradient k (scalar k) x -
        (2 : ℝ) • sharp k x (ricci k x v) - (2 * s)⁻¹ • v -
        leviCivita k (Geometry.extend x v) x v) =
      d (scalar k) x v - 2 * ricci k x v v - k.g x v v / s := by
  have he := extend_smooth x v
  have eq := compat M k _ (isOpen_extChartAt_source x) _ _ _ he he he x (mem_extChartAt_source x)
  simp only [nabla, extend_self] at eq
  rw [k.symm x _ v] at eq
  let L : Cotangent M x := (mfderiv M.model 𝓘(ℝ, ℝ) (scalar k) x).toLinearMap
  have grad : k.g x v (Geometry.gradient k (scalar k) x) = d (scalar k) x v := dual M k x L v
  have rc : k.g x v (sharp k x (ricci k x v)) = ricci k x v v := by
    rw [← funext hr, dual]
  simp only [eq, map_sub, map_smul, smul_eq_mul, grad, rc]
  field_simp
  ring

lemma minimizing_rate
    (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T b p t x)
    (hc : ActionMinimum.SmoothRoot b t γ) (eq : ActionMinimum.Equation g b t γ)
    (hs : s ∈ Ioo 0 (backwardTime b t)) :
    let I := Icc 0 (backwardTime b t)
    let v := velocity γ I s
    let k := g (b-s)
    HasDerivAt (fun r => speedSq (g (b-r)) γ I r)
      (d (scalar k) (γ s) v - 2 * ricci k (γ s) v v - speedSq k γ I s / s) s := by
  have ht : b-s ∈ Ioo 0 T := by
    have h := hs.2
    unfold backwardTime at h
    constructor <;> linarith [hd.1,hd.2.2.1,hs.1]
  have hi := Icc_mem_nhds hs.1 hs.2
  have ha := (eq s (Ioo_subset_Ioc_self hs)).hasDerivAt hi
  have H := speed_deriv hg ht (smooth_interior hc hs) hi _ ha
  let L := TensorCalculus.ricciForm (g (b-s)) (γ s) (velocity γ (Icc 0 (backwardTime b t)) s)
  dsimp only at H
  rw [acceleration_pair TensorCalculus.metricDual TensorCalculus.compatible _ _ _ L (fun _ => rfl) hs.1] at H
  exact H

lemma energy_to_endpoint
    (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T b p t x)
    (hc : ActionMinimum.SmoothRoot b t γ) (eq : ActionMinimum.Equation g b t γ)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hs : ∀ s ∈ Ico 0 T, ∀ y, ∀ w : Tangent M y,
      |d (scalar (g s)) y w| ≤ D / (Real.sqrt (T-s))^3 * Real.sqrt ((g s).g y w w))
    (hp : ∀ s ∈ Ico 0 T, ∀ y, ∀ w : Tangent M y,
      |ricci (g s) y w w| ≤ D / (T-s) * (g s).g y w w)
    (hu : ordinary g b p t x ≤ B*(1+(distance (g t) p x).toReal^2 / backwardTime b t))
    (E : ℝ → ℝ) (W : ℝ)
    (he : ContinuousOn E (Icc 0 (Real.sqrt (backwardTime b t))))
    (hpos : ∀ r ∈ Icc 0 (Real.sqrt (backwardTime b t)), 0 ≤ E r)
    (hval : ∀ r ∈ Ioc 0 (Real.sqrt (backwardTime b t)),
      E r = (2*r)^2 * speedSq (g (b-r^2)) γ (Icc 0 (backwardTime b t)) (r^2) / 2)
    (hw : |W| ≤ Real.sqrt (backwardTime b t) * (2*A))
    (hsplit : leastAction g b p t x = (∫ r in Icc 0 (Real.sqrt (backwardTime b t)), E r) + W) :
    Real.sqrt (speedSq (g t) γ (Icc 0 (backwardTime b t)) (backwardTime b t)) ≤
      Real.sqrt ((1+12*D)*(1+2*B+2*A)) *
        ((Real.sqrt (b-t))⁻¹ + (distance (g t) p x).toReal / (b-t)) := by
  let τ := backwardTime b t
  let R := Real.sqrt τ
  have hτ : 0 < τ := sub_pos.mpr hd.2.1
  have hR : 0 < R := Real.sqrt_pos.mpr hτ
  have hsq : R^2 = τ := Real.sq_sqrt hτ.le
  suffices Real.sqrt (speedSq (g t) γ (Icc 0 τ) τ) ≤
      Real.sqrt ((1+12*D)*(1+2*B+2*A)) * (R⁻¹ + (distance (g t) p x).toReal / R^2) by
    rw [hsq] at this
    exact this
  refine terminal_speed hR hD hB hA ENNReal.toReal_nonneg he hpos ?_ ?_ ?_ hw
  · rw [hval R ⟨hR,le_rfl⟩, hsq, show b-τ = t by unfold τ backwardTime; ring]
  · intro r hr
    have hr0 : 0 < r := lt_trans (by positivity) hr.1
    have hσ : r^2 ∈ Ioo 0 τ :=
      ⟨by positivity, (pow_lt_pow_left₀ hr.2 hr0.le (by decide : 2 ≠ 0)).trans_eq hsq⟩
    have ht : b-r^2 ∈ Ico 0 T := by
      have h := hσ.2
      unfold τ backwardTime at h
      constructor <;> linarith [hd.1,hd.2.2.1,hσ.1]
    let v := velocity γ (Icc 0 τ) (r^2)
    let y := γ (r^2)
    let k := g (b-r^2)
    have hv : 0 ≤ k.g y v v := by
      by_cases hz : v = 0
      · simp [hz]
      exact (k.positive y v hz).le
    refine ⟨k.g y v v, d (scalar k) y v, ricci k y v v, hv, hval r ⟨hr0,hr.2.le⟩, ?_,
      scalar_rate_bound hD hr0 hd.2.2.1 (hs _ ht y v),
      ricci_rate_bound hD hv hr0 hd.2.2.1 (hp _ ht y v)⟩
    apply root_rate (v := fun σ => speedSq (g (b-σ)) γ (Icc 0 τ) σ) hr0 _
      (minimizing_rate hg hd hc eq hσ)
    filter_upwards [Ioc_mem_nhds hr0 hr.2] with u hu'
    exact hval u hu'
  · rw [hsq, ← hsplit]
    exact hu

end Speed

section Curvature
open RicciBounds
open private adapted from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GrowthContractions

theorem scalar_gradient_bound (k : RiemannianMetric M) (x : M) (v : Tangent M x) :
    |d (scalar k) x v| ≤ (M.dim : ℝ)^2 * jetNorm k 1 x * Real.sqrt (k.g x v v) := by
  obtain ⟨e,he,hv⟩ := adapted (basis x) (k.g x) (k.symm x) (k.positive x) v
  have tr : Resolves k x e := by
    intro F hf hf'
    exact GrowthContractions.trace_frame k e he (bilinearize F hf hf')
  have hc (I : Fin 5 → Fin M.dim) : |(jets k 1).val x (e ∘ I)| ≤ jetNorm k 1 x := by
    rw [jets_apply]
    exact jet_component k tr 1 I
  have H := double_trace_bound k x e he tr ((jets k 1).val x) hc v hv
  rw [TensorCalculus.scalarDerivative_eq]
  have heq : TensorCalculus.tracedRmD k x v = fun u w => traceMetric k x
      (fun y z => (jets k 1).val x ![v,y,u,w,z]) := by
    funext u w
    apply congrArg (traceMetric k x)
    funext y z
    erw [jets_apply, jet_one]
    rfl
  rw [heq]
  exact H

theorem typeI_rates {C : ℝ} (h : Closed M) (hT : 0 < T)
    (hg : IsFlow g (Ico 0 T)) (hc : TypeIBound g T C) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ s ∈ Ico 0 T, ∀ y, ∀ w : Tangent M y,
        |d (scalar (g s)) y w| ≤ D / (Real.sqrt (T-s))^3 * Real.sqrt ((g s).g y w w)) ∧
      (∀ s ∈ Ico 0 T, ∀ y, ∀ w : Tangent M y,
        |ricci (g s) y w w| ≤ D / (T-s) * (g s).g y w w) ∧
      (∀ s ∈ Ico 0 T, ∀ y, |scalar (g s) y| ≤ D / (T-s)) := by
  obtain ⟨A,ha,hs,hp⟩ := GrowthContractions.contract M g T C h hT hg hc
  obtain ⟨B,hb,hj⟩ := ParabolicScale.all_times delayed h hT hg hc
    (norm_continuous (convex_Ico _ _) hg.1 1)
  refine ⟨(M.dim : ℝ)^2 * B + A, by positivity, ?_, ?_, ?_⟩
  · intro s ht y w
    have hpos := sub_pos.mpr ht.2
    apply (scalar_gradient_bound _ _ _).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply (mul_le_mul_of_nonneg_left (hj s ht y) (sq_nonneg _)).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right ha) (by positivity)
  · intro s ht y w
    refine (hp s ht y w).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (sub_nonneg.mpr ht.2.le)) ?_)
    by_cases hw : w = 0
    · simp [hw]
    exact ((g s).positive y w hw).le
  · intro s ht y
    exact (hs s ht y).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (sub_nonneg.mpr ht.2.le))

end Curvature

open ActionMinimum

theorem endpoint_bound {C : ℝ} (h : Closed M) (hT : 0 < T)
    (hg : IsFlow g (Ico 0 T)) (hc : TypeIBound g T C) :
    ∃ A : ℝ, 0 < A ∧ ∀ b p t x, RegularDomain T b p t x →
      ∀ γ, Admissible g b p t x γ → action g b t γ = leastAction g b p t x →
        Real.sqrt (speedSq (g t) γ (Icc 0 (backwardTime b t)) (backwardTime b t)) ≤
          A * ((Real.sqrt (b-t))⁻¹ + (distance (g t) p x).toReal / (b-t)) := by
  obtain ⟨D,hD,hs,hp,hR⟩ := typeI_rates h hT hg hc
  obtain ⟨_,B,_,hB,hu⟩ := LengthGrowth.quadraticBounds M g T C h hT hg hc
  refine ⟨Real.sqrt ((1+12*D)*(1+2*B+2*D)), by positivity, ?_⟩
  intro b p t x hd γ ha he
  let τ := backwardTime b t
  let R := Real.sqrt τ
  let c := fun r : ℝ => γ (r^2)
  have hτ : 0 < τ := sub_pos.mpr hd.2.1
  have hr : 0 < R := Real.sqrt_pos.mpr hτ
  obtain ⟨had,eq⟩ := toRoot hτ ha
  obtain ⟨hsm,-,hel⟩ := regularity M g T b p t x h hg hd γ ha he
  have hm : MapsTo (fun r : ℝ => b-r^2) (Icc 0 R) (Ico 0 T) := by
    intro r hrr
    have hle : r^2 ≤ b-t := (pow_le_pow_left₀ hrr.1 hrr.2 2).trans_eq (Real.sq_sqrt hτ.le)
    constructor <;> linarith [hd.1,hd.2.2.1,sq_nonneg r]
  refine Speed.energy_to_endpoint hg hd hsm hel hD hB.le hD hs hp (hu b p t x hd).2
    (kineticTerm g b R c) (potentialIntegral g b t c) ?_ ?_ ?_
    (LengthGrowth.potential_bound h hg hd had hD hR) ?_
  · exact (continuous_speedSq hg.1 (by fun_prop) hm hsm (uniqueDiffOn_Icc hr)).div_const 2
  · exact fun r _ => div_nonneg (speedSq_nonneg _ _ _ _) (by norm_num)
  · intro r hrr
    unfold kineticTerm c
    rw [speedSq_square γ _ hτ hrr]
  · rw [← he, eq, split_action h hg hd had]
    rfl

/-- After the velocity estimate, only the contact construction remains. -/
theorem supports_of_variation
    (variation : ∀ {M : Manifold} {g : ℝ → RiemannianMetric M} {T b t : ℝ}
      {p x : M} {γ : ℝ → M}, Closed M → IsFlow g (Ico 0 T) →
      RegularDomain T b p t x → Admissible g b p t x γ →
      action g b t γ = leastAction g b p t x →
      Support g b p t (γ (backwardTime b t))
        (velocity γ (Icc 0 (backwardTime b t)) (backwardTime b t))) :
    Specs.IndexGeometry.GEO12.LengthFirst.supports := by
  intro M g T C h hT hg hc
  obtain ⟨A,hA,H⟩ := endpoint_bound h hT hg hc
  refine ⟨A,hA,?_⟩
  intro b p t x hd γ ha he
  have hx := ha.2.1
  subst x
  exact ⟨_,HEq.rfl,variation h hg hd ha he,H b p t _ hd γ ha he⟩

namespace Tail
open ChartComparison
open private joinCurve transfer sameSpeed speedFormula from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionChartComparison

variable {l R S : ℝ} {c q : ℝ → M}

lemma speed_local {r : ℝ} {I J : Set ℝ} (hi : I ∈ 𝓝 r) (hj : J ∈ 𝓝 r)
    (he : c =ᶠ[𝓝 r] q) (k : RiemannianMetric M) :
    speedSq k c I r = speedSq k q J r := by
  rw [sameSpeed he]
  unfold speedSq velocity
  rw [mfderivWithin_of_mem_nhds hi, mfderivWithin_of_mem_nhds hj]

lemma speed_restrict {I J : Set ℝ} (hi : Icc l R ⊆ I) (hj : Icc l R ⊆ J)
    (he : EqOn c q (Icc l R)) (k : ℝ → RiemannianMetric M) :
    (fun r => speedSq (k r) c I r) =ᵐ[volume.restrict (Icc l R)]
      fun r => speedSq (k r) q J r := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hn := Icc_mem_nhds hr.1 hr.2
  exact speed_local (mem_of_superset hn hi) (mem_of_superset hn hj)
    (eventuallyEq_of_mem hn he) _

lemma density_restrict {I J : Set ℝ} (hi : Icc l R ⊆ I) (hj : Icc l R ⊆ J)
    (he : EqOn c q (Icc l R)) :
    (∫ r in Icc l R, ChartComparison.density g b I c r) =
    ∫ r in Icc l R, ChartComparison.density g b J q r := by
  apply integral_congr_ae
  filter_upwards [speed_restrict hi hj he (fun r => g (b-r^2)),
    ae_restrict_mem measurableSet_Icc] with r hr hmem
  unfold ChartComparison.density
  rw [hr, he hmem]

lemma split {F : ℝ → ℝ} (hl : 0 ≤ l) (hr : l ≤ R) (hf : IntegrableOn F (Icc 0 R)) :
    (∫ r in Icc 0 R, F r) = (∫ r in Icc 0 l, F r) + ∫ r in Icc l R, F r := by
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr
    (hf.mono_set (Icc_subset_Icc le_rfl hr))
  have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr
    (hf.mono_set (Icc_subset_Icc hl le_rfl))
  have e := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [intervalIntegral.integral_of_le hl, intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_of_le (hl.trans hr)] at e
  simpa only [integral_Icc_eq_integral_Ioc] using e.symm

lemma patch {u : ℝ} {y : M} (hc : RootAdmissible g b p t x c)
    (hl : 0 ≤ l) (hr : l ≤ Real.sqrt (backwardTime b t))
    (hs : l < Real.sqrt (backwardTime b u))
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ q (Icc l (Real.sqrt (backwardTime b u))))
    (he : q l = c l) (hy : q (Real.sqrt (backwardTime b u)) = y) :
    ∃ f, RootAdmissible g b p u y f ∧ EqOn f c (Icc 0 l) ∧
      EqOn f q (Icc l (Real.sqrt (backwardTime b u))) := by
  let S := Real.sqrt (backwardTime b u)
  let f := fun r => if r ≤ l then c r else q r
  have h1 : EqOn f c (Icc 0 l) := fun _ h => ite_eq_left h.2
  have h2 : EqOn f q (Icc l S) := by
    intro r h
    rcases h.1.eq_or_lt with e | e
    · subst r; simp [f,he]
    · exact ite_eq_right e.not_ge
  have sub := Icc_subset_Icc (a₁ := (0:ℝ)) le_rfl hr
  have sub' : Icc 0 l ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.le
  have sub'' : Icc l S ⊆ Icc 0 S := Icc_subset_Icc hl le_rfl
  refine ⟨f,⟨(h1 (left_mem_Icc.mpr hl)).trans hc.1,
    (h2 (right_mem_Icc.mpr hs.le)).trans hy,?_,?_⟩,h1,h2⟩
  · exact joinCurve hl hs.le (transfer hc.2.2.1 sub h1)
      (transfer (curveAC_of_smooth hq) Subset.rfl h2)
  · have hi : IntegrableOn (speedSq (g b) q (Icc l S)) (Icc l S) := by
      have ht : MapsTo (fun _ : ℝ => b) (Icc l S) univ := mapsTo_univ _ _
      have sm : SmoothMetrics (fun _ => g b) (univ : Set ℝ) := by
        intro U ho X Y hX hY
        exact ((g b).smooth U ho X Y hX hY).comp contMDiff_snd.contMDiffOn (fun _ h => h.2)
      exact (continuous_speedSq sm continuousOn_const ht hq (uniqueDiffOn_Icc hs)).integrableOn_Icc
    change IntegrableOn (speedSq (g b) f (Icc 0 S)) (Icc 0 S)
    nth_rw 2 [← Icc_union_Icc_eq_Icc hl hs.le]
    exact integrableOn_union.mpr ⟨(hc.2.2.2.mono_set sub).congr_fun_ae
      (speed_restrict sub sub' h1.symm (fun _ => g b)),
      hi.congr_fun_ae (speed_restrict Subset.rfl sub'' h2.symm (fun _ => g b))⟩

def integral (g : ℝ → RiemannianMetric M) (b l R : ℝ) (c : ℝ → M) :=
  ∫ r in Icc l R, ChartComparison.density g b (Icc l R) c r

lemma split_action_at (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T b p t x) (hc : RootAdmissible g b p t x c)
    (hl : 0 ≤ l) (hr : l ≤ Real.sqrt (backwardTime b t)) :
    rootAction g b t c = integral g b 0 l c + integral g b l (Real.sqrt (backwardTime b t)) c := by
  let R := Real.sqrt (backwardTime b t)
  obtain ⟨hk,hv⟩ := root_terms_integrable h hg hd hc
  have hi : IntegrableOn (ChartComparison.density g b (Icc 0 R) c) (Icc 0 R) :=
    hk.integrable.add hv
  exact (split hl hr hi).trans (congrArg₂ (· + ·)
    (density_restrict (Icc_subset_Icc le_rfl hr) Subset.rfl (fun _ _ => rfl))
    (density_restrict (Icc_subset_Icc hl le_rfl) Subset.rfl (fun _ _ => rfl)))

lemma comparison {u : ℝ} {y : M}
    (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T b p t x) (hc : RootAdmissible g b p t x c)
    (hm : rootAction g b t c = leastAction g b p t x)
    (hu : RegularDomain T b p u y)
    (hl : 0 ≤ l) (hr : l ≤ Real.sqrt (backwardTime b t))
    (hs : l < Real.sqrt (backwardTime b u))
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ q (Icc l (Real.sqrt (backwardTime b u))))
    (he : q l = c l) (hy : q (Real.sqrt (backwardTime b u)) = y) :
    leastAction g b p u y - leastAction g b p t x ≤
      integral g b l (Real.sqrt (backwardTime b u)) q -
      integral g b l (Real.sqrt (backwardTime b t)) c := by
  obtain ⟨f,hf,h1,h2⟩ := patch hc hl hr hs hq he hy
  obtain ⟨ha,ha'⟩ := fromRoot (sub_pos.mpr hu.2.1) hf
  have hmin : leastAction g b p u y ≤ rootAction g b u f :=
    csInf_le (actions_bddBelow h hg hu) ⟨_,ha,ha'.symm⟩
  have eq {i j : ℝ} {c q : ℝ → M} (he : EqOn c q (Icc i j)) :
      integral g b i j c = integral g b i j q :=
    density_restrict Subset.rfl Subset.rfl he
  rw [split_action_at h hg hu hf hl hs.le, eq h1, eq h2] at hmin
  rw [← hm, split_action_at h hg hd hc hl hr]
  linarith

open ActionVariation

def chartL (g : ℝ → RiemannianMetric M) (b : ℝ) (a : M)
    (z : ℝ × Model M × Model M) :=
  lagrangian (chartMetric g b a) (chartPotential g b a) z.1 z.2.1 z.2.2

lemma chart_integral (a : M) {Q : ℝ → Model M} (hc : ContinuousOn c (Icc l R))
    (hm : MapsTo c (Icc l R) (extChartAt M.model a).source)
    (he : EqOn (extChartAt M.model a ∘ c) Q (Icc l R)) :
    integral g b l R c = ∫ r in Icc l R, chartL g b a (r,Q r,deriv Q r) := by
  apply integral_congr_ae
  filter_upwards [speedFormula (@velocity_components M) (@coordQuad_components M)
    Subset.rfl hc hm he (fun r => g (b-r^2)), ae_restrict_mem measurableSet_Icc] with r hr h
  have hy : (extChartAt M.model a).symm (Q r) = c r := by
    rw [← he h]
    exact (extChartAt M.model a).left_inv (hm h)
  simp only [ChartComparison.density, chartL, lagrangian, chartMetric, chartPotential,
    Matrix.of_apply, hy, hr]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun y => (g (b-r^2)).g y (coordField a i y) (coordField a j y) *
    deriv Q r i * deriv Q r j) hy.symm

section Affine
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A change of terminal root time with fixed initial time l. The
terminal displacement is (R-l) • w and the ratio of durations is α. -/
def deform (Q : ℝ → E) (l α : ℝ) (w : E) (s : ℝ) :=
  let r := l + (s-l)/α
  Q r + (r-l) • w

def variedDensity (L : ℝ × E × E → ℝ) (l r : ℝ) (u v : E) (h : ℝ × E) :=
  (1+h.1) * L (r + (r-l)*h.1, u + (r-l) • h.2, (1+h.1)⁻¹ • (v+h.2))

lemma deform_smooth {Q : ℝ → E} (hq : ContDiffOn ℝ ∞ Q (Icc l R)) {α : ℝ}
    (ha : 0 < α) (hs : S = l + α*(R-l)) (w : E) :
    ContDiffOn ℝ ∞ (deform Q l α w) (Icc l S) := by
  have hm : MapsTo (fun s => l+(s-l)/α) (Icc l S) (Icc l R) := by
    intro s h
    refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h.1) ha.le), ?_⟩
    rw [← le_sub_iff_add_le', div_le_iff₀ ha]
    linarith [h.2]
  unfold deform
  exact (hq.comp (by fun_prop) hm).add (by fun_prop)

lemma deform_integral {Q : ℝ → E} (L : ℝ × E × E → ℝ)
    (hq : ContDiffOn ℝ ∞ Q (Icc l R)) (hl : l < R)
    {α : ℝ} (ha : 0 < α) (hs : S = l + α*(R-l)) (w : E) :
    (∫ s in Icc l S, L (s,deform Q l α w s,deriv (deform Q l α w) s)) =
    ∫ r in Icc l R, variedDensity L l r (Q r) (deriv Q r) (α-1,w) := by
  let F := fun s => L (s,deform Q l α w s,deriv (deform Q l α w) s)
  have hS : l < S := by rw [hs]; exact lt_add_of_pos_right _ (mul_pos ha (sub_pos.mpr hl))
  have ch := intervalIntegral.smul_integral_comp_mul_add (a := l) (b := R) F α (l-α*l)
  rw [show α*l+(l-α*l) = l by ring, show α*R+(l-α*l) = S by rw [hs];ring,
    intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hS.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    smul_eq_mul, ← integral_const_mul] at ch
  refine ch.symm.trans ?_
  apply integral_congr_ae
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  let s := α*r+(l-α*l)
  let f := fun s => l+(s-l)/α
  have hf : f s = r := by unfold f s; field_simp; ring
  have df : HasDerivAt f α⁻¹ s := by
    simpa [f,one_div] using (((hasDerivAt_id' s).sub_const l).div_const α).const_add l
  have dq : HasDerivAt Q (deriv Q r) (f s) := by
    rw [hf]
    exact ((hq.contDiffAt (Icc_mem_nhds hr.1 hr.2)).differentiableAt (by simp)).hasDerivAt
  have eq : deriv (deform Q l α w) s = α⁻¹ • (deriv Q r+w) := by
    rw [smul_add]
    exact ((dq.scomp s df).add ((df.sub_const l).smul_const w)).deriv
  change α * L (s,deform Q l α w s,deriv (deform Q l α w) s) = _
  rw [eq, show deform Q l α w s = Q r + (r-l) • w by
    change Q (f s) + (f s-l) • w = _; rw [hf]]
  simp only [variedDensity, add_sub_cancel]
  rw [show r+(r-l)*(α-1) = s by unfold s; ring]
end Affine

lemma affine_comparison {u : ℝ} {y a : M} {Q : ℝ → Model M}
    (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T b p t x) (hc : RootAdmissible g b p t x c)
    (hm : rootAction g b t c = leastAction g b p t x)
    (hu : RegularDomain T b p u y)
    (hl : 0 ≤ l) (hr : l < R) (hR : R = Real.sqrt (backwardTime b t))
    (hS : S = Real.sqrt (backwardTime b u))
    (hmq : MapsTo c (Icc l R) (extChartAt M.model a).source)
    (heq : EqOn (extChartAt M.model a ∘ c) Q (Icc l R))
    (hq : ContDiffOn ℝ ∞ Q (Icc l R)) {α : ℝ} (ha : 0 < α)
    (hs : S = l + α*(R-l)) (w : Model M)
    (htail : ∀ r ∈ Icc l R, Q r + (r-l) • w ∈ (extChartAt M.model a).target)
    (hy : (extChartAt M.model a).symm (Q R + (R-l) • w) = y) :
    leastAction g b p u y - leastAction g b p t x ≤
      (∫ r in Icc l R, variedDensity (chartL g b a) l r (Q r) (deriv Q r) (α-1,w)) -
      ∫ r in Icc l R, chartL g b a (r,Q r,deriv Q r) := by
  subst R S
  let R := Real.sqrt (backwardTime b t)
  let S := Real.sqrt (backwardTime b u)
  let e := extChartAt M.model a
  let D := deform Q l α w
  let f := e.symm ∘ D
  have hls : l < S := by rw [show S = _ from hs]; exact lt_add_of_pos_right _ (by
    exact mul_pos ha (sub_pos.mpr hr))
  have hD : MapsTo D (Icc l S) e.target := by
    intro s h'
    apply htail
    refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h'.1) ha.le),?_⟩
    rw [← le_sub_iff_add_le', div_le_iff₀ ha]
    change s-l ≤ (R-l)*α
    have hh : S = l + α*(R-l) := hs
    linarith [h'.2]
  have hf : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ f (Icc l S) :=
    (contMDiffOn_extChartAt_symm a).comp (deform_smooth hq ha hs w).contMDiffOn hD
  have hfl : f l = c l := by
    have hq' : Q l = e (c l) := (heq (left_mem_Icc.mpr hr.le)).symm
    simpa [f,D,deform,hq'] using e.left_inv (hmq (left_mem_Icc.mpr hr.le))
  have hfy : f S = y := by
    have ee : l+(S-l)/α = R := by
      rw [show S = l + α*(R-l) from hs]; field_simp; ring
    change e.symm (Q (l+(S-l)/α) + (l+(S-l)/α-l) • w) = _
    rw [ee]; exact hy
  have h1 := comparison h hg hd hc hm hu hl hr.le hls hf hfl hfy
  have ec : ContinuousOn c (Icc l R) := hc.2.2.1.1.mono (Icc_subset_Icc hl le_rfl)
  have h2 : EqOn (e ∘ f) D (Icc l S) := fun _ hm' => e.right_inv (hD hm')
  have h3 : MapsTo f (Icc l S) e.source := fun _ hm' => e.map_target (hD hm')
  rw [chart_integral a ec hmq heq, chart_integral a hf.continuousOn h3 h2] at h1
  rw [← deform_integral _ hq hr ha hs w]
  exact h1

section BoundaryTerm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First variation of the integrand on the fixed interval. The derivative
of the affine parameter change also multiplies the Lagrangian. -/
lemma varied_derivative {L : ℝ × E × E → ℝ} {u v : E} {r : ℝ}
    {A : (ℝ × E × E) →L[ℝ] ℝ} (hL : HasFDerivAt L A (r,u,v)) (h : ℝ × E) :
    HasDerivAt (fun z : ℝ => variedDensity L l r u v (z • h))
      (h.1 * L (r,u,v) + A ((r-l)*h.1,(r-l) • h.2,h.2 - h.1 • v)) 0 := by
  let f := fun z : ℝ => (r+(r-l)*(z*h.1), u+(r-l) • (z • h.2),
      (1+z*h.1)⁻¹ • (v+z • h.2))
  have ht := (hasDerivAt_id' (0:ℝ)).mul_const h.1
  have hw := (hasDerivAt_id' (0:ℝ)).smul_const h.2
  have hs := (ht.const_add 1).inv (by simp)
  have df : HasDerivAt f ((r-l)*h.1,(r-l) • h.2,h.2 - h.1 • v) 0 := by
    simpa [f,sub_eq_add_neg] using!
      ((ht.const_mul (r-l)).const_add r).prodMk
        (((hw.const_smul (r-l)).const_add u).prodMk (hs.smul (hw.const_add v)))
  have eq : f 0 = (r,u,v) := by simp [f]
  have H := (ht.const_add 1).mul ((show HasFDerivAt L A (f 0) by rwa [eq]).comp_hasDerivAt 0 df)
  simp only [one_mul,zero_mul,add_zero,Function.comp_apply,eq] at H
  exact H

def boundary (L : ℝ × E × E → ℝ) (Q V : ℝ → E) (P : ℝ → E →L[ℝ] ℝ)
    (l : ℝ) (h : ℝ × E) (r : ℝ) :=
  (r-l) * (h.1 * (L (r,Q r,V r) - P r (V r)) + P r h.2)

/-- The velocity terms cancel by the momentum equation. This identifies
the integrand variation as a derivative in the original root time. -/
lemma boundary_derivative {L : ℝ × E × E → ℝ} {Q V : ℝ → E} {P : ℝ → E →L[ℝ] ℝ}
    {r : ℝ} {A : (ℝ × E × E) →L[ℝ] ℝ} {W : E} {F : E →L[ℝ] ℝ}
    (hL : HasFDerivAt L A (r,Q r,V r)) (hq : HasDerivAt Q (V r) r)
    (hv : HasDerivAt V W r) (hp : HasDerivAt P F r)
    (hu : ∀ w, A (0,w,0) = F w) (hw : ∀ w, A (0,0,w) = P r w) (h : ℝ × E) :
    HasDerivAt (boundary L Q V P l h)
      (h.1 * L (r,Q r,V r) + A ((r-l)*h.1,(r-l) • h.2,h.2 - h.1 • V r)) r := by
  have dL := hL.comp_hasDerivAt (f := fun t => (t,Q t,V t)) r
    ((hasDerivAt_id' r).prodMk (hq.prodMk hv))
  have H := ((hasDerivAt_id' r).sub_const l).mul
    (((dL.sub (hp.clm_apply hv)).const_mul h.1).add (hp.clm_apply (hasDerivAt_const r h.2)))
  have e₁ : A (1,V r,W) = A (1,0,0) + F (V r) + P r W := by
    rw [← hu, ← hw, ← map_add, ← map_add]
    simp
  have e₂ : A ((r-l)*h.1,(r-l) • h.2,h.2 - h.1 • V r) =
      (r-l)*h.1 * A (1,0,0) + (r-l)*F h.2 + (P r h.2 - h.1 * P r (V r)) := by
    rw [← hu, ← hw, ← hw, ← smul_eq_mul ((r-l)*h.1) (A _), ← map_smul, ← smul_eq_mul (r-l) (A _),
      ← map_smul, ← smul_eq_mul h.1 (A _), ← map_smul, ← map_sub, ← map_add, ← map_add]
    simp
  convert H using 1
  · rfl
  simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,e₁,e₂,map_zero]
  ring

/-- Uniform quadratic remainder for a family over a closed interval,
including one-sided endpoint variations. -/
lemma quadratic_remainder {K : Set E} (hk : IsCompact K) (hu : UniqueDiffOn ℝ K)
    (hv : Convex ℝ K) (h0 : (0:E) ∈ K) (hl : l < R)
    {G : ℝ × E → ℝ} (hs : ContDiffOn ℝ 2 G (Icc l R ×ˢ K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc l R, ∀ h ∈ K, ∀ d : ℝ,
      HasDerivAt (fun z : ℝ => G (r,z • h)) d 0 →
      G (r,h) - G (r,0) ≤ d + C*‖h‖^2 := by
  let U := Icc l R ×ˢ K
  have hv' := (convex_Icc l R).prod hv
  have hu' : UniqueDiffOn ℝ U := (uniqueDiffOn_Icc hl).prod hu
  let D := fderivWithin ℝ G U
  have hd : ContDiffOn ℝ 1 D U := hs.fderivWithin hu' (by norm_num)
  obtain ⟨C,hC⟩ := hd.exists_lipschitzOnWith (by simp) hv' (isCompact_Icc.prod hk)
  refine ⟨C,C.coe_nonneg,?_⟩
  intro r hr h hh d hder
  have e : (r,(0:E)) ∈ U := ⟨hr,h0⟩
  have f : (r,h) ∈ U := ⟨hr,hh⟩
  have der (z) (hz : z ∈ U) : HasFDerivWithinAt G (D z) U z :=
    (hs.differentiableOn (by norm_num) z hz).hasFDerivWithinAt
  have hpath : MapsTo (fun z : ℝ => (r,z • h)) (Icc 0 1) U := by
    intro z hz
    refine ⟨hr,?_⟩
    simpa using hv h0 hh (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel 1 z)
  have dpath : HasDerivAt (fun z : ℝ => (r,z • h)) (0,h) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) r).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const h)
  have hD := (der _ (hpath (left_mem_Icc.mpr zero_le_one))).comp_hasDerivWithinAt
    0 dpath.hasDerivWithinAt hpath
  have u := uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)
  have eq := (hder.hasDerivWithinAt.derivWithin u).symm.trans (hD.derivWithin u)
  simp only [zero_smul] at eq
  have H := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := D (r,0)) (C := (C:ℝ)*‖h‖) (s := segment ℝ (r,(0:E)) (r,h))
    (f' := D) (fun z hz => (der z (hv'.segment_subset e f hz)).mono (hv'.segment_subset e f))
    (by
      intro z hz
      have hz' : dist z (r,(0:E)) ≤ ‖h‖ := by
        apply (convex_closedBall (r,(0:E)) ‖h‖).segment_subset _ _ hz
        · simp
        · simp [Prod.dist_eq]
      rw [← dist_eq_norm]
      exact (hC.dist_le_mul _ (hv'.segment_subset e f hz) _ e).trans
        (mul_le_mul_of_nonneg_left hz' C.coe_nonneg))
    (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  simp only [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _), Real.norm_eq_abs] at H
  rw [eq]
  linarith [(le_abs_self _).trans H]

theorem variation_upper {K : Set (ℝ × E)} (hk : IsCompact K) (hu : UniqueDiffOn ℝ K)
    (hv : Convex ℝ K) (h0 : (0:ℝ × E) ∈ K) (hl : l < R)
    {L : ℝ × E × E → ℝ} {Q V : ℝ → E} {P : ℝ → E →L[ℝ] ℝ}
    (hV : ContinuousOn V (Icc l R)) (hP : ContinuousOn P (Icc l R))
    (hs : ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × E) =>
        variedDensity L l z.1 (Q z.1) (V z.1) z.2) (Icc l R ×ˢ K))
    (he : ∀ r ∈ Ioo l R, ∃ (A : (ℝ × E × E) →L[ℝ] ℝ) (W : E) (F : E →L[ℝ] ℝ),
      HasFDerivAt L A (r,Q r,V r) ∧ HasDerivAt Q (V r) r ∧
      HasDerivAt V W r ∧ HasDerivAt P F r ∧
      (∀ w, A (0,w,0) = F w) ∧ (∀ w, A (0,0,w) = P r w)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ K,
      (∫ r in Icc l R, variedDensity L l r (Q r) (deriv Q r) h) -
      (∫ r in Icc l R, L (r,Q r,deriv Q r)) ≤ boundary L Q V P l h R + C*‖h‖^2 := by
  let G := fun z : ℝ × (ℝ × E) => variedDensity L l z.1 (Q z.1) (V z.1) z.2
  obtain ⟨C,hC,hrem⟩ := quadratic_remainder hk hu hv h0 hl hs
  refine ⟨(R-l)*C,mul_nonneg (sub_nonneg.mpr hl.le) hC,?_⟩
  intro h hh
  have cont (a) (ha : a ∈ K) : ContinuousOn (fun r => G (r,a)) (Icc l R) :=
    hs.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨hr,ha⟩)
  have base (r : ℝ) : G (r,0) = L (r,Q r,V r) := by simp [G,variedDensity]
  have hc : ContinuousOn (boundary L Q V P l h) (Icc l R) := by
    have hL : ContinuousOn (fun r => L (r,Q r,V r)) (Icc l R) :=
      (cont 0 h0).congr (fun r _ => (base r).symm)
    unfold boundary
    exact (continuousOn_id.sub continuousOn_const).mul
      ((continuousOn_const.mul (hL.sub (hP.clm_apply hV))).add
        (hP.clm_apply continuousOn_const))
  have hd (r) (hr : r ∈ Ioo l R) : ∃ d : ℝ, HasDerivAt (boundary L Q V P l h) d r ∧
      G (r,h) - G (r,0) - C*‖h‖^2 ≤ d := by
    obtain ⟨A,W,F,hL,hq,hv',hp,hu',hw⟩ := he r hr
    refine ⟨_,boundary_derivative hL hq hv' hp hu' hw h,?_⟩
    exact sub_le_iff_le_add.mpr
      (hrem r (Ioo_subset_Icc_self hr) h hh _ (varied_derivative hL h))
  choose! D hd' hle using hd
  have i1 := (cont h hh).integrableOn_Icc (μ := volume)
  have i2 := (cont 0 h0).integrableOn_Icc (μ := volume)
  have i12 : IntegrableOn (fun r => G (r,h) - G (r,0)) (Icc l R) := i1.sub i2
  have i3 : IntegrableOn (fun _ => C*‖h‖^2) (Icc l R) := continuousOn_const.integrableOn_Icc
  have H := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g' := D) (φ := fun r => G (r,h) - G (r,0) - C*‖h‖^2) hl.le hc
    (fun r hr => (hd' r hr).hasDerivWithinAt)
    ((i1.sub i2).sub i3) hle
  rw [intervalIntegral.integral_of_le hl.le, ← integral_Icc_eq_integral_Ioc,
    integral_sub i12 i3, integral_sub i1 i2, setIntegral_const,
    Real.volume_real_Icc_of_le hl.le, smul_eq_mul,
    show boundary L Q V P l h l = 0 by simp [boundary], sub_zero] at H
  have hder : deriv Q =ᵐ[volume.restrict (Icc l R)] V := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    obtain ⟨_,_,_,_,hq,-⟩ := he r hr
    exact hq.deriv
  have e1 : (∫ r in Icc l R, variedDensity L l r (Q r) (deriv Q r) h) =
      ∫ r in Icc l R, G (r,h) := integral_congr_ae
    (hder.mono fun r hr => congrArg (fun w => variedDensity L l r (Q r) w h) hr)
  have e2 : (∫ r in Icc l R, L (r,Q r,deriv Q r)) =
      ∫ r in Icc l R, G (r,0) := integral_congr_ae
    (hder.mono fun r hr => (congrArg (fun w => L (r,Q r,w)) hr).trans (base r).symm)
  rw [e1,e2,mul_assoc]
  exact sub_le_iff_le_add.mp H

end BoundaryTerm

section Polynomial
open private spatial from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionChartEquation

def sqSize {n : ℕ} (v : ℝ × (Fin n → ℝ)) := v.1^2 + ∑ i, v.2 i ^ 2

lemma sqSize_bound {n : ℕ} (v : ℝ × (Fin n → ℝ)) : ‖v‖^2 ≤ sqSize v := by
  have h : 0 ≤ sqSize v := by unfold sqSize; positivity
  have h1 : ‖v‖ ≤ Real.sqrt (sqSize v) := by
    rw [Prod.norm_mk, max_le_iff, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    constructor
    · exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    · apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((Finset.single_le_sum
        (f := fun j => v.2 j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left (sq_nonneg _)))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt h)

lemma sqSize_zero {n : ℕ} {f : ℝ → ℝ × (Fin n → ℝ)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hz : f s = 0) :
    HasDerivAt (fun u => sqSize (f u)) 0 s := by
  have h (a : ℝ → ℝ) (ha : DifferentiableAt ℝ a s) (he : a s = 0) :
      HasDerivAt (fun u => a u ^ 2) 0 s := by simpa [he] using! ha.hasDerivAt.pow 2
  have H := (h _ hf.fst (by simp [hz])).add (HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => h (fun u => (f u).2 i) (by fun_prop) (by simp [hz]))
  simpa [sqSize] using! H

def increment {n : ℕ} (b t l : ℝ) (z : Fin n → ℝ) (s : ℝ) (w : Fin n → ℝ) :=
  let R := Real.sqrt (b-t)
  ((Real.sqrt (b-s)-R)/(R-l), (R-l)⁻¹ • (w-z))

def majorant {n : ℕ} (b t l L D C : ℝ) (z : Fin n → ℝ) (P : (Fin n → ℝ) →L[ℝ] ℝ)
    (s : ℝ) (w : Fin n → ℝ) :=
  L + ((Real.sqrt (b-s)-Real.sqrt (b-t))*D + P (w-z)) + C*sqSize (increment b t l z s w)

lemma majorant_smooth {n : ℕ} (ht : t < b) (L D C : ℝ)
    (z : Fin n → ℝ) (P : (Fin n → ℝ) →L[ℝ] ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (majorant b t l L D C z P)) (t,z) := by
  have h : b - (t,z).1 ≠ 0 := (sub_pos.mpr ht).ne'
  unfold Function.uncurry majorant increment sqSize
  dsimp
  have hne : b-t ≠ 0 := h
  fun_prop (disch := first | exact hne | positivity)

lemma majorant_space {n : ℕ} (L D C : ℝ)
    (z : Fin n → ℝ) (P : (Fin n → ℝ) →L[ℝ] ℝ) :
    HasFDerivAt (majorant b t l L D C z P t) P z := by
  have hd : DifferentiableAt ℝ (majorant b t l L D C z P t) z := by
    unfold majorant increment sqSize
    dsimp
    fun_prop
  suffices h : fderiv ℝ (majorant b t l L D C z P t) z = P by have H := hd.hasFDerivAt; rw [h] at H; exact H
  ext v
  let f := fun u : ℝ => z + u • v
  have hf : HasDerivAt f v 0 := by simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have he : f 0 = z := by simp [f]
  have H := (show DifferentiableAt ℝ (majorant b t l L D C z P t) (f 0) by rwa [he])
    |>.hasFDerivAt.comp_hasDerivAt 0 hf
  have hq := sqSize_zero (f := fun u => increment b t l z t (f u)) (s := 0)
    (by unfold increment; dsimp; fun_prop) (by simp [increment, he])
  have hp := P.hasFDerivAt.comp_hasDerivAt 0 (hf.sub_const z)
  have h1 := ((hp.const_add ((Real.sqrt (b-t)-Real.sqrt (b-t))*D)).const_add L).add
    (hq.const_mul C)
  rw [he] at H
  exact (H.unique h1).trans (by simp)

lemma majorant_time {n : ℕ} (ht : t < b) (L D C : ℝ)
    (z : Fin n → ℝ) (P : (Fin n → ℝ) →L[ℝ] ℝ) :
    HasDerivAt (fun s => majorant b t l L D C z P s z) (-D / (2 * Real.sqrt (b-t))) t := by
  have hn := (sub_pos.mpr ht).ne'
  have hr := ((hasDerivAt_id' t).const_sub b).sqrt hn
  have hq := sqSize_zero (f := fun s => increment b t l z s z) (s := t)
    (by unfold increment; dsimp; fun_prop (disch := exact hn)) (by simp [increment])
  have H := (((((hr.sub_const (Real.sqrt (b-t))).mul_const D).add_const (P (z-z))).const_add L).add
    (hq.const_mul C))
  convert H using 1
  · rfl
  ring

theorem support_of_majorant {v : Tangent M x} (ht : t < b)
    (D C : ℝ) (P : Model M →L[ℝ] ℝ)
    (hD : D = 2 * (b-t) * (scalar (g t) x - (g t).g x v v))
    (hP : ∀ w, P (components x x w) = (g t).g x w ((2 * Real.sqrt (b-t)) • v))
    (hm : ∀ᶠ z in 𝓝[Ici (0:ℝ) ×ˢ (univ : Set M)] (t,x),
      leastAction g b p z.1 z.2 ≤ majorant b t l (leastAction g b p t x) D C
        (extChartAt M.model x x) P z.1 (extChartAt M.model x z.2)) :
    Support g b p t x v := by
  let e := extChartAt M.model x
  let F := majorant b t l (leastAction g b p t x) D C (e x) P
  have hf : ContDiffAt ℝ ∞ (Function.uncurry F) (t,e x) := majorant_smooth ht _ _ _ _ _
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e x := contMDiffAt_extChartAt
  have hs := majorant_space (b := b) (t := t) (l := l) (leastAction g b p t x) D C (e x) P
  refine ⟨fun s y => F s (e y), ?_, hm, ?_,
    hs.differentiableAt.mdifferentiableAt.comp x (he.mdifferentiableAt (by simp)), ?_, ?_⟩
  · simp [F, majorant, increment, sqSize]
  · have hx : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × Model M) ∞
        (fun z : ℝ × M => (z.1,e z.2)) (t,x) :=
      contMDiffAt_fst.prodMk_space (he.comp (t,x) contMDiffAt_snd)
    exact (hf.contMDiffAt.comp (f := fun z : ℝ × M => (z.1,e z.2)) (t,x) hx).contMDiffWithinAt
  · apply Transport.Native.metric_ext
    intro i
    unfold Geometry.gradient
    erw [Transport.Native.sharp_basis, spatial hs.differentiableAt (EventuallyEq.rfl), hs.fderiv]
    exact hP _
  · have hd := majorant_time (l := l) ht (leastAction g b p t x) D C (e x) P
    convert hd.hasDerivWithinAt using 1
    have hpos := Real.sqrt_pos.mpr (sub_pos.mpr ht)
    rw [hD]
    field_simp
    rw [Real.sq_sqrt (sub_pos.mpr ht).le]
    ring
end Polynomial

section EL
open ActionVariation
open private shift lag_deriv force_eq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionWeakVariation
variable {n : ℕ}
local notation "E" => (Fin n → ℝ)
variable {G : ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : ℝ × (Fin n → ℝ) → ℝ} {O : Set (Fin n → ℝ)}

def covec (v : E) : E →L[ℝ] ℝ :=
  ∑ i, v i • ContinuousLinearMap.proj i

lemma covec_eval (v w : E) : covec v w = ∑ i, v i * w i := by
  simp [covec]

lemma lagrangian_smooth
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) (Icc l R ×ˢ O))
    (hu : ContDiffOn ℝ ∞ U (Icc l R ×ˢ O)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E × E => lagrangian G U z.1 z.2.1 z.2.2)
      (Icc l R ×ˢ (O ×ˢ univ)) := by
  have hm : MapsTo (fun z : ℝ × E × E => (z.1,z.2.1))
      (Icc l R ×ˢ (O ×ˢ univ)) (Icc l R ×ˢ O) := fun _ hz => ⟨hz.1,hz.2.1⟩
  unfold lagrangian
  refine ContDiffOn.add (ContDiffOn.div_const ?_ _) (hu.comp (by fun_prop) hm)
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  exact (((hg i j).comp (by fun_prop) hm).mul (by fun_prop)).mul (by fun_prop)

lemma partials (ho : IsOpen O)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) (Icc l R ×ˢ O))
    (hu : ContDiffOn ℝ ∞ U (Icc l R ×ˢ O))
    {r : ℝ} (hr : r ∈ Icc l R) {u v : E} (hx : u ∈ O)
    (hsym : ∀ i j, G (r,u) i j = G (r,u) j i)
    {A : (ℝ × E × E) →L[ℝ] ℝ}
    (hA : HasFDerivAt (fun z : ℝ × E × E => lagrangian G U z.1 z.2.1 z.2.2) A (r,u,v)) :
    (∀ w, A (0,w,0) = covec (force G U r u v) w) ∧
    (∀ w, A (0,0,w) = covec (momentum G r u v) w) := by
  have line (a b : ℝ) (i : Fin n) :
      A (0,a • Pi.single i (1:ℝ),b • Pi.single i (1:ℝ)) =
        momentum G r u v i * b + force G U r u v i * a := by
    have d (w : E) (c : ℝ) : HasDerivAt (shift w c i) (c • Pi.single i (1:ℝ)) 0 := by
      simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const c).smul_const
        (Pi.single i (1:ℝ) : E)).const_add w
    let f := fun t => (r,shift u a i t,shift v b i t)
    have h : f 0 = (r,u,v) := by simp [f,shift]
    rw [← h] at hA
    have hd := hA.comp_hasDerivAt (f := f) 0
      ((hasDerivAt_const (0:ℝ) r).prodMk ((d u a).prodMk (d v b)))
    have H := lag_deriv ho hg hu hr u v a b i 0 (by simpa [shift] using hx)
      (by simpa [shift] using hsym)
    rw [force_eq ho hg hu hr hx]
    simpa [shift] using hd.unique H
  constructor
  · intro w
    have hw : (0,w,(0:E)) = ∑ i, w i • ((0:ℝ),Pi.single i (1:ℝ),(0:E)) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hw,map_sum,covec_eval]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := line 1 0 i
    simp only [one_smul, zero_smul, mul_zero, zero_add, mul_one] at h
    rw [map_smul,h,smul_eq_mul,mul_comm]
  · intro w
    have hw : (0,(0:E),w) = ∑ i, w i • ((0:ℝ),(0:E),Pi.single i (1:ℝ)) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hw,map_sum,covec_eval]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := line 0 1 i
    simp only [one_smul, zero_smul, mul_zero, add_zero, mul_one] at h
    rw [map_smul,h,smul_eq_mul,mul_comm]

lemma varied_smooth {Q V : ℝ → E} {T' : ℝ} {K : Set (ℝ × E)}
    (hQ : ContDiffOn ℝ ∞ Q (Icc l R)) (hV : ContDiffOn ℝ ∞ V (Icc l R))
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) (Icc l T' ×ˢ O))
    (hu : ContDiffOn ℝ ∞ U (Icc l T' ×ˢ O))
    (hin : ∀ r ∈ Icc l R, ∀ h ∈ K, 0 < 1+h.1 ∧
      r+(r-l)*h.1 ∈ Icc l T' ∧ Q r + (r-l) • h.2 ∈ O) :
    ContDiffOn ℝ 2 (fun z : ℝ × (ℝ × E) => variedDensity
      (fun p => lagrangian G U p.1 p.2.1 p.2.2) l z.1 (Q z.1) (V z.1) z.2)
      (Icc l R ×ˢ K) := by
  let J := Icc l R ×ˢ K
  have hm : MapsTo Prod.fst J (Icc l R) := fun _ h => h.1
  have hq : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × E) => Q z.1) J :=
    hQ.comp contDiffOn_fst hm
  have hv : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × E) => V z.1) J :=
    hV.comp contDiffOn_fst hm
  have ha : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × E) => (1 + z.2.1)⁻¹) J :=
    ContDiffOn.inv (by fun_prop) (fun z hz => (hin z.1 hz.1 z.2 hz.2).1.ne')
  let f := fun z : ℝ × (ℝ × E) =>
    (z.1+(z.1-l)*z.2.1,Q z.1 + (z.1-l) • z.2.2,(1+z.2.1)⁻¹ • (V z.1+z.2.2))
  have hf : ContDiffOn ℝ ∞ f J := by
    unfold f
    exact (show ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × E) => z.1+(z.1-l)*z.2.1) J by
      fun_prop).prodMk ((hq.add (by fun_prop)).prodMk (ha.smul (hv.add (by fun_prop))))
  have hmap : MapsTo f J (Icc l T' ×ˢ (O ×ˢ univ)) :=
    fun z hz => ⟨(hin z.1 hz.1 z.2 hz.2).2.1,(hin z.1 hz.1 z.2 hz.2).2.2,trivial⟩
  exact ((show ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × E) => 1 + z.2.1) J by fun_prop).mul
    ((lagrangian_smooth hg hu).comp hf hmap)).of_le (by simp)

lemma variation_coordinates {Q V : ℝ → E} {T' : ℝ} {K : Set (ℝ × E)}
    (hk : IsCompact K) (huK : UniqueDiffOn ℝ K)
    (hvK : Convex ℝ K) (h0 : (0:ℝ × E) ∈ K) (hl : l < R) (hrt : R ≤ T')
    (ho : IsOpen O) (hm : MapsTo Q (Icc l R) O)
    (hQ : ContDiffOn ℝ ∞ Q (Icc l R)) (hV : ContDiffOn ℝ ∞ V (Icc l R))
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) (Icc l T' ×ˢ O))
    (hu : ContDiffOn ℝ ∞ U (Icc l T' ×ˢ O))
    (hsym : ∀ z ∈ Icc l T' ×ˢ O, ∀ i j, G z i j = G z j i)
    (hin : ∀ r ∈ Icc l R, ∀ h ∈ K, 0 < 1+h.1 ∧
      r+(r-l)*h.1 ∈ Icc l T' ∧ Q r + (r-l) • h.2 ∈ O)
    (hel : ∀ r ∈ Icc l R, HasDerivWithinAt Q (V r) (Icc l R) r ∧
      ∀ i, HasDerivWithinAt (fun s => momentum G s (Q s) (V s) i)
        (force G U r (Q r) (V r) i) (Icc l R) r) :
    let L := fun z : ℝ × E × E => lagrangian G U z.1 z.2.1 z.2.2
    let P := fun r => covec (momentum G r (Q r) (V r))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ K,
      (∫ r in Icc l R, variedDensity L l r (Q r) (deriv Q r) h) -
      (∫ r in Icc l R, L (r,Q r,deriv Q r)) ≤ boundary L Q V P l h R + C*‖h‖^2 := by
  let P := fun r => covec (momentum G r (Q r) (V r))
  have hP (r : ℝ) (hr : r ∈ Icc l R) :
      HasDerivWithinAt P (covec (force G U r (Q r) (V r))) (Icc l R) r :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      ((hel r hr).2 i).smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
  refine variation_upper hk huK hvK h0 hl hV.continuousOn
    (fun r hr => (hP r hr).continuousWithinAt) (varied_smooth hQ hV hg hu hin) ?_
  intro r hr
  have hr' := Ioo_subset_Icc_self hr
  have hn := Icc_mem_nhds hr.1 hr.2
  have hL := (lagrangian_smooth hg hu).contDiffAt
    (prod_mem_nhds (Icc_mem_nhds hr.1 (hr.2.trans_le hrt))
      (prod_mem_nhds (ho.mem_nhds (hm hr')) (univ_mem (f := 𝓝 (V r)))))
  have hA := (hL.differentiableAt (by simp)).hasFDerivAt
  have hm' : r ∈ Icc l T' := ⟨hr.1.le,hr.2.le.trans hrt⟩
  exact ⟨_,_,_,hA,((hel r hr').1.hasDerivAt hn),
    ((hV.contDiffAt hn).differentiableAt (by simp)).hasDerivAt,
    (hP r hr').hasDerivAt hn,partials ho hg hu hm' (hm hr') (hsym _ ⟨hm',hm hr'⟩) hA⟩

end EL

section Window
variable {n : ℕ} {Q : ℝ → Fin n → ℝ} {O : Set (Fin n → ℝ)}

/-- The upper limit on the change of duration enforces nonnegative
forward time even when the original endpoint lies at time zero. -/
lemma variation_window {S : ℝ} (hl : l < R) (hr : R ≤ S) (ho : IsOpen O)
    (hq : ContinuousOn Q (Icc l R)) (hm : MapsTo Q (Icc l R) O) :
    ∃ K : Set (ℝ × (Fin n → ℝ)), IsCompact K ∧ UniqueDiffOn ℝ K ∧ Convex ℝ K ∧
      0 ∈ K ∧ (∀ r ∈ Icc l R, ∀ h ∈ K, 0 < 1+h.1 ∧
        r+(r-l)*h.1 ∈ Icc l S ∧ Q r + (r-l) • h.2 ∈ O) ∧
      ∀ᶠ h in 𝓝 (0 : ℝ × (Fin n → ℝ)), R+(R-l)*h.1 ≤ S → h ∈ K := by
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_Icc.image_of_continuousOn hq).exists_thickening_subset_open
    ho (image_subset_iff.mpr hm)
  let ε := δ / (2*(R-l))
  have hrl := sub_pos.mpr hl
  have hε : 0 < ε := by unfold ε; positivity
  let B := (S-R)/(R-l)
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr hr) hrl.le
  have h0 : (0:Fin n → ℝ) ∈ interior (Metric.closedBall 0 ε) :=
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hε)
  refine ⟨Icc (-1/2) B ×ˢ Metric.closedBall 0 ε,
    isCompact_Icc.prod (isCompact_closedBall _ _),
    (uniqueDiffOn_Icc (by linarith : -1/2 < B)).prod
      (uniqueDiffOn_convex (convex_closedBall _ _) ⟨_,h0⟩),
    (convex_Icc _ _).prod (convex_closedBall _ _),
    ⟨⟨by change (-1:ℝ)/2 ≤ 0; norm_num,hB⟩,interior_subset h0⟩,?_,?_⟩
  · intro r hrr a ha
    have h1 := ha.1.1
    have h2 := (le_div_iff₀ hrl).mp ha.1.2
    have hp : 0 < 1+a.1 := by linarith
    refine ⟨hp, ⟨?_,?_⟩,hsub ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hrr.1) hp.le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hrr.2) hp.le]
    rw [Metric.mem_thickening_iff]
    refine ⟨Q r,mem_image_of_mem _ hrr,?_⟩
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hrr.1)]
    have hw : ‖a.2‖ ≤ ε := by simpa [Metric.mem_closedBall] using ha.2
    have he : (R-l)*ε = δ/2 := by unfold ε; field_simp
    exact (mul_le_mul (sub_le_sub hrr.2 le_rfl) hw (norm_nonneg _) hrl.le).trans_lt
      (he.trans_lt (half_lt_self hδ))
  · filter_upwards [prod_mem_nhds (Ici_mem_nhds (by norm_num : (-1:ℝ)/2 < 0))
      (Metric.closedBall_mem_nhds (0:Fin n → ℝ) hε)] with a ha hle
    exact ⟨⟨ha.1,(le_div_iff₀ hrl).mpr (by linarith)⟩,ha.2⟩
end Window

open ChartComparison ActionVariation
open private interval_neighborhood nearby_reach from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
open private velocity_eq pair_sum mom_pair liftVec lift_comp ext_sum
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionChartEquation

lemma component_nhds (h : Closed M) (hx : x ∈ connectedComponent p) :
    connectedComponent p ∈ 𝓝 x := by
  rw [connectedComponent_eq hx]
  filter_upwards [nearby_reach h x] with y hy
  obtain ⟨c,hc,e,f⟩ := hy
  exact (isConnected_range hc.continuous).subset_connectedComponent
    (show x ∈ range c from ⟨0,e⟩) (show y ∈ range c from ⟨1,f⟩)

lemma terminal_chart {c : ℝ → M}
    (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T b p t x) (hc : RootAdmissible g b p t x c)
    (hm : rootAction g b t c = leastAction g b p t x) :
    let R := Real.sqrt (backwardTime b t)
    let e := extChartAt M.model x
    let Q := e ∘ c
    let G := chartMetric g b x
    let U := chartPotential g b x
    ∃ l : ℝ, 0 ≤ l ∧ l < R ∧ Icc l R ∈ 𝓝[Icc 0 R] R ∧
      MapsTo c (Icc l R) e.source ∧ MapsTo Q (Icc l R) (interior e.target) ∧
      ContDiffOn ℝ ∞ Q (Icc l R) ∧ ∃ V : ℝ → Model M,
        ContDiffOn ℝ ∞ V (Icc l R) ∧
        ∀ r ∈ Icc l R, HasDerivWithinAt Q (V r) (Icc l R) r ∧
          ∀ i, HasDerivWithinAt (fun s => momentum G s (Q s) (V s) i)
            (force G U r (Q r) (V r) i) (Icc l R) r := by
  let R := Real.sqrt (backwardTime b t)
  let e := extChartAt M.model x
  let O := interior e.target
  have hr : 0 < R := Real.sqrt_pos.mpr (sub_pos.mpr hd.2.1)
  have hx : c R = x := hc.2.1
  have hi : x ∈ M.model.interior M := by
    rw [← ModelWithCorners.compl_boundary, h.2]; simp
  have ht : e x ∈ O := M.model.isInteriorPoint_iff.mp hi
  have hnear : c ⁻¹' (e.source ∩ e ⁻¹' O) ∈ 𝓝[Icc 0 R] R := by
    apply hc.2.2.1.1 R (right_mem_Icc.mpr hr.le)
    rw [hx]
    exact inter_mem ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
      ((continuousAt_extChartAt x) (isOpen_interior.mem_nhds ht))
  obtain ⟨l,r,hlr,hsub,hr',hn,hmap⟩ := interval_neighborhood hr (right_mem_Icc.mpr hr.le) hnear
  have er : r = R := le_antisymm (hsub (right_mem_Icc.mpr hlr.le)).2 hr'.2
  subst r
  have hsrc : MapsTo c (Icc l R) e.source := fun _ hz => (hmap hz).1
  have htgt : MapsTo (e ∘ c) (Icc l R) O := fun _ hz => (hmap hz).2
  refine ⟨l,(hsub (left_mem_Icc.mpr hlr.le)).1,hlr,hn,hsrc,htgt,?_⟩
  have hb : b ∈ Ico 0 T := ⟨hd.1.trans hd.2.1.le,hd.2.2.1⟩
  have hscalar := scalar_smooth hg (convex_Ico _ _)
    ⟨t,⟨hd.1,hd.2.1.trans hb.2⟩,b,hb,hd.2.1.ne⟩
  obtain ⟨hG,hU,hsym,hpos,-⟩ := chart_equation g T b p t x h hg hd hscalar x l R O
    hlr hsub isOpen_interior interior_subset
  have hq := hc.2.2.1.2 x l R (by rwa [uIcc_of_le hlr.le]) (by rwa [uIcc_of_le hlr.le])
  have hL := chart_deriv_memLp hg.1 hb hc.2.2.1 hc.2.2.2 hlr.le hsub hsrc
  obtain ⟨hk,hu⟩ := root_terms_integrable h hg hd hc
  have hmin (f : ℝ → M) (hf : RootAdmissible g b p t x f) :
      rootAction g b t c ≤ rootAction g b t f := by
    obtain ⟨ha,he⟩ := fromRoot (sub_pos.mpr hd.2.1) hf
    rw [hm]
    exact csInf_le (actions_bddBelow h hg hd) ⟨_,ha,he.symm⟩
  have hloc := ChartComparison.comparison (@velocity_components M) (@coordQuad_components M)
    g T b p t x h hg hd c hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 (hk.integrable.add hu)
    (fun d dp dx da de => hmin d ⟨dp,dx,da,de⟩) l R hlr hsub x O isOpen_interior
    interior_subset hsrc htgt hL (chartMetric g b x) (chartPotential g b x)
    (fun i j => (hG i j).continuousOn) hU.continuousOn
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have hw := weakVariation M.dim l R O _ _ _ hlr isOpen_interior hsym hG hU hq htgt hL hloc
  exact momentumSmooth M.dim l R O _ _ _ hlr isOpen_interior hsym hpos hG hU hq htgt hL
    (fun i => ⟨(hw i).2.1, momentum_primitive hlr (hw i).1 (hw i).2.1 (hw i).2.2⟩)

lemma chart_majorant (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T b p t x) (hc : RootAdmissible g b p t x c)
    (hm : rootAction g b t c = leastAction g b p t x) :
    let R := Real.sqrt (backwardTime b t)
    let e := extChartAt M.model x
    let v := components x (c R) (velocity c (Icc 0 R) R)
    let P := covec (momentum (chartMetric g b x) R (e x) v)
    let D := chartL g b x (R,e x,v) - P v
    ∃ l C : ℝ, ∀ᶠ z in 𝓝[Ici (0:ℝ) ×ˢ (univ : Set M)] (t,x),
      leastAction g b p z.1 z.2 ≤ majorant b t l (leastAction g b p t x) D C
        (e x) P z.1 (e z.2) := by
  intro R e v P D
  let Q := e ∘ c
  let B := Real.sqrt (backwardTime b 0)
  have hr : 0 < R := Real.sqrt_pos.mpr (sub_pos.mpr hd.2.1)
  have hle : R ≤ B := Real.sqrt_le_sqrt (sub_le_sub_left hd.1 _)
  obtain ⟨l,hl,hlr,hn,hsrc,htgt,hQ,V,hV,hel⟩ := terminal_chart h hg hd hc hm
  have he : Q R = e x := congrArg e hc.2.1
  have hv : v = V R := velocity_eq (right_mem_Icc.mpr hlr.le) hn
    (uniqueDiffOn_Icc hr _ (right_mem_Icc.mpr hr.le)) hsrc (hel _ (right_mem_Icc.mpr hlr.le)).1
  have hb := hd.1.trans_lt hd.2.1
  have hd0 : RegularDomain T b p 0 x := ⟨le_rfl,hb,hd.2.2⟩
  have hscalar := scalar_smooth hg (convex_Ico _ _)
    ⟨0,⟨le_rfl,hb.trans hd.2.2.1⟩,b,⟨hb.le,hd.2.2.1⟩,hb.ne⟩
  obtain ⟨hG,hU,hsym,-⟩ := chart_equation g T b p 0 x h hg hd0 hscalar x l B
    (interior e.target) (hlr.trans_le hle) (Icc_subset_Icc hl le_rfl)
    isOpen_interior interior_subset
  obtain ⟨K,hk,hu,hconv,h0,hin,hnear⟩ :=
    variation_window hlr hle isOpen_interior hQ.continuousOn htgt
  obtain ⟨C,hC,hbound⟩ := variation_coordinates hk hu hconv h0 hlr hle isOpen_interior
    htgt hQ hV hG hU hsym hin hel
  refine ⟨l,C,?_⟩
  let H := fun z : ℝ × M => increment b t l (e x) z.1 (e z.2)
  have hcont : ContinuousAt H (t,x) := by
    have hchart : ContinuousAt (fun z : ℝ × M => e z.2) (t,x) :=
      Tendsto.comp (show ContinuousAt e x from continuousAt_extChartAt x) (continuousAt_snd (p := (t,x)))
    exact ContinuousAt.prodMk (ContinuousAt.div_const (ContinuousAt.sub (ContinuousAt.sqrt (continuousAt_const.sub continuousAt_fst)) continuousAt_const) _) ((continuousAt_const (y := (R-l)⁻¹)).smul (hchart.sub (continuousAt_const (y := e x))))
  have hlim : Tendsto H (𝓝 (t,x)) (𝓝 0) := by
    simpa only [show H (t,x) = 0 by simp [H,increment]] using hcont.tendsto
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hlim.eventually hnear),
    mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (Iio_mem_nhds hd.2.1)
      (inter_mem (((isOpen_extChartAt_source x) : IsOpen e.source).mem_nhds (mem_extChartAt_source x))
        (component_nhds h hd.2.2.2)))] with z hz hK hz'
  let S := Real.sqrt (backwardTime b z.1)
  have hgap : R-l ≠ 0 := (sub_pos.mpr hlr).ne'
  have hs : (R-l)*(H z).1 = S-R := by
    change (R-l)*((S-R)/(R-l)) = _
    field_simp
  have hw : (R-l) • (H z).2 = e z.2 - e x := smul_inv_smul₀ hgap _
  have hmem : H z ∈ K := hK (by
    change R + (R-l)*(H z).1 ≤ B
    rw [hs,add_sub_cancel]
    exact Real.sqrt_le_sqrt (sub_le_sub_left hz.1 _))
  have hu' : RegularDomain T b p z.1 z.2 := ⟨hz.1,hz'.1,hd.2.2.1,hz'.2.2⟩
  have hcomp := affine_comparison (Q := Q) h hg hd hc hm hu' hl hlr rfl rfl hsrc
    (fun _ _ => rfl) hQ (hin l (left_mem_Icc.mpr hlr.le) _ hmem).1
    (show S = l + (1+(H z).1)*(R-l) by linarith) (H z).2
    (fun r hrr => interior_subset (hin r hrr _ hmem).2.2)
    (by rw [he,hw,add_sub_cancel]; exact e.left_inv hz'.2.1)
  rw [add_comm (1:ℝ),add_sub_cancel_right] at hcomp
  have hbnd := hcomp.trans (hbound _ hmem)
  have hpp := congrArg P hw
  rw [map_smul,smul_eq_mul] at hpp
  have hbd : boundary (chartL g b x) Q V
      (fun r => covec (momentum (chartMetric g b x) r (Q r) (V r))) l (H z) R =
      (S-R)*D + P (e z.2 - e x) := by
    unfold boundary
    dsimp only
    rw [he,← hv,mul_add,← mul_assoc,hs]
    exact congrArg ((S-R)*D + ·) hpp
  erw [hbd] at hbnd
  change _ ≤ leastAction g b p t x + ((S-R)*D + P (e z.2-e x)) + C*sqSize (H z)
  linarith only [hbnd,mul_le_mul_of_nonneg_left (sqSize_bound (H z)) hC]

lemma endpoint_pair (u w : Tangent M x) (hr : b-R^2 = t) :
    covec (momentum (chartMetric g b x) R (extChartAt M.model x x)
      (components x x u)) (components x x w) = (g t).g x w u := by
  rw [covec_eval]
  simp only [mom_pair g b x R (mem_extChartAt_source x), lift_comp,
    Transport.Native.extend_self, hr]
  have he := ext_sum x (components x x w) x
  rw [lift_comp, Transport.Native.extend_self] at he
  conv => rhs; rw [(g t).symm,he]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

lemma chartL_pair (v : Model M) :
    chartL g b x (R,extChartAt M.model x x,v) =
    covec (momentum (chartMetric g b x) R (extChartAt M.model x x) v) v / 2 +
      chartPotential g b x (R,extChartAt M.model x x) := by
  simp only [chartL,lagrangian,covec_eval,momentum,Finset.sum_mul,mul_right_comm]

end Tail
open Tail ActionVariation

theorem supports : Specs.IndexGeometry.GEO12.LengthFirst.supports := by
  apply supports_of_variation
  intro M g T b t p x γ h hg hd ha he
  have hx := ha.2.1
  subst x
  let τ := backwardTime b t
  let R := Real.sqrt τ
  let x := γ τ
  let c := fun r : ℝ => γ (r^2)
  let v := velocity γ (Icc 0 τ) τ
  have hτ : 0 < τ := sub_pos.mpr hd.2.1
  have hr : 0 < R := Real.sqrt_pos.mpr hτ
  have hr2 : R^2 = b-t := Real.sq_sqrt hτ.le
  have ht : b-R^2 = t := by linarith
  obtain ⟨hc,eq⟩ := toRoot hτ ha
  have hv : components x (c R) (velocity c (Icc 0 R) R) =
      components x x ((2*R) • v) := by
    have hh := congrArg (components x (γ (R^2)))
      (velocity_square γ hτ (show R ∈ Ioc 0 R from ⟨hr,le_rfl⟩))
    refine hh.trans ?_
    rw [show R^2 = τ from hr2]
  obtain ⟨l,C,hmaj⟩ := chart_majorant h hg hd hc (eq.symm.trans he)
  rw [hv] at hmaj
  refine support_of_majorant hd.2.1 _ C _ ?_ (fun w => endpoint_pair _ w ht) hmaj
  rw [chartL_pair,endpoint_pair _ _ ht]
  simp only [chartPotential,map_smul,LinearMap.smul_apply,smul_eq_mul]
  erw [ht,(extChartAt M.model x).left_inv (mem_extChartAt_source x)]
  change (2*R*(2*R*(g t).g x v v))/2 + 2*R^2*scalar (g t) x -
    2*R*(2*R*(g t).g x v v) = 2*(b-t)*(scalar (g t) x - (g t).g x v v)
  rw [← hr2]
  ring

namespace Uniform
variable {R : ℝ}
open Speed

lemma half_energy {E : ℝ → ℝ} {D B : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (_hB : 0 ≤ B)
    (hc : ContinuousOn E (Icc 0 R)) (hn : ∀ r ∈ Icc 0 R, 0 ≤ E r)
    (hrate : ∀ r ∈ Ioo 0 R, ∃ v S P : ℝ, 0 ≤ v ∧ E r = (2*r)^2 * v / 2 ∧
      HasDerivAt E (4*r^3*(S-2*P)) r ∧ |S| ≤ D / r^3 * Real.sqrt v ∧
      |P| ≤ D / r^2 * v)
    (hu : (∫ r in Icc 0 R, E r) ≤ R*B) :
    ∀ u ∈ Icc (R/2) R, E u ≤ 4*(1+12*D)*(1+B) := by
  intro u h
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) h.1
  have hs : Icc 0 u ⊆ Icc 0 R := Icc_subset_Icc le_rfl h.2
  have hb : u/2 * E u ≤ (1+12*D) * (u + ∫ r in Icc 0 u, E r) := by
    apply endpoint_energy hu0 (by positivity) (hc.mono hs) (fun _ hr => hn _ (hs hr))
    intro r hr
    have hr0 : 0 < r := lt_trans (by positivity) hr.1
    obtain ⟨v,S,P,hv,he,he',hS,hP⟩ := hrate r ⟨hr0,hr.2.trans_le h.2⟩
    refine ⟨_,he',?_⟩
    rw [he, show (2*r)^2 * v / 2 = 2*r^2*v by ring]
    exact kinetic_rate_bound hr0 hu0 hr.1.le hD hv hS hP
  have he : IntegrableOn E (Icc 0 R) := hc.integrableOn_Icc
  have hi := setIntegral_mono_set he
    ((ae_restrict_mem measurableSet_Icc).mono hn) (ae_of_all _ (fun _ h => hs h))
  apply le_of_mul_le_mul_left _ (show 0 < R/4 by positivity)
  calc
    _ ≤ u/2*E u := mul_le_mul_of_nonneg_right (by linarith [h.1]) (hn u ⟨hu0.le,h.2⟩)
    _ ≤ _ := hb
    _ ≤ (1+12*D)*(R+R*B) :=
      mul_le_mul_of_nonneg_left (add_le_add h.2 (hi.trans hu)) (by positivity)
    _ = _ := by ring

/-- Uniform bound in root time along the whole final half of the minimizing curve. -/
theorem half_speed {C B : ℝ} (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ b p t x, RegularDomain T b p t x →
      ordinary g b p t x ≤ B → ∀ γ, Admissible g b p t x γ →
      action g b t γ = leastAction g b p t x →
      let R := Real.sqrt (backwardTime b t)
      ∀ r ∈ Icc (R/2) R, kineticTerm g b R (fun s : ℝ => γ (s^2)) r ≤ A := by
  obtain ⟨D,hD,hs,hp,hR⟩ := typeI_rates h hT hg hC
  refine ⟨4*(1+12*D)*(1+(2*B+2*D)),by positivity,?_⟩
  intro b p t x hd hu γ ha he R
  let τ := backwardTime b t
  let c := fun r : ℝ => γ (r^2)
  have hτ : 0 < τ := sub_pos.mpr hd.2.1
  have hr : 0 < R := Real.sqrt_pos.mpr hτ
  have hsq : R^2 = τ := Real.sq_sqrt hτ.le
  obtain ⟨had,eq⟩ := toRoot hτ ha
  obtain ⟨hc,-,hel⟩ := regularity M g T b p t x h hg hd γ ha he
  have hm : MapsTo (fun r : ℝ => b-r^2) (Icc 0 R) (Ico 0 T) := by
    intro r hrr
    have hle : r^2 ≤ b-t := (pow_le_pow_left₀ hrr.1 hrr.2 2).trans_eq hsq
    constructor <;> linarith [hd.1,hd.2.2.1,sq_nonneg r]
  have hval (r : ℝ) (hrr : r ∈ Ioc 0 R) :
      kineticTerm g b R c r = (2*r)^2 * speedSq (g (b-r^2)) γ (Icc 0 τ) (r^2) / 2 := by
    unfold kineticTerm c
    rw [speedSq_square γ _ hτ hrr]
  refine half_energy (E := kineticTerm g b R c) hr hD (by positivity)
    ((continuous_speedSq hg.1 (by fun_prop) hm hc (uniqueDiffOn_Icc hr)).div_const 2)
    (fun r _ => div_nonneg (speedSq_nonneg _ _ _ _) (by norm_num)) ?_ ?_
  · intro r hrr
    have hr0 := hrr.1
    have hσ : r^2 ∈ Ioo 0 τ :=
      ⟨by positivity, (pow_lt_pow_left₀ hrr.2 hr0.le (by decide : 2 ≠ 0)).trans_eq hsq⟩
    have ht := hm (Ioo_subset_Icc_self hrr)
    let v := velocity γ (Icc 0 τ) (r^2)
    let y := γ (r^2)
    let k := g (b-r^2)
    have hv : 0 ≤ k.g y v v := speedSq_nonneg _ _ _ _
    refine ⟨k.g y v v, d (scalar k) y v, ricci k y v v, hv, hval r ⟨hr0,hrr.2.le⟩, ?_,
      scalar_rate_bound hD hr0 hd.2.2.1 (hs _ ht y v),
      ricci_rate_bound hD hv hr0 hd.2.2.1 (hp _ ht y v)⟩
    apply root_rate (v := fun σ => speedSq (g (b-σ)) γ (Icc 0 τ) σ) hr0 _
      (minimizing_rate hg hd hc hel hσ)
    filter_upwards [Ioc_mem_nhds hr0 hrr.2] with u hu'
    exact hval u hu'
  · have hw := (abs_le.mp (LengthGrowth.potential_bound h hg hd had hD hR)).1
    change leastAction g b p t x / (2*R) ≤ B at hu
    rw [← he, eq, split_action h hg hd had, div_le_iff₀ (by positivity)] at hu
    change (∫ r in Icc 0 R, kineticTerm g b R c r) + potentialIntegral g b t c ≤ _ at hu
    change -(R*(2*D)) ≤ potentialIntegral g b t c at hw
    linarith

lemma last_exit {c : ℝ → M} {l : ℝ} {K : Set M}
    (hc : ContinuousOn c (Icc l R)) (hk : IsClosed K) (hlr : l ≤ R)
    (hl : c l ∉ interior K) (hr : c R ∈ interior K) :
    ∃ s ∈ Icc l R, MapsTo c (Icc s R) K ∧ c s ∉ interior K := by
  have hclosed := hc.preimage_isClosed_of_isClosed isClosed_Icc
    (isOpen_interior (s := K)).isClosed_compl
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨s,⟨hs,hs'⟩,hmax⟩ := hcompact.exists_isGreatest ⟨l,left_mem_Icc.mpr hlr,hl⟩
  have hlt : s < R := lt_of_le_of_ne hs.2 (by rintro rfl; exact hs' hr)
  have hmap : MapsTo c (Ioc s R) K := by
    intro z hz
    apply interior_subset
    by_contra h
    exact hz.1.not_ge (hmax ⟨⟨hs.1.trans hz.1.le,hz.2⟩,h⟩)
  have hcl := hmap.closure_of_continuousOn (hc.mono (by
    rw [closure_Ioc hlt.ne]
    exact Icc_subset_Icc hs.1 le_rfl))
  rw [closure_Ioc hlt.ne,hk.closure_eq] at hcl
  exact ⟨s,hs,hcl,hs'⟩

theorem terminal_window {I L : Set ℝ} {a : M} {K : Set M} {A : ℝ}
    (hg : SmoothMetrics g I) (hl : IsCompact L) (hli : L ⊆ I)
    (hk : IsCompact K) (hka : K ⊆ (extChartAt M.model a).source)
    (hx : x ∈ interior K) (hA : 0 < A) :
    ∃ U ∈ 𝓝 (extChartAt M.model a x), ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧
    ∀ (b R l : ℝ) (c : ℝ → M), CurveAC c (Icc 0 R) →
      0 ≤ l → l ≤ R → R-l ≤ δ → c R ∈ (extChartAt M.model a).source →
      extChartAt M.model a (c R) ∈ U →
      (∀ r ∈ Icc l R, b-r^2 ∈ L ∧ kineticTerm g b R c r ≤ A) →
      MapsTo c (Icc l R) K ∧
      ∀ r ∈ Ioo l R, ‖deriv (extChartAt M.model a ∘ c) r‖ ≤ D := by
  let e := extChartAt M.model a
  have hinv : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm' (hka (interior_subset hx))
  have hmem : e.symm (e x) ∈ interior K := by
    rwa [e.left_inv (hka (interior_subset hx))]
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hinv (isOpen_interior.mem_nhds hmem))
  obtain ⟨C,hC,H⟩ := coordQuad_bounds hg hl hli hk hka
  let D := Real.sqrt (C*(2*A))
  have hd : 0 < D := by unfold D; positivity
  refine ⟨Metric.ball (e x) (ε/2),Metric.ball_mem_nhds _ (by positivity),
    (ε/2)/D,D,by positivity,hd,?_⟩
  intro b R l c hc hl0 hlr hδ hsrc hu he
  have hbound (r : ℝ) (hr : r ∈ Icc l R) (hy : c r ∈ K) :
      ‖components a (c r) (velocity c (Icc 0 R) r)‖ ≤ D := by
    obtain ⟨ht,hv⟩ := he r hr
    have hq := (H _ ht _ hy (components a (c r) (velocity c (Icc 0 R) r))).2
    rw [coordQuad_components _ (hka hy)] at hq
    apply Real.le_sqrt_of_sq_le
    refine hq.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    unfold kineticTerm speedSq at hv
    linarith
  suffices hm : MapsTo c (Icc l R) K by
    refine ⟨hm,fun r hr => ?_⟩
    rw [← velocity_components (Icc_mem_nhds (hl0.trans_lt hr.1) hr.2)
      hc.1 (hka (hm (Ioo_subset_Icc_self hr)))]
    exact hbound r (Ioo_subset_Icc_self hr) (hm (Ioo_subset_Icc_self hr))
  have hdist : dist (e (c R)) (e x) < ε/2 := hu
  have hrK : e.symm (e (c R)) ∈ interior K := hball (Metric.mem_ball.mpr (by linarith))
  rw [e.left_inv hsrc] at hrK
  intro r hr
  apply interior_subset
  by_contra hn
  obtain ⟨s,hs,hm,hs'⟩ := last_exit (hc.1.mono (Icc_subset_Icc (hl0.trans hr.1) le_rfl))
    hk.isClosed hr.2 hn hrK
  have hls := hr.1.trans hs.1
  have hsmall : dist (e (c R)) (e (c s)) ≤ ε/2 := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε/2)).mpr
    intro i
    obtain ⟨_,hi⟩ := chart_increment (a := a) hc hs.2
      (Icc_subset_Icc (hl0.trans hls) le_rfl) (fun _ hz => hka (hm hz)) i
    rw [Pi.sub_apply,← hi]
    refine (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top) (C := D)
      (fun u hu => (norm_le_pi_norm _ i).trans
        (hbound u ⟨hls.trans hu.1,hu.2⟩ (hm hu)))).trans ?_
    rw [Real.volume_real_Icc_of_le hs.2,mul_comm]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hls R) hd.le).trans
      ((le_div_iff₀ hd).mp hδ)
  have hback : e.symm (e (c s)) ∈ interior K :=
    hball (Metric.mem_ball.mpr (by
      linarith [dist_triangle (e (c s)) (e (c R)) (e x),dist_comm (e (c s)) (e (c R))]))
  rw [e.left_inv (hka (hm (left_mem_Icc.mpr hs.2)))] at hback
  exact hs' hback

/-- A terminal interval of fixed width stays in the last half of root time
and in a fixed compact part of forward time. -/
lemma terminal_interval {d f m s δ : ℝ} (hs : s ∈ Icc d f) (hs₀ : 0 ≤ s)
    (hsb : s < b) (hb : b < T) (hR : R = Real.sqrt (b-s))
    (hδ : δ ≤ R/2) (hgap : δ * (2 * Real.sqrt T) ≤ m-f) :
    R ≤ Real.sqrt T ∧ 0 ≤ R-δ ∧
    ∀ r ∈ Icc (R-δ) R, r ∈ Icc (R/2) R ∧ b-r^2 ∈ Icc d m := by
  have hsq : R^2 = b-s := by rw [hR, Real.sq_sqrt (sub_nonneg.mpr hsb.le)]
  have hr : 0 < R := hR.symm ▸ Real.sqrt_pos.mpr (sub_pos.mpr hsb)
  have hu : R ≤ Real.sqrt T := hR.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hl : 0 ≤ R-δ := by linarith
  refine ⟨hu,hl,?_⟩
  intro r h
  have hlow : R/2 ≤ r := by linarith [h.1]
  have hdiff : (R-r)*(R+r) ≤ m-f :=
    (mul_le_mul (show R-r ≤ δ by linarith [h.1]) (by linarith [h.2])
      (add_nonneg hr.le (hl.trans h.1)) (by linarith [h.1,h.2])).trans hgap
  refine ⟨⟨hlow,h.2⟩,?_,?_⟩
  · linarith [hs.1,pow_le_pow_left₀ (hl.trans h.1) h.2 2]
  · linarith [hs.2]

lemma root_difference {κ s u S : ℝ} (hκ : 0 < κ) (hr : κ ≤ R) (hs : κ ≤ S)
    (hR : R^2 = b-s) (hS : S^2 = b-u) :
    |S-R| ≤ κ⁻¹ * dist u s := by
  rw [inv_mul_eq_div, le_div_iff₀ hκ]
  calc
    _ ≤ |S-R| * |S+R| := mul_le_mul_of_nonneg_left
      ((show κ ≤ S+R by linarith).trans (le_abs_self _)) (abs_nonneg _)
    _ = dist u s := by
      rw [← abs_mul, show (S-R)*(S+R) = s-u by linarith, Real.dist_eq, abs_sub_comm]

/-- Convert a one-sided action comparison into one for reduced lengths.
The old length controls the error from changing the normalizing factor. -/
lemma normalize_difference {κ S X Y B A d : ℝ} (hκ : 0 < κ) (hs : κ ≤ S)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hd : 0 ≤ d) (hx : |X| ≤ B)
    (hr : |S-R| ≤ κ⁻¹ * d)
    (hle : 2*S*Y - 2*R*X ≤ A*d) :
    Y-X ≤ ((A+2*κ⁻¹*B)/(2*κ))*d := by
  have he : (R-S)*X ≤ (κ⁻¹*d)*B := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm R]
    exact mul_le_mul hr hx (abs_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*S from mul_pos two_pos (hκ.trans_le hs))
  calc
    _ ≤ (A+2*κ⁻¹*B)*d := by linarith only [hle,he]
    _ = 2*κ * (((A+2*κ⁻¹*B)/(2*κ))*d) := by
      rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- On a smaller neighborhood every pair of endpoints is joined by an
allowed affine change of the terminal arc. Compare in both directions. -/
lemma lipschitz_of_comparison {a : M} {c κ B δ ε A : ℝ}
    {z : ℝ × Model M} {V : Set (ℝ × Model M)} (hv : V ∈ 𝓝 z)
    (hκ : 0 < κ) (hB : 0 < B) (hδ : 0 < δ) (hε : 0 < ε) (hA : 0 < A)
    (hbnd : ∀ b ∈ Ico c T, ∀ y ∈ V,
      κ ≤ Real.sqrt (b-y.1) ∧ |pull g b p a y| ≤ B)
    (hcomp : ∀ b ∈ Ico c T, ∀ y ∈ V, ∀ w ∈ V, ∀ H : ℝ × Model M,
      ‖H‖ < ε → δ * H.1 = Real.sqrt (b-w.1) - Real.sqrt (b-y.1) →
      δ • H.2 = w.2-y.2 →
      leastAction g b p w.1 ((extChartAt M.model a).symm w.2) -
        leastAction g b p y.1 ((extChartAt M.model a).symm y.2) ≤ A*‖H‖) :
    ∃ U ∈ 𝓝 z, ∃ K, ∀ b ∈ Ico c T, LipschitzOnWith K (pull g b p a) U := by
  let N := δ⁻¹ * (κ⁻¹ + 1)
  have hN : 0 < N := by unfold N; positivity
  let U := V ∩ Metric.ball z (ε/N/2)
  let K : ℝ≥0 := ⟨(A*N+2*κ⁻¹*B)/(2*κ), by positivity⟩
  refine ⟨U,inter_mem hv (Metric.ball_mem_nhds _ (by positivity)),K,?_⟩
  intro b hb
  have bound (y : ℝ × Model M) (hy : y ∈ U) (w : ℝ × Model M) (hw : w ∈ U) :
      pull g b p a w - pull g b p a y ≤ K * dist w y := by
    let R := Real.sqrt (b-y.1)
    let S := Real.sqrt (b-w.1)
    obtain ⟨hr,hval⟩ := hbnd b hb y hy.1
    have hs := (hbnd b hb w hw.1).1
    have hR : 0 < R := hκ.trans_le hr
    have hS : 0 < S := hκ.trans_le hs
    have hd : |S-R| ≤ κ⁻¹ * dist w y := by
      apply (root_difference hκ hr hs (Real.sq_sqrt (Real.sqrt_pos.mp hR).le)
        (Real.sq_sqrt (Real.sqrt_pos.mp hS).le)).trans
      exact mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_left _ _) (by positivity)
    let H : ℝ × Model M := δ⁻¹ • (S-R,w.2-y.2)
    have hh : ‖H‖ ≤ N * dist w y := by
      unfold H N
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Prod.norm_def, add_mul, one_mul]
      refine max_le ?_ ?_
      · rw [Real.norm_eq_abs]
        exact hd.trans (le_add_of_nonneg_right dist_nonneg)
      · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
        change ‖w.2-y.2‖ ≤ dist w y
        rw [Prod.dist_eq, ← dist_eq_norm]
        exact le_max_right _ _
    have hsmall : ‖H‖ < ε := by
      apply hh.trans_lt
      rw [mul_comm, ← lt_div_iff₀ hN]
      have h₁ := Metric.mem_ball.mp hw.2
      have h₂ := Metric.mem_ball.mp hy.2
      linarith [dist_triangle_right w y z]
    have he : δ • H = (S-R,w.2-y.2) := smul_inv_smul₀ hδ.ne' _
    have ha := hcomp b hb y hy.1 w hw.1 H hsmall
      (congrArg Prod.fst he) (congrArg Prod.snd he)
    apply normalize_difference hκ hs hB.le (mul_pos hA hN).le dist_nonneg hval hd
    change 2*S*(_/(2*S)) - 2*R*(_/(2*R)) ≤ _
    rw [mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity), mul_assoc A]
    exact ha.trans (mul_le_mul_of_nonneg_left hh hA.le)
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy w hw
  rw [Real.dist_eq, abs_le]
  exact ⟨by rw [dist_comm y w]; linarith only [bound y hy w hw], bound w hw y hy⟩

end Uniform

/-- The chart, the width of the final arc in root time, and the range of
admissible changes can all be chosen before choosing the base time. -/
theorem localUniform : Specs.IndexGeometry.GEO12.LengthFirst.localUniform := by
  intro M g T C h hT hg hC p a c hc z hz
  let e := extChartAt M.model a
  obtain ⟨d,f,ρ,B,hd,hdz,hzf,hf,hρ,hB,hK,himg,hsrc,hint,hconn,hval⟩ :=
    LengthLocalBounds.localBounds M g T C h hT hg hC p a c hc z hz
  let K := Metric.closedBall z.2 ρ
  obtain ⟨A,hA,hspeed⟩ := Uniform.half_speed h hT hg hC hB.le
  obtain ⟨m,hfm,hm⟩ := exists_between (hf.trans hc.2)
  have hslab : Icc d m ⊆ Ico 0 T :=
    fun _ hs => ⟨hd.le.trans hs.1,hs.2.trans_lt hm⟩
  obtain ⟨U,hu,η,D,hη,hD,hwin⟩ :=
    Uniform.terminal_window hg.1 isCompact_Icc hslab himg hsrc hint hA
  rw [e.right_inv hz.2.1] at hu
  let V := Icc d f ×ˢ (K ∩ U)
  have hv : V ∈ 𝓝 z := prod_mem_nhds (Icc_mem_nhds hdz hzf)
    (inter_mem (Metric.closedBall_mem_nhds _ hρ) hu)
  let κ := Real.sqrt (c-f)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (sub_pos.mpr hf)
  have hgap := sub_pos.mpr hfm
  let δ := min η (min (κ/2) ((m-f)/(2*Real.sqrt T)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδη : δ ≤ η := min_le_left _ _
  have hδκ : δ ≤ κ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδm : δ * (2*Real.sqrt T) ≤ m-f :=
    (le_div_iff₀ (by positivity : 0 < 2*Real.sqrt T)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε,L,hε,hL,hcmp⟩ := LengthTailComparison.estimate g T a d m K D δ
    h hT hg hd (hdz.trans (hzf.trans hfm)).le hm (isCompact_closedBall _ _) hK hD hδ
  have domain (b : ℝ) (hb : b ∈ Ico c T) (y : ℝ × Model M) (hy : y ∈ V) :
      RegularDomain T b p y.1 (e.symm y.2) :=
    ⟨hd.le.trans hy.1.1,(hy.1.2.trans_lt hf).trans_le hb.1,hb.2,hconn _ hy.2.1⟩
  have lower (b : ℝ) (hb : b ∈ Ico c T) (y : ℝ × Model M) (hy : y ∈ V) :
      κ ≤ Real.sqrt (b-y.1) := Real.sqrt_le_sqrt (sub_le_sub hb.1 hy.1.2)
  apply Uniform.lipschitz_of_comparison hv hκ hB hδ hε hL
    (fun b hb y hy => ⟨lower b hb y hy,hval b hb y ⟨hy.1,hy.2.1⟩⟩)
  intro b hb y hy w hw H hH htime hspace
  have hdom := domain b hb y hy
  obtain ⟨γ,ha,he,-⟩ := attainment M g T b p y.1 _ h hg hdom
  let q := fun r : ℝ => γ (r^2)
  let R := Real.sqrt (b-y.1)
  let l := R-δ
  have hrl : R-l = δ := sub_sub_cancel _ _
  have hlr : l < R := sub_lt_self _ hδ
  obtain ⟨hR,hl,hinterval⟩ := Uniform.terminal_interval hy.1 hdom.1 hdom.2.1 hb.2 (rfl : R = _)
    (hδκ.trans (by linarith only [lower b hb y hy])) hδm
  obtain ⟨hq,heq⟩ := toRoot (sub_pos.mpr hdom.2.1) ha
  have hkin := hspeed b p y.1 _ hdom
    (le_of_abs_le (hval b hb y ⟨hy.1,hy.2.1⟩)) γ ha he
  have hqR : q R = e.symm y.2 := hq.2.1
  have hQR : (e ∘ q) R = y.2 :=
    (congrArg e hqR).trans (e.right_inv (interior_subset (hK hy.2.1)))
  obtain ⟨hmap,hder⟩ := hwin b R l q hq.2.2.1 hl hlr.le (hrl.trans_le hδη)
    (hqR.symm ▸ e.map_target (interior_subset (hK hy.2.1)))
    (show (e ∘ q) R ∈ U by rw [hQR]; exact hy.2.2)
    (fun r hr => ⟨(hinterval r hr).2,hkin r (hinterval r hr).1⟩)
  have hsource : MapsTo q (Icc l R) e.source := fun _ hr => hsrc (hmap hr)
  have htarget : MapsTo (e ∘ q) (Icc l R) K := by
    intro r hr
    obtain ⟨v,hv,hev⟩ := hmap hr
    rw [Function.comp_apply, ← hev, e.right_inv (interior_subset (hK hv))]
    exact hv
  have hsm : ContDiffOn ℝ ∞ (e ∘ q) (Icc l R) := by
    have hs := (regularity M g T b p y.1 _ h hg hdom γ ha he).1
    apply contMDiffOn_iff_contDiffOn.mp
    exact contMDiffOn_extChartAt.comp (hs.mono (Icc_subset_Icc hl le_rfl))
      (fun r hr => by simpa [e] using hsource hr)
  obtain ⟨hpos,htail,hintegral⟩ := hcmp b l R ⟨hc.1.trans_le hb.1,hb.2⟩ hl hlr hR hrl
    (e ∘ q) hsm htarget (fun r hr => (hinterval r hr).2) hder H hH
  have hS : Real.sqrt (b-w.1) = l + (1+H.1)*(R-l) := by
    change δ * H.1 = Real.sqrt (b-w.1) - R at htime
    linarith only [htime,hrl,congrArg (H.1 * ·) hrl]
  have hcost := affine_comparison (Q := e ∘ q) h hg hdom hq (heq.symm.trans he)
    (domain b hb w hw) hl hlr rfl rfl hsource (fun _ _ => rfl) hsm hpos hS H.2 htail
    (by rw [hQR,hrl,hspace,add_sub_cancel])
  rw [add_comm (1:ℝ),add_sub_cancel_right] at hcost
  exact hcost.trans hintegral

theorem firstVariation : Specs.IndexGeometry.GEO12.LengthFirst.firstVariation :=
  firstVariation_of_supports ActionMinimum.attainment supports localUniform

end IndexGeometry.GEO12.LengthFirst
