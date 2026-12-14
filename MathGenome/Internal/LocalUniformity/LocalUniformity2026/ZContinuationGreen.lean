import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZContinuationGreen
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCore
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ZContinuationGreen

open MeasureTheory Topology Filter Hyperbolic ZQuotientSpec ZEnergySpec
open ZContinuationGreenSpec ZSeriesSpec
open KubSpec (Group)
open scoped ContDiff InnerProductSpace Matrix
attribute [local instance] ZEnergySpec.orbitBorel

noncomputable section

open private integralAction_det integralAction_mem_upper smoothGradient_component frame_mulVec_row
  framed_norm_sq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
open private normalized_cutoff_cover quotientBump quotientBump_apply liftReal lift_quotientBump_smooth
  partialDerivative_continuousOn from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCore

private theorem isOpen_upper : IsOpen upper :=
  isOpen_lt continuous_const (continuous_apply 2)

private theorem lift_at {H : Subgroup Group} (u : OrbitSpace H → ℂ) (p : Upper) :
    liftScalar u p.val = u (project H p) := by simp [liftScalar, p.property]

private theorem laplacian_congr {f g : Coordinates → ℂ} {p : Coordinates}
    (h : f =ᶠ[𝓝 p] g) : laplacian f p = laplacian g p := by
  have hd (i : Fin 3) : partialDerivative i f =ᶠ[𝓝 p] partialDerivative i g := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
    exact congrArg (fun L : Coordinates →L[ℝ] ℂ => L (Pi.single i 1)) hx
  have hdd (i : Fin 3) :
      partialDerivative i (partialDerivative i f) p = partialDerivative i (partialDerivative i g) p :=
    congrArg (fun L : Coordinates →L[ℝ] ℂ => L (Pi.single i 1)) ((hd i).fderiv_eq (𝕜 := ℝ))
  simp only [laplacian, hdd, (hd 2).eq_of_nhds]

/-- The gradient and Laplacian computed on the quotient agree with their lifts. -/
theorem quotient_coordinates : coordinateStatement := by
  intro H h d u hu p
  let q := (project H p).out
  have hqp : project H q = project H p := Quot.out_eq _
  obtain ⟨a, ha, hap, hsm, _⟩ := h.2.2.2 q p hqp
  have hloc : liftScalar u ∘ integralAction a =ᶠ[𝓝 q.val] liftScalar u := by
    filter_upwards [isOpen_upper.mem_nhds q.property] with x hx
    let y : Upper := ⟨integralAction a x, integralAction_mem_upper a ⟨x, hx⟩⟩
    have he : project H ⟨x, hx⟩ = project H y := Quot.sound ⟨a, ha, rfl⟩
    change liftScalar u y.val = liftScalar u (⟨x, hx⟩ : Upper).val
    rw [lift_at, lift_at, he]
  constructor
  · change smoothGradient d u q = smoothGradient d u p
    have hdiff : DifferentiableAt ℝ (liftScalar u) (integralAction a q.val) :=
      hap ▸ (hu.contDiffAt (isOpen_upper.mem_nhds p.property)).differentiableAt (by simp)
    have hact := (hsm.contDiffAt (isOpen_upper.mem_nhds q.property)).differentiableAt (by simp)
    have hchain := fderiv_comp q.val hdiff hact
    rw [hap, hloc.fderiv_eq] at hchain
    apply PiLp.ext
    intro i
    rw [smoothGradient_component, smoothGradient_component, hchain, ContinuousLinearMap.comp_apply]
    let D := fderiv ℝ (integralAction a) q.val
    have hD : (d.frame p).mulVec ((q.val 2 / p.val 2) • D (d.frame q i)) =
        (d.frame p).mulVec (d.frame p i) := by
      rw [d.transition a ha q p hap, frame_mulVec_row, frame_mulVec_row]
    have hv : (q.val 2 / p.val 2) • D (d.frame q i) = d.frame p i := by
      have := congrArg (d.frame p)ᵀ.mulVec hD
      simpa only [Matrix.mulVec_mulVec, d.orthogonal, Matrix.one_mulVec] using this
    congr 1
    change D (q.val 2 • d.frame q i) = p.val 2 • d.frame p i
    rw [map_smul, ← hv, smul_smul, mul_div_cancel₀ _ p.property.ne']
  · change laplacian (liftScalar u) q.val = laplacian (liftScalar u) p.val
    rw [← laplacian_congr hloc, ← hap]
    exact Implementation.laplacianInvariance _ _ _ (integralAction_det a) q.property
      (hu.of_le (by simp))

private def frameIsometry (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ * A = 1) :
    Gradient →ₗᵢ[ℂ] Gradient where
  toFun v := WithLp.toLp 2 fun i => ∑ j, (A i j : ℂ) * v j
  map_add' v w := by
    apply PiLp.ext
    intro i
    change (∑ j, (A i j : ℂ) * (v j + w j)) = _ + _
    simp only [mul_add, Finset.sum_add_distrib]
    rfl
  map_smul' c v := by
    apply PiLp.ext
    intro i
    change (∑ j, (A i j : ℂ) * (c * v j)) = c * ∑ j, (A i j : ℂ) * v j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  norm_map' v := by
    have he := framed_norm_sq hA (fun i => v i)
    rw [← EuclideanSpace.norm_sq_eq v] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

private theorem frame_pair {H : Subgroup Group} (d : VolumeFrame H)
    (u v : OrbitSpace H → ℂ) (p : Upper) :
    ⟪smoothGradient d v p, smoothGradient d u p⟫_ℂ =
      energy (liftScalar u) (liftScalar v) p.val := by
  let scaled (f : OrbitSpace H → ℂ) : Gradient :=
    WithLp.toLp 2 fun i => (p.val 2 : ℂ) * partialDerivative i (liftScalar f) p.val
  have he (f : OrbitSpace H → ℂ) :
      smoothGradient d f p = frameIsometry (d.frame p) (d.orthogonal p) (scaled f) := by
    apply PiLp.ext
    intro i
    simp only [smoothGradient, frameIsometry, scaled, LinearIsometry.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, mul_assoc]
  rw [he u, he v, LinearIsometry.inner_map_map, PiLp.inner_apply, energy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply']
  change star ((p.val 2 : ℂ) * partialDerivative i (liftScalar v) p.val) *
      ((p.val 2 : ℂ) * partialDerivative i (liftScalar u) p.val) = _
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  ring


private theorem lift_eventuallyEq {H : Subgroup Group} {u v : OrbitSpace H → ℂ}
    {O : Set (OrbitSpace H)} (hO : IsOpen O) (he : Set.EqOn u v O)
    {p : Upper} (hp : project H p ∈ O) :
    liftScalar u =ᶠ[𝓝 p.val] liftScalar v := by
  have hpre : IsOpen ((project H) ⁻¹' O) := hO.preimage isQuotientMap_quot_mk.continuous
  have hn := (isOpen_upper.isOpenEmbedding_subtypeVal.isOpenMap _ hpre).mem_nhds
    (show p.val ∈ Subtype.val '' ((project H) ⁻¹' O) from ⟨p, hp, rfl⟩)
  filter_upwards [hn] with x hx
  obtain ⟨q, hq, rfl⟩ := hx
  rw [lift_at, lift_at]
  exact he hq

/-- Agreement on an open set gives agreement of both differential operators there. -/
theorem quotient_operators_congr {H : Subgroup Group} (d : VolumeFrame H)
    {u v : OrbitSpace H → ℂ} {O : Set (OrbitSpace H)}
    (hO : IsOpen O) (he : Set.EqOn u v O) {x : OrbitSpace H} (hx : x ∈ O) :
    quotientGradient d u x = quotientGradient d v x ∧
      quotientLaplacian u x = quotientLaplacian v x := by
  have hp : project H x.out ∈ O := by rwa [show project H x.out = x from Quot.out_eq x]
  have hl := lift_eventuallyEq hO he hp
  constructor
  · simp only [quotientGradient, smoothGradient, partialDerivative, hl.fderiv_eq (𝕜 := ℝ)]
  · exact laplacian_congr hl

private theorem partial_zero {f : Coordinates → ℂ} {p : Coordinates}
    (h : f =ᶠ[𝓝 p] fun _ => 0) (i : Fin 3) : partialDerivative i f p = 0 := by
  simp [partialDerivative, h.fderiv_eq (𝕜 := ℝ)]

private def lapDensity {H : Subgroup Group} (u v : OrbitSpace H → ℂ)
    (x : OrbitSpace H) : ℂ :=
  quotientLaplacian u x * star (v x)

private def gradDensity {H : Subgroup Group} (d : VolumeFrame H) (u v : OrbitSpace H → ℂ)
    (x : OrbitSpace H) : ℂ :=
  ⟪quotientGradient d v x, quotientGradient d u x⟫_ℂ

private theorem lapDensity_zero {H : Subgroup Group} (u v : OrbitSpace H → ℂ)
    {x : OrbitSpace H} (hx : x ∉ tsupport v) : lapDensity u v x = 0 := by
  have hv : v x = 0 := Classical.byContradiction fun hn => hx (subset_tsupport v hn)
  simp [lapDensity, hv]

private theorem gradDensity_zero {H : Subgroup Group} (d : VolumeFrame H) (u v : OrbitSpace H → ℂ)
    {x : OrbitSpace H} (hx : x ∉ tsupport v) : gradDensity d u v x = 0 := by
  have he : Set.EqOn v (fun _ => 0) (tsupport v)ᶜ :=
    fun y hy => Classical.byContradiction fun hn => hy (subset_tsupport v hn)
  have hz : liftScalar (fun _ : OrbitSpace H => 0) = fun _ => 0 := by
    funext p
    simp [liftScalar]
  have hl := lift_eventuallyEq (isClosed_tsupport v).isOpen_compl he
    (p := x.out) (by rwa [show project H x.out = x from Quot.out_eq x])
  rw [hz] at hl
  have hg : quotientGradient d v x = 0 := by
    apply PiLp.ext
    intro i
    simp [quotientGradient, smoothGradient, partial_zero hl]
  simp [gradDensity, hg]

private theorem full_eq_restricted {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) {f : X → ℂ} (h : ∀ x ∉ S, f x = 0) :
    (∫ x, f x ∂μ) = ∫ x in S, f x ∂μ := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx, h x hx]

private theorem chart_integral {H : Subgroup Group} (d : VolumeFrame H) (c : Chart H)
    {F : OrbitSpace H → ℂ} {f : Coordinates → ℂ}
    (hF : ∀ x ∉ Set.range c.chartMap, F x = 0) (hf : ∀ p ∉ c.domain, f p = 0)
    (he : ∀ p : c.domain, F (c.chartMap p) = f p.val) :
    (∫ x, F x ∂d.measure) = ∫ p, f p ∂hyperbolicVolume := by
  let _ : BorelSpace (OrbitSpace H) := ⟨rfl⟩
  have hm : MeasurableEmbedding c.chartMap := c.open_embedding.measurableEmbedding
  have h_range : MeasurableSet (Set.range c.chartMap) :=
    c.open_embedding.isOpen_range.measurableSet
  rw [full_eq_restricted h_range hF]
  change (∫ x, F x ∂(d.measure.restrict (Set.range c.chartMap))) = _
  rw [← d.local_volume c, hm.integral_map]
  simp_rw [he]
  rw [integral_subtype_comap c.open_domain.measurableSet,
    ← full_eq_restricted c.open_domain.measurableSet hf]

private theorem localized_test {H : Subgroup Group} (h : QuotientCharts H)
    (c : Chart H) {b : Coordinates → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ c.domain)
    {v : OrbitSpace H → ℂ} (hv : SmoothTest v) :
    SmoothTest (fun x => (quotientBump c b x : ℂ) * v x) := by
  let _ : T2Space (OrbitSpace H) := h.1
  refine ⟨hv.1.of_isClosed_subset isClosed_closure tsupport_mul_subset_right, ?_⟩
  apply ContDiffOn.congr
    (((Complex.ofRealCLM.contDiff.comp_contDiffOn
      (lift_quotientBump_smooth h c hb hbc hbs)).mul hv.2))
  intro x hx
  simp [liftScalar, liftReal, hx]

private theorem chart_green {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) (c : Chart H) {b : Coordinates → ℝ}
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ c.domain)
    {u v : OrbitSpace H → ℂ} (hu : ContDiffOn ℝ ∞ (liftScalar u) upper) (hv : SmoothTest v) :
    let w := fun x => (quotientBump c b x : ℂ) * v x
    (∫ x, lapDensity u w x ∂d.measure) = ∫ x, gradDensity d u w x ∂d.measure := by
  let _ : T2Space (OrbitSpace H) := h.1
  let w := fun x => (quotientBump c b x : ℂ) * v x
  let k := fun p => (b p : ℂ) * liftScalar v p
  have hk : ContDiffOn ℝ ∞ k upper := (Complex.ofRealCLM.contDiff.comp hb).contDiffOn.mul hv.2
  have hks : tsupport k ⊆ tsupport b := by
    apply closure_mono
    intro x hx
    by_contra hn
    have hzero : b x = 0 := not_not.mp hn
    exact hx (by simp [k, hzero])
  have hws : tsupport w ⊆ Set.range c.chartMap := by
    let S := c.chartMap '' ((Subtype.val : c.domain → Coordinates) ⁻¹' tsupport b)
    have hS : IsCompact S := ((Topology.IsEmbedding.subtypeVal.isCompact_iff).2
      (by rwa [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hbs])).image
      c.open_embedding.continuous
    refine (closure_minimal ?_ hS.isClosed).trans (Set.image_subset_range _ _)
    intro x hx
    by_cases hr : x ∈ Set.range c.chartMap
    · obtain ⟨p, rfl⟩ := hr
      refine ⟨p, subset_tsupport b ?_, rfl⟩
      intro hz
      exact hx (by simp [w, quotientBump_apply, hz])
    · exact (hx (by simp [w, quotientBump, Function.extend_apply' _ _ _ hr])).elim
  have hwe (p : c.domain) : liftScalar w p.val = k p.val := by
    change liftScalar w (⟨p.val, c.upper_domain p.property⟩ : Upper).val = _
    rw [lift_at]
    change (quotientBump c b (c.chartMap p) : ℂ) * v (c.chartMap p) = (b p.val : ℂ) * liftScalar v p.val
    rw [quotientBump_apply, show liftScalar v p.val = v (c.chartMap p) from
      lift_at v ⟨p.val, c.upper_domain p.property⟩]
  have hlocal (p : c.domain) : liftScalar w =ᶠ[𝓝 p.val] k := by
    filter_upwards [c.open_domain.mem_nhds p.property] with y hy
    exact hwe ⟨y, hy⟩
  have hout {p : Coordinates} (hp : p ∉ c.domain) : k =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport k).isOpen_compl.mem_nhds
      (show p ∈ (tsupport k)ᶜ from fun hm => hp (hbs (hks hm)))] with y hy
    exact Classical.byContradiction fun hn => hy (subset_tsupport k hn)
  have hw := localized_test h c hb hbc hbs hv
  change (∫ x, lapDensity u w x ∂d.measure) = _
  rw [chart_integral d c (fun x hx => lapDensity_zero u w (fun hm => hx (hws hm)))
      (f := fun p => laplacian (liftScalar u) p * star (k p))
      (fun p hp => by simp [(hout hp).eq_of_nhds])]
  rw [chart_integral d c (fun x hx => gradDensity_zero d u w (fun hm => hx (hws hm)))
      (f := energy (liftScalar u) k)
      (fun p hp => by simp [energy, partial_zero (hout hp)])]
  · exact Implementation.greenIdentity _ _ (hu.of_le (by simp)) (hk.of_le (by simp))
      (hbc.of_isClosed_subset isClosed_closure hks) (hks.trans (hbs.trans c.upper_domain))
  · intro p
    let q : Upper := ⟨p.val, c.upper_domain p.property⟩
    change gradDensity d u w (project H q) = _
    rw [gradDensity, (quotient_coordinates h d w hw.2 q).1,
      (quotient_coordinates h d u hu q).1, frame_pair]
    change energy (liftScalar u) (liftScalar w) p.val = energy (liftScalar u) k p.val
    simp only [energy, partialDerivative, (hlocal p).fderiv_eq (𝕜 := ℝ)]
  · intro p
    let q : Upper := ⟨p.val, c.upper_domain p.property⟩
    change lapDensity u w (project H q) = _
    rw [lapDensity, (quotient_coordinates h d u hu q).2, ← lift_at w q, hwe p]


private theorem continuous_of_coordinates {H : Subgroup Group} {F : OrbitSpace H → ℂ}
    {f : Coordinates → ℂ} (hf : ContinuousOn f upper)
    (he : ∀ p : Upper, F (project H p) = f p.val) : Continuous F := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  exact (continuousOn_iff_continuous_domRestrict.mp hf).congr (fun p => (he p).symm)

private theorem lapDensity_continuous {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) {u v : OrbitSpace H → ℂ}
    (hu : ContDiffOn ℝ ∞ (liftScalar u) upper)
    (hv : ContDiffOn ℝ ∞ (liftScalar v) upper) :
    Continuous (lapDensity u v) := by
  have ht : ContinuousOn (fun p : Coordinates => (p 2 : ℂ)) upper :=
    (Complex.continuous_ofReal.comp (continuous_apply 2)).continuousOn
  have hp (i : Fin 3) : ContDiffOn ℝ ∞ (partialDerivative i (liftScalar u)) upper := by
    exact (hu.fderiv_of_isOpen isOpen_upper (by simp)).clm_apply contDiffOn_const
  have hl : ContinuousOn (laplacian (liftScalar u)) upper := by
    exact (ht.pow 2).neg.mul (continuousOn_finsetSum _ fun i _ =>
      partialDerivative_continuousOn (hp i) i) |>.add
        (ht.mul (partialDerivative_continuousOn hu 2))
  refine continuous_of_coordinates (hl.mul (continuous_star.comp_continuousOn hv.continuousOn)) ?_
  intro p
  rw [lapDensity, (quotient_coordinates h d u hu p).2]
  change _ = laplacian (liftScalar u) p.val * star (liftScalar v p.val)
  rw [lift_at]

private theorem gradDensity_continuous {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) {u v : OrbitSpace H → ℂ}
    (hu : ContDiffOn ℝ ∞ (liftScalar u) upper)
    (hv : ContDiffOn ℝ ∞ (liftScalar v) upper) :
    Continuous (gradDensity d u v) := by
  have ht : ContinuousOn (fun p : Coordinates => (p 2 : ℂ)) upper :=
    (Complex.continuous_ofReal.comp (continuous_apply 2)).continuousOn
  refine continuous_of_coordinates (f := energy (liftScalar u) (liftScalar v))
    ((ht.pow 2).mul (continuousOn_finsetSum Finset.univ fun i _ =>
    (partialDerivative_continuousOn hu i).mul
      (continuous_star.comp_continuousOn (partialDerivative_continuousOn hv i)))) ?_
  intro p
  rw [gradDensity, (quotient_coordinates h d u hu p).1,
    (quotient_coordinates h d v hv p).1, frame_pair]

private theorem density_compact {H : Subgroup Group} {F v : OrbitSpace H → ℂ}
    (hv : HasCompactSupport v) (hz : ∀ x ∉ tsupport v, F x = 0) :
    HasCompactSupport F :=
  hv.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => Classical.byContradiction fun hn => hx (hz x hn))
      (isClosed_tsupport v))

private theorem quotientGradient_sum {H : Subgroup Group} (d : VolumeFrame H)
    {n : ℕ} (w : Fin n → OrbitSpace H → ℂ)
    (hw : ∀ j, ContDiffOn ℝ ∞ (liftScalar (w j)) upper) (x : OrbitSpace H) :
    quotientGradient d (fun y => ∑ j, w j y) x = ∑ j, quotientGradient d (w j) x := by
  classical
  have he : liftScalar (fun y => ∑ j, w j y) = fun p => ∑ j, liftScalar (w j) p := by
    funext p
    by_cases hp : p ∈ upper <;> simp [liftScalar, hp]
  have hd : ∀ j : Fin n, DifferentiableAt ℝ (liftScalar (w j)) x.out.val := fun j =>
    ((hw j).contDiffAt (isOpen_upper.mem_nhds x.out.property)).differentiableAt (by simp)
  have hp (i : Fin 3) : partialDerivative i (liftScalar (fun y => ∑ j, w j y)) x.out.val =
      ∑ j, partialDerivative i (liftScalar (w j)) x.out.val := by
    rw [he, partialDerivative, fderiv_fun_sum (fun j _ => hd j),
      sum_apply]
    rfl
  apply PiLp.ext
  intro i
  change _ = (PiLp.projₗ (p := 2) (β := fun _ : Fin 3 => ℂ) (𝕜 := ℂ) i) (∑ j, quotientGradient d (w j) x)
  rw [map_sum]
  simp only [quotientGradient, smoothGradient, PiLp.projₗ, PiLp.toLp_apply, hp,
    Finset.mul_sum]
  exact Finset.sum_comm

private theorem compact_green_full {H : Subgroup Group} {m : Integer} (h : Geometry H m)
    (d : VolumeFrame H) {u v : OrbitSpace H → ℂ}
    (hu : ContDiffOn ℝ ∞ (liftScalar u) upper) (hv : SmoothTest v) :
    (∫ x, lapDensity u v x ∂d.measure) = ∫ x, gradDensity d u v x ∂d.measure := by
  classical
  have hC := h.2.2.1
  let _ : BorelSpace (OrbitSpace H) := ⟨rfl⟩
  let _ := ZEnergy.volume_locallyFinite hC d
  obtain ⟨n, c, b, hb, N, _, hN, hsum⟩ := normalized_cutoff_cover h hv.1
  let w (j : Fin n) (x : OrbitSpace H) := (quotientBump (c j) (b j) x : ℂ) * v x
  have hw (j : Fin n) : SmoothTest (w j) :=
    localized_test hC (c j) (hb j).1 (hb j).2.1 (hb j).2.2 hv
  have hvsum : (fun x => ∑ j, w j x) = v := by
    funext x
    by_cases hx : x ∈ tsupport v
    · simp only [w, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum x (hN hx),
        Complex.ofReal_one, one_mul]
    · have hv0 : v x = 0 := Classical.byContradiction fun hn => hx (subset_tsupport v hn)
      simp [w, hv0]
  have hL (x) : lapDensity u v x = ∑ j, lapDensity u (w j) x := by
    conv_lhs => rw [← hvsum]
    simp only [lapDensity, star_sum, Finset.mul_sum]
  have hG (x) : gradDensity d u v x = ∑ j, gradDensity d u (w j) x := by
    conv_lhs => rw [← hvsum]
    simp only [gradDensity, quotientGradient_sum d w (fun j => (hw j).2), sum_inner]
  simp_rw [hL, hG]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ =>
      chart_green hC d (c j) (hb j).1 (hb j).2.1 (hb j).2.2 hu hv
  · exact fun j _ => (gradDensity_continuous hC d hu (hw j).2).integrable_of_hasCompactSupport
      (density_compact (hw j).1 (fun x hx => gradDensity_zero d u (w j) hx))
  · exact fun j _ => (lapDensity_continuous hC d hu (hw j).2).integrable_of_hasCompactSupport
      (density_compact (hw j).1 (fun x hx => lapDensity_zero u (w j) hx))

/-- Green’s identity localized to the support of a compact smooth test. -/
theorem compact_green : compactStatement := by
  intro H m h d u v hu hv
  let _ : BorelSpace (OrbitSpace H) := ⟨rfl⟩
  change (∫ x in tsupport v, lapDensity u v x ∂d.measure) =
    ∫ x in tsupport v, gradDensity d u v x ∂d.measure
  rw [← full_eq_restricted (isClosed_tsupport v).measurableSet (fun _ => lapDensity_zero u v),
    ← full_eq_restricted (isClosed_tsupport v).measurableSet (fun _ => gradDensity_zero d u v)]
  exact compact_green_full h d hu hv


/-- The compact-test identity extends to the closure of the smooth graph. -/
theorem energy_green : energyStatement := by
  intro H m h d u hu a b ha hg hb v
  let fst := WithLp.fstL 2 ℂ (ScalarL2 d) (GradientL2 d)
  let snd := WithLp.sndL 2 ℂ (ScalarL2 d) (GradientL2 d)
  let Q : Set (Ambient d) :=
    {z | ⟪snd z, gradientMap d a⟫_ℂ = l2Pair b (fst z)}
  have hQ : IsClosed Q :=
    isClosed_eq (snd.continuous.inner continuous_const) (fst.continuous.inner continuous_const)
  have hv : v.val ∈ closure {z | SmoothGraph d z} := by
    rw [← ZEnergy.energySubmodule_eq_closure d]
    exact v.property
  have hsubset : {z | SmoothGraph d z} ⊆ Q := by
    rintro z ⟨w, g, hw, hgw, hs, hgq, rfl⟩
    have hge (x : OrbitSpace H) : g x = quotientGradient d w x := by
      obtain ⟨p, rfl⟩ := Quot.exists_rep x
      exact (hgq p).trans ((quotient_coordinates h.2.2.1 d w hs.2 p).1.symm)
    have he : ⟪hgw.toLp g, gradientMap d a⟫_ℂ =
        ∫ x, gradDensity d u w x ∂d.measure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hgw.coeFn_toLp, hg] with x hx hx'
      rw [hx, hx', hge]
      rfl
    have he' : l2Pair b (hw.toLp w) = ∫ x, lapDensity u w x ∂d.measure := by
      rw [ZEnergy.l2Pair_eq_integral]
      apply integral_congr_ae
      filter_upwards [hw.coeFn_toLp, hb] with x hx hx'
      rw [hx, hx']
      rfl
    change ⟪hgw.toLp g, gradientMap d a⟫_ℂ = l2Pair b (hw.toLp w)
    rw [he, he']
    exact (compact_green_full h d hu hs).symm
  have hvQ := closure_minimal hsubset hQ hv
  change ⟪gradientMap d v, gradientMap d a⟫_ℂ = l2Pair b (scalarMap d v) at hvQ
  change (l2Pair (scalarMap d a) (scalarMap d v) + ⟪gradientMap d v, gradientMap d a⟫_ℂ) -
    l2Pair (scalarMap d a) (scalarMap d v) = l2Pair b (scalarMap d v)
  rw [add_sub_cancel_left, hvQ]

/-- Specialization to the inhomogeneous equation with eigenvalue `s * (2 - s)`. -/
theorem weak_equation : weakEquationStatement := by
  intro H m h d u hu a s B ha hg hB v
  let L := s * (2 - s)
  let b : ScalarL2 d := L • scalarMap d a + B
  have hb : ∀ᵐ x ∂d.measure, b x = quotientLaplacian u x := by
    filter_upwards [Lp.coeFn_add (L • scalarMap d a) B, Lp.coeFn_smul L (scalarMap d a),
      ha, hB] with x hx hx' hax hBx
    change (L • scalarMap d a + B) x = _
    rw [hx, Pi.add_apply, hx', Pi.smul_apply, hax, hBx]
    rfl
  have he := energy_green h d u hu a b ha hg hb v
  have hpair : l2Pair b (scalarMap d v) =
      L * l2Pair (scalarMap d a) (scalarMap d v) + l2Pair B (scalarMap d v) := by
    simp [b, l2Pair, inner_add_right, inner_smul_right]
  rw [hpair] at he
  change energyPair a v - (1 + L) * l2Pair (scalarMap d a) (scalarMap d v) = _
  linear_combination he

end
end LocalUniformity.Eisenstein.ZContinuationGreen
