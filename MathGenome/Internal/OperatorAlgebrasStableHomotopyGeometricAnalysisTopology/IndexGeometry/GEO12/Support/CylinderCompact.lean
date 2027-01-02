import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Module.WeakDual
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TruncationEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CylinderCompact
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace
namespace IndexGeometry.GEO12.CylinderCompact
open WeakCylinders TruncationEnergy
variable {n : ℕ} {R : ℝ} {c : Point n} {K : Set (Point n)}

lemma plateau (hs : K ⊆ Q R c) (hk : IsCompact K) :
    ∃ χ : Scalar n, Test (Q R c) χ ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      ∀ z ∈ K, χ =ᶠ[𝓝 z] fun _ => 1 := by
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_cthickening_subset_open
    (isOpen_Ioo.prod Metric.isOpen_ball) hs
  obtain ⟨χ,hχ,hr,hsup,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) Metric.isOpen_thickening Metric.isClosed_cthickening
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have ht : tsupport χ ⊆ Metric.cthickening δ K := by
    rw [tsupport, hsup]
    exact Metric.closure_thickening_subset_cthickening _ _
  refine ⟨χ, ⟨hχ, hk.cthickening.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans hsub⟩, fun z => hr ⟨z,rfl⟩, ?_⟩
  intro z hz
  filter_upwards [Metric.isOpen_thickening.mem_nhds
    (Metric.self_subset_thickening (half_pos hδ) K hz)] with y hy
  exact (hone y).mp (Metric.thickening_subset_cthickening _ _ hy)

lemma testCutoff {χ : Scalar n} (ht : Test (Q R c) χ)
    (hr : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hne : (tsupport χ).Nonempty) :
    Cutoff R c χ := by
  obtain ⟨x,hx,hmin⟩ := IsCompact.exists_isMinOn ht.2.1 hne continuous_fst.continuousOn
  refine ⟨ht.1, fun z _ => hr z, x.1, (ht.2.2 hx).1.1, Prod.snd '' tsupport χ,
    ?_, IsCompact.image ht.2.1 continuous_snd, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (ht.2.2 hy).2
  · exact fun y hy => ⟨hmin hy.1, y, hy.1, rfl⟩

lemma cost_finite {χ : Scalar n} (hχ : ContDiff ℝ ∞ χ) (D : ℝ) :
    cutoffCost (Q R c) D χ 1 < ⊤ := by
  have hf := hχ.continuous_fderiv (by simp)
  have hx : Continuous (dx χ) := hf.clm_comp continuous_const
  have hr : Continuous (rate D χ 1) := by
    unfold rate
    simp only [Pi.one_apply, one_pow, one_mul]
    exact ((hf.clm_apply (continuous_const (y := ((1,0) : Point n)))).abs.add (hx.norm.pow 2)).add ((continuous_const (y := D^2)).mul (hχ.continuous.pow 2))
  have hk := (isCompact_Icc (a := c.1 - R^2) (b := c.1)).prod
    (isCompact_closedBall c.2 R)
  have hs : Q R c ⊆ Icc (c.1 - R^2) c.1 ×ˢ Metric.closedBall c.2 R :=
    prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  have hi : Integrable (rate D χ 1) (measureOn (Q R c)) :=
    (compact_int hk hr).mono_measure (Measure.restrict_mono hs le_rfl)
  change (∫⁻ z, ENNReal.ofReal (rate D χ 1 z) ∂measureOn (Q R c)) < ⊤
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun z => by unfold rate; positivity)]
  exact ENNReal.ofReal_lt_top

lemma cost_le {u χ : Scalar n} {D : ℝ}
    (hu : ∀ᵐ z ∂measureOn (Q R c), u z ∈ Icc (0 : ℝ) 1) :
    cutoffCost (Q R c) D χ u ≤ cutoffCost (Q R c) D χ 1 := by
  apply lintegral_mono_ae
  filter_upwards [hu] with z hz
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.1 hz.2 2) (by positivity)

theorem gradient : Specs.IndexGeometry.GEO12.CylinderCompact.gradient := by
  intro n c l L D A B g u h K hs hk
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, fun j => by simp [measureOn]⟩
  obtain ⟨χ,ht,hr,hone⟩ := plateau hs hk
  obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn hne continuous_fst.continuousOn
  have hχ := testCutoff ht hr ⟨x,subset_tsupport χ (show χ x ≠ 0 by
    rw [(hone x hx).eq_of_nhds]; exact one_ne_zero)⟩
  obtain ⟨t,hxt,htc⟩ := exists_between (hs hx).1.2
  obtain ⟨b,htb,hbc⟩ := exists_between htc
  obtain ⟨ρ,hρ,hn,hi,hsupp⟩ := exists_time_density htb
  obtain ⟨ψ,hψ,hd,hψr,hz,hp⟩ := time_cutoff htb hρ hn hi hsupp
  refine ⟨ENNReal.ofReal (2/l) * (ENNReal.ofReal (costFactor l L) *
    cutoffCost (Q (3/2) c) D χ 1), ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (cost_finite ht.1 D)), ?_⟩
  intro j
  obtain ⟨hc,hw,hsub,hu⟩ := h j
  have hwg := weighted_energy hc hw hsub (hu.mono fun _ hz' => hz'.1)
    hχ hψ hd hψr hn hbc hz
  have hg := past_gradient_bound (u := χ * u j) (g := χ • g j + u j • spatialGrad χ)
    (R := 3/2) (c := c) hc.1 htc hn hp hwg
  refine le_trans ?_ (hg.trans (mul_le_mul_right
    (mul_le_mul_right (cost_le hu) _) _))
  have hK : K ⊆ Q (3/2) c ∩ {z | z.1 < t} :=
    fun y hy => ⟨hs hy, lt_of_le_of_lt (hmax hy) hxt⟩
  unfold measureOn
  refine le_trans ?_ (lintegral_mono_set hK)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz'
  have he : fderiv ℝ χ z = 0 := by
    rw [(hone z hz').fderiv_eq]; exact (hasFDerivAt_const (1 : ℝ) z).fderiv
  simp [spatialGrad, dx, he, (hone z hz').eq_of_nhds]


open scoped CompactlySupported
open private test_integrable from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TruncationEnergy

variable {U : Set (Point n)} {φ : Scalar n}

lemma compactPreimage (hs : K ⊆ U) (hk : IsCompact K) :
    IsCompact ((Subtype.val : U → Point n) ⁻¹' K) := by
  rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
  · exact hk
  · simpa using hs

def restrictTest (ht : Test U φ) : C_c(U, ℝ) :=
  ⟨⟨fun x => φ x, ht.1.continuous.comp continuous_subtype_val⟩,
   HasCompactSupport.of_support_subset_isCompact (compactPreimage ht.2.2 ht.2.1)
    (fun _ hx => subset_tsupport φ hx)⟩

open Classical in
def extendZero (U : Set (Point n)) : C_c(U, ℝ) →ₗ[ℝ] Scalar n where
  toFun f z := if hz : z ∈ U then f ⟨z,hz⟩ else 0
  map_add' f h := by ext z; by_cases hz : z ∈ U <;> simp [hz]
  map_smul' a f := by ext z; by_cases hz : z ∈ U <;> simp [hz]

lemma extend_restrict (ht : Test U φ) : extendZero U (restrictTest ht) = φ := by
  ext z
  by_cases hz : z ∈ U
  · simp [extendZero,hz,restrictTest]
  · have h : φ z = 0 := by
      by_contra hn
      exact hz (ht.2.2 (subset_tsupport φ hn))
    simp [extendZero,hz,h]

def smoothDomain (U : Set (Point n)) : Submodule ℝ C_c(U, ℝ) where
  carrier := {f | ContDiff ℝ ∞ (extendZero U f)}
  zero_mem' := by simp; exact contDiff_const
  add_mem' := by
    intro f h hf hh
    change ContDiff ℝ ∞ (extendZero U (f+h))
    rw [map_add]
    exact ContDiff.add hf hh
  smul_mem' := by
    intro a f hf
    change ContDiff ℝ ∞ (extendZero U (a • f))
    rw [map_smul]
    exact contDiff_const.smul hf

lemma extended_test (f : smoothDomain U) : Test U (extendZero U f) := by
  have hk := f.val.hasCompactSupport.image (continuous_subtype_val (p := fun x => x ∈ U))
  have hs : tsupport (extendZero U f) ⊆ Subtype.val '' tsupport f.val := by
    apply closure_minimal _ hk.isClosed
    intro z hz
    by_cases h : z ∈ U
    · refine ⟨⟨z,h⟩,subset_tsupport _ ?_,rfl⟩
      simpa [Function.mem_support,extendZero,h] using hz
    · simp [Function.mem_support,extendZero,h] at hz
  refine ⟨f.property, hk.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact x.property

variable {l L D : ℝ} {A : Diffusion n} {B g : WeakCylinders.Field n} {u : Scalar n}

def defectDensity (A : Diffusion n) (B g : WeakCylinders.Field n)
    (u φ : Scalar n) : Scalar n :=
  fun z => u z * fderiv ℝ φ z (1,0) - spatialTerm A B g φ z

lemma density_integrable (hc : Coefficients U l L D A B) (hw : LocalEnergy U u g)
    (ht : Test U φ) : Integrable (defectDensity A B g u φ) (measureOn U) :=
  (test_integrable hw ht (1,0)).sub (spatial_integrable hc hw ht)

lemma density_integral :
    (∫ z, defectDensity A B g u φ z ∂measureOn U) =
      -WeakCylinders.residual U A B 0 u g φ := by
  unfold WeakCylinders.residual
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  simp only [defectDensity, spatialTerm, Pi.zero_apply]
  ring

def defectFunctional (hc : Coefficients U l L D A B) (hw : LocalEnergy U u g) :
    C_c(U, ℝ) →ₗ.[ℝ] ℝ :=
  ⟨smoothDomain U, {
    toFun := fun f => ∫ z, defectDensity A B g u (extendZero U f.val) z ∂measureOn U
    map_add' := by
      intro f h
      rw [Submodule.coe_add, map_add, ← integral_add
        (density_integrable hc hw (extended_test f)) (density_integrable hc hw (extended_test h))]
      apply integral_congr_ae
      filter_upwards with z
      unfold defectDensity spatialTerm
      rw [fderiv_add ((extended_test f).1.differentiable (by simp) z)
        ((extended_test h).1.differentiable (by simp) z)]
      simp only [add_apply,Pi.add_apply]
      ring
    map_smul' := by
      intro a f
      rw [Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply, smul_eq_mul,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      unfold defectDensity spatialTerm
      rw [fderiv_const_smul ((extended_test f).1.differentiable (by simp) z)]
      simp only [smul_apply,Pi.smul_apply,smul_eq_mul]
      ring }⟩

lemma smoothDominates (y : C_c(Q R c, ℝ)) :
    ∃ x : smoothDomain (Q R c), 0 ≤ x.val + y := by
  obtain ⟨M,hM⟩ := y.hasCompactSupport.exists_bound_of_continuous y.continuous
  have hk := y.hasCompactSupport.image continuous_subtype_val
  have hs : Subtype.val '' tsupport y ⊆ Q R c := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  obtain ⟨χ,ht,hr,hone⟩ := plateau hs hk
  have hm : restrictTest ht ∈ smoothDomain (Q R c) := by
    change ContDiff ℝ ∞ (extendZero _ _)
    rw [extend_restrict]
    exact ht.1
  refine ⟨|M| • (⟨_, hm⟩ : smoothDomain (Q R c)), ?_⟩
  intro z
  change 0 ≤ |M| * χ z + y z
  by_cases hz : y z = 0
  · rw [hz,add_zero]
    exact mul_nonneg (abs_nonneg _) (hr _).1
  rw [(hone _ ⟨z,subset_tsupport _ hz,rfl⟩).eq_of_nhds, mul_one]
  have hy := hM z
  rw [Real.norm_eq_abs] at hy
  linarith [(abs_le.mp hy).1,le_abs_self M]

lemma represents (hc : Coefficients (Q R c) l L D A B) (hw : LocalEnergy (Q R c) u g)
    (hsub : ∀ φ, Test (Q R c) φ → (∀ z, 0 ≤ φ z) →
      WeakCylinders.residual (Q R c) A B 0 u g φ ≤ 0) :
    ∃ Λ : C_c(Q R c, ℝ) →ₚ[ℝ] ℝ, ∀ φ (ht : Test (Q R c) φ),
      Λ (restrictTest ht) = -WeakCylinders.residual (Q R c) A B 0 u g φ := by
  have hpos : ∀ x : smoothDomain (Q R c), 0 ≤ x.val → 0 ≤ defectFunctional hc hw x := by
    intro x hx
    change 0 ≤ ∫ z, defectDensity A B g u (extendZero _ x.val) z ∂measureOn (Q R c)
    rw [density_integral, neg_nonneg]
    apply hsub _ (extended_test x)
    intro z
    by_cases hz : z ∈ Q R c
    · simpa [extendZero,hz] using (show 0 ≤ x.val ⟨z,hz⟩ from hx _)
    · simp [extendZero,hz]
  let : PosSMulMono ℝ C_c(Q R c, ℝ) := ⟨fun _ ha _ _ hxy z => mul_le_mul_of_nonneg_left (hxy z) ha⟩
  obtain ⟨T,he,hp⟩ := riesz_extension (PointedCone.positive ℝ _) (defectFunctional hc hw)
    hpos (fun y => smoothDominates y)
  have hm : Monotone T := by
    intro x y hxy
    have h := hp (y-x) (sub_nonneg.mpr hxy)
    rwa [map_sub, sub_nonneg] at h
  refine ⟨⟨T,hm⟩, fun φ ht => ?_⟩
  have hx : restrictTest ht ∈ smoothDomain (Q R c) := by
    change ContDiff ℝ ∞ (extendZero _ _)
    rw [extend_restrict]
    exact ht.1
  refine (he ⟨_,hx⟩).trans ?_
  change (∫ z, defectDensity A B g u (extendZero _ (restrictTest ht)) z ∂measureOn (Q R c)) = _
  rw [extend_restrict,density_integral]

lemma density_bound (hc : Coefficients U l L D A B)
    (hu : ∀ᵐ z ∂measureOn U, u z ∈ Icc (0 : ℝ) 1)
    {M : ℝ} (hM : 0 ≤ M) (hd : ∀ z, ‖fderiv ℝ φ z‖ ≤ M)
    (hr : ∀ z, φ z ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ z ∂measureOn U, ‖defectDensity A B g u φ z‖ ≤
      (M + (M * L + D)) * (1 + ‖g z‖ ^ 2) := by
  filter_upwards [hu,diffusion_bound hc,hc.2.2.2.2.2] with z hz ha hb
  have hL := hc.1.trans_le hc.2.1
  have hD := hc.2.2.1
  have hder (v : Point n) : ‖fderiv ℝ φ z v‖ ≤ M * ‖v‖ :=
    ((fderiv ℝ φ z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hd z) (norm_nonneg v))
  have htime : ‖u z * fderiv ℝ φ z (1,0)‖ ≤ M := by
    rw [norm_mul, Real.norm_eq_abs,abs_of_nonneg hz.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans ?_
    simpa [Prod.norm_def] using hder (1,0)
  have hspace : ‖fderiv ℝ φ z (0,A z (g z))‖ ≤ M * (L * ‖g z‖) := by
    apply (hder _).trans
    simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (((A z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) hM
  have hdrift : ‖⟪B z,g z⟫_ℝ * φ z‖ ≤ D * ‖g z‖ := by
    rw [norm_mul, Real.norm_eq_abs (φ z),abs_of_nonneg (hr z).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr z).2).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb.1 (norm_nonneg _)))
  unfold defectDensity spatialTerm
  refine (norm_sub_le _ _).trans (le_trans
    (add_le_add htime ((norm_sub_le _ _).trans (add_le_add hspace hdrift))) ?_)
  have h : ‖g z‖ ≤ 1 + ‖g z‖^2 := by nlinarith [sq_nonneg (‖g z‖-1)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ M*L+D by positivity),
    mul_nonneg hM (sq_nonneg ‖g z‖)]

lemma density_restrict (ht : Test U φ) :
    (∫ z, defectDensity A B g u φ z ∂measureOn (tsupport φ)) =
      -WeakCylinders.residual U A B 0 u g φ := by
  rw [← density_integral]
  have he : (measureOn U).restrict (tsupport φ) = measureOn (tsupport φ) :=
    Measure.restrict_restrict_of_subset ht.2.2
  rw [← he]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hφ : φ z = 0 := not_ne_iff.mp (fun h => hz (subset_tsupport _ h))
  have hd : fderiv ℝ φ z = 0 := not_ne_iff.mp
    (fun h => hz (tsupport_fderiv_subset ℝ (subset_tsupport _ h)))
  simp [defectDensity, spatialTerm, hφ, hd]

lemma uniform_pairing {a : ℕ → Diffusion n} {b G : ℕ → WeakCylinders.Field n}
    {w : ℕ → Scalar n} (h : BoundedSubsolutions U l L D a b G w)
    (hg : GradientBound U G) (ht : Test U φ) (hr : ∀ z, φ z ∈ Icc (0 : ℝ) 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ j, ENNReal.ofReal
      (-WeakCylinders.residual U (a j) (b j) 0 (w j) (G j) φ) ≤ C := by
  obtain ⟨M,hd⟩ := (ht.2.1.fderiv ℝ).exists_bound_of_continuous
    (ht.1.continuous_fderiv (by simp))
  have hM := (norm_nonneg _).trans (hd 0)
  obtain ⟨N,hN,hb⟩ := hg _ ht.2.2 ht.2.1
  let μ := measureOn (tsupport φ)
  have hμ : μ univ < ⊤ := by
    simp only [μ,measureOn,Measure.restrict_apply_univ]
    exact IsCompact.measure_lt_top ht.2.1
  refine ⟨ENNReal.ofReal (M + (M * L + D)) * (μ univ + N),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hμ,hN⟩), ?_⟩
  intro j
  obtain ⟨hc,_,_,hu⟩ := h j
  have hL := hc.1.trans_le hc.2.1
  have hD := hc.2.2.1
  rw [← density_restrict ht]
  refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans ?_)
  have hle : μ ≤ measureOn U := Measure.restrict_mono ht.2.2 le_rfl
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (M + (M * L + D)) * (1 + ‖G j z‖ₑ ^ 2) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [(density_bound (g := G j) hc hu hM hd hr).filter_mono
        (ae_mono hle)] with z hz
      simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ M + (M * L + D)),
        ENNReal.ofReal_add zero_le_one (sq_nonneg _),ENNReal.ofReal_one,
        ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using ENNReal.ofReal_le_ofReal hz
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left measurable_const,lintegral_const,one_mul]
      exact mul_le_mul_right (add_le_add le_rfl (hb j)) _

theorem defects {a : ℕ → Diffusion n} {b G : ℕ → WeakCylinders.Field n}
    {w : ℕ → Scalar n} (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w) :
    Defects (Q (3/2) c) a b G w := by
  have ho : IsOpen (Q (3/2) c) := isOpen_Ioo.prod Metric.isOpen_ball
  let := ho.locallyCompactSpace
  choose Λ hΛ using fun j => represents (h j).1 (h j).2.1 (h j).2.2.1
  refine ⟨fun j => RealRMK.rieszMeasure (Λ j), fun j => by infer_instance, ?_, ?_⟩
  · intro K hs hk
    obtain ⟨χ,ht,hr,hone⟩ := plateau hs hk
    obtain ⟨C,hC,hb⟩ := uniform_pairing h (gradient h) ht hr
    refine ⟨C,hC,fun j => ?_⟩
    refine (RealRMK.rieszMeasure_le_of_eq_one (Λ j) (f := restrictTest ht)
      (fun x => (hr x).1) (compactPreimage hs hk)
      (fun x hx => (hone x hx).eq_of_nhds)).trans ?_
    rw [hΛ j χ ht]
    exact hb j
  · intro j φ ht
    exact (RealRMK.integral_rieszMeasure (Λ j) (restrictTest ht)).trans (hΛ j φ ht)

/-- Simultaneous weak selection for a countable family of local Hilbert norms. -/
lemma weakHilbert (E : ℕ → Type) [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℝ (E k)] [∀ k, CompleteSpace (E k)]
    [∀ k, TopologicalSpace.SeparableSpace (E k)] (x : ∀ k, ℕ → E k)
    (r : ℕ → ℝ) (hx : ∀ k i, ‖x k i‖ ≤ r k) :
    ∃ (σ : ℕ → ℕ) (y : ∀ k, E k), StrictMono σ ∧ ∀ k (z : E k),
      Tendsto (fun i => ⟪x k (σ i),z⟫_ℝ) atTop (𝓝 ⟪y k,z⟫_ℝ) := by
  let T := fun k => InnerProductSpace.toDual ℝ (E k)
  let S := fun k => WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (E k)) (r k)
  have hc (k) : IsCompact (S k) :=
    WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E k) _ _
  let : ∀ k, CompactSpace (S k) := fun k => isCompact_iff_compactSpace.mp (hc k)
  let : ∀ k, TopologicalSpace.MetrizableSpace (S k) := fun k =>
    WeakDual.metrizable_of_isCompact ℝ (E k) (S k) (hc k)
  let f : ℕ → ∀ k, S k := fun i k =>
    ⟨StrongDual.toWeakDual (T k (x k i)), by
      change dist (T k (x k i)) 0 ≤ r k
      rw [dist_zero_right, (T k).norm_map]
      exact hx k i⟩
  obtain ⟨ξ,σ,hσ,hlim⟩ := CompactSpace.tendsto_subseq f
  refine ⟨σ,fun k => (T k).symm (ξ k).val.toStrongDual,hσ,fun k z => ?_⟩
  have ht := ((WeakDual.eval_continuous (𝕜 := ℝ) z).tendsto (ξ k).val).comp
    (continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hlim) k))
  change Tendsto (fun i => T k (x k (σ i)) z) atTop (𝓝 ((ξ k).val.toStrongDual z)) at ht
  rw [← (T k).apply_symm_apply (ξ k).val.toStrongDual] at ht
  exact ht

open scoped NNReal

lemma weakGradientOn {a : ℕ → Diffusion n} {b G : ℕ → WeakCylinders.Field n}
    {w : ℕ → Scalar n} (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w)
    (K : ℕ → Set (Point n)) (hs : ∀ k, K k ⊆ Q (3/2) c) (hk : ∀ k, IsCompact (K k)) :
    ∃ (σ : ℕ → ℕ) (Y : ℕ → WeakCylinders.Field n), StrictMono σ ∧ ∀ k,
      MemLp (Y k) 2 (measureOn (K k)) ∧
      ∀ H : WeakCylinders.Field n, MemLp H 2 (measureOn (K k)) →
        Tendsto (fun j => ∫ z, ⟪G (σ j) z, H z⟫_ℝ ∂measureOn (K k)) atTop
          (𝓝 (∫ z, ⟪Y k z, H z⟫_ℝ ∂measureOn (K k))) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : ∀ k, TopologicalSpace.SeparableSpace (Lp (Space n) 2 (measureOn (K k))) := by
    intro k
    unfold measureOn
    infer_instance
  choose C hC hb using fun k => gradient h (K k) (hs k) (hk k)
  have hm (k j : ℕ) := (localL2 (h j).2.1 (hs k) (hk k)).2
  let X := fun k j => (hm k j).toLp (G j)
  have hX (k j : ℕ) : ‖X k j‖ ≤ Real.sqrt (C k).toReal := by
    rw [Real.le_sqrt (norm_nonneg _) ENNReal.toReal_nonneg]
    have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) (hm k j).aestronglyMeasurable
    norm_num at he
    unfold X
    rw [Lp.norm_toLp, ← ENNReal.toReal_pow, he]
    exact ENNReal.toReal_mono (hC k).ne (hb k j)
  obtain ⟨σ,Y,hσ,hlim⟩ := weakHilbert (fun k => Lp (Space n) 2 (measureOn (K k))) X
    (fun k => Real.sqrt (C k).toReal) hX
  refine ⟨σ,fun k => Y k,hσ,fun k => ⟨Lp.memLp (Y k),fun H hH => ?_⟩⟩
  have ht := hlim k (hH.toLp H)
  simp only [L2.inner_def] at ht
  have he (j) : (∫ z, ⟪X k (σ j) z, hH.toLp H z⟫_ℝ ∂measureOn (K k)) =
      ∫ z, ⟪G (σ j) z, H z⟫_ℝ ∂measureOn (K k) := by
    apply integral_congr_ae
    filter_upwards [(hm k (σ j)).coeFn_toLp,hH.coeFn_toLp] with z hz hz'
    rw [show X k (σ j) z = G (σ j) z from hz,hz']
  have he' : (∫ z, ⟪Y k z, hH.toLp H z⟫_ℝ ∂measureOn (K k)) =
      ∫ z, ⟪Y k z, H z⟫_ℝ ∂measureOn (K k) := by
    apply integral_congr_ae
    filter_upwards [hH.coeFn_toLp] with z hz
    rw [hz]
  simp_rw [he,he'] at ht
  exact ht

def WeakOn (K : Set (Point n)) (G : ℕ → WeakCylinders.Field n)
    (Y : WeakCylinders.Field n) : Prop :=
  MemLp Y 2 (measureOn K) ∧
    ∀ H : WeakCylinders.Field n, MemLp H 2 (measureOn K) →
      Tendsto (fun j => ∫ z, ⟪G j z, H z⟫_ℝ ∂measureOn K) atTop
        (𝓝 (∫ z, ⟪Y z, H z⟫_ℝ ∂measureOn K))

variable {G : ℕ → WeakCylinders.Field n} {Y Z : WeakCylinders.Field n}

lemma WeakOn.restrict (hw : WeakOn U G Y) (hs : K ⊆ U) (hk : MeasurableSet K) :
    WeakOn K G Y := by
  refine ⟨hw.1.mono_measure (Measure.restrict_mono hs le_rfl),fun H hH => ?_⟩
  have hm : (measureOn U).restrict K = measureOn K :=
    Measure.restrict_restrict_of_subset hs
  have hi : MemLp (K.indicator H) 2 (measureOn U) := by
    rw [memLp_indicator_iff_restrict hk.nullMeasurableSet,hm]
    exact hH
  have he (X : WeakCylinders.Field n) :
      (∫ z, ⟪X z, K.indicator H z⟫_ℝ ∂measureOn U) =
        ∫ z, ⟪X z,H z⟫_ℝ ∂measureOn K := by
    rw [← hm, ← integral_indicator hk]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ K <;> simp [hz]
  have ht := hw.2 _ hi
  simp_rw [he] at ht
  exact ht

lemma WeakOn.unique (hy : WeakOn K G Y) (hz : WeakOn K G Z) :
    Y =ᵐ[measureOn K] Z := by
  have he : hy.1.toLp Y = hz.1.toLp Z := by
    apply ext_inner_right ℝ
    intro H
    rw [L2.inner_def,L2.inner_def]
    refine Eq.trans ?_ ((tendsto_nhds_unique (hy.2 H (Lp.memLp H))
      (hz.2 H (Lp.memLp H))).trans ?_)
    · apply integral_congr_ae
      filter_upwards [hy.1.coeFn_toLp] with x hx
      rw [hx]
    · apply integral_congr_ae
      filter_upwards [hz.1.coeFn_toLp] with x hx
      rw [hx]
  exact hy.1.coeFn_toLp.symm.trans (he.symm ▸ hz.1.coeFn_toLp)

lemma WeakOn.congr (hy : WeakOn K G Y) (he : Y =ᵐ[measureOn K] Z) : WeakOn K G Z := by
  refine ⟨hy.1.ae_eq he,fun H hH => ?_⟩
  have hi : (∫ z, ⟪Y z,H z⟫_ℝ ∂measureOn K) =
      ∫ z, ⟪Z z,H z⟫_ℝ ∂measureOn K := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [← hi]
  exact hy.2 H hH

theorem weakGradient {a : ℕ → Diffusion n} {b : ℕ → WeakCylinders.Field n}
    {w : ℕ → Scalar n} (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w) :
    ∃ (σ : ℕ → ℕ) (Z : WeakCylinders.Field n), StrictMono σ ∧
      AEStronglyMeasurable Z (measureOn (Q (3/2) c)) ∧
      ∀ K ⊆ Q (3/2) c, IsCompact K → WeakOn K (G ∘ σ) Z := by
  classical
  let U := Q (3/2) c
  have ho : IsOpen U := isOpen_Ioo.prod Metric.isOpen_ball
  let := ho.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let S := fun k => Subtype.val '' E k
  have hs (k) : S k ⊆ U := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  have hk (k) : IsCompact (S k) := (E.isCompact k).image continuous_subtype_val
  obtain ⟨σ,Y,hσ,hw⟩ := weakGradientOn h S hs hk
  have hw' (k) : WeakOn (S k) (G ∘ σ) (Y k) := hw k
  let Z : WeakCylinders.Field n := fun z => if hz : z ∈ U then Y (E.find ⟨z,hz⟩) z else 0
  have he (k) : WeakOn (S k) (G ∘ σ) Z := by
    apply (hw' k).congr
    have heq (i) (hi : i ≤ k) : Y k =ᵐ[measureOn (S i)] Y i :=
      ((hw' k).restrict (image_mono (E.subset hi)) (hk i).measurableSet).unique (hw' i)
    have hall : ∀ᵐ z ∂measureOn (S k), ∀ i, i ≤ k → z ∈ S i → Y k z = Y i z := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases hi : i ≤ k
      · have hh := (ae_restrict_iff' (hk i).measurableSet).mp (heq i hi)
        exact (hh.filter_mono (ae_mono Measure.restrict_le_self)).mono fun z hz _ => hz
      · exact Eventually.of_forall fun z h' => (hi h').elim
    filter_upwards [hall,ae_restrict_mem (hk k).measurableSet] with z hz hzk
    have hzu := hs k hzk
    let x : U := ⟨z,hzu⟩
    have hx : x ∈ E k := by
      obtain ⟨y,hy,he⟩ := hzk
      exact (show y = x from Subtype.ext he) ▸ hy
    simp only [Z,dite_eq_left hzu]
    exact hz _ (E.mem_iff_find_le.mp hx) ⟨x,E.mem_find x,rfl⟩
  refine ⟨σ,Z,hσ,?_,?_⟩
  · have hU : U = ⋃ k, S k := by
      refine Subset.antisymm (fun z hz => ?_) (iUnion_subset hs)
      obtain ⟨k,hk'⟩ := E.exists_mem ⟨z,hz⟩
      exact mem_iUnion.mpr ⟨k,⟨z,hz⟩,hk',rfl⟩
    change AEStronglyMeasurable Z (measureOn U)
    rw [hU,measureOn,aestronglyMeasurable_iUnion_iff]
    exact fun k => (he k).1.aestronglyMeasurable
  · intro K hK hc
    obtain ⟨k,hsub⟩ := E.exists_superset_of_isCompact (compactPreimage hK hc)
    exact (he k).restrict (fun z hz => ⟨⟨z,hK hz⟩,hsub hz,rfl⟩) hc.measurableSet

lemma weakTestLimit (hG : ∀ K ⊆ U, IsCompact K → WeakOn K G Y)
    (ht : Test U φ) (v : Space n) :
    Tendsto (fun j => ∫ z, ⟪G j z,v⟫_ℝ * φ z ∂measureOn U) atTop
      (𝓝 (∫ z, ⟪Y z,v⟫_ℝ * φ z ∂measureOn U)) := by
  have hm : MemLp (fun z => φ z • v) 2 (measureOn (tsupport φ)) := by
    unfold measureOn
    exact (ht.1.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact ht.2.1 (by
        intro z hz
        apply subset_tsupport
        exact fun he => hz (by simp [he])))
  have hl := (hG _ ht.2.2 ht.2.1).2 _ hm
  have he (X : WeakCylinders.Field n) :
      (∫ z, ⟪X z,v⟫_ℝ * φ z ∂measureOn U) =
        ∫ z, ⟪X z,φ z • v⟫_ℝ ∂measureOn (tsupport φ) := by
    simp only [real_inner_smul_right,mul_comm (φ _)]
    apply pair_restrict ht.2.2 ht.2.1
    exact fun z hz => subset_tsupport _ (fun he => hz (by simp [he]))
  simp_rw [he]
  exact hl

theorem localLimit_of_ae {a : ℕ → Diffusion n} {b : ℕ → WeakCylinders.Field n}
    {w : ℕ → Scalar n} (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (v : Scalar n)
    (hv : ∀ᵐ z ∂measureOn (Q (3/2) c), Tendsto (fun j => w (τ j) z) atTop (𝓝 (v z))) :
    LocalLimit (Q (3/2) c) G w := by
  let U := Q (3/2) c
  obtain ⟨σ,Y,hσ,hY,hweak⟩ := weakGradient (a := a ∘ τ) (b := b ∘ τ)
    (G := G ∘ τ) (w := w ∘ τ) (c := c) (l := l) (L := L) (D := D) (fun j => h (τ j))
  let W := w ∘ τ ∘ σ
  have hm (j) : AEStronglyMeasurable (W j) (measureOn U) := (h (τ (σ j))).2.1.1
  have ht : ∀ᵐ z ∂measureOn U, Tendsto (fun j => W j z) atTop (𝓝 (v z)) :=
    hv.mono fun z hz => hz.comp hσ.tendsto_atTop
  have hvm := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  have hb : ∀ᵐ z ∂measureOn U, ∀ j, ‖W j z‖ ≤ 1 := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [(h (τ (σ j))).2.2.2] with z hz
    change ‖w (τ (σ j)) z‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg hz.1]
    exact hz.2
  have hvb : ∀ᵐ z ∂measureOn U, ‖v z‖ ≤ 1 := by
    filter_upwards [ht,hb] with z hz hz'
    exact le_of_tendsto hz.norm (Eventually.of_forall hz')
  refine ⟨τ ∘ σ,v,Y,hτ.comp hσ,⟨hvm,hY,?_,?_⟩,?_⟩
  · intro K hs hk
    have hle : measureOn K ≤ measureOn U := Measure.restrict_mono hs le_rfl
    have h2 : MemLp v 2 (measureOn K) := (compact_L2 hk (continuous_const (y := (1:ℝ)))).mono'
      (hvm.mono_measure hle) (hvb.filter_mono (ae_mono hle))
    unfold energyNorm
    rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num), ENNReal.add_lt_top,
      ENNReal.pow_lt_top_iff, ENNReal.pow_lt_top_iff]
    exact ⟨Or.inl h2,Or.inl (hweak K hs hk).1⟩
  · intro φ hp e
    have hf := (hp.1.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := ((0,e) : Point n)))
    have hi : Integrable (fun z => fderiv ℝ φ z (0,e)) (measureOn U) := by
      unfold measureOn
      exact hf.integrable_of_hasCompactSupport (hp.2.1.fderiv_apply ℝ _)
    have hlim : Tendsto (fun j => ∫ z, W j z * fderiv ℝ φ z (0,e) ∂measureOn U) atTop
        (𝓝 (∫ z, v z * fderiv ℝ φ z (0,e) ∂measureOn U)) := by
      apply tendsto_integral_of_dominated_convergence (fun z => ‖fderiv ℝ φ z (0,e)‖)
        (fun j => (hm j).mul hf.aestronglyMeasurable) hi.norm
      · intro j
        filter_upwards [hb] with z hz
        rw [Pi.mul_apply,norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hz j)
      · exact ht.mono fun z hz => hz.mul_const _
    exact tendsto_nhds_unique (weakTestLimit hweak hp e)
      (hlim.neg.congr' (Eventually.of_forall fun j => ((h (τ (σ j))).2.1.2.2.2 φ hp e).symm))
  · intro K hs hk
    refine ⟨?_,(hweak K hs hk).2⟩
    have hle : measureOn K ≤ measureOn U := Measure.restrict_mono hs le_rfl
    have hme (j) := ((hm j).sub hvm).mono_measure hle
    change Tendsto (fun j => eLpNorm (W j - v) 1 (measureOn K)) atTop (𝓝 0)
    simp_rw [eLpNorm_one_eq_lintegral_enorm (hme _)]
    have hf : (∫⁻ _ : Point n, (2 : ℝ≥0∞) ∂measureOn K) ≠ ⊤ := by
      rw [lintegral_const,measureOn,Measure.restrict_apply_univ]
      exact (ENNReal.mul_lt_top (by simp) hk.measure_lt_top).ne
    have hl : ∀ᵐ z ∂measureOn K, Tendsto (fun j => ‖(W j - v) z‖ₑ) atTop (𝓝 0) := by
      filter_upwards [ht.filter_mono (ae_mono hle)] with z hz
      simpa using (hz.sub_const (v z)).enorm
    have hd (j) : ∀ᵐ z ∂measureOn K, ‖(W j - v) z‖ₑ ≤ 2 := by
      filter_upwards [hb.filter_mono (ae_mono hle),hvb.filter_mono (ae_mono hle)] with z hz hz'
      have hh : ‖W j z - v z‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hz j])
      rw [Pi.sub_apply, ← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal hh).trans (by norm_num)
    simpa using tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0)
      (fun _ => 2) (fun j => (hme j).enorm) hd hf hl

end IndexGeometry.GEO12.CylinderCompact

end

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal
namespace IndexGeometry.GEO12.CylinderCompact
open WeakCylinders TruncationEnergy
variable {n : ℕ} {U K : Set (Point n)} {χ u ψ : Scalar n} {g : WeakCylinders.Field n}
  {l L D : ℝ} {A : Diffusion n} {B : WeakCylinders.Field n}
  {a : ℕ → Diffusion n} {b G : ℕ → WeakCylinders.Field n} {w : ℕ → Scalar n}
  {c : Point n}

local instance haar : (volume : Measure (Point n)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma squareBound (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w)
    (hs : K ⊆ Q (3/2) c) (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, (∫ z, ‖G j z‖ ^ 2 ∂measureOn K) ≤ C := by
  obtain ⟨C,hC,hb⟩ := gradient h K hs hk
  refine ⟨C.toReal, ENNReal.toReal_nonneg,fun j => ?_⟩
  have hm := (localL2 (h j).2.1 hs hk).2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
    (hm.aestronglyMeasurable.norm.pow 2)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact ENNReal.toReal_mono hC.ne (hb j)

lemma cutoff_mem (ht : Test U χ) (hw : LocalEnergy U u g) :
    MemLp (χ * u) 2 volume := by
  have he : χ * u = (tsupport χ).indicator (χ * u) := by
    symm
    exact indicator_eq_self.mpr (fun z hz => subset_tsupport χ (left_ne_zero_of_mul hz))
  rw [he,memLp_indicator_iff_restrict ht.2.1.measurableSet.nullMeasurableSet]
  exact (localL2 (cutoff_local ht.1 hw) ht.2.2 ht.2.1).1

lemma cutoff_range (ht : Test U χ) (hr : ∀ z, χ z ∈ Icc (0:ℝ) 1)
    (hu : ∀ᵐ z ∂measureOn U, u z ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂volume, (χ * u) z ∈ Icc (0:ℝ) 1 := by
  have ha := hu.filter_mono (ae_mono (show measureOn (tsupport χ) ≤ measureOn U from
    Measure.restrict_mono ht.2.2 le_rfl))
  filter_upwards [(ae_restrict_iff' ht.2.1.measurableSet).mp ha] with z hz
  by_cases h : χ z = 0
  · simp [h]
  have hv := hz (subset_tsupport χ h)
  exact ⟨mul_nonneg (hr z).1 hv.1, (mul_le_of_le_one_left hv.1 (hr z).2).trans hv.2⟩

lemma square_int {E : Type} [NormedAddCommGroup E] {f : Point n → E} {μ : Measure (Point n)}
    (hf : MemLp f 2 μ) : Integrable (fun z => ‖f z‖ ^ 2) μ :=
  MemLp.integrable_norm_pow (p := 2) (by simpa using hf) (by decide)

/-- Differentiate the correlation along a segment, moving the derivative onto the smooth factor. -/
lemma corr_mean (hu : Integrable u volume) (hp : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (h : Point n) :
    ∃ y : Point n, (∫ z, u z * ψ (z + h)) - (∫ z, u z * ψ z) =
      ∫ z, u z * fderiv ℝ (fun x => ψ (x + y)) z h := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hp.continuous
  have hd := hp.continuous_fderiv (by simp)
  obtain ⟨N,hN⟩ := (hk.fderiv ℝ).exists_bound_of_continuous hd
  let F := fun (t : ℝ) (z : Point n) => u z * ψ (z + t • h)
  let J := fun (t : ℝ) (z : Point n) => u z * fderiv ℝ ψ (z + t • h) h
  have hi (t : ℝ) : Integrable (F t) volume := by
    simp only [F, mul_comm (u _)]
    exact hu.bdd_mul (hp.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z => hM _)
  have hf (t : ℝ) : HasDerivAt (fun s => ∫ z, F s z) (∫ z, J t z) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := J)
      (univ_mem : univ ∈ 𝓝 t) (Eventually.of_forall fun s => (hi s).aestronglyMeasurable)
      (hi t) (hu.aestronglyMeasurable.mul
        ((hd.comp (continuous_id.add continuous_const)).clm_apply continuous_const).aestronglyMeasurable)
      ?_ (hu.norm.mul_const (N * ‖h‖)) ?_).2
    · filter_upwards with z s _
      unfold J
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (((fderiv ℝ ψ _).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right (hN _) (norm_nonneg h))) (norm_nonneg _)
    · filter_upwards with z s _
      have he : HasDerivAt (fun r : ℝ => z + r • h) h s := by
        simpa using (((hasDerivAt_id' s).smul_const h).const_add z)
      exact (((hp.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s he)).const_mul _
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).continuousOn (fun t _ => hf t)
  refine ⟨s • h,?_⟩
  simp only [F, one_smul, zero_smul,add_zero,sub_zero,div_one] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards with z
  have ha : HasFDerivAt (fun x => ψ (x + s • h)) (fderiv ℝ ψ (z + s • h)) z :=
    ((hp.differentiable (by simp) _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (s • h)))
  rw [ha.fderiv]

lemma product_test (ht : Test U χ) (hp : ContDiff ℝ ∞ ψ) : Test U (χ * ψ) :=
  ⟨ht.1.mul hp, ht.2.1.mul_right,tsupport_mul_subset_left.trans ht.2.2⟩

lemma cut_pair (_ht : Test U χ) (f : Scalar n) :
    (∫ z, (χ * u) z * f z) = ∫ z, u z * (χ z * f z) ∂measureOn (tsupport χ) := by
  unfold measureOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.mul_apply]; ring
  · intro z hz
    have h : χ z = 0 := by_contra fun hn => hz (subset_tsupport _ hn)
    simp [h]

def cutGrad (χ u : Scalar n) (g : WeakCylinders.Field n) : WeakCylinders.Field n :=
  χ • g + u • spatialGrad χ

lemma cutoff_ibp (ht : Test U χ) (hw : LocalEnergy U u g) (hp : ContDiff ℝ ∞ ψ)
    (v : Space n) :
    (∫ z, (χ * u) z * fderiv ℝ ψ z (0,v)) =
      -(∫ z, ⟪cutGrad χ u g z,v⟫_ℝ * ψ z ∂measureOn (tsupport χ)) := by
  let K := tsupport χ
  have hk : IsCompact K := ht.2.1
  have hs : K ⊆ U := ht.2.2
  have hp' := product_test ht hp
  have he := hw.2.2.2 _ hp' v
  rw [pair_restrict hs hk (F := fun z => ⟪g z,v⟫_ℝ * (χ * ψ) z)
    (fun _ hz => subset_tsupport χ (left_ne_zero_of_mul (right_ne_zero_of_mul hz))),
    pair_restrict hs hk (F := fun z => u z * fderiv ℝ (χ * ψ) z (0,v))
      (fun _ hz => tsupport_mul_subset_left (tsupport_fderiv_apply_subset ℝ _
        (subset_tsupport _ (right_ne_zero_of_mul hz))))] at he
  have hd := (ht.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := ((0,v) : Point n)))
  have hi := (component_L2 (localL2 hw hs hk).2 v).integrable_mul (compact_L2 hk hp'.1.continuous)
  have hj := (localL2 hw hs hk).1.integrable_mul (compact_L2 hk (hd.mul hp.continuous))
  have ht' := (localL2 hw hs hk).1.integrable_mul (compact_L2 hk (ht.1.continuous.mul
    ((hp.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((0,v) : Point n))))))
  rw [cut_pair ht]
  have h1 (z : Point n) : ⟪cutGrad χ u g z,v⟫_ℝ * ψ z =
      ⟪g z,v⟫_ℝ * (χ * ψ) z + u z * (fderiv ℝ χ z (0,v) * ψ z) := by
    change ⟪χ z • g z + u z • spatialGrad χ z,v⟫_ℝ * ψ z = _
    simp only [Pi.mul_apply,inner_add_left,
      real_inner_smul_left,spatialGrad,InnerProductSpace.toDual_symm_apply,dx,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]
    ring
  have h2 (z : Point n) : u z * fderiv ℝ (χ * ψ) z (0,v) =
      u z * (χ z * fderiv ℝ ψ z (0,v)) + u z * (fderiv ℝ χ z (0,v) * ψ z) := by
    rw [fderiv_mul (ht.1.differentiable (by simp) z) (hp.differentiable (by simp) z)]
    simp only [add_apply,smul_apply,smul_eq_mul]; ring
  simp_rw [h2] at he
  simp_rw [h1]
  erw [integral_add ht' hj] at he
  erw [integral_add hi hj,he]
  simp only [K,Pi.mul_apply]; ring

lemma avg_range (hu : ∀ᵐ z ∂volume, u z ∈ Icc (0:ℝ) 1) (ε : ℝ) (x : Point n) :
    average ε u x ∈ Icc (0:ℝ) 1 := by
  rw [average_apply]
  have hi : Integrable (fun z => kernel n ε (x - z)) volume :=
    (kernel_smooth n ε).continuous.comp (continuous_const.sub continuous_id) |>.integrable_of_hasCompactSupport ((kernel_compact n ε).comp_homeomorph (Homeomorph.subLeft x))
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hu] with z hz
    exact mul_nonneg ((bump n ε).nonneg_normed _) hz.1
  · apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi ?_).trans ?_
    · filter_upwards [hu] with z hz
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hz.1,
        abs_of_nonneg (show 0 ≤ kernel n ε (x-z) from (bump n ε).nonneg_normed _)]
      exact mul_le_of_le_one_right ((bump n ε).nonneg_normed _) hz.2
    · rw [integral_sub_left_eq_self]
      exact (bump n ε).integral_normed.le

/-- The spatial derivative of a spacetime average is bounded by the average of the localized gradient norm. -/
lemma avg_gradient (ht : Test U χ) (hw : LocalEnergy U u g) (ε : ℝ) (x : Point n) :
    ‖dx (average ε (χ * u)) x‖ ≤
      average ε ((tsupport χ).indicator fun z => ‖cutGrad χ u g z‖) x := by
  let H := cutGrad χ u g
  have hm : MemLp H 2 (measureOn (tsupport χ)) :=
    (localL2 (cutoff_local ht.1 hw) ht.2.2 ht.2.1).2
  have hp : ContDiff ℝ ∞ (reflected ε x) :=
    (kernel_smooth n ε).comp (contDiff_const.sub contDiff_id)
  rw [average_restrict ht.2.1]
  have hn (z : Point n) : 0 ≤ reflected ε x z := (bump n ε).nonneg_normed _
  apply ContinuousLinearMap.opNorm_le_bound
  · exact integral_nonneg fun z => mul_nonneg (norm_nonneg _) (hn z)
  intro v
  have he := cutoff_ibp ht hw hp v
  simp_rw [reflected_deriv, mul_neg, integral_neg, neg_inj] at he
  change ‖fderiv ℝ (average ε (χ * u)) x (0,v)‖ ≤ _
  rw [average_fderiv (cutoff_mem ht hw),he,← integral_mul_const]
  apply norm_integral_le_of_norm_le
  · exact (hm.norm.integrable_mul (compact_L2 ht.2.1 hp.continuous)).mul_const _
  · filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs (reflected ε x z),abs_of_nonneg (hn _),mul_right_comm _ _ ‖v‖]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (hn _)

lemma avg_sq_limit (hu : MemLp u 2 volume) :
    Tendsto (fun ε => ∫ z, ‖average ε u z‖ ^ 2) (𝓝[>] 0) (𝓝 (∫ z, ‖u z‖ ^ 2)) := by
  have hm (ε : ℝ) (hε : 0 < ε) : MemLp (average ε u) 2 volume := by
    exact (P102.U2.ApproximateIdentities.lp_recovery (volume : Measure (Point n))
      (kernel n) (kernel_conditions n) 2 (by norm_num) (by norm_num) u hu).1 ε hε |>.2.ae_eq
      (Eventually.of_forall fun z => (average_apply ε u z).symm)
  let X := fun ε => if h : 0 < ε then (hm ε h).toLp _ else 0
  have hc : Tendsto X (𝓝[>] 0) (𝓝 (hu.toLp u)) := by
    rw [EMetric.tendsto_nhds]
    intro r hr
    filter_upwards [self_mem_nhdsWithin, (average_limit hu).eventually (gt_mem_nhds hr)] with ε hε he
    simp only [X,dite_eq_left (show 0 < ε from hε),Lp.edist_def]
    exact lt_of_eq_of_lt (eLpNorm_congr_ae ((hm ε hε).coeFn_toLp.sub hu.coeFn_toLp)) he
  have he {f : Scalar n} (hf : MemLp f 2 volume) :
      ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
    have H := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf.aestronglyMeasurable
    norm_num at H
    rw [Lp.norm_toLp,← ENNReal.toReal_pow,H,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
        (hf.aestronglyMeasurable.norm.pow 2)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  rw [← he hu]
  apply (hc.norm.pow 2).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa only [X,dite_eq_left (show 0 < ε from hε)] using he (hm ε hε)

lemma time_remainder (hc : Coefficients U l L D A B)
    (hu : ∀ᵐ z ∂measureOn U, u z ∈ Icc (0:ℝ) 1)
    (ht : Test U χ) (hr : ∀ z, χ z ∈ Icc (0:ℝ) 1)
    (hp : ContDiff ℝ ∞ ψ) (hp' : ∀ z, ψ z ∈ Icc (0:ℝ) 1)
    {M : ℝ} (hd : ∀ z, ‖fderiv ℝ χ z‖ ≤ M) :
    ∀ᵐ z ∂measureOn U,
      ‖u z * (χ z * fderiv ℝ ψ z (1,0)) - defectDensity A B g u (χ * ψ) z‖ ≤
        (L + M*L + D + M) * (1 + ‖g z‖ ^ 2 + ‖dx ψ z‖ ^ 2) := by
  have hL := hc.1.trans_le hc.2.1
  have hD := hc.2.2.1
  filter_upwards [hu,diffusion_bound hc,hc.2.2.2.2.2] with z hz ha hb
  have hM := (norm_nonneg _).trans (hd z)
  have hA := ((A z).le_opNorm (g z)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h1 : ‖fderiv ℝ ψ z (0,A z (g z))‖ ≤ ‖dx ψ z‖ * (L * ‖g z‖) :=
    ((dx ψ z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
  have h2 : ‖fderiv ℝ χ z (0,A z (g z))‖ ≤ M * (L * ‖g z‖) := by
    refine ((fderiv ℝ χ z).le_opNorm _).trans (mul_le_mul (hd z) ?_ (norm_nonneg _) hM)
    simpa [Prod.norm_def] using hA
  have h3 : ‖⟪B z,g z⟫_ℝ‖ ≤ D * ‖g z‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb.1 (norm_nonneg _))
  have h4 : ‖fderiv ℝ χ z (1,0)‖ ≤ M := by
    simpa [Prod.norm_def] using (((fderiv ℝ χ z).le_opNorm (1,0)).trans
      (mul_le_mul_of_nonneg_right (hd z) (norm_nonneg _)))
  have hmul {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ‖x*y‖ ≤ ‖y‖ := by
    rw [norm_mul,Real.norm_eq_abs x,abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  have he : u z * (χ z * fderiv ℝ ψ z (1,0)) - defectDensity A B g u (χ * ψ) z =
      χ z * fderiv ℝ ψ z (0,A z (g z)) + ψ z * fderiv ℝ χ z (0,A z (g z)) -
      χ z * (ψ z * ⟪B z,g z⟫_ℝ) - u z * (ψ z * fderiv ℝ χ z (1,0)) := by
    unfold defectDensity spatialTerm
    rw [fderiv_mul (ht.1.differentiable (by simp) z) (hp.differentiable (by simp) z)]
    simp only [Pi.mul_apply,add_apply,smul_apply,smul_eq_mul]; ring
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((hmul (hr z)).trans h1)
      ((hmul (hp' z)).trans h2))) ((hmul (hr z)).trans ((hmul (hp' z)).trans h3))))
    ((hmul hz).trans ((hmul (hp' z)).trans h4))).trans ?_)
  let Q := 1 + ‖g z‖^2 + ‖dx ψ z‖^2
  have hq : 1 ≤ Q := by unfold Q; nlinarith
  have hg : ‖g z‖ ≤ Q := by unfold Q; nlinarith [sq_nonneg (‖g z‖-1)]
  have hx : ‖dx ψ z‖ * ‖g z‖ ≤ Q := by unfold Q; nlinarith [sq_nonneg (‖g z‖-‖dx ψ z‖)]
  change _ ≤ _ * Q
  linarith only [mul_le_mul_of_nonneg_left hx hL.le,
    mul_le_mul_of_nonneg_left hg (mul_nonneg hM hL.le),mul_le_mul_of_nonneg_left hg hD,
    mul_le_mul_of_nonneg_left hq hM]

/-- Positivity bounds the defect on χψ by its value on χ. Only the spatial derivative of ψ enters the cost. -/
lemma time_bound (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w)
    (ht : Test (Q (3/2) c) χ) (hr : ∀ z, χ z ∈ Icc (0:ℝ) 1) :
    ∃ C P : ℝ, 0 ≤ P ∧ ∀ j (ψ : Scalar n), ContDiff ℝ ∞ ψ →
      (∀ z, ψ z ∈ Icc (0:ℝ) 1) →
      ‖∫ z, (χ * w j) z * fderiv ℝ ψ z (1,0)‖ ≤
        C + P * ∫ z, ‖dx ψ z‖ ^ 2 ∂measureOn (tsupport χ) := by
  let K := tsupport χ
  have hk : IsCompact K := ht.2.1
  have hs := ht.2.2
  let μ := measureOn K
  have hle : μ ≤ measureOn (Q (3/2) c) := Measure.restrict_mono hs le_rfl
  obtain ⟨M,hd⟩ := (ht.2.1.fderiv ℝ).exists_bound_of_continuous (ht.1.continuous_fderiv (by simp))
  obtain ⟨N,hN,hb⟩ := uniform_pairing h (gradient h) ht hr
  obtain ⟨R,_,hg⟩ := squareBound h hs hk
  let P := L + M*L + D + M
  have hP : 0 ≤ P := by
    have hL := (h 0).1.1.trans_le (h 0).1.2.1
    have hD := (h 0).1.2.2.1
    have hM := (norm_nonneg _).trans (hd 0)
    unfold P; positivity
  refine ⟨N.toReal + P * ((∫ _ : Point n, (1:ℝ) ∂μ) + R),P,hP,?_⟩
  intro j ψ hp hp'
  obtain ⟨hc,hw,hsub,hu⟩ := h j
  obtain ⟨Λ,hΛ⟩ := represents hc hw hsub
  have htest := product_test ht hp
  let F := defectDensity (a j) (b j) (G j) (w j) (χ * ψ)
  have hi : Integrable F μ := (density_integrable hc hw htest).mono_measure hle
  have he : (∫ z, F z ∂μ) = Λ (restrictTest htest) := by
    rw [hΛ,← density_integral]
    symm
    apply pair_restrict hs hk
    intro z hz
    by_contra hn
    have hne : z ∉ tsupport (χ * ψ) := fun hx => hn (tsupport_mul_subset_left hx)
    have hf : (χ * ψ) z = 0 := by_contra fun h => hne (subset_tsupport _ h)
    have hd' : fderiv ℝ (χ * ψ) z = 0 := by_contra fun h =>
      hne (tsupport_fderiv_subset ℝ (subset_tsupport _ h))
    exact hz (by simp only [defectDensity,spatialTerm,hf,hd']; simp)
  have hn : ‖∫ z, F z ∂μ‖ ≤ N.toReal := by
    have h0 : 0 ≤ restrictTest htest := fun z => mul_nonneg (hr z).1 (hp' z).1
    have h1 : restrictTest htest ≤ restrictTest ht := fun z =>
      mul_le_of_le_one_right (hr z).1 (hp' z).2
    rw [he,Real.norm_eq_abs,abs_of_nonneg (Λ.map_nonneg h0)]
    refine (Λ.monotone h1).trans ?_
    change Λ (restrictTest ht) ≤ _
    rw [hΛ]
    have he := ENNReal.toReal_mono hN.ne (hb j)
    rwa [ENNReal.toReal_ofReal (neg_nonneg.mpr (hsub _ ht (fun z => (hr z).1)))] at he
  let J := fun z => w j z * (χ z * fderiv ℝ ψ z (1,0))
  have hj : Integrable J μ := (localL2 hw hs hk).1.integrable_mul (compact_L2 hk
    (ht.1.continuous.mul ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hx : Continuous (dx ψ) := (hp.continuous_fderiv (by simp)).clm_comp continuous_const
  have hi1 := compact_int hk (continuous_const (y := (1:ℝ)))
  have hi2 := square_int (localL2 hw hs hk).2
  have hi3 := compact_int hk (hx.norm.pow 2)
  have hrem := norm_integral_le_of_norm_le (f := fun z => J z - F z)
    (((hi1.add hi2).add hi3).const_mul P)
    ((time_remainder (g := G j) hc hu ht hr hp hp' hd).filter_mono (ae_mono hle))
  simp only [Pi.add_apply] at hrem
  erw [integral_sub hj hi,integral_const_mul,integral_add (hi1.add hi2) hi3,
    integral_add hi1 hi2] at hrem
  rw [cut_pair ht]
  change ‖∫ z, J z ∂μ‖ ≤ _ + P * (∫ z, ‖dx ψ z‖^2 ∂μ)
  have ht1 := mul_le_mul_of_nonneg_left (hg j) hP
  have hh := norm_sub_norm_le (∫ z, J z ∂μ) (∫ z, F z ∂μ)
  unfold μ K at *
  simp only [Pi.pow_apply] at hrem
  linarith only [hh,hrem,hn,ht1]

lemma cutGrad_bound (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w)
    (ht : Test (Q (3/2) c) χ) (hr : ∀ z, χ z ∈ Icc (0:ℝ) 1) :
    ∃ C : ℝ, ∀ j, (∫ z, ‖cutGrad χ (w j) (G j) z‖^2 ∂measureOn (tsupport χ)) ≤ C := by
  obtain ⟨R,_,hg⟩ := squareBound h ht.2.2 ht.2.1
  let μ := measureOn (tsupport χ)
  have hle : μ ≤ measureOn (Q (3/2) c) := Measure.restrict_mono ht.2.2 le_rfl
  refine ⟨2 * (R + ∫ z, ‖spatialGrad χ z‖^2 ∂μ),fun j => ?_⟩
  have h1 := square_int (localL2 (h j).2.1 ht.2.2 ht.2.1).2
  have h2 : Integrable (fun z => ‖spatialGrad χ z‖^2) μ :=
    compact_int ht.2.1 ((spatialGrad_cont ht.1).norm.pow 2)
  refine (integral_mono_ae (square_int (localL2 (cutoff_local ht.1 (h j).2.1)
    ht.2.2 ht.2.1).2) ((h1.add h2).const_mul 2) ?_).trans ?_
  · filter_upwards [(h j).2.2.2.filter_mono (ae_mono hle)] with z hz
    have he : ‖χ z • G j z + w j z • spatialGrad χ z‖ ≤ ‖G j z‖ + ‖spatialGrad χ z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs (χ z),Real.norm_eq_abs (w j z),
        abs_of_nonneg (hr z).1,abs_of_nonneg hz.1]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hr z).2)
        (mul_le_of_le_one_left (norm_nonneg _) hz.2)
    refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖G j z‖ - ‖spatialGrad χ z‖)]
  · erw [integral_const_mul,integral_add h1 h2]
    exact mul_le_mul_of_nonneg_left (add_le_add (hg j) le_rfl) (by norm_num)

lemma cutoff_int (ht : Test U χ) (hw : LocalEnergy U u g) :
    Integrable (χ * u) volume := by
  have h1 : IntegrableOn (χ * u) (tsupport χ) volume := by
    let : IsFiniteMeasure (measureOn (tsupport χ)) :=
      ⟨by rw [measureOn,Measure.restrict_apply_univ]; exact ht.2.1.measure_lt_top⟩
    exact (localL2 (cutoff_local ht.1 hw) ht.2.2 ht.2.1).1.integrable (by norm_num)
  exact (integrableOn_iff_integrable_of_support_subset
    (fun _ hz => subset_tsupport χ (left_ne_zero_of_mul hz))).mp h1

lemma shifted_dx (hp : ContDiff ℝ ∞ ψ) (y z : Point n) :
    dx (fun x => ψ (x + y)) z = dx ψ (z+y) := by
  have ha : HasFDerivAt (fun x => ψ (x + y)) (fderiv ℝ ψ (z + y)) z :=
    ((hp.differentiable (by simp) _).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const y))
  unfold dx
  rw [ha.fderiv]

lemma dx_sq (hp : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    Integrable (fun z => ‖dx ψ z‖ ^ 2) volume := by
  have hx : Continuous (dx ψ) := (hp.continuous_fderiv (by simp)).clm_comp continuous_const
  apply (hx.norm.pow 2).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro z hz
  by_contra hn
  have hd : fderiv ℝ ψ z = 0 := by_contra fun h =>
    hn (tsupport_fderiv_subset ℝ (subset_tsupport _ h))
  exact hz (by simp [dx,hd])

/-- Combine the time estimate with spatial integration by parts for a general spacetime displacement. -/
lemma dir_bound (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w)
    (ht : Test (Q (3/2) c) χ) (hr : ∀ z, χ z ∈ Icc (0:ℝ) 1) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j (ψ : Scalar n), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ z, ψ z ∈ Icc (0:ℝ) 1) → (∫ z, ‖dx ψ z‖ ^ 2) ≤ R → ∀ d : Point n,
      ‖(∫ z, (χ * w j) z * ψ (z+d)) - (∫ z, (χ * w j) z * ψ z)‖ ≤ ‖d‖ * C := by
  obtain ⟨C,P,hP,hb⟩ := time_bound h ht hr
  obtain ⟨N,hN⟩ := cutGrad_bound h ht hr
  let μ := measureOn (tsupport χ)
  let V := ∫ _ : Point n, (1:ℝ) ∂μ
  refine ⟨|C + P*R| + |V+N|,by positivity,?_⟩
  intro j ψ hp hk hp' hx d
  have hw := (h j).2.1
  have hw' := cutoff_int ht hw
  obtain ⟨y,he⟩ := corr_mean hw' hp hk d
  rw [he]
  let φ : Scalar n := fun x => ψ (x+y)
  have hf : ContDiff ℝ ∞ φ := hp.comp (contDiff_id.add contDiff_const)
  have hfr : ∀ z, φ z ∈ Icc (0:ℝ) 1 := fun z => hp' _
  have hfk : HasCompactSupport φ := hk.comp_homeomorph (Homeomorph.addRight y)
  have hdx : (∫ z, ‖dx φ z‖ ^ 2 ∂μ) ≤ R := by
    refine (integral_mono_measure (show μ ≤ volume from Measure.restrict_le_self)
      (Eventually.of_forall fun z => sq_nonneg _) (dx_sq hf hfk)).trans ?_
    simp_rw [φ,shifted_dx hp]
    exact (integral_add_right_eq_self (fun z => ‖dx ψ z‖ ^ 2) y).le.trans hx
  have ht1 := (hb j φ hf hfr).trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hdx hP)).trans (le_abs_self _))
  have hi (v : Point n) : Integrable (fun z => (χ * w j) z * fderiv ℝ φ z v) volume := by
    have hd := (hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
    obtain ⟨M,hM⟩ := (hfk.fderiv_apply ℝ v).exists_bound_of_continuous hd
    simp only [mul_comm ((χ * w j) _)]
    exact hw'.bdd_mul hd.aestronglyMeasurable (Eventually.of_forall hM)
  have hs1 : ‖∫ z, (χ * w j) z * fderiv ℝ φ z (0,d.2)‖ ≤ ‖d.2‖ * |V+N| := by
    rw [cutoff_ibp ht hw hf,norm_neg]
    let H := cutGrad χ (w j) (G j)
    have h1 : Integrable (fun _ : Point n => (1:ℝ)) μ := compact_int ht.2.1 continuous_const
    have h2 : Integrable (fun z => ‖H z‖ ^ 2) μ :=
      square_int (localL2 (cutoff_local ht.1 hw) ht.2.2 ht.2.1).2
    refine (norm_integral_le_of_norm_le ((h1.add h2).const_mul ‖d.2‖) ?_).trans ?_
    · filter_upwards with z
      rw [norm_mul,Real.norm_eq_abs (φ z),abs_of_nonneg (hfr z).1]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hfr z).2).trans
        ((norm_inner_le_norm _ _).trans ?_)
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      change ‖H z‖ ≤ 1 + ‖H z‖^2
      nlinarith [sq_nonneg (‖H z‖-1)]
    · erw [integral_const_mul,integral_add h1 h2]
      exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl (hN j)).trans (le_abs_self _))
        (norm_nonneg _)
  have hsplit (z : Point n) : (χ * w j) z * fderiv ℝ φ z d =
      d.1 * ((χ * w j) z * fderiv ℝ φ z (1,0)) + (χ * w j) z * fderiv ℝ φ z (0,d.2) := by
    have hd : d = d.1 • ((1,0) : Point n) + (0,d.2) := by simp [Prod.smul_mk]
    conv => lhs; rw [hd,map_add,map_smul,smul_eq_mul]
    ring
  change ‖∫ z, (χ * w j) z * fderiv ℝ φ z d‖ ≤ _
  simp_rw [hsplit]
  rw [integral_add ((hi (1,0)).const_mul _) (hi (0,d.2)), integral_const_mul,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hs1.trans
    (mul_le_mul_of_nonneg_right (norm_snd_le d) (abs_nonneg _))))
  rw [norm_mul]
  exact mul_le_mul (norm_fst_le d) ht1 (norm_nonneg _) (norm_nonneg _)

open P102.U2.ApproximateIdentities

lemma corr_limit (hu : MemLp u 2 volume) (d : Point n) :
    Tendsto (fun ε => ∫ z, u z * average ε u (z+d)) (𝓝[>] 0)
      (𝓝 ⟪translate volume d (hu.toLp u),hu.toLp u⟫_ℝ) := by
  have hm (ε : ℝ) (hε : 0 < ε) : MemLp (average ε u) 2 volume := by
    exact (lp_recovery (volume : Measure (Point n))
      (kernel n) (kernel_conditions n) 2 (by norm_num) (by norm_num) u hu).1 ε hε |>.2.ae_eq
      (Eventually.of_forall fun z => (average_apply ε u z).symm)
  let X := fun ε => if h : 0 < ε then (hm ε h).toLp _ else 0
  have hc : Tendsto X (𝓝[>] 0) (𝓝 (hu.toLp u)) := by
    rw [EMetric.tendsto_nhds]
    intro r hr
    filter_upwards [self_mem_nhdsWithin, (average_limit hu).eventually (gt_mem_nhds hr)] with ε hε he
    simp only [X,dite_eq_left (show 0 < ε from hε),Lp.edist_def]
    exact lt_of_eq_of_lt (eLpNorm_congr_ae ((hm ε hε).coeFn_toLp.sub hu.coeFn_toLp)) he
  apply (tendsto_const_nhds.inner (𝕜 := ℝ) hc).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [L2.inner_def, X,dite_eq_left (show 0 < ε from hε)]
  rw [← integral_sub_right_eq_self (fun z => u z * average ε u (z+d)) d]
  apply integral_congr_ae
  have hh := (translate_ae volume d (hu.toLp u)).trans
    ((measurePreserving_sub_right volume d).quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp)
  filter_upwards [hh,(hm ε hε).coeFn_toLp] with z hz hz'
  simp only [hz,hz',Function.comp_apply,sub_add_cancel,Real.inner_apply,mul_comm]

/-- Test the correlation estimate with smooth averages of the localized function itself. At zero scale the correlation loss is half the squared L² translation distance. -/
lemma cutoff_shifts (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w)
    (ht : Test (Q (3/2) c) χ) (hr : ∀ z, χ z ∈ Icc (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j (d : Point n),
      let X := (cutoff_mem ht (h j).2.1).toLp (χ * w j)
      ‖translate volume d X - X‖ ^ 2 ≤ ‖d‖ * C := by
  obtain ⟨N,hN⟩ := cutGrad_bound h ht hr
  obtain ⟨C,hC,hb⟩ := dir_bound h ht hr (N+1)
  refine ⟨2*C,by positivity,fun j d => ?_⟩
  let u := χ * w j
  let H := cutGrad χ (w j) (G j)
  let K := tsupport χ
  let V := K.indicator (fun z => ‖H z‖)
  have hk : IsCompact K := ht.2.1
  have hw := (h j).2.1
  have hm : MemLp u 2 volume := cutoff_mem ht hw
  have hv : MemLp V 2 volume := (memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).mpr
    (localL2 (cutoff_local ht.1 hw) ht.2.2 hk).2.norm
  have he : (∫ z, ‖V z‖^2) ≤ N := by
    have heq : (fun z => ‖V z‖^2) = K.indicator (fun z => ‖H z‖^2) := by
      ext z
      by_cases hz : z ∈ K <;> simp [V,hz]
    rw [heq,integral_indicator hk.measurableSet]
    exact hN j
  have hev := (avg_sq_limit hv).eventually (gt_mem_nhds
    (show (∫ z, ‖V z‖^2) < N+1 by linarith))
  have hh := corr_limit hm 0
  simp only [add_zero,translate_zero,real_inner_self_eq_norm_sq] at hh
  have hlim := ((corr_limit hm d).sub hh).norm
  have hcorr : ‖⟪translate volume d (hm.toLp u),hm.toLp u⟫_ℝ - ‖hm.toLp u‖^2‖ ≤ ‖d‖*C := by
    apply le_of_tendsto hlim
    filter_upwards [hev] with ε hε
    have ha := average_smooth hm ε
    have hac : HasCompactSupport (average ε u) :=
      HasCompactSupport.convolution _ ht.2.1.mul_right (kernel_compact n ε)
    have hvac : HasCompactSupport (average ε V) := HasCompactSupport.convolution _
      (HasCompactSupport.of_support_subset_isCompact hk support_indicator_subset)
      (kernel_compact n ε)
    apply hb j _ ha hac (avg_range (cutoff_range ht hr (h j).2.2.2) ε) _ d
    refine (integral_mono (dx_sq ha hac)
      (square_int ((average_smooth hv ε).continuous.memLp_of_hasCompactSupport hvac)) ?_).trans hε.le
    intro x
    exact pow_le_pow_left₀ (norm_nonneg _) ((avg_gradient ht hw ε x).trans (le_abs_self _)) 2
  change ‖translate volume d (hm.toLp u) - hm.toLp u‖ ^ 2 ≤ _
  rw [norm_sub_sq_real,norm_translate]
  rw [Real.norm_eq_abs] at hcorr
  linarith [(abs_le.mp hcorr).1]

lemma shift_modulus (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w)
    (ht : Test (Q (3/2) c) χ) (hr : ∀ z, χ z ∈ Icc (0:ℝ) 1) :
    ∀ r : ℝ, 0 < r → ∃ δ > 0, ∀ d : Point n, ‖d‖ < δ → ∀ j,
      let X := (cutoff_mem ht (h j).2.1).toLp (χ * w j)
      ‖translate volume d X - X‖ ≤ r := by
  obtain ⟨C,hC,hb⟩ := cutoff_shifts h ht hr
  intro r hr
  refine ⟨r^2 / (C+1),by positivity,fun d hd j => ?_⟩
  have hh := hb j d
  have he := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hd
  dsimp only at hh ⊢
  exact le_of_sq_le_sq (by nlinarith [norm_nonneg d]) hr.le

lemma smallShifts (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w) :
    SmallShifts (Q (3/2) c) w := by
  intro K hs hk
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_cthickening_subset_open (isOpen_Ioo.prod Metric.isOpen_ball) hs
  obtain ⟨χ,ht,hr,hone⟩ := plateau hsub hk.cthickening
  have h2 : Tendsto (fun d : Point n => ⨆ j,
      eLpNorm (fun z => w j (z+d) - w j z) 2 (measureOn K)) (𝓝 0) (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨r,hr',hre⟩ := exists_between hε
    have hrf := hre.trans_le le_top
    obtain ⟨η,hη,hη'⟩ := shift_modulus h ht hr r.toReal (ENNReal.toReal_pos hr'.ne' hrf.ne)
    filter_upwards [Metric.ball_mem_nhds (0 : Point n) hδ,Metric.ball_mem_nhds (0 : Point n) hη]
      with d hd hd'
    simp only [Metric.mem_ball,dist_zero_right] at hd hd'
    apply iSup_le
    intro j
    let X := (cutoff_mem ht (h j).2.1).toLp (χ * w j)
    have hb : edist (translate volume (-d) X) X ≤ ε := by
      rw [edist_dist,dist_eq_norm]
      refine (ENNReal.ofReal_le_ofReal (hη' (-d) (by simpa using hd') j)).trans ?_
      rw [ENNReal.ofReal_toReal hrf.ne]
      exact hre.le
    rw [Lp.edist_def] at hb
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      ((eLpNorm_mono_measure _ (show measureOn K ≤ volume from Measure.restrict_le_self)).trans hb)
    have hx : X =ᵐ[volume] χ * w j := MemLp.coeFn_toLp _
    have ht' := (translate_ae volume (-d) X).trans
      ((measurePreserving_sub_right volume (-d)).quasiMeasurePreserving.ae_eq_comp hx)
    filter_upwards [ae_restrict_mem hk.measurableSet,ae_restrict_of_ae ht',ae_restrict_of_ae hx]
      with z hz hz' he
    have hball := Metric.closedBall_subset_cthickening hz δ
    have h1 := (hone z (hball (Metric.mem_closedBall_self hδ.le))).eq_of_nhds
    have h2 := (hone (z+d) (hball (by simpa [Metric.mem_closedBall] using hd.le))).eq_of_nhds
    simp only [Pi.sub_apply,hz',he,Function.comp_apply,sub_neg_eq_add,Pi.mul_apply,h1,h2,one_mul]
  let m := (measureOn K) univ
  have hm : m < ⊤ := by
    unfold m; rw [measureOn,Measure.restrict_apply_univ]
    exact hk.measure_lt_top
  let p := (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal)
  have hp : 0 < p := by norm_num [p]
  have hfin := (ENNReal.rpow_lt_top_of_nonneg hp.le hm.ne).ne
  have htend := ENNReal.Tendsto.mul_const h2 (Or.inr hfin)
  rw [zero_mul] at htend
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [h2.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ⊤ by simp))] with d hd
  refine iSup_le fun j => ?_
  have hmem : MemLp (fun z => w j (z+d) - w j z) 2 (measureOn K) :=
    lt_of_le_of_lt (le_iSup (fun i => eLpNorm (fun z => w i (z+d) - w i z) 2 (measureOn K)) j) hd
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    hmem.aestronglyMeasurable).trans (mul_le_mul_left (le_iSup (fun i => eLpNorm (fun z => w i (z+d) - w i z) 2 (measureOn K)) j) _)


/-- Integrate the translation bound against a probability kernel supported in the ball of radius ε. -/
lemma smoothing_error (hu : MemLp u 2 volume) {r ε : ℝ} (he : 0 < ε)
    (hs : ∀ d : Point n, ‖d‖ < ε →
      ‖translate volume d (hu.toLp u) - hu.toLp u‖ ≤ r) :
    eLpNorm (average ε u - u) 2 volume ≤ ENNReal.ofReal r := by
  let X := hu.toLp u
  let k := kernel n ε
  have hi : Integrable k volume := (kernel_conditions n).1 ε he
  have hk : (∫ z, k z) = 1 := (kernel_conditions n).2.1 ε he
  let Y := ∫ d, k d • translate volume d X
  have hb : ‖Y-X‖ ≤ r := by
    have hy : Y-X = ∫ d, k d • (translate volume d X - X) := by
      simp_rw [smul_sub]
      rw [integral_sub (integrable_weighted_translate volume (by simp) X hi)
        (hi.smul_const X), integral_smul_const,hk,one_smul]
    rw [hy]
    refine (norm_integral_le_of_norm_le (hi.mul_const r) ?_).trans ?_
    · filter_upwards with d
      by_cases hd : k d = 0
      · simp [hd]
      have hm : d ∈ Function.support (kernel n ε) := hd
      rw [kernel_support he,Metric.mem_ball,dist_zero_right] at hm
      have hn : 0 ≤ k d := (bump n ε).nonneg_normed _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hs d hm) hn
    · rw [integral_mul_const,hk,one_mul]
  have hY : Y =ᵐ[volume] average ε u := by
    unfold Y
    rw [integral_translate_eq_convolution volume (by simp) X hi]
    have heq : P102.U2.Young.integralConvolution volume k X =
        P102.U2.Young.integralConvolution volume k u :=
      P102.U2.Young.integralConvolution_congr volume ae_eq_rfl hu.coeFn_toLp
    refine (MemLp.coeFn_toLp _).trans ?_
    rw [heq]
    exact Eventually.of_forall fun z => (average_apply ε u z).symm
  rw [← eLpNorm_congr_ae (hY.sub hu.coeFn_toLp), ← Lp.edist_def,edist_dist,dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal hb

lemma uniform_smoothing (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w)
    (ht : Test (Q (3/2) c) χ) (hr : ∀ z, χ z ∈ Icc (0:ℝ) 1)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] (0:ℝ), ∀ j,
      eLpNorm (average ε (χ * w j) - χ * w j) 2 volume ≤ η := by
  obtain ⟨r,hr',hre⟩ := exists_between hη
  have hrf := hre.trans_le le_top
  obtain ⟨δ,hδ,hb⟩ := shift_modulus h ht hr r.toReal (ENNReal.toReal_pos hr'.ne' hrf.ne)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ε he he' j
  apply (smoothing_error (cutoff_mem ht (h j).2.1) he
    (fun d hd => hb d (lt_trans hd he') j)).trans
  rw [ENNReal.ofReal_toReal hrf.ne]
  exact hre.le

lemma bounded_dct (hk : IsCompact K) (hw : ∀ j, Continuous (w j)) (hu : Continuous u)
    (hb : ∀ j z, w j z ∈ Icc (0:ℝ) 1)
    (ht : ∀ z, Tendsto (fun j => w j z) atTop (𝓝 (u z))) :
    Tendsto (fun j => eLpNorm (w j - u) 2 (measureOn K)) atTop (𝓝 0) := by
  have h0 (z) := isClosed_Icc.mem_of_tendsto (ht z) (Eventually.of_forall fun j => hb j z)
  have hm (j) : AEStronglyMeasurable (w j - u) (measureOn K) :=
    ((hw j).sub hu).aestronglyMeasurable
  have hd : Tendsto (fun j => ∫⁻ z, ‖(w j - u) z‖ₑ ^ 2 ∂measureOn K) atTop (𝓝 0) := by
    have hf : (∫⁻ _ : Point n, (1 : ℝ≥0∞) ∂measureOn K) ≠ ⊤ := by
      rw [lintegral_const,one_mul,measureOn,Measure.restrict_apply_univ]
      exact hk.measure_lt_top.ne
    have hlim : ∀ᵐ z ∂measureOn K,
        Tendsto (fun j => ‖(w j - u) z‖ₑ ^ 2) atTop (𝓝 0) := by
      filter_upwards with z
      simpa using ENNReal.Tendsto.pow (n := 2) ((ht z).sub_const (u z)).enorm
    have hb' (j) : ∀ᵐ z ∂measureOn K, ‖(w j - u) z‖ₑ ^ 2 ≤ 1 := by
      filter_upwards with z
      have hh : ‖w j z - u z‖ ≤ 1 := by
        rw [Real.norm_eq_abs,abs_le]
        exact ⟨by linarith [(hb j z).1,(h0 z).2],by linarith [(hb j z).2,(h0 z).1]⟩
      have he : ‖(w j-u) z‖ₑ ≤ 1 := by
        rw [← ofReal_norm]; exact (ENNReal.ofReal_le_ofReal hh).trans (by simp)
      simpa using pow_le_pow_left₀ bot_le he 2
    simpa using tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0)
      (fun _ => 1) (fun j => (hm j).enorm.pow_const 2) hb' hf hlim
  have he (j) := eLpNorm_nnreal_pow_eq_lintegral (p := (2:ℝ≥0)) (by norm_num) (hm j)
  norm_num at he
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hd (ε^2) (by positivity)] with j hj
  have hh : eLpNorm (w j-u) 2 (measureOn K) ^ 2 ≤ ε^2 := (he j).le.trans hj
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_natCast] at hh
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < (2:ℕ))).mp hh

lemma weakValues (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w) :
    ∃ (σ : ℕ → ℕ) (v : Scalar n), StrictMono σ ∧ MemLp v 2 (measureOn (Q (3/2) c)) ∧
      ∀ f : Scalar n, MemLp f 2 (measureOn (Q (3/2) c)) →
        Tendsto (fun j => ∫ z, w (σ j) z * f z ∂measureOn (Q (3/2) c)) atTop
          (𝓝 (∫ z, v z * f z ∂measureOn (Q (3/2) c))) := by
  let μ := measureOn (Q (3/2) c)
  have hs : Q (3/2) c ⊆ Icc (c.1 - (3/2)^2) c.1 ×ˢ Metric.closedBall c.2 (3/2) :=
    prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  let : IsFiniteMeasure μ := ⟨by
    unfold μ measureOn
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hs) (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := by
    unfold μ measureOn
    infer_instance
  have hc : MemLp (fun _ : Point n => (1:ℝ)) 2 μ := memLp_const _
  have hb (j) : ∀ᵐ z ∂μ, ‖w j z‖ ≤ 1 := by
    filter_upwards [(h j).2.2.2] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg hz.1]; exact hz.2
  have hm (j) := hc.mono' (h j).2.1.1 (hb j)
  let X := fun j => (hm j).toLp (w j)
  have hX (j) : ‖X j‖ ≤ ‖hc.toLp _‖ := by
    unfold X
    rw [Lp.norm_toLp,Lp.norm_toLp]
    apply ENNReal.toReal_mono hc.ne
    exact eLpNorm_mono_ae_real (h j).2.1.1 (hb j)
  obtain ⟨σ,Y,hσ,hlim⟩ := weakHilbert (fun _ => Lp ℝ 2 μ) (fun _ => X)
    (fun _ => ‖hc.toLp _‖) (fun _ => hX)
  refine ⟨σ,Y 0,hσ,Lp.memLp (Y 0),fun f hf => ?_⟩
  have ht := hlim 0 (hf.toLp f)
  simp only [L2.inner_def,Real.inner_apply] at ht
  have he (j) : (∫ z, hf.toLp f z * X (σ j) z ∂μ) = ∫ z, w (σ j) z * f z ∂μ := by
    apply integral_congr_ae
    filter_upwards [(hm (σ j)).coeFn_toLp,hf.coeFn_toLp] with z hz hz'
    rw [show X (σ j) z = w (σ j) z from hz,hz',mul_comm]
  have he' : (∫ z, hf.toLp f z * Y 0 z ∂μ) = ∫ z, Y 0 z * f z ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz,mul_comm]
  simp only [mul_comm _ (hf.toLp f _)] at ht
  simp_rw [he,he'] at ht
  exact ht

lemma mul_mem (ht : Test U χ) (hr : ∀ z, χ z ∈ Icc (0:ℝ) 1)
    (hu : MemLp u 2 (measureOn U)) : MemLp (χ * u) 2 volume := by
  have hm : MemLp (χ * u) 2 (measureOn U) := by
    apply hu.mono (ht.1.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (χ z),abs_of_nonneg (hr z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr z).2
  have he' : χ * u = (tsupport χ).indicator (χ * u) := by
    symm
    exact indicator_eq_self.mpr (fun z hz => subset_tsupport χ (left_ne_zero_of_mul hz))
  rw [he',memLp_indicator_iff_restrict ht.2.1.measurableSet.nullMeasurableSet]
  exact hm.mono_measure (Measure.restrict_mono ht.2.2 le_rfl)

lemma weak_average (ht : Test U χ)
    (hw : ∀ f : Scalar n, MemLp f 2 (measureOn U) →
        Tendsto (fun j => ∫ z, w j z * f z ∂measureOn U) atTop
          (𝓝 (∫ z, u z * f z ∂measureOn U))) (ε : ℝ) (x : Point n) :
    Tendsto (fun j => average ε (χ * w j) x) atTop (𝓝 (average ε (χ * u) x)) := by
  let f : Scalar n := fun z => χ z * kernel n ε (x-z)
  have hf : Continuous f := ht.1.continuous.mul
    ((kernel_smooth n ε).continuous.comp (continuous_const.sub continuous_id))
  have hk : HasCompactSupport f := ht.2.1.mul_right
  have he (v : Scalar n) : average ε (χ * v) x = ∫ z, v z * f z ∂measureOn U := by
    rw [average_apply,measureOn,setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      filter_upwards with z
      simp only [Pi.mul_apply,f]; ring
    · intro z hz
      have he : χ z = 0 := by_contra fun h => hz (ht.2.2 (subset_tsupport χ h))
      simp [f,he]
  simp_rw [he]
  apply hw f
  unfold measureOn
  exact hf.memLp_of_hasCompactSupport hk

lemma tri2 (f g k : Scalar n) (μ : Measure (Point n)) :
    eLpNorm (f-k) 2 μ ≤ eLpNorm (f-g) 2 μ + eLpNorm (g-k) 2 μ := by
  conv => lhs; rw [show f-k = (f-g) - (k-g) by abel]
  exact (eLpNorm_sub_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (by rw [eLpNorm_sub_comm k g])

/-- At a fixed scale weak convergence gives convergence of averages pointwise. Uniform approximation then gives strong convergence on compact subsets. -/
lemma local_strong (h : BoundedSubsolutions (Q (3/2) c) l L D a b G w)
    (hu : MemLp u 2 (measureOn (Q (3/2) c)))
    (hw : ∀ f : Scalar n, MemLp f 2 (measureOn (Q (3/2) c)) →
        Tendsto (fun j => ∫ z, w j z * f z ∂measureOn (Q (3/2) c)) atTop
          (𝓝 (∫ z, u z * f z ∂measureOn (Q (3/2) c))))
    (hs : K ⊆ Q (3/2) c) (hk : IsCompact K) :
    Tendsto (fun j => eLpNorm (w j - u) 2 (measureOn K)) atTop (𝓝 0) := by
  obtain ⟨χ,ht,hr,hone⟩ := plateau hs hk
  have hv := mul_mem ht hr hu
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  have h1 := ENNReal.half_pos hη.ne'
  have h2 := ENNReal.half_pos h1.ne'
  obtain ⟨ε,hε,hvε⟩ := ((uniform_smoothing h ht hr h1).and
    (ENNReal.tendsto_nhds_zero.mp (average_limit hv) _ h2)).exists
  let f := fun j => TruncationEnergy.average ε (χ * w j)
  let v := TruncationEnergy.average ε (χ * u)
  have hlim := bounded_dct (w := f) (u := v) hk
    (fun j => (average_smooth (cutoff_mem ht (h j).2.1) ε).continuous)
    (average_smooth hv ε).continuous
    (fun j => avg_range (cutoff_range ht hr (h j).2.2.2) ε)
    (weak_average ht hw ε)
  have hle : measureOn K ≤ volume := Measure.restrict_le_self
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hlim _ h2] with j hj
  have he : w j - u =ᵐ[measureOn K] χ * w j - χ * u := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    simp [(hone z hz).eq_of_nhds]
  rw [eLpNorm_congr_ae he]
  refine (tri2 _ (f j) _ _).trans ?_
  have hfirst : eLpNorm (χ * w j - f j) 2 (measureOn K) ≤ η/2 := by
    rw [eLpNorm_sub_comm]
    exact (eLpNorm_mono_measure _ hle).trans (hε j)
  have hlast : eLpNorm (v - χ * u) 2 (measureOn K) ≤ η/2/2 :=
    (eLpNorm_mono_measure _ hle).trans hvε
  exact (add_le_add hfirst ((tri2 _ v _ _).trans (add_le_add hj hlast))).trans
    (by rw [ENNReal.add_halves,ENNReal.add_halves])

lemma inMeasure_of_local (ho : IsOpen U) (hf : volume U ≠ ⊤)
    (hw : ∀ K ⊆ U, IsCompact K → TendstoInMeasure (measureOn K) w atTop u) :
    TendstoInMeasure (measureOn U) w atTop u := by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  have hη' := ENNReal.half_pos hη.ne'
  obtain ⟨K,hs,hk,hrest⟩ := ho.measurableSet.exists_isCompact_sdiff_lt hf hη'.ne'
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hw K hs hk ε hε) _ hη'] with j hj
  let S := {z | ε ≤ edist (w j z) (u z)}
  change volume.restrict U S ≤ η
  change volume.restrict K S ≤ η / 2 at hj
  rw [Measure.restrict_apply' hk.measurableSet] at hj
  rw [Measure.restrict_apply' ho.measurableSet]
  have hs' : S ∩ U ⊆ (S ∩ K) ∪ (U \ K) := by grind
  exact (measure_mono hs').trans ((measure_union_le _ _).trans
    ((add_le_add hj hrest.le).trans (ENNReal.add_halves η).le))

theorem compactness : Specs.IndexGeometry.GEO12.CylinderCompact.compactness := by
  intro n c l L D a b G w h
  refine ⟨defects h,smallShifts h,?_⟩
  obtain ⟨σ,u,hσ,hu,hw⟩ := weakValues h
  have h' : BoundedSubsolutions (Q (3/2) c) l L D (a ∘ σ) (b ∘ σ) (G ∘ σ) (w ∘ σ) :=
    fun j => h (σ j)
  have hs : Q (3/2) c ⊆ Icc (c.1 - (3/2)^2) c.1 ×ˢ Metric.closedBall c.2 (3/2) :=
    prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  have hf : volume (Q (3/2) c) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hs)
      (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top).ne
  have hm : TendstoInMeasure (measureOn (Q (3/2) c)) (w ∘ σ) atTop u :=
    inMeasure_of_local (isOpen_Ioo.prod Metric.isOpen_ball) hf
      (fun K hK hk => tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
        (local_strong h' hu hw hK hk))
  obtain ⟨τ,hτ,hlim⟩ := hm.exists_seq_tendsto_ae
  exact localLimit_of_ae h (σ ∘ τ) (hσ.comp hτ) u hlim

end IndexGeometry.GEO12.CylinderCompact
