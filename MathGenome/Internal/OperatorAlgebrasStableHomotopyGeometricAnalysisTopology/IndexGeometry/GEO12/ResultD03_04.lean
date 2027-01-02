import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD03_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeAttain
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeRegular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Conformal

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12
open Conformal Geometry YamabeAttain TensorCalculus Transport.Native
local instance d03_04MeasurableSpace (M : Manifold) : MeasurableSpace M := borel M
local instance d03_04BorelSpace (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {g : RiemannianMetric M} {μ : Measure M}
  {u v : M → ℝ} {G : TangentField M}
namespace Yamabe

lemma smoothH1 (hc : Closed M) (hm : Volume g μ) (hv : ScalarOn M Set.univ v) :
    H1 g μ v (gradient g v) := by
  let := hc.1
  let := finite_volume hm
  have hi {f : M → ℝ} (hf : ScalarOn M Set.univ f) : Integrable f μ :=
    (smooth_cont hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg := grad_smooth g hv
  refine ⟨(smooth_cont hv).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    hi (g.smooth _ isOpen_univ _ _ hg hg), fun X hX => ?_⟩
  have hp := hi (g.smooth _ isOpen_univ _ _ hg hX)
  refine ⟨hp, eq_neg_of_add_eq_zero_left ?_⟩
  erw [← integral_add hp (hi (hv.mul (div_smooth g hX)))]
  have hz := ((h1_one hc hm).2.2 _ (hv.smul_section hX)).2
  simp only [Pi.zero_apply,map_zero,LinearMap.zero_apply,integral_zero,Pi.one_apply,
    one_mul,zero_eq_neg] at hz
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hz
  rw [div_mul g (diff_scalar_on isOpen_univ (Set.mem_univ x) hv)
    (diff_of_smooth isOpen_univ (Set.mem_univ x) hX),g.symm,grad_pair]
  all_goals rfl

open YamabeChartEquation

lemma pairing (hc : Closed M) (hm : Volume g μ) (hu : H1 g μ u G)
    (he : u =ᵐ[μ] v) (hv : ScalarOn M Set.univ v) (φ : M → ℝ)
    (hf : ScalarOn M Set.univ φ) :
    (∫ x, g.g x (G x) (gradient g φ x) ∂μ) =
      -(∫ x, laplacian g v x * φ x ∂μ) := by
  have h := grad_smooth g hf
  rw [(hu.2.2 _ h).2]
  have H := ((smoothH1 hc hm hv).2.2 _ h).2
  have K := ((smoothH1 hc hm hf).2.2 _ (grad_smooth g hv)).2
  calc
    _ = -(∫ x, v x * divergence g (gradient g φ) x ∂μ) := by
      congr 1
      exact integral_congr_ae (he.mul EventuallyEq.rfl)
    _ = _ := by
      rw [← H]
      simpa only [laplacian,g.symm _ (gradient g φ _),mul_comm (φ _)] using K

/- Test the weak equation with the smooth residual. Its squared integral vanishes,
   and the volume measure is positive on every nonempty open set. -/
lemma pointwise (hc : Closed M) (hm : Volume g μ) (hu : H1 g μ u G)
    (he : u =ᵐ[μ] v) (hv : ScalarOn M Set.univ v) (hp : ∀ x, 0 < v x)
    {Y : ℝ} (hw : WeakEuler g μ Y u G) :
    ∀ x, -a M.dim * laplacian g v x + scalar g x * v x =
      Y * v x ^ (p M.dim - 1) := by
  let := hc.1
  let := finite_volume hm
  have : μ.IsOpenPosMeasure := by
    obtain ⟨D,_,ν,rfl⟩ := hm
    exact YamabeRegular.density_open_pos ν hc
  let f := fun x => -a M.dim * laplacian g v x + scalar g x * v x -
    Y * v x ^ (p M.dim - 1)
  have hl : ScalarOn M Set.univ (laplacian g v) := div_smooth g (grad_smooth g hv)
  have hf : ScalarOn M Set.univ f :=
    ((contMDiffOn_const.mul hl).add ((scalar_smooth g).mul hv)).sub
      (contMDiffOn_const.mul (pow_smooth hv hp _))
  obtain ⟨hi,hj,hk,eq⟩ := hw _ _ (smoothH1 hc hm hf)
  rw [integral_add (hi.const_mul _) hj,integral_const_mul,pairing hc hm hu he hv f hf] at eq
  have h0 : (∫ x, f x * f x ∂μ) = 0 := by
    calc
      _ = ∫ x, (-a M.dim * (laplacian g v x * f x) + scalar g x * u x * f x) -
          Y * (u x ^ (p M.dim - 1) * f x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [he] with x hx
        rw [hx]
        unfold f
        ring
      _ = 0 := by
        have hh : Integrable (fun x => laplacian g v x * f x) μ := compact_integrable (hl.mul hf)
        erw [integral_sub ((hh.const_mul _).add hj) (hk.const_mul _),
          integral_add (hh.const_mul _) hj,integral_const_mul,integral_const_mul]
        linarith
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f x))
    (show Integrable (fun x => f x * f x) μ from compact_integrable (hf.mul hf))).mp h0
  intro x
  have h := congrFun (Measure.eq_of_ae_eq hz ((smooth_cont hf).mul (smooth_cont hf))
    continuous_zero) x
  exact sub_eq_zero.mp (mul_self_eq_zero.mp h)

lemma smoothQuotient (hc : Closed M) (hm : Volume g μ) (hu : H1 g μ u G)
    (he : u =ᵐ[μ] v) (hv : ScalarOn M Set.univ v) (hp : ∀ x, 0 < v x)
    (h1 : (∫ x, |v x| ^ p M.dim ∂μ) = 1)
    {Y : ℝ} (hw : WeakEuler g μ Y u G) :
    quotient g μ v (gradient g v) = Y := by
  let := hc.1
  let := finite_volume hm
  have H := smoothH1 hc hm hv
  obtain ⟨hi,hj,_,eq⟩ := hw _ _ H
  have hr : (∫ x, u x ^ (p M.dim - 1) * v x ∂μ) = 1 := by
    refine Eq.trans (integral_congr_ae ?_) h1
    filter_upwards [he] with x hx
    rw [hx,abs_of_pos (hp x),← Real.rpow_add_one (hp x).ne',sub_add_cancel]
  rw [hr,mul_one,integral_add (hi.const_mul _) hj,integral_const_mul,
    pairing hc hm hu he hv v hv] at eq
  have hs := scalar_integrable (smooth_cont (scalar_smooth g)) H.1
  unfold quotient
  rw [h1,Real.one_rpow,div_one,integral_add (H.2.1.const_mul _) hs,integral_const_mul,
    pairing hc hm H EventuallyEq.rfl hv v hv,← eq]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx,sq,mul_assoc]

def GraphDensity : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M → 3 ≤ M.dim →
    ∀ (g : RiemannianMetric M) (D : PositiveDensity M), D.value = volumeDensity g →
    ∀ (ν : Sobolev.DensityMeasure D) u G, H1 g ν.μ u G →
      YamabeRegular.HasH1Gradient g ν u G

theorem of_density (hdens : GraphDensity) : Specs.IndexGeometry.GEO12.resultD03_04 := by
  intro M hc hconn hn g μ hm hy
  obtain ⟨u,G,hu,hp,h1,hmin,hq,hw⟩ := attain M hc hconn hn g μ hm hy
  have hne : ¬ u =ᵐ[μ] 0 := by
    intro hz
    have h : (∫ x, |u x| ^ p M.dim ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      simp [hx,Real.zero_rpow (show p M.dim ≠ 0 by linarith [critical_gt_two hn])]
    exact zero_ne_one (h.symm.trans h1)
  obtain ⟨D,hD,ν,rfl⟩ := hm
  have hm : Volume g ν.μ := ⟨D,hD,ν,rfl⟩
  have hs : YamabeRegular.WeakSolution g ν (yamabe g ν.μ) u := by
    refine ⟨G,hdens M hc hconn hn g D hD ν u G hu,fun φ hφ => ?_⟩
    have hex : YamabeRegular.exponent M.dim = p M.dim - 1 := by
      have hn' : (3 : ℝ) ≤ M.dim := by exact_mod_cast hn
      have hn2 : (M.dim : ℝ) - 2 ≠ 0 := by linarith
      unfold YamabeRegular.exponent p
      field_simp
      ring
    erw [(hw _ _ (smoothH1 hc hm hφ)).2.2.2,hex,← integral_const_mul]
    simp only [mul_assoc]
  obtain ⟨v,he,hv,hpos⟩ := Support.yamabeRegular M hc hconn hn g D hD ν _ _ hp hne hs
  have hnorm : (∫ x, |v x| ^ p M.dim ∂ν.μ) = 1 := by
    refine Eq.trans (integral_congr_ae ?_) h1
    filter_upwards [he] with x hx
    rw [hx]
  have eq := smoothQuotient hc hm hu he hv hpos hnorm hw
  have hpde := pointwise hc hm hu he hv hpos hw
  have hchange := rescale_change g v hv hpos
  refine ⟨v,hv,hpos,smoothH1 hc hm hv,hnorm,by rw [eq,← hq]; exact hmin,
    eq,hpde,rescale g v hv hpos,hchange,fun x => ?_⟩
  exact mul_right_cancel₀ (Real.rpow_pos_of_pos (hpos x) _).ne'
    ((curvature M hn g _ v hv hpos hchange x).trans (hpde x))


section Euclidean
open ExpandedFA.Sobolev ExpandedFA.Distributions TopologicalSpace
open ExpandedFA.Sobolev.Smoothing

def Small {X : Type} [MeasurableSpace X] (m : Measure X) (f : ℕ → X → ℝ) :=
  Tendsto (fun j => eLpNorm (f j) 2 m) atTop (𝓝 0)

lemma mollification {n : ℕ} {w : E n → ℝ} {A : E n → E n} (hw : CompactH1 w A) :
    ∃ f : ℕ → E n → ℝ, (∀ j, ContDiff ℝ ∞ (f j)) ∧
      Small volume (fun j => w - f j) ∧
      ∀ i : Fin n, Small volume (fun j y => A y i - fderiv ℝ (f j) y (Pi.single i 1)) := by
  let m := volume.restrict ((⊤ : Opens (E n)) : Set (E n))
  have hm : m = volume := Measure.restrict_univ
  have hu : MemLp w 2 m := hm.symm ▸ hw.2.1
  have hg (i : Fin n) : MemLp (fun x => A x i) 2 m := by rw [hm]; exact (hw.2.2 i).1
  let U := hu.toLp w
  let H := fun i => (hg i).toLp _
  have eu : U =ᵐ[volume] w := hm ▸ hu.coeFn_toLp
  have eg (i) : H i =ᵐ[volume] fun x => A x i := hm ▸ (hg i).coeFn_toLp
  obtain ⟨v,hv,hvj⟩ := Translation.exists_sobolev_of_coordinate_derivatives
    (d := n) (p := 2) (𝕜 := ℝ) U H (by
      intro i φ
      refine Eq.trans (integral_congr_ae ?_) (((hw.2.2 i).2 φ φ.contDiff φ.hasCompactSupport).trans
        (congrArg Neg.neg (integral_congr_ae ?_)))
      · filter_upwards [eg i] with x hx
        rw [hx,mul_comm]
      · filter_upwards [eu] with x hx
        rw [hx,testPartial_single_apply,mul_comm]
        rfl)
  obtain ⟨ρ,hρ⟩ := exists_mollifier n
  let r := fun j : ℕ => (1/2 : ℝ)^j
  have hr (j) : 0 < r j := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num), Eventually.of_forall hr⟩
  have approx (z : DomainLp ℝ (⊤ : Opens (E n)) 2) (b : E n → ℝ)
      (hz : z =ᵐ[volume] b) : Small volume (fun j => b - regularize ρ (r j) z) := by
    apply ((regularize_zeroExtend_tendsto (by norm_num) ρ hρ z).comp ht).congr'
    filter_upwards with j
    change eLpNorm (_ - _) 2 volume = eLpNorm (b - regularize ρ (r j) z) 2 volume
    rw [eLpNorm_sub_comm b]
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (by simpa [zeroExtend] using hz))
  refine ⟨fun j => regularize ρ (r j) U,fun j => regularize_contDiff ρ hρ (hr j) U,
    approx U w eu,fun i => ?_⟩
  have eq (j : ℕ) (y : E n) :
      fderiv ℝ (regularize ρ (r j) U) y (Pi.single i 1) = regularize ρ (r j) (H i) y := by
    rw [regularize_eq_kernelTest ρ hρ (hr j),regularize_eq_kernelTest ρ hρ (hr j)]
    have h := interior_convolution_identity v (Translation.firstIndex i)
      (scaledKernelTest (𝕜 := ℝ) ρ hρ _ (hr j)) y (Set.subset_univ _)
    rw [hv,hvj,classicalDerivative,Translation.multiIndexWord_firstIndex] at h
    exact h
  simp_rw [eq]
  exact approx _ _ (eg i)
end Euclidean

open Sobolev WeakEmbedding
open private triangle from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeGraphApproximation

set_option maxHeartbeats 1200000
variable {D : PositiveDensity M} {ν : DensityMeasure D} {z : M}
  {K : Set M} {ι : Type}

lemma Small.add {f h : ℕ → M → ℝ} (hf : Small μ f) (hh : Small μ h) :
    Small μ (fun j => f j + h j) := by
  unfold Small at *
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hf.add hh) (fun _ => bot_le) (fun _ => eLpNorm_add_le (by norm_num))

lemma smallSum (s : Finset ι) (f : ι → ℕ → M → ℝ) (h : ∀ i, Small μ (f i)) :
    Small μ (fun j x => ∑ i ∈ s, f i j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Small]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/- On the image of a compact subset of a chart the pushforward density
   is bounded above, so Euclidean L² convergence survives pullback. -/
lemma pullSmall (ν : DensityMeasure D) (hk : IsCompact K) (hs : K ⊆ (chart z).source)
    {f : ℕ → E M.dim → ℝ} (hf : Small volume f)
    (hm : ∀ j, AEStronglyMeasurable (f j) volume) :
    Small ν.μ (fun j => K.indicator (f j ∘ chart z)) ∧
    ∀ j, AEStronglyMeasurable (K.indicator (f j ∘ chart z)) ν.μ := by
  let c := chart z
  let L := c '' K
  have hl : IsCompact L := hk.image_of_continuousOn ((continuousOn_extChartAt z).mono hs)
  have ht : L ⊆ c.target := Set.image_subset_iff.mpr fun _ hx => c.map_source (hs hx)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn ((rho_smooth D z).continuousOn.mono hs)
  have ha : AEMeasurable c (ν.μ.restrict c.source) :=
    (continuousOn_extChartAt z).aemeasurable (isOpen_extChartAt_source z).measurableSet
  have he : ((ν.μ.restrict c.source).map c).restrict L = (ν.μ.restrict K).map c := by
    rw [Measure.restrict_map_of_aemeasurable ha hl.measurableSet,
      Measure.restrict_restrict' (isOpen_extChartAt_source (I := M.model) z).measurableSet]
    congr 2
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      exact c.injOn (hs hy) hx he ▸ hy
    exact fun hx => ⟨⟨x,hx,rfl⟩,hs hx⟩
  have hb : (ν.μ.restrict K).map c ≤ ENNReal.ofReal C • volume := by
    rw [← he,ν.formula z,restrict_withDensity hl.measurableSet,
      Measure.restrict_restrict_of_subset ht,← withDensity_const]
    refine le_trans ?_ (Measure.restrict_le_self (s := L))
    rw [restrict_withDensity hl.measurableSet]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hl.measurableSet] with y hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [show (chart z).symm (c x) = x from c.left_inv (hs hx)]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))
  refine ⟨?_,fun j => (aestronglyMeasurable_indicator_iff hk.measurableSet).mpr ?_⟩
  swap
  ·
    exact ((hm j).mono_ac ((Measure.absolutelyContinuous_of_le hb).trans
      Measure.smul_absolutelyContinuous)).comp_aemeasurable
      (ha.mono_measure (Measure.restrict_mono hs le_rfl))
  have htend := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C ^ (1 / (2 : ℝ≥0∞)).toReal)
    hf (Or.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top))
  rw [mul_zero] at htend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ => bot_le) ?_
  intro j
  have hj := (hm j).mono_ac (Measure.AbsolutelyContinuous.trans
    (Measure.absolutelyContinuous_of_le hb) Measure.smul_absolutelyContinuous)
  simp only [eLpNorm_indicator_eq_eLpNorm_restrict hk.measurableSet.nullMeasurableSet]
  rw [← eLpNorm_map_measure hj (ha.mono_measure (Measure.restrict_mono hs le_rfl))]
  exact (eLpNorm_mono_measure _ hb).trans (eLpNorm_smul_measure_le _ _ _ _)

def len (g : RiemannianMetric M) (x : M) (v : Tangent M x) := Real.sqrt (g.g x v v)

/- A scalar L² majorant avoids taking norms in a moving coordinate system. -/
def Major (g : RiemannianMetric M) (μ : Measure M) (Z : ℕ → TangentField M) :=
  ∃ B : ℕ → M → ℝ, Small μ B ∧ ∀ j x, len g x (Z j x) ≤ B j x

lemma Major.add {Z W : ℕ → TangentField M} (hZ : Major g μ Z) (hW : Major g μ W) :
    Major g μ (fun j => Z j + W j) := by
  obtain ⟨B,hB,b⟩ := hZ
  obtain ⟨C,hC,c⟩ := hW
  refine ⟨_,hB.add hC,fun j x => le_trans ?_ (add_le_add (b j x) (c j x))⟩
  simpa [len] using triangle g x (Z j x) (-(W j x))

lemma majorSum (s : Finset ι) (Z : ι → ℕ → TangentField M) (h : ∀ i, Major g μ (Z i)) :
    Major g μ (fun j x => ∑ i ∈ s, Z i j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0,by simp [Small],by simp [len]⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma majorMul [CompactSpace M] (g : RiemannianMetric M)
    {X : TangentField M} (hX : VectorFieldOn M Set.univ X)
    {f : ℕ → M → ℝ} (hf : Small μ f) (hm : ∀ j, AEStronglyMeasurable (f j) μ) :
    Major g μ (fun j x => f j x • X x) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (smooth_cont (g.smooth _ isOpen_univ _ _ hX hX)).sqrt.continuousOn
  refine ⟨fun j x => C * ‖f j x‖,?_,fun j x => ?_⟩
  · have h := ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) hf (Or.inr (enorm_ne_top))
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards with j
    rw [← eLpNorm_norm (f j) (hm j),← eLpNorm_const_smul]
    rfl
  · have h := hC x (Set.mem_univ x)
    simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
    simp only [len,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,← sq,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_comm _ _)
open scoped _root_.Manifold

lemma metricExt {x : M} {v w : Tangent M x}
    (h : ∀ y, g.g x y v = g.g x y w) : v = w := by
  by_contra hn
  have hp := g.positive x _ (sub_ne_zero.mpr hn)
  rw [map_sub,h,sub_self] at hp
  exact lt_irrefl _ hp

lemma coordExt {x : M} (hx : x ∈ (chart z).source) {v w : Tangent M x}
    (h : ∀ i, g.g x (coordField z i x) v = g.g x (coordField z i x) w) : v = w := by
  apply metricExt (g := g)
  intro y
  rw [← coframe_span hx y,map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply,h]

lemma dfZero {x : M} {f : M → ℝ} (hf : f =ᶠ[𝓝 x] 0) :
    gradient g f x = 0 := by
  apply metricExt (g := g)
  intro y
  rw [grad_pair,d_congr hf,map_zero]
  change d (fun _ : M => (0 : ℝ)) x y = 0
  rw [d,mfderiv_const]
  rfl

lemma pullSmooth {f : E M.dim → ℝ} (hf : ContDiff ℝ ∞ f) :
    ScalarOn M (chart z).source (f ∘ chart z) := by
  intro x hx
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (chart z) x :=
    contMDiffAt_extChartAt' (by simpa [chart] using hx)
  exact (hf.contMDiff.contMDiffAt.comp x he).contMDiffWithinAt

def locGrad (g : RiemannianMetric M) (u : M → ℝ) (G : TangentField M)
    (χ : M → ℝ) (x : M) : Tangent M x :=
  χ x ^ 2 • G x + u x • gradient g (fun y => χ y * χ y) x

variable {χ t : M → ℝ}

lemma localError (hD : D.value = volumeDensity g)
    (hχ : ScalarOn M Set.univ χ) (hs : tsupport χ ⊆ (chart z).source)
    (ht : ScalarOn M (chart z).source t)
    (he : ∀ x ∈ (chart z).source, χ x = rho D z x * t x)
    {f : E M.dim → ℝ} (hf : ContDiff ℝ ∞ f) (u : M → ℝ) (G : TangentField M) (x : M) :
    locGrad g u G χ x - gradient g (χ * (f ∘ chart z)) x =
    (tsupport χ).indicator ((localRep D z (t*u) - f) ∘ chart z) x • gradient g χ x +
    ∑ i, (tsupport χ).indicator ((fun y => localRep D z (flux g u G (t • coordField z i)) y -
      fderiv ℝ f y (Pi.single i 1)) ∘ chart z) x • (χ x • raised g (coframe z i) x) := by
  by_cases hk : x ∈ tsupport χ
  · have hx := hs hk
    have ho : IsOpen (chart z).source := isOpen_extChartAt_source z
    have hc := diff_scalar_on isOpen_univ (Set.mem_univ x) hχ
    have hr := diff_scalar_on ho hx (rho_smooth D z)
    have hd := diff_scalar_on ho hx ht
    have eq : χ =ᶠ[𝓝 x] fun y => rho D z y * t y :=
      eventuallyEq_of_mem (ho.mem_nhds hx) he
    apply coordExt (g := g) hx
    intro i
    have hy : DiffField x (coordField z i) := diff_of_smooth ho hx (extend_smooth z _)
    have hb (j) : g.g x (coordField z i x) (raised g (coframe z j) x) =
        if i = j then 1 else 0 :=
      (metricDual M g x (coframe z j x) _).trans (coframe_basis hx j i)
    simp only [locGrad,map_sub,map_add,map_smul,smul_eq_mul,grad_pair,map_sum,hb,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Set.indicator_of_mem hk,Function.comp_apply,Pi.sub_apply,rep_eq hx,Pi.mul_apply]
    erw [d_mul hc hc,d_mul hc (diff_scalar_on ho hx (pullSmooth hf)),d_pull hx i hf,
      d_congr eq,d_mul hr hd]
    unfold flux
    rw [div_mul g hd hy,div_coord hD hx,Pi.smul_apply',map_smul,smul_eq_mul,
      g.symm x (G x),he x hx]
    simp only [Function.comp_apply]
    have hp := rho_positive D z x hx
    field_simp
    ring
  · have hz := notMem_tsupport_iff_eventuallyEq.mp hk
    have hzero (b : M → ℝ) : (χ * b) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hz] with y hy
      simp [hy]
    have hsq : gradient g (fun y => χ y * χ y) x = 0 := dfZero (hzero χ)
    rw [dfZero (g := g) (hzero (f ∘ chart z))]
    simp [locGrad,Set.indicator_of_notMem hk,hsq,
      image_eq_zero_of_notMem_tsupport hk]
lemma smallMul [CompactSpace M] (hχ : ScalarOn M Set.univ χ)
    {f : ℕ → M → ℝ} (hf : Small μ f) (hm : ∀ j, AEStronglyMeasurable (f j) μ) :
    Small μ (fun j => χ * f j) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hχ.continuousOn
  have h := ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) hf (Or.inr enorm_ne_top)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) ?_
  intro j
  dsimp only
  rw [← eLpNorm_const_smul]
  apply eLpNorm_mono ((smooth_cont hχ).aestronglyMeasurable.mul (hm j))
  intro x
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC x (Set.mem_univ _)).trans (le_abs_self C)) (norm_nonneg _)

/- The chart representative carries a factor of rho. Cancel it before
   mollifying χu, then multiply the pullback by χ to approximate χ²u. -/
lemma localApprox [CompactSpace M] [IsFiniteMeasure ν.μ] (hD : D.value = volumeDensity g)
    (hu : H1 g ν.μ u G) (hχ : ScalarOn M Set.univ χ) (hs : tsupport χ ⊆ (chart z).source) :
    ∃ v : ℕ → M → ℝ, (∀ j, ScalarOn M Set.univ (v j)) ∧
      Small ν.μ (fun j x => χ x ^ 2 * u x - v j x) ∧
      Major g ν.μ (fun j x => locGrad g u G χ x - gradient g (v j) x) := by
  let t := fun x => χ x * (rho D z x)⁻¹
  have ht : ScalarOn M (chart z).source t := by
    apply (hχ.mono (Set.subset_univ _)).mul
    intro x hx
    have h : ContDiffAt ℝ ∞ (fun a : ℝ => a⁻¹) (rho D z x) :=
      contDiffAt_id.inv (rho_positive D z x hx).ne'
    exact (h.comp_contMDiffAt ((rho_smooth D z).contMDiffAt
      ((isOpen_extChartAt_source z).mem_nhds hx))).contMDiffWithinAt
  have he (x) (hx : x ∈ (chart z).source) : χ x = rho D z x * t x := by
    have hp := rho_positive D z x hx
    unfold t
    field_simp
  have hs' : tsupport t ⊆ (chart z).source :=
    (tsupport_mul_subset_left (g := fun x => (rho D z x)⁻¹)).trans hs
  have hw := rep_h1 hu ht hs'
  obtain ⟨f,hf,h0,h1⟩ := mollification hw
  have hk := (isClosed_tsupport χ).isCompact
  obtain ⟨ha,ha'⟩ := pullSmall ν hk hs h0 fun j =>
    hw.2.1.aestronglyMeasurable.sub (hf j).continuous.aestronglyMeasurable
  let v := fun j => χ * (f j ∘ chart z)
  refine ⟨v,fun j => scalar_patch ((hχ.mono (Set.subset_univ _)).mul (pullSmooth (hf j)))
    (tsupport_mul_subset_left.trans hs),?_,?_⟩
  · have eq : (fun j x => χ x ^ 2 * u x - v j x) =
        (fun j => χ * (tsupport χ).indicator ((localRep D z (t*u) - f j) ∘ chart z)) := by
      funext j x
      by_cases hx : x ∈ tsupport χ
      · simp only [v,Pi.mul_apply,Set.indicator_of_mem hx,Function.comp_apply,Pi.sub_apply,
          rep_eq (hs hx),he x (hs hx)]
        ring
      simp [v,image_eq_zero_of_notMem_tsupport hx]
    rw [eq]
    exact smallMul hχ ha ha'
  · unfold v
    simp_rw [localError hD hχ hs ht he (hf _)]
    apply Major.add (majorMul g (grad_smooth g hχ) ha ha')
    apply majorSum
    intro i
    obtain ⟨hb,hb'⟩ := pullSmall ν hk hs (h1 i) fun j =>
      (hw.2.2 i).1.aestronglyMeasurable.sub
        (((hf j).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    exact majorMul g (smul_patch (hχ.mono (Set.subset_univ _)) hs
      (raised_smooth g (isOpen_extChartAt_source _) (coframe_smooth i))) hb hb'

lemma smoothSum (s : Finset ι) (f : ι → M → ℝ) (hf : ∀ i, ScalarOn M Set.univ (f i)) :
    ScalarOn M Set.univ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contMDiffOn_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

lemma gradSum (g : RiemannianMetric M) (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i, ScalarOn M Set.univ (f i)) (x : M) :
    gradient g (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, gradient g (f i) x := by
  classical
  apply metricExt (g := g)
  intro y
  rw [grad_pair,d_sum s f (fun i => diff_scalar_on isOpen_univ (Set.mem_univ x) (hf i)),map_sum]
  simp only [grad_pair]

/-- Distributional gradients on a closed manifold lie in the graph closure
    of the smooth gradient. The squared partition cancels the cutoff terms. -/
theorem density : GraphDensity := by
  intro M hc _ _ g D hD ν u G hu
  let := hc.1
  let := finite_volume (g := g) (μ := ν.μ) ⟨D,hD,ν,rfl⟩
  refine ⟨hu.1,?_,fun ε hε => ?_⟩
  · apply (memLp_two_iff_integrable_sq hu.2.1.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).mpr
    simp only [Real.sq_sqrt (metric_nonneg g _ _)]
    exact hu.2.1
  obtain ⟨s,χ,hχ,hs,h1⟩ := SharpSobolev.square_cover (M := M)
    (fun x => (chart x).source) (fun x => isOpen_extChartAt_source x)
    (fun x => mem_extChartAt_source x)
  choose v hv ha hb using fun i => localApprox hD hu (hχ i) (hs i)
  let w := fun j x => ∑ i : s, v i j x
  have hw (j) : ScalarOn M Set.univ (w j) := smoothSum _ (fun i => v i j) (fun i => hv i j)
  have ha' : Small ν.μ (fun j => u - w j) := by
    have eq : (fun j => u - w j) =
        (fun j x => ∑ i : s, (χ i x ^ 2 * u x - v i j x)) := by
      funext j x
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,h1,one_mul]
      rfl
    rw [eq]
    exact smallSum _ (fun i j x => χ i x ^ 2 * u x - v i j x) ha
  have hloc (x : M) : ∑ i : s, locGrad g u G (χ i) x = G x := by
    simp only [locGrad,Finset.sum_add_distrib,← Finset.sum_smul,h1,one_smul,← Finset.smul_sum]
    rw [← gradSum g Finset.univ (fun i y => χ i y * χ i y) (fun i => (hχ i).mul (hχ i))]
    have he : (fun y => ∑ i : s, χ i y * χ i y) = fun _ => (1 : ℝ) := by
      funext y
      simpa only [sq] using h1 y
    rw [he]
    have hz : gradient g (fun _ => 1) x = 0 := by
      apply metricExt (g := g)
      intro y
      rw [grad_pair,map_zero,d,mfderiv_const]
      rfl
    rw [hz,smul_zero,add_zero]
  have hb' : Major g ν.μ (fun j => G - gradient g (w j)) := by
    have eq : (fun j => G - gradient g (w j)) =
        (fun j x => ∑ i : s, (locGrad g u G (χ i) x - gradient g (v i j) x)) := by
      funext j x
      rw [Finset.sum_sub_distrib,hloc,← gradSum g Finset.univ (fun i => v i j) (fun i => hv i j)]
      rfl
    rw [eq]
    exact majorSum _ (fun i j x => locGrad g u G (χ i) x - gradient g (v i j) x) hb
  obtain ⟨B,hB,hbound⟩ := hb'
  have he := gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨j,hj,hk⟩ := ((ha'.eventually he).and (hB.eventually he)).exists
  have hm := (grad_meas hu).sub (smooth_meas (grad_smooth g (hw j)))
  have hm' := (hm.pair hm).sqrt.aestronglyMeasurable
  refine ⟨w j,hw j,hj,hm',lt_of_le_of_lt (eLpNorm_mono_real hm' ?_) hk⟩
  intro x
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hbound j x

end Yamabe

theorem resultD03_04 : Specs.IndexGeometry.GEO12.resultD03_04 :=
  Yamabe.of_density Yamabe.density

end IndexGeometry.GEO12
