import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryChartCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryChartSupports
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryLocalizedHeat
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryInteriorMass
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Prod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SupportDistribution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthTrace
import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthFirst
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthGrowth
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GrowthContractions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthLocalBounds
import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open scoped Manifold Topology ContDiff
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.LengthFirst

namespace IndexGeometry.GEO12.OrdinaryDensity
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {b t T C : ℝ} {p a x : M}

theorem bound_of_limits (hm : Specs.IndexGeometry.GEO12.OrdinaryDensity.monotone)
    (hi : Specs.IndexGeometry.GEO12.OrdinaryDensity.initial) :
    Specs.IndexGeometry.GEO12.OrdinaryDensity.bound := by
  intro M g T C h hT hg hC b p hb V t ht
  apply ge_of_tendsto (hi M g T C h hT hg hC b p hb V)
  filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
  exact hm M g T C h hT hg hC b p hb V ht ⟨ht.1.trans hs.1.le,hs.2⟩ hs.1.le

lemma time_density {l : ℝ → M → ℝ}
    (ht : t < b) (hl : DifferentiableAt ℝ (fun s => l s x) t) :
    deriv (fun s => density (b-s) (l s) x) t =
      density (b-t) (l t) x * (M.dim / (2*(b-t)) - deriv (fun s => l s x) t) := by
  have hp := sub_pos.mpr ht
  have hπ := Real.pi_pos
  have hn : 4*Real.pi*(b-t) ≠ 0 := by positivity
  have hd := ((((hasDerivAt_id' t).const_sub b).const_mul (4*Real.pi)).rpow_const
    (p := -(M.dim : ℝ)/2) (Or.inl hn)).mul hl.hasDerivAt.neg.exp
  unfold density
  refine hd.deriv.trans ?_
  simp only [Real.rpow_sub_one hn, Pi.neg_apply]
  field_simp
  ring

lemma spatial_density (h : Closed M) {f φ : M → ℝ}
    (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f x)
    (hφ : MDifferentiableAt M.model 𝓘(ℝ, ℝ) φ x)
    (τ : ℝ) (k : RiemannianMetric M) :
    gradient k (density τ f) x = (-density τ f x) • gradient k f x ∧
    ∀ v : Tangent M x, d (fun y => density τ f y * φ y) x v =
      density τ f x * (d φ x v - φ x * d f x v) := by
  let e := extChartAt M.model x
  have hi : x ∈ M.model.interior M := by
    rw [← ModelWithCorners.compl_boundary, h.2]
    simp
  have hn : range M.model ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.mp hi
  have hd (u : M → ℝ) (hu : MDifferentiableAt M.model 𝓘(ℝ, ℝ) u x) :
      DifferentiableAt ℝ (u ∘ e.symm) (e x) :=
    ((mdifferentiableAt_iff u x).mp hu).2.differentiableAt hn
  have eval (u : M → ℝ) (hu : MDifferentiableAt M.model 𝓘(ℝ, ℝ) u x) (v : Tangent M x) :
      d u x v = fderiv ℝ (u ∘ e.symm) (e x) (tangentSpaceCastModel M.model x v) := by
    unfold d mfderiv
    rw [ite_eq_left hu, fderivWithin_of_mem_nhds hn]
    rfl
  let c := (4 * Real.pi * τ) ^ (-(M.dim : ℝ) / 2)
  have hv := (hd f hf).hasFDerivAt.neg.exp.const_smul c
  have hv' : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (density τ f) x :=
    (mdifferentiableAt_iff _ _).mpr ⟨continuousAt_const.mul hf.continuousAt.neg.rexp,
      hv.differentiableAt.differentiableWithinAt⟩
  have hw := hv.mul (hd φ hφ).hasFDerivAt
  have hw' : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (fun y => density τ f y * φ y) x :=
    (mdifferentiableAt_iff _ _).mpr ⟨hv'.continuousAt.mul hφ.continuousAt,
      hw.differentiableAt.differentiableWithinAt⟩
  have he : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have eq (v : Tangent M x) : d (density τ f) x v = -density τ f x * d f x v := by
    rw [eval _ hv', eval _ hf]
    unfold density
    change fderiv ℝ (c • (fun z => Real.exp ((-(f ∘ e.symm)) z))) _ _ = _
    rw [hv.fderiv]
    simp [he,c]
    ring
  constructor
  · simp only [Geometry.gradient, sharp, eq, Finset.smul_sum, smul_smul]
    simp only [mul_left_comm (-density τ f x)]
  intro v
  rw [eval _ hw', eval _ hφ, eval _ hf]
  change fderiv ℝ ((c • (fun z => Real.exp ((-(f ∘ e.symm)) z))) * (φ ∘ e.symm)) _ _ = _
  rw [hw.fderiv]
  simp [he, density, c]
  ring

lemma test_density {φ : ℝ → M → ℝ} (hφ : Test b p a φ)
    (hl : LocallyLipschitzOn (region p a b) (pull g b p a)) :
    Test b p a (fun t x => density (b-t) (ordinary g b p t) x * φ t x) := by
  let v := chartPull a (fun t => density (b-t) (ordinary g b p t))
  have mul : ∀ u w : ℝ × Model M → ℝ, LocallyLipschitzOn (region p a b) u →
      LocallyLipschitzOn (region p a b) w → LocallyLipschitzOn (region p a b) (u*w) := by
    intro u w hu hw
    have hm : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1 * q.2) := contDiff_fst.mul contDiff_snd
    exact locallyLipschitzOn_iff_restrict.mpr
      (hm.locallyLipschitz.comp (hu.restrict.prodMk hw.restrict))
  have hi : (region p a b).indicator
      (chartPull a (fun t x => density (b-t) (ordinary g b p t) x * φ t x)) =
      v * (region p a b).indicator (chartPull a φ) := by
    ext z
    by_cases hz : z ∈ region p a b
    · rw [indicator_of_mem hz,Pi.mul_apply,indicator_of_mem hz]
      rfl
    · rw [indicator_of_notMem hz,Pi.mul_apply,indicator_of_notMem hz,mul_zero]
  unfold Test
  rw [hi]
  refine ⟨hφ.1.mul_left (f := v), tsupport_mul_subset_right.trans hφ.2.1,
    mul v _ ?_ hφ.2.2.1, ?_⟩
  · let A := fun z : ℝ × Model M => (4 * Real.pi * (b-z.1)) ^ (-(M.dim : ℝ)/2)
    have hA : LocallyLipschitzOn (region p a b) A := by
      intro z hz
      have hn : 4 * Real.pi * (b-z.1) ≠ 0 := by
        have := sub_pos.mpr hz.1.2
        positivity
      have hd : ContDiffAt ℝ 1 A z :=
        (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst)).rpow_const_of_ne hn
      obtain ⟨K,U,hu,hK⟩ := hd.exists_lipschitzOnWith
      exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hu,hK⟩
    have he : ContDiff ℝ 1 (fun r : ℝ => Real.exp (-r)) := contDiff_id.neg.exp
    exact mul A ((fun r => Real.exp (-r)) ∘ pull g b p a) hA
      (locallyLipschitzOn_iff_restrict.mpr (he.locallyLipschitz.comp hl.restrict))
  · intro z hz
    apply mul_nonneg _ (hφ.2.2.2 z hz)
    have := sub_pos.mpr hz.1.2
    unfold density
    positivity

lemma residual (dual : Specs.IndexGeometry.GEO12.TensorCalculus.metricDual)
    (h : Closed M) (ht : t < b) {φ : M → ℝ}
    (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (ordinary g b p t) x)
    (hφ : MDifferentiableAt M.model 𝓘(ℝ, ℝ) φ x)
    (hd : DifferentiableAt ℝ (fun s => ordinary g b p s x) t)
    (hi : Identity g b p t x) :
    let l := ordinary g b p
    let v := fun s => density (b-s) (l s)
    (deriv (fun s => v s x) t - scalar (g t) x * v t x) * φ x -
      d φ x (gradient (g t) (v t) x) =
    ((gradSq (g t) (l t) x - scalar (g t) x + (M.dim - l t x) / (b-t)) * (v t x * φ x) +
      2 * d (fun y => v t y * φ y) x (gradient (g t) (l t) x)) / 2 := by
  dsimp only
  obtain ⟨he,hp⟩ := spatial_density h hf hφ (b-t) (g t)
  have hh : d (ordinary g b p t) x (gradient (g t) (ordinary g b p t) x) =
      gradSq (g t) (ordinary g b p t) x :=
    (dual M (g t) x (mfderiv M.model 𝓘(ℝ, ℝ) (ordinary g b p t) x).toLinearMap _).symm
  rw [time_density (l := ordinary g b p) ht hd, he, hp, hh]
  have hs (r : ℝ) (w : Tangent M x) : d φ x (r • w) = r * d φ x w :=
    map_smul (mfderiv M.model 𝓘(ℝ, ℝ) φ x) r w
  rw [hs]
  unfold Identity at hi
  rw [sub_div, show (M.dim : ℝ) / (2 * (b-t)) = M.dim / (b-t) / 2 by
    simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  linear_combination density (b-t) (ordinary g b p t) x * φ x / 2 * hi

lemma weak_half {F G : ℝ → M → ℝ} (hf : WeakNonneg g b p a F)
    (he : ∀ᵐ z ∂volume.restrict (region p a b), chartPull a G z = chartPull a F z / 2) :
    WeakNonneg g b p a G := by
  let f := fun z => chartPull a F z * weight g a z
  have eq : (fun z => chartPull a G z * weight g a z) =ᵐ[volume.restrict (region p a b)]
      fun z => f z / 2 := by
    filter_upwards [he] with z hz
    unfold f
    rw [hz,div_mul_eq_mul_div]
  refine ⟨(hf.1.div_const 2).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_div]
  exact div_nonneg hf.2 (by norm_num)

lemma test_ae {φ : ℝ → M → ℝ} (hφ : Test b p a φ) (ho : IsOpen (region p a b)) :
    ∀ᵐ z ∂volume.restrict (region p a b),
      MDifferentiableAt M.model 𝓘(ℝ, ℝ) (φ z.1) ((extChartAt M.model a).symm z.2) := by
  let e := extChartAt M.model a
  let U := region p a b
  let f := chartPull a φ
  have cover : ∀ z ∈ U, ∃ W ∈ 𝓝 z, ∃ K, LipschitzOnWith K f W := by
    intro z hz
    obtain ⟨K,W,hw,hK⟩ := hφ.2.2.1 hz
    exact ⟨W, (ho.nhdsWithin_eq hz) ▸ hw, K,hK⟩
  choose! W hw hK using cover
  obtain ⟨s,hs,hsu,hcov⟩ := (IsLindelof.of_coe (s := U)).elim_nhds_subcover
    (fun z => interior (W z)) (fun z hz => interior_mem_nhds.mpr (hw z hz))
  have ha : ∀ᵐ z ∂volume, ∀ y ∈ s, z ∈ W y → DifferentiableWithinAt ℝ f (W y) z :=
    (ae_ball_iff hs).mpr fun y hy => (hK y (hsu y hy)).choose_spec.ae_differentiableWithinAt_of_mem
      (μ := (volume : Measure ℝ).prod (Measure.pi (fun _ : Fin M.dim => (volume : Measure ℝ))))
  rw [ae_restrict_iff' ho.measurableSet]
  filter_upwards [ha] with z hz hu
  obtain ⟨y,hy,hwz⟩ := mem_iUnion₂.mp (hcov hu)
  have hd := (hz y hy (interior_subset hwz)).differentiableAt (mem_interior_iff_mem_nhds.mp hwz)
  have hx := e.map_target hu.2.1
  have hs : DifferentiableAt ℝ (fun w => f (z.1,w)) z.2 :=
    hd.comp (f := fun w : Model M => (z.1,w)) z.2
      ((differentiableAt_const z.1).prodMk differentiableAt_id)
  have he : MDifferentiableAt M.model 𝓘(ℝ, Model M) e (e.symm z.2) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source M.model])
  have hm : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) (fun w => f (z.1,w)) (e (e.symm z.2)) :=
    by rw [e.right_inv hu.2.1]; exact hs.mdifferentiableAt
  apply (hm.comp _ he).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := M.model) a).mem_nhds hx] with w hw
  exact congrArg (φ z.1) (e.left_inv hw).symm

theorem heat_of_trace (dual : Specs.IndexGeometry.GEO12.TensorCalculus.metricDual)
    (loc : Specs.IndexGeometry.GEO12.LengthLocalBounds.localBounds)
    (lip : Specs.IndexGeometry.GEO12.LengthFirst.localUniform)
    (first : Specs.IndexGeometry.GEO12.LengthFirst.firstVariation)
    (tr : Specs.IndexGeometry.GEO12.OrdinaryDensity.trace) :
    Specs.IndexGeometry.GEO12.OrdinaryDensity.heat := by
  intro M g T C h hT hg hC b p hb a φ hφ
  have ho : IsOpen (region p a b) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨d,f,ρ,B,hd,hdz,hzf,hf,hρ,_,hK,_,_,_,hc,_⟩ :=
      loc M g T C h hT hg hC p a b hb z hz
    apply mem_of_superset (prod_mem_nhds (Icc_mem_nhds hdz hzf)
      (Metric.closedBall_mem_nhds z.2 hρ))
    intro w hw
    exact ⟨⟨hd.trans_le hw.1.1,hw.1.2.trans_lt hf⟩,interior_subset (hK hw.2), hc _ hw.2⟩
  have hl : LocallyLipschitzOn (region p a b) (pull g b p a) := by
    intro z hz
    obtain ⟨W,hw,K,hK⟩ := lip M g T C h hT hg hC p a b hb z hz
    exact ⟨K,W,mem_nhdsWithin_of_mem_nhds hw,hK b ⟨le_rfl,hb.2⟩⟩
  apply weak_half (tr M g T C h hT hg hC b p hb a _ (test_density hφ hl))
  obtain ⟨_,_,ha⟩ := first M g T C h hT hg hC
  filter_upwards [(ha b p hb).2 a, test_ae hφ ho, ae_restrict_mem ho.measurableSet] with z hz hφz hu
  exact residual dual h hu.1.2 hz.2.1 hφz hz.2.2.1 hz.2.2.2.2

/-- The endpoint upper supports have a trace bound involving
the gradient of the touching support. -/
theorem regular_support
    (att : Specs.IndexGeometry.GEO12.ActionMinimum.attainment)
    (sup : Specs.IndexGeometry.GEO12.LengthTrace.support)
    (h : Closed M) (hg : IsFlow g (Ico 0 T)) (hr : RegularDomain T b p t x) :
    ∃ (J : Set ℝ) (U : Set M) (B : ℝ), IsOpen J ∧ t ∈ J ∧ IsOpen U ∧ x ∈ U ∧ 0 < B ∧
    ∀ u ∈ J, ∀ y ∈ U, RegularDomain T b p u y →
    ∃ f : M → ℝ, ScalarOn M U f ∧ f y = ordinary g b p u y ∧
      (∀ z ∈ U, ordinary g b p u z ≤ f z) ∧
      (∀ z ∈ U, ∀ v : Tangent M z, |MetricVariation.hess (g u) f z v v| ≤ B * (g u).g z v v) ∧
      2 * laplacian (g u) f y ≤ gradSq (g u) f y - scalar (g u) y +
        (M.dim - ordinary g b p u y) / (b-u) := by
  obtain ⟨J,U,B,hJ,ht,hU,hx,hB,hs⟩ := sup M g T b p h hg t x hr
  refine ⟨J,U,B,hJ,ht,hU,hx,hB,?_⟩
  intro u hu y hy hd
  obtain ⟨γ,ha,he,-⟩ := att M g T b p u y h hg hd
  obtain ⟨f,hf,hyf,hle,hh,hgrad,_,htr⟩ := hs u hu y hy hd γ ha he
  refine ⟨f,hf,hyf,hle,hh,?_⟩
  have hv : speedSq (g u) γ (Icc 0 (backwardTime b u)) (backwardTime b u) =
      gradSq (g u) f y := by
    unfold speedSq
    rw [← hgrad]
    exact congrArg (gradSq (g u) f) ha.2.1
  rwa [hv] at htr

section Gaussian
variable {n : ℕ}

def radiusSq (y : Fin n → ℝ) := ∑ i, y i ^ 2

lemma gaussian_integral (c : ℝ) :
    (∫ y : Fin n → ℝ, Real.exp (-c * radiusSq y)) =
      Real.sqrt (Real.pi / c) ^ n := by
  simp only [radiusSq, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-c*x^2)),
    integral_gaussian, Fintype.card_fin]

lemma normalized_gaussian (n : ℕ) :
    (∫ y : Fin n → ℝ, (4*Real.pi) ^ (-(n : ℝ)/2) * Real.exp (-(1/4) * radiusSq y)) = 1 := by
  rw [integral_const_mul, gaussian_integral, show Real.pi / (1/4) = 4 * Real.pi by ring,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4*Real.pi),
    ← Real.rpow_add (by positivity : 0 < 4*Real.pi),
    show -(n : ℝ)/2 + 1/2 * n = 0 by ring, Real.rpow_zero]

/-- In chart variables scaled by √τ, J includes the cutoff and the
volume coefficient, in coordinates orthonormal at the base point. -/
theorem gaussian_limit {l J : ℝ → (Fin n → ℝ) → ℝ} {B c : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ t in 𝓝[<] b, AEStronglyMeasurable (l t) ∧ AEStronglyMeasurable (J t))
    (hb : ∀ᶠ t in 𝓝[<] b, ∀ y, |J t y| ≤ B ∧
      (J t y ≠ 0 → c * radiusSq y - B ≤ l t y))
    (hl : ∀ y, Tendsto (fun t => l t y) (𝓝[<] b) (𝓝 (radiusSq y / 4)))
    (hj : ∀ y, Tendsto (fun t => J t y) (𝓝[<] b) (𝓝 1)) :
    Tendsto (fun t => ∫ y, (4*Real.pi) ^ (-(n : ℝ)/2) * Real.exp (-l t y) * J t y)
      (𝓝[<] b) (𝓝 1) := by
  let A := (4*Real.pi) ^ (-(n : ℝ)/2)
  have hA : 0 < A := by unfold A; positivity
  have hi : Integrable (fun y : Fin n → ℝ => Real.exp (-c * radiusSq y)) := by
    by_contra h
    have hz := integral_undef h
    rw [gaussian_integral] at hz
    exact (by positivity : 0 < Real.sqrt (Real.pi/c) ^ n).ne' hz
  rw [← normalized_gaussian n]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y => A * Real.exp B * B * Real.exp (-c * radiusSq y))
  · filter_upwards [hm] with t ht
    exact (aestronglyMeasurable_const.mul (Real.continuous_exp.comp_aestronglyMeasurable
      ht.1.neg)).mul ht.2
  · filter_upwards [hb] with t ht
    apply ae_of_all
    intro y
    obtain ⟨hy,hly⟩ := ht y
    have hB := (abs_nonneg _).trans hy
    change ‖A * _ * _‖ ≤ _
    by_cases hz : J t y = 0
    · rw [hz,mul_zero,norm_zero]
      positivity
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hA,abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-l t y) ≤ Real.exp B * Real.exp (-c * radiusSq y) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [hly hz]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left he hA.le) hy (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  · exact hi.const_mul _
  · apply ae_of_all
    intro y
    have h := (tendsto_const_nhds (x := A) |>.mul (hl y).neg.rexp).mul (hj y)
    simpa only [mul_one, show -(radiusSq y / 4) = -(1/4) * radiusSq y by ring] using h
end Gaussian

/-- The maximum on the short time slab can be absorbed into the
endpoint value when the integrated logarithmic derivative is small. -/
lemma short_variation {f f' : ℝ → ℝ} {K : ℝ} (ht : t ≤ b) (hK : 0 ≤ K)
    (hsmall : K * (b-t) ≤ 1/2)
    (hd : ∀ r ∈ Icc t b, HasDerivWithinAt f (f' r) (Icc t b) r)
    (hbd : ∀ r ∈ Icc t b, ‖f' r‖ ≤ K * f r)
    (hf : ∀ r ∈ Icc t b, 0 ≤ f r) :
    ∀ s ∈ Icc t b, |f s - f b| ≤ 2 * K * (b-t) * f b := by
  have hb := right_mem_Icc.mpr ht
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨b,hb⟩
    (show ContinuousOn f (Icc t b) from fun r hr => (hd r hr).continuousWithinAt)
  have he (s : ℝ) (hs : s ∈ Icc t b) : |f s - f b| ≤ K * (b-t) * f m := by
    have ha := (convex_Icc t b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun r hr => (hbd r hr).trans (mul_le_mul_of_nonneg_left (hmax hr) hK)) hb hs
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hs.2),neg_sub] at ha
    exact ha.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 b)
      (mul_nonneg hK (hf m hm))).trans_eq (by ring))
  have hu : f m ≤ 2 * f b := by
    linarith only [(le_abs_self _).trans (he m hm),mul_le_mul_of_nonneg_right hsmall (hf m hm)]
  intro s hs
  exact (he s hs).trans ((mul_le_mul_of_nonneg_left hu
    (mul_nonneg hK (sub_nonneg.mpr ht))).trans_eq (by ring))

theorem short_metric (contract : Specs.IndexGeometry.GEO12.GrowthContractions.contract)
    (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T)) (hC : TypeIBound g T C)
    (hb : b ∈ Ioo 0 T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ico 0 b, K * (b-t) ≤ 1/2 →
      ∀ s ∈ Icc t b, ∀ y : M, |scalar (g s) y| ≤ K ∧
        ∀ v : Tangent M y, |(g s).g y v v - (g b).g y v v| ≤ 2*K*(b-t)*(g b).g y v v := by
  obtain ⟨D,hD,hs,hr⟩ := contract M g T C h hT hg hC
  have hgap := sub_pos.mpr hb.2
  let K := 2 * (D / (T-b))
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro t ht hsmall s hsb y
  have sub : Icc t b ⊆ Ico 0 T := fun r hu => ⟨ht.1.trans hu.1,hu.2.trans_lt hb.2⟩
  have bd (r : ℝ) (hu : r ∈ Icc t b) : D / (T-r) ≤ D / (T-b) :=
    div_le_div_of_nonneg_left hD hgap (sub_le_sub_left hu.2 T)
  refine ⟨(hs s (sub hsb) y).trans ((bd s hsb).trans ?_),?_⟩
  · unfold K
    linarith only [div_nonneg hD hgap.le]
  intro v
  have hn (r : ℝ) (_ : r ∈ Icc t b) : 0 ≤ (g r).g y v v := by
    by_cases hz : v = 0
    · simp [hz]
    exact ((g r).positive y v hz).le
  apply short_variation ht.2.le hK hsmall (fun r hu => (hg.2 r (sub hu) y v v).mono sub)
    _ hn s hsb
  intro r hu
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold K
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hr r (sub hu) y v).trans
    (mul_le_mul_of_nonneg_right (bd r hu) (hn r hu))) (by norm_num)

lemma root_action_error {K : ℝ} (ht : t < b)
    (hs : ∀ s ∈ Icc t b, ∀ y : M, |scalar (g s) y| ≤ K ∧
        ∀ v : Tangent M y, |(g s).g y v v - (g b).g y v v| ≤ 2*K*(b-t)*(g b).g y v v)
    (c : ℝ → M) :
    let R := Real.sqrt (b-t)
    let J := Icc 0 R
    let F := fun r => speedSq (g (b-r^2)) c J r / 2 + 2*r^2*scalar (g (b-r^2)) (c r)
    let E := speedSq (g b) c J
    IntegrableOn F J → IntegrableOn E J →
    |(∫ r in J, F r) - (∫ r in J, E r) / 2| ≤
      K*(b-t)*(∫ r in J, E r) + 2*(b-t)*K*R := by
  intro R J F E hi he
  have hτ := sub_pos.mpr ht
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hc : IntegrableOn (fun _ : ℝ => 2*(b-t)*K) J := continuousOn_const.integrableOn_Icc
  have hd : IntegrableOn (fun r => F r - E r / 2) J := hi.sub (he.div_const 2)
  have hB : IntegrableOn (fun r => K*(b-t)*E r + 2*(b-t)*K) J :=
    (he.const_mul _).add hc
  rw [← integral_div, ← integral_sub hi (he.div_const 2)]
  refine abs_integral_le_integral_abs.trans ?_
  have H := setIntegral_mono_on hd.abs hB measurableSet_Icc (fun r hr => by
    have hsq : r^2 ≤ b-t := (pow_le_pow_left₀ hr.1 hr.2 2).trans_eq (Real.sq_sqrt hτ.le)
    obtain ⟨hv,ha⟩ := hs (b-r^2) ⟨by linarith,sub_le_self _ (sq_nonneg r)⟩ (c r)
    have h1 := ha (velocity c J r)
    have h2 : |2*r^2*scalar (g (b-r^2)) (c r)| ≤ 2*(b-t)*K := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*r^2 by positivity)]
      exact mul_le_mul (by linarith) hv (abs_nonneg _) (by positivity)
    dsimp only [F,E,speedSq,Function.comp_apply]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2])
  rw [integral_add (he.const_mul _) hc, integral_const_mul, setIntegral_const,
    Real.volume_real_Icc_of_le hR, sub_zero, smul_eq_mul,mul_comm R] at H
  exact H

/-- Transfer the fixed metric energy minimum to the reduced length.
Only the evolving minimizer and one fixed metric competitor are needed. -/
lemma compare_minima {K E D A : ℝ} (ht : t < b)
    (hs : K * (b-t) ≤ 1/2)
    (hmin : leastAction g b p t x ≤ A)
    (he : D ≤ E)
    (h₁ : |leastAction g b p t x - E / 2| ≤ K*(b-t)*E + 2*(b-t)*K*Real.sqrt (b-t))
    (h₂ : |A - D / 2| ≤ K*(b-t)*D + 2*(b-t)*K*Real.sqrt (b-t)) :
    |ordinary g b p t x - D / (4*Real.sqrt (b-t))| ≤
      2*K*(b-t)*(D / (4*Real.sqrt (b-t))) + (b-t)*K := by
  have hp := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  unfold ordinary backwardTime
  rw [abs_le] at h₁ h₂ ⊢
  have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr he)
  constructor <;> field_simp <;> linarith only [h₁.1,h₂.2,h,hmin]

/-- A local comparison with the frozen squared distance simultaneously
supplies the limit at each rescaled point and an integrable majorant. -/
theorem rescaled_limit {n : ℕ} {l J q : ℝ → (Fin n → ℝ) → ℝ} {K B : ℝ}
    (hB : 1 ≤ B)
    (hm : ∀ᶠ t in 𝓝[<] b, AEStronglyMeasurable (l t) ∧ AEStronglyMeasurable (J t))
    (hj : ∀ y, Tendsto (fun t => J t y) (𝓝[<] b) (𝓝 1))
    (hq : ∀ y, Tendsto (fun t => q t y) (𝓝[<] b) (𝓝 (radiusSq y / 4)))
    (he : ∀ᶠ t in 𝓝[<] b, ∀ y, |J t y| ≤ B ∧ (J t y ≠ 0 →
      radiusSq y / 8 ≤ q t y ∧ |l t y - q t y| ≤ 2*K*(b-t)*q t y + (b-t)*K)) :
    Tendsto (fun t => ∫ y, (4*Real.pi) ^ (-(n : ℝ)/2) * Real.exp (-l t y) * J t y)
      (𝓝[<] b) (𝓝 1) := by
  have hlim : Tendsto (fun t => b-t) (𝓝[<] b) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := b)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] b) (𝓝 b))
  apply gaussian_limit (c := 1/16) (B := B) (by norm_num) hm _ _ hj
  · have hsmall : Tendsto (fun t => (b-t)*K) (𝓝[<] b) (𝓝 0) := by
      simpa using hlim.mul_const K
    filter_upwards [he, hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with t ht hk
    intro y
    refine ⟨(ht y).1,fun hy => ?_⟩
    obtain ⟨hl,herr⟩ := (ht y).2 hy
    have hpos : 0 ≤ q t y := le_trans (by unfold radiusSq; positivity) hl
    change (b-t)*K < 1/4 at hk
    linarith only [hl,(abs_le.mp herr).1,hB,hk,mul_le_mul_of_nonneg_right hk.le hpos]
  · intro y
    have hz : ∀ᶠ t in 𝓝[<] b, J t y ≠ 0 := (hj y).eventually (eventually_ne_nhds one_ne_zero)
    have hbnd : Tendsto (fun t => 2*K*(b-t)*q t y + (b-t)*K) (𝓝[<] b) (𝓝 0) := by
      simpa using ((hlim.const_mul (2*K)).mul (hq y)).add (hlim.mul_const K)
    have hd : Tendsto (fun t => l t y - q t y) (𝓝[<] b) (𝓝 0) := by
      apply squeeze_zero_norm' _ hbnd
      filter_upwards [he,hz] with t ht ht'
      rw [Real.norm_eq_abs]
      exact ((ht y).2 ht').2
    simpa using hd.add (hq y)

/-- Cancel the parabolic scale in a local mass integral by dilating
the spatial coordinates. The chart is centered at the base point. -/
lemma dilate_mass {n : ℕ} {τ : ℝ} (ht : 0 < τ) (l J : (Fin n → ℝ) → ℝ) :
    (∫ y, (4 * Real.pi * τ) ^ (-(n : ℝ)/2) * Real.exp (-l y) * J y) =
    ∫ y, (4*Real.pi) ^ (-(n : ℝ)/2) * Real.exp (-l (Real.sqrt τ • y)) *
      J (Real.sqrt τ • y) := by
  let F := fun y => (4*Real.pi) ^ (-(n : ℝ)/2) * Real.exp (-l y) * J y
  have hs := Measure.integral_comp_smul_of_nonneg volume F (Real.sqrt τ)
    (hR := Real.sqrt_nonneg _)
  rw [Module.finrank_pi, Fintype.card_fin, smul_eq_mul, ← integral_const_mul] at hs
  refine Eq.trans ?_ hs.symm
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have hr : (Real.sqrt τ ^ n)⁻¹ = τ ^ (-(n : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_neg ht.le]
    congr 1
    ring
  unfold F
  rw [hr, Real.mul_rpow (by positivity : 0 ≤ 4*Real.pi) ht.le]
  ring

lemma tail_limit (n : ℕ) {δ B : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => (4 * Real.pi * (b-t)) ^ (-(n : ℝ)/2) *
      Real.exp (B - δ / (b-t))) (𝓝[<] b) (𝓝 0) := by
  have hl : Tendsto (fun t => b-t) (𝓝[<] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := b)).sub
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] b) (𝓝 b))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show t < b from ht)
  have H := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ)/2) δ hδ).comp
    (tendsto_inv_nhdsGT_zero.comp hl)).const_mul
      ((4 * Real.pi) ^ (-(n : ℝ)/2) * Real.exp B)
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < b-t := sub_pos.mpr ht
  simp only [Function.comp_apply,← Real.rpow_neg_eq_inv_rpow,
    Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) hp.le,Real.exp_sub,neg_mul,
    Real.exp_neg,div_eq_mul_inv]
  ring

/-- The estimate is uniform for changing volume measures, provided the
measures of the integration sets stay bounded. -/
lemma tail_integral {X : Type} [MeasurableSpace X] {μ : ℝ → Measure X}
    {f : ℝ → X → ℝ} {B δ L : ℝ} {n : ℕ} (hδ : 0 < δ)
    (hvol : ∀ᶠ t in 𝓝[<] b, μ t Set.univ < ⊤ ∧ (μ t).real Set.univ ≤ L)
    (hf : ∀ᶠ t in 𝓝[<] b, ∀ᵐ x ∂μ t, δ / (b-t) - B ≤ f t x) :
    Tendsto (fun t => ∫ x, (4*Real.pi*(b-t)) ^ (-(n : ℝ)/2) *
      Real.exp (-f t x) ∂μ t) (𝓝[<] b) (𝓝 0) := by
  have hz := (tail_limit (b := b) n (B := B) hδ).mul_const L
  rw [zero_mul] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [hvol,hf,self_mem_nhdsWithin] with t hv he ht
  have hp : 0 < b-t := sub_pos.mpr ht
  let A := (4*Real.pi*(b-t)) ^ (-(n : ℝ)/2)
  have hA : 0 ≤ A := by unfold A; positivity
  let : IsFiniteMeasure (μ t) := ⟨hv.1⟩
  have hbound : ∀ᵐ x ∂μ t, ‖A * Real.exp (-f t x)‖ ≤ A * Real.exp (B - δ/(b-t)) := by
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ A * Real.exp (-f t x))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA
  exact (norm_integral_le_of_norm_le_const hbound).trans
    (mul_le_mul_of_nonneg_left hv.2 (mul_nonneg hA (Real.exp_pos _).le))

section Initial
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

/-- Distance separation gives a uniform exponential tail on the complement
of a fixed neighborhood of p. -/
lemma exterior_decay {K δ : ℝ}
    (hcomp : ∀ᶠ t in 𝓝[<] b, ∀ x ∈ connectedComponent p,
      let q := (distance (g b) p x).toReal ^ 2 / (4*(b-t))
      |ordinary g b p t x - q| ≤ 2*K*(b-t)*q + (b-t)*K) :
    ∀ᶠ t in 𝓝[<] b, ∀ x ∈ connectedComponent p,
      δ ≤ (distance (g b) p x).toReal ^ 2 →
      (δ/8)/(b-t) - 1 ≤ ordinary g b p t x := by
  have hl : Tendsto (fun t => (b-t)*K) (𝓝[<] b) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := b)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] b) (𝓝 b))).mul_const K
  filter_upwards [hcomp,hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    self_mem_nhdsWithin] with t ht hs htb
  intro x hx hd
  have hp : 0 < b-t := sub_pos.mpr htb
  let q := (distance (g b) p x).toReal ^ 2 / (4*(b-t))
  have hq : 0 ≤ q := by unfold q; positivity
  have hle : (δ/8)/(b-t) ≤ q/2 := by
    unfold q
    field_simp
    linarith
  change (b-t)*K < 1/4 at hs
  linarith only [hle,hs,mul_le_mul_of_nonneg_right hs.le hq,(abs_le.mp (ht x hx)).1]

/-- Localize to an orthonormal chart with inverse X. J is the chart volume
coefficient extended by zero outside the chosen coordinate neighborhood. -/
theorem initial_of_chart (V : ∀ t, Volume (g t))
    (U : Set M) (hU : MeasurableSet U) (hsub : U ⊆ connectedComponent p)
    (X : Model M → M) (J : ℝ → Model M → ℝ)
    {K B L δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ)
    (hcomp : ∀ᶠ t in 𝓝[<] b, ∀ x ∈ connectedComponent p,
      let q := (distance (g b) p x).toReal ^ 2 / (4*(b-t))
      |ordinary g b p t x - q| ≤ 2*K*(b-t)*q + (b-t)*K)
    (hsep : ∀ x ∈ connectedComponent p \ U, δ ≤ (distance (g b) p x).toReal ^ 2)
    (hvol : ∀ᶠ t in 𝓝[<] b, (V t).measure.μ (connectedComponent p \ U) < ⊤ ∧
      (V t).measure.μ.real (connectedComponent p \ U) ≤ L)
    (hi : ∀ᶠ t in 𝓝[<] b, IntegrableOn (density (b-t) (ordinary g b p t))
      (connectedComponent p) (V t).measure.μ)
    (hcont : ∀ᶠ t in 𝓝[<] b, ContinuousOn (density (b-t) (ordinary g b p t)) U)
    (hchart : ∀ᶠ t in 𝓝[<] b, ∀ F : M → ℝ, ContinuousOn F U →
      (∫ x in U, F x ∂(V t).measure.μ) = ∫ y, F (X y) * J t y)
    (hm : ∀ᶠ t in 𝓝[<] b, Measurable (ordinary g b p t ∘ X) ∧ Measurable (J t))
    (hJ : ContinuousAt (Function.uncurry J) (b,0)) (hJ₀ : J b 0 = 1)
    (hlocal : ∀ᶠ t in 𝓝[<] b, ∀ y, |J t y| ≤ B ∧ (J t y ≠ 0 →
      X y ∈ U ∧ radiusSq y / 2 ≤ (distance (g b) p (X y)).toReal ^ 2))
    (hmetric : ∀ y : Model M, Tendsto (fun r : ℝ =>
      (distance (g b) p (X (r • y))).toReal ^ 2 / r^2) (𝓝[>] 0) (𝓝 (radiusSq y))) :
    Tendsto (mass g V b p) (𝓝[<] b) (𝓝 1) := by
  let W := connectedComponent p \ U
  let μ := fun t => (V t).measure.μ.restrict W
  have hv : ∀ᶠ t in 𝓝[<] b, μ t univ < ⊤ ∧ (μ t).real univ ≤ L := by
    simpa [μ, W, Measure.real] using hvol
  have hf : ∀ᶠ t in 𝓝[<] b, ∀ᵐ x ∂μ t, (δ/8)/(b-t) - 1 ≤ ordinary g b p t x := by
    filter_upwards [exterior_decay (δ := δ) hcomp] with t ht
    have hw : MeasurableSet W := isClosed_connectedComponent.measurableSet.diff hU
    filter_upwards [ae_restrict_mem (μ := (V t).measure.μ) hw] with x hx
    exact ht x hx.1 (hsep x hx)
  have htail := tail_integral (n := M.dim) (by positivity : 0 < δ/8) hv hf
  let r := fun t => Real.sqrt (b-t)
  let Y := fun t (y : Model M) => r t • y
  let q := fun t y => (distance (g b) p (X (Y t y))).toReal ^ 2 / (4*(b-t))
  let l := fun t y => ordinary g b p t (X (Y t y))
  let j := fun t y => J t (Y t y)
  have htend : Tendsto id (𝓝[<] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto r (𝓝[<] b) (𝓝 0) := by
    simpa [r] using ((tendsto_const_nhds (x := b)).sub htend).sqrt
  have hr' : Tendsto r (𝓝[<] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hr,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.sqrt_pos.mpr (sub_pos.mpr (show t < b from ht))
  have hj : ∀ y, Tendsto (fun t => j t y) (𝓝[<] b) (𝓝 1) := by
    intro y
    have hy : Tendsto (fun t => Y t y) (𝓝[<] b) (𝓝 0) := by
      simpa [Y] using hr.smul (tendsto_const_nhds (x := y))
    rw [← hJ₀]
    exact hJ.tendsto.comp (htend.prodMk_nhds hy)
  have hq : ∀ y, Tendsto (fun t => q t y) (𝓝[<] b) (𝓝 (radiusSq y / 4)) := by
    intro y
    apply (((hmetric y).comp hr').div_const 4).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply,q,Y,r, Real.sq_sqrt (sub_nonneg.mpr
      (show t < b from ht).le), div_div,mul_comm (b-t)]
  have hlm : ∀ᶠ t in 𝓝[<] b, AEStronglyMeasurable (l t) ∧ AEStronglyMeasurable (j t) := by
    filter_upwards [hm] with t ht
    have hy : Measurable (Y t) := (show Continuous (Y t) by unfold Y; fun_prop).measurable
    exact ⟨(ht.1.comp hy).aestronglyMeasurable,(ht.2.comp hy).aestronglyMeasurable⟩
  have hbnd : ∀ᶠ t in 𝓝[<] b, ∀ y, |j t y| ≤ B ∧ (j t y ≠ 0 →
      radiusSq y / 8 ≤ q t y ∧ |l t y - q t y| ≤ 2*K*(b-t)*q t y + (b-t)*K) := by
    filter_upwards [hcomp,hlocal,self_mem_nhdsWithin] with t hc ht htb
    intro y
    refine ⟨(ht (Y t y)).1,fun hz => ?_⟩
    obtain ⟨hx,hd⟩ := (ht (Y t y)).2 hz
    refine ⟨?_,hc _ (hsub hx)⟩
    have hp : 0 < b-t := sub_pos.mpr htb
    have he : radiusSq (Y t y) = (b-t)*radiusSq y := by
      simp only [radiusSq,Y,r,Pi.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt hp.le,
        Finset.mul_sum]
    rw [he] at hd
    apply (le_div_iff₀ (by positivity : 0 < 4*(b-t))).mpr
    linarith
  have H := (rescaled_limit hB hlm hj hq hbnd).add htail
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [hchart,hcont,hi,self_mem_nhdsWithin] with t hc hct ht htb
  have hpos : 0 < b-t := sub_pos.mpr htb
  unfold mass
  rw [← integral_inter_add_sdiff hU ht, inter_eq_self_of_subset_right hsub, hc _ hct]
  exact congrArg (· + _) (dilate_mass hpos (ordinary g b p t ∘ X) (J t)).symm
end Initial

section TimeEndpoint


/-- A smooth upper support of the action yields a lower comparison
for the density, also at the initial endpoint of the flow. -/
lemma density_lower_support (att : Specs.IndexGeometry.GEO12.ActionMinimum.attainment)
    (sup : Specs.IndexGeometry.GEO12.LengthFirst.supports)
    (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T)) (hC : TypeIBound g T C)
    (hd : RegularDomain T b p t x) :
    ∃ w : ℝ → ℝ, ContinuousWithinAt w (Ici 0) t ∧
      w t = density (b-t) (ordinary g b p t) x ∧
      ∀ᶠ s in 𝓝[Ici 0] t, w s ≤ density (b-s) (ordinary g b p s) x := by
  obtain ⟨γ,ha,he,_⟩ := att M g T b p t x h hg hd
  obtain ⟨_,_,hs⟩ := sup M g T C h hT hg hC
  obtain ⟨_,_,⟨F,hF,hupper,_,_,_,hder⟩,_⟩ := hs b p t x hd γ ha he
  let w := fun s => (4*Real.pi*(b-s)) ^ (-(M.dim : ℝ)/2) *
    Real.exp (-(F s x / (2*Real.sqrt (b-s))))
  have hp := sub_pos.mpr hd.2.1
  refine ⟨w,?_,?_,?_⟩
  · have hs : ContinuousWithinAt (fun s => b-s) (Ici 0) t :=
      continuousWithinAt_const.sub continuousWithinAt_id
    exact ((continuousWithinAt_const.mul hs).rpow_const (Or.inl
      (by positivity : 4*Real.pi*(b-t) ≠ 0))).mul
      (hder.continuousWithinAt.div (continuousWithinAt_const.mul hs.sqrt)
        (by positivity : 2*Real.sqrt (b-t) ≠ 0)).neg.rexp
  · unfold w
    rw [hF]
    rfl
  · have H : Tendsto (fun s => (s,x)) (𝓝[Ici 0] t)
        (𝓝[Ici (0:ℝ) ×ˢ (univ : Set M)] (t,x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_id.prodMk_nhds continuousWithinAt_const,
        Filter.Eventually.mono self_mem_nhdsWithin (fun _ hs => ⟨hs,mem_univ _⟩)⟩
    filter_upwards [H.eventually hupper, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hd.2.1)] with s hs hsb
    have hτ : 0 < b-s := sub_pos.mpr hsb
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 2*Real.sqrt (b-s)))))
      (by positivity : 0 ≤ (4*Real.pi*(b-s)) ^ (-(M.dim : ℝ)/2))

/-- A Fatou argument using the initial integrand as a truncation.
No upper bound on later values is needed. -/
theorem monotone_endpoint {X : Type} [MeasurableSpace X] {μ : Measure X}
    {F : ℝ → X → ℝ} (hb : 0 < b)
    (hi : ∀ t ∈ Ico 0 b, Integrable (F t) μ)
    (hn : ∀ t ∈ Ico 0 b, ∀ᵐ x ∂μ, 0 ≤ F t x)
    (hl : ∀ᵐ x ∂μ, ∃ w : ℝ → ℝ, Tendsto w (𝓝[>] 0) (𝓝 (F 0 x)) ∧
      ∀ᶠ t in 𝓝[>] 0, w t ≤ F t x)
    (hm : MonotoneOn (fun t => ∫ x, F t x ∂μ) (Ioo 0 b)) :
    MonotoneOn (fun t => ∫ x, F t x ∂μ) (Ico 0 b) := by
  have h₀ : (0:ℝ) ∈ Ico 0 b := ⟨le_rfl,hb⟩
  let G := fun t x => min (F 0 x) (F t x)
  have hG : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (G t) μ := by
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    exact (hi 0 h₀).inf (hi t ⟨ht.1.le,ht.2⟩)
  have hlim : Tendsto (fun t => ∫ x, G t x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, F 0 x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F 0)
      (hG.mono fun _ h => h.aestronglyMeasurable) _ (hi 0 h₀)
    · filter_upwards [hl] with x hx
      obtain ⟨w,hw,hw'⟩ := hx
      have hlow : Tendsto (fun t => min (F 0 x) (w t)) (𝓝[>] 0) (𝓝 (F 0 x)) := by
        simpa using (tendsto_const_nhds (x := F 0 x)).min hw
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
        (hw'.mono fun _ h => min_le_min_left _ h) (Eventually.of_forall fun _ => min_le_left _ _)
    · filter_upwards [Ioo_mem_nhdsGT hb] with t ht
      filter_upwards [hn 0 h₀,hn t ⟨ht.1.le,ht.2⟩] with x hx hy
      rw [Real.norm_of_nonneg (show 0 ≤ G t x from le_min hx hy)]
      exact min_le_left _ _
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases hs.1.eq_or_lt with h | h
  · subst s
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hlt,hG] with u hu hiu
    have hu' : u ∈ Ioo 0 b := ⟨hu.1,hu.2.trans ht.2⟩
    exact (integral_mono hiu (hi u ⟨hu.1.le,hu'.2⟩) (fun _ => min_le_right _ _)).trans
      (hm hu' ⟨hlt,ht.2⟩ hu.2.le)
  · exact hm ⟨h,hs.2⟩ ⟨h.trans hlt,ht.2⟩ hst

/-- Transfer monotonicity to t=0 in a fixed reference measure. The
weight is the Radon–Nikodym derivative of the time-dependent volume. -/
theorem include_zero (att : Specs.IndexGeometry.GEO12.ActionMinimum.attainment)
    (sup : Specs.IndexGeometry.GEO12.LengthFirst.supports)
    (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T)) (hC : TypeIBound g T C)
    (hb : b ∈ Ioo 0 T) (p : M) (V : ∀ t, Volume (g t)) (w : ℝ → M → ℝ)
    (hw : ∀ x ∈ connectedComponent p, ContinuousWithinAt (fun t => w t x) (Ici 0) 0)
    (hp : ∀ t ∈ Ico 0 b, ∀ x ∈ connectedComponent p, 0 ≤ w t x)
    (hi : ∀ t ∈ Ico 0 b, IntegrableOn (fun x => density (b-t) (ordinary g b p t) x * w t x)
      (connectedComponent p) (V 0).measure.μ)
    (he : ∀ t ∈ Ico 0 b, mass g V b p t =
      ∫ x in connectedComponent p, density (b-t) (ordinary g b p t) x * w t x ∂(V 0).measure.μ)
    (hm : MonotoneOn (mass g V b p) (Ioo 0 b)) :
    MonotoneOn (mass g V b p) (Ico 0 b) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hc := ae_restrict_mem (μ := (V 0).measure.μ)
    (show MeasurableSet (connectedComponent p) from isClosed_connectedComponent.measurableSet)
  let F := fun t x => density (b-t) (ordinary g b p t) x * w t x
  refine MonotoneOn.congr (f₁ := fun t => ∫ x in connectedComponent p, F t x ∂(V 0).measure.μ)
    ?_ (fun t ht => (he t ht).symm)
  apply monotone_endpoint (F := F) hb.1 hi
  · intro t ht
    filter_upwards [hc] with x hx
    have := sub_pos.mpr ht.2
    exact mul_nonneg (by unfold density; positivity) (hp t ht x hx)
  · filter_upwards [hc] with x hx
    obtain ⟨u,hu,heq,hle⟩ := density_lower_support att sup h hT hg hC
      (show RegularDomain T b p 0 x from ⟨le_rfl,hb.1,hb.2,hx⟩)
    refine ⟨fun t => u t * w t x,?_,?_⟩
    · have H := (hu.mul (hw x hx)).mono Ioi_subset_Ici_self
      change Tendsto _ _ (𝓝 (density (b-0) (ordinary g b p 0) x * w 0 x))
      rw [← heq]
      exact H
    · filter_upwards [Ioo_mem_nhdsGT hb.1, hle.filter_mono
        (nhdsWithin_mono _ Ioi_subset_Ici_self)] with t ht hle'
      exact mul_le_mul_of_nonneg_right hle' (hp t ⟨ht.1.le,ht.2⟩ x hx)
  · intro s hs t ht hst
    exact (he s ⟨hs.1.le,hs.2⟩).symm.trans_le
      ((hm hs ht hst).trans_eq (he t ⟨ht.1.le,ht.2⟩))
end TimeEndpoint

section Frozen
open ActionMinimum
open private speed_comp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GrowthDelayed
open private interval_square_le from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum

/-- Constant speed on [0,√τ] realizes the comparison energy in the
base metric. This includes the constant segment when the points coincide. -/
theorem frozen_competitor (h : Closed M) (hT : 0 < T)
    (hg : IsFlow g (Ico 0 T)) (hC : TypeIBound g T C) (hd : RegularDomain T b p t x) :
    let R := Real.sqrt (b-t)
    ∃ c, RootAdmissible g b p t x c ∧
      (∫ r in Icc 0 R, speedSq (g b) c (Icc 0 R) r) = (distance (g b) p x).toReal ^ 2 / R := by
  intro R
  have hR : 0 < R := Real.sqrt_pos.mpr (sub_pos.mpr hd.2.1)
  have hb : b ∈ Ico 0 T := ⟨hd.1.trans hd.2.1.le, hd.2.2.1⟩
  obtain ⟨D,hD,_,hr⟩ := GrowthContractions.contract M g T C h hT hg hC
  obtain ⟨_,_,H⟩ := GrowthIndex.segment M D h hD
  have hp := sub_pos.mpr hb.2
  obtain ⟨η,hη,h₀,h₁,hv,_⟩ := H (g b) _ (Real.sqrt_pos.mpr hp) (by
    rw [Real.sq_sqrt hp.le]; exact hr b hb) p x hd.2.2.2
  let J := Icc 0 R
  let u := fun r : ℝ => r / R
  let c := η ∘ u
  have hm : MapsTo u J Geometry.unitInterval :=
    fun _ hs => ⟨div_nonneg hs.1 hR.le, (div_le_one hR).mpr hs.2⟩
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ u :=
    contMDiff_iff_contDiff.mpr (contDiff_id.div_const R)
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c J := hη.comp hu.contMDiffOn hm
  let d := (distance (g b) p x).toReal
  have he : EqOn (speedSq (g b) c J) (fun _ => (1/R)^2 * d^2) J := by
    intro r hs
    have hder : HasDerivAt u (1/R) r := (hasDerivAt_id' r).div_const R
    exact (speed_comp hη hR hs hm hder (g b)).trans (congrArg ((1/R)^2 * ·) (hv _ (hm hs)))
  have hi : IntegrableOn (speedSq (g b) c J) J :=
    (show IntegrableOn (fun _ : ℝ => (1/R)^2 * d^2) J from
      continuousOn_const.integrableOn_Icc).congr_fun he.symm measurableSet_Icc
  refine ⟨c,⟨?_,?_,curveAC_of_smooth hc,hi⟩,?_⟩
  · simpa [c,u] using h₀
  · change η (R/R) = x
    rwa [div_self hR.ne']
  rw [setIntegral_congr_fun measurableSet_Icc he, setIntegral_const,
    Real.volume_real_Icc_of_le hR.le,sub_zero,smul_eq_mul]
  change R * ((1/R)^2 * d^2) = d^2/R
  field_simp

/-- Fixed energy bounds the square of the endpoint distance for
any smooth root path, in particular the evolving minimizer. -/
lemma frozen_lower (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T b p t x)
    {c : ℝ → M} (ha : RootAdmissible g b p t x c)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 (Real.sqrt (b-t)))) :
    let R := Real.sqrt (b-t)
    (distance (g b) p x).toReal ^ 2 / R ≤ ∫ r in Icc 0 R, speedSq (g b) c (Icc 0 R) r := by
  intro R
  have hR : 0 < R := Real.sqrt_pos.mpr (sub_pos.mpr hd.2.1)
  have hb : b ∈ Ico 0 T := ⟨hd.1.trans hd.2.1.le,hd.2.2.1⟩
  have hv := continuous_speedSq hg.1 (u := fun _ => b) continuousOn_const
    (fun _ _ => hb) hc (uniqueDiffOn_Icc hR)
  have hl := LengthGrowth.subpath_bound (g b) hc hR.le (Subset.refl _) hv
  rw [intervalIntegral.integral_of_le hR.le, ← integral_Icc_eq_integral_Ioc] at hl
  have hp : c R = x := ha.2.1
  rw [ha.1,hp] at hl
  have hs := interval_square_le hR.le (hv.sqrt.integrableOn_Icc (μ := volume))
    ha.2.2.2 (fun r _ => (Real.sq_sqrt (speedSq_nonneg _ _ _ _)).le)
  rw [sub_zero,mul_comm] at hs
  exact (div_le_iff₀ hR).mpr ((pow_le_pow_left₀ ENNReal.toReal_nonneg hl 2).trans hs)

theorem short_comparison (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (hb : b ∈ Ioo 0 T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[<] b, ∀ p x : M, x ∈ connectedComponent p →
      let q := (distance (g b) p x).toReal ^ 2 / (4*(b-t))
      |ordinary g b p t x - q| ≤ 2*K*(b-t)*q + (b-t)*K := by
  obtain ⟨K,hK,hm⟩ := short_metric GrowthContractions.contract h hT hg hC hb
  have hlim : Tendsto (fun t => K * (b-t)) (𝓝[<] b) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := b)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] b) (𝓝 b))).const_mul K
  refine ⟨K,hK,?_⟩
  filter_upwards [Ioo_mem_nhdsLT hb.1, hlim.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht hk
  change K * (b-t) < 1/2 at hk
  intro p x hx q
  have hd : RegularDomain T b p t x := ⟨ht.1.le,ht.2,hb.2,hx⟩
  let R := Real.sqrt (b-t)
  let J := Icc 0 R
  let E := fun c => ∫ r in J, speedSq (g b) c J r
  have bound (c : ℝ → M) (ha : RootAdmissible g b p t x c) :
      |rootAction g b t c - E c / 2| ≤ K*(b-t)*E c + 2*(b-t)*K*R := by
    obtain ⟨hi,hj⟩ := root_terms_integrable h hg hd ha
    exact root_action_error ht.2 (hm t ⟨ht.1.le,ht.2⟩ hk.le) c (hi.add hj) ha.2.2.2
  obtain ⟨γ,ha,he,_⟩ := ActionMinimum.attainment M g T b p t x h hg hd
  obtain ⟨hc,heq⟩ := toRoot (sub_pos.mpr ht.2) ha
  have hreg := (ActionMinimum.regularity M g T b p t x h hg hd γ ha he).1
  have hlow := frozen_lower hg hd hc hreg
  obtain ⟨η,hη,hE⟩ := frozen_competitor h hT hg hC hd
  have ha₁ := bound _ hc
  have ha₂ := bound _ hη
  have hmin := root_minimality h hg hd he hη
  rw [← heq,he] at ha₁ hmin
  change E η = _ at hE
  rw [hE] at ha₂
  have H := compare_minima ht.2 hk.le hmin hlow ha₁ ha₂
  have eq : (distance (g b) p x).toReal ^ 2 / R / (4*R) = q := by
    rw [div_div, show R * (4 * R) = 4 * (b-t) by
      have hs : R^2 = b-t := Real.sq_sqrt (sub_pos.mpr ht.2).le
      linarith only [hs]]
  rw [eq] at H
  exact H

end Frozen

open private gramRoot_slice finite_base from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryLocalizedHeat

section Volume
open private exists_coordFrame from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum

lemma chartVolume_frame (k : RiemannianMetric M) {B : Frame M x}
    (hB : ∀ i, B i = coordField a i x) :
    OrdinaryLocalizedHeat.gramRoot k a x = volumeDensity k x B := by
  simp [OrdinaryLocalizedHeat.gramRoot,volumeDensity,gram,hB]

lemma rho_chart {k : RiemannianMetric M} (V : Volume k)
    (hx : x ∈ (extChartAt M.model a).source) :
    Sobolev.rho V.density a x = OrdinaryLocalizedHeat.gramRoot k a x := by
  obtain ⟨B,hB⟩ := exists_coordFrame a x hx
  let b := Pi.basisFun ℝ (Fin M.dim)
  let A := tangentCoordChange M.model x a x
  have he (v : Tangent M x) : A v = components a x v := by
    have hd : MDifferentiableAt M.model 𝓘(ℝ, Model M) (extChartAt M.model a) x :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source M.model])
    unfold components mfderiv
    rw [ite_eq_left hd]
    rfl
  have hc (i) : A (B i) = b i := by
    rw [he,hB]
    have hv : components a x (coordField a i x) = components a a (basis a i) :=
      ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
    rw [hv,TensorCalculus.coord_basis]
  have hm : B.toMatrix b = LinearMap.toMatrix b b A.toLinearMap := by
    ext i j
    erw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    have aux (v : Tangent M x) : B.repr v i = b.repr (components a x v) i := by
      have eq := congrArg (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) x) (B.sum_repr v)
      have heq (k) : mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) x (B k) = b k :=
        (he _).symm.trans (hc k)
      rw [map_sum] at eq
      simp only [map_smul,heq] at eq
      have hx (z : Fin M.dim → ℝ) (w : Model M)
          (hw : ∑ k, z k • b k = w) : z i = b.repr w i := by
        subst w
        simp [map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
      exact hx (B.repr v) _ eq
    exact (aux (b j)).trans (congrArg (fun w => b.repr w i) (he (b j)).symm)
  have hd : (B.toMatrix b).det = A.toLinearMap.det := by
    rw [hm, LinearMap.det_toMatrix]
  have hn : (B.toMatrix b).det ≠ 0 := (B.isUnit_det b).ne_zero
  rw [chartVolume_frame k hB, ← V.metric]
  change V.density.value x b / |A.toLinearMap.det| = _
  rw [← hd,V.density.change x B b]
  exact mul_div_cancel_left₀ _ (abs_ne_zero.mpr hn)

open private detSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative
lemma chartVolume_continuous {I : Set ℝ} (hg : SmoothMetrics g I) (a : M) :
    ContinuousOn (fun z : ℝ × M => OrdinaryLocalizedHeat.gramRoot (g z.1) a z.2)
      (I ×ˢ (extChartAt M.model a).source) := by
  have hf (i) : VectorFieldOn M (extChartAt M.model a).source (coordField a i) :=
    Transport.Native.extend_smooth a _
  apply ContinuousOn.sqrt
  let A := fun z : ℝ × M => Matrix.of (fun i j => (g z.1).g z.2 (coordField a i z.2) (coordField a j z.2))
  exact (detSmooth (S := I ×ˢ (extChartAt M.model a).source) A
    (fun i j => hg _ (isOpen_extChartAt_source a) _ _ (hf i) (hf j))).continuousOn

lemma chartVolume_derivative (hg : IsFlow g (Ico 0 T)) (ht : t ∈ Ico 0 T)
    (hx : x ∈ (extChartAt M.model a).source) :
    HasDerivWithinAt (fun s => OrdinaryLocalizedHeat.gramRoot (g s) a x)
      (-scalar (g t) x * OrdinaryLocalizedHeat.gramRoot (g t) a x) (Ico 0 T) t := by
  obtain ⟨B,hB⟩ := exists_coordFrame a x hx
  simp only [chartVolume_frame _ hB]
  exact MetricVariation.volumeFlow x hg ht B

local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma chartVolume_pos (k : RiemannianMetric M) (hx : x ∈ (extChartAt M.model a).source) :
    0 < OrdinaryLocalizedHeat.gramRoot k a x := by
  obtain ⟨B,hB⟩ := exists_coordFrame a x hx
  rw [chartVolume_frame k hB]
  exact Real.sqrt_pos.mpr (Transport.Native.gramPositive k x B).det_pos

lemma chart_lintegral {k : RiemannianMetric M} (V : Volume k) (a : M)
    {F : M → ENNReal} (hf : Measurable F) :
    let e := extChartAt M.model a
    (∫⁻ x in e.source, F x ∂V.measure.μ) =
      ∫⁻ y in e.target, ENNReal.ofReal (OrdinaryLocalizedHeat.gramRoot k a (e.symm y)) * F (e.symm y) := by
  intro e
  have ht : MeasurableSet e.target := by
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  have hs : MeasurableSet e.source := (isOpen_extChartAt_source a).measurableSet
  have hm := (continuousOn_extChartAt (I := M.model) a).aemeasurable (μ := V.measure.μ) hs
  have hF : AEMeasurable (F ∘ e.symm) (volume.restrict e.target) :=
    hf.comp_aemeasurable ((continuousOn_extChartAt_symm a).aemeasurable ht)
  let r := fun y => ENNReal.ofReal (OrdinaryLocalizedHeat.gramRoot k a (e.symm y))
  have hr : AEMeasurable r (volume.restrict e.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((gramRoot_slice k a).comp (continuousOn_extChartAt_symm a) e.mapsTo_symm)).aemeasurable ht
  have he : Measure.map e (V.measure.μ.restrict e.source) =
      (volume.restrict e.target).withDensity r := by
    refine (V.measure.formula a).trans (withDensity_congr_ae ?_)
    filter_upwards [ae_restrict_mem (μ := volume) ht] with y hy
    exact congrArg ENNReal.ofReal (rho_chart V (e.map_target hy))
  have hmap : AEMeasurable (F ∘ e.symm) (Measure.map e (V.measure.μ.restrict e.source)) := by
    rw [he]
    exact hF.mono_ac (withDensity_absolutelyContinuous _ _)
  refine Eq.trans ?_ ((lintegral_map' hmap hm).symm.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    exact congrArg F (e.left_inv hx).symm
  rw [he]
  exact lintegral_withDensity_eq_lintegral_mul₀ hr hF

def volumeRatio (k m : RiemannianMetric M) (x : M) :=
  volumeDensity k x (basis x) / volumeDensity m x (basis x)

lemma chartVolume_ratio {k m : RiemannianMetric M} (V : Volume k) (W : Volume m)
    (hx : x ∈ (extChartAt M.model a).source) :
    volumeRatio k m x = OrdinaryLocalizedHeat.gramRoot k a x / OrdinaryLocalizedHeat.gramRoot m a x := by
  rw [← rho_chart V hx,← rho_chart W hx]
  let D := |(tangentCoordChange M.model x a x).toLinearMap.det|
  have hd : D ≠ 0 := by
    intro hd
    have hh := chartVolume_pos k hx
    rw [← rho_chart V hx] at hh
    unfold Sobolev.rho at hh
    rw [show |(tangentCoordChange M.model x a x).toLinearMap.det| = 0 from hd,div_zero] at hh
    exact lt_irrefl _ hh
  unfold Sobolev.rho
  rw [V.metric,W.metric,div_div_div_cancel_right₀ hd]
  rfl

lemma volumeRatio_pos (k m : RiemannianMetric M) (x : M) : 0 < volumeRatio k m x :=
  div_pos (Real.sqrt_pos.mpr (Transport.Native.gramPositive k x _).det_pos)
    (Real.sqrt_pos.mpr (Transport.Native.gramPositive m x _).det_pos)

lemma ratio_cont {k m : RiemannianMetric M} (V : Volume k) (W : Volume m) :
    Continuous (volumeRatio k m) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : x ∈ (extChartAt M.model x).source := mem_extChartAt_source x
  have hn := (isOpen_extChartAt_source (I := M.model) x).mem_nhds hx
  have H := ((gramRoot_slice k x).continuousAt hn).div
    ((gramRoot_slice m x).continuousAt hn) (chartVolume_pos m hx).ne'
  apply H.congr
  filter_upwards [hn] with y hy
  exact (chartVolume_ratio V W hy).symm

theorem measure_change (h : Closed M) {k m : RiemannianMetric M} (V : Volume k) (W : Volume m) :
    V.measure.μ = W.measure.μ.withDensity (fun x => ENNReal.ofReal (volumeRatio k m x)) := by
  let : CompactSpace M := h.1
  let U := fun x : M => (extChartAt M.model x).source
  have ho : ∀ x, IsOpen (U x) := fun x => isOpen_extChartAt_source x
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  apply Measure.ext_of_biUnion_eq_univ (s := U) s.countable_toSet (univ_subset_iff.mp hs)
  intro a _
  let w := fun x => ENNReal.ofReal (volumeRatio k m x)
  rw [restrict_withDensity (ho a).measurableSet]
  ext D hd
  let f := D.indicator (1 : M → ENNReal)
  have hf : Measurable f := measurable_const.indicator hd
  have hw : Measurable w := (ratio_cont V W).measurable.ennreal_ofReal
  rw [withDensity_apply _ hd, ← lintegral_indicator hd, ← lintegral_indicator_one hd]
  change (∫⁻ x in U a, f x ∂V.measure.μ) = ∫⁻ x in U a, D.indicator w x ∂W.measure.μ
  rw [chart_lintegral V a hf,chart_lintegral W a (hw.indicator hd)]
  have ht : MeasurableSet (extChartAt M.model a).target := by
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ht] with y hy
  let x := (extChartAt M.model a).symm y
  have hx := (extChartAt M.model a).map_target hy
  by_cases hd' : x ∈ D
  · unfold f w
    rw [indicator_of_mem hd',indicator_of_mem hd',Pi.one_apply,mul_one,
      ← ENNReal.ofReal_mul (chartVolume_pos m hx).le,chartVolume_ratio V W hx,
      mul_div_cancel₀ _ (chartVolume_pos m hx).ne']
  · unfold f
    rw [indicator_of_notMem hd',indicator_of_notMem hd',mul_zero,mul_zero]

lemma weighted_integral (h : Closed M) {k m : RiemannianMetric M} (V : Volume k) (W : Volume m)
    (F : M → ℝ) {D : Set M} (hd : MeasurableSet D) :
    (∫ x in D, F x ∂V.measure.μ) =
      ∫ x in D, F x * volumeRatio k m x ∂W.measure.μ := by
  rw [measure_change h V W,restrict_withDensity hd]
  refine (integral_withDensity_eq_integral_toReal_smul₀
    (ratio_cont V W).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (volumeRatio_pos k m x).le,smul_eq_mul,mul_comm]

lemma finite_volume (h : Closed M) {k : RiemannianMetric M} (V : Volume k) :
    IsFiniteMeasure V.measure.μ :=
  finite_base h V (fun _ _ hx => rho_chart V hx)

lemma weighted_integrable (h : Closed M) {k m : RiemannianMetric M} (V : Volume k) (W : Volume m)
    {F : M → ℝ} {D : Set M} (hd : MeasurableSet D) (hf : IntegrableOn F D V.measure.μ) :
    IntegrableOn (fun x => F x * volumeRatio k m x) D W.measure.μ := by
  unfold IntegrableOn at *
  rw [measure_change h V W,restrict_withDensity hd] at hf
  have H := (integrable_withDensity_iff_integrable_smul₀'
    (ratio_cont V W).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf
  apply H.congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (volumeRatio_pos k m x).le,smul_eq_mul,mul_comm]

lemma ordinary_continuous (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (hb : b ∈ Ioo 0 T) (ht : t ∈ Ioo 0 b) (p : M) :
    ContinuousOn (ordinary g b p t) (connectedComponent p) := by
  intro x hx
  let e := extChartAt M.model x
  have he := mem_extChartAt_source (I := M.model) x
  have hz : (t,e x) ∈ region p x b :=
    ⟨ht,e.map_source he,show e.symm (e x) ∈ connectedComponent p by rwa [e.left_inv he]⟩
  obtain ⟨U,hU,K,hK⟩ := LengthFirst.localUniform M g T C h hT hg hC p x b hb (t,e x) hz
  have hcont := (hK b ⟨le_rfl,hb.2⟩).continuousOn.continuousAt hU
  have hc : ContinuousAt (fun y => pull g b p x (t,e y)) x :=
    hcont.comp (f := fun y => (t,e y)) (continuousAt_const.prodMk_nhds
      (continuousAt_extChartAt x))
  apply ContinuousAt.continuousWithinAt
  apply hc.congr
  filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds he] with y hy
  exact congrArg (ordinary g b p t) (e.left_inv hy)

/-- Upper supports give measurability even at t = 0, where the spacetime
Lipschitz theorem only controls interior points. The lower quadratic bound
then supplies a spatially constant integrable majorant at each fixed time. -/
lemma density_integrable (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (hb : b ∈ Ioo 0 T) (ht : t ∈ Ico 0 b) (p : M)
    (V : Volume (g t)) :
    IntegrableOn (density (b-t) (ordinary g b p t)) (connectedComponent p) V.measure.μ := by
  let : IsFiniteMeasure V.measure.μ := finite_volume h V
  have hd (x : M) (hx : x ∈ connectedComponent p) : RegularDomain T b p t x :=
    ⟨ht.1,ht.2,hb.2,hx⟩
  have hu : UpperSemicontinuous (fun x : connectedComponent p => ordinary g b p t x) := by
    intro x r hr
    have hx := hd x x.property
    obtain ⟨J,U,D,_,hj,ho,hxU,_,hs⟩ :=
      regular_support ActionMinimum.attainment Support.LengthTrace.support h hg hx
    obtain ⟨f,hf,he,hle,_⟩ := hs t hj x hxU hx
    have hc : ContinuousAt f x.val := hf.continuousOn.continuousAt (ho.mem_nhds hxU)
    have hfr : f x.val < r := he.trans_lt hr
    exact (continuous_subtype_val.tendsto x).eventually
      (((ho.eventually_mem hxU).and (hc.eventually (gt_mem_nhds hfr))).mono
        (fun y hy => (hle y hy.1).trans_lt hy.2))
  have hm : AEMeasurable (ordinary g b p t) (V.measure.μ.restrict (connectedComponent p)) :=
    aemeasurable_restrict_of_measurable_subtype isClosed_connectedComponent.measurableSet
      hu.measurable
  obtain ⟨c,B,hc,_,hq⟩ := LengthGrowth.quadraticBounds M g T C h hT hg hC
  let A := (4 * Real.pi * (b - t)) ^ (-(M.dim : ℝ) / 2)
  have ht' := sub_pos.mpr ht.2
  have hA : 0 ≤ A := by unfold A; positivity
  refine IntegrableOn.of_bound (measure_lt_top _ _)
    (aemeasurable_const.mul hm.neg.exp).aestronglyMeasurable (A * Real.exp B) ?_
  filter_upwards [ae_restrict_mem isClosed_connectedComponent.measurableSet] with x hx
  have hl := (hq b p t x (hd x hx)).1
  have hn : 0 ≤ c * ((distance (g t) p x).toReal ^ 2 / backwardTime b t) :=
    mul_nonneg hc.le (div_nonneg (sq_nonneg _) ht'.le)
  change ‖A * Real.exp (-(ordinary g b p t x))‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg hA (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hl,hn])) hA

theorem monotone_of_interior (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (hb : b ∈ Ioo 0 T) (p : M) (V : ∀ t, Volume (g t))
    (hm : MonotoneOn (mass g V b p) (Ioo 0 b)) :
    MonotoneOn (mass g V b p) (Ico 0 b) := by
  refine include_zero ActionMinimum.attainment LengthFirst.supports h hT hg hC hb p V
    (fun t => volumeRatio (g t) (g 0)) ?_ (fun t _ x _ => (volumeRatio_pos _ _ _).le)
    ?_ (fun t _ => weighted_integral h (V t) (V 0) _ isClosed_connectedComponent.measurableSet) hm
  · intro x _
    have H := (MetricVariation.volumeFlow x hg (show (0:ℝ) ∈ Ico 0 T from
      ⟨le_rfl,hT⟩) (basis x)).continuousWithinAt
    exact (H.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT)).div_const _
  · intro t ht
    apply weighted_integrable h (V t) (V 0) isClosed_connectedComponent.measurableSet
    exact density_integrable h hT hg hC hb ht p (V t)

theorem conjugate_of_trace (tr : Specs.IndexGeometry.GEO12.OrdinaryDensity.trace) :
    Specs.IndexGeometry.GEO12.OrdinaryDensity.heat :=
  heat_of_trace TensorCalculus.metricDual LengthLocalBounds.localBounds LengthFirst.localUniform
    LengthFirst.firstVariation tr

lemma ratio_joint {I : Set ℝ} (V : ∀ t, Volume (g t)) (hg : SmoothMetrics g I) (c : ℝ) :
    ContinuousOn (fun z : ℝ × M => volumeRatio (g z.1) (g c) z.2) (I ×ˢ univ) := by
  rintro ⟨t,x⟩ hz
  have hx := mem_extChartAt_source (I := M.model) x
  have hn := (isOpen_extChartAt_source (I := M.model) x).mem_nhds hx
  have hm : ∀ᶠ z : ℝ × M in 𝓝[I ×ˢ univ] (t,x), z.2 ∈ (extChartAt M.model x).source :=
    mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds hn)
  have hd : ContinuousAt (fun z : ℝ × M => OrdinaryLocalizedHeat.gramRoot (g c) x z.2) (t,x) :=
    ((gramRoot_slice (g c) x).continuousAt hn).tendsto.comp (continuous_snd.tendsto (t,x))
  have hv := (chartVolume_continuous hg x (t,x) ⟨hz.1,hx⟩).div
    hd.continuousWithinAt
    (chartVolume_pos (g c) hx).ne'
  refine (hv.mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
    (chartVolume_ratio (V t) (V c) hx)
  · filter_upwards [self_mem_nhdsWithin,hm] with z hu hv
    exact ⟨hu.1,hv⟩
  · filter_upwards [hm] with z hz
    exact chartVolume_ratio (V z.1) (V c) hz

lemma uniform_volume (h : Closed M) (V : ∀ t, Volume (g t)) (hg : IsFlow g (Ico 0 T))
    (hb : b ∈ Ioo 0 T) :
    ∃ L : ℝ, ∀ᶠ t in 𝓝[<] b, ∀ D : Set M, (V t).measure.μ D < ⊤ ∧
      (V t).measure.μ.real D ≤ L := by
  let : CompactSpace M := h.1
  let : IsFiniteMeasure (V b).measure.μ := finite_volume h (V b)
  have hc := (ratio_joint V hg.1 b).mono
    (prod_mono (Icc_subset_Ico_right hb.2 : Icc 0 b ⊆ Ico 0 T) (Subset.refl univ))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨∫ _ : M, B ∂(V b).measure.μ,?_⟩
  filter_upwards [Ioo_mem_nhdsLT hb.1] with t ht
  let : IsFiniteMeasure (V t).measure.μ := finite_volume h (V t)
  intro D
  refine ⟨measure_lt_top _ _, (measureReal_mono (subset_univ D)).trans ?_⟩
  have he := weighted_integral h (V t) (V b) (fun _ => 1) MeasurableSet.univ
  simp only [Measure.restrict_univ,integral_const,smul_eq_mul,mul_one,one_mul] at he
  rw [he]
  apply integral_mono ((ratio_cont (V t) (V b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const B)
  intro x
  exact (le_abs_self _).trans (hB (t,x) ⟨⟨ht.1.le,ht.2.le⟩,mem_univ _⟩)
end Volume

section Distance
open ActionMinimum
open private first_exit from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum

/-- Small fixed energy forces the entire unit-interval path to remain in
an arbitrarily prescribed neighborhood of its starting point. -/
lemma small_energy_image (h : Closed M) (hg : IsFlow g (Ico 0 T)) (hb : b ∈ Ioo 0 T)
    {U : Set M} (hu : U ∈ 𝓝 p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ → M, c 0 = p → CurveAC c Geometry.unitInterval →
      IntegrableOn (speedSq (g b) c Geometry.unitInterval) Geometry.unitInterval →
      rootEnergy (g b) 1 c < δ → MapsTo c Geometry.unitInterval U := by
  let : CompactSpace M := h.1
  let e := extChartAt M.model p
  obtain ⟨K,hK,hsub,hc⟩ := local_compact_nhds (inter_mem hu
    ((isOpen_extChartAt_source (I := M.model) p).mem_nhds (mem_extChartAt_source p)))
  have hs : K ⊆ e.source := fun _ hx => (hsub hx).2
  obtain ⟨A,hA,H⟩ := coordQuad_bounds hg.1 (isCompact_singleton (x := b))
    (singleton_subset_iff.mpr (Ioo_subset_Ico_self hb)) hc hs
  have he : e.symm (e p) = p := e.left_inv (mem_extChartAt_source p)
  have hn : interior K ∈ 𝓝 (e.symm (e p)) := by rwa [he,interior_mem_nhds]
  obtain ⟨r,hr,hrK⟩ := Metric.mem_nhds_iff.mp ((continuousAt_extChartAt_symm
    (I := M.model) p).preimage_mem_nhds hn)
  refine ⟨(r/2)^2 / A,by positivity,?_⟩
  intro c h₀ ha hi hE t ht
  suffices c t ∈ interior K from (hsub (interior_subset this)).1
  by_contra hexit
  have hp : c 0 ∈ interior K := by rw [h₀]; exact mem_interior_iff_mem_nhds.mpr hK
  obtain ⟨s,hst,hm,hout⟩ := first_exit ha.1 hc.isClosed ht.1
    (Icc_subset_Icc_right ht.2) hp hexit
  have hsmall : dist (e (c s)) (e (c 0)) ≤ r/2 := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r/2)).mpr
    intro i
    have hu := chart_increment_sq (g b) ha hi hst.1
      (Icc_subset_Icc_right (hst.2.trans ht.2)) hm hs hA (fun y hy v => (H b rfl y hy v).2) i
    have he' : A * rootEnergy (g b) 1 c < (r/2)^2 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hA).mp hE
    have hbnd := mul_le_mul_of_nonneg_left he'.le (sub_nonneg.mpr hst.1)
    have hle := mul_le_of_le_one_left (sq_nonneg (r/2))
      (show s-0 ≤ 1 by simpa using hst.2.trans ht.2)
    rw [Real.norm_eq_abs]
    exact (sq_le_sq.mp (hu.trans (hbnd.trans hle))).trans_eq (abs_of_pos (by positivity))
  rw [h₀] at hsmall
  have hmem : e.symm (e (c s)) ∈ interior K :=
    hrK (Metric.mem_ball.mpr (hsmall.trans_lt (half_lt_self hr)))
  rw [e.left_inv (hs (hm (right_mem_Icc.mpr hst.1)))] at hmem
  exact hout hmem

lemma distance_separation (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (hb : b ∈ Ioo 0 T) {U : Set M} (hu : U ∈ 𝓝 p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ connectedComponent p \ U, δ ≤ (distance (g b) p x).toReal ^ 2 := by
  obtain ⟨δ,hδ,H⟩ := small_energy_image h hg hb hu
  obtain ⟨D,hD,_,hr⟩ := GrowthContractions.contract M g T C h hT hg hC
  obtain ⟨_,_,hs⟩ := GrowthIndex.segment M D h hD
  refine ⟨δ,hδ,?_⟩
  intro x hx
  by_contra! hlt
  have hp := sub_pos.mpr hb.2
  obtain ⟨c,hc,h₀,h₁,hv,_⟩ := hs (g b) _ (Real.sqrt_pos.mpr hp) (by
    rw [Real.sq_sqrt hp.le]; exact hr b (Ioo_subset_Ico_self hb)) p x hx.1
  have hi := continuous_speedSq hg.1 (u := fun _ => b) continuousOn_const
    (fun _ _ => Ioo_subset_Ico_self hb) hc (uniqueDiffOn_Icc zero_lt_one)
  have he : rootEnergy (g b) 1 c = (distance (g b) p x).toReal ^ 2 := by
    unfold rootEnergy
    unfold Geometry.unitInterval at hv
    rw [setIntegral_congr_fun measurableSet_Icc (show EqOn _ (fun _ => _) _ from hv)]
    simp
  have hmem := H c h₀ (curveAC_of_smooth hc) hi.integrableOn_Icc (he.trans_lt hlt)
    (right_mem_Icc.mpr zero_le_one)
  exact hx.2 (h₁ ▸ hmem)
end Distance

section LocalLimit
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

theorem initial_of_coordinates (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (hb : b ∈ Ioo 0 T) (V : ∀ t, Volume (g t))
    (U : Set M) (hu : U ∈ 𝓝 p) (hU : MeasurableSet U) (hsub : U ⊆ connectedComponent p)
    (X : Model M → M) (J : ℝ → Model M → ℝ)
    {B : ℝ} (hB : 1 ≤ B)
    (hchart : ∀ᶠ t in 𝓝[<] b, ∀ F : M → ℝ, ContinuousOn F U →
      (∫ x in U, F x ∂(V t).measure.μ) = ∫ y, F (X y) * J t y)
    (hm : ∀ᶠ t in 𝓝[<] b, Measurable (ordinary g b p t ∘ X) ∧ Measurable (J t))
    (hJ : ContinuousAt (Function.uncurry J) (b,0)) (hJ₀ : J b 0 = 1)
    (hlocal : ∀ᶠ t in 𝓝[<] b, ∀ y, |J t y| ≤ B ∧ (J t y ≠ 0 →
      X y ∈ U ∧ radiusSq y / 2 ≤ (distance (g b) p (X y)).toReal ^ 2))
    (hmetric : ∀ y : Model M, Tendsto (fun r : ℝ =>
      (distance (g b) p (X (r • y))).toReal ^ 2 / r^2) (𝓝[>] 0) (𝓝 (radiusSq y))) :
    Tendsto (mass g V b p) (𝓝[<] b) (𝓝 1) := by
  obtain ⟨K,_,hK⟩ := short_comparison h hT hg hC hb
  obtain ⟨δ,hδ,hsep⟩ := distance_separation h hT hg hC hb hu
  obtain ⟨L,hvol⟩ := uniform_volume h V hg hb
  refine initial_of_chart V U hU hsub X J (K := K) (L := L) hB hδ ?_ hsep ?_ ?_
    ?_ hchart hm hJ hJ₀ hlocal hmetric
  · exact hK.mono fun t ht => ht p
  · exact hvol.mono fun t ht => ht _
  · filter_upwards [Ioo_mem_nhdsLT hb.1] with t ht
    exact density_integrable h hT hg hC hb (Ioo_subset_Ico_self ht) p (V t)
  · filter_upwards [Ioo_mem_nhdsLT hb.1] with t ht
    exact (continuousOn_const.mul (ordinary_continuous h hT hg hC hb ht p).neg.rexp).mono hsub
end LocalLimit

section TangentMetric
open ActionMinimum

lemma quad_near (hg : IsFlow g (Ico 0 T)) (hb : b ∈ Ioo 0 T)
    (p : M) {A : ℝ} (hA : 1 < A) :
    ∀ᶠ x in 𝓝 p, ∀ v : Model M,
      coordQuad (g b) p p v ≤ A * coordQuad (g b) p x v ∧
      coordQuad (g b) p x v ≤ A * coordQuad (g b) p p v := by
  let Q := coordQuad (g b) p
  have H : ∀ᶠ x in 𝓝 p, ∀ v ∈ Metric.sphere (0 : Model M) 1,
      Q p v < A * Q x v ∧ Q x v < A * Q p v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hn : v ≠ 0 := by
      intro e
      simp [e] at hv
    have hp : 0 < Q p v := coordQuad_pos _ (mem_extChartAt_source p) hn
    have hlt : Q p v < A * Q p v := by nlinarith
    have hc : ContinuousAt (fun z : M × Model M => Q z.1 z.2) (p,v) := by
      have he := (isOpen_extChartAt_source (I := M.model) p).mem_nhds (mem_extChartAt_source p)
      have hu := (continuousOn_coordQuad hg.1 p).continuousAt
        (prod_mem_nhds (prod_mem_nhds (Ico_mem_nhds hb.1 hb.2) he)
          (show univ ∈ 𝓝 v from univ_mem))
      exact hu.tendsto.comp ((show Continuous (fun z : M × Model M => ((b,z.1),z.2)) by fun_prop).tendsto (p,v))
    have hc' : ContinuousAt (fun z : M × Model M => Q p z.2) (p,v) :=
      hc.tendsto.comp ((show Continuous (fun z : M × Model M => (p,z.2)) by fun_prop).tendsto (p,v))
    exact (hc'.eventually_lt (continuousAt_const.mul hc) hlt).and
      (hc.eventually_lt (continuousAt_const.mul hc') hlt)
  filter_upwards [H] with x hx
  intro v
  by_cases hv : v = 0
  · simp [hv,coordQuad]
  have hn := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Model M) 1 := by
    simp [norm_smul,hn.ne']
  have hh := hx _ hu
  unfold Q at hh
  rw [coordQuad_smul,coordQuad_smul,mul_left_comm A,mul_left_comm A] at hh
  exact ⟨(lt_of_mul_lt_mul_left hh.1 (sq_nonneg _)).le,
    (lt_of_mul_lt_mul_left hh.2 (sq_nonneg _)).le⟩

lemma lower_by_increment (k : RiemannianMetric M) {c : ℝ → M} {A d : ℝ}
    (hc : CurveAC c Geometry.unitInterval) (h₀ : c 0 = p) (h₁ : c 1 = x)
    (hs : MapsTo c Geometry.unitInterval (extChartAt M.model p).source)
    (hb : ∀ r ∈ Geometry.unitInterval, ∀ v, coordQuad k p p v ≤ A * coordQuad k p (c r) v)
    (hv : ∀ r ∈ Geometry.unitInterval, speedSq k c Geometry.unitInterval r = d) :
    coordQuad k p p (extChartAt M.model p x - extChartAt M.model p p) ≤ A * d := by
  let e := extChartAt M.model p
  let z := e x - e p
  let V := ∑ i, z i • coordField p i p
  let w := fun r => components p (c r) (velocity c Geometry.unitInterval r)
  let L := dualCoord k p p V
  let J := Geometry.unitInterval
  have inc (i) : IntegrableOn (fun r => w r i) J ∧ (∫ r in J, w r i) = z i := by
    have H := chart_increment hc zero_le_one subset_rfl hs i
    dsimp only at H
    rw [h₀,h₁] at H
    exact H
  let f := fun r => ∑ i, L i * w r i
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun r => L i * w r i) (volume.restrict J) :=
    (inc i).1.integrable.const_mul _
  have he : (∫ r in J, f r) = k.g p V V := by
    unfold f
    rw [integral_finsetSum _ hi]
    simp_rw [integral_const_mul,fun i => (inc i).2]
    exact dualCoord_pair k p p V z
  have hle : ∀ r ∈ J, f r ≤ A*d/2 + k.g p V V/2 := by
    intro r hr
    have hu := hb r hr (w r)
    unfold w at hu
    rw [coordQuad_components k (hs hr)] at hu
    change coordQuad k p p (w r) ≤ A * speedSq k c Geometry.unitInterval r at hu
    rw [hv r hr] at hu
    exact sub_le_iff_le_add.mp ((dualCoord_bound k p p V (w r)).trans
      (div_le_div_of_nonneg_right hu (by norm_num)))
  have H := setIntegral_mono_on (show IntegrableOn f J from integrable_finsetSum _ hi)
    (show IntegrableOn (fun _ : ℝ => A*d/2 + k.g p V V/2) J from continuousOn_const.integrableOn_Icc)
    measurableSet_Icc hle
  rw [he] at H
  simp [J,Geometry.unitInterval] at H
  change k.g p V V ≤ A*d
  linarith

lemma line_bound (hg : IsFlow g (Ico 0 T)) (hb : b ∈ Ioo 0 T)
    (p : M) (v : Model M) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ s ∈ Icc (0:ℝ) 1,
      let e := extChartAt M.model p
      e p + s • v ∈ e.target ∧ coordQuad (g b) p (e.symm (e p + s • v)) v ≤ D) :
    let e := extChartAt M.model p
    (distance (g b) p (e.symm (e p + v))).toReal ^ 2 ≤ D := by
  intro e
  let q := fun r : ℝ => e p + r • v
  let c := e.symm ∘ q
  let I := Icc (0:ℝ) 1
  have hq : MapsTo q I e.target := fun _ hs => (hv _ hs).1
  have hd : ContDiff ℝ ∞ q := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hc := (contMDiffOn_extChartAt_symm p).comp hd.contMDiff.contMDiffOn hq
  have hcon := continuous_speedSq hg.1 (u := fun _ => b) continuousOn_const
    (fun _ _ => Ioo_subset_Ico_self hb) hc (uniqueDiffOn_Icc zero_lt_one)
  have hle := LengthGrowth.subpath_bound (g b) hc zero_le_one subset_rfl hcon
  have h₀ : c 0 = p := by simp [c,q,e]
  have h₁ : c 1 = e.symm (e p + v) := by simp [c,q]
  change (distance (g b) (c 0) (c 1)).toReal ≤ ∫ s in (0:ℝ)..1, Real.sqrt (speedSq (g b) c I s) at hle
  rw [h₀,h₁] at hle
  have hi : (∫ s in (0:ℝ)..1, Real.sqrt (speedSq (g b) c I s)) ≤
      ∫ _ : ℝ in (0:ℝ)..1, Real.sqrt D := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      ((hcon.sqrt.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable) intervalIntegrable_const
    intro s hs
    have hn : I ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have ha : c s ∈ e.source := e.map_target (hq (Ioo_subset_Icc_self hs))
    have he : e ∘ c =ᶠ[𝓝 s] q := by
      filter_upwards [hn] with u hu
      exact e.right_inv (hq hu)
    have hdq : deriv q s = v := by
      simpa only [one_smul] using (((hasDerivAt_id' s).smul_const v).const_add (e p)).deriv
    apply Real.sqrt_le_sqrt
    unfold speedSq
    rw [← coordQuad_components _ ha,velocity_components hn hc.continuousOn ha,he.deriv_eq,hdq]
    exact (hv s (Ioo_subset_Icc_self hs)).2
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hi
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg (hle.trans hi) 2).trans_eq (Real.sq_sqrt hD)

open private patch from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthLocalBounds

theorem distance_sandwich (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (hb : b ∈ Ioo 0 T) (p : M) {A : ℝ} (hA : 1 < A) :
    let e := extChartAt M.model p
    ∀ᶠ v in 𝓝 (0 : Model M),
      let x := e.symm (e p + v)
      let d := (distance (g b) p x).toReal
      x ∈ connectedComponent p ∧ e p + v ∈ e.target ∧
      coordQuad (g b) p p v ≤ A * d^2 ∧ d^2 ≤ A * coordQuad (g b) p p v := by
  intro e
  let Q := coordQuad (g b) p
  let U := e.source ∩ {x | ∀ v, Q p v ≤ A * Q x v ∧ Q x v ≤ A * Q p v}
  have hsrc := mem_extChartAt_source (I := M.model) p
  have hu : U ∈ 𝓝 p := inter_mem ((isOpen_extChartAt_source p).mem_nhds hsrc)
    (quad_near hg hb p hA)
  obtain ⟨δ,hδ,hsmall⟩ := small_energy_image h hg hb hu
  have he : e.symm (e p) = p := e.left_inv hsrc
  obtain ⟨r,hr,ht,_,_,_,hconn⟩ := patch h (e.map_source hsrc)
    (show e.symm (e p) ∈ connectedComponent p by rw [he]; exact mem_connectedComponent)
  have hv : ∀ᶠ v : Model M in 𝓝 0,
      e p + v ∈ Metric.closedBall (e p) r ∧ e.symm (e p + v) ∈ U := by
    have hh : Tendsto (fun v : Model M => e p + v) (𝓝 0) (𝓝 (e p)) := by
      simpa using! (continuous_const.add continuous_id : Continuous (fun v => e p + v)).tendsto 0
    exact hh.eventually (inter_mem (Metric.closedBall_mem_nhds _ hr)
      ((continuousAt_extChartAt_symm (I := M.model) p).preimage_mem_nhds (by rwa [he])))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hv
  have hlim : Tendsto (fun v => A * Q p v) (𝓝 0) (𝓝 0) := by
    have hz : Q p 0 = 0 := by simp [Q,coordQuad]
    have hh := (continuousOn_coordQuad hg.1 p).continuousAt (prod_mem_nhds
      (prod_mem_nhds (Ico_mem_nhds hb.1 hb.2) ((isOpen_extChartAt_source p).mem_nhds hsrc))
      (show univ ∈ 𝓝 (0 : Model M) from univ_mem))
    have hl : Tendsto (Q p) (𝓝 0) (𝓝 (Q p 0)) := hh.tendsto.comp
      ((show Continuous (fun v : Model M => ((b,p),v)) by fun_prop).tendsto 0)
    simpa [hz] using hl.const_mul A
  filter_upwards [Metric.ball_mem_nhds (0:Model M) hε,hlim.eventually (gt_mem_nhds hδ)] with v hv' hd
  let x := e.symm (e p + v)
  have hx : x ∈ connectedComponent p := hconn _ (hball hv').1
  have htgt := interior_subset (ht (hball hv').1)
  have hn : 0 ≤ Q p v := by
    by_cases heq : v = 0
    · simp [heq,Q,coordQuad]
    exact (coordQuad_pos _ hsrc heq).le
  have hupp := line_bound hg hb p v (mul_nonneg (zero_le_one.trans hA.le) hn) (by
    intro s hs
    have hmem : s • v ∈ Metric.ball (0 : Model M) ε := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      rw [Metric.mem_ball,dist_zero_right] at hv'
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hv'
    exact ⟨interior_subset (ht (hball hmem).1), ((hball hmem).2.2 v).2⟩)
  refine ⟨hx,htgt,?_,hupp⟩
  obtain ⟨D,hD,_,hric⟩ := GrowthContractions.contract M g T C h hT hg hC
  obtain ⟨_,_,hseg⟩ := GrowthIndex.segment M D h hD
  have hp := sub_pos.mpr hb.2
  obtain ⟨c,hc,h₀,h₁,hs,_⟩ := hseg (g b) _ (Real.sqrt_pos.mpr hp) (by
    rw [Real.sq_sqrt hp.le]; exact hric b (Ioo_subset_Ico_self hb)) p x hx
  have hi := continuous_speedSq hg.1 (u := fun _ => b) continuousOn_const
    (fun _ _ => Ioo_subset_Ico_self hb) hc (uniqueDiffOn_Icc zero_lt_one)
  have hE : rootEnergy (g b) 1 c = (distance (g b) p x).toReal ^ 2 := by
    unfold rootEnergy
    unfold Geometry.unitInterval at hs
    rw [setIntegral_congr_fun measurableSet_Icc (show EqOn _ (fun _ => _) _ from hs)]
    simp
  have hac := curveAC_of_smooth hc
  have hm := hsmall c h₀ hac hi.integrableOn_Icc (hE.trans_lt (hupp.trans_lt hd))
  have H := lower_by_increment (g b) hac h₀ h₁ (fun _ h => (hm h).1)
    (fun _ h w => ((hm h).2 w).1) hs
  have heq : extChartAt M.model p x = e p + v := e.right_inv htgt
  rw [heq,show e p + v - extChartAt M.model p p = v from add_sub_cancel_left _ _] at H
  exact H

theorem tangent_distance (h : Closed M) (hT : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hC : TypeIBound g T C) (hb : b ∈ Ioo 0 T) (p : M) (v : Model M) :
    let e := extChartAt M.model p
    Tendsto (fun r : ℝ => (distance (g b) p (e.symm (e p + r • v))).toReal ^ 2 / r^2)
      (𝓝[>] 0) (𝓝 (coordQuad (g b) p p v)) := by
  intro e
  let Q := coordQuad (g b) p p v
  let F := fun r : ℝ => (distance (g b) p (e.symm (e p + r • v))).toReal ^ 2 / r^2
  have hv : Tendsto (fun r : ℝ => r • v) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).smul (tendsto_const_nhds (x := v))
  have H (A : ℝ) (ha : 1 < A) : ∀ᶠ r in 𝓝[>] (0:ℝ), Q / A ≤ F r ∧ F r ≤ A * Q := by
    filter_upwards [hv.eventually (distance_sandwich h hT hg hC hb p ha),
      self_mem_nhdsWithin] with r hr hr'
    have hp : 0 < r := hr'
    obtain ⟨_,_,hl,hu⟩ := hr
    rw [coordQuad_smul] at hl hu
    dsimp only [Q,F]
    constructor
    · rw [div_le_div_iff₀ (zero_lt_one.trans ha) (sq_pos_of_pos hp)]
      linarith only [hl]
    · rw [div_le_iff₀ (sq_pos_of_pos hp)]
      linarith only [hu]
  have hd : Tendsto (fun A => Q/A) (𝓝[>] (1:ℝ)) (𝓝 Q) := by
    simpa using! (tendsto_const_nhds (x := Q)).div
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1)) one_ne_zero
  have hm : Tendsto (fun A => A*Q) (𝓝[>] (1:ℝ)) (𝓝 Q) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1)).mul_const Q
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨A,hA,he⟩ := ((show ∀ᶠ A : ℝ in 𝓝[>] 1, 1 < A from self_mem_nhdsWithin).and (hd.eventually (lt_mem_nhds hl))).exists
    exact (H A hA).mono fun _ hh => lt_of_lt_of_le he hh.1
  · intro u hu
    obtain ⟨A,hA,he⟩ := ((show ∀ᶠ A : ℝ in 𝓝[>] 1, 1 < A from self_mem_nhdsWithin).and (hm.eventually (gt_mem_nhds hu))).exists
    exact (H A hA).mono fun _ hh => lt_of_le_of_lt hh.2 he

open private adapted from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GrowthContractions
open private exists_coordFrame from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum

lemma normalized_coordinates (k : RiemannianMetric M) (V : Volume k) (p : M) :
    ∃ L : Model M ≃L[ℝ] Model M,
      |L.toContinuousLinearMap.det| * OrdinaryLocalizedHeat.gramRoot k p p = 1 ∧
      ∀ v, coordQuad k p p (L v) = radiusSq v := by
  obtain ⟨B,hB⟩ := exists_coordFrame p p (mem_extChartAt_source p)
  obtain ⟨E,hE,_⟩ := adapted (basis p) (k.g p) (k.symm p) (k.positive p) 0
  let L := (E.equivFun.symm.trans B.equivFun).toContinuousLinearEquiv
  refine ⟨L,?_,?_⟩
  · have he : gram k p E = 1 := by
      ext i j
      exact (hE i j).trans Matrix.one_apply.symm
    have hu : V.density.value p E = 1 := by
      rw [V.metric,volumeDensity,he,Matrix.det_one,Real.sqrt_one]
    let b := Pi.basisFun ℝ (Fin M.dim)
    have hm : LinearMap.toMatrix b b L.toContinuousLinearMap.toLinearMap = B.toMatrix E := by
      ext i j
      rw [LinearMap.toMatrix_apply,Module.Basis.toMatrix_apply]
      have hx : E.equivFun.symm (b j) = E j := by
        apply E.equivFun.injective
        rw [E.equivFun.apply_symm_apply]
        ext l
        simp [b,Pi.single_apply,eq_comm]
      change (b.repr (B.equivFun (E.equivFun.symm (b j)))) i = _
      rw [hx]
      rfl
    have hd : L.toContinuousLinearMap.det = (B.toMatrix E).det := by
      rw [← hm,LinearMap.det_toMatrix]
    rw [hd,chartVolume_frame k hB,← V.metric,← V.density.change p B E]
    exact hu
  intro v
  have hz : (∑ i, L v i • coordField p i p) = ∑ i, v i • E i := by
    simp_rw [← hB]
    rw [← Module.Basis.equivFun_symm_apply, ← Module.Basis.equivFun_symm_apply]
    exact B.equivFun.symm_apply_apply _
  unfold coordQuad
  rw [hz]
  simp [map_sum,LinearMap.sum_apply,LinearMap.smul_apply,hE,radiusSq,pow_two]
end TangentMetric

section ChartLimit
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma chart_integral {k : RiemannianMetric M} (V : Volume k) (p : M)
    {S : Set (Model M)} (hs : IsCompact S) (ht : S ⊆ (extChartAt M.model p).target)
    (F : M → ℝ) (hc : ContinuousOn F ((extChartAt M.model p).symm '' S)) :
    let e := extChartAt M.model p
    (∫ x in e.symm '' S, F x ∂V.measure.μ) =
      ∫ y in S, OrdinaryLocalizedHeat.gramRoot k p (e.symm y) * F (e.symm y) := by
  intro e
  let U := e.symm '' S
  have hu : MeasurableSet U :=
    (hs.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono ht)).measurableSet
  have he : U = e ⁻¹' S ∩ e.source := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨show e (e.symm y) ∈ S by rwa [e.right_inv (ht hy)],e.map_target (ht hy)⟩
    · exact fun hx => ⟨e x,hx.1,e.left_inv hx.2⟩
  have hsub : U ⊆ e.source := he ▸ inter_subset_right
  have hm := (continuousOn_extChartAt (I := M.model) p).aemeasurable (μ := V.measure.μ)
    (isOpen_extChartAt_source p).measurableSet
  have hn := ((continuousOn_extChartAt (I := M.model) p).mono hsub).aemeasurable
    (μ := V.measure.μ) hu
  let r := fun y => ENNReal.ofReal (OrdinaryLocalizedHeat.gramRoot k p (e.symm y))
  have hmap : Measure.map e (V.measure.μ.restrict U) =
      (volume.restrict S).withDensity r := by
    have H : Measure.map e (V.measure.μ.restrict U) =
        (Measure.map e (V.measure.μ.restrict e.source)).restrict S := by
      ext D hd
      rw [Measure.map_apply_of_aemeasurable hn hd,Measure.restrict_apply' hu,
        Measure.restrict_apply hd,Measure.map_apply_of_aemeasurable hm (hd.inter hs.measurableSet),
        Measure.restrict_apply' (isOpen_extChartAt_source p).measurableSet, he,preimage_inter,
        inter_assoc]
    rw [H,V.measure.formula p,restrict_withDensity hs.measurableSet,
      Measure.restrict_restrict_of_subset ht]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
    exact congrArg ENNReal.ofReal (rho_chart V (e.map_target (ht hy)))
  have ha : AEStronglyMeasurable (F ∘ e.symm) (Measure.map e (V.measure.μ.restrict U)) := by
    rw [hmap]
    exact ((hc.comp ((continuousOn_extChartAt_symm p).mono ht)
      (mapsTo_image _ _)).aestronglyMeasurable hs.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
  have hr : AEMeasurable r (volume.restrict S) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (((gramRoot_slice k p).comp (continuousOn_extChartAt_symm p)
        e.mapsTo_symm).mono ht)).aemeasurable hs.measurableSet
  refine Eq.trans ?_ ((integral_map hn ha).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hu] with x hx
    exact congrArg F (e.left_inv (hsub hx)).symm
  rw [hmap]
  refine (integral_withDensity_eq_integral_toReal_smul₀ hr
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
  exact congrArg (· * F (e.symm y)) (ENNReal.toReal_ofReal (chartVolume_pos k
    (e.map_target (ht hy))).le)

set_option maxHeartbeats 1800000 in
theorem initial : Specs.IndexGeometry.GEO12.OrdinaryDensity.initial := by
  classical
  intro M g T C h hT hg hC b p hb V
  obtain ⟨L,hL,hq⟩ := normalized_coordinates (g b) (V b) p
  let e := extChartAt M.model p
  let f : Model M → Model M := fun y => e p + L y
  have hf : Continuous f := continuous_const.add L.continuous
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  obtain ⟨ε,hε,hK⟩ := Metric.mem_nhds_iff.mp
    (hl.eventually (distance_sandwich h hT hg hC hb p (A := 2) one_lt_two))
  let K := Metric.closedBall (0 : Model M) (ε/2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hn : K ∈ 𝓝 (0 : Model M) := Metric.closedBall_mem_nhds _ (half_pos hε)
  have h0 : (0 : Model M) ∈ K := mem_of_mem_nhds hn
  have H (y) (hy : y ∈ K) : e.symm (f y) ∈ connectedComponent p ∧ f y ∈ e.target ∧
      radiusSq y / 2 ≤ (distance (g b) p (e.symm (f y))).toReal ^ 2 := by
    obtain ⟨ha,hd,he,_⟩ := hK (Metric.closedBall_subset_ball (half_lt_self hε) hy)
    rw [hq] at he
    exact ⟨ha,hd,(div_le_iff₀' zero_lt_two).mpr he⟩
  have hs := hk.image hf
  have ht : f '' K ⊆ e.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact (H y hy).2.1
  let U := e.symm '' (f '' K)
  have hU : MeasurableSet U :=
    (hs.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono ht)).measurableSet
  have hsub : U ⊆ connectedComponent p := by
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact (H y hy).1
  have hp : e.source ∈ 𝓝 p := (isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)
  have hu : U ∈ 𝓝 p := by
    have ha : ContinuousAt e p := (continuousOn_extChartAt p).continuousAt hp
    have hd : Tendsto (fun x => L.symm (e x - e p)) (𝓝 p) (𝓝 0) := by
      have hd : ContinuousAt (fun x => L.symm (e x - e p)) p :=
        L.symm.continuous.continuousAt.comp (ha.sub continuousAt_const)
      simpa only [sub_self,map_zero] using hd.tendsto
    filter_upwards [hp, hd hn] with x hx hy
    exact ⟨e x,⟨_,hy,by simp [f]⟩,e.left_inv hx⟩
  let X := K.piecewise (fun y => e.symm (f y)) (fun _ => p)
  have hX (y) (hy : y ∈ K) : X y = e.symm (f y) := piecewise_eq_of_mem _ _ _ hy
  have hX0 : X 0 = p := by
    rw [hX _ h0, show f 0 = e p by simp [f], e.left_inv (mem_of_mem_nhds hp)]
  have hx : ContinuousOn X K :=
    (((continuousOn_extChartAt_symm p).mono ht).comp hf.continuousOn (mapsTo_image _ _)).congr hX
  have hx' : ContinuousOn X Kᶜ :=
    (continuousOn_const (c := p)).congr fun y hy => piecewise_eq_of_notMem _ _ _ hy
  have hxu : MapsTo X K U := fun y hy => by rw [hX _ hy]; exact ⟨_,⟨_,hy,rfl⟩,rfl⟩
  have hxs : MapsTo X K e.source := by
    intro y hy
    rw [hX _ hy]
    exact e.map_target (H y hy).2.1
  let D := |L.toContinuousLinearMap.det|
  let R := fun t y => D * OrdinaryLocalizedHeat.gramRoot (g t) p (X y)
  let J := fun t => K.indicator (R t)
  have hr : ContinuousOn (Function.uncurry R) (Ico 0 T ×ˢ K) :=
    continuousOn_const.mul ((chartVolume_continuous hg.1 p).comp
      (continuousOn_fst.prodMk (hx.comp continuousOn_snd (fun _ hz => hz.2)))
      (fun _ hz => ⟨hz.1,hxs hz.2⟩))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn
    (hr.mono (prod_mono (show Icc 0 b ⊆ Ico 0 T from fun _ hz =>
      ⟨hz.1,hz.2.trans_lt hb.2⟩) Subset.rfl))
  refine initial_of_coordinates h hT hg hC hb V U hu hU hsub X J
    (le_max_left 1 B) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards with t F hF
    rw [chart_integral (V t) p hs ht F hF]
    have hinj : InjOn f K := fun _ _ _ _ he => L.injective (add_left_cancel he)
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hk.measurableSet (f := f)
      (f' := fun _ => L.toContinuousLinearMap)
      (fun y _ => (L.toContinuousLinearMap.hasFDerivAt.const_add (e p)).hasFDerivWithinAt)
      hinj]
    have he : (fun y => F (X y) * J t y) =
        K.indicator (fun y => F (X y) * R t y) := by
      ext y
      by_cases hy : y ∈ K <;> simp [J,hy]
    rw [he,integral_indicator hk.measurableSet]
    apply setIntegral_congr_fun hk.measurableSet
    intro y hy
    dsimp only [R,D]
    rw [hX y hy,smul_eq_mul]
    ring
  · filter_upwards [Ioo_mem_nhdsLT hb.1] with t ht'
    have hc := ordinary_continuous h hT hg hC hb ht' p
    constructor
    · have hm := (hc.comp hx (fun _ hy => hsub (hxu hy))).measurable_piecewise
        (hc.comp hx' (fun y hy => by
          rw [show X y = p from piecewise_eq_of_notMem _ _ _ hy]
          exact mem_connectedComponent)) hk.measurableSet
      simpa using hm
    · have hm : ContinuousOn (R t) K :=
        continuousOn_const.mul ((gramRoot_slice (g t) p).comp hx hxs)
      exact hm.measurable_piecewise (continuousOn_const (c := (0:ℝ))) hk.measurableSet
  · apply (hr.continuousAt (prod_mem_nhds (Ico_mem_nhds hb.1 hb.2) hn)).congr
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hn] with z hz
    exact (indicator_of_mem (show z.2 ∈ K from hz) (R z.1)).symm
  · simp only [J,indicator_of_mem h0,R,hX0]
    exact hL
  · filter_upwards [Ioo_mem_nhdsLT hb.1] with t ht' y
    by_cases hy : y ∈ K
    · rw [show J t y = R t y from indicator_of_mem hy _]
      refine ⟨le_trans ?_ (le_max_right _ _),fun _ => ⟨hxu hy,?_⟩⟩
      · exact hB (t,y) ⟨Ioo_subset_Icc_self ht',hy⟩
      · rw [hX _ hy]
        exact (H _ hy).2.2
    · simp [J,hy,show (0:ℝ) ≤ max 1 B from zero_le_one.trans (le_max_left _ _)]
  · intro y
    have Ht := tangent_distance h hT hg hC hb p (L y)
    rw [hq] at Ht
    have hv : Tendsto (fun r : ℝ => r • y) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).smul (tendsto_const_nhds (x := y))
    apply Ht.congr'
    filter_upwards [hv hn] with r hr'
    rw [hX _ hr']
    simp only [f,map_smul,e]
end ChartLimit

section SupportControl
open scoped NNReal
lemma touching_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f u : E → ℝ} {x : E} {K : ℝ≥0} {S : Set E} (hs : S ∈ 𝓝 x)
    (hl : LipschitzOnWith K u S) (hf : DifferentiableAt ℝ f x)
    (he : f x = u x) (ht : ∀ᶠ y in 𝓝 x, u y ≤ f y) (v : E) :
    |fderiv ℝ f x v| ≤ K * ‖v‖ := by
  have H (w : E) : -(K * ‖w‖) ≤ fderiv ℝ f x w := by
    have hh : Tendsto (fun r : ℝ => x + r • w) (𝓝[>] 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add
        ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).smul (tendsto_const_nhds (x := w)))
    apply ge_of_tendsto ((hf.hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero_right)
    filter_upwards [hh hs, hh.eventually ht, self_mem_nhdsWithin] with r hr hu hp
    have hrp : 0 < r := hp
    have h := hl.dist_le_mul _ (mem_of_mem_nhds hs) _ hr
    rw [Real.dist_eq,dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hrp] at h
    rw [smul_eq_mul,le_inv_mul_iff₀ hrp,he]
    linarith only [hu, (le_abs_self _).trans h]
  refine abs_le.mpr ⟨H v,?_⟩
  simpa using H (-v)

open SupportDistribution in
lemma supports_of_contact_bounds {m n : ℕ} {U : Set (Domain m n)} {G : MetricField m n}
    {u B : Domain m n → ℝ} (ho : IsOpen U) (hu : LocallyLipschitzOn U u)
    (hlocal : ∀ z ∈ U, ∃ C : ℝ, ∀ᶠ w in 𝓝 z, w ∈ U →
      ∃ f : V n → ℝ, touches u w f ∧ (∀ᶠ y in 𝓝 w.2, ContDiffAt ℝ ∞ f y) ∧
        ∀ i j, |dx (fun y => dx f y j) w.2 i| ≤
          C + ∑ k, C * |dx f w.2 k|)
    (hae : ∀ᵐ z ∂volume.restrict U, ∃ f : V n → ℝ,
      touches u z f ∧ ContDiffAt ℝ ∞ f z.2 ∧ traceHess G f z ≤ B z) :
    supports U G u B := by
  refine ⟨?_,hae⟩
  intro z hz
  obtain ⟨C,hC⟩ := hlocal z hz
  obtain ⟨K,S,hS,hK⟩ := hu hz
  rw [ho.nhdsWithin_eq hz] at hS
  let A := C + ∑ k : Fin n, |C| * (K * ‖e k‖)
  refine ⟨_, inter_mem (interior_mem_nhds.mpr hS) hC,A+1,?_⟩
  rintro w ⟨⟨hw,hw'⟩,hwu⟩
  obtain ⟨f,ht,hfs,hb⟩ := hw' hwu
  have hf := hfs.self_of_nhds
  have hc : Continuous (fun y : V n => (w.1,y)) := continuous_const.prodMk continuous_id
  have hs : {y : V n | (w.1,y) ∈ S} ∈ 𝓝 w.2 :=
    (hc.tendsto w.2) (mem_interior_iff_mem_nhds.mp hw)
  have hl : LipschitzOnWith K (slice u w.1) {y | (w.1,y) ∈ S} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [slice,Prod.dist_eq] using hK.dist_le_mul (w.1,x) hx (w.1,y) hy
  have hd (k : Fin n) : |dx f w.2 k| ≤ K * ‖e k‖ :=
    touching_derivative hs hl (hf.differentiableAt (by simp)) ht.1 ht.2 _
  have he (i j : Fin n) : ∀ᶠ y in 𝓝 w.2, |dx (fun x => dx f x j) y i| ≤ A+1 := by
    have hlt : |dx (fun x => dx f x j) w.2 i| < A+1 := by
      refine lt_of_le_of_lt ((hb i j).trans ?_) (lt_add_one A)
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul (le_abs_self _) (hd k) (abs_nonneg _) (abs_nonneg _)
    have hj : ContDiffAt ℝ 1 (fun x => dx f x j) w.2 :=
      (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hi : ContinuousAt (fun y => |dx (fun x => dx f x j) y i|) w.2 :=
      ((hj.fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt.abs
    exact (hi.eventually (gt_mem_nhds hlt)).mono fun _ h => le_of_lt h
  refine ⟨f,ht,?_⟩
  filter_upwards [hfs,eventually_all.mpr (fun i =>
    eventually_all.mpr (he i))] with y hy hy'
  exact ⟨hy,hy'⟩
end SupportControl

section WeakChart
open SupportDistribution
variable {m n : ℕ} {U : Set (Domain m n)} {G : MetricField m n}
  {u v : Domain m n → ℝ}

structure Controlled (U : Set (Domain m n)) (u : Domain m n → ℝ) : Prop where
  meas : AEStronglyMeasurable u (volume.restrict U)
  bound : ∀ z ∈ U, ∃ C : ℝ, ∀ᶠ w in 𝓝 z, |u w| ≤ C

lemma controlled_cont (ho : IsOpen U) (hu : ContinuousOn u U) : Controlled U u := by
  refine ⟨hu.aestronglyMeasurable ho.measurableSet,fun z hz => ⟨|u z|+1,?_⟩⟩
  exact (((hu.continuousAt (ho.mem_nhds hz)).abs).eventually
    (gt_mem_nhds (lt_add_one _))).mono fun _ hw => le_of_lt hw

lemma Controlled.add (hu : Controlled U u) (hv : Controlled U v) :
    Controlled U (fun z => u z + v z) := by
  refine ⟨hu.meas.add hv.meas,?_⟩
  intro z hz
  obtain ⟨A,ha⟩ := hu.bound z hz
  obtain ⟨B,hb⟩ := hv.bound z hz
  exact ⟨A+B,(ha.and hb).mono fun _ h => (abs_add_le _ _).trans (add_le_add h.1 h.2)⟩

lemma Controlled.mul (hu : Controlled U u) (hv : Controlled U v) :
    Controlled U (fun z => u z * v z) := by
  refine ⟨hu.meas.mul hv.meas,?_⟩
  intro z hz
  obtain ⟨A,ha⟩ := hu.bound z hz
  obtain ⟨B,hb⟩ := hv.bound z hz
  refine ⟨A*B,?_⟩
  filter_upwards [ha,hb] with w hw hw'
  rw [abs_mul]
  exact mul_le_mul hw hw' (abs_nonneg _) ((abs_nonneg _).trans hw)

lemma controlled_sum {ι : Type*} (ho : IsOpen U) (s : Finset ι)
    {f : ι → Domain m n → ℝ} (hf : ∀ i, Controlled U (f i)) :
    Controlled U (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (controlled_cont ho (continuousOn_const (c := (0:ℝ))))
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (hf i).add ih

lemma controlled_dx (ho : IsOpen U) (hu : LocallyLipschitzOn U u) (i : Fin n) :
    Controlled U (fun z => dx (slice u z.1) z.2 i) := by
  constructor
  · refine (measurable_fderiv_apply_const ℝ u (0,e i)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_diff ho hu] with z hz
    exact (dx_slice hz i).symm
  intro z hz
  obtain ⟨K,S,hS,hK⟩ := hu hz
  rw [ho.nhdsWithin_eq hz] at hS
  refine ⟨K * ‖e i‖,?_⟩
  filter_upwards [interior_mem_nhds.mpr hS] with w hw
  have hc : Continuous (fun y : V n => (w.1,y)) := continuous_const.prodMk continuous_id
  have hs : {y : V n | (w.1,y) ∈ S} ∈ 𝓝 w.2 :=
    (hc.tendsto w.2) (mem_interior_iff_mem_nhds.mp hw)
  have hl : LipschitzOnWith K (slice u w.1) {y | (w.1,y) ∈ S} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [slice,Prod.dist_eq] using hK.dist_le_mul (w.1,x) hx (w.1,y) hy
  exact ((fderiv ℝ (slice u w.1) w.2).le_of_opNorm_le
    (norm_fderiv_le_of_lipschitzOn ℝ hs hl) (e i))

lemma inv_cont (hg : Regular U G) (i j : Fin n) :
    ContinuousOn (fun z => (G z)⁻¹ i j) U := by
  intro z hz
  have hc : ContinuousAt G z := continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b =>
    ((hg.2.2 a b).contDiffAt (hg.1.mem_nhds hz)).continuousAt
  have hi : ContinuousAt (fun y => (G y)⁻¹) z := by
    apply (continuousAt_matrix_inv (G z) _).comp hc
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hg.2.1 z hz).det_pos.ne'
  exact (continuousAt_pi.mp (continuousAt_pi.mp hi i) j).continuousWithinAt

lemma controlled_pair (hg : Regular U G) (hu : LocallyLipschitzOn U u)
    (hv : LocallyLipschitzOn U v) : Controlled U (SupportDistribution.pairing G u v) :=
  controlled_sum hg.1 _ fun i => controlled_sum hg.1 _ fun j =>
    ((controlled_cont hg.1 (inv_cont hg i j)).mul (controlled_dx hg.1 hu i)).mul
      (controlled_dx hg.1 hv j)

lemma Controlled.integrable {K : Set (Domain m n)} (hu : Controlled U u)
    (hk : IsCompact K) (hs : K ⊆ U) (hz : ∀ z ∉ K, u z = 0) : IntegrableOn u U := by
  obtain ⟨B,hB⟩ := compact_bounded hk (b := u) fun z h => hu.bound z (hs h)
  have hi : IntegrableOn u K := by
    refine IntegrableOn.of_bound hk.measure_lt_top
      (hu.meas.mono_measure (Measure.restrict_mono hs le_rfl)) B ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with z h
    exact hB z h
  have hf : Function.support u ⊆ K := fun z h => by_contra fun h' => h (hz z h')
  exact ((integrableOn_iff_integrable_of_support_subset hf).mp hi).integrableOn

lemma pair_zero {z : Domain m n} (hz : z ∉ tsupport v) : SupportDistribution.pairing G u v z = 0 := by
  have h : slice v z.1 =ᶠ[𝓝 z.2] fun _ => 0 := by
    have ht := (continuous_const.prodMk continuous_id :
      Continuous (fun y : V n => (z.1,y))).tendsto z.2
    exact ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)
  have he : fderiv ℝ (slice v z.1) z.2 = 0 := by rw [h.fderiv_eq]; simp
  simp [SupportDistribution.pairing,dx,he]

lemma distribution_nonneg (hg : Regular U G) (hu : LocallyLipschitzOn U u)
    {B : Domain m n → ℝ} (hb : Controlled U B) (hs : supports U G u B)
    (hv : test U v) (hpos : ∀ z ∈ U, 0 ≤ v z)
    {F : Domain m n → ℝ} (hf : ∀ᵐ z ∂volume.restrict U,
      F z = (2 * B z * v z + 2 * SupportDistribution.pairing G u v z) * SupportDistribution.density G z) :
    IntegrableOn F U ∧ 0 ≤ ∫ z in U, F z := by
  let R := SupportDistribution.density G
  have hr : Controlled U R := controlled_cont hg.1 (density_cont hg Subset.rfl)
  have hi : IntegrableOn (fun z => B z * v z * R z) U := by
    apply ((hb.mul (controlled_cont hg.1 hv.2.2.continuousOn)).mul hr).integrable hv.1 hv.2.1
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hj : IntegrableOn (fun z => -(SupportDistribution.pairing G u v z) * R z) U := by
    have h := ((controlled_pair hg hu hv.2.2).mul hr).integrable hv.1 hv.2.1
      (fun z hz => by rw [pair_zero hz,zero_mul])
    simp only [neg_mul]
    exact h.neg
  have he : F =ᵐ[volume.restrict U] fun z =>
      2 * (B z * v z * R z - -(SupportDistribution.pairing G u v z) * R z) := by
    filter_upwards [hf] with z hz
    rw [hz]
    unfold R
    ring
  refine ⟨(((hi.sub hj).const_mul (2:ℝ)).congr he.symm),?_⟩
  rw [integral_congr_ae he,integral_const_mul,integral_sub hi hj]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr
    (distribution U G hg u B hu hb.meas hb.bound hs v hv hpos))

def unpackTime (n : ℕ) : Domain 1 n ≃L[ℝ] ℝ × V n :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).prodCongr (.refl ℝ _)

lemma unpack_volume (n : ℕ) : MeasurePreserving (unpackTime n) volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).prod (MeasurePreserving.id volume)

lemma unpack_embedding (n : ℕ) : MeasurableEmbedding (unpackTime n) :=
  (unpackTime n).toHomeomorph.toMeasurableEquiv.measurableEmbedding

lemma unpack_lip {S : Set (ℝ × V n)} (ho : IsOpen S)
    {f : ℝ × V n → ℝ} (hf : LocallyLipschitzOn S f) :
    LocallyLipschitzOn (unpackTime n ⁻¹' S) (f ∘ unpackTime n) := by
  intro z hz
  obtain ⟨K,W,hw,hK⟩ := hf (show unpackTime n z ∈ S from hz)
  rw [ho.nhdsWithin_eq hz] at hw
  exact ⟨_,unpackTime n ⁻¹' W,mem_nhdsWithin_of_mem_nhds
    ((unpackTime n).continuous.continuousAt hw),
    hK.comp (unpackTime n).toContinuousLinearMap.lipschitzWith.lipschitzOnWith (fun _ h => h)⟩

lemma unpack_test {S : Set (ℝ × V n)} (ho : IsOpen S)
    {f : ℝ × V n → ℝ} (hf : LocallyLipschitzOn S f)
    (hk : HasCompactSupport (S.indicator f)) (hs : tsupport (S.indicator f) ⊆ S) :
    test (unpackTime n ⁻¹' S) (S.indicator f ∘ unpackTime n) := by
  have he : tsupport (S.indicator f ∘ unpackTime n) =
      unpackTime n ⁻¹' tsupport (S.indicator f) :=
    tsupport_comp_eq_preimage _ (unpackTime n).toHomeomorph
  refine ⟨show IsCompact _ from he.symm ▸
    ((unpackTime n).toHomeomorph.isCompact_preimage.mpr hk),he.symm ▸ preimage_mono hs,
    unpack_lip ho ?_⟩
  intro x hx
  obtain ⟨C,W,hw,hC⟩ := hf hx
  refine ⟨C,W ∩ S, inter_mem hw self_mem_nhdsWithin,?_⟩
  intro y hy z hz
  rw [indicator_of_mem hy.2, indicator_of_mem hz.2]
  exact hC hy.1 hz.1

lemma unpack_nonneg {S : Set (ℝ × V n)} (ho : IsOpen S) {F : ℝ × V n → ℝ}
    (h : IntegrableOn (F ∘ unpackTime n) (unpackTime n ⁻¹' S) ∧
      0 ≤ ∫ z in unpackTime n ⁻¹' S, F (unpackTime n z)) :
    IntegrableOn F S ∧ 0 ≤ ∫ z in S, F z := by
  have hv := (unpack_volume n).restrict_preimage ho.measurableSet
  exact ⟨(hv.integrable_comp_emb (unpack_embedding n)).mp h.1,
    h.2.trans_eq (hv.integral_comp (unpack_embedding n) F)⟩

lemma controlled_rhs (hg : Regular U G) (hu : LocallyLipschitzOn U u)
    (hv : ContinuousOn v U) :
    Controlled U (fun z => (SupportDistribution.pairing G u u z + v z) / 2) := by
  simp only [div_eq_mul_inv]
  exact ((controlled_pair hg hu hu).add (controlled_cont hg.1 hv)).mul
    (controlled_cont hg.1 continuousOn_const)

end WeakChart

section TraceAssembly
open SupportDistribution OrdinaryChartCalculus OrdinaryChartSupports

/-- The zero extension of a chart test has the same spatial differential in the
open patch as the original test. -/
lemma pairing_restrict {m n : ℕ} {U : Set (Domain m n)} {G : MetricField m n}
    {u v w : Domain m n → ℝ} (ho : IsOpen U) (he : EqOn v w U)
    {z : Domain m n} (hz : z ∈ U) :
    SupportDistribution.pairing G u v z = SupportDistribution.pairing G u w z := by
  have h : slice v z.1 =ᶠ[𝓝 z.2] slice w z.1 := by
    have ht : Continuous (fun y : V n => (z.1,y)) := continuous_const.prodMk continuous_id
    filter_upwards [(ht.tendsto z.2) (ho.mem_nhds hz)] with y hy
    exact he hy
  unfold SupportDistribution.pairing dx
  rw [h.fderiv_eq]

lemma trace_at (h : Closed M) {z : Domain 1 M.dim} (hz : z ∈ patch p a b)
    {φ : ℝ → M → ℝ}
    (hu : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (ordinary g b p (z.1 0))
      ((extChartAt M.model a).symm z.2))
    (hv : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (φ (z.1 0))
      ((extChartAt M.model a).symm z.2)) :
    let t := z.1 0
    let x := (extChartAt M.model a).symm z.2
    let l := ordinary g b p
    let G := field g a
    let u := lift a l
    let v := (region p a b).indicator (chartPull a φ) ∘ unpackTime M.dim
    (gradSq (g t) (l t) x - scalar (g t) x + (M.dim - l t x) / (b-t)) * φ t x +
      2 * d (φ t) x (gradient (g t) (l t) x) =
      2 * ((SupportDistribution.pairing G u u z + remainder g b p a z) / 2) * v z + 2 * SupportDistribution.pairing G u v z := by
  intro t x l G u v
  have he : EqOn v (lift a φ) (patch p a b) := by
    intro w hw
    exact indicator_of_mem (show unpackTime M.dim w ∈ region p a b from hw) _
  have hp : SupportDistribution.pairing G u v z = d (φ t) x (gradient (g t) (l t) x) :=
    (pairing_restrict (patch_open h p a b) he hz).trans
      (pairing_eq g a z h hz.2.1 l φ hu hv)
  have hq : SupportDistribution.pairing G u u z = gradSq (g t) (l t) x :=
    (pairing_eq g a z h hz.2.1 l l hu hu).trans (dual _ _ _ _).symm
  rw [hp,hq,show v z = φ t x from he hz]
  change _ = 2 * ((gradSq (g t) (l t) x +
    (-scalar (g t) x + (M.dim - l t x) / (b-t))) / 2) * φ t x + _
  ring

set_option maxHeartbeats 800000 in
theorem trace : Specs.IndexGeometry.GEO12.OrdinaryDensity.trace := by
  intro M g T C h hT hg hC b p hb a φ hφ
  have hgeom : Geometric M g T b p := fun _ _ hr =>
    regular_support ActionMinimum.attainment Support.LengthTrace.support h hg hr
  have hreg := OrdinaryChartCalculus.regular M g T C h hT hg hC b p hb a
  obtain ⟨hloc,hr,hae⟩ := contacts M g T C h hT hg hC b p hb hgeom a
  have ho : IsOpen (region p a b) := by
    exact (unpackTime M.dim).toHomeomorph.isOpen_preimage.mp hreg.1
  have hl : LocallyLipschitzOn (region p a b) (pull g b p a) := by
    intro z hz
    obtain ⟨W,hw,K,hK⟩ := LengthFirst.localUniform M g T C h hT hg hC p a b hb z hz
    exact ⟨K,W,mem_nhdsWithin_of_mem_nhds hw,hK b ⟨le_rfl,hb.2⟩⟩
  have hu : LocallyLipschitzOn (patch p a b) (lift a (ordinary g b p)) := unpack_lip ho hl
  have hc := controlled_rhs hreg hu hr
  have hs := supports_of_contact_bounds (G := field g a) hreg.1 hu hloc hae
  let v := (region p a b).indicator (chartPull a φ) ∘ unpackTime M.dim
  have hv : test (patch p a b) v := unpack_test ho hφ.2.2.1 hφ.1 hφ.2.1
  have hpos : ∀ z ∈ patch p a b, 0 ≤ v z := by
    intro z hz
    have hw : unpackTime M.dim z ∈ region p a b := hz
    exact (hφ.2.2.2 _ hw).trans_eq (indicator_of_mem hw _).symm
  unfold WeakNonneg
  apply unpack_nonneg ho
  refine distribution_nonneg hreg hu hc hs hv hpos ?_
  obtain ⟨_,_,hfirst⟩ := LengthFirst.firstVariation M g T C h hT hg hC
  have hmap := ((unpack_volume M.dim).restrict_preimage ho.measurableSet).quasiMeasurePreserving
  filter_upwards [hmap.ae ((hfirst b p hb).2 a),hmap.ae (test_ae hφ ho),
    ae_restrict_mem hreg.1.measurableSet] with z hz hz' hzu
  exact congrArg (· * SupportDistribution.density (field g a) z)
    (trace_at (g := g) (φ := φ) h (z := z) hzu hz.2.1 hz')
end TraceAssembly

theorem heat : Specs.IndexGeometry.GEO12.OrdinaryDensity.heat :=
  conjugate_of_trace trace

section MassAssembly
open OrdinaryLocalizedHeat

lemma ratio_derivative (V : ∀ t, Volume (g t)) (hg : IsFlow g (Ico 0 T))
    (hb : b ∈ Ioo 0 T) (ht : t ∈ Ioo 0 b) (x : M) :
    HasDerivAt (fun u => ratio g b u x) (-scalar (g t) x * ratio g b t x) t := by
  have hx := mem_extChartAt_source (I := M.model) x
  have he (u) : ratio g b u x = OrdinaryLocalizedHeat.gramRoot (g u) x x / OrdinaryLocalizedHeat.gramRoot (g b) x x :=
    chartVolume_ratio (V u) (V b) hx
  have ht' : t ∈ Ioo 0 T := ⟨ht.1,ht.2.trans hb.2⟩
  have hh := (chartVolume_derivative hg (Ioo_subset_Ico_self ht') hx).hasDerivAt
    (Ico_mem_nhds ht'.1 ht'.2)
  simp_rw [he]
  rw [← mul_div_assoc]
  exact hh.div_const _

theorem monotone : Specs.IndexGeometry.GEO12.OrdinaryDensity.monotone := by
  intro M g T C h hT hg hC b p hb V
  have hl := localized M g T C h hT hg hC b p hb V
    (fun t _ _ hx => ⟨chartVolume_pos (g t) hx,chartVolume_ratio (V t) (V b) hx⟩)
    (fun _ _ hx => rho_chart (V b) hx) (heat M g T C h hT hg hC b p hb)
  apply monotone_of_interior h hT hg hC hb p V
  refine Support.OrdinaryInteriorMass.interior M g T C h hT hg hC b p hb V hl
    (fun t => finite_volume h (V t)) (fun t => measure_change h (V t) (V b))
    (fun t x => volumeRatio_pos (g t) (g b) x) (ratio_joint V hg.1 b)
    (fun _ ht => ratio_derivative V hg hb ht) ?_
  intro t ht
  exact continuousOn_const.mul (ordinary_continuous h hT hg hC hb ht p).neg.rexp

theorem bound : Specs.IndexGeometry.GEO12.OrdinaryDensity.bound :=
  bound_of_limits monotone initial
end MassAssembly
end IndexGeometry.GEO12.OrdinaryDensity
