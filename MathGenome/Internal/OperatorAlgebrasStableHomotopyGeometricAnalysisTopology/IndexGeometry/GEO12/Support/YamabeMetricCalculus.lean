import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeMetricCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakEmbedding
noncomputable section
open MeasureTheory Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace IndexGeometry.GEO12.YamabeMetricCalculus
open Sobolev Geometry
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} (g : RiemannianMetric M)
set_option maxHeartbeats 900000

theorem gram_pos (x : M) (b : Frame M x) : (gram g x b).PosDef :=
  SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef (g.g x) (g.symm x) (g.positive x) b

private theorem det_smooth {B : Set (E M)} (A : E M → Matrix (Fin M.dim) (Fin M.dim) ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) B) :
    ContDiffOn ℝ ∞ (fun y => (A y).det) B := by
  simp_rw [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => ha _ _)

theorem inverse_smooth {x : M} {B : Set (E M)}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun y => chartGram g x y i j) B) (i j : Fin M.dim) :
    ContDiffOn ℝ ∞ (fun y => chartInverse g x y i j) B := by
  simp_rw [chartInverse, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
    smul_eq_mul, Matrix.adjugate_apply]
  refine ((det_smooth _ ha).inv (fun y _ => (gram_pos g _ _).det_pos.ne')).mul ?_
  apply det_smooth
  intro k m
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne hk]
    exact ha k m

theorem pull_smooth {x : M} {B : Set (E M)} (ht : ∀ y ∈ B, y.ofLp ∈ (chart x).target)
    {f : M → ℝ} (hf : ScalarOn M (chart x).source f) :
    ContDiffOn ℝ ∞ (f ∘ ψ x) B := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact hf.comp ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) x).comp
    (EuclideanSpace.equiv (Fin M.dim) ℝ).contDiff.contMDiff.contMDiffOn ht)
    (fun y hy => (chart x).map_target (ht y hy))

theorem gram_smooth {x : M} {B : Set (E M)} (ht : ∀ y ∈ B, y.ofLp ∈ (chart x).target)
    (i j : Fin M.dim) : ContDiffOn ℝ ∞ (fun y => chartGram g x y i j) B :=
  pull_smooth ht (g.smooth _ (isOpen_extChartAt_source x) _ _
    (WeakEmbedding.coordinateFrame_smooth x i) (WeakEmbedding.coordinateFrame_smooth x j))

theorem chart_ball (hM : Closed M) (x : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.closedBall (WithLp.toLp 2 (chart x x)) r,
      y.ofLp ∈ (chart x).target := by
  let := ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  have hi : M.model.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have ht := extChartAt_target_mem_nhdsWithin (I := M.model) x
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at ht
  exact Metric.nhds_basis_closedBall.mem_iff.mp
    ((EuclideanSpace.equiv (Fin M.dim) ℝ).continuous.continuousAt.preimage_mem_nhds ht)

theorem gradient_dual (f : M → ℝ) (x : M) (v : Tangent M x) :
    g.g x (gradient g f x) v = d f x v := by
  let b := basis x
  let A := gram g x b
  let D := mfderiv M.model 𝓘(ℝ, ℝ) f x
  have eq (k) : g.g x (gradient g f x) (b k) = D (b k) := by
    have h := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (gram_pos g x b).det_pos.ne')
    have hh := congrFun (congrArg (fun T => Matrix.mulVec T (fun j => d f x (b j))) h) k
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hh
    simp only [Matrix.mulVec, dotProduct,
      Finset.mul_sum] at hh
    rw [g.symm]
    unfold Geometry.gradient sharp
    simp only [map_sum, map_smul, smul_eq_mul]
    simpa only [A, gram, Matrix.of_apply, b, D, d, mul_comm] using hh
  change _ = D v
  rw [← b.sum_repr v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, eq]; rfl

theorem pairing (x : M) (b : Frame M x) (f h : M → ℝ) :
    g.g x (gradient g f x) (gradient g h x) =
      ∑ i, ∑ j, (gram g x b)⁻¹ i j * d f x (b i) * d h x (b j) := by
  let A := gram g x b
  let v := gradient g h x
  have eq : (fun i => d h x (b i)) = A.mulVec (b.equivFun v) := by
    funext i
    rw [← gradient_dual g, g.symm]
    change g.g x (b i) v = _
    conv_lhs => rhs; rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, A, gram,
      Matrix.of_apply, Module.Basis.equivFun_apply, mul_comm]
  have e : A⁻¹.mulVec (fun i => d h x (b i)) = b.equivFun v := by
    rw [eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A
      (isUnit_iff_ne_zero.mpr (gram_pos g x b).det_pos.ne'), Matrix.one_mulVec]
  change g.g x _ v = _
  conv_lhs => rhs; rw [← b.sum_repr v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, gradient_dual]
  change b.equivFun v i * _ = _
  rw [← e, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

theorem frame_deriv (x z : M) (hz : z ∈ (chart x).source) (i : Fin M.dim) :
    components x z (frame x z i) = Pi.single i 1 := by
  let e := trivializationAt (X M) (TangentSpace M.model) x
  have he : z ∈ e.baseSet := by rwa [chart, extChartAt_source] at hz
  have hm : MDifferentiableAt M.model 𝓘(ℝ, X M) (chart x) z :=
    ((contMDiffOn_extChartAt (I := M.model) (x := x) (n := ∞)).contMDiffAt
      ((chartAt _ x).open_source.mem_nhds (by rwa [chart, extChartAt_source] at hz))).mdifferentiableAt
      (by simp)
  unfold components mfderiv
  rw [ite_eq_left hm]
  change e.linearEquivAt (R := ℝ) z he (frame x z i) = _
  unfold frame
  dsimp only
  erw [dite_eq_left he, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  simp [Pi.basisFun_apply]

theorem partial_eq {x : M} {B : Set (E M)} (ho : IsOpen B)
    (ht : ∀ y ∈ B, y.ofLp ∈ (chart x).target) {f : M → ℝ} (hf : ScalarOn M univ f)
    (y : E M) (hy : y ∈ B) (i : Fin M.dim) :
    d f (ψ x y) (frame x (ψ x y) i) = partialAt x f y i := by
  let z := ψ x y
  let c := fun w : M => WithLp.toLp 2 (chart x w)
  have hz : z ∈ (chart x).source := (chart x).map_target (ht y hy)
  have cy : c z = y := congrArg (WithLp.toLp 2) ((chart x).right_inv (ht y hy))
  have hc : MDifferentiableAt M.model 𝓘(ℝ, X M) (chart x) z :=
    ((contMDiffOn_extChartAt (I := M.model) (x := x) (n := ∞)).contMDiffAt
      ((chartAt _ x).open_source.mem_nhds (by rwa [chart, extChartAt_source] at hz))).mdifferentiableAt
      (by simp)
  let L := (EuclideanSpace.equiv (Fin M.dim) ℝ).symm
  have hl := (L.contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt
    (x := chart x z) (by simp)
  have hd : MDifferentiableAt 𝓘(ℝ, E M) 𝓘(ℝ, ℝ) (f ∘ ψ x) (c z) := by
    rw [cy]
    exact ((pull_smooth ht (hf.mono (subset_univ _))).contMDiffOn.contMDiffAt
      (ho.mem_nhds hy)).mdifferentiableAt (by simp)
  have he : f =ᶠ[𝓝 z] (f ∘ ψ x) ∘ c := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hz] with w hw
    exact congrArg f ((chart x).left_inv hw).symm
  have h := he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, ℝ))
  rw [mfderiv_comp z hd (hl.comp z hc), mfderiv_eq_fderiv] at h
  change mfderiv M.model 𝓘(ℝ, ℝ) f z (frame x z i) = _
  rw [h]
  change fderiv ℝ (f ∘ ψ x) (c z) (mfderiv M.model 𝓘(ℝ, E M) (L ∘ chart x) z (frame x z i)) = _
  rw [mfderiv_comp z hl hc, mfderiv_eq_fderiv, cy]
  change fderiv ℝ (f ∘ ψ x) y (fderiv ℝ L (chart x z) (components x z (frame x z i))) = _
  erw [frame_deriv x z hz, L.toContinuousLinearMap.fderiv]
  rfl

open private positive_bounds from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakEmbedding

private theorem compact_bounds {T : Type} [TopologicalSpace T] {S : Set T}
    (hc : IsCompact S) {f : T → ℝ} (hf : ContinuousOn f S) (hp : ∀ b ∈ S, 0 < f b) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ b ∈ S, l ≤ f b ∧ f b ≤ L := by
  obtain ⟨C,hC⟩ := positive_bounds hc hf hp
  refine ⟨((C : ℝ) + 1)⁻¹,C + (1 : ℝ), by positivity, by positivity, fun b hb => ?_⟩
  obtain ⟨h₁,h₂⟩ := hC b hb
  exact ⟨(inv_le_iff_one_le_mul₀ (by positivity : 0 < (C : ℝ) + 1)).mpr
    (by rw [mul_comm, add_mul, one_mul]; linarith [hp b hb]), by linarith⟩

private theorem elliptic {B : Set (E M)} (hc : IsCompact B)
    (A : E M → Matrix (Fin M.dim) (Fin M.dim) ℝ)
    (hA : ∀ i j, ContinuousOn (fun y => A y i j) B) (hp : ∀ y, (A y).PosDef) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ b ∈ B, ∀ v : E M,
      l * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (A b).mulVec v.ofLp ∧
      v.ofLp ⬝ᵥ (A b).mulVec v.ofLp ≤ L * ‖v‖ ^ 2 := by
  let Q := fun z : E M × E M => z.2.ofLp ⬝ᵥ (A z.1).mulVec z.2.ofLp
  let S := B ×ˢ Metric.sphere (0 : E M) 1
  have hq : ContinuousOn Q S := by
    unfold Q Matrix.mulVec dotProduct
    have hv (i : Fin M.dim) : ContinuousOn (fun z : E M × E M => z.2.ofLp i) S :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousOn
    exact continuousOn_finsetSum _ fun i _ => (hv i).mul
      (continuousOn_finsetSum _ fun j _ =>
        ((hA i j).comp continuousOn_fst (fun _ hz => hz.1)).mul (hv j))
  have hpos : ∀ z ∈ S, 0 < Q z := by
    intro z hz
    have hn : z.2.ofLp ≠ 0 := by
      intro e
      have e' : z.2 = 0 := congrArg (WithLp.toLp 2) e
      simpa [e', Metric.mem_sphere] using hz.2
    simpa [Q] using (hp z.1).dotProduct_mulVec_pos hn
  obtain ⟨l,L,hl,hL,h⟩ := compact_bounds (hc.prod (isCompact_sphere _ _)) hq hpos
  refine ⟨l,L,hl,hL,fun b hb v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hw : (b,w) ∈ S := by
    refine ⟨hb, ?_⟩
    simp only [Metric.mem_sphere, dist_zero_right, w]
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he : Q (b,v) = Q (b,w) * ‖v‖ ^ 2 := by
    have e : ‖v‖ • w = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
    conv_lhs => rw [← e]
    change (‖v‖ • w.ofLp) ⬝ᵥ (A b).mulVec (‖v‖ • w.ofLp) = _
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    unfold Q
    ring
  exact ⟨(mul_le_mul_of_nonneg_right (h _ hw).1 (sq_nonneg ‖v‖)).trans_eq he.symm,
    he.trans_le (mul_le_mul_of_nonneg_right (h _ hw).2 (sq_nonneg ‖v‖))⟩

theorem chart_pairing {x : M} {B : Set (E M)} (ho : IsOpen B)
    (ht : ∀ y ∈ B, y.ofLp ∈ (chart x).target) (f h : M → ℝ)
    (hf : ScalarOn M univ f) (hh : ScalarOn M univ h) (y : E M) (hy : y ∈ B) :
    g.g (ψ x y) (Geometry.gradient g f (ψ x y)) (Geometry.gradient g h (ψ x y)) =
      ∑ i, ∑ j, chartInverse g x y i j * partialAt x f y i * partialAt x h y j := by
  rw [pairing g _ (frame x (ψ x y))]
  simp_rw [partial_eq ho ht hf y hy, partial_eq ho ht hh y hy]
  rfl

theorem metricCoordinates : metricCoordinatesType := by
  intro M hM _ _ g d hd ν x
  refine ⟨WeakEmbedding.coordinateFrame_smooth x, ?_, ?_⟩
  · rw [ν.formula x]
    apply withDensity_congr_ae
    have ht : MeasurableSet (chart x).target := by
      unfold chart
      rw [extChartAt_target]
      exact ((chartAt _ x).open_target.preimage M.model.continuous_symm).measurableSet.inter
        M.model.isClosed_range.measurableSet
    filter_upwards [ae_restrict_mem ht] with z hz
    rw [WeakEmbedding.rho_eq_frame d x _ ((chart x).map_target hz), hd]
    rfl
  obtain ⟨r,hr,ht⟩ := chart_ball hM x
  let c := WithLp.toLp 2 (chart x x)
  have hc := isCompact_closedBall c r
  have ha := gram_smooth g ht
  have hi := inverse_smooth g ha
  have hp (y : E M) : (chartGram g x y).PosDef := gram_pos g _ _
  have hs : ContDiffOn ℝ ∞ (chartDensity g x) (Metric.closedBall c r) :=
    (det_smooth _ ha).sqrt fun y _ => (hp y).det_pos.ne'
  obtain ⟨a,b,ha',hb,hρ⟩ := compact_bounds hc hs.continuousOn
    (fun y _ => Real.sqrt_pos.mpr (hp y).det_pos)
  obtain ⟨u,v,hu,hv,hq⟩ := elliptic hc (chartInverse g x)
    (fun i j => (hi i j).continuousOn) (fun y => (hp y).inv)
  have sub : Metric.ball c r ⊆ Metric.closedBall c r := Metric.ball_subset_closedBall
  have ht' := fun y hy => ht y (sub hy)
  refine ⟨r,min a u,max b v,hr,lt_min ha' hu,lt_max_of_lt_left hb,
    ht', fun i j => (ha i j).mono sub, fun i j => (hi i j).mono sub, hs.mono sub, ?_, ?_,
    chart_pairing g Metric.isOpen_ball ht'⟩
  · intro y hy
    exact ⟨(min_le_left _ _).trans (hρ y (sub hy)).1, (hρ y (sub hy)).2.trans (le_max_left _ _)⟩
  · intro y hy
    refine ⟨(hp y).inv.isHermitian.isSymm, fun w => ?_⟩
    obtain ⟨h₁,h₂⟩ := hq y (sub hy) w
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans h₁,
      h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

theorem pairing_smooth (hM : Closed M) {f h : M → ℝ}
    (hf : ScalarOn M univ f) (hh : ScalarOn M univ h) :
    ScalarOn M univ (fun x => g.g x (Geometry.gradient g f x) (Geometry.gradient g h x)) := by
  intro x _
  obtain ⟨r,hr,ht⟩ := chart_ball hM x
  let c := fun z : M => WithLp.toLp 2 (chart x z)
  let B := Metric.ball (c x) r
  have ho : IsOpen B := Metric.isOpen_ball
  have ht' : ∀ y ∈ B, y.ofLp ∈ (chart x).target :=
    fun y hy => ht y (Metric.ball_subset_closedBall hy)
  have hp {u : M → ℝ} (hu : ScalarOn M univ u) (i : Fin M.dim) :
      ContDiffOn ℝ ∞ (fun y => partialAt x u y i) B :=
    ((pull_smooth ht' (hu.mono (subset_univ _))).fderiv_of_isOpen ho
      (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hi := inverse_smooth g (gram_smooth g ht')
  let P := fun z => g.g z (Geometry.gradient g f z) (Geometry.gradient g h z)
  have hs : ContDiffOn ℝ ∞ (P ∘ ψ x) B := by
    refine ContDiffOn.congr (ContDiffOn.sum (s := Finset.univ)
      (fun i _ => ContDiffOn.sum (s := Finset.univ) (fun j _ =>
        ((hi i j).mul (hp hf i)).mul (hp hh j)))) ?_
    exact chart_pairing g ho ht' f h hf hh
  have hsx : (chart x).source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  have hc : ContMDiffAt M.model 𝓘(ℝ, E M) ∞ c x :=
    (EuclideanSpace.equiv (Fin M.dim) ℝ).symm.contDiff.contMDiff.contMDiffAt.comp x
      ((contMDiffOn_extChartAt (I := M.model) (x := x) (n := ∞)).contMDiffAt
        ((chartAt _ x).open_source.mem_nhds (mem_chart_source _ _)))
  apply ContMDiffAt.contMDiffWithinAt
  apply ((hs.contMDiffOn.contMDiffAt (ho.mem_nhds (Metric.mem_ball_self hr))).comp x hc).congr_of_eventuallyEq
  filter_upwards [hsx] with z hz
  exact congrArg P ((chart x).left_inv hz).symm

theorem metric_ext (x : M) (u v : Tangent M x)
    (he : ∀ w, g.g x u w = g.g x v w) : u = v := by
  by_contra h
  have hp := g.positive x (u - v) (sub_ne_zero.mpr h)
  rw [map_sub (g.g x), LinearMap.sub_apply, he, sub_self] at hp
  exact lt_irrefl _ hp

theorem gradientCalculus : gradientCalculusType := by
  intro M hM _ _ g f h hf hh
  have md {u : M → ℝ} (hu : ScalarOn M univ u) (x : M) :
      MDifferentiableAt M.model 𝓘(ℝ, ℝ) u x :=
    (hu.contMDiffAt univ_mem).mdifferentiableAt (by simp)
  refine ⟨pairing_smooth g hM hf hh, ?_, ?_⟩
  · intro x
    apply metric_ext g x
    intro w
    rw [map_sub, LinearMap.sub_apply, gradient_dual, gradient_dual, gradient_dual]
    unfold d
    rw [mfderiv_sub (md hf x) (md hh x)]
    rfl
  · intro F hF x
    apply metric_ext g x
    intro w
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, gradient_dual, gradient_dual]
    unfold d
    rw [mfderiv_comp x (hF.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (md hf x),
      mfderiv_eq_fderiv]
    exact fderiv_eq_deriv_mul

end IndexGeometry.GEO12.YamabeMetricCalculus
