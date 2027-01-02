import Mathlib.LinearAlgebra.Matrix.BilinearForm
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleMetrics
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GreenDivergenceCore
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.LinearAlgebra.Matrix.PosDef
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricLimit
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ExponentialNormalCoordinates
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Atlases
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LimitAtlas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open SmoothManifolds.ModelData Filter Metric Set
open scoped Topology NNReal
namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit
variable {n : ℕ} {X : ℕ → Type} [∀ i, MetricSpace (X i)] {Y : Type} [MetricSpace Y]
    {o : ∀ i, X i} {p : Y} {u : ∀ i, X i → Y} {a L : ℝ}

theorem Series.inside (F : Series (n := n) o p u a L) {R : ℕ → ℝ}
    (grow : Tendsto R atTop atTop) :
    ∀ᶠ i in atTop, ∀ x, radial x ≤ a → dist (F.f i x) (o i) ≤ R i := by
  filter_upwards [F.centers.eventually (gt_mem_nhds (show dist F.q p < dist F.q p + 1 by linarith)),
    grow.eventually (eventually_ge_atTop (dist F.q p + 1 + a))] with i hi hr x hx
  apply (dist_triangle _ (F.b i) _).trans
  rw [(F.inner i).2.1 x hx]
  change dist (F.b i) (o i) < dist F.q p + 1 at hi
  linarith

theorem Series.crossError (F G : Series (n := n) o p u a L) (hm : Maps X o p u)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x y, radial x ≤ a → radial y ≤ a →
      dist (F.f i x) (G.f i y) < dist (F.h x) (G.h y) + ε := by
  obtain ⟨R,δ,grow,small,ap⟩ := hm
  have h : 0 < ε/3 := by positivity
  filter_upwards [F.inside grow,G.inside grow,
    (NNReal.tendsto_coe.mpr small).eventually (gt_mem_nhds (show ((0 : ℝ≥0) : ℝ) < ε/3 from h)),
    tendstoUniformlyOn_iff.mp F.uniform _ h, tendstoUniformlyOn_iff.mp G.uniform _ h]
    with i hi hj hd hf hg x y hx hy
  have hd' : (δ i : ℝ) < ε/3 := hd
  have err : |dist (u i (F.f i x)) (u i (G.f i y)) - dist (F.f i x) (G.f i y)| ≤ δ i :=
    Geo05.distortion_le_iff.mp (ap i).distortion_le
      ⟨_,mem_closedBall.mpr (hi x hx)⟩ ⟨_,mem_closedBall.mpr (hj y hy)⟩
  have tri := dist_triangle4 (u i (F.f i x)) (F.h x) (G.h y) (u i (G.f i y))
  rw [dist_comm (u i (F.f i x)) (F.h x)] at tri
  linarith only [tri,hd',(abs_le.mp err).1,hf x hx,hg y hy]

theorem Series.eventualOverlap (F G : Series (n := n) o p u a L)
    (ha : 0 < a) (hL : 0 < L) (hm : Maps X o p u) {A : Set (Euclidean n)}
    (hc : IsCompact A) (hs : A ⊆ overlap a F.h G.q) :
    ∀ᶠ i in atTop, A ⊆ overlap a (F.f i) (G.b i) := by
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp
  have lip : LipschitzOnWith ⟨L,hL.le⟩ F.h A :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (F.limit.2.2.1 x y (le_of_lt (hs hx).1) (le_of_lt (hs hy).1)).2
  have hd : ContinuousOn (fun x => dist (F.h x) G.q) A :=
    (show LipschitzOnWith ⟨L,hL.le⟩ (fun x => dist (F.h x) G.q) A from
      LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
        (dist_dist_dist_le_left _ _ _).trans (lip.dist_le_mul x hx y hy)).continuousOn
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn hne hd
  have gap := sub_pos.mpr (mem_ball.mp (hs hz).2)
  filter_upwards [F.crossError G hm gap] with i hi x hx
  refine ⟨(hs hx).1,mem_ball.mpr ?_⟩
  have h := hi x 0 (le_of_lt (hs hx).1) (by simpa [radial] using ha.le)
  rw [(G.inner i).1,G.limit.1] at h
  have hz' : dist (F.h x) G.q ≤ dist (F.h z) G.q := hmax hx
  change dist (F.f i x) (G.b i) < a
  change dist (F.f i x) (G.b i) < dist (F.h x) G.q + (a - dist (F.h z) G.q) at h
  linarith

theorem change_spec {f g : Euclidean n → Y} {q : Y} (hg : Inner a L q g)
    {x : Euclidean n} (hx : x ∈ overlap a f q) :
    radial (changeOfChart a f g x) < a ∧ g (changeOfChart a f g x) = f x := by
  have h : f x ∈ g '' disk n a := by rw [disk,hg.2.2.2]; exact hx.2
  exact Function.invFunOn_pos h

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.Support.LimitAtlas
open IndexGeometry.GEO12.LimitAtlas
theorem overlap : Specs.IndexGeometry.GEO12.LimitAtlas.overlapType := by
  intro n X m Y my o p u a L ha hL hm F G A hc hs
  have ho := F.eventualOverlap G ha hL hm hc hs
  refine ⟨ho,tendstoUniformlyOn_iff.mpr fun ε he => ?_⟩
  filter_upwards [ho,F.crossError G hm (div_pos he hL)] with i hi herr x hx
  obtain ⟨hv,ev⟩ := change_spec G.limit (hs hx)
  obtain ⟨hw,ew⟩ := change_spec (G.inner i) (hi hx)
  have h := herr x _ (le_of_lt (hs hx).1) hv.le
  rw [ev,dist_self,zero_add] at h
  apply ((G.inner i).2.2.1 _ _ hv.le hw.le).1.trans_lt
  rw [ew,dist_comm,mul_comm]
  exact (lt_div_iff₀ hL).mp h
end IndexGeometry.GEO12.Support.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit
variable {n : ℕ} {Y : Type} [MetricSpace Y] {a L : ℝ}
    {q : Y} {f : Euclidean n → Y}

theorem inverse_spec (hf : Inner a L q f) {y : Y} (hy : y ∈ ball q a) :
    radial (Function.invFunOn f (disk n a) y) < a ∧
      f (Function.invFunOn f (disk n a) y) = y := by
  have h : y ∈ f '' disk n a := by rw [disk,hf.2.2.2]; exact hy
  exact Function.invFunOn_pos h

theorem inner_inj (hf : Inner a L q f) : InjOn f (disk n a) := by
  intro x hx y hy e
  have h := (hf.2.2.1 x y (le_of_lt hx) (le_of_lt hy)).1
  rw [e,dist_self,mul_zero] at h
  exact dist_le_zero.mp h

def localChart (hL : 0 < L) (hf : Inner a L q f) : ModelChart n .euclidean Y where
  toFun y := ⟨Function.invFunOn f (disk n a) y,by simp [modelSet]⟩
  invFun v := f v.val
  source := ball q a
  target := {v | radial v.val < a}
  map_source' _ hy := (inverse_spec hf hy).1
  map_target' v hv := by
    rw [← hf.2.2.2]
    exact ⟨v.val,hv,rfl⟩
  left_inv' _ hy := (inverse_spec hf hy).2
  right_inv' _ hv := Subtype.ext ((inner_inj hf).leftInvOn_invFunOn hv)
  continuousOn_toFun := by
    apply LipschitzOnWith.continuousOn (K := ⟨L,hL.le⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    obtain ⟨hx',ex⟩ := inverse_spec hf hx
    obtain ⟨hy',ey⟩ := inverse_spec hf hy
    have h := (hf.2.2.1 _ _ hx'.le hy'.le).1
    rw [ex,ey] at h
    exact h
  continuousOn_invFun := by
    apply LipschitzOnWith.continuousOn (K := ⟨L,hL.le⟩)
    exact LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (hf.2.2.1 x.val y.val (le_of_lt hx) (le_of_lt hy)).2
  open_source := isOpen_ball
  open_target := isOpen_lt ((show Continuous (radial (n := n)) by unfold radial; fun_prop).comp
    continuous_subtype_val) continuous_const

theorem chart_cover {b : ℕ → Y} {h : ℕ → Euclidean n → Y}
    (ha : 0 < a) (hL : 0 < L) (dense : DenseRange b)
    (inner : ∀ j, Inner a L (b j) (h j)) (y : Y) :
    ∃ j, y ∈ (localChart hL (inner j)).source := by
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp dense y a ha
  exact ⟨j,mem_ball.mpr (by simpa only [dist_comm] using hj)⟩

theorem open_overlap {r : Y} (hL : 0 < L) (hf : Inner a L q f) :
    IsOpen (overlap a f r) := by
  have lip : LipschitzOnWith ⟨L,hL.le⟩ f (disk n a) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (hf.2.2.1 _ _ (le_of_lt hx) (le_of_lt hy)).2
  have ho : IsOpen (disk n a) := isOpen_lt (by unfold radial; fun_prop) continuous_const
  exact lip.continuousOn.isOpen_inter_preimage ho isOpen_ball

variable {g : Euclidean n → Y} {r : Y}

theorem transition_lipschitz (hL : 0 < L) (hf : Inner a L q f) (hg : Inner a L r g) :
    LipschitzOnWith ⟨L * L,mul_self_nonneg _⟩ (changeOfChart a f g) (overlap a f r) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨ax,ex⟩ := change_spec hg hx
  obtain ⟨ay,ey⟩ := change_spec hg hy
  apply ((hg.2.2.1 _ _ ax.le ay.le).1).trans
  rw [ex,ey]
  change L * dist (f x) (f y) ≤ L * L * dist x y
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2.2.1 x y (le_of_lt hx.1) (le_of_lt hy.1)).2 hL.le

theorem transition_derivative_bound (hL : 0 < L) (hf : Inner a L q f) (hg : Inner a L r g)
    {x : Euclidean n} (hx : x ∈ overlap a f r) :
    ‖fderiv ℝ (changeOfChart a f g) x‖ ≤ L * L :=
  norm_fderiv_le_of_lipschitzOn ℝ ((open_overlap hL hf).mem_nhds hx)
    (transition_lipschitz hL hf hg)

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit SmoothManifolds.AtlasData
open scoped ContDiff
variable {n : ℕ} {Y : Type} [MetricSpace Y] {a L : ℝ}

theorem manifold_of_transitions [ProperSpace Y]
    {b : ℕ → Y} {h : ℕ → Euclidean n → Y}
    (ha : 0 < a) (hL : 0 < L) (dense : DenseRange b)
    (inner : ∀ j, Inner a L (b j) (h j))
    (smooth : ∀ j k, ContDiffOn ℝ ∞ (changeOfChart a (h j) (h k)) (overlap a (h j) (b k))) :
    ∃ S : SmoothManifold n .euclidean Y, ∀ j, localChart hL (inner j) ∈ S.smoothStructure.val := by
  let c := fun j => localChart hL (inner j)
  have atlas : IsContDiffAtlas ⊤ (range c) := by
    constructor
    · intro y
      obtain ⟨j,hj⟩ := chart_cover ha hL dense inner y
      exact ⟨c j,mem_range_self j,hj⟩
    · rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩
      constructor
      · intro x hx
        exact ⟨overlap a (h j) (b k),open_overlap hL (inner j),hx,
          changeOfChart a (h j) (h k),smooth j k,fun _ _ _ => rfl⟩
      · intro x hx
        exact ⟨overlap a (h k) (b j),open_overlap hL (inner k),hx,
          changeOfChart a (h k) (h j),smooth k j,fun _ _ _ => rfl⟩
  exact ⟨⟨⟨inferInstance,inferInstance,range c,atlas.1⟩,
    ⟨maximalExtension ⊤ (range c),SmoothManifolds.maximalExtension_isMaximal atlas⟩⟩,
    fun j => SmoothManifolds.subset_maximalExtension atlas (mem_range_self j)⟩

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit SmoothManifolds.AtlasData
open scoped ContDiff
variable {n : ℕ} {Y : Type} [MetricSpace Y] {a L : ℝ} {q r : Y}
    {f g : Euclidean n → Y}

def point (x : Euclidean n) : ModelSpace n .euclidean := ⟨x,by simp [modelSet]⟩

def Parametrizes {Y : Type} [TopologicalSpace Y] (c : ModelChart n .euclidean Y) (a : ℝ) (f : Euclidean n → Y) : Prop :=
  ∀ x ∈ disk n a, point x ∈ c.target ∧ c.symm (point x) = f x

theorem transition_agrees {c d : ModelChart n .euclidean Y}
    (hc : Parametrizes c a f) (hd : Parametrizes d a g)
    (hg : Inner a L r g) {x : Euclidean n} (hx : x ∈ overlap a f r) :
    point x ∈ (c.symm.trans d).source ∧
    changeOfChart a f g x = ((c.symm.trans d) (point x)).val := by
  obtain ⟨hx',ex⟩ := hc x hx.1
  obtain ⟨hy,ey⟩ := change_spec hg hx
  obtain ⟨hy',ey'⟩ := hd _ hy
  have h : c.symm (point x) = d.symm (point (changeOfChart a f g x)) := by rw [ex,ey',ey]
  refine ⟨⟨hx',?_⟩,?_⟩
  · change c.symm (point x) ∈ d.source
    rw [h]
    exact d.map_target hy'
  · change _ = (d (c.symm (point x))).val
    rw [h,d.right_inv hy']
    rfl

theorem smooth_transition {c d : ModelChart n .euclidean Y}
    (hc : Parametrizes c a f) (hd : Parametrizes d a g)
    (hL : 0 < L) (hf : Inner a L q f) (hg : Inner a L r g)
    (compat : ContDiffCompatible ⊤ c d) {x : Euclidean n} (hx : x ∈ overlap a f r) :
    ContDiffAt ℝ ∞ (changeOfChart a f g) x := by
  obtain ⟨U,hU,hxU,z,hz,he⟩ := compat.1 _ (transition_agrees hc hd hg hx).1
  apply (hz.contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
  filter_upwards [(open_overlap hL hf).mem_nhds hx,hU.mem_nhds hxU] with y hy hyU
  obtain ⟨hy',eq⟩ := transition_agrees hc hd hg hy
  exact eq.trans (he _ hy' hyU).symm

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit P202.ExponentialData P202.MetricData SmoothManifolds.TangentData
open P202.Geometry.ExponentialNormalCoordinates (orthonormal_norm_formula)
open scoped ContDiff
variable {n : ℕ} {ρ a : ℝ} {K : ℕ → ℝ}

theorem normal_parametrizes {s : Slice n ρ K} {p : s.X} {f : Euclidean n → s.X}
    (har : a < ρ) (hf : ChartMap s p f) :
    ∃ (c : ModelChart n .euclidean s.X) (E : TangentSpace s.S p ≃ₗ[ℝ] Euclidean n),
      IsOrthonormalCoordinates s.g p E ∧ IsNormalChart s.g s.F p E ρ c ∧
      Parametrizes c a f ∧ ∀ x, c.symm (point x) = f x := by
  obtain ⟨E,he,c,hc,eq⟩ := hf
  refine ⟨c,E,he,hc,?_,fun x => (eq x).symm⟩
  intro x hx
  refine ⟨?_,(eq x).symm⟩
  rw [hc.2.2.2.2.1]
  change tangentNorm s.g p (E.symm x) < ρ
  rw [orthonormal_norm_formula _ _ _ he]
  exact lt_trans (show radial x < a from hx) har

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit SmoothManifolds.AtlasData
open scoped ContDiff

theorem Series.eventualRegularity {n : ℕ} {X : ℕ → Type} [∀ i, MetricSpace (X i)]
    {Y : Type} [MetricSpace Y] {o : ∀ i, X i} {p : Y} {u : ∀ i, X i → Y} {a L : ℝ}
    (F G : Series (n := n) o p u a L)
    (ha : 0 < a) (hL : 0 < L) (hm : Maps X o p u)
    (charts : ∀ i, ∃ c d : ModelChart n .euclidean (X i),
      Parametrizes c a (F.f i) ∧ Parametrizes d a (G.f i) ∧ ContDiffCompatible ⊤ c d)
    {A : Set (Euclidean n)} (hc : IsCompact A) (hs : A ⊆ overlap a F.h G.q) :
    ∀ᶠ i in atTop, ∀ x ∈ A,
      ContDiffAt ℝ ∞ (changeOfChart a (F.f i) (G.f i)) x ∧
      ‖fderiv ℝ (changeOfChart a (F.f i) (G.f i)) x‖ ≤ L * L := by
  filter_upwards [F.eventualOverlap G ha hL hm hc hs] with i hi x hx
  obtain ⟨c,d,hc',hd',hcd⟩ := charts i
  exact ⟨smooth_transition hc' hd' hL (F.inner i) (G.inner i) hcd (hi hx),
    transition_derivative_bound hL (F.inner i) (G.inner i) (hi hx)⟩

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit
open scoped ContDiff
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set (Euclidean n)} {f : ℕ → Euclidean n → E}

/-- Bounds need only hold eventually on each compact part of the limit domain. -/
structure JetBounds (D : Set (Euclidean n)) (f : ℕ → Euclidean n → E) : Prop where
  regular : ∀ A, IsCompact A → A ⊆ D → ∀ᶠ i in atTop, ∀ x ∈ A, ContDiffAt ℝ ∞ (f i) x
  bound : ∀ A, IsCompact A → A ⊆ D → ∀ k : ℕ, ∃ B : ℝ, ∀ᶠ i in atTop,
    ∀ x ∈ A, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ B

theorem JetBounds.derivative (h : JetBounds D f) :
    JetBounds D (fun i => fderiv ℝ (f i)) := by
  constructor
  · intro A hc hs
    filter_upwards [h.regular A hc hs] with i hi x hx
    exact (hi x hx).fderiv_right (by simp)
  · intro A hc hs k
    obtain ⟨B,hB⟩ := h.bound A hc hs (k+1)
    refine ⟨B,?_⟩
    filter_upwards [hB] with i hi x hx
    rw [norm_iteratedFDeriv_fderiv]
    exact hi x hx

theorem JetBounds.local_uniform (hD : IsOpen D) (h : JetBounds D f)
    {g : Euclidean n → E} (hg : ∀ x ∈ D, Tendsto (fun i => f i x) W (𝓝 (g x))) :
    TendstoLocallyUniformlyOn f g W D := by
  have hw : W ≤ atTop := Ultrafilter.of_le _
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε he x hx
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hx)
  have hc := isCompact_closedBall x r
  obtain ⟨B,hB⟩ := h.bound _ hc hs 1
  let C := |B| + 1
  have hC : 0 < C := by unfold C; positivity
  have lip : ∀ᶠ i in W, ∀ y ∈ closedBall x r, dist (f i y) (f i x) ≤ C * dist y x := by
    filter_upwards [hB.filter_mono hw,(h.regular _ hc hs).filter_mono hw] with i hi hi' y hy
    rw [dist_eq_norm,dist_eq_norm]
    apply (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun z hz => (hi' z hz).differentiableAt (by simp)) _ (mem_closedBall_self hr.le) hy
    intro z hz
    have b := hi z hz
    rw [norm_iteratedFDeriv_one] at b
    unfold C
    linarith [le_abs_self B]
  have he' : 0 < ε / 3 := by positivity
  refine ⟨ball x (min r (ε / 3 / C)),mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds x (lt_min hr (div_pos he' hC))),?_⟩
  filter_upwards [lip,Metric.tendsto_nhds.mp (hg x hx) _ he'] with i hi hi' y hy
  obtain ⟨hyr,hye⟩ := lt_min_iff.mp (mem_ball.mp hy)
  have hy' := mem_closedBall.mpr hyr.le
  have lim := le_of_tendsto ((hg y (hs hy')).dist (hg x hx)) (lip.mono fun j hj => hj y hy')
  have small := (lt_div_iff₀ hC).mp hye
  rw [mul_comm] at small
  apply (dist_triangle4 _ (g x) (f i x) _).trans_lt
  rw [dist_comm (g x),dist_comm (f i x) (f i y)]
  linarith [hi y hy']

variable [FiniteDimensional ℝ E]

theorem JetBounds.limit_exists (hD : IsOpen D) (h : JetBounds D f) :
    ∃ g, TendstoLocallyUniformlyOn f g W D := by
  have pointwise (x : Euclidean n) : ∃ z, x ∈ D → Tendsto (fun i => f i x) W (𝓝 z) := by
    by_cases hx : x ∈ D
    · obtain ⟨B,hB⟩ := h.bound _ isCompact_singleton (singleton_subset_iff.mpr hx) 0
      obtain ⟨z,_,hz⟩ := ultraPoint (isCompact_closedBall (0 : E) B) (fun i => f i x)
        (by
          filter_upwards [hB.filter_mono (show W ≤ atTop from Ultrafilter.of_le _)] with i hi
          simpa only [mem_closedBall,dist_zero_right,norm_iteratedFDeriv_zero] using
            hi x (mem_singleton x))
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h' => (hx h').elim⟩
  choose g hg using pointwise
  exact ⟨g,h.local_uniform hD hg⟩

variable {g : Euclidean n → E}

theorem JetBounds.diff_limit (hD : IsOpen D) (h : JetBounds D f)
    (hg : TendstoLocallyUniformlyOn f g W D) :
    DifferentiableOn ℝ g D ∧
      TendstoLocallyUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ g) W D := by
  obtain ⟨z,hz⟩ := h.derivative.limit_exists hD
  have deriv (x) (hx : x ∈ D) : HasFDerivAt g (z x) x := by
    have hu := tendstoLocallyUniformlyOn_iff_filter.mp hz x hx
    rw [hD.nhdsWithin_eq hx] at hu
    apply hasFDerivAt_of_tendstoUniformlyOnFilter hu
    · obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hx)
      have reg := (h.regular _ (isCompact_closedBall x r) hs).filter_mono
        (show W ≤ atTop from Ultrafilter.of_le _)
      exact eventually_prod_iff.mpr ⟨_,reg,_,eventually_mem_set.mpr (closedBall_mem_nhds x hr),
        fun {i} hi {y} hy => ((hi y hy).differentiableAt (by simp)).hasFDerivAt⟩
    · exact eventually_of_mem (hD.mem_nhds hx) fun y hy => hg.tendsto_at hy
  exact ⟨fun x hx => (deriv x hx).differentiableAt.differentiableWithinAt,
    h.derivative.local_uniform hD fun x hx => by rw [(deriv x hx).fderiv]; exact hz.tendsto_at hx⟩

theorem JetBounds.smooth_limit (hD : IsOpen D) (h : JetBounds D f)
    (hg : TendstoLocallyUniformlyOn f g W D) : ContDiffOn ℝ ∞ g D := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing E with
  | zero =>
    simpa using (h.diff_limit hD hg).1.continuousOn
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hD]
    exact ⟨(h.diff_limit hD hg).1,by simp,ih h.derivative (h.diff_limit hD hg).2⟩

theorem JetBounds.jet_limit (hD : IsOpen D) (h : JetBounds D f)
    (hg : TendstoLocallyUniformlyOn f g W D) (A) (hc : IsCompact A) (hs : A ⊆ D) (k : ℕ) :
    TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f i)) (iteratedFDeriv ℝ k g) W A := by
  induction k generalizing E with
  | zero =>
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp hg A hs hc
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε he] with i hi x hx
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.dist_map] using hi x hx
  | succ k ih =>
    have hu := ih h.derivative (h.diff_limit hD hg).2
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε he] with i hi x hx
    rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply,Function.comp_apply,LinearIsometryEquiv.dist_map]
    exact hi x hx

theorem compact_tests (hD : IsOpen D) :
    ∃ A : ℕ → Set (Euclidean n), (∀ i, IsCompact (A i) ∧ A i ⊆ D) ∧
      ∀ K, IsCompact K → K ⊆ D → ∃ i, K ⊆ A i := by
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  let C := CompactExhaustion.choice D
  refine ⟨fun i => Subtype.val '' C i,fun i =>
    ⟨(C.isCompact i).image continuous_subtype_val,by rintro _ ⟨y,_,rfl⟩; exact y.property⟩,?_⟩
  intro K hc hs
  have h : IsCompact ((Subtype.val : D → Euclidean n) ⁻¹' K) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
    · exact hc
    · simpa only [Subtype.range_val] using hs
  obtain ⟨i,hi⟩ := C.exists_superset_of_isCompact h
  exact ⟨i,fun x hx => ⟨⟨x,hs hx⟩,hi hx,rfl⟩⟩

theorem JetBounds.tests (hD : IsOpen D) (h : JetBounds D f)
    (hg : TendstoLocallyUniformlyOn f g W D) :
    ∃ T : ℕ × ℕ × ℕ → Set ℕ, (∀ j, T j ∈ W) ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → (∀ j, ∀ᶠ i in atTop, ψ i ∈ T j) →
        smoothOnCompacts D (fun i => f (ψ i)) g := by
  obtain ⟨A,hA,cover⟩ := compact_tests hD
  obtain ⟨ε,_,he⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let T := fun j : ℕ × ℕ × ℕ => {i | ∀ x ∈ A j.1,
    dist (iteratedFDeriv ℝ j.2.1 g x) (iteratedFDeriv ℝ j.2.1 (f i) x) < ε j.2.2}
  refine ⟨T,fun j => Metric.tendstoUniformlyOn_iff.mp
    (h.jet_limit hD hg _ (hA j.1).1 (hA j.1).2 j.2.1) _ (he.1 j.2.2),?_⟩
  intro ψ hψ ht
  refine ⟨h.smooth_limit hD hg,fun K hc hs =>
    ⟨hψ.tendsto_atTop.eventually (h.regular K hc hs),fun k => ?_⟩⟩
  obtain ⟨m,hm⟩ := cover K hc hs
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he'
  obtain ⟨l,hl⟩ := (he.2.eventually (gt_mem_nhds he')).exists
  filter_upwards [ht (m,k,l)] with i hi x hx
  exact lt_trans (hi x (hm hx)) hl

theorem diagonal {ι : Type} [Countable ι] (T : ι → Set ℕ) (hT : ∀ j, T j ∈ W) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, ∀ᶠ i in atTop, ψ i ∈ T j := by
  let L := (atTop : Filter ℕ) ⊓ ⨅ j, principal (T j)
  have hL : W ≤ L := le_inf (Ultrafilter.of_le _) (le_iInf fun j => le_principal_iff.mpr (hT j))
  have : L.NeBot := neBot_of_le hL
  obtain ⟨u,hu⟩ := exists_seq_tendsto L
  obtain ⟨ψ,hψ,hmono⟩ := strictMono_subseq_of_tendsto_atTop (hu.mono_right inf_le_left)
  refine ⟨u ∘ ψ,hmono,fun j => (hu.comp hψ.tendsto_atTop).eventually ?_⟩
  exact (show L ≤ principal (T j) from inf_le_right.trans (iInf_le _ j)) (mem_principal_self _)

theorem simultaneous {ι κ : Type} [Countable ι] [Countable κ]
    (a : ℝ) (M : ι → ℕ → Euclidean n → ℝ)
    (hM : ∀ j, JetBounds (disk n a) (M j))
    (U : κ → Set (Euclidean n)) (hU : ∀ j, IsOpen (U j))
    (Z : κ → ℕ → Euclidean n → Euclidean n) (z : κ → Euclidean n → Euclidean n)
    (hZ : ∀ j, JetBounds (U j) (Z j))
    (hz : ∀ j, ∀ x ∈ U j, Tendsto (fun i => Z j i x) atTop (𝓝 (z j x))) :
    ∃ (ψ : ℕ → ℕ) (m : ι → Euclidean n → ℝ), StrictMono ψ ∧
      (∀ j, smoothOnCompacts (disk n a) (fun i => M j (ψ i)) (m j)) ∧
      ∀ j, smoothOnCompacts (U j) (fun i => Z j (ψ i)) (z j) := by
  have hd : IsOpen (disk n a) := isOpen_lt (by unfold radial; fun_prop) continuous_const
  choose m hm using fun j => (hM j).limit_exists hd
  choose T hT okT using fun j => (hM j).tests hd (hm j)
  choose S hS okS using fun j => (hZ j).tests (hU j)
    ((hZ j).local_uniform (hU j) fun x hx => (hz j x hx).mono_left (Ultrafilter.of_le _))
  let tests : (ι ⊕ κ) × (ℕ × ℕ × ℕ) → Set ℕ := fun p => Sum.elim T S p.1 p.2
  have ht : ∀ j, tests j ∈ W := by
    rintro ⟨j|j,k⟩
    · exact hT j k
    · exact hS j k
  obtain ⟨ψ,hψ,ht'⟩ := diagonal tests ht
  exact ⟨ψ,m,hψ,fun j => okT j ψ hψ fun k => ht' (.inl j,k),
    fun j => okS j ψ hψ fun k => ht' (.inr j,k)⟩

open NormalBounds

theorem bounds_of_controlled {a : ℝ} {B : ℕ → ℝ}
    {M : ℕ → Euclidean n → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i, Controlled (disk n a) B (M i)) (r t : Fin n) :
    JetBounds (disk n a) (fun i x => M i x r t) := by
  have hd : IsOpen (disk n a) := isOpen_lt (by unfold radial; fun_prop) continuous_const
  exact ⟨fun _ _ hs => Eventually.of_forall fun i x hx =>
    (h i r t).1.contDiffAt (hd.mem_nhds (hs hx)),
    fun _ _ hs k => ⟨B k,Eventually.of_forall fun i x hx => (h i r t).2 k x (hs hx)⟩⟩

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit NormalBounds SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ExponentialData P202.MetricData
open P202.Geometry.ExponentialNormalCoordinates (orthonormal_norm_formula)
open scoped ContDiff
attribute [local instance] sliceMetric
variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {Y : Type} [MetricSpace Y] {a L : ℝ}

theorem smaller {r : ℝ} {q : Y} {f : Euclidean n → Y} (hf : Inner a L q f)
    (hr : r ≤ a) : Inner r L q f := by
  refine ⟨hf.1,fun v hv => hf.2.1 v (hv.trans hr),
    fun v w hv hw => hf.2.2.1 v w (hv.trans hr) (hw.trans hr),Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact mem_ball.mpr ((hf.2.1 v ((le_of_lt hv).trans hr)).trans_lt hv)
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := (show y ∈ f '' disk n a by
      rw [disk,hf.2.2.2]; exact ball_subset_ball hr hy)
    exact ⟨v,(hf.2.1 v (le_of_lt hv)).symm.trans_lt (mem_ball.mp hy),rfl⟩

structure ChartSequence (s : ℕ → Slice n ρ K) (Y : Type) [MetricSpace Y] where
  p : Y
  u : ∀ i, (s i).X → Y
  a : ℝ
  L : ℝ
  ha : 0 < a
  haρ : 4*a < ρ
  hL : 0 < L
  F : ℕ → Series (n := n) (fun i => (s i).o) p u a L
  base : (F 0).q = p
  marked : ∀ i, (F 0).b i = (s i).o
  dense : DenseRange (fun j => (F j).q)
  approx : Maps (fun i => (s i).X) (fun i => (s i).o) p u
  d : ∀ i, ℕ → ModelChart n .euclidean (s i).X
  hd : ∀ i j, d i j ∈ (s i).S.smoothStructure.val
  normal : ∀ i j, ∃ E : TangentSpace (s i).S ((F j).b i) ≃ₗ[ℝ] Euclidean n,
    IsOrthonormalCoordinates (s i).g ((F j).b i) E ∧
    IsNormalChart (s i).g (s i).F ((F j).b i) E ρ (d i j)
  param : ∀ i j, Parametrizes (d i j) a ((F j).f i)
  eq : ∀ i j x, (d i j).symm (point x) = (F j).f i x
  B : ℕ → ℝ
  bounds : ∀ i j, let M := coefficients (s i).g (d i j) (hd i j)
                  Controlled (disk n a) B M ∧ Controlled (disk n a) B (fun x => (M x)⁻¹)

theorem restrict_control {A D : Set (Euclidean n)} {B : ℕ → ℝ}
    {M : Euclidean n → Matrix (Fin n) (Fin n) ℝ}
    (h : Controlled D B M) (hs : A ⊆ D) : Controlled A B M :=
  fun r t => ⟨(h r t).1.mono hs,fun k x hx => (h r t).2 k x (hs hx)⟩

set_option maxHeartbeats 800000 in
theorem chart_sequence (hρ : 0 < ρ) (s : ℕ → Slice n ρ K) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y),
      StrictMono φ ∧ Geo05.LengthSpace Y ∧ Nonempty (ChartSequence (s ∘ φ) Y) := by
  obtain ⟨a,L,ha,haρ,hL,charts⟩ := uniformCharts hρ s
  obtain ⟨_,_,φ,Y,m,hY,p,hφ,hlen,_,R,L',q,b,u,f,h,hR,hRρ,hL',h0,hdense,hb,hu,hf,hh⟩ :=
    conclusionOfCharts ha haρ hL charts
  obtain ⟨r,B,hr,hrρ,est⟩ := Support.NormalBounds.estimate n ρ hρ K
  let t := min R r
  have ht : 0 < t := lt_min hR hr
  have htR : t ≤ R := min_le_left _ _
  have htr : t ≤ r := min_le_right _ _
  have htρ : 4*t < ρ := by linarith
  let F : ℕ → Series (n := n) (fun i => (s (φ i)).o) p u t L' := fun j =>
    ⟨fun i => b i j,q j,fun i => f i j,h j,
      fun i => smaller (hf i j).2 htR,smaller (hh j).1 htR,(hh j).2.1,
      (hh j).2.2.mono (fun _ hx => le_trans hx htR)⟩
  choose d E hd using fun i j => normal_parametrizes (a := t) (by linarith : t < ρ) (hf i j).1
  refine ⟨φ,Y,m,hY,hφ,hlen,⟨⟨p,u,t,L',ht,htρ,hL',F,h0,hb,hdense,hu,d,
    fun i j => (hd i j).2.1.2.1,fun i j => ⟨E i j,(hd i j).1,(hd i j).2.1⟩,
    fun i j => (hd i j).2.2.1,fun i j => (hd i j).2.2.2,B,?_⟩⟩⟩
  intro i j
  let v := s (φ i)
  have H := est v.S v.g v.C v.T v.F v.lc v.curv v.flow v.normal v.bound (b i j)
    (E i j) (hd i j).1 (d i j) (hd i j).2.1
  have sub : disk n t ⊆ {x | tangentNorm v.g (b i j) ((E i j).symm x) < r} := by
    intro x hx
    change tangentNorm v.g (b i j) ((E i j).symm x) < r
    rw [orthonormal_norm_formula _ _ _ (hd i j).1]
    exact lt_of_lt_of_le hx htr
  exact ⟨restrict_control H.1 sub,restrict_control H.2 sub⟩


namespace ChartSequence

variable {s : ℕ → Slice n ρ K} (P : ChartSequence s Y)

def subseq (ψ : ℕ → ℕ) (hψ : StrictMono ψ) : ChartSequence (s ∘ ψ) Y where
  p := P.p
  u i := P.u (ψ i)
  a := P.a
  L := P.L
  ha := P.ha
  haρ := P.haρ
  hL := P.hL
  F j := ⟨fun i => (P.F j).b (ψ i),(P.F j).q,fun i => (P.F j).f (ψ i),(P.F j).h,
    fun i => (P.F j).inner (ψ i),(P.F j).limit,(P.F j).centers.comp hψ.tendsto_atTop,
    Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
      hψ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (P.F j).uniform ε he)⟩
  base := P.base
  marked i := P.marked (ψ i)
  dense := P.dense
  approx := by
    obtain ⟨R,δ,hR,hδ,h⟩ := P.approx
    exact ⟨R ∘ ψ,δ ∘ ψ,hR.comp hψ.tendsto_atTop,hδ.comp hψ.tendsto_atTop,fun i => h (ψ i)⟩
  d i := P.d (ψ i)
  hd i := P.hd (ψ i)
  normal i := P.normal (ψ i)
  param i := P.param (ψ i)
  eq i := P.eq (ψ i)
  B := P.B
  bounds i := P.bounds (ψ i)

def matrix (j i : ℕ) := coefficients (s i).g (P.d i j) (P.hd i j)

def domain (j k : ℕ) := overlap P.a (P.F j).h (P.F k).q

def tr (j k i : ℕ) := changeOfChart P.a ((P.F j).f i) ((P.F k).f i)

def limitTr (j k : ℕ) := changeOfChart P.a (P.F j).h (P.F k).h

theorem regular (j k : ℕ) (A) (hc : IsCompact A) (hs : A ⊆ P.domain j k) :
    ∀ᶠ i in atTop, ∀ x ∈ A, ContDiffAt ℝ ∞ (P.tr j k i) x ∧
      ‖fderiv ℝ (P.tr j k i) x‖ ≤ P.L * P.L := by
  apply (P.F j).eventualRegularity (P.F k) P.ha P.hL P.approx _ hc hs
  intro i
  exact ⟨P.d i j,P.d i k,P.param i j,P.param i k,
    (s i).S.smoothStructure.property.1.2 _ (P.hd i j) _ (P.hd i k)⟩

theorem jetBounds (j k : ℕ)
    (higher : ∀ A, IsCompact A → A ⊆ P.domain j k → ∀ l : ℕ, ∃ B : ℝ,
      ∀ᶠ i in atTop, ∀ x ∈ A, ‖iteratedFDeriv ℝ (l+2) (P.tr j k i) x‖ ≤ B) :
    JetBounds (P.domain j k) (P.tr j k) := by
  constructor
  · intro A hc hs
    filter_upwards [P.regular j k A hc hs] with i hi x hx
    exact (hi x hx).1
  intro A hc hs l
  match l with
  | 0 =>
    refine ⟨P.a,?_⟩
    filter_upwards [(P.F j).eventualOverlap (P.F k) P.ha P.hL P.approx hc hs] with i hi x hx
    have hv : radial (P.tr j k i x) < P.a := (change_spec ((P.F k).inner i) (hi hx)).1
    rw [norm_iteratedFDeriv_zero]
    refine (pi_norm_le_iff_of_nonneg P.ha.le).mpr fun t => ?_
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (Finset.single_le_sum (fun u _ => sq_nonneg (P.tr j k i x u))
      (Finset.mem_univ t))).trans hv.le
  | 1 =>
    refine ⟨P.L * P.L,?_⟩
    filter_upwards [P.regular j k A hc hs] with i hi x hx
    rw [norm_iteratedFDeriv_one]
    exact (hi x hx).2
  | l+2 => exact higher A hc hs l

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Limits (m b : ℕ → Euclidean n → Mat n) : Prop :=
  (∀ j r t, smoothOnCompacts (disk n P.a) (fun i x => P.matrix j i x r t)
    (fun x => m j x r t)) ∧
  (∀ j r t, smoothOnCompacts (disk n P.a) (fun i x => (P.matrix j i x)⁻¹ r t)
    (fun x => b j x r t)) ∧
  ∀ j k, smoothOnCompacts (P.domain j k) (P.tr j k) (P.limitTr j k)

theorem select (jets : ∀ j k, JetBounds (P.domain j k) (P.tr j k)) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (m b : ℕ → Euclidean n → Mat n),
      (P.subseq ψ hψ).Limits m b := by
  let M : (Bool × ℕ × Fin n × Fin n) → ℕ → Euclidean n → ℝ :=
    fun (v,j,r,t) i x => if v then (P.matrix j i x)⁻¹ r t else P.matrix j i x r t
  have hM : ∀ j, JetBounds (disk n P.a) (M j) := by
    rintro ⟨v,j,r,t⟩
    cases v
    · exact bounds_of_controlled (M := P.matrix j) (B := P.B) (fun i => (P.bounds i j).1) r t
    · exact bounds_of_controlled (M := fun i x => (P.matrix j i x)⁻¹) (B := P.B)
        (fun i => (P.bounds i j).2) r t
  have ht (j k) (x) (hx : x ∈ P.domain j k) :
      Tendsto (fun i => P.tr j k i x) atTop (𝓝 (P.limitTr j k x)) := by
    have H := Support.LimitAtlas.overlap P.ha P.hL P.approx (P.F j) (P.F k)
      _ isCompact_singleton (singleton_subset_iff.mpr hx)
    exact H.2.tendsto_at (mem_singleton x)
  obtain ⟨ψ,m,hψ,hm,hz⟩ := simultaneous P.a M hM
    (fun j : ℕ × ℕ => P.domain j.1 j.2) (fun j => open_overlap P.hL (P.F j.1).limit)
    (fun j => P.tr j.1 j.2) (fun j => P.limitTr j.1 j.2)
    (fun j => jets j.1 j.2) (fun j => ht j.1 j.2)
  exact ⟨ψ,hψ,fun j x r t => m (false,j,r,t) x,fun j x r t => m (true,j,r,t) x,
    fun j r t => hm (false,j,r,t),fun j r t => hm (true,j,r,t),fun j k => hz (j,k)⟩

theorem Limits.manifold [ProperSpace Y] {m b : ℕ → Euclidean n → Mat n}
    (h : P.Limits m b) :
    ∃ S : SmoothManifold n .euclidean Y, ∀ j,
      localChart P.hL (P.F j).limit ∈ S.smoothStructure.val :=
  manifold_of_transitions P.ha P.hL P.dense (fun j => (P.F j).limit) (fun j k => (h.2.2 j k).1)

end ChartSequence
end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit NormalBounds SmoothManifolds.BundleOperationsData
open P202.LeviCivitaData P202.MetricData P202.ConnectionData
open P202.Geometry
attribute [local instance] sliceMetric
variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {Y : Type} [MetricSpace Y]
  {s : ℕ → Slice n ρ K}

theorem smoothOnCompacts.value {D : Set (Euclidean n)} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → Euclidean n → E} {g : Euclidean n → E}
    (h : smoothOnCompacts D f g) {x} (hx : x ∈ D) :
    Tendsto (fun i => f i x) atTop (𝓝 (g x)) := by
  have H := ((h.2 _ isCompact_singleton (singleton_subset_iff.mpr hx)).2 0).tendsto_at
    (mem_singleton x)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp H ε he] with i hi
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.dist_map] using hi

namespace ChartSequence
variable (P : ChartSequence s Y) {m b : ℕ → Euclidean n → Mat n}

set_option maxHeartbeats 800000 in
theorem matrix_pos (j i : ℕ) {x} (hx : x ∈ disk n P.a) : (P.matrix j i x).PosDef := by
  let c : TangentIndex (s i).S := ⟨P.d i j,P.hd i j⟩
  let y := (P.d i j).symm (point x)
  let g := (s i).g
  have hy : y ∈ (tangentBundle (s i).S).baseSet c := by
    rw [(tangentRealization (s i).S).baseSet]
    exact (P.d i j).map_target (P.param i j x hx).1
  change (metricMatrix g c y).PosDef
  have sem : (metricMatrix g c y).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext r t
      simp only [Matrix.conjTranspose_apply,star_trivial]
      exact g.symmetric y _ _
    · intro v
      let w := ∑ r, v r • coordinateVector c r y
      have hn : 0 ≤ P202.MetricData.pairing g y w w := by
        by_cases hw : w = 0
        · simp [hw]
        · exact (g.positive y w hw).le
      simp only [w,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at hn
      simp only [Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,metricMatrix]
      refine hn.trans_eq (Finset.sum_congr rfl fun r _ => ?_)
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_comm (v t)]
      exact congrArg (fun z : ℝ => z * v t) (g.symmetric y _ _)
  exact sem.posDef_iff_det_ne_zero.mpr (LeviCivita.metricMatrix_det_ne_zero g c y hy)

theorem Limits.inverse (h : P.Limits m b) (j : ℕ) {x} (hx : x ∈ disk n P.a) :
    m j x * b j x = 1 := by
  ext r t
  have H : Tendsto (fun i => (P.matrix j i x * (P.matrix j i x)⁻¹) r t) atTop
      (𝓝 ((m j x * b j x) r t)) := by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ => ((h.1 j r k).value hx).mul ((h.2.1 j k t).value hx)
  have e (i) : P.matrix j i x * (P.matrix j i x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (P.matrix_pos j i hx).isUnit)
  simp only [e] at H
  exact tendsto_nhds_unique H tendsto_const_nhds

open scoped Matrix
theorem Limits.positive (h : P.Limits m b) (j : ℕ) {x} (hx : x ∈ disk n P.a) :
    (m j x).PosDef := by
  have sem : (m j x).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext r t
      apply tendsto_nhds_unique _ ((h.1 j r t).value hx)
      have e (i) : P.matrix j i x r t = P.matrix j i x t r := by
        simpa using congrArg (fun M : Mat n => M t r) (P.matrix_pos j i hx).isHermitian
      simp only [Matrix.conjTranspose_apply,star_trivial,e]
      exact (h.1 j t r).value hx
    · intro v
      have H : Tendsto (fun i => star v ⬝ᵥ (P.matrix j i x *ᵥ v)) atTop
          (𝓝 (star v ⬝ᵥ (m j x *ᵥ v))) := by
        simp only [Matrix.mulVec,dotProduct]
        exact tendsto_finsetSum _ fun r _ => tendsto_const_nhds.mul
          (tendsto_finsetSum _ fun t _ => ((h.1 j r t).value hx).mul tendsto_const_nhds)
      exact ge_of_tendsto H (Eventually.of_forall fun i =>
        (P.matrix_pos j i hx).posSemidef.dotProduct_mulVec_nonneg v)
  exact sem.posDef_iff_det_ne_zero.mpr (Matrix.det_ne_zero_of_right_inverse (h.inverse P j hx))

end ChartSequence
end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit
variable {n : ℕ} {D : Set (Euclidean n)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℕ → Euclidean n → E} {g : Euclidean n → E}

theorem smoothOnCompacts.moving (h : smoothOnCompacts D f g) (hd : IsOpen D)
    {x : Euclidean n} (hx : x ∈ D) {y : ℕ → Euclidean n} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i => f i (y i)) atTop (𝓝 (g x)) := by
  have hu : TendstoLocallyUniformlyOn f g atTop D := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hd).mpr
    intro A hs hc
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ((h.2 A hc hs).2 0) ε he] with i hi z hz
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.dist_map]
      using hi z hz
  exact hu.tendsto_comp (h.1.continuousOn x hx) hx (by rwa [hd.nhdsWithin_eq hx])

theorem smoothOnCompacts.deriv (h : smoothOnCompacts D f g)
    {x : Euclidean n} (hx : x ∈ D) :
    Tendsto (fun i => fderiv ℝ (f i) x) atTop (𝓝 (fderiv ℝ g x)) := by
  have H := ((h.2 _ isCompact_singleton (singleton_subset_iff.mpr hx)).2 1).tendsto_at
    (mem_singleton x)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp H ε he] with i hi
  simpa only [show 1 = Nat.succ 0 from rfl,iteratedFDeriv_succ_eq_comp_right,
    iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.dist_map] using hi

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit NormalBounds SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.BundleOperationsData P202.LeviCivitaData P202.MetricData
open P202.Geometry.GreenDivergenceCore (coordinateVector_coordinates)
open scoped ContDiff
variable {n : ℕ} {Y : Type} [MetricSpace Y] {a L : ℝ} {q r : Y}
    {f g : Euclidean n → Y} {S : SmoothManifold n .euclidean Y}

def coords (c : TangentIndex S) (y : Y) (hy : y ∈ c.val.source) :=
  (tangentStructure S).fiberCoordinates.equiv c.val c.property y hy

theorem coords_basis (c : TangentIndex S) (y : Y) (hy : y ∈ c.val.source) (i : Fin n) :
    (coords c y hy).symm (Pi.single i 1) = coordinateVector c i y := by
  apply (coords c y hy).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (coordinateVector_coordinates c y hy i).symm

theorem transition_coordinates (c d : TangentIndex S)
    (hc : Parametrizes c.val a f) (hd : Parametrizes d.val a g)
    (hL : 0 < L) (hf : Inner a L q f) (hg : Inner a L r g)
    {x : Euclidean n} (hx : x ∈ overlap a f r)
    (y : Y) (hy : c.val.symm (point x) = y) (hyc : y ∈ c.val.source) (hyd : y ∈ d.val.source)
    (v : TangentSpace S y) :
    coords d y hyd v = fderiv ℝ (changeOfChart a f g) x (coords c y hyc v) := by
  have ex : c.val y = point x := by rw [← hy,c.val.right_inv (hc x hx.1).1]
  have ex' : (c.val y).val = x := congrArg Subtype.val ex
  have ho : IsOpen (overlap a f r) := open_overlap hL hf
  have smooth : ContDiffOn ℝ ∞ (changeOfChart a f g) (overlap a f r) := fun z hz =>
    (smooth_transition hc hd hL hf hg
      (S.smoothStructure.property.1.2 _ c.property _ d.property) hz).contDiffWithinAt
  have rep : (fun u => changeOfChart a f g (c.val u).val) =ᶠ[𝓝 y] (fun u => (d.val u).val) := by
    have ht : ContinuousAt (fun u => (c.val u).val) y :=
      continuous_subtype_val.continuousAt.comp (c.val.continuousAt hyc)
    filter_upwards [ht.eventually (eventually_mem_set.mpr (ho.mem_nhds (show (c.val y).val ∈ overlap a f r by rw [ex']; exact hx))),
      c.val.open_source.mem_nhds hyc] with u hu hu'
    have H := (transition_agrees hc hd hg hu).2
    change changeOfChart a f g (c.val u).val = (d.val (c.val.symm (c.val u))).val at H
    rwa [c.val.left_inv hu'] at H
  have H := SmoothManifolds.TangentBundle.transition_jacobian S
    (tangentStructure S).fiberCoordinates c.val d.val c.property d.property y hyc hyd
    _ _ ho (by rw [ex']; exact hx) smooth rep v
  rw [ex'] at H
  exact H

theorem pullback (G : P202.MetricData.RiemannianMetric S) (c d : TangentIndex S)
    (hc : Parametrizes c.val a f) (hd : Parametrizes d.val a g)
    (hL : 0 < L) (hf : Inner a L q f) (hg : Inner a L r g)
    {x : Euclidean n} (hx : x ∈ overlap a f r) (i j : Fin n) :
    let z := changeOfChart a f g
    let J := fderiv ℝ z x
    coefficients G c.val c.property x i j =
      ∑ u, ∑ v, J (Pi.single i 1) u * (J (Pi.single j 1) v *
        coefficients G d.val d.property (z x) u v) := by
  let y := c.val.symm (point x)
  have hy := c.val.map_target (hc x hx.1).1
  obtain ⟨ht,eq⟩ := change_spec hg hx
  have ey : d.val.symm (point (changeOfChart a f g x)) = y :=
    (hd _ ht).2.trans (eq.trans (hc x hx.1).2.symm)
  have hyd : y ∈ d.val.source := ey ▸ d.val.map_target (hd _ ht).1
  have jac (l : Fin n) : coords d y hyd (coordinateVector c l y) =
      fderiv ℝ (changeOfChart a f g) x (Pi.single l 1) := by
    rw [transition_coordinates c d hc hd hL hf hg hx y rfl hy hyd]
    exact congrArg _ (coordinateVector_coordinates c y hy l)
  have H := P202.Geometry.SmoothMetrics.bilinear_coordinates (coords d y hyd)
    (G.form y) (coordinateVector c i y) (coordinateVector c j y)
  simp only [jac,coords_basis] at H
  have e (u v : Fin n) : coefficients G d.val d.property (changeOfChart a f g x) u v =
      G.form y (coordinateVector d u y) (coordinateVector d v y) := by
    change metricMatrix G d (d.val.symm (point _)) u v = _
    rw [ey]
    rfl
  dsimp only
  simp only [e]
  exact H

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas.ChartSequence
open MetricLimit NormalBounds SmoothManifolds.BundleOperationsData
attribute [local instance] sliceMetric
variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {Y : Type} [MetricSpace Y]
  {s : ℕ → Slice n ρ K} (P : ChartSequence s Y) {m b : ℕ → Euclidean n → Mat n}

theorem Limits.pullback_metric (h : P.Limits m b) (j k : ℕ) {x} (hx : x ∈ P.domain j k)
    (r t : Fin n) :
    let J := fderiv ℝ (P.limitTr j k) x
    m j x r t = ∑ u, ∑ v, J (Pi.single r 1) u *
      (J (Pi.single t 1) v * m k (P.limitTr j k x) u v) := by
  have hz := h.2.2 j k
  have hv : P.limitTr j k x ∈ disk n P.a := (change_spec (P.F k).limit hx).1
  have hd : IsOpen (disk n P.a) := isOpen_lt (by unfold radial; fun_prop) continuous_const
  have entry (l u : Fin n) :
      Tendsto (fun i => fderiv ℝ (P.tr j k i) x (Pi.single l 1) u) atTop
        (𝓝 (fderiv ℝ (P.limitTr j k) x (Pi.single l 1) u)) := by
    have c : Continuous (fun A : Euclidean n →L[ℝ] Euclidean n => A (Pi.single l 1) u) :=
      (continuous_apply u).comp (continuous_id.clm_apply continuous_const)
    exact (c.tendsto _).comp (hz.deriv hx)
  have eq : (fun i => P.matrix j i x r t) =ᶠ[atTop]
      (fun i => ∑ u, ∑ v, fderiv ℝ (P.tr j k i) x (Pi.single r 1) u *
        (fderiv ℝ (P.tr j k i) x (Pi.single t 1) v * P.matrix k i (P.tr j k i x) u v)) := by
    filter_upwards [(P.F j).eventualOverlap (P.F k) P.ha P.hL P.approx isCompact_singleton
      (singleton_subset_iff.mpr hx)] with i hi
    exact pullback (s i).g ⟨P.d i j,P.hd i j⟩ ⟨P.d i k,P.hd i k⟩
      (P.param i j) (P.param i k) P.hL ((P.F j).inner i) ((P.F k).inner i)
      (hi (mem_singleton x)) r t
  exact tendsto_nhds_unique (((h.1 j r t).value hx.1).congr' eq)
    (tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      (entry r u).mul ((entry t v).mul ((h.1 k u v).moving hd hv (hz.value hx))))

end IndexGeometry.GEO12.LimitAtlas.ChartSequence

namespace IndexGeometry.GEO12.LimitAtlas
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.BundleOperationsData
open SmoothManifolds.FrameData SmoothManifolds.BundleMetrics
open P202.LeviCivitaData P202.MetricData P202.ConnectionData
open scoped ContDiff Matrix
variable {n : ℕ} {Y : Type} [MetricSpace Y] {S : SmoothManifold n .euclidean Y}

def chartForm (c : TangentIndex S) (m : Euclidean n → ChartSequence.Mat n)
    (y : Y) (hy : y ∈ c.val.source) : LinearMap.BilinForm ℝ (TangentSpace S y) :=
  (m (c.val y).val).toBilin'.compl₁₂ (coords c y hy).toLinearMap (coords c y hy).toLinearMap

theorem chartForm_basis (c : TangentIndex S) (m : Euclidean n → ChartSequence.Mat n)
    (y : Y) (hy : y ∈ c.val.source) (r t : Fin n) :
    chartForm c m y hy (coordinateVector c r y) (coordinateVector c t y) = m (c.val y).val r t := by
  rw [← coords_basis c y hy,← coords_basis c y hy]
  change (m _).toBilin' (coords c y hy ((coords c y hy).symm _))
    (coords c y hy ((coords c y hy).symm _)) = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,Matrix.toBilin'_single]

theorem chartForm_symmetric (c : TangentIndex S) (m : Euclidean n → ChartSequence.Mat n)
    (y : Y) (hy : y ∈ c.val.source) (hm : (m (c.val y).val).PosDef) (v w : TangentSpace S y) :
    chartForm c m y hy v w = chartForm c m y hy w v := by
  have hs : (m (c.val y).val).IsSymm := by
    ext i j
    simpa using congrArg (fun M : ChartSequence.Mat n => M i j) hm.isHermitian
  exact (Matrix.isSymm_toBilin'_iff_isSymm.mpr hs).eq (coords c y hy v) (coords c y hy w)

theorem chartForm_positive (c : TangentIndex S) (m : Euclidean n → ChartSequence.Mat n)
    (y : Y) (hy : y ∈ c.val.source) (hm : (m (c.val y).val).PosDef)
    (v : TangentSpace S y) (hv : v ≠ 0) : 0 < chartForm c m y hy v v := by
  have h := hm.dotProduct_mulVec_pos ((map_ne_zero_iff _ (coords c y hy).injective).mpr hv)
  change 0 < (m _).toBilin' (coords c y hy v) (coords c y hy v)
  rw [Matrix.toBilin'_apply']
  simpa using h

theorem chartForm_smooth (c d : TangentIndex S) (m : Euclidean n → ChartSequence.Mat n)
    {U : Set (Euclidean n)} (ho : IsOpen U) (hm : ∀ r t, ContDiffOn ℝ ∞ (fun x => m x r t) U)
    (H : ∀ y, LinearMap.BilinForm ℝ (TangentSpace S y))
    (eq : ∀ y (hy : y ∈ c.val.source), H y = chartForm c m y hy)
    (y : Y) (hy : y ∈ c.val.source) (hx : (c.val y).val ∈ U)
    (hd : y ∈ (tangentBundle S).baseSet d) (i j : Fin n) :
    VectorSmoothAt S.smoothStructure.val
      (fun p => H p (coordinateVector d i p) (coordinateVector d j p)) y := by
  let B := tangentBundle S
  let v := fun (l : Fin n) (p : Y) => coordinateMap B c p (coordinateVector d l p)
  have hc : y ∈ B.baseSet c := by rw [(tangentRealization S).baseSet]; exact hy
  have hv (l r : Fin n) : VectorSmoothAt S.smoothStructure.val (fun p => v l p r) y :=
    (transitionVector_smoothAt B d c (Pi.single l 1) y hd hc).postcomp
      (ContinuousLinearMap.proj (R := ℝ) r).contDiff
  have hm' (r t : Fin n) : VectorSmoothAt S.smoothStructure.val
      (fun p => m (c.val p).val r t) y :=
    SmoothManifolds.BundleOperations.vectorSmoothAt_of_chart S _ y c.val c.property hy
      U ho hx (fun x => m x r t) (hm r t) EventuallyEq.rfl
  have h : VectorSmoothAt S.smoothStructure.val
      (fun p => ∑ r, ∑ t, v i p r * m (c.val p).val r t * v j p t) y := by
    apply VectorSmoothAt.sum
    intro r
    apply VectorSmoothAt.sum
    intro t
    exact ((((hv i r).prod (hm' r t)).postcomp (contDiff_fst.mul contDiff_snd)).prod
      (hv j t)).postcomp (contDiff_fst.mul contDiff_snd)
  apply h.congr
  filter_upwards [c.val.open_source.mem_nhds hy] with p hp
  have hb : p ∈ B.baseSet c := by rw [(tangentRealization S).baseSet]; exact hp
  have hv' (l) : v l p = coords c p hp (coordinateVector d l p) := by
    unfold v
    rw [coordinateMap_of_mem B c p hb]
    exact (tangentRealization S).coordinates c p hp _
  change _ = H p _ _
  rw [eq p hp, hv',hv']
  exact (Matrix.toBilin'_apply _ _ _).symm

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas.ChartSequence
open MetricLimit NormalBounds SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open SmoothManifolds.TangentData P202.LeviCivitaData
attribute [local instance] sliceMetric
variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {Y : Type} [MetricSpace Y]
  {s : ℕ → Slice n ρ K} (P : ChartSequence s Y) {m b : ℕ → Euclidean n → Mat n}
  {S : SmoothManifold n .euclidean Y}

abbrev chart (j : ℕ) := localChart P.hL (P.F j).limit

abbrev idx (hc : ∀ j, P.chart j ∈ S.smoothStructure.val) (j : ℕ) : TangentIndex S :=
  ⟨P.chart j,hc j⟩

theorem Limits.agree (h : P.Limits m b) (hc : ∀ j, P.chart j ∈ S.smoothStructure.val)
    (j k : ℕ) (y : Y) (hj : y ∈ (P.chart j).source) (hk : y ∈ (P.chart k).source) :
    chartForm (P.idx hc j) (m j) y hj = chartForm (P.idx hc k) (m k) y hk := by
  let c := P.idx hc j
  let d := P.idx hc k
  let x := (P.chart j y).val
  have hx : x ∈ P.domain j k := by
    refine ⟨(P.chart j).map_source hj,?_⟩
    change (P.chart j).symm (P.chart j y) ∈ (P.chart k).source
    rwa [(P.chart j).left_inv hj]
  have e : P.limitTr j k x = (P.chart k y).val := by
    change (P.chart k ((P.chart j).symm (P.chart j y))).val = _
    rw [(P.chart j).left_inv hj]
  have jac (l : Fin n) : coords d y hk (coordinateVector c l y) =
      fderiv ℝ (P.limitTr j k) x (Pi.single l 1) := by
    have cj : Parametrizes c.val P.a (P.F j).h := fun _ hv => ⟨hv,rfl⟩
    have ck : Parametrizes d.val P.a (P.F k).h := fun _ hv => ⟨hv,rfl⟩
    rw [transition_coordinates c d cj ck P.hL (P.F j).limit (P.F k).limit hx y
      ((P.chart j).left_inv hj) hj hk,← coords_basis c y hj,LinearEquiv.apply_symm_apply]
    rfl
  have basis (r t) : chartForm c (m j) y hj (coordinateVector c r y) (coordinateVector c t y) =
      chartForm d (m k) y hk (coordinateVector c r y) (coordinateVector c t y) := by
    rw [chartForm_basis]
    change m j x r t = _
    have H := h.pullback_metric P j k hx r t
    dsimp only at H
    rw [e] at H
    refine H.trans ?_
    have hform := P202.Geometry.SmoothMetrics.bilinear_coordinates (coords d y hk)
      (chartForm d (m k) y hk) (coordinateVector c r y) (coordinateVector c t y)
    simp only [jac,coords_basis,chartForm_basis] at hform
    exact hform.symm
  ext v w
  have h1 := P202.Geometry.SmoothMetrics.bilinear_coordinates (coords c y hj)
    (chartForm c (m j) y hj) v w
  have h2 := P202.Geometry.SmoothMetrics.bilinear_coordinates (coords c y hj)
    (chartForm d (m k) y hk) v w
  simp only [coords_basis,basis] at h1 h2
  exact h1.trans h2.symm

theorem Limits.metric (h : P.Limits m b) (hc : ∀ j, P.chart j ∈ S.smoothStructure.val) :
    ∃ G : P202.MetricData.RiemannianMetric S,
      ∀ j x, x ∈ disk n P.a → coefficients G (P.chart j) (hc j) x = m j x := by
  choose atPoint covers using chart_cover P.ha P.hL P.dense (fun j => (P.F j).limit)
  let H := fun y => chartForm (P.idx hc (atPoint y)) (m (atPoint y)) y (covers y)
  have eq (j y) (hy : y ∈ (P.chart j).source) :
      H y = chartForm (P.idx hc j) (m j) y hy :=
    h.agree P hc _ j y (covers y) hy
  have pos (y) : (m (atPoint y) (P.chart (atPoint y) y).val).PosDef :=
    h.positive P _ ((P.chart (atPoint y)).map_source (covers y))
  have ho : IsOpen (disk n P.a) := isOpen_lt (by unfold radial; fun_prop) continuous_const
  let G : P202.MetricData.RiemannianMetric S :=
    { form := H
      symmetric := fun y => chartForm_symmetric (P.idx hc _) (m _) y (covers y) (pos y)
      positive := fun y => chartForm_positive (P.idx hc _) (m _) y (covers y) (pos y)
      smooth := fun d r t y hy => chartForm_smooth (P.idx hc (atPoint y)) d (m (atPoint y))
        ho (fun u v => (h.1 _ u v).1) H (eq _) y (covers y)
        ((P.chart (atPoint y)).map_source (covers y)) hy r t }
  refine ⟨G,fun j x hx => ?_⟩
  have ht : point x ∈ (P.chart j).target := hx
  let y := (P.chart j).symm (point x)
  have hy : y ∈ (P.chart j).source := (P.chart j).map_target ht
  ext r t
  change H y (coordinateVector (P.idx hc j) r y) (coordinateVector (P.idx hc j) t y) = _
  rw [eq j y hy,chartForm_basis]
  change m j (P.chart j ((P.chart j).symm (point x))).val r t = _
  rw [(P.chart j).right_inv ht]
  rfl

end IndexGeometry.GEO12.LimitAtlas.ChartSequence

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit NormalBounds SmoothManifolds.AtlasData P202.CompleteExponentialData
attribute [local instance] sliceMetric
variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {Y : Type} [MetricSpace Y]
  {s : ℕ → Slice n ρ K}

theorem smoothOnCompacts.congr_limit {D : Set (Euclidean n)} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → Euclidean n → E} {g z : Euclidean n → E}
    (h : smoothOnCompacts D f g) (hd : IsOpen D) (e : EqOn z g D) :
    smoothOnCompacts D f z := by
  refine ⟨h.1.congr e,fun A hc hs => ⟨(h.2 A hc hs).1,fun k => ?_⟩⟩
  apply ((h.2 A hc hs).2 k).congr_right
  intro x hx
  have he := Filter.eventuallyEq_of_mem (hd.mem_nhds (hs hx)) e
  exact (he.iteratedFDeriv ℝ k).eq_of_nhds.symm

namespace ChartSequence

variable (P : ChartSequence s Y) {m b : ℕ → Euclidean n → Mat n}

theorem Limits.realize [ProperSpace Y] (h : P.Limits m b)
    {S : SmoothManifold n .euclidean Y}
    (hc : ∀ j, P.chart j ∈ S.smoothStructure.val) (G : P202.MetricData.RiemannianMetric S)
    (hg : ∀ j x, x ∈ disk n P.a → coefficients G (P.chart j) (hc j) x = m j x)
    (length : ∀ x y, lengthDistance G x y = dist x y) :
    realization s P.p P.u P.a P.L P.F := by
  refine ⟨S,G,P.chart,hc,P.d,P.hd,length,inferInstance,?_,h.2.2⟩
  intro j
  refine ⟨rfl,rfl,fun _ _ => rfl,fun i => ⟨P.normal i j,P.eq i j⟩,fun r t => ?_⟩
  have ho : IsOpen (disk n P.a) := isOpen_lt (by unfold radial; fun_prop) continuous_const
  exact (h.1 j r t).congr_limit ho fun x hx => congrArg (fun M : Mat n => M r t) (hg j x hx)

end ChartSequence
end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit NormalBounds SmoothManifolds.AtlasData P202.CompleteExponentialData
attribute [local instance] sliceMetric

theorem extraction_of_estimates
    (higher : ∀ {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {s : ℕ → Slice n ρ K}
      {Y : Type} [MetricSpace Y] [ProperSpace Y] (P : ChartSequence s Y)
      (j k : ℕ) (A), IsCompact A → A ⊆ P.domain j k → ∀ l : ℕ, ∃ B : ℝ,
        ∀ᶠ i in atTop, ∀ x ∈ A, ‖iteratedFDeriv ℝ (l+2) (P.tr j k i) x‖ ≤ B)
    (distance : ∀ {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {s : ℕ → Slice n ρ K}
      {Y : Type} [MetricSpace Y] [ProperSpace Y] (P : ChartSequence s Y), Geo05.LengthSpace Y →
      ∀ {m b}, P.Limits m b → ∀ {S : SmoothManifold n .euclidean Y}
        (hc : ∀ j, P.chart j ∈ S.smoothStructure.val) (G : P202.MetricData.RiemannianMetric S),
        (∀ j x, x ∈ disk n P.a → coefficients G (P.chart j) (hc j) x = m j x) →
        ∀ x y, lengthDistance G x y = dist x y) :
    extraction := by
  intro n ρ hρ K s
  obtain ⟨φ,Y,M,hY,hφ,hlen,⟨P⟩⟩ := chart_sequence hρ s
  obtain ⟨ψ,hψ,m,b,h⟩ := P.select (fun j k => P.jetBounds j k (higher P j k))
  let Q := P.subseq ψ hψ
  obtain ⟨S,hc⟩ := h.manifold Q
  obtain ⟨G,hg⟩ := h.metric Q hc
  exact ⟨φ ∘ ψ,fun i => sliceMetric (s (φ (ψ i))),Y,M,hY,Q.p,Q.u,Q.a,Q.L,Q.F,
    hφ.comp hψ,fun _ _ _ => rfl,hlen,Q.approx,Q.ha,Q.haρ,Q.hL,Q.base,Q.marked,Q.dense,
    h.realize Q hc G hg (distance Q hlen h hc G hg)⟩

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit P202.CompleteExponentialData P202.Geometry
open P202.Geometry.CompleteExponentialMinimizers SmoothManifolds.AtlasData
variable {n : ℕ} {Y : Type} [MetricSpace Y]

theorem preconnected_of_length (h : Geo05.LengthSpace Y) : PreconnectedSpace Y := by
  apply preconnectedSpace_iff_univ.mpr
  apply isPreconnected_of_forall_pair
  intro x _ y _
  have lt : Geo05.intrinsicDist x y < ⊤ := by rw [h]; exact edist_lt_top _ _
  obtain ⟨a,b,c,⟨hab,hc⟩,ha,hb,_⟩ := Geo05.exists_curveLength_lt_of_intrinsicDist_lt lt
  exact ⟨c '' Icc a b,subset_univ _,⟨a,left_mem_Icc.mpr hab,ha⟩,⟨b,right_mem_Icc.mpr hab,hb⟩,
    isPreconnected_Icc.image c hc⟩

theorem compare_by_midpoints (d D : Y → Y → ℝ)
    (tri : ∀ x z y, D x y ≤ D x z + D z y)
    (mid : ∀ x y ε, 0 < ε → ∃ z, d x z ≤ d x y / 2 + ε ∧ d z y ≤ d x y / 2 + ε)
    {r : ℝ} (hr : 0 < r) (small : ∀ x y, d x y < r → D x y ≤ d x y) :
    ∀ x y, D x y ≤ d x y := by
  have step (k : ℕ) : ∀ x y, d x y < (k+1 : ℝ)*r → D x y ≤ d x y := by
    induction k with
    | zero => simpa using small
    | succ k ih =>
      intro x y hxy
      push_cast at hxy
      have gap : 0 < (k+1 : ℝ)*r - d x y/2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      apply le_of_forall_pos_le_add
      intro ε he
      let t := min (ε/2) (((k+1 : ℝ)*r - d x y/2)/2)
      obtain ⟨z,h1,h2⟩ := mid x y t (lt_min (half_pos he) (half_pos gap))
      have ht : t ≤ ε/2 := min_le_left _ _
      have ht' : t ≤ ((k+1 : ℝ)*r - d x y/2)/2 := min_le_right _ _
      exact (tri x z y).trans ((add_le_add (ih x z (by linarith))
        (ih z y (by linarith))).trans (by linarith))
  intro x y
  obtain ⟨k,hk⟩ := exists_nat_gt (d x y / r)
  exact step k x y (by linarith [(div_lt_iff₀ hr).mp hk])

theorem global_distance {S : SmoothManifold n .euclidean Y}
    (G : P202.MetricData.RiemannianMetric S) (hlen : Geo05.LengthSpace Y)
    {a : ℝ} (ha : 0 < a) {q : ℕ → Y} (dense : DenseRange q)
    (rad : ∀ j y, dist (q j) y < a → lengthDistance G (q j) y = dist (q j) y) :
    ∀ x y, lengthDistance G x y = dist x y := by
  let : PreconnectedSpace Y := preconnected_of_length hlen
  have loc (x y : Y) (h : dist x y < a) : lengthDistance G x y = dist x y := by
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (dense x)
    have hd := ht.dist (tendsto_const_nhds (x := y))
    have hg := (lengthDistance_continuous G).continuousAt.tendsto.comp
      (ht.prodMk_nhds (tendsto_const_nhds (x := y)))
    apply tendsto_nhds_unique hg
    apply hd.congr'
    filter_upwards [hd.eventually (gt_mem_nhds h)] with i hi
    obtain ⟨j,hj⟩ := hu i
    change dist (u i) y = lengthDistance G (u i) y
    change dist (u i) y < a at hi
    rw [← hj] at hi ⊢
    exact (rad j y hi).symm
  have upper := compare_by_midpoints dist (lengthDistance G) (lengthDistance_triangle G)
    (fun x y ε he => by
      obtain ⟨z,_,hz⟩ := Geo05.hasApproximateMidpoints_of_lengthSpace hlen x y ε he
      exact ⟨z,hz⟩) ha (fun x y h => (loc x y h).le)
  have reverse (x y) (h : lengthDistance G x y < a/2) : dist x y ≤ lengthDistance G x y := by
    by_cases hh : dist x y < a
    · exact (loc x y hh).ge
    obtain ⟨l,r,c,hl,hr,hs⟩ := short_competitor G x y h
    have hc : ContinuousOn (fun t => dist x (c t)) (Icc l r) :=
      (continuous_const.dist continuous_id).comp_continuousOn c.continuousOn
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc c.ordered hc
      (show a/2 ∈ Icc (dist x (c l)) (dist x (c r)) by
        rw [hl,hr,dist_self]; constructor <;> linarith)
    change dist x (c t) = a/2 at he
    have bound := (lengthDistance_le_length G
      (PiecewiseCurves.restrict c l t le_rfl ht.1 ht.2)).trans
      (NormalMinimality.length_restrict_le G c le_rfl ht.1 ht.2)
    change lengthDistance G (c l) (c t) ≤ _ at bound
    rw [hl,loc x (c t) (by linarith),he] at bound
    linarith
  have lower := compare_by_midpoints (lengthDistance G) dist dist_triangle
    (fun x y ε he => by
      have hn := lengthDistance_nonneg G x y
      obtain ⟨z,hz,hz'⟩ := approximate_sphere_crossing G x y (div_nonneg hn (by norm_num : (0:ℝ) ≤ 2))
        (half_le_self hn) he
      exact ⟨z,by linarith,by linarith⟩) (half_pos ha) reverse
  exact fun x y => le_antisymm (upper x y) (lower x y)

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit NormalBounds SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open SmoothManifolds.TangentData P202.MetricData P202.LeviCivitaData P202.ExponentialData
open P202.Geometry P202.Geometry.NormalMinimality
attribute [local instance] sliceMetric
variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {Y : Type} [MetricSpace Y]
  {s : ℕ → Slice n ρ K} {S : SmoothManifold n .euclidean Y}

theorem form_eq_matrix (G : P202.MetricData.RiemannianMetric S)
    (c : TangentIndex S) (y) (hy : y ∈ c.val.source) (u v : TangentSpace S y) :
    G.form y u v = (metricMatrix G c y).toBilin' (coords c y hy u) (coords c y hy v) := by
  have H := SmoothMetrics.bilinear_coordinates (coords c y hy) (G.form y) u v
  simp only [coords_basis] at H
  refine H.trans ?_
  rw [Matrix.toBilin'_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,mul_comm (metricMatrix G c y i j)]
  rfl

namespace ChartSequence
variable (P : ChartSequence s Y) {m b : ℕ → Euclidean n → Mat n}

set_option maxHeartbeats 600000 in
theorem gauss (i j : ℕ) {x} (hx : x ∈ disk n P.a) (w : Euclidean n) :
    (P.matrix j i x).toBilin' x w = ∑ l, x l * w l := by
  let t := s i
  let p := (P.F j).b i
  let d := P.d i j
  obtain ⟨E,he,hd⟩ := P.normal i j
  let v := E.symm x
  have hv : tangentNorm t.g p v < ρ := by
    rw [ExponentialNormalCoordinates.orthonormal_norm_formula _ _ _ he]
    exact lt_trans (show radial x < P.a from hx) (by linarith [P.ha,P.haρ])
  obtain ⟨h0,hq,_⟩ := normal_chart_exp t.g t.F p E ρ d hd v hv
  let q := fiberExponential t.F p v
  let c : TangentIndex t.S := ⟨d,hd.2.1⟩
  let L := P202.GaussData.fiberDifferential t.F p v d hd.2.1 hd.2.2.1 d hd.2.1 hq
  have hL (z) : coords c q hq (L z) = E z :=
    normal_chart_fiberDifferential t.g t.F p E ρ d hd v hv d hd.2.1 hd.2.2.1 z
  have hG : t.g.form q (L v) (L (E.symm w)) = t.g.form p v (E.symm w) :=
    GaussLemma.gauss_lemma t.S t.g t.C t.lc t.F t.flow p v h0 d hd.2.1 hd.2.2.1
      d hd.2.1 hq (E.symm w)
  have H := form_eq_matrix t.g c q hq (L v) (L (E.symm w))
  rw [hL,hL,E.apply_symm_apply w,show E v = x from E.apply_symm_apply x] at H
  have hq' : q = d.symm (point x) := (hd.2.2.2.2.2 (point x) hv).2
  have hM : P.matrix j i x = metricMatrix t.g c q := by rw [hq']; rfl
  rw [hM,← H,hG]
  have ortho := Support.NormalBounds.orthonormal_pair t.g p E he v (E.symm w)
  rw [E.apply_symm_apply w,show E v = x from E.apply_symm_apply x] at ortho
  exact ortho

theorem Limits.gauss (h : P.Limits m b) (j : ℕ) {x} (hx : x ∈ disk n P.a) (w : Euclidean n) :
    (m j x).toBilin' x w = ∑ l, x l * w l := by
  have H : Tendsto (fun i => (P.matrix j i x).toBilin' x w) atTop (𝓝 ((m j x).toBilin' x w)) := by
    simp only [Matrix.toBilin'_apply]
    exact tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      (tendsto_const_nhds.mul ((h.1 j u v).value hx)).mul tendsto_const_nhds
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
    (P.gauss i j hx w).symm))

end ChartSequence
end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open SmoothManifolds.TangentData P202.MetricData P202.LeviCivitaData P202.CurveData
open P202.Geometry P202.Geometry.NormalMinimality P202.CompleteExponentialData
open P202.Geometry.CompleteExponentialMinimizers
variable {n : ℕ} {Y : Type} [MetricSpace Y] {S : SmoothManifold n .euclidean Y}

def RadialChart (G : P202.MetricData.RiemannianMetric S) (c : TangentIndex S) : Prop :=
  ∀ y, y ∈ c.val.source → ∀ w : Euclidean n,
    (metricMatrix G c y).toBilin' (c.val y).val w = ∑ l, (c.val y).val l * w l

variable {G : P202.MetricData.RiemannianMetric S} {c : TangentIndex S}

theorem radial_sq (x : Euclidean n) : radial x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem radial_deriv {x : ℝ → Euclidean n} {t : ℝ} {v : Euclidean n} (h : HasDerivAt x v t) :
    HasDerivAt (fun u => radial (x u) ^ 2) (2 * ∑ i, x t i * v i) t := by
  simp_rw [radial_sq,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  simpa [mul_assoc] using! (hasDerivAt_pi.mp h i).pow 2

theorem RadialChart.bound (h : RadialChart G c) (y) (hy : y ∈ c.val.source)
    (v : TangentSpace S y) :
    |∑ i, (c.val y).val i * coords c y hy v i| ≤ radial (c.val y).val * tangentNorm G y v := by
  let x := (c.val y).val
  let u := (coords c y hy).symm x
  have eu : coords c y hy u = x := LinearEquiv.apply_symm_apply _ _
  have hn : tangentNorm G y u = radial x := by
    unfold tangentNorm radial
    change Real.sqrt (G.form y u u) = _
    rw [form_eq_matrix G c y hy,eu,h y hy]
    simp only [x,sq]
  have H := abs_pairing_le G y u v
  change |G.form y u v| ≤ _ at H
  rw [form_eq_matrix G c y hy,eu,h y hy,hn] at H
  exact H

theorem RadialChart.displacement (h : RadialChart G c) {l r : ℝ}
    (γ : PiecewiseC1Curve S l r) (hs : ∀ t ∈ Icc l r, γ t ∈ c.val.source) :
    |radial (c.val (γ r)).val - radial (c.val (γ l)).val| ≤ length G γ := by
  classical
  let X := fun t => (c.val (γ t)).val
  let H := fun t => if ht : γ t ∈ c.val.source then
    ∑ i, X t i * coords c (γ t) ht (velocity S γ t) i else 0
  have hX : ContinuousOn X (Icc l r) :=
    (continuous_subtype_val.comp_continuousOn c.val.continuousOn).comp γ.continuousOn hs
  have hr : Continuous (radial (n := n)) := by unfold radial; fun_prop
  apply radius_displacement_le_integral γ.ordered (radial ∘ X) H (speed G γ) (breakpoints γ)
    (hr.comp_continuousOn hX) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ _ => SmoothMetrics.tangentNorm_nonneg G _ _) (PiecewiseCurves.speed_integrable G γ)
  intro t ht ht'
  have hd := PiecewiseCurves.hasVelocityAt_coordinates
    (PiecewiseCurves.hasVelocityAt_off_breakpoints γ ht ht') c.val c.property (hs t ht)
  dsimp only [H]
  rw [dite_eq_left (hs t ht)]
  exact ⟨radial_deriv hd,h.bound _ (hs t ht) _⟩

theorem first_radius {l r : ℝ} (hlr : l ≤ r) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l r))
    (h : f l ≤ f r) :
    ∃ t ∈ Icc l r, f t = f r ∧ ∀ u ∈ Icc l t, f u ≤ f r := by
  have hc : IsCompact (Icc l r ∩ f ⁻¹' {f r}) :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t,⟨ht,e⟩,hmin⟩ := hc.exists_isMinOn
    ⟨r,right_mem_Icc.mpr hlr,rfl⟩ continuousOn_id
  refine ⟨t,ht,e,fun u hu => ?_⟩
  by_contra! hbad
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc hu.1
    (hf.mono (Icc_subset_Icc_right (hu.2.trans ht.2))) ⟨h,hbad.le⟩
  have htv : t ≤ v := hmin (show v ∈ Icc l r ∩ f ⁻¹' {f r} from
    ⟨⟨hv.1,hv.2.trans (hu.2.trans ht.2)⟩,ev⟩)
  exact hbad.ne ((show f t = f r from e).symm.trans (congrArg f (le_antisymm (htv.trans hv.2) hu.2)))

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open SmoothManifolds.TangentData P202.MetricData P202.LeviCivitaData P202.CurveData
open P202.Geometry P202.Geometry.NormalMinimality P202.CompleteExponentialData
open P202.Geometry.CompleteExponentialMinimizers
variable {n : ℕ} {Y : Type} [MetricSpace Y] {S : SmoothManifold n .euclidean Y}
    {G : P202.MetricData.RiemannianMetric S} {c : TangentIndex S}

theorem RadialChart.unit_speed (h : RadialChart G c) (y) (hy : y ∈ c.val.source)
    {x : Euclidean n} {t : ℝ} (ht : 0 < t) (he : (c.val y).val = t • x) :
    tangentNorm G y ((coords c y hy).symm x) = radial x := by
  have H := h y hy x
  rw [he,map_smul,LinearMap.smul_apply,smul_eq_mul] at H
  have e : (metricMatrix G c y).toBilin' x x = ∑ i, x i ^ 2 := by
    apply mul_left_cancel₀ ht.ne'
    simpa only [Pi.smul_apply,smul_eq_mul,sq,Finset.mul_sum,mul_assoc] using H
  unfold tangentNorm radial
  change Real.sqrt (G.form y _ _) = _
  rw [form_eq_matrix G c y hy,LinearEquiv.apply_symm_apply,e]

set_option maxHeartbeats 600000 in
theorem RadialChart.upper (h : RadialChart G c) (x : Euclidean n)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, point (t • x) ∈ c.val.target) :
    lengthDistance G (c.val.symm (point 0)) (c.val.symm (point x)) ≤ radial x := by
  let z : ℝ → Euclidean n := fun t => t • x
  let f := fun t => c.val.symm (point (z t))
  have hz : ContDiff ℝ 1 z := contDiff_id.smul contDiff_const
  have hsrc (t) (ht' : t ∈ Icc (0:ℝ) 1) : f t ∈ c.val.source := c.val.map_target (ht t ht')
  have he (t) (ht' : t ∈ Icc (0:ℝ) 1) : (c.val (f t)).val = z t :=
    congrArg Subtype.val (c.val.right_inv (ht t ht'))
  have hf : ContinuousOn f (Icc 0 1) :=
    c.val.symm.continuousOn.comp (hz.continuous.subtype_mk _).continuousOn ht
  have hc : CoordinateC1On S f (Icc 0 1) := by
    intro t h'
    exact ⟨c.val,c.property,hsrc t h',z,hz.contDiffAt,(he t h').symm,
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin he⟩
  let γ : PiecewiseC1Curve S 0 1 :=
    { ordered := zero_le_one
      toFun := f
      continuousOn := hf
      pieces := 1
      node := ![0,1]
      monotone_node := by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num at *
      first_node := rfl
      last_node := rfl
      regular := by intro i; fin_cases i; exact hc }
  have bound (t) (ht' : t ∈ Ioo (0:ℝ) 1) : speed G γ t ≤ radial x := by
    have hu := Ioo_subset_Icc_self ht'
    have nh := Icc_mem_nhds ht'.1 ht'.2
    have eq : (fun u => (c.val (f u)).val) =ᶠ[𝓝[Icc (0:ℝ) 1] t] z :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin he
    have hv := PiecewiseCurves.velocity_eq_coordinateExtension
      (hf.continuousAt nh) nh c.val c.property (hsrc t hu) hz.contDiffAt eq
    have dz : HasDerivAt z x t := by simpa [z] using (hasDerivAt_id' t).smul_const x
    change tangentNorm G (f t) (velocity S f t) ≤ _
    rw [hv,dz.deriv]
    exact (h.unit_speed _ (hsrc t hu) ht'.1 (he t hu)).le
  have hl : length G γ ≤ radial x := by
    have J := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (PiecewiseCurves.speed_integrable G γ)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => radial x)
        MeasureTheory.volume 0 1) bound
    simpa only [length,intervalIntegral.integral_const,sub_zero,one_smul] using J
  have distle := (lengthDistance_le_length G γ).trans hl
  change lengthDistance G (f 0) (f 1) ≤ _ at distle
  simpa only [f,z,zero_smul,one_smul] using distle

theorem RadialChart.lower [PreconnectedSpace Y] (h : RadialChart G c)
    {a : ℝ} {p : Y} (src : c.val.source = ball p a)
    (hr : ∀ y ∈ c.val.source, radial (c.val y).val = dist p y)
    (y : Y) (hy : y ∈ c.val.source) : dist p y ≤ lengthDistance G p y := by
  by_contra! bad
  obtain ⟨l,r,γ,hl,hr',short⟩ := short_competitor G p y bad
  have hc : ContinuousOn (fun t => dist p (γ t)) (Icc l r) :=
    (continuous_const.dist continuous_id).comp_continuousOn γ.continuousOn
  obtain ⟨t,ht,he,hs⟩ := first_radius γ.ordered hc (by simp [hl,hr'])
  change dist p (γ t) = dist p (γ r) at he
  rw [hr'] at he
  have inside (u) (hu : u ∈ Icc l t) : γ u ∈ c.val.source := by
    rw [src,mem_ball,dist_comm]
    have hu' : dist p (γ u) ≤ dist p (γ r) := hs u hu
    rw [hr'] at hu'
    rw [src,mem_ball,dist_comm] at hy
    exact hu'.trans_lt hy
  have H := (h.displacement (PiecewiseCurves.restrict γ l t le_rfl ht.1 ht.2) inside).trans
    (length_restrict_le G γ le_rfl ht.1 ht.2)
  change |radial (c.val (γ t)).val - radial (c.val (γ l)).val| ≤ _ at H
  rw [hr _ (inside t (right_mem_Icc.mpr ht.1)),hr _ (inside l (left_mem_Icc.mpr ht.1)),
    he,hl,dist_self,sub_zero,abs_of_nonneg dist_nonneg] at H
  exact short.not_ge H

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas.ChartSequence
open MetricLimit NormalBounds SmoothManifolds.AtlasData P202.CompleteExponentialData
attribute [local instance] sliceMetric
variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {Y : Type} [MetricSpace Y]
  {s : ℕ → Slice n ρ K} (P : ChartSequence s Y) {m b : ℕ → Euclidean n → Mat n}

theorem Limits.distance (h : P.Limits m b) (hlen : Geo05.LengthSpace Y)
    {S : SmoothManifold n .euclidean Y} (hc : ∀ j, P.chart j ∈ S.smoothStructure.val)
    (G : P202.MetricData.RiemannianMetric S)
    (hg : ∀ j x, x ∈ disk n P.a → coefficients G (P.chart j) (hc j) x = m j x) :
    ∀ x y, lengthDistance G x y = dist x y := by
  let : PreconnectedSpace Y := preconnected_of_length hlen
  apply global_distance G hlen P.ha P.dense
  intro j y hy
  let d := P.idx hc j
  have hy' : y ∈ d.val.source := mem_ball.mpr ((dist_comm _ _).trans_lt hy)
  have rad : RadialChart G d := by
    intro u hu w
    have hx : (d.val u).val ∈ disk n P.a := d.val.map_source hu
    have H := h.gauss P j hx w
    rw [← hg j _ hx] at H
    change (P202.LeviCivitaData.metricMatrix G d (d.val.symm (d.val u))).toBilin'
      (d.val u).val w = _ at H
    rwa [d.val.left_inv hu] at H
  have norm (u) (hu : u ∈ d.val.source) : radial (d.val u).val = dist (P.F j).q u := by
    have H := (P.F j).limit.2.1 (d.val u).val (le_of_lt (d.val.map_source hu))
    change dist (d.val.symm (d.val u)) (P.F j).q = _ at H
    rw [d.val.left_inv hu,dist_comm] at H
    exact H.symm
  refine le_antisymm ?_ (rad.lower rfl norm y hy')
  have hx : (d.val y).val ∈ disk n P.a := d.val.map_source hy'
  have H := rad.upper (d.val y).val (fun t ht =>
    Support.NormalBounds.disk_star _ hx t ht)
  change lengthDistance G ((P.F j).h 0) (d.val.symm (d.val y)) ≤ _ at H
  rwa [(P.F j).limit.1,d.val.left_inv hy',norm y hy'] at H

end IndexGeometry.GEO12.LimitAtlas.ChartSequence
namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit
attribute [local instance] sliceMetric

theorem extraction_of_transition_bounds
    (higher : ∀ {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {s : ℕ → Slice n ρ K}
      {Y : Type} [MetricSpace Y] [ProperSpace Y] (P : ChartSequence s Y)
      (j k : ℕ) (A), IsCompact A → A ⊆ P.domain j k → ∀ l : ℕ, ∃ B : ℝ,
        ∀ᶠ i in atTop, ∀ x ∈ A, ‖iteratedFDeriv ℝ (l+2) (P.tr j k i) x‖ ≤ B) :
    extraction := by
  apply extraction_of_estimates higher
  intro n ρ K s Y M hY P hlen m b h S hc G hg
  exact h.distance P hlen hc G hg

end IndexGeometry.GEO12.LimitAtlas

namespace IndexGeometry.GEO12.LimitAtlas.Transition
open ChartSequence
open scoped ContDiff Matrix
variable {n : ℕ}
abbrev V (n : ℕ) := Euclidean n
def e (i : Fin n) : V n := Pi.single i 1
def J (z : V n → V n) (x : V n) : Mat n := fun u i => fderiv ℝ z x (e i) u
def H (z : V n → V n) (x : V n) (k i : Fin n) : V n :=
  fderiv ℝ (fderiv ℝ z) x (e k) (e i)
def entry (M : V n → Mat n) (i j : Fin n) (x : V n) := M x i j
def T (N : V n → Mat n) (z : V n → V n) (x : V n) (k i j : Fin n) :=
  ∑ u, ∑ v, J z x u j * (N (z x) u v * H z x k i v)
def residual (M N : V n → Mat n) (z : V n → V n) (x : V n) (k i j : Fin n) :=
  fderiv ℝ (entry M i j) x (e k) -
    ∑ u, ∑ v, J z x u i * (J z x v j *
      fderiv ℝ (entry N u v) (z x) (fderiv ℝ z x (e k)))

structure Change (U : Set (V n)) (M N : V n → Mat n) (z : V n → V n) : Prop where
  opened : IsOpen U
  smooth : ContDiffOn ℝ ∞ z U
  src : ∀ i j, ContDiffOn ℝ ∞ (entry M i j) U
  tgt : ∀ x ∈ U, ∀ i j, ContDiffAt ℝ ∞ (entry N i j) (z x)
  sym : ∀ x ∈ U, ∀ u v, N (z x) u v = N (z x) v u
  inv : ∀ x ∈ U, (M x)⁻¹ * M x = 1
  law : ∀ x ∈ U, ∀ i j, M x i j =
    ∑ u, ∑ v, J z x u i * (J z x v j * N (z x) u v)

variable {U : Set (V n)} {M N : V n → Mat n} {z : V n → V n} {x : V n}

set_option maxHeartbeats 800000 in
theorem Change.differentiate (h : Change U M N z) (hx : x ∈ U) (k i j : Fin n) :
    residual M N z x k i j = T N z x k j i + T N z x k i j := by
  let p := fun t : ℝ => x + t • e k
  have hp : HasDerivAt p (e k) 0 := by
    simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const (e k)).const_add x
  have p0 : x = p 0 := by simp [p]
  have hz := h.smooth.contDiffAt (h.opened.mem_nhds hx)
  have dz := ((hz.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hp p0
  have dJ (u l) : HasDerivAt (fun t => J z (p t) u l) (H z x k l u) 0 := by
    have d := ((hz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have d' := (d.comp_hasDerivAt_of_eq 0 hp p0).clm_apply (hasDerivAt_const (0:ℝ) (e l))
    simp only [map_zero,add_zero] at d'
    exact hasDerivAt_pi.mp d' u
  have dN (u v) : HasDerivAt (fun t => N (z (p t)) u v)
      (fderiv ℝ (entry N u v) (z x) (fderiv ℝ z x (e k))) 0 :=
    ((h.tgt x hx u v).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 dz (congrArg z p0)
  have dM := (((h.src i j).contDiffAt (h.opened.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp p0
  have ds := HasDerivAt.fun_sum (u := Finset.univ) fun u _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun v _ =>
      (dJ u i).mul ((dJ v j).mul (dN u v))
  have eq : (entry M i j ∘ p) =ᶠ[𝓝 0]
      (fun t => ∑ u, ∑ v, J z (p t) u i * (J z (p t) v j * N (z (p t)) u v)) := by
    filter_upwards [hp.continuousAt.eventually (eventually_mem_set.mpr
      (h.opened.mem_nhds (p0 ▸ hx : p 0 ∈ U)))] with t ht
    exact h.law _ ht i j
  have de := dM.unique (ds.congr_of_eventuallyEq eq)
  simp only [Pi.mul_apply,← p0] at de
  unfold residual T
  rw [de,Finset.sum_comm (f := fun u v => J z x u j * (N (z x) u v * H z x k i v))]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [h.sym x hx v u]
  ring

theorem Change.polarize (h : Change U M N z) (hx : x ∈ U) (k i j : Fin n) :
    T N z x k i j = (residual M N z x k i j + residual M N z x i k j -
      residual M N z x j k i) * (2:ℝ)⁻¹ := by
  have sym (a b c) : T N z x a b c = T N z x b a c := by
    have eq : H z x a b = H z x b a :=
      (h.smooth.contDiffAt (h.opened.mem_nhds hx)).isSymmSndFDerivAt (by simp) _ _
    unfold T
    rw [eq]
  rw [h.differentiate hx,h.differentiate hx,h.differentiate hx,
    sym i k j,sym j k i,sym j i k]
  ring

theorem Change.recover (h : Change U M N z) (hx : x ∈ U) (k i r : Fin n) :
    H z x k i r = ∑ t, J z x r t * ∑ j, (M x)⁻¹ t j * T N z x k i j := by
  have law : ((J z x)ᵀ * N (z x)) * J z x = M x := by
    rw [Matrix.mul_assoc]
    ext l j
    rw [h.law x hx]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  have inv : J z x * ((M x)⁻¹ * ((J z x)ᵀ * N (z x))) = 1 := by
    rw [mul_eq_one_comm,Matrix.mul_assoc,law,h.inv x hx]
  have eq : (J z x)ᵀ *ᵥ (N (z x) *ᵥ H z x k i) = T N z x k i := by
    funext j
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,T,Finset.mul_sum]
  have v := congrArg (fun A : Mat n => A *ᵥ H z x k i) inv
  simp only [← Matrix.mulVec_mulVec,Matrix.one_mulVec] at v
  rw [eq] at v
  exact congrFun v.symm r

end IndexGeometry.GEO12.LimitAtlas.Transition

namespace IndexGeometry.GEO12.LimitAtlas.Transition
open ChartSequence
open Support.NormalBounds (JetFamily)
open scoped ContDiff
variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n j : ℕ} {U : Set (V n)} {f : ι → V n → E}

theorem jets_sum {α : Type} [Fintype α] (ho : IsOpen U)
    {g : α → ι → V n → E} (hg : ∀ r, JetFamily U j (g r)) :
    JetFamily U j (fun i x => ∑ r, g r i x) := by
  classical
  suffices ∀ t : Finset α, JetFamily U j (fun i x => ∑ r ∈ t, g r i x) from this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => contDiffOn_const,fun k _ => ⟨0,fun _ _ _ => by simp⟩⟩
  | @insert r t hr ih =>
    simp only [Finset.sum_insert hr]
    exact (hg r).add ih ho

theorem jets_mul (ho : IsOpen U) {u v : ι → V n → ℝ}
    (hu : JetFamily U j u) (hv : JetFamily U j v) :
    JetFamily U j (fun i x => u i x * v i x) :=
  hu.bilinear hv ho (ContinuousLinearMap.mul ℝ ℝ)

theorem jets_derivative (ho : IsOpen U) (hf : JetFamily U (j+1) f) :
    JetFamily U j (fun i => fderiv ℝ (f i)) := by
  refine ⟨fun i => ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp (hf.smooth i)).2,?_⟩
  intro k hk
  obtain ⟨B,hB⟩ := hf.bound (k+1) (Nat.succ_le_succ hk)
  exact ⟨B,fun i x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hB i x hx⟩

theorem jets_pi (ho : IsOpen U) {g : ι → V n → V n}
    (hg : ∀ r, JetFamily U j (fun i x => g i x r)) : JetFamily U j g := by
  have H := jets_sum ho (fun r => (hg r).linear ho
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (e r)))
  convert H using 1
  funext i x r
  simp [e,Finset.sum_apply,Pi.single_apply]

theorem jets_clm (ho : IsOpen U) {g : ι → V n → V n →L[ℝ] E}
    (hg : ∀ r, JetFamily U j (fun i x => g i x (e r))) : JetFamily U j g := by
  have H := jets_sum ho (fun r => (hg r).linear ho
    (ContinuousLinearMap.smulRightL ℝ (V n) E (ContinuousLinearMap.proj r)))
  convert H using 1
  funext i x
  apply ContinuousLinearMap.ext
  intro y
  have ey : ∑ r, y r • e r = y := by
    ext r
    simp [e,Finset.sum_apply,Pi.single_apply]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply]
  simpa only [map_sum,map_smul] using (congrArg (g i x) ey).symm

theorem jets_comp {W : Set (V n)} {g : ι → V n → F} {z : ι → V n → V n}
    (ho : IsOpen U) (hw : IsOpen W) (hz : JetFamily U j z) (hg : JetFamily W j g)
    (maps : ∀ i, MapsTo (z i) U W) :
    JetFamily U j (fun i => g i ∘ z i) := by
  refine ⟨fun i => (hg.smooth i).comp (hz.smooth i) (maps i),fun k hk => ?_⟩
  choose! A hA using hg.bound
  choose! B hB using hz.bound
  obtain ⟨C,hC⟩ := ((finite_Iic j).image A).bddAbove
  obtain ⟨D,hD⟩ := ((finite_Iic j).image B).bddAbove
  refine ⟨k.factorial * C * (max 1 D)^k,fun i x hx => ?_⟩
  have hf := (hg.smooth i).comp (hz.smooth i) (maps i)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn
    ((hf.contDiffAt (ho.mem_nhds hx)).of_le (by simp)) hx]
  apply norm_iteratedFDerivWithin_comp_le (hg.smooth i) (hz.smooth i) (by simp)
    hw.uniqueDiffOn ho.uniqueDiffOn (maps i) hx
  · intro l hl
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hw.uniqueDiffOn
      (((hg.smooth i).contDiffAt (hw.mem_nhds (maps i hx))).of_le (by simp)) (maps i hx)]
    exact (hA l (hl.trans hk) i _ (maps i hx)).trans (hC (mem_image_of_mem A (hl.trans hk)))
  · intro l hl hl'
    rw [iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn
      (((hz.smooth i).contDiffAt (ho.mem_nhds hx)).of_le (by simp)) hx]
    have bd : B l ≤ D := hD (mem_image_of_mem B (hl'.trans hk))
    exact (hB l (hl'.trans hk) i x hx).trans ((bd.trans (le_max_right _ _)).trans
      (by simpa using pow_le_pow_right₀ (le_max_left (1:ℝ) D) hl))

end IndexGeometry.GEO12.LimitAtlas.Transition

namespace IndexGeometry.GEO12.LimitAtlas.Transition
open ChartSequence
open Support.NormalBounds (JetFamily)
open scoped ContDiff
variable {ι : Type} {n j : ℕ} {U W : Set (V n)} {M N : ι → V n → Mat n}
  {z : ι → V n → V n}

theorem jets_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ι → V n → E} (ho : IsOpen U) (hf : JetFamily U j f) (e : ∀ i, EqOn (g i) (f i) U) :
    JetFamily U j g := by
  refine ⟨fun i => (hf.smooth i).congr (e i),fun l hl => ?_⟩
  obtain ⟨B,hB⟩ := hf.bound l hl
  refine ⟨B,fun i x hx => ?_⟩
  have eq := Filter.eventuallyEq_of_mem (ho.mem_nhds hx) (e i)
  rw [(eq.iteratedFDeriv ℝ l).eq_of_nhds]
  exact hB i x hx

theorem jets_sub (ho : IsOpen U) {u v : ι → V n → ℝ}
    (hu : JetFamily U j u) (hv : JetFamily U j v) :
    JetFamily U j (fun i x => u i x - v i x) := by
  simp only [sub_eq_add_neg]
  exact hu.add (hv.linear ho (-ContinuousLinearMap.id ℝ ℝ)) ho

theorem boost (ho : IsOpen U) (hw : IsOpen W)
    (law : ∀ i, Change U (M i) (N i) (z i))
    (hM : ∀ r t, JetFamily U (j+1) (fun i => entry (M i) r t))
    (hN : ∀ r t, JetFamily W (j+1) (fun i => entry (N i) r t))
    (inv : ∀ r t, JetFamily U j (fun i x => (M i x)⁻¹ r t))
    (maps : ∀ i, MapsTo (z i) U W) (hz : JetFamily U (j+1) z) :
    JetFamily U (j+2) z := by
  have dz := jets_derivative ho hz
  have dzv (l) := dz.linear ho (ContinuousLinearMap.apply ℝ (V n) (e l))
  have jac (u l) : JetFamily U j (fun i x => J (z i) x u l) :=
    (dzv l).linear ho (ContinuousLinearMap.proj u)
  have low : JetFamily U j z :=
    ⟨hz.smooth,fun l hl => hz.bound l (hl.trans (Nat.le_succ _))⟩
  have res (k r t) : JetFamily U j (fun i x => residual (M i) (N i) (z i) x k r t) := by
    unfold residual
    apply jets_sub ho
    · exact (jets_derivative ho (hM r t)).linear ho (ContinuousLinearMap.apply ℝ ℝ (e k))
    apply jets_sum ho
    intro u
    apply jets_sum ho
    intro v
    exact jets_mul ho (jac u r) (jets_mul ho (jac v t)
      ((jets_comp ho hw low (jets_derivative hw (hN u v)) maps).apply (dzv k) ho))
  have tensor (k r t) : JetFamily U j (fun i x => T (N i) (z i) x k r t) := by
    let L := (ContinuousLinearMap.mul ℝ ℝ).flip ((2:ℝ)⁻¹)
    exact jets_eq ho ((jets_sub ho ((res k r t).add (res r k t) ho) (res t k r)).linear ho L)
      fun i x hx => (law i).polarize hx k r t
  have dd : JetFamily U j (fun i => fderiv ℝ (fderiv ℝ (z i))) := by
    apply jets_clm ho
    intro k
    apply jets_clm ho
    intro r
    apply jets_pi ho
    intro u
    exact jets_eq ho (jets_sum ho fun t => jets_mul ho (jac u t)
      (jets_sum ho fun l => jets_mul ho (inv t l) (tensor k r l)))
      fun i x hx => (law i).recover hx k r u
  obtain ⟨B,hB⟩ := dz.bound 0 (Nat.zero_le _)
  obtain ⟨C,hC⟩ := hz.bound 0 (Nat.zero_le _)
  have d' := JetFamily.of_derivative dd ho dz.smooth B
    (fun i x hx => by simpa using hB i x hx) (fun _ _ _ => rfl)
  exact JetFamily.of_derivative d' ho hz.smooth C
    (fun i x hx => by simpa using hC i x hx) (fun _ _ _ => rfl)

end IndexGeometry.GEO12.LimitAtlas.Transition

namespace IndexGeometry.GEO12.LimitAtlas.ChartSequence
open MetricLimit NormalBounds Transition
open Support.NormalBounds (JetFamily)
open scoped ContDiff
attribute [local instance] sliceMetric
variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {Y : Type} [MetricSpace Y]
  {s : ℕ → Slice n ρ K} (P : ChartSequence s Y)

def actual (j k i : ℕ) := overlap P.a ((P.F j).f i) ((P.F k).b i)

theorem maps_disk (j k i : ℕ) {x} (hx : x ∈ P.actual j k i) :
    P.tr j k i x ∈ disk n P.a := (change_spec ((P.F k).inner i) hx).1

theorem change_on (j k i : ℕ) {U : Set (V n)} (ho : IsOpen U) (hs : U ⊆ P.actual j k i) :
    Change U (P.matrix j i) (P.matrix k i) (P.tr j k i) := by
  have hd : IsOpen (disk n P.a) := isOpen_lt (by unfold radial; fun_prop) continuous_const
  constructor
  · exact ho
  · intro x hx
    exact (smooth_transition (P.param i j) (P.param i k) P.hL ((P.F j).inner i)
      ((P.F k).inner i) ((s i).S.smoothStructure.property.1.2 _ (P.hd i j) _ (P.hd i k))
      (hs hx)).contDiffWithinAt
  · exact fun u v => ((P.bounds i j).1 u v).1.mono fun x hx => (hs hx).1
  · exact fun x hx u v => ((P.bounds i k).1 u v).1.contDiffAt
      (hd.mem_nhds (P.maps_disk j k i (hs hx)))
  · intro x hx u v
    have pos := P.matrix_pos k i (P.maps_disk j k i (hs hx))
    simpa using congrArg (fun M : Mat n => M v u) pos.isHermitian
  · exact fun x hx => Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (P.matrix_pos j i (hs hx).1).isUnit)
  · exact fun x hx => pullback (s i).g ⟨P.d i j,P.hd i j⟩ ⟨P.d i k,P.hd i k⟩
      (P.param i j) (P.param i k) P.hL ((P.F j).inner i) ((P.F k).inner i) (hs hx)

theorem jets_on (j k : ℕ) {U : Set (V n)} (ho : IsOpen U)
    {ι : Type} (σ : ι → ℕ) (hs : ∀ i, U ⊆ P.actual j k (σ i)) (l : ℕ) :
    JetFamily U (l+1) (fun i => P.tr j k (σ i)) := by
  have law := fun i => P.change_on j k (σ i) ho (hs i)
  have maps : ∀ i, MapsTo (P.tr j k (σ i)) U (disk n P.a) :=
    fun i _ hx => P.maps_disk j k (σ i) (hs i hx)
  have hd : IsOpen (disk n P.a) := isOpen_lt (by unfold radial; fun_prop) continuous_const
  induction l with
  | zero =>
    refine ⟨fun i => (law i).smooth,fun m hm => ?_⟩
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · refine ⟨P.a,fun i x hx => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      exact Support.NormalBounds.disk_norm (maps i hx)
    · refine ⟨P.L * P.L,fun i x hx => ?_⟩
      rw [norm_iteratedFDeriv_one]
      exact transition_derivative_bound P.hL ((P.F j).inner (σ i)) ((P.F k).inner (σ i)) (hs i hx)
  | succ l ih =>
    apply boost ho hd law _ _ _ maps ih
    · intro r t
      exact ⟨fun i => (law i).src r t,fun m _ => ⟨P.B m,fun i x hx =>
        ((P.bounds (σ i) j).1 r t).2 m x (hs i hx).1⟩⟩
    · intro r t
      exact ⟨fun i => ((P.bounds (σ i) k).1 r t).1,fun m _ => ⟨P.B m,fun i x hx =>
        ((P.bounds (σ i) k).1 r t).2 m x hx⟩⟩
    · intro r t
      exact ⟨fun i => ((P.bounds (σ i) j).2 r t).1.mono fun x hx => (hs i hx).1,
        fun m _ => ⟨P.B m,fun i x hx => ((P.bounds (σ i) j).2 r t).2 m x (hs i hx).1⟩⟩

theorem higher (j k : ℕ) (A) (hc : IsCompact A) (hs : A ⊆ P.domain j k) (l : ℕ) :
    ∃ B : ℝ, ∀ᶠ i in atTop, ∀ x ∈ A, ‖iteratedFDeriv ℝ (l+2) (P.tr j k i) x‖ ≤ B := by
  have ho : IsOpen (P.domain j k) := open_overlap P.hL (P.F j).limit
  obtain ⟨C,hC,hAC,hsub⟩ := exists_compact_between hc ho hs
  let I := {i : ℕ // C ⊆ P.actual j k i}
  have H := P.jets_on j k isOpen_interior (fun i : I => i.val)
    (fun i => interior_subset.trans i.property) (l+1)
  obtain ⟨B,hB⟩ := H.bound (l+2) le_rfl
  refine ⟨B,?_⟩
  filter_upwards [(P.F j).eventualOverlap (P.F k) P.ha P.hL P.approx hC hsub] with i hi x hx
  exact hB ⟨i,hi⟩ x (hAC hx)

end IndexGeometry.GEO12.LimitAtlas.ChartSequence

namespace IndexGeometry.GEO12.Support.LimitAtlas

theorem extraction : Specs.IndexGeometry.GEO12.LimitAtlas.extractionType := by
  apply IndexGeometry.GEO12.LimitAtlas.extraction_of_transition_bounds
  intro n ρ K s Y M hY P
  exact P.higher

end IndexGeometry.GEO12.Support.LimitAtlas
