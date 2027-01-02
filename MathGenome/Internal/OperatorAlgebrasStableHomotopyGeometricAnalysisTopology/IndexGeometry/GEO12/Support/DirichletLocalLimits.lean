import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletLocalLimits
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelLimit

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.DirichletKernels
open RicciFlow Geometry KernelInterior Sobolev WeakCylinders KernelLimit Parabolic.Systems
attribute [local instance] localLimitsMeasurableSpace
local instance localLimitsBorelSpace (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {a b : ℝ} {D : Set M} {q : M}

lemma pull_continuous {A : ℕ → Manifold} {p : ∀ n, A n} (C : Pointed.Comparison q p)
    (d : Domain D q) {G : ∀ n, ℝ → RiemannianMetric (A n)} {W : ∀ n t, Volume (G n t)}
    {v : ∀ n, ℝ → A n → ℝ}
    (h : ∀ᶠ n in atTop, Kernel (W n) (C.map n '' D) a b (p n) (v n))
    (s : ℝ) (hs : s ∈ Ico a b) :
    ∀ᶠ n in atTop, ContinuousOn (fun x => v n s (C.map n x)) D := by
  filter_upwards [C.exhausts _ d.compact,C.pointedEmbedding,h] with n hn he hk
  exact hk.fundamental.1.continuousOn.comp
    (continuousOn_const.prodMk (he.2.2.2.1.continuousOn.mono (subset_closure.trans hn)))
    (fun x hx => ⟨hs,mem_image_of_mem _ hx⟩)

set_option maxHeartbeats 800000
open IndexGeometry.GEO12.Localization

def Fits (D : Set M) (B : Patch M a b) :=
  MapsTo (chart B.origin).symm (patchSpace B) D

lemma local_patch (d : Domain D q) {t : ℝ} (ht : t ∈ Ico a b) {x : M} (hx : x ∈ D) :
    ∃ B : Patch M a b, Fits D B ∧ (t,x) ∈ cover B := by
  have hsrc := mem_extChartAt_source (I := M.model) x
  have hInt : M.model.IsInteriorPoint x := by
    have h := M.model.interior_union_boundary_eq_univ (M := M.carrier)
    rw [d.ambient,union_empty] at h
    change x ∈ M.model.interior M
    rw [h]
    trivial
  have hmem : chart x x ∈ interior (chart x).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ x) (by simpa only [chart,extChartAt_source] using hsrc)).mp hInt
  have he := (continuousOn_extChartAt_symm (I := M.model) x).continuousAt
    (mem_interior_iff_mem_nhds.mp hmem)
  have hn : (chart x).symm ⁻¹' D ∈ 𝓝 (chart x x) :=
    he (d.opened.mem_nhds (by rw [(chart x).left_inv hsrc]; exact hx))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_interior.mem_nhds hmem) hn)
  obtain ⟨R,hR,hfit⟩ := radius_exists M
  have hc : Continuous (fun s : ℝ => (s*R,t+s^2*R^2)) := by fun_prop
  obtain ⟨s,hs,hr,hb⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioi 0).and
    ((hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      ((isOpen_Iio.prod isOpen_Iio).mem_nhds
        (show (0*R,t+0^2*R^2) ∈ Iio ε ×ˢ Iio b by simp [hε,ht.2])))).exists
  change 0 < s at hs
  change s*R < ε at hr
  change t+s^2*R^2 < b at hb
  have fit (y : Space M.dim) (hy : ‖y‖ ≤ R) :
      chart x x + s • y.ofLp ∈ interior (chart x).target ∩ (chart x).symm ⁻¹' D := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ R)).mpr
        fun i => (PiLp.norm_apply_le y i).trans hy) hs.le) hr
  let r := max a (t-s^2/8)
  have hrle : r ≤ t := max_le ht.1 (by nlinarith)
  let B : Patch M a b := ⟨x,chart x x,r,s,R,hs,hR,hfit,le_max_left _ _,
    by linarith,fun y hy => (fit y hy).1⟩
  refine ⟨B,?_,mem_interior_iff_mem_nhds.mpr ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (fit y (by simpa [B] using hy)).2
  have hchart : ContinuousAt (fun z : ℝ × M => chart x z.2) (t,x) :=
    ((continuousOn_extChartAt (I := M.model) x).continuousAt
      ((isOpen_extChartAt_source x).mem_nhds hsrc)).comp continuous_snd.continuousAt
  have hi : ContinuousAt (invLoc B) (t,x) := by
    unfold invLoc
    exact ((continuousAt_const (y := s⁻¹)).smul (hchart.sub (continuousAt_const (y := chart x x)))).prodMk
      (show ContinuousAt (fun z : ℝ × M => (B.t-z.1)/B.scale^2) (t,x) by fun_prop)
  have hd : invLoc B (t,x) ∈ disk M ×ˢ Ioi (-1/4 : ℝ) := by
    refine ⟨by simp [invLoc,B,disk],?_⟩
    change -1/4 < (r-t)/s^2
    rw [lt_div_iff₀ (by positivity : 0 < s^2)]
    nlinarith [show t-s^2/8 ≤ r from le_max_right _ _]
  have hu : ∀ᶠ z : ℝ × M in 𝓝 (t,x), a = r ∨ r < z.1 := by
    rcases max_choice a (t-s^2/8) with h|h
    · exact Eventually.of_forall fun _ => Or.inl h.symm
    have hrt : r < t := by change r = _ at h; nlinarith
    exact (continuous_fst.continuousAt.eventually (lt_mem_nhds hrt)).mono fun _ h => Or.inr h
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := M.model) x).mem_nhds hsrc),
    hi.preimage_mem_nhds ((Metric.isOpen_ball.prod isOpen_Ioi).mem_nhds hd),hu] with z hz hv hu'
  exact ⟨hz,hv.1,hv.2,hu'⟩

lemma patch_cover (d : Domain D q) (hab : a < b) :
    ∃ W : ℕ → Patch M a b, (∀ j, Fits D (W j)) ∧
      ∀ t ∈ Ico a b, ∀ x ∈ D, ∃ j, (t,x) ∈ cover (W j) := by
  let I := {B : Patch M a b // Fits D B}
  obtain ⟨B,hB,_⟩ := local_patch d (left_mem_Ico.mpr hab) d.pole
  let : Nonempty I := ⟨⟨B,hB⟩⟩
  obtain ⟨W,hW⟩ := (HereditarilyLindelofSpace.isLindelof (Ico a b ×ˢ D)).indexed_countable_subcover
    (fun i : I => cover i.val) (fun _ => isOpen_interior) (by
      intro z hz
      obtain ⟨T,hT,hz'⟩ := local_patch d hz.1 hz.2
      exact mem_iUnion.mpr ⟨⟨T,hT⟩,hz'⟩)
  exact ⟨fun j => (W j).val,fun j => (W j).property,fun t ht x hx =>
    mem_iUnion.mp (hW (show (t,x) ∈ _ from ⟨ht,hx⟩))⟩

variable {w : ℕ → ℝ → M → ℝ} {u : ℝ → M → ℝ} {σ : ℕ → ℕ}

/-- An auxiliary sequence can differ outside the inner cylinder. This allows a spatial cutoff before using the integral estimates. -/
def WindowOn (w : ℕ → ℝ → M → ℝ) (B : Patch M a b) : Prop :=
  ∃ f : ℕ → Scalar M.dim, windows M f ∧
    ∀ᶠ n in atTop, EqOn (boxed M (f n)) (localize B (w n)) (region M)

structure LocalLimit (D : Set M) (a b : ℝ) (w : ℕ → ℝ → M → ℝ)
    (σ : ℕ → ℕ) (u : ℝ → M → ℝ) where
  patch : ℕ → Patch M a b
  fits : ∀ j, Fits D (patch j)
  covers : ∀ t ∈ Ico a b, ∀ x ∈ D, ∃ j, (t,x) ∈ cover (patch j)
  smooth : ∀ j, ContDiffOn ℝ ∞ (localize (patch j) u) (region M)
  jets : ∀ j r s, TendstoUniformlyOn
    (fun i => jet M r s (localize (patch j) (w (σ i))))
    (jet M r s (localize (patch j) u)) atTop (region M)

lemma jets_eq {f h : X M × ℝ → ℝ} (he : EqOn f h (region M)) (r s : ℕ) :
    EqOn (jet M r s f) (jet M r s h) (region M) := by
  intro z hz
  apply iteratedFDerivWithin_congr _ hz.1
  exact fun x hx => iteratedFDerivWithin_congr
    (fun t ht => he (show (x,t) ∈ region M from ⟨hx,ht⟩)) hz.2 s

/-- Extract on a countable cover at once. The zeroth order limit defines the same scalar on every overlap by uniqueness of limits. -/
lemma extract_local (d : Domain D q) (hab : a < b)
    (hw : ∀ B : Patch M a b, Fits D B → WindowOn w B) :
    ∃ (σ : ℕ → ℕ) (u : ℝ → M → ℝ), StrictMono σ ∧ Nonempty (LocalLimit D a b w σ u) := by
  obtain ⟨W,hD,hW⟩ := patch_cover d hab
  choose f hf he using fun j => hw (W j) (hD j)
  obtain ⟨σ,v,hσ,hv⟩ := compactness_theorem M f hf
  let u := fun t x => limUnder atTop fun i => w (σ i) t x
  have hj (j r s : ℕ) : TendstoUniformlyOn
      (fun i => jet M r s (localize (W j) (w (σ i))))
      (jet M r s (v j)) atTop (region M) := by
    apply ((hv j).2 r s).congr
    exact (hσ.tendsto_atTop.eventually (he j)).mono fun _ h => jets_eq h r s
  have hu (j) : EqOn (localize (W j) u) (v j) (region M) :=
    fun _ hz => ((zeroJet (hj j 0 0)).tendsto_at hz).limUnder_eq
  exact ⟨σ,u,hσ,⟨W,hD,hW,fun j => (regular_smooth (v j) (hv j).1).congr (hu j),
    fun j r s => (hj j r s).congr_right (jets_eq (hu j).symm r s)⟩⟩

namespace LocalLimit
variable (L : LocalLimit D a b w σ u)
include L

lemma slices {t : ℝ} (ht : t ∈ Ico a b) {K : Set M} (hk : IsCompact K) (hs : K ⊆ D) :
    TendstoUniformlyOn (fun i => w (σ i) t) (u t) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
  intro U hU x hx
  obtain ⟨j,hj⟩ := L.covers t ht x (hs hx)
  refine ⟨{y | (t,y) ∈ cover (L.patch j)},mem_nhdsWithin_of_mem_nhds
    ((isOpen_interior.preimage (continuous_const.prodMk continuous_id)).mem_nhds hj),?_⟩
  filter_upwards [zeroJet (L.jets j 0 0) U hU] with i hi y hy
  obtain ⟨hz,hr⟩ := cover_mem (z := (t,y)) (W := L.patch j) hy ht.1
  have h := hi _ hz
  unfold localize at h
  rw [hr] at h
  exact h

lemma pointwise {t : ℝ} (ht : t ∈ Ico a b) {x : M} (hx : x ∈ D) :
    Tendsto (fun i => w (σ i) t x) atTop (𝓝 (u t x)) :=
  (L.slices ht isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at (mem_singleton x)

lemma joint_smooth : SmoothOnCylinder (Ico a b) D u := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  obtain ⟨j,hj⟩ := L.covers _ hp.1 _ hp.2
  let B := L.patch j
  let S := (Ico a b ×ˢ D) ∩ cover B
  refine ⟨cover B,isOpen_interior,hj,?_⟩
  have hx : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, X M) ∞
      (fun z : ℝ × M => chart B.origin z.2) S :=
    (contMDiffOn_extChartAt (I := M.model) (x := B.origin)).comp contMDiffOn_snd
      (fun _ hz => by simpa only [chart,extChartAt_source,mem_preimage] using (interior_subset hz.2).1)
  have ht : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ Prod.fst S := contMDiffOn_fst
  have h₁ : ContDiff ℝ ∞ (fun x : X M => B.scale⁻¹ • (x-B.center)) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun t : ℝ => (B.t-t)/B.scale^2) := by fun_prop
  have hi : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, X M × ℝ) ∞ (invLoc B) S :=
    (h₁.contMDiff.comp_contMDiffOn hx).prodMk_space (h₂.contMDiff.comp_contMDiffOn ht)
  refine ((L.smooth j).contMDiffOn.comp hi (fun z hz => (cover_mem hz.2 hz.1.1.1).1)).congr ?_
  intro z hz
  change u z.1 z.2 = localize B u (invLoc B z)
  unfold localize
  rw [(cover_mem hz.2 hz.1.1.1).2]

lemma bounded (hw : ∀ i, SmoothOnCylinder (Ico a b) D (w i)) {t : ℝ} (ht : t ∈ Ico a b)
    {K : Set M} (hk : IsCompact K) (hs : K ⊆ D) :
    ∃ B : ℝ, ∀ i, ∀ x ∈ K, |w (σ i) t x| ≤ B := by
  have slice {f : ℝ → M → ℝ} (h : SmoothOnCylinder (Ico a b) D f) :
      ContinuousOn (f t) K :=
    h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht,hs hx⟩)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (slice L.joint_smooth)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp (L.slices ht hk hs) 1 one_pos)
  choose B hB using fun i => hk.exists_bound_of_continuousOn (slice (hw (σ i)))
  obtain ⟨R,hR⟩ := ((finite_Iio N).image B).bddAbove
  refine ⟨max R (C+1),fun i x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  rcases lt_or_ge i N with hi|hi
  · exact (hB i x hx).trans ((hR (mem_image_of_mem B hi)).trans (le_max_left _ _))
  apply le_trans _ (le_max_right _ _)
  have e := hN i hi x hx
  have h := dist_triangle (w (σ i) t x) (u t x) 0
  rw [dist_zero_right,dist_zero_right,dist_comm] at h
  linarith [hC x hx]

open Flat hiding slab
lemma evalJet (j : ℕ) {z : X M × ℝ} (hz : z ∈ region M)
    {r s : ℕ} (v : Fin r → X M) (y : Fin s → ℝ) :
    Tendsto (fun i => jet M r s (localize (L.patch j) (w (σ i))) z v y) atTop
      (𝓝 (jet M r s (localize (L.patch j) u) z v y)) := by
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => X M) (ℝ [×s]→L[ℝ] ℝ) v
  let H := ContinuousMultilinearMap.apply ℝ (fun _ : Fin s => ℝ) ℝ y
  exact (H.continuous.comp A.continuous).continuousAt.tendsto.comp
    ((L.jets j r s).tendsto_at hz)

lemma lapLimit (j : ℕ) {z : X M × ℝ} (hz : z ∈ region M) (P : Fn M (Sq M)) :
    Tendsto (fun i => lapJet M P z (localize (L.patch j) (w (σ i)))) atTop
      (𝓝 (lapJet M P z (localize (L.patch j) u))) := by
  unfold lapJet
  exact ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
    tendsto_const_nhds.mul (L.evalJet j hz _ _)).add
      (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (L.evalJet j hz _ _))).add
        (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (L.evalJet j hz _ _))

end LocalLimit

def footprint (B : Patch M a b) := (chart B.origin).symm '' patchSpace B

lemma footprint_compact (B : Patch M a b) : IsCompact (footprint B) :=
  (patchCompact B).image_of_continuousOn
    ((continuousOn_extChartAt_symm B.origin).mono (patchSubset B))

lemma footprint_mem (B : Patch M a b) {z : X M × ℝ} (hz : z ∈ region M) :
    (loc B z).2 ∈ footprint B :=
  mem_image_of_mem _ ⟨WithLp.toLp 2 z.1,Metric.ball_subset_closedBall (region_sub B hz).1,rfl⟩

lemma spatial_cutoff {K : Set M} (ho : IsOpen D) (hc : IsCompact K) (hs : K ⊆ D) :
    ∃ χ : M → ℝ, ScalarOn M univ χ ∧ (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1) ∧ (∀ x ∉ D, ∀ᶠ y in 𝓝 x, χ y = 0) := by
  let _ : WeaklyLocallyCompactSpace M := ⟨fun x => by
    obtain ⟨β,_,_⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
      (univ_mem : univ ∈ 𝓝 x)
    exact ⟨_,β.hasCompactSupport,β.tsupport_mem_nhds⟩⟩
  obtain ⟨χ,h0,h1,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (n := ⊤) ho.isClosed_compl hc.isClosed (disjoint_compl_left.mono_right hs)
  exact ⟨χ,χ.contMDiff.contMDiffOn,hχ,fun _ hx => h1.filter_mono (nhds_le_nhdsSet hx),
    fun x hx => h0.filter_mono (nhds_le_nhdsSet (show x ∈ Dᶜ from hx))⟩

lemma cutoff_slice {χ f : M → ℝ} (ho : IsOpen D) (hf : ScalarOn M D f)
    (hχ : ScalarOn M univ χ) (h0 : ∀ x ∉ D, ∀ᶠ y in 𝓝 x, χ y = 0) :
    ScalarOn M univ (fun y => χ y * f y) := by
  intro x hx
  by_cases h : x ∈ D
  · exact (hχ x hx).mul (hf.contMDiffAt (ho.mem_nhds h)).contMDiffWithinAt
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [h0 x h] with y hy
  simp [hy]

lemma lap_local (m : RiemannianMetric M) {x : M} {f k : M → ℝ}
    (he : f =ᶠ[𝓝 x] k) : laplacian m f x = laplacian m k x := by
  have hg : Geometry.gradient m f =ᶠ[𝓝 x] Geometry.gradient m k := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    unfold Geometry.gradient Geometry.d
    rw [EventuallyEq.mfderiv_eq hy]
    rfl
  have h (v : Tangent M x) : leviCivita m (Geometry.gradient m f) x v =
      leviCivita m (Geometry.gradient m k) x v := by
    have h' := TensorCalculus.nabla_congr m (extend x v) hg
    unfold nabla at h'
    rwa [Transport.Native.extend_self] at h'
  simp only [laplacian, divergence, traceMetric, h]

lemma local_lapJet (B : Patch M a b) (hg : IsFlow g (Icc a b)) (ho : IsOpen D)
    (hb : Fits D B) (hu : SmoothOnCylinder (Ico a b) D u)
    {z : X M × ℝ} (hz : z ∈ region M) :
    lapJet M (sampleMetric B (N := M) id g) z (localize B u) =
      B.scale^2 * laplacian (g (loc B z).1) (u (loc B z).1) (loc B z).2 := by
  obtain ⟨χ,hχ,_,h1,h0⟩ := spatial_cutoff ho (footprint_compact B) (image_subset_iff.mpr hb)
  let f := fun t x => χ x * u t x
  have hf : ScalarOn M univ (f (loc B z).1) :=
    cutoff_slice ho (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ hx => ⟨loc_time B hz,hx⟩)) hχ h0
  have he : EqOn (localize B u) (localize B f) (region M) := by
    intro y hy
    simp [localize,f,(h1 _ (footprint_mem B hy)).self_of_nhds]
  have hx : u (loc B z).1 =ᶠ[𝓝 (loc B z).2] f (loc B z).1 := by
    filter_upwards [h1 _ (footprint_mem B hz)] with x h
    simp [f,h]
  rw [lap_local _ hx, ← lapJet_eq B hg hz hf]
  unfold lapJet
  simp only [jets_eq he 2 0 hz,jets_eq he 1 0 hz]

def SolvesOn (g : ℝ → RiemannianMetric M) (a b : ℝ) (D : Set M) (u : ℝ → M → ℝ) :=
  ∀ t ∈ Ico a b, ∀ x ∈ D, HasDerivWithinAt (fun r => u r x)
    (-laplacian (g t) (u t) x + scalar (g t) x * u t x) (Ico a b) t

lemma LocalLimit.solves (L : LocalLimit D a b w σ u) (ho : IsOpen D)
    (hg : IsFlow g (Icc a b)) (hw : ∀ n, SmoothOnCylinder (Ico a b) D (w n))
    (heq : ∀ n, SolvesOn g a b D (w n)) : SolvesOn g a b D u := by
  intro t ht x hx
  obtain ⟨j,hj⟩ := L.covers t ht x hx
  let B := L.patch j
  let z := invLoc B (t,x)
  obtain ⟨hz,he⟩ := cover_mem hj ht.1
  suffices H : HasDerivWithinAt (fun t => u t (loc B z).2)
      (-laplacian (g (loc B z).1) (u (loc B z).1) (loc B z).2 +
        scalar (g (loc B z).1) (loc B z).2 * u (loc B z).1 (loc B z).2) (Ico a b) (loc B z).1 by
    rw [show loc B z = (t,x) from he] at H
    exact H
  have ht' := loc_time B hz
  have hx' : (loc B z).2 ∈ D := (image_subset_iff.mpr (L.fits j)) (footprint_mem B hz)
  have hd : ContDiffOn ℝ ∞ (fun s => u s (loc B z).2) (Ico a b) :=
    (L.joint_smooth.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun s hs => ⟨hs,hx'⟩)).contDiffOn
  have hder := (hd.differentiableOn (by simp) _ ht').hasDerivWithinAt
  have h₁ := L.evalJet j (r := 0) (s := 1) hz 0 1
  have h₂ := (L.lapLimit j hz (sampleMetric B (N := M) id g)).sub
    ((L.pointwise ht' hx').const_mul (B.scale^2 * scalar (g (loc B z).1) (loc B z).2))
  have eq := tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall (fun i => by
    dsimp only
    rw [local_lapJet B hg ho (L.fits j) (hw (σ i)) hz,
      timeJet_eq B hz (heq (σ i) _ ht' _ hx')]
    ring)))
  rw [timeJet_eq B hz hder,local_lapJet B hg ho (L.fits j) L.joint_smooth hz] at eq
  apply hder.congr_deriv
  apply mul_left_cancel₀ (sq_pos_of_pos B.pos).ne'
  linarith only [eq]

/-- The equation is imposed only on the image of the closed spatial patch. The extension elsewhere supplies smooth slices and an integral bound. -/
structure PatchSolution {N : Manifold} (G : ℝ → RiemannianMetric N)
    (B : Patch M a b) (F : M → N) (v : ℝ → N → ℝ) : Prop where
  flow : IsFlow G (Icc a b)
  smooth : SmoothOnCylinder (Ico a b) univ v
  solves : SolvesOn G a b (F '' footprint B) v
  positive : ∀ t ∈ Ico a b, ∀ x, 0 ≤ v t x
  mass : ∀ t ∈ Ico a b, ∃ V : Volume (G t), (∫⁻ x, ENNReal.ofReal (v t x) ∂V.measure.μ) ≤ 1

lemma cut_solution {N : Manifold} {G : ℝ → RiemannianMetric N} (hg : IsFlow G (Icc a b))
    (B : Patch M a b) (F : M → N) {E : Set N} (ho : IsOpen E)
    (hc : IsCompact (F '' footprint B)) (hs : F '' footprint B ⊆ E)
    (v : ℝ → N → ℝ) (hv : SmoothOnCylinder (Ico a b) E v) (he : SolvesOn G a b E v)
    (hp : ∀ t ∈ Ico a b, ∀ x ∈ E, 0 ≤ v t x) (V : ∀ t, Volume (G t))
    (hm : ∀ χ : N → ℝ, Test E χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
      ∀ t ∈ Ico a b, Integrable (fun x => χ x * v t x) ((V t).measure.μ.restrict E) ∧
      (∫ x in E, χ x * v t x ∂(V t).measure.μ) ≤ 1) (hcl : IsCompact (closure E)) :
    ∃ f, PatchSolution G B F f ∧ ∀ t, EqOn (f t) (v t) (F '' footprint B) := by
  obtain ⟨χ,hχ,hbd,h1,h0⟩ := spatial_cutoff ho hc hs
  let f := fun t x => χ x * v t x
  have hsub : tsupport χ ⊆ E := by
    intro x hx
    by_contra hn
    exact (mem_closure_iff_frequently.mp hx) ((h0 x hn).mono fun _ h => not_not.mpr h)
  have htst : Test E χ :=
    ⟨hχ,hcl.of_isClosed_subset isClosed_closure (hsub.trans subset_closure),hsub⟩
  have hpos (t) (ht : t ∈ Ico a b) (x) : 0 ≤ f t x := by
    by_cases hx : x ∈ E
    · exact mul_nonneg (hbd x).1 (hp t ht x hx)
    simp [f,(h0 x hx).self_of_nhds]
  have heq (t) (x) (hx : x ∈ F '' footprint B) : f t =ᶠ[𝓝 x] v t := by
    filter_upwards [h1 x hx] with y hy
    simp [f,hy]
  refine ⟨f,⟨hg,?_,?_,hpos,?_⟩,fun t x hx => (heq t x hx).eq_of_nhds⟩
  · intro z hz
    by_cases hx : z.2 ∈ E
    · have hχ' : ContMDiffOn (𝓘(ℝ, ℝ).prod N.model) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × N => χ p.2) (Ico a b ×ˢ E) :=
        hχ.comp contMDiffOn_snd (fun _ _ => mem_univ _)
      apply (hχ'.mul hv z ⟨hz.1,hx⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds hx))] with y hy hyE
      exact ⟨hy.1,hyE⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (h0 _ hx)] with y hy
    simp [Function.uncurry,f,hy]
  · intro t ht x hx
    rw [lap_local _ (heq t x hx),(heq t x hx).eq_of_nhds]
    exact (he t ht x (hs hx)).congr (fun r _ => (heq r x hx).eq_of_nhds)
      (heq t x hx).eq_of_nhds
  · intro t ht
    obtain ⟨hi,hle⟩ := hm χ htst hbd t ht
    refine ⟨V t,?_⟩
    have h := ENNReal.ofReal_le_ofReal hle
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hpos t ht)),
      ENNReal.ofReal_one,← lintegral_indicator ho.measurableSet] at h
    refine le_trans (lintegral_mono ?_) h
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
    simp [f,(h0 x hx).self_of_nhds,hx]

open Flat hiding slab
variable {A : ℕ → Manifold} {p : ∀ i, A i}
  {G : ∀ i, ℝ → RiemannianMetric (A i)} {v : ∀ i, ℝ → A i → ℝ}

lemma patch_times (B : Patch M a b) :
    MapsTo (fun s => B.t-B.scale^2*s) (boxTimes B) (Ico a b) :=
  fun _ hs => ⟨(patch_time B hs).1.1,(patch_time B hs).2⟩

lemma localized_smooth (C : Pointed.Comparison q p) (B : Patch M a b)
    (h : ∀ᶠ i in atTop, PatchSolution (G i) B (C.map i) (v i)) :
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (samples C v B i)
      (boxTimes B ×ˢ Metric.closedBall 0 B.radius) := by
  let K : Set (Point M.dim) := boxTimes B ×ˢ Metric.closedBall 0 B.radius
  let T := fun z : Point M.dim => B.t - B.scale^2*z.1
  let Y := fun z : Point M.dim => B.center + B.scale • z.2.ofLp
  have ht : ContDiffOn ℝ ∞ T K := contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_fst)
  have hy : ContDiffOn ℝ ∞ Y K :=
    contDiffOn_const.add ((contDiffOn_const (c := B.scale)).smul
      (show ContDiffOn ℝ ∞ (fun z : Point M.dim => z.2.ofLp) K from
        (show ContDiff ℝ ∞ (fun x : Space M.dim => x.ofLp) from PiLp.contDiff_ofLp).comp_contDiffOn contDiffOn_snd))
  have hm : MapsTo Y K (patchSpace B) := fun z hz => ⟨z.2,hz.2,rfl⟩
  have hx := (contMDiffOn_extChartAt_symm (I := M.model) B.origin).comp
    hy.contMDiffOn (fun z hz => patchSubset B (hm hz))
  filter_upwards [h,patchDomains C B,C.pointedEmbedding] with i hi hD hE
  exact (hi.smooth.comp (ht.contMDiffOn.prodMk
    (hE.2.2.2.1.comp hx (fun z hz => hD _ (hm hz))))
    (fun z hz => ⟨patch_times B hz.1,mem_univ _⟩)).contDiffOn

lemma localized_equation (C : Pointed.Comparison q p) (B : Patch M a b)
    (hc : Pointed.flowAlong C (fun _ => Icc a b) G (Icc a b) g)
    (h : ∀ᶠ i in atTop, PatchSolution (G i) B (C.map i) (v i)) :
    ∀ᶠ i in atTop, SlabEquation B (sampleMetric B (C.map i) (G i))
      (boxed M (samples C v B i)) := by
  have bounds := sample_bounds C hc B
  obtain ⟨m,hm,hb⟩ := bounds.lower
  have hinv : ∀ᶠ i in atTop, ∀ j k, ContDiffOn ℝ ∞
      (fun z => (sampleMetric B (C.map i) (G i) z)⁻¹ j k) (patchSlab B) :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => (bounds.inv j k).smooth
  filter_upwards [h,localized_smooth C B h,hinv,hb,C.pointedEmbedding,patchDomains C B]
    with i hi hs hin hp he hD
  let f := boxed M (samples C v B i)
  let P := sampleMetric B (C.map i) (G i)
  have hf : ContDiffOn ℝ ∞ f (patchSlab B) :=
    hs.comp (contDiffOn_snd.prodMk (PiLp.contDiff_toLp.contDiffOn.comp contDiffOn_fst
      (mapsTo_univ _ _))) (fun z hz => ⟨hz.2,Metric.ball_subset_closedBall hz.1⟩)
  refine ⟨hf,hin,?_⟩
  intro z hz
  have ht := patch_times B hz.2
  have hy : compPatch B (C.map i) z.1 ∈ C.map i '' footprint B :=
    mem_image_of_mem _ (mem_image_of_mem _ (interior_subset (inPatch_interior B hz.1)))
  have hsp : ScalarOn (A i) univ (v i (patchLoc B z).2) :=
    hi.smooth.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => ⟨ht,hx⟩)
  have hl := patch_lap (P := P) (v := f) (g := G i (patchLoc B z).2) B
    (F := C.map i) he.1 (fun x hx => he.2.2.2.1.contMDiffAt
      ((C.opened i).mem_nhds (hD _ (interior_subset (inPatch_interior B hx)))))
    hsp hz (fun _ _ => rfl) rfl (fun _ hx => hm.trans_le (hp _ ⟨hx,hz.2⟩))
    (flux_diff (z := z) (smooth_slice hf hz)
      (fun j k => (smooth_slice (hin j k) hz).differentiableAt (by simp)))
  have hr := sample_potential he.1 B (C.map i) hi.flow
    (fun _ hs => (patch_time B hs).1) hz (hm.trans_le (hp _ hz))
  have hd : HasDerivWithinAt (fun s => B.t-B.scale^2*s) (-(B.scale^2)) (boxTimes B) z.2 := by
    simpa using (((hasDerivAt_id' z.2).const_mul (B.scale^2)).const_sub B.t).hasDerivWithinAt
      (s := boxTimes B)
  apply ((hi.solves _ ht _ hy).comp z.2 hd (patch_times B)).congr_deriv
  rw [flowRhs,hr,← hl]
  change _ = B.scale^2 * laplacian (G i (patchLoc B z).2) (v i (patchLoc B z).2)
    (compPatch B (C.map i) z.1) + _ * v i (patchLoc B z).2 (compPatch B (C.map i) z.1)
  simp only [patchLoc]
  ring

lemma localized_windows (C : Pointed.Comparison q p) (B : Patch M a b)
    (hc : Pointed.flowAlong C (fun _ => Icc a b) G (Icc a b) g)
    (h : ∀ᶠ i in atTop, PatchSolution (G i) B (C.map i) (v i)) :
    windows M (samples C v B) := by
  have hb := sample_bounds C hc B
  obtain ⟨l,hl,h1,he⟩ := sample_elliptic C hc B
  have hlL := h1.trans ((one_le_inv₀ hl).mpr h1)
  obtain ⟨d,H,hd,hH,hw⟩ := hb.weak_bounds hl hlL he
  obtain ⟨m,hm,hρ⟩ := patchDensity C hc B
  have hr : 0 < B.radius := by linarith [B.big]
  have heq := localized_equation C B hc h
  have hsm := localized_smooth C B h
  let c := B.scale ^ M.dim * m
  refine ⟨l,l⁻¹,B.radius*d,H*B.radius^2,c,B.radius,1,hl,hlL,by positivity,by positivity,
    mul_pos (pow_pos B.pos _) hm,one_pos,?_,B.fits,B.big,?_⟩
  · filter_upwards [h,hw,hρ,heq,hsm,C.pointedEmbedding,patchDomains C B]
      with i hi hcoef hdet eq sm emb dom
    refine ⟨eq.weak hd hH sm (fun t ht x => hi.positive _ (patch_times B ht) _)
      hcoef.1 hcoef.2,fun _ => c,fun _ _ => le_rfl,?_,?_⟩
    · have hsub : Q B.radius (0 : Point M.dim) ⊆
          boxTimes B ×ˢ Metric.closedBall 0 B.radius := by
        simpa [Q,boxTimes] using (Set.prod_mono
          (Ioo_subset_Icc_self (a := -(B.radius^2)) (b := (0 : ℝ)))
          (Metric.ball_subset_closedBall (x := (0 : Space M.dim)) (ε := B.radius)))
      exact (continuousOn_const.mul (sm.continuousOn.mono hsub)).aemeasurable
        (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
    intro s hs
    rw [ENNReal.ofReal_one]
    have ht := patch_times B (Ioo_subset_Icc_self hs)
    obtain ⟨V,hV⟩ := hi.mass _ ht
    have mem (x) (hx : x ∈ closure (boxSet B)) : inPatch B x ∈ patchSpace B :=
      ⟨WithLp.toLp 2 x,boxClosed B hx,rfl⟩
    refine (patch_mass B (C.map i) emb.1 V (v i _) ?_ ?_ hm ?_).trans hV
    · intro x hx y hy e
      have hx' := mem _ (subset_closure hx)
      have hy' := mem _ (subset_closure hy)
      have ee : (⟨_,dom _ hx'⟩ : C.domain i) = ⟨_,dom _ hy'⟩ := emb.2.2.2.2.2.injective e
      have ex := (chart B.origin).symm.injOn (patchSubset B hx') (patchSubset B hy')
        (congrArg Subtype.val ee)
      exact smul_right_injective _ B.pos.ne' (add_left_cancel ex)
    · exact fun x hx => (emb.2.2.2.1.contMDiffAt
        ((C.opened i).mem_nhds (dom _ (mem x hx)))).mdifferentiableAt (by simp)
    · exact fun x hx => hdet (inPatch B x,B.t-B.scale^2*s)
        ⟨mem x (subset_closure hx),Ico_subset_Icc_self ht⟩
  · intro k
    obtain ⟨R,hR,hk⟩ := operator_bounds B hb he k
    refine ⟨R,hR,?_⟩
    filter_upwards [hk,heq,hsm] with i hi eq sm
    obtain ⟨hreg,hn,S,hS⟩ := finite_sample B _ sm
    exact ⟨S,⟨_,hi,eq.solves_unit⟩,hreg,hn,hS⟩

lemma window_of_cut (C : Pointed.Comparison q p) (B : Patch M a b)
    (hc : Pointed.flowAlong C (fun _ => Icc a b) G (Icc a b) g)
    (h : ∀ᶠ i in atTop, ∃ f, PatchSolution (G i) B (C.map i) f ∧
      ∀ t, EqOn (f t) (v i t) (C.map i '' footprint B)) :
    WindowOn (fun i t x => v i t (C.map i x)) B := by
  classical
  let P := fun i (f : ℝ → A i → ℝ) => PatchSolution (G i) B (C.map i) f ∧
    ∀ t, EqOn (f t) (v i t) (C.map i '' footprint B)
  let f := fun i => if h : ∃ f, P i f then h.choose else v i
  have hf : ∀ᶠ i in atTop, P i (f i) := by
    filter_upwards [h] with i hi
    change ∃ f, P i f at hi
    simpa only [f,dite_eq_left hi] using hi.choose_spec
  refine ⟨samples C f B,localized_windows C B hc (hf.mono fun _ hi => hi.1),?_⟩
  filter_upwards [hf] with i hi z hz
  exact hi.2 _ (mem_image_of_mem _ (footprint_mem B hz))

lemma bounded_test_integrable {m : RiemannianMetric M} (V : Volume m)
    {f χ : M → ℝ} (hi : Integrable f (V.measure.μ.restrict D))
    (ht : Test D χ) (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => χ x * f x) (V.measure.μ.restrict D) := by
  have hc := continuousOn_univ.mp ht.1.continuousOn
  exact hi.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)

theorem fixed_interior_limit : fixedInteriorLimit := by
  intro M g a b hab hg V D q d w hw he hp hi hm
  have hwin (B : Patch M a b) (hB : Fits D B) : WindowOn w B := by
    refine window_of_cut (v := w) (KernelLimit.comparison q) B (stationary q hg) ?_
    refine Eventually.of_forall fun i => cut_solution hg B id d.opened
      (by rw [image_id]; exact footprint_compact B)
      (by rw [image_id]; exact image_subset_iff.mpr hB) (w i) (hw i) (he i) (hp i) V ?_ d.compact
    intro χ ht hb t htm
    have hχ := bounded_test_integrable (V t) (hi i t htm) ht hb
    refine ⟨hχ,le_trans (integral_mono_ae hχ (hi i t htm) ?_) (hm i t htm)⟩
    filter_upwards [ae_restrict_mem d.opened.measurableSet] with x hx
    exact mul_le_of_le_one_left (hp i t htm x hx) (hb x).2
  obtain ⟨σ,u,hσ,⟨L⟩⟩ := extract_local d hab hwin
  exact ⟨σ,u,hσ,L.joint_smooth,L.solves d.opened hg hw he,fun _ ht =>
    ⟨fun _ hx => L.pointwise ht hx,fun _ hk hs => L.bounded hw ht hk hs⟩⟩

namespace InteriorMaximum
open TensorCalculus Transport.Native KernelInterior.Coordinates
variable {x : M} {f : M → ℝ}

def pathAt (x : M) (v : Tangent M x) (s : ℝ) :=
  (chart x).symm (dirLine (chart x x) (components x x v) s)

@[simp] lemma path_zero (x : M) (v : Tangent M x) : pathAt x v 0 = x := by
  rw [pathAt,dirLine_zero,(chart x).left_inv (mem_extChartAt_source x)]

lemma pathDerivative (hx : M.model.IsInteriorPoint x) (v : Tangent M x)
    (hf : ScalarOn M (chart x).source f) :
    ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (f ∘ pathAt x v)
      (Geometry.d f (pathAt x v s) (extend x v (pathAt x v s))) s := by
  have hi : chart x x ∈ interior (chart x).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ x) (mem_chart_source _ x)).mp hx
  let l := dirLine (chart x x) (components x x v)
  have hl : ∀ s, HasDerivAt l (components x x v) s := by
    intro s
    simpa only [l,dirLine,one_smul] using!
      ((hasDerivAt_id' s).smul_const (components x x v)).const_add (chart x x)
  filter_upwards [(hl 0).continuousAt.preimage_mem_nhds
    (isOpen_interior.mem_nhds (show l 0 ∈ interior (chart x).target by simpa only [l,dirLine_zero] using hi))] with s hs
  change l s ∈ interior (chart x).target at hs
  have hsrc := (chart x).map_target (interior_subset hs)
  have hF := ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) x).contMDiffAt
    (mem_interior_iff_mem_nhds.mp hs)).mdifferentiableAt (by simp)
  have hD := (hf.contMDiffAt ((isOpen_extChartAt_source _).mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp (l s) hD hF
  rw [mfderiv_eq_fderiv] at hd
  have hr : range M.model ∈ 𝓝 (l s) := mem_of_superset (mem_interior_iff_mem_nhds.mp hs)
    (by rw [chart,extChartAt_target]; exact inter_subset_right)
  have he := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (interior_subset hs)
  rw [mfderivWithin_of_mem_nhds hr] at he
  have hv : extend x v (pathAt x v s) =
      mfderiv 𝓘(ℝ, X M) M.model (chart x).symm (l s) (components x x v) := by
    apply (isInvertible_mfderiv_extChartAt hsrc).inverse_apply_eq.mpr
    exact (DFunLike.congr_fun he (components x x v)).symm
  rw [hv]
  exact (((hD.comp _ hF).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (hl s))).congr_deriv (DFunLike.congr_fun hd (components x x v))

lemma dir_nonpos (hx : M.model.IsInteriorPoint x) (v : Tangent M x)
    (hf : ScalarOn M univ f) (hm : IsLocalMax f x) :
    Geometry.d f x v = 0 ∧
    Geometry.d (fun y => Geometry.d f y (extend x v y)) x v ≤ 0 := by
  have hs := hf.mono (subset_univ (chart x).source)
  have hp := pathDerivative hx v hs
  have hp0 := hp.self_of_nhds
  rw [path_zero,extend_self] at hp0
  have h2 := (pathDerivative hx v (directional_smooth (isOpen_extChartAt_source x)
    hs (extend_smooth x v))).self_of_nhds
  rw [path_zero,extend_self] at h2
  have he : deriv (f ∘ pathAt x v) =ᶠ[𝓝 0] (fun y => Geometry.d f y (extend x v y)) ∘
      pathAt x v := hp.mono fun _ h => h.deriv
  have hc : ContinuousAt (pathAt x v) 0 := by
    have h := (pathDerivative hx v hs).self_of_nhds
    have hl := (dirLine_rate (chart x x) (components x x v)).continuousAt
    exact ((continuousOn_extChartAt_symm x).continuousAt (by
      rw [dirLine_zero]
      exact mem_interior_iff_mem_nhds.mp
        ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
          (chart_mem_atlas _ x) (mem_chart_source _ x)).mp hx))).comp hl
  have hm' : IsLocalMax (f ∘ pathAt x v) 0 := by
    change ∀ᶠ s in 𝓝 0, f (pathAt x v s) ≤ f (pathAt x v 0)
    unfold ContinuousAt at hc
    rw [path_zero] at hc ⊢
    exact hc.eventually hm
  refine ⟨hp0.deriv.symm.trans hm'.deriv_eq_zero,?_⟩
  rw [← h2.deriv,← he.deriv_eq]
  by_contra! h
  have hn := isLocalMin_of_deriv_deriv_pos h hm'.deriv_eq_zero hp0.continuousAt
  have heq : f ∘ pathAt x v =ᶠ[𝓝 0] fun _ => f (pathAt x v 0) :=
    (hm'.and hn).mono fun _ hz => le_antisymm hz.1 hz.2
  rw [heq.deriv.deriv_eq] at h
  simp at h

lemma trace_nonpos (m : RiemannianMetric M) (L : Tangent M x →ₗ[ℝ] Tangent M x)
    (h : ∀ v, m.g x v (L v) ≤ 0) :
    traceMetric m x (fun v w => m.g x (L v) w) ≤ 0 := by
  have ht : traceMetric m x (fun v w => m.g x (L v) w) =
      LinearMap.trace ℝ (Tangent M x) L := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (basis x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
    exact (coord_inverse m (L (basis x i)) i).symm
  rw [ht]
  let : Invertible (2:ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨e,he⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (show LinearMap.IsSymm (m.g x) from LinearMap.BilinForm.isSymm_iff.mp ⟨m.symm x⟩)
  rw [LinearMap.trace_eq_matrix_trace ℝ e,Matrix.trace]
  apply Finset.sum_nonpos
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change e.repr (L (e i)) i ≤ 0
  have eq := congrArg (m.g x (e i)) (e.sum_repr (L (e i)))
  rw [map_sum,Finset.sum_eq_single i] at eq
  · rw [map_smul,smul_eq_mul] at eq
    exact nonpos_of_mul_nonpos_left (eq.trans_le (h _)) (m.positive _ _ (e.ne_zero i))
  · intro j _ hj
    rw [map_smul,show m.g x (e i) (e j) = 0 from he hj.symm,smul_zero]
  simp

lemma lap_nonpos (m : RiemannianMetric M) (hx : M.model.IsInteriorPoint x)
    (hf : ScalarOn M univ f) (hm : IsLocalMax f x) : laplacian m f x ≤ 0 := by
  have hG := gradient_smooth m hf
  have h0 : Geometry.gradient m f x = 0 := by
    apply metric_ext m
    intro i
    rw [map_zero,Geometry.gradient,sharp_basis]
    exact (dir_nonpos hx _ hf hm).1
  apply trace_nonpos m (leviLinear m (diff_of_smooth isOpen_univ (mem_univ x) hG))
  intro v
  have h := compatible M m _ (isOpen_extChartAt_source x) (extend x v) (extend x v)
    (Geometry.gradient m f) (extend_smooth x v) (extend_smooth x v)
    (hG.mono (subset_univ _)) x (mem_extChartAt_source x)
  have he : (fun y => m.g y (extend x v y) (Geometry.gradient m f y)) =
      (fun y => Geometry.d f y (extend x v y)) := by
    funext y
    exact metricDual M m y (mfderiv M.model 𝓘(ℝ, ℝ) f y).toLinearMap _
  rw [he,h0,map_zero,zero_add,nabla,extend_self] at h
  exact h.symm.trans_le (dir_nonpos hx v hf hm).2

lemma local_max_lap (m : RiemannianMetric M) (ho : IsOpen D) (hx : x ∈ D)
    (hi : M.model.IsInteriorPoint x) (hf : ScalarOn M D f) (hm : IsLocalMax f x) :
    laplacian m f x ≤ 0 := by
  obtain ⟨χ,hχ,_,h1,h0⟩ := spatial_cutoff ho isCompact_singleton (singleton_subset_iff.mpr hx)
  have he : f =ᶠ[𝓝 x] (fun y => χ y * f y) := by
    filter_upwards [h1 _ (mem_singleton x)] with y hy
    simp [hy]
  rw [lap_local m he]
  apply lap_nonpos m hi (cutoff_slice ho hf hχ h0)
  filter_upwards [hm,he] with y hy he'
  exact he'.symm.trans_le ((show f y ≤ f x from hy).trans_eq he.eq_of_nhds)

/-- Apply the maximum principle to the adjoint with a small linear penalty in time. Only points of the open domain must be ambient interior points. -/
lemma adjoint_bound (ho : IsOpen D) (hk : IsCompact (closure D))
    (hi : ∀ x ∈ D, M.model.IsInteriorPoint x) (hq : q ∈ D)
    {s : ℝ} (hs : s < b) {h : ℝ → M → ℝ} (ha : Adjoint g D s b f h)
    (hb : ∀ x, f x ≤ 1) : h b q ≤ 1 := by
  by_contra! hq'
  let c := (h b q - 1) / (2 * (b-s))
  have hc : 0 < c := by unfold c; positivity
  let H := fun z : ℝ × M => h z.1 z.2 - c * (z.1 - s)
  have hcont : ContinuousOn H (Icc s b ×ˢ closure D) :=
    ha.1.1.sub (continuousOn_const.mul (continuousOn_fst.sub continuousOn_const))
  have hqmem : (b,q) ∈ Icc s b ×ˢ closure D := ⟨right_mem_Icc.mpr hs.le,subset_closure hq⟩
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,hmax⟩ := (isCompact_Icc.prod hk).exists_isMaxOn ⟨_,hqmem⟩ hcont
  have hh : 1 < h t x - c*(t-s) := by
    refine lt_of_lt_of_le ?_ (hmax hqmem)
    change 1 < h b q - c*(b-s)
    have e : c*(b-s) = (h b q-1)/2 := by
      unfold c
      field_simp
    linarith
  have hD : x ∈ D := by
    by_contra hn
    have hf : x ∈ frontier D := ⟨hx,fun h => hn (interior_subset h)⟩
    rw [ha.1.2 _ ht _ hf] at hh
    linarith [mul_nonneg hc.le (sub_nonneg.mpr ht.1)]
  have hst : s < t := ht.1.lt_of_ne (by
    intro e
    change s = t at e
    subst t
    rw [ha.2.1 hD,sub_self,mul_zero,sub_zero] at hh
    exact (hb _).not_gt hh)
  have htt : t ∈ Ioc s b := ⟨hst,ht.2⟩
  have hlocal : IsLocalMax (h t) x := by
    filter_upwards [ho.mem_nhds hD] with y hy
    exact (sub_le_sub_iff_right (c*(t-s))).mp (hmax (show (t,y) ∈ _ from ⟨ht,subset_closure hy⟩))
  have hl := local_max_lap (f := h t) (g t) ho hD (hi x hD)
    (ha.2.2.1.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => ⟨htt,hy⟩)) hlocal
  have htend : Ioc s b ∈ 𝓝[<] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hst)]
      with r (hr : r < t) (hr' : s < r)
    exact ⟨hr',hr.le.trans ht.2⟩
  have hd := (ha.2.2.2 t htt x hD).mono_of_mem_nhdsWithin htend
  have hd' : HasDerivAt (fun r => c * (r-s)) c t := by
    simpa using ((hasDerivAt_id' t).sub_const s).const_mul c
  have ds := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t by simp)).mp
    (hd.sub hd'.hasDerivWithinAt)
  have hn : 0 ≤ laplacian (g t) (h t) x - c := by
    apply ge_of_tendsto ds
    filter_upwards [self_mem_nhdsWithin,htend] with r (hr : r < t) hr'
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax
      (show (r,x) ∈ _ from ⟨Ioc_subset_Icc_self hr',hx⟩))) (sub_nonpos.mpr hr.le)
  linarith
end InteriorMaximum

lemma image_geometry (C : Pointed.Comparison q p) (d : Domain D q) :
    ∀ᶠ i in atTop, IsOpen (C.map i '' D) ∧ IsCompact (closure (C.map i '' D)) ∧
      (∀ y ∈ C.map i '' D, (A i).model.IsInteriorPoint y) ∧ p i ∈ C.map i '' D ∧
      ContinuousOn (C.map i) D := by
  filter_upwards [C.pointedEmbedding,C.openImage,C.exhausts _ d.compact] with i he ho hc
  have hs : D ⊆ C.domain i := subset_closure.trans hc
  have hct := he.2.2.2.1.continuousOn
  refine ⟨?_,?_,?_,⟨q,d.pole,he.2.2.1⟩,hct.mono hs⟩
  · let F := fun x : C.domain i => C.map i x.val
    have hr : range F = C.map i '' C.domain i := by
      ext y
      exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
    have hF : IsOpenEmbedding F := ⟨he.2.2.2.2.2,hr.symm ▸ ho⟩
    have hd : F '' (Subtype.val ⁻¹' D) = C.map i '' D := by
      ext y
      exact ⟨fun ⟨x,hx,e⟩ => ⟨x.val,hx,e⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hs hx⟩,hx,e⟩⟩
    rw [← hd]
    exact hF.isOpenMap _ (d.opened.preimage continuous_subtype_val)
  · have hk := d.compact.image_of_continuousOn (hct.mono hc)
    exact hk.of_isClosed_subset isClosed_closure (closure_minimal
      (image_mono subset_closure) hk.isClosed)
  · rintro _ ⟨x,hx,rfl⟩
    have hm := (he.2.2.2.1.contMDiffAt ((C.opened i).mem_nhds (hs hx))).mdifferentiableAt (by simp)
    apply hm.isInteriorPoint_of_surjective_mfderiv
    · apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv M.model (A i).model (C.map i) x).toLinearMap) ?_).mp
      · exact he.2.2.2.2.1 x (hs hx)
      rw [Module.finrank_eq_card_basis (basis x),
        Module.finrank_eq_card_basis (basis (C.map i x)),Fintype.card_fin,Fintype.card_fin,he.1]
    · have h := M.model.interior_union_boundary_eq_univ (M := M.carrier)
      rw [d.ambient,union_empty] at h
      change x ∈ M.model.interior M
      rw [h]
      trivial

/-- Pair the cutoff with the kernel at each time. The adjoint maximum principle bounds this localized mass by one. -/
lemma pointed_window (C : Pointed.Comparison q p) (d : Domain D q)
    (hc : Pointed.flowAlong C (fun _ => Icc a b) G (Icc a b) g)
    (hg : ∀ᶠ i in atTop, IsFlow (G i) (Icc a b))
    {V : ∀ i t, Volume (G i t)}
    (hv : ∀ᶠ i in atTop, Kernel (V i) (C.map i '' D) a b (p i) (v i))
    (B : Patch M a b) (hB : Fits D B) :
    WindowOn (fun i t x => v i t (C.map i x)) B := by
  apply window_of_cut C B hc
  filter_upwards [image_geometry C d,hg,hv] with i hi hflow hk
  obtain ⟨ho,hcl,hI,hp,hct⟩ := hi
  have hs : footprint B ⊆ D := image_subset_iff.mpr hB
  apply cut_solution hflow B (C.map i) ho
    ((footprint_compact B).image_of_continuousOn (hct.mono hs)) (image_mono hs)
    (v i) hk.fundamental.1 hk.fundamental.2.1 hk.fundamental.2.2.1 (V i) _ hcl
  intro χ ht hb t htm
  obtain ⟨h,hh⟩ := hk.adjoint t htm χ ht
  exact ⟨bounded_test_integrable _ (hk.integrable _ htm) ht hb,
    (hk.pairing t htm χ ht h hh).trans_le
      (InteriorMaximum.adjoint_bound ho hcl hI hp htm.2 hh (fun x => (hb x).2))⟩

lemma WindowOn.subseq {B : Patch M a b} (h : WindowOn w B) (hσ : StrictMono σ) :
    WindowOn (fun i => w (σ i)) B := by
  obtain ⟨f,⟨l,L,d,H,m,R,P,hl,hL,hd,hH,hm,hP,hu,hf,hr,hk⟩,he⟩ := h
  refine ⟨fun i => f (σ i),⟨l,L,d,H,m,R,P,hl,hL,hd,hH,hm,hP,
    hσ.tendsto_atTop.eventually hu,hf,hr,?_⟩,hσ.tendsto_atTop.eventually he⟩
  intro k
  obtain ⟨c,hc,h⟩ := hk k
  exact ⟨c,hc,hσ.tendsto_atTop.eventually h⟩

namespace JointConvergence
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma unique (M : Manifold) : UniqueDiffOn ℝ (region M) :=
  Metric.isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)/4 < 0))

def Converges (M : Manifold) (k : ℕ) (F : ℕ → Fn M E) (f : Fn M E) :=
  TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (F i) (region M))
    (iteratedFDerivWithin ℝ k f (region M)) atTop (region M)

lemma post {k : ℕ} {F : ℕ → Fn M E} {f : Fn M E}
    (h : Converges M k F f) (hF : ∀ᶠ i in atTop, ContDiffOn ℝ k (F i) (region M))
    (hf : ContDiffOn ℝ k f (region M)) (L : E →L[ℝ] H) :
    Converges M k (fun i => L ∘ F i) (L ∘ f) := by
  let A := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin k => X M × ℝ) _ _ L
  unfold Converges at *
  refine ((A.uniformContinuous.comp_tendstoUniformlyOn h).congr_right ?_).congr ?_
  · exact fun x hx => (L.iteratedFDerivWithin_comp_left (hf x hx) (unique M) hx le_rfl).symm
  filter_upwards [hF] with i hi x hx
  exact (L.iteratedFDerivWithin_comp_left (hi x hx) (unique M) hx le_rfl).symm

lemma add {k : ℕ} {F G : ℕ → Fn M E} {f g : Fn M E}
    (h : Converges M k F f) (h' : Converges M k G g)
    (hF : ∀ᶠ i in atTop, ContDiffOn ℝ k (F i) (region M))
    (hG : ∀ᶠ i in atTop, ContDiffOn ℝ k (G i) (region M))
    (hf : ContDiffOn ℝ k f (region M)) (hg : ContDiffOn ℝ k g (region M)) :
    Converges M k (fun i => F i + G i) (f + g) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hF,hG,Metric.tendstoUniformlyOn_iff.mp h _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp h' _ (half_pos hε)] with i hi hj ha hb x hx
  rw [iteratedFDerivWithin_add_apply (hf _ hx) (hg _ hx) (unique M) hx,
    iteratedFDerivWithin_add_apply (hi _ hx) (hj _ hx) (unique M) hx]
  exact (dist_add_add_le _ _ _ _).trans_lt (by linarith [ha x hx,hb x hx])

variable [FiniteDimensional ℝ E]

def Chain (M : Manifold) (F : ℕ → Fn M E) :=
  (∀ i, Spatial M (F i)) ∧ ∀ i, Vertical M (F i) (F (i+1))

lemma Chain.spatial {F : ℕ → Fn M E} (h : Chain M F) :
    Chain M (fun i => KernelLimit.dx M (F i)) :=
  ⟨fun i => (h.1 i).spatialDx,fun i => Vertical.dx_rule (h.1 i) (h.1 (i+1)) (h.2 i)⟩

def Horiz (M : Manifold) (F : ℕ → Fn M E) (f : Fn M E) :=
  ∀ r : ℕ, TendstoUniformlyOn
    (fun i z => iteratedFDeriv ℝ r (fun x => F i (x,z.2)) z.1)
    (fun z => iteratedFDeriv ℝ r (fun x => f (x,z.2)) z.1) atTop (region M)

omit [FiniteDimensional ℝ E] in
lemma Horiz.spatial {F : ℕ → Fn M E} {f : Fn M E} (h : Horiz M F f) :
    Horiz M (fun i => KernelLimit.dx M (F i)) (KernelLimit.dx M f) := by
  intro r
  simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply,KernelLimit.dx] using
    post_iso (G := X M [×r]→L[ℝ] (X M →L[ℝ] E)) (h (r+1)) (continuousMultilinearCurryRightEquiv' ℝ r (X M) E)

/-- Induct on the total order. A spatial derivative preserves the vertical derivative relations, and the full derivative is a sum of two fixed linear images. -/
lemma joint_limit (k : ℕ) (F : ℕ → ℕ → Fn M E) (f : ℕ → Fn M E)
    (hF : ∀ᶠ i in atTop, Chain M (F i)) (hf : Chain M f)
    (h : ∀ j, Horiz M (fun i => F i j) (f j)) :
    ∀ j, Converges M k (fun i => F i j) (f j) := by
  induction k generalizing E with
  | zero =>
    intro j
    simpa only [Converges,iteratedFDerivWithin_zero_eq_comp,iteratedFDeriv_zero_eq_comp,
      Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
      post_iso (post_iso (h j 0) (continuousMultilinearCurryFin0 ℝ (X M) E))
        (continuousMultilinearCurryFin0 ℝ (X M × ℝ) E).symm
  | succ k ih =>
    intro j
    let A : (X M →L[ℝ] E) →L[ℝ] ((X M × ℝ) →L[ℝ] E) := (ContinuousLinearMap.fst ℝ (X M) ℝ).precomp E
    let B := ContinuousLinearMap.smulRightL ℝ (X M × ℝ) E (ContinuousLinearMap.snd ℝ _ _)
    have hx := ih (fun i j => KernelLimit.dx M (F i j)) (fun j => KernelLimit.dx M (f j))
      (hF.mono fun _ hi => hi.spatial) hf.spatial (fun j => (h j).spatial) j
    have ht := ih F f hF hf h (j+1)
    have H {u : ℕ → Fn M E} (hu : Chain M u) :=
      joint k u hu.1 hu.2 (j+1)
    have horizontalSmooth {u : ℕ → Fn M E} (hu : Chain M u) :=
      joint k _ hu.spatial.1 hu.spatial.2 j
    have hc : Converges M k (fun i => total M (F i j) (F i (j+1))) (total M (f j) (f (j+1))) :=
      add (post hx (hF.mono fun _ hi => horizontalSmooth hi) (horizontalSmooth hf) A)
        (post ht (hF.mono fun _ hi => H hi) (H hf) B)
        (hF.mono fun _ hi => A.contDiff.comp_contDiffOn (horizontalSmooth hi))
        (hF.mono fun _ hi => B.contDiff.comp_contDiffOn (H hi))
        (A.contDiff.comp_contDiffOn (horizontalSmooth hf)) (B.contDiff.comp_contDiffOn (H hf))
    let e := (continuousMultilinearCurryRightEquiv' ℝ k (X M × ℝ) E).symm
    have he {u : ℕ → Fn M E} (hu : Chain M u) :
        EqOn (fun z => e (iteratedFDerivWithin ℝ k (total M (u j) (u (j+1))) (region M) z))
          (iteratedFDerivWithin ℝ (k+1) (u j) (region M)) (region M) := by
      intro z hz
      rw [iteratedFDerivWithin_succ_eq_comp_right (unique M) hz,Function.comp_apply]
      apply congrArg e
      exact iteratedFDerivWithin_congr (fun y hy =>
        ((hu.2 j).total_rule (hu.1 j) hy).fderivWithin (unique M _ hy) |>.symm) hz k
    exact ((post_iso hc e).congr_right (he hf)).congr (hF.mono fun _ hi => he hi)

def times (M : Manifold) (f : Fn M ℝ) (n : ℕ) (z : X M × ℝ) :=
  iteratedDerivWithin n (fun t => f (z.1,t)) slab z.2

def box (M : Manifold) := Metric.closedBall (0 : X M) (1/2) ×ˢ slab

lemma chain_times {f : Fn M ℝ} (h : ContDiffOn ℝ ∞ f (box M)) : Chain M (times M f) := by
  have ht : UniqueDiffOn ℝ slab := uniqueDiffOn_Icc (by norm_num : (-1:ℝ)/4 < 0)
  have hd : UniqueDiffOn ℝ (Metric.closedBall (0 : X M) (1/2)) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (by norm_num))⟩
  have hb := JetBounds.fixed (hd.prod ht) ((isCompact_closedBall _ _).prod isCompact_Icc) h
  have hr := hb.mono (unique M) (Set.prod_mono Metric.ball_subset_closedBall (Subset.refl _))
  constructor
  · intro n
    let e := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm.toContinuousLinearEquiv
    have hf : JetBounds (region M) (fun _ => times M f n) :=
      (hr.times ht n).post e.toContinuousLinearMap
    constructor
    · intro t htm
      obtain ⟨_,hs⟩ := hf.smooth.exists
      exact hs.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx => ⟨hx,htm⟩)
    · intro r
      obtain ⟨_,hs⟩ := (hf.spaces Metric.isOpen_ball.uniqueDiffOn r).smooth.exists
      exact hs.continuousOn.congr (fun z hz =>
        (iteratedFDerivWithin_of_isOpen r Metric.isOpen_ball hz.1).symm)
  · intro n x hx t htm
    have hs : ContDiffOn ℝ ∞ (fun s => f (x,s)) slab :=
      h.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ h' => ⟨Metric.ball_subset_closedBall hx,h'⟩)
    unfold times
    rw [iteratedDerivWithin_succ]
    exact ((hs.of_le (show ((n+1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).differentiableOn_iteratedDerivWithin (m := n) (by exact_mod_cast Nat.lt_succ_self n) ht t htm).hasDerivWithinAt

lemma total_jets {F : ℕ → Fn M ℝ} {f : Fn M ℝ}
    (hF : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (F i) (box M))
    (hf : ContDiffOn ℝ ∞ f (box M))
    (h : ∀ r s, TendstoUniformlyOn (fun i => jet M r s (F i))
      (jet M r s f) atTop (region M)) (k : ℕ) : Converges M k F f := by
  have hh (s) : Horiz M (fun i => times M (F i) s) (times M f s) := by
    intro r
    let e := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin s) ℝ).symm.toContinuousLinearEquiv
    let A := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin r => X M) _ _ e.toContinuousLinearMap
    have he (u : Fn M ℝ) : EqOn (A ∘ jet M r s u)
        (fun z => iteratedFDeriv ℝ r (fun x => times M u s (x,z.2)) z.1) (region M) := by
      intro z hz
      change A (jet M r s u z) = iteratedFDeriv ℝ r (e ∘ fun x => iteratedFDerivWithin ℝ s
          (fun t => u (x,t)) slab z.2) z.1
      rw [e.iteratedFDeriv_comp_left]
      unfold KernelInterior.jet Parabolic.Systems.mixed
      rw [iteratedFDerivWithin_of_isOpen r Metric.isOpen_ball hz.1]
      rfl
    exact ((A.uniformContinuous.comp_tendstoUniformlyOn (h r s)).congr_right (he f)).congr
      (Eventually.of_forall fun i => he (F i))
  have hzero (v : Fn M ℝ) : times M v 0 = v := by funext z; simp [times]
  simpa only [hzero] using joint_limit k (fun i => times M (F i)) (times M f)
    (hF.mono fun _ hi => chain_times hi) (chain_times hf) hh 0

lemma compose {S K : Set (X M × ℝ)} {φ : X M × ℝ → X M × ℝ}
    (hs : UniqueDiffOn ℝ S) (hk : IsCompact K) (hks : K ⊆ S)
    (hφ : ContDiffOn ℝ ∞ φ S) (hm : MapsTo φ S (region M))
    {F : ℕ → Fn M ℝ} {f : Fn M ℝ}
    (hF : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (F i) (region M))
    (hf : ContDiffOn ℝ ∞ f (region M)) (h : ∀ r, Converges M r F f) (k : ℕ) :
    TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (F i ∘ φ) S)
      (iteratedFDerivWithin ℝ k (f ∘ φ) S) atTop K := by
  choose B hB using fun j : Fin (k+1) => hk.exists_bound_of_continuousOn
    ((hφ.continuousOn_iteratedFDerivWithin (m := j.val) (by simp) hs).mono hks)
  obtain ⟨R,hR⟩ := (finite_range B).bddAbove
  let D := max 1 R
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_left _ _)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε / ((k.factorial : ℝ) * D^k + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hall := eventually_all.mpr fun j : Fin (k+1) =>
    Metric.tendstoUniformlyOn_iff.mp (h j.val) δ hδ
  filter_upwards [hF,hall] with i hi hi' x hx
  rw [dist_eq_norm,← iteratedFDerivWithin_sub_apply
    ((hf.comp hφ hm).of_le (by simp) _ (hks hx))
    ((hi.comp hφ hm).of_le (by simp) _ (hks hx)) hs (hks hx)]
  have he : (k.factorial : ℝ) * δ * D^k < ε := by
    have he' := (div_mul_cancel₀ ε (show (k.factorial : ℝ) * D^k + 1 ≠ 0 by positivity))
    change δ * _ = ε at he'
    linarith
  refine lt_of_le_of_lt (norm_iteratedFDerivWithin_comp_le (hf.sub hi) hφ
    (by simp) (unique M) hs hm (hks hx) ?_ ?_) he
  · intro j hj
    change ‖iteratedFDerivWithin ℝ j (f - F i) (region M) (φ x)‖ ≤ δ
    rw [iteratedFDerivWithin_sub_apply (i := j) (hf.of_le (by simp) _ (hm (hks hx)))
      (hi.of_le (by simp) _ (hm (hks hx))) (unique M) (hm (hks hx)),← dist_eq_norm]
    exact (hi' ⟨j,Nat.lt_succ_of_le hj⟩ _ (hm (hks hx))).le
  · intro j hj hj'
    exact (hB ⟨j,Nat.lt_succ_of_le hj'⟩ x hx).trans
      ((hR (mem_range_self _)).trans ((le_max_right _ _).trans
        (le_self_pow₀ (le_max_left _ _) (by omega))))

lemma on_box {B : Patch M a b} (hB : Fits D B) (hu : SmoothOnCylinder (Ico a b) D u) :
    ContDiffOn ℝ ∞ (localize B u) (box M) := by
  have hs : box M ⊆ patchSlab B := by
    refine Subset.trans ?_ (unit_subset B)
    exact Set.prod_mono (Metric.closedBall_subset_ball (by norm_num))
      (Icc_subset_Icc (by norm_num) le_rfl)
  have ht : ContDiffOn ℝ ∞ (fun z : X M × ℝ => B.t-B.scale^2*z.2) (box M) :=
    contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_snd)
  have hx : ContDiff ℝ ∞ (fun z : X M × ℝ => inPatch B z.1) := by unfold inPatch; fun_prop
  have hy := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) B.origin).comp
    (hx.contDiffOn (s := box M)).contMDiffOn
    (fun z hz => patchSubset B (interior_subset (inPatch_interior B (hs hz).1)))
  exact (hu.comp (ht.contMDiffOn.prodMk hy) (fun z hz =>
    ⟨patch_times B (hs hz).2,hB (interior_subset (inPatch_interior B (hs hz).1))⟩)).contDiffOn

def chartSet (D : Set M) (x : M) (a b : ℝ) :=
  ((chart x).target ∩ (chart x).symm ⁻¹' D) ×ˢ Ico a b

def coord (x : M) (z : X M × ℝ) := (z.2,(chart x).symm z.1)

lemma target_open (d : Domain D q) (x : M) : IsOpen ((chart x).target ∩ (chart x).symm ⁻¹' D) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  let z := (chart x).symm y
  have hi : M.model.IsInteriorPoint z := by
    have h := M.model.interior_union_boundary_eq_univ (M := M.carrier)
    rw [d.ambient,union_empty] at h
    change z ∈ M.model.interior M
    rw [h]
    trivial
  have hm : chart x z ∈ interior (chart x).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ x) (by simpa only [chart,extChartAt_source] using
        ((chart x).map_target hy.1))).mp hi
  rw [show chart x z = y from (chart x).right_inv hy.1] at hm
  have hn := mem_interior_iff_mem_nhds.mp hm
  exact inter_mem hn (((continuousOn_extChartAt_symm x).continuousAt hn)
    (d.opened.mem_nhds hy.2))

lemma coord_smooth (D : Set M) (x : M) (a b : ℝ) :
    ContMDiffOn 𝓘(ℝ, X M × ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞ (coord x) (chartSet D x a b) :=
  contDiffOn_snd.contMDiffOn.prodMk
    ((contMDiffOn_extChartAt_symm x).comp contDiffOn_fst.contMDiffOn (fun _ hz => hz.1.1))

lemma chart_smooth (x : M) (h : SmoothOnCylinder (Ico a b) D u) :
    ContDiffOn ℝ ∞ (Function.uncurry u ∘ coord x) (chartSet D x a b) :=
  (h.comp (coord_smooth D x a b) (fun _ hz => ⟨hz.2,hz.1.2⟩)).contDiffOn

/-- Near each chart point, transfer convergence by composing with the inverse patch coordinates. The derivative domain is restricted only by open sets. -/
lemma chart_limit (d : Domain D q) (L : LocalLimit D a b w σ u)
    (hw : ∀ᶠ i in atTop, SmoothOnCylinder (Ico a b) D (w (σ i))) (x : M) :
    Pointed.smoothLimitOn (chartSet D x a b)
      (fun i => Function.uncurry (w (σ i)) ∘ coord x) (Function.uncurry u ∘ coord x) := by
  refine ⟨chart_smooth x L.joint_smooth,fun K hk hK =>
    ⟨hw.mono fun i hi z hz => chart_smooth x hi z (hK hz),?_⟩⟩
  intro k
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
  intro entourage hent z hz
  let T := chartSet D x a b
  have hT : UniqueDiffOn ℝ T :=
    (target_open d x).uniqueDiffOn.prod (uniqueDiffOn_Ico _ _)
  obtain ⟨j,hj⟩ := L.covers _ (hK hz).2 _ (hK hz).1.2
  let B := L.patch j
  have hn : ∀ᶠ y in 𝓝[T] z, coord x y ∈ cover B :=
    ((coord_smooth D x a b).continuousOn z (hK hz)).eventually
      (isOpen_interior.mem_nhds hj)
  obtain ⟨U,hu,ho,hzU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hn)
  obtain ⟨V,hzV,hV,hVU⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hzU)
  let S := T ∩ U
  let φ := invLoc B ∘ coord x
  have hcov (y) (hy : y ∈ S) : coord x y ∈ cover B := hu hy.2 hy.1
  have hm : MapsTo φ S (region M) := fun y hy => (cover_mem (hcov y hy) hy.1.2.1).1
  have hφ : ContDiffOn ℝ ∞ φ S := by
    have hc := (coord_smooth D x a b).mono (show S ⊆ T from inter_subset_left)
    have hx : ContDiffOn ℝ ∞ (fun y => chart B.origin (coord x y).2) S := by
      refine ((contMDiffOn_extChartAt (I := M.model) (x := B.origin)).comp
        (contMDiffOn_snd.comp (t := univ) hc (fun _ _ => mem_univ _)) ?_).contDiffOn
      intro y hy
      simpa only [chart,extChartAt_source,mem_preimage,Function.comp_apply]
        using (interior_subset (hcov y hy)).1
    exact ((contDiffOn_const (c := B.scale⁻¹)).smul (hx.sub (contDiffOn_const (c := B.center)))).prodMk
      (((contDiffOn_const (c := B.t)).sub contDiffOn_snd).div_const (B.scale^2))
  have hsub : K ∩ V ⊆ S := inter_subset_inter hK hVU
  have hb := on_box (L.fits j) L.joint_smooth
  have hbb := hw.mono fun _ hi => on_box (L.fits j) hi
  have hs : region M ⊆ box M := Set.prod_mono Metric.ball_subset_closedBall (Subset.refl _)
  have hlim := compose (hT.inter ho) (hk.inter_right hV) hsub hφ hm
    (hbb.mono fun _ hi => hi.mono hs) (hb.mono hs)
    (total_jets hbb hb (L.jets j)) k
  refine ⟨K ∩ V,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hzV),?_⟩
  filter_upwards [hlim entourage hent] with i hi y hy
  have he (f : ℝ → M → ℝ) :
      iteratedFDerivWithin ℝ k (Function.uncurry f ∘ coord x) T y =
        iteratedFDerivWithin ℝ k (localize B f ∘ φ) S y := by
    rw [← iteratedFDerivWithin_inter_open ho (hsub hy).2]
    apply iteratedFDerivWithin_congr _ (hsub hy)
    intro r hr
    simp only [Function.comp_apply,φ,localize,(cover_mem (hcov r hr) hr.1.2.1).2]
    rfl
  rw [he,he]
  exact hi y hy
end JointConvergence

theorem pointed_interior_limit : pointedInteriorLimit := by
  intro M A q p C a b hab g G _ hg hc D d V W u v _ hv F
  refine ⟨pull_continuous C d hv,?_⟩
  intro σ hσ
  obtain ⟨τ,w,hτ,⟨L⟩⟩ := extract_local (w := fun i => F (σ i)) d hab
    (fun B hB => (pointed_window C d hc hg hv B hB).subseq hσ)
  refine ⟨τ,w,hτ,fun t ht => ⟨?_,fun _ hk hs => L.slices ht hk hs⟩,?_⟩
  · exact L.joint_smooth.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨ht,hx⟩)
  intro x
  apply JointConvergence.chart_limit d L
  refine (hσ.tendsto_atTop.comp hτ.tendsto_atTop).eventually
    (show ∀ᶠ i in atTop, SmoothOnCylinder (Ico a b) D (F i) from ?_)
  filter_upwards [C.exhausts _ d.compact,C.pointedEmbedding,hv] with i hi he hk
  have hmap : ContMDiffOn M.model (A i).model ∞ (C.map i) D :=
    he.2.2.2.1.mono (subset_closure.trans hi)
  exact hk.fundamental.1.comp
    (contMDiffOn_fst.prodMk (hmap.comp contMDiffOn_snd (fun _ hz => hz.2)))
    (fun _ hz => ⟨hz.1,mem_image_of_mem _ hz.2⟩)

end IndexGeometry.GEO12.DirichletKernels
