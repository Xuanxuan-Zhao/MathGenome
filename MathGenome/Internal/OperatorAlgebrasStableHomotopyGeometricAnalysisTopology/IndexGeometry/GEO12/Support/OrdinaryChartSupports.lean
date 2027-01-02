import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryChartSupports
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrdinaryChartCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthFirst
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SupportDistribution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum

noncomputable section
open scoped Manifold Topology ContDiff
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.SupportDistribution
open IndexGeometry.GEO12.OrdinaryChartCalculus
namespace IndexGeometry.GEO12.OrdinaryChartSupports
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private lemma finite_bound {X ι : Type} [TopologicalSpace X] [Finite ι] {x : X}
    (f : ι → X → ℝ) (hc : ∀ i, ContinuousAt (f i) x) :
    ∃ A : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, |f i y| ≤ A := by
  obtain ⟨A,hA⟩ := (finite_range (fun i => |f i x|)).bddAbove
  refine ⟨A+1, eventually_all.mpr fun i => ?_⟩
  have hi : |f i x| ≤ A := hA (mem_range_self i)
  exact ((hc i).abs.eventually (gt_mem_nhds (show |f i x| < A+1 by linarith))).mono
    fun _ h => le_of_lt h

private lemma mixed_bound {E : Type} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (H : E → E → ℝ) (u v : E) {D K : ℝ}
    (hh : ∀ w, |H w w| ≤ D * G w w)
    (hp : 2 * H u v = H (u+v) (u+v) - H u u - H v v)
    (hu : |D * G u u| ≤ K) (hv : |D * G v v| ≤ K)
    (huv : |D * G u v| ≤ K) (hvu : |D * G v u| ≤ K) :
    |H u v| ≤ 3*K := by
  have hs := hh (u+v)
  simp only [map_add, LinearMap.add_apply, mul_add] at hs
  have hb : |H (u+v) (u+v)| ≤ 4*K := by
    linarith only [hs,(abs_le.mp hu).2,(abs_le.mp hv).2,(abs_le.mp huv).2,(abs_le.mp hvu).2]
  have h₁ := abs_le.mp ((hh u).trans (abs_le.mp hu).2)
  have h₂ := abs_le.mp ((hh v).trans (abs_le.mp hv).2)
  rw [abs_le] at hb ⊢
  constructor <;> linarith

private lemma coord_bound {n : ℕ} (G : MetricField 1 n) (z : Domain 1 n)
    (F : V n → ℝ) {A : ℝ} (hg : ∀ k i j, |gamma G z k i j| ≤ A)
    (hh : ∀ i j, |dx (fun y => dx F y j) z.2 i -
      ∑ k, gamma G z k i j * dx F z.2 k| ≤ A) (i j : Fin n) :
    |dx (fun y => dx F y j) z.2 i| ≤ A + ∑ k, A * |dx F z.2 k| := by
  let s := ∑ k, gamma G z k i j * dx F z.2 k
  refine le_trans (show |dx (fun y => dx F y j) z.2 i| ≤
    |dx (fun y => dx F y j) z.2 i - s| + |s| from
      by simpa using abs_add_le (dx (fun y => dx F y j) z.2 i - s) s) ?_
  refine add_le_add (hh i j) ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  exact Finset.sum_le_sum fun k _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg k i j) (abs_nonneg _)

variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T b : ℝ} {p a : M}

private lemma domain_mem (hb : b ∈ Ioo 0 T) {z : Domain 1 M.dim} (hz : z ∈ patch p a b) :
    RegularDomain T b p (z.1 0) ((extChartAt M.model a).symm z.2) :=
  ⟨hz.1.1.le,hz.1.2,hb.2,hz.2.2⟩

private lemma chart_touch (hc : Closed M) {z : Domain 1 M.dim} (hz : z ∈ patch p a b)
    {W : Set M} (ho : IsOpen W) (hx : (extChartAt M.model a).symm z.2 ∈ W)
    {f : M → ℝ}
    (he : f ((extChartAt M.model a).symm z.2) = lift a (ordinary g b p) z)
    (hle : ∀ y ∈ W, ordinary g b p (z.1 0) y ≤ f y) :
    touches (lift a (ordinary g b p)) z (f ∘ (extChartAt M.model a).symm) := by
  refine ⟨he,?_⟩
  filter_upwards [(symm_smooth (y := z.2) hc hz.2.1).continuousAt.preimage_mem_nhds
    (ho.mem_nhds hx)] with y hy using hle _ hy

private lemma local_contacts (hc : Closed M) (hb : b ∈ Ioo 0 T)
    (hs : Geometric M g T b p) (hr : Regular (patch p a b) (field g a))
    (z : Domain 1 M.dim) (hz : z ∈ patch p a b) :
    ∃ A : ℝ, ∀ᶠ w in 𝓝 z, w ∈ patch p a b →
      ∃ F : V M.dim → ℝ, touches (lift a (ordinary g b p)) w F ∧
        (∀ᶠ y in 𝓝 w.2, ContDiffAt ℝ ∞ F y) ∧
        ∀ i j, |dx (fun y => dx F y j) w.2 i| ≤ A + ∑ k, A * |dx F w.2 k| := by
  obtain ⟨J,W,D,hJ,ht,hW,hx,_,h⟩ := hs _ _ (domain_mem hb hz)
  obtain ⟨K,hK⟩ := finite_bound
    (fun ij : Fin M.dim × Fin M.dim => fun w => D * field g a w ij.1 ij.2)
    (fun ij => continuousAt_const.mul ((hr.2.2 ij.1 ij.2).contDiffAt
      (hr.1.mem_nhds hz)).continuousAt)
  obtain ⟨L,hL⟩ := finite_bound
    (fun q : Fin M.dim × Fin M.dim × Fin M.dim =>
      fun w => gamma (field g a) w q.1 q.2.1 q.2.2)
    (fun q => gamma_continuous hr hz q.1 q.2.1 q.2.2)
  have ct : Continuous (fun w : Domain 1 M.dim => w.1 0) :=
    (continuous_apply _).comp continuous_fst
  have cx : ContinuousAt (fun w : Domain 1 M.dim => (extChartAt M.model a).symm w.2) z :=
    (symm_smooth (y := z.2) hc hz.2.1).continuousAt.comp continuous_snd.continuousAt
  refine ⟨max (3*K) L,?_⟩
  filter_upwards [ct.continuousAt.preimage_mem_nhds (hJ.mem_nhds ht),
    cx.preimage_mem_nhds (hW.mem_nhds hx), hK, hL] with w hw hy hk hl
  intro hw'
  obtain ⟨f,hf,he,hle,hh,_⟩ := h _ hw _ hy (domain_mem hb hw')
  obtain ⟨hsm,hder,_,hpol⟩ := pullback g a w hc hw'.2.1 f W hW hy hf
  refine ⟨_,chart_touch hc hw' hW hy he hle,hsm,coord_bound (field g a) w _
    (fun k i j => (hl (k,i,j)).trans (le_max_right _ _)) ?_⟩
  intro i j
  rw [hder i j]
  exact (mixed_bound _ _ _ _ (hh _ hy) (hpol _ _) (hk (i,i)) (hk (j,j))
    (hk (i,j)) (hk (j,i))).trans (le_max_left _ _)

private lemma lift_lip (C : ℝ) (hc : Closed M) (ht : 0 < T) (hg : IsFlow g (Ico 0 T))
    (hi : TypeIBound g T C) (hb : b ∈ Ioo 0 T) (p a : M) :
    LocallyLipschitzOn (patch p a b) (lift a (ordinary g b p)) := by
  let e : Domain 1 M.dim →L[ℝ] ℝ × V M.dim :=
    (((ContinuousLinearMap.proj 0 : V 1 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (V 1) (V M.dim))).prod (ContinuousLinearMap.snd ℝ _ _))
  change LocallyLipschitzOn (e ⁻¹' LengthFirst.region p a b) (LengthFirst.pull g b p a ∘ e)
  intro z hz
  obtain ⟨W,hw,K,hK⟩ := LengthFirst.localUniform M g T C hc ht hg hi p a b hb (e z) hz
  exact ⟨_,e ⁻¹' W,mem_nhdsWithin_of_mem_nhds (e.continuous.continuousAt hw),
    (hK b ⟨le_rfl,hb.2⟩).comp (e.lipschitzWith.lipschitzOnWith (s := e ⁻¹' W))
      (fun _ h => h)⟩

theorem contacts : Specs.IndexGeometry.GEO12.OrdinaryChartSupports.contacts := by
  intro M g T C hc ht hg hi b p hb hs a U G u r
  have hr : Regular U G := regular M g T C hc ht hg hi b p hb a
  have hl : LocallyLipschitzOn U u := lift_lip C hc ht hg hi hb p a
  refine ⟨local_contacts hc hb hs hr,?_,?_⟩
  · have ct : ContinuousOn (fun z : Domain 1 M.dim => z.1 0) U :=
      ((continuous_apply _).comp continuous_fst).continuousOn
    have cx : ContinuousOn (fun z : Domain 1 M.dim => (extChartAt M.model a).symm z.2) U :=
      fun z hz => ((symm_smooth (y := z.2) hc hz.2.1).continuousAt.comp
        continuous_snd.continuousAt).continuousWithinAt
    have hsc := (ActionMinimum.scalar_smooth hg (convex_Ico _ _)
      ⟨0,⟨le_rfl,ht⟩,b,⟨hb.1.le,hb.2⟩,hb.1.ne⟩).continuousOn.comp
        (ct.prodMk cx) (fun z hz => ⟨⟨hz.1.1.le,hz.1.2.trans hb.2⟩,mem_univ _⟩)
    exact hsc.neg.add ((continuousOn_const.sub hl.continuousOn).div
      (continuousOn_const.sub ct) (fun z hz => sub_ne_zero.mpr hz.1.2.ne'))
  filter_upwards [ae_restrict_mem hr.1.measurableSet,ae_diff hr.1 hl] with z hz hd
  obtain ⟨J,W,D,_,htz,hW,hx,_,h⟩ := hs _ _ (domain_mem hb hz)
  obtain ⟨f,hf,he,hle,_,htr⟩ := h _ htz _ hx (domain_mem hb hz)
  obtain ⟨hsm,_,htrace,_⟩ := pullback g a z hc hz.2.1 f W hW hx hf
  let F := f ∘ (extChartAt M.model a).symm
  have htouch : touches u z F := chart_touch hc hz hW hx he hle
  have hF : ContDiffAt ℝ ∞ F z.2 := hsm.self_of_nhds
  refine ⟨F,htouch,hF,?_⟩
  have hdF := touching_derivative hd htouch (hF.differentiableAt (by simp))
  have hdf := (hf.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have hpair : SupportDistribution.pairing G u u z = gradSq (g (z.1 0)) f ((extChartAt M.model a).symm z.2) := by
    have hp := pairing_eq g a z hc hz.2.1 (fun _ => f) (fun _ => f) hdf hdf
    refine Eq.trans ?_ (hp.trans (dual _ _ _ _).symm)
    change SupportDistribution.pairing G u u z = SupportDistribution.pairing G (lift a (fun _ => f)) (lift a (fun _ => f)) z
    unfold SupportDistribution.pairing dx
    rw [← hdF]
    rfl
  rw [hpair, le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm, htrace]
  dsimp only [r,remainder,lift]
  linarith only [htr]

end IndexGeometry.GEO12.OrdinaryChartSupports
