import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.GradientCluster
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SegmentBound
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LimitingClarke
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation

open Filter Topology Metric Set
open scoped RealInnerProductSpace
noncomputable section
namespace FourVolumeAnalysis.AN17
open private bounds steps slope from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LimitingClarke
local notation "V" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

private theorem compactHull {S : Set (V n)} (h : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  let N := Module.finrank ℝ (V n) + 1
  let F (k : ℕ) (a : (Fin k → ℝ) × (Fin k → V n)) := ∑ i, a.1 i • a.2 i
  let T (k : ℕ) := stdSimplex ℝ (Fin k) ×ˢ (univ.pi fun _ : Fin k => S)
  have eq : convexHull ℝ S = ⋃ k ∈ Iic N, F k '' T k := by
    ext x
    simp only [mem_iUnion, mem_Iic, mem_image, exists_prop]
    constructor
    · intro hx
      obtain ⟨ι, inst, z, w, hz, ha, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, ha.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1), (w ∘ e, z ∘ e),
        ⟨⟨fun i => (hw _).le, (e.sum_comp w).trans hs⟩, fun i _ => hz ⟨e i,rfl⟩⟩, ?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans he
    · rintro ⟨k, _, ⟨w,z⟩, ⟨hw,hz⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ S (hz i (mem_univ _)))
  rw [eq]
  apply (finite_Iic N).isCompact_biUnion
  intro k _
  exact ((isCompact_stdSimplex ℝ (Fin k)).prod (isCompact_univ_pi fun _ => h)).image
    (show Continuous (F k) by unfold F; fun_prop)

variable (U : Set (V n)) (hU : IsOpen U) (f : V n → ℝ)
  (hf : LocallyLipschitzOn U f) (x : V n) (hx : x ∈ U)

include hx in
private theorem gradientRegular (hd : DifferentiableAt ℝ f x) :
    gradient f x ∈ regularSubdiff U hU (fun y => (f y : EReal)) x := by
  refine ⟨hx, EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  have ht : Tendsto (fun h => x + h) (𝓝 (0 : V n)) (𝓝 x) := by
    have hc : Continuous (fun h : V n => x + h) := by fun_prop
    simpa using hc.tendsto 0
  have hq : Tendsto (fun h => (f (x+h) - f x - ⟪gradient f x,h⟫) / ‖h‖)
      (𝓝 (0 : V n)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def, norm_div, div_eq_inv_mul] using
      (hasGradientAt_iff_tendsto.mp hd.hasGradientAt).comp ht
  have he := (continuous_coe_real_ereal.tendsto 0).comp hq
  rw [EReal.coe_zero] at he
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  apply le_liminf_of_le
  · isBoundedDefault
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (he.eventually (lt_mem_nhds hb))]
    with h hh
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_div]
  exact hh.le

include hf hx in
private theorem gradientsLimiting :
    gradientLimits U f x ⊆ limitingSubdiff U hU (fun y => (f y : EReal)) x := by
  rintro p ⟨y, hy, ht, hp⟩
  refine ⟨hx, EReal.coe_ne_bot _, EReal.coe_ne_top _, y, fun j => gradient f (y j),
    fun j => gradientRegular U hU f _ (hy j).1 (hy j).2, ht, ?_, hp⟩
  exact (continuous_coe_real_ereal.tendsto _).comp
    (((hf.continuousOn x hx).continuousAt (hU.mem_nhds hx)).tendsto.comp ht)

private theorem directionalMax (d : V n) :
    IsGreatest ((fun p => ⟪p,d⟫) '' gradientLimits U f x)
      (clarkeDerivative U hU f hf x hx d) := by
  obtain ⟨m, hm, ht, hl⟩ := (gradientCluster U hU f hf x hx).2.2 d
  suffices clarkeDerivative U hU f hf x hx d ≤ m by rwa [le_antisymm this hl]
  obtain ⟨K, s, hs, hk⟩ := hf hx
  rw [hU.nhdsWithin_eq hx] at hs
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (hU.mem_nhds hx))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hR)] with r hr hrR
  have hip : 0 < r := hr
  have sub : ball x r ⊆ s ∩ U := (ball_subset_ball (le_of_lt hrR)).trans hsub
  have lip := hk.mono (sub.trans inter_subset_left)
  apply limsup_le_of_le (bounds U hU f hf x hx d).2
  have he : Tendsto (fun z : V n × ℝ => z.1 + z.2 • d) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
    have hc : Continuous (fun z : V n × ℝ => z.1 + z.2 • d) := by fun_prop
    simpa using hc.tendsto (x, (0 : ℝ))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [he (ball_mem_nhds x hip), (continuous_fst.tendsto (x,(0 : ℝ)))
    (ball_mem_nhds x hip)] with z hz hy ha
  apply segmentBound lip hy hz ha.1
  intro y h hd
  refine le_csSup ?_ ⟨y, ⟨(sub h).2, hd, h⟩, rfl⟩
  refine ⟨(K : ℝ) * ‖d‖, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hw' : ‖gradient f w‖ ≤ (K : ℝ) := by
    simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hw.2.2) lip
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hw' (norm_nonneg _)))

theorem gradientRepresentation : gradientRepresentationStatement := by
  intro n U hU f hf x hx
  let G := gradientLimits U f x
  let L := limitingSubdiff U hU (fun y => (f y : EReal)) x
  let C := clarkeSubdiff U hU f hf x hx
  have hG : IsCompact (convexHull ℝ G) := compactHull (gradientCluster U hU f hf x hx).2.1
  have hconv : Convex ℝ C := by
    intro p hp q hq a b ha hb hab d
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hp d) ha)
      (mul_le_mul_of_nonneg_left (hq d) hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  have hGL : convexHull ℝ G ⊆ convexHull ℝ L :=
    convexHull_mono (gradientsLimiting U hU f hf x hx)
  have hLC : convexHull ℝ L ⊆ C :=
    convexHull_min (LimitingClarke.limiting_subset_clarke U hU f hf x hx) hconv
  have hCG : C ⊆ convexHull ℝ G := by
    intro p hp
    by_contra hn
    obtain ⟨l,u,hu,hl⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ G) hG.isClosed hn
    let d := (InnerProductSpace.toDual ℝ (V n)).symm l
    obtain ⟨q,hq,he⟩ := (directionalMax U hU f hf x hx d).1
    have hh := hp d
    rw [← he] at hh
    change ⟪p,d⟫ ≤ ⟪q,d⟫ at hh
    rw [real_inner_comm d p, real_inner_comm d q] at hh
    simp only [d, InnerProductSpace.toDual_symm_apply] at hh
    exact (hu q (subset_convexHull ℝ G hq)).not_ge (hl.le.trans hh)
  have eq := hGL.antisymm (hLC.trans hCG)
  exact ⟨hCG.antisymm (hGL.trans hLC), eq, directionalMax U hU f hf x hx,
    hG, eq ▸ hG⟩

end FourVolumeAnalysis.AN17
