import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFiberConvergence
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GVolumeInterior

open MeasureTheory Filter Metric
open scoped Topology RealInnerProductSpace
universe u v
namespace A056.Geometry
variable {V : Type u} {W : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]

private def mappedBody (T : V →ₗ[ℝ] W) (K : ConvexBody V) : ConvexBody W :=
  ⟨T '' (K : Set V), K.convex.linear_image T,
    K.isCompact.image T.continuous_of_finiteDimensional, K.nonempty.image T⟩

omit [FiniteDimensional ℝ V] in
private theorem closePoint {A B : ConvexBody V} {d : ℝ} (h : dist A B < d)
    {p : V} (hp : p ∈ A) : ∃ y ∈ B, dist p y < d :=
  exists_dist_lt_of_hausdorffDist_lt hp h ConvexBody.hausdorffEDist_ne_top

omit [FiniteDimensional ℝ W] in
private theorem imageClose (T : V →ₗ[ℝ] W) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ A B : ConvexBody V, dist A B < d →
      ∀ x ∈ mappedBody T A, ∃ y ∈ mappedBody T B, dist x y ≤ e := by
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuous_iff.mp
    T.toContinuousLinearMap.uniformContinuous e he
  refine ⟨d, hd, fun A B hAB x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := (show x ∈ T '' (A : Set V) from hx)
  obtain ⟨y, hy, hpy⟩ := closePoint hAB hp
  exact ⟨T y, ⟨y, hy, rfl⟩, (h hpy).le⟩

private theorem innerBall {A B : ConvexBody W} {x : W} {r : ℝ} (hr : 0 < r)
    (ha : closedBall x (r+r) ⊆ (A : Set W)) (hd : dist A B ≤ r) :
    closedBall x r ⊆ (B : Set W) := by
  let C : ConvexBody W := ⟨closedBall x r, convex_closedBall _ _, isCompact_closedBall _ _,
    ⟨x, mem_closedBall_self hr.le⟩⟩
  change C ≤ B
  apply (body_le_iff_unit_support C B).2
  intro u hu
  obtain ⟨z, hz, he⟩ := (support_max C u).1
  have hm : z + r • u ∈ A := by
    apply ha
    apply (dist_triangle _ z _).trans
    exact add_le_add (by simp [dist_eq_norm, norm_smul, hu, abs_of_pos hr])
      (mem_closedBall.mp hz)
  have h := inner_le_bodySupport hm u
  change ⟪z,u⟫ = _ at he
  rw [inner_add_left, he, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at h
  linarith [(abs_sub_le_iff.mp ((dist_le_iff_support A B r hr.le).mp hd u hu)).1]

omit [FiniteDimensional ℝ W] in
private theorem correctLift (T : V →ₗ[ℝ] W) {x : W} {r R e : ℝ}
    (hr : 0 < r) (hR : 0 < R) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ A B : ConvexBody V, dist A B < d →
      (∀ y ∈ B, ‖y‖ ≤ R) → closedBall x r ⊆ T '' (B : Set V) →
      ∀ p ∈ {p ∈ A | T p = x}, ∃ q ∈ {q ∈ B | T q = x}, edist p q ≤ ENNReal.ofReal e := by
  obtain ⟨b, hb, hb'⟩ := exists_between (show (0 : ℝ) < min 1 (e/2 / (R+R)) by positivity)
  obtain ⟨hb1, hbe⟩ := lt_min_iff.mp hb'
  rw [lt_div_iff₀ (by positivity : 0 < R+R)] at hbe
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuous_iff.mp
    T.toContinuousLinearMap.uniformContinuous (b*r) (by positivity)
  refine ⟨min d (e/2), by positivity, fun A B hAB hB hball p hp => ?_⟩
  obtain ⟨y, hy, hpy⟩ := closePoint hAB hp.1
  obtain ⟨hd', he'⟩ := lt_min_iff.mp hpy
  have hxy : dist x (T y) < b*r := hp.2 ▸ (show dist (T p) (T y) < b*r from h hd')
  let a := (1-b)/b
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hb1.le) hb.le
  have hab : b*a = 1-b := mul_div_cancel₀ _ hb.ne'
  have hw : x + a • (x - T y) ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ha, ← dist_eq_norm]
    apply (mul_le_mul_of_nonneg_left hxy.le ha).trans
    rw [← mul_assoc, mul_comm a, hab]
    exact mul_le_of_le_one_left hr.le (by linarith)
  obtain ⟨z, hz, htz⟩ := hball hw
  refine ⟨(1-b) • y + b • z, ⟨B.convex hy hz (by linarith) hb.le (by ring), ?_⟩, ?_⟩
  · rw [map_add, map_smul, map_smul, htz, smul_add, smul_smul, hab]
    module
  · rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    apply (dist_triangle _ y _).trans
    rw [dist_eq_norm y, show y - ((1-b) • y + b • z) = b • (y-z) by module,
      norm_smul, Real.norm_of_nonneg hb.le, ← dist_eq_norm]
    have hm := mul_le_mul_of_nonneg_left
      ((dist_le_norm_add_norm y z).trans (add_le_add (hB y hy) (hB z hz))) hb.le
    linarith

theorem fiber_convergence [MeasurableSpace W] [BorelSpace W]
    (P : ℕ → ConvexBody V) (K : ConvexBody V) (T : V →ₗ[ℝ] W)
    (hP : Tendsto P atTop (𝓝 K)) :
    volume (frontier (T '' (K : Set V))) = 0 ∧
    (∀ x ∉ T '' (K : Set V), ∀ᶠ m in atTop, {p ∈ P m | T p = x} = ∅) ∧
    (∀ x ∈ interior (T '' (K : Set V)), ∃ r : ℝ, 0 < r ∧
      ∀ᶠ m in atTop, closedBall x r ⊆ T '' (P m : Set V)) ∧
    (∀ᵐ x ∂volume, (x ∈ T '' (K : Set V) →
      ∀ᶠ m in atTop, {p ∈ P m | T p = x}.Nonempty) ∧
      Tendsto (fun m => hausdorffEDist {p ∈ P m | T p = x} {p ∈ K | T p = x})
        atTop (𝓝 0)) := by
  have hnull : volume (frontier (T '' (K : Set V))) = 0 := volume_frontier_eq_zero _ (mappedBody T K).isCompact (mappedBody T K).convex
  have hout (x : W) (hx : x ∉ T '' (K : Set V)) :
      ∀ᶠ m in atTop, {p ∈ P m | T p = x} = ∅ := by
    obtain ⟨e, he, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((mappedBody T K).isClosed.isOpen_compl.mem_nhds hx)
    obtain ⟨d, hd, h⟩ := imageClose T he
    filter_upwards [Metric.tendsto_nhds.mp hP d hd] with m hm
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨y, hy, hxy⟩ := h _ _ hm x ⟨p, hp.1, hp.2⟩
    exact hs (mem_closedBall.mpr (dist_comm y x ▸ hxy)) hy
  have hin (x : W) (hx : x ∈ interior (T '' (K : Set V))) :
      ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ T '' (K : Set V) ∧
        ∀ᶠ m in atTop, closedBall x r ⊆ T '' (P m : Set V) := by
    obtain ⟨e, he, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hr := half_pos he
    refine ⟨e/2, hr, (closedBall_subset_closedBall (half_le_self he.le)).trans hs, ?_⟩
    obtain ⟨d, hd, h⟩ := imageClose T hr
    filter_upwards [Metric.tendsto_nhds.mp hP d hd] with m hm
    apply innerBall (A := mappedBody T K) (B := mappedBody T (P m)) hr
    · rwa [add_halves]
    exact hausdorffDist_le_of_mem_dist hr.le (h K (P m) (by rwa [dist_comm])) (h _ _ hm)
  refine ⟨hnull, hout, fun x hx => ?_, ?_⟩
  · obtain ⟨r, hr, _, hm⟩ := hin x hx
    exact ⟨r, hr, hm⟩
  have hae : ∀ᵐ x ∂volume, x ∉ frontier (T '' (K : Set V)) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hae] with x hx
  by_cases hK : x ∈ T '' (K : Set V)
  · have hi : x ∈ interior (T '' (K : Set V)) := by
      by_contra hn
      exact hx ⟨subset_closure hK, hn⟩
    obtain ⟨r, hr, hball, hm⟩ := hin x hi
    constructor
    · intro _
      filter_upwards [hm] with m h
      obtain ⟨p, hp, eq⟩ := h (mem_closedBall_self hr.le)
      exact ⟨p, hp, eq⟩
    obtain ⟨R, hR, hb⟩ := K.isBounded.exists_pos_norm_le
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨e, _, he, he'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨d, hd, hc⟩ := correctLift (x := x) T hr
      (show 0 < R+1 by positivity) (ENNReal.ofReal_pos.mp he)
    filter_upwards [hm, Metric.tendsto_nhds.mp hP d hd,
      Metric.tendsto_nhds.mp hP 1 one_pos] with m h hmd hm1
    apply le_trans _ he'.le
    apply hausdorffEDist_le_of_mem_edist
    · exact hc _ _ hmd (fun p hp => (hb p hp).trans (by linarith)) hball
    · apply hc K (P m) (by rwa [dist_comm]) _ h
      intro p hp
      obtain ⟨y, hy, hpy⟩ := closePoint hm1 hp
      have ht := dist_triangle p y 0
      rw [dist_zero_right, dist_zero_right] at ht
      linarith [hb y hy]
  · refine ⟨fun h => (hK h).elim, ?_⟩
    have hem : {p ∈ K | T p = x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp => hK ⟨p, hp.1, hp.2⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [hout x hK] with m hm
    simp [hm, hem]

end A056.Geometry
