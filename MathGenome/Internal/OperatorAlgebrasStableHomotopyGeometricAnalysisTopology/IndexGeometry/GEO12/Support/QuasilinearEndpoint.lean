import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.QuasilinearEndpoint
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EndpointSlice
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EndpointLocal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EndpointExtension

open Set Filter Topology
open scoped ContDiff
namespace IndexGeometry.GEO12.Parabolic.C06_05
open Systems Sobolev

variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {Q : QuasilinearData E} {α s T : ℝ} {F : Slice E}
  {v w : Path E}

lemma fixed_point_smooth {I : Set ℝ} (hv : SmoothPath I v) (x : M) :
    ContDiffOn ℝ ∞ (fun t => E.coord x x (v t x)) I := by
  have hx : x ∈ patch E x := ⟨mem_extChartAt_source x, E.covers x⟩
  have hd : chart x x ∈ domain E x univ := ⟨x, ⟨hx, trivial⟩, rfl⟩
  have h := (hv x).comp (f := fun t : ℝ => (chart x x,t))
    (contDiffOn_const.prodMk contDiffOn_id) (s := I) (fun t ht => ⟨hd, ht⟩)
  have he : (chart x).symm (chart x x) = x := (chart x).left_inv hx.1
  apply h.congr
  intro t _
  change E.coord x x (v t x) = E.coord x ((chart x).symm (chart x x)) (v t _)
  rw [he]

lemma time_eq_before (hw : EqOn w v (Ico s T)) {t : ℝ} (ht : t ∈ Ico s T) :
    timeDerivative (Icc s T) w t = timeDerivative (Ico s T) v t := by
  funext x
  unfold timeDerivative
  congr 1
  rw [derivWithin_congr_set (t := Ico s T) (by
    filter_upwards [gt_mem_nhds ht.2] with u hu
    exact propext ⟨fun h => ⟨h.1, hu⟩, fun h => ⟨h.1, h.2.le⟩⟩)]
  exact derivWithin_congr (fun u hu => by rw [hw hu]) (by rw [hw ht])

lemma admissible_limit {a : ℝ} (ha : a ∈ Ico s T)
    (hj : CompactJets G Q (Ico a T) v) (he : EqOn w v (Ico s T))
    (hc : ∀ x, ContinuousOn (fun t => jet G.conn x t (w t) x) (Icc s T)) :
    admissible G Q T (w T) := by
  intro x
  obtain ⟨L, hL, hsub, hmem⟩ := hj x {x} isCompact_singleton
    (singleton_subset_iff.mpr ⟨mem_extChartAt_source x, E.covers x⟩)
  apply hsub
  have hcl : IsClosed (Icc s T ∩ (fun t => jet G.conn x t (w t) x) ⁻¹' L) :=
    (hc x).preimage_isClosed_of_isClosed isClosed_Icc hL.isClosed
  have hi : Ico a T ⊆ Icc s T ∩ (fun t => jet G.conn x t (w t) x) ⁻¹' L := by
    intro t ht
    refine ⟨⟨ha.1.trans ht.1, ht.2.le⟩, ?_⟩
    change jet G.conn x t (w t) x ∈ L
    rw [he (show t ∈ Ico s T from ⟨ha.1.trans ht.1, ht.2⟩)]
    exact hmem t ht x rfl
  exact (closure_minimal hi hcl (show T ∈ closure (Ico a T) by
    rw [closure_Ico ha.2.ne]
    exact ⟨ha.2.le, le_rfl⟩)).2

/-- Once the endpoint jet is admissible, the time derivative and both terms
of the evolution are continuous up to the endpoint in each fixed frame. -/
theorem solution_of_extension (hst : s < T) (hQ : QuasilinearSystem G Q)
    (hf : SliceHypotheses G Q α F)
    (hv : SmoothSolution G Q F (Ico s T) v)
    (he : EqOn w v (Ico s T)) (hw : SmoothPath (Icc s T) w)
    (had : admissible G Q T (w T)) :
    SmoothSolution G Q F (Icc s T) w := by
  have ha : ∀ t ∈ Icc s T, admissible G Q t (w t) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | h
    · exact had
    · rw [he (show t ∈ Ico s T from ⟨ht.1,h⟩)]
      exact (hv.2 t ⟨ht.1,h⟩).1
  have hq := quasi_time_continuous G Q hst hQ w hw ha
  obtain ⟨_, _, J, hJ, _, _, hc⟩ := hf
  have hF : SmoothPath (Icc s T) (fun t => F t (w t)) := by
    rw [show (fun t => F t (w t)) = liftTower J 0 w [] from funext fun t => (hJ t (w t)).symm]
    exact (hc s T hst w hw ha 0 [] (by simp)).1
  refine ⟨hw, fun t ht => ⟨ha t ht, ?_⟩⟩
  funext x
  apply (E.coord x x).injective
  have hd : ContinuousOn (fun u => E.coord x x (timeDerivative (Icc s T) w u x)) (Icc s T) := by
    simp only [timeDerivative, LinearEquiv.apply_symm_apply]
    exact (fixed_point_smooth hw x).continuousOn_derivWithin (uniqueDiffOn_Icc hst) (by simp)
  have hr : ContinuousOn (fun u => E.coord x x (evolution G Q F w u x)) (Icc s T) := by
    simp only [evolution, map_add]
    exact (hq x).add (fixed_point_smooth hF x).continuousOn
  refine EqOn.of_subset_closure ?_ hd hr Ico_subset_Icc_self
    (by rw [closure_Ico hst.ne]) ht
  intro u hu
  dsimp only
  rw [time_eq_before he hu, (hv.2 u hu).2]
  simp only [evolution, he hu]

/-- The slice estimate uses the tower bounds through time order `n`.
The equation then gives order `n + 1` on the same terminal interval. -/
lemma mixed_time_bounds {a : ℝ} (hst : s < T) (ha : a ∈ Ico s T)
    (hQ : QuasilinearSystem G Q)
    (hf : SliceHypotheses G Q α F) (hv : SmoothSolution G Q F (Ico s T) v)
    (hj : CompactJets G Q (Ico a T) v) (hb : SpatialBounds (Ico a T) v) :
    ∀ j : ℕ, SpatialBounds (Ico a T) ((timeDerivative (Ico s T))^[j] v) := by
  have had := fun t ht => (hv.2 t ht).1
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact hb
    | succ n =>
      have hprev := fun i (hi : i ≤ n) => ih i (Nat.lt_succ_of_le hi)
      obtain ⟨hs, hb'⟩ := slice_time_bounds hst ha hQ hf hv.1 had hj n hprev
      exact local_time_step G Q hst ha hQ v hv.1 had hj n hprev
        (fun t => F t (v t)) hs hb' (fun t ht => (hv.2 t ht).2)

/-- The one-sided endpoint of C06.05. All spatial derivatives converge
to those of the same smooth solution at the final time. -/
theorem endpoint : endpointResult := by
  rintro M K inst E G Q α F hQ hf s T hst v hv ⟨a, ha, hj, hb⟩
  have hall := mixed_time_bounds hst ha hQ hf hv hj hb
  obtain ⟨w, he, hw, hl⟩ := extend_mixed_bounds G hst ha v hv.1 hall
  have had := admissible_limit ha hj he (jet_time_continuous G Q hst hQ w hw)
  exact ⟨w, he, solution_of_extension hst hQ hf hv he hw had, hl⟩

end IndexGeometry.GEO12.Parabolic.C06_05
