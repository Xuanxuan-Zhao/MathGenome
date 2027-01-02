import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_08
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.LiYauInteriorRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.LiYauEndpointComparison

open Set
namespace IndexGeometry.GEO12

/-- Local boundedness gives smoothness inside each interval of good times.
Endpoint comparison then propagates slice bounds across these intervals,
so the Baire argument covers all positive times. -/
theorem LiYau.positiveTimeRegularity {M : Manifold} (g : RiemannianMetric M)
    (hM : Closed M) (hn : 1 ≤ M.dim) (hconn : ConnectedSpace M)
    (hric : ∀ x v, 0 ≤ Geometry.ricci g x v v)
    {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x) :
    ∀ t, 0 < t → ∀ x, LiYau.Endpoint.JointAt u t x := by
  let : CompactSpace M := hM.1
  have smooth (t : ℝ) (ht : 0 < t) (hg : t ∈ LiYau.Interior.good u) :
      ∀ x, LiYau.Endpoint.JointAt u t x := by
    obtain ⟨n, hn'⟩ := mem_iUnion.mp hg
    apply LiYau.interiorRegularity M g hM hn hconn hric u hu hp t ht
    exact ⟨n, interior_mono (fun r (hr : r ∈ LiYau.Interior.level u n) x =>
      (le_abs_self (u r x)).trans (hr x)) hn'⟩
  have cover : Ioi (0 : ℝ) ⊆ LiYau.Interior.good u := by
    refine LiYau.Interior.cover isOpen_Ioi ?_ ?_ ?_
    · intro t ht
      obtain ⟨n, h⟩ := mem_iUnion.mp (LiYau.Interior.good_fixed (hu t ht).1 t)
      exact ⟨n, fun x => (interior_subset h) x⟩
    · intro n
      have he : (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' LiYau.Interior.level u n =
          ⋂ x : M, {t : Ioi (0 : ℝ) | |u t.val x| ≤ (n : ℝ)} := by
        ext
        simp [LiYau.Interior.level]
      rw [he]
      refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
      exact continuous_iff_continuousAt.mpr fun t =>
        (((hu t.val t.property).2 x).continuousAt.comp continuousAt_subtype_val).abs
    · intro n a b hI hab ha hg
      have ha' : 0 < a := hI (left_mem_Icc.mpr hab.le)
      have hb := LiYau.endpointComparison M g hM hn hconn hric u hu hp n a b ha' hab
        (fun x => (le_abs_self (u a x)).trans (ha x))
        (fun r hr => smooth r (ha'.trans hr.1) (hg hr))
      intro x
      rw [abs_of_pos (hp b (ha'.trans hab) x)]
      exact hb x
  exact fun t ht => smooth t ht (cover ht)

/-- GEO-12 C03.08. Both bounds hold without prescribing a value at time zero. -/
theorem liYau : Specs.IndexGeometry.GEO12.liYau := by
  intro M g hM hn hconn hric u hu hp
  have hj := LiYau.positiveTimeRegularity g hM hn hconn hric hu hp
  have bounds (B : ℝ) := LiYau.Endpoint.smoothEstimates (B := B) g hM hn hric hu hp
    (fun r hr => hj r hr.1)
  constructor
  · intro t ht x
    exact (bounds (t + 1)).1 t ⟨ht, lt_add_one t⟩ x
  · intro s t hs hst x y
    exact (bounds (t + 1)).2 s t hs hst (lt_add_one t) x y

end IndexGeometry.GEO12
