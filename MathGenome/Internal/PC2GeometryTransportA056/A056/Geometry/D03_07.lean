import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D03_07
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.D03_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPrimitiveTriangle
import Mathlib.Analysis.Convex.Measure

open Set MeasureTheory
open scoped ENNReal
namespace A056.Geometry
open GLattice Planar

private lemma spanning_noncollinear {S : Set V}
    (h : affineDim (convexHull ℝ S) = 2) : ¬ Collinear ℝ S := by
  rw [affineDim, affineSpan_convexHull, direction_affineSpan] at h
  rw [collinear_iff_finrank_le_one, h]
  decide

private lemma pick_cell {C : Set (Set V)} {Q D : Set V}
    (t : IsTriangulation C Q) (v : complexVertices C = Q ∩ integerGrid)
    (hd : D ∈ cells C 2) : euclideanVolume 2 D = 1 / 2 := by
  have eq : D.extremePoints ℝ = D ∩ integerGrid := by
    ext x
    rw [← isExtreme_singleton]
    constructor
    · intro hx
      have vx : x ∈ complexVertices C :=
        t.1.2.2.1 _ hd.1 _ ⟨convex_singleton _, hx⟩ (singleton_nonempty x)
      rw [v] at vx
      exact ⟨hx.subset (mem_singleton _), vx.2⟩
    · intro hx
      have vx : x ∈ complexVertices C := v.symm ▸
        (show x ∈ Q ∩ integerGrid from ⟨cell_sub t hd.1 hx.1, hx.2⟩)
      exact (face t hd.1 vx (singleton_subset_iff.mpr hx.1)).2
  obtain ⟨a,b,c,_,_,_,e⟩ := ncard_eq_three.mp (triCard t hd.1 hd.2)
  have hull := closure_convexHull_extremePoints (compact_cell t hd.1) (cv t hd.1)
  rw [e, ((Set.finite_singleton c |>.insert b |>.insert a).isCompact_convexHull
    (𝕜 := ℝ)).isClosed.closure_eq] at hull
  have ai := affineIndependent_iff_not_collinear_set.mpr
    (spanning_noncollinear (hull.symm ▸ hd.2 : affineDim (convexHull ℝ ({a,b,c} : Set V)) = 2))
  have li := (affineIndependent_iff_linearIndependent_vsub ℝ _ 0).mp ai
  let f : Fin 2 → {i : Fin 3 // i ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
  have inj : Function.Injective f := fun _ _ h => Fin.succ_injective _ (congrArg Subtype.val h)
  have indep : LinearIndependent ℝ ![b-a,c-a] := by
    convert li.comp f inj using 1
    funext i
    fin_cases i <;> rfl
  have grid : ({a,b,c} : Set V) ⊆ integerGrid := by
    rw [← e, eq]
    exact inter_subset_right
  rw [← hull]
  apply primitive_triangle a b c (grid (by simp)) (grid (by simp)) (grid (by simp)) indep
  intro x gx hx
  rw [← e, eq]
  exact ⟨hull ▸ hx, gx⟩

private lemma pick_area {C : Set (Set V)} {Q : Set V}
    (t : IsTriangulation C Q) (v : complexVertices C = Q ∩ integerGrid)
    (hc : Convex ℝ Q) (hi : (interior Q).Nonempty) :
    euclideanVolume 2 Q = (complexFaceCount C 2 : ℝ≥0∞) * (1 / 2) := by
  classical
  let s := (cf t 2).toFinset
  have mem {D : Set V} : D ∈ s ↔ D ∈ cells C 2 := Set.Finite.mem_toFinset _
  have u : Q = ⋃ D ∈ s, D := by
    ext x
    rw [mem_iUnion₂]
    constructor
    · intro hx
      obtain ⟨D,hD,d,h⟩ := cover t hc hi hx
      exact ⟨D,mem.mpr ⟨hD,d⟩,h⟩
    · rintro ⟨D,hD,h⟩
      exact cell_sub t (mem.mp hD).1 h
  rw [u, measure_biUnion_finset₀]
  · rw [Finset.sum_congr (s₂ := s) (g := fun _ => (1 / 2 : ℝ≥0∞)) rfl
      (fun D h => pick_cell t v (mem.mp h)), Finset.sum_const, nsmul_eq_mul]
    have card : complexFaceCount C 2 = s.card := ncard_eq_toFinset_card _ (cf t 2)
    rw [card]
  · intro D hD G hG ne
    have d := mem.mp hD
    have g := mem.mp hG
    have c := (cv t d.1).inter (cv t g.1)
    change euclideanVolume 2 (D ∩ G) = 0
    apply measure_mono_null _ (c.addHaar_frontier (euclideanVolume 2))
    intro x hx
    exact ⟨subset_closure hx, fun h =>
      (cross_dim t d.1 g.1 d.2 g.2 ne hx).ne ((dim_full c).mp ⟨x,h⟩)⟩
  · exact fun D h => (closed_cell t (mem.mp h).1).measurableSet.nullMeasurableSet

theorem pick (Q : Set (E 2)) (hq : IsPolytope Q) (hi : (interior Q).Nonempty)
    (hg : Q.extremePoints ℝ ⊆ integerGrid) :
    (euclideanVolume 2 Q).toReal =
      ((interior Q ∩ integerGrid).ncard : ℝ) +
      ((frontier Q ∩ integerGrid).ncard : ℝ) / 2 - 1 := by
  let P := Q ∩ integerGrid
  have fp : P.Finite := by
    have h := lattice_finite_inter (LinearEquiv.refl ℝ (E 2)) hq.2
    rw [lattice_eq_image] at h
    exact h.subset (fun x hx => ⟨hx.1,x,hx.2,rfl⟩)
  have cl := hq.1.isClosed
  have hc := hq.1.convex
  have cp : IsCompact Q := Metric.isCompact_iff_isClosed_bounded.mpr ⟨cl,hq.2⟩
  have hull : convexHull ℝ P = Q := by
    refine Subset.antisymm (convexHull_min inter_subset_left hc) ?_
    have sub : Q.extremePoints ℝ ⊆ P := fun x h => ⟨h.1,hg h⟩
    have e := closure_convexHull_extremePoints cp hc
    rw [((fp.subset sub).isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at e
    exact e.symm.subset.trans (convexHull_mono sub)
  have nc := spanning_noncollinear (S := P) (by rw [hull]; exact (dim_full hc).mp hi)
  obtain ⟨⟨C,t,v⟩,counts⟩ := planarTriangulations fp nc
  have count : complexFaceCount C 2 + (P ∩ frontier (convexHull ℝ P)).ncard + 2 =
      2 * P.ncard := (counts C t v).2.1
  rw [hull] at t count
  have fb : frontier Q ⊆ Q := cl.frontier_subset
  have be : P ∩ frontier Q = frontier Q ∩ integerGrid :=
    Set.ext fun x => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨fb h.1,h.2⟩,h.1⟩⟩
  have split : P.ncard = (interior Q ∩ integerGrid).ncard +
      (frontier Q ∩ integerGrid).ncard := by
    have u : P = (interior Q ∩ integerGrid) ∪ (frontier Q ∩ integerGrid) := by
      rw [← union_inter_distrib_right, ← closure_eq_interior_union_frontier, cl.closure_eq]
    rw [u]
    refine ncard_union_eq ?_ ?_ ?_
    · exact disjoint_left.mpr fun _ a b => b.1.2 a.1
    · exact fp.subset (fun _ h => ⟨interior_subset h.1,h.2⟩)
    · exact fp.subset (fun _ h => ⟨fb h.1,h.2⟩)
  rw [be, split] at count
  have r : (complexFaceCount C 2 : ℝ) + (frontier Q ∩ integerGrid).ncard + 2 =
      2 * ((interior Q ∩ integerGrid).ncard + ((frontier Q ∩ integerGrid).ncard : ℝ)) := by
    exact_mod_cast count
  rw [pick_area t v hc hi, ENNReal.toReal_mul, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  linarith

end A056.Geometry
