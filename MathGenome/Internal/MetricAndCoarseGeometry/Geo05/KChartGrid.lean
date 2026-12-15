import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChartGrid

/-! Subdivision data and well-defined geodesic midpoints for endpoint charts. -/

set_option autoImplicit false

open Set unitInterval
open scoped ENNReal

namespace Geo05

universe u
variable {X : Type u} [MetricSpace X]

@[inherit_doc ChartGridSpec.IsSegmentMidpoint]
abbrev IsSegmentMidpoint (a b m : X) : Prop := ChartGridSpec.IsSegmentMidpoint a b m

@[inherit_doc ChartGridSpec.Grid]
abbrev KChartGrid (o : X) (δ : ℝ) (n : ℕ) := ChartGridSpec.Grid o δ n

variable {o : X} {δ : ℝ} {n : ℕ}

namespace KChartGrid

@[inherit_doc ChartGridSpec.right]
abbrev right (i : Fin n) (hi : i.val + 1 < n) : Fin (n + 1) :=
  ChartGridSpec.right i hi

@[inherit_doc ChartGridSpec.halfway]
noncomputable abbrev halfway : I := ChartGridSpec.halfway

@[inherit_doc ChartGridSpec.Grid.Perturbation]
abbrev Perturbation (G : KChartGrid o δ n) (p : Fin (n + 1) → X) : Prop :=
  ChartGridSpec.Grid.Perturbation G p

@[inherit_doc ChartGridSpec.Grid.MidpointEquations]
abbrev MidpointEquations (G : KChartGrid o δ n) (y : X) (p : Fin (n + 1) → X) : Prop :=
  ChartGridSpec.Grid.MidpointEquations G y p

end KChartGrid

private def reverseSegment {a b : X} (s : GeodesicSegment a b) : GeodesicSegment b a :=
  ⟨s.val.symm, fun t r => by
    change dist (s.val (σ t)) (s.val (σ r)) = dist t r * dist b a
    rw [s.property, dist_comm b a]
    congr 1
    change |(1 - (t : ℝ)) - (1 - (r : ℝ))| = |(t : ℝ) - (r : ℝ)|
    rw [show (1 - (t : ℝ)) - (1 - (r : ℝ)) = (r : ℝ) - (t : ℝ) by ring, abs_sub_comm]⟩

private theorem segmentSubsingleton (h : CAT 0 X) (a b : X) :
    Subsingleton (GeodesicSegment a b) := by
  constructor
  intro p q
  let T : GeodesicTriangle X :=
    { v := ![a, b, a]
      side := fun i => by
        refine Fin.cases ?_ ?_ i
        · exact p
        · intro j
          refine Fin.cases ?_ ?_ j
          · exact reverseSegment q
          · intro k
            refine Fin.cases ?_ (fun l => l.elim0) k
            exact ⟨Path.refl a, fun s t => by
              change dist a a = dist s t * dist a a
              rw [dist_self, mul_zero]⟩ }
  have hperimeter : ENNReal.ofReal T.perimeter < 2 * KModels.D 0 := by
    change ENNReal.ofReal T.perimeter < 2 * Specs.Geo05.KModels.DValue 0
    simp [Specs.Geo05.KModels.DValue]
  apply Subtype.ext
  apply Path.ext
  funext t
  have hcmp := h.2 T hperimeter 0 1 t (σ t)
  change dist (p.val t) (q.val (σ (σ t))) ≤
    modelSideDistance 0 T.v 0 (0 + 1) t (σ t) at hcmp
  rw [unitInterval.symm_symm, modelSideDistance_next] at hcmp
  change dist (p.val t) (q.val t) ≤
    KModels.sidePointDistance 0 (dist b a) (dist b a) (dist a a)
      (1 - (t : ℝ)) (1 - (t : ℝ)) at hcmp
  have hzero : KModels.sidePointDistance 0 (dist b a) (dist b a) (dist a a)
      (1 - (t : ℝ)) (1 - (t : ℝ)) = 0 := by
    by_cases hab : dist b a = 0 <;>
      simp [KModels.sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, hab, pow_two]
  rw [hzero] at hcmp
  exact dist_eq_zero.mp (le_antisymm hcmp dist_nonneg)

private def forgetSegment {C : Set X} {a b : C} (s : GeodesicSegment a b) :
    GeodesicSegment (a : X) (b : X) :=
  ⟨⟨⟨fun t => (s.val t : X), continuous_subtype_val.comp s.val.continuous⟩,
      congrArg Subtype.val s.val.source, congrArg Subtype.val s.val.target⟩,
    s.property⟩

private def restrictSegment {C : Set X} (hC : GeodesicConvex C) {a b : C}
    (s : GeodesicSegment (a : X) (b : X)) : GeodesicSegment a b :=
  ⟨⟨⟨fun t => ⟨s.val t, hC a.property b.property s t⟩,
      s.val.continuous.subtype_mk _⟩,
      Subtype.ext s.val.source, Subtype.ext s.val.target⟩,
    s.property⟩

/-- A convex CAT(0) subset with the ambient metric gives a unique ambient
segment between each pair of its points. -/
theorem uniqueSegmentInRegion {C : Set X} {a b : X} (hC : GeodesicConvex C)
    (hcat : CAT 0 C) (ha : a ∈ C) (hb : b ∈ C) :
    Nonempty (Unique (GeodesicSegment a b)) := by
  let aC : C := ⟨a, ha⟩
  let bC : C := ⟨b, hb⟩
  have hdist : ENNReal.ofReal (dist aC bC) < KModels.D 0 := by
    change ENNReal.ofReal (dist aC bC) < Specs.Geo05.KModels.DValue 0
    simp [Specs.Geo05.KModels.DValue]
  obtain ⟨s⟩ := hcat.1 aC bC hdist
  let hsub := segmentSubsingleton hcat aC bC
  refine ⟨{ default := forgetSegment s, uniq := fun q => ?_ }⟩
  have hq : restrictSegment hC (a := aC) (b := bC) q = s := hsub.elim _ _
  apply Subtype.ext
  apply Path.ext
  funext t
  exact congrArg (fun r : GeodesicSegment aC bC => (r.val t : X)) hq

namespace KChartGrid

/-- Both perturbed neighbors of any interior vertex have a unique ambient join. -/
theorem perturbedNeighborsJoin (G : KChartGrid o δ n) {p : Fin (n + 1) → X}
    (hp : G.Perturbation p) (i : Fin n) (hi : i.val + 1 < n) :
    Nonempty (Unique (GeodesicSegment (p i.castSucc) (p (right i hi)))) := by
  obtain ⟨C, hball, hconv, hcat⟩ := G.region i.succ
  apply uniqueSegmentInRegion hconv hcat
  · apply hball
    show dist (p i.castSucc) (G.vertices i.succ) < 6 * δ
    have h := dist_triangle (p i.castSucc) (G.vertices i.castSucc) (G.vertices i.succ)
    linarith [hp.2 i.castSucc, G.edge_lt i, G.radius_pos]
  · apply hball
    show dist (p (right i hi)) (G.vertices i.succ) < 6 * δ
    let j : Fin n := ⟨i.val + 1, hi⟩
    have hj : j.castSucc = i.succ := rfl
    have hj' : j.succ = right i hi := rfl
    have he := G.edge_lt j
    rw [hj, hj', dist_comm] at he
    have h := dist_triangle (p (right i hi)) (G.vertices (right i hi)) (G.vertices i.succ)
    linarith [hp.2 (right i hi), G.radius_pos]

/-- The midpoint update at an interior coordinate is well-defined. -/
theorem perturbedNeighborsMidpoint (G : KChartGrid o δ n) {p : Fin (n + 1) → X}
    (hp : G.Perturbation p) (i : Fin n) (hi : i.val + 1 < n) :
    ∃! m : X, IsSegmentMidpoint (p i.castSucc) (p (right i hi)) m := by
  obtain ⟨hjoin⟩ := G.perturbedNeighborsJoin hp i hi
  refine ⟨hjoin.default.val halfway, ⟨hjoin.default, rfl⟩, ?_⟩
  rintro m ⟨s, rfl⟩
  rw [hjoin.uniq s]

end KChartGrid

end Geo05
