import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.UltraData
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.UltraFilter

open Filter
open scoped Topology

namespace Geo05

universe u

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}

/-- The two admissibility bounds give a single bound on all coordinate distances. -/
theorem boundedCoordinateDistances (x y : AdmissibleSequence X o) :
    BoundedRealSequence (fun i => dist (x.val i) (y.val i)) := by
  obtain ⟨Bx, hx⟩ := x.property
  obtain ⟨By, hy⟩ := y.property
  refine ⟨Bx + By, fun i => ?_⟩
  rw [abs_of_nonneg dist_nonneg]
  exact (dist_triangle_right _ _ (o i)).trans (add_le_add (hx i) (hy i))

/-- The real ultralimit defining the pseudodistance is the limit of the coordinate distances. -/
theorem tendstoUltraDist (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o) :
    Tendsto (fun i => dist (x.val i) (y.val i)) ω.toFilter (𝓝 (ultraDist ω x y)) :=
  tendstoRealUltraLimit ω (boundedCoordinateDistances x y)

theorem ultraDistNonneg (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o) :
    0 ≤ ultraDist ω x y :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (tendstoUltraDist ω x y) (fun _ => dist_nonneg)

theorem ultraDistSelf (ω : Ultrafilter ℕ) (x : AdmissibleSequence X o) :
    ultraDist ω x x = 0 :=
  realUltraLimitEqOfTendsto ω (by simpa only [dist_self] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) ω.toFilter (𝓝 0)))

theorem ultraDistComm (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o) :
    ultraDist ω x y = ultraDist ω y x := by
  unfold ultraDist
  congr 1
  funext i
  exact dist_comm _ _

theorem ultraDistTriangle (ω : Ultrafilter ℕ) (x y z : AdmissibleSequence X o) :
    ultraDist ω x z ≤ ultraDist ω x y + ultraDist ω y z :=
  le_of_tendsto_of_tendsto' (tendstoUltraDist ω x z)
    ((tendstoUltraDist ω x y).add (tendstoUltraDist ω y z))
    (fun i => dist_triangle (x.val i) (y.val i) (z.val i))

/-- The pseudometric of admissible sequences for the chosen ultrafilter. -/
@[instance_reducible]
noncomputable def ultraPseudoMetricSpace (ω : Ultrafilter ℕ) :
    PseudoMetricSpace (AdmissibleSequence X o) where
  dist := ultraDist ω
  dist_self := ultraDistSelf ω
  dist_comm := ultraDistComm ω
  dist_triangle := ultraDistTriangle ω

@[simp]
theorem ultraPseudoMetricSpace_dist (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o) :
    @dist _ (ultraPseudoMetricSpace (X := X) (o := o) ω).toDist x y = ultraDist ω x y :=
  rfl

theorem existsUltraPseudoMetricSpace (ω : Ultrafilter ℕ) :
    ∃ m : PseudoMetricSpace (AdmissibleSequence X o),
      ∀ x y, @dist _ m.toDist x y = ultraDist ω x y :=
  ⟨ultraPseudoMetricSpace ω, ultraPseudoMetricSpace_dist ω⟩

end Geo05
