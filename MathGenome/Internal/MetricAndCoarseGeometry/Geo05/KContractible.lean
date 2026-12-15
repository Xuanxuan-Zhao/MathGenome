import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KConvexity
import Mathlib.Topology.Homotopy.Contractible

/-! Contraction to a chosen center in a CAT(0) metric space. -/

set_option autoImplicit false

open unitInterval

namespace Geo05.KContractible

universe u

variable {X : Type u} [MetricSpace X]

/-- The normalized segments from points of the space to a chosen center
assemble into a continuous contraction fixing that center. -/
theorem geodesicContraction (h : CAT 0 X) (o : X) :
    ∃ H : X × I → X, Continuous H ∧
      (∀ (x : X) (p : GeodesicSegment x o) (t : I), H (x, t) = p.val t) ∧
      (∀ x : X, H (x, 0) = x) ∧
      (∀ x : X, H (x, 1) = o) ∧
      (∀ t : I, H (o, t) = o) := by
  let segment (x : X) : GeodesicSegment x o :=
    Classical.choice (KConvexity.uniquelyGeodesic h x o).1
  refine ⟨fun z => (segment z.1).val z.2, ?_, ?_, ?_, ?_, ?_⟩
  · apply Metric.continuous_iff.mpr
    rintro ⟨x, t⟩ ε hε
    let δ := ε / (1 + dist x o)
    have hdenom : 0 < 1 + dist x o :=
      add_pos_of_pos_of_nonneg one_pos dist_nonneg
    refine ⟨δ, div_pos hε hdenom, ?_⟩
    rintro ⟨y, s⟩ hclose
    rw [Prod.dist_eq, max_lt_iff] at hclose
    have hspace : dist ((segment y).val s) ((segment x).val s) ≤ dist y x := by
      have hbound := KConvexity.distAlongSegments h (segment y) (segment x) s
      simp only [dist_self, mul_zero, add_zero] at hbound
      exact hbound.trans (mul_le_of_le_one_left dist_nonneg (sub_le_self _ s.property.1))
    calc
      dist ((segment y).val s) ((segment x).val t)
          ≤ dist ((segment y).val s) ((segment x).val s) +
              dist ((segment x).val s) ((segment x).val t) := dist_triangle _ _ _
      _ ≤ dist y x + dist s t * dist x o := by
        rw [(segment x).property s t]
        exact add_le_add hspace le_rfl
      _ < δ + δ * dist x o :=
        add_lt_add_of_lt_of_le hclose.1 (mul_le_mul_of_nonneg_right hclose.2.le dist_nonneg)
      _ = δ * (1 + dist x o) := by ring
      _ = ε := div_mul_cancel₀ ε hdenom.ne'
  · intro x p t
    change (segment x).val t = p.val t
    rw [(KConvexity.uniquelyGeodesic h x o).2.allEq (segment x) p]
  · intro x
    exact (segment x).val.source
  · intro x
    exact (segment x).val.target
  · intro t
    have hdist := (segment o).property t 0
    rw [(segment o).val.source, dist_self, mul_zero] at hdist
    exact dist_eq_zero.mp hdist

/-- A nonempty CAT(0) metric space is contractible. -/
theorem contractibleSpace [Nonempty X] (h : CAT 0 X) : ContractibleSpace X := by
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨H, hH, _, hzero, hone, _⟩ := geodesicContraction h o
  apply (contractible_iff_id_nullhomotopic X).mpr
  refine ⟨o, ⟨{
    toFun := fun z => H z.swap
    continuous_toFun := hH.comp continuous_swap
    map_zero_left := hzero
    map_one_left := hone }⟩⟩

/-- The empty case satisfies upper comparison vacuously and is excluded
from contractibility by the requirement of a contraction point. -/
theorem emptyBoundary (X : Type u) [MetricSpace X] [IsEmpty X] :
    CAT 0 X ∧ ¬ ContractibleSpace X := by
  refine ⟨⟨fun x _ _ => isEmptyElim x, fun T _ => isEmptyElim (T.v 0)⟩, ?_⟩
  intro h
  obtain ⟨o, _⟩ := (contractible_iff_id_nullhomotopic X).mp h
  exact isEmptyElim o

end Geo05.KContractible
