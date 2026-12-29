import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_FLAT
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.IntegerFlatMetric

noncomputable section
open UniformSpace
open scoped ENNReal A056.IntegerFlatMetric

namespace A056.Flat

instance metricLaws : Fact IntegerFlatMetric.Spec.laws := ⟨IntegerFlatMetric.laws⟩
instance boundaryClosed : Fact PolyhedralOperations.Spec.boundary := ⟨PolyhedralOperations.boundary⟩
attribute [scoped instance] group uniform topology compatible

theorem conventions : Spec.conventions :=
  ⟨SimplexStokes.boundary, SimplexStokes.point, SimplexStokes.degenerate,
   PolyhedralOperations.points, PolyhedralOperations.refinement,
   polyhedral_outside, IntegerFlatMetric.metric⟩

variable {N : ℕ} {m : ℤ}

@[simp] theorem norm_embed (P : PolyhedralChain N m) : norm (embed P) = polyhedralFlat P := by
  apply Eq.trans (congrArg ENNReal.ofReal (Completion.norm_coe P))
  exact ENNReal.ofReal_toReal (IntegerFlatMetric.finite P).ne

@[simp] theorem boundary_embed (P : PolyhedralChain N m) :
    boundary (embed P) = embed (polyBoundary N m P) :=
  Completion.map_coe (IntegerFlatMetric.boundary_lipschitz (N := N) (m := m)).uniformContinuous P

theorem boundary_lipschitz : LipschitzWith 1 (boundary (N := N) (m := m)) :=
  (IntegerFlatMetric.boundary_lipschitz (N := N) (m := m)).completion_map

theorem boundary_add (A B : Chain N m) : boundary (A + B) = boundary A + boundary B :=
  map_add ((IntegerFlatMetric.boundary N m).completion
    IntegerFlatMetric.boundary_lipschitz.continuous) A B

theorem outside (h : m < 0 ∨ (N : ℤ) < m) : Subsingleton (Chain N m) := by
  have := polyhedral_outside h
  have hz (A : Chain N m) : A = embed (0 : PolyhedralChain N m) := by
    refine Completion.induction_on A (isClosed_eq continuous_id continuous_const) ?_
    intro P
    exact congrArg embed (Subsingleton.elim P 0)
  exact ⟨fun A B => (hz A).trans (hz B).symm⟩

theorem realization : Spec.realization :=
  ⟨metricLaws, boundaryClosed, fun _ _ =>
    ⟨fun P => ⟨norm_embed P, boundary_embed P⟩, boundary_lipschitz, boundary_add, outside⟩⟩

end A056.Flat

namespace A056.FlatData
abbrev Chain := @A056.Flat.Chain
abbrev embed := @A056.Flat.embed
abbrev norm := @A056.Flat.norm
abbrev mass := @A056.Flat.mass
abbrev inSet := @A056.Flat.inSet
abbrev polyBoundary := @A056.Flat.polyBoundary
abbrev boundary := @A056.Flat.boundary
abbrev normalMass := @A056.Flat.normalMass
end A056.FlatData
