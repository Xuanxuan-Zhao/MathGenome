import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.Topology.KrullDimension

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

/-- The dimension of a scheme at a point is the infimum of the dimensions of its
open neighborhoods, each with its subspace topology. -/
noncomputable def dimensionAt (X : Scheme.{u}) (x : X) : WithBot ℕ∞ :=
  ⨅ U : {U : X.Opens // x ∈ U}, topologicalKrullDim ↥U.val

/-- The dimension at `x` of the scheme-theoretic fiber over `f x`. -/
noncomputable def Hom.fiberDimensionAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    WithBot ℕ∞ :=
  (f.fiber (f x)).dimensionAt (f.asFiber x)

/-- The underlying space of a scheme has dimension `⊥` exactly when it is empty. -/
theorem topologicalKrullDim_eq_bot_iff (X : Scheme.{u}) :
    topologicalKrullDim X = ⊥ ↔ IsEmpty X := by
  change Order.krullDim (TopologicalSpace.IrreducibleCloseds X) = ⊥ ↔ IsEmpty X
  rw [Order.krullDim_eq_bot_iff]
  constructor
  · intro h
    exact ⟨fun x => h.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  · intro h
    refine ⟨fun Z => ?_⟩
    obtain ⟨x, _⟩ := Z.isIrreducible.nonempty
    exact h.false x

end AlgebraicGeometry.Scheme
