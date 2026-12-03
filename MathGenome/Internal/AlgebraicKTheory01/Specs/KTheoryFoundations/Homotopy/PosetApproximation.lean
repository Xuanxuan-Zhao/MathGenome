import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling

noncomputable section

open CategoryTheory Opposite Convexity
open scoped Simplicial

universe u

namespace KTheoryFoundations.PosetApproximationSpec

open TopologyModelSpec

abbrev Barycentric (n : SimplexCategory) := StdSimplex ℝ (Fin (n.len + 1))

/-- The closed simplex chart of the actual geometric realization. -/
abbrev chart {X : SSet.{u}} {n : SimplexCategory} (x : X.obj (op n)) (t : Barycentric n) :
    realization.obj X :=
  simplexMap x (ULift.up t)

/-- The finite nonempty chains of the partial order. -/
def orderComplex (P : Type u) [PartialOrder P] : P202.Cellular.AbstractSimplicialComplex P where
  simplices := {s | s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x}
  nonempty _ h := h.1
  face hs hsub ht := ⟨ht, fun x hx y hy => hs.2 x (hsub hx) y (hsub hy)⟩

def orderComplexType := type_of% (@orderComplex)

private def singularCoordinates (P : Type u) [PartialOrder P] :
    nerve P ⟶ TopCat.toSSet.obj (TopCat.of (StdSimplex ℝ P)) where
  app n := ↾fun x => (TopCat.toSSetObjEquiv (TopCat.of (StdSimplex ℝ P)) n).symm
    ⟨StdSimplex.map x.obj, StdSimplex.continuous_map ℝ x.obj⟩
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    let Z := TopCat.of (StdSimplex ℝ P)
    let D (m : SimplexCategoryᵒᵖ) (x : (nerve P).obj m) :
        C(StdSimplex ℝ (Fin (m.unop.len + 1)), Z) :=
      ⟨StdSimplex.map x.obj, StdSimplex.continuous_map ℝ x.obj⟩
    change (Z.toSSetObjEquiv n).symm (D n ((nerve P).map f x)) =
      (TopCat.toSSet.obj Z).map f ((Z.toSSetObjEquiv m).symm (D m x))
    refine (congrArg (Z.toSSetObjEquiv n).symm ?_).trans
      (TopCat.toSSetObjEquiv_symm_naturality f.unop (D m x)).symm
    exact ContinuousMap.ext (fun t => StdSimplex.map_comp t f.unop.toOrderHom x.obj)

/-- Barycentric mass on the vertices, defined by adjunction from the
compatible pushforwards on standard simplices. -/
def coordinates (P : Type u) [PartialOrder P] :
    realization.obj (nerve P) → StdSimplex ℝ P :=
  ((sSetTopAdj.homEquiv _ _).symm (singularCoordinates P)).hom

def coordinatesType := type_of% (@coordinates)

def coordinates_chart : Prop :=
  ∀ {P : Type u} [PartialOrder P] {n : SimplexCategory} (x : (nerve P).obj (op n))
    (t : Barycentric n), coordinates P (chart x t) = t.map x.obj

def coordinates_injective : Prop :=
  ∀ (P : Type u) [PartialOrder P], Function.Injective (coordinates P)

def coordinates_support_chain : Prop :=
  ∀ {P : Type u} [PartialOrder P] (z : realization.obj (nerve P)),
    ∀ x ∈ (coordinates P z).weights.support, ∀ y ∈ (coordinates P z).weights.support,
      x ≤ y ∨ y ≤ x

def exists_orderComplexHomeomorph : Prop :=
  ∀ (P : Type u) [PartialOrder P],
    ∃ e : realization.obj (nerve P) ≃ₜ (orderComplex P).Realization,
      ∀ (n : SimplexCategory) (x : (nerve P).obj (op n)) (t : Barycentric n),
        (e (chart x t)).val = t.map x.obj

def exists_realizedBoundaryHomeomorph : Prop :=
  ∀ n : ℕ, Nonempty
    (P202.Topology.DiskBoundaryFilling.UnitSphere n ≃ₜ realization.obj (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex))

def sphere_simplicial_approximation : Prop :=
  ∀ (P : Type u) [PartialOrder P] (n : ℕ)
    (b : C(P202.Topology.DiskBoundaryFilling.UnitSphere (n + 2), realization.obj (nerve P))),
    ∃ (S : SSet.{u}) (e : P202.Topology.DiskBoundaryFilling.UnitSphere (n + 2) ≃ₜ realization.obj S)
      (a : S ⟶ nerve P), b.Homotopic ((realization.map a).hom.comp ⟨e, e.continuous⟩)

end KTheoryFoundations.PosetApproximationSpec
