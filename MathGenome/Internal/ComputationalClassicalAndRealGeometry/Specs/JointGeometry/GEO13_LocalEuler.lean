import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.UnitInterval

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v

namespace JointGeometry.LocalEuler.Specs

open Homology.Specs

abbrev F := ZMod 2

/-- The pointed relative pair consisting of a space and the complement of the point. -/
def puncturedPair (X : Type v) [TopologicalSpace X] (a : X) : Pair.{v} :=
  ⟨TopCat.of X, {x | x ≠ a}⟩

/-- The subspace inclusion on punctured pairs. -/
def neighborhoodInclusion {X : Type v} [TopologicalSpace X] {a : X}
    (U : Set X) (ha : a ∈ U) :
    puncturedPair U ⟨a, ha⟩ ⟶ puncturedPair X a :=
  ⟨TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩,
    fun _ hx he => hx (Subtype.ext he)⟩

abbrev LocalFinite {X : Type v} [TopologicalSpace X] (a : X) : Prop :=
  FiniteType F (fun n : ℕ => HR F (puncturedPair X a) (n : ℤ))

/-- Positive heights in the closed unit interval. -/
abbrev PositiveHeight := {t : unitInterval // t ≠ 0}

/-- The cone has one vertex and one point for each link point at each positive height. -/
def ClosedCone (L : Type v) := Option (L × PositiveHeight)

/-- The quotient map collapses the zero-height slice and adjoins the vertex even
when the cylinder is empty. -/
def coneQuotient (L : Type v) : PUnit.{v+1} ⊕ (L × unitInterval) → ClosedCone L
  | .inl _ => none
  | .inr (x, t) => if h : t = 0 then none else some (x, ⟨t, h⟩)

instance {L : Type v} [TopologicalSpace L] : TopologicalSpace (ClosedCone L) :=
  TopologicalSpace.coinduced (coneQuotient L) inferInstance

def vertex (L : Type v) : ClosedCone L := none

namespace Expected

def neighborhood_isIso : Prop :=
  ∀ (X : Type v) [TopologicalSpace X] (a : X) (_ : IsClosed ({a} : Set X))
    (U : Set X) (ha : a ∈ interior U) (n : ℤ),
    IsIso ((relativeHomologyFunctor F n).map (neighborhoodInclusion U (interior_subset ha)))

def germHomologyIso : Prop :=
  ∀ (X Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (a : X) (b : Y)
    (_ : IsClosed ({a} : Set X)) (_ : IsClosed ({b} : Set Y))
    (U : Set X) (V : Set Y) (ha : a ∈ interior U) (hb : b ∈ interior V)
    (e : U ≃ₜ V) (_ : e ⟨a, interior_subset ha⟩ = ⟨b, interior_subset hb⟩) (n : ℤ),
    Nonempty (HR F (puncturedPair X a) n ≅ HR F (puncturedPair Y b) n)

def germEuler : Prop :=
  ∀ (X Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (a : X) (b : Y)
    (_ : IsClosed ({a} : Set X)) (_ : IsClosed ({b} : Set Y))
    (U : Set X) (V : Set Y) (ha : a ∈ interior U) (hb : b ∈ interior V)
    (e : U ≃ₜ V) (_ : e ⟨a, interior_subset ha⟩ = ⟨b, interior_subset hb⟩)
    (hX : LocalFinite a),
    ∃ hY : LocalFinite b,
      relativeEuler F (puncturedPair X a) hX = relativeEuler F (puncturedPair Y b) hY

def coneEuler : Prop :=
  ∀ (X L : Type v) [TopologicalSpace X] [TopologicalSpace L] [CompactSpace L]
    (a : X) (_ : IsClosed ({a} : Set X)) (U : Set X) (ha : a ∈ interior U)
    (e : U ≃ₜ ClosedCone L) (_ : e ⟨a, interior_subset ha⟩ = vertex L)
    (hL : FiniteType F (fun n : ℕ => H F (TopCat.of L) (n : ℤ))),
    ∃ hX : LocalFinite a,
      relativeEuler F (puncturedPair X a) hX = 1 - ordinaryEuler F (TopCat.of L) hL

def emptyEuler : Prop :=
  ∀ (L : Type v) [TopologicalSpace L] [IsEmpty L],
    ∃ hL : FiniteType F (fun n : ℕ => H F (TopCat.of L) (n : ℤ)),
      ordinaryEuler F (TopCat.of L) hL = 0

def isolatedBetti : Prop :=
  ∀ (X : Type v) [TopologicalSpace X] (a : X)
    (_ : IsClosed ({a} : Set X)) (_ : IsOpen ({a} : Set X)),
    (Nonempty (HR F (puncturedPair X a) 0 ≅ ModuleCat.of F (ULift.{v} F))) ∧
      ∀ n : ℤ, n ≠ 0 → IsZero (HR F (puncturedPair X a) n)

end Expected

end JointGeometry.LocalEuler.Specs
