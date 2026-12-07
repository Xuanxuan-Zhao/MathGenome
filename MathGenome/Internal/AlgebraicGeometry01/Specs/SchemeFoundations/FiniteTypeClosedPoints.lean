import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteTypeMorphisms
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Closed points and open subschemes in GEO-01-01, Theorem 7.2 (CMP02). -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Specs.SchemeFoundations.FiniteTypeClosedPoints

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

def chartScalarMapType :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}},
    (X ⟶ Spec (CommRingCat.of k)) → ∀ U : X.Opens, CommRingCat.of k ⟶ Γ(X, U)

def residueScalarMapType :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}},
    (X ⟶ Spec (CommRingCat.of k)) → ∀ x : X, CommRingCat.of k ⟶ X.residueField x

def restrictOpenToClosedPointsType :=
  ∀ (X : Scheme.{u}), X.Opens → Opens (closedPoints X)

/-- The base field acts on the sections of a chart by pulling back base sections. -/
noncomputable def chartScalarMap (f : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    CommRingCat.of k ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U (by simp)

/-- The structural map into the residue field, using the canonical residue field of Spec k. -/
noncomputable def residueScalarMap (f : X ⟶ Spec (CommRingCat.of k)) (x : X) :
    CommRingCat.of k ⟶ X.residueField x :=
  (Scheme.Spec.residueFieldIsoOfField (f x)).inv ≫ f.residueFieldMap x

/-- Intersection with the closed-point subspace, in its subspace topology. -/
def restrictOpenToClosedPoints (X : Scheme.{u}) (U : X.Opens) : Opens (closedPoints X) :=
  Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ U

def chart_scalar_finite_type : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
    LocallyOfFiniteType f → ∀ (U : X.Opens), IsAffineOpen U → (chartScalarMap f U).hom.FiniteType

def chart_evaluation_is_quotient : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    (U : X.Opens) (hU : IsAffineOpen U) (x : U),
    chartScalarMap f U ≫ X.evaluation U x x.2 = residueScalarMap f x ∧
    RingHom.ker (X.evaluation U x x.2).hom = (hU.primeIdealOf x).asIdeal ∧
    (Function.Surjective (X.evaluation U x x.2) ↔ IsClosed ({x} : Set U))

def closed_iff_residue_scalar_bijective : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)),
    LocallyOfFiniteType f → ∀ (x : X),
      IsClosed ({x} : Set X) ↔ Function.Bijective (residueScalarMap f x)

def closed_iff_closed_in_affine_open : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)),
    LocallyOfFiniteType f → ∀ (x : X),
      IsClosed ({x} : Set X) ↔
        ∃ (U : X.Opens) (_ : IsAffineOpen U) (hx : x ∈ U),
          IsClosed ({⟨x, hx⟩} : Set U)

def locally_closed_meets_closed_points : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
    LocallyOfFiniteType f → ∀ (S : Set X),
      IsLocallyClosed S → S.Nonempty → (S ∩ closedPoints X).Nonempty

def closure_locally_closed_points : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
    LocallyOfFiniteType f → ∀ (S : Set X),
      IsLocallyClosed S → closure (S ∩ closedPoints X) = closure S

def closed_points_opens_order_iso : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
    LocallyOfFiniteType f → ∃ e : X.Opens ≃o Opens (closedPoints X),
      ∀ U, e U = restrictOpenToClosedPoints X U

def closed_points_open_subscheme : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
    LocallyOfFiniteType f → ∀ (U : X.Opens),
      ∃ e : closedPoints (U : Scheme.{u}) ≃ₜ (restrictOpenToClosedPoints X U),
        ∀ x, ((e x).1 : X) = U.ι (x : (U : Scheme.{u}))

def open_quasi_compact : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
    FiniteTypeMorphisms.isOfFiniteTypeValue f → ∀ (U : X.Opens), IsCompact (U : Set X)

def open_subscheme_finite_type : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
    FiniteTypeMorphisms.isOfFiniteTypeValue f → ∀ (U : X.Opens),
      FiniteTypeMorphisms.isOfFiniteTypeValue (U.ι ≫ f)

def open_subscheme_reduced : Prop :=
  ∀ (X : Scheme.{u}), AlgebraicGeometry.IsReduced X → ∀ (U : X.Opens),
    AlgebraicGeometry.IsReduced (U : Scheme.{u})

def maps_closed_points : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X Y : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ Spec (CommRingCat.of k)) (h : X ⟶ Y),
    h ≫ g = f → LocallyOfFiniteType f → LocallyOfFiniteType g →
      Set.MapsTo h (closedPoints X) (closedPoints Y)

end Specs.SchemeFoundations.FiniteTypeClosedPoints
