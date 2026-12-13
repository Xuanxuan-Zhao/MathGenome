import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZMT
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SegreClosedImmersion
import Mathlib.Data.Finsupp.Weight

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.SegreClosedImmersion
universe u
noncomputable section
namespace GeoVolumeTwo.FormFactors

abbrev Mon (n d : ℕ) := {a : Fin (n+1) →₀ ℕ // a.degree = d}
instance (n d : ℕ) : Fintype (Mon n d) :=
  (Finsupp.finite_of_degree_eq (σ := Fin (n+1)) d).fintype

def dim (n d : ℕ) := Fintype.card (Mon n d) - 1

def exponent (n d : ℕ) : Fin (dim n d + 1) ≃ Mon n d := by
  letI : Nonempty (Mon n d) := ⟨⟨Finsupp.single 0 d, Finsupp.degree_single _ _⟩⟩
  exact (finCongr (Nat.sub_add_cancel (Fintype.card_pos (α := Mon n d)))).trans
    (Fintype.equivFin _).symm

/-- Index of the product of X_i with the j-th degree d monomial. -/
def slot (n d : ℕ) (q : Row n × Col (dim n d)) : Fin (dim n (d+1) + 1) :=
  (exponent n (d+1)).symm ⟨Finsupp.single q.1 1 + (exponent n d q.2).val, by
    rw [map_add, Finsupp.degree_single, (exponent n d q.2).property, Nat.add_comm]⟩

def collect {A : Type*} [AddCommMonoid A] (n d : ℕ)
    (v : Row n × Col (dim n d) → A) (k : Fin (dim n (d+1) + 1)) : A :=
  ∑ q ∈ Finset.univ.filter (fun q => slot n d q = k), v q

/-- The line with Segre coordinates is given the sections obtained by
collecting all terms with the same product monomial. -/
def statement : Prop :=
  ∀ (S : Scheme.{u}) (n d : ℕ) (C : StandardCharts S n)
    (D : StandardCharts S (dim n d)) (E : StandardCharts S (dimension n (dim n d)))
    (F : StandardCharts S (dim n (d+1))),
    ∃ (g : product S n (dim n d) ⟶ projectiveSpace S (dimension n (dim n d)))
      (c : Tuple (product S n (dim n d)).left (dimension n (dim n d)))
      (f : product S n (dim n d) ⟶ projectiveSpace S (dim n (d+1))),
      HasSegreCharts C D E g ∧ HasChartCoordinates E c g ∧
      ∃ h, HasChartCoordinates F
        ⟨c.line, collect n d (fun q => c.sectionAt (index n (dim n d) q)), h⟩ f ∧
        IsFinite f.left

end GeoVolumeTwo.FormFactors
