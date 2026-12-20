import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CoverComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplexLimits

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ ComplexShape

namespace Geo0702.TotalComparison.Spec

universe u w
variable {R : Type u} [CommRing R]

abbrev Grid (R : Type u) [CommRing R] := CoverComplex.Spec.Grid (ModuleCat.{w} R)

abbrev Total {R : Type u} [CommRing R] (K : Grid.{u,w} R) :=
  CoverComplex.Spec.total K

abbrev totalMap {K L : Grid.{u,w} R} (f : K ⟶ L) :
    Total K ⟶ Total L := HomologicalComplex₂.total.map f (up ℕ)

def columnComparison_type : Prop :=
  ∀ {R : Type u} [CommRing R] {K L : Grid.{u,w} R} (f : K ⟶ L),
    (∀ p, QuasiIso (f.f p)) → QuasiIso (totalMap f)

def rowComparison_type : Prop :=
  ∀ {R : Type u} [CommRing R] {K L : Grid.{u,w} R} (f : K ⟶ L),
    (∀ q, QuasiIso (((HomologicalComplex₂.flipFunctor _ _ _).map f).f q)) →
      QuasiIso (totalMap f)

/-- Exactness at the augmentation term and at each term of the row. -/
def ExactAugmentedRows {K : Grid.{u,w} R}
    (A : CochainComplex (ModuleCat.{w} R) ℕ)
    (a : ∀ q, A.X q ⟶ (K.X 0).X q) : Prop :=
  ∀ q, Function.Injective (a q) ∧
    Function.Exact (a q) ((K.d 0 1).f q) ∧
    ∀ p, Function.Exact ((K.d p (p+1)).f q) ((K.d (p+1) (p+2)).f q)

def rowAugmentation_type : Prop :=
  ∀ {R : Type u} [CommRing R] {K : Grid.{u,w} R}
    {A : CochainComplex (ModuleCat.{w} R) ℕ}
    (a : ∀ q, A.X q ⟶ (K.X 0).X q) (f : A ⟶ Total K),
    (∀ q, f.f q = a q ≫ K.ιTotal (up ℕ) 0 q q (Nat.zero_add q)) →
    ExactAugmentedRows A a → QuasiIso f

/-- Reindexing by `q ↦ q + j` and extending by zero below `j`.
The differential is unaltered on the reindexed terms, as for
right multiplication by a cocycle of degree `j`. -/
abbrev degreeRaise (j : ℕ) :
    CochainComplex (ModuleCat.{w} R) ℕ ⥤ CochainComplex (ModuleCat.{w} R) ℕ :=
  (embeddingUp'Add (1 : ℕ) j).extendFunctor _

/-- For a finite index type the product of columns is their direct sum.
The local hypothesis is on the map from that sum, allowing the different
components to map into a single target complex. -/
def shiftedColumnComparison_type : Prop :=
  ∀ {R : Type u} [CommRing R] {K L : Grid.{u,w} R}
    (f : K ⟶ L) (r : ℕ) (B : Fin r → Grid.{u,w} R) (s : Fin r → ℕ)
    (e : ∀ p, K.X p ≅ ∏ᶜ (fun j => (degreeRaise (s j)).obj ((B j).X p))),
    (∀ p, QuasiIso ((e p).inv ≫ f.f p)) → QuasiIso (totalMap f)

end Geo0702.TotalComparison.Spec
