import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LaurentCompletion
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TateResidue

noncomputable section
namespace GeoVolumeTwo.TRO04Types
open Toric Trop
universe u
variable {K : Type u} [Field K] (v : RealVal K) {n : ℕ}

def values (I : Ideal (CoordLaurent K n)) : Set (Fin n → ℝ) :=
  vector v '' {x | ∀ f ∈ I, eval K x f = 0}

def noMonomial (x : Fin n → Kˣ) (I : Ideal (CoordLaurent K n)) : Prop :=
  ∀ (m : Exponents n) (c : residueField v), c ≠ 0 →
    AddMonoidAlgebra.single m c ∉ initialIdeal v x I

def ties (I : Ideal (CoordLaurent K n)) : Set (Fin n → ℝ) :=
  ⋂ f ∈ I, ⋂ (_ : f ≠ 0), tieLocus v f

def lifting : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K] (v : RealVal K), (∀ a, v a < 1 ↔ ‖a‖ < 1) →
    valueGroup v = Set.univ → ∀ (n : ℕ) (I : Ideal (CoordLaurent K n)),
    (∀ x : Fin n → Kˣ, (initialIdeal v x I : Set _) = reductions v x I ∧
      (noMonomial v x I ↔ vector v x ∈ ties v I)) ∧
    values v I = {w | ∀ x, vector v x = w → noMonomial v x I} ∧
    {w | ∀ x, vector v x = w → noMonomial v x I} = ties v I ∧
    IsClosed (values v I)
end GeoVolumeTwo.TRO04Types
