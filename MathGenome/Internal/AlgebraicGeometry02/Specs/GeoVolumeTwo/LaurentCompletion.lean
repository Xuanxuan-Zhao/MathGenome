import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TateRings
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Tropical

noncomputable section
namespace GeoVolumeTwo.LaurentTypes
open Gauss Toric UniformSpace AddMonoidAlgebra
universe u

abbrev Powers (n : ℕ) := Fin (n+n) → ℕ

def difference {n : ℕ} (m : Powers n) : Exponents n :=
  fun i => (m (Fin.castAdd n i) : ℤ) - m (Fin.natAdd n i)

def pair {n : ℕ} (i : Fin n) : Powers n :=
  Pi.single (Fin.castAdd n i) 1 + Pi.single (Fin.natAdd n i) 1

def relation (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    {n : ℕ} (i : Fin n) : Tate K (n+n) :=
  (single (pair i) (1 : K) : AddMonoidAlgebra K (Powers n)) - (1 : Tate K (n+n))

def presentation : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (n : ℕ), ∃ φ : Tate K (n+n) →ₐ[K] RestrictedLaurent K n,
      (∀ (m : Powers n) (a : K), φ (single m a) = (single (difference m) a : CoordLaurent K n)) ∧
      (∀ x, ‖φ x‖ ≤ ‖x‖) ∧ Function.Surjective φ ∧
      RingHom.ker φ = Ideal.span (Set.range (relation K (n := n)))

def proper : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (v : Trop.RealVal K), (∀ a, v a < 1 ↔ ‖a‖ < 1) →
    ∀ (n : ℕ) (I : Ideal (CoordLaurent K n)), Trop.initialIdeal v 1 I ≠ ⊤ →
    Ideal.map (Completion.coeRingHom : CoordLaurent K n →+* RestrictedLaurent K n) I ≠ ⊤
end GeoVolumeTwo.LaurentTypes
