import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ConeDual
import MathGenome.Internal.RepresentationTheoryDeepening.Specs.RepTheorySurvey.Invariants.TorusWeights
import MathGenome.Internal.LinearAlgebraicGroups.Specs.LinearAlgebraicGroups.Multiplicative.CharacterDescent
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Convex.Combination

open LinearAlgebraicGroups MvPolynomial
open LinearAlgebraicGroups.Specs.DiagonalizableGroups
open scoped TensorProduct
noncomputable section
universe u
namespace GeoVolumeTwo.GitWeights
open Toric
variable {k M I : Type u} [Field k] [AddCommGroup M]

/-- Pull back a form by inverse translation in vector weight coordinates,
then restrict the coordinate factor along q. A[T] is A[M]. -/
def translate {A : Type u} [CommRing A] [Algebra k A]
    (w : I → M) (q : MvPolynomial I k →ₐ[k] A) (p : MvPolynomial I k) :
    MonoidAlgebra A (Multiplicative M) :=
  aeval (fun i => MonoidAlgebra.single (Multiplicative.ofAdd (-w i)) (q (X i))) p

def fixed {A : Type u} [CommRing A] [Algebra k A]
    (w : I → M) (q : MvPolynomial I k →ₐ[k] A) (p : MvPolynomial I k) : Prop :=
  translate w q p = MonoidAlgebra.single 1 (q p)

def active (w : I → M) (x : I → k) : Set (RealSpace M) :=
  (fun i => toReal M (w i)) '' {i | x i ≠ 0}

def semistable {A : Type u} [CommRing A] [Algebra k A]
    (w : I → M) (q : MvPolynomial I k →ₐ[k] A) (x : I → k) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ p : MvPolynomial I k, p.IsHomogeneous n ∧ fixed w q p ∧ eval x p ≠ 0

open LinearAlgebraicGroups.Specs LinearAlgebraicGroups.Descent
def lattices : Prop :=
  ∀ (k M : Type u) [Field k] [AddCommGroup M], IsLattice M →
  let T := specGroup (groupAlgebra k (Multiplicative M))
  Function.Bijective (Module.Dual.eval ℤ M) ∧
  ∃ (χ : Multiplicative M ≃* CharacterDescent.Character T)
    (coch : Multiplicative (Toric.Character M) ≃* CharacterDescent.Cocharacter T),
    (∀ m, χ m = specGroupMap (groupAlgebraMap k
      ((zpowersHom _ m).comp MulEquiv.ulift.toMonoidHom))) ∧
    ∀ m n, CharacterDescent.compositionPairing T (χ m) (coch n) =
      specGroupMap (groupAlgebraMap k ((zpowersHom IntegerCharacters
        (⟨Multiplicative.ofAdd (n.toAdd m.toAdd)⟩ : IntegerCharacters.{u})).comp
          MulEquiv.ulift.toMonoidHom))

def diagonalize : Prop :=
  ∀ {k M V : Type u} [Field k] [AddCommGroup M] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : RightComodule k (MonoidAlgebra k (Multiplicative M)) V),
    ∃ (I : Type u) (_ : Fintype I) (b : Module.Basis I k V) (w : I → M),
      ∀ i, ρ.coaction (b i) = b i ⊗ₜ[k] MonoidAlgebra.of k _ (Multiplicative.ofAdd (w i))

def forms : Prop :=
  ∀ {k M I : Type u} [Field k] [AddCommGroup M] (w : I → M) (p : MvPolynomial I k),
    fixed w (AlgHom.id k _) p ↔ ∀ d ∈ p.support, Finsupp.weight w d = 0

/-- Degreewise exactness for any equivariant coordinate quotient. -/
def lifting : Prop :=
  ∀ {k M I A : Type u} [Field k] [AddCommGroup M] [CommRing A] [Algebra k A]
    (w : I → M) (q : MvPolynomial I k →ₐ[k] A) (n : ℕ) (p : MvPolynomial I k),
    p.IsHomogeneous n → fixed w q p →
    ∃ r : MvPolynomial I k, r.IsHomogeneous n ∧ fixed w (AlgHom.id k _) r ∧ q r = q p

def test : Prop :=
  ∀ {k M I A : Type u} [Field k] [AddCommGroup M] [Fintype I] [CommRing A] [Algebra k A],
    IsLattice M → ∀ (w : I → M) (q : MvPolynomial I k →ₐ[k] A) (x : I → k),
    (∀ p, q p = 0 → eval x p = 0) →
    (semistable w q x ↔ (0 : RealSpace M) ∈ convexHull ℝ (active w x))

def separation : Prop :=
  ∀ {M I : Type u} [AddCommGroup M] [Fintype I], IsLattice M → ∀ (w : I → M),
    (0 : RealSpace M) ∉ convexHull ℝ (Set.range (toReal M ∘ w)) →
    ∃ n : Toric.Character M, ∀ i, 0 < n (w i)
end GeoVolumeTwo.GitWeights
