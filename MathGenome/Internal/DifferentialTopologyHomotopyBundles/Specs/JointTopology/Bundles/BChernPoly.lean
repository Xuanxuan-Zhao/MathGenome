import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BInvariantRules
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.PfaffianAlgebra
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace JointTopology.Bundles.Chern
open Matrix Polynomial
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.PfaffianAlgebra
open InvariantData FormData InvariantRules
universe u
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def factor : ℂ := Complex.I / (2 * Real.pi)

def total {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℂ R]
    (A : Matrix ι ι R) : R[X] :=
  (1 + (X : R[X]) • (factor • A).map C).det

def lawsType : Prop :=
  ∀ {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing R] [Algebra ℂ R] (A : Matrix ι ι R) (B : Matrix κ κ R),
    (total A).natDegree ≤ Fintype.card ι ∧
    (total A).eval 1 = (1 + factor • A).det ∧
    (total A).coeff 0 = 1 ∧
    (IsEmpty ι → total A = 1) ∧
    total (fromBlocks A 0 0 B) = total A * total B

def matrixType : Prop :=
  ∀ {n : ℕ} (k : ℕ),
    (∃ T : MultilinearMap ℝ (fun _ : Fin k => Mat n) ℝ,
      ∀ A : Mat n, Aᴴ = -A → (T (fun _ => A) : ℂ) = (total A).coeff k) ∧
    ∀ (g : (Mat n)ˣ) (A : Mat n), total (g.val * A * g.inv) = total A

variable {d n k : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
  {L : Manifold d .euclidean G} {H : LieStructure L}

def coordinates (Q : homogeneous H k) : MvPolynomial (Fin d) ℝ :=
  ∑ j : Fin k → Fin d, polarization Q (lieBasisVector L ∘ j) •
    ∏ i, MvPolynomial.X (j i)

def genericMatrix (ρ : PrincipalLieAlgebra L →ₗ[ℝ] Mat n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) ℂ) :=
  ∑ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℂ) • (ρ (lieBasisVector L i)).map MvPolynomial.C

def invariantType : Prop :=
  ∀ {d n : ℕ} {G : Type u} [TopologicalSpace G] [Group G]
    {L : Manifold d .euclidean G} (H : LieStructure L)
    (ρ : PrincipalLieAlgebra L →ₗ[ℝ] Mat n),
    (∀ x, (ρ x)ᴴ = -ρ x) →
    (∀ g x, ∃ U : (Mat n)ˣ, ρ (Ad L H g x) = U.val * ρ x * U.inv) →
    ∀ k, ∃ Q : homogeneous H k,
      (∀ x, (Q.val x : ℂ) = (total (ρ x)).coeff k) ∧
      MvPolynomial.map Complex.ofRealHom (coordinates Q) =
        (total (genericMatrix ρ)).coeff k

def formsType : Prop :=
  ∀ {d m r : ℕ} {G M : Type u} [TopologicalSpace G] [Group G] [TopologicalSpace M]
    {L : Manifold d .euclidean G} {H : LieStructure L} {S : Manifold m .euclidean M}
    (F : LieForm S L r), Even r → ∀ x : M,
    ∃ φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ]
      ExteriorAlgebra ℝ (Module.Dual ℝ (SmoothManifolds.TangentData.TangentSpace S x)),
      (∀ i, φ (MvPolynomial.X i) = valueAt x (F i)) ∧
      ∀ {k} (Q : homogeneous H k), φ (coordinates Q) =
        valueAt x (evenEval (S := S) Q F)

end JointTopology.Bundles.Chern
