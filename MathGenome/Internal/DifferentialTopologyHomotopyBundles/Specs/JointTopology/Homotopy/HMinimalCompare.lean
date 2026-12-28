import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPolynomialInterval

noncomputable section
namespace JointTopology.Homotopy.MinimalCompare
open PL Interval Finsupp
universe u v w

variable (A : CDGA.{w})

/-- Convolution of polynomials with coefficients in the total algebra. -/
def conv : Poly A →ₗ[ℚ] Poly A →ₗ[ℚ] Poly A :=
  lsum ℚ fun i => LinearMap.flip (lsum ℚ fun j =>
    (LinearMap.mul ℚ A).flip.compr₂ (lsingle (i+j)))

/-- Product in left-dt coordinates with homogeneous first factor of degree i. -/
def prod (i : ℕ) (x y : Form A) : Form A :=
  (conv A x.1 y.1, conv A x.2 y.1 + ((-1 : ℚ)^i) • conv A x.1 y.2)

def Comparison : Prop :=
  ∀ (B : CDGA.{w}) (M : Model.{u,w} B) (N : Model.{v,w} B),
    ∃ f : CDGA.Hom M.source N.source, f.IsQuasiIso ∧
    ∃ h : M.source →ₗ[ℚ] Form B,
      h 1 = constForm B 1 ∧
      (∀ i x, x ∈ M.source.grade i → Grade B i (h x)) ∧
      (∀ i x, x ∈ M.source.grade i → ∀ y, h (x*y) = prod B i (h x) (h y)) ∧
      (∀ x, h (M.source.d x) = D B (h x)) ∧
      (∀ x, evZero B (h x) = N.map.toAlgHom (f.toAlgHom x)) ∧
      (∀ x, evOne B (h x) = M.map.toAlgHom x)

end JointTopology.Homotopy.MinimalCompare
