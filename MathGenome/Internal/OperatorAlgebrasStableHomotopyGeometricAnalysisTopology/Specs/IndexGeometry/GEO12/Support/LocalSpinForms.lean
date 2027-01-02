import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Roots
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Spin

noncomputable section
namespace IndexGeometry.GEO12.LocalSpinForms
open Geometry Spin Roots Matrix
open scoped Matrix
variable {n : ℕ} {M : Manifold}

/-- Coordinates of the increasing exterior monomials in End(S). -/
def word (J : Finset (Fin n)) : Spin.Mat n :=
  ((J.sort (· ≤ ·)).map (generator n)).prod

def toggle (i : Fin n) (J : Finset (Fin n)) :=
  if i ∈ J then J.erase i else insert i J

def sign (i : Fin n) (J : Finset (Fin n)) : ℂ := (-1)^((J.filter (· < i)).card)

/-- The infinitesimal spin action, with the image index first. -/
def lift (A : Characteristic.Mat n) : Spin.Mat n :=
  (1/4 : ℂ) • ∑ i, ∑ j, A j i • (generator n i * generator n j)

def omega (g : RiemannianMetric M) (b : ∀ y : M, Frame M y) (x : M)
    (v : Tangent M x) : Characteristic.Mat M.dim :=
  Matrix.of fun j i => (g.g x (leviCivita g (fun y => b y i) x v) (b x j) : ℂ)

/-- Both actions on the exterior basis, total parity, and the ordered left volume.
In a negatively oriented frame left chirality carries the extra frame sign. -/
def moduleModel : Prop :=
  ∀ n, Even n →
    (∃ B : Module.Basis (Finset (Fin n)) ℂ (Spin.Mat n), ∀ J, B J = word J) ∧
    (∀ i (J : Finset (Fin n)), generator n i * word J =
      ((if i ∈ J then -1 else 1 : ℂ) * sign i J) • word (toggle i J)) ∧
    (∀ J : Finset (Fin n), volumeMatrix n * word J * volumeMatrix n =
      ((-1 : ℂ)^J.card) • word J) ∧
    volumeMatrix n = Complex.I^(n/2) • ((List.finRange n).map (generator n)).prod

/-- The connection on the Clifford algebra extends the vector connection
by Leibniz. Its matrix term on End(S) is left spin plus dual right spin. -/
def connection : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (_ : Orientation M),
    Even M.dim → ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ b : ∀ y : M, Frame M y, FrameOn M U b ∧ (∀ x ∈ U, orthonormal g x (b x)) ∧
      ∀ x ∈ U, ∀ v : Tangent M x,
        let A := omega g b x v
        let D := fun T => lift A * T - T * lift A
        (∀ i, D (generator M.dim i) = ∑ j, A j i • generator M.dim j) ∧
        (∀ T S, D (T*S) = D T * S + T * D S) ∧
        D (volumeMatrix M.dim) = 0

def plane (i : Fin (n/2)) : Characteristic.Mat n :=
  rotation n (Pi.single i 1)

/-- Dual spin weights after i/(2π) normalization for unit rotation,
and the tensor grading in the same basis. -/
def weights : Prop :=
  ∀ n, Even n →
    (∀ i : Fin (n/2), Characteristic.normFactor • (-(lift (plane (n:=n) i))ᵀ) =
      diagonal (fun J : Word n => if i ∈ J then -(root 1 / 2) else root 1 / 2)) ∧
    volumeMatrix n = diagonal (fun J : Word n => (-1 : ℂ)^J.card)

/-- D01.07 on a normal form of the curvature argument. The two factors
use the virtual and ordinary dual spin characters, respectively. -/
def product (graded : Bool) (m : ℕ) (a : Fin m → ℝ) : ℂ :=
  ((∏ i, ah m (z (root (a i)))) *
    ∏ i, spin m (if graded then -1 else 1) (z (root (a i)))).coeff m

def metricMatrix (g : RiemannianMetric M) (x : M) : Characteristic.Mat M.dim :=
  Matrix.of fun i j => (gram g x (basis x) i j : ℂ)

/-- B takes chart components to orthonormal components. The signed
Jacobian accounts also for the orientation of a point. -/
def adapted (G A B : Characteristic.Mat n) (a : Fin (n/2) → ℝ) :=
  Bᵀ * B = G ∧ IsUnit B.det ∧ B * A = rotation n a * B

def localValue (g : RiemannianMetric M) (o : Orientation M) (graded : Bool)
    (x : M) (B : Characteristic.Mat M.dim) (a : Fin (M.dim/2) → ℝ) :=
  if graded then (o.sign x (basis x) : ℂ) * B.det * product true _ a /
    volumeDensity g x (basis x) else product false _ a

/-- All choices in the splitting calculation agree, including after
polarization and alternation in the actual tangent curvature. -/
def densities : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (o : Orientation M),
    Even M.dim → ∀ graded : Bool,
    let k := M.dim/2
    let F := Characteristic.tangentMatrix g
    let G := metricMatrix g
    let S := fun x (A : Characteristic.Mat M.dim) => realSkew (G x * A)
    let computes := fun (P : M → Characteristic.Mat M.dim → ℂ) =>
      ∀ x A B a, adapted (G x) A B a → P x A = localValue g o graded x B a
    (∀ x u v, S x (F x u v)) ∧
    (∀ x A, S x A → ∃ B a, adapted (G x) A B a) ∧
    (∃ P, computes P) ∧
    ∀ P, computes P → Characteristic.evaluate F k P =
      if graded then Characteristic.euler g o k else Characteristic.lForm g k

end IndexGeometry.GEO12.LocalSpinForms
