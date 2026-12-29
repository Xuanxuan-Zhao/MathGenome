import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHarmonics

noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology
namespace A056.Geometry.GRotationDerivativesSpec
variable {n : ℕ}

def intrinsic : Prop :=
  ∀ {n : ℕ} (i j : Fin n) (f : UnitSphere n → ℝ) (u : UnitSphere n)
    (F : E n → ℝ), DifferentiableAt ℝ F u.val →
    (∀ᶠ v in 𝓝 u, F v.val = f v) →
    rotationDerivative i j f u =
      fderiv ℝ F u.val (u.val i • EuclideanSpace.single j 1 -
        u.val j • EuclideanSpace.single i 1)

def smooth : Prop :=
  ∀ {n : ℕ} (i j : Fin n) {f : UnitSphere n → ℝ}, SphereSmooth f →
    SphereSmooth (rotationDerivative i j f)

def skew : Prop :=
  ∀ {n : ℕ} (i j : Fin n) {f g : UnitSphere n → ℝ}, SphereSmooth f → SphereSmooth g →
    (∫ u, rotationDerivative i j f u * g u ∂σ n) =
      -(∫ u, f u * rotationDerivative i j g u ∂σ n)

def symmetric : Prop :=
  ∀ {n : ℕ} {f g : UnitSphere n → ℝ}, SphereSmooth f → SphereSmooth g →
    (∫ u, sphereLaplacian f u * g u ∂σ n) =
      ∫ u, f u * sphereLaplacian g u ∂σ n

def eigen : Prop :=
  ∀ {n l : ℕ} {Y : UnitSphere n → ℝ}, Y ∈ sphericalHarmonics n l →
    ∀ u, sphereLaplacian Y u = -((l : ℝ) * (l + n - 2)) * Y u

def chart : Prop :=
  ∀ {n m : ℕ} (i : Fin n) {U : Set (E m)} (hU : IsOpen U)
    (p : E m → UnitSphere n), ContDiffOn ℝ ∞ (fun x => (p x).val) U →
    (∀ x ∈ U, (p x).val i ≠ 0) → ∀ w : E m,
    (∀ j : Fin n, ContDiffOn ℝ ∞ (fun x =>
      (fderiv ℝ (fun y => (p y).val) x w) j / (p x).val i) U) ∧
    ∀ {f : UnitSphere n → ℝ}, SphereSmooth f → ∀ x ∈ U,
      fderiv ℝ (f ∘ p) x w = ∑ j : Fin n,
        ((fderiv ℝ (fun y => (p y).val) x w) j / (p x).val i) *
          rotationDerivative i j f (p x)

def summation : Prop :=
  ∀ {n : ℕ} (f : ℕ → UnitSphere n → ℝ), (∀ k, SphereSmooth (f k)) →
    (∀ L : List (Fin n × Fin n), ∃ b : ℕ → ℝ, Summable b ∧
      ∀ k u, ‖L.foldr (fun ij g => rotationDerivative ij.1 ij.2 g) (f k) u‖ ≤ b k) →
    SphereSmooth (fun u => ∑' k, f k u)

end A056.Geometry.GRotationDerivativesSpec
