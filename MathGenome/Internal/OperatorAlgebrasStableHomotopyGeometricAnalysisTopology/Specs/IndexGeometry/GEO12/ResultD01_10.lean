import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_07
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Roots

noncomputable section
namespace IndexGeometry.GEO12.D01_10
open Forms Geometry Kahler SupertraceDensity C0504.Direct.Local MeasureTheory
attribute [local instance] C05_05.meas
variable {M : Manifold} {A : ComplexAtlas M} {W : SmoothBundle M ℂ}
  {g : RiemannianMetric M} (H : HolomorphicBundle A W)

def exactForm : (q : ℕ) → BiForm W 0 q → Prop
  | 0, u => u = 0
  | _+1, u => ∃ v, Dolbeault H v u

def cycles (q : ℕ) := Submodule.span ℂ {u : BiForm W 0 q | Dolbeault H u 0}
def boundaries (q : ℕ) := Submodule.span ℂ {u : BiForm W 0 q | exactForm H q u}

abbrev Cohomology (q : ℕ) :=
  (cycles H q) ⧸ (boundaries H q).comap (cycles H q).subtype

def euler : ℤ :=
  ∑ q : Fin (A.n+1), (-1 : ℤ)^q.val * (Module.finrank ℂ (Cohomology H q.val) : ℤ)

/-- Levi-Civita curvature on the complex tangent in an adapted unitary frame. -/
def tangentForm (E : Adapted A g) (x : M) : FM M.dim (M.dim/2) :=
  Matrix.of fun a b => twoForm fun i j =>
    coord E x a (curvature g (extend x (E.b x i)) (extend x (E.b x j)) (axisE E b) x)

def coefficientForm (D : W.Connection) (E : Adapted A g) (x : M) : FM M.dim W.rank :=
  Matrix.of fun a b => twoForm fun i j =>
    Characteristic.bundleMatrix D x (E.b x i) (E.b x j) a b

/-- det(X/(1-exp(-X))), computed by inversion of the unit series
(1-exp(-X))/X up to half the real dimension. -/
def todd {n r : ℕ} (F : FM n r) : Getzler.Λ n :=
  let X := Characteristic.normFactor • F
  let S := ∑ k ∈ Finset.range (n/2+1), ((Nat.factorial (k+1) : ℂ)⁻¹) • (-X)^k
  detEven (∑ j ∈ Finset.range (n/2+1), (1-S)^j)

def character {n r : ℕ} (F : FM n r) : Getzler.Λ n :=
  Matrix.trace (∑ k ∈ Finset.range (n/2+1),
    ((Nat.factorial k : ℂ)⁻¹) • (Characteristic.normFactor • F)^k)

def integrand (D : W.Connection) (E : Adapted A g) (x : M) : ℂ :=
  top M.dim (character (coefficientForm D E x) * todd (tangentForm E x))

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (A : ComplexAtlas M) (g : RiemannianMetric M),
    IsKahler A g → ∀ {W : SmoothBundle M ℂ} (H : HolomorphicBundle A W),
    (∀ q : Fin (A.n+1), FiniteDimensional ℂ (Cohomology H q.val)) ∧
    ∃ μ : Heat.Volume g, C05_02.Volume g μ.ν ∧
      ∃ h : W.Metric, ∃ D : W.Connection, Integration.Compatible D h ∧
        Represents H D (fun a => form A (gramH H h a)) ∧
        ∃ f : M → ℂ, (∀ (E : Adapted A g) x, x ∈ E.U → f x = integrand D E x) ∧
          Integrable f μ.ν.μ ∧ (euler H : ℂ) = ∫ x, f x ∂μ.ν.μ

end IndexGeometry.GEO12.D01_10
