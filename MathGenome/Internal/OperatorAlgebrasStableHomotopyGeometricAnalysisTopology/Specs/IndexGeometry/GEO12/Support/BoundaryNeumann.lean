import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Sobolev.PoincareInequality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Trace

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
open ExpandedFA.Distributions ExpandedFA.Sobolev ExpandedFA.Sobolev.Trace
open ExpandedFA.PartIV.SecondTrace ExpandedFA.PartIV.SharpTrace
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces

namespace IndexGeometry.GEO12.Neumann
abbrev X := Domain 4
abbrev I := Fin 4
abbrev ball := Specs.IndexGeometry.GEO12.Trace.ball (0 : X) 1
abbrev μ := volume.restrict (ball : Set X)
abbrev σ := surfaceMeasure ball
abbrev closedBall := closure (ball : Set X)
abbrev Field (r : ℕ) := Fin r → X → ℝ
abbrev Gradient (r : ℕ) := Fin r → I → X → ℝ
abbrev Drift (r : ℕ) := Fin r → Fin r → I → X → ℝ
abbrev Cometric := I → I → X → ℝ

def Smooth (f : X → ℝ) := ∀ x ∈ closedBall, ContDiffAt ℝ ∞ f x
def quad (g : Cometric) (x v : X) := ∑ i, ∑ j, g i j x * v i * v j
def MetricBounds (g : Cometric) (lam K : ℝ) : Prop :=
  (∀ i j, Smooth (g i j)) ∧ ∀ x ∈ closedBall,
    (∀ i j, g i j x = g j i x) ∧
    (∀ v, lam * (∑ i, (v i)^2) ≤ quad g x v) ∧
    ∀ i j (m : ℕ), m ≤ 2 → ‖iteratedFDeriv ℝ m (g i j) x‖ ≤ K

def density (g : Cometric) (x : X) :=
  (Real.sqrt (Matrix.of (fun i j => g i j x)).det)⁻¹
def area (g : Cometric) (x : X) := density g x * Real.sqrt (quad g x x)
def partialTest (φ : X → ℝ) (i : I) (x : X) :=
  fderiv ℝ φ x (Pi.single i 1)

variable {r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A is the matrix of ad(a) in an orthonormal basis. Testing each entry
against all gradients encodes both Coulomb and zero outward component. -/
def Coulomb (g : Cometric) (A : Drift r) : Prop :=
  ∀ k l, (∀ j, Smooth (A k l j)) ∧ ∀ φ, Smooth φ →
    (∫ x, density g x * (∑ i, ∑ j, g i j x * A k l j x * partialTest φ i x) ∂μ) = 0

def size (A : Drift r) := ∑ k, ∑ l, ∑ j, (eLpNorm (A k l j) 4 μ).toReal

abbrev W (r m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := Fin r → SpaceValue ℝ 4 ball m p
abbrev Model (p : ℝ≥0∞) [Fact (1 ≤ p)] := C2BoundaryModel ℝ ball p
abbrev Bulk (r : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := Fin r → Lp ℝ p μ
abbrev Edge (r : ℕ) (B : Model p) := Fin r → B.toBoundaryModel.Data (1 - 1 / p.toReal)
def val {m : ℕ} (u : W r m p) : Field r := fun k => (u k).val (zeroIndex 4 m)
def grad₁ (u : W r 1 2) : Gradient r := fun k i => (u k).val (coordinateIndex i)
def grad₂ (u : W r 2 p) : Gradient r := fun k i =>
  (u k).val (ExpandedFA.PartIV.SecondTraceFlat.normalIndex i)
def Centered (g : Cometric) (u : Field r) :=
  ∀ k, (∫ x, density g x * u k x ∂μ) = 0

variable {B : Model p}
def Compatible (g : Cometric) (f : Bulk r p) (h : Edge r B) :=
  ∀ k, (∫ x, density g x * f k x ∂μ) + (∫ x, area g x * (h k).val x ∂σ) = 0

/-- Green graph of d*(du + A u) with outward flux h. Smooth tests
need not vanish at the sphere. -/
def Green (g : Cometric) (A : Drift r) (u : Field r) (D : Gradient r)
    (f : Bulk r p) (h : Edge r B) :=
  ∀ k φ, Smooth φ →
    (∫ x, density g x * (∑ i, ∑ j, g i j x *
      (D k j x + ∑ l, A k l j x * u l x) * partialTest φ i x) ∂μ) =
    (∫ x, density g x * f k x * φ x ∂μ) + (∫ x, area g x * (h k).val x * φ x ∂σ)

def dataSize (f : Bulk r p) (h : Edge r B) :=
  ‖f‖ + ∑ k, B.toBoundaryModel.dataNorm _ (h k)

def Isomorphism (B : Model p) (g : Cometric) (A : Drift r) (C : ℝ) : Prop :=
  (∀ u : W r 2 p, ∃! d : Bulk r p × Edge r B, Green g A (val u) (grad₂ u) d.1 d.2) ∧
  (∀ (u : W r 2 p) (f : Bulk r p) (h : Edge r B), Green g A (val u) (grad₂ u) f h →
    Compatible g f h ∧ dataSize f h ≤ C * ‖u‖ ∧
    (Centered g (val u) → ‖u‖ ≤ C * dataSize f h)) ∧
  (∀ (f : Bulk r p) (h : Edge r B), Compatible g f h →
    ∃! u : W r 2 p, Centered g (val u) ∧ Green g A (val u) (grad₂ u) f h) ∧
  (∀ (v : W r 1 2) (f : Bulk r p) (h : Edge r B), Green g A (val v) (grad₁ v) f h →
    ∃ u : W r 2 p, (∀ k, val u k =ᵐ[μ] val v k) ∧ Green g A (val u) (grad₂ u) f h) ∧
  ∀ (u : W r 2 p) (h : Edge r B), (∀ k, (h k).val = 0) →
    (Green g A (val u) (grad₂ u) (0 : Bulk r p) h ↔
      ∃ c : Fin r → ℝ, ∀ k, val u k =ᵐ[μ] fun _ => c k)

end IndexGeometry.GEO12.Neumann

namespace Specs.IndexGeometry.GEO12.Neumann
open _root_.IndexGeometry.GEO12.Neumann

def invertible : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p < 4 → ∀ (r : ℕ) (B : Model p)
    (lam K : ℝ), 0 < lam → 0 < K → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ g, MetricBounds g lam K →
      Isomorphism B g (0 : Drift r) C ∧
      ∀ A : Drift r, Coulomb g A → size A < ε → Isomorphism B g A C
end Specs.IndexGeometry.GEO12.Neumann
