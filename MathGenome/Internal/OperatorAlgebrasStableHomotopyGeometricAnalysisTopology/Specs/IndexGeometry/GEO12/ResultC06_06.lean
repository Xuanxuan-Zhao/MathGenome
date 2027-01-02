import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pullback
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_01
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius Manifold ContDiff
open Set
namespace IndexGeometry.GEO12.C606
open Gauge Geometry

def tensorLaw : Prop := Specs.IndexGeometry.GEO12.Pullback.identity

/-- Velocity of a path of gauge maps, tested on values and first spatial jets. -/
def GaugeVelocity {M : Manifold} {r : ℕ} (U : Set M) (I : Set ℝ)
    (g : ℝ → M → Mat r) (t : ℝ) (b : M → Mat r) : Prop :=
  SmoothMatrix U b ∧ ∀ x ∈ U,
    HasDerivWithinAt (fun u => g u x) (b x) I t ∧
    ∀ v, HasDerivWithinAt (fun u => diff (g u) x v) (diff b x v) I t

def gaugeLaw : Prop :=
  ∀ {M : Manifold} {r : ℕ} {U : Set M}, IsOpen U →
  ∀ (I : Set ℝ) (t : ℝ), t ∈ I → UniqueDiffWithinAt ℝ I t →
  ∀ (g : ℝ → M → Mat r) (b : M → Mat r), (∀ u ∈ I, FrameChange U (g u)) →
    GaugeVelocity U I g t b →
  ∀ (A : ℝ → Form M r 1) (x : M), x ∈ U → ∀ (v : Tangent M x) (a : Mat r),
    HasDerivWithinAt (fun u => part (A u) x v) a I t →
    let η := fun y => (g t y)ᴴ * b y
    let B := transform (A t) (g t) x v
    HasDerivWithinAt (fun u => transform (A u) (g u) x v)
      ((g t x)ᴴ * a * g t x + (diff η x v + B * η x - η x * B)) I t


variable {M : Manifold} {r : ℕ}

/-- Local unitary trivializations, with transitions from frame b to frame a. -/
structure Frames (M : Manifold) (r : ℕ) where
  patch : M → Set M
  opened : ∀ a, IsOpen (patch a)
  covers : ∀ a, a ∈ patch a
  τ : M → M → M → Mat r
  unitary : ∀ a b, FrameChange (patch a ∩ patch b) (τ a b)
  diagonal : ∀ a x, x ∈ patch a → τ a a x = 1
  cocycle : ∀ a b c x, x ∈ patch a ∩ patch b ∩ patch c → τ a b x * τ b c x = τ a c x

abbrev LocalForms (M : Manifold) (r : ℕ) := M → Form M r 1

def Connection (P : Frames M r) (A : LocalForms M r) :=
  (∀ a, Potential (P.patch a) (A a)) ∧
  ∀ a b x, x ∈ P.patch a ∩ P.patch b → ∀ v,
    part (A b) x v = transform (A a) (P.τ a b) x v

def chi (m : RiemannianMetric M) (A₀ A : Form M r 1) (x : M) : Mat r :=
  let e := basis x
  let G := (gram m x e)⁻¹
  let a := A - A₀
  Neg.neg (∑ i, ∑ j, G i j •
    (diff (fun y => part a y (extend x (e j) y)) x (e i) +
      part A₀ x (e i) * part a x (e j) - part a x (e j) * part A₀ x (e i) -
      part a x (leviCivita m (extend x (e j)) x (e i))))

def correction (m : RiemannianMetric M) (A₀ A : Form M r 1) (x : M) (v : Tangent M x) :=
  let c := chi m A₀ A
  diff c x v + part A x v * c x - c x * part A x v

def rhs (m : RiemannianMetric M) (A₀ A : Form M r 1) (F : Form M r 2)
    (x : M) (v : Tangent M x) :=
  -adjointTwo m A F x v - correction m A₀ A x v

def SmoothTime (I : Set ℝ) (U : Set M) (f : ℝ → M → Mat r) :=
  ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℂ) ∞
    (fun z : ℝ × M => f z.1 z.2 i j) (I ×ˢ U)

def PathOn (P : Frames M r) (I : Set ℝ) (A : ℝ → LocalForms M r) :=
  (∀ t ∈ I, Connection P (A t)) ∧
    ∀ a V, IsOpen V → V ⊆ P.patch a → ∀ X : TangentField M, VectorFieldOn M V X →
      SmoothTime I V (fun t x => part (A t a) x (X x))

def Flow (P : Frames M r) (m : RiemannianMetric M) (A₀ : LocalForms M r)
    (fixed : Bool) (I : Set ℝ) (A : ℝ → LocalForms M r) :=
  PathOn P I A ∧ (∀ a x, x ∈ P.patch a → A 0 a x = A₀ a x) ∧
    ∀ t ∈ I, ∀ a, ∃ F, Curvature (P.patch a) (A t a) F ∧
      ∀ x ∈ P.patch a, ∀ v, HasDerivWithinAt (fun u => part (A u a) x v)
        (if fixed then rhs m (A₀ a) (A t a) F x v else -adjointTwo m (A t a) F x v) I t

def Related (P : Frames M r) (I : Set ℝ) (A B : ℝ → LocalForms M r) :=
  ∃ g : ℝ → M → M → Mat r, (∀ a, SmoothTime I (P.patch a) (fun t => g t a)) ∧
    (∀ a x, x ∈ P.patch a → g 0 a x = 1) ∧
    ∀ t ∈ I, (∀ a, FrameChange (P.patch a) (g t a)) ∧
      (∀ a b x, x ∈ P.patch a ∩ P.patch b →
        g t b x = (P.τ a b x)ᴴ * g t a x * P.τ a b x) ∧
      ∀ a x, x ∈ P.patch a → ∀ v, part (B t a) x v = transform (A t a) (g t a) x v

def heatFlow : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} (P : Frames M r) (m : RiemannianMetric M)
    (A₀ : LocalForms M r), Connection P A₀ →
    (∃ T : ℝ, 0 < T ∧ ∃ A, Flow P m A₀ true (Icc 0 T) A) ∧
    ∀ T : ℝ, 0 < T → ∀ A, Flow P m A₀ true (Icc 0 T) A →
      ∃ B, Related P (Icc 0 T) A B ∧ Flow P m A₀ false (Icc 0 T) B

abbrev Components (M : Manifold) (r : ℕ) := Fin M.dim → Mat r

def coeff (a : M) (A : Form M r 1) (k : Fin M.dim) (x : M) :=
  part A x (chartFrame a x k)

def partialAt (a : M) (i : Fin M.dim) (f : M → Mat r) (x : M) :=
  diff f x (chartFrame a x i)

/-- In every local unitary frame the operator on the difference from the
background has scalar positive second order coefficient and smooth first-jet remainder. -/
def parabolic : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} (m : RiemannianMetric M)
    (U : Set M), IsOpen U → ∀ A₀ : Form M r 1, Potential U A₀ →
    ∀ a ∈ U, ∃ V : Set M, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∩ (extChartAt M.model a).source ∧
    ∃ L : Model M × Components M r × (Fin M.dim → Components M r) → Components M r,
      ContDiffOn ℝ ∞ L ((extChartAt M.model a '' V) ×ˢ univ) ∧
      ∀ x ∈ V,
        let G := (Matrix.of fun i j => m.g x (chartFrame a x i) (chartFrame a x j))⁻¹
        (∀ ξ : Model M, ξ ≠ 0 → 0 < ∑ i, ∑ j, G i j * ξ i * ξ j) ∧
        ∀ A : Form M r 1, Potential V A → ∀ F, Curvature V A F →
          let f := coeff a (A - A₀)
          ∀ k, rhs m A₀ A F x (chartFrame a x k) =
            (∑ i, ∑ j, G i j • partialAt a i (partialAt a j (f k)) x) +
            L (extChartAt M.model a x, fun l => f l x, fun i l => partialAt a i (f l) x) k

end IndexGeometry.GEO12.C606
