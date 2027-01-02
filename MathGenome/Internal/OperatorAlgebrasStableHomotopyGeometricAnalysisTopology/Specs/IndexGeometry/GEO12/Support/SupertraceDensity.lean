import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Characteristic
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

noncomputable section
namespace IndexGeometry.GEO12.SupertraceDensity
open Getzler Geometry Heat Spin
open scoped _root_.Manifold ContDiff Topology Matrix.Norms.Elementwise Kronecker TensorProduct

def top (n : ℕ) : Λ n →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.liftAlternating fun k =>
    if h : k = n then h.symm ▸ (Pi.basisFun ℂ (Fin n)).det else 0

def cancellation : Prop :=
  ∀ m (l : List (Fin (2*m))), l.length < 2*m →
    Matrix.trace (volumeMatrix (2*m) * (l.map (generator (2*m))).prod) = 0

def constant : Prop :=
  ∀ m : ℕ, Matrix.trace (volumeMatrix (2*m) *
    ((List.finRange (2*m)).map (generator (2*m))).prod) = (-2 * Complex.I)^m

variable {m n r : ℕ}

/-- Trace pairing for the actual filtration used by D01.06. -/
def symbolTrace : Prop :=
  ∀ {m r : ℕ} (d : ℤ) (a : Cl (2*m) (Coef r)) (b : Getzler.Forms (2*m) (Coef r)),
    d ≤ 2*(m : ℤ) → Degree (2*m) (Coef r) d a b → ∀ Z : Coef r,
    Matrix.trace ((volumeMatrix (2*m) ⊗ₖ Z) *
      TensorProduct.lift (Matrix.kroneckerBilinear (R := ℂ)) a) =
      (-2 * Complex.I)^m * top (2*m)
        (∑ i, ∑ j, Z i j • NormalOperator.entry m j i b)

abbrev FM (n r : ℕ) := Matrix (Fin r) (Fin r) (Λ n)

/-- Leibniz determinant on matrices of commuting even forms. -/
def detEven (B : FM n r) : Λ n :=
  ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
    (List.ofFn fun i => B (σ i) i).prod

def ahat (R : FM (2*m) (2*m)) : Λ (2*m) :=
  let B := (Characteristic.normFactor / 2) • R
  let S := ∑ j ∈ Finset.range (m+1), ((Nat.factorial (2*j+1) : ℂ)⁻¹) • B^(2*j)
  let d := detEven (∑ j ∈ Finset.range (m+1), (1-S)^j)
  1 + (fun y => (1/2 : ℂ) • (d - 1 - y^2))^[m] 0

def twoForm (f : Fin n → Fin n → ℂ) : Λ n :=
  ∑ i, ∑ j, (f i j / 2) • (wedge i * wedge j)

def gradingMatrix (s : Fin r → Bool) : Coef r :=
  Matrix.diagonal fun i => if s i then 1 else -1

/-- In radial frames all connection matrices vanish at the origin. -/
def density (Q : Ball (2*m) r) (s : Fin r → Bool) : ℂ :=
  let R : FM (2*m) (2*m) := Matrix.of fun a b =>
    twoForm fun i j => ((pd i (Q.LC j) 0 a b - pd j (Q.LC i) 0 a b : ℝ) : ℂ)
  let W : FM (2*m) r := Matrix.of fun a b =>
    twoForm fun i j => pd i (Q.W j) 0 a b - pd j (Q.W i) 0 a b
  let L := twoForm fun i j => pd i (Q.L j) 0 - pd j (Q.L i) 0
  let c := Characteristic.normFactor
  let ch := ∑ k ∈ Finset.range (m+1), ((Nat.factorial k : ℂ)⁻¹) • (c • W)^k
  let detLine := ∑ k ∈ Finset.range (m+1),
    ((Nat.factorial k : ℂ)⁻¹) • ((c/2) • L)^k
  top (2*m) (ahat R * detLine * ∑ i, (if s i then ch i i else -ch i i))

abbrev Fiber (n r : ℕ) := Word n × Fin r → ℂ

def localD (Q : Ball n r) (f : Getzler.X n → Fiber n r) (x : Getzler.X n) : Fiber n r :=
  ∑ a, ∑ i, (Q.e x i a : ℂ) •
    (generator n a ⊗ₖ (1 : Coef r)).mulVec (pd i f x + (Q.conn i x).mulVec (f x))

variable {M : Manifold} {E : SmoothBundle M ℂ} {g : RiemannianMetric M}
  {C : CliffordModule g E}

/-- Local unitary equivalence of graded Dirac operators in normal coordinates.
The coefficient grading is constant in the radial frame. -/
structure LocalSpin (G : Grading C) (m r : ℕ) (p : M) where
  Q : Ball (2*m) r
  s : Fin r → Bool
  parallel : ∀ᶠ x in 𝓝 0, ∀ i, Commute (gradingMatrix s) (Q.W i x)
  chart : OpenPartialHomeomorph (Getzler.X (2*m)) M
  center : chart 0 = p
  mem : 0 ∈ chart.source
  smooth : ContMDiffOn 𝓘(ℝ, Getzler.X (2*m)) M.model ∞ chart chart.source
  inverse : ContMDiffOn M.model 𝓘(ℝ, Getzler.X (2*m)) ∞ chart.symm chart.target
  metric : ∀ᶠ x in 𝓝 0, ∀ u v,
    let d := mfderiv 𝓘(ℝ, Getzler.X (2*m)) M.model chart x
    g.g (chart x) (d u) (d v) =
      ∑ i, (Q.θ x).mulVec u i * (Q.θ x).mulVec v i
  frame : ∀ y, E.fiber y ≃ₗ[ℂ] Fiber (2*m) r
  unitary : ∀ᶠ x in 𝓝 0, ∀ v w, C.h.h (chart x) v w =
    ∑ i, frame (chart x) v i * star (frame (chart x) w i)
  grade : ∀ᶠ x in 𝓝 0, ∀ v, frame (chart x) (G.gamma (chart x) v) =
    (volumeMatrix (2*m) ⊗ₖ gradingMatrix s).mulVec (frame (chart x) v)
  action : ∀ U, IsOpen U → p ∈ U → ∀ f, E.SectionOn U f →
    let u := fun x => frame (chart x) (f (chart x))
    ContDiffAt ℝ ∞ u 0 ∧ ∀ᶠ x in 𝓝 0,
      frame (chart x) (dirac C f (chart x)) = localD Q u x

def uniformDensity : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)
    (C : CliffordModule A.g E) (G : Grading C), A.h = C.h →
    (∀ U, IsOpen U → ∀ f, E.SectionOn U f → ∀ x ∈ U, Heat.L A f x = dirac C (dirac C f) x) →
    ∀ {m r : ℕ}, M.dim = 2*m → ∀ B : ∀ p, LocalSpin G m r p,
    ∀ (μ : Volume A.g) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (P : Presentation A μ H) (T : ℝ → H →L[ℂ] H) (K : Kernel E),
      IsKernel A μ P T K → C03_01.Evolution A μ P T →
      ∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧ ∀ t ∈ Set.Ioc (0:ℝ) δ, ∀ p,
        ‖supertrace G p (K t p p) - density (B p).Q (B p).s‖ ≤ c*t

def dimensionZero : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} {g : RiemannianMetric M}
    {C : CliffordModule g E} (G : Grading C), M.dim = 0 →
    (∀ f, dirac C f = 0) ∧ ∀ {r : ℕ} (p : M) (B : LocalSpin G 0 r p),
      supertrace G p 1 = density B.Q B.s ∧
      density B.Q B.s = ∑ i, if B.s i then (1:ℂ) else -1

end IndexGeometry.GEO12.SupertraceDensity
