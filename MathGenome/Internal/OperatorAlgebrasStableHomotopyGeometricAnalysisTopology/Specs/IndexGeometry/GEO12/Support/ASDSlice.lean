import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDComplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeBundleAtlas

noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : Presentation B p)

abbrev Forms := Fin P.n → I → Coeff Ω p r 1
abbrev Maps := Fin P.n → Coeff Ω p r 2
abbrev Data := Fin P.n → Field r (DomainLp ℂ Ω p)
abbrev μ := volume.restrict (Ω : Set X)

def Background (A : ASD.Loc M r 1) (a : Forms P) :=
  Connections P.pieces a ∧ ∀ i k, ∀ᵐ x ∂μ,
    value (a i k) x = part (A (P.patch i).frame) ((P.patch i).param x)
      (mfderiv 𝓘(ℝ,X) M.model (P.patch i).param x (coordinateVector 4 k))

def metric (g : RiemannianMetric M) (i : Fin P.n) (x : X) : Matrix I I ℝ :=
  let f := (P.patch i).param
  let e := fun j => mfderiv 𝓘(ℝ,X) M.model f x (coordinateVector 4 j)
  Matrix.of fun j k => g.g (f x) (e j) (e k)

def LogSection (u : Maps P) :=
  (∀ i, ∀ᵐ x ∂μ, value (u i) x ∈ G.lie) ∧
    ∀ i j, ∀ d ∈ P.pieces i j, d.intertwines (u i) (u j)

def cov (a : Forms P) (u : Maps P) (i : Fin P.n) (k : I) (x : X) : Mat r :=
  Matrix.of (fun s t => sobolevDerivative (u i s t) (⟨{k}, by simp⟩ : SobolevIndex 4 2) x) +
    (value (a i k) x * value (u i) x - value (u i) x * value (a i k) x)

def Parallel (a : Forms P) (u : Maps P) :=
  ∀ i k, ∀ᵐ x ∂μ, cov P a u i k x = 0

/-- Integrate on the first patch containing each point. -/
def Perp (g : RiemannianMetric M) (a : Forms P) (f : Fin P.n → X → Mat r) :=
  ∀ u, LogSection P u → Parallel P a u →
    (∑ i : Fin P.n, ∫ x in {x ∈ (Ω : Set X) | ∀ j < i,
        (P.patch i).param x ∉ (P.patch j).region},
      Real.sqrt (metric P g i x).det * G.inner (f i x) (value (u i) x)) = 0

def readData (z : Data P) (i : Fin P.n) (x : X) : Mat r :=
  Matrix.of fun s t => (z i s t : X → ℂ) x

def Target (g : RiemannianMetric M) (a : Forms P) (z : Data P) :=
  (∀ i, ∀ᵐ x ∂μ, readData P z i x ∈ G.lie) ∧
  (∀ i j, ∀ d ∈ P.pieces i j, ∀ᵐ x ∂volume.restrict (d.V : Set X),
    readData P z i (d.c.toFun x) * value d.t x = value d.t x * readData P z j x) ∧
  Perp P g a (readData P z)

/-- Weak formal adjoint tested against all compactly supported local sections. -/
def Adjoint (g : RiemannianMetric M) (a b : Forms P) (z : Data P) :=
  ∀ i, ∀ φ, GaugeSpaces.Test Ω G φ → vanishes Ω fun x =>
    let m := metric P g i x
    Real.sqrt m.det * ((∑ j, ∑ k, m⁻¹ j k *
      G.inner (value (b i j) x) (covTest (a i) φ k x)) - G.inner (readData P z i x) (φ x))

def Transports (a b : Forms P) (u : Maps P) :=
  Gauges P.pieces u ∧ ∀ i, Acts (a i) (u i) (b i)

def StrongLimits (a : Forms P) :=
  ∀ (b c : ℕ → Forms P) (u : ℕ → Maps P),
    Tendsto b atTop (𝓝 a) → Tendsto c atTop (𝓝 a) →
    (∀ j, Connections P.pieces (b j) ∧ Connections P.pieces (c j) ∧
      Transports P (b j) (c j) (u j)) →
    ∃ (v : Maps P) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 v) ∧
      Transports P a a v ∧ Parallel P a v

structure Model (g : RiemannianMetric M) (a : Forms P) where
  C : Submodule ℝ (Forms P)
  L : Submodule ℝ (Maps P)
  Y : Submodule ℝ (Data P)
  closedC : IsClosed (C : Set (Forms P))
  closedL : IsClosed (L : Set (Maps P))
  closedY : IsClosed (Y : Set (Data P))
  forms : ∀ b, b ∈ C ↔ Connections P.pieces (a + b)
  logs : ∀ u, u ∈ L ↔ LogSection P u ∧ Perp P g a (fun i => value (u i))
  data : ∀ z, z ∈ Y ↔ Target P g a z
  D : L →L[ℝ] C
  S : C →L[ℝ] Y
  derivative : ∀ u i k, ∀ᵐ x ∂μ, value ((D u).val i k) x = cov P a u.val i k x
  adjoint : ∀ b, Adjoint P g a b.val (S b).val
  inverse : (S.comp D).IsInvertible
  E : L → Maps P
  T : C × L → C
  expSmooth : ContDiff ℝ ∞ E
  expValue : ∀ u i, ∀ᵐ x ∂μ, value (E u i) x = NormedSpace.exp (value (u.val i) x)
  action : ∀ᶠ z in 𝓝 (0 : C × L), Transports P (a + z.1.val) (a + (T z).val) (E z.2)
  identity : ∀ b, T (b,0) = b
  smooth : ContDiff ℝ ∞ T
  linearization : (fderiv ℝ T 0).comp (.inr ℝ C L) = D

variable {g : RiemannianMetric M} {a : Forms P} (m : Model P g a)
def Slice :=
  ∃ l : m.C → m.L, l 0 = 0 ∧ (∀ᶠ b in 𝓝 0, ContDiffAt ℝ ∞ l b) ∧
    (∀ᶠ b in 𝓝 0, m.S (m.T (b,l b)) = 0 ∧
      Transports P (a + b.val) (a + (m.T (b,l b)).val) (m.E (l b))) ∧
    ∀ᶠ z in 𝓝 (0 : m.C × m.L), m.S (m.T z) = 0 ↔ l z.1 = z.2

def LocalQuotient :=
  ∀ᶠ z in 𝓝 (0 : m.C × m.C), m.S z.1 = 0 → m.S z.2 = 0 →
    ∀ u, Transports P (a + z.1.val) (a + z.2.val) u → Transports P a a u

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : ASD.Loc M r 1), ASD.AntiSelfDual B g o dim A →
    ∀ (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
    ∃ (P : Presentation B q) (a : Forms P), Background P A a ∧ StrongLimits P a ∧
      ∃ m : Model P g a, Slice P m ∧ LocalQuotient P m
end IndexGeometry.GEO12.ASDSlice
