import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC02_01

noncomputable section
namespace IndexGeometry.GEO12.C02_02
open Operators C01_05 C01_04 Realization
variable {M : Manifold} {n : ℕ} (C : FirstOrderComplex M ℂ n) (A : C.Adjoints)

def representatives (i : Fin n) : Prop :=
  ∀ f ∈ C.cycles i, ∃! h, h ∈ C.harmonic A i ∧
    f - h ∈ LinearMap.range (block C.d (prev i) i)

def splitting (ν : Sobolev.DensityMeasure A.density) {P : Parts C}
    (X : Scale C A P 1) (Y : Scale C A P 0) (i : Fin n)
    (g p : Module.End ℂ (C.B i).sections) : Prop :=
  ∃ (e : (Y i).V ≃L[ℂ] (Y i).V) (j : (C.B i).sections →ₗ[ℂ] (Y i).V)
    (a : (C.B (prev i)).sections →ₗ[ℂ] (X (prev i)).V)
    (b : (C.B (nextDeg i)).sections →ₗ[ℂ] (X (nextDeg i)).V)
    (D : (X (prev i)).V →L[ℂ] (Y i).V) (S : (X (nextDeg i)).V →L[ℂ] (Y i).V),
    L2Coordinates ν (A.metric i) (Y i) e j ∧
    SmoothCoordinates ν (X (prev i)) a ∧ SmoothCoordinates ν (X (nextDeg i)) b ∧
    (∀ f, D (a f) = j (block C.d (prev i) i f)) ∧
    (∀ f, S (b f) = j (C.adjointBlock A i (nextDeg i) f)) ∧
    (∀ h ∈ C.harmonic A i, ∀ x, inner ℂ (D x) (j h) = 0) ∧
    (∀ h ∈ C.harmonic A i, ∀ y, inner ℂ (S y) (j h) = 0) ∧
    (∀ x y, inner ℂ (D x) (S y) = 0) ∧
    (∀ z, ∃ h ∈ C.harmonic A i, ∃ x y, z = j h + D x + S y) ∧
    IsClosed (Set.range D) ∧ IsClosed (Set.range S) ∧
    (∀ f, p f ∈ C.harmonic A i) ∧
    (∀ h ∈ C.harmonic A i, g h = 0) ∧
    (∀ f, g (C.laplacian A i f) = f - p f) ∧
    ∀ f, f = p f + block C.d (prev i) i (C.adjointBlock A (prev i) i (g f)) +
      C.adjointBlock A i (nextDeg i) (block C.d i (nextDeg i) (g f))

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {n : ℕ} (C : FirstOrderComplex M ℂ n), C.Elliptic →
  ∀ (A : C.Adjoints) (ν : Sobolev.DensityMeasure A.density) (P : Parts C)
    (X : Scale C A P 1) (Y : Scale C A P 0),
  ∃ g p : ∀ i, Module.End ℂ (C.B i).sections, ∀ i,
    splitting C A ν X Y i (g i) (p i) ∧
    (∀ f, block C.d i (nextDeg i) (g i f) = g (nextDeg i) (block C.d i (nextDeg i) f)) ∧
    representatives C A i

end IndexGeometry.GEO12.C02_02
