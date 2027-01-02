import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_04

noncomputable section
namespace IndexGeometry.GEO12.C01_05
open ExpandedFA.Fredholm
variable {M : Manifold} {n : ℕ} (C : FirstOrderComplex M ℂ n) (A : C.Adjoints)

abbrev Degree (n : ℕ) (p : Fin 2) := {i : Fin n // i.val % 2 = p.val}
abbrev Forms (p : Fin 2) := ∀ i : Degree n p, (C.B i.val).sections

def extend (p : Fin 2) (f : Forms C p) : C.Total :=
  fun i => if h : i.val % 2 = p.val then f ⟨i,h⟩ else 0

def D (p q : Fin 2) (f : Forms C p) : Forms C q :=
  fun j => C.parityOperator A (extend C p f) j.val

abbrev Parts := ∀ i, Sobolev.Partition (C.B i) Set.univ
abbrev Scale (P : Parts C) (s : ℝ) := ∀ i, Sobolev.Scale.Model A.density (P i) s
abbrev Space {s : ℝ} {P : Parts C} (X : Scale C A P s) (p : Fin 2) :=
  ∀ i : Degree n p, (X i.val).V

def pair (ν : Sobolev.DensityMeasure A.density) (p : Fin 2) (f g : Forms C p) :=
  ∑ j : Degree n p, Sobolev.l2Pair ν (A.metric j.val) Set.univ (f j).val (g j).val

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {n : ℕ} (C : FirstOrderComplex M ℂ n), C.Elliptic →
  ∀ (A : C.Adjoints) (ν : Sobolev.DensityMeasure A.density) (P : Parts C),
  (∀ f g, pair C A ν 1 (D C A 0 1 f) g = pair C A ν 0 f (D C A 1 0 g)) ∧
  (∀ g, (∀ f, pair C A ν 1 (D C A 0 1 f) g = 0) ↔ D C A 1 0 g = 0) ∧
  ∀ (X : Scale C A P 1) (Y : Scale C A P 0),
  ∃ (a : ∀ i, (C.B i).sections →ₗ[ℂ] (X i).V)
    (b : ∀ i, (C.B i).sections →ₗ[ℂ] (Y i).V)
    (L : Space C A X 0 →L[ℂ] Space C A Y 1),
    (∀ i, C01_04.SmoothCoordinates ν (X i) (a i)) ∧
    (∀ i, C01_04.SmoothCoordinates ν (Y i) (b i)) ∧
    (∀ f : Forms C 0, L (fun i => a i.val (f i)) =
      fun j => b j.val (D C A 0 1 f j)) ∧
    ∃ hf : IsFredholm L, fredholmIndex L hf =
      ∑ i : Fin n, (-1 : ℤ) ^ i.val * (Module.finrank ℂ (C.harmonic A i) : ℤ)

end IndexGeometry.GEO12.C01_05
