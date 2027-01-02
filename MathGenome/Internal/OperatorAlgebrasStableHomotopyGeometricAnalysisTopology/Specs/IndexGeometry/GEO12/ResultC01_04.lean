import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EllipticRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Fredholm
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace IndexGeometry.GEO12.C01_04
open Psi Sobolev.Scale ExpandedFA.Fredholm
variable {M : Manifold} {D T : SmoothBundle M ℂ} {d : PositiveDensity M}
  {B : Sobolev.Partition T Set.univ} {s : ℝ}

/-- The weak equation P* v = 0, tested on all smooth sections. -/
def Null (ν : Sobolev.DensityMeasure d) (g : T.Metric) (P : Action D T)
    (v : T.sections) : Prop :=
  ∀ f, Sobolev.l2Pair ν g Set.univ (P f).val v.val = 0

def ON (ν : Sobolev.DensityMeasure d) (g : T.Metric) (K : Submodule ℂ T.sections)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ K) : Prop :=
  ∀ i j, Sobolev.l2Pair ν g Set.univ (b i).val.val (b j).val.val =
    if i = j then 1 else 0

def SmoothCoordinates (ν : Sobolev.DensityMeasure d) (Y : Sobolev.Scale.Model d B s)
    (j : T.sections →ₗ[ℂ] Y.V) : Prop :=
  Function.Injective j ∧ DenseRange j ∧
  ∀ (f : T.sections) y, Regular ν f.val (Y.e.symm y).val ↔ j f = y

def result : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {m : ℝ} {P : Action D T}, Elliptic m P →
  ∀ {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d) (h : D.Metric) (g : T.Metric)
    (A : Sobolev.Partition D Set.univ) (B : Sobolev.Partition T Set.univ),
  (∀ u, ∃! v, DistributionGraph ν A B m P u v) ∧
  (∀ s : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ u v, DistributionGraph ν A B m P u v →
    v ∈ Sobolev.H B s → u ∈ Sobolev.H A (s+m) ∧
      (Sobolev.hNorm A (s+m) u).toReal ≤ C *
        ((Sobolev.hNorm B s v).toReal + (Sobolev.hNorm A (s+m-1) u).toReal)) ∧
  ∃ K : Submodule ℂ T.sections, (∀ v, v ∈ K ↔ Null ν g P v) ∧
    FiniteDimensional ℂ K ∧ FiniteDimensional ℂ (LinearMap.ker P) ∧
    (∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ K), ON ν g K b) ∧
    ∀ (s : ℝ) (X : Sobolev.Scale.Model d A (s+m)) (Y : Sobolev.Scale.Model d B s) (Z : Sobolev.Scale.Model d B (-s)),
    ∃ (i : D.sections →ₗ[ℂ] X.V) (j : T.sections →ₗ[ℂ] Y.V)
      (k : T.sections →ₗ[ℂ] Z.V) (U : Z.V ≃L[ℂ] Y.V) (L : X.V →L[ℂ] Y.V),
    SmoothCoordinates ν X i ∧ SmoothCoordinates ν Y j ∧ SmoothCoordinates ν Z k ∧
    (∀ (f v : T.sections), inner ℂ (U (k v)) (j f) = Sobolev.l2Pair ν g Set.univ f.val v.val) ∧
    ExtendsAction ν X Y P L ∧ ∃ hf : IsFredholm L,
    (∃ e : LinearMap.ker P ≃ₗ[ℂ] L.ker, ∀ f, (e f).val = i f.val) ∧
    (∀ z, (∀ x, inner ℂ (U z) (L x) = 0) ↔ ∃ v : K, k v.val = z) ∧
    (∃ e : (Y.V ⧸ L.range) ≃ₗ[ℂ] K, ∀ n (b : Module.Basis (Fin n) ℂ K), ON ν g K b →
      ∀ y, e (L.range.mkQ y) = ∑ a, inner ℂ (U (k (b a).val)) y • b a) ∧
    fredholmIndex L hf = (Module.finrank ℂ (LinearMap.ker P) : ℤ) - Module.finrank ℂ K
end IndexGeometry.GEO12.C01_04
