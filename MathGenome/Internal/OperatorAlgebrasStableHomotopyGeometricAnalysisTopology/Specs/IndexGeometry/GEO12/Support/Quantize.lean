import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SobolevScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.WeightedMapping

noncomputable section
open scoped ContDiff
open Set MeasureTheory TopologicalSpace JointExpansions.AN19
namespace IndexGeometry.GEO12.Psi
open Sobolev.Scale
variable {M : Manifold} {D T : SmoothBundle M ℂ}
  {d : IndexGeometry.GEO12.PositiveDensity M} {A : Sobolev.Partition D univ}
  {B : Sobolev.Partition T univ} {s t : ℝ}

def ExtendsAction (ν : Sobolev.DensityMeasure d) (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d B t)
    (P : Action D T) (L : X.V →L[ℂ] Y.V) : Prop :=
  ∀ (f : D.sections) (x : X.V), Regular ν f.val (X.e.symm x).val →
    Regular ν (P f).val (Y.e.symm (L x)).val

def HomogeneousSymbol (m : ℝ) (σ : Symbol D T) : Prop :=
  ∃ (C : Presentation D T) (a : BundleCalculus.Field C.atlas T.rank D.rank),
    BundleCalculus.Symbol C.src C.dst m a ∧ Represents C a σ

def SmoothPath (m : ℝ) (σ : ℝ → Symbol D T) : Prop :=
  ∃ (C : Presentation D T) (a : ℝ → BundleCalculus.Field C.atlas T.rank D.rank),
    (∀ t ∈ Icc (0:ℝ) 1, BundleCalculus.Symbol C.src C.dst m (a t) ∧ Represents C (a t) (σ t)) ∧
    ∀ i u v, ContDiffOn ℝ ∞ (fun z : ℝ × E M.dim × E M.dim => a z.1 i z.2 u v)
      (Icc 0 1 ×ˢ ((patch C.atlas i : Set _) ×ˢ {ξ | ξ ≠ 0}))

def BaseBound {n : ℕ} (K : Set (E n)) (N : ℕ) (B m : ℝ) (a : Sym n) :=
  ∀ x ∈ K, ∀ ξ, ∀ α : MI n, Bookkeeping.degree α ≤ N →
    ‖partials (coords α) (fun y => a (y,ξ)) x‖ ≤ B * rho ξ ^ m
end IndexGeometry.GEO12.Psi

namespace Specs.IndexGeometry.GEO12.Quantize
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Psi
open _root_.IndexGeometry.GEO12.Sobolev.Scale
abbrev Density := _root_.IndexGeometry.GEO12.PositiveDensity

def quantize : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {m : ℝ} {σ : Symbol D T}, HomogeneousSymbol m σ → ∃ P, PrincipalSymbol m P σ

def localized : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {m : ℝ} {σ : Symbol D T}, HomogeneousSymbol m σ → ∀ f g : M → ℂ,
  ScalarOn M univ f → ScalarOn M univ g →
  ∃ P : Action D T, PrincipalSymbol m P (fun x ξ => (f x * g x) • σ x ξ) ∧
    ∀ u, sectionSupport (P u) ⊆ tsupport f ∧
      (Disjoint (sectionSupport u) (tsupport g) → P u = 0)

def mapping : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {m : ℝ} {P : Action D T}, IsClassical m P → ∀ {d : Density M} (ν : Sobolev.DensityMeasure d)
  {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ} {s : ℝ}
  (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d B (s-m)),
  ∃ L, ExtendsAction ν X Y P L

def compact : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {P : Action D T} {d : Density M} (ν : Sobolev.DensityMeasure d)
  {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ} {s t : ℝ}
  (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d B t),
  (_root_.IndexGeometry.GEO12.Psi.Smoothing P ∨ ∃ m, IsClassical m P ∧ t < s-m) →
  ∃ L, ExtendsAction ν X Y P L ∧ IsCompactOperator L

def homotopy : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
  {m : ℝ} {σ : ℝ → Symbol D T}, SmoothPath m σ →
  ∃ P : ℝ → Action D T, (∀ t ∈ Icc (0:ℝ) 1, PrincipalSymbol m (P t) (σ t)) ∧
    ∀ {d : Density M} (ν : Sobolev.DensityMeasure d)
    {A : Sobolev.Partition D univ} {B : Sobolev.Partition T univ} {s : ℝ}
    (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d B (s-m)),
    ∃ L : ℝ → X.V →L[ℂ] Y.V, ContinuousOn L (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ExtendsAction ν X Y (P t) (L t)

def schur : Prop := ∀ (n : ℕ) (s m : ℝ) (K : Set (E n)), IsCompact K →
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (a : Sym n), ContDiff ℝ ∞ a →
    (∀ x ξ, x ∉ K → a (x,ξ) = 0) → ∀ B : ℝ, 0 ≤ B → BaseBound K N B m a →
    ∃ L : SobolevSpace n s → SobolevSpace n (s-m),
      (∀ u v w : SobolevSpace n s, ∀ c : ℂ, w.val = u.val + c • v.val →
        (L w).val = (L u).val + c • (L v).val) ∧
      (∀ u, sobolevNorm (L u) ≤ C * B * sobolevNorm u) ∧
      ∀ (φ : TestSpace (⊤ : Opens (E n))) (u : SobolevSpace n s),
        (∀ ψ, u.val ψ = testPairing φ ψ) →
        ∀ ψ : SchwartzTests n, Integrable (fun x => Op a φ x * ψ x) (euclideanVolume n) ∧
          (L u).val ψ = testPairing (Op a φ) ψ
end Specs.IndexGeometry.GEO12.Quantize
