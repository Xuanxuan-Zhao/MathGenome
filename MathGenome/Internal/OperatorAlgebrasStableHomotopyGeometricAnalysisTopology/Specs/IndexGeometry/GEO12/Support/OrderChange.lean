import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry

noncomputable section
namespace IndexGeometry.GEO12.OrderChange
open Psi Sobolev.Scale ExpandedFA.Fredholm C01_04
variable {M : Manifold} {D : SmoothBundle M ℂ} {d : PositiveDensity M}

def radial (g : RiemannianMetric M) (D : SmoothBundle M ℂ) (r : ℝ) : Symbol D D :=
  fun x ξ => ((Real.sqrt (ξ (Geometry.sharp g x ξ)) ^ r : ℝ) : ℂ) • LinearMap.id

def Symmetric (ν : Sobolev.DensityMeasure d) (h : D.Metric) (Q : Action D D) :=
  ∀ u v, Sobolev.l2Pair ν h Set.univ (Q u).val v.val =
    Sobolev.l2Pair ν h Set.univ u.val (Q v).val

/-- Arbitrarily many derivatives gained, starting at any negative order. -/
def Regularizing (ν : Sobolev.DensityMeasure d) (A : Sobolev.Partition D Set.univ)
    (R : Action D D) :=
  ∀ {s t : ℝ} (X : Sobolev.Scale.Model d A s) (Y : Sobolev.Scale.Model d A t),
    ∃ L, ExtendsAction ν X Y R L

namespace Spec

def quantization : Prop := ∀ {M : Manifold}, Closed M → ∀ (D : SmoothBundle M ℂ)
    (g : RiemannianMetric M) {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    (h : D.Metric) (r : ℝ), ∃ Q : Action D D,
    PrincipalSymbol r Q (radial g D r) ∧ Elliptic r Q ∧ Symmetric ν h Q

def correction : Prop := ∀ {M : Manifold}, Closed M → ∀ {D : SmoothBundle M ℂ}
    {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d) (h : D.Metric)
    (A : Sobolev.Partition D Set.univ) {r : ℝ} {Q : Action D D},
    Elliptic r Q → Symmetric ν h Q →
    (∀ v, Null ν h Q v ↔ v ∈ LinearMap.ker Q) ∧
    FiniteDimensional ℂ (LinearMap.ker Q) ∧
    ∃ (J R G : Action D D),
      (∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (LinearMap.ker Q)), ON ν h _ b ∧
        ∀ f, J f = ∑ i, Sobolev.l2Pair ν h Set.univ f.val (b i).val.val • (b i).val) ∧
      Regularizing ν A J ∧ HasOrder (-r) G ∧
      Smoothing (Q.comp G - LinearMap.id) ∧ Smoothing (G.comp Q - LinearMap.id) ∧
      Regularizing ν A (R - G) ∧
      ∀ (s : ℝ) (X : Sobolev.Scale.Model d A (s+r)) (Y : Sobolev.Scale.Model d A s),
        (∃ L, ExtendsAction ν X Y Q L ∧ ∃ hf : IsFredholm L, fredholmIndex L hf = 0) ∧
        ∃ e : X.V ≃L[ℂ] Y.V, ExtendsAction ν X Y (Q + J) e.toContinuousLinearMap ∧
          ExtendsAction ν Y X R e.symm.toContinuousLinearMap

def classicalCorrection : Prop := ∀ {M : Manifold}, Closed M → ∀ {D : SmoothBundle M ℂ}
    {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d) (h : D.Metric)
    (A : Sobolev.Partition D Set.univ) {r : ℝ} {Q : Action D D},
    Elliptic r Q → Symmetric ν h Q →
    (∀ v, Null ν h Q v ↔ v ∈ LinearMap.ker Q) ∧
    FiniteDimensional ℂ (LinearMap.ker Q) ∧
    ∃ (J R G : Action D D),
      (∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (LinearMap.ker Q)), ON ν h _ b ∧
        ∀ f, J f = ∑ i, Sobolev.l2Pair ν h Set.univ f.val (b i).val.val • (b i).val) ∧
      Regularizing ν A J ∧ HasOrder (-r) G ∧ IsClassical (-r) G ∧
      Smoothing (Q.comp G - LinearMap.id) ∧ Smoothing (G.comp Q - LinearMap.id) ∧
      Regularizing ν A (R - G) ∧ Smoothing (R - G) ∧
      ∀ (s : ℝ) (X : Sobolev.Scale.Model d A (s+r)) (Y : Sobolev.Scale.Model d A s),
        (∃ L, ExtendsAction ν X Y Q L ∧ ∃ hf : IsFredholm L, fredholmIndex L hf = 0) ∧
        ∃ e : X.V ≃L[ℂ] Y.V, ExtendsAction ν X Y (Q + J) e.toContinuousLinearMap ∧
          ExtendsAction ν Y X R e.symm.toContinuousLinearMap

def composition : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    (g : RiemannianMetric M) {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    (h : D.Metric) {A : Sobolev.Partition D Set.univ} {B : Sobolev.Partition T Set.univ}
    {m r : ℝ} {Q : Action D D} {P : Action D T} {σ : Symbol D T},
    PrincipalSymbol r Q (radial g D r) → Elliptic r Q → Symmetric ν h Q →
    PrincipalSymbol m P σ → Elliptic m P →
    (∃ τ, PrincipalSymbol (m+r) (P.comp Q) τ ∧
      ∀ x (ξ : Cotangent M x), ξ (Geometry.sharp g x ξ) = 1 → τ x ξ = σ x ξ) ∧
    ∀ (s : ℝ) (X : Sobolev.Scale.Model d A (s+m+r)) (Y : Sobolev.Scale.Model d A (s+m))
      (Z : Sobolev.Scale.Model d B s),
      ∃ (U : X.V →L[ℂ] Y.V) (V : Y.V →L[ℂ] Z.V),
        ExtendsAction ν X Y Q U ∧ ExtendsAction ν Y Z P V ∧
        ExtendsAction ν X Z (P.comp Q) (V.comp U) ∧
        ∃ (_ : IsFredholm U) (hv : IsFredholm V) (hw : IsFredholm (V.comp U)),
          fredholmIndex (V.comp U) hw = fredholmIndex V hv
end Spec
end IndexGeometry.GEO12.OrderChange
