import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CalkinSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantIndex

noncomputable section
namespace IndexGeometry.GEO12.LimitFredholm
open Psi Sobolev.Scale CalkinSymbol ExpandedFA.Fredholm Filter Set MeasureTheory
open scoped Topology

variable {M : Manifold} {D T : SmoothBundle M ℂ} {d : PositiveDensity M}
  {ν : Sobolev.DensityMeasure d} {g : RiemannianMetric M}

/-- Inversion in the algebra of continuous cosphere symbols. -/
def Inverse (g : RiemannianMetric M) (σ : Symbol D T) (τ : Symbol T D) : Prop :=
  OnSphere g τ ∧ ∀ x (ξ : Cotangent M x), ξ (Geometry.sharp g x ξ) = 1 →
    (τ x ξ).comp (σ x ξ) = LinearMap.id ∧ (σ x ξ).comp (τ x ξ) = LinearMap.id

def Spec.lift : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d} {g : RiemannianMetric M}
    {s t : ℝ} (X : Level ν g D s) (Y : Level ν g T t)
    {σ τ L}, Quantized X Y σ L → Inverse g σ τ →
    (∃ K, Quantized Y X τ K ∧ IsCompactOperator (K.comp L - ContinuousLinearMap.id ℂ X.V) ∧
      IsCompactOperator (L.comp K - ContinuousLinearMap.id ℂ Y.V)) ∧ IsFredholm L

def Spec.limit : Prop := ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
    {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d) (g : RiemannianMetric M)
    (h : D.Metric) (k : T.Metric) (m : ℝ)
    (A : Sobolev.Partition D univ) (B : Sobolev.Partition T univ)
    (X : ∀ s : ℝ, Sobolev.Scale.Model d A (s+m)) (Y : ∀ s : ℝ, Sobolev.Scale.Model d B s)
    (P : ℕ → Action D T) (ρ : ℕ → Symbol D T) (σ : Symbol D T),
    (∀ n, PrincipalSymbol m (P n) (ρ n)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Bound g h k (ρ n - σ) ε) →
    (∃ τ, Inverse g σ τ) →
    ∀ (U : ∀ s, ℕ → (X s).V →L[ℂ] (Y s).V) (L : ∀ s, (X s).V →L[ℂ] (Y s).V),
    (∀ s n, ExtendsAction ν (X s) (Y s) (P n) (U s n)) →
    (∀ s, Tendsto (U s) atTop (𝓝 (L s))) →
    (∀ᶠ n in atTop, Elliptic m (P n)) ∧
    ∃ i : ℤ, ∀ s, ∃ hf : IsFredholm (L s), fredholmIndex (L s) hf = i ∧
      (∀ᶠ n in atTop, ∃ hn : IsFredholm (U s n), fredholmIndex (U s n) hn = i) ∧
      (∀ x, L s x = 0 → ∃ f : D.sections, Regular ν f.val ((X s).e.symm x).val) ∧
      (∀ y, (L s).adjoint y = 0 → ∃ v : T.sections, ∀ (f : T.sections) z,
        Regular ν f.val ((Y s).e.symm z).val →
        inner ℂ y z = Sobolev.l2Pair ν k univ f.val v.val)

/-- Applicable also in any equivalent invariant Sobolev norms. Compare high to low
order by the two inclusion maps. -/
def Spec.compare : Prop := ∀ {G E F H K : Type} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : Equivariant.Action G E) (B : Equivariant.Action G F)
    (C : Equivariant.Action G H) (D : Equivariant.Action G K)
    (T : E →L[ℂ] F) (S : H →L[ℂ] K) (ht : IsFredholm T) (hs : IsFredholm S)
    (et : Equivariant.Intertwines A B T) (es : Equivariant.Intertwines C D S)
    (a : E →L[ℂ] H) (b : F →L[ℂ] K),
    Equivariant.Intertwines A C a → Equivariant.Intertwines B D b →
    Function.Injective a → DenseRange b → S.comp a = b.comp T →
    fredholmIndex T ht = fredholmIndex S hs →
    Equivariant.index A B T ht et = Equivariant.index C D S hs es

def Spec.average : Prop := ∀ {G E F : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : Equivariant.Action G E) (B : Equivariant.Action G F),
    Continuous (fun p : G × E => A p.1 p.2) → Continuous (fun p : G × F => B p.1 p.2) →
    ∀ (L : E →L[ℂ] F) (hf : IsFredholm L) (e : Equivariant.Intertwines A B L)
      (U : ℕ → E →L[ℂ] F), Tendsto U atTop (𝓝 L) →
    ∃ V : ℕ → E →L[ℂ] F, (∀ n x, V n x = ∫ g, Equivariant.orbit A B (U n) g x ∂μ) ∧
      (∀ n, ‖V n - L‖ ≤ ‖U n - L‖) ∧ Tendsto V atTop (𝓝 L) ∧
      ∀ᶠ n in atTop, ∃ (hn : IsFredholm (V n)) (en : Equivariant.Intertwines A B (V n)),
        Equivariant.index A B (V n) hn en = Equivariant.index A B L hf e
end IndexGeometry.GEO12.LimitFredholm
