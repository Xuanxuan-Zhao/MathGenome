import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.MeanZeroPoincare
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.SlabPoincare

noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Specs.IndexGeometry.GEO12.WeakEmbedding
open P102.U4 P102.Sobolev

def euclidean : Prop :=
  SubcriticalEmbeddingsExpected.Zero ∧ SubcriticalEmbeddingsExpected.Lipschitz ∧
  IntegerEmbeddings.Expected.Critical ∧ IntegerEmbeddings.Expected.DimensionOne ∧
  IntegerEmbeddings.Expected.Finite ∧ IntegerEmbeddings.Expected.Infinity ∧
  Rellich.Expected.Lebesgue ∧ Extension.Expected.Extension ∧ Extension.Expected.Density ∧
  SlabPoincareExpected.Inequality ∧ MeanZeroPoincare.Expected.Inequality

def weakExtraction : Prop :=
  ∀ (d k : ℕ) (Ω : Opens (Space d)) (K : Type) [RCLike K]
    (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∀ u : ℕ → Sobolev K Ω k p, Bornology.IsBounded (range u) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v : Sobolev K Ω k p,
      ∀ L : Sobolev K Ω k p →L[K] K, Tendsto (fun n => L (u (σ n))) atTop (𝓝 (L v))

/-- The same constant works for all ranks and all scaled chart norms
with output distortion and inverse input distortion bounded by B. -/
def uniformSubcritical : Prop :=
  ∀ (m : ℕ), 2 ≤ m + 1 →
    ∀ (e : GraphPieces.Ambient m ≃ₗᵢ[ℝ] Space (m+1)) (Ω : Opens (Space (m+1))),
    Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient m)) →
    ∀ (p : ℝ≥0), 1 ≤ p → p < ((m+1 : ℕ) : ℝ≥0) →
    ∀ B : ℝ≥0, ∃ C : ℝ≥0, ∀ (K : Type) [RCLike K] [Fact (1 ≤ (p : ℝ≥0∞))]
      (r : ℕ) (u : Fin r → Sobolev K Ω 1 p) (input output : ℝ≥0∞),
    (∑ i, ENNReal.ofReal ‖u i‖) ≤ B * input →
    output ≤ B * ∑ i, eLpNorm (sobolevUnderlying (u i)) (criticalExponent (m+1) p)
      (volume.restrict (Ω : Set (Space (m+1)))) →
    output ≤ C * input

/-- A pointwise length varying continuously with the base parameter.
Positive homogeneity suffices for the argument. -/
def ContinuousLength {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S : Set B) (N : B → F → ℝ) : Prop :=
  ContinuousOn (fun z : B × F => N z.1 z.2) (S ×ˢ univ) ∧
    (∀ b ∈ S, ∀ v, v ≠ 0 → 0 < N b v) ∧
    ∀ b ∈ S, ∀ c : ℝ, 0 ≤ c → ∀ v, N b (c • v) = c * N b v

/-- On a fixed scaled domain the constant is uniform over a compact family
of densities and lengths on values and full first jets. This includes
metric lengths of values and Hilbert–Schmidt lengths of differentials. -/
def uniformScaled : Prop :=
  ∀ (m : ℕ), 2 ≤ m + 1 →
    ∀ (e : GraphPieces.Ambient m ≃ₗᵢ[ℝ] Space (m+1)) (Ω : Opens (Space (m+1))),
    Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient m)) →
    ∀ (p : ℝ≥0), 1 ≤ p → p < ((m+1 : ℕ) : ℝ≥0) →
    ∀ (K : Type) [RCLike K] [Fact (1 ≤ (p : ℝ≥0∞))] (r : ℕ)
      (I : Type) [TopologicalSpace I] [CompactSpace I],
    let S := (univ : Set I) ×ˢ closure (Ω : Set (Space (m+1)))
    ∀ (ρ : I × Space (m+1) → ℝ)
      (A : I × Space (m+1) → (Fin r → SobolevIndex (m+1) 1 → K) → ℝ)
      (B : I × Space (m+1) → (Fin r → K) → ℝ),
    ContinuousOn ρ S → (∀ z ∈ S, 0 < ρ z) → ContinuousLength S A → ContinuousLength S B →
    ∃ C : ℝ≥0, ∀ (t : I) (u : Fin r → Sobolev K Ω 1 p),
      let μ := (volume.restrict (Ω : Set (Space (m+1)))).withDensity
        (fun x => ENNReal.ofReal (ρ (t,x)))
      let input := fun x => A (t,x) (fun i α => sobolevDerivative (u i) α x)
      let output := fun x => B (t,x) (fun i => sobolevUnderlying (u i) x)
      MemLp input p μ ∧ MemLp output (criticalExponent (m+1) p) μ ∧
        eLpNorm output (criticalExponent (m+1) p) μ ≤ C * eLpNorm input p μ

def boundedPoincare : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (Ω : Opens (Space d)), Bornology.IsBounded (Ω : Set (Space d)) →
    ∃ C : ℝ≥0, ∀ (K : Type) [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
      ∀ u : SobolevZero K Ω 1 p, ‖sobolevUnderlying u.val‖ ≤
        (C : ℝ) * ‖SlabPoincareData.sobolevGradient u.val‖

/-- The same type of compact family can vary both the volume used
for the mean and the pointwise length of the weak differential. -/
def uniformPoincare : Prop :=
  ∀ (m : ℕ) (e : GraphPieces.Ambient m ≃ₗᵢ[ℝ] Space (m+1)) (Ω : Opens (Space (m+1))),
    Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient m)) →
    IsPreconnected (Ω : Set (Space (m+1))) →
    ∀ (K : Type) [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
    ∀ (I : Type) [TopologicalSpace I] [CompactSpace I],
    let S := (univ : Set I) ×ˢ closure (Ω : Set (Space (m+1)))
    ∀ (ρ : I × Space (m+1) → ℝ)
      (A : I × Space (m+1) → EuclideanSpace K (Fin (m+1)) → ℝ),
    ContinuousOn ρ S → (∀ z ∈ S, 0 < ρ z) → ContinuousLength S A →
    ∃ C : ℝ≥0, ∀ (t : I) (u : Sobolev K Ω 1 p),
      let ν := (volume.restrict (Ω : Set (Space (m+1)))).withDensity
        (fun x => ENNReal.ofReal (ρ (t,x)))
      let grad := fun x => A (t,x) (weakGradientOn u x)
      let avg := (ν.real univ)⁻¹ • ∫ x, sobolevUnderlying u x ∂ν
      MemLp grad p ν ∧
      (u ∈ sobolevZeroSubmodule K Ω 1 p →
        eLpNorm (sobolevUnderlying u) p ν ≤ C * eLpNorm grad p ν) ∧
      eLpNorm (fun x => sobolevUnderlying u x - avg) p ν ≤ C * eLpNorm grad p ν

end Specs.IndexGeometry.GEO12.WeakEmbedding

namespace Specs.IndexGeometry.GEO12.WeakEmbedding
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Sobolev

variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M}

def Represents (ν : DensityMeasure d) (u : Distribution E d univ) (v : Field E) :=
  MeasSection ν univ v ∧ ∀ f, Test E univ f → u.act f = regularAction ν univ v f

def compactEmbedding : Prop :=
  ∀ (M : Manifold) [CompactSpace M] (K : Type) [RCLike K] (E : SmoothBundle M K)
    (d : PositiveDensity M) (ν : DensityMeasure d) (P : Partition E univ)
    (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → q < ⊤ →
    ((1 < p ∧ p < M.dim ∧ q = M.dim * p / (M.dim - p)) ∨ p = M.dim) →
    ∃ C : ℝ≥0, ∀ u : Distribution E d univ, u ∈ W P 1 p →
      u ∈ W P 0 q ∧ wNorm d P 0 q u.act ≤ C * wNorm d P 1 p u.act ∧
      ∃ v, Represents ν u v

def compactMorrey : Prop :=
  ∀ (M : Manifold) [CompactSpace M] (K : Type) [RCLike K] (E : SmoothBundle M K)
    (d : PositiveDensity M) (ν : DensityMeasure d) (P : Partition E univ)
    (p : ℝ≥0∞), 1 ≤ p → (M.dim : ℝ≥0∞) < p →
    let α := if p = ⊤ then 1 else 1 - M.dim / p.toReal
    ∃ C : ℝ≥0, ∀ u : Distribution E d univ, u ∈ W P 1 p →
      ∃ v ∈ Holder P 0 α, Represents ν u v ∧
        holderNorm P 0 α v ≤ C * wNorm d P 1 p u.act

def compactDensity : Prop :=
  ∀ (M : Manifold) [CompactSpace M] (K : Type) [RCLike K] (E : SmoothBundle M K)
    (d : PositiveDensity M) (ν : DensityMeasure d) (P : Partition E univ)
    (p : ℝ≥0∞), 1 ≤ p → p < ⊤ →
    ∀ u : Distribution E d univ, u ∈ W P 1 p →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ v : Field E, E.SectionOn univ v ∧
      wNorm d P 1 p (u.act - regularAction ν univ v) < ε

def compactRellich : Prop :=
  ∀ (M : Manifold) [CompactSpace M] (K : Type) [RCLike K] (E : SmoothBundle M K)
    (d : PositiveDensity M) (P : Partition E univ) (p : ℝ≥0∞), 1 ≤ p → p < ⊤ →
    ∀ u : ℕ → Distribution E d univ, (∀ n, u n ∈ W P 1 p) →
    (∃ B : ℝ≥0, ∀ n, wNorm d P 1 p (u n).act ≤ B) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v : Distribution E d univ, v ∈ W P 0 p ∧
      Tendsto (fun n => wNorm d P 0 p ((u (σ n)).act - v.act)) atTop (𝓝 0) ∧
      (1 < p → v ∈ W P 1 p ∧
        ∀ L : Action E →ₗ[K] K,
          (∃ C : ℝ≥0, ∀ w : Distribution E d univ, w ∈ W P 1 p →
            ENNReal.ofReal ‖L w.act‖ ≤ C * wNorm d P 1 p w.act) →
          Tendsto (fun n => L (u (σ n)).act) atTop (𝓝 (L v.act)))

end Specs.IndexGeometry.GEO12.WeakEmbedding
