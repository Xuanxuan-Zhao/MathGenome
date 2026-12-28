import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Minimax

namespace FourVolumeAnalysis.AN17.MinimaxSpec

universe u v

def completeFixedBoundary : Prop :=
  ∀ {K : Type u} {X : Type v} [MetricSpace K] [MetricSpace X] [CompactSpace K]
    [CompleteSpace X] (B : Set K) (g : C(↥B, X)), CompleteSpace (FixedBoundary B g)

def continuousMaximum : Prop :=
  ∀ {K : Type u} {X : Type v} [MetricSpace K] [MetricSpace X] [CompactSpace K]
    [Nonempty K] {B : Set K} {g : C(↥B, X)} {J : X → ℝ}, Continuous J →
    Continuous (maxEnergy (B := B) (g := g) J)

def finiteLevel : Prop :=
  ∀ {K : Type u} {X : Type v} [MetricSpace K] [MetricSpace X] [CompactSpace K]
    {B : Set K} {g : C(↥B, X)} {J : X → ℝ}, Continuous J → B.Nonempty →
    Nonempty (FixedBoundary B g) →
    IsGLB (Set.range (maxEnergy (B := B) (g := g) J)) (minimaxLevel J B g) ∧
    ∀ b : B, J (g b) ≤ minimaxLevel J B g

def nearOptimalMap : Prop :=
  ∀ {K : Type u} {X : Type v} [MetricSpace K] [MetricSpace X] [CompactSpace K]
    [CompleteSpace X] {B : Set K} {g : C(↥B, X)} {J : X → ℝ}, Continuous J →
    B.Nonempty → Nonempty (FixedBoundary B g) → ∀ ε : ℝ, 0 < ε →
    ∃ γ : FixedBoundary B g, minimaxLevel J B g ≤ maxEnergy J γ ∧
      maxEnergy J γ ≤ minimaxLevel J B g + ε ∧
      ∀ η : FixedBoundary B g, maxEnergy J γ - ε * dist η γ ≤ maxEnergy J η

end FourVolumeAnalysis.AN17.MinimaxSpec
