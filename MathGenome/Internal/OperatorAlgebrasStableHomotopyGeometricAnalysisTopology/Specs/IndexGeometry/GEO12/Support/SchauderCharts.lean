import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalSchauder

noncomputable section
open Set
open scoped ENNReal
namespace IndexGeometry.GEO12.Localization
open Sobolev Parabolic.Systems Flat
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}

structure SchauderCover (G : Background E) where
  count : ℕ
  index : Fin count → Fin G.atlas.count
  center : Fin count → X M
  r : Fin count → ℝ
  R : Fin count → ℝ
  lower : Fin count → ℝ
  pos : ∀ j, 0 < r j
  margin : ∀ j, r j < R j
  lower_pos : ∀ j, 0 < lower j
  inside : ∀ j, Metric.closedBall (center j) (R j) ⊆
    domain E (G.atlas.center (index j)) univ
  cutoff : ∀ j, ∀ y ∈ Metric.closedBall (center j) (R j),
    lower j ≤ G.atlas.cut (index j) ((chart (G.atlas.center (index j))).symm y)
  covers : ∀ x : M, ∃ j, x ∈ patch E (G.atlas.center (index j)) ∧
    chart (G.atlas.center (index j)) x ∈ Metric.ball (center j) (r j)

variable {G : Background E}
def rawComponents (P : SchauderCover G) (v : Path E) (j : Fin P.count) :
    Unknown M K E.rank := fun i p =>
  let a := G.atlas.center (P.index j)
  let x := (chart a).symm p.1
  E.coord a x (v p.2 x) i

def coverExists : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V}
    (B : Background F), Nonempty (SchauderCover B)

def chartControl : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V}
    {B : Background F} (P : SchauderCover B) (α T₀ : ℝ),
  0 < α → α < 1 → 0 < T₀ → ∃ C : ℝ, 0 < C ∧
  ∀ a b : ℝ, a < b → b - a ≤ T₀ →
  let I := Icc a b
  ∀ k : ℕ, k = 0 ∨ k = 2 →
  ∀ v ∈ Holder B.atlas I k α, ∀ H : ℝ, 0 ≤ H →
  holderNorm B.atlas I k α v ≤ ENNReal.ofReal H →
  ∀ j i, controlled (M := N) (Metric.ball (P.center j) (P.R j)) I k α
    (C * H) (rawComponents P v j i)

def chartSup : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V}
    {B : Background F} (P : SchauderCover B),
  ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (v : Path F) j i,
    supCost (M := N) (Metric.ball (P.center j) (P.R j) ×ˢ I)
      (rawComponents P v j i) ≤ ENNReal.ofReal C * uniformCost B I v

def chartAssembly : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V}
    {B : Background F} (P : SchauderCover B) (α T₀ : ℝ),
  0 < α → α < 1 → 0 < T₀ → ∃ C : ℝ, 0 < C ∧
  ∀ a b : ℝ, a < b → b - a ≤ T₀ →
  let I := Icc a b
  ∀ v ∈ Holder B.atlas I 2 α, ∀ H : ℝ, 0 ≤ H →
  (∀ j i, controlled (M := N) (Metric.ball (P.center j) (P.r j)) I 2 α H
    (rawComponents P v j i)) →
  holderNorm B.atlas I 2 α v ≤ ENNReal.ofReal (C * H)

end IndexGeometry.GEO12.Localization
