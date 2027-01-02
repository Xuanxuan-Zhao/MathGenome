import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SchauderCharts

open Set Filter Topology
open scoped ENNReal
namespace IndexGeometry.GEO12.Localization.Higher
open Sobolev Parabolic.Systems Flat

def expected_outer : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    {G : Background E} (P : SchauderCover G) (m : ℕ) (α T : ℝ),
  0 < α → α < 1 → 0 < T → ∃ C : ℝ, 0 < C ∧
  ∀ a b : ℝ, a < b → b-a ≤ T →
  let I := Icc a b
  ∀ v ∈ Holder G.atlas I m α, ∀ B : ℝ, 0 ≤ B →
    holderNorm G.atlas I m α v ≤ ENNReal.ofReal B →
    ∀ j i, controlled (M := M) (Metric.ball (P.center j) (P.R j)) I m α
      (C * B) (rawComponents P v j i)

def expected_inner : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    {G : Background E} (P : SchauderCover G) (m : ℕ) (α T : ℝ),
  0 < α → α < 1 → 0 < T → ∃ C : ℝ, 0 < C ∧
  ∀ a b : ℝ, a < b → b-a ≤ T →
  let I := Icc a b
  ∀ (v : Path E) (B : ℝ), 0 ≤ B →
    (∀ j i, controlled (M := M) (Metric.ball (P.center j) (P.r j)) I m α
      B (rawComponents P v j i)) →
    v ∈ Holder G.atlas I m α ∧ holderNorm G.atlas I m α v ≤ ENNReal.ofReal (C * B)

def expected_inclusion : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (m l : ℕ), l ≤ m → ∀ α T : ℝ,
  0 < α → α < 1 → 0 < T → ∃ C : ℝ, 0 < C ∧
  ∀ a b : ℝ, a < b → b-a ≤ T →
  let I := Icc a b
  ∀ v ∈ Holder G.atlas I m α,
    v ∈ Holder G.atlas I l α ∧
    holderNorm G.atlas I l α v ≤ ENNReal.ofReal C * holderNorm G.atlas I m α v

def expected_smooth_iff : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (α a b : ℝ), 0 < α → α < 1 → a < b →
  ∀ v : Path E, SmoothPath (Icc a b) v ↔ ∀ m, v ∈ Holder G.atlas (Icc a b) m α

def expected_limit_mem : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (m : ℕ) (α a b B : ℝ), 0 < α → α < 1 → a < b → 0 ≤ B →
  let I := Icc a b
  ∀ {ι : Type} {L : Filter ι} [L.NeBot] (u : ι → Path E) (v : Path E),
    (∀ᶠ n in L, u n ∈ Holder G.atlas I m α ∧
      holderNorm G.atlas I m α (u n) ≤ ENNReal.ofReal B) →
    (∀ t ∈ I, ∀ x : M, Tendsto (fun n => E.coord x x (u n t x)) L
      (𝓝 (E.coord x x (v t x)))) →
    v ∈ Holder G.atlas I m α

end IndexGeometry.GEO12.Localization.Higher
