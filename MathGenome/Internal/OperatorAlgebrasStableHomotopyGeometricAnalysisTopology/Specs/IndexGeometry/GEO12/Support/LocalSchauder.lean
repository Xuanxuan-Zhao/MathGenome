import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.FlatSchauder

noncomputable section
open Set
open scoped ENNReal
namespace IndexGeometry.GEO12.Localization
open Sobolev Parabolic.Systems Flat
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}

def uniformCost (G : Background E) (I : Set ℝ) (v : Path E) :=
  ∑ j, ∑ i, supCost (M := M) (domain E (G.atlas.center j) univ ×ˢ I)
    (fun p => component G.atlas (v p.2) j i p.1)

def slabEstimate : Prop :=
  ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V}
    (G : Background F) (α l L H T₀ : ℝ), 0 < T₀ → 0 ≤ H →
  ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → b - a ≤ T₀ →
  let I := Icc a b
  ∀ A : LinearData F, LinearSystem G I α l L A →
  coefficientNorm G.atlas I α A ≤ ENNReal.ofReal H →
  ∀ v ∈ Holder G.atlas I 2 α, ∀ f ∈ Holder G.atlas I 0 α,
  (∀ t ∈ I, timeDerivative I v t - linearOperator G A v t = f t) →
  holderNorm G.atlas I 2 α v ≤ ENNReal.ofReal C *
    (holderNorm G.atlas I 0 α f + holderNorm G.atlas I 2 α (fun _ => v a) +
      uniformCost G I v)

structure Coeff (N : Manifold) (V : Type) (m : ℕ) where
  A : Fn N (Mat N)
  B : Fn N (Ix N → Fin m → Fin m → V)
  C : Fn N (Fin m → Fin m → V)

variable {m : ℕ}
abbrev Unknown (N : Manifold) (V : Type) (m : ℕ) := Fin m → Fn N V

def solves (D : Set (X M)) (I : Set ℝ) (A : Coeff M K m) (v f : Unknown M K m) :=
  ∀ x ∈ D, ∀ t ∈ I, ∀ u,
    derivWithin (fun s => v u (x,s)) I t =
      (∑ i, ∑ j, A.A (x,t) i j • d2 (M := M) (fun y => v u (y,t)) x i j) +
      (∑ i, ∑ w, A.B (x,t) i u w * fderiv ℝ (fun y => v w (y,t)) x (Pi.single i 1)) +
      (∑ w, A.C (x,t) u w * v w (x,t)) + f u (x,t)

def controlled (D : Set (X M)) (I : Set ℝ) (k : ℕ) (α H : ℝ) (g : Fn M K) :=
  Regular (M := M) D I k g ∧ localNorm (M := M) D I k α g ≤ ENNReal.ofReal H

def bounds (D : Set (X M)) (I : Set ℝ) (k : ℕ) (α l L H : ℝ) (A : Coeff M K m) :=
  (∀ p ∈ D ×ˢ I, elliptic (M := M) l L (A.A p)) ∧
  (∀ i j, controlled (M := M) D I k α H (fun p => A.A p i j)) ∧
  (∀ i u w, controlled (M := M) D I k α H (fun p => A.B p i u w)) ∧
  (∀ u w, controlled (M := M) D I k α H (fun p => A.C p u w))

/-- k=0 is the basic estimate. Higher orders include a gain of regularity.
δ controls lateral and (only away from the initial slice) past margins. -/
def cylinderEstimate : Prop :=
  ∀ (N : Manifold) (V : Type) [RCLike V] (m k : ℕ) (α l L H T₀ : ℝ),
  0 < α → α < 1 → 0 < l → l ≤ L → 0 ≤ H → 0 < T₀ →
  ∃ C : ℝ, ∃ n : ℕ, 0 < C ∧
  ∀ (x : X N) (r R a b c δ : ℝ), 0 < r → δ ∈ Ioc 0 1 → r + δ ≤ R →
  a ≤ c → c < b → b - a ≤ T₀ → (c = a ∨ a + δ^2 ≤ c) →
  let D := Metric.ball x R
  let U := Metric.ball x r
  let I := Icc a b
  let J := Icc c b
  ∀ A : Coeff N V m, bounds D I k α l L H A →
  ∀ v f : Unknown N V m, solves (M := N) D I A v f →
  ∀ F S Z : ℝ, 0 ≤ F → 0 ≤ S → 0 ≤ Z →
  (∀ i, controlled (M := N) D I k α F (f i)) →
  (∀ i, Regular (M := N) D I 2 (v i) ∧ localNorm (M := N) D I 2 α (v i) < ⊤ ∧
    supCost (M := N) (D ×ˢ I) (v i) ≤ ENNReal.ofReal S) →
  (c = a → ∀ i, controlled (M := N) D I (k+2) α Z (fun p => v i (p.1,a))) →
  ∀ i, controlled (M := N) U J (k+2) α
    (C * (δ⁻¹)^n * (F + S + if c = a then Z else 0)) (v i)

end IndexGeometry.GEO12.Localization
