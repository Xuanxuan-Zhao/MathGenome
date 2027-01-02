import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_06

noncomputable section
open JointExpansions.AN19 Set MeasureTheory TopologicalSpace
open scoped ContDiff
namespace IndexGeometry.GEO12.LiftMeanCoordinate

def Joint {G X Y : Type} [TopologicalSpace G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (W : Set X) (f : G → X → Y) : Prop :=
  ∀ l : List X, ContinuousOn (fun p : G × X =>
    l.foldr (fun v h x => fderiv ℝ h x v) (f p.1) p.2) (univ ×ˢ W)

def Moves {n : ℕ} {U V : Opens (E n)} (F : E n → E n) (a : E n → ℂ)
    (v : TestSpace V) (w : TestSpace U) : Prop :=
  (∀ x ∈ V, w (F x) = a x * v x) ∧ ∀ y ∉ F '' (V : Set _), w y = 0

def Spec.averageChange : Prop :=
  ∀ {n : ℕ} {U V : Opens (E n)} (L : Kernel U) (d d₁ : Sym n),
    IsClassicalPsi 1 L → HasLeftSymbol 1 L d → ClassicalSymbol U 1 d →
    PrincipalHomogeneous U 1 d d₁ →
    ∀ {G : Type} [TopologicalSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
      (F : G → E n → E n) (c b : G → E n → ℂ),
    (∀ g, Coordinate.Patch V (F g)) → (∀ g, MapsTo (F g) V U) →
    (∀ g, InjOn (F g) V) →
    (∀ g, ContDiffOn ℝ ∞ (c g) V) → (∀ g, ContDiffOn ℝ ∞ (b g) V) →
    Joint V F → Joint V c → Joint V b →
    ∃ N : Kernel V, IsClassicalPsi 1 N ∧
      (∀ v u : TestSpace V, ∃ v' u' : G → TestSpace U,
        (∀ g, Moves (F g) (fun x => c g x / (|(fderiv ℝ (F g) x).det| : ℝ)) v (v' g) ∧
          Moves (F g) (b g) u (u' g)) ∧
        Integrable (fun g => L (productTest (v' g) (u' g))) μ ∧
        N (productTest v u) = ∫ g, L (productTest (v' g) (u' g)) ∂μ) ∧
      ∀ x ∈ V, ∀ ξ : E n, ξ ≠ 0 →
        let p := fun g => c g x * b g x * d₁ (F g x, Coordinate.dualInv (fderiv ℝ (F g) x) ξ)
        Integrable p μ ∧ ∀ z, Change.PrincipalAt N 1 x ξ z ↔ z = ∫ g, p g ∂μ

end IndexGeometry.GEO12.LiftMeanCoordinate
