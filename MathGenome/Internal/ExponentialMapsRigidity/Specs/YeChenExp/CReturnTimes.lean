import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CReturnDef

open Filter Set
open scoped Function

namespace Specs.YeChenExp.CReturnTimes

open Specs.YeChenExp.CReturnDef

universe u

/-- The conclusions before the use of the overlap hypothesis require only the two translations. -/
def returnSliceCount_tendsto_type : Prop :=
  ∀ {ι : Type u} (U : Ultrafilter ι) (f : ℂ → ℂ) (I : Set ℝ) (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (a b : ℝ),
  IsOpen I → I.Nonempty → OrdConnected I → 0 < a → 0 < b →
  (∀ᶠ i in U.toFilter, 0 < p i ∧ 0 < q i) →
  ReturnChartFamily U.toFilter (returnStrip I) chart →
  ReturnConverges U.toFilter (returnStrip I) f chart p a →
  ReturnConverges U.toFilter (returnStrip I) f chart q (-b) →
  Tendsto (fun i => returnSliceCount (p i) (q i)) U.toFilter atTop

def returnHeight_bounds_type : Prop :=
  ∀ {ι : Type u} (U : Ultrafilter ι) (p q : ι → ℕ) (a b : ℝ),
  0 < a → 0 < b → ∀ᶠ i in U.toFilter,
    min a b * (returnSliceCount (p i) (q i) : ℝ) ≤ returnHeight (p i) (q i) a b ∧
    returnHeight (p i) (q i) a b ≤ max a b * (returnSliceCount (p i) (q i) : ℝ)

def returnHeight_tendsto_type : Prop :=
  ∀ {ι : Type u} (U : Ultrafilter ι) (p q : ι → ℕ) (a b : ℝ),
  0 < a → 0 < b → Tendsto (fun i => returnSliceCount (p i) (q i)) U.toFilter atTop →
  Tendsto (fun i => returnHeight (p i) (q i) a b) U.toFilter atTop

def returnCoefficients_unique_type : Prop :=
  ∀ {ι : Type u} (U : Ultrafilter ι) (p q : ι → ℕ),
  (∀ᶠ i in U.toFilter, 0 < p i ∧ 0 < q i) →
  Tendsto (fun i => returnSliceCount (p i) (q i)) U.toFilter atTop →
  ∀ B : ℕ, ∀ᶠ i in U.toFilter, ∀ u v : ℕ, ∀ m k m' k' : ℤ,
    m.natAbs + k.natAbs ≤ B → m'.natAbs + k'.natAbs ≤ B →
    (v : ℤ) - (u : ℤ) = m * (p i : ℤ) + k * (q i : ℤ) →
    (v : ℤ) - (u : ℤ) = m' * (p i : ℤ) + k' * (q i : ℤ) →
    m = m' ∧ k = k'

def returnMultiple_converges_type : Prop :=
  ∀ {ι : Type u} (U : Ultrafilter ι) (f : ℂ → ℂ) (I : Set ℝ) (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (a b : ℝ),
  IsOpen I → OrdConnected I →
  ReturnChartFamily U.toFilter (returnStrip I) chart →
  ReturnConverges U.toFilter (returnStrip I) f chart p a →
  ReturnConverges U.toFilter (returnStrip I) f chart q (-b) →
  ∀ K : ℕ,
    ReturnConverges U.toFilter (returnStrip I) f chart
      (fun i => K * returnTime (p i) (q i)) ((K : ℝ) * (a - b))

def returnMultiple_injOn_type : Prop :=
  ∀ {ι : Type u} (U : Ultrafilter ι) (f : ℂ → ℂ) (I : Set ℝ) (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (a b : ℝ),
  Differentiable ℂ f → IsOpen I → OrdConnected I →
  ReturnChartFamily U.toFilter (returnStrip I) chart →
  ReturnConverges U.toFilter (returnStrip I) f chart p a →
  ReturnConverges U.toFilter (returnStrip I) f chart q (-b) →
  ∀ (K : ℕ) (x₀ x₁ y₀ y₁ : ℝ), returnRectangle x₀ x₁ y₀ y₁ ⊆ returnStrip I →
    ∃ X₀ X₁ Y₀ Y₁ : ℝ, let R := returnRectangle X₀ X₁ Y₀ Y₁
      R ⊆ returnStrip I ∧ returnRectangle x₀ x₁ y₀ y₁ ⊆ interior R ∧
      ∀ᶠ i in U.toFilter,
        returnRectangle x₀ x₁ y₀ y₁ ⊆
          returnMapDomain f (chart i) (interior R) (K * returnTime (p i) (q i)) ∧
        InjOn (returnMap f (chart i) (interior R) (K * returnTime (p i) (q i)))
          (returnRectangle x₀ x₁ y₀ y₁)

def returnIterates_univalent_type : Prop :=
  ∀ {ι : Type u} (U : Ultrafilter ι) (f : ℂ → ℂ) (I : Set ℝ) (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (a b : ℝ),
  Differentiable ℂ f → IsOpen I → OrdConnected I →
  ReturnChartFamily U.toFilter (returnStrip I) chart →
  ReturnConverges U.toFilter (returnStrip I) f chart p a →
  ReturnConverges U.toFilter (returnStrip I) f chart q (-b) →
  ∀ C : ℝ, 0 < C → ∀ x₀ x₁ y₀ y₁ : ℝ,
    returnRectangle x₀ x₁ y₀ y₁ ⊆ returnStrip I →
    ∀ᶠ i in U.toFilter, ∃ V : Set ℂ, returnRectangle x₀ x₁ y₀ y₁ ⊆ V ∧
      ∀ u : ℕ, (u : ℝ) ≤ C * (returnTime (p i) (q i) : ℝ) →
        Specs.YeChenExp.Base.UnivalentOn V (fun Z => (f^[u]) (chart i Z))

def returnOverlap_extended_type : Prop :=
  ∀ {ι : Type u} (U : Ultrafilter ι) (f : ℂ → ℂ) (I : Set ℝ) (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (a b : ℝ),
  IsOpen I → OrdConnected I →
  (∀ᶠ i in U.toFilter, 0 < p i ∧ 0 < q i) →
  ReturnChartFamily U.toFilter (returnStrip I) chart →
  ReturnConverges U.toFilter (returnStrip I) f chart p a →
  ReturnConverges U.toFilter (returnStrip I) f chart q (-b) →
  ReturnOverlap U.toFilter (returnStrip I) f chart p q a b →
  ∀ C : ℝ, 0 < C → ∀ ⦃A : Set ℂ⦄, IsCompact A → A ⊆ returnStrip I →
    ∃ B : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in U.toFilter, ∀ (u v : ℕ) (Z W : ℂ),
        (u : ℝ) ≤ C * (returnTime (p i) (q i) : ℝ) →
        (v : ℝ) ≤ C * (returnTime (p i) (q i) : ℝ) →
        Z ∈ A → W ∈ A → (f^[u]) (chart i Z) = (f^[v]) (chart i W) →
          ∃ m k : ℤ, m.natAbs + k.natAbs ≤ B ∧
            (v : ℤ) - (u : ℤ) = m * (p i : ℤ) + k * (q i : ℤ) ∧
            ‖Z - W - (((m : ℝ) * a - (k : ℝ) * b : ℝ) : ℂ) * Complex.I‖ < ε

end Specs.YeChenExp.CReturnTimes
