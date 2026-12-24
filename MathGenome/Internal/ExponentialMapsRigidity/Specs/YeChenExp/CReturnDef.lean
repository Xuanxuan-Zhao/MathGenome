import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

/-! # The two-return data of Definition 4.1 -/

open Filter Set
open scoped Function

universe u

namespace Specs.YeChenExp.CReturnDef

abbrev returnStrip_type := Set ℝ → Set ℂ
abbrev returnRectangle_type := ℝ → ℝ → ℝ → ℝ → Set ℂ
abbrev ReturnChartFamily_type := {ι : Type u} → Filter ι → Set ℂ → (ι → ℂ → ℂ) → Prop
abbrev returnTime_type := ℕ → ℕ → ℕ
abbrev returnGCD_type := ℕ → ℕ → ℕ
abbrev returnSliceCount_type := ℕ → ℕ → ℕ
abbrev returnHeight_type := ℕ → ℕ → ℝ → ℝ → ℝ
abbrev returnMapDomain_type := (ℂ → ℂ) → (ℂ → ℂ) → Set ℂ → ℕ → Set ℂ
abbrev returnMap_type := (ℂ → ℂ) → (ℂ → ℂ) → Set ℂ → ℕ → ℂ → ℂ
abbrev ReturnConverges_type := {ι : Type u} → Filter ι → Set ℂ → (ℂ → ℂ) →
  (ι → ℂ → ℂ) → (ι → ℕ) → ℝ → Prop
abbrev ReturnOverlap_type := {ι : Type u} → Filter ι → Set ℂ → (ℂ → ℂ) →
  (ι → ℂ → ℂ) → (ι → ℕ) → (ι → ℕ) → ℝ → ℝ → Prop
abbrev ReturnData_type := {ι : Type u} → Ultrafilter ι → (ℂ → ℂ) → Set ℝ →
  (ι → ℂ → ℂ) → (ι → ℕ) → (ι → ℕ) → ℝ → ℝ → Prop

/-- The strip (I+iℝ), with no restriction on the imaginary coordinate. -/
def returnStrip (I : Set ℝ) : Set ℂ := {z | z.re ∈ I}

/-- A closed coordinate rectangle, compact for finite real endpoints. -/
def returnRectangle (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc x₀ x₁ ∧ z.im ∈ Icc y₀ y₁}

/-- Each fixed compact rectangle has an open neighborhood of univalence eventually. -/
def ReturnChartFamily {ι : Type u} (l : Filter ι) (S : Set ℂ) (chart : ι → ℂ → ℂ) : Prop :=
  ∀ x₀ x₁ y₀ y₁ : ℝ, returnRectangle x₀ x₁ y₀ y₁ ⊆ S →
    ∀ᶠ i in l, ∃ U : Set ℂ,
      returnRectangle x₀ x₁ y₀ y₁ ⊆ U ∧ Specs.YeChenExp.Base.UnivalentOn U (chart i)

/-- The total return time (T). -/
def returnTime (p q : ℕ) : ℕ := p + q

/-- The common divisor (g) of (p) and (T). -/
def returnGCD (p q : ℕ) : ℕ := p.gcd (returnTime p q)

/-- The number of slices (L). -/
def returnSliceCount (p q : ℕ) : ℕ := returnTime p q / returnGCD p q

/-- The period (H) in the vertical coordinate. -/
noncomputable def returnHeight (p q : ℕ) (a b : ℝ) : ℝ :=
  ((q : ℝ) * a + (p : ℝ) * b) / (returnGCD p q : ℝ)

/-- The domain where the initial point and the inverse branch are in the chart (U). -/
def returnMapDomain (f chart : ℂ → ℂ) (U : Set ℂ) (t : ℕ) : Set ℂ :=
  {Z ∈ U | (f^[t]) (chart Z) ∈ chart '' U}

/-- The representative of (M_t) using the inverse restricted to the given chart. -/
noncomputable def returnMap (f chart : ℂ → ℂ) (U : Set ℂ) (t : ℕ) (Z : ℂ) : ℂ :=
  Function.invFunOn chart U ((f^[t]) (chart Z))

/-- Local uniform convergence to vertical translation by `d * Complex.I`. On each compact
test set one uses the interior of a fixed larger rectangle in the strip, containing
both the input compact set and its translated image. -/
def ReturnConverges {ι : Type u} (l : Filter ι) (S : Set ℂ) (f : ℂ → ℂ)
    (chart : ι → ℂ → ℂ) (t : ι → ℕ) (d : ℝ) : Prop :=
  ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ S →
    ∃ x₀ x₁ y₀ y₁ : ℝ,
      let R := returnRectangle x₀ x₁ y₀ y₁
      R ⊆ S ∧ K ⊆ interior R ∧
      MapsTo (fun Z : ℂ => Z + (d : ℂ) * Complex.I) K (interior R) ∧
      (∀ᶠ i in l, K ⊆ returnMapDomain f (chart i) (interior R) (t i)) ∧
      TendstoUniformlyOn (fun i => returnMap f (chart i) (interior R) (t i))
        (fun Z => Z + (d : ℂ) * Complex.I) l K

/-- On each fixed compact set, the coefficient bound is independent of the
times, the two marks, the index and the error tolerance. -/
def ReturnOverlap {ι : Type u} (l : Filter ι) (S : Set ℂ) (f : ℂ → ℂ)
    (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (a b : ℝ) : Prop :=
  ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ S →
    ∃ B : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ (u v : ℕ) (Z W : ℂ),
        u < returnTime (p i) (q i) → v < returnTime (p i) (q i) →
        Z ∈ K → W ∈ K → (f^[u]) (chart i Z) = (f^[v]) (chart i W) →
          ∃ m k : ℤ, m.natAbs + k.natAbs ≤ B ∧
            (v : ℤ) - (u : ℤ) = m * (p i : ℤ) + k * (q i : ℤ) ∧
            ‖Z - W - (((m : ℝ) * a - (k : ℝ) * b : ℝ) : ℂ) * Complex.I‖ < ε

/-- Definition 4.1 for one fixed ultrafilter, including a product ultrafilter.
An open, nonempty order-convex subset of the real line can be unbounded. -/
def ReturnData {ι : Type u} (U : Ultrafilter ι) (f : ℂ → ℂ) (I : Set ℝ)
    (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (a b : ℝ) : Prop :=
  Differentiable ℂ f ∧ (∃ z w : ℂ, f z ≠ f w) ∧
    IsOpen I ∧ I.Nonempty ∧ OrdConnected I ∧ 0 < a ∧ 0 < b ∧
    (∀ᶠ i in U.toFilter, 0 < p i ∧ 0 < q i) ∧
    ReturnChartFamily U.toFilter (returnStrip I) chart ∧
    ReturnConverges U.toFilter (returnStrip I) f chart p a ∧
    ReturnConverges U.toFilter (returnStrip I) f chart q (-b) ∧
    ReturnOverlap U.toFilter (returnStrip I) f chart p q a b

/-- The restricted inverse represents the iterate on its stated domain. -/
def returnMap_spec_type : Prop :=
  ∀ {f chart : ℂ → ℂ} {U : Set ℂ} {t : ℕ} {Z : ℂ},
    Z ∈ returnMapDomain f chart U t →
    returnMap f chart U t Z ∈ U ∧ chart (returnMap f chart U t Z) = (f^[t]) (chart Z)

/-- In an injective chart the inverse has no ambiguity within that chart. -/
def returnMap_eq_of_eq_type : Prop :=
  ∀ {f chart : ℂ → ℂ} {U : Set ℂ} {t : ℕ} {Z W : ℂ},
    InjOn chart U → W ∈ U → chart W = (f^[t]) (chart Z) → returnMap f chart U t Z = W

end Specs.YeChenExp.CReturnDef
