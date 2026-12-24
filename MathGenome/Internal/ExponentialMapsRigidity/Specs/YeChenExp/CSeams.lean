import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CSlices
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CReturnTimes
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JordanSides

noncomputable section

open Filter Function Set
open scoped Topology

namespace Specs.YeChenExp.CSeams

open CAnnulusDef CReturnDef

/-- The time relation determines the signed height change, even when the
integer labels used for the two slices lie in different periods. -/
def annulusCollisionHeight_type : Prop :=
  ∀ {p q : ℕ} {a b : ℝ}, 0 < p → 0 < q → ∀ j k m l : ℤ,
    (annulusTime p q k : ℤ) - (annulusTime p q j : ℤ) =
      m * (p : ℤ) + l * (q : ℤ) →
    (returnSliceCount p q : ℤ) ∣ k - j - (m - l) ∧
    (m : ℝ) * a - (l : ℝ) * b =
      annulusBaseHeight p q a b (j + (m - l)) - annulusBaseHeight p q a b j

/-- The common chart on two neighboring slices uses the lower base height
as its vertical origin. Its two smooth branches agree on the common edge,
and the differential on each closed half tends uniformly to the identity. -/
def annulusSeamCharts_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ : ℝ},
    ReturnData l f I chart p q a b → IsAnnulusInterval I α γ →
    ∃ U V : ι → Set ℂ,
      ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
        ∀ j : ℤ,
          let h := annulusSliceHeight (p i) (q i) a b j
          let h' := annulusSliceHeight (p i) (q i) a b (j + 1)
          let B := annulusBaseHeight (p i) (q i) a b j
          let Z := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b
          let T := annulusTransition f (chart i) (U i) (V i) (p i) (q i) j
          let Φ := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
          let leftChart := fun z : ℂ => Z j z.re z.im
          let rightChart := fun z : ℂ => T (Z (j + 1) z.re (z.im - h))
          let F := fun z : ℂ => if z.im ≤ h then leftChart z else rightChart z
          EqOn leftChart rightChart (returnRectangle α γ h h) ∧
          (∀ z ∈ returnRectangle α γ 0 h, DifferentiableAt ℝ leftChart z ∧
            ‖fderiv ℝ leftChart z - ContinuousLinearMap.id ℝ ℂ‖ < ε) ∧
          (∀ z ∈ returnRectangle α γ h (h + h'), DifferentiableAt ℝ rightChart z ∧
            ‖fderiv ℝ rightChart z - ContinuousLinearMap.id ℝ ℂ‖ < ε) ∧
          (∀ z ∈ returnRectangle α γ 0 (h + h'),
            ∀ w ∈ returnRectangle α γ 0 (h + h'),
              ‖(F z - z) - (F w - w)‖ ≤ ε * ‖z - w‖) ∧
          ∀ u : ℕ, (u : ℝ) ≤ C * (returnTime (p i) (q i) : ℝ) →
            ∃ N : Set ℂ,
              MapsTo F (returnRectangle α γ 0 (h + h')) N ∧
              Base.UnivalentOn N (fun z => (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j z)) ∧
              ∀ z ∈ returnRectangle α γ 0 (h + h'),
                (f^[u]) (Φ z.re (↑(B + z.im))) =
                  (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j (F z))

/-- Uniform embedding, openness of the cylinder interior and regular Jordan
parametrizations for every section, with the circle parameter rescaled to one. -/
def annulusSeams_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ : ℝ},
    ReturnData l f I chart p q a b → IsAnnulusInterval I α γ →
    ∃ U V : ι → Set ℂ,
      ∀ C > (0 : ℝ), ∀ᶠ i in l.toFilter,
        ∀ u : ℕ, (u : ℝ) ≤ C * (returnTime (p i) (q i) : ℝ) →
          let H := returnHeight (p i) (q i) a b
          let Φ := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
          Topology.IsEmbedding ((f^[u]) ∘ annulusCylinderMap Φ α γ) ∧
          IsOpenMap (fun z : Ioo α γ × AddCircle H => (f^[u]) (Φ z.1.val z.2)) ∧
          ∀ x ∈ Icc α γ, ∃ c : JordanSides.RegularJordanLoop,
            ∀ t : ℝ, c.curve (t : JordanSides.ParameterCircle) =
              (f^[u]) (Φ x (↑(H * t)))

end Specs.YeChenExp.CSeams
