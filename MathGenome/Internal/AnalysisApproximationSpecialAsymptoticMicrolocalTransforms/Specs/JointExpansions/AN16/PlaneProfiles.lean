import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneMomentData

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped InnerProductSpace
namespace JointExpansions.AN16.PlaneProfiles

/-- Orthogonality is taken inside the normal fiber. -/
abbrev sliceSpace {d n : ℕ} {V : Plane d n} (u : planeOffset V) :=
  (Submodule.span ℝ {u})ᗮ

def profile {d n : ℕ} (g : (V : Plane d n) → planeOffset V → ℂ)
    (V : Plane d n) (u : planeOffset V) (s : ℝ) : ℂ :=
  ∫ y : sliceSpace u, g V (s • u + y.val)

def Expected.profiles : Prop :=
  ∀ {d n : ℕ} {g : (V : Plane d n) → planeOffset V → ℂ},
    planeMomentCondition g → uniformCompactPlane g →
    ∃ H : Direction n → ℝ → ℂ,
      (∀ ω : Direction n, ∃ V : Plane d n, ω.val ∈ planeOffset V) ∧
      (∀ (V : Plane d n) (ω : Direction n) (h : ω.val ∈ planeOffset V),
        H ω = profile g V ⟨ω.val, h⟩ ∧
        (Module.finrank ℝ (sliceSpace (V := V) ⟨ω.val, h⟩) = 0 →
          ∀ s : ℝ, H ω s = g V (s • (⟨ω.val, h⟩ : planeOffset V)))) ∧
      smoothHyperplaneData H ∧ uniformCompactHyperplane H ∧ hyperplaneRangeConditions H ∧
      (∀ j : ℕ, ∃ P : E n → ℂ, isHomogeneousPolynomial j P ∧
        (∀ (V : Plane d n) (u : planeOffset V),
          (∫ y : planeOffset V, (dot y.val u.val : ℂ) ^ j * g V y
            ∂subspaceVolume (planeOffset V)) = P u.val) ∧
        ∀ ω, (∫ s : ℝ, (s : ℂ) ^ j * H ω s ∂offsetVolume) = P ω.val) ∧
      ∀ K : Set (E n), K.Nonempty → IsCompact K → Convex ℝ K →
        (∀ (V : Plane d n) (y : planeOffset V),
          (∀ z : V.space, y.val + z.val ∉ K) → g V y = 0) →
        ∀ ω s, (∀ x ∈ K, dot x ω.val ≠ s) → H ω s = 0

end JointExpansions.AN16.PlaneProfiles
