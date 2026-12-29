import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMaps

noncomputable section
open Filter TopologicalSpace
open scoped ContDiff Topology
namespace A056.SmoothHomotopySpec

/-- The spatial derivative of the affine interpolation at time s. -/
def spatialSup {N q : ℕ} {m : ℤ} (T : AmbientCurrent N m)
    (f g : E N → E q) (s : ℝ) :=
  sSup ((fun x => ‖(1-s) • fderiv ℝ f x + s • fderiv ℝ g x‖) '' currentSupport T)

def sweep {N q : ℕ} {m : ℤ} (T : AmbientCurrent N m)
    (f g : E N → E q) (H : AmbientCurrent q (m+1)) : Prop :=
  CompactNormal H ∧ ∃ P χ, IsIntervalProduct T P ∧ CompactNormal P ∧
    IsSmoothPush P (straightHomotopy f g) χ H

def testNorm {q : ℕ} {m : ℤ} (α : AmbientTest q m) :=
  ‖TestFunction.toBoundedContinuousFunctionCLM ℝ α‖

def homotopy : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f g : E N → E q}
    {χ ψ : E N → ℝ} {F G : AmbientCurrent q m} {L : ℝ},
    CompactNormal T → IsSmoothPush T f χ F → IsSmoothPush T g ψ G →
    0 ≤ L → (∀ x ∈ currentSupport T, ‖fderiv ℝ f x‖ ≤ L) →
    (∀ x ∈ currentSupport T, ‖fderiv ℝ g x‖ ≤ L) →
    ∃ H B, sweep T f g H ∧ sweep (currentBoundary T) f g B ∧
      (∀ α : AmbientTest q m, G α - F α = H (formD ⊤ m α) +
        B (Eq.mpr (congrArg (AmbientTest q) (sub_add_cancel m 1)) α)) ∧
      (currentMass H).toReal ≤
        (∫ s in (0 : ℝ)..1, supportDisplacement T f g * spatialSup T f g s ^ m.toNat) *
          (currentMass T).toReal ∧
      (currentMass H).toReal ≤ supportDisplacement T f g * L ^ m.toNat *
        (currentMass T).toReal ∧
      ∀ α : AmbientTest q m, ‖G α - F α‖ ≤ supportDisplacement T f g *
        (L ^ m.toNat * (currentMass T).toReal * testNorm (formD ⊤ m α) +
         if m = 0 then 0 else L ^ (m-1).toNat * (currentMass (currentBoundary T)).toReal *
           testNorm α)

end A056.SmoothHomotopySpec
