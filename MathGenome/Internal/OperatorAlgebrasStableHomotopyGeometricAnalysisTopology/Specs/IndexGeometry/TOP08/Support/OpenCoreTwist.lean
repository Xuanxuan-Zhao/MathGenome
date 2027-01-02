import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCore

noncomputable section
open IndexGeometry.TOP05.BordismSpec
open scoped ContDiff
namespace IndexGeometry.TOP08.OpenCoreSpec
open CoreSpec

structure SupportedRotation (k : ℕ) where
  rot : E k → E (k+1) ≃ₗᵢ[ℝ] E (k+1)
  smooth : ContDiff ℝ ∞ (fun p : E k × E (k+1) => rot p.1 p.2)
  supported : ∃ K : Set (E k), IsCompact K ∧ K ⊆ {x | 1/2 < ‖x‖ ∧ ‖x‖ < 1} ∧
    ∀ x ∉ K, rot x = LinearIsometryEquiv.refl ℝ _

def twistColumns {k j : ℕ} (ρ : SupportedRotation k) (x : E k) :
    (Coord k × V j) ≃ₗ[ℝ] (Coord k × V j) :=
  ((LinearEquiv.refl ℝ _).prodCongr (ρ.rot x).toLinearEquiv).prodCongr (LinearEquiv.refl ℝ _)

def correction : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (j d : ℕ)
    (J : Disk k → (Coord k × V j) ≃ₗ[ℝ] V d) (L : Disk k → FrameChange d),
    Continuous (fun z : Disk k × (Coord k × V j) => J z.1 z.2) →
    Continuous (fun z : Disk k × V d => L z.1 z.2) →
    (∀ x, ‖x.val‖ = 1 → L x = LinearEquiv.refl ℝ _) →
    ∃ (ρ : SupportedRotation k) (H : Time → Disk k → FrameChange d),
      Continuous (fun z : (Time × Disk k) × V d => H z.1.1 z.1.2 z.2) ∧
      (∀ x, H 0 x = (J x).symm.trans
        ((twistColumns ρ x.val).symm.trans ((J x).trans (L x)))) ∧
      (∀ x, H 1 x = LinearEquiv.refl ℝ _) ∧
      ∀ t x, ‖x.val‖ = 1 → H t x = LinearEquiv.refl ℝ _

end IndexGeometry.TOP08.OpenCoreSpec
