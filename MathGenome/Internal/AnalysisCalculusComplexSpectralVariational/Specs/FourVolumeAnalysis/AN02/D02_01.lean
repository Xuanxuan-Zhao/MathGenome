import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C08.ProperDerivative

open Set Filter Topology
open Specs.D04.C06.DarbouxIntegral.Model Specs.D04.C06.JordanRegions.Model
open Specs.D04.C08.ProperDerivative.Model

namespace Specs.FourVolumeAnalysis.AN02

def properIntegral_apply : Prop :=
  ∀ {n m k : ℕ} {J : Set (E n)} (A : J → E m →L[ℝ] E k),
    OperatorRegionIntegrable A → ∀ h : E m,
    VectorRegionIntegrable (fun x => A x h) ∧
    operatorRegionIntegral A h = vectorRegionIntegral (fun x => A x h)

def properIntegral_derivative : Prop :=
  ∀ {n m k : ℕ} {J : Set (E n)} {P : Set (E m)}, Jordan J → IsOpen P →
  ∀ (f : J → E m → E k) (A : J → E m → E m →L[ℝ] E k),
    (∀ p ∈ P, VectorRegionIntegrable (fun x => f x p)) →
    (∀ x p, p ∈ P → HasFDerivAt (f x) (A x p) p) →
    (∀ p ∈ P, OperatorRegionIntegrable (fun x => A x p)) →
    ∀ (p₀ : E m) (hp₀ : p₀ ∈ P),
    Tendsto (fun p : P => sSup (range (fun x => ‖A x p - A x p₀‖)))
      (𝓝 (⟨p₀, hp₀⟩ : P)) (𝓝 0) →
    let Φ := fun p => vectorRegionIntegral (fun x => f x p)
    HasFDerivAt Φ (operatorRegionIntegral (fun x => A x p₀)) p₀ ∧
    ∀ h, fderiv ℝ Φ p₀ h = vectorRegionIntegral (fun x => A x p₀ h)

def properIntegral_contDiffOn : Prop :=
  ∀ {n m k : ℕ} {J : Set (E n)} {P : Set (E m)}, Jordan J → IsOpen P →
  ∀ (f : closure J → E m → E k) (A : closure J → E m → E m →L[ℝ] E k),
    Continuous (fun z : closure J × P => f z.1 z.2) →
    Continuous (fun z : closure J × P => A z.1 z.2) →
    (∀ x : J, ∀ p ∈ P, HasFDerivAt (f ⟨x, subset_closure x.property⟩)
      (A ⟨x, subset_closure x.property⟩ p) p) →
    let Φ := fun p => vectorRegionIntegral (fun x : J => f ⟨x, subset_closure x.property⟩ p)
    let G := fun p => operatorRegionIntegral (fun x : J => A ⟨x, subset_closure x.property⟩ p)
    ContDiffOn ℝ 1 Φ P ∧ ContinuousOn G P ∧
    ∀ p ∈ P, HasFDerivAt Φ (G p) p ∧ ∀ h,
      fderiv ℝ Φ p h = vectorRegionIntegral (fun x : J => A ⟨x, subset_closure x.property⟩ p h)

end Specs.FourVolumeAnalysis.AN02
