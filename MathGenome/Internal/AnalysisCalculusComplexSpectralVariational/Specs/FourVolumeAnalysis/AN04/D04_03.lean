import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Models
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch10.Mobius

open D12Complex D12Complex.Surfaces D12Complex.Mobius Set Topology
open FourVolumeAnalysis.AN04
universe u v

namespace Specs.FourVolumeAnalysis.AN04.D04_03

def injection : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (S : RiemannSurface X) (T : RiemannSurface Y) (f : X → Y),
    HolomorphicMap S T f → Function.Injective f →
    (∀ x, LocallyBiholomorphicAt S T f x) ∧ IsOpenEmbedding f

def meromorphic : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (S : RiemannSurface X) (f : X → RiemannSphere),
    ScalarMeromorphic S f → HolomorphicMap S sphere f

def recognition : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (S : RiemannSurface X) (f : X → RiemannSphere),
    SimplyConnectedSpace X → (HolomorphicMap S sphere f ∨ ScalarMeromorphic S f) →
    Function.Injective f →
    let A := ∃ e, Biholomorphism S sphere e
    let B := ∃ e, Biholomorphism S plane e
    let C := ∃ e, Biholomorphism S disk e
    ((Function.Surjective f ∧ A ∧ ¬ B ∧ ¬ C) ∨
      ((∃ p, range f = {p}ᶜ) ∧ B ∧ ¬ A ∧ ¬ C) ∨
      ((∃ p q, p ≠ q ∧ p ∉ range f ∧ q ∉ range f) ∧ C ∧ ¬ A ∧ ¬ B)) ∧
    ∀ p ∉ range f, ∃ M : Coefficients, Regular M ∧ mobiusMap M p = sphereInfty ∧
      ∃ g : X → ℂ, (∀ x, sphereFinite (g x) = mobiusMap M (f x)) ∧
        HolomorphicMap S plane g ∧ IsOpenEmbedding g ∧ IsDomain (range g) ∧
        IsSimplyConnected (range g) ∧ (range g = univ ↔ range f = {p}ᶜ)

end Specs.FourVolumeAnalysis.AN04.D04_03
