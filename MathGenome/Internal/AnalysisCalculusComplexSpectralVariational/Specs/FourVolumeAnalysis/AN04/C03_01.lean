import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch19.GermsContinuation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace Specs.FourVolumeAnalysis.AN04.C03_01
open _root_.D12Complex

/-- Unrestricted paths in the plane, with the initial germ fixed. -/
def continuation_unique_type : Prop :=
  ∀ (γ : unitInterval → ℂ) (φ : HolomorphicGerm (γ 0)) (Φ Ψ : GermFamily γ),
    IsContinuation Set.univ γ φ Φ → IsContinuation Set.univ γ φ Ψ →
    ∀ t, Φ t = Ψ t

/-- Path time is the first coordinate. Compare terminal germs in the fibre at b. -/
def homotopy_invariance_type : Prop :=
  ∀ (a b : ℂ) (H : unitInterval × unitInterval → ℂ), Continuous H →
    ∀ (h0 : ∀ s, H (0, s) = a) (h1 : ∀ s, H (1, s) = b)
      (φ : HolomorphicGerm a),
    (∀ s, ∃ Φ : GermFamily (fun t => H (t, s)),
      IsContinuation Set.univ (fun t => H (t, s)) ((h0 s).symm ▸ φ) Φ) →
    ∀ (s r : unitInterval)
      (Φ : GermFamily (fun t => H (t, s)))
      (Ψ : GermFamily (fun t => H (t, r))),
      IsContinuation Set.univ (fun t => H (t, s)) ((h0 s).symm ▸ φ) Φ →
      IsContinuation Set.univ (fun t => H (t, r)) ((h0 r).symm ▸ φ) Ψ →
      Eq.mp (congrArg HolomorphicGerm (h1 s)) (Φ 1) =
        Eq.mp (congrArg HolomorphicGerm (h1 r)) (Ψ 1)

/-- Uniqueness compares restrictions to the domain. -/
def monodromy_type : Prop :=
  ∀ (Ω : Set ℂ) (a : ℂ) (_ : IsDomain Ω) (ha : a ∈ Ω),
    IsSimplyConnected Ω → ∀ φ : HolomorphicGerm a,
    (∀ (b : ℂ) (γ : Path a b), (∀ t, γ t ∈ Ω) →
      ∃ Φ : GermFamily γ, IsContinuation Ω γ (γ.source.symm ▸ φ) Φ) →
    ∃ (f : ℂ → ℂ) (hf : HolomorphicOn Ω f),
      HolomorphicGerm.ofFunction f hf ha = φ ∧
      ∀ (g : ℂ → ℂ) (hg : HolomorphicOn Ω g),
        HolomorphicGerm.ofFunction g hg ha = φ → Set.EqOn g f Ω

end Specs.FourVolumeAnalysis.AN04.C03_01
