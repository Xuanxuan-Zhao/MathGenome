import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.LatStraighten
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtBasis
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.BaseGood

open Filter Set
open scoped Topology

namespace YeChenII.RtChooseBasisSpec

open DiskSpec (S disk PlaneSphereUnivalentOn)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet)
open DegreeDefsSpec (criticalSet)
open CoefficientSpec (SphereCoefficient planeSphereBeltramiPull CoefficientTendstoLocallyL1)
open RtTranslationsSpec (TwoTranslationLimits TranslationDirectionsIndependent
  RecordedTranslation translationDet)
open RtBasisSpec (ShortestRecordedPair)

/-- The exact charts and short basis before reduction of the second time
modulo the first. The original shortest lengths persist if the pairs are
interchanged. All disk and return assertions are along the given filter. -/
def chooseShortReturnBasis_type : Prop :=
  ∀ {d : ℕ} {l : Filter ℕ} [l.NeBot], l ≤ atTop →
    ∀ {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient univ}
      {r : ℕ → ℝ} {X : ℕ → ℂ → S} {p u : ℕ → ℕ} {A B ν : ℂ},
      TwoTranslationLimits l hd f μ r X p u A B ν →
      TranslationDirectionsIndependent A B →
      ∃ (R : ℕ → ℝ) (Y : ℕ → ℂ → S) (A' B' : ℕ → ℂ)
        (h₀ t₀ : ℕ → ℤ) (b₀ c₀ : ℕ → ℂ)
        (h t : ℕ → ℤ) (b c z₀ : ℕ → ℂ) (ρ : ℕ → ℝ)
        (M q : ℝ),
        let δ := fun n => ‖b₀ n‖
        let D := fun n => ‖c₀ n‖
        let U := fun n => disk 0 (R n)
        let W := fun n => disk 0 (ρ n)
        let Z := fun n z => Y n (z₀ n + (D n : ℂ) * z)
        ‖ν‖ = 1 ∧ Tendsto R l atTop ∧ Tendsto ρ l atTop ∧
        Tendsto A' l (𝓝 A) ∧ Tendsto B' l (𝓝 B) ∧
        0 < M ∧ 1 ≤ q ∧
        CoefficientTendstoLocallyL1 l U
          (fun n => planeSphereBeltramiPull (Y n) μ) univ (fun _ => ν) ∧
        (∀ᶠ n in l,
          0 < R n ∧ PlaneSphereUnivalentOn (U n) (Y n) ∧
          MapsTo (Y n) (disk 0 (R n / 2)) (criticalSet univ f.val)ᶜ ∧
          ((Y n '' disk 0 (R n / 2)) ∩ juliaSet f).Nonempty ∧
          translationDet (A' n) (B' n) ≠ 0 ∧
          RecordedTranslation f.val (R n) (Y n) (p n : ℤ) (A' n) ∧
          RecordedTranslation f.val (R n) (Y n) (u n : ℤ) (B' n) ∧
          ShortestRecordedPair f.val (R n) (Y n) (h₀ n) (t₀ n) (b₀ n) (c₀ n) ∧
          0 < δ n ∧ δ n ≤ D n ∧ D n ≤ M ∧
          ((h n = h₀ n ∧ t n = t₀ n ∧ b n = b₀ n ∧ c n = c₀ n) ∨
           (h n = t₀ n ∧ t n = h₀ n ∧ b n = c₀ n ∧ c n = b₀ n ∧ t₀ n > h₀ n)) ∧
          0 < h n ∧ 0 < t n ∧ h n ≠ t n ∧
          RecordedTranslation f.val (R n) (Y n) (h n) (b n) ∧
          RecordedTranslation f.val (R n) (Y n) (t n) (c n) ∧
          δ n ≤ ‖b n‖ ∧ ‖b n‖ ≤ q * δ n ∧ D n ≤ q * ‖c n‖ ∧ ‖c n‖ ≤ D n ∧
          Real.sqrt 3 / 2 * δ n * D n ≤ |translationDet (b n) (c n)| ∧
          |translationDet (b n) (c n)| ≤ δ n * D n ∧
          ‖z₀ n‖ ≤ 1 ∧ 0 < ρ n ∧ PlaneSphereUnivalentOn (W n) (Z n) ∧
          MapsTo (Z n) (W n) (criticalSet univ f.val)ᶜ) ∧
        ((∃ L : ℝ, ∀ᶠ n in l, D n ≤ L * δ n) → ∀ᶠ n in l, t n < h n) ∧
        (∀ K ≥ (0 : ℝ), ∀ᶠ n in l, ∀ (j : ℤ) (w : ℂ),
          RecordedTranslation f.val (R n) (Y n) j w → ‖w‖ ≤ K →
            ∃ a m : ℤ, w = a • b n + m • c n ∧ j = a * h n + m * t n) ∧
        CoefficientTendstoLocallyL1 l W
          (fun n => planeSphereBeltramiPull (Z n) (fun x => star ν * μ x))
          univ (fun _ => 1) ∧
        (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
          z ∈ W n ∧ z + b n / (D n : ℂ) ∈ W n ∧ z + c n / (D n : ℂ) ∈ W n ∧
          ratIterate f (h n).toNat (Z n z) = Z n (z + b n / (D n : ℂ)) ∧
          ratIterate f (t n).toNat (Z n z) = Z n (z + c n / (D n : ℂ)))

end YeChenII.RtChooseBasisSpec
