import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTranslations

open Filter Set Function
open scoped Topology

namespace YeChenII.LatStraightenSpec

open DiskSpec (S disk UnivalentOn)
open LimitSpec (TendstoLocallyUniformlyOn)
open RatdefsSpec (Rat ratIterate)
open CoefficientSpec (SphereCoefficient CoefficientTendstoLocallyL1 planeSphereBeltramiPull)
open RtTranslationsSpec (TwoTranslationLimits TranslationDirectionsIndependent)

/-- Lemma 9.2. The two original return times act by exact translations in a
single sequence of univalent holomorphic changes of the parameter. -/
def latStraighten_type : Prop :=
  ∀ {d : ℕ} {l : Filter ℕ} [l.NeBot], l ≤ atTop →
    ∀ {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient univ}
      {r : ℕ → ℝ} {Y : ℕ → ℂ → S} {p u : ℕ → ℕ} {A B ν : ℂ},
    TwoTranslationLimits l hd f μ r Y p u A B ν →
    TranslationDirectionsIndependent A B →
    ∃ (s : ℕ → ℝ) (C : ℕ → ℂ → ℂ) (a b : ℕ → ℂ),
      let U := fun n => disk 0 (s n)
      let Z := fun n => Y n ∘ C n
      (∀ n, 0 < s n ∧ UnivalentOn (U n) (C n) ∧ MapsTo (C n) (U n) (disk 0 (r n))) ∧
      TendstoLocallyUniformlyOn l dist U C univ id ∧
      Tendsto a l (𝓝 A) ∧ Tendsto b l (𝓝 B) ∧
      (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
        z ∈ U n ∧ z + a n ∈ U n ∧ z + b n ∈ U n ∧
        ratIterate f (p n) (Z n z) = Z n (z + a n) ∧
        ratIterate f (u n) (Z n z) = Z n (z + b n)) ∧
      CoefficientTendstoLocallyL1 l U (fun n => planeSphereBeltramiPull (Z n) μ)
        univ (fun _ => ν)

end YeChenII.LatStraightenSpec
