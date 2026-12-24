import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtChooseBasis

open Filter Set
open scoped Topology

namespace YeChenII.RtOrderSpec

open DiskSpec (S disk PlaneSphereUnivalentOn)
open RatdefsSpec (Rat ratIterate)
open DegreeDefsSpec (criticalSet)
open CoefficientSpec (SphereCoefficient planeSphereBeltramiPull CoefficientTendstoLocallyL1)
open FieldsSpec (NormalizedJuliaField)
open LimitSpec (FreeUltrafilter freeFilter ScaleIsBigO)
open RtTranslationsSpec (RecordedTranslation translationDet)

/-- Boundedness of the multiple subtracted in the time reduction of Lemma 9.3.
The data are taken after the common compact selection, in the free ultrafilter
convention of the paper. The field is the one after multiplication by a unit. -/
def shortReturnTimeQuotient_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) {hd : 2 ≤ d} (μ : SphereCoefficient univ)
    (U : FreeUltrafilter) (R ρ δ D : ℕ → ℝ) (Y : ℕ → ℂ → S)
    (p q : ℕ → ℕ) (A B z₀ b c : ℕ → ℂ) (h t : ℕ → ℤ) (M C : ℝ),
    let l := freeFilter U
    let Z := fun n z => Y n (z₀ n + (D n : ℂ) * z)
    NormalizedJuliaField hd f μ →
    Tendsto R l atTop → Tendsto ρ l atTop →
    (∀ᶠ n in l,
      PlaneSphereUnivalentOn (disk 0 (R n)) (Y n) ∧
      0 < p n ∧ 0 < q n ∧ ‖A n‖ ≤ M ∧ ‖B n‖ ≤ M ∧
      translationDet (A n) (B n) ≠ 0 ∧
      RecordedTranslation f.val (R n) (Y n) (p n : ℤ) (A n) ∧
      RecordedTranslation f.val (R n) (Y n) (q n : ℤ) (B n) ∧
      0 < h n ∧ 0 < t n ∧
      RecordedTranslation f.val (R n) (Y n) (h n) (b n) ∧
      0 < δ n ∧ δ n ≤ D n ∧ D n ≤ M ∧
      δ n ≤ ‖b n‖ ∧ ‖b n‖ ≤ C * δ n ∧ ‖b n‖ ≤ D n ∧ ‖c n‖ ≤ D n ∧
      Real.sqrt 3 / 2 * δ n * D n ≤ |translationDet (b n) (c n)| ∧
      ‖z₀ n‖ ≤ 1 ∧
      PlaneSphereUnivalentOn (disk 0 (ρ n)) (Z n) ∧
      MapsTo (Z n) (disk 0 (ρ n)) (criticalSet univ f.val)ᶜ) →
    ((∃ L : ℝ, ∀ᶠ n in l, D n ≤ L * δ n) → ∀ᶠ n in l, t n < h n) →
    (∀ K ≥ (0 : ℝ), ∀ᶠ n in l, ∀ (j : ℤ) (w : ℂ),
      RecordedTranslation f.val (R n) (Y n) j w → ‖w‖ ≤ K →
      ∃ a m : ℤ, w = a • b n + m • c n ∧ j = a * h n + m * t n) →
    CoefficientTendstoLocallyL1 l (fun n => disk 0 (ρ n))
      (fun n => planeSphereBeltramiPull (Z n) μ) univ (fun _ => 1) →
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
      ratIterate f (h n).toNat (Z n z) = Z n (z + b n / (D n : ℂ)) ∧
      ratIterate f (t n).toNat (Z n z) = Z n (z + c n / (D n : ℂ))) →
    ScaleIsBigO l (fun n => ((t n / h n : ℤ) : ℝ) * ‖b n‖) D

end YeChenII.RtOrderSpec
