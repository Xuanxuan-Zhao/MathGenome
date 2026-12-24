import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Defs

open Filter Function
open scoped Topology

noncomputable section

namespace YeChenII.RtTranslationsSpec

open DiskSpec (S UnitPhase disk PlaneSphereUnivalentOn)
open CoefficientSpec (SphereCoefficient CoefficientTendstoLocallyL1 planeSphereBeltramiPull)
open DegreeDefsSpec (criticalSet)
open FieldsSpec (NormalizedJuliaField)
open LimitSpec (TendstoLocallyUniformlyOn compDomain chartInverse chartInverseDomain
  ScaleIsBigO ScalesComparable)
open RatdefsSpec (Rat ratIterate)

/-- The two translation limits of §9. Use `atTop` for ordinary convergence or
`LimitSpec.freeFilter` for the free ultrafilter convention. -/
def TwoTranslationLimits {d : ℕ} (l : Filter ℕ) (hd : 2 ≤ d) (f : Rat d)
    (μ : SphereCoefficient Set.univ) (R : ℕ → ℝ) (Y : ℕ → ℂ → S)
    (p u : ℕ → ℕ) (A B ν : ℂ) : Prop :=
  let U := fun n => disk 0 (R n)
  let convergesToTranslation := fun (t : ℕ → ℕ) (v : ℂ) =>
    let F := fun n => ratIterate f (t n) ∘ Y n
    TendstoLocallyUniformlyOn l dist
      (fun n => compDomain (U n) (F n) (chartInverseDomain (U n) (Y n)))
      (fun n => chartInverse (U n) (Y n) ∘ F n) Set.univ (fun z => z + v)
  NormalizedJuliaField hd f μ ∧
    (∀ n, 0 < R n ∧ PlaneSphereUnivalentOn (U n) (Y n) ∧ 0 < p n ∧ 0 < u n) ∧
    convergesToTranslation p A ∧ convergesToTranslation u B ∧
    ν ≠ 0 ∧ CoefficientTendstoLocallyL1 l U
      (fun n => planeSphereBeltramiPull (Y n) μ) Set.univ (fun _ => ν)

/-- Independence is a separate condition on the two limit directions. -/
def TranslationDirectionsIndependent (A B : ℂ) : Prop :=
  LinearIndependent ℝ ![A, B]

/-- A recorded pair is a nonnegative iterate identity on an open part of the
overlap of the two argument disks, or the negative of such a pair. -/
def RecordedTranslation (f : S → S) (R : ℝ) (Y : ℂ → S) (t : ℤ) (w : ℂ) : Prop :=
  let agrees := fun (j : ℕ) (v : ℂ) =>
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧
      ∀ z ∈ V, z ∈ disk 0 R ∧ z + v ∈ disk 0 R ∧ (f^[j]) (Y z) = Y (z + v)
  ‖w‖ ≤ Real.sqrt R ∧
    ∃ j : ℕ, (t = (j : ℤ) ∧ agrees j w) ∨ (t = -(j : ℤ) ∧ agrees j (-w))

/-- The signed determinant of two complex vectors in their usual real coordinates. -/
def translationDet (b c : ℂ) : ℝ :=
  b.re * c.im - b.im * c.re

/-- The output of Lemma 9.3, with a single choice of charts, times and vectors
for all compact disks and all coincidence bounds. -/
def ShortTranslationData {d : ℕ} (l : Filter ℕ) (f : Rat d)
    (μ : SphereCoefficient Set.univ) : Prop :=
  ∃ (phase : UnitPhase) (R : ℕ → ℝ) (Y : ℕ → ℂ → S) (h k : ℕ → ℕ)
    (δ D : ℕ → ℝ) (b c : ℕ → ℂ),
    let U := fun n => disk 0 (R n)
    (∀ n, 0 < R n ∧ PlaneSphereUnivalentOn (U n) (Y n) ∧
      Set.MapsTo (Y n) (U n) (criticalSet Set.univ f.val)ᶜ ∧
      0 < k n ∧ k n < h n ∧ 0 < δ n ∧ δ n ≤ D n) ∧
    CoefficientTendstoLocallyL1 l U
      (fun n => planeSphereBeltramiPull (Y n) (fun x => (phase : ℂ) * μ x))
      Set.univ (fun _ => 1) ∧
    Tendsto h l atTop ∧ ScaleIsBigO l D (fun _ => 1) ∧
    ScalesComparable l (fun n => ‖b n‖) δ ∧
    ScalesComparable l (fun n => ‖c n‖) D ∧
    ScalesComparable l (fun n => |translationDet (b n) (c n)|) (fun n => δ n * D n) ∧
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
      z ∈ U n ∧ z + b n / (D n : ℂ) ∈ U n ∧ z + c n / (D n : ℂ) ∈ U n ∧
      ratIterate f (h n) (Y n z) = Y n (z + b n / (D n : ℂ)) ∧
      ratIterate f (k n) (Y n z) = Y n (z + c n / (D n : ℂ))) ∧
    (∀ K : ℝ, ∀ᶠ n in l, ∀ (j : ℕ) (w : ℂ),
      0 < j → j < h n → ‖w‖ ≤ K * D n →
      0 ∈ U n → w / (D n : ℂ) ∈ U n →
      ratIterate f j (Y n 0) = Y n (w / (D n : ℂ)) →
      ∃ a m : ℤ, w = a • b n + m • c n ∧ (j : ℤ) = a * (h n : ℤ) + m * (k n : ℤ))

abbrev TwoTranslationLimits_type :=
  ∀ {d : ℕ}, Filter ℕ → 2 ≤ d → Rat d → SphereCoefficient Set.univ →
    (ℕ → ℝ) → (ℕ → ℂ → S) → (ℕ → ℕ) → (ℕ → ℕ) → ℂ → ℂ → ℂ → Prop

abbrev TranslationDirectionsIndependent_type := ℂ → ℂ → Prop

abbrev RecordedTranslation_type := (S → S) → ℝ → (ℂ → S) → ℤ → ℂ → Prop

abbrev translationDet_type := ℂ → ℂ → ℝ

abbrev ShortTranslationData_type :=
  ∀ {d : ℕ}, Filter ℕ → Rat d → SphereCoefficient Set.univ → Prop

end YeChenII.RtTranslationsSpec
