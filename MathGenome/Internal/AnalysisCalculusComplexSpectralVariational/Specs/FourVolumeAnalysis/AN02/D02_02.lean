import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.FiniteIntegral
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_01

namespace Specs.FourVolumeAnalysis.AN02
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C06.JordanRegions.Model
open FiniteIntegral

/-- Parameter representatives are unrestricted outside P. The tensor identity
is given in every finite basis as well as on arbitrary direction tuples. -/
def repeatedJordan : Prop :=
  ∀ {n m k : ℕ} {J : Set (E n)} {P : Set (E m)}, Jordan J → IsOpen P →
  ∀ (r : ℕ) (f : J → E m → E k)
    (T : (j : ℕ) → closure J → E m → Differential (E m) (E k) j),
  (∀ x : J, ∀ j < r, ∀ p ∈ P, DifferentiableAt ℝ (higherDifferential j (f x)) p) →
  (∀ j ≤ r, Continuous (fun z : closure J × P => T j z.1 z.2)) →
  (∀ j ≤ r, ∀ (x : J) p, p ∈ P →
    T j ⟨x, subset_closure x.property⟩ p = higherDifferential j (f x) p) →
  let F := fun p => vectorRegionIntegral (fun x => f x p)
  (∀ p ∈ P, VectorRegionIntegrable (fun x => f x p)) ∧
  ContDiffOn ℝ r F P ∧ ContinuousOn F P ∧
  (∀ j ≤ r, ∀ p ∈ P,
    (∀ v : Fin j → E m,
      VectorRegionIntegrable (fun x => higherDifferential j (f x) p v) ∧
      higherDifferential j F p v =
        vectorRegionIntegral (fun x => higherDifferential j (f x) p v)) ∧
    (∀ {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ (Differential (E m) (E k) j)),
      CoordIntegrableValue b (fun x => higherDifferential j (f x) p) ∧
      higherDifferential j F p = coordIntegralValue b (fun x => higherDifferential j (f x) p)))

end Specs.FourVolumeAnalysis.AN02
