import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_CM
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.CompleteIntersections
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.FinitelyGeneratedFieldExtension
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.UniversalCatenarity

universe u

namespace JointGeometry

open AdvCommAlg.CohenMacaulay
open scoped Pointwise

/-- A finite polynomial ring over a field is Cohen–Macaulay. -/
theorem polynomialCohenMacaulay (K : Type u) [Field K] (m : ℕ) :
    CohenMacaulayRing (MvPolynomial (Fin m) K) := by
  apply mvPolynomial_cohenMacaulayRing K _ m
  intro p
  exact localCohenMacaulay_of_localPID (Localization.AtPrime p.asIdeal)

/-- Cohen–Macaulayness localizes, in particular to the open chart. -/
theorem localizationCohenMacaulay (R A : Type u) [CommRing R] [CommRing A]
    [IsNoetherianRing R] [Algebra R A] (T : Submonoid R) [IsLocalization T A]
    (hCM : CohenMacaulayRing R) :
    letI : IsNoetherianRing A := IsLocalization.isNoetherianRing T A inferInstance
    CohenMacaulayRing A := by
  exact @FinitelyGeneratedFieldExtension.cohenMacaulayRing_localization R A _ _ _ _
    (IsLocalization.isNoetherianRing T A inferInstance) T _ hCM

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- A proper regular generating list has length equal to the height of its ideal. -/
theorem regularSequenceHeight (hCM : CohenMacaulayRing R) (xs : List R)
    (hreg : RingTheory.Sequence.IsRegular R xs) :
    (Ideal.ofList xs).height = (xs.length : ℕ∞) := by
  have hproper : Ideal.ofList xs ≠ ⊤ := by
    have h := hreg.top_ne_smul
    change (⊤ : Ideal R) ≠ Ideal.ofList xs * ⊤ at h
    rw [Ideal.mul_top] at h
    exact h.symm
  apply le_antisymm (height_ofList_le_length xs hproper)
  rw [← grade_eq_height hCM _ hproper,
    AdvCommAlg.Depth.grade_of_smul_ne_top _ R hreg.top_ne_smul.symm]
  exact le_sSup ⟨xs, hreg, fun _ ha => Ideal.subset_span ha, rfl⟩

/-- A proper regular cut of a Cohen–Macaulay ring is Cohen–Macaulay. -/
theorem regularQuotientCohenMacaulay (hCM : CohenMacaulayRing R) (xs : List R)
    (hreg : RingTheory.Sequence.IsRegular R xs) :
    CohenMacaulayRing (R ⧸ Ideal.ofList xs) :=
  completeIntersection_cohenMacaulay hCM _ xs rfl (regularSequenceHeight hCM xs hreg)

/-- Every associated prime of a proper regular cut is minimal of the expected height. -/
theorem regularCutAssociatedHeight (hCM : CohenMacaulayRing R) (xs : List R)
    (hreg : RingTheory.Sequence.IsRegular R xs)
    (p : Ideal R) (hp : p ∈ associatedPrimes R (R ⧸ Ideal.ofList xs)) :
    p ∈ (Ideal.ofList xs).minimalPrimes ∧ p.height = (xs.length : ℕ∞) :=
  completeIntersection_associated_height hCM _ xs rfl
    (regularSequenceHeight hCM xs hreg) p hp

/-- A list cutting regularly off `t = 0` gives purity there, with codimension
measured by the height of the contracted prime in the original ring. -/
theorem regularCutAwayAssociatedHeight (hCM : CohenMacaulayRing R) (t : R) (xs : List R) :
    let A := Localization.Away t
    let f := algebraMap R A
    RingTheory.Sequence.IsRegular A (xs.map f) →
    ∀ q : Ideal A, q ∈ associatedPrimes A (A ⧸ (Ideal.ofList xs).map f) →
      q ∈ ((Ideal.ofList xs).map f).minimalPrimes ∧
        (q.comap f).height = (xs.length : ℕ∞) := by
  dsimp only
  intro hreg q hq
  let A := Localization.Away t
  let f := algebraMap R A
  have hCMA : CohenMacaulayRing A :=
    localizationCohenMacaulay R A (Submonoid.powers t) hCM
  rw [Ideal.map_ofList] at hq ⊢
  obtain ⟨hmin, hheight⟩ := regularCutAssociatedHeight hCMA (xs.map f) hreg q hq
  refine ⟨hmin, ?_⟩
  rw [IsLocalization.height_under (Submonoid.powers t) q]
  simpa only [List.length_map] using hheight

end JointGeometry
