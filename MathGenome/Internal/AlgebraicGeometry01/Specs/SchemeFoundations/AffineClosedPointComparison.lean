import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalRegularSheaf
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineStructureSheaf
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open PrimeSpectrum (basicOpen)
open Specs.SchemeFoundations.ClassicalAffineSets AlgebraicSet
open Specs.SchemeFoundations.ClassicalRegularSheaf

noncomputable section

namespace Specs.SchemeFoundations.AffineClosedPointComparison

universe u v

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

/-- The classical zero locus for the kernel of the given polynomial presentation. -/
abbrev presentedSet (π : MvPolynomial (Fin n) k →ₐ[k] A) : AlgebraicSet k n :=
  AlgebraicSet.ofIdeal (RingHom.ker π.toRingHom)

/-- The usual coordinate ring maps to the presented algebra by the given presentation. -/
def coordinateRingEquiv [IsAlgClosed k] [IsReduced A]
    (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π) :
    (presentedSet π).CoordinateRing ≃ₐ[k] A :=
  (Ideal.quotientEquivAlgOfEq k
    ((MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (RingHom.ker π.toRingHom)).trans
      ((RingHom.ker_isRadical_iff_reduced_of_surjective hπ).mpr inferInstance).radical)).trans
    (Ideal.quotientKerAlgEquivOfSurjective hπ)

/-- The value of an element of the presented algebra at a point of the classical locus. -/
def pointEvaluation (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π)
    (x : (presentedSet π).Points) : A →ₐ[k] k :=
  π.liftOfSurjective hπ (MvPolynomial.aeval x.val) fun f hf => x.property f hf

/-- The prime spectrum point associated to a classical point is its evaluation kernel. -/
def spectrumPoint (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π)
    (x : (presentedSet π).Points) : PrimeSpectrum A where
  asIdeal := RingHom.ker (pointEvaluation π hπ x).toRingHom
  isPrime := RingHom.ker_isPrime _

theorem spectrumPoint_closed (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π)
    (x : (presentedSet π).Points) : spectrumPoint π hπ x ∈ closedPoints (PrimeSpectrum A) := by
  change IsClosed ({spectrumPoint π hπ x} : Set (PrimeSpectrum A))
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  exact RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨algebraMap k A a,
    (pointEvaluation π hπ x).commutes a⟩)

theorem spectrumPoint_continuous (π : MvPolynomial (Fin n) k →ₐ[k] A)
    (hπ : Function.Surjective π) : Continuous (spectrumPoint π hπ) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨a, rfl⟩
  obtain ⟨f, rfl⟩ := hπ a
  let b : (presentedSet π).CoordinateRing := Ideal.Quotient.mk _ f
  change IsOpen {x : (presentedSet π).Points | pointEvaluation π hπ x (π f) ≠ 0}
  have value (x : (presentedSet π).Points) :
      pointEvaluation π hπ x (π f) = eval x b :=
    AlgHom.liftOfSurjective_apply π hπ _ _ f
  simp only [value]
  exact (distinguishedOpen b).isOpen

/-- The intersection with the closed points, expressed in the classical topology. -/
def classicalOpen (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π)
    (U : Opens (PrimeSpectrum A)) : Opens (presentedSet π).Points :=
  ⟨spectrumPoint π hπ ⁻¹' (U : Set (PrimeSpectrum A)),
    U.isOpen.preimage (spectrumPoint_continuous π hπ)⟩

/-- Evaluation at the closed point on the canonical localization, extending evaluation on A. -/
def localEvaluation (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π)
    (x : (presentedSet π).Points) :
    Localization.AtPrime (spectrumPoint π hπ x).asIdeal →+* k :=
  IsLocalization.lift (M := (spectrumPoint π hπ x).asIdeal.primeCompl)
    (g := (pointEvaluation π hπ x).toRingHom) fun s =>
    isUnit_iff_ne_zero.mpr s.property

abbrev spectrumSections (U : Opens (PrimeSpectrum A)) :=
  (Spec.structureSheaf A).presheaf.obj (op U)

abbrev regularRingPresheaf (Z : AlgebraicSet k n) :
    TopCat.Presheaf CommRingCat.{u} (TopCat.of Z.Points) :=
  regularPresheaf Z ⋙ forget₂ (CommAlgCat k) CommRingCat

/-- Evaluation of a section uses its germ, the canonical S05 localization
identification, and the residue evaluation at the closed point. -/
def sectionValue (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π)
    (U : Opens (PrimeSpectrum A)) (s : spectrumSections U) (x : classicalOpen π hπ U) : k :=
  localEvaluation π hπ x.val
    ((AffineStructureSheaf.stalkIso A (spectrumPoint π hπ x.val)).symm
      ((Spec.structureSheaf A).presheaf.germ U (spectrumPoint π hπ x.val) x.property s))

/-- Every reduced finite-type algebra has a finite polynomial presentation with radical kernel. -/
def ReducedFiniteTypePresentation : Prop :=
  ∀ {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A],
    ∃ (n : ℕ) (π : MvPolynomial (Fin n) k →ₐ[k] A),
      Function.Surjective π ∧ (RingHom.ker π.toRingHom).IsRadical

def CoordinateRingComparison : Prop :=
  ∀ {k : Type u} {A : Type v} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [IsReduced A] {n : ℕ} (π : MvPolynomial (Fin n) k →ₐ[k] A)
    (hπ : Function.Surjective π),
    ∀ f : MvPolynomial (Fin n) k, coordinateRingEquiv π hπ (Ideal.Quotient.mk _ f) = π f

/-- The comparison of the actual subspace and classical topologies, together
with the lattice identification induced by intersection. -/
def ClosedPointTopology : Prop :=
  ∀ {k : Type u} {A : Type v} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] {n : ℕ} (π : MvPolynomial (Fin n) k →ₐ[k] A)
    (hπ : Function.Surjective π),
    (∃ e : (presentedSet π).Points ≃ₜ ↥(closedPoints (PrimeSpectrum A)),
      ∀ x, (e x).val = spectrumPoint π hπ x) ∧
    (∃ e : Opens (PrimeSpectrum A) ≃o Opens (presentedSet π).Points,
      ∀ U, e U = classicalOpen π hπ U)

abbrev SectionEquivalences (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π) :=
  ∀ U : Opens (PrimeSpectrum A), spectrumSections U ≃+* regularFunctions (classicalOpen π hπ U)

/-- The section equivalences are evaluation maps of k-algebras and commute with restrictions. -/
def IsSectionComparison {π : MvPolynomial (Fin n) k →ₐ[k] A} {hπ : Function.Surjective π}
    (e : SectionEquivalences π hπ) : Prop :=
  (∀ U s x, (e U s).val x = sectionValue π hπ U s x) ∧
  (∀ U (a : k), e U (algebraMap A (spectrumSections U) (algebraMap k A a)) =
      algebraMap k (regularFunctions (classicalOpen π hπ U)) a) ∧
  (∀ (U V : Opens (PrimeSpectrum A)) (h : V ≤ U) (s : spectrumSections U),
    e V ((Spec.structureSheaf A).presheaf.map (homOfLE h).op s) =
      restrict (show classicalOpen π hπ V ≤ classicalOpen π hπ U from fun _ hx => h hx) (e U s))

def SectionComparison : Prop :=
  ∀ {k : Type u} {A : Type v} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] {n : ℕ} (π : MvPolynomial (Fin n) k →ₐ[k] A)
    (hπ : Function.Surjective π),
    ∃ e : SectionEquivalences π hπ, IsSectionComparison e

/-- The localization-to-classical-stalk comparison is the map on germs induced
by the canonical section comparisons and the S05 stalk identification. -/
def StalkComparison : Prop :=
  ∀ {k : Type u} {A : Type v} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] {n : ℕ} (π : MvPolynomial (Fin n) k →ₐ[k] A)
    (hπ : Function.Surjective π),
    ∃ e : SectionEquivalences π hπ, IsSectionComparison e ∧
      ∀ x : (presentedSet π).Points,
        ∃ i : Localization.AtPrime (spectrumPoint π hπ x).asIdeal ≃+*
            (regularRingPresheaf (presentedSet π)).stalk x,
          ∀ (U : Opens (PrimeSpectrum A)) (hx : spectrumPoint π hπ x ∈ U)
            (s : spectrumSections U),
            i ((AffineStructureSheaf.stalkIso A (spectrumPoint π hπ x)).symm
              ((Spec.structureSheaf A).presheaf.germ U (spectrumPoint π hπ x) hx s)) =
              (regularRingPresheaf (presentedSet π)).germ (classicalOpen π hπ U) x hx (e U s)

end Specs.SchemeFoundations.AffineClosedPointComparison
