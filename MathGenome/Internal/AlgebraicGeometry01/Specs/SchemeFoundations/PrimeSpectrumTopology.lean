import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Statements of S01 for the Zariski topology on the prime spectrum. -/

open PrimeSpectrum

universe u v

namespace Specs.SchemeFoundations.PrimeSpectrumTopology

/-- The convention for the zero ring. -/
def zero_ring_spectrum : Prop :=
  ∀ (A : Type u) [CommRing A] [Subsingleton A], IsEmpty (PrimeSpectrum A)

/-- The closed sets are exactly the loci of primes containing an ideal. -/
def closed_sets : Prop :=
  ∀ (A : Type u) [CommRing A] (Z : Set (PrimeSpectrum A)),
    IsClosed Z ↔ ∃ I : Ideal A, Z = zeroLocus (I : Set A)

/-- The zero locus and vanishing ideal are inverse on radical ideals and
closed sets, and reverse inclusion. -/
def radical_ideal_correspondence : Prop :=
  ∀ (A : Type u) [CommRing A],
    (∀ I : Ideal A, vanishingIdeal (zeroLocus (I : Set A)) = I.radical) ∧
    (∀ Z : Set (PrimeSpectrum A), IsClosed Z →
      (vanishingIdeal Z).IsRadical ∧ zeroLocus (vanishingIdeal Z : Set A) = Z) ∧
    (∀ I J : Ideal A, I.IsRadical → J.IsRadical →
      (zeroLocus (J : Set A) ⊆ zeroLocus (I : Set A) ↔ I ≤ J))

def closure_of_point : Prop :=
  ∀ (A : Type u) [CommRing A] (p : PrimeSpectrum A),
    closure ({p} : Set (PrimeSpectrum A)) = zeroLocus (p.asIdeal : Set A)

/-- `IsIrreducible` includes nonemptiness. -/
def unique_generic_point : Prop :=
  ∀ (A : Type u) [CommRing A] (Z : Set (PrimeSpectrum A)),
    IsClosed Z → IsIrreducible Z → ∃! p : PrimeSpectrum A, IsGenericPoint p Z

def closed_point_iff_maximal : Prop :=
  ∀ (A : Type u) [CommRing A] (p : PrimeSpectrum A),
    IsClosed ({p} : Set (PrimeSpectrum A)) ↔ p.asIdeal.IsMaximal

/-- The principal open is the complement of the zero locus of the principal ideal. -/
def principal_open_eq_complement : Prop :=
  ∀ (A : Type u) [CommRing A] (f : A),
    (basicOpen f : Set (PrimeSpectrum A)) = (zeroLocus (Ideal.span ({f} : Set A) : Set A))ᶜ

def principal_open_basis : Prop :=
  ∀ (A : Type u) [CommRing A],
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun f : A => (basicOpen f : Set (PrimeSpectrum A)))

def principal_open_intersection : Prop :=
  ∀ (A : Type u) [CommRing A] (f g : A),
    (basicOpen f : Set (PrimeSpectrum A)) ∩ (basicOpen g : Set (PrimeSpectrum A)) =
      (basicOpen (f * g) : Set (PrimeSpectrum A))

/-- The index type may be empty. -/
def principal_open_cover : Prop :=
  ∀ (A : Type u) [CommRing A] (ι : Type v) (f : ι → A),
    (⋃ i, (basicOpen (f i) : Set (PrimeSpectrum A))) = Set.univ ↔
      Ideal.span (Set.range f) = ⊤

def spectrum_quasi_compact : Prop :=
  ∀ (A : Type u) [CommRing A], IsCompact (Set.univ : Set (PrimeSpectrum A))

def principal_open_quasi_compact : Prop :=
  ∀ (A : Type u) [CommRing A] (f : A), IsCompact (basicOpen f : Set (PrimeSpectrum A))

/-- Contraction identifies the spectrum of the localization at the powers of
`f` with the subspace `D(f)`. The open cut out by `g / f ^ n` maps to
the restriction of `D(g)` to that subspace. -/
def principal_localization : Prop :=
  ∀ (A : Type u) [CommRing A] (f : A),
    ∃ e : PrimeSpectrum (Localization.Away f) ≃ₜ (basicOpen f : Set (PrimeSpectrum A)),
      (∀ q, (e q).val = comap (algebraMap A (Localization.Away f)) q) ∧
      (∀ (g : A) (n : ℕ),
        e '' (basicOpen (Localization.mk g (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f)) :
          Set (PrimeSpectrum (Localization.Away f))) =
          Subtype.val ⁻¹' (basicOpen g : Set (PrimeSpectrum A)))

end Specs.SchemeFoundations.PrimeSpectrumTopology
