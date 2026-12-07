import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Homeomorph.Defs

/-! Independent statements for GEO-01, Proposition 6.1. -/

namespace Specs.SchemeFoundations.HomogeneousSpectrum

def IrrelevantEqSpan : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal = Ideal.span (⋃ d > 0, (𝒜 d : Set B))

def IsHomogeneousIffComponents : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (I : Ideal B),
    I.IsHomogeneous 𝒜 ↔ ∀ (d : ℕ) (b : B), b ∈ I → (DirectSum.decompose 𝒜 b d : B) ∈ I

def ToPrimeSpectrumType :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜], ProjectiveSpectrum 𝒜 → PrimeSpectrum B

def toPrimeSpectrumValue {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (p : ProjectiveSpectrum 𝒜) : PrimeSpectrum B :=
  ⟨p.asHomogeneousIdeal.toIdeal, p.isPrime⟩

def ExistsHomeomorphPrimeSubtype : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
    ∃ e : ProjectiveSpectrum 𝒜 ≃ₜ
        {p : PrimeSpectrum B // p.asIdeal.IsHomogeneous 𝒜 ∧
          ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ p.asIdeal},
      ∀ p, (e p).val = toPrimeSpectrumValue 𝒜 p

def MemBasicOpenIff : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : B) (p : ProjectiveSpectrum 𝒜),
    p ∈ ProjectiveSpectrum.basicOpen 𝒜 f ↔ f ∉ p.asHomogeneousIdeal.toIdeal

def IsTopologicalBasisBasicOpens : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun f : {f : B // ∃ d : ℕ, 0 < d ∧ f ∈ 𝒜 d} =>
        (ProjectiveSpectrum.basicOpen 𝒜 f.val : Set (ProjectiveSpectrum 𝒜)))

def BasicOpenInter : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (f g : B),
    (ProjectiveSpectrum.basicOpen 𝒜 f : Set (ProjectiveSpectrum 𝒜)) ∩
      (ProjectiveSpectrum.basicOpen 𝒜 g : Set (ProjectiveSpectrum 𝒜)) =
        (ProjectiveSpectrum.basicOpen 𝒜 (f * g) : Set (ProjectiveSpectrum 𝒜))

def MemZeroLocusIff : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (I : HomogeneousIdeal 𝒜) (p : ProjectiveSpectrum 𝒜),
    p ∈ ProjectiveSpectrum.zeroLocus 𝒜 (I : Set B) ↔ I.toIdeal ≤ p.asHomogeneousIdeal.toIdeal

def IsClosedIffZeroLocus : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (Z : Set (ProjectiveSpectrum 𝒜)),
    IsClosed Z ↔ ∃ I : HomogeneousIdeal 𝒜, Z = ProjectiveSpectrum.zeroLocus 𝒜 (I : Set B)

end Specs.SchemeFoundations.HomogeneousSpectrum
