import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Homeomorph.Defs

/-! The homogeneous spectrum of an arbitrary commutative ℕ-graded ring. -/

namespace SchemeFoundations.HomogeneousSpectrum

open TopologicalSpace Topology

variable {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem irrelevant_eq_span :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal = Ideal.span (⋃ d > 0, (𝒜 d : Set B)) :=
  HomogeneousIdeal.irrelevant_eq_span 𝒜

theorem isHomogeneous_iff_components (I : Ideal B) :
    I.IsHomogeneous 𝒜 ↔ ∀ (d : ℕ) (b : B), b ∈ I → (DirectSum.decompose 𝒜 b d : B) ∈ I :=
  Iff.rfl

/-- The underlying prime ideal of a point of the projective spectrum. -/
def toPrimeSpectrum (p : ProjectiveSpectrum 𝒜) : PrimeSpectrum B :=
  ⟨p.asHomogeneousIdeal.toIdeal, p.isPrime⟩

private theorem isInducing_toPrimeSpectrum : IsInducing (toPrimeSpectrum 𝒜) := by
  refine ⟨TopologicalSpace.ext_isClosed fun Z => ?_⟩
  rw [ProjectiveSpectrum.isClosed_iff_zeroLocus, isClosed_induced_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus s, PrimeSpectrum.isClosed_zeroLocus s, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus T).mp hT
    exact ⟨s, rfl⟩

/-- The projective spectrum has the subspace topology on the relevant homogeneous primes. -/
theorem exists_homeomorph_primeSubtype :
    ∃ e : ProjectiveSpectrum 𝒜 ≃ₜ
        {p : PrimeSpectrum B // p.asIdeal.IsHomogeneous 𝒜 ∧
          ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ p.asIdeal},
      ∀ p, (e p).val = toPrimeSpectrum 𝒜 p := by
  let e : ProjectiveSpectrum 𝒜 ≃
      {p : PrimeSpectrum B // p.asIdeal.IsHomogeneous 𝒜 ∧
        ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ p.asIdeal} :=
    { toFun p := ⟨toPrimeSpectrum 𝒜 p, p.asHomogeneousIdeal.isHomogeneous, p.not_irrelevant_le⟩
      invFun p := ⟨⟨p.val.asIdeal, p.property.1⟩, p.val.isPrime, p.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have he : IsInducing e :=
    IsInducing.subtypeVal.of_comp_iff.mp (isInducing_toPrimeSpectrum 𝒜)
  exact ⟨e.toHomeomorphOfIsInducing he, fun _ => rfl⟩

theorem mem_basicOpen_iff (f : B) (p : ProjectiveSpectrum 𝒜) :
    p ∈ ProjectiveSpectrum.basicOpen 𝒜 f ↔ f ∉ p.asHomogeneousIdeal.toIdeal :=
  Iff.rfl

/-- The standard opens indexed by positive-degree homogeneous elements form a basis. -/
theorem isTopologicalBasis_basicOpens :
    IsTopologicalBasis
      (Set.range fun f : {f : B // ∃ d : ℕ, 0 < d ∧ f ∈ 𝒜 d} =>
        (ProjectiveSpectrum.basicOpen 𝒜 f.val : Set (ProjectiveSpectrum 𝒜))) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨f, rfl⟩
    exact (ProjectiveSpectrum.basicOpen 𝒜 f.val).isOpen
  · intro p U hp hU
    obtain ⟨_, ⟨b, rfl⟩, hb, hbU⟩ :=
      (ProjectiveSpectrum.isTopologicalBasis_basic_opens 𝒜).exists_subset_of_mem_open hp hU
    change p ∈ ProjectiveSpectrum.basicOpen 𝒜 b at hb
    rw [ProjectiveSpectrum.basicOpen_eq_union_of_projection] at hb
    obtain ⟨r, hr⟩ := Opens.mem_iSup.mp hb
    have hex : ∃ (d : ℕ) (h : B), 0 < d ∧ h ∈ 𝒜 d ∧ h ∉ p.asHomogeneousIdeal := by
      by_contra! hall
      exact p.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le 𝒜).mpr
        fun d hd h hh => hall d h hd hh)
    obtain ⟨d, h, hd, hh, hhp⟩ := hex
    have hrmem : GradedRing.proj 𝒜 r b ∈ 𝒜 r := by
      rw [GradedRing.proj_apply]
      exact (DirectSum.decompose 𝒜 b r).property
    have hsub : ProjectiveSpectrum.basicOpen 𝒜 (GradedRing.proj 𝒜 r b) ≤
        ProjectiveSpectrum.basicOpen 𝒜 b := by
      rw [ProjectiveSpectrum.basicOpen_eq_union_of_projection 𝒜 b]
      exact le_iSup (fun i => ProjectiveSpectrum.basicOpen 𝒜 (GradedRing.proj 𝒜 i b)) r
    refine ⟨ProjectiveSpectrum.basicOpen 𝒜 (h * GradedRing.proj 𝒜 r b),
      ⟨⟨_, d + r, Nat.add_pos_left hd r, SetLike.mul_mem_graded hh hrmem⟩, rfl⟩, ?_, ?_⟩
    · rw [ProjectiveSpectrum.basicOpen_mul]
      exact ⟨hhp, hr⟩
    · intro q hq
      exact hbU ((ProjectiveSpectrum.basicOpen_mul_le_right 𝒜 h _).trans hsub hq)

theorem basicOpen_inter (f g : B) :
    (ProjectiveSpectrum.basicOpen 𝒜 f : Set (ProjectiveSpectrum 𝒜)) ∩
      (ProjectiveSpectrum.basicOpen 𝒜 g : Set (ProjectiveSpectrum 𝒜)) =
        (ProjectiveSpectrum.basicOpen 𝒜 (f * g) : Set (ProjectiveSpectrum 𝒜)) := by
  rw [ProjectiveSpectrum.basicOpen_mul]
  rfl

theorem mem_zeroLocus_iff (I : HomogeneousIdeal 𝒜) (p : ProjectiveSpectrum 𝒜) :
    p ∈ ProjectiveSpectrum.zeroLocus 𝒜 (I : Set B) ↔ I.toIdeal ≤ p.asHomogeneousIdeal.toIdeal :=
  Iff.rfl

/-- Every closed subset is cut out by a homogeneous ideal. -/
theorem isClosed_iff_zeroLocus (Z : Set (ProjectiveSpectrum 𝒜)) :
    IsClosed Z ↔ ∃ I : HomogeneousIdeal 𝒜, Z = ProjectiveSpectrum.zeroLocus 𝒜 (I : Set B) := by
  constructor
  · intro hZ
    refine ⟨ProjectiveSpectrum.vanishingIdeal Z, ?_⟩
    rw [ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq]
  · rintro ⟨I, rfl⟩
    exact ProjectiveSpectrum.isClosed_zeroLocus 𝒜 (I : Set B)

end SchemeFoundations.HomogeneousSpectrum
