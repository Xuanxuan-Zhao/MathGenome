import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PrimeSpectrumTopology

/-! The Zariski topology and principal localizations of a commutative ring. -/

open PrimeSpectrum TopologicalSpace

namespace SchemeFoundations.PrimeSpectrumTopology

theorem zero_ring_spectrum :
    Specs.SchemeFoundations.PrimeSpectrumTopology.zero_ring_spectrum := by
  intro A _ _
  exact PrimeSpectrum.isEmpty_iff_subsingleton.mpr inferInstance

theorem closed_sets : Specs.SchemeFoundations.PrimeSpectrumTopology.closed_sets := by
  intro A _ Z
  exact isClosed_iff_zeroLocus_ideal Z

theorem radical_ideal_correspondence :
    Specs.SchemeFoundations.PrimeSpectrumTopology.radical_ideal_correspondence := by
  intro A _
  refine ⟨vanishingIdeal_zeroLocus_eq_radical, ?_, ?_⟩
  · intro Z hZ
    exact ⟨isRadical_vanishingIdeal Z, (zeroLocus_vanishingIdeal_eq_closure Z).trans hZ.closure_eq⟩
  · intro I J _ hJ
    rw [zeroLocus_subset_zeroLocus_iff, hJ.radical]

theorem closure_of_point : Specs.SchemeFoundations.PrimeSpectrumTopology.closure_of_point := by
  intro A _ p
  exact PrimeSpectrum.closure_singleton p

theorem unique_generic_point :
    Specs.SchemeFoundations.PrimeSpectrumTopology.unique_generic_point := by
  intro A _ Z hZ hirr
  obtain ⟨p, hp⟩ := QuasiSober.sober hirr hZ
  exact ⟨p, hp, fun _ hq => hq.eq hp⟩

theorem closed_point_iff_maximal :
    Specs.SchemeFoundations.PrimeSpectrumTopology.closed_point_iff_maximal := by
  intro A _ p
  exact isClosed_singleton_iff_isMaximal p

theorem principal_open_eq_complement :
    Specs.SchemeFoundations.PrimeSpectrumTopology.principal_open_eq_complement := by
  intro A _ f
  rw [zeroLocus_span, basicOpen_eq_zeroLocus_compl]

theorem principal_open_basis :
    Specs.SchemeFoundations.PrimeSpectrumTopology.principal_open_basis := by
  intro A _
  exact isTopologicalBasis_basic_opens

theorem principal_open_intersection :
    Specs.SchemeFoundations.PrimeSpectrumTopology.principal_open_intersection := by
  intro A _ f g
  exact congrArg (fun U : Opens (PrimeSpectrum A) => (U : Set (PrimeSpectrum A)))
    (basicOpen_mul f g).symm

theorem principal_open_cover :
    Specs.SchemeFoundations.PrimeSpectrumTopology.principal_open_cover := by
  intro A _ ι f
  rw [← iSup_basicOpen_eq_top_iff (f := f),
    ← Opens.coe_inj, Opens.coe_iSup, Opens.coe_top]

theorem spectrum_quasi_compact :
    Specs.SchemeFoundations.PrimeSpectrumTopology.spectrum_quasi_compact := by
  intro A _
  exact isCompact_univ

theorem principal_open_quasi_compact :
    Specs.SchemeFoundations.PrimeSpectrumTopology.principal_open_quasi_compact := by
  intro A _ f
  exact isCompact_basicOpen f

theorem principal_localization :
    Specs.SchemeFoundations.PrimeSpectrumTopology.principal_localization := by
  intro A _ f
  let B := Localization.Away f
  let contract := comap (algebraMap A B)
  have embedding : Topology.IsEmbedding contract :=
    (localization_away_isOpenEmbedding B f).toIsEmbedding
  have range_eq : Set.range contract = (basicOpen f : Set (PrimeSpectrum A)) :=
    localization_away_comap_range B f
  let e := embedding.toHomeomorph.trans (Homeomorph.setCongr range_eq)
  have apply_eq (q : PrimeSpectrum B) : (e q).val = contract q := rfl
  refine ⟨e, apply_eq, ?_⟩
  intro g n
  have mem_open (q : PrimeSpectrum B) :
      q ∈ basicOpen (Localization.mk g (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f)) ↔
        (e q).val ∈ basicOpen g := by
    simp only [mem_basicOpen, apply_eq, Localization.mk_eq_mk', IsLocalization.mk'_mem_iff]
    rfl
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (mem_open q).mp hq
  · intro hp
    refine ⟨e.symm p, (mem_open (e.symm p)).mpr ?_, e.apply_symm_apply p⟩
    rw [e.apply_symm_apply]
    exact hp

end SchemeFoundations.PrimeSpectrumTopology
