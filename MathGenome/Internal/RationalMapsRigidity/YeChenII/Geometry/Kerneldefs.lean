import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Kerneldefs

open Filter Set
open D12Complex (SphereCoordinate)
open D12Complex.Chordal (chordal chordal_half_chord chordal_nonneg chordal_eq_zero_iff
  stereographic continuous_stereographic)

noncomputable section

namespace YeChenII

open DiskSpec (S UnitPhase sphereFinite IsDomain)

@[inherit_doc KerneldefsSpec.scaledSphereChart]
abbrev scaledSphereChart := KerneldefsSpec.scaledSphereChart

@[inherit_doc KerneldefsSpec.scaledComplement]
abbrev scaledComplement := KerneldefsSpec.scaledComplement

@[inherit_doc KerneldefsSpec.scaledDomain]
abbrev scaledDomain := KerneldefsSpec.scaledDomain

@[inherit_doc KerneldefsSpec.planeComplement]
abbrev planeComplement := KerneldefsSpec.planeComplement

@[inherit_doc KerneldefsSpec.pointedKernel]
abbrev pointedKernel := KerneldefsSpec.pointedKernel

abbrev pointedKernelBoundaryDistance := KerneldefsSpec.pointedKernelBoundaryDistance

abbrev pointedKernelCoveringRadius := KerneldefsSpec.pointedKernelCoveringRadius

@[inherit_doc KerneldefsSpec.TendstoSphericalHausdorff]
abbrev TendstoSphericalHausdorff := @KerneldefsSpec.TendstoSphericalHausdorff

theorem scaledDomain_eq_planeComplement
    (c : SphereCoordinate) (u : UnitPhase) (x : S) (s : ℝ) (U : Set S) :
    scaledDomain c u x s U = planeComplement (scaledComplement c u x s U) := by
  classical
  ext z
  change (DiskSpec.A c u x s z ∈ U) ↔ ¬ (DiskSpec.A c u x s z ∉ U)
  exact not_not.symm

theorem isDomain_pointedKernel (E : Set S) (hE : IsClosed E)
    (hzero : sphereFinite 0 ∉ E) : IsDomain (pointedKernel E) := by
  have hmem : (0 : ℂ) ∈ planeComplement E := hzero
  have hopen : IsOpen (planeComplement E) :=
    (hE.preimage D12Complex.continuous_sphereFinite).isOpen_compl
  exact ⟨⟨0, mem_connectedComponentIn hmem⟩, hopen.connectedComponentIn,
    isPreconnected_connectedComponentIn⟩

private theorem continuous_planeSphereDistance :
    Continuous (fun p : ℂ × DiskSpec.S =>
      DiskSpec.sphericalDist (DiskSpec.sphereFinite p.1) p.2) := by
  simp only [DiskSpec.sphericalDist, chordal_half_chord]
  exact Real.continuous_arcsin.comp
    (((continuous_stereographic.comp
      (D12Complex.continuous_sphereFinite.comp continuous_fst)).dist
      (continuous_stereographic.comp continuous_snd)).div_const 2)

theorem eventuallyContainsCompacts_pointedKernel {ι : Type*}
    {l : Filter ι} {F : ι → Set S} {E : Set S} (hE : IsClosed E)
    (_hzero : sphereFinite 0 ∉ E) (hlim : TendstoSphericalHausdorff l F E) :
    LimitSpec.EventuallyContainsCompacts l (fun i => planeComplement (F i)) (pointedKernel E) := by
  classical
  intro K hK hsub
  let distance (p : ℂ × DiskSpec.S) := DiskSpec.sphericalDist (DiskSpec.sphereFinite p.1) p.2
  have hsep : ∀ p ∈ K ×ˢ E, 0 < distance p := by
    intro p hp
    have hfinite : DiskSpec.sphereFinite p.1 ∉ E :=
      connectedComponentIn_subset (planeComplement E) 0 (hsub hp.1)
    have hne : DiskSpec.sphereFinite p.1 ≠ p.2 := fun heq => hfinite (heq.symm ▸ hp.2)
    exact Real.arcsin_pos.mpr
      (lt_of_le_of_ne (chordal_nonneg _ _) (Ne.symm ((chordal_eq_zero_iff _ _).not.mpr hne)))
  have huniform : ∃ ε > 0, ∀ p ∈ K ×ˢ E, ε ≤ distance p := by
    by_cases h : (K ×ˢ E).Nonempty
    · obtain ⟨p, hp, hmin⟩ :=
        (hK.prod hE.isCompact).exists_isMinOn h continuous_planeSphereDistance.continuousOn
      exact ⟨distance p, hsep p hp, fun _ hq => hmin hq⟩
    · exact ⟨1, zero_lt_one, fun p hp => (h ⟨p, hp⟩).elim⟩
  obtain ⟨ε, hε, hbound⟩ := huniform
  filter_upwards [hlim ε hε] with i hi
  intro z hz hbad
  obtain ⟨q, hq, hdist⟩ := hi.1 (DiskSpec.sphereFinite z) hbad
  exact (not_lt_of_ge (hbound (z, q) ⟨hz, hq⟩)) hdist

end YeChenII
