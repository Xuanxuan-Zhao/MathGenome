import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLattice
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClFlat
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

open Filter Topology
open scoped Topology

namespace YeChenII

/-- The two real basis vectors also generate the lattice over the integers. -/
theorem exists_flatLatticeBasis : ClLatticeSpec.exists_flatLatticeBasis_type := by
  intro Λ
  let := ZLattice.module_free ℝ Λ.carrier
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ.carrier) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ.carrier,
      Complex.finrank_real_complex]
  let b := (Module.Free.chooseBasis ℤ Λ.carrier).reindex (Fintype.equivFinOfCardEq hcard)
  exact ⟨b.ofZLatticeBasis ℝ Λ.carrier, b.ofZLatticeBasis_span ℝ⟩

theorem flatFundamentalDomain_bounded : ClLatticeSpec.flatFundamentalDomain_bounded_type := by
  intro b
  exact ZSpan.fundamentalDomain_isBounded b

private theorem flatProjection_eq_iff (Λ : FullLattice) {z w : ℂ} :
    flatProjection Λ z = flatProjection Λ w ↔ z - w ∈ Λ.carrier :=
  QuotientAddGroup.eq_iff_sub_mem

private theorem flatProjection_surjective (Λ : FullLattice) :
    Function.Surjective (flatProjection Λ) :=
  QuotientAddGroup.mk_surjective

theorem flatFundamentalDomain_unique : ClLatticeSpec.flatFundamentalDomain_unique_type := by
  intro Λ b hb u
  obtain ⟨z, rfl⟩ := flatProjection_surjective Λ u
  have hproj : flatProjection Λ (ZSpan.fract b z) = flatProjection Λ z := by
    apply (flatProjection_eq_iff Λ).2
    rw [ZSpan.fract_apply, show z - (ZSpan.floor b z : ℂ) - z = -(ZSpan.floor b z : ℂ) by abel,
      ← hb]
    exact neg_mem (ZSpan.floor b z).property
  refine ⟨ZSpan.fract b z, ⟨ZSpan.fract_mem_fundamentalDomain b z, hproj⟩, ?_⟩
  rintro w ⟨hw, heq⟩
  have hdiff : -w + z ∈ Submodule.span ℤ (Set.range b) := by
    rw [add_comm, ← sub_eq_add_neg, hb]
    exact (flatProjection_eq_iff Λ).1 heq.symm
  exact (ZSpan.fract_eq_self.mpr hw).symm.trans ((ZSpan.fract_eq_fract b w z).2 hdiff)

theorem flatProjection_covering : ClLatticeSpec.flatProjection_covering_type := by
  intro Λ
  have hd : IsDiscrete (Λ.carrier.toAddSubgroup : Set ℂ) := ⟨Λ.discrete⟩
  exact (Λ.carrier.toAddSubgroup.isAddQuotientCoveringMap_of_comm hd).isCoveringMap

theorem flatTorus_compact : ClLatticeSpec.flatTorus_compact_type := by
  intro Λ
  obtain ⟨b, hb⟩ := exists_flatLatticeBasis Λ
  have himage : flatProjection Λ '' parallelepiped b = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    obtain ⟨z, ⟨hz, hp⟩, _⟩ := flatFundamentalDomain_unique Λ b hb u
    exact ⟨z, ZSpan.fundamentalDomain_subset_parallelepiped b hz, hp⟩
  rw [← himage]
  exact b.parallelepiped.isCompact.image (flatProjection_covering Λ).continuous

theorem flatTorus_connected : ClLatticeSpec.flatTorus_connected_type := by
  intro Λ
  rw [← (flatProjection_surjective Λ).range_eq]
  exact isConnected_range (flatProjection_covering Λ).continuous

theorem flatProjection_localCoordinates : ClLatticeSpec.flatProjection_localCoordinates_type := by
  intro Λ z
  obtain ⟨e, he, hz⟩ := exists_flatChart Λ z
  refine ⟨e, he, hz, fun w hw => ?_⟩
  change e (flatProjection Λ w) = w
  rw [← he hw, e.right_inv hw]

theorem flatChart_transition : ClLatticeSpec.flatChart_transition_type := by
  intro Λ e e' he he' z hz hz'
  let U := e.target ∩ e.symm ⁻¹' e'.source
  let d : ℂ → ℂ := fun w => e' (e.symm w) - w
  have hopen : IsOpen U := e.isOpen_inter_preimage_symm e'.open_source
  have hzU : z ∈ U := ⟨hz, hz'⟩
  have hd : Set.MapsTo d U (Λ.carrier : Set ℂ) := by
    intro w hw
    have hw' := e'.map_source hw.2
    apply (flatProjection_eq_iff Λ).1
    rw [← he' hw', ← he hw.1, e'.left_inv hw.2]
  have hcont : ContinuousOn d U :=
    (e'.continuousOn.comp (e.symm.continuousOn.mono Set.inter_subset_left)
      Set.inter_subset_right).sub continuous_id.continuousOn
  have hlim := (hcont z hzU).tendsto_nhdsWithin hd
  have hdiscrete : IsDiscrete (Λ.carrier : Set ℂ) := ⟨Λ.discrete⟩
  rw [hopen.nhdsWithin_eq hzU, nhdsWithin_of_mem_discrete hdiscrete (hd hzU)] at hlim
  refine ⟨⟨d z, hd hzU⟩, ?_⟩
  filter_upwards [tendsto_pure.mp hlim] with w hw
  exact (eq_add_of_sub_eq hw).trans (add_comm _ _)

theorem exists_flatCoordinateEquiv : ClLatticeSpec.exists_flatCoordinateEquiv_type := by
  intro Λ
  obtain ⟨b, hb⟩ := exists_flatLatticeBasis Λ
  exact ⟨b, flatBasisEquiv Λ b hb, hb, flatBasisEquiv_projection Λ b hb⟩

end YeChenII
