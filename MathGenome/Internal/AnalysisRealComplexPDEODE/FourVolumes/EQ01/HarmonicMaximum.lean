import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Spatial
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HarmonicMaximum
import MathGenome.Internal.LinearPDE.P201.Potential.BallPoisson

open Set Metric FourVolumes.EQ01.Spatial
open scoped Topology
namespace FourVolumes.EQ01.HarmonicMaximum

/-- Restrict to the component before applying the ball mean argument. -/
theorem strongMaximum : Spec.strongMaximum := by
  intro n hn Ω u hd hl x hx hm
  let C : Domain n := ⟨connectedComponentIn (Ω : Set (Space n)) x,
    Ω.isOpen.connectedComponentIn⟩
  have hsub : (C : Set (Space n)) ⊆ Ω := connectedComponentIn_subset _ _
  have hu : P201.MeanValues.IsHarmonic C u :=
    ⟨hd.mono hsub, fun y hy => hl y (hsub hy)⟩
  let S : Set C := {y | u y = u x}
  have hc : Continuous (fun y : C => u y) := hu.1.continuousOn.domRestrict
  have hclosed : IsClosed S := isClosed_eq hc continuous_const
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    change u y = u x at hy
    obtain ⟨r, hr, _, he⟩ := P201.BallPoisson.harmonic_constant_near_max hn C u hu
      y.property (fun z hz => (hm z hz).trans_eq hy.symm)
    have hball : {z : C | (z : Space n) ∈ ball (y : Space n) r} ∈ 𝓝 y :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
    exact Filter.mem_of_superset hball (fun z hz => (he hz).trans hy)
  haveI : PreconnectedSpace C := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hall := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ
    ⟨⟨x, mem_connectedComponentIn hx⟩, rfl⟩
  intro y hy
  change (⟨y, hy⟩ : C) ∈ S
  rw [hall]
  trivial

/-- If all maximizers were interior, their compact set would also be open. -/
theorem boundaryMaximum {n : ℕ} (hn : 1 ≤ n) (Ω : Domain n) (u : Space n → ℝ)
    (hb : Bornology.IsBounded (Ω : Set (Space n))) (hne : (Ω : Set (Space n)).Nonempty)
    (hu : P201.MeanValues.IsHarmonic Ω u) (hc : ContinuousOn u (closure (Ω : Set _))) :
    ∃ a ∈ frontier (Ω : Set _), ∀ y ∈ closure (Ω : Set _), u y ≤ u a := by
  obtain ⟨x, hx, hm⟩ := hb.isCompact_closure.exists_isMaxOn hne.closure hc
  let K := closure (Ω : Set (Space n)) ∩ u ⁻¹' {u x}
  have hK : IsClosed K := hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  by_contra h
  have hi : K ⊆ (Ω : Set (Space n)) := by
    intro a ha
    by_contra ho
    apply h
    rw [Ω.isOpen.frontier_eq]
    exact ⟨a, ⟨ha.1, ho⟩, fun y hy => (hm hy).trans_eq (show u a = u x from ha.2).symm⟩
  have hop : IsOpen K := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have he : u a = u x := ha.2
    have hsub := connectedComponentIn_subset (Ω : Set (Space n)) a
    have heq := strongMaximum hn Ω u hu.1 hu.2 a (hi ha)
      (fun y hy => (hm (subset_closure (hsub hy))).trans_eq he.symm)
    apply Filter.mem_of_superset (Ω.isOpen.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn (hi ha)))
    exact fun y hy => ⟨subset_closure (hsub hy), (heq y hy).trans he⟩
  have hall := (show IsClopen K from ⟨hK, hop⟩).eq_univ ⟨x, hx, rfl⟩
  haveI : NeZero n := ⟨by omega⟩
  apply NormedSpace.unbounded_univ ℝ (Space n)
  rw [← hall]
  exact hb.subset hi

theorem boundaryExtrema : Spec.boundaryExtrema := by
  intro n hn Ω u hb hne hd hl hc
  have hu : P201.MeanValues.IsHarmonic Ω u := ⟨hd, hl⟩
  have hneg : P201.MeanValues.IsHarmonic Ω (-u) :=
    (P201.MeanValues.harmonic_bridge Ω _).mpr ((P201.MeanValues.harmonic_bridge Ω u).mp hu).neg
  obtain ⟨b, hbnd, hmin⟩ := boundaryMaximum hn Ω (-u) hb hne hneg hc.neg
  exact ⟨boundaryMaximum hn Ω u hb hne hu hc, b, hbnd, fun y hy => neg_le_neg_iff.mp (hmin y hy)⟩

end FourVolumes.EQ01.HarmonicMaximum
