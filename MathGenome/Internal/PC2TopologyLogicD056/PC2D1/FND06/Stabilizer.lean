import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Stabilizer
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable

namespace PC2D1.FND06
open Filter Set TopologicalSpace

universe u v

private theorem translate_eventually {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {p : K → Prop} (h : ∀ᶠ g in residual K, p g) (a : K) :
    ∀ᶠ g in residual K, p (g * a) := by
  have ht : Tendsto (Homeomorph.mulRight a) (residual K) (residual K) :=
    (Homeomorph.mulRight a).residual_map_eq.le
  exact ht.eventually h

/-- The right translates of a nonempty open approximation cover the group
using only a countable dense set of periods. -/
theorem invariant_baire_dichotomy {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [SecondCountableTopology K] {D S : Set K}
    (hd : Dense D) (hs : BaireMeasurableSet S)
    (hi : ∀ g, ∀ d ∈ D, g * d ∈ S ↔ g ∈ S) :
    IsMeagre S ∨ S ∈ residual K := by
  obtain ⟨U, hu, he⟩ := BaireMeasurableSet.iff_residualEq_isOpen.mp hs
  rw [eventuallyEqSet_iff] at he
  by_cases hn : U.Nonempty
  · right
    obtain ⟨T, ht, hc, hd'⟩ := hd.exists_countable_dense_subset
    have hall : ∀ᶠ g in residual K, ∀ d ∈ T, g * d ∈ S ↔ g * d ∈ U :=
      (eventually_countable_ball hc).mpr fun d _ => translate_eventually he d
    filter_upwards [hall] with g hg
    obtain ⟨d, hdT, hgd⟩ := hd'.exists_mem_open
      (hu.preimage (Homeomorph.mulLeft g).continuous)
      (hn.preimage (Homeomorph.mulLeft g).surjective)
    exact (hi g d (ht hdT)).mp ((hg d hdT).mpr hgd)
  · left
    filter_upwards [he] with g hg
    exact fun h => hn ⟨g, hg.mp h⟩

/-- Compare a point and its translate on the comeager side of every
Boolean coordinate of an injective Borel code. -/
private theorem invariant_map_match {K X : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [PolishSpace K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace X] [StandardBorelSpace X] {D : Set K} (hd : Dense D)
    (f : K → X) (hf : Measurable f) (hi : ∀ g, ∀ d ∈ D, f (g * d) = f g)
    (a : K) : ∃ g, f (g * a) = f g := by
  obtain ⟨c, hc, hci⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have hall : ∀ᶠ g in residual K, ∀ n : ℕ, c (f (g * a)) n = c (f g) n := by
    apply eventually_countable_forall.mpr
    intro n
    let S := {g : K | c (f g) n = true}
    have hs : MeasurableSet S :=
      measurableSet_eq_fun ((measurable_pi_apply n).comp (hc.comp hf)) measurable_const
    have hinv : ∀ g, ∀ d ∈ D, g * d ∈ S ↔ g ∈ S := by
      intro g d h
      simp only [S, mem_ofPred_eq, hi g d h]
    rcases invariant_baire_dichotomy hd hs.baireMeasurableSet hinv with hm | hr
    · have h : ∀ᶠ g in residual K, c (f g) n ≠ true := hm
      filter_upwards [h, translate_eventually h a] with g hg hga
      simp only [Bool.not_eq_true] at hg hga
      exact hga.trans hg.symm
    · have h : ∀ᶠ g in residual K, c (f g) n = true := hr
      filter_upwards [h, translate_eventually h a] with g hg hga
      exact hga.trans hg.symm
  obtain ⟨g, hg⟩ := (dense_of_mem_residual hall).nonempty
  exact ⟨g, hci (funext hg)⟩

theorem closed_stabilizer {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (hm : Measurable (fun p : G × X => p.1 • p.2)) (x : X) :
    IsClosed (MulAction.stabilizer G x : Set G) := by
  let H := MulAction.stabilizer G x
  let K := H.topologicalClosure
  have : PolishSpace K := H.isClosed_topologicalClosure.polishSpace
  let i : H → K := inclusion (show (H : Set G) ⊆ K from H.le_topologicalClosure)
  have hd : Dense (range i) :=
    (denseRange_inclusion_iff (show (H : Set G) ⊆ K from H.le_topologicalClosure)).mpr
      subset_rfl
  let f : K → X := fun g => (g : G) • x
  have hf : Measurable f := hm.comp (measurable_subtype_coe.prodMk measurable_const)
  have hi : ∀ g, ∀ d ∈ range i, f (g * d) = f g := by
    rintro g _ ⟨d, rfl⟩
    change ((g : G) * (d : G)) • x = (g : G) • x
    rw [mul_smul, show (d : G) • x = x from d.property]
  apply isClosed_of_closure_subset
  intro a ha
  obtain ⟨g, hg⟩ := invariant_map_match hd f hf hi ⟨a, ha⟩
  change ((g : G) * a) • x = (g : G) • x at hg
  rw [mul_smul] at hg
  exact MulAction.mem_stabilizer_iff.mpr (MulAction.injective (g : G) hg)

end PC2D1.FND06
