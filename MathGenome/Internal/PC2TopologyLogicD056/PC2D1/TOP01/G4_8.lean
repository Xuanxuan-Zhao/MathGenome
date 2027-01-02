import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G4_8
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Fortissimo
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G4_6

open Set Filter
open scoped Topology
universe u
namespace PC2D1.TOP01.Fortissimo

theorem compactRestrictionCounterexample : Expected.compactRestrictionCounterexample.{u} := by
  classical
  intro D hD
  letI := D10Topology.Ch18.Fortissimo.topology D
  let := hausdorff D
  let F := {f : C(Option D, Bool) | f none = false}
  let g := (range (some : D → Option D)).boolIndicator
  let A := {f : Option D → Bool | ∃ S : Set D, S.Finite ∧ f = (some '' S).boolIndicator}
  have hAF : A ⊆ J '' F := by
    rintro _ ⟨S, hS, rfl⟩
    have hc : IsClopen (some '' S) :=
      ⟨(hS.image some).isClosed, D10Topology.Ch18.Fortissimo.open_of_not_mem_none D (by simp)⟩
    exact ⟨⟨_, (continuous_boolIndicator_iff_isClopen _).mpr hc⟩,
      (notMem_iff_boolIndicator _ _).mp (by simp), rfl⟩
  have approxOn : ∀ T : Set (Option D), T.Finite → ∃ f ∈ A, EqOn f g T := by
    intro T hT
    let S := some ⁻¹' T
    refine ⟨_, ⟨S, hT.preimage (Option.some_injective D).injOn, rfl⟩, ?_⟩
    rintro (_ | d) hx
    · exact ((notMem_iff_boolIndicator _ _).mp (by simp)).trans
        ((notMem_iff_boolIndicator _ _).mp (by simp)).symm
    · exact ((mem_iff_boolIndicator (some '' S) (some d)).mp ⟨d, hx, rfl⟩).trans
        ((mem_iff_boolIndicator (range some) (some d)).mp ⟨d, rfl⟩).symm
  have hA : g ∈ closure A := by
    choose f hf he using fun T : Finset (Option D) => approxOn T T.finite_toSet
    apply mem_closure_of_tendsto (f := f) (b := atTop) _ (Eventually.of_forall hf)
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({x} : Finset (Option D))] with T hT
    exact (he T (hT (Finset.mem_singleton_self x))).symm
  have hg : g ∈ productClosure F := closure_mono hAF hA
  have hd : ¬ ContinuousAt g none := by
    intro h
    have hn : g none = false := (notMem_iff_boolIndicator _ _).mp (by simp)
    have hu : {false} ∈ 𝓝 (g none) := by
      rw [hn]
      exact (isOpen_discrete _).mem_nhds rfl
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.mp (omitted_limit D).1 _ (h hu)
    exact (notMem_iff_boolIndicator _ _).mpr hx hx'
  have exclude (H : Set C(Option D, Bool)) (h : F ⊆ H) (hc : IsClosed (J '' H)) :
      False := by
    obtain ⟨f, _, he⟩ := closure_minimal (image_mono h) hc hg
    exact hd (he ▸ (show ContinuousAt (J f) none from f.continuous.continuousAt))
  refine ⟨?_, fun _ => Set.toFinite _, ?_, ?_, hAF, approxOn, hA, hg, hd,
    exclude F Subset.rfl, ?_⟩
  · exact isClosed_induced_iff.mpr
      ⟨(fun f : Option D → Bool => f none) ⁻¹' {false},
        isClosed_singleton.preimage (continuous_apply none), rfl⟩
  · intro K hK
    let := (compact_finite D K hK).to_subtype
    exact ⟨inferInstance, continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology⟩
  · intro K hK x hx E hE
    apply mem_nhdsWithin.mpr
    refine ⟨(K \ {x})ᶜ, ((compact_finite D K hK).sdiff).isClosed.isOpen_compl,
      by simp, ?_⟩
    intro t ht f
    have he : t = x := by_contra fun h => ht.1 ⟨ht.2, h⟩
    rw [he]
    exact refl_mem_uniformity hE
  · rintro ⟨H, h, hc⟩
    exact exclude H h (compactNecessity hc).1

end PC2D1.TOP01.Fortissimo
