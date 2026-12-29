import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C03_03
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

namespace FourVolumes.AN01.C03_03

universe u

theorem compactExtrema {X : Type u} [MetricSpace X] {K : Set X}
    (hc : IsCompact K) (hne : K.Nonempty) (f : K → ℝ) (hf : Continuous f) :
    ∃ p q : K, ∀ x, f p ≤ f x ∧ f x ≤ f q := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have hu : (Set.univ : Set K).Nonempty := ⟨hne.to_subtype.some, Set.mem_univ _⟩
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn hu hf.continuousOn
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMaxOn hu hf.continuousOn
  exact ⟨p, q, fun x => ⟨isMinOn_univ_iff.mp hp x, isMaxOn_univ_iff.mp hq x⟩⟩

theorem compactBounded {X : Type u} [MetricSpace X] {K : Set X}
    (hc : IsCompact K) (hne : K.Nonempty) :
    (∀ f : K → ℝ, Continuous f → ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧
    (∀ f : K → ℂ, Continuous f → ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) := by
  constructor <;> intro f hf <;>
    obtain ⟨_, q, h⟩ := compactExtrema hc hne _ hf.norm <;>
    exact ⟨‖f q‖, fun x => (h x).2⟩

theorem intervalValues {a b : ℝ} (hab : a ≤ b) (f : Set.Icc a b → ℝ)
    (hf : Continuous f) (y : ℝ)
    (hy : y ∈ Set.uIcc (f ⟨a, le_rfl, hab⟩) (f ⟨b, hab, le_rfl⟩)) :
    ∃ x, f x = y := by
  let : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  rcases Set.mem_uIcc.mp hy with h | h
  · exact intermediate_value_univ (f := f) ⟨a, le_rfl, hab⟩ ⟨b, hab, le_rfl⟩ hf (Set.mem_Icc.mpr h)
  · exact intermediate_value_univ (f := f) ⟨b, hab, le_rfl⟩ ⟨a, le_rfl, hab⟩ hf (Set.mem_Icc.mpr h)

end FourVolumes.AN01.C03_03
