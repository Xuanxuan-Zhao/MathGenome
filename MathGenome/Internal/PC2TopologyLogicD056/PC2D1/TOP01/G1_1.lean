import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_1

open Set D10Topology.Ch04
open scoped Topology
universe u

namespace PC2D1.TOP01

variable {X : Type u}

def properFamily (A : Set (Set X)) : Prop := Specs.PC2D1.TOP01.properFamily A
def ultraFamily (A : Set (Set X)) : Prop := Specs.PC2D1.TOP01.ultraFamily A
def hasFIP (A : Set (Set X)) : Prop := Specs.PC2D1.TOP01.hasFIP A
def converges [TopologicalSpace X] (A : Set (Set X)) (x : X) : Prop :=
  Specs.PC2D1.TOP01.converges A x

theorem properFamily_iff_filter (A : Set (Set X)) :
    properFamily A ↔ ∃! F : Filter X, F.sets = A ∧ F.NeBot := by
  rw [← D10Topology.Ch04.properFamily_iff_filter]
  constructor
  · rintro ⟨hu, he, hi, hm⟩
    exact ⟨⟨univ, hu⟩, he, hm, hi⟩
  · rintro ⟨⟨S, hS⟩, he, hm, hi⟩
    exact ⟨hm S hS univ (subset_univ S), he, hi, hm⟩

theorem properFamily_sets (F : Filter X) : properFamily F.sets ↔ F.NeBot := by
  rw [properFamily_iff_filter]
  constructor
  · rintro ⟨G, ⟨h, hG⟩, _⟩
    exact Filter.filter_eq h ▸ hG
  · exact fun h => ⟨F, ⟨rfl, h⟩, fun _ hG => Filter.filter_eq hG.1⟩

theorem finite_intersections (A : Set (Set X)) (h : properFamily A)
    (B : Set (Set X)) (hBA : B ⊆ A) (hB : B.Finite) : ⋂₀ B ∈ A := by
  obtain ⟨F, ⟨rfl, _⟩, _⟩ := (properFamily_iff_filter A).mp h
  exact filter_finite_intersections F B hB hBA

theorem no_properFamily [IsEmpty X] (A : Set (Set X)) : ¬ properFamily A := by
  intro h
  exact h.2.1 (h.2.2.2 univ h.1 ∅ (fun x _ => isEmptyElim x))

theorem isUltrafilter_iff_bundled (F : Filter X) :
    D10Topology.Ch05.IsUltrafilter F ↔ ∃ U : Ultrafilter X, U.toFilter = F :=
  D10Topology.Ch05.isUltrafilter_iff_mathlib F

theorem ultraFamily_sets (F : Filter X) :
    ultraFamily F.sets ↔ D10Topology.Ch05.IsUltrafilter F := by
  constructor
  · rintro ⟨hp, hm⟩
    exact ⟨(properFamily_sets F).mp hp, fun G hG hGF =>
      Filter.filter_eq (hm G.sets ((properFamily_sets G).mpr hG) hGF)⟩
  · rintro ⟨hp, hm⟩
    refine ⟨(properFamily_sets F).mpr hp, ?_⟩
    intro B hB hFB
    obtain ⟨G, ⟨rfl, hG⟩, _⟩ := (properFamily_iff_filter B).mp hB
    exact congrArg Filter.sets (hm G hG hFB)

theorem ultraFamily_iff_ultrafilter (A : Set (Set X)) :
    ultraFamily A ↔ ∃! U : Ultrafilter X, U.toFilter.sets = A := by
  constructor
  · intro h
    obtain ⟨F, ⟨rfl, _⟩, _⟩ := (properFamily_iff_filter A).mp h.1
    obtain ⟨U, rfl⟩ := (isUltrafilter_iff_bundled F).mp ((ultraFamily_sets F).mp h)
    exact ⟨U, rfl, fun _ hV => Ultrafilter.coe_injective (Filter.filter_eq hV)⟩
  · rintro ⟨U, rfl, _⟩
    exact (ultraFamily_sets _).mpr ((isUltrafilter_iff_bundled _).mpr ⟨U, rfl⟩)

theorem converges_iff_le [TopologicalSpace X] (F : Filter X) (x : X) :
    converges F.sets x ↔ F ≤ 𝓝 x :=
  ⟨fun h _ hN => h _ hN, fun h _ hN => h hN⟩

theorem hasFIP_iff (A : Set (Set X)) : hasFIP A ↔ D10Topology.Ch05.HasFIP A :=
  Iff.rfl

end PC2D1.TOP01
