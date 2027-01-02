import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Capacity
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Ellentuck
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hull
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_03

namespace PC2D1.FND06.C03_08
open Ellentuck Set PC2D1.FND05.SequenceTrees
universe u

theorem analytic_capacitable : Expected.analytic_capacitable.{u} :=
  @Capacity.analytic_capacitable.{u}

section
attribute [local instance 2000] fine

private lemma closedBP {E : Set X} (h : IsClosed E) : BaireMeasurableSet E := by
  simpa only [compl_compl] using h.isOpen_compl.baireMeasurableSet.compl

private lemma schemeBP (F : List ℕ → Set X) (hc : ∀ s, IsClosed (F s)) :
    BaireMeasurableSet (⋃ a : Baire, ⋂ n : ℕ, F (initial a n)) := by
  obtain ⟨m, _, hm⟩ := baire_sigma_algebra X
  letI : MeasurableSpace X := m
  have hi (a : Baire) (n : ℕ) : initial a n = (List.range n).map a := by
    apply List.ext_getElem <;> simp [initial]
  simp_rw [hi]
  apply (hm _).mp
  refine measurableSet_suslin_of_hulls IsMeagre (fun _ => isMeagre_iUnion)
    (fun _ T hs ht => (hm T).mpr (hs.mono ht).baireMeasurableSet) ?_ F
    (fun s => (hm _).mpr (closedBP (hc s)))
  intro E
  refine ⟨closure E, (hm _).mpr (closedBP isClosed_closure), subset_closure, ?_⟩
  intro B hb sub
  by_contra hn
  obtain ⟨U, hu, hub⟩ := contains_basic B ((hm _).mp hb) hn
  have ho := basis.isOpen hu
  obtain ⟨s,A,hv,rfl⟩ := hu
  obtain ⟨x,hx⟩ := inhabitedCone hv
  obtain ⟨y,hy,he⟩ := mem_closure_iff.mp (sub (hub hx)).1 _ ho hx
  exact (sub (hub hy)).2 he
end

theorem analytic_ramsey [p : @PolishSpace X ordinary] (E : Set X) (h : @Analytic.analytic X ordinary p E) :
    CompletelyRamsey E := by
  obtain ⟨F,hc,rfl⟩ := (@C02_03.analytic_iff_closed_scheme X ordinary p E).mp h
  exact baire_ramsey _ (schemeBP F fun s => (hc s).mono refinement)

end PC2D1.FND06.C03_08
