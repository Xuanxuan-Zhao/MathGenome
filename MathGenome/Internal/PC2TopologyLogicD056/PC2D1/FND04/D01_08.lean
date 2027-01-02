import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Kleene
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TwoChoice

namespace PC2D1.FND04.D01_08
open Realizability PairData
universe u v

theorem extractSelector : selector := by
  intro p ρ e x y B h
  rw [realizes.eq_def] at h
  have run : ∀ n, ∃ w ∈ Kleene.app e n,
      realizes p (Function.update ρ x n) w (.ex y B) := h.2
  have total (n : Nat) : (Kleene.app e n).Dom := by
    obtain ⟨_, ⟨d, _⟩, _⟩ := run n
    exact d
  let out (n : Nat) := (Kleene.app e n).get (total n)
  have hout (n : Nat) : out n ∈ Kleene.app e n := Part.get_mem (total n)
  have comput : Computable out := by
    apply (Kleene.representation _).mpr
    exact ⟨e, funext fun n => Part.eq_some_iff.mpr (hout n)⟩
  refine ⟨_, _, Pair.fstT_pr.to_comp.comp comput, Pair.sndT_pr.to_comp.comp comput, ?_⟩
  intro n
  refine ⟨⟨out n, hout n, rfl, rfl⟩, ?_⟩
  obtain ⟨w, hw, hr⟩ := run n
  rw [Part.mem_unique hw (hout n), realizes.eq_def] at hr
  exact hr.2

theorem choiceBoundary : Expected.{u,v} :=
  ⟨extractSelector, TwoChoice.excludedMiddle⟩

end PC2D1.FND04.D01_08
