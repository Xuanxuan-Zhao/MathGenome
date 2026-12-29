import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U041.StrictLevels

/-! R057-P1-02-041. Strict superlevel estimates for the weak extension. -/
open MeasureTheory Filter Set
open scoped Topology

namespace P102.U2.CZWeak

/-- Set form of Fatou's argument at an unchanged strict threshold. -/
theorem strictLevel_le_of_tendsto_ae :
    Specs.P102.U2.CZWeak.strictLevel_le_of_tendsto_ae := by
  intro d u h b B t _ht _hb _hB hb hu bound
  let tailSet (N : ℕ) := {x : Point d | ∀ n ≥ N, t < ‖u n x‖}
  have inc : Monotone tailSet := by
    intro i j hij x hx n hn
    exact hx n (hij.trans hn)
  have cover : {x | t < ‖h x‖} ≤ᵐ[volume] ⋃ N, tailSet N := by
    filter_upwards [hu] with x hx
    intro hxt
    exact mem_iUnion.mpr (eventually_atTop.1 (hx.norm.eventually (lt_mem_nhds hxt)))
  refine (measure_mono_ae cover).trans ?_
  rw [inc.measure_iUnion]
  refine iSup_le fun N => ge_of_tendsto (ENNReal.tendsto_ofReal hb) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (measure_mono (show tailSet N ⊆ {x | t < ‖u n x‖} from
    fun _ hx => hx n hn)).trans (bound n)

/-- Global convergence in measure gives an a.e. convergent subsequence. -/
theorem strictLevel_le_of_tendstoInMeasure :
    Specs.P102.U2.CZWeak.strictLevel_le_of_tendstoInMeasure := by
  intro d u h b B t ht hb hB hlim hu bound
  obtain ⟨s, hs, hae⟩ := hu.exists_seq_tendsto_ae
  exact strictLevel_le_of_tendsto_ae (u ∘ s) h (b ∘ s) B t ht
    (fun n => hb (s n)) hB (hlim.comp hs.tendsto_atTop) hae (fun n => bound (s n))

end P102.U2.CZWeak
