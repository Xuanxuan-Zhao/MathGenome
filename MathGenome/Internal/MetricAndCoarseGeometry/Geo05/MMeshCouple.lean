import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MGlue
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MOptimal
import Mathlib.Data.Fin.Tuple.Basic
import Batteries.Tactic.OpenPrivate

/-! Joint laws of successive mesh positions for D03.02. -/

open MeasureTheory

universe u

namespace Geo05

open private map_probability_map from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MGlue

/-- Arbitrary laws on a finite mesh admit a joint law with optimal adjacent couplings. -/
theorem exists_optimal_mesh_law {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (n : ℕ) (μ : Fin (n + 1) → ProbabilityMeasure X) :
    ∃ P : ProbabilityMeasure (Fin (n + 1) → X),
      (∀ i, P.map (fun x ↦ x i) = μ i) ∧
      (∀ i : Fin n, IsOptimalCoupling (μ i.castSucc) (μ i.succ)
        (P.map (fun x ↦ (x i.castSucc, x i.succ)))) := by
  induction n with
  | zero =>
    let constant : X → Fin 1 → X := fun x _ ↦ x
    have hconstant : Measurable constant := measurable_pi_iff.mpr fun _ ↦ measurable_id
    refine ⟨(μ 0).map constant, ?_, fun i ↦ i.elim0⟩
    intro i
    rw [Fin.fin_one_eq_zero i, map_probability_map _ hconstant (measurable_pi_apply 0)]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  | succ n ih =>
    obtain ⟨P, hmarginal, hoptimal⟩ := ih (fun i ↦ μ i.castSucc)
    let e : (Fin (n + 1) → X) → X := fun x ↦ x (Fin.last n)
    have he : Measurable e := measurable_pi_apply _
    obtain ⟨q, hq⟩ := exists_optimalCoupling (μ (Fin.last n).castSucc) (μ (Fin.last (n + 1)))
    have hqfst : q.map Prod.fst = P.map e := hq.1.1.trans (hmarginal (Fin.last n)).symm
    obtain ⟨r, hr, hpair⟩ := exists_glued_law P e q he hqfst
    let append : (Fin (n + 1) → X) × X → (Fin (n + 2) → X) :=
      fun z ↦ Fin.snoc z.1 z.2
    have happend : Measurable append := by
      refine measurable_pi_iff.mpr (Fin.lastCases ?_ ?_)
      · simpa only [append, Fin.snoc_last] using
          (measurable_snd : Measurable (Prod.snd : (Fin (n + 1) → X) × X → X))
      · intro i
        simpa only [Function.comp_def, append, Fin.snoc_castSucc] using
          (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ X) i).comp measurable_fst
    have hlast : r.map Prod.snd = μ (Fin.last (n + 1)) := by
      have h := congrArg (fun p : ProbabilityMeasure (X × X) ↦ p.map Prod.snd) hpair
      have hmap : Measurable (fun z : (Fin (n + 1) → X) × X ↦ (e z.1, z.2)) :=
        (he.comp measurable_fst).prodMk measurable_snd
      rw [map_probability_map r hmap measurable_snd] at h
      exact h.trans hq.1.2
    refine ⟨r.map append, Fin.lastCases ?_ ?_, Fin.lastCases ?_ ?_⟩
    · rw [map_probability_map r happend (measurable_pi_apply _)]
      simpa only [Function.comp_def, append, Fin.snoc_last] using hlast
    · intro i
      rw [map_probability_map r happend (measurable_pi_apply _), ← hmarginal i, ← hr,
        map_probability_map r measurable_fst (measurable_pi_apply i)]
      simp only [Function.comp_def, append, Fin.snoc_castSucc]
    · rw [map_probability_map r happend
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _))]
      simpa only [Function.comp_def, append, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last,
        ← hpair, e] using hq
    · intro i
      have hprev : (r.map append).map (fun x ↦ (x i.castSucc.castSucc, x i.castSucc.succ)) =
          P.map (fun x ↦ (x i.castSucc, x i.succ)) := by
        rw [map_probability_map r happend
            ((measurable_pi_apply _).prodMk (measurable_pi_apply _)),
          ← hr, map_probability_map r measurable_fst
            ((measurable_pi_apply _).prodMk (measurable_pi_apply _))]
        simp only [Function.comp_def, append, Fin.succ_castSucc, Fin.snoc_castSucc]
      rw [hprev]
      exact hoptimal i

end Geo05
