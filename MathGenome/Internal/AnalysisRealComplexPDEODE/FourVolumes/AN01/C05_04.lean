import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C05_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C05_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C05_04
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real

namespace FourVolumes.AN01
open Set Filter Topology

private theorem continuous_reset {f : ℝ → ℝ} {c l : ℝ} {s t : Set ℝ}
    (h : Tendsto f (𝓝[s] c) (𝓝 l)) (ht : ∀ x ∈ t, x ≠ c → x ∈ s) :
    ContinuousWithinAt (fun x => if x = c then l else f x) t c := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx hdist
  by_cases e : x = c
  · subst x
    simpa using hε
  · simpa [e] using hd (ht x hx e) hdist

theorem accumulationOneSided : Specs.FourVolumes.AN01.C05_04.accumulationOneSided := by
  intro f a b c L R hf hc hL hR F hF
  -- On either subinterval the accumulation based at u is F minus F u.
  have endpoints (u v l : ℝ) (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) :
      let g := fun x => if x = c then l else f x
      (ContinuousWithinAt g (Icc u v) u → HasDerivWithinAt F (g u) (Ici u) u) ∧
      (ContinuousWithinAt g (Icc u v) v → HasDerivWithinAt F (g v) (Iic v) v) := by
    let g := fun x => if x = c then l else f x
    have fin (x : ℝ) : {y | y ∈ Icc u x ∧ f y ≠ g y}.Finite := by
      apply (finite_singleton c).subset
      intro y hy
      by_contra h
      exact hy.2 (by simp [g, show y ≠ c from h])
    obtain ⟨hg, _⟩ := integralFiniteChanges f g
      (integrableSubinterval f hf hau huv.le hvb) (fin v)
    have agree : ∀ x ∈ Icc u v, ∃ h : RealIntegrable g u x,
        F x - F u = realIntegral g h := by
      intro x hx
      obtain ⟨hxF, ex⟩ := hF x ⟨hau.trans hx.1, hx.2.trans hvb⟩
      obtain ⟨_, eu⟩ := hF u ⟨hau, huv.le.trans hvb⟩
      obtain ⟨_, hr, split⟩ := integralSplit f hxF hau hx.1
      obtain ⟨h, eh⟩ := integralFiniteChanges f g hr (fin x)
      refine ⟨h, ?_⟩
      rw [ex, eu, eh]
      exact sub_eq_iff_eq_add'.mpr split
    obtain ⟨_, _, left, right⟩ := (fundamentalAccumulation g hg).2 (fun x => F x - F u) agree
    exact ⟨fun h => (hasDerivWithinAt_sub_const_iff (F u)).mp (left huv h),
      fun h => (hasDerivWithinAt_sub_const_iff (F u)).mp (right huv h)⟩
  have dl : HasDerivWithinAt F L (Iic c) c := by
    simpa using (endpoints a c L le_rfl hc.1 hc.2.le).2
      (continuous_reset hL fun _ hx ne => lt_of_le_of_ne hx.2 ne)
  have dr : HasDerivWithinAt F R (Ici c) c := by
    simpa using (endpoints c b R hc.1.le hc.2 le_rfl).1
      (continuous_reset hR fun _ hx ne => lt_of_le_of_ne hx.1 ne.symm)
  have both (e : L = R) : HasDerivAt F L c := by
    subst R
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using dl.union dr
  refine ⟨dl, dr, ⟨?_, fun e => (both e).differentiableAt⟩, both⟩
  intro h
  rw [← dl.derivWithin (uniqueDiffWithinAt_Iic c), ← dr.derivWithin (uniqueDiffWithinAt_Ici c),
    h.derivWithin (uniqueDiffWithinAt_Iic c), h.derivWithin (uniqueDiffWithinAt_Ici c)]

end FourVolumes.AN01
