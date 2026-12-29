import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C04_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C04_05
import MathGenome.NumericalAnalysis.Topics.NumAnalysis206.Newton

open Set
open Specs.NumAnalysis206.Newton

namespace FourVolumes.AN01

/-- Newton's invariant interval and uniqueness of its root (AN01-C04-05). -/
theorem newtonInvariantInterval : Specs.FourVolumes.AN01.newtonInvariantInterval := by
  intro f r ρ m L U hρ hU hsub hf hr hm hs hc hq
  constructor
  · intro x₀ hx₀
    have herr : |x₀ - r| ≤ ρ := by
      obtain ⟨hl, hu⟩ := hx₀
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hall := (NumAnalysis206.Newton.scalarNewton_local_convergence
      f r ρ m L U hρ hU hsub hf hr hm hs hc ρ x₀ hρ le_rfl hq herr).1
    intro x
    have heq (k : ℕ) : x k = scalarNewtonIteratesValue f x₀ k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold x at *
        rw [Function.iterate_succ_apply', ih]
        exact (hall k).2.2.1.symm
    intro k
    rw [heq k, heq (k + 1)]
    obtain ⟨hi, hv, hstep, hquad, hgeom⟩ := hall k
    refine ⟨hi, hv.2, hstep, ?_, hgeom⟩
    rw [div_mul_eq_mul_div]
    exact hquad
  · have distinct (a b : ℝ) (ha : r - ρ ≤ a) (hb : b ≤ r + ρ)
        (hab : a < b) (he : f a = f b) : False := by
      have sub : Icc a b ⊆ Icc (r - ρ) (r + ρ) := Icc_subset_Icc ha hb
      obtain ⟨c, hmem, hz⟩ := rolle f a b hab (hf.continuousOn.mono (sub.trans hsub))
        (fun t ht => (hf.differentiableOn (by norm_num)).differentiableAt
          (hU.mem_nhds (hsub (sub (Ioo_subset_Icc_self ht))))) he
      have h := hs c (sub (Ioo_subset_Icc_self hmem))
      rw [hz, abs_zero] at h
      exact hm.not_ge h
    intro t ht ht0
    rcases lt_trichotomy t r with h | h | h
    · exact (distinct t r ht.1 (by linarith) h (ht0.trans hr.symm)).elim
    · exact h
    · exact (distinct r t (by linarith) ht.2 h (hr.trans ht0.symm)).elim

end FourVolumes.AN01
