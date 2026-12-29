import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C02_RATIONAL_DEFINITION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.RationalLimit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences

namespace JointExpansions.AN13
open Polynomial
open Filter Topology
noncomputable section
variable {a b : ℝ}

private abbrev PSpace (a b : ℝ) (m : ℕ) := ↥(intervalPoly ℝ a b m)

private def restrictBounded (a b : ℝ) {m : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ m) :
    PSpace a b m :=
  ⟨intervalRestrict ℝ a b p, p, mem_degreeLE.mpr (degree_le_of_natDegree_le hp), rfl⟩

private theorem normalizedPair (hab : a < b) (m n : ℕ) (f : C(Set.Icc a b, ℝ))
    (t : ℝ) (ht : Metric.infDist f (rationalClass a b m n) < t) :
    ∃ z : PSpace a b m × PSpace a b n, z ∈ Metric.sphere 0 1 ∧
      ∀ x, 0 ≤ z.2.val x ∧ |f x * z.2.val x - z.1.val x| ≤ t * z.2.val x := by
  have hs : (rationalClass a b m n).Nonempty := ⟨0, 0, 1, (zeroRatio hab m n).1⟩
  obtain ⟨g, ⟨p, q, hp, hq, hr, _, hpos, _⟩, hg⟩ := (Metric.infDist_lt_iff hs).mp ht
  let w := (restrictBounded a b p hp, restrictBounded a b q hq)
  have hn : w ≠ 0 := by
    intro he
    let x : Set.Icc a b := ⟨a, le_rfl, hab.le⟩
    apply (hr x).1
    exact congrArg (fun z : PSpace a b m × PSpace a b n => z.2.val x) he
  let c := ‖w‖⁻¹
  refine ⟨c • w, ?_, fun x => ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hn
  change 0 ≤ c * q.eval x.val ∧
    |f x * (c * q.eval x.val) - c * p.eval x.val| ≤ t * (c * q.eval x.val)
  have h : 0 ≤ c * q.eval x.val := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hpos x).le
  have he : g x * q.eval x.val = p.eval x.val := (eq_div_iff (hr x).1).mp (hr x).2
  rw [dist_eq_norm] at hg
  have hx : |f x - g x| ≤ t := by
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
      ((f - g).norm_coe_le_norm x).trans hg.le
  refine ⟨h, ?_⟩
  rw [← he, ← mul_left_comm (g x) c, ← sub_mul, abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_right hx h

private theorem compactPair (hab : a < b) (m n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    ∃ z : PSpace a b m × PSpace a b n, z ∈ Metric.sphere 0 1 ∧
      ∀ x, 0 ≤ z.2.val x ∧ |f x * z.2.val x - z.1.val x| ≤
        Metric.infDist f (rationalClass a b m n) * z.2.val x := by
  have finite (k : ℕ) : Module.Finite ℝ (PSpace a b k) :=
    Module.finite_of_finrank_pos (by rw [intervalPoly_finrank ℝ a b hab]; exact Nat.succ_pos _)
  letI := finite m
  letI := finite n
  obtain ⟨t, _, ht, hlim⟩ := exists_seq_strictAnti_tendsto
    (Metric.infDist f (rationalClass a b m n))
  choose w hw hb using fun i => normalizedPair hab m n f (t i) (ht i)
  obtain ⟨z, hz, φ, hφ, hconv⟩ := (isCompact_sphere _ _).tendsto_subseq hw
  refine ⟨z, hz, fun x => ?_⟩
  have ev : Continuous (fun g : C(Set.Icc a b, ℝ) => g x) := continuous_eval_const x
  have hp := (ev.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.tendsto.comp hconv
  have hq := (ev.comp (continuous_subtype_val.comp continuous_snd)).continuousAt.tendsto.comp hconv
  refine ⟨ge_of_tendsto hq (.of_forall fun i => (hb (φ i) x).1), ?_⟩
  exact le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := f x)).mul hq).sub hp).abs
    ((hlim.comp hφ.tendsto_atTop).mul hq) (.of_forall fun i => (hb (φ i) x).2)

theorem rationalLimit (hab : a < b) (m n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    ∃ p q : ℝ[X], p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
      ∀ x : Set.Icc a b, 0 ≤ q.eval x.val ∧
        |f x * q.eval x.val - p.eval x.val| ≤
          Metric.infDist f (rationalClass a b m n) * q.eval x.val := by
  obtain ⟨z, hz, h⟩ := compactPair hab m n f
  obtain ⟨p, hp, ep⟩ := z.1.property
  obtain ⟨q, hq, eq⟩ := z.2.property
  refine ⟨p, q, natDegree_le_of_degree_le (mem_degreeLE.mp hp),
    natDegree_le_of_degree_le (mem_degreeLE.mp hq), ?_, ?_⟩
  · intro e
    have hq0 : z.2.val = 0 := by rw [← eq, e, map_zero]
    have hp0 : z.1.val = 0 := by
      ext x
      simpa [hq0] using (h x).2
    have hz0 : z = 0 := Prod.ext (Subtype.ext hp0) (Subtype.ext hq0)
    simp [hz0] at hz
  · intro x
    have hx := h x
    rw [← ep, ← eq] at hx
    exact hx

end
end JointExpansions.AN13
