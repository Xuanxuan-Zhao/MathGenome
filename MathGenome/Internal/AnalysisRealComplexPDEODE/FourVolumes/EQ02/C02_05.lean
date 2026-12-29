import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C02_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_03
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02

theorem fourVariables : Specs.FourVolumes.EQ02.fourVariablesType := by
  intro E _ _ _ P _ f s₀ a ξ₀ b p₀ r M L h hc hm hL hl hh ha room small J B Q A δ
  have ex (w : A) : ∃ x, ClassicalIVP B (FieldSlice f w.2.2.val) J x w.1 w.2.1 := by
    obtain ⟨x, hx, _⟩ := commonInterval hc hm hL hl hh ha room small _ w.2.2.property
      w.2.1 (by simpa only [Metric.mem_closedBall, dist_eq_norm] using w.2.1.property)
      _ w.1.property
    exact ⟨x, hx⟩
  choose X sol using ex
  haveI := FiniteDimensional.proper_real E
  have cb : IsCompact B := isCompact_Icc.prod (isCompact_closedBall _ _)
  haveI : CompactSpace ↥B := isCompact_iff_compactSpace.mp cb
  let F := fun (p : ↥Q) (z : ↥B) => f z.val.1 z.val.2 p
  have cF : Continuous (fun v : ↥Q × ↥B => F v.1 v.2) :=
    hc.comp_continuous (f := fun v : ↥Q × ↥B => (v.2.val, v.1.val))
      (by fun_prop) (fun v => ⟨v.2.property, v.1.property⟩)
  have slice (p : ↥Q) : Continuous (F p) :=
    cF.comp (continuous_const.prodMk continuous_id)
  have cd (p : ↥Q) : Continuous (δ p) := by
    apply isCompact_univ.continuous_sSup (f := fun (q : ↥Q) (z : ↥B) => ‖F p z - F q z‖)
    exact (((slice p).comp continuous_snd).sub cF).norm
  have mx (w : A) (p q : ↥Q) : ∃ z : ↥B, δ p q = ‖F p z - F q z‖ ∧
      ∀ y : ↥B, ‖F p y - F q y‖ ≤ δ p q := by
    have ne : (univ : Set ↥B).Nonempty :=
      ⟨⟨_, (sol w).1.2.1 _ w.1.property⟩, trivial⟩
    obtain ⟨z, _, e, hmax⟩ := isCompact_univ.exists_sSup_image_eq_and_ge ne
      (((slice p).sub (slice q)).norm.continuousOn)
    exact ⟨z, e, fun y => (hmax y trivial).trans_eq e.symm⟩
  have travel (v : A) (t u : ↥J) : ‖X v t - X v u‖ ≤ M * |t.val - u.val| := by
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (sol v).1.2.2.2.2
      (fun z hz => hm _ ((sol v).1.2.1 z hz) _ v.2.2.property)
      (convex_Icc _ _) u.property t.property
  have tri (x y z : E) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  let cost (t : ↥J) (w : A) (u : ↥J) (v : A) (D : ℝ) :=
    Real.exp (L * |t.val - w.1.val|) *
      (‖w.2.1.val - v.2.1.val‖ + M * |w.1.val - v.1.val|) +
    D * (∫ z in (0 : ℝ)..|t.val - w.1.val|, Real.exp (L * z)) +
    M * |t.val - u.val|
  have est (t : ↥J) (w : A) (u : ↥J) (v : A) (D : ℝ)
      (hd : δ w.2.2 v.2.2 ≤ D) : ‖X w t - X v u‖ ≤ cost t w u v D := by
    obtain ⟨z, ez, hz⟩ := mx w w.2.2 v.2.2
    have nd := (norm_nonneg _).trans (ez.symm.le.trans hd)
    have x := (sol w).1
    have y := (sol v).1
    have lip (i) (hi : i ∈ J) :=
      hl _ w.2.2.property i (x.2.1 i hi).1 _ (x.2.1 i hi).2 _ (y.2.1 i hi).2
    have err (i) (hi : i ∈ J) :
        ‖FieldSlice f v.2.2.val i (X v i) - FieldSlice f w.2.2.val i (X v i)‖ ≤ D := by
      rw [norm_sub_rev]
      exact (hz ⟨_, y.2.1 i hi⟩).trans hd
    have cmp := (residualEstimate isCompact_Icc x y.2.1 y.2.2.2.1 y.2.2.2.2
      hL nd lip err _ w.1.property _ t.property).1
    have init : ‖X w w.1 - X v w.1‖ ≤
        ‖w.2.1.val - v.2.1.val‖ + M * |w.1.val - v.1.val| := by
      apply (tri _ (X v v.1) _).trans
      apply add_le_add
      · rw [(sol w).2.2, (sol v).2.2]
      · rw [norm_sub_rev]
        exact travel v w.1 v.1
    exact (tri _ (X v t) _).trans (add_le_add
      (cmp.trans (add_le_add (mul_le_mul_of_nonneg_left init (Real.exp_pos _).le) le_rfl)) (travel v t u))
  have main (t : ↥J) (w : A) (u : ↥J) (v : A) :=
    est t w u v _ (le_refl _)
  refine ⟨X, sol, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t, w⟩
    let g := fun y : ↥J × A => cost t w y.1 y.2 (δ w.2.2 y.2.2.2)
    have cg : Continuous g := by
      have c := cd w.2.2
      unfold g cost
      unfold A at *
      fun_prop
    obtain ⟨z, ez, _⟩ := mx w w.2.2 w.2.2
    have zero : g (t, w) = 0 := by simp [g, cost, ez]
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) (g := g)
    · intro y
      rw [dist_comm, dist_eq_norm]
      exact main t w y.1 y.2
    · exact zero ▸ cg.tendsto (t, w)
  · intro t w u v bound
    refine ⟨main t w u v, fun H param => ?_⟩
    obtain ⟨z, ez, _⟩ := mx w w.2.2 v.2.2
    have hd := ez.le.trans (param _ z.property _ w.2.2.property _ v.2.2.property)
    exact ⟨hd, est t w u v _ hd⟩

end FourVolumes.EQ02
