import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_04
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

open Set MeasureTheory Filter
open scoped Topology
namespace FourVolumes.EQ02.Merging

theorem comparison :
  ∀ {U : Set (ℝ × ℝ)} {I : Set ℝ} {f : ℝ → ℝ → ℝ} {L s : ℝ} {y z : ℝ → ℝ},
    OrdConnected I → s ∈ I → GraphIn U I y → GraphIn U I z →
    LocallyACOn I y → LocallyACOn I z → OneSided U I f L → y s ≤ z s →
    (∀ᵐ r ∂volume.restrict I, deriv y r - f r (y r) ≤ deriv z r - f r (z r)) →
    ∀ t ∈ I, s ≤ t → y t ≤ z t := by
  intro U I f L s y z hI hs gy gz hy hz hf h0 hr t ht hst
  have sub : uIcc s t ⊆ I := by
    rw [uIcc_of_le hst]
    exact hI.out hs ht
  have ay := hy s t sub
  have az := hz s t sub
  have C := (isCompact_uIcc (a := s) (b := t)).isClosed.isClosed_le ay.continuousOn az.continuousOn
  obtain ⟨a, ⟨ha, hab⟩, hm⟩ := ((isCompact_uIcc (a := s) (b := t)).inter_right C).exists_isMaxOn
    ⟨s, left_mem_uIcc, left_mem_uIcc, h0⟩ continuousOn_id
  have at' : a ≤ t := (uIcc_of_le hst ▸ ha : a ∈ Icc s t).2
  have inc : Ioc a t ⊆ I := Ioc_subset_Icc_self.trans (hI.out (sub ha) ht)
  let w := fun r : ℝ => Real.exp (-L * r)
  let g := fun r => w r * (y r - z r)
  have aw : AbsolutelyContinuousOnInterval w a t :=
    ContDiffOn.absolutelyContinuousOnInterval (by unfold w; fun_prop)
  have seg : uIcc a t ⊆ I := by rw [uIcc_of_le at']; exact hI.out (sub ha) ht
  have ag : AbsolutelyContinuousOnInterval g a t :=
    aw.mul ((hy a t seg).sub (hz a t seg))
  have nonpos : ∀ᵐ r ∂volume.restrict (Ioc a t), deriv g r ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ay.ae_differentiableAt,
      ae_restrict_of_ae az.ae_differentiableAt, ae_restrict_of_ae_restrict_of_subset inc hf,
      ae_restrict_of_ae_restrict_of_subset inc hr] with r h dy dz H R
    have mem : r ∈ uIcc s t := by
      rw [uIcc_of_le hst] at ha ⊢
      exact ⟨ha.1.trans h.1.le, h.2⟩
    have lt : z r < y r := lt_of_not_ge fun bad => h.1.not_ge (hm ⟨mem, mem, bad⟩)
    have bound := H _ _ (gy r (inc h)) (gz r (inc h)) lt
    have dw : HasDerivAt w (w r * -L) r := by
      simpa [w] using ((hasDerivAt_id' r).const_mul (-L)).exp
    have dg := dw.mul ((dy mem).hasDerivAt.sub (dz mem).hasDerivAt)
    change deriv (w * (y - z)) r ≤ 0
    rw [dg.deriv]
    simp only [Pi.sub_apply]
    have hw : 0 < w r := Real.exp_pos _
    linarith [mul_nonpos_of_nonneg_of_nonpos hw.le
      (show deriv y r - deriv z r - L * (y r - z r) ≤ 0 by linarith)]
  have D : g t - g a ≤ 0 := by
    rw [← ag.integral_deriv_eq_sub, intervalIntegral.integral_of_le at']
    exact integral_nonpos_of_ae nonpos
  have A : g a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hab.2)
  exact le_of_not_gt fun h => (mul_pos (Real.exp_pos (-L * t)) (sub_pos.mpr h)).not_ge
    (show g t ≤ 0 by linarith)

theorem forward_unique :
  ∀ {U : Set (ℝ × ℝ)} {I J : Set ℝ} {f : ℝ → ℝ → ℝ} {L s ξ : ℝ} {y z : ℝ → ℝ},
    ACIVP U f I y s ξ → ACIVP U f J z s ξ → OneSided U (I ∩ J) f L →
    ∀ t ∈ I ∩ J, s ≤ t → y t = z t := by
  rintro U I J f L s ξ y z ⟨⟨hi, gy, ay, dy⟩, si, ey⟩ ⟨⟨hj, gz, az, dz⟩, sj, ez⟩ hf t ht st
  have H : OrdConnected (I ∩ J) := hi.1.inter hj.1
  have S : s ∈ I ∩ J := ⟨si, sj⟩
  have Y : GraphIn U (I ∩ J) y := fun r h => gy r h.1
  have Z : GraphIn U (I ∩ J) z := fun r h => gz r h.2
  have A : LocallyACOn (I ∩ J) y := fun a b h => ay a b (h.trans inter_subset_left)
  have B : LocallyACOn (I ∩ J) z := fun a b h => az a b (h.trans inter_subset_right)
  have E : ∀ᵐ r ∂volume.restrict (I ∩ J), deriv y r - f r (y r) = deriv z r - f r (z r) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left dy,
      ae_restrict_of_ae_restrict_of_subset inter_subset_right dz] with r p q
    rw [p.deriv, q.deriv, sub_self, sub_self]
  exact le_antisymm
    (comparison H S Y Z A B hf (ey.trans ez.symm).le (E.mono fun _ e => e.le) t ht st)
    (comparison H S Z Y B A hf (ez.trans ey.symm).le (E.mono fun _ e => e.ge) t ht st)

theorem field_properties :
  (∀ x, field x = -Real.sign x * Real.sqrt |x|) ∧ Continuous field ∧ Antitone field ∧
    OneSided univ univ (fun _ => field) 0 := by
  have anti : Antitone field := fun _ _ h =>
    sub_le_sub (Real.sqrt_le_sqrt (neg_le_neg h)) (Real.sqrt_le_sqrt h)
  refine ⟨?_, by unfold field; fun_prop, anti, Eventually.of_forall ?_⟩
  · intro x
    rcases lt_trichotomy x 0 with h|h|h
    · simp [field, Real.sign_of_neg h, abs_of_neg h, Real.sqrt_eq_zero_of_nonpos h.le]
    · simp [field, h]
    · simp [field, Real.sign_of_pos h, abs_of_pos h, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h.le)]
  · intro t a b _ _ h
    rw [zero_mul]
    exact sub_nonpos.mpr (anti h.le)

private theorem square_max_deriv (x : ℝ) :
    HasDerivAt (fun r : ℝ => max r 0 ^ 2) (2 * max x 0) x := by
  have p (a : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2 * a) a := by
    simpa [sq, two_mul] using (hasDerivAt_id' a).fun_mul (hasDerivAt_id' a)
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with r hr
    simp [max_eq_right (le_of_lt hr)]
  · rw [max_self, mul_zero, ← hasDerivWithinAt_univ, ← (show Iic (0 : ℝ) ∪ Ici 0 = univ from Iic_union_Ici)]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ self_mem_Iic
      intro r hr
      simp [max_eq_right (show r ≤ 0 from hr)]
    · have d := p 0
      rw [mul_zero] at d
      apply d.hasDerivWithinAt.congr_of_mem _ self_mem_Ici
      intro r hr
      rw [max_eq_left (show 0 ≤ r from hr)]
  · rw [max_eq_left h.le]
    apply (p x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with r hr
    rw [max_eq_left (le_of_lt hr)]

private theorem path_deriv (s ξ t : ℝ) :
    HasDerivAt (path s ξ) (field (path s ξ t)) t := by
  let u := fun r : ℝ => Real.sqrt ξ - (r - s) / 2
  have du : HasDerivAt u (-(1 / 2)) t :=
    (((hasDerivAt_id' t).sub_const s).div_const 2).const_sub _
  have d := (square_max_deriv (u t)).comp t du
  have e : field (path s ξ t) = 2 * max (u t) 0 * (-(1 / 2)) := by
    change Real.sqrt (-(max (u t) 0 ^ 2)) - Real.sqrt (max (u t) 0 ^ 2) = _
    rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _)),
      Real.sqrt_sq (le_max_right _ _)]
    ring
  rw [e]
  exact d

theorem merging_example :
  ∀ s ξ : ℝ, 0 < ξ →
    ClassicalIVP univ (fun _ => field) univ (path s ξ) s ξ ∧
    ClassicalIVP univ (fun _ => field) univ (fun _ => 0) s 0 ∧
    (∀ t, t < s + 2 * Real.sqrt ξ → 0 < path s ξ t) ∧
    (∀ t, s + 2 * Real.sqrt ξ ≤ t → path s ξ t = 0 ∧ HasDerivAt (path s ξ) 0 t) ∧
    (∀ T : ℝ → ℝ, (∀ x η, ClassicalIVP univ (fun _ => field) univ x s η →
      T η = x (s + 2 * Real.sqrt ξ)) → ¬ Function.Injective T) := by
  intro s ξ hξ
  have domain : SolutionInterval univ := ⟨inferInstance, ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩⟩
  have cont : Continuous (path s ξ) := by unfold path; fun_prop
  have sol : ClassicalIVP univ (fun _ => field) univ (path s ξ) s ξ := by
    refine ⟨⟨domain, fun _ _ => trivial, cont.continuousOn,
      (field_properties.2.1.comp cont).continuousOn,
      fun t _ => (path_deriv s ξ t).hasDerivWithinAt⟩, mem_univ _, ?_⟩
    simp [path, Real.sq_sqrt hξ.le]
  have z : field 0 = 0 := by simp [field]
  have zero : ClassicalIVP univ (fun _ => field) univ (fun _ => 0) s 0 := by
    refine ⟨⟨domain, fun _ _ => trivial, continuousOn_const, continuousOn_const,
      fun t _ => ?_⟩, mem_univ _, rfl⟩
    change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (field 0) univ t
    rw [z]
    exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  have stop : ∀ t, s + 2 * Real.sqrt ξ ≤ t → path s ξ t = 0 := by
    intro t ht
    simp [path, max_eq_right (show Real.sqrt ξ - (t - s) / 2 ≤ 0 by linarith)]
  refine ⟨sol, zero, ?_, ?_, ?_⟩
  · intro t ht
    exact pow_pos (lt_max_of_lt_left (by linarith : 0 < Real.sqrt ξ - (t - s) / 2)) 2
  · intro t ht
    have d := path_deriv s ξ t
    rw [stop t ht, z] at d
    exact ⟨stop t ht, d⟩
  · intro T hT inj
    exact hξ.ne' (inj ((hT _ _ sol).trans ((stop _ le_rfl).trans (hT _ _ zero).symm)))

end FourVolumes.EQ02.Merging
