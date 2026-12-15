import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusFormula
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRCD
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MMaxEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

namespace Geo05

open MMaxEnergySpec (sine sineDerivative)

/-- The dual of the maximum norm on the plane is the sum of absolute values. -/
theorem maxNorm_dual : MMaxEnergySpec.MaxDual := by
  intro a
  let B := {v : E // maxNorm.1 v ≤ 1}
  let q : B → ℝ := fun v => |∑ i, a i * v.1 i|
  let v : E := fun i => if 0 ≤ a i then 1 else -1
  have hv : maxNorm.1 v ≤ 1 := by
    change ‖v‖ ≤ 1
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
    intro i
    by_cases h : 0 ≤ a i <;> simp [v, h]
  have hupper (w : B) : q w ≤ |a 0| + |a 1| := by
    have hw (i : Fin 2) : |w.1 i| ≤ 1 :=
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.1 i : |w.1 i| ≤ ‖w.1‖).trans w.2
    have hprod (i : Fin 2) : |a i * w.1 i| ≤ |a i| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw i) (abs_nonneg (a i))
    simpa only [q, Fin.sum_univ_two] using
      (abs_add_le (a 0 * w.1 0) (a 1 * w.1 1)).trans (add_le_add (hprod 0) (hprod 1))
  have hprod (i : Fin 2) : a i * v i = |a i| := by
    by_cases h : 0 ≤ a i
    · simp [v, h, abs_of_nonneg h]
    · simp [v, h, abs_of_neg (lt_of_not_ge h)]
  have hvq : q ⟨v, hv⟩ = |a 0| + |a 1| := by
    simp only [q, Fin.sum_univ_two, hprod]
    exact abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have : Nonempty B := ⟨⟨v, hv⟩⟩
  change (⨆ w : B, q w) = _
  exact (ciSup_le hupper).antisymm (hvq ▸ le_ciSup ⟨_, Set.forall_mem_range.mpr hupper⟩ ⟨v, hv⟩)

private theorem sine_lift (i : Fin 2) :
    sine i ∘ proj = fun x : E => Real.sin (2 * Real.pi * x i) :=
  rfl

private theorem sineDerivative_lift (i : Fin 2) (x : E) :
    sineDerivative i (proj x) = 2 * Real.pi * Real.cos (2 * Real.pi * x i) :=
  rfl

private theorem sine_smooth (i : Fin 2) : IsSmoothPeriodic (sine i) := by
  change ContDiff ℝ ∞ (sine i ∘ proj)
  rw [sine_lift]
  fun_prop

private theorem periodicPartial_sine (i j : Fin 2) (t : T) :
    periodicPartial (sine i) j t = if j = i then sineDerivative i t else 0 := by
  let x := torusRepresentative t
  have hx : proj x = t := proj_torusRepresentative t
  rw [← hx, periodicPartial_proj, sine_lift, sineDerivative_lift]
  let P : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h := ((P.hasFDerivAt (x := x)).const_mul (2 * Real.pi)).sin
  change HasFDerivAt (fun y : E => Real.sin (2 * Real.pi * y i)) _ x at h
  rw [h.fderiv]
  by_cases hij : j = i
  · subst j
    simp [P, mul_comm]
  · simp [P, hij, Ne.symm hij]

private theorem continuous_sineDerivative (i : Fin 2) : Continuous (sineDerivative i) := by
  convert continuous_periodicPartial (sine i) (sine_smooth i) i using 1
  funext t
  simp [periodicPartial_sine]

private def sineCombination (c d : ℝ) (t : T) : ℝ := c * sine 0 t + d * sine 1 t

private theorem sineCombination_smooth (c d : ℝ) :
    IsSmoothPeriodic (sineCombination c d) := by
  change ContDiff ℝ ∞ (sineCombination c d ∘ proj)
  exact (contDiff_const.mul (sine_smooth 0)).add (contDiff_const.mul (sine_smooth 1))

private theorem periodicPartial_sineCombination (c d : ℝ) (t : T) (i : Fin 2) :
    periodicPartial (sineCombination c d) i t =
      if i = 0 then c * sineDerivative 0 t else d * sineDerivative 1 t := by
  let x := torusRepresentative t
  have h₀ := (sine_smooth 0).differentiable (by simp) x
  have h₁ := (sine_smooth 1).differentiable (by simp) x
  have h := (h₀.hasFDerivAt.const_mul c).add (h₁.hasFDerivAt.const_mul d)
  change HasFDerivAt (sineCombination c d ∘ proj) _ x at h
  change fderiv ℝ (sineCombination c d ∘ proj) x (Pi.single i 1) = _
  rw [h.fderiv]
  change c * periodicPartial (sine 0) i t + d * periodicPartial (sine 1) i t = _
  fin_cases i <;> simp [periodicPartial_sine]

local notation "F" => maxNorm
local notation "μ" => flatMeasure maxNorm

section Energy

variable [m : MetricSpace (Flat F)] [CompactSpace (Flat F)] [BorelSpace (Flat F)]
  [IsProbabilityMeasure μ]

private theorem exists_sineCombination_energy (hm : m.toDist.dist = flatDist F) (c d : ℝ) :
    ∃ u : Lp ℝ 2 μ,
      (u : Flat F → ℝ) =ᵐ[μ] sineCombination c d ∘ (torusEquiv F).symm ∧
      cheegerEnergy μ u = ENNReal.ofReal
        ((1 / 2 : ℝ) * ∫ t, (|c * sineDerivative 0 t| + |d * sineDerivative 1 t|) ^ 2 ∂haar) := by
  obtain ⟨f, G, hf, hgrad, hpartial, _⟩ :=
    smooth_periodic_gradient_energy F hm (sineCombination c d) (sineCombination_smooth c d)
  let u := lipschitzToL2 μ f
  have hu : (u : Flat F → ℝ) =ᵐ[μ] f.1 := by
    unfold u lipschitzToL2 Specs.Geo05.MCheeger.lipschitzToL2Value
    exact MemLp.coeFn_toLp _
  refine ⟨u, hu.trans (Filter.EventuallyEq.of_eq hf), ?_⟩
  rw [cheegerEnergy_eq_fieldEnergy F hm u G hgrad]
  congr 1
  change (1 / 2 : ℝ) * (∫ t, (dualNorm F (WithLp.ofLp (G t))) ^ 2 ∂haar) = _
  congr 1
  apply integral_congr_ae
  filter_upwards [hpartial] with t ht
  change MTorusSpec.dualNorm MTorusSpec.maxNorm (WithLp.ofLp (G t)) ^ 2 = _
  rw [maxNorm_dual, ht 0, ht 1]
  change (|periodicPartial (sineCombination c d) 0 t| +
    |periodicPartial (sineCombination c d) 1 t|) ^ 2 = _
  simp [periodicPartial_sineCombination]

end Energy

/-- The two coordinate sines realize the strictly positive defect from D03.08. -/
theorem maxNorm_sine_energy_defect : MMaxEnergySpec.SineEnergyDefect := by
  intro m _ _ _ hm
  obtain ⟨f, hf, Ef⟩ := exists_sineCombination_energy hm 1 0
  obtain ⟨g, hg, Eg⟩ := exists_sineCombination_energy hm 0 1
  obtain ⟨u, hu, Eu⟩ := exists_sineCombination_energy hm 1 1
  obtain ⟨v, hv, Ev⟩ := exists_sineCombination_energy hm 1 (-1)
  have hf' : (f : Flat F → ℝ) =ᵐ[μ] sine 0 ∘ (torusEquiv F).symm := by
    simpa [sineCombination, Function.comp_def] using hf
  have hg' : (g : Flat F → ℝ) =ᵐ[μ] sine 1 ∘ (torusEquiv F).symm := by
    simpa [sineCombination, Function.comp_def] using hg
  have hsum : u = f + g := by
    apply Lp.ext
    filter_upwards [hu, hf', hg', Lp.coeFn_add f g] with x hx hfx hgx hadd
    rw [hx, hadd]
    change _ = f x + g x
    rw [hfx, hgx]
    simp [sineCombination]
  have hsub : v = f - g := by
    apply Lp.ext
    filter_upwards [hv, hf', hg', Lp.coeFn_sub f g] with x hx hfx hgx hsub
    rw [hx, hsub]
    change _ = f x - g x
    rw [hfx, hgx]
    simp [sineCombination, sub_eq_add_neg]
  rw [hsum] at Eu
  rw [hsub] at Ev
  let a := sineDerivative 0
  let b := sineDerivative 1
  let A : T → ℝ := fun t => |a t| ^ 2
  let B : T → ℝ := fun t => |b t| ^ 2
  let S : T → ℝ := fun t => (|a t| + |b t|) ^ 2
  let P : T → ℝ := fun t => |a t * b t|
  have ef : cheegerEnergy μ f = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t, A t ∂haar) := by
    simpa [A, a] using Ef
  have eg : cheegerEnergy μ g = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t, B t ∂haar) := by
    simpa [B, b] using Eg
  have eu : cheegerEnergy μ (f + g) = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t, S t ∂haar) := by
    simpa [S, a, b] using Eu
  have ev : cheegerEnergy μ (f - g) = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t, S t ∂haar) := by
    simpa [S, a, b] using Ev
  have ha : Continuous a := continuous_sineDerivative 0
  have hb : Continuous b := continuous_sineDerivative 1
  have hP : Continuous P := (ha.mul hb).abs
  have integrable_cont (w : T → ℝ) (hw : Continuous w) : Integrable w haar :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w)
  have iA := integrable_cont A (ha.abs.pow 2)
  have iB := integrable_cont B (hb.abs.pow 2)
  have iP := integrable_cont P hP
  refine ⟨f, g, hf', hg', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change cheegerEnergy μ f < ⊤
    rw [ef]
    exact ENNReal.ofReal_lt_top
  · change cheegerEnergy μ g < ⊤
    rw [eg]
    exact ENNReal.ofReal_lt_top
  · change cheegerEnergy μ (f + g) < ⊤
    rw [eu]
    exact ENNReal.ofReal_lt_top
  · change cheegerEnergy μ (f - g) < ⊤
    rw [ev]
    exact ENNReal.ofReal_lt_top
  · have integral_S : (∫ t, S t ∂haar) =
        (∫ t, A t ∂haar) + (∫ t, B t ∂haar) + 2 * (∫ t, P t ∂haar) := by
      have h : S = fun t => (A t + B t) + 2 * P t := by
        funext t
        dsimp [S, A, B, P]
        rw [abs_mul]
        ring
      calc
        _ = (∫ t, (A + B) t ∂haar) + ∫ t, 2 * P t ∂haar := by
          rw [h]
          exact integral_add (iA.add iB) (iP.const_mul 2)
        _ = _ := by
          rw [show (∫ t, (A + B) t ∂haar) =
            (∫ t, A t ∂haar) + (∫ t, B t ∂haar) from integral_add iA iB,
            integral_const_mul]
    have nonneg (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) : 0 ≤ (1 / 2 : ℝ) * ∫ t, w t ∂haar :=
      mul_nonneg (by norm_num) (integral_nonneg hw)
    change (cheegerEnergy μ (f + g)).toReal + (cheegerEnergy μ (f - g)).toReal -
      2 * (cheegerEnergy μ f).toReal - 2 * (cheegerEnergy μ g).toReal = 2 * (∫ t, P t ∂haar)
    rw [ef, eg, eu, ev, ENNReal.toReal_ofReal (nonneg A fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (nonneg B fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (nonneg S fun _ => sq_nonneg _), integral_S]
    ring
  · have hzero : P (proj 0) ≠ 0 := by
      have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
      have hvalue : P (proj 0) = |(2 * Real.pi) * (2 * Real.pi)| := by
        simp [P, a, b, sineDerivative_lift]
      rw [hvalue, abs_of_pos (mul_pos hπ hπ)]
      exact (mul_pos hπ hπ).ne'
    exact mul_pos (by norm_num) (integral_pos_of_integrable_nonneg_nonzero hP iP
      (fun _ => abs_nonneg _) hzero)

theorem maxNorm_not_quadratic : MMaxEnergySpec.MaxNotQuadratic := by
  intro m _ _ _ hm hpar
  obtain ⟨f, g, _, _, hf, hg, hsum, hsub, hdefect, hpos⟩ := maxNorm_sine_energy_defect hm
  have heq := congrArg ENNReal.toReal (hpar f g hf hg)
  rw [ENNReal.toReal_add hsum.ne hsub.ne,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hf.ne)
      (ENNReal.mul_ne_top (by norm_num) hg.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at heq
  norm_num at heq
  linarith

theorem maxNorm_not_rcd : MMaxEnergySpec.MaxNotRCD := by
  intro m _ _ _ _ hm K hrcd
  exact maxNorm_not_quadratic hm hrcd.2

end Geo05
