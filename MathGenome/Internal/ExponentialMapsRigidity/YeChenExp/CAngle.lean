import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAngle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.COneShift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Poisson
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CProgression
import Mathlib.Analysis.Complex.Schwarz
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Metric Filter D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp
open CAngle CShiftData CShiftCompare CHeightDef CPuzzleDef CEnergyDef
open Base (unitDisk)

open private maxHeight_le_sigma puzzle_riemann puzzle_component_eq
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CProgression
open private green_height_retained greenReturnTime_return central_nested central_defined_mono
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSpacing
open private zero_mem_unitDisk isOpen_unitDisk deriv_eq_of_eqOn_open pair_norm_deriv_mul pair_symm
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private plane_cover_mapsTo disk_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private iterate_exponential_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef

private theorem disk_proper : unitDisk ≠ univ := by
  intro h
  have h₁ : (1 : ℂ) ∈ unitDisk := h ▸ mem_univ _
  have := mem_ball_zero_iff.mp h₁
  simp at this

private theorem disk_component {z : ℂ} (hz : z ∈ unitDisk) :
    connectedComponentIn unitDisk z = unitDisk :=
  (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn hz

private theorem cayley_re (z : ℂ) :
    ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  rw [Complex.div_re, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring

private theorem block_quotient_norm_le {B : ℂ → ℂ}
    (hB : DifferentiableOn ℂ B unitDisk) (hm : MapsTo B unitDisk unitDisk)
    (h0 : B 0 = 0) {z : ℂ} (hz : z ∈ unitDisk) :
    ‖dslope B 0 z‖ ≤ 1 := by
  have hm' : MapsTo B unitDisk (closedBall (B 0) 1) := by
    rw [h0]
    exact hm.mono_right ball_subset_closedBall
  simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hB hm' hz

/-- The normalized divided slope satisfies the boundary estimate from Harnack. -/
private theorem block_quotient_bound {B : ℂ → ℂ} {a : ℝ}
    (hB : DifferentiableOn ℂ B unitDisk) (hm : MapsTo B unitDisk unitDisk)
    (h0 : B 0 = 0) (hd : deriv B 0 = (a : ℂ)) (ha : 0 < a) :
    a ≤ 1 ∧ ∀ z ∈ unitDisk,
      ‖1 - dslope B 0 z‖ ^ 2 ≤
        2 * (-Real.log a) * (1 - ‖dslope B 0 z‖ ^ 2) / (1 - ‖z‖) := by
  let F := dslope B 0
  have hf0 : F 0 = (a : ℂ) := (dslope_same _ _).trans hd
  have hf : DifferentiableOn ℂ F unitDisk :=
    (Complex.differentiableOn_dslope (isOpen_unitDisk.mem_nhds zero_mem_unitDisk)).2 hB
  have hb (z : ℂ) (hz : z ∈ unitDisk) : ‖F z‖ ≤ 1 :=
    block_quotient_norm_le hB hm h0 hz
  have ha₁ : a ≤ 1 := by
    simpa [hf0, Complex.norm_real, abs_of_pos ha] using hb 0 zero_mem_unitDisk
  refine ⟨ha₁, ?_⟩
  by_cases he : a = 1
  · have hmax : IsMaxOn (fun z => ‖F z‖) unitDisk 0 := by
      intro z hz
      simpa [hf0, he] using hb z hz
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_unitDisk hf zero_mem_unitDisk hmax
    intro z hz
    change ‖1 - F z‖ ^ 2 ≤ _
    simp [hconst hz, hf0, he]
  have halt : a < 1 := lt_of_le_of_ne ha₁ he
  have hlt (z : ℂ) (hz : z ∈ unitDisk) : ‖F z‖ < 1 := by
    refine lt_of_le_of_ne (hb z hz) (fun heq => ?_)
    have hmax : IsMaxOn (fun w => ‖F w‖) unitDisk z := by
      intro w hw
      change ‖F w‖ ≤ ‖F z‖
      rw [heq]
      exact hb w hw
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_unitDisk hf hz hmax zero_mem_unitDisk
    have hn : ‖F 0‖ = ‖F z‖ := congrArg norm hconst
    rw [hf0, heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hn
    exact he hn
  have hne (z : ℂ) (hz : z ∈ unitDisk) : 1 - F z ≠ 0 :=
    fun h => (hlt z hz).ne (by rw [← sub_eq_zero.mp h, norm_one])
  let u (z : ℂ) := ((1 + F z) / (1 - F z)).re
  have hu : HarmonicOn unitDisk u := by
    apply HarmonicFoundation.holomorphic_harmonic_re
    refine ⟨isOpen_unitDisk, fun z hz => ?_⟩
    have hfd := hf.differentiableAt (isOpen_unitDisk.mem_nhds hz)
    exact ((differentiableAt_const _).add hfd).div
      ((differentiableAt_const _).sub hfd) (hne z hz)
  have huval (z : ℂ) : u z = (1 - ‖F z‖ ^ 2) / ‖1 - F z‖ ^ 2 := cayley_re _
  have hu_nonneg (z : ℂ) (hz : z ∈ unitDisk) : 0 ≤ u z := by
    rw [huval]
    exact div_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg (F z), hlt z hz])) (sq_nonneg _)
  have hu0 : u 0 = (1 + a) / (1 - a) := by
    change ((1 + F 0) / (1 - F 0)).re = _
    rw [hf0]
    norm_cast
  intro z hz
  change ‖1 - F z‖ ^ 2 ≤ 2 * (-Real.log a) * (1 - ‖F z‖ ^ 2) / (1 - ‖z‖)
  have hr := mem_ball_zero_iff.mp hz
  have hδ : 0 < 1 - ‖z‖ := sub_pos.mpr hr
  have hplus : 0 < 1 + ‖z‖ := by positivity
  have hsq : 0 < ‖1 - F z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hne z hz)) _
  have hh := (harnack_disk u 0 1 zero_lt_one hu hu_nonneg z hz).1
  rw [sub_zero, hu0, huval z] at hh
  have hh' := (le_div_iff₀ hsq).mp hh
  have haux : (1 - ‖z‖) * ‖1 - F z‖ ^ 2 ≤
      (1 + ‖z‖) * (1 - a) * (1 - ‖F z‖ ^ 2) := by
    have hden : 0 < (1 + ‖z‖) * (1 - a) := mul_pos hplus (sub_pos.mpr halt)
    have hh'' : (1 - ‖z‖) * ‖1 - F z‖ ^ 2 * (1 + a) ≤
        (1 + ‖z‖) * (1 - a) * (1 - ‖F z‖ ^ 2) := by
      rw [mul_comm ((1 + ‖z‖) * (1 - a))]
      apply (div_le_iff₀ hden).mp
      convert hh' using 1
      field_simp [hplus.ne', (sub_pos.mpr halt).ne']
    exact (le_mul_of_one_le_right (mul_nonneg hδ.le hsq.le) (by linarith)).trans hh''
  apply (le_div_iff₀ hδ).mpr
  rw [mul_comm (‖1 - F z‖ ^ 2)]
  refine haux.trans (mul_le_mul_of_nonneg_right ?_ (by nlinarith [hlt z hz, norm_nonneg (F z)]))
  calc
    (1 + ‖z‖) * (1 - a) ≤ 2 * (1 - a) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ha₁)
    _ ≤ 2 * (-Real.log a) := by linarith [Real.log_le_sub_one_of_pos ha]

private theorem disk_displacement {α v : ℂ} (hα : α ∈ unitDisk) (hv : v ∈ unitDisk)
    {r : ℝ} (hr : r < 1) (h : ‖(v - α) / (1 - star α * v)‖ ≤ r) :
    ‖v - α‖ ≤ r / (1 - r) * (1 - ‖α‖ ^ 2) := by
  have hr₀ := (norm_nonneg _).trans h
  have hα' := mem_ball_zero_iff.mp hα
  have hd := DiskAutomorphisms.denominator_ne_zero α hα v hv
  rw [norm_div] at h
  have hh := (div_le_iff₀ (norm_pos_iff.mpr hd)).mp h
  have hgap : ‖1 - star α * α‖ = 1 - ‖α‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']
    have he : (1 : ℂ) - (‖α‖ : ℂ) ^ 2 = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) := by norm_cast
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [norm_nonneg α])]
  have ht : ‖1 - star α * v‖ ≤ (1 - ‖α‖ ^ 2) + ‖v - α‖ := by
    rw [show 1 - star α * v = (1 - star α * α) - star α * (v - α) by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [hgap, norm_mul, norm_star]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg (v - α)) hα'.le) _
  have hfin := hh.trans (mul_le_mul_of_nonneg_left ht hr₀)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hr)).mpr (by linarith)

private theorem radius_gap {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t := by
  have h₁ : 1 + t ≤ Real.exp t := by simpa [add_comm] using Real.add_one_le_exp t
  have h₂ : 1 - t ≤ Real.exp (-t) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)
  have h₃ : (1 + t) * Real.exp (-t) ≤ 1 := by
    simpa [← Real.exp_add] using mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-t)).le
  have h₄ := mul_le_mul_of_nonneg_right (show 1 + t ≤ 2 by linarith)
    (show 0 ≤ 1 - Real.exp (-t) by rw [sub_nonneg, Real.exp_le_one_iff]; linarith)
  constructor <;> linarith

private theorem norm_mul_dslope {B : ℂ → ℂ} (h0 : B 0 = 0) (z : ℂ) :
    B z = z * dslope B 0 z := by
  by_cases hz : z = 0
  · simp [hz, h0]
  · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, h0, sub_zero]
    field_simp

private theorem active_mem_interval {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} (hg : IsShiftProgression c Γ s g) {i : ℕ} (hi : i ≤ g.N) :
    shiftLag g i ∈ Finset.Icc s.lo s.hi := by
  have h := Finset.mem_Icc.mp ((hg.2.2.2.2.2.1 i hi).1)
  exact Finset.mem_Icc.mpr ⟨(Nat.le_add_right _ _).trans h.1, h.2⟩

section Progression

variable {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression} {χ : ShiftCharts}

local notation "U" => CShiftData.shiftPiece c Γ s g
local notation "x" => CShiftData.shiftMark c s g
local notation "β" => CShiftData.shiftHeight c Γ s g
local notation "F" => (Exp.f c)^[g.d]

private theorem mark_ne_zero (hs : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g) {i : ℕ} (hi : i ≤ g.N) : x i ≠ 0 := by
  have h := hs.2.2.2.2.2.2 (shiftLag g i) (active_mem_interval hg hi)
  exact norm_ne_zero_iff.mp (hs.2.2.2.2.2.1.trans_le h).ne'

private theorem step_data (hs : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g) (hcov : HasShiftCovers c Γ s g)
    (hχ : IsShiftChartFamily c Γ s g χ) {i : ℕ} (hi : i < g.N) :
    let B := χ.inverse i ∘ F ∘ χ.forward (i + 1)
    MapsTo B unitDisk unitDisk ∧ DifferentiableOn ℂ B unitDisk ∧ B 0 = 0 ∧
      deriv B 0 = (CLossDef.B (β i) : ℂ) := by
  intro B
  have hact := hg.2.2.2.2.2.1 i hi.le
  have hact' := hg.2.2.2.2.2.1 (i+1) hi
  have h₁ := hχ.1 i hi.le
  have h₂ := hχ.1 (i+1) hi
  have h₁0 : χ.forward i 0 = x i := h₁.2
  have h₂0 : χ.forward (i+1) 0 = x (i+1) := h₂.2
  have hx₁ : x i ∈ U i := h₁0 ▸ h₁.1.2.2.1 zero_mem_unitDisk
  have hx₂ : x (i+1) ∈ U (i+1) := h₂0 ▸ h₂.1.2.2.1 zero_mem_unitDisk
  obtain ⟨hsc₂, hc, he⟩ := hcov i hi
  have hf : Differentiable ℂ F := fun z => (hasDerivAt_iterate c g.d z).differentiableAt
  have hm : MapsTo F (U (i+1)) (U i) := (plane_cover_mapsTo hc).mono_right sdiff_subset
  have hmB : MapsTo B unitDisk unitDisk := h₁.1.2.2.2.1.comp (hm.comp h₂.1.2.2.1)
  have hdB : DifferentiableOn ℂ B unitDisk := by
    intro z hz
    have hp := h₂.1.2.2.1 hz
    exact ((h₁.1.2.1.2 _ (hm hp)).comp z
      ((hf _).comp z (h₂.1.1.2 z hz))).differentiableWithinAt
  have hz : B 0 = 0 := by
    change χ.inverse i (F (χ.forward (i+1) 0)) = 0
    rw [h₂0, he, ← h₁0, h₁.1.2.2.2.2.1 zero_mem_unitDisk]
  refine ⟨hmB, hdB, hz, ?_⟩
  obtain ⟨_, hsc₁, hp₁⟩ := puzzlePiece_domain hs.1 (hs.2.1 _ hact.2.1)
  have hp₂ := (puzzlePiece_domain hs.1 (hs.2.1 _ hact'.2.1)).2.2
  have hfactor := (puncturedStep_factor hsc₂ hp₂ hsc₁ hp₁ h₁.1.2.1.1 hx₂ hact.2.2 hc).2
  rw [he] at hfactor
  have hR₁ : IsRiemannComponent (U i) (x i) := puzzle_riemann hs.1 (hs.2.1 _ hact.2.1)
  have hR₂ : IsRiemannComponent (U (i+1)) (x (i+1)) :=
    puzzle_riemann hs.1 (hs.2.1 _ hact'.2.1)
  have hr₁ : conformalRadius (U i) (x i) = ‖deriv (χ.forward i) 0‖ := by
    refine conformalRadius_eq_norm_deriv hR₁ (φ := χ.inverse i) ?_ h₁0
    have hc : connectedComponentIn (U i) (x i) = U i :=
      puzzle_component_eq hs.1 (hs.2.1 _ hact.2.1)
    rw [hc]
    exact h₁.1
  have hr₂ : conformalRadius (U (i+1)) (x (i+1)) = ‖deriv (χ.forward (i+1)) 0‖ := by
    refine conformalRadius_eq_norm_deriv hR₂ (φ := χ.inverse (i+1)) ?_ h₂0
    have hc : connectedComponentIn (U (i+1)) (x (i+1)) = U (i+1) :=
      puzzle_component_eq hs.1 (hs.2.1 _ hact'.2.1)
    rw [hc]
    exact h₂.1
  have hinv := pair_norm_deriv_mul h₁.1 zero_mem_unitDisk
  rw [h₁0, ← hr₁] at hinv
  have hnorm : ‖deriv B 0‖ = CLossDef.B (β i) := by
    change ‖deriv (χ.inverse i ∘ (F ∘ χ.forward (i+1))) 0‖ = _
    rw [deriv_comp 0 (by simpa only [comp_apply, h₂0, he] using h₁.1.2.1.2 _ hx₁)
      ((hf _).comp 0 (h₂.1.1.2 0 zero_mem_unitDisk)),
      deriv_comp 0 (hf _) (h₂.1.1.2 0 zero_mem_unitDisk), comp_apply, h₂0, he,
      norm_mul, norm_mul, ← hr₂]
    change ‖deriv F (x (i+1))‖ * conformalRadius (U (i+1)) (x (i+1)) /
      conformalRadius (U i) (x i) = CLossDef.B (β i) at hfactor
    rw [← hfactor]
    apply (eq_div_iff (conformalRadius_pos hR₁).ne').mpr
    calc
      _ = (‖deriv (χ.inverse i) (x i)‖ * conformalRadius (U i) (x i)) *
        (‖deriv F (x (i+1))‖ * conformalRadius (U (i+1)) (x (i+1))) := by ring
      _ = _ := by rw [hinv, one_mul]
  obtain ⟨a, ha, hda⟩ := hχ.2 i hi
  change deriv (CHeightDef.lagTransition c (CShiftData.shiftLag g (i+1))
    (CShiftData.shiftLag g i) (χ.forward (i+1)) (χ.inverse i)) 0 = _ at hda
  unfold CHeightDef.lagTransition at hda
  have hdiff : CShiftData.shiftLag g (i+1) - CShiftData.shiftLag g i = g.d := by
    simp [CShiftData.shiftLag, Nat.add_mul]
    omega
  rw [hdiff] at hda
  change deriv B 0 = (a : ℂ) at hda
  rw [hda, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hnorm
  rw [hda, hnorm]

private theorem iterated_step_data (hs : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g) (hcov : HasShiftCovers c Γ s g)
    (hχ : IsShiftChartFamily c Γ s g χ) (i k : ℕ) (hik : i + k ≤ g.N) :
    let B := χ.inverse i ∘ (Exp.f c)^[k * g.d] ∘ χ.forward (i+k)
    MapsTo B unitDisk unitDisk ∧ DifferentiableOn ℂ B unitDisk ∧ B 0 = 0 ∧
      deriv B 0 = (Real.exp (-∑ j ∈ Finset.range k, CLossDef.H (β (i+j))) : ℂ) := by
  induction k with
  | zero =>
    have hp := (hχ.1 i (by simpa using hik)).1
    have he : EqOn (χ.inverse i ∘ (Exp.f c)^[0*g.d] ∘ χ.forward (i+0)) id unitDisk := by
      intro z hz
      simpa using hp.2.2.2.2.1 hz
    refine ⟨fun z hz => he hz ▸ hz, differentiableOn_id.congr he, he zero_mem_unitDisk, ?_⟩
    rw [deriv_eq_of_eqOn_open isOpen_unitDisk zero_mem_unitDisk he]
    simp
  | succ k ih =>
    let A := χ.inverse i ∘ (Exp.f c)^[k*g.d] ∘ χ.forward (i+k)
    let B := χ.inverse (i+k) ∘ F ∘ χ.forward (i+k+1)
    let C := χ.inverse i ∘ (Exp.f c)^[(k+1)*g.d] ∘ χ.forward (i+(k+1))
    obtain ⟨hmA, hdA, hzA, hderA⟩ := ih (by omega)
    obtain ⟨hmB, hdB, hzB, hderB⟩ := step_data hs hg hcov hχ (i := i+k) (by omega)
    have hp := (hχ.1 (i+k) (by omega)).1
    have hp' := (hχ.1 (i+k+1) (by omega)).1
    have hf := (plane_cover_mapsTo (hcov (i+k) (by omega)).2.1).mono_right
      (sdiff_subset : U (i+k) \ {0} ⊆ U (i+k))
    change MapsTo A unitDisk unitDisk at hmA
    change DifferentiableOn ℂ A unitDisk at hdA
    change A 0 = 0 at hzA
    change deriv A 0 = _ at hderA
    change MapsTo B unitDisk unitDisk at hmB
    change DifferentiableOn ℂ B unitDisk at hdB
    change B 0 = 0 at hzB
    change deriv B 0 = _ at hderB
    have he : EqOn C (A ∘ B) unitDisk := by
      intro z hz
      dsimp [A, B, C]
      rw [Nat.add_mul, Nat.one_mul, iterate_add_apply, ← Nat.add_assoc,
        hp.2.2.2.2.2 (hf (hp'.2.2.1 hz))]
    refine ⟨(hmA.comp hmB).congr he.symm, (hdA.comp hdB hmB).congr he,
      (he zero_mem_unitDisk).trans (by simp only [comp_apply, hzB, hzA]), ?_⟩
    change deriv C 0 = _
    rw [deriv_eq_of_eqOn_open isOpen_unitDisk zero_mem_unitDisk he,
      deriv_comp 0 (by
        change DifferentiableAt ℂ A (B 0)
        rw [hzB]
        exact hdA.differentiableAt (isOpen_unitDisk.mem_nhds zero_mem_unitDisk))
        (hdB.differentiableAt (isOpen_unitDisk.mem_nhds zero_mem_unitDisk)),
      hzB, hderA, hderB, Finset.sum_range_succ, neg_add, Real.exp_add, Complex.ofReal_mul]
    have hb : 0 < CLossDef.B (β (i+k)) := by
      unfold CLossDef.B
      split_ifs with hb
      · norm_num
      · have ht : 0 < β (i+k) := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
        exact div_pos ht (Real.sinh_pos_iff.mpr ht)
    rw [show -CLossDef.H (β (i+k)) = Real.log (CLossDef.B (β (i+k))) by
      simp [CLossDef.H], Real.exp_log hb]

private theorem chart_green {V : Set ℂ} {ψ φ : ℂ → ℂ} {y z : ℂ}
    (hV : IsRiemannComponent V y) (hc : connectedComponentIn V y = V)
    (hpair : BiholomorphicPair unitDisk V ψ φ) (hy : y ∈ V) (hz : z ∈ V) :
    (Geometry.green V y z).toReal =
      -Real.log ‖(φ z - φ y) / (1 - star (φ y) * φ z)‖ := by
  have hya := hpair.2.2.2.1 hy
  have hza := hpair.2.2.2.1 hz
  have hd := isRiemannComponent_of_domain isOpen_unitDisk disk_simplyConnected disk_proper hya
  have hp : IsBiholomorphism (connectedComponentIn V y)
      (connectedComponentIn unitDisk (φ y)) φ := by
    rw [hc, disk_component hya]
    exact ⟨ψ, pair_symm hpair⟩
  change Specs.YeChenExp.Green.planeGreen V y z = _
  rw [← planeGreen_biholomorphic hV hd hp (hc.symm ▸ hz), planeGreen_unitDisk hya hza]

private theorem shift_alpha_data (hs : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g) (hχ : IsShiftChartFamily c Γ s g χ)
    {i : ℕ} (hi : i ≤ g.N) :
    shiftAlpha χ i ∈ unitDisk ∧ 0 < β i ∧ ‖shiftAlpha χ i‖ = Real.exp (-β i) ∧
      ‖shiftDirection c Γ s g χ i‖ = 1 := by
  have hact := (hg.2.2.2.2.2.1 i hi).2
  have hdef := hs.2.1 _ hact.1
  have hp := hχ.1 i hi
  have hp0 : χ.forward i 0 = x i := hp.2
  have hx : x i ∈ U i := hp0 ▸ hp.1.2.2.1 zero_mem_unitDisk
  have hα : shiftAlpha χ i ∈ unitDisk := hp.1.2.2.2.1 hact.2
  have hc : connectedComponentIn (U i) (x i) = U i := puzzle_component_eq hs.1 hdef
  have hz : (0 : ℂ) ∈ connectedComponentIn (U i) (x i) := hc.symm ▸ hact.2
  have hpair : BiholomorphicPair unitDisk (connectedComponentIn (U i) (x i))
      (χ.forward i) (χ.inverse i) := by rw [hc]; exact hp.1
  have hr : IsRiemannComponent (U i) (x i) := puzzle_riemann hs.1 hdef
  have hsym := planeGreenExtended_symm hr hz
  have he := planeGreen_eq_riemann hr hpair hp0 hz (Ne.symm (mark_ne_zero hs hg hi))
  change (Geometry.green (U i) (x i) 0).toReal = -Real.log ‖shiftAlpha χ i‖ at he
  change Geometry.green (U i) (x i) 0 = Geometry.green (U i) 0 (x i) at hsym
  rw [hsym] at he
  change β i = _ at he
  have hn : 0 < ‖shiftAlpha χ i‖ := by
    apply norm_pos_iff.mpr
    intro hh
    have hz := hp.1.2.2.2.2.2 hact.2
    change χ.forward i (shiftAlpha χ i) = 0 at hz
    rw [hh, hp0] at hz
    exact mark_ne_zero hs hg hi hz
  have hβ : 0 < β i := by rw [he]; exact neg_pos.mpr (Real.log_neg hn (mem_ball_zero_iff.mp hα))
  have hex : ‖shiftAlpha χ i‖ = Real.exp (-β i) := by
    rw [he, neg_neg, Real.exp_log hn]
  refine ⟨hα, hβ, hex, ?_⟩
  simp [CShiftData.shiftDirection, hex, ← Real.exp_add]

private theorem shift_return_near_direction
    {ε j₀ : ℝ} (hε : 0 < ε)
    (hretain : ∀ {V W : Set ℂ} {z : ℂ}, IsRiemannComponent V 0 → IsRiemannComponent W 0 →
      W ⊆ V → z ≠ 0 → Real.log (conformalRadius V 0 / conformalRadius W 0) ≤ j₀ →
      ε ≤ Specs.YeChenExp.Green.planeGreen V 0 z →
      z ∈ W ∧ ε / 2 ≤ Specs.YeChenExp.Green.planeGreen W 0 z)
    (hs : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hdef : PuzzlePieceDefined c Γ (s.m+s.hi) 0) (hJ : shiftRadiusDrop c Γ s ≤ j₀)
    (hg : IsShiftProgression c Γ s g) (hχ : IsShiftChartFamily c Γ s g χ)
    (hret : CSpacing.greenReturnTime c Γ (s.m+s.lo) ε = (g.T : ℕ∞))
    {i : ℕ} (hi : i ≤ g.N) (hβ₁ : β i ≤ 1) :
    let r := Real.exp (-(ε/2))
    ‖χ.inverse i (Exp.a c g.T) - shiftDirection c Γ s g χ i‖ ≤
      (1 + 2 * (r / (1 - r))) * β i := by
  intro r
  obtain ⟨hT, hret₀⟩ := greenReturnTime_return hret
  have hdepth : s.m + s.lo ≤ s.m + s.hi := by have := hs.2.2.2.1; omega
  have hdef₀ := central_defined_mono hs.1 hdepth hdef
  have ha : Exp.a c g.T ≠ 0 := iterate_exponential_ne_zero hs.1.1 (by omega) 0
  obtain ⟨hmem, hheight⟩ := hretain (puzzle_riemann hs.1 hdef₀) (puzzle_riemann hs.1 hdef)
    (central_nested hs.1 hdepth hdef) ha hJ hret₀
  have hact := (hg.2.2.2.2.2.1 i hi).2
  have hDi := hs.2.1 _ hact.1
  have heq : U i = centralPiece c Γ (s.m + shiftLag g i) :=
    (puzzleActive_iff hact.1 hDi).mp hact
  have hsub : centralPiece c Γ (s.m+s.hi) ⊆ U i := by
    rw [heq]
    have := (Finset.mem_Icc.mp (active_mem_interval hg hi)).2
    exact central_nested hs.1 (by omega) hdef
  have hR : IsRiemannComponent (U i) 0 := by
    rw [heq]
    have hd := central_defined_mono hs.1
      (Nat.add_le_add_left (Finset.mem_Icc.mp (active_mem_interval hg hi)).2 s.m) hdef
    exact puzzle_riemann hs.1 hd
  have hc : connectedComponentIn (U i) 0 = U i :=
    (puzzlePiece_domain hs.1 hDi).2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn hact.2
  have hmem' := hsub hmem
  have hhigh := hheight.trans (planeGreen_mono (puzzle_riemann hs.1 hdef) hR hsub (y := Exp.a c g.T))
  have hp := (hχ.1 i hi).1
  let α := shiftAlpha χ i
  let v := χ.inverse i (Exp.a c g.T)
  have ⟨hα, hβ, hex, hζ⟩ := shift_alpha_data hs hg hχ hi
  have hv : v ∈ unitDisk := hp.2.2.2.1 hmem'
  have hlog := chart_green hR hc hp hact.2 hmem'
  change _ = -Real.log ‖(v - α) / (1 - star α * v)‖ at hlog
  change ε / 2 ≤ (Geometry.green (U i) 0 (Exp.a c g.T)).toReal at hhigh
  rw [hlog] at hhigh
  have hn : 0 < ‖(v - α) / (1 - star α * v)‖ := by
    refine norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr ?_)
      (DiskAutomorphisms.denominator_ne_zero α hα v hv))
    intro hvα
    exact ha (hp.2.2.2.2.2.injOn hmem' hact.2 hvα)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hbound : ‖(v - α) / (1 - star α * v)‖ ≤ r :=
    (Real.log_le_iff_le_exp hn).mp (by linarith)
  have hdist := disk_displacement hα hv hr hbound
  have hgap := (radius_gap hβ.le hβ₁).2
  have hgap' : 1 - ‖α‖ ^ 2 ≤ 2 * β i := by
    rw [hex]
    nlinarith [sq_nonneg (1 - Real.exp (-β i))]
  have hζdist : ‖α - shiftDirection c Γ s g χ i‖ ≤ β i := by
    let ζ := shiftDirection c Γ s g χ i
    rw [show α - ζ = ((Real.exp (-β i) : ℂ) - 1) * ζ by
      have he := shiftAlpha_eq c Γ s g χ i
      change α = (Real.exp (-β i) : ℂ) * ζ at he
      rw [he, sub_mul, one_mul]]
    rw [norm_mul, hζ, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by rw [sub_nonpos, Real.exp_le_one_iff]; linarith)]
    linarith
  have h := norm_add_le (v - α) (α - shiftDirection c Γ s g χ i)
  rw [sub_add_sub_cancel] at h
  exact h.trans ((add_le_add (hdist.trans (mul_le_mul_of_nonneg_left hgap'
    (div_nonneg (Real.exp_pos _).le (sub_pos.mpr hr).le))) hζdist).trans_eq (by ring))

private theorem block_at_shifted_mark
    (hs : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hg : IsShiftProgression c Γ s g) (hχ : IsShiftChartFamily c Γ s g χ)
    {i : ℕ} (hi : i + shiftBlock g + shiftBlock g ≤ g.N) :
    shiftBlockMap c g χ i (shiftDiskPoint c s g χ (i + shiftBlock g)) =
      shiftDiskPoint c s g χ i := by
  let b := CShiftData.shiftBlock g
  change i + b + b ≤ g.N at hi
  have hb : b * g.d = g.T := Nat.div_mul_cancel hg.2.2.2.1
  have hlag (k : ℕ) : CShiftData.shiftLag g (k+b) = CShiftData.shiftLag g k + g.T := by
    simp [CShiftData.shiftLag, Nat.add_mul, Nat.add_assoc, hb]
  have hact := (hg.2.2.2.2.2.1 (i+b) (by omega)).2
  have hact' := (hg.2.2.2.2.2.1 (i+b+b) hi).2
  have hsub : U (i+b+b) ⊆ U (i+b) := puzzlePiece_nested hs.1
    (show s.m + CShiftData.shiftLag g (i+b) ≤ s.m + CShiftData.shiftLag g (i+b+b) by
      rw [hlag (i+b)]; omega) ⟨0, hact'.2, hact.2⟩
  have hpair := (hχ.1 (i+b) (by omega)).1
  have hchart := hχ.1 (i+b+b) hi
  have hx : x (i+b+b) ∈ U (i+b+b) := by
    have he : χ.forward (i+b+b) 0 = x (i+b+b) := hchart.2
    rw [← he]
    exact hchart.1.2.2.1 zero_mem_unitDisk
  have hcancel : χ.forward (i+b) (χ.inverse (i+b) (x (i+b+b))) = x (i+b+b) :=
    hpair.2.2.2.2.2 (hsub hx)
  change χ.inverse i ((Exp.f c)^[g.T]
    (χ.forward (i+b) (χ.inverse (i+b) (x (i+b+b))))) = χ.inverse i (x (i+b))
  rw [hcancel]
  congr 1
  have hq := hact'.1
  change CShiftData.shiftLag g (i+b+b) ≤ s.q at hq
  change (Exp.f c)^[g.T] ((Exp.f c)^[s.q - CShiftData.shiftLag g (i+b+b)] s.x) =
    (Exp.f c)^[s.q - CShiftData.shiftLag g (i+b)] s.x
  rw [← iterate_add_apply]
  congr 2
  rw [hlag (i+b)] at hq ⊢
  omega

end Progression

private theorem block_move_bound {B : ℂ → ℂ} {z : ℂ} {K τ a θ : ℝ}
    (h0 : B 0 = 0) (hz : ‖z‖ ≤ 1 - a * θ)
    (ha : 0 < a) (hθ : 0 < θ) (hτ : 0 ≤ τ) (hτθ : τ ≤ θ)
    (hq : ‖1 - dslope B 0 z‖ ^ 2 ≤
      K * τ ^ 2 * (1 - ‖dslope B 0 z‖ ^ 2) / (1 - ‖z‖)) (hK : 0 ≤ K) :
    ‖B z - z‖ ≤ (2*K/a) * τ := by
  let d := ‖1 - dslope B 0 z‖
  have hd : 0 ≤ d := norm_nonneg _
  have hgap : 0 < 1 - ‖z‖ := (mul_pos ha hθ).trans_le (by linarith)
  have hdef : 1 - ‖dslope B 0 z‖ ^ 2 ≤ 2 * d := by
    have h := norm_sub_norm_le (1 : ℂ) (dslope B 0 z)
    rw [norm_one] at h
    change 1 - ‖dslope B 0 z‖ ≤ d at h
    nlinarith [sq_nonneg (1 - ‖dslope B 0 z‖)]
  have hds : d * (a * θ) ≤ 2 * K * τ ^ 2 := by
    by_cases he : d = 0
    · rw [he, zero_mul]
      positivity
    have h₁ := (le_div_iff₀ hgap).mp hq
    have h₂ := mul_le_mul_of_nonneg_left hdef (show 0 ≤ K * τ ^ 2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (show a * θ ≤ 1 - ‖z‖ by linarith)
      (sq_nonneg d)
    change d ^ 2 * (1 - ‖z‖) ≤ _ at h₁
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hd (Ne.symm he))
    calc
      d * (a * θ) * d = d ^ 2 * (a * θ) := by ring
      _ ≤ _ := h₃.trans (h₁.trans (h₂.trans_eq (by ring)))
  have hds' : d ≤ (2*K/a) * τ := by
    apply le_of_mul_le_mul_right _ (mul_pos ha hθ)
    calc
      d * (a * θ) ≤ 2 * K * τ ^ 2 := hds
      _ ≤ (2*K) * (τ * θ) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτθ hτ) (by positivity)
      _ = (2*K/a) * τ * (a * θ) := by field_simp
  calc
    ‖B z - z‖ = ‖z‖ * d := by
      rw [show B z - z = z * (dslope B 0 z - 1) by rw [mul_sub, mul_one, ← norm_mul_dslope h0]]
      rw [norm_mul, norm_sub_rev]
    _ ≤ d := mul_le_of_le_one_left hd (by linarith)
    _ ≤ _ := hds'

private theorem block_direction_bound {B : ℂ → ℂ} {u ζ ξ : ℂ} {β β' τ K M L : ℝ}
    (h0 : B 0 = 0) (hβ : 0 ≤ β) (hβ' : 0 < β') (hτ : 0 ≤ τ)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 0 ≤ L) (hheight : β' ≤ L * β)
    (hsmall : β' ≤ τ) (hζ : ‖ζ‖ = 1)
    (hgap : β' / 2 ≤ 1 - ‖u‖) (hξ : ‖u - ξ‖ ≤ β')
    (hnear : ‖B u - ζ‖ ≤ M * β)
    (hq : ‖1 - dslope B 0 u‖ ^ 2 ≤
      K * τ ^ 2 * (1 - ‖dslope B 0 u‖ ^ 2) / (1 - ‖u‖)) :
    β' * ‖ζ - ξ‖ ≤ (1 + 4*K*M*L + M + L) * τ * β := by
  let d := ‖1 - dslope B 0 u‖
  have hnorm : ‖u‖ ≤ 1 := by linarith
  have hnorm' : ‖B u‖ ≤ ‖dslope B 0 u‖ := by
    rw [norm_mul_dslope h0 u, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hnorm
  have hdef : 1 - ‖dslope B 0 u‖ ^ 2 ≤ 2*M*β := by
    have h := norm_sub_norm_le ζ (B u)
    rw [hζ, norm_sub_rev] at h
    have h' := h.trans hnear
    nlinarith [sq_nonneg (1 - ‖B u‖),
      pow_le_pow_left₀ (norm_nonneg _) hnorm' 2]
  have hh := (le_div_iff₀ ((half_pos hβ').trans_le hgap)).mp hq
  change d ^ 2 * (1 - ‖u‖) ≤ _ at hh
  have hprod : d ^ 2 * (β' / 2) ≤ K * τ ^ 2 * (2*M*β) :=
    (mul_le_mul_of_nonneg_left hgap (sq_nonneg d)).trans
      (hh.trans (mul_le_mul_of_nonneg_left hdef (by positivity)))
  let A := 4*K*M*L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsquare : (β' * d) ^ 2 ≤ A * (τ * β) ^ 2 := by
    calc
      (β' * d) ^ 2 = (2 * β') * (d ^ 2 * (β' / 2)) := by ring
      _ ≤ (2 * β') * (K * τ ^ 2 * (2*M*β)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ (2 * (L * β)) * (K * τ ^ 2 * (2*M*β)) := by gcongr
      _ = _ := by dsimp [A]; ring
  have hweighted : β' * d ≤ (1 + A) * (τ * β) := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ A * (τ * β) ^ 2 := hsquare
      _ ≤ (1 + A) ^ 2 * (τ * β) ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A]) (sq_nonneg _)
      _ = _ := by ring
  have hmove : ‖B u - u‖ ≤ d := by
    calc
      ‖B u - u‖ = ‖u‖ * d := by
        rw [show B u - u = u * (dslope B 0 u - 1) by rw [mul_sub, mul_one, ← norm_mul_dslope h0]]
        rw [norm_mul, norm_sub_rev]
      _ ≤ d := mul_le_of_le_one_left (norm_nonneg _) hnorm
  have ht := norm_add_le (ζ - B u) ((B u - u) + (u - ξ))
  rw [show ζ - B u + (B u - u + (u - ξ)) = ζ - ξ by abel] at ht
  have hb : ‖ζ - ξ‖ ≤ M * β + (d + β') :=
    ht.trans (add_le_add (by rw [norm_sub_rev]; exact hnear)
      ((norm_add_le _ _).trans (add_le_add hmove hξ)))
  calc
    _ ≤ β' * (M * β + (d + β')) := mul_le_mul_of_nonneg_left hb hβ'.le
    _ = β' * (M * β) + β' * d + β' * β' := by ring
    _ ≤ τ * (M * β) + (1 + A) * (τ * β) + τ * (L*β) := by gcongr
    _ = _ := by dsimp [A]; ring

set_option maxHeartbeats 800000 in
theorem shift_angle_family : CAngle.shift_angle_family_type := by
  intro ε κ D hε hκ hD
  obtain ⟨j, hj, hshift⟩ := one_shift_family ε κ D hε hκ hD
  obtain ⟨j', hj', hretain⟩ := green_height_retained hε
  refine ⟨min j j', lt_min hj hj', ?_⟩
  intro E₀ hE₀
  obtain ⟨a, L, ha, hL, hshift⟩ := hshift E₀ hE₀
  obtain ⟨_, Q, _, hQ, hquad⟩ := H_quadratic_on 1 zero_le_one
  let K := 2 * Q * D
  let r := Real.exp (-(ε/2))
  let M := 1 + 2 * (r / (1 - r))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hM : 0 ≤ M := by
    have : 0 ≤ r / (1-r) := div_nonneg (Real.exp_pos _).le (sub_pos.mpr hr).le
    dsimp [M]
    linarith
  have hK : 0 < K := by dsimp [K]; positivity
  let C := K + 2*K/a + (1 + 4*K*M*L + M + L)
  have hm₁ : 0 ≤ 2*K/a := by positivity
  have hm₂ : 0 ≤ 4*K*M*L := by positivity
  have hC₁ : K ≤ C := by dsimp [C]; linarith
  have hC₂ : 2*K/a ≤ C := by dsimp [C]; linarith
  have hC₃ : 1 + 4*K*M*L + M + L ≤ C := by dsimp [C]; linarith
  refine ⟨C, hK.trans_le hC₁, ?_⟩
  intro l p cs Γs S hcmp hEp hjp
  have hshift' := hshift l p cs Γs S hcmp hEp (hjp.trans (min_le_left _ _))
  obtain ⟨hp, _, _, _, _, _, hS, hσ, hrates⟩ := hcmp
  filter_upwards [hshift', hσ.eventually_le_const zero_lt_one, hrates.bound zero_lt_one]
    with n hn hσ₁ hrate
  let c := cs n
  let Γ := Γs n
  let s := S n
  let σ := CShiftData.shiftSigma c Γ s
  let τ := CShiftData.shiftTau c Γ s
  let θ := CShiftData.shiftTheta p c Γ s
  obtain ⟨hs, hdef, _, hJ, hE, hEmax, hσpos⟩ := hS n
  change 0 < σ at hσpos
  change σ ≤ 1 at hσ₁
  change ‖σ ^ (1/8 : ℝ)‖ ≤ 1 * ‖θ ^ 4‖ at hrate
  have hθ : 0 < θ := div_pos hE (zero_lt_one.trans_le hp)
  have hθ₁ : θ ≤ 1 := (div_le_one (zero_lt_one.trans_le hp)).mpr hEmax
  have hτ : 0 ≤ τ := Real.rpow_nonneg hσpos.le _
  have htaux : σ ^ (1/8 : ℝ) ≤ θ ^ 4 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hσpos.le _),
      abs_of_nonneg (pow_nonneg hθ.le _), one_mul] using hrate
  have hτθ : τ ≤ θ := by
    calc
      τ ≤ σ ^ (1/8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hσpos hσ₁ (by norm_num)
      _ ≤ θ ^ 4 := htaux
      _ ≤ θ := by simpa using pow_le_pow_of_le_one hθ.le hθ₁ (show 1 ≤ 4 by decide)
  have hστ : σ ≤ τ := by
    change σ ≤ σ ^ (1/4 : ℝ)
    have hh := Real.rpow_le_rpow_of_exponent_ge hσpos hσ₁ (show (1/4 : ℝ) ≤ 1 by norm_num)
    simpa only [Real.rpow_one] using hh
  have hτsq : τ ^ 2 = σ ^ (1/2 : ℝ) := by
    change (σ ^ (1/4 : ℝ)) ^ 2 = _
    rw [← Real.rpow_mul_natCast hσpos.le]
    norm_num

  dsimp only
  intro g χ hT hg hcov hχ hmiddle hlast hblock hprefix i hi
  let b := CShiftData.shiftBlock g
  let β := CShiftData.shiftHeight c Γ s g
  let w := CShiftData.shiftDiskPoint c s g χ
  let ζ := CShiftData.shiftDirection c Γ s g χ
  let B := shiftBlockMap c g χ i
  have himax : i ≤ CShiftData.shiftMiddleLast c Γ s g := by
    unfold CShiftData.shiftMiddleLast
    rw [dite_eq_left hmiddle]
    exact Finset.le_max' _ _ hi
  have hi₂ : i+b+b ≤ g.N := by
    change CShiftData.shiftMiddleLast c Γ s g + 2*b ≤ g.N at hlast
    omega
  have hi₁ : i+b ≤ g.N := by omega
  have hβbound (k : ℕ) (hk : k ≤ g.N) : β k ≤ σ :=
    ((intervalMaxHeight_spec c Γ s.x s.q s.m s.lo s.hi hs.2.2.2.1).2
      (CShiftData.shiftLag g k) (active_mem_interval hg hk)).trans (maxHeight_le_sigma hs hdef)
  obtain ⟨hG, hw, _⟩ := hn g χ hT hg hcov hχ hmiddle hlast hblock hprefix
  obtain ⟨_, hheight, hheight'⟩ := hG i hi₁
  have hcompare : β (i+b) ≤ L * β i := hheight.trans hheight'
  have hwgap : ‖w (i+b)‖ ≤ 1 - a * θ :=
    (hw (i+b) (Nat.add_le_add_right himax b)).2.1
  have hwdisk : w (i+b) ∈ unitDisk :=
    mem_ball_zero_iff.mpr (hwgap.trans_lt (by linarith [mul_pos ha hθ]))
  have hb : b * g.d = g.T := Nat.div_mul_cancel hg.2.2.2.1
  let S₀ := ∑ k ∈ Finset.range b, CLossDef.H (β (i+k))
  let A := Real.exp (-S₀)
  have hdata := iterated_step_data hs hg hcov hχ i b hi₁
  simp only [hb] at hdata
  have hmB : MapsTo B unitDisk unitDisk := hdata.1
  have hdB : DifferentiableOn ℂ B unitDisk := hdata.2.1
  have hB0 : B 0 = 0 := hdata.2.2.1
  have hder : deriv B 0 = (A : ℂ) := hdata.2.2.2
  have hA : 0 < A := Real.exp_pos _
  have hlog : -Real.log A = S₀ := by simp [A]
  have hS₀ : S₀ ≤ Q * D * τ ^ 2 := by
    calc
      S₀ ≤ ∑ k ∈ Finset.range b, Q * β (i+k) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_range.mp hk
        exact (hquad _ ⟨ENNReal.toReal_nonneg, (hβbound _ (by omega)).trans hσ₁⟩).2
      _ = Q * (CShiftData.shiftPrefixEnergy c Γ s g (i+b) -
            CShiftData.shiftPrefixEnergy c Γ s g i) := by
        rw [← Finset.mul_sum]
        congr 1
        unfold CShiftData.shiftPrefixEnergy
        rw [Finset.sum_range_add]
        simp [β]
      _ ≤ Q * (D * σ ^ (1/2 : ℝ)) := mul_le_mul_of_nonneg_left (hblock i hi₁) hQ.le
      _ = _ := by rw [hτsq, mul_assoc]
  obtain ⟨hA₁, hquot⟩ := block_quotient_bound hdB hmB hB0 hder hA
  have hdeficit (z : ℂ) (hz : z ∈ unitDisk) : 0 ≤ 1 - ‖dslope B 0 z‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (block_quotient_norm_le hdB hmB hB0 hz))
  have hquot' (z : ℂ) (hz : z ∈ unitDisk) :
      ‖1 - dslope B 0 z‖ ^ 2 ≤ K * τ ^ 2 * (1 - ‖dslope B 0 z‖ ^ 2) / (1 - ‖z‖) := by
    refine (hquot z hz).trans ?_
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le)
    apply mul_le_mul_of_nonneg_right _ (hdeficit z hz)
    change 2 * (-Real.log A) ≤ K * τ ^ 2
    rw [hlog]
    exact (mul_le_mul_of_nonneg_left hS₀ (by norm_num)).trans_eq (by dsimp [K]; ring)
  have hQD : Q * D ≤ K := by dsimp [K]; linarith [mul_pos hQ hD]
  refine ⟨A, hA, hA₁, (dslope_same B 0).trans hder, ?_, ?_, ?_, ?_⟩
  · rw [hlog]
    exact hS₀.trans (mul_le_mul_of_nonneg_right (hQD.trans hC₁) (sq_nonneg τ))
  · intro z hz
    exact (hquot' z hz).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (sq_nonneg τ)) (hdeficit z hz))
      (sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le))
  · have hBw : B (w (i+b)) = w i := block_at_shifted_mark hs hg hχ hi₂
    change ‖w i - w (i+b)‖ ≤ C * τ
    rw [← hBw]
    exact (block_move_bound hB0 hwgap ha hθ hτ hτθ (hquot' _ hwdisk) hK.le).trans
      (mul_le_mul_of_nonneg_right hC₂ hτ)
  · have ⟨_, hβ, _, hζ⟩ := shift_alpha_data hs hg hχ (show i ≤ g.N by omega)
    have ⟨hu, hβ', hα', hζ'⟩ := shift_alpha_data hs hg hχ hi₁
    let u := CShiftData.shiftAlpha χ (i+b)
    have hβunit : β (i+b) ≤ 1 := (hβbound _ hi₁).trans hσ₁
    have hgap := radius_gap hβ'.le hβunit
    have hgap' : β (i+b) / 2 ≤ 1 - ‖u‖ := by rw [hα']; exact hgap.1
    have hξ : ‖u - ζ (i+b)‖ ≤ β (i+b) := by
      have he : u = (Real.exp (-β (i+b)) : ℂ) * ζ (i+b) :=
        shiftAlpha_eq c Γ s g χ (i+b)
      rw [show u - ζ (i+b) = ((Real.exp (-β (i+b)) : ℂ) - 1) * ζ (i+b) by
        rw [he, sub_mul, one_mul]]
      rw [norm_mul, hζ', mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by rw [sub_nonpos, Real.exp_le_one_iff]; linarith)]
      linarith [hgap.2]
    have hBu : B u = χ.inverse i (Exp.a c g.T) := by
      change χ.inverse i ((Exp.f c)^[g.T] (χ.forward (i+b) (χ.inverse (i+b) 0))) = _
      have hact := (hg.2.2.2.2.2.1 (i+b) hi₁).2
      rw [(hχ.1 (i+b) hi₁).1.2.2.2.2.2 hact.2]
      rfl
    have hnear : ‖B u - ζ i‖ ≤ M * β i := by
      rw [hBu]
      exact shift_return_near_direction hε hretain hs hdef
        (hJ.trans (hjp.trans (min_le_right _ _))) hg hχ hT (by omega)
        ((hβbound i (by omega)).trans hσ₁)
    exact (block_direction_bound hB0 hβ.le hβ' hτ hK.le hM hL.le hcompare
      ((hβbound _ hi₁).trans hστ) hζ hgap' hξ hnear (hquot' _ hu)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₃ hτ) hβ.le)

theorem shift_angle : CAngle.shift_angle_type := by
  intro ε κ D E₀ hε hκ hD hE₀
  obtain ⟨j₀, hj₀, hfamily⟩ := shift_angle_family ε κ D hε hκ hD
  obtain ⟨C, hC, hbounds⟩ := hfamily E₀ hE₀
  refine ⟨j₀, C, hj₀, hC, ?_⟩
  intro l p c Γ S hcmp hEp hjp
  exact hbounds l p (fun _ => c) (fun _ => Γ) S hcmp hEp hjp

end YeChenExp
