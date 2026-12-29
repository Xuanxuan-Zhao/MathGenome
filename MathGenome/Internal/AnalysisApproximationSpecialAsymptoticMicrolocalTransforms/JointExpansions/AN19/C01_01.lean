import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_01
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.C01_01
variable {n : ℕ} {U : Set (E n)} {m : ℝ} {a : Sym n}

private theorem rhoPos (ξ : E n) : 0 < rho ξ := by
  unfold rho
  positivity

theorem homogeneous_vanishes : Expected.homogeneous_vanishes := by
  intro n U m a h bound x hx ξ hξ
  obtain ⟨C,R,hC⟩ := bound x hx
  have hp := norm_pos_iff.mpr hξ
  have lim : Tendsto (fun r : ℝ => rho (r • ξ) / r) atTop (𝓝 ‖ξ‖) := by
    have t : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have s := ((t.pow 2).add (tendsto_const_nhds (x := ‖ξ‖ ^ 2))).sqrt
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq hp.le] at s
    apply s.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp [rho]
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    conv_rhs => arg 2; rw [← Real.sqrt_sq hr.le]
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have t := (tendsto_const_nhds (x := C) |>.mul
    (lim.rpow_const (p := m - 1) (.inl hp.ne'))).div_atTop
    (tendsto_id (α := ℝ) (x := atTop))
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds t
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (R / ‖ξ‖)] with r hr hr'
  have b := hC (r • ξ) (by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (div_lt_iff₀ hp).mp hr')
  rw [h x hx ξ hξ r hr, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), mul_comm] at b
  dsimp
  rw [Real.div_rpow (rhoPos _).le hr.le, Real.rpow_sub_one hr.ne']
  convert (le_div_iff₀ (Real.rpow_pos_of_pos hr m)).mpr b using 1
  field_simp

private theorem smoothCut {χ : E n → ℂ} (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ {ξ | ξ ≠ 0})) (hc : SymbolCutoff χ)
    {z : E n × E n} (hz : z.1 ∈ U) :
    ContDiffAt ℝ ∞ (fun w => χ w.2 * a w) z := by
  by_cases h : z.2 = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have t : Tendsto Prod.snd (𝓝 z) (𝓝 (0 : E n)) := h ▸ continuousAt_snd
    filter_upwards [t.eventually hc.2.1] with w hw
    simp [hw]
  · exact (hc.1.contDiffAt.comp z contDiffAt_snd).mul
      (ha.contDiffAt ((hU.prod isOpen_ne).mem_nhds ⟨hz,h⟩))

private theorem transfer {b : Sym n} (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ))
    (hb : ∀ K ⊆ U, IsCompact K → symbolBounds K m b)
    (R : ℝ) (h : ∀ z, R < ‖z.2‖ → a z = b z) : IsSymbol U m a := by
  refine ⟨hU,ha,?_⟩
  intro K hK hc α β
  obtain ⟨C,hC,bound⟩ := hb K hK hc α β
  have sm (ds : List (E n × E n)) :
      ContDiffOn ℝ ∞ (partials ds a) (U ×ˢ Set.univ) := by
    induction ds with
    | nil => exact ha
    | cons v ds ih =>
      exact (ih.fderiv_of_isOpen (m := ∞) (hU.prod isOpen_univ) (by simp)).clm_apply
        (contDiffOn_const (c := v))
  let s := m - (∑ i, β i : ℕ)
  have w : Continuous (fun z : E n × E n => rho z.2 ^ s) := by
    have t : Continuous (fun z : E n × E n => rho z.2) := by unfold rho; fun_prop
    exact t.rpow_const (fun z => Or.inl (rhoPos z.2).ne')
  have ca : ContinuousOn (mixed α β a) (U ×ˢ Set.univ) := by unfold mixed; exact (sm _).continuousOn
  obtain ⟨D,bd⟩ := (hc.prod (isCompact_closedBall (0 : E n) R)).exists_bound_of_continuousOn
    ((ca.norm.div w.continuousOn (fun z _ => (Real.rpow_pos_of_pos (rhoPos z.2) s).ne')).mono
      (Set.prod_mono hK (Set.subset_univ _)))
  refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
  intro x hx ξ
  have pos := Real.rpow_pos_of_pos (rhoPos ξ) s
  rw [← div_le_iff₀ pos]
  by_cases hr : R < ‖ξ‖
  · have eq (ds : List (E n × E n)) :
        partials ds a =ᶠ[𝓝 (x,ξ)] partials ds b := by
      induction ds with
      | nil => exact ((continuousAt_snd (p := (x,ξ))).norm.eventually (lt_mem_nhds hr)).mono h
      | cons v ds ih =>
        exact (ih.fderiv (𝕜 := ℝ)).mono fun z hz =>
          congrArg (fun f : (E n × E n) →L[ℝ] ℂ => f v) hz
    have e : mixed α β a (x,ξ) = mixed α β b (x,ξ) := by unfold mixed; exact (eq _).eq_of_nhds
    rw [e]
    exact le_max_of_le_left ((div_le_iff₀ pos).mpr (bound x hx ξ))
  · exact le_max_of_le_right ((le_abs_self _).trans (bd (x,ξ)
      ⟨hx, by simpa [Metric.mem_closedBall] using le_of_not_gt hr⟩))

theorem cutoff_smoothing : Expected.cutoff_smoothing := by
  intro n U a χ ψ hU ha hχ hψ m
  obtain ⟨R,hR⟩ := hχ.2.2
  obtain ⟨S,hS⟩ := hψ.2.2
  refine transfer (b := 0) hU ?_ ?_ (max R S) ?_
  · intro z hz
    exact ((smoothCut hU ha hχ hz.1).sub (smoothCut hU ha hψ hz.1)).contDiffWithinAt
  · intro K _ _ α β
    have zero (ds : List (E n × E n)) : partials ds (0 : Sym n) = 0 := by
      induction ds with
      | nil => rfl
      | cons v ds ih =>
        funext z
        change fderiv ℝ (partials ds (0 : Sym n)) z v = 0
        rw [ih]
        simp
    refine ⟨0,le_rfl,?_⟩
    intro x _ ξ
    simp [mixed, zero]
  · intro z hz
    simp [hR _ (max_lt_iff.mp hz).1, hS _ (max_lt_iff.mp hz).2]

theorem change_cutoff : Expected.change_cutoff := by
  intro n U m a χ ψ b hb hp
  obtain ⟨R,hR⟩ := hb.2.1.2.2
  obtain ⟨S,hS⟩ := hp.2.2
  refine ⟨hb.1,hp,hb.2.2.1,?_⟩
  intro N hN
  refine transfer hb.1.1 ?_ (hb.2.2.2 N hN).2.2 (max R S) ?_
  · unfold remainderSym
    apply hb.1.2.1.sub
    apply ContDiffOn.sum
    intro i _ z hz
    exact (smoothCut hb.1.1 (hb.2.2.1 i).2 hp hz.1).contDiffWithinAt
  · intro z hz
    simp [remainderSym,hR _ (max_lt_iff.mp hz).1,hS _ (max_lt_iff.mp hz).2]

private theorem pointBound (ha : IsSymbol U m a) {x : E n} (hx : x ∈ U) :
    ∃ C : ℝ, ∀ ξ, ‖a (x,ξ)‖ ≤ C * rho ξ ^ m := by
  obtain ⟨C,_,hC⟩ := ha.2.2 {x} (Set.singleton_subset_iff.mpr hx) isCompact_singleton 0 0
  refine ⟨C, fun ξ => ?_⟩
  have hz : coords (0 : MI n) = [] := by simp [coords, List.flatMap_eq_nil_iff]
  simpa [mixed, hz, partials] using hC x rfl ξ

theorem unique_coefficients : Expected.unique_coefficients := by
  intro n U m a χ ψ b c hb hc'
  have hc := change_cutoff hc' hb.2.1
  obtain ⟨R,hR⟩ := hb.2.1.2.2
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hom : HomogeneousOn U (m - j) (b j - c j) := by
      intro x hx ξ hξ r hr
      simp only [Pi.sub_apply, (hb.2.2.1 j).1 x hx ξ hξ r hr,
        (hc.2.2.1 j).1 x hx ξ hξ r hr, smul_sub]
    suffices H : ∀ x ∈ U, ∃ C S : ℝ, ∀ ξ, S < ‖ξ‖ →
        ‖(b j - c j) (x,ξ)‖ ≤ C * rho ξ ^ (m - j - 1) by
      intro x hx ξ hξ
      exact sub_eq_zero.mp (homogeneous_vanishes hom H x hx ξ hξ)
    intro x hx
    obtain ⟨B,hB⟩ := pointBound (hb.2.2.2 (j+1) (Nat.succ_pos _)) hx
    obtain ⟨C,hC⟩ := pointBound (hc.2.2.2 (j+1) (Nat.succ_pos _)) hx
    refine ⟨C+B,max R 0,?_⟩
    intro ξ hξ
    have hn := norm_pos_iff.mp (max_lt_iff.mp hξ).2
    have eq : (b j - c j) (x,ξ) = remainderSym a χ c (j+1) (x,ξ) -
        remainderSym a χ b (j+1) (x,ξ) := by
      have sums : (∑ i ∈ Finset.range j, b i (x,ξ)) = ∑ i ∈ Finset.range j, c i (x,ξ) :=
        Finset.sum_congr rfl fun i hi => ih i (Finset.mem_range.mp hi) x hx ξ hn
      simp only [Pi.sub_apply,remainderSym,Finset.sum_range_succ,hR ξ (max_lt_iff.mp hξ).1,
        one_mul,sums]
      ring
    rw [eq,add_mul, show m - j - 1 = m - ((j+1 : ℕ) : ℝ) by push_cast; ring]
    exact (norm_sub_le _ _).trans (add_le_add (hC ξ) (hB ξ))
abbrev mixed : JointExpansions.AN19.Expected.mixedType := @JointExpansions.AN19.mixed
abbrev symbolBounds : JointExpansions.AN19.Expected.symbolBoundsType := @JointExpansions.AN19.symbolBounds
abbrev symbolSeminorm : JointExpansions.AN19.Expected.symbolSeminormType := @JointExpansions.AN19.symbolSeminorm
abbrev IsSymbol : JointExpansions.AN19.Expected.IsSymbolType := @JointExpansions.AN19.IsSymbol
abbrev UniformSymbol : JointExpansions.AN19.Expected.UniformSymbolType := @JointExpansions.AN19.UniformSymbol
abbrev Smoothing : JointExpansions.AN19.Expected.SmoothingType := @JointExpansions.AN19.Smoothing
abbrev IsAmplitude : JointExpansions.AN19.Expected.IsAmplitudeType := @JointExpansions.AN19.IsAmplitude
abbrev LeadingSymbol : JointExpansions.AN19.Expected.LeadingSymbolType := @JointExpansions.AN19.LeadingSymbol
abbrev HomogeneousOn : JointExpansions.AN19.Expected.HomogeneousOnType := @JointExpansions.AN19.HomogeneousOn
abbrev SymbolCutoff : JointExpansions.AN19.Expected.SymbolCutoffType := @JointExpansions.AN19.SymbolCutoff
abbrev remainderSym : JointExpansions.AN19.Expected.remainderSymType := @JointExpansions.AN19.remainderSym
abbrev ClassicalExpansion : JointExpansions.AN19.Expected.ClassicalExpansionType := @JointExpansions.AN19.ClassicalExpansion
abbrev ClassicalSymbol : JointExpansions.AN19.Expected.ClassicalSymbolType := @JointExpansions.AN19.ClassicalSymbol
abbrev PrincipalHomogeneous : JointExpansions.AN19.Expected.PrincipalHomogeneousType := @JointExpansions.AN19.PrincipalHomogeneous
abbrev EntrywiseSym : JointExpansions.AN19.Expected.EntrywiseSymType := @JointExpansions.AN19.EntrywiseSym
end JointExpansions.AN19.C01_01
