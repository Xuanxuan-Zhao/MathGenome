import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RectangleShift
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.VerticalIntegral
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C02_03
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.IndexComputations
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open MeasureTheory Complex Filter Set D12Complex D12Complex.IndexComputations
open scoped Topology
open Specs.D12Complex.Ch04.IndexComputations (rectangle_traversal)
namespace JointExpansions.AN16
namespace Shift

private theorem edge (g : ℝ → ℂ) (H : ℂ → ℂ) (u v m d : ℝ) (z w : ℂ)
    (hu : u ≤ v) (hg : ∀ t ∈ Icc u v, g t = z + w * ↑(m*t+d)) :
    (∫ t in u..v, H (g t) * deriv g t) =
      w * ∫ x in m*u+d..m*v+d, H (z + w*x) := by
  rw [← intervalIntegral.smul_integral_comp_mul_add (fun x : ℝ => H (z + w*x)) m d,
      ← intervalIntegral.integral_smul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hu
  intro t ht
  have e : g =ᶠ[𝓝 t] fun s => z + w * ↑(m*s+d) :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hg
  have h := ((((hasDerivAt_id' t).const_mul m).add_const d).ofReal_comp).const_mul w
  dsimp only
  rw [e.eq_of_nhds, e.deriv_eq, (h.const_add z).deriv, real_smul]
  ring

def horiz (H : ℂ → ℂ) (a b y : ℝ) := ∫ x in a..b, H (I*y + x)
def vert (H : ℂ → ℂ) (x R : ℝ) := ∫ y in -R..R, H (x + I*y)

private theorem sides (γ : PiecewiseC1Path) (H : ℂ → ℂ) (a b R : ℝ)
    (ht : rectangle_traversal γ (I*(-R : ℝ) + a) 1 (b-a) (2*R))
    (hc : ContinuousOn H γ.trace) :
    γ.integral H = horiz H a b (-R) + I * vert H b R -
      horiz H a b R - I * vert H a R := by
  obtain ⟨ha,hb,h₀,h₁,h₂,h₃⟩ := ht
  have hi := (intervalIntegral_fin_partition γ.partition.node (fun t => H (γ t) * deriv γ t)
    (γ.partition.piece_integrable_deriv H hc)).1
  rw [γ.partition.first, γ.partition.last, ha, hb] at hi
  have sub (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 4) (huv : u ≤ v) :=
    hi.mono_set (c := u) (d := v) (by
      rw [uIcc_of_le huv, uIcc_of_le (by norm_num : (0:ℝ) ≤ 4)]
      exact Icc_subset_Icc hu hv)
  have e₀ := edge γ H 0 1 (b-a) a (I*(-R : ℝ)) 1 (by norm_num)
    (by intro t ht; rw [h₀ t ht]; push_cast; ring)
  have e₁ := edge γ H 1 2 (2*R) (-3*R) b I (by norm_num)
    (by intro t ht; rw [h₁ t ht]; push_cast; ring)
  have e₂ := edge γ H 2 3 (a-b) (3*b-2*a) (I*R) 1 (by norm_num)
    (by intro t ht; rw [h₂ t ht]; push_cast; ring)
  have e₃ := edge γ H 3 4 (-2*R) (7*R) a I (by norm_num)
    (by intro t ht; rw [h₃ t ht]; push_cast; ring)
  rw [PiecewiseC1Path.integral, C1Partition.integral_eq_intervalIntegral _ _ _ hc, ha, hb]
  have h01 := sub 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h12 := sub 1 2 (by norm_num) (by norm_num) (by norm_num)
  have h23 := sub 2 3 (by norm_num) (by norm_num) (by norm_num)
  have h34 := sub 3 4 (by norm_num) (by norm_num) (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h01.trans (h12.trans h23)) h34,
    ← intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h23,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h12, e₀, e₁, e₂, e₃]
  simp only [one_mul, horiz, vert]
  ring_nf
  rw [intervalIntegral.integral_symm (-R) R, intervalIntegral.integral_symm a b]
  ring

private theorem finiteShift {a b R : ℝ} {Ω : Set ℂ} {P : Finset ℂ} {H : ℂ → ℂ}
    (hab : a < b) (hΩ : IsOpen Ω) (hs : ∀ z : ℂ, z.re ∈ Icc a b → z ∈ Ω)
    (hp : ∀ z ∈ P, z.re ∈ Ioo a b) (hf : ∀ z ∈ Ω, z ∉ P → DifferentiableAt ℂ H z)
    (hr : 0 < R) (htall : ∀ z ∈ P, |z.im| < R) :
    (2 * Real.pi * I : ℂ)⁻¹ * (horiz H a b (-R) + I * vert H b R -
      horiz H a b R - I * vert H a R) = ∑ z ∈ P, Residue.residue H z := by
  classical
  have hw := sub_pos.mpr hab
  have hh : 0 < 2*R := by positivity
  obtain ⟨γ, ht⟩ := rectangle_boundary_exists (I*(-R : ℝ) + a) 1 _ _ norm_one hw hh
  let Γ : IntegralCycle := ⟨Finsupp.single γ 1, by
    simpa [IntegralChain.IsCycle, Finsupp.support_single] using rectangle_closed γ ht⟩
  have tr : Γ.trace = γ.trace := by
    ext z
    simp [IntegralCycle.trace, IntegralCycle.chain, Γ, IntegralChain.trace]
  have inside (z) (hz : z ∈ P) : Γ.index z = 1 := by
    apply (rectangle_index γ _ _ z _ _ norm_one hw hh ht).1
    obtain ⟨h1,h2⟩ := hp z hz
    obtain ⟨h3,h4⟩ := abs_lt.mp (htall z hz)
    simp
    exact ⟨h1,h2,by linarith,by linarith⟩
  have outside (z) (hz : z ∉ Ω) : Γ.index z = 0 := by
    apply (rectangle_index γ _ _ z _ _ norm_one hw hh ht).2
    intro h
    simp at h
    exact hz (hs z ⟨by linarith [h.1], by linarith [h.2.1]⟩)
  have trace : γ.trace ⊆ Ω \ (P : Set ℂ) := by
    intro z hz
    have h := rectangle_trace_coordinates γ one_ne_zero hw hh ht z hz
    simp at h
    refine ⟨hs z ⟨by linarith [h.1.1], by linarith [h.1.2.1]⟩, ?_⟩
    intro hmem
    obtain ⟨h1,h2⟩ := hp z hmem
    obtain ⟨h3,h4⟩ := abs_lt.mp (htall z hmem)
    rcases h.2 with h|h|h|h <;> linarith
  have hol : HolomorphicOn (Ω \ (P : Set ℂ)) H :=
    ⟨hΩ.sdiff P.finite_toSet.isClosed, fun z hz => hf z hz.1 hz.2⟩
  obtain ⟨s, hmem, -, he⟩ := FourVolumeAnalysis.AN04.C02_03.cycleResidueFormula
    Ω P H Γ hΩ (fun z hz => hs z (Ioo_subset_Icc_self (hp z hz)))
    (P.finite_toSet.isClosed.preimage continuous_subtype_val) P.finite_toSet.isDiscrete hol
    (tr ▸ trace) outside
  have eq : s = P := by
    ext z
    rw [hmem]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [inside z h]; exact one_ne_zero⟩⟩
  have ei : Γ.integral H = γ.integral H := by
    simp [IntegralCycle.integral, IntegralCycle.chain, Γ, IntegralChain.integral,
      Finsupp.sum_single_index]
  rw [eq, ei, sides γ H a b R ht (fun z hz =>
    (hol.2 z (trace hz)).continuousAt.continuousWithinAt)] at he
  exact he.trans (Finset.sum_congr rfl fun z hz => by rw [inside z hz, one_mul])

private theorem line {H : ℂ → ℂ} {x C p T : ℝ} (hp : 1 < p)
    (hc : Continuous (fun y : ℝ => H (x + I*y)))
    (hd : ∀ y : ℝ, T ≤ |y| → ‖H (x + I*y)‖ ≤ C * (1 + |y|)^(-p)) :
    Integrable (fun y : ℝ => H (x + I*y)) := by
  have hi : Integrable (fun y : ℝ => (1 + ‖y‖)^(-p)) :=
    integrable_one_add_norm (by simpa using hp)
  refine hc.locallyIntegrable.integrable_of_isBigO_cocompact ?_ (hi.integrableAtFilter _)
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually (eventually_ge_atTop T)]
    with y hy
  simp only [Real.norm_eq_abs] at hy ⊢
  rw [abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + |y|) _)]
  exact hd y hy

private theorem vanish {H : ℂ → ℂ} {a b C p T : ℝ} (hab : a < b) (hp : 1 < p)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → T ≤ |z.im| →
      ‖H z‖ ≤ C * (1 + |z.im|)^(-p))
    (y : ℝ → ℝ) (hy : Tendsto (fun R => |y R|) atTop atTop) :
    Tendsto (fun R => horiz H a b (y R)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < p)).comp
    (tendsto_atTop_mono (f := fun R => |y R|) (g := fun R => 1 + |y R|)
      (fun R => by linarith) hy)
  have h := (ht.const_mul C).mul_const |b-a|
  rw [mul_zero, zero_mul] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hy.eventually (eventually_ge_atTop T)] with R hR
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hab.le] at hx
  have hx' : x ∈ Icc a b := Ioc_subset_Icc_self hx
  simpa [Function.comp_def] using hd (I * y R + x) (by simpa using hx') (by simpa using hR)

private theorem limitShift {a b C p T : ℝ} {Ω : Set ℂ} {P : Finset ℂ} {H : ℂ → ℂ}
    (hab : a < b) (hΩ : IsOpen Ω) (hs : ∀ z : ℂ, z.re ∈ Icc a b → z ∈ Ω)
    (hp : ∀ z ∈ P, z.re ∈ Ioo a b) (hf : ∀ z ∈ Ω, z ∉ P → DifferentiableAt ℂ H z)
    (hexp : 1 < p)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → T ≤ |z.im| →
      ‖H z‖ ≤ C * (1 + |z.im|)^(-p)) :
    Integrable (fun y : ℝ => H (a + I*y)) ∧
    Integrable (fun y : ℝ => H (b + I*y)) ∧
    verticalIntegral b H = verticalIntegral a H + ∑ z ∈ P, Residue.residue H z := by
  have side (x : ℝ) (hx : x ∈ Icc a b) (hx' : x ∉ Ioo a b) :
      Integrable (fun y : ℝ => H (x + I*y)) := by
    have mem (y : ℝ) : ((x : ℂ) + I*y).re ∈ Icc a b := by simpa using hx
    apply line (C := C) (T := T) hexp
    · rw [continuous_iff_continuousAt]
      intro y
      have h := hf _ (hs _ (mem y)) (fun hz => hx' (by simpa using hp _ hz))
      exact h.continuousAt.comp (f := fun t : ℝ => (x : ℂ) + I*t) (by fun_prop)
    · intro y hy
      simpa using hd _ (mem y) (by simpa using hy)
  have ha := side a ⟨le_rfl,hab.le⟩ (by simp)
  have hb := side b ⟨hab.le,le_rfl⟩ (by simp)
  refine ⟨ha,hb,?_⟩
  have va := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have vb := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have ht : Tendsto (fun R : ℝ => |R|) atTop atTop :=
    tendsto_atTop_mono (fun x => le_abs_self x) tendsto_id
  have top := vanish hab hexp hd (fun R => R) ht
  have bot := vanish hab hexp hd (fun R => -R) (by simpa using ht)
  have lim := (((bot.add (vb.const_mul I)).sub top).sub (va.const_mul I)).const_mul
    (2 * Real.pi * I : ℂ)⁻¹
  have large : ∀ᶠ R : ℝ in atTop, ∀ z ∈ P, |z.im| < R :=
    (eventually_all_finset P).mpr fun z _ => eventually_gt_atTop _
  have eq := tendsto_nhds_unique (lim.congr' (f₂ := fun _ => ∑ z ∈ P, Residue.residue H z)
    (by
      filter_upwards [large, eventually_gt_atTop 0] with R hR hr
      exact finiteShift hab hΩ hs hp hf hr hR)) tendsto_const_nhds
  rw [← eq]
  rw [zero_add, sub_zero, ← mul_sub, mul_inv_rev, mul_comm I⁻¹, mul_assoc, inv_mul_cancel_left₀ I_ne_zero]
  unfold verticalIntegral Specs.JointExpansions.AN16.verticalIntegral
  ring

end Shift

theorem rectangleShift : Specs.JointExpansions.AN16.rectangleShift := by
  intro a b Ω P F hab hΩ hs hp hf decay h kernel
  obtain ⟨C,δ,T,hδ,hd⟩ := decay
  obtain ⟨t,rfl⟩ : ∃ t : ℝ, h = fun z => exp (z * t) := by
    rcases kernel with ⟨t, -, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨t,rfl⟩
    · refine ⟨-Real.log x, ?_⟩
      funext z
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_neg, ofReal_log hx.le]
      congr 1
      ring
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
    (f := fun x => Real.exp (x*t)) (by fun_prop)
  refine Shift.limitShift (H := fun z => exp (z*t) * F z) (C := B*C) (T := T) (p := 1+δ) hab hΩ hs hp ?_ ?_ ?_
  · intro z hz hn
    exact (differentiableAt_id.mul_const (t : ℂ)).cexp.mul (hf z hz hn)
  · linarith
  · intro z hz hy
    have bound : Real.exp (z.re*t) ≤ B := hB ⟨_,hz,rfl⟩
    rw [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      mul_assoc, show -(1+δ) = -1-δ by ring]
    exact (mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hd z hz hy) ((Real.exp_pos _).le.trans bound))

end JointExpansions.AN16
