import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0103
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LengthDistance
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricVariation
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SupportDistribution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TerminalActionBound
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.IntrinsicIndexSupport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialIndexBridge
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DistanceCutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped Topology ContDiff
namespace IndexGeometry.GEO12.DistanceCutoff
open Real (smoothTransition)

private def bump (x : ℝ) := smoothTransition (4*(x-1)) * smoothTransition (4*(2-x))

private theorem bump_smooth : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private theorem bump_range (x : ℝ) : bump x ∈ Icc (0 : ℝ) 1 := by
  open Real.smoothTransition in
    exact ⟨mul_nonneg (nonneg _) (nonneg _), (mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _)⟩

private theorem bump_right {x : ℝ} (hx : 3/2 ≤ x) : deriv bump x ≤ 0 := by
  have h : bump =ᶠ[𝓝 x] (fun y => smoothTransition (4*(2-y))) := by
    filter_upwards [lt_mem_nhds (show (5:ℝ)/4 < x by linarith)] with y hy
    simp [bump, Real.smoothTransition.one_of_one_le (show 1 ≤ 4*(y-1) by linarith)]
  rw [h.deriv_eq]
  exact Antitone.deriv_nonpos (fun a b hab => Real.smoothTransition.monotone (by linarith))

private def tailMass (s : ℝ) := ∫ x in s..2, bump x

private theorem tail_pos {s : ℝ} (hs : s ≤ 3/2) : 0 < tailMass s := by
  apply integral_pos (by linarith) bump_smooth.continuous.continuousOn
    (fun x _ => (bump_range x).1)
  refine ⟨3/2, ⟨hs, by norm_num⟩, ?_⟩
  exact mul_pos (Real.smoothTransition.pos_of_pos (by norm_num))
    (Real.smoothTransition.pos_of_pos (by norm_num))

private theorem tail_left {s : ℝ} (hs : s ≤ 1) : tailMass s = tailMass 1 := by
  have hi := bump_smooth.continuous.intervalIntegrable (μ := volume)
  have h := integral_add_adjacent_intervals (hi s 1) (hi 1 2)
  have hz : (∫ x in s..1, bump x) = 0 := by
    apply integral_zero_ae
    filter_upwards with x hx
    rw [uIoc_of_le hs] at hx
    simp [bump, Real.smoothTransition.zero_of_nonpos (show 4*(x-1) ≤ 0 by linarith [hx.2])]
  rw [hz, zero_add] at h
  exact h.symm

private theorem tail_right {s : ℝ} (hs : 2 ≤ s) : tailMass s = 0 := by
  apply integral_zero_ae
  filter_upwards with x hx
  rw [uIoc_of_ge hs] at hx
  simp [bump, Real.smoothTransition.zero_of_nonpos (show 4*(2-x) ≤ 0 by linarith [hx.1])]

private theorem tail_deriv (x : ℝ) : HasDerivAt tailMass (-bump x) x :=
  integral_hasDerivAt_left (bump_smooth.continuous.intervalIntegrable x 2)
    bump_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    bump_smooth.continuous.continuousAt

private theorem bump_left {x : ℝ} (hx : x < 1) : deriv bump x = 0 := by
  have h : bump =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [bump, Real.smoothTransition.zero_of_nonpos (show 4*(y-1) ≤ 0 by linarith)]
  rw [h.deriv_eq, deriv_const]

theorem profile : Specs.IndexGeometry.GEO12.DistanceCutoff.profile := by
  let N := tailMass 1
  have hN : 0 < N := tail_pos (by norm_num)
  let f := fun x => tailMass x / N
  have df (x : ℝ) : HasDerivAt f (-bump x / N) x := (tail_deriv x).div_const N
  have hf : Differentiable ℝ f := fun x => (df x).differentiableAt
  have he : deriv f = fun x => -bump x / N := funext fun x => (df x).deriv
  have hdf : ContDiff ℝ ∞ (deriv f) := by
    rw [he]
    exact bump_smooth.neg.div_const N
  have hs := contDiff_infty_iff_deriv.mpr ⟨hf,hdf⟩
  have hm : Antitone f := antitone_of_deriv_nonpos hf fun x => by
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (bump_range x).1) hN.le
  have hr (x : ℝ) (hx : 2 ≤ x) : f x = 0 := by simp [f, tail_right hx]
  have hp (x : ℝ) : 0 ≤ f x := by
    rcases le_total x 2 with h|h
    · exact (hr 2 le_rfl).symm.le.trans (hm h)
    · exact (hr x h).ge
  have hpos (x : ℝ) (hx : x ≤ 3/2) : 0 < f x := div_pos (tail_pos hx) hN
  have hc : ContinuousOn (fun x => -2 * deriv (deriv f) x / f x) (Icc 1 (3/2)) :=
    (continuousOn_const.mul (hdf.continuous_deriv (by simp)).continuousOn).div
      hf.continuous.continuousOn fun x hx => (hpos x hx.2).ne'
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image hc
  let B := max (4 / N^2) A
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < 4 / N^2) (le_max_left _ _)
  have h2 (x : ℝ) : -2 * deriv (deriv f) x ≤ B * f x := by
    by_cases hx : x ∈ Icc (1:ℝ) (3/2)
    · exact (div_le_iff₀ (hpos x hx.2)).mp ((hA (mem_image_of_mem _ hx)).trans (le_max_right _ _))
    have hd : deriv bump x ≤ 0 := by
      by_cases h : x < 1
      · exact (bump_left h).le
      · exact bump_right (by by_contra! h'; exact hx ⟨le_of_not_gt h,h'.le⟩)
    have hdd : 0 ≤ deriv (deriv f) x := by
      rw [he, deriv_div_const, deriv.fun_neg]
      exact div_nonneg (neg_nonneg.mpr hd) hN.le
    exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hdd).trans (mul_nonneg hB.le (hp x))
  have eq : deriv (fun x => f x * f x) = fun x => deriv f x * f x + f x * deriv f x :=
    funext fun x => ((hf x).hasDerivAt.mul (hf x).hasDerivAt).deriv
  refine ⟨fun x => f x * f x, B, hB, hs.mul hs,
    fun a b h => mul_self_le_mul_self (hp b) (hm h), ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [f, tail_left hx, show tailMass 1 = N from rfl, div_self hN.ne']
  · intro x hx
    simp [hr x hx]
  · intro x
    rw [eq]
    have hb := mul_self_le_mul_self (bump_range x).1 (bump_range x).2
    have hl : 4 * deriv f x ^ 2 ≤ B := by
      apply le_trans _ (le_max_left _ _)
      rw [he]
      dsimp only
      field_simp
      nlinarith
    convert mul_le_mul_of_nonneg_right hl (mul_self_nonneg (f x)) using 1
    ring
  · intro x
    have hd := hdf.differentiable (by simp) x
    rw [eq, deriv_fun_add (hd.fun_mul (hf x)) ((hf x).fun_mul hd), deriv_fun_mul hd (hf x),
      deriv_fun_mul (hf x) hd]
    nlinarith [mul_le_mul_of_nonneg_right (h2 x) (hp x), sq_nonneg (deriv f x)]

/-- Along a unit speed minimizing segment of length ℓ, R denotes radial Ricci.
The tail cancels exactly with the time variation of length. -/
theorem index_error {a ℓ n K : ℝ} (ha : 0 < a) (hal : a ≤ ℓ)
    (hn : 1 ≤ n) (hK : 0 ≤ K) {R : ℝ → ℝ} (hr : IntervalIntegrable R volume 0 ℓ)
    (bound : ∀ s ∈ Icc (0:ℝ) a, R s ≤ n*K) :
    (∫ s in 0..a, (n-1)/a^2 - (s/a)^2 * R s) + (∫ s in a..ℓ, -R s) ≤
      (∫ s in 0..ℓ, -R s) + n*(1/a+a*K) := by
  have h₁ : IntervalIntegrable R volume 0 a := hr.mono_set (by
    rw [uIcc_of_le ha.le, uIcc_of_le (ha.le.trans hal)]
    exact Icc_subset_Icc_right hal)
  have hi := h₁.neg
  have hj : IntervalIntegrable (-R) volume a ℓ := hr.neg.mono_set (by
    rw [uIcc_of_le hal, uIcc_of_le (ha.le.trans hal)]
    exact Icc_subset_Icc_left ha.le)
  have hc : IntervalIntegrable (fun s => (n-1)/a^2 - (s/a)^2 * R s) volume 0 a :=
    intervalIntegrable_const.sub (h₁.continuousOn_mul ((continuousOn_id.div_const a).pow 2))
  have he : (∫ s in 0..a, (n-1)/a^2 - (s/a)^2 * R s) ≤
      ∫ s in 0..a, -R s + (n/a^2 + n*K) := by
    apply integral_mono_on ha.le hc
      (hi.add intervalIntegrable_const)
    intro s hs
    have hs' := div_le_one_of_le₀ hs.2 ha.le
    have ht : 0 ≤ 1 - (s/a)^2 := by
      nlinarith [div_nonneg hs.1 ha.le]
    have h := mul_le_mul_of_nonneg_left (bound s hs) ht
    rw [sub_div, Pi.neg_apply]
    nlinarith [mul_nonneg (sq_nonneg (s/a)) (mul_nonneg (by linarith : 0 ≤ n) hK),
      show 0 ≤ 1/a^2 by positivity]
  change IntervalIntegrable (fun s => -R s) volume 0 a at hi
  rw [integral_add hi intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at he
  change IntervalIntegrable (fun s => -R s) volume a ℓ at hj
  rw [← integral_add_adjacent_intervals hi hj]
  have heq : a * (n/a^2 + n*K) = n*(1/a+a*K) := by field_simp
  linarith

theorem typeI_error {H t c K : ℝ} (ht : t < H) :
    -c * (1 / Real.sqrt (H-t) + Real.sqrt (H-t) * (K/(H-t))) =
      -(c*(1+K)) / Real.sqrt (H-t) := by
  have hp := sub_pos.mpr ht
  have h := Real.sq_sqrt hp.le
  field_simp
  linear_combination -c*K*h

theorem shift_deriv {H t : ℝ} (C : ℝ) (ht : t < H) :
    HasDerivAt (shift H C) (C / Real.sqrt (H-t)) t := by
  have h := (((hasDerivAt_id' t).const_sub H).sqrt (sub_pos.mpr ht).ne').const_sub (Real.sqrt H)
  convert h.const_mul (2*C) using 1
  · rfl
  have hp := sub_pos.mpr ht
  field_simp

theorem transition {H t C L r : ℝ} (ht : t ∈ Ico 0 H) (hc : 0 ≤ C)
    (hL : Real.sqrt H ≤ L - 2*C*Real.sqrt H) (hr : L ≤ r + shift H C t) :
    Real.sqrt (H-t) ≤ r := by
  unfold shift at hr
  nlinarith [Real.sqrt_le_sqrt (sub_le_self H ht.1), Real.sqrt_nonneg (H-t)]

open SupportDistribution
variable {n : ℕ} {G : MetricField 1 n} {U : Set (Space n)}
  {u ψ : Space n → ℝ} {φ : ℝ → ℝ} {B L : ℝ}

def scaled (φ : ℝ → ℝ) (L s : ℝ) := φ (s/L)

theorem Profile.range (h : Profile φ B) (x : ℝ) : φ x ∈ Icc (0:ℝ) 1 := by
  constructor
  · rcases le_total x 2 with hx|hx
    · exact (h.vanishes 2 le_rfl).symm.le.trans (h.decreasing hx)
    · exact (h.vanishes x hx).ge
  · rcases le_total 1 x with hx|hx
    · exact (h.decreasing hx).trans (h.plateau 1 le_rfl).le
    · exact (h.plateau x hx).le

theorem Profile.scaled_deriv (h : Profile φ B) (L : ℝ) :
    deriv (scaled φ L) = fun s => deriv φ (s/L) / L := by
  funext s
  have H := ((h.smooth.differentiable (by simp) (s/L)).hasDerivAt).comp s
    ((hasDerivAt_id' s).div_const L)
  exact H.deriv.trans (by ring)

theorem Profile.scaled_bend (h : Profile φ B) (L s : ℝ) :
    -(B/L^2 * scaled φ L s) ≤ deriv (deriv (scaled φ L)) s := by
  rw [h.scaled_deriv]
  have hd := (contDiff_infty_iff_deriv.mp h.smooth).2.differentiable (by simp)
  have H := (((hd (s/L)).hasDerivAt).comp s ((hasDerivAt_id' s).div_const L)).div_const L
  have eq : deriv (fun x => deriv φ (x/L) / L) s = deriv (deriv φ) (s/L) / L^2 := by
    exact H.deriv.trans (by ring)
  rw [eq]
  convert div_le_div_of_nonneg_right (h.bend (s/L)) (sq_nonneg L) using 1
  unfold scaled
  ring

theorem Profile.scaled_slope (h : Profile φ B) (L s : ℝ) :
    deriv (scaled φ L) s ^ 2 ≤ B/L^2 * scaled φ L s := by
  rw [h.scaled_deriv]
  dsimp only [scaled]
  rw [div_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h.slope _) (sq_nonneg L)

theorem pairing_comp (G : MetricField 1 n) {z : Space n} (hu : DifferentiableAt ℝ u z)
    (ψ : Space n → ℝ) {F : ℝ → ℝ} (hf : DifferentiableAt ℝ F (u z)) :
    SupportDistribution.pairing G (F ∘ u) ψ z =
      deriv F (u z) * SupportDistribution.pairing G u ψ z := by
  have hs : DifferentiableAt ℝ (slice u z.1) z.2 :=
    hu.comp (f := fun y => (z.1,y)) z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).differentiableAt
  have he (i : Fin n) : dx (slice (F ∘ u) z.1) z.2 i =
      deriv F (u z) * dx (slice u z.1) z.2 i := by
    change fderiv ℝ (F ∘ slice u z.1) z.2 (e i) = _
    rw [(hf.hasDerivAt.comp_hasFDerivAt z.2 hs.hasFDerivAt).fderiv]
    rfl
  simp only [SupportDistribution.pairing, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Profile.scaled_smooth (h : Profile φ B) (L : ℝ) : ContDiff ℝ ∞ (scaled φ L) :=
  h.smooth.comp (contDiff_id.div_const L)

theorem gradient_bound (h : Profile φ B) (L : ℝ) (hU : IsOpen U)
    (hu : LocallyLipschitzOn U u)
    (hg : ∀ᵐ z ∂volume.restrict U, SupportDistribution.pairing G u u z ≤ 1) :
    ∀ᵐ z ∂volume.restrict U, SupportDistribution.pairing G (scaled φ L ∘ u)
      (scaled φ L ∘ u) z ≤ B/L^2 * scaled φ L (u z) := by
  filter_upwards [ae_diff hU hu, hg] with z hz hgz
  let F := scaled φ L
  have hf : DifferentiableAt ℝ F (u z) := (h.scaled_smooth L).differentiable (by simp) _
  have hd := hf.hasDerivAt.comp_hasFDerivAt z hz.hasFDerivAt
  have he (i : Fin n) : dx (slice (F ∘ u) z.1) z.2 i =
      deriv F (u z) * dx (slice u z.1) z.2 i := by
    rw [dx_slice hd.differentiableAt, dx_slice hz, hd.fderiv]
    rfl
  have hp : SupportDistribution.pairing G u (F ∘ u) z =
      deriv F (u z) * SupportDistribution.pairing G u u z := by
    simp only [SupportDistribution.pairing, he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [pairing_comp G hz _ hf, hp, ← mul_assoc, ← sq]
  exact (mul_le_of_le_one_right (sq_nonneg _) hgz).trans (h.scaled_slope L _)

def multiplier (F : ℝ → ℝ) (u ψ : Space n → ℝ) (z : Space n) :=
  -deriv F (u z) * ψ z

/-- Distributional chain rule for a decreasing function. All four integrability
obligations are explicit because Lean's total Bochner integral defaults to zero. -/
theorem heat_chain {F : ℝ → ℝ} {b err : Space n → ℝ} {A : Set (Space n)}
    (hU : IsOpen U) (hu : LocallyLipschitzOn U u) (hl : Lower U G u b A)
    (hF : ContDiff ℝ ∞ F) (hm : Antitone F)
    (hψ : test U ψ) (hn : ∀ z ∈ U, 0 ≤ ψ z)
    (hs : tsupport (multiplier F u ψ) ⊆ A)
    (he : ∀ᵐ z ∂volume.restrict U,
      deriv F (u z) * b z - deriv (deriv F) (u z) * SupportDistribution.pairing G u u z ≤ err z)
    (i₁ : IntegrableOn (fun z => -SupportDistribution.pairing G u (multiplier F u ψ) z *
      density G z) U)
    (i₂ : IntegrableOn (fun z => (dt u z - b z) * multiplier F u ψ z * density G z) U)
    (i₃ : IntegrableOn (fun z => SupportDistribution.pairing G (F ∘ u) ψ z * density G z) U)
    (i₄ : IntegrableOn (fun z => (err z - dt (F ∘ u) z) * ψ z * density G z) U) :
    (∫ z in U, SupportDistribution.pairing G (F ∘ u) ψ z * density G z) ≤
      ∫ z in U, (err z - dt (F ∘ u) z) * ψ z * density G z := by
  have hc : ContDiff ℝ 1 (fun s => -deriv F s) :=
    (contDiff_infty_iff_deriv.mp hF).2.neg.of_le (by simp)
  have ht : test U (multiplier F u ψ) := (chain U hU u hu ψ hψ _ hc).1
  have hh := hl _ ht hs (fun z hz => mul_nonneg (neg_nonneg.mpr hm.deriv_nonpos) (hn z hz))
  apply sub_nonpos.mp
  refine le_trans ?_ (sub_nonpos.mpr hh)
  rw [← integral_sub i₃ i₄, ← integral_sub i₁ i₂]
  apply integral_mono_ae (i₃.sub i₄) (i₁.sub i₂)
  filter_upwards [ae_diff hU hu, he, ae_restrict_mem hU.measurableSet,
    pairing_chain G hU hu hψ hc] with z hz herror hzu hp
  have hd := hF.differentiable (by simp) (u z)
  have hdt : dt (F ∘ u) z = deriv F (u z) * dt u z := by
    unfold dt
    rw [(hd.hasDerivAt.comp_hasFDerivAt z hz.hasFDerivAt).fderiv]
    rfl
  unfold multiplier
  simp only [Pi.sub_apply, pairing_comp G hz ψ hd, hdt, hp, deriv.fun_neg]
  have hdens : 0 ≤ density G z := Real.sqrt_nonneg _
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right herror (hn z hzu)) hdens]

theorem Profile.corrected_error (h : Profile φ B) (L x v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    deriv (scaled φ L) x * 0 - deriv (deriv (scaled φ L)) x * v ≤
      B/L^2 * scaled φ L x := by
  have hp := mul_nonneg (div_nonneg h.pos.le (sq_nonneg L)) (h.range (x/L)).1
  change 0 ≤ B/L^2 * scaled φ L x at hp
  linarith [mul_le_mul_of_nonneg_right (h.scaled_bend L x) hv.1,
    mul_le_of_le_one_right hp hv.2]

theorem Profile.unit_error (h : Profile φ B) {E : ℝ} (hE : 0 ≤ E)
    (hL : 1 ≤ L) (x v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    deriv (scaled φ L) x * (-E) - deriv (deriv (scaled φ L)) x * v ≤
      (B + (B+1)*E)/L := by
  have hpos : 0 < L := by linarith
  have hb := h.pos
  have hs : -deriv φ (x/L) ≤ B+1 := by
    nlinarith [h.slope (x/L), mul_le_of_le_one_right hb.le (h.range (x/L)).2,
      sq_nonneg (deriv φ (x/L) + 1)]
  have hd : -deriv (scaled φ L) x ≤ (B+1)/L := by
    rw [h.scaled_deriv, ← neg_div]
    exact div_le_div_of_nonneg_right hs hpos.le
  have hu : B/L^2 * scaled φ L x ≤ B/L :=
    (mul_le_of_le_one_right (by positivity) (h.range (x/L)).2).trans
      (div_le_div_of_nonneg_left hb.le hpos (by nlinarith))
  rw [add_div, mul_div_right_comm]
  linarith [h.corrected_error L x v hv, mul_le_mul_of_nonneg_right hd hE]

theorem multiplier_support (h : Profile φ B) (hL : 0 < L) (hU : IsOpen U)
    (hu : LocallyLipschitzOn U u) (hψ : test U ψ) :
    tsupport (multiplier (scaled φ L) u ψ) ⊆ {z | L ≤ u z} := by
  intro z hz
  have hzU := hψ.2.1 (tsupport_mul_subset_right (f := fun y => -deriv (scaled φ L) (u y))
    (g := ψ) hz)
  change L ≤ u z
  by_contra! hlt
  have hc := hu.continuousOn.continuousAt (hU.mem_nhds hzU)
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  filter_upwards [hc.eventually (gt_mem_nhds hlt)] with y hy
  have he : scaled φ L =ᶠ[𝓝 (u y)] (fun _ => 1) := by
    filter_upwards [gt_mem_nhds hy] with w hw
    exact h.plateau _ (div_le_one_of_le₀ hw.le hL.le)
  simp [multiplier, he.deriv_eq]

/-- The support estimate can use a shorter initial segment off the region
of interest, e.g. min(a,r) throughout the open punctured cylinder W. -/
theorem lower_of_supports {W A : Set (Space n)} {b trace : Space n → ℝ}
    (hw : W ⊆ U) (ha : U ∩ A ⊆ W) (hg : Regular W G)
    (hu : LocallyLipschitzOn U u)
    (hm : AEStronglyMeasurable trace (volume.restrict W))
    (hb : ∀ z ∈ W, ∃ C : ℝ, ∀ᶠ w in 𝓝 z, |trace w| ≤ C)
    (hs : supports W G u trace)
    (he : EqOn trace (fun z => dt u z - b z) (U ∩ A)) :
    Lower U G u b A := by
  intro φ ht hA hn
  have hsub : tsupport φ ⊆ U ∩ A := subset_inter ht.2.1 hA
  have hwφ : test W φ := ⟨ht.1, hsub.trans ha, ht.2.2.mono hw⟩
  have h := SupportDistribution.distribution W G hg u trace (hu.mono hw) hm hb hs φ hwφ
    (fun z hz => hn z (hw hz))
  have hzero (z : Space n) (hz : z ∉ tsupport φ) :
      -SupportDistribution.pairing G u φ z * density G z = 0 := by
    have hd := HasFDerivAt.of_notMem_tsupport ℝ hz
    have he' (j : Fin n) : dx (slice φ z.1) z.2 j = 0 := by
      rw [dx_slice hd.differentiableAt, hd.fderiv]
      rfl
    simp [SupportDistribution.pairing, he']
  have hr (z : Space n) (hz : z ∉ tsupport φ) : φ z = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => hzero z (mt (@hwφ.2.1 z) hz)),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by simp [hr z (mt (@hwφ.2.1 z) hz)])] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => hzero z (mt (@ht.2.1 z) hz)),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by simp [hr z (mt (@ht.2.1 z) hz)])]
  apply h.trans_eq
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · rw [he (hsub hz)]
  · simp [hr z hz]

section Integrals
variable {K : Set (Space n)}

private abbrev BoundedOnSet (K : Set (Space n)) (f : Space n → ℝ) :=
  MemLp f ⊤ (volume.restrict K)

private theorem continuous_bound (hk : IsCompact K) {f : Space n → ℝ} (hf : ContinuousOn f K) :
    BoundedOnSet K f := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf
  exact memLp_top_of_bound (hf.aestronglyMeasurable hk.measurableSet) C
    ((ae_restrict_mem hk.measurableSet).mono hC)

theorem local_derivative_bound (hU : IsOpen U) (hu : LocallyLipschitzOn U u)
    (v : Space n) (z : Space n) (hz : z ∈ U) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ‖fderiv ℝ u w v‖ ≤ C := by
  obtain ⟨C,W,hw,hl⟩ := hu hz
  rw [hU.nhdsWithin_eq hz] at hw
  refine ⟨C * ‖v‖, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hw] with w hw'
  exact ((fderiv ℝ u w).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzOn ℝ hw' hl) (norm_nonneg _))

private theorem derivative_bound (hU : IsOpen U) (hu : LocallyLipschitzOn U u)
    (hk : IsCompact K) (hku : K ⊆ U) (v : Space n) :
    BoundedOnSet K (fun z => fderiv ℝ u z v) := by
  obtain ⟨_,_,B,hB⟩ := compact_uniform hk
    (P := fun z _ C => ‖fderiv ℝ u z v‖ ≤ C)
    (fun _ _ _ _ _ _ _ h h' => h'.trans h) (by
      intro z hz
      obtain ⟨C,hC⟩ := local_derivative_bound hU hu v z (hku hz)
      exact ⟨_,hC,1,one_pos,C,fun _ h => h⟩)
  exact memLp_top_of_bound (measurable_fderiv_apply_const ℝ u v).aestronglyMeasurable B
    ((ae_restrict_mem hk.measurableSet).mono hB)

private theorem dx_bound (hU : IsOpen U) (hu : LocallyLipschitzOn U u)
    (hk : IsCompact K) (hku : K ⊆ U) (i : Fin n) :
    BoundedOnSet K (fun z => dx (slice u z.1) z.2 i) := by
  apply (derivative_bound hU hu hk hku (0,e i)).ae_eq
  filter_upwards [ae_mono (Measure.restrict_mono hku le_rfl) (ae_diff hU hu)] with z hz
  exact (dx_slice hz i).symm

theorem inverse_continuous (hg : Regular U G) (i j : Fin n) :
    ContinuousOn (fun z => (G z)⁻¹ i j) U := by
  intro z hz
  have hi : ContinuousAt (fun w => (G w)⁻¹) z := by
    apply (continuousAt_matrix_inv (G z) _).comp (metric_cont hg hz)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hg.2.1 z hz).det_pos.ne'
  exact (continuousAt_pi.mp (continuousAt_pi.mp hi i) j).continuousWithinAt

private theorem pairing_bound (hg : Regular U G) (hu : LocallyLipschitzOn U u)
    (hp : LocallyLipschitzOn U ψ) (hk : IsCompact K) (hku : K ⊆ U) :
    BoundedOnSet K (SupportDistribution.pairing G u ψ) := by
  unfold BoundedOnSet SupportDistribution.pairing
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
  have hi := continuous_bound hk ((inverse_continuous hg i j).mono hku)
  have h : BoundedOnSet K (fun z => (G z)⁻¹ i j * dx (slice u z.1) z.2 i) :=
    hi.fun_mul (dx_bound hg.1 hu hk hku i)
  exact h.fun_mul (dx_bound hg.1 hp hk hku j)

private theorem test_integrable {f : Space n → ℝ} (hp : test U ψ)
    (hf : BoundedOnSet (tsupport ψ) f) (hz : ∀ z ∉ tsupport ψ, f z = 0) :
    IntegrableOn f U := by
  have hk : IsCompact (tsupport ψ) := hp.1
  have : IsFiniteMeasure (volume.restrict (tsupport ψ)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have hs : Function.support f ⊆ tsupport ψ := fun z h => by
    by_contra hn
    exact h (hz z hn)
  exact ((integrableOn_iff_integrable_of_support_subset hs).mp
    (hf.integrable (by simp))).integrableOn

theorem pairing_integrable (hg : Regular U G) (hu : LocallyLipschitzOn U u)
    (hp : test U ψ) :
    IntegrableOn (fun z => SupportDistribution.pairing G u ψ z * density G z) U := by
  apply test_integrable hp
  · exact (pairing_bound hg hu hp.2.2 hp.1 hp.2.1).fun_mul
      (continuous_bound hp.1 (density_cont hg hp.2.1))
  intro z hz
  have hd := HasFDerivAt.of_notMem_tsupport ℝ hz
  have he (j : Fin n) : dx (slice ψ z.1) z.2 j = 0 := by
    rw [dx_slice hd.differentiableAt, hd.fderiv]
    rfl
  simp [SupportDistribution.pairing, he]

theorem time_integrable (hg : Regular U G) (hu : LocallyLipschitzOn U u)
    (hp : test U ψ) {b : Space n → ℝ} (hb : ContinuousOn b U) :
    IntegrableOn (fun z => (dt u z - b z) * ψ z * density G z) U := by
  apply test_integrable hp
  · have hd : BoundedOnSet (tsupport ψ) (dt u - b) :=
      (derivative_bound hg.1 hu hp.1 hp.2.1 (e 0,0)).sub
        (continuous_bound hp.1 (hb.mono hp.2.1))
    have hw : BoundedOnSet (tsupport ψ) ((dt u - b) * ψ) :=
      hd.mul (continuous_bound hp.1 (hp.2.2.continuousOn.mono hp.2.1))
    exact hw.fun_mul (continuous_bound hp.1 (density_cont hg hp.2.1))
  intro z hz
  have he : ψ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
  simp [he]

end Integrals

theorem pairing_nonneg (hg : Regular U G) (u : Space n → ℝ) {z : Space n} (hz : z ∈ U) :
    0 ≤ SupportDistribution.pairing G u u z := by
  let v := dx (slice u z.1) z.2
  have h := (hg.2.1 z hz).inv.posSemidef.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum] at h
  convert h using 1
  unfold SupportDistribution.pairing
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold v
  ring

/-- Cutoff transfer on an open cylinder. The comparison only needs to hold
where the argument reaches the start of the transition. -/
theorem cut_of_lower {b err : Space n → ℝ} {A : Set (Space n)}
    (hg : Regular U G) (hu : LocallyLipschitzOn U u)
    (hv : ∀ᵐ z ∂volume.restrict U, SupportDistribution.pairing G u u z ≤ 1)
    (hl : Lower U G u b A) (hb : ContinuousOn b U)
    (h : Profile φ B) (hL : 0 < L) (ha : ∀ z ∈ U, L ≤ u z → z ∈ A)
    (hc : ContinuousOn err U)
    (he : ∀ z ∈ U, ∀ v ∈ Icc (0:ℝ) 1,
      deriv (scaled φ L) (u z) * b z - deriv (deriv (scaled φ L)) (u z) * v ≤ err z) :
    Cut U G (scaled φ L ∘ u) err (B/L^2) := by
  let F := scaled φ L
  have hf : ContDiff ℝ ∞ F := h.scaled_smooth L
  have hm : Antitone F := fun _ _ hab =>
    h.decreasing (div_le_div_of_nonneg_right hab hL.le)
  have hloc : LocallyLipschitzOn U (F ∘ u) :=
    locallyLipschitzOn_iff_restrict.mpr
      (((hf.of_le (by simp) : ContDiff ℝ 1 F).locallyLipschitz).comp hu.restrict)
  refine ⟨hloc, gradient_bound h L hg.1 hu hv, ?_⟩
  intro ψ hp hn
  have hd : ContDiff ℝ 1 (fun s => -deriv F s) :=
    (contDiff_infty_iff_deriv.mp hf).2.neg.of_le (by simp)
  have ht : test U (multiplier F u ψ) := (chain U hg.1 u hu ψ hp _ hd).1
  apply heat_chain hg.1 hu hl hf hm hp hn
  · exact fun z hz => ha z (ht.2.1 hz) (multiplier_support h hL hg.1 hu hp hz)
  · filter_upwards [ae_restrict_mem hg.1.measurableSet, hv] with z hz hvz
    exact he z hz _ ⟨pairing_nonneg hg u hz, hvz⟩
  · simp only [neg_mul]
    exact (pairing_integrable hg hu ht).neg
  · exact time_integrable hg hu ht hb
  · exact pairing_integrable hg hloc hp
  · convert (time_integrable hg hloc hp hc).neg using 1
    funext z
    simp only [Pi.neg_apply, ← neg_mul, neg_sub]

theorem unit_cut {E : ℝ} (hE : 0 ≤ E) (hg : Regular U G)
    (hu : LocallyLipschitzOn U u)
    (hv : ∀ᵐ z ∂volume.restrict U, SupportDistribution.pairing G u u z ≤ 1)
    (hl : Lower U G u (fun _ => -E) {z | 1 ≤ u z})
    (h : Profile φ B) (hL : 1 ≤ L) :
    Cut U G (fun z => φ (u z / L)) (fun _ => (B+(B+1)*E)/L) (B/L^2) :=
  cut_of_lower hg hu hv hl continuousOn_const h (zero_lt_one.trans_le hL)
    (fun _ _ hz => hL.trans hz) continuousOn_const
    (fun _ _ => h.unit_error hE hL _)

theorem corrected_cut {A : Set (Space n)} (hg : Regular U G)
    (hu : LocallyLipschitzOn U u)
    (hv : ∀ᵐ z ∂volume.restrict U, SupportDistribution.pairing G u u z ≤ 1)
    (hl : Lower U G u (fun _ => 0) A)
    (h : Profile φ B) (hL : 0 < L) (ha : ∀ z ∈ U, L ≤ u z → z ∈ A) :
    Cut U G (fun z => φ (u z / L)) (fun z => B/L^2 * φ (u z / L)) (B/L^2) :=
  cut_of_lower hg hu hv hl continuousOn_const h hL ha
    (continuousOn_const.mul ((h.scaled_smooth L).continuous.comp_continuousOn hu.continuousOn))
    (fun _ _ => h.corrected_error L _)

def timeMap (n : ℕ) : Space n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (V 1) (V n))

theorem shift_local {H : ℝ} (C : ℝ) (ht : ∀ z ∈ U, time z < H) :
    LocallyLipschitzOn U (fun z => shift H C (time z)) := by
  intro z hz
  have hc : ContDiffAt ℝ 1 (fun y : Space n => shift H C (time y)) z :=
    contDiffAt_const.mul (contDiffAt_const.sub
      ((contDiffAt_const.sub (timeMap n).contDiff.contDiffAt).sqrt (sub_pos.mpr (ht z hz)).ne'))
  obtain ⟨K,W,hw,hl⟩ := hc.exists_lipschitzOnWith
  exact ⟨K,W,mem_nhdsWithin_of_mem_nhds hw,hl⟩

theorem shifted_dt {z : Space n} {H : ℝ} (C : ℝ) (ht : time z < H)
    (hu : DifferentiableAt ℝ u z) :
    dt (fun y => u y + shift H C (time y)) z = dt u z + C / Real.sqrt (H-time z) := by
  have hs := (shift_deriv C ht).comp_hasFDerivAt z (timeMap n).hasFDerivAt
  have hd := hu.hasFDerivAt.add hs
  unfold dt
  change fderiv ℝ (u + shift H C ∘ time) z _ = _
  rw [hd.fderiv]
  simp [timeMap, e]

theorem shifted_dx (H C : ℝ) (u : Space n → ℝ) (z : Space n) (i : Fin n) :
    dx (slice (fun y => u y + shift H C (time y)) z.1) z.2 i =
      dx (slice u z.1) z.2 i := by
  unfold dx
  change fderiv ℝ (fun x => slice u z.1 x + shift H C (z.1 0)) z.2 _ = _
  rw [fderiv_add_const]

theorem shifted_lower {H C : ℝ} {A : Set (Space n)}
    (hU : IsOpen U) (hu : LocallyLipschitzOn U u) (ht : ∀ z ∈ U, time z < H)
    (hl : Lower U G u (fun z => -C / Real.sqrt (H-time z)) A) :
    Lower U G (fun z => u z + shift H C (time z)) (fun _ => 0) A := by
  intro ψ hp ha hn
  simp only [SupportDistribution.pairing, shifted_dx]
  apply (hl ψ hp ha hn).trans_eq
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_diff hU hu, ae_restrict_mem hU.measurableSet] with z hz hzu
  rw [shifted_dt C (ht z hzu) hz, neg_div, sub_neg_eq_add, sub_zero]

theorem typeI_cut {H C : ℝ} (hc : 0 ≤ C) (hg : Regular U G)
    (ht : ∀ z ∈ U, time z ∈ Ico 0 H)
    (hu : LocallyLipschitzOn U u)
    (hv : ∀ᵐ z ∂volume.restrict U, SupportDistribution.pairing G u u z ≤ 1)
    (hl : Lower U G u (fun z => -C / Real.sqrt (H-time z))
      {z | Real.sqrt (H-time z) ≤ u z}) :
    let D := fun z => u z + shift H C (time z)
    Lower U G D (fun _ => 0) {z | Real.sqrt (H-time z) ≤ u z} ∧
    ∀ φ B, Profile φ B → ∀ L : ℝ, 0 < L → Real.sqrt H ≤ L - 2*C*Real.sqrt H →
      let h := fun z => φ (D z / L)
      Cut U G h (fun z => B/L^2 * h z) (B/L^2) := by
  intro D
  have ht' : ∀ z ∈ U, time z < H := fun z hz => (ht z hz).2
  have hd := shifted_lower hg.1 hu ht' hl
  refine ⟨hd, ?_⟩
  intro φ B h L hL hsmall
  have hdloc : LocallyLipschitzOn U D := hu.add (shift_local C ht')
  have hdv : ∀ᵐ z ∂volume.restrict U, SupportDistribution.pairing G D D z ≤ 1 := by
    simpa only [D, SupportDistribution.pairing, shifted_dx] using hv
  exact corrected_cut hg hdloc hdv hd h hL
    (fun z hz htrans => transition (ht z hz) hc hsmall htrans)

theorem locally_bounded_memLp {f : Space n → ℝ} 
    (hm : AEStronglyMeasurable f (volume.restrict U))
    (hb : ∀ z ∈ U, ∃ C : ℝ, ∀ᶠ y in 𝓝 z, |f y| ≤ C)
    {K : Set (Space n)} (hk : IsCompact K) (hku : K ⊆ U) :
    MemLp f ⊤ (volume.restrict K) := by
  obtain ⟨_,_,B,hB⟩ := compact_uniform hk
    (P := fun z _ C => |f z| ≤ C)
    (fun _ _ _ _ _ _ _ h h' => h'.trans h) (by
      intro z hz
      obtain ⟨C,hC⟩ := hb z (hku hz)
      exact ⟨_,hC,1,one_pos,C,fun _ h => h⟩)
  apply memLp_top_of_bound (hm.mono_measure (Measure.restrict_mono hku le_rfl)) B
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  exact (Real.norm_eq_abs _).le.trans (hB z hz)

theorem lower_weaken {b b' : Space n → ℝ} {A : Set (Space n)}
    (hg : Regular U G) (hu : LocallyLipschitzOn U u)
    (hl : Lower U G u b A)
    (hm : AEStronglyMeasurable b (volume.restrict U))
    (hb : ∀ z ∈ U, ∃ C : ℝ, ∀ᶠ y in 𝓝 z, |b y| ≤ C)
    (hc : ContinuousOn b' U) (hle : ∀ z ∈ U, b' z ≤ b z) :
    Lower U G u b' A := by
  intro ψ hp ha hn
  apply (hl ψ hp ha hn).trans
  have hi : IntegrableOn (fun z => (dt u z - b z) * ψ z * density G z) U := by
    apply test_integrable hp
    · have hd : BoundedOnSet (tsupport ψ) (dt u - b) :=
        (derivative_bound hg.1 hu hp.1 hp.2.1 (e 0,0)).sub
          (locally_bounded_memLp hm hb hp.1 hp.2.1)
      have hw : BoundedOnSet (tsupport ψ) ((dt u - b) * ψ) :=
        hd.mul (continuous_bound hp.1 (hp.2.2.continuousOn.mono hp.2.1))
      exact hw.fun_mul (continuous_bound hp.1 (density_cont hg hp.2.1))
    intro z hz
    have he : ψ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
    simp [he]
  apply integral_mono_ae hi (time_integrable hg hu hp hc)
  filter_upwards [ae_restrict_mem hg.1.measurableSet] with z hz
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (hle z hz) _) (hn z hz)) (Real.sqrt_nonneg _)

/-- Analytic data needed to pass a pointwise trace majorant through the
support theorem. -/
structure LocalBound (U : Set (Space n)) (f : Space n → ℝ) : Prop where
  meas : AEStronglyMeasurable f (volume.restrict U)
  bound : ∀ z ∈ U, ∃ C : ℝ, ∀ᶠ y in 𝓝 z, |f y| ≤ C

namespace LocalBound
variable {f k : Space n → ℝ}

theorem mono (hf : LocalBound U f) {W : Set (Space n)} (hs : W ⊆ U) : LocalBound W f :=
  ⟨hf.meas.mono_measure (Measure.restrict_mono hs le_rfl), fun z hz => hf.bound z (hs hz)⟩

theorem of_continuous (hU : IsOpen U) (hf : ContinuousOn f U) : LocalBound U f := by
  refine ⟨hf.aestronglyMeasurable hU.measurableSet, ?_⟩
  intro z hz
  exact ⟨|f z| + 1, ((hf.continuousAt (hU.mem_nhds hz)).abs.eventually
    (gt_mem_nhds (lt_add_one |f z|))).mono fun _ h => h.le⟩

theorem sub (hf : LocalBound U f) (hk : LocalBound U k) :
    LocalBound U (fun z => f z - k z) := by
  refine ⟨hf.meas.sub hk.meas, ?_⟩
  intro z hz
  obtain ⟨A,hA⟩ := hf.bound z hz
  obtain ⟨B,hB⟩ := hk.bound z hz
  refine ⟨A+B, ?_⟩
  filter_upwards [hA,hB] with y hy hy'
  exact (abs_sub _ _).trans (add_le_add hy hy')

theorem mul (hf : LocalBound U f) (hk : LocalBound U k) :
    LocalBound U (fun z => f z * k z) := by
  refine ⟨hf.meas.mul hk.meas, ?_⟩
  intro z hz
  obtain ⟨A,hA⟩ := hf.bound z hz
  obtain ⟨B,hB⟩ := hk.bound z hz
  refine ⟨A*B, ?_⟩
  filter_upwards [hA,hB] with y hy hy'
  rw [abs_mul]
  exact mul_le_mul hy hy' (abs_nonneg _) ((abs_nonneg _).trans hy)

theorem error (hU : IsOpen U) (hk : LocalBound U k) (c : ℝ)
    (hf : ContinuousOn f U) (hp : ∀ z ∈ U, 0 < f z) :
    LocalBound U (fun z => -c * (1 / f z + f z * k z)) := by
  have hn := (of_continuous hU hf.neg).mul hk
  have hi := of_continuous hU ((continuousOn_const (c := (1:ℝ))).div hf (fun z hz => (hp z hz).ne'))
  simpa only [Pi.div_apply, Pi.neg_apply, neg_mul, sub_neg_eq_add] using
    (of_continuous hU (continuousOn_const (c := -c))).mul (hi.sub hn)

theorem time_derivative (hU : IsOpen U) (hu : LocallyLipschitzOn U u) :
    LocalBound U (dt u) := by
  refine ⟨(measurable_fderiv_apply_const ℝ u (e 0,0)).aestronglyMeasurable, ?_⟩
  simpa only [Real.norm_eq_abs, dt] using local_derivative_bound hU hu (e 0,0)

end LocalBound

theorem distance_lower {a k : Space n → ℝ} (c : ℝ) (hg : Regular U G)
    (hu : LocallyLipschitzOn U u) (hk : LocalBound U k)
    (ha : ContinuousOn a U) (hpos : ∀ z ∈ U, 0 < a z)
    (hs : supports (U ∩ {z | 0 < u z}) G u (fun z =>
      dt u z - -c * (1 / min (a z) (u z) + min (a z) (u z) * k z))) :
    Lower U G u (fun z => -c * (1 / a z + a z * k z)) {z | a z ≤ u z} := by
  let W := U ∩ {z | 0 < u z}
  have hw : W ⊆ U := inter_subset_left
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (hg.1.mem_nhds hz.1)
      ((hu.continuousOn.continuousAt (hg.1.mem_nhds hz.1)) (lt_mem_nhds hz.2))
  have hgw : Regular W G :=
    ⟨ho, fun z hz => hg.2.1 z hz.1, fun i j => (hg.2.2 i j).mono hw⟩
  have hb := (LocalBound.time_derivative ho (hu.mono hw)).sub
    (LocalBound.error ho (hk.mono hw) c ((ha.inf hu.continuousOn).mono hw)
      (fun z hz => lt_min (hpos z hz.1) hz.2))
  refine lower_of_supports hw (fun z hz => ⟨hz.1,(hpos z hz.1).trans_le hz.2⟩) hgw hu
    hb.meas hb.bound hs ?_
  intro z hz
  simp only [min_eq_left (show a z ≤ u z from hz.2)]

open scoped _root_.Manifold
open Geometry RicciFlow TensorCalculus
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {I : Set ℝ}

open Support.Spatial (chart_open)

theorem coord_positive (g : RiemannianMetric M) (p x : M)
    (hx : x ∈ (Sobolev.chart p).source) :
    (Matrix.of fun i j => g.g x (coordField p i x) (coordField p j x)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose_apply, g.symm x (coordField p j x) (coordField p i x)]
  intro v hv
  have hn : (∑ i, v i • coordField p i x) ≠ 0 := by
    intro he
    apply hv
    funext i
    have hh := congrArg (coframe p i x) he
    simpa [map_sum, map_smul, coframe_basis hx] using hh
  have h := g.positive x _ hn
  simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
    g.symm, mul_comm, mul_left_comm, mul_assoc] using h

theorem regular (hb : M.model.boundary M = ∅) (hf : IsFlow g I) (p : M) :
    Regular (region I p) (matrix g p) := by
  refine ⟨(isOpen_interior.preimage (timeMap M.dim).continuous).inter
    ((chart_open hb p).preimage continuous_snd), ?_, ?_⟩
  · intro z hz
    exact coord_positive (g (time z)) p _ ((Sobolev.chart p).map_target hz.2)
  intro i j
  have hs := hf.1 _ (isOpen_extChartAt_source p) _ _
    (Transport.Native.extend_smooth p (basis p i)) (Transport.Native.extend_smooth p (basis p j))
  have ht : ContMDiffOn 𝓘(ℝ, Space M.dim) 𝓘(ℝ, ℝ) ∞ time (region I p) :=
    (timeMap M.dim).contMDiff.contMDiffOn
  have hx : ContMDiffOn 𝓘(ℝ, Space M.dim) M.model ∞
      (fun z => (Sobolev.chart p).symm z.2) (region I p) :=
    (contMDiffOn_extChartAt_symm p).comp (contMDiffOn_iff_contDiffOn.mpr contDiff_snd.contDiffOn) (fun _ hz => hz.2)
  exact contMDiffOn_iff_contDiffOn.mp (hs.comp (ht.prodMk hx)
    (fun _ hz => ⟨interior_subset hz.1,(Sobolev.chart p).map_target hz.2⟩))

open private Var Var.mk curv from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciTimeDerivative

theorem rm_continuous (hi : Convex ℝ I) (hf : IsFlow g I) {t : ℝ} (ht : t ∈ interior I)
    (x : M) (u v w z : Tangent M x) :
    ContinuousAt (fun s => rm (g s) x u v w z) t := by
  let h : ConnectionTimeDerivative.Form M := fun y a b => -2 * ricci (g t) y a b
  have ht' := interior_subset ht
  have hn := hi.nontrivial_iff_nonempty_interior.mpr ⟨t,ht⟩
  have H : Var g I t h := Var.mk hi hf.1 ht' hn (hf.2 t ht')
  let A := fun s => curvature (g s) (extend x u) (extend x v) (extend x w) x
  have hh (a : Tangent M x) : ContinuousAt (fun s => (g t).g x (A s) a) t := by
    simp_rw [(g t).symm x (A _) a]
    exact ((curv H x u v w a).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)).continuousAt
  have ha (i : Fin M.dim) : ContinuousAt (fun s => (basis x).coord i (A s)) t := by
    simp_rw [coord_inverse (g t)]
    apply tendsto_finsetSum
    intro j _
    exact continuousAt_const.mul (hh _)
  have he (s : ℝ) : rm (g s) x u v w z =
      ∑ i, (basis x).coord i (A s) * (g s).g x (basis x i) z := by
    change (g s).g x (A s) z = _
    conv_lhs => rw [← (basis x).sum_repr (A s)]
    simp only [map_smul, smul_eq_mul, map_sum, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply]
  simp_rw [he]
  apply tendsto_finsetSum
  intro i _
  exact (ha i).mul (((hf.2 t ht' x (basis x i) z).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)).continuousAt)

theorem trace_continuous (hf : IsFlow g I) {t : ℝ} (ht : t ∈ interior I)
    (x : M) (A : ℝ → Tangent M x → Tangent M x → ℝ)
    (ha : ∀ v w, ContinuousAt (fun s => A s v w) t) :
    ContinuousAt (fun s => traceMetric (g s) x (A s)) t := by
  let h : ConnectionTimeDerivative.Form M := fun y a b => -2 * ricci (g t) y a b
  unfold traceMetric
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  have hd := MetricVariation.inverse M g I t h (hf.2 t (interior_subset ht)) x (basis x) i j
  exact (hd.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).continuousAt.mul (ha _ _)

theorem rmNorm_continuous (hi : Convex ℝ I) (hf : IsFlow g I) {t : ℝ} (ht : t ∈ interior I)
    (x : M) : ContinuousAt (fun s => rmNorm (g s) x) t := by
  unfold rmNorm
  apply ContinuousAt.sqrt
  refine trace_continuous hf ht x _ fun a a' => ?_
  refine trace_continuous hf ht x _ fun b b' => ?_
  refine trace_continuous hf ht x _ fun c c' => ?_
  refine trace_continuous hf ht x _ fun d d' => ?_
  exact (rm_continuous hi hf ht x a b c d).mul (rm_continuous hi hf ht x a' b' c' d')

def StripBound (g : ℝ → RiemannianMetric M) (I : Set ℝ) :=
  ∀ J ⊆ I, IsCompact J → ∃ K : ℝ, ∀ t ∈ J, ∀ x, rmNorm (g t) x ≤ K

theorem sup_local [Nonempty M] (hi : Convex ℝ I) (hf : IsFlow g I)
    (hk : StripBound g I) (ho : IsOpen U) (ht : ∀ z ∈ U, time z ∈ interior I) :
    LocalBound U (fun z => supRm g (time z)) := by
  have hb (t : ℝ) (ht : t ∈ I) : BddAbove (range (rmNorm (g t))) := by
    obtain ⟨K,hK⟩ := hk {t} (singleton_subset_iff.mpr ht) isCompact_singleton
    exact ⟨K,forall_mem_range.mpr (hK t (mem_singleton t))⟩
  have hl : LowerSemicontinuousOn (fun z => supRm g (time z)) U := by
    apply lowerSemicontinuousOn_ciSup (f := fun x z => rmNorm (g (time z)) x)
      (fun z hz => hb _ (interior_subset (ht z hz)))
    intro x
    exact ContinuousOn.lowerSemicontinuousOn fun z hz =>
      ((rmNorm_continuous hi hf (ht z hz) x).comp (timeMap n).continuous.continuousAt).continuousWithinAt
  constructor
  · exact (aemeasurable_restrict_of_measurable_subtype ho.measurableSet
      (lowerSemicontinuous_restrict_iff.mpr hl).measurable).aestronglyMeasurable
  intro z hz
  obtain ⟨J,hJ,hji,hc⟩ := local_compact_nhds (mem_interior_iff_mem_nhds.mp (ht z hz))
  obtain ⟨K,hK⟩ := hk J hji hc
  refine ⟨K, ?_⟩
  filter_upwards [(timeMap n).continuous.continuousAt hJ] with w hw
  have hp : 0 ≤ supRm g (time w) := by
    let x := Classical.arbitrary M.carrier
    exact le_trans (Real.sqrt_nonneg _) (le_ciSup (hb _ (hji hw)) x)
  rw [abs_of_nonneg hp]
  exact ciSup_le (hK _ hw)

open Matrix

theorem dual_norm_le_one {z : Space n} (hg : (G z).PosDef) (u : Space n → ℝ)
    (hd : ∀ v : V n, fderiv ℝ (slice u z.1) z.2 v ≤ speed G z v) :
    SupportDistribution.pairing G u u z ≤ 1 := by
  let w := dx (slice u z.1) z.2
  let v := (G z)⁻¹ *ᵥ w
  have he : G z *ᵥ v = w := by
    unfold v
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'), one_mulVec]
  have hp : SupportDistribution.pairing G u u z = v ⬝ᵥ w := by
    unfold SupportDistribution.pairing v
    simp only [dotProduct, mulVec, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold w
    ring
  have h := hd v
  rw [expand_derivative, speed_eq, he] at h
  change v ⬝ᵥ w ≤ Real.sqrt (v ⬝ᵥ w) at h
  rw [hp]
  by_contra! hgt
  nlinarith [Real.sq_sqrt (show 0 ≤ v ⬝ᵥ w by linarith)]

def SegmentEstimate (U : Set (Space n)) (G : MetricField 1 n) (u : Space n → ℝ) :=
  ∀ z ∈ U, ∀ v : V n, ∀ᶠ h : ℝ in 𝓝[>] 0,
    u (z.1,z.2 + h • v) - u z ≤ ∫ s in (0:ℝ)..h, speed G (z.1,z.2 + s • v) v

theorem gradient_of_segments (hg : Regular U G) (hu : LocallyLipschitzOn U u)
    (hs : SegmentEstimate U G u) :
    ∀ᵐ z ∂volume.restrict U, SupportDistribution.pairing G u u z ≤ 1 := by
  filter_upwards [ae_diff hg.1 hu, ae_restrict_mem hg.1.measurableSet] with z hd hz
  apply dual_norm_le_one (hg.2.1 z hz)
  intro v
  let γ := fun s : ℝ => z.2 + s • v
  let F := fun s : ℝ => speed G (z.1,γ s) v
  have h0 : γ 0 = z.2 := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z.2
  have hcont : Continuous (fun s : ℝ => ((z.1,γ s),v)) := by unfold γ; fun_prop
  have hmem : ∀ᶠ s : ℝ in 𝓝 0, (z.1,γ s) ∈ U :=
    (continuous_const.prodMk (show Continuous γ by unfold γ; fun_prop)).continuousAt
      (hg.1.mem_nhds (by simpa only [h0] using hz))
  have hc : ∀ᶠ s in 𝓝 0, ContinuousAt F s :=
    hmem.mono fun s h => (speed_joint hg (y := ((z.1,γ s),v)) h).comp (f := fun s => ((z.1,γ s),v)) hcont.continuousAt
  have hfi : HasDerivAt (fun h => ∫ s in (0:ℝ)..h, F s) (speed G z v) 0 := by
    obtain ⟨W,hW,ho,hzW⟩ := mem_nhds_iff.mp hc
    have h := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := 0)
      (f := F) (by simp) (ContinuousAt.stronglyMeasurableAtFilter ho
        (fun _ hw => hW hw) _ hzW) hc.self_of_nhds
    simpa only [F,h0] using h
  have hu' : DifferentiableAt ℝ (slice u z.1) z.2 :=
    hd.comp (f := fun y => (z.1,y)) z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).differentiableAt
  have hf : HasDerivAt (slice u z.1 ∘ γ) (fderiv ℝ (slice u z.1) z.2 v) 0 := by
    have h : DifferentiableAt ℝ (slice u z.1) (γ 0) := h0.symm ▸ hu'
    simpa only [h0] using h.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
    (hasDerivAt_iff_tendsto_slope_left_right.mp hfi).2
  filter_upwards [hs z hz v, self_mem_nhdsWithin] with h hh hpos
  simp only [slope_def_field, Function.comp_apply, h0, intervalIntegral.integral_same, sub_zero]
  exact div_le_div_of_nonneg_right hh (le_of_lt hpos)

section Paths
open P202.CurveData P202.DistanceData P202.Geometry.PiecewiseCurves
open SmoothManifolds.AtlasData SmoothManifolds.MapData
open P202.Geometry.LengthDistance (pathLengths_bddBelow)

theorem length_in_presentation {S : SmoothManifold M.dim .euclidean M}
    (m : P202.MetricData.RiemannianMetric S) (g : RiemannianMetric M)
    (e : ∀ p, SmoothManifolds.TangentData.TangentSpace S p ≃ₗ[ℝ]
      SmoothManifolds.TangentData.TangentSpace M.presentation p)
    (hi : IsSmoothMap S M.presentation id)
    (he : ∀ p, SmoothManifolds.DifferentialData.IsDifferential S M.presentation id p
      (e p).toLinearMap)
    (hm : ∀ p v w, P202.MetricData.pairing m p v w =
      g.g p ((Atlas.tangentEquiv M p).symm (e p v)) ((Atlas.tangentEquiv M p).symm (e p w)))
    {a b : ℝ} (γ : PiecewiseC1Curve S a b) :
    P202.CurveData.length m γ = P202.CurveData.length (Transport.metric g) (postcompose id hi γ) := by
  unfold P202.CurveData.length
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(P202.CurveData.breakpoints γ).finite_toSet.countable.ae_notMem volume] with t ht ht'
  rw [uIoc_of_le γ.ordered] at ht'
  have hv := velocity_postcompose id hi γ (t := t) (Ioc_subset_Icc_self ht') ht
    (e (γ t)).toLinearMap (he (γ t))
  unfold P202.CurveData.speed P202.MetricData.tangentNorm
  rw [hv, hm]
  rfl

theorem CompleteDistance.native {g : RiemannianMetric M} {d : M → M → ℝ}
    (hd : CompleteDistance g d) (x y : M) :
    d x y = sInf (pathLengths (Transport.metric g) x y) := by
  obtain ⟨S,m,e,hj,hi,he,hm,_,rfl⟩ := hd
  have hl := @length_in_presentation M S m g e hi he hm
  unfold P202.CompleteExponentialData.lengthDistance
  apply congrArg sInf
  ext L
  constructor
  · rintro ⟨a,b,γ,hx,hy,rfl⟩
    exact ⟨a,b,postcompose id hi γ,hx,hy,hl γ⟩
  · rintro ⟨a,b,γ,hx,hy,rfl⟩
    exact ⟨a,b,postcompose id hj γ,hx,hy,(hl (postcompose id hj γ)).symm⟩

theorem CompleteDistance.triangle {g : RiemannianMetric M} {d : M → M → ℝ}
    (hd : CompleteDistance g d) (x y z : M) :
    d x z ≤ d x y + d y z := by
  obtain ⟨S,m,e,_,_,_,_,⟨ρ,_,hρ,_⟩,rfl⟩ := hd
  unfold P202.CompleteExponentialData.lengthDistance
  rw [← hρ, ← hρ, ← hρ]
  exact @dist_triangle M ρ.toPseudoMetricSpace x y z

theorem CompleteDistance.segment {g : RiemannianMetric M} {d : M → M → ℝ}
    (hd : CompleteDistance g d) (q : M) {a b : ℝ} (γ : PiecewiseC1Curve M.presentation a b) :
    d q (γ b) - d q (γ a) ≤ P202.CurveData.length (Transport.metric g) γ := by
  have h := hd.triangle q (γ a) (γ b)
  rw [hd.native (γ a) (γ b)] at h
  exact (sub_le_iff_le_add'.mpr h).trans
    (csInf_le (pathLengths_bddBelow _ _ _) ⟨a,b,γ,rfl,rfl,rfl⟩)

open Support.AtlasComparison

private theorem coordinate_velocity (p : M) {γ : ℝ → M} {t : ℝ}
    (hx : γ t ∈ (Sobolev.chart p).source)
    (hv : P202.CurveData.HasVelocityAt M.presentation γ t (P202.CurveData.velocity M.presentation γ t))
    {v : Model M} (hd : HasDerivAt (fun s => Sobolev.chart p (γ s)) v t) :
    (Atlas.tangentEquiv M (γ t)).symm (P202.CurveData.velocity M.presentation γ t) =
      ∑ i, v i • coordField p i (γ t) := by
  have hx' : γ t ∈ (Atlas.chart M p).source := by simpa [Sobolev.chart, Atlas.chart] using hx
  have h := hasVelocityAt_coordinates hv (Atlas.chart M p) (Transport.index p).property hx'
  have hd' : HasDerivAt (fun s => (Atlas.chart M p (γ s)).val) v t := by
    simpa only [Sobolev.chart, extValue] using hd
  let w := (Atlas.tangentEquiv M (γ t)).symm (P202.CurveData.velocity M.presentation γ t)
  have hw : components p (γ t) w = v := by
    rw [← Transport.coordinates p (γ t) hx' w, (P202.MetricData.tangentRealization
      M.presentation).coordinates (Transport.index p) (γ t) hx']
    unfold w
    rw [LinearEquiv.apply_symm_apply]
    exact h.unique hd'
  change w = _
  rw [← hw]
  exact (coframe_span hx w).symm

set_option maxHeartbeats 900000 in
theorem chart_segment {d : M → M → ℝ} (p q : M) (τ : V 1)
    (hd : CompleteDistance (g (τ 0)) d)
    (x v : Model M) {b : ℝ} (hb : 0 ≤ b)
    (hm : ∀ t ∈ Icc 0 b, x + t • v ∈ (Sobolev.chart p).target) :
    d q ((Sobolev.chart p).symm (x + b • v)) - d q ((Sobolev.chart p).symm x) ≤
      ∫ s in (0:ℝ)..b, SupportDistribution.speed (matrix g p) (τ,x+s • v) v := by
  let c := fun s : ℝ => x + s • v
  let γ := fun s => (Sobolev.chart p).symm (c s)
  have hc : ContDiff ℝ 1 c := by unfold c; fun_prop
  have hγ : ContinuousOn γ (Icc 0 b) :=
    (continuousOn_extChartAt_symm p).comp hc.continuous.continuousOn hm
  have hx (s : ℝ) (hs : s ∈ Icc 0 b) : γ s ∈ (Sobolev.chart p).source :=
    (Sobolev.chart p).map_target (hm s hs)
  have he (s : ℝ) (hs : s ∈ Icc 0 b) : Sobolev.chart p (γ s) = c s :=
    (Sobolev.chart p).right_inv (hm s hs)
  have hreg : P202.CurveData.CoordinateC1On M.presentation γ (Icc 0 b) := by
    intro t ht
    have hval (s : ℝ) (hs : s ∈ Icc 0 b) : (Atlas.chart M p (γ s)).val = c s :=
      (extValue M p _).symm.trans (he s hs)
    exact ⟨Atlas.chart M p,(Transport.index p).property,
      by simpa [Atlas.chart, Sobolev.chart] using hx t ht,
      c,hc.contDiffAt,(hval t ht).symm, (Eventually.mono (eventually_mem_nhdsWithin) hval)⟩
  let path : PiecewiseC1Curve M.presentation 0 b := {
    ordered := hb
    toFun := γ
    continuousOn := hγ
    pieces := 1
    node := ![0,b]
    monotone_node := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> exact hb
    first_node := rfl
    last_node := rfl
    regular := by intro i; fin_cases i; exact hreg }
  have h0 : path 0 = (Sobolev.chart p).symm x := by change γ 0 = _; simp [γ,c]
  have hl := hd.segment q path
  rw [h0] at hl
  apply hl.trans_eq
  unfold P202.CurveData.length
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(P202.CurveData.breakpoints path).finite_toSet.countable.ae_notMem volume,
    (show ∀ᵐ t : ℝ, t ≠ b from Measure.ae_ne volume b)] with t ht ht' hmem
  rw [uIoc_of_le hb] at hmem
  have hti : t ∈ Icc 0 b := Ioc_subset_Icc_self hmem
  have hv := hasVelocityAt_off_breakpoints path hti ht
  have hdt : HasDerivAt (fun s => Sobolev.chart p (γ s)) v t := by
    have hc' : HasDerivAt c v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    exact hc'.congr_of_eventuallyEq (by filter_upwards [Icc_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 ht')] with s hs; exact he s hs)
  have hvel := coordinate_velocity p (hx t hti) hv hdt
  change Real.sqrt ((g (τ 0)).g (γ t)
    ((Atlas.tangentEquiv M (γ t)).symm (P202.CurveData.velocity M.presentation γ t))
    ((Atlas.tangentEquiv M (γ t)).symm (P202.CurveData.velocity M.presentation γ t))) = _
  rw [hvel]
  simp only [SupportDistribution.speed, matrix, of_apply, time, γ, c, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, (g (τ 0)).symm,
    mul_comm, mul_left_comm, mul_assoc]

end Paths

def radius (d : ℝ → M → M → ℝ) (q p : M) (z : Space M.dim) :=
  d (time z) q ((Sobolev.chart p).symm z.2)

theorem segments {d : ℝ → M → M → ℝ} (hb : M.model.boundary M = ∅)
    (hd : ∀ t ∈ I, CompleteDistance (g t) (d t)) (q p : M) :
    SegmentEstimate (region I p) (matrix g p) (radius d q p) := by
  intro z hz v
  have hc : Continuous (fun s : ℝ => z.2 + s • v) := by fun_prop
  have hmem : ∀ᶠ s : ℝ in 𝓝 0, z.2 + s • v ∈ (Sobolev.chart p).target :=
    hc.continuousAt ((chart_open hb p).mem_nhds (by simpa using hz.2))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hmem
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with b h0 hlt
  apply chart_segment (g := g) p q z.1 (hd _ (interior_subset hz.1)) z.2 v (le_of_lt h0)
  intro s hs
  apply h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  exact hs.2.trans_lt hlt

theorem radius_gradient {d : ℝ → M → M → ℝ} (hb : M.model.boundary M = ∅)
    (hf : IsFlow g I) (hd : ∀ t ∈ I, CompleteDistance (g t) (d t)) (q p : M)
    (hu : LocallyLipschitzOn (region I p) (radius d q p)) :
    ∀ᵐ z ∂volume.restrict (region I p),
      SupportDistribution.pairing (matrix g p) (radius d q p) (radius d q p) z ≤ 1 :=
  gradient_of_segments (regular hb hf p) hu (segments hb hd q p)


theorem speed_bound_on_compact (hg : Regular U G) {K : Set (Space n)}
    (hk : IsCompact K) (hku : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ v, SupportDistribution.speed G z v ≤ C * ‖v‖ := by
  have hc : ContinuousOn (fun y : Space n × V n => SupportDistribution.speed G y.1 y.2)
      (K ×ˢ Metric.sphere 0 1) :=
    fun y hy => (speed_joint hg (hku hy.1)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z hz v
  by_cases hv : v = 0
  · simp [hv, SupportDistribution.speed]
  have hp := norm_pos_iff.mpr hv
  have h := hC (z,‖v‖⁻¹ • v) ⟨hz, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']⟩
  have ht := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h)
  rw [speed_smul, abs_of_pos (inv_pos.mpr hp)] at ht
  rw [mul_comm]
  exact (inv_mul_le_iff₀ hp).mp (ht.trans (le_max_left _ _))

theorem radius_spatial {d : ℝ → M → M → ℝ} (hd : ∀ t ∈ I, CompleteDistance (g t) (d t))
    (q p : M) {K : Set (Space M.dim)} (hconv : Convex ℝ K) (hku : K ⊆ region I p)
    {C : ℝ} (hC : ∀ z ∈ K, ∀ v, SupportDistribution.speed (matrix g p) z v ≤ C * ‖v‖)
    {τ : V 1} {x y : Model M} (hx : (τ,x) ∈ K) (hy : (τ,y) ∈ K) :
    radius d q p (τ,y) - radius d q p (τ,x) ≤ C * dist y x := by
  have hmem (s : ℝ) (hs : s ∈ Icc 0 1) : (τ,x+s • (y-x)) ∈ K := by
    have h := hconv hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    simpa only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, sub_smul, one_smul, smul_sub, sub_add_cancel,
      show x - s • x + s • y = x + (s • y - s • x) by abel] using h
  have h := chart_segment (g := g) p q τ (hd _ (interior_subset (hku hx).1)) x (y-x)
    zero_le_one (fun s hs => (hku (hmem s hs)).2)
  rw [one_smul, add_sub_cancel] at h
  refine h.trans ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs, dist_eq_norm]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := C * ‖y-x‖)
    (f := fun s => SupportDistribution.speed (matrix g p) (τ,x+s • (y-x)) (y-x)) (by
      intro s hs
      rw [uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ SupportDistribution.speed (matrix g p) (τ,x+s • (y-x)) (y-x) from Real.sqrt_nonneg _)]
      exact hC _ (hmem s (Ioc_subset_Icc_self hs)) _)
  simpa using he

theorem growth_bound {f : ℝ → ℝ} {s t A : ℝ}
    (hfs : 0 ≤ f s) (ha : 0 ≤ A) (hs : A * dist t s ≤ 1/2)
    (hf : ∀ x ∈ uIcc t s, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ uIcc t s, ‖deriv f x‖ ≤ A * f x) :
    f t ≤ (1 + 2*A*dist t s) * f s := by
  obtain ⟨p,hp,hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc
    (continuousOn_of_forall_continuousAt (fun x hx => (hf x hx).continuousAt))
  have h (x) (hx : x ∈ uIcc t s) : f x - f s ≤ A * f p * dist x s := by
    have H := (show Convex ℝ (uIcc t s) from convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le hf
      (fun y hy => (hb y hy).trans (mul_le_mul_of_nonneg_left (hmax hy) ha))
      right_mem_uIcc hx
    rw [dist_eq_norm]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans H)
  have hpos := (norm_nonneg _).trans (hb p hp)
  have hm : f p ≤ 2 * f s := by
    have hp' := (h p hp).trans (mul_le_mul_of_nonneg_left (Real.dist_right_le_of_mem_uIcc hp) hpos)
    have hnonneg := hfs.trans (hmax (show s ∈ uIcc t s from right_mem_uIcc))
    nlinarith [mul_le_mul_of_nonneg_right hs hnonneg]
  nlinarith [h t left_mem_uIcc, mul_le_mul_of_nonneg_right hm
    (mul_nonneg ha (dist_nonneg (x := t) (y := s)))]

theorem quadratic_nonneg (g : RiemannianMetric M) (x : M) (v : Tangent M x) :
    0 ≤ g.g x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (g.positive x v hv).le

theorem metric_growth {t s A : ℝ} (hf : IsFlow g I) (hi : uIcc t s ⊆ interior I)
    (ha : 0 ≤ A) (hs : A * dist t s ≤ 1/2)
    (hr : ∀ r ∈ uIcc t s, ∀ x v, |-2 * ricci (g r) x v v| ≤ A * (g r).g x v v)
    (x : M) (v : Tangent M x) :
    (g t).g x v v ≤ (1 + 2*A*dist t s) * (g s).g x v v := by
  have hd (r) (h : r ∈ uIcc t s) := (hf.2 r (interior_subset (hi h)) x v v).hasDerivAt
    (mem_interior_iff_mem_nhds.mp (hi h))
  apply growth_bound (f := fun r => (g r).g x v v) (quadratic_nonneg _ _ _) ha hs
    (fun r h => (hd r h).differentiableAt)
  intro r h
  rw [(hd r h).deriv, Real.norm_eq_abs]
  exact hr r h x v

theorem distance_growth [ConnectedSpace M] {d : ℝ → M → M → ℝ}
    (hd : ∀ t ∈ I, CompleteDistance (g t) (d t)) {t s L : ℝ}
    (ht : t ∈ I) (hs : s ∈ I) (hL : 1 ≤ L)
    (h : ∀ x v, (g t).g x v v ≤ L * (g s).g x v v) (x y : M) :
    d t x y ≤ L * d s x y := by
  have hp := zero_lt_one.trans_le hL
  rw [(hd t ht).native, (hd s hs).native, mul_comm, ← div_le_iff₀ hp]
  have hne : (P202.DistanceData.pathLengths (Transport.metric (g s)) x y).Nonempty :=
    (P202.Geometry.LengthDistance.pathLengths_nonempty_iff _ _ _).mpr
      ((P202.Geometry.LengthDistance.path_exists _ _ _).mpr (by
        rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial))
  apply le_csInf hne
  rintro _ ⟨a,b,γ,hx,hy,rfl⟩
  rw [div_le_iff₀ hp, mul_comm]
  refine le_trans (csInf_le (P202.Geometry.LengthDistance.pathLengths_bddBelow _ _ _)
    (show P202.CurveData.length (Transport.metric (g t)) γ ∈
      P202.DistanceData.pathLengths (Transport.metric (g t)) x y from ⟨a,b,γ,hx,hy,rfl⟩)) ?_
  unfold P202.CurveData.length
  rw [← intervalIntegral.integral_const_mul]
  apply integral_mono_on γ.ordered (P202.Geometry.PiecewiseCurves.speed_integrable _ γ)
    ((P202.Geometry.PiecewiseCurves.speed_integrable _ γ).const_mul L)
  intro r _
  let v := (Atlas.tangentEquiv M (γ r)).symm (P202.CurveData.velocity M.presentation γ r)
  change Real.sqrt ((g t).g (γ r) v v) ≤ L * Real.sqrt ((g s).g (γ r) v v)
  have hw := quadratic_nonneg (g s) (γ r) v
  apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [mul_pow, Real.sq_sqrt hw]
  exact (h _ _).trans (mul_le_mul_of_nonneg_right (by nlinarith) hw)

def RateBound (g : ℝ → RiemannianMetric M) (I : Set ℝ) :=
  ∀ J ⊆ I, IsCompact J → ∃ A : ℝ, 0 ≤ A ∧ ∀ r ∈ J, ∀ x v,
    |-2 * ricci (g r) x v v| ≤ A * (g r).g x v v

theorem local_growth [ConnectedSpace M] {d : ℝ → M → M → ℝ}
    (hf : IsFlow g I) (hd : ∀ t ∈ I, CompleteDistance (g t) (d t))
    (hr : RateBound g I) {t : ℝ} (ht : t ∈ interior I) :
    ∃ W ∈ 𝓝 t, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ W, ∀ r ∈ W, ∀ x y,
      d r x y ≤ (1 + B * dist r s) * d s x y := by
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds ht)
  obtain ⟨A,ha,hA⟩ := hr _ (hsub.trans interior_subset) (isCompact_closedBall t ε)
  let W := Metric.closedBall t ε ∩ {r | A * dist r t < 1/4}
  have hw : W ∈ 𝓝 t := by
    apply inter_mem (Metric.closedBall_mem_nhds _ hε)
    exact (continuous_const.mul (continuous_id.dist (continuous_const (y := t)))).continuousAt
      (gt_mem_nhds (by simp : A * dist t t < 1/4))
  refine ⟨W,hw,2*A,by positivity,?_⟩
  intro s hsw r hrw x y
  have hu : uIcc r s ⊆ Metric.closedBall t ε := by
    rw [Real.closedBall_eq_Icc]
    exact uIcc_subset_Icc (by rw [← Real.closedBall_eq_Icc]; exact hrw.1)
      (by rw [← Real.closedBall_eq_Icc]; exact hsw.1)
  have hsmall : A * dist r s ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left (dist_triangle r t s) ha
    rw [dist_comm t s] at h
    linarith [show A * dist r t < 1/4 from hrw.2, show A * dist s t < 1/4 from hsw.2]
  exact distance_growth hd (interior_subset (hsub hrw.1)) (interior_subset (hsub hsw.1))
    (le_add_of_nonneg_right (by positivity))
    (metric_growth hf (hu.trans hsub) ha hsmall (fun _ h => hA _ (hu h))) x y

theorem radius_lipschitz [ConnectedSpace M] {d : ℝ → M → M → ℝ}
    (hb : M.model.boundary M = ∅) (hf : IsFlow g I)
    (hd : ∀ t ∈ I, CompleteDistance (g t) (d t)) (hr : RateBound g I) (q p : M) :
    LocallyLipschitzOn (region I p) (radius d q p) := by
  intro z hz
  have hg := regular hb hf p
  obtain ⟨W,hw,B,hB,hg'⟩ := local_growth hf hd hr (t := time z) hz.1
  have hU : region I p ∩ time ⁻¹' W ∈ 𝓝 z :=
    inter_mem (hg.1.mem_nhds hz) ((timeMap M.dim).continuous.continuousAt hw)
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let K := Metric.closedBall z ε
  have hku : K ⊆ region I p := hsub.trans inter_subset_left
  have hk : z ∈ K := Metric.mem_closedBall_self hε.le
  have hm (a b : Space M.dim) (ha : a ∈ K) (hb : b ∈ K) : (a.1,b.2) ∈ K :=
    max_le ((le_max_left _ _).trans (show max (dist a.1 z.1) (dist a.2 z.2) ≤ ε from ha))
      ((le_max_right _ _).trans (show max (dist b.1 z.1) (dist b.2 z.2) ≤ ε from hb))
  obtain ⟨C,hC,hbound⟩ := speed_bound_on_compact hg (isCompact_closedBall z ε) hku
  have hsp := @radius_spatial M g I d hd q p K (convex_closedBall z ε) hku C hbound
  let R := radius d q p
  have hgK (a b : Space M.dim) (ha : a ∈ K) (hb : b ∈ K) :
      R (a.1,b.2) ≤ (1 + B * dist a b) * |R b| := by
    have ht : dist (time a) (time b) ≤ dist a b :=
      (dist_le_pi_dist a.1 b.1 0).trans (le_max_left _ _)
    have h : R (a.1,b.2) ≤ (1 + B * dist (time a) (time b)) * R b :=
      hg' _ (hsub hb).2 _ (hsub ha).2 _ _
    exact h.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left ht hB) _) (abs_nonneg _)))
  let D := C * ε + (1+B*ε) * |R z|
  have hD : 0 ≤ D := by unfold D; positivity
  have hR (a : Space M.dim) (ha : a ∈ K) : R a ≤ D := by
    have h₁ := hsp (hm a z ha hk) ha
    have h₂ := (hgK a z ha hk).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left (show dist a z ≤ ε from ha) hB) _)
      (abs_nonneg _))
    have h₃ := mul_le_mul_of_nonneg_left
      ((le_max_right (dist a.1 z.1) (dist a.2 z.2)).trans (show dist a z ≤ ε from ha)) hC
    change R a - R (a.1,z.2) ≤ _ at h₁
    unfold D
    linarith
  have hdiff (a b : Space M.dim) (ha : a ∈ K) (hb : b ∈ K) :
      R a - R b ≤ (C+B*D) * dist a b := by
    have h₁ := (hsp (hm a b ha hb) ha).trans (mul_le_mul_of_nonneg_left
      (le_max_right (dist a.1 b.1) (dist a.2 b.2)) hC)
    change R a - R (a.1,b.2) ≤ C * dist a b at h₁
    have h₂ : R (a.1,b.2) ≤ (1 + B * dist (time a) (time b)) * R b :=
      hg' _ (hsub hb).2 _ (hsub ha).2 _ _
    have ht : dist (time a) (time b) ≤ dist a b :=
      (dist_le_pi_dist a.1 b.1 0).trans (le_max_left _ _)
    have h₃ := (mul_le_mul_of_nonneg_left (hR b hb)
      (mul_nonneg hB (dist_nonneg (x := time a) (y := time b)))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hB) hD)
    linarith
  refine ⟨⟨C+B*D,by positivity⟩,K,mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds _ hε), LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hdiff a b ha hb, by rw [dist_comm]; exact hdiff b a hb ha⟩



open Transport.Native
section Contraction
variable (g : RiemannianMetric M) (x : M)

abbrev rankIndex (M : Manifold) (x : M) := Fin (Module.finrank ℝ (Tangent M x))

theorem parseval_frame :
    ∃ E : rankIndex M x → Tangent M x,
      ∀ v : Tangent M x, ∑ i, g.g x v (E i) • E i = v := by
  let B : LinearMap.BilinForm ℝ (Tangent M x) := g.g x
  have hsym : LinearMap.IsSymm B := ⟨g.symm x⟩
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsym
  let r := fun i => Real.sqrt (B (b i) (b i))
  refine ⟨fun i => (r i)⁻¹ • b i, fun v => ?_⟩
  apply Eq.trans _ (b.sum_repr v)
  apply Finset.sum_congr rfl
  intro i _
  have hpos : 0 < B (b i) (b i) := g.positive x _ (b.ne_zero i)
  have he : g.g x v (b i) = b.repr v i * B (b i) (b i) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      have hz : g.g x (b j) (b i) = 0 := hb hji
      rw [hz,mul_zero]
    · simp
  rw [map_smul, smul_eq_mul, he, smul_smul]
  congr 1
  have hr : 0 < r i := Real.sqrt_pos.mpr hpos
  have hs : (r i)^2 = B (b i) (b i) := Real.sq_sqrt hpos.le
  rw [← hs]
  field_simp

variable {x} {g} {E : rankIndex M x → Tangent M x}

private theorem dual_eval (v : Tangent M x) (L : Cotangent M x) :
    g.g x v (sharp g x L) = L v := by
  rw [g.symm]
  have h : g.g x (sharp g x L) = L := by
    apply (basis x).ext
    intro i
    rw [g.symm, sharp_basis]
  rw [h]

private theorem trace_left (L : Cotangent M x) (v : Tangent M x) :
    traceMetric g x (fun a b => g.g x a v * L b) = L v := by
  rw [← dual_eval (g := g) v L]
  unfold traceMetric sharp
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [g.symm x v]
  ring

private theorem trace_sum {ι : Type} [Fintype ι] (g : RiemannianMetric M)
    (f : ι → Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun v w => ∑ i, f i v w) = ∑ i, traceMetric g x (f i) := by
  unfold traceMetric
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable (hE : ∀ v : Tangent M x, ∑ i, g.g x v (E i) • E i = v)
include hE

private theorem frame_eval (L : Cotangent M x) (v : Tangent M x) :
    L v = ∑ i, g.g x v (E i) * L (E i) := by
  conv_lhs => rw [← hE v]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem product_trace (L R : Cotangent M x) :
    traceMetric g x (fun v w => L v * R w) = ∑ i, L (E i) * R (E i) := by
  have he : traceMetric g x (fun v w => L v * R w) = L (sharp g x R) := by
    unfold traceMetric sharp
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he, frame_eval hE L]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.symm, dual_eval, mul_comm]

omit hE in
private def secondForm (g : RiemannianMetric M) (u w z : Tangent M x) : Cotangent M x :=
  -(rmFirst g u w z)

omit hE in
private def thirdForm (g : RiemannianMetric M) (u v z : Tangent M x) : Cotangent M x :=
  -g.g x (curvature g (extend x u) (extend x v) (extend x z) x)

omit hE in
private theorem second_eq (g : RiemannianMetric M) (u v w z : Tangent M x) :
    secondForm g u w z v = rm g x u v w z := (firstSkew M g x u v w z).symm

omit hE in
private theorem third_eq (g : RiemannianMetric M) (u v w z : Tangent M x) :
    thirdForm g u v z w = rm g x u v w z := (lastSkew g u v w z).symm

private theorem trace_four (a b c a' b' c' : Tangent M x) :
    traceMetric g x (fun d d' => rm g x a b c d * rm g x a' b' c' d') =
      ∑ i, rm g x a b c (E i) * rm g x a' b' c' (E i) :=
  product_trace hE (g.g x (curvature g (extend x a) (extend x b) (extend x c) x))
    (g.g x (curvature g (extend x a') (extend x b') (extend x c') x))

private theorem trace_three (a b d a' b' d' : Tangent M x) :
    traceMetric g x (fun c c' => rm g x a b c d * rm g x a' b' c' d') =
      ∑ i, rm g x a b (E i) d * rm g x a' b' (E i) d' := by
  simpa only [third_eq] using product_trace hE (thirdForm g a b d) (thirdForm g a' b' d')

private theorem trace_two (a c d a' c' d' : Tangent M x) :
    traceMetric g x (fun b b' => rm g x a b c d * rm g x a' b' c' d') =
      ∑ i, rm g x a (E i) c d * rm g x a' (E i) c' d' := by
  simpa only [second_eq] using product_trace hE (secondForm g a c d) (secondForm g a' c' d')

private theorem trace_one (b c d b' c' d' : Tangent M x) :
    traceMetric g x (fun a a' => rm g x a b c d * rm g x a' b' c' d') =
      ∑ i, rm g x (E i) b c d * rm g x (E i) b' c' d' :=
  product_trace hE (rmFirst g b c d) (rmFirst g b' c' d')

theorem norm_expansion :
    rmNorm g x = Real.sqrt (∑ l, ∑ k, ∑ j, ∑ i, (rm g x (E i) (E j) (E k) (E l))^2) := by
  unfold rmNorm
  simp_rw [trace_four hE, trace_sum, trace_three hE, trace_sum, trace_two hE,
    trace_sum, trace_one hE, sq]

theorem ricci_expansion (v : Tangent M x) :
    ricci g x v v = ∑ i, rm g x (E i) v v (E i) := by
  have h (a b : Tangent M x) :
      rm g x a v v b = ∑ i, g.g x a (E i) * rm g x (E i) v v b :=
    frame_eval hE (rmFirst g v v b) a
  unfold ricci
  rw [show (fun a b => rm g x a v v b) = _ from funext fun a => funext (h a), trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact trace_left (g.g x (curvature g (extend x (E i)) (extend x v) (extend x v) x)) _

private theorem frame_sq (v : Tangent M x) :
    (∑ j, (g.g x v (E j))^2) = g.g x v v := by
  simpa only [sq] using (frame_eval hE (g.g x v) v).symm

private theorem frame_cauchy (v : Tangent M x) (L : Cotangent M x) :
    (L v)^2 ≤ g.g x v v * ∑ i, L (E i)^2 := by
  rw [frame_eval hE L v, ← frame_sq hE v]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem sectional_bound (v : Tangent M x) (i : rankIndex M x) :
    |rm g x (E i) v v (E i)| ≤ g.g x v v * rmNorm g x := by
  have hp : 0 ≤ g.g x v v := by rw [← frame_sq hE]; positivity
  have hh : (rm g x (E i) v v (E i))^2 ≤
      g.g x v v * ∑ k, (rm g x (E i) v (E k) (E i))^2 := by
    simpa only [third_eq] using frame_cauchy hE v (thirdForm g (E i) v (E i))
  have h₂ (k) : (rm g x (E i) v (E k) (E i))^2 ≤
      g.g x v v * ∑ j, (rm g x (E i) (E j) (E k) (E i))^2 := by
    simpa only [second_eq] using frame_cauchy hE v (secondForm g (E i) (E k) (E i))
  rw [norm_expansion hE]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), sq (g.g x v v), mul_assoc]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hp
  apply (Finset.sum_le_sum (fun k _ => h₂ k)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hp
  refine le_trans ?_ (Finset.single_le_sum (f := fun l =>
    ∑ k, ∑ j, ∑ a, (rm g x (E a) (E j) (E k) (E l))^2)
    (fun l _ => by positivity) (Finset.mem_univ i))
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
  exact Finset.single_le_sum (f := fun a => (rm g x (E a) (E j) (E k) (E i))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

omit hE in
theorem ricci_bound (g : RiemannianMetric M) (x : M) (v : Tangent M x) :
    |ricci g x v v| ≤ M.dim * (g.g x v v * rmNorm g x) := by
  obtain ⟨E,hE⟩ := parseval_frame g x
  rw [ricci_expansion hE]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hdim : Module.finrank ℝ (Tangent M x) = M.dim := by
    simpa using Module.finrank_eq_card_basis (basis x)
  simpa [rankIndex, hdim] using Finset.sum_le_card_nsmul Finset.univ
    (fun i => |rm g x (E i) v v (E i)|) _ (fun i _ => sectional_bound hE v i)
end Contraction

theorem rate_of_strip (hk : StripBound g I) : RateBound g I := by
  intro J hJ hcompact
  obtain ⟨K,hK⟩ := hk J hJ hcompact
  refine ⟨2*M.dim*max K 0, by positivity, ?_⟩
  intro r hr x v
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * (M.dim * ((g r).g x v v * rmNorm (g r) x)) :=
      mul_le_mul_of_nonneg_left (ricci_bound _ _ _) (by norm_num)
    _ ≤ 2 * (M.dim * ((g r).g x v v * max K 0)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((hK r hr x).trans (le_max_left _ _))
          (quadratic_nonneg _ _ _)) (Nat.cast_nonneg _)) (by norm_num)
    _ = _ := by ring

/-- Upper supports on the open punctured cylinder. The trace
comparison is required only almost everywhere. -/
def DistanceSupports (C : ℕ → ℝ) : Prop :=
  ∀ (M : Manifold) [ConnectedSpace M], M.model.boundary M = ∅ →
  ∀ (g : ℝ → RiemannianMetric M) (I : Set ℝ) (d : ℝ → M → M → ℝ),
  Convex ℝ I → IsFlow g I → (∀ t ∈ I, CompleteDistance (g t) (d t)) →
  StripBound g I → ∀ q p : M,
  let U := region I p
  let G := matrix g p
  let r := fun z : Space M.dim => d (time z) q ((Sobolev.chart p).symm z.2)
  ∀ a : ℝ → ℝ, ContinuousOn a (interior I) → (∀ t ∈ interior I, 0 < a t) →
    supports (U ∩ {z | 0 < r z}) G r (fun z =>
      let l := min (a (time z)) (r z)
      dt r z - -(C M.dim) * (1/l + l * supRm g (time z)))

theorem comparison_of_supports {C : ℕ → ℝ} (hc : ∀ n, 0 < C n) (hs : DistanceSupports C) :
    Specs.IndexGeometry.GEO12.DistanceCutoff.comparison := by
  refine ⟨C,hc,?_⟩
  intro M inst hb g I d hi hf hd hk q p U G r c
  have hbar := hs M hb g I d hi hf hd hk q p
  have hr : LocallyLipschitzOn U r := radius_lipschitz hb hf hd (rate_of_strip hk) q p
  have hv : ∀ᵐ z ∂volume.restrict U, SupportDistribution.pairing G r r z ≤ 1 := radius_gradient hb hf hd q p hr
  have hg : Regular U G := regular hb hf p
  have ht : ∀ z ∈ U, time z ∈ interior I := fun _ hz => hz.1
  have hm := sup_local hi hf hk hg.1 ht
  have hl (a : ℝ → ℝ) (ha : ContinuousOn a (interior I))
      (hp : ∀ t ∈ interior I, 0 < a t) :
      Lower U G r (fun z => -c * (1/a (time z) + a (time z) * supRm g (time z)))
        {z | a (time z) ≤ r z} :=
    distance_lower (a := fun z => a (time z)) c hg hr hm
      (ha.comp (timeMap M.dim).continuous.continuousOn ht)
      (fun z hz => hp _ (ht z hz)) (hbar a ha hp)
  have hc' : 0 < c := hc _
  refine ⟨hr,hv,hl,?_,?_⟩
  · intro K hK hbound
    have hl1 : Lower U G r (fun _ => -c*(1+K)) {z | 1 ≤ r z} := by
      have he := hm.error hg.1 c (continuousOn_const (c := (1:ℝ))) (fun _ _ => one_pos)
      apply lower_weaken hg hr (hl (fun _ => 1) continuousOn_const (fun _ _ => one_pos))
        he.meas he.bound continuousOn_const
      intro z hz
      simp only [div_one, one_mul]
      exact mul_le_mul_of_nonpos_left (add_le_add_right
        (ciSup_le (hbound _ (interior_subset (ht z hz)))) _) (neg_nonpos.mpr hc'.le)
    refine ⟨hl1,?_⟩
    intro φ B h L hL
    rw [neg_mul] at hl1
    simpa only [mul_assoc] using unit_cut (E := c*(1+K)) (by positivity) hg hr hv hl1 h hL
  intro H K hH hK hI hbound C₀ A D
  have ht' : ∀ z ∈ U, time z ∈ Ico 0 H := fun z hz => hI (interior_subset (ht z hz))
  let a := fun t => Real.sqrt (H-t)
  have ha : Continuous a := (continuous_const.sub continuous_id).sqrt
  have hp : ∀ t ∈ interior I, 0 < a t := fun t h =>
    Real.sqrt_pos.mpr (sub_pos.mpr (hI (interior_subset h)).2)
  have he := hm.error hg.1 c (ha.comp (timeMap M.dim).continuous).continuousOn
    (fun z hz => hp _ (ht z hz))
  have hla : Lower U G r (fun z => -C₀ / Real.sqrt (H-time z)) A := by
    apply lower_weaken hg hr (hl a ha.continuousOn hp) he.meas he.bound
    · exact continuousOn_const.div (ha.comp (timeMap M.dim).continuous).continuousOn
        (fun z hz => (hp _ (ht z hz)).ne')
    intro z hz
    rw [← typeI_error (c := c) (K := K) (ht' z hz).2]
    exact mul_le_mul_of_nonpos_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (ciSup_le (hbound _ (interior_subset (ht z hz)))) (Real.sqrt_nonneg _)) _)
      (neg_nonpos.mpr hc'.le)
  exact ⟨hla,typeI_cut (C := C₀) (by unfold C₀; positivity) hg ht' hr hv hla⟩
section Minimizers
open SmoothManifolds.AtlasData P202.GeodesicData P202.CompleteExponentialData
open P202.Geometry.CompleteExponentialMinimizers

/-- Restrictions are taken from a single two-sided representative, so that
even the derivatives at the two ends of each restriction agree. -/
structure UnitSegment (g : RiemannianMetric M) (x y : M) (l : ℝ) where
  curve : ℝ → M
  start : curve 0 = x
  finish : curve l = y
  restrict : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ l →
    {γ : P202.CurveData.PiecewiseC1Curve M.presentation a b // γ.toFun = curve}
  velocity : ∀ s ∈ Icc 0 l, P202.CurveData.HasVelocityAt M.presentation curve s
    (P202.CurveData.velocity M.presentation curve s)
  unit : ∀ s ∈ Icc 0 l, P202.MetricData.tangentNorm (Transport.metric g) (curve s)
    (P202.CurveData.velocity M.presentation curve s) = 1

  chartC1 : ∀ p : M, ∀ s ∈ Icc 0 l, curve s ∈ (Sobolev.chart p).source →
    ContDiffAt ℝ 1 (fun t => Sobolev.chart p (curve t)) s

theorem CompleteDistance.segment_exists [ConnectedSpace M]
    {g : RiemannianMetric M} {d : M → M → ℝ} (hd : CompleteDistance g d)
    {x y : M} {l : ℝ} (hl : 0 < l) (heq : d x y = l) :
    Nonempty (UnitSegment g x y l) := by
  obtain ⟨S,m,e,hj,hi,he,hm,hc,rfl⟩ := hd
  obtain ⟨C,hC,_⟩ := Geo0701.C0103.exists_unique m
  obtain ⟨F,hF⟩ := Geo0701.C0105.family_exists S C
  obtain ⟨J,u,hu,hs,hx,hy,hunit⟩ :=
    Support.IntrinsicIndex.unitSegment m C F hc hC hF x y hl heq
  have hi' : SmoothManifolds.TensorData.IsLocalDiffeomorphism S M.presentation id :=
    ⟨hi,fun x => ⟨id,hj x,rfl,EventuallyEq.rfl,EventuallyEq.rfl⟩⟩
  let c := fun s => (u s).1
  have hv (s : ℝ) (h : s ∈ Icc 0 l) :
      P202.CurveData.HasVelocityAt M.presentation c s (e (c s) (u s).2) :=
    Support.Spatial.velocity hi' he (hu s (hs h)).1
  refine ⟨⟨c,hx,hy,?_,?_,?_,?_⟩⟩
  · intro a b ha hab hb
    let γ := geodesicRepresentative C J u hu hab ((Icc_subset_Icc ha hb).trans hs)
    exact ⟨P202.Geometry.PiecewiseCurves.postcompose id hi γ,rfl⟩
  · intro s h
    rw [P202.Geometry.PiecewiseCurves.velocity_eq (hv s h)]
    exact hv s h
  · intro s h
    rw [P202.Geometry.PiecewiseCurves.velocity_eq (hv s h)]
    have h' := hunit s (hs h)
    unfold P202.MetricData.tangentNorm at h' ⊢
    rw [hm] at h'
    exact h'
  · intro p s h hsrc
    have hV := P202.Geometry.GeodesicCriticalityCorners.geodesic_velocity_smoothFieldAlongOn
      C J u hu (Subset.refl J.carrier)
    have hcs : ContinuousAt c s :=
      (P202.Geometry.GeodesicCriticalityCorners.smooth_field_base_continuous hV s (hs h)).continuousAt
        (J.isOpen.mem_nhds (hs h))
    obtain ⟨f,hf,hp,v,hv',hvs,hve⟩ :=
      P202.Geometry.GeodesicCriticalityCorners.smooth_field_base_c1 hV s (hs h)
    rw [nhdsWithin_eq_nhds.mpr (J.isOpen.mem_nhds (hs h))] at hve
    have hp' : c s ∈ (Atlas.chart M p).source := by
      simpa [Atlas.chart, Sobolev.chart] using hsrc
    obtain ⟨U,hU,hmem,F,hF,hrep⟩ := (hi (c s)).2 f hf (Atlas.chart M p)
      (Transport.index p).property hp hp'
    have hF1 : ContDiffAt ℝ 1 F (v s) := by
      rw [hvs]
      exact (hF.contDiffAt (hU.mem_nhds hmem)).of_le (by simp)
    apply (hF1.comp s hv').congr_of_eventuallyEq
    filter_upwards [hve, hrep.comp_tendsto hcs] with r hr hfr
    change Sobolev.chart p (c r) = F (v r)
    rw [← hr]
    exact (Support.AtlasComparison.extValue M p _).trans hfr.symm

variable {g₀ : RiemannianMetric M} {d₀ : M → M → ℝ} {x y : M} {l : ℝ}

theorem CompleteDistance.comm (hd : CompleteDistance g₀ d₀) (x y : M) :
    d₀ x y = d₀ y x := by
  obtain ⟨S,m,_,_,_,_,_,_,rfl⟩ := hd
  exact lengthDistance_comm m x y

theorem CompleteDistance.ball [ConnectedSpace M] (hd : CompleteDistance g₀ d₀)
    {O : Set M} (ho : IsOpen O) (hx : x ∈ O) :
    ∃ ε > 0, ∀ y, d₀ x y < ε → y ∈ O := by
  obtain ⟨S,m,_,_,_,_,_,_,rfl⟩ := hd
  exact (lengthDistance_isOpen_iff m O).mp ho x hx

theorem UnitSegment.distance_le (c : UnitSegment g₀ x y l) (hd : CompleteDistance g₀ d₀)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ l) :
    d₀ (c.curve a) (c.curve b) ≤ b-a := by
  obtain ⟨γ,hγ⟩ := c.restrict a b ha hab hb
  have hu : ∀ s ∈ Icc a b, P202.CurveData.speed (Transport.metric g₀) γ s = 1 := by
    intro s hs
    unfold P202.CurveData.speed
    rw [hγ]
    exact c.unit s (Icc_subset_Icc ha hb hs)
  rw [hd.native]
  refine le_trans (csInf_le (P202.Geometry.LengthDistance.pathLengths_bddBelow _ _ _)
    (show P202.CurveData.length (Transport.metric g₀) γ ∈
      P202.DistanceData.pathLengths (Transport.metric g₀) (c.curve a) (c.curve b) from
      ⟨a,b,γ,congrFun hγ a,congrFun hγ b,rfl⟩)) ?_
  unfold P202.CurveData.length
  rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (by rw [uIcc_of_le hab]; exact hu),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

theorem UnitSegment.split (c : UnitSegment g₀ x y l) (hd : CompleteDistance g₀ d₀)
    (he : d₀ x y = l) {s : ℝ} (hs : s ∈ Icc 0 l) :
    d₀ x (c.curve s) = s ∧ d₀ (c.curve s) y = l-s := by
  have h₁ := c.distance_le hd le_rfl hs.1 hs.2
  have h₂ := c.distance_le hd hs.1 hs.2 le_rfl
  rw [c.start] at h₁
  rw [c.finish] at h₂
  have h := hd.triangle x (c.curve s) y
  constructor <;> linarith

theorem terminal_chart [ConnectedSpace M] {d : ℝ → M → M → ℝ}
    (hb : M.model.boundary M = ∅) (hf : IsFlow g I)
    (hd : ∀ t ∈ I, CompleteDistance (g t) (d t)) (hr : RateBound g I)
    {p q : M} {z : Space M.dim} (hz : z ∈ region I p) (hp : 0 < radius d q p z)
    {O : Set M} (ho : IsOpen O) (hx : (Sobolev.chart p).symm z.2 ∈ O) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 z, δ < radius d q p w ∧
      ∀ c : UnitSegment (g (time w)) q ((Sobolev.chart p).symm w.2) (radius d q p w),
        ∀ s ∈ Icc (radius d q p w - δ) (radius d q p w), c.curve s ∈ O := by
  let x := (Sobolev.chart p).symm z.2
  have ht := hd _ (interior_subset hz.1)
  obtain ⟨ε,hε,hball⟩ := ht.ball ho hx
  obtain ⟨W,hw,B,hB,hgrowth⟩ := local_growth hf hd hr (t := time z) hz.1
  let δ := min (ε/5) (radius d q p z / 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hU := (regular hb hf p).1.mem_nhds hz
  have hcont (y : M) := (radius_lipschitz hb hf hd hr y p).continuousOn.continuousAt hU
  have hx0 : radius d x p z = 0 := by
    change d (time z) x x = 0
    obtain ⟨S,m,_,_,_,_,_,_,he⟩ := ht
    rw [he]
    exact lengthDistance_self m x
  have hsmall : ∀ᶠ w in 𝓝 z, B * dist (time z) (time w) < 1 := by
    have h : Continuous (fun w : Space M.dim => B * dist (time z) (time w)) :=
      continuous_const.mul (continuous_const.dist (timeMap M.dim).continuous)
    exact h.continuousAt (gt_mem_nhds (by simp))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hU, (timeMap M.dim).continuous.continuousAt hw, hsmall,
    hcont x (gt_mem_nhds (hx0.trans_lt hδ)),
    hcont q (lt_mem_nhds (show δ < radius d q p z from
      (min_le_right _ _).trans_lt (half_lt_self hp)))] with w hwu hww hs hnear hl
  refine ⟨hl,?_⟩
  intro c s h
  have hdw := hd _ (interior_subset hwu.1)
  have htail := (c.split hdw rfl ⟨(sub_nonneg.mpr (le_of_lt hl)).trans h.1,h.2⟩).2
  have hdist := hdw.triangle x ((Sobolev.chart p).symm w.2) (c.curve s)
  rw [hdw.comm ((Sobolev.chart p).symm w.2) (c.curve s), htail] at hdist
  change d (time w) x ((Sobolev.chart p).symm w.2) < δ at hnear
  apply hball
  refine (hgrowth _ hww _ (mem_of_mem_nhds hw) x (c.curve s)).trans_lt ?_
  have hle : d (time w) x (c.curve s) ≤ 2 * δ := by linarith [h.1]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity))
  change (1 + B * dist (time z) (time w)) * (2 * δ) < ε
  nlinarith [show δ ≤ ε/5 from min_le_left _ _, mul_lt_mul_of_pos_right hs hδ]

end Minimizers

section Energy
open P202.CurveData
open P202.Geometry.PiecewiseCurves (speed_integrable squared_speed_integrable)
variable {a b : ℝ} (γ : PiecewiseC1Curve M.presentation a b)

def pathVelocity (s : ℝ) : Tangent M (γ s) :=
  (Atlas.tangentEquiv M (γ s)).symm (velocity M.presentation γ s)

def pathRicci (g : RiemannianMetric M) (s : ℝ) :=
  ricci g (γ s) (pathVelocity γ s) (pathVelocity γ s)

theorem path_speed_sq (g : RiemannianMetric M) (s : ℝ) :
    P202.CurveData.speed (Transport.metric g) γ s ^ 2 =
      g.g (γ s) (pathVelocity γ s) (pathVelocity γ s) :=
  P202.Geometry.SmoothMetrics.tangentNorm_sq (Transport.metric g) _ _

theorem energy_time_derivative {t : ℝ} (ht : t ∈ interior I)
    (hf : IsFlow g I) (hr : RateBound g I) :
    IntervalIntegrable (pathRicci γ (g t)) volume a b ∧
    HasDerivAt (fun r => energy (Transport.metric (g r)) γ)
      (∫ s in a..b, -pathRicci γ (g t) s) t := by
  let F := fun r s => P202.CurveData.speed (Transport.metric (g r)) γ s ^ 2
  let F' := fun r s => -2 * pathRicci γ (g r) s
  have hder (s r : ℝ) (h : r ∈ interior I) : HasDerivAt (fun y => F y s) (F' r s) r := by
    simp only [F, path_speed_sq]
    exact (hf.2 _ (interior_subset h) _ _ _).hasDerivAt (mem_interior_iff_mem_nhds.mp h)
  have hi (r) : IntervalIntegrable (F r) volume a b := squared_speed_integrable _ γ
  have hm (r) : AEStronglyMeasurable (F r) (volume.restrict (uIoc a b)) :=
    (intervalIntegrable_iff.mp (hi r)).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (F' t) (volume.restrict (uIoc a b)) := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] t)
      (f := fun r s => (F r s - F t s)/(r-t))
    · intro r
      simp only [div_eq_mul_inv]
      exact ((hm r).sub (hm t)).mul aestronglyMeasurable_const
    · filter_upwards with s
      apply (hder s t ht).tendsto_slope.congr
      intro y
      exact slope_def_field (fun y => F y s) t y
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds ht)
  obtain ⟨A,ha,hA⟩ := hr _ (hsub.trans interior_subset) (isCompact_closedBall t ε)
  let W := Metric.closedBall t ε ∩ {r | A * dist r t < 1/2}
  have hw : W ∈ 𝓝 t := by
    apply inter_mem (Metric.closedBall_mem_nhds _ hε)
    exact (continuous_const.mul (continuous_id.dist (continuous_const (y := t)))).continuousAt
      (gt_mem_nhds (by simp : A * dist t t < 1/2))
  have hbound (s r : ℝ) (h : r ∈ W) : ‖F' r s‖ ≤ (A*2) * F t s := by
    have hu : uIcc r t ⊆ Metric.closedBall t ε := by
      rw [Real.closedBall_eq_Icc]
      exact uIcc_subset_Icc (by rw [← Real.closedBall_eq_Icc]; exact h.1)
        (by rw [← Real.closedBall_eq_Icc]; exact Metric.mem_closedBall_self hε.le)
    have hg := metric_growth hf (hu.trans hsub) ha (le_of_lt h.2)
      (fun _ h' => hA _ (hu h')) (γ s) (pathVelocity γ s)
    have hp : 0 ≤ F t s := sq_nonneg _
    have hl : F r s ≤ 2 * F t s := by
      simp only [F, path_speed_sq] at hp ⊢
      exact hg.trans (mul_le_mul_of_nonneg_right
        (by linarith [show A * dist r t < 1/2 from h.2]) hp)
    rw [Real.norm_eq_abs, mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hl ha)
    rw [show F r s = _ from path_speed_sq γ (g r) s]
    exact hA r h.1 (γ s) (pathVelocity γ s)
  have H := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun s => A*2*F t s)
    hw (Eventually.of_forall hm) (hi t) hm'
    (Eventually.of_forall (fun s _ => hbound s)) ((hi t).const_mul _)
    (Eventually.of_forall (fun s _ r h => hder s r (hsub h.1))))
  constructor
  · have hi' := H.1.const_mul ((-2:ℝ)⁻¹)
    simpa [F', ← mul_assoc] using hi'
  apply (H.2.const_mul (1/2)).congr_deriv
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [F']
  ring

theorem length_le_action (g : RiemannianMetric M) :
    P202.CurveData.length (Transport.metric g) γ ≤
      energy (Transport.metric g) γ + (b-a)/2 := by
  let f := P202.CurveData.speed (Transport.metric g) γ
  have h : (∫ s in a..b, f s) ≤ ∫ s in a..b, (1/2:ℝ) * (f s)^2 + 1/2 := by
    apply intervalIntegral.integral_mono_on γ.ordered (speed_integrable _ γ)
      (((squared_speed_integrable _ γ).const_mul _).add intervalIntegrable_const)
    intro s _
    nlinarith [sq_nonneg (f s - 1)]
  rw [intervalIntegral.integral_add ((squared_speed_integrable (Transport.metric g) γ).const_mul _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, mul_one_div] at h
  exact h

theorem unit_action (g : RiemannianMetric M)
    (hu : ∀ s ∈ Icc a b, P202.CurveData.speed (Transport.metric g) γ s = 1) :
    energy (Transport.metric g) γ + (b-a)/2 = b-a := by
  have h : (∫ s in a..b, P202.CurveData.speed (Transport.metric g) γ s ^ 2) =
      ∫ _ in a..b, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le γ.ordered]
    intro s hs
    simp [hu s hs]
  unfold energy
  rw [h, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem distance_time_variation {t : ℝ} (ht : t ∈ interior I)
    (hf : IsFlow g I) (hr : RateBound g I) {r : ℝ → ℝ} (hdr : DifferentiableAt ℝ r t)
    (hu : ∀ s ∈ Icc a b, P202.CurveData.speed (Transport.metric (g t)) γ s = 1)
    (hmin : r t = b-a)
    (hupper : ∀ᶠ τ in 𝓝 t, r τ ≤ P202.CurveData.length (Transport.metric (g τ)) γ) :
    deriv r t = ∫ s in a..b, -pathRicci γ (g t) s := by
  have hm : IsLocalMin (fun τ => energy (Transport.metric (g τ)) γ + (b-a)/2 - r τ) t := by
    filter_upwards [hupper] with τ hτ
    rw [unit_action γ _ hu, hmin, sub_self]
    exact sub_nonneg.mpr (hτ.trans (length_le_action γ _))
  have hd := ((energy_time_derivative γ ht hf hr).2.add_const ((b-a)/2)).sub hdr.hasDerivAt
  exact (sub_eq_zero.mp (hd.deriv.symm.trans hm.deriv_eq_zero)).symm

end Energy

section ChartAction
open Support.AtlasComparison
open P202.CurveData P202.Geometry.PiecewiseCurves

open Specs.IndexGeometry.GEO12.TerminalActionBound (Q move)

theorem kinetic_eq (p : M) (τ : V 1) {γ : ℝ → M} {t : ℝ}
    (hx : γ t ∈ (Sobolev.chart p).source)
    (hv : P202.CurveData.HasVelocityAt M.presentation γ t (P202.CurveData.velocity M.presentation γ t))
    {v : Model M} (h : HasDerivAt (fun s => Sobolev.chart p (γ s)) v t) :
    Q (matrix g p) (τ,Sobolev.chart p (γ t)) v =
      (g (τ 0)).g (γ t)
        ((Atlas.tangentEquiv M (γ t)).symm (P202.CurveData.velocity M.presentation γ t))
        ((Atlas.tangentEquiv M (γ t)).symm (P202.CurveData.velocity M.presentation γ t)) := by
  rw [coordinate_velocity p hx hv h]
  simp only [Q, matrix, of_apply, time, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, (g (τ 0)).symm,
    mul_comm, mul_left_comm, mul_assoc]
  rw [(Sobolev.chart p).left_inv hx]

/-- Unit speed expressed by the quadratic form in the terminal chart. -/
theorem UnitSegment.chart_kinetic {x y : M} {b : ℝ} (τ : V 1)
    (u : UnitSegment (g (τ 0)) x y b) {p : M} {s : ℝ} (hs : s ∈ Icc 0 b)
    (hx : u.curve s ∈ (Sobolev.chart p).source) :
    Q (matrix g p) (τ,Sobolev.chart p (u.curve s))
      (deriv (fun t => Sobolev.chart p (u.curve t)) s) = 1 := by
  have h := kinetic_eq (g := g) p τ hx (u.velocity s hs)
    ((u.chartC1 p s hs hx).differentiableAt (by simp)).hasDerivAt
  have hsq := P202.Geometry.SmoothMetrics.tangentNorm_sq
    (Transport.metric (g (τ 0))) (u.curve s) (P202.CurveData.velocity M.presentation u.curve s)
  rw [u.unit s hs,one_pow] at hsq
  exact h.trans hsq.symm

theorem chart_action {d : M → M → ℝ} (p q : M) (τ : V 1)
    (hd : CompleteDistance (g (τ 0)) d) {a b : ℝ} (hab : a ≤ b)
    {c : ℝ → Model M} (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 c t)
    (hm : ∀ t ∈ Icc a b, c t ∈ (Sobolev.chart p).target) :
    d q ((Sobolev.chart p).symm (c b)) - d q ((Sobolev.chart p).symm (c a)) ≤
      (1/2:ℝ) * (∫ s in a..b, Q (matrix g p) (τ,c s) (deriv c s)) + (b-a)/2 := by
  let γ := fun s => (Sobolev.chart p).symm (c s)
  have hγ : ContinuousOn γ (Icc a b) :=
    (continuousOn_extChartAt_symm p).comp
      (show ContinuousOn c (Icc a b) from fun t ht => (hc t ht).continuousAt.continuousWithinAt) hm
  have hx (s : ℝ) (hs : s ∈ Icc a b) : γ s ∈ (Sobolev.chart p).source :=
    (Sobolev.chart p).map_target (hm s hs)
  have he (s : ℝ) (hs : s ∈ Icc a b) : Sobolev.chart p (γ s) = c s :=
    (Sobolev.chart p).right_inv (hm s hs)
  have hreg : P202.CurveData.CoordinateC1On M.presentation γ (Icc a b) := by
    intro t ht
    have hval (s : ℝ) (hs : s ∈ Icc a b) : (Atlas.chart M p (γ s)).val = c s :=
      (extValue M p _).symm.trans (he s hs)
    exact ⟨Atlas.chart M p,(Transport.index p).property,
      by simpa [Atlas.chart, Sobolev.chart] using hx t ht,
      c,hc t ht,(hval t ht).symm, (Eventually.mono (eventually_mem_nhdsWithin) hval)⟩
  let path : PiecewiseC1Curve M.presentation a b := {
    ordered := hab
    toFun := γ
    continuousOn := hγ
    pieces := 1
    node := ![a,b]
    monotone_node := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> exact hab
    first_node := rfl
    last_node := rfl
    regular := by intro i; fin_cases i; exact hreg }
  apply (hd.segment q path).trans
  apply (length_le_action path _).trans_eq
  unfold P202.CurveData.energy
  congr 2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(P202.CurveData.breakpoints path).finite_toSet.countable.ae_notMem volume,
    (show ∀ᵐ t : ℝ, t ≠ b from Measure.ae_ne volume b)] with t ht ht' hmem
  rw [uIoc_of_le hab] at hmem
  have hti : t ∈ Icc a b := Ioc_subset_Icc_self hmem
  have hv := hasVelocityAt_off_breakpoints path hti ht
  have hdt : HasDerivAt (fun s => Sobolev.chart p (γ s)) (deriv c t) t :=
    ((hc t hti).differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq
      (by filter_upwards [Icc_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 ht')] with s hs; exact he s hs)
  have hvel := kinetic_eq (g := g) p τ (hx t hti) hv hdt
  rw [he t hti] at hvel
  exact (path_speed_sq path (g (τ 0)) t).trans hvel.symm

def endAction (G : MetricField 1 n) (τ : V 1) (c : ℝ → V n) (a b : ℝ) (x : V n) :=
  a + ((1/2:ℝ) * (∫ s in a..b, Q G (τ, move c a b x s)
    (deriv c s + (1/(b-a)) • (x-c b))) + (b-a)/2)

theorem moveEnd_deriv {c : ℝ → V n} {a b s : ℝ} (x : V n) (hc : ContDiffAt ℝ 1 c s) :
    HasDerivAt (move c a b x) (deriv c s + (1/(b-a)) • (x-c b)) s :=
  ((hc.differentiableAt (by simp)).hasDerivAt).add
    ((((hasDerivAt_id' s).sub_const a).div_const (b-a)).smul_const (x-c b))

theorem endAction_touches {d : ℝ → M → M → ℝ} {q p : M} {z : Space M.dim}
    (hd : CompleteDistance (g (time z)) (d (time z))) (hz : z.2 ∈ (Sobolev.chart p).target)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (he : radius d q p z = b)
    (u : UnitSegment (g (time z)) q ((Sobolev.chart p).symm z.2) b)
    (hu : ∀ s ∈ Icc a b, u.curve s ∈ (Sobolev.chart p).source)
    (hm : ∀ᶠ x in 𝓝 z.2, ∀ s ∈ Icc a b,
      move (fun t => Sobolev.chart p (u.curve t)) a b x s ∈ (Sobolev.chart p).target) :
    touches (radius d q p) z (endAction (matrix g p) z.1
      (fun t => Sobolev.chart p (u.curve t)) a b) := by
  let c := fun t => Sobolev.chart p (u.curve t)
  have hb : c b = z.2 := by unfold c; rw [u.finish, (Sobolev.chart p).right_inv hz]
  have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha
  have hc (t) (h : t ∈ Icc a b) : ContDiffAt ℝ 1 c t :=
    u.chartC1 p t (hsub h) (hu t h)
  constructor
  · have hkin : ∀ s ∈ Icc a b, Q (matrix g p) (z.1,c s) (deriv c s) = 1 :=
      fun s hs => u.chart_kinetic (g := g) z.1 (hsub hs) (hu s hs)
    change endAction _ _ c a b z.2 = _
    rw [he]
    unfold endAction move
    simp only [hb, sub_self, smul_zero, add_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (by
      rw [uIcc_of_le hab.le]; exact hkin), intervalIntegral.integral_const, smul_eq_mul]
    ring
  · filter_upwards [hm] with x hx
    have hdif (s) (hs : s ∈ Icc a b) : ContDiffAt ℝ 1 (move c a b x) s := by
      unfold move
      have := hc s hs
      fun_prop
    have h := chart_action (g := g) p q z.1 hd hab.le hdif hx
    have h₁ : move c a b x a = c a := by simp [move]
    have h₂ : move c a b x b = x := by simp [move, div_self (sub_pos.mpr hab).ne']
    have h₃ : (Sobolev.chart p).symm (c a) = u.curve a :=
      (Sobolev.chart p).left_inv (hu a (left_mem_Icc.mpr hab.le))
    rw [h₁,h₂,h₃,(u.split hd he ⟨ha,hab.le⟩).1] at h
    apply (sub_le_iff_le_add'.mp h).trans_eq
    change _ = endAction _ _ c a b x
    unfold endAction
    congr 3
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro s hs
    dsimp only
    rw [(moveEnd_deriv (a := a) (b := b) x (hc s hs)).deriv]

/-- Near a point away from the pole, all minimizers have a final portion
of the same positive length inside a fixed compact coordinate ball. The
quadratic upper bounds for their varied actions give uniform supports. -/
theorem uniform_supports [ConnectedSpace M] {d : ℝ → M → M → ℝ}
    (hb : M.model.boundary M = ∅) (hf : IsFlow g I)
    (hd : ∀ t ∈ I, CompleteDistance (g t) (d t)) (hr : RateBound g I)
    (q p : M) :
    let r := radius d q p
    let W := region I p ∩ {z | 0 < r z}
    ∀ z ∈ W, ∃ V ∈ 𝓝 z, ∃ C : ℝ, ∀ w ∈ V ∩ W,
      ∃ f, touches r w f ∧ ∀ᶠ x in 𝓝 w.2,
        ContDiffAt ℝ ∞ f x ∧ ∀ i j, |dx (fun y => dx f y j) x i| ≤ C := by
  intro r W z hz
  obtain ⟨ρ,hρ,_,hbound⟩ := TerminalActionBound.bound
    (region I p) (matrix g p) (regular hb hf p) z hz.1
  let O := (Sobolev.chart p).source ∩ (Sobolev.chart p) ⁻¹' Metric.ball z.2 ρ
  have ho : IsOpen O := (continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) Metric.isOpen_ball
  have hx : (Sobolev.chart p).symm z.2 ∈ O := by
    refine ⟨(Sobolev.chart p).map_target hz.1.2, ?_⟩
    rw [mem_preimage, (Sobolev.chart p).right_inv hz.1.2]
    exact Metric.mem_ball_self hρ
  obtain ⟨δ,hδ,hstay⟩ := terminal_chart hb hf hd hr hz.1 hz.2 ho hx
  obtain ⟨C,hC⟩ := hbound δ hδ
  have ht : ∀ᶠ w in 𝓝 z, w.1 ∈ Metric.ball z.1 ρ :=
    continuous_fst.continuousAt (Metric.ball_mem_nhds _ hρ)
  refine ⟨_,ht.and hstay,C,?_⟩
  rintro w ⟨⟨hτ,hδw,hwO⟩,hw,hpos⟩
  let b := r w
  let a := b-δ
  have hab : a < b := sub_lt_self _ hδ
  have ha : 0 ≤ a := sub_nonneg.mpr (le_of_lt hδw)
  have hdw := hd _ (interior_subset hw.1)
  obtain ⟨u⟩ := hdw.segment_exists (x := q) (y := (Sobolev.chart p).symm w.2)
    (l := b) hpos rfl
  let c := fun t => Sobolev.chart p (u.curve t)
  have hend : c b = w.2 := by unfold c; rw [u.finish, (Sobolev.chart p).right_inv hw.2]
  have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha
  have hsrc (s) (hs : s ∈ Icc a b) : u.curve s ∈ (Sobolev.chart p).source :=
    (hwO u s hs).1
  have hc (s) (hs : s ∈ Icc a b) : ContDiffAt ℝ 1 c s :=
    u.chartC1 p s (hsub hs) (hsrc s hs)
  have hball (s) (hs : s ∈ Icc a b) : (w.1,c s) ∈ Metric.closedBall z ρ := by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le (Metric.mem_ball.mp hτ).le (Metric.mem_ball.mp (hwO u s hs).2).le
  have hkin (s) (hs : s ∈ Icc a b) : Q (matrix g p) (w.1,c s) (deriv c s) = 1 :=
    u.chart_kinetic (g := g) w.1 (hsub hs) (hsrc s hs)
  obtain ⟨hm,f,hf0,hf'⟩ := hC w.1 a b hab (sub_sub_cancel b δ) c hc hball hkin
  change ∀ᶠ x in 𝓝 (c b), ContDiffAt ℝ ∞ f x ∧
    (∀ i j, |dx (fun y => dx f y j) x i| ≤ C) ∧ endAction (matrix g p) w.1 c a b x ≤ f x at hf'
  rw [hend] at hm hf0 hf'
  have htouch := endAction_touches (g := g) (d := d) (z := w) (p := p) (q := q)
    hdw hw.2 ha hab rfl u hsrc (hm.mono fun _ hx s hs => (hx s hs).2)
  exact ⟨f,⟨hf0,(htouch.2.and hf').mono fun _ h => h.1.trans h.2.2.2⟩,
    hf'.mono fun _ h => ⟨h.1,h.2.1⟩⟩

end ChartAction
def distAt (d : ℝ → M → M → ℝ) (q x : M) (t : ℝ) := d t q x

theorem time_slice {d : ℝ → M → M → ℝ} {q p : M} {z : Space M.dim}
    (hu : DifferentiableAt ℝ (radius d q p) z) :
    HasDerivAt (distAt d q ((Sobolev.chart p).symm z.2)) (dt (radius d q p) z) (time z) := by
  let line := fun t => z + (t-time z) • (e 0, (0 : V M.dim))
  have hl : HasDerivAt line (e 0,0) (time z) := by
    simpa only [one_smul] using ((((hasDerivAt_id' (time z)).sub_const
      (time z)).smul_const (e 0,(0 : V M.dim))).const_add z)
  have h0 : line (time z) = z := by simp [line]
  have hf : DifferentiableAt ℝ (radius d q p) (line (time z)) := by rw [h0]; exact hu
  have h := hf.hasFDerivAt.comp_hasDerivAt (time z) hl
  rw [h0] at h
  have he : radius d q p ∘ line = distAt d q ((Sobolev.chart p).symm z.2) := by
    funext t
    simp [Function.comp_def, radius, distAt, line, time, e]
  rw [he] at h
  exact h

theorem minimizing_time {d : ℝ → M → M → ℝ} (hf : IsFlow g I)
    (hd : ∀ t ∈ I, CompleteDistance (g t) (d t)) (hk : StripBound g I)
    {q p : M} {z : Space M.dim} (hz : z ∈ region I p)
    (hu : DifferentiableAt ℝ (radius d q p) z)
    {l : ℝ} (γ : P202.CurveData.PiecewiseC1Curve M.presentation 0 l)
    (hstart : γ 0 = q) (hend : γ l = (Sobolev.chart p).symm z.2)
    (hunit : ∀ s ∈ Icc 0 l, P202.CurveData.speed (Transport.metric (g (time z))) γ s = 1)
    (hlen : radius d q p z = l) :
    dt (radius d q p) z = ∫ s in (0:ℝ)..l, -pathRicci γ (g (time z)) s := by
  rw [← (time_slice hu).deriv]
  apply distance_time_variation γ hz.1 hf (rate_of_strip hk) (time_slice hu).differentiableAt hunit
  · rw [sub_zero]; exact hlen
  filter_upwards [mem_interior_iff_mem_nhds.mp hz.1] with τ hτ
  change d τ q ((Sobolev.chart p).symm z.2) ≤ _
  rw [(hd τ hτ).native]
  exact csInf_le (P202.Geometry.LengthDistance.pathLengths_bddBelow _ _ _)
    ⟨0,l,γ,hstart,hend,rfl⟩

/-- A purely spatial index estimate. Using energy plus half the parameter
length permits the same linear ramp in all n directions, radial included. -/
def IndexSupport (g : ℝ → RiemannianMetric M) (d : ℝ → M → M → ℝ)
    (q p : M) (z : Space M.dim) (a : ℝ) :=
  let r := radius d q p
  let l := r z
  ∃ γ : P202.CurveData.PiecewiseC1Curve M.presentation 0 l,
    γ 0 = q ∧ γ l = (Sobolev.chart p).symm z.2 ∧
    (∀ s ∈ Icc 0 l, P202.CurveData.speed (Transport.metric (g (time z))) γ s = 1) ∧
    let R := pathRicci γ (g (time z))
    ∃ f, touches r z f ∧ ContDiffAt ℝ ∞ f z.2 ∧
      traceHess (matrix g p) f z ≤
        (∫ s in (0:ℝ)..a, (M.dim:ℝ)/a^2 - (s/a)^2 * R s) + (∫ s in a..l, -R s)

theorem trace_from_index {d : ℝ → M → M → ℝ} (hf : IsFlow g I)
    (hd : ∀ t ∈ I, CompleteDistance (g t) (d t)) (hk : StripBound g I)
    {q p : M} {z : Space M.dim} (hz : z ∈ region I p)
    (hu : DifferentiableAt ℝ (radius d q p) z)
    {a : ℝ} (ha : 0 < a) (hal : a ≤ radius d q p z)
    (hs : IndexSupport g d q p z a) :
    ∃ f, touches (radius d q p) z f ∧ ContDiffAt ℝ ∞ f z.2 ∧
      traceHess (matrix g p) f z ≤ dt (radius d q p) z -
        -((M.dim:ℝ)+1) * (1/a + a * supRm g (time z)) := by
  obtain ⟨γ,hstart,hend,hunit,f,ht,hsm,htr⟩ := hs
  refine ⟨f,ht,hsm,htr.trans ?_⟩
  have hcont := (energy_time_derivative γ hz.1 hf (rate_of_strip hk)).1
  have he := minimizing_time hf hd hk hz hu γ hstart hend hunit rfl
  rw [he, neg_mul, sub_neg_eq_add]
  obtain ⟨K,hK⟩ := hk {time z} (singleton_subset_iff.mpr (interior_subset hz.1)) isCompact_singleton
  have hb : BddAbove (range (rmNorm (g (time z)))) :=
    ⟨K,forall_mem_range.mpr (hK _ (mem_singleton _))⟩
  have hnonneg : 0 ≤ supRm g (time z) :=
    (Real.sqrt_nonneg _).trans (le_ciSup hb q)
  have hbound (s : ℝ) (h : s ∈ Icc 0 a) :
      pathRicci γ (g (time z)) s ≤ ((M.dim:ℝ)+1) * supRm g (time z) := by
    have hh := path_speed_sq γ (g (time z)) s
    rw [hunit s ⟨h.1,h.2.trans hal⟩, one_pow] at hh
    apply (le_abs_self _).trans
    apply (ricci_bound _ _ _).trans
    rw [← hh, one_mul]
    exact mul_le_mul (by linarith) (le_ciSup hb _) (Real.sqrt_nonneg _) (by positivity)
  simpa only [add_sub_cancel_right] using
    index_error ha hal (n := (M.dim:ℝ)+1) (by simp) hnonneg hcont hbound

/-- The two support families play different roles in the distributional argument.
The uniform bound can use perturbations on a terminal segment alone. -/
def EndpointVariations : Prop :=
  ∀ (M : Manifold) [ConnectedSpace M], M.model.boundary M = ∅ →
  ∀ (g : ℝ → RiemannianMetric M) (I : Set ℝ) (d : ℝ → M → M → ℝ),
  Convex ℝ I → IsFlow g I → (∀ t ∈ I, CompleteDistance (g t) (d t)) →
  StripBound g I → ∀ q p : M,
  let r := radius d q p
  let W := region I p ∩ {z | 0 < r z}
  (∀ z ∈ W, ∃ V ∈ 𝓝 z, ∃ C : ℝ, ∀ w ∈ V ∩ W,
    ∃ f, touches r w f ∧ ∀ᶠ x in 𝓝 w.2,
      ContDiffAt ℝ ∞ f x ∧ ∀ i j, |dx (fun y => dx f y j) x i| ≤ C) ∧
  ∀ z ∈ W, ∀ a : ℝ, 0 < a → a ≤ r z → IndexSupport g d q p z a

theorem comparison_of_endpoint_variations (h : EndpointVariations) :
    Specs.IndexGeometry.GEO12.DistanceCutoff.comparison := by
  apply comparison_of_supports (C := fun n => (n:ℝ)+1) (fun _ => by positivity)
  intro M inst hb g I d hi hf hd hk q p U G r a _ ha
  obtain ⟨hlocal,hindex⟩ := h M hb g I d hi hf hd hk q p
  refine ⟨hlocal,?_⟩
  have hg := regular hb hf p
  have hr := radius_lipschitz hb hf hd (rate_of_strip hk) q p
  let W := U ∩ {z | 0 < r z}
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (hg.1.mem_nhds hz.1)
      ((hr.continuousOn.continuousAt (hg.1.mem_nhds hz.1)) (lt_mem_nhds hz.2))
  filter_upwards [ae_restrict_mem ho.measurableSet, ae_diff ho (hr.mono inter_subset_left)]
    with z hz hdz
  have hp : 0 < min (a (time z)) (r z) := lt_min (ha _ hz.1.1) hz.2
  exact trace_from_index hf hd hk hz.1 hdz hp (min_le_right _ _)
    (hindex _ hz _ hp (min_le_right _ _))

theorem endpoint_variations : EndpointVariations := by
  intro M inst hb g I d _ hf hd hk q p r W
  refine ⟨uniform_supports hb hf hd (rate_of_strip hk) q p, ?_⟩
  intro z hz a ha hal
  exact Support.spatialIndexBridge hb g d q p z hz.1.2
    (hd _ (interior_subset hz.1.1)) a ha hal

/-- Distributional distance comparison and the two cutoff estimates,
with dimension constant `n + 1`. -/
theorem comparison : Specs.IndexGeometry.GEO12.DistanceCutoff.comparison :=
  comparison_of_endpoint_variations endpoint_variations

end IndexGeometry.GEO12.DistanceCutoff
