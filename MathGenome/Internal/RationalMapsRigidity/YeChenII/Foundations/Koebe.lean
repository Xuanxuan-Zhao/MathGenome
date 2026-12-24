import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Quarter
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set Filter Metric
open scoped Topology
open D12Complex (DiskPhi DiskPhiInv)

namespace YeChenII

def NormalizedUnivalent : KoebeSpec.NormalizedUnivalent_type := KoebeSpec.NormalizedUnivalent

private abbrev U := DiskSpec.unitDisk

private theorem mem_unit {z : ℂ} : z ∈ U ↔ ‖z‖ < 1 := mem_ball_zero_iff

private theorem unit_open : IsOpen U := isOpen_ball

private theorem zero_unit : (0 : ℂ) ∈ U := mem_unit.mpr (by simp)

private theorem ball_domain {a : ℂ} {R : ℝ} (hR : 0 < R) :
    DiskSpec.IsDomain (ball a R) :=
  ⟨⟨a, mem_ball_self hR⟩, isOpen_ball, (convex_ball a R).isPreconnected⟩

private theorem univalent_deriv_ne {a z : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hf : DiskSpec.UnivalentOn (ball a R) f) (hz : z ∈ ball a R) :
    deriv f z ≠ 0 :=
  D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
    _ _ (ball_domain hR) hf.1 hf.2 _ hz

private theorem deriv_holomorphic {f : ℂ → ℂ} {V : Set ℂ}
    (hf : DiskSpec.HolomorphicOn V f) : DiskSpec.HolomorphicOn V (deriv f) := by
  have hd : DifferentiableOn ℂ f V := fun x hx => (hf.2 x hx).differentiableWithinAt
  exact ⟨hf.1, fun _ hz => (hd.deriv hf.1).differentiableAt (hf.1.mem_nhds hz)⟩

private theorem deriv_two (f : ℂ → ℂ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]

private theorem phiInv_deriv {a w : ℂ} (h : 1 + star a * w ≠ 0) :
    HasDerivAt (DiskPhiInv a) ((1 - star a * a) / (1 + star a * w)^2) w := by
  have h₁ := (hasDerivAt_id w).const_add a
  have h₂ := ((hasDerivAt_id w).const_mul (star a)).const_add 1
  convert h₁.div h₂ h using 1
  · ext v
    simp [DiskPhiInv, add_comm]
  · simp only [id_eq]
    ring

private theorem phiInv_deriv_deriv (a : ℂ) :
    HasDerivAt (deriv (DiskPhiInv a)) (-2 * star a * (1 - star a * a)) 0 := by
  have hden : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), 1 + star a * w ≠ 0 :=
    (show Continuous (fun w : ℂ => 1 + star a * w) by fun_prop).continuousAt.eventually_ne
      (by simp)
  have h := (((hasDerivAt_id (0 : ℂ)).const_mul (star a)).const_add 1).pow 2
  have h' := (hasDerivAt_const (0 : ℂ) (1 - star a * a)).div h (by simp)
  apply (show HasDerivAt (fun w : ℂ => (1 - star a * a) / (1 + star a * w)^2)
      (-2 * star a * (1 - star a * a)) 0 by
        convert h' using 1
        · rfl
        · simp
          ring).congr_of_eventuallyEq
  filter_upwards [hden] with w hw
  exact (phiInv_deriv hw).deriv

private theorem normalized_recenter {f : ℂ → ℂ} (hf : DiskSpec.UnivalentOn U f)
    {a : ℂ} (ha : a ∈ U) :
    let k : ℂ := 1 - star a * a
    let g := fun w => (f (DiskPhiInv a w) - f a) / (k * deriv f a)
    NormalizedUnivalent g ∧
      iteratedDeriv 2 g 0 / 2 = k * (iteratedDeriv 2 f a / (2 * deriv f a)) - star a := by
  dsimp only
  let k : ℂ := 1 - star a * a
  have hkreal : k = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    simp [k, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  have hp : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a, mem_unit.mp ha]
  have hk : k ≠ 0 := hkreal ▸ Complex.ofReal_ne_zero.mpr hp.ne'
  have hdf : deriv f a ≠ 0 := univalent_deriv_ne zero_lt_one hf ha
  have hn := mul_ne_zero hk hdf
  obtain ⟨hpair, _, hzero⟩ := diskAutomorphism_normalized a ha
  let g := fun w => (f (DiskPhiInv a w) - f a) / (k * deriv f a)
  have hdg : ∀ w ∈ U, HasDerivAt g
      (deriv f (DiskPhiInv a w) * deriv (DiskPhiInv a) w / (k * deriv f a)) w := by
    intro w hw
    exact ((((hf.1.2 _ (hpair.2.2.2.1 hw)).hasDerivAt.comp w
      (hpair.2.1.2 _ hw).hasDerivAt).sub_const _).div_const _)
  have hp0 : HasDerivAt (DiskPhiInv a) k 0 := by simpa [k] using
    (phiInv_deriv (a := a) (w := 0) (by simp))
  change NormalizedUnivalent g ∧ _
  refine ⟨⟨⟨⟨unit_open, fun w hw => (hdg w hw).differentiableAt⟩, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    apply hpair.2.2.2.2.2.injOn hx hy
    apply hf.2 (hpair.2.2.2.1 hx) (hpair.2.2.2.1 hy)
    change (_ - _) / (k * deriv f a) = (_ - _) / (k * deriv f a) at hxy
    exact sub_left_injective ((div_left_inj' hn).mp hxy)
  · simp [g, hzero]
  · rw [(hdg _ zero_unit).deriv, hzero, hp0.deriv, mul_comm (deriv f a), div_self hn]
  · rw [deriv_two, deriv_two]
    have hcomp := ((deriv_holomorphic hf.1).2 a ha).hasDerivAt
    have hdcomp : HasDerivAt (fun w => deriv f (DiskPhiInv a w))
        (deriv (deriv f) a * k) 0 := by
      exact (show HasDerivAt (deriv f) (deriv (deriv f) a) (DiskPhiInv a 0) by
        rwa [hzero]).comp 0 hp0
    have hd := ((hdcomp.mul (phiInv_deriv_deriv a)).div_const (k * deriv f a))
    have he : (fun w => deriv f (DiskPhiInv a w) * deriv (DiskPhiInv a) w /
        (k * deriv f a)) =ᶠ[𝓝 (0 : ℂ)] deriv g := by
      filter_upwards [unit_open.mem_nhds zero_unit] with w hw
      exact (hdg w hw).deriv.symm
    rw [(hd.congr_of_eventuallyEq he.symm).deriv, hzero, hp0.deriv]
    change _ / (k * deriv f a) / 2 =
      k * (deriv (deriv f) a / (2 * deriv f a)) - star a
    field_simp
    ring

theorem koebePreSchwarzian : KoebeSpec.koebePreSchwarzian_type := by
  intro f hf z hz
  obtain ⟨hg, hcoeff⟩ := normalized_recenter hf.1 hz
  have hb := secondCoefficient_bound _ hg.1 hg.2.1 hg.2.2
  rw [hcoeff] at hb
  simpa [Complex.sq_norm, Complex.normSq_eq_conj_mul_self] using hb

private theorem real_deriv_norm {q : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hq : HasDerivAt q v t) (hne : q t ≠ 0) :
    HasDerivAt (fun x => ‖q x‖) ((v * star (q t)).re / ‖q t‖) t := by
  have hp : 0 < ‖q t‖ := norm_pos_iff.mpr hne
  have h := (Real.hasDerivAt_sqrt (show ‖q t‖ ^ 2 ≠ 0 by positivity)).comp t hq.norm_sq
  convert h using 1
  · ext x
    rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sqrt_sq (norm_nonneg _), real_inner_eq_re_inner (𝕜 := ℂ)]
    change (v * star (q t)).re / ‖q t‖ = (1 / (2 * ‖q t‖)) * (2 * (v * star (q t)).re)
    field_simp

private theorem real_deriv_log_norm {q : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hq : HasDerivAt q v t) (hne : q t ≠ 0) :
    HasDerivAt (fun x => Real.log ‖q x‖) (v / q t).re t := by
  have hp := norm_pos_iff.mpr hne
  have h := (Real.hasDerivAt_log hp.ne').comp t (real_deriv_norm hq hne)
  convert h using 1
  · rfl
  · rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    change _ = ‖q t‖⁻¹ * ((v * (starRingEnd ℂ) (q t)).re / ‖q t‖)
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    field_simp
    ring

private theorem radial_deriv {f : ℂ → ℂ} {f' u : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' ((t : ℂ) * u)) :
    HasDerivAt (fun x : ℝ => f ((x : ℂ) * u)) (f' * u) t := by
  have h := hf.comp ((t : ℂ)) ((hasDerivAt_id (t : ℂ)).mul_const u)
  simpa only [one_mul, id_eq, Function.comp_apply] using h.comp_ofReal

private theorem radial_norm {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) * u‖ = t := by rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

private theorem radial_preSchwarzian {f : ℂ → ℂ} (hf : NormalizedUnivalent f)
    {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    let z := (t : ℂ) * u
    let D := (deriv (deriv f) z * u / deriv f z).re
    (2*t - 4) / (1-t^2) ≤ D ∧ D ≤ (2*t + 4) / (1-t^2) := by
  dsimp only
  let z := (t : ℂ) * u
  have hz : z ∈ U := mem_unit.mpr ((radial_norm hu ht.1).trans_lt ht.2)
  have hb := koebePreSchwarzian f hf z hz
  rw [deriv_two, show ‖z‖ = t from radial_norm hu ht.1] at hb
  have hu' : star u * u = 1 := by
    change (starRingEnd ℂ) u * u = 1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have him : (((((1 - t^2 : ℝ) : ℂ) * (deriv (deriv f) z / (2 * deriv f z))
      - star z) * u).re) = (1-t^2) *
        (deriv (deriv f) z * u / deriv f z).re / 2 - t := by
    rw [sub_mul, Complex.sub_re]
    have he : star z * u = (t : ℂ) := by
      simp only [z, star_mul, Complex.star_def, Complex.conj_ofReal]
      rw [mul_comm ((starRingEnd ℂ) u) (t : ℂ), mul_assoc]
      change (t : ℂ) * (star u * u) = (t : ℂ)
      rw [hu', mul_one]
    rw [he]
    have he' : (((1-t^2 : ℝ) : ℂ) * (deriv (deriv f) z / (2 * deriv f z)) * u) =
        (((1-t^2 : ℝ) : ℂ) * (deriv (deriv f) z * u / deriv f z)) / 2 := by ring
    rw [he', show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  have hab := Complex.abs_re_le_norm
    ((((1 - t^2 : ℝ) : ℂ) * (deriv (deriv f) z / (2 * deriv f z)) - star z) * u)
  rw [him, norm_mul, hu, mul_one] at hab
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hab.trans hb)
  have hp : 0 < 1-t^2 := by nlinarith [ht.1, ht.2]
  exact ⟨(div_le_iff₀ hp).mpr (by linarith), (le_div_iff₀ hp).mpr (by linarith)⟩

private theorem radial_log_control {f : ℂ → ℂ} (hf : NormalizedUnivalent f)
    {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Real.log (1-r) - 3 * Real.log (1+r) ≤ Real.log ‖deriv f ((r : ℂ)*u)‖ ∧
    Real.log ‖deriv f ((r : ℂ)*u)‖ ≤ Real.log (1+r) - 3 * Real.log (1-r) := by
  let L := fun t : ℝ => Real.log ‖deriv f ((t : ℂ)*u)‖
  let D := fun t : ℝ => (deriv (deriv f) ((t : ℂ)*u) * u / deriv f ((t : ℂ)*u)).re
  have hL : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt L (D t) t := by
    intro t ht
    have hz : (t : ℂ)*u ∈ U := mem_unit.mpr ((radial_norm hu ht.1).trans_lt ht.2)
    exact real_deriv_log_norm
      (radial_deriv ((deriv_holomorphic hf.1.1).2 _ hz).hasDerivAt)
      (univalent_deriv_ne zero_lt_one hf.1 hz)
  let A := fun t : ℝ => Real.log (1-t) - 3 * Real.log (1+t)
  let B := fun t : ℝ => Real.log (1+t) - 3 * Real.log (1-t)
  have hlogs : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivAt A ((2*t-4)/(1-t^2)) t ∧ HasDerivAt B ((2*t+4)/(1-t^2)) t := by
    intro t ht
    have hm : 0 < 1-t := sub_pos.mpr ht.2
    have hp : 0 < 1+t := by linarith [ht.1]
    have hg : 0 < 1-t^2 := by nlinarith [ht.1, ht.2]
    have h₁ := (Real.hasDerivAt_log hm.ne').comp t ((hasDerivAt_id t).const_sub 1)
    have h₂ := (Real.hasDerivAt_log hp.ne').comp t ((hasDerivAt_id t).const_add 1)
    constructor
    · convert h₁.sub (h₂.const_mul 3) using 1
      · ext x
        simp only [A, Pi.sub_apply, Function.comp_apply]
      · field_simp [hm.ne', hp.ne', hg.ne']
        ring
    · convert h₂.sub (h₁.const_mul 3) using 1
      · ext x
        simp only [B, Pi.sub_apply, Function.comp_apply]
      · field_simp [hm.ne', hp.ne', hg.ne']
        ring
  have hm₁ : MonotoneOn (L - A) (Ico (0 : ℝ) 1) := by
    have hd := fun t ht => (hL t ht).sub (hlogs t ht).1
    refine monotoneOn_of_deriv_nonneg (convex_Ico ..)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (radial_preSchwarzian hf hu (interior_subset ht)).1
  have hm₂ : MonotoneOn (B - L) (Ico (0 : ℝ) 1) := by
    have hd := fun t ht => (hlogs t ht).2.sub (hL t ht)
    refine monotoneOn_of_deriv_nonneg (convex_Ico ..)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (radial_preSchwarzian hf hu (interior_subset ht)).2
  have hlo := hm₁ (show (0 : ℝ) ∈ Ico 0 1 by simp) hr hr.1
  have hhi := hm₂ (show (0 : ℝ) ∈ Ico 0 1 by simp) hr hr.1
  simp only [Pi.sub_apply, L, A, B, sub_zero, add_zero, Real.log_one, mul_zero,
    Complex.ofReal_zero, zero_mul, hf.2.2, norm_one] at hlo hhi
  exact ⟨sub_nonneg.mp hlo, sub_nonneg.mp hhi⟩

private theorem radial_representation {z : ℂ} (hz : z ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (‖z‖ : ℂ) * u = z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hn]
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)]

theorem koebeDerivative : KoebeSpec.koebeDerivative_type := by
  intro f hf z hz
  by_cases hz0 : z = 0
  · subst z
    simp [hf.2.2]
  obtain ⟨u, hu, he⟩ := radial_representation hz0
  have h := radial_log_control hf hu (show ‖z‖ ∈ Ico (0 : ℝ) 1 from ⟨norm_nonneg _, mem_unit.mp hz⟩)
  rw [he] at h
  have hp : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_unit.mp hz)
  have hq : 0 < 1 + ‖z‖ := by positivity
  have hd := norm_pos_iff.mpr (univalent_deriv_ne zero_lt_one hf.1 hz)
  constructor
  · apply (Real.log_le_log_iff (by positivity) hd).mp
    rw [Real.log_div hp.ne' (pow_ne_zero _ hq.ne'), Real.log_pow]
    simpa using h.1
  · apply (Real.log_le_log_iff hd (by positivity)).mp
    rw [Real.log_div hq.ne' (pow_ne_zero _ hp.ne'), Real.log_pow]
    simpa using h.2

private theorem growth_primitive {t : ℝ} (h : 1 - t ≠ 0) :
    HasDerivAt (fun s : ℝ => s / (1-s)^2) ((1+t)/(1-t)^3) t := by
  convert (hasDerivAt_id t).div (((hasDerivAt_id t).const_sub 1).pow 2)
    (pow_ne_zero 2 h) using 1
  · rfl
  · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    field_simp [h]
    ring

private theorem lower_primitive {t : ℝ} (h : 1 + t ≠ 0) :
    HasDerivAt (fun s : ℝ => s / (1+s)^2) ((1-t)/(1+t)^3) t := by
  convert (hasDerivAt_id t).div (((hasDerivAt_id t).const_add 1).pow 2)
    (pow_ne_zero 2 h) using 1
  · rfl
  · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    field_simp [h]
    ring

private theorem koebe_growth_upper {f : ℂ → ℂ} (hf : NormalizedUnivalent f)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖)^2 := by
  by_cases hzero : z = 0
  · simp [hzero, hf.2.1]
  obtain ⟨u, hu, he⟩ := radial_representation hzero
  let r := ‖z‖
  have hr : r < 1 := mem_unit.mp hz
  have h0 : 0 ≤ r := norm_nonneg _
  have hmap : MapsTo (fun t : ℝ => (t : ℂ)*u) (Icc 0 r) U := fun t ht =>
    mem_unit.mpr ((radial_norm hu ht.1).trans_lt (ht.2.trans_lt hr))
  let d := fun t : ℝ => deriv f ((t : ℂ)*u) * u
  let b := fun t : ℝ => (1+t)/(1-t)^3
  have hdc : ContinuousOn (deriv f) U := fun w hw =>
    ((deriv_holomorphic hf.1.1).2 w hw).continuousAt.continuousWithinAt
  have hd : ContinuousOn d (Icc 0 r) :=
    (hdc.comp (by fun_prop) hmap).mul continuousOn_const
  have hb : ContinuousOn b (Icc 0 r) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun t ht => pow_ne_zero _ (sub_pos.mpr (ht.2.trans_lt hr)).ne'
  rw [← uIcc_of_le h0] at hd hb
  have e₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => radial_deriv (hf.1.1.2 _ (hmap (uIcc_of_le h0 ▸ ht))).hasDerivAt)
    hd.intervalIntegrable
  have e₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => growth_primitive (sub_pos.mpr ((uIcc_of_le h0 ▸ ht : t ∈ Icc 0 r).2.trans_lt hr)).ne')
    hb.intervalIntegrable
  simp only [Complex.ofReal_zero, zero_mul, hf.2.1, sub_zero] at e₁
  rw [show (r : ℂ) * u = z from he] at e₁
  simp only [zero_div, sub_zero] at e₂
  rw [← e₁, ← e₂]
  exact (intervalIntegral.norm_integral_le_integral_norm h0).trans
    (intervalIntegral.integral_mono_on h0 hd.norm.intervalIntegrable hb.intervalIntegrable
      (fun t ht => by
        rw [norm_mul, hu, mul_one]
        simpa only [radial_norm hu ht.1] using (koebeDerivative f hf _ (hmap ht)).2))

private theorem nearest_image_boundary {f : ℂ → ℂ} (hf : NormalizedUnivalent f)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ = r) :
    ∃ b : ℂ, b ∈ f '' closedBall 0 r ∧ b ∉ f '' ball 0 r ∧
      ‖b‖ ≤ ‖f z‖ ∧ ball 0 ‖b‖ ⊆ f '' ball 0 r := by
  let V := f '' ball (0 : ℂ) r
  have hK : closedBall (0 : ℂ) r ⊆ U := fun w hw =>
    mem_unit.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hr')
  have hsub : ball (0 : ℂ) r ⊆ U := ball_subset_closedBall.trans hK
  have hopen : IsOpen V :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_image_open _ _
      (ball_domain hr) ⟨isOpen_ball, fun w hw => hf.1.1.2 w (hsub hw)⟩ (hf.1.2.mono hsub)
  have hbc : f z ∈ Vᶜ := by
    rintro ⟨w, hw, he⟩
    have h := hf.1.2 (hsub hw) (mem_unit.mpr (hz.trans_lt hr')) he
    subst w
    exact (mem_ball_zero_iff.mp hw).ne hz
  obtain ⟨b, hbc', hb⟩ := hopen.isClosed_compl.exists_infDist_eq_dist ⟨f z, hbc⟩ 0
  rw [dist_zero_left] at hb
  have hmin : ∀ y ∈ Vᶜ, ‖b‖ ≤ ‖y‖ := fun y hy =>
    hb ▸ (dist_zero_left y ▸ infDist_le_dist_of_mem hy)
  have hball : ball (0 : ℂ) ‖b‖ ⊆ V := fun y hy => by
    by_contra h
    exact (not_lt_of_ge (hmin y h)) (mem_ball_zero_iff.mp hy)
  have hb0 : b ≠ 0 := fun he => hbc' (he ▸ hf.2.1 ▸ mem_image_of_mem f (mem_ball_self hr))
  have hcl : IsClosed (f '' closedBall (0 : ℂ) r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (fun w hw => (hf.1.1.2 w (hK hw)).continuousAt.continuousWithinAt)).isClosed
  have hballcl := closure_minimal (hball.trans (image_mono ball_subset_closedBall)) hcl
  refine ⟨b, hballcl ?_, hbc', hmin _ hbc, hball⟩
  rw [closure_ball _ (norm_ne_zero_iff.mpr hb0)]
  exact mem_closedBall_zero_iff.mpr le_rfl

private theorem koebe_growth_lower {f : ℂ → ℂ} (hf : NormalizedUnivalent f)
    {z : ℂ} (hz : z ∈ U) : ‖z‖ / (1 + ‖z‖)^2 ≤ ‖f z‖ := by
  by_cases hzero : z = 0
  · simp [hzero, hf.2.1]
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hzero
  have hr' : r < 1 := mem_unit.mp hz
  obtain ⟨b, ⟨w, hw, rfl⟩, hb_out, hb_le, hb_ball⟩ := nearest_image_boundary hf hr hr' rfl
  have hwr : ‖w‖ = r := le_antisymm (mem_closedBall_zero_iff.mp hw) (le_of_not_gt fun h =>
    hb_out (mem_image_of_mem f (mem_ball_zero_iff.mpr h)))
  have hwU : w ∈ U := mem_unit.mpr (hwr.trans_lt hr')
  have hbU : f w ∈ f '' U := mem_image_of_mem f hwU
  have hb0 : f w ≠ 0 := fun he => hb_out ⟨0, mem_ball_self hr, hf.2.1.trans he.symm⟩
  obtain ⟨g, hg, hg'⟩ :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse
      U f (ball_domain zero_lt_one) hf.1.1 hf.1.2
  let p := fun t : ℝ => (t : ℂ) * f w
  have hpath : MapsTo p (Icc 0 1) (f '' U) := by
    intro t ht
    rcases ht.2.lt_or_eq with h | rfl
    · exact image_mono (ball_subset_ball hr'.le) (hb_ball (mem_ball_zero_iff.mpr (by
        simp only [p, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hb0) h)))
    · simpa [p] using hbU
  let q := fun t : ℝ => g (p t)
  let P := fun s : ℝ => s / (1+s)^2
  have hq0 : q 0 = 0 := by
    simpa [q, p, hf.2.1] using hg.2.2.2.2.1 zero_unit
  have hq1 : q 1 = w := by simpa [q, p] using hg.2.2.2.2.1 hwU
  let H := fun t : ℝ => t * ‖f w‖ - P ‖q t‖
  have hcont : ContinuousOn H (Icc 0 1) := by
    have hgc : ContinuousOn g (f '' U) := fun x hx => (hg.2.1.2 x hx).continuousAt.continuousWithinAt
    have hqc : ContinuousOn q (Icc 0 1) := hgc.comp (by unfold p; fun_prop) hpath
    exact (continuous_id.mul continuous_const).continuousOn.sub
      (hqc.norm.div ((continuousOn_const.add hqc.norm).pow 2) (by intro t ht; positivity))
  have hd : ∀ t ∈ interior (Icc (0 : ℝ) 1), ∃ α : ℝ, 0 ≤ α ∧ HasDerivAt H α t := by
    intro t ht
    have ht' := interior_subset ht
    have hqt : q t ∈ U := hg.2.2.2.1 (hpath ht')
    have hqne : q t ≠ 0 := by
      intro he
      have hh := hg.2.2.2.2.2 (hpath ht')
      change f (q t) = p t at hh
      rw [he, hf.2.1] at hh
      exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (show t ∈ Ioo (0 : ℝ) 1 by simpa only [interior_Icc] using ht).1.ne') hb0) hh.symm
    let v := (1 / deriv f (q t)) * f w
    let d := (v * star (q t)).re / ‖q t‖
    have hv : HasDerivAt q v t := radial_deriv (hg' _ (hpath ht')).1
    have hdq := real_deriv_norm hv hqne
    have hD := (lower_primitive (show 1 + ‖q t‖ ≠ 0 by positivity)).comp t hdq
    have hd_le : d ≤ ‖v‖ := by
      apply (div_le_iff₀ (norm_pos_iff.mpr hqne)).mpr
      simpa only [norm_mul, norm_star] using Complex.re_le_norm (v * star (q t))
    let A := (1 - ‖q t‖) / (1 + ‖q t‖)^3
    have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr (mem_unit.mp hqt).le) (by positivity)
    have hvn : ‖v‖ = ‖f w‖ / ‖deriv f (q t)‖ := by
      simp [v, div_eq_mul_inv, mul_comm]
    have hdf : 0 < ‖deriv f (q t)‖ :=
      norm_pos_iff.mpr (univalent_deriv_ne zero_lt_one hf.1 hqt)
    have hbound : A * d ≤ ‖f w‖ := calc
      A * d ≤ A * ‖v‖ := mul_le_mul_of_nonneg_left hd_le hA
      _ = (A * ‖f w‖) / ‖deriv f (q t)‖ := by rw [hvn, mul_div_assoc]
      _ ≤ ‖f w‖ := (div_le_iff₀ hdf).mpr
        (by simpa only [mul_comm] using
          (mul_le_mul_of_nonneg_right (koebeDerivative f hf _ hqt).1 (norm_nonneg (f w))))
    refine ⟨‖f w‖ - A * d, sub_nonneg.mpr hbound, ?_⟩
    have hh := ((hasDerivAt_id t).mul_const ‖f w‖).sub hD
    rwa [one_mul] at hh
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hcont
    (fun t ht => ((hd t ht).choose_spec.2).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t ht).choose_spec.2.deriv]; exact (hd t ht).choose_spec.1)
  have hh := hm (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1) zero_le_one
  have hB : r / (1+r)^2 ≤ ‖f w‖ := by simpa [H, P, hq0, hq1, hwr, sub_nonneg] using hh
  exact hB.trans hb_le

theorem koebeGrowth : KoebeSpec.koebeGrowth_type :=
  fun _ hf _ hz => ⟨koebe_growth_lower hf hz, koebe_growth_upper hf hz⟩

private theorem normalized_affine {F : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DiskSpec.UnivalentOn (ball a R) F) :
    let T := fun z : ℂ => a + (R : ℂ) * z
    let f := fun z => (F (T z) - F a) / ((R : ℂ) * deriv F a)
    NormalizedUnivalent f ∧ ∀ z ∈ U, deriv f z = deriv F (T z) / deriv F a := by
  dsimp only
  let T := fun z : ℂ => a + (R : ℂ) * z
  let f := fun z => (F (T z) - F a) / ((R : ℂ) * deriv F a)
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have ha := univalent_deriv_ne hR hF (mem_ball_self hR)
  have hden := mul_ne_zero hRc ha
  have hT : MapsTo T U (ball a R) := fun z hz => by
    rw [mem_ball, dist_eq_norm]
    simpa [T, norm_mul, abs_of_pos hR] using
      (mul_lt_mul_of_pos_left (mem_unit.mp hz) hR)
  have hd : ∀ z ∈ U, HasDerivAt f (deriv F (T z) / deriv F a) z := by
    intro z hz
    have hT' : HasDerivAt T (R : ℂ) z := by
      simpa only [mul_one, T, id_eq] using (((hasDerivAt_id z).const_mul (R : ℂ)).const_add a)
    have hh := ((((hF.1.2 _ (hT hz)).hasDerivAt.comp z hT').sub_const (F a)).div_const
      ((R : ℂ) * deriv F a))
    have he : deriv F (T z) * (R : ℂ) / ((R : ℂ) * deriv F a) =
        deriv F (T z) / deriv F a := by field_simp
    rwa [he] at hh
  change NormalizedUnivalent f ∧ _
  refine ⟨⟨⟨⟨unit_open, fun z hz => (hd z hz).differentiableAt⟩, ?_⟩, ?_, ?_⟩,
    fun z hz => (hd z hz).deriv⟩
  · intro x hx y hy he
    have hxy := hF.2 (hT hx) (hT hy) (sub_left_injective ((div_left_inj' hden).mp he))
    exact mul_left_cancel₀ hRc (add_left_cancel hxy)
  · simp [f, T]
  · rw [(hd 0 zero_unit).deriv, show T 0 = a by simp [T], div_self ha]

private theorem derivative_bounds_on_subdisk {ρ R : ℝ} {a : ℂ} {F : ℂ → ℂ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hR : 0 < R) (hF : DiskSpec.UnivalentOn (ball a R) F)
    {z : ℂ} (hz : z ∈ closedBall a (ρ * R)) :
    ((1-ρ)/(1+ρ)^3) * ‖deriv F a‖ ≤ ‖deriv F z‖ ∧
    ‖deriv F z‖ ≤ ((1+ρ)/(1-ρ)^3) * ‖deriv F a‖ := by
  let v := (z-a) / (R : ℂ)
  have hv : ‖v‖ ≤ ρ := by
    rw [show ‖v‖ = dist z a / R by rw [dist_eq_norm, norm_div, Complex.norm_of_nonneg hR.le]]
    exact (div_le_iff₀ hR).mpr (by simpa [mul_comm] using mem_closedBall.mp hz)
  have hvU : v ∈ U := mem_unit.mpr (hv.trans_lt hρ')
  obtain ⟨hf, hdf⟩ := normalized_affine hR hF
  have h := koebeDerivative _ hf v hvU
  have he : a + (R : ℂ) * v = z := by
    dsimp [v]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]
    ring
  rw [hdf v hvU] at h
  dsimp only at h
  rw [he, show ‖deriv F z / deriv F a‖ = ‖deriv F z‖ / ‖deriv F a‖ from norm_div ..] at h
  have hda := norm_pos_iff.mpr (univalent_deriv_ne hR hF (mem_ball_self hR))
  have hp : 0 < 1-ρ := sub_pos.mpr hρ'
  have hpl : 0 < 1 - ‖v‖ := sub_pos.mpr (mem_unit.mp hvU)
  constructor
  · apply (le_div_iff₀ hda).mp
    have hnum : 1 - ρ ≤ 1 - ‖v‖ := by linarith
    have hden : 1 + ‖v‖ ≤ 1 + ρ := by linarith
    exact (div_le_div₀ hpl.le hnum (pow_pos (by positivity : 0 < 1 + ‖v‖) 3)
      (pow_le_pow_left₀ (by positivity) hden 3)).trans h.1
  · apply (div_le_iff₀ hda).mp
    have hnum : 1 + ‖v‖ ≤ 1 + ρ := by linarith
    exact h.2.trans (div_le_div₀ (by positivity) hnum (pow_pos hp 3)
      (pow_le_pow_left₀ hp.le (sub_le_sub_left hv 1) 3))

private theorem subdisk_subset {ρ R : ℝ} {a : ℂ} (hρ' : ρ < 1) (hR : 0 < R) :
    closedBall a (ρ * R) ⊆ ball a R :=
  fun _ hx => mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by nlinarith))

theorem koebeTwoPoint : KoebeSpec.koebeTwoPoint_type := by
  intro ρ hρ hρ'
  let l := (1-ρ)/(1+ρ)^3
  let u := (1+ρ)/(1-ρ)^3
  let δ := (1-ρ)/2
  have hl : 0 < l := div_pos (sub_pos.mpr hρ') (by positivity)
  have hu : 0 < u := div_pos (by positivity) (pow_pos (sub_pos.mpr hρ') _)
  have hd : 0 < δ := by dsimp [δ]; linarith
  let C := max 1 (max (u/l) (4/δ))
  have hC : 1 ≤ C := le_max_left ..
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hCu : u ≤ C * l := (div_le_iff₀ hl).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hCd : 4 ≤ C * δ := (div_le_iff₀ hd).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, ?_⟩
  intro F a R hR hF z hz w hw
  have compare : ∀ x ∈ closedBall a (ρ*R), ∀ y ∈ closedBall a (ρ*R),
      ‖deriv F x‖ ≤ C * ‖deriv F y‖ := by
    intro x hx y hy
    have hx' := derivative_bounds_on_subdisk hρ hρ' hR hF hx
    have hy' := derivative_bounds_on_subdisk hρ hρ' hR hF hy
    calc
      ‖deriv F x‖ ≤ u * ‖deriv F a‖ := hx'.2
      _ ≤ (C * l) * ‖deriv F a‖ := mul_le_mul_of_nonneg_right hCu (norm_nonneg _)
      _ ≤ C * ‖deriv F y‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hy'.1 hC'.le
  have hsub : closedBall a (ρ*R) ⊆ ball a R := subdisk_subset hρ' hR
  refine ⟨?_, compare z hz w hw, ?_, ?_⟩
  · exact (div_le_iff₀ hC').mpr (by simpa [mul_comm] using compare w hw z hz)
  · by_cases hzw : z = w
    · simp [hzw]
    let L := δ * ‖z-w‖
    have hL : 0 < L := mul_pos hd (norm_pos_iff.mpr (sub_ne_zero.mpr hzw))
    have hdist : ‖z-w‖ ≤ 2*R := by
      rw [← dist_eq_norm]
      have hz' := mem_ball.mp (hsub hz)
      have hw' := mem_ball.mp (hsub hw)
      linarith [dist_triangle z a w, dist_comm a w]
    have hsmall : ball w L ⊆ ball a R := by
      intro x hx
      have hradius : L ≤ (1-ρ) * R := by
        have hh := mul_le_mul_of_nonneg_left hdist hd.le
        dsimp [L, δ] at *
        nlinarith
      have hh := mem_closedBall.mp hw
      exact mem_ball.mpr (by linarith [mem_ball.mp hx, dist_triangle x w a])
    have hquarter := quarter F w L hL
      ⟨⟨isOpen_ball, fun x hx => hF.1.2 x (hsmall hx)⟩, hF.2.mono hsmall⟩
    have hlo : L * ‖deriv F w‖ / 4 ≤ ‖F z - F w‖ := by
      by_contra! he
      obtain ⟨x, hx, hex⟩ := hquarter (show F z ∈ ball (F w) (L * ‖deriv F w‖ / 4) by
        rwa [mem_ball, dist_eq_norm])
      have hxz := hF.2 (hsmall hx) (hsub hz) hex
      have hzL := mem_ball.mp hx
      rw [hxz, dist_eq_norm] at hzL
      have hδ : δ ≤ 1 := by dsimp [δ]; linarith
      exact (not_lt_of_ge (mul_le_of_le_one_left (norm_nonneg (z-w)) hδ)) hzL
    refine le_trans ?_ hlo
    apply (div_le_iff₀ hC').mpr
    calc
      ‖deriv F w‖ * ‖z-w‖ = 4 * (‖deriv F w‖ * ‖z-w‖ / 4) := by ring
      _ ≤ (C * δ) * (‖deriv F w‖ * ‖z-w‖ / 4) := by gcongr
      _ = L * ‖deriv F w‖ / 4 * C := by dsimp [L]; ring
  · exact (convex_closedBall a (ρ*R)).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => hF.1.2 x (hsub hx)) (fun x hx => compare x hx w hw) hw hz

theorem koebeHalfDiskQuotients : KoebeSpec.koebeHalfDiskQuotients_type := by
  obtain ⟨C, hC, hc⟩ := koebeTwoPoint (3/4) (by norm_num) (by norm_num)
  refine ⟨8*C, by linarith, ?_⟩
  intro F a R hR hF z hz w hw
  let S := closedBall a (R/2)
  have hS : S ⊆ closedBall a (3 / 4 * R) :=
    closedBall_subset_closedBall (by linarith)
  have hsub : S ⊆ ball a R := hS.trans (subdisk_subset (by norm_num) hR)
  have hdf := deriv_holomorphic hF.1
  have hne := univalent_deriv_ne hR hF (hsub hw)
  have hwp := norm_pos_iff.mpr hne
  let K := 8 * C * ‖deriv F w‖ / R
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hdiff : ∀ t ∈ S, ‖deriv (deriv F) t‖ ≤ K := by
    intro t ht
    have hlarge : ball t (R/4) ⊆ closedBall a (3/4*R) := by
      intro x hx
      exact mem_closedBall.mpr (by
        linarith [mem_ball.mp hx, mem_closedBall.mp ht, dist_triangle x t a])
    have hhol : DifferentiableOn ℂ (deriv F) (ball t (R/4)) := fun x hx =>
      (hdf.2 x (subdisk_subset (by norm_num) hR (hlarge hx))).differentiableWithinAt
    have hmaps : MapsTo (deriv F) (ball t (R/4)) (closedBall (deriv F t) (2*C*‖deriv F w‖)) := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm]
      have hx' := (hc F a R hR hF x (hlarge hx) w (hS hw)).2.1
      have ht' := (hc F a R hR hF t (hS ht) w (hS hw)).2.1
      have hh := norm_sub_le (deriv F x) (deriv F t)
      linarith
    have hh := Complex.norm_deriv_le_div_of_mapsTo_ball hhol hmaps (by positivity : 0 < R/4)
    convert hh using 1
    dsimp [K]
    ring
  have hvariation : ∀ t ∈ S, ‖deriv F t - deriv F w‖ ≤ K * ‖t-w‖ := fun t ht =>
    (convex_closedBall a (R/2)).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => hdf.2 x (hsub hx)) hdiff hw ht
  constructor
  · rw [← div_self hne, ← sub_div, norm_div]
    apply (div_le_iff₀ hwp).mpr
    calc
      ‖deriv F z - deriv F w‖ ≤ K * ‖z-w‖ := hvariation z hz
      _ = 8*C*(‖z-w‖/R) * ‖deriv F w‖ := by dsimp [K]; ring
  · intro hzw
    let T := S ∩ closedBall w ‖z-w‖
    have hwT : w ∈ T := ⟨hw, mem_closedBall_self (norm_nonneg _)⟩
    have hzT : z ∈ T := ⟨hz, mem_closedBall.mpr (by rw [dist_eq_norm])⟩
    let G := fun x : ℂ => F x - deriv F w * x
    have hg : ∀ x ∈ T, HasDerivAt G (deriv F x - deriv F w) x := by
      intro x hx
      have hh := (hF.1.2 x (hsub hx.1)).hasDerivAt.sub
        ((hasDerivAt_id x).const_mul (deriv F w))
      rwa [mul_one] at hh
    have hconv : Convex ℝ T := (convex_closedBall a (R/2)).inter (convex_closedBall w ‖z-w‖)
    have hG := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (hg x hx).hasDerivWithinAt)
        (fun x hx => by
          have hx' : ‖x-w‖ ≤ ‖z-w‖ := by
            simpa only [dist_eq_norm] using (mem_closedBall.mp hx.2)
          exact (hvariation x hx.1).trans (mul_le_mul_of_nonneg_left hx' hK)) hwT hzT
    have hs : z - w ≠ 0 := sub_ne_zero.mpr hzw
    have he : ((F z - F w) / (z - w)) / deriv F w - 1 =
        (G z - G w) / (z - w) / deriv F w := by
      dsimp [G]
      field_simp [hs, hne]
      ring
    rw [he, norm_div, norm_div]
    apply (div_le_iff₀ hwp).mpr
    apply (div_le_iff₀ (norm_pos_iff.mpr hs)).mpr
    calc
      ‖G z - G w‖ ≤ (K * ‖z-w‖) * ‖z-w‖ := hG
      _ = 8*C*(‖z-w‖/R) * ‖deriv F w‖ * ‖z-w‖ := by dsimp [K]; ring

theorem koebeCompactness : KoebeSpec.koebeCompactness_type := by
  intro F hF
  let A : Set (ℂ → ℂ) := {f | NormalizedUnivalent f}
  have hA : ∀ f ∈ A, DiskSpec.HolomorphicOn U f := fun f hf =>
    (show NormalizedUnivalent f from hf).1.1
  have hb : D12Complex.HolomorphicCompactness.LocallyBounded U A := by
    intro K hK hKU
    by_cases hne : K.Nonempty
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (continuous_norm.continuousOn :
        ContinuousOn (fun z : ℂ => ‖z‖) K)
      have hp : 0 < 1 - ‖x‖ := sub_pos.mpr (mem_unit.mp (hKU hx))
      refine ⟨1 / (1-‖x‖)^2, by positivity, fun f hf z hz => ?_⟩
      have hz' := mem_unit.mp (hKU hz)
      refine (koebe_growth_upper hf (hKU hz)).trans ?_
      apply div_le_div₀ (by positivity) hz'.le (by positivity)
      exact pow_le_pow_left₀ hp.le (sub_le_sub_left (hmax hz) 1) 2
    · exact ⟨0, le_rfl, fun _ _ z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨s, f, hs, hf, hlim⟩ :=
    (D12Complex.Ch11.Montel.locallyBounded_iff_finiteNormal U A unit_open hA).mp hb F hF
  have h0 : f 0 = 0 :=
    tendsto_nhds_unique (hlim.tendsto_at zero_unit) (by simpa only [(hF _).2.1] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)))
  have hder := hlim.deriv (Eventually.of_forall (fun n z hz =>
    ((hF (s n)).1.1.2 z hz).differentiableWithinAt)) unit_open
  have h1 : deriv f 0 = 1 := tendsto_nhds_unique (hder.tendsto_at zero_unit) (by
    simpa only [Function.comp_apply, (hF _).2.2] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)))
  refine ⟨s, f, hs, ⟨⟨hf, ?_⟩, h0, h1⟩, hlim⟩
  intro x hx y hy hxy
  let ρ := max ‖x‖ ‖y‖
  have hρ : 0 ≤ ρ := (norm_nonneg x).trans (le_max_left ..)
  have hρ' : ρ < 1 := max_lt (mem_unit.mp hx) (mem_unit.mp hy)
  obtain ⟨C, hC, hc⟩ := koebeTwoPoint ρ hρ hρ'
  have hx' : x ∈ closedBall (0 : ℂ) (ρ * 1) := by
    simp [ρ]
  have hy' : y ∈ closedBall (0 : ℂ) (ρ * 1) := by
    simp [ρ]
  have hineq : ∀ n, ‖deriv (F (s n)) y‖ * ‖x-y‖ / C ≤ ‖F (s n) x - F (s n) y‖ :=
    fun n => (hc (F (s n)) 0 1 zero_lt_one (hF (s n)).1 x hx' y hy').2.2.1
  have hd := (hder.tendsto_at hy).norm.mul_const (‖x-y‖ : ℝ)
  have hv := ((hlim.tendsto_at hx).sub (hlim.tendsto_at hy)).norm
  have hfinal := le_of_tendsto_of_tendsto (hd.div_const C) hv (Eventually.of_forall hineq)
  have hdy : 0 < ‖deriv f y‖ := by
    have hpos : 0 < (1 - ‖y‖) / (1 + ‖y‖)^3 :=
      div_pos (sub_pos.mpr (mem_unit.mp hy)) (by positivity)
    exact hpos.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds (hder.tendsto_at hy).norm
      (Eventually.of_forall fun n => (koebeDerivative _ (hF (s n)) y hy).1))
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hzero : ‖x-y‖ ≤ 0 := by
    rw [hxy, sub_self, norm_zero] at hfinal
    have hprod := (div_le_iff₀ hCp).mp hfinal
    rw [zero_mul] at hprod
    exact nonpos_of_mul_nonpos_right hprod hdy
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

end YeChenII
