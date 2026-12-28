import Mathlib.Analysis.Complex.Polynomial.Basic
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.KoebeCoefficient
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Univalent
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C03_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D05_01
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Contractible

namespace FourVolumeAnalysis.AN04.KoebeCoefficient
open D12Complex Filter Metric
open scoped Topology
noncomputable section

private lemma disk : unitDisk = ball (0 : ℂ) 1 := by
  ext z
  simp [unitDisk, mem_ball]

private lemma dOpen : IsOpen unitDisk := disk ▸ isOpen_ball

private lemma zeroD : (0 : ℂ) ∈ unitDisk := by simp [unitDisk]

private lemma sqD {z : ℂ} (hz : z ∈ unitDisk) : z^2 ∈ unitDisk := by
  change ‖z^2‖ < 1
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz (by decide)

private lemma holoSlope {f : ℂ → ℂ} (hf : HolomorphicOn unitDisk f) :
    HolomorphicOn unitDisk (dslope f 0) := by
  have h : DifferentiableOn ℂ f unitDisk :=
    fun z hz => (hf.2 z hz).differentiableWithinAt
  exact ⟨dOpen, fun z hz => ((Complex.differentiableOn_dslope
    (dOpen.mem_nhds zeroD)).mpr h).differentiableAt (dOpen.mem_nhds hz)⟩

/-- Recover the two leading coefficients from the holomorphic factor after removing z. -/
lemma coefficient_mul {f u : ℂ → ℂ} (hu : HolomorphicOn unitDisk u)
    (h : ∀ z ∈ unitDisk, f z = z * u z) :
    deriv f 0 = u 0 ∧ secondCoefficient f = deriv u 0 := by
  have e : f =ᶠ[𝓝 0] fun z => z * u z := Eventually.mono (dOpen.mem_nhds zeroD) h
  have e' : deriv f =ᶠ[𝓝 0] fun z => u z + z * deriv u z := by
    filter_upwards [e.deriv, dOpen.mem_nhds zeroD] with z ez hz
    rw [ez]
    simpa using ((hasDerivAt_id' z).fun_mul (hu.2 z hz).hasDerivAt).deriv
  have du : DifferentiableOn ℂ u unitDisk := fun z hz => (hu.2 z hz).differentiableWithinAt
  have dd := (du.deriv dOpen).differentiableAt (dOpen.mem_nhds zeroD)
  refine ⟨by simpa using e'.self_of_nhds, ?_⟩
  unfold secondCoefficient
  rw [e'.deriv.self_of_nhds, ((hu.2 0 zeroD).hasDerivAt.fun_add
    ((hasDerivAt_id' (0 : ℂ)).fun_mul dd.hasDerivAt)).deriv]
  ring

private lemma diskRoot {f : ℂ → ℂ} (hf : NormalizedUnivalent f) :
    ∃ s : ℂ → ℂ, HolomorphicOn unitDisk s ∧ s 0 = 1 ∧
      ∀ z ∈ unitDisk, s z ≠ 0 ∧ f z = z * s z ^ 2 := by
  have h0 : dslope f 0 0 = 1 := (dslope_same _ _).trans hf.2.2.2
  have he (z : ℂ) : z * dslope f 0 z = f z := by
    simpa [hf.2.2.1] using sub_smul_dslope f 0 z
  have hn (z : ℂ) (hz : z ∈ unitDisk) : dslope f 0 z ≠ 0 := by
    intro e
    have ez := hf.2.1 hz zeroD (by rw [← he z, e, mul_zero, hf.2.2.1])
    exact one_ne_zero (h0.symm.trans (ez ▸ e))
  have cv : Convex ℝ unitDisk := by rw [disk]; exact convex_ball _ _
  have := cv.contractibleSpace ⟨0, zeroD⟩
  obtain ⟨r, hr, er⟩ := C03_02.exists_root unitDisk _ ⟨⟨0,zeroD⟩, dOpen,
    cv.isPreconnected⟩ (show SimplyConnectedSpace unitDisk from inferInstance)
    (holoSlope hf.1) hn 2 (by decide)
  have r0 := (er 0 zeroD).trans h0
  have nr : r 0 ≠ 0 := fun e => by simp [e] at r0
  refine ⟨fun z => r z / r 0, ⟨dOpen, fun z hz => (hr.2 z hz).div_const _⟩,
    div_self nr, fun z hz => ?_⟩
  have es : (r z / r 0)^2 = dslope f 0 z := by rw [div_pow, r0, div_one, er z hz]
  exact ⟨fun e => hn z hz (by change r z / r 0 = 0 at e; rw [← es, e]; norm_num), by rw [es, he]⟩

private lemma invD {z : ℂ} (hz : 1 < ‖z‖) : z⁻¹ ∈ unitDisk := by
  change ‖z⁻¹‖ < 1
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ hz

private lemma exteriorSeries {f s : ℂ → ℂ} (hs : HolomorphicOn unitDisk s)
    (h0 : s 0 = 1) (he : ∀ z ∈ unitDisk, s z ≠ 0 ∧ f z = z * s z ^ 2) :
    ∃ b : ℕ → ℂ, b 0 = 0 ∧ b 1 = -(secondCoefficient f / 2) ∧
      ∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n : ℕ => b (n+1) / z^(n+1))
        ((z⁻¹ * s (z⁻¹ ^ 2))⁻¹ - (z + b 0)) := by
  let t := fun z => (s z)⁻¹
  have ht : HolomorphicOn unitDisk t :=
    ⟨dOpen, fun z hz => (hs.2 z hz).inv (he z hz).1⟩
  have dt : deriv t 0 = -(secondCoefficient f / 2) := by
    have a := (coefficient_mul (f := f) (u := fun z => s z ^ 2)
      ⟨dOpen, fun z hz => (hs.2 z hz).pow 2⟩ (fun z hz => (he z hz).2)).2
    unfold t
    rw [((hs.2 0 zeroD).hasDerivAt.fun_inv (he 0 zeroD).1).deriv, a,
      ((hs.2 0 zeroD).hasDerivAt.fun_pow 2).deriv, h0]
    norm_num
  -- H(w) = (1/s(w²) - 1)/w extends across zero, with derivative (1/s)'(0).
  let u := fun z : ℂ => dslope t 0 (z ^ 2)
  have hu : HolomorphicOn unitDisk u :=
    ⟨dOpen, fun z hz => ((holoSlope ht).2 _ (sqD hz)).comp z
      ((hasDerivAt_id' z).differentiableAt.pow 2)⟩
  let H := fun z => z * u z
  have hH : DifferentiableOn ℂ H (ball 0 1) := by
    rw [← disk]
    exact fun z hz => ((hasDerivAt_id' z).differentiableAt.mul (hu.2 z hz)).differentiableWithinAt
  let b := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n H 0
  have b0 : b 0 = 0 := by simp [b,H]
  refine ⟨b,b0,?_,fun z hz => ?_⟩
  · have dH := (coefficient_mul (f := H) hu (fun _ _ => rfl)).1
    simpa [b, iteratedDeriv_one, dH, u, dslope_same] using dt
  have nz : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have e := sub_smul_dslope t 0 (z⁻¹ ^ 2)
  simp only [sub_zero, smul_eq_mul, show t 0 = 1 by simp [t,h0]] at e
  have val : H z⁻¹ = (z⁻¹ * s (z⁻¹ ^ 2))⁻¹ - (z + b 0) := by
    rw [b0, add_zero, mul_inv, inv_inv]
    change z⁻¹ * dslope t 0 (z⁻¹ ^ 2) = z * t (z⁻¹ ^ 2) - z
    rw [show z * t (z⁻¹ ^ 2) - z = z * (t (z⁻¹ ^ 2) - 1) by ring, ← e]
    field_simp
  have h := Complex.hasSum_taylorSeries_on_ball hH (show z⁻¹ ∈ ball (0 : ℂ) 1 by
    rw [← disk]; exact invD hz)
  have hb : HasSum (fun n => b n / z ^ n) (H z⁻¹) := by
    apply h.congr_fun
    intro n
    simp only [b, smul_eq_mul, sub_zero, inv_pow, div_eq_mul_inv]
    ring
  simpa [b0,val] using (hasSum_nat_add_iff' 1).mpr hb

private lemma areaBound {g : ℂ → ℂ} {b : ℕ → ℂ} {a : ℂ}
    (dg : DifferentiableOn ℂ g {z | 1 < ‖z‖}) (ig : Set.InjOn g {z | 1 < ‖z‖})
    (hb : b 1 = -(a / 2))
    (he : ∀ z : ℂ, 1 < ‖z‖ →
      HasSum (fun n : ℕ => b (n+1) / z^(n+1)) (g z - (z + b 0))) :
    ‖a‖ ≤ 2 ∧ (‖a‖ = 2 → ∀ n, 1 < n → b n = 0) := by
  obtain ⟨hs,hl⟩ := D05_01.areaTheorem g b dg ig he
  have le (S : Finset ℕ) := (hs.sum_le_tsum S (fun i _ => by positivity)).trans hl
  constructor
  · have h := le {1}
    norm_num [hb] at h
    linarith [(abs_le.mp h).2]
  intro ha n hn
  -- In the equality case the n = 1 term already exhausts the area bound.
  have h := le {1,n}
  rw [Finset.sum_insert (by simpa using hn.ne), Finset.sum_singleton] at h
  norm_num [hb,ha] at h
  by_contra ne
  have pn : 0 < n := by omega
  have pos : 0 < (n : ℝ) * ‖b n‖ ^ 2 := by positivity
  linarith

theorem oddExterior : Specs.FourVolumeAnalysis.AN04.KoebeCoefficient.oddExterior_type := by
  intro f hf
  obtain ⟨s,hs,h0,he⟩ := diskRoot hf
  let F := fun z : ℂ => z * s (z ^ 2)
  have odd (z : ℂ) : F (-z) = -F z := by simp [F]
  have sqF (z : ℂ) (hz : z ∈ unitDisk) : F z ^ 2 = f (z ^ 2) := by
    rw [(he _ (sqD hz)).2]
    exact mul_pow _ _ _
  have hu : HolomorphicOn unitDisk (fun z => s (z ^ 2)) :=
    ⟨dOpen, fun z hz => (hs.2 _ (sqD hz)).comp z
      ((hasDerivAt_id' z).differentiableAt.pow 2)⟩
  have dF : HolomorphicOn unitDisk F :=
    ⟨dOpen, fun z hz => (hasDerivAt_id' z).differentiableAt.mul (hu.2 z hz)⟩
  have iF : Set.InjOn F unitDisk := by
    intro z hz w hw e
    have eq := hf.2.1 (sqD hz) (sqD hw) (by rw [← sqF z hz, ← sqF w hw, e])
    rcases eq_or_eq_neg_of_sq_eq_sq z w eq with h | h
    · exact h
    rw [h,odd] at e
    have ew : F w = 0 := by linear_combination -e / 2
    have wz := (mul_eq_zero.mp ew).resolve_right (he _ (sqD hw)).1
    simp [h,wz]
  have nF : NormalizedUnivalent F := by
    refine ⟨dF,iF,by simp [F],?_⟩
    rw [(coefficient_mul (f := F) hu (fun _ _ => rfl)).1]
    simp [h0]
  let g := fun z : ℂ => (F z⁻¹)⁻¹
  have dg : DifferentiableOn ℂ g {z | 1 < ‖z‖} := by
    intro z hz
    change 1 < ‖z‖ at hz
    have nz : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have n : F z⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero nz) (he _ (sqD (invD hz))).1
    exact (((dF.2 _ (invD hz)).comp z
      ((hasDerivAt_id' z).differentiableAt.inv nz)).inv n).differentiableWithinAt
  have ig : Set.InjOn g {z | 1 < ‖z‖} := by
    intro z hz w hw e
    exact inv_injective (iF (invD hz) (invD hw) (inv_injective e))
  obtain ⟨b,b0,b1,hb⟩ := exteriorSeries hs h0 he
  exact ⟨s,F,g,b,hs,h0,he,rfl,nF,odd,sqF,rfl,dg,ig,b0,b1,hb,
    (areaBound dg ig b1 hb).2⟩

theorem coefficientBound : Specs.FourVolumeAnalysis.AN04.KoebeCoefficient.coefficientBound_type := by
  intro f hf
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,dg,ig,_,b1,hb,_⟩ := oddExterior f hf
  exact (areaBound dg ig b1 hb).1

theorem equalityCase : Specs.FourVolumeAnalysis.AN04.KoebeCoefficient.equalityCase_type := by
  intro f hf ha
  obtain ⟨s,F,g,b,_,_,_,_,_,_,sqF,eg,_,_,b0,b1,hb,tail⟩ := oddExterior f hf
  let c := secondCoefficient f / 2
  refine ⟨c, by norm_num [c,ha], rfl, fun z hz => ?_⟩
  by_cases ez : z = 0
  · simp [ez, hf.2.2.1]
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
  have nw : w ≠ 0 := by intro h; simp [h] at ez
  change ‖w ^ 2‖ < 1 at hz
  rw [norm_pow] at hz
  have hw : ‖w‖ < 1 := by nlinarith
  have hwi : 1 < ‖w⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr nw)).mpr hw
  have oneTerm := hasSum_single (f := fun n : ℕ => b (n+1) / (w⁻¹)^(n+1)) 0
    (fun n hn => by rw [tail ha _ (by omega), zero_div])
  have e := (hb _ hwi).unique oneTerm
  simp only [eg,inv_inv,b0,add_zero,zero_add,pow_one,b1,div_inv_eq_mul] at e
  have ef : (F w)⁻¹ = (1 - c * w^2) / w := by
    rw [sub_eq_iff_eq_add.mp e]
    change -c * w + w⁻¹ = _
    field_simp
    ring
  rw [← sqF w hw, ← inv_inv (F w), ef, inv_div, div_pow]

private lemma denominator {c z : ℂ} (hc : ‖c‖ = 1) (hz : z ∈ unitDisk) :
    1 - c*z ≠ 0 := by
  intro e
  have lt : ‖c*z‖ < 1 := by rw [norm_mul,hc,one_mul]; exact hz
  rw [← sub_eq_zero.mp e, norm_one] at lt
  exact lt_irrefl _ lt

theorem koebeRotation : Specs.FourVolumeAnalysis.AN04.KoebeCoefficient.koebeRotation_type := by
  intro c hc
  let u := fun z : ℂ => ((1 - c*z)^2)⁻¹
  let f := fun z : ℂ => z / (1 - c*z)^2
  have d (z : ℂ) := ((hasDerivAt_id' z).const_mul c).const_sub (1 : ℂ)
  have hu : HolomorphicOn unitDisk u :=
    ⟨dOpen, fun z hz => ((d z).fun_pow 2).differentiableAt.inv
      (pow_ne_zero _ (denominator hc hz))⟩
  have e (z : ℂ) : f z = z * u z := div_eq_mul_inv _ _
  obtain ⟨d0,a⟩ := coefficient_mul (f := f) hu (fun z _ => e z)
  refine ⟨⟨⟨dOpen,?_⟩,?_,by simp,by simpa [u,f] using d0⟩,?_⟩
  · intro z hz
    exact (hasDerivAt_id' z).differentiableAt.div
      ((d z).fun_pow 2).differentiableAt (pow_ne_zero _ (denominator hc hz))
  · intro z hz w hw eq
    have cross := (div_eq_div_iff (pow_ne_zero 2 (denominator hc hz))
      (pow_ne_zero 2 (denominator hc hw))).mp eq
    have prod : (z-w)*(1-c^2*z*w) = 0 := by linear_combination cross
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp prod).resolve_right
    intro bad
    have lt : ‖c^2*z*w‖ < 1 := by
      rw [norm_mul,norm_mul,norm_pow,hc,one_pow,one_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z)
        (show ‖w‖ ≤ 1 from le_of_lt hw)) hz
    rw [← sub_eq_zero.mp bad,norm_one] at lt
    exact lt_irrefl _ lt
  · change secondCoefficient f = _
    rw [a]
    unfold u
    rw [(((d 0).fun_pow 2).fun_inv (pow_ne_zero _ (denominator hc zeroD))).deriv]
    simp

end
end FourVolumeAnalysis.AN04.KoebeCoefficient
