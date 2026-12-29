import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_BESSEL_TRANSITION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselCircle
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_AIRY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.CubicExpansion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Filter Asymptotics Metric
open scoped Topology
open Specs.JointExpansions.AN15
namespace JointExpansions.AN15
open Division Airy
namespace Transition

private abbrev q (x : ℝ) := x ^ (1/3 : ℝ)
private abbrev e (x : ℝ) := x ^ (-(2/3 : ℝ))
private abbrev p : ℂ := 2 * Real.pi

private lemma scale (x : ℝ) (hx : 0 < x) : x * e x = q x := by
  unfold q e
  conv_lhs => lhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  norm_num

private lemma combine {x C D : ℝ} (hx : 1 ≤ x) (hD : 0 ≤ D)
    {J L A : ℂ} (h : ‖J - p⁻¹ * L‖ ≤ C / x)
    (k : ‖L - A * (p * ↑(x ^ (-(1/3 : ℝ)) : ℝ))‖ ≤ D / x * x ^ (-1/3 : ℝ)) :
    ‖(q x : ℂ) * J - A‖ ≤ (C + ‖p⁻¹‖ * D) * e x := by
  have hx' : 0 < x := by linarith
  have hq : 0 < q x := Real.rpow_pos_of_pos hx' _
  have he : 0 < e x := Real.rpow_pos_of_pos hx' _
  have hp : p ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [neg_div,Real.rpow_neg hx'.le,Complex.ofReal_inv] at k
  have eq : (q x : ℂ) * J - A =
      q x * (J - p⁻¹ * L) + q x * p⁻¹ * (L - A * (p * (q x : ℂ)⁻¹)) := by
    have : (q x : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
    <;> ring
  rw [eq,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul (↑(q x) * _ : ℂ),norm_mul,Complex.norm_real,Real.norm_of_nonneg hq.le]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left h hq.le).trans
    rw [← scale x hx']
    exact le_of_eq (by field_simp)
  · apply (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ q x * ‖p⁻¹‖)).trans
    change q x * _ * (D / x * (q x)⁻¹) ≤ _
    calc
      _ = ‖p⁻¹‖ * D * x⁻¹ := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)


private lemma perturb {α : ℂ → ℂ} {Z η T K : ℝ} (hZ : 0 < Z) (hη : Z < η)
    (ha : AnalyticOnNhd ℂ α (ball 0 η)) (hT : 0 ≤ T) (hK : 0 < K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : ℝ) (v y z : ℂ), 0 < u → u ≤ 1 → ‖v‖ ≤ T →
      ‖z‖ ≤ Z → z = -(u : ℂ) * y →
      ‖z - α 0 * (v * u)‖ ≤ K * ‖v * u‖^2 →
      ‖α z * Ai y - α 0 * Ai (-α 0 * v)‖ ≤ B * u := by
  let M := K * T^2 + ‖α 0‖ * T
  have hM : 0 ≤ M := by unfold M; positivity
  have ca := isCompact_closedBall (0 : ℂ) Z
  have sub := closedBall_subset_ball (x := (0 : ℂ)) hη
  obtain ⟨A,hA⟩ := ca.exists_bound_of_continuousOn (ha.deriv.continuousOn.mono sub)
  have az : (0 : ℂ) ∈ closedBall 0 Z := mem_closedBall_self hZ.le
  have a0 := (norm_nonneg _).trans (hA _ az)
  have cm := isCompact_closedBall (0 : ℂ) M
  obtain ⟨D,hD⟩ := cm.exists_bound_of_continuousOn canonicalAi.1.continuous.continuousOn
  have d0 := (norm_nonneg _).trans (hD _ (mem_closedBall_self hM))
  have hd : ContDiff ℝ 1 Ai := canonicalAi.1.contDiff.restrict_scalars ℝ
  obtain ⟨L,hL⟩ := hd.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : ℂ) M) cm
  refine ⟨A * M * D + ‖α 0‖ * L * (K * T^2), by positivity, ?_⟩
  intro u v y z hu hu1 hv hz he hr
  have un : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real,Real.norm_of_nonneg hu.le]
  have dy : ‖y - -α 0 * v‖ ≤ K * T^2 * u := by
    rw [he,show -(u : ℂ) * y - α 0 * (v * u) = -(u : ℂ) * (y - -α 0 * v) by ring,
      norm_mul,norm_neg,norm_mul v,un] at hr
    apply le_of_mul_le_mul_left _ hu
    calc
      _ ≤ K * (T * u)^2 := hr.trans (by gcongr)
      _ = _ := by ring
  have dv : ‖-α 0 * v‖ ≤ ‖α 0‖ * T := by rw [norm_mul,norm_neg]; gcongr
  have ym : ‖y‖ ≤ M := (norm_le_norm_sub_add y _).trans
    (add_le_add (dy.trans (mul_le_of_le_one_right (by positivity) hu1)) dv)
  have my : y ∈ closedBall 0 M := by simpa using ym
  have mv : -α 0 * v ∈ closedBall 0 M := by
    rw [mem_closedBall,dist_zero_right]
    exact dv.trans (le_add_of_nonneg_left (by positivity))
  have mz : z ∈ closedBall 0 Z := by simpa using hz
  have da := (convex_closedBall (0 : ℂ) Z).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (ha w (sub hw)).differentiableAt) hA az mz
  rw [sub_zero] at da
  have zu : ‖z‖ ≤ u * M := by rw [he,norm_mul,norm_neg,un]; gcongr
  rw [show α z * Ai y - α 0 * Ai (-α 0 * v) =
      (α z - α 0) * Ai y + α 0 * (Ai y - Ai (-α 0 * v)) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  calc
    _ ≤ A * (u * M) * D + ‖α 0‖ * (L * (K * T^2 * u)) := by
      have da' := da.trans (mul_le_mul_of_nonneg_left zu a0)
      have dl := (hL.norm_sub_le my mv).trans (mul_le_mul_of_nonneg_left dy L.coe_nonneg)
      have db := hD y my
      gcongr
    _ = _ := by ring

private lemma localized :
    ∃ (ζ α : ℂ → ℂ) (Z η δ C : ℝ), 0 < Z ∧ Z < η ∧ 0 < δ ∧ 0 ≤ C ∧
      AnalyticOnNhd ℂ α (ball 0 η) ∧ α 0 = besselScale ∧
      (fun s => ζ s - (besselScale : ℂ) * s) =O[𝓝 (0 : ℂ)] (fun s => s^2) ∧
      ∀ (n : ℕ) (s : ℝ), 0 < n → |s| ≤ δ → ‖ζ s‖ ≤ Z ∧
        ‖(q n : ℂ) * besselJ n (n * (1 + (s : ℂ))) -
          α (ζ s) * Ai (-(((n : ℝ) ^ (2/3 : ℝ) : ℝ) : ℂ) * ζ s)‖ ≤ C * e n := by
  obtain ⟨_,ζ,_,_,_,a,χ,R,η,r,Z,δ,_,_,_,rem',_,_,hr,hR,hZ,hη,hr₂,hδ,
    hc,hs,ho,_,ha,param,⟨α,β,H,st,hα,hβ⟩,err⟩ := besselCircle
  obtain ⟨d,hd,hdη,_,f,U,V,G,hf,hstep,expan⟩ := cubicExpansion R η r Z a χ hr hR
    hZ.le hη (hη.trans hr₂) ha hc hs ho
  have st0 := (hstep 0).2.1
  rw [hf] at st0
  have sub : ball (0 : ℂ) d ⊆ ball 0 η := ball_subset_ball hdη.le
  have small : divides R d a α β H :=
    ⟨st.1.1.mono sub,st.1.2.1.mono sub,st.1.2.2.1.mono (fun _ h => ⟨h.1,sub h.2⟩),
      fun t z ht hz => st.1.2.2.2 t z ht (hz.trans hdη)⟩
  obtain ⟨u,v,_⟩ := st0.2.1 α β H small
  obtain ⟨C,hC,outer⟩ := err 1
  obtain ⟨D,hD,inner⟩ := expan 1 le_rfl
  refine ⟨ζ,α,Z,η,δ,C + ‖p⁻¹‖ * D,hZ,hη,hδ,by positivity,st.1.1,hα,rem',?_⟩
  intro n s hn hs'
  obtain ⟨hz,hz',_⟩ := param s hs'
  rw [hz]
  have zz : ‖((ζ s).re : ℂ)‖ ≤ Z := by simpa using hz'
  refine ⟨zz,?_⟩
  have nz : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have mem : ((ζ s).re : ℂ) ∈ ball 0 d := by simpa using zz.trans_lt hd
  have h := outer n s hn hs'
  rw [hz,pow_one] at h
  have k := inner _ _ hz' nz
  simp only [Finset.sum_range_one,pow_zero,one_mul,pow_one,u mem,v mem,
    hβ _ (zz.trans_lt hη),airyPair,zero_mul,add_zero] at k
  rw [neg_mul, ← Complex.ofReal_mul]
  apply combine nz hD h
  rw [mul_right_comm (α _) (Ai _),mul_assoc (α _)]
  exact k

end Transition
open Transition

theorem besselTransition : _root_.Specs.JointExpansions.AN15.besselTransition := by
  intro T hT
  obtain ⟨ζ,α,Z,η,δ,C,hZ,hη,hδ,hC,ha,hα,rem',loc⟩ := localized
  obtain ⟨K,hK,hk⟩ := rem'.exists_pos
  obtain ⟨ρ,hρ,small⟩ := Metric.mem_nhds_iff.mp hk.bound
  obtain ⟨B,hB,pert⟩ := perturb hZ hη ha hT hK
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  have lim : Tendsto (fun n : ℕ => e n) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun n : ℕ => T * e n) atTop (𝓝 0) := by
    simpa using lim.const_mul T
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds zero_lt_one),
    lim'.eventually (gt_mem_nhds (lt_min hδ hρ))] with n hn hu1 hsmall
  refine ⟨hn,?_⟩
  intro τ hτ
  have nx : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < e n := Real.rpow_pos_of_pos nx _
  let s := τ * e n
  have hs : |s| < min δ ρ := by
    unfold s
    rw [abs_mul,abs_of_pos hu]
    exact (mul_le_mul_of_nonneg_right hτ hu.le).trans_lt hsmall
  obtain ⟨hz,est⟩ := loc n s hn (lt_min_iff.mp hs).1.le
  have hr : ‖ζ s - (besselScale : ℂ) * s‖ ≤ K * ‖(s : ℂ)^2‖ :=
    small (by simpa using (lt_min_iff.mp hs).2 : (s : ℂ) ∈ ball 0 ρ)
  rw [norm_pow,← hα] at hr
  let y := -(((n : ℝ) ^ (2/3 : ℝ) : ℝ) : ℂ) * ζ s
  have eq : ζ s = -(e n : ℂ) * y := by
    have pos : 0 < (n : ℝ) ^ (2/3 : ℝ) := Real.rpow_pos_of_pos nx _
    unfold y e
    rw [Real.rpow_neg nx.le,Complex.ofReal_inv]
    have ne := Complex.ofReal_ne_zero.mpr pos.ne'
    field_simp
  have sc : (τ : ℂ) * e n = (s : ℂ) := (Complex.ofReal_mul _ _).symm
  have pp := pert (e n) τ y (ζ s) hu hu1.le (by simpa using hτ) hz eq (by rw [sc]; exact hr)
  rw [hα] at pp
  have w : (n : ℂ) * (1 + s) = n + ↑(τ * q n) := by
    rw [← scale _ nx]
    unfold s
    push_cast
    ring
  rw [w] at est
  rw [Complex.ofReal_mul (-besselScale),Complex.ofReal_neg,add_mul C B]
  rw [← sub_add_sub_cancel _ (α (ζ s) * Ai y) _]
  exact (norm_add_le _ _).trans (add_le_add est pp)

end JointExpansions.AN15
