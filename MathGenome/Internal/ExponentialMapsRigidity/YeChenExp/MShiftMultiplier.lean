import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MShiftMultiplier
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MShiftRotations
noncomputable section

open Filter Set Metric D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp
open Base (unitDisk)
open Limits (freeFilter HolomorphicConvergesOn)
open CPuzzleDef CHeightDef MShiftProximity

private theorem multiplier_disk_domain : IsDomain unitDisk :=
  ⟨⟨0, mem_ball_self zero_lt_one⟩, isOpen_ball, isPreconnected_ball⟩

private theorem disk_kernel_pos {a z : ℂ} (ha : a ∈ unitDisk) (hz : z ∈ unitDisk) :
    0 < ‖1 - star a * z‖ := by
  change dist a 0 < 1 at ha
  rw [dist_zero_right] at ha
  change dist z 0 < 1 at hz
  rw [dist_zero_right] at hz
  apply norm_pos_iff.mpr
  intro he
  have he' := congrArg norm (sub_eq_zero.mp he)
  simp only [norm_one, norm_mul, norm_star] at he'
  nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hz.le)]

private theorem disk_kernel_sq (a z : ℂ) :
    ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private theorem disk_defect_pos {z : ℂ} (hz : z ∈ unitDisk) : 0 < 1 - ‖z‖ ^ 2 := by
  change dist z 0 < 1 at hz
  rw [dist_zero_right] at hz
  nlinarith [norm_nonneg z]

private theorem disk_pick_cross {M : ℂ → ℂ} (hh : HolomorphicOn unitDisk M)
    (hm : MapsTo M unitDisk unitDisk) {a z : ℂ} (ha : a ∈ unitDisk) (hz : z ∈ unitDisk) :
    ‖1 - star (M a) * M z‖ ^ 2 * ((1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2)) ≤
      ‖1 - star a * z‖ ^ 2 * ((1 - ‖M a‖ ^ 2) * (1 - ‖M z‖ ^ 2)) := by
  have h := SchwarzPick.value_le M hh hm a ha z hz
  simp only [norm_div] at h
  have hp' := (div_le_div_iff₀ (disk_kernel_pos (hm ha) (hm hz)) (disk_kernel_pos ha hz)).mp h
  have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp' 2
  rw [mul_pow, mul_pow] at hsq
  rw [← disk_kernel_sq a z, ← disk_kernel_sq (M a) (M z)]
  linarith only [hsq]

private theorem rotation_fixed_by_marks {U : Limits.FreeUltrafilter}
    {M : ℕ → ℂ → ℂ} {a : ℕ → ℂ} {ω : ℂ} {K : ℝ}
    (hω : ‖ω‖ = 1)
    (hM : HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk M (fun z => ω * z))
    (ha : Tendsto a (freeFilter U) (𝓝 1))
    (hb : Tendsto (fun n => M n (a n)) (freeFilter U) (𝓝 1))
    (he : ∀ᶠ n in freeFilter U, a n ∈ unitDisk ∧ MapsTo (M n) unitDisk unitDisk ∧
      1 - ‖M n (a n)‖ ^ 2 ≤ K * (1 - ‖a n‖ ^ 2)) : ω = 1 := by
  let : (freeFilter U).NeBot := U.1.neBot
  have hbound : ∀ z ∈ unitDisk, ‖1 - ω * z‖ ^ 2 ≤ K * ‖1 - z‖ ^ 2 := by
    intro z hz
    have hzlim := (hM.2.2 isCompact_singleton (singleton_subset_iff.mpr hz)).2.tendsto_at
      (mem_singleton z)
    have hle : ∀ᶠ n in freeFilter U,
        ‖1 - star (M n (a n)) * M n z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤
          K * ‖1 - star (a n) * z‖ ^ 2 * (1 - ‖M n z‖ ^ 2) := by
      filter_upwards [he, hM.2.1] with n hn hh
      obtain ⟨hna, hnm, hrate⟩ := hn
      have h := disk_pick_cross hh hnm hna hz
      apply le_of_mul_le_mul_right ?_ (disk_defect_pos hna)
      calc
        _ = ‖1 - star (M n (a n)) * M n z‖ ^ 2 *
            ((1 - ‖a n‖ ^ 2) * (1 - ‖z‖ ^ 2)) := by ring
        _ ≤ ‖1 - star (a n) * z‖ ^ 2 *
            ((1 - ‖M n (a n)‖ ^ 2) * (1 - ‖M n z‖ ^ 2)) := h
        _ ≤ ‖1 - star (a n) * z‖ ^ 2 *
            ((K * (1 - ‖a n‖ ^ 2)) * (1 - ‖M n z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrate (disk_defect_pos (hnm hz)).le) (sq_nonneg _)
        _ = _ := by ring
    have hleft := (((tendsto_const_nhds (x := (1 : ℂ))).sub (hb.star.mul hzlim)).norm.pow 2).mul
      (tendsto_const_nhds (x := 1 - ‖z‖ ^ 2))
    have hright := (tendsto_const_nhds (x := K)).mul
      (((tendsto_const_nhds (x := (1 : ℂ))).sub (ha.star.mul (tendsto_const_nhds (x := z)))).norm.pow 2) |>.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hzlim.norm.pow 2))
    have hlim := le_of_tendsto_of_tendsto hleft hright hle
    simp only [star_one, one_mul, norm_mul, hω] at hlim
    exact le_of_mul_le_mul_right hlim (disk_defect_pos hz)
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (r : ℂ) ∈ unitDisk := by
    have hpos : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r :=
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [hpos, self_mem_nhdsWithin] with r hr hlt
    change dist (r : ℂ) 0 < 1
    rw [dist_zero_right]
    simpa [Complex.norm_real, Real.norm_of_nonneg hr.le] using hlt
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).mono_left nhdsWithin_le_nhds
  have hf := le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := ω)).mul hr)).norm.pow 2)
    ((tendsto_const_nhds (x := K)).mul (((tendsto_const_nhds (x := (1 : ℂ))).sub hr).norm.pow 2))
    (hnear.mono fun r hr => hbound (r : ℂ) hr)
  simp only [mul_one, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hf
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (1 - ω)]))).symm

private theorem exp_mark_ultralimit (U : Limits.FreeUltrafilter) (v : ℕ → ℝ)
    (hv : ∀ n, 0 ≤ v n) :
    ∃ d ∈ Icc (0 : ℝ) 1, Tendsto (fun n => (Real.exp (-v n) : ℂ))
      (freeFilter U) (𝓝 (d : ℂ)) := by
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let seq : ℕ → Icc (0 : ℝ) 1 := fun n =>
    ⟨Real.exp (-v n), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hv n))⟩
  obtain ⟨d, hd, _⟩ := ultralimit_existsUnique U.1 seq
  exact ⟨d, d.property, Complex.continuous_ofReal.continuousAt.tendsto.comp
    (continuous_subtype_val.continuousAt.tendsto.comp hd)⟩

private theorem rotation_mark_of_omission {U : Limits.FreeUltrafilter}
    {M : ℕ → ℂ → ℂ} {v : ℕ → ℝ} {ω : ℂ}
    (hv : ∀ n, 0 ≤ v n) (hω : ‖ω‖ = 1)
    (hM : HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk M (fun z => ω * z))
    (ho : ∀ᶠ n in freeFilter U, ∀ z ∈ unitDisk, M n z ≠ (Real.exp (-v n) : ℂ)) :
    Tendsto (fun n => (Real.exp (-v n) : ℂ)) (freeFilter U) (𝓝 1) := by
  obtain ⟨d, hd, hlim⟩ := exp_mark_ultralimit U v hv
  have hne : ω ≠ 0 := by
    intro e
    simp [e] at hω
  have hd' : d = 1 := by
    by_contra h
    let z := (d : ℂ) / ω
    have hz : z ∈ unitDisk := by
      change dist z 0 < 1
      simpa [dist_zero_right, z, norm_div, hω, Real.norm_of_nonneg hd.1]
        using lt_of_le_of_ne hd.2 h
    have he : ω * z = (d : ℂ) := by
      dsimp [z]
      field_simp
    rcases omitted_moving_value_ultralimit U _ _ M _ _ _ multiplier_disk_domain hM hlim ho with
      H | H
    · exact H z hz he
    · have H₀ := H (mem_ball_self (x := (0 : ℂ)) zero_lt_one)
      have H₁ := H (show (1 / 2 : ℂ) ∈ unitDisk by
        change dist (1 / 2 : ℂ) 0 < 1
        norm_num [dist_zero_right, norm_div])
      change ω * 0 = (d : ℂ) at H₀
      change ω * (1 / 2) = (d : ℂ) at H₁
      rw [mul_zero] at H₀
      rw [← H₀] at H₁
      exact hne ((mul_eq_zero.mp H₁).resolve_right (by norm_num))
  simpa [hd'] using hlim

open private tendsto_at_moving_point from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit

private theorem rotation_source_mark {U : Limits.FreeUltrafilter}
    {M : ℕ → ℂ → ℂ} {v : ℕ → ℝ} {ω : ℂ}
    (hv : ∀ n, 0 ≤ v n) (hω : ‖ω‖ = 1)
    (hM : HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk M (fun z => ω * z))
    (hb : Tendsto (fun n => M n (Real.exp (-v n) : ℂ)) (freeFilter U) (𝓝 1)) :
    Tendsto (fun n => (Real.exp (-v n) : ℂ)) (freeFilter U) (𝓝 1) := by
  let : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨d, hd, hlim⟩ := exp_mark_ultralimit U v hv
  have hd' : d = 1 := by
    by_contra h
    have hu : (d : ℂ) ∈ unitDisk := by
      change dist (d : ℂ) 0 < 1
      simpa [dist_zero_right, Real.norm_of_nonneg hd.1] using lt_of_le_of_ne hd.2 h
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hu)
    have hk := (closedBall_subset_ball (half_lt_self hr)).trans hsub
    have hm := tendsto_at_moving_point
      (hM.2.2 (isCompact_closedBall _ _) hk).2 (closedBall_mem_nhds _ (half_pos hr))
      hlim (continuous_const.mul continuous_id).continuousAt
    have he := congrArg norm (tendsto_nhds_unique hm hb)
    simp [hω, Real.norm_of_nonneg hd.1] at he
    exact h he
  simpa [hd'] using hlim

open private puzzlePiece_subset from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
open private ball_component ball_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

private theorem disk_mark_comparison {R : ℝ} {A B : ℂ} (hR : 0 ≤ R) (hR' : R < 1)
    (ha : A ∈ unitDisk) (hb : B ∈ unitDisk)
    (h : ‖(B - A) / (1 - star A * B)‖ ≤ R) :
    ‖B - A‖ ≤ R / (1 - R) * (1 - ‖A‖ ^ 2) ∧
      1 - ‖B‖ ^ 2 ≤ (1 / (1 - R) ^ 2) * (1 - ‖A‖ ^ 2) := by
  let D := ‖1 - star A * B‖
  let E := 1 - ‖A‖ ^ 2
  have hp : 0 < D := disk_kernel_pos ha hb
  have he : 0 < E := disk_defect_pos ha
  have hr : 0 < 1 - R := sub_pos.mpr hR'
  have hdiff : ‖B - A‖ ≤ R * D := by
    rw [norm_div, div_le_iff₀ hp] at h
    exact h
  have hAl : ‖A‖ ≤ 1 := by
    simpa [dist_zero_right] using (show dist A 0 < 1 from ha).le
  have hD : D ≤ E + ‖B - A‖ := by
    have hsplit : 1 - star A * B = (E : ℂ) - star A * (B - A) := by
      have hs : star A * A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        rfl
      dsimp [E]
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← hs]
      change 1 - star A * B = 1 - star A * A - star A * (B - A)
      ring
    change ‖1 - star A * B‖ ≤ E + ‖B - A‖
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_of_nonneg he.le, norm_mul, norm_star]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg (B - A)) hAl) E
  have hbD : D ≤ E / (1 - R) := (le_div_iff₀ hr).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · calc
      ‖B - A‖ ≤ R * D := hdiff
      _ ≤ R * (E / (1 - R)) := mul_le_mul_of_nonneg_left hbD hR
      _ = _ := by ring
  · have hsq : D ^ 2 ≤ (E / (1 - R)) ^ 2 := pow_le_pow_left₀ hp.le hbD 2
    have hidentity := disk_kernel_sq A B
    apply le_of_mul_le_mul_right ?_ he
    calc
      (1 - ‖B‖ ^ 2) * E ≤ D ^ 2 := by
        change (1 - ‖B‖ ^ 2) * (1 - ‖A‖ ^ 2) ≤ ‖1 - star A * B‖ ^ 2
        nlinarith [sq_nonneg ‖B - A‖]
      _ ≤ (E / (1 - R)) ^ 2 := hsq
      _ = _ := by rw [div_pow, one_div, div_eq_mul_inv]; ring

private theorem shift_mark_distance {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m t b T : ℕ}
    {ε : ℝ} {χ ψ : ℂ → ℂ} (hΓ : PuzzleBoundary c Γ)
    (hε : 0 < ε) (htb : t ≤ b) (ht : PuzzleActive c Γ x q m t)
    (hp : IsLagRiemannPair c Γ x q m t χ ψ)
    (hg : ε / 2 ≤ (Geometry.green (centralPiece c Γ (m + b)) 0 (Exp.a c T)).toReal)
    (ha0 : Exp.a c T ≠ 0) :
    ψ 0 ∈ unitDisk ∧ ψ (Exp.a c T) ∈ unitDisk ∧
      ‖(ψ (Exp.a c T) - ψ 0) / (1 - star (ψ 0) * ψ (Exp.a c T))‖ ≤
        Real.exp (-(ε / 2)) := by
  let V := lagPiece c Γ x q m t
  let W := centralPiece c Γ (m + b)
  let a := Exp.a c T
  have haW : a ∈ connectedComponentIn W 0 := by
    by_contra ha
    have hzero := planeGreen_zero ha
    change ε / 2 ≤ Green.planeGreen W 0 a at hg
    linarith
  have h0W : (0 : ℂ) ∈ W := connectedComponentIn_nonempty_iff.mp ⟨a, haW⟩
  have h0V : (0 : ℂ) ∈ V := ht.2
  have hWV : W ⊆ V := puzzlePiece_nested hΓ (Nat.add_le_add_left htb m)
    ⟨0, h0W, h0V⟩
  have haV : a ∈ V := hWV (connectedComponentIn_subset _ _ haW)
  have hWD := puzzlePiece_domain hΓ (puzzlePiece_subset h0W)
  have hvdef : PuzzlePieceDefined c Γ (m + t) (lagPoint c x q t) :=
    connectedComponentIn_nonempty_iff.mp ⟨0, h0V⟩
  have hVD := puzzlePiece_domain hΓ hvdef
  have hWr := isRiemannComponent_of_domain hWD.1.2.1 hWD.2.1 hWD.2.2 h0W
  have hVr := isRiemannComponent_of_domain hVD.1.2.1 hVD.2.1 hVD.2.2 h0V
  have hm := planeGreen_mono (y := a) hWr hVr hWV
  have hgt : ε / 2 ≤ Green.planeGreen V 0 a := le_trans hg hm
  obtain ⟨hf, hi, hfm, him, hleft, hright⟩ := hp.1
  have hα := him h0V
  have hβ := him haV
  have hψ : IsBiholomorphism V unitDisk ψ := ⟨χ, hi, hf, him, hfm, hright, hleft⟩
  have hchange := planeGreen_biholomorphic hVr (ball_riemann zero_lt_one hα)
    (x := (0 : ℂ)) (y := a) (f := ψ) (by
      rw [hVD.1.2.2.connectedComponentIn h0V, ball_component hα]
      exact hψ) (by rwa [hVD.1.2.2.connectedComponentIn h0V])
  change Green.planeGreen unitDisk (ψ 0) (ψ a) = Green.planeGreen V 0 a at hchange
  rw [← hchange, planeGreen_unitDisk hα hβ] at hgt
  refine ⟨hα, hβ, ?_⟩
  have hpos : 0 < ‖(ψ a - ψ 0) / (1 - star (ψ 0) * ψ a)‖ :=
    norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr (fun he =>
      ha0 ((hright haV).symm.trans ((congrArg χ he).trans (hright h0V))))) (norm_pos_iff.mp (disk_kernel_pos hα hβ)))
  exact (Real.log_le_iff_le_exp hpos).mp (by linarith)


private theorem shift_iterate_maps {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m s T : ℕ}
    (hs : s ≤ q) (hT : T ≤ s) (ha : PuzzleActive c Γ x q m s) :
    MapsTo ((Exp.f c)^[T]) (lagPiece c Γ x q m s) (lagPiece c Γ x q m (s - T)) := by
  have he : (Exp.f c)^[T] (lagPoint c x q s) = lagPoint c x q (s - T) := by
    change (Exp.f c)^[T] ((Exp.f c)^[q - s] x) = (Exp.f c)^[q - (s - T)] x
    rw [← Function.iterate_add_apply]
    congr 2
    omega
  have hdef : PuzzlePieceDefined c Γ ((m + (s - T)) + T) (lagPoint c x q s) := by
    rw [show m + (s - T) + T = m + s by omega]
    exact connectedComponentIn_nonempty_iff.mp ⟨0, ha.2⟩
  have hm := puzzlePiece_mapsTo hdef
  change MapsTo ((Exp.f c)^[T]) (puzzlePiece c Γ (m + (s - T) + T) (lagPoint c x q s))
    (puzzlePiece c Γ (m + (s - T)) ((Exp.f c)^[T] (lagPoint c x q s))) at hm
  rwa [show m + (s - T) + T = m + s by omega, he] at hm

private theorem shift_derivative_eq {Vs Vt : Set ℂ} {χs ψs χt ψt g : ℂ → ℂ}
    (hs : BiholomorphicPair unitDisk Vs χs ψs) (ht : BiholomorphicPair unitDisk Vt χt ψt)
    (hsub : Vs ⊆ Vt) (hg : MapsTo g Vs Vt) (hd : DifferentiableAt ℂ g (χs 0))
    (hg0 : ψt (g (χs 0)) = 0) :
    let I := fun z => ψt (χs z)
    let P := fun z => ψt (g (χs z))
    deriv χt (I 0) * deriv I 0 * deriv g (χs 0) = deriv χt 0 * deriv P 0 := by
  dsimp only
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hx := hs.2.2.1 h0
  have hI := (ht.2.1.2 _ (hsub hx)).comp 0 (hs.1.2 _ h0)
  have hP := (ht.2.1.2 _ (hg hx)).comp 0 (hd.comp 0 (hs.1.2 _ h0))
  have eI := ((ht.1.2 _ (ht.2.2.2.1 (hsub hx))).hasDerivAt.comp 0 hI.hasDerivAt)
  have eP := ((ht.1.2 _ (ht.2.2.2.1 (hg hx))).hasDerivAt.comp 0 hP.hasDerivAt)
  have eI' := eI.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds h0)
    fun z hz => (ht.2.2.2.2.2 (hsub (hs.2.2.1 hz))).symm)
  have eP' := eP.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds h0)
    fun z hz => (ht.2.2.2.2.2 (hg (hs.2.2.1 hz))).symm)
  have dI := eI'.deriv
  have dP := eP'.deriv
  change deriv χs 0 = _ at dI
  change deriv (g ∘ χs) 0 = _ at dP
  rw [deriv_comp 0 hd (hs.1.2 _ h0), dI, hg0] at dP
  rw [mul_comm (deriv g (χs 0))] at dP
  exact dP

private theorem shift_koebe_ratio {F : Filter ℕ} {χ : ℕ → ℂ → ℂ} {z : ℕ → ℂ}
    (hχ : ∀ᶠ n in F, Base.UnivalentOn unitDisk (χ n)) (hz : Tendsto z F (𝓝 0)) :
    Tendsto (fun n => deriv (χ n) (z n) / deriv (χ n) 0) F (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := koebe_halfDiskQuotients
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun n => C * ‖z n‖)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hχ, hz.eventually (closedBall_mem_nhds (0 : ℂ)
      (show 0 < (1 : ℝ) / 2 by norm_num))] with n hn hzn
    simpa using (hC (χ n) 0 1 zero_lt_one hn 0 (mem_closedBall_self (by norm_num)) (z n) hzn).1
  · simpa using (tendsto_const_nhds (x := C)).mul hz.norm

private theorem shift_deriv_limit {F : Filter ℕ} {M : ℕ → ℂ → ℂ}
    (hM : HolomorphicConvergesOn F (fun _ => unitDisk) unitDisk M id) :
    Tendsto (fun n => deriv (M n) 0) F (𝓝 1) := by
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have h := ((iteratedDeriv_compactConvergesOn F _ _ M id hM 1)
    isCompact_singleton (singleton_subset_iff.mpr h0)).2.tendsto_at (mem_singleton (0 : ℂ))
  simpa [iteratedDeriv_one] using h

open private biholomorphic_injective from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

theorem vanishing_width_shift_multiplier_conditional :
    MShiftRotations.vanishing_width_shift_rotations_type →
      MShiftMultiplier.vanishing_width_shift_multiplier_type := by
  intro rotations c μ Γ U r m x q ζ hhist
  obtain ⟨ε, w, C, hε, hw, hC, a, b, T, l, h, s, η, hThird, hη, hsel, hdist,
    χs, ψs, χt, ψt, ωI, ωP, hcharts, hnI, hnP, hI, hP⟩ :=
    rotations c μ Γ U r m x q ζ hhist
  let F := freeFilter U
  let y := fun n => lagPoint c (x n) (q n)
  let V := fun n => lagPiece c Γ (x n) (q n) m
  let u := fun n j => (lagHeight c Γ (x n) (q n) m j).toReal
  let t := fun n => s n - T n
  let A := fun n => (Real.exp (-u n (s n)) : ℂ)
  let B := fun n => (Real.exp (-u n (t n)) : ℂ)
  let I := fun n z => ψt n (χs n z)
  let P := fun n z => ψt n ((Exp.f c)^[T n] (χs n z))
  have hΓ : PuzzleBoundary c Γ := hhist.1.2.1
  have hdata : ∀ᶠ n in F, 0 < T n ∧ t n ≤ b n ∧
      V n (s n) ⊆ V n (t n) ∧ MapsTo ((Exp.f c)^[T n]) (V n (s n)) (V n (t n)) ∧
      ε / 2 ≤ (Geometry.green (centralPiece c Γ (m + b n)) 0 (Exp.a c (T n))).toReal := by
    filter_upwards [hThird.1, hsel] with n hth hh
    obtain ⟨ha, hal, hlh, hhb, hbq, hT, hab, hwa, hwaT, hwT, hret, hg, hE, hsub⟩ := hth
    obtain ⟨hs₁, hs₂, hact, htact, hu, hηn, hratio, heq⟩ := hh
    have hTs : T n ≤ s n := by omega
    exact ⟨by omega, Nat.le_trans (Nat.sub_le _ _) (by omega),
      (hsub (s n) (by omega) (by omega) hact).2,
      shift_iterate_maps hact.1 hTs hact, hg⟩
  have hmarks : ∀ᶠ n in F, A n ∈ unitDisk ∧ B n ∈ unitDisk := by
    filter_upwards [hsel, hcharts] with n hs hc
    obtain ⟨hcs, hct, hsa, hta, _⟩ := hc
    have es : ψs n 0 = A n := hsa
    have et : ψt n 0 = B n := hta
    exact ⟨es ▸ hcs.1.2.2.2.1 hs.2.2.1.2, et ▸ hct.1.2.2.2.1 hs.2.2.2.1.2⟩
  have hB : Tendsto B F (𝓝 1) := by
    apply rotation_mark_of_omission (fun _ => ENNReal.toReal_nonneg) hnP hP
    filter_upwards [hdata, hsel, hcharts] with n hd hs hc z hz
    have hχ := hc.1.1.2.2.1 hz
    intro he
    have he' : ψt n ((Exp.f c)^[T n] (χs n z)) = ψt n 0 := he.trans hc.2.2.2.1.symm
    have hi := biholomorphic_injective
      (show BiholomorphicPair (V n (t n)) unitDisk (ψt n) (χt n) from
        ⟨hc.2.1.1.2.1, hc.2.1.1.1, hc.2.1.1.2.2.2.1, hc.2.1.1.2.2.1,
          hc.2.1.1.2.2.2.2.2, hc.2.1.1.2.2.2.2.1⟩)
    exact iterate_ne_zero hΓ.1 hd.1 _ (hi (hd.2.2.2.1 hχ) hs.2.2.2.1.2 he')
  have hIA : Tendsto (fun n => I n (A n)) F (𝓝 1) :=
    hB.congr' (hcharts.mono fun _ hc => hc.2.2.2.2.2.2.2.2.1.symm)
  have hA : Tendsto A F (𝓝 1) :=
    rotation_source_mark (fun _ => ENNReal.toReal_nonneg) hnI hI hIA
  let R := Real.exp (-(ε / 2))
  have hR : 0 < R := Real.exp_pos _
  have hR' : R < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let K := 2 * (1 + 1 / (1 - R) ^ 2)
  have hK' : 0 < 1 / (1 - R) ^ 2 := by positivity [sub_pos.mpr hR']
  have hK : 0 < K := by dsimp [K]; linarith
  have hclose : ∀ᶠ n in F,
      ‖P n (A n) - B n‖ ≤ R / (1 - R) * (1 - ‖B n‖ ^ 2) ∧
      1 - ‖P n (A n)‖ ^ 2 ≤ (1 / (1 - R) ^ 2) * (1 - ‖B n‖ ^ 2) := by
    filter_upwards [hdata, hsel, hcharts] with n hd hs hc
    obtain ⟨hsChart, htChart, hsa, hta, him, hpm, hi0, hp0, hia, hpa⟩ := hc
    obtain ⟨hBmem, hPmem, hpmag⟩ := shift_mark_distance hΓ hε hd.2.1 hs.2.2.2.1
      htChart hd.2.2.2.2 (iterate_ne_zero hΓ.1 hd.1 0)
    have et : ψt n 0 = B n := hta
    have ep : P n (A n) = ψt n (Exp.a c (T n)) := hpa
    rw [et] at hBmem
    rw [← ep] at hPmem
    rw [et, ← ep] at hpmag
    exact disk_mark_comparison hR.le hR' hBmem hPmem hpmag
  have hPA : Tendsto (fun n => P n (A n)) F (𝓝 1) := by
    have hd : Tendsto (fun n => P n (A n) - B n) F (𝓝 0) := by
      have hBn : Tendsto (fun n => 1 - ‖B n‖ ^ 2) F (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hB.norm.pow 2)
      have hupper : Tendsto (fun n => R / (1 - R) * (1 - ‖B n‖ ^ 2)) F (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := R / (1 - R))).mul hBn
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [sub_zero, mul_zero] using squeeze_zero'
        (Eventually.of_forall fun n => norm_nonneg (P n (A n) - B n)) (hclose.mono fun _ h => h.1) hupper
    simpa using hd.add hB
  have hrate : ∀ᶠ n in F, 1 - ‖I n (A n)‖ ^ 2 ≤ K * (1 - ‖A n‖ ^ 2) ∧
      1 - ‖P n (A n)‖ ^ 2 ≤ K * (1 - ‖A n‖ ^ 2) := by
    filter_upwards [hclose, hsel, hcharts, hmarks, hη.eventually (eventually_lt_nhds zero_lt_one)]
      with n hc hs hch hm hηn
    have hheight : u n (t n) ≤ 2 * u n (s n) :=
      (hs.2.2.2.2.2.2.1).trans (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)
    have hexp : ‖A n‖ ^ 2 ≤ ‖B n‖ := by
      simp only [A, B, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul, Nat.cast_ofNat]
      exact Real.exp_le_exp.mpr (by linarith)
    have hdef : 1 - ‖B n‖ ^ 2 ≤ 2 * (1 - ‖A n‖ ^ 2) := by
      nlinarith [sq_nonneg (1 - ‖B n‖)]
    have ha0 := disk_defect_pos hm.1
    constructor
    · have ei : I n (A n) = B n := hch.2.2.2.2.2.2.2.2.1
      rw [ei]
      exact hdef.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) ha0.le)
    · exact hc.2.trans ((mul_le_mul_of_nonneg_left hdef hK'.le).trans (by
        dsimp [K]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ha0.le]))
  have eI : ωI = 1 := rotation_fixed_by_marks hnI hI hA hIA (by
    filter_upwards [hmarks, hcharts, hrate] with n hm hc hr
    exact ⟨hm.1, hc.2.2.2.2.1, hr.1⟩)
  have eP : ωP = 1 := rotation_fixed_by_marks hnP hP hA hPA (by
    filter_upwards [hmarks, hcharts, hrate] with n hm hc hr
    exact ⟨hm.1, hc.2.2.2.2.2.1, hr.2⟩)
  have hIid : HolomorphicConvergesOn F (fun _ => unitDisk) unitDisk I id := by
    change HolomorphicConvergesOn F (fun _ => unitDisk) unitDisk I (fun z => ωI * z) at hI
    rw [eI] at hI
    change HolomorphicConvergesOn F (fun _ => unitDisk) unitDisk I (fun z => z)
    simpa only [one_mul] using hI
  have hPid : HolomorphicConvergesOn F (fun _ => unitDisk) unitDisk P id := by
    change HolomorphicConvergesOn F (fun _ => unitDisk) unitDisk P (fun z => ωP * z) at hP
    rw [eP] at hP
    change HolomorphicConvergesOn F (fun _ => unitDisk) unitDisk P (fun z => z)
    simpa only [one_mul] using hP
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hI0 : Tendsto (fun n => I n 0) F (𝓝 0) :=
    (hIid.2.2 isCompact_singleton (singleton_subset_iff.mpr h0)).2.tendsto_at (mem_singleton _)
  have hχ : ∀ᶠ n in F, Base.UnivalentOn unitDisk (χt n) := by
    filter_upwards [hcharts] with n hc
    exact ⟨hc.2.1.1.1, biholomorphic_injective hc.2.1.1⟩
  have hratio := shift_koebe_ratio hχ hI0
  have hder := (shift_deriv_limit hPid).div (hratio.mul (shift_deriv_limit hIid))
    (by norm_num : (1 : ℂ) * 1 ≠ 0)
  have hlim : Tendsto (fun n => deriv ((Exp.f c)^[T n]) (y n (s n))) F (𝓝 1) := by
    have hdlim : Tendsto (fun n => deriv (P n) 0 /
        (deriv (χt n) (I n 0) / deriv (χt n) 0 * deriv (I n) 0)) F (𝓝 1) := by
      change Tendsto (fun n => deriv (P n) 0 /
        (deriv (χt n) (I n 0) / deriv (χt n) 0 * deriv (I n) 0)) F (𝓝 (1 / (1 * 1))) at hder
      rwa [mul_one, div_one] at hder
    apply hdlim.congr'
    filter_upwards [hdata, hcharts, (shift_deriv_limit hIid).eventually_ne (by norm_num : (1 : ℂ) ≠ 0),
      hratio.eventually_ne (by norm_num : (1 : ℂ) ≠ 0)] with n hd hc hdI hRne
    obtain ⟨hcs, hct, hsα, htα, hi, hp, hi0, hp0, hia, hpa⟩ := hc
    have hnχ0 : deriv (χt n) 0 ≠ 0 := by
      intro he
      simp [he] at hRne
    have hnχI : deriv (χt n) (I n 0) ≠ 0 := by
      intro he
      simp [he] at hRne
    have hg := (hasDerivAt_iterate c (T n) (χs n 0)).differentiableAt
    have heq := shift_derivative_eq hcs.1 hct.1 hd.2.2.1 hd.2.2.2.1 hg hp0
    change deriv (χt n) (I n 0) * deriv (I n) 0 * deriv ((Exp.f c)^[T n]) (χs n 0) =
      deriv (χt n) 0 * deriv (P n) 0 at heq
    rw [hcs.2] at heq
    apply (div_eq_iff (mul_ne_zero (div_ne_zero hnχI hnχ0) hdI)).mpr
    field_simp
    linear_combination -heq
  exact ⟨ε, w, C, hε, hw, hC, a, b, T, l, h, s, η, hThird, hη, hsel, hdist,
    χs, ψs, χt, ψt, K, hK, hcharts, hA, hB, hPA, hrate, hIid, hPid, hlim⟩

end YeChenExp

theorem _root_.«YeChenExp».«vanishing_width_shift_multiplier» : _root_.«Specs».«YeChenExp».«MShiftMultiplier».«vanishing_width_shift_multiplier_type» :=
  @_root_.«YeChenExp».«vanishing_width_shift_multiplier_conditional» (@_root_.«YeChenExp».«vanishing_width_shift_rotations»)
