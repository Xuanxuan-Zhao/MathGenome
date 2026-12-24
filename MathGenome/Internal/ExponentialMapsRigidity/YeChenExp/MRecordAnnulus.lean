import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRecordAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M122
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M123
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MOverlap
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.COverlap
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M122
noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.MRecordAnnulus
open Specs.YeChenExp.COverlap (affineReturn vertical)
open Specs.YeChenExp.CReturnDef (ReturnData)
open Specs.YeChenExp.MCompactSetup
open MCompactSetup (mem_affineTimes_iff)
open Specs.YeChenExp.Limits (FreeUltrafilter freeFilter)

local notation "expMap" => Specs.YeChenExp.Exp.f

variable {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}

local instance (u : FreeUltrafilter) : (freeFilter u).NeBot := by
  change u.1.toFilter.NeBot
  infer_instance

private theorem backward_stays (d : CompactData c μ) (j : ℕ) : (d.g^[j]) d.x ∈ d.K :=
  (show MapsTo d.g d.K d.K from fun _ hz =>
    MCompactSetup.CompactData.inverse_image_K d ▸ mem_image_of_mem d.g hz).iterate j d.x_mem_K

private theorem forward_undo_backward (d : CompactData c μ) (j : ℕ) :
    ((expMap c)^[j]) ((d.g^[j]) d.x) = d.x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply (expMap c), iterate_succ_apply' d.g]
    have hz := backward_stays d j
    have hz' : (d.g^[j]) d.x ∈ expMap c '' d.U :=
      (MCompactSetup.CompactData.subset_stepDomain d hz).2
    rw [d.inversePair.2.2.2.2.2 hz', ih]

private theorem return_distance_pos (d : CompactData c μ) {j : ℕ} (hj : 0 < j) :
    0 < backwardDistance d j := by
  apply norm_pos_iff.mpr
  intro h
  have he := forward_undo_backward d j
  rw [sub_eq_zero.mp h] at he
  exact d.no_periodic _ _ d.x_mem_K ⟨hj, he⟩

private theorem exists_small_return (d : CompactData c μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, backwardDistance d m < ε := by
  obtain ⟨m, hm, hdist⟩ := d.backward_recurrent ε hε 1
  exact ⟨m, hm, by simpa [backwardDistance, mem_ball, dist_eq_norm] using hdist⟩

theorem backward_records_unbounded_conditional : backward_records_unbounded_type := by
  intro c μ d N
  have hmin (m : ℕ) : ∃ ε : ℝ, 0 < ε ∧
      ∀ j : ℕ, 0 < j → j ≤ m → ε ≤ backwardDistance d j := by
    induction m with
    | zero => exact ⟨1, zero_lt_one, fun j hj hj' => by omega⟩
    | succ m ih =>
      obtain ⟨ε, hε, hmin⟩ := ih
      refine ⟨min ε (backwardDistance d (m + 1)),
        lt_min hε (return_distance_pos d (by omega)), ?_⟩
      intro j hj hj'
      by_cases h : j ≤ m
      · exact (min_le_left ..).trans (hmin j hj h)
      · have : j = m + 1 := by omega
        subst j
        exact min_le_right ..
  obtain ⟨ε, hε, hmin⟩ := hmin N
  have hex : ∃ j : ℕ, 0 < j ∧ backwardDistance d j < ε := exists_small_return d hε
  let p := Nat.find hex
  have hp := Nat.find_spec hex
  refine ⟨p, lt_of_not_ge fun h => hp.2.not_ge (hmin p hp.1 h), hp.1, ?_⟩
  intro j hj hjp
  exact hp.2.trans_le (le_of_not_gt fun h => Nat.find_min hex hjp ⟨hj, h⟩)

private theorem record_separation (d : CompactData c μ) {p T : ℕ}
    (h : ConsecutiveBackwardRecords d p T) {j : ℕ} (hj : 0 < j) (hjT : j < T) :
    backwardDistance d p ≤ backwardDistance d j := by
  by_contra! hsmall
  have hex : ∃ k : ℕ, 0 < k ∧ backwardDistance d k < backwardDistance d p :=
    ⟨j, hj, hsmall⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex ⟨hj, hsmall⟩
  have hpk : p < k := by
    by_contra! hkp
    rcases hkp.eq_or_lt with he | hl
    · exact hk.2.ne (congrArg (backwardDistance d) he)
    · exact hk.2.not_gt (h.1.2 k hk.1 hl)
  exact h.2.2.2 k hpk (hkj.trans_lt hjT) ⟨hk.1, fun l hl hlk =>
    hk.2.trans_le (le_of_not_gt fun hb => Nat.find_min hex hlk ⟨hl, hb⟩)⟩

private theorem record_scale_tends (d : CompactData c μ) (p : ℕ → ℕ)
    (hp : ∀ n, StrictBackwardRecord d (p n)) (hpInf : Tendsto p (freeFilter ultra) atTop) :
    Tendsto (fun n => ‖recordDisplacement d p n‖) (freeFilter ultra) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm, hsmall⟩ := exists_small_return d hε
  filter_upwards [(tendsto_atTop.mp hpInf) (m + 1)] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  exact ((hp n).2 m hm (by omega)).trans hsmall

@[simp] private theorem normalized_positive_zero (d : CompactData c μ) (s : Rescaling ultra)
    (n j : ℕ) :
    normalizedReturn d s n (j : ℤ) 0 = ((d.g^[j]) d.x - d.x) / s.eta n := by
  simp [normalizedReturn, tauInv, phi, signedIterate, tau]

private theorem affine_mark_tendsto (d : CompactData c μ) (s : Rescaling ultra)
    {j : ℕ → ℤ} {a b : ℂ} (h : HasAffineLimit d s j a b) :
    Tendsto (fun n => normalizedReturn d s n (j n) 0) (freeFilter ultra) (𝓝 b) := by
  simpa using (h.2.2 (isCompact_singleton (x := (0 : ℂ))) (subset_univ _)).2.tendsto_at
    (mem_singleton (0 : ℂ))

private theorem limit_norm_ge_one (d : CompactData c μ) (s : Rescaling ultra)
    (j : ℕ → ℕ) {a b : ℂ} (h : HasAffineLimit d s (fun n => (j n : ℤ)) a b)
    (hsep : ∀ᶠ n in freeFilter ultra, scale s n ≤ backwardDistance d (j n)) :
    1 ≤ ‖b‖ := by
  apply ge_of_tendsto (affine_mark_tendsto d s h).norm
  filter_upwards [hsep] with n hn
  rw [normalized_positive_zero, Complex.norm_div]
  change 1 ≤ backwardDistance d (j n) / scale s n
  exact (le_div_iff₀ (MCompactSetup.scale_pos s n)).mpr (by simpa only [one_mul] using hn)

private theorem collinear_with_one {z : ℂ} (hz : ¬ LinearIndependent ℝ ![(1 : ℂ), z]) :
    (z.re : ℂ) = z := by
  by_contra h
  have hz' : z.im ≠ 0 := fun hi => h (Complex.ext (by simp) (by simp [hi]))
  apply hz
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hm : (a 0 : ℂ) + (a 1 : ℂ) * z = 0 := by
    simpa [Fin.sum_univ_two, Complex.real_smul] using ha
  have hi : a 1 * z.im = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hm
  have h₁ := (mul_eq_zero.mp hi).resolve_right hz'
  have h₀ : a 0 = 0 := by simpa [h₁] using congrArg Complex.re hm
  fin_cases i <;> assumption

private theorem rotated_forward_limit (d : CompactData c μ) (s : Rescaling ultra)
    (t : ℕ → ℕ) (θ : ℝ)
    (h : HasAffineLimit d s (fun n => -(t n : ℤ)) 1 (θ : ℂ)) :
    TendstoLocallyUniformly
      (fun n => affineReturn (expMap c) d.x (s.eta n * Complex.I) (t n))
      (vertical (-θ)) (freeFilter ultra) := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  let A : ℂ → ℂ := fun z => Complex.I * z
  have hA : Continuous A := continuous_const.mul continuous_id
  have hel := (h.2.2 (hK.image hA) (subset_univ _)).2
  rw [Metric.tendstoUniformlyOn_iff] at hel ⊢
  intro ε hε
  have hsign : ∀ᶠ n in freeFilter ultra, ∀ Z : ℂ,
      affineReturn (expMap c) d.x (s.eta n * Complex.I) (t n) Z =
        normalizedReturn d s n (-(t n : ℤ)) (A Z) / Complex.I := by
    apply Eventually.of_forall
    intro n Z
    have hiter : signedIterate (expMap c) d.g (-(t n : ℤ)) = (expMap c)^[t n] := by
      rcases Nat.eq_zero_or_pos (t n) with he | hp
      · simp [he, signedIterate]
      · rw [signedIterate, ite_eq_right (by omega)]
        simp
    simp only [affineReturn, normalizedReturn, comp_apply, tauInv, phi, hiter, tau, A]
    rw [← mul_assoc, div_div]
  filter_upwards [hel ε hε, hsign] with n hn hsign_n Z hZ
  specialize hn (A Z) (mem_image_of_mem A hZ)
  have hlim : vertical (-θ) Z = (1 * A Z + (θ : ℂ)) / Complex.I := by
    apply (eq_div_iff Complex.I_ne_zero).mpr
    simp only [vertical, Complex.ofReal_neg, one_mul, A]
    linear_combination (-(θ : ℂ)) * Complex.I_sq
  rw [hsign_n, hlim, dist_eq_norm, ← sub_div, Complex.norm_div, Complex.norm_I, div_one]
  simpa only [dist_eq_norm] using hn

set_option maxHeartbeats 600000 in
theorem record_return_data_conditional
    (separated : Specs.YeChenExp.M122.separatedTranslation_type) : record_return_data_type := by
  intro c μ d ultra p T hrec hpInf
  let s : Rescaling ultra :=
    ⟨recordDisplacement d p, fun n => norm_pos_iff.mp (return_distance_pos d (hrec n).1.1),
      record_scale_tends d p (fun n => (hrec n).1) hpInf⟩
  have hpos : ∀ᶠ n in freeFilter ultra, 0 < p n ∧ p n < T n :=
    Eventually.of_forall fun n => ⟨(hrec n).1.1, (hrec n).2.2.1⟩
  have hsep : ∀ n j, 0 < j → j < T n → scale s n ≤ backwardDistance d j :=
    fun n j hj hT => record_separation d (hrec n) hj hT
  have hTr (n : ℕ) : backwardDistance d (T n) ≤ scale s n :=
    ((hrec n).2.1.2 _ (hrec n).1.1 (hrec n).2.2.1).le
  have htranslate (r : ℕ → ℕ) (hr₀ : ∀ n, 0 < r n) (hrT : ∀ n, r n ≤ T n)
      (hrb : ∀ n, backwardDistance d (r n) ≤ scale s n) :=
    separated d s r (Eventually.of_forall hr₀)
      ⟨1, zero_lt_one, Eventually.of_forall (fun n => by simpa [backwardDistance] using hrb n)⟩
      ⟨1, zero_lt_one, Eventually.of_forall fun n j hj hjr => by
        simpa [backwardDistance] using hsep n j hj (hjr.trans_le (hrT n))⟩
  obtain ⟨v, hv⟩ := htranslate p (fun n => (hrec n).1.1)
    (fun n => (hrec n).2.2.1.le) (fun _ => le_rfl)
  have hv₁ : v = 1 := by
    apply tendsto_nhds_unique (affine_mark_tendsto d s hv)
    apply tendsto_const_nhds.congr
    intro n
    rw [normalized_positive_zero]
    exact (div_self (s.eta_ne_zero n)).symm
  subst v
  obtain ⟨b, hb⟩ := htranslate T (fun n => (hrec n).2.1.1) (fun _ => le_rfl) hTr
  have hbReal : (b.re : ℂ) = b :=
    collinear_with_one (M123.translation_vectors_collinear d s _ _ _ _ hv hb)
  have hbNorm : ‖b‖ ≤ 1 := by
    apply le_of_tendsto' (affine_mark_tendsto d s hb).norm
    intro n
    rw [normalized_positive_zero, Complex.norm_div]
    change backwardDistance d (T n) / scale s n ≤ 1
    exact (div_le_iff₀ (MCompactSetup.scale_pos s n)).mpr (by simpa only [one_mul] using hTr n)
  let q := fun n => T n - p n
  have hqTimes : ∀ n, 0 < q n ∧ q n < T n := fun n => by
    have hp := (hrec n).1.1
    have hpt := (hrec n).2.2.1
    dsimp [q]
    omega
  have hq := MAffineTimes.affine_add d s _ _ _ _ _ _
    (MAffineTimes.affine_neg d s _ _ _ hv) hb
  have hq' : HasAffineLimit d s (fun n => (q n : ℤ)) 1 (b - 1) := by
    simp only [inv_one, one_mul] at hq
    rw [sub_eq_add_neg, add_comm b]
    apply MCompactSetup.HasAffineLimit.congr_time hq
    apply Eventually.of_forall
    intro n
    have hpt := (hrec n).2.2.1
    dsimp [q]
    omega
  have hqNorm := limit_norm_ge_one d s q hq'
    (Eventually.of_forall fun n => hsep n _ (hqTimes n).1 (hqTimes n).2)
  have hbAbs : |b.re| ≤ 1 := (Complex.abs_re_le_norm b).trans hbNorm
  have hbNonpos : b.re ≤ 0 := by
    have hab : 1 ≤ |b.re - 1| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hbReal, Complex.ofReal_one]
      exact hqNorm
    rw [abs_of_nonpos (by linarith [(abs_le.mp hbAbs).2])] at hab
    linarith
  let β := -b.re
  have hβ₀ : 0 ≤ β := neg_nonneg.mpr hbNonpos
  have hβ₁ : β ≤ 1 := by dsimp [β]; linarith [(abs_le.mp hbAbs).1]
  have hβ : -(β : ℂ) = b := by simp [β, hbReal]
  have hTp : HasAffineLimit d s (fun n => (T n : ℤ)) 1 (-(β : ℂ)) := hβ ▸ hb
  have hfp := rotated_forward_limit d s p (-1)
    (by simpa using MAffineTimes.affine_neg d s _ _ _ hv)
  have hfT := rotated_forward_limit d s T β
    (by simpa using MAffineTimes.affine_neg d s _ _ _ hTp)
  let M := fun (t : ℕ → ℕ) n => affineReturn (expMap c) d.x (s.eta n * Complex.I) (t n)
  have hov : ∀ (t : ℕ → ℕ) (Z : ℕ → ℂ),
      (∀ᶠ n in freeFilter ultra, 0 < t n ∧ t n < T n) →
      (∃ R : ℝ, ∀ᶠ n in freeFilter ultra, ‖Z n‖ ≤ R ∧ ‖M t n (Z n)‖ ≤ R) →
      ∃ θ : ℝ, 1 ≤ |θ| ∧
        TendstoLocallyUniformly (M t) (vertical θ) (freeFilter ultra) := by
    intro t Z ht hbounded
    obtain ⟨R, hR⟩ := hbounded
    have hP : ∀ᶠ n in freeFilter ultra, 0 < (T n : ℤ) :=
      Eventually.of_forall fun n => by exact_mod_cast (hrec n).2.1.1
    let z := fun n => Complex.I * Z n
    let w := fun n => Complex.I * M t n (Z n)
    have hover := MOverlap.overlap_affine d s (fun n => (T n : ℤ)) 1 b hP hb
      (fun n => -(t n : ℤ)) (fun _ => 0) z w 1 R
    have hmatch : ∀ᶠ n in freeFilter ultra,
        |((-(t n : ℤ)) : ℝ)| ≤ 1 * ((T n : ℤ) : ℝ) ∧
        |((0 : ℤ) : ℝ)| ≤ 1 * ((T n : ℤ) : ℝ) ∧
        z n ∈ closedBall 0 R ∧ w n ∈ closedBall 0 R ∧
        phi d s n (-(t n : ℤ)) (z n) = phi d s n 0 (w n) := by
      filter_upwards [ht, hR] with n hn hRn
      have htR : (t n : ℝ) ≤ T n := by exact_mod_cast hn.2.le
      refine ⟨by simpa using htR, by simp, ?_, ?_, ?_⟩
      · simpa [z, mem_closedBall, dist_zero_right, norm_mul] using hRn.1
      · simpa [w, mem_closedBall, dist_zero_right, norm_mul] using hRn.2
      have hneg : ¬ (0 : ℤ) ≤ -(t n : ℤ) := by omega
      simp only [phi, comp_apply, signedIterate, ite_eq_right hneg, neg_neg, Int.toNat_natCast,
        le_refl, ite_true, Int.toNat_zero, iterate_zero, id_eq, tau, z, w, M, affineReturn]
      rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero (s.eta_ne_zero n) Complex.I_ne_zero),
        add_sub_cancel]
    obtain ⟨A, B, hab⟩ := (mem_affineTimes_iff d s
      (fun n => -(t n : ℤ) - 0)).mp (hover (by simpa only [Int.cast_neg] using hmatch)).1
    simp only [sub_zero] at hab
    have hA := MAffineTimes.affine_translation d s _ 1 hv one_ne_zero _ A B hab
    subst A
    have hB := collinear_with_one (M123.translation_vectors_collinear d s _ _ _ _ hv hab)
    have hback := MAffineTimes.affine_neg d s _ _ _ hab
    simp only [neg_neg, inv_one, one_mul] at hback
    have hsize := limit_norm_ge_one d s t hback
      (by filter_upwards [ht] with n hn using hsep n _ hn.1 hn.2)
    refine ⟨-B.re, ?_, ?_⟩
    · rwa [← hB, ← Complex.ofReal_neg, Complex.norm_real, Real.norm_eq_abs] at hsize
    · have hB' : HasAffineLimit d s (fun n => -(t n : ℤ)) 1 (B.re : ℂ) := by
        rwa [hB]
      simpa [M] using rotated_forward_limit d s t B.re hB'
  have hfp' : TendstoLocallyUniformly (M p) (vertical 1) (freeFilter ultra) := by
    simpa [M] using hfp
  refine ⟨s, β, rfl, hβ₀, hβ₁, hv, hTp, hfp', hfT, hov, ?_⟩
  apply consecutiveReturnOverlap ultra.1 (expMap c) (fun _ => d.x)
    (fun n => s.eta n * Complex.I) p T β
    (fun z => ((Complex.hasDerivAt_exp z).const_mul c).differentiableAt) ?_
    (fun n => mul_ne_zero (s.eta_ne_zero n) Complex.I_ne_zero) hpos hβ₀ hβ₁ hfp' hfT hov
  exact ⟨0, 1, fun h => by
    have he : (c : ℂ) = c * Complex.exp 1 := by simpa [Specs.YeChenExp.Exp.f] using h
    have h' : (1 : ℂ) = Complex.exp 1 := mul_left_cancel₀ d.standing.1 (by simpa using he)
    have hr := congrArg Complex.re h'
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_re] at hr
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne hr⟩


open Specs.YeChenExp.CAnnulusDef
open Specs.YeChenExp.CReturnDef (returnTime returnHeight returnStrip returnRectangle)
open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open Specs.YeChenExp.Jordan (JordanBoundarySides)
open Topology

open private section_sides period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private annulus_preimage from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
open private height_cells height_cells_finite sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem record_section_sides {H : ℝ} {Φ : ℝ → AddCircle H → ℂ} {x : ℝ}
    {γ : Specs.YeChenExp.JordanSides.RegularJordanLoop}
    (hH : 0 < H)
    (hγ : ∀ t : ℝ, γ.curve (t : Specs.YeChenExp.JordanSides.ParameterCircle) = Φ x (↑(H*t))) :
    ∃ E, JordanBoundarySides (annulusCrossSection Φ x) (annulusInnerDisk Φ x) E := by
  obtain ⟨heq, E, h⟩ := section_sides hH hγ
  refine ⟨E, h.open_inside, h.open_outside, h.connected_inside, h.connected_outside,
    h.bounded_inside, h.unbounded_outside, h.disjoint, ?_, ?_, ?_⟩
  · change annulusInnerDisk Φ x ∪ E = (range (Φ x))ᶜ
    rw [← heq]
    exact h.union_eq
  · exact h.frontier_inside.trans heq
  · exact h.frontier_outside.trans heq

private theorem restrict_annulus_nesting {H A G α γ σ : ℝ}
    {Φ : ℝ → AddCircle H → ℂ} {F : ℂ → ℂ}
    (hsub : Icc α γ ⊆ Icc A G) (h : AnnulusNestingOn Φ F A G σ) :
    AnnulusNestingOn Φ F α γ σ := by
  obtain ⟨he, hr, hb, hn⟩ := h
  let inc : Icc α γ → Icc A G := fun x => ⟨x.1, hsub x.2⟩
  have hi : IsEmbedding inc := by
    exact (IsEmbedding.of_comp_iff (g := (Subtype.val : Icc A G → ℝ))
      IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal
  exact ⟨he.comp (hi.prodMap IsEmbedding.id),
    fun x hx => hr x (hsub hx), fun x hx => hb x (hsub hx),
    fun s hs t ht hst => hn s (hsub hs) t (hsub ht) hst⟩

private theorem record_section_mark (d : CompactData c μ) (p q : ℕ → ℕ)
    (β : ℝ) (n : ℕ) (U V : Set ℂ) (hp : 0 < p n) (hq : 0 < q n) (hb : 0 < 1 + β) :
    d.x ∈ annulusCrossSection
      (annulusPhi (expMap c) (recordChart d p n) U V (p n) (q n) 1 (1 + β)) 0 := by
  have hH := period_positive hp hq zero_lt_one hb
  have hcells := (height_cells_finite hp hq zero_lt_one hb).2
  have hj : 0 < Specs.YeChenExp.CReturnDef.returnSliceCount (p n) (q n) := by
    obtain ⟨j, _, hj, _, _⟩ := hcells 0
    exact Nat.zero_lt_of_lt hj
  have hB := annulusBaseHeight_zero (p n) (q n) 1 (1 + β)
  have hB' := annulusBaseHeight_succ (p n) (q n) 1 (1 + β) 0
  simp only [zero_add, hB, sub_zero] at hB'
  have hℓ := (lt_min zero_lt_one hb).trans_le (sliceHeight_bounds (p n) (q n) 1 (1 + β) 0).1
  refine ⟨(0 : ℝ), ?_⟩
  rw [annulusPhi_on_slice (j := 0) zero_lt_one hb hH hj ⟨le_rfl, hH⟩
    (by simpa only [Nat.cast_zero, hB, zero_add] using
      (show (0 : ℝ) ∈ Ico 0 (annulusBaseHeight (p n) (q n) 1 (1+β) 1) from
        ⟨le_rfl, hB'.symm ▸ hℓ⟩))]
  simp [hB, Specs.YeChenExp.CAnnulusDef.annulusSliceMap,
    Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate,
    Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
    Specs.YeChenExp.CAnnulusDef.annulusTime, recordChart]

/-- Select witnesses for increasingly large tests in a single sequence. -/
private theorem diagonal_choice {ι W : Type*} [Nonempty W] {L : Filter ι}
    (N : ι → ℕ) (hN : Tendsto N L atTop) (P : ℕ → ι → W → Prop)
    (hmono : ∀ ⦃k l i w⦄, k ≤ l → P l i w → P k i w)
    (h : ∀ k, ∀ᶠ i in L, ∃ w, P k i w) :
    ∃ w : ι → W, ∀ k, ∀ᶠ i in L, P k i (w i) := by
  classical
  let k i := Nat.findGreatest (fun k => ∃ w, P k i w) (N i)
  let w (i : ι) : W := if hi : ∃ w, P (k i) i w then hi.choose else Classical.arbitrary W
  refine ⟨w, fun l => ?_⟩
  filter_upwards [h l, tendsto_atTop.mp hN l] with i hi hNi
  have hli : l ≤ k i := Nat.le_findGreatest hNi hi
  have hk : ∃ w, P (k i) i w := Nat.findGreatest_spec (P := fun a => ∃ w, P a i w) hNi hi
  exact hmono hli (by simpa only [w, dite_eq_left hk] using hk.choose_spec)

private def RecordAnnulusTest (d : CompactData c μ) (p T : ℕ → ℕ)
    (β α γ : ℝ) (m n : ℕ) (w : ℝ × Set ℂ × Set ℂ) : Prop :=
  let (σ, U, V) := w
  let Φ := annulusPhi (expMap c) (recordChart d p n) U V (p n) (T n - p n) 1 (1 + β)
  let D := annulusInnerDisk Φ 0
  let ε := 1 / ((m : ℝ) + 1)
  (σ = 1 ∨ σ = -1) ∧
  (∀ u : ℕ, (u : ℝ) ≤ ((m : ℝ) + 1) * (T n : ℝ) →
    AnnulusNestingOn Φ ((expMap c)^[u]) α γ σ) ∧
  (d.x ∈ frontier D ∧ frontier D = annulusCrossSection Φ 0) ∧
  (∀ z ∈ closure D, infDist z d.K < ε) ∧
  ∀ Z ∈ closedBall (0 : ℂ) ((m : ℝ) + 1),
    (ε ≤ σ * Z.re → recordChart d p n Z ∈ D) ∧
    (σ * Z.re ≤ -ε → recordChart d p n Z ∉ closure D)

private theorem record_annulus_test_mono (d : CompactData c μ) (p T : ℕ → ℕ)
    (β α γ : ℝ) {k l n : ℕ} {w : ℝ × Set ℂ × Set ℂ} (hkl : k ≤ l)
    (h : RecordAnnulusTest d p T β α γ l n w) : RecordAnnulusTest d p T β α γ k n w := by
  rcases w with ⟨σ, U, V⟩
  obtain ⟨hσ, hnest, hmark, hnear, hplane⟩ := h
  have hR : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by gcongr
  have he : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
  refine ⟨hσ, fun u hu => hnest u (hu.trans ?_), hmark,
    fun z hz => (hnear z hz).trans_le he, ?_⟩
  · gcongr
  · intro Z hZ
    obtain ⟨hin, hout⟩ := hplane Z (closedBall_subset_closedBall hR hZ)
    exact ⟨fun hh => hin (he.trans hh), fun hh => hout (hh.trans (neg_le_neg he))⟩

set_option maxHeartbeats 850000 in
private theorem exists_record_annulus_test (d : CompactData c μ) (s : Rescaling ultra)
    (p T : ℕ → ℕ) (hrec : ∀ n, ConsecutiveBackwardRecords d (p n) (T n))
    (hs : s.eta = recordDisplacement d p) (β α γ : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hT : HasAffineLimit d s (fun n => (T n : ℤ)) 1 (-(β : ℂ)))
    (hdata : ReturnData ultra.1 (expMap c) univ (recordChart d p) p
      (fun n => T n - p n) 1 (1 + β))
    (m : ℕ) :
    ∀ᶠ n in freeFilter ultra, ∃ w, RecordAnnulusTest d p T β α γ m n w := by
  let q := fun n => T n - p n
  let B := 1 + β
  let R := (m : ℝ) + 1
  let ε := 1 / R
  let A := min α (-R - 2)
  let G := max γ (R + 2)
  have hR : 0 < R := by dsimp [R]; positivity
  have hε : 0 < ε := one_div_pos.mpr hR
  have hA : A < -R := (min_le_right ..).trans_lt (by linarith)
  have hG : R < G := lt_of_lt_of_le (by linarith) (le_max_right ..)
  have hAG : Icc α γ ⊆ Icc A G := Icc_subset_Icc (min_le_left ..) (le_max_left ..)
  have hB : 0 < B := by dsimp [B]; linarith
  have hTot n : returnTime (p n) (q n) = T n := Nat.add_sub_of_le (hrec n).2.2.1.le
  have hTpos n : 0 < T n := (hrec n).2.1.1
  have hp n : 0 < p n := (hrec n).1.1
  have hq n : 0 < q n := Nat.sub_pos_of_lt (hrec n).2.2.1
  have h0AG : (0 : ℝ) ∈ Ioo A G := ⟨hA.trans (neg_lt_zero.mpr hR), hR.trans hG⟩
  have hwide : IsAnnulusInterval univ A G := ⟨h0AG.1.le.trans h0AG.2.le, subset_univ _⟩
  obtain ⟨U, V, σ, hσ, hNest, hChart, _, _⟩ := annulus hdata hwide
  let Φ := fun n => annulusPhi (expMap c) (recordChart d p n) (U n) (V n) (p n) (q n) 1 B
  have h0 (n : ℕ) (C : ℝ) (hC : 0 < C) :
      ((0 : ℕ) : ℝ) ≤ C * (returnTime (p n) (q n) : ℝ) := by
    simpa only [Nat.cast_zero] using mul_nonneg hC.le (Nat.cast_nonneg _)
  have hPlane := hChart A G (fun _ hx => hx) 0 h0AG R hR (-R) R hA
    (by linarith) hG R hR (ε / 2) (by positivity)
  let δ := min (min ((-A) / 4) (G / 4)) 1
  have hδ : 0 < δ := lt_min (lt_min (by linarith [h0AG.1]) (by linarith [h0AG.2])) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right ..
  have hδA : A < -δ := by
    have hh := (min_le_left (min (-A / 4) (G / 4)) (1 : ℝ)).trans (min_le_left ..)
    linarith [h0AG.1]
  have hδG : δ < G := by
    have hh := (min_le_left (min (-A / 4) (G / 4)) (1 : ℝ)).trans (min_le_right ..)
    linarith [h0AG.2]
  have hSmallChart := hChart A G (fun _ hx => hx) 0 h0AG R hR (-δ) δ hδA
    (by linarith) hδG 4 (by norm_num) (δ / 4) (by positivity)
  obtain ⟨hf, _, hIo, hIne, hIord, ha, hb, hpos, hc, hpc, hqc, _⟩ := hdata
  have hHlim := returnHeight_tendsto ultra.1 p q 1 B ha hb
    (returnSliceCount_tendsto ultra.1 (expMap c) univ (recordChart d p) p q 1 B hIo hIne hIord
      ha hb hpos hc hpc hqc)
  have hLargeH : ∀ᶠ n in freeFilter ultra, δ + 2 * (δ / 4) < returnHeight (p n) (q n) 1 B :=
    ((tendsto_atTop.mp hHlim) (3 : ℝ)).mono fun n hn => by linarith
  have hUniv := returnIterates_univalent ultra.1 (expMap c) univ (recordChart d p) p q 1 B
    hf hIo hIord hc hpc hqc 1 zero_lt_one (-δ) δ (-4) 4 (fun _ _ => mem_univ _)
  obtain ⟨δK, hδK, hfill⟩ :=
    MFullness.jordanFillNear d.K d.isCompact_K ⟨d.x, d.x_mem_K⟩ d.connected_compl_K ε hε
  have hP : ∀ᶠ n in freeFilter ultra, 0 < (T n : ℤ) :=
    Eventually.of_forall fun n => by exact_mod_cast hTpos n
  have hnear := MOverlap.bounded_charts d s (fun n => (T n : ℤ)) 1 (-(β : ℂ)) hP hT 1 8 δK
    (by norm_num) hδK
  filter_upwards [hNest R hR, hPlane, hSmallChart, hLargeH, hUniv, hnear]
    with n hNest_n hPlane_n hSmall_n hHlarge hUniv_n hnear_n
  have hH := period_positive (hp n) (hq n) zero_lt_one hB
  have hNest0 := hNest_n 0 (h0 n R hR)
  simp only [iterate_zero] at hNest0
  have hSides (X : ℝ) (hX : X ∈ Icc A G) :=
    let ⟨loop, hloop⟩ := hNest0.2.1 X hX
    record_section_sides hH hloop
  obtain ⟨E, hE⟩ := hSides 0 (Ioo_subset_Icc_self h0AG)
  have hCross : ∀ z ∈ annulusCrossSection (Φ n) 0, infDist z d.K < δK := by
    rintro z ⟨y, rfl⟩
    obtain ⟨j, v, hv, rfl⟩ := (height_cells (hp n) (hq n) zero_lt_one hB).2 y
    have hv₀ := hv.1
    have hv₂ : v ≤ 2 := hv.2.le.trans ((sliceHeight_bounds (p n) (q n) 1 B j).2.trans
      (max_le (by norm_num) (by dsimp [B]; linarith)))
    have hQ : returnRectangle (0 - δ) (0 + δ) (v - δ) (v + δ) ⊆
        returnRectangle (-δ) δ (-4) 4 := by
      intro z hz
      exact ⟨by simpa using hz.1, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    let t := annulusTime (p n) (q n) j
    have ht : t < T n := hTot n ▸ annulusTime_lt (hTot n ▸ hTpos n) j
    have ht' : (t : ℝ) ≤ 1 * (returnTime (p n) (q n) : ℝ) := by
      rw [hTot, one_mul]
      exact_mod_cast ht.le
    obtain ⟨N, hN, hUni⟩ := hUniv_n
    obtain ⟨Z, hZ, _, _, heq⟩ := annulus_preimage (H := returnHeight (p n) (q n) 1 B)
      (Φ := Φ n) (F := annulusIterateChart (expMap c) (recordChart d p n) (p n) (q n) j)
      (x := 0) (v := v) (d := δ) (e := δ / 4)
      (by positivity) (by linarith) hHlarge
      (by simpa using hδA) (by simpa using hδG) hNest0.1
      ⟨N, hQ.trans hN, hUni t ht'⟩
      (fun Z hZ => by
        simpa only [iterate_zero, id_eq] using
          (hSmall_n 0 (h0 n R hR) j).1 Z (hQ hZ))
    have hZ' := hQ hZ
    have hzre : |Z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hZ'.1.1], by linarith [hZ'.1.2]⟩
    have hzim : |Z.im| ≤ 4 := abs_le.mpr hZ'.2
    have hbZ : Complex.I * Z ∈ closedBall (0 : ℂ) 8 := by
      rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, one_mul]
      exact (Complex.norm_le_abs_re_add_abs_im Z).trans (by linarith)
    have habst : |((-(t : ℤ)) : ℝ)| ≤ 1 * ((T n : ℤ) : ℝ) := by
      simp only [Int.cast_natCast, abs_neg, Nat.abs_cast, one_mul]
      exact_mod_cast ht.le
    have helem : -(t : ℤ) ∈ intermediateTimes (-(t : ℤ)) := by
      exact ⟨min_le_right .., le_max_right ..⟩
    have hh := (hnear_n (-(t : ℤ)) (by simpa only [Int.cast_neg] using habst)).2.1 _ helem _ hbZ
    rw [← heq]
    have hi : signedIterate (expMap c) d.g (-(t : ℤ)) = (expMap c)^[t] := by
      rcases Nat.eq_zero_or_pos t with he | hp
      · simp [he, signedIterate]
      · rw [signedIterate, ite_eq_right (by omega)]
        simp
    simpa [phi, hi, tau, hs, Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
      recordChart, t, mul_assoc] using hh
  refine ⟨(σ, U n, V n), hσ, ?_, ?_, hfill _ _ _ hE hCross, ?_⟩
  · intro u hu
    have hu' : (u : ℝ) ≤ R * (returnTime (p n) (q n) : ℝ) := by
      rw [hTot]
      exact hu
    exact restrict_annulus_nesting hAG (hNest_n u hu')
  · exact ⟨hE.frontier_inside ▸ record_section_mark d p q β n (U n) (V n) (hp n) (hq n) hB,
      hE.frontier_inside⟩
  · intro Z hZ
    have hzre := (Complex.abs_re_le_norm Z).trans (by simpa using hZ : ‖Z‖ ≤ R)
    have hzim := (Complex.abs_im_le_norm Z).trans (by simpa using hZ : ‖Z‖ ≤ R)
    have hz : Z ∈ returnRectangle (-R) R (-R) R := ⟨abs_le.mp hzre, abs_le.mp hzim⟩
    have hcc := hPlane_n 0 (h0 n R hR) 0
    have hchart0 (Z : ℂ) :
        Specs.YeChenExp.CAnnulusDef.annulusIterateChart
          (expMap c) (recordChart d p n) (p n) (T n - p n) 0 Z = recordChart d p n Z := by
      simp [Specs.YeChenExp.CAnnulusDef.annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusTime]
    refine ⟨fun hIn => ?_, fun hOut => ?_⟩
    · have hm : ε / 2 ≤ σ * (Z.re - 0) := by rw [sub_zero]; linarith
      simpa only [hchart0, iterate_zero, id_eq, image_id] using hcc.2.2 Z hz hm
    · obtain ⟨X, Y, hX, hErr, _, hEq⟩ := hcc.1 Z hz
      simp only [iterate_zero, id_eq, hchart0] at hEq
      have hXX : 0 < σ * (0 - X) := by
        obtain hσ | hσ := hσ <;> rw [hσ] at hOut ⊢ <;> linarith [(abs_lt.mp hErr).1, (abs_lt.mp hErr).2]
      have hX' := Ioo_subset_Icc_self hX
      have h0' := Ioo_subset_Icc_self h0AG
      have hnested : closure (annulusInnerDisk (Φ n) 0) ⊆ annulusInnerDisk (Φ n) X := by
        rcases le_total X 0 with hX0 | h0X
        · exact (hNest0.2.2.2 X hX' 0 h0' hX0).1.2 X ⟨le_rfl, hX0⟩ 0 ⟨hX0, le_rfl⟩ hXX
        · exact (hNest0.2.2.2 0 h0' X hX' h0X).1.2 X ⟨h0X, le_rfl⟩ 0 ⟨le_rfl, h0X⟩ hXX
      obtain ⟨_, hEX⟩ := hSides X hX'
      have hbd : recordChart d p n Z ∈ frontier (annulusInnerDisk (Φ n) X) :=
        hEX.frontier_inside ▸ ⟨_, hEq⟩
      exact fun hcl => (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hEX.open_inside))
        hbd (hnested hcl)

theorem record_annulus_conditional (separated : Specs.YeChenExp.M122.separatedTranslation_type) :
    record_annulus_type := by
  intro c μ d ultra p T hrec hpInf α γ _hα _hγ
  obtain ⟨s, β, hs, hb₀, hb₁, _, hT, _, _, _, hdata⟩ :=
    record_return_data_conditional separated d ultra p T hrec hpInf
  obtain ⟨w, hw⟩ := diagonal_choice p hpInf (RecordAnnulusTest d p T β α γ)
    (fun _ _ _ _ hkl h => record_annulus_test_mono d p T β α γ hkl h)
    (exists_record_annulus_test d s p T hrec hs β α γ hb₀ hb₁ hT
      (hdata univ isOpen_univ univ_nonempty ordConnected_univ))
  have hs' : ∀ᶠ n in freeFilter ultra, (w n).1 = 1 ∨ (w n).1 = -1 :=
    (hw 0).mono fun n hn => by
      rcases h : w n with ⟨σ, U, V⟩
      rw [h] at hn
      exact hn.1
  obtain ⟨σ, hσ, hsign⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ n in freeFilter ultra, (w n).1 = σ := by
    rcases ultra.1.eventually_or.mp hs' with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  refine ⟨β, σ, fun n => (w n).2.1, fun n => (w n).2.2, hb₀, hb₁, hσ, ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨m, hm⟩ := exists_nat_ge C
    filter_upwards [hw m, hsign] with n hn hsn u hu
    rcases h : w n with ⟨σ', U, V⟩
    simp only [h] at hn hsn ⊢
    change σ' = σ at hsn
    subst σ'
    exact hn.2.1 u (hu.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  · filter_upwards [hw 0] with n hn
    rcases h : w n with ⟨σ', U, V⟩
    simp only [h] at hn ⊢
    exact hn.2.2.1
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_ge (1 / ε)
    have hmε : 1 / ((m : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)]
      have hh := (div_le_iff₀ hε).mp hm
      nlinarith
    filter_upwards [hw m] with n hn z hz
    rcases h : w n with ⟨σ', U, V⟩
    simp only [h] at hn hz ⊢
    exact (hn.2.2.2.1 z hz).trans_le hmε
  · intro R ε hR hε
    obtain ⟨m, hm⟩ := exists_nat_ge (max R (1 / ε))
    have hmR := (le_max_left _ _).trans hm
    have hmε : 1 / ((m : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)]
      have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hm)
      nlinarith
    filter_upwards [hw m, hsign] with n hn hsn Z hZ
    rcases h : w n with ⟨σ', U, V⟩
    simp only [h] at hn hsn ⊢
    change σ' = σ at hsn
    subst σ'
    obtain ⟨hi, ho⟩ := hn.2.2.2.2 Z (closedBall_subset_closedBall (by linarith) hZ)
    exact ⟨fun h => hi (hmε.trans h), fun h => ho (h.trans (neg_le_neg hmε))⟩

end YeChenExp

theorem _root_.«YeChenExp».«backward_records_unbounded» : _root_.«Specs».«YeChenExp».«MRecordAnnulus».«backward_records_unbounded_type» :=
  @_root_.«YeChenExp».«backward_records_unbounded_conditional»
theorem _root_.«YeChenExp».«record_annulus» : _root_.«Specs».«YeChenExp».«MRecordAnnulus».«record_annulus_type» :=
  @_root_.«YeChenExp».«record_annulus_conditional» (@_root_.«YeChenExp».«separatedTranslation»)
theorem _root_.«YeChenExp».«record_return_data» : _root_.«Specs».«YeChenExp».«MRecordAnnulus».«record_return_data_type» :=
  @_root_.«YeChenExp».«record_return_data_conditional» (@_root_.«YeChenExp».«separatedTranslation»)
