import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRecord
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtBasis
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Set.Finite.Lemmas

namespace YeChenII

open Filter Set
open scoped ComplexConjugate

private noncomputable def aligned (b z : ℂ) : ℂ :=
  (conj b / (‖b‖ : ℂ)) * z

private lemma norm_aligned {b : ℂ} (hb : b ≠ 0) (z : ℂ) :
    ‖aligned b z‖ = ‖z‖ := by
  rw [aligned, norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg b), div_self (norm_ne_zero_iff.mpr hb), one_mul]

private lemma aligned_self {b : ℂ} (hb : b ≠ 0) :
    aligned b b = (‖b‖ : ℂ) := by
  rw [aligned, div_mul_eq_mul_div, Complex.conj_mul']
  have hn : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
  rw [pow_two, mul_div_cancel_right₀ _ hn]

private lemma aligned_im (b z : ℂ) :
    (aligned b z).im = translationDet b z / ‖b‖ := by
  rw [aligned, div_mul_eq_mul_div, Complex.div_ofReal_im]
  simp [Complex.mul_im, translationDet, RtTranslationsSpec.translationDet]
  ring

private lemma aligned_add (b z w : ℂ) :
    aligned b (z + w) = aligned b z + aligned b w := by
  simp [aligned, mul_add]

private lemma aligned_sub (b z w : ℂ) :
    aligned b (z - w) = aligned b z - aligned b w := by
  simp [aligned, mul_sub]

private lemma aligned_zsmul (b z : ℂ) (n : ℤ) :
    aligned b (n • z) = n • aligned b z := by
  simp [aligned, zsmul_eq_mul]
  ring

private lemma re_zsmul (n : ℤ) (z : ℂ) : (n • z).re = (n : ℝ) * z.re := by
  simp [zsmul_eq_mul, Complex.mul_re]

private lemma im_zsmul (n : ℤ) (z : ℂ) : (n • z).im = (n : ℝ) * z.im := by
  simp [zsmul_eq_mul, Complex.mul_im]

private lemma norm_sq_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma det_ne_right {b c : ℂ} (h : translationDet b c ≠ 0) : c ≠ 0 := by
  intro hc
  subst c
  exact h (by simp [translationDet, RtTranslationsSpec.translationDet])

private lemma det_ne_left {b c : ℂ} (h : translationDet b c ≠ 0) : b ≠ 0 := by
  intro hb
  subst b
  exact h (by simp [translationDet, RtTranslationsSpec.translationDet])

private lemma some_transverse {b A B : ℂ} (hb : b ≠ 0)
    (hAB : translationDet A B ≠ 0) :
    translationDet b A ≠ 0 ∨ translationDet b B ≠ 0 := by
  by_contra! h
  apply hAB
  have hre : b.re * translationDet A B = 0 := by
    calc
      _ = A.re * translationDet b B - B.re * translationDet b A := by
        unfold translationDet RtTranslationsSpec.translationDet
        ring
      _ = 0 := by rw [h.1, h.2]; ring
  have him : b.im * translationDet A B = 0 := by
    calc
      _ = A.im * translationDet b B - B.im * translationDet b A := by
        unfold translationDet RtTranslationsSpec.translationDet
        ring
      _ = 0 := by rw [h.1, h.2]; ring
  exact (mul_eq_zero.mp hre).resolve_left (fun hr =>
    hb (Complex.ext hr ((mul_eq_zero.mp him).resolve_right hAB)))

private lemma shortest_record {d : ℕ} (f : Rat d) {R : ℝ}
    {Y : ℂ → S} (hR : 16 < R) (hY : PlaneSphereUnivalentOn (disk 0 R) Y)
    (hfin : Set.Finite {p : ℤ × ℂ | RecordedTranslation f.val R Y p.1 p.2})
    (q : ℂ → Prop) (hq : ∀ z, q z → q (-z)) (hq0 : ∀ z, q z → z ≠ 0)
    (hne : ∃ (j : ℤ) (z : ℂ), RecordedTranslation f.val R Y j z ∧ q z) :
    ∃ (j : ℤ) (z : ℂ), 0 < j ∧ RecordedTranslation f.val R Y j z ∧ q z ∧
      ∀ (k : ℤ) (w : ℂ), RecordedTranslation f.val R Y k w → q w → ‖z‖ ≤ ‖w‖ := by
  let T := {p : ℤ × ℂ | RecordedTranslation f.val R Y p.1 p.2 ∧ q p.2}
  have hT : T.Finite := hfin.subset fun _ hp => hp.1
  have hTne : T.Nonempty := by
    obtain ⟨j, z, hz, hqz⟩ := hne
    exact ⟨(j, z), hz, hqz⟩
  obtain ⟨⟨j, z⟩, hz, hmin⟩ := Set.exists_min_image T (fun p => ‖p.2‖) hT hTne
  change RecordedTranslation f.val R Y j z ∧ q z at hz
  have hj : j ≠ 0 := by
    rintro rfl
    exact hq0 z hz.2 (recordedTranslation_timeDeterminesVector f R Y hR hY 0 z 0
      hz.1 (recordedTranslation_zero f.val R Y (by linarith)))
  have hleast (k : ℤ) (w : ℂ) (hw : RecordedTranslation f.val R Y k w) (hqw : q w) :
      ‖z‖ ≤ ‖w‖ := hmin (k, w) ⟨hw, hqw⟩
  by_cases hjpos : 0 < j
  · exact ⟨j, z, hjpos, hz.1, hz.2, hleast⟩
  · exact ⟨-j, -z, by omega, recordedTranslation_neg f.val R Y j z hz.1,
      hq z hz.2, fun k w hw hqw => by simpa only [norm_neg] using hleast k w hw hqw⟩

private lemma record_sub_multiple {d : ℕ} (f : Rat d) {R : ℝ} {Y : ℂ → S}
    (hR : 16 < R) (hY : PlaneSphereUnivalentOn (disk 0 R) Y)
    {j t : ℤ} {w c : ℂ} (hw : RecordedTranslation f.val R Y j w)
    (hc : RecordedTranslation f.val R Y t c) (m : ℤ)
    (hbound : ‖w‖ + |(m : ℝ)| * ‖c‖ ≤ Real.sqrt R) :
    RecordedTranslation f.val R Y (j - m * t) (w - m • c) := by
  have step (s : ℤ) (v : ℂ) (hv : RecordedTranslation f.val R Y s v) (n : ℕ)
      (hn : ‖w‖ + (n : ℝ) * ‖v‖ ≤ Real.sqrt R) :
      RecordedTranslation f.val R Y (j - (n : ℤ) * s) (w - n • v) := by
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      have hmono : (n : ℝ) * ‖v‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖v‖ := by
        gcongr
        exact Nat.le_succ n
      have hstep := ih (by linarith)
      have hsize : ‖w - (n + 1) • v‖ ≤ Real.sqrt R :=
        (norm_sub_le _ _).trans ((add_le_add (le_refl _) norm_nsmul_le).trans hn)
      rw [succ_nsmul, ← sub_sub] at hsize
      have hr := recordedTranslation_sub f R Y hR hY _ _ _ _ hstep hv hsize
      rw [Nat.cast_succ, add_mul, one_mul, succ_nsmul, ← sub_sub, ← sub_sub]
      exact hr
  cases m with
  | ofNat n =>
    have hb : ‖w‖ + (n : ℝ) * ‖c‖ ≤ Real.sqrt R := by
      simpa [Int.cast_ofNat, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] using hbound
    simpa using step t c hc n hb
  | negSucc n =>
    have hb : ‖w‖ + ((n + 1 : ℕ) : ℝ) * ‖-c‖ ≤ Real.sqrt R := by
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)] at hbound
      simpa using hbound
    have hcast : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hcast, neg_mul, neg_zsmul, sub_neg_eq_add, sub_neg_eq_add]
    simpa [mul_neg, nsmul_neg, sub_neg_eq_add] using
      step (-t) (-c) (recordedTranslation_neg f.val R Y t c hc) (n + 1) hb

/-- Rounding a coordinate quotient reduces the remainder to half a step,
and bounds the accumulated length in that coordinate. -/
private lemma round_step (x y : ℝ) (hy : y ≠ 0) :
    let n := round (x / y)
    |x - (n : ℝ) * y| ≤ |y| / 2 ∧ |(n : ℝ)| * |y| ≤ |x| + |y| / 2 := by
  dsimp
  have hfactor : x - (round (x / y) : ℝ) * y =
      (x / y - (round (x / y) : ℝ)) * y := by
    rw [sub_mul, div_mul_cancel₀ _ hy]
  have h := abs_sub_round (x / y)
  have hrem : |x - (round (x / y) : ℝ) * y| ≤ |y| / 2 := by
    rw [hfactor, abs_mul]
    linarith [mul_le_mul_of_nonneg_right h (abs_nonneg y)]
  refine ⟨hrem, ?_⟩
  rw [← abs_mul]
  have htri := abs_sub ((round (x / y) : ℝ) * y - x) (-x)
  rw [sub_neg_eq_add, sub_add_cancel, abs_neg, abs_sub_comm] at htri
  linarith

private lemma shortest_projection {d : ℕ} (f : Rat d) {R : ℝ} {Y : ℂ → S}
    (hR : 16 < R) (hY : PlaneSphereUnivalentOn (disk 0 R) Y)
    {M : ℝ} (hcut : 2 * M ≤ Real.sqrt R)
    {h t : ℤ} {b c : ℂ} (hb : b ≠ 0) (hbM : ‖b‖ ≤ M) (hcM : ‖c‖ ≤ M)
    (hshort : RtBasisSpec.ShortestRecordedPair f.val R Y h t b c) :
    |(aligned b c).re| ≤ ‖b‖ / 2 := by
  obtain ⟨_, _, hrb, hrc, hdet, _, hcmin⟩ := hshort
  have hplus := recordedTranslation_add f R Y hR hY t h c b hrc hrb
    ((norm_add_le _ _).trans (by linarith))
  have hminus := recordedTranslation_sub f R Y hR hY t h c b hrc hrb
    ((norm_sub_le _ _).trans (by linarith))
  have hdp : translationDet b (c + b) = translationDet b c := by
    simp [translationDet, RtTranslationsSpec.translationDet, Complex.add_re, Complex.add_im]
    ring
  have hdm : translationDet b (c - b) = translationDet b c := by
    simp [translationDet, RtTranslationsSpec.translationDet, Complex.sub_re, Complex.sub_im]
    ring
  have hp := hcmin _ _ hplus (by change translationDet b (c + b) ≠ 0; rw [hdp]; exact hdet)
  have hm := hcmin _ _ hminus (by change translationDet b (c - b) ≠ 0; rw [hdm]; exact hdet)
  have hsq (z : ℂ) : ‖z‖ ^ 2 = (aligned b z).re ^ 2 + (aligned b z).im ^ 2 := by
    rw [← norm_aligned hb z, norm_sq_coords]
  have hp' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hp
  have hm' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hm
  rw [hsq c, hsq (c + b), aligned_add, aligned_self hb] at hp'
  rw [hsq c, hsq (c - b), aligned_sub, aligned_self hb] at hm'
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_zero] at hp' hm'
  have hδ : 0 < ‖b‖ := norm_pos_iff.mpr hb
  refine abs_le.mpr ⟨?_, ?_⟩
  · by_contra! hn
    nlinarith only [hp', mul_pos hδ (show 0 < -‖b‖ - 2 * (aligned b c).re by linarith)]
  · by_contra! hn
    nlinarith only [hm', mul_pos hδ (show 0 < 2 * (aligned b c).re - ‖b‖ by linarith)]

private lemma shortest_transverse {b c : ℂ} (hb : b ≠ 0)
    (hbc : ‖b‖ ≤ ‖c‖) (hproj : |(aligned b c).re| ≤ ‖b‖ / 2) :
    Real.sqrt 3 / 2 * ‖c‖ ≤ |(aligned b c).im| := by
  have hx : |(aligned b c).re| ≤ ‖c‖ / 2 := by linarith
  have hx2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hx
  rw [sq_abs] at hx2
  have hcoords := norm_sq_coords (aligned b c)
  rw [norm_aligned hb] at hcoords
  apply (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp
  rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith only [hx2, hcoords]

private lemma short_basis_reduce {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    {R : ℝ} {Y : ℂ → S}
    (hR : 16 < R) (hY : PlaneSphereUnivalentOn (disk 0 R) Y)
    {h t : ℤ} {b c : ℂ} (hshort : RtBasisSpec.ShortestRecordedPair f.val R Y h t b c)
    (hbc : ‖b‖ ≤ ‖c‖)
    (htrans : Real.sqrt 3 / 2 * ‖c‖ ≤ |(aligned b c).im|)
    {K M : ℝ} (hcM : ‖c‖ ≤ M) (hcut : 6 * K + 3 * M ≤ Real.sqrt R)
    {j : ℤ} {w : ℂ} (hw : RecordedTranslation f.val R Y j w) (hwK : ‖w‖ ≤ K) :
    ∃ a m : ℤ, w = a • b + m • c ∧ j = a * h + m * t := by
  obtain ⟨_, _, hrb, hrc, hdet, hbmin, hcmin⟩ := hshort
  have hb := det_ne_left hdet
  have hδ : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hD : 0 < ‖c‖ := norm_pos_iff.mpr (det_ne_right hdet)
  have hM : 0 ≤ M := hD.le.trans hcM
  have hK : 0 ≤ K := (norm_nonneg w).trans hwK
  let y := (aligned b c).im
  have hsqrt : 1 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hyhalf : ‖c‖ / 2 ≤ |y| := by
    calc
      _ ≤ Real.sqrt 3 / 2 * ‖c‖ := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hsqrt) hD.le]
      _ ≤ _ := htrans
  have hy : y ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hyhalf
    linarith
  let m := round ((aligned b w).im / y)
  let w' := w - m • c
  have hm := round_step (aligned b w).im y hy
  change |(aligned b w).im - (m : ℝ) * y| ≤ |y| / 2 ∧
    |(m : ℝ)| * |y| ≤ |(aligned b w).im| + |y| / 2 at hm
  have hyD : |y| ≤ ‖c‖ :=
    (Complex.abs_im_le_norm (aligned b c)).trans_eq (norm_aligned hb c)
  have hwy : |(aligned b w).im| ≤ ‖w‖ :=
    (Complex.abs_im_le_norm (aligned b w)).trans_eq (norm_aligned hb w)
  have hmLen : |(m : ℝ)| * ‖c‖ ≤ 2 * ‖w‖ + ‖c‖ := by
    nlinarith only [mul_le_mul_of_nonneg_left hyhalf (abs_nonneg (m : ℝ)), hm.2, hwy, hyD]
  have hw'rec : RecordedTranslation f.val R Y (j - m * t) w' :=
    record_sub_multiple f hR hY hw hrc m (by linarith)
  have norm_int_mul (n : ℤ) (z : ℂ) : ‖n • z‖ = |(n : ℝ)| * ‖z‖ := by
    rw [zsmul_eq_mul, norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hw'Len : ‖w'‖ ≤ 3 * ‖w‖ + ‖c‖ := by
    have h := norm_sub_le w (m • c)
    rw [norm_int_mul] at h
    linarith
  have hw'im : (aligned b w').im = (aligned b w).im - (m : ℝ) * y := by
    change (aligned b (w - m • c)).im = _
    rw [aligned_sub, aligned_zsmul, Complex.sub_im, im_zsmul]
  let a := round ((aligned b w').re / ‖b‖)
  let r := w' - a • b
  have ha := round_step (aligned b w').re ‖b‖ hδ.ne'
  change |(aligned b w').re - (a : ℝ) * ‖b‖| ≤ |‖b‖| / 2 ∧
    |(a : ℝ)| * |‖b‖| ≤ |(aligned b w').re| + |‖b‖| / 2 at ha
  rw [abs_of_nonneg hδ.le] at ha
  have hw'x : |(aligned b w').re| ≤ ‖w'‖ :=
    (Complex.abs_re_le_norm (aligned b w')).trans_eq (norm_aligned hb w')
  have hrrec : RecordedTranslation f.val R Y (j - m * t - a * h) r :=
    record_sub_multiple f hR hY hw'rec hrb a (by linarith [ha.2])
  have hrx : |(aligned b r).re| ≤ ‖b‖ / 2 := by
    change |(aligned b (w' - a • b)).re| ≤ _
    simpa only [aligned_sub, aligned_zsmul, aligned_self hb, Complex.sub_re,
      re_zsmul, Complex.ofReal_re] using ha.1
  have hry_eq : (aligned b r).im = (aligned b w').im := by
    change (aligned b (w' - a • b)).im = _
    rw [aligned_sub, aligned_zsmul, aligned_self hb, Complex.sub_im, im_zsmul,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hry : |(aligned b r).im| ≤ ‖c‖ / 2 := by
    rw [hry_eq, hw'im]
    linarith [hm.1]
  have hcoords := norm_sq_coords (aligned b r)
  rw [norm_aligned hb] at hcoords
  have hrlt : ‖r‖ < ‖c‖ := by
    have hx : |(aligned b r).re| ≤ ‖c‖ / 2 := by linarith
    have hx2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hx
    have hy2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hry
    rw [sq_abs] at hx2 hy2
    apply (sq_lt_sq₀ (norm_nonneg _) hD.le).mp
    nlinarith only [hx2, hy2, hcoords, sq_pos_of_pos hD]
  have hrdet : translationDet b r = 0 := by
    by_contra hn
    exact (not_le_of_gt hrlt) (hcmin _ _ hrrec hn)
  have hrim0 : (aligned b r).im = 0 := by simp [aligned_im, hrdet]
  have hrltb : ‖r‖ < ‖b‖ := by
    rw [hrim0, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hcoords
    have heq := (sq_le_sq₀ (norm_nonneg r) (abs_nonneg (aligned b r).re)).mp
      (by rw [sq_abs, hcoords])
    linarith
  have hr0 : r = 0 := by
    by_contra hn
    exact (not_le_of_gt hrltb) (hbmin _ _ hrrec hn)
  have ht0 := recordedTranslation_vectorDeterminesTime f hd R Y hR hY
    (j - m * t - a * h) 0 0 (hr0 ▸ hrrec) (recordedTranslation_zero f.val R Y (by linarith))
  refine ⟨a, m, ?_, by linarith only [ht0]⟩
  have hw0 : w - m • c - a • b = 0 := hr0
  linear_combination hw0

theorem recordedTranslation_shortestBasis : RtBasisSpec.recordedTranslation_shortestBasis_type := by
  intro d f hd R Y M hR hY hJ hcut hex
  obtain ⟨p, u, A, B, hp, hu, hAB, hAM, hBM⟩ := hex
  have hfin := recordedTranslation_finite f hd R Y hR hY hJ
  obtain ⟨h, b, hh, hrb, hb, hbmin⟩ := shortest_record f hR hY hfin
    (fun z => z ≠ 0) (fun _ => neg_ne_zero.mpr) (fun _ hz => hz)
    ⟨p, A, hp, det_ne_left hAB⟩
  have hbM := (hbmin p A hp (det_ne_left hAB)).trans hAM
  have hex : ∃ (j : ℤ) (z : ℂ), RecordedTranslation f.val R Y j z ∧
      translationDet b z ≠ 0 ∧ ‖z‖ ≤ M :=
    (some_transverse hb hAB).elim (fun hA => ⟨p, A, hp, hA, hAM⟩)
      (fun hB => ⟨u, B, hu, hB, hBM⟩)
  obtain ⟨j₀, z₀, hr₀, hd₀, hM₀⟩ := hex
  have hneg (z : ℂ) : translationDet b z ≠ 0 → translationDet b (-z) ≠ 0 := by
    have heq : translationDet b (-z) = -translationDet b z := by
      simp [translationDet, RtTranslationsSpec.translationDet]
      ring
    rw [heq]
    exact neg_ne_zero.mpr
  obtain ⟨t, c, ht, hrc, hdet, hcmin⟩ := shortest_record f hR hY hfin
    (fun z => translationDet b z ≠ 0) hneg (fun _ => det_ne_right) ⟨j₀, z₀, hr₀, hd₀⟩
  have hbc := hbmin t c hrc (det_ne_right hdet)
  have hcM := (hcmin j₀ z₀ hr₀ hd₀).trans hM₀
  have hδ : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hshort : RtBasisSpec.ShortestRecordedPair f.val R Y h t b c :=
    ⟨hh, ht, hrb, hrc, hdet, hbmin, hcmin⟩
  have hproj := shortest_projection f hR hY hcut hb hbM hcM hshort
  have htrans := shortest_transverse hb hbc hproj
  have harea : Real.sqrt 3 / 2 * ‖b‖ * ‖c‖ ≤ |translationDet b c| := by
    rw [aligned_im, abs_div, abs_of_nonneg hδ.le, le_div_iff₀ hδ] at htrans
    simpa only [mul_right_comm (Real.sqrt 3 / 2)] using htrans
  exact ⟨h, t, b, c, hshort, hδ, hbc, hcM, harea,
    fun K _ hK j w hw hwK => short_basis_reduce f hd hR hY hshort hbc htrans hcM hK hw hwK⟩

theorem recordedTranslation_eventuallyShortestBasis :
    RtBasisSpec.recordedTranslation_eventuallyShortestBasis_type := by
  classical
  intro d l f hd R Y M hR hdata
  let Good (n : ℕ) (p : ℤ × ℤ × ℂ × ℂ) : Prop :=
    let (h, t, b, c) := p
    RtBasisSpec.ShortestRecordedPair f.val (R n) (Y n) h t b c ∧
      0 < ‖b‖ ∧ ‖b‖ ≤ ‖c‖ ∧ ‖c‖ ≤ M ∧
      Real.sqrt 3 / 2 * ‖b‖ * ‖c‖ ≤ |translationDet b c| ∧
      ∀ K ≥ 0, 6 * K + 3 * M ≤ Real.sqrt (R n) →
        ∀ (j : ℤ) (w : ℂ), RecordedTranslation f.val (R n) (Y n) j w → ‖w‖ ≤ K →
          ∃ a m : ℤ, w = a • b + m • c ∧ j = a * h + m * t
  have hrad (L : ℝ) : ∀ᶠ n in l, L ≤ Real.sqrt (R n) := by
    have he := hR.eventually (eventually_ge_atTop (L ^ 2))
    filter_upwards [he] with n hn
    exact Real.le_sqrt_of_sq_le hn
  have he : ∀ᶠ n in l, ∃ p, Good n p := by
    have hlate := hR.eventually (eventually_gt_atTop (16 : ℝ))
    filter_upwards [hlate, hrad (2 * M), hdata] with n hn hcut hd'
    obtain ⟨h, t, b, c, hgood⟩ :=
      recordedTranslation_shortestBasis f hd (R n) (Y n) M hn hd'.1 hd'.2.1 hcut hd'.2.2
    exact ⟨(h, t, b, c), hgood⟩
  have hchoose (n : ℕ) : ∃ p, (∃ q, Good n q) → Good n p := by
    by_cases hn : ∃ q, Good n q
    · obtain ⟨p, hp⟩ := hn
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(0, 0, 0, 0), fun h => (hn h).elim⟩
  choose p hp using hchoose
  have hgood : ∀ᶠ n in l, Good n (p n) := he.mono hp
  refine ⟨fun n => (p n).1, fun n => (p n).2.1, fun n => (p n).2.2.1,
    fun n => (p n).2.2.2, ?_, ?_⟩
  · filter_upwards [hgood] with n hn
    exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1⟩
  · intro K hK
    filter_upwards [hgood, hrad (6 * K + 3 * M)] with n hn hcut
    exact hn.2.2.2.2.2 K hK hcut

end YeChenII
