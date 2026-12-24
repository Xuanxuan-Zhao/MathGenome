import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtIsometries
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtPrefix
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtAffineIsolation
open Filter Set Function Metric
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec (disk finiteChart sphereFinite unitDisk UnivalentOn)
open RatdefsSpec (ratIterate)
open LimitSpec (FreeUltrafilter freeFilter)
open RtAffineIsolationSpec
open RtIsometriesSpec
open RtPrefixSpec (affinePrefix affineChart)
open RtTwoSpec (AffineReturnMap fixedReturnFilter normalizedReturn normalizedReturnDomain
  returnChart returnStep)

open private affine_mem_disk affine_coord_holomorphic_inj norm_real_pos
  affine_image_eq from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtPrefix

namespace RtIsometriesProof

private theorem fixedFilter_le_atTop (u : Option FreeUltrafilter) :
    fixedReturnFilter u ≤ atTop := by
  cases u with
  | none => exact le_rfl
  | some u => exact u.property

private theorem selectFree {l : Filter ℕ} (hl : l ≤ atTop) {P : ℕ → Prop}
    (hP : ∃ᶠ n in l, P n) :
    ∃ u : FreeUltrafilter, freeFilter u ≤ l ∧ ∀ᶠ n in freeFilter u, P n := by
  let g := l ⊓ 𝓟 {n | P n}
  let : NeBot g := frequently_iff_neBot.mp hP
  have hg := Ultrafilter.of_le g
  refine ⟨⟨Ultrafilter.of g, hg.trans (inf_le_left.trans hl)⟩, hg.trans inf_le_left, ?_⟩
  exact (hg.trans inf_le_right) (mem_principal_self _)

private theorem limit_mono {l g : Filter ℕ} (hg : g ≤ l) {f : ℕ → DiskSpec.S → DiskSpec.S}
    {h : ℕ → ℕ} {p d : ℕ → ℂ} {U : Set ℂ}
    (H : AffineIdentityLimit l f h p d U) : AffineIdentityLimit g f h p d U :=
  ⟨fun K hK hKU => hg (H.1 K hK hKU), fun K hK hKU e he => hg (H.2 K hK hKU e he)⟩

private theorem shiftedChart {f : DiskSpec.S → DiskSpec.S} {h : ℕ} {p d b z : ℂ} (hd : d ≠ 0) :
    normalizedReturnDomain f h (p + d * b) d = (fun w => b + w) ⁻¹'
      normalizedReturnDomain f h p d ∧
    normalizedReturn f h (p + d * b) d z = normalizedReturn f h p d (b + z) - b := by
  have he (w : ℂ) : p + d * b + d * w = p + d * (b + w) := by ring
  constructor
  · ext w
    simp only [normalizedReturnDomain, mem_ofPred_eq, mem_preimage, returnChart, he]
  · simp only [normalizedReturn, returnChart, he]
    field_simp
    ring

private theorem shiftedIdentity {l : Filter ℕ} {f : ℕ → DiskSpec.S → DiskSpec.S}
    {h : ℕ → ℕ} {p d : ℕ → ℂ} {s r : ℝ} {b : ℂ}
    (hd : ∀ᶠ n in l, d n ≠ 0) (hr : ‖b‖ + r < s)
    (H : AffineIdentityLimit l f h p d (disk 0 s)) :
    AffineIdentityLimit l f h (fun n => p n + d n * b) d (disk 0 r) := by
  have img (K : Set ℂ) (hs : K ⊆ disk 0 r) : (fun w => b + w) '' K ⊆ disk 0 s := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' : ‖w‖ < r := mem_ball_zero_iff.mp (hs hw)
    exact mem_ball_zero_iff.mpr ((norm_add_le b w).trans_lt (by linarith))
  have compact (K : Set ℂ) (hK : IsCompact K) :
      IsCompact ((fun w => b + w) '' K) := hK.image (continuous_const.add continuous_id)
  refine ⟨?_, ?_⟩
  · intro K hK hs
    filter_upwards [hd, H.1 _ (compact K hK) (img K hs)] with n hn hnk w hw
    rw [(shiftedChart (b := b) (z := w) hn).1]
    exact hnk (mem_image_of_mem _ hw)
  · intro K hK hs e he
    filter_upwards [hd, H.2 _ (compact K hK) (img K hs) e he] with n hn hnk w hw
    rw [(shiftedChart (b := b) (z := w) hn).2]
    have E := hnk (b + w) (mem_image_of_mem _ hw)
    simpa only [id_eq, dist_eq_norm, sub_sub, add_comm w b] using E

private theorem shiftedImage (p d b : ℂ) (r : ℝ) :
    returnChart (p + d * b) d '' disk 0 r = returnChart p d '' disk b r := by
  have he (z : ℂ) : returnChart (p + d * b) d z = returnChart p d (b + z) := by
    unfold returnChart
    congr 1
    ring
  apply Set.Subset.antisymm
  · rintro y ⟨z, hz, rfl⟩
    refine ⟨b + z, ?_, (he z).symm⟩
    change dist z 0 < r at hz
    change dist (b + z) b < r
    simpa only [dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  · rintro y ⟨z, hz, rfl⟩
    refine ⟨z - b, ?_, ?_⟩
    · change dist z b < r at hz
      change dist (z - b) 0 < r
      simpa only [dist_eq_norm, sub_zero] using hz
    · rw [he, add_sub_cancel]

private theorem valid (A : NearestReturnData) {l : Filter ℕ} {s : ℝ}
    (H : NearestReturnHypotheses A l s) :
    ∀ᶠ n in l, ∀ a ≤ A.h n,
      (∀ z ∈ unitDisk, ratIterate A.f a (affineChart (A.p n) (A.radius n) z) ∈ finiteChart.source) ∧
      UnivalentOn unitDisk (affinePrefix A.f (A.p n) (A.radius n) a) := by
  filter_upwards [H.radius_pos] with n hn a ha
  obtain ⟨hf, hu⟩ := iterateUnivalenceRadius_prefix_univalent A.f (A.h n) A.degree_ge_two
    A.infinity_critical (A.h_pos n) (A.p n) hn a ha
  exact ⟨fun z hz => hf (affine_mem_disk (A.p n) hn z hz),
    affine_coord_holomorphic_inj A.f (A.p n) hn a hu⟩

private theorem totalIdentity (A : NearestReturnData) {l : Filter ℕ} {s : ℝ}
    (H : NearestReturnHypotheses A l s) :
    TendstoLocallyUniformlyOn (fun n => affinePrefix A.f (A.p n) (A.radius n) (A.h n))
      id l (disk 0 s) := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  filter_upwards [H.identity.2 K hK hKU e he] with n hn z hz
  exact (dist_comm _ _).trans_lt (hn z hz)

end RtIsometriesProof

open RtIsometriesProof

theorem rtNoIsolatedDisk_conditional
    (isolation : rtAffineIsolationFixed_type) (recenter : rtAffineIsolationRecenter_type) :
    rtNoIsolatedDisk_type := by
  intro A u s H b r hr hbr
  by_contra hfail
  obtain ⟨v, hv, hbad⟩ := selectFree (fixedFilter_le_atTop u)
    (by simpa only [not_not] using not_eventually.mp hfail)
  obtain ⟨c, hc⟩ := exists_finite_critical A.f A.degree_ge_two
  let f : AffineReturnMap := ⟨A.degree, A.degree_ge_two, A.f, c, A.infinity_critical, hc⟩
  let p' := fun n => A.p n + (A.radius n : ℂ) * b
  let d : ℕ → ℂ := fun n => A.radius n
  have hd : ∀ᶠ n in freeFilter v, d n ≠ 0 :=
    (show ∀ᶠ n in freeFilter v, 0 < A.radius n from hv H.radius_pos).mono
      fun n hn => Complex.ofReal_ne_zero.mpr hn.ne'
  have H' : LocalAffineIsolation (freeFilter v) (fun _ => f.map.val) A.h p' d := by
    refine ⟨r, hr, r, hr, shiftedIdentity hd hbr (limit_mono hv H.identity), ?_⟩
    filter_upwards [hbad] with n hn
    dsimp [p', d, f]
    rw [shiftedImage]
    exact hn
  -- Apply isolation at the disk center, then transfer the growing radius back.
  have Hc := isolation f (some v) A.h p' d (H.time.mono_left hv) H'
  have Hr := (recenter (freeFilter v) (fun _ => f) A.h A.p d (fun _ => b)
    ⟨‖b‖, Eventually.of_forall (fun _ => le_rfl)⟩ Hc).2
  have hc1 := (tendsto_atTop.1 Hr) (2 : ℝ)
  let : NeBot (freeFilter v) := v.val.neBot
  obtain ⟨n, hn, hp⟩ := (hc1.and (hv H.radius_pos)).exists
  dsimp [radiusInChart, f, d] at hn
  rw [dite_eq_left (A.h_pos n), norm_real_pos hp] at hn
  change 2 ≤ A.radius n / A.radius n at hn
  rw [div_self hp.ne'] at hn
  norm_num at hn


namespace RtIsometriesProof

private theorem step_eq {f : DiskSpec.S → DiskSpec.S} {a : ℕ} {p : ℂ}
    (hf : f^[a] (sphereFinite p) ∈ finiteChart.source) :
    returnStep f a p = finiteChart (f^[a] (sphereFinite p)) - p := by
  unfold returnStep
  conv_lhs => rw [← finiteChart.left_inv hf]
  rfl

private theorem smallScale (isolation : rtAffineIsolationFixed_type)
    (recenter : rtAffineIsolationRecenter_type)
    (A : NearestReturnData) (u : Option FreeUltrafilter) (s : ℝ)
    (H : NearestReturnHypotheses A (fixedReturnFilter u) s) :
    LimitSpec.ScaleIsLittleO (fixedReturnFilter u) A.step A.radius := by
  refine ⟨H.radius_pos, Asymptotics.IsLittleO.of_bound fun e he => ?_⟩
  obtain ⟨r, hr, hr1, hrs, _, _, _, hsep⟩ := affineReturnPrefixesAlong
    (fixedReturnFilter u) A.f A.degree_ge_two A.infinity_critical A.h A.h_pos A.p s
    H.time H.radius_pos H.neighborhood_pos (totalIdentity A H)
  obtain ⟨δ, hδ, hδr, hiso⟩ := hsep e he
  have hnot := rtNoIsolatedDisk_conditional isolation recenter A u s H 0 δ hδ
    (by simpa using hδr.trans hrs)
  filter_upwards [hnot, hiso, H.radius_pos, H.minimizing_time, valid A H]
    with n hn hs' hR hk hvalid
  rw [Real.norm_eq_abs, abs_of_pos hR]
  by_contra hfail
  apply hn
  apply hs' (A.h n) (A.h_pos n) le_rfl
  intro a ha hah
  have hz : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hfin := (hvalid a hah.le).1 0 hz
  change ratIterate A.f a (sphereFinite (A.p n + (A.radius n : ℂ) * 0)) ∈
    finiteChart.source at hfin
  simp only [mul_zero, add_zero] at hfin
  change e ≤ ‖affinePrefix A.f (A.p n) (A.radius n) a 0‖
  unfold affinePrefix affineChart
  rw [mul_zero, add_zero, norm_div, norm_real_pos hR]
  change e ≤ ‖finiteChart (A.f.val^[a] (sphereFinite (A.p n))) - A.p n‖ / A.radius n
  rw [← step_eq (f := A.f.val) (a := a) (p := A.p n) hfin]
  exact (le_div_iff₀ hR).mpr ((lt_of_not_ge hfail).le.trans (hk.2.2.2 a ha hah))

private theorem scaledChart {p R d z : ℂ} (hR : R ≠ 0) :
    returnChart p R ((d / R) * z) = returnChart p d z := by
  unfold returnChart
  congr 1
  field_simp

private theorem scaledPrefix (A : NearestReturnData) (n a : ℕ) (z : ℂ)
    (hR : 0 < A.radius n) (hd : A.step n ≠ 0) :
    affinePrefix A.f (A.p n) (A.radius n) a ((A.step n / A.radius n) * z) =
      (A.step n / A.radius n) * A.prefix n a z := by
  have hRn := Complex.ofReal_ne_zero.mpr hR.ne'
  change normalizedReturn A.f.val a (A.p n) (A.radius n)
    ((A.step n / A.radius n) * z) = (A.step n / A.radius n) * A.prefix n a z
  rw [NearestReturnData.prefix]
  unfold normalizedReturn
  rw [scaledChart hRn]
  field_simp

private theorem boundedScaled (A : NearestReturnData) {l : Filter ℕ}
    (H : LimitSpec.ScaleIsLittleO l A.step A.radius) {C r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in l, ∀ z : ℂ, ‖z‖ ≤ C → ‖(A.step n / (A.radius n : ℂ)) * z‖ < r := by
  let B := max C 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right ..)
  filter_upwards [H.1, H.2.bound (show 0 < r / (2 * B) by positivity)] with n hR hs z hz
  rw [Real.norm_eq_abs, abs_of_pos hR] at hs
  rw [norm_mul, norm_div, norm_real_pos hR]
  calc
    _ ≤ (r / (2 * B)) * B :=
      mul_le_mul ((div_le_iff₀ hR).mpr hs) (hz.trans (le_max_left ..))
        (norm_nonneg _) (by positivity)
    _ = r / 2 := by field_simp
    _ < r := by linarith

private theorem localPrefixDomain (A : NearestReturnData) {l : Filter ℕ} {s : ℝ}
    (H : NearestReturnHypotheses A l s) (small : LimitSpec.ScaleIsLittleO l A.step A.radius)
    (a : ℕ → ℕ) (ha : ∀ᶠ n in l, a n ≤ A.h n) (K : Set ℂ) (hK : IsCompact K) :
    ∀ᶠ n in l, K ⊆ A.prefixDomain n (a n) := by
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  filter_upwards [valid A H, small.1, H.long_displacement.1, ha,
    boundedScaled A small zero_lt_one (C := C)] with n hv hR hd hna hb z hz
  refine ⟨norm_pos_iff.mp hd, ?_⟩
  have hf := (hv _ hna).1 _ (mem_ball_zero_iff.mpr (hb z (mem_closedBall_zero_iff.mp (hC hz))))
  change ratIterate A.f (a n) (returnChart (A.p n) (A.radius n)
    ((A.step n / (A.radius n : ℂ)) * z)) ∈ finiteChart.source at hf
  rwa [scaledChart (Complex.ofReal_ne_zero.mpr hR.ne')] at hf

private theorem smallIdentity (A : NearestReturnData) {l : Filter ℕ} {s : ℝ}
    (H : NearestReturnHypotheses A l s)
    (small : LimitSpec.ScaleIsLittleO l A.step A.radius) :
    AffineIdentityLimit l (fun _ => A.f.val) A.h A.p A.step univ := by
  let M := fun n => affinePrefix A.f (A.p n) (A.radius n) (A.h n)
  let S := min s 1
  let r := S / 2
  have hS : 0 < S := lt_min H.neighborhood_pos zero_lt_one
  have hr : 0 < r := by dsimp [r]; positivity
  have hrS : r < S := by dsimp [r]; linarith
  have hr1 : r < 1 := hrS.trans_le (min_le_right ..)
  have hD : TendstoLocallyUniformlyOn (fun n => deriv (M n)) (deriv id) l (disk 0 S) := by
    apply ((totalIdentity A H).mono (ball_subset_ball (min_le_left ..))).deriv
    · filter_upwards [valid A H] with n hn z hz
      exact ((hn _ le_rfl).2.1.2 z (ball_subset_ball (min_le_right ..) hz)).differentiableWithinAt
    · exact isOpen_ball
  have hB : closedBall (0 : ℂ) r ⊆ disk 0 S := closedBall_subset_ball hrS
  have hnz : ∀ᶠ n in l, A.step n ≠ 0 :=
    H.long_displacement.1.mono fun n hn => norm_pos_iff.mp hn
  refine ⟨fun K hK _ => localPrefixDomain A H small A.h (Eventually.of_forall fun _ => le_rfl)
    K hK, ?_⟩
  intro K hK _ e he
  obtain ⟨C, hC0⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let B := max C 1
  have hBpos : 0 < B := zero_lt_one.trans_le (le_max_right ..)
  let η := e / (4 * B)
  have hη : 0 < η := by dsimp [η]; positivity
  have hder := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hD
    _ hB (isCompact_closedBall _ _)
  filter_upwards [valid A H, small.1, hnz, boundedScaled A small hr,
    H.long_displacement.2.bound (show 0 < e / 4 by positivity),
    Metric.tendstoUniformlyOn_iff.mp hder η hη] with n hv hR hd hb hzero hj z hz
  let q : ℂ := A.step n / (A.radius n : ℂ)
  let x := q * z
  have hq : q ≠ 0 := div_ne_zero hd (Complex.ofReal_ne_zero.mpr hR.ne')
  have hzC := mem_closedBall_zero_iff.mp (hC0 hz)
  have hx : x ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr (hb z hzC).le
  have hE (w : ℂ) (hw : w ∈ closedBall 0 r) : DifferentiableAt ℂ (M n) w :=
    (hv _ le_rfl).2.1.2 w (closedBall_subset_ball hr1 hw)
  -- Separate the displacement at zero from the change of displacement on the segment.
  have herr := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun w => M n w - id w) (C := η) (fun w hw => (hE w hw).sub differentiableAt_id)
    (fun w hw => by
      change ‖deriv (M n - id) w‖ ≤ η
      rw [deriv_sub (hE w hw) differentiableAt_id]
      have hw' := hj w hw
      rw [dist_comm, dist_eq_norm] at hw'
      exact hw'.le)
    (convex_closedBall 0 r) (mem_closedBall_self hr.le) hx
  have hf0 := (hv _ le_rfl).1 0 (mem_ball_self zero_lt_one)
  change ratIterate A.f (A.h n) (sphereFinite (A.p n + (A.radius n : ℂ) * 0)) ∈
    finiteChart.source at hf0
  simp only [mul_zero, add_zero] at hf0
  have hzero' : ‖M n 0‖ ≤ (e / 4) * ‖q‖ := by
    dsimp [M, q]
    unfold affinePrefix affineChart
    rw [mul_zero, add_zero]
    change ‖(finiteChart (A.f.val^[A.h n] (sphereFinite (A.p n))) - A.p n) /
      (A.radius n : ℂ)‖ ≤ _
    rw [← step_eq (f := A.f.val) (a := A.h n) (p := A.p n) hf0,
      norm_div, norm_div, norm_real_pos hR, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by simpa only [norm_norm] using hzero) hR.le
  have heq : q * (A.prefix n (A.h n) z - z) = M n x - x := by
    rw [mul_sub, ← scaledPrefix A n (A.h n) z hR hd]
  have hrhs : η * ‖z‖ ≤ e / 4 := calc
    _ ≤ η * B := mul_le_mul_of_nonneg_left (hzC.trans (le_max_left ..)) hη.le
    _ = _ := by dsimp [η]; field_simp
  change dist (A.prefix n (A.h n) z) z < e
  rw [dist_eq_norm]
  have he0 : ‖q‖ * ‖A.prefix n (A.h n) z - z‖ ≤ (e / 2) * ‖q‖ := calc
    _ = ‖M n x - x‖ := by rw [← norm_mul, heq]
    _ ≤ ‖(M n x - x) - M n 0‖ + ‖M n 0‖ := norm_le_norm_sub_add _ _
    _ ≤ η * ‖x‖ + (e / 4) * ‖q‖ :=
      add_le_add (by simpa only [id_eq, sub_zero] using herr) hzero'
    _ ≤ (e / 2) * ‖q‖ := by
      have hh := mul_le_mul_of_nonneg_right hrhs (norm_nonneg q)
      dsimp [x]
      rw [norm_mul]
      calc
        _ = (η * ‖z‖) * ‖q‖ + e / 4 * ‖q‖ := by ring
        _ ≤ _ := by linarith
  have hle := (le_of_mul_le_mul_left
    (show ‖q‖ * ‖A.prefix n (A.h n) z - z‖ ≤ ‖q‖ * (e / 2) by
      simpa only [mul_comm (e / 2) ‖q‖] using he0) (norm_pos_iff.mpr hq))
  linarith

end RtIsometriesProof

theorem rtDisplacementScale_conditional
    (isolation : rtAffineIsolationFixed_type) (recenter : rtAffineIsolationRecenter_type) :
    rtDisplacementScale_type := by
  intro A u s H
  have hsmall := smallScale isolation recenter A u s H
  exact ⟨hsmall, smallIdentity A H hsmall⟩

namespace RtIsometriesProof

private theorem compactSelection (v : FreeUltrafilter) (x : ℕ → ℂ) {C : ℝ}
    (hx : ∀ᶠ n in freeFilter v, ‖x n‖ ≤ C) :
    ∃ z, Tendsto x (freeFilter v) (𝓝 z) := by
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
    (v.val.map x) (le_principal_iff.mpr (by
      change ∀ᶠ n in freeFilter v, x n ∈ closedBall 0 C
      simpa only [mem_closedBall_zero_iff] using hx))
  exact ⟨z, hz⟩

private theorem prefixComp (A : NearestReturnData) (n a b : ℕ) (z : ℂ)
    (hz : z ∈ A.prefixDomain n a) :
    A.prefix n b (A.prefix n a z) = A.prefix n (b + a) z := by
  have he : returnChart (A.p n) (A.step n) (A.prefix n a z) =
      ratIterate A.f a (returnChart (A.p n) (A.step n) z) := by
    change A.step n ≠ 0 ∧ _ at hz
    unfold NearestReturnData.prefix normalizedReturn returnChart
    rw [mul_div_cancel₀ _ hz.1, add_sub_cancel]
    exact finiteChart.left_inv hz.2
  change (finiteChart (A.f.val^[b] (returnChart (A.p n) (A.step n) (A.prefix n a z))) -
      A.p n) / A.step n = _
  rw [he]
  change (finiteChart (A.f.val^[b] (A.f.val^[a] (returnChart (A.p n) (A.step n) z))) -
      A.p n) / A.step n = _
  rw [← Function.iterate_add_apply]
  rfl

private theorem affineError (A : NearestReturnData) {l : Filter ℕ} {s : ℝ}
    (H : NearestReturnHypotheses A l s) (small : LimitSpec.ScaleIsLittleO l A.step A.radius)
    (a : ℕ → ℕ) (z : ℕ → ℂ) (ha : ∀ᶠ n in l, a n ≤ A.h n)
    (C D : ℝ) (hC : ∀ᶠ n in l, ‖z n‖ ≤ C) :
    let m n := deriv (affinePrefix A.f (A.p n) (A.radius n) (a n))
      ((A.step n / (A.radius n : ℂ)) * z n)
    (∀ᶠ n in l, m n ≠ 0 ∧ ‖m n‖ ≤ D) →
    ∀ L e : ℝ, 0 < e → ∀ᶠ n in l, ∀ w : ℂ, ‖w‖ ≤ L →
      ‖A.prefix n (a n) w - (A.prefix n (a n) (z n) + m n * (w - z n))‖ < e := by
  intro m hm L e he
  -- The secant ratio in the maximal chart also controls the smaller chart.
  obtain ⟨J, hJ, hquot⟩ := koebeHalfDiskQuotients
  let B := max (L + C) 1
  let E := max D 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right ..)
  have hE : 0 < E := zero_lt_one.trans_le (le_max_right ..)
  let η := e / (2 * B * E * J)
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [ha, hC, hm, valid A H, small.1, H.long_displacement.1,
    boundedScaled A small (by norm_num : (0:ℝ) < 1/2) (C := C),
    boundedScaled A small (by norm_num : (0:ℝ) < 1/2) (C := L),
    boundedScaled A small hη (C := B)] with n hn hz hm hv hR hd hzb hwb hb w hw
  by_cases hzw : w = z n
  · simp [hzw, he]
  let q : ℂ := A.step n / (A.radius n : ℂ)
  let F := affinePrefix A.f (A.p n) (A.radius n) (a n)
  have hq : q ≠ 0 := div_ne_zero (norm_pos_iff.mp hd) (Complex.ofReal_ne_zero.mpr hR.ne')
  have hdiff : w - z n ≠ 0 := sub_ne_zero.mpr hzw
  have hb' : ‖w - z n‖ ≤ B :=
    (norm_sub_le _ _).trans ((add_le_add hw hz).trans (le_max_left ..))
  have hval := (hquot F 0 1 zero_lt_one (hv _ hn).2
    (q * w) (mem_closedBall_zero_iff.mpr (by simpa only [one_div] using (show ‖q * w‖ < 1/2 from hwb w hw).le))
    (q * z n) (mem_closedBall_zero_iff.mpr (by simpa only [one_div] using (show ‖q * z n‖ < 1/2 from hzb _ hz).le))).2
    (fun heq => hzw (mul_left_cancel₀ hq heq))
  have hsd : q * w - q * z n = q * (w - z n) := by ring
  have hf (x : ℂ) : F (q * x) = q * A.prefix n (a n) x :=
    scaledPrefix A n (a n) x hR (norm_pos_iff.mp hd)
  rw [hsd, hf, hf, ← mul_sub, mul_div_mul_left _ _ hq, div_one] at hval
  let L₀ : ℂ := (A.prefix n (a n) w - A.prefix n (a n) (z n)) / (w - z n)
  have hall : ‖L₀ / m n - 1‖ ≤ J * ‖q * (w - z n)‖ := hval
  have hmn := hm.1
  have hrewrite :
      A.prefix n (a n) w - (A.prefix n (a n) (z n) + m n * (w - z n)) =
        (L₀ / m n - 1) * m n * (w - z n) := by
    dsimp [L₀]
    field_simp
    ring
  rw [hrewrite, norm_mul, norm_mul]
  have hx := hb (w - z n) hb'
  have hbound : ‖L₀ / m n - 1‖ * ‖m n‖ * ‖w - z n‖ ≤ (J * η) * E * B :=
    mul_le_mul
      (mul_le_mul (hall.trans (mul_le_mul_of_nonneg_left hx.le hJ.le))
        (hm.2.trans (le_max_left ..)) (norm_nonneg _) (by positivity))
      hb' (norm_nonneg _) (by positivity)
  have heq : J * η * E * B = e / 2 := by dsimp [η]; field_simp
  linarith

end RtIsometriesProof

namespace RtIsometriesProof

private theorem affineLimit (A : NearestReturnData) (v : FreeUltrafilter) {s : ℝ}
    (H : NearestReturnHypotheses A (freeFilter v) s)
    (small : LimitSpec.ScaleIsLittleO (freeFilter v) A.step A.radius)
    (a : ℕ → ℕ) (z : ℕ → ℂ) (ha : ∀ᶠ n in freeFilter v, a n ≤ A.h n)
    (C D c : ℝ) (hc : 0 < c)
    (hC : ∀ᶠ n in freeFilter v, ‖z n‖ ≤ C)
    (hY : ∀ᶠ n in freeFilter v, ‖A.prefix n (a n) (z n)‖ ≤ C) :
    let m n := deriv (affinePrefix A.f (A.p n) (A.radius n) (a n))
      ((A.step n / (A.radius n : ℂ)) * z n)
    (∀ᶠ n in freeFilter v, c ≤ ‖m n‖ ∧ ‖m n‖ ≤ D) →
    ∃ α β : ℂ, α ≠ 0 ∧ LimitSpec.TendstoLocallyUniformlyOn (freeFilter v) dist
      (fun n => A.prefixDomain n (a n)) (fun n => A.prefix n (a n))
      univ (fun w => α * w + β) := by
  intro m hm
  let l := freeFilter v
  let : NeBot l := v.val.neBot
  let y := fun n => A.prefix n (a n) (z n)
  obtain ⟨α, hα⟩ := compactSelection v m (hm.mono fun _ hn => hn.2)
  have hαc : c ≤ ‖α‖ := le_of_tendsto_of_tendsto tendsto_const_nhds hα.norm
    (hm.mono fun _ hn => hn.1)
  obtain ⟨z₀, hz₀⟩ := compactSelection v z hC
  obtain ⟨y₀, hy₀⟩ := compactSelection v y hY
  let b := fun n => y n - m n * z n
  let β := y₀ - α * z₀
  have hβ : Tendsto b l (𝓝 β) := hy₀.sub (hα.mul hz₀)
  refine ⟨α, β, norm_pos_iff.mp (hc.trans_le hαc), ⟨?_, ?_⟩⟩
  · exact fun K hK _ => localPrefixDomain A H small a ha K hK
  · intro K hK _ e he
    obtain ⟨L, hL⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let B := max L 1
    have hB : 0 < B := zero_lt_one.trans_le (le_max_right ..)
    have herr := affineError A H small a z ha C D hC
      (hm.mono fun _ hn => ⟨norm_pos_iff.mp (hc.trans_le hn.1), hn.2⟩)
        L (e / 3) (by positivity)
    filter_upwards [herr, Metric.tendsto_nhds.mp hα (e / (3 * B)) (by positivity),
      Metric.tendsto_nhds.mp hβ (e / 3) (by positivity)] with n hn hm hb w hw
    have hwL := mem_closedBall_zero_iff.mp (hL hw)
    have h1 := hn w hwL
    have h2 : ‖m n - α‖ * ‖w‖ ≤ e / 3 := calc
      _ ≤ (e / (3 * B)) * B := mul_le_mul (by simpa only [dist_eq_norm] using hm.le)
        (hwL.trans (le_max_left ..)) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
    have hb' : ‖b n - β‖ < e / 3 := by simpa only [dist_eq_norm] using hb
    rw [dist_eq_norm, show A.prefix n (a n) w - (α * w + β) =
      (A.prefix n (a n) w - (y n + m n * (w - z n))) +
        ((m n - α) * w + (b n - β)) by dsimp [b]; ring]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ ‖A.prefix n (a n) w - (y n + m n * (w - z n))‖ +
          (‖m n - α‖ * ‖w‖ + ‖b n - β‖) := by
        gcongr
        simpa only [norm_mul] using norm_add_le ((m n - α) * w) (b n - β)
      _ < e := by change ‖A.prefix n (a n) w - (y n + m n * (w - z n))‖ < _ at h1; linarith

end RtIsometriesProof

namespace RtIsometriesProof

private theorem pointwise {l : Filter ℕ} {dom : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : LimitSpec.TendstoLocallyUniformlyOn l dist dom F univ g) (z : ℂ) :
    Tendsto (fun n => F n z) l (𝓝 (g z)) := by
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  filter_upwards [hf.2 {z} isCompact_singleton (subset_univ _) e he] with n hn
  exact hn z (mem_singleton z)

private theorem movingPoint {l : Filter ℕ} {dom : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : LimitSpec.TendstoLocallyUniformlyOn l dist dom F univ g)
    {x : ℕ → ℂ} {a : ℂ} (hx : Tendsto x l (𝓝 a)) (hg : ContinuousAt g a) :
    Tendsto (fun n => F n (x n)) l (𝓝 (g a)) := by
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  have hε : 0 < e / 2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hx 1 zero_lt_one,
    Metric.tendsto_nhds.mp (hg.tendsto.comp hx) (e / 2) hε,
    hf.2 (closedBall a 1) (isCompact_closedBall _ _) (subset_univ _) (e / 2) hε]
    with n hn hgn hfn
  change dist (g (x n)) (g a) < e / 2 at hgn
  exact (dist_triangle _ (g (x n)) _).trans_lt
    (by linarith [hfn _ (mem_closedBall.mpr hn.le)])

private theorem noContractingLimit (A : NearestReturnData) {l : Filter ℕ} [NeBot l] {s : ℝ}
    (H : NearestReturnHypotheses A l s) (small : LimitSpec.ScaleIsLittleO l A.step A.radius)
    (a : ℕ → ℕ) (ha : ∀ᶠ n in l, 0 < a n ∧ a n ≤ A.h n) {α β : ℂ}
    (hlim : LimitSpec.TendstoLocallyUniformlyOn l dist
      (fun n => A.prefixDomain n (a n)) (fun n => A.prefix n (a n)) univ
      (fun w => α * w + β)) :
    1 ≤ ‖α‖ := by
  by_contra! hα
  let L := (‖β‖ + 1) / (1 - ‖α‖)
  have hden : 0 < 1 - ‖α‖ := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hmargin : ‖α‖ * L + ‖β‖ = L - 1 := by
    have h := div_mul_cancel₀ (‖β‖ + 1) hden.ne'
    change L * (1 - ‖α‖) = _ at h
    nlinarith
  obtain ⟨r, hr, hr1, _, _, htrap, _, _⟩ :=
    affineReturnPrefixesAlong l A.f A.degree_ge_two A.infinity_critical A.h A.h_pos A.p s
      H.time H.radius_pos H.neighborhood_pos (totalIdentity A H)
  have this : ∀ᶠ n in l, False := by
    filter_upwards [htrap, ha, small.1, H.long_displacement.1, valid A H,
      boundedScaled A small hr (C := L),
      hlim.2 (closedBall 0 L) (isCompact_closedBall _ _) (subset_univ _) (1/2) (by norm_num)]
      with n ht hn hR hd hv hsmall herr
    let q : ℂ := A.step n / (A.radius n : ℂ)
    let R := ‖q‖ * L
    have hq : q ≠ 0 := div_ne_zero (norm_pos_iff.mp hd) (Complex.ofReal_ne_zero.mpr hR.ne')
    have hqpos := norm_pos_iff.mpr hq
    have hRpos : 0 < R := mul_pos hqpos hL
    have hradius : R < r := by
      have := hsmall (L : ℂ) (by rw [norm_real_pos hL])
      simpa only [← show q = _ from rfl, norm_mul, norm_real_pos hL] using this
    apply ht (a n) 0 R hn.1 hRpos (closedBall_subset_closedBall hradius.le)
    rintro _ ⟨w, hw, rfl⟩
    let x := w / q
    have heq : q * x = w := mul_div_cancel₀ _ hq
    have hx : ‖x‖ ≤ L := by
      dsimp [x]
      rw [norm_div, div_le_iff₀ hqpos, mul_comm L]
      exact mem_closedBall_zero_iff.mp hw
    refine ⟨affinePrefix A.f (A.p n) (A.radius n) (a n) w, ?_, ?_⟩
    · have hmw : ‖A.prefix n (a n) x‖ < L := by
        have happrox := herr x (mem_closedBall_zero_iff.mpr hx)
        rw [dist_eq_norm] at happrox
        have hlimx : ‖α * x + β‖ ≤ L - 1 := calc
          _ ≤ ‖α * x‖ + ‖β‖ := norm_add_le _ _
          _ ≤ ‖α‖ * L + ‖β‖ := by rw [norm_mul]; gcongr
          _ = _ := hmargin
        linarith [norm_le_norm_sub_add (A.prefix n (a n) x) (α * x + β)]
      apply mem_ball_zero_iff.mpr
      rw [← heq, scaledPrefix A n (a n) x hR (norm_pos_iff.mp hd), norm_mul]
      exact mul_lt_mul_of_pos_left hmw hqpos
    · exact affine_image_eq A.f (A.p n) hR (a n)
        ((hv _ hn.2).1 w (closedBall_subset_ball (hradius.trans hr1) hw))
  exact ‹NeBot l›.ne (eventually_false_iff_eq_bot.mp this)

private theorem restrictNearest (A : NearestReturnData) {l g : Filter ℕ} {s : ℝ}
    (H : NearestReturnHypotheses A l s) (hg : g ≤ l) :
    NearestReturnHypotheses A g s :=
  ⟨H.time.mono_left hg, hg H.radius_pos, H.neighborhood_pos, limit_mono hg H.identity,
    hg H.minimizing_time, ⟨hg H.long_displacement.1, H.long_displacement.2.mono hg⟩⟩

end RtIsometriesProof

theorem rtPrefixIsometries_conditional
    (isolation : rtAffineIsolationFixed_type) (recenter : rtAffineIsolationRecenter_type) :
    rtPrefixIsometries_type := by
  intro A u s H v hv a z ha hz
  let l := freeFilter v
  let : NeBot l := v.val.neBot
  have H' := restrictNearest A H hv
  have hs := smallScale isolation recenter A u s H
  have small : LimitSpec.ScaleIsLittleO l A.step A.radius := ⟨hv hs.1, hs.2.mono hv⟩
  have hlong := smallIdentity A H' small
  obtain ⟨r, hr, hr1, hrs, _, _, ⟨δ, D₀, D, hδ, hδr, hD₀, hder⟩, _⟩ := by
    -- Expose the derivative bounds in the maximal scale.
    exact affineReturnPrefixesAlong l A.f A.degree_ge_two A.infinity_critical A.h A.h_pos A.p s
      H'.time H'.radius_pos H'.neighborhood_pos (totalIdentity A H')
  -- The four derivative bounds are supplied by the prefix estimates.
  obtain ⟨C, hC⟩ := hz
  let y := fun n => A.prefix n (a n) (z n)
  let b := fun n => A.h n - a n
  let m (t : ℕ → ℕ) (w : ℕ → ℂ) := fun n =>
    deriv (affinePrefix A.f (A.p n) (A.radius n) (t n))
      ((A.step n / (A.radius n : ℂ)) * w n)
  have hm : ∀ᶠ n in l, (D₀ ≤ ‖m a z n‖ ∧ ‖m a z n‖ ≤ D) ∧
      (D₀ ≤ ‖m b y n‖ ∧ ‖m b y n‖ ≤ D) := by
    filter_upwards [hder, small.1, H'.long_displacement.1, hC, ha,
      boundedScaled A small hδ (C := C)] with n hd hR hstep hz' hna hs'
    have hzz := mem_ball_zero_iff.mpr (hs' (z n) hz'.2.1)
    have hy : affinePrefix A.f (A.p n) (A.radius n) (a n)
      ((A.step n / (A.radius n : ℂ)) * z n) ∈ disk 0 δ := by
      rw [scaledPrefix A n (a n) (z n) hR (norm_pos_iff.mp hstep)]
      exact mem_ball_zero_iff.mpr (hs' (y n) hz'.2.2)
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hd (a n) hna.1 hna.2 _ hzz hy
    refine ⟨⟨h₁, h₂⟩, ?_⟩
    dsimp [m, b, y]
    rw [← scaledPrefix A n (a n) (z n) hR (norm_pos_iff.mp hstep)]
    exact ⟨h₃, h₄⟩
  have hb : ∀ᶠ n in l, 0 < b n ∧ b n ≤ A.h n := ha.mono fun n hn =>
    ⟨Nat.sub_pos_of_lt hn.2, Nat.sub_le ..⟩
  have hby : ∀ᶠ n in l, A.prefix n (b n) (y n) = A.prefix n (A.h n) (z n) := by
    filter_upwards [hC, ha] with n hz' hna
    rw [show A.prefix n (b n) (y n) = A.prefix n (b n + a n) (z n) from
      prefixComp A n (a n) (b n) (z n) hz'.1, Nat.sub_add_cancel hna.2.le]
  have hbC : ∀ᶠ n in l, ‖A.prefix n (b n) (y n)‖ ≤ C + 1 := by
    filter_upwards [hby, hC, hlong.2 (closedBall 0 C) (isCompact_closedBall _ _)
      (subset_univ _) 1 zero_lt_one] with n hn hz' hlong'
    rw [hn]
    have h := hlong' (z n) (mem_closedBall_zero_iff.mpr hz'.2.1)
    rw [dist_eq_norm, id_eq] at h
    change ‖A.prefix n (A.h n) (z n) - z n‖ < 1 at h
    linarith [norm_le_norm_sub_add (A.prefix n (A.h n) (z n)) (z n)]
  obtain ⟨α, β, hα, hF⟩ := affineLimit A v H' small a z (ha.mono fun _ h => h.2.le)
    C D D₀ hD₀ (hC.mono fun _ h => h.2.1) (hC.mono fun _ h => h.2.2)
    (hm.mono fun _ h => h.1)
  obtain ⟨κ, ν, hκ, hG⟩ := affineLimit A v H' small b y (hb.mono fun _ h => h.2)
    (C + 1) D D₀ hD₀ (hC.mono fun _ h => by dsimp [y]; linarith [h.2.2])
    hbC (hm.mono fun _ h => h.2)
  -- The two prefixes compose to the long return on every compact set.
  have hcomp (w : ℂ) : κ * (α * w + β) + ν = w := by
    have ht := movingPoint hG (pointwise hF w)
      (show ContinuousAt (fun x : ℂ => κ * x + ν) (α * w + β) by fun_prop)
    have he : (fun n => A.prefix n (b n) (A.prefix n (a n) w)) =ᶠ[l]
        (fun n => A.prefix n (A.h n) w) := by
      filter_upwards [hF.1 {w} isCompact_singleton (subset_univ _), ha] with n hn hna
      rw [prefixComp A n (a n) (b n) w (hn (mem_singleton w)), Nat.sub_add_cancel hna.2.le]
    exact tendsto_nhds_unique (ht.congr' he) (pointwise hlong w)
  have hβ : κ * β + ν = 0 := by simpa only [mul_zero, zero_add] using hcomp 0
  have hunit : κ * α = 1 := by linear_combination hcomp 1 - hβ
  have hnorm := congrArg norm hunit
  rw [norm_mul, norm_one] at hnorm
  have hκnorm := noContractingLimit A H' small b hb hG
  have hαnorm := noContractingLimit A H' small a (ha.mono fun _ h => ⟨h.1, h.2.le⟩) hF
  refine ⟨α, β, le_antisymm ?_ hαnorm, hF, ?_⟩
  · rw [← hnorm]
    exact le_mul_of_one_le_left (norm_nonneg _) hκnorm
  · have he : (fun w : ℂ => κ * w + ν) = (fun w => (w - β) / α) := by
      funext w
      have h := hcomp ((w - β) / α)
      rwa [mul_div_cancel₀ _ hα, sub_add_cancel] at h
    rwa [← he]

end YeChenII

theorem _root_.«YeChenII».«rtDisplacementScale» : _root_.«YeChenII».«RtIsometriesSpec».«rtDisplacementScale_type» :=
  @_root_.«YeChenII».«rtDisplacementScale_conditional» (@_root_.«YeChenII».«rtAffineIsolationFixed») (@_root_.«YeChenII».«rtAffineIsolationRecenter»)
theorem _root_.«YeChenII».«rtNoIsolatedDisk» : _root_.«YeChenII».«RtIsometriesSpec».«rtNoIsolatedDisk_type» :=
  @_root_.«YeChenII».«rtNoIsolatedDisk_conditional» (@_root_.«YeChenII».«rtAffineIsolationFixed») (@_root_.«YeChenII».«rtAffineIsolationRecenter»)
theorem _root_.«YeChenII».«rtPrefixIsometries» : _root_.«YeChenII».«RtIsometriesSpec».«rtPrefixIsometries_type» :=
  @_root_.«YeChenII».«rtPrefixIsometries_conditional» (@_root_.«YeChenII».«rtAffineIsolationFixed») (@_root_.«YeChenII».«rtAffineIsolationRecenter»)
