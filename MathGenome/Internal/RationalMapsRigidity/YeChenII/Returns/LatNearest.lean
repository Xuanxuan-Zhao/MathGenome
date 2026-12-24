import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.LatNearest
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRotation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtPrefix

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtIsometries
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRotation
open Filter Set Function
open scoped Topology

noncomputable section

namespace YeChenII
namespace LatNearestProof

open DiskSpec
open RtTwoSpec
open RtIsometriesSpec
open LimitSpec (FreeUltrafilter freeFilter)
open RatdefsSpec (ratIterate)
open RtPrefixSpec (affineChart affinePrefix)

open private finite_source_coe from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
open private affine_mem_disk affine_coord_holomorphic_inj affine_comp_at
  affine_image_eq affine_chart_inj from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtPrefix

private theorem eventuallyOnFree {l : Filter ℕ} (hl : l ≤ atTop)
    {P : ℕ → Prop} (h : ∀ u : FreeUltrafilter, freeFilter u ≤ l →
      ∀ᶠ n in freeFilter u, P n) : ∀ᶠ n in l, P n := by
  classical
  apply Filter.mem_iff_ultrafilter.mpr
  intro v hv
  exact h ⟨v, hv.trans hl⟩ hv

private theorem fixed_le_atTop (u : Option FreeUltrafilter) :
    fixedReturnFilter u ≤ atTop := by
  cases u with
  | none => exact le_rfl
  | some u => exact u.property

private theorem locally_mono {l l' : Filter ℕ} (hle : l' ≤ l)
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {U : Set ℂ} {G : ℂ → ℂ}
    (h : LimitSpec.TendstoLocallyUniformlyOn l dist D F U G) :
    LimitSpec.TendstoLocallyUniformlyOn l' dist D F U G :=
  ⟨fun K hK hKU => hle (h.1 K hK hKU),
    fun K hK hKU ε hε => hle (h.2 K hK hKU ε hε)⟩

private theorem hypotheses_mono {A : NearestReturnData} {l l' : Filter ℕ} {s : ℝ}
    (h : NearestReturnHypotheses A l s) (hle : l' ≤ l) :
    NearestReturnHypotheses A l' s :=
  ⟨h.time.mono_left hle, hle h.radius_pos, h.neighborhood_pos, locally_mono hle h.identity,
    hle h.minimizing_time, hle h.long_displacement.1, h.long_displacement.2.mono hle⟩

private theorem locallyAtMoving {l : Filter ℕ} {D : ℕ → Set ℂ}
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {z : ℕ → ℂ} {w : ℂ}
    (h : LimitSpec.TendstoLocallyUniformlyOn l dist D F univ G)
    (hz : Tendsto z l (𝓝 w)) (hG : ContinuousAt G w) :
    (∀ᶠ n in l, z n ∈ D n) ∧ Tendsto (fun n => F n (z n)) l (𝓝 (G w)) := by
  have he : ∀ᶠ n in l, z n ∈ Metric.closedBall w 1 := by
    have hh : ∀ᶠ n in l, z n ∈ Metric.ball w 1 := hz (Metric.ball_mem_nhds w zero_lt_one)
    exact hh.mono fun _ hn => Metric.ball_subset_closedBall hn
  have hK := isCompact_closedBall w 1
  refine ⟨he.mp ((h.1 _ hK (subset_univ _)).mono fun _ hn hzn => hn hzn), ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  filter_upwards [he, h.2 _ hK (subset_univ _) _ hε',
    Metric.tendsto_nhds.mp (hG.tendsto.comp hz) _ hε'] with n hn hFn hGn
  change dist (G (z n)) (G w) < ε / 2 at hGn
  exact (dist_triangle _ (G (z n)) _).trans_lt (by linarith [hFn _ hn])

private theorem chart_prefix_eq {f : S → S} {a : ℕ} {p d z : ℂ}
    (hz : z ∈ normalizedReturnDomain f a p d) :
    returnChart p d (normalizedReturn f a p d z) = f^[a] (returnChart p d z) := by
  change d ≠ 0 ∧ f^[a] (returnChart p d z) ∈ finiteChart.source at hz
  unfold returnChart normalizedReturn
  change sphereFinite (p + d * ((finiteChart (f^[a] (sphereFinite (p + d * z))) - p) / d)) = _
  rw [mul_div_cancel₀ _ hz.1, add_sub_cancel]
  exact finiteChart.left_inv hz.2

private theorem chart_injective {p d : ℂ} (hd : d ≠ 0) :
    Injective (returnChart p d) := by
  intro x y he
  exact mul_left_cancel₀ hd (add_left_cancel (OnePoint.coe_injective he))

private theorem normalizedPowers (A : NearestReturnData) {l : Filter ℕ}
    (a : ℕ → ℕ) (G : ℂ → ℂ) (hG : Continuous G)
    (h : LimitSpec.TendstoLocallyUniformlyOn l dist
      (fun n => A.prefixDomain n (a n)) (fun n => A.prefix n (a n)) univ G)
    (hd : ∀ᶠ n in l, A.step n ≠ 0) (j : ℕ) (z : ℂ) :
    (∀ᶠ n in l, z ∈ A.prefixDomain n (j * a n)) ∧
    Tendsto (fun n => A.prefix n (j * a n) z) l (𝓝 (G^[j] z)) := by
  induction j with
  | zero =>
    have hz : ∀ᶠ n in l, z ∈ A.prefixDomain n (0 * a n) := by
      filter_upwards [hd] with n hn
      refine ⟨hn, ?_⟩
      simpa [returnChart] using finite_source_coe (A.p n + A.step n * z)
    refine ⟨hz, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hd, hz] with n hn hzn
    symm
    apply chart_injective hn
    simpa [NearestReturnData.prefix] using (chart_prefix_eq hzn)
  | succ j ih =>
    have hm := locallyAtMoving h ih.2 (hG.continuousAt (x := G^[j] z))
    have he : ∀ᶠ n in l,
        z ∈ A.prefixDomain n ((j + 1) * a n) ∧
        A.prefix n ((j + 1) * a n) z = A.prefix n (a n) (A.prefix n (j * a n) z) := by
      filter_upwards [hd, ih.1, hm.1] with n hn hj ha
      have hphys : returnChart (A.p n) (A.step n) (A.prefix n (j * a n) z) =
          A.f.val^[j * a n] (returnChart (A.p n) (A.step n) z) := chart_prefix_eq hj
      have hphys' : returnChart (A.p n) (A.step n)
          (A.prefix n (a n) (A.prefix n (j * a n) z)) =
          A.f.val^[a n] (returnChart (A.p n) (A.step n) (A.prefix n (j * a n) z)) :=
        chart_prefix_eq ha
      have hmul : (j + 1) * a n = a n + j * a n := by rw [Nat.succ_mul, add_comm]
      have hz : z ∈ A.prefixDomain n ((j + 1) * a n) := by
        refine ⟨hn, ?_⟩
        have hf := ha.2
        rwa [hphys, ← Function.iterate_add_apply, ← hmul] at hf
      exact ⟨hz, chart_injective hn (by
        rw [show returnChart (A.p n) (A.step n) (A.prefix n ((j+1)*a n) z) =
          A.f.val^[(j+1)*a n] (returnChart (A.p n) (A.step n) z) from chart_prefix_eq hz,
          hphys', hphys, hmul, Function.iterate_add_apply])⟩
    refine ⟨he.mono fun _ hn => hn.1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact hm.2.congr' (he.mono fun _ hn => hn.2.symm)

private def largePrefix (A : NearestReturnData) (n a : ℕ) : ℂ → ℂ :=
  affinePrefix A.f (A.p n) (A.radius n) a

private def chartScale (A : NearestReturnData) (n : ℕ) : ℂ :=
  A.step n / (A.radius n : ℂ)

private theorem scale_tendsto {A : NearestReturnData} {l : Filter ℕ}
    (h : LimitSpec.ScaleIsLittleO l A.step A.radius) :
    Tendsto (chartScale A) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.1, h.2.bound (show 0 < ε / 2 by positivity)] with n hn hb
  rw [dist_zero_right, chartScale, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hn, div_lt_iff₀ hn]
  rw [Real.norm_eq_abs, abs_of_pos hn] at hb
  exact hb.trans_lt (mul_lt_mul_of_pos_right (by linarith) hn)

private theorem large_prefix_data (A : NearestReturnData) (n : ℕ)
    (hr : 0 < A.radius n) {a : ℕ} (ha : a ≤ A.h n) :
    UnivalentOn unitDisk (largePrefix A n a) ∧
    ∀ z ∈ unitDisk, ratIterate A.f a (affineChart (A.p n) (A.radius n) z)
      ∈ finiteChart.source := by
  obtain ⟨hf, hu⟩ := iterateUnivalenceRadius_prefix_univalent A.f (A.h n)
    A.degree_ge_two A.infinity_critical (A.h_pos n) (A.p n) hr a ha
  exact ⟨affine_coord_holomorphic_inj _ _ hr a hu,
    fun z hz => hf (affine_mem_disk _ hr z hz)⟩

private theorem prefix_scale (A : NearestReturnData) (n a : ℕ) (z : ℂ)
    (hr : 0 < A.radius n) (hd : A.step n ≠ 0) :
    largePrefix A n a (chartScale A n * z) = chartScale A n * A.prefix n a z := by
  have hR : (A.radius n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  change (_ - A.p n) / (A.radius n : ℂ) =
    (A.step n / (A.radius n : ℂ)) *
      ((finiteChart (A.f.val^[a] (returnChart (A.p n) (A.step n) z)) - A.p n) / A.step n)
  have hcoord : (A.radius n : ℂ) * (chartScale A n * z) = A.step n * z := by
    rw [← mul_assoc, chartScale, mul_div_cancel₀ _ hR]
  change (finiteChart (A.f.val^[a] (sphereFinite (A.p n +
    (A.radius n : ℂ) * (chartScale A n * z)))) - A.p n) / (A.radius n : ℂ) = _
  rw [hcoord]
  unfold returnChart
  field_simp

private theorem prefix_center_one (A : NearestReturnData) (n : ℕ)
    (hd : A.step n ≠ 0) :
    (0 : ℂ) ∈ A.prefixDomain n (A.k n) ∧ A.prefix n (A.k n) 0 = 1 := by
  have he : A.f.val^[A.k n] (sphereFinite (A.p n)) ≠ sphereInfty := by
    intro he
    apply hd
    change OnePoint.elim (A.f.val^[A.k n] (sphereFinite (A.p n))) 0
      (fun z => z - A.p n) = _
    rw [he]
    rfl
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp he
  have hs : A.step n = w - A.p n := by
    change OnePoint.elim (A.f.val^[A.k n] (sphereFinite (A.p n))) 0
      (fun z => z - A.p n) = _
    rw [← hw]
    rfl
  have he' : A.f.val^[A.k n] (returnChart (A.p n) (A.step n) 0) = sphereFinite w := by
    rw [returnChart, mul_zero, add_zero]; exact hw.symm
  refine ⟨⟨hd, he' ▸ ?_⟩, ?_⟩
  · exact finite_source_coe _
  · change (finiteChart (A.f.val^[A.k n] (returnChart (A.p n) (A.step n) 0)) -
      A.p n) / A.step n = _
    rw [he']
    change (w - A.p n) / A.step n = 1
    rw [← hs, div_self hd]

private theorem large_center_tendsto {A : NearestReturnData} {l : Filter ℕ}
    {a : ℕ → ℕ} {β : ℂ} (hr : ∀ᶠ n in l, 0 < A.radius n ∧ A.step n ≠ 0)
    (hs : Tendsto (chartScale A) l (𝓝 0))
    (h : Tendsto (fun n => A.prefix n (a n) 0) l (𝓝 β)) :
    Tendsto (fun n => largePrefix A n (a n) 0) l (𝓝 0) := by
  have hh := hs.mul h
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [hr] with n hn
  simpa using (prefix_scale A n (a n) 0 hn.1 hn.2).symm

/-- The displacement-chart secant from zero to one is a secant over a shrinking segment in the radius chart. -/
private theorem large_deriv_tendsto {A : NearestReturnData} {l : Filter ℕ}
    {a : ℕ → ℕ} {β₀ β₁ : ℂ}
    (hr : ∀ᶠ n in l, 0 < A.radius n ∧ A.step n ≠ 0)
    (ha : ∀ᶠ n in l, a n ≤ A.h n)
    (hs : Tendsto (chartScale A) l (𝓝 0))
    (h₀ : Tendsto (fun n => A.prefix n (a n) 0) l (𝓝 β₀))
    (h₁ : Tendsto (fun n => A.prefix n (a n) 1) l (𝓝 β₁)) :
    Tendsto (fun n => deriv (largePrefix A n (a n)) 0) l (𝓝 (β₁ - β₀)) := by
  obtain ⟨C, hC, hkoebe⟩ := koebeHalfDiskQuotients
  let Q := fun n => (A.prefix n (a n) 1 - A.prefix n (a n) 0) /
    deriv (largePrefix A n (a n)) 0
  have hQ : Tendsto Q l (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall : ∀ᶠ n in l, ‖chartScale A n‖ < min (1 / 2) (ε / C) := by
      simpa [dist_zero_right] using
        Metric.tendsto_nhds.mp hs _ (lt_min (by norm_num) (div_pos hε hC))
    filter_upwards [hr, ha, hsmall] with n hn han hsn
    have hnz : chartScale A n ≠ 0 :=
      div_ne_zero hn.2 (Complex.ofReal_ne_zero.mpr hn.1.ne')
    have hz : chartScale A n ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      simpa using (lt_of_lt_of_le hsn (min_le_left _ _)).le
    have h := (hkoebe _ 0 1 zero_lt_one (large_prefix_data A n hn.1 han).1
      _ hz 0 (by simp) ).2 hnz
    rw [sub_zero, ← mul_one (chartScale A n),
      prefix_scale A n (a n) 1 hn.1 hn.2] at h
    have hzero := prefix_scale A n (a n) 0 hn.1 hn.2
    rw [mul_zero] at hzero
    rw [hzero, ← mul_sub, mul_one, mul_div_cancel_left₀ _ hnz, div_one] at h
    rw [dist_eq_norm]
    exact h.trans_lt (by
      have hh := (lt_min_iff.mp hsn).2
      exact (mul_comm C _).trans_lt ((lt_div_iff₀ hC).mp hh))
  have hlim := (h₁.sub h₀).div hQ (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [div_one] at hlim
  apply hlim.congr'
  filter_upwards [Metric.tendsto_nhds.mp hQ 1 zero_lt_one] with n hn
  have hq : Q n ≠ 0 := by
    intro hz
    simp [hz, dist_eq_norm] at hn
  exact div_div_cancel₀ (show A.prefix n (a n) 1 - A.prefix n (a n) 0 ≠ 0 from
    fun hz => hq (by simp [Q, hz]))

private theorem large_taylor (F : ℂ → ℂ) (hF : UnivalentOn unitDisk F) {C : ℝ}
    (hC : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), z ≠ 0 →
      ‖((F z - F 0) / z) / deriv F 0 - 1‖ ≤ C * ‖z‖)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖F z - F 0 - deriv F 0 * z‖ ≤ C * ‖z‖ * ‖deriv F 0‖ * ‖z‖ := by
  by_cases hzero : z = 0
  · simp [hzero]
  have hder : deriv F 0 ≠ 0 :=
    univalent_deriv_ne zero_lt_one hF (Metric.mem_ball_self zero_lt_one)
  have h := hC z (by simpa using hz) hzero
  have he : F z - F 0 - deriv F 0 * z =
      (((F z - F 0) / z) / deriv F 0 - 1) * deriv F 0 * z := by
    field_simp
  rw [he, norm_mul, norm_mul]
  gcongr

/-- Commutation with the minimizing prefix bounds every small radius-chart return in displacement units. -/
private theorem return_gap (A : NearestReturnData) (v : FreeUltrafilter) {t : ℕ → ℕ}
    (H : NearestReturnHypotheses A (freeFilter v) s)
    (hscale : Tendsto (chartScale A) (freeFilter v) (𝓝 0))
    (κ : ℂ) (hκ : κ ≠ 1)
    (hder : Tendsto (fun n => deriv (largePrefix A n (A.k n)) 0)
      (freeFilter v) (𝓝 κ))
    (hsmall : ∃ δ C : ℝ, 0 < δ ∧
      ∀ᶠ n in freeFilter v, ∀ a : ℕ, 0 < a → a < A.h n →
        ‖largePrefix A n a 0‖ < δ → ‖deriv (largePrefix A n a) 0‖ ≤ C)
    (ht : ∀ᶠ n in freeFilter v, t n ≤ A.h n)
    (hmem : ∀ a : ℕ → ℕ, (∀ᶠ n in freeFilter v, a n ≤ A.h n) →
      (∃ B : ℝ, ∀ᶠ n in freeFilter v, ‖A.prefix n (a n) 0‖ ≤ B) →
      ∀ᶠ n in freeFilter v, ¬ (0 < a n ∧ a n < t n)) :
    ∃ γ > (0 : ℝ), ∀ᶠ n in freeFilter v, ∀ a : ℕ, 0 < a → a < t n →
      γ ≤ ‖largePrefix A n a 0‖ := by
  classical
  let : NeBot (freeFilter v) := inferInstanceAs (NeBot v.val.toFilter)
  obtain ⟨δ, C, hδ, hsmall⟩ := hsmall
  obtain ⟨D, hD, hdist⟩ := koebeTwoPoint (1/2) (by norm_num) (by norm_num)
  obtain ⟨E, hE, hsec⟩ := koebeHalfDiskQuotients
  let B := ‖κ‖ + 1
  let c := ‖κ - 1‖ / 4
  have hc : 0 < c := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hκ)) (by norm_num)
  have hB : 0 < B := by dsimp [B]; positivity
  let γ := min (min δ (1/2)) (c / (E * B))
  have hγ : 0 < γ := lt_min (lt_min hδ (by norm_num)) (div_pos hc (mul_pos hE hB))
  refine ⟨γ, hγ, ?_⟩
  by_contra hbad
  have hbad' : ∀ᶠ n in v.val, ∃ a : ℕ, 0 < a ∧ a < t n ∧
      ‖largePrefix A n a 0‖ < γ := by
    have hh := Ultrafilter.eventually_not.mpr hbad
    exact hh.mono fun n hn => by push Not at hn; exact hn
  let a := fun n => if ha : ∃ a : ℕ, 0 < a ∧ a < t n ∧
      ‖largePrefix A n a 0‖ < γ then ha.choose else 0
  have ha : ∀ᶠ n in freeFilter v, 0 < a n ∧ a n < t n ∧
      ‖largePrefix A n (a n) 0‖ < γ := hbad'.mono fun n hn => by
    rw [show a n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hsmallscale : ∀ᶠ n in freeFilter v, ‖chartScale A n‖ < 1/2 := by
    simpa using Metric.tendsto_nhds.mp hscale _ (show (0 : ℝ) < 1/2 by norm_num)
  have hderbounds : ∀ᶠ n in freeFilter v,
      ‖deriv (largePrefix A n (A.k n)) 0‖ ≤ B ∧
      2*c ≤ ‖deriv (largePrefix A n (A.k n)) 0 - 1‖ := by
    filter_upwards [Metric.tendsto_nhds.mp hder 1 zero_lt_one,
      Metric.tendsto_nhds.mp hder c hc] with n hn hn'
    rw [dist_eq_norm] at hn hn'
    constructor
    · dsimp [B]
      have hh := norm_add_le (deriv (largePrefix A n (A.k n)) 0 - κ) κ
      rw [sub_add_cancel] at hh
      linarith
    · have hh := norm_add_le (κ - deriv (largePrefix A n (A.k n)) 0)
          (deriv (largePrefix A n (A.k n)) 0 - 1)
      rw [show κ - deriv (largePrefix A n (A.k n)) 0 +
        (deriv (largePrefix A n (A.k n)) 0 - 1) = κ - 1 by ring] at hh
      rw [show ‖κ - deriv (largePrefix A n (A.k n)) 0‖ =
        ‖deriv (largePrefix A n (A.k n)) 0 - κ‖ from norm_sub_rev _ _] at hh
      dsimp [c] at *
      linarith
  have hb : ∀ᶠ n in freeFilter v, ‖A.prefix n (a n) 0‖ ≤ (D*C+1)/c := by
    filter_upwards [ha, ht, H.radius_pos, H.minimizing_time, hsmall, hsmallscale,
      hderbounds] with n han htn hr hk hbound hsc hdk
    let X := largePrefix A n (a n) 0
    let S := chartScale A n
    let K := largePrefix A n (A.k n)
    let J := largePrefix A n (a n)
    have ha' := han.2.1.trans_le htn
    have hd := norm_pos_iff.mp hk.2.2.1
    have hsne : S ≠ 0 := div_ne_zero hd (Complex.ofReal_ne_zero.mpr hr.ne')
    have hX : ‖X‖ < 1/2 := han.2.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hδ' : ‖X‖ < δ := han.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hk0 : K 0 = S := by
      simpa [K, S, (prefix_center_one A n hd).2] using prefix_scale A n (A.k n) 0 hr hd
    obtain ⟨hJu, hJfin⟩ := large_prefix_data A n hr ha'.le
    obtain ⟨hKu, hKfin⟩ := large_prefix_data A n hr hk.2.1.le
    have hz0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
    have hcomm : K X = J S := by
      have h₁ := affine_comp_at A.f (A.p n) hr (a n) (A.k n) (hJfin _ hz0)
      have h₂ := affine_comp_at A.f (A.p n) hr (A.k n) (a n) (hKfin _ hz0)
      rw [← hk0]
      change _ = _
      rw [add_comm (a n) (A.k n)] at h₂
      exact h₁.trans h₂.symm
    have hJ : ‖J S - X‖ ≤ D * C * ‖S‖ := by
      have hh := (hdist J 0 1 zero_lt_one hJu S
        (by simpa using hsc.le) 0 (by simp)).2.2.2
      simp only [sub_zero] at hh
      refine hh.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hbound _ han.1 ha' hδ') (by linarith)) (norm_nonneg _)
    have hT := large_taylor K hKu
      (fun z hz hz' => by
        simpa using (hsec K 0 1 zero_lt_one hKu z hz 0 (by simp)).2 hz') hX.le
    have hcoef : E * ‖X‖ * ‖deriv K 0‖ ≤ c := by
      have hxc : ‖X‖ ≤ c / (E*B) := han.2.2.le.trans (min_le_right _ _)
      calc
        E * ‖X‖ * ‖deriv K 0‖ ≤ E * (c / (E*B)) * B := by gcongr; exact hdk.1
        _ = c := by field_simp
    have hT' := hT.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
    have hsum := norm_add_le (K X - K 0 - X) (-(K X - K 0 - deriv K 0 * X))
    rw [show K X - K 0 - X + -(K X - K 0 - deriv K 0 * X) =
      (deriv K 0 - 1) * X by ring, norm_mul, norm_neg] at hsum
    have hh : ‖K X - K 0 - X‖ ≤ (D*C + 1) * ‖S‖ := by
      rw [hcomm, hk0, sub_right_comm]
      calc
        ‖J S - X - S‖ ≤ ‖J S - X‖ + ‖S‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have hf : c * ‖X‖ ≤ (D*C+1) * ‖S‖ := by
      linarith [mul_le_mul_of_nonneg_right hdk.2 (norm_nonneg X)]
    have hXeq : X = S * A.prefix n (a n) 0 := by
      simpa [X, S] using prefix_scale A n (a n) 0 hr hd
    rw [hXeq, norm_mul, ← mul_left_comm] at hf
    rw [mul_comm (D*C+1)] at hf
    exact (le_div_iff₀ hc).2 (by
      rw [mul_comm]
      exact le_of_mul_le_mul_left hf (norm_pos_iff.mpr hsne))
  exact ((hmem a ((ha.and ht).mono fun _ hn => hn.1.2.1.le.trans hn.2)
    ⟨_, hb⟩).and ha).exists.elim fun n hn => hn.1 ⟨hn.2.1, hn.2.2.1⟩

/-- Decompose each time into its quotient and remainder modulo the first bounded return time. -/
private theorem isolated_blocks (A : NearestReturnData) (n t m : ℕ)
    (hr : 0 < A.radius n) (ht : 0 < t) (hh : A.h n = m*t)
    (b : ℂ) (r δ : ℝ) (hδ : δ ≤ 1) (hsmall : disk b r ⊆ unitDisk)
    (hiso : IsolationSpec.IsolatedUpTo A.f.val t
      (affineChart (A.p n) (A.radius n) '' disk 0 δ))
    (hsub : ∀ j < m, MapsTo (largePrefix A n (j*t)) (disk b r) (disk 0 δ))
    (hsep : ∀ i < m, ∀ j < m, i ≠ j →
      Disjoint (largePrefix A n (i*t) '' disk b r) (largePrefix A n (j*t) '' disk b r)) :
    IsolationSpec.IsolatedUpTo A.f.val (A.h n)
      (returnChart (A.p n) (A.radius n : ℂ) '' disk b r) := by
  let P := affineChart (A.p n) (A.radius n)
  refine ⟨Nat.zero_lt_of_lt (A.h_pos n), ?_⟩
  intro i j hij hj
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, he⟩
  have hi := hij.trans hj
  have hbi : i / t < m := (Nat.div_lt_iff_lt_mul ht).2 (by simpa [hh, mul_comm] using hi)
  have hbj : j / t < m := (Nat.div_lt_iff_lt_mul ht).2 (by simpa [hh, mul_comm] using hj)
  have hri := Nat.mod_lt i ht
  have hrj := Nat.mod_lt j ht
  have hei : i % t + i / t * t = i := by simpa [mul_comm] using Nat.mod_add_div i t
  have hej : j % t + j / t * t = j := by simpa [mul_comm] using Nat.mod_add_div j t
  let X := largePrefix A n (i / t * t) x
  let Y := largePrefix A n (j / t * t) y
  have hXi := hsub _ hbi hx
  have hYj := hsub _ hbj hy
  have ht' : t ≤ A.h n := by
    have hm : 0 < m := Nat.zero_lt_of_lt hbj
    rw [hh]
    exact Nat.le_mul_of_pos_left _ hm
  have hp (q : ℕ) (hq : q < m) (z : ℂ) (hz : z ∈ disk b r) :
      P (largePrefix A n (q*t) z) = A.f.val^[q*t] (P z) :=
    affine_image_eq A.f (A.p n) hr _ ((large_prefix_data A n hr
      (hh ▸ Nat.mul_le_mul_right t hq.le)).2 _ (hsmall hz))
  have he' : A.f.val^[i % t] (P X) = A.f.val^[j % t] (P Y) := by
    dsimp [X, Y]
    rw [hp _ hbi _ hx, hp _ hbj _ hy, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply, hei, hej]
    exact he.symm
  rcases lt_trichotomy (i % t) (j % t) with hlt | heq | hgt
  · exact Set.disjoint_left.mp (hiso.2 _ _ hlt hrj)
      ⟨P X, ⟨X, hXi, rfl⟩, rfl⟩ ⟨P Y, ⟨Y, hYj, rfl⟩, he'.symm⟩
  · have hunit : disk (0 : ℂ) δ ⊆ unitDisk := Metric.ball_subset_ball hδ
    have ⟨hu, hfinite⟩ := large_prefix_data A n hr (hri.le.trans ht')
    have hxy : X = Y := hu.2 (hunit hXi) (hunit hYj) (by
      rw [← affine_chart_inj (A.p n) hr |>.eq_iff]
      change P (affinePrefix A.f (A.p n) (A.radius n) (i % t) X) =
        P (affinePrefix A.f (A.p n) (A.radius n) (i % t) Y)
      unfold P
      rw [affine_image_eq A.f (A.p n) hr _ (hfinite X (hunit hXi)),
        affine_image_eq A.f (A.p n) hr _ (hfinite Y (hunit hYj))]
      rw [← heq] at he'
      exact he')
    have hneq : i / t ≠ j / t := fun e => hij.ne (by rw [heq, e, hej] at hei; exact hei.symm)
    exact Set.disjoint_left.mp (hsep _ hbi _ hbj hneq) ⟨x, hx, rfl⟩ ⟨y, hy, hxy.symm⟩
  · exact Set.disjoint_left.mp (hiso.2 _ _ hgt hri)
      ⟨P Y, ⟨Y, hYj, rfl⟩, rfl⟩ ⟨P X, ⟨X, hXi, rfl⟩, he'⟩

/-- Distinct limiting slopes separate the images of one fixed disk away from zero. -/
private theorem small_disk_separation {l : Filter ℕ} {m : ℕ} (hm : 0 < m)
    {μ : ℂ} (hμ : IsPrimitiveRoot μ m) {δ s : ℝ} (hδ : 0 < δ)
    (hδ₁ : δ < 1) (hs : 0 < s)
    (F : Fin m → ℕ → ℂ → ℂ)
    (hF : ∀ᶠ n in l, ∀ j, UnivalentOn unitDisk (F j n))
    (hcenter : ∀ j, Tendsto (fun n => F j n 0) l (𝓝 0))
    (hder : ∀ j, Tendsto (fun n => deriv (F j n) 0) l (𝓝 (μ ^ j.val))) :
    ∃ (b : ℂ) (r : ℝ), 0 < r ∧ ‖b‖ + r < s ∧ disk b r ⊆ unitDisk ∧
      ∀ᶠ n in l, (∀ j, MapsTo (F j n) (disk b r) (disk 0 δ)) ∧
        ∀ i j, i ≠ j → Disjoint (F i n '' disk b r) (F j n '' disk b r) := by
  classical
  let W : Fin m × Fin m → ℝ := fun p =>
    if p.1 = p.2 then 1 else ‖μ ^ p.1.val - μ ^ p.2.val‖
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨p, _, hp⟩ := Set.exists_min_image univ W finite_univ univ_nonempty
  let e := min 1 (W p)
  have he : 0 < e := lt_min zero_lt_one (by
    dsimp [W]
    split_ifs with heq
    · exact zero_lt_one
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
        heq (Fin.ext (hμ.pow_inj p.1.isLt p.2.isLt h))))
  have he₁ : e ≤ 1 := min_le_left _ _
  have hsep (i j : Fin m) (hij : i ≠ j) : e ≤ ‖μ ^ i.val - μ ^ j.val‖ := by
    exact (min_le_right _ _).trans (by simpa [W, hij] using hp (i,j) (mem_univ _))
  have hnorm (j : Fin m) : ‖μ ^ j.val‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hμ.pow_eq_one hm.ne', one_pow]
  obtain ⟨E, hE, hsec⟩ := koebeHalfDiskQuotients
  let a := min (min δ s / 8) (e / (128 * (E+1)))
  have ha : 0 < a := lt_min (div_pos (lt_min hδ hs) (by norm_num))
    (div_pos he (by positivity))
  have haδ : a ≤ δ / 8 := (min_le_left _ _).trans (by gcongr; exact min_le_left _ _)
  have has : a ≤ s / 8 := (min_le_left _ _).trans (by gcongr; exact min_le_right _ _)
  have haE : a * (128 * (E+1)) ≤ e := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let b : ℂ := a
  let r := e*a/16
  have hr : 0 < r := by dsimp [r]; positivity
  have hnormb : ‖b‖ = a := by simp [b, Complex.norm_real, abs_of_pos ha]
  have hra : r ≤ a/16 := div_le_div_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_right he₁ ha.le) (by norm_num)
  have hz' (z : ℂ) (hz : z ∈ disk b r) : ‖z-b‖ < r ∧ ‖z‖ ≤ 2*a := by
    have hz₁ : ‖z-b‖ < r := by simpa [DiskSpec.disk, Metric.mem_ball, dist_eq_norm] using hz
    refine ⟨hz₁, ?_⟩
    have hh := norm_add_le (z-b) b
    rw [sub_add_cancel, hnormb] at hh
    linarith
  refine ⟨b, r, hr, by rw [hnormb]; linarith, fun z hz => ?_, ?_⟩
  · exact mem_ball_zero_iff.mpr (by linarith [(hz' z hz).2])
  have hc := Filter.eventually_all.mpr fun j => Metric.tendsto_nhds.mp (hcenter j)
    (e*a/16) (by positivity)
  have hd := Filter.eventually_all.mpr fun j => Metric.tendsto_nhds.mp (hder j)
    (e/32) (by positivity)
  filter_upwards [hF, hc, hd] with n hn hcn hdn
  have hclose (j : Fin m) (z : ℂ) (hz : z ∈ disk b r) :
      ‖F j n z - (μ ^ j.val) * b‖ < e*a/3 := by
    obtain ⟨hzr, hza⟩ := hz' z hz
    have hh := large_taylor (F j n) (hn j)
      (fun w hw hw' => by simpa using (hsec _ 0 1 zero_lt_one (hn j) w hw 0 (by simp)).2 hw')
      (show ‖z‖ ≤ 1/2 by linarith)
    have hdr : ‖deriv (F j n) 0 - μ^j.val‖ < e/32 := by simpa only [dist_eq_norm] using hdn j
    have hD : ‖deriv (F j n) 0‖ ≤ 2 := by
      have ht := norm_add_le (deriv (F j n) 0 - μ^j.val) (μ^j.val)
      rw [sub_add_cancel, hnorm] at ht
      linarith
    have hquad : E * ‖z‖ * ‖deriv (F j n) 0‖ * ‖z‖ ≤ e*a/16 := by
      calc
        _ ≤ E * (2*a) * 2 * (2*a) := by gcongr
        _ ≤ e*a/16 := by nlinarith [mul_le_mul_of_nonneg_right haE ha.le]
    calc
      _ = ‖(F j n z - F j n 0 - deriv (F j n) 0*z) +
        ((deriv (F j n) 0 - μ^j.val)*z + (μ^j.val*(z-b) + F j n 0))‖ := by congr 1; ring
      _ ≤ ‖F j n z - F j n 0 - deriv (F j n) 0*z‖ +
        (‖(deriv (F j n) 0 - μ^j.val)*z‖ + (‖μ^j.val*(z-b)‖ + ‖F j n 0‖)) :=
        (norm_add_le _ _).trans (add_le_add le_rfl
          ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))))
      _ < _ := by
        rw [norm_mul, norm_mul, hnorm, one_mul]
        have hlin := mul_le_mul hdr.le hza (norm_nonneg _) (by positivity)
        have hcn' : ‖F j n 0‖ < e*a/16 := by simpa using hcn j
        dsimp [r] at hzr
        linarith [hh.trans hquad, mul_pos he ha]
  refine ⟨fun j z hz => ?_, fun i j hij => Set.disjoint_left.mpr ?_⟩
  · apply mem_ball_zero_iff.mpr
    have hh := norm_add_le (F j n z - μ ^ j.val * b) (μ ^ j.val * b)
    rw [sub_add_cancel, norm_mul, hnorm, one_mul, hnormb] at hh
    nlinarith [hclose j z hz, mul_le_mul_of_nonneg_right he₁ ha.le]
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hh := norm_sub_le (F j n y - μ^j.val*b) (F i n x - μ^i.val*b)
    rw [heq, show F i n x - μ^j.val*b - (F i n x - μ^i.val*b) =
      (μ^i.val-μ^j.val)*b by ring, norm_mul, hnormb] at hh
    have hj := hclose j y hy
    rw [heq] at hj
    linarith [hclose i x hx, mul_le_mul_of_nonneg_right (hsep i j hij) ha.le,
      mul_pos he ha]

/-- A bounded denominator selects two fixed powers whose limits would disagree at zero. -/
private theorem denominator_tendsto (A : NearestReturnData) {l : Filter ℕ}
    (hl : l ≤ atTop) (s : ℝ) (H : NearestReturnHypotheses A l s)
    (hF : RtAffineIsolationSpec.AffineIdentityLimit l
      (fun _ => A.f.val) A.h A.p A.step univ)
    (hG : LimitSpec.TendstoLocallyUniformlyOn l dist
      (fun n => A.prefixDomain n (A.k n)) (fun n => A.prefix n (A.k n))
      univ (fun z => z + 1)) :
    Tendsto (fun n => returnDenominator (A.h n) (A.k n)) l atTop := by
  classical
  let q := fun n => returnDenominator (A.h n) (A.k n)
  let m := fun n => returnNumerator (A.h n) (A.k n)
  have hrel : ∀ᶠ n in l, 0 < q n ∧ m n < q n ∧ q n * A.k n = m n * A.h n := by
    filter_upwards [H.minimizing_time] with n hn
    have hh : q n * (A.h n).gcd (A.k n) = A.h n :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hk : m n * (A.h n).gcd (A.k n) = A.k n :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hlt : m n < q n := by
      by_contra! hf
      exact (not_le_of_gt hn.2.1) (hh.symm.trans_le
        ((Nat.mul_le_mul_right _ hf).trans_eq hk))
    refine ⟨Nat.zero_lt_of_lt hlt, hlt, ?_⟩
    calc
      q n * A.k n = q n * (m n * (A.h n).gcd (A.k n)) := congrArg _ hk.symm
      _ = m n * (q n * (A.h n).gcd (A.k n)) := mul_left_comm _ _ _
      _ = m n * A.h n := congrArg _ hh
  refine tendsto_atTop.2 fun N => eventuallyOnFree hl fun v hv => ?_
  let : NeBot (freeFilter v) := inferInstanceAs (NeBot v.val.toFilter)
  by_contra hbad
  have hlt : ∀ᶠ n in v.val, q n < N :=
    (Ultrafilter.eventually_not.mpr hbad).mono fun _ hn => lt_of_not_ge hn
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp
    (hlt.mono fun n hn => show ∃ j : Fin N, q n = j.val from ⟨⟨q n, hn⟩, rfl⟩)
  have hrel' : ∀ᶠ n in freeFilter v, 0 < q n ∧ m n < q n ∧ q n * A.k n = m n * A.h n := hv hrel
  have hm : ∀ᶠ n in v.val, m n < N := hrel'.mp
    (hlt.mono fun _ hb ha => ha.2.1.trans hb)
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp
    (hm.mono fun n hn => show ∃ i : Fin N, m n = i.val from ⟨⟨m n, hn⟩, rfl⟩)
  have hjpos : 0 < j.val := (hrel'.and hj).exists.elim fun n hn => hn.2 ▸ hn.1.1
  have hd := hv (H.minimizing_time.mono fun n hn => norm_pos_iff.mp hn.2.2.1)
  have hlong := (normalizedPowers A A.h id continuous_id (locally_mono hv hF) hd i.val 0).2
  have hshort := (normalizedPowers A A.k (fun z => z + 1)
    (continuous_id.add continuous_const) (locally_mono hv hG) hd j.val 0).2
  have he : (fun n => A.prefix n (j.val * A.k n) 0) =ᶠ[freeFilter v]
      (fun n => A.prefix n (i.val * A.h n) 0) := by
    filter_upwards [hv hrel, hj, hi] with n hn hnj hni
    rw [← hnj, ← hni, hn.2.2]
  have hz := tendsto_nhds_unique hshort (hlong.congr' he.symm)
  have hval (b : ℕ) : ((fun z : ℂ => z + 1)^[b]) 0 = (b : ℂ) := by
    induction b with
    | zero => simp
    | succ b hb => rw [Function.iterate_succ_apply', hb, Nat.cast_succ]
  rw [hval, Function.iterate_id, id_eq] at hz
  exact (Nat.ne_of_gt hjpos) (by exact_mod_cast hz)

private theorem rotation_impossible (A : NearestReturnData) (v : FreeUltrafilter) (s : ℝ)
    (H : NearestReturnHypotheses A (freeFilter v) s)
    (hscale : LimitSpec.ScaleIsLittleO (freeFilter v) A.step A.radius)
    (hno : rtNoIsolatedDisk_type) (hrot : RtRotationSpec.rtRotation_type)
    (κ : ℂ) (hκ : κ ≠ 1)
    (hNk : LimitSpec.TendstoLocallyUniformlyOn (freeFilter v) dist
      (fun n => A.prefixDomain n (A.k n)) (fun n => A.prefix n (A.k n))
      univ (fun z => 1 + κ*z)) : False := by
  classical
  let C := 2 / ‖1-κ‖ + 1
  obtain ⟨hmem, _, _, _, t, m, hprog, w, hw, k, μ, η, hk, hm, hμ, hNt⟩ :=
    hrot A (some v) s H κ hκ hNk C (by dsimp [C]; linarith)
  have e : w = v := Subtype.ext (Ultrafilter.eq_of_le hw)
  subst w
  let : NeBot (freeFilter v) := inferInstanceAs (NeBot v.val.toFilter)
  have he : ∀ᶠ n in freeFilter v, 0 < t n ∧ A.h n = k * t n ∧
      RtRotationSpec.rotationTimes A C n = {a | ∃ j ≤ k, a = j * t n} := by
    filter_upwards [hprog, hm] with n hn hmn
    exact ⟨hn.1, hmn ▸ hn.2.2.1, hmn ▸ hn.2.2.2.2⟩
  have ht : ∀ᶠ n in freeFilter v, t n ≤ A.h n := he.mono fun n hn => by
    rw [hn.2.1]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hmem' (a : ℕ → ℕ) (ha : ∀ᶠ n in freeFilter v, a n ≤ A.h n)
      (hb : ∃ B : ℝ, ∀ᶠ n in freeFilter v, ‖A.prefix n (a n) 0‖ ≤ B) :
      ∀ᶠ n in freeFilter v, ¬ (0 < a n ∧ a n < t n) := by
    filter_upwards [he, hmem a ha hb] with n hn hmemn
    rw [hn.2.2] at hmemn
    obtain ⟨j, _, hj⟩ := hmemn
    rw [hj]
    intro hbad
    have hj' : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hbad)
    exact (not_le_of_gt hbad.2) (Nat.le_mul_of_pos_left _ hj')
  have hconv : TendstoLocallyUniformlyOn (fun n => largePrefix A n (A.h n)) id
      (freeFilter v) (disk 0 s) := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mpr
    intro K hKU hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [H.identity.2 K hK hKU ε hε] with n hn z hz
    rw [dist_comm]
    exact hn z hz
  obtain ⟨r, hr, hr1, hrs, _, _, hsmall, hiso⟩ :=
    affineReturnPrefixesAlong (freeFilter v) A.f A.degree_ge_two A.infinity_critical
      A.h A.h_pos A.p s H.time H.radius_pos H.neighborhood_pos hconv
  have hsmall' : ∃ δ D : ℝ, 0 < δ ∧
      ∀ᶠ n in freeFilter v, ∀ a : ℕ, 0 < a → a < A.h n →
        ‖largePrefix A n a 0‖ < δ → ‖deriv (largePrefix A n a) 0‖ ≤ D := by
    obtain ⟨δ, c, D, hδ, _, _, hh⟩ := hsmall
    refine ⟨δ, D, hδ, ?_⟩
    filter_upwards [hh] with n hn a ha hah hz
    exact (hn a ha hah 0 (Metric.mem_ball_self hδ) (mem_ball_zero_iff.mpr hz)).2.1
  have hR := H.radius_pos.and (H.minimizing_time.mono fun _ hn => norm_pos_iff.mp hn.2.2.1)
  have hd := hR.mono fun _ hn => hn.2
  have hscl := scale_tendsto hscale
  have hkp (z : ℂ) := (locallyAtMoving hNk (tendsto_const_nhds (x := z))
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt (x := z))).2
  have hD := large_deriv_tendsto hR (H.minimizing_time.mono fun _ hn => hn.2.1.le)
    hscl (hkp 0) (hkp 1)
  simp only [mul_zero, mul_one, add_zero, add_sub_cancel_left] at hD
  obtain ⟨γ, hγ, hgap⟩ := return_gap A v H hscl κ hκ hD hsmall' ht hmem'
  obtain ⟨δ, hδ, hδr, hiso'⟩ := hiso γ hγ
  have hisot : ∀ᶠ n in freeFilter v, IsolationSpec.IsolatedUpTo A.f.val (t n)
      (affineChart (A.p n) (A.radius n) '' disk 0 δ) := by
    filter_upwards [he, ht, hgap, hiso'] with n hn htn hg hi
    exact hi (t n) hn.1 htn hg
  let G : ℂ → ℂ := fun z => μ*z + η
  have hG : Continuous G := (continuous_const.mul continuous_id).add continuous_const
  have hpower (j : Fin k) (z : ℂ) := (normalizedPowers A t G hG hNt hd j.val z).2
  have hdiff (j : ℕ) : (G^[j]) 1 - (G^[j]) 0 = μ^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', ← ih]
      dsimp [G]
      ring
  let F := fun (j : Fin k) n => largePrefix A n (j.val * t n)
  have hle (j : Fin k) : ∀ᶠ n in freeFilter v, j.val * t n ≤ A.h n :=
    he.mono fun n hn => hn.2.1 ▸ Nat.mul_le_mul_right _ j.isLt.le
  have hF : ∀ᶠ n in freeFilter v, ∀ j, UnivalentOn unitDisk (F j n) := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [H.radius_pos, hle j] with n hn hj using (large_prefix_data A n hn hj).1
  have hcenter (j : Fin k) := large_center_tendsto hR hscl (hpower j 0)
  have hder (j : Fin k) := hdiff j.val ▸
      large_deriv_tendsto hR (hle j) hscl (hpower j 0) (hpower j 1)
  obtain ⟨b, u, hu, hbu, hball, hsep⟩ := small_disk_separation
    (show 0 < k by omega) hμ hδ (hδr.trans hr1) H.neighborhood_pos F hF hcenter hder
  have hfull : ∀ᶠ n in freeFilter v, IsolationSpec.IsolatedUpTo A.f.val (A.h n)
      (returnChart (A.p n) (A.radius n : ℂ) '' disk b u) := by
    filter_upwards [H.radius_pos, he, hisot, hsep] with n hn ht' hi hp
    exact isolated_blocks A n (t n) k hn ht'.1 ht'.2.1 b u δ (hδr.trans hr1).le hball hi
      (fun j hj => hp.1 ⟨j, hj⟩)
      (fun i hi j hj hne => hp.2 ⟨i, hi⟩ ⟨j, hj⟩ fun e => hne (congrArg Fin.val e))
  have hnot : ∀ᶠ n in freeFilter v, ¬ IsolationSpec.IsolatedUpTo A.f.val (A.h n)
      (returnChart (A.p n) (A.radius n : ℂ) '' disk b u) :=
    hno A (some v) s H b u hu hbu
  exact (hnot.and hfull).exists.elim fun n hn => hn.1 hn.2

private theorem translation_limit (hscale : rtDisplacementScale_type)
    (hno : rtNoIsolatedDisk_type) (hiso : rtPrefixIsometries_type)
    (hrot : RtRotationSpec.rtRotation_type)
    (A : NearestReturnData) (u : Option FreeUltrafilter) (s : ℝ)
    (H : NearestReturnHypotheses A (fixedReturnFilter u) s) :
    LimitSpec.TendstoLocallyUniformlyOn (fixedReturnFilter u) dist
      (fun n => A.prefixDomain n (A.k n)) (fun n => A.prefix n (A.k n))
      univ (fun z => z + 1) := by
  have hfree (v : FreeUltrafilter) (hv : freeFilter v ≤ fixedReturnFilter u) :
      LimitSpec.TendstoLocallyUniformlyOn (freeFilter v) dist
        (fun n => A.prefixDomain n (A.k n)) (fun n => A.prefix n (A.k n))
        univ (fun z => z + 1) := by
    let : NeBot (freeFilter v) := inferInstanceAs (NeBot v.val.toFilter)
    have H' := hypotheses_mono H hv
    have hcenter := H'.minimizing_time.mono fun n hn =>
      prefix_center_one A n (norm_pos_iff.mp hn.2.2.1)
    obtain ⟨α, β, _, hN, _⟩ := hiso A u s H v hv A.k (fun _ => 0)
      (H'.minimizing_time.mono fun _ hn => ⟨hn.1, hn.2.1⟩)
      ⟨1, hcenter.mono fun _ hn => by simp [hn.1, hn.2]⟩
    have hβ := (locallyAtMoving hN (tendsto_const_nhds (x := (0 : ℂ)))
      (((continuous_const.mul continuous_id).add continuous_const).continuousAt
        (x := (0 : ℂ)))).2
    simp only [mul_zero, zero_add] at hβ
    have eβ : β = 1 := tendsto_nhds_unique hβ
      (tendsto_const_nhds.congr' (hcenter.mono fun _ hn => hn.2.symm))
    subst β
    have eα : α = 1 := by
      by_contra hne
      apply rotation_impossible A v s H' (hscale A (some v) s H').1 hno hrot α hne
      simpa [add_comm] using hN
    simpa [eα] using hN
  exact ⟨fun K hK hKU => eventuallyOnFree (fixed_le_atTop u)
      fun v hv => (hfree v hv).1 K hK hKU,
    fun K hK hKU ε hε => eventuallyOnFree (fixed_le_atTop u)
      fun v hv => (hfree v hv).2 K hK hKU ε hε⟩

end LatNearestProof

open LatNearestProof RtIsometriesSpec in
theorem latNearest_conditional (hscale : rtDisplacementScale_type)
    (hno : rtNoIsolatedDisk_type) (hiso : rtPrefixIsometries_type)
    (hrot : RtRotationSpec.rtRotation_type) : LatNearestSpec.latNearest_type := by
  intro A u s H
  obtain ⟨hstep, hF⟩ := hscale A u s H
  have hG := translation_limit hscale hno hiso hrot A u s H
  exact ⟨hstep, denominator_tendsto A (fixed_le_atTop u) s H hF hG, hF, hG⟩

end YeChenII

theorem _root_.«YeChenII».«latNearest» : _root_.«YeChenII».«LatNearestSpec».«latNearest_type» :=
  @_root_.«YeChenII».«latNearest_conditional» (@_root_.«YeChenII».«rtDisplacementScale») (@_root_.«YeChenII».«rtNoIsolatedDisk») (@_root_.«YeChenII».«rtPrefixIsometries») (@_root_.«YeChenII».«rtRotation»)
