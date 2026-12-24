import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCoverage
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function Set Topology
open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open Specs.YeChenExp.CAnnulus (AnnulusChartOn)

namespace YeChenExp

open private annulusCoordinatesOnRectangle inward_of_coordinates from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCoverage
open private section_sides section_family section_image period_positive cylinderNesting cylinder_fill
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private rectangle_compact rectangle_convex from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private height_cells sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem rectangle_interior_mem {s t a b : ℝ} {z : ℂ}
    (hr : z.re ∈ Ioo s t) (hi : z.im ∈ Ioo a b) :
    z ∈ interior (returnRectangle s t a b) :=
  by
    have h₁ : Complex.re ⁻¹' Ioo s t ∈ 𝓝 z :=
      Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hr.1 hr.2)
    have h₂ : Complex.im ⁻¹' Ioo a b ∈ 𝓝 z :=
      Complex.continuous_im.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hi.1 hi.2)
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (inter_mem h₁ h₂)
      (fun _ hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩))

private theorem eq_of_circle_eq {H y v : ℝ} (he : (y : AddCircle H) = v)
    (hd : |y - v| < H) : y = v := by
  have hm : (↑(y - v) : AddCircle H) = 0 := by rw [AddCircle.coe_sub, he, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff ..).mp hm
  rw [zsmul_eq_mul] at hn
  have hH := (abs_nonneg _).trans_lt hd
  have hab : |(n : ℝ)| * H < H := calc
    |(n : ℝ)| * H = |(n : ℝ) * H| := by rw [abs_mul, abs_of_pos hH]
    _ < H := hn ▸ hd
  have hlt : |(n : ℝ)| < 1 := (mul_lt_mul_iff_left₀ hH).mp (by simpa using hab)
  have hzero : n = 0 := by
    have h₁ : (-1 : ℤ) < n := by exact_mod_cast (abs_lt.mp hlt).1
    have h₂ : n < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hlt).2
    omega
  simp [hzero] at hn
  exact sub_eq_zero.mp hn.symm

/-- Coordinate estimates on the forward chart give a chart representative
for each point over the smaller rectangle. -/
private theorem annulus_preimage {H α γ B x v d e : ℝ}
    {Φ : ℝ → AddCircle H → ℂ} {F : ℂ → ℂ}
    (he : 0 < e) (hed : 2 * e < d) (hH : d + 2 * e < H)
    (hl : α < x - d) (hr : x + d < γ)
    (hΦ : IsEmbedding (annulusCylinderMap Φ α γ))
    (hF : ∃ N, returnRectangle (x-d) (x+d) (v-d) (v+d) ⊆ N ∧
      Specs.YeChenExp.Base.UnivalentOn N F)
    (hcoord : ∀ z ∈ returnRectangle (x-d) (x+d) (v-d) (v+d), ∃ X Y : ℝ,
      X ∈ Ioo α γ ∧ |X - z.re| < e ∧ |Y - z.im| < e ∧
        Φ X (↑(B + Y)) = F z) :
    ∃ z ∈ returnRectangle (x-d) (x+d) (v-d) (v+d),
      |z.re - x| < e ∧ |z.im - v| < e ∧ F z = Φ x (↑(B + v)) := by
  let Q := returnRectangle (x-d) (x+d) (v-d) (v+d)
  let P := returnRectangle (x-e) (x+e) (v-e) (v+e)
  have hαP : ∀ z ∈ P, z.re ∈ Icc α γ := by
    intro z hz
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  let G := fun z : ℂ => Φ z.re (↑(B + z.im))
  have hGc : ContinuousOn G P := by
    let g : P → Icc α γ × AddCircle H :=
      fun z => (⟨z.val.re, hαP z.val z.property⟩, ↑(B + z.val.im))
    have hg : Continuous g := by
      apply Continuous.prodMk
      · exact (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _
      · exact (AddCircle.continuous_mk' H).comp
          (show Continuous (fun z : P => B + z.val.im) from
            continuous_const.add (Complex.continuous_im.comp continuous_subtype_val))
    rw [continuousOn_iff_continuous_domRestrict]
    exact hΦ.continuous.comp hg
  have hInject {z : ℂ} (hz : z ∈ Q) {w : ℂ} (hw : w ∈ P) (heq : F z = G w) :
      |z.re - w.re| < e ∧ |z.im - w.im| < e := by
    obtain ⟨X, Y, hX, hXe, hYe, hEq⟩ := hcoord z hz
    have hp := hΦ.injective
      (a₁ := (⟨X, Ioo_subset_Icc_self hX⟩, ↑(B + Y)))
      (a₂ := (⟨w.re, hαP w hw⟩, ↑(B + w.im))) (hEq.trans heq)
    have hx := congrArg (fun z : Icc α γ × AddCircle H => z.1.val) hp
    change X = w.re at hx
    have hy := congrArg Prod.snd hp
    change (↑(B + Y) : AddCircle H) = ↑(B + w.im) at hy
    simp only [AddCircle.coe_add] at hy
    have hYw : Y = w.im := eq_of_circle_eq (add_left_cancel hy) (by
      have hzy := abs_lt.mp hYe
      exact abs_lt.mpr ⟨by linarith [hz.2.1, hw.2.2, hzy.1],
        by linarith [hz.2.2, hw.2.1, hzy.2]⟩)
    rw [hx, abs_sub_comm] at hXe
    rw [hYw, abs_sub_comm] at hYe
    exact ⟨hXe, hYe⟩
  have hInt {z w : ℂ} (hz : z ∈ Q) (hw : w ∈ P) (heq : F z = G w) :
      z ∈ interior Q := by
    obtain ⟨h₁, h₂⟩ := hInject hz hw heq
    obtain ⟨h₁l, h₁r⟩ := abs_lt.mp h₁
    obtain ⟨h₂l, h₂r⟩ := abs_lt.mp h₂
    exact rectangle_interior_mem ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
  obtain ⟨N, hQN, hN⟩ := hF
  have hFc : ContinuousOn F Q :=
    fun z hz => ((hN.1.2 z (hQN hz)).continuousAt).continuousWithinAt
  have hFa : AnalyticOnNhd ℂ F Q := fun z hz =>
    (show DifferentiableOn ℂ F N from fun w hw => (hN.1.2 w hw).differentiableWithinAt).analyticAt
      (hN.1.1.mem_nhds (hQN hz))
  have hFO : IsOpen (F '' interior Q) := by
    rcases hFa.is_constant_or_isOpen (rectangle_convex ..).isPreconnected with h | h
    · obtain ⟨w, hw⟩ := h
      have h₁ : (⟨x-d,v⟩ : ℂ) ∈ Q := ⟨⟨le_rfl, by linarith⟩, by constructor <;> linarith⟩
      have h₂ : (⟨x+d,v⟩ : ℂ) ∈ Q := ⟨⟨by linarith, le_rfl⟩, by constructor <;> linarith⟩
      have hh := congrArg Complex.re (hN.2 (hQN h₁) (hQN h₂) ((hw _ h₁).trans (hw _ h₂).symm))
      change x-d = x+d at hh
      linarith
    · exact h _ interior_subset isOpen_interior
  have hFQ : IsClosed (F '' Q) := ((rectangle_compact ..).image_of_continuousOn hFc).isClosed
  have hsubset : G '' P ⊆ (F '' interior Q) ∪ (F '' Q)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases hwF : G w ∈ F '' Q
    · obtain ⟨z, hz, heq⟩ := hwF
      exact Or.inl ⟨z, hInt hz hw heq, heq⟩
    · exact Or.inr hwF
  let z₀ : ℂ := ⟨x, v⟩
  have hz₀ : z₀ ∈ Q := by exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨X, Y, _, hX, hY, hXY⟩ := hcoord z₀ hz₀
  have hw₀ : (⟨X,Y⟩ : ℂ) ∈ P := by
    change X ∈ Icc (x-e) (x+e) ∧ Y ∈ Icc (v-e) (v+e)
    have hx := abs_lt.mp hX
    have hy := abs_lt.mp hY
    change -e < X - x ∧ X - x < e at hx
    change -e < Y - v ∧ Y - v < e at hy
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hcover : G '' P ⊆ F '' interior Q := by
    rcases ((rectangle_convex ..).isPreconnected.image G hGc).subset_or_subset
      hFO hFQ.isOpen_compl
      (disjoint_left.mpr (fun _ hz hn => hn (image_mono interior_subset hz))) hsubset with h | h
    · exact h
    · exact (h (mem_image_of_mem G hw₀) ⟨z₀, hz₀, hXY.symm⟩).elim
  have hzP : z₀ ∈ P := by exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨z, hz, heq⟩ := hcover (mem_image_of_mem G hzP)
  obtain ⟨h₁, h₂⟩ := hInject (interior_subset hz) hzP heq
  exact ⟨z, interior_subset hz, h₁, h₂, heq⟩


open private time_dvd from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem annulusTime_add {p q u : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hu : returnGCD p q ∣ u) (j : ℤ) :
    ∃ k : ℕ, u + annulusTime p q j =
      annulusTime p q k + ((u + annulusTime p q j) / returnTime p q) * returnTime p q := by
  let T := returnTime p q
  let n := u + annulusTime p q j
  have hT : 0 < T := Nat.add_pos_left hp _
  have hg : returnGCD p q ∣ T := Nat.gcd_dvd_right ..
  have hn : returnGCD p q ∣ n := dvd_add hu (time_dvd hT j)
  have hmod := Nat.mod_add_div n T
  have hdiv : returnGCD p q ∣ n % T := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hg (n / T))).mpr
    rwa [Nat.mul_comm (n / T), hmod]
  obtain ⟨k, _, hk⟩ := (annulusTime_traversal hp hq).surjOn
    (show n % T < T ∧ returnGCD p q ∣ n % T from ⟨Nat.mod_lt _ hT, hdiv⟩)
  change annulusTime p q k = n % T at hk
  refine ⟨k, ?_⟩
  change n = annulusTime p q k + (n / T) * T
  rw [hk, Nat.mul_comm (n / T)]
  exact hmod.symm

private def AnnulusCoordinateControl {ι : Type} (l : Ultrafilter ι) (f : ℂ → ℂ)
    (chart : ι → ℂ → ℂ) (p q : ι → ℕ) (a b A G : ℝ)
    (Φ : (i : ι) → ℝ → AddCircle (returnHeight (p i) (q i) a b) → ℂ) : Prop :=
  ∀ s t : ℝ, A < s → s ≤ t → t < G → ∀ R > (0 : ℝ), ∀ e > (0 : ℝ),
    ∀ᶠ i in l.toFilter, IsEmbedding (annulusCylinderMap (Φ i) A G) ∧
      ∀ j : ℤ, ∀ z ∈ returnRectangle s t (-R) R, ∃ X Y : ℝ,
        X ∈ Ioo A G ∧ |X - z.re| < e ∧ |Y - z.im| < e ∧
          Φ i X (↑(annulusBaseHeight (p i) (q i) a b j + Y)) =
            annulusIterateChart f (chart i) (p i) (q i) j z

set_option maxHeartbeats 800000 in
private theorem annulus_section_motion
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b A G α γ : ℝ}
    {Φ : (i : ι) → ℝ → AddCircle (returnHeight (p i) (q i) a b) → ℂ}
    (hData : ReturnData l f I chart p q a b) (hWide : IsAnnulusInterval I A G)
    (hA : A ≤ α) (hG : γ ≤ G)
    (hcoord : AnnulusCoordinateControl l f chart p q a b A G Φ) :
    ∀ s t : ℝ, α < s → s ≤ t → t < γ →
      ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
        ∀ u : ℕ, (u : ℝ) ≤ C * returnTime (p i) (q i) →
          returnGCD (p i) (q i) ∣ u →
          ∀ x ∈ Icc s t, ∀ y : AddCircle (returnHeight (p i) (q i) a b),
            ∃ X ∈ Ioo α γ, ∃ Y : AddCircle (returnHeight (p i) (q i) a b),
              |X - x| < ε ∧ Φ i X Y = (f^[u]) (Φ i x y) := by
  intro s t hs hst ht C hC ε hε
  obtain ⟨hf, _, hIo, hIne, hIord, ha, hb, hpos, hcharts, hpconv, hqconv, _⟩ := hData
  let d := min ((s - α) / 4) ((γ - t) / 4)
  let e := min (d / 4) (ε / 4)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have hds : d ≤ (s - α) / 4 := min_le_left ..
  have hdt : d ≤ (γ - t) / 4 := min_le_right ..
  have hed : e ≤ d / 4 := min_le_left ..
  have heε : e ≤ ε / 4 := min_le_right ..
  have hsmall : α < s - 2*d := by linarith
  have hlarge : t + 2*d < γ := by linarith
  have hst' : s - 2*d ≤ t + 2*d := by linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (C + 1)
  let M := max a b
  let R := M + d + (L : ℝ) * |a-b| + e + 1
  have hM : 0 < M := ha.trans_le (le_max_left ..)
  have hR : 0 < R := by dsimp [R]; positivity
  let K := returnRectangle (s-2*d) (t+2*d) (-R) R
  have hKS : K ⊆ returnStrip I := fun _ hz =>
    hWide.2 ⟨hA.trans (hsmall.le.trans hz.1.1), hz.1.2.trans (hlarge.le.trans hG)⟩
  have hmaps : ∀ k : Fin (L + 1), ∀ᶠ i in l.toFilter, ∀ z ∈ K, ∃ w : ℂ,
      chart i w = (f^[((k : ℕ) * returnTime (p i) (q i))]) (chart i z) ∧
      ‖w - (z + (((k : ℕ) : ℝ) * (a-b) : ℝ) * (Complex.I : ℂ))‖ < e := by
    intro k
    obtain ⟨x₀, x₁, y₀, y₁, _, _, _, hdom, hc⟩ :=
      returnMultiple_converges l f I chart p q a b hIo hIord hcharts hpconv hqconv
        (k : ℕ) (rectangle_compact ..) hKS
    filter_upwards [hdom, Metric.tendstoUniformlyOn_iff.mp hc e he] with i hi hci
    intro z hz
    exact ⟨_, (returnMap_spec (hi hz)).2, by
      simpa only [dist_eq_norm, norm_sub_rev, Complex.ofReal_mul] using hci z hz⟩
  have hHeight := returnHeight_tendsto l p q a b ha hb
    (returnSliceCount_tendsto l f I chart p q a b hIo hIne hIord ha hb hpos hcharts hpconv hqconv)
  have hHeight' : ∀ᶠ i in l.toFilter, d + 2*e < returnHeight (p i) (q i) a b :=
    (tendsto_atTop.1 hHeight (d + 2*e + 1)).mono (fun _ h => by linarith)
  have hUniv := returnIterates_univalent l f I chart p q a b hf hIo hIord hcharts hpconv hqconv
    1 zero_lt_one (s-2*d) (t+2*d) (-R) R hKS
  filter_upwards [hpos, Filter.eventually_all.mpr hmaps, hHeight', hUniv,
    hcoord _ _ (hA.trans_lt hsmall) hst' (hlarge.trans_le hG) R hR e he]
    with i hip hmap hH huni hcc
  intro u hu hg x hx y
  obtain ⟨N, hKN, hN⟩ := huni
  obtain ⟨_, hcells⟩ := height_cells hip.1 hip.2 ha hb
  obtain ⟨j, v, hv, rfl⟩ := hcells y
  have hv₀ := hv.1
  have hvM := hv.2.le.trans (sliceHeight_bounds (p i) (q i) a b j).2
  have hQK : returnRectangle (x-d) (x+d) (v-d) (v+d) ⊆ K := by
    intro z hz
    dsimp [K, R]
    have hterm : 0 ≤ (L : ℝ) * |a - b| := by positivity
    exact ⟨⟨by linarith [hz.1.1, hx.1], by linarith [hz.1.2, hx.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  let n := annulusTime (p i) (q i) j
  let T := returnTime (p i) (q i)
  have hT : 0 < T := Nat.add_pos_left hip.1 _
  have hn : n < T := annulusTime_lt hT j
  have hnR : (n : ℝ) < (T : ℝ) := by exact_mod_cast hn
  have hnR' : (n : ℝ) ≤ 1 * (T : ℝ) := by simpa using hnR.le
  obtain ⟨z, hz, hzx, hzv, hEq⟩ := annulus_preimage he (by linarith) hH
    (by linarith [hx.1]) (by linarith [hx.2]) hcc.1
    ⟨N, hQK.trans hKN, hN n hnR'⟩
    (fun w hw => hcc.2 j w (hQK hw))
  let k₀ := (u + n) / T
  have hk₀ : k₀ ≤ L := by
    by_contra! hbad
    have hm := Nat.div_mul_le_self (u + n) T
    have hmR : (k₀ : ℝ) * (T : ℝ) ≤ (u : ℝ) + n := by exact_mod_cast hm
    have hbadR : (L : ℝ) < k₀ := by exact_mod_cast hbad
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    nlinarith [mul_lt_mul_of_pos_right (hL.trans hbadR) hTR]
  obtain ⟨k, hk⟩ := annulusTime_add hip.1 hip.2 hg j
  obtain ⟨w, hw, hzW⟩ := hmap ⟨k₀, by omega⟩ z (hQK hz)
  change chart i w = (f^[k₀ * T]) (chart i z) at hw
  change ‖w - (z + (((k₀ : ℝ) * (a-b) : ℝ) : ℂ) * Complex.I)‖ < e at hzW
  have hwr := (Complex.abs_re_le_norm _).trans_lt hzW
  have hwi := (Complex.abs_im_le_norm _).trans_lt hzW
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    sub_zero, mul_one, add_zero] at hwr hwi
  have hwK : w ∈ K := by
    have hx₁ := abs_lt.mp hzx
    have hy₁ := abs_lt.mp hzv
    have hx₂ := abs_lt.mp hwr
    have hy₂ := abs_lt.mp hwi
    have hkb : (k₀ : ℝ) * |a-b| ≤ (L : ℝ) * |a-b| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk₀) (abs_nonneg _)
    have hkb' : |(k₀ : ℝ) * (a-b)| ≤ (L : ℝ) * |a-b| := by
      rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hl := neg_abs_le ((k₀ : ℝ)*(a-b))
    have hh := le_abs_self ((k₀ : ℝ)*(a-b))
    exact ⟨⟨by linarith [hx.1, hx₁.1, hx₂.1], by linarith [hx.2, hx₁.2, hx₂.2]⟩,
      ⟨by dsimp [R]; linarith [hy₁.1, hy₂.1],
       by dsimp [R]; linarith [hy₁.2, hy₂.2]⟩⟩
  obtain ⟨X, Y, _, hX, _, hXY⟩ := hcc.2 k w hwK
  have hclose : |X - x| < 3*e := by
    rw [abs_lt] at hX hwr hzx ⊢
    exact ⟨by linarith [hX.1, hwr.1, hzx.1], by linarith [hX.2, hwr.2, hzx.2]⟩
  refine ⟨X, ⟨by linarith [(abs_lt.mp hclose).1, hx.1],
      by linarith [(abs_lt.mp hclose).2, hx.2]⟩,
      (↑(annulusBaseHeight (p i) (q i) a b k + Y)), hclose.trans_le (by linarith), ?_⟩
  rw [hXY]
  change (f^[annulusTime (p i) (q i) k]) (chart i w) =
    (f^[u]) (Φ i x (↑(annulusBaseHeight (p i) (q i) a b j + v)))
  change (f^[n]) (chart i z) = _ at hEq
  rw [hw, ← iterate_add_apply, ← hEq, ← iterate_add_apply, hk]


open Specs.YeChenExp.JordanSides (RegularJordanLoop ParameterCircle IsJordanSides)

private theorem jordan_inside_mono {c c' : RegularJordanLoop} {D E D' E' : Set ℂ}
    (h : IsJordanSides c D E) (h' : IsJordanSides c' D' E') (hsub : c'.trace ⊆ D) :
    closure D' ⊆ D := by
  have hEc : closure E = Dᶜ := by
    rw [closure_eq_self_union_frontier, h.frontier_outside]
    ext z
    have hu : z ∈ D ∪ E ↔ z ∉ c.trace := by rw [h.union_eq]; rfl
    change (z ∈ D ∨ z ∈ E) ↔ _ at hu
    have hd : z ∈ D → z ∉ E := fun hz he => disjoint_left.mp h.disjoint hz he
    change (z ∈ E ∨ z ∈ c.trace) ↔ z ∉ D
    tauto
  have hcover : closure E ⊆ D' ∪ E' := by
    rw [hEc, h'.union_eq]
    exact compl_subset_compl.mpr hsub
  have hout : closure E ⊆ E' := by
    rcases h.connected_outside.isPreconnected.closure.subset_or_subset
      h'.open_inside h'.open_outside h'.disjoint hcover with hi | he
    · exact (h.unbounded_outside (h'.bounded_inside.subset (subset_closure.trans hi))).elim
    · exact he
  have hD' : closure D' = D' ∪ c'.trace := by
    rw [closure_eq_self_union_frontier, h'.frontier_inside]
  rw [hD']
  refine union_subset ?_ hsub
  intro z hz
  by_contra hn
  have he : z ∈ closure E := by rw [hEc]; exact hn
  exact disjoint_left.mp h'.disjoint hz (hout he)

private theorem annulusNesting_of_geometry {H A G α γ σ : ℝ}
    {Φ : ℝ → AddCircle H → ℂ} {F : ℂ → ℂ}
    (hH : 0 < H) (hf : Differentiable ℂ F)
    (hAG : A ≤ G) (hSub : Icc α γ ⊆ Ioo A G) (hσ : σ = 1 ∨ σ = -1)
    (hOrder : ∀ ⦃x y : ℝ⦄, x ∈ Ioo A G → y ∈ Ioo A G →
      0 < σ * (y-x) → closure (annulusInnerDisk Φ y) ⊆ annulusInnerDisk Φ x)
    (hEmb : IsEmbedding (annulusCylinderMap (fun x y => F (Φ x y)) A G))
    (hOpen : IsOpenMap (fun z : Ioo A G × AddCircle H => F (Φ z.1.val z.2)))
    (hReg : ∀ x ∈ Icc A G, ∃ c : RegularJordanLoop,
      ∀ t : ℝ, c.curve (t : ParameterCircle) = F (Φ x (↑(H*t))))
    (hOrig : ∀ x ∈ Icc A G, ∃ c : RegularJordanLoop,
      ∀ t : ℝ, c.curve (t : ParameterCircle) = Φ x (↑(H*t))) :
    AnnulusNestingOn Φ F α γ σ := by
  let _ : Fact (0 < H) := ⟨hH⟩
  let Ψ := fun x y => F (Φ x y)
  let D := annulusInnerDisk Φ
  let D' := annulusInnerDisk Ψ
  obtain ⟨c, E, hc, hk, hside⟩ := section_family (Φ := Ψ) hH hAG hReg
  have hImage (x : ℝ) (hx : x ∈ Ioo A G) :
      BijOn F (closure (D x)) (closure (D' x)) ∧ F '' D x = D' x := by
    obtain ⟨c₀, hc₀⟩ := hOrig x (Ioo_subset_Icc_self hx)
    exact section_image hH hf hc₀ (hc x hx)
  have hOrder' {x y : ℝ} (hx : x ∈ Ioo A G) (hy : y ∈ Ioo A G)
      (hxy : 0 < σ * (y-x)) : closure (D' y) ⊆ D' x := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (hImage y hy).1.surjOn hz
    rw [← (hImage x hx).2]
    exact ⟨w, hOrder hx hy hxy hw, rfl⟩
  let inc : Icc α γ × AddCircle H → Icc A G × AddCircle H :=
    fun z => (⟨z.1.val, Ioo_subset_Icc_self (hSub z.1.property)⟩, z.2)
  have hinc : IsEmbedding inc := by
    have hval : IsEmbedding (fun x : Icc α γ => (⟨x.val,
        Ioo_subset_Icc_self (hSub x.property)⟩ : Icc A G)) :=
      (IsEmbedding.of_comp_iff (g := ((↑) : Icc A G → ℝ))
        IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal
    exact hval.prodMap IsEmbedding.id
  refine ⟨hEmb.comp hinc, fun x hx => hReg x (Ioo_subset_Icc_self (hSub hx)),
    fun x hx => hImage x (hSub hx), ?_⟩
  intro s hs t ht hst
  have hST : Icc s t ⊆ Ioo A G := fun _ hz => hSub ⟨hs.1.trans hz.1, hz.2.trans ht.2⟩
  exact ⟨⟨hσ, fun x hx y hy => hOrder (hST hx) (hST hy)⟩,
    ⟨hσ, fun x hx y hy => hOrder' (hST hx) (hST hy)⟩,
    cylinder_fill hEmb.continuous hOpen hk hside σ hσ
      (fun _ _ hx hy => hOrder' hx hy) (hSub hs) (hSub ht) hst⟩

set_option maxHeartbeats 850000 in
theorem annulus : Specs.YeChenExp.CAnnulus.annulus_type := by
  intro ι l f I chart p q a b α₀ γ₀ hData hInterval
  have hIo := hData.2.2.1
  have hIord := hData.2.2.2.2.1
  have ha := hData.2.2.2.2.2.1
  have hb := hData.2.2.2.2.2.2.1
  have hpos := hData.2.2.2.2.2.2.2.1
  obtain ⟨A, A', _, hAn, hAI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hIo.mem_nhds (hInterval.2 ⟨le_rfl, hInterval.1⟩))
  obtain ⟨G', G, _, hGn, hGI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hIo.mem_nhds (hInterval.2 ⟨hInterval.1, le_rfl⟩))
  have hA : α₀ ∈ Ioo A A' := by rw [← interior_Icc]; exact mem_interior_iff_mem_nhds.mpr hAn
  have hG : γ₀ ∈ Ioo G' G := by rw [← interior_Icc]; exact mem_interior_iff_mem_nhds.mpr hGn
  have hWide : IsAnnulusInterval I A G :=
    ⟨hA.1.le.trans (hInterval.1.trans hG.2.le),
      hIord.out (hAI ⟨le_rfl, hA.1.le.trans hA.2.le⟩)
        (hGI ⟨hG.1.le.trans hG.2.le, le_rfl⟩)⟩
  have hSub : Icc α₀ γ₀ ⊆ Ioo A G := fun _ hz => ⟨hA.1.trans_le hz.1, hz.2.trans_lt hG.2⟩
  have hBase : α₀ ∈ Ioo A G := hSub ⟨le_rfl, hInterval.1⟩
  obtain ⟨U, V, hGeo⟩ := annulusCoordinatesOnRectangle hData hWide
  let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let D := fun i => annulusInnerDisk (Φ i)
  let Rule := fun i σ => ∀ ⦃x y : ℝ⦄, x ∈ Ioo A G → y ∈ Ioo A G →
    0 < σ * (y-x) → closure (D i y) ⊆ D i x
  have hzero (i : ι) (C : ℝ) (hC : 0 < C) :
      ((0 : ℕ) : ℝ) ≤ C * returnTime (p i) (q i) := by
    simpa only [Nat.cast_zero] using mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) (returnTime (p i) (q i)))
  have hTest (C : ℝ) (hC : 0 < C) :=
    hGeo α₀ hBase C hC α₀ α₀ hBase.1 le_rfl hBase.2 1 zero_lt_one 1 zero_lt_one
  have hor : ∀ᶠ i in l.toFilter, Rule i 1 ∨ Rule i (-1) := by
    filter_upwards [hpos, hTest 1 zero_lt_one] with i hp hi
    have hH := period_positive hp.1 hp.2 ha hb
    let _ : Fact (0 < returnHeight (p i) (q i) a b) := ⟨hH⟩
    obtain ⟨he, ho, hc, _⟩ := hi 0 (hzero i 1 zero_lt_one)
    simp only [iterate_zero, id_eq] at he ho hc
    obtain ⟨_, _, _, ht, hs⟩ := section_family (Φ := Φ i) hH hWide.1 hc
    rcases cylinderNesting he ho ht hs with h | h
    · exact Or.inl (fun _ _ hx hy hxy => h hx hy (by linarith))
    · exact Or.inr (fun _ _ hx hy hxy => h hy hx (by linarith))
  obtain ⟨σ, hσ, hRule⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ i in l.toFilter, Rule i σ := by
    rcases l.eventually_or.mp hor with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  have hCoord : AnnulusCoordinateControl l f chart p q a b A G Φ := by
    intro s t hs hst ht R hR e he
    filter_upwards [hGeo α₀ hBase 1 zero_lt_one s t hs hst ht R hR e he] with i hi
    obtain ⟨hEmb, _, _, hcoords, _⟩ := hi 0 (hzero i 1 zero_lt_one)
    simpa only [iterate_zero, id_eq, Φ] using And.intro hEmb hcoords
  have hMotion {α γ : ℝ} (hα : A ≤ α) (hγ : γ ≤ G) :=
    annulus_section_motion hData hWide hα hγ hCoord
  refine ⟨U, V, σ, hσ, ?_, ?_, ?_, ?_⟩
  · intro C hC
    filter_upwards [hpos, hTest C hC, hRule] with i hp hi ho
    intro u hu
    obtain ⟨he, hopen, hr, _⟩ := hi u hu
    obtain ⟨_, _, hOrig, _⟩ := hi 0 (hzero i C hC)
    simp only [iterate_zero, id_eq] at hOrig
    exact annulusNesting_of_geometry (period_positive hp.1 hp.2 ha hb)
      (hData.1.iterate u) hWide.1 hSub hσ ho he hopen hr hOrig
  · intro α γ hαγ x hx C hC s t hs hst ht R hR ε hε
    have hα : α ∈ Ioo A G := hSub (hαγ ⟨le_rfl, hx.1.le.trans hx.2.le⟩)
    have hγ : γ ∈ Ioo A G := hSub (hαγ ⟨hx.1.le.trans hx.2.le, le_rfl⟩)
    let e := min ε (min (s - α) (γ - t))
    have he : 0 < e := lt_min hε (lt_min (by linarith) (by linarith))
    have heε : e ≤ ε := min_le_left ..
    have hes : e ≤ s-α := (min_le_right ..).trans (min_le_left ..)
    have het : e ≤ γ-t := (min_le_right ..).trans (min_le_right ..)
    filter_upwards [hpos, hRule, hGeo x ⟨hα.1.trans hx.1, hx.2.trans hγ.2⟩ C hC s t
      (hα.1.trans hs) hst (ht.trans hγ.2) R hR e he] with i hp ho hi
    intro u hu j
    obtain ⟨_, _, hReg, hcoords, hgraphs⟩ := hi u hu
    obtain ⟨_, _, hOrig, _⟩ := hi 0 (hzero i C hC)
    simp only [iterate_zero, id_eq] at hOrig
    let Ψ := fun X y => (f^[u]) (Φ i X y)
    have hH := period_positive hp.1 hp.2 ha hb
    have hImage (X : ℝ) (hX : X ∈ Ioo A G) :
        BijOn (f^[u]) (closure (D i X)) (closure (annulusInnerDisk Ψ X)) ∧
          (f^[u]) '' D i X = annulusInnerDisk Ψ X := by
      obtain ⟨c, hc⟩ := hOrig X (Ioo_subset_Icc_self hX)
      obtain ⟨c', hc'⟩ := hReg X (Ioo_subset_Icc_self hX)
      exact section_image hH (hData.1.iterate u) hc hc'
    have wide (X : ℝ) (hX : X ∈ Icc α γ) : X ∈ Ioo A G := hSub (hαγ hX)
    have hΨ : IsAnnulusInwardSign α γ (annulusInnerDisk Ψ) σ := by
      refine ⟨hσ, ?_⟩
      intro X hX Y hY hXY z hz
      obtain ⟨w, hw, rfl⟩ := (hImage Y (wide Y hY)).1.surjOn hz
      rw [← (hImage X (wide X hX)).2]
      exact ⟨w, ho (wide X hX) (wide Y hY) hXY hw, rfl⟩
    have co (z : ℂ) (hz : z ∈ returnRectangle s t (-R) R) :
        ∃ X Y : ℝ, X ∈ Ioo α γ ∧ |X-z.re| < ε ∧ |Y-z.im| < ε ∧
          Ψ X (↑(annulusBaseHeight (p i) (q i) a b j + Y)) =
            (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j z) := by
      obtain ⟨X,Y,_,hX,hY,heq⟩ := hcoords j z hz
      exact ⟨X,Y,⟨by linarith [hz.1.1,(abs_lt.mp hX).1],
        by linarith [hz.1.2,(abs_lt.mp hX).2]⟩, hX.trans_le heε, hY.trans_le heε, heq⟩
    obtain ⟨g, hgc, hg, ⟨n, lo, hi', br, hc, hbr⟩, hgEq⟩ := hgraphs j
    refine ⟨co, ⟨g, hgc, fun y hy => ⟨(hg y hy).1.trans_le heε, (hg y hy).2⟩,
      ⟨n, lo, hi', br, hc, fun k => ⟨(hbr k).1, (hbr k).2.1,
        fun y hy => ⟨((hbr k).2.2 y hy).1, ((hbr k).2.2 y hy).2.trans_le heε⟩⟩⟩, hgEq⟩, ?_⟩
    intro z hz hm
    obtain ⟨X,Y,hX,hXe,_,heq⟩ := co z hz
    have hIn : 0 < σ * (X-x) := by
      rcases hσ with rfl | rfl <;> simp only [one_mul, neg_mul] at hm ⊢
      · linarith [(abs_lt.mp hXe).1]
      · linarith [(abs_lt.mp hXe).2]
    change (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j z) ∈ (f^[u]) '' D i x
    rw [(hImage x (wide x (Ioo_subset_Icc_self hx))).2, ← heq]
    exact inward_of_coordinates hH (hReg X (Ioo_subset_Icc_self (wide X (Ioo_subset_Icc_self hX))))
      hΨ (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hX) hIn
  · intro α γ hαγ s t hs hst ht
    have hα : α ∈ Ioo A G := hSub (hαγ ⟨le_rfl, hs.le.trans (hst.trans ht.le)⟩)
    have hγ : γ ∈ Ioo A G := hSub (hαγ ⟨hs.le.trans (hst.trans ht.le), le_rfl⟩)
    exact hMotion hα.1.le hγ.2.le s t hs hst ht
  · intro x hx x' hx' hxx' C hC
    let ε := σ * (x'-x) / 2
    have hε : 0 < ε := half_pos hxx'
    filter_upwards [hpos, hRule, hTest C hC,
      hMotion le_rfl le_rfl x' x' (hSub hx').1 le_rfl (hSub hx').2 C hC ε hε]
        with i hp ho hi hm
    intro u hu hgu
    obtain ⟨_, _, hReg, _⟩ := hi u hu
    obtain ⟨_, _, hOrig, _⟩ := hi 0 (hzero i C hC)
    simp only [iterate_zero, id_eq] at hOrig
    have hH := period_positive hp.1 hp.2 ha hb
    let Ψ := fun X y => (f^[u]) (Φ i X y)
    obtain ⟨c, hc⟩ := hOrig x (Ioo_subset_Icc_self (hSub hx))
    obtain ⟨c₀, hc₀⟩ := hOrig x' (Ioo_subset_Icc_self (hSub hx'))
    obtain ⟨c', hc'⟩ := hReg x' (Ioo_subset_Icc_self (hSub hx'))
    obtain ⟨_, E, hE⟩ := section_sides hH hc
    obtain ⟨ht', E', hE'⟩ := section_sides (Φ := Ψ) hH hc'
    have hImage := (section_image hH (hData.1.iterate u) hc₀ hc').1.mapsTo
    have htrace : c'.trace ⊆ D i x := by
      rw [ht']
      rintro _ ⟨y, rfl⟩
      obtain ⟨X,hX,Y,hXX',heq⟩ := hm u hu hgu x' ⟨le_rfl, le_rfl⟩ y
      have hIn : 0 < σ * (X-x) := by
        rcases hσ with h | h
        · rw [h, one_mul] at hxx' ⊢
          have hh : ε = (x'-x)/2 := by simp [ε, h]
          linarith [(abs_lt.mp hXX').1]
        · rw [h, neg_mul, one_mul] at hxx' ⊢
          have hh : ε = -(x'-x)/2 := by simp [ε, h]
          linarith [(abs_lt.mp hXX').2]
      obtain ⟨cX,hcX⟩ := hOrig X (Ioo_subset_Icc_self hX)
      obtain ⟨htX,_,hside⟩ := section_sides hH hcX
      change Φ i X Y = Ψ x' y at heq
      rw [← heq]
      exact ho (hSub hx) hX hIn
        (frontier_subset_closure (hside.frontier_inside.symm ▸ (htX ▸ mem_range_self Y)))
    rintro _ ⟨z,hz,rfl⟩
    exact jordan_inside_mono hE hE' htrace (hImage hz)

end YeChenExp
