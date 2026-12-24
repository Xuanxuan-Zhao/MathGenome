import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Orientation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Chart
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Winding

open Set Filter Metric unitInterval
open scoped Topology
open D12Complex.Mobius
open private exp_logLift integer_eq_of_period_eq from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Winding

noncomputable section

namespace YeChenII

def orientationCoordinate : OrientationSpec.orientationCoordinate_type :=
  OrientationSpec.orientationCoordinate

def PositiveLocalWinding : OrientationSpec.PositiveLocalWinding_type :=
  OrientationSpec.PositiveLocalWinding

def OrientationPreserving : OrientationSpec.OrientationPreserving_type :=
  OrientationSpec.OrientationPreserving

namespace OrientationProof

open WindingSpec hiding Loop windingNumber

private theorem continuous_mobius (M : Coefficients) (hM : Regular M) :
    Continuous (mobiusMap M) :=
  continuous_iff_continuousAt.mpr fun p => (mobiusMap_holomorphic M hM).2 p trivial |>.1

private theorem finite_eq (p : S) (hp : p ≠ sphereInfty) :
    sphereFinite (finiteChart p) = p :=
  D12Complex.finiteChart.left_inv hp

private theorem finite_continuousOn : ContinuousOn finiteChart ({sphereInfty}ᶜ : Set S) :=
  D12Complex.continuousOn_finiteCoordinate

private theorem norm_circle (r : ℝ) (hr : 0 ≤ r) (t : I) :
    ‖circleParam 0 r t‖ = r := by
  simp [circleParam, norm_circleMap_zero, abs_of_nonneg hr]

private theorem winding_close (γ δ : Loop ℂ) (a : ℂ) (hγ : Avoids γ a)
    (h : ∀ t : I, ‖δ.val t - γ.val t‖ < ‖γ.val t - a‖) :
    ∃ hδ : Avoids δ a, windingNumber γ a hγ = windingNumber δ a hδ := by
  let H : C(I × I, ℂ) :=
    ⟨fun p => γ.val p.2 + (p.1.val : ℂ) * (δ.val p.2 - γ.val p.2), by fun_prop⟩
  have hn (p : I × I) : H p ≠ a := by
    intro he
    have he' : γ.val p.2 - a = -((p.1.val : ℂ) * (δ.val p.2 - γ.val p.2)) := by
      change γ.val p.2 + (p.1.val : ℂ) * (δ.val p.2 - γ.val p.2) = a at he
      linear_combination he
    have hb := h p.2
    rw [he', norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg p.1.property.1] at hb
    exact (not_lt_of_ge (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2)) hb
  have hzero (t : I) : H (0, t) = γ.val t := by simp [H]
  have hone (t : I) : H (1, t) = δ.val t := by simp [H]
  have hδ : Avoids δ a := fun t => hone t ▸ hn (1, t)
  exact ⟨hδ, windingNumber_homotopy γ δ a hγ hδ H hzero hone
    (fun s => by simp [H, γ.property, δ.property]) hn⟩

private theorem exists_closedBall_mapsTo {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {f : X → Y} {x : X} {U : Set Y}
    (hf : ContinuousAt f x) (hU : U ∈ 𝓝 (f x)) :
    ∃ r > 0, MapsTo f (closedBall x r) U := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hf.preimage_mem_nhds hU)
  exact ⟨r / 2, by positivity, fun _ hz => hsub
    (closedBall_subset_ball (by linarith) hz)⟩

private theorem rotation_at (x : S) :
    ∃ M : Coefficients, Regular M ∧ mobiusMap M (sphereFinite 0) = x ∧
      ∀ p q : S, sphericalDist (mobiusMap M p) (mobiusMap M q) = sphericalDist p q := by
  obtain ⟨c, hc⟩ := localPhysicalRotations.1 x
  let u : UnitPhase := ⟨1, norm_one⟩
  obtain ⟨⟨M, hM, he⟩, _, hdist⟩ := (localPhysicalRotations.2 c u).2.2.2 x hc
  exact ⟨M, hM, he ▸ (localPhysicalRotations.2 c u).2.2.1 x hc, he ▸ hdist⟩

private theorem winding_disk_has_zero (F : ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (hF : ContinuousOn F (closedBall 0 r))
    (hclose : ∀ z : ℂ, ‖z‖ = r → ‖F z - z‖ < r) :
    ∃ z ∈ closedBall (0 : ℂ) r, F z = 0 := by
  let γ := circleImageLoop univ id continuousOn_id 0 r (fun _ => mem_univ _)
  let δ := circleImageLoop _ F hF 0 r (circleParam_mem_closedBall 0 hr.le)
  have hγ : Avoids γ 0 := fun t => norm_pos_iff.mp (by
    change 0 < ‖circleParam 0 r t‖
    rwa [norm_circle r hr.le])
  obtain ⟨hδ, he⟩ := winding_close γ δ 0 hγ (fun t => by
    change ‖F (circleParam 0 r t) - circleParam 0 r t‖ < ‖circleParam 0 r t - 0‖
    simpa [norm_circle r hr.le] using hclose _ (norm_circle r hr.le t))
  by_contra! hn
  have hw := windingNumber_disk 0 r hr.le F hF 0 hn
  exact one_ne_zero ((windingNumber_positiveCircle 0 r hr hγ).symm.trans (he.trans hw))

private def chartSphere (f : S → S) (M N : Coefficients) (z : ℂ) : S :=
  mobiusMap N (f (mobiusMap M (sphereFinite z)))

private theorem chartSphere_continuous {f : S → S} (hf : Continuous f)
    {M N : Coefficients} (hM : Regular M) (hN : Regular N) :
    Continuous (chartSphere f M N) :=
  (continuous_mobius N hN).comp
    (hf.comp ((continuous_mobius M hM).comp D12Complex.continuous_sphereFinite))

private theorem coord_continuousOn {f : S → S} (hf : Continuous f)
    {M N : Coefficients} (hM : Regular M) (hN : Regular N) {K : Set ℂ}
    (hK : ∀ z ∈ K, chartSphere f M N z ≠ sphereInfty) :
    ContinuousOn (orientationCoordinate f M N) K :=
  finite_continuousOn.comp (chartSphere_continuous hf hM hN).continuousOn hK

private theorem coord_injOn {f : S → S} (hf : Function.Injective f)
    {M N : Coefficients} (hM : Regular M) (hN : Regular N) {K : Set ℂ}
    (hK : ∀ z ∈ K, chartSphere f M N z ≠ sphereInfty) :
    InjOn (orientationCoordinate f M N) K := by
  intro z hz w hw he
  have hs : chartSphere f M N z = chartSphere f M N w := by
    rw [← finite_eq _ (hK z hz), ← finite_eq _ (hK w hw)]
    exact congrArg sphereFinite he
  exact OnePoint.coe_injective
    ((mobiusMap_bijective M hM).1 (hf ((mobiusMap_bijective N hN).1 hs)))

private theorem coord_disk {f : S → S} (hf : Continuous f)
    {M N : Coefficients} (hM : Regular M) (hN : Regular N)
    (h0 : chartSphere f M N 0 ≠ sphereInfty) :
    ∃ R > 0, ∀ z ∈ closedBall (0 : ℂ) R, chartSphere f M N z ≠ sphereInfty :=
  exists_closedBall_mapsTo (chartSphere_continuous hf hM hN).continuousAt
    (isOpen_compl_singleton.mem_nhds h0)

private theorem image_circle_avoids {F : ℂ → ℂ} {R r : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hi : InjOn F (closedBall 0 R))
    (hc : ContinuousOn F (closedBall 0 r)) :
    Avoids (circleImageLoop _ F hc 0 r (circleParam_mem_closedBall 0 hr.le)) (F 0) := by
  intro t h
  have he := hi (closedBall_subset_closedBall hR (circleParam_mem_closedBall 0 hr.le t))
    (mem_closedBall_self (hr.le.trans hR)) h
  have := norm_circle r hr.le t
  rw [he, norm_zero] at this
  linarith

private theorem winding_radius {F : ℂ → ℂ} {R r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrR : r ≤ R) (hsR : s ≤ R)
    (hc : ContinuousOn F (closedBall 0 R)) (hi : InjOn F (closedBall 0 R)) :
    let Cr := hc.mono (closedBall_subset_closedBall hrR)
    let Cs := hc.mono (closedBall_subset_closedBall hsR)
    windingNumber (circleImageLoop _ F Cr 0 r (circleParam_mem_closedBall 0 hr.le))
      (F 0) (image_circle_avoids hr hrR hi Cr) =
    windingNumber (circleImageLoop _ F Cs 0 s (circleParam_mem_closedBall 0 hs.le))
      (F 0) (image_circle_avoids hs hsR hi Cs) := by
  intro Cr Cs
  let u : I → ℝ := fun a => (1 - a.val) * r + a.val * s
  have hu (a : I) : 0 < u a ∧ u a ≤ R := by
    have ha := a.property
    constructor
    · by_cases h : a.val = 0
      · simpa [u, h] using hr
      · have : 0 < a.val := lt_of_le_of_ne ha.1 (Ne.symm h)
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2) hr.le)
          (mul_pos this hs)
    · calc
        u a ≤ (1 - a.val) * R + a.val * R :=
          add_le_add (mul_le_mul_of_nonneg_left hrR (sub_nonneg.mpr ha.2))
            (mul_le_mul_of_nonneg_left hsR ha.1)
        _ = R := by ring
  let P : I × I → ℂ := fun p => circleParam 0 (u p.1) p.2
  have hP : Continuous P := by unfold P u circleParam circleMap; fun_prop
  have hmem (p : I × I) : P p ∈ closedBall (0 : ℂ) R :=
    closedBall_subset_closedBall (hu p.1).2
      (circleParam_mem_closedBall 0 (hu p.1).1.le p.2)
  let H : C(I × I, ℂ) := ⟨F ∘ P, hc.comp_continuous hP hmem⟩
  apply windingNumber_homotopy _ _ _ _ _ H
  · intro t
    simp [H, P, u, circleImageLoop]
  · intro t
    simp [H, P, u, circleImageLoop]
  · intro a
    exact congrArg F (circleParam_closed 0 (u a))
  · intro p hp
    have he := hi (hmem p) (mem_closedBall_self (hr.le.trans hrR)) hp
    have hn := norm_circle (u p.1) (hu p.1).1.le p.2
    change ‖P p‖ = _ at hn
    rw [he, norm_zero] at hn
    exact (ne_of_lt (hu p.1).1) hn

private theorem positive_of_one_radius {f : S ≃ₜ S} {M N : Coefficients}
    (hM : Regular M) (hN : Regular N) {R : ℝ} (hR : 0 < R)
    (hdom : ∀ z ∈ closedBall (0 : ℂ) R, chartSphere f M N z ≠ sphereInfty)
    (hindex : ∃ (hc : ContinuousOn (orientationCoordinate f M N) (closedBall 0 R))
      (ha : Avoids (circleImageLoop _ _ hc 0 R (circleParam_mem_closedBall 0 hR.le))
        (orientationCoordinate f M N 0)), windingNumber _ _ ha = 1) :
    PositiveLocalWinding f M N := by
  obtain ⟨hc, ha, hw⟩ := hindex
  refine ⟨R, hR, hdom, fun r hr hrR => ?_⟩
  have hi := coord_injOn f.injective hM hN hdom
  exact ⟨hc.mono (closedBall_subset_closedBall hrR), image_circle_avoids hr hrR hi _,
    (winding_radius hr hR hrR le_rfl hc hi).trans hw⟩

private def subLoop (γ : Loop ℂ) (a : ℂ) : Loop ℂ :=
  ⟨⟨fun t => γ.val t - a, γ.val.continuous.sub continuous_const⟩,
    congrArg (fun z => z - a) γ.property⟩

private theorem winding_subLoop (γ : Loop ℂ) (a : ℂ) (ha : Avoids γ a) :
    windingNumber (subLoop γ a) 0 (fun t => sub_ne_zero.mpr (ha t)) =
      windingNumber γ a ha := by
  let L := WindingSpec.logLift γ a ha
  have hL := exp_logLift γ a ha
  apply integer_eq_of_period_eq
  calc
    _ = L 1 - L 0 := (windingNumber_lift (subLoop γ a) 0 _ L (fun t => by
      simpa [subLoop] using hL t)).symm
    _ = _ := windingNumber_lift γ a ha L hL

private def scalarPath (a : ℂ) (t : I) : ℂ := Complex.exp ((t.val : ℂ) * Complex.log a)

private theorem winding_mul_const (γ : Loop ℂ) (hγ : Avoids γ 0) {a : ℂ} (ha : a ≠ 0)
    (δ : Loop ℂ) (hδ : ∀ t, δ.val t = a * γ.val t) (hδ0 : Avoids δ 0) :
    windingNumber γ 0 hγ = windingNumber δ 0 hδ0 := by
  let H : C(I × I, ℂ) := ⟨fun p => scalarPath a p.1 * γ.val p.2,
    by unfold scalarPath; fun_prop⟩
  apply windingNumber_homotopy _ _ _ _ _ H
  · intro t
    simp [H, scalarPath]
  · intro t
    simp [H, scalarPath, Complex.exp_log ha, hδ]
  · intro s
    exact congrArg (scalarPath a s * ·) γ.property
  · intro p
    exact mul_ne_zero (Complex.exp_ne_zero _) (hγ p.2)

private theorem derivative_error {F : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {x : ℂ}
    (hF : HasFDerivAt F L x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 x, ‖F z - F x - L (z - x)‖ ≤ ε * ‖z - x‖ :=
  hF.isLittleO.bound hε

private theorem mobius_coordinate_derivative (M : Coefficients) (hM : Regular M)
    (w : ℂ) (hw : mobiusMap M (sphereFinite w) ≠ sphereInfty) :
    ∃ a ≠ 0, HasDerivAt (fun z => finiteChart (mobiusMap M (sphereFinite z))) a w := by
  have hn : M 1 0 * w + M 1 1 ≠ 0 := by
    intro he
    apply hw
    change spherePair _ _ = _
    simp [spherePair, he]
  let A := M 0 0
  let B := M 0 1
  let C := M 1 0
  let D := M 1 1
  have h₁ := ((hasDerivAt_id w).const_mul A).add_const B
  have h₂ := ((hasDerivAt_id w).const_mul C).add_const D
  have h := h₁.div h₂ hn
  have he : A * 1 * (C * w + D) - (A * w + B) * (C * 1) = M.det := by
    rw [Matrix.det_fin_two]
    dsimp [A, B, C, D]
    ring
  simp only [id_eq] at h
  rw [he] at h
  refine ⟨_, div_ne_zero hM (pow_ne_zero _ hn), h.congr_of_eventuallyEq ?_⟩
  filter_upwards [h₂.continuousAt.eventually_ne hn] with z hz
  rw [mobiusMap_finite M z hz]
  exact D12Complex.finiteCoordinate_sphereFinite _

private theorem complex_derivative_error {F : ℂ → ℂ} {a x : ℂ}
    (hF : HasDerivAt F a x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 x, ‖F z - F x - a * (z - x)‖ ≤ ε * ‖z - x‖ := by
  simpa [mul_comm] using derivative_error (hF.hasFDerivAt.restrictScalars ℝ) hε

private theorem circle_source_homotopy {F : ℂ → ℂ} {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hc : ContinuousOn F (closedBall 0 R)) (hi : InjOn F (closedBall 0 R))
    (P : C(I × I, ℂ))
    (hP : ∀ p, P p ∈ closedBall (0 : ℂ) R) (hn : ∀ p, P p ≠ 0)
    (h₀ : ∀ t, P (0, t) = circleParam 0 r t)
    (hend : ∀ s, P (s, 1) = P (s, 0)) (δ : Loop ℂ)
    (h₁ : ∀ t, F (P (1, t)) = δ.val t) (hδ : Avoids δ (F 0)) :
    let h := hc.mono (closedBall_subset_closedBall hrR)
    windingNumber (circleImageLoop _ F h 0 r (circleParam_mem_closedBall 0 hr.le))
      (F 0) (image_circle_avoids hr hrR hi h) = windingNumber δ (F 0) hδ := by
  intro h
  let H : C(I × I, ℂ) := ⟨F ∘ P, hc.comp_continuous P.continuous hP⟩
  apply windingNumber_homotopy _ _ _ _ _ H
  · intro t
    exact congrArg F (h₀ t)
  · exact h₁
  · intro s
    exact congrArg F (hend s)
  · intro p hp
    exact hn p (hi (hP p) (mem_closedBall_self (hr.le.trans hrR)) hp)

private theorem change_source {F G T : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hc : ContinuousOn F (closedBall 0 R)) (hi : InjOn F (closedBall 0 R))
    (hw : ∀ s, ∀ hs : 0 < s, ∀ hsR : s ≤ R,
      windingNumber
        (circleImageLoop _ F (hc.mono (closedBall_subset_closedBall hsR))
          0 s (circleParam_mem_closedBall 0 hs.le))
        (F 0) (image_circle_avoids hs hsR hi _) = 1)
    {a : ℂ} (ha : a ≠ 0) (hT : HasDerivAt T a 0) (hT0 : T 0 = 0)
    {V : Set ℂ} (hV : V ∈ 𝓝 0) (hTcV : ContinuousOn T V)
    (heq : G =ᶠ[𝓝 0] F ∘ T) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ (hr : 0 < r) (hG : ContinuousOn G (closedBall 0 r))
      (hγ : Avoids (circleImageLoop _ G hG 0 r (circleParam_mem_closedBall 0 hr.le)) (G 0)),
      windingNumber _ _ hγ = 1 := by
  have ha' := norm_pos_iff.mpr ha
  have hsmall := complex_derivative_error hT (half_pos ha')
  let B := max 1 (Real.exp |(Complex.log a).re| + 2 * ‖a‖)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨d, hd, hlocal⟩ := exists_closedBall_mapsTo (continuousAt_id (x := (0 : ℂ)))
    (show {z | (G z = (F ∘ T) z ∧ ‖T z - a * z‖ ≤ (‖a‖ / 2) * ‖z‖) ∧ z ∈ V} ∈ 𝓝 0 by
      filter_upwards [heq, hsmall, hV] with z hz hb hv
      exact ⟨⟨hz, by simpa [hT0] using hb⟩, hv⟩)
  have hbound : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < min d (R / B) := by
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (min d (R / B)), Iio_mem_nhds (lt_min hd (div_pos hR hB)), fun r hr => ⟨hr.2, hr.1⟩⟩
  filter_upwards [hbound] with r hr
  have hr0 := hr.1
  have hrd := hr.2.trans_le (min_le_left _ _)
  have hrB : B * r < R := by
    rw [mul_comm, ← lt_div_iff₀ hB]
    exact hr.2.trans_le (min_le_right _ _)
  have hrR : r ≤ R := le_of_lt ((le_mul_of_one_le_left hr0.le (le_max_left _ _)).trans_lt hrB)
  have hmem (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      G z = F (T z) ∧ ‖T z - a * z‖ ≤ (‖a‖ / 2) * ‖z‖ :=
    (hlocal (closedBall_subset_closedBall hrd.le hz)).1
  have hTb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      T z ∈ closedBall (0 : ℂ) R := by
    have hz' : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
    have hh : ‖T z‖ ≤ ‖a * z‖ + (‖a‖ / 2) * ‖z‖ :=
      (norm_le_insert (a * z) (T z)).trans
        (add_le_add_right (by simpa only [norm_sub_rev] using (hmem z hz).2) _)
    rw [norm_mul] at hh
    have hba : ‖a‖ + ‖a‖ / 2 ≤ B := by
      have := le_max_right 1 (Real.exp |(Complex.log a).re| + 2 * ‖a‖)
      linarith [Real.exp_pos |(Complex.log a).re|]
    have hle := (mul_le_mul_of_nonneg_right hba (norm_nonneg z)).trans
      (mul_le_mul_of_nonneg_left hz' hB.le)
    simp only [mem_closedBall, dist_zero_right]
    nlinarith only [hh, hle, hrB]
  have hTc : ContinuousOn T (closedBall 0 r) :=
    hTcV.mono (fun z hz => (hlocal (closedBall_subset_closedBall hrd.le hz)).2)
  have hGc : ContinuousOn G (closedBall 0 r) :=
    (hc.comp hTc hTb).congr (fun z hz => (hmem z hz).1)
  have hg0 : G 0 = F 0 := (hmem 0 (mem_closedBall_self hr0.le)).1.trans (congrArg F hT0)
  let γ := circleImageLoop _ G hGc 0 r (circleParam_mem_closedBall 0 hr0.le)
  have hcirc (t : I) := circleParam_mem_closedBall 0 hr0.le t
  have herror (t : I) : ‖T (circleParam 0 r t) - a * circleParam 0 r t‖ <
      ‖a * circleParam 0 r t‖ := by
    have he := (hmem _ (hcirc t)).2
    rw [norm_mul, norm_circle r hr0.le] at *
    exact he.trans_lt (by nlinarith only [mul_pos ha' hr0])
  have hγ : Avoids γ (F 0) := by
    intro t hh
    have he := hi (hTb _ (hcirc t)) (mem_closedBall_self hR.le)
      (show F (T (circleParam 0 r t)) = F 0 from ((hmem _ (hcirc t)).1.symm.trans hh))
    have ht := herror t
    simp [he] at ht
  let A : C(I × I, ℂ) := ⟨fun p => scalarPath a p.1 * circleParam 0 r p.2,
    by unfold scalarPath circleParam circleMap; fun_prop⟩
  have hA (p : I × I) : A p ∈ closedBall (0 : ℂ) R := by
    have hb : ‖scalarPath a p.1‖ ≤ B := by
      rw [scalarPath, Complex.norm_exp, Complex.re_ofReal_mul]
      calc
        _ ≤ Real.exp |(Complex.log a).re| := Real.exp_le_exp.mpr (by
          exact (mul_le_mul_of_nonneg_left (le_abs_self _) p.1.property.1).trans
            (mul_le_of_le_one_left (abs_nonneg _) p.1.property.2))
        _ ≤ B := (le_add_of_nonneg_right (mul_nonneg (by norm_num) (norm_nonneg _))).trans
          (le_max_right _ _)
    simp only [mem_closedBall, dist_zero_right]
    change ‖scalarPath a p.1 * circleParam 0 r p.2‖ ≤ R
    rw [norm_mul, norm_circle r hr0.le]
    exact (mul_le_mul_of_nonneg_right hb hr0.le).trans hrB.le
  have hAn (p : I × I) : A p ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (norm_pos_iff.mp (by rw [norm_circle r hr0.le]; exact hr0))
  let β : Loop ℂ := ⟨⟨fun t => F (A (1,t)), hc.comp_continuous
      (A.continuous.comp (continuous_const.prodMk continuous_id)) (fun t => hA (1,t))⟩,
    by simp only [ContinuousMap.coe_mk, A, circleParam_closed]⟩
  have hβ : Avoids β (F 0) :=
    fun t ht => hAn (1,t) (hi (hA (1,t)) (mem_closedBall_self hR.le) ht)
  have hfirst := circle_source_homotopy hr0 hrR hc hi A hA hAn
    (fun t => by simp [A, scalarPath])
    (fun s => congrArg (scalarPath a s * ·) (circleParam_closed 0 r))
    β (fun _ => rfl) hβ
  let P : C(I × I, ℂ) :=
    ⟨fun p => a * circleParam 0 r p.2 + (p.1.val : ℂ) *
       (T (circleParam 0 r p.2) - a * circleParam 0 r p.2),
      by
        have ht := hTc.comp_continuous (continuous_circleParam 0 r) hcirc
        have htc := ht.comp (continuous_snd (X := I))
        have hcc := (continuous_circleParam 0 r).comp (continuous_snd (X := I))
        exact (continuous_const.mul hcc).add (by
          apply Continuous.mul _ (htc.sub (continuous_const.mul hcc))
          fun_prop)⟩
  have hA1 (t : I) : A (1,t) = a * circleParam 0 r t := by
    simp [A, scalarPath, Complex.exp_log ha]
  have hPb (p : I × I) : P p ∈ closedBall (0 : ℂ) R := by
    have hb := hA (1,p.2)
    rw [hA1] at hb
    have he : P p = (1 - p.1.val) • (a * circleParam 0 r p.2) +
        p.1.val • T (circleParam 0 r p.2) := by
      simp only [P, ContinuousMap.coe_mk, Complex.real_smul]
      push_cast
      ring
    rw [he]
    exact (convex_closedBall _ _) hb (hTb _ (hcirc _))
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)
  have hPn (p : I × I) : P p ≠ 0 := by
    intro hh
    have he : a * circleParam 0 r p.2 =
        -((p.1.val : ℂ) * (T (circleParam 0 r p.2) - a * circleParam 0 r p.2)) := by
      change a * circleParam 0 r p.2 + (p.1.val : ℂ) *
        (T (circleParam 0 r p.2) - a * circleParam 0 r p.2) = 0 at hh
      linear_combination hh
    have ht := herror p.2
    have h := congrArg norm he
    rw [norm_neg, norm_mul (p.1.val : ℂ), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg p.1.property.1] at h
    rw [h] at ht
    exact (not_lt_of_ge (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2)) ht
  let H : C(I × I, ℂ) := ⟨F ∘ P, hc.comp_continuous P.continuous hPb⟩
  have hsecond := windingNumber_homotopy β γ (F 0) hβ hγ H
    (fun t => by simp [H, P, β, hA1])
    (fun t => by simpa [H, P, γ, circleImageLoop] using (hmem _ (hcirc t)).1.symm)
    (fun s => by simp only [H, P, ContinuousMap.coe_mk, Function.comp_apply, circleParam_closed])
    (fun p hp => hPn p (hi (hPb p) (mem_closedBall_self hR.le) hp))
  refine ⟨hr0, hGc, ?_⟩
  rw [hg0]
  exact ⟨hγ, hsecond.symm.trans (hfirst.symm.trans (hw r hr0 hrR))⟩

private theorem change_source_chart (f : S ≃ₜ S) {M N P : Coefficients}
    (hM : Regular M) (hN : Regular N) (hP : Regular P)
    (hx : mobiusMap M (sphereFinite 0) = mobiusMap P (sphereFinite 0))
    (hp : PositiveLocalWinding f M N) : PositiveLocalWinding f P N := by
  obtain ⟨R, hR, hdom, hw⟩ := hp
  let Tmat := inverseCoefficients M * P
  have hTm := regular_mul _ _ (regular_inverseCoefficients M hM) hP
  have hTapp (z : ℂ) : mobiusMap Tmat (sphereFinite z) =
      mobiusMap (inverseCoefficients M) (mobiusMap P (sphereFinite z)) :=
    congrFun (mobiusMap_mul _ _ (regular_inverseCoefficients M hM) hP) _
  have hT0 : mobiusMap Tmat (sphereFinite 0) = sphereFinite 0 := by
    rw [hTapp, ← hx]
    exact (mobiusMap_inverse M hM).1 _
  let T := fun z => finiteChart (mobiusMap Tmat (sphereFinite z))
  have hTz : T 0 = 0 := by
    change finiteChart (mobiusMap Tmat (sphereFinite 0)) = 0
    rw [hT0]
    exact D12Complex.finiteCoordinate_sphereFinite 0
  let V := {z : ℂ | mobiusMap Tmat (sphereFinite z) ≠ sphereInfty}
  have hV : V ∈ 𝓝 (0 : ℂ) :=
    ((continuous_mobius Tmat hTm).comp D12Complex.continuous_sphereFinite).continuousAt
      |>.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by
        change mobiusMap Tmat (sphereFinite 0) ≠ sphereInfty
        rw [hT0]
        exact OnePoint.coe_ne_infty 0))
  have hTcont : ContinuousOn T V :=
    finite_continuousOn.comp
      ((continuous_mobius Tmat hTm).comp D12Complex.continuous_sphereFinite).continuousOn
      (fun _ hz => hz)
  have heq : orientationCoordinate f P N =ᶠ[𝓝 0] orientationCoordinate f M N ∘ T := by
    filter_upwards [hV] with z hz
    have he := finite_eq _ hz
    change finiteChart (mobiusMap N (f (mobiusMap P (sphereFinite z)))) =
      finiteChart (mobiusMap N (f (mobiusMap M (sphereFinite (T z)))))
    rw [show sphereFinite (T z) = _ from he, hTapp, (mobiusMap_inverse M hM).2]
  obtain ⟨a, ha, hT⟩ := mobius_coordinate_derivative Tmat hTm 0
    (by rw [hT0]; exact OnePoint.coe_ne_infty 0)
  have h0P : chartSphere f P N 0 ≠ sphereInfty := by
    simpa only [chartSphere, ← hx] using hdom 0 (mem_closedBall_self hR.le)
  obtain ⟨S₀, hS₀, hdomP⟩ := coord_disk f.continuous hP hN h0P
  have ehw := change_source hR (coord_continuousOn f.continuous hM hN hdom)
    (coord_injOn f.injective hM hN hdom) (fun s hs hsR => by
      obtain ⟨_, _, h⟩ := hw s hs hsR
      exact h) ha hT hTz hV hTcont heq
  have ehsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < S₀ :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hS₀)
  obtain ⟨r, ⟨hr, hc, hγ, hγw⟩, hrS⟩ := (ehw.and ehsmall).exists
  exact positive_of_one_radius hP hN hr (fun z hz => hdomP z (closedBall_subset_closedBall hrS.le hz))
    ⟨hc, hγ, hγw⟩

private theorem change_target_chart (f : S ≃ₜ S) {M N Q : Coefficients}
    (hM : Regular M) (hN : Regular N) (hQ : Regular Q)
    (hq : chartSphere f M Q 0 ≠ sphereInfty)
    (hp : PositiveLocalWinding f M N) : PositiveLocalWinding f M Q := by
  obtain ⟨R, hR, hdom, hw⟩ := hp
  let F := orientationCoordinate f M N
  let G := orientationCoordinate f M Q
  let B := Q * inverseCoefficients N
  have hB := regular_mul _ _ hQ (regular_inverseCoefficients N hN)
  have htrans (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
      mobiusMap B (sphereFinite (F z)) = chartSphere f M Q z := by
    rw [show sphereFinite (F z) = chartSphere f M N z from finite_eq _ (hdom z hz),
      mobiusMap_mul _ _ hQ (regular_inverseCoefficients N hN)]
    change mobiusMap Q (mobiusMap (inverseCoefficients N)
      (mobiusMap N (f (mobiusMap M (sphereFinite z))))) = _
    rw [(mobiusMap_inverse N hN).1]
    rfl
  let U := fun w => finiteChart (mobiusMap B (sphereFinite w))
  obtain ⟨a, ha, hU⟩ := mobius_coordinate_derivative B hB (F 0)
    (by rwa [htrans 0 (mem_closedBall_self hR.le)])
  have hF := coord_continuousOn f.continuous hM hN hdom
  have hF0 := (hF 0 (mem_closedBall_self hR.le)).continuousAt
    (closedBall_mem_nhds _ hR)
  have eF := hF0.preimage_mem_nhds (complex_derivative_error hU (half_pos (norm_pos_iff.mpr ha)))
  obtain ⟨r, hr, hsmall⟩ := exists_closedBall_mapsTo continuousAt_id
    (inter_mem eF (closedBall_mem_nhds (0 : ℂ) hR))
  have hrR : r ≤ R := by
    have hz : (r : ℂ) ∈ closedBall (0 : ℂ) r := by simp [mem_closedBall, dist_zero_right, abs_of_pos hr]
    have hh := (hsmall hz).2
    simpa [mem_closedBall, dist_zero_right, abs_of_pos hr] using hh
  obtain ⟨s, hs, hdomQ⟩ := coord_disk f.continuous hM hQ hq
  let u := min r s
  have hu : 0 < u := lt_min hr hs
  have huR : u ≤ R := (min_le_left _ _).trans hrR
  have hdomQ' (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) u) : chartSphere f M Q z ≠ sphereInfty :=
    hdomQ z (closedBall_subset_closedBall (min_le_right _ _) hz)
  have hconG := coord_continuousOn f.continuous hM hQ hdomQ'
  obtain ⟨hconF, haF, hwF⟩ := hw u hu huR
  let γ := circleImageLoop _ F hconF 0 u (circleParam_mem_closedBall 0 hu.le)
  let δ := circleImageLoop _ G hconG 0 u (circleParam_mem_closedBall 0 hu.le)
  let γ₀ := subLoop γ (F 0)
  let δ₀ := subLoop δ (G 0)
  have haγ₀ : Avoids γ₀ 0 := fun t => sub_ne_zero.mpr (haF t)
  let β : Loop ℂ := ⟨⟨fun t => a * γ₀.val t, continuous_const.mul γ₀.val.continuous⟩,
    congrArg (a * ·) γ₀.property⟩
  have haβ : Avoids β 0 := fun t => mul_ne_zero ha (haγ₀ t)
  have hFGeq (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : G z = U (F z) :=
    (congrArg finiteChart (htrans z hz)).symm
  obtain ⟨haδ₀, hwind⟩ := winding_close β δ₀ 0 haβ (fun t => by
    let z := circleParam 0 u t
    have hz := circleParam_mem_closedBall 0 hu.le t
    have hbound := (hsmall (closedBall_subset_closedBall (show u ≤ r from min_le_left _ _) hz)).1
    change ‖U (F z) - U (F 0) - a * (F z - F 0)‖ ≤ (‖a‖ / 2) * ‖F z - F 0‖ at hbound
    change ‖G z - G 0 - a * (F z - F 0)‖ < ‖a * (F z - F 0) - 0‖
    rw [hFGeq z (closedBall_subset_closedBall huR hz), hFGeq 0 (mem_closedBall_self hR.le),
      sub_zero, norm_mul]
    exact hbound.trans_lt (by
      have hz' := norm_pos_iff.mpr (sub_ne_zero.mpr (haF t))
      change 0 < ‖F z - F 0‖ at hz'
      nlinarith only [mul_pos (norm_pos_iff.mpr ha) hz']))
  have haδ : Avoids δ (G 0) := fun t h => haδ₀ t (sub_eq_zero.mpr h)
  refine positive_of_one_radius hM hQ hu hdomQ' ⟨hconG, haδ, ?_⟩
  exact (winding_subLoop δ (G 0) haδ).symm.trans
    (hwind.symm.trans ((winding_mul_const γ₀ haγ₀ ha β (fun _ => rfl) haβ).symm.trans
      ((winding_subLoop γ (F 0) haF).trans hwF)))

private theorem positive_det_complex_parts (L : ℂ →L[ℝ] ℂ)
    (hL : 0 < LinearMap.det L.toLinearMap) :
    ∃ a b : ℂ, ‖b‖ < ‖a‖ ∧ ∀ z : ℂ, L z = a * z + b * star z := by
  let u := L 1
  let v := L Complex.I
  let a := (u - Complex.I * v) / 2
  let b := (u + Complex.I * v) / 2
  have hdet : LinearMap.det L.toLinearMap = u.re * v.im - v.re * u.im := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, u, v]
  have hab : ‖a‖ ^ 2 - ‖b‖ ^ 2 = u.re * v.im - v.re * u.im := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [a, b, Complex.normSq_apply, div_eq_mul_inv, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    ring
  refine ⟨a, b, ?_, fun z => ?_⟩
  · rw [hdet, ← hab] at hL
    exact lt_of_not_ge (fun hn => (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) hn 2))
      (sub_pos.mp hL))
  · have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp [Complex.real_smul]
    have hLz : L z = z.re • u + z.im • v := by
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul]
    rw [hLz]
    apply Complex.ext <;>
      simp [a, b, Complex.real_smul, div_eq_mul_inv, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] <;> ring

private theorem positive_winding_of_derivative (f : S ≃ₜ S) {M N : Coefficients}
    (hM : Regular M) (hN : Regular N) (h0 : chartSphere f M N 0 ≠ sphereInfty)
    {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt (orientationCoordinate f M N) L 0)
    (hdet : 0 < LinearMap.det L.toLinearMap) : PositiveLocalWinding f M N := by
  obtain ⟨a, b, hab, hparts⟩ := positive_det_complex_parts L hdet
  have ha : a ≠ 0 := norm_pos_iff.mp ((norm_nonneg b).trans_lt hab)
  let F := orientationCoordinate f M N
  let η := (‖a‖ - ‖b‖) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hab)
  have herr := derivative_error hL hη
  obtain ⟨R, hR, hdom⟩ := coord_disk f.continuous hM hN h0
  obtain ⟨r, hr, hsmall⟩ := exists_closedBall_mapsTo continuousAt_id
    (inter_mem herr (closedBall_mem_nhds (0 : ℂ) hR))
  have hdom' (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : chartSphere f M N z ≠ sphereInfty :=
    hdom z (hsmall hz).2
  have hF := coord_continuousOn f.continuous hM hN hdom'
  let γ := circleImageLoop univ id continuousOn_id 0 r (fun _ => mem_univ _)
  let δ := circleImageLoop _ F hF 0 r (circleParam_mem_closedBall 0 hr.le)
  have hγ : Avoids γ 0 := fun t => norm_pos_iff.mp (by
    change 0 < ‖circleParam 0 r t‖
    rwa [norm_circle r hr.le])
  let β : Loop ℂ := ⟨⟨fun t => a * γ.val t, continuous_const.mul γ.val.continuous⟩,
    congrArg (a * ·) γ.property⟩
  have hβ : Avoids β 0 := fun t => mul_ne_zero ha (hγ t)
  obtain ⟨hδ₀, hw⟩ := winding_close β (subLoop δ (F 0)) 0 hβ (fun t => by
    let z := circleParam 0 r t
    have hz := circleParam_mem_closedBall 0 hr.le t
    have he := (hsmall hz).1
    change ‖F z - F 0 - L (z - 0)‖ ≤ η * ‖z - 0‖ at he
    simp only [sub_zero] at he
    change ‖F z - F 0 - a * z‖ < ‖a * z - 0‖
    rw [sub_zero, norm_mul]
    calc
      ‖F z - F 0 - a * z‖ = ‖(F z - F 0 - L z) + b * star z‖ := by
        rw [hparts]
        congr 1
        ring
      _ ≤ ‖F z - F 0 - L z‖ + ‖b * star z‖ := norm_add_le _ _
      _ ≤ η * ‖z‖ + ‖b‖ * ‖z‖ := by
        rw [norm_mul, norm_star]
        exact add_le_add_left he _
      _ < ‖a‖ * ‖z‖ := by
        have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (hγ t)
        rw [← add_mul]
        exact mul_lt_mul_of_pos_right (show η + ‖b‖ < ‖a‖ by dsimp [η]; linarith) hzpos)
  have hδ : Avoids δ (F 0) := fun t ht => hδ₀ t (sub_eq_zero.mpr ht)
  refine positive_of_one_radius hM hN hr hdom' ⟨hF, hδ, ?_⟩
  exact (winding_subLoop δ (F 0) hδ).symm.trans
    (hw.symm.trans ((winding_mul_const γ hγ ha β (fun _ => rfl) hβ).symm.trans
      (windingNumber_positiveCircle 0 r hr hγ)))

end OrientationProof

open OrientationProof

theorem orientationPreserving_of_positiveJacobian :
    OrientationSpec.orientationPreserving_of_positiveJacobian_type := by
  intro f hf x
  obtain ⟨M, N, L, hM, hN, hx, hfin, hL, hdet⟩ := hf x
  have h0 : chartSphere f M N 0 ≠ sphereInfty := by
    simpa only [chartSphere, hx] using hfin
  exact ⟨M, N, hM, hN, hx, positive_winding_of_derivative f hM hN h0 hL hdet⟩

theorem positiveLocalWinding_chartIndependent :
    OrientationSpec.positiveLocalWinding_chartIndependent_type := by
  intro f M N P Q hM hN hP hQ hx hn hq
  constructor
  · intro h
    exact change_target_chart f hP hN hQ hq (change_source_chart f hM hN hP hx h)
  · intro h
    exact change_target_chart f hM hQ hN hn (change_source_chart f hP hQ hM hx.symm h)

open WindingSpec hiding Loop windingNumber

theorem orientationPreserving_of_uniformLimit :
    OrientationSpec.orientationPreserving_of_uniformLimit_type := by
  intro ι l _ f g hpositive hlim x
  obtain ⟨M, hM, hx, _⟩ := rotation_at x
  obtain ⟨P, hP, hPx, _⟩ := rotation_at (g x)
  let N := inverseCoefficients P
  have hN : Regular N := regular_inverseCoefficients P hP
  have h0 : chartSphere g M N 0 ≠ sphereInfty := by
    change mobiusMap N (g (mobiusMap M (sphereFinite 0))) ≠ sphereInfty
    rw [hx, ← hPx]
    exact fun he => OnePoint.coe_ne_infty 0 (((mobiusMap_inverse P hP).1 _).symm.trans he)
  obtain ⟨r, hr, hdom⟩ := coord_disk g.continuous hM hN h0
  refine ⟨M, N, hM, hN, hx, positive_of_one_radius hM hN hr hdom ?_⟩
  let F := orientationCoordinate g M N
  have hF := coord_continuousOn g.continuous hM hN hdom
  let γ := circleImageLoop _ F hF 0 r (circleParam_mem_closedBall 0 hr.le)
  have hγ : Avoids γ (F 0) :=
    image_circle_avoids hr le_rfl (coord_injOn g.injective hM hN hdom) hF
  let γ₀ := subLoop γ (F 0)
  have hγ₀ : Avoids γ₀ 0 := fun t => sub_ne_zero.mpr (hγ t)
  obtain ⟨ε, hε, hwind⟩ := windingNumber_uniform γ₀ 0 hγ₀
  obtain ⟨m, ht, hm, _⟩ := sphericalMetric
  let : MetricSpace S := m.replaceTopology ht.symm
  have hmetric (p q : S) : dist p q = sphericalDist p q := hm p q
  let U := chartSphere g M N
  have hU : Continuous U := chartSphere_continuous g.continuous hM hN
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_closedBall (x := (0 : ℂ)) (r := r)).exists_isMinOn
    ⟨0, mem_closedBall_self hr.le⟩ (hU.dist continuous_const).continuousOn
  let D := dist (U z₀) sphereInfty
  have hD : 0 < D := dist_pos.mpr (hdom z₀ hz₀)
  let K : Set S := {p | D / 2 ≤ dist p sphereInfty}
  have hK : K ⊆ {sphereInfty}ᶜ := by
    intro p hp he
    have he : p = sphereInfty := he
    subst p
    have hd : D / 2 ≤ 0 := by simpa [K] using hp
    linarith
  have hKclosed : IsClosed K := isClosed_le continuous_const (continuous_id.dist continuous_const)
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hKclosed.isCompact.uniformContinuousOn_of_continuous (finite_continuousOn.mono hK))
    (ε / 2) (half_pos hε)
  obtain ⟨d, hd, hδ⟩ := Metric.uniformContinuous_iff.mp
    (isCompact_univ.uniformContinuousOn_of_continuous (continuous_mobius N hN).continuousOn
      |> uniformContinuousOn_univ.mp) (min η (D / 2)) (lt_min hη (half_pos hD))
  obtain ⟨i, hi, hdist⟩ := (hpositive.and (hlim d hd)).exists
  let V := chartSphere (f i) M N
  have hVU (z : ℂ) : dist (V z) (U z) < min η (D / 2) := by
    apply hδ
    rw [hmetric]
    exact hdist _
  have hUK (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : U z ∈ K :=
    (half_le_self hD.le).trans (hmin hz)
  have hVK (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : V z ∈ K := by
    have ha := hmin hz
    have hb := (hVU z).trans_le (min_le_right _ _)
    have hc := dist_triangle (U z) (V z) sphereInfty
    rw [dist_comm (U z) (V z)] at hc
    change D / 2 ≤ dist (V z) sphereInfty
    change D ≤ dist (U z) sphereInfty at ha
    linarith
  have hVi (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : V z ≠ sphereInfty := hK (hVK z hz)
  let G := orientationCoordinate (f i) M N
  have hG := coord_continuousOn (f i).continuous hM hN hVi
  have hGpos : PositiveLocalWinding (f i) M N := by
    obtain ⟨A, B, hA, hB, hAx, s, hs, hdomAB, hw⟩ := hi x
    have hAB0 := hdomAB 0 (mem_closedBall_self hs.le)
    exact (positiveLocalWinding_chartIndependent (f i) A B M N hA hB hM hN
      (hAx.trans hx.symm) hAB0 (hVi 0 (mem_closedBall_self hr.le))).mp ⟨s, hs, hdomAB, hw⟩
  have hGi := coord_injOn (f i).injective hM hN hVi
  let δ := circleImageLoop _ G hG 0 r (circleParam_mem_closedBall 0 hr.le)
  have haδ : Avoids δ (G 0) := image_circle_avoids hr le_rfl hGi hG
  have hwδ : windingNumber δ (G 0) haδ = 1 := by
    obtain ⟨s, hs, _, hw⟩ := hGpos
    let u := min r s
    have hu : 0 < u := lt_min hr hs
    have hur : u ≤ r := min_le_left _ _
    obtain ⟨_, _, hw'⟩ := hw u hu (min_le_right _ _)
    exact (winding_radius hu hr hur le_rfl hG hGi).symm.trans hw'
  have hFG (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : dist (G z) (F z) < ε / 2 :=
    hmod _ (hVK z hz) _ (hUK z hz) ((hVU z).trans_le (min_le_left _ _))
  obtain ⟨_, hwind'⟩ := hwind (subLoop δ (G 0)) (fun t => by
    let z := circleParam 0 r t
    have hz := circleParam_mem_closedBall 0 hr.le t
    have h₁ := hFG z hz
    have h₂ := hFG 0 (mem_closedBall_self hr.le)
    rw [dist_eq_norm, norm_sub_rev (G z)] at h₁
    rw [dist_eq_norm] at h₂
    change dist (F z - F 0) (G z - G 0) < ε
    rw [dist_eq_norm, show F z - F 0 - (G z - G 0) = (F z - G z) + (G 0 - F 0) by ring]
    exact (norm_add_le _ _).trans_lt (by linarith))
  exact ⟨hF, hγ, (winding_subLoop γ (F 0) hγ).symm.trans
    (hwind'.trans ((winding_subLoop δ (G 0) haδ).trans hwδ))⟩

theorem surjective_of_sphericalDist_lt : OrientationSpec.surjective_of_sphericalDist_lt_type := by
  obtain ⟨m, ht, hm, _⟩ := sphericalMetric
  let : MetricSpace S := m.replaceTopology ht.symm
  let p : S := sphereFinite 0
  let D := dist p sphereInfty
  have hD : 0 < D := dist_pos.mpr (OnePoint.coe_ne_infty 0)
  let K : Set S := closedBall p (D / 2)
  have hK : K ⊆ {sphereInfty}ᶜ := by
    intro q hq hq'
    have hq' : q = sphereInfty := hq'
    subst q
    have : D ≤ D / 2 := by simpa [K, D, dist_comm] using hq
    linarith
  have hcont : ContinuousOn finiteChart K := finite_continuousOn.mono hK
  have hcmp : IsCompact K := isClosed_closedBall.isCompact
  obtain ⟨r, hr, hsmall⟩ := exists_closedBall_mapsTo
    (D12Complex.continuous_sphereFinite.continuousAt (x := (0 : ℂ)))
    (Metric.ball_mem_nhds p (show 0 < D / 4 by positivity))
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hcmp.uniformContinuousOn_of_continuous hcont) r hr
  refine ⟨min δ (D / 4), lt_min hδ (by positivity), fun f hf hclose x => ?_⟩
  obtain ⟨M, hM, hx, hdist⟩ := rotation_at x
  let N := inverseCoefficients M
  have hN : Regular N := regular_inverseCoefficients M hM
  let H : ℂ → S := fun z => mobiusMap N (f (mobiusMap M (sphereFinite z)))
  have hH : Continuous H := (continuous_mobius N hN).comp
    (hf.comp ((continuous_mobius M hM).comp D12Complex.continuous_sphereFinite))
  have hdist' (z : ℂ) : dist (H z) (sphereFinite z) < min δ (D / 4) := by
    have he : mobiusMap M (H z) = f (mobiusMap M (sphereFinite z)) :=
      (mobiusMap_inverse M hM).2 _
    change @dist S m.toDist (H z) (sphereFinite z) < _
    rw [hm]
    change sphericalDist (H z) (sphereFinite z) < _
    rw [← hdist, he]
    exact hclose _
  have hzK (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : sphereFinite z ∈ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) (hsmall hz)
  have hHK (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : H z ∈ K := by
    have hz' := hsmall hz
    have hh := (hdist' z).trans_le (min_le_right _ _)
    exact (dist_triangle (H z) (sphereFinite z) p).trans (by
      change dist (sphereFinite z) p < D / 4 at hz'
      linarith)
  let F : ℂ → ℂ := finiteChart ∘ H
  obtain ⟨z, hz, hz0⟩ := winding_disk_has_zero F hr (hcont.comp hH.continuousOn hHK)
    (fun z hz => by
      have hzr : z ∈ closedBall (0 : ℂ) r := by simp [mem_closedBall, dist_zero_right, hz]
      have hb := hmod (H z) (hHK z hzr) (sphereFinite z) (hzK z hzr)
        ((hdist' z).trans_le (min_le_left _ _))
      simpa [F, dist_eq_norm, show finiteChart (sphereFinite z) = z from
        D12Complex.finiteCoordinate_sphereFinite z] using hb)
  have hfin := finite_eq (H z) (hK (hHK z hz))
  change finiteChart (H z) = 0 at hz0
  rw [hz0] at hfin
  refine ⟨mobiusMap M (sphereFinite z), ?_⟩
  rw [← hx, hfin]
  exact ((mobiusMap_inverse M hM).2 _).symm

end YeChenII
