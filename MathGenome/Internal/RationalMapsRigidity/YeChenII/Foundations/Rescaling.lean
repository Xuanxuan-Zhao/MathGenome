import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Rescaling
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Dyn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

open Set Filter
open scoped Topology
open D12Complex.Mobius

noncomputable section

namespace YeChenII

open DiskSpec (S)
open GermSpec CompactConvergenceSpec LimitSpec NormalitySpec
open private normalOn_pullback chart_pullback_holomorphic density_continuous from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private holomorphic_restrict chart_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private pointwise_tendsto from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open D12Complex.SphericalDerivative (sphericalDeriv_nonneg sphericalDeriv_continuousOn
  sphericalDeriv_const)

private theorem comp_holomorphic_univ {M N P : Model}
    {F : M.Point → N.Point} {G : N.Point → P.Point}
    (hF : Holomorphic (M := M) (N := N) univ F)
    (hG : Holomorphic (M := N) (N := P) univ G) :
    Holomorphic (M := M) (N := P) univ (G ∘ F) :=
  Germs.holomorphic_comp hF hG (mapsTo_univ _ _)

private theorem mobiusChart_openEmbedding (M : Coefficients) (hM : Regular M) :
    Topology.IsOpenEmbedding (mobiusMap M ∘ DiskSpec.sphereFinite) := by
  have hcont (N : Coefficients) (hN : Regular N) : Continuous (mobiusMap N) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) _ _).mp
        (mobiusMap_holomorphic N hN)).2 x (mem_univ _ ) |>.1
  let e : S ≃ₜ S :=
    { toFun := mobiusMap M
      invFun := mobiusMap (inverseCoefficients M)
      left_inv := (mobiusMap_inverse M hM).1
      right_inv := (mobiusMap_inverse M hM).2
      continuous_toFun := hcont M hM
      continuous_invFun := hcont _ (regular_inverseCoefficients M hM) }
  exact e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

private theorem iterate_chart_holomorphic {d : ℕ} (f : Rat d) (M : Coefficients)
    (hM : Regular M) (k : ℕ) :
    Holomorphic (M := .plane) (N := .sphere) univ
      (ratIterate f k ∘ mobiusMap M ∘ DiskSpec.sphereFinite) := by
  obtain ⟨R, hR⟩ := rat_iterate f k
  have hit : Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f k) :=
    by
      change Holomorphic (M := .sphere) (N := .sphere) univ (RatdefsSpec.ratIterate f k)
      rw [← hR]
      exact rat_holomorphic R
  have hcomp := comp_holomorphic_univ (M := .sphere) (N := .sphere) (P := .sphere)
    (mobiusMap_holomorphic M hM) hit
  have hp := chart_pullback_holomorphic (M := .sphere) (U := univ) (B := univ)
    .finite isOpen_univ (by rfl) (mapsTo_univ _ _) hcomp
  exact hp

private theorem julia_chart_nonnormal {d : ℕ} (f : Rat d) (M : Coefficients)
    (hM : Regular M) {a : ℂ} (ha : mobiusMap M (DiskSpec.sphereFinite a) ∈ juliaSet f)
    {U : Set ℂ} (haU : a ∈ U) :
    ¬ NormalSpec.NormalOn U (range fun k =>
      ratIterate f k ∘ mobiusMap M ∘ DiskSpec.sphereFinite) := by
  intro h
  let E := mobiusMap M ∘ DiskSpec.sphereFinite
  let e := (mobiusChart_openEmbedding M hM).toOpenPartialHomeomorph
  let V := E '' U
  have heV : V ⊆ e.target := fun _ ⟨w, _, hw⟩ => hw ▸
    e.map_source (show w ∈ (univ : Set ℂ) from mem_univ w)
  have hinv : MapsTo e.symm V U := by
    rintro _ ⟨w, hw, rfl⟩
    change e.symm (e w) ∈ U
    rwa [e.left_inv (show w ∈ (univ : Set ℂ) from mem_univ w)]
  have hnorm : NormalSpec.NormalOn V (iterateFamily f) :=
    normalOn_pullback h ((mobiusChart_openEmbedding M hM).isOpenMap _ h.1)
      (e.continuousOn_symm.mono heV) hinv (by
        rintro _ ⟨k, rfl⟩
        refine ⟨_, mem_range_self k, fun y hy => ?_⟩
        change ratIterate f k y = ratIterate f k (e (e.symm y))
        rw [e.right_inv (heV hy)])
  apply ha
  exact mem_sUnion.mpr ⟨V, hnorm, mem_image_of_mem E haU⟩

private theorem exists_large_maximizer {T : ℕ → ℂ → S} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (hT : ∀ k, Holomorphic (M := .plane) (N := .sphere) univ (T k))
    (hn : ¬ NormalSpec.NormalOn (Metric.ball a (r / 2)) (range T))
    {B : ℝ} (hB : 0 < B) :
    ∃ k z, z ∈ Metric.ball a r ∧
      IsMaxOn (fun w => (r - ‖w - a‖) * DiskSpec.planeSphericalDeriv (T k) w)
        (Metric.closedBall a r) z ∧
      B < (r - ‖z - a‖) * DiskSpec.planeSphericalDeriv (T k) z := by
  classical
  have hunbounded : ∃ k w, w ∈ Metric.ball a (r / 2) ∧
      B / (r / 2) < DiskSpec.planeSphericalDeriv (T k) w := by
    by_contra! hb
    apply hn
    apply (normalOn_iff_locallyBoundedSphericalDerivatives (M := .plane)
      Metric.isOpen_ball ?_).mpr
    · intro K _ hK
      refine ⟨B / (r / 2), ?_⟩
      rintro _ ⟨k, rfl⟩ w hw
      exact hb k w (hK hw)
    · rintro _ ⟨k, rfl⟩
      exact holomorphic_restrict (hT k) Metric.isOpen_ball (subset_univ _)
  obtain ⟨k, w, hw, hkw⟩ := hunbounded
  let W := fun w => (r - ‖w - a‖) * DiskSpec.planeSphericalDeriv (T k) w
  have hcont : ContinuousOn W (Metric.closedBall a r) :=
    (continuous_const.sub ((continuous_id.sub continuous_const).norm)).continuousOn.mul
      ((sphericalDeriv_continuousOn univ (T k) (hT k)).mono (subset_univ _))
  obtain ⟨z, hz, hzmax⟩ := (isCompact_closedBall a r).exists_isMaxOn
    ⟨a, Metric.mem_closedBall_self hr.le⟩ hcont
  have hw' : w ∈ Metric.closedBall a r :=
    Metric.ball_subset_closedBall ((Metric.ball_subset_ball (by linarith : r / 2 ≤ r)) hw)
  have hnorm : ‖w - a‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hfac : (r / 2) * DiskSpec.planeSphericalDeriv (T k) w ≤ W w :=
    mul_le_mul_of_nonneg_right (by linarith) (sphericalDeriv_nonneg (T k) w)
  have hwB : B < (r / 2) * DiskSpec.planeSphericalDeriv (T k) w := by
    rw [mul_comm]
    exact (div_lt_iff₀ (half_pos hr)).mp hkw
  have hlarge : B < W z := (hwB.trans_le hfac).trans_le (hzmax hw')
  have hpos : 0 < r - ‖z - a‖ := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (sphericalDeriv_nonneg (T k) z)))
      (hB.trans hlarge)
  exact ⟨k, z, Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith), hzmax, hlarge⟩

private theorem affine_holomorphic (z b : ℂ) :
    Holomorphic (M := .plane) (N := .plane) univ (fun w => z + b * w) :=
  ⟨isOpen_univ, fun w _ => (differentiableAt_const z).add
    ((hasDerivAt_id w).const_mul b).differentiableAt⟩

private theorem affine_rescale_derivative {T : ℂ → S}
    (hT : Holomorphic (M := .plane) (N := .sphere) univ T) (z w : ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    DiskSpec.planeSphericalDeriv (fun w => T (z + (t : ℂ) * w)) w =
      DiskSpec.planeSphericalDeriv T (z + (t : ℂ) * w) * t := by
  have h := Germs.derivative_norm_comp (affine_holomorphic z (t : ℂ)) hT
    (mapsTo_univ _ _) (mem_univ w)
  have ha : HasDerivAt (fun w : ℂ => z + (t : ℂ) * w) (t : ℂ) w := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id w).const_mul (t : ℂ)).const_add z)
  change DiskSpec.planeSphericalDeriv (fun w => T (z + (t : ℂ) * w)) w =
    DiskSpec.planeSphericalDeriv T (z + (t : ℂ) * w) *
      ‖deriv (fun w : ℂ => z + (t : ℂ) * w) w‖ at h
  rwa [ha.deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at h

private theorem rescale_derivative_le_two {T : ℂ → S}
    (hT : Holomorphic (M := .plane) (N := .sphere) univ T)
    {a z w : ℂ} {r : ℝ}
    (hz : z ∈ Metric.ball a r)
    (hmax : IsMaxOn (fun v => (r - ‖v - a‖) * DiskSpec.planeSphericalDeriv T v)
      (Metric.closedBall a r) z)
    (hp : 0 < DiskSpec.planeSphericalDeriv T z)
    (hw : 2 * ‖w‖ ≤ (r - ‖z - a‖) * DiskSpec.planeSphericalDeriv T z) :
    DiskSpec.planeSphericalDeriv
      (fun v => T (z + ((DiskSpec.planeSphericalDeriv T z)⁻¹ : ℝ) * v)) w ≤ 2 := by
  let p := DiskSpec.planeSphericalDeriv T z
  let s := r - ‖z - a‖
  let y := z + ((p⁻¹ : ℝ) : ℂ) * w
  have hs : 0 < s := sub_pos.mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  have hhalf : ‖w‖ / p ≤ s / 2 := (div_le_iff₀ hp).mpr (by linarith)
  have hshift : ‖y - a‖ ≤ ‖z - a‖ + ‖w‖ / p := by
    have heq : y - a = (z - a) + ((p⁻¹ : ℝ) : ℂ) * w := by dsimp [y]; ring
    rw [heq]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      div_eq_mul_inv, mul_comm p⁻¹]
  have hclear : s / 2 ≤ r - ‖y - a‖ := by dsimp [s] at *; linarith
  have hy : y ∈ Metric.closedBall a r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith
  have hmul : (s / 2) * DiskSpec.planeSphericalDeriv T y ≤ s * p :=
    (mul_le_mul_of_nonneg_right hclear (sphericalDeriv_nonneg T y)).trans (hmax hy)
  have hbound : DiskSpec.planeSphericalDeriv T y ≤ 2 * p := by
    apply (mul_le_mul_iff_right₀ (half_pos hs)).mp
    calc
      (s / 2) * DiskSpec.planeSphericalDeriv T y ≤ s * p := hmul
      _ = (s / 2) * (2 * p) := by ring
  rw [affine_rescale_derivative hT z w (inv_pos.mpr hp).le]
  exact (mul_inv_le_iff₀ hp).mpr hbound

private theorem rescaled_subsequence {H : ℕ → ℂ → S}
    (hH : ∀ n, Holomorphic (M := .plane) (N := .sphere) univ (H n))
    (hbound : ∀ K : Set ℂ, IsCompact K →
      ∀ᶠ n in atTop, ∀ w ∈ K, DiskSpec.planeSphericalDeriv (H n) w ≤ 2) :
    ∃ (σ : ℕ → ℕ) (g : ℂ → S), StrictMono σ ∧
      HolomorphicConvergence (M := .plane) (N := .sphere) atTop
        (fun _ => univ) (H ∘ σ) univ g ∧
      DiskSpec.PlaneSphereHolomorphicOn univ g := by
  obtain ⟨u⟩ := freeUltrafilterExists
  have hloc (V : Set ℂ) (hV : IsOpen V) (hVc : IsCompact (closure V))
      (_ : closure V ⊆ univ) :
      ∃ A : Set (ℂ → S), NormalSpec.NormalOn V A ∧
        (∀ f ∈ A, Holomorphic (M := .plane) (N := .sphere) V f) ∧
        ∀ᶠ n in freeFilter u, H n ∈ A := by
    let A : Set (ℂ → S) :=
      {f ∈ range H | ∀ w ∈ V, DiskSpec.planeSphericalDeriv f w ≤ 2}
    have hA : ∀ f ∈ A, Holomorphic (M := .plane) (N := .sphere) V f := by
      rintro f ⟨⟨n, rfl⟩, _⟩
      exact holomorphic_restrict (hH n) hV (subset_univ _)
    refine ⟨A, (normalOn_iff_locallyBoundedSphericalDerivatives (M := .plane) hV hA).mpr
      (fun K _ hK => ⟨2, fun f hf w hw => hf.2 w (hK hw)⟩), hA, ?_⟩
    exact ((hbound _ hVc).filter_mono u.property).mono fun n hn =>
      ⟨mem_range_self n, fun w hw => hn w (subset_closure hw)⟩
  obtain ⟨g, hg, hconv, _⟩ := normalOn_varyingDomains_ultralimit
    (M := .plane) (domains := fun _ => univ) (F := H) (U := univ) u isOpen_univ
    (Eventually.of_forall hH) (fun _ _ h => Eventually.of_forall fun _ => h) hloc
  obtain ⟨σ, hσ, hs⟩ := subsequenceLocallyUniformlyOn u DiskSpec.sphericalDist
    (fun _ => univ) H univ g isOpen_univ hconv.2.2
  exact ⟨σ, g, hσ, ⟨isOpen_univ, Eventually.of_forall fun n => hH (σ n), hs⟩, hg⟩

private theorem plane_sphericalDerivative_tendsto {F : ℕ → ℂ → S} {g : ℂ → S}
    (h : HolomorphicConvergence (M := .plane) (N := .sphere) atTop
      (fun _ => univ) F univ g) (x : ℂ) :
    Tendsto (fun n => DiskSpec.planeSphericalDeriv (F n) x) atTop
      (𝓝 (DiskSpec.planeSphericalDeriv g x)) := by
  let d := chosenChart .sphere (g x)
  have hd := Germs.chart_valid .sphere (g x)
  have hg := holomorphicLimit h
  have hx : x ∈ coordinateDomain (M := .plane) () d univ g :=
    ⟨mem_univ _, mem_univ _, hd⟩
  have hv := pointwise_tendsto (M := .plane) (N := .sphere) h.2.2 (mem_univ x)
  have hc : Tendsto (fun n => chart d (F n x)) atTop (𝓝 (chart d (g x))) :=
    (chart_continuous d hd).tendsto.comp hv
  have hs := coordinateDerivativeConvergence h () d 1
  have hevent := hs.1 {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  have hder : Tendsto (fun n => deriv (coordinateMap (M := .plane) () d (F n)) x)
      atTop (𝓝 (deriv (coordinateMap (M := .plane) () d g) x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hs.2 {x} isCompact_singleton (singleton_subset_iff.mpr hx) ε hε]
      with n hn
    simpa only [iteratedDeriv_one] using hn x (mem_singleton _)
  have hlim := hder.norm.mul ((density_continuous .sphere).continuousAt.tendsto.comp hc)
  have hnorm := Germs.derivative_norm_in_charts () d hg (mem_univ x) trivial hd
  change DiskSpec.planeSphericalDeriv g x = _ / 1 at hnorm
  rw [div_one] at hnorm
  rw [hnorm]
  apply hlim.congr'
  filter_upwards [hevent, h.2.1] with n hn hFn
  have hn' : F n x ∈ (chart d).source := (hn (mem_singleton x)).2.2
  have heq := Germs.derivative_norm_in_charts () d hFn (mem_univ x) trivial hn'
  change DiskSpec.planeSphericalDeriv (F n) x = _ / 1 at heq
  rw [div_one] at heq
  exact heq.symm

theorem juliaRescaling : RescalingSpec.juliaRescaling_type := by
  intro d f _ M hM a ha r hr hr0
  let I := fun k => ratIterate f k ∘ mobiusMap M ∘ DiskSpec.sphereFinite
  have hI (k : ℕ) : Holomorphic (M := .plane) (N := .sphere) univ (I k) :=
    iterate_chart_holomorphic f M hM k
  have hselect (n : ℕ) := exists_large_maximizer (hr n) hI
    (julia_chart_nonnormal f M hM ha (Metric.mem_ball_self (half_pos (hr n))))
    (show 0 < (n : ℝ) + 1 by positivity)
  choose k z hz hzmax hlarge using hselect
  let T := I ∘ k
  let p := fun n => DiskSpec.planeSphericalDeriv (T n) (z n)
  let t := fun n => (p n)⁻¹
  let s := fun n => r n - ‖z n - a‖
  let m := fun n => s n * p n
  let H := fun n w => T n (z n + (t n : ℂ) * w)
  have hT (n : ℕ) : Holomorphic (M := .plane) (N := .sphere) univ (T n) := hI _
  have hs (n : ℕ) : 0 < s n := sub_pos.mpr (by
    simpa [Metric.mem_ball, dist_eq_norm] using hz n)
  have hp (n : ℕ) : 0 < p n := by
    have hn : (n : ℝ) + 1 < m n := hlarge n
    exact pos_of_mul_pos_right (show 0 < s n * p n by linarith) (hs n).le
  have ht (n : ℕ) : 0 < t n := inv_pos.mpr (hp n)
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [(tendsto_atTop.1 tendsto_natCast_atTop_atTop) B] with n hn
    have hl : (n : ℝ) + 1 < m n := hlarge n
    linarith
  have hrsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, r n < ε :=
    (tendsto_order.mp hr0).2 ε hε
  have hz0 : Tendsto z atTop (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hrsmall ε hε).mono fun n hn => (Metric.mem_ball.mp (hz n)).trans hn
  have ht0 : Tendsto t atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hrsmall ε hε] with n hn
    have hl : (n : ℝ) + 1 < s n * p n := hlarge n
    have htlt : t n < s n := by
      change (p n)⁻¹ < s n
      rw [inv_eq_one_div, div_lt_iff₀ (hp n)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsr : s n ≤ r n := sub_le_self _ (norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (ht n)]
    exact (htlt.trans_le hsr).trans hn
  have hH (n : ℕ) : Holomorphic (M := .plane) (N := .sphere) univ (H n) :=
    comp_holomorphic_univ (affine_holomorphic (z n) (t n : ℂ)) (hT n)
  have hOne (n : ℕ) : DiskSpec.planeSphericalDeriv (H n) 0 = 1 := by
    change DiskSpec.planeSphericalDeriv
      (fun w => T n (z n + (t n : ℂ) * w)) 0 = 1
    rw [affine_rescale_derivative (hT n) (z n) 0 (ht n).le, mul_zero, add_zero]
    exact mul_inv_cancel₀ (hp n).ne'
  have hTwo (K : Set ℂ) (hK : IsCompact K) :
      ∀ᶠ n in atTop, ∀ w ∈ K, DiskSpec.planeSphericalDeriv (H n) w ≤ 2 := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
    filter_upwards [tendsto_atTop.1 hm (2 * R)] with n hn w hw
    exact rescale_derivative_le_two (hT n) (hz n) (hzmax n) (hp n)
      (show 2 * ‖w‖ ≤ m n from (mul_le_mul_of_nonneg_left (hR w hw) (by norm_num)).trans hn)
  obtain ⟨σ, g, hσ, hconv, hg⟩ := rescaled_subsequence hH hTwo
  have hgOne : DiskSpec.planeSphericalDeriv g 0 = 1 := by
    have h := plane_sphericalDerivative_tendsto hconv 0
    simp only [Function.comp_apply, hOne] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨k, z, t, σ, g, fun n => ⟨hz n, hzmax n, ht n, rfl⟩,
    hm, hz0, ht0, hOne, hTwo, hσ, hconv, hg, hgOne, ?_⟩
  rintro ⟨c, rfl⟩
  exact zero_ne_one ((sphericalDeriv_const c 0).symm.trans hgOne)

end YeChenII
