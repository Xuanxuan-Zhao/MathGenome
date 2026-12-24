import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtLagChange
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Lag
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter Metric
open scoped Topology

noncomputable section

namespace YeChenII

open RtLagChangeSpec GermSpec CompactConvergenceSpec
open LimitSpec (chartInverse)
open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

abbrev LagTransitionToId : RtLagChangeSpec.LagTransitionToId_type :=
  @RtLagChangeSpec.LagTransitionToId
abbrev LagReturnWithin : RtLagChangeSpec.LagReturnWithin_type :=
  @RtLagChangeSpec.LagReturnWithin
abbrev LagReturnIdentity : RtLagChangeSpec.LagReturnIdentity_type :=
  @RtLagChangeSpec.LagReturnIdentity
abbrev LagReturnBounded : RtLagChangeSpec.LagReturnBounded_type :=
  @RtLagChangeSpec.LagReturnBounded

private theorem transitionValues {ι : Type*} {l : Filter ι}
    {U : ι → Set ℂ} {C : ι → ℂ → ℂ} (h : LagTransitionToId l U C) :
    LimitSpec.TendstoLocallyUniformlyOn l dist U C univ id := by
  simpa only [iteratedDeriv_zero] using h.2 0

private theorem planeDerivativeConvergence {ι : Type*} {l : Filter ι} [l.NeBot]
    {U : ι → Set ℂ} {C : ι → ℂ → ℂ}
    (h : HolomorphicConvergence (M := .plane) (N := .plane) l U C univ id)
    (k : ℕ) :
    LimitSpec.TendstoLocallyUniformlyOn l dist U
      (fun n => iteratedDeriv k (C n)) univ (iteratedDeriv k id) := by
  have he (g : ℂ → ℂ) : coordinateMap (M := .plane) (N := .plane) () () g = g := rfl
  simpa [he, coordinateDomain, chart] using
    (coordinateDerivativeConvergence h () () k)

theorem lagTransitionInverse : RtLagChangeSpec.lagTransitionInverse_type := by
  intro ι l _ U C h
  have hc : HolomorphicConvergence (M := .plane) (N := .plane) l U C univ id :=
    ⟨isOpen_univ, h.1.mono fun _ hn => hn.1, transitionValues h⟩
  have hid : InjOn (@id ℂ) univ := fun _ _ _ _ hxy => hxy
  have hleft : chartInverse (univ : Set ℂ) id = id :=
    funext fun x => (hid.leftInvOn_invFunOn (mem_univ x) : _)
  have hi := inverseOnCompacta hc hid (h.1.mono fun _ hn => hn.2)
  rw [image_id, hleft] at hi
  refine ⟨?_, planeDerivativeConvergence hi⟩
  filter_upwards [hi.2.1] with n hn
  exact ⟨hn, (surjOn_image (C n) (U n)).rightInvOn_invFunOn.injOn⟩

private theorem transitionLipschitz {ι : Type*} {l : Filter ι}
    {U : ι → Set ℂ} {C : ι → ℂ → ℂ} (h : LagTransitionToId l U C) (r : ℝ) :
    ∀ᶠ n in l, ∀ u ∈ closedBall (0 : ℂ) r, ∀ v ∈ closedBall (0 : ℂ) r,
      ‖C n v - C n u‖ ≤ 2 * ‖v - u‖ := by
  let B := closedBall (0 : ℂ) r
  have hd := h.2 1
  simp only [iteratedDeriv_one, deriv_id'] at hd
  filter_upwards [h.1, hd.1 B (isCompact_closedBall _ _) (subset_univ _),
    hd.2 B (isCompact_closedBall _ _) (subset_univ _) 1 zero_lt_one] with n hn hB hb
  intro u hu v hv
  apply (convex_closedBall 0 r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hn.1.2 z (hB hz)) _ hu hv
  intro z hz
  have hz' := hb z hz
  rw [dist_eq_norm] at hz'
  calc
    ‖deriv (C n) z‖ = ‖(deriv (C n) z - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖deriv (C n) z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 := by simp only [norm_one]; linarith

private theorem separationTransfer {ι : Type*} {d : ℕ} {l : Filter ι}
    {f : Rat d} {U V W : ι → Set ℂ} {Y X : ι → ℂ → S}
    {p : ι → ℕ} {C : ι → ℂ → ℂ}
    (h : LagTransitionToId l W C)
    (hlink : ∀ᶠ n in l, ∀ u ∈ W n, C n u ∈ V n ∧ X n (C n u) = Y n u)
    (hsep : NearDiagonalSeparation l f V X p) :
    NearDiagonalSeparation l f U Y p := by
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨δ, hδ, hsep⟩ := hsep (closedBall 0 (r + 1)) (isCompact_closedBall _ _)
  refine ⟨min 1 (δ / 2), lt_min zero_lt_one (half_pos hδ), ?_⟩
  have hclose := (transitionValues h).2 K hK (subset_univ _) 1 zero_lt_one
  have hcover := (transitionValues h).1 (closedBall (0 : ℂ) (r + 1))
    (isCompact_closedBall _ _) (subset_univ _)
  filter_upwards [hsep, hclose, hlink, transitionLipschitz h (r + 1), hcover]
    with n hs hc hl hp hw
  intro i u v hu hj
  rcases hj with ⟨ht, _, _, hej⟩
  by_contra! hsmall
  have hv : v ∈ closedBall (0 : ℂ) (r + 1) := by
    apply mem_closedBall_zero_iff.mpr
    have hn := norm_add_le (v - u) u
    rw [sub_add_cancel] at hn
    linarith [mem_closedBall_zero_iff.mp (hr hu),
      lt_of_lt_of_le hsmall (min_le_left 1 (δ / 2))]
  have hCu : C n u ∈ closedBall (0 : ℂ) (r + 1) := by
    apply mem_closedBall.mpr
    have hc' : dist (C n u) u < 1 := hc u hu
    exact (dist_triangle (C n u) u 0).trans (by
      linarith [hc', mem_closedBall.mp (hr hu)])
  have huB := closedBall_subset_closedBall (by linarith : r ≤ r + 1) (hr hu)
  have huV := hl u (hw huB)
  have hvV := hl v (hw hv)
  have hj' : ProperTimeJoins f (V n) (X n) (p n) i (C n u) (C n v) :=
    ⟨ht, huV.1, hvV.1, by rw [huV.2, hvV.2]; exact hej⟩
  linarith [hs i _ _ hCu hj',
    hp u huB v hv,
    lt_of_lt_of_le hsmall (min_le_right 1 (δ / 2))]

private theorem returnTransfer {ι : Type*} {d : ℕ} {l : Filter ι}
    {f : Rat d} {U V W Z : ι → Set ℂ} {Y X : ι → ℂ → S} {p : ι → ℕ}
    {C D : ι → ℂ → ℂ} (hC : LagTransitionToId l W C) (hD : LagTransitionToId l Z D)
    (hWU : ∀ᶠ n in l, W n ⊆ U n)
    (hlink : ∀ᶠ n in l, ∀ z ∈ Z n, D n z ∈ U n ∧ Y n (D n z) = X n z)
    (hinv : ∀ᶠ n in l, LeftInvOn (D n) (C n) (W n))
    {K Ω : Set ℂ} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ L : Set ℂ, IsCompact L ∧ L ⊆ Ω ∧ ∃ η > (0 : ℝ), ∀ b : ι → ℝ,
      (∀ᶠ n in l, b n ≤ η) →
      LagReturnWithin l f V X p L b → LagReturnWithin l f U Y p K (fun n => 2 * b n) := by
  obtain ⟨η, hη, hLΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let L := cthickening η K
  have hL : IsCompact L := hK.cthickening
  obtain ⟨r, hr⟩ := hL.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨L, hL, hLΩ, η, hη, ?_⟩
  intro b hb hret
  have hc := transitionValues hC
  have hz := (transitionValues hD).1 (closedBall (0 : ℂ) (r + η))
    (isCompact_closedBall _ _) (subset_univ _)
  filter_upwards [hc.1 K hK (subset_univ _), hc.2 K hK (subset_univ _) η hη,
    hlink, hinv, transitionLipschitz hD (r + η), hb, hret, hWU, hz]
    with n hW hclose hl hi hp hb hn hWU hz
  intro u hu
  have hCu : C n u ∈ L := thickening_subset_cthickening η K
    (mem_thickening_iff.mpr ⟨u, hu, hclose u hu⟩)
  obtain ⟨_, v, _, he, hdis⟩ := hn (C n u) hCu
  have hCuB := hr hCu
  have hvB : v ∈ closedBall (0 : ℂ) (r + η) := by
    apply mem_closedBall.mpr
    linarith [dist_triangle v (C n u) 0, mem_closedBall.mp hCuB,
      show dist v (C n u) ≤ b n by simpa only [dist_eq_norm] using hdis]
  have hCuB' := closedBall_subset_closedBall (by linarith : r ≤ r + η) hCuB
  have huW := hW hu
  have hiu := hi huW
  have hx := (hl _ (hz hCuB')).2
  rw [hiu] at hx
  refine ⟨hWU huW, D n v, (hl _ (hz hvB)).1, ?_, ?_⟩
  · rw [hx, (hl _ (hz hvB)).2]
    exact he
  · have hh := hp (C n u) hCuB' v hvB
    rw [hiu] at hh
    linarith

private theorem returnControlTransfer {ι : Type*} {d : ℕ} {l : Filter ι}
    {f : Rat d} {U V W Z : ι → Set ℂ} {Y X : ι → ℂ → S} {p : ι → ℕ}
    {C D : ι → ℂ → ℂ} (hC : LagTransitionToId l W C) (hD : LagTransitionToId l Z D)
    (hWU : ∀ᶠ n in l, W n ⊆ U n)
    (hlink : ∀ᶠ n in l, ∀ z ∈ Z n, D n z ∈ U n ∧ Y n (D n z) = X n z)
    (hinv : ∀ᶠ n in l, LeftInvOn (D n) (C n) (W n))
    {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    (LagReturnIdentity l f V X p Ω → LagReturnIdentity l f U Y p Ω) ∧
    ∀ θ : ι → ℝ, Tendsto θ l (𝓝 0) →
      LagReturnBounded l f V X p Ω θ → LagReturnBounded l f U Y p Ω θ := by
  constructor
  · intro h K hK hKΩ ε hε
    obtain ⟨L, hL, hLΩ, η, hη, ht⟩ := returnTransfer hC hD hWU hlink hinv hK hΩ hKΩ
    let b := min η (ε / 2)
    have hb : 0 < b := lt_min hη (half_pos hε)
    have hh := ht (fun _ => b) (.of_forall fun _ => min_le_left ..) (h L hL hLΩ b hb)
    filter_upwards [hh] with n hn
    intro u hu
    obtain ⟨huU, v, hv, he, hd⟩ := hn u hu
    exact ⟨huU, v, hv, he, by linarith [min_le_right η (ε / 2)]⟩
  · intro θ hθ h K hK hKΩ
    obtain ⟨L, hL, hLΩ, η, hη, ht⟩ := returnTransfer hC hD hWU hlink hinv hK hΩ hKΩ
    obtain ⟨B, hB, hb⟩ := h L hL hLΩ
    have hscale : Tendsto (fun n => B * θ n) l (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := B)).mul hθ
    refine ⟨2 * B, by positivity, ?_⟩
    simpa only [mul_assoc] using ht (fun n => B * θ n)
      (hscale.eventually (eventually_le_nhds hη)) hb

theorem lagChangeOfCharts : RtLagChangeSpec.lagChangeOfCharts_type := by
  intro ι d l _ f y s p _ U C hC
  dsimp only
  let V : ι → Set ℂ := fun _ => univ
  let W : ι → Set ℂ := fun n => C n '' U n
  let D := fun n => chartInverse (U n) (C n)
  let X := fun n z => DiskSpec.sphereFinite (y n + s n * z)
  let Y := fun n z => X n (C n z)
  have hD : LagTransitionToId l W D := lagTransitionInverse hC
  have hleft : ∀ᶠ n in l, LeftInvOn (D n) (C n) (U n) :=
    hC.1.mono fun _ hn => hn.2.leftInvOn_invFunOn
  have hright : ∀ᶠ n in l, LeftInvOn (C n) (D n) (W n) :=
    .of_forall fun n => (surjOn_image (C n) (U n)).rightInvOn_invFunOn
  have hforward : ∀ᶠ n in l, ∀ z ∈ U n, C n z ∈ V n ∧ X n (C n z) = Y n z :=
    .of_forall fun _ _ _ => ⟨mem_univ _, rfl⟩
  have hback : ∀ᶠ n in l, ∀ z ∈ W n, D n z ∈ U n ∧ Y n (D n z) = X n z := by
    filter_upwards [hright] with n hn
    intro z hz
    refine ⟨(surjOn_image (C n) (U n)).mapsTo_invFunOn hz, ?_⟩
    change X n (C n (D n z)) = X n z
    rw [hn hz]
  refine ⟨⟨separationTransfer hD hback, separationTransfer hC hforward⟩, ?_⟩
  intro Ω hΩ
  have ha := returnControlTransfer (f := f) (p := p) (V := V) hC hD
    (.of_forall fun _ => Subset.rfl) hback hleft hΩ
  have hb := returnControlTransfer (f := f) (p := p) (V := U) hD hC
    (.of_forall fun _ => subset_univ _) hforward hright hΩ
  exact ⟨⟨hb.1, ha.1⟩, fun θ _ hθ => ⟨hb.2 θ hθ, ha.2 θ hθ⟩⟩

theorem lagTransitionOfUnivalent : RtLagChangeSpec.lagTransitionOfUnivalent_type := by
  intro ι l _ R Y hR hY
  let U := fun n => ball (0 : ℂ) (R n)
  let C := fun n z => (Y n z - Y n 0) / deriv (Y n) 0
  have hnormalized : ∀ᶠ n in l, 0 < R n ∧ deriv (Y n) 0 ≠ 0 ∧
      DiskSpec.UnivalentOn (U n) (C n) ∧ C n 0 = 0 ∧ deriv (C n) 0 = 1 := by
    filter_upwards [hR.eventually_gt_atTop 0, hY] with n hn hy
    have hzero : (0 : ℂ) ∈ U n := mem_ball_self hn
    have hs := univalent_deriv_ne hn hy hzero
    have hder z (hz : z ∈ U n) :
        HasDerivAt (C n) (deriv (Y n) z / deriv (Y n) 0) z :=
      ((hy.1.2 z hz).hasDerivAt.sub_const _).div_const _
    refine ⟨hn, hs, ⟨⟨isOpen_ball, fun z hz => (hder z hz).differentiableAt⟩, ?_⟩,
      by simp [C], ?_⟩
    · intro z hz w hw he
      apply hy.2 hz hw
      change (Y n z - Y n 0) / deriv (Y n) 0 =
        (Y n w - Y n 0) / deriv (Y n) 0 at he
      simpa only [div_left_inj' hs, sub_left_inj] using he
    · rw [(hder 0 hzero).deriv, div_self hs]
  have hvalues : LimitSpec.TendstoLocallyUniformlyOn l dist U C univ id := by
    constructor
    · intro K hK _
      obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      exact (hR.eventually_gt_atTop r).mono fun n hn z hz =>
        mem_ball.mpr ((mem_closedBall.mp (hr hz)).trans_lt hn)
    · intro K hK _ ε hε
      obtain ⟨r, hr0, hr⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℂ)
      obtain ⟨B, hB, hq⟩ := koebeHalfDiskQuotients
      filter_upwards [hnormalized, hR.eventually_gt_atTop (max (2 * r) (B * r * r / ε))]
        with n hn hlarge
      intro z hz
      have hzR : z ∈ closedBall (0 : ℂ) (R n / 2) :=
        closedBall_subset_closedBall (by linarith [lt_of_le_of_lt (le_max_left ..) hlarge])
          (hr hz)
      by_cases he : z = 0
      · simpa only [he, hn.2.2.2.1, id_eq, dist_self] using hε
      have h := (hq (C n) 0 (R n) hn.1 hn.2.2.1 z hzR 0
        (mem_closedBall_self (half_pos hn.1).le)).2 he
      simp only [hn.2.2.2.1, hn.2.2.2.2, sub_zero, div_one] at h
      rw [← div_self he, ← sub_div, norm_div] at h
      have hb := (div_le_iff₀ (norm_pos_iff.mpr he)).mp h
      have hnorm := mem_closedBall_zero_iff.mp (hr hz)
      have hbound : B * (‖z‖ / R n) * ‖z‖ ≤ B * r * r / R n := by
        rw [show B * (‖z‖ / R n) * ‖z‖ = B * ‖z‖ * ‖z‖ / R n by ring]
        exact div_le_div_of_nonneg_right (by gcongr) hn.1.le
      have hstrict : B * r * r / R n < ε := by
        apply (div_lt_iff₀ hn.1).mpr
        have h := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right ..) hlarge)
        simpa only [mul_comm ε] using h
      simpa only [dist_eq_norm, id_eq] using (hb.trans hbound).trans_lt hstrict
  exact ⟨hnormalized.mono fun _ hn => hn.2.1,
    hnormalized.mono fun _ hn => hn.2.2.1,
    planeDerivativeConvergence
      ⟨isOpen_univ, hnormalized.mono fun _ hn => hn.2.2.1.1, hvalues⟩⟩

end YeChenII
