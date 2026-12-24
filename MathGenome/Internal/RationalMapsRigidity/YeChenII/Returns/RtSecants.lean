import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtSecants
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.Reflection
import Mathlib.Analysis.Complex.Liouville

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace YeChenII

open RtSecantsSpec
open D12Complex.Mobius (mobiusMap_bijective)

private theorem ball_inside {x c y : ℂ} {R r : ℝ}
    (h : dist x c ≤ R - r) (hy : y ∈ ball x r) : y ∈ ball c R := by
  exact (dist_triangle y x c).trans_lt (by linarith [mem_ball.mp hy])

private theorem closed_inside {x c y : ℂ} {R r : ℝ}
    (h : dist x c + r < R) (hy : y ∈ closedBall x r) : y ∈ ball c R := by
  exact (dist_triangle y x c).trans_lt (by linarith [mem_closedBall.mp hy])

private theorem return_eq (s : Data) (n j : ℕ) {z : ℂ} (hz : z ∈ s.dom n j) :
    s.Y n (s.M n j z) = RatdefsSpec.ratIterate s.f j (s.Y n z) :=
  (surjOn_image (s.Y n) (s.U n)).rightInvOn_invFunOn hz.2

private theorem return_of_eq (s : Data) (n j : ℕ)
    (hY : InjOn (s.Y n) (s.U n)) {z w : ℂ} (hz : z ∈ s.U n) (hw : w ∈ s.U n)
    (he : s.Y n w = RatdefsSpec.ratIterate s.f j (s.Y n z)) :
    z ∈ s.dom n j ∧ s.M n j z = w := by
  refine ⟨⟨hz, ⟨w, hw, he⟩⟩, ?_⟩
  change invFunOn (s.Y n) (s.U n) (RatdefsSpec.ratIterate s.f j (s.Y n z)) = w
  rw [← he, hY.leftInvOn_invFunOn hw]

private theorem scale_bounds {s : Data} {n : ℕ} (hv : s.ValidAt n) :
    0 < s.eps n ∧ ‖s.Dh n‖ ≤ (s.eps n)^2 ∧ 0 < s.rho n ∧
      s.rho n ≤ s.eps n * Real.sqrt (s.eps n) ∧
      s.eps n * s.rho n = Real.sqrt (s.eps n) * ‖s.d n‖ := by
  have hd : 0 < ‖s.d n‖ := hv.2.2.2.2.2.1
  have hle : ‖s.d n‖ ≤ ‖s.Dh n‖ := hv.2.2.2.2.2.2
  have ht : Real.sqrt ‖s.Dh n‖ ≤ s.eps n := le_max_left ..
  have he := (Real.sqrt_pos.2 (hd.trans_le hle)).trans_le ht
  have hD : ‖s.Dh n‖ ≤ (s.eps n)^2 := by
    rw [← Real.sq_sqrt (norm_nonneg (s.Dh n))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
  have hs := Real.sqrt_pos.2 he
  have hρ : s.rho n = ‖s.d n‖ / Real.sqrt (s.eps n) := rfl
  refine ⟨he, hD, by rw [hρ]; exact div_pos hd hs, ?_, ?_⟩
  · rw [hρ, div_le_iff₀ hs, mul_assoc, ← pow_two, Real.sq_sqrt he.le]
    simpa [pow_two] using hle.trans hD
  · rw [hρ, ← mul_div_assoc, div_eq_iff hs.ne']
    calc
      s.eps n * ‖s.d n‖ = (Real.sqrt (s.eps n))^2 * ‖s.d n‖ := by rw [Real.sq_sqrt he.le]
      _ = _ := by ring

private theorem deriv_return_bound {s : Data} {n : ℕ} (hv : s.ValidAt n)
    (z : ℂ) (hz : z ∈ s.D) : ‖deriv (s.H n) z - 1‖ ≤ s.eps n := by
  obtain ⟨W, hDW, _, hH⟩ := hv.2.2.2.1
  have hdiff : DifferentiableOn ℂ (s.H n) W :=
    fun z hz => (hH.2 z hz).differentiableWithinAt
  have hbdd : BddAbove ((fun z => ‖deriv (s.H n) z - 1‖) '' s.D) :=
    ((isCompact_closedBall s.center s.radius).image_of_continuousOn
      (((hdiff.deriv hH.1).continuousOn.sub continuousOn_const).norm.mono hDW)).bddAbove
  exact (le_csSup hbdd ⟨z, hz, rfl⟩).trans (le_max_right ..)

private theorem displacement_lipschitz {s : Data} {n : ℕ} (hv : s.ValidAt n) :
    ∀ x ∈ s.D, ∀ y ∈ s.D,
      ‖(s.H n x - x) - (s.H n y - y)‖ ≤ s.eps n * ‖x - y‖ := by
  obtain ⟨W, hDW, _, hH⟩ := hv.2.2.2.1
  intro x hx y hy
  apply (convex_closedBall s.center s.radius).norm_image_sub_le_of_norm_deriv_le
    (f := fun z => s.H n z - z) (𝕜 := ℂ) _ _ hy hx
  · intro z hz
    exact (hH.2 z (hDW hz)).sub differentiableAt_id
  · intro z hz
    change ‖deriv (s.H n - id) z‖ ≤ s.eps n
    rw [deriv_sub (hH.2 z (hDW hz)) differentiableAt_id, deriv_id]
    exact deriv_return_bound hv z hz

private theorem deriv_two_eq (F : ℂ → ℂ) : iteratedDeriv 2 F = deriv (deriv F) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]

private theorem second_deriv_bound {a b : ℂ} {r R : ℝ} {F : ℂ → ℂ}
    (hr : 0 < r) (hF : DiskSpec.HolomorphicOn (ball a r) F)
    (hB : ∀ z ∈ ball a r, ‖F z - b‖ ≤ R) :
    ∀ z ∈ ball a (r / 2), ‖iteratedDeriv 2 F z‖ ≤ 2 * R / (r / 4)^2 := by
  intro z hz
  have hsub : closedBall z (r/4) ⊆ ball a r :=
    fun _ hw => closed_inside (by linarith [mem_ball.mp hz]) hw
  have hd : DifferentiableOn ℂ (fun w => F w - b) (closedBall z (r/4)) :=
    fun w hw => ((hF.2 w (hsub hw)).sub_const b).differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (c := z) (R := r/4) (by positivity)
    (hd.diffContOnCl_ball Subset.rfl)
    (fun w hw => hB w (hsub (sphere_subset_closedBall hw)))
  have he : iteratedDeriv 2 (fun w => F w - b) z = iteratedDeriv 2 F z := by
    rw [show (fun w => F w - b) = fun w => -b + F w by ext w; abel,
      iteratedDeriv_const_add (by decide)]
  simpa [he] using h

private theorem short_return_neighborhood (s : Data) (n j : ℕ) {a b : ℂ} {R K : ℝ}
    {P Q : ℂ → ℂ} (hR : 0 < R) (hK : 1 ≤ K)
    (hgrowth : ∀ z ∈ closedBall a ((1 / 2 : ℝ) * R),
      ‖Q z - Q a‖ ≤ K * ‖deriv Q a‖ * ‖z - a‖)
    (ha : ball a R ⊆ ball s.center s.radius) (hb : ball b R ⊆ ball s.center s.radius)
    (hP : DiskSpec.UnivalentOn (ball b R) P) (hQ : DiskSpec.UnivalentOn (ball a R) Q)
    (hY : InjOn (s.Y n) (s.U n)) (hU : s.D ⊆ s.U n)
    (hPlift : ∀ z ∈ ball s.center s.radius,
      DiskSpec.sphereFinite (P z) = D12Complex.Mobius.mobiusMap s.coord (s.Y n z))
    (hQlift : ∀ z ∈ ball s.center s.radius,
      DiskSpec.sphereFinite (Q z) =
        D12Complex.Mobius.mobiusMap s.coord (RatdefsSpec.ratIterate s.f j (s.Y n z)))
    (hab : Q a = P b) (hratio : ‖deriv Q a‖ ≤ 4 * ‖deriv P b‖) :
    let r := R / (16 * K)
    ball a r ⊆ s.dom n j ∧ DiskSpec.HolomorphicOn (ball a r) (s.M n j) ∧
    (∀ z ∈ ball a r, ‖s.M n j z - b‖ ≤ R) ∧
    deriv (s.M n j) a = deriv Q a / deriv P b := by
  dsimp only
  let r := R / (16 * K)
  have hk : 0 < K := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r ≤ R/2 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hrR' : r ≤ R := hrR.trans (by linarith)
  have hba : b ∈ ball b R := mem_ball_self hR
  have haa : a ∈ ball a r := mem_ball_self hr
  have hdomain : DiskSpec.IsDomain (ball b R) :=
    ⟨⟨b, hba⟩, isOpen_ball, (convex_ball b R).isPreconnected⟩
  have hP' := D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
    _ _ hdomain hP.1 hP.2 _ hba
  obtain ⟨g, hp, _⟩ :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse
      _ _ hdomain hP.1 hP.2
  have hQmap : MapsTo Q (ball a r) (P '' ball b R) := by
    intro z hz
    apply quarter P b R hR hP
    change dist (Q z) (P b) < R * ‖deriv P b‖ / 4
    have hz' := mem_ball.mp hz
    rw [dist_eq_norm] at hz'
    have hz'' : z ∈ closedBall a ((1 / 2 : ℝ) * R) :=
      mem_closedBall.mpr (by linarith [mem_ball.mp hz])
    have h := hgrowth z hz''
    rw [dist_eq_norm, ← hab]
    calc
      ‖Q z - Q a‖ ≤ (K * ‖deriv Q a‖) * ‖z - a‖ := h
      _ ≤ (K * (4 * ‖deriv P b‖)) * ‖z - a‖ := by gcongr
      _ < (K * (4 * ‖deriv P b‖)) * r :=
        mul_lt_mul_of_pos_left hz' (by positivity)
      _ ≤ R * ‖deriv P b‖ / 4 := by
        dsimp [r]
        field_simp
        nlinarith [norm_nonneg (deriv P b)]
  have hmatch (z : ℂ) (hz : z ∈ ball a r) :
      z ∈ s.dom n j ∧ s.M n j z = g (Q z) := by
    have hzR := ball_subset_ball hrR' hz
    have hgz := hp.2.2.2.1 (hQmap hz)
    apply return_of_eq s n j hY
      (hU (ball_subset_closedBall (ha hzR))) (hU (ball_subset_closedBall (hb hgz)))
    apply (mobiusMap_bijective s.coord s.coord_regular).1
    rw [← hPlift _ (hb hgz), ← hQlift _ (ha hzR), hp.2.2.2.2.2 (hQmap hz)]
  have hM : DiskSpec.HolomorphicOn (ball a r) (s.M n j) := by
    refine ⟨isOpen_ball, fun z hz => ?_⟩
    have h := (hp.2.1.2 _ (hQmap hz)).comp z
      (hQ.1.2 z (ball_subset_ball hrR' hz))
    exact h.congr_of_eventuallyEq (mem_of_superset (isOpen_ball.mem_nhds hz)
      (fun w hw => (hmatch w hw).2))
  refine ⟨fun z hz => (hmatch z hz).1, hM, ?_, ?_⟩
  · intro z hz
    rw [(hmatch z hz).2]
    exact (mem_ball.mp (hp.2.2.2.1 (hQmap hz))).le
      |> fun h => by simpa [dist_eq_norm] using h
  · have heq : (fun z => P (s.M n j z)) =ᶠ[𝓝 a] Q :=
      mem_of_superset (isOpen_ball.mem_nhds haa) (fun z hz => by
        change P (s.M n j z) = Q z
        rw [(hmatch z hz).2, hp.2.2.2.2.2 (hQmap hz)])
    have hMab : s.M n j a = b := by rw [(hmatch a haa).2, hab, hp.2.2.2.2.1 hba]
    have hchain := (hP.1.2 _ (hMab ▸ hba : s.M n j a ∈ ball b R)).hasDerivAt.comp
      a (hM.2 a haa).hasDerivAt
    have hh := (hchain.congr_of_eventuallyEq heq.symm).deriv
    rw [hMab] at hh
    apply (eq_div_iff hP').2
    simpa [mul_comm] using hh.symm


private theorem secant_algebra {x y u v L : ℂ} {δ : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hδ : δ ≤ 1 / 4)
    (hX : ‖(L / u) / x - 1‖ ≤ δ) (hY : ‖(L / v) / y - 1‖ ≤ δ) :
    ∃ e : ℂ, ‖e‖ ≤ 4 * δ ∧ x / y = (v / u) * (1 + e) := by
  let X := (L / u) / x
  let Y := (L / v) / y
  have hxlow : 1 / 2 ≤ ‖X‖ := by
    have h := norm_sub_norm_le (1 : ℂ) X
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hXne : X ≠ 0 := by
    apply norm_pos_iff.mp
    linarith
  have hL : L ≠ 0 := by
    intro h
    exact hXne (by simp [X, h])
  let e := (Y - X) / X
  refine ⟨e, ?_, ?_⟩
  · have hdiff : ‖Y - X‖ ≤ 2 * δ := by
      have h := norm_sub_le (Y - 1) (X - 1)
      rw [show Y - 1 - (X - 1) = Y - X by ring] at h
      linarith
    rw [show e = (Y - X) / X by rfl, norm_div, div_le_iff₀ (norm_pos_iff.mpr hXne)]
    exact hdiff.trans (by nlinarith [norm_nonneg (X - 1)])
  · dsimp [e, X, Y]
    field_simp
    ring

private theorem prefix_in_coordinate (s : Data) (n j : ℕ)
    (h : DiskSpec.PlaneSphereUnivalentOn (ball s.center s.radius)
      (RatdefsSpec.ratIterate s.f j ∘ s.Y n))
    (homit : s.pole ∉ (RatdefsSpec.ratIterate s.f j ∘ s.Y n) '' ball s.center s.radius) :
    ∃ F : ℂ → ℂ, DiskSpec.UnivalentOn (ball s.center s.radius) F ∧
      ∀ z ∈ ball s.center s.radius,
        DiskSpec.sphereFinite (F z) =
          D12Complex.Mobius.mobiusMap s.coord (RatdefsSpec.ratIterate s.f j (s.Y n z)) := by
  let G := RatdefsSpec.ratIterate s.f j ∘ s.Y n
  let mob := D12Complex.Mobius.mobiusMap s.coord
  let F := D12Complex.finiteCoordinate ∘ mob ∘ G
  have hinj : Injective mob := (mobiusMap_bijective s.coord s.coord_regular).1
  have hfinite (z : ℂ) (hz : z ∈ ball s.center s.radius) :
      mob (G z) ≠ D12Complex.sphereInfty := by
    intro he
    exact homit ⟨z, hz, hinj (he.trans s.coord_pole.symm)⟩
  have hlift (z : ℂ) (hz : z ∈ ball s.center s.radius) :
      DiskSpec.sphereFinite (F z) = mob (G z) := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hfinite z hz)
    change D12Complex.sphereFinite w = mob (G z) at hw
    change D12Complex.sphereFinite (D12Complex.finiteCoordinate (mob (G z))) = _
    rw [← hw, D12Complex.finiteCoordinate_sphereFinite]
  refine ⟨F, ⟨⟨isOpen_ball, ?_⟩, ?_⟩, hlift⟩
  · intro z hz
    have hG := D12Complex.Reflection.planeSphereHolomorphicAt_comp
      ((D12Complex.Mobius.mobiusMap_holomorphic s.coord s.coord_regular).2 (G z) trivial)
      (h.1.2 z hz)
    exact ((D12Complex.planeSphereHolomorphicAt_iff_chart (mob ∘ G) z .finite
      (hfinite z hz)).mp hG).2.differentiableAt
  · intro a ha b hb he
    apply h.2 ha hb
    apply hinj
    rw [← hlift a ha, ← hlift b hb, he]

private theorem strict_return_at (s : Data) {n : ℕ} (hv : s.ValidAt n)
    {A R K B : ℝ} (hR : R = s.radius / 4) (hK : 1 ≤ K) (hB : 0 < B)
    (hgrowth : ∀ (F : ℂ → ℂ) (a : ℂ),
      DiskSpec.UnivalentOn (ball a R) F →
      ∀ z ∈ closedBall a ((1 / 2 : ℝ) * R),
        ‖F z - F a‖ ≤ K * ‖deriv F a‖ * ‖z - a‖)
    (hquot : ∀ (F : ℂ → ℂ) (a : ℂ),
      DiskSpec.UnivalentOn (ball a R) F →
      ∀ z ∈ closedBall a (R / 2), z ≠ a →
        ‖((F z - F a) / (z - a)) / deriv F a - 1‖ ≤ B * (‖z - a‖ / R))
    (hnear : A * s.rho n ≤ R) (hσ : A * Real.sqrt (s.eps n) ≤ 1/4)
    (hstep : 2 * ‖s.Dh n‖ ≤ R / 2) (hδ : (2 * B / R) * ‖s.Dh n‖ ≤ 1/4)
    {j : ℕ} (hj : j < s.h n) {a b : ℂ}
    (ha : a ∈ s.dom n j) (hab : s.M n j a = b)
    (habnear : ‖a - s.z₀ n‖ + ‖b - s.z₀ n‖ ≤ A * s.rho n) :
    let r := R / (16 * K)
    s.H n a ≠ a ∧
    (∃ e : ℂ, ‖e‖ ≤ (8 * B / R) * ‖s.Dh n‖ ∧
      deriv (s.M n j) a = (s.H n b - b) / (s.H n a - a) * (1 + e)) ∧
    ‖deriv (s.M n j) a - 1‖ ≤
      2 * (s.eps n * ‖b - a‖ / ‖s.Dh n‖) + (16 * B / R) * ‖s.Dh n‖ ∧
    ball a (r/2) ⊆ s.dom n j ∧ DiskSpec.HolomorphicOn (ball a (r/2)) (s.M n j) ∧
    ∀ z ∈ ball a (r/2), ‖iteratedDeriv 2 (s.M n j) z‖ ≤ 2 * R / (r/4)^2 := by
  dsimp only
  let T := ‖s.Dh n‖
  let u := s.H n a - a
  let v := s.H n b - b
  have hr : 0 < R := by rw [hR]; exact div_pos s.radius_pos (by norm_num)
  obtain ⟨he, _, _, _, hscale⟩ := scale_bounds hv
  obtain ⟨hz, hY, hmin, ⟨W, hDW, hWH, hH⟩, hprefix, hd, hdT⟩ := hv
  have hT : 0 < T := hd.trans_le hdT
  have hzD : s.z₀ n ∈ s.D := mem_closedBall.mpr (by
    linarith [mem_ball.mp hz, s.radius_pos])
  have hlocal (z : ℂ) (hz' : ‖z - s.z₀ n‖ ≤ A * s.rho n) :
      ball z R ⊆ ball s.center s.radius := by
    intro w hw
    refine ball_inside (x := z) ?_ hw
    have h := dist_triangle z (s.z₀ n) s.center
    rw [dist_eq_norm z (s.z₀ n)] at h
    linarith [mem_ball.mp hz, hz'.trans hnear]
  have haN : ‖a - s.z₀ n‖ ≤ A * s.rho n := by linarith [norm_nonneg (b - s.z₀ n)]
  have hbN : ‖b - s.z₀ n‖ ≤ A * s.rho n := by linarith [norm_nonneg (a - s.z₀ n)]
  have haB := hlocal a haN
  have hbB := hlocal b hbN
  have haI := haB (mem_ball_self hr)
  have hbI := hbB (mem_ball_self hr)
  have hvAt : s.ValidAt n := ⟨hz, hY, hmin, ⟨W, hDW, hWH, hH⟩, hprefix, hd, hdT⟩
  have hincr (z : ℂ) (hzd : z ∈ s.D) (hzn : ‖z - s.z₀ n‖ ≤ A * s.rho n) :
      ‖(s.H n z - z) - s.Dh n‖ ≤ T / 4 := by
    have h := displacement_lipschitz hvAt z hzd _ hzD
    change ‖(s.H n z - z) - s.Dh n‖ ≤ _ at h
    calc
      _ ≤ s.eps n * ‖z - s.z₀ n‖ := h
      _ ≤ s.eps n * (A * s.rho n) := mul_le_mul_of_nonneg_left hzn he.le
      _ = (A * Real.sqrt (s.eps n)) * ‖s.d n‖ := by rw [← mul_left_comm, hscale, mul_assoc]
      _ ≤ T / 4 := by nlinarith [mul_le_mul_of_nonneg_right hσ hd.le, hdT]
  have huv (x : ℂ) (hx : ‖x - s.Dh n‖ ≤ T/4) : T/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*T := by
    have h₁ := norm_sub_norm_le x (s.Dh n)
    have h₂ := norm_sub_norm_le (s.Dh n) x
    rw [norm_sub_rev] at h₂
    change ‖x‖ - T ≤ _ at h₁
    change T - ‖x‖ ≤ _ at h₂
    constructor <;> linarith
  have hu := huv u (hincr a (ball_subset_closedBall haI) haN)
  have hv' := huv v (hincr b (ball_subset_closedBall hbI) hbN)
  have hune : u ≠ 0 := norm_pos_iff.mp (by linarith [hu.1])
  have hvne : v ≠ 0 := norm_pos_iff.mp (by linarith [hv'.1])
  have hau : s.H n a ∈ closedBall a (R / 2) := mem_closedBall.mpr (by
    rw [dist_eq_norm]; exact hu.2.trans hstep)
  have hbv : s.H n b ∈ closedBall b (R / 2) := mem_closedBall.mpr (by
    rw [dist_eq_norm]; exact hv'.2.trans hstep)
  have hHA := haB (closedBall_subset_ball (by linarith) hau)
  have hHB := hbB (closedBall_subset_ball (by linarith) hbv)
  have hhd : 0 < s.h n := Nat.zero_lt_of_lt hj
  obtain ⟨P, hP, hPl⟩ :=
    prefix_in_coordinate s n 0 (hprefix 0 hhd).1 (hprefix 0 hhd).2
  obtain ⟨Q, hQ, hQl⟩ :=
    prefix_in_coordinate s n j (hprefix j hj).1 (hprefix j hj).2
  have hPlift z (hz : z ∈ ball s.center s.radius) :
      DiskSpec.sphereFinite (P z) = D12Complex.Mobius.mobiusMap s.coord (s.Y n z) := by
    simpa [RatdefsSpec.ratIterate] using hPl z hz
  have hQbound : DiskSpec.UnivalentOn (ball a R) Q :=
    ⟨⟨isOpen_ball, fun z hz => hQ.1.2 z (haB hz)⟩, hQ.2.mono haB⟩
  have hPbound : DiskSpec.UnivalentOn (ball b R) P :=
    ⟨⟨isOpen_ball, fun z hz => hP.1.2 z (hbB hz)⟩, hP.2.mono hbB⟩
  have hbase : Q a = P b := by
    apply D12Complex.sphereFinite_injective
    change DiskSpec.sphereFinite (Q a) = DiskSpec.sphereFinite (P b)
    rw [hQl a haI, hPlift b hbI, ← hab, return_eq s n j ha]
  have hcomm : Q (s.H n a) = P (s.H n b) := by
    apply D12Complex.sphereFinite_injective
    change DiskSpec.sphereFinite (Q (s.H n a)) = DiskSpec.sphereFinite (P (s.H n b))
    have haH := return_eq s n (s.h n) (hWH (hDW (ball_subset_closedBall haI)))
    have hbH := return_eq s n (s.h n) (hWH (hDW (ball_subset_closedBall hbI)))
    have haj := return_eq s n j ha
    change s.Y n (s.H n a) = _ at haH
    change s.Y n (s.H n b) = _ at hbH
    rw [hQl _ hHA, hPlift _ hHB, haH, hbH, ← hab, haj]
    congr 1
    change (s.f.val^[j]) ((s.f.val^[s.h n]) (s.Y n a)) = (s.f.val^[s.h n]) ((s.f.val^[j]) (s.Y n a))
    rw [← Function.iterate_add_apply, Nat.add_comm j, Function.iterate_add_apply]
  have hne {F : ℂ → ℂ} {z : ℂ} (hF : DiskSpec.UnivalentOn (ball z R) F) :
      deriv F z ≠ 0 :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero _ _
      ⟨⟨z, mem_ball_self hr⟩, isOpen_ball, (convex_ball z R).isPreconnected⟩
      hF.1 hF.2 _ (mem_ball_self hr)
  let δ := (2 * B / R) * T
  have hδnon : 0 ≤ δ := by dsimp [δ]; positivity
  have hQerr : ‖((Q (s.H n a) - Q a) / u) / deriv Q a - 1‖ ≤ δ :=
    (hquot Q a hQbound _ hau (sub_ne_zero.mp hune)).trans (by
      change B * (‖u‖ / R) ≤ (2 * B / R) * T
      rw [show (2 * B / R) * T = B * ((2 * T) / R) by ring]
      gcongr
      exact hu.2)
  have hPerr : ‖((Q (s.H n a) - Q a) / v) / deriv P b - 1‖ ≤ δ := by
    rw [hbase, hcomm]
    exact (hquot P b hPbound _ hbv (sub_ne_zero.mp hvne)).trans (by
      change B * (‖v‖ / R) ≤ (2 * B / R) * T
      rw [show (2 * B / R) * T = B * ((2 * T) / R) by ring]
      gcongr
      exact hv'.2)
  obtain ⟨e, heB, her⟩ := secant_algebra (hne hQbound) (hne hPbound) hune hvne hδ hQerr hPerr
  have hfact : ‖1 + e‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) e
    rw [norm_one] at h
    linarith
  have hdiff : ‖v / u - 1‖ ≤ 2 * (s.eps n * ‖b - a‖ / T) := by
    rw [show v / u - 1 = (v - u) / u by field_simp, norm_div]
    have h := displacement_lipschitz hvAt b (ball_subset_closedBall hbI)
      a (ball_subset_closedBall haI)
    calc
      _ ≤ (s.eps n * ‖b - a‖) / (T / 2) :=
        div_le_div₀ (by positivity) h (by positivity) hu.1
      _ = _ := by ring
  have hratio : ‖v/u‖ ≤ 2 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hune)]
    have h₁ := norm_sub_norm_le v (s.Dh n)
    have h₂ := norm_sub_norm_le (s.Dh n) u
    rw [norm_sub_rev (s.Dh n) u] at h₂
    change ‖v‖ - T ≤ _ at h₁
    change T - ‖u‖ ≤ _ at h₂
    have h₃ : ‖v - s.Dh n‖ ≤ T / 4 := hincr b (ball_subset_closedBall hbI) hbN
    have h₄ : ‖u - s.Dh n‖ ≤ T / 4 := hincr a (ball_subset_closedBall haI) haN
    linarith
  have hderratio : ‖deriv Q a‖ ≤ 4 * ‖deriv P b‖ := by
    have h := mul_le_mul hratio hfact (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← norm_mul, ← her, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hne hPbound))] at h
    norm_num at h
    exact h
  obtain ⟨hdom, hM, hMb, hder⟩ := short_return_neighborhood s n j hr hK
    (hgrowth Q a hQbound) haB hbB hPbound hQbound hY.2 hmin.2.1 hPlift hQl hbase hderratio
  rw [her] at hder
  let r := R / (16 * K)
  have hr' : 0 < r := div_pos hr (by linarith)
  have hsub : ball a (r/2) ⊆ ball a r := ball_subset_ball (by linarith)
  refine ⟨sub_ne_zero.mp hune, ⟨e, ?_, hder⟩, ?_, hsub.trans hdom,
    ⟨isOpen_ball, fun z hz => hM.2 z (hsub hz)⟩, second_deriv_bound hr' hM hMb⟩
  · convert heB using 1
    ring
  · rw [hder, show v / u * (1 + e) - 1 = (v/u - 1) + v/u * e by ring]
    calc
      _ ≤ ‖v/u - 1‖ + ‖v/u‖ * ‖e‖ := by simpa [norm_mul] using norm_add_le (v/u - 1) (v/u * e)
      _ ≤ 2 * (s.eps n * ‖b - a‖ / T) + 2 * (4 * δ) := by gcongr
      _ = _ := by dsimp [δ, T]; ring

private theorem scale_limits (s : Data) (hv : s.Valid) :
    Tendsto (fun n => Real.sqrt (s.eps n)) s.l (𝓝 0) ∧
    Tendsto s.rho s.l (𝓝 0) ∧ Tendsto (fun n => ‖s.Dh n‖) s.l (𝓝 0) := by
  have hS : Tendsto (fun n => Real.sqrt (s.eps n)) s.l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hv.2)
  refine ⟨hS, ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => s.eps n * Real.sqrt (s.eps n)) s.l (𝓝 0) by
        simpa using hv.2.mul hS)
    · exact hv.1.mono (fun _ h => (scale_bounds h).2.2.1.le)
    · exact hv.1.mono (fun _ h => (scale_bounds h).2.2.2.1)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => (s.eps n)^2) s.l (𝓝 0) by simpa using hv.2.pow 2)
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · exact hv.1.mono (fun _ h => (scale_bounds h).2.1)

private theorem eventually_strict_return (s : Data) (hv : s.Valid) (A : ℝ) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in s.l,
      ∀ (j : ℕ) (a b : ℂ), j < s.h n → a ∈ s.dom n j → s.M n j a = b →
        ‖a - s.z₀ n‖ + ‖b - s.z₀ n‖ ≤ A * s.rho n →
        s.H n a ≠ a ∧
        (∃ e : ℂ, ‖e‖ ≤ C * ‖s.Dh n‖ ∧
          deriv (s.M n j) a = (s.H n b - b) / (s.H n a - a) * (1 + e)) ∧
        ‖deriv (s.M n j) a - 1‖ ≤
          2 * (s.eps n * ‖b - a‖ / ‖s.Dh n‖) + C * ‖s.Dh n‖ ∧
        ball a r ⊆ s.dom n j ∧ DiskSpec.HolomorphicOn (ball a r) (s.M n j) ∧
        ∀ z ∈ ball a r, ‖iteratedDeriv 2 (s.M n j) z‖ ≤ C := by
  let R := s.radius / 4
  have hR : 0 < R := div_pos s.radius_pos (by norm_num)
  obtain ⟨K, hK, htwo⟩ := koebeTwoPoint (1/2) (by norm_num) (by norm_num)
  obtain ⟨B, hB, hquot⟩ := koebeHalfDiskQuotients
  let q := R / (16*K)
  let C := max (16*B/R) (2*R/(q/4)^2)
  have hq : 0 < q := div_pos hR (by linarith)
  have hC : 0 < C := (show 0 < 16*B/R by positivity).trans_le (le_max_left ..)
  obtain ⟨hS, hρ, hD⟩ := scale_limits s hv
  have hnear : ∀ᶠ n in s.l, A * s.rho n < R :=
    (show Tendsto (fun n => A * s.rho n) s.l (𝓝 0) by
      simpa using tendsto_const_nhds.mul hρ).eventually_lt_const hR
  have hσ : ∀ᶠ n in s.l, A * Real.sqrt (s.eps n) < 1/4 :=
    (show Tendsto (fun n => A * Real.sqrt (s.eps n)) s.l (𝓝 0) by
      simpa using tendsto_const_nhds.mul hS).eventually_lt_const (by norm_num)
  have hstep : ∀ᶠ n in s.l, 2 * ‖s.Dh n‖ < R / 2 :=
    (show Tendsto (fun n => 2 * ‖s.Dh n‖) s.l (𝓝 0) by
      simpa using tendsto_const_nhds.mul hD).eventually_lt_const (by positivity)
  have hδ : ∀ᶠ n in s.l, (2*B/R) * ‖s.Dh n‖ < 1 / 4 :=
    (show Tendsto (fun n => (2*B/R) * ‖s.Dh n‖) s.l (𝓝 0) by
      simpa using tendsto_const_nhds.mul hD).eventually_lt_const (by norm_num)
  refine ⟨q/2, by positivity, C, hC, ?_⟩
  filter_upwards [hv.1, hnear, hσ, hstep, hδ] with n hn hnnear hnσ hnstep hnδ
  intro j a b hj ha hab habnear
  have hgrowth (F : ℂ → ℂ) (x : ℂ) (hF : DiskSpec.UnivalentOn (ball x R) F)
      (z : ℂ) (hz : z ∈ closedBall x ((1/2:ℝ)*R)) :
      ‖F z - F x‖ ≤ K * ‖deriv F x‖ * ‖z - x‖ := by
    have hx : x ∈ closedBall x ((1/2:ℝ)*R) := mem_closedBall_self (by positivity)
    simpa [mul_comm K] using (htwo F x R hR hF z hz x hx).2.2.2
  have hcquot (F : ℂ → ℂ) (x : ℂ) (hF : DiskSpec.UnivalentOn (ball x R) F)
      (z : ℂ) (hz : z ∈ closedBall x (R/2)) (hne : z ≠ x) :
      ‖((F z - F x) / (z - x)) / deriv F x - 1‖ ≤ B * (‖z - x‖ / R) :=
    (hquot F x R hR hF z hz x (mem_closedBall_self (by positivity))).2 hne
  obtain ⟨hne, ⟨e, he, her⟩, hder, hdom, hM, hM''⟩ :=
    strict_return_at s hn rfl hK hB hgrowth hcquot hnnear.le hnσ.le hnstep.le hnδ.le hj ha hab habnear
  have hC₁ : 16 * B / R ≤ C := le_max_left ..
  have hC₂ : 8 * B / R ≤ C :=
    (div_le_div_of_nonneg_right (by linarith : 8 * B ≤ 16 * B) hR.le).trans hC₁
  exact ⟨hne, ⟨e, he.trans (mul_le_mul_of_nonneg_right hC₂ (norm_nonneg _)), her⟩,
    hder.trans (add_le_add_right (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _)) _),
    hdom, hM, fun z hz => (hM'' z hz).trans (le_max_right ..)⟩

private theorem sqrt_ge_self {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : x ≤ Real.sqrt x := by
  have hy : Real.sqrt x ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hx'⟩)
  calc
    x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
    _ ≤ Real.sqrt x := mul_le_of_le_one_right (Real.sqrt_nonneg _) hy

theorem shortReturnSecants : RtSecantsSpec.shortReturnSecants_type := by
  intro s hv A hA
  obtain ⟨r, hr, C, hC, h⟩ := eventually_strict_return s hv A
  refine ⟨r, hr, C + 2*A, by positivity, ?_⟩
  have he := hv.2.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hv.1, h, he] with n hn hret hsmall
  intro j a b _ hj _ ha hab habnear
  obtain ⟨hne, ⟨e, he, her⟩, hder, hdom, hM, hM₂⟩ := hret j a b hj ha hab habnear
  have hT : 0 < ‖s.Dh n‖ := hn.2.2.2.2.2.1.trans_le hn.2.2.2.2.2.2
  obtain ⟨hep, hD, _, _, hscale⟩ := scale_bounds hn
  have hε : s.eps n ≤ Real.sqrt (s.eps n) := sqrt_ge_self hep.le hsmall.le
  have hD' : ‖s.Dh n‖ ≤ Real.sqrt (s.eps n) :=
    hD.trans ((by nlinarith : s.eps n ^ 2 ≤ s.eps n).trans hε)
  have hnorm : ‖b-a‖ ≤ A * s.rho n := by
    have ht := dist_triangle b (s.z₀ n) a
    simpa only [dist_eq_norm, norm_sub_rev (s.z₀ n) a, add_comm ‖b - s.z₀ n‖] using ht.trans
      (show dist b (s.z₀ n) + dist (s.z₀ n) a ≤ A * s.rho n by
        simpa [dist_eq_norm, norm_sub_rev (s.z₀ n) a, add_comm] using habnear)
  have hterm : s.eps n * ‖b-a‖ / ‖s.Dh n‖ ≤ A * Real.sqrt (s.eps n) := by
    apply (div_le_iff₀ hT).2
    calc
      _ ≤ s.eps n * (A * s.rho n) := by gcongr
      _ = (A * Real.sqrt (s.eps n)) * ‖s.d n‖ := by rw [← mul_left_comm, hscale, mul_assoc]
      _ ≤ _ := by gcongr; exact hn.2.2.2.2.2.2
  refine ⟨hne, ⟨e, he.trans ?_, her⟩, hder.trans ?_, hdom, hM, fun z hz => (hM₂ z hz).trans ?_⟩
  · gcongr
    linarith
  · calc
      _ ≤ 2 * (A * Real.sqrt (s.eps n)) + C * Real.sqrt (s.eps n) :=
        add_le_add (mul_le_mul_of_nonneg_left hterm (by norm_num))
          (mul_le_mul_of_nonneg_left hD' hC.le)
      _ = _ := by ring
  · linarith

theorem minimizingReturnDerivatives : RtSecantsSpec.minimizingReturnDerivatives_type := by
  intro s hv
  obtain ⟨r, hr, C, hC, hret⟩ := eventually_strict_return s hv 1
  let R := s.radius / 4
  let r' := min r (R/2)
  let C' := max (C+2) (2 * (2*R) / (R/4)^2)
  have hR : 0 < R := div_pos s.radius_pos (by norm_num)
  have hr' : 0 < r' := lt_min hr (by positivity)
  have hC' : 0 < C' := (show 0 < C+2 by positivity).trans_le (le_max_left ..)
  refine ⟨r', hr', C', hC', ?_⟩
  have he := hv.2.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hv.1, hret, he] with n hn hs hsmall
  have hvalid := hn
  obtain ⟨hz, hY, hmin, ⟨W, hDW, hWH, hH⟩, _, hd, hdT⟩ := hn
  obtain ⟨hep, hD, hρp, _, _⟩ := scale_bounds hvalid
  have hT : 0 < ‖s.Dh n‖ := hd.trans_le hdT
  have hp : s.p n ≤ s.h n := hmin.2.2.1.2.1
  have hzD : s.z₀ n ∈ s.D := mem_closedBall.mpr (by
    linarith [mem_ball.mp hz, s.radius_pos])
  have hC₁ : C + 2 ≤ C' := le_max_left ..
  by_cases hh : s.p n = s.h n
  · have hSB : ball (s.z₀ n) R ⊆ s.D := by
      intro z h
      apply ball_subset_closedBall
      exact ball_inside (x := s.z₀ n) (by dsimp [R]; linarith [mem_ball.mp hz, s.radius_pos]) h
    have hMR : DiskSpec.HolomorphicOn (ball (s.z₀ n) R) (s.H n) :=
      ⟨isOpen_ball, fun z hz => hH.2 _ (hDW (hSB hz))⟩
    have hnorm (z : ℂ) (hz' : z ∈ ball (s.z₀ n) R) : ‖s.H n z - s.H n (s.z₀ n)‖ ≤ 2*R := by
      have he := displacement_lipschitz hvalid z (hSB hz') _ hzD
      have h := norm_add_le ((s.H n z-z) - (s.H n (s.z₀ n)-s.z₀ n)) (z-s.z₀ n)
      rw [show (s.H n z-z) - (s.H n (s.z₀ n)-s.z₀ n) + (z-s.z₀ n) =
        s.H n z - s.H n (s.z₀ n) by ring] at h
      have hz'' : ‖z - s.z₀ n‖ < R := by simpa [dist_eq_norm] using mem_ball.mp hz'
      nlinarith [mul_le_of_le_one_left (norm_nonneg (z-s.z₀ n)) hsmall.le]
    have hS : ball (s.z₀ n) r' ⊆ ball (s.z₀ n) (R/2) :=
      ball_subset_ball (min_le_right ..)
    have hSR := hS.trans (ball_subset_ball (show R/2 ≤ R by linarith))
    rw [hh]
    exact ⟨(deriv_return_bound hvalid _ hzD).trans (by
      conv_lhs => rw [← one_mul (s.eps n)]
      gcongr
      linarith), hSR.trans (hSB.trans (hDW.trans hWH)),
      ⟨isOpen_ball, fun z hz => hMR.2 z (hSR hz)⟩,
      fun z hz => (second_deriv_bound hR hMR hnorm z (hS hz)).trans (le_max_right ..)⟩
  · have hin : s.z₀ n ∈ s.dom n (s.p n) :=
      ⟨hmin.1, image_mono hmin.2.1 hmin.2.2.1.2.2⟩
    let b := s.M n (s.p n) (s.z₀ n)
    have hnear : ‖s.z₀ n - s.z₀ n‖ + ‖b - s.z₀ n‖ ≤ 1 * s.rho n := by
      have hσ : Real.sqrt (s.eps n) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hsmall.le⟩
      have hσ' := Real.sqrt_pos.2 hep
      simp only [sub_self, norm_zero, zero_add, one_mul]
      change ‖s.d n‖ ≤ ‖s.d n‖ / Real.sqrt (s.eps n)
      exact (le_div_iff₀ hσ').2 (mul_le_of_le_one_right hd.le hσ)
    obtain ⟨_, _, hder, hdom, hM, hM₂⟩ :=
      hs (s.p n) (s.z₀ n) b (lt_of_le_of_ne hp hh) hin rfl hnear
    have hsub : ball (s.z₀ n) r' ⊆ ball (s.z₀ n) r := ball_subset_ball (min_le_left ..)
    have hterm : s.eps n * ‖b-s.z₀ n‖ / ‖s.Dh n‖ ≤ s.eps n := by
      exact (div_le_iff₀ hT).2 (mul_le_mul_of_nonneg_left hdT hep.le)
    have hDε : ‖s.Dh n‖ ≤ s.eps n := hD.trans (by nlinarith)
    refine ⟨hder.trans ?_, hsub.trans hdom, ⟨isOpen_ball, fun z hz => hM.2 z (hsub hz)⟩,
      fun z hz => (hM₂ z (hsub hz)).trans (by linarith)⟩
    calc
      _ ≤ 2 * s.eps n + C * s.eps n := add_le_add (by gcongr) (by gcongr)
      _ = (C+2) * s.eps n := by ring
      _ ≤ _ := by gcongr

private theorem first_order_remainder {F : ℂ → ℂ} {x y : ℂ} {r C : ℝ}
    (hC : 0 ≤ C) (hy : y ∈ ball x r)
    (hF : DiskSpec.HolomorphicOn (ball x r) F)
    (hsecond : ∀ z ∈ ball x r, ‖iteratedDeriv 2 F z‖ ≤ C) :
    ‖F y - F x - deriv F x * (y-x)‖ ≤ C * ‖y-x‖^2 := by
  let S := closedBall x (dist y x)
  have hsub : S ⊆ ball x r := closedBall_subset_ball (mem_ball.mp hy)
  have hxS : x ∈ S := mem_closedBall_self dist_nonneg
  have hyS : y ∈ S := mem_closedBall.mpr le_rfl
  have hdiff : DifferentiableOn ℂ F (ball x r) :=
    fun z hz => (hF.2 z hz).differentiableWithinAt
  have hder (z : ℂ) (hz : z ∈ S) : ‖deriv F z - deriv F x‖ ≤ C * dist y x := by
    have h := (convex_closedBall x (dist y x)).norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℂ) (f := deriv F) (C := C)
        (fun w hw => (hdiff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (hsub hw)))
        (fun w hw => by rw [← deriv_two_eq F]; exact hsecond w (hsub hw)) hxS hz
    exact h.trans (mul_le_mul_of_nonneg_left (by
      rw [← dist_eq_norm]; exact mem_closedBall.mp hz) hC)
  let G := fun z : ℂ => F z - deriv F x * (z-x)
  have hG (z : ℂ) (hz : z ∈ S) : HasDerivAt G (deriv F z - deriv F x) z := by
    have h := (hF.2 z (hsub hz)).hasDerivAt.sub (((hasDerivAt_id z).sub_const x).const_mul (deriv F x))
    change HasDerivAt (F - fun w => deriv F x * (w-x)) _ _
    rw [mul_one] at h
    exact h
  have h := (convex_closedBall x (dist y x)).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) (f := G) (C := C * dist y x)
    (fun z hz => (hG z hz).differentiableAt)
    (fun z hz => by rw [(hG z hz).deriv]; exact hder z hz) hxS hyS
  rw [dist_eq_norm, mul_assoc, ← pow_two,
    show G y - G x = F y - F x - deriv F x * (y-x) by dsimp [G]; ring] at h
  exact h

theorem minimizingReturnZoom : RtSecantsSpec.minimizingReturnZoom_type := by
  intro s hv v hvlim
  obtain ⟨r, hr, C, hC, hret⟩ := minimizingReturnDerivatives s hv
  obtain ⟨hσ, hρ, _⟩ := scale_limits s hv
  have hbox (K : Set ℂ) (hK : IsCompact K) :
      ∃ B > (0 : ℝ), (∀ u ∈ K, ‖u‖ ≤ B) ∧
        ∀ᶠ n in s.l, ∀ u ∈ K, s.z₀ n + (s.rho n : ℂ)*u ∈ ball (s.z₀ n) r := by
    obtain ⟨B, hB, hb⟩ := hK.isBounded.exists_pos_norm_le
    refine ⟨B, hB, hb, ?_⟩
    have hsmall : ∀ᶠ n in s.l, s.rho n * B < r :=
      (show Tendsto (fun n => s.rho n * B) s.l (𝓝 0) by
        simpa using hρ.mul tendsto_const_nhds).eventually_lt_const hr
    filter_upwards [hv.1, hsmall] with n hn hnb
    intro u hu
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (scale_bounds hn).2.2.1.le]
    exact (mul_le_mul_of_nonneg_left (hb u hu) (scale_bounds hn).2.2.1.le).trans_lt hnb
  constructor
  · intro K hK _
    obtain ⟨B, _, _, hbox⟩ := hbox K hK
    filter_upwards [hbox, hret] with n hn hret
    exact fun u hu => hret.2.1 (hn u hu)
  · intro K hK _ η hη
    obtain ⟨B, hB, hb, hbox⟩ := hbox K hK
    have hsmall : ∀ᶠ n in s.l,
        C * Real.sqrt (s.eps n) * B + C * s.eps n * B^2 < η/2 :=
      (show Tendsto (fun n => C * Real.sqrt (s.eps n) * B + C * s.eps n * B^2) s.l (𝓝 0) by
        simpa using ((tendsto_const_nhds.mul hσ).mul tendsto_const_nhds).add
          ((tendsto_const_nhds.mul hv.2).mul tendsto_const_nhds)).eventually_lt_const (by positivity)
    have hvnear := (Metric.tendsto_nhds.mp hvlim) (η/2) (by positivity)
    filter_upwards [hret, hv.1, hbox, hsmall, hvnear] with n hn hvalid hbox hnsmall hvn
    intro u hu
    obtain ⟨hder, _, hF, hF₂⟩ := hn
    obtain ⟨heps, _, hρpos, hρle, _⟩ := scale_bounds hvalid
    let x := s.z₀ n
    let F := s.M n (s.p n)
    let σ := Real.sqrt (s.eps n)
    let ρ := s.rho n
    let y := x + (ρ : ℂ)*u
    have hσp : 0 < σ := Real.sqrt_pos.2 heps
    have hσρ : ρ * σ = ‖s.d n‖ := (div_mul_cancel₀ _ hσp.ne')
    have hσsq : σ * σ = s.eps n := Real.mul_self_sqrt heps.le
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
    have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσp.ne'
    have hρσc : (ρ : ℂ) * (σ : ℂ) = (‖s.d n‖ : ℂ) := by exact_mod_cast hσρ
    have hdiff : y - x = (ρ : ℂ) * u := by dsimp [y]; ring
    have hnorm : ‖y-x‖ ≤ ρ * B := by
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
      exact mul_le_mul_of_nonneg_left (hb u hu) hρpos.le
    have hFbound := first_order_remainder hC.le (hbox u hu) hF hF₂
    have hrem : ‖F y - F x - (y-x)‖ ≤ (C * σ * B + C * s.eps n * B^2) * (ρ * σ) := calc
      _ = ‖(F y - F x - deriv F x * (y-x)) + (deriv F x - 1) * (y-x)‖ := by congr 1; ring
      _ ≤ C * ‖y-x‖^2 + (C * s.eps n) * ‖y-x‖ := by
        refine (norm_add_le _ _).trans (add_le_add hFbound ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hder (norm_nonneg _)
      _ ≤ C * (ρ * B)^2 + (C * s.eps n) * (ρ * B) := by gcongr
      _ = (C * (ρ * B^2) + C * (s.eps n * B)) * ρ := by ring
      _ ≤ (C * ((s.eps n * σ) * B^2) + C * (s.eps n * B)) * ρ := by
        gcongr
      _ = _ := by rw [← hσsq]; ring
    have halg :
        ((F y - x) / (ρ : ℂ) - u) / (σ : ℂ) - s.d n / (‖s.d n‖ : ℂ) =
          (F y - F x - (y-x)) / ((ρ : ℂ) * (σ : ℂ)) := by
      rw [← hρσc, hdiff, show s.d n = F x - x by rfl]
      field_simp
      ring
    change dist (((F y-x)/(ρ : ℂ)-u)/(σ : ℂ)) v < η
    have hdist : dist (((F y-x)/(ρ : ℂ)-u)/(σ : ℂ)) (s.d n / (‖s.d n‖ : ℂ)) < η/2 := by
      rw [dist_eq_norm, halg, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hρpos.le, Real.norm_of_nonneg hσp.le]
      exact ((div_le_iff₀ (mul_pos hρpos hσp)).2 hrem).trans_lt hnsmall
    calc
      _ ≤ _ := dist_triangle _ (s.d n / (‖s.d n‖ : ℂ)) v
      _ < η/2 + η/2 := add_lt_add hdist hvn
      _ = η := by ring

end YeChenII
