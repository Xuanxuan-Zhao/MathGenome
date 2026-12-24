import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CFibonacci
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open Filter Set
open scoped Topology Function

namespace YeChenExp

private noncomputable def golden : ℝ := (Real.sqrt 5 - 1) / 2

private lemma golden_sq : golden ^ 2 = 1 - golden := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold golden
  nlinarith

private lemma golden_bounds : 0 < golden ∧ golden < 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  unfold golden
  constructor <;> nlinarith

private lemma fib_error (n : ℕ) :
    (Nat.fib (n+1) : ℝ) * golden - Nat.fib n = (-golden)^n * golden := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by omega, Nat.fib_add_two, Nat.cast_add, pow_succ]
    have h : golden ^ 2 + golden - 1 = 0 := by linarith [golden_sq]
    linear_combination -golden * ih + (Nat.fib (n+1) : ℝ) * h

private lemma fib_determinant (n : ℕ) :
    (Nat.fib (n+1) : ℤ)^2 - (Nat.fib (n+2) : ℤ) * Nat.fib n = (-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
      show Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) from Nat.fib_add_two,
      Nat.cast_add, pow_succ (-1 : ℤ) n, ← ih]
    have h : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by
      exact_mod_cast Nat.fib_add_two (n := n)
    rw [h]
    ring

private lemma odd_fib_identities {k : ℕ} (hk : Odd k) :
    (Nat.fib k : ℝ) * golden - Nat.fib (k-1) = golden^k ∧
    (Nat.fib (k+1) : ℝ) * golden - Nat.fib k = -golden^(k+1) ∧
    (Nat.fib k : ℤ)^2 - (Nat.fib (k+1) : ℤ) * Nat.fib (k-1) = 1 := by
  obtain ⟨j, rfl⟩ := hk
  rw [show 2*j+1-1 = 2*j by omega]
  have hp : (-golden)^(2*j) = golden^(2*j) := by simp [pow_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [fib_error, hp, pow_succ]
  · rw [fib_error, pow_succ (-golden), hp]
    rw [show 2*j+1+1 = (2*j+1)+1 by omega, pow_succ golden (2*j+1), pow_succ golden (2*j)]
    ring
  · rw [show 2*j+1+1 = 2*j+2 by omega, fib_determinant]
    simp [pow_mul]

private noncomputable def quadratic (e : ℝ) (z : ℂ) : ℂ := z + (e : ℂ) * z^2

private noncomputable def tau : ℂ := ((2 * Real.pi : ℝ) : ℂ)

private noncomputable def rotation (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (tau * (θ : ℂ) * Complex.I) * z

private noncomputable def modelChart (s e : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (tau * ((s : ℂ) * quadratic e z))

private lemma tau_ne_zero : tau ≠ 0 := by
  unfold tau
  exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)

private lemma quadratic_differentiable (e : ℝ) : Differentiable ℂ (quadratic e) := by
  unfold quadratic
  fun_prop

private lemma chart_differentiable (s e : ℝ) : Differentiable ℂ (modelChart s e) := by
  unfold modelChart quadratic
  fun_prop

private lemma chart_iterate (θ s e : ℝ) (t : ℕ) (z : ℂ) :
    (rotation θ)^[t] (modelChart s e z) =
      Complex.exp (tau * ((s : ℂ) * quadratic e z + (t : ℂ) * (θ : ℂ) * Complex.I)) := by
  induction t with
  | zero => simp [modelChart]
  | succ t ih =>
    rw [Function.iterate_succ_apply', rotation, ih, ← Complex.exp_add, Nat.cast_succ]
    congr 1
    ring

private lemma chart_overlap_iff (θ s e : ℝ) (u v : ℕ) (z w : ℂ) :
    (rotation θ)^[u] (modelChart s e z) = (rotation θ)^[v] (modelChart s e w) ↔
      ∃ r : ℤ, (s : ℂ) * (quadratic e z - quadratic e w) =
        (((v : ℂ) - (u : ℂ)) * (θ : ℂ) - (r : ℂ)) * Complex.I := by
  rw [chart_iterate, chart_iterate, Complex.exp_eq_exp_iff_exists_int]
  have ht : (2 : ℂ) * (Real.pi : ℂ) * Complex.I = tau * Complex.I := by
    simp [tau]
  simp only [ht]
  constructor
  · rintro ⟨r, h⟩
    refine ⟨-r, ?_⟩
    apply mul_left_cancel₀ tau_ne_zero
    push_cast
    linear_combination h
  · rintro ⟨r, h⟩
    refine ⟨-r, ?_⟩
    push_cast
    linear_combination tau * h

private lemma compact_norm_bound {K : Set ℂ} (hK : IsCompact K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ K, ‖z‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_norm.continuousOn
  exact ⟨max 1 R, le_max_left .., fun z hz =>
    (hR (mem_image_of_mem norm hz)).trans (le_max_right ..)⟩

private lemma quadratic_error (e : ℝ) (z : ℂ) :
    ‖quadratic e z - z‖ = ‖e‖ * ‖z‖^2 := by
  simp [quadratic, norm_pow]

private lemma quadratic_error_eventually {l : Filter ℕ} {e : ℕ → ℝ}
    (he : Tendsto e l (𝓝 0)) {R : ℝ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, ∀ z : ℂ, ‖z‖ ≤ R → ‖quadratic (e n) z - z‖ < δ := by
  have hR2 : 0 < R^2 := by positivity
  have hb := (Metric.tendsto_nhds.mp he) (δ / R^2) (div_pos hδ hR2)
  filter_upwards [hb] with n hn z hz
  rw [dist_zero_right, lt_div_iff₀ hR2] at hn
  rw [quadratic_error]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (norm_nonneg _)).trans_lt hn

private lemma quadratic_converges {l : Filter ℕ} {e : ℕ → ℝ}
    (he : Tendsto e l (𝓝 0)) :
    HolomorphicConvergesOn l (fun _ => univ) univ (fun n => quadratic (e n)) id := by
  refine ⟨⟨isOpen_univ, fun z _ => differentiableAt_id⟩,
    Eventually.of_forall (fun n => ⟨isOpen_univ, fun z _ => (quadratic_differentiable _ z)⟩), ?_⟩
  intro K hK _
  refine ⟨Eventually.of_forall fun _ => subset_univ _, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro δ hδ
  obtain ⟨R, hR, hKR⟩ := compact_norm_bound hK
  filter_upwards [quadratic_error_eventually he hR hδ] with n hn z hz
  simpa [dist_eq_norm, norm_sub_rev] using hn z (hKR z hz)

private lemma quadratic_norm_bound {e R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R)
    (he : ‖quadratic e z - z‖ < 1) : ‖quadratic e z‖ < R+1 := by
  calc
    ‖quadratic e z‖ = ‖(quadratic e z - z) + z‖ := by rw [sub_add_cancel]
    _ ≤ ‖quadratic e z - z‖ + ‖z‖ := norm_add_le _ _
    _ < R+1 := by linarith

private lemma eventual_chart_inj {l : Filter ℕ} {s e : ℕ → ℝ}
    (hs : Tendsto s l (𝓝 0)) (hspos : ∀ᶠ n in l, 0 < s n)
    (he : Tendsto e l (𝓝 0)) {K : Set ℂ} (hK : IsCompact K) :
    ∀ᶠ n in l, InjOn (modelChart (s n) (e n)) K := by
  obtain ⟨R, hR, hKR⟩ := compact_norm_bound hK
  have hRpos : 0 < 2*R := by linarith
  have hRp : 0 < 2*(R+1) := by linarith
  have hsmall := (tendsto_order.mp hs).2 (1 / (2*(R+1))) (by positivity)
  have hesmall := (Metric.tendsto_nhds.mp he) (1 / (2*R)) (by positivity)
  filter_upwards [hsmall, hspos, hesmall, quadratic_error_eventually he hR zero_lt_one]
    with n hn hnpos hne herr z hz w hw hEq
  change s n < 1 / (2*(R+1)) at hn
  rw [lt_div_iff₀ hRp] at hn
  rw [dist_zero_right, lt_div_iff₀ hRpos] at hne
  obtain ⟨r, hr⟩ := (chart_overlap_iff 0 (s n) (e n) 0 0 z w).mp
    (by simpa using hEq)
  have hnorm := congrArg norm hr
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnpos, Nat.cast_zero,
    sub_self, zero_mul, zero_sub, norm_neg, Complex.norm_I, mul_one,
    Complex.norm_intCast] at hnorm
  have hb : ‖quadratic (e n) z - quadratic (e n) w‖ ≤ 2*(R+1) :=
    (norm_sub_le _ _).trans (by
      linarith [quadratic_norm_bound (hKR z hz) (herr z (hKR z hz)),
        quadratic_norm_bound (hKR w hw) (herr w (hKR w hw))])
  have hrsmall : |(r : ℝ)| < 1 :=
    hnorm ▸ (mul_le_mul_of_nonneg_left hb hnpos.le).trans_lt hn
  have hr0 : r = 0 := by
    have hr' : (r.natAbs : ℝ) < 1 := by simpa [Int.natCast_natAbs, Int.cast_abs] using hrsmall
    have hr'' : r.natAbs < 1 := by exact_mod_cast hr'
    exact Int.natAbs_eq_zero.mp (by omega)
  have hsne : (s n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hP : quadratic (e n) z = quadratic (e n) w := by
    apply sub_eq_zero.mp
    have hzero : (s n : ℂ) * (quadratic (e n) z - quadratic (e n) w) = 0 := by
      rw [hr, hr0]
      simp
    exact (mul_eq_zero.mp hzero).resolve_left hsne
  have hfactor : (z-w) * (1 + (e n : ℂ) * (z+w)) = 0 := by
    unfold quadratic at hP
    linear_combination hP
  have hprod : ‖(e n : ℂ) * (z+w)‖ < 1 := by
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (by linarith [hKR z hz, hKR w hw])) (norm_nonneg _)).trans_lt hne
  have hfac : 1 + (e n : ℂ) * (z+w) ≠ 0 := by
    intro h
    have hh : (e n : ℂ) * (z+w) = -1 := by linear_combination h
    rw [hh, norm_neg, norm_one] at hprod
    exact (lt_irrefl _) hprod
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hfac)

private lemma rectangle_compact (a b c d : ℝ) :
    IsCompact (returnRectangle a b c d) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  · apply (Metric.isBounded_closedBall (x := (0 : ℂ))
      (r := max |a| |b| + max |c| |d|)).subset
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hz
    exact (Complex.norm_le_abs_re_add_abs_im z).trans
      (add_le_add (abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
        hb.trans ((le_abs_self b).trans (le_max_right ..))⟩)
      (abs_le.mpr ⟨by linarith [neg_abs_le c, le_max_left |c| |d|],
        hd.trans ((le_abs_self d).trans (le_max_right ..))⟩))

private lemma chart_family {l : Filter ℕ} {s e : ℕ → ℝ}
    (hs : Tendsto s l (𝓝 0)) (hspos : ∀ᶠ n in l, 0 < s n)
    (he : Tendsto e l (𝓝 0)) :
    ReturnChartFamily l (returnStrip univ) (fun n => modelChart (s n) (e n)) := by
  intro a b c d _
  obtain ⟨R, hR, hKR⟩ := compact_norm_bound (rectangle_compact a b c d)
  filter_upwards [eventual_chart_inj hs hspos he (isCompact_closedBall (0 : ℂ) (R+1))]
    with n hn
  refine ⟨Metric.ball 0 (R+1), ?_, ⟨Metric.isOpen_ball,
    fun z _ => chart_differentiable _ _ z⟩, hn.mono Metric.ball_subset_closedBall⟩
  intro z hz
  rw [Metric.mem_ball, dist_zero_right]
  linarith [hKR z hz]

private lemma mem_interior_square {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    z ∈ interior (returnRectangle (-R) R (-R) R) := by
  let A := Complex.re ⁻¹' Ioo (-R) R ∩ Complex.im ⁻¹' Ioo (-R) R
  have hA : IsOpen A :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
  have hsub : A ⊆ returnRectangle (-R) R (-R) R := fun _ hz =>
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  apply interior_maximal hsub hA
  exact ⟨abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz),
    abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt hz)⟩

private lemma return_converges {l : Filter ℕ} [l.NeBot] {θ d : ℝ} {s e : ℕ → ℝ}
    {t : ℕ → ℕ} (hs : Tendsto s l (𝓝 0)) (hspos : ∀ᶠ n in l, 0 < s n)
    (he : Tendsto e l (𝓝 0))
    (hshift : ∀ᶠ n in l, ∃ r : ℤ, (t n : ℝ) * θ - r = s n * d) :
    ReturnConverges l (returnStrip univ) (rotation θ)
      (fun n => modelChart (s n) (e n)) t d := by
  obtain ⟨V, g, G, _, _, hg, hG, hconv, _⟩ :=
    inverseOnCompacta l (fun _ => univ) univ (fun n => quadratic (e n)) id
      (quadratic_converges he) (fun _ _ _ _ h => h)
  have hguniv : g = id := funext fun z => hg.2.2.2.2.1 (mem_univ z)
  intro K hK _
  obtain ⟨A, hA, hKA⟩ := compact_norm_bound hK
  let c : ℂ := (d : ℂ) * Complex.I
  let R := A + ‖c‖ + 2
  let Q := returnRectangle (-(R+2)) (R+2) (-(R+2)) (R+2)
  let H := Metric.closedBall (0 : ℂ) R
  have hKR : K ⊆ interior Q := fun z hz =>
    mem_interior_square (by dsimp [R]; linarith [hKA z hz, norm_nonneg c])
  have htranslate (z : ℂ) (hz : z ∈ K) : ‖z+c‖ ≤ R-2 :=
    (norm_add_le _ _).trans (by dsimp [R]; linarith [hKA z hz])
  have hconvH := hconv.2.2 (isCompact_closedBall (0 : ℂ) R) (by simp)
  rw [hguniv] at hconvH
  have hnear (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in l, ∀ z ∈ K, ∃ w ∈ interior Q,
      modelChart (s n) (e n) w = (rotation θ)^[t n] (modelChart (s n) (e n) z) ∧
      dist (z+c) w < δ := by
    let η := min 1 (δ/2)
    have hη : 0 < η := lt_min zero_lt_one (by positivity)
    have hη1 : η ≤ 1 := min_le_left .. 
    have hηδ : η ≤ δ/2 := min_le_right ..
    filter_upwards [hG, hconvH.1, Metric.tendstoUniformlyOn_iff.mp hconvH.2 η hη,
      quadratic_error_eventually he hA hη, hshift] with n hn hsub huni herr hsh z hz
    let y := quadratic (e n) z + c
    have hzy : dist (z+c) y < η := by
      simpa [y, dist_eq_norm, norm_sub_rev] using herr z (hKA z hz)
    have hy : y ∈ H := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hh : ‖y‖ ≤ ‖z+c‖ + dist (z+c) y := by
        rw [dist_comm, dist_eq_norm]
        calc
          ‖y‖ = ‖(y-(z+c))+(z+c)‖ := by rw [sub_add_cancel]
          _ ≤ ‖z+c‖ + ‖y-(z+c)‖ := by simpa [add_comm] using norm_add_le (y-(z+c)) (z+c)
      linarith [htranslate z hz]
    have hw : dist y (G n y) < η := huni y hy
    have hb : ‖G n y‖ < R+2 := by
      have hh := dist_triangle (G n y) y (0 : ℂ)
      rw [dist_comm (G n y) y, dist_zero_right, dist_zero_right] at hh
      have hy' : ‖y‖ ≤ R := by simpa [H, Metric.mem_closedBall, dist_zero_right] using hy
      linarith
    refine ⟨G n y, mem_interior_square hb, ?_, ?_⟩
    · have hright := hn.2.2.2.2.2 (hsub hy)
      change quadratic (e n) (G n y) = y at hright
      obtain ⟨r, hr⟩ := hsh
      refine (chart_overlap_iff θ (s n) (e n) 0 (t n) (G n y) z).mpr ⟨r, ?_⟩
      have hrC : (t n : ℂ) * (θ : ℂ) - (r : ℂ) = (s n : ℂ) * (d : ℂ) := by
        exact_mod_cast hr
      rw [hright, Nat.cast_zero, sub_zero, hrC]
      dsimp [y, c]
      ring
    · linarith [dist_triangle (z+c) y (G n y)]
  refine ⟨-(R+2), R+2, -(R+2), R+2, fun z _ => mem_univ _, hKR,
    fun z hz => mem_interior_square (by linarith [htranslate z hz]), ?_, ?_⟩
  · filter_upwards [hnear 1 zero_lt_one] with n hn z hz
    obtain ⟨w, hw, hEq, _⟩ := hn z hz
    exact ⟨hKR hz, ⟨w, hw, hEq⟩⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [hnear δ hδ, eventual_chart_inj hs hspos he (rectangle_compact _ _ _ _)]
      with n hn hi z hz
    obtain ⟨w, hw, hEq, hd⟩ := hn z hz
    change dist (z+c) (returnMap (rotation θ) (modelChart (s n) (e n)) (interior Q) (t n) z) < δ
    rw [returnMap_eq_of_eq (hi.mono interior_subset) hw hEq]
    exact hd

private lemma basis_coefficients {p q r₀ : ℕ}
    (hdet : (p : ℤ)^2 - (q : ℤ) * (r₀ : ℤ) = 1) (d r : ℤ) :
    ∃ m j : ℤ, d = m * (p : ℤ) + j * (q : ℤ) ∧
      r = m * (r₀ : ℤ) + j * (p : ℤ) := by
  refine ⟨d * p - q * r, p * r - d * r₀, ?_, ?_⟩
  · linear_combination -d * hdet
  · linear_combination -r * hdet

private lemma real_coefficients_bound {θ t H m j : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : |m-θ*j| ≤ H) (hy : |t*m+j| ≤ 2) :
    |m|+|j| ≤ 3*H+4 := by
  have hX : |t*(m-θ*j)| ≤ H := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)).trans_eq (one_mul _) |>.trans hx
  have hY : (1+t*θ)*j = (t*m+j) - t*(m-θ*j) := by ring
  have hnonneg : 0 ≤ t*θ := mul_nonneg ht hθ
  have hJ : |j| ≤ 2+H := calc
    |j| ≤ (1+t*θ)*|j| := by nlinarith [mul_nonneg hnonneg (abs_nonneg j)]
    _ = |(t*m+j) - t*(m-θ*j)| := by
      rw [← hY, abs_mul, abs_of_nonneg (show 0 ≤ 1+t*θ by linarith)]
    _ ≤ |t*m+j| + |t*(m-θ*j)| := by
      simpa using (abs_sub_le (t*m+j) 0 (t*(m-θ*j)))
    _ ≤ 2+H := add_le_add hy hX
  have hJ' : |θ*j| ≤ 2+H := by
    rw [abs_mul, abs_of_nonneg hθ]
    exact ((mul_le_mul_of_nonneg_right hθ' (abs_nonneg j)).trans_eq (one_mul _)).trans hJ
  have hM : |m| ≤ H+(2+H) := by
    rw [show m = (m-θ*j)+θ*j by ring]
    exact (abs_add_le ..).trans (add_le_add hx hJ')
  linarith

private lemma normalized_time_bound {p q u v : ℕ} {m j : ℤ}
    (hq : 0 < q) (hpq : p ≤ q) (hu : u < p+q) (hv : v < p+q)
    (h : (v : ℤ) - (u : ℤ) = m * (p : ℤ) + j * (q : ℤ)) :
    |((p : ℝ)/(q : ℝ)) * (m : ℝ) + (j : ℝ)| ≤ 2 := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have huR : (u : ℝ) < (p : ℝ) + (q : ℝ) := by exact_mod_cast hu
  have hvR : (v : ℝ) < (p : ℝ) + (q : ℝ) := by exact_mod_cast hv
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hR : (v : ℝ) - (u : ℝ) = (m : ℝ) * (p : ℝ) + (j : ℝ) * (q : ℝ) := by
    exact_mod_cast h
  rw [show (p : ℝ) / (q : ℝ) * (m : ℝ) + (j : ℝ) = ((v : ℝ)-(u : ℝ))/(q : ℝ) by
    field_simp
    linarith]
  rw [abs_div, abs_of_pos hqR, div_le_iff₀ hqR]
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) v],
    by linarith [Nat.cast_nonneg (α := ℝ) u]⟩

private lemma fibonacci_overlap {l : Filter ℕ} {k : ℕ → ℕ} {e : ℕ → ℝ}
    (hk : ∀ᶠ n in l, Odd (k n)) (he : Tendsto e l (𝓝 0)) :
    ReturnOverlap l (returnStrip univ) (rotation golden)
      (fun n => modelChart (golden^k n) (e n))
      (fun n => Nat.fib (k n)) (fun n => Nat.fib (k n+1)) 1 golden := by
  intro K hK _
  obtain ⟨R, hR, hKR⟩ := compact_norm_bound hK
  let H := 2*(R+1)
  obtain ⟨B, hB⟩ := exists_nat_gt (3*H+4)
  refine ⟨B, ?_⟩
  intro δ hδ
  filter_upwards [hk, quadratic_error_eventually he hR zero_lt_one,
    quadratic_error_eventually he hR (show 0 < δ/2 by positivity)]
    with n hn herr hδerr u v z w hu hv hz hw hEq
  let p := Nat.fib (k n)
  let q := Nat.fib (k n+1)
  let r₀ := Nat.fib (k n-1)
  let s := golden^k n
  change u < p+q at hu
  change v < p+q at hv
  obtain ⟨hp, hq, hdet⟩ := odd_fib_identities hn
  change (p : ℝ) * golden - r₀ = s at hp
  have hq' : (q : ℝ) * golden - p = -(s*golden) := by simpa [q, p, s, pow_succ] using hq
  obtain ⟨r, hr⟩ := (chart_overlap_iff golden s (e n) u v z w).mp hEq
  obtain ⟨m, j, htime, hrrep⟩ := basis_coefficients hdet ((v : ℤ) - (u : ℤ)) r
  have htimeR : (v : ℝ) - (u : ℝ) = (m : ℝ) * (p : ℝ) + (j : ℝ) * (q : ℝ) := by
    exact_mod_cast htime
  have hrrepR : (r : ℝ) = (m : ℝ) * (r₀ : ℝ) + (j : ℝ) * (p : ℝ) := by
    exact_mod_cast hrrep
  let x : ℝ := (m : ℝ) - golden * (j : ℝ)
  have hphase : ((v : ℝ) - (u : ℝ)) * golden - (r : ℝ) = s*x := by
    dsimp [x]
    linear_combination golden * htimeR - hrrepR + (m : ℝ) * hp + (j : ℝ) * hq'
  have hphaseC : ((v : ℂ) - (u : ℂ)) * (golden : ℂ) - (r : ℂ) = (s : ℂ) * (x : ℂ) := by
    exact_mod_cast hphase
  have hs : 0 < s := pow_pos golden_bounds.1 _
  have hdiff : quadratic (e n) z - quadratic (e n) w = (x : ℂ)*Complex.I := by
    apply mul_left_cancel₀ (show (s : ℂ) ≠ 0 by exact_mod_cast hs.ne')
    rw [hr, hphaseC, mul_assoc]
  have hx : |x| ≤ H := calc
    |x| = ‖quadratic (e n) z - quadratic (e n) w‖ := by rw [hdiff]; simp
    _ ≤ H := (norm_sub_le _ _).trans (by
      dsimp [H]
      linarith [quadratic_norm_bound (hKR z hz) (herr z (hKR z hz)),
        quadratic_norm_bound (hKR w hw) (herr w (hKR w hw))])
  have hqpos : 0 < q := Nat.fib_pos.mpr (by omega)
  have hpq : p ≤ q := Nat.fib_le_fib_succ
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqpos
  have ht₁ : (p : ℝ)/(q : ℝ) ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast hpq)
  have hcoeff := real_coefficients_bound golden_bounds.1.le golden_bounds.2.le
    (show 0 ≤ (p : ℝ)/(q : ℝ) by positivity) ht₁ hx (normalized_time_bound hqpos hpq hu hv htime)
  refine ⟨m, j, ?_, htime, ?_⟩
  · have habs : ((m.natAbs + j.natAbs : ℕ) : ℝ) ≤ 3*H+4 := by
      simpa [Int.natCast_natAbs, Int.cast_abs] using hcoeff
    exact_mod_cast (habs.trans hB.le)
  · rw [show (m : ℝ)*1 - (j : ℝ)*golden = x by dsimp [x]; ring, ← hdiff,
      show z-w-(quadratic (e n) z-quadratic (e n) w) =
        (quadratic (e n) w-w)-(quadratic (e n) z-z) by ring]
    exact (norm_sub_le _ _).trans_lt (by linarith [hδerr z (hKR z hz), hδerr w (hKR w hw)])

theorem fibonacci_returnData : Specs.YeChenExp.CFibonacci.fibonacci_returnData_type := by
  intro U k e hktop hk _ he
  let l := U.1.toFilter
  let s : ℕ → ℝ := fun n => golden^k n
  have hs : Tendsto s l (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one golden_bounds.1.le golden_bounds.2).comp hktop
  have hspos : ∀ᶠ n in l, 0 < s n := Eventually.of_forall fun _ => pow_pos golden_bounds.1 _
  have hData : ReturnData U.1 (rotation golden) univ (fun n => modelChart (s n) (e n))
    (fun n => Nat.fib (k n)) (fun n => Nat.fib (k n+1)) 1 golden := by
    refine ⟨?_, ?_, isOpen_univ, univ_nonempty, ordConnected_univ, zero_lt_one, golden_bounds.1,
      ?_, chart_family hs hspos he, return_converges hs hspos he ?_,
      return_converges hs hspos he ?_, fibonacci_overlap hk he⟩
    · unfold rotation
      fun_prop
    · refine ⟨1, 0, ?_⟩
      simp [rotation]
    · filter_upwards [hk] with n hn
      obtain ⟨j, hj⟩ := hn
      exact ⟨Nat.fib_pos.mpr (by omega), Nat.fib_pos.mpr (by omega)⟩
    · filter_upwards [hk] with n hn
      exact ⟨Nat.fib (k n-1), by simpa [s] using (odd_fib_identities hn).1⟩
    · filter_upwards [hk] with n hn
      refine ⟨Nat.fib (k n), ?_⟩
      simpa [s, pow_succ, mul_neg] using (odd_fib_identities hn).2.1
  have hrotation : rotation golden =
      (fun z => Complex.exp ((2 * Real.pi * golden : ℝ) * Complex.I) * z) := by
    funext z
    simp only [rotation, tau, Complex.ofReal_mul]
  have hchart : (fun n => modelChart (s n) (e n)) =
      (fun n z => Complex.exp ((2 * Real.pi * golden ^ k n : ℝ) * (z + (e n : ℂ) * z^2))) := by
    funext n z
    simp only [modelChart, quadratic, tau, s, Complex.ofReal_mul, mul_assoc]
  rw [hrotation, hchart] at hData
  exact hData

end YeChenExp
