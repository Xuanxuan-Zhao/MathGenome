import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CFiber
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPeriodizedGreen
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function D12Complex
open scoped ENNReal BigOperators

namespace YeChenExp

open Specs.YeChenExp.CFiber

local notation "G" => Specs.YeChenExp.Green.planeGreenExtended
local notation "g₀" => Specs.YeChenExp.Green.planeGreen
local notation "H" => Set.ofPred (fun w : ℂ => 0 < Complex.re w)
local notation "Tg" => Specs.YeChenExp.CPeriodizedGreen.halfPlaneGreenTerm

open private ball_simplyConnected ball_proper from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
open private centered_disk_coordinate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel

private theorem green_change {A B : Set ℂ} {f k : ℂ → ℂ}
    (p : BiholomorphicPair A B f k) (hA : IsSimplyConnected A) (hpA : A ≠ univ)
    (hB : IsSimplyConnected B) (hpB : B ≠ univ) {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) :
    G B (f x) (f y) = G A x y := by
  have fx := p.2.2.1 hx
  have hAc := hA.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx
  have hBc := hB.isPathConnected.isConnected.isPreconnected.connectedComponentIn fx
  apply planeGreenExtended_biholomorphic
    (isRiemannComponent_of_domain p.1.1 hA hpA hx)
    (isRiemannComponent_of_domain p.2.1.1 hB hpB fx)
  · rw [hAc, hBc]
    exact ⟨k, p⟩
  · rwa [hAc]

private theorem inverse_pair {A B : Set ℂ} {f k : ℂ → ℂ}
    (p : BiholomorphicPair A B f k) : BiholomorphicPair B A k f :=
  ⟨p.2.1, p.1, p.2.2.2.1, p.2.2.1, p.2.2.2.2.2, p.2.2.2.2.1⟩

private theorem halfPlane_proper : H ≠ univ := by
  intro he
  have hz : (0 : ℂ) ∈ H := he.symm ▸ mem_univ _
  simp at hz

private theorem height_in_coordinate {U : Set ℂ} {ψ φ : ℂ → ℂ}
    (p : BiholomorphicPair unitDisk U ψ φ) (hψ : ψ 0 = 0)
    (hs : IsSimplyConnected U) (hp : U ≠ univ) {a w : ℂ}
    (ha : a ∈ U \ {0}) (hw : φ a = Complex.exp (-w)) :
    g₀ U 0 a = w.re := by
  have h0d : (0 : ℂ) ∈ unitDisk := by
    change (0 : ℂ) ∈ Metric.ball 0 1
    simp
  have h0 : (0 : ℂ) ∈ U := hψ ▸ p.2.2.1 h0d
  have hc := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn h0
  rw [planeGreen_eq_riemann (isRiemannComponent_of_domain p.2.1.1 hs hp h0)
    (by rwa [hc]) hψ (hc.symm ▸ ha.1) (by simpa using ha.2), hw,
    Complex.norm_exp, Complex.neg_re, Real.log_exp, neg_neg]

private theorem exp_neg_eq_iff {a b : ℂ} :
    Complex.exp (-a) = Complex.exp (-b) ↔
      a.re = b.re ∧ ∃ j : ℤ, a.im = b.im + 2 * Real.pi * (j : ℝ) := by
  simp only [Complex.exp_neg, inv_inj, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨j, hj⟩
    rw [Complex.ext_iff] at hj
    refine ⟨?_, j, ?_⟩
    · simpa [Complex.mul_re, Complex.mul_im] using hj.1
    · calc
        a.im = (b + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im := hj.2
        _ = _ := by simp [Complex.mul_re, Complex.mul_im]; ring
  · rintro ⟨hr, j, hi⟩
    refine ⟨j, Complex.ext ?_ ?_⟩
    · simpa [Complex.mul_re, Complex.mul_im] using hr
    · simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
        Complex.re_ofNat, Complex.im_ofNat]
      rw [hi]
      ring

private theorem centered_angle (a : ℝ) :
    ∃ θ : ℝ, -Real.pi < θ ∧ θ ≤ Real.pi ∧ ∃ j : ℤ,
      a = θ + 2 * Real.pi * (j : ℝ) := by
  obtain ⟨j, hj, _⟩ := existsUnique_sub_zsmul_mem_Ioc Real.two_pi_pos a (-Real.pi)
  rcases hj with ⟨hl, hr⟩
  simp only [zsmul_eq_mul] at hl hr
  refine ⟨a - (j : ℝ) * (2 * Real.pi), hl, by linarith, j, by ring⟩

/-- Translating by the imaginary part of the pole preserves the half-plane kernel. -/
private theorem translate_green {a z : ℂ} (ha : a ∈ H) (hz : z ∈ H) :
    G H a z = G H (a.re : ℂ) (z - (a.im : ℂ) * Complex.I) := by
  let b : ℂ := (a.im : ℂ) * Complex.I
  have hb : b.re = 0 := by simp [b, Complex.mul_re]
  have hop : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hp : BiholomorphicPair H H (fun w => w - b) (fun w => w + b) := by
    refine ⟨⟨hop, fun w _ => differentiableAt_id.sub_const b⟩,
      ⟨hop, fun w _ => differentiableAt_id.add_const b⟩, ?_, ?_, ?_, ?_⟩
    · intro w hw
      change 0 < w.re at hw
      change 0 < (w - b).re
      simpa [Complex.sub_re, hb] using hw
    · intro w hw
      change 0 < w.re at hw
      change 0 < (w + b).re
      simpa [Complex.add_re, hb] using hw
    · intro w _
      exact sub_add_cancel w b
    · intro w _
      exact add_sub_cancel_right w b
  have ha' : a - b = (a.re : ℂ) := by
    apply Complex.ext <;> simp [b, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  have h := green_change hp halfPlane_cover.1 halfPlane_proper halfPlane_cover.1 halfPlane_proper ha hz
  change G H (a - b) (z - b) = G H a z at h
  rw [ha'] at h
  exact h.symm

private theorem disk_green_in_model {U : Set ℂ} {ψ φ : ℂ → ℂ}
    (p : BiholomorphicPair unitDisk U ψ φ) (hs : IsSimplyConnected U) (hp : U ≠ univ)
    {a b A B : ℂ} (ha : a ∈ U) (hb : b ∈ U)
    (hA : φ a = Complex.exp (-A)) (hB : φ b = Complex.exp (-B))
    (hu : 0 < A.re) (hv : 0 < B.re)
    {θ : ℝ} (hl : -Real.pi < θ) (hr : θ ≤ Real.pi)
    {j : ℤ} (hj : B.im - A.im = θ + 2 * Real.pi * (j : ℝ)) :
    G U a b = ∑' n : ℤ, Tg A.re B.re θ n := by
  have hsD : IsSimplyConnected unitDisk := ball_simplyConnected 0 zero_lt_one
  have hpD : unitDisk ≠ univ := ball_proper 0 1
  rw [← green_change (inverse_pair p) hs hp hsD hpD ha hb, hA, hB, ← diskGreen_periodization hu hv hl hr]
  have hA' : A = (A.re : ℂ) + (A.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hB' : Complex.exp (-B) =
      Complex.exp (-((⟨B.re, θ⟩ : ℂ) + (A.im : ℂ) * Complex.I)) := by
    apply exp_neg_eq_iff.mpr
    refine ⟨by simp [Complex.add_re, Complex.mul_re], j, ?_⟩
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
    linarith only [hj]
  let R : ℂ := Complex.exp (-((A.im : ℂ) * Complex.I))
  have hR : ‖R‖ = 1 := by
    simp [R, Complex.norm_exp, Complex.neg_re, Complex.mul_re]
  have hpR : BiholomorphicPair unitDisk unitDisk (fun w => w * R) (fun w => w * R⁻¹) := by
    have hopen : IsOpen unitDisk := Metric.isOpen_ball
    have hRn : R ≠ 0 := Complex.exp_ne_zero _
    refine ⟨⟨hopen, fun w _ => differentiableAt_id.mul_const R⟩,
      ⟨hopen, fun w _ => differentiableAt_id.mul_const R⁻¹⟩, ?_, ?_, ?_, ?_⟩
    · intro w hw
      change dist w 0 < 1 at hw
      change dist (w * R) 0 < 1
      simpa [dist_zero_right, norm_mul, hR] using hw
    · intro w hw
      change dist w 0 < 1 at hw
      change dist (w * R⁻¹) 0 < 1
      simpa [dist_zero_right, norm_mul, norm_inv, hR] using hw
    · intro w _
      simp [hRn]
    · intro w _
      simp [hRn]
  have hmem {w : ℂ} (hw : 0 < w.re) : Complex.exp (-w) ∈ unitDisk := by
    change dist (Complex.exp (-w)) 0 < 1
    simpa [dist_zero_right, Complex.norm_exp, Complex.neg_re] using
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hw))
  have h := green_change hpR hsD hpD hsD hpD
    (hmem (show 0 < (A.re : ℂ).re by simpa using hu))
    (hmem (show 0 < (⟨B.re, θ⟩ : ℂ).re from hv))
  rw [hB', show Complex.exp (-A) = Complex.exp (-(A.re : ℂ)) * R by
      conv_lhs => rw [hA', neg_add, Complex.exp_add]]
  simpa only [R, neg_add, Complex.exp_add] using h

private theorem covering_green_coordinates {U V : Set ℂ} {F : ℂ → ℂ}
    (hUo : IsOpen U) (hUs : IsSimplyConnected U) (hUp : U ≠ univ) (h0 : 0 ∈ U)
    (hVs : IsSimplyConnected V) (hVp : V ≠ univ)
    (hF : PlaneHolomorphicCover V (U \ {0}) F) {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) :
    let u := g₀ U 0 (F x)
    let v := g₀ U 0 (F y)
    ∃ θ : ℝ, 0 < u ∧ 0 < v ∧ -Real.pi < θ ∧ θ ≤ Real.pi ∧
      (G U (F x) (F y) = ∑' n : ℤ, Tg u v θ n) ∧
      ∃ e : ℤ ≃ {z : ℂ // z ∈ V ∧ F z = F y},
        ∀ n, G V x (e n) = Tg u v θ n := by
  obtain ⟨ψ, φ, f, k, p, hψ, q, hφ⟩ := universal_cover_model hUo hUs hUp h0 hVs hF
  obtain ⟨m, _, _⟩ := hF.2.2.1
  have hxF := m hx
  have hyF := m hy
  have hxf : f x ∈ H := q.2.2.1 hx
  have hyf : f y ∈ H := q.2.2.1 hy
  have hφ' : ∀ {z}, z ∈ V → φ (F z) = Complex.exp (-f z) := fun hz => hφ hz
  have hu := height_in_coordinate p hψ hUs hUp hxF (hφ' hx)
  have hv := height_in_coordinate p hψ hUs hUp hyF (hφ' hy)
  dsimp only
  rw [hu, hv]
  obtain ⟨θ, hl, hr, j, hj⟩ := centered_angle ((f y).im - (f x).im)
  refine ⟨θ, hxf, hyf, hl, hr,
    disk_green_in_model p hUs hUp hxF.1 hyF.1 (hφ' hx) (hφ' hy) hxf hyf hl hr hj, ?_⟩
  let w (n : ℤ) : ℂ := ⟨(f y).re, θ + 2 * Real.pi * (n : ℝ) + (f x).im⟩
  have hw (n : ℤ) : w n ∈ H := hyf
  have hkw (n : ℤ) : k (w n) ∈ V := q.2.2.2.1 (hw n)
  have hfk (n : ℤ) : f (k (w n)) = w n := q.2.2.2.2.2 (hw n)
  have hkwF (n : ℤ) : F (k (w n)) = F y := by
    apply p.2.2.2.2.2.injOn (m (hkw n)).1 hyF.1
    rw [hφ' (hkw n), hφ' hy, hfk]
    apply exp_neg_eq_iff.mpr
    refine ⟨rfl, n - j, ?_⟩
    change θ + 2 * Real.pi * (n : ℝ) + (f x).im =
      (f y).im + 2 * Real.pi * ((n - j : ℤ) : ℝ)
    push_cast
    linarith only [hj]
  let e₀ (n : ℤ) : {z : ℂ // z ∈ V ∧ F z = F y} := ⟨k (w n), hkw n, hkwF n⟩
  have he₀ : Bijective e₀ := by
    constructor
    · intro n n' he
      have hk : k (w n) = k (w n') := congrArg Subtype.val he
      have hi := congrArg Complex.im (q.2.2.2.2.2.injOn (hw n) (hw n') hk)
      change θ + 2 * Real.pi * (n : ℝ) + (f x).im =
        θ + 2 * Real.pi * (n' : ℝ) + (f x).im at hi
      have hmul : 2 * Real.pi * (n : ℝ) = 2 * Real.pi * (n' : ℝ) := by linarith only [hi]
      exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' hmul
    · rintro ⟨z, hz, hzy⟩
      have he : Complex.exp (-f z) = Complex.exp (-f y) := by
        rw [← hφ' hz, ← hφ' hy, hzy]
      obtain ⟨hre, n, him⟩ := exp_neg_eq_iff.mp he
      have hzw : w (j + n) = f z := by
        apply Complex.ext
        · exact hre.symm
        · change θ + 2 * Real.pi * ((j + n : ℤ) : ℝ) + (f x).im = (f z).im
          push_cast
          linarith only [hj, him]
      refine ⟨j + n, Subtype.ext ?_⟩
      change k (w (j + n)) = z
      rw [hzw, q.2.2.2.2.1 hz]
  refine ⟨Equiv.ofBijective e₀ he₀, fun n => ?_⟩
  change G V x (k (w n)) = Tg (f x).re (f y).re θ n
  rw [← green_change q hVs hVp halfPlane_cover.1 halfPlane_proper hx (hkw n), hfk,
    translate_green hxf (hw n), halfPlaneGreenTerm_eq_green hxf hyf]
  congr 1
  apply Complex.ext
  · simp [w, Complex.sub_re, Complex.mul_re]
  · simp [w, Complex.sub_im, Complex.mul_im]

theorem green_fiber_sum : green_fiber_sum_type := by
  intro U V F hUo hUs hUp h0 _ hVs hVp hF x y hx hy
  obtain ⟨θ, _, _, _, _, heq, e, he⟩ :=
    covering_green_coordinates hUo hUs hUp h0 hVs hVp hF hx hy
  rw [heq, ← e.tsum_eq]
  exact tsum_congr fun i => (he i).symm

/-- Uniform bound for the rescaled squared separation from the reflected pole. -/
private def fiberDenominator (M : ℝ) : ℝ :=
  (max M 0 + 1)^2 + (3 * Real.pi)^2

private theorem fiberDenominator_pos (M : ℝ) : 0 < fiberDenominator M := by
  have h : 0 < max M 0 + 1 := by linarith [le_max_right M (0 : ℝ)]
  exact add_pos_of_pos_of_nonneg (pow_pos h 2) (sq_nonneg _)

private theorem greenTerm_lower {M u v θ r : ℝ} {j : ℤ}
    (hu : 0 < u) (hM : u ≤ M) (hv : 0 < v) (hr : 1 ≤ r) (hvr : v ≤ r)
    (hi : |θ + 2 * Real.pi * (j : ℝ)| ≤ 3 * Real.pi * r) :
    ENNReal.ofReal (2 * u * v / (fiberDenominator M * r^2)) ≤ Tg u v θ j := by
  let a := θ + 2 * Real.pi * (j : ℝ)
  let d := (v - u)^2 + a^2
  change _ ≤ (if d = 0 then ⊤ else ENNReal.ofReal (Real.log (1 + 4 * u * v / d) / 2))
  split_ifs with hd
  · exact le_top
  have hd' : 0 < d := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hd)
  have hr' : 0 < r := by linarith
  have hD := fiberDenominator_pos M
  have huv : 0 < 4 * u * v := by positivity
  have hc : u + v ≤ (max M 0 + 1) * r := by
    have hm : 0 ≤ max M 0 := le_max_right _ _
    nlinarith [hM.trans (le_max_left M 0), mul_nonneg hm (sub_nonneg.mpr hr)]
  have hsq₁ := pow_le_pow_left₀ (by positivity : 0 ≤ u + v) hc 2
  have hsq₂ := pow_le_pow_left₀ (abs_nonneg a) hi 2
  rw [sq_abs] at hsq₂
  have hbound : d + 4 * u * v ≤ fiberDenominator M * r^2 := by
    unfold fiberDenominator d
    nlinarith only [hsq₁, hsq₂]
  apply ENNReal.ofReal_le_ofReal
  calc
    2 * u * v / (fiberDenominator M * r^2) ≤ 2 * u * v / (d + 4 * u * v) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hbound
    _ = (1 - (1 + 4 * u * v / d)⁻¹) / 2 := by
      field_simp
      ring
    _ ≤ Real.log (1 + 4 * u * v / d) / 2 := by
      exact div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos (by positivity)) (by norm_num)

private theorem angle_abs_bound {θ r : ℝ} {j : ℤ}
    (hl : -Real.pi < θ) (hr : θ ≤ Real.pi) (hs : 1 ≤ r)
    (hj : |(j : ℝ)| ≤ r) : |θ + 2 * Real.pi * (j : ℝ)| ≤ 3 * Real.pi * r := by
  have ht : |θ| ≤ Real.pi := abs_le.mpr ⟨hl.le, hr⟩
  calc
    |θ + 2 * Real.pi * (j : ℝ)| ≤ |θ| + |2 * Real.pi * (j : ℝ)| := abs_add_le _ _
    _ ≤ Real.pi + (2 * Real.pi) * r := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      exact add_le_add ht (mul_le_mul_of_nonneg_left hj Real.two_pi_pos.le)
    _ ≤ _ := by nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs)]

private theorem fiber_partial_sum {f : ℤ → ℝ≥0∞} {k : ℤ} (s : Finset ℤ) (hk : k ∉ s) :
    f k + (∑ j ∈ s, f j) ≤ ∑' j, f j := by
  rw [← Finset.sum_insert hk]
  exact ENNReal.sum_le_tsum _

private theorem model_fiber_lower {M u v θ : ℝ} (hu : 0 < u) (hM : u ≤ M)
    (hv : 0 < v) (hl : -Real.pi < θ) (hr : θ ≤ Real.pi) (k : ℤ) :
    Tg u v θ k + ENNReal.ofReal ((fiberDenominator M)⁻¹ * u * min v 1) ≤
      ∑' n : ℤ, Tg u v θ n := by
  have hD := fiberDenominator_pos M
  -- Below height one, one nearby lift suffices. Above it, sum over a block of lifts.
  by_cases hsmall : v ≤ 1
  · let j : ℤ := if k = 0 then 1 else 0
    have hj : j ≠ k := by
      by_cases hk : k = 0 <;> simp [j, hk, Ne.symm]
    have hja : |(j : ℝ)| ≤ 1 := by
      by_cases hk : k = 0 <;> simp [j, hk]
    have hterm := greenTerm_lower hu hM hv (le_refl 1) hsmall (angle_abs_bound hl hr (le_refl 1) hja)
    refine (add_le_add le_rfl ?_).trans
      (fiber_partial_sum (f := Tg u v θ) (k := k) {j} (by simpa using hj.symm))
    rw [Finset.sum_singleton, min_eq_left hsmall]
    apply (ENNReal.ofReal_le_ofReal ?_).trans hterm
    rw [one_pow, mul_one, inv_mul_eq_div, div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hD).mpr (by nlinarith only [mul_nonneg hu.le hv.le])
  · have hv1 : 1 ≤ v := le_of_lt (lt_of_not_ge hsmall)
    let n := ⌊v⌋₊
    let emb : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
    let t := (Finset.range (n + 1)).map emb
    let s := t.erase k
    have hcard : n ≤ s.card := by
      have he := Finset.pred_card_le_card_erase (s := t) (a := k)
      simpa [s, t] using he
    have hn : 1 ≤ n := Nat.le_floor (by simpa using hv1)
    have hvcard : v ≤ 2 * (s.card : ℝ) := by
      have h₁ : v < (n : ℝ) + 1 := Nat.lt_floor_add_one v
      have h₂ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have h₃ : (n : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hcard
      linarith only [h₁, h₂, h₃]
    have hpoint {j : ℤ} (hj : j ∈ s) :
        ENNReal.ofReal (2 * u * v / (fiberDenominator M * v^2)) ≤ Tg u v θ j := by
      have ht : j ∈ t := Finset.mem_of_mem_erase hj
      obtain ⟨l, hl', rfl⟩ := Finset.mem_map.mp ht
      have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl')
      have hja : |((emb l : ℤ) : ℝ)| ≤ v := by
        change |((l : ℤ) : ℝ)| ≤ v
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        exact (by exact_mod_cast hln : (l : ℝ) ≤ (n : ℝ)).trans (Nat.floor_le hv.le)
      exact greenTerm_lower hu hM hv hv1 le_rfl (angle_abs_bound hl hr hv1 hja)
    refine (add_le_add le_rfl ?_).trans
      (fiber_partial_sum (f := Tg u v θ) (k := k) s (Finset.notMem_erase _ _))
    calc
      ENNReal.ofReal ((fiberDenominator M)⁻¹ * u * min v 1) ≤
          ∑ j ∈ s, ENNReal.ofReal (2 * u * v / (fiberDenominator M * v^2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), min_eq_right hv1, mul_one]
        apply ENNReal.ofReal_le_ofReal
        have hd : 0 < fiberDenominator M * v^2 := by positivity
        rw [← mul_div_assoc, inv_mul_eq_div, div_le_div_iff₀ hD hd]
        nlinarith only [mul_nonneg (mul_nonneg hu.le hv.le) (mul_nonneg hD.le
          (sub_nonneg.mpr hvcard))]
      _ ≤ _ := Finset.sum_le_sum fun _ hj => hpoint hj

private theorem disk_coordinate_log {U : Set ℂ} {ψ φ : ℂ → ℂ}
    (p : BiholomorphicPair unitDisk U ψ φ) (hψ : ψ 0 = 0)
    {a : ℂ} (ha : a ∈ U \ {0}) :
    ∃ A : ℂ, 0 < A.re ∧ φ a = Complex.exp (-A) := by
  have hne : φ a ≠ 0 := by
    intro he
    exact ha.2 (Set.mem_singleton_iff.mpr (by rw [← hψ, ← he, p.2.2.2.2.2 ha.1]))
  refine ⟨-Complex.log (φ a), ?_, by rw [neg_neg, Complex.exp_log hne]⟩
  have ha' := p.2.2.2.1 ha.1
  change dist (φ a) 0 < 1 at ha'
  rw [dist_zero_right] at ha'
  rw [Complex.neg_re, Complex.log_re]
  exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hne) ha')

theorem green_fiber_lower : green_fiber_lower_type := by
  intro M
  refine ⟨(fiberDenominator M)⁻¹, inv_pos.mpr (fiberDenominator_pos M), ?_, ?_⟩
  · intro U V F hUo hUs hUp h0 _ hVs hVp hF x y hx hy
    dsimp only
    intro hM
    obtain ⟨θ, hu, hv, hl, hr, heq, e, he⟩ :=
      covering_green_coordinates hUo hUs hUp h0 hVs hVp hF hx hy
    let y₀ : {z : ℂ // z ∈ V ∧ F z = F y} := ⟨y, hy, rfl⟩
    obtain ⟨j, hj⟩ := e.surjective y₀
    have hj' := he j
    rw [hj] at hj'
    change G V x y = _ at hj'
    rw [hj', heq]
    exact model_fiber_lower hu hM hv hl hr j
  · intro U hUo hUs hUp h0 a b ha hb
    dsimp only
    intro hM
    obtain ⟨ψ, φ, p, hψ, _⟩ := centered_disk_coordinate hUo hUs hUp h0
    obtain ⟨A, hu, hA⟩ := disk_coordinate_log p hψ ha
    obtain ⟨B, hv, hB⟩ := disk_coordinate_log p hψ hb
    obtain ⟨θ, hl, hr, j, hj⟩ := centered_angle (B.im - A.im)
    have hu' := height_in_coordinate p hψ hUs hUp ha hA
    have hv' := height_in_coordinate p hψ hUs hUp hb hB
    rw [hu'] at hM
    rw [hu', hv', disk_green_in_model p hUs hUp ha.1 hb.1 hA hB hu hv hl hr hj]
    exact (le_add_of_nonneg_left (zero_le : 0 ≤ Tg A.re B.re θ 0)).trans
      (model_fiber_lower hu hM hv hl hr 0)

end YeChenExp
