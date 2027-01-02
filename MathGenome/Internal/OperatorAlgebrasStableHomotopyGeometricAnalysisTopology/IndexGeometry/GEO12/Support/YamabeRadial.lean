import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeRadial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace IndexGeometry.GEO12.Yamabe
open Set
variable {n : ℕ} {R : ℝ}

private lemma line_sq (x : Flat n) (i : Fin n) (t : ℝ) :
    ‖x + t • EuclideanSpace.single i 1‖ ^ 2 = ‖x‖ ^ 2 + 2 * x i * t + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right, norm_smul]
  simp [sq_abs]
  ring

private lemma power_line (s b k m : ℝ)
    (hp : ∀ t : ℝ, 0 < 1 + k * (s + 2 * b * t + t ^ 2)) :
    deriv (deriv (fun t : ℝ => (1 + k * (s + 2 * b * t + t ^ 2)) ^ m)) 0 =
      2 * k * m * (1 + k * s) ^ (m - 1) +
      4 * k ^ 2 * m * (m - 1) * (1 + k * s) ^ (m - 1 - 1) * b ^ 2 := by
  let u := fun t : ℝ => 1 + k * (s + 2 * b * t + t ^ 2)
  have du (t : ℝ) : HasDerivAt u (k * (2 * b + 2 * t)) t := by
    simpa [u] using (((((hasDerivAt_id' t).const_mul (2*b)).const_add s).add
      ((hasDerivAt_id' t).pow 2)).const_mul k).const_add 1
  have d : deriv (fun t => u t ^ m) =
      fun t => k * (2*b + 2*t) * m * u t ^ (m-1) := by
    funext t
    exact ((du t).rpow_const (Or.inl (hp t).ne')).deriv
  change deriv (deriv (fun t => u t ^ m)) 0 = _
  rw [d, ((((((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add (2*b)).const_mul k).mul_const m).fun_mul
    ((du 0).rpow_const (p := m-1) (Or.inl (hp 0).ne'))).deriv]
  simp [u]
  ring

private lemma lap_power (k m : ℝ) (hk : 0 < k) (x : Flat n) :
    flatLap (fun y : Flat n => (1 + k * ‖y‖ ^ 2) ^ m) x =
      n * (2 * k * m * (1 + k * ‖x‖ ^ 2) ^ (m - 1)) +
      4 * k ^ 2 * m * (m - 1) * (1 + k * ‖x‖ ^ 2) ^ (m - 1 - 1) * ‖x‖ ^ 2 := by
  unfold flatLap
  have hp (i : Fin n) (t : ℝ) : 0 < 1 + k * (‖x‖ ^ 2 + 2 * x i * t + t ^ 2) := by
    rw [← line_sq]
    positivity
  simp_rw [line_sq, fun i => power_line _ _ k m (hp i)]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  simp

private lemma bubble_spec (hn : 3 ≤ n) (hR : 0 < R) :
    radialSolution n R (bubble n R) ∧ ∀ x, bubble n R x ≤ 1 := by
  have hn2 : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  let k := R / (4 * (n : ℝ) * (n - 1))
  let m := -((n : ℝ) - 2) / 2
  have hk : 0 < k := by unfold k; positivity
  have hu (x : Flat n) : 0 < 1 + k * ‖x‖ ^ 2 := by positivity
  have he : bubble n R = fun x => (1 + k * ‖x‖ ^ 2) ^ m := by
    funext x
    unfold bubble k m
    rw [div_mul_eq_mul_div]
  rw [he]
  refine ⟨⟨?_, by simp, fun x => Real.rpow_pos_of_pos (hu x) _, ?_, ?_⟩, ?_⟩
  · apply ContDiff.rpow_const_of_ne _ (fun x => (hu x).ne')
    exact contDiff_const.add (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  · intro x y h
    simp only [h]
  · intro x
    dsimp only
    rw [lap_power k m hk, ← Real.rpow_mul (hu x).le]
    have hn' := sub_pos.mpr hn2
    have hp : m * p n = m - 1 - 1 := by
      unfold m p
      field_simp
      ring
    have hc : -a n * (n * (2*k*m)) = R := by
      unfold a k m
      field_simp
    have hm : m - 1 = -(n : ℝ) / 2 := by unfold m; ring
    have hh : (1 + k * ‖x‖ ^ 2) ^ (m - 1) =
        (1 + k * ‖x‖ ^ 2) ^ (m - 1 - 1) * (1 + k * ‖x‖ ^ 2) := by
      rw [← Real.rpow_add_one (hu x).ne', sub_add_cancel]
    rw [hp, hh, hm, ← hc]
    ring
  · intro x
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
      (by unfold m; linarith)

private lemma first {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt f (deriv f t) t :=
  (hf.differentiable (by decide) t).hasDerivAt

private lemma second {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ((hf.deriv' (n := 1)).differentiable (by decide) t).hasDerivAt

private lemma transverse {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun t : ℝ => f (Real.sqrt (r^2 + t^2)))) 0 = deriv f r / r := by
  let u := fun t : ℝ => Real.sqrt (r^2 + t^2)
  have hu : u 0 = r := by simp [u, Real.sqrt_sq hr.le]
  have du (t : ℝ) : HasDerivAt u (t / u t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_add (r^2)).sqrt (show r^2 + t^2 ≠ 0 by positivity) using 1
    simp [u]
    ring
  have de : deriv (fun t => f (u t)) = fun t => deriv f (u t) * (t / u t) := by
    funext t
    exact ((first hf (u t)).comp t (du t)).deriv
  change deriv (deriv (fun t => f (u t))) 0 = _
  rw [de]
  have hd := ((second hf (u 0)).comp 0 (du 0)).fun_mul
    ((hasDerivAt_id' (0 : ℝ)).div (du 0) (by rw [hu]; exact hr.ne'))
  refine hd.deriv.trans ?_
  simp [hu]
  field_simp

private def axis (j : Fin n) (v : Flat n → ℝ) (t : ℝ) :=
  v (t • EuclideanSpace.single j 1)

private lemma axis_norm (j : Fin n) (t : ℝ) :
    ‖t • (EuclideanSpace.single j 1 : Flat n)‖ = |t| := by simp [norm_smul]

private lemma along {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (r : ℝ) :
    deriv (deriv (fun t : ℝ => f (r+t))) 0 = deriv (deriv f) r := by
  have hd : deriv (fun t => f (r+t)) = fun t => deriv f (r+t) := by
    funext t
    simpa [Function.comp_def] using ((first hf (r+t)).comp t
      ((hasDerivAt_id' t).const_add r)).deriv
  rw [hd]
  simpa [Function.comp_def] using ((second hf (r+0)).comp 0
    ((hasDerivAt_id' (0 : ℝ)).const_add r)).deriv

private lemma axis_smooth (j : Fin n) {v : Flat n → ℝ} (hv : radialSolution n R v) :
    ContDiff ℝ 2 (axis j v) :=
  hv.1.comp (contDiff_id.smul contDiff_const)

private lemma axis_zero (j : Fin n) {v : Flat n → ℝ} (hv : radialSolution n R v) :
    deriv (axis j v) 0 = 0 := by
  have he : (fun t => axis j v (-t)) = axis j v := by
    funext t
    exact hv.2.2.2.1 _ _ (by simp)
  have h := ((first (axis_smooth j hv) (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg).deriv
  simp only [Function.comp_def, he, neg_zero, mul_neg, mul_one] at h
  linarith

private lemma axis_lap (j : Fin n) {v : Flat n → ℝ} (hv : radialSolution n R v)
    {r : ℝ} (hr : 0 < r) :
    flatLap v (r • EuclideanSpace.single j 1) =
      deriv (deriv (axis j v)) r + ((n : ℝ)-1) / r * deriv (axis j v) r := by
  let x : Flat n := r • EuclideanSpace.single j 1
  let f := axis j v
  have hf := axis_smooth j hv
  have line (i : Fin n) :
      deriv (deriv (fun t : ℝ => v (x + t • EuclideanSpace.single i 1))) 0 =
      (if i = j then deriv (deriv f) r - deriv f r / r else 0) + deriv f r / r := by
    split
    · subst i
      simp only [x, ← add_smul, sub_add_cancel]
      exact along hf r
    · rename_i hij
      have he : (fun t : ℝ => v (x + t • EuclideanSpace.single i 1)) =
          fun t => f (Real.sqrt (r^2 + t^2)) := by
        funext t
        apply hv.2.2.2.1
        rw [axis_norm, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg
          (x + t • EuclideanSpace.single i 1)), line_sq]
        simp [x, axis_norm, hij]
      rw [he, zero_add]
      exact transverse hf hr
  change (∑ i : Fin n, deriv (deriv (fun t : ℝ => v (x + t • EuclideanSpace.single i 1))) 0) = _
  simp_rw [line]
  rw [Finset.sum_add_distrib]
  simp [f]
  ring

private lemma energy_estimate (x y z b K : ℝ) (hb : 0 ≤ b) (hz : |z| ≤ K * |x|) :
    2*x*y + 2*y*(-b*y-z) ≤ (2+K^2)*(x^2+y^2) := by
  have h : z^2 ≤ K^2*x^2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  nlinarith only [h, sq_nonneg (x-y), sq_nonneg (y+z), sq_nonneg x, sq_nonneg (K*y),
    mul_nonneg hb (sq_nonneg y)]

/-- Damping can be singular at zero. Only continuity of the energy is
needed at the left endpoint. -/
private lemma zero_energy {d : ℝ → ℝ} (hd : ContDiff ℝ 2 d)
    (hd0 : d 0 = 0) (hd1 : deriv d 0 = 0) {T K : ℝ} (hT : 0 ≤ T)
    (bound : ∀ t ∈ Ioo 0 T, 2*d t*deriv d t + 2*deriv d t*deriv (deriv d) t ≤
      K * (d t ^ 2 + deriv d t ^ 2)) : d T = 0 := by
  let E := fun t => d t ^ 2 + deriv d t ^ 2
  let W := fun t => Real.exp (-K*t) * E t
  have dw (t : ℝ) : HasDerivAt W (Real.exp (-K*t) *
      (2*d t*deriv d t + 2*deriv d t*deriv (deriv d) t - K * E t)) t := by
    have de : HasDerivAt E (2*d t*deriv d t + 2*deriv d t*deriv (deriv d) t) t := by
      simpa [E] using ((first hd t).pow 2).fun_add ((second hd t).pow 2)
    convert (((hasDerivAt_id' t).const_mul (-K)).exp.fun_mul de) using 1
    ring
  have ha : AntitoneOn W (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (show Continuous W from continuous_iff_continuousAt.mpr
        fun t => (dw t).continuousAt).continuousOn
    · exact fun t _ => (dw t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(dw t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (bound t ht))
  have hw := ha (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have h : Real.exp (-K*T) * E T ≤ 0 := by simpa [W, E, hd0, hd1] using hw
  have he := nonpos_of_mul_nonpos_right h (Real.exp_pos _)
  unfold E at he
  nlinarith [sq_nonneg (deriv d T)]

private lemma axis_ode (hn : 3 ≤ n) (j : Fin n) {v : Flat n → ℝ}
    (hv : radialSolution n R v) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (axis j v)) t =
      -(((n:ℝ)-1)/t) * deriv (axis j v) t - R / a n * (axis j v t) ^ p n := by
  have hn2 : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
  have ha : 0 < a n := by
    unfold a
    exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have h := hv.2.2.2.2 (t • EuclideanSpace.single j 1)
  rw [axis_lap j hv ht] at h
  change -a n * _ = R * (axis j v t) ^ p n at h
  apply mul_left_cancel₀ ha.ne'
  rw [mul_sub, ← mul_assoc (a n) (R / a n), mul_div_cancel₀ _ ha.ne']
  linarith

private lemma axis_unique (hn : 3 ≤ n) (j : Fin n) {v w : Flat n → ℝ}
    (hv : radialSolution n R v) (hw : radialSolution n R w)
    {T : ℝ} (hT : 0 ≤ T) : axis j v T = axis j w T := by
  let f := axis j v
  let g := axis j w
  let d := fun t => f t - g t
  have hf : ContDiff ℝ 2 f := axis_smooth j hv
  have hg : ContDiff ℝ 2 g := axis_smooth j hw
  let S := (f '' Icc 0 T) ∪ (g '' Icc 0 T)
  have hs : IsCompact S :=
    (isCompact_Icc.image hf.continuous).union (isCompact_Icc.image hg.continuous)
  let H := fun u : ℝ => R / a n * u ^ p n
  have hl : LocallyLipschitzOn S H := by
    intro u hu
    have hu0 : 0 < u := by
      rcases hu with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
      · exact hv.2.2.1 _
      · exact hw.2.2.1 _
    have hc : ContDiffAt ℝ 1 H u :=
      contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hu0.ne')
    obtain ⟨K, s, h, h'⟩ := hc.exists_lipschitzOnWith
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds h, h'⟩
  obtain ⟨K, hk⟩ := hl.exists_lipschitzOnWith_of_compact hs
  have dd : deriv d = fun t => deriv f t - deriv g t := by
    funext t
    exact ((first hf t).fun_sub (first hg t)).deriv
  have d0 : d 0 = 0 := by simp [d, f, g, axis, hv.2.1, hw.2.1]
  have d1 : deriv d 0 = 0 := by rw [dd]; simp [f, g, axis_zero j hv, axis_zero j hw]
  apply sub_eq_zero.mp
  apply zero_energy (d := d) (K := 2 + (K : ℝ)^2) (hf.sub hg) d0 d1 hT
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hz := hk.dist_le_mul (f t) (Or.inl (mem_image_of_mem f ht'))
    (g t) (Or.inr (mem_image_of_mem g ht'))
  rw [Real.dist_eq, Real.dist_eq] at hz
  have hn2 : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
  have hb : 0 ≤ ((n:ℝ)-1)/t := div_nonneg (by linarith) ht.1.le
  have dd' : deriv (deriv d) t =
      -(((n:ℝ)-1)/t) * deriv d t - (H (f t) - H (g t)) := by
    rw [dd, ((second hf t).fun_sub (second hg t)).deriv]
    unfold f g H
    rw [axis_ode hn j hv ht.1, axis_ode hn j hw ht.1]
    ring
  rw [dd']
  exact energy_estimate _ _ _ _ _ hb hz

theorem radialClassification : Specs.IndexGeometry.GEO12.Yamabe.radialClassificationType := by
  intro n hn R hR
  obtain ⟨hw, hle⟩ := bubble_spec hn hR
  refine ⟨hw, hle, ?_⟩
  intro v hv
  let j : Fin n := ⟨0, by omega⟩
  funext x
  have he : ‖x‖ = ‖‖x‖ • (EuclideanSpace.single j 1 : Flat n)‖ := by
    rw [axis_norm, abs_norm]
  exact (hv.2.2.2.1 _ _ he).trans ((axis_unique hn j hv hw (norm_nonneg x)).trans
    (hw.2.2.2.1 _ _ he.symm))

end IndexGeometry.GEO12.Yamabe
