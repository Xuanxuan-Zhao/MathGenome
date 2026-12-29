import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizingPlaneControl
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_FLAT_LIMIT

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.LeastTiltDecay
noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal
namespace A056.Varifold
open PlaneLimit
namespace PlaneControl
variable {N m : ℕ} {P Q : G N m} {V : Varifold (disk N) m} {F : ↥(disk N) → E N} {e : ℝ}
open Flat (gap_nonneg)

def d (P Q : G N m) := Real.sqrt (projectionGapSq P Q)

lemma dsq (P Q : G N m) : d P Q ^ 2 = projectionGapSq P Q :=
  Real.sq_sqrt (gap_nonneg _ _)

lemma sym (P Q : G N m) : projectionGapSq P Q = projectionGapSq Q P := by
  unfold projectionGapSq
  apply Finset.sum_congr rfl
  intro i _
  simp only [sub_apply, norm_sub_rev (P.val _)]

def vec (P Q : G N m) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => ‖(P.val - Q.val) (EuclideanSpace.basisFun (Fin N) ℝ i)‖

lemma vnorm (P Q : G N m) : ‖vec P Q‖ = d P Q := by
  simp [EuclideanSpace.norm_eq, vec, d, projectionGapSq]

lemma tri (P Q R : G N m) : d P R ≤ d P Q + d Q R := by
  rw [← vnorm, ← vnorm, ← vnorm]
  refine le_trans ?_ (norm_add_le (vec P Q) (vec Q R))
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  simp [vec, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _) 2

lemma sqtri (P Q R : G N m) : projectionGapSq P R ≤
    2 * (projectionGapSq P Q + projectionGapSq Q R) := by
  simp only [← dsq]
  have h : 0 ≤ d P R := Real.sqrt_nonneg _
  nlinarith [tri P Q R, sq_nonneg (d P Q - d Q R)]

abbrev B (N m : ℕ) := GrassmannBundle (disk N) m
def μ (V : Varifold (disk N) m) (x : E N) (r : ℝ) :=
  V.val.restrict {z : B N m | z.1.val ∈ ball x r}
def g (P : G N m) (z : B N m) := ENNReal.ofReal (projectionGapSq z.2 P)
def I (V : Varifold (disk N) m) (x : E N) (r : ℝ) (P : G N m) :=
  ∫⁻ z, g P z ∂μ V x r

lemma mass (V : Varifold (disk N) m) (x : E N) (r : ℝ) :
    μ V x r univ = V.ballMass x r := by
  rw [μ, Measure.restrict_apply_univ, ballMass, ambientWeight,
    Measure.map_apply measurable_subtype_coe measurableSet_ball, weight,
    Measure.map_apply measurable_fst (measurable_subtype_coe measurableSet_ball)]
  rfl

lemma combine {ν : Measure (B N m)} {f k : B N m → ℝ≥0∞}
    (h : ∀ z, f z ≤ ENNReal.ofReal 2 * (g P z + k z)) :
    ∫⁻ z, f z ∂ν ≤ ENNReal.ofReal 2 * ((∫⁻ z, g P z ∂ν) + ∫⁻ z, k z ∂ν) := by
  have hm : Measurable (g P) :=
    ((continuous_projectionGapSq P).measurable.comp measurable_snd).ennreal_ofReal
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm]

variable {x : E N} {r s a b l : ℝ}

lemma raw (hr : 0 < r) :
    V.tilt P x r ≤ ENNReal.ofReal a ↔
    I V x r P ≤ ENNReal.ofReal a * ENNReal.ofReal r ^ m :=
  ENNReal.div_le_iff (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

lemma shrink {y : E N} (hs : 0 < s) (h : ball x r ⊆ ball y s)
    (hsr : s ≤ 4*r) (ha : 0 ≤ a) (ht : V.tilt P y s ≤ ENNReal.ofReal a) :
    I V x r P ≤ ENNReal.ofReal (a * 4^m) * ENNReal.ofReal r ^ m := by
  have hi : I V x r P ≤ I V y s P :=
    lintegral_mono' (Measure.restrict_mono
      (show {z : B N m | z.1.val ∈ ball x r} ⊆ {z : B N m | z.1.val ∈ ball y s}
        from fun _ hz => h hz) (le_refl V.val)) le_rfl
  refine hi.trans (((raw hs).mp ht).trans ?_)
  rw [ENNReal.ofReal_mul ha, mul_assoc, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 4),
    ← mul_pow, ← ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_right (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal hsr) _) _

/-- Compare projections by integrating the squared triangle inequality
against the bundle measure on their common smaller ball. -/
lemma compare (hr : 0 < r)
    (hm : ENNReal.ofReal l * ENNReal.ofReal r ^ m ≤ V.ballMass x r)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : I V x r P ≤ ENNReal.ofReal a * ENNReal.ofReal r ^ m)
    (hq : I V x r Q ≤ ENNReal.ofReal b * ENNReal.ofReal r ^ m) :
    projectionGapSq P Q * l ≤ 2 * (a + b) := by
  have hc : ENNReal.ofReal (projectionGapSq P Q) * V.ballMass x r ≤
      ENNReal.ofReal 2 * (I V x r P + I V x r Q) := by
    rw [← mass, ← lintegral_const]
    apply combine
    intro z
    unfold g
    rw [← ENNReal.ofReal_add (gap_nonneg _ _) (gap_nonneg _ _),
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [sym z.2 P]
    exact sqtri _ _ _
  have he := (mul_le_mul_right hm (ENNReal.ofReal (projectionGapSq P Q))).trans
    (hc.trans (mul_le_mul_right (add_le_add hp hq) _))
  rw [← mul_assoc, ← add_mul, ← mul_assoc, ← ENNReal.ofReal_mul (gap_nonneg _ _),
    ← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_mul (by norm_num)] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ENNReal.mul_le_mul_iff_left (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp he)

lemma transfer (hr : 0 < r) (hl : 0 ≤ l)
    (hm : V.ballMass x r ≤ ENNReal.ofReal l * ENNReal.ofReal r ^ m)
    (ha : 0 ≤ a) (hp : V.tilt P x r ≤ ENNReal.ofReal a) (Q : G N m) :
    V.tilt Q x r ≤ ENNReal.ofReal (2 * (a + projectionGapSq P Q * l)) := by
  have hc : I V x r Q ≤ ENNReal.ofReal 2 *
      (I V x r P + ENNReal.ofReal (projectionGapSq P Q) * V.ballMass x r) := by
    rw [← mass, ← lintegral_const]
    apply combine
    intro z
    unfold g
    rw [← ENNReal.ofReal_add (gap_nonneg _ _) (gap_nonneg _ _),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (sqtri _ _ _)
  apply (raw hr).mpr
  refine hc.trans ((mul_le_mul_right (add_le_add ((raw hr).mp hp)
    (mul_le_mul_right hm _)) _).trans ?_)
  rw [← mul_assoc (ENNReal.ofReal (projectionGapSq P Q)), ← add_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (gap_nonneg _ _), ← ENNReal.ofReal_add ha
      (mul_nonneg (gap_nonneg _ _) hl), ← ENNReal.ofReal_mul (by norm_num)]

def K (m : ℕ) (c l : ℝ) := Real.sqrt (2 * (c + (c+1) * 4^m) / l)

lemma step {t c : ℝ} (hc : 0 < c) (he : 0 ≤ e) (ht : 0 ≤ t) (hr : 0 < r) (hl : 0 < l)
    (hm : ENNReal.ofReal l * ENNReal.ofReal r ^ m ≤ V.ballMass x r)
    (hp : V.tilt P x r ≤ ENNReal.ofReal (c * e * t^2))
    {y : E N} (hs : 0 < s) (h : ball x r ⊆ ball y s) (hsr : s ≤ 4*r)
    (hq : V.tilt Q y s ≤ ENNReal.ofReal ((c+1) * e * t^2)) :
    d P Q ≤ K m c l * Real.sqrt e * t := by
  have hq' := shrink hs h hsr (by positivity : 0 ≤ (c+1)*e*t^2) hq
  have hi := compare hr hm (by positivity : 0 ≤ c*e*t^2)
    (by positivity : 0 ≤ (c+1)*e*t^2*4^m) ((raw hr).mp hp) hq'
  unfold d K
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt he, Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_iff_left₀ hl).mp
  refine hi.trans (le_of_eq ?_)
  field_simp

lemma power {α : ℝ} (hr : 0 < r) :
    r ^ (2 * α) = (r ^ α)^2 := by
  rw [mul_comm, Real.rpow_mul hr.le, Real.rpow_two]

/-- Start the geometric progression at the requested radius. The extra term
`D * √e * r^α` pays for the comparison with the next larger ball. -/
lemma telescope {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (he : 0 ≤ e) (hl : 0 < l)
    (hx : x ∈ ball 0 (1/4))
    (hm : ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      ENNReal.ofReal l * ENNReal.ofReal r ^ m ≤ V.ballMass x r)
    (ht : V.tilt P 0 1 ≤ ENNReal.ofReal e)
    (hd : ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      (∃ Q, V.tilt Q x r = V.leastTilt x r) ∧
      V.leastTilt x r ≤ ENNReal.ofReal (c * e * r ^ (2 * α)))
    (hr : 0 < r) (hr' : r ≤ 1/2) (hq : V.tilt Q x r = V.leastTilt x r) :
    d Q P ≤ (K m c l + K m c l * 2^α / (2^α-1)) * Real.sqrt e := by
  let D := K m c l * 2^α / (2^α-1)
  have h2 : 1 < (2:ℝ)^α := Real.one_lt_rpow (by norm_num) hα
  have hK : 0 ≤ K m c l := Real.sqrt_nonneg _
  have hD : 0 ≤ D := div_nonneg (by positivity) (by linarith)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/4)/r) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hr] at hn
  suffices aux : d Q P + D * Real.sqrt e * r^α ≤ (K m c l + D) * Real.sqrt e from
    (le_add_of_nonneg_right (by positivity)).trans aux
  induction n generalizing r Q
  all_goals
    have hq' := hq.le.trans (hd r hr hr').2
    rw [power hr] at hq'
    by_cases h : 1/4 < r
    · have hsub : ball x r ⊆ ball 0 1 := by
        intro y hy
        exact mem_ball.mpr (by linarith [mem_ball.mp hx, mem_ball.mp hy, dist_triangle y x 0])
      have hp : V.tilt Q x r ≤ ENNReal.ofReal (c * e * (1:ℝ)^2) :=
        hq'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (Real.rpow_le_one hr.le (by linarith) hα.le) 2)
          (by positivity)))
      have hu : V.tilt P 0 1 ≤ ENNReal.ofReal ((c+1)*e*(1:ℝ)^2) :=
        ht.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
      have hi := step hc he zero_le_one hr hl (hm r hr hr') hp one_pos hsub (by linarith) hu
      rw [add_mul]
      exact add_le_add (by simpa using hi) (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hr.le (by linarith) hα.le))
    all_goals try (rw [pow_zero, one_mul] at hn; exact (h hn).elim)
  · rename_i n ih
    have hs : 0 < 2*r := by positivity
    have hs' : 2*r ≤ 1/2 := by linarith
    obtain ⟨⟨R,hR⟩,hu⟩ := hd _ hs hs'
    rw [power hs] at hu
    have ht' : V.tilt R x (2*r) ≤ ENNReal.ofReal ((c+1)*e*((2*r)^α)^2) :=
      hR.le.trans (hu.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith)))
    have ht'' : V.tilt Q x r ≤ ENNReal.ofReal (c*e*((2*r)^α)^2) :=
      hq'.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))
    have hi := step hc he (Real.rpow_nonneg hs.le α) hr hl (hm r hr hr') ht''
      hs (ball_subset_ball (by linarith)) (by linarith) ht'
    have hn' : 1/4 < 2^n*(2*r) := by rwa [pow_succ, mul_assoc] at hn
    have recu := ih hs hs' hR hn'
    have eq : K m c l * Real.sqrt e * (2*r)^α + D * Real.sqrt e * r^α =
        D * Real.sqrt e * (2*r)^α := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
      unfold D
      have hne : (2:ℝ)^α - 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith [tri Q R P]

def lower (m : ℕ) := Real.exp (-1) * (ω m).toReal
def upper (m : ℕ) := ((ω m).toReal + 1) * 2^m

/-- The global mass bound suffices at the endpoint omitted by flat limit. -/
lemma masses (h : V.UnitScale P F e) (he : e ≤ 1)
    (hx : x ∈ V.relativeSupport ∩ ball 0 (1/4))
    (hu : ∀ s : ℝ, 0 < s → s < 1/2 →
      V.ballMass x s ≤ (ω m + ENNReal.ofReal (1/4)) * ENNReal.ofReal s ^ m)
    (hr : 0 < r) (hr' : r ≤ 1/2) :
    ENNReal.ofReal (lower m) * ENNReal.ofReal r ^ m ≤ V.ballMass x r ∧
    V.ballMass x r ≤ ENNReal.ofReal (upper m) * ENNReal.ofReal r ^ m := by
  have hi : ball x r ⊆ disk N := ball_subset_closedBall.trans
    (Flat.inside (by linarith [mem_ball.mp hx.2]))
  constructor
  · obtain ⟨lam,hn,hf⟩ := Flat.localData h x r
    obtain ⟨z,hz,rfl⟩ := hx.1
    refine le_trans ?_ (ballMass_lower_of_integral V h.1 h.2.2.2.1 z hz r e hr hi
      lam hn F hf h.2.2.2.2.2.1.1.1.aestronglyMeasurable.restrict
      (ae_restrict_of_ae (bound h)))
    rw [lower, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (ω_lt_top m).ne]
    exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (by nlinarith))) _) _
  · have hw : ENNReal.ofReal ((ω m).toReal + 1) = ω m + 1 := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
        ENNReal.ofReal_toReal (ω_lt_top m).ne, ENNReal.ofReal_one]
    rw [upper, ENNReal.ofReal_mul (by positivity), hw]
    rcases hr'.lt_or_eq with hr'|rfl
    · refine (hu r hr hr').trans (mul_le_mul_left ?_ _)
      have h1 : ENNReal.ofReal (1/4) ≤ 1 := by
        simp
      exact (add_le_add le_rfl h1).trans (le_mul_of_one_le_right bot_le (ENNReal.one_le_ofReal.mpr
        (one_le_pow₀ (by norm_num))))
    · rw [mul_assoc, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ← mul_pow,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), show (2:ℝ)*(1/2) = 1 by norm_num,
        ENNReal.ofReal_one, one_pow, mul_one]
      have hu' : V.ballMass x (1/2) ≤ V.ballMass 0 1 := measure_mono hi
      exact hu'.trans (h.2.2.2.2.2.2.1.trans (add_le_add le_rfl
        (by simpa using ENNReal.ofReal_le_ofReal he)))

end PlaneControl
open PlaneControl

theorem minimizingPlaneControl_conditional (decay : LeastTiltSpec.leastTiltDecay) :
    PlaneControlSpec.minimizingPlaneControl := by
  intro N m hm hn
  obtain ⟨δ,η,α,c,hδ,_,_,hα,_,_,hc,hd⟩ := decay hm hn
  obtain ⟨u,hu,hflat⟩ := flatLimit (N := N) (m := m) (1/4) (by norm_num) (by norm_num)
  have hl : 0 < lower m := mul_pos (Real.exp_pos _)
    (ENNReal.toReal_pos (ω_pos m).ne' (ω_lt_top m).ne)
  have hU : 0 < upper m := by unfold upper; positivity
  let D := K m c (lower m) + K m c (lower m) * 2^α / (2^α-1)
  have hD : 0 ≤ D := by
    have hk : 0 ≤ K m c (lower m) := Real.sqrt_nonneg _
    have h2 : 0 < (2:ℝ)^α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)
    unfold D
    positivity
  let C := D + 2 * (c + D^2 * upper m)
  refine ⟨min δ (min u 1), C, by positivity, by unfold C; positivity, ?_⟩
  intro e he P V F h x hx r hr hr'
  obtain ⟨hδ',hu',he'⟩ := (show e ≤ δ ∧ e ≤ u ∧ e ≤ 1 by simpa only [le_min_iff] using he)
  have he0 := h.2.2.1
  have hh := ENNReal.ofReal_le_ofReal hu'
  have hv : V.UnitScale P F u :=
    ⟨hm,hn,hu.le,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1.trans (add_le_add le_rfl hh),h.2.2.2.2.2.2.2.1.trans hh,
      h.2.2.2.2.2.2.2.2.trans hh⟩
  have massB := (hflat P V F hv).2 x hx.2
  have decayB := hd e hδ' P V F h x hx
  have gap : ∀ Q, V.tilt Q x r = V.leastTilt x r → d Q P ≤ D * Real.sqrt e :=
    fun Q hq => telescope hα hc he0 hl hx.2
      (fun s hs hs' => (masses h he' hx massB hs hs').1) h.2.2.2.2.2.2.2.2
      (fun s hs hs' => ⟨(decayB s hs hs').1,(decayB s hs hs').2.2⟩) hr hr' hq
  constructor
  · intro Q hq
    exact (gap Q hq).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))
  obtain ⟨Q,hq⟩ := (decayB r hr hr').1
  have ht : V.tilt Q x r ≤ ENNReal.ofReal (c * e) :=
    hq.le.trans ((decayB r hr hr').2.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hr.le (by linarith)
        (by positivity)))))
  have hg := pow_le_pow_left₀ (show 0 ≤ d Q P from Real.sqrt_nonneg _) (gap Q hq) 2
  rw [dsq, mul_pow, Real.sq_sqrt he0] at hg
  refine (transfer hr hU.le (masses h he' hx massB hr hr').2
    (mul_nonneg hc.le he0) ht P).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold C
  nlinarith [mul_le_mul_of_nonneg_right hg hU.le, mul_nonneg hD he0]

end A056.Varifold

theorem _root_.«A056».«Varifold».«minimizingPlaneControl» : _root_.«A056».«Varifold».«PlaneControlSpec».«minimizingPlaneControl» :=
  @_root_.«A056».«Varifold».«minimizingPlaneControl_conditional» (@_root_.«A056».«Varifold».«leastTiltDecay»)
