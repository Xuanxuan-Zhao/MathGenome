import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRectangleDef
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRectangleAverage
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section

namespace YeChenII

open Set Metric Function Filter
open scoped Topology NNReal ContDiff
open RtRectangleAverageSpec (offset admissible indices inverseDomain signedIterate denominator
  coordinate LocalPowers SmoothCoordinate)

private theorem rectangle_open (X Y s : ℝ) : IsOpen (trimmedRectangle X Y s) := by
  exact (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

private theorem rectangle_convex (X Y s : ℝ) : Convex ℝ (trimmedRectangle X Y s) := by
  intro x hx y hy a b ha hb hab
  change |x.re| < X - s ∧ |x.im| < Y - s at hx
  change |y.re| < X - s ∧ |y.im| < Y - s at hy
  change |(a • x + b • y).re| < X - s ∧ |(a • x + b • y).im| < Y - s
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (show |x.re| ≤ max |x.re| |y.re| from le_max_left ..) ha
    have h₂ := mul_le_mul_of_nonneg_left (show |y.re| ≤ max |x.re| |y.re| from le_max_right ..) hb
    calc
      |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le ..
      _ ≤ (a + b) * max |x.re| |y.re| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, add_mul]
        exact add_le_add h₁ h₂
      _ < X - s := by rw [hab, one_mul]; exact max_lt hx.1 hy.1
  · have h₁ := mul_le_mul_of_nonneg_left (show |x.im| ≤ max |x.im| |y.im| from le_max_left ..) ha
    have h₂ := mul_le_mul_of_nonneg_left (show |y.im| ≤ max |x.im| |y.im| from le_max_right ..) hb
    calc
      |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le ..
      _ ≤ (a + b) * max |x.im| |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, add_mul]
        exact add_le_add h₁ h₂
      _ < Y - s := by rw [hab, one_mul]; exact max_lt hx.2 hy.2

private theorem rectangle_margin {X Y s t : ℝ} {z w : ℂ}
    (hz : z ∈ trimmedRectangle X Y s) (hw : ‖w - z‖ ≤ s - t) :
    w ∈ trimmedRectangle X Y t := by
  change |z.re| < X - s ∧ |z.im| < Y - s at hz
  change |w.re| < X - t ∧ |w.im| < Y - t
  have hr := (Complex.abs_re_le_norm (w - z)).trans hw
  have hi := (Complex.abs_im_le_norm (w - z)).trans hw
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  constructor
  · have h := abs_add_le (w.re - z.re) z.re
    rw [sub_add_cancel] at h
    linarith
  · have h := abs_add_le (w.im - z.im) z.im
    rw [sub_add_cancel] at h
    linarith

private theorem derivative_of_bounded_holomorphic {f : ℂ → ℂ} {z : ℂ} {R B : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball z R))
    (hB : ∀ w ∈ ball z R, ‖f w‖ ≤ B) :
    ‖deriv f z‖ ≤ 2 * B / R := by
  apply Complex.norm_deriv_le_div_of_mapsTo_ball hf _ hR
  intro w hw
  rw [mem_closedBall, dist_eq_norm]
  have hz := hB z (mem_ball_self hR)
  exact (norm_sub_le _ _).trans (by linarith [hB w hw])

private theorem bounded_perturbation_inverse {s : Set ℂ} {E : ℂ → ℂ} {a : ℂ}
    {B R : ℝ} {k : ℝ≥0} (hB : ∀ x ∈ s, ‖E x‖ ≤ B) (hBR : B ≤ R)
    (hR : 0 ≤ R) (hball : closedBall a R ⊆ s) (hLip : LipschitzOnWith k E s) (hk : k < 1) :
    ∃! u, u ∈ closedBall a R ∧ u + E u = a := by
  have hmaps : MapsTo (fun u => a - E u) (closedBall a R) (closedBall a R) := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm]
    simpa using (hB u (hball hu)).trans hBR
  have hcontract : ContractingWith k (hmaps.restrict (fun u => a - E u)
      (closedBall a R) (closedBall a R)) := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (a - E u) (a - E v) ≤ (k : ℝ) * dist (u : ℂ) v
    rw [dist_eq_norm, show a - E u - (a - E v) = -(E u - E v) by abel, norm_neg,
      ← dist_eq_norm]
    exact hLip.dist_le_mul _ (hball u.2) _ (hball v.2)
  let : CompleteSpace (closedBall a R) := isClosed_closedBall.completeSpace_coe
  let : Nonempty (closedBall a R) := ⟨⟨a, mem_closedBall_self hR⟩⟩
  have hfixed := hcontract.fixedPoint_isFixedPt
  let u := hcontract.fixedPoint
  have hu : a - E (u : ℂ) = (u : ℂ) := congrArg Subtype.val hfixed
  refine ⟨u, ⟨u.2, by linear_combination -hu⟩, ?_⟩
  intro v hv
  let v' : closedBall a R := ⟨v, hv.1⟩
  have hv' : IsFixedPt (hmaps.restrict (fun u => a - E u)
      (closedBall a R) (closedBall a R)) v' := by
    apply Subtype.ext
    change a - E v = v
    linear_combination -hv.2
  exact congrArg Subtype.val (hcontract.fixedPoint_unique hv')


private theorem rectangle_inverse {X Y r d ε : ℝ} {P : ℂ → ℂ}
    (hr : 0 < r) (hε : 0 ≤ ε) (hsmall : 16 * (ε * |d|) ≤ r)
    (hP : DiskSpec.HolomorphicOn (trimmedRectangle X Y 0) P)
    (hstep : ∀ z ∈ trimmedRectangle X Y 0, ‖P z - z - (d : ℂ)‖ ≤ ε * |d|) :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (inverseDomain X Y r d) ∧
      (∀ w ∈ inverseDomain X Y r d, ∃! u, u ∈ trimmedRectangle X Y 0 ∧
        ‖u - (w - (d : ℂ))‖ ≤ 2 * ε * |d| ∧ P u = w) ∧
      ∀ w ∈ inverseDomain X Y r d, Q w ∈ trimmedRectangle X Y 0 ∧
        ‖Q w - (w - (d : ℂ))‖ ≤ 2 * ε * |d| ∧ P (Q w) = w := by
  classical
  let S := trimmedRectangle X Y (r / 4)
  let E : ℂ → ℂ := fun z => P z - z - (d : ℂ)
  have hS : S ⊆ trimmedRectangle X Y 0 := by
    intro z hz
    apply rectangle_margin hz
    rw [sub_self, norm_zero]
    linarith
  have hder : ∀ z ∈ S, ‖deriv E z‖ ≤ 1 / 2 := by
    intro z hz
    have hsub : ball z (r / 4) ⊆ trimmedRectangle X Y 0 := by
      intro u hu
      apply rectangle_margin hz
      rw [mem_ball, dist_eq_norm] at hu
      linarith
    have hDP : DifferentiableOn ℂ P (ball z (r / 4)) :=
      fun u hu => (hP.2 u (hsub hu)).differentiableWithinAt
    have hdiff : DifferentiableOn ℂ E (ball z (r / 4)) :=
      (hDP.sub differentiableOn_id).sub_const _
    apply (derivative_of_bounded_holomorphic (by positivity) hdiff
      (fun u hu => hstep u (hsub hu))).trans
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hLip : LipschitzOnWith (1 / 2 : ℝ≥0) E S := by
    refine (rectangle_convex X Y (r / 4)).lipschitzOnWith_of_nnnorm_deriv_le
      (𝕜 := ℂ) (fun z hz => ((hP.2 z (hS hz)).sub differentiableAt_id).sub_const _)
      (fun z hz => ?_)
    exact_mod_cast hder z hz
  have hnonneg : 0 ≤ ε * |d| := mul_nonneg hε (abs_nonneg _)
  have hex : ∀ w ∈ inverseDomain X Y r d,
      ∃! u, u ∈ closedBall (w - (d : ℂ)) (2 * (ε * |d|)) ∧ u + E u = w - (d : ℂ) := by
    intro w hw
    have hball : closedBall (w - (d : ℂ)) (2 * (ε * |d|)) ⊆ S := by
      intro u hu
      apply rectangle_margin hw
      rw [mem_closedBall, dist_eq_norm] at hu
      linarith
    exact bounded_perturbation_inverse (fun u hu => hstep u (hS hu))
      (by linarith) (by positivity) hball hLip (by norm_num)
  have huS : ∀ w ∈ inverseDomain X Y r d, ∀ u,
      ‖u - (w - (d : ℂ))‖ ≤ 2 * ε * |d| → u ∈ S := by
    intro w hw u hu
    apply rectangle_margin hw
    calc
      _ ≤ 2 * ε * |d| := hu
      _ = 2 * (ε * |d|) := by ring
      _ ≤ _ := by linarith
  have hex' : ∀ w ∈ inverseDomain X Y r d, ∃! u, u ∈ trimmedRectangle X Y 0 ∧
      ‖u - (w - (d : ℂ))‖ ≤ 2 * ε * |d| ∧ P u = w := by
    intro w hw
    rcases hex w hw with ⟨u, ⟨hub, hue⟩, huniq⟩
    rw [mem_closedBall, dist_eq_norm, ← mul_assoc] at hub
    have hPu : P u = w := by dsimp [E] at hue; linear_combination hue
    refine ⟨u, ⟨hS (huS w hw u hub), hub, hPu⟩, ?_⟩
    intro v hv
    apply huniq
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, ← mul_assoc]
      exact hv.2.1
    · dsimp [E]; linear_combination hv.2.2
  let Q : ℂ → ℂ := fun w =>
    if hw : w ∈ inverseDomain X Y r d then (hex' w hw).exists.choose else 0
  have hQ : ∀ w ∈ inverseDomain X Y r d, Q w ∈ trimmedRectangle X Y 0 ∧
      ‖Q w - (w - (d : ℂ))‖ ≤ 2 * ε * |d| ∧ P (Q w) = w := by
    intro w hw
    simpa only [Q, dite_eq_left hw] using (hex' w hw).exists.choose_spec
  have hQS : MapsTo Q (inverseDomain X Y r d) S :=
    fun w hw => huS w hw _ (hQ w hw).2.1
  have hQLip : LipschitzOnWith (2 : ℝ≥0) Q (inverseDomain X Y r d) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hLip.dist_le_mul _ (hQS hx) _ (hQS hy)
    rw [dist_eq_norm, dist_eq_norm] at h ⊢
    have heq : Q x - Q y = (x - y) - (E (Q x) - E (Q y)) := by
      dsimp [E]
      rw [(hQ x hx).2.2, (hQ y hy).2.2]
      ring
    have ht := norm_sub_le (x - y) (E (Q x) - E (Q y))
    rw [← heq] at ht
    norm_num at h ⊢
    linarith
  have hopen : IsOpen (inverseDomain X Y r d) :=
    (rectangle_open X Y (r / 2)).preimage (continuous_id.sub continuous_const)
  refine ⟨Q, ?_, hex', hQ⟩
  intro w hw
  have hcont := (hQLip.continuousOn w hw).continuousAt (hopen.mem_nhds hw)
  have hp := (hP.2 _ (hS (hQS hw))).hasDerivAt
  have hne : deriv P (Q w) ≠ 0 := by
    intro hz
    have he := ((hp.sub (hasDerivAt_id _)).sub_const (d : ℂ)).deriv
    change deriv E (Q w) = _ at he
    have hb := hder _ (hQS hw)
    rw [he, hz] at hb
    norm_num at hb
  exact (HasDerivAt.of_local_left_inverse hcont hp hne
    (Filter.mem_of_superset (hopen.mem_nhds hw) fun v hv => (hQ v hv).2.2)).differentiableAt.differentiableWithinAt


private theorem iterate_perturbation {f : ℂ → ℂ} {S U : Set ℂ} {a : ℂ} {B : ℝ}
    (hf : DifferentiableOn ℂ f S) (hb : ∀ u ∈ S, ‖f u - u - a‖ ≤ B)
    {N : ℕ} (hballs : ∀ w ∈ U, ∀ n ≤ N, closedBall (w + (n : ℂ) * a) (n * B) ⊆ S) :
    ∀ n ≤ N, DifferentiableOn ℂ (f^[n]) U ∧
      ∀ w ∈ U, ‖f^[n] w - w - (n : ℂ) * a‖ ≤ n * B := by
  intro n hn
  induction n with
  | zero => simp [differentiableOn_id]
  | succ n ih =>
    obtain ⟨hdiff, herror⟩ := ih (Nat.le_of_succ_le hn)
    have hm : MapsTo (f^[n]) U S := by
      intro w hw
      apply hballs w hw n (Nat.le_of_succ_le hn)
      rw [mem_closedBall, dist_eq_norm, sub_add_eq_sub_sub]
      exact herror w hw
    rw [iterate_succ']
    refine ⟨hf.comp hdiff hm, fun w hw => ?_⟩
    change ‖f (f^[n] w) - w - ((n + 1 : ℕ) : ℂ) * a‖ ≤ ((n + 1 : ℕ) : ℝ) * B
    push_cast
    calc
      _ = ‖(f (f^[n] w) - f^[n] w - a) + (f^[n] w - w - (n : ℂ) * a)‖ := by
        congr 1
        ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hb _ (hm hw), herror w hw])

private theorem rectangle_step_maps {X Y r d ε : ℝ} {P : ℂ → ℂ}
    (hr : 0 < r) (hsmall : (1 + ε) * |d| ≤ r)
    (hstep : ∀ z ∈ trimmedRectangle X Y 0, ‖P z - z - (d : ℂ)‖ ≤ ε * |d|) :
    MapsTo P (trimmedRectangle X Y (2 * r)) (trimmedRectangle X Y r) := by
  intro z hz
  have h0 : z ∈ trimmedRectangle X Y 0 := rectangle_margin hz (by simp; linarith)
  apply rectangle_margin hz
  calc
    ‖P z - z‖ = ‖(P z - z - (d : ℂ)) + (d : ℂ)‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (hstep z h0) (by rw [Complex.norm_real, Real.norm_eq_abs])
    _ ≤ _ := by rw [add_mul, one_mul] at hsmall; linarith

private theorem rectangle_ideal_iterates {X Y r : ℝ} {z a : ℂ} {N : ℕ}
    (hz : z ∈ trimmedRectangle X Y r)
    (hN : z + (N : ℂ) * a ∈ trimmedRectangle X Y r) :
    ∀ n ≤ N, z + (n : ℂ) * a ∈ trimmedRectangle X Y r := by
  intro n hn
  by_cases h : N = 0
  · have hn0 : n = 0 := by omega
    simpa [hn0] using hz
  have hpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero h
  let t : ℝ := (n : ℝ) / N
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ hpos).2
    simpa using (show (n : ℝ) ≤ N by exact_mod_cast hn)
  have htN : t * (N : ℝ) = n := by
    dsimp [t]
    exact div_mul_cancel₀ _ hpos.ne'
  have heq : (1 - t) • z + t • (z + (N : ℂ) * a) = z + (n : ℂ) * a := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    have hc : (t : ℂ) * (N : ℂ) = (n : ℂ) := by exact_mod_cast htN
    linear_combination a * hc
  rw [← heq]
  exact rectangle_convex X Y r hz hN (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)


private theorem rectangle_offset_mem {X Y r d : ℝ} {z : ℂ} {m : ℤ}
    (hz : z ∈ trimmedRectangle X Y r) (hm : admissible X d z m) (hrX : r < X / 2) :
    z + offset d m ∈ trimmedRectangle X Y r := by
  change |z.re + (m : ℝ) * d| ≤ X / 2 at hm
  change |z.re| < X - r ∧ |z.im| < Y - r at hz
  change |(z + offset d m).re| < X - r ∧ |(z + offset d m).im| < Y - r
  simp only [offset, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, add_zero]
  exact ⟨hm.trans_lt (by linarith), hz.2⟩

private theorem rectangle_index_bound {X Y r d upper : ℝ} {z : ℂ} {m : ℤ}
    (hz : z ∈ trimmedRectangle X Y r) (hm : admissible X d z m)
    (hr : 0 < r) (hX : X ≤ upper) :
    |(m : ℝ) * d| ≤ 2 * upper := by
  change |z.re + (m : ℝ) * d| ≤ X / 2 at hm
  change |z.re| < X - r ∧ |z.im| < Y - r at hz
  have h := abs_sub_le (z.re + (m : ℝ) * d) 0 z.re
  rw [sub_zero, add_sub_cancel_left, zero_sub, abs_neg] at h
  linarith [abs_nonneg z.re, hz.1]

private theorem iterate_balls_in_rectangle {X Y r d B : ℝ} {z a : ℂ} {N : ℕ}
    (hz : z ∈ trimmedRectangle X Y r)
    (hN : z + (N : ℂ) * a ∈ trimmedRectangle X Y r)
    (hB : 0 ≤ B) (hNB : (N : ℝ) * B ≤ r / 8) (hd : |d| ≤ r / 8) :
    ∀ w ∈ ball z (r / 4), ∀ n ≤ N,
      closedBall (w + (n : ℂ) * a) (n * B) ⊆
        trimmedRectangle X Y 0 ∩ inverseDomain X Y r d := by
  intro w hw n hn u hu
  have hc := rectangle_ideal_iterates hz hN n hn
  rw [mem_ball, dist_eq_norm] at hw
  rw [mem_closedBall, dist_eq_norm] at hu
  have hnb : (n : ℝ) * B ≤ r / 8 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hB).trans hNB
  have hnorm : ‖u - (z + (n : ℂ) * a)‖ ≤ r / 4 + r / 8 := calc
    _ = ‖(u - (w + (n : ℂ) * a)) + (w - z)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith
  have hshift : ‖u - (d : ℂ) - (z + (n : ℂ) * a)‖ ≤ r / 2 := calc
    _ = ‖(u - (z + (n : ℂ) * a)) - (d : ℂ)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  exact ⟨rectangle_margin hc (by linarith [abs_nonneg d]),
    rectangle_margin hc (by linarith)⟩

private theorem signed_orbit_estimate {X Y r d B : ℝ} {P Q : ℂ → ℂ}
    (hrX : r < X / 2) (hB : 0 ≤ B) (hd : |d| ≤ r / 8)
    (hP : DifferentiableOn ℂ P (trimmedRectangle X Y 0))
    (hQ : DifferentiableOn ℂ Q (inverseDomain X Y r d))
    (hPstep : ∀ z ∈ trimmedRectangle X Y 0, ‖P z - z - (d : ℂ)‖ ≤ B)
    (hQstep : ∀ z ∈ inverseDomain X Y r d, ‖Q z - (z - (d : ℂ))‖ ≤ B)
    {z : ℂ} {m : ℤ} (hz : z ∈ trimmedRectangle X Y r)
    (hm : admissible X d z m) (hmB : B * |(m : ℝ)| ≤ r / 8) :
    DifferentiableOn ℂ (signedIterate P Q m) (ball z (r / 4)) ∧
    ∀ w ∈ ball z (r / 4), ∀ j : ℤ, min 0 m ≤ j → j ≤ max 0 m →
      signedIterate P Q j w ∈ trimmedRectangle X Y 0 ∧
      signedIterate P Q j w ∈ inverseDomain X Y r d ∧
      ‖signedIterate P Q j w - w - offset d j‖ ≤ B * |(j : ℝ)| := by
  have hzm := rectangle_offset_mem hz hm hrX
  by_cases hm0 : 0 ≤ m
  · have hmt : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
    have hmc : (m.toNat : ℂ) = (m : ℂ) := by exact_mod_cast hmt
    have hmr : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast hmt
    have hball := iterate_balls_in_rectangle (a := (d : ℂ)) (d := d) (N := m.toNat) hz
      (by simpa [hmc, offset] using hzm) hB
      (by rw [hmr, mul_comm, ← abs_of_nonneg (show (0 : ℝ) ≤ m by exact_mod_cast hm0)]; exact hmB) hd
    have hi := iterate_perturbation hP hPstep
      (fun w hw n hn u hu => (hball w hw n hn hu).1)
    have hmself := hi m.toNat le_rfl
    refine ⟨by simpa [signedIterate, hm0] using hmself.1, ?_⟩
    intro w hw j hj hj'
    rw [min_eq_left hm0] at hj
    rw [max_eq_right hm0] at hj'
    have hjt : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
    have hjc : (j.toNat : ℂ) = (j : ℂ) := by exact_mod_cast hjt
    have hjr : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast hjt
    have hjN : j.toNat ≤ m.toNat := by omega
    have he := (hi _ hjN).2 w hw
    have hb : (P^[j.toNat]) w ∈ closedBall (w + (j.toNat : ℂ) * (d : ℂ)) (j.toNat * B) := by
      simpa only [mem_closedBall, dist_eq_norm, sub_add_eq_sub_sub] using he
    have hmem := hball w hw _ hjN hb
    refine ⟨by simpa [signedIterate, hj] using hmem.1,
      by simpa [signedIterate, hj] using hmem.2, ?_⟩
    simpa [signedIterate, hj, hjc, hjr, offset, mul_comm B,
      abs_of_nonneg (show (0 : ℝ) ≤ j by exact_mod_cast hj)] using he
  · have hm' : m ≤ 0 := le_of_lt (lt_of_not_ge hm0)
    have hmt : (m.natAbs : ℤ) = -m := by omega
    have hmc : (m.natAbs : ℂ) = -(m : ℂ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (fun n : ℤ => (n : ℂ)) hmt
    have hmr : (m.natAbs : ℝ) = -(m : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (fun n : ℤ => (n : ℝ)) hmt
    have hball := iterate_balls_in_rectangle (a := -(d : ℂ)) (d := d) (N := m.natAbs) hz
      (by simpa [hmc, offset] using hzm) hB
      (by rw [hmr, mul_comm, ← abs_of_nonpos (show (m : ℝ) ≤ 0 by exact_mod_cast hm')]; exact hmB) hd
    have hi := iterate_perturbation hQ
      (by
        intro w hw
        rw [show Q w - w - -(d : ℂ) = Q w - (w - (d : ℂ)) by abel]
        exact hQstep w hw)
      (fun w hw n hn u hu => (hball w hw n hn hu).2)
    refine ⟨by simpa [signedIterate, hm0] using (hi m.natAbs le_rfl).1, ?_⟩
    intro w hw j hj hj'
    rw [min_eq_right hm'] at hj
    rw [max_eq_left hm'] at hj'
    have hjt : (j.natAbs : ℤ) = -j := by omega
    have hjc : (j.natAbs : ℂ) = -(j : ℂ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (fun n : ℤ => (n : ℂ)) hjt
    have hjr : (j.natAbs : ℝ) = -(j : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (fun n : ℤ => (n : ℝ)) hjt
    have hjN : j.natAbs ≤ m.natAbs := by omega
    have he := (hi _ hjN).2 w hw
    have hb : (Q^[j.natAbs]) w ∈ closedBall (w + (j.natAbs : ℂ) * -(d : ℂ)) (j.natAbs * B) := by
      simpa only [mem_closedBall, dist_eq_norm, sub_add_eq_sub_sub] using he
    have hmem := hball w hw _ hjN hb
    have heq : signedIterate P Q j = Q^[j.natAbs] := by
      by_cases h : 0 ≤ j
      · have hj0 : j = 0 := le_antisymm hj' h
        simp [hj0, signedIterate]
      · simp [signedIterate, h]
    refine ⟨heq.symm ▸ hmem.1, heq.symm ▸ hmem.2, ?_⟩
    simpa [heq, hjc, hjr, offset, mul_comm B,
      abs_of_nonpos (show (j : ℝ) ≤ 0 by exact_mod_cast hj')] using he


private theorem signed_iterate_reindex (P Q : ℂ → ℂ) {z : ℂ}
    (h : Q (P z) = z) (m : ℤ) :
    signedIterate P Q m (P z) = signedIterate P Q (m + 1) z := by
  have hm : ∀ n : ℕ, signedIterate P Q (-(n : ℤ)) = Q^[n] := by
    intro n
    cases n with
    | zero => simp [signedIterate]
    | succ n =>
      rw [signedIterate, ite_eq_right (by omega), Int.natAbs_neg, Int.natAbs_natCast]
  cases m with
  | ofNat n =>
    have he : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    change signedIterate P Q (n : ℤ) (P z) = signedIterate P Q ((n : ℤ) + 1) z
    rw [he]
    have h₁ : 0 ≤ (n : ℤ) := by omega
    have h₂ : 0 ≤ ((n + 1 : ℕ) : ℤ) := by omega
    simp only [signedIterate, ite_eq_left h₁, ite_eq_left h₂, Int.toNat_natCast, iterate_succ_apply]
  | negSucc n =>
    have he : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    have he' : Int.negSucc n + 1 = -(n : ℤ) := by omega
    rw [he', he, hm, hm, iterate_succ_apply, h]

/-- The signed powers share one inverse branch on the trimmed inverse domain. -/
theorem localPowers : RtRectangleAverageSpec.localPowers_type := by
  intro lower upper hl hlu
  have hu : 0 < upper := hl.trans_le hlu
  let A := upper + 1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨min (lower / 4) (1 / (64 * A)), 32 * upper, lt_min (by positivity) (by positivity),
    by positivity, ?_⟩
  intro X Y r d ε P hdata hε'
  obtain ⟨⟨-, hlX, hXu, -, -⟩, ⟨hr, hr0, hd, hdr, hε, hεr⟩, hP, herr⟩ := hdata
  have hrA : r < 1 / (64 * A) := hr0.trans_le (min_le_right ..)
  have hrL : r < lower / 4 := hr0.trans_le (min_le_left ..)
  have hAr : r * (64 * A) < 1 := (lt_div_iff₀ (by positivity)).1 hrA
  have hr32 : r < 1 / 32 := by
    have hh := mul_pos hr hu
    dsimp [A] at hAr
    nlinarith only [hh, hAr]
  have he2 : ε ≤ r ^ 2 := hεr.trans (pow_le_pow_of_le_one hr.le (by linarith) (by norm_num))
  have hr2 : r ^ 2 ≤ r / 32 := by nlinarith [mul_nonneg hr.le (show 0 ≤ 1/32-r by linarith)]
  have hd8 : |d| ≤ r / 8 := by linarith
  have hs : 16 * (ε * |d|) ≤ r := by
    have he1 : ε ≤ 1 := by linarith
    have := mul_le_mul_of_nonneg_right he1 (abs_nonneg d)
    linarith
  have horbitMargin : (4 * upper) * ε ≤ r / 8 := by
    have he : ε ≤ r := by linarith
    dsimp [A] at hAr
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 4 * upper by positivity)
    nlinarith
  obtain ⟨Q, hQdiff, hQuniq, hQ⟩ := rectangle_inverse hr hε hs hP herr
  have hPdiff : DifferentiableOn ℂ P (trimmedRectangle X Y 0) :=
    fun z hz => (hP.2 z hz).differentiableWithinAt
  let B := 2 * ε * |d|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hPstep : ∀ z ∈ trimmedRectangle X Y 0, ‖P z - z - (d : ℂ)‖ ≤ B := by
    intro z hz
    have hh := herr z hz
    dsimp [B]
    nlinarith [mul_nonneg hε (abs_nonneg d)]
  have horbit := fun z hz m hm =>
    signed_orbit_estimate (show r < X / 2 by linarith) hB hd8 hPdiff hQdiff hPstep
      (fun w hw => (hQ w hw).2.1) (z := z) (m := m) hz hm
      (show B * |(m : ℝ)| ≤ r / 8 by
        have hb := rectangle_index_bound hz hm hr hXu
        rw [abs_mul] at hb
        calc
          _ = (2 * ε) * (|(m : ℝ)| * |d|) := by dsimp [B]; ring
          _ ≤ (2 * ε) * (2 * upper) := by gcongr
          _ = (4 * upper) * ε := by ring
          _ ≤ _ := horbitMargin)
  have hv : ∀ z ∈ trimmedRectangle X Y r, ∀ m : ℤ, admissible X d z m →
      ∀ w ∈ ball z (r / 4), ‖signedIterate P Q m w - w - offset d m‖ ≤ (4 * upper) * ε := by
    intro z hz m hm w hw
    have he := (horbit z hz m hm).2 w hw m (min_le_right ..) (le_max_right ..)
    have hb := rectangle_index_bound hz hm hr hXu
    rw [abs_mul] at hb
    calc
      _ ≤ B * |(m : ℝ)| := he.2.2
      _ = (2 * ε) * (|(m : ℝ)| * |d|) := by dsimp [B]; ring
      _ ≤ (2 * ε) * (2 * upper) := by gcongr
      _ = _ := by ring
  refine ⟨Q, ⟨hQdiff, hQuniq, hQ, fun z hz m hm => (horbit z hz m hm).1,
    ?_, ?_, ?_, ?_⟩⟩
  · intro z hz m hm w hw j hj hj'
    have he := (horbit z hz m hm).2 w hw j hj hj'
    refine ⟨he.1, fun hjn => ?_, ?_⟩
    · have hj1 : min 0 m ≤ j + 1 := by omega
      have hj2 : j + 1 ≤ max 0 m := by omega
      exact ((horbit z hz m hm).2 w hw (j + 1) hj1 hj2).2.1
    · convert he.2.2 using 1
      rw [abs_mul]; dsimp [B]; ring
  · intro z hz m hm w hw
    exact (hv z hz m hm w hw).trans (by nlinarith only [mul_nonneg hu.le hε])
  · intro z hz m hm
    let F := signedIterate P Q m
    let E := fun w : ℂ => F w - w - offset d m
    have hF : DifferentiableOn ℂ F (ball z (r / 4)) := (horbit z hz m hm).1
    have hE : DifferentiableOn ℂ E (ball z (r / 4)) :=
      (hF.sub differentiableOn_id).sub_const _
    have hb := derivative_of_bounded_holomorphic (show 0 < r / 4 by positivity)
      hE (hv z hz m hm)
    have he := (((hF z (mem_ball_self (show 0 < r / 4 by positivity))).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (show 0 < r / 4 by positivity)))).hasDerivAt.sub
      (hasDerivAt_id z)).sub_const (offset d m)
    have he' : HasDerivAt E (deriv F z - 1) z := he
    rw [he'.deriv] at hb
    change ‖deriv F z - 1‖ ≤ _
    convert hb using 1
    ring
  · intro z hz m _ _
    apply signed_iterate_reindex
    have hz0 : z ∈ trimmedRectangle X Y 0 := rectangle_margin hz (by simp; linarith)
    have herrz := herr z hz0
    have heq : z - (P z - (d : ℂ)) = -(P z - z - (d : ℂ)) := by abel
    have hdom : P z ∈ inverseDomain X Y r d := by
      apply rectangle_margin hz (w := P z - (d : ℂ))
      rw [show P z - (d : ℂ) - z = P z - z - (d : ℂ) by abel]
      linarith
    obtain ⟨u, hu, huniq⟩ := hQuniq (P z) hdom
    rw [huniq _ (hQ (P z) hdom)]
    symm
    apply huniq
    refine ⟨hz0, ?_, rfl⟩
    rw [heq, norm_neg]
    exact hPstep z hz0


private theorem mem_rectangle_indices {X Y r d : ℝ} {z : ℂ} {m : ℤ}
    (hz : z ∈ trimmedRectangle X Y r) (hr : 0 < r) (hd : 0 < |d|) :
    m ∈ indices X d z ↔ admissible X d z m := by
  classical
  simp only [indices, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hm
  have hu := rectangle_index_bound hz hm hr (le_refl X)
  rw [abs_mul, ← le_div_iff₀ hd] at hu
  have habs : |(m : ℝ)| ≤ (⌈2 * X / |d|⌉ : ℤ) := hu.trans (Int.le_ceil _)
  rw [abs_le] at habs
  exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

private theorem cutoff_uniform {lower : ℝ} (hl : 0 < lower) :
    ∃ L : ℝ, 0 < L ∧ ∀ X ≥ lower, ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1 ∧ |deriv χ x| ≤ L) ∧
      tsupport χ ⊆ Ioo (-(X / 3)) (X / 3) ∧
      ∀ x ∈ Icc (-(X / 4)) (X / 4), χ x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 10, by norm_num, by norm_num⟩
  have hcomp : HasCompactSupport (deriv (b : ℝ → ℝ)) := b.hasCompactSupport.deriv
  have hb : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  have hcont : Continuous (deriv (b : ℝ → ℝ)) := hb.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuous hcont
  refine ⟨(|M| + 1) / lower, by positivity, ?_⟩
  intro X hX
  have hx : 0 < X := hl.trans_le hX
  let χ : ℝ → ℝ := fun x => b (x / X)
  have hxDiff : ContDiff ℝ ∞ (fun x : ℝ => x / X) := contDiff_id.div_const _
  refine ⟨χ, b.contDiff.comp hxDiff, ?_, ?_, ?_⟩
  · intro x
    refine ⟨b.nonneg, b.le_one, ?_⟩
    have hd := ((hb.differentiable (by simp) (x / X)).hasDerivAt.comp x
      ((hasDerivAt_id x).div_const X)).deriv
    change |deriv χ x| ≤ _
    change deriv χ x = _ at hd
    rw [hd, abs_mul, one_div, abs_inv, abs_of_pos hx, ← div_eq_mul_inv]
    have hMx : |deriv (b : ℝ → ℝ) (x / X)| ≤ M := by simpa [Real.norm_eq_abs] using hM (x / X)
    exact ((div_le_div_iff_of_pos_right hx).2
      (hMx.trans ((le_abs_self M).trans (by linarith)))).trans
      (div_le_div_of_nonneg_left (by positivity) hl hX)
  · have hs : Function.support χ ⊆ Icc (-(3 * X / 10)) (3 * X / 10) := by
      intro x h
      change x / X ∈ Function.support (b : ℝ → ℝ) at h
      rw [b.support_eq, mem_ball, Real.dist_eq, sub_zero] at h
      change |x / X| < 3 / 10 at h
      rw [abs_div, abs_of_pos hx, div_lt_iff₀ hx, abs_lt] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    intro x h
    have h' := closure_minimal hs isClosed_Icc h
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  · intro x hx'
    apply b.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hx, div_le_iff₀ hx]
    change |x| ≤ 1 / 4 * X
    rw [abs_le]
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

private theorem coordinate_value_bound {X d B : ℝ} {χ : ℝ → ℝ} {F : ℤ → ℂ → ℂ}
    {z : ℂ} (hχ : ∀ x, 0 ≤ χ x) (hden : 0 < denominator X d χ F z)
    (he : ∀ m ∈ indices X d z, ‖F m z - z - offset d m‖ ≤ B) :
    ‖coordinate X d χ F z - z‖ ≤ B := by
  classical
  let s := indices X d z
  let w := fun m => χ (F m z).re
  let D := denominator X d χ F z
  have hD : (D : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
  have heq : coordinate X d χ F z - z =
      (∑ m ∈ s, (w m : ℂ) * (F m z - z - offset d m)) / (D : ℂ) := by
    rw [sub_eq_iff_eq_add]
    unfold coordinate
    change (∑ m ∈ s, (w m : ℂ) * (F m z - offset d m)) / (D : ℂ) = _
    field_simp
    have hcast : (D : ℂ) = ∑ m ∈ s, (w m : ℂ) := Complex.ofReal_sum ..
    rw [hcast, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden, div_le_iff₀ hden]
  calc
    _ ≤ ∑ m ∈ s, ‖(w m : ℂ) * (F m z - z - offset d m)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ s, w m * B := by
      apply Finset.sum_le_sum
      intro m hm
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ _)]
      exact mul_le_mul_of_nonneg_left (he m hm) (hχ _)
    _ = B * D := by rw [← Finset.sum_mul, mul_comm]; rfl


private theorem rectangle_denominator_bound {X Y r d B : ℝ} {χ : ℝ → ℝ} {F : ℤ → ℂ → ℂ}
    {z : ℂ} (hz : z ∈ trimmedRectangle X Y r) (hr : 0 < r) (hd : 0 < |d|)
    (hX : 0 < X) (hB : 0 ≤ B) (hs : |d| + B ≤ X / 8)
    (hχ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x ∈ Icc (-(X / 4)) (X / 4), χ x = 1)
    (he : ∀ m : ℤ, admissible X d z m → ‖F m z - z - offset d m‖ ≤ B) :
    (X / 8) / |d| ≤ denominator X d χ F z := by
  classical
  let a : ℤ := ⌊-z.re / d⌋
  let N : ℤ := ⌊(X / 8) / |d|⌋
  let e : ℤ ↪ ℤ := ⟨fun j => a + j, fun i j h => add_left_cancel h⟩
  let s : Finset ℤ := (Finset.Icc 0 N).map e
  have hN0 : 0 ≤ N := Int.floor_nonneg.mpr (by positivity)
  have ha : |z.re + (a : ℝ) * d| ≤ |d| := by
    have h₁ : (a : ℝ) ≤ -z.re / d := Int.floor_le _
    have h₂ : -z.re / d < (a : ℝ) + 1 := Int.lt_floor_add_one _
    have heq : z.re + (a : ℝ) * d = ((a : ℝ) - (-z.re / d)) * d := by
      field_simp [abs_pos.mp hd]
      ring
    rw [heq, abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg d)).trans_eq (one_mul _)
  have hsmall : ∀ m ∈ s, |z.re + (m : ℝ) * d| ≤ |d| + X / 8 := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm
    obtain ⟨hj0, hjN⟩ := Finset.mem_Icc.mp hj
    change |z.re + ((a + j : ℤ) : ℝ) * d| ≤ _
    push_cast
    have hjbd : |(j : ℝ) * d| ≤ X / 8 := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ j by exact_mod_cast hj0), ← le_div_iff₀ hd]
      exact (show (j : ℝ) ≤ N by exact_mod_cast hjN).trans (Int.floor_le _)
    rw [add_mul, ← add_assoc]
    exact (abs_add_le ..).trans (add_le_add ha hjbd)
  have hsub : s ⊆ indices X d z := by
    intro m hm
    apply (mem_rectangle_indices hz hr hd).2
    unfold admissible
    linarith [hsmall m hm]
  have hones : ∀ m ∈ s, χ (F m z).re = 1 := by
    intro m hm
    apply hχ₁
    have hdif := (Complex.abs_re_le_norm (F m z - z - offset d m)).trans
      (he m ((mem_rectangle_indices hz hr hd).1 (hsub hm)))
    simp only [Complex.sub_re, offset, Complex.ofReal_re] at hdif
    have ht := abs_add_le ((F m z).re - z.re - (m : ℝ) * d) (z.re + (m : ℝ) * d)
    rw [show (F m z).re - z.re - (m : ℝ) * d + (z.re + (m : ℝ) * d) = (F m z).re by ring] at ht
    exact abs_le.mp (ht.trans (by linarith [hsmall m hm]))
  have hcard : (s.card : ℝ) = (N : ℝ) + 1 := by
    rw [Finset.card_map]
    have h := Int.card_Icc_of_le (a := 0) (b := N) (by omega)
    rw [sub_zero] at h
    exact_mod_cast h
  calc
    _ ≤ (s.card : ℝ) := hcard ▸ (Int.lt_floor_add_one _).le
    _ = ∑ m ∈ s, χ (F m z).re := by
      rw [Finset.sum_congr rfl hones]
      simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hχ _


private theorem cutoff_zero_of_abs_ge {χ : ℝ → ℝ} {X x : ℝ}
    (hχ : tsupport χ ⊆ Ioo (-(X / 3)) (X / 3)) (hx : X / 3 ≤ |x|) :
    χ x = 0 := by
  by_contra h
  have hs := hχ (subset_closure (show x ∈ Function.support χ from h))
  exact (not_lt_of_ge hx) (abs_lt.mpr hs)

private theorem locally_fixed_indices {X Y r d B : ℝ} {z : ℂ}
    {χ : ℝ → ℝ} {F : ℤ → ℂ → ℂ}
    (hr : 0 < r) (hd : 0 < |d|) (hz : z ∈ trimmedRectangle X Y r)
    (hB : B < X / 6)
    (hχ : tsupport χ ⊆ Ioo (-(X / 3)) (X / 3))
    (he : ∀ m, admissible X d z m → ‖F m z - z - offset d m‖ ≤ B)
    (hc : ∀ m, admissible X d z m → ContinuousAt (F m) z) :
    ∃ s : Finset ℤ, s ⊆ indices X d z ∧
      ∀ᶠ w in 𝓝 z, w ∈ trimmedRectangle X Y r ∧ s ⊆ indices X d w ∧
        ∀ m ∈ indices X d w, m ∉ s → χ (F m w).re = 0 := by
  classical
  let N : ℤ := ⌈2 * X / |d|⌉
  let J := Finset.Icc (-N) N
  let s := J.filter (fun m : ℤ => |z.re + (m : ℝ) * d| < X / 2)
  have hs : s ⊆ indices X d z := by
    intro m hm
    exact (mem_rectangle_indices hz hr hd).2 (Finset.mem_filter.mp hm).2.le
  refine ⟨s, hs, ?_⟩
  have hev : ∀ᶠ w in 𝓝 z, ∀ m ∈ J,
      (m ∈ s → admissible X d w m) ∧
      (m ∉ s → admissible X d w m → χ (F m w).re = 0) := by
    rw [Filter.eventually_all_finset]
    intro m hJ
    have hcont : Continuous (fun w : ℂ => |w.re + (m : ℝ) * d|) :=
      (Complex.continuous_re.add continuous_const).abs
    rcases lt_trichotomy |z.re + (m : ℝ) * d| (X / 2) with hlt | heq | hgt
    · have hm : m ∈ s := Finset.mem_filter.mpr ⟨hJ, hlt⟩
      filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hlt] with w hw
      exact ⟨fun _ => hw.le, fun h => (h hm).elim⟩
    · have ham : admissible X d z m := heq.le
      have hb := (Complex.abs_re_le_norm (F m z - z - offset d m)).trans (he m ham)
      simp only [Complex.sub_re, offset, Complex.ofReal_re] at hb
      have hlarge : X / 3 < |(F m z).re| := by
        have htri := abs_sub_le (z.re + (m : ℝ) * d) (F m z).re 0
        rw [sub_zero, sub_zero,
          show z.re + (m : ℝ) * d - (F m z).re =
            -((F m z).re - z.re - (m : ℝ) * d) by ring, abs_neg] at htri
        linarith
      have hcf : ContinuousAt (fun w => |(F m w).re|) z :=
        (Complex.continuous_re.continuousAt.comp (hc m ham)).abs
      have hms : m ∉ s := fun h => lt_irrefl _ (heq ▸ (Finset.mem_filter.mp h).2)
      filter_upwards [continuousAt_const.eventually_lt hcf hlarge] with w hw
      exact ⟨fun h => (hms h).elim, fun _ _ => cutoff_zero_of_abs_ge hχ hw.le⟩
    · have hms : m ∉ s := fun h => (not_lt_of_ge hgt.le) (Finset.mem_filter.mp h).2
      filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt hgt] with w hw
      exact ⟨fun h => (hms h).elim, fun _ h => (not_lt_of_ge h hw).elim⟩
  filter_upwards [(rectangle_open X Y r).mem_nhds hz, hev] with w hw hh
  refine ⟨hw, fun m hm => (mem_rectangle_indices hw hr hd).2
    ((hh m (Finset.mem_filter.mp hm).1).1 hm), ?_⟩
  intro m hm hms
  have hJ : m ∈ J := (Finset.mem_filter.mp hm).1
  exact (hh m hJ).2 hms ((mem_rectangle_indices hw hr hd).1 hm)

private theorem indices_card_bound {X d upper : ℝ} {z : ℂ} {s : Finset ℤ}
    (hs : s ⊆ indices X d z) (hX : 0 ≤ X) (hXu : X ≤ upper) (hd : 0 < |d|)
    (hd1 : |d| ≤ 1) : (s.card : ℝ) ≤ (4 * upper + 3) / |d| := by
  classical
  let N : ℤ := ⌈2 * X / |d|⌉
  have hN0 : (0 : ℤ) ≤ N := by
    apply Int.ceil_nonneg
    positivity
  have hcard : ((Finset.Icc (-N) N).card : ℝ) = 2 * (N : ℝ) + 1 := by
    have h := Int.card_Icc_of_le (a := -N) (b := N) (by omega)
    have h' := congrArg (fun m : ℤ => (m : ℝ)) h
    push_cast at h'
    linarith
  have hs' : s ⊆ Finset.Icc (-N) N := fun m hm => (Finset.mem_filter.mp (hs hm)).1
  apply (show (s.card : ℝ) ≤ ((Finset.Icc (-N) N).card : ℝ) by
    exact_mod_cast Finset.card_le_card hs').trans
  rw [hcard]
  apply (le_div_iff₀ hd).2
  have hN := Int.ceil_lt_add_one (2 * X / |d|)
  have hmul := (mul_lt_mul_iff_of_pos_right hd).2 hN
  have he : 2 * X / |d| * |d| = 2 * X := div_mul_cancel₀ _ hd.ne'
  rw [add_mul, he, one_mul] at hmul
  nlinarith

private theorem weighted_sum_fixed {α : Type*} [AddCommMonoid α] [Module ℝ α]
    {s t : Finset ℤ} {w : ℤ → ℝ} (hst : s ⊆ t)
    (hz : ∀ m ∈ t, m ∉ s → w m = 0) (g : ℤ → α) :
    ∑ m ∈ t, w m • g m = ∑ m ∈ s, w m • g m := by
  symm
  apply Finset.sum_subset hst
  intro m hm hms
  rw [hz m hm hms, zero_smul]

private theorem fixed_coordinate_formula {X d : ℝ} {χ : ℝ → ℝ} {F : ℤ → ℂ → ℂ}
    {z : ℂ} {s : Finset ℤ}
    (hs : s ⊆ indices X d z)
    (hzero : ∀ m ∈ indices X d z, m ∉ s → χ (F m z).re = 0) :
    denominator X d χ F z = ∑ m ∈ s, χ (F m z).re ∧
    coordinate X d χ F z =
      (∑ m ∈ s, χ (F m z).re • (F m z - offset d m)) /
        ((∑ m ∈ s, χ (F m z).re : ℝ) : ℂ) := by
  have hD : denominator X d χ F z = ∑ m ∈ s, χ (F m z).re := by
    simpa only [denominator, smul_eq_mul, mul_one] using
      weighted_sum_fixed hs hzero (fun _ => (1 : ℝ))
  refine ⟨hD, ?_⟩
  unfold coordinate
  rw [hD]
  congr 1
  simpa only [Complex.real_smul] using weighted_sum_fixed hs hzero
    (fun m => F m z - offset d m)

private theorem coordinate_smooth {X Y r d B : ℝ} {χ : ℝ → ℝ} {F : ℤ → ℂ → ℂ}
    (hr : 0 < r) (hd : 0 < |d|) (hB : B < X / 6) (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ioo (-(X / 3)) (X / 3))
    (hD : ∀ z ∈ trimmedRectangle X Y r, 0 < denominator X d χ F z)
    (hF : ∀ z ∈ trimmedRectangle X Y r, ∀ m, admissible X d z m →
      DifferentiableOn ℂ (F m) (ball z (r / 4)))
    (he : ∀ z ∈ trimmedRectangle X Y r, ∀ m, admissible X d z m →
      ‖F m z - z - offset d m‖ ≤ B) :
    ContDiffOn ℝ ∞ (coordinate X d χ F) (trimmedRectangle X Y r) := by
  intro z hz
  have hmem : ball z (r / 4) ∈ 𝓝 z := ball_mem_nhds _ (by positivity)
  have hdiff : ∀ m, admissible X d z m → DifferentiableAt ℂ (F m) z := by
    intro m hm
    exact ((hF z hz m hm) z (mem_ball_self (by positivity))).differentiableAt hmem
  obtain ⟨s, hs, heq⟩ := locally_fixed_indices hr hd hz hB hχs (he z hz)
    (fun m hm => (hdiff m hm).continuousAt)
  have hsmooth : ∀ m ∈ s, ContDiffAt ℝ ∞ (F m) z := by
    intro m hm
    have hm' := (mem_rectangle_indices hz hr hd).1 (hs hm)
    have H : ContDiffWithinAt ℂ ∞ (F m) (ball z (r / 4)) z :=
      (hF z hz m hm').contDiffOn isOpen_ball z (mem_ball_self (by positivity))
    exact (H.contDiffAt hmem).restrict_scalars ℝ
  have hw : ∀ m ∈ s, ContDiffAt ℝ ∞ (fun w => χ (F m w).re) z := by
    intro m hm
    exact hχ.contDiffAt.comp z (Complex.reCLM.contDiff.contDiffAt.comp z (hsmooth m hm))
  have hsum : ContDiffAt ℝ ∞ (fun w => ∑ m ∈ s, χ (F m w).re) z :=
    ContDiffAt.sum hw
  have hnum : ContDiffAt ℝ ∞
      (fun w => ∑ m ∈ s, χ (F m w).re • (F m w - offset d m)) z := by
    apply ContDiffAt.sum
    intro m hm
    exact (hw m hm).smul ((hsmooth m hm).sub contDiffAt_const)
  have hpos : 0 < ∑ m ∈ s, χ (F m z).re := by
    obtain ⟨_, hs', hz'⟩ := heq.self_of_nhds
    rw [← (fixed_coordinate_formula hs' hz').1]
    exact hD z hz
  have H := (hsum.inv hpos.ne').smul hnum
  apply ContDiffAt.contDiffWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [heq] with w hw
  rw [(fixed_coordinate_formula hw.2.1 hw.2.2).2]
  change _ = (∑ m ∈ s, χ (F m w).re)⁻¹ •
    (∑ m ∈ s, χ (F m w).re • (F m w - offset d m))
  rw [div_eq_mul_inv, Complex.real_smul, Complex.ofReal_inv, mul_comm]


private theorem coordinate_reindex {X Y r d B δ : ℝ} {χ : ℝ → ℝ} {F : ℤ → ℂ → ℂ}
    {z v : ℂ} (hz : z ∈ trimmedRectangle X Y r) (hv : v ∈ trimmedRectangle X Y r)
    (hr : 0 < r) (hd : 0 < |d|)
    (hsmall : B + δ ≤ X / 6) (hδ : |v.re - z.re - d| ≤ δ)
    (hχ : tsupport χ ⊆ Ioo (-(X / 3)) (X / 3))
    (he : ∀ w ∈ trimmedRectangle X Y r, ∀ m, admissible X d w m →
      ‖F m w - w - offset d m‖ ≤ B)
    (hlink : ∀ m, admissible X d v m → admissible X d z (m + 1) →
      F m v = F (m + 1) z)
    (hD : 0 < denominator X d χ F z) :
    coordinate X d χ F v = coordinate X d χ F z + (d : ℂ) := by
  classical
  let s := (indices X d v).filter (fun m => χ (F m v).re ≠ 0)
  let t := (indices X d z).filter (fun m => χ (F m z).re ≠ 0)
  have hclose : ∀ w ∈ trimmedRectangle X Y r, ∀ m ∈ indices X d w,
      χ (F m w).re ≠ 0 → |w.re + (m : ℝ) * d| < X / 3 + B := by
    intro w hw m hm hwt
    have h₁ := (Complex.abs_re_le_norm (F m w - w - offset d m)).trans
      (he w hw m ((mem_rectangle_indices hw hr hd).mp hm))
    simp only [Complex.sub_re, offset, Complex.ofReal_re] at h₁
    have h₂ : |(F m w).re| < X / 3 := lt_of_not_ge fun h =>
      hwt (cutoff_zero_of_abs_ge hχ h)
    have h₃ := abs_sub_le (w.re + (m : ℝ) * d) (F m w).re 0
    rw [sub_zero, sub_zero, show w.re + (m : ℝ) * d - (F m w).re =
      -((F m w).re - w.re - (m : ℝ) * d) by ring, abs_neg] at h₃
    linarith
  have hequiv : ∀ m : ℤ, m ∈ s ↔ m + 1 ∈ t := by
    intro m
    have hdiff : |(v.re + (m : ℝ) * d) - (z.re + ((m + 1 : ℤ) : ℝ) * d)| ≤ δ := by
      push_cast
      convert hδ using 2
      ring
    constructor
    · intro hm
      obtain ⟨hi, hne⟩ := Finset.mem_filter.mp hm
      have h₁ := hclose v hv m hi hne
      have h₂ := abs_sub_le (z.re + ((m + 1 : ℤ) : ℝ) * d) (v.re + (m : ℝ) * d) 0
      rw [sub_zero, sub_zero, abs_sub_comm (z.re + _)] at h₂
      have hza : admissible X d z (m + 1) := by unfold admissible; linarith
      have hv' := (mem_rectangle_indices hv hr hd).mp hi
      refine Finset.mem_filter.mpr ⟨(mem_rectangle_indices hz hr hd).mpr hza, ?_⟩
      rwa [← hlink m hv' hza]
    · intro hm
      obtain ⟨hi, hne⟩ := Finset.mem_filter.mp hm
      have h₁ := hclose z hz (m + 1) hi hne
      have h₂ := abs_sub_le (v.re + (m : ℝ) * d) (z.re + ((m + 1 : ℤ) : ℝ) * d) 0
      rw [sub_zero, sub_zero] at h₂
      have hva : admissible X d v m := by unfold admissible; linarith
      have hz' := (mem_rectangle_indices hz hr hd).mp hi
      refine Finset.mem_filter.mpr ⟨(mem_rectangle_indices hv hr hd).mpr hva, ?_⟩
      rwa [hlink m hva hz']
  have hval : ∀ m ∈ s, F m v = F (m + 1) z := by
    intro m hm
    exact hlink m ((mem_rectangle_indices hv hr hd).mp (Finset.mem_filter.mp hm).1)
      ((mem_rectangle_indices hz hr hd).mp (Finset.mem_filter.mp ((hequiv m).mp hm)).1)
  have hsform := fixed_coordinate_formula
    (show s ⊆ indices X d v from Finset.filter_subset _ _)
    (fun m hm hms => by
      by_contra hn
      exact hms (Finset.mem_filter.mpr ⟨hm, hn⟩) :
      ∀ m ∈ indices X d v, m ∉ s → χ (F m v).re = 0)
  have htform := fixed_coordinate_formula
    (show t ⊆ indices X d z from Finset.filter_subset _ _)
    (fun m hm hms => by
      by_contra hn
      exact hms (Finset.mem_filter.mpr ⟨hm, hn⟩) :
      ∀ m ∈ indices X d z, m ∉ t → χ (F m z).re = 0)
  have hsum {A : Type} [AddCommMonoid A] (f g : ℤ → A)
      (h : ∀ m ∈ s, f m = g (m + 1)) : ∑ m ∈ s, f m = ∑ m ∈ t, g m := by
    apply Finset.sum_nbij' (fun m : ℤ => m + 1) (fun m : ℤ => m - 1)
    · exact fun m hm => (hequiv m).mp hm
    · intro m hm
      apply (hequiv (m - 1)).mpr
      simpa using hm
    · intro m _
      simp
    · intro m _
      simp
    · exact h
  have hds : (∑ m ∈ s, χ (F m v).re) = ∑ m ∈ t, χ (F m z).re :=
    hsum (A := ℝ) (fun m => χ (F m v).re) (fun m => χ (F m z).re)
      (fun m hm => by rw [hval m hm])
  have hnum : (∑ m ∈ s, χ (F m v).re • (F m v - offset d m)) =
      ∑ m ∈ t, χ (F m z).re • ((F m z - offset d m) + (d : ℂ)) := by
    apply hsum
    intro m hm
    rw [hval m hm]
    congr 1
    unfold offset
    push_cast
    ring
  have hn : ((∑ m ∈ t, χ (F m z).re : ℝ) : ℂ) ≠ 0 := by
    rw [← htform.1]
    exact_mod_cast hD.ne'
  rw [hsform.2, htform.2, hds, hnum]
  simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, Complex.real_smul]
  field_simp


private theorem fixed_coordinate_error {X d : ℝ} {χ : ℝ → ℝ} {F : ℤ → ℂ → ℂ}
    {z : ℂ} {s : Finset ℤ}
    (hs : s ⊆ indices X d z)
    (hzero : ∀ m ∈ indices X d z, m ∉ s → χ (F m z).re = 0)
    (hD : 0 < denominator X d χ F z) :
    coordinate X d χ F z - z =
      (∑ m ∈ s, χ (F m z).re • (F m z - z - offset d m)) /
        (denominator X d χ F z : ℂ) := by
  obtain ⟨hd, hf⟩ := fixed_coordinate_formula hs hzero
  have hD' : ((∑ m ∈ s, χ (F m z).re : ℝ) : ℂ) ≠ 0 := by rw [← hd]; exact_mod_cast hD.ne'
  rw [hf, hd]
  field_simp
  simp only [Complex.ofReal_sum, Complex.real_smul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  ring

private theorem weighted_error_difference {s : Finset ℤ} {w v : ℤ → ℝ} {a b : ℤ → ℂ}
    {B L K t : ℝ} {U V : ℂ} {D E : ℝ}
    (hD : 0 < D) (hE : 0 < E)
    (hDs : D = ∑ m ∈ s, w m) (hEs : E = ∑ m ∈ s, v m)
    (hU : U = (∑ m ∈ s, w m • a m) / (D : ℂ))
    (hV : V = (∑ m ∈ s, v m • b m) / (E : ℂ))
    (hVb : ‖V‖ ≤ B) (hv : ∀ m ∈ s, 0 ≤ w m ∧ w m ≤ 1)
    (hb : ∀ m ∈ s, ‖b m‖ ≤ B)
    (hwdiff : ∀ m ∈ s, |w m - v m| ≤ L * t)
    (hadiff : ∀ m ∈ s, ‖a m - b m‖ ≤ K * t) :
    ‖U - V‖ ≤ ((s.card : ℝ) * (K + 2 * L * B) / D) * t := by
  have hx : (D : ℂ) * U = ∑ m ∈ s, w m • a m := by
    have hn : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [hU]
    field_simp
  have hy : (E : ℂ) * V = ∑ m ∈ s, v m • b m := by
    have hn : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
    rw [hV]
    field_simp
  have heq : (D : ℂ) * (U - V) =
      ∑ m ∈ s, (w m • (a m - b m) + (w m - v m) • (b m - V)) := by
    calc
      _ = (D : ℂ) * U - (E : ℂ) * V - ((D : ℂ) - E) * V := by ring
      _ = _ := by
        rw [hx, hy, hDs, hEs]
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_sum,
          ← Finset.sum_sub_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m hm
        ring
  have hnorm : D * ‖U - V‖ ≤ (s.card : ℝ) * ((K + 2 * L * B) * t) := calc
    _ = ‖(D : ℂ) * (U - V)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
    _ ≤ ∑ m ∈ s, ‖w m • (a m - b m) + (w m - v m) • (b m - V)‖ := by
      rw [heq]
      exact norm_sum_le _ _
    _ ≤ ∑ _m ∈ s, (K + 2 * L * B) * t := by
      apply Finset.sum_le_sum
      intro m hm
      have h₁ : ‖w m • (a m - b m)‖ ≤ K * t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hv m hm).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hv m hm).2 |>.trans (hadiff m hm)
      have h₂ : ‖(w m - v m) • (b m - V)‖ ≤ (L * t) * (2 * B) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hlt : 0 ≤ L * t := (abs_nonneg _).trans (hwdiff m hm)
        exact mul_le_mul (hwdiff m hm) ((norm_sub_le _ _).trans (by linarith [hb m hm, hVb]))
          (norm_nonneg _) hlt
      exact (norm_add_le _ _).trans (by nlinarith only [h₁, h₂])
    _ = _ := by simp
  rw [show (s.card : ℝ) * (K + 2 * L * B) / D * t =
    ((s.card : ℝ) * ((K + 2 * L * B) * t)) / D by ring]
  exact (le_div_iff₀ hD).2 (by rwa [mul_comm])

private theorem coordinate_derivative_bound {X Y r d B K L c M : ℝ}
    {χ : ℝ → ℝ} {F : ℤ → ℂ → ℂ}
    (hr : 0 < r) (hd : 0 < |d|) (hc : 0 < c) (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hBs : B < X / 6) (hK : 0 ≤ K) (hK1 : K ≤ 1) (hL : 0 ≤ L)
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Ioo (-(X / 3)) (X / 3))
    (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 ∧ |deriv χ x| ≤ L)
    (hcard : ∀ z ∈ trimmedRectangle X Y r, ∀ s ⊆ indices X d z, (s.card : ℝ) ≤ M / |d|)
    (hD : ∀ z ∈ trimmedRectangle X Y r, c / |d| ≤ denominator X d χ F z)
    (hF : ∀ z ∈ trimmedRectangle X Y r, ∀ m, admissible X d z m →
      DifferentiableOn ℂ (F m) (ball z (r / 4)))
    (hE : ∀ z ∈ trimmedRectangle X Y r, ∀ m, admissible X d z m →
      ‖F m z - z - offset d m‖ ≤ B)
    (hder : ∀ z ∈ trimmedRectangle X Y r, ∀ m, admissible X d z m →
      ‖deriv (F m) z - 1‖ ≤ K)
    (hsmooth : ContDiffOn ℝ ∞ (coordinate X d χ F) (trimmedRectangle X Y r)) :
    ∀ z ∈ trimmedRectangle X Y r,
      ‖fderiv ℝ (coordinate X d χ F) z - ContinuousLinearMap.id ℝ ℂ‖ ≤
        (M / c) * (K + 4 * L * B) := by
  intro z hz
  let Θ := coordinate X d χ F
  let e : ℂ → ℂ := fun w => Θ w - w
  let E : ℤ → ℂ → ℂ := fun m w => F m w - w - offset d m
  let W : ℤ → ℂ → ℝ := fun m w => χ (F m w).re
  have hDP : ∀ w ∈ trimmedRectangle X Y r, 0 < denominator X d χ F w :=
    fun w hw => (div_pos hc hd).trans_le (hD w hw)
  have heVal : ∀ w ∈ trimmedRectangle X Y r, ‖e w‖ ≤ B := fun w hw =>
    coordinate_value_bound (fun x => (hχb x).1) (hDP w hw)
      (fun m hm => hE w hw m ((mem_rectangle_indices hw hr hd).1 hm))
  have hdiff : ∀ w ∈ trimmedRectangle X Y r, ∀ m, admissible X d w m →
      DifferentiableAt ℂ (F m) w := fun w hw m hm =>
    ((hF w hw m hm) w (mem_ball_self (by positivity))).differentiableAt (ball_mem_nhds _ (by positivity))
  obtain ⟨s, hs, hfix⟩ := locally_fixed_indices hr hd hz hBs hχs (hE z hz)
    (fun m hm => (hdiff z hz m hm).continuousAt)
  let U := {w : ℂ | w ∈ trimmedRectangle X Y r ∧ s ⊆ indices X d w ∧
    ∀ m ∈ indices X d w, m ∉ s → χ (F m w).re = 0}
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (show U ∈ 𝓝 z from hfix)
  have hballz := mem_ball_self (x := z) hρ
  have hUd : ∀ w ∈ ball z ρ, ∀ m ∈ s, w ∈ trimmedRectangle X Y r ∧ admissible X d w m :=
    fun w hw m hm => ⟨(hball hw).1, (mem_rectangle_indices (hball hw).1 hr hd).1 ((hball hw).2.1 hm)⟩
  have hEd : ∀ w ∈ ball z ρ, ∀ m ∈ s, HasDerivAt (E m) (deriv (F m) w - 1) w := by
    intro w hw m hm
    obtain ⟨hw', hmw⟩ := hUd w hw m hm
    exact (((hdiff w hw' m hmw).hasDerivAt.sub (hasDerivAt_id w)).sub_const _)
  have hELip : ∀ w ∈ ball z ρ, ∀ m ∈ s, ‖E m w - E m z‖ ≤ K * ‖w - z‖ := by
    intro w hw m hm
    refine (convex_ball z ρ).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hEd u hu m hm).differentiableAt) (fun u hu => ?_) hballz hw
    obtain ⟨hu', hmu⟩ := hUd u hu m hm
    rw [(hEd u hu m hm).deriv]
    exact hder u hu' m hmu
  have hχLip : ∀ a b : ℝ, |χ a - χ b| ≤ L * |a - b| := by
    intro a b
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => hχ.differentiable (by simp) x)
        (fun x _ => by rw [Real.norm_eq_abs]; exact (hχb x).2.2) (mem_univ b) (mem_univ a)
  have hWLip : ∀ w ∈ ball z ρ, ∀ m ∈ s, |W m w - W m z| ≤ (2 * L) * ‖w - z‖ := by
    intro w hw m hm
    have hFbound : ‖F m w - F m z‖ ≤ 2 * ‖w - z‖ := calc
      _ = ‖(E m w - E m z) + (w - z)‖ := by congr 1; dsimp [E]; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by nlinarith [hELip w hw m hm, norm_nonneg (w - z)]
    have hRe := (Complex.abs_re_le_norm (F m w - F m z)).trans hFbound
    rw [Complex.sub_re] at hRe
    exact (hχLip _ _).trans ((mul_le_mul_of_nonneg_left hRe hL).trans_eq (by ring))
  have hlip : ∀ᶠ w in 𝓝 z, ‖e w - e z‖ ≤ ((M / c) * (K + 4 * L * B)) * ‖w - z‖ := by
    filter_upwards [ball_mem_nhds z hρ] with w hw
    have hw' := hball hw
    have hz' := hball hballz
    have hwD := hDP w hw'.1
    have hzD := hDP z hz
    have h := weighted_error_difference hwD hzD (fixed_coordinate_formula hw'.2.1 hw'.2.2).1
      (fixed_coordinate_formula hz'.2.1 hz'.2.2).1
      (fixed_coordinate_error hw'.2.1 hw'.2.2 hwD) (fixed_coordinate_error hz'.2.1 hz'.2.2 hzD)
      (heVal z hz) (fun m _ => ⟨(hχb (F m w).re).1, (hχb (F m w).re).2.1⟩)
      (fun m hm => hE z hz m ((mem_rectangle_indices hz hr hd).1 (hs hm)))
      (hWLip w hw) (hELip w hw)
    apply h.trans
    have hratio : ((s.card : ℝ) / denominator X d χ F w) ≤ M / c := calc
      _ ≤ (M / |d|) / (c / |d|) := div_le_div₀ (by positivity) (hcard z hz s hs)
        (div_pos hc hd) (hD w hw'.1)
      _ = M / c := by field_simp
    rw [show (s.card : ℝ) * (K + 2 * (2 * L) * B) / denominator X d χ F w =
      ((s.card : ℝ) / denominator X d χ F w) * (K + 4 * L * B) by ring]
    gcongr
  have hnorm := norm_fderiv_le_of_lip' ℝ (by positivity) hlip
  have hdΘ : DifferentiableAt ℝ Θ z := by
    exact ((hsmooth z hz).contDiffAt ((rectangle_open X Y r).mem_nhds hz)).differentiableAt (by simp)
  have hde : fderiv ℝ e z = fderiv ℝ Θ z - ContinuousLinearMap.id ℝ ℂ :=
    (hdΘ.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
  rwa [hde] at hnorm


private theorem rectangle_smooth_inverse {X Y r B : ℝ} {Θ : ℂ → ℂ}
    (hr : 0 < r) (hB : B ≤ r / 2)
    (hΘ : ContDiffOn ℝ ∞ Θ (trimmedRectangle X Y r))
    (hval : ∀ z ∈ trimmedRectangle X Y r, ‖Θ z - z‖ ≤ B)
    (hder : ∀ z ∈ trimmedRectangle X Y r,
      ‖fderiv ℝ Θ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    ∃ T : ℂ → ℂ, IsOpen (Θ '' trimmedRectangle X Y r) ∧
      ContDiffOn ℝ ∞ T (Θ '' trimmedRectangle X Y r) ∧
      LeftInvOn T Θ (trimmedRectangle X Y r) ∧
      RightInvOn T Θ (Θ '' trimmedRectangle X Y r) ∧
      trimmedRectangle X Y (2 * r) ⊆ Θ '' trimmedRectangle X Y r := by
  let S := trimmedRectangle X Y r
  let E : ℂ → ℂ := fun z => Θ z - z
  have hsopen : IsOpen S := rectangle_open X Y r
  have hcv : Convex ℝ S := rectangle_convex X Y r
  have hd : ∀ z ∈ S, DifferentiableAt ℝ Θ z :=
    fun z hz => ((hΘ z hz).contDiffAt (hsopen.mem_nhds hz)).differentiableAt (by simp)
  have hderE : ∀ z ∈ S, HasFDerivAt E (fderiv ℝ Θ z - ContinuousLinearMap.id ℝ ℂ) z :=
    fun z hz => (hd z hz).hasFDerivAt.sub (hasFDerivAt_id z)
  have hLip : LipschitzOnWith (1 / 2 : ℝ≥0) E S := by
    apply hcv.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hderE z hz).differentiableAt)
    intro z hz
    rw [(hderE z hz).fderiv]
    exact_mod_cast hder z hz
  have hinj : InjOn Θ S := by
    intro x hx y hy hxy
    have h := hLip.dist_le_mul x hx y hy
    rw [dist_eq_norm, dist_eq_norm] at h
    have heq : E x - E y = -(x - y) := by dsimp [E]; rw [hxy]; abel
    rw [heq, norm_neg] at h
    norm_num at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x - y)]))
  let T := invFunOn Θ S
  have hright : RightInvOn T Θ (Θ '' S) := by
    rintro w ⟨z, hz, rfl⟩
    exact invFunOn_apply_eq hz
  have hlocal : ∀ z ∈ S, (Θ '' S) ∈ 𝓝 (Θ z) ∧ ContDiffAt ℝ ∞ T (Θ z) := by
    intro z hz
    let L := fderiv ℝ Θ z
    have hL : Injective L := by
      intro x y hxy
      have hz' : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have h := (L - ContinuousLinearMap.id ℝ ℂ).le_opNorm (x - y)
      change ‖L (x - y) - (x - y)‖ ≤ _ at h
      rw [hz', zero_sub, norm_neg] at h
      have hb := mul_le_mul_of_nonneg_right (hder z hz) (norm_nonneg (x - y))
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x - y)]))
    have hsurj : Surjective L := LinearMap.surjective_of_injective (f := L.toLinearMap) hL
    let J := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL)
      (LinearMap.range_eq_top.mpr hsurj)
    have hJ : HasFDerivAt Θ (J : ℂ →L[ℝ] ℂ) z := by
      rw [ContinuousLinearEquiv.coe_ofBijective]
      exact (hd z hz).hasFDerivAt
    have hCs := (hΘ z hz).contDiffAt (hsopen.mem_nhds hz)
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let e := hCs.toOpenPartialHomeomorph Θ hJ hn
    have hez : z ∈ e.source := hCs.mem_toOpenPartialHomeomorph_source hJ hn
    have heq : (e : ℂ → ℂ) = Θ := rfl
    have hA : Θ z ∈ e.target := hCs.image_mem_toOpenPartialHomeomorph_target hJ hn
    have hA' : e.symm (Θ z) = z := by
      rw [← heq]
      exact e.left_inv hez
    have heS : ∀ᶠ w in 𝓝 (Θ z), e.symm w ∈ S := by
      apply (e.continuousAt_symm hA).eventually_mem
      rw [hA']
      exact hsopen.mem_nhds hz
    have heInv : ∀ᶠ w in 𝓝 (Θ z), Θ (e.symm w) = w := by
      rw [← heq]
      exact e.eventually_right_inverse hA
    refine ⟨?_, ?_⟩
    · filter_upwards [heS, heInv] with w hw hwin
      exact ⟨e.symm w, hw, hwin⟩
    · have hCinv : ContDiffAt ℝ ∞ e.symm (Θ z) := hCs.to_localInverse hJ hn
      apply hCinv.congr_of_eventuallyEq
      filter_upwards [heS, heInv] with w hw hwin
      exact hinj (invFunOn_mem ⟨e.symm w, hw, hwin⟩) hw
        ((invFunOn_eq ⟨e.symm w, hw, hwin⟩).trans hwin.symm)
  refine ⟨T, ?_, ?_, hinj.leftInvOn_invFunOn, hright, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro w ⟨z, hz, rfl⟩
    exact (hlocal z hz).1
  · rintro w ⟨z, hz, rfl⟩
    exact (hlocal z hz).2.contDiffWithinAt
  · intro w hw
    have hball : closedBall w (r / 2) ⊆ S := by
      intro z hz
      apply rectangle_margin hw
      rw [mem_closedBall, dist_eq_norm] at hz
      linarith
    obtain ⟨z, hz, _⟩ := bounded_perturbation_inverse
      (E := E) hval hB (by positivity) hball hLip (by norm_num)
    refine ⟨z, hball hz.1, ?_⟩
    have hh := hz.2
    dsimp [E] at hh
    linear_combination hh


/-- Averaging the signed powers gives the smooth exact coordinate for the short step. -/
theorem rectangleAverage : RtRectangleAverageSpec.rectangleAverage_type := by
  intro lower upper hl hlu
  have hu := hl.trans_le hlu
  obtain ⟨ρ, A, hρ, hA, hpower⟩ := localPowers lower upper hl hlu
  obtain ⟨L, hL, hcut⟩ := cutoff_uniform hl
  let c := lower / 8
  let M := 4 * upper + 3
  let C := A + L + (M / c) * (A + 4 * L * A) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A + 1 ≤ C := by
    dsimp [C]
    have h := show 0 ≤ (M / c) * (A + 4 * L * A) by positivity
    linarith
  have hLC : L ≤ C := by
    dsimp [C]
    have h := show 0 ≤ (M / c) * (A + 4 * L * A) by positivity
    linarith
  let r₀ := min ρ (min (1 / (32 * C)) (lower / (32 * C)))
  refine ⟨r₀, c, C, lt_min hρ (lt_min (by positivity) (by positivity)), hc, hC, ?_⟩
  intro X Y r d ε P hdata hε'
  have hdata' : RectangleSmallStep lower upper ρ X Y r d ε P := by
    obtain ⟨hSides, ⟨hr, hr0, hd, hdr, hε, hεr⟩, hP, herr⟩ := hdata
    exact ⟨hSides, ⟨hr, hr0.trans_le (min_le_left ..), hd, hdr, hε, hεr⟩, hP, herr⟩
  obtain ⟨Q, hQ⟩ := hpower X Y r d ε P hdata' hε'
  obtain ⟨⟨-, hlX, hXu, -, -⟩, ⟨hr, hr0, hd, hdr, hε, hεr⟩, -, herr⟩ := hdata
  have hX := hl.trans_le hlX
  have hrC : r * (32 * C) < 1 := by
    apply (lt_div_iff₀ (by positivity)).mp
    exact hr0.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hrCl : r * (32 * C) < lower := by
    apply (lt_div_iff₀ (by positivity)).mp
    exact hr0.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hCr : C * r < 1 / 32 := by linarith
  have hCrl : C * r < lower / 32 := by linarith
  have hr32 : r < 1 / 32 := by
    have h := mul_le_mul_of_nonneg_right hAC hr.le
    nlinarith only [h, hCr, mul_pos hA hr]
  have hr1 : r ≤ 1 := by linarith
  have he2 : ε ≤ r ^ 2 := hεr.trans (pow_le_pow_of_le_one hr.le hr1 (by norm_num))
  have hr2 : r ^ 2 ≤ r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have he1 : ε ≤ 1 := he2.trans (hr2.trans hr1)
  let F := signedIterate P Q
  let B := A * ε
  let K := A * ε / r
  have hBl : B + |d| < lower / 32 := calc
    _ ≤ (A + 1) * r := by
      dsimp [B]
      rw [add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (he2.trans hr2) hA.le) (hdr.trans hr2)
    _ ≤ C * r := mul_le_mul_of_nonneg_right hAC hr.le
    _ < _ := hCrl
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBX : B < X / 6 := by linarith [abs_nonneg d]
  have hd1 : |d| ≤ 1 := hdr.trans (hr2.trans hr1)
  have hδ : ε * |d| ≤ |d| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he1 (abs_nonneg d)
  have hmaps : MapsTo P (trimmedRectangle X Y (2 * r)) (trimmedRectangle X Y r) := by
    apply rectangle_step_maps hr _ herr
    rw [add_mul, one_mul]
    have hrr : 2 * r ^ 2 ≤ r := by
      nlinarith [mul_nonneg hr.le (show 0 ≤ 1 - 2 * r by linarith)]
    linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKC : K ≤ C * r := by
    dsimp [K]
    apply (div_le_iff₀ hr).mpr
    calc
      _ ≤ A * r ^ 2 := mul_le_mul_of_nonneg_left he2 hA.le
      _ ≤ C * r ^ 2 := mul_le_mul_of_nonneg_right (by linarith : A ≤ C) (sq_nonneg r)
      _ = _ := by ring
  have hK1 : K ≤ 1 := by linarith
  obtain ⟨χ, hχ, hχb, hχs, hχplateau⟩ := hcut X hlX
  have hE : ∀ w ∈ trimmedRectangle X Y r, ∀ m, admissible X d w m →
      ‖F m w - w - offset d m‖ ≤ B := by
    intro w hw m hm
    exact hQ.valueBound w hw m hm w (mem_ball_self (by positivity))
  have hD : ∀ z ∈ trimmedRectangle X Y r, c / |d| ≤ denominator X d χ F z := by
    intro z hz
    apply (div_le_div_of_nonneg_right (show c ≤ X / 8 by dsimp [c]; linarith) hd.le).trans
    apply rectangle_denominator_bound hz hr hd hX hB (by linarith) (fun x => (hχb x).1) hχplateau
    exact hE z hz
  have hDp : ∀ z ∈ trimmedRectangle X Y r, 0 < denominator X d χ F z :=
    fun z hz => (div_pos hc hd).trans_le (hD z hz)
  have hsmooth := coordinate_smooth hr hd hBX hχ hχs hDp hQ.holomorphic hE
  have hder := coordinate_derivative_bound hr hd hc hM.le hB hBX hK hK1 hL.le hχ hχs hχb
    (fun z _ s hs => indices_card_bound hs hX.le hXu hd hd1) hD hQ.holomorphic hE
    hQ.derivativeBound hsmooth
  have hderC : ∀ z ∈ trimmedRectangle X Y r,
      ‖fderiv ℝ (coordinate X d χ F) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ C * ε / r := by
    intro z hz
    apply (hder z hz).trans
    have hpos : 0 ≤ (M / c) * (4 * L * (A * ε)) := by positivity
    have haux : (M / c) * (4 * L * (A * ε)) * r ≤ (M / c) * (4 * L * (A * ε)) :=
      mul_le_of_le_one_right hpos hr1
    dsimp [B, K]
    apply (le_div_iff₀ hr).2
    have heq : (M / c) * (A * ε / r + 4 * L * (A * ε)) * r =
        (M / c) * A * ε + ((M / c) * (4 * L * (A * ε))) * r := by
      field_simp
    rw [heq]
    have hrest : 0 ≤ (A + L + 1) * ε := by positivity
    calc
      _ ≤ (M / c) * A * ε + (M / c) * (4 * L * (A * ε)) := add_le_add_right haux _
      _ ≤ C * ε := by dsimp [C]; nlinarith only [hrest]
  have hCb : C * ε ≤ r / 2 := by
    have h := mul_le_mul_of_nonneg_left he2 hC.le
    nlinarith [mul_nonneg (show 0 ≤ 1 / 32 - C * r by linarith) hr.le]
  have hCd : C * ε / r ≤ 1 / 2 := (div_le_iff₀ hr).2 (by linarith)
  have hval : ∀ z ∈ trimmedRectangle X Y r, ‖coordinate X d χ F z - z‖ ≤ B :=
    fun z hz => coordinate_value_bound (fun x => (hχb x).1) (hDp z hz)
      (fun m hm => hE z hz m ((mem_rectangle_indices hz hr hd).1 hm))
  have hBC : B ≤ C * ε := mul_le_mul_of_nonneg_right (by linarith) hε
  obtain ⟨T, hOpen, hSmoothT, hLeft, hRight, hImage⟩ := rectangle_smooth_inverse hr
    (hBC.trans hCb) hsmooth hval (fun z hz => (hderC z hz).trans hCd)
  refine ⟨Q, χ, T, ?_, hχ, (fun x => ⟨(hχb x).1, (hχb x).2.2.trans hLC⟩),
    hχs, hχplateau, hD, ⟨hsmooth, hOpen, hSmoothT, hLeft, hRight, hImage,
      fun z hz => (hval z hz).trans hBC, hderC, hmaps, ?_⟩⟩
  · exact ⟨hQ.inverseHolomorphic, hQ.inverseUnique, hQ.inverseChoice, hQ.holomorphic,
      hQ.orbit, (fun z hz m hm w hw => (hQ.valueBound z hz m hm w hw).trans hBC),
      (fun z hz m hm => (hQ.derivativeBound z hz m hm).trans
        (div_le_div_of_nonneg_right hBC hr.le)), hQ.reindex⟩
  · intro z hz
    have hz' : z ∈ trimmedRectangle X Y r := rectangle_margin hz (by simp; linarith)
    have hz0 : z ∈ trimmedRectangle X Y 0 := rectangle_margin hz (by simp; linarith)
    have hδz := (Complex.abs_re_le_norm (P z - z - (d : ℂ))).trans (herr z hz0)
    simp only [Complex.sub_re, Complex.ofReal_re] at hδz
    exact coordinate_reindex hz' (hmaps hz) hr hd (show B + ε * |d| ≤ X / 6 by linarith)
      hδz hχs hE (hQ.reindex z hz) (hDp z hz')

end YeChenII
