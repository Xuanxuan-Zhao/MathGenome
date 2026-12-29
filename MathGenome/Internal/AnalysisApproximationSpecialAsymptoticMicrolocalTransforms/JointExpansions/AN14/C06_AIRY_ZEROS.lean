import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C06_AIRY_ZEROS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.AiryAngle
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.AiryInterlace

noncomputable section
open Filter Set Real
open scoped Topology
namespace JointExpansions.AN14
open JointExpansions.AN15.Airy Angle
namespace Zeros

lemma tpos {s : ℝ} (hs : 0 < s) : 0 < T s := by unfold T; positivity

lemma tinc {s r : ℝ} (hs : 0 ≤ s) (h : s < r) : T s < T r := by
  unfold T
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (rpow_lt_rpow hs h (by norm_num)) (by norm_num)) (by norm_num)

lemma count {a : ℕ → ℝ} (ha : ZeroSequence AiReal a)
    {F : ℝ → ℝ} (c : Continuous F) (z : F 0 = 0)
    (m : StrictMonoOn F (Ici 0))
    (zero : ∀ x, 0 < x → (AiReal (-x) = 0 ↔ Real.sin (F x) = 0)) :
    ∀ n : ℕ, F (a (n+1)) = ↑(n+1 : ℕ) * π := by
  have step (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (lt : x < a (n+1))
      (e : F x = n * π) (gap : ∀ i, 1 ≤ i → x < a i → n+1 ≤ i) :
      F (a (n+1)) = ↑(n+1 : ℕ) * π := by
    have p := ha.2.2.1 (n+1) (by omega)
    have h := m (mem_Ici.mpr hx) (mem_Ici.mpr p.le) lt
    rw [e] at h
    rcases lt_trichotomy (F (a (n+1))) (↑(n+1 : ℕ) * π) with l|r|g
    · have hz := (zero _ p).mp ((ha.2.2.2 _).mpr ⟨n+1, by omega, rfl⟩)
      push_cast at l
      have hp := sin_pos_of_mem_Ioo
        (show F (a (n+1)) - n*π ∈ Ioo 0 π from ⟨by linarith,by linarith⟩)
      simp [sin_sub_nat_mul_pi,hz] at hp
    · exact r
    · obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo lt.le c.continuousOn
        (show ↑(n+1 : ℕ)*π ∈ Ioo (F x) (F (a (n+1))) from
          ⟨by rw [e]; push_cast; linarith [pi_pos],g⟩)
      obtain ⟨i,hi,rfl⟩ := (ha.2.2.2 y).mp ((zero y (hx.trans_lt hy.1)).mpr
        (by rw [ey,sin_nat_mul_pi]))
      exact (hy.2.not_ge (ha.1.monotoneOn (mem_Ici.mpr (by omega)) hi
        (gap i hi hy.1))).elim
  intro n
  induction n with
  | zero => exact step 0 0 le_rfl (ha.2.2.1 1 le_rfl) (by simpa using z) (fun _ h _ => h)
  | succ n ih =>
    have p := ha.2.2.1 (n+1) (by omega)
    apply step (n+1) _ p.le (ha.1 (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega))
      (by omega)) ih
    intro i hi h
    exact (ha.1.lt_iff_lt (mem_Ici.mpr (by omega)) hi).mp h

lemma first {a : ℕ → ℝ} (ha : ZeroSequence AiReal a) : AiryPhaseIndex a (1/4) := by
  obtain ⟨θ,R,c,z,eq,d⟩ := phase
  have m := inc c d
  have mono : StrictMonoOn θ (Ici 0) := by
    intro x hx y hy h
    have u := m hx hy h.le
    unfold D at u
    linarith
  have pos (t : ℝ) (ht : 0 < t) : 0 < θ t := z ▸ mono (by simp) (mem_Ici.mpr ht.le) ht
  have bar := barrier c d (small c z eq pos)
  obtain ⟨L,lo,hi,l,err⟩ := limitD m (dec d) z bar
  obtain rfl := identify eq lo hi l
  have zt : T 0 = 0 := by simp [T, Real.zero_rpow]
  have idx := count ha (F := fun s => θ (T s))
    (by unfold T; fun_prop) (by simp [zt,z])
    (by
      intro x hx y hy h
      apply mono _ _ (tinc hx h)
      · exact mem_Ici.mpr (by unfold T; have : 0 ≤ x := hx; positivity)
      · exact mem_Ici.mpr (tpos (lt_of_le_of_lt hx h)).le)
    (by
      intro x hx
      obtain ⟨hr,_,hq⟩ := eq (T x)
      have hp := xp (tpos hx)
      unfold Q A at hq
      rw [(coord hx).2] at hq
      simpa only [mul_eq_zero, hr.ne', (show 4 * X (T x)^6 ≠ 0 by positivity), false_or] using
        (congrArg (fun v : ℝ => v = 0) hq).to_iff)
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  cases k with
  | zero => omega
  | succ n =>
    have p := tpos (ha.2.2.1 _ hk)
    have b := bar _ p
    rw [idx n] at b
    have kn : (0:ℝ) < ↑(n+1 : ℕ) := by positivity
    change |T (a (n+1)) - _| ≤ _
    rw [show T (a (n+1)) - (↑(n+1 : ℕ) - 1/4)*π =
      -(D θ (T (a (n+1))) - π/4) by unfold D; rw [idx n]; ring, abs_neg]
    apply (err _ p).trans
    apply (div_le_div_iff₀ (by positivity) kn).mpr
    nlinarith [mul_lt_mul_of_pos_left pi_gt_three kn]

lemma close {a : ℕ → ℝ} {c : ℝ} (h : AiryPhaseIndex a c) :
    ∀ᶠ k : ℕ in atTop, |T (a k) - (k-c)*π| ≤ 1/4 := by
  obtain ⟨C,hC,e⟩ := h
  filter_upwards [e, (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*C)))] with k hk big
  change 4*C ≤ (k:ℝ) at big
  exact hk.trans ((div_le_iff₀ (by linarith : (0:ℝ) < k)).mpr (by linarith))

lemma between {a u : ℕ → ℝ} {f g : ℝ → ℝ}
    (ha : ZeroSequence f a) (hu : ZeroSequence g u)
    (gap : ∀ k, 1 ≤ k → u k < a k ∧ a k < u (k+1))
    (h : AiryPhaseIndex a (1/4)) :
    ∀ᶠ k : ℕ in atTop, |T (u k) - (k-3/4)*π| ≤ 2 := by
  filter_upwards [close h, (tendsto_sub_atTop_nat 1).eventually (close h),
    eventually_ge_atTop 2] with k hi lo hk
  have p : 1 ≤ k-1 := by omega
  have l := tinc (ha.2.2.1 _ p).le (gap _ p).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at l
  have r := tinc (hu.2.2.1 k (by omega)).le (gap k (by omega)).1
  simp only [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at lo
  rw [abs_le] at lo hi ⊢
  constructor <;> linarith [pi_lt_d2]

lemma after {b v : ℕ → ℝ} {f g : ℝ → ℝ}
    (hb : ZeroSequence f b) (hv : ZeroSequence g v)
    (gap : ∀ k, 1 ≤ k → b k < v k ∧ v k < b (k+1))
    (h : AiryPhaseIndex b (3/4)) :
    ∀ᶠ k : ℕ in atTop, |T (v k) - (k-1/4)*π| ≤ 2 := by
  have ts : Tendsto (fun k : ℕ => k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  filter_upwards [close h, ts.eventually (close h), eventually_ge_atTop 1] with k lo hi hk
  have l := tinc (hb.2.2.1 k hk).le (gap k hk).1
  have r := tinc (hv.2.2.1 k hk).le (gap k hk).2
  simp only [Nat.cast_add, Nat.cast_one] at hi
  rw [abs_le] at lo hi ⊢
  constructor <;> linarith [pi_lt_d2]

lemma sharpen {u : ℕ → ℝ} {c C : ℝ} (hc : c ≤ 1) (hC : 0 < C)
    (bound : ∀ᶠ k : ℕ in atTop, |T (u k) - (k-c)*π| ≤ 2)
    (osc : ∀ᶠ k : ℕ in atTop, 0 < u k ∧
      |Real.sin (T (u k) + c*π)| ≤ C * (u k)^(-(3/2):ℝ)) :
    AiryPhaseIndex u c := by
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [bound,osc,eventually_ge_atTop 4] with k h ho hk
  have big : (4:ℝ) ≤ k := by exact_mod_cast hk
  have pk : (0:ℝ) < k := by linarith
  have low : (k:ℝ) ≤ T (u k) := by
    nlinarith [pi_gt_three, (abs_le.mp h).1, mul_le_mul_of_nonneg_right hc pi_pos.le,
      mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr pi_gt_three.le)]
  let x := T (u k) - (k-c)*π
  have cubic : |x|^3 ≤ 4*|x| := by
    change |x| ≤ 2 at h
    nlinarith [mul_le_mul_of_nonneg_right (show |x|^2 ≤ 4 by nlinarith [abs_nonneg x])
      (abs_nonneg x)]
  have est : |x| ≤ 3 * |Real.sin x| := by
    linarith [Real.abs_sub_sin_le x, abs_sub_abs_le_abs_sub x (Real.sin x)]
  apply est.trans
  rw [show x = T (u k) + c*π - k*π by unfold x; ring, Real.sin_sub_nat_mul_pi,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  apply (mul_le_mul_of_nonneg_left ho.2 (by norm_num : (0:ℝ) ≤ 3)).trans
  rw [rpow_neg ho.1.le, ← mul_assoc, ← div_eq_mul_inv]
  unfold T at low
  exact div_le_div_of_nonneg_left (by positivity) pk (by linarith)

lemma oscillation :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop, 0 < s ∧
      (deriv AiReal (-s) = 0 → |Real.sin (T s + 3/4*π)| ≤ C*s^(-(3/2):ℝ)) ∧
      (BiReal (-s) = 0 → |Real.sin (T s + 3/4*π)| ≤ C*s^(-(3/2):ℝ)) ∧
      (deriv BiReal (-s) = 0 → |Real.sin (T s + 1/4*π)| ≤ C*s^(-(3/2):ℝ)) := by
  obtain ⟨C,R,hC,hr,h⟩ := asymptotics.2.1
  refine ⟨C,hC,eventually_atTop.2 ⟨R,fun s hs => ?_⟩⟩
  have hp := hr.trans_le hs
  have cast (x : ℝ) : ‖(↑x : ℂ)‖ = |x| := by simp
  have sh : Real.sin (T s + 3/4*π) = Real.cos (T s + π/4) := by
    rw [show T s + 3/4*π = T s + π/4 + π/2 by ring, Real.sin_add_pi_div_two]
  refine ⟨hp,?_,?_,?_⟩
  · intro hz
    have a : (↑(deriv AiReal (-s)) : ℂ) = deriv Ai (-↑s) := by
      simpa using (Ai_real_derivs 1 (-s)).1
    rw [hz,Complex.ofReal_zero] at a
    have e := (h s hs).2.1
    simp only [← a,mul_zero,zero_add] at e
    rw [sh,← cast]
    unfold T
    push_cast [Complex.ofReal_cpow hp.le]
    exact e
  · intro hz
    have b : (↑(BiReal (-s)) : ℂ) = Bi (-↑s) := by
      simpa using (Bi_real_derivs 0 (-s)).1
    rw [hz,Complex.ofReal_zero] at b
    have e := (h s hs).2.2.1
    simp only [← b,mul_zero,zero_sub,norm_neg] at e
    rw [sh,← cast]
    unfold T
    push_cast [Complex.ofReal_cpow hp.le]
    exact e
  · intro hz
    have b : (↑(deriv BiReal (-s)) : ℂ) = deriv Bi (-↑s) := by
      simpa using (Bi_real_derivs 1 (-s)).1
    rw [hz,Complex.ofReal_zero] at b
    have e := (h s hs).2.2.2.1
    simp only [← b,mul_zero,zero_sub,norm_neg] at e
    rw [show 1/4*π = π/4 by ring,← cast]
    unfold T
    push_cast [Complex.ofReal_cpow hp.le]
    exact e

end Zeros

theorem airyZeros : Expected.airyZeros := by
  obtain ⟨a,u,b,v,ha,hu,hb,hv,g⟩ := airyInterlace
  have ia := Zeros.first ha
  obtain ⟨C,hC,osc⟩ := Zeros.oscillation
  have ib : AiryPhaseIndex b (3/4) := by
    apply Zeros.sharpen (by norm_num) hC (Zeros.between ha hb (fun k hk => (g k hk).1) ia)
    filter_upwards [hb.2.1.eventually osc,eventually_ge_atTop 1] with k h hk
    exact ⟨h.1,h.2.2.1 ((hb.2.2.2 _).mpr ⟨k,hk,rfl⟩)⟩
  refine ⟨airyLocation,a,u,b,v,ha,hu,hb,hv,g,ia,?_,ib,?_⟩
  · apply Zeros.sharpen (by norm_num) hC (Zeros.between ha hu (fun k hk => (g k hk).2.1) ia)
    filter_upwards [hu.2.1.eventually osc,eventually_ge_atTop 1] with k h hk
    exact ⟨h.1,h.2.1 ((hu.2.2.2 _).mpr ⟨k,hk,rfl⟩)⟩
  · apply Zeros.sharpen (by norm_num) hC (Zeros.after hb hv (fun k hk => (g k hk).2.2) ib)
    filter_upwards [hv.2.1.eventually osc,eventually_ge_atTop 1] with k h hk
    exact ⟨h.1,h.2.2.2 ((hv.2.2.2 _).mpr ⟨k,hk,rfl⟩)⟩

end JointExpansions.AN14
