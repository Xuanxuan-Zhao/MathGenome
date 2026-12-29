import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.AiryInterlace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.AiryLocation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_AIRY_ASYMPTOTICS
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace JointExpansions.AN14
open Filter Set Real JointExpansions.AN15.Airy

private lemma primitive (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ F : ℝ → ℝ, F 0 = 0 ∧ ∀ x, HasDerivAt F (f x) x := by
  refine ⟨fun x => ∫ t in (0 : ℝ)..x, f t, by simp, fun x => ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

private structure Phase (f d θ : ℝ → ℝ) : Prop where
  cont : Continuous θ
  mono : StrictMonoOn θ (Ici 0)
  top : Tendsto θ atTop atTop
  init : θ 0 = π/2 - arctan (d 0 / f 0)
  align : ∀ x, f x * cos (θ x) = d x * sin (θ x)

set_option maxHeartbeats 800000 in
private lemma phase_exists (f d : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (d x) x)
    (hd : ∀ x, HasDerivAt d (-x * f x) x) (hp : 0 < f 0)
    (hn : ∀ x, f x = 0 → d x ≠ 0) : ∃ θ, Phase f d θ := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have pos (x : ℝ) : 0 < d x ^ 2 + f x ^ 2 := by
    by_cases h : f x = 0
    · have := hn x h
      positivity
    positivity
  let w := fun x => (d x ^ 2 + x * f x ^ 2) / (d x ^ 2 + f x ^ 2)
  let v := fun x => ((x - 1) * f x * d x) / (d x ^ 2 + f x ^ 2)
  obtain ⟨W,hW,W'⟩ := primitive w (by
    unfold w
    exact Continuous.div (by fun_prop) (by fun_prop) fun x => (pos x).ne')
  obtain ⟨V,hV,V'⟩ := primitive v (by
    unfold v
    exact Continuous.div (by fun_prop) (by fun_prop) fun x => (pos x).ne')
  let θ := fun x => W x + (π/2 - arctan (d 0 / f 0))
  have ht (x) : HasDerivAt θ (w x) x := (W' x).add_const _
  have ct : Continuous θ := continuous_iff_continuousAt.mpr fun x => (ht x).continuousAt
  have init : θ 0 = π/2 - arctan (d 0 / f 0) := by simp [θ,hW]
  refine ⟨θ, ct, strictMonoOn_of_deriv_pos (convex_Ici _) ct.continuousOn ?_, ?_, init, ?_⟩
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(ht x).deriv]
    apply div_pos _ (pos x)
    by_cases h : f x = 0
    · have := hn x h
      positivity
    positivity
  · have sub (x) := (ht x).sub (hasDerivAt_id' x)
    have m : MonotoneOn (fun x => θ x - x) (Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) (ct.sub continuous_id').continuousOn
        (fun x _ => (sub x).differentiableAt.differentiableWithinAt)
      intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      rw [(sub x).deriv, sub_nonneg]
      exact (le_div_iff₀ (pos x)).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (sq_nonneg (f x))])
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (b - θ 1 + 1)] with x hx hb
    have h : θ 1 - 1 ≤ θ x - x := m (by simp) (mem_Ici.mpr hx) hx
    linarith
  · let E := fun x => exp (V x) * (f x * cos (θ x) - d x * sin (θ x))
    have de (x) : HasDerivAt E 0 x := by
      convert (V' x).exp.mul (((hf x).mul (ht x).cos).sub ((hd x).mul (ht x).sin)) using 1
      dsimp [v,w]
      have := (pos x).ne'
      field_simp
      ring
    have e0 : E 0 = 0 := by
      have h := tan_arctan (d 0 / f 0)
      rw [tan_eq_sin_div_cos, div_eq_div_iff (cos_arctan_pos _).ne' hp.ne'] at h
      dsimp [E]
      rw [init, cos_pi_div_two_sub, sin_pi_div_two_sub, mul_comm (f 0), h, sub_self, mul_zero]
    intro x
    have e := is_const_of_deriv_eq_zero (fun y => (de y).differentiableAt)
      (fun y => (de y).deriv) x 0
    rw [e0] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (exp_pos _).ne')

private lemma enumeratePhase {f d θ : ℝ → ℝ} (h : Phase f d θ)
    (g : ℝ → ℝ) (c : ℝ) (hc : 0 < θ 0 + c) (hc' : θ 0 + c < π)
    (neg : ∀ y, g y = 0 → y < 0)
    (zero : ∀ x, g (-x) = 0 ↔ sin (θ x + c) = 0) :
    ∃ a, ZeroSequence g a ∧ ∀ k : ℕ, 1 ≤ k → θ (a k) + c = k * π := by
  have ex (k : ℕ) : ∃ x : ℝ, 1 ≤ k → 0 < x ∧ θ x + c = k * π := by
    by_cases hk : 1 ≤ k
    · have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have low : θ 0 < k * π - c := by nlinarith [pi_pos]
      obtain ⟨y,hy,hy'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
        (h.top.eventually (eventually_ge_atTop (k * π - c)))).exists
      obtain ⟨x,hx,e⟩ := intermediate_value_Icc hy h.cont.continuousOn
        (show (k : ℝ) * π - c ∈ Icc (θ 0) (θ y) from ⟨low.le,hy'⟩)
      refine ⟨x,fun _ => ⟨hx.1.lt_of_ne ?_, by linarith⟩⟩
      rintro rfl
      exact low.ne e
    exact ⟨0,fun hk' => (hk hk').elim⟩
  choose a ha using ex
  have mem (k) (hk : 1 ≤ k) : a k ∈ Ici (0 : ℝ) := (ha k hk).1.le
  refine ⟨a, ⟨?_, ?_, fun k hk => (ha k hk).1, ?_⟩, fun k hk => (ha k hk).2⟩
  · intro i hi j hj hij
    apply (h.mono.lt_iff_lt (mem i hi) (mem j hj)).mp
    linarith [(ha i hi).2, (ha j hj).2, mul_lt_mul_of_pos_right
      (show (i : ℝ) < j by exact_mod_cast hij) pi_pos]
  · refine tendsto_atTop.2 fun b => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt ((θ (max b 0) + c) / π)
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 1] with k hnk hk
    apply (le_max_left b 0).trans
    apply (h.mono.le_iff_le (mem_Ici.mpr (le_max_right b 0)) (mem k hk)).mp
    linarith [(ha k hk).2, (div_lt_iff₀ pi_pos).mp
      (hn.trans_le (show (n : ℝ) ≤ k by exact_mod_cast hnk))]
  · intro x
    constructor
    · intro hx
      have xp : 0 < x := neg_neg_iff_pos.mp (neg _ hx)
      obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp ((zero x).mp hx)
      have nx : 0 < (n : ℝ) := pos_of_mul_pos_left (by
        rw [hn]
        linarith [h.mono (by simp) (mem_Ici.mpr xp.le) xp]) pi_pos.le
      have ni : 0 < n := by exact_mod_cast nx
      have nk : 1 ≤ n.toNat := by omega
      refine ⟨_,nk,h.mono.injOn (mem _ nk) (mem_Ici.mpr xp.le) ?_⟩
      have eq := (ha _ nk).2
      rw [show (n.toNat : ℝ) = n by exact_mod_cast Int.toNat_of_nonneg ni.le] at eq
      linarith
    · rintro ⟨k,hk,rfl⟩
      rw [zero, (ha k hk).2, sin_nat_mul_pi]

private lemma phaseZeros {f d θ : ℝ → ℝ} (h : Phase f d θ)
    (hn : ∀ x, f x = 0 → d x ≠ 0) (x : ℝ) :
    (f x = 0 ↔ sin (θ x) = 0) ∧ (d x = 0 ↔ cos (θ x) = 0) := by
  have e := h.align x
  have u := sin_sq_add_cos_sq (θ x)
  constructor <;> constructor <;> intro z <;> rw [z] at e <;>
    simp only [zero_mul, mul_zero, mul_eq_zero] at e
  · exact (mul_eq_zero.mp e.symm).resolve_left (hn x z)
  · exact e.resolve_right (by intro q; rw [z,q] at u; norm_num at u)
  · exact e.resolve_left (fun q => hn x q z)
  · exact (mul_eq_zero.mp e.symm).resolve_right (by intro q; rw [z,q] at u; norm_num at u)

private lemma phaseGap {f d g e θ φ : ℝ → ℝ} (a : Phase f d θ) (b : Phase g e φ)
    (wr : ∀ x, f x * e x ≠ d x * g x)
    (lo : θ 0 < φ 0) (hi : φ 0 < θ 0 + π) (x : ℝ) (hx : 0 ≤ x) :
    θ x < φ x ∧ φ x < θ x + π := by
  have sep (y : ℝ) : g y * cos (θ y) ≠ e y * sin (θ y) := by
    intro q
    have p := a.align y
    have hc : (f y * e y - d y * g y) * cos (θ y) = 0 := by
      linear_combination e y * p - d y * q
    have hs : (f y * e y - d y * g y) * sin (θ y) = 0 := by
      linear_combination g y * p - f y * q
    have hn := sub_ne_zero.mpr (wr y)
    have u := sin_sq_add_cos_sq (θ y)
    rw [(mul_eq_zero.mp hc).resolve_left hn, (mul_eq_zero.mp hs).resolve_left hn] at u
    norm_num at u
  constructor
  · by_contra! h
    obtain ⟨y,_,hy⟩ := intermediate_value_Icc' hx (b.cont.sub a.cont).continuousOn
      (show (0 : ℝ) ∈ Icc (φ x - θ x) (φ 0 - θ 0) from ⟨by linarith,by linarith⟩)
    exact sep y (by simpa only [sub_eq_zero.mp hy] using b.align y)
  · by_contra! h
    obtain ⟨y,_,hy⟩ := intermediate_value_Icc hx (b.cont.sub a.cont).continuousOn
      (show π ∈ Icc (φ 0 - θ 0) (φ x - θ x) from ⟨by linarith,by linarith⟩)
    change φ y - θ y = π at hy
    exact sep y (by simpa [show φ y = θ y + π by linarith] using b.align y)

private lemma reflected (F : ℂ → ℂ) (f : ℝ → ℝ)
    (realD : ∀ (n : ℕ) (x : ℝ), (↑(iteratedDeriv n f x) : ℂ) = iteratedDeriv n F x ∧
      HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x)
    (ode : ∀ z, deriv (deriv F) z = z * F z) :
    (∀ x : ℝ, (f x : ℂ) = F x) ∧ (∀ x : ℝ, (↑(deriv f x) : ℂ) = deriv F x) ∧
    (∀ x : ℝ, HasDerivAt (fun y => f (-y)) (-deriv f (-x)) x) ∧
    (∀ x : ℝ, HasDerivAt (fun y => -deriv f (-y)) (-x * f (-x)) x) := by
  have r (x : ℝ) : (f x : ℂ) = F x := by simpa using (realD 0 x).1
  refine ⟨r, fun x => by simpa using (realD 1 x).1, ?_, ?_⟩
  · intro x
    have hd : HasDerivAt f (deriv f (-x)) (-x) := by simpa using (realD 0 (-x)).2
    simpa [Function.comp_def] using hd.comp x (hasDerivAt_id' x).neg
  · intro x
    have eq : iteratedDeriv 2 f (-x) = -x * f (-x) := by
      apply Complex.ofReal_injective
      rw [(realD 2 (-x)).1, iteratedDeriv_succ, iteratedDeriv_one, ode,
        Complex.ofReal_mul, r]
    have hd : HasDerivAt (deriv f) (-x * f (-x)) (-x) := by
      rw [← eq]
      simpa using (realD 1 (-x)).2
    simpa [Function.comp_def] using! (hd.comp x (hasDerivAt_id' x).neg).neg

private lemma comparePhase {f d θ g h : ℝ → ℝ} {u v : ℕ → ℝ}
    (p : Phase f d θ) (hu : ZeroSequence g u) (hv : ZeroSequence h v)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (lt : θ (u i) < θ (v j)) : u i < v j :=
  (p.mono.lt_iff_lt (mem_Ici.mpr (hu.2.2.1 i hi).le)
    (mem_Ici.mpr (hv.2.2.1 j hj).le)).mp lt

set_option maxHeartbeats 1000000 in
theorem airyInterlace : Expected.airyInterlace := by
  obtain ⟨la,la',lb,lb',a0,a1,_,_,b0,b1⟩ := airyLocation
  obtain ⟨ra,ra',da,da'⟩ := reflected Ai AiReal Ai_real_derivs canonicalAi.2
  obtain ⟨rb,rb',db,db'⟩ := reflected Bi BiReal Bi_real_derivs canonicalBi.2
  let f := fun x : ℝ => AiReal (-x)
  let d := fun x : ℝ => -deriv AiReal (-x)
  let g := fun x : ℝ => BiReal (-x)
  let e := fun x : ℝ => -deriv BiReal (-x)
  have wr (x : ℝ) : f x * e x ≠ d x * g x := by
    have w : AiReal (-x) * deriv BiReal (-x) - deriv AiReal (-x) * BiReal (-x) = 1 / π := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, ra, rb, ra', rb',
        asymptotics.2.2, Complex.ofReal_div, Complex.ofReal_one]
    dsimp [f,e,d,g]
    linarith [one_div_pos.mpr pi_pos]
  have na (x) (h : f x = 0) : d x ≠ 0 := fun q => wr x (by rw [h,q,zero_mul,zero_mul])
  have nb (x) (h : g x = 0) : e x ≠ 0 := fun q => wr x (by rw [h,q,mul_zero,mul_zero])
  have fp : 0 < f 0 := by simpa [f] using a0
  have gp : 0 < g 0 := by simpa [g] using b0
  have dp : 0 < d 0 := by simpa [d] using a1
  have en : e 0 < 0 := by simpa [e] using b1
  obtain ⟨θ,A⟩ := phase_exists f d da da' fp na
  obtain ⟨φ,B⟩ := phase_exists g e db db' gp nb
  have t : 0 < θ 0 := by rw [A.init]; exact sub_pos.mpr (arctan_lt_pi_div_two _)
  have t' : θ 0 < π/2 := by rw [A.init]; exact sub_lt_self _ (arctan_pos.mpr (div_pos dp fp))
  have p : π/2 < φ 0 := by
    rw [B.init]
    linarith [arctan_lt_zero.mpr (div_neg_of_neg_of_pos en gp)]
  have p' : φ 0 < π := by rw [B.init]; linarith [neg_pi_div_two_lt_arctan (e 0 / g 0)]
  have gap := phaseGap A B wr (t'.trans p) (by linarith)
  obtain ⟨a,ha,ea⟩ := enumeratePhase A AiReal 0 (by linarith) (by linarith)
    (fun y h => (la y (by rw [← ra,h,Complex.ofReal_zero])).2.1)
    (fun x => by simpa only [add_zero] using (phaseZeros A na x).1)
  obtain ⟨b,hb,eb⟩ := enumeratePhase B BiReal 0 (by linarith) (by linarith)
    (fun y h => (lb y (by rw [← rb,h,Complex.ofReal_zero])).1)
    (fun x => by simpa only [add_zero] using (phaseZeros B nb x).1)
  obtain ⟨a',ha',ea'⟩ := enumeratePhase A (deriv AiReal) (π/2) (by linarith) (by linarith)
    (fun y h => (la' y (by rw [← ra',h,Complex.ofReal_zero])).2.1)
    (fun x => by simpa [d, sin_add_pi_div_two] using (phaseZeros A na x).2)
  obtain ⟨b',hb',eb'⟩ := enumeratePhase B (deriv BiReal) (-(π/2)) (by linarith) (by linarith)
    (fun y h => (lb' y (by rw [← rb',h,Complex.ofReal_zero])).1)
    (fun x => by
      rw [← sub_eq_add_neg, sin_sub_pi_div_two, neg_eq_zero]
      simpa [e] using (phaseZeros B nb x).2)
  refine ⟨a,a',b,b',ha,ha',hb,hb',?_⟩
  intro k hk
  have hs : 1 ≤ k+1 := by omega
  have ga := gap (a k) (ha.2.2.1 k hk).le
  have s := eb (k+1) hs
  have r := ea' (k+1) hs
  push_cast at s r
  refine ⟨⟨comparePhase B hb ha hk hk ?_, comparePhase B ha hb hk hs ?_⟩,
    ⟨comparePhase A ha' ha hk hk ?_, comparePhase A ha ha' hk hs ?_⟩,
    ⟨comparePhase B hb hb' hk hk ?_, comparePhase B hb' hb hk hs ?_⟩⟩ <;>
    linarith only [ga.1,ga.2,ea k hk,ea' k hk,eb k hk,eb' k hk,s,r,pi_pos]

end JointExpansions.AN14
