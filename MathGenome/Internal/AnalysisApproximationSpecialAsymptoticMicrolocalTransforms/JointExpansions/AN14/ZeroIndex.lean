import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ZeroIndex
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderGaps
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C05_BESSEL_POISSON
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Batteries.Tactic.OpenPrivate

open Complex Set Filter
open scoped Real Topology
noncomputable section
namespace JointExpansions.AN14
open private dj jr wr betweenJ from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderGaps

private lemma root {ν : ℝ} (h : -1 < ν) {k : ℕ} (hk : 1 ≤ k) :
    0 < jZero ν k ∧ besselJ ν (jZero ν k) = 0 :=
  ((jZero_enum ν h).2 _).mpr ⟨k,hk,rfl⟩

private lemma jc (ν x : ℝ) (hx : 0 < x) :
    ContinuousAt (fun p : ℝ × ℝ => besselJ p.1 p.2) (ν,x) :=
  (first_joint (ν,x) (ofReal_mem_slitPlane.mpr hx)).1.continuousAt.comp (x := (ν,x))
    (f := fun p : ℝ × ℝ => ((p.1 : ℂ),(p.2 : ℂ))) (by fun_prop)

private lemma origin (ν : ℝ) (h : -1 < ν) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (ν,0), 0 < p.2 → besselJ p.1 p.2 ≠ 0 := by
  obtain ⟨C,_,H⟩ := cylinder_remainder (-1) _
    ((isCompact_Icc (a := ν-1) (b := ν+1)).image continuous_ofReal)
  have cg : Continuous (fun p : ℝ × ℝ => ‖(Gamma (1 + (p.1 : ℂ)))⁻¹‖) :=
    (Gamma_reciprocal.2.1.continuous.comp
      (show Continuous (fun p : ℝ × ℝ => 1 + (p.1 : ℂ)) by fun_prop)).norm
  have small : ∀ᶠ p : ℝ × ℝ in 𝓝 (ν,0),
      C * ‖(p.2 : ℂ)‖^2 < ‖(Gamma (1 + (p.1 : ℂ)))⁻¹‖ := by
    apply Filter.Tendsto.eventually_lt (g := fun p : ℝ × ℝ => ‖(Gamma (1 + (p.1 : ℂ)))⁻¹‖)
      (Continuous.continuousAt (f := fun p : ℝ × ℝ => C * ‖(p.2 : ℂ)‖^2) (by fun_prop)) cg.continuousAt
    simp only [ofReal_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact norm_pos_iff.mpr (inv_ne_zero (Gamma_ne_zero_of_re_pos (by simp; linarith)))
  filter_upwards [small, continuous_fst.continuousAt.eventually
    (Icc_mem_nhds (show ν-1 < ν by linarith) (show ν < ν+1 by linarith)),
    continuous_snd.continuousAt.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with p hp hm hl hx
  rw [(cylinder_expansion p.1 p.2 (ofReal_mem_slitPlane.mpr hx)).1]
  apply mul_ne_zero (cpow_ne_zero_iff.mpr (.inl
    (div_ne_zero (ofReal_ne_zero.mpr hx.ne') (by norm_num))))
  intro e
  have hh := H _ ⟨p.1,hm,rfl⟩ p.2 (by rw [norm_real,Real.norm_eq_abs,abs_of_pos hx]; exact hl)
  rw [e,zero_sub,norm_neg,one_div] at hh
  exact hp.not_ge hh

private lemma persist {ν r a b : ℝ} (ha : 0 ≤ a) (l : a < r) (u : r < b)
    (hr : besselJ ν r = 0) :
    ∀ᶠ μ : ℝ in 𝓝 ν, ∃ x ∈ Ioo a b, besselJ μ x = 0 := by
  let f := fun x : ℝ => (besselJ ν x).re
  have rp := ha.trans_lt l
  have fr : f r = 0 := (jr ν r rp).mpr hr
  have nd : (deriv (besselJ ν) r).re ≠ 0 := by
    intro e
    exact wr ν r rp (by rw [e,(jr ν r rp).mpr hr,zero_mul,zero_mul])
  have low : ∃ x ∈ Ioo a b, f x < 0 := by
    by_contra! hn
    have hm : IsLocalMin f r := Filter.eventually_of_mem (Ioo_mem_nhds l u)
      (fun x hx => fr.le.trans (hn x hx))
    exact nd (hm.hasDerivAt_eq_zero (dj ν r rp))
  have high : ∃ x ∈ Ioo a b, 0 < f x := by
    by_contra! hn
    have hm : IsLocalMax f r := Filter.eventually_of_mem (Ioo_mem_nhds l u)
      (fun x hx => (hn x hx).trans fr.ge)
    exact nd (hm.hasDerivAt_eq_zero (dj ν r rp))
  obtain ⟨x,hx,ex⟩ := low
  obtain ⟨y,hy,ey⟩ := high
  have c : ∀ z ∈ Ioo a b, ContinuousAt (fun μ : ℝ => (besselJ μ z).re) ν :=
    fun z hz => continuous_re.continuousAt.comp ((jc ν z (ha.trans_lt hz.1)).comp (x := ν)
      (f := fun μ => (μ,z)) (by fun_prop))
  filter_upwards [(c x hx).eventually (gt_mem_nhds ex),
    (c y hy).eventually (lt_mem_nhds ey)] with μ hx' hy'
  obtain ⟨t,ht,e⟩ := isPreconnected_Ioo.intermediate_value hx hy
    (f := fun t : ℝ => (besselJ μ t).re)
    (fun t ht => (dj μ t (ha.trans_lt ht.1)).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ _ from ⟨le_of_lt hx',le_of_lt hy'⟩)
  exact ⟨t,ht,(jr μ t (ha.trans_lt ht.1)).mp e⟩

-- A second J zero approaching this branch would force a nearby Y zero.
private lemma separated {ν r : ℝ} (hr : 0 < r) (e : besselJ ν r = 0)
    {f : ℝ → ℝ} (cf : ContinuousAt f ν) (hf : f ν = r)
    (ef : ∀ᶠ μ : ℝ in 𝓝 ν, besselJ μ (f μ) = 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (ν,r), f p.1 < p.2 → besselJ p.1 p.2 ≠ 0 := by
  have cy : ContinuousAt (fun p : ℝ × ℝ => besselY p.1 p.2) (ν,r) :=
    (second_joint (ν,r) (ofReal_mem_slitPlane.mpr hr)).1.continuousAt.comp (x := (ν,r))
      (f := fun p : ℝ × ℝ => ((p.1 : ℂ),(p.2 : ℂ))) (by fun_prop)
  have ny : besselY ν r ≠ 0 := by
    intro ey
    exact wr ν r hr (by rw [ey,e,zero_re,mul_zero,zero_mul])
  obtain ⟨δ,hd,H⟩ := Metric.eventually_nhds_iff.mp (cy.eventually_ne ny)
  have c : Tendsto (fun p : ℝ × ℝ => (p.1,f p.1)) (𝓝 (ν,r)) (𝓝 (ν,r)) := by
    have hh : ContinuousAt (fun p : ℝ × ℝ => (p.1,f p.1)) (ν,r) :=
      continuousAt_fst.prodMk (cf.comp continuousAt_fst)
    simpa [ContinuousAt,hf] using hh
  filter_upwards [c (Metric.ball_mem_nhds _ hd),Metric.ball_mem_nhds (ν,r) hd,
    (continuousAt_fst : Tendsto Prod.fst (𝓝 (ν,r)) (𝓝 ν)).eventually ef,
    c.eventually (continuousAt_snd.eventually (lt_mem_nhds hr))] with p hp hq he hpos l z
  obtain ⟨t,ht,et⟩ := betweenJ p.1 _ _ hpos l he z
  apply H (y := (p.1,t)) _ et
  change dist (p.1,f p.1) (ν,r) < δ at hp
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt] at hp hq ⊢
  exact ⟨hq.1,by constructor <;> linarith [hp.2.1,hq.2.2,ht.1,ht.2]⟩

/-- The k-th positive zero varies continuously with the real order above -1.
For the lower bound, compactness excludes a new k-th zero below the old one.
For the upper bound, a sign change persists above the preceding branch. -/
theorem jZero_cont {ν : ℝ} (hν : -1 < ν) (k : ℕ) (hk : 1 ≤ k) :
    ContinuousAt (fun μ => jZero μ k) ν := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have r := root hν hk
    have neigh : ∀ᶠ μ in 𝓝 ν, -1 < μ := lt_mem_nhds hν
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have ex : ∀ᶠ μ in 𝓝 ν, ∀ x ∈ Icc 0 a, jZero μ k ≠ x := by
        apply isCompact_Icc.eventually_forall_of_forall_eventually
        intro x hx
        have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (ν,x), -1 < p.1 :=
          continuousAt_fst.eventually neigh
        rcases hx.1.eq_or_lt with e|xp
        · subst x
          filter_upwards [hn,origin ν hν] with p hp ho eq
          have hr := root hp hk
          rw [eq] at hr
          exact ho hr.1 hr.2
        by_cases z : besselJ ν x = 0
        · obtain ⟨i,hi,ei⟩ := ((jZero_enum ν hν).2 x).mp ⟨xp,z⟩
          have ik : i < k := by
            by_contra! h
            have le := (jZero_enum ν hν).1.monotoneOn hk hi h
            exact (hx.2.trans_lt ha).not_ge (ei ▸ le : jZero ν k ≤ x)
          have s := separated xp z (ih i ik hi) ei
            (neigh.mono fun μ h => (root h hi).2)
          filter_upwards [hn,s] with p hp hs eq
          have l := (jZero_enum p.1 hp).1 hi hk ik
          have hr := (root hp hk).2
          rw [eq] at l hr
          exact hs l hr
        filter_upwards [hn,(jc ν x xp).eventually_ne z] with p hp hz eq
        exact hz (eq ▸ (root hp hk).2)
      filter_upwards [neigh,ex] with μ hm he
      exact lt_of_not_ge fun l => he _ ⟨(root hm hk).1.le,l⟩ rfl
    · intro b hb
      have aux : ∃ a : ℝ, 0 ≤ a ∧ a < jZero ν k ∧
          ∀ᶠ μ in 𝓝 ν, ∀ i : ℕ, 1 ≤ i → i < k → jZero μ i ≤ a := by
        by_cases h : k = 1
        · exact ⟨0,le_rfl,r.1,Eventually.of_forall fun _ i hi l => by omega⟩
        have hp : 1 ≤ k-1 := by omega
        have lt : k-1 < k := by omega
        obtain ⟨a,la,ua⟩ := exists_between ((jZero_enum ν hν).1 hp hk lt)
        refine ⟨a,((root hν hp).1.trans la).le,ua,?_⟩
        filter_upwards [neigh,(ih _ lt hp).eventually (ge_mem_nhds la)] with μ hm hl i hi il
        exact ((jZero_enum μ hm).1.monotoneOn hi hp (by omega)).trans hl
      obtain ⟨a,ap,al,ae⟩ := aux
      filter_upwards [neigh,ae,persist ap al hb r.2] with μ hm he hz
      obtain ⟨x,hx,z⟩ := hz
      obtain ⟨i,hi,ei⟩ := ((jZero_enum μ hm).2 x).mp ⟨ap.trans_lt hx.1,z⟩
      have ki : k ≤ i := le_of_not_gt fun l => hx.1.not_ge (ei ▸ he i hi l)
      exact ((jZero_enum μ hm).1.monotoneOn hk hi ki).trans_lt (ei.trans_lt hx.2)

private lemma half_zero (x : ℝ) (hx : 0 < x) :
    besselJ ((1/2 : ℝ) : ℂ) x = 0 ↔ Real.sin x = 0 := by
  have h := (bessel_poisson (1/2) x (by norm_num) (ofReal_mem_slitPlane.mpr hx)).2.2.1
  have nz : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hp : ((x : ℂ)/2)^(1/2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (div_ne_zero nz (by norm_num)))
  have hs : (↑(Real.sqrt π) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hi := mul_ne_zero I_ne_zero nz
  rw [ofReal_div,ofReal_one,ofReal_ofNat,h]
  simp only [sub_self,cpow_zero,mul_one,integral_exp_mul_complex hi,
    show (1/2+1/2 : ℂ) = 1 by norm_num, Gamma_one,ofReal_neg,ofReal_one,mul_neg]
  rw [mul_eq_zero,or_iff_right (div_ne_zero hp hs),div_eq_zero_iff,or_iff_left hi,
    ← ofReal_eq_zero (z := Real.sin x),ofReal_sin,Complex.sin,neg_mul,mul_comm I (x : ℂ),
    div_eq_zero_iff,or_iff_left (by norm_num : (2 : ℂ) ≠ 0),mul_eq_zero,
    or_iff_left I_ne_zero,sub_eq_zero,sub_eq_zero,eq_comm]

private lemma half_index (k : ℕ) (hk : 1 ≤ k) : jZero (1/2) k = k * π := by
  have h : (-1 : ℝ) < 1/2 := by norm_num
  have p := Real.pi_pos
  have s := (jZero_enum _ h).1
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have r := root h hk
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp ((half_zero _ r.1).mp r.2)
    have np : (0:ℝ) < n := pos_of_mul_pos_left (r.1.trans_eq hn.symm) p.le
    have npos : 0 < n := by exact_mod_cast np
    lift n to ℕ using npos.le
    push_cast at hn
    have kp : 0 < (k : ℝ) * π := mul_pos (by exact_mod_cast (show 0 < k by omega) : (0:ℝ) < k) p
    obtain ⟨i,hi,ei⟩ := ((jZero_enum _ h).2 _).mp
      ⟨kp,(half_zero _ kp).mpr (Real.sin_nat_mul_pi _)⟩
    have ki : k ≤ i := by
      by_contra! l
      rw [ih i l hi] at ei
      exact (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr l) p).ne ei
    have nk : k ≤ n := by
      by_contra! l
      have hn' : 1 ≤ n := by omega
      exact (s hn' hk l).ne ((ih n l hn').trans hn)
    exact le_antisymm ((s.monotoneOn hk hi ki).trans ei.le)
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr nk) p.le).trans hn.le)

-- At a zero of either component, its entire leading term is bounded by the remainder.
private lemma far_bounds (a b : ℝ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ ν ∈ Icc a b, ∀ x : ℝ, R ≤ x →
      (besselJ ν x = 0 → |Real.cos (x - π * ν / 2 - π / 4)| ≤ C / x) ∧
      (besselY ν x = 0 → |Real.sin (x - π * ν / 2 - π / 4)| ≤ C / x) := by
  obtain ⟨C,R,hC,hR,H⟩ := hankelH1_far a b 1 le_rfl
  refine ⟨C,R,hC,hR,fun ν hv x hx => ?_⟩
  obtain ⟨r,er,hw⟩ := H ν hv x hx
  dsimp only at hw
  let t := x - π * ν / 2 - π / 4
  let z := exp ((t : ℂ) * I)
  have ez : ‖z*r‖ ≤ C/x := by
    rw [norm_mul,show ‖z‖ = 1 by simp [z],one_mul]
    simpa using er
  have hx' := hR.trans_le hx
  have hs : Real.sqrt (2/(π*x)) ≠ 0 := by positivity
  have hh : (∑ k ∈ Finset.range 1, I^k * (farA ν k : ℂ) / (x : ℂ)^k) = 1 := by
    simp [farA]
  rw [hh,mul_comm I (t : ℂ),mul_assoc, mul_add, mul_one] at hw
  constructor
  · intro e
    have h := hw.2.1.symm.trans e
    rw [ofReal_eq_zero,re_ofReal_mul,mul_eq_zero,or_iff_right hs,add_re] at h
    change |Real.cos t| ≤ _
    rw [← exp_ofReal_mul_I_re,eq_neg_of_add_eq_zero_left h,abs_neg]
    exact (abs_re_le_norm _).trans ez
  · intro e
    have h := hw.2.2.symm.trans e
    rw [ofReal_eq_zero,im_ofReal_mul,mul_eq_zero,or_iff_right hs,add_im] at h
    change |Real.sin t| ≤ _
    rw [← exp_ofReal_mul_I_im,eq_neg_of_add_eq_zero_left h,abs_neg]
    exact (abs_im_le_norm _).trans ez

private def center (m : ℕ) (ν : ℝ) := ((m : ℝ) + ν / 2 - 1 / 4) * π

private lemma window {ν C x : ℝ} {m : ℕ} (hν : -1 < ν) (hc : 0 < C)
    (hm : 2 < (m : ℝ)) (hm' : 4*C < m) (hx : |x - center m ν| ≤ π / 6) :
    (m : ℝ) ≤ x ∧
    (|Real.cos (x - π * ν / 2 - π / 4)| ≤ C / x →
      |x - center m ν| < π / 6 ∧ |x - center m ν| ≤ (π/2*C) / m) ∧
    ¬ |Real.sin (x - π * ν / 2 - π / 4)| ≤ C / x := by
  have p := Real.pi_pos
  have mx : (m : ℝ) ≤ x := by
    have he := (abs_le.mp hx).1
    unfold center at he
    have hp := mul_le_mul_of_nonneg_left Real.two_le_pi
      (show 0 ≤ (m : ℝ) + ν/2 - 1/4 - 1/6 by linarith)
    linarith
  have mp : 0 < (m : ℝ) := by linarith
  have xp := mp.trans_le mx
  have small : C/x < 1/4 := (div_lt_iff₀ xp).mpr (by linarith)
  let d := x - center m ν
  rw [show x - π * ν / 2 - π / 4 = d - π / 2 + m * π by unfold d center; ring,
    Real.cos_add_nat_mul_pi,Real.sin_add_nat_mul_pi,Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,one_mul,abs_neg]
  refine ⟨mx,fun e => ?_,fun e => ?_⟩
  · have l := (Real.mul_abs_le_abs_sin (show |d| ≤ π/2 by change |d| ≤ _ at hx; linarith)).trans e
    have b : |d| ≤ π/2*(C/x) := by
      calc
        _ = π/2*(2/π*|d|) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left l (by positivity)
    constructor
    · exact b.trans_lt ((mul_lt_mul_of_pos_left small (by positivity : 0 < π/2)).trans
        (by linarith))
    · rw [← mul_div_assoc] at b
      exact b.trans (div_le_div_of_nonneg_left (by positivity) mp mx)
  · have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) (show π/3 ≤ π by linarith)
      (hx.trans (by linarith))
    rw [Real.cos_pi_div_three,Real.cos_abs] at h
    linarith [le_abs_self (Real.cos d)]

theorem zeroIndex : Specs.zeroIndex := by
  intro a b ha
  let K := Icc (min a (1/2 : ℝ)) (max b (1/2))
  have base : (1/2 : ℝ) ∈ K := ⟨min_le_right _ _,le_max_right _ _⟩
  have valid : ∀ ν ∈ K, -1 < ν := fun _ h =>
    (lt_min ha (by norm_num : (-1:ℝ) < 1/2)).trans_le h.1
  obtain ⟨C,R,hC,hR,F⟩ := far_bounds (min a (1/2)) (max b (1/2))
  obtain ⟨M,hM⟩ := exists_nat_gt (max R (max 2 (4*C)))
  have pos : 0 < (M:ℝ) := hR.trans ((le_max_left _ _).trans_lt hM)
  have hM' : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast pos.ne')
  refine ⟨π/2*C,by positivity,M,hM',?_⟩
  intro m hm ν hv
  have hk := hM'.trans hm
  obtain ⟨mr,h⟩ := max_lt_iff.mp (hM.trans_le (Nat.cast_le.mpr hm))
  obtain ⟨mt,mc⟩ := max_lt_iff.mp h
  have bounds : ∀ μ ∈ K, ∀ x : ℝ, |x - center m μ| ≤ π/6 →
      (besselJ μ x = 0 → |x - center m μ| < π/6 ∧ |x - center m μ| ≤ π/2*C/m) ∧
      besselY μ x ≠ 0 := by
    intro μ hu x hx
    obtain ⟨mx,j,y⟩ := window (valid μ hu) hC mt mc hx
    have hf := F μ hu x (mr.le.trans mx)
    exact ⟨fun z => j (hf.1 z), fun z => y (hf.2 z)⟩
  have v : ν ∈ K := ⟨(min_le_left _ _).trans hv.1,hv.2.trans (le_max_left _ _)⟩
  let D := fun μ => |jZero μ m - center m μ|
  have cd : ContinuousOn D K := by
    intro μ hu
    exact ((jZero_cont (valid μ hu) m hk).sub
      (show ContinuousAt (center m) μ by unfold center; fun_prop)).abs.continuousWithinAt
  -- Start at the sine zeros. Continuity would force an edge zero before escape.
  have inside : D ν < π/6 := by
    by_contra! out
    have start : D (1/2) ≤ π/6 := by
      unfold D center
      rw [half_index m hk,show (m:ℝ) + 1/2/2 - 1/4 = m by ring,sub_self,abs_zero]
      positivity
    obtain ⟨μ,hu,e⟩ := isPreconnected_Icc.intermediate_value base v cd
      (show π/6 ∈ Icc _ _ from ⟨start,out⟩)
    exact ((bounds μ hu _ e.le).1 (root (valid μ hu) hk).2).1.ne e
  have r := root (valid ν v) hk
  refine ⟨r.1,r.2,inside,((bounds ν v _ inside.le).1 r.2).2,?_⟩
  intro x xp xz hx
  have unique : ∀ s t : ℝ, 0 < s → s < t → besselJ ν s = 0 → besselJ ν t = 0 →
      |s - center m ν| ≤ π/6 → |t - center m ν| ≤ π/6 → False := by
    intro s t sp st es et ls lt
    obtain ⟨y,hy,ey⟩ := betweenJ ν s t sp st es et
    exact (bounds ν v y (abs_le.mpr ⟨by linarith [(abs_le.mp ls).1,hy.1],
      by linarith [(abs_le.mp lt).2,hy.2]⟩)).2 ey
  exact le_antisymm (le_of_not_gt fun l => unique _ _ r.1 l r.2 xz inside.le hx)
    (le_of_not_gt fun l => unique _ _ xp l xz r.2 hx inside.le)

end JointExpansions.AN14
