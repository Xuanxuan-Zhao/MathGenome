import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.RectanglePeriods
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.RectangleOrder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_JACOBI_REAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_LEGENDRE_INTEGRALS
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Real D12Complex.Ch22
open scoped Topology
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP lattice)
open Specs.D12Complex.Ch22.HalfPeriodValues (branchValue)
namespace JointExpansions.AN14
open Legendre Jacobi
open private spacing from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.RectangleOrder

private lemma inverseSlope {d m s p : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hm : m < 1) (hv : d/s < 1) (hp : p ≤ 0)
    (hc : p^2 = 4*s^2*(s^2-d^2)*(s^2-m*d^2)) :
    1 / weight m (arcsin (d/s)) * (1 / √(1-(d/s)^2) *
      ((0*s - d*(p/(2*s))) / s^2)) = d := by
  have hv0 := div_pos hd hs
  have h : (d/s)^2 < 1 := by nlinarith
  have h₁ : 0 < 1-(d/s)^2 := by linarith
  have h₂ : 0 < 1-m*(d/s)^2 := by nlinarith [sq_nonneg (d/s)]
  unfold weight Specs.JointExpansions.AN14.Legendre.weight
  rw [sin_arcsin (by linarith) hv.le]
  have e : -p = 2*s^3*√(1-(d/s)^2)*√(1-m*(d/s)^2) := by
    apply (sq_eq_sq₀ (by linarith : 0 ≤ -p) (by positivity : 0 ≤ 2*s^3*√(1-(d/s)^2)*√(1-m*(d/s)^2))).mp
    rw [neg_sq,hc,mul_pow, mul_pow,Real.sq_sqrt h₁.le,Real.sq_sqrt h₂.le]
    field_simp
    <;> ring
  rw [neg_eq_iff_eq_neg.mp e]
  have n₁ := (Real.sqrt_pos.mpr h₁).ne'
  have n₂ := (Real.sqrt_pos.mpr h₂).ne'
  generalize √(1-(d/s)^2) = r at n₁ ⊢
  generalize √(1-m*(d/s)^2) = t at n₂ ⊢
  field_simp
  <;> ring

private lemma invertAxis {a d m : ℝ} (ha : 0 < a) (hd : 0 < d) (hm : m ∈ Ioo (0 : ℝ) 1)
    (f : ℝ → ℝ) (hf : StrictAntiOn f (Ioc 0 a)) (ht : Tendsto f (𝓝[>] 0) atTop)
    (he : f a = d^2) (hc : ContinuousOn f (Ioc 0 a))
    (hder : ∀ x ∈ Ioo 0 a, ∃ p, HasDerivAt f p x ∧
      p^2 = 4*f x*(f x-d^2)*(f x-m*d^2)) :
    d*a = K m ∧ ∀ x ∈ Ioc 0 a, d / √(f x) = sn m (d*x) := by
  let v := fun x => d / √(f x)
  let g := fun x => F (arcsin (v x)) m
  have hl (x) (hx : x ∈ Ioc 0 a) : d^2 ≤ f x := he ▸ hf.antitoneOn hx ⟨ha,le_rfl⟩ hx.2
  have hp (x) (hx : x ∈ Ioc 0 a) : 0 < f x := (pow_pos hd 2).trans_le (hl x hx)
  have cf : Continuous (fun t => F t m) :=
    continuous_iff_continuousAt.mpr fun t => (derivF hm.1 hm.2 t).continuousAt
  have cv : ContinuousOn v (Ioc 0 a) :=
    continuousOn_const.div hc.sqrt fun x hx => (Real.sqrt_pos.mpr (hp x hx)).ne'
  have cg : ContinuousOn g (Ioc 0 a) :=
    cf.comp_continuousOn (continuous_arcsin.comp_continuousOn cv)
  have dg (x) (hx : x ∈ Ioo 0 a) : HasDerivAt g d x := by
    have hx' : x ∈ Ioc 0 a := ⟨hx.1,hx.2.le⟩
    have h := hp x hx'
    have hs := Real.sqrt_pos.mpr h
    have hv : v x < 1 := by
      apply (div_lt_one hs).mpr
      exact (Real.lt_sqrt hd.le).mpr (he ▸ hf hx' ⟨ha,le_rfl⟩ hx.2)
    obtain ⟨p,dp,ep⟩ := hder x hx
    have np : p ≤ 0 := by
      rw [← dp.deriv, ← derivWithin_of_mem_nhds (Ioc_mem_nhds hx.1 hx.2)]
      exact hf.antitoneOn.derivWithin_nonpos
    have dv := (hasDerivAt_const x d).div (dp.sqrt h.ne') hs.ne'
    have hv0 : 0 < v x := div_pos hd hs
    have da := (hasDerivAt_arcsin (by linarith : v x ≠ -1) hv.ne).comp x dv
    exact ((derivF hm.1 hm.2 _).comp x da).congr_deriv
      (inverseSlope hs hd hm.2 hv np (by rw [Real.sq_sqrt h.le]; exact ep))
  have lin (x) (hx : x ∈ Ioc 0 a) : g x - d*x = g a - d*a := by
    rcases hx.2.eq_or_lt with rfl|hlt
    · rfl
    obtain ⟨t,_,et⟩ := exists_hasDerivAt_eq_slope g (fun _ => d) hlt
      (cg.mono fun _ h => ⟨hx.1.trans_le h.1,h.2⟩)
      (fun t h => dg t ⟨hx.1.trans h.1,h.2⟩)
    have := (eq_div_iff (sub_pos.mpr hlt).ne').mp et
    linarith
  have tv : Tendsto v (𝓝[>] 0) (𝓝 0) := (Real.tendsto_sqrt_atTop.comp ht).const_div_atTop d
  have tg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have t := cf.continuousAt.tendsto.comp (continuous_arcsin.continuousAt.tendsto.comp tv)
    simpa [Function.comp_def, g, F] using t
  have tz : g a - d*a = 0 := by
    have tt : Tendsto (fun x => g x - d*x) (𝓝[>] 0) (𝓝 0) := by
      simpa using tg.sub ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul d)
    apply tendsto_nhds_unique _ tt
    exact tendsto_const_nhds.congr' ((nhdsGT_basis 0).eventually_iff.mpr
      ⟨a,ha,fun x hx => (lin x ⟨hx.1,hx.2.le⟩).symm⟩)
  have eq (x) (hx : x ∈ Ioc 0 a) : F (arcsin (v x)) m = d*x :=
    sub_eq_zero.mp ((lin x hx).trans tz)
  constructor
  · have e := (eq a ⟨ha,le_rfl⟩).symm
    simpa [v,he,Real.sqrt_sq hd.le,hd.ne',K] using e
  intro x hx
  have hs := Real.sqrt_pos.mpr (hp x hx)
  have hv : v x ≤ 1 := (div_le_one hs).mpr ((Real.le_sqrt hd.le (hp x hx).le).mpr (hl x hx))
  have hv0 : 0 < v x := div_pos hd hs
  unfold sn
  rw [← eq x hx,(realInversion m hm.1 hm.2).2.1, sin_arcsin (by linarith) hv]

open Complex (I ofReal)
private lemma axisCubic {u v c : ℂ} (hu : u ≠ 0) (hv : 0 < (v/u).im)
    {σ : ℝ} (hs : c^2 = (σ : ℂ))
    (er : ∀ i, ((branchValue u v i).re : ℂ) = branchValue u v i)
    (r : ∀ x : ℝ, ((weierstrassP u v (c*x)).re : ℂ) = weierstrassP u v (c*x))
    (x : ℝ) (hx : c*x ∉ lattice u v) :
    let f := fun t : ℝ => (weierstrassP u v (c*t)).re
    let e := fun i => (branchValue u v i).re
    ∃ p, HasDerivAt f p x ∧ p^2 = 4*(f x-e 0)*(f x-e 1)*(f x-e 2)*σ := by
  let L := WeierstrassSeries.periodPair hu hv
  let P := weierstrassP u v
  let G := fun z : ℂ => P (c*z)
  have H : HasDerivAt G (deriv P (c*x)*c) (x : ℂ) := by
    have h := L.analyticAt_weierstrassPExcept (c*x)
    rw [L.weierstrassPExcept_of_notMem _ hx] at h
    exact h.differentiableAt.hasDerivAt.comp _ ((hasDerivAt_id' _).const_mul c |>.congr_deriv (mul_one c))
  refine ⟨_, H.real_of_complex, ?_⟩
  have H' := H.real_of_complex.ofReal_comp
  rw [show (fun t : ℝ => ((G t).re : ℂ)) = (fun t : ℝ => G t) from funext r] at H'
  have eq : ((deriv P (c*x)*c).re : ℂ) = deriv P (c*x)*c := H'.unique H.comp_ofReal
  apply Complex.ofReal_injective
  dsimp only
  push_cast
  rw [eq, mul_pow, hs, r, er, er, er]
  unfold P
  rw [WeierstrassEquations.first_equation u v hu hv _ hx,
    HalfPeriodValues.factorization u v hu hv, Fin.prod_univ_three]
  ring

open private Legendre.ic Legendre.pos Legendre.rad from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_LEGENDRE_INTEGRALS

theorem K_strictMono : StrictMonoOn K (Ioo (0 : ℝ) 1) := by
  intro m hm n hn hmn
  have h := Real.pi_div_two_pos
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h
    (Legendre.ic hm.2).continuousOn (Legendre.ic hn.2).continuousOn
  · intro t _
    apply one_div_le_one_div_of_le (Legendre.pos hn.2 t)
    exact Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_right hmn.le (sq_nonneg _)) _)
  refine ⟨π/2,⟨h.le,le_rfl⟩,one_div_lt_one_div_of_lt (Legendre.pos hn.2 _) ?_⟩
  apply Real.sqrt_lt_sqrt (Legendre.rad hn.2 _).le
  simpa using hmn

theorem K_positive {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) : 0 < K m := by
  have h : F 0 m < F (π/2) m := monoF hm.1 hm.2 Real.pi_div_two_pos
  rwa [show F 0 m = 0 by simp [F]] at h

private lemma complementary {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) : 1-m ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr hm.2,sub_lt_self _ hm.1⟩

theorem periodRatioAnti : StrictAntiOn (fun m => K (1-m) / K m) (Ioo (0 : ℝ) 1) := by
  intro m hm n hn hmn
  apply (div_lt_div_iff₀ (K_positive hn) (K_positive hm)).mpr
  exact mul_lt_mul (K_strictMono (complementary hn) (complementary hm) (by linarith))
    (K_strictMono hm hn hmn).le (K_positive hm) (K_positive (complementary hm)).le

theorem rectanglePeriods : Specs.JointExpansions.AN14.rectanglePeriods := by
  intro a b ha hb
  let u : ℂ := 2*a
  let v : ℂ := 2*I*b
  let P := weierstrassP u v
  let E := branchValue u v
  let X := fun x : ℝ => (P x).re
  let Y := fun y : ℝ => (P (I*y)).re
  let e := fun i => (E i).re
  let d := √(e 0 - e 1)
  let m := (e 2 - e 1) / d^2
  obtain ⟨h0,_,h1,er,ho,hl,rx,ry,sx,sy,tx,ty⟩ := rectangleOrder a b ha hb
  have h : e 1 < e 0 := hl.trans ho
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr h)
  have ds : d^2 = e 0 - e 1 := Real.sq_sqrt (sub_nonneg.mpr h.le)
  have hm : m ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (sub_pos.mpr hl) (pow_pos hd 2), (div_lt_one (pow_pos hd 2)).mpr ?_⟩
    rw [ds]
    exact sub_lt_sub_right ho _
  have md : m*d^2 = e 2 - e 1 := div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')
  have hu : u ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
  have hv : 0 < (v/u).im := by
    rw [show u = ((2*a : ℝ) : ℂ) by simp [u], Complex.div_ofReal_im]
    simp [v]
    positivity
  have dx (x : ℝ) (hx : x ∈ Ioc 0 a) :
      ∃ p, HasDerivAt X p x ∧ p^2 = 4*(X x-e 0)*(X x-e 1)*(X x-e 2)*1 := by
    have hz : (1 : ℂ)*x ∉ lattice u v := by
      intro hz
      obtain ⟨j,k,eq⟩ := (LatticeGeometry.mem_lattice _ _ _).mp hz
      have he := congrArg Complex.re eq
      simp [u,v] at he
      exact spacing (m := j) ha (by rw [he]; exact hx.1) (by rw [he]; linarith [hx.2])
    have H := axisCubic hu hv (σ := 1) (c := 1) (by simp) er
      (by simpa only [one_mul] using rx) x hz
    simp only [one_mul] at H
    exact H
  have dy (y : ℝ) (hy : y ∈ Ioc 0 b) :
      ∃ p, HasDerivAt Y p y ∧ p^2 = 4*(Y y-e 0)*(Y y-e 1)*(Y y-e 2)*(-1) := by
    have hz : I*y ∉ lattice u v := by
      intro hz
      obtain ⟨j,k,eq⟩ := (LatticeGeometry.mem_lattice _ _ _).mp hz
      have he := congrArg Complex.im eq
      simp [u,v] at he
      exact spacing (m := k) hb (by rw [he]; exact hy.1) (by rw [he]; linarith [hy.2])
    exact axisCubic hu hv (σ := -1) (c := I) (by simp) er ry y hz
  have cx : ContinuousOn X (Ioc 0 a) := by
    intro x hx
    obtain ⟨_,dp,_⟩ := dx x hx
    exact dp.continuousAt.continuousWithinAt
  have cy : ContinuousOn Y (Ioc 0 b) := by
    intro y hy
    obtain ⟨_,dp,_⟩ := dy y hy
    exact dp.continuousAt.continuousWithinAt
  have ex : X a = e 0 := congrArg Complex.re h0.symm
  have ey : Y b = e 1 := congrArg Complex.re h1.symm
  have ax := invertAxis ha hd hm (fun x => X x - e 1)
    (fun _ hx _ hy hxy => sub_lt_sub_right (sx hx hy hxy) _)
    (by simp only [sub_eq_add_neg]; exact tendsto_atTop_add_const_right _ _ tx) (by rw [ex,ds]) (cx.sub continuousOn_const) (by
      intro x hx
      obtain ⟨p,dp,hp⟩ := dx x ⟨hx.1,hx.2.le⟩
      refine ⟨p,dp.sub_const _,?_⟩
      rw [hp,md,ds]
      ring)
  have ay := invertAxis hb hd (complementary hm) (fun y => e 0 - Y y)
    (fun _ hx _ hy hxy => sub_lt_sub_left (sy hx hy hxy) _)
    (by simp only [sub_eq_add_neg]; exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp ty)) (by rw [ey,ds]) (continuousOn_const.sub cy) (by
      intro y hy
      obtain ⟨p,dp,hp⟩ := dy y ⟨hy.1,hy.2.le⟩
      refine ⟨-p,dp.const_sub _,?_⟩
      rw [neg_sq,hp,sub_mul,md,ds]
      ring)
  exact ⟨hd,hm,ax.1,ay.1,ax.2,ay.2⟩

theorem rectangleNormalization : Specs.JointExpansions.AN14.rectangleNormalization := by
  refine ⟨periodRatioAnti,?_⟩
  intro m hm
  let a := K m
  let b := K (1-m)
  let E := branchValue (2*(a : ℂ)) (2*I*b)
  let d := √((E 0).re - (E 1).re)
  let n := ((E 2).re - (E 1).re) / d^2
  have ha : 0 < a := K_positive hm
  have hb : 0 < b := K_positive (complementary hm)
  obtain ⟨hd,hn,hx,hy,_⟩ := rectanglePeriods a b ha hb
  change 0 < d at hd
  change d*a = K n at hx
  change d*b = K (1-n) at hy
  have en : n = m := by
    apply periodRatioAnti.injOn hn hm
    change K (1-n) / K n = b/a
    rw [← hx,← hy,mul_div_mul_left _ _ hd.ne']
  rw [en] at hx
  exact ⟨ha,hb,en,mul_right_cancel₀ ha.ne' (hx.trans (one_mul a).symm)⟩

end JointExpansions.AN14
