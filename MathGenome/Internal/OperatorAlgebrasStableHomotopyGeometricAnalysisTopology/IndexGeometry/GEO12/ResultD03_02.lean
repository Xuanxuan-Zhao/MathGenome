import Mathlib.Analysis.Real.Pi.Bounds
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD03_01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD03_02
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Filter Topology
namespace IndexGeometry.GEO12.Neck

theorem maxPrinciple {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ 0) (hb : f b ≤ 0)
    (hd : ∀ t ∈ Ioo a b, 0 < f t → 0 < deriv (deriv f) t) :
    ∀ t ∈ Icc a b, f t ≤ 0 := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf
  intro t ht
  refine (hm ht).trans ?_
  by_contra! h
  have hi : x ∈ Ioo a b :=
    ⟨hx.1.lt_of_ne (by rintro rfl; exact h.not_ge ha),
     hx.2.lt_of_ne (by rintro rfl; exact h.not_ge hb)⟩
  have hn := Icc_mem_nhds hi.1 hi.2
  have hmax := hm.isLocalMax hn
  have hp := hd x hi h
  have hmin := isLocalMin_of_deriv_deriv_pos hp hmax.deriv_eq_zero (hf.continuousAt hn)
  have he : f =ᶠ[𝓝 x] fun _ => f x :=
    (show ∀ᶠ y in 𝓝 x, f y ≤ f x from hmax).and
      (show ∀ᶠ y in 𝓝 x, f x ≤ f y from hmin) |>.mono fun _ hy => le_antisymm hy.1 hy.2
  rw [he.deriv.deriv_eq] at hp
  simp at hp

def barrier (a b c A B t : ℝ) :=
  A * Real.exp (-c * (t-a)) + B * Real.exp (-c * (b-t))

theorem barrier_deriv (a b c A B t : ℝ) :
    HasDerivAt (barrier a b c A B) (barrier a b c (-c*A) (c*B) t) t := by
  unfold barrier
  convert ((((hasDerivAt_id' t).sub_const a).const_mul (-c)).exp.const_mul A).add
    ((((hasDerivAt_id' t).const_sub b).const_mul (-c)).exp.const_mul B) using 1
  ring

theorem comparison {a b c A B : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : f a ≤ A) (hb : f b ≤ B)
    (hf : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hdd : ∀ t ∈ Ioo a b, c^2 * f t ≤ deriv (deriv f) t) :
    ∀ t ∈ Icc a b, f t ≤ barrier a b c A B t := by
  let g := barrier a b c A B
  have dg (t) : HasDerivAt g (barrier a b c (-c*A) (c*B) t) t :=
    barrier_deriv _ _ _ _ _ _
  have ddg (t) : HasDerivAt (deriv g) (c^2 * g t) t := by
    rw [show deriv g = barrier a b c (-c*A) (c*B) from funext fun x => (dg x).deriv]
    convert barrier_deriv a b c (-c*A) (c*B) t using 1
    unfold g barrier
    ring
  intro t ht
  apply sub_nonpos.mp
  refine maxPrinciple (f := f - g) hab (hf.sub (continuous_iff_continuousAt.mpr
    (fun x => (dg x).continuousAt)).continuousOn) ?_ ?_ ?_ t ht
  · simp only [Pi.sub_apply, g, barrier, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact sub_nonpos.mpr (ha.trans (le_add_of_nonneg_right (by positivity)))
  · simp only [Pi.sub_apply, g, barrier, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact sub_nonpos.mpr (hb.trans (le_add_of_nonneg_left (by positivity)))
  intro x hx hp
  have he : deriv (f - g) =ᶠ[𝓝 x] deriv f - deriv g := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact deriv_sub (hd.differentiableAt (isOpen_Ioo.mem_nhds hy)) (dg y).differentiableAt
  have hpos := mul_pos (pow_pos hc 2) hp
  simp only [Pi.sub_apply, mul_sub] at hpos
  have hxx := hdd x hx
  have df := differentiableAt_of_deriv_ne_zero (f := deriv f) (x := x)
    (by
      have hg : 0 ≤ g x := by unfold g barrier; positivity
      exact (lt_of_lt_of_le ((mul_nonneg (sq_nonneg c) hg).trans_lt (sub_pos.mp hpos)) hxx).ne')
  rw [he.deriv_eq, deriv_sub df (ddg x).differentiableAt, (ddg x).deriv]
  linarith

theorem halfComparison {a c A B : ℝ} {f : ℝ → ℝ} (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : f a ≤ A) (hb : ∀ b ∈ Ici a, f b ≤ B)
    (hf : ContinuousOn f (Ici a)) (hd : DifferentiableOn ℝ f (Ioi a))
    (hdd : ∀ t ∈ Ioi a, c^2 * f t ≤ deriv (deriv f) t) :
    ∀ t ∈ Ici a, f t ≤ A * Real.exp (-c * (t-a)) := by
  intro t ht
  have hl : Tendsto (fun b => barrier a b c A B t) atTop (𝓝 (A * Real.exp (-c * (t-a)))) := by
    have hs : Tendsto (fun b : ℝ => b - t) atTop atTop :=
      tendsto_atTop.2 fun r => (eventually_ge_atTop (r+t)).mono fun _ h => by linarith
    have he := Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    simpa [barrier, Function.comp_def] using (he.const_mul B).const_add (A * Real.exp (-c * (t-a)))
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop t] with b htb
  have hab := le_trans (show a ≤ t from ht) htb
  exact comparison hab hc hA hB ha (hb b hab) (hf.mono Icc_subset_Ici_self)
    (hd.mono Ioo_subset_Ioi_self) (fun x hx => hdd x hx.1) t ⟨ht,htb⟩
open MeasureTheory
open scoped ENNReal

theorem barrier_integral {a b c A B : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫⁻ t in Icc a b, ENNReal.ofReal (barrier a b c A B t)) ≤ ENNReal.ofReal ((A+B)/c) := by
  have hs : Continuous (barrier a b c A B) := by unfold barrier; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hs.integrableOn_Icc
    (Eventually.of_forall fun t => by change 0 ≤ barrier a b c A B t; unfold barrier; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hd (x) : HasDerivAt (barrier a b c (-A/c) (B/c)) (barrier a b c A B x) x := by
    simpa [show -c * (-A/c) = A by field_simp, show c * (B/c) = B by field_simp] using
      barrier_deriv a b c (-A/c) (B/c) x
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hs.intervalIntegrable a b)]
  simp only [barrier, sub_self, mul_zero, Real.exp_zero, mul_one, neg_div, neg_mul, add_div]
  linarith [show 0 ≤ A/c * Real.exp (-(c * (b-a))) by positivity,
    show 0 ≤ B/c * Real.exp (-(c * (b-a))) by positivity]

theorem finiteIntegral {a b c A B : ℝ} {F : ℝ → ℝ≥0∞} (hab : a ≤ b) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ t ∈ Ioo a b, F t ≤ ENNReal.ofReal (barrier a b c A B t)) :
    (∫⁻ t in Icc a b, F t) ≤ ENNReal.ofReal ((A+B)/c) := by
  refine le_trans ?_ (barrier_integral hab hc hA hB)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact setLIntegral_mono' measurableSet_Ioo hF

theorem halfIntegral {a c A : ℝ} {F : ℝ → ℝ≥0∞} (hc : 0 < c) (hA : 0 ≤ A)
    (hF : ∀ t ∈ Ioi a, F t ≤ ENNReal.ofReal (A * Real.exp (-c * (t-a)))) :
    (∫⁻ t in Ici a, F t) ≤ ENNReal.ofReal (A/c) := by
  let s (n : ℕ) := Icc a (a+n)
  have hm : Monotone s := fun i j hij => Icc_subset_Icc_right (by gcongr)
  have he : Ici a = ⋃ n, s n := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨n,hn⟩ := exists_nat_gt (x-a)
      exact mem_iUnion.mpr ⟨n,hx,by linarith⟩
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact hn.1
  rw [he, setLIntegral_iUnion_of_directed F hm.directed_le]
  refine iSup_le fun n => ?_
  have hh : ∀ t ∈ Ioo a (a+n), F t ≤ ENNReal.ofReal (barrier a (a+n) c A 0 t) :=
    fun t ht => by simpa [barrier] using hF t ht.1
  simpa [s] using finiteIntegral (by simp) hc hA le_rfl hh

open scoped _root_.Manifold ContDiff
open HarmonicDisk Geometry TensorCalculus Transport.Native Extrinsic
variable {N : Manifold} {h : RiemannianMetric N} {u : Plane → N}
  {I : Set ℝ} {η t : ℝ}

lemma pt_zero (t θ : ℝ) : pt t θ 0 = t := rfl

lemma pt_deriv (t θ : ℝ) : HasDerivAt (pt t) (EuclideanSpace.single 1 1) θ := by
  have he : pt t = fun s : ℝ => pt t 0 + s • (EuclideanSpace.single 1 1 : Plane) := by
    funext s
    ext i
    fin_cases i <;> simp [pt]
  rw [he]
  simpa using (((hasDerivAt_id' θ).smul_const
    (EuclideanSpace.single 1 1 : Plane)).const_add (pt t 0))

lemma Harmonic.atPoint (hu : Harmonic h u I η) {x : Plane} (hx : x 0 ∈ interior I) :
    ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u x := by
  have hn := (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.continuousAt
    (x := x) |>.preimage_mem_nhds (isOpen_interior.mem_nhds hx)
  exact (hu.smooth x (show x 0 ∈ I from interior_subset hx)).contMDiffAt
    (mem_of_superset hn fun y hy => show y 0 ∈ I from interior_subset (show y 0 ∈ interior I from hy))

theorem Harmonic.theta_eq (hu : Harmonic h u I η) (ht : t ∈ interior I) :
    theta h u t = ∫ s in Icc 0 period, square h u 1 (pt t s) := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  have hp := pt_deriv t s
  have he := mfderiv_comp s ((hu.atPoint (x := pt t s) ht).mdifferentiableAt (by simp))
    hp.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hp.hasFDerivAt.fderiv] at he
  have hv : mfderiv 𝓘(ℝ, ℝ) N.model (u ∘ pt t) s (1 : ℝ) = partialMap u 1 (pt t s) := by
    rw [he]
    change mfderiv 𝓘(ℝ, Plane) N.model u (pt t s) ((1 : ℝ) • (EuclideanSpace.single 1 1 : Plane)) = _
    rw [one_smul]; rfl
  exact congrArg (fun v => h.g (u (pt t s)) v v) hv

lemma Harmonic.columnContinuous (hu : Harmonic h u I η) (ht : t ∈ interior I) (i : Fin 2) :
    Continuous (fun s => square h u i (pt t s)) := by
  rw [continuous_iff_continuousAt]
  intro s
  have hp : Continuous (pt t) := continuous_iff_continuousAt.mpr fun y => (pt_deriv t y).continuousAt
  let a := u (pt t s)
  have hs := hu.atPoint (x := pt t s) ht
  have ha : u (pt t s) ∈ (extChartAt N.model a).source := mem_extChartAt_source _
  have hc : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) a :=
    contMDiffAt_extChartAt' (by simpa using ha)
  let z := fun y => fderiv ℝ (extChartAt N.model a ∘ u) (pt t y) (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hz : ContinuousAt z s :=
    (((hc.comp (pt t s) hs).contDiffAt.fderiv_right (m := 1) (by simp)).continuousAt.clm_apply
      continuousAt_const).comp hp.continuousAt
  let v := fun y => liftCoord a (u (pt t y)) (z y)
  have he : (fun y => square h u i (pt t y)) =ᶠ[𝓝 s]
      fun y => h.g (u (pt t y)) (v y) (v y) := by
    filter_upwards [(hs.continuousAt.comp (hp.continuousAt (x := s))).preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds ha)] with y hy
    have hv : v y = partialMap u i (pt t y) :=
      (isInvertible_mfderiv_extChartAt (show u (pt t y) ∈ (extChartAt N.model a).source from hy)).inverse_apply_eq.mpr
        (chartColumn a (hu.atPoint (x := pt t y) ht) hy i).symm
    rw [hv]; rfl
  apply ContinuousAt.congr _ he.symm
  simp only [v, expand, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  have hz' (j) : ContinuousAt (fun y => z y j) s :=
    (ContinuousLinearMap.proj j : Model N →L[ℝ] ℝ).continuous.continuousAt.comp hz
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetSum
  intro k _
  apply (hz' _).tendsto.mul
  apply (hz' _).tendsto.mul
  exact (((h.smooth _ (isOpen_extChartAt_source a) _ _
    (extend_smooth a (basis a k)) (extend_smooth a (basis a j))).continuousOn.continuousAt
      ((isOpen_extChartAt_source a).mem_nhds ha)).comp hs.continuousAt).comp (hp.continuousAt (x := s))

theorem Harmonic.sliceEnergy (hu : Harmonic h u I η) (ht : t ∈ interior I) :
    (∫⁻ s in Icc 0 period, ENNReal.ofReal (density h u (pt t s))) =
      ENNReal.ofReal (theta h u t) := by
  let f := fun i s => square h u i (pt t s)
  have hi (i) : IntegrableOn (f i) (Icc 0 period) := (hu.columnContinuous ht i).integrableOn_Icc
  have hf := hu.flux t ht
  rw [integral_sub (hi 0) (hi 1)] at hf
  have he : (fun s => density h u (pt t s)) = fun s => (f 0 s + f 1 s) / 2 := by
    funext s
    simp [density, Fin.sum_univ_two, f, square]
  have hd : IntegrableOn (fun s => density h u (pt t s)) (Icc 0 period) := by
    rw [he]
    exact ((hi 0).integrable.add (hi 1)).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun _ => density_nonneg _ _ _),
    hu.theta_eq ht]
  congr 1
  rw [he, integral_div, integral_add (hi 0) (hi 1)]
  change ((∫ s in Icc 0 period, f 0 s) + (∫ s in Icc 0 period, f 1 s)) / 2 =
    ∫ s in Icc 0 period, f 1 s
  rw [sub_eq_zero.mp hf]
  ring

lemma theta_nonneg (h : RiemannianMetric N) (u : Plane → N) (t : ℝ) : 0 ≤ theta h u t := by
  apply integral_nonneg
  intro s
  have hn (x : N) (v : Tangent N x) : 0 ≤ h.g x v v := by
    by_cases he : v = 0
    · simp [he]
    exact (h.positive x v he).le
  exact hn _ _

theorem Harmonic.energy_finite {a b c K : ℝ} (hu : Harmonic h u (Icc a b) η)
    (hab : a ≤ b) (hc : 0 < c) (hK : 0 ≤ K)
    (hd : ∀ x ∈ Icc a b, theta h u x ≤ K * barrier a b c (theta h u a) (theta h u b) x) :
    energy h u (Icc a b) ≤ ENNReal.ofReal (K/c * (theta h u a + theta h u b)) := by
  rw [show K/c * (theta h u a + theta h u b) = (K*theta h u a + K*theta h u b)/c by ring]
  apply finiteIntegral hab hc (mul_nonneg hK (theta_nonneg _ _ _)) (mul_nonneg hK (theta_nonneg _ _ _))
  intro x hx
  rw [hu.sliceEnergy (show x ∈ interior (Icc a b) by rwa [interior_Icc])]
  apply ENNReal.ofReal_le_ofReal
  exact (hd x (Ioo_subset_Icc_self hx)).trans (by unfold barrier; exact le_of_eq (by ring))

theorem Harmonic.energy_half {a c K : ℝ} (hu : Harmonic h u (Ici a) η)
    (hc : 0 < c) (hK : 0 ≤ K)
    (hd : ∀ x ∈ Ici a, theta h u x ≤ K * (theta h u a * Real.exp (-c * (x-a)))) :
    energy h u (Ici a) ≤ ENNReal.ofReal (K/c * theta h u a) := by
  rw [show K/c * theta h u a = (K*theta h u a)/c by ring]
  apply halfIntegral hc (mul_nonneg hK (theta_nonneg _ _ _))
  intro x hx
  rw [hu.sliceEnergy (show x ∈ interior (Ici a) by rwa [interior_Ici])]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  exact hd x (Ioi_subset_Ici_self hx)

theorem Harmonic.theta_bounded (hu : Harmonic h u I η) (ht : t ∈ interior I) :
    theta h u t ≤ period * η^2 := by
  rw [hu.theta_eq ht]
  have hp : 0 ≤ period := by unfold period; positivity
  have hc : (∫ _s in Icc (0 : ℝ) period, η^2) = period * η^2 := by
    simp [Real.volume_real_Icc_of_le hp]
  rw [← hc]
  apply integral_mono (hu.columnContinuous ht 1).integrableOn_Icc continuous_const.integrableOn_Icc
  intro s
  let x := pt t s
  have hd := hu.small x (show x 0 ∈ interior I from ht)
  have he := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (density_nonneg h u x))
  have hb := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
  rw [he] at hb
  have h0 : 0 ≤ square h u 0 x := by
    unfold square
    by_cases hz : partialMap u 0 x = 0
    · simp [hz]
    exact (h.positive _ _ hz).le
  change square h u 1 x ≤ η^2
  simp only [density, Fin.sum_univ_two] at hb
  unfold square at *
  linarith

/-- A non-sharp circle Poincaré inequality on one coordinate of an ambient lift. -/
theorem circlePoincare {p : ℝ} (hp : 0 < p) {f g k : ℝ → ℝ}
    (hper : f 0 = f p) (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (k x) x) (hk : Continuous k) :
    (∫ x in Icc 0 p, g x ^ 2) ≤ p^2 * ∫ x in Icc 0 p, k x ^ 2 := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  obtain ⟨z,hz,hzero⟩ := exists_hasDerivAt_eq_zero hp cf.continuousOn hper (fun x _ => hf x)
  let L := ∫ x in Icc 0 p, |k x|
  have bound (x : ℝ) (hx : x ∈ Icc 0 p) : |g x| ≤ L := by
    have hs : Ioc (min z x) (max z x) ⊆ Icc 0 p :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc (le_min hz.1.le hx.1) (max_le hz.2.le hx.2))
    have hi := intervalIntegral.norm_integral_le_integral_norm_uIoc
      (μ := volume) (f := k) (a := z) (b := x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hg y)
      (hk.intervalIntegrable _ _), hzero, sub_zero] at hi
    simp only [Real.norm_eq_abs] at hi
    exact hi.trans (setIntegral_mono_set hk.abs.integrableOn_Icc
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => hs h))
  have aux (r : ℝ) : (∫ _x in Icc (0 : ℝ) p, r) = p*r := by
    simp [Real.volume_real_Icc_of_le hp.le]
  have hl : L^2 ≤ p * ∫ x in Icc 0 p, k x ^ 2 := by
    have hi : IntegrableOn (fun x => 2*L*|k x|) (Icc 0 p) :=
      hk.abs.integrableOn_Icc.integrable.const_mul _
    have hj : IntegrableOn (fun x => p * k x ^ 2) (Icc 0 p) :=
      (hk.pow 2).integrableOn_Icc.integrable.const_mul _
    have hq : (∫ x in Icc 0 p, 2*L*|k x|) ≤ ∫ x in Icc 0 p, p * k x ^ 2 + L^2/p := by
      apply integral_mono hi (hj.integrable.add continuous_const.integrableOn_Icc)
      intro x
      change 2*L*|k x| ≤ p * k x ^ 2 + L^2/p
      rw [add_comm (p * k x ^ 2), ← sub_le_iff_le_add, le_div_iff₀ hp]
      nlinarith [sq_nonneg (p * |k x| - L), congrArg (p^2 * ·) (sq_abs (k x))]
    rw [integral_add hj continuous_const.integrableOn_Icc, integral_const_mul, integral_const_mul,
      aux, mul_div_cancel₀ _ hp.ne'] at hq
    unfold L at *
    linarith
  have hh : (∫ x in Icc 0 p, g x ^ 2) ≤ ∫ _x in Icc (0 : ℝ) p, L^2 := by
    apply setIntegral_mono_on (cg.pow 2).integrableOn_Icc continuous_const.integrableOn_Icc
      measurableSet_Icc
    intro x hx
    simpa using pow_le_pow_left₀ (abs_nonneg _) (bound x hx) 2
  rw [aux] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hl hp.le).trans_eq (by ring))

/-- Slice estimate for a coordinate of v = e ∘ u. Here g = v_θ, k = v_θθ,
q = v_tt, r = v_ttθ, w = v_tθ. The error requires only Δv, not its derivative. -/
theorem sliceCoercivity {p : ℝ} (hp : 0 < p) {f g k q r w : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (k x) x)
    (hq : ∀ x, HasDerivAt q (r x) x)
    (hk : Continuous k) (hr : Continuous r) (hw : Continuous w)
    (pf : f 0 = f p) (pg : g 0 = g p) (pq : q 0 = q p) :
    (∫ x in Icc 0 p, g x ^ 2) ≤ p^2 *
      ((∫ x in Icc 0 p, 2 * (w x ^ 2 + g x * r x)) +
       ∫ x in Icc 0 p, (k x + q x)^2) := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun x => (hq x).continuousAt
  let d := fun x => k x * q x + g x * r x
  have cd : Continuous d := (hk.mul cq).add (cg.mul hr)
  have hd : (∫ x in Icc 0 p, d x) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hg x).mul (hq x))
        (cd.intervalIntegrable _ _), Pi.mul_apply, Pi.mul_apply, pg, pq, sub_self]
  refine (circlePoincare hp pf hf hg hk).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have cs : Continuous (fun x => 2 * (w x ^ 2 + g x * r x)) := by fun_prop
  have ce : Continuous (fun x => (k x + q x)^2) := by fun_prop
  have hl : (∫ x in Icc 0 p, k x ^ 2 + 2 * d x) ≤
      ∫ x in Icc 0 p, 2 * (w x ^ 2 + g x * r x) + (k x + q x)^2 := by
    apply integral_mono ((hk.pow 2).add (continuous_const.mul cd)).integrableOn_Icc
      (cs.add ce).integrableOn_Icc
    intro x
    change k x ^ 2 + 2 * d x ≤ 2 * (w x ^ 2 + g x * r x) + (k x + q x)^2
    unfold d
    nlinarith [sq_nonneg (w x), sq_nonneg (q x)]
  have ck : Continuous (fun x => k x ^ 2) := by fun_prop
  have cm : Continuous (fun x => 2 * d x) := by fun_prop
  rw [integral_add ck.integrableOn_Icc cm.integrableOn_Icc,
    integral_const_mul, hd, mul_zero, add_zero, integral_add cs.integrableOn_Icc ce.integrableOn_Icc] at hl
  exact hl

def slice (F : ℝ × ℝ → ℝ) (x : ℝ) := ∫ y in Icc 0 period, F (x,y)

theorem sliceDeriv {F G : ℝ × ℝ → ℝ} (ht : I ∈ 𝓝 t)
    (hf : ContinuousOn F (I ×ˢ univ)) (hg : ContinuousOn G (I ×ˢ univ))
    (hd : ∀ x ∈ I, ∀ y, HasDerivAt (fun z => F (z,y)) (G (x,y)) x) :
    HasDerivAt (slice F) (slice G t) t := by
  obtain ⟨a,b,_,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds ht
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := G) (hg.mono (Set.prod_mono hs (subset_univ (Icc 0 period))))
  have hc {H : ℝ × ℝ → ℝ} (hh : ContinuousOn H (I ×ˢ univ)) {x} (hx : x ∈ I) :
      Continuous (fun y => H (x,y)) :=
    hh.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hx,mem_univ y⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc 0 period)) (F := fun x y => F (x,y))
    (F' := fun x y => G (x,y)) (bound := fun _ => C) hn ?_
    (hc hf (mem_of_mem_nhds ht)).integrableOn_Icc
    (hc hg (mem_of_mem_nhds ht)).aestronglyMeasurable ?_
    continuous_const.integrableOn_Icc ?_).2
  · filter_upwards [ht] with x hx
    exact (hc hf hx).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact fun x hx => hC (x,y) ⟨hx,hy⟩
  · exact Eventually.of_forall fun y x hx => hd x (hs hx) y

theorem sliceSecond {g w r : ℝ × ℝ → ℝ} (ho : IsOpen I) (ht : t ∈ I)
    (cg : ContinuousOn g (I ×ˢ univ)) (cw : ContinuousOn w (I ×ˢ univ))
    (cr : ContinuousOn r (I ×ˢ univ))
    (dg : ∀ x ∈ I, ∀ y, HasDerivAt (fun z => g (z,y)) (w (x,y)) x)
    (dw : ∀ x ∈ I, ∀ y, HasDerivAt (fun z => w (z,y)) (r (x,y)) x) :
    DifferentiableAt ℝ (slice (fun z => g z ^ 2)) t ∧
    HasDerivAt (deriv (slice (fun z => g z ^ 2)))
      (slice (fun z => 2 * (w z ^ 2 + g z * r z)) t) t := by
  have c₁ : ContinuousOn (fun z => 2 * g z * w z) (I ×ˢ univ) := by fun_prop
  constructor
  · refine (sliceDeriv (ho.mem_nhds ht) (by fun_prop) c₁ ?_).differentiableAt
    intro a ha b
    simpa using! (dg a ha b).pow 2
  have h₁ : deriv (slice (fun z => g z ^ 2)) =ᶠ[𝓝 t] slice (fun z => 2 * g z * w z) := by
    filter_upwards [ho.mem_nhds ht] with x hx
    apply HasDerivAt.deriv
    refine sliceDeriv (ho.mem_nhds hx) (by fun_prop) c₁ ?_
    intro a ha b
    simpa using! (dg a ha b).pow 2
  apply HasDerivAt.congr_of_eventuallyEq _ h₁
  refine sliceDeriv (ho.mem_nhds ht) c₁ (by fun_prop) ?_
  intro a ha b
  convert ((dg a ha b).const_mul 2).mul (dw a ha b) using 1
  ring

theorem coordinateEstimate {f g k q w r : ℝ × ℝ → ℝ} (ho : IsOpen I) (ht : t ∈ I)
    (cg : ContinuousOn g (I ×ˢ univ)) (cw : ContinuousOn w (I ×ˢ univ))
    (cr : ContinuousOn r (I ×ˢ univ))
    (dg : ∀ x ∈ I, ∀ y, HasDerivAt (fun z => g (z,y)) (w (x,y)) x)
    (dw : ∀ x ∈ I, ∀ y, HasDerivAt (fun z => w (z,y)) (r (x,y)) x)
    (hf : ∀ y, HasDerivAt (fun z => f (t,z)) (g (t,y)) y)
    (hg : ∀ y, HasDerivAt (fun z => g (t,z)) (k (t,y)) y)
    (hq : ∀ y, HasDerivAt (fun z => q (t,z)) (r (t,y)) y)
    (hk : Continuous (fun z => k (t,z)))
    (pf : f (t,0) = f (t,period)) (pg : g (t,0) = g (t,period))
    (pq : q (t,0) = q (t,period)) :
    slice (fun z => g z ^ 2) t ≤ period^2 *
      (deriv (deriv (slice (fun z => g z ^ 2))) t + slice (fun z => (k z + q z)^2) t) := by
  rw [(sliceSecond ho ht cg cw cr dg dw).2.deriv]
  exact sliceCoercivity (by unfold period; positivity : 0 < period) hf hg hq hk
    (cr.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht,trivial⟩)
    (cw.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht,trivial⟩)
    pf pg pq

open private dirComm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD03_01

abbrev axisVec := EuclideanSpace.basisFun (Fin 2) ℝ
def coord (v : Plane → ℝ) (z : ℝ × ℝ) := v (pt z.1 z.2)
def T (v : Plane → ℝ) := dir v (axisVec 0)
def Y (v : Plane → ℝ) := dir v (axisVec 1)

lemma pt_time (t θ : ℝ) : HasDerivAt (fun x => pt x θ) (axisVec 0) t := by
  have he : (fun x => pt x θ) = fun s : ℝ => pt 0 θ + s • (EuclideanSpace.single 0 1 : Plane) := by
    funext s
    ext i
    fin_cases i <;> simp [pt]
  rw [he]
  simpa [axisVec] using (((hasDerivAt_id' t).smul_const
    (EuclideanSpace.single 0 1 : Plane)).const_add (pt 0 θ))

def Regular (J : Set ℝ) (v : Plane → ℝ) :=
  ∀ x ∈ J, ∀ y, ContDiffAt ℝ ∞ v (pt x y)

variable {v : Plane → ℝ}

lemma Regular.time (hv : Regular I v) : Regular I (T v) :=
  fun x hx y => ((hv x hx y).fderiv_right (by simp)).clm_apply contDiffAt_const
lemma Regular.angle (hv : Regular I v) : Regular I (Y v) :=
  fun x hx y => ((hv x hx y).fderiv_right (by simp)).clm_apply contDiffAt_const

lemma Regular.dt (hv : Regular I v) (ht : t ∈ I) (y : ℝ) :
    HasDerivAt (fun x => v (pt x y)) (T v (pt t y)) t :=
  ((hv t ht y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (pt_time t y)

lemma Regular.dy (hv : Regular I v) (ht : t ∈ I) (y : ℝ) :
    HasDerivAt (fun x => v (pt t x)) (Y v (pt t y)) y := by
  have hp : HasDerivAt (pt t) (axisVec 1) y := by simpa [axisVec] using pt_deriv t y
  exact ((hv t ht y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y hp

lemma Regular.cont (hv : Regular I v) : ContinuousOn (coord v) (I ×ˢ univ) := by
  have hp : Continuous (fun z : ℝ × ℝ => pt z.1 z.2) := by
    have he : (fun z : ℝ × ℝ => pt z.1 z.2) = fun z => pt z.1 0 + pt 0 z.2 := by
      funext z; ext i; fin_cases i <;> simp [pt]
    rw [he]
    exact ((continuous_iff_continuousAt.mpr fun x => (pt_time x 0).continuousAt).comp continuous_fst).add
      ((continuous_iff_continuousAt.mpr fun y => (pt_deriv 0 y).continuousAt).comp continuous_snd)
  intro z hz
  exact ((hv z.1 hz.1 z.2).continuousAt.tendsto.comp (hp.tendsto z)).mono_left nhdsWithin_le_nhds

lemma Regular.ends (ho : IsOpen I) (hv : Regular I v)
    (hp : ∀ x ∈ I, v (pt x 0) = v (pt x period)) (ht : t ∈ I) :
    T v (pt t 0) = T v (pt t period) := by
  have he : (fun x => v (pt x 0)) =ᶠ[𝓝 t] fun x => v (pt x period) :=
    by filter_upwards [ho.mem_nhds ht] with x hx using hp x hx
  rw [← (hv.dt ht 0).deriv, ← (hv.dt ht period).deriv, he.deriv_eq]

def angular (v : Plane → ℝ) := slice (fun z => coord (Y v) z ^ 2)
def lapError (v : Plane → ℝ) := slice (fun z => coord (flatLap v) z ^ 2)

theorem Regular.estimate (ho : IsOpen I) (hv : Regular I v)
    (hp : ∀ x ∈ I, Function.Periodic (fun y => v (pt x y)) period) (ht : t ∈ I) :
    angular v t ≤ period^2 * (deriv (deriv (angular v)) t + lapError v t) := by
  have he (x) (hx : x ∈ I) : v (pt x 0) = v (pt x period) := by
    simpa using (hp x hx 0).symm
  have hy : Y v (pt t 0) = Y v (pt t period) := by
    have hd := (hv.dy ht (0 + period)).comp (0 : ℝ)
      (show HasDerivAt (fun x => x + period) 1 0 by simpa using (hasDerivAt_id' (0 : ℝ)).add_const period)
    have hh : HasDerivAt (fun y => v (pt t y)) (Y v (pt t period)) 0 := by
      have hfun : (fun y => v (pt t (y + period))) = fun y => v (pt t y) := funext (hp t ht)
      simpa [Function.comp_def, hfun] using hd
    exact (hv.dy ht 0).unique hh
  have hm (y) : T (T (Y v)) (pt t y) = Y (T (T v)) (pt t y) := by
    have heq : T (Y v) =ᶠ[𝓝 (pt t y)] Y (T v) := by
      have hn := (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.continuousAt (x := pt t y)
      filter_upwards [hn.preimage_mem_nhds (ho.mem_nhds (show pt t y 0 ∈ I from ht))] with z hz
      have hs : ContDiffAt ℝ ∞ v z := by
        have hzz : pt (z 0) (z 1) = z := by ext i; fin_cases i <;> rfl
        exact hzz ▸ (hv (z 0) hz (z 1))
      exact dirComm hs _ _
    unfold T at *
    rw [dir, heq.fderiv_eq]
    exact dirComm (hv.time t ht y) _ _
  have hl : lapError v t = slice (fun z => (coord (Y (Y v)) z + coord (T (T v)) z)^2) t := by
    simp [lapError, coord, flatLap, Fin.sum_univ_two, Y, T, axisVec, add_comm]
  rw [hl]
  refine coordinateEstimate (f := coord v) (g := coord (Y v)) (k := coord (Y (Y v)))
    (q := coord (T (T v))) (w := coord (T (Y v))) (r := coord (T (T (Y v))))
    ho ht hv.angle.cont hv.angle.time.cont hv.angle.time.time.cont
    (fun _ hx => hv.angle.dt hx) (fun _ hx => hv.angle.time.dt hx)
    (hv.dy ht) (hv.angle.dy ht) ?_ ?_ (he t ht) hy (hv.time.ends ho (fun _ hx => hv.ends ho he hx) ht)
  · intro y
    unfold coord
    rw [hm]
    exact hv.time.time.dy ht y
  · exact continuous_iff_continuousAt.mpr fun y =>
      ((hv.angle.angle t ht y).continuousAt.comp (pt_deriv t y).continuousAt)

open Metric

lemma slabOpen (I : Set ℝ) : IsOpen (slab (interior I)) :=
  isOpen_interior.preimage (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous

lemma Harmonic.disk (hu : Harmonic h u I η) {x : Plane} {r : ℝ} (hr : 0 < r)
    (hs : closedBall x r ⊆ slab (interior I)) :
    Small h u x r ((∫ y in ball x r, density h u y) + 1) := by
  have hi : slab (interior I) ⊆ slab I := fun y hy =>
    show y 0 ∈ I from interior_subset (show y 0 ∈ interior I from hy)
  have hc := (densitySmooth h (slabOpen I) (hu.smooth.mono hi)).continuousOn
  exact ⟨hr, hu.smooth.mono (ball_subset_closedBall.trans (hs.trans hi)),
    fun y hy => hu.equation y (hs (ball_subset_closedBall hy)),
    ((hc.mono hs).integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall, by linarith⟩

variable {n : ℕ}
theorem Harmonic.laplace (hu : Harmonic h u I η) (e : Imm N n) (i : Fin n)
    {x : Plane} (hx : x ∈ slab (interior I)) :
    flatLap (e.coord i ∘ u) x =
      ∑ a, hessian h e.val (u x) (partialMap u a x) (partialMap u a x) i := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((slabOpen I).mem_nhds hx)
  have hc := ((e.smooth _).comp x (hu.atPoint (x := x) hx)).contDiffAt
  change flatLap (fun y => (e.val ∘ u) y i) x = _
  rw [Imm.projectLap hc i, embeddedEquation h _ e.smooth (hu.disk hr hs) x (mem_ball_self hr)]
  exact map_sum (EuclideanSpace.proj i : Ambient n →L[ℝ] ℝ)
    (fun a => hessian h e.val (u x) (partialMap u a x) (partialMap u a x)) Finset.univ

lemma hessianBound [CompactSpace N] (h : RiemannianMetric N) (e : Imm N n) (i : Fin n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : N) (v : Tangent N x),
      |hessian h e.val x v v i| ≤ K * h.g x v v := by
  obtain ⟨D,hD,hd⟩ := Extrinsic.comparison N h n e.val e.smooth e.inj
  have hc (j k : Fin n) := isCompact_univ.exists_bound_of_continuousOn
    (e.smoothQ h i j k).continuous.continuousOn
  choose C hC using hc
  refine ⟨∑ j, ∑ k, D^2 * |C j k|, by positivity, ?_⟩
  intro x v
  have hn : 0 ≤ h.g x v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (h.positive _ _ hv).le
  have hb (j : Fin n) : |e.form j x v| ≤ D * Real.sqrt (h.g x v v) := by
    rw [e.form_eq, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ j).trans (hd x v).1
  rw [e.hessianSum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul]
  have hq : |e.Q h i j k x| ≤ |C j k| := by
    rw [← Real.norm_eq_abs]
    exact (hC j k x (mem_univ x)).trans (le_abs_self _)
  calc
    _ ≤ D * Real.sqrt (h.g x v v) * (D * Real.sqrt (h.g x v v) * |C j k|) := by
      gcongr <;> apply hb
    _ = D^2 * |C j k| * h.g x v v := by
      linear_combination D^2 * |C j k| * Real.sq_sqrt hn

lemma Harmonic.regular (hu : Harmonic h u I η) (e : Imm N n) (i : Fin n) :
    Regular (interior I) (e.coord i ∘ u) :=
  fun x hx y => ((e.smoothCoord i _).comp _ (hu.atPoint (x := pt x y) hx)).contDiffAt

theorem Harmonic.lapError_le (hu : Harmonic h u I η) (e : Imm N n) (i : Fin n)
    {K : ℝ} (hb : ∀ (x : N) (v : Tangent N x),
      |hessian h e.val x v v i| ≤ K * h.g x v v) (ht : t ∈ interior I) :
    lapError (e.coord i ∘ u) t ≤ 2 * K^2 * η^2 * theta h u t := by
  let f := fun j s => square h u j (pt t s)
  have hi (j) : IntegrableOn (f j) (Icc 0 period) := (hu.columnContinuous ht j).integrableOn_Icc
  have hf := hu.flux t ht
  rw [integral_sub (hi 0) (hi 1)] at hf
  let v := e.coord i ∘ u
  have hv := hu.regular e i
  have hc : Continuous (fun s => flatLap v (pt t s) ^ 2) := by
    have ha (w : Plane → ℝ) (hw : Regular (interior I) w) :
        Continuous (fun s => w (pt t s)) :=
      continuous_iff_continuousAt.mpr fun s => (hw.dy ht s).continuousAt
    have he : flatLap v = fun z => T (T v) z + Y (Y v) z := by
      funext z; simp [flatLap, T, Y, axisVec, Fin.sum_univ_two]
    rw [he]
    exact ((ha _ hv.time.time).add (ha _ hv.angle.angle)).pow 2
  have he : 2 * K^2 * η^2 * theta h u t =
      ∫ s in Icc 0 period, K^2 * η^2 * (f 0 s + f 1 s) := by
    rw [hu.theta_eq ht, integral_const_mul, integral_add (hi 0) (hi 1), sub_eq_zero.mp hf]
    change 2*K^2*η^2*(∫ s in Icc 0 period, f 1 s) = _
    ring
  rw [he]
  apply integral_mono hc.integrableOn_Icc (((hi 0).integrable.add (hi 1)).const_mul _)
  intro s
  let x := pt t s
  have hx : x ∈ slab (interior I) := ht
  have h1 : |flatLap v x| ≤ K * (f 0 s + f 1 s) := by
    unfold v
    rw [hu.laplace e i hx, Fin.sum_univ_two, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hu.small x hx) 2
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (density_nonneg h u x))] at h2
  have heq : f 0 s + f 1 s = 2 * density h u x := by
    simp only [density, Fin.sum_univ_two, f, square, x]; ring
  have hn : 0 ≤ f 0 s + f 1 s := heq.symm ▸ (mul_nonneg (by norm_num) (density_nonneg h u x))
  change flatLap v x ^ 2 ≤ K^2 * η^2 * (f 0 s + f 1 s)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
  rw [mul_pow, mul_assoc, pow_two (f 0 s + f 1 s)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (heq.le.trans h2) hn) (sq_nonneg _)

def total (e : Imm N n) (u : Plane → N) (t : ℝ) :=
  ∑ i, angular (e.coord i ∘ u) t

theorem Regular.twice (ho : IsOpen I) (hv : Regular I v) (ht : t ∈ I) :
    DifferentiableAt ℝ (angular v) t ∧ DifferentiableAt ℝ (deriv (angular v)) t := by
  have hh := sliceSecond ho ht hv.angle.cont hv.angle.time.cont hv.angle.time.time.cont
    (fun _ hx => hv.angle.dt hx) (fun _ hx => hv.angle.time.dt hx)
  exact ⟨hh.1, hh.2.differentiableAt⟩

theorem Harmonic.totalDiff (hu : Harmonic h u I η) (e : Imm N n) (ht : t ∈ interior I) :
    DifferentiableAt ℝ (total e u) t :=
  (HasDerivAt.fun_sum fun i _ =>
    ((hu.regular e i).twice isOpen_interior ht).1.hasDerivAt).differentiableAt

theorem Harmonic.totalEstimate (hu : Harmonic h u I η) (e : Imm N n)
    (ht : t ∈ interior I) :
    total e u t ≤ period^2 * (deriv (deriv (total e u)) t +
      ∑ i, lapError (e.coord i ∘ u) t) := by
  have he : deriv (total e u) =ᶠ[𝓝 t] fun x => ∑ i, deriv (angular (e.coord i ∘ u)) x := by
    filter_upwards [isOpen_interior.mem_nhds ht] with x hx
    exact deriv_fun_sum fun i _ => ((hu.regular e i).twice isOpen_interior hx).1
  rw [he.deriv_eq, deriv_fun_sum (fun i _ => ((hu.regular e i).twice isOpen_interior ht).2),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (hu.regular e i).estimate isOpen_interior ?_ ht
  intro x hx y
  exact congrArg (e.coord i) (hu.periodic x (interior_subset hx) y)

def Comparable (h : RiemannianMetric N) (e : Imm N n) (D : ℝ) :=
  ∀ (x : N) (v : Tangent N x),
    ‖mvfderiv N.model e.val x v‖ ≤ D * Real.sqrt (h.g x v v) ∧
    Real.sqrt (h.g x v v) ≤ D * ‖mvfderiv N.model e.val x v‖

lemma Comparable.sq {e : Imm N n} {D : ℝ} (hd : Comparable h e D)
    (x : N) (v : Tangent N x) :
    (∑ i, (e.form i x v)^2) ≤ D^2 * h.g x v v ∧
      h.g x v v ≤ D^2 * (∑ i, (e.form i x v)^2) := by
  have hn : 0 ≤ h.g x v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (h.positive _ _ hv).le
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hd x v).1 2
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hd x v).2 2
  simp only [mul_pow, Real.sq_sqrt hn, EuclideanSpace.real_norm_sq_eq] at h1 h2
  simp only [e.form_eq]
  exact ⟨h1,h2⟩

theorem Harmonic.compare (hu : Harmonic h u I η) {e : Imm N n} {D : ℝ} (hd : Comparable h e D)
    (ht : t ∈ interior I) :
    total e u t ≤ D^2 * theta h u t ∧ theta h u t ≤ D^2 * total e u t := by
  let f := fun i y => Y (e.coord i ∘ u) (pt t y) ^ 2
  let F := fun y => ∑ i, f i y
  have hi (i) (_ : i ∈ Finset.univ) : IntegrableOn (f i) (Icc 0 period) := by
    have hc : Continuous (fun y => Y (e.coord i ∘ u) (pt t y)) :=
      continuous_iff_continuousAt.mpr fun y => ((hu.regular e i).angle.dy ht y).continuousAt
    exact (hc.pow 2).integrableOn_Icc
  have he : total e u t = ∫ y in Icc 0 period, F y := (integral_finsetSum _ hi).symm
  have hs (y) : F y ≤ D^2 * square h u 1 (pt t y) ∧ square h u 1 (pt t y) ≤ D^2 * F y := by
    have heq (i) : f i y = (e.form i (u (pt t y)) (partialMap u 1 (pt t y)))^2 :=
      congrArg (· ^ 2) (e.coordDir (hu.atPoint (x := pt t y) ht) i 1)
    unfold F
    simp only [heq]
    exact hd.sq _ _
  have hF : IntegrableOn F (Icc 0 period) := integrable_finsetSum _ hi
  have hj := (hu.columnContinuous ht 1).integrableOn_Icc (a := 0) (b := period) (μ := volume)
  rw [he, hu.theta_eq ht, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono hF (hj.integrable.const_mul _) (fun y => (hs y).1),
    integral_mono hj (hF.integrable.const_mul _) (fun y => (hs y).2)⟩

theorem neckODE [CompactSpace N] (h : RiemannianMetric N) (e : Imm N n)
    {D : ℝ} (hd : Comparable h e D) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ η : ℝ, 0 ≤ η → η ≤ δ →
      ∀ (u : Plane → N) (I : Set ℝ), Harmonic h u I η →
        ∀ t ∈ interior I, c^2 * total e u t ≤ deriv (deriv (total e u)) t := by
  choose K _ hK using hessianBound h e
  let M := ∑ i, 2 * (K i)^2
  have hm : 0 ≤ M := by unfold M; positivity
  have hp : 0 < period := by unfold period; positivity
  let L := period^2 * M * D^2
  have hl : 0 ≤ L := by unfold L; positivity
  let δ := Real.sqrt (1 / (2*L+1))
  let c := 1 / (2*period)
  refine ⟨δ,c,by unfold δ; positivity,by unfold c; positivity,?_⟩
  intro η hη hδ u I hu t ht
  have hs : L * η^2 ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη hδ 2) hl).trans
    unfold δ
    rw [Real.sq_sqrt (by positivity), ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have herror : (∑ i, lapError (e.coord i ∘ u) t) ≤ M * η^2 * theta h u t := by
    unfold M
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hu.lapError_le e i (hK i) ht
  have hn : 0 ≤ total e u t := by
    apply Finset.sum_nonneg
    intro i _
    apply integral_nonneg
    intro s
    exact sq_nonneg _
  have ha : period^2 * (∑ i, lapError (e.coord i ∘ u) t) ≤ 1/2 * total e u t := by
    calc
      _ ≤ period^2 * (M * η^2 * (D^2 * total e u t)) :=
        mul_le_mul_of_nonneg_left (herror.trans (mul_le_mul_of_nonneg_left
          (hu.compare hd ht).2 (by positivity))) (sq_nonneg _)
      _ = L * η^2 * total e u t := by unfold L; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hn
  have hc : period^2 * c^2 = 1/4 := by unfold c; field_simp; norm_num
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [← mul_assoc, hc]
  linarith [hu.totalEstimate e ht]

def traceEnergy (e : Imm N n) (u : Plane → N) (x : ℝ) :=
  ∫ y in Icc 0 period, ‖deriv ((e.val ∘ u) ∘ pt x) y‖ ^ 2

lemma pt_cont : Continuous (fun z : ℝ × ℝ => pt z.1 z.2) := by
  have he : (fun z : ℝ × ℝ => pt z.1 z.2) = fun z => pt z.1 0 + pt 0 z.2 := by
    funext z; ext i; fin_cases i <;> simp [pt]
  rw [he]
  exact ((continuous_iff_continuousAt.mpr fun x => (pt_time x 0).continuousAt).comp continuous_fst).add
    ((continuous_iff_continuousAt.mpr fun y => (pt_deriv 0 y).continuousAt).comp continuous_snd)

lemma pt_smooth (t : ℝ) : ContDiff ℝ ∞ (pt t) := by
  have he : pt t = fun s : ℝ => pt t 0 + s • (EuclideanSpace.single 1 1 : Plane) := by
    funext s; ext i; fin_cases i <;> simp [pt]
  rw [he]
  fun_prop

lemma Harmonic.smoothSlice (hu : Harmonic h u I η) (ht : t ∈ I) :
    ContMDiff 𝓘(ℝ, ℝ) N.model ∞ (u ∘ pt t) :=
  contMDiffOn_univ.mp (hu.smooth.comp (pt_smooth t).contMDiff.contMDiffOn (fun _ _ => ht))

theorem Harmonic.traceContinuous {a b : ℝ} (hab : a < b) (hu : Harmonic h u (Icc a b) η)
    (e : Imm N n) : ContinuousOn (traceEnergy e u) (Icc a b) := by
  let J := Icc a b
  have hs : ContDiffOn ℝ ∞ (e.val ∘ u) (slab J) :=
    (e.smooth.comp_contMDiffOn hu.smooth).contDiffOn
  have hv : Convex ℝ (slab J) :=
    (convex_Icc a b).linear_preimage (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hab
  have hne : (interior (slab J)).Nonempty := by
    refine ⟨pt z 0, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.continuousAt
      (x := pt z 0) |>.preimage_mem_nhds (Icc_mem_nhds hz.1 hz.2)
  let F := fun p : ℝ × ℝ => ‖deriv ((e.val ∘ u) ∘ pt p.1) p.2‖ ^ 2
  have hF : ContinuousOn F (J ×ˢ univ) := by
    have hd := hs.continuousOn_fderivWithin (uniqueDiffOn_convex hv hne) (by simp)
    apply (((hd.comp pt_cont.continuousOn (show MapsTo (fun z : ℝ × ℝ => pt z.1 z.2)
      (J ×ˢ univ) (slab J) from fun _ hx => hx.1)).clm_apply
        (continuousOn_const (c := (EuclideanSpace.single 1 1 : Plane)))).norm.pow 2).congr
    intro p hp
    have hh := ((hs.differentiableOn (by simp) (pt p.1 p.2) hp.1).hasFDerivWithinAt).comp_hasDerivAt
      p.2 (pt_deriv p.1 p.2) (Eventually.of_forall fun _ => hp.1)
    exact congrArg (fun v => ‖v‖ ^ 2) hh.deriv
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := F) (hF.mono (Set.prod_mono (Subset.refl J) (subset_univ (Icc 0 period))))
  intro x hx
  apply continuousWithinAt_of_dominated (F := fun x y => F (x,y))
    (μ := volume.restrict (Icc 0 period)) (bound := fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hF.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hy,trivial⟩)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    exact hC (y,z) ⟨hy,hz⟩
  · exact continuous_const.integrableOn_Icc
  · exact Eventually.of_forall fun y =>
      hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,trivial⟩) x hx

theorem Harmonic.trace_eq (hu : Harmonic h u I η) (e : Imm N n) (ht : t ∈ interior I) :
    traceEnergy e u t = total e u t := by
  let f := fun i y => Y (e.coord i ∘ u) (pt t y) ^ 2
  have hi (i) (_ : i ∈ Finset.univ) : IntegrableOn (f i) (Icc 0 period) := by
    have hc : Continuous (fun y => Y (e.coord i ∘ u) (pt t y)) :=
      continuous_iff_continuousAt.mpr fun y => ((hu.regular e i).angle.dy ht y).continuousAt
    exact (hc.pow 2).integrableOn_Icc
  refine Eq.trans ?_ (integral_finsetSum _ hi)
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  dsimp only
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  let L : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hs := ((e.smooth.comp (hu.smoothSlice (interior_subset ht))).contDiff.differentiable
    (by simp) y).hasDerivAt
  have he := (L.hasFDerivAt.comp_hasDerivAt y hs).unique ((hu.regular e i).dy ht y)
  exact congrArg (· ^ 2) he

lemma speedContinuous {f : ℝ → N} (hf : ContMDiff 𝓘(ℝ, ℝ) N.model ∞ f)
    (h : RiemannianMetric N) :
    Continuous (fun y => let w := mfderiv 𝓘(ℝ, ℝ) N.model f y (1 : ℝ)
                         h.g (f y) w w) := by
  rw [continuous_iff_continuousAt]
  intro s
  let a := f s
  have ha : f s ∈ (extChartAt N.model a).source := mem_extChartAt_source _
  let z := fun y => fderiv ℝ (extChartAt N.model a ∘ f) y (1 : ℝ)
  have hc : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) a :=
    contMDiffAt_extChartAt' (by simpa using ha)
  have hz : ContinuousAt z s :=
    ((hc.comp s (hf s)).contDiffAt.fderiv_right (m := 1) (by simp)).continuousAt.clm_apply
      continuousAt_const
  let v := fun y => liftCoord a (f y) (z y)
  have he : (fun y => let w := mfderiv 𝓘(ℝ, ℝ) N.model f y (1 : ℝ)
                      h.g (f y) w w) =ᶠ[𝓝 s] fun y => h.g (f y) (v y) (v y) := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds ha)] with y hy
    have hy' : f y ∈ (extChartAt N.model a).source := hy
    have hs : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) (f y) :=
      contMDiffAt_extChartAt' (by simpa using hy')
    have hh := mfderiv_comp_apply y (hs.mdifferentiableAt (by simp))
      ((hf y).mdifferentiableAt (by simp)) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at hh
    have hv : v y = mfderiv 𝓘(ℝ, ℝ) N.model f y (1 : ℝ) :=
      (isInvertible_mfderiv_extChartAt hy').inverse_apply_eq.mpr hh
    rw [hv]
  apply ContinuousAt.congr _ he.symm
  simp only [v, expand, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  have hz' (j) : ContinuousAt (fun y => z y j) s :=
    (ContinuousLinearMap.proj j : Model N →L[ℝ] ℝ).continuous.continuousAt.comp hz
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetSum
  intro k _
  apply (hz' _).tendsto.mul
  apply (hz' _).tendsto.mul
  exact ((h.smooth _ (isOpen_extChartAt_source a) _ _
    (extend_smooth a (basis a k)) (extend_smooth a (basis a j))).continuousOn.continuousAt
      ((isOpen_extChartAt_source a).mem_nhds ha)).comp (hf s).continuousAt

theorem Harmonic.trace_le (hu : Harmonic h u I η) {e : Imm N n} {D : ℝ}
    (hd : Comparable h e D) (ht : t ∈ I) :
    traceEnergy e u t ≤ D^2 * theta h u t := by
  have hs := hu.smoothSlice ht
  have hc := (e.smooth.comp hs).contDiff
  unfold theta
  rw [← integral_const_mul]
  apply integral_mono ((hc.continuous_deriv (by simp)).norm.pow 2).integrableOn_Icc
    ((speedContinuous hs h).integrableOn_Icc.integrable.const_mul _)
  intro y
  let f := u ∘ pt t
  let v := mfderiv 𝓘(ℝ, ℝ) N.model f y (1 : ℝ)
  have he := mfderiv_comp_apply y ((e.smooth (f y)).mdifferentiableAt (by simp))
    ((hs y).mdifferentiableAt (by simp)) (1 : ℝ)
  rw [mfderiv_eq_fderiv] at he
  have he' : deriv (e.val ∘ f) y = mvfderiv N.model e.val (f y) v := by
    exact he
  change ‖deriv (e.val ∘ f) y‖^2 ≤ D^2 * h.g (f y) v v
  rw [he', EuclideanSpace.real_norm_sq_eq]
  simpa only [e.form_eq] using (hd.sq (f y) v).1

def ConvexityBound (h : RiemannianMetric N) (e : Imm N n) (η c : ℝ) :=
  ∀ (u : Plane → N) (I : Set ℝ), Harmonic h u I η →
    ∀ t ∈ interior I, c^2 * total e u t ≤ deriv (deriv (total e u)) t

theorem Harmonic.decay {a b c D : ℝ} {e : Imm N n}
    (hu : Harmonic h u (Icc a b) η) (hab : a < b) (hc : 0 < c)
    (hd : Comparable h e D) (hb : ConvexityBound h e η c) :
    ∀ x ∈ Icc a b, theta h u x ≤ max 1 (D^4) * barrier a b c (theta h u a) (theta h u b) x := by
  have ha := theta_nonneg h u a
  have hz := theta_nonneg h u b
  have he (x) (hx : x ∈ Ioo a b) : traceEnergy e u =ᶠ[𝓝 x] total e u := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hu.trace_eq e (by rwa [interior_Icc])
  have hh := comparison hab.le hc (mul_nonneg (sq_nonneg D) ha) (mul_nonneg (sq_nonneg D) hz)
    (hu.trace_le hd (left_mem_Icc.mpr hab.le)) (hu.trace_le hd (right_mem_Icc.mpr hab.le))
    (hu.traceContinuous hab e)
    (fun x hx => ((hu.totalDiff e (t := x) (by rwa [interior_Icc])).congr_of_eventuallyEq
      (he x hx)).differentiableWithinAt)
    (fun x hx => by
      rw [(he x hx).eq_of_nhds, (he x hx).deriv.deriv_eq]
      exact hb u _ hu x (by rwa [interior_Icc]))
  intro x hx
  have hm : 0 ≤ barrier a b c (theta h u a) (theta h u b) x := by unfold barrier; positivity
  rcases hx.1.eq_or_lt with rfl | hax
  · apply le_trans _ (le_mul_of_one_le_left hm (le_max_left _ _))
    simp only [barrier, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  rcases hx.2.eq_or_lt with rfl | hxb
  · apply le_trans _ (le_mul_of_one_le_left hm (le_max_left _ _))
    simp only [barrier, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact le_add_of_nonneg_left (by positivity)
  have hi : x ∈ interior (Icc a b) := by rw [interior_Icc]; exact ⟨hax,hxb⟩
  have hq := hh x hx
  rw [hu.trace_eq e hi] at hq
  refine (hu.compare hd hi).2.trans ((mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)
  unfold barrier
  exact le_of_eq (by ring)

lemma Harmonic.restrict (hu : Harmonic h u I η) {J : Set ℝ} (hj : J ⊆ I) :
    Harmonic h u J η where
  smooth := hu.smooth.mono (fun _ hx => hj hx)
  periodic := fun _ hx => hu.periodic _ (hj hx)
  equation := fun x hx => hu.equation x (show x 0 ∈ interior I from interior_mono hj hx)
  flux := fun _ ht => hu.flux _ (interior_mono hj ht)
  small := fun x hx => hu.small x (show x 0 ∈ interior I from interior_mono hj hx)

theorem Harmonic.halfDecay {a c D : ℝ} {e : Imm N n} (hu : Harmonic h u (Ici a) η)
    (hc : 0 < c) (hd : Comparable h e D) (hb : ConvexityBound h e η c) :
    ∀ x ∈ Ici a, theta h u x ≤ max 1 (D^4) * (theta h u a * Real.exp (-c * (x-a))) := by
  intro x hx
  have hs : Tendsto (fun b : ℝ => b - x) atTop atTop :=
    tendsto_atTop.2 fun r => (eventually_ge_atTop (r+x)).mono fun _ h => by linarith
  have he := Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have hl : Tendsto (fun b => max 1 (D^4) * barrier a b c (theta h u a) (period * η^2) x)
      atTop (𝓝 (max 1 (D^4) * (theta h u a * Real.exp (-c * (x-a))))) := by
    simpa [barrier, Function.comp_def] using (((he.const_mul (period * η^2)).const_add
      (theta h u a * Real.exp (-c * (x-a)))).const_mul (max 1 (D^4)))
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop x] with b hxb
  have hab : a < b := lt_of_le_of_lt hx hxb
  have ht := hu.theta_bounded (t := b) (by rw [interior_Ici]; exact hab)
  refine ((hu.restrict Icc_subset_Ici_self).decay hab hc hd hb x ⟨hx,hxb.le⟩).trans ?_
  unfold barrier
  gcongr

lemma pt_eta (x : Plane) : pt (x 0) (x 1) = x := by ext i; fin_cases i <;> rfl

lemma pt_add (t s r : ℝ) : pt t (s+r) = pt t s + pt 0 r := by
  ext i; fin_cases i <;> simp [pt]

lemma Harmonic.periodicDensity (hu : Harmonic h u I η) (ht : t ∈ interior I) :
    Function.Periodic (fun y => density h u (pt t y)) period := by
  intro y
  let x := pt t y
  let S := fun z : Plane => z + pt 0 period
  have he : u ∘ S =ᶠ[𝓝 x] u := by
    filter_upwards [(slabOpen I).mem_nhds (show x ∈ slab (interior I) from ht)] with z hz
    have hp := hu.periodic (z 0) (interior_subset (show z 0 ∈ interior I from hz)) (z 1)
    simpa only [Function.comp_apply, S, pt_add, pt_eta] using hp
  have hs : HasFDerivAt S (ContinuousLinearMap.id ℝ Plane) x := (hasFDerivAt_id x).add_const _
  have hx : S x 0 ∈ interior I := by simpa [S,x,pt] using ht
  have hm := mfderiv_comp x ((hu.atPoint hx).mdifferentiableAt (by simp))
    hs.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hs.fderiv] at hm
  have hm' : ∀ i, partialMap (u ∘ S) i x = partialMap u i (S x) :=
    fun i => DFunLike.congr_fun hm _
  dsimp only
  rw [pt_add]
  change density h u (S x) = density h u x
  have hcongr (v w : Plane → N) (hh : v =ᶠ[𝓝 x] w) : density h v x = density h w x := by
    have heq : v x = w x := hh.eq_of_nhds
    unfold density partialMap
    rw [hh.mfderiv_eq]
    have hhg (p q : N) (hp : p = q) (v : Tangent N q) :
        h.g p (tangentSpaceCast N.model q p v) (tangentSpaceCast N.model q p v) = h.g q v v := by
      subst p; rfl
    exact congrArg (· / 2) (Finset.sum_congr rfl fun i _ => hhg _ _ heq (partialMap w i x))
  rw [← hcongr _ _ he]
  simp only [density, hm']
  rfl

def planeEquiv : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem planeMeasure : MeasurePreserving planeEquiv :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma Harmonic.rectangle (hu : Harmonic h u I η) {a b : ℝ}
    (hs : Icc a b ⊆ interior I) (d : ℝ) :
    (∫ z in Icc a b ×ˢ Icc d (d+period), density h u (planeEquiv.symm z)) =
      ∫ x in Icc a b, theta h u x := by
  have hi : slab (interior I) ⊆ slab I := fun y hy =>
    show y 0 ∈ I from interior_subset (show y 0 ∈ interior I from hy)
  have hc := (densitySmooth h (slabOpen I) (hu.smooth.mono hi)).continuousOn
  have hh : ContinuousOn (fun z => density h u (planeEquiv.symm z))
      (Icc a b ×ˢ Icc d (d+period)) :=
    hc.comp pt_cont.continuousOn (fun _ hz => hs hz.1)
  refine (setIntegral_prod _ (hh.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))).trans ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hp := hu.periodicDensity (hs hx) |>.intervalIntegral_add_eq d 0
  have hpos : 0 ≤ period := by unfold period; positivity
  rw [zero_add, intervalIntegral.integral_of_le (le_add_of_nonneg_right hpos),
    intervalIntegral.integral_of_le hpos, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc] at hp
  refine hp.trans ?_
  let f := fun j s => square h u j (pt x s)
  have hi' (j) : IntegrableOn (f j) (Icc 0 period) :=
    (hu.columnContinuous (hs hx) j).integrableOn_Icc
  have hf := hu.flux x (hs hx)
  rw [integral_sub (hi' 0) (hi' 1)] at hf
  change (∫ s in Icc 0 period, density h u (pt x s)) = theta h u x
  rw [hu.theta_eq (hs hx)]
  have he : (fun s => density h u (pt x s)) = fun s => (f 0 s + f 1 s) / 2 := by
    funext s
    simp [density, Fin.sum_univ_two, f, square]
  rw [he, integral_div, integral_add (hi' 0) (hi' 1), sub_eq_zero.mp hf]
  change ((∫ s in Icc 0 period, f 1 s) + (∫ s in Icc 0 period, f 1 s)) / 2 =
    ∫ s in Icc 0 period, f 1 s
  ring

lemma coordClose {x y : Plane} (hy : y ∈ closedBall x 1) (i : Fin 2) :
    y i ∈ Icc (x i - 1) (x i + 1) := by
  have hh := PiLp.norm_apply_le (y - x) i
  rw [mem_closedBall, dist_eq_norm] at hy
  have he : |y i - x i| ≤ 1 := (Real.norm_eq_abs _).symm.le.trans (hh.trans hy)
  exact ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩

lemma Harmonic.ballEstimate (hu : Harmonic h u I η) {x : Plane}
    (hs : Icc (x 0 - 1) (x 0 + 1) ⊆ interior I)
    {B : ℝ} (hb : ∀ t ∈ Icc (x 0 - 1) (x 0 + 1), theta h u t ≤ B) :
    (∫ y in ball x 1, density h u y) ≤ 2 * B := by
  let J := Icc (x 0 - 1) (x 0 + 1)
  let d := x 1 - 1
  let R := J ×ˢ Icc d (d+period)
  have hin : ball x 1 ⊆ planeEquiv ⁻¹' R := by
    intro y hy
    have hz := coordClose (ball_subset_closedBall hy) 1
    refine ⟨coordClose (ball_subset_closedBall hy) 0, hz.1, ?_⟩
    change y 1 ≤ x 1 - 1 + period
    unfold period
    linarith [hz.2, Real.pi_gt_three]
  have hr : IsCompact (planeEquiv ⁻¹' R) := by
    rw [← MeasurableEquiv.coe_toEquiv, ← Equiv.image_symm_eq_preimage]
    exact (isCompact_Icc.prod isCompact_Icc).image pt_cont
  have hi : slab (interior I) ⊆ slab I := fun y hy =>
    show y 0 ∈ I from interior_subset (show y 0 ∈ interior I from hy)
  have hc := (densitySmooth h (slabOpen I) (hu.smooth.mono hi)).continuousOn
  have hm : planeEquiv ⁻¹' R ⊆ slab (interior I) := fun _ hy => hs hy.1
  refine (setIntegral_mono_set ((hc.mono hm).integrableOn_compact hr)
      (Eventually.of_forall fun _ => density_nonneg _ _ _)
      (Eventually.of_forall fun _ hy => hin hy)).trans ?_
  have he := planeMeasure.setIntegral_preimage_emb planeEquiv.measurableEmbedding
    (fun z => density h u (planeEquiv.symm z)) R
  simp only [MeasurableEquiv.symm_apply_apply] at he
  rw [he, hu.rectangle hs d]
  have he' : (∫ _t in J, B) = 2 * B := by
    simp [J, Real.volume_real_Icc_of_le (show x 0 - 1 ≤ x 0 + 1 by linarith)]
    ring_nf; simp
  rw [← he']
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => theta_nonneg _ _ _)
    continuous_const.integrableOn_Icc
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hb t ht

def GradientEstimate (h : RiemannianMetric N) (ε C : ℝ) : Prop :=
  ∀ (u : Plane → N) x, Small h u x 1 ε →
    Real.sqrt (2 * density h u x) ≤ C * Real.sqrt (∫ y in ball x 1, density h u y)

lemma barrier_near {a b c A B t s : ℝ} (hc : 0 < c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : s ∈ Icc (t-1) (t+1)) :
    barrier a b c A B s ≤ Real.exp c * (barrier a b (c/2) (Real.sqrt A) (Real.sqrt B) t)^2 := by
  have hl : -c * (s-a) ≤ c + (-(c/2)*(t-a) + -(c/2)*(t-a)) := by
    nlinarith [mul_le_mul_of_nonneg_left hs.1 hc.le]
  have hr : -c * (b-s) ≤ c + (-(c/2)*(b-t) + -(c/2)*(b-t)) := by
    nlinarith [mul_le_mul_of_nonneg_left hs.2 hc.le]
  unfold barrier
  refine (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) ha)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) hb)).trans ?_
  rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  simp only [Real.exp_add]
  have hm : 0 ≤ Real.exp c * (2 * (Real.sqrt A * Real.exp (-(c/2)*(t-a))) *
      (Real.sqrt B * Real.exp (-(c/2)*(b-t)))) := by positivity
  linarith

lemma Harmonic.gradient {a b c A B K ε C : ℝ} (hu : Harmonic h u I η)
    (hε : 2 * (period * η^2) < ε) (hC : 0 < C) (hg : GradientEstimate h ε C)
    (hc : 0 < c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hd : ∀ t ∈ I, theta h u t ≤ K * barrier a b c A B t) {x : Plane}
    (hs : Icc (x 0 - 1) (x 0 + 1) ⊆ interior I) :
    Real.sqrt (2 * density h u x) ≤ (C * Real.sqrt (2*K*Real.exp c)) *
      barrier a b (c/2) (Real.sqrt A) (Real.sqrt B) (x 0) := by
  have hsmall : Small h u x 1 ε := by
    have hm : closedBall x 1 ⊆ slab (interior I) := fun y hy => hs (coordClose hy 0)
    obtain ⟨h1,h2,h3,h4,_⟩ := hu.disk one_pos hm
    exact ⟨h1,h2,h3,h4,(hu.ballEstimate hs (fun _ ht => hu.theta_bounded (hs ht))).trans_lt hε⟩
  let z := barrier a b (c/2) (Real.sqrt A) (Real.sqrt B) (x 0)
  have hz : 0 ≤ z := by unfold z barrier; positivity
  have he : (∫ y in ball x 1, density h u y) ≤ 2*K*Real.exp c*z^2 := by
    rw [show 2*K*Real.exp c*z^2 = 2 * (K * (Real.exp c * z^2)) by ring]
    exact hu.ballEstimate hs fun s hy =>
      (hd s (interior_subset (hs hy))).trans (mul_le_mul_of_nonneg_left (barrier_near hc ha hb hy) hk)
  refine (hg u x hsmall).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hC.le).trans ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hz, ← mul_assoc]

lemma barrierCost {a b c A B x d : ℝ} (hc : 0 < c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : ∀ s ∈ (Icc (0 : ℝ) 1), a ≤ x + s*d)
    (hr : B = 0 ∨ ∀ s ∈ (Icc (0 : ℝ) 1), x + s*d ≤ b) :
    (∫ s in (Icc (0 : ℝ) 1), (|d|+period) * barrier a b c A B (x+s*d)) ≤
      (2/c+period) * (A+B) := by
  let F := fun s => barrier a b c A B (x+s*d)
  let G := fun s => barrier a b c (-A/c) (B/c) (x+s*d)
  have cf : Continuous F := by unfold F barrier; fun_prop
  have hd (s) : HasDerivAt G (d * F s) s := by
    have he := (barrier_deriv a b c (-A/c) (B/c) (x+s*d)).comp s
      (((hasDerivAt_id' s).mul_const d).const_add x)
    have heq : d * F s = barrier a b c (-c * (-A/c)) (c * (B/c)) (x+s*d) * (1*d) := by
      unfold F barrier; field_simp
    rw [heq]
    exact he
  have he : d * (∫ s in (Icc (0 : ℝ) 1), F s) = G 1 - G 0 := by
    rw [← integral_const_mul, show (Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 from rfl,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((continuous_const.mul cf).intervalIntegrable _ _)
  have hF (s) (hs : s ∈ (Icc (0 : ℝ) 1)) : F s ≤ A+B := by
    unfold F barrier
    apply add_le_add
    · exact mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (hl s hs))))
    rcases hr with rfl | hr
    · simp
    exact mul_le_of_le_one_right hb (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (hr s hs))))
  have hG (s) (hs : s ∈ (Icc (0 : ℝ) 1)) : |G s| ≤ (A+B)/c := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (hF s hs) hc.le)
    unfold G F barrier
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_neg, abs_of_pos hc, abs_of_nonneg ha,
      abs_of_nonneg hb, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by ring)
  have hi : (∫ s in (Icc (0 : ℝ) 1), F s) ≤ A+B := by
    have hh := setIntegral_mono_on (μ := volume) cf.integrableOn_Icc
      (continuous_const (y := A+B)).integrableOn_Icc measurableSet_Icc hF
    simpa [Real.volume_real_Icc_of_le zero_le_one] using hh
  have hp : 0 ≤ period := by unfold period; positivity
  have hj : |d| * (∫ s in (Icc (0 : ℝ) 1), F s) ≤ (A+B)/c + (A+B)/c := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg d)).trans ?_
    rw [← abs_mul, he]
    exact (abs_sub _ _).trans (add_le_add (hG 1 (by simp)) (hG 0 (by simp)))
  rw [integral_const_mul, add_mul]
  change |d| * (∫ s in (Icc (0 : ℝ) 1), F s) + period * (∫ s in (Icc (0 : ℝ) 1), F s) ≤ _
  simp only [div_eq_mul_inv] at hj ⊢; linarith [mul_le_mul_of_nonneg_left hi hp]

def line (x v : Plane) (s : ℝ) := x + s • v
lemma lineSmooth (x v : Plane) : ContDiff ℝ ∞ (line x v) := by unfold line; fun_prop

lemma speedBound {x v : Plane} {s D : ℝ} {e : Imm N n} (hd : Comparable h e D)
    (hD : 0 < D) (hs : s ∈ Geometry.unitInterval)
    (hu : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u (line x v s)) :
    let w := velocity (u ∘ line x v) Geometry.unitInterval s
    Real.sqrt (h.g (u (line x v s)) w w) ≤
      2 * D^2 * Real.sqrt (2 * density h u (line x v s)) * ‖v‖ := by
  intro w
  have hl : HasDerivAt (line x v) v s := by
    unfold line
    simpa [line] using (((hasDerivAt_id' s).smul_const v).const_add x)
  have hs' := hu.comp s ((lineSmooth x v).contMDiff s)
  have he := mfderiv_comp_apply s ((e.smooth _).mdifferentiableAt (by simp))
    (hs'.mdifferentiableAt (by simp)) (1 : ℝ)
  rw [mfderiv_eq_fderiv] at he
  have hq : mvfderiv N.model e.val (u (line x v s)) w =
      fderiv ℝ (e.val ∘ u) (line x v s) v := by
    unfold w velocity Geometry.unitInterval
    rw [mfderivWithin_eq_mfderiv
      (uniqueMDiffOn_iff_uniqueDiffOn.mpr (uniqueDiffOn_Icc zero_lt_one) s hs)
      (hs'.mdifferentiableAt (by simp))]
    have hh := (((e.smooth _).comp _ hu).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s hl
    exact he.symm.trans hh.deriv
  refine (hd _ w).2.trans ?_
  dsimp only [Function.comp_apply]; rw [hq]
  have hb := embeddedBound h e.smooth hD (fun y z => (hd y z).1) u _ hu
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) hD.le).trans ?_
  exact le_of_eq (by ring)

lemma Harmonic.join {J : Set ℝ} (hu : Harmonic h u I η) (hj : J ⊆ I)
    (hv : Convex ℝ J) {x y : Plane} (hx : x ∈ slab J) (hy : y ∈ slab J) :
    ∃ v : Plane, u (line x v 1) = u y ∧ ‖v‖ ≤ |v 0| + period ∧
      ∀ s ∈ Geometry.unitInterval, line x v s ∈ slab J := by
  have hp : 0 < period := by unfold period; positivity
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hp (y 1) (x 1)
  let z := pt (y 0) (y 1 - m • period)
  refine ⟨z - x, ?_, ?_, ?_⟩
  · have he : u z = u (pt (y 0) (y 1)) := (hu.periodic (y 0) (hj hy)).sub_zsmul_eq m
    simpa [line, pt_eta] using he
  · let v := z - x
    have he : v = EuclideanSpace.single 0 (v 0) + EuclideanSpace.single 1 (v 1) := by
      ext i; fin_cases i <;> simp
    have hb : |v 1| ≤ period := by
      change |y 1 - m • period - x 1| ≤ period
      rw [abs_of_nonneg (sub_nonneg.mpr hm.1)]
      linarith [hm.2]
    change ‖v‖ ≤ |v 0| + period
    calc
      _ = ‖(EuclideanSpace.single 0 (v 0) + EuclideanSpace.single 1 (v 1) : Plane)‖ := congrArg norm he
      _ ≤ _ := (norm_add_le _ _).trans (by simp [Real.norm_eq_abs, hb])
  · intro s hs
    have he : line x (z-x) s 0 = (1-s) • x 0 + s • y 0 := by
      simp [line,z,pt]; ring
    change line x (z-x) s 0 ∈ J
    rw [he]
    exact hv hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)

theorem Harmonic.diameter {a b c A B D G : ℝ} {e : Imm N n} {J : Set ℝ}
    (hu : Harmonic h u I η) (hD : 0 < D) (hd : Comparable h e D)
    (hc : 0 < c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hg : 0 ≤ G)
    (hj : J ⊆ interior I) (hv : Convex ℝ J)
    (hl : ∀ t ∈ J, a ≤ t) (hr : B = 0 ∨ ∀ t ∈ J, t ≤ b)
    (hgrad : ∀ x ∈ slab J, Real.sqrt (2 * density h u x) ≤ G * barrier a b c A B (x 0)) :
    diamBound h u J ((2 * D^2 * G * (2/c+period)) * (A+B)) := by
  intro x hx y hy
  obtain ⟨v,he,hv',hs⟩ := hu.join (hj.trans interior_subset) hv hx hy
  have hm (s) (h' : s ∈ Geometry.unitInterval) :
      ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u (line x v s) := hu.atPoint (hj (hs s h'))
  have hpath : ContMDiffOn 𝓘(ℝ, ℝ) N.model 1 (u ∘ line x v) Geometry.unitInterval :=
    fun s h' => (((hm s h').comp s ((lineSmooth x v).contMDiff s)).of_le
      (by simp)).contMDiffWithinAt
  unfold Geometry.distance
  refine iInf_le_of_le (u ∘ line x v) (iInf_le_of_le hpath (iInf_le_of_le
    (show (u ∘ line x v) 0 = u x by simp [line]) (iInf_le_of_le he ?_)))
  let M := 2 * D^2 * G
  let F := fun s => (|v 0| + period) * barrier a b c A B (x 0 + s * v 0)
  have hM : 0 ≤ M := by unfold M; positivity
  have hP : 0 ≤ period := by unfold period; positivity
  have hF : Continuous (fun s => M * F s) := by unfold F barrier; fun_prop
  have hi : IntegrableOn (fun s => M * F s) Geometry.unitInterval := hF.integrableOn_Icc
  have hcost : (∫ s in Geometry.unitInterval, M * F s) ≤ M * (2/c+period) * (A+B) := by
    rw [integral_const_mul, mul_assoc M]
    apply mul_le_mul_of_nonneg_left _ hM
    apply barrierCost hc ha hb
    · intro s h'
      simpa [line] using hl _ (hs s h')
    · exact hr.imp_right fun hr s h' => by simpa [line] using hr _ (hs s h')
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hcost)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s => by
    change 0 ≤ M * F s; unfold F barrier; positivity)]
  apply setLIntegral_mono' measurableSet_Icc
  intro s h'
  apply ENNReal.ofReal_le_ofReal
  refine (speedBound hd hD h' (hm s h')).trans ?_
  have hn : 0 ≤ barrier a b c A B (line x v s 0) := by unfold barrier; positivity
  calc
    _ ≤ 2 * D^2 * (G * barrier a b c A B (line x v s 0)) * (|v 0| + period) := by
      gcongr
      exact hgrad _ (hs s h')
    _ = M * F s := by simp [line,M,F]; ring

lemma diamBound.mono {J : Set ℝ} {A B : ℝ} (ha : diamBound h u J A) (hab : A ≤ B) :
    diamBound h u J B := fun x hx y hy => (ha x hx y hy).trans (ENNReal.ofReal_le_ofReal hab)

theorem harmonicNeck : estimates := by
  intro M hM g
  obtain ⟨m,f,hf,_,hinj⟩ := Support.existsEuclideanEmbedding M
  let e : Imm M m := ⟨f,hf,hinj⟩
  obtain ⟨D,hD,hd⟩ := Extrinsic.comparison M g m f hf hinj
  have hcomp : Comparable g e D := hd
  obtain ⟨δ,c,hδ,hc,hode⟩ := neckODE g e hcomp
  obtain ⟨ε,C,hε,hC,hgrad,_⟩ := HarmonicDisk.estimates M g
  have hg : GradientEstimate g ε C := by
    intro v x hx
    simpa using hgrad v x 1 hx x (mem_ball_self (by norm_num))
  have hp : 0 < period := by unfold period; positivity
  let η := min δ (Real.sqrt (ε/(4*period)))
  have hη : 0 < η := by unfold η; positivity
  have hs : 2 * (period * η^2) < ε := by
    have hx := pow_le_pow_left₀ hη.le (min_le_right δ (Real.sqrt (ε/(4*period)))) 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hx
    linarith
  have ho : ConvexityBound g e η c := hode η hη.le (min_le_left _ _)
  let K := max 1 (D^4)
  let G := C * Real.sqrt (2*K*Real.exp c)
  let L := 2 * D^2 * G * (2/(c/2)+period)
  let R := max K (max (K/c) L)
  have hk : 0 < K := by unfold K; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hkR : K ≤ R := le_max_left _ _
  have heR : K/c ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hlR : L ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨η,c,R,hη,hc,hk.trans_le hkR,?_,?_⟩
  · intro v a b hab hu
    have ha := theta_nonneg g v a
    have hb := theta_nonneg g v b
    have hdec := hu.decay hab hc hcomp ho
    refine ⟨fun x hx => (hdec x hx).trans (mul_le_mul_of_nonneg_right hkR
      (by unfold barrier; positivity)), (hu.energy_finite hab.le hc hk.le hdec).trans
        (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · exact mul_le_mul_of_nonneg_right heR (add_nonneg ha hb)
    have hj : Icc (a+2) (b-2) ⊆ interior (Icc a b) := by
      rw [interior_Icc]
      intro t ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine diamBound.mono (hu.diameter hD hcomp (half_pos hc) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hG hj (convex_Icc _ _) (a := a) (b := b)
      (fun _ hx => by linarith [hx.1]) (.inr (fun _ hx => by linarith [hx.2])) ?_)
      (mul_le_mul_of_nonneg_right hlR (by positivity))
    intro x hx
    have ht : x 0 ∈ Icc (a+2) (b-2) := hx
    apply hu.gradient hs hC hg hc ha hb hk.le hdec
    rw [interior_Icc]
    intro s hs'
    exact ⟨by linarith [ht.1,hs'.1],by linarith [ht.2,hs'.2]⟩
  · intro v a hu _
    have ha := theta_nonneg g v a
    have hdec := hu.halfDecay hc hcomp ho
    refine ⟨fun x hx => (hdec x hx).trans (mul_le_mul_of_nonneg_right hkR
      (by positivity)), (hu.energy_half hc hk.le hdec).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right heR ha)), ?_⟩
    have hj : Ici (a+2) ⊆ interior (Ici a) := by
      rw [interior_Ici]
      exact fun t ht => show a < t by linarith [show a+2 ≤ t from ht]
    have hbar : ∀ x ∈ Ici a, theta g v x ≤ K * barrier a a c (theta g v a) 0 x := by
      intro x hx
      simpa [barrier,K] using hdec x hx
    have hh : diamBound g v (Ici (a+2)) (L * (Real.sqrt (theta g v a) + Real.sqrt 0)) := by
      refine hu.diameter hD hcomp (half_pos hc) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        hG hj (convex_Ici _) (a := a) (b := a)
        (fun _ hx => interior_subset (hj hx)) (.inl Real.sqrt_zero) ?_
      intro x hx
      have ht : a+2 ≤ x 0 := hx
      apply hu.gradient hs hC hg hc ha le_rfl hk.le hbar
      rw [interior_Ici]
      intro s hs'
      exact show a < s by linarith [hs'.1]
    simp only [Real.sqrt_zero, add_zero] at hh
    exact hh.mono (mul_le_mul_of_nonneg_right hlR (Real.sqrt_nonneg _))

end IndexGeometry.GEO12.Neck
