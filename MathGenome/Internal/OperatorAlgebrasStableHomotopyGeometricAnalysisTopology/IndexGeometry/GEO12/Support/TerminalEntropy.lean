import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TerminalEntropy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelCompact
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.CkDependence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TerminalDerivativeBounds
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TerminalWeakGaussian
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff
namespace IndexGeometry.GEO12.TerminalEntropy
open Geometry RicciFlow KernelCompact
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
open private KernelUniqueness.pairing KernelUniqueness.restrict_kernel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelUniqueness
open private short triangle from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelData

private theorem pairAt : pairingType := by
  intro M hc hm g a b hab hg V q u hu h hh t ht
  have sub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hg' : IsFlow g (Icc t b) :=
    ⟨fun U hU X Y hX hY => (hg.1 U hU X Y hX hY).mono (prod_mono sub (Subset.refl _)),
     fun s hs x w z => (hg.2 s (sub hs) x w z).mono sub⟩
  exact KernelUniqueness.pairing hc hm ht.2 hg' (KernelUniqueness.restrict_kernel hu ht.1)
    (hh.1.mono (prod_mono sub (Subset.refl _)))
    (fun s hs x => (hh.2.1 s (sub hs) x).mono sub)

theorem pairing : pairingType := pairAt

variable {M : Manifold}

lemma openExterior (hc : Closed M) (G : RiemannianMetric M) (q : M) (r : ℝ≥0∞) :
    IsOpen {x | r < distance G q x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change r < distance G q x at hx
  obtain ⟨C,_,h⟩ := short hc G x
  have h0 : ContinuousAt (extChartAt M.model x) x :=
    continuousAt_extChartAt' (mem_extChartAt_source x)
  have h1 : Tendsto (fun y => r + ENNReal.ofReal
      (C * ‖extChartAt M.model x y - extChartAt M.model x x‖)) (𝓝 x) (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r) (f := 𝓝 x)).add
      (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := C)).mul
        (h0.tendsto.sub (tendsto_const_nhds (x := extChartAt M.model x x))).norm))
  filter_upwards [h,h1.eventually (gt_mem_nhds hx)] with y hy hy'
  exact lt_of_not_ge fun e => hy'.not_ge ((triangle G q y x).trans (add_le_add e hy))

lemma exteriorMass (hc : Closed M) (G : RiemannianMetric M) (q : M)
    (μ : Measure M) (w : M → ℝ≥0∞) {C ε s A : ℝ} (he : 0 < ε) (ha : 0 < A)
    (hm : (∫⁻ x, distance G q x ^ 2 * w x ∂μ) ≤ ENNReal.ofReal (C * (ε^2*s))) :
    (∫⁻ x in {x | ENNReal.ofReal (A*ε) < distance G q x}, w x ∂μ) ≤
      ENNReal.ofReal (C*s/A^2) := by
  have hp : 0 < (A*ε)^2 := by positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hp.le, show (A*ε)^2 * (C*s/A^2) = C * (ε^2*s) by field_simp]
  refine le_trans ?_ ((setLIntegral_le_lintegral {x | ENNReal.ofReal (A*ε) < distance G q x} _).trans hm)
  apply setLIntegral_mono' (openExterior hc G q _).measurableSet
  intro x hx
  rw [ENNReal.ofReal_pow (mul_pos ha he).le]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bot_le (le_of_lt hx) 2) bot_le

lemma scalePower (n : ℕ) {ε s : ℝ} (he : 0 < ε) (hs : 0 < s) :
    ε^n * (ε^2*s)^(-(n : ℝ)/2) = s^(-(n : ℝ)/2) := by
  rw [Real.mul_rpow (sq_nonneg ε) hs.le, ← mul_assoc,
    ← Real.rpow_natCast_mul he.le, Nat.cast_ofNat,
    show (2:ℝ) * (-(n : ℝ)/2) = -(n:ℝ) by ring,
    Real.rpow_neg he.le, Real.rpow_natCast, mul_inv_cancel₀ (by positivity), one_mul]

theorem bounds : boundsType := by
  intro M hc hm g a b hab hg V q u hu
  obtain ⟨v,_,_,uniq,_,C,δ,hC,hδ,h⟩ := (existsUnique hc hm g a b hab hg).2 V q
  refine ⟨C,min δ (b-a),hC,lt_min hδ (sub_pos.mpr hab),fun ε he s hs hd => ?_⟩
  have ht : b-ε^2*s ∈ Ico a b :=
    ⟨by linarith [(le_min_iff.mp hd).2], sub_lt_self _ (by positivity)⟩
  obtain ⟨hsup,hmom⟩ := h _ ht (by rw [sub_sub_cancel]; exact (le_min_iff.mp hd).1)
  rw [sub_sub_cancel] at hsup hmom
  refine ⟨ht,?_⟩
  rw [uniq u hu ht]
  refine ⟨fun x => ?_,fun A hA => exteriorMass hc (g b) q _ _ he hA hmom⟩
  refine (mul_le_mul_of_nonneg_left (hsup x) (pow_nonneg he.le _)).trans_eq ?_
  rw [mul_left_comm, scalePower _ he hs]


/-- A pointwise bound for both signs, using log t ≤ t - 1 at t = exp(-a)/z. -/
lemma entropyControl {z C a : ℝ} (hz : 0 ≤ z) (hC : z ≤ C) (ha : 0 ≤ a) :
    |z * Real.log z| ≤ (C + a) * z + Real.exp (-a) := by
  rcases hz.eq_or_lt with rfl | hp
  · simpa using (Real.exp_pos (-a)).le
  have H := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-a)) hp)
  rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp] at H
  have h := mul_le_mul_of_nonneg_right H hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at h
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (hz.trans hC) hz]
  · nlinarith [Real.exp_pos (-a), mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hp).trans (show z-1 ≤ C+a by linarith)) hz]


open KernelDuality

theorem weighted_scaled {g : ℝ → RiemannianMetric M} {V : ∀ t, Volume (g t)}
    {a b ε : ℝ} {q : M} {u h : ℝ → M → ℝ}
    (hc : Closed M) (hm : ConnectedSpace M) (hab : a < b) (hg : IsFlow g (Icc a b))
    (hu : Kernel V a b q u) (hh : Forward g a b h) (he : 0 < ε)
    (ht : b-ε^2 ∈ Ico a b) :
    weighted V b q u h (ε^2) =
      (∫ x, h (b-ε^2) x * u (b-ε^2) x * Real.log (ε^M.dim * u (b-ε^2) x)
        ∂(V (b-ε^2)).measure.μ) +
      (M.dim : ℝ)/2 * h b q * (Real.log (4*Real.pi) + 1) := by
  obtain ⟨v,_,hn,uniq,_⟩ := (existsUnique hc hm g a b hab hg).2 V q
  have hp (x : M) : u (b-ε^2) x ≠ 0 := by
    rw [uniq u hu ht]
    exact (hn _ ht).2.1 x |>.ne'
  have hcu := cont (slice hu.1.1 ht)
  have hch := cont (slice hh.1 (Ico_subset_Icc_self ht))
  have hpair := pairing hc hm g a b hab hg V q u hu h hh _ ht
  unfold test at hpair
  unfold weighted
  simp_rw [Real.log_mul (pow_ne_zero M.dim he.ne') (hp _), mul_add]
  rw [integral_add (f := fun x => h (b-ε^2) x * u (b-ε^2) x * Real.log (ε^M.dim))
    (g := fun x => h (b-ε^2) x * u (b-ε^2) x * Real.log (u (b-ε^2) x))
    ((cint hc (V (b-ε^2)) (hch.mul hcu)).mul_const _)
    (cint hc (V (b-ε^2)) ((hch.mul hcu).mul (hcu.log hp))), integral_mul_const, hpair,
    Real.log_mul (by positivity : 4 * Real.pi ≠ 0) (pow_ne_zero 2 he.ne'),
    Real.log_pow, Real.log_pow]
  push_cast
  ring


theorem positiveTail : ForKernels fun {M g} V a b q u =>
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ b-a ∧
      ∀ ε A : ℝ, 0 < ε → ε^2 ≤ δ → 0 < A →
      (∫⁻ x in {x | ENNReal.ofReal (A*ε) < distance (g b) q x},
        ENNReal.ofReal (u (b-ε^2) x * Real.log (ε^M.dim * u (b-ε^2) x))
        ∂(V (b-ε^2)).measure.μ) ≤ ENNReal.ofReal (C/A^2) := by
  intro M hc hm g a b hab hg V q u hu
  obtain ⟨C,δ,hC,hδ,H⟩ := bounds hc hm g a b hab hg V q u hu
  refine ⟨C*C,min δ (b-a),by positivity,lt_min hδ (sub_pos.mpr hab),
    min_le_right _ _, fun ε A he hd ha => ?_⟩
  have H' := H ε he 1 one_pos (by simpa using hd.trans (min_le_left _ _))
  have eqμ : (V (b-ε^2*1)).measure.μ = (V (b-ε^2)).measure.μ :=
    congrArg (fun r => (V (b-r)).measure.μ) (mul_one (ε^2))
  simp only [eqμ] at H'
  simp only [mul_one, Real.one_rpow] at H'
  obtain ⟨ht,hs,hM⟩ := H'
  rw [mul_div_assoc, ENNReal.ofReal_mul hC.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM A ha) bot_le)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  have hp := (hu.2.1 _ ht).1 x
  dsimp only
  rw [← ENNReal.ofReal_mul hC.le]
  apply ENNReal.ofReal_le_ofReal
  rcases hp.eq_or_lt with hz | hz
  · simp [← hz]
  have hl := Real.log_le_sub_one_of_pos (mul_pos (pow_pos he M.dim) hz)
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (hl.trans (by linarith [hs x])) hp


lemma entropyExterior {z C A r : ℝ} (hz : 0 ≤ z) (hs : z ≤ C)
    (hC : C ≤ A) (hA : A ≤ r) :
    A * |z * Real.log z| ≤ 2 * r^2 * z + 2 * Real.exp (-r/2) := by
  have ha := (hz.trans hs).trans hC
  have hr := ha.trans hA
  refine (mul_le_mul_of_nonneg_left (entropyControl hz hs hr) ha).trans ?_
  rw [mul_add, ← mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ hz
    calc
      A * (C + r) ≤ r * (r + r) := by gcongr <;> linarith
      _ = _ := by ring
  · have h : A ≤ 2 * Real.exp (r/2) := by linarith [Real.add_one_le_exp (r/2)]
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    ring_nf

lemma unscaledExterior {w C A d ε : ℝ} (n : ℕ) (he : 0 < ε) (hw : 0 ≤ w)
    (hs : ε^n * w ≤ C) (hC : C ≤ A) (hd : A*ε ≤ d) :
    A * |w * Real.log (ε^n*w)| ≤
      (2/ε^2) * (d^2 * w) + (2/ε^n) * Real.exp (-(d/ε)/2) := by
  have h := entropyExterior (mul_nonneg (pow_nonneg he.le n) hw) hs hC
    ((le_div_iff₀ he).mpr hd)
  rw [mul_assoc (ε^n), abs_mul, abs_of_pos (pow_pos he n)] at h
  apply (mul_le_mul_iff_right₀ (pow_pos he n)).mp
  rw [mul_left_comm (ε^n) A]
  refine h.trans_eq ?_
  field_simp
  <;> ring

open private bounded from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelData

def exponentialMass (G : RiemannianMetric M) (q : M) (μ : Measure M) (ε : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-((distance G q x).toReal/ε)/2)) ∂μ

set_option maxHeartbeats 800000 in
lemma integratedExterior (hc : Closed M) [ConnectedSpace M]
    (G : RiemannianMetric M) (q : M) (μ : Measure M) (w : M → ℝ)
    {ε A C B : ℝ} (he : 0 < ε) (hC : 0 < C) (hB : 0 < B) (ha : C ≤ A)
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ x, ε^M.dim * w x ≤ C)
    (hm : (∫⁻ x, distance G q x ^ 2 * ENNReal.ofReal (w x) ∂μ) ≤ ENNReal.ofReal (C*ε^2))
    (hv : exponentialMass G q μ ε ≤ ENNReal.ofReal (B*ε^M.dim)) :
    (∫⁻ x in {x | ENNReal.ofReal (A*ε) < distance G q x},
      ENNReal.ofReal |w x * Real.log (ε^M.dim*w x)| ∂μ) ≤
        ENNReal.ofReal ((2*C + 2*B)/A) := by
  obtain ⟨D,hD,hd⟩ := bounded hc G q
  have hA := hC.trans_le ha
  let S := {x | ENNReal.ofReal (A*ε) < distance G q x}
  let f := fun x => ENNReal.ofReal (2/ε^2) * (distance G q x ^ 2 * ENNReal.ofReal (w x))
  let j := fun x => ENNReal.ofReal (2/ε^M.dim) *
    ENNReal.ofReal (Real.exp (-((distance G q x).toReal/ε)/2))
  have hj : Measurable j := by
    have hd' : Measurable (distance G q) :=
      measurable_of_Ioi fun r => (openExterior hc G q r).measurableSet
    unfold j
    fun_prop
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hA).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hA.le,
    mul_div_cancel₀ _ hA.ne']
  refine le_trans (b := ∫⁻ x in S, f x + j x ∂μ) ?_ ?_
  · apply setLIntegral_mono' (openExterior hc G q _).measurableSet
    intro x hx
    have hfin := (lt_of_le_of_lt (hd x) hD).ne
    have hr : A*ε ≤ (distance G q x).toReal := by
      simpa [ENNReal.toReal_ofReal (mul_pos hA he).le] using ENNReal.toReal_mono hfin (le_of_lt hx)
    dsimp only [f,j]
    rw [← ENNReal.ofReal_mul hA.le]
    refine (ENNReal.ofReal_le_ofReal (unscaledExterior M.dim he (hw x) (hs x) ha hr)).trans_eq ?_
    have hwx := hw x
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_mul (by positivity)]
  · refine (setLIntegral_le_lintegral S (fun x => f x + j x)).trans ?_
    rw [lintegral_add_right _ hj, ENNReal.ofReal_add (by positivity) (by positivity)]
    apply add_le_add
    · unfold f
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_of_nonneg_left hm bot_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · unfold j
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_of_nonneg_left hv bot_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

def volumeBound : Prop := ForKernels fun {M g} V a b q _ =>
  ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε^2 ≤ b-a →
    exponentialMass (g b) q (V (b-ε^2)).measure.μ ε ≤ ENNReal.ofReal (B*ε^M.dim)

theorem tails_of_volume (hv : volumeBound) : tailsType := by
  intro M hc hm g a b hab hg V q u hu
  obtain ⟨B,hB,hv'⟩ := hv hc hm g a b hab hg V q u hu
  obtain ⟨v,_,_,uniq,_,C,δ,hC,hδ,h⟩ := (existsUnique hc hm g a b hab hg).2 V q
  refine ⟨min δ (b-a),lt_min hδ (sub_pos.mpr hab),min_le_right _ _,fun η hη => ?_⟩
  let A := max C ((2*C + 2*B)/η)
  have ha : C ≤ A := le_max_left _ _
  have hp := hC.trans_le ha
  refine ⟨A,hp,fun ε he hd => ?_⟩
  obtain ⟨heδ,heb⟩ := le_min_iff.mp hd
  have ht : b-ε^2 ∈ Ico a b := ⟨by linarith, sub_lt_self _ (by positivity)⟩
  obtain ⟨hs,hmom⟩ := h _ ht (by rwa [sub_sub_cancel])
  rw [sub_sub_cancel] at hs hmom
  have hn := (hu.2.1 _ ht).1
  rw [uniq u hu ht] at hn ⊢
  refine (integratedExterior hc (g b) q _ _ he hC hB ha hn ?_ hmom (hv' ε he heb)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro x
    refine (mul_le_mul_of_nonneg_left (hs x) (pow_nonneg he.le M.dim)).trans_eq ?_
    rw [mul_left_comm]
    have eq := scalePower M.dim he zero_lt_one
    simp only [mul_one, Real.one_rpow] at eq
    rw [eq,mul_one]
  · rw [div_le_iff₀ hp,mul_comm η A]
    exact (div_le_iff₀ hη).mp (le_max_right _ _)


def ballGrowth : Prop := ForKernels fun {M g} V a b q _ =>
  ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc a b, ∀ r : ℝ, 0 < r →
    (V t).measure.μ {x | (distance (g b) q x).toReal < r} ≤ ENNReal.ofReal (D*r^M.dim)

set_option maxHeartbeats 800000 in
theorem volume_of_balls (hgrowth : ballGrowth) : volumeBound := by
  intro M hc hm g a b hab hg V q u hu
  obtain ⟨D,hD,h⟩ := hgrowth hc hm g a b hab hg V q u hu
  let F := fun k : ℕ => (k:ℝ)^M.dim * Real.exp (-(1/2:ℝ) * k)
  have hF : Summable F := Real.summable_pow_mul_exp_neg_nat_mul _ (by norm_num)
  have hp : ∀ k, 0 ≤ F k := fun k => by unfold F; positivity
  have hp' : 0 < ∑' k, F k := hF.tsum_pos hp 1 (by unfold F; positivity)
  refine ⟨D * Real.exp (1/2) * ∑' k, F k, by positivity, fun ε he heb => ?_⟩
  let μ := (V (b-ε^2)).measure.μ
  let d := fun x => (distance (g b) q x).toReal
  let S := fun k : ℕ => {x | (k:ℝ)-1 ≤ d x/ε ∧ d x/ε < k}
  have hS : (⋃ k, S k) = univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨⌊d x/ε⌋₊ + 1, ?_⟩
    change ((↑(⌊d x/ε⌋₊ + 1) : ℝ)-1 ≤ d x/ε ∧ d x/ε < ↑(⌊d x/ε⌋₊ + 1))
    push_cast
    rw [add_sub_cancel_right]
    exact ⟨Nat.floor_le (div_nonneg ENNReal.toReal_nonneg he.le), Nat.lt_floor_add_one _⟩
  let f := fun x => ENNReal.ofReal (Real.exp (-(d x/ε)/2))
  change (∫⁻ x, f x ∂μ) ≤ _
  rw [← setLIntegral_univ, ← hS, mul_right_comm _ (∑' k, F k),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_tsum_of_nonneg hp hF,
    ← ENNReal.tsum_mul_left]
  refine (lintegral_iUnion_le S f).trans (ENNReal.tsum_le_tsum fun k => ?_)
  by_cases hk : k = 0
  · subst k
    have hempty : S 0 = ∅ := by
      ext x
      have hx : 0 ≤ d x / ε := div_nonneg ENNReal.toReal_nonneg he.le
      simp [S,not_lt.mpr hx]
    simp [hempty]
  have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hμ : μ (S k) ≤ ENNReal.ofReal (D*((k:ℝ)*ε)^M.dim) := by
    refine (measure_mono ?_).trans (h (b-ε^2) ⟨by linarith,sub_le_self _ (sq_nonneg _)⟩
      _ (mul_pos hk' he))
    exact fun x hx => (div_lt_iff₀ he).mp hx.2
  let c := Real.exp (1/2 - (k:ℝ)/2)
  refine (setLIntegral_mono (measurable_const (a := ENNReal.ofReal c)) ?_).trans ?_
  · intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hx.1]))
  · rw [setLIntegral_const]
    refine (mul_le_mul_of_nonneg_left hμ bot_le).trans_eq ?_
    unfold c F
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      sub_eq_add_neg,Real.exp_add, show -(1/2:ℝ) * k = -((k:ℝ)/2) by ring,mul_pow]
    ring

theorem tails_of_balls (h : ballGrowth) : tailsType := tails_of_volume (volume_of_balls h)

open KernelInterior.Coordinates

lemma metricCS (G : RiemannianMetric M) (x : M) (u v : Tangent M x) :
    |G.g x u v| ≤ Real.sqrt (G.g x u u) * Real.sqrt (G.g x v v) := by
  have nn (w : Tangent M x) : 0 ≤ G.g x w w := by
    by_cases h : w = 0
    · simp [h]
    exact (G.positive _ _ h).le
  by_cases hv : v = 0
  · simp [hv]
  rw [← Real.sqrt_mul (nn _), Real.le_sqrt (abs_nonneg _) (mul_nonneg (nn _) (nn _)), sq_abs]
  apply le_of_mul_le_mul_left _ (G.positive _ _ hv)
  have h := nn ((G.g x v v) • u - (G.g x u v) • v)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, G.symm x v u] at h
  linarith

set_option maxHeartbeats 800000 in
lemma scalarDistance (hc : Closed M) (G : RiemannianMetric M) (f : M → ℝ)
    (hf : ScalarOn M univ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : M, ENNReal.ofReal |f y - f x| ≤
      ENNReal.ofReal C * distance G x y := by
  letI := hc.1
  have hgr := gradient_smooth G hf
  have hcont := (cont (G.smooth univ isOpen_univ _ _ hgr hgr)).sqrt
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C,hC,fun x y => ?_⟩
  unfold distance
  simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun hx => le_iInf fun hy => ?_
  let p := f ∘ γ
  have hp : ContDiffOn ℝ 1 p (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (hf.of_le (by simp)).comp hγ (mapsTo_univ _ _)
  have h := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hp zero_le_one
  rw [show f y = p 1 by simp [p,hy], show f x = p 0 by simp [p,hx], ← Real.enorm_eq_ofReal_abs]
  refine h.trans ?_
  unfold length Geometry.unitInterval
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have he : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p (Icc 0 1) t =
      (mfderiv M.model 𝓘(ℝ, ℝ) f (γ t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) M.model γ (Icc 0 1) t) := by
    apply mfderiv_comp_mfderivWithin
    · exact (contMDiffOn_univ.mp hf).mdifferentiable (by simp) _
    · exact hγ.mdifferentiableOn one_ne_zero t ht
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one _ ht
  have hd : derivWithin p (Icc 0 1) t = d f (γ t) (velocity γ Geometry.unitInterval t) := by
    rw [← fderivWithin_derivWithin]
    rw [mfderivWithin_eq_fderivWithin] at he
    exact DFunLike.congr_fun he (1 : ℝ)
  rw [hd, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC.le, ← gradPair G]
  apply ENNReal.ofReal_le_ofReal
  refine (metricCS G _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact (le_abs_self _).trans ((hB (γ t) (mem_univ _)).trans (le_max_left _ _))


lemma scalarBound (hc : Closed M) [ConnectedSpace M] (G : RiemannianMetric M)
    (q : M) (f : M → ℝ) (hf : ScalarOn M univ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : M, |f y - f q| ≤ C * (distance G q y).toReal := by
  obtain ⟨D,hD,hd⟩ := bounded hc G q
  obtain ⟨C,hC,h⟩ := scalarDistance hc G f hf
  refine ⟨C,hC,fun y => ?_⟩
  have hfin := (lt_of_le_of_lt (hd y) hD).ne
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC.le] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (h q y)

lemma distanceNeighborhood (hc : Closed M) [ConnectedSpace M] (G : RiemannianMetric M)
    (q : M) {U : Set M} (hU : U ∈ 𝓝 q) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : M, (distance G q y).toReal < r → y ∈ U := by
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) q).mem_iff.mp hU
  obtain ⟨C,hC,h⟩ := scalarBound hc G q b b.contMDiff.contMDiffOn
  refine ⟨1/C,by positivity,fun y hy => hb (subset_tsupport _ ?_)⟩
  intro hz
  have H := h y
  change b y = 0 at hz
  rw [hz,b.eq_one,zero_sub,abs_neg,abs_one] at H
  exact ((lt_div_iff₀' hC).mp hy).not_ge H

lemma chartControl (hc : Closed M) [ConnectedSpace M] (G : RiemannianMetric M)
    (q : M) {K : Set M} (hK : K ∈ 𝓝 q) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ y : M, (distance G q y).toReal < δ →
      y ∈ K ∧ dist (Sobolev.chart q y) (Sobolev.chart q q) ≤ C * (distance G q y).toReal := by
  obtain ⟨b,_,_⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) q).mem_iff.mp hK
  obtain ⟨δ,hδ,hd⟩ := distanceNeighborhood hc G q (inter_mem hK b.eventuallyEq_one)
  let z (x : M) := extChartAt M.model q x - extChartAt M.model q q
  have hz : ContMDiffOn M.model 𝓘(ℝ,Model M) ∞ z
      (chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) q).source :=
    contMDiffOn_extChartAt.sub contMDiffOn_const
  have hs (i : Fin M.dim) : ScalarOn M univ (fun x => b x * z x i) :=
    (b.contMDiff_smul ((ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hz)).contMDiffOn
  choose L hL h using fun i => scalarBound hc G q _ (hs i)
  obtain ⟨B,hB⟩ := (Set.finite_range L).bddAbove
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C,δ,hC,hδ,fun y hy => ⟨(hd y hy).1,?_⟩⟩
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg)).mpr
  intro i
  have he : b y = 1 := (hd y hy).2
  have hq : z q = 0 := sub_self _
  have hi := h i y
  rw [he,one_mul,hq,Pi.zero_apply,mul_zero,sub_zero] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right ((hB (mem_range_self i)).trans (le_max_left _ _))
    ENNReal.toReal_nonneg)


open Sobolev.Scale

variable {g : ℝ → RiemannianMetric M} {a b : ℝ}

lemma volumeControl (hc : Closed M) (V : ∀ t, Volume (g t))
    (hg : SmoothMetrics g (Icc a b)) :
    ∃ R W : ℝ, 0 < R ∧ 0 < W ∧ ∀ t ∈ Icc a b,
      (∀ x, ratio (g t) (g b) x ≤ R) ∧ (V t).measure.μ univ ≤ ENNReal.ofReal W := by
  letI := hc.1
  letI := Heat.Spectrum.finiteDensity hc (V b).measure
  have hj := ratioJoint V hg b
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hj.continuousOn
  let R := max B 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let W := ((V b).measure.μ univ).toReal * R + 1
  have hW : 0 < W := by unfold W; positivity
  refine ⟨R,W,hR,hW,fun t ht => ?_⟩
  have hr (x : M) : ratio (g t) (g b) x ≤ R :=
    (le_abs_self _).trans ((hB (t,x) ⟨ht,mem_univ _⟩).trans (le_max_left _ _))
  refine ⟨hr,?_⟩
  have hrt := cont (slice hj ht)
  have h := changeVolume hc (V t) (V b) (continuous_const (y := (1:ℝ))) hrt
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
  letI := Heat.Spectrum.finiteDensity hc (V t).measure
  rw [← ENNReal.ofReal_toReal (measure_ne_top (V t).measure.μ univ)]
  apply ENNReal.ofReal_le_ofReal
  change ((V t).measure.μ).real univ ≤ W
  rw [h]
  refine (integral_mono (cint hc (V b) hrt) (integrable_const R) hr).trans ?_
  rw [integral_const, smul_eq_mul]
  exact le_add_of_nonneg_right zero_le_one

lemma rhoControl (V : ∀ t, Volume (g t)) (q : M) {K : Set M} (hK : IsCompact K)
    (hs : K ⊆ (Sobolev.chart q).source) {R : ℝ} (hR : 0 < R)
    (hr : ∀ t ∈ Icc a b, ∀ x, ratio (g t) (g b) x ≤ R) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc a b, ∀ x ∈ K, Sobolev.rho (V t).density q x ≤ L := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((rho_smooth (V b).density q).continuousOn.mono hs)
  refine ⟨R * max B 1,by positivity,fun t ht x hx => ?_⟩
  have hp := rho_pos (V b).density q (hs hx)
  have h := (div_le_iff₀ hp).mp ((rhoRatio (V t) (V b) q (hs hx)).trans_le (hr t ht x))
  exact h.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((hB x hx).trans (le_max_left _ _))) hR.le)


lemma chartMeasure (hc : Closed M) {G : RiemannianMetric M} (V : Volume G)
    (q : M) {K S : Set M} (hK : IsCompact K) (hs : K ⊆ (Sobolev.chart q).source)
    {L r : ℝ} (hr : 0 < r) (hL : ∀ x ∈ K, Sobolev.rho V.density q x ≤ L)
    (hS : ∀ x ∈ S, x ∈ K ∧ dist (Sobolev.chart q x) (Sobolev.chart q q) < r) :
    V.measure.μ S ≤ ENNReal.ofReal L * (ENNReal.ofReal (r ^ M.dim) *
      volume (Metric.ball (0 : Model M) 1)) := by
  let c := openChart hc q
  let W := c '' K ∩ Metric.ball (c q) r
  have hW : MeasurableSet W :=
    (hK.image_of_continuousOn (c.continuousOn.mono hs)).measurableSet.inter measurableSet_ball
  have ht : W ⊆ c.target := fun _ hy => by
    obtain ⟨x,hx,rfl⟩ := hy.1
    exact c.map_source (hs hx)
  have hm := c.continuousOn.aemeasurable (μ := V.measure.μ) c.open_source.measurableSet
  have he : Measure.map c (V.measure.μ.restrict c.source) =
      (volume.restrict c.target).withDensity
        (fun y => ENNReal.ofReal (Sobolev.rho V.density q (c.symm y))) := V.measure.formula q
  refine le_trans (b := Measure.map c (V.measure.μ.restrict c.source) W) ?_ ?_
  · rw [Measure.map_apply_of_aemeasurable hm hW,Measure.restrict_apply' c.open_source.measurableSet]
    exact measure_mono fun x hx => ⟨⟨mem_image_of_mem c (hS x hx).1,(hS x hx).2⟩,hs (hS x hx).1⟩
  rw [he,withDensity_apply _ hW,Measure.restrict_restrict hW,inter_eq_left.mpr ht]
  refine le_trans (b := ∫⁻ _ in W, ENNReal.ofReal L) ?_ ?_
  · apply setLIntegral_mono' hW
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy.1
    rw [c.left_inv (hs hx)]
    exact ENNReal.ofReal_le_ofReal (hL x hx)
  rw [setLIntegral_const]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine (measure_mono (show W ⊆ Metric.ball (c q) r from inter_subset_right)).trans_eq ?_
  simpa [Sobolev.X, Model, Module.finrank_pi] using
    Measure.addHaar_ball_of_pos volume (c q) hr

theorem growth : ballGrowth := by
  intro M hc hm g a b hab hg V q u hu
  letI := hc.1
  obtain ⟨K,hK,hq,hs⟩ := exists_compact_subset (openChart hc q).open_source
    (show q ∈ (openChart hc q).source from mem_extChartAt_source q)
  obtain ⟨C,δ,hC,hδ,hd⟩ := chartControl hc (g b) q (mem_interior_iff_mem_nhds.mp hq)
  obtain ⟨R,W,hR,hW,h⟩ := volumeControl hc V hg.1
  obtain ⟨L,hL,hρ⟩ := rhoControl V q hK hs hR (fun t ht => (h t ht).1)
  let U := volume (Metric.ball (0 : Model M) 1)
  have hu' : U ≠ ⊤ := measure_ball_lt_top.ne
  let D := L * C ^ M.dim * U.toReal
  refine ⟨max D (W/δ^M.dim),lt_of_lt_of_le (by positivity : 0 < W/δ^M.dim)
    (le_max_right _ _),fun t ht r hr => ?_⟩
  rcases le_total r δ with hsmall | hlarge
  · have hi (x : M) (hx : (distance (g b) q x).toReal < r) :
        x ∈ K ∧ dist (Sobolev.chart q x) (Sobolev.chart q q) < C*r := by
      obtain ⟨h₁,h₂⟩ := hd x (hx.trans_le hsmall)
      exact ⟨h₁,h₂.trans_lt (mul_lt_mul_of_pos_left hx hC)⟩
    refine (chartMeasure hc (V t) q hK hs (mul_pos hC hr) (hρ t ht) hi).trans ?_
    change ENNReal.ofReal L * (ENNReal.ofReal ((C*r)^M.dim) * U) ≤ _
    rw [← ENNReal.ofReal_toReal hu', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hL.le]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (b := D*r^M.dim) ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    unfold D
    rw [mul_pow]
    exact le_of_eq (by ring)
  · refine (measure_mono (subset_univ _)).trans ((h t ht).2.trans (ENNReal.ofReal_le_ofReal ?_))
    calc
      W = W/δ^M.dim * δ^M.dim := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ W/δ^M.dim * r^M.dim := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem tails : tailsType := tails_of_balls growth


def outside (G : RiemannianMetric M) (q : M) (A ε : ℝ) :=
  {x | ENNReal.ofReal (A*ε) < distance G q x}

def entropyTerm (b : ℝ) (u : ℝ → M → ℝ) (ε : ℝ) (x : M) :=
  u (b-ε^2) x * Real.log (ε^M.dim * u (b-ε^2) x)

lemma coreBound (hc : Closed M) (hm : ConnectedSpace M) (hab : a < b)
    (hg : IsFlow g (Icc a b)) {V : ∀ t, Volume (g t)} {q : M} {u : ℝ → M → ℝ}
    (hu : Kernel V a b q u) {A : ℝ} (hA : 0 < A) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∫⁻ x in (outside (g b) q A ε)ᶜ, ENNReal.ofReal |entropyTerm b u ε x|
        ∂(V (b-ε^2)).measure.μ) ≤ ENNReal.ofReal L := by
  obtain ⟨D,hD,hd⟩ := growth hc hm g a b hab hg V q u hu
  obtain ⟨C,δ,hC,hδ,h⟩ := bounds hc hm g a b hab hg V q u hu
  refine ⟨(C*C+1) * (D*(A+1)^M.dim),by positivity,?_⟩
  have htend : Tendsto (fun ε : ℝ => ε^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).pow 2)
  filter_upwards [self_mem_nhdsWithin,htend.eventually (gt_mem_nhds hδ)] with ε he hε
  change 0 < ε at he
  have ht := (h ε he 1 one_pos (by simpa using hε.le)).1
  have hs := (h ε he 1 one_pos (by simpa using hε.le)).2.1
  simp only [mul_one,Real.one_rpow] at ht hs
  have hv := hd _ (Ico_subset_Icc_self ht) ((A+1)*ε) (by positivity)
  let S := (outside (g b) q A ε)ᶜ
  have hsub : S ⊆ {x | (distance (g b) q x).toReal < (A+1)*ε} := by
    intro x hx
    have hle : distance (g b) q x ≤ ENNReal.ofReal (A*ε) := le_of_not_gt hx
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (mul_pos hA he).le] at h'
    exact h'.trans_lt (by nlinarith)
  refine le_trans (b := ∫⁻ _ in S, ENNReal.ofReal ((C*C+1)/ε^M.dim)
    ∂(V (b-ε^2)).measure.μ) ?_ ?_
  · apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    have hn := (hu.2.1 _ ht).1 x
    have hb := entropyControl (mul_nonneg (pow_nonneg he.le _) hn) (hs x) (le_refl (0:ℝ))
    rw [mul_assoc (ε^M.dim), abs_mul,abs_of_pos (pow_pos he _),add_zero,neg_zero,Real.exp_zero] at hb
    apply (le_div_iff₀' (pow_pos he _)).mpr
    exact hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hs x) hC.le) _)
  rw [setLIntegral_const]
  refine (mul_le_mul_of_nonneg_left ((measure_mono hsub).trans hv) bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),mul_pow]
  congr 1
  field_simp

lemma testNearPole (hc : Closed M) [ConnectedSpace M] (G : RiemannianMetric M)
    (hab : a < b) (q : M) {h : ℝ → M → ℝ} (hh : Joint (Icc a b) h)
    {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ (outside G q A ε)ᶜ, |h (b-ε^2) x - h b q| < η := by
  have hlim := hh.continuousOn (b,q) ⟨right_mem_Icc.mpr hab.le,mem_univ _⟩
  have he := hlim.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hη)
  rw [nhdsWithin_prod_eq,nhdsWithin_univ] at he
  obtain ⟨U,hU,W,hW,hsub⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨r,hr,hd⟩ := distanceNeighborhood hc G q hW
  have ht : Tendsto (fun ε : ℝ => b-ε^2) (𝓝[>] 0) (𝓝[Icc a b] b) := by
    have h0 : Tendsto (fun ε : ℝ => b-ε^2) (𝓝[>] 0) (𝓝 b) := by
      simpa using (show ContinuousAt (fun ε : ℝ => b-ε^2) 0 by fun_prop).continuousWithinAt
        (s := Ioi 0) |>.tendsto
    refine tendsto_nhdsWithin_iff.mpr ⟨h0,?_⟩
    filter_upwards [h0.eventually (lt_mem_nhds hab)] with ε hε
    exact ⟨hε.le,sub_le_self _ (sq_nonneg _)⟩
  filter_upwards [self_mem_nhdsWithin, ht hU, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos hr hA))] with ε he hε hsmall x hx
  have hle : distance G q x ≤ ENNReal.ofReal (A*ε) := le_of_not_gt hx
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (mul_pos hA (show 0 < ε from he)).le] at h'
  have hw := hd x (h'.trans_lt ((lt_div_iff₀' hA).mp hsmall))
  exact (Real.dist_eq _ _).symm ▸ (show dist (h (b-ε^2) x) (h b q) < η from
    hsub (show (b-ε^2,x) ∈ U ×ˢ W from ⟨hε,hw⟩))


lemma productError {μ : Measure M} {S : Set M} (hS : MeasurableSet S)
    {f k : M → ℝ} {C η : ℝ} (hc : 0 < C) (hη : 0 < η)
    (hf : ∀ x ∈ S, |f x| ≤ C) (hk : (∫⁻ x in S, ENNReal.ofReal |k x| ∂μ) ≤
      ENNReal.ofReal (η/C)) :
    (∫⁻ x in S, ‖f x * k x‖ₑ ∂μ) ≤ ENNReal.ofReal η := by
  refine le_trans (b := ENNReal.ofReal C * ∫⁻ x in S, ENNReal.ofReal |k x| ∂μ) ?_ ?_
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' hS
    intro x hx
    rw [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hf x hx)) bot_le
  refine (mul_le_mul_of_nonneg_left hk bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc.le,mul_div_cancel₀ _ hc.ne']

set_option maxHeartbeats 800000 in
theorem entropyError (hc : Closed M) (hm : ConnectedSpace M) (hab : a < b)
    (hg : IsFlow g (Icc a b)) {V : ∀ t, Volume (g t)} {q : M} {u h : ℝ → M → ℝ}
    (hu : Kernel V a b q u) (hh : Joint (Icc a b) h) :
    Tendsto (fun ε : ℝ => ∫ x, (h (b-ε^2) x - h b q) * entropyTerm b u ε x
      ∂(V (b-ε^2)).measure.μ) (𝓝[>] 0) (𝓝 0) := by
  letI := hc.1
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hh.continuousOn.sub (continuousOn_const (c := h b q)))
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ,hδ,hδ',htail⟩ := tails hc hm g a b hab hg V q u hu
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨A,hA,hout⟩ := htail (η/3/C) (by positivity)
  obtain ⟨L,hL,hin⟩ := coreBound hc hm hab hg hu hA
  have hnear := testNearPole hc (g b) hab q hh hA (by positivity : 0 < η/3/L)
  have htend : Tendsto (fun ε : ℝ => ε^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).pow 2)
  filter_upwards [self_mem_nhdsWithin,htend.eventually (gt_mem_nhds hδ),hin,hnear]
    with ε he hε hcore hsmall
  change ε^2 < δ at hε
  have ht : b-ε^2 ∈ Icc a b := ⟨by linarith,sub_le_self _ (sq_nonneg _)⟩
  have hS : MeasurableSet (outside (g b) q A ε) := (openExterior hc _ _ _).measurableSet
  let f := fun x => h (b-ε^2) x - h b q
  have h₁ := productError (f := f) (k := entropyTerm b u ε) hS hC
    (by positivity : 0 < η/3)
    (fun x _ => (hB (b-ε^2,x) ⟨ht,mem_univ _⟩).trans (le_max_left _ _)) (hout ε he hε.le)
  have h₂ := productError (f := f) (k := entropyTerm b u ε) (μ := (V (b-ε^2)).measure.μ)
    hS.compl (by positivity : 0 < η/3/L) (by positivity : 0 < η/3)
    (fun x hx => (hsmall x hx).le) (by rwa [show η/3/(η/3/L) = L by field_simp])
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (b := η/3+η/3) ?_ (by linarith)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ η/3+η/3)).mp
  rw [← Real.enorm_eq_ofReal_abs, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_add_compl _ hS]
  exact add_le_add h₁ h₂

/-- The scalar integral that remains after concentration of the weight. -/
def scalarLimit : Prop := ForKernels fun {M _} V _ b _ u =>
  Tendsto (fun ε : ℝ => ∫ x, entropyTerm b u ε x ∂(V (b-ε^2)).measure.μ)
    (𝓝[>] 0) (𝓝 (-((M.dim:ℝ)/2 * (Real.log (4*Real.pi) + 1))))

theorem limit_of_scalar (hs : scalarLimit) : limitType := by
  intro M hc hm g a b hab hg V q u hu h hh
  obtain ⟨v,_,hn,uniq,_⟩ := (existsUnique hc hm g a b hab hg).2 V q
  have hlim := (entropyError hc hm hab hg hu hh.1).add
    (((hs hc hm g a b hab hg V q u hu).const_mul (h b q)).add_const
      ((M.dim:ℝ)/2 * h b q * (Real.log (4*Real.pi)+1)))
  have he : Tendsto (fun ε : ℝ => weighted V b q u h (ε^2)) (𝓝[>] 0) (𝓝 0) := by
    convert hlim.congr' ?_ using 2
    · ring
    have htend : Tendsto (fun ε : ℝ => ε^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).pow 2)
    filter_upwards [self_mem_nhdsWithin,htend.eventually (gt_mem_nhds (sub_pos.mpr hab))] with ε he hε
    change 0 < ε at he
    change ε^2 < b-a at hε
    have ht : b-ε^2 ∈ Ico a b := ⟨by linarith,sub_lt_self _ (by positivity)⟩
    have hp (x : M) : ε^M.dim * u (b-ε^2) x ≠ 0 := by
      rw [uniq u hu ht]
      exact (mul_pos (pow_pos he _) ((hn _ ht).2.1 x)).ne'
    have hcu := cont (slice hu.1.1 ht)
    have hch := cont (slice hh.1 (Ico_subset_Icc_self ht))
    have hct : Continuous (entropyTerm b u ε) :=
      hcu.mul ((continuous_const.mul hcu).log hp)
    have hi := cint hc (V (b-ε^2)) hct
    simp only [Pi.add_apply,weighted_scaled hc hm hab hg hu hh he ht,
      sub_mul, mul_assoc]
    rw [integral_sub (f := fun x => h (b-ε^2) x * entropyTerm b u ε x)
      (g := fun x => h b q * entropyTerm b u ε x)
      (cint hc _ (hch.mul hct)) (hi.const_mul _),integral_const_mul]
    unfold entropyTerm
    ring
  have hsq : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with τ hτ using Real.sqrt_pos.mpr hτ
  refine (he.comp hsq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  simp only [Function.comp_apply,Real.sq_sqrt (show 0 < τ from hτ).le]


section Gaussian
variable {n : ℕ}

def energy (x : E n) : ℝ := ‖x‖^2/4
def bell (t : ℝ) (x : E n) : ℝ := Real.exp (-t * energy x)
def normalizer (n : ℕ) : ℝ := (4*Real.pi)^((n:ℝ)/2)

lemma normalizer_pos (n : ℕ) : 0 < normalizer n := by unfold normalizer; positivity

lemma bellIntegral (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ x : E n, bell t x) = normalizer n * t ^ (-((n:ℝ)/2)) := by
  have eq : bell t (n := n) = fun x : E n => Real.exp (-(t/4)*‖x‖^2) := by
    funext x
    unfold bell energy
    congr 1
    ring
  rw [eq,GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    show Real.pi / (t/4) = 4*Real.pi/t by ring, Real.div_rpow (by positivity) ht.le,
    Real.rpow_neg ht.le,div_eq_mul_inv]
  simp [E,normalizer]

lemma bellIntegrable (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (bell (n := n) t) volume := by
  apply Integrable.of_integral_ne_zero
  rw [bellIntegral n ht]
  exact (mul_pos (normalizer_pos n) (Real.rpow_pos_of_pos ht _)).ne'

set_option maxHeartbeats 800000 in
lemma bellMoment (n : ℕ) :
    Integrable (fun x : E n => bell 1 x * energy x) volume ∧
    (∫ x : E n, bell 1 x * energy x) = normalizer n * ((n:ℝ)/2) := by
  let F' := fun t (x : E n) => -(bell t x * energy x)
  have hd (x : E n) (t : ℝ) : HasDerivAt (fun s => bell s x) (F' t x) t := by
    simpa [F',bell] using ((hasDerivAt_id' t).neg.mul_const (energy x)).exp
  have hb (x : E n) (t : ℝ) (ht : t ∈ Ioi (1/2 : ℝ)) :
      ‖F' t x‖ ≤ 4 * bell (1/4) x := by
    have hp : 0 ≤ energy x := by unfold energy; positivity
    change 1/2 < t at ht
    unfold F' bell
    rw [norm_neg,Real.norm_of_nonneg (by positivity)]
    have h : energy x ≤ 4 * Real.exp ((t-1/4)*energy x) := by
      nlinarith [Real.add_one_le_exp ((t-1/4)*energy x)]
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add]
    ring_nf
  obtain ⟨hi,hh⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => bell (n := n) t) (F' := F') (Ioi_mem_nhds (by norm_num : (1/2:ℝ) < 1))
    (Eventually.of_forall fun t => by unfold bell energy; fun_prop)
    (bellIntegrable n one_pos) (by unfold F' bell energy; fun_prop)
    (ae_of_all _ hb) ((bellIntegrable n (show (0:ℝ) < 1/4 by norm_num)).const_mul 4)
    (ae_of_all _ fun x t _ => hd x t)
  have hr := ((hasDerivAt_id' (1:ℝ)).rpow_const (p := -((n:ℝ)/2))
    (Or.inl one_ne_zero)).const_mul (normalizer n)
  have he := hh.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with t ht using bellIntegral n ht))
  simp only [F',integral_neg,Real.one_rpow,one_mul,mul_one,mul_neg,neg_inj] at he
  exact ⟨by simpa [F'] using hi.neg,he⟩


lemma gaussian_one (x : E n) : gaussian (1,x) = (normalizer n)⁻¹ * bell 1 x := by
  unfold gaussian normalizer bell energy
  rw [mul_one, neg_div, Real.rpow_neg (by positivity)]
  congr 2
  ring

lemma gaussian_log (x : E n) :
    Real.log (gaussian (1,x)) = -((n:ℝ)/2 * Real.log (4*Real.pi)) - energy x := by
  rw [gaussian_one,bell,Real.log_mul (inv_ne_zero (normalizer_pos n).ne')
    (Real.exp_pos _).ne',Real.log_inv]
  unfold normalizer
  rw [Real.log_rpow (by positivity),Real.log_exp]
  ring

lemma gaussian_mass (n : ℕ) :
    Integrable (fun x : E n => gaussian (1,x)) volume ∧
    (∫ x : E n, gaussian (1,x)) = 1 := by
  simp_rw [gaussian_one]
  refine ⟨(bellIntegrable n one_pos).const_mul _,?_⟩
  rw [integral_const_mul,bellIntegral n one_pos,Real.one_rpow,mul_one,
    inv_mul_cancel₀ (normalizer_pos n).ne']

lemma gaussian_moment (n : ℕ) :
    Integrable (fun x : E n => gaussian (1,x) * energy x) volume ∧
    (∫ x : E n, gaussian (1,x) * energy x) = (n:ℝ)/2 := by
  simp_rw [gaussian_one,mul_assoc]
  refine ⟨(bellMoment n).1.const_mul _,?_⟩
  rw [integral_const_mul,(bellMoment n).2,← mul_assoc,inv_mul_cancel₀ (normalizer_pos n).ne',one_mul]

def gaussianEntropy (x : E n) := gaussian (1,x) * Real.log (gaussian (1,x))

theorem gaussian_entropy (n : ℕ) :
    Integrable (gaussianEntropy (n := n)) volume ∧
    (∫ x : E n, gaussianEntropy x) = -((n:ℝ)/2 * (Real.log (4*Real.pi)+1)) := by
  unfold gaussianEntropy
  simp_rw [gaussian_log,mul_sub]
  have hi := (gaussian_mass n).1.mul_const (-((n:ℝ)/2 * Real.log (4*Real.pi)))
  refine ⟨hi.sub (gaussian_moment n).1,?_⟩
  rw [integral_sub hi (gaussian_moment n).1,integral_mul_const,
    (gaussian_mass n).2,(gaussian_moment n).2]
  ring

end Gaussian

/-- A coordinate window large enough to contain the metric core.
The choice may depend on both the core radius and the Euclidean radius. -/
def localEntropy : Prop := ForKernels fun {M g} V _ b q u =>
  ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop, ∃ S : ℝ → Set M,
    (∀ᶠ ε in 𝓝[>] (0:ℝ), MeasurableSet (S ε) ∧ (S ε)ᶜ ⊆ outside (g b) q A ε) ∧
    Tendsto (fun ε => ∫ x in S ε, entropyTerm b u ε x ∂(V (b-ε^2)).measure.μ)
      (𝓝[>] 0) (𝓝 (∫ x in Metric.closedBall (0 : E M.dim) k, gaussianEntropy x))

lemma gaussianExhaust (n : ℕ) :
    Tendsto (fun k : ℕ => ∫ x in Metric.closedBall (0 : E n) k, gaussianEntropy x)
      atTop (𝓝 (-((n:ℝ)/2 * (Real.log (4*Real.pi)+1)))) := by
  have h := tendsto_setIntegral_of_monotone
    (s := fun k : ℕ => Metric.closedBall (0 : E n) k)
    (fun _ => measurableSet_closedBall) (fun _ _ h => Metric.closedBall_subset_closedBall
      (Nat.cast_le.mpr h)) (gaussian_entropy n).1.integrableOn
  rwa [Metric.iUnion_closedBall_nat,setIntegral_univ,(gaussian_entropy n).2] at h

lemma integralError {μ : Measure M} {S T : Set M} {f : M → ℝ} {η : ℝ}
    (hf : Integrable f μ) (hS : MeasurableSet S) (hT : Sᶜ ⊆ T) (hη : 0 ≤ η)
    (ht : (∫⁻ x in T, ENNReal.ofReal |f x| ∂μ) ≤ ENNReal.ofReal η) :
    dist (∫ x, f x ∂μ) (∫ x in S, f x ∂μ) ≤ η := by
  rw [← integral_add_compl hS hf, Real.dist_eq, add_sub_cancel_left,
    ← ENNReal.ofReal_le_ofReal_iff hη, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp_rw [Real.enorm_eq_ofReal_abs]
  exact (lintegral_mono_set hT).trans ht

theorem scalar_of_local (hl : localEntropy) : scalarLimit := by
  intro M hc hm g a b hab hg V q u hu
  obtain ⟨δ,hδ,hδ',htail⟩ := tails hc hm g a b hab hg V q u hu
  obtain ⟨v,_,hn,uniq,_⟩ := (existsUnique hc hm g a b hab hg).2 V q
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hpos : 0 < η/3 := by positivity
  obtain ⟨A,hA,hout⟩ := htail (η/3) hpos
  obtain ⟨k,⟨S,hS,hs⟩,hk⟩ := ((hl hc hm g a b hab hg V q u hu A hA).and
    (Metric.tendsto_nhds.mp (gaussianExhaust M.dim) _ hpos)).exists
  have htend : Tendsto (fun ε : ℝ => ε^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).pow 2)
  filter_upwards [self_mem_nhdsWithin, htend.eventually (gt_mem_nhds hδ),hS,
    Metric.tendsto_nhds.mp hs _ hpos] with ε he hε hsub hclose
  change 0 < ε at he
  change ε^2 < δ at hε
  have ht : b-ε^2 ∈ Ico a b := ⟨by linarith,sub_lt_self _ (by positivity)⟩
  have hp (x : M) : ε^M.dim * u (b-ε^2) x ≠ 0 := by
    rw [uniq u hu ht]
    exact (mul_pos (pow_pos he _) ((hn _ ht).2.1 x)).ne'
  have hcu := cont (slice hu.1.1 ht)
  have hi : Integrable (entropyTerm b u ε) (V (b-ε^2)).measure.μ :=
    cint hc _ (hcu.mul ((continuous_const.mul hcu).log hp))
  have hext := integralError hi hsub.1 hsub.2 hpos.le (hout ε he hε.le)
  let J := ∫ x in S ε, entropyTerm b u ε x ∂(V (b-ε^2)).measure.μ
  let K := ∫ x in Metric.closedBall (0 : E M.dim) k, gaussianEntropy x
  refine (dist_triangle _ J _).trans_lt ?_
  exact lt_of_le_of_lt (add_le_add hext (dist_triangle J K _)) (by linarith)

theorem limit_of_local (hl : localEntropy) : limitType := limit_of_scalar (scalar_of_local hl)


lemma compactEntropy {n : ℕ} {K : Set (E n)} (hK : IsCompact K)
    {U J : ℝ → E n → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), ContinuousOn (U ε) K)
    (hj : ∀ᶠ ε in 𝓝[>] (0:ℝ), ContinuousOn (J ε) K)
    (hU : TendstoUniformlyOn U (fun x => gaussian (1,x)) (𝓝[>] 0) K)
    (hJ : TendstoUniformlyOn J (fun _ => 1) (𝓝[>] 0) K) :
    Tendsto (fun ε => ∫ x in K, J ε x * (U ε x * Real.log (U ε x)))
      (𝓝[>] 0) (𝓝 (∫ x in K, gaussianEntropy x)) := by
  have hg : Continuous (fun x : E n => gaussian (1,x)) := by
    simp_rw [gaussian_one]
    unfold bell energy
    fun_prop
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℝ) (B+1)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2*D)
  · filter_upwards [hu,hj] with ε h₁ h₂
    exact (h₂.mul (Real.continuous_mul_log.comp_continuousOn h₁)).aestronglyMeasurable hK.measurableSet
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU 1 one_pos,
      Metric.tendstoUniformlyOn_iff.mp hJ 1 one_pos] with ε h₁ h₂
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hu' := h₁ x hx
    have hj' := h₂ x hx
    rw [dist_comm,dist_eq_norm] at hu' hj'
    have hmem : U ε x ∈ Metric.closedBall (0:ℝ) (B+1) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      linarith [norm_sub_norm_le (U ε x) (gaussian (1,x)), hB x hx]
    have hb : ‖J ε x‖ ≤ 2 := by
      have ht := norm_sub_norm_le (J ε x) 1
      rw [norm_one] at ht
      linarith
    rw [norm_mul]
    exact mul_le_mul hb (hD _ hmem) (norm_nonneg _) (by norm_num)
  · exact integrableOn_const hK.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simpa only [one_mul,gaussianEntropy,Function.comp_def] using
      (hJ.tendsto_at hx).mul ((Real.continuous_mul_log.tendsto _).comp (hU.tendsto_at hx))

def windowChange : Prop := ForKernels fun {M g} V _ b q _ =>
  ∃ X, NormalMap (g b) q X ∧
  ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop, ∃ (S : ℝ → Set M) (J : ℝ → E M.dim → ℝ),
    let K := Metric.closedBall (0 : E M.dim) k
    TendstoUniformlyOn J (fun _ => 1) (𝓝[>] 0) K ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), MeasurableSet (S ε) ∧ (S ε)ᶜ ⊆ outside (g b) q A ε ∧
      ContinuousOn (J ε) K ∧ ∀ f : M → ℝ, Continuous f →
        (∫ x in S ε, f x ∂(V (b-ε^2)).measure.μ) =
          ∫ y in K, J ε y * (ε^M.dim * f (X (ε • y)))

lemma local_of_windows (hw : windowChange) (hs : smoothType) : localEntropy := by
  intro M hc hm g a b hab hg V q u hu A hA
  obtain ⟨X,hX,hwin⟩ := hw hc hm g a b hab hg V q u hu
  obtain ⟨v,_,hn,uniq,_⟩ := (existsUnique hc hm g a b hab hg).2 V q
  filter_upwards [hwin A hA] with k hk
  obtain ⟨S,J,hJ,he⟩ := hk
  let K := Metric.closedBall (0 : E M.dim) k
  let p := fun y : E M.dim => ((1:ℝ),y)
  have hp : Continuous p := continuous_const.prodMk continuous_id
  have hK : IsCompact K := isCompact_closedBall _ _
  have hsub : p '' K ⊆ Ioi 0 ×ˢ univ := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨(zero_lt_one : (0:ℝ) < 1),mem_univ _⟩
  obtain ⟨hreg,hd⟩ := (hs hc hm g a b hab hg V q u hu).2 X hX _ (hK.image hp) hsub
  let U := fun ε y => scaled b u X ε (p y)
  have hU : TendstoUniformlyOn U (fun x => gaussian (1,x)) (𝓝[>] 0) K := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hd 0) η hη] with ε hε x hx
    have H := hε (p x) (mem_image_of_mem p hx)
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,dist_eq_norm, ← map_sub,LinearIsometryEquiv.norm_map] at H
    rw [dist_eq_norm]
    exact H
  have huc : ∀ᶠ ε in 𝓝[>] (0:ℝ), ContinuousOn (U ε) K := by
    filter_upwards [hreg] with ε hε x hx
    exact ((hε _ (mem_image_of_mem p hx)).continuousAt.comp hp.continuousAt).continuousWithinAt
  refine ⟨S,he.mono (fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  refine (compactEntropy hK huc (he.mono fun _ h => h.2.2.1) hU hJ).congr' ?_
  have htend : Tendsto (fun ε : ℝ => ε^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).pow 2)
  filter_upwards [self_mem_nhdsWithin,htend.eventually (gt_mem_nhds (sub_pos.mpr hab)),he]
    with ε hε hδ hchange
  change 0 < ε at hε
  change ε^2 < b-a at hδ
  have ht : b-ε^2 ∈ Ico a b := ⟨by linarith,sub_lt_self _ (by positivity)⟩
  have hp' (x : M) : ε^M.dim * u (b-ε^2) x ≠ 0 := by
    rw [uniq u hu ht]
    exact (mul_pos (pow_pos hε _) ((hn _ ht).2.1 x)).ne'
  have hcu := cont (slice hu.1.1 ht)
  have hct : Continuous (entropyTerm b u ε) := hcu.mul ((continuous_const.mul hcu).log hp')
  rw [hchange.2.2.2 _ hct]
  simp only [U,p,scaled,mul_one,entropyTerm,mul_assoc,K]

theorem limit_of_windows (hw : windowChange) (hs : smoothType) : limitType :=
  limit_of_local (local_of_windows hw hs)


open scoped Pointwise

def normalVolume : Prop := ForKernels fun {M g} V a b q _ =>
  ∃ (X : OpenPartialHomeomorph (E M.dim) M) (ρ : ℝ → E M.dim → ℝ),
    NormalMap (g b) q X ∧ (0 : E M.dim) ∈ X.source ∧ X 0 = q ∧
    DifferentiableAt ℝ (X.symm ∘ (Sobolev.chart q).symm) (Sobolev.chart q q) ∧
    ρ b 0 = 1 ∧ ContinuousOn (fun p : ℝ × E M.dim => ρ p.1 p.2) (Icc a b ×ˢ X.source) ∧
    ∀ t ∈ Icc a b, ∀ K : Set (E M.dim), IsCompact K → K ⊆ X.source →
      ∀ f : M → ℝ, Continuous f →
        (∫ x in X '' K, f x ∂(V t).measure.μ) = ∫ y in K, ρ t y * f (X y)

lemma inverseBound (hc : Closed M) [ConnectedSpace M] (G : RiemannianMetric M) (q : M)
    (X : OpenPartialHomeomorph (E M.dim) M) (h₀ : 0 ∈ X.source) (hq : X 0 = q)
    (hd : DifferentiableAt ℝ (X.symm ∘ (Sobolev.chart q).symm) (Sobolev.chart q q)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ x, (distance G q x).toReal < δ →
      x ∈ X.target ∧ ‖X.symm x‖ ≤ C * (distance G q x).toReal := by
  obtain ⟨B,hB,h⟩ := hd.isBigO_sub.exists_pos
  let c := openChart hc q
  have hq' : q ∈ c.source := mem_extChartAt_source q
  have hqX : q ∈ X.target := hq ▸ X.map_source h₀
  have he : X.symm q = 0 := hq ▸ X.left_inv h₀
  have H := (c.continuousAt hq').eventually h.bound
  obtain ⟨C,δ,hC,hδ,hc'⟩ := chartControl hc G q
    (inter_mem (X.open_target.mem_nhds hqX) (inter_mem (c.open_source.mem_nhds hq') H))
  refine ⟨B*C,δ,mul_pos hB hC,hδ,fun x hx => ?_⟩
  obtain ⟨⟨ht,hx',hh⟩,hr⟩ := hc' x hx
  refine ⟨ht,?_⟩
  change ‖X.symm (c.symm (c x)) - X.symm (c.symm (c q))‖ ≤ B * ‖c x - c q‖ at hh
  rw [c.left_inv hx',c.left_inv hq',he,sub_zero,← dist_eq_norm] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hr hB.le)

lemma shrinkBall {n : ℕ} {U : Set (E n)} (hU : U ∈ 𝓝 0) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε • Metric.closedBall (0 : E n) k ⊆ U := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hU
  have ht : Tendsto (fun ε : ℝ => ‖ε‖ * (k:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).norm.mul_const (k:ℝ))
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with ε he
  rw [smul_closedBall _ _ (Nat.cast_nonneg _),smul_zero]
  exact (Metric.closedBall_subset_ball he).trans h

lemma shrinkTime (hab : a < b) :
    Tendsto (fun ε : ℝ => b-ε^2) (𝓝[>] 0) (𝓝[Icc a b] b) := by
  have h0 : Tendsto (fun ε : ℝ => b-ε^2) (𝓝[>] 0) (𝓝 b) := by
    simpa using (show ContinuousAt (fun ε : ℝ => b-ε^2) 0 by fun_prop).continuousWithinAt
      (s := Ioi 0) |>.tendsto
  refine tendsto_nhdsWithin_iff.mpr ⟨h0,?_⟩
  filter_upwards [h0.eventually (lt_mem_nhds hab)] with ε hε
  exact ⟨hε.le,sub_le_self _ (sq_nonneg _)⟩

lemma densityLimit {n : ℕ} {U : Set (E n)} (ho : U ∈ 𝓝 0) (hab : a < b)
    {ρ : ℝ → E n → ℝ} (hρ : ρ b 0 = 1)
    (hc : ContinuousOn (fun p : ℝ × E n => ρ p.1 p.2) (Icc a b ×ˢ U)) (k : ℕ) :
    TendstoUniformlyOn (fun ε y => ρ (b-ε^2) (ε • y)) (fun _ => 1)
      (𝓝[>] (0:ℝ)) (Metric.closedBall (0 : E n) k) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
  have ht := hc (b,0) ⟨right_mem_Icc.mpr hab.le,mem_of_mem_nhds ho⟩
  have he := ht.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hη)
  rw [nhdsWithin_prod_eq,nhdsWithin_eq_nhds.mpr ho] at he
  obtain ⟨I,hI,W,hW,hw⟩ := Filter.mem_prod_iff.mp he
  filter_upwards [shrinkTime hab hI,shrinkBall hW k] with ε he hε y hy
  have h : dist (ρ (b-ε^2) (ε • y)) (ρ b 0) < η := hw
    (show (b-ε^2,ε • y) ∈ I ×ˢ W from ⟨he,hε (smul_mem_smul_set hy)⟩)
  rwa [dist_comm,hρ] at h


lemma windows_of_normal (hchart : normalVolume) : windowChange := by
  intro M hc hm g a b hab hg V q u hu
  obtain ⟨X,ρ,hX,h₀,hq,hd,hρ,hcρ,hint⟩ := hchart hc hm g a b hab hg V q u hu
  obtain ⟨C,δ,hC,hδ,hbound⟩ := inverseBound hc (g b) q X h₀ hq hd
  refine ⟨X,hX,fun A hA => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C*A))] with k hk
  let K := Metric.closedBall (0 : E M.dim) k
  have hK : IsCompact K := isCompact_closedBall _ _
  have hs := X.open_source.mem_nhds h₀
  refine ⟨fun ε => X '' (ε • K),fun ε y => ρ (b-ε^2) (ε • y),
    densityLimit hs hab hρ hcρ k,?_⟩
  filter_upwards [self_mem_nhdsWithin,shrinkTime hab self_mem_nhdsWithin,shrinkBall hs k,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hδ hA))] with ε he ht hsub hε
  change 0 < ε at he
  change b-ε^2 ∈ Icc a b at ht
  have hi : IsCompact (ε • K) := hK.image (show Continuous (fun x : E M.dim => ε • x) by fun_prop)
  refine ⟨(hi.image_of_continuousOn (X.continuousOn.mono hsub)).measurableSet,?_,?_,?_⟩
  · intro x hx
    by_contra hn
    have hle : distance (g b) q x ≤ ENNReal.ofReal (A*ε) := le_of_not_gt hn
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (mul_pos hA he).le] at hr
    obtain ⟨hxt,hx'⟩ := hbound x (hr.trans_lt ((lt_div_iff₀' hA).mp hε))
    apply hx
    refine ⟨X.symm x,?_,X.right_inv hxt⟩
    rw [smul_closedBall _ _ (Nat.cast_nonneg _),smul_zero,Metric.mem_closedBall,
      dist_zero_right, Real.norm_of_nonneg he.le]
    exact hx'.trans ((mul_le_mul_of_nonneg_left hr hC.le).trans
      (by rw [← mul_assoc,mul_comm]; exact mul_le_mul_of_nonneg_left hk he.le))
  · exact hcρ.comp (continuous_const.prodMk (continuous_const.smul continuous_id)).continuousOn
      (fun y hy => ⟨ht,hsub (smul_mem_smul_set hy)⟩)
  intro f hf
  rw [hint _ ht _ hi hsub f hf]
  let F := fun y => ρ (b-ε^2) y * f (X y)
  have heq := Measure.setIntegral_comp_smul_of_pos volume F K he
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at heq
  calc
    _ = ε^M.dim * (∫ y in K, F (ε • y)) := by
      rw [heq,← mul_assoc,mul_inv_cancel₀ (pow_pos he _).ne',one_mul]
    _ = _ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_closedBall fun y _ => mul_left_comm _ _ _

theorem limit_of_normal (hchart : normalVolume) (hs : smoothType) : limitType :=
  limit_of_windows (windows_of_normal hchart) hs


open scoped InnerProductSpace
open TerminalWeakGaussian (transition chartJacobian newChartIntegral jacobianAtPole densityContinuous)

def regularNormal : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (G : RiemannianMetric M) (q : M),
    ∃ X : OpenPartialHomeomorph (E M.dim) M,
      NormalMap G q X ∧ 0 ∈ X.source ∧ X 0 = q ∧ X.target ⊆ (Sobolev.chart q).source ∧
      DifferentiableAt ℝ (X.symm ∘ (Sobolev.chart q).symm) (Sobolev.chart q q) ∧
      (∀ x ∈ X.source, ContDiffAt ℝ ∞ (transition q X) (piEquiv M x)) ∧
      ∀ v w : Model M,
        G.g q (fderiv ℝ (transition q X) 0 v) (fderiv ℝ (transition q X) 0 w) =
          ⟪(piEquiv M).symm v, (piEquiv M).symm w⟫_ℝ

theorem volume_of_regular (hn : regularNormal) : normalVolume := by
  intro M hc hm g a b hab hg V q u hu
  obtain ⟨X,hX,h₀,hq,hs,hi,hd,hiso⟩ := hn hc (g b) q
  refine ⟨X,fun t x => chartJacobian q X x * Sobolev.rho (V t).density q (X x),
    hX,h₀,hq,hi,?_,?_,?_⟩
  · dsimp only
    rw [hq]
    exact jacobianAtPole (V b) q X hiso
  · have hj : ContinuousOn (chartJacobian q X) X.source := by
      intro x hx
      exact ((ContinuousLinearMap.continuous_det.continuousAt.comp
        (((hd x hx).continuousAt_fderiv (by simp)).comp (piEquiv M).continuous.continuousAt)).abs).continuousWithinAt
    have hx : ContinuousOn (fun p : ℝ × E M.dim => X p.2) (Icc a b ×ˢ X.source) :=
      X.continuousOn.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    exact (hj.comp continuous_snd.continuousOn (fun _ hp => hp.2)).mul
      ((densityContinuous V hg.1 q).comp (continuous_fst.continuousOn.prodMk hx)
        (fun _ hp => ⟨hp.1,hs (X.map_source hp.2)⟩))
  · intro t ht K hk hK f hf
    exact newChartIntegral hc (V t) q X hs
      (fun x hx => (hd x hx).differentiableAt (by simp)) hk hK hf

theorem limit_of_regular (hn : regularNormal) (hs : smoothType) : limitType :=
  limit_of_normal (volume_of_regular hn) hs


private lemma metricFrame {n : ℕ} {W : Type} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (hd : Module.finrank ℝ W = n)
    (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ L : E n ≃ₗ[ℝ] W, ∀ v w, B (L v) (L w) = ⟪v,w⟫_ℝ := by
  subst n
  let : InnerProductSpace.Core ℝ W := {
    inner := fun v w => B v w
    conj_inner_symm := by intro v w; exact hs w v
    re_inner_nonneg := by
      intro v
      by_cases hv : v = 0
      · subst v; simp
      exact (hp v hv).le
    add_left := by intro v w z; simp
    smul_left := by intro v w r; simp
    definite := by
      intro v hv
      by_contra h
      exact (hp v h).ne' hv }
  let : NormedAddCommGroup W := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ W :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ W)
  let e := (stdOrthonormalBasis ℝ W).repr.symm
  exact ⟨e.toLinearEquiv,fun v w => e.inner_map_map v w⟩

lemma poleFrame (G : RiemannianMetric M) (q : M) :
    ∃ L : E M.dim ≃L[ℝ] Model M, ∀ v w, G.g q (L v) (L w) = ⟪v,w⟫_ℝ := by
  let B : (Fin M.dim → ℝ) →ₗ[ℝ] (Fin M.dim → ℝ) →ₗ[ℝ] ℝ := G.g q
  obtain ⟨L,hL⟩ := metricFrame (W := Fin M.dim → ℝ) (n := M.dim)
    (by simp [Module.finrank_pi]) B (G.symm q) (G.positive q)
  exact ⟨L.toContinuousLinearEquiv,hL⟩

/-- The time-one endpoint in the native chart, before orthonormalization. -/
def expGerm : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (G : RiemannianMetric M) (q : M),
    ∃ Y : Model M → Model M, Y 0 = Sobolev.chart q q ∧
      HasFDerivAt Y (ContinuousLinearMap.id ℝ _) 0 ∧
      (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ Y v) ∧
      ∀ᶠ v in 𝓝 0, expGraph G q v ((Sobolev.chart q).symm (Y v))

set_option maxHeartbeats 1400000 in
theorem regular_of_germ (he : expGerm) : regularNormal := by
  intro M hc G q
  obtain ⟨Y,hy,hdy,hsy,hg⟩ := he hc G q
  obtain ⟨L,hL⟩ := poleFrame G q
  let c := openChart hc q
  let f := Y ∘ L
  have hf : HasFDerivAt f (L : E M.dim →L[ℝ] Model M) 0 := by
    have h := hdy
    rw [← L.map_zero] at h
    exact h.comp _ L.hasFDerivAt
  have h0 : f 0 = c q := by simp only [f,Function.comp_apply,map_zero,hy]; rfl
  have hq : q ∈ c.source := mem_extChartAt_source q
  have hsm : ∀ᶠ x in 𝓝 (0 : E M.dim), ContDiffAt ℝ ∞ f x := by
    have hl : Tendsto L (𝓝 0) (𝓝 0) := L.map_zero ▸ L.continuous.tendsto 0
    filter_upwards [hl.eventually hsy] with x hx
    exact hx.comp x L.contDiff.contDiffAt
  have hf0 := hsm.self_of_nhds
  let e := hf0.toOpenPartialHomeomorph f hf (by simp)
  obtain ⟨U,hU,ho,hmem⟩ := mem_nhds_iff.mp hsm
  let X := (e.restrOpen U ho).trans c.symm
  have hx0 : 0 ∈ X.source :=
    ⟨⟨hf0.mem_toOpenPartialHomeomorph_source hf (by simp),hmem⟩,
      show f 0 ∈ c.target from h0.symm ▸ c.map_source hq⟩
  have hxt : X.target ⊆ c.source := fun _ hx => hx.1
  have heq (x) (hx : x ∈ X.source) : c (X x) = f x := c.right_inv hx.2
  have hreg (x) (hx : x ∈ X.source) :
      transition q X =ᶠ[𝓝 (piEquiv M x)] (f ∘ (piEquiv M).symm) := by
    have hp : ContinuousAt (piEquiv M).symm (piEquiv M x) := (piEquiv M).symm.continuousAt
    filter_upwards [hp.preimage_mem_nhds (X.open_source.mem_nhds
      (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact hx))] with y hy'
    exact heq _ hy'
  refine ⟨X,⟨L.toLinearEquiv,hL,?_⟩,hx0,?_,hxt,?_,?_,?_⟩
  · have hl : Tendsto L (𝓝 0) (𝓝 0) := L.map_zero ▸ L.continuous.tendsto 0
    exact hl.eventually hg
  · change c.symm (f 0) = q
    rw [h0,c.left_inv hq]
  · have hi : DifferentiableAt ℝ e.symm (c q) := by
      rw [← h0]
      exact (hf0.to_localInverse hf (by simp)).differentiableAt (by simp)
    apply hi.congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds (c.map_source hq)] with y hy'
    change e.symm (c (c.symm y)) = e.symm y
    rw [c.right_inv hy']
  · intro x hx
    have hfx : ContDiffAt ℝ ∞ f x := hU hx.1.2
    have hx' : ContDiffAt ℝ ∞ f ((piEquiv M).symm (piEquiv M x)) := by simpa
    exact (hx'.comp _ (piEquiv M).symm.contDiff.contDiffAt).congr_of_eventuallyEq (hreg x hx)
  · intro v w
    have ht := hreg 0 hx0
    rw [map_zero] at ht
    have hd : HasFDerivAt (transition q X)
        ((L : E M.dim →L[ℝ] Model M).comp (piEquiv M).symm.toContinuousLinearMap) 0 := by
      refine HasFDerivAt.congr_of_eventuallyEq ?_ ht
      exact (show HasFDerivAt f (L : E M.dim →L[ℝ] Model M) ((piEquiv M).symm 0) by
        simpa only [map_zero] using hf).comp _ (piEquiv M).symm.hasFDerivAt
    rw [hd.fderiv]
    exact hL _ _


namespace Spray
open D13Unified D13Unified.Ch06 D13Unified.Ch06.StateDerivative
open Specs.D13Unified.Ch01.SolutionConcepts
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Linearization of an autonomous flow at rest when the linearization squares to zero. -/
lemma atRest (F : AutonomousODE W) (hs : ContDiffOn ℝ 1 F.eval F.domain)
    (z : W) (hz : z ∈ F.domain) (hzero : F.eval z = 0)
    (A : W →L[ℝ] W) (hd : HasFDerivAt F.eval A z) (ha : ∀ x, A (A x) = 0) :
    (∀ t, t ∈ (flowInterval F z).carrier ∧ flow F t z = z) ∧
    HasFDerivAt (flow F 1) (ContinuousLinearMap.id ℝ W + A) z := by
  let J : OpenTimeInterval := ⟨⟨univ,univ_nonempty,ordConnected_univ⟩,isOpen_univ⟩
  have hc : classicalIVPOnValue F.toODE J (fun _ => z) 0 z := by
    refine ⟨⟨contDiffOn_const,fun _ _ => hz,fun t _ => ?_⟩,mem_univ _,rfl⟩
    rw [AutonomousODE.toODE_eval,hzero]
    exact hasDerivAt_const _ _
  obtain ⟨_,_,_,_,_,hr,_⟩ := ODE.canonical_solution F.toODE
    (F.locallyLipschitzInState_of_contDiffOn hs) 0 z hz
  obtain ⟨hi,he⟩ := hr J _ hc
  have h (t : ℝ) : t ∈ (flowInterval F z).carrier ∧ flow F t z = z :=
    ⟨hi (mem_univ t),he (mem_univ t)⟩
  refine ⟨h,?_⟩
  let Y := fun t : ℝ => ContinuousLinearMap.id ℝ W + t • A
  have hv : IsVariation F z 0 1 Y := by
    refine ⟨(show Continuous Y by unfold Y; fun_prop).continuousOn,fun t _ => ?_⟩
    have e (s : ℝ) : (coefficient F z s).comp (Y s) = A := by
      unfold coefficient
      rw [(h s).2]
      change (fderiv ℝ F.eval z).comp (Y s) = A
      rw [hd.fderiv]
      ext x
      simp [Y,ha]
    simp only [e,intervalIntegral.integral_const,sub_zero,Y]
  have h' := state_derivative F hs z hz 0 1 ⟨le_rfl,zero_le_one⟩
    (fun t _ => (h t).1) Y hv 1 ⟨zero_le_one,le_rfl⟩
  simpa only [Y,one_smul] using h'

def shear (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] : W × W →L[ℝ] W × W :=
  (ContinuousLinearMap.snd ℝ W W).prod 0

set_option maxHeartbeats 900000 in
lemma endpoint (U : Set W) (ho : IsOpen U) (z : W) (hz : z ∈ U)
    (F : W × W → W × W) (hs : ContDiffOn ℝ ∞ F (U ×ˢ univ))
    (hf : F (z,0) = 0) (hd : HasFDerivAt F (shear W) (z,0)) :
    ∃ Y : W → W, Y 0 = z ∧ HasFDerivAt Y (ContinuousLinearMap.id ℝ _) 0 ∧
      (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ Y v) ∧
      ∀ᶠ v in 𝓝 0, ∃ p : ℝ → W × W,
        p 0 = (z,v) ∧ (p 1).1 = Y v ∧ ContDiffOn ℝ 1 p (Icc 0 1) ∧
        ∀ t ∈ Icc (0:ℝ) 1, (p t).1 ∈ U ∧ HasDerivAt p (F (p t)) t := by
  let B : AutonomousODE (W × W) :=
    ⟨U ×ˢ univ,ho.prod isOpen_univ,fun x => F x.val,continuousOn_iff_continuous_restrict.mp hs.continuousOn⟩
  have eq : EqOn B.eval F B.domain := by
    intro x hx
    change Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue B x = F x
    rw [Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue,dif_pos hx]
  have hB : ContDiffOn ℝ ∞ B.eval B.domain := hs.congr eq
  have hB1 : ContDiffOn ℝ 1 B.eval B.domain := hB.of_le (by simp)
  have hz' : (z,(0:W)) ∈ B.domain := ⟨hz,mem_univ _⟩
  obtain ⟨hr,hD⟩ := atRest B hB1 (z,0) hz' ((eq hz').trans hf) (shear W)
    (hd.congr_of_eventuallyEq (eq.eventuallyEq_of_mem (B.isOpen_domain.mem_nhds hz'))) (by
      intro x
      simp [shear])
  have hop := C1Dependence.isOpen_flowDomain B hB1
  have hsm : ContDiffOn ℝ ∞ (fun x : ℝ × W × W => flow B x.1 x.2) (flowDomain B) := by
    rw [contDiffOn_infty]
    intro k
    rcases k with _|k
    · exact (CkDependence.autonomous_joint_ck 1 le_rfl B hB1).of_le (by simp)
    exact CkDependence.autonomous_joint_ck _ (Nat.succ_pos _) B (hB.of_le (by simp))
  have he : ∀ᶠ v in 𝓝 (0:W), ((1:ℝ),z,v) ∈ flowDomain B :=
    (show ContinuousAt (fun v : W => ((1:ℝ),z,v)) 0 by fun_prop).preimage_mem_nhds
      (hop.mem_nhds ⟨hz',(hr 1).1⟩)
  refine ⟨fun v => (flow B 1 (z,v)).1,congrArg Prod.fst (hr 1).2,?_,?_,?_⟩
  · have hin : HasFDerivAt (fun v : W => (z,v)) (ContinuousLinearMap.inr ℝ W W) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) z (0:W)).prodMk (hasFDerivAt_id (𝕜 := ℝ) _)
    convert (hD.comp (0:W) hin).fst using 1
    · rfl
    · ext x
      simp [shear]
  · filter_upwards [he] with v hv
    exact ((hsm.contDiffAt (hop.mem_nhds hv)).comp v
      (show ContDiffAt ℝ ∞ (fun u : W => ((1:ℝ),z,u)) v by fun_prop)).fst
  filter_upwards [he] with v hv
  obtain ⟨hp,h0,hval⟩ := flow_ivp B hB1 hv.1
  have hsub : Icc 0 1 ⊆ (flowInterval B (z,v)).carrier :=
    (flowInterval B (z,v)).ordConnected.out h0 hv.2
  refine ⟨_,hval,rfl,hp.1.mono hsub,fun t ht => ?_⟩
  have hm : flow B t (z,v) ∈ B.domain := hp.2.1 t (hsub ht)
  have hh := hp.2.2 t (hsub ht)
  rw [AutonomousODE.toODE_eval,eq hm] at hh
  exact ⟨hm.1,hh⟩


open TensorCalculus Transport.Native

def gamma (G : RiemannianMetric M) (q : M) (i j : Fin M.dim) (y : Model M) : Model M :=
  let x := (Sobolev.chart q).symm y
  components q x (nabla G (coordField q i) (coordField q j) x)

def acceleration (G : RiemannianMetric M) (q : M) (z : Model M × Model M) : Model M :=
  -(∑ j, ∑ i, (z.2 j * z.2 i) • gamma G q i j z.1)

def field (G : RiemannianMetric M) (q : M) (z : Model M × Model M) :=
  (z.2, acceleration G q z)

lemma smoothGamma (G : RiemannianMetric M) (q : M) (i j : Fin M.dim) :
    ContDiffOn ℝ ∞ (gamma G q i j) (Sobolev.chart q).target := by
  have ho := isOpen_extChartAt_source (I := M.model) q
  have hv := nabla_smooth G ho (extend_smooth q (basis q i)) (extend_smooth q (basis q j))
  rw [contDiffOn_pi]
  intro k
  have hs := coframe_smooth k _ ho (Subset.refl _) _ hv
  exact (hs.comp (contMDiffOn_extChartAt_symm q) (Sobolev.chart q).mapsTo_symm).contDiffOn

lemma smoothField (G : RiemannianMetric M) (q : M) :
    ContDiffOn ℝ ∞ (field G q) ((Sobolev.chart q).target ×ˢ univ) := by
  apply contDiffOn_snd.prodMk
  unfold acceleration
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.smul (f := fun p : Model M × Model M => p.2 j * p.2 i) (g := fun p => gamma G q i j p.1)
  · fun_prop
  exact (smoothGamma G q i j).comp contDiffOn_fst (fun _ h => h.1)

private lemma zeroSum {ι : Type} [Fintype ι] {x : W}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : ι → W → Z)
    (h : ∀ i, HasFDerivAt (f i) (0 : W →L[ℝ] Z) x) :
    HasFDerivAt (fun y => ∑ i, f i y) (0 : W →L[ℝ] Z) x := by
  simpa using HasFDerivAt.fun_sum (u := Finset.univ) (A := f)
    (A' := fun _ => (0 : W →L[ℝ] Z)) (fun i _ => h i)

lemma restLinear (hc : Closed M) (G : RiemannianMetric M) (q : M) :
    HasFDerivAt (field G q) (shear (Model M)) (Sobolev.chart q q,0) := by
  let z : Model M × Model M := (Sobolev.chart q q,0)
  have hv (i : Fin M.dim) : DifferentiableAt ℝ (fun p : Model M × Model M => p.2 i) z :=
    by fun_prop
  have hd (i j : Fin M.dim) : DifferentiableAt ℝ
      (fun p : Model M × Model M => gamma G q i j p.1) z :=
    by
      change DifferentiableAt ℝ (gamma G q i j ∘ Prod.fst) z
      exact (((smoothGamma G q i j).contDiffAt ((openTarget hc q).mem_nhds
          ((Sobolev.chart q).map_source (mem_extChartAt_source q)))).differentiableAt
        (by simp)).comp z differentiableAt_fst
  have hz : HasFDerivAt (acceleration G q) (0 : Model M × Model M →L[ℝ] Model M) z := by
    unfold acceleration
    rw [← neg_zero (G := Model M × Model M →L[ℝ] Model M)]
    apply HasFDerivAt.fun_neg
    apply zeroSum
    intro j
    apply zeroSum
    intro i
    convert (((hv j).hasFDerivAt.fun_mul (hv i).hasFDerivAt).fun_smul
      (hd i j).hasFDerivAt) using 1
    ext p l
    all_goals simp [z]
  exact (hasFDerivAt_snd (𝕜 := ℝ)).prodMk hz

lemma paths (hc : Closed M) (G : RiemannianMetric M) (q : M) :
    ∃ Y : Model M → Model M, Y 0 = Sobolev.chart q q ∧
      HasFDerivAt Y (ContinuousLinearMap.id ℝ _) 0 ∧
      (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ Y v) ∧
      ∀ᶠ v in 𝓝 0, ∃ p : ℝ → Model M × Model M,
        p 0 = (Sobolev.chart q q,v) ∧ (p 1).1 = Y v ∧ ContDiffOn ℝ 1 p (Icc 0 1) ∧
        ∀ t ∈ Icc (0:ℝ) 1, (p t).1 ∈ (Sobolev.chart q).target ∧
          HasDerivAt p (field G q (p t)) t := by
  exact endpoint _ (openTarget hc q) _ ((Sobolev.chart q).map_source (mem_extChartAt_source q))
    _ (smoothField G q) (by simp [field,acceleration]) (restLinear hc G q)

lemma frameSum {x q : M} (v : Tangent M x) (w : Model M)
    (hs : x ∈ (Sobolev.chart q).source) (hv : components q x v = w) :
    ∑ i, w i • coordField q i x = v := by
  subst w
  exact coframe_span hs v

lemma accelerationSum (G : RiemannianMetric M) (q : M) (z : Model M × Model M)
    (hz : z.1 ∈ (Sobolev.chart q).target)
    (v : Tangent M ((Sobolev.chart q).symm z.1))
    (hv : components q _ v = z.2) :
    let x := (Sobolev.chart q).symm z.1
    ∑ j, acceleration G q z j • coordField q j x =
      -(∑ j, z.2 j • leviCivita G (coordField q j) x v) := by
  let x := (Sobolev.chart q).symm z.1
  have hs : x ∈ (extChartAt M.model q).source := (Sobolev.chart q).map_target hz
  let L := mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model q) x
  have e (j : Fin M.dim) : leviCivita G (coordField q j) x v =
      ∑ i, z.2 i • nabla G (coordField q i) (coordField q j) x := by
    let A := leviLinear G (diff_of_smooth (isOpen_extChartAt_source q) hs
      (extend_smooth q (basis q j)))
    change A v = _
    conv_lhs => rw [← frameSum v z.2 hs hv, map_sum]
    simp only [map_smul]
    rfl
  apply frameSum _ _ hs
  change L (-(∑ j, z.2 j • leviCivita G (coordField q j) x v)) = _
  simp only [e,map_neg,map_sum,map_smul,Finset.smul_sum,← mul_smul]
  rfl

lemma frozen (G : RiemannianMetric M) (x : M) (v : Tangent M x) (k : Fin M.dim) :
    covectorD G (extend x v) (coframe x k) x v =
      -coframe x k x (leviCivita G (extend x v) x v) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have h := covectorD_eval G ho hx (coframe_smooth k)
    (extend_smooth x v) (extend_smooth x v)
  have he : (fun y => coframe x k y (extend x v y)) =ᶠ[𝓝 x]
      (fun _ => components x x v k) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    have e : components x y (extend x v y) = components x x v :=
      ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm
    exact congrFun e k
  unfold dualD nabla at h
  simp only [extend_self] at h
  rw [d_congr he] at h
  have h0 (r : ℝ) : d (fun _ : M => r) x v = 0 := by
    simp only [d, mfderiv_const]
    rfl
  rwa [h0, zero_sub] at h

local notation "J" => Geometry.unitInterval

lemma along {c : ℝ → M} (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c J)
    {t : ℝ} (ht : t ∈ J) {f : M → ℝ} (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f (c t)) :
    HasDerivWithinAt (fun r => f (c r)) (d f (c t) (velocity c J t)) J t := by
  have h := hc.mdifferentiableOn one_ne_zero t ht
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  have he := mfderiv_comp_mfderivWithin t hf h (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu)
  rw [mfderivWithin_eq_fderivWithin] at he
  have e : derivWithin (f ∘ c) J t = d f (c t) (velocity c J t) := by
    rw [← fderivWithin_derivWithin]
    exact DFunLike.congr_fun he (1 : ℝ)
  rw [← e]
  exact (mdifferentiableWithinAt_iff_differentiableWithinAt.mp (hf.comp_mdifferentiableWithinAt t h)).hasDerivWithinAt

lemma changeFrame (G : RiemannianMetric M) {q : M} {c : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c J)
    {t : ℝ} (ht : t ∈ J) (hs : c t ∈ (Sobolev.chart q).source)
    (k j : Fin M.dim) :
    let x := c t
    let v := velocity c J t
    HasDerivWithinAt (fun r => coframe x k (c r) (coordField q j (c r)))
      (covectorD G (extend x v) (coframe x k) x (coordField q j x) +
       coframe x k x (leviCivita G (coordField q j) x v)) J t := by
  let x := c t
  let v := velocity c J t
  let U := (extChartAt M.model x).source ∩ (extChartAt M.model q).source
  have ho : IsOpen U := (isOpen_extChartAt_source x).inter (isOpen_extChartAt_source q)
  have hx : x ∈ U := ⟨mem_extChartAt_source x,hs⟩
  have ha : CovectorFieldOn M U (coframe x k) :=
    fun W hw hsub => coframe_smooth k W hw (hsub.trans inter_subset_left)
  have hw : VectorFieldOn M U (coordField q j) :=
    (extend_smooth q (basis q j)).mono inter_subset_right
  have h := covectorD_eval G ho hx ha ((extend_smooth x v).mono inter_subset_left) hw
  unfold dualD nabla at h
  simp only [extend_self] at h
  have hf := (ha U ho (Subset.refl _) _ hw).contMDiffAt (ho.mem_nhds hx)
  have hh := along hc ht (hf.mdifferentiableAt (by simp))
  have e := (eq_sub_iff_add_eq.mp h).symm
  change HasDerivWithinAt _ (d _ x v) J t at hh
  rw [e] at hh
  exact hh

lemma cancel (G : RiemannianMetric M) {q x : M} (v : Tangent M x)
    (a w : Model M) (k : Fin M.dim)
    (h : ∑ j, a j • coordField q j x =
      -(∑ j, w j • leviCivita G (coordField q j) x v))
    (hw : ∑ j, w j • coordField q j x = v) :
    ∑ j, (a j * coframe x k x (coordField q j x) +
      w j * (covectorD G (extend x v) (coframe x k) x (coordField q j x) +
       coframe x k x (leviCivita G (coordField q j) x v))) =
      -coframe x k x (leviCivita G (extend x v) x v) := by
  have h1 := congrArg (coframe x k x) h
  have h2 := congrArg (covectorD G (extend x v) (coframe x k) x) hw
  simp only [map_sum, map_neg, map_smul, smul_eq_mul] at h1 h2
  simp only [mul_add, Finset.sum_add_distrib, h1, h2, frozen]
  abel

set_option maxHeartbeats 1000000 in
lemma parallel (G : RiemannianMetric M) (q : M) (p : ℝ → Model M × Model M)
    (hd : ∀ t ∈ J, (p t).1 ∈ (Sobolev.chart q).target ∧ HasDerivAt p (field G q (p t)) t)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 (fun r => (Sobolev.chart q).symm (p r).1) J)
    (hv : ∀ r ∈ J, components q _ (velocity (fun r => (Sobolev.chart q).symm (p r).1) J r) = (p r).2) :
    geodesic G (fun r => (Sobolev.chart q).symm (p r).1) J := by
  let c := fun r => (Sobolev.chart q).symm (p r).1
  have hs (r) (hr : r ∈ J) : c r ∈ (Sobolev.chart q).source :=
    (Sobolev.chart q).map_target (hd r hr).1
  have hw (r) (hr : r ∈ J) := frameSum (velocity c J r) (p r).2 (hs r hr) (hv r hr)
  refine ⟨hc,fun t ht => hasDerivWithinAt_pi.mpr fun k => ?_⟩
  let x := c t
  let v := velocity c J t
  let a := acceleration G q (p t)
  let f := fun j r => coframe x k (c r) (coordField q j (c r))
  let D := fun j => covectorD G (extend x v) (coframe x k) x (coordField q j x) +
       coframe x k x (leviCivita G (coordField q j) x v)
  have hf (j) : HasDerivWithinAt (fun r => (p r).2 j * f j r)
      (a j * f j t + (p t).2 j * D j) J t :=
    (hasDerivAt_pi.mp (hd t ht).2.snd j).hasDerivWithinAt.mul (changeFrame G hc ht (hs t ht) k j)
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (A := fun j r => (p r).2 j * f j r) (A' := fun j => a j * f j t + (p t).2 j * D j)
    (fun j _ => hf j)
  have he : ∑ j, (a j * f j t + (p t).2 j * D j) =
      -coframe x k x (leviCivita G (extend x v) x v) :=
    cancel G v a (p t).2 k (accelerationSum G q _ (hd t ht).1 v (hv t ht)) (hw t ht)
  rw [he] at hsum
  have eq (r) (hr : r ∈ J) : components x (c r) (velocity c J r) k =
      ∑ j, (p r).2 j * f j r := by
    have hh := congrArg (coframe x k (c r)) (hw r hr).symm
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    exact hh
  exact hsum.congr eq (eq t ht)

lemma initial {x q : M} {w : Tangent M x} {v : Tangent M q} (h : x = q)
    (he : components q x w = v) : h ▸ w = v := by
  subst x
  unfold components at he
  erw [mfderiv_extChartAt_self] at he
  exact he

theorem germ : expGerm := by
  intro M hc G q
  obtain ⟨Y,h0,hD,hs,hp⟩ := paths hc G q
  refine ⟨Y,h0,hD,hs,?_⟩
  filter_upwards [hp] with v hv
  obtain ⟨p,hp0,hp1,hsm,hd⟩ := hv
  let c := fun t => (Sobolev.chart q).symm (p t).1
  have h : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c J :=
    (contMDiffOn_extChartAt_symm (I := M.model) q).comp
      hsm.fst.contMDiffOn (fun t ht => (hd t ht).1)
  have he (t) (ht : t ∈ J) : components q (c t) (velocity c J t) = (p t).2 := by
    have hu := uniqueDiffOn_Icc zero_lt_one t ht
    have hh : c t ∈ (extChartAt M.model q).source := (Sobolev.chart q).map_target (hd t ht).1
    have hdif := mfderiv_comp_mfderivWithin t
      (mdifferentiableAt_extChartAt (I := M.model) (x := q) (by simpa using hh))
      (h.mdifferentiableOn one_ne_zero t ht) (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu)
    have heq : EqOn (extChartAt M.model q ∘ c) (fun r => (p r).1) J :=
      fun s hs' => (Sobolev.chart q).right_inv (hd s hs').1
    unfold components velocity
    rw [mfderivWithin_congr heq (heq ht), mfderivWithin_eq_fderivWithin] at hdif
    refine (DFunLike.congr_fun hdif (1 : ℝ)).symm.trans ?_
    change fderivWithin ℝ (fun r => (p r).1) (Icc 0 1) t 1 = _
    have hfst : HasDerivAt (fun r => (p r).1) (p t).2 t := (hd t ht).2.fst
    rw [fderivWithin_eq_fderiv hu hfst.differentiableAt]
    exact hfst.deriv
  have hc0 : c 0 = q := by
    unfold c
    rw [hp0]
    exact (Sobolev.chart q).left_inv (mem_extChartAt_source q)
  refine ⟨c, parallel G q p hd h he, ⟨hc0, initial hc0 ?_⟩,congrArg (Sobolev.chart q).symm hp1⟩
  exact (he 0 ⟨le_rfl,zero_le_one⟩).trans (congrArg Prod.snd hp0)

end Spray

theorem normalMap_exists (hc : Closed M) (G : RiemannianMetric M) (q : M) :
    ∃ X, NormalMap G q X := by
  obtain ⟨X,hX,_⟩ := regular_of_germ Spray.germ hc G q
  exact ⟨X,hX⟩

theorem normalChartVolume : normalVolume := volume_of_regular (regular_of_germ Spray.germ)

theorem limit_of_smooth (hs : smoothType) : limitType := limit_of_normal normalChartVolume hs


lemma scaled_regular {u : ℝ → M → ℝ} {X : E M.dim → M} (hx : ∀ᶠ y in 𝓝 0,
    ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ X y)
    (hab : a < b) (hu : ConjugateHeat g (Ico a b) u)
    {K : Set (ℝ × E M.dim)} (hK : IsCompact K) (hs : K ⊆ Ioi 0 ×ˢ univ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ K, ContDiffAt ℝ ∞ (scaled b u X ε) p := by
  have he : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ p ∈ K, a < b - ε^2*p.1 ∧
      ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ X (ε • p.2) := by
    apply hK.eventually_forall_of_forall_eventually
    intro p _
    have ht : ContinuousAt (fun z : ℝ × ℝ × E M.dim => b-z.1^2*z.2.1) (0,p) := by fun_prop
    have hy : ContinuousAt (fun z : ℝ × ℝ × E M.dim => z.1 • z.2.2) (0,p) := by fun_prop
    exact (ht.eventually (lt_mem_nhds (by simpa using hab))).and
      (hy.eventually (by simpa using hx))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε h hε p hp
  have hε' : 0 < ε := hε
  have ht : b-ε^2*p.1 ∈ Ioo a b :=
    ⟨(h p hp).1,sub_lt_self _ (mul_pos (pow_pos hε' _) (hs hp).1)⟩
  have hf := hu.1.contMDiffAt (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2)
    (show (univ : Set M) ∈ 𝓝 (X (ε • p.2)) from univ_mem))
  have htime : ContDiffAt ℝ ∞ (fun z : ℝ × E M.dim => b-ε^2*z.1) p := by fun_prop
  have hspace : ContDiffAt ℝ ∞ (fun z : ℝ × E M.dim => ε • z.2) p := by fun_prop
  have hX := (h p hp).2.comp p hspace.contMDiffAt
  have hcomp := hf.comp p (htime.contMDiffAt.prodMk hX)
  exact contDiffAt_const.mul hcomp.contDiffAt

theorem smooth_normal_exists (hc : Closed M) (G : RiemannianMetric M) (q : M) :
    ∃ X, NormalMap G q X ∧ ∀ᶠ y in 𝓝 0, ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ X y := by
  obtain ⟨Y,hy,_,hsy,hg⟩ := Spray.germ hc G q
  obtain ⟨L,hL⟩ := poleFrame G q
  have hl : Tendsto L (𝓝 0) (𝓝 0) := L.map_zero ▸ L.continuous.tendsto 0
  refine ⟨fun v => (Sobolev.chart q).symm (Y (L v)),
    ⟨L.toLinearEquiv,hL,hl.eventually hg⟩,?_⟩
  have ht : Tendsto Y (𝓝 0) (𝓝 (Sobolev.chart q q)) :=
    hy ▸ hsy.self_of_nhds.continuousAt.tendsto
  have hmem := (openTarget hc q).mem_nhds ((Sobolev.chart q).map_source (mem_extChartAt_source q))
  filter_upwards [hl.eventually hsy, (ht.comp hl) hmem] with v hv h
  have hs := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) q).contMDiffAt
    ((openTarget hc q).mem_nhds h)
  exact hs.comp v (hv.comp v L.contDiff.contDiffAt).contMDiffAt

namespace Spray
open TensorCalculus Transport.Native
local notation "J" => Geometry.unitInterval

def state (q : M) (c : ℝ → M) (r : ℝ) : Model M × Model M :=
  (Sobolev.chart q (c r), components q (c r) (velocity c J r))

variable {G : RiemannianMetric M} {q : M} {c : ℝ → M} {t : ℝ}

lemma baseDeriv (hc : geodesic G c J) (ht : t ∈ J) (hs : c t ∈ (Sobolev.chart q).source) :
    HasDerivWithinAt (fun r => (state q c r).1) (state q c t).2 J t := by
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  have h := hc.1.mdifferentiableOn one_ne_zero t ht
  have hq := mdifferentiableAt_extChartAt (I := M.model) (x := q)
    (by simpa [Sobolev.chart] using hs)
  have he := mfderiv_comp_mfderivWithin t hq h (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu)
  rw [mfderivWithin_eq_fderivWithin] at he
  have hd := (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    (hq.comp_mdifferentiableWithinAt t h)).hasDerivWithinAt
  have e : derivWithin (extChartAt M.model q ∘ c) J t = (state q c t).2 :=
    DFunLike.congr_fun he (1 : ℝ)
  rw [e] at hd
  exact hd

lemma speedDiff (hc : geodesic G c J) (ht : t ∈ J) (hs : c t ∈ (Sobolev.chart q).source) :
    DifferentiableWithinAt ℝ (fun r => (state q c r).2) J t := by
  let x := c t
  let U := (extChartAt M.model q).source ∩ (extChartAt M.model x).source
  have ho : IsOpen U := (isOpen_extChartAt_source q).inter (isOpen_extChartAt_source x)
  have hx : x ∈ U := ⟨hs,mem_extChartAt_source x⟩
  apply differentiableWithinAt_pi.mpr
  intro k
  let f := fun j r => components x (c r) (velocity c J r) j *
      coframe q k (c r) (coordField x j (c r))
  have hd (j) : DifferentiableWithinAt ℝ (f j) J t := by
    have hw : VectorFieldOn M U (coordField x j) :=
      (extend_smooth x (basis x j)).mono inter_subset_right
    have hf := (coframe_smooth k U ho inter_subset_left _ hw).contMDiffAt (ho.mem_nhds hx)
    exact ((hasDerivWithinAt_pi.mp (hc.2 t ht) j).mul
      (along hc.1 ht (hf.mdifferentiableAt (by simp)))).differentiableWithinAt
  have hsum := DifferentiableWithinAt.sum (u := Finset.univ) (A := f) (fun j _ => hd j)
  apply hsum.hasDerivWithinAt.differentiableWithinAt.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [(hc.1.continuousOn t ht).preimage_mem_nhdsWithin (ho.mem_nhds hx)] with r hr
  have he := congrArg (coframe q k (c r)) (coframe_span hr.2 (velocity c J r)).symm
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [Finset.sum_apply]
  exact he

lemma accelAt (G : RiemannianMetric M) (q : M) (z : Model M × Model M)
    (hz : z.1 ∈ (Sobolev.chart q).target) {x : M} (he : (Sobolev.chart q).symm z.1 = x)
    (v : Tangent M x) (hv : components q x v = z.2) :
    ∑ j, acceleration G q z j • coordField q j x =
      -(∑ j, z.2 j • leviCivita G (coordField q j) x v) := by
  subst x
  exact accelerationSum G q z hz v hv

lemma frame_inj {x : M} (hs : x ∈ (Sobolev.chart q).source) (a b : Model M)
    (h : ∀ k, ∑ j, a j * coframe x k x (coordField q j x) =
      ∑ j, b j * coframe x k x (coordField q j x)) : a = b := by
  let L := fun w : Model M => ∑ j, w j • coordField q j x
  have e : L a = L b := by
    have h' (k) : coframe x k x (L a) = coframe x k x (L b) := by
      simpa only [L,map_sum,map_smul,smul_eq_mul] using h k
    rw [← coframe_span (mem_extChartAt_source x) (L a),
        ← coframe_span (mem_extChartAt_source x) (L b)]
    simp_rw [h']
  funext k
  have h' := congrArg (coframe q k x) e
  simpa [L, map_sum, coframe_basis hs] using h'

set_option maxHeartbeats 1000000 in
lemma speedDeriv (hc : geodesic G c J) (ht : t ∈ J) (hs : c t ∈ (Sobolev.chart q).source) :
    HasDerivWithinAt (fun r => (state q c r).2) (acceleration G q (state q c t)) J t := by
  let p := state q c
  let x := c t
  let v := velocity c J t
  let a := derivWithin (fun r => (p r).2) J t
  have hd : HasDerivWithinAt (fun r => (p r).2) a J t := (speedDiff hc ht hs).hasDerivWithinAt
  suffices a = acceleration G q (p t) by rw [this] at hd; exact hd
  apply frame_inj hs
  intro k
  let f := fun j r => coframe x k (c r) (coordField q j (c r))
  let D := fun j => covectorD G (extend x v) (coframe x k) x (coordField q j x) +
       coframe x k x (leviCivita G (coordField q j) x v)
  have hf (j) : HasDerivWithinAt (fun r => (p r).2 j * f j r)
      (a j * f j t + (p t).2 j * D j) J t :=
    (hasDerivWithinAt_pi.mp hd j).mul (changeFrame G hc.1 ht hs k j)
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (A := fun j r => (p r).2 j * f j r) (A' := fun j => a j * f j t + (p t).2 j * D j)
    (fun j _ => hf j)
  have he : (fun r => components x (c r) (velocity c J r) k) =ᶠ[𝓝[J] t]
      fun r => ∑ j, (p r).2 j * f j r := by
    have ho := isOpen_extChartAt_source (I := M.model) q
    filter_upwards [(hc.1.continuousOn t ht).preimage_mem_nhdsWithin (ho.mem_nhds hs)] with r hr
    have hh := congrArg (coframe x k (c r)) (coframe_span (x := q) hr (velocity c J r)).symm
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    exact hh
  have e := (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
    (hsum.congr_of_eventuallyEq_of_mem he ht) (hasDerivWithinAt_pi.mp (hc.2 t ht) k)
  have hb := cancel G v (acceleration G q (p t)) (p t).2 k
    (accelAt G q (p t) ((Sobolev.chart q).map_source hs) ((Sobolev.chart q).left_inv hs) v rfl)
    (coframe_span hs v)
  have h : ∑ j, (a j * f j t + (p t).2 j * D j) =
      ∑ j, (acceleration G q (p t) j * f j t + (p t).2 j * D j) := e.trans hb.symm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  exact add_right_cancel h

lemma stateDeriv (hc : geodesic G c J) (ht : t ∈ J) (hs : c t ∈ (Sobolev.chart q).source) :
    HasDerivWithinAt (state q c) (field G q (state q c t)) J t :=
  (baseDeriv hc ht hs).prodMk (speedDeriv hc ht hs)

lemma rightSub (ht : t ∈ Ico (0:ℝ) 1) : J ∈ 𝓝[≥] t :=
  mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)

lemma rightUnique (hm : Closed M) {d : ℝ → M}
    (hc : geodesic G c J) (hd : geodesic G d J) (ht : t ∈ Ico (0:ℝ) 1)
    (hs : c t ∈ (Sobolev.chart q).source) (hs' : d t ∈ (Sobolev.chart q).source)
    (he : state q c t = state q d t) : {r | c r = d r} ∈ 𝓝[>] t := by
  have ht' : t ∈ J := ⟨ht.1,ht.2.le⟩
  have hsm : ContDiffAt ℝ 1 (field G q) (state q c t) :=
    ((smoothField G q).contDiffAt (prod_mem_nhds
      ((openTarget hm q).mem_nhds ((Sobolev.chart q).map_source hs)) univ_mem)).of_le (by simp)
  obtain ⟨K,U,hU,hLip⟩ := hsm.exists_lipschitzOnWith
  have hevt (f : ℝ → M) (hf : geodesic G f J) (hx : f t ∈ (Sobolev.chart q).source)
      (hu : U ∈ 𝓝 (state q f t)) :
      ∀ᶠ r in 𝓝[≥] t, f r ∈ (Sobolev.chart q).source ∧ state q f r ∈ U := by
    have hle : 𝓝[≥] t ≤ 𝓝[J] t := nhdsWithin_le_of_mem (rightSub ht)
    exact (Eventually.and ((hf.1.continuousOn t ht').preimage_mem_nhdsWithin
        ((isOpen_extChartAt_source (I := M.model) q).mem_nhds hx))
      ((stateDeriv hf ht' hx).continuousWithinAt.preimage_mem_nhdsWithin hu)).filter_mono hle
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    ((eventually_mem_set.mpr (rightSub ht)).and
      ((hevt c hc hs hU).and (hevt d hd hs' (he ▸ hU))))
  have eq : EqOn (state q c) (state q d) (Icc t b) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => field G q) (s := fun _ => U)
      (fun _ _ => hLip) ?_ ?_ ?_ ?_ ?_ ?_ he
    · intro r hr
      exact (stateDeriv hc (hsub hr).1 (hsub hr).2.1.1).continuousWithinAt.mono
        (fun _ hh => (hsub hh).1)
    · intro r hr
      have hh := hsub (Ico_subset_Icc_self hr)
      exact (stateDeriv hc hh.1 hh.2.1.1).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hr.2) fun _ hy => (hsub (Icc_subset_Icc_left hr.1 hy)).1)
    · exact fun _ hr => (hsub (Ico_subset_Icc_self hr)).2.1.2
    · intro r hr
      exact (stateDeriv hd (hsub hr).1 (hsub hr).2.2.1).continuousWithinAt.mono
        (fun _ hh => (hsub hh).1)
    · intro r hr
      have hh := hsub (Ico_subset_Icc_self hr)
      exact (stateDeriv hd hh.1 hh.2.2.1).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hr.2) fun _ hy => (hsub (Icc_subset_Icc_left hr.1 hy)).1)
    · exact fun _ hr => (hsub (Ico_subset_Icc_self hr)).2.2.2
  apply nhdsWithin_mono t Ioi_subset_Ici_self
  exact mem_of_superset (Icc_mem_nhdsGE hb) fun r hr =>
    (Sobolev.chart q).injOn (hsub hr).2.1.1 (hsub hr).2.2.1 (congrArg Prod.fst (eq hr))

lemma initialState {x : M} {w : Tangent M x} {v : Tangent M q}
    (h : x = q) (he : h ▸ w = v) (y : M) :
    components y x w = components y q v := by
  subst x
  subst v
  rfl

theorem endpoint_unique (hm : Closed M) {v : Tangent M q} {y z : M}
    (hy : expGraph G q v y) (hz : expGraph G q v z) : y = z := by
  obtain ⟨c,hc,⟨hx,hv⟩,rfl⟩ := hy
  obtain ⟨d,hd,⟨hx',hv'⟩,rfl⟩ := hz
  have he : c 0 = d 0 := hx.trans hx'.symm
  let S := {t | c t = d t}
  have hclosed : IsClosed (S ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq hc.1.continuousOn hd.1.continuousOn
  suffices J ⊆ S from this (show (1:ℝ) ∈ J from ⟨zero_le_one, le_rfl⟩)
  apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset he
  intro t ht hsub
  let x := c t
  have h : c t = d t := hsub (right_mem_Icc.mpr ht.1)
  have hs : c t ∈ (Sobolev.chart x).source := mem_extChartAt_source x
  have hs' : d t ∈ (Sobolev.chart x).source := h ▸ hs
  refine rightUnique hm hc hd ht hs hs' (Prod.ext (congrArg (Sobolev.chart x) h) ?_)
  rcases ht.1.eq_or_lt with e | hp
  · subst t
    exact (initialState hx hv x).trans (initialState hx' hv' x).symm
  have ht' : t ∈ J := ⟨ht.1,ht.2.le⟩
  have hJ : Icc 0 t ⊆ J := Icc_subset_Icc_right ht.2.le
  have h1 := (baseDeriv hc ht' hs).mono hJ
  have h2 := (baseDeriv hd ht' hs').mono hJ
  exact (uniqueDiffOn_Icc hp t (right_mem_Icc.mpr hp.le)).eq_deriv _ h1
    (h2.congr_of_mem (fun r hr => congrArg (Sobolev.chart x) (show c r = d r from hsub hr))
      (right_mem_Icc.mpr hp.le))

end Spray
open scoped InnerProductSpace

theorem normal_germ (hc : Closed M) {G : RiemannianMetric M} {q : M} {X : E M.dim → M}
    (hX : NormalMap G q X) :
    X 0 = q ∧ (∀ᶠ y in 𝓝 0, ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ X y) ∧
    ∃ L : E M.dim ≃L[ℝ] Model M, (∀ v w, G.g q (L v) (L w) = ⟪v,w⟫_ℝ) ∧
      HasFDerivAt (Sobolev.chart q ∘ X) (L : E M.dim →L[ℝ] Model M) 0 := by
  obtain ⟨l,his,he⟩ := hX
  let L := (show E M.dim ≃ₗ[ℝ] Model M from l).toContinuousLinearEquiv
  obtain ⟨Y,hy,hd,hsy,hg⟩ := Spray.germ hc G q
  have hl : Tendsto L (𝓝 0) (𝓝 0) := L.map_zero ▸ L.continuous.tendsto 0
  have ht : Tendsto Y (𝓝 0) (𝓝 (Sobolev.chart q q)) :=
    hy ▸ hsy.self_of_nhds.continuousAt.tendsto
  have hmem := (openTarget hc q).mem_nhds ((Sobolev.chart q).map_source (mem_extChartAt_source q))
  have eq : X =ᶠ[𝓝 0] fun v => (Sobolev.chart q).symm (Y (L v)) := by
    filter_upwards [he,hl.eventually hg] with v hv hw
    exact Spray.endpoint_unique hc hv hw
  refine ⟨?_,?_,L,his,?_⟩
  · rw [eq.self_of_nhds]
    change (Sobolev.chart q).symm (Y (L 0)) = q
    rw [L.map_zero,hy]
    exact (Sobolev.chart q).left_inv (mem_extChartAt_source q)
  · filter_upwards [hl.eventually hsy, (ht.comp hl) hmem,eventually_eventually_nhds.mpr eq]
      with v hv h heq
    have hs := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) q).contMDiffAt
      ((openTarget hc q).mem_nhds h)
    exact (hs.comp v (hv.comp v L.contDiff.contDiffAt).contMDiffAt).congr_of_eventuallyEq heq
  · rw [← L.map_zero] at hd
    have h : HasFDerivAt (Y ∘ L) (L : E M.dim →L[ℝ] Model M) 0 :=
      hd.comp _ L.hasFDerivAt
    apply h.congr_of_eventuallyEq
    filter_upwards [eq,(ht.comp hl) hmem] with v hv hmem'
    exact (congrArg (Sobolev.chart q) hv).trans ((Sobolev.chart q).right_inv hmem')


theorem scaled_normal_regular (hc : Closed M) {q : M} {X : E M.dim → M}
    (hX : NormalMap (g b) q X) (hab : a < b) {u : ℝ → M → ℝ}
    (hu : ConjugateHeat g (Ico a b) u)
    {K : Set (ℝ × E M.dim)} (hK : IsCompact K) (hs : K ⊆ Ioi 0 ×ˢ univ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ K, ContDiffAt ℝ ∞ (scaled b u X ε) p :=
  scaled_regular (normal_germ hc hX).2.1 hab hu hK hs


namespace Interior
variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {U K : Set W} {f : ℝ → W → Z}

def Controlled (U : Set W) (f : ℝ → W → Z) : Prop :=
  ∀ K : Set W, IsCompact K → K ⊆ U → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ K, ContDiffAt ℝ ∞ (f ε) x ∧
      ‖iteratedFDeriv ℝ k (f ε) x‖ ≤ C

lemma Controlled.derivative (h : Controlled U f) :
    Controlled U (fun ε => fderiv ℝ (f ε)) := by
  intro K hK hs k
  obtain ⟨C,hC,hf⟩ := h K hK hs (k+1)
  refine ⟨C,hC,?_⟩
  filter_upwards [hf] with ε hε x hx
  rw [norm_iteratedFDeriv_fderiv]
  exact ⟨(hε x hx).1.fderiv_right (by simp),(hε x hx).2⟩

lemma uniform_zero (ho : IsOpen U) (h : Controlled U f)
    (hp : ∀ x ∈ U, Tendsto (fun ε => f ε x) (𝓝[>] 0) (𝓝 0))
    (hK : IsCompact K) (hs : K ⊆ U) :
    TendstoUniformlyOn f (fun _ => 0) (𝓝[>] 0) K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun η hη x hx => ?_
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hs hx))
  obtain ⟨C,hC,hf⟩ := h _ (isCompact_closedBall x (r/2))
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub) 1
  have hδ : 0 < η/2/C := by positivity
  refine ⟨Metric.ball x (min (r/2) (η/2/C)),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity)),?_⟩
  filter_upwards [hf,(hp x (hs hx)).eventually (Metric.ball_mem_nhds _ (half_pos hη))]
    with ε he he' y hy
  obtain ⟨hy1,hy2⟩ := lt_min_iff.mp (Metric.mem_ball.mp hy)
  have hxy := (convex_closedBall x (r/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (he z hz).1.differentiableAt (by simp))
    (fun z hz => (show ‖fderiv ℝ (f ε) z‖ ≤ C by
      simpa [← norm_iteratedFDeriv_fderiv (n := 0)] using (he z hz).2))
    (Metric.mem_closedBall_self (by positivity)) (Metric.mem_closedBall.mpr hy1.le)
  rw [← dist_eq_norm,← dist_eq_norm] at hxy
  have hsmall := (lt_div_iff₀' hC).mp hy2
  rw [dist_comm]
  exact (dist_triangle _ (f ε x) _).trans_lt (by
    have h' := Metric.mem_ball.mp he'
    linarith)

lemma derivative_estimate {x : W} {r C δ η : ℝ} {v : W → Z}
    (hδ : 0 < δ) (hr : δ ≤ r) (hη : 0 < η) (hc : C * δ ≤ η/4)
    (hd : ∀ y ∈ Metric.closedBall x r, DifferentiableAt ℝ v y)
    (hd' : ∀ y ∈ Metric.closedBall x r, DifferentiableAt ℝ (fderiv ℝ v) y)
    (hb : ∀ y ∈ Metric.closedBall x r, ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ C)
    (hl : ∀ y ∈ Metric.closedBall x r, ‖v y‖ < η/4*δ) :
    ‖fderiv ℝ v x‖ ≤ η := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hη.le
  intro z hz
  let y := x + δ • z
  have he : ‖y - x‖ = δ := by simp [y,norm_smul, hz, abs_of_pos hδ]
  have hsub := Metric.closedBall_subset_closedBall (x := x) hr
  have hx : x ∈ Metric.closedBall x δ := Metric.mem_closedBall_self hδ.le
  have hy : y ∈ Metric.closedBall x δ := Metric.mem_closedBall.mpr (by rw [dist_eq_norm,he])
  have hv (a) (ha : a ∈ Metric.closedBall x δ) :
      ‖fderiv ℝ v a - fderiv ℝ v x‖ ≤ η/4 := by
    apply ((convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hd' hb
      (hsub hx) (hsub ha)).trans
    have hC : 0 ≤ C := (norm_nonneg (fderiv ℝ (fderiv ℝ v) x)).trans (hb x (hsub hx))
    exact (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp ha)
      hC).trans hc
  have h := (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun a ha => hd a (hsub ha)) hv hx hy
  rw [he,show y - x = δ • z by simp [y],map_smul] at h
  have h' := norm_sub_le (v y - v x) (v y - v x - δ • fderiv ℝ v x z)
  rw [sub_sub_cancel, norm_smul,Real.norm_eq_abs,abs_of_pos hδ] at h'
  apply le_of_mul_le_mul_left _ hδ
  nlinarith [norm_sub_le (v y) (v x), hl y (hsub hy),hl x (hsub hx)]

lemma point_derivative (ho : IsOpen U) (h : Controlled U f)
    (hp : ∀ x ∈ U, Tendsto (fun ε => f ε x) (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ U, Tendsto (fun ε => fderiv ℝ (f ε) x) (𝓝[>] 0) (𝓝 0) := by
  intro x hx
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hs := (Metric.closedBall_subset_ball (x := x) (half_lt_self hr)).trans hsub
  have hk := isCompact_closedBall x (r/2)
  obtain ⟨C,hC,hf⟩ := h.derivative _ hk hs 1
  obtain ⟨_,_,hf'⟩ := h _ hk hs 0
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let δ := min (r/2) (η/2/4/C)
  have hd : 0 < δ := by unfold δ; positivity
  have hu := Metric.tendstoUniformlyOn_iff.mp (uniform_zero ho h hp hk hs) (η/2/4*δ) (by positivity)
  filter_upwards [hf,hf',hu] with ε he he' hu'
  rw [dist_zero_right]
  refine lt_of_le_of_lt (derivative_estimate hd (min_le_left _ _) (half_pos hη)
    ((le_div_iff₀' hC).mp (min_le_right _ _)) ?_ ?_ ?_ ?_) (half_lt_self hη)
  · exact fun y hy => (he' y hy).1.differentiableAt (by simp)
  · exact fun y hy => (he y hy).1.differentiableAt (by simp)
  · intro y hy
    simpa only [norm_iteratedFDeriv_one] using (he y hy).2
  · intro y hy
    simpa using hu' y hy

/-- The quantitative difference quotient estimate can be iterated with
operator-valued functions, since control persists under differentiation. -/
lemma uniform_jets (ho : IsOpen U) (h : Controlled U f)
    (hp : ∀ x ∈ U, Tendsto (fun ε => f ε x) (𝓝[>] 0) (𝓝 0))
    (hK : IsCompact K) (hs : K ⊆ U) (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ k (f ε) x‖ < η := by
  induction k generalizing Z with
  | zero =>
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform_zero ho h hp hK hs) η hη]
      with ε he x hx
    rw [norm_iteratedFDeriv_zero]
    simpa using he x hx
  | succ k ih =>
    filter_upwards [ih h.derivative (point_derivative ho h hp)] with ε he x hx
    rw [← norm_iteratedFDeriv_fderiv]
    exact he x hx

lemma Controlled.sub_smooth (h : Controlled U f) {v : W → Z}
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) :
    Controlled U (fun ε => f ε - v) := by
  intro K hK hs k
  obtain ⟨C,hC,hf⟩ := h K hK hs k
  have hcont : ContinuousOn (iteratedFDeriv ℝ k v) K :=
    fun x hx => ((hv x (hs hx)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C + |D|,by positivity,?_⟩
  filter_upwards [hf] with ε he x hx
  obtain ⟨hd,hb⟩ := he x hx
  have hg := hv x (hs hx)
  refine ⟨hd.sub hg,?_⟩
  rw [iteratedFDeriv_sub_apply (hd.of_le (by simp)) (hg.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add hb ((hD x hx).trans (le_abs_self D)))

lemma smooth_convergence (ho : IsOpen U) (h : Controlled U f) {v : W → Z}
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x)
    (hp : ∀ x ∈ U, Tendsto (fun ε => f ε x) (𝓝[>] 0) (𝓝 (v x)))
    (hK : IsCompact K) (hs : K ⊆ U) (k : ℕ) :
    TendstoUniformlyOn (fun ε => iteratedFDeriv ℝ k (f ε)) (iteratedFDeriv ℝ k v)
      (𝓝[>] 0) K := by
  have hz (x) (hx : x ∈ U) : Tendsto (fun ε => (f ε - v) x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self,Pi.sub_apply] using (hp x hx).sub_const (v x)
  obtain ⟨_,_,hf⟩ := h K hK hs k
  refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
  filter_upwards [uniform_jets ho (h.sub_smooth hv) hz hK hs k η hη,hf] with ε he hd x hx
  have hh := he x hx
  rw [iteratedFDeriv_sub_apply ((hd x hx).1.of_le (by simp)) ((hv x (hs hx)).of_le (by simp))] at hh
  rwa [dist_comm,dist_eq_norm]


/-- Comparison with a normalized bump average. Only continuity on the closed
ball is needed, since the chart defining a rescaling is local. -/
lemma bump_error {n : ℕ} {x : E n} (φ : ContDiffBump x) (v : E n → ℝ)
    (hv : ContinuousOn v (Metric.closedBall x φ.rOut)) {η : ℝ}
    (he : ∀ y ∈ Metric.ball x φ.rOut, dist (v y) (v x) ≤ η) :
    dist (∫ y, φ.normed volume y * v y) (v x) ≤ η := by
  have hi : Integrable (fun y => φ.normed volume y * v y) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left (φ.normed volume) v).trans
        (show Function.support (φ.normed volume) ⊆ Metric.closedBall x φ.rOut by
          rw [φ.support_normed_eq]
          exact Metric.ball_subset_closedBall))).mp
    exact (φ.continuous_normed.continuousOn.mul hv).integrableOn_compact
      (isCompact_closedBall _ _)
  have hφ : Integrable (φ.normed volume) := φ.integrable_normed
  have hn (a : ℝ) : (∫ y, φ.normed volume y * a) = a := by
    rw [integral_mul_const,φ.integral_normed,one_mul]
  rw [dist_eq_norm]
  calc
    _ = ‖∫ y, φ.normed volume y * v y - φ.normed volume y * v x‖ := by
      rw [integral_sub hi (hφ.mul_const _),hn]
    _ ≤ ∫ y, φ.normed volume y * η := by
      apply norm_integral_le_of_norm_le (hφ.mul_const _)
      refine Eventually.of_forall fun y => ?_
      by_cases hy : φ.normed volume y = 0
      · simp [hy]
      have hm : y ∈ Function.support (φ.normed volume) := hy
      rw [φ.support_normed_eq] at hm
      rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed _)]
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact he y hm) (φ.nonneg_normed _)
    _ = η := hn _

/-- Spatial test convergence and interior derivative control identify the
value at every point of every positive time slice. -/
lemma point_of_weak {n : ℕ} {u : ℝ → ℝ × E n → ℝ} {v : ℝ × E n → ℝ}
    (h : Controlled (Ioi 0 ×ˢ univ) u)
    (hv : ∀ p : ℝ × E n, 0 < p.1 → ContinuousAt v p)
    (hw : ∀ s : ℝ, 0 < s → ∀ φ : E n → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun ε => ∫ y, φ y * u ε (s,y)) (𝓝[>] (0:ℝ)) (𝓝 (∫ y, φ y * v (s,y)))) :
    ∀ p ∈ Ioi 0 ×ˢ univ, Tendsto (fun ε => u ε p) (𝓝[>] 0) (𝓝 (v p)) := by
  rintro ⟨s,x⟩ ⟨hs,_⟩
  change 0 < s at hs
  let K := {s} ×ˢ Metric.closedBall x 1
  have hk : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hsub : K ⊆ Ioi 0 ×ˢ univ := by
    rintro ⟨t,y⟩ ⟨ht,_⟩
    change t = s at ht
    exact ⟨ht.symm ▸ hs,mem_univ _⟩
  obtain ⟨C,hC,hb⟩ := h _ hk hsub 1
  have hcv : Continuous (fun y => v (s,y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (hv (s,y) hs).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have he : 0 < η/4 := by positivity
  obtain ⟨r,hr,hvr⟩ := Metric.continuousAt_iff.mp (hcv.continuousAt (x := x)) _ he
  let δ := min 1 (min r (η/4/C))
  have hd : 0 < δ := by unfold δ; positivity
  let φ : ContDiffBump x := ⟨δ/2,δ,half_pos hd,half_lt_self hd⟩
  have hδ : φ.rOut ≤ 1 := min_le_left _ _
  have hm (y) (hy : y ∈ Metric.closedBall x φ.rOut) : (s,y) ∈ K :=
    ⟨rfl,Metric.closedBall_subset_closedBall hδ hy⟩
  have hv' := bump_error φ (fun y => v (s,y)) hcv.continuousOn (η := η/4)
    (fun y hy => (hvr (lt_of_lt_of_le (Metric.mem_ball.mp hy)
      ((min_le_right _ _).trans (min_le_left _ _)))).le)
  have hl := hw s hs _ (φ.continuous_normed (μ := volume)) φ.hasCompactSupport_normed
  filter_upwards [hb,Metric.tendsto_nhds.mp hl _ he] with ε hε hlim
  have hcu : ContinuousOn (fun y => u ε (s,y)) (Metric.closedBall x φ.rOut) := by
    intro y hy
    exact ((hε _ (hm y hy)).1.continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hu' : dist (∫ y, φ.normed volume y * u ε (s,y)) (u ε (s,x)) ≤ η/4 := by
    refine bump_error φ _ hcu ?_
    intro y hy
    have hK : Convex ℝ K := (convex_singleton s).prod (convex_closedBall x 1)
    have hh := hK.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hε z hz).1.differentiableAt (by simp))
      (fun z hz => (show ‖fderiv ℝ (u ε) z‖ ≤ C by
        simpa only [norm_iteratedFDeriv_one] using (hε z hz).2))
      (hm x (Metric.mem_closedBall_self hd.le)) (hm y (Metric.ball_subset_closedBall hy))
    rw [← dist_eq_norm,← dist_eq_norm,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hh
    exact hh.trans ((le_div_iff₀' hC).mp ((Metric.mem_ball.mp hy).le.trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  rw [dist_comm] at hu'
  exact (dist_triangle _ _ _).trans_lt
    ((add_le_add hu' ((dist_triangle _ _ _).trans (add_le_add hlim.le hv'))).trans_lt (by linarith))

end Interior

lemma gaussian_smooth {n : ℕ} (p : ℝ × E n) (hs : 0 < p.1) :
    ContDiffAt ℝ ∞ gaussian p := by
  have hpow : ContDiffAt ℝ ∞ (fun z : ℝ × E n => 4 * Real.pi * z.1) p := by fun_prop
  have hden : ContDiffAt ℝ ∞ (fun z : ℝ × E n => 4 * z.1) p := by fun_prop
  have hnorm : ContDiffAt ℝ ∞ (fun z : ℝ × E n => ‖z.2‖ ^ 2) p :=
    contDiffAt_snd.norm_sq ℝ
  exact (hpow.rpow_const_of_ne (p := -(n : ℝ)/2) (by dsimp; positivity)).mul
    ((hnorm.neg.div hden (by dsimp; positivity)).exp)

/-- Smooth convergence on every compact set at positive backward time, for
each orthonormal identification of the tangent space at the pole. -/
theorem smooth : smoothType := by
  intro M hc hm g a b hab hg V q u hu
  refine ⟨normalMap_exists hc (g b) q,?_⟩
  intro X hX K hK hs
  obtain ⟨h0,hreg,hL⟩ := normal_germ hc hX
  have hctrl : Interior.Controlled (Ioi 0 ×ˢ univ) (scaled b u X) := by
    intro S hS hsub k
    obtain ⟨C,hC,he⟩ := derivativeBounds hc hm g a b hab hg V q u hu X h0 hreg hL
      S hS hsub k
    refine ⟨C,hC,?_⟩
    filter_upwards [scaled_regular hreg hab hu.1 hS hsub,he] with ε hd hb p hp
    exact ⟨hd p hp,hb p hp⟩
  have hp := Interior.point_of_weak (v := gaussian) hctrl
    (fun p h => (gaussian_smooth p h).continuousAt)
    (TerminalWeakGaussian.weak hc hm g a b hab hg V q u hu X h0 hreg hL)
  exact ⟨scaled_regular hreg hab hu.1 hK hs,
    Interior.smooth_convergence (isOpen_Ioi.prod isOpen_univ) hctrl
      (fun p h => gaussian_smooth p h.1) hp hK hs⟩

/-- Vanishing of the terminal weighted entropy. -/
theorem limit : limitType := limit_of_smooth smooth

end IndexGeometry.GEO12.TerminalEntropy
