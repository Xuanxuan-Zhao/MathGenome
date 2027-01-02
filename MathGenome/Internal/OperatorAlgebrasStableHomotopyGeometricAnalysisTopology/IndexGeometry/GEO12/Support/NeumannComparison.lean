import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BoxPoincare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Trace
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.SubcriticalSobolevEmbedding
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.PoincareInequality
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff RealInnerProductSpace
open ExpandedFA.Sobolev ExpandedFA.Sobolev.C1Extension
open ExpandedFA.PartIV.SecondTraceFlat ExpandedFA.PartIV.SecondTraceBound
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
namespace IndexGeometry.GEO12.Neumann
namespace Energy

abbrev H := SpaceValue ℝ 4 ball 1 2
abbrev L := Lp ℝ 2 μ
abbrev d (u : H) (i : I) : L := u.val (coordinateIndex i)
abbrev base (u : H) : L := u.val (zeroIndex 4 1)
theorem bounded : Bornology.IsBounded (ball : Set X) :=
  (Support.Trace.geometry 4 0 1 one_pos).1
local instance : IsFiniteMeasure μ := ⟨by
  rw [Measure.restrict_apply_univ]
  exact bounded.measure_lt_top⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ}

def lower (hp : 2 < p) (u : W r 2 p) : Fin r → H :=
  fun k => Transport.lowerExponent hp.le (orderOnePart (u k))

lemma lower_val (hp : 2 < p) (u : W r 2 p) (k : Fin r) :
    base (lower hp u k) =ᵐ[μ] val u k := by
  apply (Transport.lowerExponent_coe hp.le (orderOnePart (u k)) (zeroIndex 4 1)).trans
  simp only [orderOnePart_apply, orderOneToTwo_zero, val, EventuallyEq.rfl]

lemma lower_grad (hp : 2 < p) (u : W r 2 p) (k : Fin r) (i : I) :
    d (lower hp u k) i =ᵐ[μ] grad₂ u k i := by
  apply (Transport.lowerExponent_coe hp.le (orderOnePart (u k)) (coordinateIndex i)).trans
  have hi : orderOneToTwo (coordinateIndex i) = normalIndex i := by
    apply Subtype.ext
    funext k
    apply Fin.ext
    simp [natIndex, normalIndex, coordinateIndex, orderOneToTwo, boundedIndex,
      apply_ite]
  rw [orderOnePart_apply, hi]
  exact EventuallyEq.rfl

theorem sobolev : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H, MemLp (base u) 4 μ ∧
    (eLpNorm (base u) 4 μ).toReal ≤ C * ‖u‖ := by
  have hc := (Support.Trace.geometry 4 0 1 one_pos).2.isC1Domain
  obtain ⟨C,hC⟩ := Subcritical.bounded_domain_inequality ℝ 4 ball hc bounded 2
    (by norm_num) (by norm_num)
  have he : (Subcritical.criticalExponent 4 2 : ℝ≥0∞) = 4 := by
    have e : Subcritical.criticalExponent 4 2 = 4 := by
      apply NNReal.eq
      rw [Subcritical.criticalExponent_coe (by norm_num)]
      norm_num
    rw [e]; norm_num
  simp only [he, ENNReal.coe_ofNat] at hC
  refine ⟨C, C.coe_nonneg, fun u => ⟨(hC u).1, ?_⟩⟩
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (hC u).2
  erw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (norm_nonneg u)] at ht
  exact ht

def pairing (F : I → X → ℝ) (D : I → X → ℝ) :=
  ∫ x, ∑ i, F i x * D i x ∂μ

lemma pair_inner {F : I → X → ℝ} (h : ∀ i, MemLp (F i) 2 μ) (u : H) :
    pairing F (fun i => d u i) = ∑ i, ⟪d u i, (h i).toLp (F i)⟫ := by
  unfold pairing
  rw [integral_finsetSum]
  case hf => exact fun i _ => (h i).integrable_mul (Lp.memLp (d u i))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(h i).coeFn_toLp] with x hx
  simp [hx]

/-- A square-integrable flux annihilating smooth gradients also annihilates weak gradients. -/
theorem test_H {F : I → X → ℝ} (h : ∀ i, MemLp (F i) 2 μ)
    (hz : ∀ φ, Smooth φ → pairing F (partialTest φ) = 0) (u : H) :
    pairing F (fun i => d u i) = 0 := by
  let P := fun v : H => ∑ i, ⟪d v i, (h i).toLp (F i)⟫
  have hc : Continuous P := continuous_finsetSum _ fun i _ =>
    (continuous_sobolev_component (coordinateIndex i)).inner continuous_const
  have hd := C1Extension.smooth_density ℝ 4 ball
    (Support.Trace.geometry 4 0 1 one_pos).2.isC1Domain
    (bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) 2 (by norm_num)
  rw [pair_inner h]
  apply closure_minimal (s := SmoothUpToBoundary (𝕜 := ℝ) ball 2)
    (t := {v | P v = 0}) _ (isClosed_eq hc continuous_const) (hd u)
  rintro v ⟨φ,hφ,hv⟩
  change P v = 0
  unfold P
  rw [← pair_inner h, ← hz φ (fun _ _ => hφ.contDiffAt)]
  have hi (i : I) : coordinateIndex i = HalfSpace.coordinateIndex i := by
    apply Subtype.ext
    funext k
    apply Fin.ext
    simp [coordinateIndex, HalfSpace.coordinateIndex, boundedIndex, Pi.single_apply, apply_ite]
  have hg (i : I) : d v i =ᵐ[μ] partialTest φ i := by
    unfold d
    rw [hi]
    exact Classical.c1_representative_derivative v φ
      (hφ.of_le (by simp)).contDiffOn hv i
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hg] with x hx
  exact Finset.sum_congr rfl fun i _ => by rw [hx i]

lemma compactLp {f : X → ℝ} (hf : ContinuousOn f closedBall) (q : ℝ≥0∞) :
    MemLp f q μ := by
  obtain ⟨C,hC⟩ := bounded.isCompact_closure.exists_bound_of_continuousOn hf
  apply MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable ball.isOpen.measurableSet) C
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

lemma smoothLp {f : X → ℝ} (hf : Smooth f) (q : ℝ≥0∞) : MemLp f q μ :=
  compactLp (fun x hx => (hf x hx).continuousAt.continuousWithinAt) q

lemma testLp {φ : X → ℝ} (hf : Smooth φ) (i : I) : MemLp (partialTest φ i) 2 μ := by
  apply compactLp
  intro x hx
  exact (((hf x hx).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := (Pi.single i 1 : X)))).continuousWithinAt

variable {g : Cometric} {A : Drift r} {lam K : ℝ}
def coeff (g : Cometric) (i j : I) (x : X) := density g x * g i j x
def flux (g : Cometric) (D : I → X → ℝ) (i : I) (x : X) :=
  ∑ j, coeff g i j x * D j x

lemma fluxLp (hc : ∀ i j, MemLp (coeff g i j) ∞ μ)
    {D : I → X → ℝ} (hd : ∀ i, MemLp (D i) 2 μ) (i : I) :
    MemLp (flux g D i) 2 μ :=
  memLp_finsetSum _ fun j _ => (hc i j).mul (hd j)

lemma flux_pair (D T : I → X → ℝ) :
    pairing (flux g D) T =
      ∫ x, density g x * (∑ i, ∑ j, g i j x * D j x * T i x) ∂μ := by
  unfold pairing flux coeff
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

def cov (A : Drift r) (u : Field r) (D : Gradient r) (k : Fin r) (j : I) (x : X) :=
  D k j x + ∑ l, A k l j x * u l x

lemma covLp (ha : Coulomb g A) (u : W r 1 2) (k : Fin r) (j : I) :
    MemLp (cov A (val u) (grad₁ u) k j) 2 μ :=
  (Lp.memLp (d (u k) j)).add (memLp_finsetSum _ fun l _ =>
    (smoothLp ((ha k l).1 j) ∞).mul (Lp.memLp (base (u l))))

def integrand (g : Cometric) (D T : I → X → ℝ) (x : X) :=
  ∑ i, flux g D i x * T i x

lemma int_flux (hc : ∀ i j, MemLp (coeff g i j) ∞ μ)
    {D T : I → X → ℝ} (hd : ∀ i, MemLp (D i) 2 μ) (ht : ∀ i, MemLp (T i) 2 μ) :
    Integrable (integrand g D T) μ :=
  integrable_finsetSum _ fun i _ => (fluxLp hc hd i).integrable_mul (ht i)

lemma int_sub (D E T : I → X → ℝ) (x : X) :
    integrand g (D - E) T x = integrand g D T x - integrand g E T x := by
  simp only [integrand, flux, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_mul]

lemma pair_sub (hc : ∀ i j, MemLp (coeff g i j) ∞ μ)
    {D E T : I → X → ℝ} (hd : ∀ i, MemLp (D i) 2 μ) (he : ∀ i, MemLp (E i) 2 μ)
    (ht : ∀ i, MemLp (T i) 2 μ) :
    pairing (flux g (D - E)) T = pairing (flux g D) T - pairing (flux g E) T := by
  change (∫ x, integrand g (D - E) T x ∂μ) = _
  simp_rw [int_sub]
  exact integral_sub (int_flux hc hd ht) (int_flux hc he ht)

local instance fourHolder : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

lemma coulomb_const (hc : ∀ i j, MemLp (coeff g i j) ∞ μ) (ha : Coulomb g A)
    (k : Fin r) (c : Fin r → ℝ) {φ : X → ℝ} (hf : Smooth φ) :
    pairing (flux g (fun j x => ∑ l, A k l j x * c l)) (partialTest φ) = 0 := by
  let T := partialTest φ
  have eq (x : X) : integrand g (fun j x => ∑ l, A k l j x * c l) T x =
      ∑ l, integrand g (A k l) T x * c l := by
    unfold integrand flux
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  change (∫ x, integrand g _ T x ∂μ) = 0
  simp_rw [eq]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro l _
    rw [integral_mul_const]
    change pairing (flux g (A k l)) T * c l = 0
    rw [flux_pair, (ha k l).2 φ hf, zero_mul]
  · exact fun l _ => (int_flux hc (fun j => smoothLp ((ha k l).1 j) 2) (testLp hf)).mul_const _

variable {B : Model p} {f : Bulk r p} {h : Edge r B}

lemma weak_difference (hc : ∀ i j, MemLp (coeff g i j) ∞ μ) (ha : Coulomb g A)
    (u v : W r 1 2) (hu : Green g A (val u) (grad₁ u) f h)
    (hv : Green g A (val v) (grad₁ v) f h) (k : Fin r) (c : Fin r → ℝ) (w : H) :
    let D := cov A (val v) (grad₁ v) k - cov A (val u) (grad₁ u) k -
      (fun j x => ∑ l, A k l j x * c l)
    pairing (flux g D) (fun i => d w i) = 0 := by
  let C := fun j x => ∑ l, A k l j x * c l
  have cm (j : I) : MemLp (C j) 2 μ :=
    memLp_finsetSum _ fun l _ => (smoothLp ((ha k l).1 j) 2).mul_const _
  have hm := fun j => (covLp ha v k j).sub (covLp ha u k j)
  apply test_H (fluxLp hc (fun j => (hm j).sub (cm j)))
  intro φ hφ
  erw [pair_sub (D := cov A (val v) (grad₁ v) k - cov A (val u) (grad₁ u) k) hc hm cm (testLp hφ), coulomb_const hc ha k c hφ, sub_zero,
    pair_sub hc (covLp ha v k) (covLp ha u k) (testLp hφ), flux_pair, flux_pair]
  exact sub_eq_zero.mpr ((hv k φ hφ).trans (hu k φ hφ).symm)

lemma green_lower (hp : 2 < p) (u : W r 2 p) (hu : Green g A (val u) (grad₂ u) f h) :
    Green g A (val (lower hp u)) (grad₁ (lower hp u)) f h := by
  intro k φ hφ
  rw [← hu k φ hφ]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (lower_val hp u), ae_all_iff.mpr (lower_grad hp u k)] with x hx hy
  simp only [grad₁, val, base, d] at hx hy ⊢
  simp only [hx, hy]

abbrev Mat := I → I → ℝ
def matrices (lam K : ℝ) : Set Mat :=
  {M | ‖M‖ ≤ K ∧ (∀ i j, M i j = M j i) ∧
    ∀ v : X, lam * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, M i j * v i * v j}

lemma comp_matrices (lam K : ℝ) : IsCompact (matrices lam K) := by
  apply (isCompact_closedBall (0 : Mat) K).of_isClosed_subset
  · unfold matrices
    simp only [ofPred_and, ofPred_forall]
    refine (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_).inter
        (isClosed_iInter fun v => isClosed_le continuous_const ?_)) <;> fun_prop
  · exact fun M hM => Metric.mem_closedBall.mpr (by simpa using hM.1)

lemma det_pos (hl : 0 < lam) {M : Mat} (hm : M ∈ matrices lam K) :
    0 < (Matrix.of M).det := by
  apply Matrix.PosDef.det_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [hm.2.1 j i]
  · intro v hv
    have hp : 0 < ∑ i, (v i)^2 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
    refine (mul_pos hl hp).trans_le ((hm.2.2 v).trans_eq ?_)
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm]

def rootDet (M : Mat) := Real.sqrt (Matrix.of M).det

lemma rootCont : Continuous rootDet := by
  unfold rootDet
  exact Continuous.sqrt (Continuous.matrix_det (by exact continuous_id))

lemma metric_mem (hk : 0 < K) (hg : MetricBounds g lam K) {x : X} (hx : x ∈ closedBall) :
    (fun i j => g i j x) ∈ matrices lam K := by
  refine ⟨(pi_norm_le_iff_of_nonneg hk.le).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hk.le).mpr fun j => ?_, (hg.2 x hx).1, (hg.2 x hx).2.1⟩
  simpa only [norm_iteratedFDeriv_zero] using (hg.2 x hx).2.2 i j 0 (by decide)

/-- Compactness of the pointwise matrix family controls the volume density uniformly. -/
theorem uniform_density (hl : 0 < lam) (hk : 0 < K) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ g, MetricBounds g lam K →
      (∀ x ∈ closedBall, a ≤ density g x ∧ density g x ≤ b) ∧
      ∀ i j, MemLp (coeff g i j) ∞ μ := by
  have hp : ∀ M ∈ matrices lam K, 0 < rootDet M :=
    fun _ h => Real.sqrt_pos.mpr (det_pos hl h)
  have hi := rootCont.continuousOn.inv₀ (fun M h => (hp M h).ne')
  obtain ⟨C,hC⟩ := (comp_matrices lam K).exists_bound_of_continuousOn rootCont.continuousOn
  obtain ⟨D,hD⟩ := (comp_matrices lam K).exists_bound_of_continuousOn hi
  refine ⟨(|C|+1)⁻¹, |D|+1, by positivity, by positivity, fun g hg => ⟨?_,?_⟩⟩
  · intro x hx
    have hm := metric_mem hk hg hx
    exact ⟨inv_anti₀ (hp _ hm)
      ((le_abs_self _).trans ((hC _ hm).trans (by linarith [le_abs_self C]))) |>.trans_eq
      (by simp [density, rootDet]), (le_abs_self _).trans ((hD _ hm).trans (by linarith [le_abs_self D]))⟩
  · intro i j
    apply compactLp
    have hm : ContinuousOn (fun x i j => g i j x) closedBall :=
      continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
        fun x hx => (hg.1 i j x hx).continuousAt.continuousWithinAt
    exact (hi.comp hm (fun _ hx => metric_mem hk hg hx)).mul
      (fun x hx => (hg.1 i j x hx).continuousAt.continuousWithinAt)

abbrev deriv (w : H) (i : I) : X → ℝ := d w i

lemma principal (hl : 0 < lam) (hg : MetricBounds g lam K)
    {a : ℝ} (ha : 0 < a) (hb : ∀ x ∈ closedBall, a ≤ density g x)
    (hc : ∀ i j, MemLp (coeff g i j) ∞ μ) (w : H) (m : I) :
    a * lam * ‖d w m‖ ^ 2 ≤ pairing (flux g (deriv w)) (deriv w) := by
  have he : ‖d w m‖ ^ 2 = ∫ x, (d w m x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [pow_two]
  rw [he, ← integral_const_mul]
  have hm (i) : MemLp (deriv w i) 2 μ := Lp.memLp _
  refine integral_mono_ae (Integrable.const_mul (by
    simp only [pow_two]; exact (hm m).integrable_mul (hm m)) _)
    (int_flux hc hm hm) ?_
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  let v : X := fun i => d w i x
  have hu := subset_closure hx
  have hq := (hg.2 x hu).2.1 v
  have hh : lam * (v m)^2 ≤ quad g x v :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => (v i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ m)) hl.le).trans hq
  change a * lam * (v m)^2 ≤ integrand g (deriv w) (deriv w) x
  rw [mul_assoc]
  refine (mul_le_mul (hb x hu) hh (by positivity) (ha.le.trans (hb x hu))).trans_eq ?_
  simp only [integrand, flux, coeff, quad, Finset.mul_sum, deriv, v,
    mul_assoc, mul_left_comm, mul_comm]

abbrev nrm (q : ℝ≥0∞) (f : X → ℝ) := (eLpNorm f q μ).toReal

lemma holder {p q s : ℝ≥0∞} [ENNReal.HolderTriple p q s]
    {U V : X → ℝ} (hu : MemLp U p μ) (hv : MemLp V q μ) :
    nrm s (fun x => U x * V x) ≤ nrm p U * nrm q V := by
  unfold nrm
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top hv.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hu.aestronglyMeasurable hv.aestronglyMeasurable)

lemma sum_norm {ι : Type} [Fintype ι] {F : ι → X → ℝ} (hf : ∀ i, MemLp (F i) 2 μ) :
    nrm 2 (fun x => ∑ i, F i x) ≤ ∑ i, nrm 2 (F i) := by
  rw [show (fun x => ∑ i, F i x) = ∑ i, F i by ext; simp]
  exact lpNorm_sum_le (f := F) (fun i _ => hf i) (by norm_num : (1 : ℝ≥0∞) ≤ 2)

lemma coeff_bound (hk : 0 < K) (hg : MetricBounds g lam K)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ x ∈ closedBall, a ≤ density g x ∧ density g x ≤ b) (i j : I) (hc : MemLp (coeff g i j) ∞ μ) :
    nrm ∞ (coeff g i j) ≤ b * K := by
  have hm : ∀ᵐ x ∂μ, ‖coeff g i j x‖ ≤ b * K := by
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    have hu := subset_closure hx
    have h := (hg.2 x hu).2.2 i j 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at h
    rw [coeff, norm_mul, Real.norm_eq_abs, abs_of_pos (ha.trans_le (hd x hu).1)]
    exact mul_le_mul (hd x hu).2 h (norm_nonneg _) hb.le
  unfold nrm
  rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hm)).trans_eq (ENNReal.toReal_ofReal (by positivity))

def errorTerm (A : Drift r) (k : Fin r) (U : Field r) (j : I) (x : X) :=
  ∑ l, A k l j x * U l x

lemma errorLp (ha : Coulomb g A) (k : Fin r) {U : Field r} (hu : ∀ l, MemLp (U l) 4 μ)
    (j : I) : MemLp (errorTerm A k U j) 2 μ :=
  memLp_finsetSum _ fun l _ => (smoothLp ((ha k l).1 j) 4).mul (hu l)

lemma drift_bound (hc : ∀ i j, MemLp (coeff g i j) ∞ μ)
    {M R S : ℝ} (hm : 0 ≤ M) (cb : ∀ i j, nrm ∞ (coeff g i j) ≤ M)
    (ha : Coulomb g A) (k : Fin r) {U : Field r} (hu : ∀ l, MemLp (U l) 4 μ)
    (hs : 0 ≤ S) (ub : ∀ l, nrm 4 (U l) ≤ S) (w : H) (hw : ∀ i, ‖d w i‖ ≤ R) :
    |pairing (flux g (errorTerm A k U)) (deriv w)| ≤ 4 * (R * (M * (size A * S))) := by
  have hb (i : I) : nrm 2 (flux g (errorTerm A k U) i) ≤ M * (size A * S) := by
    refine (sum_norm (F := fun j x => coeff g i j x * errorTerm A k U j x)
      (fun j => (hc i j).mul (errorLp ha k hu j))).trans ?_
    have hk : ∑ l, ∑ j, nrm 4 (A k l j) ≤ size A :=
      Finset.single_le_sum (f := fun k => ∑ l, ∑ j, nrm 4 (A k l j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          ENNReal.toReal_nonneg) (Finset.mem_univ k)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hs) hm)
    rw [Finset.sum_comm (f := fun l j => nrm 4 (A k l j)), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (holder (hc i j) (errorLp ha k hu j)).trans
      (mul_le_mul (cb i j) ?_ ENNReal.toReal_nonneg hm)
    rw [Finset.sum_mul]
    refine (sum_norm (F := fun l x => A k l j x * U l x)
      (fun l => (smoothLp ((ha k l).1 j) 4).mul (hu l))).trans ?_
    exact Finset.sum_le_sum fun l _ => (holder (smoothLp ((ha k l).1 j) 4) (hu l)).trans
      (mul_le_mul_of_nonneg_left (ub l) ENNReal.toReal_nonneg)
  have hf := fluxLp hc (errorLp ha k hu)
  rw [show deriv w = fun i => (d w i : X → ℝ) from rfl, pair_inner hf]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hr := (norm_nonneg _).trans (hw 0)
  have ht (i : I) : |⟪d w i, (hf i).toLp _⟫| ≤ R * (M * (size A * S)) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hw i) ?_ (norm_nonneg _) hr)
    rw [Lp.norm_toLp]
    exact hb i
  simpa [I] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)

/-- Subtract both Green identities and use Coulomb to remove any constant from the drift. -/
lemma balance (hc : ∀ i j, MemLp (coeff g i j) ∞ μ) (ha : Coulomb g A)
    (u v : W r 1 2) (hu : Green g A (val u) (grad₁ u) f h)
    (hv : Green g A (val v) (grad₁ v) f h) (k : Fin r) (c : Fin r → ℝ) :
    let w := v - u
    let U : Field r := fun l x => base (w l) x - c l;
    -pairing (flux g (deriv (w k))) (deriv (w k)) =
      pairing (flux g (errorTerm A k U)) (deriv (w k)) := by
  let w := v - u
  let U : Field r := fun l x => base (w l) x - c l
  let C := fun j x => ∑ l, A k l j x * c l
  let D := cov A (val v) (grad₁ v) k - cov A (val u) (grad₁ u) k - C
  have cm (j : I) : MemLp (C j) 2 μ :=
    memLp_finsetSum _ fun l _ => (smoothLp ((ha k l).1 j) 2).mul_const _
  have hm (j : I) : MemLp (D j) 2 μ :=
    ((covLp ha v k j).sub (covLp ha u k j)).sub (cm j)
  have hD : pairing (flux g D) (deriv (w k)) = 0 :=
    weak_difference hc ha u v hu hv k c (w k)
  have hw (i : I) : MemLp (deriv (w k) i) 2 μ := Lp.memLp _
  have he := pair_sub hc hm hw hw
  rw [hD, zero_sub] at he
  refine he.symm.trans ?_
  have hval (l : Fin r) : base (w l) =ᵐ[μ] base (v l) - base (u l) :=
    Lp.coeFn_sub _ _
  have hgrad (j : I) : d (w k) j =ᵐ[μ] d (v k) j - d (u k) j :=
    Lp.coeFn_sub _ _
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hval, ae_all_iff.mpr hgrad] with x hx hy
  refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
  refine Finset.sum_congr rfl fun j _ => congrArg (coeff g i j x * ·) ?_
  change (d (v k) j x + ∑ l, A k l j x * base (v l) x) -
    (d (u k) j x + ∑ l, A k l j x * base (u l) x) - C j x - d (w k) j x =
      ∑ l, A k l j x * (base (w l) x - c l)
  simp only [C, hx, hy, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

def CenterEstimate : Prop := ∃ C : ℝ, 0 < C ∧ ∀ w : H, ∃ c : ℝ,
  MemLp (fun x => base w x - c) 4 μ ∧
    ∀ R : ℝ, (∀ i, ‖d w i‖ ≤ R) → nrm 4 (fun x => base w x - c) ≤ C * R

/-- Test the component attaining the largest coordinate derivative norm.
The drift size already sums over the matrix indices. -/
theorem weak_comparison (sp : CenterEstimate) (hl : 0 < lam) (hk : 0 < K) (r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g, MetricBounds g lam K → ∀ A : Drift r, Coulomb g A →
      size A < δ → ∀ (f : Bulk r p) (h : Edge r B) (u v : W r 1 2),
      Green g A (val u) (grad₁ u) f h → Green g A (val v) (grad₁ v) f h →
      ∃ c : Fin r → ℝ, ∀ k, val v k =ᵐ[μ] fun x => val u k x + c k := by
  obtain ⟨C,hC,hsp⟩ := sp
  obtain ⟨a,b,ha,hb,hab⟩ := uniform_density hl hk
  refine ⟨a * lam / (4 * (b * K) * C), by positivity, ?_⟩
  intro g hg A hA hsmall f h u v hu hv
  obtain ⟨hd,hc⟩ := hab g hg
  let w := v - u
  choose c cm cb using fun l => hsp (w l)
  let U : Field r := fun l x => base (w l) x - c l
  refine ⟨c, fun l => ?_⟩
  let : Nonempty (Fin r) := ⟨l⟩
  obtain ⟨⟨k,m⟩,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r × I))
    (fun z => ‖d (w z.1) z.2‖) Finset.univ_nonempty
  let R := ‖d (w k) m‖
  have hr : 0 ≤ R := norm_nonneg _
  have hR (j i) : ‖d (w j) i‖ ≤ R := hmax (j,i) (Finset.mem_univ _)
  have hp := principal hl hg ha (fun x hx => (hd x hx).1) hc (w k) m
  have he := drift_bound hc (mul_pos hb hk).le
    (fun i j => coeff_bound hk hg ha hb hd i j (hc i j)) hA k (U := U) cm
    (mul_nonneg hC.le hr) (fun j => cb j R (hR j)) (w k) (hR k)
  have hbal : -pairing (flux g (deriv (w k))) (deriv (w k)) =
      pairing (flux g (errorTerm A k U)) (deriv (w k)) := balance hc hA u v hu hv k c
  rw [← hbal, abs_neg] at he
  have hz : R = 0 := by
    by_contra hn
    have hs := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp hsmall)
      (sq_pos_of_ne_zero hn)
    exact (not_lt_of_ge (hp.trans ((le_abs_self _).trans he))) (by
      change 4 * (R * (b * K * (size A * (C * R)))) < a * lam * R^2
      linarith only [hs])
  have hzero := cb l R (hR l)
  rw [hz, mul_zero] at hzero
  have hu0 : lpNorm (U l) 4 μ = 0 := le_antisymm hzero ENNReal.toReal_nonneg
  have hv0 := (lpNorm_eq_zero (cm l) (by norm_num)).mp hu0
  have hw : base (w l) =ᵐ[μ] base (v l) - base (u l) := Lp.coeFn_sub _ _
  filter_upwards [hv0,hw] with x hx hy
  change base (v l) x = base (u l) x + c l
  change base (w l) x - c l = 0 at hx
  rw [hy,Pi.sub_apply] at hx
  linarith

theorem comparison_of_center (sp : CenterEstimate) :
    Specs.IndexGeometry.GEO12.Neumann.comparison := by
  intro p _ hp _ r B lam K hl hk
  obtain ⟨δ,hδ,hcmp⟩ := weak_comparison (B := B) sp hl hk r
  refine ⟨δ,hδ,?_⟩
  intro g hg A ha hs f h u hu
  have hc := fun v => hcmp g hg A ha hs f h (lower hp u) v (green_lower hp u hu)
  constructor
  · intro v hv
    obtain ⟨c,he⟩ := hc v hv
    refine ⟨c,fun k => (he k).trans ?_⟩
    exact (lower_val hp u k).add (EventuallyEq.rfl (f := fun _ => c k))
  · intro v hv
    obtain ⟨c,he⟩ := hc _ (green_lower hp v hv)
    refine ⟨c, fun k => (lower_val hp v k).symm.trans ((he k).trans ?_)⟩
    exact (lower_val hp u k).add (EventuallyEq.rfl (f := fun _ => c k))

open private JointAnalysis.AN11.power_bound JointAnalysis.AN11.grad from
  MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BoxPoincare
open private ExpandedFA.Sobolev.HalfSpace.exists_coordinate_of_ne_zero from
  MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.HalfSpaceExtension

abbrev Y := EuclideanSpace ℝ (Fin 4)
abbrev unit : TopologicalSpace.Opens Y := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
abbrev ν := volume.restrict (unit : Set Y)
abbrev forget : Y ≃L[ℝ] X := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)
lemma mp : MeasurePreserving forget ν μ := by
  have he : (unit : Set Y) = forget ⁻¹' (ball : Set X) := by
    ext x
    change x ∈ Metric.ball (0 : Y) 1 ↔ ∑ j, (x j - (0 : X) j)^2 < (1 : ℝ)^2
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq]
    simp
  unfold ν
  rw [he]
  exact (PiLp.volume_preserving_ofLp I).restrict_preimage ball.isOpen.measurableSet

local instance : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
local instance : NeZero ν := ⟨by
  intro h
  have h0 : ν Set.univ = 0 := by rw [h]; rfl
  rw [Measure.restrict_apply_univ] at h0
  exact (unit.isOpen.measure_pos volume ⟨0,Metric.mem_ball_self one_pos⟩).ne' h0⟩

def tuple (D : I → X → ℝ) (x : X) : Y := WithLp.toLp 2 (fun i => D i x)

lemma tuple_norm (w : H) : (eLpNorm (tuple (deriv w)) 2 μ).toReal ≤ ∑ i, ‖d w i‖ := by
  let F := fun i x => EuclideanSpace.single i (d w i x)
  have hm (i : I) : MemLp (F i) 2 μ :=
    (Lp.memLp (d w i)).congr_norm ((Subcritical.euclideanSingle_continuous i).comp_aestronglyMeasurable
      (Lp.memLp (d w i)).aestronglyMeasurable)
        (Eventually.of_forall fun x => (PiLp.norm_single 2 (fun _ : I => ℝ) i (d w i x)).symm)
  have he : tuple (deriv w) = ∑ i, F i := by
    funext x
    rw [Finset.sum_apply]
    exact Subcritical.euclideanTuple_eq_sum _
  rw [he]
  refine (lpNorm_sum_le (f := F) (fun i _ => hm i) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Lp.norm_def, lpNorm, eLpNorm_congr_norm_ae (hm i).aestronglyMeasurable
    (Lp.memLp (d w i)).aestronglyMeasurable
    (Eventually.of_forall fun x => PiLp.norm_single 2 (fun _ : I => ℝ) i (d w i x))]

lemma coord_eq (i : I) : coordinateIndex i = HalfSpace.coordinateIndex i := by
  apply Subtype.ext
  funext k
  apply Fin.ext
  simp [coordinateIndex, HalfSpace.coordinateIndex, boundedIndex, Pi.single_apply, apply_ite]

lemma smooth_grad (w : H) (φ : X → ℝ) (hf : ContDiff ℝ 1 φ)
    (hw : base w =ᵐ[μ] φ) :
    JointAnalysis.AN11.grad (φ ∘ forget) =ᵐ[ν] tuple (deriv w) ∘ forget := by
  have hg (i : I) : d w i =ᵐ[μ] partialTest φ i := by
    unfold d
    rw [coord_eq]
    exact Classical.c1_representative_derivative w φ hf.contDiffOn hw i
  filter_upwards [mp.quasiMeasurePreserving.ae (ae_all_iff.mpr hg)] with y hy
  ext i
  change fderiv ℝ (φ ∘ forget) y (P102.U4.coordinateVector 4 i) = d w i (forget y)
  rw [fderiv_comp y (hf.differentiable (by simp) _) (forget.differentiableAt), hy i]
  have hi : forget (P102.U4.coordinateVector 4 i) = Pi.single i 1 := by
    ext j
    simp [forget, P102.U4.coordinateVector, EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [forget.hasFDerivAt.fderiv]
  exact congrArg (fderiv ℝ φ (forget y)) hi


def mean (w : H) := ⨍ x, base w x ∂μ
def Pconst := Metric.diam (unit : Set Y) * 2^4

/-- Transfer the convex-domain estimate through the volume-preserving coordinate map. -/
lemma smooth_poincare (w : H) (φ : X → ℝ) (hf : ContDiff ℝ 1 φ)
    (hw : base w =ᵐ[μ] φ) :
    nrm 2 (fun x => base w x - mean w) ≤ Pconst * ∑ i, ‖d w i‖ := by
  let f := φ ∘ forget
  have hf' : ContDiff ℝ 1 f := hf.comp forget.contDiff
  have hm : MemLp φ 2 μ := (Lp.memLp (base w)).ae_eq hw
  have hi : Integrable f ν := mp.integrable_comp_of_integrable (hm.integrable (by norm_num))
  have hv : ν.real Set.univ = μ.real Set.univ := by
    simp only [Measure.real, ← mp.measure_preimage MeasurableSet.univ.nullMeasurableSet,
      Set.preimage_univ]
  have hav : (⨍ y, f y ∂ν) = mean w := by
    rw [mean, average_eq, average_eq, hv, integral_congr_ae hw]
    exact congrArg (fun z : ℝ => (μ.real Set.univ)⁻¹ • z)
      (mp.integral_comp forget.toHomeomorph.measurableEmbedding φ)
  have hg := smooth_grad w φ hf hw
  have hgm : MemLp (tuple (deriv w)) 2 μ :=
    Subcritical.euclideanTuple_memLp (deriv w) (fun i => Lp.memLp _)
  have hga := (hgm.aestronglyMeasurable.comp_quasiMeasurePreserving mp.quasiMeasurePreserving).congr hg.symm
  have he : eLpNorm (fun x => f x - ⨍ y, f y ∂ν) 2 ν ≤
      ENNReal.ofReal (Metric.diam (unit : Set Y)) * ((2:ℝ≥0∞)^4 *
        eLpNorm (JointAnalysis.AN11.grad f) 2 ν) := by
    have hq : 1 ≤ (2 : ℝ≥0∞).toReal := by norm_num
    have hq0 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hb : Bornology.IsBounded (unit : Set Y) := Metric.isBounded_ball
    have hc : Convex ℝ (unit : Set Y) := convex_ball _ _
    have H := JointAnalysis.AN11.power_bound (Ω := unit) hb hc hf'.contDiffOn hi hq
    erw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
      (hi.aestronglyMeasurable.sub aestronglyMeasurable_const),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hga]
    have hn : 0 ≤ 1 / (2 : ℝ≥0∞).toReal := by positivity
    refine (ENNReal.rpow_le_rpow H hn).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hn, ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hn]
    gcongr
    exact (ENNReal.rpow_le_rpow_of_exponent_le (by exact one_le_pow₀ (by norm_num))
      (one_div_le_one_div_of_le zero_lt_one hq)).trans (by simp)
  rw [hav, eLpNorm_congr_ae hg, eLpNorm_comp_measurePreserving hgm.aestronglyMeasurable mp] at he
  have heq : eLpNorm (fun x => f x - mean w) 2 ν =
      eLpNorm (fun x => base w x - mean w) 2 μ := by
    refine Eq.trans (eLpNorm_comp_measurePreserving (hm.aestronglyMeasurable.sub
      (aestronglyMeasurable_const (b := mean w))) mp) ?_
    exact eLpNorm_congr_ae (hw.symm.sub (EventuallyEq.rfl (f := fun _ => mean w)))
  rw [heq] at he
  have ht := ENNReal.toReal_mono (by have := hgm.eLpNorm_ne_top; finiteness) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal Metric.diam_nonneg,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (tuple_norm w) (by positivity))

lemma oneH : ∃ e : H, (base e =ᵐ[μ] fun _ => 1) ∧ ∀ i, d e i = 0 := by
  obtain ⟨e,he,hg⟩ := Classical.c1_mem_sobolev (Ω := ball) (p := 2)
    (fun _ => (1 : ℝ)) contDiffOn_const (memLp_const _) (fun j => by simp)
  refine ⟨e, he, fun i => ?_⟩
  unfold d
  rw [coord_eq]
  apply Lp.ext
  refine (hg i).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 μ).symm)
  simp
  exact EventuallyEq.rfl

lemma continuous_mean {e : H} (he : base e =ᵐ[μ] fun _ => 1) : Continuous mean := by
  have h : mean = fun w => (μ.real Set.univ)⁻¹ • ⟪base w, base e⟫ := by
    funext w
    rw [mean, average_eq, L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp [hx]
  rw [h]
  have hc : Continuous base := continuous_sobolev_component (zeroIndex 4 1)
  have hi : Continuous (fun w : H => ⟪base w, base e⟫) := hc.inner continuous_const
  exact (continuous_const (y := (μ.real Set.univ)⁻¹)).smul hi

lemma centered_base {e : H} (he : base e =ᵐ[μ] fun _ => 1) (w : H) :
    base (w - mean w • e) =ᵐ[μ] fun x => base w x - mean w := by
  change (base w - mean w • base e : L) =ᵐ[μ] _
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [Lp.coeFn_smul (mean w) (base e), he] with x hx hy
  simp [hx,hy]

lemma poincare {e : H} (he : base e =ᵐ[μ] fun _ => 1) (w : H) :
    ‖base (w - mean w • e)‖ ≤ Pconst * ∑ i, ‖d w i‖ := by
  have hc : Continuous (fun w : H => ‖base (w - mean w • e)‖) :=
    ((continuous_sobolev_component (zeroIndex 4 1)).comp
      (continuous_id.sub ((continuous_mean he).smul continuous_const))).norm
  have hd : Continuous (fun w : H => Pconst * ∑ i, ‖d w i‖) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_sobolev_component (coordinateIndex i)).norm)
  have hs := C1Extension.smooth_density ℝ 4 ball
    (Support.Trace.geometry 4 0 1 one_pos).2.isC1Domain
    (bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    2 (by norm_num)
  apply closure_minimal (s := SmoothUpToBoundary (𝕜 := ℝ) ball 2)
    _ (isClosed_le hc hd) (hs w)
  rintro v ⟨φ,hφ,hv⟩
  change ‖base (v - mean v • e)‖ ≤ Pconst * ∑ i, ‖d v i‖
  rw [Lp.norm_def, eLpNorm_congr_ae (centered_base he v)]
  exact smooth_poincare v φ (hφ.of_le (by simp)) hv

/-- Apply the four-dimensional Sobolev estimate after removing the Euclidean average. -/
theorem center : CenterEstimate := by
  obtain ⟨e,he,hg⟩ := oneH
  obtain ⟨C,hC,hb⟩ := sobolev
  have hp : 0 ≤ Pconst := by unfold Pconst; positivity
  let N : ℝ := Fintype.card (DerivativeIndex 4 1)
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨C * (N * (Pconst * 4 + 1)) + 1, by positivity, fun w => ?_⟩
  let v := w - mean w • e
  have hv := centered_base he w
  obtain ⟨hm,ht⟩ := hb v
  refine ⟨mean w, hm.ae_eq hv, fun R hr => ?_⟩
  have hR := (norm_nonneg _).trans (hr 0)
  have hd : ∑ i, ‖d w i‖ ≤ 4 * R := by
    simpa [I] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  have hnorm (α : DerivativeIndex 4 1) : ‖v.val α‖ ≤ (Pconst * 4 + 1) * R := by
    by_cases hz : α = zeroIndex 4 1
    · subst α
      refine (poincare he w).trans ((mul_le_mul_of_nonneg_left hd hp).trans ?_)
      nlinarith
    obtain ⟨i,hi⟩ := ExpandedFA.Sobolev.HalfSpace.exists_coordinate_of_ne_zero α hz
    rw [hi, ← coord_eq]
    change ‖d w i - mean w • d e i‖ ≤ _
    rw [hg, smul_zero, sub_zero]
    exact (hr i).trans (le_mul_of_one_le_left hR (by linarith))
  have hsum : ‖v‖ ≤ N * ((Pconst * 4 + 1) * R) := by
    change ‖v.val‖ ≤ _
    rw [PiLp.norm_eq_of_L1]
    simpa [N] using Finset.sum_le_sum (s := Finset.univ) (fun α _ => hnorm α)
  unfold nrm
  rw [← eLpNorm_congr_ae hv]
  exact ht.trans ((mul_le_mul_of_nonneg_left hsum hC).trans (by
    simp only [add_mul, one_mul, mul_assoc]
    linarith))

end Energy

theorem comparison : Specs.IndexGeometry.GEO12.Neumann.comparison :=
  Energy.comparison_of_center Energy.center

end IndexGeometry.GEO12.Neumann
