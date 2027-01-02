import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BoundaryHodgeLocalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BoundaryHodgePatches
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FourierSobolev.P102.U4.WholeSpaceDensity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import MathGenome.Internal.FourierSobolev.P102.U4.LocalConvolution
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskRellich
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryHodge

noncomputable section
open MeasureTheory Set P201Specs
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.Support.BoundaryHodge
open IndexGeometry.GEO12.BoundaryHodge
variable {I : Type} [TopologicalSpace I] {g : Metrics I}
  {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def size (f : Data k p) : ℝ := (∑ i, ∑ j, ‖f.1 i j‖) + ‖f.2‖

theorem size_nonneg (f : Data k p) : 0 ≤ size f := by
  unfold size
  positivity

theorem scale {t : I} {a : Field p} {f : Data k p} (h : Absolute g t a f)
    (c : ℝ) : Absolute g t (c • a) (c • f) := by
  have ha : ∀ᵐ x ∂μ, ∀ i, (c • a) i x = c * a i x :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul c (a i)
  have hs (u : Scalar k p) : ∀ᵐ x ∂μ, P102.U4.sobolevUnderlying (c • u) x =
      c * P102.U4.sobolevUnderlying u x :=
    Lp.coeFn_smul c (P102.U4.sobolevUnderlying u)
  constructor
  · intro i j φ hφ hφs
    refine Eq.trans ?_ ((congrArg (c * ·) (h.1 i j φ hφ hφs)).trans ?_)
    · rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hs (f.1 i j)] with x hx
      change P102.U4.sobolevUnderlying (c • f.1 i j) x * φ x = _
      rw [hx, mul_assoc]
    · rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      rw [hx i, hx j, mul_sub, mul_assoc, mul_assoc]
  · intro φ hφ
    refine Eq.trans ?_ ((congrArg (c * ·) (h.2 φ hφ)).trans ?_)
    · rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hs f.2] with x hx
      change g.density t x * P102.U4.sobolevUnderlying (c • f.2) x * φ x = _
      rw [hx]
      ring
    · rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      rw [mul_left_comm]
      congr 1
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hx j]
      ring

theorem norm_le_size (f : Data k p) : ‖f‖ ≤ size f := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (size_nonneg f)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (size_nonneg f)).mpr fun j => ?_) ?_
  · unfold size
    apply le_add_of_le_of_nonneg _ (norm_nonneg _)
    exact le_trans (Finset.single_le_sum (f := fun l => ‖f.1 i l‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun m => ∑ l, ‖f.1 m l‖)
        (fun _ _ => by positivity) (Finset.mem_univ i))
  · unfold size
    exact le_add_of_nonneg_left (by positivity)

variable [CompactSpace I]

def ClosedSystem (g : Metrics I) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  IsClosed {z : (I × Field p) × Data k p | Absolute g z.1.1 z.1.2 z.2}

def NoKernel (g : Metrics I) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ t (a : Field p), Absolute g t a (0 : Data k p) → a = 0

/-- Compactness is only needed for unit fields with bounded data. Project
their closed graph off the compact coordinates to separate the data from zero. -/
theorem lowerBound (hc : ClosedSystem g k p) (hn : NoKernel g k p)
    {K : Set (Field p)} (hK : IsCompact K)
    (hb : ∀ t (a : Field p) (f : Data k p), Absolute g t a f →
      ‖a‖ = 1 → ‖f‖ ≤ 1 → a ∈ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t (a : Field p) (f : Data k p), Absolute g t a f →
      ε * ‖a‖ ≤ ‖f‖ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S := {z : (I × K) × Data k p | Absolute g z.1.1 z.1.2.val z.2 ∧ ‖z.1.2.val‖ = 1}
  have hS : IsClosed S := by
    exact (IsClosed.preimage (f := fun z : (I × K) × Data k p =>
      ((z.1.1, z.1.2.val), z.2)) (by fun_prop) hc).inter
      (isClosed_eq (by fun_prop : Continuous (fun z : (I × K) × Data k p =>
        ‖z.1.2.val‖)) continuous_const)
  have h0 : (0 : Data k p) ∈ (Prod.snd '' S)ᶜ := by
    rintro ⟨⟨⟨t,a⟩,f⟩, ⟨ha,he⟩, rfl⟩
    change ‖a.val‖ = 1 at he
    rw [hn t a.val ha, norm_zero] at he
    exact zero_ne_one he
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp
    (isClosedMap_snd_of_compactSpace S hS).isOpen_compl _ h0
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  intro t a f ha
  by_cases hz : a = 0
  · simp [hz]
  have hp' := norm_pos_iff.mpr hz
  by_contra! h
  have hf : ‖‖a‖⁻¹ • f‖ < min δ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖a‖⁻¹), inv_mul_lt_iff₀ hp']
    rwa [mul_comm]
  have he : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖a‖⁻¹), inv_mul_cancel₀ hp'.ne']
  have hm := hb t _ _ (scale ha ‖a‖⁻¹) he (hf.trans_le (min_le_right _ _)).le
  have hmem : ‖a‖⁻¹ • f ∈ Metric.ball (0 : Data k p) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hf.trans_le (min_le_left _ _)
  exact hsub hmem
    ⟨((t, ⟨_,hm⟩), _), ⟨scale ha _,he⟩, rfl⟩

theorem compactScalar (hp : p < ⊤) (A : Set (Scalar (k+1) p))
    (hA : Bornology.IsBounded A) :
    IsCompact (closure (P102.U4.sobolevUnderlying '' A)) := by
  obtain ⟨q,rfl⟩ : ∃ q : NNReal, (q : ℝ≥0∞) = p := ⟨_, ENNReal.coe_toNNReal hp.ne⟩
  let disk : A056.Disk (3+1) := ⟨by decide, 0, 1, one_pos⟩
  obtain ⟨J,_,hJ,hK⟩ := JointAnalysis.AN11.rellichLebesgue ℝ 3 ball
    disk.isBoundedLipschitzOpen (k+1) 0 (by omega) q q
    (by apply sub_lt_self; simp; positivity)
  apply ((hK A hA).image (P102.U4.sobolevUnderlyingCLM (𝕜 := ℝ) ball 0 q).continuous).closure_of_subset
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨J u, subset_closure ⟨u,hu,rfl⟩, Lp.ext (hJ u)⟩

def Gaffney (g : Metrics I) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ t (a : Field p) (f : Data k p), Absolute g t a f →
    ∃ u : Form (k+1) p, underlying u = a ∧ (∑ i, ‖u i‖) ≤ B * (‖a‖ + ‖f‖)

theorem removeLowerOrder (hp : p < ⊤) (hc : ClosedSystem g k p)
    (hn : NoKernel g k p) (hg : Gaffney g k p) : Estimate g k p := by
  obtain ⟨B,hB,hg⟩ := hg
  let A := Metric.closedBall (0 : Scalar (k+1) p) (B * 2)
  have hK := isCompact_pi_infinite (fun _ : D => compactScalar hp A Metric.isBounded_closedBall)
  have hb : ∀ t (a : Field p) (f : Data k p), Absolute g t a f →
      ‖a‖ = 1 → ‖f‖ ≤ 1 → a ∈ {a | ∀ i : D, a i ∈ closure (P102.U4.sobolevUnderlying '' A)} := by
    intro t a f ha he hf
    obtain ⟨u,rfl,hu⟩ := hg t a f ha
    intro i
    apply subset_closure
    refine ⟨u i, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Finset.single_le_sum (f := fun j => ‖u j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (hu.trans (mul_le_mul_of_nonneg_left (by linarith) hB.le))
  obtain ⟨ε,hε,hl⟩ := lowerBound hc hn hK hb
  refine ⟨B * (ε⁻¹ + 1), by positivity, ?_⟩
  intro t r a f h
  choose u hu hv using fun l => hg t (a l) (f l) (h l)
  refine ⟨u, hu, ?_⟩
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  apply (hv l).trans
  rw [mul_assoc, add_mul, one_mul]
  have hle := norm_le_size (f l)
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((le_inv_mul_iff₀ hε).mpr ((hl t _ _ (h l)).trans hle)) hle) hB.le


omit [CompactSpace I] in
theorem exact_zero {t : I} {a : Field p} (ha : Absolute g t a (0 : Data k p))
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (he : ∀ i, (a i : X → ℝ) =ᵐ[μ] partialAt φ i) : a = 0 := by
  let K := Metric.closedBall (0 : X) 1
  let e := fun x => g.density t x *
    ∑ i, ∑ j, g.inv t x i j * partialAt φ j x * partialAt φ i x
  have hdet : ContinuousOn (fun x => (g.inv t x).det) K := by
    simp_rw [Matrix.det_apply']
    exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => (g.smooth t (σ i) i).continuousOn)
  have hd : ContinuousOn (g.density t) K :=
    hdet.sqrt.inv₀ fun x hx => (Real.sqrt_pos.mpr (g.positive t x hx).det_pos).ne'
  have hf (i : D) : ContinuousOn (partialAt φ i) K :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hc : ContinuousOn e K := hd.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ =>
      (((g.smooth t i j).continuousOn).mul (hf j)).mul (hf i))
  have hi : Integrable e μ :=
    (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have hm : ∀ᵐ x ∂μ, x ∈ K := (ae_restrict_mem ball.isOpen.measurableSet).mono
    fun _ hx => Metric.ball_subset_closedBall hx
  have hpos (x : X) (hx : x ∈ K) (hne : (fun i => partialAt φ i x) ≠ 0) : 0 < e x := by
    apply mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (g.positive t x hx).det_pos))
    have hh := (g.positive t x hx).dotProduct_mulVec_pos hne
    simp only [star_trivial, dotProduct, Matrix.mulVec] at hh
    simp_rw [← Finset.sum_mul]
    simpa only [mul_comm] using hh
  have hn : 0 ≤ᵐ[μ] e := by
    filter_upwards [hm] with x hx
    by_cases h : (fun i => partialAt φ i x) = 0
    · have hz (i : D) : partialAt φ i x = 0 := congrFun h i
      simp [e, hz]
    exact (hpos x hx h).le
  have hz : ∫ x, e x ∂μ = 0 := by
    refine Eq.trans ?_ ((ha.2 φ hφ).symm.trans ?_)
    · apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr he] with x hx
      simp only [e, hx]
    · change (∫ x, g.density t x * (0 : P201Specs.Lp ℝ ball p) x * φ x ∂μ) = 0
      refine Eq.trans (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_) (integral_zero _ _ )
      filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
      rw [hx]; simp
  funext i
  apply Lp.ext
  filter_upwards [hm, (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz, he i, Lp.coeFn_zero ℝ p μ] with x hx h0 hx' hz0
  have hv : (fun j => partialAt φ j x) = 0 := by
    by_contra hne
    exact (hpos x hx hne).ne' h0
  exact (hx'.trans (congrFun hv i)).trans hz0.symm

open private K radial Pair pair_mul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BoundaryHodgePatches

variable {Z : Type} [TopologicalSpace Z]

private theorem pair_sum {F : D → Z → X → ℝ} (h : ∀ i, Pair (F i)) :
    Pair (fun z x => ∑ i, F i z x) := by
  refine ⟨fun z => integrable_finsetSum _ (fun i _ => (h i).1 z), ?_⟩
  exact (continuous_finsetSum _ (fun i _ => (h i).2)).congr fun z =>
    (integral_finsetSum _ (fun i _ => (h i).1 z)).symm

private theorem closedAll {A : Sort*} {P : Z → A → Prop}
    (h : ∀ a, IsClosed {z | P z a}) : IsClosed {z | ∀ a, P z a} := by
  rw [ofPred_forall]
  exact isClosed_iInter h

private abbrev State (I : Type) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  (I × Field p) × Data k p

omit [CompactSpace I] in
private theorem coeff (g : Metrics I) {t : Z → I} (ht : Continuous t) (i j : D) :
    Continuous (fun y : Z × ↥K => g.inv (t y.1) y.2 i j) := by
  have H := (g.jets 0 i j).comp_continuous
    (f := fun y : Z × ↥K => (t y.1, y.2.val)) (by fun_prop) (fun y => ⟨trivial,y.2.property⟩)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => X) ℝ 0).continuous.comp H).congr
    fun y => iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (s := K) (x := y.2.val) (f := fun x => g.inv (t y.1) x i j) 0

omit [CompactSpace I] in
private theorem densityCont (g : Metrics I) {t : Z → I} (ht : Continuous t) :
    Continuous (fun y : Z × ↥K => g.density (t y.1) y.2) := by
  have h : Continuous (fun y : Z × ↥K => (g.inv (t y.1) y.2).det) := by
    simp_rw [Matrix.det_apply']
    exact continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => coeff g ht (σ i) i)
  exact h.sqrt.inv₀ fun y => (Real.sqrt_pos.mpr (g.positive _ _ y.2.property).det_pos).ne'

omit [CompactSpace I] in
theorem closedSystem (g : Metrics I) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ClosedSystem g k p := by
  let S := State I k p
  have hu (i : D) : Continuous (fun z : S => z.1.2 i) := by fun_prop
  have ht : Continuous (fun z : S => z.1.1) := by fun_prop
  have hx : Continuous (fun y : S × ↥K => y.2.val) := by fun_prop
  have hd := densityCont g ht
  have hφ' {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : D) :
      Continuous (fun y : S × ↥K => partialAt φ i y.2) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).comp hx
  have hs := (P102.U4.sobolevUnderlyingCLM (𝕜 := ℝ) ball k p).continuous
  unfold ClosedSystem Absolute
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · apply closedAll
    intro i
    apply closedAll
    intro j
    apply closedAll
    intro φ
    apply closedAll
    intro hφ
    apply closedAll
    intro _
    apply isClosed_eq
    · exact (pair_mul (hs.comp (show Continuous (fun z : S => z.2.1 i j) by fun_prop))
        (fun _ => φ) (hφ.continuous.comp hx)).2
    · have hi := pair_mul (hu i) (fun _ => partialAt φ j) (hφ' hφ j)
      have hj := pair_mul (hu j) (fun _ => partialAt φ i) (hφ' hφ i)
      exact (hi.2.sub hj.2).congr fun z => (integral_sub (hi.1 z) (hj.1 z)).symm
  · apply closedAll
    intro φ
    apply closedAll
    intro hφ
    apply isClosed_eq
    · have hh := pair_mul (hs.comp (show Continuous (fun z : S => z.2.2) by fun_prop))
        (fun z x => g.density z.1.1 x * φ x) (hd.mul (hφ.continuous.comp hx))
      refine hh.2.congr fun z => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change P102.U4.sobolevUnderlying z.2.2 x * _ = _
      ring
    · have H (i j : D) := pair_mul (hu j)
        (fun z x => g.density z.1.1 x * g.inv z.1.1 x i j * partialAt φ i x)
        ((hd.mul (coeff g ht i j)).mul (hφ' hφ i))
      have HH := pair_sum (fun i => pair_sum (H i))
      refine HH.2.congr fun z => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

omit [CompactSpace I] in
theorem transportKernel {q : ℝ≥0∞} [Fact (1 ≤ q)] {m : ℕ} {a : Field p} {b : Field q}
    {t : I} (ha : Absolute g t a (0 : Data k p))
    (he : ∀ i, (b i : X → ℝ) =ᵐ[μ] (a i : X → ℝ)) :
    Absolute g t b (0 : Data m q) := by
  have hz : ((0 : P201Specs.Lp ℝ ball q) : X → ℝ) =ᵐ[μ]
      ((0 : P201Specs.Lp ℝ ball p) : X → ℝ) :=
    (Lp.coeFn_zero ℝ q μ).trans (Lp.coeFn_zero ℝ p μ).symm
  constructor
  · intro i j φ hφ hs
    refine Eq.trans ?_ ((ha.1 i j φ hφ hs).trans ?_)
    · exact integral_congr_ae (hz.mul Filter.EventuallyEq.rfl)
    · apply integral_congr_ae
      filter_upwards [he i, he j] with x hi hj
      rw [hi,hj]
  · intro φ hφ
    refine Eq.trans ?_ ((ha.2 φ hφ).trans ?_)
    · exact integral_congr_ae ((Filter.EventuallyEq.rfl.mul hz).mul Filter.EventuallyEq.rfl)
    · apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr he] with x hx
      simp only [hx]

/-- At order four the strict Rellich exponent condition holds even when
the initial integrability is arbitrarily close to one. -/
theorem toSquare (hp : p < ⊤) (u : Form 4 p) :
    ∃ b : Field 2, ∀ i, (b i : X → ℝ) =ᵐ[μ] (underlying u i : X → ℝ) := by
  obtain ⟨q,rfl⟩ : ∃ q : NNReal, (q : ℝ≥0∞) = p := ⟨_, ENNReal.coe_toNNReal hp.ne⟩
  let disk : A056.Disk (3+1) := ⟨by decide, 0, 1, one_pos⟩
  let : Fact (1 ≤ ((2 : NNReal) : ℝ≥0∞)) := ⟨by norm_num⟩
  have H := JointAnalysis.AN11.rellichLebesgue ℝ 3 ball
    disk.isBoundedLipschitzOpen 4 0 (by decide) q 2
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at H
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Fact.out : 1 ≤ (q : ℝ≥0∞))
  obtain ⟨J,_,hJ,_⟩ := H (by
    norm_num
    have he := one_div_le_one_div_of_le zero_lt_one hq
    norm_num at he
    linarith)
  exact ⟨fun i => P102.U4.sobolevUnderlying (J (u i)), fun i => hJ (u i)⟩

omit [CompactSpace I] in
theorem kernelOfSquare (hp : p < ⊤) (hg : Gaffney g 3 p)
    (hn : NoKernel g 0 2) : NoKernel g k p := by
  intro t a ha
  obtain ⟨_,_,h⟩ := hg
  obtain ⟨u,hu,_⟩ := h t a 0 (transportKernel ha (fun _ => Filter.EventuallyEq.rfl))
  obtain ⟨b,hb⟩ := toSquare hp u
  rw [hu] at hb
  have h0 := hn t b (transportKernel ha hb)
  rw [h0] at hb
  funext i
  exact Lp.ext (hb i).symm

theorem estimateOfSquare (hp : p < ⊤) (hg : ∀ m, Gaffney g m p)
    (hn : NoKernel g 0 2) : Estimate g k p :=
  removeLowerOrder hp (closedSystem g k p) (kernelOfSquare hp (hg 3) hn) (hg k)

def energy (g : Metrics I) (t : I) (a b : Field 2) (x : X) : ℝ :=
  g.density t x * (∑ i, ∑ j, g.inv t x i j * a j x * b i x)

private theorem pair_congr {F G : Z → X → ℝ} (h : Pair F) (he : ∀ z, F z =ᵐ[μ] G z) :
    Pair G := ⟨fun z => (h.1 z).congr (he z), h.2.congr fun z => integral_congr_ae (he z)⟩

omit [CompactSpace I] in
private theorem energyPair (g : Metrics I) (t : I) (a : Field 2) :
    Pair (energy g t a) := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  have H (i j : D) : Pair (fun (b : Field 2) x =>
      g.density t x * (g.inv t x i j * a j x * b i x)) := by
    have hu := ((B.holderL μ 2 2 1) (a j)).continuous.comp
      (show Continuous (fun b : Field 2 => b i) by fun_prop)
    have ht : Continuous (fun _ : Field 2 => t) := continuous_const
    apply pair_congr (pair_mul hu (fun _ x => g.density t x * g.inv t x i j)
      ((densityCont g ht).mul (coeff g ht i j)))
    intro b
    have he : (B.holder 1 (a j) (b i) : X → ℝ) =ᵐ[μ] fun x => a j x * b i x :=
      B.coeFn_holder (a j) (b i)
    filter_upwards [he] with x hx
    change B.holder 1 (a j) (b i) x * _ = _
    rw [hx]
    ring
  apply pair_congr (pair_sum (fun i => pair_sum (H i)))
  intro b
  exact Filter.Eventually.of_forall fun x => by simp only [energy, Finset.mul_sum]

def gradients : Set (Field 2) :=
  {b | ∃ φ : X → ℝ, ContDiff ℝ ∞ φ ∧ ∀ i, (b i : X → ℝ) =ᵐ[μ] partialAt φ i}

omit [CompactSpace I] in
theorem orthogonal {t : I} {a : Field 2} (ha : Absolute g t a (0 : Data 0 2))
    {b : Field 2} (hb : b ∈ closure gradients) : ∫ x, energy g t a b x ∂μ = 0 := by
  refine closure_minimal (t := {b | ∫ x, energy g t a b x ∂μ = 0}) ?_
    (isClosed_eq (energyPair g t a).2 continuous_const) hb
  rintro c ⟨φ,hφ,he⟩
  refine Eq.trans ?_ ((ha.2 φ hφ).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr he] with x hx
    simp only [energy, hx]
  · change (∫ x, g.density t x * (0 : P201Specs.Lp ℝ ball 2) x * φ x ∂μ) = 0
    refine Eq.trans (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_) (integral_zero _ _)
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx]; simp

omit [CompactSpace I] in
theorem zeroOfClosure {t : I} {a : Field 2} (ha : Absolute g t a (0 : Data 0 2))
    (hb : a ∈ closure gradients) : a = 0 := by
  have hm : ∀ᵐ x ∂μ, x ∈ K := (ae_restrict_mem ball.isOpen.measurableSet).mono
    fun _ hx => Metric.ball_subset_closedBall hx
  have hpos (x : X) (hx : x ∈ K) (hne : (fun i => a i x) ≠ 0) : 0 < energy g t a a x := by
    apply mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (g.positive t x hx).det_pos))
    have hh := (g.positive t x hx).dotProduct_mulVec_pos hne
    simp only [star_trivial, dotProduct, Matrix.mulVec] at hh
    simp_rw [← Finset.sum_mul]
    simpa only [mul_comm] using hh
  have hn : 0 ≤ᵐ[μ] energy g t a a := by
    filter_upwards [hm] with x hx
    by_cases h : (fun i => a i x) = 0
    · have hz (i : D) : a i x = 0 := congrFun h i
      simp [energy, hz]
    exact (hpos x hx h).le
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn ((energyPair g t a).1 a)).mp
    (orthogonal ha hb)
  funext i
  apply Lp.ext
  filter_upwards [hm,hz,Lp.coeFn_zero ℝ 2 μ] with x hx h0 hz0
  have hv : (fun j => a j x) = 0 := by
    by_contra hne
    exact (hpos x hx hne).ne' h0
  exact (congrFun hv i).trans hz0.symm

theorem estimateOfApproximation (hp : p < ⊤) (hg : ∀ m, Gaffney g m p)
    (hd : ∀ t (a : Field 2), Absolute g t a (0 : Data 0 2) → a ∈ closure gradients) :
    Estimate g k p :=
  estimateOfSquare hp hg (fun t a h => zeroOfClosure h (hd t a h))


/-- A closed smooth approximation only has to be defined on a slightly
larger ball. Cut off its primitive before using the weak boundary identity. -/
theorem gradientOfClosed {r : ℝ} (hr : 1 < r) (α : X → X →L[ℝ] ℝ)
    (hs : ContDiffOn ℝ ∞ α (Metric.ball 0 r))
    (hc : ∀ x ∈ Metric.ball (0 : X) r, ∀ v w, fderiv ℝ α x v w = fderiv ℝ α x w v)
    (a : Field 2) (he : ∀ i, (a i : X → ℝ) =ᵐ[μ] fun x => α x (coordinate 4 i)) :
    a ∈ gradients := by
  obtain ⟨f,hf⟩ := (convex_ball (0 : X) r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball (hs.differentiableOn (by simp)) hc
  have hsm : ContDiffOn ℝ ∞ f (Metric.ball 0 r) :=
    (contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mpr
      ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt,
        hs.congr fun x hx => (hf x hx).fderiv⟩
  obtain ⟨s,hs₁,hsr⟩ := exists_between hr
  let χ : ContDiffBump (0 : X) := ⟨1,s,one_pos,hs₁⟩
  refine ⟨fun x => χ x * f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Metric.ball (0 : X) r
    · exact χ.contDiffAt.mul (hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    have hn : x ∉ tsupport χ := by
      rw [χ.tsupport_eq]
      exact fun h => hx (Metric.closedBall_subset_ball hsr h)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    simp [hy]
  · intro i
    filter_upwards [he i, ae_restrict_mem ball.isOpen.measurableSet] with x hi hx
    have hχ : (fun y => χ y * f y) =ᶠ[nhds x] f := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hx] with y hy
      simp [hy]
    rw [hi, partialAt, hχ.fderiv_eq, (hf x (Metric.ball_subset_ball hr.le hx)).fderiv]


open P102.U4

omit [CompactSpace I] in
theorem curlTest {t : I} {a : Field p} (ha : Absolute g t a (0 : Data k p))
    (φ : TestSpace ℝ ball) (i j : D) :
    (∫ x, a i x * partialAt φ j x ∂μ) = ∫ x, a j x * partialAt φ i x ∂μ := by
  have hi (l m : D) : Integrable (fun x => a l x * partialAt φ m x) μ := by
    have h : Continuous (partialAt φ m) :=
      (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (pair_mul (continuous_const (y := a l) (X := Unit)) (fun _ => partialAt φ m)
      (h.comp (continuous_subtype_val.comp continuous_snd))).1 ()
  apply sub_eq_zero.mp
  rw [← integral_sub (hi i j) (hi j i), ← ha.1 i j φ φ.contDiff φ.tsupport_subset]
  change (∫ x, (0 : P201Specs.Lp ℝ ball p) x * φ x ∂μ) = 0
  refine Eq.trans (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_) (integral_zero _ _)
  filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
  rw [hx]; simp

abbrev Kernel := TestSpace ℝ (⊤ : Domain 4)
def mollify (a : Field p) (ρ : Kernel) (i : D) :=
  localConvolution (P201Specs.regularDistribution ball (a i)) ρ

theorem mollifyPartial (a : Field p) (ρ : Kernel) (i j : D) {x : X}
    (hx : x ∈ convolutionDomain ball ρ) :
    partialAt (mollify a ρ i) j x =
      -(∫ y, a i y * partialAt (convolutionTest ρ x hx) j y ∂μ) := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hl : LocallyIntegrableOn (a i : X → ℝ) ball volume :=
    (show IntegrableOn (a i : X → ℝ) ball volume from ((Lp.memLp (a i)).integrable Fact.out)).locallyIntegrableOn
  have hd : x ∈ convolutionDomain ball (testPartialWord ⊤ [j] ρ) :=
    fun z hz => hx z (testPartialWord_tsupport_subset ⊤ [j] ρ hz)
  unfold partialAt mollify
  rw [localConvolution_coordinate_derivative _ _ _ _ hx,
    localConvolution_regularIntegral _ _ _ _ hl _ _ hd, ← integral_neg]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  rw [testPartialWord_coe]
  have h := congrFun (partialWord_const_sub ρ.contDiff x [j]) y
  change a i y * _ = -(a i y * partialWord (fun z => ρ (x - z)) [j] y)
  rw [h]
  simp

omit [CompactSpace I] in
theorem mollifySymmetric {t : I} {a : Field p} (ha : Absolute g t a (0 : Data k p))
    (ρ : Kernel) (i j : D) {x : X} (hx : x ∈ convolutionDomain ball ρ) :
    partialAt (mollify a ρ i) j x = partialAt (mollify a ρ j) i x := by
  rw [mollifyPartial _ _ _ _ hx, mollifyPartial _ _ _ _ hx, curlTest ha _ i j]


private def assemble (u : D → X → ℝ) (x : X) : X →L[ℝ] ℝ :=
  ∑ i, u i x • EuclideanSpace.proj i

private theorem assemble_coord (u : D → X → ℝ) (x : X) (i : D) :
    assemble u x (coordinate 4 i) = u i x := by
  simp [assemble, coordinate, coordinateVector,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]

private theorem symmetricOfCoords (A : X →L[ℝ] X →L[ℝ] ℝ)
    (h : ∀ i j, A (coordinate 4 i) (coordinate 4 j) = A (coordinate 4 j) (coordinate 4 i))
    (v w : X) : A v w = A w v := by
  have hv : ∑ i, v i • coordinate 4 i = v := by
    simpa [coordinate, coordinateVector] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hw : ∑ i, w i • coordinate 4 i = w := by
    simpa [coordinate, coordinateVector] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w
  rw [← hv, ← hw]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [h i j, smul_comm]

omit [CompactSpace I] in
theorem contractedGradient {t : I} {a : Field 2} (ha : Absolute g t a (0 : Data 0 2))
    (ρ : Kernel) (c r : ℝ) (hr : 1 < r)
    (hm : MapsTo (fun x : X => c • x) (Metric.ball 0 r) (convolutionDomain ball ρ))
    (b : Field 2) (hb : ∀ i, (b i : X → ℝ) =ᵐ[μ] fun x => mollify a ρ i (c • x)) :
    b ∈ gradients := by
  let u := fun i (x : X) => mollify a ρ i (c • x)
  have hs (i : D) : ContDiffOn ℝ ∞ (u i) (Metric.ball 0 r) :=
    (localConvolution_smooth 4 ℝ ball _ ρ).comp
      (by fun_prop) hm
  have hA : ContDiffOn ℝ ∞ (assemble u) (Metric.ball 0 r) := by
    unfold assemble
    exact ContDiffOn.sum fun i _ => (hs i).smul contDiffOn_const
  apply gradientOfClosed hr (assemble u) hA _ b
  · intro i
    simpa only [assemble_coord] using hb i
  intro x hx
  apply symmetricOfCoords
  have H (i j : D) :
      fderiv ℝ (assemble u) x (coordinate 4 i) (coordinate 4 j) =
        c * partialAt (mollify a ρ j) i (c • x) := by
    let L := ContinuousLinearMap.apply ℝ ℝ (coordinate 4 j)
    have hL := L.hasFDerivAt.comp x
      ((hA.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasFDerivAt
    rw [show L ∘ assemble u = u j from funext fun y => assemble_coord u y j] at hL
    have hD : DifferentiableAt ℝ (mollify a ρ j) (c • x) :=
      ((localConvolution_smooth 4 ℝ ball _ ρ).differentiableOn (by simp)).differentiableAt
        ((localConvolution_openDomain 4 ℝ ball ρ).mem_nhds (hm hx))
    have hC := hD.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c)
    have he := DFunLike.congr_fun (hL.unique hC) (coordinate 4 i)
    simpa [L, partialAt] using he
  intro i j
  rw [H,H,mollifySymmetric ha ρ i j (hm hx)]


/-- Pure approximation statement, independent of the Hodge equations.
The gap between c and 1 leaves room for the translated kernel. -/
def Approximation : Prop :=
  ∀ (a : Field 2) (ε : ℝ), 0 < ε →
    ∃ (c δ : ℝ) (ρ : Kernel) (b : Field 2), 0 < c ∧ c + δ < 1 ∧
      tsupport ρ ⊆ Metric.closedBall 0 δ ∧ dist a b < ε ∧
      ∀ i, (b i : X → ℝ) =ᵐ[μ] fun x => mollify a ρ i (c • x)

omit [CompactSpace I] in
theorem gradientClosure (hd : Approximation) {t : I} {a : Field 2}
    (ha : Absolute g t a (0 : Data 0 2)) : a ∈ closure gradients := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨c,δ,ρ,b,hc,hgap,hs,he,hb⟩ := hd a ε hε
  have hr : 1 < (1 - δ) / c := (lt_div_iff₀ hc).mpr (by linarith)
  refine ⟨b, contractedGradient ha ρ c _ hr ?_ b hb, he⟩
  intro x hx z hz
  change c • x - z ∈ Metric.ball (0 : X) 1
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  have hz' := hs hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz'
  apply lt_of_le_of_lt (norm_sub_le _ _)
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  linarith [(lt_div_iff₀ hc).mp hx]

open Filter Topology

private def jac (c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |(c ^ Module.finrank ℝ X)⁻¹| ^ (1 / (2 : ℝ≥0∞)).toReal

private theorem jac_one : Tendsto jac (𝓝 1) (𝓝 1) := by
  have h : ContinuousAt (fun c : ℝ => |(c ^ Module.finrank ℝ X)⁻¹|) 1 := by
    fun_prop (disch := simp)
  unfold jac; simpa using ((ENNReal.tendsto_ofReal h.tendsto).ennrpow_const (1 / (2 : ℝ≥0∞)).toReal)

private theorem dilation_bound {f : X → ℝ} (hf : AEStronglyMeasurable f volume)
    {c : ℝ} (hc : 0 < c) :
    eLpNorm (fun x => f (c • x)) 2 μ ≤ jac c * eLpNorm f 2 volume := by
  have h := Measure.quasiMeasurePreserving_smul (volume : Measure X) hc.ne'
  apply (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
  change eLpNorm (f ∘ (c • ·)) 2 volume ≤ _
  rw [← eLpNorm_map_measure (hf.mono_ac h.absolutelyContinuous) h.measurable.aemeasurable,
    Measure.map_addHaar_smul _ hc.ne', eLpNorm_smul_measure_of_ne_zero (by positivity)]
  exact le_rfl

private theorem continuous_dilation {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun c : ℝ => eLpNorm ((fun x => f (c • x)) - f) 2 μ) (𝓝 1) (𝓝 0) := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let W : C(ℝ × ↥K, ℝ) := ⟨fun z => f (z.1 • z.2.val), by fun_prop⟩
  let T := (BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ).comp
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ radial)
  let L := ContinuousMap.linearIsometryBoundedOfCompact ↥K ℝ ℝ
  let v := fun z => T (L (W.curry z))
  have hv : Continuous v := T.continuous.comp (L.continuous.comp W.curry.continuous)
  have he (z : ℝ) : (v z : X → ℝ) =ᵐ[μ] fun x => f (z • x) := by
    refine (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ ((L (W.curry z)).compContinuous radial)).trans ?_
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    change f (z • ((max 1 ‖x‖)⁻¹ • x)) = f (z • x)
    change x ∈ Metric.ball (0 : X) 1 at hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [max_eq_left hx.le, inv_one, one_smul]
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' v (v 1)).mp (hv.tendsto 1)).congr
  exact fun c => eLpNorm_congr_ae ((he c).sub (by simpa using he 1))

private theorem tri (f g h : X → ℝ) :
    eLpNorm (f - h) 2 μ ≤ eLpNorm (f - g) 2 μ + eLpNorm (g - h) 2 μ := by
  simpa using (eLpNorm_add_le (f := f - g) (g := g - h) (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private theorem dilation_limit {f : X → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun c : ℝ => eLpNorm ((fun x => f (c • x)) - f) 2 μ) (𝓝 1) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := exists_between hε
  obtain ⟨g,hg,hgm⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
    (show δ / 2 ≠ 0 from (ENNReal.div_pos_iff.mpr ⟨hδ.ne', by finiteness⟩).ne')
  have hlim : Tendsto (fun c : ℝ => jac c * (δ/2) +
      (eLpNorm ((fun x => g (c • x)) - ⇑g) 2 μ + δ/2)) (𝓝 1) (𝓝 δ) := by
    simpa [ENNReal.add_halves] using
      (ENNReal.Tendsto.mul jac_one (Or.inl one_ne_zero) (tendsto_const_nhds (x := δ/2)) (Or.inr ENNReal.one_ne_top)).add
        ((continuous_dilation g.continuous).add_const (δ/2))
  filter_upwards [hlim.eventually (gt_mem_nhds hd), lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)]
    with c hc hc'
  refine (tri _ (fun x => g (c • x)) _).trans (le_trans ?_ (le_of_lt hc))
  apply add_le_add
  · exact (dilation_bound (hf.sub hgm).aestronglyMeasurable hc').trans (mul_le_mul_right hg _)
  · apply (tri _ g _).trans
    rw [eLpNorm_sub_comm (⇑g) f]
    exact add_le_add le_rfl ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hg)

private def contraction (s : ℝ) := 1 - 2*s

private theorem contraction_limit : Tendsto contraction (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous contraction := by unfold contraction; fun_prop
  simpa [contraction] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private def smoothFull (f : X → ℝ) (s : ℝ) (x : X) :=
  ∫ y, sobolevMollifierKernel 4 ℝ s (x - y) * f y

private theorem smooth_limit {f : X → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun s => eLpNorm ((fun x => smoothFull f s (contraction s • x)) - f) 2 μ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hm,hl⟩ := P102.U2.ApproximateIdentities.lp_recovery volume
    (fun s => (sobolevMollifierKernel 4 ℝ s : X → ℝ))
    (sobolevMollifierKernel_conditions 4 ℝ).1 2 (by norm_num) (by norm_num) f hf
  have h := (ENNReal.Tendsto.mul (jac_one.comp contraction_limit) (Or.inl one_ne_zero)
    hl (Or.inr ENNReal.one_ne_top)).add ((dilation_limit hf).comp contraction_limit)
  rw [mul_zero, zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [contraction_limit.eventually (lt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with s hc hs
  refine (tri _ (fun x => f (contraction s • x)) _).trans (add_le_add ?_ le_rfl)
  exact dilation_bound ((hm s hs).2.sub hf).aestronglyMeasurable hc

private abbrev U := (ball : Set X)

private theorem smooth_eq (a : Field 2) (i : D) {s : ℝ} (hs : 0 < s)
    (hc : 0 < contraction s) {x : X} (hx : x ∈ U) :
    smoothFull (U.indicator (a i)) s (contraction s • x) =
      mollify a (sobolevMollifierKernel 4 ℝ s) i (contraction s • x) := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hl : LocallyIntegrableOn (a i : X → ℝ) ball volume :=
    (show IntegrableOn (a i : X → ℝ) ball volume from ((Lp.memLp (a i)).integrable Fact.out)).locallyIntegrableOn
  have hm : contraction s • x ∈ convolutionDomain ball (sobolevMollifierKernel 4 ℝ s) := by
    intro z hz
    have hz' := sobolevMollifierKernel_support 4 ℝ s hs hz
    change contraction s • x - z ∈ Metric.ball (0 : X) 1
    change x ∈ Metric.ball (0 : X) 1 at hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [Metric.mem_closedBall, dist_zero_right] at hz'
    apply lt_of_le_of_lt (norm_sub_le _ _)
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    have H := mul_lt_mul_of_pos_left hx hc
    unfold contraction at *
    linarith
  unfold smoothFull mollify
  rw [localConvolution_regularIntegral _ _ _ _ hl _ _ hm,
    ← integral_indicator ball.isOpen.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ U <;> simp [U] at hy ⊢ <;> simp [hy, mul_comm]

/-- Dilation and convolution with one common radius for all components. -/
theorem approximation : Approximation := by
  intro a ε hε
  let F := fun (s : ℝ) (i : D) (x : X) =>
    smoothFull (U.indicator (a i)) s (contraction s • x)
  have hall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i : D,
      eLpNorm (F s i - (a i : X → ℝ)) 2 μ < ENNReal.ofReal ε := by
    apply eventually_all.mpr
    intro i
    have hmem : MemLp (U.indicator (a i)) 2 volume :=
      (memLp_indicator_iff_restrict ball.isOpen.measurableSet.nullMeasurableSet).mpr (Lp.memLp _)
    have he : U.indicator (a i) =ᵐ[μ] (a i : X → ℝ) := by
      filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
      exact indicator_of_mem hx _
    filter_upwards [(smooth_limit hmem).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))]
      with s hs
    rw [← eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub he)]
    exact hs
  obtain ⟨s,he,hc,hs⟩ := (hall.and ((contraction_limit.eventually
    (lt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin)).exists
  change 0 < s at hs
  have hm (i : D) : MemLp (F s i) 2 μ := by
    have hsub : MemLp (F s i - (a i : X → ℝ)) 2 μ :=
      memLp_iff.mpr ((he i).trans ENNReal.ofReal_lt_top)
    simpa using hsub.add (Lp.memLp (a i))
  let b : Field 2 := fun i => (hm i).toLp (F s i)
  refine ⟨contraction s, s, sobolevMollifierKernel 4 ℝ s, b, hc,
    by unfold contraction; linarith, sobolevMollifierKernel_support 4 ℝ s hs, ?_, ?_⟩
  · rw [dist_comm, dist_pi_lt_iff hε]
    intro i
    rw [Lp.dist_def, eLpNorm_congr_ae ((hm i).coeFn_toLp.sub Filter.EventuallyEq.rfl)]
    exact ENNReal.toReal_lt_of_lt_ofReal (he i)
  · intro i
    refine (hm i).coeFn_toLp.trans ?_
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    exact smooth_eq a i hs hc hx

omit [CompactSpace I] in
theorem squareKernel (g : Metrics I) : NoKernel g 0 2 :=
  fun _ _ ha => zeroOfClosure ha (gradientClosure approximation ha)

theorem estimateOfMollification (hp : p < ⊤) (hg : ∀ m, Gaffney g m p)
    (hd : Approximation) : Estimate g k p :=
  estimateOfApproximation hp hg (fun _ _ ha => gradientClosure hd ha)

theorem estimateOfGaffney (hp : p < ⊤) (hg : ∀ m, Gaffney g m p) : Estimate g k p :=
  estimateOfSquare hp hg (squareKernel g)

/-- Absolute div–curl regularity in scaled coordinates on the four-ball.
Localization supplies the estimate with an extra Lᵖ term at every order.
Compactness and the trivial kernel remove that term uniformly in the metric. -/
theorem regularity : Specs.IndexGeometry.GEO12.BoundaryHodge.regularity := by
  intro I _ _ g k p _ hp ht
  exact estimateOfGaffney ht (fun m => Localization.gaffney I g m p hp ht)

end IndexGeometry.GEO12.Support.BoundaryHodge
