import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NeumannDrift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Trace
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.SubcriticalSobolevEmbedding
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal ContDiff Topology
open ExpandedFA.Distributions ExpandedFA.Sobolev ExpandedFA.Sobolev.Trace
open ExpandedFA.PartIV.SecondTrace ExpandedFA.PartIV.SecondTraceFlat
open ExpandedFA.PartIV.SecondTraceBound ExpandedFA.Sobolev.Subcritical
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
namespace IndexGeometry.GEO12.Neumann
namespace DriftProof
set_option maxHeartbeats 900000
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ} {lam K : ℝ} {g : Cometric} {A : Drift r}

lemma bounded : Bornology.IsBounded (ball : Set X) :=
  (Support.Trace.geometry 4 0 1 zero_lt_one).1

local instance : IsFiniteMeasure μ :=
  ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact bounded.measure_lt_top⟩

abbrev Reg (f : X → ℝ) := ContinuousOn f closedBall
lemma reg {f} (h : Smooth f) : Reg f :=
  fun x hx => (h x hx).continuousAt.continuousWithinAt
lemma partialReg {f} (h : Smooth f) (i : I) : Reg (partialTest f i) :=
  fun x hx => (((h x hx).continuousAt_fderiv (by simp)).clm_apply
    continuousAt_const).continuousWithinAt

lemma densityReg (hl : 0 < lam) (hg : MetricBounds g lam K) : Reg (density g) := by
  let M := fun x => Matrix.of (fun i j => g i j x)
  have hc : ContinuousOn (fun x => (M x).det) closedBall := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_matrix (f := fun x : closedBall => M x) fun i j =>
      continuousOn_iff_continuous_domRestrict.mp (reg (hg.1 i j))).matrix_det
  apply hc.sqrt.inv₀
  intro x hx
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  apply Matrix.PosDef.det_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    exact (show star (g j i x) = g i j x by simp [(hg.2 x hx).1 j i])
  intro v hv
  have hv' : 0 < ∑ i, (v i)^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  refine ((mul_pos hl hv').trans_le ((hg.2 x hx).2.1 v)).trans_eq ?_
  simp only [quad, dotProduct, Matrix.mulVec, M, Matrix.of_apply, Pi.star_apply,
    star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma mem {f} (h : Reg f) (q : ℝ≥0∞) : MemLp f q μ := by
  obtain ⟨C,hC⟩ := bounded.isCompact_closure.exists_bound_of_continuousOn h
  exact MemLp.of_bound ((h.mono subset_closure).aestronglyMeasurable
    ball.isOpen.measurableSet) C ((ae_restrict_mem ball.isOpen.measurableSet).mono
      fun x hx => hC x (subset_closure hx))

lemma int {f} (h : Reg f) (v : Lp ℝ p μ) : Integrable (fun x => f x * v x) μ :=
  ((mem h ∞).fun_mul (Lp.memLp v) (r := p)).integrable (Fact.out : 1 ≤ p)

lemma pairing {f} (h : Reg f) :
    Continuous (fun v : Lp ℝ p μ => ∫ x, f x * v x ∂μ) := by
  let q := p.conjExponent
  have : Fact (1 ≤ q) := ⟨le_add_right le_rfl⟩
  let b := ContinuousLinearMap.mul ℝ ℝ
  let F := mem h q
  convert ((b.lpPairing μ p q).flip (F.toLp f)).continuous using 1
  funext v
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [F.coeFn_toLp] with x hx
  rw [hx]
  exact mul_comm _ _

lemma constant (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) :
    ∃ v : SpaceValue ℝ 4 ball 2 p, v.val (zeroIndex 4 2) =ᵐ[μ] fun _ => c := by
  obtain ⟨η,_,_,hη,_⟩ := exists_compact_cutoff_with_zero_gradient (𝕜 := ℝ)
    closedBall univ bounded.isCompact_closure isOpen_univ (subset_univ _)
  obtain ⟨v,hv⟩ := sobolev_smooth_inclusion ℝ 4 ⊤ 2 p (c • η)
  refine ⟨_, (C1Extension.restrictSobolev_coe (le_top : ball ≤ ⊤) v (zeroIndex 4 2)).trans ?_⟩
  have he := hv.filter_mono (ae_mono (Measure.restrict_mono (show (ball : Set X) ⊆
    ((⊤ : TopologicalSpace.Opens X) : Set X) from subset_univ _) le_rfl))
  filter_upwards [he,ae_restrict_mem ball.isOpen.measurableSet] with x hx hy
  change v.val _ x = c
  rw [hx]
  change c * η x = c
  rw [hη x (subset_closure hy),mul_one]


abbrev J := I × I
def coef (g : Cometric) (A : Drift r) (k l : Fin r) (t : J) (x : X) :=
  g t.1 t.2 x * A k l t.2 x

lemma coefReg (hg : MetricBounds g lam K) (ha : Coulomb g A) (k l : Fin r) (t : J) :
    Reg (coef g A k l t) :=
  (reg (hg.1 _ _)).mul (reg ((ha k l).1 _))

lemma product (hp : p ≠ ⊤) (hl : 0 < lam) (hg : MetricBounds g lam K)
    (ha : Coulomb g A) (k l : Fin r) {φ} (hφ : Smooth φ)
    (v : SpaceValue ℝ 4 ball 1 p) :
    (∫ x, ∑ t : J, density g x * coef g A k l t x *
      (partialTest φ t.1 x * v.val (zeroIndex 4 1) x +
       φ x * v.val (HalfSpace.coordinateIndex t.1) x) ∂μ) = 0 := by
  let b := fun t x => density g x * coef g A k l t x
  have hb : ∀ t, Reg (b t) := fun t => (densityReg hl hg).mul (coefReg hg ha k l t)
  let F := fun w : SpaceValue ℝ 4 ball 1 p => ∫ x, ∑ t : J, b t x *
      (partialTest φ t.1 x * w.val (zeroIndex 4 1) x +
       φ x * w.val (HalfSpace.coordinateIndex t.1) x) ∂μ
  have hc : Continuous F := by
    let G := fun (w : SpaceValue ℝ 4 ball 1 p) (t : J) (x : X) =>
      b t x * partialTest φ t.1 x * w.val (zeroIndex 4 1) x +
      b t x * φ x * w.val (HalfSpace.coordinateIndex t.1) x
    have hi (w t) : Integrable (G w t) μ :=
      (int ((hb t).mul (partialReg hφ t.1)) _).add (int ((hb t).mul (reg hφ)) _)
    have he : F = fun w => ∑ t : J, ∫ x, G w t x ∂μ := by
      funext w
      rw [← integral_finsetSum _ (fun t _ => hi w t)]
      simp only [F,G,mul_add,mul_assoc]
    rw [he]
    have coord (i : DerivativeIndex 4 1) :
        Continuous (fun w : SpaceValue ℝ 4 ball 1 p => w.val i) :=
      (PiLp.continuous_apply 1 _ i).comp continuous_subtype_val
    apply continuous_finsetSum
    intro t _
    have heq (w : SpaceValue ℝ 4 ball 1 p) : (∫ x, G w t x ∂μ) =
        (∫ x, b t x * partialTest φ t.1 x * w.val (zeroIndex 4 1) x ∂μ) +
        (∫ x, b t x * φ x * w.val (HalfSpace.coordinateIndex t.1) x ∂μ) :=
      integral_add (int ((hb t).mul (partialReg hφ t.1)) (w.val (zeroIndex 4 1)))
        (int ((hb t).mul (reg hφ)) (w.val (HalfSpace.coordinateIndex t.1)))
    simp only [heq]
    exact ((pairing ((hb t).mul (partialReg hφ t.1))).comp (coord (zeroIndex 4 1))).add
      ((pairing ((hb t).mul (reg hφ))).comp (coord (HalfSpace.coordinateIndex t.1)))
  have dense := C1Extension.smooth_density ℝ 4 ball
    (Support.Trace.geometry 4 0 1 zero_lt_one).2.isC1Domain
    (bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure) p hp
  change v ∈ {w | F w = 0}
  refine closure_minimal ?_ (isClosed_eq hc continuous_const) (dense v)
  rintro w ⟨f,hf,hw⟩
  have hd : ∀ᵐ x ∂μ, ∀ i, w.val (HalfSpace.coordinateIndex i) x = partialTest f i x :=
    ae_all_iff.mpr fun i => C1Extension.Classical.c1_representative_derivative w f
      (hf.of_le (by simp)).contDiffOn hw i
  change F w = 0
  refine Eq.trans ?_ ((ha k l).2 (φ * f) fun x hx => (hφ x hx).mul hf.contDiffAt)
  apply integral_congr_ae
  filter_upwards [hd,hw,ae_restrict_mem ball.isOpen.measurableSet] with x dx ex hx
  have hmul (i : I) : partialTest (φ * f) i x =
      partialTest φ i x * f x + φ x * partialTest f i x := by
    unfold partialTest
    rw [fderiv_mul ((hφ x (subset_closure hx)).differentiableAt (by simp))
      (hf.differentiable (by simp) x)]
    simp [mul_comm,add_comm]
  simp only [J,Fintype.sum_prod_type,b,coef,dx,ex,hmul,Finset.mul_sum,mul_assoc]


lemma embedding (hp : p < 4) :
    ∃ (q : ℝ≥0∞) (C : ℝ), 0 ≤ C ∧ ENNReal.HolderTriple 4 q p ∧
      ∀ (u : W r 2 p) l i, MemLp (grad₂ u l i) q μ ∧
        (eLpNorm (grad₂ u l i) q μ).toReal ≤ C * ‖u‖ := by
  have ht : p ≠ ⊤ := ne_of_lt (hp.trans (by norm_num))
  obtain ⟨a,rfl⟩ : ∃ a : ℝ≥0, p = ↑a := ⟨p.toNNReal,(ENNReal.coe_toNNReal ht).symm⟩
  have h1 : 1 ≤ a := by exact_mod_cast (Fact.out : 1 ≤ (a : ℝ≥0∞))
  have h4 : a < (4 : ℕ) := by exact_mod_cast hp 
  obtain ⟨C,hC⟩ := bounded_domain_inequality ℝ 4 ball
    (Support.Trace.geometry 4 0 1 zero_lt_one).2.isC1Domain bounded a h1 h4
  refine ⟨criticalExponent 4 a, (C : ℝ) * Fintype.card (DerivativeIndex 4 1),
    by positivity, ?_, ?_⟩
  · apply ENNReal.HolderTriple.of_toReal
    rw [Real.holderTriple_iff, ENNReal.coe_toReal, ENNReal.coe_toReal,
      criticalExponent_inv h1 h4]
    have ha : (0 : ℝ) < a := by exact_mod_cast (zero_lt_one.trans_le h1)
    have hb : (a : ℝ) < 4 := by exact_mod_cast h4
    rw [criticalExponent_coe h4]
    norm_num
    exact div_pos (by positivity) (by linarith)
  intro u l i
  obtain ⟨hm,he⟩ := hC (derivativePart i (u l))
  rw [derivativePart_apply,derivativePartIndex_zero] at hm he
  refine ⟨hm, (ENNReal.toReal_mono (by finiteness) he).trans ?_⟩
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal (norm_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((derivativePart_norm_le i (u l)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm u l) (by positivity))) (by positivity)

lemma sizeNN (A : Drift r) : 0 ≤ size A := by unfold size; positivity

lemma coefBound (hk : 0 < K) (hg : MetricBounds g lam K) (ha : Coulomb g A)
    (k l : Fin r) (t : J) :
    (eLpNorm (coef g A k l t) 4 μ).toReal ≤ K * size A := by
  have h : ∀ᵐ x ∂μ, ‖coef g A k l t x‖ ≤ K * ‖A k l t.2 x‖ := by
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    rw [coef,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [norm_iteratedFDeriv_zero] using (hg.2 x (subset_closure hx)).2.2 t.1 t.2 0 (by decide)
  have hA := mem (reg ((ha k l).1 t.2)) 4
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (mem (coefReg hg ha k l t) 4).aestronglyMeasurable h 4)).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le]
  apply mul_le_mul_of_nonneg_left _ hk.le
  unfold size
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ l, ∑ j,
    (eLpNorm (A k l j) 4 μ).toReal) (fun _ _ => by positivity) (Finset.mem_univ k))
  exact le_trans (Finset.single_le_sum (f := fun j => (eLpNorm (A k l j) 4 μ).toReal)
    (fun _ _ => by positivity) (Finset.mem_univ t.2))
    (Finset.single_le_sum (f := fun l => ∑ j, (eLpNorm (A k l j) 4 μ).toReal)
      (fun _ _ => by positivity) (Finset.mem_univ l))


def raw (g : Cometric) (A : Drift r) (u : W r 2 p) (k : Fin r) (z : Fin r × J) (x : X) :=
  coef g A k z.1 z.2 x * grad₂ u z.1 z.2.1 x

def Represents (g : Cometric) (A : Drift r) (R : W r 2 p →L[ℝ] Bulk r p) :=
  ∀ u k, R u k =ᵐ[μ] fun x => ∑ z, raw g A u k z x

lemma operator (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p < 4) (r : ℕ) (lam K : ℝ) (hk : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ g, MetricBounds g lam K → ∀ A : Drift r, Coulomb g A →
      ∃ R : W r 2 p →L[ℝ] Bulk r p, ‖R‖ ≤ M * size A ∧ Represents g A R := by
  obtain ⟨q,C,hC,hq,hemb⟩ := embedding (r := r) hp
  let M := (Fintype.card (Fin r × J) : ℝ) * (K * C) + 1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,?_⟩
  intro g hg A ha
  have hm (u : W r 2 p) k z : MemLp (raw g A u k z) p μ :=
    (mem (coefReg hg ha k z.1 z.2) 4).fun_mul (hemb u z.1 z.2.1).1
  let T := fun u k z => (hm u k z).toLp _
  let S : W r 2 p → Bulk r p := fun u k => ∑ z, T u k z
  have rep (u k) : S u k =ᵐ[μ] fun x => ∑ z, raw g A u k z x := by
    refine (Lp.coeFn_finsetSum _ (T u k)).trans ?_
    filter_upwards [ae_all_iff.mpr fun z => (hm u k z).coeFn_toLp] with x hx
    simp only [Finset.sum_apply,T,hx]
  let L : W r 2 p →ₗ[ℝ] Bulk r p := {
    toFun := S
    map_add' := by
      intro u v
      funext k
      apply Lp.ext
      refine (rep _ k).trans (EventuallyEq.trans ?_ (Lp.coeFn_add (S u k) (S v k)).symm)
      have hd : ∀ᵐ x ∂μ, ∀ l i, grad₂ (u+v) l i x = grad₂ u l i x + grad₂ v l i x :=
        ae_all_iff.mpr fun l => ae_all_iff.mpr fun i =>
          Lp.coeFn_add ((u l).val (normalIndex i)) ((v l).val (normalIndex i))
      filter_upwards [hd,rep u k,rep v k] with x hx hu hv
      simp only [Pi.add_apply,hu,hv,raw,hx,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c u
      funext k
      apply Lp.ext
      refine (rep _ k).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c (S u k)).symm)
      have hd : ∀ᵐ x ∂μ, ∀ l i, grad₂ (c • u) l i x = c * grad₂ u l i x :=
        ae_all_iff.mpr fun l => ae_all_iff.mpr fun i =>
          Lp.coeFn_smul c ((u l).val (normalIndex i))
      filter_upwards [hd,rep u k] with x hx hu
      simp only [Pi.smul_apply,smul_eq_mul,hu,raw,hx,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring }
  have hnn := sizeNN A
  have hbound (u : W r 2 p) : ‖L u‖ ≤ M * size A * ‖u‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    change ‖∑ z, T u k z‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (K * size A * (C * ‖u‖)) ?_).trans ?_)
    swap
    · rw [nsmul_eq_mul,Finset.card_univ]
      unfold M
      nlinarith [mul_nonneg hnn (norm_nonneg u)]
    intro z _
    have hb := mem (coefReg hg ha k z.1 z.2) 4
    obtain ⟨hd,hD⟩ := hemb u z.1 z.2.1
    have he := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 4) (q := q) (r := p)
      (fun a b : ℝ => a*b) 1 (by unfold Function.uncurry; fun_prop)
      hb.aestronglyMeasurable hd.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp [nnnorm_mul])
    rw [Lp.norm_def,eLpNorm_congr_ae (hm u k z).coeFn_toLp]
    simp only [ENNReal.coe_one,one_mul] at he
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hb.eLpNorm_ne_top hd.eLpNorm_ne_top) he).trans ?_
    rw [ENNReal.toReal_mul]
    exact mul_le_mul (coefBound hk hg ha k z.1 z.2) hD (by positivity) (by positivity)
  exact ⟨L.mkContinuous _ hbound, LinearMap.mkContinuous_norm_le _ (by positivity) _,rep⟩

variable {R : W r 2 p →L[ℝ] Bulk r p}

def prodTerm (g : Cometric) (A : Drift r) (u : W r 2 p) (k l : Fin r) (φ : X → ℝ) (x : X) :=
  ∑ t : J, density g x * coef g A k l t x *
    (partialTest φ t.1 x * val u l x + φ x * grad₂ u l t.1 x)

lemma prodZero (hp : p ≠ ⊤) (hl : 0 < lam) (hg : MetricBounds g lam K)
    (ha : Coulomb g A) (k l : Fin r) {φ} (hφ : Smooth φ) (u : W r 2 p) :
    (∫ x, prodTerm g A u k l φ x ∂μ) = 0 := by
  have h := product hp hl hg ha k l hφ (orderOnePart (u l))
  have he (i : I) : (orderOnePart (u l)).val (HalfSpace.coordinateIndex i) =
      (u l).val (normalIndex i) := by
    rw [← derivativePart_zero_eq_coordinate,derivativePart_apply,derivativePartIndex_zero]
  simp only [he,orderOnePart_apply,orderOneToTwo_zero] at h
  exact h

lemma prodInt (hl : 0 < lam) (hg : MetricBounds g lam K)
    (ha : Coulomb g A) (k l : Fin r) {φ} (hφ : Smooth φ) (u : W r 2 p) :
    Integrable (prodTerm g A u k l φ) μ := by
  unfold prodTerm
  apply integrable_finsetSum
  intro t _
  have hb := (densityReg hl hg).mul (coefReg hg ha k l t)
  simp only [mul_add,← mul_assoc]
  exact (int (hb.mul (partialReg hφ t.1)) ((u l).val (zeroIndex 4 2))).add
    (int (hb.mul (reg hφ)) ((u l).val (normalIndex t.1)))

def flux (g : Cometric) (A : Drift r) (u : W r 2 p) (k : Fin r) (φ : X → ℝ) (x : X) :=
  density g x * (∑ i, ∑ j, g i j x *
      (grad₂ u k j x + ∑ l, A k l j x * val u l x) * partialTest φ i x)

lemma baseInt (hl : 0 < lam) (hg : MetricBounds g lam K)
    (k : Fin r) {φ} (hφ : Smooth φ) (u : W r 2 p) :
    Integrable (flux g 0 u k φ) μ := by
  unfold flux
  simp only [flux,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  refine (int (((densityReg hl hg).mul (reg (hg.1 i j))).mul (partialReg hφ i))
    ((u k).val (normalIndex j))).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply,grad₂]
  ring

lemma fluxEq (hr : Represents g A R) (k : Fin r) (φ : X → ℝ) (u : W r 2 p) :
    flux g A u k φ =ᵐ[μ] fun x => flux g 0 u k φ x +
      (∑ l, prodTerm g A u k l φ x) - density g x * φ x * R u k x := by
  filter_upwards [hr u k] with x hx
  rw [eq_sub_iff_add_eq,hx]
  simp only [flux,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,prodTerm,
    raw,coef,J,Fintype.sum_prod_type,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  congr 1
  · have swap (F : I → I → Fin r → ℝ) :
        (∑ i, ∑ j, ∑ l, F i j l) = ∑ l, ∑ i, ∑ j, F i j l := by
      simp_rw [show ∀ i, (∑ j, ∑ l, F i j l) = ∑ l, ∑ j, F i j l from
        fun i => Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [swap]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

lemma transfer (hp : p ≠ ⊤) (hl : 0 < lam) (hg : MetricBounds g lam K)
    (ha : Coulomb g A) (hr : Represents g A R)
    (k : Fin r) {φ} (hφ : Smooth φ) (u : W r 2 p) :
    (∫ x, flux g A u k φ x ∂μ) = (∫ x, flux g 0 u k φ x ∂μ) -
      ∫ x, density g x * φ x * R u k x ∂μ := by
  have hP := fun l (_ : l ∈ Finset.univ) => prodInt hl hg ha k l hφ u
  have hsum : (∫ x, ∑ l, prodTerm g A u k l φ x ∂μ) = 0 := by
    rw [integral_finsetSum _ hP]
    exact Finset.sum_eq_zero fun l _ => prodZero hp hl hg ha k l hφ u
  have h0 := baseInt hl hg k hφ u
  have hi := integrable_finsetSum _ hP
  have e := integral_sub (h0.add hi) (int ((densityReg hl hg).mul (reg hφ)) (R u k))
  simp only [Pi.add_apply, Pi.mul_apply] at e
  rw [integral_congr_ae (fluxEq hr k φ u),e,integral_add h0 hi,hsum,add_zero]

lemma addIntegral {b} (hb : Reg b) (f v : Lp ℝ p μ) :
    (∫ x, b x * (f+v) x ∂μ) = (∫ x, b x * f x ∂μ) + ∫ x, b x * v x ∂μ := by
  rw [← integral_add (int hb f) (int hb v)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f v] with x hx
  simp only [hx,Pi.add_apply,mul_add]

variable {B : Model p}

lemma preserve (hp : p ≠ ⊤) (hl : 0 < lam) (hg : MetricBounds g lam K)
    (ha : Coulomb g A) (hr : Represents g A R)
    (f : Bulk r p) (h : Edge r B) (hf : Compatible g f h) (u : W r 2 p) :
    Compatible g (f + R u) h := by
  intro k
  have ht := transfer hp hl hg ha hr k (φ := fun _ => 1) (fun _ _ => contDiffAt_const) u
  simp [flux, partialTest] at ht
  rw [Pi.add_apply, addIntegral (densityReg hl hg),ht,add_zero]
  exact hf k

lemma shift (hp : p ≠ ⊤) (hl : 0 < lam) (hg : MetricBounds g lam K)
    (ha : Coulomb g A) (hr : Represents g A R)
    (u : W r 2 p) (f : Bulk r p) (h : Edge r B) :
    Green g A (val u) (grad₂ u) f h ↔ Green g 0 (val u) (grad₂ u) (f + R u) h := by
  unfold Green
  refine forall_congr' fun k => forall_congr' fun φ => forall_congr' fun hφ => ?_
  have e (v : Lp ℝ p μ) : (∫ x, density g x * v x * φ x ∂μ) =
      ∫ x, (density g * φ) x * v x ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring
  rw [e (f k),Pi.add_apply,e (f k + R u k),addIntegral ((densityReg hl hg).mul (reg hφ))]
  have ht := transfer hp hl hg ha hr k hφ u
  unfold flux at ht
  rw [ht,sub_eq_iff_eq_add]
  simp only [Pi.mul_apply,add_assoc,add_comm,add_left_comm]

lemma translate (hp : p ≠ ⊤) (hl : 0 < lam) (hg : MetricBounds g lam K)
    (ha : Coulomb g A) (hr : Represents g A R)
    (f : Bulk r p) (h : Edge r B) (u : W r 2 p) (hu : Green g A (val u) (grad₂ u) f h)
    (c : Fin r → ℝ) :
    ∃ w : W r 2 p, (∀ k, val w k =ᵐ[μ] fun x => val u k x + c k) ∧
      Green g A (val w) (grad₂ w) f h := by
  choose v hv using fun k => constant p (c k)
  let w : W r 2 p := u + v
  have hd (l : Fin r) (i : I) : grad₂ w l i =ᵐ[μ] grad₂ u l i := by
    have hz := derivativePart_zero_ae_fderiv (v l) (fun _ => c l) contDiff_const (hv l) i
    rw [derivativePart_apply,derivativePartIndex_zero] at hz
    refine (Lp.coeFn_add ((u l).val (normalIndex i)) ((v l).val (normalIndex i))).trans ?_
    filter_upwards [hz] with x hx
    simp [grad₂,hx]
  have he : R w = R u := by
    funext k
    apply Lp.ext
    refine (hr w k).trans (EventuallyEq.trans ?_ (hr u k).symm)
    filter_upwards [ae_all_iff.mpr fun l => ae_all_iff.mpr (hd l)] with x hx
    simp only [raw,hx]
  refine ⟨w,?_,(shift hp hl hg ha hr w f h).mpr ?_⟩
  · intro k
    refine (Lp.coeFn_add ((u k).val (zeroIndex 4 2)) ((v k).val (zeroIndex 4 2))).trans ?_
    filter_upwards [hv k] with x hx
    simp only [Pi.add_apply,hx,val]
  rw [he]
  intro k φ hφ
  refine Eq.trans ?_ ((shift hp hl hg ha hr u f h).mp hu k φ hφ)
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (hd k)] with x hx
  simp only [hx,Pi.zero_apply,zero_mul]

end DriftProof

theorem drift : Specs.IndexGeometry.GEO12.Neumann.drift := by
  intro p _ _ hp r B lam K hl hk
  obtain ⟨M,hM,hop⟩ := DriftProof.operator p hp r lam K hk
  refine ⟨M,hM,?_⟩
  intro g hg A ha
  obtain ⟨R,hR,hr⟩ := hop g hg A ha
  have ht : p ≠ ⊤ := ne_of_lt (hp.trans (by norm_num))
  exact ⟨⟨R,hR,DriftProof.preserve ht hl hg ha hr,DriftProof.shift ht hl hg ha hr⟩,
    DriftProof.translate ht hl hg ha hr⟩

end IndexGeometry.GEO12.Neumann
