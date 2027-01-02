import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryHodgeLocalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BoundaryHodgePatches

noncomputable section
open MeasureTheory Set P201Specs
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.BoundaryHodge.Localization
open Flux Patches

abbrev K := Metric.closedBall (0 : X) 1
variable {I : Type} [TopologicalSpace I] (g : Metrics I)

def matrix (t : I) : Coeff := fun x => g.density t x • g.inv t x

theorem invContinuous (i j : D) :
    ContinuousOn (fun z : I × X => g.inv z.1 z.2 i j) (univ ×ˢ K) := by
  apply ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => X) ℝ 0).continuous.comp_continuousOn
    (g.jets 0 i j)).congr
  intro z _
  exact (iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (s := K) (x := z.2)
    (f := fun x => g.inv z.1 x i j) 0).symm

theorem densityContinuous :
    ContinuousOn (fun z : I × X => g.density z.1 z.2) (univ ×ˢ K) := by
  have hd : ContinuousOn (fun z : I × X => (g.inv z.1 z.2).det) (univ ×ˢ K) := by
    simp_rw [Matrix.det_apply']
    exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => invContinuous g (σ i) i)
  exact hd.sqrt.inv₀ fun z hz => (Real.sqrt_pos.mpr (g.positive _ _ hz.2).det_pos).ne'

theorem matrixContinuous (i j : D) :
    ContinuousOn (fun z : I × X => matrix g z.1 z.2 i j) (univ ×ˢ K) :=
  (densityContinuous g).mul (invContinuous g i j)

theorem jetBound [CompactSpace I] (m : ℕ) (i j : D) :
    ∃ L : ℝ, ∀ t : I, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (fun y => g.inv t y i j) K x‖ ≤ L := by
  obtain ⟨L,h⟩ := (isCompact_univ.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    (g.jets m i j)
  exact ⟨L, fun t x hx => h (t,x) ⟨trivial,hx⟩⟩

theorem positive (t : I) (x : X) (hx : x ∈ K) : (matrix g t x).PosDef :=
  (g.positive t x hx).smul (inv_pos.mpr (Real.sqrt_pos.mpr (g.positive t x hx).det_pos))

def quadratic (A : Matrix D D ℝ) (v : X) := ∑ i, v i * ∑ j, A i j * v j

theorem ellipticity [CompactSpace I] :
    ∃ c : ℝ, 0 < c ∧ ∀ t : I, ∀ x ∈ K, ∀ v : X, ‖v‖ = 1 →
      c ≤ quadratic (matrix g t x) v := by
  let S : Set ((I × X) × X) := (univ ×ˢ K) ×ˢ Metric.sphere 0 1
  have hs : IsCompact S :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).prod (isCompact_sphere _ _)
  have hc : ContinuousOn (fun z : (I × X) × X =>
      quadratic (matrix g z.1.1 z.1.2) z.2) S := by
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.mul (by fun_prop)
    apply continuousOn_finsetSum
    intro j _
    exact ((matrixContinuous g i j).comp continuous_fst.continuousOn
      (fun _ h => h.1)).mul (by fun_prop)
  have hp (z : (I × X) × X) (hz : z ∈ S) :
      0 < quadratic (matrix g z.1.1 z.1.2) z.2 := by
    have hn : (fun i => z.2 i) ≠ 0 := by
      intro h
      have he : z.2 = 0 := by ext i; exact congrFun h i
      have hm := hz.2
      simp [he] at hm
    simpa only [star_trivial, Matrix.mulVec, dotProduct, quadratic] using
      (positive g _ _ hz.1.2).dotProduct_mulVec_pos hn
  obtain ⟨c,hc',h⟩ := hs.exists_forall_le' hc hp
  exact ⟨c,hc',fun t x hx v hv => h ((t,x),v) ⟨⟨trivial,hx⟩,by simpa using hv⟩⟩

variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {g} {t : I} {a : Field p} {f : Data k p}

theorem integrableWeight (b : P201Specs.Lp ℝ ball p) {w : X → ℝ} (hw : ContinuousOn w K) :
    Integrable (fun x => b x * w x) μ := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  obtain ⟨L,hL⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hw
  exact ((Lp.memLp b).integrable Fact.out).mul_bdd
    ((hw.mono Metric.ball_subset_closedBall).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    ((ae_restrict_mem ball.isOpen.measurableSet).mono fun x hx =>
      hL x (Metric.ball_subset_closedBall hx))

theorem curl (ha : Absolute g t a f) :
    Curl ball (fun i => a i) (fun i j => P102.U4.sobolevUnderlying (f.1 i j)) := by
  intro i j φ
  have hi (l m : D) : Integrable (fun x => a l x * partialAt φ m x) μ :=
    integrableWeight (a l)
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  rw [← integral_sub (hi i j) (hi j i)]
  exact ha.1 i j φ φ.contDiff φ.tsupport_subset

theorem adjoint (ha : Absolute g t a f) (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, g.density t x * P102.U4.sobolevUnderlying f.2 x * φ x ∂μ) =
      ∑ i, ∫ x, flux (matrix g t) (fun j => a j) i x * partialAt φ i x ∂μ := by
  have hi (i : D) : Integrable
      (fun x => flux (matrix g t) (fun j => a j) i x * partialAt φ i x) μ := by
    simp only [flux, Finset.sum_mul]
    apply integrable_finsetSum
    intro j _
    have hc : ContinuousOn (fun x => matrix g t x i j) K :=
      (matrixContinuous g i j).comp (f := fun x => (t,x)) (by fun_prop) (fun x hx => ⟨trivial,hx⟩)
    have hp : Continuous (partialAt φ i) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (integrableWeight (a j) (hc.mul hp.continuousOn)).congr
      (Filter.Eventually.of_forall fun x => by dsimp; ring)
  rw [ha.2 φ hφ, ← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [flux, matrix, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]

theorem div (ha : Absolute g t a f) :
    Div ball (matrix g t) (fun i => a i)
      (fun x => g.density t x * P102.U4.sobolevUnderlying f.2 x) :=
  fun φ => adjoint ha φ φ.contDiff

open IndexGeometry.GEO12.InteriorLp

theorem glue {m : ℕ} (U : Fin m → Domain 4) (cover : (ball : Set X) ⊆ ⋃ i, (U i : Set X))
    (v : P201Specs.Lp ℝ ball p) (M : Fin m → ℝ) (hv : ∀ i, WeakBounds (U i) p k (M i) v) :
    WeakBounds ball p k (‖v‖ + ∑ i, M i) v := by
  have hm : ∀ i, 0 ≤ M i := fun i => lpNorm_nonneg.trans (hv i).2.1
  refine ⟨Lp.memLp _, ?_, ?_⟩
  · rw [← toReal_eLpNorm, ← Lp.norm_def]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hm i)
  intro α hα
  choose d hd hb he using fun i => (hv i).2.2 α hα
  obtain ⟨w,hw,heq,hle⟩ := patchDerivative (V := ball) U cover v (Lp.memLp v)
    (fun i => locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hv i).1.locallyIntegrable Fact.out)) α d hd he
  exact ⟨w,hw,hle.trans ((Finset.sum_le_sum (fun i _ => hb i)).trans
    (le_add_of_nonneg_left (norm_nonneg v))),heq⟩

/-- A patch can be empty outside the parameter neighborhood on which its
coordinate map is defined. Openness is joint in parameter and position. -/
def LocalGain (g : Metrics I) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ z : I × ↥K, ∃ (O : Set (I × X)) (U : I → Domain 4) (C : ℝ),
    IsOpen O ∧ (z.1,z.2.val) ∈ O ∧ 0 ≤ C ∧
    (∀ t x, (t,x) ∈ O → x ∈ (ball : Set X) → x ∈ (U t : Set X)) ∧
    ∀ (t : I) (a : Field p) (f : Data k p), Absolute g t a f →
      ∀ i, WeakBounds (U t) p (k+1) (C * (‖a‖ + ‖f‖)) (a i)

theorem assemble [CompactSpace I] (H : LocalGain g k p) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : I) (a : Field p) (f : Data k p), Absolute g t a f →
      ∃ u : Form (k+1) p, underlying u = a ∧ (∑ i, ‖u i‖) ≤ B * (‖a‖ + ‖f‖) := by
  classical
  unfold LocalGain at H
  choose O U C ho hz hc hu hw using H
  have hK : IsCompact ((univ : Set I) ×ˢ K) := isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover O ho (by
    intro z h
    exact mem_iUnion.mpr ⟨(z.1,⟨z.2,h.2⟩),hz _⟩)
  let e := (Fintype.equivFin ↥s).symm
  let Z := fun j => (e j).val
  let L := 1 + ∑ j, C (Z j)
  have hL : 0 < L := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => hc _)
  let N : ℝ := Fintype.card (P102.U4.SobolevIndex 4 (k+1))
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨1 + (Fintype.card D : ℝ) * (N * L), by positivity, ?_⟩
  intro t a f ha
  let V := fun j => U (Z j) t
  have hcov : (ball : Set X) ⊆ ⋃ j, (V j : Set X) := by
    intro x hx
    obtain ⟨z,hz',hox⟩ := mem_iUnion₂.mp (hs (show (t,x) ∈ (univ : Set I) ×ˢ K from
      ⟨trivial,Metric.ball_subset_closedBall hx⟩))
    obtain ⟨j,hj⟩ := e.surjective ⟨z,hz'⟩
    have he : Z j = z := congrArg Subtype.val hj
    exact mem_iUnion.mpr ⟨j,hu _ t x (by rw [he]; exact hox) hx⟩
  let M := ‖a‖ + ‖f‖
  have hb (i : D) : WeakBounds ball p (k+1) (L * M) (a i) := by
    apply (glue V hcov (a i) (fun j => C (Z j) * M) (fun j => hw _ t a f ha i)).mono
    unfold L
    rw [add_mul,one_mul,Finset.sum_mul]
    exact add_le_add_left ((norm_le_pi_norm a i).trans (le_add_of_nonneg_right (norm_nonneg f))) _
  choose u he hb' using fun i => Flat.toSobolev (hb i)
  refine ⟨u,funext fun i => Lp.ext (he i),?_⟩
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb' i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change _ * (N * (L * M)) ≤ (1 + _ * (N * L)) * M
  rw [← mul_assoc N, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by unfold M; positivity)

open P201Specs.Elliptic.LocalW2p

def pullCost (L : ℝ) : ℕ → ℝ
  | 0 => L
  | n+1 => L + Fintype.card D * (2^n * L * pullCost L n)

theorem pullCost_nonneg {L : ℝ} (hl : 0 ≤ L) (n : ℕ) : 0 ≤ pullCost L n := by
  induction n with
  | zero => exact hl
  | succ n ih => rw [pullCost]; positivity

/-- Iteration of the first weak chain rule. The coordinate functions
J i j are the j-th components of the derivatives in direction i. -/
theorem pullHigher {U V : Domain 4} {L : ℝ} (hl : 0 ≤ L)
    (ψ : X → X) (J : D → D → SmoothCoefficient ℝ V)
    (lp : ∀ (w : X → ℝ) (M : ℝ), LpBound U p M w → LpBound V p (L*M) (w ∘ ψ))
    (chain : ∀ (w : X → ℝ) (d : D → X → ℝ), (∀ j, Derivative U p j w (d j)) →
      ∀ i, gradD V i (w ∘ ψ) = regularDistribution V (∑ j, (J i j).val * (d j ∘ ψ)))
    (hj : ∀ i j, Jets k L (J i j)) {w : X → ℝ} {M : ℝ} (hw : WeakBounds U p k M w) :
    WeakBounds V p k (pullCost L k * M) (w ∘ ψ) := by
  induction k generalizing w with
  | zero => exact (lp w M ⟨hw.1,hw.2.1⟩).weakZero
  | succ n ih =>
    have hm := lpNorm_nonneg.trans hw.2.1
    have hn := pullCost_nonneg hl n
    have h0 := lp w M ⟨hw.1,hw.2.1⟩
    choose d hd hb using firstRep hw
    have hh (j : D) := ih (fun i l => (hj i l).lower) (hb j)
    rw [pullCost, add_mul]
    apply recover ⟨h0.1,h0.2.trans (le_add_of_nonneg_right (by positivity))⟩
    intro i
    rw [chain w d hd i]
    have hr := WeakBounds.sum (fun j => productBounds hl (hj i j).lower (hh j))
    refine ⟨_,hr.mono ?_,rfl⟩
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
    exact le_add_of_nonneg_left (by positivity)

theorem weakAE {U : Domain 4} {M : ℝ} {v w : X → ℝ}
    (hv : WeakBounds U p k M v) (he : v =ᵐ[domainMeasure U] w) :
    WeakBounds U p k M w := by
  have hw := hv.1.ae_eq he
  have hr : regularDistribution U v = regularDistribution U w :=
    (P102.U4.regular_injectivity 4 ℝ U v w
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hv.1.locallyIntegrable Fact.out))
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hw.locallyIntegrable Fact.out))).mpr he
  refine ⟨hw,?_,?_⟩
  · rw [← toReal_eLpNorm, ← eLpNorm_congr_ae he, toReal_eLpNorm]
    exact hv.2.1
  · rw [← hr]
    exact hv.2.2

/-- Patch regularity on raw representatives, for use before gluing. -/
theorem patchGain (k : ℕ) (hp : 1 < p) (ht : p < ⊤) :
    ∃ η : ℝ, 0 < η ∧ ∀ L : ℝ, 0 ≤ L →
      ∃ C : ℝ, 0 < C ∧ Gain k p η L (1/2) C := by
  obtain ⟨η,hη,H⟩ := Patches.localEstimate k p hp ht
  refine ⟨η,hη,?_⟩
  intro L hl
  obtain ⟨C,hC,hest⟩ := H L hl
  let N : ℝ := Fintype.card (P102.U4.SobolevIndex 4 k)
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨C * (4 + 17*N),by positivity,?_⟩
  intro b A v F h M ha hv hf hh cr dv i
  choose G heg hbg using fun l j => Flat.toSobolev (hf l j)
  obtain ⟨d,hed,hbd⟩ := Flat.toSobolev hh
  have hc : Curl (patch b 1) v (fun l j => P102.U4.sobolevUnderlying (G l j)) := by
    intro l j φ
    exact (integral_congr_ae ((heg l j).mul (Filter.EventuallyEq.refl _ φ))).trans (cr l j φ)
  have hd : Div (patch b 1) A v (P102.U4.sobolevUnderlying d) := by
    intro φ
    exact (integral_congr_ae (hed.mul (Filter.EventuallyEq.refl _ φ))).trans (dv φ)
  obtain ⟨w,he,hb⟩ := hest b A v G d ha (fun j => (hv j).1) hc hd
  apply weakAE _ (he i)
  apply (Flat.fromSobolev (w i)).mono
  apply (Finset.single_le_sum (fun j _ => norm_nonneg (w j)) (Finset.mem_univ i)).trans
  rw [mul_assoc]
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply (add_le_add (add_le_add (Finset.sum_le_sum fun j _ => (hv j).2)
    (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => hbg l j)) hbd).trans
  simp only [Finset.sum_const,Finset.card_univ,D,Fintype.card_fin,nsmul_eq_mul]
  unfold N
  exact le_of_eq (by norm_num; ring)

open scoped MatrixOrder Matrix
open scoped InnerProductSpace
open Matrix

/-- Choose the first column along the inward metric normal associated to
a nonzero conormal n. The other columns annihilate n. -/
theorem normalFrame {G : Matrix D D ℝ} (hg : G.PosDef) {n : D → ℝ} (hn : n ≠ 0) :
    ∃ B : Matrix D D ℝ, ∃ c : ℝ, 0 < c ∧ IsUnit B ∧ B * Bᵀ = G ∧
      Bᵀ *ᵥ n = c • Pi.single 0 1 ∧ G *ᵥ n = c • B.col 0 := by
  obtain ⟨A,ha,hg'⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    hg.isStrictlyPositive
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hg'
  let v : X := WithLp.toLp 2 (Aᵀ *ᵥ n)
  have hv : v ≠ 0 := by
    intro h
    apply hn
    apply (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_transpose A).mpr ha))
    rw [Matrix.mulVec_zero]
    exact congrArg WithLp.ofLp h
  let b := EuclideanSpace.basisFun D ℝ
  let w := NormedSpace.normalize v
  let R := (ℝ ∙ (b 0 - w))ᗮ.reflection
  have hr : R (b 0) = w := Submodule.reflection_sub
    ((b.norm_eq_one 0).trans (NormedSpace.norm_normalize hv).symm)
  let Q := LinearMap.toMatrix b.toBasis b.toBasis R.toLinearEquiv.toLinearMap
  have hq : Q ∈ Matrix.unitaryGroup D ℝ := R.toMatrix_mem_unitaryGroup b b
  have h1 := Matrix.mem_unitaryGroup_iff.mp hq
  have h2 := Matrix.mem_unitaryGroup_iff'.mp hq
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
  have hcol : Q *ᵥ Pi.single 0 1 = w.ofLp := by
    rw [Matrix.mulVec_single_one]
    ext i
    change Q i 0 = w i
    rw [show Q i 0 = R (b 0) i by
      simp only [Q,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply,LinearEquiv.coe_coe]
      rfl,hr]
  have hvec : Aᵀ *ᵥ n = ‖v‖ • (Q *ᵥ Pi.single 0 1) := by
    rw [hcol]
    exact congrArg WithLp.ofLp (NormedSpace.norm_smul_normalize v).symm
  let B := A * Q
  have hb : B * Bᵀ = G := by
    unfold B
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, h1, Matrix.one_mul, hg']
  have hu : IsUnit B := by
    have hbu := (Matrix.isUnit_iff_isUnit_det G).mpr hg.det_pos.ne'.isUnit
    rw [← hb, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul,Matrix.det_transpose] at hbu
    exact (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_of_mul_isUnit_left hbu)
  have ht : Bᵀ *ᵥ n = ‖v‖ • Pi.single 0 1 := by
    unfold B
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hvec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  refine ⟨B,‖v‖,norm_pos_iff.mpr hv,hu,hb,ht,?_⟩
  rw [← hb, ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_smul, Matrix.mulVec_single_one]

/-- The divergence coefficient in a coordinate map with derivative J,
before the optional constant rescaling of the whole divergence equation. -/
def transformed (G J : Matrix D D ℝ) : Matrix D D ℝ :=
  (|J.det| * (Real.sqrt G.det)⁻¹) • (J⁻¹ * G * J⁻¹ᵀ)

theorem normalized {G B : Matrix D D ℝ} (hu : IsUnit B) (hb : B * Bᵀ = G) :
    transformed G B = 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det B).mp hu
  unfold transformed
  rw [← hb, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs,
    mul_inv_cancel₀ (abs_pos.mpr hd.ne_zero).ne', one_smul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hd, Matrix.one_mul, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ hd, Matrix.transpose_one]

theorem transformedSymm {G J : Matrix D D ℝ} (hg : G.IsSymm) :
    (transformed G J).IsSymm := by
  unfold transformed Matrix.IsSymm
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hg.eq, Matrix.mul_assoc]

theorem faceZero {G J : Matrix D D ℝ} (hg : G.IsSymm) (hj : IsUnit J)
    {n : D → ℝ} {c d : ℝ} (hc : c ≠ 0)
    (ht : Jᵀ *ᵥ n = c • Pi.single 0 1) (hn : G *ᵥ n = d • J.col 0)
    (j : D) (hj0 : j ≠ 0) : transformed G J 0 j = 0 := by
  have hd := (Matrix.isUnit_iff_isUnit_det J).mp hj
  have h : (J⁻¹ * G * J⁻¹ᵀ) *ᵥ (c • Pi.single 0 1) = d • Pi.single 0 1 := by
    rw [← ht, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ hd, Matrix.transpose_one, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hn, Matrix.mulVec_smul, ← Matrix.mulVec_single_one,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
  rw [Matrix.mulVec_smul, Matrix.mulVec_single_one] at h
  have h' := congrFun h j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hj0, mul_zero] at h'
  have hz : (J⁻¹ * G * J⁻¹ᵀ) j 0 = 0 := (mul_eq_zero.mp h').resolve_left hc
  have hs := (transformedSymm (J := J) hg).eq
  rw [← hs, Matrix.transpose_apply]
  simp [transformed,hz]

variable (g)
def normal (t : I) (x : X) : X := WithLp.toLp 2 (g.inv t x *ᵥ x.ofLp)

theorem normalSmooth (t : I) : ContDiffOn ℝ ∞ (normal g t) K := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  simp only [normal, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  apply ContDiffOn.sum
  intro j _
  exact (g.smooth t i j).mul (contDiffOn_piLp_apply 2)

theorem normalContinuous :
    ContinuousOn (fun z : I × X => normal g z.1 z.2) (univ ×ˢ K) := by
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply continuousOn_finsetSum
  intro j _
  apply (invContinuous g i j).mul
  fun_prop

theorem normalPositive (t : I) {x : X} (hx : ‖x‖ = 1) :
    0 < ⟪x,normal g t x⟫_ℝ := by
  have he : x.ofLp ≠ 0 := by
    intro h
    have hz : x = 0 := by ext i; exact congrFun h i
    simp [hz] at hx
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact (g.positive t x (by simpa [K] using hx.le)).dotProduct_mulVec_pos he

/-- Uniform width on which the normal segment is inside exactly on its
positive side, including the case of a zero transverse coordinate. -/
theorem collarSide [CompactSpace I] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : I, ∀ x : X, ‖x‖ = 1 → ∀ r : ℝ, r < δ →
      (x - r • normal g t x ∈ (ball : Set X) ↔ 0 < r) := by
  let S := (univ : Set I) ×ˢ Metric.sphere (0 : X) 1
  have hs : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
  have hn : ContinuousOn (fun z : I × X => normal g z.1 z.2) S :=
    (normalContinuous g).mono fun z hz => ⟨hz.1,Metric.sphere_subset_closedBall hz.2⟩
  let F := fun z : I × X => 2 * ⟪z.2,normal g z.1 z.2⟫_ℝ /
    (1 + ‖normal g z.1 z.2‖^2)
  have hc : ContinuousOn F S :=
    (continuousOn_const.mul (continuous_snd.continuousOn.inner hn)).div
      (continuousOn_const.add (hn.norm.pow 2)) (fun z _ => by positivity)
  have hp (z : I × X) (hz : z ∈ S) : 0 < F z := by
    have := normalPositive g z.1 (x := z.2) (by simpa using hz.2)
    unfold F
    positivity
  obtain ⟨δ,hδ,h⟩ := hs.exists_forall_le' hc hp
  refine ⟨δ,hδ,?_⟩
  intro t x hx r hr
  have hh : r < 2 * ⟪x,normal g t x⟫_ℝ / (1 + ‖normal g t x‖^2) :=
    hr.trans_le (h (t,x) ⟨trivial,by simpa using hx⟩)
  have hpos : 0 < 2 * ⟪x,normal g t x⟫_ℝ - r * ‖normal g t x‖^2 := by
    rcases le_total r 0 with hr'|hr'
    · have := mul_nonpos_of_nonpos_of_nonneg hr' (sq_nonneg ‖normal g t x‖)
      linarith [normalPositive g t hx]
    · linarith [(lt_div_iff₀ (by positivity : 0 < 1 + ‖normal g t x‖^2)).mp hh]
  change x - r • normal g t x ∈ Metric.ball (0 : X) 1 ↔ _
  rw [Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
    norm_sub_sq_real, hx, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have he := mul_pos_iff_of_pos_right hpos (a := r)
  constructor
  · intro hle
    apply he.mp
    linarith
  · intro hle
    linarith [he.mpr hle]

def surface (x : X) (T : X →L[ℝ] X) (y : X) := NormedSpace.normalize (x + T y)

theorem surface_unit {x : X} {T : X →L[ℝ] X} (hx : ‖x‖ = 1)
    (hT : ∀ y, ⟪x,T y⟫_ℝ = 0) (y : X) : ‖surface x T y‖ = 1 := by
  apply NormedSpace.norm_normalize
  intro h
  have he := norm_add_sq_real x (T y)
  rw [h,hT,hx,norm_zero] at he
  nlinarith [sq_nonneg ‖T y‖]

def boundaryMap (t : I) (x : X) (T : X →L[ℝ] X) (c : ℝ) (y : X) :=
  surface x T y - (y 0 / c) • normal g t (surface x T y)

theorem boundarySmooth (t : I) {x : X} {T : X →L[ℝ] X} (c : ℝ)
    (hx : ‖x‖ = 1) (hT : ∀ y, ⟪x,T y⟫_ℝ = 0) :
    ContDiff ℝ ∞ (boundaryMap g t x T c) := by
  have hu := surface_unit hx hT
  have hn (y : X) : x + T y ≠ 0 := NormedSpace.norm_normalize_eq_one_iff.mp (hu y)
  have hf : ContDiff ℝ ∞ (fun y => x + T y) := contDiff_const.add T.contDiff
  have hs : ContDiff ℝ ∞ (surface x T) :=
    ((hf.norm ℝ hn).inv (fun y => norm_ne_zero_iff.mpr (hn y))).smul hf
  have hc : ContDiff ℝ ∞ (normal g t ∘ surface x T) :=
    (normalSmooth g t).comp_contDiff hs (fun y => by simpa [K] using (hu y).le)
  exact hs.sub (((contDiff_piLp_apply 2 (i := (0 : D))).div_const c).smul hc)

theorem boundarySide [CompactSpace I] {x : X} {T : X →L[ℝ] X} {c : ℝ}
    (hc : 0 < c) (hx : ‖x‖ = 1) (hT : ∀ y, ⟪x,T y⟫_ℝ = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ (t : I) (y : X), y 0 < r →
      (boundaryMap g t x T c y ∈ (ball : Set X) ↔ 0 < y 0) := by
  obtain ⟨δ,hd,h⟩ := collarSide g
  refine ⟨δ*c,mul_pos hd hc,?_⟩
  intro t y hy
  exact (h t _ (surface_unit hx hT y) _ ((div_lt_iff₀ hc).mpr hy)).trans (div_pos_iff_of_pos_right hc)

theorem surfaceDerivative {x : X} {T : X →L[ℝ] X}
    (hx : ‖x‖ = 1) (hT : ∀ y, ⟪x,T y⟫_ℝ = 0) :
    HasFDerivAt (surface x T) T 0 := by
  have hf : HasFDerivAt (fun y => x + T y) T 0 := T.hasFDerivAt.const_add x
  have hq : HasFDerivAt (fun y => ‖x + T y‖^2) (0 : X →L[ℝ] ℝ) 0 := by
    convert hf.norm_sq using 1
    ext y
    simp [innerSL_apply_apply,hT]
  have hn : HasFDerivAt (fun y => ‖x + T y‖) (0 : X →L[ℝ] ℝ) 0 := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hq.sqrt (by simp [hx])
  have hi : HasFDerivAt (fun y => ‖x + T y‖⁻¹) (0 : X →L[ℝ] ℝ) 0 := by
    simpa using! (hasDerivAt_inv (by simp [hx] : ‖x + T 0‖ ≠ 0)).comp_hasFDerivAt 0 hn
  simpa [surface,NormedSpace.normalize,hx,Pi.smul_def] using! hi.smul hf

def basis0 : X := WithLp.toLp 2 (Pi.single 0 1)

theorem faceDerivative (t : I) {x : X} {T : X →L[ℝ] X} (c : ℝ)
    (hx : ‖x‖ = 1) (hT : ∀ y, ⟪x,T y⟫_ℝ = 0) (y : X) (hy : y 0 = 0) (v : X) :
    fderiv ℝ (boundaryMap g t x T c) y v =
      fderiv ℝ (surface x T) y v - (v 0 / c) • normal g t (surface x T y) := by
  let l : X →L[ℝ] ℝ := c⁻¹ • PiLp.proj 2 (fun _ : D => ℝ) 0
  have hl : HasFDerivAt (fun z : X => z 0 / c) l y := by
    have he : (fun z : X => z 0 / c) = l := by
      ext z
      change z 0 / c = c⁻¹ * z 0
      rw [div_eq_inv_mul]
    rw [he]
    exact l.hasFDerivAt
  have hu := surface_unit hx hT
  have hn (z : X) : x + T z ≠ 0 := NormedSpace.norm_normalize_eq_one_iff.mp (hu z)
  have hf : ContDiff ℝ ∞ (fun z => x + T z) := contDiff_const.add T.contDiff
  have hs : ContDiff ℝ ∞ (surface x T) :=
    ((hf.norm ℝ hn).inv (fun z => norm_ne_zero_iff.mpr (hn z))).smul hf
  have hc : ContDiff ℝ ∞ (normal g t ∘ surface x T) :=
    (normalSmooth g t).comp_contDiff hs (fun z => by simpa [K] using (hu z).le)
  have h := (hs.differentiable (by simp) y).hasFDerivAt.sub
    (hl.smul (hc.differentiable (by simp) y).hasFDerivAt)
  simpa [hy,l,div_eq_inv_mul (v 0) c] using! DFunLike.congr_fun h.fderiv v

theorem boundaryDerivative (t : I) {x : X} {T : X →L[ℝ] X} (c : ℝ)
    (hx : ‖x‖ = 1) (hT : ∀ y, ⟪x,T y⟫_ℝ = 0) (v : X) :
    fderiv ℝ (boundaryMap g t x T c) 0 v = T v - (v 0 / c) • normal g t x := by
  rw [faceDerivative g t c hx hT 0 (by simp), (surfaceDerivative hx hT).fderiv]
  simp [surface,NormedSpace.normalize,hx]

theorem boundaryFrame (t : I) (x : X) (hx : ‖x‖ = 1) :
    ∃ (T : X →L[ℝ] X) (c : ℝ) (B : Matrix D D ℝ),
      0 < c ∧ (∀ y, ⟪x,T y⟫_ℝ = 0) ∧ T basis0 = 0 ∧ IsUnit B ∧ transformed (g.inv t x) B = 1 ∧
      ∀ v : X, (fderiv ℝ (boundaryMap g t x T c) 0 v).ofLp = B *ᵥ v.ofLp := by
  have hn : -x.ofLp ≠ 0 := neg_ne_zero.mpr (by
    intro h
    have hz : x = 0 := by ext i; exact congrFun h i
    simp [hz] at hx)
  obtain ⟨B,c,hc,hu,hb,ht,hg⟩ :=
    normalFrame (g.positive t x (by simpa [K] using hx.le)) hn
  let b : X := WithLp.toLp 2 (B.col 0)
  let l : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : D => ℝ) 0
  let T : X →L[ℝ] X := B.toEuclideanLin.toContinuousLinearMap - l.smulRight b
  have he (v : X) : T v = WithLp.toLp 2 (B *ᵥ v.ofLp) - v 0 • b := rfl
  have hi (w : D → ℝ) : ⟪x,(WithLp.toLp 2 (B *ᵥ w) : X)⟫_ℝ = -(c * w 0) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,WithLp.ofLp_toLp,
      dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [Matrix.mulVec_neg,neg_eq_iff_eq_neg] at ht
    rw [ht,neg_dotProduct,smul_dotProduct,single_one_dotProduct]
    rfl
  have hi0 : ⟪x,b⟫_ℝ = -c := by
    simpa [Matrix.mulVec_single_one,b] using hi (Pi.single 0 1)
  have hT (y : X) : ⟪x,T y⟫_ℝ = 0 := by
    rw [he,inner_sub_right,hi,real_inner_smul_right,hi0]
    ring
  have hnorm : normal g t x = -(c • b) := by
    rw [Matrix.mulVec_neg,neg_eq_iff_eq_neg] at hg
    exact congrArg (WithLp.toLp 2) hg
  refine ⟨T,c,B,hc,hT,by simp [he,basis0,b],hu,normalized hu hb,?_⟩
  intro v
  rw [boundaryDerivative g t c hx hT, he, hnorm, smul_neg,smul_smul,
    div_mul_cancel₀ _ hc.ne',sub_neg_eq_add,sub_add_cancel]

theorem surfaceTangent {x : X} {T : X →L[ℝ] X} (hx : ‖x‖ = 1)
    (hT : ∀ y, ⟪x,T y⟫_ℝ = 0) (h0 : T basis0 = 0) (y : X) :
    fderiv ℝ (surface x T) y basis0 = 0 ∧
    ∀ v : X, ⟪surface x T y,fderiv ℝ (surface x T) y v⟫_ℝ = 0 := by
  have hu := surface_unit hx hT
  have hn : x + T y ≠ 0 := NormedSpace.norm_normalize_eq_one_iff.mp (hu y)
  have hf : HasFDerivAt (fun z => x + T z) T y := T.hasFDerivAt.const_add x
  have hd : DifferentiableAt ℝ (NormedSpace.normalize : X → X) (x + T y) :=
    ((differentiableAt_id.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul differentiableAt_id
  have hs : DifferentiableAt ℝ (surface x T) y := hd.comp y hf.differentiableAt
  constructor
  · have he := DFunLike.congr_fun (hd.hasFDerivAt.comp y hf).fderiv basis0
    simpa [h0] using! he
  intro v
  have he := hs.hasFDerivAt.norm_sq
  have eq : (fun z => ‖surface x T z‖ ^ 2) = fun _ => (1 : ℝ) := by ext z; simp [hu]
  rw [eq] at he
  have hv := DFunLike.congr_fun (he.unique (hasFDerivAt_const (1 : ℝ) y)) v
  simpa [innerSL_apply_apply] using hv

theorem boundaryFace (t : I) {x : X} {T : X →L[ℝ] X} {c : ℝ}
    (hc : 0 < c) (hx : ‖x‖ = 1) (hT : ∀ y, ⟪x,T y⟫_ℝ = 0) (h0 : T basis0 = 0)
    (y : X) (hy : y 0 = 0) (J : Matrix D D ℝ) (hj : IsUnit J)
    (he : ∀ v : X, (fderiv ℝ (boundaryMap g t x T c) y v).ofLp = J *ᵥ v.ofLp)
    (j : D) (hj0 : j ≠ 0) : transformed (g.inv t (boundaryMap g t x T c y)) J 0 j = 0 := by
  let s := surface x T y
  have hu : ‖s‖ = 1 := surface_unit hx hT y
  have hp := normalPositive g t hu
  obtain ⟨hs,hv⟩ := surfaceTangent hx hT h0 y
  have hmap : boundaryMap g t x T c y = s := by simp [boundaryMap,hy,s]
  rw [hmap]
  have hh (v : X) : ⟪s,fderiv ℝ (boundaryMap g t x T c) y v⟫_ℝ =
      -(⟪s,normal g t s⟫_ℝ / c) * v 0 := by
    rw [faceDerivative g t c hx hT y hy, inner_sub_right, real_inner_smul_right]
    change ⟪surface x T y,_⟫_ℝ - _ * ⟪s,normal g t s⟫_ℝ = _
    rw [hv]
    ring
  have ht : Jᵀ *ᵥ s.ofLp = -(⟪s,normal g t s⟫_ℝ / c) • Pi.single 0 1 := by
    have hdot (w : D → ℝ) :
        (Jᵀ *ᵥ s.ofLp) ⬝ᵥ w = (-(⟪s,normal g t s⟫_ℝ / c) • Pi.single 0 1) ⬝ᵥ w := by
      have h := hh (WithLp.toLp 2 w)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,he,dotProduct_comm,
        dotProduct_mulVec, ← Matrix.mulVec_transpose] at h
      rw [smul_dotProduct,single_one_dotProduct]
      exact h
    ext i
    simpa only [dotProduct_single_one] using hdot (Pi.single i 1)
  have hn : g.inv t s *ᵥ s.ofLp = (-c) • J.col 0 := by
    have h := he basis0
    rw [faceDerivative g t c hx hT y hy, hs, zero_sub] at h
    have he0 : basis0 0 = 1 := by simp [basis0]
    rw [he0,show basis0.ofLp = Pi.single 0 1 from rfl, Matrix.mulVec_single_one] at h
    rw [← h]
    change (normal g t s).ofLp = (-c) • (-((1 / c) • normal g t s)).ofLp
    ext i
    simp
    field_simp
  exact faceZero (g.positive t s (by simpa [K] using hu.le)).isHermitian.isSymm hj
    (neg_ne_zero.mpr (div_pos hp hc).ne') ht hn j hj0

/-- Affine interior coordinates on a sufficiently small closed ball. -/
theorem interiorFrame (t : I) (x : X) (hx : x ∈ (ball : Set X)) :
    ∃ (Φ : X → X) (B : Matrix D D ℝ) (r : ℝ), ContDiff ℝ ∞ Φ ∧ Φ 0 = x ∧
      IsUnit B ∧ transformed (g.inv t x) B = 1 ∧ 0 < r ∧
      MapsTo Φ (Metric.closedBall 0 r) (ball : Set X) ∧
      ∀ y v : X, (fderiv ℝ Φ y v).ofLp = B *ᵥ v.ofLp := by
  have hn : (Pi.single 0 1 : D → ℝ) ≠ 0 := by
    intro he
    simpa using congrFun he 0
  obtain ⟨B,_,_,hu,hb,_⟩ :=
    normalFrame (g.positive t x (Metric.ball_subset_closedBall hx)) hn
  let L : X →L[ℝ] X := B.toEuclideanLin.toContinuousLinearMap
  let Φ := fun y => x + L y
  have hs : ContDiff ℝ ∞ Φ := contDiff_const.add L.contDiff
  have h0 : Φ 0 = x := by simp [Φ]
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    ((ball.isOpen.preimage hs.continuous).mem_nhds
      (show (0 : X) ∈ Φ ⁻¹' (ball : Set X) from by rw [mem_preimage,h0]; exact hx))
  refine ⟨Φ,B,r/2,hs,h0,hu,normalized hu hb,by positivity,
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub,?_⟩
  intro y v
  have h : HasFDerivAt Φ L y := L.hasFDerivAt.const_add x
  rw [h.fderiv]
  rfl

section Families
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Set E} {u : Set F} {f : I → E → F} {q : I → F → G}

/-- Spatial smoothness and joint continuity of every spatial jet.
Only the second variable is differentiated. -/
structure Family (s : Set E) (f : I → E → F) : Prop where
  unique : UniqueDiffOn ℝ s
  smooth : ∀ t, ContDiffOn ℝ ∞ (f t) s
  jets : ∀ n : ℕ, ContinuousOn (fun z : I × E =>
    iteratedFDerivWithin ℝ n (f z.1) s z.2) (univ ×ˢ s)

theorem Family.cont (h : Family s f) :
    ContinuousOn (fun z : I × E => f z.1 z.2) (univ ×ˢ s) := by
  apply ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F 0).continuous.comp_continuousOn
    (h.jets 0)).congr
  intro z _
  exact (iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (s := s) (x := z.2) (f := f z.1) 0).symm

theorem Family.fixed (hs : UniqueDiffOn ℝ s) {φ : E → F} (h : ContDiffOn ℝ ∞ φ s) :
    Family s (fun _ : I => φ) := by
  refine ⟨hs,fun _ => h,fun n => ?_⟩
  exact (h.continuousOn_iteratedFDerivWithin (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω)) hs).comp
    continuous_snd.continuousOn (fun z hz => hz.2)

theorem Family.pair {b : I → E → G} (hf : Family s f) (hb : Family s b) :
    Family s (fun t x => (f t x,b t x)) := by
  refine ⟨hf.unique, fun t => (hf.smooth t).prodMk (hb.smooth t), fun n => ?_⟩
  apply ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => E) F G).continuous.comp_continuousOn
    ((hf.jets n).prodMk (hb.jets n))).congr
  intro z hz
  exact iteratedFDerivWithin_prodMk (hf.smooth z.1 z.2 hz.2) (hb.smooth z.1 z.2 hz.2)
    hf.unique hz.2 (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))

theorem Family.comp (hq : Family u q) (hf : Family s f) (hm : ∀ t, MapsTo (f t) s u) :
    Family s (fun t => q t ∘ f t) := by
  refine ⟨hf.unique,fun t => (hq.smooth t).comp (hf.smooth t) (hm t),fun n => ?_⟩
  let R := fun z : I × E => ftaylorSeriesWithin ℝ (q z.1) u (f z.1 z.2)
  let S := fun z : I × E => ftaylorSeriesWithin ℝ (f z.1) s z.2
  suffices ContinuousOn (fun z => (R z).taylorComp (S z) n) (univ ×ˢ s) by
    apply this.congr
    intro z hz
    exact iteratedFDerivWithin_comp (hq.smooth z.1 _ (hm z.1 hz.2))
      (hf.smooth z.1 _ hz.2) hq.unique hf.unique hz.2 (hm z.1) (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  apply continuousOn_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  change ContinuousOn ((fun p => B p.1 p.2) ∘
    (fun z => (R z c.length, fun m => S z (c.partSize m)))) (univ ×ˢ s)
  apply B.analyticOnNhd_uncurry_of_multilinear.continuousOn.comp _ (mapsTo_univ _ _)
  apply ContinuousOn.prodMk
  · exact (hq.jets c.length).comp (continuous_fst.continuousOn.prodMk hf.cont)
      (fun z hz => ⟨trivial,hm z.1 hz.2⟩)
  · exact continuousOn_pi.mpr fun i => hf.jets _

theorem Family.deriv (hf : Family s f) :
    Family s (fun t => fderivWithin ℝ (f t) s) := by
  refine ⟨hf.unique,fun t => (hf.smooth t).fderivWithin hf.unique (by simp),fun n => ?_⟩
  apply ((continuousMultilinearCurryRightEquiv' ℝ n E F).continuous.comp_continuousOn
    (hf.jets (n+1))).congr
  intro z hz
  simp only [Function.comp_apply,iteratedFDerivWithin_succ_eq_comp_right hf.unique hz.2,
    LinearIsometryEquiv.apply_symm_apply]

theorem Family.post (hf : Family s f) {φ : F → G} (h : ContDiff ℝ ∞ φ) :
    Family s (fun t x => φ (f t x)) :=
  (Family.fixed uniqueDiffOn_univ h.contDiffOn).comp hf (fun _ => mapsTo_univ _ _)

theorem Family.restrict (hf : Family s f) {v : Set E} (hv : UniqueDiffOn ℝ v) (h : v ⊆ s) :
    Family v f :=
  hf.comp (Family.fixed hv contDiffOn_id) (fun _ => fun _ hx => h hx)

theorem Family.reindex {Z : Type} [TopologicalSpace Z] (hf : Family s f)
    {r : Z → I} (hr : Continuous r) : Family s (fun z => f (r z)) :=
  ⟨hf.unique,fun z => hf.smooth _, fun n => (hf.jets n).comp
    (f := fun z : Z × E => (r z.1,z.2)) (by fun_prop) (fun z hz => ⟨trivial,hz.2⟩)⟩

theorem Family.add {b : I → E → F} (hf : Family s f) (hb : Family s b) :
    Family s (fun t x => f t x + b t x) :=
  (hf.pair hb).post (φ := fun z => z.1 + z.2) (by fun_prop)

theorem Family.mul {a b : I → E → ℝ} (ha : Family s a) (hb : Family s b) :
    Family s (fun t x => a t x * b t x) :=
  (ha.pair hb).post (φ := fun z => z.1 * z.2) (by fun_prop)

theorem Family.smul {a : I → E → ℝ} (ha : Family s a) (hf : Family s f) :
    Family s (fun t x => a t x • f t x) :=
  (ha.pair hf).post (φ := fun z => z.1 • z.2) (by fun_prop)

theorem Family.sum {ι : Type} (hs : UniqueDiffOn ℝ s) (a : Finset ι)
    {b : ι → I → E → F} (hb : ∀ i ∈ a, Family s (b i)) :
    Family s (fun t x => ∑ i ∈ a, b i t x) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using (Family.fixed (I := I) hs (contDiffOn_const (c := (0 : F))))
  | @insert i a hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hb i (by simp)).add (ih (fun j hj => hb j (by simp [hj])))

theorem Family.pi {ι : Type} [Fintype ι] {b : I → E → ι → F}
    (hs : UniqueDiffOn ℝ s) (hb : ∀ i, Family s (fun t x => b t x i)) :
    Family s b := by
  classical
  let L := fun i : ι => ContinuousLinearMap.single ℝ (fun _ : ι => F) i
  have hh (i : ι) : Family s (fun t x => L i (b t x i)) :=
    (hb i).post (L i).contDiff
  have h := Family.sum hs Finset.univ (fun i _ => hh i)
  have he : (fun t x => ∑ i, L i (b t x i)) = b := by
    ext t x j
    simp [L,Finset.sum_apply,Pi.single_apply]
  rwa [he] at h

theorem Family.bounds [CompactSpace I] (hf : Family s f) (hs : IsCompact s) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t, ∀ n : ℕ, n ≤ k → ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ n (f t) s x‖ ≤ L := by
  choose B hb using fun n => (isCompact_univ.prod hs).exists_bound_of_continuousOn (hf.jets n)
  refine ⟨∑ n ∈ Finset.range (k+1), |B n|, by positivity,?_⟩
  intro t n hn x hx
  exact (hb n (t,x) ⟨trivial,hx⟩).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_range.mpr (by omega))))

end Families

theorem invFamily (i j : D) : Family K (fun t x => g.inv t x i j) :=
  ⟨patchUnique false,fun t => g.smooth t i j,fun n => g.jets n i j⟩

theorem normalFamily : Family K (normal g) := by
  have hu : UniqueDiffOn ℝ K := patchUnique false
  have hh : Family K (fun t x => g.inv t x *ᵥ x.ofLp) := by
    apply Family.pi hu
    intro i
    exact Family.sum hu Finset.univ (fun j _ =>
      (invFamily g i j).mul (Family.fixed hu (contDiffOn_piLp_apply 2 (i := j))))
  exact hh.post (PiLp.continuousLinearEquiv 2 ℝ (fun _ : D => ℝ)).symm.contDiff

theorem boundaryFamily {x : X} {T : X →L[ℝ] X} (c : ℝ)
    (hx : ‖x‖ = 1) (hT : ∀ y, ⟪x,T y⟫_ℝ = 0) :
    Family univ (fun t => boundaryMap g t x T c) := by
  have hu := surface_unit hx hT
  have hn (y : X) : x + T y ≠ 0 := NormedSpace.norm_normalize_eq_one_iff.mp (hu y)
  have hf : ContDiff ℝ ∞ (fun y => x + T y) := contDiff_const.add T.contDiff
  have hs : ContDiff ℝ ∞ (surface x T) :=
    ((hf.norm ℝ hn).inv (fun y => norm_ne_zero_iff.mpr (hn y))).smul hf
  have h := Family.fixed (I := I) uniqueDiffOn_univ hs.contDiffOn
  have hN := (normalFamily g).comp h (fun _ y _ => by simpa [K] using (hu y).le)
  have hr : Family univ (fun _ : I => fun y : X => y 0 / c) :=
    Family.fixed uniqueDiffOn_univ ((contDiff_piLp_apply 2).div_const c).contDiffOn
  exact (h.pair (hr.smul hN)).post (φ := fun z => z.1 - z.2) (by fun_prop)

section Coefficients

variable {s : Set X} {A B : I → Coeff}

def EntryFamily (s : Set X) (A : I → Coeff) : Prop :=
  ∀ i j, Family s (fun t x => A t x i j)

theorem Family.prod {ι : Type} (hs : UniqueDiffOn ℝ s) (a : Finset ι)
    {b : ι → I → X → ℝ} (hb : ∀ i ∈ a, Family s (b i)) :
    Family s (fun t x => ∏ i ∈ a, b i t x) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using (Family.fixed (I := I) hs (contDiffOn_const (c := (1 : ℝ))))
  | @insert i a hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hb i (by simp)).mul (ih (fun j hj => hb j (by simp [hj])))

theorem Family.offZero {a : I → X → ℝ} (h : Family s a)
    (hne : ∀ t, ∀ x ∈ s, a t x ≠ 0) {φ : ℝ → ℝ}
    (hp : ContDiffOn ℝ ∞ φ ({0}ᶜ : Set ℝ)) : Family s (fun t x => φ (a t x)) :=
  (Family.fixed isClosed_singleton.isOpen_compl.uniqueDiffOn hp).comp h (fun t x hx => hne t x hx)

theorem Family.inv {a : I → X → ℝ} (h : Family s a)
    (hne : ∀ t, ∀ x ∈ s, a t x ≠ 0) : Family s (fun t x => (a t x)⁻¹) :=
  h.offZero hne (contDiffOn_id.inv (fun _ hx => hx))

theorem Family.sqrt {a : I → X → ℝ} (h : Family s a)
    (hne : ∀ t, ∀ x ∈ s, a t x ≠ 0) : Family s (fun t x => Real.sqrt (a t x)) :=
  h.offZero hne (contDiffOn_id.sqrt (fun _ hx => hx))

theorem Family.abs {a : I → X → ℝ} (h : Family s a)
    (hne : ∀ t, ∀ x ∈ s, a t x ≠ 0) : Family s (fun t x => |a t x|) := by
  simpa only [← sq,Real.sqrt_sq_eq_abs] using
    (h.mul h).sqrt (fun t x hx => mul_ne_zero (hne t x hx) (hne t x hx))

theorem EntryFamily.det (h : EntryFamily s A) :
    Family s (fun t x => (A t x).det) := by
  have hs := (h 0 0).unique
  simp_rw [Matrix.det_apply']
  apply Family.sum hs
  intro σ _
  exact (Family.fixed hs contDiffOn_const).mul (Family.prod hs _ (fun i _ => h (σ i) i))

theorem EntryFamily.mul (ha : EntryFamily s A) (hb : EntryFamily s B) :
    EntryFamily s (fun t x => A t x * B t x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Family.sum (ha 0 0).unique _ (fun l _ => (ha i l).mul (hb l j))

theorem EntryFamily.inv (ha : EntryFamily s A)
    (hu : ∀ t, ∀ x ∈ s, IsUnit (A t x)) : EntryFamily s (fun t x => (A t x)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply (ha.det.inv (fun t x hx => ((Matrix.isUnit_iff_isUnit_det _).mp (hu t x hx)).ne_zero)).mul
  apply EntryFamily.det (A := fun t x => (A t x).updateRow j (Pi.single i 1))
  intro l m
  by_cases h : l = j
  · subst l
    simp only [Matrix.updateRow_self]
    exact Family.fixed (ha 0 0).unique contDiffOn_const
  · simpa only [Matrix.updateRow_ne h] using ha l m

theorem EntryFamily.density (ha : EntryFamily s A)
    (hp : ∀ t, ∀ x ∈ s, (A t x).PosDef) :
    Family s (fun t x => (Real.sqrt (A t x).det)⁻¹) :=
  (ha.det.sqrt (fun t x hx => (hp t x hx).det_pos.ne')).inv
    (fun t x hx => (Real.sqrt_pos.mpr (hp t x hx).det_pos).ne')

theorem EntryFamily.transform (ha : EntryFamily s A) (hb : EntryFamily s B)
    (hp : ∀ t, ∀ x ∈ s, (A t x).PosDef) (hu : ∀ t, ∀ x ∈ s, IsUnit (B t x)) :
    EntryFamily s (fun t x => transformed (A t x) (B t x)) := by
  have hi := hb.inv hu
  have ht : EntryFamily s (fun t x => (B t x)⁻¹ᵀ) := fun i j => hi j i
  have hh := hb.det.abs (fun t x hx => ((Matrix.isUnit_iff_isUnit_det _).mp (hu t x hx)).ne_zero)
  exact fun i j => (hh.mul (ha.density hp)).mul (((hi.mul ha).mul ht) i j)

theorem EntryFamily.bound [CompactSpace I] (ha : EntryFamily s A) (hs : IsCompact s) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t i j (m : ℕ), m ≤ k → ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ m (fun y => A t y i j) s x‖ ≤ L := by
  choose B hb h using fun i j => (ha i j).bounds hs k
  refine ⟨∑ i, ∑ j, B i j, Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hb i j,?_⟩
  intro t i j m hm x hx
  exact (h i j t m hm x hx).trans ((Finset.single_le_sum
    (f := B i) (fun j _ => hb i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, B i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hb _ _) (Finset.mem_univ i)))

theorem densityFamily : Family K g.density :=
  EntryFamily.density (A := g.inv) (invFamily g) g.positive

end Coefficients

open scoped Topology NNReal
open Filter

def jacobian (φ : X → X) (x : X) : Matrix D D ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ φ x).toLinearMap

theorem jacobian_apply (φ : X → X) (x v : X) :
    (fderiv ℝ φ x v).ofLp = jacobian φ x *ᵥ v.ofLp := by
  have h := LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply
    (fderiv ℝ φ x).toLinearMap) v
  exact congrArg WithLp.ofLp h.symm

theorem jacobian_eq {φ : X → X} {x : X} {B : Matrix D D ℝ}
    (h : ∀ v : X, (fderiv ℝ φ x v).ofLp = B *ᵥ v.ofLp) : jacobian φ x = B := by
  apply Matrix.mulVec_injective
  funext w
  exact (jacobian_apply φ x (WithLp.toLp 2 w)).symm.trans (h _)

theorem Family.fullDeriv {Φ : I → X → X} (h : Family univ Φ) :
    Family univ (fun t => fderiv ℝ (Φ t)) := by
  simpa only [fderivWithin_univ] using h.deriv

theorem Family.fullContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : I → X → E} (h : Family univ Φ) :
    Continuous (fun z : I × X => Φ z.1 z.2) := by
  simpa using h.cont

theorem Family.jac {Φ : I → X → X} (h : Family univ Φ) :
    EntryFamily univ (fun t => jacobian (Φ t)) := by
  intro i j
  let v : X := WithLp.toLp 2 (Pi.single j 1)
  have he : (fun t x => jacobian (Φ t) x i j) =
      fun t x => (fderiv ℝ (Φ t) x v) i := by
    funext t x
    rw [jacobian_apply]
    simp [v,Matrix.mulVec_single_one]
  rw [he]
  exact h.fullDeriv.post (φ := fun L => (L v) i) (by fun_prop)

def upperSide (b : Bool) (y : X) : Prop := b = true → 0 < y 0

structure Centered (g : Metrics I) (t₀ : I) (x : X) (b : Bool) (Φ : I → X → X) : Prop where
  family : Family univ Φ
  center : ∀ t, Φ t 0 = x
  unit : IsUnit (jacobian (Φ t₀) 0)
  normalized : transformed (g.inv t₀ x) (jacobian (Φ t₀) 0) = 1
  side : ∀ᶠ y in 𝓝 (0 : X), ∀ t, (Φ t y ∈ (ball : Set X) ↔ upperSide b y) ∧
    ((b = true → 0 ≤ y 0) → Φ t y ∈ K)
  face : b = true → ∀ t y, y 0 = 0 → IsUnit (jacobian (Φ t) y) →
    ∀ j : D, j ≠ 0 → transformed (g.inv t (Φ t y)) (jacobian (Φ t) y) 0 j = 0

theorem centered [CompactSpace I] (t₀ : I) (x : X) (hx : x ∈ K) :
    ∃ b Φ, Centered g t₀ x b Φ := by
  by_cases hi : x ∈ (ball : Set X)
  · obtain ⟨φ,B,r,hs,hx',hu,hb,hr,hm,he⟩ := interiorFrame g t₀ x hi
    have hj := jacobian_eq (he 0)
    refine ⟨false,fun _ => φ,Family.fixed uniqueDiffOn_univ hs.contDiffOn,fun _ => hx',
      hj.symm ▸ hu, ?_, ?_, by simp⟩
    · rwa [hj]
    filter_upwards [Metric.closedBall_mem_nhds (0 : X) hr] with y hy
    exact fun _ => ⟨iff_of_true (hm hy) (by simp [upperSide]),
      fun _ => Metric.ball_subset_closedBall (hm hy)⟩
  have h1 : ‖x‖ = 1 := by
    change x ∉ Metric.ball 0 1 at hi
    simp only [K,Metric.mem_closedBall,Metric.mem_ball,dist_zero_right] at hi hx
    exact le_antisymm hx (not_lt.mp hi)
  obtain ⟨T,c,B,hc,hT,h0,hu,hb,he⟩ := boundaryFrame g t₀ x h1
  have hj := jacobian_eq he
  refine ⟨true,fun t => boundaryMap g t x T c, boundaryFamily g c h1 hT,
    fun t => by simp [boundaryMap,surface,NormedSpace.normalize,h1],?_,?_,?_,?_⟩
  · rwa [hj]
  · rwa [hj]
  · obtain ⟨r,hr,hr'⟩ := boundarySide g hc h1 hT
    filter_upwards [Metric.ball_mem_nhds (0 : X) hr] with y hy
    have hy' : y 0 < r := (le_trans (le_abs_self _) (PiLp.norm_apply_le y 0)).trans_lt
      (by simpa using hy)
    intro t
    refine ⟨by simpa [upperSide] using hr' t y hy',?_⟩
    intro hm
    rcases (hm rfl).eq_or_lt with hz|hp
    · simp [boundaryMap,← hz,K,surface_unit h1 hT]
    · exact Metric.ball_subset_closedBall ((hr' t y hy').mpr hp)
  · exact fun _ t y hy hJ => boundaryFace g t hc h1 hT h0 y hy _ hJ (jacobian_apply _ _)

section Zones
variable {g} {t₀ : I} {x : X} {b : Bool} {Φ : I → X → X}

def inverseNorm (e : X ≃L[ℝ] X) : ℝ≥0 := ‖(e.symm : X →L[ℝ] X)‖₊

theorem inverseNorm_pos (e : X ≃L[ℝ] X) : 0 < inverseNorm e :=
  e.subsingleton_or_nnnorm_symm_pos.resolve_left (not_subsingleton X)

theorem derivativeEquiv {φ : X → X} {y : X} (h : IsUnit (jacobian φ y)) :
    ∃ e : X ≃L[ℝ] X, (e : X →L[ℝ] X) = fderiv ℝ φ y := by
  let B := jacobian φ y
  let l := Matrix.toLinearEquiv (EuclideanSpace.basisFun D ℝ).toBasis B
    ((Matrix.isUnit_iff_isUnit_det B).mp h)
  refine ⟨l.toContinuousLinearEquiv,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change Matrix.toEuclideanLin B v = _
  exact LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply
    (fderiv ℝ φ y).toLinearMap) v

structure Zone (g : Metrics I) (t₀ : I) (x : X) (b : Bool) (Φ : I → X → X)
    (C : Set I) (R : ℝ) (e : X ≃L[ℝ] X) : Prop extends Centered g t₀ x b Φ where
  closed : IsClosed C
  nhds : C ∈ 𝓝 t₀
  pos : 0 < R
  good : ∀ t ∈ C, ∀ y ∈ Metric.closedBall (0 : X) R, IsUnit (jacobian (Φ t) y)
  close : ∀ t ∈ C, ∀ y ∈ Metric.closedBall (0 : X) R,
    ‖fderiv ℝ (Φ t) y - (e : X →L[ℝ] X)‖ ≤ ((inverseNorm e)⁻¹ / 2 : ℝ≥0)
  sides : ∀ t, ∀ y ∈ Metric.closedBall (0 : X) R,
    (Φ t y ∈ (ball : Set X) ↔ upperSide b y) ∧ ((b = true → 0 ≤ y 0) → Φ t y ∈ K)

theorem Centered.zone (h : Centered g t₀ x b Φ) :
    ∃ C R e, Zone g t₀ x b Φ C R e := by
  obtain ⟨e,he⟩ := derivativeEquiv h.unit
  let q : ℝ≥0 := (inverseNorm e)⁻¹ / 2
  let d := fun z : I × X => |(jacobian (Φ z.1) z.2).det|
  let a := fun z : I × X => ‖fderiv ℝ (Φ z.1) z.2 - (e : X →L[ℝ] X)‖
  have hd : Continuous d := h.family.jac.det.fullContinuous.abs
  have ha : Continuous a := (h.family.fullDeriv.fullContinuous.sub continuous_const).norm
  have hd0 : 0 < d (t₀,0) :=
    abs_pos.mpr ((Matrix.isUnit_iff_isUnit_det _).mp h.unit).ne_zero
  have ha0 : a (t₀,0) < q := by
    have hq : 0 < q := half_pos (inv_pos.mpr (inverseNorm_pos e))
    simpa [a,he] using (show (0 : ℝ) < q from hq)
  have hh : ∀ᶠ z in 𝓝 (t₀,(0 : X)), d (t₀,0) / 2 < d z ∧ a z < q :=
    (hd.continuousAt.eventually (lt_mem_nhds (half_lt_self hd0))).and
      (ha.continuousAt.eventually (gt_mem_nhds ha0))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hV h.side)
  have hs := (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  refine ⟨closure U,R/2,e,h,isClosed_closure,mem_of_superset hU subset_closure,
    half_pos hR,?_,?_,fun t y hy => (hs hy).2 t⟩
  · intro t ht y hy
    have hc : Continuous (fun u => d (u,y)) := hd.comp (by fun_prop)
    have hl : d (t₀,0) / 2 ≤ d (t,y) := ContinuousWithinAt.closure_le ht
      continuousWithinAt_const hc.continuousWithinAt
      (fun u hu => (hUV (show (u,y) ∈ U ×ˢ V from ⟨hu,(hs hy).1⟩)).1.le)
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (abs_pos.mp ((half_pos hd0).trans_le hl)).isUnit
  · intro t ht y hy
    have hc : Continuous (fun u => a (u,y)) := ha.comp (by fun_prop)
    exact ContinuousWithinAt.closure_le ht hc.continuousWithinAt continuousWithinAt_const
      (fun u hu => (hUV (show (u,y) ∈ U ×ˢ V from ⟨hu,(hs hy).1⟩)).2.le)

variable {C : Set I} {R : ℝ} {e : X ≃L[ℝ] X}

theorem Zone.approx (h : Zone g t₀ x b Φ C R e) {t : I} (ht : t ∈ C) :
    ApproximatesLinearOn (Φ t) (e : X →L[ℝ] X) (Metric.closedBall 0 R)
      ((inverseNorm e)⁻¹ / 2) := by
  intro y hy z hz
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le'
    (fun u _ => (contDiffOn_univ.mp (h.family.smooth t)).differentiable (by simp) u)
    (h.close t ht) hz hy

theorem Zone.inverse (h : Zone g t₀ x b Φ C R e) {r : ℝ} (hr : 0 < r) (hr' : r ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ C, ∃ P : OpenPartialHomeomorph X X,
      (P : X → X) = Φ t ∧ P.source = Metric.ball 0 r ∧
      Metric.closedBall x δ ⊆ P.target := by
  let q := (inverseNorm e)⁻¹ / 2
  have hq : q < (inverseNorm e)⁻¹ := half_lt_self (inv_pos.mpr (inverseNorm_pos e))
  have hd : 0 < (↑((inverseNorm e)⁻¹) : ℝ) - q := sub_pos.mpr (by exact_mod_cast hq)
  refine ⟨_,mul_pos hd (half_pos hr),?_⟩
  intro t ht
  have ha := (h.approx ht).mono_set ((Metric.ball_subset_ball hr').trans Metric.ball_subset_closedBall)
  refine ⟨ha.toOpenPartialHomeomorph _ _ (Or.inr hq) Metric.isOpen_ball,rfl,rfl,?_⟩
  rw [← h.center t]
  exact ha.closedBall_subset_target (Or.inr hq) Metric.isOpen_ball (half_pos hr).le
    (Metric.closedBall_subset_ball (half_lt_self hr))

theorem patchCompact (b : Bool) : IsCompact (closedPatch b) := by
  cases b
  · exact isCompact_closedBall _ _
  · exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))

theorem patchClosedInfo {y : X} (hy : y ∈ closedPatch b) :
    ‖y‖ ≤ 1 ∧ (b = true → 0 ≤ y 0) := by
  cases b <;> simpa [closedPatch] using hy

theorem scaleClosed {r : ℝ} (hr : 0 ≤ r) {y : X} (hy : y ∈ closedPatch b) :
    r • y ∈ Metric.closedBall (0 : X) r ∧ (b = true → 0 ≤ (r • y) 0) := by
  obtain ⟨h1,h2⟩ := patchClosedInfo hy
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr h1
  · exact fun h => mul_nonneg hr (h2 h)

theorem scalePatch {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) {y : X} (hy : y ∈ closedPatch b) :
    r • y ∈ closedPatch b := by
  obtain ⟨h1,h2⟩ := scaleClosed hr hy
  have hm := Metric.closedBall_subset_closedBall hr' h1
  cases b
  · exact hm
  · exact ⟨hm,h2 rfl⟩

def localMatrix (g : Metrics I) (Φ : I → X → X) (r : ℝ) (t : I) : Coeff :=
  fun y => transformed (g.inv t (Φ t (r • y))) (jacobian (Φ t) (r • y))

theorem Zone.scaledUnit (h : Zone g t₀ x b Φ C R e)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ R) (t : ↥C) (y : X) (hy : y ∈ closedPatch b) :
    IsUnit (jacobian (Φ t) (r • y)) :=
  h.good _ t.property _ (Metric.closedBall_subset_closedBall hr' (scaleClosed hr hy).1)

theorem Zone.scaledMaps (h : Zone g t₀ x b Φ C R e)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ R) (t : I) :
    MapsTo (fun y => Φ t (r • y)) (closedPatch b) K := by
  intro y hy
  obtain ⟨hm,hs⟩ := scaleClosed hr hy
  exact (h.sides t _ (Metric.closedBall_subset_closedBall hr' hm)).2 hs

theorem Zone.coefficients (h : Zone g t₀ x b Φ C R e)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ R) :
    EntryFamily (closedPatch b) (fun t : ↥C => localMatrix g Φ r t) := by
  have hs : Family (closedPatch b) (fun _ : ↥C => fun y : X => r • y) :=
    Family.fixed (patchUnique b) (by fun_prop)
  have hv := (h.family.reindex (continuous_subtype_val (p := fun t => t ∈ C))).comp hs
    (fun _ => mapsTo_univ _ _)
  have hm : EntryFamily (closedPatch b) (fun t : ↥C => fun y => g.inv t (Φ t (r • y))) :=
    fun i j => ((invFamily g i j).reindex continuous_subtype_val).comp hv
      (fun t => h.scaledMaps hr hr' t)
  have hj : EntryFamily (closedPatch b) (fun t : ↥C => fun y => jacobian (Φ t) (r • y)) :=
    fun i j => ((h.family.jac i j).reindex continuous_subtype_val).comp hs
      (fun _ => mapsTo_univ _ _)
  exact hm.transform hj (fun t y hy => g.positive _ _ (h.scaledMaps hr hr' t hy))
    (h.scaledUnit hr hr')

theorem Zone.closeAtCenter (h : Zone g t₀ x b Φ C R e) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ᶠ t in 𝓝 t₀, t ∈ C ∧
      ∀ i j, ∀ y ∈ closedPatch b, ‖localMatrix g Φ r t y i j - (1 : Matrix D D ℝ) i j‖ ≤ η := by
  let t' : ↥C := ⟨t₀,mem_of_mem_nhds h.nhds⟩
  have hz : (0 : X) ∈ closedPatch b := by cases b <;> simp [closedPatch]
  have he : localMatrix g Φ R t' 0 = 1 := by
    simp only [localMatrix,t',smul_zero,h.center]
    exact h.normalized
  have hh : ∀ᶠ z in 𝓝[(univ : Set ↥C) ×ˢ closedPatch b] (t', (0 : X)),
      ∀ i j, ‖localMatrix g Φ R z.1 z.2 i j - (1 : Matrix D D ℝ) i j‖ < η := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc := (((h.coefficients h.pos.le le_rfl i j).cont.sub
      (continuousOn_const (c := (1 : Matrix D D ℝ) i j))).norm) (t',0) ⟨trivial,hz⟩
    exact hc.eventually (gt_mem_nhds (by simpa [he] using hη))
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhdsWithin_prod_iff.mp hh
  rw [nhdsWithin_univ] at hU
  obtain ⟨W,hW,hw⟩ := (mem_nhds_subtype C t' U).mp hU
  obtain ⟨Z,hZ,hz'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hZ
  let d := min 1 (δ/2)
  have hd : 0 < d := lt_min one_pos (half_pos hδ)
  have hd' : d ≤ 1 := min_le_left _ _
  refine ⟨R*d,mul_pos h.pos hd,mul_le_of_le_one_right h.pos.le hd',?_⟩
  filter_upwards [h.nhds,hW] with t ht hwt
  refine ⟨ht,?_⟩
  intro i j y hy
  have hy' : d • y ∈ V := hz' ⟨hδ' (Metric.closedBall_subset_ball
    ((min_le_right 1 (δ/2)).trans_lt (half_lt_self hδ)) (scaleClosed hd.le hy).1),
      scalePatch hd.le hd' hy⟩
  have hm := hsub (show ((⟨t,ht⟩ : ↥C),d • y) ∈ U ×ˢ V from ⟨hw hwt,hy'⟩) i j
  simp only [localMatrix,mul_smul]
  exact hm.le

theorem Zone.regular [CompactSpace I] (h : Zone g t₀ x b Φ C R e)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ r L : ℝ, 0 < r ∧ r ≤ R ∧ 0 ≤ L ∧ ∀ᶠ t in 𝓝 t₀, t ∈ C ∧
      Regular b k η L (localMatrix g Φ r t) := by
  letI : CompactSpace ↥C := isCompact_iff_compactSpace.mp h.closed.isCompact
  obtain ⟨r,hr,hr',hh⟩ := h.closeAtCenter hη
  have ha := h.coefficients hr.le hr'
  obtain ⟨L,hl,hb⟩ := ha.bound (patchCompact b) (k+1)
  refine ⟨r,L,hr,hr',hl,?_⟩
  filter_upwards [hh] with t ht
  let u : ↥C := ⟨t,ht.1⟩
  refine ⟨ht.1,fun y hy => transformedSymm (g.positive _ _ (h.scaledMaps hr.le hr' t hy)).isHermitian.isSymm,
    fun i j => (ha i j).smooth u,hb u,ht.2,?_⟩
  intro hhalf j hj y hy hy0
  exact h.face hhalf t (r • y) (by simp [hy0]) (h.scaledUnit hr.le hr' u y hy) j hj

def scaleMap (φ : X → X) (r : ℝ) : X → X := fun y => φ (r • y)

theorem scaleJac {φ : X → X} (hs : ContDiff ℝ ∞ φ) (r : ℝ) (y : X) :
    jacobian (scaleMap φ r) y = r • jacobian φ (r • y) := by
  have hd := ((hs.differentiable (by simp) (r • y)).hasFDerivAt).comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r)
  apply jacobian_eq
  intro v
  change (fderiv ℝ (φ ∘ fun z => r • z) y v).ofLp = _
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul,Matrix.smul_mulVec]
  exact congrArg (r • ·) (jacobian_apply φ _ v)

theorem scaleBall {r : ℝ} (hr : 0 < r) {u : X} {s : ℝ} :
    r • u ∈ Metric.ball (0 : X) (r*s) ↔ u ∈ Metric.ball (0 : X) s := by
  rw [Metric.mem_ball,Metric.mem_ball,dist_zero_right,dist_zero_right,norm_smul,
    Real.norm_of_nonneg hr.le,mul_lt_mul_iff_right₀ hr]

theorem unscaleBall {r : ℝ} (hr : 0 < r) {u : X} {s : ℝ} :
    r⁻¹ • u ∈ Metric.ball (0 : X) s ↔ u ∈ Metric.ball (0 : X) (r*s) := by
  rw [← scaleBall hr,smul_inv_smul₀ hr.ne']

def rescale (P : OpenPartialHomeomorph X X) {r : ℝ} (hr : 0 < r)
    (hs : P.source = Metric.ball 0 r) : OpenPartialHomeomorph X X where
  toFun := scaleMap P r
  invFun := fun x => r⁻¹ • P.symm x
  source := Metric.ball 0 1
  target := P.target
  map_source' := by
    intro y hy
    apply P.map_source
    rw [hs]; simpa only [mul_one] using (scaleBall hr).mpr hy
  map_target' := by
    intro x hx
    rw [unscaleBall hr,mul_one,← hs]
    exact P.map_target hx
  left_inv' := by
    intro y hy
    have hm : r • y ∈ P.source := by rw [hs]; simpa only [mul_one] using (scaleBall hr).mpr hy
    change r⁻¹ • P.symm (P (r • y)) = y
    rw [P.left_inv hm,inv_smul_smul₀ hr.ne']
  right_inv' := by
    intro x hx
    change P (r • r⁻¹ • P.symm x) = x
    rw [smul_inv_smul₀ hr.ne',P.right_inv hx]
  open_source := Metric.isOpen_ball
  open_target := P.open_target
  continuousOn_toFun := P.continuousOn.comp (f := fun y => r • y) (by fun_prop) (by
    intro y hy
    rw [hs]; simpa only [mul_one] using (scaleBall hr).mpr hy)
  continuousOn_invFun := (continuousOn_const (c := r⁻¹)).smul P.symm.continuousOn

theorem Zone.scaleSmooth (h : Zone g t₀ x b Φ C R e) (t : I) (r : ℝ) :
    ContDiff ℝ ∞ (scaleMap (Φ t) r) :=
  (contDiffOn_univ.mp (h.family.smooth t)).comp (f := fun y => r • y) (by fun_prop)

theorem Zone.scaleGood (h : Zone g t₀ x b Φ C R e) {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ R) {t : I} (ht : t ∈ C) (y : X) (hy : y ∈ K) :
    IsUnit (jacobian (scaleMap (Φ t) r) y) := by
  rw [scaleJac (contDiffOn_univ.mp (h.family.smooth t)),Matrix.isUnit_iff_isUnit_det,
    Matrix.det_smul]
  exact (hr.ne'.isUnit.pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp
    (h.good t ht _ (Metric.closedBall_subset_closedBall hr' (scaleClosed (b := false) hr.le hy).1)))

theorem smoothInverse (P : OpenPartialHomeomorph X X)
    (hs : ContDiff ℝ ∞ P) (hj : ∀ y ∈ P.source, IsUnit (jacobian P y)) :
    ContDiffOn ℝ ∞ P.symm P.target := by
  intro x hx
  obtain ⟨l,hl⟩ := derivativeEquiv (hj _ (P.map_target hx))
  have hf : HasFDerivAt P (l : X →L[ℝ] X) (P.symm x) := by
    rw [hl]
    exact (hs.differentiable (by simp) _).hasFDerivAt
  exact (P.contDiffAt_symm hx hf hs.contDiffAt).contDiffWithinAt

theorem jacobian_det (φ : X → X) (y : X) :
    (jacobian φ y).det = (fderiv ℝ φ y).det := by
  have hh := Matrix.toEuclideanLin.apply_symm_apply (fderiv ℝ φ y).toLinearMap
  change Matrix.toEuclideanLin (jacobian φ y) = _ at hh
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal] at hh
  change _ = LinearMap.det (fderiv ℝ φ y).toLinearMap
  rw [← hh,LinearMap.det_toLin]

theorem transform_scale {J : Matrix D D ℝ} (hJ : IsUnit J) {r : ℝ} (hr : 0 < r)
    (G : Matrix D D ℝ) : transformed G (r • J) = (r^2) • transformed G J := by
  letI := hr.ne'.isUnit.invertible
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  unfold transformed
  rw [Matrix.det_smul,abs_mul,abs_of_pos (pow_pos hr _),Matrix.inv_smul _ _ hd,
    invOf_eq_inv, Matrix.transpose_smul, Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul,smul_smul,smul_smul]
  congr 1
  simp only [D,Fintype.card_fin]
  field_simp

theorem Zone.scaledFamily (h : Zone g t₀ x b Φ C R e) (r : ℝ) :
    Family univ (fun t : ↥C => scaleMap (Φ t) r) :=
  (h.family.reindex continuous_subtype_val).comp
    (Family.fixed uniqueDiffOn_univ (φ := fun y : X => r • y) (by fun_prop))
    (fun _ => mapsTo_univ _ _)

def weight (g : Metrics I) (t : I) (φ : X → X) (r : ℝ) (y : X) :=
  (r^2)⁻¹ * (|(jacobian φ y).det| * g.density t (φ y))

theorem Zone.weightFamily (h : Zone g t₀ x b Φ C R e) {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ R) : Family (closedPatch b) (fun t : ↥C => weight g t (scaleMap (Φ t) r) r) := by
  have hs := h.scaledFamily r
  have hu := patchUnique b
  have hd := (hs.jac.det.restrict hu (subset_univ _)).abs (fun t y hy =>
    ((Matrix.isUnit_iff_isUnit_det _).mp (h.scaleGood hr hr' t.property y
      (by have := (patchClosedInfo hy).1; simpa [K]))).ne_zero)
  have hρ := ((densityFamily g).reindex continuous_subtype_val).comp
    (hs.restrict hu (subset_univ _)) (fun t => h.scaledMaps hr.le hr' t)
  exact (Family.fixed hu (contDiffOn_const (c := (r^2)⁻¹))).mul (hd.mul hρ)

def JetControl (s : Set X) (k : ℕ) (L : ℝ) (f : X → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f s ∧ ∀ n : ℕ, n ≤ k → ∀ y ∈ s, ‖iteratedFDerivWithin ℝ n f s y‖ ≤ L

theorem JetControl.entry {s : Set X} {U : Domain 4} {L : ℝ} {w : X → ℝ}
    (hw : JetControl s k L w) (hu : UniqueDiffOn ℝ s) (hs : (U : Set X) ⊆ s) :
    ∃ a : SmoothCoefficient ℝ U, a.val = w ∧ Jets k L a := by
  refine ⟨⟨w,hw.1.mono hs⟩,rfl,?_⟩
  intro y hy m hm
  have hd := (hw.1.mono hs).contDiffAt (U.isOpen.mem_nhds hy)
  simpa only [iteratedFDerivWithin_eq_iteratedFDeriv hu (hd.of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
      (hs hy)] using hw.2 m hm y (hs hy)

structure Controls (g : Metrics I) (t : I) (b : Bool) (k : ℕ) (r L : ℝ) (φ : X → X) : Prop where
  jac : ∀ i j, JetControl K (k+1) L (fun y => jacobian φ y i j)
  inv : ∀ i j, JetControl K (k+1) L (fun y => (jacobian φ y)⁻¹ i j)
  rhs : JetControl (closedPatch b) k L (weight g t φ r)
  det : ∀ y ∈ K, |(jacobian φ y).det| ≤ L
  recip : ∀ y ∈ K, |(jacobian φ y).det|⁻¹ ≤ L

theorem Zone.controls [CompactSpace I] (h : Zone g t₀ x b Φ C R e) {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ R) (k : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t ∈ C, Controls g t b k r L (scaleMap (Φ t) r) := by
  letI : CompactSpace ↥C := isCompact_iff_compactSpace.mp h.closed.isCompact
  have hk : IsCompact K := isCompact_closedBall _ _
  have hj : EntryFamily K (fun t : ↥C => jacobian (scaleMap (Φ t) r)) :=
    fun i j => ((h.scaledFamily r).jac i j).restrict (patchUnique false) (subset_univ _)
  have hu := fun (t : ↥C) => h.scaleGood hr hr' t.property
  have hi := hj.inv hu
  have hw := h.weightFamily hr hr'
  have hd := hj.det.abs (fun t y hy => ((Matrix.isUnit_iff_isUnit_det _).mp (hu t y hy)).ne_zero)
  have hv := hd.inv (fun t y hy => (abs_pos.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mp (hu t y hy)).ne_zero).ne')
  obtain ⟨A,_,ha⟩ := hj.bound hk (k+1)
  obtain ⟨B,_,hb⟩ := hi.bound hk (k+1)
  obtain ⟨D',_,hd'⟩ := hw.bounds (patchCompact b) k
  obtain ⟨M,hm⟩ := (isCompact_univ.prod hk).exists_bound_of_continuousOn hd.cont
  obtain ⟨N,hn⟩ := (isCompact_univ.prod hk).exists_bound_of_continuousOn hv.cont
  refine ⟨max 1 (max A (max B (max D' (max M N)))),by exact le_max_left _ _,?_⟩
  intro t ht
  let u : ↥C := ⟨t,ht⟩
  refine ⟨fun i j => ⟨(hj i j).smooth u,fun n h y hy => (ha u i j n h y hy).trans (by simp)⟩,
    fun i j => ⟨(hi i j).smooth u,fun n h y hy => (hb u i j n h y hy).trans (by simp)⟩,
    ⟨hw.smooth u,fun n h y hy => (hd' u n h y hy).trans (by simp)⟩,?_,?_⟩
  · intro y hy
    exact (le_abs_self _).trans ((hm (u,y) ⟨trivial,hy⟩).trans (by simp))
  · intro y hy
    exact (le_abs_self _).trans ((hn (u,y) ⟨trivial,hy⟩).trans (by simp))

structure Chart (g : Metrics I) (t : I) (b : Bool) (k : ℕ) (η r L M : ℝ)
    (P : OpenPartialHomeomorph X X) (A : Coeff) : Prop where
  radius : 0 < r
  bound : 1 ≤ M
  source : P.source = (ball : Set X)
  smooth : ContDiff ℝ ∞ P
  inverse : ContDiffOn ℝ ∞ P.symm P.target
  unit : ∀ y ∈ K, IsUnit (jacobian P y)
  side : ∀ y ∈ P.source, P y ∈ (ball : Set X) ↔ upperSide b y
  control : Controls g t b k r M P
  regular : Regular b k η L A
  coeff : ∀ y ∈ K, transformed (g.inv t (P y)) (jacobian P y) = (r^2) • A y

theorem patch_iff (half : Bool) (s : ℝ) (y : X) :
    y ∈ (patch half s : Set X) ↔ y ∈ Metric.ball 0 s ∧ upperSide half y := by
  cases half <;> simp [upperSide,patch,innerBall]

theorem Zone.chart [CompactSpace I] (h : Zone g t₀ x b Φ C R e)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ r L M δ : ℝ, 0 ≤ L ∧ 0 < δ ∧ ∀ᶠ t in 𝓝 t₀,
      ∃ (P : OpenPartialHomeomorph X X) (A : Coeff),
        Chart g t b k η r L M P A ∧
        Metric.ball x δ ∩ (ball : Set X) ⊆ P '' (patch b (1/2) : Set X) := by
  obtain ⟨r,L,hr,hr',hl,ha⟩ := h.regular k hη
  obtain ⟨M,hm,hm'⟩ := h.controls hr hr' k
  obtain ⟨_,_,hp⟩ := h.inverse hr hr'
  obtain ⟨δ,hd,hq⟩ := h.inverse (half_pos hr) ((half_lt_self hr).le.trans hr')
  refine ⟨r,L,M,δ,hl,hd,?_⟩
  filter_upwards [ha] with t ht
  obtain ⟨P,hP,hs,_⟩ := hp t ht.1
  obtain ⟨Q,hQ,hs',hi⟩ := hq t ht.1
  let F := rescale P hr hs
  have hf : (F : X → X) = scaleMap (Φ t) r := by
    change scaleMap P r = _
    rw [hP]
  have hsm : ContDiff ℝ ∞ F := hf.symm ▸ h.scaleSmooth t r
  have hunit : ∀ y ∈ K, IsUnit (jacobian F y) := by rw [hf]; exact h.scaleGood hr hr' ht.1
  have hside (y : X) (hy : y ∈ F.source) : F y ∈ (ball : Set X) ↔ upperSide b y := by
    have hy' : y ∈ closedPatch false := Metric.ball_subset_closedBall hy
    rw [hf]
    exact (h.sides t _ (Metric.closedBall_subset_closedBall hr'
      (scaleClosed hr.le hy').1)).1.trans (by simp [upperSide, mul_pos_iff_of_pos_left hr])
  refine ⟨F,localMatrix g Φ r t,⟨hr,hm,rfl,hsm,
    smoothInverse F hsm (fun y hy => hunit y (Metric.ball_subset_closedBall hy)),
    hunit,hside,by rw [hf]; exact hm' t ht.1,ht.2,?_⟩,?_⟩
  · intro y hy
    rw [hf,scaleJac (contDiffOn_univ.mp (h.family.smooth t))]
    exact transform_scale (h.good t ht.1 _ (Metric.closedBall_subset_closedBall hr'
      (scaleClosed (b := false) hr.le hy).1)) hr _
  · intro z hz
    have hzt := hi (Metric.ball_subset_closedBall hz.1)
    let y := Q.symm z
    have hy : y ∈ Metric.ball 0 (r/2) := hs' ▸ Q.map_target hzt
    have he : F (r⁻¹ • y) = z := by
      rw [hf]
      change Φ t (r • r⁻¹ • y) = z
      rw [smul_inv_smul₀ hr.ne',← hQ]
      exact Q.right_inv hzt
    have hw : r⁻¹ • y ∈ Metric.ball (0 : X) (1/2) := by
      rw [unscaleBall hr,mul_one_div]; exact hy
    have hw' : r⁻¹ • y ∈ F.source :=
      Metric.ball_subset_ball (by norm_num : (1 : ℝ)/2 ≤ 1) hw
    exact ⟨_, (patch_iff b _ _).mpr ⟨hw,(hside _ hw').mp (he.symm ▸ hz.2)⟩,he⟩

theorem charts [CompactSpace I] (g : Metrics I) (t₀ : I) (x : X) (hx : x ∈ K)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (b : Bool) (r L M δ : ℝ), 0 ≤ L ∧ 0 < δ ∧ ∀ᶠ t in 𝓝 t₀,
      ∃ (P : OpenPartialHomeomorph X X) (A : Coeff),
        Chart g t b k η r L M P A ∧
        Metric.ball x δ ∩ (ball : Set X) ⊆ P '' (patch b (1/2) : Set X) := by
  obtain ⟨b,Φ,h⟩ := centered g t₀ x hx
  obtain ⟨C,R,e,hz⟩ := h.zone
  exact ⟨b,hz.chart k hη⟩

end Zones

section Transport
variable {U V : Domain 4} {P : OpenPartialHomeomorph X X} {M : ℝ}

/-- The inverse map need only be controlled on its target. The source
domain can be any open subset that maps into the data domain. -/
theorem map_le (hU : (U : Set X) ⊆ P.source) (hV : MapsTo P U V)
    (hs : ContDiffOn ℝ ∞ P.symm P.target)
    (hd : ∀ y ∈ P.target, |(fderiv ℝ P.symm y).det| ≤ M) :
    (domainMeasure U).map P ≤ ENNReal.ofReal M • domainMeasure V := by
  have hp : AEMeasurable P (domainMeasure U) :=
    (P.continuousOn.mono hU).aemeasurable U.isOpen.measurableSet
  apply Measure.le_iff.mpr
  intro S hS
  let T := S ∩ (V : Set X) ∩ P.target
  have ht : MeasurableSet T := (hS.inter V.isOpen.measurableSet).inter P.open_target.measurableSet
  have hm : P ⁻¹' S ∩ (U : Set X) ⊆ P.symm '' T :=
    fun y hy => ⟨P y,⟨⟨hy.1,hV hy.2⟩,P.map_source (hU hy.2)⟩,P.left_inv (hU hy.2)⟩
  rw [Measure.map_apply_of_aemeasurable hp hS,Measure.smul_apply]
  change volume.restrict (U : Set X) (P ⁻¹' S) ≤ _ * volume.restrict (V : Set X) S
  rw [Measure.restrict_apply₀ (hp.nullMeasurableSet_preimage hS),Measure.restrict_apply hS]
  apply (measure_mono hm).trans
  have hf (y : X) (hy : y ∈ T) : HasFDerivWithinAt P.symm (fderiv ℝ P.symm y) T y :=
    ((hs.contDiffAt (P.open_target.mem_nhds hy.2)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume ht hf
    (P.symm.injOn.mono inter_subset_right)]
  apply (setLIntegral_mono' ht (g := fun _ => ENNReal.ofReal M)
    (fun y hy => ENNReal.ofReal_le_ofReal (hd y hy.2))).trans
  rw [setLIntegral_const]
  exact mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (by positivity)

def volumeCost (p : ℝ≥0∞) (M : ℝ) :=
  ((ENNReal.ofReal M) ^ (1 / p).toReal).toReal

omit [Fact (1 ≤ p)] in
theorem lpPull {w : X → ℝ} {N : ℝ} (hU : (U : Set X) ⊆ P.source) (hV : MapsTo P U V)
    (hs : ContDiffOn ℝ ∞ P.symm P.target)
    (hd : ∀ y ∈ P.target, |(fderiv ℝ P.symm y).det| ≤ M)
    (hw : LpBound V p N w) : LpBound U p (volumeCost p M * N) (w ∘ P) := by
  have hp : AEMeasurable P (domainMeasure U) :=
    (P.continuousOn.mono hU).aemeasurable U.isOpen.measurableSet
  have hm := map_le hU hV hs hd
  have hg := (hw.1.smul_measure (ENNReal.ofReal_ne_top (r := M))).mono_measure hm
  refine ⟨hg.comp_of_map hp,?_⟩
  have hle := (eLpNorm_mono_measure w hm (p := p)).trans
    (eLpNorm_smul_measure_le _ _ _ _)
  rw [← toReal_eLpNorm,← eLpNorm_map_measure hg.aestronglyMeasurable hp]
  apply (ENNReal.toReal_mono _ hle).trans
  · rw [smul_eq_mul,ENNReal.toReal_mul,toReal_eLpNorm]
    exact mul_le_mul_of_nonneg_left hw.2 ENNReal.toReal_nonneg
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      ENNReal.ofReal_ne_top) hw.1.eLpNorm_ne_top

variable {g} {b : Bool} {η r L : ℝ} {A : Coeff}

theorem Chart.detInverse (h : Chart g t b k η r L M P A) (y : X) (hy : y ∈ P.target) :
    |(fderiv ℝ P.symm y).det| ≤ M := by
  have hu : P.symm y ∈ K :=
    Metric.ball_subset_closedBall (show P.symm y ∈ (ball : Set X) by
      rw [← h.source]; exact P.map_target hy)
  obtain ⟨l,hl⟩ := derivativeEquiv (h.unit _ hu)
  have hf : HasFDerivAt P (l : X →L[ℝ] X) (P.symm y) := by
    rw [hl]
    exact (h.smooth.differentiable (by simp) _).hasFDerivAt
  rw [(P.hasFDerivAt_symm hy hf).fderiv]
  have he := h.control.recip _ hu
  rw [jacobian_det,← hl,← abs_inv] at he
  change |LinearMap.det (l.toLinearEquiv.symm : X →ₗ[ℝ] X)| ≤ _
  rw [LinearEquiv.det_coe_symm]
  exact he

theorem Chart.domain (h : Chart g t b k η r L M P A) :
    (patch b 1 : Set X) = P.source ∩ P ⁻¹' (ball : Set X) := by
  ext y
  rw [patch_iff,Set.mem_inter_iff,Set.mem_preimage]
  constructor
  · rintro ⟨hy,hs⟩
    have hu : y ∈ P.source := by rw [h.source]; exact hy
    exact ⟨hu,(h.side y hu).mpr hs⟩
  · rintro ⟨hy,hs⟩
    exact ⟨by rw [h.source] at hy; exact hy,(h.side y hy).mp hs⟩

omit [Fact (1 ≤ p)] in
theorem Chart.pull (h : Chart g t b k η r L M P A) {w : X → ℝ} {N : ℝ}
    (hw : LpBound ball p N w) : LpBound (patch b 1) p (volumeCost p M * N) (w ∘ P) :=
  lpPull (P := P) (by rw [h.domain]; exact inter_subset_left)
    (by rw [h.domain]; exact fun y hy => hy.2) h.inverse h.detInverse hw

omit [Fact (1 ≤ p)] in
theorem Chart.push (h : Chart g t b k η r L M P A)
    (hU : (U : Set X) ⊆ P '' (patch b (1/2) : Set X)) {w : X → ℝ} {N : ℝ}
    (hw : LpBound (patch b (1/2)) p N w) :
    LpBound U p (volumeCost p M * N) (w ∘ P.symm) := by
  have hs : (patch b (1/2) : Set X) ⊆ P.source :=
    (show (patch b (1/2) : Set X) ⊆ patch b 1 from patchMono b (by norm_num)).trans
      (by rw [h.domain]; exact inter_subset_left)
  apply lpPull (P := P.symm) _ _ h.smooth.contDiffOn _ hw
  · rintro y hy
    obtain ⟨z,hz,rfl⟩ := hU hy
    exact P.map_source (hs hz)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := hU hy
    rw [P.left_inv (hs hz)]
    exact hz
  · intro y hy
    change y ∈ P.source at hy
    rw [h.source] at hy
    simpa only [jacobian_det] using! h.control.det y (Metric.ball_subset_closedBall hy)

theorem Chart.inverseJac (h : Chart g t b k η r L M P A) (z : X) (hz : z ∈ P.target) :
    jacobian P.symm z = (jacobian P (P.symm z))⁻¹ := by
  have hu : P.symm z ∈ K := Metric.ball_subset_closedBall
    (show P.symm z ∈ (ball : Set X) by rw [← h.source]; exact P.map_target hz)
  obtain ⟨l,hl⟩ := derivativeEquiv (h.unit _ hu)
  have hf : HasFDerivAt P (l : X →L[ℝ] X) (P.symm z) := by
    rw [hl]
    exact (h.smooth.differentiable (by simp) _).hasFDerivAt
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (h.unit _ hu)
  apply jacobian_eq
  intro v
  rw [(P.hasFDerivAt_symm hz hf).fderiv]
  apply Matrix.mulVec_injective_iff_isUnit.mpr (h.unit _ hu)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hd,Matrix.one_mulVec,
    ← jacobian_apply, ← hl]
  exact congrArg WithLp.ofLp (l.apply_symm_apply v)

theorem Chart.patchSub (h : Chart g t b k η r L M P A) :
    (patch b (1/2) : Set X) ⊆ P.source :=
  (show (patch b (1/2) : Set X) ⊆ patch b 1 from patchMono b (by norm_num)).trans
    (by rw [h.domain]; exact inter_subset_left)

theorem patchInK (b : Bool) {s : ℝ} (hs : s ≤ 1) : (patch b s : Set X) ⊆ K :=
  fun y hy => Metric.ball_subset_closedBall (Metric.ball_subset_ball hs ((patch_iff b s y).mp hy).1)

theorem jetMul {s : Set X} {c w : X → ℝ} {N : ℝ} {m : ℕ}
    (hm : 0 ≤ M) (hu : UniqueDiffOn ℝ s) (hs : (U : Set X) ⊆ s)
    (hc : JetControl s k M c) (hl : m ≤ k) (hw : WeakBounds U p m N w) :
    WeakBounds U p m (2^m * M * N) (c*w) := by
  obtain ⟨a,rfl,hj⟩ := hc.entry hu hs
  exact productBounds hm (a := a) (k := m) (fun y hy n hn => hj y hy n (hn.trans hl)) hw

def contraction (J : Coeff) (d : VectorField) (i : D) : X → ℝ :=
  ∑ j, (fun y => J y j i) * d j

def contractCost (m : ℕ) (M : ℝ) := (Fintype.card D : ℝ) * (2^m * M)

theorem contractBound {s : Set X} {J : Coeff} {d : VectorField} {N : ℝ} {m : ℕ}
    (hm : 0 ≤ M) (hu : UniqueDiffOn ℝ s) (hs : (U : Set X) ⊆ s)
    (hj : ∀ i j, JetControl s k M (fun y => J y i j)) (hl : m ≤ k)
    (hw : ∀ j, WeakBounds U p m N (d j)) (i : D) :
    WeakBounds U p m (contractCost m M * N) (contraction J d i) := by
  simpa only [contraction,contractCost,Finset.sum_const, Finset.card_univ,nsmul_eq_mul,
    mul_assoc] using WeakBounds.sum (fun j => jetMul hm hu hs (hj j i) hl (hw j))

def Chain (U V : Domain 4) (p : ℝ≥0∞) (ψ : X → X) : Prop :=
  ∀ (w : X → ℝ) (d : VectorField), (∀ j, Derivative U p j w (d j)) →
    ∀ i, gradD V i (w ∘ ψ) =
      regularDistribution V (contraction (jacobian ψ) (fun j => d j ∘ ψ) i)

def inverseCost (p : ℝ≥0∞) (M : ℝ) : ℕ → ℝ
  | 0 => volumeCost p M
  | n+1 => volumeCost p M + inverseCost p M n * contractCost n M

theorem inverseCost_nonneg (p : ℝ≥0∞) (hm : 0 ≤ M) (n : ℕ) :
    0 ≤ inverseCost p M n := by
  induction n with
  | zero => exact ENNReal.toReal_nonneg
  | succ n ih => rw [inverseCost]; unfold volumeCost contractCost; positivity

theorem Chart.pushHigher (h : Chart g t b k η r L M P A)
    (hu : (U : Set X) ⊆ P '' (patch b (1/2) : Set X))
    (hc : Chain (patch b (1/2)) U p P.symm)
    {m : ℕ} (hl : m ≤ k+1) {w : X → ℝ} {N : ℝ}
    (hw : WeakBounds (patch b (1/2)) p m N w) :
    WeakBounds U p m (inverseCost p M m * N) (w ∘ P.symm) := by
  have hm := zero_le_one.trans h.bound
  induction m generalizing w N with
  | zero => exact (h.push hu ⟨hw.1,hw.2.1⟩).weakZero
  | succ m ih =>
    have hn := lpNorm_nonneg.trans hw.2.1
    have h0 := h.push hu (w := w) (p := p) (N := N) ⟨hw.1,hw.2.1⟩
    have hi := inverseCost_nonneg p hm m
    have hz : 0 ≤ contractCost m M := by unfold contractCost; positivity
    rw [inverseCost,add_mul]
    apply recover ⟨h0.1,h0.2.trans (le_add_of_nonneg_right (by positivity))⟩
    intro i
    choose d hd hb using firstRep hw
    let J := fun y => (jacobian P y)⁻¹
    have hJ : ∀ i j, JetControl K (k+1) M (fun y => J y i j) := h.control.inv
    have hb' := contractBound hm (patchUnique false) (patchInK b (by norm_num : (1:ℝ)/2 ≤ 1))
      hJ (by omega : m ≤ k+1) hb i
    have hw' := ih (by omega) hb'
    let a := contraction (jacobian P.symm) (fun j => d j ∘ P.symm) i
    have he : EqOn a (contraction J d i ∘ P.symm) (U : Set X) := by
      intro z hz
      have ht : z ∈ P.target := by
        obtain ⟨v,hv,rfl⟩ := hu hz
        exact P.map_source (h.patchSub hv)
      simp only [a,contraction,Finset.sum_apply,Pi.mul_apply,Function.comp_apply,h.inverseJac z ht,J]
    rw [hc w d hd i,mul_assoc (inverseCost p M m)]
    exact ⟨a,(Reflection.weakCongr hw' he).mono
      (le_add_of_nonneg_left (mul_nonneg ENNReal.toReal_nonneg hn)),rfl⟩

def forwardCost (p : ℝ≥0∞) (M : ℝ) (k : ℕ) := pullCost (M + volumeCost p M) k

theorem Chart.pullHigher (h : Chart g t b k η r L M P A)
    (hc : Chain ball (patch b 1) p P) {w : X → ℝ} {N : ℝ}
    (hw : WeakBounds ball p k N w) :
    WeakBounds (patch b 1) p k (forwardCost p M k * N) (w ∘ P) := by
  have hm := zero_le_one.trans h.bound
  have hv : 0 ≤ volumeCost p M := ENNReal.toReal_nonneg
  choose J he hj using fun i j =>
    (h.control.jac j i).entry (patchUnique false) (patchInK b le_rfl)
  apply Localization.pullHigher (add_nonneg hm hv) P J _ _ _ hw
  · intro w n hw
    exact Flux.weaken (h.pull hw) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hm)
      (lpNorm_nonneg.trans hw.2))
  · intro w d hd i
    simp_rw [he]
    exact hc w d hd i
  · exact fun i j y hy n hn => (hj i j y hy n (by omega)).trans (le_add_of_nonneg_right hv)

def onePull (φ : X → X) (u : VectorField) : VectorField :=
  contraction (jacobian φ) (fun j => u j ∘ φ)

def twoPull (φ : X → X) (F : Tensor) : Tensor :=
  fun i j => contraction (jacobian φ) (fun l => onePull φ (F l) j) i

theorem contraction_value (J : Coeff) (d : VectorField) (i : D) (y : X) :
    contraction J d i y = ((J y)ᵀ *ᵥ fun l => d l y) i := by
  simp [contraction,Finset.sum_apply,Matrix.mulVec,dotProduct]

theorem Chart.unpull (h : Chart g t b k η r L M P A)
    (hu : (U : Set X) ⊆ P '' (patch b (1/2) : Set X))
    (hc : Chain (patch b (1/2)) U p P.symm)
    {N : ℝ} {u : VectorField}
    (hw : ∀ i, WeakBounds (patch b (1/2)) p (k+1) N (onePull P u i)) (i : D) :
    WeakBounds U p (k+1) (inverseCost p M (k+1) * (contractCost (k+1) M * N)) (u i) := by
  let J : Coeff := fun y => (jacobian P y)⁻¹
  have hJ : ∀ i j, JetControl K (k+1) M (fun y => J y i j) := h.control.inv
  have hb := contractBound (zero_le_one.trans h.bound) (patchUnique false)
    (patchInK b (by norm_num : (1:ℝ)/2 ≤ 1)) hJ le_rfl hw i
  apply Reflection.weakCongr (h.pushHigher hu hc le_rfl hb)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hu hx
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp
    (h.unit _ (patchInK b (by norm_num : (1:ℝ)/2 ≤ 1) hy))
  simp only [Function.comp_apply,P.left_inv (h.patchSub hy),onePull,contraction_value,J,
    Matrix.mulVec_mulVec,← Matrix.transpose_mul,Matrix.mul_nonsing_inv _ hd,
    Matrix.transpose_one,Matrix.one_mulVec]

def inputCost (k : ℕ) (p : ℝ≥0∞) (M : ℝ) :=
  contractCost 0 M * volumeCost p M +
  contractCost k M * (contractCost k M * forwardCost p M k) +
  2^k * M * forwardCost p M k

theorem Chart.inputs (h : Chart g t b k η r L M P A) (hc : Chain ball (patch b 1) p P)
    (a : Field p) (f : Data k p) :
    let N := inputCost k p M * (‖a‖ + ‖f‖)
    (∀ i, LpBound (patch b 1) p N (onePull P (fun l => a l) i)) ∧
    (∀ i j, WeakBounds (patch b 1) p k N
      (twoPull P (fun l m => P102.U4.sobolevUnderlying (f.1 l m)) i j)) ∧
    WeakBounds (patch b 1) p k N (weight g t P r * (P102.U4.sobolevUnderlying f.2 ∘ P)) := by
  have hm := zero_le_one.trans h.bound
  have hv : 0 ≤ volumeCost p M := ENNReal.toReal_nonneg
  have hf : 0 ≤ forwardCost p M k := pullCost_nonneg (add_nonneg hm hv) k
  have hc' (n : ℕ) : 0 ≤ contractCost n M := by unfold contractCost; positivity
  have h0 := hc' 0
  have hk := hc' k
  let S := ‖a‖ + ‖f‖
  have hs : 0 ≤ S := by unfold S; positivity
  have h1 (i : D) : LpBound ball p S (a i) := by
    refine ⟨Lp.memLp _,?_⟩
    rw [← toReal_eLpNorm,← Lp.norm_def]
    exact (norm_le_pi_norm a i).trans (le_add_of_nonneg_right (norm_nonneg _))
  have h2 (i j : D) : ‖f.1 i j‖ ≤ S :=
    (norm_le_pi_norm (f.1 i) j).trans ((norm_le_pi_norm f.1 i).trans
      ((show ‖f.1‖ ≤ ‖f‖ by rw [Prod.norm_def]; exact le_max_left _ _).trans
        (le_add_of_nonneg_left (norm_nonneg _))))
  have h3 : ‖f.2‖ ≤ S := (show ‖f.2‖ ≤ ‖f‖ by rw [Prod.norm_def]; exact le_max_right _ _).trans
    (le_add_of_nonneg_left (norm_nonneg _))
  have h4 := fun i j => h.pullHigher hc ((Flat.fromSobolev (f.1 i j)).mono (h2 i j))
  have h5 := h.pullHigher hc ((Flat.fromSobolev f.2).mono h3)
  have h6 := fun l => contractBound hm (patchUnique false) (patchInK b le_rfl)
    h.control.jac (Nat.le_succ k) (h4 l)
  dsimp only [inputCost]
  rw [add_mul,add_mul]
  change (∀ i, LpBound _ _ (_ * S + _ * S + _ * S) _) ∧ _
  refine ⟨?_,?_,?_⟩
  · intro i
    have H := contractBound hm (patchUnique false) (patchInK b le_rfl)
      h.control.jac (Nat.zero_le _) (fun l => (h.pull (h1 l)).weakZero) i
    refine ⟨H.1,H.2.1.trans ?_⟩
    rw [← mul_assoc]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  · intro i j
    apply (contractBound hm (patchUnique false) (patchInK b le_rfl)
      h.control.jac (Nat.le_succ k) (fun l => h6 l j) i).mono
    unfold S
    simp only [mul_assoc]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
  · apply (jetMul hm (patchUnique b) (subClosed b) h.control.rhs le_rfl h5).mono
    unfold S
    simp only [mul_assoc]
    exact le_add_of_nonneg_left (by positivity)

theorem pushTest (P : OpenPartialHomeomorph X X) (hs : ContDiffOn ℝ ∞ P.symm P.target)
    (φ : X → ℝ) (hφ : ContDiffOn ℝ ∞ φ P.source) (hk : HasCompactSupport φ)
    (ht : tsupport φ ⊆ P.source) :
    ∃ ψ : X → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ P '' tsupport φ ∧
      ∀ y ∈ P.source, ψ (P y) = φ y := by
  classical
  let ψ := P.target.indicator (φ ∘ P.symm)
  have hm : P '' tsupport φ ⊆ P.target := image_subset_iff.mpr (ht.trans P.source_preimage_target)
  have hc : IsCompact (P '' tsupport φ) := hk.isCompact.image_of_continuousOn
    (P.continuousOn.mono ht)
  have he : tsupport ψ ⊆ P '' tsupport φ := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    have ht' : x ∈ P.target := by
      by_contra h
      exact hx (indicator_of_notMem h _)
    refine ⟨P.symm x,subset_tsupport _ ?_,P.right_inv ht'⟩
    intro hz
    exact hx ((indicator_of_mem ht' _).trans hz)
  refine ⟨ψ,contDiff_iff_contDiffAt.mpr ?_,he,?_⟩
  · intro x
    by_cases hx : x ∈ P.target
    · have h := hφ.comp hs (fun _ hy => P.map_target hy)
      exact (h.contDiffAt (P.open_target.mem_nhds hx)).congr_of_eventuallyEq
        (Eventually.mono (P.open_target.mem_nhds hx : ∀ᶠ z in 𝓝 x, z ∈ P.target)
          (fun _ hz => indicator_of_mem hz _))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact Eventually.mono ((isClosed_tsupport ψ).isOpen_compl.mem_nhds
        (show x ∈ (tsupport ψ)ᶜ from fun h => hx (hm (he h))) :
        ∀ᶠ z in 𝓝 x, z ∉ tsupport ψ) (fun _ hz => image_eq_zero_of_notMem_tsupport hz)
  · intro y hy
    simp [ψ,P.map_source hy,P.left_inv hy]

def gradient (φ : X → ℝ) (y : X) : D → ℝ := fun i => partialAt φ i y

theorem gradient_chain {φ ψ : X → ℝ} {χ : X → X} {y : X}
    (he : φ =ᶠ[𝓝 y] ψ ∘ χ) (hp : DifferentiableAt ℝ ψ (χ y)) (hc : DifferentiableAt ℝ χ y) :
    gradient φ y = (jacobian χ y)ᵀ *ᵥ gradient ψ (χ y) := by
  ext i
  change fderiv ℝ φ y (coordinate 4 i) = _
  rw [he.fderiv_eq,fderiv_comp y hp hc,ContinuousLinearMap.comp_apply]
  have hsum (v : X) : fderiv ℝ ψ (χ y) v = v.ofLp ⬝ᵥ gradient ψ (χ y) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun D ℝ).sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [hsum,jacobian_apply,show (coordinate 4 i).ofLp = Pi.single i 1 by ext j; simp [coordinate,P102.U4.coordinateVector,Pi.single_apply,eq_comm],
    Matrix.mulVec_single_one]
  rfl

theorem Chart.change (h : Chart g t b k η r L M P A)
    (w : X → ℝ) (hw : ∀ x ∉ P.target, w x = 0) :
    (∫ x, w x ∂μ) =
      ∫ y, |(jacobian P y).det| * w (P y) ∂domainMeasure (patch b 1) := by
  have hs : (patch b 1 : Set X) ⊆ P.source := by rw [h.domain]; exact inter_subset_left
  have he : P '' (patch b 1 : Set X) = P.target ∩ (ball : Set X) := by
    rw [h.domain, P.image_source_inter_eq']
    ext x
    exact and_congr_right fun hx => by simp [P.right_inv hx]
  have ht : P '' (patch b 1 : Set X) ⊆ (ball : Set X) := by rw [he]; exact inter_subset_right
  have hd (y : X) (_ : y ∈ (patch b 1 : Set X)) :
      HasFDerivWithinAt P (fderiv ℝ P y) (patch b 1 : Set X) y :=
    (h.smooth.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
  apply (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := w) (μ := volume)
    ball.isOpen.measurableSet ht (fun x hx => hw x (fun hx' =>
      hx.2 (by rw [he]; exact ⟨hx',hx.1⟩)))).trans
  simpa only [jacobian_det,smul_eq_mul] using
    integral_image_eq_integral_abs_det_fderiv_smul volume (patch b 1).isOpen.measurableSet
      hd (P.injOn.mono hs) w

theorem flux_pair {G J : Matrix D D ℝ} (hJ : IsUnit J) (u v : D → ℝ) :
    (transformed G J *ᵥ Jᵀ *ᵥ u) ⬝ᵥ (Jᵀ *ᵥ v) =
      |J.det| * ((Real.sqrt G.det)⁻¹ * ((G *ᵥ u) ⬝ᵥ v)) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  rw [transformed,Matrix.smul_mulVec,smul_dotProduct,smul_eq_mul,
    Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_assoc J, Matrix.mul_assoc (J⁻¹ * G), ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hd,
    Matrix.transpose_one, Matrix.mul_one, ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hd,
    Matrix.one_mul,dotProduct_comm,mul_assoc]

theorem Chart.pair (h : Chart g t b k η r L M P A) (u : VectorField)
    {φ ψ : X → ℝ} (hp : ContDiff ℝ ∞ ψ) (he : ∀ y ∈ P.source, ψ (P y) = φ y)
    (y : X) (hy : y ∈ P.source) :
    (∑ i, flux A (onePull P u) i y * partialAt φ i y) =
      (r^2)⁻¹ * (|(jacobian P y).det| * (g.density t (P y) *
        ∑ i, ∑ j, g.inv t (P y) i j * u j (P y) * partialAt ψ i (P y))) := by
  have hz : y ∈ K := Metric.ball_subset_closedBall
    (show y ∈ (ball : Set X) by rwa [← h.source])
  have hd : gradient φ y = (jacobian P y)ᵀ *ᵥ gradient ψ (P y) := by
    apply gradient_chain _ (hp.differentiable (by simp) _) (h.smooth.differentiable (by simp) _)
    filter_upwards [P.open_source.mem_nhds hy] with z hz'
    exact (he z hz').symm
  have H := flux_pair (h.unit y hz) (G := g.inv t (P y))
    (fun j => u j (P y)) (gradient ψ (P y))
  rw [h.coeff y hz, Matrix.smul_mulVec,smul_dotProduct,smul_eq_mul,← hd] at H
  symm
  rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 h.radius.ne')]
  symm
  simp only [flux,onePull,contraction_value,Function.comp_apply,← Finset.sum_mul]
  exact H

theorem Chart.div (h : Chart g t b k η r L M P A) (hl : 0 ≤ L) (ha : Absolute g t a f) :
    Div (patch b 1) A (onePull P (fun i => a i))
      (weight g t P r * (P102.U4.sobolevUnderlying f.2 ∘ P)) := by
  intro φ
  have ht : tsupport φ ⊆ P.source := by rw [h.source]; exact φ.tsupport_subset
  obtain ⟨ψ,hψ,hk,he⟩ := pushTest P h.inverse φ φ.contDiff.contDiffOn φ.hasCompactSupport ht
  have hs : tsupport ψ ⊆ P.target := hk.trans (image_subset_iff.mpr
    (ht.trans P.source_preimage_target))
  have hw (i : D) : LpBound ball p ‖a i‖ (a i) :=
    ⟨Lp.memLp _,by rw [← toReal_eLpNorm, ← Lp.norm_def]⟩
  have hv (i : D) : MemLp (onePull P (fun j => a j) i) p (domainMeasure (patch b 1)) := by
    have hm (j : D) := h.pull (w := a j) (N := ‖a‖) (p := p)
      (Flux.weaken (hw j) (norm_le_pi_norm a j))
    exact (contractBound (zero_le_one.trans h.bound) (patchUnique false) (patchInK b le_rfl)
      h.control.jac (Nat.zero_le _) (fun j => (hm j).weakZero) i).1
  have hi (i : D) : Integrable (fun y =>
      flux A (onePull P (fun j => a j)) i y * partialAt φ i y) (domainMeasure (patch b 1)) :=
    patchIntegrable (h.regular.fluxMem hl le_rfl hv i)
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have H := ha.2 ψ hψ
  rw [h.change _ (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]),
    h.change _ (fun x hx => by simp [partialAt,fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)])] at H
  have HH := congrArg ((r^2)⁻¹ * ·) H
  simp only [← integral_const_mul] at HH
  have hy : ∀ᵐ y ∂domainMeasure (patch b 1), y ∈ P.source :=
    (ae_restrict_mem (patch b 1).isOpen.measurableSet).mono fun y hy =>
      (show (patch b 1 : Set X) ⊆ P.source by rw [h.domain]; exact inter_subset_left) hy
  refine Eq.trans ?_ (HH.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hy] with y hyy
    simp only [Pi.mul_apply,weight,Function.comp_apply,he y hyy,mul_assoc]
  · apply integral_congr_ae
    filter_upwards [hy] with y hyy
    exact (h.pair (fun i => a i) hψ he y hyy).symm

/-- The remaining distributional identities are local. The inverse
chain rule is only required on open subsets of the smaller image. -/
def Transfer (g : Metrics I) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ {t : I} {b : Bool} {η r L M : ℝ} {P : OpenPartialHomeomorph X X} {A : Coeff},
    Chart g t b k η r L M P A →
    Chain ball (patch b 1) p P ∧
    (∀ U : Domain 4, (U : Set X) ⊆ P '' (patch b (1/2) : Set X) →
      Chain (patch b (1/2)) U p P.symm) ∧
    ∀ (a : Field p) (f : Data k p), Absolute g t a f →
      Curl (patch b 1) (onePull P (fun i => a i))
        (twoPull P (fun i j => P102.U4.sobolevUnderlying (f.1 i j)))

def chartCost (p : ℝ≥0∞) (k : ℕ) (M C : ℝ) :=
  inverseCost p M (k+1) * (contractCost (k+1) M * (C * inputCost k p M))

theorem Chart.gain (h : Chart g t b k η r L M P A)
    (ht : Transfer g k p) (hl : 0 ≤ L) {C : ℝ} (hg : Gain k p η L (1/2) C)
    (hu : (U : Set X) ⊆ P '' (patch b (1/2) : Set X)) (ha : Absolute g t a f) (i : D) :
    WeakBounds U p (k+1) (chartCost p k M C * (‖a‖ + ‖f‖)) (a i) := by
  obtain ⟨hc,hc',he⟩ := ht h
  have cr := he a f ha
  have dv := h.div hl ha
  obtain ⟨hu',hf,hd⟩ := h.inputs hc a f
  have hw := hg h.regular hu' hf hd cr dv
  have hw' := h.unpull hu (hc' U hu) hw i
  simpa only [chartCost,mul_assoc] using hw'

theorem localGainOfTransfer [CompactSpace I] (hp : 1 < p) (ht : p < ⊤)
    (htr : Transfer g k p) : LocalGain g k p := by
  classical
  obtain ⟨ε,hε,hh⟩ := patchGain k hp ht
  intro z
  obtain ⟨b,r,L,M,δ,hl,hδ,hp'⟩ := charts g z.1 z.2 z.2.property k hε
  obtain ⟨B,_,hg⟩ := hh L hl
  obtain ⟨V,hv,ho,hz⟩ := mem_nhds_iff.mp hp'
  let S : Domain 4 := ⟨Metric.ball z.2.val δ ∩ (ball : Set X),Metric.isOpen_ball.inter ball.isOpen⟩
  let U := fun t : I => if t ∈ V then S else (⊥ : Domain 4)
  refine ⟨V ×ˢ Metric.ball z.2.val δ,U,|chartCost p k M B|,ho.prod Metric.isOpen_ball,
    ⟨hz,Metric.mem_ball_self hδ⟩,abs_nonneg _,?_,?_⟩
  · intro t x hx hx'
    rw [show U t = S by simp [U,hx.1]]
    exact ⟨hx.2,hx'⟩
  intro t a f ha i
  by_cases ht : t ∈ V
  · obtain ⟨P,A,h,hs⟩ := hv ht
    rw [show U t = S by simp [U,ht]]
    exact (h.gain htr hl hg (U := S) hs ha i).mono
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  · rw [show U t = ⊥ by simp [U,ht]]
    exact Reflection.weakCongr (weakZero (by positivity)) (fun x hx => False.elim hx)

theorem gaffneyOfTransfer [CompactSpace I] (hp : 1 < p) (ht : p < ⊤)
    (htr : Transfer g k p) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : I) (a : Field p) (f : Data k p), Absolute g t a f →
      ∃ u : Form (k+1) p, underlying u = a ∧ (∑ i, ‖u i‖) ≤ B * (‖a‖ + ‖f‖) :=
  assemble (localGainOfTransfer hp ht htr)

/-- Spatial change of variables, from V into U. -/
structure Change (U V : Domain 4) (P : OpenPartialHomeomorph X X) : Prop where
  sub : (V : Set X) ⊆ P.source
  maps : MapsTo P V U
  smooth : ContDiffOn ℝ ∞ P P.source
  inverse : ContDiffOn ℝ ∞ P.symm P.target
  unit : ∀ y ∈ P.source, IsUnit (jacobian P y)

namespace Change

def pair (w : X → ℝ) (φ : Test ℝ U) := ∫ x, w x * φ x ∂domainMeasure U

theorem pairInt {w : X → ℝ} (hw : LocallyIntegrableOn w U volume) (φ : Test ℝ U) :
    Integrable (fun x => w x * φ x) volume := by
  simp_rw [mul_comm (w _)]
  exact φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hw

theorem pairFull (w : X → ℝ) (φ : Test ℝ U) :
    pair w φ = ∫ x, w x * φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)))

theorem pairIBP {w : X → ℝ} (hw : ContDiffOn ℝ ∞ w (U : Set X)) (i : D) (φ : Test ℝ U) :
    pair w (testD i φ) = -pair (partialAt w i) φ := by
  have hc : LocallyIntegrableOn w U volume := hw.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have hd : ContinuousOn (partialAt w i) (U : Set X) :=
    (hw.continuousOn_fderiv_of_isOpen U.isOpen (by simp)).clm_apply continuousOn_const
  have hi := pairInt hc (testD i φ)
  rw [testD_eq] at hi
  rw [pairFull,pairFull,testD_eq]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := coordinate 4 i) (pairInt (hd.locallyIntegrableOn U.isOpen.measurableSet) φ)
    hi (pairInt hc φ)
    (fun y hy => (hw.contDiffAt (U.isOpen.mem_nhds (φ.tsupport_subset hy))).differentiableAt
      (by simp)) (fun y _ => φ.contDiff.differentiable (by simp) y)

theorem jacSmooth (h : Change U V P) (j i : D) :
    ContDiffOn ℝ ∞ (fun y => jacobian P y j i) P.source := by
  let v : X := WithLp.toLp 2 (Pi.single i 1)
  have he : (fun y => jacobian P y j i) =
      fun y => (fderiv ℝ P y v) j := by
    funext y
    rw [jacobian_apply]
    simp [v]
  rw [he]
  exact (contDiff_piLp_apply 2 (i := j)).comp_contDiffOn
    ((h.smooth.fderiv_of_isOpen P.open_source (by simp)).clm_apply contDiffOn_const)

theorem detSmooth (h : Change U V P) :
    ContDiffOn ℝ ∞ (fun y => |(jacobian P y).det|⁻¹) P.source := by
  have hd : ContDiffOn ℝ ∞ (fun y => (jacobian P y).det) P.source := by
    simp_rw [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun i _ => h.jacSmooth (σ i) i)
  have hn (y : X) (hy : y ∈ P.source) :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (h.unit y hy)).ne_zero
  apply ContDiffOn.inv _ (fun y hy => (abs_pos.mpr (hn y hy)).ne')
  simpa only [Real.sqrt_sq_eq_abs] using
    (hd.pow 2).sqrt (fun y hy => pow_ne_zero 2 (hn y hy))

theorem existsTest (h : Change U V P) (φ : Test ℝ V) :
    ∃ ψ : Test ℝ U, tsupport ψ ⊆ P '' (V : Set X) ∧
      ∀ y ∈ P.source, ψ (P y) = |(jacobian P y).det|⁻¹ * φ y := by
  let d := fun y => |(jacobian P y).det|⁻¹
  have ht : tsupport (d * (φ : X → ℝ)) ⊆ (V : Set X) :=
    tsupport_mul_subset_right.trans φ.tsupport_subset
  obtain ⟨ψ,hψ,hk,he⟩ := pushTest P h.inverse (d * (φ : X → ℝ))
    (h.detSmooth.mul φ.contDiff.contDiffOn) (φ.hasCompactSupport.mul_left) (ht.trans h.sub)
  have hs := hk.trans (image_mono ht)
  have hc := (φ.hasCompactSupport.mul_left (f := d)).isCompact.image_of_continuousOn
    (P.continuousOn.mono (ht.trans h.sub))
  exact ⟨⟨ψ,hψ,hc.of_isClosed_subset (isClosed_tsupport _) hk,hs.trans h.maps.image_subset⟩,hs,he⟩

def push (h : Change U V P) (φ : Test ℝ V) : Test ℝ U := (h.existsTest φ).choose

theorem pairPush (h : Change U V P) (w : X → ℝ) (φ : Test ℝ V) :
    pair w (h.push φ) = pair (w ∘ P) φ := by
  obtain ⟨hs,he⟩ := (h.existsTest φ).choose_spec
  have hd (y : X) (hy : y ∈ (V : Set X)) :
      HasFDerivWithinAt P (fderiv ℝ P y) (V : Set X) y :=
    ((h.smooth.contDiffAt (P.open_source.mem_nhds (h.sub hy))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  unfold pair push
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero U.isOpen.measurableSet h.maps.image_subset
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx.2)]),
    integral_image_eq_integral_abs_det_fderiv_smul volume V.isOpen.measurableSet hd
      (P.injOn.mono h.sub)]
  apply setIntegral_congr_fun V.isOpen.measurableSet
  intro y hy
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp (h.unit y (h.sub hy))).ne_zero
  dsimp only
  rw [he y (h.sub hy),← jacobian_det,smul_eq_mul,Function.comp_apply]
  field_simp

def jtest (h : Change U V P) (i j : D) (φ : Test ℝ V) : Test ℝ V :=
  P102.U4.testMultiplier (⟨_,(h.jacSmooth j i).mono h.sub⟩ : SmoothCoefficient ℝ V) φ

theorem jtest_apply (h : Change U V P) (i j : D) (φ : Test ℝ V) (y : X) :
    h.jtest i j φ y = jacobian P y j i * φ y := by
  rw [jtest,P102.U4.testMultiplier_apply]

theorem pairContract (h : Change U V P) {d : VectorField}
    (hd : ∀ j, LocallyIntegrableOn (d j) V volume) (i : D) (φ : Test ℝ V) :
    pair (contraction (jacobian P) d i) φ = ∑ j, pair (d j) (h.jtest i j φ) := by
  simp only [pair]
  rw [← integral_finsetSum _ (fun j _ => (pairInt (hd j) (h.jtest i j φ)).restrict)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [contraction,Finset.sum_apply,Pi.mul_apply,jtest_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem pairSumTests {w : X → ℝ} (hw : LocallyIntegrableOn w U volume)
    (φ : D → Test ℝ U) :
    (∫ x, w x * (∑ j, φ j x) ∂domainMeasure U) = ∑ j, pair w (φ j) := by
  simp only [pair,Finset.mul_sum]
  exact integral_finsetSum _ (fun j _ => (pairInt hw (φ j)).restrict)

theorem smoothChange (h : Change U V P) (i : D) (φ : Test ℝ V) (q : Test ℝ U) :
    pair q (h.push (testD i φ)) =
    ∑ j, pair q (testD j (h.push (h.jtest i j φ))) := by
  have hq : ContDiffOn ℝ ∞ (q ∘ P) (V : Set X) :=
    q.contDiff.comp_contDiffOn (h.smooth.mono h.sub)
  have hj (j : D) : ContinuousOn ((partialAt q j) ∘ P) (V : Set X) :=
    ((q.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp_continuousOn
      (h.smooth.continuousOn.mono h.sub)
  have he : pair (partialAt (q ∘ P) i) φ =
      pair (onePull P (fun j => partialAt q j) i) φ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
    have hc := gradient_chain (φ := q ∘ P) (ψ := q) (χ := P) (y := y)
      EventuallyEq.rfl (q.contDiff.differentiable (by simp) _)
      ((h.smooth.contDiffAt (P.open_source.mem_nhds (h.sub hy))).differentiableAt (by simp))
    exact congrArg (· * φ y) ((congrFun hc i).trans
      (contraction_value (jacobian P) (fun j => partialAt q j ∘ P) i y).symm)
  rw [h.pairPush,pairIBP hq,he,onePull,h.pairContract
    (fun j => (hj j).locallyIntegrableOn V.isOpen.measurableSet)]
  simp_rw [pairIBP q.contDiff.contDiffOn,h.pairPush,Finset.sum_neg_distrib]

theorem testChange (h : Change U V P) (i : D) (φ : Test ℝ V) :
    (h.push (testD i φ) : X → ℝ) =ᵐ[domainMeasure U]
      (fun x => ∑ j, testD j (h.push (h.jtest i j φ)) x) := by
  let a := h.push (testD i φ)
  let b := fun j => testD j (h.push (h.jtest i j φ))
  have ha : LocallyIntegrableOn (a : X → ℝ) U volume :=
    a.continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have hb : LocallyIntegrableOn (fun x => ∑ j, b j x) U volume :=
    (continuous_finsetSum _ (fun j _ => (b j).continuous)).continuousOn.locallyIntegrableOn
      U.isOpen.measurableSet
  apply (P102.U4.regular_injectivity 4 ℝ U _ _ ha hb).mp
  ext q
  rw [P102.U4.regular_pairing _ _ _ _ ha,P102.U4.regular_pairing _ _ _ _ hb]
  simp_rw [mul_comm _ (q _)]
  exact (h.smoothChange i φ q).trans (pairSumTests
    (q.continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet) b).symm

theorem weakChange (h : Change U V P) {w : X → ℝ} (hw : LocallyIntegrableOn w U volume)
    (i : D) (φ : Test ℝ V) :
    pair (w ∘ P) (testD i φ) = ∑ j, pair w (testD j (h.push (h.jtest i j φ))) := by
  rw [← h.pairPush, ← pairSumTests hw (fun j => testD j (h.push (h.jtest i j φ)))]
  exact integral_congr_ae (Filter.EventuallyEq.rfl.mul (h.testChange i φ))

theorem loc {w : X → ℝ} (hw : MemLp w p (domainMeasure U)) :
    LocallyIntegrableOn w U volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hw.locallyIntegrable Fact.out)

theorem contractMem (h : Change U V P) (hm : 0 ≤ M)
    (hb : ∀ i j y, y ∈ (V : Set X) → ‖jacobian P y i j‖ ≤ M)
    {d : VectorField} (hd : ∀ j, MemLp (d j) p (domainMeasure V)) (i : D) :
    MemLp (contraction (jacobian P) d i) p (domainMeasure V) := by
  exact memLp_finsetSum' _ (fun j _ => (Flux.boundedMul
    ((h.jacSmooth j i).continuousOn.mono h.sub) hm (hb j i) (hd j)).1)

theorem chain (h : Change U V P) (hm : 0 ≤ M)
    (hb : ∀ i j y, y ∈ (V : Set X) → ‖jacobian P y i j‖ ≤ M)
    (hp : ∀ w : X → ℝ, MemLp w p (domainMeasure U) → MemLp (w ∘ P) p (domainMeasure V)) :
    Chain U V p P := by
  intro w d hd i
  ext φ
  have hw := loc (hp w (hd 0).src)
  have he (j : D) := hp (d j) (hd j).tgt
  have hr : distributionDerivative {i} (regularDistribution V (w ∘ P)) φ =
      -regularDistribution V (w ∘ P) (testD i φ) := by
    simp [distributionDerivative,P102.U4.distributionPartial,testD]
  change distributionDerivative {i} (regularDistribution V (w ∘ P)) φ = _
  rw [hr,P102.U4.regular_pairing _ _ _ _ hw,P102.U4.regular_pairing _ _ _ _
    (loc (h.contractMem hm hb (d := fun j => d j ∘ P) he i))]
  change -pair (w ∘ P) (testD i φ) = pair _ φ
  rw [h.weakChange (loc (hd 0).src),h.pairContract (fun j => loc (he j)),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← h.pairPush]
  unfold pair
  rw [testD_eq]
  exact ((hd j).test _).symm

theorem mixed (h : Change U V P) (l i j : D) (y : X) (hy : y ∈ P.source) :
    partialAt (fun z => jacobian P z l i) j y =
    partialAt (fun z => jacobian P z l j) i y := by
  have hc := h.smooth.contDiffAt (P.open_source.mem_nhds hy)
  have hd := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he (a b : D) : partialAt (fun z => jacobian P z l a) b y =
      fderiv ℝ (fderiv ℝ P) y (coordinate 4 b) (coordinate 4 a) l := by
    let L : (X →L[ℝ] X) →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : D => ℝ) l).comp
      (ContinuousLinearMap.apply ℝ X (coordinate 4 a))
    have eq : (fun z => jacobian P z l a) = L ∘ fderiv ℝ P := by
      funext z
      change _ = fderiv ℝ P z (coordinate 4 a) l
      rw [jacobian_apply,show (coordinate 4 a).ofLp = Pi.single a 1 by
        ext j; simp [coordinate,P102.U4.coordinateVector,Pi.single_apply,eq_comm],
        Matrix.mulVec_single_one]
      rfl
    rw [eq]
    change fderiv ℝ (L ∘ fderiv ℝ P) y _ = _
    rw [fderiv_comp y (L.differentiableAt) hd,L.fderiv]
    rfl
  rw [he,he,hc.isSymmSndFDerivAt (by simp) (coordinate 4 j) (coordinate 4 i)]

theorem product (h : Change U V P) (l i j : D) (φ : Test ℝ V) (y : X) (hy : y ∈ P.source) :
    partialAt (h.jtest i l φ) j y =
    jacobian P y l i * partialAt φ j y + φ y * partialAt (fun z => jacobian P z l i) j y := by
  have hd := ((h.jacSmooth l i).contDiffAt (P.open_source.mem_nhds hy)).differentiableAt
    (by simp)
  rw [show (h.jtest i l φ : X → ℝ) = (fun z => jacobian P z l i) * (φ : X → ℝ) from
    funext (h.jtest_apply i l φ)]
  change fderiv ℝ _ y (coordinate 4 j) = _
  rw [fderiv_mul hd (φ.contDiff.differentiable (by simp) y)]
  rfl

theorem pairMixed (h : Change U V P) {w : X → ℝ} (hw : LocallyIntegrableOn w V volume)
    (i j l : D) (φ : Test ℝ V) :
    pair w (h.jtest i l (testD j φ)) - pair w (h.jtest j l (testD i φ)) =
    pair w (testD j (h.jtest i l φ)) - pair w (testD i (h.jtest j l φ)) := by
  unfold pair
  rw [← integral_sub (pairInt hw _).restrict (pairInt hw _).restrict,
    ← integral_sub (pairInt hw _).restrict (pairInt hw _).restrict]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
  simp only [jtest_apply,testD_eq,h.product _ _ _ _ y (h.sub hy)]
  rw [h.mixed l i j y (h.sub hy)]
  ring

theorem commute (h : Change U V P) (i j l m : D) (φ : Test ℝ V) :
    h.jtest j m (h.jtest i l φ) = h.jtest i l (h.jtest j m φ) := by
  ext y
  simp only [jtest_apply,mul_left_comm]

theorem curlPull (h : Change U V P) (hm : 0 ≤ M)
    (hb : ∀ i j y, y ∈ (V : Set X) → ‖jacobian P y i j‖ ≤ M)
    (hp : ∀ w : X → ℝ, MemLp w p (domainMeasure U) → MemLp (w ∘ P) p (domainMeasure V))
    {u : VectorField} {F : Tensor} (hu : ∀ i, MemLp (u i) p (domainMeasure U))
    (hf : ∀ i j, MemLp (F i j) p (domainMeasure U)) (cr : Curl U u F) :
    Curl V (onePull P u) (twoPull P F) := by
  intro i j φ
  have hx (l : D) := loc (hp _ (hu l))
  have hy (l m : D) := hp _ (hf l m)
  have hz (l : D) : LocallyIntegrableOn (onePull P (F l) j) V volume :=
    loc (h.contractMem hm hb (d := fun m => F l m ∘ P) (hy l) j)
  have hs (a b : D) :
      pair (onePull P u a) (testD b φ) =
      ∑ l, pair (u l ∘ P) (h.jtest a l (testD b φ)) :=
    h.pairContract (d := fun l => u l ∘ P) hx a _
  rw [← testD_eq j φ,← testD_eq i φ]
  change pair (twoPull P F i j) φ =
    pair (onePull P u i) (testD j φ) - pair (onePull P u j) (testD i φ)
  rw [hs,hs,← Finset.sum_sub_distrib]
  simp_rw [h.pairMixed (hx _) i j _ φ]
  rw [Finset.sum_sub_distrib,twoPull,h.pairContract (d := fun l => onePull P (F l) j) hz]
  have he (l : D) : pair (onePull P (F l) j) (h.jtest i l φ) =
      ∑ m, pair (F l m ∘ P) (h.jtest j m (h.jtest i l φ)) :=
    h.pairContract (d := fun m => F l m ∘ P) (fun m => loc (hy l m)) j _
  simp_rw [he,h.weakChange (loc (hu _))]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← h.pairPush,← h.commute i j l m φ]
  unfold pair
  simp only [testD_eq]
  exact cr l m _

end Change

theorem transfer (g : Metrics I) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Transfer g k p := by
  intro t b η r L M P A h
  have hm := zero_le_one.trans h.bound
  have hK : P.source ⊆ K := by rw [h.source]; exact Metric.ball_subset_closedBall
  have hf : Change ball (patch b 1) P :=
    ⟨by rw [h.domain]; exact inter_subset_left,by rw [h.domain]; exact fun y hy => hy.2,
      h.smooth.contDiffOn,h.inverse,fun y hy => h.unit y (hK hy)⟩
  have hb (i j : D) (y : X) (hy : y ∈ (patch b 1 : Set X)) : ‖jacobian P y i j‖ ≤ M := by
    simpa using (h.control.jac i j).2 0 (Nat.zero_le _) y (hK (hf.sub hy))
  have hp (w : X → ℝ) (hw : MemLp w p (domainMeasure ball)) :
      MemLp (w ∘ P) p (domainMeasure (patch b 1)) :=
    (h.pull (w := w) (p := p) (N := lpNorm w p μ) ⟨hw,le_rfl⟩).1
  refine ⟨hf.chain hm hb hp,?_,?_⟩
  · intro U hu
    have hs : (U : Set X) ⊆ P.target := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := hu hz
      exact P.map_source (h.patchSub hy)
    have hr : Change (patch b (1/2)) U P.symm := by
      refine ⟨hs,?_,h.inverse,h.smooth.contDiffOn,?_⟩
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := hu hz
        rw [P.left_inv (h.patchSub hy)]
        exact hy
      · intro z hz
        rw [h.inverseJac z hz]
        exact Matrix.isUnit_nonsing_inv_iff.mpr (h.unit _ (hK (P.map_target hz)))
    apply hr.chain hm
    · intro i j z hz
      rw [h.inverseJac z (hs hz)]
      simpa using (h.control.inv i j).2 0 (Nat.zero_le _) _ (hK (P.map_target (hs hz)))
    · intro w hw
      exact (h.push hu (w := w) (p := p) (N := lpNorm w p _) ⟨hw,le_rfl⟩).1
  · intro a f ha
    exact hf.curlPull hm hb hp (fun i => Lp.memLp (a i))
      (fun i j => Lp.memLp (P102.U4.sobolevUnderlying (f.1 i j))) (curl ha)

end Transport

theorem gaffney : Specs.IndexGeometry.GEO12.BoundaryHodge.Localization.gaffney := by
  intro I _ _ g k p _ hp ht
  exact gaffneyOfTransfer hp ht (transfer g k p)

end IndexGeometry.GEO12.BoundaryHodge.Localization
