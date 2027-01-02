import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.FDeriv.Pow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SymbolRules

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.SymbolRules
variable {M : Manifold} {K : Type} [RCLike K] {E F : SmoothBundle M K} {m : ℕ}

theorem centered (P : DifferentialOperator E F m) (x : M) (ξ : Cotangent M x) :
    polynomial P x x (fun i => ξ (chartBasis x x i)) = P.symbolMatrix x ξ := by
  rfl

theorem homogeneous : Specs.IndexGeometry.GEO12.SymbolRules.homogeneous := by
  intro M K inst E F m P x ξ r
  ext i j : 1
  simp only [DifferentialOperator.symbolMatrix, Matrix.smul_apply, smul_eq_mul,
    LinearMap.smul_apply, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp_rw [← mul_assoc Complex.I (r : ℂ), mul_comm Complex.I (r : ℂ),
    mul_assoc (r : ℂ), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact mul_left_comm _ _ _

theorem smooth : Specs.IndexGeometry.GEO12.SymbolRules.smooth := by
  intro M K inst E F m P a i j
  let _ : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := {
    contMDiff_mul := by
      exact ContMDiff.clm_apply (ContMDiff.clm_apply
        (contMDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)) contMDiff_fst) contMDiff_snd }
  unfold polynomial
  apply contMDiffOn_finsetSum
  intro w _
  apply ContMDiffOn.mul
  · apply ContMDiffOn.clm_apply (contMDiffOn_const (c := RCLike.map K ℂ))
    exact ContMDiffOn.comp (P.smooth a m le_rfl w i j) contMDiff_fst.contMDiffOn
      (fun _ hp => hp.1)
  · apply contMDiffOn_finsetProd
    intro l _
    apply ContMDiffOn.mul contMDiffOn_const
    apply ContMDiffOn.clm_apply (contMDiffOn_const (c := Complex.ofRealCLM))
    apply ContMDiffOn.clm_apply (contMDiffOn_const
      (c := (ContinuousLinearMap.proj (w l) : Model M →L[ℝ] ℝ)))
    exact contMDiff_snd.contMDiffOn

theorem change_self (E : SmoothBundle M K) (x : M) : change E x x x = 1 := by
  ext i j : 1
  simp only [change, LinearEquiv.apply_symm_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst i
    simp [RCLike.map_apply]
  · simp [h]

theorem independent_of_intrinsic (hi : Specs.IndexGeometry.GEO12.SymbolRules.intrinsic) :
    Specs.IndexGeometry.GEO12.SymbolRules.independent := by
  intro M hM K inst E F m P Q he
  funext x ξ
  have hx : x ∈ operatorPatch E F x :=
    ⟨⟨mem_extChartAt_source x, E.covers x⟩, F.covers x⟩
  simpa only [centered, change_self, Matrix.one_mul, Matrix.mul_one] using hi hM P Q he x x hx ξ

open Filter Topology

/-- A test section multiplied by a vanishing scalar to the mth power detects
only the top-order word coefficients at the test point. -/
theorem testJet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} {f u : V → K} (hf : ContDiffAt ℝ ∞ f x) (hu : ContDiffAt ℝ ∞ u x)
    (hz : f x = 0) {k m : ℕ} (hk : k ≤ m) (v : Fin k → V) :
    iteratedFDeriv ℝ k (fun y => f y ^ m * u y) x v =
      if k = m then (m.factorial : K) * u x * ∏ i, fderiv ℝ f x (v i) else 0 := by
  induction k generalizing m u with
  | zero =>
    cases m <;> simp [iteratedFDeriv_zero_apply, hz]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      let w := v (Fin.last k)
      let b : V → K := fun y =>
        (m + 1 : K) * (fderiv ℝ f y w) * u y + f y * fderiv ℝ u y w
      have hb : ContDiffAt ℝ ∞ b x :=
        ((contDiffAt_const.mul ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
          contDiffAt_const)).mul hu).add
          (hf.mul ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const))
      let L := ContinuousLinearMap.apply ℝ K w
      let p : V → K := fun y => f y ^ (m+1) * u y
      have hp : ContDiffAt ℝ ∞ p x := (hf.pow _).mul hu
      have he : L ∘ fderiv ℝ p =ᶠ[𝓝 x] fun y => f y ^ m * b y := by
        filter_upwards [(hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
          (hu.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y hy hy'
        have h := ((hy.differentiableAt_one.hasFDerivAt.pow (m+1)).mul
          hy'.differentiableAt_one.hasFDerivAt).fderiv
        change fderiv ℝ ((fun z => f z ^ (m+1)) * u) y w = _
        rw [h]
        simp [b, nsmul_eq_mul, pow_succ]
        ring
      rw [iteratedFDeriv_succ_apply_right]
      change L (iteratedFDeriv ℝ k (fderiv ℝ p) x (Fin.init v)) = _
      have hd := L.iteratedFDeriv_comp_left (hp.fderiv_right (m := ∞) (by simp))
        (i := k) (by simp)
      change (L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ p) x)) (Fin.init v) = _
      rw [← hd,
        (he.iteratedFDeriv ℝ k).eq_of_nhds, ih hb (by omega) (Fin.init v)]
      by_cases h : k = m
      · subst m
        simp [b, hz, Nat.factorial_succ, Fin.prod_univ_castSucc, Fin.init, w]
        ring
      · simp [h]

/-- Evaluation in any fixed chart, assuming the section has the prescribed
germ in that frame. No restrictions on its values away from the germ. -/
theorem testFormula (P : DifferentialOperator E F m) (a x : M)
    (hx : x ∈ operatorPatch E F a) (s : E.sections)
    (f : Model M → K) (u : Fin E.rank → Model M → K)
    (hf : ContDiffAt ℝ ∞ f (extChartAt M.model a x))
    (hu : ∀ j, ContDiffAt ℝ ∞ (u j) (extChartAt M.model a x))
    (hz : f (extChartAt M.model a x) = 0)
    (hs : ∀ j, let e := extChartAt M.model a
               (fun y => E.coord a (e.symm y) (s.val (e.symm y)) j) =ᶠ[𝓝 (e x)]
                 fun y => f y ^ m * u j y)
    (i : Fin F.rank) :
    let z := extChartAt M.model a x
    F.coord a x ((P.act s).val x) i =
      ∑ w : Fin m → Fin M.dim, ∑ j, P.coeff a x m w i j *
        ((m.factorial : K) * u j z * ∏ l, fderiv ℝ f z (Pi.single (w l) 1)) := by
  let e := extChartAt M.model a
  have hj (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin M.dim) (j : Fin E.rank) :
      jetEntry E a x s w j =
        if k = m then (m.factorial : K) * u j (e x) *
          ∏ l, fderiv ℝ f (e x) (Pi.single (w l) 1) else 0 := by
    have hc := ((hf.pow m).mul (hu j)).congr_of_eventuallyEq (hs j)
    unfold jetEntry
    dsimp only
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_extChartAt_target a)
      (hc.of_le (by simp)) (e.map_source hx.1.1), ((hs j).iteratedFDeriv ℝ k).eq_of_nhds]
    exact testJet hf (hu j) hz hk _
  rw [P.formula a x hx s i, Finset.sum_range_succ]
  have hlo : (∑ k ∈ Finset.range m, ∑ w : Fin k → Fin M.dim, ∑ j,
      P.coeff a x k w i j * jetEntry E a x s w j) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    simp [hj k h.le, h.ne]
  simp only [hlo, zero_add, hj m le_rfl, ite_true, e]


def complexify (K : Type) [RCLike K] : K →+* ℂ where
  toFun := RCLike.map K ℂ
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by simp [RCLike.map_apply]
  map_mul' a b := by
    change (↑(RCLike.re (a*b)) + ↑(RCLike.im (a*b)) * Complex.I : ℂ) =
      (↑(RCLike.re a) + ↑(RCLike.im a) * Complex.I) *
      (↑(RCLike.re b) + ↑(RCLike.im b) * Complex.I)
    simp only [RCLike.mul_re, RCLike.mul_im, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul]
    linear_combination -(RCLike.im a : ℂ) * (RCLike.im b : ℂ) * Complex.I_sq

theorem testSymbol (P : DifferentialOperator E F m) (a x : M)
    (hx : x ∈ operatorPatch E F a) (s : E.sections)
    (f : Model M → K) (u : Fin E.rank → Model M → K)
    (hf : ContDiffAt ℝ ∞ f (extChartAt M.model a x))
    (hu : ∀ j, ContDiffAt ℝ ∞ (u j) (extChartAt M.model a x))
    (hz : f (extChartAt M.model a x) = 0)
    (hs : ∀ j, let e := extChartAt M.model a
               (fun y => E.coord a (e.symm y) (s.val (e.symm y)) j) =ᶠ[𝓝 (e x)]
                 fun y => f y ^ m * u j y)

    (d : Fin M.dim → ℝ)
    (hd : ∀ l, complexify K (fderiv ℝ f (extChartAt M.model a x) (Pi.single l 1)) = d l)
    (i : Fin F.rank) :
    Complex.I ^ m * complexify K (F.coord a x ((P.act s).val x) i) =
      (m.factorial : ℂ) * (polynomial P a x d).mulVec
        (fun j => complexify K (u j (extChartAt M.model a x))) i := by
  rw [testFormula P a x hx s f u hf hu hz hs i]
  simp only [map_sum, map_mul, map_natCast, map_prod, hd, Matrix.mulVec, dotProduct,
    polynomial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change Complex.I ^ m * (RCLike.map K ℂ _ * _) = _
  ring

def column (E : SmoothBundle M K) (a x : M) (v : E.fiber x) :=
  fun i => complexify K (E.coord a x v i)

theorem change_column (E : SmoothBundle M K) (a b x : M) (v : E.fiber x) :
    (change E a b x).mulVec (column E b x v) = column E a x v := by
  funext i
  have hv : ∑ j, E.coord b x v j • (E.coord b x).symm (Pi.single j 1) = v := by
    apply (E.coord b x).injective
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; unfold column; rw [← hv]
  simp only [Matrix.mulVec, dotProduct, column, change, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- A test germ for an input fiber vector, in one specified chart. -/
def TestGerm (E : SmoothBundle M K) (a x : M) (ξ : Cotangent M x) (m : ℕ)
    (s : E.sections) (v : E.fiber x) : Prop :=
  let e := extChartAt M.model a
  ∃ (f : Model M → K) (u : Fin E.rank → Model M → K),
    ContDiffAt ℝ ∞ f (e x) ∧ (∀ j, ContDiffAt ℝ ∞ (u j) (e x)) ∧ f (e x) = 0 ∧
    (∀ j, (fun y => E.coord a (e.symm y) (s.val (e.symm y)) j) =ᶠ[𝓝 (e x)]
      fun y => f y ^ m * u j y) ∧
    (∀ l, complexify K (fderiv ℝ f (e x) (Pi.single l 1)) = ξ (chartBasis a x l)) ∧
    (∀ j, u j (e x) = E.coord a x v j)

theorem testColumn (P : DifferentialOperator E F m) (a x : M)
    (hx : x ∈ operatorPatch E F a) (ξ : Cotangent M x) (s : E.sections)
    (v : E.fiber x) (ht : TestGerm E a x ξ m s v) :
    Complex.I ^ m • column F a x ((P.act s).val x) =
      (m.factorial : ℂ) • (polynomial P a x (fun i => ξ (chartBasis a x i))).mulVec
        (column E a x v) := by
  obtain ⟨f,u,hf,hu,hz,hs,hd,hv⟩ := ht
  funext i
  simpa only [Pi.smul_apply, smul_eq_mul, column, hv] using!
    testSymbol P a x hx s f u hf hu hz hs _ hd i

theorem intrinsic_of_tests
    (tests : ∀ {M : Manifold}, Closed M → ∀ {K : Type} [RCLike K] (E : SmoothBundle M K)
      (a x : M), x ∈ chartDomain a ∩ E.patch a → ∀ (ξ : Cotangent M x) (m : ℕ)
      (v : E.fiber x), ∃ s, TestGerm E a x ξ m s v ∧ TestGerm E x x ξ m s v) :
    Specs.IndexGeometry.GEO12.SymbolRules.intrinsic := by
  intro M hM K inst E F m P Q he a x hx ξ
  have hx' : x ∈ operatorPatch E F x :=
    ⟨⟨mem_extChartAt_source x, E.covers x⟩, F.covers x⟩
  ext i j : 1
  let v := (E.coord a x).symm (Pi.single j 1)
  obtain ⟨s,hs,ht⟩ := tests hM E a x hx.1 ξ m v
  have hp := testColumn P a x hx ξ s v hs
  have hq := congrArg (change F a x x).mulVec (testColumn Q x x hx' ξ s v ht)
  rw [Matrix.mulVec_smul, change_column, ← he, hp, Matrix.mulVec_smul, centered,
    Matrix.mulVec_mulVec, ← change_column E x a x v, Matrix.mulVec_mulVec] at hq
  have hv : column E a x v = Pi.single j 1 := by
    funext l
    simp [column, v, Pi.single_apply, apply_ite (complexify K)]
  rw [hv, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hq
  have h := congrFun hq i
  simp only [Pi.smul_apply, smul_eq_mul] at h
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m : (m.factorial : ℂ) ≠ 0) h

open Bundle
theorem chartTarget (hM : Closed M) {a x : M} (ha : x ∈ chartDomain a) :
    (extChartAt M.model a).target ∈ 𝓝 (extChartAt M.model a x) := by
  have hi : M.model.IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ M.model.boundary M
    simp [hM.2]
  rw [chartDomain, extChartAt_source] at ha
  exact mem_interior_iff_mem_nhds.mp
    ((M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) ha).mp hi)

theorem inverseSmooth (hM : Closed M) {a x : M} (ha : x ∈ chartDomain a) :
    ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ (extChartAt M.model a).symm
      (extChartAt M.model a x) :=
  (contMDiffWithinAt_extChartAt_symm_target a ((extChartAt M.model a).map_source ha)
    ).contMDiffAt (chartTarget hM ha)

set_option backward.isDefEq.respectTransparency false in
theorem basisDerivative (hM : Closed M) {a x : M} (ha : x ∈ chartDomain a)
    (i : Fin M.dim) :
    chartBasis a x i =
      (fderiv ℝ (extChartAt M.model x ∘ (extChartAt M.model a).symm)
        (extChartAt M.model a x) (Pi.single i 1) : Model M) := by
  rw [chartDomain, extChartAt_source] at ha
  have hsrc : x ∈ chartDomain a := by rwa [chartDomain, extChartAt_source]
  have hb : x ∈ (trivializationAt (Model M) (TangentSpace M.model) a).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact ha
  have hr : Set.range M.model ∈ 𝓝 (extChartAt M.model a x) :=
    Filter.mem_of_superset (chartTarget hM hsrc) (extChartAt_target_subset_range a)
  unfold chartBasis
  simp only [dite_eq_left hb, Module.Basis.map_apply, Pi.basisFun_apply]
  change ((trivializationAt (Model M) (TangentSpace M.model) a).continuousLinearEquivAt ℝ x hb).symm (Pi.single i 1) = _
  rw [Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) _ hb]
  rw [TangentBundle.symmL_trivializationAt_eq_core ha, tangentBundleCore_coordChange_achart,
    fderivWithin_of_mem_nhds hr]
  rfl

private theorem smoothMul (K : Type) [RCLike K] : ContMDiffMul 𝓘(ℝ, K) ∞ K where
  contMDiff_mul := ContMDiff.clm_apply (ContMDiff.clm_apply
    (contMDiff_const (c := ContinuousLinearMap.mul ℝ K)) contMDiff_fst) contMDiff_snd

theorem extendScalarColumn (E : SmoothBundle M K) (x : M) (v : E.fiber x)
    (f : M → K) (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ, K) ∞ f y) :
    ∃ s : E.sections, ∀ᶠ y in 𝓝 x, s.val y = f y • (E.coord x y).symm (E.coord x x v) := by
  let _ := smoothMul K
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (inter_mem ((E.opened x).mem_nhds (E.covers x)) hf)
  let s : ∀ y, E.fiber y := fun y =>
    ((b y : K) * f y) • (E.coord x y).symm (E.coord x x v)
  have hs : E.SectionOn Set.univ s := by
    intro a i y hy
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : y ∈ tsupport b
    · have ht := (E.transition a x (E.coord x x v) i y ⟨hy.2, (hb h).1⟩).contMDiffAt
        (((E.opened a).inter (E.opened x)).mem_nhds ⟨hy.2, (hb h).1⟩)
      have hc : ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun z => (b z : K)) y :=
        ContMDiffAt.clm_apply (contMDiffAt_const (c := (RCLike.ofRealCLM : ℝ →L[ℝ] K))) b.contMDiffAt
      simp only [s, map_smul, Pi.smul_apply, smul_eq_mul]
      exact (hc.mul (hb h).2).mul ht
    · apply (contMDiffAt_const (c := (0 : K))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      change b z = 0 at hz
      simp [s, hz]
  refine ⟨⟨s,hs⟩, ?_⟩
  filter_upwards [b.eventuallyEq_one] with y hy
  change b y = 1 at hy
  simp [s, hy]

def phase (K : Type) [RCLike K] (x : M) (ξ : Cotangent M x) : M → K :=
  fun y => RCLike.ofRealCLM (ξ (extChartAt M.model x y - extChartAt M.model x x))

set_option backward.isDefEq.respectTransparency false in
theorem phaseSmooth (K : Type) [RCLike K] (x : M) (ξ : Cotangent M x) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ, K) ∞ (phase K x ξ) y := by
  filter_upwards [(chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x).open_source.mem_nhds (mem_chart_source _ x)] with y hy
  let L : Model M →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (show Model M →ₗ[ℝ] ℝ from ξ)
  exact ContMDiffAt.clm_apply (contMDiffAt_const (c := (RCLike.ofRealCLM : ℝ →L[ℝ] K)))
    (ContMDiffAt.clm_apply (contMDiffAt_const (c := L))
      ((contMDiffAt_extChartAt' (I := M.model) (n := ∞) hy).add (contMDiffAt_const (c := -extChartAt M.model x x))))

set_option backward.isDefEq.respectTransparency false in
theorem phaseDerivative (K : Type) [RCLike K] (hM : Closed M) {a x : M}
    (ha : x ∈ chartDomain a) (ξ : Cotangent M x) (i : Fin M.dim) :
    complexify K (fderiv ℝ (phase K x ξ ∘ (extChartAt M.model a).symm)
      (extChartAt M.model a x) (Pi.single i 1)) = ξ (chartBasis a x i) := by
  let e := extChartAt M.model a
  let L : Model M →L[ℝ] K := RCLike.ofRealCLM.comp
    (LinearMap.toContinuousLinearMap (show Model M →ₗ[ℝ] ℝ from ξ))
  let t := extChartAt M.model x ∘ e.symm
  have ht : ContDiffAt ℝ ∞ t (e x) := by
    apply ContMDiffAt.contDiffAt
    refine ContMDiffAt.comp _ ?_ (inverseSmooth hM ha)
    rw [show e.symm (e x) = x from e.left_inv ha]
    exact contMDiffAt_extChartAt
  have hd := L.hasFDerivAt.comp (e x)
    ((ht.differentiableAt (by simp)).hasFDerivAt.sub_const (extChartAt M.model x x))
  change complexify K (fderiv ℝ (L ∘ (fun y => t y - extChartAt M.model x x))
    (e x) (Pi.single i 1)) = _
  rw [hd.fderiv, basisDerivative hM ha i]
  change complexify K ((ξ (fderiv ℝ t (e x) (Pi.single i 1)) : ℝ) : K) = _
  simp [complexify, RCLike.map_apply, t, e]

theorem existsTests (hM : Closed M) (E : SmoothBundle M K) (x : M)
    (ξ : Cotangent M x) (m : ℕ) (v : E.fiber x) :
    ∃ s : E.sections, ∀ a, x ∈ chartDomain a ∩ E.patch a → TestGerm E a x ξ m s v := by
  let _ := smoothMul K
  obtain ⟨s, hs⟩ := extendScalarColumn E x v (fun y => phase K x ξ y ^ m)
    ((phaseSmooth K x ξ).mono fun _ hy => hy.pow m)
  refine ⟨s, ?_⟩
  intro a ha
  let e := extChartAt M.model a
  have he : e.symm (e x) = x := e.left_inv ha.1
  have hi := inverseSmooth hM ha.1
  let u := fun (j : Fin E.rank) (y : Model M) =>
    E.coord a (e.symm y) ((E.coord x (e.symm y)).symm (E.coord x x v)) j
  refine ⟨phase K x ξ ∘ e.symm, u, ?_, ?_, ?_, ?_, phaseDerivative K hM ha.1 ξ, ?_⟩
  · apply ContMDiffAt.contDiffAt
    refine ContMDiffAt.comp _ ?_ hi
    rw [he]
    exact (phaseSmooth K x ξ).self_of_nhds
  · intro j
    have ht := (E.transition a x (E.coord x x v) j x ⟨ha.2, E.covers x⟩).contMDiffAt
      (((E.opened a).inter (E.opened x)).mem_nhds ⟨ha.2, E.covers x⟩)
    apply ContMDiffAt.contDiffAt
    unfold u
    exact ContMDiffAt.comp (e x) (by rw [he]; exact ht) hi
  · change phase K x ξ (e.symm (e x)) = 0
    rw [he]
    simp [phase]
    exact map_zero ξ
  · intro j
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have h : Tendsto e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) := hi.continuousAt
      rwa [he] at h
    filter_upwards [ht.eventually hs] with y hy
    unfold e at hy
    simp only [hy, map_smul, Pi.smul_apply, smul_eq_mul, u, Function.comp_apply, e]
  · intro j
    change u j (e x) = _
    exact (congrArg (fun z => E.coord a z ((E.coord x z).symm (E.coord x x v)) j) he).trans
      (by simp)

theorem intrinsic : Specs.IndexGeometry.GEO12.SymbolRules.intrinsic := by
  apply intrinsic_of_tests
  intro M hM K inst E a x hx ξ m v
  obtain ⟨s,hs⟩ := existsTests hM E x ξ m v
  exact ⟨s, hs a hx, hs x ⟨mem_extChartAt_source x, E.covers x⟩⟩

theorem independent : Specs.IndexGeometry.GEO12.SymbolRules.independent :=
  independent_of_intrinsic intrinsic

open Matrix
open scoped Matrix

theorem change_comp (E : SmoothBundle M K) (a b c x : M) :
    change E a b x * change E b c x = change E a c x := by
  ext i j : 1
  have h := change_column E a b x ((E.coord c x).symm (Pi.single j 1))
  exact congrFun h i

theorem change_inverse (E : SmoothBundle M K) (a b x : M) :
    change E a b x * change E b a x = 1 := by
  rw [change_comp]
  ext i j : 1
  simp only [change, LinearEquiv.apply_symm_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst i
    simp [RCLike.map_apply]
  · simp [h]

theorem metricColumn (h : E.Metric) (a x : M) (v w : E.fiber x) :
    complexify K (h.h x v w) =
      star (column E a x w) ⬝ᵥ (gram h a x *ᵥ column E a x v) := by
  let B := fun j => (E.coord a x).symm (Pi.single j 1)
  have exp (z : E.fiber x) : ∑ j, E.coord a x z j • B j = z := by
    apply (E.coord a x).injective
    simp only [B, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  have expand (u z : E.fiber x) :
      h.h x u z = ∑ j, E.coord a x u j * h.h x (B j) z := by
    let L : E.fiber x →ₗ[K] K :=
      { toFun := fun t => h.h x t z
        map_add' := fun t r => h.add x t r z
        map_smul' := fun c t => h.linear x c t z }
    have he := congrArg L (exp u).symm
    rw [map_sum] at he
    simp only [map_smul, smul_eq_mul] at he
    exact he
  have hs (z : K) : complexify K (star z) = star (complexify K z) := by
    change (RCLike.map K ℂ) (star z) = star (RCLike.map K ℂ z)
    simp [RCLike.map_apply, RCLike.star_def]
  rw [h.hermitian x w v, expand w v, star_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, ← h.hermitian, expand v, map_mul, map_sum, hs, mul_comm]
  apply congrArg (star (complexify K (E.coord a x w i)) * ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, mul_comm]
  rfl

theorem gram_change (h : E.Metric) (a b x : M) :
    (change E a b x)ᴴ * gram h a x * change E a b x = gram h b x := by
  ext i j : 1
  rw [Matrix.mul_assoc]
  exact (metricColumn h a x ((E.coord b x).symm (Pi.single j 1))
    ((E.coord b x).symm (Pi.single i 1))).symm

def localEnergy (h : E.Metric) (a x : M) (u v : Fin E.rank → ℂ) :=
  (star v ⬝ᵥ (gram h a x *ᵥ u)).re

theorem energy_change (h : E.Metric) (a x : M) (u v : Fin E.rank → ℂ) :
    energy h x (change E x a x *ᵥ u) (change E x a x *ᵥ v) = localEnergy h a x u v := by
  change localEnergy h x x _ _ = _
  unfold localEnergy
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    gram_change]

theorem sharpDual (g : RiemannianMetric M) (x : M) (ξ : Cotangent M x)
    (hu : ξ (Geometry.sharp g x ξ) = 1) : g.g x (Geometry.sharp g x ξ) = ξ := by
  let b := Geometry.basis x
  let A := Geometry.gram g x b
  have hA : IsUnit A.det := by
    by_contra h
    have hz : Geometry.sharp g x ξ = 0 := by
      unfold Geometry.sharp
      simp only [show (Geometry.gram g x (Geometry.basis x))⁻¹ = 0 from
        A.nonsing_inv_apply_not_isUnit h, Matrix.zero_apply, zero_mul, zero_smul,
        Finset.sum_const_zero]
    simp [hz] at hu
  apply b.ext
  intro i
  rw [g.symm]
  have hm : (A *ᵥ (A⁻¹ *ᵥ fun j => ξ (b j))) i = ξ (b i) := by
    rw [mulVec_mulVec, A.mul_nonsing_inv hA, one_mulVec]
  rw [← hm]
  simp only [Geometry.sharp, map_sum, map_smul, smul_eq_mul, Matrix.mulVec,
    dotProduct, A, Geometry.gram, Matrix.of_apply, Finset.mul_sum, b]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

set_option backward.isDefEq.respectTransparency false in
theorem chartFrame (a : M) : FrameOn M (chartDomain a) (chartBasis a) := by
  intro i
  let e := trivializationAt (Model M) (TangentSpace M.model) a
  have hb : ∀ y ∈ chartDomain a, y ∈ e.baseSet := by
    unfold e chartDomain
    rw [TangentBundle.trivializationAt_baseSet, extChartAt_source]
    exact fun _ h => h
  unfold VectorFieldOn
  refine (e.contMDiffOn_symm.comp (f := fun y : M => (y, Pi.single i (1 : ℝ)))
    (contMDiffOn_id.prodMk contMDiffOn_const) ?_).congr ?_
  · intro y hy
    rw [Trivialization.target_eq]
    exact ⟨hb y hy, Set.mem_univ _⟩
  · intro y hy
    have h : chartBasis a y i = (e.continuousLinearEquivAt ℝ y (hb y hy)).symm (Pi.single i 1) := by
      have hyb := hb y hy
      unfold e at hyb
      unfold chartBasis
      simp only [dite_eq_left hyb, Module.Basis.map_apply, Pi.basisFun_apply]
      rfl
    dsimp only [Function.comp_apply]
    rw [h]
    exact (e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) y (hb y hy) _).symm

theorem gramContinuous (h : E.Metric) (a : M) (i j : Fin E.rank) :
    ContinuousOn (fun x => gram h a x i j) (E.patch a) := by
  have ht (v : Fin E.rank → K) :
      E.SectionOn (E.patch a) (fun y => (E.coord a y).symm v) := by
    intro b l
    rw [Set.inter_comm]
    exact E.transition b a v l
  exact (RCLike.map K ℂ).continuous.comp_continuousOn
    (ContMDiffOn.continuousOn (h.smooth _ (E.opened a) _ _ (ht _) (ht _)))

def tangentVec (a x : M) (u : Model M) := (chartBasis a x).equivFun.symm u

def dualCoords (g : RiemannianMetric M) (a x : M) (u : Model M) : Model M :=
  fun i => g.g x (tangentVec a x u) (chartBasis a x i)

def form (h : E.Metric) (P : DifferentialOperator E E m)
    (g : RiemannianMetric M) (a x : M) (u : Model M) (v : Fin E.rank → ℂ) :=
  localEnergy h a x (polynomial P a x (dualCoords g a x u) *ᵥ v) v

theorem form_eq (hM : Closed M) (h : E.Metric) (P : DifferentialOperator E E m)
    (g : RiemannianMetric M) (a x : M) (hx : x ∈ operatorPatch E E a)
    (u : Model M) (v : Fin E.rank → ℂ) :
    form h P g a x u v =
      energy h x (P.symbolMatrix x (g.g x (tangentVec a x u)) *ᵥ
        (change E x a x *ᵥ v)) (change E x a x *ᵥ v) := by
  unfold form dualCoords
  rw [intrinsic hM P P rfl a x hx, ← energy_change, mulVec_mulVec,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, change_inverse, Matrix.one_mul, mulVec_mulVec]

theorem form_pos (hM : Closed M) (h : E.Metric) (P : DifferentialOperator E E m)
    (g : RiemannianMetric M)
    (hp : ∀ x (ξ : Cotangent M x), ξ ≠ 0 → ∀ v, v ≠ 0 →
      0 < energy h x (P.symbolMatrix x ξ *ᵥ v) v)
    (a x : M) (hx : x ∈ operatorPatch E E a)
    (u : Model M) (v : Fin E.rank → ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < form h P g a x u v := by
  rw [form_eq hM h P g a x hx]
  apply hp
  · have hne : tangentVec a x u ≠ 0 := by
      exact fun h => hu ((chartBasis a x).equivFun.symm.injective (h.trans (map_zero _).symm))
    intro he
    have ht := g.positive x _ hne
    rw [he, LinearMap.zero_apply] at ht
    exact lt_irrefl _ ht
  · intro he
    have ht := congrArg (change E a x x).mulVec he
    rw [mulVec_mulVec, change_inverse, one_mulVec, mulVec_zero] at ht
    exact hv ht

theorem localEnergy_scale (h : E.Metric) (a x : M) (r s : ℝ)
    (u v : Fin E.rank → ℂ) :
    localEnergy h a x ((r : ℂ) • u) ((s : ℂ) • v) = r*s*localEnergy h a x u v := by
  unfold localEnergy
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp [smul_eq_mul]
  ring

theorem form_scale (hM : Closed M) (h : E.Metric) (P : DifferentialOperator E E m)
    (g : RiemannianMetric M) (a x : M) (hx : x ∈ operatorPatch E E a)
    (r s : ℝ) (u : Model M) (v : Fin E.rank → ℂ) :
    form h P g a x (r • u) ((s : ℂ) • v) = r^m * s * s * form h P g a x u v := by
  rw [form_eq hM h P g a x hx, form_eq hM h P g a x hx]
  unfold tangentVec
  rw [map_smul, map_smul, homogeneous, mulVec_smul, smul_mulVec, mulVec_smul, smul_smul]
  change localEnergy h x x _ _ = _ * localEnergy h x x _ _
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using!
    localEnergy_scale h x x (r^m * s) s
      (P.symbolMatrix x (g.g x (tangentVec a x u)) *ᵥ (change E x a x *ᵥ v))
      (change E x a x *ᵥ v)

section Continuity
variable {X : Type} [TopologicalSpace X] {S : Set X}
  {x : X → M} {u : X → Model M} {v w : X → Fin E.rank → ℂ}

theorem localEnergyContinuous (h : E.Metric) (a : M) (hx : ContinuousOn x S)
    (hx' : Set.MapsTo x S (E.patch a))
    (hv : ContinuousOn v S) (hw : ContinuousOn w S) :
    ContinuousOn (fun p => localEnergy h a (x p) (v p) (w p)) S := by
  unfold localEnergy
  apply Complex.continuous_re.comp_continuousOn
  apply continuousOn_finsetSum
  intro i _
  apply ContinuousOn.mul ((continuous_apply i).comp_continuousOn hw).star
  unfold Matrix.mulVec dotProduct
  apply continuousOn_finsetSum
  intro j _
  exact ((gramContinuous h a i j).comp hx hx').mul ((continuous_apply j).comp_continuousOn hv)

theorem dualContinuous (g : RiemannianMetric M) (a : M) (hx : ContinuousOn x S)
    (hx' : Set.MapsTo x S (chartDomain a)) (hu : ContinuousOn u S) :
    ContinuousOn (fun p => dualCoords g a (x p) (u p)) S := by
  apply continuousOn_pi.mpr
  intro i
  simp only [dualCoords, tangentVec, Module.Basis.equivFun_symm_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply continuousOn_finsetSum
  intro j _
  exact ((continuous_apply j).comp_continuousOn hu).mul
    ((ContMDiffOn.continuousOn (g.smooth _ (isOpen_extChartAt_source a)
      _ _ (chartFrame a j) (chartFrame a i))).comp hx hx')

theorem tangentNormContinuous (g : RiemannianMetric M) (a : M) (hx : ContinuousOn x S)
    (hx' : Set.MapsTo x S (chartDomain a)) (hu : ContinuousOn u S) :
    ContinuousOn (fun p => g.g (x p) (tangentVec a (x p) (u p))
      (tangentVec a (x p) (u p))) S := by
  have he (p : X) : g.g (x p) (tangentVec a (x p) (u p)) (tangentVec a (x p) (u p)) =
      ∑ i, u p i * dualCoords g a (x p) (u p) i := by
    unfold dualCoords
    conv => lhs; arg 2; unfold tangentVec; rw [Module.Basis.equivFun_symm_apply]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [he]
  exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hu).mul
    ((continuous_apply i).comp_continuousOn (dualContinuous g a hx hx' hu))

theorem formContinuous (h : E.Metric) (P : DifferentialOperator E E m)
    (g : RiemannianMetric M) (a : M) (hx : ContinuousOn x S)
    (hx' : Set.MapsTo x S (operatorPatch E E a))
    (hu : ContinuousOn u S) (hv : ContinuousOn v S) :
    ContinuousOn (fun p => form h P g a (x p) (u p) (v p)) S := by
  apply localEnergyContinuous h a hx (fun p hp => (hx' hp).2) _ hv
  apply continuousOn_pi.mpr
  intro i
  unfold Matrix.mulVec dotProduct
  apply continuousOn_finsetSum
  intro j _
  exact ((ContMDiffOn.continuousOn (smooth P a i j)).comp
    (hx.prodMk (dualContinuous g a hx (fun p hp => (hx' hp).1.1) hu))
    (fun p hp => ⟨hx' hp, Set.mem_univ _⟩)).mul ((continuous_apply j).comp_continuousOn hv)

end Continuity
theorem compactComparison {X : Type} [TopologicalSpace X] {S : Set X}
    (hc : IsCompact S) {A B : X → ℝ} (ha : ContinuousOn A S) (hb : ContinuousOn B S)
    (hp : ∀ x ∈ S, 0 < A x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, c * |B x| ≤ A x := by
  by_cases hn : S.Nonempty
  · have h : ContinuousOn (fun x => A x / (|B x| + 1)) S :=
      ha.div (hb.abs.add continuousOn_const) (fun x _ => by positivity)
    obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn h
    have hx' := hp x hx
    have hpos : 0 < A x / (|B x| + 1) := by positivity
    refine ⟨_, hpos, fun y hy => ?_⟩
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hpos.le).trans
      ((le_div_iff₀ (by positivity : 0 < |B y| + 1)).mp (hmin hy))
  · exact ⟨1,one_pos,fun x hx => False.elim (hn ⟨x,hx⟩)⟩

def weight (g : RiemannianMetric M) (h : E.Metric) (m : ℕ) (a x : M)
    (u : Model M) (v : Fin E.rank → ℂ) : ℝ :=
  Real.sqrt (g.g x (tangentVec a x u) (tangentVec a x u)) ^ m * localEnergy h a x v v

theorem sphereComparison (hM : Closed M) (h : E.Metric) (P : DifferentialOperator E E m)
    (g : RiemannianMetric M)
    (hp : ∀ x (ξ : Cotangent M x), ξ ≠ 0 → ∀ v, v ≠ 0 →
      0 < energy h x (P.symbolMatrix x ξ *ᵥ v) v)
    (a : M) {T : Set M} (hc : IsCompact T) (ht : T ⊆ operatorPatch E E a) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ T, ∀ u : Model M, ‖u‖ = 1 →
      ∀ v : Fin E.rank → ℂ, ‖v‖ = 1 → c * |weight g h m a x u v| ≤ form h P g a x u v := by
  let S := T ×ˢ (Metric.sphere (0 : Model M) 1 ×ˢ Metric.sphere (0 : Fin E.rank → ℂ) 1)
  have hS : IsCompact S := hc.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have hx : ContinuousOn Prod.fst S := continuous_fst.continuousOn
  have hu : ContinuousOn (fun p => p.2.1) S := continuous_snd.fst.continuousOn
  have hv : ContinuousOn (fun p => p.2.2) S := continuous_snd.snd.continuousOn
  have ha := formContinuous h P g a hx (fun p h => ht h.1) hu hv
  have hb : ContinuousOn (fun p => weight g h m a p.1 p.2.1 p.2.2) S :=
    ((tangentNormContinuous g a hx (fun p h => (ht h.1).1.1) hu).sqrt.pow m).mul
      (localEnergyContinuous h a hx (fun p h => (ht h.1).2) hv hv)
  have hn {V : Type} [NormedAddCommGroup V] {v : V} (h : v ∈ Metric.sphere 0 1) : v ≠ 0 := by
    intro he
    simp [he] at h
  obtain ⟨c,hcp,he⟩ := compactComparison hS ha hb (fun p h' =>
    form_pos hM h P g hp a _ (ht h'.1) _ _ (hn h'.2.1) (hn h'.2.2))
  refine ⟨c,hcp,fun x hxt u hnu v hnv => he (x,u,v) ⟨hxt, ?_, ?_⟩⟩
  · simpa using hnu
  · simpa using hnv

def lowerBound (h : E.Metric) (P : DifferentialOperator E E m) (g : RiemannianMetric M)
    (T : Set M) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x ∈ T, ∀ ξ : Cotangent M x, ξ (Geometry.sharp g x ξ) = 1 →
    ∀ v, c * |energy h x v v| ≤ energy h x (P.symbolMatrix x ξ *ᵥ v) v

theorem localLowerBound (hM : Closed M) (h : E.Metric) (P : DifferentialOperator E E m)
    (g : RiemannianMetric M)
    (hp : ∀ x (ξ : Cotangent M x), ξ ≠ 0 → ∀ v, v ≠ 0 →
      0 < energy h x (P.symbolMatrix x ξ *ᵥ v) v)
    (a : M) {T : Set M} (hc : IsCompact T) (ht : T ⊆ operatorPatch E E a) :
    lowerBound h P g T := by
  obtain ⟨c,hc',hest⟩ := sphereComparison hM h P g hp a hc ht
  refine ⟨c,hc', ?_⟩
  intro x hx ξ hξ w
  by_cases hw : w = 0
  · simp [hw, energy]
  let u := (chartBasis a x).equivFun (Geometry.sharp g x ξ)
  let v := change E a x x *ᵥ w
  have hu : tangentVec a x u = Geometry.sharp g x ξ := LinearEquiv.symm_apply_apply _ _
  have hv : change E x a x *ᵥ v = w := by
    unfold v
    rw [mulVec_mulVec, change_inverse, one_mulVec]
  have hnu : u ≠ 0 := by
    intro he
    rw [he, tangentVec, map_zero] at hu
    rw [← hu, map_zero] at hξ
    exact zero_ne_one hξ
  have hnv : v ≠ 0 := by
    intro he
    rw [he, mulVec_zero] at hv
    exact hw hv.symm
  let r := ‖u‖⁻¹
  let s := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hnu)
  have hs : 0 < s := inv_pos.mpr (norm_pos_iff.mpr hnv)
  have hd : g.g x (tangentVec a x u) = ξ := by rw [hu, sharpDual g x ξ hξ]
  have he := hest x hx (r • u) (by simp [r, norm_smul, hnu])
    ((s : ℂ) • v) (by simp [s, norm_smul, hnv])
  have ht' : tangentVec a x (r • u) = r • tangentVec a x u := map_smul _ _ _
  have hg : g.g x (tangentVec a x (r • u)) (tangentVec a x (r • u)) = r ^ 2 := by
    rw [ht', map_smul, map_smul, LinearMap.smul_apply, hd, hu, hξ, smul_eq_mul,
      smul_eq_mul, mul_one, sq]
  have hw' : localEnergy h a x v v = energy h x w w := by rw [← energy_change, hv]
  rw [form_scale hM h P g a x (ht hx), form_eq hM h P g a x (ht hx), hd, hv,
    weight, hg, Real.sqrt_sq hr.le, localEnergy_scale, hw', abs_mul, abs_mul,
    abs_of_pos (pow_pos hr m), abs_of_pos (mul_pos hs hs)] at he
  apply le_of_mul_le_mul_left _ (show 0 < r^m * s * s by positivity)
  convert he using 1
  ring

theorem uniform : Specs.IndexGeometry.GEO12.SymbolRules.uniform := by
  intro M hM K inst E m g h P hp
  let _ : CompactSpace M := hM.1
  have hb : lowerBound h P g Set.univ := by
    apply IsCompact.induction_on isCompact_univ (p := lowerBound h P g)
    · exact ⟨1, one_pos, fun _ hx => False.elim hx⟩
    · rintro S T hst ⟨c,hc,hb⟩
      exact ⟨c,hc,fun x hx => hb x (hst hx)⟩
    · rintro S T ⟨c,hc,h1⟩ ⟨d,hd,h2⟩
      refine ⟨min c d, lt_min hc hd, ?_⟩
      intro x hx ξ hξ v
      rcases hx with hx | hx
      · exact (mul_le_mul_of_nonneg_right (min_le_left c d) (abs_nonneg _)).trans
          (h1 x hx ξ hξ v)
      · exact (mul_le_mul_of_nonneg_right (min_le_right c d) (abs_nonneg _)).trans
          (h2 x hx ξ hξ v)
    · intro a _
      have ho : IsOpen (operatorPatch E E a) :=
        ((isOpen_extChartAt_source a).inter (E.opened a)).inter (E.opened a)
      obtain ⟨T,hc,ha,ht⟩ := exists_compact_subset ho
        (show a ∈ operatorPatch E E a from ⟨⟨mem_extChartAt_source a, E.covers a⟩, E.covers a⟩)
      exact ⟨T, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ha),
        localLowerBound hM h P g hp a hc ht⟩
  obtain ⟨c,hc,he⟩ := hb
  exact ⟨c,hc,fun x ξ hξ v => (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans
    (he x (Set.mem_univ _) ξ hξ v)⟩


section Factorization
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x : V} {f : V → K} {n : ℕ}

/-- The value records n! times the residual at the base point. -/
def Factors (x : V) (f : V → K) (n : ℕ) (p : V → K) (z : K) :=
  ∃ u : V → K, ContDiffAt ℝ ∞ u x ∧ p =ᶠ[𝓝 x] (fun y => f y ^ n * u y) ∧
    (n.factorial : K) * u x = z

theorem Factors.mul {p a : V → K} {z : K} (h : Factors x f n p z)
    (ha : ContDiffAt ℝ ∞ a x) : Factors x f n (fun y => a y * p y) (a x * z) := by
  obtain ⟨u,hu,hp,rfl⟩ := h
  refine ⟨fun y => a y * u y, ha.mul hu, ?_, mul_left_comm _ _ _⟩
  filter_upwards [hp] with y hy
  rw [hy, mul_left_comm]

theorem Factors.sum {ι : Type} (s : Finset ι) {p : ι → V → K} {z : ι → K}
    (h : ∀ i ∈ s, Factors x f n (p i) (z i)) :
    Factors x f n (fun y => ∑ i ∈ s, p i y) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, contDiffAt_const, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,hp,hz⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨v,hv,hq,hw⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨fun y => u y + v y, hu.add hv, ?_, ?_⟩
    · filter_upwards [hp,hq] with y hy hy'
      rw [Finset.sum_insert hi, hy, hy', mul_add]
    · rw [mul_add, hz, hw, Finset.sum_insert hi]

theorem factorJet {u : V → K} (hf : ContDiffAt ℝ ∞ f x) (hu : ContDiffAt ℝ ∞ u x)
    (hz : f x = 0) (n : ℕ) {k m : ℕ} (hk : k ≤ m) (v : Fin k → V) :
    Factors x f n (fun y => iteratedFDeriv ℝ k (fun z => f z ^ (m+n) * u z) y v)
      (if k = m then ((m+n).factorial : K) * u x * ∏ i, fderiv ℝ f x (v i) else 0) := by
  induction k generalizing m u with
  | zero =>
    refine ⟨fun y => f y ^ m * u y, (hf.pow m).mul hu, ?_, ?_⟩
    · filter_upwards with y
      simp only [iteratedFDeriv_zero_apply, pow_add]
      ring
    · cases m <;> simp [hz]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.succ_add]
      let w := v (Fin.last k)
      let b : V → K := fun y =>
        (↑(m+n) + 1 : K) * (fderiv ℝ f y w) * u y + f y * fderiv ℝ u y w
      have hb : ContDiffAt ℝ ∞ b x :=
        ((contDiffAt_const.mul ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
          contDiffAt_const)).mul hu).add
          (hf.mul ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const))
      let L := ContinuousLinearMap.apply ℝ K w
      let p : V → K := fun y => f y ^ (m+n+1) * u y
      have hp : ContDiffAt ℝ ∞ p x := (hf.pow _).mul hu
      have he : L ∘ fderiv ℝ p =ᶠ[𝓝 x] fun y => f y ^ (m+n) * b y := by
        filter_upwards [(hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
          (hu.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y hy hy'
        have h := ((hy.differentiableAt_one.hasFDerivAt.pow (m+n+1)).mul
          hy'.differentiableAt_one.hasFDerivAt).fderiv
        change fderiv ℝ ((fun z => f z ^ (m+n+1)) * u) y w = _
        rw [h]
        simp [b, nsmul_eq_mul, pow_succ]
        ring

      obtain ⟨d,hd,hde,hdz⟩ := ih hb (m := m) (by omega) (Fin.init v)
      refine ⟨d, hd, ?_, ?_⟩
      · have hdiff := (hp.fderiv_right (m := ∞) (by simp)).of_le
          (show (k : WithTop ℕ∞) ≤ ∞ by simp)
        filter_upwards [hde, he.iteratedFDeriv ℝ k, hdiff.eventually (by simp)] with y hy hy' hy''
        rw [iteratedFDeriv_succ_apply_right]
        change (L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ p) y)) (Fin.init v) = _
        rw [← L.iteratedFDeriv_comp_left hy'' le_rfl, hy', hy]
      · rw [hdz]
        by_cases h : k = m
        · subst m
          simp [b, hz, Nat.factorial_succ, Fin.prod_univ_castSucc, Fin.init, w]
          ring
        · simp [h]

end Factorization

theorem Factors.congr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} {f p q : V → K} {n : ℕ} {z z' : K} (h : Factors x f n p z)
    (he : q =ᶠ[𝓝 x] p) (hz : z = z') : Factors x f n q z' := by
  obtain ⟨u,hu,hp,rfl⟩ := h
  exact ⟨u,hu,he.trans hp,hz⟩

def chartColumn (E : SmoothBundle M K) (a : M) (s : E.sections) (j : Fin E.rank)
    (y : Model M) :=
  let z := (extChartAt M.model a).symm y
  E.coord a z (s.val z) j

theorem factorAct (hM : Closed M) (P : DifferentialOperator E F m) (x : M)
    (s : E.sections) (n : ℕ) (f : Model M → K) (u : Fin E.rank → Model M → K)
    (hf : ContDiffAt ℝ ∞ f (extChartAt M.model x x))
    (hu : ∀ j, ContDiffAt ℝ ∞ (u j) (extChartAt M.model x x))
    (hz : f (extChartAt M.model x x) = 0)
    (hs : ∀ j, chartColumn E x s j =ᶠ[𝓝 (extChartAt M.model x x)]
      fun y => f y ^ (m+n) * u j y) (i : Fin F.rank) :
    let z := extChartAt M.model x x
    Factors z f n (chartColumn F x (P.act s) i)
      (∑ w : Fin m → Fin M.dim, ∑ j, P.coeff x x m w i j *
        (((m+n).factorial : K) * u j z * ∏ l, fderiv ℝ f z (Pi.single (w l) 1))) := by
  let e := extChartAt M.model x
  have hi : ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ e.symm (e x) :=
    inverseSmooth hM (mem_extChartAt_source x)
  have he : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have h : Tendsto e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) := hi.continuousAt
    rwa [he] at h
  have ho : operatorPatch E F x ∈ 𝓝 x :=
    inter_mem (inter_mem (extChartAt_source_mem_nhds x) ((E.opened x).mem_nhds (E.covers x)))
      ((F.opened x).mem_nhds (F.covers x))
  have het : e.target ∈ 𝓝 (e x) := chartTarget hM (mem_extChartAt_source x)
  let B (k : ℕ) (w : Fin k → Fin M.dim) (j : Fin E.rank) : K :=
    if k = m then ((m+n).factorial : K) * u j (e x) *
      ∏ l, fderiv ℝ f (e x) (Pi.single (w l) 1) else 0
  have hj (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin M.dim) (j : Fin E.rank) :
      Factors (e x) f n (fun y => jetEntry E x (e.symm y) s w j) (B k w j) := by
    refine (factorJet hf (hu j) hz n hk (fun l => Pi.single (w l) 1)).congr ?_ rfl
    filter_upwards [eventually_eventually_nhds.mpr het, (hs j).iteratedFDeriv ℝ k] with y hy hy'
    change e.target ∈ 𝓝 y at hy
    change iteratedFDerivWithin ℝ k (chartColumn E x s j) e.target (e (e.symm y)) _ = _
    rw [e.right_inv (mem_of_mem_nhds hy),
      iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr hy) k,
      iteratedFDerivWithin_univ, hy']
  have hc (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin M.dim) (j : Fin E.rank) :
      ContDiffAt ℝ ∞ (fun y => P.coeff x (e.symm y) k w i j) (e x) := by
    apply ContMDiffAt.contDiffAt
    exact ContMDiffAt.comp (e x) (by rw [he]; exact
      (P.smooth x k hk w i j x (mem_of_mem_nhds ho)).contMDiffAt ho) hi
  have H := Factors.sum (Finset.range (m+1)) fun k hk =>
    Factors.sum Finset.univ fun w _ => Factors.sum Finset.univ fun j _ =>
      (hj k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) w j).mul
        (hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) w j)
  refine H.congr ?_ ?_
  · filter_upwards [ht ho] with y hy
    exact P.formula x _ hy s i
  · rw [Finset.sum_range_succ]
    have hlo : (∑ k ∈ Finset.range m, ∑ w : Fin k → Fin M.dim, ∑ j,
        P.coeff x (e.symm (e x)) k w i j * B k w j) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [B, (Finset.mem_range.mp hk).ne]
    rw [hlo, zero_add, he]
    simp only [B, ite_true, e]

theorem symbol_product {G : SmoothBundle M K} {n : ℕ} (hM : Closed M)
    (P : DifferentialOperator E F m) (Q : DifferentialOperator F G n)
    (R : DifferentialOperator E G (m+n)) (hR : R.act = Q.act.comp P.act)
    (x : M) (ξ : Cotangent M x) :
    R.symbolMatrix x ξ = Q.symbolMatrix x ξ * P.symbolMatrix x ξ := by
  have hEF : x ∈ operatorPatch E F x :=
    ⟨⟨mem_extChartAt_source x, E.covers x⟩, F.covers x⟩
  have hFG : x ∈ operatorPatch F G x :=
    ⟨⟨mem_extChartAt_source x, F.covers x⟩, G.covers x⟩
  ext i j : 1
  let v := (E.coord x x).symm (Pi.single j 1)
  obtain ⟨s,ht⟩ := existsTests hM E x ξ (m+n) v
  have hr := testColumn R x x ⟨hEF.1, hFG.2⟩ ξ s v (ht x hEF.1)
  rw [hR, LinearMap.comp_apply, centered, pow_add, mul_smul] at hr
  obtain ⟨f,u,hf,hu,hz,hs,hd,hv⟩ := ht x hEF.1
  let z := extChartAt M.model x x
  have H := factorAct hM P x s n f u hf hu hz hs
  unfold Factors at H
  choose t ht' using H
  let w := fun l => complexify K (t l z)
  have hq : Complex.I ^ n • column G x x ((Q.act (P.act s)).val x) =
      (n.factorial : ℂ) • (Q.symbolMatrix x ξ *ᵥ w) := by
    funext l
    simpa only [Pi.smul_apply, smul_eq_mul, column, centered] using!
      testSymbol Q x x hFG (P.act s) f t hf (fun l => (ht' l).1) hz
        (fun l => (ht' l).2.1) _ hd l
  have hp : Complex.I ^ m • ((n.factorial : ℂ) • w) =
      ((m+n).factorial : ℂ) • (P.symbolMatrix x ξ *ᵥ column E x x v) := by
    funext l
    rw [← centered]
    change Complex.I ^ m * ((n.factorial : ℂ) * complexify K (t l z)) = _
    have h := congrArg (complexify K) (ht' l).2.2
    rw [map_mul, map_natCast] at h
    rw [h]
    simp only [map_sum, map_mul, map_natCast, map_prod, hd, Matrix.mulVec, dotProduct,
      polynomial, Finset.sum_mul, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, column, ← hv]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j' _
    apply Finset.sum_congr rfl
    intro w' _
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change Complex.I ^ m * (RCLike.map K ℂ _ * _) = _
    ring
  rw [hq, ← mulVec_smul, ← mulVec_smul, hp, mulVec_smul, mulVec_mulVec] at hr
  have hc : column E x x v = Pi.single j 1 := by
    funext l
    simp [column, v, Pi.single_apply, apply_ite (complexify K)]
  rw [hc, mulVec_single_one, mulVec_single_one] at hr
  exact mul_left_cancel₀
    (by exact_mod_cast Nat.factorial_ne_zero (m+n) : ((m+n).factorial : ℂ) ≠ 0)
    (congrFun hr.symm i)

section Coordinates
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set M} {a b x : M} {f : M → V}

def part (a : M) (i : Fin M.dim) (f : M → V) (x : M) :=
  fderiv ℝ (f ∘ (extChartAt M.model a).symm) (extChartAt M.model a x) (Pi.single i 1)

theorem inChart (hM : Closed M) (hx : x ∈ chartDomain a)
    (hf : ContMDiffAt M.model 𝓘(ℝ, V) ∞ f x) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt M.model a).symm) (extChartAt M.model a x) := by
  apply ContMDiffAt.contDiffAt
  refine ContMDiffAt.comp _ ?_ (inverseSmooth hM hx)
  rwa [(extChartAt M.model a).left_inv hx]

theorem chartSmooth (hx : x ∈ chartDomain a) :
    ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model a) x := by
  rw [chartDomain, extChartAt_source] at hx
  exact contMDiffAt_extChartAt' hx

theorem symmTendsto (hM : Closed M) (hx : x ∈ chartDomain a) :
    Tendsto (extChartAt M.model a).symm (𝓝 (extChartAt M.model a x)) (𝓝 x) := by
  have h := (inverseSmooth hM hx).continuousAt
  unfold ContinuousAt at h
  rwa [(extChartAt M.model a).left_inv hx] at h

theorem partSmooth (hM : Closed M) (hx : x ∈ chartDomain a)
    (hf : ContMDiffAt M.model 𝓘(ℝ, V) ∞ f x) (i : Fin M.dim) :
    ContMDiffAt M.model 𝓘(ℝ, V) ∞ (part a i f) x := by
  have hd := (inChart hM hx hf).fderiv_right (m := ∞) (by simp)
  exact ContMDiffAt.clm_apply (hd.contMDiffAt.comp _ (chartSmooth hx)) contMDiffAt_const

theorem partChange (hM : Closed M) (ha : x ∈ chartDomain a) (hb : x ∈ chartDomain b)
    (hf : ContMDiffAt M.model 𝓘(ℝ, V) ∞ f x) (i : Fin M.dim) :
    part b i f x = ∑ j, part b i (extChartAt M.model a) x j • part a j f x := by
  let A := extChartAt M.model a
  let B := extChartAt M.model b
  have he : f ∘ B.symm =ᶠ[𝓝 (B x)] (f ∘ A.symm) ∘ (A ∘ B.symm) := by
    filter_upwards [(symmTendsto hM hb).eventually (extChartAt_source_mem_nhds' ha)] with y hy
    simp only [Function.comp_apply, A, B, (extChartAt M.model a).left_inv hy]
  have hd : DifferentiableAt ℝ (f ∘ A.symm) ((A ∘ B.symm) (B x)) := by
    rw [Function.comp_apply, B.left_inv hb]
    exact (inChart hM ha hf).differentiableAt (by simp)
  have hdt := (inChart hM hb (chartSmooth ha)).differentiableAt (by simp)
  let t := part b i A x
  have ht : t = ∑ j, t j • (Pi.single j 1 : Model M) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ (f ∘ B.symm) (B x) (Pi.single i 1) = _
  rw [he.fderiv_eq, fderiv_comp _ hd hdt, ContinuousLinearMap.comp_apply,
    Function.comp_apply, B.left_inv hb]
  change fderiv ℝ (f ∘ A.symm) (A x) t = _
  conv => lhs; rw [ht, map_sum]
  simp only [map_smul]
  rfl

theorem jet_local (hM : Closed M) (ha : x ∈ chartDomain a) (s : E.sections)
    {k : ℕ} (w : Fin k → Fin M.dim) (j : Fin E.rank) :
    let e := extChartAt M.model a
    (fun y => jetEntry E a (e.symm y) s w j) =ᶠ[𝓝 (e x)]
      fun y => iteratedFDeriv ℝ k (chartColumn E a s j) y (fun i => Pi.single (w i) 1) := by
  let e := extChartAt M.model a
  filter_upwards [eventually_eventually_nhds.mpr (chartTarget hM ha)] with y hy
  change e.target ∈ 𝓝 y at hy
  change iteratedFDerivWithin ℝ k (chartColumn E a s j) e.target (e (e.symm y)) _ = _
  rw [e.right_inv (mem_of_mem_nhds hy),
    iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr hy) k,
    iteratedFDerivWithin_univ]

theorem coordSmooth (s : E.sections) (ha : x ∈ E.patch a) (j : Fin E.rank) :
    ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun y => E.coord a y (s.val y) j) x :=
  (s.property a j x ⟨Set.mem_univ _,ha⟩).contMDiffAt
    (inter_mem univ_mem ((E.opened a).mem_nhds ha))

theorem jetSucc (hM : Closed M) (ha : x ∈ chartDomain a ∩ E.patch a) (s : E.sections)
    {k : ℕ} (w : Fin (k+1) → Fin M.dim) (j : Fin E.rank) :
    jetEntry E a x s w j = part a (w 0) (fun y => jetEntry E a y s (Fin.tail w) j) x := by
  let e := extChartAt M.model a
  have hc : ContDiffAt ℝ ∞ (chartColumn E a s j) (e x) :=
    inChart hM ha.1 (coordSmooth s ha.2 j)
  have hd := (hc.iteratedFDeriv_right (i := k) (m := ∞) (by simp)).differentiableAt (by simp)
  have hj := (jet_local hM ha.1 s w j).eq_of_nhds
  rw [(extChartAt M.model a).left_inv ha.1] at hj
  rw [hj, hd.iteratedFDeriv_succ_apply_left']
  unfold part
  simp only [Function.comp_def]
  rw [(jet_local hM ha.1 s (Fin.tail w) j).fderiv_eq]
  rfl

theorem jetZero (ha : x ∈ chartDomain a) (s : E.sections)
    (w : Fin 0 → Fin M.dim) (j : Fin E.rank) :
    jetEntry E a x s w j = E.coord a x (s.val x) j := by
  change E.coord a _ (s.val ((extChartAt M.model a).symm (extChartAt M.model a x))) j = _
  rw [(extChartAt M.model a).left_inv ha]

theorem jetSmooth (hM : Closed M) (ha : x ∈ chartDomain a ∩ E.patch a) (s : E.sections)
    {k : ℕ} (w : Fin k → Fin M.dim) (j : Fin E.rank) :
    ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun y => jetEntry E a y s w j) x := by
  have hn : chartDomain a ∩ E.patch a ∈ 𝓝 x :=
    inter_mem (extChartAt_source_mem_nhds' ha.1) ((E.opened a).mem_nhds ha.2)
  induction k with
  | zero =>
    apply (coordSmooth s ha.2 j).congr_of_eventuallyEq
    filter_upwards [hn] with y hy using jetZero hy.1 s w j
  | succ k ih =>
    apply (partSmooth hM ha.1 (ih (Fin.tail w)) (w 0)).congr_of_eventuallyEq
    filter_upwards [hn] with y hy using jetSucc hM hy s w j

end Coordinates

/-- Expressions on a patch in a fixed frame, with smooth scalar coefficients. -/
inductive Expr (E : SmoothBundle M K) (a : M) (U : Set M) (m : ℕ) :
    (E.sections → M → K) → Prop where
  | atom {k : ℕ} (hk : k ≤ m) (w : Fin k → Fin M.dim) (j : Fin E.rank) :
      Expr E a U m (fun s y => jetEntry E a y s w j)
  | zero : Expr E a U m (fun _ _ => 0)
  | add {p q} (hp : Expr E a U m p) (hq : Expr E a U m q) :
      Expr E a U m (fun s y => p s y + q s y)
  | mul {p} (hp : Expr E a U m p) {f : M → K}
      (hf : ∀ x ∈ U, ContMDiffAt M.model 𝓘(ℝ, K) ∞ f x) :
      Expr E a U m (fun s y => f y * p s y)
  | congr {p q} (hp : Expr E a U m p) (he : ∀ s, Set.EqOn (p s) (q s) U) :
      Expr E a U m q

namespace Expr
variable {a b : M} {U : Set M} {p : E.sections → M → K}

theorem sum {ι : Type} (t : Finset ι) {q : ι → E.sections → M → K}
    (hq : ∀ i ∈ t, Expr E a U m (q i)) : Expr E a U m (fun s y => ∑ i ∈ t, q i s y) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (zero (E := E) (a := a) (U := U) (m := m))
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hq i (Finset.mem_insert_self _ _)).add (ih fun j hj => hq j (Finset.mem_insert_of_mem hj))

theorem mono (hp : Expr E a U m p) {n : ℕ} (hm : m ≤ n) : Expr E a U n p := by
  induction hp with
  | atom hk w j => exact atom (hk.trans hm) w j
  | zero => exact zero
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ hf ih => exact ih.mul hf
  | congr _ he ih => exact ih.congr he

theorem smoothAt (hp : Expr E a U m p) (hM : Closed M) (ho : IsOpen U)
    (ha : U ⊆ chartDomain a ∩ E.patch a) (s : E.sections) {x : M} (hx : x ∈ U) :
    ContMDiffAt M.model 𝓘(ℝ, K) ∞ (p s) x := by
  let _ := smoothMul K
  induction hp with
  | atom _ w j => exact jetSmooth hM (ha hx) s w j
  | zero => exact contMDiffAt_const
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ hf ih => exact (hf x hx).mul ih
  | congr _ he ih => exact ih.congr_of_eventuallyEq ((he s).symm.eventuallyEq_of_mem (ho.mem_nhds hx))

theorem diff (hp : Expr E a U m p) (hM : Closed M) (ho : IsOpen U)
    (ha : U ⊆ chartDomain a ∩ E.patch a) (hb : U ⊆ chartDomain b) (i : Fin M.dim) :
    Expr E a U (m+1) (fun s => part b i (p s)) := by
  induction hp with
  | @atom k hk w j =>
    let r (l : Fin M.dim) (y : M) : K := ↑(part b i (extChartAt M.model a) y l)
    have hr (l : Fin M.dim) (y : M) (hy : y ∈ U) :
        ContMDiffAt M.model 𝓘(ℝ, K) ∞ (r l) y :=
      ContMDiffAt.clm_apply (contMDiffAt_const (c := (RCLike.ofRealCLM : ℝ →L[ℝ] K)))
        (ContMDiffAt.clm_apply (contMDiffAt_const (c :=
          (ContinuousLinearMap.proj l : Model M →L[ℝ] ℝ)))
          (partSmooth hM (hb hy) (chartSmooth (ha hy).1) i))
    refine (sum Finset.univ fun l _ => (atom (Nat.succ_le_succ hk) (Fin.cons l w) j).mul
      (hr l)).congr ?_
    intro s y hy
    rw [partChange hM (ha hy).1 (hb hy) (jetSmooth hM (ha hy) s w j)]
    apply Finset.sum_congr rfl
    intro l _
    rw [jetSucc hM (ha hy), Fin.cons_zero, Fin.tail_cons, RCLike.real_smul_eq_coe_mul]
  | zero =>
    apply zero.congr
    intro s y _
    simp [part, Function.comp_def]
  | @add p q hp hq ih ih' =>
    apply (ih.add ih').congr
    intro s y hy
    have dp := (inChart hM (hb hy) (hp.smoothAt hM ho ha s hy)).differentiableAt (by simp)
    have dq := (inChart hM (hb hy) (hq.smoothAt hM ho ha s hy)).differentiableAt (by simp)
    unfold part
    exact (congrArg (fun L : Model M →L[ℝ] K => L (Pi.single i 1))
      (dp.hasFDerivAt.add dq.hasFDerivAt).fderiv).symm
  | @mul p hp f hf ih =>
    refine ((ih.mul hf).add ((hp.mono (Nat.le_succ m)).mul
      (fun y hy => partSmooth hM (hb hy) (hf y hy) i))).congr ?_
    intro s y hy
    have dp := (inChart hM (hb hy) (hp.smoothAt hM ho ha s hy)).differentiableAt (by simp)
    have df := (inChart hM (hb hy) (hf y hy)).differentiableAt (by simp)
    have he := congrArg (fun L : Model M →L[ℝ] K => L (Pi.single i 1))
      (df.hasFDerivAt.mul dp.hasFDerivAt).fderiv
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Function.comp_apply, (extChartAt M.model b).left_inv (hb hy)] at he
    dsimp only
    rw [mul_comm (part b i f y)]
    exact he.symm
  | @congr p q hp he ih =>
    apply ih.congr
    intro s y hy
    have ht := ((he s).eventuallyEq_of_mem (ho.mem_nhds hy)).comp_tendsto
      (symmTendsto hM (hb hy))
    unfold part
    rw [ht.fderiv_eq]

theorem coordinates (ha : U ⊆ chartDomain a) (j : Fin E.rank) :
    Expr E a U 0 (fun s y => E.coord a y (s.val y) j) := by
  refine (atom le_rfl Fin.elim0 j).congr ?_
  exact fun s _ hy => jetZero (ha hy) s _ j

theorem transition (ho : IsOpen U) {c : M} (hb : U ⊆ F.patch b) (hc : U ⊆ F.patch c)
    (T : E.sections → F.sections)
    (ht : ∀ j, Expr E a U m (fun s y => F.coord b y ((T s).val y) j)) (i : Fin F.rank) :
    Expr E a U m (fun s y => F.coord c y ((T s).val y) i) := by
  let d := fun (j : Fin F.rank) (y : M) =>
    F.coord c y ((F.coord b y).symm (Pi.single j 1)) i
  have hd (j : Fin F.rank) (y : M) (hy : y ∈ U) :
      ContMDiffAt M.model 𝓘(ℝ, K) ∞ (d j) y :=
    ((F.transition c b (Pi.single j 1) i).mono (show U ⊆ F.patch c ∩ F.patch b from
      fun _ h => ⟨hc h,hb h⟩) y hy).contMDiffAt (ho.mem_nhds hy)
  refine (sum Finset.univ fun j _ => (ht j).mul (hd j)).congr ?_
  intro s y _
  have he : ∑ j, F.coord b y ((T s).val y) j • (F.coord b y).symm (Pi.single j 1) =
      (T s).val y := by
    apply (F.coord b y).injective
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  dsimp only
  conv => rhs; rw [← he]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, d]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem jets (hM : Closed M) (ho : IsOpen U) (ha : U ⊆ chartDomain a ∩ E.patch a)
    (hb : U ⊆ chartDomain b ∩ F.patch b) (T : E.sections → F.sections)
    (ht : ∀ j, Expr E a U m (fun s y => F.coord b y ((T s).val y) j))
    {k : ℕ} (w : Fin k → Fin M.dim) (j : Fin F.rank) :
    Expr E a U (m+k) (fun s y => jetEntry F b y (T s) w j) := by
  induction k with
  | zero =>
    exact (ht j).congr fun s _ hy => (jetZero (hb hy).1 (T s) w j).symm
  | succ k ih =>
    refine ((ih (Fin.tail w)).diff hM ho ha (fun y hy => (hb hy).1) (w 0)).congr ?_
    exact fun s _ hy => (jetSucc hM (hb hy) (T s) w j).symm

theorem action {G : SmoothBundle M K} {n : ℕ} (hM : Closed M)
    (ho : IsOpen U) (ha : U ⊆ chartDomain a ∩ E.patch a)
    (hb : U ⊆ operatorPatch F G b) (T : E.sections → F.sections)
    (ht : ∀ j, Expr E a U m (fun s y => F.coord b y ((T s).val y) j))
    (Q : DifferentialOperator F G n) (i : Fin G.rank) :
    Expr E a U (m+n) (fun s y => G.coord b y ((Q.act (T s)).val y) i) := by
  have hc (k : ℕ) (hk : k ≤ n) (w : Fin k → Fin M.dim) (j : Fin F.rank) (y : M)
      (hy : y ∈ U) : ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun z => Q.coeff b z k w i j) y :=
    (ContMDiffOn.mono (Q.smooth b k hk w i j) hb y hy).contMDiffAt (ho.mem_nhds hy)
  refine (sum (Finset.range (n+1)) fun k hk => sum Finset.univ fun w _ =>
    sum Finset.univ fun j _ => ((jets hM ho ha (fun _ h => (hb h).1) T ht w j).mono
      (Nat.add_le_add_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) m)).mul
        (hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) w j)).congr ?_
  exact fun s y hy => (Q.formula b y (hb hy) (T s) i).symm

end Expr

def triplePatch (E F G : SmoothBundle M K) (b : M) :=
  operatorPatch E F b ∩ G.patch b

theorem exprComp {G : SmoothBundle M K} {n : ℕ} (hM : Closed M)
    (P : DifferentialOperator E F m) (Q : DifferentialOperator F G n)
    (a b : M) (i : Fin G.rank) :
    Expr E a (operatorPatch E G a ∩ triplePatch E F G b) (m+n)
      (fun s y => G.coord a y ((Q.act (P.act s)).val y) i) := by
  let U := operatorPatch E G a ∩ triplePatch E F G b
  have ho : IsOpen U := (((isOpen_extChartAt_source a).inter (E.opened a)).inter
    (G.opened a)).inter ((((isOpen_extChartAt_source b).inter (E.opened b)).inter
    (F.opened b)).inter (G.opened b))
  have ha : U ⊆ chartDomain a ∩ E.patch a := fun _ h => h.1.1
  have hb : U ⊆ operatorPatch E F b := fun _ h => h.2.1
  have hg : U ⊆ operatorPatch F G b := fun _ h => ⟨⟨h.2.1.1.1,h.2.1.2⟩,h.2.2⟩
  have hin := Expr.transition (a := a) (m := 0) ho (fun _ h => (ha h).2)
    (fun _ h => (hb h).1.2) (fun s : E.sections => s)
    (Expr.coordinates (fun _ h => (ha h).1))
  have hmid := Expr.action hM ho ha hb id hin P
  rw [Nat.zero_add] at hmid
  exact Expr.transition ho (fun _ h => (hg h).2) (fun _ h => h.1.2)
    (fun s => Q.act (P.act s)) (Expr.action hM ho ha hg P.act hmid Q) i

abbrev Coeff (E : SmoothBundle M K) :=
  M → (k : ℕ) → (Fin k → Fin M.dim) → Fin E.rank → K

def expansion (a : M) (m : ℕ) (c : Coeff E) (s : E.sections) (y : M) :=
  ∑ k ∈ Finset.range (m+1), ∑ w : Fin k → Fin M.dim, ∑ j, c y k w j * jetEntry E a y s w j

theorem Expr.coefficients {a : M} {U : Set M} {p : E.sections → M → K}
    (hp : Expr E a U m p) :
    ∃ c : Coeff E, (∀ k w j x, x ∈ U →
      ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun y => c y k w j) x) ∧
      ∀ s y, y ∈ U → p s y = expansion a m c s y := by
  classical
  let _ := smoothMul K
  induction hp with
  | @atom k hk w j =>
    let c : Coeff E := fun _ l v i =>
      if (⟨l,v⟩ : Σ l : ℕ, Fin l → Fin M.dim) = ⟨k,w⟩ ∧ i = j then 1 else 0
    refine ⟨c,fun _ _ _ _ _ => contMDiffAt_const, ?_⟩
    intro s y _
    unfold expansion
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
    · simp [c, ite_and]
    · intro l _ hl
      simp [c, hl]
  | zero =>
    exact ⟨fun _ _ _ _ => 0, fun _ _ _ _ _ => contMDiffAt_const, by simp [expansion]⟩
  | add _ _ ih ih' =>
    obtain ⟨c,hc,he⟩ := ih
    obtain ⟨d,hd,hf⟩ := ih'
    refine ⟨fun y k w j => c y k w j + d y k w j,
      fun k w j x hx => (hc k w j x hx).add (hd k w j x hx), ?_⟩
    intro s y hy
    simp only [he s y hy, hf s y hy, expansion, add_mul, Finset.sum_add_distrib]
  | @mul p hp f hf ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨fun y k w j => f y * c y k w j,
      fun k w j x hx => (hf x hx).mul (hc k w j x hx), ?_⟩
    intro s y hy
    simp only [he s y hy, expansion, Finset.mul_sum, mul_assoc]
  | congr _ he ih =>
    obtain ⟨c,hc,hc'⟩ := ih
    exact ⟨c,hc,fun s y hy => (he s hy).symm.trans (hc' s y hy)⟩

theorem expansion_sum (a : M) (m : ℕ) {ι : Type} (t : Finset ι) (r : ι → ℝ)
    (c : ι → Coeff E) (s : E.sections) (x : M) :
    expansion a m (fun y k w j => ∑ i ∈ t, r i • c i y k w j) s x =
      ∑ i ∈ t, r i • expansion a m (c i) s x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [expansion]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    simp only [expansion, add_mul, Finset.sum_add_distrib,
      smul_mul_assoc, Finset.smul_sum]

theorem glueExpansion {a : M} {U : Set M} {p : E.sections → M → K}
    {W : M → Set M} (ρ : SmoothPartitionOfUnity M M.model M Set.univ)
    (hρ : ρ.IsSubordinate W) (hp : ∀ b, Expr E a (U ∩ W b) m p) :
    ∃ c : Coeff E, (∀ k w j, ScalarOn M U (fun y => c y k w j)) ∧
      ∀ s y, y ∈ U → p s y = expansion a m c s y := by
  choose c hc he using fun b => (hp b).coefficients
  let d : Coeff E := fun y k w j => ∑ᶠ b, ρ b y • c b y k w j
  refine ⟨d, ?_, ?_⟩
  · intro k w j y hy
    exact (ρ.contMDiffAt_finsum (g := fun b z => c b z k w j) (n := ⊤)
      (fun b hb => hc b k w j y ⟨hy,hρ b hb⟩)).contMDiffWithinAt
  · intro s y hy
    let r := fun b => ρ b y
    have hd (k : ℕ) (w : Fin k → Fin M.dim) (j : Fin E.rank) :
        d y k w j = ∑ b ∈ ρ.finsupport y, r b • c b y k w j :=
      (ρ.sum_finsupport_smul_eq_finsum y (fun b z => c b z k w j)).symm
    have H : expansion a m d s y =
        expansion a m (fun z k w j => ∑ b ∈ ρ.finsupport y, r b • c b z k w j) s y := by
      simp only [expansion, hd]
    rw [H, expansion_sum]
    calc
      p s y = (∑ b ∈ ρ.finsupport y, ρ b y) • p s y := by
        rw [ρ.sum_finsupport y (Set.mem_univ y), one_smul]
      _ = _ := by
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro b hb
        have hby : y ∈ Function.support (ρ b) := (ρ.mem_finsupport y).mp hb
        rw [he b s y ⟨hy,hρ b (subset_tsupport _ hby)⟩]

theorem operatorOfExpressions (hM : Closed M) (T : E.sections →ₗ[K] F.sections)
    (W : M → Set M) (ho : ∀ b, IsOpen (W b)) (hc : ∀ b, b ∈ W b)
    (ht : ∀ a b i, Expr E a (operatorPatch E F a ∩ W b) m
      (fun s y => F.coord a y ((T s).val y) i)) :
    ∃ R : DifferentialOperator E F m, R.act = T := by
  let _ : CompactSpace M := hM.1
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ W ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hc x⟩)
  choose c hcs hce using fun a i => glueExpansion ρ hρ (fun b => ht a b i)
  exact ⟨{ act := T
           coeff := fun a y k w i j => c a i y k w j
           smooth := fun a k _ w i j => hcs a i k w j
           formula := fun a x hx s i => hce a i s x hx }, rfl⟩

theorem composition : Specs.IndexGeometry.GEO12.SymbolRules.composition := by
  intro M hM K inst E F G m n P Q
  obtain ⟨R,hr⟩ := operatorOfExpressions hM (Q.act.comp P.act) (triplePatch E F G)
    (fun b => (((isOpen_extChartAt_source b).inter (E.opened b)).inter
      (F.opened b)).inter (G.opened b))
    (fun b => ⟨⟨⟨mem_extChartAt_source b,E.covers b⟩,F.covers b⟩,G.covers b⟩)
    (exprComp hM P Q)
  exact ⟨R,hr,symbol_product hM P Q R hr⟩

open MeasureTheory
section Parts
variable {a : M} {S : Set M} {f q : M → K}

/-- A local coefficient that vanishes off S within the chart. Its values
outside the chart are immaterial, even after taking partial derivatives. -/
structure SupportedIn (a : M) (S : Set M) (q : M → K) : Prop where
  compact : IsCompact S
  inside : S ⊆ chartDomain a
  smooth : ∀ x ∈ S, ContMDiffAt M.model 𝓘(ℝ, K) ∞ q x
  vanishes : ∀ x ∈ chartDomain a, x ∉ S → q x = 0

def chartLift (a : M) (q : M → K) : Model M → K :=
  let e := extChartAt M.model a
  e.target.indicator (q ∘ e.symm)

def raw (a : M) (q : M → K) : K := ∫ y, chartLift a q y

theorem liftGerm (hM : Closed M) (q : M → K) {x : M} (hx : x ∈ chartDomain a) :
    chartLift a q =ᶠ[𝓝 (extChartAt M.model a x)] q ∘ (extChartAt M.model a).symm := by
  filter_upwards [chartTarget hM hx] with y hy using Set.indicator_of_mem hy _

theorem liftAt (q : M → K) {x : M} (hx : x ∈ chartDomain a) :
    chartLift a q (extChartAt M.model a x) = q x := by
  unfold chartLift
  rw [Set.indicator_of_mem ((extChartAt M.model a).map_source hx), Function.comp_apply,
    (extChartAt M.model a).left_inv hx]

theorem SupportedIn.liftSupport (hq : SupportedIn a S q) :
    tsupport (chartLift a q) ⊆ extChartAt M.model a '' S := by
  let e := extChartAt M.model a
  apply closure_minimal _ (hq.compact.image_of_continuousOn
    ((continuousOn_extChartAt a).mono hq.inside)).isClosed
  intro y hy
  change e.target.indicator (q ∘ e.symm) y ≠ 0 at hy
  by_cases h : y ∈ e.target
  · refine ⟨e.symm y, ?_, e.right_inv h⟩
    by_contra hn
    exact hy ((Set.indicator_of_mem h _).trans (hq.vanishes _ (e.map_target h) hn))
  · exact False.elim (hy (Set.indicator_of_notMem h _))

theorem SupportedIn.liftContDiff (hq : SupportedIn a S q) (hM : Closed M) :
    ContDiff ℝ ∞ (chartLift a q) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport (chartLift a q)
  · obtain ⟨x,hx,rfl⟩ := hq.liftSupport hy
    exact (inChart hM (hq.inside hx) (hq.smooth x hx)).congr_of_eventuallyEq
      (liftGerm hM q (hq.inside hx))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)

theorem SupportedIn.integrable (hq : SupportedIn a S q) (hM : Closed M) :
    Integrable (chartLift a q) := by
  apply (hq.liftContDiff hM).continuous.integrable_of_hasCompactSupport
  exact (hq.compact.image_of_continuousOn
    ((continuousOn_extChartAt a).mono hq.inside)).of_isClosed_subset
      (isClosed_tsupport _) hq.liftSupport

theorem SupportedIn.mul (hq : SupportedIn a S q)
    (hf : ∀ x ∈ S, ContMDiffAt M.model 𝓘(ℝ, K) ∞ f x) :
    SupportedIn a S (fun y => q y * f y) := by
  let _ := smoothMul K
  exact ⟨hq.compact, hq.inside, fun x hx => (hq.smooth x hx).mul (hf x hx),
    fun x hx hn => by rw [hq.vanishes x hx hn, zero_mul]⟩

theorem SupportedIn.derivative (hq : SupportedIn a S q) (hM : Closed M) (i : Fin M.dim) :
    SupportedIn a S (part a i q) := by
  refine ⟨hq.compact, hq.inside, fun x hx => partSmooth hM (hq.inside hx) (hq.smooth x hx) i, ?_⟩
  intro x hx hn
  have he : q =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [extChartAt_source_mem_nhds' hx, hq.compact.isClosed.isOpen_compl.mem_nhds hn]
      with y hy hy' using hq.vanishes y hy hy'
  unfold part
  rw [(he.comp_tendsto (symmTendsto hM hx)).fderiv_eq]
  simp [Function.comp_def]

theorem SupportedIn.liftDerivative (hq : SupportedIn a S q) (hM : Closed M) (i : Fin M.dim) :
    chartLift a (part a i q) = fun y => fderiv ℝ (chartLift a q) y (Pi.single i 1) := by
  funext y
  let e := extChartAt M.model a
  by_cases hy : y ∈ e.target
  · obtain ⟨x,hx,rfl⟩ : ∃ x ∈ chartDomain a, extChartAt M.model a x = y :=
      ⟨_,e.map_target hy,e.right_inv hy⟩
    rw [liftAt _ hx, (liftGerm hM q hx).fderiv_eq]
    rfl
  · have hn : y ∉ tsupport (chartLift a q) := by
      intro h
      obtain ⟨x,hx,rfl⟩ := hq.liftSupport h
      exact hy (e.map_source (hq.inside hx))
    rw [fderiv_of_notMem_tsupport ℝ hn]
    exact Set.indicator_of_notMem hy _

theorem SupportedIn.rawDerivativeZero (hq : SupportedIn a S q) (hM : Closed M) (i : Fin M.dim) :
    raw a (part a i q) = 0 := by
  let v : Model M := Pi.single i 1
  have hd : Integrable (fun y => fderiv ℝ (chartLift a q) y v) := by
    rw [← hq.liftDerivative hM i]
    exact (hq.derivative hM i).integrable hM
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := v) (f := fun _ => (1 : K)) (g := chartLift a q)
    (by simp) (by simpa using hd) (by simpa using hq.integrable hM)
    (fun _ _ => differentiableAt_const _) (fun _ _ =>
      (hq.liftContDiff hM).differentiable (by simp) _)
  unfold raw
  rw [hq.liftDerivative hM i]
  simpa [v] using h

theorem SupportedIn.parts (hq : SupportedIn a S q) (hM : Closed M) (i : Fin M.dim)
    (hf : ∀ x ∈ S, ContMDiffAt M.model 𝓘(ℝ, K) ∞ f x) :
    raw a (fun y => q y * part a i f y) = -raw a (fun y => part a i q y * f y) := by
  have hd := hq.derivative hM i
  have h1 := hq.mul (fun x hx => partSmooth hM (hq.inside hx) (hf x hx) i)
  have h2 := hd.mul hf
  have he : chartLift a (part a i (fun y => q y * f y)) =
      fun y => chartLift a (fun z => q z * part a i f z) y +
        chartLift a (fun z => part a i q z * f z) y := by
    funext y
    let e := extChartAt M.model a
    by_cases hy : y ∈ e.target
    · obtain ⟨x,hx,rfl⟩ : ∃ x ∈ chartDomain a, extChartAt M.model a x = y :=
        ⟨_,e.map_target hy,e.right_inv hy⟩
      rw [liftAt _ hx, liftAt _ hx, liftAt _ hx]
      by_cases hs : x ∈ S
      · have dq := (inChart hM hx (hq.smooth x hs)).differentiableAt (by simp)
        have df := (inChart hM hx (hf x hs)).differentiableAt (by simp)
        have hm := congrArg (fun L : Model M →L[ℝ] K => L (Pi.single i 1))
          (dq.hasFDerivAt.mul df.hasFDerivAt).fderiv
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
          Function.comp_apply, (extChartAt M.model a).left_inv hx] at hm
        rw [mul_comm (part a i q x)]
        exact hm
      · exact (((hq.mul hf).derivative hM i).vanishes x hx hs).trans
          (by rw [hq.vanishes x hx hs, hd.vanishes x hx hs, zero_mul, zero_mul, zero_add])
    · unfold chartLift
      change y ∉ (extChartAt M.model a).target at hy
      simp only [Set.indicator_of_notMem hy, zero_add]
  have hz := (hq.mul hf).rawDerivativeZero hM i
  unfold raw at *
  rw [he, integral_add (h1.integrable hM) (h2.integrable hM)] at hz
  exact eq_neg_of_add_eq_zero_left hz

def transposeWord (a : M) : {k : ℕ} → (Fin k → Fin M.dim) → (M → K) → M → K
  | 0, _, q => q
  | _k+1, w, q => transposeWord a (Fin.tail w) (part a (w 0) q)

theorem SupportedIn.word (hq : SupportedIn a S q) (hM : Closed M) {k : ℕ}
    (w : Fin k → Fin M.dim) : SupportedIn a S (transposeWord a w q) := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih => exact ih (hq.derivative hM (w 0)) (Fin.tail w)

theorem raw_congr (he : Set.EqOn f q (chartDomain a)) : raw a f = raw a q := by
  unfold raw chartLift
  congr 1
  exact Set.indicator_congr fun y hy => he ((extChartAt M.model a).map_target hy)

theorem SupportedIn.jetParts (hq : SupportedIn a S q) (hM : Closed M)
    (hs : S ⊆ E.patch a) (s : E.sections) {k : ℕ} (w : Fin k → Fin M.dim)
    (j : Fin E.rank) :
    raw a (fun y => q y * jetEntry E a y s w j) =
      (-1 : K)^k * raw a (fun y => transposeWord a w q y * E.coord a y (s.val y) j) := by
  induction k generalizing q with
  | zero =>
    rw [pow_zero, one_mul]
    apply raw_congr
    intro y hy
    dsimp only [transposeWord]
    rw [jetZero hy]
  | succ k ih =>
    have hf := fun y (hy : y ∈ S) =>
      jetSmooth hM ⟨hq.inside hy,hs hy⟩ s (Fin.tail w) j
    rw [raw_congr (f := fun y => q y * jetEntry E a y s w j)
      (q := fun y => q y * part a (w 0) (fun z => jetEntry E a z s (Fin.tail w) j) y) ?_,
      hq.parts hM (w 0) hf, ih (hq.derivative hM (w 0)) (Fin.tail w)]
    · rw [transposeWord, pow_succ]
      ring
    · intro y hy
      dsimp only
      by_cases h : y ∈ S
      · rw [jetSucc hM ⟨hy,hs h⟩]
      · rw [hq.vanishes y hy h, zero_mul, zero_mul]

end Parts
theorem chartTargetOpen (hM : Closed M) (a : M) : IsOpen (extChartAt M.model a).target := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [← (extChartAt M.model a).right_inv hy]
  exact chartTarget hM ((extChartAt M.model a).map_target hy)

def densityAt (ρ : PositiveDensity M) (a x : M) := ρ.value x (chartBasis a x)

theorem densitySmooth (ρ : PositiveDensity M) (a : M) :
    ScalarOn M (chartDomain a) (densityAt ρ a) :=
  ρ.smooth _ (isOpen_extChartAt_source a) _ (chartFrame a)

theorem chartIntegral_eq_raw (hM : Closed M) (ρ : PositiveDensity M) (a : M) (f : M → K) :
    chartIntegral ρ a f = raw a (fun y => (densityAt ρ a y : K) * f y) := by
  unfold chartIntegral raw chartLift
  rw [integral_indicator (chartTargetOpen hM a).measurableSet]
  simp only [Function.comp_def, densityAt, RCLike.real_smul_eq_coe_mul]

theorem raw_sum {ι : Type} (hM : Closed M) {a : M} (r : Finset ι) {p : ι → M → K}
    (hp : ∀ i ∈ r, SupportedIn a S (p i)) :
    raw a (fun y => ∑ i ∈ r, p i y) = ∑ i ∈ r, raw a (p i) := by
  have he : chartLift a (fun y => ∑ i ∈ r, p i y) =
      fun z => ∑ i ∈ r, chartLift a (p i) z := by
    funext z
    unfold chartLift
    by_cases hz : z ∈ (extChartAt M.model a).target <;>
      simp only [Set.indicator, hz, Function.comp_apply, ite_true, ite_false,
        Finset.sum_const_zero]
  unfold raw
  rw [he, integral_finsetSum _ (fun i hi => (hp i hi).integrable hM)]

theorem SupportedIn.sum {ι : Type} {a : M} (r : Finset ι) {p : ι → M → K}
    (hc : IsCompact S) (hs : S ⊆ chartDomain a) (hp : ∀ i ∈ r, SupportedIn a S (p i)) :
    SupportedIn a S (fun y => ∑ i ∈ r, p i y) :=
  ⟨hc,hs,fun x hx => contMDiffAt_finsetSum (fun i hi => (hp i hi).smooth x hx),
    fun x hx hn => Finset.sum_eq_zero fun i hi => (hp i hi).vanishes x hx hn⟩

def frameVector (E : SmoothBundle M K) (a : M) (i : Fin E.rank) (x : M) :=
  (E.coord a x).symm (Pi.single i 1)

theorem metricExpansion (g : F.Metric) (a x : M) (u v : F.fiber x) :
    g.h x u v = ∑ i, F.coord a x u i * g.h x (frameVector F a i x) v := by
  let L : F.fiber x →ₗ[K] K :=
    { toFun := fun t => g.h x t v
      map_add' := fun t r => g.add x t r v
      map_smul' := fun c t => g.linear x c t v }
  have he : ∑ i, F.coord a x u i • frameVector F a i x = u := by
    apply (F.coord a x).injective
    simp only [frameVector, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  have ht := congrArg L he.symm
  rw [map_sum] at ht
  simp only [map_smul, smul_eq_mul] at ht
  exact ht

theorem metricZero (g : F.Metric) (x : M) (v : F.fiber x) : g.h x v 0 = 0 := by
  have hz := g.linear x (0 : K) v v
  rw [zero_smul, zero_mul] at hz
  rw [g.hermitian x 0 v, hz, star_zero]

def weightedCoeff (ρ : PositiveDensity M) (g : F.Metric) (P : DifferentialOperator E F m)
    (a : M) (t : F.sections) (k : ℕ) (w : Fin k → Fin M.dim) (j : Fin E.rank) (x : M) : K :=
  (densityAt ρ a x : K) * ∑ i, P.coeff a x k w i j * g.h x (frameVector F a i x) (t.val x)

theorem weightedSupported (ρ : PositiveDensity M) (g : F.Metric)
    (P : DifferentialOperator E F m) (a : M) (t : F.sections)
    (hc : IsCompact (sectionSupport t)) (ht : sectionSupport t ⊆ operatorPatch E F a)
    (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin M.dim) (j : Fin E.rank) :
    SupportedIn a (sectionSupport t) (weightedCoeff ρ g P a t k w j) := by
  let _ := smoothMul K
  refine ⟨hc,fun _ hx => (ht hx).1.1, ?_, ?_⟩
  · intro x hx
    have hρ := (densitySmooth ρ a x (ht hx).1.1).contMDiffAt
      (extChartAt_source_mem_nhds' (ht hx).1.1)
    have hd : ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun y => (densityAt ρ a y : K)) x :=
      ContMDiffAt.clm_apply (contMDiffAt_const (c := (RCLike.ofRealCLM : ℝ →L[ℝ] K))) hρ
    unfold weightedCoeff
    apply hd.mul
    apply contMDiffAt_finsetSum
    intro i _
    have ho : IsOpen (operatorPatch E F a) :=
      ((isOpen_extChartAt_source a).inter (E.opened a)).inter (F.opened a)
    have hb : F.SectionOn (F.patch a) (frameVector F a i) := by
      intro b l
      rw [Set.inter_comm]
      exact F.transition b a _ l
    have hs : F.SectionOn (F.patch a) t.val := by
      intro b l
      exact ContMDiffOn.mono (t.property b l) fun _ h => ⟨Set.mem_univ _,h.2⟩
    exact ((P.smooth a k hk w i j x (ht hx)).contMDiffAt (ho.mem_nhds (ht hx))).mul
      ((g.smooth _ (F.opened a) _ _ hb hs x (ht hx).2).contMDiffAt
        ((F.opened a).mem_nhds (ht hx).2))
  · intro x _ hn
    have hz : t.val x = 0 := by
      by_contra h
      exact hn (subset_closure h)
    simp [weightedCoeff, hz, metricZero]

theorem weightedExpansion (ρ : PositiveDensity M) (g : F.Metric)
    (P : DifferentialOperator E F m) (a : M) (s : E.sections) (t : F.sections)
    (ht : sectionSupport t ⊆ operatorPatch E F a) (x : M) :
    (densityAt ρ a x : K) * g.h x ((P.act s).val x) (t.val x) =
      ∑ k ∈ Finset.range (m+1), ∑ w : Fin k → Fin M.dim, ∑ j,
        weightedCoeff ρ g P a t k w j x * jetEntry E a x s w j := by
  by_cases hz : t.val x = 0
  · simp [weightedCoeff, hz, metricZero]
  have hx := ht (show x ∈ sectionSupport t from subset_closure hz)
  rw [metricExpansion g a]
  simp only [P.formula a x hx, weightedCoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem raw_const_mul (a : M) (z : K) (f : M → K) :
    raw a (fun y => z * f y) = z * raw a f := by
  unfold raw
  rw [← integral_const_mul]
  congr 1
  funext y
  unfold chartLift
  by_cases hy : y ∈ (extChartAt M.model a).target <;>
    simp only [Set.indicator, hy, Function.comp_apply, ite_true, ite_false, mul_zero]

theorem raw_nested (hM : Closed M) (a : M) {S : Set M}
    (hc : IsCompact S) (hs : S ⊆ chartDomain a)
    (m r : ℕ) (f : (k : ℕ) → (Fin k → Fin M.dim) → Fin r → M → K)
    (hf : ∀ k, k ≤ m → ∀ w j, SupportedIn a S (f k w j)) :
    raw a (fun y => ∑ k ∈ Finset.range (m+1), ∑ w : Fin k → Fin M.dim, ∑ j, f k w j y) =
      ∑ k ∈ Finset.range (m+1), ∑ w : Fin k → Fin M.dim, ∑ j, raw a (f k w j) := by
  have h₁ (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin M.dim) :=
    SupportedIn.sum Finset.univ hc hs (fun j _ => hf k hk w j)
  have h₂ (k : ℕ) (hk : k ∈ Finset.range (m+1)) :=
    SupportedIn.sum Finset.univ hc hs (fun w _ => h₁ k (Nat.le_of_lt_succ
      (Finset.mem_range.mp hk)) w)
  rw [raw_sum hM _ h₂]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [raw_sum hM _ (fun w _ => h₁ k hk' w)]
  exact Finset.sum_congr rfl fun w _ => raw_sum hM _ (fun j _ => hf k hk' w j)

def transposeCoeff (ρ : PositiveDensity M) (g : F.Metric)
    (P : DifferentialOperator E F m) (a : M) (t : F.sections) (j : Fin E.rank) (x : M) :=
  ∑ k ∈ Finset.range (m+1), ∑ w : Fin k → Fin M.dim,
    (-1 : K)^k * transposeWord a w (weightedCoeff ρ g P a t k w j) x

/-- Chartwise transpose before raising the remaining index with the input
metric. Only the second test section needs to be supported in this frame. -/
theorem localTranspose (hM : Closed M) (ρ : PositiveDensity M) (g : F.Metric)
    (P : DifferentialOperator E F m) (a : M) (s : E.sections) (t : F.sections)
    (hc : IsCompact (sectionSupport t)) (ht : sectionSupport t ⊆ operatorPatch E F a) :
    chartIntegral ρ a (fun x => g.h x ((P.act s).val x) (t.val x)) =
      raw a (fun y => ∑ j, transposeCoeff ρ g P a t j y * E.coord a y (s.val y) j) := by
  let A := weightedCoeff ρ g P a t
  let L := fun k (w : Fin k → Fin M.dim) (j : Fin E.rank) (y : M) =>
    A k w j y * jetEntry E a y s w j
  let R := fun k (w : Fin k → Fin M.dim) (j : Fin E.rank) (y : M) =>
    (-1 : K)^k * (transposeWord a w (A k w j) y * E.coord a y (s.val y) j)
  have hL (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin M.dim) (j : Fin E.rank) :
      SupportedIn a (sectionSupport t) (L k w j) :=
    (weightedSupported ρ g P a t hc ht k hk w j).mul (fun _ hy =>
      jetSmooth hM (ht hy).1 s w j)
  have hR (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin M.dim) (j : Fin E.rank) :
      SupportedIn a (sectionSupport t) (R k w j) := by
    let _ := smoothMul K
    have hr := ((weightedSupported ρ g P a t hc ht k hk w j).word hM w).mul
      (fun _ hy => coordSmooth s (ht hy).1.2 j)
    refine ⟨hc, hr.inside, fun y hy => contMDiffAt_const.mul (hr.smooth y hy), ?_⟩
    intro y hy hn
    exact (congrArg ((-1 : K)^k * ·) (hr.vanishes y hy hn)).trans (mul_zero _)
  have hright : (fun y => ∑ j, transposeCoeff ρ g P a t j y * E.coord a y (s.val y) j) =
      (fun y => ∑ k ∈ Finset.range (m+1), ∑ w : Fin k → Fin M.dim, ∑ j, R k w j y) := by
    funext y
    simp only [transposeCoeff, Finset.sum_mul, mul_assoc, R, A]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [chartIntegral_eq_raw hM, hright, raw_nested hM a hc (fun _ h => (ht h).1.1) m _ R hR]
  simp_rw [weightedExpansion ρ g P a s t ht]
  rw [raw_nested hM a hc (fun _ h => (ht h).1.1) m _ L hL]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun j _ => ?_
  unfold R L A
  rw [raw_const_mul]
  exact (weightedSupported ρ g P a t hc ht k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    w j).jetParts hM (fun _ h => (ht h).1.2) s w j

section Detection
variable {a x : M} {f : M → K}

theorem smoothStar (hf : ContMDiffAt M.model 𝓘(ℝ, K) ∞ f x) :
    ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun y => star (f y)) x :=
  ContMDiffAt.clm_apply (contMDiffAt_const
    (c := (RCLike.conjCLE : K ≃L[ℝ] K).toContinuousLinearMap)) hf

theorem bumpSection (E : SmoothBundle M K) (a x : M) (j : Fin E.rank)
    (b : SmoothBumpFunction M.model x) (hb : tsupport b ⊆ E.patch a)
    (hf : ∀ y ∈ tsupport b, ContMDiffAt M.model 𝓘(ℝ, K) ∞ f y) :
    ∃ s : E.sections, sectionSupport s ⊆ tsupport b ∧
      ∀ y, s.val y = ((b y : K) * f y) • frameVector E a j y := by
  let _ := smoothMul K
  let s : ∀ y, E.fiber y := fun y => ((b y : K) * f y) • frameVector E a j y
  have hs : E.SectionOn Set.univ s := by
    intro c i y hy
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : y ∈ tsupport b
    · have ht := (E.transition c a (Pi.single j 1) i y ⟨hy.2, hb h⟩).contMDiffAt
        (((E.opened c).inter (E.opened a)).mem_nhds ⟨hy.2, hb h⟩)
      have hc : ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun z => (b z : K)) y :=
        ContMDiffAt.clm_apply (contMDiffAt_const (c := (RCLike.ofRealCLM : ℝ →L[ℝ] K))) b.contMDiffAt
      simp only [s, map_smul, Pi.smul_apply, smul_eq_mul]
      exact (hc.mul (hf y h)).mul ht
    · apply (contMDiffAt_const (c := (0 : K))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      change b z = 0 at hz
      simp [s, hz]
  refine ⟨⟨s,hs⟩, closure_minimal ?_ (isClosed_tsupport _), fun _ => rfl⟩
  intro y hy
  apply subset_tsupport
  intro hz
  change b y = 0 at hz
  exact hy (by simp [s,hz])

theorem raw_detect (hM : Closed M) (ha : x ∈ chartDomain a)
    (b : SmoothBumpFunction M.model x) (hb : tsupport b ⊆ chartDomain a)
    (hf : ∀ y ∈ tsupport b, ContMDiffAt M.model 𝓘(ℝ, K) ∞ f y)
    (hz : raw a (fun y => f y * ((b y : K) * star (f y))) = 0) : f x = 0 := by
  let _ := smoothMul K
  let p : M → K := fun y => f y * ((b y : K) * star (f y))
  have hp : SupportedIn a (tsupport b) p := by
    refine ⟨b.hasCompactSupport,hb,?_,?_⟩
    · intro y hy
      have hc : ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun z => (b z : K)) y :=
        ContMDiffAt.clm_apply (contMDiffAt_const (c := (RCLike.ofRealCLM : ℝ →L[ℝ] K))) b.contMDiffAt
      exact (hf y hy).mul (hc.mul (smoothStar (hf y hy)))
    · intro y _ hy
      simp [p, image_eq_zero_of_notMem_tsupport hy]
  have he (y : M) : RCLike.re (p y) = b y * ‖f y‖ ^ 2 := by
    unfold p
    rw [mul_left_comm, RCLike.re_ofReal_mul, RCLike.star_def, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hi := hp.integrable hM
  have hn : 0 ≤ fun z => RCLike.re (chartLift a p z) := by
    intro z
    change (0 : ℝ) ≤ RCLike.re (chartLift a p z)
    by_cases ht : z ∈ (extChartAt M.model a).target
    · unfold chartLift
      rw [Set.indicator_of_mem ht, Function.comp_apply, he]
      exact mul_nonneg b.nonneg (sq_nonneg _)
    · unfold chartLift
      rw [Set.indicator_of_notMem ht, map_zero]
  by_contra h
  have hx : RCLike.re (chartLift a p (extChartAt M.model a x)) ≠ 0 := by
    rw [liftAt _ ha, he, b.eq_one, one_mul]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  have hpos := integral_pos_of_integrable_nonneg_nonzero
    (RCLike.continuous_re.comp (hp.liftContDiff hM).continuous) hi.re hn hx
  change 0 < ∫ z, RCLike.re (chartLift a p z) at hpos
  rw [integral_re hi, show (∫ z, chartLift a p z) = 0 from hz, map_zero] at hpos
  exact lt_irrefl _ hpos

theorem SupportedIn.smoothOnChart {S : Set M} (h : SupportedIn a S f)
    (hx : x ∈ chartDomain a) : ContMDiffAt M.model 𝓘(ℝ, K) ∞ f x := by
  by_cases hs : x ∈ S
  · exact h.smooth x hs
  apply (contMDiffAt_const (c := (0 : K))).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds' hx,h.compact.isClosed.isOpen_compl.mem_nhds hs]
    with y hy hy' using h.vanishes y hy hy'

theorem raw_detect_eq (hM : Closed M) (ha : x ∈ chartDomain a) (b : SmoothBumpFunction M.model x)
    (hb : tsupport b ⊆ chartDomain a) {q : M → K}
    (hf : ∀ y ∈ tsupport b, ContMDiffAt M.model 𝓘(ℝ, K) ∞ f y)
    (hq : ∀ y ∈ tsupport b, ContMDiffAt M.model 𝓘(ℝ, K) ∞ q y)
    (he : ∀ u : M → K, (∀ y ∈ tsupport b, ContMDiffAt M.model 𝓘(ℝ, K) ∞ u y) →
      raw a (fun y => f y * ((b y : K) * u y)) =
      raw a (fun y => q y * ((b y : K) * u y))) : f x = q x := by
  let _ := smoothMul K
  let d := fun y => f y - q y
  have hd (y : M) (hy : y ∈ tsupport b) : ContMDiffAt M.model 𝓘(ℝ, K) ∞ d y := by
    simp only [d, sub_eq_add_neg, ← neg_one_mul (q _)]
    exact (hf y hy).add (contMDiffAt_const.mul (hq y hy))
  apply sub_eq_zero.mp
  apply raw_detect hM ha b hb hd
  let u := fun y => star (d y)
  have hu := fun y hy => smoothStar (hd y hy)
  let P := fun (g : M → K) (y : M) => g y * ((b y : K) * u y)
  have hi (g : M → K) (hg : ∀ y ∈ tsupport b, ContMDiffAt M.model 𝓘(ℝ, K) ∞ g y) :
      Integrable (chartLift a (P g)) := by
    apply SupportedIn.integrable (S := tsupport b) _ hM
    refine ⟨b.hasCompactSupport,hb,?_,?_⟩
    · intro y hy
      have hc : ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun z => (b z : K)) y :=
        ContMDiffAt.clm_apply (contMDiffAt_const (c := (RCLike.ofRealCLM : ℝ →L[ℝ] K))) b.contMDiffAt
      exact (hg y hy).mul (hc.mul (hu y hy))
    · intro y _ hy
      simp [P,image_eq_zero_of_notMem_tsupport hy]
  have hl : chartLift a (P d) = fun y => chartLift a (P f) y - chartLift a (P q) y := by
    funext z
    unfold chartLift
    by_cases hz : z ∈ (extChartAt M.model a).target <;>
      simp only [Set.indicator, hz, ite_true, ite_false, Function.comp_apply, P, d, sub_mul,
        sub_self]
  change (∫ z, chartLift a (P d) z) = 0
  rw [hl,integral_sub (hi f hf) (hi q hq)]
  exact sub_eq_zero.mpr (he u hu)

end Detection
theorem patchOpen (E F : SmoothBundle M K) (a : M) : IsOpen (operatorPatch E F a) :=
  ((isOpen_extChartAt_source a).inter (E.opened a)).inter (F.opened a)

theorem sectionCompact (hM : Closed M) (s : E.sections) : IsCompact (sectionSupport s) := by
  let _ : CompactSpace M := hM.1
  exact isClosed_closure.isCompact

theorem adjointLocal (hM : Closed M) {ρ : PositiveDensity M} {h : E.Metric} {g : F.Metric}
    {P : DifferentialOperator E F m} {Q : DifferentialOperator F E m}
    (hQ : FormalAdjoint ρ h g P Q) (a : M) (t : F.sections)
    (ht : sectionSupport t ⊆ operatorPatch E F a) (x : M) (hx : x ∈ operatorPatch E F a)
    (j : Fin E.rank) :
    transposeCoeff ρ g P a t j x =
      (densityAt ρ a x : K) * h.h x (frameVector E a j x) ((Q.act t).val x) := by
  let _ := smoothMul K
  obtain ⟨b,-,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    ((patchOpen E F a).mem_nhds hx)
  have hc := sectionCompact hM t
  have hb' : tsupport b ⊆ chartDomain a := fun _ hy => (hb hy).1.1
  have hbE : tsupport b ⊆ E.patch a := fun _ hy => (hb hy).1.2
  refine raw_detect_eq (f := transposeCoeff ρ g P a t j)
    (q := fun y => (densityAt ρ a y : K) * h.h y (frameVector E a j y) ((Q.act t).val y))
    hM hx.1.1 b hb' ?_ ?_ ?_
  · intro y hy
    unfold transposeCoeff
    apply contMDiffAt_finsetSum
    intro k hk
    apply contMDiffAt_finsetSum
    intro w _
    exact contMDiffAt_const.mul
      (((weightedSupported ρ g P a t hc ht k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
        w j).word hM w).smoothOnChart (hb' hy))
  · intro y hy
    have hρ := (densitySmooth ρ a y (hb' hy)).contMDiffAt
      (extChartAt_source_mem_nhds' (hb' hy))
    have hd : ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun z => (densityAt ρ a z : K)) y :=
      ContMDiffAt.clm_apply (contMDiffAt_const (c := (RCLike.ofRealCLM : ℝ →L[ℝ] K))) hρ
    have hs : E.SectionOn (E.patch a) (frameVector E a j) := by
      intro c l
      rw [Set.inter_comm]
      exact E.transition c a _ l
    have hq : E.SectionOn (E.patch a) (Q.act t).val := by
      intro c l
      exact ContMDiffOn.mono ((Q.act t).property c l) fun _ h' => ⟨Set.mem_univ _,h'.2⟩
    exact hd.mul ((h.smooth _ (E.opened a) _ _ hs hq y (hbE hy)).contMDiffAt
      ((E.opened a).mem_nhds (hbE hy)))
  · intro u hu
    obtain ⟨s,hsub,hs⟩ := bumpSection E a x j b hbE hu
    have he := hQ a s t (sectionCompact hM s) (hsub.trans hb') hc (fun _ hy => (ht hy).1.1)
    rw [localTranspose hM ρ g P a s t hc ht, chartIntegral_eq_raw hM] at he
    refine Eq.trans (raw_congr ?_) (he.trans (raw_congr ?_))
    · intro y _
      simp [hs, frameVector, Pi.single_apply]
    · intro y _
      dsimp only
      rw [hs,h.linear]
      ring

def reverseDirs (M : Manifold) : {k : ℕ} → (Fin k → Fin M.dim) → Fin k → Model M
  | 0, _ => Fin.elim0
  | _+1, w => Fin.snoc (reverseDirs M (Fin.tail w)) (Pi.single (w 0) 1)

theorem reverseDirs_prod (L : Model M →L[ℝ] K) {k : ℕ} (w : Fin k → Fin M.dim) :
    ∏ l, L (reverseDirs M w l) = ∏ l, L (Pi.single (w l) 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ (fun l => L (Pi.single (w l) 1))]
    simp only [reverseDirs, Fin.snoc_castSucc, Fin.snoc_last, ih, Fin.tail]
    exact mul_comm _ _

theorem transposeWord_value (hM : Closed M) {a x : M} (ha : x ∈ chartDomain a)
    (q : M → K) (hq : ContMDiffAt M.model 𝓘(ℝ, K) ∞ q x)
    {k : ℕ} (w : Fin k → Fin M.dim) :
    let e := extChartAt M.model a
    transposeWord a w q x =
      iteratedFDeriv ℝ k (q ∘ e.symm) (e x) (reverseDirs M w) := by
  let e := extChartAt M.model a
  induction k generalizing q with
  | zero =>
    simp only [transposeWord, iteratedFDeriv_zero_apply, Function.comp_apply,
      (extChartAt M.model a).left_inv ha]
  | succ k ih =>
    let L := ContinuousLinearMap.apply ℝ K (Pi.single (w 0) (1 : ℝ) : Model M)
    have he : part a (w 0) q ∘ e.symm =ᶠ[𝓝 (e x)] L ∘ fderiv ℝ (q ∘ e.symm) := by
      filter_upwards [chartTarget hM ha] with y hy
      change fderiv ℝ (q ∘ e.symm) (e (e.symm y)) _ = _
      rw [e.right_inv hy]
      rfl
    have hd := L.iteratedFDeriv_comp_left
      ((inChart hM ha hq).fderiv_right (m := ∞) (by simp)) (i := k) (by simp)
    dsimp only
    rw [transposeWord, ih _ (partSmooth hM ha hq _), (he.iteratedFDeriv ℝ k).eq_of_nhds,
      hd, iteratedFDeriv_succ_apply_right, reverseDirs, Fin.init_snoc, Fin.snoc_last]
    rfl

theorem transposeWord_test (hM : Closed M) (x : M) (ξ : Cotangent M x)
    (q d : M → K) (hq : ContMDiffAt M.model 𝓘(ℝ, K) ∞ q x)
    (hd : ContMDiffAt M.model 𝓘(ℝ, K) ∞ d x)
    (he : q =ᶠ[𝓝 x] fun y => phase K x ξ y ^ m * d y)
    {k : ℕ} (hk : k ≤ m) (w : Fin k → Fin M.dim) :
    complexify K (transposeWord x w q x) =
      if k = m then (m.factorial : ℂ) * complexify K (d x) *
        ∏ l, (ξ (chartBasis x x (w l)) : ℂ) else 0 := by
  let e := extChartAt M.model x
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  have hf := inChart hM hx (phaseSmooth K x ξ).self_of_nhds
  have hz : (phase K x ξ ∘ e.symm) (e x) = 0 := by
    rw [Function.comp_apply,e.left_inv hx]
    simp [phase]
    exact map_zero ξ
  have H := testJet hf (inChart hM hx hd) hz hk (reverseDirs M w)
  rw [transposeWord_value hM hx q hq, ((he.comp_tendsto (symmTendsto hM hx)).iteratedFDeriv
    ℝ k).eq_of_nhds]
  change complexify K (iteratedFDeriv ℝ k
    (fun y => (phase K x ξ ∘ e.symm) y ^ m * (d ∘ e.symm) y) (e x) _) = _
  rw [H, reverseDirs_prod]
  split
  · rw [map_mul,map_mul,map_natCast,map_prod,Function.comp_apply,e.left_inv hx]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun l _ => phaseDerivative K hM hx ξ (w l))
  · exact map_zero _

theorem adjointTests (hM : Closed M) (E F : SmoothBundle M K)
    (x : M) (ξ : Cotangent M x) (m : ℕ) (l : Fin F.rank) :
    ∃ t u : F.sections, sectionSupport t ⊆ operatorPatch E F x ∧
      sectionSupport u ⊆ operatorPatch E F x ∧ u.val x = frameVector F x l x ∧
      (∀ y, t.val y = phase K x ξ y ^ m • u.val y) ∧
      TestGerm F x x ξ m t (frameVector F x l x) := by
  let _ := smoothMul K
  have hx : x ∈ operatorPatch E F x :=
    ⟨⟨mem_extChartAt_source x,E.covers x⟩,F.covers x⟩
  obtain ⟨b,-,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (inter_mem ((patchOpen E F x).mem_nhds hx) (phaseSmooth K x ξ))
  have hb' : tsupport b ⊆ F.patch x := fun _ hy => (hb hy).1.2
  obtain ⟨u,hu,hu'⟩ := bumpSection F x x l b hb' (f := fun _ => 1)
    (fun _ _ => contMDiffAt_const)
  obtain ⟨t,ht,ht'⟩ := bumpSection F x x l b hb' (f := fun y => phase K x ξ y ^ m)
    (fun _ hy => (hb hy).2.pow m)
  have he : ∀ y, t.val y = phase K x ξ y ^ m • u.val y := by
    intro y
    rw [ht',hu',mul_one,smul_smul,mul_comm]
  have he' : u.val x = frameVector F x l x := by simp [hu']
  refine ⟨t,u,fun _ hy => (hb (ht hy)).1,fun _ hy => (hb (hu hy)).1,he',he,?_⟩
  let e := extChartAt M.model x
  have ha := hx.1.1
  refine ⟨phase K x ξ ∘ e.symm, chartColumn F x u,
    inChart hM ha (phaseSmooth K x ξ).self_of_nhds,
    fun j => inChart hM ha (coordSmooth u (F.covers x) j), ?_, ?_,
    phaseDerivative K hM ha ξ, ?_⟩
  · change phase K x ξ (e.symm (e x)) = 0
    rw [e.left_inv ha]
    simp [phase]
    exact map_zero ξ
  · intro j
    filter_upwards with y
    simp only [he, map_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply, chartColumn, e]
  · intro j
    unfold chartColumn
    rw [(extChartAt M.model x).left_inv ha]
    dsimp only
    rw [he']

theorem weighted_phase (ρ : PositiveDensity M) (g : F.Metric) (P : DifferentialOperator E F m)
    (x : M) (ξ : Cotangent M x) (t u : F.sections)
    (he : ∀ y, t.val y = phase K x ξ y ^ m • u.val y)
    (k : ℕ) (w : Fin k → Fin M.dim) (j : Fin E.rank) (y : M) :
    weightedCoeff ρ g P x t k w j y =
      phase K x ξ y ^ m * weightedCoeff ρ g P x u k w j y := by
  have hr : star (phase K x ξ y) = phase K x ξ y := by
    change star ((ξ _ : ℝ) : K) = _
    rw [RCLike.star_def, RCLike.conj_ofReal]
    rfl
  have hh (v : F.fiber y) : g.h y v (t.val y) = phase K x ξ y ^ m * g.h y v (u.val y) := by
    rw [he,g.hermitian, g.linear, star_mul, star_pow, hr, ← g.hermitian, mul_comm]
  simp only [weightedCoeff, hh, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem complexify_star (z : K) : complexify K (star z) = star (complexify K z) := by
  change (RCLike.map K ℂ) (star z) = star (RCLike.map K ℂ z)
  simp [RCLike.map_apply, RCLike.star_def]

theorem complexify_real (r : ℝ) : complexify K (r : K) = (r : ℂ) := by
  simp [complexify,RCLike.map_apply]

theorem testTranspose (hM : Closed M) (ρ : PositiveDensity M) (g : F.Metric)
    (P : DifferentialOperator E F m) (x : M) (ξ : Cotangent M x)
    (t u : F.sections) (ht : sectionSupport t ⊆ operatorPatch E F x)
    (hu : sectionSupport u ⊆ operatorPatch E F x) (l : Fin F.rank)
    (hu' : u.val x = frameVector F x l x)
    (he : ∀ y, t.val y = phase K x ξ y ^ m • u.val y) (j : Fin E.rank) :
    Complex.I ^ m * star (complexify K (transposeCoeff ρ g P x t j x)) =
      ((m.factorial : ℂ) * densityAt ρ x x) *
        ((P.symbolMatrix x ξ)ᴴ * gram g x x) j l := by
  have hjet (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin M.dim) :=
    transposeWord_test hM x ξ _ _
      ((weightedSupported ρ g P x t (sectionCompact hM t) ht k hk w j).smoothOnChart
        (mem_extChartAt_source x))
      ((weightedSupported ρ g P x u (sectionCompact hM u) hu k hk w j).smoothOnChart
        (mem_extChartAt_source x))
      (Eventually.of_forall (weighted_phase ρ g P x ξ t u he k w j)) hk w
  unfold transposeCoeff
  rw [Finset.sum_range_succ, map_add]
  have hlo : complexify K (∑ k ∈ Finset.range m, ∑ w : Fin k → Fin M.dim,
      (-1 : K)^k * transposeWord x w (weightedCoeff ρ g P x t k w j) x) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    simp [map_sum, map_mul, hjet k h.le, h.ne]
  rw [hlo, zero_add, ← centered]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, hjet m le_rfl, ite_true,
    weightedCoeff, hu', complexify_real, star_sum, star_mul, star_pow, star_neg,
    star_one, star_prod, Matrix.mul_apply, Matrix.conjTranspose_apply, polynomial,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w _
  rw [← complexify_star, ← g.hermitian]
  unfold gram
  change _ = _ * (_ * RCLike.map K ℂ (g.h x (frameVector F x l x) (frameVector F x i x)))
  simp only [complexify, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.star_def,
    Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]
  rw [show -Complex.I = (-1 : ℂ) * Complex.I by ring, mul_pow]
  ring

theorem adjointSymbol (hM : Closed M) {ρ : PositiveDensity M} {h : E.Metric} {g : F.Metric}
    {P : DifferentialOperator E F m} {Q : DifferentialOperator F E m}
    (hQ : FormalAdjoint ρ h g P Q) (x : M) (ξ : Cotangent M x) :
    gram h x x * Q.symbolMatrix x ξ = (P.symbolMatrix x ξ)ᴴ * gram g x x := by
  ext j l : 1
  obtain ⟨t,u,ht,hu,hu',he,hg⟩ := adjointTests hM E F x ξ m l
  have H := testTranspose hM ρ g P x ξ t u ht hu l hu' he j
  have hx : x ∈ operatorPatch E F x := ⟨⟨mem_extChartAt_source x,E.covers x⟩,F.covers x⟩
  have hy : x ∈ operatorPatch F E x := ⟨⟨mem_extChartAt_source x,F.covers x⟩,E.covers x⟩
  have htq := testColumn Q x x hy ξ t (frameVector F x l x) hg
  have hv : column F x x (frameVector F x l x) = Pi.single l 1 := by
    funext i
    simp [column, frameVector, Pi.single_apply, apply_ite (complexify K)]
  rw [centered,hv,mulVec_single_one] at htq
  rw [adjointLocal hM hQ x t ht x hx j, map_mul, complexify_real, star_mul,
    ← complexify_star, ← h.hermitian, metricExpansion h x] at H
  have hρ : (densityAt ρ x x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ρ.positive x _).ne'
  apply mul_left_cancel₀ (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero m :
    (m.factorial : ℂ) ≠ 0) hρ)
  refine Eq.trans ?_ H
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    Complex.star_def, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  have hcol : Complex.I ^ m * complexify K (E.coord x x ((Q.act t).val x) i) =
      (m.factorial : ℂ) * Q.symbolMatrix x ξ i l := congrFun htq i
  change _ * (complexify K (h.h x (frameVector E x i x) (frameVector E x j x)) * _) = _
  linear_combination -(densityAt ρ x x : ℂ) *
    complexify K (h.h x (frameVector E x i x) (frameVector E x j x)) * hcol

section Substitution
variable {a b x : M} {S : Set M}

set_option backward.isDefEq.respectTransparency false in
theorem densityChange (hM : Closed M) (ρ : PositiveDensity M)
    (ha : x ∈ chartDomain a) (hb : x ∈ chartDomain b) :
    densityAt ρ a x =
      |(fderiv ℝ (extChartAt M.model b ∘ (extChartAt M.model a).symm)
        (extChartAt M.model a x)).det| * densityAt ρ b x := by
  let D := fderiv ℝ (extChartAt M.model b ∘ (extChartAt M.model a).symm)
    (extChartAt M.model a x)
  have hcol (j : Fin M.dim) :
      chartBasis a x j = (chartBasis b x).equivFun.symm (D (Pi.single j 1)) := by
    rw [Module.Basis.equivFun_symm_apply]
    have he := partChange hM hb ha (chartSmooth (mem_extChartAt_source (I := M.model) x)) j
    have h1 : chartBasis a x j = part a j (extChartAt M.model x) x :=
      basisDerivative hM ha j
    refine h1.trans (he.trans ?_)
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun v : Tangent M x => D (Pi.single j 1) i • v) (basisDerivative hM hb i).symm
  have hmat : (chartBasis b x).toMatrix (chartBasis a x) = LinearMap.toMatrix' D.toLinearMap := by
    ext i j : 1
    rw [Module.Basis.toMatrix_apply, ← Module.Basis.equivFun_apply, hcol,
      LinearEquiv.apply_symm_apply, LinearMap.toMatrix'_apply]
    rfl
  unfold densityAt
  rw [ρ.change x (chartBasis b x) (chartBasis a x), hmat, LinearMap.det_toMatrix']

theorem raw_restrict (a : M) (f : M → K) (h : ∀ y, y ∉ S → f y = 0) :
    raw a f = ∫ y in extChartAt M.model a '' S, chartLift a f y := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  let e := extChartAt M.model a
  change e.target.indicator (f ∘ e.symm) y = _
  by_cases ht : y ∈ e.target
  · rw [Set.indicator_of_mem ht]
    exact h _ fun hz => hy ⟨_,hz,e.right_inv ht⟩
  · exact Set.indicator_of_notMem ht _

theorem chartIntegral_change (hM : Closed M) (ρ : PositiveDensity M)
    (hc : IsCompact S) (ha : S ⊆ chartDomain a) (hb : S ⊆ chartDomain b)
    (f : M → K) (hf : ∀ y, y ∉ S → f y = 0) :
    chartIntegral ρ a f = chartIntegral ρ b f := by
  let A := extChartAt M.model a
  let B := extChartAt M.model b
  let T := B ∘ A.symm
  have ho := (hc.image_of_continuousOn ((continuousOn_extChartAt a).mono ha)).measurableSet
  have he (y : M) (hy : y ∈ S) : T (A y) = B y := by
    rw [show T = B ∘ A.symm from rfl, Function.comp_apply,A.left_inv (ha hy)]
  have hi : Set.InjOn T (A '' S) := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ h
    rw [he y hy, he z hz] at h
    exact congrArg A (B.injOn (hb hy) (hb hz) h)
  have hset : T '' (A '' S) = B '' S := by
    rw [Set.image_image]
    exact Set.EqOn.image_eq (fun y hy => he y hy)
  have hd : ∀ z ∈ A '' S, HasFDerivWithinAt T (fderiv ℝ T z) (A '' S) z := by
    rintro _ ⟨y,hy,rfl⟩
    exact ((inChart hM (ha hy) (chartSmooth (hb hy))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  let F := fun (p : M) y => (densityAt ρ p y : K) * f y
  have hF (p : M) (y : M) (hy : y ∉ S) : F p y = 0 := by simp [F,hf y hy]
  have H := integral_image_eq_integral_abs_det_fderiv_smul volume ho hd hi (chartLift b (F b))
  rw [hset] at H
  rw [chartIntegral_eq_raw hM, chartIntegral_eq_raw hM,
    raw_restrict a _ (hF a),raw_restrict b _ (hF b),H]
  apply setIntegral_congr_fun ho
  rintro _ ⟨y,hy,rfl⟩
  dsimp only [Function.comp_apply]
  rw [liftAt _ (ha hy), he y hy, liftAt _ (hb hy)]
  unfold F
  rw [densityChange hM ρ (ha hy) (hb hy), RCLike.ofReal_mul,
    RCLike.real_smul_eq_coe_mul, mul_assoc]

end Substitution
section LocalAdjoint
variable (ρ : PositiveDensity M) (h : E.Metric) (g : F.Metric)
  (P : DifferentialOperator E F m)

def weightedGram (a x : M) : Matrix (Fin E.rank) (Fin E.rank) K :=
  fun i j => (densityAt ρ a x : K) * h.h x (frameVector E a j x) (frameVector E a i x)

theorem weightedGram_apply (a x : M) (v : E.fiber x) (i : Fin E.rank) :
    (weightedGram ρ h a x *ᵥ E.coord a x v) i =
      (densityAt ρ a x : K) * h.h x v (frameVector E a i x) := by
  rw [metricExpansion h a]
  simp only [weightedGram, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem weightedGram_unit (a x : M) : IsUnit (weightedGram ρ h a x) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v he
  have hz : weightedGram ρ h a x *ᵥ (u - v) = 0 := by rw [mulVec_sub, he, sub_self]
  let z := (E.coord a x).symm (u - v)
  have hd : (densityAt ρ a x : K) ≠ 0 := by
    exact_mod_cast (ρ.positive x (chartBasis a x)).ne'
  have hzero (i : Fin E.rank) : h.h x z (frameVector E a i x) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hd
    rw [← weightedGram_apply, show E.coord a x z = u - v from LinearEquiv.apply_symm_apply _ _, hz]
    rfl
  have hzz : h.h x z z = 0 := by
    rw [metricExpansion h a]
    exact Finset.sum_eq_zero fun i _ => by rw [h.hermitian, hzero i, star_zero, mul_zero]
  have heq : z = 0 := by
    by_contra hne
    have hp := h.positive x z hne
    rw [hzz,map_zero] at hp
    exact lt_irrefl _ hp
  exact sub_eq_zero.mp (by simpa [z] using congrArg (E.coord a x) heq)

theorem frameSmooth (E : SmoothBundle M K) (a : M) (j : Fin E.rank) :
    E.SectionOn (E.patch a) (frameVector E a j) := by
  intro c l
  rw [Set.inter_comm]
  exact E.transition c a _ l

theorem densityAtSmooth {a x : M} (hx : x ∈ chartDomain a) :
    ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun y => (densityAt ρ a y : K)) x :=
  ContMDiffAt.clm_apply (contMDiffAt_const (c := (RCLike.ofRealCLM : ℝ →L[ℝ] K)))
    ((densitySmooth ρ a x hx).contMDiffAt (extChartAt_source_mem_nhds' hx))

theorem frameMetricSmooth {a x : M} (hx : x ∈ E.patch a) (i j : Fin E.rank) :
    ContMDiffAt M.model 𝓘(ℝ, K) ∞
      (fun y => h.h y (frameVector E a i y) (frameVector E a j y)) x :=
  (h.smooth _ (E.opened a) _ _ (frameSmooth E a i) (frameSmooth E a j) x hx).contMDiffAt
    ((E.opened a).mem_nhds hx)

open scoped Matrix.Norms.Operator in
theorem gramInvSmooth {a x : M} (hx : x ∈ chartDomain a ∩ E.patch a) (i j : Fin E.rank) :
    ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun y => (weightedGram ρ h a y)⁻¹ i j) x := by
  let _ := smoothMul K
  let L : ((Fin E.rank) → (Fin E.rank) → K) →L[ℝ] Matrix (Fin E.rank) (Fin E.rank) K :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  let R : Matrix (Fin E.rank) (Fin E.rank) K →L[ℝ] K := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap _ _ i j)
  let T := fun y i j => weightedGram ρ h a y i j
  have he : ContMDiffAt M.model 𝓘(ℝ, (Fin E.rank) → (Fin E.rank) → K) ∞
        (fun y i j => weightedGram ρ h a y i j) x := by
      apply contMDiffAt_pi_module_iff.mpr
      intro u
      apply contMDiffAt_pi_module_iff.mpr
      intro v
      exact (densityAtSmooth ρ hx.1).mul (frameMetricSmooth h hx.2 v u)
  have hi : ContDiffAt ℝ ∞ Ring.inverse (weightedGram ρ h a x) := by
    obtain ⟨u,hu⟩ := weightedGram_unit ρ h a x
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  have H : ContDiffAt ℝ ∞ (R ∘ Ring.inverse ∘ L) (T x) :=
    R.contDiff.contDiffAt.comp (T x) (ContDiffAt.comp (f := L) (T x) hi L.contDiff.contDiffAt)
  exact H.contMDiffAt.comp x he

def localAdj (a : M) (t : F.sections) (x : M) : E.fiber x :=
  (E.coord a x).symm ((weightedGram ρ h a x)⁻¹ *ᵥ
    fun j => star (transposeCoeff ρ g P a t j x))

theorem localAdj_pair (a x : M) (t : F.sections) (j : Fin E.rank) :
    (densityAt ρ a x : K) * h.h x (frameVector E a j x) (localAdj ρ h g P a t x) =
      transposeCoeff ρ g P a t j x := by
  have he := weightedGram_apply ρ h a x (localAdj ρ h g P a t x) j
  unfold localAdj at he
  rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (weightedGram_unit ρ h a x)), one_mulVec] at he
  have hs := congrArg star he.symm
  rw [star_mul, ← h.hermitian, star_star, mul_comm, RCLike.star_def, RCLike.conj_ofReal] at hs
  exact hs

theorem localAdj_formula (hM : Closed M) (a : M) (s : E.sections) (t : F.sections)
    (ht : sectionSupport t ⊆ operatorPatch E F a) :
    chartIntegral ρ a (fun x => g.h x ((P.act s).val x) (t.val x)) =
    chartIntegral ρ a (fun x => h.h x (s.val x) (localAdj ρ h g P a t x)) := by
  rw [localTranspose hM ρ g P a s t (sectionCompact hM t) ht, chartIntegral_eq_raw hM]
  apply raw_congr
  intro y _
  dsimp only
  rw [metricExpansion h a y (s.val y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← localAdj_pair ρ h g P a y t i]
  ring

theorem partStar (hM : Closed M) {a y : M} (ha : y ∈ chartDomain a)
    {f : M → K} (hf : ContMDiffAt M.model 𝓘(ℝ, K) ∞ f y) (i : Fin M.dim) :
    part a i (fun z => star (f z)) y = star (part a i f y) := by
  let L := (RCLike.conjCLE : K ≃L[ℝ] K).toContinuousLinearMap
  have ht := L.hasFDerivAt.comp _ ((inChart hM ha hf).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun A : Model M →L[ℝ] K => A (Pi.single i 1)) ht.fderiv

theorem exprStarWord (hM : Closed M) {a b : M} {U : Set M}
    (ho : IsOpen U) (ha : U ⊆ chartDomain a ∩ F.patch a) (hb : U ⊆ chartDomain b)
    {q : F.sections → M → K}
    (hq : ∀ t y, y ∈ U → ContMDiffAt M.model 𝓘(ℝ, K) ∞ (q t) y)
    {n : ℕ} (he : Expr F a U n (fun t y => star (q t y)))
    {k : ℕ} (w : Fin k → Fin M.dim) :
    Expr F a U (n+k) (fun t y => star (transposeWord b w (q t) y)) := by
  induction k generalizing n q with
  | zero => exact he
  | succ k ih =>
    have H : Expr F a U (n+1) (fun t y => star (part b (w 0) (q t) y)) :=
      (he.diff hM ho ha hb (w 0)).congr fun t _ hy => partStar hM (hb hy) (hq t _ hy) _
    rw [show n + (k + 1) = n + 1 + k by omega]
    exact ih (q := fun t => part b (w 0) (q t))
      (fun t y hy => partSmooth hM (hb hy) (hq t y hy) _) H (Fin.tail w)

theorem exprWeighted {a b : M} {U : Set M} (ho : IsOpen U)
    (ha : U ⊆ chartDomain a ∩ F.patch a) (hb : U ⊆ operatorPatch E F b)
    (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin M.dim) (j : Fin E.rank) :
    Expr F a U 0 (fun t y => star (weightedCoeff ρ g P b t k w j y)) := by
  let _ := smoothMul K
  have he := Expr.transition (a := a) (m := 0) ho (fun _ h => (ha h).2)
    (fun _ h => (hb h).2) (fun s : F.sections => s)
    (Expr.coordinates (fun _ h => (ha h).1))
  have hc (i : Fin F.rank) (y : M) (hy : y ∈ U) :
      ContMDiffAt M.model 𝓘(ℝ, K) ∞ (fun z => star (P.coeff b z k w i j)) y :=
    smoothStar ((P.smooth b k hk w i j y (hb hy)).contMDiffAt
      ((patchOpen E F b).mem_nhds (hb hy)))
  have hg (i l : Fin F.rank) (y : M) (hy : y ∈ U) :
      ContMDiffAt M.model 𝓘(ℝ, K) ∞
        (fun z => g.h z (frameVector F b l z) (frameVector F b i z)) y :=
    frameMetricSmooth g (hb hy).2 l i
  refine ((Expr.sum Finset.univ fun i _ =>
    (Expr.sum Finset.univ fun l _ => (he l).mul (hg i l)).mul (hc i)).mul
      (fun y hy => smoothStar (densityAtSmooth (K := K) ρ (hb hy).1.1))).congr ?_
  intro t y hy
  dsimp only [weightedCoeff]
  rw [star_mul, star_sum, mul_comm]
  apply congrArg (· * star (densityAt ρ b y : K))
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, ← g.hermitian, metricExpansion g b y, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem exprLocalAdj (hM : Closed M) {a b : M} {U : Set M} (ho : IsOpen U)
    (ha : U ⊆ chartDomain a ∩ F.patch a) (hb : U ⊆ operatorPatch E F b) (i : Fin E.rank) :
    Expr F a U m (fun t y => E.coord b y (localAdj ρ h g P b t y) i) := by
  have ht (j : Fin E.rank) (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin M.dim) :
      Expr F a U m (fun t y => star (transposeWord b w (weightedCoeff ρ g P b t k w j) y)) := by
    have he := exprWeighted ρ g P ho ha hb k hk w j
    have hc (t : F.sections) (y : M) (hy : y ∈ U) :
        ContMDiffAt M.model 𝓘(ℝ, K) ∞ (weightedCoeff ρ g P b t k w j) y := by
      simpa only [star_star] using smoothStar (he.smoothAt hM ho ha t hy)
    exact (exprStarWord hM ho ha (fun _ h => (hb h).1.1) hc he w).mono (by omega)
  have hw (j : Fin E.rank) :
      Expr F a U m (fun t y => star (transposeCoeff ρ g P b t j y)) := by
    simp only [transposeCoeff, star_sum, star_mul, mul_comm _ (star ((-1 : K)^_))]
    refine Expr.sum _ fun k hk => Expr.sum _ fun w _ => ?_
    exact (ht j k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) w).mul
      (fun _ _ => contMDiffAt_const)
  simp only [localAdj,LinearEquiv.apply_symm_apply,Matrix.mulVec,dotProduct]
  exact Expr.sum _ fun j _ => (hw j).mul (fun _ hy => gramInvSmooth ρ h (hb hy).1 i j)

theorem localAdjSmooth (hM : Closed M) (b : M) (t : F.sections) :
    E.SectionOn (operatorPatch E F b) (localAdj ρ h g P b t) := by
  intro c i y hy
  let U := operatorPatch E F b ∩ E.patch c
  have ho : IsOpen U := (patchOpen E F b).inter (E.opened c)
  have ha : U ⊆ chartDomain b ∩ F.patch b := fun _ h => ⟨h.1.1.1,h.1.2⟩
  have hl (j : Fin E.rank) := (exprLocalAdj ρ h g P hM ho ha
    (show U ⊆ operatorPatch E F b from Set.inter_subset_left) j).smoothAt hM ho ha t hy
  have he (z : M) : E.coord c z (localAdj ρ h g P b t z) i =
      ∑ j, E.coord b z (localAdj ρ h g P b t z) j * E.coord c z (frameVector E b j z) i := by
    have hv : ∑ j, E.coord b z (localAdj ρ h g P b t z) j • frameVector E b j z =
        localAdj ρ h g P b t z := by
      apply (E.coord b z).injective
      simp only [frameVector, map_sum, map_smul, LinearEquiv.apply_symm_apply]
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv => lhs; rw [← hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let _ := smoothMul K
  apply ContMDiffAt.contMDiffWithinAt
  simp_rw [he]
  apply contMDiffAt_finsetSum
  intro j _
  exact (hl j).mul ((E.transition c b (Pi.single j 1) i y ⟨hy.2,hy.1.1.2⟩).contMDiffAt
    (((E.opened c).inter (E.opened b)).mem_nhds ⟨hy.2,hy.1.1.2⟩))

end LocalAdjoint
section Linearity
variable {a x : M} {U : Set M}

theorem jetValue (hM : Closed M) (ha : x ∈ chartDomain a) (s : E.sections)
    {k : ℕ} (w : Fin k → Fin M.dim) (j : Fin E.rank) :
    jetEntry E a x s w j = iteratedFDeriv ℝ k (chartColumn E a s j)
      (extChartAt M.model a x) (fun i => Pi.single (w i) 1) := by
  have hj := (jet_local hM ha s w j).eq_of_nhds
  rwa [(extChartAt M.model a).left_inv ha] at hj

theorem Expr.linear {p : E.sections → M → K}
    (hp : Expr E a U m p) (hM : Closed M) (hx : x ∈ U) (ha : x ∈ chartDomain a ∩ E.patch a)
    (s t : E.sections) (c : K) :
    p (s + t) x = p s x + p t x ∧ p (c • s) x = c * p s x := by
  induction hp with
  | @atom k hk w j =>
    have hc (r : E.sections) :
        ContDiffAt ℝ k (chartColumn E a r j) (extChartAt M.model a x) :=
      (inChart hM ha.1 (coordSmooth r ha.2 j)).of_le (by simp)
    have hadd : chartColumn E a (s+t) j = chartColumn E a s j + chartColumn E a t j := by
      funext y
      exact congrFun (map_add (E.coord a _) (s.val _) (t.val _)) j
    have hsm : chartColumn E a (c • s) j = c • chartColumn E a s j := by
      funext y
      exact congrFun (map_smul (E.coord a _) c (s.val _)) j
    simp only [jetValue hM ha.1,hadd,hsm,iteratedFDeriv_add_apply (hc s) (hc t),
      iteratedFDeriv_const_smul_apply (hc s), _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      and_self]
  | zero => simp
  | add _ _ ih ih' =>
    simp only [ih.1,ih.2,ih'.1,ih'.2]
    constructor <;> ring
  | mul _ _ ih =>
    simp only [ih.1,ih.2]
    constructor <;> ring
  | congr _ he ih =>
    rw [← he _ hx,← he s hx,← he t hx,← he (c • s) hx]
    exact ih

theorem Expr.germ {p : E.sections → M → K}
    (hp : Expr E a U m p) (hM : Closed M) (hx : x ∈ U) (ha : x ∈ chartDomain a)
    {s t : E.sections} (he : ∀ᶠ y in 𝓝 x, s.val y = t.val y) : p s x = p t x := by
  induction hp with
  | @atom k hk w j =>
    have h : chartColumn E a s j =ᶠ[𝓝 (extChartAt M.model a x)] chartColumn E a t j := by
      filter_upwards [(symmTendsto hM ha).eventually he] with y hy
      simp only [chartColumn,hy]
    dsimp only
    rw [jetValue hM ha,jetValue hM ha,(h.iteratedFDeriv ℝ k).eq_of_nhds]
  | zero => rfl
  | add _ _ ih ih' => simp only [ih,ih']
  | mul _ _ ih => simp only [ih]
  | congr _ eq ih => rw [← eq s hx, ← eq t hx, ih]

def timesSection (s : E.sections) (b : M → ℝ) (hb : ContMDiff M.model 𝓘(ℝ) ∞ b) :
    E.sections := by
  let _ := smoothMul K
  refine ⟨fun x => (b x : K) • s.val x, ?_⟩
  intro a i
  have hd : ContMDiff M.model 𝓘(ℝ, K) ∞ (fun y => (b y : K)) :=
    ContMDiff.clm_apply (contMDiff_const (c := (RCLike.ofRealCLM : ℝ →L[ℝ] K))) hb
  simp only [map_smul, Pi.smul_apply,smul_eq_mul]
  exact hd.contMDiffOn.mul (s.property a i)

theorem timesSupport (s : E.sections) (b : M → ℝ) (hb : ContMDiff M.model 𝓘(ℝ) ∞ b) :
    sectionSupport (timesSection s b hb) ⊆ tsupport b ∩ sectionSupport s := by
  apply closure_minimal _ ((isClosed_tsupport _).inter isClosed_closure)
  intro y hy
  change (b y : K) • s.val y ≠ 0 at hy
  refine ⟨subset_tsupport _ ?_, subset_closure ?_⟩
  · intro hz
    exact hy (by simp [hz])
  · intro hz
    exact hy (by simp [hz])

end Linearity

theorem localAdj_germ (hM : Closed M) (ρ : PositiveDensity M) (h : E.Metric)
    (g : F.Metric) (P : DifferentialOperator E F m) {a x : M}
    (hx : x ∈ operatorPatch E F a) {s t : F.sections} (he : ∀ᶠ y in 𝓝 x, s.val y = t.val y) :
    localAdj ρ h g P a s x = localAdj ρ h g P a t x := by
  apply (E.coord a x).injective
  funext i
  exact (exprLocalAdj ρ h g P hM (patchOpen E F a)
    (fun _ hy => ⟨hy.1.1,hy.2⟩) (Set.Subset.rfl) i).germ hM hx hx.1.1 he

theorem localAdj_outside (hM : Closed M) (ρ : PositiveDensity M) (h : E.Metric)
    (g : F.Metric) (P : DifferentialOperator E F m) {a x : M}
    (hx : x ∈ operatorPatch E F a) {t : F.sections} (hn : x ∉ sectionSupport t) :
    localAdj ρ h g P a t x = 0 := by
  apply (E.coord a x).injective
  rw [map_zero]
  funext i
  have he : ∀ᶠ y in 𝓝 x, t.val y = (0 : F.sections).val y := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact not_ne_iff.mp fun h' => hy (subset_closure h')
  have H := exprLocalAdj ρ h g P hM (patchOpen E F a)
    (fun _ hy => ⟨hy.1.1,hy.2⟩) (Set.Subset.rfl) i
  rw [localAdj_germ hM ρ h g P hx he]
  simpa using (H.linear hM hx ⟨hx.1.1,hx.2⟩ t t 0).2

section Gluing
variable (hM : Closed M) (ρ : PositiveDensity M) (h : E.Metric)
  (g : F.Metric) (P : DifferentialOperator E F m)

theorem metricFirstZero (x : M) (v : E.fiber x) : h.h x 0 v = 0 := by
  rw [h.hermitian,metricZero,star_zero]

theorem outsideSection {x : M} {s : E.sections} (hn : x ∉ sectionSupport s) :
    s.val x = 0 := not_ne_iff.mp fun he => hn (subset_closure he)

include ρ in
theorem metric_ext (a x : M) (u v : E.fiber x)
    (he : ∀ j, h.h x (frameVector E a j x) u = h.h x (frameVector E a j x) v) :
    u = v := by
  apply (E.coord a x).injective
  apply Matrix.mulVec_injective_of_isUnit (weightedGram_unit ρ h a x)
  funext j
  rw [weightedGram_apply,weightedGram_apply,h.hermitian x _ u,h.hermitian x _ v,he]

include hM in
theorem localAdj_agree_supported {a b x : M} (ha : x ∈ operatorPatch E F a)
    (hb : x ∈ operatorPatch E F b) (t : F.sections)
    (hta : sectionSupport t ⊆ operatorPatch E F a)
    (htb : sectionSupport t ⊆ operatorPatch E F b) :
    localAdj ρ h g P a t x = localAdj ρ h g P b t x := by
  let _ := smoothMul K
  let U := operatorPatch E F a ∩ operatorPatch E F b
  have ho : IsOpen U := (patchOpen E F a).inter (patchOpen E F b)
  obtain ⟨d,-,hd⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (ho.mem_nhds ⟨ha,hb⟩)
  have hda : tsupport d ⊆ chartDomain a := fun _ hy => (hd hy).1.1.1
  have hdb : tsupport d ⊆ chartDomain b := fun _ hy => (hd hy).2.1.1
  have hde : tsupport d ⊆ E.patch a := fun _ hy => (hd hy).1.1.2
  apply metric_ext ρ h a x
  intro j
  let B := fun c y => (densityAt ρ a y : K) *
    h.h y (frameVector E a j y) (localAdj ρ h g P c t y)
  have hB (c : M) (hc : U ⊆ operatorPatch E F c) (y : M) (hy : y ∈ tsupport d) :
      ContMDiffAt M.model 𝓘(ℝ, K) ∞ (B c) y := by
    have hs : E.SectionOn U (frameVector E a j) := by
      intro l i
      exact ContMDiffOn.mono (frameSmooth E a j l i) fun _ h' => ⟨h'.1.1.1.2,h'.2⟩
    have hl : E.SectionOn U (localAdj ρ h g P c t) := by
      intro l i
      exact ContMDiffOn.mono (localAdjSmooth ρ h g P hM c t l i)
        (fun _ h' => ⟨hc h'.1,h'.2⟩)
    exact (densityAtSmooth ρ (hda hy)).mul
      ((h.smooth _ ho _ _ hs hl y (hd hy)).contMDiffAt (ho.mem_nhds (hd hy)))
  have hn : (densityAt ρ a x : K) ≠ 0 := by exact_mod_cast (ρ.positive x _).ne'
  apply mul_left_cancel₀ hn
  refine raw_detect_eq hM ha.1.1 d hda (hB a Set.inter_subset_left)
    (hB b Set.inter_subset_right) ?_
  intro u hu
  obtain ⟨s,hsub,hs⟩ := bumpSection E a x j d hde hu
  have hpair (c : M) :
      raw a (fun y => B c y * ((d y : K) * u y)) =
      chartIntegral ρ a (fun y => h.h y (s.val y) (localAdj ρ h g P c t y)) := by
    rw [chartIntegral_eq_raw hM]
    apply raw_congr
    intro y _
    dsimp only [B]
    rw [hs,h.linear]
    ring
  rw [hpair, hpair, ← localAdj_formula ρ h g P hM a s t hta,
    chartIntegral_change hM ρ (sectionCompact hM t) (fun _ hy => (hta hy).1.1)
      (b := b) (fun _ hy => (htb hy).1.1) _ (fun y hy => by
        rw [outsideSection hy,metricZero]),
    localAdj_formula ρ h g P hM b s t htb]
  exact chartIntegral_change hM ρ (sectionCompact hM s) (hsub.trans hdb) (hsub.trans hda) _
    (fun y hy => by rw [outsideSection hy,metricFirstZero])

include hM in
theorem localAdj_agree {a b x : M} (ha : x ∈ operatorPatch E F a)
    (hb : x ∈ operatorPatch E F b) (t : F.sections) :
    localAdj ρ h g P a t x = localAdj ρ h g P b t x := by
  obtain ⟨d,-,hd⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (((patchOpen E F a).inter (patchOpen E F b)).mem_nhds ⟨ha,hb⟩)
  let s := timesSection t d d.contMDiff
  have hs : sectionSupport s ⊆ operatorPatch E F a ∩ operatorPatch E F b :=
    fun _ hy => hd ((timesSupport t d d.contMDiff hy).1)
  have he : ∀ᶠ y in 𝓝 x, t.val y = s.val y := by
    filter_upwards [d.eventuallyEq_one] with y hy
    change d y = 1 at hy
    change _ = (d y : K) • t.val y
    simp [hy]
  rw [localAdj_germ hM ρ h g P ha he,localAdj_germ hM ρ h g P hb he]
  exact localAdj_agree_supported hM ρ h g P ha hb s
    (fun _ hy => (hs hy).1) (fun _ hy => (hs hy).2)

theorem patch_self (E F : SmoothBundle M K) (x : M) : x ∈ operatorPatch E F x :=
  ⟨⟨mem_extChartAt_source x,E.covers x⟩,F.covers x⟩

def adjSection (hM : Closed M) (ρ : PositiveDensity M) (h : E.Metric)
    (g : F.Metric) (P : DifferentialOperator E F m) (t : F.sections) : E.sections := by
  refine ⟨fun x => localAdj ρ h g P x t x, ?_⟩
  intro a i x hx
  have ho := patchOpen E F x
  have hn := ho.mem_nhds (patch_self E F x)
  have hl := (localAdjSmooth ρ h g P hM x t a i x ⟨patch_self E F x,hx.2⟩).contMDiffAt
    (inter_mem hn ((E.opened a).mem_nhds hx.2))
  apply ContMDiffAt.contMDiffWithinAt
  apply hl.congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  rw [localAdj_agree hM ρ h g P (patch_self E F y) hy]

include hM in
theorem adjSection_eq {b x : M} (hx : x ∈ operatorPatch E F b) (t : F.sections) :
    (adjSection hM ρ h g P t).val x = localAdj ρ h g P b t x :=
  localAdj_agree hM ρ h g P (patch_self E F x) hx t

include hM in
theorem adjExpr {a b : M} {U : Set M} (ho : IsOpen U)
    (ha : U ⊆ chartDomain a ∩ F.patch a) (hb : U ⊆ operatorPatch E F b)
    (i : Fin E.rank) :
    Expr F a U m (fun t y => E.coord b y ((adjSection hM ρ h g P t).val y) i) := by
  apply (exprLocalAdj ρ h g P hM ho ha hb i).congr
  intro t y hy
  dsimp only
  rw [adjSection_eq hM ρ h g P (hb hy)]

def adjMap (hM : Closed M) (ρ : PositiveDensity M) (h : E.Metric)
    (g : F.Metric) (P : DifferentialOperator E F m) : F.sections →ₗ[K] E.sections where
  toFun := adjSection hM ρ h g P
  map_add' := by
    intro s t
    apply Subtype.ext
    funext x
    apply (E.coord x x).injective
    change _ = E.coord x x ((adjSection hM ρ h g P s).val x + (adjSection hM ρ h g P t).val x)
    rw [map_add]
    funext i
    have ha : operatorPatch E F x ⊆ chartDomain x ∩ F.patch x :=
      fun _ hy => ⟨hy.1.1,hy.2⟩
    have he := adjExpr hM ρ h g P (patchOpen E F x) ha (Set.Subset.rfl) i
    exact (he.linear hM (patch_self E F x) (ha (patch_self E F x)) s t 1).1
  map_smul' := by
    intro c s
    apply Subtype.ext
    funext x
    apply (E.coord x x).injective
    change _ = E.coord x x (c • (adjSection hM ρ h g P s).val x)
    rw [map_smul]
    funext i
    have ha : operatorPatch E F x ⊆ chartDomain x ∩ F.patch x :=
      fun _ hy => ⟨hy.1.1,hy.2⟩
    have he := adjExpr hM ρ h g P (patchOpen E F x) ha (Set.Subset.rfl) i
    exact (he.linear hM (patch_self E F x) (ha (patch_self E F x)) s s c).2

include hM in
theorem adjPresentation :
    ∃ Q : DifferentialOperator F E m, Q.act = adjMap hM ρ h g P := by
  apply operatorOfExpressions hM _ (operatorPatch E F) (patchOpen E F) (patch_self E F)
  intro a b i
  have ho := (patchOpen F E a).inter (patchOpen E F b)
  exact Expr.transition ho (fun _ h' => h'.2.1.2) (fun _ h' => h'.1.2)
    (adjSection hM ρ h g P)
    (adjExpr hM ρ h g P ho (fun _ h' => h'.1.1) (fun _ h' => h'.2)) i

include hM in
theorem adjSupport (t : F.sections) :
    sectionSupport (adjMap hM ρ h g P t) ⊆ sectionSupport t := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  exact hx (localAdj_outside hM ρ h g P (patch_self E F x) hn)

include hM in
theorem adjOutside (b : M) (t : F.sections) (ht : sectionSupport t ⊆ operatorPatch E F b)
    (x : M) (hx : x ∈ chartDomain b) (hn : x ∉ sectionSupport t) :
    localAdj ρ h g P b t x = 0 := by
  apply (E.coord b x).injective
  rw [localAdj, LinearEquiv.apply_symm_apply, map_zero]
  suffices hh : (fun j => star (transposeCoeff ρ g P b t j x)) = 0 by
    rw [hh,mulVec_zero]
  funext j
  unfold transposeCoeff
  rw [Finset.sum_eq_zero,star_zero]
  · rfl
  intro k hk
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [((weightedSupported ρ g P b t (sectionCompact hM t) ht k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) w j).word hM w).vanishes x hx hn,mul_zero]

include hM in
theorem adjPatchFormula (a b : M) (s : E.sections) (t : F.sections)
    (ha : sectionSupport t ⊆ chartDomain a) (hb : sectionSupport t ⊆ operatorPatch E F b) :
    chartIntegral ρ a (fun x => g.h x ((P.act s).val x) (t.val x)) =
    chartIntegral ρ a (fun x => h.h x (s.val x) ((adjMap hM ρ h g P t).val x)) := by
  have hb' : sectionSupport t ⊆ chartDomain b := fun _ hx => (hb hx).1.1
  rw [chartIntegral_change hM ρ (sectionCompact hM t) ha hb' _
    (fun y hy => by rw [outsideSection hy,metricZero]), localAdj_formula ρ h g P hM b s t hb]
  symm
  rw [chartIntegral_change hM ρ (sectionCompact hM t) ha hb' _
    (fun y hy => by
      rw [outsideSection (s := adjMap hM ρ h g P t) (fun h' => hy (adjSupport hM ρ h g P t h')),
        metricZero])]
  rw [chartIntegral_eq_raw hM, chartIntegral_eq_raw hM]
  apply raw_congr
  intro x hx
  dsimp only
  have he : (adjMap hM ρ h g P t).val x = localAdj ρ h g P b t x := by
    by_cases hxt : x ∈ sectionSupport t
    · exact adjSection_eq hM ρ h g P (hb hxt) t
    · exact (outsideSection (fun h' => hxt (adjSupport hM ρ h g P t h'))).trans
        (adjOutside hM ρ h g P b t hb x hx hxt).symm
  rw [he]

end Gluing
section FiniteLocalization
variable {ι : Type}

theorem sectionSum (r : Finset ι) (t : ι → E.sections) (x : M) :
    (∑ i ∈ r, t i).val x = ∑ i ∈ r, (t i).val x := by
  classical
  induction r using Finset.induction_on with
  | empty => simp
  | @insert i r hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congrArg ((t i).val x + ·) ih

theorem pairingSum (h : E.Metric) (s : E.sections) (r : Finset ι) (t : ι → E.sections)
    (x : M) : h.h x (s.val x) ((∑ i ∈ r, t i).val x) =
      ∑ i ∈ r, h.h x (s.val x) ((t i).val x) := by
  let L : E.fiber x →ₗ[K] K :=
    { toFun := fun z => h.h x z (s.val x)
      map_add' := fun z w => h.add x z w (s.val x)
      map_smul' := fun c z => h.linear x c z (s.val x) }
  rw [sectionSum,h.hermitian x _ (s.val x)]
  change star (L (∑ i ∈ r, (t i).val x)) = _
  rw [map_sum,star_sum]
  exact Finset.sum_congr rfl fun i _ => (h.hermitian x _ (s.val x)).symm

theorem integralPairSum (hM : Closed M) (ρ : PositiveDensity M) (h : E.Metric)
    (a : M) (s : E.sections) (r : Finset ι) (t : ι → E.sections)
    {S : Set M} (hc : IsCompact S) (ha : S ⊆ chartDomain a)
    (ht : ∀ i, sectionSupport (t i) ⊆ S) :
    chartIntegral ρ a (fun x => h.h x (s.val x) ((∑ i ∈ r, t i).val x)) =
      ∑ i ∈ r, chartIntegral ρ a (fun x => h.h x (s.val x) ((t i).val x)) := by
  let _ := smoothMul K
  let p := fun i x => (densityAt ρ a x : K) * h.h x (s.val x) ((t i).val x)
  have hp (i : ι) : SupportedIn a S (p i) := by
    refine ⟨hc,ha,?_,?_⟩
    · intro x hx
      have hs := h.smooth Set.univ isOpen_univ _ _ s.property (t i).property
      exact (densityAtSmooth ρ (ha hx)).mul
        ((hs x (Set.mem_univ x)).contMDiffAt univ_mem)
    · intro x _ hn
      unfold p
      rw [outsideSection (s := t i) (fun hy => hn (ht i hy)),metricZero,mul_zero]
  simp_rw [chartIntegral_eq_raw hM, pairingSum, Finset.mul_sum]
  exact raw_sum hM r (fun i _ => hp i)

theorem decompose (hM : Closed M) (E : SmoothBundle M K) (t : F.sections) :
    ∃ (r : Finset M) (p : r → F.sections), t = ∑ i, p i ∧
      ∀ i, sectionSupport (p i) ⊆ operatorPatch E F i.val ∩ sectionSupport t := by
  let _ : CompactSpace M := hM.1
  obtain ⟨r,hr⟩ := isCompact_univ.elim_finite_subcover (operatorPatch E F)
    (patchOpen E F) (fun x _ => Set.mem_iUnion.mpr ⟨x,patch_self E F x⟩)
  obtain ⟨σ,hσ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun b : r => operatorPatch E F b.val) (fun b => patchOpen E F b.val) (by
      intro x hx
      obtain ⟨b,hb,hx'⟩ := Set.mem_iUnion₂.mp (hr hx)
      exact Set.mem_iUnion.mpr ⟨⟨b,hb⟩,hx'⟩)
  let p := fun i : r => timesSection t (σ i) (σ i).contMDiff
  refine ⟨r,p,?_,?_⟩
  · apply Subtype.ext
    funext x
    rw [sectionSum]
    have hs := σ.sum_eq_one (Set.mem_univ x)
    rw [finsum_eq_sum_of_fintype] at hs
    change t.val x = ∑ i : r, (σ i x : K) • t.val x
    rw [← Finset.sum_smul, ← RCLike.ofReal_sum, hs, RCLike.ofReal_one, one_smul]
  · intro i y hy
    have h := timesSupport t (σ i) (σ i).contMDiff hy
    exact ⟨hσ i h.1,h.2⟩

theorem formalAdjMap (hM : Closed M) (ρ : PositiveDensity M) (h : E.Metric) (g : F.Metric)
    (P : DifferentialOperator E F m) (a : M) (s : E.sections) (t : F.sections)
    (ha : sectionSupport t ⊆ chartDomain a) :
    chartIntegral ρ a (fun x => g.h x ((P.act s).val x) (t.val x)) =
    chartIntegral ρ a (fun x => h.h x (s.val x) ((adjMap hM ρ h g P t).val x)) := by
  obtain ⟨r,p,he,hp⟩ := decompose hM E t
  have hs (i : r) : sectionSupport (p i) ⊆ sectionSupport t := fun _ hy => (hp i hy).2
  have hq (i : r) : sectionSupport (adjMap hM ρ h g P (p i)) ⊆ sectionSupport t :=
    (adjSupport hM ρ h g P (p i)).trans (hs i)
  rw [he, map_sum, integralPairSum hM ρ g a (P.act s) Finset.univ p (sectionCompact hM t) ha hs,
    integralPairSum hM ρ h a s Finset.univ _ (sectionCompact hM t) ha hq]
  exact Finset.sum_congr rfl fun i _ => adjPatchFormula hM ρ h g P a i.val s (p i)
    ((hs i).trans ha) (fun _ hy => (hp i hy).1)

end FiniteLocalization

theorem adjoints : Specs.IndexGeometry.GEO12.SymbolRules.adjoints := by
  intro M hM K inst E F m ρ h g P
  constructor
  · obtain ⟨Q,hQ⟩ := adjPresentation hM ρ h g P
    refine ⟨Q, ?_⟩
    intro a s t _ _ _ ht
    rw [hQ]
    exact formalAdjMap hM ρ h g P a s t ht
  · intro Q hQ x ξ
    exact adjointSymbol hM hQ x ξ

end IndexGeometry.GEO12.SymbolRules
