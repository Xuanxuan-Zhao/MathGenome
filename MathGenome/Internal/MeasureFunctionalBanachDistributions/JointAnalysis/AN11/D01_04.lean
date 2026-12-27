import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D01_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D01_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Forms
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open TopologicalSpace P102.U4
open scoped ContDiff
namespace JointAnalysis.AN11.D01_04
open Expected
universe u
variable {d k : ℕ} {U : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

abbrev delta (v : Space d) : TestSpace ℂ U →L[ℂ] TestSpace ℂ U :=
  TestFunction.lineDerivCLM ℂ v

lemma delta_apply (v : Space d) (φ : TestSpace ℂ U) :
    ⇑(delta v φ) = fun x => fderiv ℝ φ x v := by
  funext x
  rw [delta, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by simp)]

lemma delta_comm (v w : Space d) (φ : TestSpace ℂ U) :
    delta v (delta w φ) = delta w (delta v φ) := by
  apply TestFunction.ext
  intro x
  have h := (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  simp only [delta_apply, fderiv_clm_apply h (differentiableAt_const _),
    fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq v w

lemma partial_comm (i j : Fin d) (T : TestSpace ℂ U →L[ℂ] E) :
    coeffPartialValue i (coeffPartialValue j T) = coeffPartialValue j (coeffPartialValue i T) := by
  apply ContinuousLinearMap.ext
  intro φ
  change - -T (delta (coordinateVector d j) (delta (coordinateVector d i) φ)) =
    - -T (delta (coordinateVector d i) (delta (coordinateVector d j) φ))
  rw [delta_comm]

theorem localSquare : D01_04Spec.LocalSquare.{u} := by
  intro d k U E _ _ _ _ _ frm
  let b := Pi.basisFun ℂ (Fin d)
  let H := b.constr ℂ (fun i => b.constr ℂ (fun j =>
    (coeffPartialValue i).compAlternatingMap ((coeffPartialValue j).compAlternatingMap frm)))
  have hs : H = H.flip := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    simp only [LinearMap.flip_apply, H, Module.Basis.constr_basis]
    apply AlternatingMap.ext
    intro v
    exact partial_comm i j (frm v)
  have he : b.constr ℂ (fun i => (coeffPartialValue i).compAlternatingMap (exteriorDValue frm)) =
      AlternatingMap.alternatizeUncurryFinLM ∘ₗ H := by
    apply b.ext
    intro i
    rw [Module.Basis.constr_basis, LinearMap.comp_apply]
    apply coefficientExt
    intro I
    unfold coefficientValue
    rw [LinearMap.compAlternatingMap_apply, AlternatingMap.alternatizeUncurryFinLM_apply]
    unfold exteriorDValue
    simp only [AlternatingMap.alternatizeUncurryFin_apply, H, b, Module.Basis.constr_basis,
      LinearMap.compAlternatingMap_apply, map_sum, map_zsmul]
  unfold exteriorDValue at *
  rw [he]
  exact AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
    fun x y => congrArg (fun F => F x y) hs


open D01_04Spec

lemma partial_mul (i : Fin d) (a : SmoothCoefficient ℂ U) (T : D U E) :
    coeffPartialValue i (mult a T) =
    mult (coefficientPartial i a) T + mult a (coeffPartialValue i T) := by
  apply ContinuousLinearMap.ext
  intro φ
  change -T (testMultiplier a (testPartialWord U [i] φ)) =
    T (testMultiplier (coefficientPartial i a) φ) + -T (testPartialWord U [i] (testMultiplier a φ))
  rw [testMultiplier_derivative testMultiplier (fun _ _ _ => rfl), map_add]
  abel

lemma alt_coeff (A : Fin d → Module.End ℂ (D U E)) (w : DistFormValue U E k)
    (I : Fin (k+1) → Fin d) :
    coefficientValue (altOp A w) I =
      ∑ j : Fin (k+1), (-1 : ℤ) ^ (j : ℕ) •
        A (I j) (coefficientValue w (j.removeNth I)) := by
  unfold altOp coefficientValue
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  simp only [Module.Basis.constr_basis, LinearMap.compAlternatingMap_apply]
  rfl

lemma times_coeff (a : SmoothCoefficient ℂ U) (w : DistFormValue U E k) (I : Fin k → Fin d) :
    coefficientValue (times a w) I = mult a (coefficientValue w I) := rfl

theorem scalarLeibniz : ScalarLeibniz.{u} := by
  intro d k U E _ _ _ _ _ a w
  apply coefficientExt
  intro I
  change _ = coefficientValue (dfWedge a w) I + coefficientValue (times a (exteriorDValue w)) I
  simp only [show @exteriorDValue d k U E _ _ _ _ _ = altOp coeffPartialValue from rfl, dfWedge, alt_coeff, times_coeff, partial_mul, smul_add,
    Finset.sum_add_distrib, map_sum, map_zsmul]

def secondOp (A B : Fin d → Module.End ℂ (D U E)) (w : DistFormValue U E k) :=
  let b := Pi.basisFun ℂ (Fin d)
  b.constr ℂ (fun i => b.constr ℂ (fun j =>
    (A i).compAlternatingMap ((B j).compAlternatingMap w)))

lemma alt_alt (A B : Fin d → Module.End ℂ (D U E)) (w : DistFormValue U E k) :
    altOp A (altOp B w) = AlternatingMap.alternatizeUncurryFin
      (AlternatingMap.alternatizeUncurryFinLM ∘ₗ secondOp A B w) := by
  apply congrArg AlternatingMap.alternatizeUncurryFin
  apply (Pi.basisFun ℂ (Fin d)).ext
  intro i
  rw [Module.Basis.constr_basis, LinearMap.comp_apply]
  apply coefficientExt
  intro I
  unfold coefficientValue
  rw [LinearMap.compAlternatingMap_apply, AlternatingMap.alternatizeUncurryFinLM_apply]
  simp only [altOp, AlternatingMap.alternatizeUncurryFin_apply, secondOp, Module.Basis.constr_basis,
    LinearMap.compAlternatingMap_apply, map_sum, map_zsmul]

lemma anticomm (A B : Fin d → Module.End ℂ (D U E))
    (h : ∀ i j T, A i (B j T) = B j (A i T)) (w : DistFormValue U E k) :
    altOp A (altOp B w) = -altOp B (altOp A w) := by
  let H := secondOp A B w + secondOp B A w
  have hs : H = H.flip := by
    apply (Pi.basisFun ℂ (Fin d)).ext
    intro i
    apply (Pi.basisFun ℂ (Fin d)).ext
    intro j
    apply AlternatingMap.ext
    intro v
    simp only [H, LinearMap.flip_apply, LinearMap.add_apply, secondOp, Module.Basis.constr_basis,
      add_apply, LinearMap.compAlternatingMap_apply, h]
    exact add_comm _ _
  have hz := AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
    (f := H) (fun x y => congrArg (fun F => F x y) hs)
  rw [alt_alt, alt_alt, ← add_eq_zero_iff_eq_neg]
  simpa only [H, LinearMap.comp_add, AlternatingMap.alternatizeUncurryFin_add] using hz

theorem constantLeibniz : ConstantLeibniz.{u} := by
  intro d k U E _ _ _ _ _ a w
  apply anticomm (U := U) (E := E) coeffPartialValue (fun i => a i • LinearMap.id) _ w
  intro i j T
  exact map_smul (coeffPartialValue (U := U) (E := E) i) (a j) T


lemma d_coeff (w : DistFormValue U E k) (I : Fin (k+1) → Fin d) :
    coefficientValue (exteriorDValue w) I =
      ∑ j : Fin (k+1), (-1 : ℤ) ^ (j : ℕ) •
        coeffPartialValue (I j) (coefficientValue w (j.removeNth I)) :=
  exteriorD_coefficient w I

theorem restriction : Restriction.{u} := by
  intro d k U V E _ _ _ _ _ h w
  apply coefficientExt
  intro I
  let L : D U E →ₗ[ℂ] D V E := (ContinuousLinearMap.precomp E (zeroExtension ℂ h)).toLinearMap
  change _ = L (coefficientValue (exteriorDValue w) I)
  rw [d_coeff, d_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  congr 1
  apply ContinuousLinearMap.ext
  intro φ
  change -coefficientValue w (j.removeNth I)
      (zeroExtension ℂ h (delta (coordinateVector d (I j)) φ)) =
    -coefficientValue w (j.removeNth I)
      (delta (coordinateVector d (I j)) (zeroExtension ℂ h φ))
  congr 2
  apply TestFunction.ext
  intro x
  simp [zeroExtension, TestFunction.monoCLM_apply, h]

lemma prepend_zsmul (a : Fin d → ℂ) (c : ℤ) (w : DistFormValue U E k) :
    prepend a (c • w) = c • prepend a w := by
  apply coefficientExt
  intro I
  change _ = c • coefficientValue (prepend a w) I
  have he (J : Fin k → Fin d) :
      coefficientValue (c • w) J = c • coefficientValue w J := rfl
  simp only [prepend, alt_coeff, he, map_zsmul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma d_block (w : DistFormValue U E k) (p : ℕ) (a : Fin p → Fin d → ℂ) :
    exteriorDValue (block w p a) =
      (-1 : ℤ)^p • blockSucc (exteriorDValue w) p a := by
  induction p with
  | zero => simp only [block, blockSucc, pow_zero, one_smul]
  | succ p ih =>
    rw [block, blockSucc, constantLeibniz (a 0) _, ih, prepend_zsmul, pow_succ, mul_neg_one,
      neg_smul]

theorem monomialLeibniz : MonomialLeibniz.{u} := by
  intro d k p U E _ _ _ _ _ f a w
  rw [scalarLeibniz f _, d_block]
  congr 1

theorem contractionTranspose : ContractionTranspose.{u} := by
  intro d k U E _ _ _ _ _ w I φ
  rw [d_coeff, sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (-1 : ℤ)^j.val • (-coefficientValue w (j.removeNth I)
    (testPartialWord U [I j] φ)) = _
  rw [← mul_smul, ← pow_add, show k+1+(k+j.val) = k*2+1+j.val by omega,
    pow_add, pow_succ, pow_mul']
  simp


lemma coefficient_sum {ι : Type} (s : Finset ι) (w : ι → DistFormValue U E k)
    (I : Fin k → Fin d) :
    coefficientValue (∑ i ∈ s, w i) I = ∑ i ∈ s, coefficientValue (w i) I := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

lemma d_sum {ι : Type} (s : Finset ι) (w : ι → DistFormValue U E k) :
    exteriorDValue (∑ i ∈ s, w i) = ∑ i ∈ s, exteriorDValue (w i) := by
  apply coefficientExt
  intro I
  simp only [coefficient_sum, d_coeff, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem localLeibniz : LocalLeibniz.{u} := by
  intro d k p U E _ _ _ _ _ a w
  unfold wedge dWedge wedgeSucc
  rw [d_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun I _ => monomialLeibniz (component a I) (dx I) w


open MeasureTheory

lemma regular_symm (f g : TestSpace ℂ U) :
    regularDistribution U (⇑f) g = regularDistribution U (⇑g) f := by
  rw [regular_pairing d ℂ U f (f.contDiff.continuous.continuousOn.locallyIntegrableOn
    U.isOpen.measurableSet), regular_pairing d ℂ U g
    (g.contDiff.continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

lemma test_separation (f g : TestSpace ℂ U)
    (h : ∀ ψ : TestSpace ℂ U, regularDistribution U (⇑ψ) f = regularDistribution U (⇑ψ) g) :
    f = g := by
  have hf := f.contDiff.continuous.continuousOn (s := (U : Set (Space d)))
  have hg := g.contDiff.continuous.continuousOn (s := (U : Set (Space d)))
  have he : regularDistribution U (⇑f) = regularDistribution U (⇑g) := by
    apply ContinuousLinearMap.ext
    intro ψ
    rw [regular_symm f ψ, regular_symm g ψ, h]
  have ha := (regular_injectivity d ℂ U f g
    (hf.locallyIntegrableOn U.isOpen.measurableSet)
    (hg.locallyIntegrableOn U.isOpen.measurableSet)).mp he
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ U
  · exact Measure.eqOn_open_of_ae_eq ha U.isOpen hf hg hx
  · rw [f.zero_on_compl hx, g.zero_on_compl hx]

theorem transposeTransfer : TransposeTransfer.{u} := by
  intro d n U V A B h E _ _ _ T
  have he : A = B := by
    apply ContinuousLinearMap.ext
    intro φ
    exact test_separation _ _ fun ψ =>
      congrArg (fun S : TestSpace ℂ V →L[ℂ] ℂ => S φ) (h ψ)
  rw [he]


lemma reg_deriv (f : SmoothCoefficient ℂ U) (i : Fin d) (φ : TestSpace ℂ U) :
    regularDistribution U f.val (testPartialWord U [i] φ) =
      -regularDistribution U (coefficientPartial i f).val φ := by
  have hf := f.property.continuousOn.locallyIntegrableOn (μ := volume) U.isOpen.measurableSet
  have hg := (coefficientPartial i f).property.continuousOn.locallyIntegrableOn
    (μ := volume) U.isOpen.measurableSet
  simp only [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral hf,
    TestFunction.integralAgainstBilinCLM_eq_integral hg, ContinuousLinearMap.mul_apply']
  have he := integral_test_mul_partial U (f.property.of_le (by simp)) i φ
  exact (neg_neg _).symm.trans (congrArg Neg.neg he.symm)

lemma reg_sum (f : SmoothCoefficient ℂ U) (g a : Fin d → SmoothCoefficient ℂ U)
    (h : ∀ x ∈ U, f.val x = ∑ j, (a j).val x * (g j).val x)
    (φ : TestSpace ℂ U) :
    regularDistribution U f.val φ =
      ∑ j, regularDistribution U (g j).val (testMultiplier (a j) φ) := by
  have hf := f.property.continuousOn.locallyIntegrableOn (μ := volume) U.isOpen.measurableSet
  have hg (j : Fin d) := (g j).property.continuousOn.locallyIntegrableOn
    (μ := volume) U.isOpen.measurableSet
  simp only [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral hf,
    TestFunction.integralAgainstBilinCLM_eq_integral (hg _), ContinuousLinearMap.mul_apply']
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ U
      · dsimp only
        rw [h x hx, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [testMultiplier_apply]
        ring
      · simp [testMultiplier_apply, φ.zero_on_compl hx]
  · intro j _
    exact (testMultiplier (a j) φ).integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (hg j)


theorem scalarChain : ScalarChain.{u} := by
  intro d U V F hF hs L hL i a ha hi E _ _ _ _ _ T
  have pull (f : SmoothCoefficient ℂ U) (ψ : TestSpace ℂ V) :
      regularDistribution U f.val (L ψ) = regularDistribution V (f.val ∘ F) ψ :=
    congrArg (fun S : D V ℂ => S ψ) (hL f)
  apply ContinuousLinearMap.ext
  intro φ
  have he : L (testPartialWord V [i] φ) =
      ∑ j, testPartialWord U [j] (L (testMultiplier (a j) φ)) := by
    apply test_separation
    intro ψ
    let f : SmoothCoefficient ℂ U := ⟨ψ, ψ.contDiff.contDiffOn⟩
    let b : SmoothCoefficient ℂ V := ⟨f.val ∘ F, f.property.comp hs hF⟩
    let g : Fin d → SmoothCoefficient ℂ V := fun j =>
      ⟨(coefficientPartial j f).val ∘ F, (coefficientPartial j f).property.comp hs hF⟩
    have hc (x) (hx : x ∈ V) :
        (coefficientPartial i b).val x = ∑ j, (a j).val x * (g j).val x := by
      change fderiv ℝ (f.val ∘ F) x (coordinateVector d i) = _
      rw [fderiv_comp x ((f.property.contDiffAt (U.isOpen.mem_nhds (hF hx))).differentiableAt
        (by simp)) ((hs.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, ha x hx, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hr : ((((a j).val x).re : ℝ) : ℂ) = (a j).val x := by
        apply Complex.ext <;> simp [hi j x hx]
      rw [map_smul, Complex.real_smul, hr]
      rfl
    change regularDistribution U f.val _ = regularDistribution U f.val _
    rw [pull, reg_deriv b, reg_sum _ g a hc, map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [reg_deriv f, pull]
  rw [sum_apply]
  change -T (L (testPartialWord V [i] φ)) =
    ∑ j, -T (testPartialWord U [j] (L (testMultiplier (a j) φ)))
  rw [he, map_sum, Finset.sum_neg_distrib]


lemma d_add (v w : DistFormValue U E k) :
    exteriorDValue (v+w) = exteriorDValue v + exteriorDValue w := by
  apply coefficientExt
  intro I
  have h (J : Fin k → Fin d) :
      coefficientValue (v+w) J = coefficientValue v J + coefficientValue w J := rfl
  change _ = coefficientValue (exteriorDValue v) I + coefficientValue (exteriorDValue w) I
  simp only [d_coeff, h, map_add, smul_add, Finset.sum_add_distrib]

lemma d_zsmul (c : ℤ) (w : DistFormValue U E k) :
    exteriorDValue (c • w) = c • exteriorDValue w := by
  apply coefficientExt
  intro I
  change _ = c • coefficientValue (exteriorDValue w) I
  have he (J : Fin k → Fin d) :
      coefficientValue (c • w) J = c • coefficientValue w J := rfl
  simp only [d_coeff, he, map_zsmul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem exactLeibniz : ExactLeibniz.{u} := by
  intro d k U E _ _ _ _ _ f w
  have h := localSquare (times f w)
  have hz : times f (0 : DistFormValue U E (k+2)) = 0 := by
    apply AlternatingMap.ext
    intro v
    exact map_zero (mult f)
  rw [scalarLeibniz f w, d_add, scalarLeibniz f (exteriorDValue w), localSquare w, hz,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma d_append (w : DistFormValue U E k) (f : SmoothCoefficient ℂ U) :
    exteriorDValue (appendExact w f) = appendExact (exteriorDValue w) f := by
  unfold appendExact
  rw [d_zsmul, exactLeibniz f w, smul_neg, pow_succ, mul_neg_one, neg_smul]

theorem termChain : TermChain.{u} := by
  intro d p U V F hF hs L hL y ha hi E _ _ _ _ _ T I
  induction p with
  | zero =>
    rw [pullTerm, appendList, pullTermD]
    apply coefficientExt
    intro J
    rw [d_coeff, coefficient_sum]
    have hsum (g : Fin (0+0+1) → D V E) : (∑ j, g j) = g 0 := Fin.sum_univ_one g
    simp only [dfWedge, alt_coeff, hsum, Fin.val_zero, pow_zero, one_smul]
    exact scalarChain F hF hs L hL (J 0) (fun j => coefficientPartial (J 0) (y j))
      (ha (J 0)) (hi (J 0)) T
  | succ p ih =>
    rw [pullTerm, appendList, d_append, pullTermD]
    exact congrArg (fun w => appendExact w (y (I (Fin.last p)))) (ih (fun j => I j.castSucc))


lemma coord_deriv {F : Space d → Space d} (hs : ContDiffOn ℝ ∞ F U)
    (i j : Fin d) (x : Space d) (hx : x ∈ U) :
    (coefficientPartial i (coordinates hs j)).val x =
      (((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.repr
        (fderiv ℝ F x (coordinateVector d i)) j : ℝ) : ℂ) := by
  change fderiv ℝ (axis j ∘ F) x (coordinateVector d i) = _
  rw [fderiv_comp x (axis j).differentiableAt
    ((hs.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)),
    ContinuousLinearMap.fderiv]
  rfl

theorem expansionChain : ExpansionChain.{u} := by
  intro d p U V F hF hs L hL E _ _ _ _ _ w
  rw [d_sum]
  refine Finset.sum_congr rfl fun I _ =>
    termChain F hF hs L hL (coordinates hs) ?_ ?_ (coefficientValue w I) I
  · intro i x hx
    simp only [fun j => coord_deriv hs i j x hx, Complex.ofReal_re]
    exact ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr _).symm
  · intro i j x hx
    rw [coord_deriv hs i j x hx, Complex.ofReal_im]


section Density
open FrameChange Filter
open scoped Distributions Topology
variable (F : OpenPartialHomeomorph (Space d) (Space d))
  (hf : ContDiffOn ℝ ∞ F F.source) (hg : ContDiffOn ℝ ∞ F.symm F.target)

def jacWeight (x : Space d) : ℂ := ↑|(fderiv ℝ F.symm x).det|

include hf hg in
lemma jacWeight_smooth {x : Space d} (hx : x ∈ F.target) :
    ContDiffAt ℝ ∞ (jacWeight F) x := by
  have g := hg.contDiffAt (F.open_target.mem_nhds hx)
  have f := hf.contDiffAt (F.open_source.mem_nhds (F.map_target hx))
  have e : F ∘ F.symm =ᶠ[𝓝 x] id :=
    (F.open_target.eventually_mem hx).mono fun _ h => F.right_inv h
  have hc := fderiv_comp x (f.differentiableAt (by simp)) (g.differentiableAt (by simp))
  rw [e.fderiv_eq] at hc
  have hn : LinearMap.det (fderiv ℝ F.symm x).toLinearMap ≠ 0 := by
    intro hz
    have h := LinearMap.det_comp (fderiv ℝ F (F.symm x)).toLinearMap
      (fderiv ℝ F.symm x).toLinearMap
    change LinearMap.det ((fderiv ℝ F (F.symm x)).comp (fderiv ℝ F.symm x)).toLinearMap = _ at h
    rw [← hc, hz] at h
    simp at h
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((smoothDet (g.fderiv_right (m := ∞) (by simp))).abs hn)

open scoped Classical in
def transportTest (φ : Space d → ℂ) (x : Space d) : ℂ :=
  if x ∈ F.target then jacWeight F x * φ (F.symm x) else 0

variable {K : Compacts (Space d)} (hk : (K : Set (Space d)) ⊆ F.source)

def movedSupport (h : (K : Set (Space d)) ⊆ F.source) : Compacts (Space d) :=
  ⟨F '' (K : Set (Space d)), K.isCompact.image_of_continuousOn (F.continuousOn.mono h)⟩

lemma movedSupport_sub (h : (K : Set (Space d)) ⊆ F.source) :
    (movedSupport F h : Set (Space d)) ⊆ dom F.symm := by
  rintro _ ⟨x,hx,rfl⟩
  exact F.map_source (h hx)

include hk in
lemma transport_zero (φ : 𝓓_{K}(Space d,ℂ)) {x} (hx : x ∉ movedSupport F hk) :
    transportTest F φ x = 0 := by
  unfold transportTest
  split
  next h => rw [φ.zero_on_compl (fun h' => hx ⟨_,h',F.right_inv h⟩), Pi.zero_apply, mul_zero]
  next => rfl

include hf hg hk in
lemma transport_joint (x : Space d) :
    Joint (fun φ : 𝓓_{K}(Space d,ℂ) => transportTest F φ) x := by
  by_cases hx : x ∈ F.target
  · let A := fun y => (ContinuousLinearMap.mul ℝ ℂ) (jacWeight F y)
    have hA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y :=
      (F.open_target.eventually_mem hx).mono fun y hy =>
        (ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.comp y (jacWeight_smooth F hf hg hy)
    have hG : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F.symm y :=
      (F.open_target.eventually_mem hx).mono fun y hy =>
        hg.contDiffAt (F.open_target.mem_nhds hy)
    apply ((joint_fixed K (F.symm x)).weighted hG hA).congr
    filter_upwards [F.open_target.eventually_mem hx] with y hy φ
    exact ite_eq_left hy
  · apply joint_zero.congr
    filter_upwards [(movedSupport F hk).isCompact.isClosed.isOpen_compl.mem_nhds
      (show x ∉ movedSupport F hk from fun h => hx (movedSupport_sub F hk h))] with y hy φ
    exact transport_zero F hk φ hy

def transportStage (h : (K : Set (Space d)) ⊆ F.source)
    (φ : 𝓓_{K}(Space d,ℂ)) : 𝓓_{movedSupport F h}(Space d,ℂ) :=
  ⟨transportTest F φ,
   contDiff_iff_contDiffAt.mpr fun x => (transport_joint F hf hg h x).1.self_of_nhds φ,
   fun _ hx => transport_zero F h φ hx⟩

def transported (φ : TestSpace ℂ (dom F)) : TestSpace ℂ (dom F.symm) :=
  let K : Compacts (Space d) := ⟨tsupport φ, φ.hasCompactSupport⟩
  let h : (K : Set (Space d)) ⊆ F.source := φ.tsupport_subset
  TestFunction.ofSupportedIn (movedSupport_sub F h) (transportStage F hf hg h
    ⟨φ,φ.contDiff,fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩)

def densityMap : TestSpace ℂ (dom F) →L[ℂ] TestSpace ℂ (dom F.symm) := by
  refine TestFunction.mkCLM ℂ (transported F hf hg) ?_ ?_ ?_
  · intro φ ψ
    apply TestFunction.ext
    intro x
    change transportTest F (⇑(φ+ψ)) x = transportTest F φ x + transportTest F ψ x
    unfold transportTest
    split <;> simp [mul_add]
  · intro c φ
    apply TestFunction.ext
    intro x
    change transportTest F (⇑(c • φ)) x = c • transportTest F φ x
    unfold transportTest
    split <;> simp [mul_left_comm]
  · intro K h
    have hc : Continuous (transportStage F hf hg (K := K) h) :=
      continuous_fixed (transport_joint F hf hg h)
    exact (TestFunction.continuous_ofSupportedIn (movedSupport_sub F h)).comp hc

include hf hg in
lemma scalar_of_density (L : TestSpace ℂ (dom F) →L[ℂ] TestSpace ℂ (dom F.symm))
    (hL : DensityTranspose F L) : ScalarPull F L := by
  intro f
  apply ContinuousLinearMap.ext
  intro φ
  have hd : ∀ x ∈ F.symm.source, HasFDerivAt F.symm (fderiv ℝ F.symm x) x :=
    fun x hx => ((hg.contDiffAt (F.open_target.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hft := f.property.continuousOn.locallyIntegrableOn (μ := volume) F.open_target.measurableSet
  have hfs := (f.property.comp hf (fun _ h => F.map_source h)).continuousOn.locallyIntegrableOn
    (μ := volume) F.open_source.measurableSet
  rw [ContinuousLinearMap.comp_apply, regular_pairing d ℂ (dom F.symm) _ hft,
    regular_pairing d ℂ (dom F) _ hfs]
  change (∫ x in F.target, f.val x * L φ x) =
    ∫ x in F.symm.target, (f.val ∘ F) x * φ x
  rw [integral_target_eq_integral_abs_det_fderiv_smul volume hd]
  apply setIntegral_congr_fun F.open_target.measurableSet
  intro x hx
  dsimp only
  rw [hL φ x hx, Function.comp_apply, F.right_inv hx, Complex.real_smul]
  ring

theorem scalarDiffeomorphism : ScalarDiffeomorphism := by
  intro d F hf hg
  have hl : DensityTranspose F (densityMap F hf hg) := by
    intro φ x hx
    change transportTest F φ x = _
    exact ite_eq_left hx
  refine ⟨densityMap F hf hg, ⟨hl, scalar_of_density F hf hg _ hl⟩, ?_⟩
  intro L h
  apply ContinuousLinearMap.ext
  intro φ
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ F.target
  · rw [h.1 φ x hx, hl φ x hx]
  · rw [(L φ).zero_on_compl hx, (densityMap F hf hg φ).zero_on_compl hx]

end Density

section Coframe

def partialForm (i : Fin d) (w : DistFormValue U E k) :=
  (coeffPartialValue i).compAlternatingMap w

lemma insert_coeff (i : Fin d) (w : DistFormValue U E (k+1)) (I : Fin k → Fin d) :
    coefficientValue (insertAxis i w) I = coefficientValue w (Fin.cons i I) := by
  unfold coefficientValue insertAxis
  rw [AlternatingMap.curryLeft_apply_apply]
  apply congrArg w
  funext j
  cases j using Fin.cases <;> simp [Matrix.vecCons]

lemma insert_alt (i : Fin d) (A : Fin d → Module.End ℂ (D U E))
    (w : DistFormValue U E (k+1)) :
    insertAxis i (altOp A w) =
      (A i).compAlternatingMap w - altOp A (insertAxis i w) := by
  apply coefficientExt
  intro I
  change _ = A i (coefficientValue w I) - coefficientValue (altOp A (insertAxis i w)) I
  rw [insert_coeff, alt_coeff, alt_coeff, Fin.sum_univ_succ]
  have he (j : Fin (k+1)) :
      j.succ.removeNth (α := fun _ => Fin d) (Fin.cons i I) = Fin.cons i (j.removeNth I) :=
    Fin.cons_comp_succ_succAbove i I j
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero,
    Fin.tail_cons, Fin.cons_succ, he, insert_coeff, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

def altLinear (A : Fin d → Module.End ℂ (D U E)) :
    DistFormValue U E k →ₗ[ℂ] DistFormValue U E (k+1) where
  toFun := altOp A
  map_add' v w := by
    apply coefficientExt
    intro I
    change _ = coefficientValue (altOp A v) I + coefficientValue (altOp A w) I
    have h (J : Fin k → Fin d) :
        coefficientValue (v+w) J = coefficientValue v J + coefficientValue w J := rfl
    simp only [alt_coeff, h, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    apply coefficientExt
    intro I
    change _ = c • coefficientValue (altOp A w) I
    have h (J : Fin k → Fin d) :
        coefficientValue (c • w) J = c • coefficientValue w J := rfl
    simp only [alt_coeff, h, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

def diffLM : DistFormValue U E k →ₗ[ℂ] DistFormValue U E (k+1) :=
  altLinear coeffPartialValue

def leftLM (f : SmoothCoefficient ℂ U) :
    DistFormValue U E k →ₗ[ℂ] DistFormValue U E (k+1) :=
  altLinear fun i => mult (coefficientPartial i f)

lemma left_anti (a b : SmoothCoefficient ℂ U) (w : DistFormValue U E k) :
    leftLM a (leftLM b w) = -leftLM b (leftLM a w) := by
  apply anticomm (U := U) (E := E) (fun i => mult (coefficientPartial i a))
    (fun j => mult (coefficientPartial j b)) _ w
  intro i j T
  apply ContinuousLinearMap.ext
  intro φ
  change T (testMultiplier _ (testMultiplier _ φ)) = T (testMultiplier _ (testMultiplier _ φ))
  apply congrArg T
  apply TestFunction.ext
  intro x
  simp only [testMultiplier_apply, mul_left_comm]

variable {V : Opens (Space d)} (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U)
  (y : Fin d → SmoothCoefficient ℂ V)

lemma pull_succ (w : DistFormValue U E (k+1)) :
    coframePull L y (k+1) w =
      ((k : ℂ)+1)⁻¹ • ∑ i, leftLM (y i) (coframePull L y k (insertAxis i w)) := by
  rw [coframePull]
  rfl

lemma pull_sub (v w : DistFormValue U E k) :
    coframePull L y k (v-w) = coframePull L y k v - coframePull L y k w := by
  induction k with
  | zero =>
    rw [coframePull, coframePull, coframePull, ← map_sub]
    rfl
  | succ k ih =>
    have h (i : Fin d) : insertAxis i (v-w) = insertAxis i v - insertAxis i w := by
      apply AlternatingMap.ext
      intro m
      rfl
    simp only [pull_succ, h, ih, map_sub, Finset.sum_sub_distrib, smul_sub]

lemma diff_left (a : SmoothCoefficient ℂ V) (w : DistFormValue V E k) :
    diffLM (leftLM a w) = -leftLM a (diffLM w) := exactLeibniz a w

lemma insert_partial (i j : Fin d) (w : DistFormValue U E (k+1)) :
    insertAxis i (partialForm j w) = partialForm j (insertAxis i w) := by
  apply AlternatingMap.ext
  intro v
  rfl

variable (base : ∀ w : DistFormValue U E 0,
    diffLM (coframePull L y 0 w) =
      ∑ i, leftLM (y i) (coframePull L y 0 (partialForm i w)))

include base in
lemma diff_pull (w : DistFormValue U E k) :
    diffLM (coframePull L y k w) =
      ∑ i, leftLM (y i) (coframePull L y k (partialForm i w)) := by
  induction k with
  | zero => exact base w
  | succ k ih =>
    simp only [pull_succ, map_smul, map_sum, diff_left, ih, insert_partial]
    rw [← Finset.smul_sum, Finset.sum_comm (f := fun i j =>
      leftLM (y i) (leftLM (y j) (coframePull L y k (partialForm i (insertAxis j w)))))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => neg_eq_iff_eq_neg.mpr (left_anti _ _ _)


lemma insert_diff (i : Fin d) (w : DistFormValue U E (k+1)) :
    insertAxis i (diffLM w) = partialForm i w - diffLM (insertAxis i w) :=
  insert_alt i coeffPartialValue w

lemma insert_diff_zero (i : Fin d) (w : DistFormValue U E 0) :
    insertAxis i (diffLM w) = partialForm i w := by
  apply coefficientExt
  intro I
  rw [insert_coeff]
  change coefficientValue (exteriorDValue w) _ = _
  rw [d_coeff, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons]
  rfl

include base in
lemma pull_diff (w : DistFormValue U E k) :
    coframePull L y (k+1) (diffLM w) = diffLM (coframePull L y k w) := by
  induction k with
  | zero =>
    rw [pull_succ, base]
    simp only [insert_diff_zero, Nat.cast_zero, zero_add, inv_one, one_smul]
  | succ k ih =>
    rw [pull_succ]
    simp only [insert_diff, pull_sub, ih, map_sub, Finset.sum_sub_distrib]
    rw [← diff_pull L y base w]
    have h : ((k : ℂ) + 1) • diffLM (coframePull L y (k+1) w) =
        -∑ i, leftLM (y i) (diffLM (coframePull L y k (insertAxis i w))) := by
      rw [pull_succ, map_smul, smul_inv_smul₀ (by exact_mod_cast Nat.succ_ne_zero k)]
      simp only [map_sum, diff_left, Finset.sum_neg_distrib]
    have scale (a : ℂ) (v : DistFormValue V E (k+1+1)) : v + a • v = (a+1) • v := by
      rw [add_smul, one_smul]
      exact add_comm _ _
    rw [← neg_neg (∑ i, leftLM (y i) (diffLM (coframePull L y k (insertAxis i w)))),
      ← h, sub_neg_eq_add, scale, Nat.cast_succ]
    exact inv_smul_smul₀ (by exact_mod_cast Nat.succ_ne_zero (k+1)) _

theorem localNaturality : LocalNaturality.{u} := by
  intro d F hf hg
  obtain ⟨L, ⟨hL, hp⟩, _⟩ := scalarDiffeomorphism F hf hg
  refine ⟨L,hL,?_⟩
  intro E _ _ _ _ _ k w
  apply Eq.symm
  apply pull_diff L (coordinates (V := dom F) hf) _ w
  intro v
  have h := termChain F (fun _ h => F.map_source h) hf L hp (coordinates (V := dom F) hf)
    (fun i x hx => by
      simp only [fun j => coord_deriv (U := dom F) hf i j x hx, Complex.ofReal_re]
      exact ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.sum_repr _).symm)
    (fun i j x hx => by rw [coord_deriv (U := dom F) hf i j x hx, Complex.ofReal_im])
    (v (fun _ => 0)) (Fin.elim0 : Fin 0 → Fin d)
  rw [pullTerm, appendList, pullTermD] at h
  simp only [coframePull]
  exact h

end Coframe

section Charts
open D01_03Spec
variable {B C : Charts (Space d)}

lemma smooth_coord {F : B.M ≃ₜ C.M} (hF : Smooth F) (i : B.I) (j : C.I) :
    ContDiffOn ℝ ∞ (coord F i j) (coord F i j).source := by
  intro x hx
  have h := hF i j _ ((B.chart i).map_target hx.1) hx.2
  rw [(B.chart i).right_inv (show x ∈ (B.chart i).target from hx.1)] at h
  exact h.contDiffWithinAt

lemma pulls_d {F : B.M ≃ₜ C.M} (hg : Smooth F.symm)
    {w : Family C E k} {v : Family B E k} (hw : PullsForm F w v) :
    PullsForm F (localD w) (localD v) := by
  intro i j
  obtain ⟨hf,L,hl,h⟩ := hw i j
  have hi : ContDiffOn ℝ ∞ (coord F i j).symm (coord F i j).target :=
    smooth_coord hg j i
  have hp := scalar_of_density (coord F i j) hf hi L hl
  obtain ⟨N,hn,hN⟩ := localNaturality.{u} (coord F i j) hf hi
  obtain ⟨_,_,hu⟩ := scalarDiffeomorphism (coord F i j) hf hi
  have he : L = N := (hu L ⟨hl,hp⟩).trans
    (hu N ⟨hn, scalar_of_density _ hf hi N hn⟩).symm
  subst N
  refine ⟨hf,L,hl,?_⟩
  dsimp only [localD]
  rw [← restriction _ (v i), ← restriction _ (w j), h, hN]

theorem chartDifferential : ChartDifferential.{u} := by
  intro d k B E _ _ _ _ _ w hw
  refine ⟨pulls_d (F := Homeomorph.refl B.M) (D01_03.smoothId B) hw, ?_, ?_⟩
  · funext i
    exact localSquare (w i)
  · intro C F _ hg v hv
    exact pulls_d hg hv


lemma transport_coord (F : B.M ≃ₜ C.M) (i j : C.I) :
    coord (B := transportedCharts B C F) (C := C) F i j =
      coord (B := C) (C := C) (Homeomorph.refl C.M) i j := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change C.chart j (F (F.symm ((C.chart i).symm x))) = C.chart j ((C.chart i).symm x)
    rw [F.apply_symm_apply]
  · intro x
    change C.chart i (F (F.symm ((C.chart j).symm x))) = C.chart i ((C.chart j).symm x)
    rw [F.apply_symm_apply]
  · ext x
    change (x ∈ (C.chart i).target ∧ F (F.symm ((C.chart i).symm x)) ∈ (C.chart j).source) ↔
      (x ∈ (C.chart i).target ∧ (C.chart i).symm x ∈ (C.chart j).source)
    rw [F.apply_symm_apply]

lemma transport_pull (F : B.M ≃ₜ C.M) {w : Family C E k} (hw : Compatible w) :
    PullsForm (B := transportedCharts B C F) (C := C) F w (fun i => w i) := by
  intro i j
  let R := fun (g : OpenPartialHomeomorph (Space d) (Space d)) =>
    ∀ (hi : dom g ≤ chartOpen C i) (hj : dom g.symm ≤ chartOpen C j),
    ∃ (h : ContDiffOn ℝ ∞ g g.source) (L : TestSpace ℂ (dom g) →L[ℂ] TestSpace ℂ (dom g.symm)),
      DensityTranspose g L ∧ restrict hi (w i) =
        coframePull L (coordinates (V := dom g) h) k (restrict hj (w j))
  have h : R (coord (B := transportedCharts B C F) (C := C) F i j) := by
    rw [transport_coord (B := B) (C := C) F i j]
    intro _ _
    exact hw i j
  exact h (fun _ hx => hx.1) (fun _ hx => hx.1)

theorem transportedNaturality : TransportedNaturality.{u} := by
  intro d k B C E _ _ _ _ _ F hf hg A
  refine ⟨?_, ?_, ?_⟩
  · intro i j p hi hj
    exact hf i j p hi hj
  · intro i j p hi hj
    have h := hg i j (F p) hi (by rw [F.symm_apply_apply]; exact hj)
    exact h
  · intro w hw
    have hp := transport_pull (B := B) F hw
    refine ⟨fun i => w i, ?_, fun _ => rfl, hp, ?_⟩
    · intro i j
      exact hp i j
    · exact transport_pull (B := B) F (chartDifferential w hw).1

end Charts

section Components
def ins (i : Fin d) : DistFormValue U E (k+1) →ₗ[ℂ] DistFormValue U E k where
  toFun := insertAxis i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mulLM (a : SmoothCoefficient ℂ U) :
    DistFormValue U E k →ₗ[ℂ] DistFormValue U E k where
  toFun := times a
  map_add' v w := by
    apply AlternatingMap.ext
    intro m
    exact map_add (mult a) (v m) (w m)
  map_smul' c w := by
    apply AlternatingMap.ext
    intro m
    exact map_smul (mult a) c (w m)

lemma ins_anti (i j : Fin d) (w : DistFormValue U E (k+2)) :
    insertAxis i (insertAxis j w) = -insertAxis j (insertAxis i w) := by
  let b := Pi.basisFun ℂ (Fin d)
  have h := w.curryLeft_same (b j + b i)
  simp only [map_add, AlternatingMap.curryLeft_add, LinearMap.add_apply,
    AlternatingMap.curryLeft_same, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

lemma ins_left (i : Fin d) (a : SmoothCoefficient ℂ U) (w : DistFormValue U E (k+1)) :
    ins i (leftLM a w) = mulLM (coefficientPartial i a) w - leftLM a (ins i w) :=
  insert_alt i (fun j => mult (coefficientPartial j a)) w

lemma ins_left_zero (i : Fin d) (a : SmoothCoefficient ℂ U) (w : DistFormValue U E 0) :
    ins i (leftLM a w) = mulLM (coefficientPartial i a) w := by
  apply coefficientExt
  intro I
  change coefficientValue (insertAxis i (dfWedge a w)) I = _
  rw [insert_coeff, dfWedge, alt_coeff, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons]
  rfl

lemma mul_left (a b : SmoothCoefficient ℂ U) (w : DistFormValue U E k) :
    mulLM a (leftLM b w) = leftLM b (mulLM a w) := by
  have he (v : DistFormValue U E k) (J : Fin k → Fin d) :
      coefficientValue (mulLM a v) J = mult a (coefficientValue v J) := rfl
  apply coefficientExt
  intro I
  change mult a (coefficientValue (dfWedge b w) I) = coefficientValue (dfWedge b (mulLM a w)) I
  simp only [dfWedge, alt_coeff, he, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply ContinuousLinearMap.ext
  intro φ
  let T := coefficientValue w (j.removeNth I)
  change T (testMultiplier _ (testMultiplier _ φ)) = T (testMultiplier _ (testMultiplier _ φ))
  apply congrArg T
  apply TestFunction.ext
  intro x
  simp only [testMultiplier_apply, mul_left_comm]

variable {V : Opens (Space d)} (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U)
  (y : Fin d → SmoothCoefficient ℂ V)

lemma pull_neg (v : DistFormValue U E k) :
    coframePull L y k (-v) = -coframePull L y k v := by
  have h := pull_sub L y v v
  rw [sub_self,sub_self] at h
  simpa only [h,zero_sub] using pull_sub L y 0 v

lemma insert_pull (w : DistFormValue U E (k+1)) (i : Fin d) :
    ins i (coframePull L y (k+1) w) =
      ∑ j, mulLM (coefficientPartial i (y j)) (coframePull L y k (insertAxis j w)) := by
  induction k with
  | zero =>
    rw [pull_succ]
    simp only [map_sum, ins_left_zero, Nat.cast_zero, zero_add, inv_one, one_smul]
  | succ k ih =>
    let S := ∑ j, mulLM (coefficientPartial i (y j)) (coframePull L y (k+1) (insertAxis j w))
    have hS : ((k : ℂ)+1) • S =
        -∑ j, leftLM (y j) (ins i (coframePull L y (k+1) (insertAxis j w))) := by
      unfold S
      simp_rw [ih]
      simp only [pull_succ, map_smul, map_sum, mul_left]
      rw [← Finset.smul_sum, smul_inv_smul₀ (by exact_mod_cast Nat.succ_ne_zero k),
        Finset.sum_comm, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [ins_anti, pull_neg, map_neg, map_neg]
    rw [pull_succ, map_smul, map_sum]
    simp only [ins_left, Finset.sum_sub_distrib]
    rw [sub_eq_add_neg, ← hS]
    change ((↑(k+1 : ℕ) : ℂ)+1)⁻¹ • (S + ((k : ℂ)+1) • S) = S
    have scale : S + ((k : ℂ)+1) • S = ((k : ℂ)+1+1) • S := by
      rw [add_smul (↑k+1 : ℂ) 1 S, one_smul]
      exact add_comm _ _
    rw [scale, Nat.cast_succ]
    exact inv_smul_smul₀ (by exact_mod_cast Nat.succ_ne_zero (k+1)) _

theorem pullComponents : PullComponents.{u} := by
  intro d k U V E _ _ _ _ _ L y w i
  exact insert_pull L y w i

end Components

lemma weight_cons (y : Fin d → SmoothCoefficient ℂ U) (i j : Fin d)
    (I J : Fin k → Fin d) (φ : TestSpace ℂ U) :
    testMultiplier (weightSlots y (Fin.cons i I) (Fin.cons j J)) φ =
      testMultiplier (weightSlots y I J) (testMultiplier (coefficientPartial i (y j)) φ) := by
  apply TestFunction.ext
  intro x
  simp only [testMultiplier_apply, weightSlots, jacEntry, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  ring

theorem tensorPull : TensorPull.{u} := by
  intro d k U V E _ _ _ _ _ L y w I φ
  induction k generalizing φ with
  | zero =>
    have hφ (J : Fin 0 → Fin d) : testMultiplier (weightSlots y I J) φ = φ := by
      apply TestFunction.ext
      intro x
      simp [weightSlots, jacEntry]
    rw [Fintype.sum_unique, hφ, coframePull]
    change w (fun _ => 0) (L φ) = w _ (L φ)
    congr 2
    exact Subsingleton.elim _ _
  | succ k ih =>
    let i := I 0
    let K := Fin.tail I
    have e : I = Fin.cons i K := (Fin.cons_self_tail I).symm
    rw [e, ← insert_coeff, pullComponents L y w i, coefficient_sum, sum_apply]
    let q := Fin.consEquiv (n := k) (fun _ => Fin d)
    rw [← Equiv.sum_comp q (fun J => coefficientValue w J
      (L (testMultiplier (weightSlots y (Fin.cons i K) J) φ))), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    change coefficientValue (coframePull L y k (insertAxis j w)) K
        (testMultiplier (coefficientPartial i (y j)) φ) = _
    rw [ih]
    apply Finset.sum_congr rfl
    intro J _
    rw [insert_coeff]
    change _ = coefficientValue w (Fin.cons j J)
      (L (testMultiplier (weightSlots y (Fin.cons i K) (Fin.cons j J)) φ))
    rw [weight_cons]


open D01_03Spec ManifoldTestsSpec
section Tensor
variable {B : Charts (Space d)} {i j l : B.I} {p : B.M}

lemma component_self (hi : p ∈ (B.chart i).source) (r s : Fin d) :
    componentChange B i i p r s = if r = s then 1 else 0 := by
  have h : (B.chart i) ∘ (B.chart i).symm =ᶠ[nhds (B.chart i p)] id :=
    ((B.chart i).open_target.eventually_mem ((B.chart i).map_source hi)).mono
      fun _ hx => (B.chart i).right_inv hx
  rw [componentChange, h.fderiv_eq, fderiv_id]
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  change ((b.repr (b r) s : ℝ) : ℂ) = _
  split <;> simp_all

lemma component_comp (hi : p ∈ (B.chart i).source) (hj : p ∈ (B.chart j).source)
    (hl : p ∈ (B.chart l).source) (r s : Fin d) :
    componentChange B i l p r s =
      ∑ a, componentChange B j l p r a * componentChange B i j p a s := by
  let f := (B.chart j) ∘ (B.chart l).symm
  let g := (B.chart i) ∘ (B.chart j).symm
  have hf : f (B.chart l p) = B.chart j p := congrArg _ ((B.chart l).left_inv hl)
  have he : g ∘ f =ᶠ[nhds (B.chart l p)] (B.chart i) ∘ (B.chart l).symm := by
    have h := (B.chart l).continuousAt_symm ((B.chart l).map_source hl)
    filter_upwards [h.preimage_mem_nhds ((B.chart j).open_source.mem_nhds
      (show (B.chart l).symm (B.chart l p) ∈ (B.chart j).source by rwa [(B.chart l).left_inv hl]))]
      with x hx
    exact congrArg (B.chart i) ((B.chart j).left_inv hx)
  have hc := fderiv_comp (B.chart l p) (f := f) (g := g)
    (by rw [hf]; exact (B.smooth j i p hj hi).differentiableAt (by simp))
    ((B.smooth l j p hl hj).differentiableAt (by simp))
  rw [he.fderiv_eq, hf] at hc
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let v := fderiv ℝ f (B.chart l p) (coordinateVector d r)
  rw [componentChange, hc, ContinuousLinearMap.comp_apply]
  change axis s (fderiv ℝ g (B.chart j p) v) = _
  conv_lhs => rw [← b.sum_repr v, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, map_smul, Complex.real_smul]
  rfl

lemma component_smooth (hi : p ∈ (B.chart i).source) (hj : p ∈ (B.chart j).source)
    (r s : Fin d) : ContDiffAt ℝ ∞ (fun x =>
      componentChange B i j ((B.chart i).symm x) r s) (B.chart i p) := by
  have h := B.smooth i j p hi hj
  have g := (B.smooth j i p hj hi).fderiv_right (m := ∞) (by simp)
  have he : ((B.chart j) ∘ (B.chart i).symm) (B.chart i p) = B.chart j p :=
    congrArg _ ((B.chart i).left_inv hi)
  rw [← he] at g
  exact (axis s).contDiff.contDiffAt.comp _ ((g.comp _ h).clm_apply contDiffAt_const)

theorem tensorBundleLaw : TensorBundleLaw := by
  intro d B k
  refine ⟨?_,?_,?_⟩
  · intro i p hi
    apply Matrix.ext
    intro I J
    rw [Matrix.one_apply]
    change (∏ r, componentChange B i i p (I r) (J r)) = _
    by_cases e : I = J
    · subst J
      simp [component_self (B := B) hi]
    · rw [ite_eq_right e]
      obtain ⟨r,hr⟩ := Function.ne_iff.mp e
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [component_self (B := B) hi, ite_eq_right hr])
  · intro i j l p hi hj hl
    apply Matrix.ext
    intro I J
    rw [Matrix.mul_apply]
    change (∑ P : Slots d k, (∏ r, componentChange B j l p (I r) (P r)) *
      ∏ r, componentChange B i j p (P r) (J r)) = ∏ r, componentChange B i l p (I r) (J r)
    simp only [component_comp (B := B) hi hj hl, Fintype.prod_sum, Finset.prod_mul_distrib]
  · intro i j p hi hj I J
    apply contDiffAt_prod (t := Finset.univ) (f := fun r x =>
      componentChange B i j ((B.chart i).symm x) (I r) (J r))
    intro r _
    exact component_smooth (B := B) hi hj _ _

end Tensor
open FrameChangeSpec
section Glue
open scoped Matrix
variable {B : Charts (Space d)} {i j : B.I}

def piece (ψ : Local U (Slots d k)) (I : Slots d k) : TestSpace ℂ U :=
  TestFunction.postcompCLM (ContinuousLinearMap.proj (R := ℂ) I) ψ

lemma column_eq (w : DistFormValue U E k) (ψ : Local U (Slots d k)) :
    columnAction w ψ = ∑ I, coefficientValue w I (piece ψ I) := by
  rw [columnAction, sum_apply]
  rfl

lemma column_restrict {V : Opens (Space d)} (h : V ≤ U) (w : DistFormValue U E k)
    (ψ : Local U (Slots d k)) (φ : Local V (Slots d k)) (he : (⇑ψ) = ⇑φ) :
    columnAction (restrict h w) φ = columnAction w ψ := by
  rw [column_eq, column_eq]
  apply Finset.sum_congr rfl
  intro I _
  change coefficientValue w I (zeroExtension ℂ h (piece φ I)) = _
  apply congrArg ⇑(coefficientValue w I)
  apply TestFunction.ext
  intro x
  simp only [zeroExtension, TestFunction.monoCLM_apply, le_refl, h, and_self, ite_true]
  exact congrArg (fun f : Space d → Slots d k → ℂ => f x I) he.symm

abbrev overlapMap (B : Charts (Space d)) (i j : B.I) :=
  coord (B := B) (C := B) (Homeomorph.refl B.M) i j

lemma common_support {ψ : Local (chartOpen B i) (Slots d k)}
    {φ : Local (chartOpen B j) (Slots d k)} {f : tests (dualDensity (tensorBundle B k))}
    (hψ : RepresentsColumn (B := B) i ψ f) (hφ : RepresentsColumn (B := B) j φ f) :
    tsupport ψ ⊆ (overlapMap B i j).source := by
  let K := (B.chart j).symm '' tsupport φ
  have hK : IsCompact K :=
    φ.hasCompactSupport.image_of_continuousOn ((B.chart j).symm.continuousOn.mono φ.tsupport_subset)
  have hsub : K ⊆ (B.chart j).source := by
    rintro _ ⟨y,hy,rfl⟩
    exact (B.chart j).map_target (φ.tsupport_subset hy)
  have hz (p : B.M) (hp : p ∉ K) : f.val i p = 0 := by
    by_cases hj : p ∈ (B.chart j).source
    · by_cases hi : p ∈ (B.chart i).source
      · have hn : B.chart j p ∉ tsupport φ := fun h => hp ⟨_,h,(B.chart j).left_inv hj⟩
        rw [f.property.2.2.1 j i p hj hi, (hφ p).1 hj,
          image_eq_zero_of_notMem_tsupport hn, Matrix.mulVec_zero]
      · exact f.property.1 i p hi
    · exact (hφ p).2 hj i
  intro x hx
  have ht := ψ.tsupport_subset hx
  refine ⟨ht, hsub ?_⟩
  by_contra hn
  have he := ((B.chart i).continuousAt_symm ht).preimage_mem_nhds
    (hK.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨y,⟨hyt,hyK⟩,hy⟩ := mem_closure_iff_nhds.mp hx _
    (Filter.inter_mem ((B.chart i).open_target.mem_nhds ht) he)
  apply hy
  have h := (hψ ((B.chart i).symm y)).1 ((B.chart i).map_target hyt)
  rw [(B.chart i).right_inv hyt] at h
  exact h.symm.trans (hz _ hyK)

lemma jacEntry_change (h : ContDiffOn ℝ ∞ (overlapMap B i j) (overlapMap B i j).source)
    (I J : Slots d k) (p : B.M) (hi : p ∈ (B.chart i).source) (hj : p ∈ (B.chart j).source) :
    jacEntry (coordinates (V := dom (overlapMap B i j)) h) (B.chart i p) I J =
      tensorBundle B k j i p I J := by
  have hx : B.chart i p ∈ dom (overlapMap B i j) := by
    refine ⟨(B.chart i).map_source hi, ?_⟩
    change (B.chart i).symm (B.chart i p) ∈ (B.chart j).source
    rwa [(B.chart i).left_inv hi]
  unfold jacEntry
  change _ = ∏ r, componentChange B j i p (I r) (J r)
  apply Finset.prod_congr rfl
  intro r _
  rw [coord_deriv (U := dom (overlapMap B i j)) h _ _ _ hx]
  rfl


lemma column_pull {V : Opens (Space d)} (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U)
    (y : Fin d → SmoothCoefficient ℂ V) (w : DistFormValue U E k)
    (ψ : Local V (Slots d k)) (φ : Local U (Slots d k))
    (h : ∀ J x, x ∈ U → φ x J =
      ∑ I, L (testMultiplier (weightSlots y I J) (piece ψ I)) x) :
    columnAction (coframePull L y k w) ψ = columnAction w φ := by
  rw [column_eq, column_eq]
  simp_rw [tensorPull L y w]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← map_sum]
  apply congrArg ⇑(coefficientValue w J)
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ U
  · let ev : TestSpace ℂ U →+ ℂ := ⟨⟨fun f => f x, rfl⟩,fun _ _ => rfl⟩
    change ev _ = φ x J
    rw [map_sum, h J x hx]
    rfl
  · rw [TestFunction.zero_on_compl _ hx, TestFunction.zero_on_compl _ hx]


lemma column_overlap {ψ : Local (chartOpen B i) (Slots d k)}
    {φ : Local (chartOpen B j) (Slots d k)} {f : tests (dualDensity (tensorBundle B k))}
    (hψ : RepresentsColumn (B := B) i ψ f) (hφ : RepresentsColumn (B := B) j φ f)
    (w : Family B E k) (hw : Compatible w) :
    columnAction (w i) ψ = columnAction (w j) φ := by
  let g := overlapMap B i j
  let χ : Local (dom g) (Slots d k) :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, common_support hψ hφ⟩
  let θ : Local (dom g.symm) (Slots d k) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, common_support hφ hψ⟩
  have hi : dom g ≤ chartOpen B i := fun _ hx => hx.1
  have hj : dom g.symm ≤ chartOpen B j := fun _ hx => hx.1
  obtain ⟨hs,L,hL,h⟩ := hw i j
  rw [← column_restrict hi (w i) ψ χ rfl, ← column_restrict hj (w j) φ θ rfl, h]
  apply column_pull
  intro J x hx
  let p := (B.chart j).symm x
  have hpj : p ∈ (B.chart j).source := (B.chart j).map_target hx.1
  have hpi : p ∈ (B.chart i).source := hx.2
  have he : B.chart j p = x := (B.chart j).right_inv hx.1
  have e := f.property.2.2.1 i j p hpi hpj
  rw [(hψ p).1 hpi, (hφ p).1 hpj, he] at e
  change φ x J = _
  rw [e]
  change (jac (atlas B) j i p • (tensorBundle B k j i p)ᵀ).mulVec (ψ (B.chart i p)) J = _
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro I _
  rw [hL _ x hx, testMultiplier_apply]
  change (jac (atlas B) j i p * tensorBundle B k j i p I J) * ψ (B.chart i p) I =
    (↑|(fderiv ℝ g.symm x).det| : ℂ) *
      (jacEntry (coordinates (V := dom g) hs) (B.chart i p) I J * ψ (B.chart i p) I)
  rw [jacEntry_change (B := B) (i := i) (j := j) hs I J p hpi hpj, mul_assoc]
  congr 1
  unfold jac
  change (↑|(fderiv ℝ g.symm (B.chart j p)).det| : ℂ) = _
  rw [he]

theorem chartGluing : ChartGluing.{u} := by
  intro d k B E _ _ _ _ _ _ _ _ w hw
  have hb := FrameChange.cocycle (tensorBundle B k) (tensorBundleLaw B k)
  apply SectionGlue.bundleGlue (dualDensity (tensorBundle B k)) hb
    (ι := B.I) id (chartOpen B) (fun _ => Set.Subset.rfl) _ E (fun i => columnAction (w i))
  · intro i j ψ φ f hψ hφ
    exact column_overlap (B := B) (i := i) (j := j) (ψ := ψ) (φ := φ) (f := f) hψ hφ w hw
  · intro p
    obtain ⟨i,hi⟩ := B.cover p
    exact ⟨i,hi,(B.chart i).map_source hi⟩


lemma column_single (w : DistFormValue U E k) (I : Slots d k) (φ : TestSpace ℂ U) :
    columnAction w (TestFunction.postcompCLM
      (ContinuousLinearMap.single ℂ (fun _ : Slots d k => ℂ) I) φ) = coefficientValue w I φ := by
  rw [column_eq, Finset.sum_eq_single I]
  · apply congrArg ⇑(coefficientValue w I)
    apply TestFunction.ext
    intro x
    simp [piece]
  · intro J _ hJ
    have he : piece (TestFunction.postcompCLM
        (ContinuousLinearMap.single ℂ (fun _ : Slots d k => ℂ) I) φ) J = 0 := by
      apply TestFunction.ext
      intro x
      simp [piece, hJ]
    rw [he, map_zero]
  · simp

lemma realizes_injective {w v : Family B E k} {T : Distribution (tensorBundle B k) E}
    (hw : Realizes w T) (hv : Realizes v T) : w = v := by
  funext i
  apply coefficientExt
  intro I
  apply ContinuousLinearMap.ext
  intro φ
  let ψ := TestFunction.postcompCLM (ContinuousLinearMap.single ℂ
    (fun _ : Slots d k => ℂ) I) φ
  obtain ⟨L,hL⟩ := FrameChange.extension (tensorBundle B k) (tensorBundleLaw B k)
    i (chartOpen B i) Set.Subset.rfl
  rw [← column_single (w i), ← column_single (v i)]
  exact (hw i ψ (L ψ) (hL ψ)).symm.trans (hv i ψ (L ψ) (hL ψ))

theorem globalDerivative : GlobalDerivative.{u} := by
  intro d k B E _ _ _ _ _ _ _ _ T ht
  obtain ⟨w,hw,hT⟩ := ht
  obtain ⟨hc,hz,_⟩ := chartDifferential w hw
  obtain ⟨S,hS,hu⟩ := chartGluing (localD w) hc
  refine ⟨S, ?_, fun S' hs => hu S' (hs w hw hT).1⟩
  intro v _ hv
  rw [realizes_injective hv hT, hz]
  refine ⟨hS, ?_⟩
  intro i ψ f _
  rw [column_eq]
  exact (Finset.sum_eq_zero (fun _ _ => rfl)).symm

end Glue

section Boundary
open SectionGlue

theorem testDecomposition : TestDecomposition := by
  intro d k B f
  classical
  let D := dualDensity (tensorBundle B k)
  have hd : IsBundle D := FrameChange.cocycle _ (tensorBundleLaw B k)
  let O := fun i => (B.chart i).source ∩ (B.chart i) ⁻¹' (chartOpen B i : Set (Space d))
  have ho (i : B.I) : IsOpen (O i) :=
    (B.chart i).isOpen_inter_preimage (chartOpen B i).isOpen
  have hc (p : B.M) : ∃ i, p ∈ O i := by
    obtain ⟨i,h⟩ := B.cover p
    exact ⟨i,h,(B.chart i).map_source h⟩
  obtain ⟨a,hl,ha,hs,hdiff⟩ := partition (atlas B) O ho hc
  have hu (i : B.I) : (chartOpen B i : Set (Space d)) ⊆ ((atlas B).chart i).target :=
    Set.Subset.rfl
  choose P hp _ using fun i => makeCut (D := D) (j := i) (U := chartOpen B i)
    (hu i) (ha i) (hdiff i i)
  let g := fun i => insertTest hd (hu i) (P i f)
  obtain ⟨K,hK⟩ := f.property.2.2.2
  let s := (hl.finite_nonempty_inter_compact K.isCompact).toFinset
  refine ⟨s,fun i => P i f,g,fun i => (represents_iff hd (hu i) _ _).mpr rfl,?_⟩
  apply Subtype.ext
  funext j p
  let ev : TensorTest B k →ₗ[ℂ] (Slots d k → ℂ) :=
    { toFun := fun t => t.val j p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he (i : B.I) : ev (g i) = a i p • f.val j p :=
    insert_cut hd (hu i) (ha i) (hp i f) j p
  change ev (∑ i ∈ s, g i) = f.val j p
  rw [map_sum]
  simp_rw [he]
  apply weightedSum hl hs
  intro i hi
  by_cases h : p ∈ K
  · have hz : a i p = 0 := by
      by_contra hn
      apply hi
      simp only [s, Set.Finite.mem_toFinset]
      exact ⟨p,hn,h⟩
    rw [hz,zero_smul]
  · rw [hK p h j,smul_zero]

theorem boundaryLift : BoundaryLift := by
  intro d k B s ψ
  have hd := FrameChange.cocycle _ (tensorBundleLaw B k)
  have hu (i : B.I) : (chartOpen B i : Set (Space d)) ⊆ ((atlas B).chart i).target :=
    Set.Subset.rfl
  let g := fun i => insertTest hd (hu i) (boundaryColumn (ψ i))
  exact ⟨∑ i ∈ s, g i, g, fun i => (represents_iff hd (hu i) _ _).mpr rfl, rfl⟩

lemma boundary_pair (w : DistFormValue U E k) (ψ : Local U (Slots d (k+1))) :
    columnAction (exteriorDValue w) ψ =
      (-1 : ℤ)^(k+1) • columnAction w (boundaryColumn ψ) := by
  rw [column_eq, boundaryColumn, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [contractionTranspose w I (piece ψ I), map_sum]
  simp only [map_zsmul, column_single]
  rfl

theorem tensorTranspose : TensorTranspose.{u} := by
  intro d k B E _ _ _ _ _ w T S hT hS f g s ψ hf hg
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  rw [map_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hS i _ _ (hu i), hT i _ _ (hv i)]
  exact boundary_pair (w i) (ψ i)

end Boundary

section Complement

lemma testD_coeff (a : TestArray U k) (I : Slots d (k+1)) :
    coefficientValue (testD a) I = ∑ j : Fin (k+1), (-1 : ℤ)^j.val •
      testPartialWord U [I j] (coefficientValue a (j.removeNth I)) := by
  unfold testD coefficientValue
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  simp only [Module.Basis.constr_basis]
  rfl

lemma contract_coeff (i : Fin d) (a : TestArray U (k+1)) (J : Slots d k) :
    coefficientValue (contractOne i a) J = coefficientValue a (Fin.cons i J) := by
  unfold coefficientValue contractOne
  rw [AlternatingMap.curryLeft_apply_apply]
  apply congrArg a
  funext j
  cases j using Fin.cases <;> simp [Matrix.vecCons]

lemma cartan (i : Fin d) (a : TestArray U (k+1)) :
    testD (contractOne i a) = testPartial i a - contractOne i (testD a) := by
  rw [eq_sub_iff_add_eq, add_comm (testD (contractOne i a)), ← eq_sub_iff_add_eq]
  apply coefficientExt
  intro I
  change _ = testPartialWord U [i] (coefficientValue a I) -
    coefficientValue (testD (contractOne i a)) I
  rw [contract_coeff, testD_coeff, testD_coeff, Fin.sum_univ_succ]
  have he (j : Fin (k+1)) :
      j.succ.removeNth (α := fun _ => Fin d) (Fin.cons i I) = Fin.cons i (j.removeNth I) :=
    Fin.cons_comp_succ_succAbove i I j
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero,
    Fin.tail_cons, Fin.cons_succ, he, contract_coeff, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

variable {q : ℕ}

lemma next_sub (a b : TestArray U (q+k+1)) (I : Slots d k) :
    contractNext q k (a-b) I = contractNext q k a I - contractNext q k b I := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : contractOne (I 0) (a-b) = contractOne (I 0) a - contractOne (I 0) b := by
      apply AlternatingMap.ext
      intro m
      rfl
    rw [contractNext, h, ih, contractNext, contractNext]

lemma contraction_formula (a : TestArray U (q+k+1)) (I : Slots d (k+1)) :
    testD (contract q (k+1) a I) =
      (-1 : ℤ)^(k+1) • contractNext q (k+1) (testD a) I +
        ∑ j : Fin (k+1), (-1 : ℤ)^(k+j.val) •
          contractNext q k (testPartial (I j) a) (j.removeNth I) := by
  induction k with
  | zero =>
    rw [contract, contract, cartan, contractNext, contractNext, Fin.sum_univ_one, contractNext]
    simp [sub_eq_add_neg, add_comm]
  | succ k ih =>
    rw [contract, ih, cartan, next_sub, smul_sub]
    conv_rhs =>
      lhs; rhs; rw [contractNext]
    conv_rhs =>
      rhs; rw [Fin.sum_univ_succ]
    have he (j : Fin (k+1)) : j.succ.removeNth I =
        Fin.cons (I 0) (j.removeNth (Fin.tail I)) := by
      conv_lhs => rw [← Fin.cons_self_tail I]
      exact Fin.cons_comp_succ_succAbove _ _ _
    have ht (j : Fin (k+1)) :
        contractNext q (k+1) (testPartial (I j.succ) a) (j.succ.removeNth I) =
          contractNext q k (testPartial (Fin.tail I j) (contractOne (I 0) a))
            (j.removeNth (Fin.tail I)) := by
      rw [he, contractNext, Fin.cons_zero, Fin.tail_cons]
      rfl
    have hs (j : Fin (k+1)) :
        (-1 : ℤ)^(k+1+j.succ.val) = (-1 : ℤ)^(k+j.val) := by
      rw [show k+1+j.succ.val = k+j.val+2 by rw [Fin.val_succ]; omega, pow_add]
      simp
    simp only [ht, hs, Fin.val_zero, add_zero, Fin.removeNth_zero,
      pow_succ (-1 : ℤ) (k+1), mul_neg_one, neg_smul]
    abel

theorem complementDerivative : ComplementDerivative := by
  intro d k q U h a I
  have hz := aboveDimension (show d < q+k+1+1 by omega) (testD a)
  have hzero (m : ℕ) (J : Slots d m) :
      contractNext q m (0 : TestArray U (q+m+1)) J = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [contractNext]
      exact ih (Fin.tail J)
  rw [contraction_formula, hz, hzero, smul_zero, zero_add]

end Complement
end JointAnalysis.AN11.D01_04

namespace JointAnalysis.AN11.D01_04
open Expected D01_04Spec
universe u
variable {d k p : ℕ} {U V : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

lemma alternate_coeff {A : Type u} [AddCommGroup A] [Module ℂ A]
    (v : Fin d → ArrayFormValue d k A) (I : Slots d (k+1)) :
    coefficientValue (alternate v) I =
      ∑ j : Fin (k+1), (-1 : ℤ)^j.val • coefficientValue (v (I j)) (j.removeNth I) := by
  unfold alternate coefficientValue
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  simp only [Module.Basis.constr_basis]
  rfl

def altFamily : (Fin d → DistFormValue U E k) →ₗ[ℂ] DistFormValue U E (k+1) where
  toFun := alternate
  map_add' v w := by
    apply coefficientExt
    intro I
    change _ = coefficientValue (alternate v) I + coefficientValue (alternate w) I
    rw [alternate_coeff, alternate_coeff, alternate_coeff]
    simp only [Pi.add_apply, coefficientValue, add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    apply coefficientExt
    intro I
    change _ = c • coefficientValue (alternate w) I
    rw [alternate_coeff, alternate_coeff, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm _ c (coefficientValue (w (I j)) (j.removeNth I))

lemma alt_exchange (v : Fin d → Fin d → DistFormValue U E k) :
    altFamily (fun i => altFamily (v i)) =
      -altFamily (fun j => altFamily (fun i => v i j)) := by
  let b := Pi.basisFun ℂ (Fin d)
  let H := b.constr ℂ (fun i => b.constr ℂ (v i))
  have eq (w : Fin d → Fin d → DistFormValue U E k) :
      altFamily (fun i => altFamily (w i)) = AlternatingMap.alternatizeUncurryFin
        (AlternatingMap.alternatizeUncurryFinLM ∘ₗ b.constr ℂ (fun i => b.constr ℂ (w i))) := by
    apply congrArg AlternatingMap.alternatizeUncurryFin
    apply b.ext
    intro i
    rw [Module.Basis.constr_basis, LinearMap.comp_apply, Module.Basis.constr_basis]
    rfl
  have hf : b.constr ℂ (fun j => b.constr ℂ (fun i => v i j)) = H.flip := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    simp only [H, LinearMap.flip_apply, Module.Basis.constr_basis]
  have hz := AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
    (f := H + H.flip) (fun x y => by simp only [LinearMap.add_apply, LinearMap.flip_apply]; exact add_comm _ _)
  rw [eq, eq, hf, ← add_eq_zero_iff_eq_neg]
  simpa only [LinearMap.comp_add, AlternatingMap.alternatizeUncurryFin_add] using hz

lemma altFamily_coeff (v : Fin d → DistFormValue U E k) (I : Slots d (k+1)) :
    coefficientValue (altFamily v) I =
      ∑ j : Fin (k+1), (-1 : ℤ)^j.val • coefficientValue (v (I j)) (j.removeNth I) :=
  alternate_coeff v I

lemma under_alt (A : Module.End ℂ (D U E)) (v : Fin d → DistFormValue U E k) :
    A.compAlternatingMap (altFamily v) =
      altFamily (fun i => A.compAlternatingMap (v i)) := by
  apply coefficientExt
  intro I
  change A (coefficientValue (altFamily v) I) = _
  rw [altFamily_coeff, altFamily_coeff, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_zsmul _ _ _

lemma diff_alt (v : Fin d → DistFormValue U E k) :
    diffLM (altFamily v) = -altFamily (fun i => diffLM (v i)) := by
  change altFamily (fun i => (coeffPartialValue i).compAlternatingMap (altFamily v)) = _
  simp_rw [under_alt]
  exact alt_exchange (fun i j => (coeffPartialValue i).compAlternatingMap (v j))

lemma slots_succ (A : Slots d (p+1) → DistFormValue U E k) :
    assembleSlots k (p+1) A = ((p : ℂ)+1)⁻¹ • altFamily (fun i =>
      assembleSlots k p (fun I => A (Fin.cons i I))) := by
  rw [assembleSlots]
  rfl

lemma slots_sub (A B : Slots d p → DistFormValue U E k) :
    assembleSlots k p (fun I => A I - B I) = assembleSlots k p A - assembleSlots k p B := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [slots_succ, ih]
    let X := fun i => assembleSlots k p (fun I => A (Fin.cons i I))
    let Y := fun i => assembleSlots k p (fun I => B (Fin.cons i I))
    let c := ((p : ℂ)+1)⁻¹
    exact (congrArg (c • ·) (map_sub altFamily X Y)).trans (smul_sub c _ _)

def altTable (A : Fin d → Slots d p → DistFormValue U E k) (I : Slots d (p+1)) :=
  ∑ j : Fin (p+1), (-1 : ℤ)^j.val • A (I j) (j.removeNth I)

lemma altTable_cons (A : Fin d → Slots d (p+1) → DistFormValue U E k)
    (i : Fin d) (I : Slots d (p+1)) :
    altTable A (Fin.cons i I) = A i I -
      altTable (fun j J => A j (Fin.cons i J)) I := by
  unfold altTable
  rw [Fin.sum_univ_succ]
  have he (j : Fin (p+1)) :
      j.succ.removeNth (α := fun _ => Fin d) (Fin.cons i I) = Fin.cons i (j.removeNth I) :=
    Fin.cons_comp_succ_succAbove i I j
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero,
    Fin.tail_cons, Fin.cons_succ, he, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

lemma slots_alt (A : Fin d → Slots d p → DistFormValue U E k) :
    assembleSlots k (p+1) (altTable A) = altFamily (fun i => assembleSlots k p (A i)) := by
  induction p with
  | zero =>
    rw [slots_succ]
    simp only [Nat.cast_zero, zero_add, inv_one, one_smul, assembleSlots, altTable]
    apply congrArg ⇑altFamily
    funext i
    rw [Fin.sum_univ_one]
    simp
  | succ p ih =>
    rw [slots_succ]
    simp only [altTable_cons, slots_sub, ih]
    let X := fun i => assembleSlots k (p+1) (A i)
    let Y := fun j i => assembleSlots k p (fun J => A j (Fin.cons i J))
    have h : ((p : ℂ)+1) • altFamily X = altFamily (fun j => altFamily (Y j)) := by
      rw [← map_smul]
      apply congrArg ⇑altFamily
      funext j
      change ((p : ℂ)+1) • assembleSlots k (p+1) (A j) = _
      rw [slots_succ, smul_inv_smul₀ (by exact_mod_cast Nat.succ_ne_zero p)]
    change ((↑(p+1 : ℕ) : ℂ)+1)⁻¹ •
      altFamily (X - fun i => altFamily (fun j => Y j i)) = altFamily X
    rw [map_sub, ← neg_eq_iff_eq_neg.mpr (alt_exchange Y), ← h, sub_neg_eq_add]
    have e (a : ℂ) (v : DistFormValue U E (k+(p+1)+1)) : v + a • v = (a+1) • v := by
      rw [add_smul, one_smul]
      exact add_comm _ _
    rw [e _ (altFamily X), Nat.cast_succ]
    exact inv_smul_smul₀ (by exact_mod_cast Nat.succ_ne_zero (p+1)) _

def moveDegree {m n : ℕ} (h : m = n) (a : DistFormValue U E m) :
    DistFormValue U E n := Eq.mp (congrArg (DistFormValue U E) h) a

lemma move_alt {m n : ℕ} (h : m = n) (c : ℂ) (A : Fin d → DistFormValue U E m) :
    moveDegree (congrArg Nat.succ h) (c • altFamily A) =
      c • altFamily (fun i => moveDegree h (A i)) := by
  subst n
  rfl

lemma family_add (A B : Fin d → DistFormValue U E k) :
    altFamily (fun i => A i + B i) = altFamily A + altFamily B :=
  map_add altFamily A B

lemma family_smul {R : Type} [Monoid R] [DistribMulAction R (D U E)]
    [SMulCommClass ℂ R (D U E)] [SMulCommClass R ℂ (D U E)]
    (c : R) (A : Fin d → DistFormValue U E k) :
    altFamily (fun i => c • A i) = c • altFamily A := by
  change altFamily (c • A) = _
  apply coefficientExt
  intro I
  change _ = c • coefficientValue (altFamily A) I
  rw [altFamily_coeff, altFamily_coeff, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm _ c (coefficientValue (A (I j)) (j.removeNth I))

lemma diff_slots (A : Slots d p → DistFormValue U E k)
    (B : Fin d → Slots d p → DistFormValue U E k)
    (C : Slots d p → DistFormValue U E (k+1))
    (h : ∀ I, diffLM (A I) = altFamily (fun j => B j I) + C I) :
    diffLM (assembleSlots k p A) =
      altFamily (fun j => assembleSlots k p (B j)) +
      (-1 : ℤ)^p • moveDegree (Nat.succ_add k p) (assembleSlots (k+1) p C) := by
  induction p with
  | zero =>
    rw [pow_zero, one_smul]
    exact h _
  | succ p ih =>
    let X := fun i j => assembleSlots k p (fun I => B j (Fin.cons i I))
    let Y := fun i => moveDegree (Nat.succ_add k p)
      (assembleSlots (k+1) p (fun I => C (Fin.cons i I)))
    have he (i : Fin d) :
        diffLM (assembleSlots k p (fun I => A (Fin.cons i I))) =
        altFamily (X i) + (-1 : ℤ)^p • Y i :=
      ih _ (fun j I => B j (Fin.cons i I)) _ (fun I => h (Fin.cons i I))
    rw [slots_succ, map_smul, diff_alt]
    simp_rw [he]
    rw [family_add, family_smul, alt_exchange X, neg_add, neg_neg, smul_add]
    congr 1
    · simp only [slots_succ, family_smul]
      rfl
    · rw [slots_succ (k := k+1), show Nat.succ_add k (p+1) =
        congrArg Nat.succ (Nat.succ_add k p) from rfl, move_alt, pow_succ, mul_neg_one,
        neg_smul, smul_neg, smul_comm ((p : ℂ)+1)⁻¹]

def actionLM (w : DistFormValue U E k) : SmoothFunctions ℂ U →ₗ[ℂ] DistFormValue U E k where
  toFun f := (coeffMulValue f).compAlternatingMap w
  map_add' a b := by
    apply AlternatingMap.ext
    intro v
    simp only [map_add, LinearMap.compAlternatingMap_apply, LinearMap.add_apply, add_apply]
  map_smul' c a := by
    apply AlternatingMap.ext
    intro v
    simp only [map_smul, LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, smul_apply]
    rfl

lemma action_derivative (w : DistFormValue U E k) (a : SmoothFunctions ℂ U) (i : Fin d) :
    actionLM w (smoothPartial i a) =
      times (coefficientPartial i (⟨a.val,a.property.1⟩ : SmoothCoefficient ℂ U)) w := by
  apply AlternatingMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro φ
  change w v (testMul (smoothPartial i a) φ) = w v (testMultiplier _ φ)
  apply congrArg ⇑(w v)
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ U
  · simp [testMul, testMultiplier_apply, smoothPartial, coefficientPartial, hx]
  · simp [testMul, testMultiplier_apply, φ.zero_on_compl hx]

lemma smoothProduct_D (a : SmoothFormValue U p) (w : DistFormValue U E k) :
    exteriorDValue (smoothProduct a w) =
      smoothProduct (smoothD a) w + (-1 : ℤ)^p • smoothProductNext a (exteriorDValue w) := by
  let A := fun I => times (component a I) w
  let B := fun j I => actionLM w (smoothPartial j (coefficientValue a I))
  let C := fun I => times (component a I) (exteriorDValue w)
  have h (I) : diffLM (A I) = altFamily (fun j => B j I) + C I := by
    change exteriorDValue (times (component a I) w) = _
    rw [scalarLeibniz (component a I) w]
    simp only [B, action_derivative]
    rfl
  have he : (fun J => times (component (smoothD a) J) w) = altTable B := by
    funext J
    change actionLM w (coefficientValue (smoothD a) J) = _
    rw [smoothD, alternate_coeff, map_sum]
    simp only [map_zsmul]
    rfl
  unfold smoothProduct
  rw [he, slots_alt]
  exact diff_slots A B C h

variable (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U)
    (y : Fin d → SmoothCoefficient ℂ V)

lemma weight_insert (I : Slots d (k+1)) (j : Fin (k+1)) (i : Fin d)
    (J : Slots d k) (φ : TestSpace ℂ V) :
    testMultiplier (weightSlots y I (j.insertNth i J)) φ =
      testMultiplier (weightSlots y (j.removeNth I) J)
        (testMultiplier (coefficientPartial (I j) (y i)) φ) := by
  apply TestFunction.ext
  intro x
  simp only [testMultiplier_apply, weightSlots, jacEntry]
  rw [Fin.prod_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
  ring

lemma pull_alt (A : Fin d → DistFormValue U E k) :
    coframePull L y (k+1) (altFamily A) =
      altFamily (fun i => ∑ j, mulLM (coefficientPartial i (y j)) (coframePull L y k (A j))) := by
  apply coefficientExt
  intro I
  apply ContinuousLinearMap.ext
  intro φ
  rw [tensorPull L y, altFamily_coeff, sum_apply]
  simp_rw [altFamily_coeff, sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let e := Fin.insertNthEquiv (fun _ => Fin d) j
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  change _ = (-1 : ℤ)^j.val • (coefficientValue (∑ l, mulLM (coefficientPartial (I j) (y l))
    (coframePull L y k (A l))) (j.removeNth I)) φ
  rw [coefficient_sum, sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (-1 : ℤ)^j.val • coefficientValue (coframePull L y k (A i)) (j.removeNth I)
    (testMultiplier (coefficientPartial (I j) (y i)) φ)
  rw [tensorPull L y, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro J _
  change (-1 : ℤ)^j.val • coefficientValue (A ((j.insertNth (α := fun _ => Fin d) i J) j))
    (j.removeNth (j.insertNth (α := fun _ => Fin d) i J))
    (L (testMultiplier (weightSlots y I (j.insertNth i J)) φ)) = _
  rw [Fin.insertNth_apply_same, Fin.removeNth_insertNth, weight_insert]

lemma pull_scale (c : ℂ) (w : DistFormValue U E k) :
    coframePull L y k (c • w) = c • coframePull L y k w := by
  apply coefficientExt
  intro I
  apply ContinuousLinearMap.ext
  intro φ
  change _ = c • coefficientValue (coframePull L y k w) I φ
  rw [tensorPull L y, tensorPull L y, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma family_sum {ι : Type} (s : Finset ι) (A : ι → Fin d → DistFormValue U E k) :
    altFamily (fun i => ∑ j ∈ s, A j i) = ∑ j ∈ s, altFamily (A j) := by
  rw [← map_sum]
  apply congrArg ⇑altFamily
  funext i
  rw [Finset.sum_apply]

lemma slots_sum {ι : Type} (s : Finset ι) (A : ι → Slots d p → DistFormValue U E k) :
    assembleSlots k p (fun I => ∑ j ∈ s, A j I) = ∑ j ∈ s, assembleSlots k p (A j) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [slots_succ]
    have h (i : Fin d) := ih (fun j I => A j (Fin.cons i I))
    simp_rw [h]
    rw [family_sum s (fun j i => assembleSlots k p (fun I => A j (Fin.cons i I))), Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => (slots_succ _).symm

lemma slots_mul (a : SmoothCoefficient ℂ U) (A : Slots d p → DistFormValue U E k) :
    assembleSlots k p (fun I => mulLM a (A I)) = mulLM a (assembleSlots k p A) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [slots_succ, slots_succ, map_smul]
    simp_rw [ih]
    exact congrArg (_ • ·) (under_alt (mult a) _).symm

def pullTable (A : Slots d p → DistFormValue U E k) (I : Slots d p) :=
  ∑ J, mulLM (weightSlots y I J) (coframePull L y k (A J))

lemma pullTable_cons (A : Slots d (p+1) → DistFormValue U E k) (i : Fin d) (I : Slots d p) :
    pullTable L y A (Fin.cons i I) =
      ∑ j, mulLM (coefficientPartial i (y j))
        (pullTable L y (fun J => A (Fin.cons j J)) I) := by
  unfold pullTable
  let e := Fin.consEquiv (n := p) (fun _ => Fin d)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro J _
  apply AlternatingMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro φ
  let T := coframePull L y k (A (Fin.cons j J)) v
  exact congrArg ⇑T (weight_cons y i j I J φ)

lemma slots_pull (A : Slots d p → DistFormValue U E k) :
    assembleSlots k p (pullTable L y A) = coframePull L y (k+p) (assembleSlots k p A) := by
  induction p with
  | zero =>
    rw [assembleSlots, pullTable, assembleSlots, Fintype.sum_unique]
    have e : (default : Slots d 0) = Fin.elim0 := Subsingleton.elim _ _
    rw [e]
    apply AlternatingMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro φ
    have h : testMultiplier (weightSlots y Fin.elim0 Fin.elim0) φ = φ := by
      apply TestFunction.ext
      intro x
      simp [weightSlots, jacEntry]
    exact congrArg ⇑(coframePull L y k (A Fin.elim0) v) h
  | succ p ih =>
    rw [slots_succ, slots_succ, pull_scale]
    erw [pull_alt L y (k := k+p)]
    congr 1
    apply congrArg ⇑altFamily
    funext i
    simp_rw [pullTable_cons]
    rw [slots_sum Finset.univ (fun j I =>
      mulLM (coefficientPartial i (y j)) (pullTable L y (fun J => A (Fin.cons j J)) I))]
    apply Finset.sum_congr rfl
    intro j _
    rw [slots_mul, ih]

lemma slots_restrict (h : V ≤ U) (A : Slots d p → DistFormValue U E k) :
    restrict h (assembleSlots k p A) =
      assembleSlots k p (fun I => restrict h (A I)) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [slots_succ, slots_succ]
    apply coefficientExt
    intro I
    apply ContinuousLinearMap.ext
    intro φ
    let c := ((p : ℂ)+1)⁻¹
    change c • coefficientValue (altFamily (fun i => assembleSlots k p (fun J => A (Fin.cons i J)))) I (zeroExtension ℂ h φ) =
      c • coefficientValue (altFamily (fun i => assembleSlots k p (fun J => restrict h (A (Fin.cons i J))))) I φ
    rw [altFamily_coeff, altFamily_coeff, sum_apply, sum_apply]
    apply congrArg (c • ·)
    apply Finset.sum_congr rfl
    intro j _
    have he := ih (fun J => A (Fin.cons (I j) J))
    rw [← he]
    rfl

lemma restrict_times (h : V ≤ U) (a : SmoothCoefficient ℂ U) (w : DistFormValue U E k) :
    restrict h (times a w) = mulLM ⟨a.val,a.property.mono h⟩ (restrict h w) := by
  apply AlternatingMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro φ
  change w v (testMultiplier a (zeroExtension ℂ h φ)) =
    w v (zeroExtension ℂ h (testMultiplier _ φ))
  apply congrArg ⇑(w v)
  apply TestFunction.ext
  intro x
  simp [testMultiplier_apply, zeroExtension, TestFunction.monoCLM_apply, h]

lemma mul_pull {F : OpenPartialHomeomorph (Space d) (Space d)}
    (hs : ContDiffOn ℝ ∞ F F.source)
    {N : TestSpace ℂ (dom F) →L[ℂ] TestSpace ℂ (dom F.symm)} (hn : DensityTranspose F N)
    (z : Fin d → SmoothCoefficient ℂ (dom F)) (a : SmoothCoefficient ℂ (dom F.symm))
    (w : DistFormValue (dom F.symm) E k) :
    coframePull N z k (mulLM a w) =
      mulLM (⟨a.val ∘ F,a.property.comp hs (fun _ hx => F.map_source hx)⟩ :
        SmoothCoefficient ℂ (dom F)) (coframePull N z k w) := by
  apply coefficientExt
  intro I
  apply ContinuousLinearMap.ext
  intro φ
  let b : SmoothCoefficient ℂ (dom F) := ⟨a.val ∘ F,a.property.comp hs (fun _ hx => F.map_source hx)⟩
  change _ = coefficientValue (coframePull N z k w) I (testMultiplier b φ)
  rw [tensorPull N z, tensorPull N z]
  apply Finset.sum_congr rfl
  intro J _
  change coefficientValue w J (testMultiplier a (N (testMultiplier _ φ))) = _
  apply congrArg ⇑(coefficientValue w J)
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ F.target
  · rw [testMultiplier_apply, hn _ x hx, hn _ x hx, testMultiplier_apply, testMultiplier_apply,
      testMultiplier_apply]
    simp only [b, Function.comp_apply, F.right_inv hx]
    ring
  · rw [TestFunction.zero_on_compl _ hx, TestFunction.zero_on_compl _ hx]

lemma eval_sum {ι : Type} (s : Finset ι) (f : ι → TestSpace ℂ U) (x : Space d) :
    (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := by
  let ev : TestSpace ℂ U →+ ℂ := ⟨⟨fun φ => φ x, rfl⟩,fun _ _ => rfl⟩
  exact map_sum ev _ _

lemma mul_expand {ι : Type} [Fintype ι] (a : SmoothCoefficient ℂ U)
    (b c : ι → SmoothCoefficient ℂ U)
    (h : ∀ x ∈ U, a.val x = ∑ i, (b i).val x * (c i).val x)
    (w : DistFormValue U E k) :
    mulLM a w = ∑ i, mulLM (b i) (mulLM (c i) w) := by
  apply coefficientExt
  intro I
  apply ContinuousLinearMap.ext
  intro φ
  rw [coefficient_sum, sum_apply]
  change coefficientValue w I (testMultiplier a φ) =
    ∑ i, coefficientValue w I (testMultiplier (c i) (testMultiplier (b i) φ))
  rw [← map_sum]
  apply congrArg ⇑(coefficientValue w I)
  apply TestFunction.ext
  intro x
  rw [eval_sum]
  by_cases hx : x ∈ U
  · rw [testMultiplier_apply, h x hx, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [testMultiplier_apply]
    ring
  · simp [testMultiplier_apply, φ.zero_on_compl hx]

open D01_03Spec
variable {B : Charts (Space d)}

lemma smooth_on_overlap {a : SmoothFamily B p} (ha : SmoothCompatible a) (i j : B.I)
    (hs : ContDiffOn ℝ ∞ (overlapMap B i j) (overlapMap B i j).source)
    (I : Slots d p) (x : Space d) (hx : x ∈ (overlapMap B i j).source) :
    (component (a i) I).val x = ∑ J,
      (weightSlots (coordinates (V := dom (overlapMap B i j)) hs) I J).val x *
        (component (a j) J).val (overlapMap B i j x) := by
  let z := (B.chart i).symm x
  have hi : z ∈ (B.chart i).source := (B.chart i).map_target hx.1
  have hj : z ∈ (B.chart j).source := hx.2
  have e : B.chart i z = x := (B.chart i).right_inv hx.1
  have h := ha i j z hi hj I
  rw [e] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro J _
  have he := jacEntry_change (B := B) (i := i) (j := j) hs I J z hi hj
  rw [e] at he
  rw [← he]
  rfl

theorem productCompatible : ProductCompatible.{u} := by
  intro d p k B E _ _ _ _ _ a w ha hw i j
  obtain ⟨hs,N,hn,h⟩ := hw i j
  refine ⟨hs,N,hn,?_⟩
  let g := overlapMap B i j
  let z := coordinates (V := dom g) hs
  have hi : dom g ≤ chartOpen B i := fun _ hx => hx.1
  have hj : dom g.symm ≤ chartOpen B j := fun _ hx => hx.1
  let A := fun I => restrict hj (times (component (a j) I) (w j))
  dsimp only [smoothFamilyProduct, smoothProduct]
  rw [slots_restrict, slots_restrict, ← slots_pull]
  apply congrArg (assembleSlots k p)
  funext I
  rw [restrict_times, h]
  change _ = pullTable N z A I
  let b : Slots d p → SmoothCoefficient ℂ (dom g) := fun J =>
    ⟨(component (a j) J).val ∘ g, (component (a j) J).property.comp hs
      (fun _ hx => hj (g.map_source hx))⟩
  rw [mul_expand _ (weightSlots z I) b (smooth_on_overlap ha i j hs I)]
  apply Finset.sum_congr rfl
  intro J _
  unfold A
  rw [restrict_times, mul_pull hs hn]

open MeasureTheory
def liftScalar : SmoothFunctions ℂ U →ₗ[ℂ] D U ℂ :=
  coeffMulValue.flip (regularDistribution U (fun _ => (1 : ℂ)))

lemma liftScalar_apply (a : SmoothFunctions ℂ U) :
    liftScalar a = regularDistribution U a.val := by
  apply ContinuousLinearMap.ext
  intro φ
  have hf := a.property.1.continuousOn.locallyIntegrableOn (μ := volume) U.isOpen.measurableSet
  have h1 : LocallyIntegrableOn (fun _ => (1 : ℂ)) (U : Set (Space d)) volume :=
    continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet
  change regularDistribution U (fun _ => (1 : ℂ)) (testMul a φ) = _
  rw [regular_pairing d ℂ U _ h1, regular_pairing d ℂ U _ hf]
  simp [testMul]

lemma liftScalar_partial (a : SmoothFunctions ℂ U) (i : Fin d) :
    liftScalar (smoothPartial i a) = coeffPartialValue i (liftScalar a) := by
  let b : SmoothCoefficient ℂ U := ⟨a.val,a.property.1⟩
  rw [liftScalar_apply, liftScalar_apply]
  apply ContinuousLinearMap.ext
  intro φ
  change _ = -regularDistribution U b.val (testPartialWord U [i] φ)
  rw [reg_deriv, neg_neg]
  have hf := (smoothPartial i a).property.1.continuousOn.locallyIntegrableOn
    (μ := volume) U.isOpen.measurableSet
  have hg := (coefficientPartial i b).property.continuousOn.locallyIntegrableOn
    (μ := volume) U.isOpen.measurableSet
  rw [regular_pairing d ℂ U _ hf, regular_pairing d ℂ U _ hg]
  apply setIntegral_congr_fun U.isOpen.measurableSet
  intro x hx
  simp [smoothPartial, coefficientPartial, b, hx]

def liftFamily (a : SmoothFamily B p) : Family B ℂ p :=
  fun i => liftScalar.compAlternatingMap (a i)

lemma liftFamily_D (a : SmoothFamily B p) :
    liftFamily (smoothFamilyD a) = localD (liftFamily a) := by
  funext i
  apply coefficientExt
  intro I
  change liftScalar (coefficientValue (smoothD (a i)) I) =
    coefficientValue (exteriorDValue (liftFamily a i)) I
  rw [smoothD, alternate_coeff, map_sum, d_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg ((-1 : ℤ)^j.val • ·) (liftScalar_partial
    (coefficientValue (a i) (j.removeNth I)) (I j))

lemma liftFamily_restrict (a : SmoothFamily B p) (i : B.I) (h : U ≤ chartOpen B i) (I : Slots d p) :
    coefficientValue (restrict h (liftFamily a i)) I =
      regularDistribution U (component (a i) I).val := by
  apply ContinuousLinearMap.ext
  intro φ
  change liftScalar (coefficientValue (a i) I) (zeroExtension ℂ h φ) = _
  rw [liftScalar_apply]
  have hf := (component (a i) I).property.continuousOn
  have hs := hf.locallyIntegrableOn (μ := volume) (chartOpen B i).isOpen.measurableSet
  have ht := (hf.mono h).locallyIntegrableOn (μ := volume) U.isOpen.measurableSet
  change regularDistribution (chartOpen B i) (component (a i) I).val (zeroExtension ℂ h φ) = _
  simp only [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral hs,
    TestFunction.integralAgainstBilinCLM_eq_integral ht, zeroExtension, TestFunction.monoCLM_apply,
    le_refl, h, and_self, ite_true]

lemma reg_equiv {ι : Type} [Fintype ι] (a : SmoothCoefficient ℂ U)
    (b c : ι → SmoothCoefficient ℂ U) :
    (∀ φ : TestSpace ℂ U, regularDistribution U a.val φ =
      ∑ j, regularDistribution U (b j).val (testMultiplier (c j) φ)) ↔
    ∀ x ∈ U, a.val x = ∑ j, (c j).val x * (b j).val x := by
  let g := fun x => ∑ j, (c j).val x * (b j).val x
  have hg : ContinuousOn g U := continuousOn_finsetSum _ fun j _ =>
    (c j).property.continuousOn.mul (b j).property.continuousOn
  have hgl := hg.locallyIntegrableOn (μ := volume) U.isOpen.measurableSet
  have he (φ : TestSpace ℂ U) : regularDistribution U g φ =
      ∑ j, regularDistribution U (b j).val (testMultiplier (c j) φ) := by
    have hb (j : ι) := (b j).property.continuousOn.locallyIntegrableOn
      (μ := volume) U.isOpen.measurableSet
    simp only [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral hgl,
      TestFunction.integralAgainstBilinCLM_eq_integral (hb _), ContinuousLinearMap.mul_apply']
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [g, Finset.mul_sum, testMultiplier_apply]
        apply Finset.sum_congr rfl
        intro j _
        ring
    · intro j _
      exact (testMultiplier (c j) φ).integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (hb j)
  simp_rw [← he]
  have hal := a.property.continuousOn.locallyIntegrableOn (μ := volume) U.isOpen.measurableSet
  constructor
  · intro h
    have ha := (regular_injectivity d ℂ U a.val g hal hgl).mp (ContinuousLinearMap.ext h)
    exact fun _ hx => Measure.eqOn_open_of_ae_eq ha U.isOpen a.property.continuousOn hg hx
  · intro h φ
    rw [regular_pairing d ℂ U _ hal, regular_pairing d ℂ U _ hgl]
    exact setIntegral_congr_fun U.isOpen.measurableSet fun x hx => congrArg (· * φ x) (h x hx)

lemma lift_overlap (a : SmoothFamily B p) (i j : B.I)
    (hs : ContDiffOn ℝ ∞ (overlapMap B i j) (overlapMap B i j).source)
    (N : TestSpace ℂ (dom (overlapMap B i j)) →L[ℂ] TestSpace ℂ (dom (overlapMap B i j).symm))
    (hn : DensityTranspose (overlapMap B i j) N) :
    let g := overlapMap B i j
    let z := coordinates (V := dom g) hs
    restrict (show dom g ≤ chartOpen B i from fun _ hx => hx.1) (liftFamily a i) =
      coframePull N z p (restrict (show dom g.symm ≤ chartOpen B j from fun _ hx => hx.1) (liftFamily a j)) ↔
    ∀ I : Slots d p, ∀ x ∈ g.source, (component (a i) I).val x = ∑ J,
      (weightSlots z I J).val x * (component (a j) J).val (g x) := by
  intro g z
  have hi : dom g ≤ chartOpen B i := fun _ hx => hx.1
  have hj : dom g.symm ≤ chartOpen B j := fun _ hx => hx.1
  have hr : ContDiffOn ℝ ∞ g.symm g.target := smooth_coord (D01_03.smoothId B) j i
  have hp := scalar_of_density g hs hr N hn
  let A (I : Slots d p) : SmoothCoefficient ℂ (dom g) :=
    ⟨(component (a i) I).val, (component (a i) I).property.mono hi⟩
  let C (J : Slots d p) : SmoothCoefficient ℂ (dom g.symm) :=
    ⟨(component (a j) J).val, (component (a j) J).property.mono hj⟩
  let b (J : Slots d p) : SmoothCoefficient ℂ (dom g) :=
    ⟨(C J).val ∘ g, (C J).property.comp hs (fun _ h => g.map_source h)⟩
  have r (J : Slots d p) (φ : TestSpace ℂ (dom g)) :
      coefficientValue (restrict hj (liftFamily a j)) J (N φ) =
        regularDistribution (dom g) (b J).val φ := by
    rw [liftFamily_restrict]
    exact congrArg (fun T : D (dom g) ℂ => T φ) (hp (C J))
  constructor
  · intro h I
    apply (reg_equiv (A I) b (weightSlots z I)).mp
    intro φ
    change regularDistribution (dom g) (component (a i) I).val φ = _
    rw [← liftFamily_restrict a i hi I, h, tensorPull N z]
    exact Finset.sum_congr rfl fun J _ => r J _
  · intro h
    apply coefficientExt
    intro I
    apply ContinuousLinearMap.ext
    intro φ
    rw [liftFamily_restrict, tensorPull N z]
    exact ((reg_equiv (A I) b (weightSlots z I)).mpr (h I) φ).trans
      (Finset.sum_congr rfl fun J _ => (r J _).symm)

lemma lift_compatible (a : SmoothFamily B p) : Compatible (liftFamily a) ↔ SmoothCompatible a := by
  constructor
  · intro hw i j x hi hj I
    obtain ⟨hs,N,hn,h⟩ := hw i j
    have hx : B.chart i x ∈ (overlapMap B i j).source := by
      refine ⟨(B.chart i).map_source hi,?_⟩
      change (B.chart i).symm (B.chart i x) ∈ (B.chart j).source
      rwa [(B.chart i).left_inv hi]
    have he := (lift_overlap a i j hs N hn).mp h I _ hx
    refine he.trans ?_
    have e : overlapMap B i j (B.chart i x) = B.chart j x :=
      congrArg (B.chart j) ((B.chart i).left_inv hi)
    rw [e]
    apply Finset.sum_congr rfl
    intro J _
    rw [← jacEntry_change (B := B) (i := i) (j := j) hs I J x hi hj]
    rfl
  · intro ha i j
    have hs := smooth_coord (D01_03.smoothId B) i j
    obtain ⟨N,⟨hn,_⟩,_⟩ := scalarDiffeomorphism (overlapMap B i j) hs
      (smooth_coord (D01_03.smoothId B) j i)
    exact ⟨hs,N,hn,(lift_overlap a i j hs N hn).mpr (smooth_on_overlap ha i j hs)⟩

theorem smoothDerivativeCompatible : SmoothDerivativeCompatible := by
  intro d p B a ha
  rw [← lift_compatible, liftFamily_D]
  exact (chartDifferential _ ((lift_compatible a).mpr ha)).1

theorem globalLeibniz : GlobalLeibniz.{u} := by
  intro d p k B E _ _ _ _ _ a w ha hw
  refine ⟨productCompatible a w ha hw,
    productCompatible _ _ (smoothDerivativeCompatible a ha) hw,
    productCompatible _ _ ha (chartDifferential w hw).1,?_⟩
  funext i
  exact smoothProduct_D (a i) (w i)

end JointAnalysis.AN11.D01_04

namespace JointAnalysis.AN11.D01_04
open Expected D01_03Spec D01_04Spec ManifoldTestsSpec FrameChangeSpec
universe u
variable {d : ℕ} {B : Charts (Space d)} {i j : B.I}
lemma volume_coeff {A : Type u} [AddCommGroup A] [Module ℂ A]
    (w : ArrayFormValue d d A) (J : Slots d d) :
    coefficientValue w J = volumeSign J • coefficientValue w id := by
  unfold volumeSign
  split
  next h =>
    have e := w.map_perm (fun i => Pi.basisFun ℂ (Fin d) i) (Equiv.ofBijective J h)
    rw [smul_assoc, one_smul]
    exact e
  next h =>
    rw [zero_smul]
    have hn : ¬Function.Injective J := fun he => h (Finite.injective_iff_bijective.mp he)
    obtain ⟨a,b,he,hne⟩ := Function.not_injective_iff.mp hn
    exact w.map_eq_zero_of_eq _ (congrArg (Pi.basisFun ℂ (Fin d)) he) hne

lemma scalar_support {ψ : TestSpace ℂ (chartOpen B i)}
    {φ : TestSpace ℂ (chartOpen B j)} {f : B.M → ℂ}
    (hψ : ScalarRepresentative (B := B) i ψ f) (hφ : ScalarRepresentative (B := B) j φ f) :
    tsupport ψ ⊆ (overlapMap B i j).source := by
  let K := (B.chart j).symm '' tsupport φ
  have hK : IsCompact K :=
    φ.hasCompactSupport.image_of_continuousOn ((B.chart j).symm.continuousOn.mono φ.tsupport_subset)
  have hsub : K ⊆ (B.chart j).source := by
    rintro _ ⟨y,hy,rfl⟩
    exact (B.chart j).map_target (φ.tsupport_subset hy)
  have hz (p : B.M) (hp : p ∉ K) : f p = 0 := by
    by_cases hj : p ∈ (B.chart j).source
    · have hn : B.chart j p ∉ tsupport φ := fun h => hp ⟨_,h,(B.chart j).left_inv hj⟩
      rw [(hφ p).1 hj, image_eq_zero_of_notMem_tsupport hn]
    · exact (hφ p).2 hj
  intro x hx
  have ht := ψ.tsupport_subset hx
  refine ⟨ht, hsub ?_⟩
  by_contra hn
  have he := ((B.chart i).continuousAt_symm ht).preimage_mem_nhds
    (hK.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨y,⟨hyt,hyK⟩,hy⟩ := mem_closure_iff_nhds.mp hx _
    (Filter.inter_mem ((B.chart i).open_target.mem_nhds ht) he)
  apply hy
  have h := (hψ ((B.chart i).symm y)).1 ((B.chart i).map_target hyt)
  rw [(B.chart i).right_inv hyt] at h
  exact h.symm.trans (hz _ hyK)

theorem topOverlap : TopOverlap.{u} := by
  intro d B E _ _ _ _ _ w ho hw i j ψ φ f hψ hφ
  let g := overlapMap B i j
  let χ : TestSpace ℂ (dom g) :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, scalar_support hψ hφ⟩
  let θ : TestSpace ℂ (dom g.symm) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, scalar_support hφ hψ⟩
  have hi : dom g ≤ chartOpen B i := fun _ hx => hx.1
  have hj : dom g.symm ≤ chartOpen B j := fun _ hx => hx.1
  obtain ⟨hs,L,hL,h⟩ := hw i j
  have er {U V : Opens (Space d)} (h : V ≤ U) (v : DistFormValue U E d)
      (a : TestSpace ℂ U) (b : TestSpace ℂ V) (e : ⇑b = ⇑a) :
      coefficientValue (restrict h v) id b = coefficientValue v id a := by
    change coefficientValue v id (zeroExtension ℂ h b) = _
    apply congrArg ⇑(coefficientValue v id)
    apply TestFunction.ext
    intro x
    simp only [zeroExtension, TestFunction.monoCLM_apply, le_refl, h, and_self, ite_true]
    exact congrFun e x
  rw [← er hi (w i) ψ χ rfl, ← er hj (w j) φ θ rfl, h, tensorPull]
  conv_lhs =>
    arg 2
    ext J
    rw [volume_coeff _ J, smul_apply, ← map_smul]
  rw [← map_sum]
  apply congrArg ⇑(coefficientValue (restrict hj (w j)) id)
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ dom g.symm
  · rw [eval_sum]
    let p := (B.chart j).symm x
    have hpj : p ∈ (B.chart j).source := (B.chart j).map_target hx.1
    have hpi : p ∈ (B.chart i).source := hx.2
    have he : B.chart j p = x := (B.chart j).right_inv hx.1
    have heq := ((hψ p).1 hpi).symm.trans ((hφ p).1 hpj)
    rw [he] at heq
    have hh := (FrameChange.jac_mul (A := atlas B) hpi hpj hpi).trans (FrameChange.jac_self hpi)
    have e : jac (atlas B) j i p = (↑|(fderiv ℝ g.symm x).det| : ℂ) := by
      change (↑|(fderiv ℝ g.symm (B.chart j p)).det| : ℂ) = _
      rw [he]
    calc
      _ = jac (atlas B) j i p * (∑ J, tensorBundle B d j i p id J * volumeSign J) * φ x := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro J _
        change volumeSign J * L (testMultiplier (weightSlots (coordinates (V := dom g) hs) id J) χ) x = _
        rw [hL _ x hx, testMultiplier_apply]
        change volumeSign J * ((↑|(fderiv ℝ g.symm x).det| : ℂ) *
          (jacEntry (coordinates (V := dom g) hs) (B.chart i p) id J * ψ (B.chart i p))) = _
        rw [jacEntry_change (B := B) (i := i) (j := j) hs id J p hpi hpj, heq, e]
        ring
      _ = _ := by rw [ho i j p hpi hpj, hh, one_mul]; rfl
  · rw [TestFunction.zero_on_compl _ hx, TestFunction.zero_on_compl _ hx]

open Filter Function Set
open scoped Topology
theorem partitionExists : PartitionExists := by
  classical
  intro d B K hK
  let : ChartedSpace (Space d) B.M :=
    ⟨range B.chart, fun p => B.chart (B.cover p).choose,
      fun p => (B.cover p).choose_spec, fun p => mem_range_self _⟩
  let : LocallyCompactSpace B.M := ChartedSpace.locallyCompactSpace (Space d) B.M
  obtain ⟨L,hL,hKL,_⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  let O : Option B.I → Set B.M := fun a => a.elim Kᶜ (fun i => (B.chart i).source ∩ interior L)
  have ho : ∀ i, IsOpen (O i)
    | none => hK.isClosed.isOpen_compl
    | some i => (B.chart i).open_source.inter isOpen_interior
  have hc (x : B.M) : ∃ i, x ∈ O i := by
    by_cases hx : x ∈ K
    · obtain ⟨i,hi⟩ := B.cover x
      exact ⟨some i,hi,hKL hx⟩
    · exact ⟨none,hx⟩
  obtain ⟨w,hl,ht,hs,hd⟩ := SectionGlue.partition (D01_03Spec.atlas B) O ho hc
  have hf := (hl.comp_injective (Option.some_injective B.I)).finite_nonempty_inter_compact hL
  have aux (i : B.I) : ∃ φ : TestSpace ℂ (chartOpen B i),
      ScalarRepresentative (B := B) i φ (fun p => ↑(w (some i) p)) := by
    let c := w (some i)
    have hu : tsupport c ⊆ (B.chart i).source := fun _ h => (ht (some i) h).1
    have hk : IsCompact (tsupport c) :=
      hL.of_isClosed_subset (isClosed_tsupport _) fun _ h => interior_subset (ht (some i) h).2
    let S := B.chart i '' tsupport c
    have hS : IsCompact S := hk.image_of_continuousOn ((B.chart i).continuousOn.mono hu)
    have hT : S ⊆ chartOpen B i := image_subset_iff.mpr fun _ h => (B.chart i).map_source (hu h)
    let f := (B.chart i).target.indicator (c ∘ (B.chart i).symm)
    have hsm (x) (hx : x ∈ (B.chart i).target) : ContDiffAt ℝ ∞ f x := by
      apply (hd (some i) i x hx).congr_of_eventuallyEq
      filter_upwards [(B.chart i).open_target.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    obtain ⟨φ,hφ⟩ := SectionGlue.makeTest (B.chart i).open_target (U := chartOpen B i)
      Set.Subset.rfl hsm (v := fun _ => (1 : ℂ)) (fun _ _ => contDiffAt_const) hS hT (by
        intro x hx
        by_cases h : x ∈ (B.chart i).target
        · have hn : (B.chart i).symm x ∉ tsupport c := fun e => hx ⟨_,e,(B.chart i).right_inv h⟩
          simp [f,h,image_eq_zero_of_notMem_tsupport hn]
        · simp [f,h])
    refine ⟨φ, fun p => ⟨fun hp => ?_,fun hp => ?_⟩⟩
    · simp [hφ, f, (B.chart i).map_source hp,(B.chart i).left_inv hp, Complex.real_smul,c]
    · exact Complex.ofReal_eq_zero.mpr (image_eq_zero_of_notMem_tsupport (f := c) (mt (@hu p) hp))
  choose φ hφ using aux
  refine ⟨⟨hf.toFinset, fun i => ⟨_,φ i,hφ i⟩,?_⟩⟩
  intro x hx
  have hn : x ∉ tsupport (w none) := fun h => ht none h hx
  filter_upwards [(isClosed_tsupport (w none)).isOpen_compl.mem_nhds hn] with y hy
  have hsub : support (fun i => w (some i) y) ⊆ ↑hf.toFinset := by
    intro i hi
    exact hf.mem_toFinset.mpr ⟨y,hi,interior_subset (ht (some i) (subset_tsupport _ hi)).2⟩
  have e := hs y
  rw [finsum_option (f := fun a => w a y) (hf := hf.toFinset.finite_toSet.subset hsub),
    image_eq_zero_of_notMem_tsupport hy, zero_add, finsum_eq_sum_of_support_subset _ hsub] at e
  change ∑ i ∈ hf.toFinset, (↑(w (some i) y) : ℂ) = 1
  exact_mod_cast e

def region (a : ChartWeight B i) := (B.chart i).symm '' tsupport a.test

lemma region_compact (a : ChartWeight B i) : IsCompact (region a) :=
  a.test.hasCompactSupport.image_of_continuousOn
    ((B.chart i).symm.continuousOn.mono a.test.tsupport_subset)

lemma region_sub (a : ChartWeight B i) : region a ⊆ (B.chart i).source := by
  rintro _ ⟨y,hy,rfl⟩
  exact (B.chart i).map_target (a.test.tsupport_subset hy)

lemma region_zero (a : ChartWeight B i) (p : B.M) (hp : p ∉ region a) : a.val p = 0 := by
  by_cases h : p ∈ (B.chart i).source
  · rw [(a.rep p).1 h]
    exact image_eq_zero_of_notMem_tsupport fun e => hp ⟨_,e,(B.chart i).left_inv h⟩
  · exact (a.rep p).2 h

def factor (a : ChartWeight B i) (j : B.I) : SmoothCoefficient ℂ (chartOpen B j) :=
  ⟨a.val ∘ (B.chart j).symm, by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have h := (B.chart j).continuousAt_symm hx
    by_cases e : (B.chart j).symm x ∈ region a
    · have ht := region_sub a e
      have hs := B.smooth j i _ ((B.chart j).map_target hx) ht
      rw [(B.chart j).right_inv hx] at hs
      apply (a.test.contDiff.contDiffAt.comp x hs).congr_of_eventuallyEq
      filter_upwards [h.preimage_mem_nhds ((B.chart i).open_source.mem_nhds ht)] with y hy
      exact (a.rep _).1 hy
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [h.preimage_mem_nhds ((region_compact a).isClosed.isOpen_compl.mem_nhds e)] with y hy
      exact region_zero a _ hy⟩

lemma rep_mul (a : ChartWeight B i) (b : ChartWeight B j) :
    ScalarRepresentative (B := B) i (testMultiplier (factor b i) a.test)
      (fun p => a.val p * b.val p) := by
  intro p
  constructor
  · intro hp
    dsimp only
    rw [testMultiplier_apply, (a.rep p).1 hp]
    simp [factor,(B.chart i).left_inv hp,mul_comm]
  · intro hp
    simp [(a.rep p).2 hp]

variable {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {K : Set B.M} {k : ℕ}

lemma test_split {w : Family B E k} (hw : Supported w K) (P : ChartPartition B K)
    (i : B.I) (I : Slots d k) (φ : TestSpace ℂ (chartOpen B i)) :
    coefficientValue (w i) I φ =
      ∑ j ∈ P.s, coefficientValue (w i) I (testMultiplier (factor (P.w j) i) φ) := by
  rw [← map_sum, ← sub_eq_zero, ← map_sub]
  apply hw
  intro x hx hk
  filter_upwards [(B.chart i).continuousAt_symm hx |>.eventually (P.unity _ hk)] with y hy
  change φ y - (∑ j ∈ P.s, testMultiplier (factor (P.w j) i) φ) y = 0
  rw [eval_sum]
  simp only [testMultiplier_apply, factor, comp_apply, ← Finset.sum_mul, hy, one_mul, sub_self]

theorem traceIndependent : TraceIndependent.{u} := by
  intro d B E _ _ _ _ _ w ho hw K L P Q hK hL
  unfold traceForm
  conv_lhs =>
    arg 2
    ext i
    rw [test_split hL Q]
  conv_rhs =>
    arg 2
    ext j
    rw [test_split hK P]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply topOverlap w ho hw i j _ _ _ (rep_mul (P.w i) (Q.w j))
  simpa only [mul_comm] using rep_mul (Q.w j) (P.w i)

def localize (a : ChartWeight B i) (w : Family B E k) : Family B E k :=
  fun j => times (factor a j) (w j)

lemma localize_compatible (a : ChartWeight B i) {w : Family B E k} (hw : Compatible w) :
    Compatible (localize a w) := by
  intro j l
  obtain ⟨hs,N,hn,h⟩ := hw j l
  refine ⟨hs,N,hn,?_⟩
  let g := overlapMap B j l
  dsimp only [localize]
  rw [restrict_times, restrict_times, h, mul_pull hs hn]
  apply AlternatingMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro φ
  let z := coframePull N (coordinates (V := dom g) hs) k
    (restrict (show dom g.symm ≤ chartOpen B l from fun _ hx => hx.1) (w l))
  apply congrArg ⇑(z v)
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ dom g
  · change a.val ((B.chart j).symm x) * φ x =
      a.val ((B.chart l).symm (B.chart l ((B.chart j).symm x))) * φ x
    rw [(B.chart l).left_inv (show (B.chart j).symm x ∈ (B.chart l).source from hx.2)]
  · rw [TestFunction.zero_on_compl _ hx, TestFunction.zero_on_compl _ hx]

lemma localize_support (a : ChartWeight B i) (w : Family B E k) :
    Supported (localize a w) (region a) := by
  intro j I φ hφ
  change coefficientValue (w j) I (testMultiplier (factor a j) φ) = 0
  suffices h : testMultiplier (factor a j) φ = 0 by rw [h,map_zero]
  apply TestFunction.ext
  intro x
  rw [testMultiplier_apply]
  by_cases hx : x ∈ (B.chart j).target
  · by_cases he : (B.chart j).symm x ∈ region a
    · rw [(hφ x hx he).eq_of_nhds, Pi.zero_apply,mul_zero]; rfl
    · change a.val ((B.chart j).symm x) * φ x = 0
      rw [region_zero a _ he,zero_mul]
  · rw [TestFunction.zero_on_compl φ hx]; exact mul_zero _

lemma localize_preserve (a : ChartWeight B i) {w : Family B E k} (hw : Supported w K) :
    Supported (localize a w) K := by
  intro j I φ hφ
  apply hw j I (testMultiplier (factor a j) φ)
  intro x hx hk
  filter_upwards [hφ x hx hk] with y hy
  rw [testMultiplier_apply,hy,Pi.zero_apply,mul_zero]

lemma derivative_support {w : Family B E k} (hw : Supported w K) :
    Supported (localD w) K := by
  intro i I φ hφ
  rw [localD,d_coeff,sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [smul_apply]
  change _ • (-coefficientValue (w i) (j.removeNth I) (delta (coordinateVector d (I j)) φ)) = 0
  rw [hw,neg_zero,smul_zero]
  intro x hx hk
  rw [delta_apply]
  filter_upwards [(hφ x hx hk).eventuallyEq_nhds] with y hy
  simp [hy.fderiv_eq]

lemma single_partition (a : ChartWeight B i) :
    ∃ P : ChartPartition B (region a), P.s = {i} := by
  classical
  obtain ⟨χ,_,U,hU,_,hχ⟩ := cutoff d (chartOpen B i)
    ⟨tsupport a.test,a.test.hasCompactSupport⟩ a.test.tsupport_subset
  let ψ : TestSpace ℂ (chartOpen B i) := TestFunction.postcompCLM Complex.ofRealCLM χ
  let f := (B.chart i).source.indicator (ψ ∘ (B.chart i))
  have hf : ScalarRepresentative (B := B) i ψ f := fun p =>
    ⟨fun hp => indicator_of_mem hp _,fun hp => indicator_of_notMem hp _⟩
  let v : ∀ j, ChartWeight B j := Function.update (fun j =>
    (⟨0,0,fun _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩ : ChartWeight B j)) i ⟨f,ψ,hf⟩
  refine ⟨⟨{i},v,?_⟩,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  have ht := a.test.tsupport_subset hx
  have hs := (B.chart i).map_target ht
  have he : B.chart i ((B.chart i).symm x) ∈ U := by rw [(B.chart i).right_inv ht]; exact hU hx
  filter_upwards [(B.chart i).open_source.mem_nhds hs,
    ((B.chart i).continuousAt hs).preimage_mem_nhds (U.isOpen.mem_nhds he)] with y hy hu
  simp only [Finset.sum_singleton,v,Function.update_self]
  rw [(hf y).1 hy]
  change (↑(χ (B.chart i y)) : ℂ) = 1
  rw [hχ _ hu,Complex.ofReal_one]

lemma stokes_single {n : ℕ} {B : Charts (Space (n+1))} (w : Family B E n)
    {K : Set B.M} (P : ChartPartition B K) (i : B.I) (hs : P.s = {i})
    (hw : Supported w K) : traceForm P (localD w) = 0 := by
  rw [traceForm, hs, Finset.sum_singleton, localD,d_coeff,sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [smul_apply]
  change _ • (-coefficientValue (w i) (j.removeNth id)
    (delta (coordinateVector (n+1) j) (P.w i).test)) = 0
  rw [hw,neg_zero,smul_zero]
  intro x hx hk
  have e : ⇑(P.w i).test =ᶠ[𝓝 x] (fun _ => (1 : ℂ)) := by
    filter_upwards [(B.chart i).open_target.mem_nhds hx,
      ((B.chart i).continuousAt_symm hx).eventually (P.unity _ hk)] with y hy hu
    rw [hs, Finset.sum_singleton, ((P.w i).rep _).1 ((B.chart i).map_target hy),
      (B.chart i).right_inv hy] at hu
    exact hu
  rw [delta_apply]
  filter_upwards [e.eventuallyEq_nhds] with y hy
  simp [hy.fderiv_eq]

theorem stokes : Stokes.{u} := by
  intro n B E _ _ _ _ _ w ho hw K P hk
  let v := fun i => localize (P.w i) w
  have h (i : B.I) : w i = ∑ j ∈ P.s, v j i := by
    apply coefficientExt
    intro I
    apply ContinuousLinearMap.ext
    intro φ
    rw [coefficient_sum,sum_apply]
    exact test_split hk P i I φ
  have he : traceForm P (localD w) = ∑ j ∈ P.s, traceForm P (localD (v j)) := by
    unfold traceForm
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [localD,h i,d_sum,coefficient_sum,sum_apply]
  rw [he]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨Q,hQ⟩ := single_partition (P.w j)
  rw [traceIndependent _ ho (chartDifferential _ (localize_compatible (P.w j) hw)).1
    K _ P Q (derivative_support (localize_preserve _ hk))
      (derivative_support (localize_support _ w))]
  exact stokes_single _ Q j hQ (localize_support _ w)

variable {p : ℕ}
lemma slots_vanish {U : Opens (Space d)} (A : Slots d p → DistFormValue U E k)
    (φ : TestSpace ℂ U) (h : ∀ I J, coefficientValue (A I) J φ = 0)
    (I : Slots d (k+p)) : coefficientValue (assembleSlots k p A) I φ = 0 := by
  induction p with
  | zero => exact h Fin.elim0 I
  | succ p ih =>
    rw [slots_succ]
    let v := fun i => assembleSlots k p (fun J => A (Fin.cons i J))
    change ((p : ℂ)+1)⁻¹ • coefficientValue (altFamily v) I φ = 0
    rw [altFamily_coeff,sum_apply]
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    rw [smul_apply]
    exact smul_eq_zero_of_right _ (ih _ (fun J => h (Fin.cons (I j) J)) _)

lemma product_support {a : SmoothFamily B p} (ha : SmoothSupported a K) (w : Family B E k) :
    Supported (smoothFamilyProduct a w) K := by
  intro i I φ hφ
  apply slots_vanish (fun J => times (component (a i) J) (w i)) φ _ I
  intro J T
  change coefficientValue (w i) T (testMultiplier (component (a i) J) φ) = 0
  suffices h : testMultiplier (component (a i) J) φ = 0 by rw [h,map_zero]
  apply TestFunction.ext
  intro x
  rw [testMultiplier_apply]
  change (coefficientValue (a i) J).val x * φ x = 0
  by_cases hx : x ∈ (B.chart i).target
  · by_cases e : (B.chart i).symm x ∈ K
    · exact mul_eq_zero_of_right _ (hφ x hx e).eq_of_nhds
    · rw [ha i J x hx e,zero_mul]
  · exact mul_eq_zero_of_right _ (TestFunction.zero_on_compl φ hx)

lemma degree_change_laws {m n : ℕ} (h : m = n) (v : Family B E m) (hv : Compatible v)
    (hs : Supported v K) : Compatible (changeDegree h v) ∧ Supported (changeDegree h v) K := by
  subst n
  exact ⟨hv,hs⟩

theorem pairingIndependent : PairingIndependent.{u} := by
  intro d k p B E _ _ _ _ _ w a ho hw ha h K L P Q hK hL
  have e := productCompatible a w ha hw
  have s := degree_change_laws h _ e (product_support hK w)
  exact congrArg ((-1 : ℤ)^(k*p) • ·) (traceIndependent _ ho s.1 K L P Q s.2
    (degree_change_laws h _ e (product_support hL w)).2)

lemma smooth_support_d {a : SmoothFamily B p} (ha : SmoothSupported a K) (hk : IsCompact K) :
    SmoothSupported (smoothFamilyD a) K := by
  intro i I x hx hn
  let ev : SmoothFunctions ℂ (chartOpen B i) →ₗ[ℂ] ℂ :=
    { toFun := fun g => g.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (coefficientValue (smoothD (a i)) I) = 0
  rw [smoothD,alternate_coeff,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_zsmul]
  apply smul_eq_zero_of_right
  let g := (coefficientValue (a i) (j.removeNth I)).val
  have he : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [(B.chart i).open_target.mem_nhds hx,
      ((B.chart i).continuousAt_symm hx).preimage_mem_nhds
        (hk.isClosed.isOpen_compl.mem_nhds hn)] with y hy h
    exact ha i _ y hy h
  change (B.chart i).target.indicator (fun z => fderiv ℝ g z (coordinateVector d (I j))) x = 0
  simp [hx,he.fderiv_eq]

lemma trace_add_sign (P : ChartPartition B K) (v w : Family B E d) (c : ℤ) :
    traceForm P (v + c • w) = traceForm P v + c • traceForm P w := by
  unfold traceForm
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => rfl

omit [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] in
lemma pairing_sign (k q : ℕ) (x y : E) (h : x + (-1 : ℤ)^q • y = 0) :
    (-1 : ℤ)^((k+1)*q) • y = (-1 : ℤ)^(k+1) • (-1 : ℤ)^(k*(q+1)) • x := by
  have he : x = (-1 : ℤ)^(q+1) • y := by
    rw [pow_succ',mul_smul,neg_one_smul]
    exact add_eq_zero_iff_eq_neg.mp h
  rw [he,smul_smul,smul_smul,← pow_add,← pow_add,
    show k+1+k*(q+1)+(q+1) = (k+1)*q + 2*(k+1) by ring,
    pow_add,pow_mul]
  simp

theorem orientedTranspose : OrientedTranspose.{u} := by
  intro k q B E _ _ _ _ _ w a ho hw ha K hk hs
  refine ⟨smooth_support_d hs hk,fun P => ?_⟩
  obtain ⟨hc,_,_,hleib⟩ := globalLeibniz a w ha hw
  have h := stokes _ ho hc K P (product_support hs w)
  rw [hleib,trace_add_sign] at h
  exact pairing_sign k q _ _ h

end JointAnalysis.AN11.D01_04
