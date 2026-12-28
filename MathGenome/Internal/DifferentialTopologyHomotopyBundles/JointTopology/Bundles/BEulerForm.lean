import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernLine
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEulerForm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPfaffian
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerClassComparison
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.EulerForm
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData P202.ConnectionData
open Geo0702.BundleData (IsMetricCompatible)
open Geo0702.FrameData (BundleOrientation)
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
  Specs.Geo0702.Euler.PfaffianAlgebra
open Geo0702.Euler.PfaffianLocalAlgebra Frames
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 300000
universe u v

theorem comparison_conditional.{a,b} : comparisonType.{a,b} :=
  Geo0702.Euler.EulerClassComparison.eulerClassComparison.{a,b}

theorem line_conditional (lineProof : ChernLine.resultType) : lineType := by
  have h (a : ℝ) : realMatrix a 0 1 = -a ∧
      Pfaffian.pf 1 ((2 * Real.pi)⁻¹ • realMatrix a) = -a / (2 * Real.pi) := by
    have H : (2 * Real.pi)⁻¹ • realMatrix a =
        !![0, -a / (2 * Real.pi); -(-a / (2 * Real.pi)), 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [realMatrix, div_eq_mul_inv, mul_comm]
    exact ⟨by simp [realMatrix], (by rw [H]; exact Pfaffian.Results.normalization.1 _)⟩
  refine ⟨h, ?_, lineProof⟩
  intro C Q
  simp only [ChernLine.Normalized, fun a => (h a).2]

open private eval_degree_cast eval_wedgeProduct from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
open private rowOfPair columnOfPair from
  MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian

theorem plane_conditional : planeType.{u} := by
  intro n M _ S A hA
  have h := Geo0702.Euler.Pfaffian.curvatureMatrix_rankTwo A hA
  refine ⟨h, ?_⟩
  rw [← h]
  unfold eulerFormValue
  rw [pow_one]
  congr 1
  generalize hF : curvatureMatrixValue A = F
  have hs := Geo0702.Euler.Pfaffian.curvatureMatrix_skew A hA
  rw [hF] at hs
  have hn : (1 : Equiv.Perm (Fin (2*1))) ≠ Equiv.swap 0 1 := by
    intro he
    have hh := congrArg (fun σ : Equiv.Perm (Fin (2*1)) => σ 0) he
    simp at hh
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin (2*1)))) = {1, Equiv.swap 0 1} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hn, Fintype.card_perm]
  apply eval_injective
  intro p
  unfold pfaffianValue
  rw [eval_degree_cast p (show (∑ _ : Fin 1, (2 : ℕ)) = 2*1 by simp)]
  simp only [polarizedPfaffianValue, hu,
    Finset.sum_insert (Finset.notMem_singleton.mpr hn), Finset.sum_singleton]
  simp [rowOfPair, columnOfPair, eval_wedgeProduct, List.ofFn_succ, hs 1 0]
  erw [map_neg (evalForm (S := S) p 2) (F 0 1), smul_neg, neg_neg, ← add_smul]
  norm_num

private theorem scaleNeg {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (c : ℝ) (x y : smoothFormValue S k)
    (h : x = -y) : c • x = -(c • y) := by rw [h]; exact smul_neg c y

private theorem castNeg {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {i j : ℕ} (h : i = j) (x : smoothFormValue S i) :
    cast (congrArg (smoothFormValue S) h) (-x) = -cast (congrArg (smoothFormValue S) h) x := by
  subst j
  rfl

private theorem permNeg {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {I : Type} [Fintype I]
    (e : Equiv.Perm I) (f g : I → smoothFormValue S k) (h : ∀ i, f i = -g (e i)) :
    ∑ i, f i = -∑ i, g i :=
  (Fintype.sum_equiv e f (fun j => -g j) h).trans (Finset.sum_neg_distrib g)

private theorem signed {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (c : ℝ) (x : smoothFormValue S k) :
    c • x = -((-c) • x) := by
  exact (neg_neg (c • x)).symm.trans (congrArg Neg.neg (neg_smul c x).symm)

private theorem reverseMatrix {n m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (A D : SquareForms S (2*m) 1)
    (τ : Equiv.Perm (Fin (2*m))) (hτ : Equiv.Perm.sign τ = -1)
    (hD : ∀ i j, D i j = A (τ i) (τ j)) :
    eulerFormValue (curvatureMatrixValue D) = -eulerFormValue (curvatureMatrixValue A) := by
  have hc (i j) : curvatureMatrixValue D i j = curvatureMatrixValue A (τ i) (τ j) := by
    simp only [curvatureMatrixValue, Matrix.add_apply, Matrix.of_apply, matrixWedgeValue, hD]
    rw [Equiv.sum_comp τ (fun r => wedgeValue (A (τ i) r) (A r (τ j)))]
  unfold eulerFormValue pfaffianValue polarizedPfaffianValue
  apply scaleNeg
  refine Eq.trans ?_ (castNeg (show (∑ _ : Fin m, (2 : ℕ)) = 2*m by simp [Nat.mul_comm]) _)
  apply congrArg
  apply scaleNeg
  apply permNeg (Equiv.mulLeft τ)
  intro σ
  simp only [Equiv.coe_mulLeft, map_mul, hτ, neg_one_mul, Units.val_neg,
    Int.cast_neg, Equiv.Perm.mul_apply, hc]
  exact signed _ _

private theorem orientation_perm {r : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin r) ℝ V) (τ : Equiv.Perm (Fin r)) (hτ : Equiv.Perm.sign τ = -1) :
    (b.reindex τ.symm).orientation = -b.orientation := by
  apply (b.orientation_ne_iff_eq_neg _).mp
  intro h
  have hp := (Module.Basis.orientation_eq_iff_det_pos b _).mp h.symm
  have he : ⇑(b.reindex τ.symm) = b ∘ τ := by ext i; simp
  rw [he, AlternatingMap.map_perm, hτ, Module.Basis.det_self] at hp
  norm_num at hp

theorem reversal_conditional : reversalType.{u,v} := by
  intro n m M _ S ι E _ _ _ B hm g o o' ho C hC ω hω U hU b hb
  let i₀ : Fin (2*m) := ⟨0, by omega⟩
  let i₁ : Fin (2*m) := ⟨1, by omega⟩
  let τ := Equiv.swap i₀ i₁
  have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h))
  let e : LocalFrame B U hU :=
    { section_ := fun j => b.section_ (τ j)
      basis := fun p => (b.basis p).reindex τ.symm
      basis_eq := fun p j => by simp [b.basis_eq]
      smooth := fun j => b.smooth (τ j) }
  have he (p : U) (i) : e.basis p i = b.basis p (τ i) := by simp [e]
  have pos : isPositiveOrthonormalValue g o e := by
    intro p
    constructor
    · intro i j
      rw [he, he, (hb p).1]
      simp
    · change ((b.basis p).reindex τ.symm).orientation = _
      rw [orientation_perm _ _ hτ, (hb p).2, ho]
      exact neg_neg (o.fiber p.val)
  refine (map_neg (pullbackValue Subtype.val (frameDomainValue S U hU).smooth_inclusion (2*m)) ω).trans ?_
  rw [hω U hU e pos]
  unfold localEulerFormValue
  refine (neg_eq_iff_eq_neg (a := eulerFormValue (curvatureMatrixValue (connectionMatrixValue C e)))).mpr ?_
  apply reverseMatrix _ _ τ hτ
  intro i j
  apply Subtype.ext
  funext p
  apply (exteriorPower.oneEquiv ℝ _).injective
  ext X
  rw [Geo0702.Euler.Pfaffian.connectionMatrix_apply g o C e pos,
      Geo0702.Euler.Pfaffian.connectionMatrix_apply g o' C b hb]
  simp only [he]
  rfl

end JointTopology.Bundles.EulerForm

section
universe manual_level0 manual_level1
theorem _root_.«JointTopology».«Bundles».«EulerForm».«comparison» : _root_.«JointTopology».«Bundles».«EulerForm».«comparisonType».{manual_level0, manual_level1} :=
  @_root_.«JointTopology».«Bundles».«EulerForm».«comparison_conditional».{manual_level0, manual_level1}
end

section
universe manual_level0
theorem _root_.«JointTopology».«Bundles».«EulerForm».«plane» : _root_.«JointTopology».«Bundles».«EulerForm».«planeType».{manual_level0} :=
  @_root_.«JointTopology».«Bundles».«EulerForm».«plane_conditional».{manual_level0}
end

theorem _root_.«JointTopology».«Bundles».«EulerForm».«line» : _root_.«JointTopology».«Bundles».«EulerForm».«lineType» :=
  @_root_.«JointTopology».«Bundles».«EulerForm».«line_conditional» (@_root_.«JointTopology».«Bundles».«ChernLine».«comparison»)

section
universe manual_level0 manual_level1
theorem _root_.«JointTopology».«Bundles».«EulerForm».«reversal» : _root_.«JointTopology».«Bundles».«EulerForm».«reversalType».{manual_level0, manual_level1} :=
  @_root_.«JointTopology».«Bundles».«EulerForm».«reversal_conditional».{manual_level0, manual_level1}
end
