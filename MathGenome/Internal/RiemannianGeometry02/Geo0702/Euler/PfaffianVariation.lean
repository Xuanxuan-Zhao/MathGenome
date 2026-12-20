import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianAlgebra
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.PfaffianVariation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Multilinear.Basic
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo0702.Euler.PfaffianVariation

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.ExteriorData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
  Specs.Geo0702.Euler.PfaffianAlgebra Specs.Geo0702.Euler.PfaffianVariation
open P202.ConnectionData
open scoped BigOperators Topology

universe u v

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private def wedgeLinear (k l : ℕ) :
    smoothFormValue S k →ₗ[ℝ] smoothFormValue S l →ₗ[ℝ] smoothFormValue S (k+l) where
  toFun α := {
    toFun := wedgeValue α
    map_add' := fun β γ => by
      apply Subtype.ext
      funext p
      exact map_add (wedge (V := TangentSpace S p) (α.val p)) (β.val p) (γ.val p)
    map_smul' := fun c β => by
      apply Subtype.ext
      funext p
      exact map_smul (wedge (V := TangentSpace S p) (α.val p)) c (β.val p) }
  map_add' := fun α β => by
    apply LinearMap.ext
    intro γ
    apply Subtype.ext
    funext p
    exact congrFun (congrArg DFunLike.coe (map_add (wedge (V := TangentSpace S p) (k := k) (l := l)) (α.val p) (β.val p))) (γ.val p)
  map_smul' := fun c α => by
    apply LinearMap.ext
    intro β
    apply Subtype.ext
    funext p
    exact congrFun (congrArg DFunLike.coe (map_smul (wedge (V := TangentSpace S p) (k := k) (l := l)) c (α.val p))) (β.val p)

private def formDegreeEquiv {k l : ℕ} (h : k = l) :
    smoothFormValue S k ≃ₗ[ℝ] smoothFormValue S l :=
  LinearEquiv.cast (M := smoothFormValue S) h

private theorem formDegreeEquiv_apply {k l : ℕ} (h : k = l) (α : smoothFormValue S k) :
    formDegreeEquiv h α = cast (congrArg (smoothFormValue S) h) α := by
  subst l
  rfl

private def prependMultilinear {m : ℕ} {V : Fin (m+1) → Type u}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℝ (V i)]
    {W Z : Type u} [AddCommMonoid W] [Module ℝ W] [AddCommMonoid Z] [Module ℝ Z]
    (L : V 0 →ₗ[ℝ] W →ₗ[ℝ] Z)
    (F : MultilinearMap ℝ (fun i : Fin m => V i.succ) W) :
    MultilinearMap ℝ V Z :=
  MultilinearMap.mk' (fun x => L (x 0) (F (Fin.tail x))) (by
    intro x i y z
    cases i using Fin.cases with
    | zero =>
      simp only [Function.update_self, Fin.tail_update_zero, map_add, LinearMap.add_apply]
    | succ i =>
      simp only [Function.update_of_ne ((Fin.succ_ne_zero i).symm), Fin.tail_update_succ,
        MultilinearMap.map_update_add, map_add]) (by
    intro x i c y
    cases i using Fin.cases with
    | zero =>
      simp only [Function.update_self, Fin.tail_update_zero, map_smul, LinearMap.smul_apply]
    | succ i =>
      simp only [Function.update_of_ne ((Fin.succ_ne_zero i).symm), Fin.tail_update_succ,
        MultilinearMap.map_update_smul, map_smul])

private def wedgeProductMultilinear : {m : ℕ} → (k : Fin m → ℕ) →
    MultilinearMap ℝ (fun i => smoothFormValue S (k i)) (smoothFormValue S (∑ i, k i))
  | 0, k => MultilinearMap.constOfIsEmpty ℝ _
      (formDegreeEquiv (by simp : 0 = ∑ i, k i) (unitFormValue S))
  | m+1, k =>
    (formDegreeEquiv (S := S) (Fin.sum_univ_succ k).symm).toLinearMap.compMultilinearMap
      (prependMultilinear (V := fun i => smoothFormValue S (k i))
        (wedgeLinear (S := S) (k 0) (∑ i : Fin m, k i.succ))
        (wedgeProductMultilinear (fun i : Fin m => k i.succ)))

private theorem wedgeProductMultilinear_apply : ∀ {m : ℕ} (k : Fin m → ℕ)
    (x : (i : Fin m) → smoothFormValue S (k i)),
    wedgeProductMultilinear k x = wedgeProductValue k x
  | 0, k, _ => formDegreeEquiv_apply _ _
  | m+1, k, x => by
    change formDegreeEquiv (Fin.sum_univ_succ k).symm
      (wedgeValue (x 0) (wedgeProductMultilinear (fun i : Fin m => k i.succ) (Fin.tail x))) = _
    rw [wedgeProductMultilinear_apply, formDegreeEquiv_apply]
    rfl

open private rowOfPair columnOfPair from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian

private def entryLinear {k r : ℕ} (i j : Fin r) :
    SquareForms S r k →ₗ[ℝ] smoothFormValue S k where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pfaffianMultilinear {m : ℕ} (k : Fin m → ℕ) :
    MultilinearMap ℝ (fun i => SquareForms S (2*m) (k i))
      (smoothFormValue S (∑ i, k i)) :=
  ((2 : ℝ)^m * (m.factorial : ℝ))⁻¹ •
    ∑ σ : Equiv.Perm (Fin (2*m)), (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) •
      (wedgeProductMultilinear (S := S) k).compLinearMap (fun i =>
        entryLinear (S := S) (σ (rowOfPair i)) (σ (columnOfPair i)))

private theorem pfaffianMultilinear_apply {m : ℕ} (k : Fin m → ℕ)
    (F : (i : Fin m) → SquareForms S (2*m) (k i)) :
    pfaffianMultilinear k F = polarizedPfaffianValue k F := by
  unfold pfaffianMultilinear polarizedPfaffianValue
  simp only [smul_apply, sum_apply,
    MultilinearMap.compLinearMap_apply, wedgeProductMultilinear_apply]
  rfl

private def matrixWedgeLinear {r k l : ℕ} :
    SquareForms S r k →ₗ[ℝ] SquareForms S r l →ₗ[ℝ] SquareForms S r (k+l) where
  toFun A := {
    toFun := matrixWedgeValue A
    map_add' := fun B C => by
      apply Matrix.ext
      intro i j
      change (∑ h : Fin r, wedgeLinear (S := S) k l (A i h) (B h j + C h j)) = (∑ h : Fin r, wedgeLinear (S := S) k l (A i h) (B h j)) +
        (∑ h : Fin r, wedgeLinear (S := S) k l (A i h) (C h j))
      simp only [map_add, Finset.sum_add_distrib]
    map_smul' := fun (t : ℝ) B => by
      apply Matrix.ext
      intro i j
      change (∑ h : Fin r, wedgeLinear (S := S) k l (A i h) (t • B h j)) = t • (∑ h : Fin r, wedgeLinear (S := S) k l (A i h) (B h j))
      simp only [map_smul, Finset.smul_sum] }
  map_add' := fun A B => by
    apply LinearMap.ext
    intro C
    apply Matrix.ext
    intro i j
    change (∑ h : Fin r, wedgeLinear (S := S) k l (A i h + B i h) (C h j)) = (∑ h : Fin r, wedgeLinear (S := S) k l (A i h) (C h j)) +
      (∑ h : Fin r, wedgeLinear (S := S) k l (B i h) (C h j))
    simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' := fun (t : ℝ) A => by
    apply LinearMap.ext
    intro C
    apply Matrix.ext
    intro i j
    change (∑ h : Fin r, wedgeLinear (S := S) k l (t • A i h) (C h j)) = t • (∑ h : Fin r, wedgeLinear (S := S) k l (A i h) (C h j))
    simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum]

private def matrixDLinear {r k : ℕ} : SquareForms S r k →ₗ[ℝ] SquareForms S r (k+1) where
  toFun := matrixDValue
  map_add' := by
    intro A B
    apply Matrix.ext
    intro i j
    exact map_add (exteriorDerivativeValue S k) (A i j) (B i j)
  map_smul' := by
    intro c A
    apply Matrix.ext
    intro i j
    exact map_smul (exteriorDerivativeValue S k) c (A i j)

private theorem matrixWedge_eq_linear {r k l : ℕ} (A : SquareForms S r k)
    (B : SquareForms S r l) : matrixWedgeValue A B = matrixWedgeLinear A B := rfl

private theorem matrixD_eq_linear {r k : ℕ} (A : SquareForms S r k) :
    matrixDValue A = matrixDLinear A := rfl

private theorem covariantD_one {r : ℕ} (A B : SquareForms S r 1) :
    covariantDValue A B = matrixDValue B + (matrixWedgeValue A B + matrixWedgeValue B A) := by
  unfold covariantDValue gradedCommutatorValue
  apply Matrix.ext
  intro i j
  change matrixDValue B i j +
      (matrixWedgeValue A B i j - ((-1 : ℝ) ^ (1*1)) • matrixWedgeValue B A i j) =
    matrixDValue B i j + (matrixWedgeValue A B i j + matrixWedgeValue B A i j)
  rw [Nat.mul_one, pow_one]
  exact congrArg (matrixDValue B i j + ·)
    ((congrArg (matrixWedgeValue A B i j - ·)
      (neg_one_smul ℝ (matrixWedgeValue B A i j))).trans (sub_neg_eq_add _ _))

private theorem curvature_eq_matrixD {r : ℕ} (A : SquareForms S r 1) :
    curvatureMatrixValue A = matrixDValue A + matrixWedgeValue A A := rfl

private theorem quadratic_expansion {V W : Type u} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] (D : V →ₗ[ℝ] W) (Q : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (A B : V) (t : ℝ) :
    D (A + t • B) + Q (A + t • B) (A + t • B) =
      (D A + Q A A) + t • (D B + (Q A B + Q B A)) + t^2 • Q B B := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

private theorem affine_commutator_expansion {V W : Type u} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] (D : V →ₗ[ℝ] W) (Q : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (A B : V) (t : ℝ) :
    D B + (Q (A + t • B) B + Q B (A + t • B)) =
      (D B + (Q A B + Q B A)) + (2*t) • Q B B := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

private theorem curvature_affine {r : ℕ} (A B : SquareForms S r 1) (t : ℝ) :
    curvatureMatrixValue (A + t • B) =
      curvatureMatrixValue A + t • covariantDValue A B + t^2 • matrixWedgeValue B B := by
  simp only [curvature_eq_matrixD, covariantD_one, matrixD_eq_linear, matrixWedge_eq_linear]
  exact quadratic_expansion (matrixDLinear (S := S) (r := r) (k := 1))
    (matrixWedgeLinear (S := S) (r := r) (k := 1) (l := 1)) A B t

private theorem covariantD_affine {r : ℕ} (A B : SquareForms S r 1) (t : ℝ) :
    covariantDValue (A + t • B) B =
      covariantDValue A B + (2*t) • matrixWedgeValue B B := by
  simp only [covariantD_one, matrixD_eq_linear, matrixWedge_eq_linear]
  exact affine_commutator_expansion (matrixDLinear (S := S) (r := r) (k := 1))
    (matrixWedgeLinear (S := S) (r := r) (k := 1) (l := 1)) A B t

theorem curvatureVariation_conditional : curvatureVariationType.{u} := by
  intro n a M _ S r A₀ A₁
  let B := A₁ - A₀
  let c₀ := curvatureMatrixValue A₀
  let c₁ := covariantDValue A₀ B
  let c₂ := matrixWedgeValue B B
  have expand (t : ℝ) : curvatureMatrixValue (affineMatrix A₀ A₁ t) =
      c₀ + t • c₁ + t ^ 2 • c₂ := curvature_affine A₀ B t
  refine ⟨Fin.cases c₀ (Fin.cases c₁ (fun _ => c₂)), ?_, ?_⟩
  · intro t
    simpa [Fin.sum_univ_succ, add_assoc] using expand t
  · intro t L
    have hd : (fun s => L (curvatureMatrixValue (affineMatrix A₀ A₁ s))) =
        fun s => L c₀ + s * L c₁ + s ^ 2 * L c₂ := by
      funext s
      simp only [expand, map_add, map_smul, smul_eq_mul]
    rw [hd]
    change HasDerivAt _ (L (covariantDValue (A₀ + t • B) B)) t
    rw [covariantD_affine, map_add, map_smul, smul_eq_mul]
    convert (((hasDerivAt_const t (L c₀)).add
      ((hasDerivAt_id t).mul_const (L c₁))).add
      (((hasDerivAt_id t).pow 2).mul_const (L c₂))) using 1
    · funext x
      simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq, Nat.reduceSubDiff, pow_one, Nat.cast_ofNat, one_mul, mul_one, zero_add]
      rfl

section Bundle

open P202.Geometry.ConnectionForms (section_ext section_add_apply section_smul_apply
  section_neg_apply mulSection_apply local_frame_representative section_evaluation_surjective
  pointDerivative_apply localCov_eq)
open _root_.Geo0702.BundleData (IsMetricCompatible)

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

private def affineConnectionValue (C₀ C₁ : Connection B) (t : ℝ) : Connection B where
  cov := (1 - t) • C₀.cov + t • C₁.cov
  linear_field := by
    intro f X s
    apply section_ext
    intro p
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      section_add_apply, section_smul_apply,
      C₀.linear_field, C₁.linear_field, mulSection_apply]
    module
  leibniz := by
    intro X f s
    apply section_ext
    intro p
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      section_add_apply, section_smul_apply,
      C₀.leibniz, C₁.leibniz, mulSection_apply]
    module

private theorem affine_cov (C₀ C₁ : Connection B) (t : ℝ) (X : Field S) (s : Section B) :
    (affineConnectionValue C₀ C₁ t).cov X s =
      C₀.cov X s + t • (C₁.cov X s - C₀.cov X s) := by
  change (1-t) • C₀.cov X s + t • C₁.cov X s = _
  module

private theorem affine_cov_apply (C₀ C₁ : Connection B) (t : ℝ) (X : Field S)
    (s : Section B) (p : M) :
    ((affineConnectionValue C₀ C₁ t).cov X s).val p =
      (C₀.cov X s).val p + t • ((C₁.cov X s).val p - (C₀.cov X s).val p) :=
  congrArg (fun w : Section B => w.val p) (affine_cov C₀ C₁ t X s)

private theorem affine_metric (g : SmoothFiberMetric B) (C₀ C₁ : Connection B)
    (h₀ : IsMetricCompatible C₀ g.form) (h₁ : IsMetricCompatible C₁ g.form)
    (t : ℝ) : IsMetricCompatible (affineConnectionValue C₀ C₁ t) g.form := by
  intro X s q p
  have h := (h₀ X s q p).symm.trans (h₁ X s q p)
  rw [h₀ X s q p, affine_cov_apply, affine_cov_apply]
  simp only [map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul]
  linear_combination t * h

private theorem affine_pointDerivative (C₀ C₁ : Connection B) (t : ℝ)
    (s : (p : M) → E p) (p : M) (germ : ∃ v : Section B, ∀ᶠ q in 𝓝 p, v.val q = s q)
    (Y : TangentSpace S p) :
    P202.ConnectionData.pointDerivative (affineConnectionValue C₀ C₁ t) s p Y =
      P202.ConnectionData.pointDerivative C₀ s p Y + t •
        (P202.ConnectionData.pointDerivative C₁ s p Y -
          P202.ConnectionData.pointDerivative C₀ s p Y) := by
  obtain ⟨e, he⟩ := germ
  obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle S) p Y
  rw [← hX]
  have eq (C : Connection B) :
      P202.ConnectionData.pointDerivative C s p (X.val p) = (C.cov X e).val p := by
    rw [pointDerivative_apply B C s p ⟨e, he⟩ X]
    exact localCov_eq B C X.val s p X e (Filter.Eventually.of_forall fun _ => rfl) he
  rw [eq, eq, eq, affine_cov_apply]

private theorem eval_connectionMatrix (C : Connection B)
    {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU) (p : U) (i j : Fin r)
    (Y : TangentSpace (frameDomainValue S U hU).manifold p) :
    let O := frameDomainValue S U hU
    let T := O.manifold
    ((exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace T p)))
      ((connectionMatrixValue C b i j).val p)) Y =
      connectionForm C b p i j
        (SmoothManifolds.differential T S Subtype.val O.smooth_inclusion p Y) := by
  dsimp only
  change ((exteriorPower.oneEquiv ℝ _)
    ((exteriorPower.oneEquiv ℝ _).symm ((connectionForm C b p i j).comp _))) Y = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 4000000 in
private theorem affine_connectionMatrix (C₀ C₁ : Connection B) (t : ℝ)
    {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU) :
    connectionMatrixValue (affineConnectionValue C₀ C₁ t) b =
      affineMatrix (connectionMatrixValue C₀ b) (connectionMatrixValue C₁ b) t := by
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext p
  let O := frameDomainValue S U hU
  let T := O.manifold
  change (connectionMatrixValue (affineConnectionValue C₀ C₁ t) b i j).val p =
    (connectionMatrixValue C₀ b i j).val p +
      t • ((connectionMatrixValue C₁ b i j).val p - (connectionMatrixValue C₀ b i j).val p)
  apply (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace T p))).injective
  rw [map_add, map_smul, map_sub]
  apply LinearMap.ext
  intro Y
  let L := SmoothManifolds.differential T S Subtype.val O.smooth_inclusion
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
  erw [eval_connectionMatrix (affineConnectionValue C₀ C₁ t) b p i j Y,
    eval_connectionMatrix C₀ b p i j Y, eval_connectionMatrix C₁ b p i j Y]
  obtain ⟨e, he⟩ := local_frame_representative B b p
  let c : E p.val →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (b.basis p).equivFun.toLinearMap
  let s := SmoothManifolds.SectionExtension.totalSection (b.section_ j)
  change c (P202.ConnectionData.pointDerivative (affineConnectionValue C₀ C₁ t) s p.val (L p Y)) =
    c (P202.ConnectionData.pointDerivative C₀ s p.val (L p Y)) + t •
      (c (P202.ConnectionData.pointDerivative C₁ s p.val (L p Y)) -
        c (P202.ConnectionData.pointDerivative C₀ s p.val (L p Y)))
  rw [affine_pointDerivative C₀ C₁ t s p.val ⟨e j, he j⟩, map_add, map_smul, map_sub]

theorem affineConnection_conditional : affineConnectionType.{u,v} := by
  intro n r a M _ S ι E _ _ _ B g C₀ C₁ h₀ h₁ t
  exact ⟨affineConnectionValue C₀ C₁ t, affine_cov C₀ C₁ t,
    affine_metric g C₀ C₁ h₀ h₁ t, fun b => affine_connectionMatrix C₀ C₁ t b⟩

end Bundle

private theorem multilinear_polynomial {ι : Type v} [Fintype ι] {V : ι → Type u}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℝ (V i)] {W : Type u}
    [AddCommMonoid W] [Module ℝ W] (F : MultilinearMap ℝ V W)
    (d : ι → ℕ) (c : (i : ι) → Fin (d i + 1) → V i) :
    ∃ q : Fin ((∑ i, d i) + 1) → W, ∀ t : ℝ,
      F (fun i => ∑ j : Fin (d i + 1), t ^ j.val • c i j) = ∑ j, t ^ j.val • q j := by
  classical
  let index (j : (i : ι) → Fin (d i + 1)) : Fin ((∑ i, d i) + 1) :=
    ⟨∑ i, (j i).val, Nat.lt_succ_of_le <|
      Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (j i).isLt⟩
  let term (j : (i : ι) → Fin (d i + 1)) := F (fun i => c i (j i))
  refine ⟨fun k => ∑ j ∈ Finset.univ.filter (fun j => index j = k), term j, ?_⟩
  intro t
  rw [F.map_sum]
  simp only [MultilinearMap.map_smul_univ, Finset.prod_pow_eq_pow_sum, Finset.smul_sum]
  calc
    _ = ∑ k, ∑ j ∈ Finset.univ.filter (fun j => index j = k),
          t ^ (index j).val • term j :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := index) (fun j _ => Finset.mem_univ (index j))
        (fun j => t ^ (index j).val • term j)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]

private theorem local_transgression_integrable {m : ℕ}
    (A₀ A₁ : SquareForms S (2*(m+1)) 1) :
    ∃ I, IsPolynomialIntegral (2*(m+1)-1)
      (fun t => ((m+1 : ℕ) * ((2*Real.pi)^(m+1))⁻¹ : ℝ) •
        transgressionIntegrand (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t))) I := by
  let k := transgressionDegrees m
  let d : Fin (m+1) → ℕ := Fin.cases 0 fun _ => 2
  obtain ⟨c, hc, _⟩ := curvatureVariation_conditional A₀ A₁
  let F := (formDegreeEquiv (S := S) (k := ∑ i, k i) (l := 2*(m+1)-1)
    (by rw [Fin.sum_univ_succ]; simp [k, transgressionDegrees, Nat.mul_comm]; omega)).toLinearMap
  let P := (((m+1 : ℕ) * ((2*Real.pi)^(m+1))⁻¹ : ℝ) •
    F.compMultilinearMap (pfaffianMultilinear (S := S) k))
  let coeff : (i : Fin (m+1)) → Fin (d i+1) → SquareForms S (2*(m+1)) (k i) :=
    Fin.cases (fun _ => A₁ - A₀) (fun _ => c)
  obtain ⟨q, hq⟩ := multilinear_polynomial P d coeff
  have hdegree : (∑ i, d i) + 1 = 2*(m+1)-1 := by
    rw [Fin.sum_univ_succ]
    simp [d, Nat.mul_comm]
    omega
  let f (t : ℝ) : smoothFormValue S (2*(m+1)-1) :=
    ((m+1 : ℕ) * ((2*Real.pi)^(m+1))⁻¹ : ℝ) •
      transgressionIntegrand (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t))
  change ∃ I, IsPolynomialIntegral (2*(m+1)-1) f I
  refine Eq.mp (congrArg (fun bound => ∃ I, IsPolynomialIntegral bound f I) hdegree) ?_
  refine ⟨∑ j, ((j.val : ℝ)+1)⁻¹ • q j, q, ?_, rfl⟩
  intro t
  have hslots : (fun i => ∑ j : Fin (d i+1), t ^ j.val • coeff i j) =
      Fin.cases (A₁ - A₀) (fun _ : Fin m => curvatureMatrixValue (affineMatrix A₀ A₁ t)) := by
    funext i
    cases i using Fin.cases with
    | zero =>
      change (∑ j : Fin 1, t ^ j.val • (A₁ - A₀)) = A₁ - A₀
      simp
    | succ i => exact (hc t).symm
  have ht := hq t
  rw [hslots] at ht
  rw [← ht]
  simp only [f, P, smul_apply, LinearMap.compMultilinearMap_apply,
    pfaffianMultilinear_apply, F, LinearEquiv.coe_toLinearMap, formDegreeEquiv_apply]
  rfl

private theorem multilinear_hasDerivAt {ι : Type v} [Fintype ι] [DecidableEq ι] {V : ι → Type u}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module ℝ (V i)]
    {W : Type u} [AddCommMonoid W] [Module ℝ W] (F : MultilinearMap ℝ V W)
    (L : W →ₗ[ℝ] ℝ) (d : ι → ℕ) (c : (i : ι) → Fin (d i) → V i)
    (a : (i : ι) → ℝ → Fin (d i) → ℝ) (a' : (i : ι) → Fin (d i) → ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => a i s j) (a' i j) t) :
    HasDerivAt (fun s => L (F (fun i => ∑ j, a i s j • c i j)))
      (∑ i, L (F (Function.update (fun l => ∑ j, a l t j • c l j) i (∑ j, a' i j • c i j)))) t := by
  classical
  let A (i : ι) := Fintype.linearCombination ℝ (c i)
  let G := (L.compMultilinearMap F).compLinearMap A
  have hG (x : (i : ι) → Fin (d i) → ℝ) :
      G x = ∑ j : (i : ι) → Fin (d i),
        (∏ i, x i (j i)) * L (F (fun i => c i (j i))) := by
    simp only [G, A, MultilinearMap.compLinearMap_apply, LinearMap.compMultilinearMap_apply,
      Fintype.linearCombination_apply]
    rw [F.map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [F.map_smul_univ, map_smul, smul_eq_mul]
  let Gc : ContinuousMultilinearMap ℝ (fun i => Fin (d i) → ℝ) ℝ :=
    { toMultilinearMap := G
      cont := by
        change Continuous (fun x => G x)
        simp_rw [hG]
        exact continuous_finsetSum _ fun j _ =>
          (continuous_finsetProd _ fun i _ =>
            (continuous_apply (j i)).comp (continuous_apply i)).mul continuous_const }
  have hα (i : ι) : HasDerivAt (a i) (a' i) t := hasDerivAt_pi.2 (h i)
  have hD := HasFDerivAt.multilinear_comp Gc (fun i => (hα i).hasFDerivAt)
  have hF := hD.hasDerivAt
  convert hF using 1
  · rfl
  · simp only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      ContinuousMultilinearMap.toContinuousLinearMap_apply]
    apply Finset.sum_congr rfl
    intro i _
    change L (F (Function.update _ i _)) = G (Function.update (fun l => a l t) i (a' i))
    simp only [G, MultilinearMap.compLinearMap_apply, LinearMap.compMultilinearMap_apply]
    congr 2
    funext j
    by_cases hij : j = i
    · subst j
      simp [A, Fintype.linearCombination_apply]
    · simp [A, Fintype.linearCombination_apply, Function.update_of_ne hij]

private theorem valueAt_cast {k l : ℕ} (h : k = l) (p : M) (ω : smoothFormValue S k) :
    valueAt p (cast (congrArg (smoothFormValue S) h) ω) = valueAt p ω := by
  subst l
  rfl

private theorem valueAt_derivative_cast {k l : ℕ} (h : k = l) (p : M) (ω : smoothFormValue S k) :
    valueAt p (exteriorDerivativeValue S l (cast (congrArg (smoothFormValue S) h) ω)) =
      valueAt p (exteriorDerivativeValue S k ω) := by
  subst l
  rfl

private theorem polarized_cast {m : ℕ} {k l : Fin m → ℕ} (h : k = l) (p : M)
    (F : (i : Fin m) → SquareForms S (2*m) (k i)) :
    valueAt p (polarizedPfaffianValue l (fun i =>
      cast (congrArg (SquareForms S (2*m)) (congrFun h i)) (F i))) =
      valueAt p (polarizedPfaffianValue k F) := by
  subst l
  rfl

private def pfaffianVaryingSlot {m : ℕ}
    (D Ω : SquareForms S (2*(m+1)) 2) : smoothFormValue S (2*(m+1)) :=
  cast (congrArg (smoothFormValue S) (by simp [Nat.mul_comm] :
    (∑ _ : Fin (m+1), 2) = 2*(m+1)))
    (polarizedPfaffianValue (fun _ : Fin (m+1) => 2) (Fin.cases D fun _ => Ω))

private theorem raised_first_cast {m : ℕ} (A B : SquareForms S (2*(m+1)) 1)
    (Ω : SquareForms S (2*(m+1)) 2)
    (h : raisedDegree (transgressionDegrees m) 0 = fun _ => 2)
    (i : Fin (m+1)) :
    cast (congrArg (SquareForms S (2*(m+1))) (congrFun h i))
      (raisedSlot (transgressionDegrees m) A
        (Fin.cases B (fun _ => Ω)) 0 i) =
      Fin.cases (covariantDValue A B) (fun _ => Ω) i := by
  cases i using Fin.cases with
  | zero =>
    simp only [raisedSlot, dite_true, Fin.cases_zero]
    rfl
  | succ i =>
    simp only [raisedSlot, Fin.succ_ne_zero, dite_false, Fin.cases_succ]
    rfl

private theorem matrix_cast_zero {r k l : ℕ} (h : k = l) :
    cast (congrArg (SquareForms S r) h) (0 : SquareForms S r k) = 0 := by
  subst l
  rfl

private theorem valueAt_zero {k : ℕ} (p : M) :
    valueAt (S := S) (k := k) p 0 = 0 := rfl

private theorem local_d_transgression {m : ℕ}
    (bianchi : bianchiType.{u}) (leibniz : covariantLeibnizType.{u})
    (A B : SquareForms S (2*(m+1)) 1)
    (hA : isSkewValue A) (hB : isSkewValue B)
    (hΩ : isSkewValue (curvatureMatrixValue A)) :
    cast (congrArg (smoothFormValue S) (by omega : (2*(m+1)-1)+1 = 2*(m+1)))
      (exteriorDerivativeValue S (2*(m+1)-1) (transgressionIntegrand B (curvatureMatrixValue A))) =
      pfaffianVaryingSlot (covariantDValue A B) (curvatureMatrixValue A) := by
  let Ω := curvatureMatrixValue A
  let k := transgressionDegrees m
  let F : (i : Fin (m+1)) → SquareForms S (2*(m+1)) (k i) :=
    Fin.cases B fun _ => Ω
  have hF (i : Fin (m+1)) : isSkewValue (F i) := by
    cases i using Fin.cases
    · exact hB
    · exact hΩ
  have hb : covariantDValue A Ω = 0 := bianchi A
  have hzero (j : Fin (m+1)) (hj : j ≠ 0) :
      raisedSlot k A F j j = 0 := by
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ i =>
      simp only [raisedSlot, dite_true]
      change cast _ (covariantDValue A Ω) = 0
      rw [hb]
      exact matrix_cast_zero (by simp [raisedDegree, k, transgressionDegrees])
  have hk : raisedDegree k 0 = fun _ => 2 := by
    funext i
    cases i using Fin.cases <;> simp [raisedDegree, k, transgressionDegrees]
  have hdeg : (∑ i, k i) = 2*(m+1)-1 := by
    rw [Fin.sum_univ_succ]
    simp [k, transgressionDegrees, Nat.mul_comm]
    omega
  apply Subtype.ext
  funext p
  apply Subtype.ext
  change valueAt p (cast (congrArg (smoothFormValue S) (by omega : (2*(m+1)-1)+1 = 2*(m+1)))
    (exteriorDerivativeValue S _ (cast (congrArg (smoothFormValue S) hdeg)
      (polarizedPfaffianValue k F)))) = valueAt p (pfaffianVaryingSlot (covariantDValue A B) Ω)
  rw [valueAt_cast (by omega : (2*(m+1)-1)+1 = 2*(m+1)) p,
    valueAt_derivative_cast hdeg p, leibniz k A F hA hF p]
  rw [Finset.sum_eq_single (0 : Fin (m+1))]
  · rw [show (Finset.univ.filter (· < (0 : Fin (m+1)))) = ∅ by ext i; simp]
    simp only [Finset.sum_empty, pow_zero, one_smul]
    unfold pfaffianVaryingSlot
    rw [valueAt_cast (by simp [Nat.mul_comm] : (∑ _ : Fin (m+1), 2) = 2*(m+1)) p,
      ← polarized_cast hk p]
    congr 2
    funext i
    exact raised_first_cast A B Ω hk i
  · intro j _ hj
    have hz : polarizedPfaffianValue (raisedDegree k j) (raisedSlot k A F j) = 0 := by
      rw [← pfaffianMultilinear_apply]
      exact (pfaffianMultilinear (raisedDegree k j)).map_coord_zero j (hzero j hj)
    rw [hz, valueAt_zero, smul_zero]
  · simp

private def valueAtLinear {k : ℕ} (p : M) :
    smoothFormValue S k →ₗ[ℝ] ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p)) where
  toFun := valueAt p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem wedgeProductValue_evaluation (p : M) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (ω : (i : Fin m) → smoothFormValue S (k i)),
    valueAt p (wedgeProductValue k ω) = (List.ofFn (fun i => valueAt p (ω i))).prod
  | 0, k, ω => by
    rw [wedgeProductValue, valueAt_cast (by simp : 0 = ∑ i, k i) p]
    change ((exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace S p))).symm
      (1 : ℝ) : ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p))) = _
    simp [exteriorPower.zeroEquiv_symm_apply]
  | m+1, k, ω => by
    rw [wedgeProductValue, valueAt_cast (Fin.sum_univ_succ k).symm p, List.ofFn_succ, List.prod_cons]
    change valueAt p (ω 0) *
      valueAt p (wedgeProductValue (fun i : Fin m => k i.succ) (fun i => ω i.succ)) = _
    rw [wedgeProductValue_evaluation]

private theorem valueAt_two_commute (p : M) (α β : smoothFormValue S 2) :
    Commute (valueAt p α) (valueAt p β) := by
  change valueAt p α * valueAt p β = valueAt p β * valueAt p α
  exact (show (wedge (V := TangentSpace S p) (α.val p) (β.val p) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p))) =
      (wedge (V := TangentSpace S p) (β.val p) (α.val p) :
        ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace S p))) by
    simpa only [show (-1 : ℝ) ^ (2*2) = 1 by norm_num, one_smul] using
      SmoothManifolds.ExteriorAlgebraResults.wedge_comm (TangentSpace S p)
      2 2 (α.val p) (β.val p))

private def pairEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2*m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))

private theorem pairEquiv_row {m : ℕ} (i : Fin m) : pairEquiv m (i, 0) = rowOfPair i := by
  apply Fin.ext
  change 0 + 2*i.val = 2*i.val
  omega

private theorem pairEquiv_column {m : ℕ} (i : Fin m) : pairEquiv m (i, 1) = columnOfPair i := by
  apply Fin.ext
  change 1 + 2*i.val = 2*i.val+1
  omega

private def permutePairs {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2*m)) :=
  (pairEquiv m).permCongr (Equiv.prodCongrLeft (fun _ : Fin 2 => σ))

private theorem permutePairs_row {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permutePairs σ (rowOfPair i) = rowOfPair (σ i) := by
  rw [← pairEquiv_row, ← pairEquiv_row]
  simp [permutePairs]

private theorem permutePairs_column {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permutePairs σ (columnOfPair i) = columnOfPair (σ i) := by
  rw [← pairEquiv_column, ← pairEquiv_column]
  simp [permutePairs]

private theorem sign_permutePairs {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (permutePairs σ) = 1 := by
  rw [permutePairs, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two]
  exact Int.units_mul_self _

private theorem polarized_even_permute {m : ℕ} (σ : Equiv.Perm (Fin m))
    (F : Fin m → SquareForms S (2*m) 2) :
    polarizedPfaffianValue (fun _ : Fin m => 2) (F ∘ σ) =
      polarizedPfaffianValue (fun _ : Fin m => 2) F := by
  apply Subtype.ext
  funext p
  apply Subtype.ext
  change valueAt p _ = valueAt p _
  change valueAtLinear (k := ∑ _ : Fin m, 2) p
    (polarizedPfaffianValue (fun _ : Fin m => 2) (F ∘ σ)) =
      valueAtLinear (k := ∑ _ : Fin m, 2) p (polarizedPfaffianValue (fun _ : Fin m => 2) F)
  unfold polarizedPfaffianValue
  rw [map_smul, map_smul]
  congr 1
  simp only [map_sum, map_smul]
  apply Fintype.sum_equiv (Equiv.mulRight (permutePairs σ)⁻¹)
  intro τ
  have hs : Equiv.Perm.sign ((Equiv.mulRight (permutePairs σ)⁻¹) τ) = Equiv.Perm.sign τ := by
    change Equiv.Perm.sign (τ * (permutePairs σ)⁻¹) = _
    rw [map_mul, map_inv, sign_permutePairs, inv_one, mul_one]
  rw [hs]
  congr 1
  change valueAt p _ = valueAt p _
  simp only [wedgeProductValue_evaluation]
  let g (i : Fin m) := valueAt p (F i
    ((τ * (permutePairs σ)⁻¹) (rowOfPair i))
    ((τ * (permutePairs σ)⁻¹) (columnOfPair i)))
  have hg : (fun i => valueAt p (F (σ i) (τ (rowOfPair i)) (τ (columnOfPair i)))) = g ∘ σ := by
    funext i
    simp only [g, Function.comp_apply, Equiv.Perm.mul_apply]
    rw [← permutePairs_row σ i, ← permutePairs_column σ i]
    simp
  change (List.ofFn (fun i => valueAt p
    (F (σ i) (τ (rowOfPair i)) (τ (columnOfPair i))))).prod = (List.ofFn g).prod
  rw [hg]
  apply ((σ.ofFn_comp_perm g).symm.prod_eq' ?_).symm
  apply List.pairwise_of_forall_mem_list
  intro x hx y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
  exact valueAt_two_commute p _ _

private theorem local_euler_derivative {m : ℕ}
    (A₀ A₁ : SquareForms S (2*(m+1)) 1) (t : ℝ)
    (L : smoothFormValue S (2*(m+1)) →ₗ[ℝ] ℝ) :
    HasDerivAt (fun s => L (eulerFormValue (curvatureMatrixValue (affineMatrix A₀ A₁ s))))
      (L (((m+1 : ℕ) * ((2*Real.pi)^(m+1))⁻¹ : ℝ) •
        pfaffianVaryingSlot (covariantDValue (affineMatrix A₀ A₁ t) (A₁ - A₀))
          (curvatureMatrixValue (affineMatrix A₀ A₁ t)))) t := by
  classical
  let B := A₁ - A₀
  let Ω (s : ℝ) := curvatureMatrixValue (affineMatrix A₀ A₁ s)
  let D := covariantDValue (affineMatrix A₀ A₁ t) B
  let c : Fin 3 → SquareForms S (2*(m+1)) 2 := Fin.cases (curvatureMatrixValue A₀)
    (Fin.cases (covariantDValue A₀ B) (fun _ => matrixWedgeValue B B))
  have hc (s : ℝ) : Ω s = ∑ j, s ^ j.val • c j := by
    simpa [c, Ω, B, affineMatrix, Fin.sum_univ_succ, add_assoc] using curvature_affine A₀ B s
  have hD : D = ∑ j : Fin 3, ((j.val : ℝ) * t ^ (j.val-1)) • c j := by
    change covariantDValue (A₀ + t • B) B = _
    rw [covariantD_affine]
    norm_num [c, Fin.sum_univ_succ]
  let k : Fin (m+1) → ℕ := fun _ => 2
  let T : smoothFormValue S (∑ i, k i) ≃ₗ[ℝ] smoothFormValue S (2*(m+1)) :=
    formDegreeEquiv (by simp [k, Nat.mul_comm])
  let w : ℝ := ((2*Real.pi)^(m+1))⁻¹
  let P := w • T.toLinearMap.compMultilinearMap (pfaffianMultilinear (S := S) k)
  have hP (x : Fin (m+1) → SquareForms S (2*(m+1)) 2) :
      P x = w • cast (congrArg (smoothFormValue S) (by simp [k, Nat.mul_comm] :
        (∑ i, k i) = 2*(m+1))) (polarizedPfaffianValue k x) := by
    simp only [P, smul_apply, LinearMap.compMultilinearMap_apply,
      pfaffianMultilinear_apply, LinearEquiv.coe_toLinearMap, T, formDegreeEquiv_apply]
  have hEuler (s : ℝ) : P (fun _ => Ω s) = eulerFormValue (Ω s) := by
    rw [hP]
    rfl
  have hderiv := multilinear_hasDerivAt P L (fun _ => 3) (fun _ => c)
    (fun _ s j => s ^ j.val) (fun _ j => (j.val : ℝ) * t ^ (j.val-1)) t
    (fun _ j => by simpa only [id_eq, mul_one] using (hasDerivAt_id t).fun_pow j.val)
  have hsum : ∀ s : ℝ, (fun _ : Fin (m+1) => ∑ j, s ^ j.val • c j) = fun _ => Ω s :=
    fun s => funext fun _ => (hc s).symm
  simp_rw [hsum, ← hD] at hderiv
  have hslot (i : Fin (m+1)) :
      P (Function.update (fun _ => Ω t) i D) = w • pfaffianVaryingSlot D (Ω t) := by
    have he : (Function.update (fun _ => Ω t) i D) ∘ Equiv.swap 0 i =
        Fin.cases D (fun _ => Ω t) := by
      funext j
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        have hn : Equiv.swap 0 i j.succ ≠ i := by
          intro h
          have heq : Equiv.swap 0 i j.succ = Equiv.swap 0 i 0 := h.trans (Equiv.swap_apply_left 0 i).symm
          exact j.succ_ne_zero ((Equiv.swap 0 i).injective heq)
        simp [Function.update_of_ne hn]
    rw [hP, ← polarized_even_permute (Equiv.swap 0 i), he]
    rfl
  simp only [hEuler, hslot] at hderiv
  convert hderiv using 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

private theorem scalar_polynomialIntegral {V : Type u} [AddCommMonoid V] [Module ℝ V]
    {d : ℕ} {f : ℝ → V} {I : V} (h : IsPolynomialIntegral d f I) (L : V →ₗ[ℝ] ℝ) :
    Continuous (fun t => L (f t)) ∧ L I = ∫ t in (0 : ℝ)..1, L (f t) := by
  obtain ⟨c, hf, hI⟩ := h
  have he : (fun t => L (f t)) = fun t => ∑ j : Fin d, t ^ j.val * L (c j) := by
    funext t
    simp only [hf t, map_sum, map_smul, smul_eq_mul]
  have hc (j : Fin d) : Continuous (fun t : ℝ => t ^ j.val * L (c j)) :=
    (continuous_id.pow j.val).mul continuous_const
  rw [he]
  refine ⟨continuous_finsetSum _ (fun j _ => hc j), ?_⟩
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc j).intervalIntegrable _ _), hI, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_mul_const, integral_pow, map_smul, smul_eq_mul]
  simp [div_eq_mul_inv]

private theorem polynomialIntegral_map {V W : Type u} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] {d : ℕ} {f : ℝ → V} {I : V}
    (h : IsPolynomialIntegral d f I) (L : V →ₗ[ℝ] W) :
    IsPolynomialIntegral d (fun t => L (f t)) (L I) := by
  obtain ⟨c, hf, hI⟩ := h
  refine ⟨fun j => L (c j), ?_, ?_⟩
  · intro t
    change L (f t) = _
    rw [hf t, map_sum]
    simp only [map_smul]
  · rw [hI, map_sum]
    simp only [map_smul]

private theorem polynomialIntegral_unique {V : Type u} [AddCommMonoid V] [Module ℝ V]
    {d e : ℕ} {f : ℝ → V} {I J : V}
    (hI : IsPolynomialIntegral d f I) (hJ : IsPolynomialIntegral e f J) :
    I = J := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℝ
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro L
  rw [map_sub, (scalar_polynomialIntegral hI L).2, (scalar_polynomialIntegral hJ L).2, sub_self]

private theorem polynomialIntegral_of_derivative {V : Type u} [AddCommMonoid V] [Module ℝ V]
    {d : ℕ} {f : ℝ → V} {I : V} (h : IsPolynomialIntegral d f I) (F : ℝ → V)
    (hderiv : ∀ (L : V →ₗ[ℝ] ℝ) (t : ℝ), HasDerivAt (fun s => L (F s)) (L (f t)) t) :
    I + F 0 = F 1 := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℝ
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro L
  obtain ⟨hc, hL⟩ := scalar_polynomialIntegral h L
  rw [map_sub, map_add, hL, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv L t) (hc.intervalIntegrable _ _), sub_add_cancel, sub_self]

private theorem skew_sub {r : ℕ} (A B : SquareForms S r 1)
    (hA : isSkewValue A) (hB : isSkewValue B) : isSkewValue (A - B) := by
  intro i j
  change A i j - B i j = -(A j i - B j i)
  rw [hA i j, hB i j]
  abel

private theorem skew_affine {r : ℕ} (A₀ A₁ : SquareForms S r 1) (t : ℝ)
    (h₀ : isSkewValue A₀) (h₁ : isSkewValue A₁) : isSkewValue (affineMatrix A₀ A₁ t) := by
  intro i j
  change A₀ i j + t • (A₁ i j - A₀ i j) = -(A₀ j i + t • (A₁ j i - A₀ j i))
  rw [h₀ i j, h₁ i j]
  module

private theorem affineMatrix_zero {r : ℕ} (A₀ A₁ : SquareForms S r 1) :
    affineMatrix A₀ A₁ 0 = A₀ := by
  apply Matrix.ext
  intro i j
  change A₀ i j + (0 : ℝ) • (A₁ i j - A₀ i j) = A₀ i j
  exact (congrArg (A₀ i j + ·) (zero_smul ℝ (A₁ i j - A₀ i j))).trans (add_zero _)

private theorem affineMatrix_one {r : ℕ} (A₀ A₁ : SquareForms S r 1) :
    affineMatrix A₀ A₁ 1 = A₁ := by
  apply Matrix.ext
  intro i j
  change A₀ i j + (1 : ℝ) • (A₁ i j - A₀ i j) = A₁ i j
  refine (congrArg (A₀ i j + ·) (one_smul ℝ (A₁ i j - A₀ i j))).trans ?_
  abel

private theorem local_transgression_exact {m : ℕ}
    (bianchi : bianchiType.{u}) (leibniz : covariantLeibnizType.{u})
    (A₀ A₁ : SquareForms S (2*(m+1)) 1) (h₀ : isSkewValue A₀) (h₁ : isSkewValue A₁) :
    ∃ I, IsPolynomialIntegral (2*(m+1)-1)
      (fun t => ((m+1 : ℕ) * ((2*Real.pi)^(m+1))⁻¹ : ℝ) •
        transgressionIntegrand (A₁ - A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t))) I ∧
      cast (congrArg (smoothFormValue S) (by omega : (2*(m+1)-1)+1 = 2*(m+1)))
        (exteriorDerivativeValue S _ I) =
        eulerFormValue (curvatureMatrixValue A₁) - eulerFormValue (curvatureMatrixValue A₀) := by
  obtain ⟨I, hI⟩ := local_transgression_integrable A₀ A₁
  refine ⟨I, hI, ?_⟩
  let h : (2*(m+1)-1)+1 = 2*(m+1) := by omega
  let D := (formDegreeEquiv (S := S) h).toLinearMap.comp (exteriorDerivativeValue S (2*(m+1)-1))
  have hDI := polynomialIntegral_map hI D
  have hd (L : smoothFormValue S (2*(m+1)) →ₗ[ℝ] ℝ) (t : ℝ) :
      HasDerivAt (fun s => L (eulerFormValue (curvatureMatrixValue (affineMatrix A₀ A₁ s))))
        (L (D (((m+1 : ℕ) * ((2*Real.pi)^(m+1))⁻¹ : ℝ) •
          transgressionIntegrand (A₁-A₀) (curvatureMatrixValue (affineMatrix A₀ A₁ t))))) t := by
    let A := affineMatrix A₀ A₁ t
    have hA : isSkewValue A := skew_affine A₀ A₁ t h₀ h₁
    have hΩ := _root_.Geo0702.Euler.Pfaffian.curvatureMatrix_skew A hA
    have he : D (transgressionIntegrand (A₁-A₀) (curvatureMatrixValue A)) =
        pfaffianVaryingSlot (covariantDValue A (A₁-A₀)) (curvatureMatrixValue A) :=
      (formDegreeEquiv_apply h _).trans
        (local_d_transgression bianchi leibniz A (A₁-A₀) hA (skew_sub _ _ h₁ h₀) hΩ)
    change HasDerivAt _ (L (D (_ • transgressionIntegrand (A₁-A₀) (curvatureMatrixValue A)))) t
    rw [map_smul D, he]
    exact local_euler_derivative A₀ A₁ t L
  have hex := polynomialIntegral_of_derivative hDI
    (fun t => eulerFormValue (curvatureMatrixValue (affineMatrix A₀ A₁ t))) hd
  let e₀ := eulerFormValue (curvatureMatrixValue A₀)
  let e₁ := eulerFormValue (curvatureMatrixValue A₁)
  rw [affineMatrix_zero, affineMatrix_one] at hex
  have heI : D I = cast (congrArg (smoothFormValue S) h)
      (exteriorDerivativeValue S (2*(m+1)-1) I) := by
    change formDegreeEquiv (S := S) h (exteriorDerivativeValue S (2*(m+1)-1) I) = _
    exact formDegreeEquiv_apply (S := S) h (exteriorDerivativeValue S (2*(m+1)-1) I)
  rw [← heI]
  apply Subtype.ext
  funext p
  apply Subtype.ext
  have hp := congrArg (fun ω : smoothFormValue S (2*(m+1)) => valueAt p ω) hex
  change valueAt p (D I) + valueAt p e₀ = valueAt p e₁ at hp
  change valueAt p (D I) = valueAt p e₁ - valueAt p e₀
  exact eq_sub_of_add_eq hp

private theorem deRhamClass_eq_of_exact {k : ℕ}
    (ω₀ ω₁ : smoothFormValue S (k+1)) (η : smoothFormValue S k)
    (z₀ : exteriorDerivativeValue S (k+1) ω₀ = 0)
    (z₁ : exteriorDerivativeValue S (k+1) ω₁ = 0)
    (h : exteriorDerivativeValue S k η = ω₁ - ω₀) :
    deRhamClassValue S (k+1) ⟨ω₀, z₀⟩ = deRhamClassValue S (k+1) ⟨ω₁, z₁⟩ := by
  let K := (canonicalCalculusValue S).val
  let e₀ : K.closed (k+1) := ⟨ω₀, z₀⟩
  let e₁ : K.closed (k+1) := ⟨ω₁, z₁⟩
  change K.classOf (k+1) e₀ = K.classOf (k+1) e₁
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (_root_.Geo06.DeRhamComplex.class_zero_iff_exact K (k+1) (e₁-e₀)).mpr
  exact ⟨η, h⟩

open SmoothManifolds.MapData
open _root_.Geo0702.BundleData (IsMetricCompatible)
open _root_.Geo0702.FrameData (BundleOrientation)
open EulerFrameComparison (inclus inclus_smooth ambientField ambientField_pullback glue_forms
  connectionMatrix_restrict transition_orthogonal curvature_local_conjugation
  transitionForms transition_smooth gaugeForms)
open EulerGlobalAssembly (PositiveDomain positiveDomain_cover ambientField_inclus)
open PfaffianLocalAlgebra (ExteriorAt evalMatrix evalMatrix_apply evalMatrix_wedge curvature_pullback)
open private eval_scalarFormValue mul_algebraMap_eq_smul from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerFrameComparison
open private pullback_cast from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra

section FrameChange

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

private theorem difference_local_conjugation {U : Set M} {hU : IsOpen U}
    (g : SmoothFiberMetric B) (o : BundleOrientation B) (C₀ C₁ : Connection B)
    (e e' : LocalFrame B U hU) (he : isPositiveOrthonormalValue g o e)
    (he' : isPositiveOrthonormalValue g o e') (p : U) (i j : Fin r) :
    valueAt p ((connectionMatrixValue C₁ e' - connectionMatrixValue C₀ e') i j) =
      ∑ x, ∑ y, (localTransition e e' p x i * localTransition e e' p y j) •
        valueAt p ((connectionMatrixValue C₁ e - connectionMatrixValue C₀ e) x y) := by
  let T := (frameDomainValue S U hU).manifold
  let Q := localTransition e e' p
  let R := algebraMap ℝ (ExteriorAt T p)
  let q := Q.map R
  let Qform := transitionForms e e' (transition_smooth e e')
  let A (C : Connection B) := evalMatrix p (connectionMatrixValue C e)
  let A' (C : Connection B) := evalMatrix p (connectionMatrixValue C e')
  let dq := evalMatrix p (matrixDValue Qform)
  have hq : evalMatrix p Qform = q := by
    apply Matrix.ext
    intro x y
    exact eval_scalarFormValue (fun z => localTransition e e' z x y) (transition_smooth e e' x y) p
  have gauge (C : Connection B) : A C * q + dq = q * A' C := by
    let A₀ := connectionMatrixValue C e
    let A₁ := connectionMatrixValue C e'
    calc
      A C * q + dq = evalMatrix p (matrixWedgeValue A₀ Qform + matrixDValue Qform) := by
        rw [map_add, evalMatrix_wedge p A₀ Qform, hq]
      _ = evalMatrix p (matrixWedgeValue Qform A₁) :=
        congrArg (evalMatrix (S := T) (r := r) (k := 1) p)
          (gaugeForms C e e' (transition_smooth e e'))
      _ = q * A' C := by rw [evalMatrix_wedge p Qform A₁, hq]
  have hdiff : (A C₁ - A C₀) * q = q * (A' C₁ - A' C₀) := by
    rw [sub_mul, mul_sub, ← gauge C₁, ← gauge C₀, add_sub_add_right_eq_sub]
  have hinv : Q.transpose.map R * q = 1 := by
    change Q.transpose.map R * Q.map R = 1
    rw [← Matrix.map_mul (f := R), (transition_orthogonal g o e e' he he' p).1]
    exact Matrix.map_one R (map_zero R) (map_one R)
  have hconj : A' C₁ - A' C₀ = Q.transpose.map R * ((A C₁ - A C₀) * q) := by
    rw [hdiff, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have h (b : LocalFrame B U hU) :
      evalMatrix p (connectionMatrixValue C₁ b - connectionMatrixValue C₀ b) =
      evalMatrix p (connectionMatrixValue C₁ b) - evalMatrix p (connectionMatrixValue C₀ b) := by
    apply Matrix.ext
    intro x y
    exact map_sub (PfaffianLocalAlgebra.evalForm (S := T) p 1)
      (connectionMatrixValue C₁ b x y) (connectionMatrixValue C₀ b x y)
  change evalMatrix p (connectionMatrixValue C₁ e' - connectionMatrixValue C₀ e') i j =
    ∑ x, ∑ y, (Q x i * Q y j) •
      evalMatrix p (connectionMatrixValue C₁ e - connectionMatrixValue C₀ e) x y
  rw [h e', h e]
  change (A' C₁ - A' C₀) i j = ∑ x, ∑ y, (Q x i * Q y j) • (A C₁ - A C₀) x y
  rw [hconj]
  simp only [q, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change algebraMap ℝ (ExteriorAt T p) (Q x i) *
    ((A C₁ - A C₀) x y * algebraMap ℝ (ExteriorAt T p) (Q y j)) = _
  rw [mul_algebraMap_eq_smul, ← Algebra.smul_def, smul_smul]

end FrameChange

private theorem transgressionIntegrand_pullback {l : ℕ} {b : ModelKind} {N : Type u}
    [TopologicalSpace N] {T : SmoothManifold l b N}
    (f : N → M) (hf : IsSmoothMap T S f) {m : ℕ}
    (D : SquareForms S (2*(m+1)) 1) (Ω : SquareForms S (2*(m+1)) 2) :
    pullbackValue f hf (2*(m+1)-1) (transgressionIntegrand D Ω) =
      transgressionIntegrand
        (Matrix.of fun i j => pullbackValue f hf 1 (D i j))
        (Matrix.of fun i j => pullbackValue f hf 2 (Ω i j)) := by
  have hdeg : (∑ i, transgressionDegrees m i) = 2*(m+1)-1 := by
    rw [Fin.sum_univ_succ]
    simp [transgressionDegrees, Nat.mul_comm]
    omega
  unfold transgressionIntegrand
  rw [pullback_cast f hf hdeg, PfaffianAlgebra.polarizedPullback f hf (transgressionDegrees m)]
  refine congrArg (fun F => cast (congrArg (smoothFormValue T) hdeg)
    (polarizedPfaffianValue (transgressionDegrees m) F)) ?_
  funext s
  refine Fin.cases ?_ (fun j => ?_) s <;> rfl

section MixedForm

variable {m : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*(m+1))) E)]
  {B : SmoothVectorBundle S (2*(m+1)) ι E}

private def mixedForm {U : Set M} {hU : IsOpen U}
    (C₀ C₁ C : Connection B) (e : LocalFrame B U hU) :
    smoothFormValue (frameDomainValue S U hU).manifold (2*(m+1)-1) :=
  ((m+1 : ℕ) * ((2*Real.pi)^(m+1))⁻¹ : ℝ) •
    transgressionIntegrand (connectionMatrixValue C₁ e - connectionMatrixValue C₀ e)
      (curvatureMatrixValue (connectionMatrixValue C e))

private theorem mixedForm_same_domain {U : Set M} {hU : IsOpen U}
    (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C₀ C₁ C : Connection B) (h₀ : IsMetricCompatible C₀ g.form)
    (h₁ : IsMetricCompatible C₁ g.form) (hC : IsMetricCompatible C g.form)
    (e e' : LocalFrame B U hU) (he : isPositiveOrthonormalValue g o e)
    (he' : isPositiveOrthonormalValue g o e') :
    mixedForm C₀ C₁ C e' = mixedForm C₀ C₁ C e := by
  let D (b : LocalFrame B U hU) := connectionMatrixValue C₁ b - connectionMatrixValue C₀ b
  let Ω (b : LocalFrame B U hU) := curvatureMatrixValue (connectionMatrixValue C b)
  let F (b : LocalFrame B U hU) (s : Fin (m+1)) :
      SquareForms (frameDomainValue S U hU).manifold (2*(m+1)) (transgressionDegrees m s) :=
    Fin.cases (D b) (fun _ => Ω b) s
  have hp : polarizedPfaffianValue (transgressionDegrees m) (F e') =
      polarizedPfaffianValue (transgressionDegrees m) (F e) := by
    apply PfaffianAlgebra.invariance
    · intro s
      refine Fin.cases ?_ (fun j => ?_) s
      · exact skew_sub _ _ (Pfaffian.connectionMatrix_skew g o C₁ h₁ e he)
          (Pfaffian.connectionMatrix_skew g o C₀ h₀ e he)
      · exact Pfaffian.curvatureMatrix_skew _ (Pfaffian.connectionMatrix_skew g o C hC e he)
    · intro p
      obtain ⟨hQ, hdet⟩ := transition_orthogonal g o e e' he he' p
      refine ⟨localTransition e e' p, hQ, hdet, ?_⟩
      intro s
      refine Fin.cases ?_ (fun j => ?_) s
      · exact difference_local_conjugation g o C₀ C₁ e e' he he' p
      · exact curvature_local_conjugation g o C e e' he he' p
  unfold mixedForm transgressionIntegrand
  exact congrArg (fun x => ((m+1 : ℕ) * ((2*Real.pi)^(m+1))⁻¹ : ℝ) • cast _ x) hp

set_option maxHeartbeats 4000000 in
private theorem mixedForm_restrict {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ⊆ V) (C₀ C₁ C : Connection B) (e : LocalFrame B V hV) :
    pullbackValue (inclus h) (inclus_smooth hU hV h) (2*(m+1)-1) (mixedForm C₀ C₁ C e) =
      mixedForm C₀ C₁ C (restrictFrame (hU := hU) e h) := by
  let f := inclus h
  let hf := inclus_smooth (S := S) hU hV h
  have hD : (Matrix.of fun i j => pullbackValue f hf 1
      ((connectionMatrixValue C₁ e - connectionMatrixValue C₀ e) i j)) =
      connectionMatrixValue C₁ (restrictFrame (hU := hU) e h) -
        connectionMatrixValue C₀ (restrictFrame (hU := hU) e h) := by
    rw [← connectionMatrix_restrict hU hV h C₁ e, ← connectionMatrix_restrict hU hV h C₀ e]
    apply Matrix.ext
    intro i j
    exact map_sub (pullbackValue f hf 1) _ _
  unfold mixedForm
  rw [map_smul, transgressionIntegrand_pullback, curvature_pullback, hD,
    connectionMatrix_restrict]

set_option maxHeartbeats 5000000 in
private theorem global_mixed_integral
    (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C₀ C₁ : Connection B) (h₀ : IsMetricCompatible C₀ g.form)
    (h₁ : IsMetricCompatible C₁ g.form) :
    ∃ Ψ : smoothFormValue S (2*(m+1)-1),
      ∀ (U : Set M) (hU : IsOpen U) (e : LocalFrame B U hU),
        isPositiveOrthonormalValue g o e →
        IsPolynomialIntegral (2*(m+1)-1)
          (fun t => mixedForm C₀ C₁ (affineConnectionValue C₀ C₁ t) e)
          (pullbackValue Subtype.val (frameDomainValue S U hU).smooth_inclusion _ Ψ) := by
  let I := PositiveDomain g o
  let U : I → TopologicalSpace.Opens M := Sigma.fst
  let O (i : I) := frameDomainValue S (U i) (U i).isOpen
  let F (i : I) (t : ℝ) := mixedForm C₀ C₁ (affineConnectionValue C₀ C₁ t) i.2.val
  have hc : ∀ p, ∃ i, p ∈ U i := positiveDomain_cover g o
  have hex (i : I) : ∃ ω, IsPolynomialIntegral (2*(m+1)-1) (F i) ω := by
    have hF : F i = fun t => ((m+1 : ℕ) * ((2*Real.pi)^(m+1))⁻¹ : ℝ) •
        transgressionIntegrand (connectionMatrixValue C₁ i.2.val - connectionMatrixValue C₀ i.2.val)
          (curvatureMatrixValue (affineMatrix
            (connectionMatrixValue C₀ i.2.val) (connectionMatrixValue C₁ i.2.val) t)) := by
      funext t
      simp only [F, mixedForm, affine_connectionMatrix]
    rw [hF]
    exact local_transgression_integrable _ _
  choose φ hφ using hex
  have compat (i j : I) (p : M) (hi : p ∈ U i) (hj : p ∈ U j) :
      ambientField (O i) (φ i) ⟨p, hi⟩ = ambientField (O j) (φ j) ⟨p, hj⟩ := by
    let W := U i ⊓ U j
    let p' : W := ⟨p, hi, hj⟩
    let li : (W : Set M) ⊆ U i := fun _ h => h.1
    let lj : (W : Set M) ⊆ U j := fun _ h => h.2
    let R := frameDomainValue S (W : Set M) W.isOpen
    have hi' := congrFun (ambientField_inclus (S := S) W.isOpen (U i).isOpen li (φ i)) p'
    have hj' := congrFun (ambientField_inclus (S := S) W.isOpen (U j).isOpen lj (φ j)) p'
    refine hi'.symm.trans (Eq.trans ?_ hj')
    apply congrArg (fun β => ambientField R β p')
    let Pi := pullbackValue (S := R.manifold) (T := (O i).manifold)
      (inclus li) (inclus_smooth (S := S) W.isOpen (U i).isOpen li) (2*(m+1)-1)
    let Pj := pullbackValue (S := R.manifold) (T := (O j).manifold)
      (inclus lj) (inclus_smooth (S := S) W.isOpen (U j).isOpen lj) (2*(m+1)-1)
    have hsame : (fun t => Pi (F i t)) = fun t => Pj (F j t) := by
      funext t
      let C := affineConnectionValue C₀ C₁ t
      have hi'' := mixedForm_restrict W.isOpen (U i).isOpen li C₀ C₁ C i.2.val
      have hj'' := mixedForm_restrict W.isOpen (U j).isOpen lj C₀ C₁ C j.2.val
      exact hi''.trans ((mixedForm_same_domain g o C₀ C₁ C h₀ h₁ (affine_metric g C₀ C₁ h₀ h₁ t)
        (restrictFrame (hU := W.isOpen) j.2.val lj) (restrictFrame (hU := W.isOpen) i.2.val li)
        (fun q => j.2.property (inclus lj q)) (fun q => i.2.property (inclus li q))).trans hj''.symm)
    have hPi := polynomialIntegral_map (hφ i) Pi
    have hPi' : IsPolynomialIntegral (2*(m+1)-1) (fun t => Pj (F j t)) (Pi (φ i)) :=
      hsame ▸ hPi
    exact polynomialIntegral_unique hPi' (polynomialIntegral_map (hφ j) Pj)
  obtain ⟨Ψ, hΨ, _⟩ := glue_forms U O hc φ compat
  refine ⟨Ψ, ?_⟩
  intro V hV e he
  let i : I := ⟨⟨V, hV⟩, ⟨e, he⟩⟩
  exact (hΨ i).symm ▸ hφ i

set_option maxHeartbeats 3000000 in
private theorem eq_of_frame_restrictions (g : SmoothFiberMetric B) (o : BundleOrientation B)
    {k : ℕ} (α β : smoothFormValue S k)
    (h : ∀ i : PositiveDomain g o,
      pullbackValue Subtype.val (frameDomainValue S i.1 i.1.isOpen).smooth_inclusion k α =
      pullbackValue Subtype.val (frameDomainValue S i.1 i.1.isOpen).smooth_inclusion k β) :
    α = β := by
  apply Subtype.ext
  funext p
  obtain ⟨i, hi⟩ := positiveDomain_cover g o p
  let O := frameDomainValue S i.1 i.1.isOpen
  have hp := congrArg (ambientField (U := i.1) O (k := k)) (h i)
  rw [ambientField_pullback, ambientField_pullback] at hp
  exact congrFun hp ⟨p, hi⟩

end MixedForm

private theorem deRhamClass_eq_of_exact_cast {k l : ℕ} (hkl : k+1 = l)
    (ω₀ ω₁ : smoothFormValue S l) (η : smoothFormValue S k)
    (z₀ : exteriorDerivativeValue S l ω₀ = 0)
    (z₁ : exteriorDerivativeValue S l ω₁ = 0)
    (h : cast (congrArg (smoothFormValue S) hkl) (exteriorDerivativeValue S k η) = ω₁ - ω₀) :
    deRhamClassValue S l ⟨ω₀, z₀⟩ = deRhamClassValue S l ⟨ω₁, z₁⟩ := by
  cases hkl
  exact deRhamClass_eq_of_exact ω₀ ω₁ η z₀ z₁ h

theorem curvatureVariation : curvatureVariationType.{u} := curvatureVariation_conditional

theorem affineConnection : affineConnectionType.{u,v} := affineConnection_conditional

set_option maxHeartbeats 6000000 in
theorem transgression : transgressionType.{u,v} := by
  intro n a M _ S m
  cases m with
  | zero => intro ι E _ _ _ B hm; exact (Nat.not_lt_zero _ hm).elim
  | succ m =>
    intro ι E _ _ _ B hm g o C₀ C₁ h₀ h₁
    obtain ⟨e₀, ⟨he₀, z₀⟩, _⟩ := PfaffianAlgebra.globalEuler (S := S) (m := m+1) hm g o C₀ h₀
    obtain ⟨e₁, ⟨he₁, z₁⟩, _⟩ := PfaffianAlgebra.globalEuler (S := S) (m := m+1) hm g o C₁ h₁
    obtain ⟨Ψ, hΨ⟩ := global_mixed_integral g o C₀ C₁ h₀ h₁
    have hlocal (U : Set M) (hU : IsOpen U) (b : LocalFrame B U hU)
        (hb : isPositiveOrthonormalValue g o b) :
        IsPolynomialIntegral (2*(m+1)-1)
          (fun t => ((m+1 : ℕ) * ((2*Real.pi)^(m+1))⁻¹ : ℝ) •
            transgressionIntegrand (connectionMatrixValue C₁ b - connectionMatrixValue C₀ b)
              (curvatureMatrixValue (affineMatrix
                (connectionMatrixValue C₀ b) (connectionMatrixValue C₁ b) t)))
          (pullbackValue Subtype.val (frameDomainValue S U hU).smooth_inclusion _ Ψ) := by
      simpa only [mixedForm, affine_connectionMatrix] using hΨ U hU b hb
    let k := 2*(m+1)-1
    let hkl : k+1 = 2*(m+1) := by dsimp [k]; omega
    have hd : cast (congrArg (smoothFormValue S) hkl) (exteriorDerivativeValue S k Ψ) =
        e₁ - e₀ := by
      apply eq_of_frame_restrictions g o
      intro i
      let O := frameDomainValue S i.1 i.1.isOpen
      let b := i.2.val
      let hb := i.2.property
      obtain ⟨J, hJ, hdJ⟩ := local_transgression_exact PfaffianAlgebra.bianchi
        PfaffianAlgebra.covariantLeibniz (connectionMatrixValue C₀ b) (connectionMatrixValue C₁ b)
        (Pfaffian.connectionMatrix_skew g o C₀ h₀ b hb) (Pfaffian.connectionMatrix_skew g o C₁ h₁ b hb)
      have hrestrict : pullbackValue Subtype.val O.smooth_inclusion k Ψ = J :=
        polynomialIntegral_unique (hlocal i.1 i.1.isOpen b hb) hJ
      have hcomm :
          pullbackValue Subtype.val O.smooth_inclusion (k+1) (exteriorDerivativeValue S k Ψ) =
          exteriorDerivativeValue O.manifold k (pullbackValue Subtype.val O.smooth_inclusion k Ψ) :=
        (Geo06.DeRhamComplex.pullback (canonicalCalculusValue O.manifold)
          (canonicalCalculusValue S) Subtype.val O.smooth_inclusion).comm k Ψ
      let P := pullbackValue (S := O.manifold) (T := S) Subtype.val O.smooth_inclusion (2*(m+1))
      let degreeCast := cast (congrArg (smoothFormValue O.manifold) hkl)
      have hD : pullbackValue Subtype.val O.smooth_inclusion (k+1) (exteriorDerivativeValue S k Ψ) =
          exteriorDerivativeValue O.manifold k J :=
        hcomm.trans (congrArg (exteriorDerivativeValue O.manifold k) hrestrict)
      have hends : P (e₁ - e₀) =
          localEulerFormValue hm g o C₁ h₁ b hb - localEulerFormValue hm g o C₀ h₀ b hb :=
        (map_sub P e₁ e₀).trans
          (congrArg₂ (· - ·) (he₁ i.1 i.1.isOpen b hb) (he₀ i.1 i.1.isOpen b hb))
      change P (cast (congrArg (smoothFormValue S) hkl) (exteriorDerivativeValue S k Ψ)) =
        P (e₁ - e₀)
      exact (pullback_cast Subtype.val O.smooth_inclusion hkl _).trans
        ((congrArg degreeCast hD).trans (hdJ.trans hends.symm))
    exact ⟨e₀, e₁, z₀, z₁, Ψ, he₀, he₁, hlocal, hd,
      deRhamClass_eq_of_exact_cast hkl e₀ e₁ Ψ z₀ z₁ hd⟩

end Geo0702.Euler.PfaffianVariation
