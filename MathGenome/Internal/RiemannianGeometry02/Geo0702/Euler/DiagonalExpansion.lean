import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalExpansion
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.ProductClasses
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.ProductIntegration
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrdinaryStokes

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalPairing
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geo0702.Euler.DiagonalExpansion

open scoped DirectSum TensorProduct BigOperators
open Module Set
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.OrientationData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.ExteriorDerivativeResults
  SmoothManifolds.LocalIntegrationData
open P202Specs.AlexanderWhitney (Diagonal)
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Euler.DiagonalExpansion
open Specs.Geo0702.Euler.DiagonalPairing
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.ProductClasses
open Specs.Geo0702.Euler.ProductIntegration

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations canonicalCalculusValue
  cotangentValue formBundleValue

universe u

variable {d : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold d .euclidean M} {P : SmoothManifold (d+d) .euclidean (M × M)}

theorem diagonalSigns_conditional : diagonalSignsType := by
  intro m p q h
  rw [← pow_add, show q*q + p*q = (p+q)*q by ring, h, pow_mul, pow_mul]
  norm_num

private theorem class_surjective (S : SmoothManifold d .euclidean M) (k : ℕ) :
    Function.Surjective (deRhamClassValue S k) :=
  Submodule.mkQ_surjective _

private theorem regrade_trans {p q r : ℕ} (hpq : p = q) (hqr : q = r) (x : H S p) :
    classRegrade hqr (classRegrade hpq x) = classRegrade (hpq.trans hqr) x := by
  subst q
  subst r
  rfl

private theorem mul_regrade_left {p p' : ℕ} (h : p = p') (q : ℕ)
    (x : H S p) (y : H S q) :
    classMul p' q (classRegrade h x) y =
      classRegrade (congrArg (· + q) h) (classMul p q x y) := by
  subst p'
  rfl

private theorem cast_nat_degree {p q : ℕ} (h : p = q) (x : H S p) :
    cast (congrArg (fun i : ℤ => deRhamValue S i) (congrArg Int.ofNat h)) x =
      classRegrade h x := by
  subst q
  rfl

private theorem mul_assoc (p q r : ℕ) (x : H S p) (y : H S q) (z : H S r) :
    classRegrade (Nat.add_assoc p q r) (classMul (p+q) r (classMul p q x y) z) =
      classMul p (q+r) x (classMul q r y z) := by
  rw [← cast_nat_degree]
  exact (deRhamAlgebraValue S).property.assoc (.ofNat p) (.ofNat q) (.ofNat r) x y z

private def pulledClosed {n : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold n .euclidean N} {f : M → N} (hf : IsSmoothMap S T f)
    (k : ℕ) (α : ClosedForm T k) : ClosedForm S k :=
  Specs.Geo06.DeRhamComplex.Pullback.closed
    (Geo06.DeRhamComplex.pullback (canonicalCalculusValue S) (canonicalCalculusValue T) f hf) k α

private theorem pull_class {n : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold n .euclidean N} {f : M → N} (hf : IsSmoothMap S T f)
    (k : ℕ) (α : ClosedForm T k) :
    deRhamPullbackValue f hf (Int.ofNat k) (deRhamClassValue T k α) =
      deRhamClassValue S k (pulledClosed hf k α) :=
  Geo06.DeRhamComplex.pullback_class _ k α

private theorem pull_mul {n : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold n .euclidean N} {f : M → N} (hf : IsSmoothMap S T f)
    (p q : ℕ) (x : H T p) (y : H T q) :
    deRhamPullbackValue f hf (Int.ofNat (p+q)) (classMul p q x y) =
      classMul p q (deRhamPullbackValue f hf (Int.ofNat p) x)
        (deRhamPullbackValue f hf (Int.ofNat q) y) :=
  (Geo06.DeRhamAlgebra.pullback_product (deRhamAlgebraValue S).val
    (deRhamAlgebraValue T).val
    (Geo06.DeRhamComplex.pullback (canonicalCalculusValue S) (canonicalCalculusValue T) f hf)
    (deRhamAlgebraValue S).property (deRhamAlgebraValue T).property).2 _ _ x y

private def regradeClosed {p q : ℕ} (h : p = q) (α : ClosedForm S p) : ClosedForm S q := h ▸ α

private theorem regradeClosed_val {p q : ℕ} (h : p = q) (α : ClosedForm S p) :
    (regradeClosed h α).val = regrade (R := S) h α.val := by
  subst q
  rfl

private theorem regrade_class {p q : ℕ} (h : p = q) (α : ClosedForm S p) :
    classRegrade h (deRhamClassValue S p α) = deRhamClassValue S q (regradeClosed h α) := by
  subst q
  rfl

private def extClass (hP : IsOrdinaryProduct S S P) (p q : ℕ) (x : H S p) (y : H S q) :
    H P (p+q) :=
  classMul (S := P) p q (deRhamPullbackValue Prod.fst hP.1.1 (Int.ofNat p) x)
    (deRhamPullbackValue Prod.snd hP.1.2.1 (Int.ofNat q) y)

open private closedWedge mul_class from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamAlgebra

private def extClosed (hP : IsOrdinaryProduct S S P) (p q : ℕ)
    (α : ClosedForm S p) (β : ClosedForm S q) : ClosedForm P (p+q) :=
  closedWedge (canonicalCalculusValue P).val (pulledClosed hP.1.1 p α) (pulledClosed hP.1.2.1 q β)

private theorem extClosed_val (hP : IsOrdinaryProduct S S P) (p q : ℕ)
    (α : ClosedForm S p) (β : ClosedForm S q) :
    (extClosed hP p q α β).val = exteriorProductValue hP α.val β.val := rfl

private theorem extClosed_class (hP : IsOrdinaryProduct S S P) (p q : ℕ)
    (α : ClosedForm S p) (β : ClosedForm S q) :
    extClass hP p q (deRhamClassValue S p α) (deRhamClassValue S q β) =
      deRhamClassValue P (p+q) (extClosed hP p q α β) :=
  (congrArg₂ (classMul (S := P) p q)
    (pull_class (S := P) (T := S) hP.1.1 p α) (pull_class (S := P) (T := S) hP.1.2.1 q β)).trans
    (mul_class (canonicalCalculusValue P).val (deRhamAlgebraValue P).property p q
      (pulledClosed hP.1.1 p α) (pulledClosed hP.1.2.1 q β))

set_option maxHeartbeats 2500000 in
private theorem exteriorMap_term_at_sum (hP : IsOrdinaryProduct S S P) (p q : ℕ)
    (x : H S p) (y : H S q) :
    deRhamExteriorMap S P (p+q)
      (DirectSum.lof ℝ _ _ (⟨(p,q), rfl⟩ : Diagonal (p+q)) (x ⊗ₜ[ℝ] y)) =
      extClass hP p q x y := by
  obtain ⟨α, hα⟩ := class_surjective S p x
  obtain ⟨β, hβ⟩ := class_surjective S q y
  let f := fun (a : H S p) (b : H S q) =>
    deRhamExteriorMap S P (p+q)
      (DirectSum.lof ℝ _ _ (⟨(p,q), rfl⟩ : Diagonal (p+q)) (a ⊗ₜ[ℝ] b))
  let γ := extClosed hP p q α β
  have hγ := extClosed_val hP p q α β
  have hc := extClosed_class hP p q α β
  have hrep := @Geo0702.ProductClasses.deRhamProductRepresentatives d M _ S P hP p q α β
  have heq : hrep.choose = γ := Subtype.ext (hrep.choose_spec.1.trans hγ.symm)
  calc
    _ = f (deRhamClassValue S p α) (deRhamClassValue S q β) := (congrArg₂ f hα hβ).symm
    _ = deRhamClassValue P (p+q) hrep.choose := hrep.choose_spec.2
    _ = deRhamClassValue P (p+q) γ := congrArg (deRhamClassValue P (p+q)) heq
    _ = extClass hP p q (deRhamClassValue S p α) (deRhamClassValue S q β) := hc.symm
    _ = _ := congrArg₂ (extClass hP p q) hα hβ

private theorem exteriorMap_term (hP : IsOrdinaryProduct S S P) {D : ℕ} (i : Diagonal D)
    (x : H S (leftDegree i)) (y : H S (rightDegree i)) :
    deRhamExteriorMap S P D (DirectSum.lof ℝ _ _ i (x ⊗ₜ[ℝ] y)) =
      classRegrade (degree_sum i) (extClass hP _ _ x y) := by
  rcases i with ⟨⟨p, q⟩, h⟩
  change p+q = D at h
  subst D
  exact exteriorMap_term_at_sum hP p q x y


open private smoothForm_regular regrade_val from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.ProductIntegration

open private compactTopForm_ext from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.ClosedFiberIntegration

private theorem compact_support [CompactSpace M] {k : ℕ} (ω : smoothFormValue S k) :
    IsCompact (sectionSupport ω.val) := isClosed_closure.isCompact

private def compactTop [CompactSpace M] (ω : smoothFormValue S d) : CompactTopForm S :=
  ⟨ω.val, (Geo06.OrientedIntegration.continuous_top_form_iff (cotangentValue S) ω.val).mpr
    (regular_continuous (cotangentValue S) d ⊤ ω.val (smoothForm_regular _ ω)),
    compact_support ω⟩

private def integrateSmooth [CompactSpace M] (o : Orientation S) :
    smoothFormValue S d →ₗ[ℝ] ℝ where
  toFun ω := Specs.Geo06.OrientedIntegration.integralValue o (compactTop ω)
  map_add' α β := (Geo06.OrientedIntegration.integral_spec o).1
    (compactTop α) (compactTop β) (compactTop (α + β)) rfl
  map_smul' c α := (Geo06.OrientedIntegration.integral_spec o).2.1
    c (compactTop α) (compactTop (c • α)) rfl

private theorem integrate_exact [CompactSpace M] (o : Orientation S)
    (hb : SmoothManifolds.BoundaryData.intrinsicBoundary S = ∅)
    (ω : smoothFormValue S d) (he : ω ∈ (canonicalCalculusValue S).val.exact d) :
    integrateSmooth o ω = 0 := by
  cases d with
  | zero =>
    change ω = 0 at he
    rw [he, map_zero]
  | succ k =>
    obtain ⟨α, rfl⟩ := he
    let K := (canonicalCalculusValue S).val
    have hr := smooth_regular (cotangentValue S) k (formBundleValue S k) α.val 1
      ((K.mem_forms k α.val).mp α.property)
    obtain ⟨B, _, q, _, _, _, η, β, hη, _, hStokes⟩ :=
      @Geo06.OrdinaryStokes.stokes k .euclidean M _ S (cotangentValue S) o α.val hr (compact_support α)
    have hz : Specs.Geo06.OrientedIntegration.integralValue o η = 0 :=
      hStokes.trans (Geo06.OrdinaryStokes.empty_boundary_integral S B q hb β)
    have hfield : η.field = (K.d k α).val := by
      change η.field = K.D k α.val
      rw [(canonicalCalculusValue S).property]
      exact hη
    have heq : η = compactTop (K.d k α) := compactTopForm_ext hfield
    change Specs.Geo06.OrientedIntegration.integralValue o (compactTop (K.d k α)) = 0
    rw [← heq]
    exact hz

private def integrateClass [CompactSpace M] (o : Orientation S)
    (hb : SmoothManifolds.BoundaryData.intrinsicBoundary S = ∅) : H S d →ₗ[ℝ] ℝ :=
  ((canonicalCalculusValue S).val.boundaries d).liftQ
    ((integrateSmooth o).comp ((canonicalCalculusValue S).val.closed d).subtype)
    (fun α hα => integrate_exact o hb α.val hα)

private theorem integrateClass_class [CompactSpace M] (o : Orientation S)
    (hb : SmoothManifolds.BoundaryData.intrinsicBoundary S = ∅)
    (α : ClosedForm S d) (hα : IsCompact (sectionSupport α.val.val)) :
    integrateClass o hb (deRhamClassValue S d α) = integrateValue o α.val hα := rfl

private def classRegradeLinear {p q : ℕ} (h : p = q) : H S p →ₗ[ℝ] H S q where
  toFun := classRegrade h
  map_add' := by subst q; intros; rfl
  map_smul' := by subst q; intros; rfl

private def pairing [CompactSpace M] (o : Orientation S)
    (hb : SmoothManifolds.BoundaryData.intrinsicBoundary S = ∅)
    {p q : ℕ} (h : p+q = d) : H S p →ₗ[ℝ] H S q →ₗ[ℝ] ℝ :=
  ((deRhamAlgebraValue S).val.mul (Int.ofNat p) (Int.ofNat q)).compr₂ₛₗ
    ((integrateClass o hb).comp (classRegradeLinear h))

open Specs.Geo06.OrientedFiberIntegral

private theorem actual_evaluation (hP : IsOrdinaryProduct S S P) (o : Orientation S)
    (I : ProjectionIntegration hP o) (hc : Geo0702.IsClosedManifold S) (he : I.evaluation)
    (l : ℕ) (ω : smoothFormValue P (l+d)) :
    (I.forms l ω).val = fiberIntegralInDegree I.orientation
      (cast (congrArg (Field P) (congrArg (l + ·) (projectionRank d)).symm) ω.val) := by
  have H := Geo0702.ProductIntegration.properSubmersion hc hP
  let θ := regrade (R := P) (congrArg (l + ·) (projectionRank d)).symm ω
  have hr := smoothForm_regular I.vertical.source θ
  have hv := regrade_val P (congrArg (l + ·) (projectionRank d)).symm ω
  have he' := he l ω
  change IsFiberIntegralInDegree I.orientation
    (cast (congrArg (Field P) (congrArg (l + ·) (projectionRank d)).symm) ω.val)
    (I.forms l ω).val at he'
  rw [← hv] at he' ⊢
  exact (Geo06.ClosedFiberIntegration.closed_fiber_integral_intrinsic I.orientation H θ.val hr).2
    _ he'


private theorem push_ext_other (hP : IsOrdinaryProduct S S P) (o : Orientation S)
    (I : ProjectionIntegration hP o) (hother : I.exterior_other) (hclass : I.class_apply)
    {p q l : ℕ} (hne : q ≠ d) (h : p+q = l+d) (x : H S p) (y : H S q) :
    I.classes l (classRegrade h (extClass hP p q x y)) = 0 := by
  obtain ⟨α, hα⟩ := class_surjective S p x
  obtain ⟨β, hβ⟩ := class_surjective S q y
  rw [← hα, ← hβ]
  let γ := extClosed hP p q α β
  have hγ := extClosed_val hP p q α β
  have hγc := extClosed_class hP p q α β
  let γ' := regradeClosed h γ
  have hz : I.forms l γ'.val = 0 :=
    (congrArg (I.forms l) ((regradeClosed_val h γ).trans
      (congrArg (regrade (R := P) h) hγ))).trans (hother p q l hne h α.val β.val)
  have hclosed : I.forms l γ'.val ∈ (canonicalCalculusValue S).val.closed l := by
    rw [hz]
    exact Submodule.zero_mem _
  have hz' : (⟨I.forms l γ'.val, hclosed⟩ : ClosedForm S l) = 0 := Subtype.ext hz
  calc
    _ = I.classes l (deRhamClassValue P (l+d) γ') :=
      congrArg (I.classes l) ((congrArg (classRegrade (S := P) h) hγc).trans (regrade_class h γ))
    _ = deRhamClassValue S l ⟨I.forms l γ'.val, hclosed⟩ := hclass l γ' hclosed
    _ = 0 := (congrArg (deRhamClassValue S l) hz').trans (map_zero _)

private theorem push_ext_top [CompactSpace M] (hP : IsOrdinaryProduct S S P)
    (o : Orientation S) (hb : SmoothManifolds.BoundaryData.intrinsicBoundary S = ∅)
    (I : ProjectionIntegration hP o) (htop : I.exterior_top) (hclass : I.class_apply)
    (p : ℕ) (x : H S p) (y : H S d) :
    I.classes p (extClass hP p d x y) = integrateClass o hb y • x := by
  obtain ⟨α, hα⟩ := class_surjective S p x
  obtain ⟨β, hβ⟩ := class_surjective S d y
  rw [← hα, ← hβ]
  let γ := extClosed hP p d α β
  have hγ := extClosed_val hP p d α β
  have hγc := extClosed_class hP p d α β
  let hc := compact_support β.val
  let c := integrateValue o β.val hc
  let α' : ClosedForm S p := c • α
  have hf : I.forms p γ.val = α'.val :=
    (congrArg (I.forms p) hγ).trans (htop p α.val β.val hc)
  have hclosed : I.forms p γ.val ∈ (canonicalCalculusValue S).val.closed p :=
    (congrArg (fun τ : smoothFormValue S p => τ ∈ (canonicalCalculusValue S).val.closed p)
      hf).mpr α'.property
  calc
    _ = I.classes p (deRhamClassValue P (p+d) γ) := congrArg (I.classes p) hγc
    _ = deRhamClassValue S p ⟨I.forms p γ.val, hclosed⟩ := hclass p γ hclosed
    _ = deRhamClassValue S p α' := congrArg (deRhamClassValue S p) (Subtype.ext hf)
    _ = c • deRhamClassValue S p α := map_smul _ c α
    _ = _ := congrArg (fun c : ℝ => c • deRhamClassValue S p α)
      (integrateClass_class o hb β hc).symm


private theorem extClass_regrade_right (hP : IsOrdinaryProduct S S P)
    {q q' : ℕ} (h : q = q') (p : ℕ) (x : H S p) (y : H S q) :
    extClass hP p q' x (classRegrade h y) =
      classRegrade (congrArg (p + ·) h) (extClass hP p q x y) := by
  subst q'
  rfl

private theorem extClass_mul_snd (hP : IsOrdinaryProduct S S P) (p q l : ℕ)
    (x : H S p) (y : H S q) (z : H S l) :
    classRegrade (Nat.add_assoc p q l)
      (classMul (S := P) (p+q) l (extClass hP p q x y)
        (deRhamPullbackValue Prod.snd hP.1.2.1 (Int.ofNat l) z)) =
      extClass hP p (q+l) x (classMul q l y z) := by
  unfold extClass
  rw [pull_mul (S := P) (T := S) hP.1.2.1 q l y z]
  exact mul_assoc (S := P) p q l _ _ _

private def castClassLinear {p q : ℕ} (h : p = q) : H S p →ₗ[ℝ] H S q where
  toFun x := cast (congrArg (fun k => deRhamValue S (Int.ofNat k)) h) x
  map_add' := by subst q; intros; rfl
  map_smul' := by subst q; intros; rfl

private def rightMultiply (hP : IsOrdinaryProduct S S P) (l : ℕ) (z : H S l) :
    H P d →ₗ[ℝ] H P (l+d) :=
  (castClassLinear (S := P) (Nat.add_comm d l)).comp
    (((deRhamAlgebraValue P).val.mul (Int.ofNat d) (Int.ofNat l)).flip
      (deRhamPullbackValue Prod.snd hP.1.2.1 (Int.ofNat l) z))

private theorem castClassLinear_apply {p q : ℕ} (h : p = q) (x : H S p) :
    castClassLinear h x = classRegrade h x := by
  subst q
  rfl

private theorem rightMultiply_apply (hP : IsOrdinaryProduct S S P) (l : ℕ)
    (z : H S l) (x : H P d) :
    rightMultiply hP l z x = classRegrade (S := P) (Nat.add_comm d l)
      (classMul (S := P) d l x
        (deRhamPullbackValue Prod.snd hP.1.2.1 (Int.ofNat l) z)) := by
  let y : H P (d+l) := classMul (S := P) d l x
    (deRhamPullbackValue Prod.snd hP.1.2.1 (Int.ofNat l) z)
  change castClassLinear (S := P) (Nat.add_comm d l) y =
    classRegrade (S := P) (Nat.add_comm d l) y
  exact castClassLinear_apply (S := P) (Nat.add_comm d l) y

private theorem rightMultiply_wedge (hP : IsOrdinaryProduct S S P) (U : ClosedForm P d)
    (l : ℕ) (z : H S l) :
    rightMultiply hP l z (deRhamClassValue P d U) =
      wedgeWithDiagonal U l (deRhamPullbackValue Prod.snd hP.1.2.1 (Int.ofNat l) z) := rfl

private theorem rightMultiply_ext (hP : IsOrdinaryProduct S S P)
    (i : Diagonal d) (l : ℕ) (x : H S (leftDegree i)) (y : H S (rightDegree i))
    (z : H S l) :
    rightMultiply hP l z (classRegrade (degree_sum i) (extClass hP _ _ x y)) =
      classRegrade ((Nat.add_assoc (leftDegree i) (rightDegree i) l).symm.trans
        ((congrArg (· + l) (degree_sum i)).trans (Nat.add_comm d l)))
        (extClass hP (leftDegree i) (rightDegree i + l) x (classMul _ _ y z)) := by
  rw [rightMultiply_apply hP l z, mul_regrade_left (S := P), regrade_trans (S := P)]
  rw [← extClass_mul_snd hP (leftDegree i) (rightDegree i) l x y z, regrade_trans (S := P)]

private def tensorCoordinate {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {r : ℕ} (a : Basis (Fin r) ℝ Y) (j : Fin r) :
    X ⊗[ℝ] Y →ₗ[ℝ] X :=
  (TensorProduct.rid ℝ X).toLinearMap.comp (LinearMap.lTensor X (a.coord j))

private theorem tensorCoordinate_tmul {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {r : ℕ} (a : Basis (Fin r) ℝ Y) (j : Fin r)
    (x : X) (y : Y) :
    tensorCoordinate a j (x ⊗ₜ[ℝ] y) = a.coord j y • x := by
  simp [tensorCoordinate]

private theorem tensor_sum_coordinates {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {r : ℕ} (a : Basis (Fin r) ℝ Y) (v : X ⊗[ℝ] Y) :
    ∑ j, tensorCoordinate a j v ⊗ₜ[ℝ] a j = v := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    calc
      (∑ j, tensorCoordinate a j (x ⊗ₜ[ℝ] y) ⊗ₜ[ℝ] a j) =
          x ⊗ₜ[ℝ] (∑ j, a.coord j y • a j) := by
        rw [TensorProduct.tmul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [tensorCoordinate_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      _ = x ⊗ₜ[ℝ] y := congrArg (fun y => x ⊗ₜ[ℝ] y) (a.sum_repr y)
  | add v w hv hw =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hv, hw]

private theorem tensorCoordinate_sum {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {r : ℕ} (a : Basis (Fin r) ℝ Y) (f : Fin r → X)
    (j : Fin r) :
    tensorCoordinate a j (∑ l, f l ⊗ₜ[ℝ] a l) = f j := by
  rw [map_sum, Finset.sum_eq_single j]
  · simp [tensorCoordinate_tmul]
  · intro l _ h
    rw [tensorCoordinate_tmul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne h.symm,
      zero_smul]
  · simp

private theorem expansion_unique [CompactSpace M] (g : P202.MetricData.RiemannianMetric S)
    (hP : IsOrdinaryProduct S S P) {r : ℕ → ℕ} (a : ∀ k, Basis (Fin (r k)) ℝ (H S k))
    (z : H P d) :
    ∃! b : Coefficients S r, expansion a b = z := by
  classical
  have hF := Geo0702.ProductClasses.deRhamProductIso S g P hP d
  obtain ⟨v, hv⟩ := hF.2 z
  let b : Coefficients S r := fun i => fun j => tensorCoordinate (a (rightDegree i)) j (v i)
  have hsum : ∀ c : Coefficients S r, expansion (P := P) a c =
      deRhamExteriorMap S P d (∑ i : Diagonal d,
        DirectSum.lof ℝ _ _ i (∑ j, c i j ⊗ₜ[ℝ] a (rightDegree i) j)) := by
    intro c
    unfold expansion
    simp only [map_sum]
  have hb : expansion a b = z := by
    rw [hsum, ← hv]
    congr 1
    calc
      _ = ∑ i : Diagonal d, DirectSum.lof ℝ _ _ i (v i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (DirectSum.lof ℝ _ _ i)
          (tensor_sum_coordinates (a (rightDegree i)) (v i))
      _ = v := DirectSum.sum_univ_of v
  refine ⟨b, hb, fun c hc => ?_⟩
  change expansion (P := P) a c = z at hc
  rw [hsum] at hc hb
  have he := hF.1 (hc.trans hb.symm)
  funext i j
  let summand := fun i : Diagonal d => H S (leftDegree i) ⊗[ℝ] H S (rightDegree i)
  let terms := fun (c : Coefficients S r) (k : Diagonal d) =>
    DirectSum.lof ℝ _ summand k (∑ l, c k l ⊗ₜ[ℝ] a (rightDegree k) l)
  have hsingle (c : Coefficients S r) :
      (∑ k, terms c k) i = ∑ l, c i l ⊗ₜ[ℝ] a (rightDegree i) l := by
    rw [DirectSum.sum_apply, Finset.sum_eq_single i]
    · exact DirectSum.lof_apply ℝ i _
    · intro k _ hk
      exact DirectSum.of_eq_of_ne _ _ _ hk.symm
    · simp
  have hcomponent := congrArg (fun v : deRhamTensorSum S d => v i) he
  change (∑ k, terms c k) i = (∑ k, terms b k) i at hcomponent
  rw [hsingle c, hsingle b] at hcomponent
  simpa only [tensorCoordinate_sum] using congrArg (tensorCoordinate (a (rightDegree i)) j)
    hcomponent


private theorem push_test_eq [CompactSpace M] (hP : IsOrdinaryProduct S S P)
    (o : Orientation S) (I : ProjectionIntegration hP o)
    (hb : SmoothManifolds.BoundaryData.intrinsicBoundary S = ∅)
    (htop : I.exterior_top) (hclass : I.class_apply)
    (i : Diagonal d) (x : H S (leftDegree i)) (y : H S (rightDegree i))
    (z : H S (leftDegree i)) :
    I.classes (leftDegree i) (rightMultiply hP _ z
      (classRegrade (degree_sum i) (extClass hP _ _ x y))) =
      pairing o hb ((Nat.add_comm _ _).trans (degree_sum i)) y z • x := by
  let h : rightDegree i + leftDegree i = d := (Nat.add_comm _ _).trans (degree_sum i)
  rw [rightMultiply_ext hP i _ x y z]
  have hr := (extClass_regrade_right hP h (leftDegree i) x (classMul _ _ y z)).symm
  rw [hr]
  exact push_ext_top hP o hb I htop hclass (leftDegree i) x (classRegrade h (classMul _ _ y z))

private theorem push_test_ne (hP : IsOrdinaryProduct S S P)
    (o : Orientation S) (I : ProjectionIntegration hP o)
    (hother : I.exterior_other) (hclass : I.class_apply)
    (i k : Diagonal d) (hne : i ≠ k)
    (x : H S (leftDegree i)) (y : H S (rightDegree i)) (z : H S (leftDegree k)) :
    I.classes (leftDegree k) (rightMultiply hP _ z
      (classRegrade (degree_sum i) (extClass hP _ _ x y))) = 0 := by
  rw [rightMultiply_ext]
  apply push_ext_other hP o I hother hclass
  intro heq
  apply hne
  have hi := degree_sum i
  have hk := degree_sum k
  apply Subtype.ext
  apply Prod.ext
  · change leftDegree i = leftDegree k
    omega
  · change rightDegree i = rightDegree k
    omega

private theorem basis_reconstruction [CompactSpace M] (hP : IsOrdinaryProduct S S P)
    (o : Orientation S) (I : ProjectionIntegration hP o)
    (hb : SmoothManifolds.BoundaryData.intrinsicBoundary S = ∅)
    (htop : I.exterior_top) (hother : I.exterior_other) (hclass : I.class_apply)
    (U : ClosedForm P d) (hΔ : IsSmoothMap S P (fun x : M => (x,x)))
    (hp : IsDiagonalPairing hP o I U hΔ)
    {r : ℕ → ℕ} (a : ∀ k, Basis (Fin (r k)) ℝ (H S k)) (b : Coefficients S r)
    (hexp : expansion a b = deRhamClassValue P d U) (k : Diagonal d)
    (z : H S (leftDegree k)) :
    (∑ j, pairing o hb ((Nat.add_comm _ _).trans (degree_sum k))
      (a (rightDegree k) j) z • b k j) = z := by
  classical
  let F := (I.classes (leftDegree k)).comp (rightMultiply hP (leftDegree k) z)
  unfold IsDiagonalPairing at hp
  have hId := hp.2.2 (leftDegree k) z
  have hid : F (deRhamClassValue P d U) = z :=
    (congrArg (I.classes (leftDegree k)) (rightMultiply_wedge hP U (leftDegree k) z)).trans hId
  let G := F.comp (deRhamExteriorMap S P d)
  let term := fun (i : Diagonal d) (j : Fin (r (rightDegree i))) =>
    DirectSum.lof ℝ _ (fun i => H S (leftDegree i) ⊗[ℝ] H S (rightDegree i)) i
      (b i j ⊗ₜ[ℝ] a (rightDegree i) j)
  have hsum : (∑ i : Diagonal d, ∑ j, G (term i j)) = z := by
    calc
      _ = ∑ i : Diagonal d, G (∑ j, term i j) :=
        Finset.sum_congr rfl fun i _ => (map_sum G (term i) Finset.univ).symm
      _ = G (∑ i : Diagonal d, ∑ j, term i j) :=
        (map_sum G (fun i => ∑ j, term i j) Finset.univ).symm
      _ = z := (congrArg F hexp).trans hid
  rw [Finset.sum_eq_single k] at hsum
  · refine (Finset.sum_congr rfl (fun j _ => ?_)).trans hsum
    exact (push_test_eq hP o I hb htop hclass k (b k j) (a (rightDegree k) j) z).symm.trans
      (congrArg F (exteriorMap_term hP k (b k j) (a (rightDegree k) j))).symm
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    exact (congrArg F (exteriorMap_term hP i (b i j) (a (rightDegree i) j))).trans
      (push_test_ne hP o I hother hclass i k hi (b i j) (a (rightDegree i) j) z)
  · simp

private theorem dual_bases [CompactSpace M] (o : Orientation S)
    (hb : SmoothManifolds.BoundaryData.intrinsicBoundary S = ∅)
    {r : ℕ → ℕ} (a : ∀ k, Basis (Fin (r k)) ℝ (H S k)) (b : Coefficients S r)
    (reconstruct : ∀ (k : Diagonal d) (z : H S (leftDegree k)),
      (∑ j, pairing o hb ((Nat.add_comm _ _).trans (degree_sum k))
        (a (rightDegree k) j) z • b k j) = z) :
    (∀ i : Diagonal d, ∃ B : Basis (Fin (r (rightDegree i))) ℝ (H S (leftDegree i)),
      ∀ j, B j = b i j) ∧
    ∀ (i : Diagonal d) (j l : Fin (r (rightDegree i))),
      IsPairingValue o ((Nat.add_comm _ _).trans (degree_sum i))
        (a (rightDegree i) j) (b i l) (if j = l then 1 else 0) := by
  classical
  have hspan (i : Diagonal d) : Submodule.span ℝ (Set.range (b i)) = ⊤ := by
    apply top_unique
    intro z _
    rw [← reconstruct i z]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))
  have hdim (i : Diagonal d) : r (leftDegree i) ≤ r (rightDegree i) := by
    have h := finrank_le_of_span_eq_top (hspan i)
    rw [Module.finrank_eq_card_basis (a (leftDegree i))] at h
    simpa using h
  have hB (i : Diagonal d) : ∃ B : Basis (Fin (r (rightDegree i))) ℝ (H S (leftDegree i)),
      ∀ j, B j = b i j := by
    let i' : Diagonal d := ⟨(rightDegree i, leftDegree i),
      (Nat.add_comm _ _).trans (degree_sum i)⟩
    have hdim' : r (rightDegree i) ≤ r (leftDegree i) := hdim i'
    have hcard : Fintype.card (Fin (r (rightDegree i))) =
        finrank ℝ (H S (leftDegree i)) := by
      rw [Module.finrank_eq_card_basis (a (leftDegree i))]
      simp [Nat.le_antisymm hdim' (hdim i)]
    let B := basisOfTopLeSpanOfCardEqFinrank (b i) (hspan i).ge hcard
    exact ⟨B, fun j => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) j⟩
  refine ⟨hB, fun i j l γ hγ hγc => ?_⟩
  obtain ⟨B, hBeq⟩ := hB i
  have hre := congrArg (B.coord j) (reconstruct i (b i l))
  simp only [map_sum, map_smul, smul_eq_mul] at hre
  rw [Finset.sum_eq_single j, ← hBeq j, ← hBeq l] at hre
  · rw [← integrateClass_class o hb γ hγ, hγc]
    change pairing o hb ((Nat.add_comm _ _).trans (degree_sum i))
      (a (rightDegree i) j) (b i l) = _
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, mul_one, ite_true,
      eq_self] at hre
    rw [hBeq l] at hre
    simpa only [eq_comm] using hre
  · intro j' _ hj'
    rw [← hBeq j', Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hj'.symm, mul_zero]
  · simp

set_option maxHeartbeats 2000000 in
private theorem expansion_of_pairing (g : P202.MetricData.RiemannianMetric S)
    (o : Orientation S) (hc : Geo0702.IsClosedManifold S)
    (hP : IsOrdinaryProduct S S P) (I : ProjectionIntegration hP o)
    (hΔ : IsSmoothMap S P (fun x : M => (x,x))) (U : ClosedForm P d)
    (hfo : I.fiber_orientation) (hev : I.evaluation) (hproj : I.projection)
    (hcl : I.class_apply) (hp : IsDiagonalPairing hP o I U hΔ)
    (r : ℕ → ℕ) (a : ∀ k, Basis (Fin (r k)) ℝ (H S k)) :
    ∃ b : Coefficients S r,
      expansion (P := P) a b = deRhamClassValue P d U ∧
      (∀ b' : Coefficients S r, expansion (P := P) a b' = deRhamClassValue P d U → b' = b) ∧
      (∀ i : Diagonal d, ∃ B : Basis (Fin (r (rightDegree i))) ℝ (H S (leftDegree i)),
        ∀ j, B j = b i j) ∧
      ∀ (i : Diagonal d) (j l : Fin (r (rightDegree i))),
        IsPairingValue o ((Nat.add_comm _ _).trans (degree_sum i))
          (a (rightDegree i) j) (b i l) (if j = l then 1 else 0) := by
  letI : CompactSpace M := ⟨hc.1⟩
  have hF := @actual_evaluation d M _ S P hP o I hc hev
  have H := @Geo0702.ProductIntegration.properSubmersion d .euclidean .euclidean M _ S P hc hP
  have htop : I.exterior_top :=
    Geo0702.ProductIntegration.pushforward_exterior_top hP o I H hproj hfo hF
  have hbelow : I.projection_below :=
    Geo0702.ProductIntegration.pushforward_projection_below hP I.orientation H hc.1 I.forms hF
  have hother : I.exterior_other :=
    Geo0702.ProductIntegration.exterior_product_other hP o I hbelow
  have hu := @expansion_unique d M _ S P _ g hP r a (deRhamClassValue P d U)
  obtain ⟨b, hsum, huniq⟩ := hu
  have hR := @basis_reconstruction d M _ S P _ hP o I hc.2 htop hother hcl U hΔ hp r a b hsum
  exact ⟨b, hsum, huniq, @dual_bases d M _ S _ o hc.2 r a b hR⟩

set_option maxHeartbeats 2000000 in
theorem diagonalExpansion_conditional (hpair : diagonalPairingType.{u}) :
    diagonalExpansionType.{u} := by
  unfold diagonalExpansionType
  intro m M _ S hm g o hc
  unfold diagonalPairingType at hpair
  have h₀ := @hpair m M _ S hm g o hc
  obtain ⟨P₀, h₁⟩ := h₀
  obtain ⟨P, h₂⟩ := h₁
  obtain ⟨hP, h₃⟩ := h₂
  obtain ⟨hId, h₄⟩ := h₃
  obtain ⟨hΔ, h₅⟩ := h₄
  obtain ⟨I, h₆⟩ := h₅
  obtain ⟨ε, h₇⟩ := h₆
  obtain ⟨h, h₈⟩ := h₇
  obtain ⟨e, h₉⟩ := h₈
  obtain ⟨U₀, h₁₀⟩ := h₉
  obtain ⟨U, hdata⟩ := h₁₀
  obtain ⟨hε, hsource, hdomain, hend, hP₀, hPm, hsupp, he, hU, hΔU, _, hfo, _, hev, _, _,
    hproj, _, hcl, hp⟩ := hdata
  let e' := pulledClosed hΔ (2*m) U
  have he' : e'.val = e := hΔU
  obtain ⟨b, hC, hor, hEuler⟩ := he
  refine ⟨P₀, P, hP, hId, hΔ, I, ε, h, U₀, U, e', hε, hsource, hdomain, hend, hP₀, hPm,
    hsupp, hU, hp, ⟨b, hC, hor, ?_⟩, pull_class hΔ (2*m) U,
    expansion_of_pairing g o hc hP I hΔ U hfo hev hproj hcl hp⟩
  rw [he']
  exact hEuler

end Geo0702.Euler.DiagonalExpansion

universe v8_closure_de526bd3d32639b4_u0
theorem _root_.«Geo0702».«Euler».«DiagonalExpansion».«diagonalExpansion» : _root_.«Specs».«Geo0702».«Euler».«DiagonalExpansion».«diagonalExpansionType».{v8_closure_de526bd3d32639b4_u0} :=
  @_root_.«Geo0702».«Euler».«DiagonalExpansion».«diagonalExpansion_conditional».{v8_closure_de526bd3d32639b4_u0} (@_root_.«Geo0702».«Euler».«DiagonalPairing».«diagonalPairing».{v8_closure_de526bd3d32639b4_u0})
theorem _root_.«Geo0702».«Euler».«DiagonalExpansion».«diagonalSigns» : _root_.«Specs».«Geo0702».«Euler».«DiagonalExpansion».«diagonalSignsType» :=
  @_root_.«Geo0702».«Euler».«DiagonalExpansion».«diagonalSigns_conditional»
