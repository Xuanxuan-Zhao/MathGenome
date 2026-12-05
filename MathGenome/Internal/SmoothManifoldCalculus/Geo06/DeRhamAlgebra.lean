import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamAlgebra
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamComplex
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Batteries.Tactic.OpenPrivate

/-! Multiplication and functoriality of the integer-graded de Rham algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Geo06.DeRhamAlgebra

open CategoryTheory
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.CovectorData
  SmoothManifolds.DeRhamData
open Specs.Geo06.DeRhamComplex Specs.Geo06.DeRhamAlgebra
open Specs.Geo06.TangentDifferential (differentialValue)

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

open private scalar_const from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations

section Manifold

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
  (K : Calculus C B)

private theorem closed_ext {k : ℕ} {α β : K.closed k} (h : α.val.val = β.val.val) :
    α = β := Subtype.ext (Subtype.ext h)

private def formWedge {k l : ℕ} (α : K.forms k) (β : K.forms l) : K.forms (k+l) :=
  ⟨fieldWedge α.val β.val, (K.mem_forms _ _).mpr
    (Geo06.DifferentialForms.wedge_smooth C k l (B k) (B l) (B (k+l)) α.val β.val
      ((K.mem_forms _ _).mp α.property) ((K.mem_forms _ _).mp β.property))⟩

private def closedWedge {k l : ℕ} (α : K.closed k) (β : K.closed l) : K.closed (k+l) :=
  ⟨formWedge K α.val β.val, by
    have hα : K.D k α.val.val = 0 := congrArg Subtype.val α.property
    have hβ : K.D l β.val.val = 0 := congrArg Subtype.val β.property
    apply Subtype.ext
    funext p
    apply Subtype.ext
    change (K.D (k+l) (fieldWedge α.val.val β.val.val) p :
      ExteriorAlgebra ℝ (CotangentFiber S p)) = 0
    have h := K.axioms.leibniz k l α.val.val β.val.val
      ((K.mem_forms _ _).mp α.val.property) ((K.mem_forms _ _).mp β.val.property) p
    simpa only [hα, hβ, Pi.zero_apply, map_zero, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, smul_zero, add_zero] using h⟩

private def closedWedgeLinear (k l : ℕ) : K.closed k →ₗ[ℝ] K.closed l →ₗ[ℝ] K.closed (k+l) where
  toFun α := {
    toFun := closedWedge K α
    map_add' β γ := by
      apply closed_ext K
      funext p
      exact map_add (wedge (V := TangentSpace S p) (k := k) (l := l) (α.val.val p)) _ _
    map_smul' r β := by
      apply closed_ext K
      funext p
      exact map_smul (wedge (V := TangentSpace S p) (k := k) (l := l) (α.val.val p)) r _ }
  map_add' α β := by
    apply LinearMap.ext
    intro γ
    apply closed_ext K
    funext p
    exact congrArg (fun f => f (γ.val.val p))
      (map_add (wedge (V := TangentSpace S p) (k := k) (l := l)) (α.val.val p) (β.val.val p))
  map_smul' r α := by
    apply LinearMap.ext
    intro β
    apply closed_ext K
    funext p
    exact congrArg (fun f => f (β.val.val p))
      (map_smul (wedge (V := TangentSpace S p) (k := k) (l := l)) r (α.val.val p))

private theorem form_cast_coe {k l : ℕ} (h : k = l) (α : K.forms k) (p : M) :
    ((cast (congrArg (fun j => ↥(K.forms j)) h) α).val p :
      ExteriorAlgebra ℝ (CotangentFiber S p)) = α.val p := by
  subst l
  rfl

private theorem closed_cast_coe {k l : ℕ} (h : k = l) (α : K.closed k) (p : M) :
    ((cast (congrArg (fun j => ↥(K.closed j)) h) α).val.val p :
      ExteriorAlgebra ℝ (CotangentFiber S p)) = α.val.val p := by
  subst l
  rfl

private theorem wedge_boundary_left {k l : ℕ} (α : K.closed k) (β : K.closed l)
    (hα : α ∈ K.boundaries k) : closedWedge K α β ∈ K.boundaries (k+l) := by
  cases k with
  | zero =>
    have hz : α.val = 0 := hα
    have hzero : α = 0 := Subtype.ext hz
    change closedWedgeLinear K 0 l α β ∈ K.boundaries (0+l)
    simp [hzero]
  | succ k =>
    obtain ⟨ξ, hξ⟩ := hα
    let η := formWedge K ξ β.val
    have hdegree : k+l+1 = k+1+l := by omega
    let θ : K.forms (k+1+l) := cast (congrArg (fun j => ↥(K.forms j)) hdegree) (K.d (k+l) η)
    have hθ : θ = (closedWedge K α β).val := by
      apply Subtype.ext
      funext p
      apply Subtype.ext
      rw [form_cast_coe K hdegree]
      change (K.D (k+l) (fieldWedge ξ.val β.val.val) p :
          ExteriorAlgebra ℝ (CotangentFiber S p)) =
        (wedge (V := TangentSpace S p) (k := k+1) (l := l)
          (α.val.val p) (β.val.val p) : ExteriorAlgebra ℝ (CotangentFiber S p))
      have hβ : K.D l β.val.val = 0 := congrArg Subtype.val β.property
      have hξ' : K.D k ξ.val = α.val.val := congrArg Subtype.val hξ
      have h := K.axioms.leibniz k l ξ.val β.val.val
        ((K.mem_forms _ _).mp ξ.property) ((K.mem_forms _ _).mp β.val.property) p
      simpa only [hξ', hβ, Pi.zero_apply, map_zero, ZeroMemClass.coe_zero, smul_zero, add_zero]
        using h
    change (closedWedge K α β).val ∈ K.exact (k+1+l)
    rw [← hθ]
    have cast_exact {i j : ℕ} (h : i = j) {ω : K.forms i} (hω : ω ∈ K.exact i) :
        cast (congrArg (fun d => ↥(K.forms d)) h) ω ∈ K.exact j := by
      subst j
      exact hω
    exact cast_exact hdegree (show K.d (k+l) η ∈ K.exact (k+l+1) from ⟨η, rfl⟩)

private theorem closedWedge_comm {k l : ℕ} (α : K.closed k) (β : K.closed l) :
    closedWedge K α β = (-1 : ℝ)^(k*l) •
      cast (congrArg (fun j => ↥(K.closed j)) (Nat.add_comm l k)) (closedWedge K β α) := by
  apply closed_ext K
  funext p
  apply Subtype.ext
  change (wedge (V := TangentSpace S p) (α.val.val p) (β.val.val p) :
      ExteriorAlgebra ℝ (CotangentFiber S p)) =
    (-1 : ℝ)^(k*l) •
      ((cast (congrArg (fun j => ↥(K.closed j)) (Nat.add_comm l k))
        (closedWedge K β α)).val.val p : ExteriorAlgebra ℝ (CotangentFiber S p))
  rw [closed_cast_coe K (Nat.add_comm l k)]
  exact SmoothManifolds.ExteriorAlgebraResults.wedge_comm (TangentSpace S p) k l _ _

private theorem wedge_boundary_right {k l : ℕ} (α : K.closed k) (β : K.closed l)
    (hβ : β ∈ K.boundaries l) : closedWedge K α β ∈ K.boundaries (k+l) := by
  rw [closedWedge_comm K]
  apply Submodule.smul_mem
  have cast_boundary {i j : ℕ} (h : i = j) {ω : K.closed i} (hω : ω ∈ K.boundaries i) :
      cast (congrArg (fun d => ↥(K.closed d)) h) ω ∈ K.boundaries j := by
    subst j
    exact hω
  exact cast_boundary (Nat.add_comm l k) (wedge_boundary_left K β α hβ)

private def cohomWedge (k l : ℕ) :
    K.Cohomology k →ₗ[ℝ] K.Cohomology l →ₗ[ℝ] K.Cohomology (k+l) :=
  (LinearMap.compr₂ (closedWedgeLinear K k l) (K.classOf (k+l))).liftQ₂
    (K.boundaries k) (K.boundaries l)
    (fun α hα => LinearMap.ext fun β =>
      (Submodule.Quotient.mk_eq_zero _).mpr (wedge_boundary_left K α β hα))
    (fun β hβ => LinearMap.ext fun α =>
      (Submodule.Quotient.mk_eq_zero _).mpr (wedge_boundary_right K α β hβ))

private theorem mul_class {P : CohomologyAlgebra K} (hP : IsCohomologyAlgebra P)
    (k l : ℕ) (α : K.closed k) (β : K.closed l) :
    P.mul (.ofNat k) (.ofNat l) (K.classOf k α) (K.classOf l β) =
      K.classOf (k+l) (closedWedge K α β) := by
  have h := hP.wedge_class
  unfold CohomologyAlgebra.wedgeClass at h
  obtain ⟨γ, hγ, hmul⟩ := h k l α β
  have heq : γ = closedWedge K α β := closed_ext K hγ
  exact hmul.trans (congrArg (K.classOf (k+l)) heq)

private theorem cast_class {k l : ℕ} (h : k = l) (α : K.closed k) :
    cast (congrArg (fun j => K.Cohomology j) h) (K.classOf k α) =
      K.classOf l (cast (congrArg (fun j => ↥(K.closed j)) h) α) := by
  subst l
  rfl

private theorem cohomWedge_assoc (k l m : ℕ)
    (x : K.Cohomology k) (y : K.Cohomology l) (z : K.Cohomology m) :
    cast (congrArg K.Cohomology (Nat.add_assoc k l m))
      (cohomWedge K (k+l) m (cohomWedge K k l x y) z) =
        cohomWedge K k (l+m) x (cohomWedge K l m y z) := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro α
  refine Submodule.Quotient.induction_on _ y ?_
  intro β
  refine Submodule.Quotient.induction_on _ z ?_
  intro γ
  change cast _ (K.classOf _ (closedWedge K (closedWedge K α β) γ)) =
    K.classOf _ (closedWedge K α (closedWedge K β γ))
  rw [cast_class K (Nat.add_assoc k l m)]
  apply congrArg (K.classOf _)
  apply closed_ext K
  funext p
  apply Subtype.ext
  rw [closed_cast_coe K (Nat.add_assoc k l m)]
  exact SmoothManifolds.ExteriorAlgebraResults.wedge_assoc (TangentSpace S p) k l m _ _ _

private theorem cohomWedge_comm (k l : ℕ) (x : K.Cohomology k) (y : K.Cohomology l) :
    cohomWedge K k l x y = (-1 : ℝ)^(k*l) •
      cast (congrArg K.Cohomology (Nat.add_comm l k)) (cohomWedge K l k y x) := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro α
  refine Submodule.Quotient.induction_on _ y ?_
  intro β
  change K.classOf _ (closedWedge K α β) =
    (-1 : ℝ)^(k*l) • cast _ (K.classOf _ (closedWedge K β α))
  rw [cast_class K (Nat.add_comm l k), ← map_smul]
  exact congrArg (K.classOf (k+l)) (closedWedge_comm K α β)

private theorem scalar_const_smooth :
    SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val (fun _ => 1) :=
  fun p => scalar_const _ _ 1 p

private def closedOne : K.closed 0 :=
  ⟨⟨SmoothManifolds.FormPullbackData.scalarField S (fun _ => 1), by
      apply (K.mem_forms _ _).mpr
      apply (Geo06.DifferentialForms.scalar_smooth C (B 0) _).mpr
      have h : Specs.Geo06.DifferentialForms.scalarEquivValue S
          (SmoothManifolds.FormPullbackData.scalarField S (fun _ => 1)) = fun _ => 1 := by
        funext p
        exact (exteriorPower.zeroEquiv ℝ (CotangentFiber S p)).apply_symm_apply 1
      rw [h]
      exact scalar_const_smooth⟩, by
    apply Subtype.ext
    funext p
    change K.D 0 (SmoothManifolds.FormPullbackData.scalarField S (fun _ => 1)) p = 0
    rw [K.axioms.function_rule _ scalar_const_smooth]
    have hd : dFunction S (fun _ => 1) scalar_const_smooth p = 0 := by
      ext v
      change v.val (functionGerm S (fun _ => 1) scalar_const_smooth p) = 0
      have h : functionGerm S (fun _ => 1) scalar_const_smooth p =
          algebraMap ℝ (SmoothGerm S p) 1 := by
        apply Subtype.ext
        rfl
      rw [h]
      exact Geo06.TangentDerivations.derivation_kills_constants _ v 1
    rw [hd, map_zero]⟩

private theorem scalar_one_coe (p : M) :
    (SmoothManifolds.FormPullbackData.scalarField S (fun _ => 1) p :
      ExteriorAlgebra ℝ (CotangentFiber S p)) = 1 := by
  have he : SmoothManifolds.FormPullbackData.scalarField S (fun _ => 1) p =
      exteriorPower.ιMulti ℝ 0 Fin.elim0 := by
    apply (exteriorPower.zeroEquiv ℝ (CotangentFiber S p)).injective
    simp [SmoothManifolds.FormPullbackData.scalarField]
  rw [he]
  exact ExteriorAlgebra.ιMulti_zero_apply _

private theorem cohomWedge_one_mul (k : ℕ) (x : K.Cohomology k) :
    cast (congrArg K.Cohomology (Nat.zero_add k))
      (cohomWedge K 0 k (K.classOf 0 (closedOne K)) x) = x := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro α
  change cast _ (K.classOf _ (closedWedge K (closedOne K) α)) = K.classOf k α
  rw [cast_class K (Nat.zero_add k)]
  apply congrArg (K.classOf k)
  apply closed_ext K
  funext p
  apply Subtype.ext
  rw [closed_cast_coe K (Nat.zero_add k)]
  change (SmoothManifolds.FormPullbackData.scalarField S (fun _ => 1) p :
    ExteriorAlgebra ℝ (CotangentFiber S p)) * (α.val.val p).val = (α.val.val p).val
  rw [scalar_one_coe, one_mul]

private theorem cohomWedge_mul_one (k : ℕ) (x : K.Cohomology k) :
    cohomWedge K k 0 x (K.classOf 0 (closedOne K)) = x := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro α
  change K.classOf k (closedWedge K α (closedOne K)) = K.classOf k α
  apply congrArg (K.classOf k)
  apply closed_ext K
  funext p
  apply Subtype.ext
  change (α.val.val p).val * (SmoothManifolds.FormPullbackData.scalarField S (fun _ => 1) p :
    ExteriorAlgebra ℝ (CotangentFiber S p)) = (α.val.val p).val
  rw [scalar_one_coe, mul_one]

private instance negative_component (j : ℕ) : Subsingleton (cohomologyTerm K (.negSucc j)) :=
  inferInstanceAs (Subsingleton (ULift.{u} (Fin 0) → ℝ))

private def mulZ : ∀ i j : ℤ,
    cohomologyTerm K i →ₗ[ℝ] cohomologyTerm K j →ₗ[ℝ] cohomologyTerm K (i+j)
  | .ofNat k, .ofNat l => cohomWedge K k l
  | .ofNat _, .negSucc _ => 0
  | .negSucc _, _ => 0

private theorem transport_nat {k l : ℕ} (h : k = l) (x : K.Cohomology k) :
    cast (congrArg (fun j => ↥(cohomologyTerm K j)) (congrArg Int.ofNat h)) x =
      cast (congrArg K.Cohomology h) x := by
  subst l
  rfl

@[local simp] private theorem transport_zero {i j : ℤ} (h : i = j) :
    cast (congrArg (fun d => ↥(cohomologyTerm K d)) h) (0 : cohomologyTerm K i) = 0 := by
  subst j
  rfl

private theorem mulZ_assoc (i j k : ℤ)
    (x : cohomologyTerm K i) (y : cohomologyTerm K j) (z : cohomologyTerm K k) :
    cast (congrArg (fun d => ↥(cohomologyTerm K d)) (add_assoc i j k))
      (mulZ K (i+j) k (mulZ K i j x y) z) = mulZ K i (j+k) x (mulZ K j k y z) := by
  by_cases hx : x = 0
  · simp only [hx, map_zero, LinearMap.zero_apply]
    exact transport_zero K (add_assoc i j k)
  by_cases hy : y = 0
  · simp only [hy, map_zero, LinearMap.zero_apply]
    exact transport_zero K (add_assoc i j k)
  by_cases hz : z = 0
  · simp only [hz, map_zero]
    exact transport_zero K (add_assoc i j k)
  cases i with
  | negSucc i => exact (hx (Subsingleton.elim _ _)).elim
  | ofNat i =>
    cases j with
    | negSucc j => exact (hy (Subsingleton.elim _ _)).elim
    | ofNat j =>
      cases k with
      | negSucc k => exact (hz (Subsingleton.elim _ _)).elim
      | ofNat k =>
        exact (transport_nat K (Nat.add_assoc i j k) _).trans (cohomWedge_assoc K i j k x y z)

private theorem mulZ_comm (i j : ℤ) (x : cohomologyTerm K i) (y : cohomologyTerm K j) :
    mulZ K i j x y = (-1 : ℝ)^(i*j) •
      cast (congrArg (fun d => ↥(cohomologyTerm K d)) (add_comm j i)) (mulZ K j i y x) := by
  by_cases hx : x = 0
  · simp only [hx, map_zero, LinearMap.zero_apply]
    rw [transport_zero K (add_comm j i), smul_zero]
  by_cases hy : y = 0
  · simp only [hy, map_zero, LinearMap.zero_apply]
    rw [transport_zero K (add_comm j i), smul_zero]
  cases i with
  | negSucc i => exact (hx (Subsingleton.elim _ _)).elim
  | ofNat i =>
    cases j with
    | negSucc j => exact (hy (Subsingleton.elim _ _)).elim
    | ofNat j =>
      change cohomWedge K i j x y = (-1 : ℝ)^((i*j : ℕ) : ℤ) •
        cast (congrArg (fun d => ↥(cohomologyTerm K d)) (congrArg Int.ofNat (Nat.add_comm j i)))
          (cohomWedge K j i y x)
      rw [zpow_natCast, transport_nat K (Nat.add_comm j i)]
      exact cohomWedge_comm K i j x y

theorem algebra_exists : algebra_existsType.{u} := by
  intro n a M _ S C B K
  refine ⟨{
    mul := mulZ K
    one := K.classOf 0 (closedOne K) }, {
    wedge_class := fun _ _ α β => ⟨closedWedge K α β, rfl, rfl⟩
    unit_class := ⟨closedOne K, rfl, rfl⟩
    assoc := mulZ_assoc K
    comm := mulZ_comm K
    one_mul := ?_
    mul_one := ?_ }⟩
  · intro i x
    cases i with
    | ofNat k =>
      exact (transport_nat K (Nat.zero_add k) _).trans (cohomWedge_one_mul K k x)
    | negSucc j => exact Subsingleton.elim _ _
  · intro i x
    cases i with
    | ofNat k => exact cohomWedge_mul_one K k x
    | negSucc j => exact Subsingleton.elim _ _

theorem manifold_algebra_exists : manifold_algebra_existsType.{u} := by
  intro n a M _ S
  obtain ⟨C, B, ⟨K⟩⟩ := Geo06.DeRhamComplex.manifold_calculus_exists S
  obtain ⟨P, hP⟩ := algebra_exists K.val
  exact ⟨C, B, K, P, hP⟩

end Manifold

section Maps

variable {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}
  {C : CotangentBundle S} {A : CotangentBundle T} {B : ∀ k, FormBundle C k}
  {E : ∀ k, FormBundle A k} {K : Calculus C B} {J : Calculus A E}
  {f : M → N} {hf : IsSmoothMap S T f}

private theorem closed_pullback_field (F : Pullback K J f hf) (k : ℕ) (ω : J.closed k) :
    (Pullback.closed F k ω).val.val = Specs.Geo06.FormPullback.smoothPullbackValue S T f hf ω.val.val :=
  F.forms_apply k ω.val

private theorem pullback_classZ (F : Pullback K J f hf) (k : ℕ) (ω : J.closed k) :
    (Pullback.cohomologyZValue F (.ofNat k)).hom (J.classOf k ω) =
      K.classOf k (Pullback.closed F k ω) := rfl

private theorem closed_pullback_wedge (F : Pullback K J f hf)
    (k l : ℕ) (α : J.closed k) (β : J.closed l) :
    Pullback.closed F (k+l) (closedWedge J α β) =
      closedWedge K (Pullback.closed F k α) (Pullback.closed F l β) := by
  apply closed_ext K
  refine (closed_pullback_field F (k+l) (closedWedge J α β)).trans ?_
  have hw := @Geo06.FormPullback.pullback_wedge.{u} n m a b M N _ _ S T f
    (differentialValue S T f hf) k l α.val.val β.val.val
  exact hw.trans (congrArg₂
    (fun (x : Field S k) (y : Field S l) => fieldWedge x y)
    (closed_pullback_field F k α).symm (closed_pullback_field F l β).symm)

theorem pullback_product : pullback_productType.{u} := by
  intro n m a b M N _ _ S T C A B E K J P R f hf F hPalg hRalg
  constructor
  · obtain ⟨ε, hε, hP⟩ := hPalg.unit_class
    obtain ⟨η, hη, hR⟩ := hRalg.unit_class
    change (Pullback.cohomologyZValue F (.ofNat 0)).hom R.one = P.one
    rw [hR, hP, pullback_classZ F 0 η]
    apply congrArg (K.classOf 0)
    apply closed_ext K
    rw [closed_pullback_field F 0 η, hη, hε]
    exact Geo06.FormPullback.pullback_zero S T f (differentialValue S T f hf) (fun _ => 1)
  · intro i j x y
    cases i with
    | negSucc k =>
      have hx : x = 0 := Subsingleton.elim _ _
      simp only [hx, map_zero, LinearMap.zero_apply]
    | ofNat k =>
      cases j with
      | negSucc l =>
        have hy : y = 0 := Subsingleton.elim _ _
        simp only [hy, map_zero]
      | ofNat l =>
        refine Submodule.Quotient.induction_on (J.boundaries k) x ?_
        intro α
        refine Submodule.Quotient.induction_on (J.boundaries l) y ?_
        intro β
        change (Pullback.cohomologyZValue F (.ofNat (k+l))).hom
            (R.mul (.ofNat k) (.ofNat l) (J.classOf k α) (J.classOf l β)) =
          P.mul (.ofNat k) (.ofNat l)
            (K.classOf k (Pullback.closed F k α)) (K.classOf l (Pullback.closed F l β))
        refine (congrArg (Pullback.cohomologyZValue F (.ofNat (k+l))).hom
          (mul_class J hRalg k l α β)).trans ?_
        exact (congrArg (K.classOf (k+l)) (closed_pullback_wedge F k l α β)).trans
          (mul_class K hPalg k l (Pullback.closed F k α) (Pullback.closed F l β)).symm

end Maps

theorem pullback_id : pullback_idType.{u} := by
  intro n a M _ S C B K hf F i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  cases i with
  | negSucc j => exact Subsingleton.elim _ _
  | ofNat k =>
    refine Submodule.Quotient.induction_on (K.boundaries k) x ?_
    intro α
    change (Pullback.cohomologyZValue F (.ofNat k)).hom (K.classOf k α) = K.classOf k α
    rw [pullback_classZ]
    apply congrArg (K.classOf k)
    apply closed_ext K
    rw [closed_pullback_field]
    exact Geo06.FormPullback.pullback_id S (differentialValue S S id hf)
      (Geo06.TangentDifferential.differential_spec S S id hf) k α.val.val

theorem pullback_comp : pullback_compType.{u} := by
  intro n m r a b c M N Q _ _ _ S T U C A V B E W K J L f g hf hg hgf F G H i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  cases i with
  | negSucc j => exact Subsingleton.elim _ _
  | ofNat k =>
    refine Submodule.Quotient.induction_on (L.boundaries k) x ?_
    intro α
    change K.classOf k (Pullback.closed H k α) =
      K.classOf k (Pullback.closed F k (Pullback.closed G k α))
    apply congrArg (K.classOf k)
    apply closed_ext K
    refine (closed_pullback_field H k α).trans ?_
    refine Eq.trans ?_ (closed_pullback_field F k (Pullback.closed G k α)).symm
    have hcomp := @Geo06.FormPullback.pullback_comp.{u} n m r a b c M N Q _ _ _ S T U f g hf hg
      (@differentialValue n m a b M N _ _ S T f hf)
      (@differentialValue m r b c N Q _ _ T U g hg)
      (@differentialValue n r a c M Q _ _ S U (g ∘ f) hgf)
      (@Geo06.TangentDifferential.differential_spec n m a b M N _ _ S T f hf)
      (@Geo06.TangentDifferential.differential_spec m r b c N Q _ _ T U g hg)
      (@Geo06.TangentDifferential.differential_spec n r a c M Q _ _ S U (g ∘ f) hgf) k α.val.val
    exact hcomp.trans (congrArg
      (fun ω : Field T k => Specs.Geo06.FormPullback.smoothPullbackValue S T f hf ω)
      (closed_pullback_field G k α).symm)


end Geo06.DeRhamAlgebra
