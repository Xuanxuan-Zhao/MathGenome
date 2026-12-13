import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitAverage
import MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Invariants.CanonicalProjection
import Mathlib.LinearAlgebra.TensorProduct.Lift

open LinearAlgebraicGroups RationalRepresentations RepTheorySurvey.Invariants.Specs
open RepTheorySurvey.Invariants.RationalRepresentation
open GeoVolumeTwo.GIT Coalgebra
open _root_.TensorProduct
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.GitAverage

variable {k V W : Type u} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {H : HopfAlgebraCategory k}

private def right (h : H →ₗ[k] k) (V : Type u) [AddCommGroup V] [Module k V] :
    V ⊗[k] H →ₗ[k] V := (TensorProduct.rid k V).toLinearMap ∘ₗ h.lTensor V

private def left (φ : V →ₗ[k] k) (W : Type u) [AddCommGroup W] [Module k W] :
    V ⊗[k] W →ₗ[k] W := (TensorProduct.lid k W).toLinearMap ∘ₗ φ.rTensor W

@[simp] private lemma rt (h : H →ₗ[k] k) (x : V) (a : H) :
    right (H := H) h V (x ⊗ₜ[k] a) = h a • x := by simp [right]

@[simp] private lemma lt' (φ : V →ₗ[k] k) (x : V) (a : W) :
    left φ W (x ⊗ₜ[k] a) = φ x • a := by simp [left]

private structure Integral (H : HopfAlgebraCategory k) (h : H →ₗ[k] k) : Prop where
  norm : h 1 = 1
  r : ∀ x : H, right (H := H) h H (comul x) = h x • (1 : H)
  l : ∀ x : H, left h H (comul x) = h x • (1 : H)

variable (h : H →ₗ[k] k)
private lemma commute (f : V →ₗ[k] W) (t : V ⊗[k] H) :
    right (H := H) h W (f.rTensor H t) = f (right (H := H) h V t) := by
  induction t using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ a b => simp only [map_add, a, b]

private lemma natural (ρ : RightComodule k H V) (σ : RightComodule k H W)
    (f : V →ₗ[k] W) (hf : isComoduleMap ρ σ f) (x : V) :
    average σ h (f x) = f (average ρ h x) := by
  have e : f.rTensor H (ρ.coaction x) = σ.coaction (f x) := DFunLike.congr_fun hf x
  change right (H := H) h W (σ.coaction (f x)) = _
  rw [← e, commute]
  rfl

private lemma proj (I : Integral H h) (ρ : RightComodule k H V) (x : V) :
    ρ.coaction (average ρ h x) = average ρ h x ⊗ₜ[k] (1 : H) ∧
    (average ρ h).rTensor H (ρ.coaction x) = average ρ h x ⊗ₜ[k] (1 : H) := by
  have e := ρ.coassoc x
  constructor
  · change ρ.coaction (right (H := H) h V (ρ.coaction x)) =
      right (H := H) h V (ρ.coaction x) ⊗ₜ[k] (1 : H)
    rw [← commute, ← (TensorProduct.assoc k V H H).symm_apply_apply (ρ.coaction.rTensor H _), e]
    generalize ρ.coaction x = t
    induction t using TensorProduct.inductionOn with
    | add _ _ a b => simp only [map_add, a, b, add_tmul]
    | tmul v a =>
      rw [LinearMap.lTensor_tmul, rt, smul_tmul]
      have aux (s : H ⊗[k] H) :
          right (H := H) h (V ⊗[k] H) ((TensorProduct.assoc k V H H).symm (v ⊗ₜ[k] s)) =
            v ⊗ₜ[k] right (H := H) h H s := by
        induction s using TensorProduct.inductionOn with
        | tmul => simp [tmul_smul]
        | add _ _ c d => simp only [tmul_add, map_add, c, d]
      rw [aux, I.r, tmul_smul]
  · have aux (t : V ⊗[k] H) :
        (average ρ h).rTensor H t = (left h H).lTensor V
          (TensorProduct.assoc k V H H (ρ.coaction.rTensor H t)) := by
      induction t using TensorProduct.inductionOn with
      | add _ _ a b => simp only [map_add, a, b]
      | tmul v a =>
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
        change right (H := H) h V (ρ.coaction v) ⊗ₜ[k] a = _
        generalize ρ.coaction v = s
        induction s using TensorProduct.inductionOn with
        | tmul => simp [tmul_smul, smul_tmul]
        | add _ _ c d => simp only [add_tmul, map_add, c, d]
    rw [aux, e]
    change _ = right (H := H) h V (ρ.coaction x) ⊗ₜ[k] (1 : H)
    generalize ρ.coaction x = t
    induction t using TensorProduct.inductionOn with
    | add _ _ a b => simp only [map_add, a, b, add_tmul]
    | tmul => simp [I.l, tmul_smul, smul_tmul]

private lemma retract (I : Integral H h) (ρ : RightComodule k H V) (x : V)
    (hx : x ∈ invariants H ρ) : average ρ h x = x := by
  have e : ρ.coaction x = x ⊗ₜ[k] (1 : H) := sub_eq_zero.mp hx
  change right (H := H) h V (ρ.coaction x) = x
  rw [e, rt, I.norm, one_smul]

private lemma averaging (I : Integral H h) : Averaging H h := by
  refine ⟨I.norm, I.r, fun ρ x => sub_eq_zero.mpr (proj h I ρ x).1,
    fun ρ => retract h I ρ, fun ρ σ => natural h ρ σ, ?_, ?_⟩
  · intro V _ _ ρ S hS x hx
    obtain ⟨t, ht⟩ := hS ⟨x, hx⟩
    change S.subtype.rTensor H t = ρ.coaction x at ht
    change right (H := H) h V (ρ.coaction x) ∈ S
    rw [← ht, commute]
    exact Subtype.property _
  intro A _ _ ρ
  let σ := rationalToRightComodule ρ
  let B := rationalFixedSubalgebra ρ
  let P := (average σ h).codRestrict B.toSubmodule
    (fun x => sub_eq_zero.mpr (proj h I σ x).1)
  refine ⟨P, ⟨?_, ?_, fun a => Subtype.ext (retract h I σ a a.property)⟩, fun _ => rfl⟩
  · apply LinearMap.ext
    intro x
    change P.rTensor H (σ.coaction x) = P x ⊗ₜ[k] (1 : H)
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := H) B.toSubmodule.subtype
      B.toSubmodule.subtype_injective
    rw [LinearMap.rTensor_tmul, ← LinearMap.rTensor_comp_apply]
    exact (proj h I σ x).2
  · intro a x
    let f : A →ₗ[k] A := Algebra.lmul k A (a : A)
    apply Subtype.ext
    apply natural h σ σ f _ x
    apply LinearMap.ext
    intro y
    change f.rTensor H (ρ.coaction y) = ρ.coaction ((a : A) * y)
    rw [map_mul, show ρ.coaction (a : A) = (a : A) ⊗ₜ[k] (1 : H) from sub_eq_zero.mp a.property]
    generalize ρ.coaction y = t
    induction t using TensorProduct.inductionOn with
    | tmul =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | add _ _ c d => rw [map_add, mul_add, c, d]

section Extension
variable (K : Type u) [Field K] [Algebra k K]
local notation "E" => K ⊗[k] H

private lemma extendIdentity (D : H ⊗[k] H →ₗ[k] H)
    (D' : (E) ⊗[K] (E) →ₗ[K] (E)) (t : (E) →ₗ[K] K)
    (base : ∀ x, D (comul x) = h x • (1 : H))
    (compat : ∀ x y : H, D' (((1 : K) ⊗ₜ[k] x) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] y)) =
      (1 : K) ⊗ₜ[k] D (x ⊗ₜ[k] y))
    (ht : ∀ x : H, t ((1 : K) ⊗ₜ[k] x) = algebraMap k K (h x)) (z : E) :
    D' (comul (R := K) z) = t z • (1 : E) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add, map_add, a, b, map_add, add_smul]
  | tmul a x =>
    have e : D' (comul (R := K) ((1 : K) ⊗ₜ[k] x)) = t ((1 : K) ⊗ₜ[k] x) • (1 : E) := by
      have aux (s : H ⊗[k] H) :
          D' (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k K k K K K H H
            (((1 : K) ⊗ₜ[K] (1 : K)) ⊗ₜ[k] s)) = (1 : K) ⊗ₜ[k] D s := by
        induction s using TensorProduct.inductionOn with
        | tmul x y => exact compat x y
        | add _ _ c d => simp only [tmul_add, map_add, c, d]
      rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        aux, base, ht, Algebra.TensorProduct.one_def, tmul_smul, IsScalarTower.algebraMap_smul]
    rw [show a ⊗ₜ[k] x = a • ((1 : K) ⊗ₜ[k] x) by
          rw [smul_tmul', smul_eq_mul, mul_one],
        map_smul, map_smul, e, map_smul, smul_assoc]

private lemma universal (I : Integral H h) : UniversalAveraging H h := by
  refine ⟨averaging h I, ?_⟩
  intro K _ _
  let t : K ⊗[k] H →ₗ[K] K := ((Algebra.linearMap k K).comp h).liftBaseChange K
  have ht (x : H) : t ((1 : K) ⊗ₜ[k] x) = algebraMap k K (h x) := by simp [t]
  refine ⟨t, averaging (H := scalarExtension H K) t ?_, fun a x => ?_⟩
  · constructor
    · change t (1 : K ⊗[k] H) = 1
      rw [Algebra.TensorProduct.one_def, ht, I.norm, map_one]
    · apply extendIdentity h K (right (H := H) h H)
        (right (H := scalarExtension H K) t (K ⊗[k] H)) t I.r _ ht
      intro x y
      rw [rt, rt, ht, tmul_smul, IsScalarTower.algebraMap_smul]
    · apply extendIdentity h K (left h H) (left t (K ⊗[k] H)) t I.l _ ht
      intro x y
      rw [lt', lt', ht, tmul_smul, IsScalarTower.algebraMap_smul]
  · simp [t, mul_comm]
end Extension

open MonoidAlgebra LinearAlgebraicGroups.Specs.DiagonalizableGroups in
theorem torus : Specs.GeoVolumeTwo.GitAverage.torus.{u} := by
  classical
  intro k M _ _
  let H := groupAlgebra k M
  let h := (basis M k).coord 1
  apply universal
  have hn : h (1 : MonoidAlgebra k M) = 1 := by
    rw [MonoidAlgebra.one_def, ← basis_apply]
    simp only [h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have aux (D : MonoidAlgebra k M ⊗[k] MonoidAlgebra k M →ₗ[k] MonoidAlgebra k M)
      (hd : ∀ x, D (x ⊗ₜ[k] x) = h x • x) :
      ∀ x, D (comul x) = h x • (1 : MonoidAlgebra k M) := by
    suffices e : D.comp comul = h.smulRight (1 : MonoidAlgebra k M) from
      fun x => DFunLike.congr_fun e x
    apply (basis M k).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.smulRight_apply, basis_apply,
      (isGroupLikeElem_single_one (R := k) (A := k) i).comul_eq_tmul_self, hd]
    by_cases hi : i = 1
    · rw [hi, ← MonoidAlgebra.one_def]
    · simp [h, ← basis_apply, Ne.symm hi]
  exact ⟨hn, aux (right (H := H) h H) (fun x => rt (H := H) h x x),
    aux (left h H) (fun x => lt' h x x)⟩

private lemma regularMap (φ : H →ₗ[k] k) :
    isComoduleMap (RightComodule.regular (k := k) (C := H)) RightComodule.regular
      ((left φ H).comp comul) := by
  apply LinearMap.ext
  intro x
  change ((left φ H).comp comul).rTensor H (comul x) = comul (left φ H (comul x))
  rw [LinearMap.rTensor_comp_apply]
  have aux (s : (H ⊗[k] H) ⊗[k] H) :
      (left φ H).rTensor H s = left φ (H ⊗[k] H) (TensorProduct.assoc k H H H s) := by
    induction s using TensorProduct.inductionOn with
    | add _ _ c d => simp only [map_add, c, d]
    | tmul t z =>
      induction t using TensorProduct.inductionOn with
      | tmul => simp [smul_tmul]
      | add _ _ c d => simp only [map_add, add_tmul, c, d]
  rw [aux, Coalgebra.coassoc_apply]
  generalize comul (R := k) x = t
  induction t using TensorProduct.inductionOn with
  | add _ _ c d => simp only [map_add, c, d]
  | tmul => simp

theorem reductive : Specs.GeoVolumeTwo.GitAverage.reductive.{u} := by
  intro k _ H red
  let ρ := RightComodule.regular (k := k) (C := H)
  obtain ⟨P, hp, -⟩ := canonicalProjection red ρ
  let ε : H →ₗ[k] k := counit
  let F := ε.comp (invariants H ρ).subtype
  let h := F.comp P
  have hu : (1 : H) ∈ invariants H ρ := by
    apply sub_eq_zero.mpr
    change comul (R := k) (1 : H) = (1 : H) ⊗ₜ[k] (1 : H)
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  have hn : h 1 = 1 := by
    have e : P 1 = ⟨1, hu⟩ := hp.2.1 ⟨1, hu⟩
    change F (P 1) = 1
    rw [e]
    exact Bialgebra.counit_one
  have val (x : H) : (P x : H) = h x • (1 : H) := by
    have e : comul (R := k) (P x : H) = (P x : H) ⊗ₜ[k] (1 : H) :=
      sub_eq_zero.mp (P x).property
    have eq := congrArg (left ε H) e
    rw [lt'] at eq
    change TensorProduct.lid k H ((counit (R := k)).rTensor H (comul (P x : H))) = _ at eq
    rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at eq
    exact eq
  refine ⟨h, universal (H := H) h ⟨hn, ?_, ?_⟩⟩
  · intro x
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro φ
    rw [map_sub, sub_eq_zero]
    have swap (s : H ⊗[k] H) : φ (right (H := H) h H s) = h (left φ H s) := by
      induction s using TensorProduct.inductionOn with
      | tmul => simp [mul_comm]
      | add _ _ c d => simp only [map_add, c, d]
    have n := canonicalProjection_natural red ρ ρ P P hp hp
      ((left φ H).comp comul) (regularMap (H := H) φ) x
    rw [swap, map_smul]
    change ε (P (left φ H (comul x)) : H) = _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, val x, map_smul,
      Bialgebra.comul_one, Algebra.TensorProduct.one_def, map_smul, lt'] at n
    rw [n, map_smul, map_smul]
    simp [ε]
  · intro x
    have e : P.rTensor H (comul x) = P x ⊗ₜ[k] (1 : H) := DFunLike.congr_fun hp.1 x
    change TensorProduct.lid k H ((F.comp P).rTensor H (comul x)) = _
    rw [LinearMap.rTensor_comp_apply, e, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    rfl

end GeoVolumeTwo.GitAverage
