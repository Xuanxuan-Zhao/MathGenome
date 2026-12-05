import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamHomotopyInvariance
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryTargetSmoothing
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormHomotopyOperator
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.HomotopyInvariance
import Batteries.Tactic.OpenPrivate

/-! Continuously homotopic smooth maps induce equal maps on the ordinary
de Rham quotient, including for manifolds with boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Geo06.DeRhamHomotopyInvariance

open SmoothManifolds (ModelKind manifoldContDiff_id)
open SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleOperationsData
  SmoothManifolds.ExteriorData SmoothManifolds.DeRhamData
  SmoothManifolds.HomotopyData SmoothManifolds.InteriorHomotopyData
open Specs.Geo06.DeRhamComplex Specs.Geo06.DeRhamHomotopyInvariance

open private smooth_cylinder constant_smooth constant_differential constant_pullback_zero from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.HomotopyInvariance

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

section Maps

variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}
  {C : CotangentBundle S} {A : CotangentBundle T}
  {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}

private theorem pullback_field_congr {K : Calculus C B} {J : Calculus A E}
    {f g : M → N} {hf : IsSmoothMap S T f} {hg : IsSmoothMap S T g}
    (P : Pullback K J f hf) (Q : Pullback K J g hg) (e : f = g) (k : ℕ)
    (ω : J.forms k) : (P.forms k ω).val = (Q.forms k ω).val := by
  subst g
  rw [P.forms_apply, Q.forms_apply]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem smooth_homotopy_invariance
    (K : CanonicalCalculus C B) (J : CanonicalCalculus A E)
    {f₀ f₁ : M → N} {hf₀ : IsSmoothMap S T f₀} {hf₁ : IsSmoothMap S T f₁}
    (P₀ : Pullback K.val J.val f₀ hf₀) (P₁ : Pullback K.val J.val f₁ hf₁)
    {H : HomotopyTime × M → N}
    (hH : SmoothHomotopy S.smoothStructure.val T.smoothStructure.val H)
    (h₀ : ∀ p, H (timeZero, p) = f₀ p) (h₁ : ∀ p, H (timeOne, p) = f₁ p)
    (k : ℕ) : P₀.cohomologyValue k = P₁.cohomologyValue k := by
  obtain ⟨op⟩ := Geo06.FormHomotopyOperator.homotopy_operator_of_calculi K J
    (fun z => H (z.2, z.1)) (smooth_cylinder S T hH)
  have hα₀ (j : ℕ) (ω : J.val.forms j) :
      alpha op.differential ω.val initialTime = (P₀.forms j ω).val :=
    (op.alpha_eq_pullback j ω initialTime).trans
      (pullback_field_congr (op.pullback initialTime) P₀ (funext h₀) j ω)
  have hα₁ (j : ℕ) (ω : J.val.forms j) :
      alpha op.differential ω.val finalTime = (P₁.forms j ω).val :=
    (op.alpha_eq_pullback j ω finalTime).trans
      (pullback_field_congr (op.pullback finalTime) P₁ (funext h₁) j ω)
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro ω
  change P₀.cohomologyValue k (J.val.classOf k ω) = P₁.cohomologyValue k (J.val.classOf k ω)
  rw [Geo06.DeRhamComplex.pullback_class P₀, Geo06.DeRhamComplex.pullback_class P₁]
  cases k with
  | zero =>
    have hd : J.val.d 0 ω.val = 0 := ω.property
    have h := op.chain.2 ω.val
    rw [hd, map_zero, Submodule.coe_zero, hα₁, hα₀] at h
    exact congrArg (K.val.classOf 0) (Subtype.ext (Subtype.ext (sub_eq_zero.mp h.symm).symm))
  | succ k =>
    have hd : J.val.d (k+1) ω.val = 0 := ω.property
    have h : (K.val.d k (op.integrate k ω.val)).val =
        alpha op.differential ω.val.val finalTime - alpha op.differential ω.val.val initialTime := by
      simpa only [hd, map_zero, Submodule.coe_zero, add_zero] using op.chain.1 k ω.val
    have hExact : (P₁.closed (k+1) ω - P₀.closed (k+1) ω).val ∈ K.val.exact (k+1) :=
      ⟨op.integrate k ω.val, Subtype.ext (h.trans
        (congrArg₂ (fun x y : Field S (k+1) => x - y) (hα₁ (k+1) ω.val) (hα₀ (k+1) ω.val)))⟩
    have hz := (Geo06.DeRhamComplex.class_zero_iff_exact K.val (k+1)
      (P₁.closed (k+1) ω - P₀.closed (k+1) ω)).mpr hExact
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm

private theorem homotopy_invariance_nat
    (K : CanonicalCalculus C B) (J : CanonicalCalculus A E)
    {f₀ f₁ : M → N} {hf₀ : IsSmoothMap S T f₀} {hf₁ : IsSmoothMap S T f₁}
    (P₀ : Pullback K.val J.val f₀ hf₀) (P₁ : Pullback K.val J.val f₁ hf₁)
    (h : ∃ H : HomotopyTime × M → N, Continuous H ∧
      (∀ p, H (timeZero, p) = f₀ p) ∧ (∀ p, H (timeOne, p) = f₁ p))
    (k : ℕ) : P₀.cohomologyValue k = P₁.cohomologyValue k := by
  obtain ⟨H, hH, h₀, h₁⟩ :=
    Geo06.BoundaryTargetSmoothing.continuous_homotopy_smoothing S T f₀ f₁ hf₀ hf₁ h
  exact smooth_homotopy_invariance K J P₀ P₁ hH h₀ h₁ k

end Maps

theorem homotopy_invariance : homotopy_invarianceType.{u} := by
  intro n m a b M N _ _ S T C A B E K J f₀ f₁ hf₀ hf₁ h P₀ P₁ i
  cases i with
  | negSucc j => rfl
  | ofNat k =>
    exact congrArg ModuleCat.ofHom (homotopy_invariance_nat K J P₀ P₁ h k)

section Contraction

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}

private theorem identity_pullback_class (K : CanonicalCalculus C B) (hf : IsSmoothMap S S id)
    (P : Pullback K.val K.val id hf) (k : ℕ) (ω : K.val.closed k) :
    P.cohomologyValue k (K.val.classOf k ω) = K.val.classOf k ω := by
  rw [Geo06.DeRhamComplex.pullback_class]
  apply congrArg (K.val.classOf k)
  apply Subtype.ext
  apply Subtype.ext
  change (P.forms k ω.val).val = ω.val.val
  rw [P.forms_apply]
  unfold Specs.Geo06.FormPullback.smoothPullbackValue
  have hD : Specs.Geo06.TangentDifferential.differentialValue S S id hf =
      (fun p => (LinearMap.id : TangentSpace S p →ₗ[ℝ] TangentSpace S p)) := by
    funext p
    obtain ⟨_, h⟩ := Geo06.TangentDifferential.differential_id_eq S p
    exact h
  rw [hD]
  exact Geo06.FormPullback.pullback_id S _ (Geo06.TangentDifferential.differential_id S)
    k ω.val.val

private theorem constant_pullback_class (K : CanonicalCalculus C B) (q : M)
    (hf : IsSmoothMap S S (fun _ => q)) (P : Pullback K.val K.val (fun _ => q) hf)
    (k : ℕ) (ω : K.val.closed (k+1)) :
    P.cohomologyValue (k+1) (K.val.classOf (k+1) ω) = 0 := by
  rw [Geo06.DeRhamComplex.pullback_class, ← map_zero (K.val.classOf (k+1))]
  apply congrArg (K.val.classOf (k+1))
  apply Subtype.ext
  apply Subtype.ext
  change (P.forms (k+1) ω.val).val = 0
  rw [P.forms_apply]
  unfold Specs.Geo06.FormPullback.smoothPullbackValue
  have hD : Specs.Geo06.TangentDifferential.differentialValue S S (fun _ => q) hf =
      (fun p => (0 : TangentSpace S p →ₗ[ℝ] TangentSpace S q)) := by
    funext p
    obtain ⟨L, _, hL⟩ := Geo06.TangentDifferential.differential_exists S S (fun _ => q) hf p
    exact (hL _ (Geo06.TangentDifferential.differential_spec S S (fun _ => q) hf p)).trans
      (hL _ (constant_differential S q p)).symm
  rw [hD]
  exact constant_pullback_zero S C q k ω.val.val

end Contraction

theorem contractible_vanishing : contractible_vanishingType.{u} := by
  intro n a M _ _ _ S C B K k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨q, ⟨H⟩⟩ := id_nullhomotopic M
  have hid : IsSmoothMap S S id :=
    manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1
  let P := Geo06.DeRhamComplex.pullback K K id hid
  let Q := Geo06.DeRhamComplex.pullback K K (fun _ => q) (constant_smooth S q)
  have hEq := homotopy_invariance_nat K K P Q
    ⟨H, H.continuous_toFun, H.map_zero_left, H.map_one_left⟩ (k+1)
  have hz (x : K.val.Cohomology (k+1)) : x = 0 := by
    refine Submodule.Quotient.induction_on _ x ?_
    intro ω
    change K.val.classOf (k+1) ω = 0
    rw [← identity_pullback_class K hid P, hEq]
    exact constant_pullback_class K q (constant_smooth S q) Q k ω
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem closed_zero_form_locally_constant : closed_zero_form_locally_constantType.{u} := by
  intro n a M _ S C B K ω
  obtain ⟨e, he⟩ := SmoothManifolds.DeRhamResults.h0_locally_constant K.val
  exact funext (he ω) ▸ (e (K.val.classOf 0 ω)).isLocallyConstant

end Geo06.DeRhamHomotopyInvariance
