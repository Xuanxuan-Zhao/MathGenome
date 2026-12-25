import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_03_Dual
import Mathlib.LinearAlgebra.Dimension.DivisionRing

namespace JointGeometry.ProjectiveDual

open MulOpposite

@[inherit_doc ProjectiveDualSpec.RightDual]
abbrev RightDual := ProjectiveDualSpec.RightDual

@[inherit_doc ProjectiveDualSpec.RightBidual]
abbrev RightBidual := ProjectiveDualSpec.RightBidual

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]

@[inherit_doc ProjectiveDualSpec.dualBasis]
noncomputable abbrev dualBasis := @ProjectiveDualSpec.dualBasis

@[inherit_doc ProjectiveDualSpec.eval]
abbrev eval := @ProjectiveDualSpec.eval

@[inherit_doc ProjectiveDualSpec.annihilator]
abbrev annihilator := @ProjectiveDualSpec.annihilator

theorem dual_smul (a : D) (f : RightDual D V) (x : V) : (a • f) x = a * f x :=
  rfl

theorem bidual_smul (a : D) (g : RightBidual D V) (f : RightDual D V) :
    (op a • g) f = g f * a :=
  rfl

@[simp]
theorem eval_apply (x : V) (f : RightDual D V) : eval x f = f x :=
  rfl

@[simp]
theorem dualBasis_apply {ι : Type*} [Finite ι] (b : Module.Basis ι Dᵐᵒᵖ V) (i : ι) (x : V) :
    dualBasis b i x = unop (b.repr x i) := by
  classical
  let unopLinear : Dᵐᵒᵖ →ₗ[Dᵐᵒᵖ] D :=
    { toFun := unop
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : b.constr D (Pi.single i 1) = unopLinear.comp (b.coord i) := by
    apply b.ext
    intro j
    rw [Module.Basis.constr_basis]
    change (Pi.single i 1 : ι → D) j = unop (b.repr (b j) i)
    rw [b.repr_self]
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji, Ne.symm hji]
  change (Module.Basis.ofEquivFun (b.constr D).symm) i x = _
  rw [Module.Basis.coe_ofEquivFun]
  change b.constr D (Pi.single i 1) x = _
  rw [h]
  rfl

instance instFiniteDimensionalRightDual [FiniteDimensional Dᵐᵒᵖ V] :
    FiniteDimensional D (RightDual D V) :=
  Module.Finite.of_basis (dualBasis (Module.finBasis Dᵐᵒᵖ V))

theorem finrank_dual [FiniteDimensional Dᵐᵒᵖ V] :
    Module.finrank D (RightDual D V) = Module.finrank Dᵐᵒᵖ V := by
  rw [Module.finrank_eq_card_basis (dualBasis (Module.finBasis Dᵐᵒᵖ V)), Fintype.card_fin]

/-- Evaluation identifies a finite-dimensional right space with its bidual. -/
noncomputable def evalEquiv [FiniteDimensional Dᵐᵒᵖ V] : V ≃ₗ[Dᵐᵒᵖ] RightBidual D V :=
  LinearEquiv.ofBijective eval (by
    let b := Module.finBasis Dᵐᵒᵖ V
    constructor
    · intro x y h
      apply b.repr.injective
      ext i
      apply unop_injective
      simpa using DFunLike.congr_fun h (dualBasis b i)
    · intro g
      let c := fun i => op (g (dualBasis b i))
      refine ⟨b.equivFun.symm c, ?_⟩
      apply (dualBasis b).ext
      intro i
      rw [eval_apply, dualBasis_apply]
      change unop (b.equivFun (b.equivFun.symm c) i) = _
      rw [b.equivFun.apply_symm_apply]
      rfl)

@[simp]
theorem evalEquiv_apply [FiniteDimensional Dᵐᵒᵖ V] (x : V) (f : RightDual D V) :
    evalEquiv x f = f x :=
  rfl

theorem evalEquiv_exists [FiniteDimensional Dᵐᵒᵖ V] :
    ∃ e : V ≃ₗ[Dᵐᵒᵖ] RightBidual D V, ∀ x f, e x f = f x :=
  ⟨evalEquiv, evalEquiv_apply⟩

theorem mem_annihilator (U : Submodule Dᵐᵒᵖ V) (f : RightDual D V) :
    f ∈ annihilator U ↔ ∀ x ∈ U, f x = 0 :=
  Iff.rfl

/-- Pullback along the quotient map identifies the dual of the quotient with the annihilator. -/
def quotientDualEquivAnnihilator (U : Submodule Dᵐᵒᵖ V) :
    RightDual D (V ⧸ U) ≃ₗ[D] annihilator U where
  toFun f := ⟨f.comp U.mkQ, fun x hx => by
    change f (Submodule.Quotient.mk x) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hx, map_zero]⟩
  invFun f := U.liftQ f.val fun x hx => (mem_annihilator U f.val).mp f.property x hx
  left_inv f := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := U.mkQ_surjective z
    rfl
  right_inv f := Subtype.ext (U.liftQ_mkQ f.val _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_annihilator [FiniteDimensional Dᵐᵒᵖ V] (U : Submodule Dᵐᵒᵖ V) :
    Module.finrank D (annihilator U) = Module.finrank Dᵐᵒᵖ V - Module.finrank Dᵐᵒᵖ U := by
  rw [← (quotientDualEquivAnnihilator U).finrank_eq, finrank_dual]
  exact Nat.eq_sub_of_add_eq U.finrank_quotient_add_finrank

end JointGeometry.ProjectiveDual
