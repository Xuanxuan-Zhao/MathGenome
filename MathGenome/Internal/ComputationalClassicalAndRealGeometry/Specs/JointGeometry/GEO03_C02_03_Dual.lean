import Mathlib.Algebra.Field.Opposite
import Mathlib.Algebra.Module.Opposite
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! The right-linear dual and bidual in the right-space convention of GEO03-C02-03. -/

namespace JointGeometry.ProjectiveDualSpec

open MulOpposite

universe u v
-- The type aliases quantify over independent scalar, vector, and index universes.
set_option linter.checkUnivs false

def dualType := ∀ (D : Type u) (V : Type v) [DivisionRing D] [AddCommGroup V]
  [Module Dᵐᵒᵖ V], Type (max u v)

/-- A right-linear functional takes values in the right regular module of the division ring.
The dual itself has the left action given by pointwise left multiplication. -/
abbrev RightDual (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] :=
  V →ₗ[Dᵐᵒᵖ] D

/-- The dual of the resulting left space, with its pointwise right action. -/
abbrev RightBidual (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] :=
  RightDual D V →ₗ[D] D

section

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]

/-- The dual coordinates of a functional are its values on the primal basis vectors. -/
noncomputable def dualBasis {ι : Type*} [Finite ι] (b : Module.Basis ι Dᵐᵒᵖ V) :
    Module.Basis ι D (RightDual D V) :=
  Module.Basis.ofEquivFun (b.constr D).symm

/-- Evaluation, with the right action on the space of left-linear functionals. -/
def eval : V →ₗ[Dᵐᵒᵖ] RightBidual D V where
  toFun x :=
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' x y := LinearMap.ext fun f => f.map_add x y
  map_smul' a x := LinearMap.ext fun f => f.map_smul a x

/-- The subspace of covectors vanishing on the given subspace. -/
def annihilator (U : Submodule Dᵐᵒᵖ V) : Submodule D (RightDual D V) where
  carrier := {f | ∀ x ∈ U, f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro f g hf hg x hx; rw [LinearMap.add_apply, hf x hx, hg x hx, add_zero]
  smul_mem' := by intro a f hf x hx; rw [LinearMap.smul_apply, hf x hx, smul_zero]

end

def dualBasisType := ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V]
  [Module Dᵐᵒᵖ V] {ι : Type*} [Finite ι], Module.Basis ι Dᵐᵒᵖ V → Module.Basis ι D (RightDual D V)

def evalType := ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V],
  V →ₗ[Dᵐᵒᵖ] RightBidual D V

def annihilatorType := ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V],
  Submodule Dᵐᵒᵖ V → Submodule D (RightDual D V)

def dualSMul : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    (a : D) (f : RightDual D V) (x : V), (a • f) x = a * f x

def bidualSMul : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    (a : D) (g : RightBidual D V) (f : RightDual D V), (op a • g) f = g f * a

def dualBasisApply : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {ι : Type*} [Finite ι] (b : Module.Basis ι Dᵐᵒᵖ V) (i : ι) (x : V),
    dualBasis b i x = unop (b.repr x i)

def evalEquivExists : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V],
    ∃ e : V ≃ₗ[Dᵐᵒᵖ] RightBidual D V, ∀ x f, e x f = f x

def memAnnihilator : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    (U : Submodule Dᵐᵒᵖ V) (f : RightDual D V),
    f ∈ annihilator U ↔ ∀ x ∈ U, f x = 0

def finrankDual : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V], Module.finrank D (RightDual D V) = Module.finrank Dᵐᵒᵖ V

def finrankAnnihilator : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (U : Submodule Dᵐᵒᵖ V),
    Module.finrank D (annihilator U) = Module.finrank Dᵐᵒᵖ V - Module.finrank Dᵐᵒᵖ U

end JointGeometry.ProjectiveDualSpec
