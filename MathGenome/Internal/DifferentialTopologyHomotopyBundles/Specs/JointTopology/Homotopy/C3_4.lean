import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.BilinearMap

noncomputable section
namespace JointTopology.Homotopy.Evaluation
universe u v

/-- A nonnegative chain complex with d n lowering degree n+1 to n. -/
structure Chains where
  C : ℕ → Type u
  [group : ∀ n, AddCommGroup (C n)]
  d : ∀ n, C (n+1) →ₗ[ℤ] C n
  square : ∀ n x, d n (d (n+1) x) = 0

attribute [instance] Chains.group

namespace Chains
variable (K : Chains.{u})

def cycles : (n : ℕ) → Submodule ℤ (K.C n)
  | 0 => ⊤
  | n+1 => LinearMap.ker (K.d n)

def boundary (n : ℕ) : K.C (n+1) →ₗ[ℤ] K.cycles n :=
  (K.d n).codRestrict _ (by
    intro x
    cases n with
    | zero => exact Submodule.mem_top
    | succ m => exact K.square m x)

abbrev homology (n : ℕ) := K.cycles n ⧸ LinearMap.range (K.boundary n)

variable (A : Type v) [AddCommGroup A]

def cocycles (n : ℕ) :=
  LinearMap.ker (LinearMap.lcomp ℤ A (K.d n))

def coboundary (n : ℕ) : (K.C n →ₗ[ℤ] A) →ₗ[ℤ] K.cocycles A (n+1) :=
  (LinearMap.lcomp ℤ A (K.d n)).codRestrict _ (by
    intro f
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    change f (K.d n (K.d (n+1) x)) = 0
    rw [K.square, map_zero])

abbrev cohomologySucc (n : ℕ) :=
  K.cocycles A (n+1) ⧸ LinearMap.range (K.coboundary A n)

end Chains

/-- TOP04-3.4, with r = n+1. Evaluation is specified on all representatives. -/
def expected : Prop :=
  ∀ (K : Chains.{u}) (_ : ∀ i, Module.Free ℤ (K.C i))
    (A : Type v) [AddCommGroup A] (n : ℕ), Subsingleton (K.homology n) →
    ∃ e : K.cohomologySucc A n ≃ₗ[ℤ] (K.homology (n+1) →ₗ[ℤ] A),
      ∀ (f : K.cocycles A (n+1)) (z : K.cycles (n+1)),
        e (Submodule.Quotient.mk f) (Submodule.Quotient.mk z) = f.val z.val

end JointTopology.Homotopy.Evaluation
