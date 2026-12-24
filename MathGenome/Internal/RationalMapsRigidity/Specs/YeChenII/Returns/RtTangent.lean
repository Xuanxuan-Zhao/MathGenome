import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.LocalAttract
import Mathlib.GroupTheory.OrderOfElement

noncomputable section

open Filter
open scoped Topology

namespace YeChenII.RtTangentSpec

open DiskSpec (sphereFinite)
open RatdefsSpec (Rat ratIterate)
open DynSpec (HasExactPeriod)
open CyclesSpec (returnMultiplier)

/-- The return in the finite affine coordinate translated by the fixed point. -/
def centeredReturn {d : ℕ} (f : Rat d) (a : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  D12Complex.finiteCoordinate (ratIterate f n (sphereFinite (a + z))) - a

def IsTangentReturn {d : ℕ} (f : Rat d) (a : ℂ) (n : ℕ) : Prop :=
  0 < n ∧ ratIterate f n (sphereFinite a) = sphereFinite a ∧
    returnMultiplier f (sphereFinite a) n = 1

/-- Taylor expansion through the specified nonlinear term, with the analytic
remainder factored by its power of the local coordinate. -/
def HasTangentExpansion (F : ℂ → ℂ) (e : ℕ) (c : ℂ) : Prop :=
  ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
    F =ᶠ[𝓝 0] fun z => z + c * z ^ (e + 1) + z ^ (e + 2) * R z

def tangent_return_times_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (a : ℂ) (h : ℕ), IsTangentReturn f a h →
    ∃ p : ℕ, HasExactPeriod f (sphereFinite a) p ∧
      let l := p * orderOf (returnMultiplier f (sphereFinite a) p)
      0 < l ∧ ∀ n : ℕ, IsTangentReturn f a n ↔ 0 < n ∧ l ∣ n

def tangent_return_expansion_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (a : ℂ) (l : ℕ), 2 ≤ d → IsTangentReturn f a l →
    ∃ e : ℕ, 1 ≤ e ∧ ∃ c : ℂ, c ≠ 0 ∧ HasTangentExpansion (centeredReturn f a l) e c

def tangent_return_power_expansion_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (a : ℂ) (l e : ℕ) (c : ℂ),
    IsTangentReturn f a l → 1 ≤ e → c ≠ 0 →
    HasTangentExpansion (centeredReturn f a l) e c →
    ∀ b : ℕ, 0 < b →
      HasTangentExpansion (centeredReturn f a (l * b)) e ((b : ℂ) * c) ∧
        (b : ℂ) * c ≠ 0

end YeChenII.RtTangentSpec
