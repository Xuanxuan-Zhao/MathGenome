import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LeftRight

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.HiRadialDataSpec

open CoverdefsSpec (planeCoveringRadius)
open DiskSpec (disk unitDisk UnivalentOn)
open HiRescaledSpec (RescaledHistory)
open LimitSpec (FreeUltrafilter freeFilter)
open RatdefsSpec (Rat ratIterate)

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter}

abbrev RadialData_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  RescaledHistory f u → Type

/-- A simply connected subdomain of the source kernel on which the limit is
univalent, together with a conformal parametrization by the unit disk. -/
structure RadialData (h : RescaledHistory f u) where
  domain : Set ℂ
  subset_kernel : domain ⊆ h.kernel
  simply_connected : IsSimplyConnected domain
  limit_univalent : UnivalentOn domain h.F
  parametrization : ℂ → ℂ
  parametrization_univalent : UnivalentOn unitDisk parametrization
  parametrization_image : parametrization '' unitDisk = domain

abbrev RadialData_value : RadialData_type := @RadialData

abbrev RadialData_typeFor (α : Type) := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  {h : RescaledHistory f u} → RadialData h → α

/-- The source point at angle `θ` and radius `t`. -/
def RadialData.sourcePoint : RadialData_typeFor (ℝ → ℝ → ℂ) :=
  fun data θ t => data.parametrization ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- The terminal limit in the unit disk coordinate. -/
def RadialData.targetMap : RadialData_typeFor (ℂ → ℂ) :=
  fun {_ _ _ h} data => h.F ∘ data.parametrization

abbrev HasRadialShift_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  RescaledHistory f u → ℝ → ℂ → Prop

/-- A fixed disk about the terminal value admits the positive-scale shift.
The nonnegative shift time may vary with the data index. -/
def HasRadialShift : HasRadialShift_type := fun {_ f u} h α v =>
  ∃ r > 0, ∃ j₀ : ℕ → ℕ, ∀ᶠ n in freeFilter u,
    (h.terminalChart n '' disk v r) ⊆ (h.levels.history n).level (j₀ n) ∧
    MapsTo (ratIterate f (j₀ n)) (h.terminalChart n '' disk v r)
      (h.terminalChart n '' disk 0 α)

/-- The boundary and vanishing liminf requirements for a bad direction.
The scale and separation hypotheses are supplied separately. -/
def IsBadRadialDirection : RadialData_typeFor (ℝ → ℝ → Prop) :=
  fun {_ _ _ h} data α θ =>
    ∃ y₀ ∈ frontier h.kernel, ∃ v : ℂ,
      Tendsto (data.sourcePoint θ) (𝓝[<] (1 : ℝ)) (𝓝 y₀) ∧
      Tendsto (fun t => h.F (data.sourcePoint θ t)) (𝓝[<] (1 : ℝ)) (𝓝 v) ∧
      liminf (fun t =>
        ((planeCoveringRadius h.kernel (data.sourcePoint θ t) *
          ‖deriv h.F (data.sourcePoint θ t)‖ : ℝ) : EReal)) (𝓝[<] (1 : ℝ)) = 0 ∧
      match h.terminal with
      | .positiveScale => HasRadialShift h α v
      | .smallerScale .. => True

abbrev RadialData_sourcePoint_type := RadialData_typeFor (ℝ → ℝ → ℂ)
abbrev RadialData_targetMap_type := RadialData_typeFor (ℂ → ℂ)
abbrev IsBadRadialDirection_type := RadialData_typeFor (ℝ → ℝ → Prop)

end YeChenII.HiRadialDataSpec
