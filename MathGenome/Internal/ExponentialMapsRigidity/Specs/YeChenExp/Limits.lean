import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch01.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Limits and varying times

Use the filter underlying the chosen free ultrafilter for the paper's default
eventual assertions and limits. An ordinary sequence limit uses `atTop`.
The usual asymptotic estimates use Mathlib's `=O[l]` and `=o[l]`.
-/

universe u v w

open Filter
open scoped Topology

namespace Specs.YeChenExp.Limits

abbrev FreeUltrafilter_type := Type

/-- Free ultrafilters on the sequence index refine the tail filter. -/
def FreeUltrafilter : FreeUltrafilter_type :=
  {U : Ultrafilter ℕ // U.toFilter ≤ (atTop : Filter ℕ)}

abbrev freeFilter_type := FreeUltrafilter → Filter ℕ

def freeFilter : freeFilter_type := fun U => U.1.toFilter

abbrev Time_type := Filter ℕ → Type u → Type u

/-- Use natural values for lags and integer values for signed times.
The germ order compares representatives eventually. -/
abbrev Time : Time_type.{u} := fun l A => Filter.Germ l A

abbrev localGerm_type := (z : ℂ) → (ℂ → ℂ) → Filter.Germ (𝓝 z) ℂ

/-- The germ of a total representative depends only on its restriction near the mark. -/
noncomputable def localGerm : localGerm_type := fun _ f => Filter.Germ.ofFun f

abbrev EventuallyBoundedBy_type := {ι : Type u} → Filter ι → (ι → ℝ) → (ι → ℝ) → Prop

/-- The paper's one-sided comparison, with one constant for all indices. -/
def EventuallyBoundedBy : EventuallyBoundedBy_type.{u} :=
  fun {_} l a b => ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, a i ≤ C * b i

abbrev Asymp_type := EventuallyBoundedBy_type.{u}

/-- Two-sided comparison along the same filter. -/
def Asymp : Asymp_type.{u} :=
  fun {_} l a b => EventuallyBoundedBy l a b ∧ EventuallyBoundedBy l b a

set_option linter.checkUnivs false in
abbrev jointFilter_type := {H : Type u} → {N : Type v} →
  Filter H → Filter N → Filter (H × N)

/-- The iterated filter with the first coordinate outer and the second inner. -/
def jointFilter : jointFilter_type.{u,v} := @Filter.curry

def mem_jointFilter_type : Prop :=
  ∀ {H : Type u} {N : Type v} (V : Filter H) (U : Filter N) (A : Set (H × N)),
    A ∈ jointFilter V U ↔ {h | {n | (h, n) ∈ A} ∈ U} ∈ V

set_option linter.checkUnivs false in
abbrev jointUltrafilter_type := {H : Type u} → {N : Type v} →
  Ultrafilter H → Ultrafilter N → Ultrafilter (H × N)

/-- The iterated filter of ultrafilters, packaged as an ultrafilter. -/
def jointUltrafilter : jointUltrafilter_type.{u,v} :=
  fun {_ _} V U => V.bind fun h => U.map (fun n => (h, n))

def jointUltrafilter_toFilter_type : Prop :=
  ∀ {H : Type u} {N : Type v} (V : Ultrafilter H) (U : Ultrafilter N),
    (jointUltrafilter V U).toFilter = jointFilter V.toFilter U.toFilter

set_option linter.checkUnivs false in
abbrev CompactConvergesOn_type := {ι : Type u} → {X : Type v} → {Y : Type w} →
  [TopologicalSpace X] → [UniformSpace Y] →
  Filter ι → (ι → Set X) → Set X → (ι → X → Y) → (X → Y) → Prop

/-- Each compact test set is eventually in the domain, and convergence on it is uniform. -/
def CompactConvergesOn : CompactConvergesOn_type.{u,v,w} :=
  fun {ι X Y} [topX : TopologicalSpace X] [uniformY : UniformSpace Y] l U V F f => ∀ ⦃K⦄, IsCompact K → K ⊆ V →
    (∀ᶠ i in l, K ⊆ U i) ∧ TendstoUniformlyOn F f l K

abbrev HolomorphicConvergesOn_type := {ι : Type u} →
  Filter ι → (ι → Set ℂ) → Set ℂ → (ι → ℂ → ℂ) → (ℂ → ℂ) → Prop

/-- Compact convergence of holomorphic maps on varying open domains. -/
def HolomorphicConvergesOn : HolomorphicConvergesOn_type.{u} :=
  fun {_} l U V F f => D12Complex.HolomorphicOn V f ∧
    (∀ᶠ i in l, D12Complex.HolomorphicOn (U i) (F i)) ∧ CompactConvergesOn l U V F f

end Specs.YeChenExp.Limits
