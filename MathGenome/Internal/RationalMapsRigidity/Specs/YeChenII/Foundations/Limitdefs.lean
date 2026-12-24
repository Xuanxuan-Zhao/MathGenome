import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact

open Filter
open scoped Topology

namespace YeChenII.LimitSpec

/-- A free ultrafilter on the natural numbers. The positive integers form a
large set for every such filter. -/
def FreeUltrafilter : Type :=
  {u : Ultrafilter ℕ // u.toFilter ≤ (atTop : Filter ℕ)}

def freeFilter (u : FreeUltrafilter) : Filter ℕ :=
  u.val.toFilter

def ordinaryFilter : Filter ℕ :=
  atTop

/-- The first coordinate is the outer index and the second is the inner index. -/
def jointFilter {ι κ : Type*} (outer : Filter ι) (inner : Filter κ) : Filter (ι × κ) :=
  outer.curry inner

/-- The same limit is attained in the inner filter for outer-eventually many indices. -/
def InnerTendsto {ι κ Y : Type*} [TopologicalSpace Y]
    (outer : Filter ι) (inner : Filter κ) (f : ι → κ → Y) (y : Y) : Prop :=
  ∀ᶠ i in outer, Tendsto (f i) inner (𝓝 y)

/-- The inner limits may depend on the outer index. Their values on an
outer-small set have no effect. -/
def IteratedTendsto {ι κ Y : Type*} [TopologicalSpace Y]
    (outer : Filter ι) (inner : Filter κ) (f : ι → κ → Y) (y : Y) : Prop :=
  ∃ g : ι → Y, (∀ᶠ i in outer, Tendsto (f i) inner (𝓝 (g i))) ∧ Tendsto g outer (𝓝 y)

/-- Little-o of a positive scale. Positivity is required along the filter. -/
def ScaleIsLittleO {ι E : Type*} [Norm E]
    (l : Filter ι) (u : ι → E) (s : ι → ℝ) : Prop :=
  (∀ᶠ i in l, 0 < s i) ∧ Asymptotics.IsLittleO l u s

/-- Big-O of a positive scale. The bound is independent of the filtered index. -/
def ScaleIsBigO {ι E : Type*} [Norm E]
    (l : Filter ι) (u : ι → E) (s : ι → ℝ) : Prop :=
  (∀ᶠ i in l, 0 < s i) ∧ Asymptotics.IsBigO l u s

/-- Two positive scales are comparable if each is big-O of the other. -/
def ScalesComparable {ι : Type*} (l : Filter ι) (s t : ι → ℝ) : Prop :=
  ScaleIsBigO l s t ∧ ScaleIsBigO l t s

/-- Every fixed compact subset of the limit domain is contained eventually. -/
def EventuallyContainsCompacts {ι X : Type*} [TopologicalSpace X]
    (l : Filter ι) (domains : ι → Set X) (U : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ U → ∀ᶠ i in l, K ⊆ domains i

/-- Locally uniform convergence of maps on varying domains, measured by the
supplied distance (for example, Euclidean, spherical or chordal distance).
Total functions represent the maps on their indicated domains. -/
def TendstoLocallyUniformlyOn {ι X Y : Type*} [TopologicalSpace X]
    (l : Filter ι) (distance : Y → Y → ℝ) (domains : ι → Set X) (f : ι → X → Y)
    (U : Set X) (g : X → Y) : Prop :=
  EventuallyContainsCompacts l domains U ∧
    ∀ K : Set X, IsCompact K → K ⊆ U → ∀ ε > 0,
      ∀ᶠ i in l, ∀ x ∈ K, distance (f i x) (g x) < ε

/-- Domain of a composition with inner map `f` defined on `U` and outer map
defined on `V`. Use this domain for compact containment of the composition. -/
def compDomain {X Y : Type*} (U : Set X) (f : X → Y) (V : Set Y) : Set X :=
  U ∩ f ⁻¹' V

/-- Domain of the inverse of a chart restricted to `U`. -/
def chartInverseDomain {X Y : Type*} (U : Set X) (f : X → Y) : Set Y :=
  f '' U

/-- The inverse of an injective chart on its image. Use `chartInverseDomain`
as its domain of definition. The ambient function's other values are immaterial. -/
noncomputable def chartInverse {X Y : Type*} [Nonempty X] (U : Set X) (f : X → Y) : Y → X :=
  Function.invFunOn f U

section BindingTypes

-- The types below preserve independent universes for the declaration checks.
set_option linter.checkUnivs false

def FreeUltrafilterType := Type
def freeFilterType := FreeUltrafilter → Filter ℕ
def ordinaryFilterType := Filter ℕ
def jointFilterType := ∀ {ι κ : Type*}, Filter ι → Filter κ → Filter (ι × κ)
def InnerTendstoType := ∀ {ι κ Y : Type*} [TopologicalSpace Y],
  Filter ι → Filter κ → (ι → κ → Y) → Y → Prop
def IteratedTendstoType := ∀ {ι κ Y : Type*} [TopologicalSpace Y],
  Filter ι → Filter κ → (ι → κ → Y) → Y → Prop
def scaleComparisonType := ∀ {ι E : Type*} [Norm E],
  Filter ι → (ι → E) → (ι → ℝ) → Prop
def ScalesComparableType := ∀ {ι : Type*}, Filter ι → (ι → ℝ) → (ι → ℝ) → Prop
def EventuallyContainsCompactsType := ∀ {ι X : Type*} [TopologicalSpace X],
  Filter ι → (ι → Set X) → Set X → Prop
def TendstoLocallyUniformlyOnType := ∀ {ι X Y : Type*} [TopologicalSpace X],
  Filter ι → (Y → Y → ℝ) → (ι → Set X) → (ι → X → Y) → Set X → (X → Y) → Prop
def compDomainType := ∀ {X Y : Type*}, Set X → (X → Y) → Set Y → Set X
def chartInverseDomainType := ∀ {X Y : Type*}, Set X → (X → Y) → Set Y
def chartInverseType := ∀ {X Y : Type*} [Nonempty X], Set X → (X → Y) → Y → X

end BindingTypes

end YeChenII.LimitSpec
