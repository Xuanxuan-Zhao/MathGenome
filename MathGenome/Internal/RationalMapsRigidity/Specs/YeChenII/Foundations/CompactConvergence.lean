import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Germs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch09.Rouche
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Set Filter
open scoped BigOperators Topology

namespace YeChenII.CompactConvergenceSpec

open GermSpec LimitSpec

/-- The part of the source coordinate domain on which both charts apply. -/
def coordinateDomain {M N : Model} (c : M.Chart) (d : N.Chart)
    (U : Set M.Point) (f : M.Point → N.Point) : Set ℂ :=
  (chart c).target ∩ (chart c).symm ⁻¹' (U ∩ f ⁻¹' (chart d).source)

/-- Convergence on varying open domains of holomorphic maps, with the chosen
Euclidean or spherical distance. An arbitrary proper filter includes the
ordinary, free-ultrafilter, and joint limits of the paper. -/
def HolomorphicConvergence {ι : Type*} {M N : Model} (l : Filter ι)
    (domains : ι → Set M.Point) (F : ι → M.Point → N.Point)
    (U : Set M.Point) (f : M.Point → N.Point) : Prop :=
  IsOpen U ∧ (∀ᶠ i in l, Holomorphic (domains i) (F i)) ∧
    TendstoLocallyUniformlyOn l (distance N) domains F U f

def holomorphicLimit_type : Prop :=
  ∀ {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {domains : ι → Set M.Point} {F : ι → M.Point → N.Point}
    {U : Set M.Point} {f : M.Point → N.Point},
    HolomorphicConvergence l domains F U f → Holomorphic U f

/-- In particular the reciprocal chart applies to a limit identically equal
to infinity. Eventual containment records where the formulas are valid. -/
def coordinateDerivativeConvergence_type : Prop :=
  ∀ {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {domains : ι → Set M.Point} {F : ι → M.Point → N.Point}
    {U : Set M.Point} {f : M.Point → N.Point},
    HolomorphicConvergence l domains F U f →
    ∀ (c : M.Chart) (d : N.Chart) (k : ℕ),
      TendstoLocallyUniformlyOn l dist
        (fun i => coordinateDomain c d (domains i) (F i))
        (fun i => iteratedDeriv k (coordinateMap c d (F i)))
        (coordinateDomain c d U f) (iteratedDeriv k (coordinateMap c d f))

/-- Counting preimages in applicable coordinates, including a target that
varies along the filter. The sums use the ordinary finite local orders. -/
def mappingMultiplicityPersistence_type : Prop :=
  ∀ {ι : Type*} {l : Filter ι} [l.NeBot]
    {domains : ι → Set ℂ} {F : ι → ℂ → ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    {w : ℂ} {W : ι → ℂ},
    HolomorphicConvergence (M := .plane) (N := .plane) l domains F U f →
    Tendsto W l (𝓝 w) →
    ∀ (a : ℂ) (r : ℝ), 0 < r → Metric.closedBall a r ⊆ U →
      (∀ z ∈ Metric.sphere a r, f z ≠ w) →
      ∀ᶠ i in l,
        Metric.closedBall a r ⊆ domains i ∧
        (∀ z ∈ Metric.sphere a r, F i z ≠ W i) ∧
        ∃ s t : Finset ℂ,
          (∀ z, z ∈ s ↔ z ∈ Metric.ball a r ∧ f z = w) ∧
          (∀ z, z ∈ t ↔ z ∈ Metric.ball a r ∧ F i z = W i) ∧
          (∑ z ∈ s, analyticOrderNatAt (fun x => f x - w) z) =
            ∑ z ∈ t, analyticOrderNatAt (fun x => F i x - W i) z

def omittedValuePersistence_type : Prop :=
  ∀ {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {domains : ι → Set M.Point} {F : ι → M.Point → N.Point}
    {U : Set M.Point} {f : M.Point → N.Point} (w : N.Point),
    HolomorphicConvergence l domains F U f → ComponentwiseNonconstant U f →
    (∀ᶠ i in l, ∀ x ∈ domains i, F i x ≠ w) →
    ∀ x ∈ U, f x ≠ w

def injectiveOrConstantLimit_type : Prop :=
  ∀ {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {domains : ι → Set M.Point} {F : ι → M.Point → N.Point}
    {U : Set M.Point} {f : M.Point → N.Point},
    HolomorphicConvergence l domains F U f → IsPreconnected U →
    (∀ᶠ i in l, InjOn (F i) (domains i)) →
    InjOn f U ∨ ∃ w : N.Point, EqOn f (fun _ => w) U

def inverseOnCompacta_type : Prop :=
  ∀ {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot] [Nonempty M.Point]
    {domains : ι → Set M.Point} {F : ι → M.Point → N.Point}
    {U : Set M.Point} {f : M.Point → N.Point},
    HolomorphicConvergence l domains F U f → InjOn f U →
    (∀ᶠ i in l, InjOn (F i) (domains i)) →
    HolomorphicConvergence (M := N) (N := M) l
      (fun i => F i '' domains i) (fun i => chartInverse (domains i) (F i))
      (f '' U) (chartInverse U f)

/-- Nearby regular inverses, in any applicable source and target chart,
defined on one common target disk after discarding a filter-small set. -/
def regularInverseGermConvergence_type : Prop :=
  ∀ {ι : Type*} {M N : Model} {l : Filter ι} [l.NeBot]
    {domains : ι → Set M.Point} {F : ι → M.Point → N.Point}
    {U : Set M.Point} {f : M.Point → N.Point} {x : M.Point}
    (c : M.Chart) (d : N.Chart),
    HolomorphicConvergence l domains F U f → x ∈ U →
    x ∈ (chart c).source → f x ∈ (chart d).source → degree f x = 1 →
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      let B := Metric.ball (chart c x) r
      let V := Metric.ball (chart d (f x)) s
      let g := coordinateMap c d f
      let G := fun i => coordinateMap c d (F i)
      Metric.closedBall (chart c x) r ⊆ coordinateDomain c d U f ∧
      InjOn g B ∧ V ⊆ g '' B ∧
      (∀ᶠ i in l, Metric.closedBall (chart c x) r ⊆ coordinateDomain c d (domains i) (F i) ∧
        InjOn (G i) B ∧ V ⊆ G i '' B) ∧
      HolomorphicConvergence (M := .plane) (N := .plane) l
        (fun _ => V) (fun i => chartInverse B (G i)) V (chartInverse B g)

end YeChenII.CompactConvergenceSpec
