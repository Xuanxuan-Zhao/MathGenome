import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups
import Mathlib.AlgebraicGeometry.Stalk

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open scoped AlgebraicGeometry BigOperators

universe u

namespace SchemeFoundations.FlatPullbackLocalLengthSpecs

open ChowCycleSpecs

noncomputable section

variable {W : Scheme.{u}}

/-- The stalk map of the reduced closure, with the ambient stalk indexed by the
specified image of the point. -/
def componentStalkMap (η : W) (z : reducedClosure η) (w : W)
    (hz : reducedClosureι η z = w) :
    W.presheaf.stalk w →+* (reducedClosure η).presheaf.stalk z := by
  subst w
  exact ((reducedClosureι η).stalkMap z).hom

def ComponentStalkMapType :=
  ∀ {W : Scheme.{u}} (η : W) (z : reducedClosure η) (w : W),
    reducedClosureι η z = w → W.presheaf.stalk w →+* (reducedClosure η).presheaf.stalk z

/-- Length of the quotient by the image of the equation in the reduced component
through the point. The contribution is zero off that component. -/
def componentQuotientLength (η w : W) (t : W.presheaf.stalk w) : ℕ∞ := by
  classical
  exact if h : w ∈ Set.range (reducedClosureι η) then
    Module.length ((reducedClosure η).presheaf.stalk h.choose)
      (((reducedClosure η).presheaf.stalk h.choose) ⧸
        Ideal.span {componentStalkMap η h.choose w h.choose_spec t})
    else 0

def ComponentQuotientLengthType :=
  ∀ {W : Scheme.{u}} (_η w : W), W.presheaf.stalk w → ℕ∞

def NonclosedPrimeComponents : Prop :=
  ∀ {W : Scheme.{u}} [IsNoetherian W] (n : ℕ) (w : W),
    pointDim w = (n : WithBot ℕ∞) →
    (∀ η ∈ genericPoints W, pointDim η = ((n + 1 : ℕ) : WithBot ℕ∞)) →
    Set.BijOn (W.fromSpecStalk w)
      ({IsLocalRing.closedPoint (W.presheaf.stalk w)}ᶜ : Set (Spec (W.presheaf.stalk w)))
      {η ∈ genericPoints W | η ⤳ w}

/-- Localizing at the prime of a generalization recovers its actual stalk length. -/
def LocalizedStalkLength : Prop :=
  ∀ {W : Scheme.{u}} (w : W) (q : PrimeSpectrum (W.presheaf.stalk w)),
    let η := W.fromSpecStalk w q
    let A := Localization.AtPrime q.asIdeal
    Module.length A A = Module.length (W.presheaf.stalk η) (W.presheaf.stalk η)

/-- The prime of a generalization is exactly the ideal cutting out its reduced
closure in the ambient local ring. -/
def ComponentStalkKernel : Prop :=
  ∀ {W : Scheme.{u}} (w : W) (q : PrimeSpectrum (W.presheaf.stalk w))
    (z : reducedClosure (W.fromSpecStalk w q))
    (hz : reducedClosureι (W.fromSpecStalk w q) z = w),
    RingHom.ker (componentStalkMap (W.fromSpecStalk w q) z w hz) = q.asIdeal

/-- The local multiplicity of a regular equation is the sum of the reduced
component multiplicities weighted by the lengths at their generic points. -/
def WeightedQuotientLength : Prop :=
  ∀ {W : Scheme.{u}} [IsNoetherian W] (n : ℕ) (w : W),
    pointDim w = (n : WithBot ℕ∞) →
    (∀ η ∈ genericPoints W, pointDim η = ((n + 1 : ℕ) : WithBot ℕ∞)) →
    ∀ (t : W.presheaf.stalk w), t ∈ nonZeroDivisors (W.presheaf.stalk w) →
    (∀ (η : genericPoints W) (z : reducedClosure η.1)
        (hz : reducedClosureι η.1 z = w), componentStalkMap η.1 z w hz t ≠ 0) →
    ∀ s : Finset (genericPoints W), (∀ η, η ∈ s) →
    let R := W.presheaf.stalk w
    Module.length R (R ⧸ Ideal.span {t}) ≠ ⊤ ∧
      (∀ η : genericPoints W,
        Module.length (W.presheaf.stalk η.1) (W.presheaf.stalk η.1) ≠ ⊤ ∧
          componentQuotientLength η.1 w t ≠ ⊤) ∧
      ((Module.length R (R ⧸ Ideal.span {t})).toNat : ℤ) =
        ∑ η ∈ s, ((Module.length (W.presheaf.stalk η.1)
          (W.presheaf.stalk η.1)).toNat : ℤ) *
          ((componentQuotientLength η.1 w t).toNat : ℤ)

end

end SchemeFoundations.FlatPullbackLocalLengthSpecs
