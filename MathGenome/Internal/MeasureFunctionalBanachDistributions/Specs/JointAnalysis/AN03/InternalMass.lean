import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_03
import Mathlib.Basic.ENNReal.Real

open scoped ENNReal
namespace JointAnalysis.Loeb

universe u
variable {U : Ultrafilter ℕ} {S : Type u} [Nonempty S]

/-- The map is represented by a total internal extension (one may fill
outside the coordinate domains by zero). Only its restriction is constrained.
The elementary mass laws do not require freeness. -/
structure InternalMass (U : Ultrafilter ℕ) {S : Type u} [Nonempty S]
    (Ω : InternalSet U S) where
  family : InternalFamily U S
  map : InternalFun U (Set S) ℝ
  inside : ∀ ⦃A⦄, A ∈ realize family → realize A ⊆ realize Ω
  whole : Ω ∈ realize family
  compl : ∀ ⦃A⦄, A ∈ realize family →
    ∃ B ∈ realize family, realize B = realize Ω \ realize A
  union : ∀ ⦃A B⦄, A ∈ realize family → B ∈ realize family →
    ∃ C ∈ realize family, realize C = realize A ∪ realize B
  nonneg : ∀ ⦃A⦄, A ∈ realize family → 0 ≤ evalFun map A
  additive : ∀ ⦃A B C⦄, A ∈ realize family → B ∈ realize family → C ∈ realize family →
    Disjoint (realize A) (realize B) → realize C = realize A ∪ realize B →
    evalFun map C = evalFun map A + evalFun map B
  finite_total : IsFiniteReal (evalFun map Ω)

namespace InternalMass
variable {Ω : InternalSet U S} (M : InternalMass U Ω)

def trace (Ω A : InternalSet U S) : Set (realize Ω) :=
  Subtype.val ⁻¹' realize A

def algebra : Set (Set (realize Ω)) :=
  trace Ω '' realize M.family

noncomputable def cost (E : Set (realize Ω)) : ℝ≥0∞ := by
  classical
  exact if h : E ∈ M.algebra then
    ENNReal.ofReal (st (evalFun M.map (Classical.choose
      (show ∃ A ∈ realize M.family, trace Ω A = E from h))))
    else 0

end InternalMass
namespace Expected
open InternalMass

def algebraType := ∀ {V : Ultrafilter ℕ} {X : Type u} [Nonempty X]
  {W : InternalSet V X}, InternalMass V W → Set (Set (realize W))
def algebraValue : algebraType.{u} := @InternalMass.algebra

def costType := ∀ {V : Ultrafilter ℕ} {X : Type u} [Nonempty X]
  {W : InternalSet V X}, InternalMass V W → Set (realize W) → ℝ≥0∞
noncomputable def costValue : costType.{u} := @InternalMass.cost

def mass_mono : Prop := ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S]
  {Ω : InternalSet U S} (M : InternalMass U Ω) {A B : InternalSet U S} (_ha : A ∈ realize M.family) (_hb : B ∈ realize M.family) (_h : realize A ⊆ realize B),
  evalFun M.map A ≤ evalFun M.map B

def mass_finite : Prop := ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S]
  {Ω : InternalSet U S} (M : InternalMass U Ω) {A : InternalSet U S} (_ha : A ∈ realize M.family),
  IsFiniteReal (evalFun M.map A)

def algebra_laws : Prop := ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S]
  {Ω : InternalSet U S} (M : InternalMass U Ω) ,
  Set.univ ∈ M.algebra ∧ (∀ E ∈ M.algebra, Eᶜ ∈ M.algebra) ∧ (∀ E ∈ M.algebra, ∀ F ∈ M.algebra, E ∪ F ∈ M.algebra)

def cost_trace : Prop := ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S]
  {Ω : InternalSet U S} (M : InternalMass U Ω) {A : InternalSet U S} (_ha : A ∈ realize M.family),
  M.cost (trace Ω A) = ENNReal.ofReal (st (evalFun M.map A))

def cost_finite : Prop := ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S]
  {Ω : InternalSet U S} (M : InternalMass U Ω) {E : Set (realize Ω)} (_he : E ∈ M.algebra),
  M.cost E < ⊤

def cost_toReal : Prop := ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S]
  {Ω : InternalSet U S} (M : InternalMass U Ω) {A : InternalSet U S} (_ha : A ∈ realize M.family),
  (M.cost (trace Ω A)).toReal = st (evalFun M.map A)

end Expected
end JointAnalysis.Loeb
