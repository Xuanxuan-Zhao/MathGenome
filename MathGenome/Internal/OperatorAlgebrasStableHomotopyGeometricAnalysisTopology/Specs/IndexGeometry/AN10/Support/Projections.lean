import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Topologies

noncomputable section
namespace IndexGeometry.AN10.Projections.Spec
open IndexGeometry.AN10.Star.Spec
universe u

abbrev Unary := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], StarSubalgebra ℂ (Operator H) → Operator H → Prop

abbrev Binary := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], StarSubalgebra ℂ (Operator H) → Operator H → Operator H → Prop

abbrev CornerType := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], StarSubalgebra ℂ (Operator H) → Operator H → Set (Operator H)

abbrev AlgebraPredicate := C05.Spec.vonNeumannType.{u}

def isProjection : Unary.{u} := fun _ _ _ _ M p =>
  p ∈ M ∧ star p = p ∧ p * p = p

def subprojection : Binary.{u} := fun H _ _ _ M p q =>
  isProjection H M p ∧ isProjection H M q ∧
    Set.range (fun x : H => p x) ⊆ Set.range (fun x : H => q x)

def corner : CornerType.{u} := fun _ _ _ _ M p =>
  {x | x ∈ M ∧ p * x * p = x}

def equivalent : Binary.{u} := fun H _ _ _ M p q =>
  isProjection H M p ∧ isProjection H M q ∧
    ∃ v ∈ M, star v * v = p ∧ v * star v = q

def subequivalent : Binary.{u} := fun H _ _ _ M p q =>
  ∃ r, subprojection H M r q ∧ equivalent H M p r

def isFinite : Unary.{u} := fun H _ _ _ M p =>
  isProjection H M p ∧ ∀ q, subprojection H M q p → equivalent H M p q → q = p

def isMinimal : Unary.{u} := fun H _ _ _ M p =>
  isProjection H M p ∧ p ≠ 0 ∧ ∀ q, subprojection H M q p → q = 0 ∨ q = p

def isAbelian : Unary.{u} := fun H _ _ _ M p =>
  isProjection H M p ∧ ∀ x ∈ corner H M p, ∀ y ∈ corner H M p, x * y = y * x

def isFactor : AlgebraPredicate.{u} := fun H _ _ _ M =>
  C05.Spec.isVonNeumann H M ∧ (1 : Operator H) ≠ 0 ∧
    ((M : Set (Operator H)) ∩ commutant H M) = Set.range (fun c : ℂ => c • (1 : Operator H))

/- For a central summand z, quantify over the projections under z.
   The zero summand satisfies all three conditions. -/
def typeIUnder : Unary.{u} := fun H _ _ _ M z =>
  isProjection H M z ∧ ∀ p, subprojection H M p z → p ≠ 0 →
    ∃ q, subprojection H M q p ∧ q ≠ 0 ∧ isAbelian H M q

def typeIIUnder : Unary.{u} := fun H _ _ _ M z =>
  isProjection H M z ∧ ∀ p, subprojection H M p z → p ≠ 0 →
    ¬ isAbelian H M p ∧ ∃ q, subprojection H M q p ∧ q ≠ 0 ∧ isFinite H M q

def typeIIIUnder : Unary.{u} := fun H _ _ _ M z =>
  isProjection H M z ∧ ∀ p, subprojection H M p z → p ≠ 0 → ¬ isFinite H M p

def isTypeI : AlgebraPredicate.{u} := fun H _ _ _ M =>
  C05.Spec.isVonNeumann H M ∧ typeIUnder H M 1

def isTypeII : AlgebraPredicate.{u} := fun H _ _ _ M =>
  C05.Spec.isVonNeumann H M ∧ typeIIUnder H M 1

def isTypeIII : AlgebraPredicate.{u} := fun H _ _ _ M =>
  C05.Spec.isVonNeumann H M ∧ typeIIIUnder H M 1

def isTypeII₁Factor : AlgebraPredicate.{u} := fun H _ _ _ M =>
  isFactor H M ∧ isTypeII H M ∧ isFinite H M 1

def isTypeIIInfFactor : AlgebraPredicate.{u} := fun H _ _ _ M =>
  isFactor H M ∧ isTypeII H M ∧ ¬ isFinite H M 1

end IndexGeometry.AN10.Projections.Spec
