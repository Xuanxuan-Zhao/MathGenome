import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowingUpRegularSurfacePoints
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals

open BlowingUpRegularSurfacePoints (IsRegularScheme pointIdeal)
open BlowupOfIdeal (blowup imageIdeal)
open ClosedSubschemes (idealStalk)
open CoherentModules (IsCoherent)
open ExceptionalPointConormal (IdealSheafCondition idealModule)
open _root_.SchemeFoundations.DivisorSpecs (IsEffectiveCartier)

noncomputable section

/-- Coherence of the actual ideal subsheaf of the structure sheaf. -/
def IsCoherentIdeal {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∃ h : IdealSheafCondition I, IsCoherent (idealModule I h)

/-- The points where the ideal has no local generator that is a nonzerodivisor. -/
def noninvertibilityLocus {X : Scheme.{u}} (I : X.IdealSheafData) : Set X :=
  {x | ¬ ∃ a : X.presheaf.stalk x, a ∈ nonZeroDivisors (X.presheaf.stalk x) ∧
    idealStalk I x = Ideal.span {a}}

/-- A sequence of actual closed-point blowups over the fixed base, with every
center mapping into the specified set. The index counts the blowups. -/
inductive PointBlowupSequence (X : Scheme.{u}) (S : Set X) :
    (Y : Scheme.{u}) → (Y ⟶ X) → ℕ → Prop
  | nil : PointBlowupSequence X S X (𝟙 X) 0
  | snoc {Y : Scheme.{u}} {f : Y ⟶ X} {n : ℕ}
      (prev : PointBlowupSequence X S Y f n) (p : Y)
      (closed : IsClosed ({p} : Set Y)) (allowed : f p ∈ S)
      (integral : IsIntegral (blowup Y (pointIdeal Y p)).left)
      (noetherian : IsNoetherian (blowup Y (pointIdeal Y p)).left)
      (regular : IsRegularScheme (blowup Y (pointIdeal Y p)).left)
      (dimension : topologicalKrullDim (blowup Y (pointIdeal Y p)).left = 2) :
      PointBlowupSequence X S (blowup Y (pointIdeal Y p)).left
        ((blowup Y (pointIdeal Y p)).hom ≫ f) (n + 1)

/-- The Noetherian affine test allows use of an ordinary ideal specified by
its finite affine generators. -/
def CoherentIdealStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (I : X.IdealSheafData),
    IsCoherentIdeal I ↔
      ∀ U : X.affineOpens, ∃ s : Finset Γ(X, U), I.ideal U = Ideal.span (s : Set Γ(X, U))

def PrincipalizationStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X], IsRegularScheme X →
    topologicalKrullDim X = 2 → ∀ (I : X.IdealSheafData), I ≠ ⊥ → IsCoherentIdeal I →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (n : ℕ),
        PointBlowupSequence X (noninvertibilityLocus I) Y f n ∧
          IsEffectiveCartier (imageIdeal I f)

end

end Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
