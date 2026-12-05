import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology

/-! The evaluation arrow for nonnegative complexes in TOP-03, Lemma 1.4. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite
open P202Specs.UniversalCoefficientsCohomology
open Algebraic (cycles cycleBoundaries)

namespace Top03.Products.FieldEvaluation

universe u v

variable (k : Type u) [Field k]

/-- The full algebraic dual complex, with coboundary given by unsigned precomposition. -/
abbrev cochains (C : ChainComplex (ModuleCat.{v} k) ℕ) := dualNat k k C

/-- Restrict a cocycle to cycles and descend past the chain boundaries. -/
private def onCycles (C : ChainComplex (ModuleCat.{v} k) ℕ) (n : ℕ) :
    cycles (cochains k C) n →ₗ[k] (Algebraic.Homology C n →ₗ[k] k) where
  toFun a :=
    (cycleBoundaries C n).liftQ (a.val.domRestrict (cycles C n)) (by
      rintro z ⟨b, hb⟩
      change (C.d ((ComplexShape.down ℕ).prev n) n).hom b = z.val at hb
      change (show C.X n →ₗ[k] k from a.val) z.val = 0
      rw [← hb]
      exact LinearMap.congr_fun a.property b)
  map_add' a b := by
    apply (cycleBoundaries C n).quot_hom_ext
    intro z
    rfl
  map_smul' r a := by
    apply (cycleBoundaries C n).quot_hom_ext
    intro z
    rfl

/-- Descend evaluation past the cochain boundaries, which vanish on cycles. -/
def quotientEvaluation (C : ChainComplex (ModuleCat.{v} k) ℕ) (n : ℕ) :
    Algebraic.Homology (cochains k C) n →ₗ[k] (Algebraic.Homology C n →ₗ[k] k) :=
  (cycleBoundaries (cochains k C) n).liftQ (onCycles k C n) (by
    rintro a ⟨b, hb⟩
    apply (cycleBoundaries C n).quot_hom_ext
    intro z
    change ((cochains k C).d ((ComplexShape.up ℕ).prev n) n).hom b = a.val at hb
    change (show C.X n →ₗ[k] k from a.val) z.val = 0
    rw [← hb]
    change (show C.X ((ComplexShape.down ℕ).next n) →ₗ[k] k from b) ((C.d n ((ComplexShape.down ℕ).next n)).hom z.val) = 0
    rw [show (C.d n ((ComplexShape.down ℕ).next n)).hom z.val = 0 from z.property, map_zero])

/-- The same canonical arrow on the categorical homology modules. -/
def evaluation (C : ChainComplex (ModuleCat.{v} k) ℕ) (n : ℕ) :
    (cochains k C).homology n →ₗ[k] (C.homology n →ₗ[k] k) :=
  (LinearMap.lcomp k k (quotientHomologyEquiv k C n).toLinearMap).comp
    ((quotientEvaluation k C n).comp (quotientHomologyEquiv k (cochains k C) n).toLinearMap)

/-- Pullback of cochains along a chain map. -/
abbrev pullback {C D : ChainComplex (ModuleCat.{v} k) ℕ} (f : C ⟶ D) :
    cochains k D ⟶ cochains k C :=
  (P202Specs.CohomologyPairs.dualComplexFunctor k k (ComplexShape.down ℕ)).map f.op

namespace Expected

def evaluationBijective : Prop :=
  ∀ (k : Type u) [Field k] (C : ChainComplex (ModuleCat.{v} k) ℕ) (n : ℕ),
    Function.Bijective (evaluation k C n)

def evaluationFormula : Prop :=
  ∀ (k : Type u) [Field k] (C : ChainComplex (ModuleCat.{v} k) ℕ) (n : ℕ)
    (a : cycles (cochains k C) n) (z : cycles C n),
    evaluation k C n (cycleClass k (cochains k C) n a) (cycleClass k C n z) =
      (show C.X n →ₗ[k] k from a.val) z.val

def evaluationNatural : Prop :=
  ∀ (k : Type u) [Field k] {C D : ChainComplex (ModuleCat.{v} k) ℕ} (f : C ⟶ D) (n : ℕ)
    (a : (cochains k D).homology n) (z : C.homology n),
    evaluation k C n (HomologicalComplex.homologyMap (pullback k f) n a) z =
      evaluation k D n a (HomologicalComplex.homologyMap f n z)

def cyclesZero : Prop :=
  ∀ (k : Type u) [Field k] (C : ChainComplex (ModuleCat.{v} k) ℕ), cycles C 0 = ⊤

end Expected

end Top03.Products.FieldEvaluation
