import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum_Suspension
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import Mathlib.Algebra.Field.ZMod

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory Opposite HomologicalComplex
open JointGeometry.Spectra.Specs JointGeometry.Homology.Specs
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.SpaceCofibers.Specs (pullback)
open P202Specs.UniversalCoefficientsCohomology (evaluation)
open JointGeometry.CellularSpectrum.Suspension.Specs
open scoped unitInterval

universe u

namespace JointGeometry.StableCoefficients.StagePairing.Specs

def reducedFieldEvaluation (X : TopCat.{u}) (q : ℤ) :
    reducedHC F₂ X q ≃ₗ[F₂] (reducedH F₂ X q →ₗ[F₂] F₂) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  LinearEquiv.ofBijective (evaluation F₂ F₂ ((reducedChains F₂).obj X) q)
    (P202.UniversalCoefficients.evaluation_bijective F₂ _ q)

def stageEvaluation (D : JointGeometry.EM.Specs.Family.{u}) (X : BasedCW.{u}) (n : ℕ) :
    basedHomotopyClasses X.toBasedSpace (D.K n).toBasedSpace ≃
      (reducedH F₂ X.space n →ₗ[F₂] F₂) :=
  ((D.represents n X).choose).trans (reducedFieldEvaluation X.space n).toEquiv

/-- A cohomological suspension and a positive-prism suspension are paired. -/
def suspensionPairing : Prop :=
  ∀ (D : JointGeometry.EM.Specs.Family.{u}) (X : BasedCW.{u}) (q : ℤ)
    (s : reducedH F₂ X.space q ⟶ reducedH F₂ (suspension X.toBasedSpace).space (q + 1)),
    Realizes F₂ s → ∀ a : reducedHC F₂ X.space q,
    (reducedFieldEvaluation (suspension X.toBasedSpace).space (q + 1)
      ((D.suspensionIso X q).hom a)).comp s.hom = reducedFieldEvaluation X.space q a

/-- The pinch concatenates the cylinder representatives in their time order. -/
def PinchConcatenates {X T : BasedSpace.{u}} (f g h : BasedMap (suspension X) T) : Prop :=
  ∀ (t : I) (x : X),
    h (suspMk X t x) = if ht : (t : ℝ) ≤ 1 / 2 then
      f (suspMk X ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ x)
    else
      g (suspMk X ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2, lt_of_not_ge ht]⟩ x)

/-- Regrading changes the signs on adjacent differentials and retains cycles. -/
def IsStageRegrading (E : Spectrum.{u}) (n : ℕ) (k : ℤ)
    (e : ((JointGeometry.StableChains.Specs.chainsDiagram F₂ E).obj n).homology k ≅
      reducedH F₂ (E.stage n).space (k + n)) : Prop :=
  ∀ (z : (chain F₂ (E.stage n)).X (k+n))
    (hz : (chain F₂ (E.stage n)).d (k+n) (k+n-1) z = 0)
    (hz' : ((JointGeometry.StableChains.Specs.chainsDiagram F₂ E).obj n).d k (k-1) z = 0),
    e.hom (((JointGeometry.StableChains.Specs.chainsDiagram F₂ E).obj n).homologyπ k
      (((JointGeometry.StableChains.Specs.chainsDiagram F₂ E).obj n).cyclesMk z (k-1) (by simp) hz')) =
      classOf F₂ (k+n) z hz

def stageTransitionPairing : Prop :=
  ∀ (E : Spectrum.{u}) (n : ℕ) (k : ℤ)
    (e : ((JointGeometry.StableChains.Specs.chainsDiagram F₂ E).obj n).homology k ≅
      reducedH F₂ (E.stage n).space (k + n))
    (e' : ((JointGeometry.StableChains.Specs.chainsDiagram F₂ E).obj (n+1)).homology k ≅
      reducedH F₂ (E.stage (n+1)).space (k + ((n+1 : ℕ) : ℤ))),
    IsStageRegrading E n k e → IsStageRegrading E (n+1) k e' →
    ∀ (s : reducedH F₂ (E.stage n).space (k+n) ⟶
      reducedH F₂ (suspension (E.stage n)).space (k+n+1)),
    Realizes F₂ s →
    e.inv ≫ homologyMap ((JointGeometry.StableChains.Specs.chainsDiagram F₂ E).map
        (homOfLE (Nat.le_succ n))) k ≫ e'.hom ≫
      eqToHom (congrArg (reducedH F₂ (E.stage (n+1)).space)
        (show k + ((n+1 : ℕ) : ℤ) = k+n+1 by omega)) =
    s ≫ homologyMapOf F₂ (E.structureMap n) (k+n+1)

def stageRegradingExists : Prop :=
  ∀ (E : Spectrum.{u}) (n : ℕ) (k : ℤ),
    ∃ e, IsStageRegrading E n k e

namespace Expected

def reducedFieldEvaluation_type := ∀ (X : TopCat.{u}) (q : ℤ),
  reducedHC F₂ X q ≃ₗ[F₂] (reducedH F₂ X q →ₗ[F₂] F₂)

def reducedFieldEvaluation_correct : Prop :=
  ∀ (X : TopCat.{u}) (q : ℤ) (a : reducedHC F₂ X q),
    reducedFieldEvaluation X q a = evaluation F₂ F₂ ((reducedChains F₂).obj X) q a

def reducedFieldEvaluation_natural : Prop :=
  ∀ {X Y : BasedSpace.{u}} (f : BasedMap X Y) (q : ℤ) (a : reducedHC F₂ Y.space q),
    reducedFieldEvaluation X.space q (pullback F₂ q f a) =
      (reducedFieldEvaluation Y.space q a).comp
        ((reducedHomologyFunctor F₂ q).map (TopCat.ofHom f.hom)).hom

def representedStageEvaluation_type := ∀ (D : JointGeometry.EM.Specs.Family.{u}) (X : BasedCW.{u}) (n : ℕ),
  basedHomotopyClasses X.toBasedSpace (D.K n).toBasedSpace ≃
    (reducedH F₂ X.space n →ₗ[F₂] F₂)

def representedStageEvaluation_class : Prop :=
  ∀ (D : JointGeometry.EM.Specs.Family.{u}) (X : BasedCW.{u}) (n : ℕ)
    (f : BasedMap X.toBasedSpace (D.K n).toBasedSpace),
    stageEvaluation D X n (Quotient.mk _ f) =
      reducedFieldEvaluation X.space n (pullback F₂ n f (D.universal n))

def representedStageEvaluation_natural : Prop :=
  ∀ (D : JointGeometry.EM.Specs.Family.{u}) {X Y : BasedCW.{u}} (n : ℕ)
    (f : BasedMap X.toBasedSpace Y.toBasedSpace) (g : BasedMap Y.toBasedSpace (D.K n).toBasedSpace),
    stageEvaluation D X n (Quotient.mk _ (g.comp f)) =
      (stageEvaluation D Y n (Quotient.mk _ g)).comp
        ((reducedHomologyFunctor F₂ n).map (TopCat.ofHom f.hom)).hom

def representedSuspensionPairing : Prop :=
  ∀ (D : JointGeometry.EM.Specs.Family.{u}) (X Y : BasedCW.{u})
    (e : suspension X.toBasedSpace = Y.toBasedSpace) (n : ℕ)
    (f : BasedMap X.toBasedSpace (D.K n).toBasedSpace)
    (s : reducedH F₂ X.space n ⟶ reducedH F₂ (suspension X.toBasedSpace).space ((n : ℤ)+1)),
    Realizes F₂ s →
    (stageEvaluation D Y (n+1)
      (Quotient.mk _ (e ▸ ((D.sigma n).comp (suspMap f))))).comp
      (s ≫ eqToHom (show reducedH F₂ (suspension X.toBasedSpace).space ((n : ℤ)+1) =
        reducedH F₂ Y.space ((n+1 : ℕ) : ℤ) by
          rw [show ((n+1 : ℕ) : ℤ) = (n : ℤ)+1 by omega, e])).hom =
      stageEvaluation D X n (Quotient.mk _ f)

def pinchConcatenates_iff : Prop :=
  ∀ {X T : BasedSpace.{u}} (f g h : BasedMap (suspension X) T),
    PinchConcatenates f g h ↔ ∀ x,
      JointGeometry.EMSpaces.Specs.loopAdjoint h x =
        (JointGeometry.EMSpaces.Specs.loopAdjoint f x).trans
          (JointGeometry.EMSpaces.Specs.loopAdjoint g x)

def existsPinchConcatenation : Prop :=
  ∀ {X T : BasedSpace.{u}} (f g : BasedMap (suspension X) T),
    ∃ h, PinchConcatenates f g h

def pinchPairing : Prop :=
  ∀ (D : JointGeometry.EM.Specs.Family.{u}) {X : BasedSpace.{u}} (Y : BasedCW.{u})
    (e : suspension X = Y.toBasedSpace) (n : ℕ)
    (f g h : BasedMap Y.toBasedSpace (D.K n).toBasedSpace),
    PinchConcatenates (e.symm ▸ f) (e.symm ▸ g) (e.symm ▸ h) →
    stageEvaluation D Y n (Quotient.mk _ h) =
      stageEvaluation D Y n (Quotient.mk _ f) + stageEvaluation D Y n (Quotient.mk _ g)

end Expected
end JointGeometry.StableCoefficients.StagePairing.Specs
