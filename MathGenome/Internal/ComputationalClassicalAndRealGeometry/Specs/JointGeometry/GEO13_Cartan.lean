import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Squares
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpaceCofibers_ConeGeometry
import Mathlib.Algebra.BigOperators.NatAntidiagonal

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Opposite
open JointGeometry.Homology.Specs JointGeometry.Squares.Specs
open JointGeometry.HigherDiagonals.Specs (F₂ Operation Coherent IsAlexanderWhitney)
open JointGeometry.Spectra.Specs (BasedCW BasedSpace BasedMap suspension suspMap)
open JointGeometry.SpaceCofibers.Specs (pullback PairConnecting reducedPairSequence)
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.CohomologyPairs (cochainSequence dualComplexFunctor)
open P202Specs.ChainLES (DegreewiseShortExact connecting)

universe w

namespace JointGeometry.Cartan.Specs

def regrade (V : ℤ → Type w) {p q : ℕ} (h : p = q) : V p → V q :=
  fun x => cast (congrArg V (congrArg (fun k : ℕ => (k : ℤ)) h)) x

abbrev CartanIndex (j : ℕ) := {i : ℕ × ℕ // i ∈ Finset.antidiagonal j}

theorem cartanDegree (p q j : ℕ) (i : CartanIndex j) :
    (p+i.val.1)+(q+i.val.2) = (p+q)+j := by
  have hi := Finset.mem_antidiagonal.mp i.property
  omega

/-- Cartan for the exterior product on ordinary singular cohomology. -/
def External (A : AbsoluteFamily.{w}) : Prop :=
  ∀ (X Y : TopCat.{w}) (p q j : ℕ) (a : HC F₂ X p) (b : HC F₂ Y q),
    A (productSpace X Y) (p+q) j (cohomologyCross F₂ X Y p q a b) =
      Finset.sum (Finset.antidiagonal j).attach (fun i : CartanIndex j =>
        regrade (fun n => (HC F₂ (productSpace X Y) n : Type w)) (cartanDegree p q j i)
          (cohomologyCross F₂ X Y (p+i.val.1) (q+i.val.2)
            (A X p i.val.1 a) (A Y q i.val.2 b)))

def Internal (A : AbsoluteFamily.{w}) : Prop :=
  ∀ (X : TopCat.{w}) (p q j : ℕ) (a : HC F₂ X p) (b : HC F₂ X q),
    A X (p+q) j (cup F₂ X p q a b) =
      Finset.sum (Finset.antidiagonal j).attach (fun i : CartanIndex j =>
        regrade (fun n => (HC F₂ X n : Type w)) (cartanDegree p q j i)
          (cup F₂ X (p+i.val.1) (q+i.val.2) (A X p i.val.1 a) (A X q i.val.2 b)))

def pointPair (X : BasedSpace.{w}) : Pair.{w} := ⟨X.space, {X.point}⟩

open SpaceCofibers.Specs.ConeGeometry in
def coneToSuspensionPair (X : BasedSpace.{w}) : conePair X ⟶ pointPair (suspension X) :=
  ⟨TopCat.ofHom (toSuspension X).hom, by
    rintro _ ⟨x, rfl⟩
    exact Spectra.Specs.suspMk_eq_point (Or.inr (Or.inl rfl))⟩

open SpaceCofibers.Specs.ConeGeometry in
def coneBaseMap (X : BasedSpace.{w}) : X.space ⟶ (conePair X).sub :=
  TopCat.ofHom ⟨fun x => ⟨coneBase X x, ⟨x, rfl⟩⟩, (coneBase X).hom.continuous.subtype_mk _⟩

open SpaceCofibers.Specs.ConeGeometry SpaceCofibers.Specs.Foundations in
/-- Suspension is calibrated by the connecting map of the reduced cone pair. -/
def Suspension (U : ReducedFamily.{w}) : Prop :=
  ∃ e : ∀ (X : BasedCW.{w}) (k : ℤ),
    reducedHC F₂ X.space k ≅ reducedHC F₂ (suspension X.toBasedSpace).space (k+1),
    (∀ {X Y : BasedCW.{w}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (k : ℤ),
      pullback F₂ k f ≫ (e X k).hom = (e Y k).hom ≫ pullback F₂ (k+1) (suspMap f)) ∧
    (∀ (X : BasedCW.{w}) (k : ℤ)
      (h : DegreewiseShortExact (reducedPairSequence F₂ (conePair X.toBasedSpace))),
      ∃ c : reducedHC F₂ (suspension X.toBasedSpace).space (k+1) ≅
          reducedHCR F₂ (conePair X.toBasedSpace) (k+1),
        reducedPairProjection F₂ (pointPair (suspension X.toBasedSpace)) (k+1) ≫ c.hom =
          (reducedRelativeCohomologyFunctor F₂ (k+1)).map
            (coneToSuspensionPair X.toBasedSpace).op ∧
        (reducedCohomologyFunctor F₂ k).map (coneBaseMap X.toBasedSpace).op ≫
          (e X k).hom ≫ c.hom = connecting h k (k+1) (by simp)) ∧
    ∀ (X : BasedCW.{w}) (n j : ℕ) (a : reducedHC F₂ X.space n),
      U (suspension X.toBasedSpace).space (n+1) j ((e X n).hom a) =
        regrade (fun k => reducedHC F₂ (suspension X.toBasedSpace).space k)
          (show (n+j)+1 = (n+1)+j by omega) ((e X (n+j : ℕ)).hom (U X.space n j a))

/-- Commutation with the actual singular-cochain connecting map. -/
def Connecting (A : AbsoluteFamily.{w}) (R : RelativeFamily.{w}) : Prop :=
  ∀ (P : Pair.{w}) (h : DegreewiseShortExact (cochainSequence F₂ F₂ P))
    (n j : ℕ) (a : HC F₂ P.sub n),
    R P (n+1) j (PairConnecting F₂ P h n a) =
      regrade (fun k => HCR F₂ P k) (show (n+j)+1 = (n+1)+j by omega)
        (PairConnecting F₂ P h (n+j : ℕ) (A P.sub n j a))

namespace Expected

def externalCartan : Prop :=
  ∀ (D : ∀ i, Operation.{w} i) (A : AbsoluteFamily.{w})
      (R : RelativeFamily.{w}) (U : ReducedFamily.{w}),
    Coherent D → IsAlexanderWhitney (D 0) → Laws D A R U → External A

def internalCartan : Prop :=
  ∀ (D : ∀ i, Operation.{w} i) (A : AbsoluteFamily.{w})
      (R : RelativeFamily.{w}) (U : ReducedFamily.{w}),
    Coherent D → IsAlexanderWhitney (D 0) → Laws D A R U → Internal A

def suspensionCompatibility : Prop :=
  ∀ (D : ∀ i, Operation.{w} i) (A : AbsoluteFamily.{w})
      (R : RelativeFamily.{w}) (U : ReducedFamily.{w}),
    Coherent D → IsAlexanderWhitney (D 0) → Laws D A R U → Suspension U

def connectingCompatibility : Prop :=
  ∀ (D : ∀ i, Operation.{w} i) (A : AbsoluteFamily.{w})
      (R : RelativeFamily.{w}) (U : ReducedFamily.{w}),
    Coherent D → IsAlexanderWhitney (D 0) → Laws D A R U → Connecting A R

end Expected
end JointGeometry.Cartan.Specs
