import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMRing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Telescope

noncomputable section

open CategoryTheory
open Specs.JointGeometry.GEO13 (AdmissibleSequence weight)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.SpaceCofibers.Specs (pullback)
open JointGeometry.Spectra.Specs
open JointGeometry.EM.Specs

namespace JointGeometry.StableBasis.Specs

abbrev Index (q : ℕ) := {I : AdmissibleSequence // weight I = q}

abbrev Stage (D : Family.{u}) (n : ℕ) (q : ℤ) :=
  reducedHC F₂ (D.K n).space ((n : ℤ) + q)

/-- Pullback along the representing spectrum's structure map, followed by
the inverse of the normalized cohomology suspension isomorphism. -/
def transition (D : Family.{u}) (n : ℕ) (q : ℤ) : Stage D (n + 1) q ⟶ Stage D n q :=
  let h : ((n + 1 : ℕ) : ℤ) + q = ((n : ℤ) + q) + 1 := by push_cast; omega
  (eqToIso (congrArg (reducedHC F₂ (D.K (n + 1)).space) h)).hom ≫
    pullback F₂ (((n : ℤ) + q) + 1) (D.sigma n) ≫ (D.suspensionIso (D.K n) (n + q)).inv

/-- Apply the reduced squares from the last entry to the first entry. -/
def iterate (U : ReducedFamily.{u}) (X : TopCat.{u}) (n : ℕ)
    (x : reducedHC F₂ X n) : (I : List ℕ) → reducedHC F₂ X ((n + I.sum : ℕ) : ℤ)
  | [] => x
  | j :: I =>
    let h : (n + I.sum) + j = n + (j :: I).sum := by simp; omega
    cast (congrArg (fun k : ℕ => (reducedHC F₂ X (k : ℤ) : Type u)) h)
      (U X (n + I.sum) j (iterate U X n x I))

def stageMonomial (D : Family.{u}) (U : ReducedFamily.{u})
    (n q : ℕ) (I : Index q) : Stage D n q :=
  cast (congrArg (fun k : ℤ => (reducedHC F₂ (D.K n).space k : Type u))
    (by rw [← Nat.cast_add]; exact_mod_cast congrArg (n + ·) I.property))
      (iterate U (D.K n).space n (D.universal n) I.val.val)

abbrev HClass (S : ShiftModel.{u}) (D : Family.{u}) (q : ℤ) :=
  ShiftedClass S D (spectrum D) q

/-- The universal class as a map out of the suspension spectrum. -/
def universalStable (S : ShiftModel.{u}) (D : Family.{u}) (n : ℕ) :
    ShiftedClass S D (convenientSuspensionSpectrum (D.K n)) n :=
  shiftedClassEquiv S D _ n (classOfMap D (D.K n) n (BasedMap.id _))

abbrev ShiftedComparison (S : ShiftModel.{u}) (D : Family.{u}) :=
  ∀ (X : BasedCW.{u}) (q : ℤ),
    ShiftedClass S D (convenientSuspensionSpectrum X) q ≃ reducedHC F₂ X.space q

def Normalized {S : ShiftModel.{u}} {D : Family.{u}} (c : ShiftedComparison S D) : Prop :=
  ∀ (X : BasedCW.{u}) (n : ℕ) (f : BasedMap X.toBasedSpace (D.K n).toBasedSpace),
    c X n (shiftedClassEquiv S D _ n (classOfMap D X n f)) =
      pullback F₂ n f (D.universal n)

/-- Evaluate a stable map on the fundamental class, with the ordinary comparison
calibrated on strict representing maps. -/
def evaluate {S : ShiftModel.{u}} {D : Family.{u}} (c : ShiftedComparison S D)
    (n : ℕ) (q : ℤ) (a : HClass S D q) : Stage D n q :=
  c (D.K n) (n + q)
    (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum (D.K n))) (add_comm q n))
      (operationAction S D a (universalStable S D n)))

def stableMonomial {S : ShiftModel.{u}} {D : Family.{u}} (sq : ∀ j : ℕ, HClass S D j) :
    (I : List ℕ) → HClass S D (I.sum : ℤ)
  | [] => operationUnit S D
  | j :: I =>
    cast (congrArg (HClass S D) (by simp [List.sum_cons, Nat.cast_add]))
      (operationAction S D (sq j) (stableMonomial sq I))

namespace Expected

def stageBasis : Prop :=
  ∀ (D : Family.{0}) (T : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
    (R : RelativeFamily.{0}) (U : ReducedFamily.{0}),
    Coherent T → IsAlexanderWhitney (T 0) → Laws T A R U →
    ∀ n q : ℕ, q < n →
      ∃ b : Module.Basis (Index q) F₂ (Stage D n q), ∀ I, b I = stageMonomial D U n q I

/-- The two rows needed for the telescope comparison stabilize in the stated
range, including integer operation degrees below zero. -/
def transitionIsomorphisms : Prop :=
  ∀ (D : Family.{0}) (q : ℤ) (n : ℕ), max q 0 < n →
    IsIso (transition D n q) ∧ IsIso (transition D n (q - 1))

def stableValue : Prop :=
  ∀ (S : ShiftModel.{0}) (D : Family.{0}),
    ∃ c : ShiftedComparison S D, Normalized c ∧
      (∀ (q : ℤ) (n : ℕ) (a : HClass S D q),
        transition D n q (evaluate c (n+1) q a) = evaluate c n q a) ∧
      (∀ (q : ℤ) (n : ℕ), max q 0 < n → Function.Bijective (evaluate c n q)) ∧
      (∀ q : ℤ, q < 0 → Subsingleton (HClass S D q))

/-- The basis elements are compositions in the stable localization. Their action
on ordinary cohomology recovers the iterated squares, including the empty list. -/
def operationBasis : Prop :=
  ∀ (D : Family.{0}) (T : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
    (R : RelativeFamily.{0}) (U : ReducedFamily.{0}),
    Coherent T → IsAlexanderWhitney (T 0) → Laws T A R U →
    ∃ (S : ShiftModel.{0}) (c : ShiftedComparison S D)
      (G : ∀ (E : ConvenientSpectrum.{0}) (q : ℤ), AddCommGroup (ShiftedClass S D E q))
      (V : ∀ (E : ConvenientSpectrum.{0}) (q : ℤ), letI := G E q
        Module F₂ (ShiftedClass S D E q))
      (sq : ∀ j : ℕ, HClass S D j),
      Normalized c ∧
      (∀ (E : ConvenientSpectrum.{0}) (p q : ℤ),
        letI := G (spectrum D) p
        letI := G E q
        letI := G E (p + q)
        letI := V (spectrum D) p
        letI := V E q
        letI := V E (p + q)
        ∃ b : HClass S D p →ₗ[F₂] ShiftedClass S D E q →ₗ[F₂] ShiftedClass S D E (p + q),
          ∀ a x, b a x = operationAction S D a x) ∧
      (∀ (X : BasedCW.{0}) (n : ℕ) (I : List ℕ)
        (x : ShiftedClass S D (convenientSuspensionSpectrum X) n),
        c X ((n + I.sum : ℕ) : ℤ)
          (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X))
            (by simp [Nat.cast_add, add_comm]))
              (operationAction S D (stableMonomial sq I) x)) =
          iterate U X.space n (c X n x) I) ∧
      (∀ q : ℕ,
        letI := G (spectrum D) q
        letI := V (spectrum D) q
        ∃ b : Module.Basis (Index q) F₂ (HClass S D q), ∀ I,
          b I = cast (congrArg (HClass S D) (congrArg Nat.cast I.property))
            (stableMonomial sq I.val.val))

end Expected
end JointGeometry.StableBasis.Specs
