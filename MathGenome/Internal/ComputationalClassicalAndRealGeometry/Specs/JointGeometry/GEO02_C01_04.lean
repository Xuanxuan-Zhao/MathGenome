import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_01
import Mathlib.RingTheory.Localization.FractionRing

namespace Specs.GEO02.PseudoDivision

open JointGeometry Polynomial

universe u

variable {R : Type u} [CommRing R] [IsDomain R]

noncomputable def exponent (f g : Polynomial R) : ℕ := by
  classical
  exact if f = 0 then 0 else f.natDegree + 1 - g.natDegree

noncomputable def scale (f g : Polynomial R) : Polynomial R :=
  C g.leadingCoeff ^ exponent f g

def IsDivision (f g : Polynomial R) (qr : Polynomial R × Polynomial R) : Prop :=
  scale f g * f = qr.1 * g + qr.2 ∧ qr.2.degree < g.degree

def Exact (f g : Polynomial R) (qr : Polynomial R × Polynomial R) : Prop :=
  IsDivision f g qr ∧
    (∀ other, IsDivision f g other → other = qr) ∧
    (g.map (algebraMap R (FractionRing R)) ∣ f.map (algebraMap R (FractionRing R)) ↔
      qr.2 = 0) ∧
    (g ∣ f ↔ qr.2 = 0 ∧ ∃ q₀ : Polynomial R, qr.1 = scale f g * q₀)

def pseudoDivision : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] (f g : Polynomial R),
    g ≠ 0 → ∃ qr, Exact f g qr

abbrev Stored {R : Type u} [CommRing R] (E : EffectiveRing R) (order : StorageOrder 1) :=
  {s : SparseStorage 1 // s.Valid E.toScalarCoding order}

/-- A finite-list procedure on valid inputs. The computation is total even on a zero
divisor input polynomial, where the specification gives no guarantee. -/
def Procedure : Type (u + 1) :=
  ∀ {R : Type u} [CommRing R] (E : EffectiveRing R) (order : StorageOrder 1),
    Stored E order → Stored E order → Stored E order × Stored E order

def procedureCorrect (divide : Procedure.{u}) : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] (E : EffectiveRing R) (order : StorageOrder 1)
    (f g : Stored E order),
    let F := f.val.denoteUnivariate E.toScalarCoding
    let G := g.val.denoteUnivariate E.toScalarCoding
    let qr := divide E order f g
    G ≠ 0 → Exact F G
      (qr.1.val.denoteUnivariate E.toScalarCoding, qr.2.val.denoteUnivariate E.toScalarCoding)

def effectivePseudoDivision : Prop :=
  ∃ divide : Procedure.{u}, procedureCorrect divide

end Specs.GEO02.PseudoDivision
