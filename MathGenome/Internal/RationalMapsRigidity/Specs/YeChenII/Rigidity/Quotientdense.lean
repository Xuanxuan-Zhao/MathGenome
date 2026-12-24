import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHyper
import Mathlib.Topology.Constructions

noncomputable section

namespace YeChenII.QuotientdenseSpec

open DiskSpec (S)
open RatdefsSpec (Rat ratTopology)
open DegreeDefsSpec (localDegree)
open CyclesSpec (Cycle cycleMultiplier TendsToCycle)
open ClHyperSpec (Hyperbolic)
open D12Complex.Mobius (Coefficients Regular mobiusMap inverseCoefficients)

/-- A specified regular Möbius map intertwines two rational maps. -/
def Conjugates {d e : ℕ} (M : Coefficients) (f : Rat d) (g : Rat e) : Prop :=
  Regular M ∧ mobiusMap M ∘ f.val = g.val ∘ mobiusMap M

def MobiusConjugate {d : ℕ} (f g : Rat d) : Prop :=
  ∃ M : Coefficients, Conjugates M f g

/-- The implementation proves that the generating relation is already an equivalence. -/
def conjugacySetoid (d : ℕ) : Setoid (Rat d) :=
  Relation.EqvGen.setoid MobiusConjugate

def Moduli (d : ℕ) := Quotient (conjugacySetoid d)

def moduliClass {d : ℕ} : Rat d → Moduli d := Quotient.mk (conjugacySetoid d)

instance moduliTopology (d : ℕ) : TopologicalSpace (Moduli d) :=
  TopologicalSpace.coinduced moduliClass (ratTopology d)

def hyperbolicClasses (d : ℕ) : Set (Moduli d) :=
  moduliClass '' {f : Rat d | Hyperbolic f}

def moduliClass_eq_iff_type : Prop :=
  ∀ {d : ℕ} (f g : Rat d), moduliClass f = moduliClass g ↔ MobiusConjugate f g

def mobius_conjugate_degree_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (M : Coefficients), Regular M →
    (∃ g : Rat d, g.val = mobiusMap M ∘ f.val ∘ mobiusMap (inverseCoefficients M)) ∧
    ∀ {e : ℕ} (g : Rat e), Conjugates M f g → e = d

def mobius_conjugate_localDegree_type : Prop :=
  ∀ {d e : ℕ} {f : Rat d} {g : Rat e} {M : Coefficients},
    Conjugates M f g → ∀ x : S, localDegree g.val (mobiusMap M x) = localDegree f.val x

def mobius_conjugate_cycle_type : Prop :=
  ∀ {d e : ℕ} {f : Rat d} {g : Rat e} {M : Coefficients},
    Conjugates M f g → ∀ C : Cycle f, ∃ D : Cycle g,
      D.val = mobiusMap M '' C.val ∧
      ‖cycleMultiplier D‖ = ‖cycleMultiplier C‖ ∧
      ∀ z : S, TendsToCycle (mobiusMap M z) D ↔ TendsToCycle z C

def mobius_conjugate_hyperbolic_type : Prop :=
  ∀ {d e : ℕ} {f : Rat d} {g : Rat e} {M : Coefficients},
    Conjugates M f g → (Hyperbolic f ↔ Hyperbolic g)

def hyperbolic_classes_dense_type : Prop :=
  ∀ d : ℕ, 2 ≤ d → Dense (hyperbolicClasses d)

end YeChenII.QuotientdenseSpec
