import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCG
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi
import Mathlib.Analysis.Convex.StdSimplex

noncomputable section
universe u v w
open Topology P202Specs.Topology
open scoped unitInterval
namespace JointTopology.Homotopy.HCGMaps.Spec
open HCG HCG.Spec

def raiseProbesType : Prop :=
  ∀ (A : Type u) [TopologicalSpace A] [CompactlyGeneratedSpace A],
    UCompactlyGeneratedSpace.{max u v} A

def liftMapType : Prop :=
  ∀ {A : Type u} {X : Type v} [TopologicalSpace A] [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{v} A] (f : A → K X),
    Continuous f ↔ Continuous (forgetK ∘ f)

def weakType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    ∃ h : Continuous (forgetK (X := X)), HPi.Spec.weakEquivalence ⟨forgetK, h⟩

def simplicesType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
    ∃ e : C(↥(stdSimplex ℝ (Fin (n+1))), K X) ≃ C(↥(stdSimplex ℝ (Fin (n+1))), X),
      ∀ f t, e f t = forgetK (f t)

def productType : Prop :=
  ∀ (A : Type u) (B : Type v) [TopologicalSpace A] [TopologicalSpace B]
    [CompactlyGeneratedSpace A] [LocallyCompactSpace B] [T2Space B],
    Continuous (forgetK.symm : A × B → kProd A B)

def mappingType : Prop :=
  ∀ {A X : Type u} {Y : Type v} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] [CompactlyGeneratedSpace A] (f : A → mappingSpace X Y),
    Continuous f ↔ Continuous (forgetK ∘ f)

def evalType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    Continuous fun p : pathSpace X × I => forgetK p.1 p.2

def pathsType : Prop :=
  ∀ {A : Type v} {X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} A] (f : A → pathSpace X),
    Continuous f ↔ Continuous fun p : A × I => forgetK (f p.1) p.2

/-- Includes any constraints on one or both endpoints. -/
def constrainedType : Prop :=
  ∀ {A : Type v} {X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} A] (S : Set C(I, X)) (f : A → kSubspace S),
    Continuous f ↔ Continuous fun p : A × I => (forgetK (f p.1)).val p.2

def shortenType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    ∃ F : C(pathSpace X × I, pathSpace X),
      ∀ a t s, forgetK (F (a,t)) s = forgetK a (t*s)

def appendType : Prop :=
  ∀ {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [CompactlyGeneratedSpace A] (a : C(A, pathSpace X)) (h : C(A × I, X)),
    (∀ x, forgetK (a x) 1 = h (x,0)) →
    ∃ F : C(A × I, pathSpace X), (∀ x, F (x,0) = a x) ∧
      ∀ x (t s : I),
        (∀ r : I, (r : ℝ) = (1 + (t : ℝ)) * s → forgetK (F (x,t)) s = forgetK (a x) r) ∧
        (∀ r : I, (r : ℝ) = (1 + (t : ℝ)) * s - 1 → forgetK (F (x,t)) s = h (x,r))

def gluingType : Prop :=
  ∀ {A : Type u} {B : Type u} {Z : Type w}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
    [CompactlyGeneratedSpace A] (q : A → B), IsQuotientMap q →
    ∀ f : kProd B I → Z, Continuous f ↔
      Continuous fun p : kProd A I => f (forgetK.symm (q (forgetK p).1, (forgetK p).2))

/-- Arbitrary tests on the underlying lifting diagram, including boundary prescriptions. -/
def diskType : Prop :=
  ∀ {E : Type u} {B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E,B)), Continuous (fun e : K E => forgetK.symm (p (forgetK e))) ∧
    ∀ {D : Type} [TopologicalSpace D] [FirstCountableTopology D]
      (g : D → B) (P : (D → E) → Prop),
      Continuous g ↔ Continuous (forgetK.symm ∘ g) ∧
        ((∃ f : C(D,E), p ∘ f = g ∧ P f) ↔
          ∃ f : C(D,K E), (fun d => forgetK.symm (p (forgetK (f d)))) =
            forgetK.symm ∘ g ∧ P (forgetK ∘ f))

end JointTopology.Homotopy.HCGMaps.Spec
