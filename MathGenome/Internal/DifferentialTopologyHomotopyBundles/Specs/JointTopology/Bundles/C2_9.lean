import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineValue

noncomputable section
open CategoryTheory P202Specs.CohomologyPairs P202Specs.LocalOrientation
open Top03Specs.LocalSingular (vertex)
namespace JointTopology.Bundles.LineEuler
open LineClass LineSpaces P202.Cellular EulerSpec BOrientationSpec LocalSystems
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [-instance] AddCommGroup.toIntModule
variable {X : Type} [TopologicalSpace X]

/-- Read a twisted Euler cocycle on each singular simplex after applying
the indicated map of integral local systems. -/
def Reads (V : VBundle ℝ X) (R : Type) [CommRing R] (n : ℕ)
    (h : V.rank = n) (hr : 0 < V.rank) (O : Orientation V)
    (φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R))
    (e : LineClass.H R n X) : Prop :=
  ∀ a : ThomSpec.cycles ℤ (base X) O.system V.rank,
    Submodule.Quotient.mk a = integralEuler V O hr →
    ∃ z : ((ordinaryCochains R R (TopCat.of X)).sc (V.rank : ℤ)).g.hom.ker,
      Submodule.Quotient.mk z = cohomologyQuotientEquiv R _ _ (h.symm ▸ e :
        LineClass.H R V.rank X) ∧
      ∀ s, ordinaryCochainsEquiv R R (TopCat.of X) V.rank z.val (Finsupp.single s 1) =
        φ.app ⟨vertex s 0⟩ (a.val.val s)

def RealEuler (V : VBundle ℝ X) (h : V.rank = 1) (e : LineClass.H (ZMod 2) 1 X) : Prop :=
  ∀ O : Orientation V,
    ∃ φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2)),
      (∀ x a, IsGenerator ℤ a → φ.app ⟨x⟩ (O.fiber x a) = (1 : ZMod 2)) ∧
      Reads V (ZMod 2) 1 h (by omega) O φ e

/-- A positive frame takes the ordered real coordinate vectors to v and i v. -/
def Positive (V : VBundle ℂ X) (x : X) (b : Frame V.underlyingReal x) : Prop :=
  ∃ (v : V.E x), v ≠ 0 ∧ ∀ z,
    b z = (∑ i : Fin V.underlyingReal.rank,
      (if i.val = 0 then (z i : ℂ) else (z i : ℂ) * Complex.I)) • v

def ComplexEuler (V : VBundle ℂ X) (_ : V.rank = 1) (e : LineClass.H ℤ 2 X) : Prop :=
  ∃ h : V.underlyingReal.rank = 2, ∀ O : Orientation V.underlyingReal,
    ∃ φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ ℤ),
      (∀ x b, Positive V x b → ∀ a, LinearSignSpec.Oriented ℤ b 1 a →
        φ.app ⟨x⟩ (O.fiber x a) = (1 : ℤ)) ∧
      Reads V.underlyingReal ℤ 2 h (by omega) O φ e

def Conjugate (V W : VBundle ℂ X) : Prop :=
  ∃ i : V.underlyingReal.Iso W.underlyingReal,
    ∀ x (c : ℂ) (v : V.E x), i.equiv x (c • v) = (fun w : W.E x => star c • w) (i.equiv x v)

abbrev Classes (K R : Type) [RCLike K] [CommRing R] (q : ℤ) :=
  ∀ {Y : Type} [TopologicalSpace Y], (V : VBundle K Y) → V.rank = 1 → LineClass.H R q Y

def realType : Prop :=
  ∃ E : Classes ℝ (ZMod 2) 1,
    (∀ {Y : Type} [TopologicalSpace Y] (V : VBundle ℝ Y) (h : V.rank = 1),
      RealEuler V h (E V h) ∧
      (∃ d, E V.dual d = E V h) ∧
      ∀ (W : VBundle ℝ Y) (k : W.rank = 1), ∃ t, E (V.tensor W) t = E V h + E W k) ∧
    ∃ w, res ℝ (ZMod 2) 1 w ≠ 0 ∧
      Classifies w (fun V h => E V h) ∧ AdditiveLaws (fun V h => E V h)

def complexType : Prop :=
  ∃ E : Classes ℂ ℤ 2,
    (∀ {Y : Type} [TopologicalSpace Y] (V : VBundle ℂ Y) (h : V.rank = 1),
      ComplexEuler V h (E V h) ∧
      (∃ d, E V.dual d = -E V h) ∧
      (∀ (W : VBundle ℂ Y) (k : W.rank = 1), Conjugate V W → E W k = -E V h) ∧
      ∀ (W : VBundle ℂ Y) (k : W.rank = 1), ∃ t, E (V.tensor W) t = E V h + E W k) ∧
    ∃ a, Classifies a (fun V h => E V h) ∧ AdditiveLaws (fun V h => E V h) ∧
      ∃ g, fundamental g ∧ eval (res ℂ ℤ 2 a) g = -1 ∧
        ∀ (T : VBundle ℂ (Infinite ℂ)), Taut T → T.rank = 1 →
          ∃ d, eval (E (T.pullback (incl ℂ)).dual d) g = 1
end JointTopology.Bundles.LineEuler
