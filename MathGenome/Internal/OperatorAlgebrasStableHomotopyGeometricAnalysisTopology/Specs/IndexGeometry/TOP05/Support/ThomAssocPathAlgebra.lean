import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocGlue

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.PathAlgebra
open ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable [ModelCategory Sp.{0}] {V X Y : Sp.{0}} (K : PathObject V)
  {a b c d : X ⟶ V}

def Relative (h k : K.RightHomotopy a b) : Prop :=
  ∃ (D : Cylinder X), D.IsVeryGood ∧ ∃ H : K.RightHomotopy (D.π ≫ a) (D.π ≫ b),
    D.i₀ ≫ H.h = h.h ∧ D.i₁ ≫ H.h = k.h

def Path (a b : X ⟶ V) := Quot (@Relative _ V X K a b)

def cls (h : K.RightHomotopy a b) : Path K a b := Quot.mk _ h

def ident (a : X ⟶ V) : Path K a a := cls K (.refl K a)

def pre (u : Y ⟶ X) {a' b' : Y ⟶ V} (ea : u ≫ a = a') (eb : u ≫ b = b')
    (h : K.RightHomotopy a b) : K.RightHomotopy a' b' :=
  ⟨u ≫ h.h, by rw [Category.assoc,h.h₀,ea], by rw [Category.assoc,h.h₁,eb]⟩

def res (u : Y ⟶ X) {a' b' : Y ⟶ V} (ea : u ≫ a = a') (eb : u ≫ b = b')
    (x : Path K a b) : Path K a' b' := cls K (pre K u ea eb (Quot.out x))

variable [K.IsVeryGood]

/-- Replace the constant section of the input path object before comparing with K. -/
abbrev span (J : PathObject V) := factorizationData (cofibrations _) (trivialFibrations _) J.ι

omit [K.IsVeryGood] in
theorem compareSq (J : PathObject V) : CommSq K.ι (span J).i K.p ((span J).p ≫ J.p) := by
  constructor
  rw [← Category.assoc,(span J).fac]
  apply prod.hom_ext <;> simp

def normalize [IsCofibrant X] (J : PathObject V) (h : J.RightHomotopy a b) :
    K.RightHomotopy a b := by
  have sq : CommSq (initial.to _) (initial.to X) (span J).p h.h := ⟨Subsingleton.elim _ _⟩
  have : WeakEquivalence (span J).i := weakEquivalence_of_postcomp_of_fac (span J).fac
  have e := (compareSq K J).fac_right
  refine ⟨sq.lift ≫ (compareSq K J).lift, ?_, ?_⟩
  · simpa only [Category.assoc, PrepathObject.p_fst, PrepathObject.p_snd, reassoc_of% sq.fac_right,h.h₀,h.h₁] using congrArg (fun t => sq.lift ≫ t ≫ prod.fst) e
  · simpa only [Category.assoc, PrepathObject.p_fst, PrepathObject.p_snd, reassoc_of% sq.fac_right,h.h₀,h.h₁] using congrArg (fun t => sq.lift ≫ t ≫ prod.snd) e

variable [IsFibrant V] [IsCofibrant X]

def comp (x : Path K a b) (y : Path K b c) : Path K a c :=
  cls K (normalize K (K.trans K) (PathObject.RightHomotopy.trans (Quot.out x) (Quot.out y)))

def inv (x : Path K a b) : Path K b a :=
  cls K (normalize K K.symm (PathObject.RightHomotopy.symm (Quot.out x)))

open TelescopeSpec (next step)
variable (Z : Glue.SeqDiagram) (f g : Z ⟶ (Functor.const _).obj V)

omit [ModelCategory Sp] [IsFibrant V] in
lemma edge (i) : Z.map (step i) ≫ f.app (next i) = f.app i :=
  (f.naturality (step i)).trans (Category.comp_id _)

def restrictStep (i) := res K (Z.map (step i)) (edge Z f i) (edge Z g i)

variable [∀ i, IsCofibrant (Z.obj i)]
  (h : ∀ i, K.RightHomotopy (f.app i) (g.app i))

def Corrections : Prop :=
  ∃ l : ∀ i, Path K (f.app i) (f.app i), ∀ i,
    comp K (l i) (comp K (cls K (h i))
      (inv K (restrictStep K Z f g i (cls K (h (next i)))))) =
        restrictStep K Z f f i (l (next i))

namespace Spec
def signature {α : Sort*} (_ : α) := α
def RelativeType := signature (@Relative)
def PathType := signature (@Path)
def clsType := signature (@cls)
def identType := signature (@ident)
def compType := signature (@comp)
def invType := signature (@inv)
def resType := signature (@res)
def restrictStepType := signature (@restrictStep)
def CorrectionsType := signature (@Corrections)

def related : Prop := ∀ [ModelCategory Sp.{0}] {V X : Sp.{0}} (K : PathObject V)
    [K.IsVeryGood] [IsCofibrant X] {a b : X ⟶ V} (h k : K.RightHomotopy a b),
    cls K h = cls K k → Glue.Related K h.h k.h

def laws : Prop := ∀ [ModelCategory Sp.{0}] {V X : Sp.{0}} (K : PathObject V)
    [K.IsVeryGood] [IsFibrant V] [IsCofibrant X] {a b c d : X ⟶ V}
    (x : Path K a b) (y : Path K b c) (z : Path K c d),
    comp K (comp K x y) z = comp K x (comp K y z) ∧
    comp K (ident K a) x = x ∧ comp K x (ident K b) = x ∧
    comp K x (inv K x) = ident K a ∧ comp K (inv K x) x = ident K b

def restriction : Prop := ∀ [ModelCategory Sp.{0}] {V X Y : Sp.{0}} (K : PathObject V)
    [K.IsVeryGood] [IsFibrant V] [IsCofibrant X] [IsCofibrant Y] {a b c : X ⟶ V}
    (u : Y ⟶ X) {a' b' c' : Y ⟶ V} (ea : u ≫ a = a') (eb : u ≫ b = b')
    (ec : u ≫ c = c') (x : Path K a b) (y : Path K b c) (p : K.RightHomotopy a b),
    res K u ea eb (cls K p) = cls K (pre K u ea eb p) ∧
    res K u ea ec (comp K x y) = comp K (res K u ea eb x) (res K u eb ec y) ∧
    res K u eb ea (inv K x) = inv K (res K u ea eb x) ∧
    res K u ea ea (ident K a) = ident K a'

def corrections_iff : Prop := ∀ [ModelCategory Sp.{0}] {V : Sp.{0}} (K : PathObject V)
    [K.IsVeryGood] [IsFibrant V] (Z : Glue.SeqDiagram) (f g : Z ⟶ (Functor.const _).obj V)
    [∀ i, IsCofibrant (Z.obj i)] (h : ∀ i, K.RightHomotopy (f.app i) (g.app i)),
    Corrections K Z f g h ↔ ∃ x : ∀ i, Path K (f.app i) (g.app i),
      ∀ i, restrictStep K Z f g i (x (next i)) = x i

def corrections_paths : Prop := ∀ [ModelCategory Sp.{0}] {V : Sp.{0}} (K : PathObject V)
    [K.IsVeryGood] [IsFibrant V] (Z : Glue.SeqDiagram) (f g : Z ⟶ (Functor.const _).obj V)
    [∀ i, IsCofibrant (Z.obj i)] (h : ∀ i, K.RightHomotopy (f.app i) (g.app i)),
    Corrections K Z f g h → ∃ t : ∀ i, K.RightHomotopy (f.app i) (g.app i),
      ∀ i, Glue.Related K (t i).h (Z.map (step i) ≫ (t (next i)).h)
end Spec
end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.PathAlgebra
