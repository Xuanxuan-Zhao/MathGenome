import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_08_Lift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_04

namespace JointGeometry.Specs.CADAlgorithm

open CAD VariableBlocks CADLift
open CADProjection (Code)
open _root_.Specs.JointGeometry.GEO02_C05_06_Compare
open _root_.Specs.JointGeometry.GEO13_Cylinders (pointCell CylindricalLevels liftCells stackCell)
open scoped BigOperators

/-- Projection data at every level, with the derivative closure stored at
each positive level. -/
inductive ProjectionFamilies : ℕ → Type
  | zero (family : Finset (Code 0)) : ProjectionFamilies 0
  | succ {n : ℕ} (family closure : Finset (Code (n + 1)))
      (previous : ProjectionFamilies n) : ProjectionFamilies (n + 1)

def projectAll : {n : ℕ} → Finset (Code n) → ProjectionFamilies n
  | 0, fs => .zero fs
  | _ + 1, fs =>
      let step := Code.project fs
      .succ fs step.1 (projectAll step.2)

abbrev ExactCode (ctx : RationalContext rationalSubfield) :=
  {c : RawCode ctx // CodeValid ctx c}

/-- The two kinds of children of a sample. Their heights, together with the
parent's coordinates, specify their exact sample points. -/
structure FiberSamples (ctx : RationalContext rationalSubfield) where
  count : ℕ
  height : Fin count ⊕ Fin (count + 1) → ExactCode ctx

abbrev FiberSamples.Index {ctx : RationalContext rationalSubfield} (s : FiberSamples ctx) :=
  Fin s.count ⊕ Fin (s.count + 1)

/-- A finite indexed sample tree stored level by level. A leaf index gives
the entire path from the root, including the index in each stack. -/
inductive SampleLevels (ctx : RationalContext rationalSubfield) : ℕ → Type → Type 1
  | zero : SampleLevels ctx 0 Unit
  | succ {n : ℕ} {α : Type} (previous : SampleLevels ctx n α)
      (fiber : α → FiberSamples ctx) : SampleLevels ctx (n + 1) (Σ a, (fiber a).Index)

def SampleLevels.coordinates {ctx : RationalContext rationalSubfield} :
    {n : ℕ} → {α : Type} → SampleLevels ctx n α → α → Fin n → ExactCode ctx
  | 0, _, .zero, _ => Fin.elim0
  | _ + 1, _, .succ prev fiber, ⟨a, i⟩ => Fin.snoc (prev.coordinates a) ((fiber a).height i)

/-- A real point represented coordinate by coordinate by the sample. -/
def SampleLevels.RepresentsPoint {ctx : RationalContext rationalSubfield} {n : ℕ} {α : Type}
    (t : SampleLevels ctx n α) (a : α) (x : Fin n → ℝ) : Prop :=
  ∀ i, ∃ y : JointGeometry.Specs.RealAlgebraic,
    Represents ctx (t.coordinates a i).val y ∧ (y : ℝ) = x i

def zeroCell (_a : Unit) : ({pointCell ℝ} : Set (Cell 0)) :=
  ⟨pointCell ℝ, by simp⟩

def reindex {ctx : RationalContext rationalSubfield} (f : FiberSamples ctx)
    {m : ℕ} (h : f.count = m) : f.Index ≃ Fin m ⊕ Fin (m + 1) :=
  Equiv.sumCongr (finCongr h) (finCongr (congrArg (· + 1) h))

noncomputable def liftMap {ctx : RationalContext rationalSubfield} {n : ℕ} {α : Type}
    {base : Set (Cell n)} (f : α → base) (s : ∀ c : base, Stack c.val)
    (fiber : α → FiberSamples ctx) (count : ∀ a, (fiber a).count = (s (f a)).count) :
    (Σ a, (fiber a).Index) → liftCells base s :=
  fun ⟨a, i⟩ => ⟨stackCell (s (f a)) (reindex (fiber a) (count a) i), ⟨f a, _, rfl⟩⟩

/-- The computed tree records the geometric decomposition. All nodes are
represented exactly, and each indexed group of children describes the
entire stack of the specialized active product over its parent cell. -/
inductive Records (ctx : RationalContext rationalSubfield) :
    {n : ℕ} → {α : Type} → ProjectionFamilies n →
    SampleLevels ctx n α → (d : CylindricalDecomposition n) → (α → d.1) → Prop
  | zero (fs : Finset (Code 0)) :
      Records ctx (.zero fs) .zero ⟨_, .zero⟩ zeroCell
  | succ {n : ℕ} {α : Type} {prev : ProjectionFamilies n}
      {t : SampleLevels ctx n α} {base : Set (Cell n)} {d : CylindricalLevels ℝ base}
      {f : α → base} (recorded : Records ctx prev t ⟨base, d⟩ f)
      (fs hs : Finset (Code (n + 1))) (s : ∀ c : base, Stack c.val)
      (fiber : α → FiberSamples ctx) (count : ∀ a, (fiber a).count = (s (f a)).count)
      (roots : ∀ (c : base) (x : c.val.carrier),
        Set.range (fun i => s c |>.cut i x) =
          (specializeLastValue x.val (∏ p ∈ activeMembers (Code.family fs) c.val, p)).rootSet ℝ)
      (signs : SignInvariant (Code.family hs) ⟨_, .succ d s⟩)
      (points : ∀ i, ∃ x ∈ (liftMap f s fiber count i).val.carrier,
        (SampleLevels.succ t fiber).RepresentsPoint i x)
      (bijective : Function.Bijective (liftMap f s fiber count)) :
      Records ctx (.succ fs hs prev) (.succ t fiber) ⟨_, .succ d s⟩ (liftMap f s fiber count)

abbrev Output (ctx : RationalContext rationalSubfield) (n : ℕ) :=
  ProjectionFamilies n × (Σ α : Type, SampleLevels ctx n α)

/-- An algorithm on the finite rational input codes that returns projection
families and the indexed exact sample tree. -/
def DecompositionStatement : Prop :=
  ∃ ctx : RationalContext rationalSubfield,
    ∃ run : (n : ℕ) → Finset (Code n) → Output ctx n,
      (∀ n, Function.Surjective (@Code.family n)) ∧
      ∀ n (fs : Finset (Code n)),
        let out := run n fs
        out.1 = projectAll fs ∧
        ∃ (d : CylindricalDecomposition n) (f : out.2.1 → d.1),
          Records ctx out.1 out.2.2 d f ∧ Function.Bijective f ∧
          SignInvariant (Code.family fs) d ∧
          Set.Finite d.1 ∧ (∀ z, ∃! c : d.1, z ∈ c.val.carrier)

end JointGeometry.Specs.CADAlgorithm
