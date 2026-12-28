import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HConeCollapse
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

noncomputable section
open P202.Cellular Topology
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.Puppe
open HCG.Spec HReplacements.Spec HConeCollapse

variable {X Y W Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] [TopologicalSpace Z] {x : X} {y : Y} {w : W} {z : Z}

abbrev S (x : X) := sp x x 1

/-- Kernel equals image, written on representatives of basedClasses. -/
def Exact (f : basedMap x y) (g : basedMap y w) : Prop :=
  ∀ {Z : Type u} [TopologicalSpace Z] (z : Z) (b : basedMap y z),
    (b.val.comp f.val).HomotopicRel (ContinuousMap.const _ z) {x} ↔
      ∃ c : basedMap w z, (c.val.comp g.val).HomotopicRel b.val {y}

def Lift (f : basedMap x y) (F : basedMap (S x) (S y)) : Prop :=
  ∀ a t, F.val (sp x a t) = sp y (f.val a) t

/-- Exactness at the middle object of the n-fold suspension of this pair. -/
def Stage : ℕ → ∀ {X Y W : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] {x : X} {y : Y} {w : W}, basedMap x y → basedMap y w → Prop
  | 0, _, _, _, _, _, _, _, _, _, f, g => Exact f g
  | n+1, _, _, _, _, _, _, x, y, w, f, g =>
    ∃ (F : basedMap (S x) (S y)) (G : basedMap (S y) (S w)),
      Lift f F ∧ Lift g G ∧ Stage n F G

def Spec.sequence : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    {x : X} {y : Y} (f : basedMap x y), IsCellular f.val → x ∈ skeleton X 0 →
    ∃ (p : basedMap (mappingConeTarget f y) (S x)) (m : basedMap (S x) (S y))
      (j' : basedMap (S y) (S (mappingConeTarget f y))),
      Boundary f p.val ∧ (∀ a t, m.val (sp x a t) = sp y (f.val a) (σ t)) ∧
      Lift (jMap f) j' ∧ Exact f (jMap f) ∧
      ∀ n, Stage n (jMap f) p ∧ Stage n p m ∧ Stage n m j'

abbrev zeroMap (x : X) (z : Z) : basedMap x z := ⟨ContinuousMap.const _ z,rfl⟩
abbrev cls (f : basedMap x z) : basedClasses x z := Quotient.mk _ f

/-- The representative criterion induces pointed functions on the quotients
and describes their image and kernel there. -/
def Spec.classes : Prop :=
  ∀ {X Y W Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace Z] {x : X} {y : Y} {w : W}
    (f : basedMap x y) (g : basedMap y w) (z : Z), Exact f g →
    ∃ (F : basedClasses y z → basedClasses x z) (G : basedClasses w z → basedClasses y z),
      (∀ b, F (cls b) = cls (⟨b.val.comp f.val,
        (congrArg b.val f.property).trans b.property⟩ : basedMap x z)) ∧
      (∀ c, G (cls c) = cls (⟨c.val.comp g.val,
        (congrArg c.val g.property).trans c.property⟩ : basedMap y z)) ∧
      F (cls (zeroMap y z)) = cls (zeroMap x z) ∧
      G (cls (zeroMap w z)) = cls (zeroMap y z) ∧
      ∀ b, F b = cls (zeroMap x z) ↔ b ∈ Set.range G

def Operations (x : X) (z : Z) [Group (basedClasses (S x) z)] : Prop :=
  cls (zeroMap (S x) z) = 1 ∧
  (∀ a b : basedMap (S x) z,
    ∃ c : basedMap (S x) z, cls c = cls a * cls b ∧
      ∀ d (t : I),
        (∀ r : I, (r : ℝ) = 2 * t → c.val (sp x d t) = a.val (sp x d r)) ∧
        (∀ r : I, (r : ℝ) = 2 * t - 1 → c.val (sp x d t) = b.val (sp x d r))) ∧
  ∀ a : basedMap (S x) z, ∃ b : basedMap (S x) z,
    cls b = (cls a)⁻¹ ∧ ∀ d t, b.val (sp x d t) = a.val (sp x d (σ t))

def Spec.groups : Prop :=
  ∀ {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] [CompactlyGeneratedSpace X]
    (x : X) (z : Z), (∃ _ : Group (basedClasses (S x) z), Operations x z) ∧
      (∃ _ : CommGroup (basedClasses (S (S x)) z), Operations (S x) z)

def Spec.inclusion : Prop := HConeCollapse.Spec.inclusion.{u}
end JointTopology.Homotopy.Puppe
