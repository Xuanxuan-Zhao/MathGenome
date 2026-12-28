import Mathlib.Logic.Equiv.Defs
import Mathlib.Basic.ExistsUnique

namespace JointFoundations.FND01.Constructor

universe u v w z

/-- The output universe may include parameters such as an alphabet. -/
structure Action where
  obj : Type u → Type w
  map : {U V : Type u} → (U → V) → obj U → obj V
  map_id : ∀ U, map (id : U → U) = id
  map_comp : ∀ {U V W : Type u} (f : U → V) (g : V → W),
    map (g ∘ f) = map g ∘ map f

abbrev Action.Algebra (F : Action.{u,w}) (U : Type u) := F.obj U → U

/-- The morphism equation also makes sense across universes. -/
def Intertwines {U : Type u} {V : Type v} {X : Type w} {Y : Type z}
    (m : (U → V) → X → Y) (a : X → U) (b : Y → V) (f : U → V) : Prop :=
  f ∘ a = b ∘ m f

def Action.IsInitial (F : Action.{u,w}) {U : Type u} (a : F.Algebra U) : Prop :=
  ∀ (V : Type u) (b : F.Algebra V), ∃! f : U → V, Intertwines F.map a b f

/-- Only the two identity and two round-trip composition laws are used
when restricting a constructor to a pair of carriers. -/
def comparisonType : Prop :=
  ∀ {U : Type u} {V : Type v} {X : Type w} {Y : Type z}
    (a : X → U) (b : Y → V)
    (uu : (U → U) → X → X) (uv : (U → V) → X → Y)
    (vu : (V → U) → Y → X) (vv : (V → V) → Y → Y),
    uu id = id → vv id = id →
    (∀ f g, uu (g ∘ f) = vu g ∘ uv f) →
    (∀ g f, vv (f ∘ g) = uv f ∘ vu g) →
    (∃! f, Intertwines uu a a f) → (∃! f, Intertwines uv a b f) →
    (∃! g, Intertwines vu b a g) → (∃! g, Intertwines vv b b g) →
    ∃! e : U ≃ V, Intertwines uv a b e ∧ Intertwines vu b a e.symm

def initialEquivType : Prop :=
  ∀ (F : Action.{u,w}) {U V : Type u} (a : F.Algebra U) (b : F.Algebra V),
    F.IsInitial a → F.IsInitial b →
    ∃! e : U ≃ V, Intertwines F.map a b e ∧ Intertwines F.map b a e.symm

end JointFoundations.FND01.Constructor
