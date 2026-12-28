import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.DForest
open HandleData Set
universe u v w
variable {n : ℕ} {V : Type v} {E : Type w}

/-- Vertices label the components of the incoming cylinders and the disjoint
zero-balls. An edge retains its identity even in the presence of parallel tubes. -/
structure Feet (W : Body.{u} n) (V : Type v) (E : Type w) where
  label : W.X → V
  fibers : ∀ v, IsConnected (label ⁻¹' {v})
  regions : ∀ v, IsOpen (label ⁻¹' {v})
  foot : E → Wall 1 (n-1) → W.X
  ends : E → V × V
  incidence : ∀ e, range (label ∘ foot e) = {(ends e).1, (ends e).2}

variable {W : Body.{u} n}

/-- Topological data retained from the presentation. Regular product extensions
are allowed via projection back to the bottom and the vertical segments. -/
inductive Run (D : Feet W V E) :
    List E → (Y : Body.{u} n) → (W.X → Y.X) → Prop
  | start : Run D [] W id
  | one {es X j Y} (prev : Run D es X j) (e : E)
      (p : Pushout X Y (j ∘ D.foot e)) : Run D (e :: es) Y (p.old ∘ j)
  | higher {es X j Y k q} (prev : Run D es X j) (hk : 2 ≤ k)
      {a : Wall k q → X.X} (ha : Continuous a) (p : Pushout X Y a) :
      Run D es Y (p.old ∘ j)
  | regular {es X j} {Y : Body.{u} n} (prev : Run D es X j)
      (i : X.X → Y.X) (r : Y.X → X.X) (hi : Continuous i) (hr : Continuous r)
      (left : Function.LeftInverse r i) (vertical : ∀ y, Joined y (i (r y))) :
      Run D es Y (i ∘ j)

def Edge (b : E → V × V) (es : List E) (x y : V) : Prop :=
  ∃ e ∈ es, b e = (x,y)

def Incident (b : E → V × V) (e : E) (x y : V) : Prop :=
  b e = (x,y) ∨ b e = (y,x)

inductive Walk (b : E → V × V) (es : List E) (R : Set V) : V → ℕ → Prop
  | root {x} (h : x ∈ R) : Walk b es R x 0
  | step {x y k e} (p : Walk b es R x k) (he : e ∈ es) (h : Incident b e x y) :
      Walk b es R y (k+1)

/-- Parent representation of a spanning rooted forest. The parent has
strictly smaller distance so iteration terminates at a root. -/
def Forest (b : E → V × V) (es : List E) (R : Set V) : Prop :=
  ∃ (d : V → ℕ) (par : (↥(Rᶜ : Set V)) → V) (tube : (↥(Rᶜ : Set V)) → E) (order : List (↥(Rᶜ : Set V))),
    (∀ v, Walk b es R v (d v) ∧ ∀ k, Walk b es R v k → d v ≤ k) ∧
    (∀ z, tube z ∈ es ∧ Incident b (tube z) (par z) z.val ∧ d z.val = d (par z) + 1) ∧
    Function.Injective tube ∧ order.Nodup ∧ (∀ z, z ∈ order) ∧
    order.Pairwise (fun x y => d x.val ≤ d y.val)

def componentsSpec : Prop :=
  ∀ {m : ℕ} {A : Type v} {B : Type w} {X Y : Body.{u} m}
    (D : Feet X A B) (es : List B) (j : X.X → Y.X), Run D es Y j →
    (∀ y, ∃ x, connectedComponent y = connectedComponent (j x)) ∧
    ∀ x z, connectedComponent (j x) = connectedComponent (j z) ↔
      Relation.EqvGen (Edge D.ends es) (D.label x) (D.label z)

def selectionSpec : Prop :=
  ∀ {m : ℕ} {A : Type v} [Finite A] {B : Type w} {X Y : Body.{u} m}
    (D : Feet X A B) (es : List B) (j : X.X → Y.X), Run D es Y j →
    ∀ R : Set A, (∀ y, ∃ x, D.label x ∈ R ∧ connectedComponent y = connectedComponent (j x)) →
    (∀ a, ∃ r ∈ R, Relation.EqvGen (Edge D.ends es) r a) ∧ Forest D.ends es R
end JointTopology.DForest
