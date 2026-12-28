import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPull
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VBundle
import Mathlib.Topology.UnitInterval

noncomputable section
namespace JointTopology.Grid
open unitInterval Bundles Specs.Geo0702.Core.Principal
universe u v
variable {X B E : Type u} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]

/-- X can itself be the open parameter subspace. Each closed strip
has a chart containing its whole image. -/
def Subdivision (H : C(X × I, B)) (covered : Set B → Prop) : Prop :=
  ∃ (n : ℕ) (d : ℕ → I), d 0 = 0 ∧ d n = 1 ∧
    ∀ k < n, d k ≤ d (k+1) ∧ covered (H '' (Set.univ ×ˢ Set.Icc (d k) (d (k+1))))

abbrev Fiber (p : E → B) (b : B) := {e : E // p e = b}

variable {D : B → Type v} [∀ b, TopologicalSpace (D b)] {A : Type u}

/-- Binary operations include addition and unary operations ignoring one argument. -/
structure Transport (H : C(X × I, B)) (inc : ∀ b, D b → E)
    (op : A → ∀ b, D b → D b → D b) where
  move : ∀ (x : X) (s t : I), D (H (x,s)) ≃ₜ D (H (x,t))
  joint : ∀ {Z : Type u} [TopologicalSpace Z] (x : Z → X) (s t : Z → I)
    (v : ∀ z, D (H (x z,s z))), Continuous x → Continuous s → Continuous t →
    Continuous (fun z => inc _ (v z)) →
    Continuous (fun z => inc _ (move (x z) (s z) (t z) (v z)))
  same : ∀ x s v, move x s s v = v
  reverse : ∀ x s t, (move x s t).symm = move x t s
  stationary : ∀ x, (∀ s t, H (x,s) = H (x,t)) → ∀ s t v,
    inc _ (move x s t v) = inc _ v
  respects : ∀ x s t a v w, move x s t (op a _ v w) =
    op a _ (move x s t v) (move x s t w)

def actOp {G : Type u} [Group G] [TopologicalSpace G] (P : PrincipalBundle G B E)
    (g : G) (b : B) (v _ : Fiber P.proj b) : Fiber P.proj b :=
  ⟨P.action.act v.val g, (P.proj_act _ _).trans v.property⟩

def linOp {𝕜 : Type} [RCLike 𝕜] (V : JointTopology.VBundle 𝕜 B)
    (a : Option (ULift.{u} 𝕜)) (b : B) (v w : V.E b) : V.E b :=
  match a with
  | none => v + w
  | some c => c.down • v

namespace Expected
def ordinary : Prop :=
  ∀ {X B E J : Type u} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]
    {F : J → Type u} [∀ j, TopologicalSpace (F j)] (P : LocalBundle F B E) (H : C(X × I,B)),
    Subdivision H (fun S => ∃ j, ∃ c ∈ P.charts j, S ⊆ c.baseSet) →
    Nonempty (Transport H (D := Fiber P.proj) (fun _ v => v.val)
      (fun (a : PEmpty.{u+1}) _ _ _ => a.elim))

def principal : Prop :=
  ∀ {X B E G : Type u} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]
    [Group G] [TopologicalSpace G] (P : PrincipalBundle G B E) (H : C(X × I,B)),
    Subdivision H (fun S => ∃ c ∈ P.charts, S ⊆ c.baseSet) →
    Nonempty (Transport H (D := Fiber P.proj) (fun _ v => v.val) (actOp P))

def vector : Prop :=
  ∀ {X B : Type u} [TopologicalSpace X] [TopologicalSpace B] {𝕜 : Type} [RCLike 𝕜]
    (V : JointTopology.VBundle 𝕜 B) (H : C(X × I,B)),
    Subdivision H (fun S => ∃ c : Bundle.Trivialization V.F (Bundle.TotalSpace.proj (F := V.F) (E := V.E)),
      c.IsLinear 𝕜 ∧ S ⊆ c.baseSet) →
    Nonempty (Transport H (D := V.E)
      (fun b v => (⟨b,v⟩ : V.Total))
      (linOp V))
end Expected
end JointTopology.Grid
