import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGridTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPathPartition
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace JointTopology.Covering
open unitInterval Grid Bundles Specs.Geo0702.Core.Principal
universe u v w
variable {B E X : Type u} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace X]
  {D : B → Type v} [∀ b, TopologicalSpace (D b)] {A : Type u}

/-- Fiberwise presentation of a pullback isomorphism. A map into the
pullback is continuous iff its base and total-space components are. -/
structure Over (inc : ∀ b, D b → E) (op : A → ∀ b, D b → D b → D b)
    (f g : X → B) where
  e : ∀ x, D (f x) ≃ₜ D (g x)
  law : ∀ x a v w, e x (op a _ v w) = op a _ (e x v) (e x w)
  forward : ∀ {Z : Type u} [TopologicalSpace Z] (x : Z → X) (v : ∀ z, D (f (x z))),
    Continuous x → Continuous (fun z => inc _ (v z)) →
      Continuous (fun z => inc _ (e (x z) (v z)))
  backward : ∀ {Z : Type u} [TopologicalSpace Z] (x : Z → X) (v : ∀ z, D (g (x z))),
    Continuous x → Continuous (fun z => inc _ (v z)) →
      Continuous (fun z => inc _ ((e (x z)).symm (v z)))

def Lifts (p : E → B) (Y : Type w) [TopologicalSpace Y] : Prop :=
  ∀ (H : C(Y × I,B)) (f : C(Y,E)), (∀ y, p (f y) = H (y,0)) →
    ∃ l : C(Y × I,E), (∀ y, l (y,0) = f y) ∧ (∀ z, p (l z) = H z) ∧
      ∀ y, (∀ s t, H (y,s) = H (y,t)) → ∀ t, l (y,t) = f y

def Conclusion (p : E → B) (inc : ∀ b, D b → E)
    (op : A → ∀ b, D b → D b → D b) : Prop :=
  (∀ {Y : Type u} [TopologicalSpace Y] (H : C(Y × I,B)),
    Nonempty (Transport H inc op) ∧
    (∃ m : Over inc op (fun z : Y × I => H (z.1,0)) H, ∀ y v, m.e (y,0) v = v) ∧
    Nonempty (Over inc op (fun y => H (y,0)) (fun y => H (y,1)))) ∧
  (∀ (Y : Type w) [TopologicalSpace Y], Lifts p Y) ∧
  ∀ n : ℕ, Lifts p (Fin n → I)

/-- Contraction from a point to the identity. -/
def Contracts (B : Type u) [TopologicalSpace B] : Prop :=
  ∃ (b : B) (H : C(B × I,B)), (∀ x, H (x,0) = b) ∧ ∀ x, H (x,1) = x

def ordinaryType : Prop :=
  ∀ {B E J : Type u} [TopologicalSpace B] [TopologicalSpace E]
    {F : J → Type u} [∀ j, TopologicalSpace (F j)] (P : LocalBundle F B E),
    NumerableBundle P → Conclusion.{u,u,w} P.proj (D := Fiber P.proj)
      (fun _ v => v.val) (fun (a : PEmpty.{u+1}) _ _ _ => a.elim)

def principalType : Prop :=
  ∀ {B E G : Type u} [TopologicalSpace B] [TopologicalSpace E] [Group G] [TopologicalSpace G]
    (P : PrincipalBundle G B E), NumerablePrincipal P →
    Conclusion.{u,u,w} P.proj (D := Fiber P.proj) (fun _ v => v.val) (actOp P) ∧
    (Contracts B → ∃ e : E ≃ₜ B × G, (∀ v, (e v).1 = P.proj v) ∧
      ∀ v g, (e (P.action.act v g)).2 = (e v).2 * g)

def vectorType : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] {𝕜 : Type} [RCLike 𝕜] (V : VBundle 𝕜 B),
    (NumerableBy fun U => ∃ c : Bundle.Trivialization V.F V.proj,
      c.IsLinear 𝕜 ∧ U ⊆ c.baseSet) →
    Conclusion.{u,0,w} V.proj (D := V.E) (fun b v => (⟨b,v⟩ : V.Total)) (linOp V) ∧
    (Contracts B → ∃ b, ∃ e : V.Total ≃ₜ B × V.E b,
      (∀ v, (e v).1 = v.1) ∧
      (∀ x (v w : V.E x), (e ⟨x,v+w⟩).2 = (e ⟨x,v⟩).2 + (e ⟨x,w⟩).2) ∧
      ∀ x (r : 𝕜) (v : V.E x), (e ⟨x,r • v⟩).2 = r • (e ⟨x,v⟩).2)

/-- Linear charts on the actual projection fibers. Each chart can have its own
dimension, including zero. ULift puts the model in the universe of LocalChart. -/
def linearDomain (𝕜 : Type) [RCLike 𝕜] (p : E → B)
    [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)] (S : Set B) : Prop :=
  ∃ (n : ℕ) (c : LocalChart p (ULift.{u} (Fin n → 𝕜))), S ⊆ c.baseSet ∧
    ∀ b (h : b ∈ c.baseSet), IsLinearMap 𝕜 (fun v : Fiber p b =>
      (c.trivialization ⟨v.val, show p v.val ∈ c.baseSet from v.property.symm ▸ h⟩).2.down)

def fiberOp (𝕜 : Type) [RCLike 𝕜] (p : E → B)
    [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)]
    (a : Option (ULift.{u} 𝕜)) (b : B) (v w : Fiber p b) : Fiber p b :=
  match a with
  | none => v + w
  | some r => r.down • v

def varyingVectorType : Prop :=
  ∀ {B E : Type u} [TopologicalSpace B] [TopologicalSpace E]
    (𝕜 : Type) [RCLike 𝕜] (p : E → B)
    [∀ b, AddCommGroup (Fiber p b)] [∀ b, Module 𝕜 (Fiber p b)],
    Continuous p → NumerableBy (linearDomain 𝕜 p) →
    Conclusion.{u,u,w} p (D := Fiber p) (fun _ v => v.val) (fiberOp 𝕜 p) ∧
    (Contracts B → ∃ b, ∃ e : E ≃ₜ B × Fiber p b,
      (∀ v, (e v).1 = p v) ∧
      ∀ x, IsLinearMap 𝕜 (fun v : Fiber p x => (e v.val).2))

end JointTopology.Covering
