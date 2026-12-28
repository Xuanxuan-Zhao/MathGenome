import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceMorse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMovePoints

noncomputable section
namespace JointTopology.Reorder
open HandleData SurgeryData AttachTransport QuadraticData Set
universe u
variable {d k q : ℕ} {A B L M : Closed.{u} d}

/-- A belt in its free face coordinates, allowing different indices. -/
def BeltSet (L : Closed.{u} d) (Z : Set L.X) : Prop :=
  ∃ (k q : ℕ) (a : Framing L q k), 0 < k ∧ Z = attaching a

/-- Apply separately in disjoint open neighborhoods of the two centers. -/
def moveType : Prop :=
  ∀ {d : ℕ} {L : Closed.{u} d}, 1 ≤ d →
    ∀ Z : Set (Set L.X), Z.Finite → (∀ z ∈ Z, BeltSet L z) →
    ∀ U : Set L.X, IsOpen U → ∀ x ∈ U,
      ∃ y ∈ U, y ∉ ⋃₀ Z ∧ MovePoints.Motion L.smooth U x y

def shrinkType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} (a : Framing L k q)
    (U : Set L.X), IsOpen U → attaching a ⊆ U →
    ∃ c ∈ Ioo (0:ℝ) 1, RadialPath a (fun _ => c) ∧
      ∀ p : Wall k q, ‖p.2.val‖ ≤ c → a.a p ∈ U

/-- The entire transported wall lies outside the smaller invariant block.
Across uses the same normalized radius and both directions. -/
def pullType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {C : Cobordism L M}
    {b : ℝ} (G : Gluing a b C) (e : Framing M 1 d),
    Disjoint (range e.a) (beltSphere G.replacement) →
    ∃ c ∈ Ioo (0:ℝ) b, ∃ h : Framing L 1 d,
      (∀ p, TraceMorse.Across G.replacement (h.a p) (e.a p)) ∧
      (∀ p, a.a p ∈ range h.a → c < r (bottom b p)) ∧
      (∀ p, G.replacement.insert p ∈ range e.a → c < r (bottom b p))

/-- Both orders have identical final body, markings and parametrized blocks.
Thus an outgoing collar and any subsequent presentation can be shared. -/
def PairOrder {i j : ℕ} {C : Cobordism A L} {E : Cobordism A B}
    (a : Framing L k q) (b : Framing L i j) (f : C.W.X → E.W.X)
    (g : Handle k q → E.W.X) (h : Handle i j → E.W.X) : Prop :=
  ∃ (N : Closed.{u} d) (D : Cobordism A N) (s : Step C.outgoing D.outgoing a)
    (b' : Framing N i j) (t : Step D.outgoing E.outgoing b'),
    s.glue.old ∘ C.incoming.map = D.incoming.map ∧
    t.glue.old ∘ D.incoming.map = E.incoming.map ∧
    D.outgoing.map ∘ b'.a = s.glue.old ∘ C.outgoing.map ∘ b.a ∧
    f = t.glue.old ∘ s.glue.old ∧ g = t.glue.old ∘ s.glue.block ∧ h = t.glue.block

def interchangeType : Prop :=
  ∀ {d k q i j : ℕ} {A L : Closed.{u} d} {C : Cobordism A L}
    (D : Collared C) (a : Framing L k q) (b : Framing L i j),
    Disjoint (range a.a) (range b.a) →
    ∃ (B : Closed.{u} d) (E : Cobordism A B) (F : Collared E), ∃ f g h,
      PairOrder (C := C) (E := E) a b f g h ∧ PairOrder (C := C) (E := E) b a f h g ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < D.left.width ∧ ε < F.left.width ∧
        ∀ x (s : Ico (0:ℝ) D.left.width) (t : Ico (0:ℝ) F.left.width), s.val < ε → s.val = t.val → f (D.left.j (x,s)) = F.left.j (x,t)

structure Ordered {C : Cobordism A B} (D : Collared C) (ks : List ℕ) where
  initialLevel : Closed.{u} d
  afterBirths : Closed.{u} d
  afterOnes : Closed.{u} d
  initial : Cobordism A initialLevel
  cylinder : Cylinder initial
  middle : Cobordism A afterBirths
  low : Cobordism A afterOnes
  births : HandleLayer initial.outgoing middle.outgoing 0 (d+1)
  ones : HandleLayer middle.outgoing low.outgoing 1 d
  birthCount : births.marks.length = ks.count 0
  oneCount : ones.marks.length = ks.count 1
  firstBase : births.old ∘ initial.incoming.map = middle.incoming.map
  secondBase : ones.old ∘ middle.incoming.map = low.incoming.map
  cut : Body.{u} (d+1)
  j : A.X × unitInterval → cut.X
  rest : Presentation {p | p.2 = 0} low.W (ones.old ∘ births.old ∘ cylinder.j)
    (ks.filter (2 ≤ ·)) cut j
  last : Layer cut C.W B
  apart : Disjoint (j '' {p | p.2 = 0}) (range (Subtype.val ∘ last.foot))
  right : ∃ r : ℝ, 0 < r ∧ r < D.right.width ∧ ∀ b (t : unitInterval)
    (s : Ico (0 : ℝ) D.right.width), s.val = r * (1 - t.val) →
      last.strip (b,t) = D.right.j (b,s)
  left : ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < D.left.width ∧
    ∀ a (t : unitInterval) (s : Ico (0 : ℝ) D.left.width), t.val ≤ δ →
      s.val = r * t.val → last.old (j (a,t)) = D.left.j (a,s)

def reorderType : Prop :=
  ∀ {d : ℕ} {A B : Closed.{u} d} {C : Cobordism A B} (D : Collared C)
    (ks : List ℕ), 1 ≤ d → relativePresentation D ks →
    Nonempty (Ordered D ks) ∧ relativePresentation D
      (List.replicate (ks.count 0) 0 ++ List.replicate (ks.count 1) 1 ++ ks.filter (2 ≤ ·))

end JointTopology.Reorder
