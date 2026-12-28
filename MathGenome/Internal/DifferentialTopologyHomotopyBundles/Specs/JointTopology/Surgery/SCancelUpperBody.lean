import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelSignedModel

noncomputable section
namespace JointTopology.Cancellation.SignedModel
open HandleData SurgeryData FramedFilling Set Topology
open CancelData (Point H Q Y B)
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} {S : Step C.outgoing D.outgoing a}
    {p : Prepared S.endMap N} (m : SignedModel S p)
open FlowCollar CollarExit Absorption
variable {P : Closed.{u} d} {E : Cobordism A P}

/-- The map from the first body into the rounded one here is the geometric
inclusion before moving points by the rounding homeomorphism. -/
structure Inclusion (m : SignedModel S p) (E : Cobordism A P) where
  j : D.W.X → E.W.X
  inj : Function.Injective j
  upper : Region m.S₀ m.D₂ E.W
  boundary_test : ∀ z ∈ m.D₂, upper.put z ∈ boundary E.W.smooth ↔ z ∈ frontier m.D₂
  agree : ∀ z ∈ m.D₁, j (m.R₁.upper.put z) = upper.put z
  meet : ∀ z ∈ m.D₂, upper.put z ∈ range j → z ∈ m.D₁
  cover : ∀ y, y ∈ range j ∨ y ∈ upper.put '' (m.D₂ \ m.D₁)
  test : ∀ (X : Body.{u} (d+1)) (f : X.X → D.W.X) x,
    f x ∉ range D.outgoing.map → (Germ X D.W f x ↔ Germ X E.W (j ∘ f) x)

structure Enlarged (m : SignedModel S p) (E : Cobordism A P) extends Inclusion m E where
  incoming : j ∘ D.incoming.map = E.incoming.map
  reflect : ∀ x ∉ range D.outgoing.map, j x ∈ boundary E.W.smooth → x ∈ boundary D.W.smooth
  embedding : IsEmbedding j
  matches_j : ∀ x, matchesAt (charts D.W.smooth) (charts E.W.smooth) j x
  upperProduct : openProduct (fun s f t => charts m.S₀ s (Subtype.val ∘ f) t)
    (charts E.W.smooth) (m.D₂.domRestrict upper.put)
  firstProduct : openProduct (fun s f t => charts m.S₀ s (Subtype.val ∘ f) t)
    (charts D.W.smooth) (m.D₁.domRestrict m.R₁.upper.put)

def enlargeBodyType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} (_ : Collared C) (S : Step C.outgoing D.outgoing a),
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ p : Prepared S.endMap N,
    ∀ m : SignedModel S p, ∃ (P : Closed.{u} d) (E : Cobordism A P), Nonempty (Enlarged m E)

end JointTopology.Cancellation.SignedModel
