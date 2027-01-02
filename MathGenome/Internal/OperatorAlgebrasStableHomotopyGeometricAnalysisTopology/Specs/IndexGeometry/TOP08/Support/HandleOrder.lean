import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorder

noncomputable section
namespace IndexGeometry.TOP08.HandleOrder
open JointTopology HandleData SurgeryData DualData Set
universe u
variable {d : ℕ} {A B M : Closed.{u} d}

/-- A cut on a closed level, including its two boundary parametrizations. -/
structure Cut (L : Cobordism A M) (R : Cobordism M B) (C : Cobordism A B) where
  i : L.W.X → C.W.X
  j : R.W.X → C.W.X
  left : IsSmoothEmbedding L.W.smooth C.W.smooth i
  right : IsSmoothEmbedding R.W.smooth C.W.smooth j
  base : i ∘ L.incoming.map = C.incoming.map
  top : j ∘ R.outgoing.map = C.outgoing.map
  meet : ∀ x y, i x = j y ↔ ∃ z, L.outgoing.map z = x ∧ R.incoming.map z = y
  cover : range i ∪ range j = univ

/-- Graph of the identification strictly outside the two closed footprints. -/
def exterior {k q : ℕ} {a : Framing A k q} (R : Replacement a B)
    (x : A.X) (y : B.X) : Prop :=
  x ∉ range a.a ∧ y ∉ range R.insert ∧ ∃ z, z.val = x ∧ R.keep z = y

/-- Equal-index traces on a common level. At a cut every point is
exterior on at least one side. Thus the entire next footprint pulls back
through the earlier exteriors, including its rim. The relation records
the remaining common open exterior. -/
inductive Batch (k q : ℕ) : {A B : Closed.{u} d} → Cobordism A B →
    ℕ → (A.X → B.X → Prop) → Type (u+1)
  | single {A B : Closed.{u} d} {C : Cobordism A B} {a : Framing A k q} (T : Trace a C) :
      Batch k q C 1 (exterior T.step.endMap)
  | join {A M B : Closed.{u} d} {L : Cobordism A M} {R : Cobordism M B} {C : Cobordism A B}
      {r s f g} (cut : Cut L R C) (l : Batch k q L r f) (h : Batch k q R s g)
      (apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z)) :
      Batch k q C (r+s) (fun x z => ∃ y, f x y ∧ g y z)

/-- Chronological list of disk dimensions with multiplicities. -/
inductive Ordered : {A B : Closed.{u} d} → Cobordism A B → List (ℕ × ℕ) → Type (u+1)
  | product {A B : Closed.{u} d} {C : Cobordism A B} (p : Cylinder C) (r : Cylinder (turn C)) :
      Ordered C []
  | group {A B : Closed.{u} d} {C : Cobordism A B} {k q n f} (b : Batch k q C n f) :
      Ordered C (List.replicate n (k,q))
  | join {A M B : Closed.{u} d} {L : Cobordism A M} {R : Cobordism M B} {C : Cobordism A B}
      {xs ys} (cut : Cut L R C) (l : Ordered L xs) (r : Ordered R ys)
      (lt : ∀ x ∈ xs, ∀ y ∈ ys, x.1 < y.1 ∧ y.2 < x.2) :
      Ordered C (xs ++ ys)

def strip {W : Body.{u} (d+1)} {i : A.X → W.X}
    (J : Collar A.smooth W i) (r : ℝ) : Set W.X :=
  J.j '' {p | p.2.val < r}

/-- Leave the prescribed end strips in place. -/
structure Relative {C : Cobordism A B} (D : Collared C) (xs : List (ℕ × ℕ)) where
  middle : Cobordism A B
  embed : middle.W.X → C.W.X
  smooth : IsSmoothEmbedding middle.W.smooth C.W.smooth embed
  a : ℝ
  b : ℝ
  ha : a ∈ Ioo 0 D.left.width
  hb : b ∈ Ioo 0 D.right.width
  left : ∀ x, embed (middle.incoming.map x) = D.left.j (x,⟨a,ha.1.le,ha.2⟩)
  right : ∀ y, embed (middle.outgoing.map y) = D.right.j (y,⟨b,hb.1.le,hb.2⟩)
  apart : Disjoint (strip D.left a) (strip D.right b)
  image : range embed = (strip D.left a ∪ strip D.right b)ᶜ
  layers : Ordered middle xs

def backwards {C : Cobordism A B} (D : Collared C) : Collared (turn C) :=
  ⟨D.right,D.left⟩

def existenceType : Prop :=
  ∀ {d : ℕ} {A B : Closed.{u} d} {C : Cobordism A B} (D : Collared C),
    ∃ xs, Nonempty (Relative D xs)

def reversalType : Prop :=
  ∀ {d : ℕ} {A B : Closed.{u} d} {C : Cobordism A B} {D : Collared C} {xs},
    Relative D xs → Nonempty (Relative (backwards D) (xs.reverse.map Prod.swap))

def transportType : Prop :=
  AttachTransport.traceType.{u} ∧ AttachTransport.transportType.{u} ∧
    Reorder.interchangeType.{u}

end IndexGeometry.TOP08.HandleOrder
