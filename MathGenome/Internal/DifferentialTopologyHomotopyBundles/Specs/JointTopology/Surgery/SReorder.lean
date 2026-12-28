import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_1

noncomputable section
namespace JointTopology.ReorderData
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M}

/-- Track each modified collar in the cut body by its original framed foot. -/
def zone {Y : Body.{u} (d+1)} {M : Closed.{u} d} {G : Face Y M} {f ms} (b : Batch F k q G f ms) (a : Framing L k q) : Set Y.X :=
  match b with
  | .start _ _ _ _ => ∅
  | .add prev c _ step _ _ _ =>
    step.glue.old '' zone prev a ∪ {x | c = a ∧ x ∈ step.glue.rounding.zone}

abbrev Index {i j} (H : HandleLayer F G i j) := Fin H.marks.length

def faceSet (H : HandleLayer F G k q) (i : Index H) : Set M.X :=
  H.outgoing.map ⁻¹' ((H.marks.get i).2 '' freeFace k q)

def collarSet (H : HandleLayer F G k q) (i : Index H) : Set M.X :=
  H.outgoing.map ⁻¹' zone H.handles (H.marks.get i).1

/-- In the marked free face, projection of the upper sphere to the first
disk is a local diffeomorphism at its unique belt crossing. -/
def Crossing (H : HandleLayer F G k q) (i : Index H) {r : ℕ}
    (b : Framing M (k+1) r) : Prop :=
  let B := (H.marks.get i).2
  let f := fun s : Sphere (k+1) => H.outgoing.map (b.a (s,⟨0,by simp⟩))
  ∃ s, (∀ t, f t ∈ B '' belt k q ↔ t = s) ∧
    ∃ U : Set (Sphere (k+1)), IsOpen U ∧ ∃ h : s ∈ U,
      ∃ p : U → Handle k q, (∀ t, p t ∈ freeFace k q ∧ B (p t) = f t.val) ∧
        openProduct (ambient (fun t : U => t.val.val)) (ambient (id : V k → V k))
          (fun t => (p t).1.val)

variable {A B D : Closed.{u} d} {C : Cobordism A B}
  {Z : Body.{u} (d+1)} {J : Face Z D}

structure Matching (H : HandleLayer F G k q) {r : ℕ} (K : HandleLayer G J (k+1) r) where
  partner : Index H ≃ Index K
  cross : ∀ i, Crossing H i (K.marks.get (partner i)).1
  apart : ∀ i j, j ≠ i → Disjoint (range (K.marks.get (partner i)).1.a)
    (faceSet H j ∪ collarSet H j)

/-- Open complement of all omitted free faces, including their rims. -/
def patch (H : HandleLayer F G k q) (i : Index H) : Set M.X :=
  {x | ∀ j, j ≠ i → x ∉ faceSet H j}

def Common (H : HandleLayer F G k q) (i : Index H) {r : ℕ}
    (b : Framing M (k+1) r) : Prop :=
  IsOpen (patch H i) ∧ range b.a ⊆ patch H i ∧
  (∀ j, j ≠ i → Disjoint (range b.a) (collarSet H j)) ∧
  ∀ x ∈ patch H i, (x ∈ faceSet H i ∨
    ∃ y, H.outgoing.map x = H.beforeStrip (F.map y) ∧
      ∀ j, j ≠ i → y ∉ range (H.marks.get j).1.a) ∧
    ∀ j, j ≠ i → H.outgoing.map x ∉ range (H.beforeStrip ∘ F.map ∘ (H.marks.get j).1.a)

def commonType : Prop :=
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, 1 ≤ k → k < d →
  ∀ (P : TwoLayer C k) (m : Matching P.lower P.upper) (i : Index P.lower),
    Common P.lower i (P.upper.marks.get (m.partner i)).1

/-- A smooth identification on open parts of two levels. -/
structure PatchMap (L M : Closed.{u} d) where
  src : Set L.X
  op : IsOpen src
  map : src → M.X
  smooth : openProduct (fun s f x => charts L.smooth s (Subtype.val ∘ f) x)
    (charts M.smooth) map

def Carries {T : Type*} (e : PatchMap L M) (f : T → L.X) (g : T → M.X) : Prop :=
  ∀ t, ∃ h, e.map ⟨f t,h⟩ = g t

/-- First a singleton pair, then two residual layers. Markings are
compared at the cuts, so regular extensions need not have zero length. -/
structure Reordered (P : TwoLayer C k) (m : Matching P.lower P.upper)
    (i : Index P.lower) where
  endPair : Closed.{u} d
  pairBody : Cobordism A endPair
  first : TwoLayer pairBody k
  sameStart : first.initialLevel = P.initialLevel
  single : Matching first.lower first.upper
  chosen : Index first.lower
  only : ∀ j : Index first.lower, j = chosen
  sameFoot : HEq (first.lower.marks.get chosen).1 (P.lower.marks.get i).1
  common : PatchMap P.middle first.middle
  inside : common.src ⊆ patch P.lower i
  retained : faceSet P.lower i ⊆ common.src
  block : ∀ x : common.src, ∀ z,
    P.lower.outgoing.map x.val = (P.lower.marks.get i).2 z ↔
    first.lower.outgoing.map (common.map x) = (first.lower.marks.get chosen).2 z
  upper : Carries common (P.upper.marks.get (m.partner i)).1.a
    (first.upper.marks.get (single.partner chosen)).1.a
  middle : Closed.{u} d
  intermediate : Cobordism A middle
  finalBody : Cobordism A B
  lowerRest : HandleLayer pairBody.outgoing intermediate.outgoing k (d+1-k)
  upperRest : HandleLayer intermediate.outgoing finalBody.outgoing (k+1) (d-k)
  rest : Matching lowerRest upperRest
  labels : {j : Index P.lower // j ≠ i} ≃ Index lowerRest
  oldPatch : PatchMap P.initialLevel endPair
  oldCoords : ∀ x : oldPatch.src,
    first.upper.outgoing.map (oldPatch.map x) =
      first.upper.beforeStrip (first.lower.old
        (first.initial.outgoing.map (cast (congrArg (fun T : Closed d => T.X) sameStart.symm) x.val)))
  lowerFeet : ∀ j, Carries oldPatch (P.lower.marks.get j.val).1.a
    (lowerRest.marks.get (labels j)).1.a
  newPatch : PatchMap P.middle middle
  upperFeet : ∀ j, Carries newPatch (P.upper.marks.get (m.partner j.val)).1.a
    (upperRest.marks.get (rest.partner (labels j))).1.a
  remainingBlocks : ∀ j, ∀ z ∈ freeFace k (d+1-k), ∃ x : newPatch.src,
    P.lower.outgoing.map x.val = (P.lower.marks.get j.val).2 z ∧
    lowerRest.outgoing.map (newPatch.map x) = (lowerRest.marks.get (labels j)).2 z
  baseLower : lowerRest.old ∘ pairBody.incoming.map = intermediate.incoming.map
  baseUpper : upperRest.old ∘ intermediate.incoming.map = finalBody.incoming.map
  compare : finalBody.W.X → C.W.X
  diffeo : IsDiffeomorphism finalBody.W.smooth C.W.smooth compare
  relative : ∃ δ : ℝ, 0 < δ ∧ ∀ a (s : Ico (0:ℝ) first.collars.left.width)
    (t : Ico (0:ℝ) P.collars.left.width), s.val = t.val → s.val < δ →
      compare (upperRest.old (lowerRest.old (first.collars.left.j (a,s)))) = P.collars.left.j (a,t)

def reorderType : Prop :=
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, 1 ≤ k → k < d →
  ∀ (P : TwoLayer C k) (m : Matching P.lower P.upper) (i : Index P.lower),
    Nonempty (Reordered P m i)

end JointTopology.ReorderData
