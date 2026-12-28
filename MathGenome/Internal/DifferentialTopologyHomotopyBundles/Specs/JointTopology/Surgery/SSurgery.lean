import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles
import Mathlib.Topology.Homotopy.Equiv

/-! TOP02 chapter 6. The level dimension is d, so n = d+1.
All quotient models carry markings, including on the entire free face. -/
noncomputable section
namespace JointTopology.SurgeryData
open HandleData Topology Set
universe u
variable {d k q : ℕ} {L M : Closed.{u} d}

structure Framing (L : Closed.{u} d) (k q : ℕ) where
  dim : k + q = d + 1
  a : Wall k q → L.X
  emb : IsEmbedding a
  smooth : ∀ z, matchesAt (wallPlots k q) (charts L.smooth) a z

def complement (a : Framing L k q) : Set L.X :=
  (a.a '' {p | ‖p.2.val‖ < 1})ᶜ

def free (p : Wall q k) : Handle k q := (wall p).swap

/-- Product collars on the two cut pieces have one signed coordinate
in the replacement. The inverse germs on the pieces are included. -/
structure Replacement (a : Framing L k q) (M : Closed.{u} d) where
  keep : complement a → M.X
  insert : Wall q k → M.X
  kept : IsEmbedding keep
  inserted : IsEmbedding insert
  keepSmooth : ∀ x, matchesAt (fun s f t => charts L.smooth s (Subtype.val ∘ f) t)
    (charts M.smooth) keep x
  insertSmooth : ∀ x, matchesAt (wallPlots q k) (charts M.smooth) insert x
  meet : ∀ x y, keep x = insert y ↔ ∃ z : Rim k q,
    x.val = a.a (rim z) ∧ y = rim z.swap
  quotientMap : IsQuotientMap (Sum.elim keep insert)
  width : ℝ
  pos : 0 < width
  seam : Rim k q × Ioo (-width) width → M.X
  product : openProduct (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
    (charts M.smooth) seam
  center : ∀ p, p.2.val = 0 → seam p = insert (rim p.1.swap)
  sides : ∀ p, (seam p ∈ range keep ↔ 0 ≤ p.2.val) ∧
    (seam p ∈ range insert ↔ p.2.val ≤ 0)

variable {W Y : Body.{u} (d+1)}

/-- Identify both parts of the replacement with the actual boundary of
the rounded pushout. In particular the belt has its original disk coordinates. -/
structure Step (F : Face W L) (G : Face Y M) (a : Framing L k q) where
  glue : Attachment W Y (F.map ∘ a.a)
  endMap : Replacement a M
  oldEnd : ∀ x, G.map (endMap.keep x) = glue.old (F.map x.val)
  newEnd : ∀ p, G.map (endMap.insert p) = glue.block (free p)

structure Trace (a : Framing L k q) (C : Cobordism L M) where
  collars : Collared C
  cylinder : Body.{u} (d+1)
  parametrization : L.X × unitInterval → cylinder.X
  product : initialProduct L cylinder parametrization
  top : Face cylinder L
  level : ∀ x, top.map x = parametrization (x,1)
  step : Step top C.outgoing a
  bottom : ∀ x, step.glue.old (parametrization (x,0)) = C.incoming.map x

def coreDisk {a : Framing L k q} {C : Cobordism L M} (T : Trace a C) : Set C.W.X :=
  T.step.glue.block '' core k q

def cocoreDisk {a : Framing L k q} {C : Cobordism L M} (T : Trace a C) : Set C.W.X :=
  T.step.glue.block '' cocore k q

def attaching (a : Framing L k q) : Set L.X := a.a '' attachingSphere k q

def beltSphere {a : Framing L k q} (R : Replacement a M) : Set M.X :=
  R.insert '' (free ⁻¹' belt k q)

/-- Attach disjoint feet in sequence. Each entry records its foot on
the *original* level and its block in the *current* body. -/
abbrev Mark (L : Closed.{u} d) (Y : Body.{u} (d+1)) (k q : ℕ) :=
  Framing L k q × (Handle k q → Y.X)

inductive Batch (F : Face W L) (k q : ℕ) :
    {Y : Body.{u} (d+1)} → {M : Closed.{u} d} → Face Y M →
    (W.X → Y.X) → List (Mark L Y k q) → Type (u+1)
  | start {Y : Body.{u} (d+1)} {M : Closed.{u} d} (G : Face Y M) (f : W.X → Y.X)
      (hf : IsDiffeomorphism W.smooth Y.smooth f)
      (hG : range G.map = range (f ∘ F.map)) :
      Batch F k q G f []
  | add {X N} {H : Face X N} {f ms} (prev : Batch F k q H f ms)
      {Y : Body.{u} (d+1)} {M : Closed.{u} d} {G : Face Y M} (a : Framing L k q) (b : Framing N k q)
      (step : Step H G b)
      (transport : H.map ∘ b.a = f ∘ F.map ∘ a.a)
      (apart : ∀ m ∈ ms, Disjoint (range a.a) (range m.1.a))
      (locality : ∀ m ∈ ms, Disjoint (range (step.glue.old ∘ m.2)) step.glue.rounding.zone) :
      Batch F k q G (step.glue.old ∘ f)
        ((a,step.glue.block) :: ms.map (fun m => (m.1,step.glue.old ∘ m.2)))

/-- A regular extension of the designated outgoing components, with
the level coordinates transported to the far end. -/
inductive Extension (F : Face W L) :
    {Y : Body.{u} (d+1)} → Face Y L → (W.X → Y.X) → Type (u+1)
  | skip : Extension F F id
  | strip {Y : Body.{u} (d+1)} (G : Face Y L) (s : Layer W Y L)
      (bottom : ∀ x, (s.foot x).val = F.map x)
      (top : ∀ x, s.strip (x,1) = G.map x) : Extension F G s.old

structure HandleLayer (F : Face W L) (G : Face Y M) (k q : ℕ) where
  dim : k + q = d + 1
  cut : Body.{u} (d+1)
  outgoing : Face cut M
  beforeStrip : W.X → cut.X
  marks : List (Mark L cut k q)
  handles : Batch F k q outgoing beforeStrip marks
  afterStrip : cut.X → Y.X
  extension : Extension outgoing G afterStrip

def HandleLayer.old {F : Face W L} {G : Face Y M} (P : HandleLayer F G k q) :
    W.X → Y.X := P.afterStrip ∘ P.beforeStrip

/-- Marked incoming cylinder, with the intermediate level parametrized
independently of the bottom. -/
structure Cylinder {A L : Closed.{u} d} (C : Cobordism A L) where
  j : A.X × unitInterval → C.W.X
  product : initialProduct A C.W j
  base : ∀ x, j (x,0) = C.incoming.map x
  top : range (fun x => j (x,1)) = range C.outgoing.map

structure TwoLayer {A B : Closed.{u} d} (C : Cobordism A B) (k : ℕ) where
  collars : Collared C
  initialLevel : Closed.{u} d
  middle : Closed.{u} d
  initial : Cobordism A initialLevel
  cylinder : Cylinder initial
  intermediate : Cobordism A middle
  lower : HandleLayer initial.outgoing intermediate.outgoing k (d+1-k)
  upper : HandleLayer intermediate.outgoing C.outgoing (k+1) (d-k)
  lowerBase : lower.old ∘ initial.incoming.map = intermediate.incoming.map
  upperBase : upper.old ∘ intermediate.incoming.map = C.incoming.map
  incomingGerm : ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < collars.left.width ∧
    ∀ a (t : unitInterval) (s : Ico (0 : ℝ) collars.left.width), t.val ≤ δ →
      s.val = r * t.val →
      upper.old (lower.old (cylinder.j (a,t))) = collars.left.j (a,s)

def IsHCobordism (C : Cobordism L M) : Prop :=
  (∃ e : ContinuousMap.HomotopyEquiv L.X C.W.X, ⇑e.toFun = C.incoming.map) ∧
  (∃ e : ContinuousMap.HomotopyEquiv M.X C.W.X, ⇑e.toFun = C.outgoing.map)
-- Contracts

def FramingType := ∀ {d : ℕ}, Closed.{u} d → ℕ → ℕ → Type u
def FramingValue : FramingType := @Framing

def complementType := ∀ {d k q : ℕ} {L : Closed.{u} d}, Framing L k q → Set L.X
def complementValue : complementType := @complement

def freeType := ∀ {k q : ℕ}, Wall q k → Handle k q
def freeValue : freeType := @free

def ReplacementType := ∀ {d k q : ℕ} {L : Closed.{u} d}, Framing L k q → Closed.{u} d → Type u
def ReplacementValue : ReplacementType := @Replacement

def StepType := ∀ {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}, Face W L → Face Y M → Framing L k q → Type u
def StepValue : StepType := @Step

def TraceType := ∀ {d k q : ℕ} {L M : Closed.{u} d}, Framing L k q → Cobordism L M → Type (u+1)
def TraceValue : TraceType := @Trace

def coreDiskType := ∀ {d k q : ℕ} {L M : Closed.{u} d}, ∀ {a : Framing L k q} {C : Cobordism L M}, Trace a C → Set C.W.X
def coreDiskValue : coreDiskType := @coreDisk

def cocoreDiskType := ∀ {d k q : ℕ} {L M : Closed.{u} d}, ∀ {a : Framing L k q} {C : Cobordism L M}, Trace a C → Set C.W.X
def cocoreDiskValue : cocoreDiskType := @cocoreDisk

def attachingType := ∀ {d k q : ℕ} {L : Closed.{u} d}, Framing L k q → Set L.X
def attachingValue : attachingType := @attaching

def beltSphereType := ∀ {d k q : ℕ} {L M : Closed.{u} d}, ∀ {a : Framing L k q}, Replacement a M → Set M.X
def beltSphereValue : beltSphereType := @beltSphere

def HandleLayerType := ∀ {d : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}, Face W L → Face Y M → ℕ → ℕ → Type (u+1)
def HandleLayerValue : HandleLayerType := @HandleLayer

def CylinderType := ∀ {d : ℕ} {A B : Closed.{u} d}, Cobordism A B → Type u
def CylinderValue : CylinderType := @Cylinder

def TwoLayerType := ∀ {d : ℕ} {A B : Closed.{u} d}, Cobordism A B → ℕ → Type (u+1)
def TwoLayerValue : TwoLayerType := @TwoLayer

def IsHCobordismType := ∀ {d : ℕ} {A B : Closed.{u} d}, Cobordism A B → Prop
def IsHCobordismValue : IsHCobordismType := @IsHCobordism

end JointTopology.SurgeryData
