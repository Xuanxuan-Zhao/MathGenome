import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DetOrientation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Collars, boundary identifications and presentations (TOP02 chapters 3 and 5). -/
noncomputable section
namespace JointTopology.HandleData
open SmoothManifolds ModelData OrientationData BoundaryOrientationData TangentData
open Topology Filter Set
universe u v

/-- Test germs may have any Euclidean subset as domain, including half balls
and quadrants. Testing both directions thus includes inverse chart germs. -/
abbrev Plots (X : Type u) := ∀ {d : ℕ} (s : Set (Euclidean d)), (s → X) → s → Prop

/-- A single open neighborhood works simultaneously for all derivative orders. -/
def ambient {X : Type u} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : X → E) : Plots X :=
  fun {d} s f x => ∃ U : Set (Euclidean d), IsOpen U ∧ x.val ∈ U ∧
    ∃ g : Euclidean d → E, ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
      (fun y : s => g y.val) =ᶠ[𝓝 x] i ∘ f

def charts {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (S : Manifold n a X) : Plots X :=
  fun s f x => ContinuousAt f x ∧ ∀ c ∈ S.smoothStructure.val, f x ∈ c.source →
    ambient (fun z => (c z).val) s f x

def pair {X : Type u} {Y : Type v} (P : Plots X) (Q : Plots Y) : Plots (X × Y) :=
  fun s f x => P s (Prod.fst ∘ f) x ∧ Q s (Prod.snd ∘ f) x

def matchesAt {X : Type u} {Y : Type v} (P : Plots X) (Q : Plots Y)
    (j : X → Y) (z : X) : Prop :=
  ∀ (d : ℕ) (s : Set (Euclidean d)) (f : s → X) (x : s), f x = z →
    (P s f x ↔ Q s (j ∘ f) x)

def openProduct {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (P : Plots X) (Q : Plots Y) (j : X → Y) : Prop :=
  IsOpenEmbedding j ∧ ∀ z, matchesAt P Q j z

structure Body (n : ℕ) where
  X : Type u
  [top : TopologicalSpace X]
  kind : ModelKind
  smooth : Manifold n kind X

attribute [instance] Body.top
variable {n : ℕ}

structure Closed (n : ℕ) extends Body.{u} n where
  closed : IsClosedManifold smooth

structure Face (W : Body.{u} (n+1)) (L : Closed.{u} n) where
  incl : L.X → boundary W.smooth
  natural : Manifold n .euclidean (boundary W.smooth)
  induced : IsNaturalBoundary W.smooth natural
  embedding : IsSmoothEmbedding L.smooth natural incl
  components : IsClopen (range incl)

def Face.map {W : Body.{u} (n+1)} {L : Closed.{u} n} (F : Face W L) : L.X → W.X :=
  Subtype.val ∘ F.incl

/-- The base can also be an open part of a noncompact boundary. -/
structure Collar {X : Type u} [TopologicalSpace X] {a : ModelKind}
    (S : Manifold n a X) (W : Body.{v} (n+1)) (i : X → W.X) where
  width : ℝ
  pos : 0 < width
  j : X × Ico (0 : ℝ) width → W.X
  base : ∀ x, j (x, ⟨0, le_rfl, pos⟩) = i x
  inward : ∀ p, j p ∈ boundary W.smooth ↔ p.2.val = 0
  product : openProduct (pair (charts S) (ambient Subtype.val)) (charts W.smooth) j

structure Cobordism (A B : Closed.{u} n) where
  W : Body.{u} (n+1)
  compact : CompactSpace W.X
  incoming : Face W A
  outgoing : Face W B
  separate : Disjoint (range incoming.incl) (range outgoing.incl)
  cover : range incoming.incl ∪ range outgoing.incl = univ

structure Collared {A B : Closed.{u} n} (C : Cobordism A B) where
  left : Collar A.smooth C.W C.incoming.map
  right : Collar B.smooth C.W C.outgoing.map

def signed {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : ModelKind} {S : Manifold n a X} {T : Manifold n b Y}
    (o : Orientation S) (q : Orientation T) (f : X → Y) (reverse : Bool) : Prop :=
  ∀ x, ∃ E : TangentSpace S x ≃ₗ[ℝ] TangentSpace T (f x),
    DifferentialData.IsDifferential S T f x E.toLinearMap ∧
    Module.Ray.map (OrientationProductData.determinantMap n E) (o.val x) =
      if reverse then -(q.val (f x)) else q.val (f x)

structure Oriented (n : ℕ) extends Closed.{u} n where
  orient : Orientation smooth

def compatible {A B : Oriented.{u} n} (C : Cobordism A.toClosed B.toClosed)
    (o : Orientation C.W.smooth) : Prop :=
  (∃ i : Orientation C.incoming.natural, DetData.IsBoundaryOrientation o i ∧
    signed A.orient i C.incoming.incl true) ∧
  (∃ j : Orientation C.outgoing.natural, DetData.IsBoundaryOrientation o j ∧
    signed B.orient j C.outgoing.incl false)

/-- Realize classes as sets of all representatives. -/
def classOf (A : Closed.{u} n) : Set (Closed.{u} n) :=
  {B | ∃ f, IsDiffeomorphism A.smooth B.smooth f}

def orientedClassOf (A : Oriented.{u} n) : Set (Oriented.{u} n) :=
  {B | ∃ f, IsDiffeomorphism A.smooth B.smooth f ∧ signed A.orient B.orient f false}

def cobordant (P Q : range (@classOf.{u} n)) : Prop :=
  ∃ A ∈ P.val, ∃ B ∈ Q.val, Nonempty (Cobordism A B)

def orientedCobordant (P Q : range (@orientedClassOf.{u} n)) : Prop :=
  ∃ A ∈ P.val, ∃ B ∈ Q.val, ∃ C : Cobordism A.toClosed B.toClosed,
    ∃ o, compatible (A := A) (B := B) C o

/-- Use the Euclidean 2-norm, including for the empty index type. -/
abbrev V (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Disk (k : ℕ) := {x : V k // ‖x‖ ≤ 1}
abbrev Sphere (k : ℕ) := {x : V k // ‖x‖ = 1}
abbrev Handle (k q : ℕ) := Disk k × Disk q
abbrev Wall (k q : ℕ) := Sphere k × Disk q
abbrev Rim (k q : ℕ) := Sphere k × Sphere q

variable {k q : ℕ}

def handlePlots (k q : ℕ) : Plots (Handle k q) :=
  ambient (fun p => (p.1.val, p.2.val))

def wallPlots (k q : ℕ) : Plots (Wall k q) :=
  ambient (fun p => (p.1.val, p.2.val))

def wall (p : Wall k q) : Handle k q := (⟨p.1.val, p.1.property.le⟩, p.2)
def freeFace (k q : ℕ) : Set (Handle k q) := {p | ‖p.2.val‖ = 1}
def core (k q : ℕ) : Set (Handle k q) := {p | p.2.val = 0}
def cocore (k q : ℕ) : Set (Handle k q) := {p | p.1.val = 0}
def belt (k q : ℕ) : Set (Handle k q) := cocore k q ∩ freeFace k q
def attachingSphere (k q : ℕ) : Set (Wall k q) := {p | p.2.val = 0}

def rim (z : Rim k q) : Wall k q := (z.1, ⟨z.2.val, z.2.property.le⟩)

/-- A parametrization of the entire thickening retains the framing.
The inverse on its image must be smooth in the induced subset structure. -/
def framed (W : Body.{u} n) (a : Wall k q → W.X) : Prop :=
  k + q = n ∧ range a ⊆ boundary W.smooth ∧ IsEmbedding a ∧
    ∀ z, matchesAt (wallPlots k q) (charts W.smooth) a z

structure Pushout (W Y : Body.{u} n) (a : Wall k q → W.X) where
  old : W.X → Y.X
  block : Handle k q → Y.X
  oldEmb : IsEmbedding old
  blockEmb : IsEmbedding block
  meet : ∀ x p, old x = block p ↔ ∃ z, a z = x ∧ wall z = p
  quotientMap : IsQuotientMap (Sum.elim old block)

/-- Signed product neighborhoods of interior wall points. The two
restrictions are smooth collars in the original summands. -/
abbrev Band (U : Set (Wall k q)) (r : ℝ) := U × Ioo (-r) r
def bandPlots (U : Set (Wall k q)) (r : ℝ) : Plots (Band U r) :=
  ambient (fun p => (p.1.val.1.val, p.1.val.2.val, p.2.val))

variable {W Y : Body.{u} n} {a : Wall k q → W.X}

def signedPatch (P : Pushout W Y a) (z : Wall k q) : Prop :=
  ∃ (U : Set (Wall k q)) (r : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < r ∧
    U ⊆ {p | ‖p.2.val‖ < 1} ∧
    ∃ (j : Band U r → Y.X)
      (l : U × Ico (0 : ℝ) r → W.X) (h : U × Ico (0 : ℝ) r → Handle k q),
      openProduct (bandPlots U r) (charts Y.smooth) j ∧
      openProduct (ambient (fun p => (p.1.val.1.val, p.1.val.2.val, p.2.val)))
        (charts W.smooth) l ∧
      openProduct (ambient (fun p => (p.1.val.1.val, p.1.val.2.val, p.2.val)))
        (handlePlots k q) h ∧
      (∀ p, p.2.val = 0 → l p = a p.1.val ∧ h p = wall p.1.val) ∧
      ∀ p t, p.2.val = t.val → j (p.1,t) = P.old (l p) ∧
        ∀ s, s.val = -t.val → j (p.1,s) = P.block (h p)

abbrev Plane := ℝ × ℝ
def square (r : ℝ) : Set Plane := {p | |p.1| < r ∧ |p.2| < r}
def angle (r : ℝ) : Set Plane := {p | p ∈ square r ∧ (0 ≤ p.1 ∨ 0 ≤ p.2)}
def leftHalf (r : ℝ) : Set Plane := {p | p ∈ square r ∧ 0 ≤ p.1}
def quadrant (r : ℝ) : Set Plane := {p | p ∈ square r ∧ p.1 ≤ 0 ∧ 0 ≤ p.2}

def seamPlots (k q : ℕ) (D : Set Plane) : Plots (Rim k q × D) :=
  ambient (fun p => (p.1.1.val, p.1.2.val, p.2.val))

/-- In the common square u is positive on the old side and v is
positive going into the wall. Pull the rounded graph domain back
to the pushout using a homeomorphism fixed outside a smaller square. -/
structure Rounding (P : Pushout W Y a) where
  radius : ℝ
  support : ℝ
  pos : 0 < support
  small : support < radius
  graph : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) graph
  domain : Set Plane
  shape : domain = {p | p ∈ square radius ∧ graph (p.1 - p.2) ≤ p.1 + p.2}
  change : (angle radius) ≃ₜ domain
  fixed : ∀ p, p.val ∉ square support → (change p).val = p.val
  chart : Rim k q × domain → Y.X
  product : openProduct (seamPlots k q domain) (charts Y.smooth) chart
  left : Rim k q × leftHalf radius → W.X
  right : Rim k q × quadrant radius → Handle k q
  leftProduct : openProduct (seamPlots k q _) (charts W.smooth) left
  rightProduct : openProduct (seamPlots k q _) (handlePlots k q) right
  leftFace : ∀ p, left p ∈ boundary W.smooth ↔ p.2.val.1 = 0
  rightWall : ∀ p, right p ∈ range wall ↔ p.2.val.1 = 0
  rightFree : ∀ p, right p ∈ freeFace k q ↔ p.2.val.2 = 0
  center : ∀ p, p.2.val = (0,0) → right p = wall (rim p.1)
  oldChart : ∀ p, P.old (left p) =
    chart (p.1, change ⟨p.2.val, p.2.property.1, Or.inl p.2.property.2⟩)
  blockChart : ∀ p, P.block (right p) =
    chart (p.1, change ⟨p.2.val, p.2.property.1, Or.inr p.2.property.2.2⟩)

def Rounding.zone {P : Pushout W Y a} (R : Rounding P) : Set Y.X :=
  R.chart '' {p | (R.change.symm p.2).val ∈ square R.support}

/-- The chart on the rounding covers the modified region. Everywhere
else retain the original smooth germs and glue by signed collars. -/
structure Attachment (W Y : Body.{u} n) (a : Wall k q → W.X) extends Pushout W Y a where
  foot : framed W a
  rounding : Rounding toPushout
  original : ∀ x, old x ∉ rounding.zone → x ∉ range a →
    matchesAt (charts W.smooth) (charts Y.smooth) old x
  added : ∀ p, block p ∉ rounding.zone → p ∉ range wall →
    matchesAt (handlePlots k q) (charts Y.smooth) block p
  glue : ∀ z, old (a z) ∉ rounding.zone → signedPatch toPushout z

/-- A regular layer. The bottom is glued to exactly the selected
outgoing components. Both closed halves are smooth up to the cut. -/
structure Layer (W Y : Body.{u} n) (L : Closed.{u} (n-1)) where
  old : W.X → Y.X
  foot : L.X → boundary W.smooth
  clopen : IsClopen (range foot)
  footEmb : IsSmoothEmbedding L.smooth W.smooth (Subtype.val ∘ foot)
  oldEmb : IsSmoothEmbedding W.smooth Y.smooth old
  strip : L.X × unitInterval → Y.X
  stripEmb : IsEmbedding strip
  product : ∀ z, matchesAt (pair (charts L.smooth) (ambient Subtype.val))
    (charts Y.smooth) strip z
  bottom : ∀ x, strip (x,0) = old (foot x).val
  meet : ∀ z, strip z ∈ range old ↔ z.2 = 0
  cover : range strip ∪ range old = univ
  top : ∀ z, strip z ∈ boundary Y.smooth ↔ z.2 = 1

def transportFoot (f : W.X → Y.X) (a : Wall k q → W.X) : Wall k q → Y.X :=
  f ∘ a

/-- The index list is chronological. Keep the whole initial marking,
protecting its bottom. At a change of coordinates all later feet live
on the new stage, with their old parametrizations recovered by pullback. -/
inductive Presentation {I : Type u} (bottom : Set I) :
    (W : Body.{u} n) → (I → W.X) → List ℕ → (Y : Body.{u} n) → (I → Y.X) → Type (u+1)
  | start (W i) : Presentation bottom W i [] W i
  | rename {W i ks X j Y} (prev : Presentation bottom W i ks X j)
      (f : X.X → Y.X) (hf : IsDiffeomorphism X.smooth Y.smooth f) :
      Presentation bottom W i ks Y (f ∘ j)
  | collar {W i ks X j Y} (prev : Presentation bottom W i ks X j)
      {L : Closed.{u} (n-1)} (step : Layer X Y L)
      (away : Disjoint (j '' bottom) (range (Subtype.val ∘ step.foot))) :
      Presentation bottom W i ks Y (step.old ∘ j)
  | attach {W i ks X j Y k q} (prev : Presentation bottom W i ks X j)
      {a : Wall k q → X.X} (step : Attachment X Y a)
      (away : Disjoint (j '' bottom) (range a))
      (fixed : Disjoint ((step.old ∘ j) '' bottom) step.rounding.zone) :
      Presentation bottom W i (ks ++ [k]) Y (step.old ∘ j)

def closedPresentation (M : Closed.{u} n) (ks : List ℕ) : Prop :=
  ∃ W : Body.{u} n, IsEmpty W.X ∧
    Nonempty (Presentation (I := ULift.{u} Empty) ∅ W (fun x => x.down.elim)
      ks M.toBody (fun x => x.down.elim))

def initialProduct (A : Closed.{u} n) (W : Body.{u} (n+1))
    (i : A.X × unitInterval → W.X) : Prop :=
  openProduct (pair (charts A.smooth) (ambient Subtype.val)) (charts W.smooth) i ∧
    Function.Surjective i

/-- Allow restriction of each prescribed collar. The initial product
is kept on a smaller strip and the last layer is the outgoing collar,
read in reverse. -/
def relativePresentation {A B : Closed.{u} n} {C : Cobordism A B}
    (D : Collared C) (ks : List ℕ) : Prop :=
  ∃ (W X : Body.{u} (n+1)) (i : A.X × unitInterval → W.X)
    (j : A.X × unitInterval → X.X) (last : Layer X C.W B),
    initialProduct A W i ∧
    Nonempty (Presentation {p | p.2 = 0} W i ks X j) ∧
    Disjoint (j '' {p | p.2 = 0}) (range (Subtype.val ∘ last.foot)) ∧
    (∃ r : ℝ, 0 < r ∧ r < D.right.width ∧ ∀ b (t : unitInterval)
      (s : Ico (0 : ℝ) D.right.width), s.val = r * (1 - t.val) →
        last.strip (b,t) = D.right.j (b,s)) ∧
    (∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < D.left.width ∧
      ∀ a (t : unitInterval) (s : Ico (0 : ℝ) D.left.width), t.val ≤ δ →
        s.val = r * t.val → last.old (j (a,t)) = D.left.j (a,s))

def BodyType := ℕ → Type (u+1)
def BodyValue : BodyType := @Body

def ClosedType := ℕ → Type (u+1)
def ClosedValue : ClosedType := @Closed

def FaceType := ∀ {n : ℕ}, Body.{u} (n+1) → Closed.{u} n → Type u
def FaceValue : FaceType := @Face

def CollarType := ∀ {n : ℕ} {X : Type u} [TopologicalSpace X] {a : ModelKind}, Manifold n a X → (W : Body.{v} (n+1)) → (X → W.X) → Type (max u v)
def CollarValue : CollarType := @Collar

def CobordismType := ∀ {n : ℕ}, Closed.{u} n → Closed.{u} n → Type (u+1)
def CobordismValue : CobordismType := @Cobordism

def CollaredType := ∀ {n : ℕ} {A B : Closed.{u} n}, Cobordism A B → Type u
def CollaredValue : CollaredType := @Collared

def OrientedType := ℕ → Type (u+1)
def OrientedValue : OrientedType := @Oriented

def compatibleType := ∀ {n : ℕ} {A B : Oriented.{u} n} (C : Cobordism A.toClosed B.toClosed), Orientation C.W.smooth → Prop
def compatibleValue : compatibleType := @compatible

def classOfType := ∀ {n : ℕ}, Closed.{u} n → Set (Closed.{u} n)
def classOfValue : classOfType := @classOf

def orientedClassOfType := ∀ {n : ℕ}, Oriented.{u} n → Set (Oriented.{u} n)
def orientedClassOfValue : orientedClassOfType := @orientedClassOf

def cobordantType := ∀ {n : ℕ}, range (@classOf.{u} n) → range (@classOf.{u} n) → Prop
def cobordantValue : cobordantType := @cobordant

def orientedCobordantType := ∀ {n : ℕ}, range (@orientedClassOf.{u} n) → range (@orientedClassOf.{u} n) → Prop
def orientedCobordantValue : orientedCobordantType := @orientedCobordant

def DiskType := ℕ → Type
def DiskValue : DiskType := @Disk

def SphereType := ℕ → Type
def SphereValue : SphereType := @Sphere

def HandleType := ℕ → ℕ → Type
def HandleValue : HandleType := @Handle

def WallType := ℕ → ℕ → Type
def WallValue : WallType := @Wall

def RimType := ℕ → ℕ → Type
def RimValue : RimType := @Rim

def handlePlotsType := ∀ k q, Plots (Handle k q)
def handlePlotsValue : handlePlotsType := @handlePlots

def wallPlotsType := ∀ k q, Plots (Wall k q)
def wallPlotsValue : wallPlotsType := @wallPlots

def wallType := ∀ {k q : ℕ}, Wall k q → Handle k q
def wallValue : wallType := @wall

def freeFaceType := ∀ k q, Set (Handle k q)
def freeFaceValue : freeFaceType := @freeFace

def coreType := ∀ k q, Set (Handle k q)
def coreValue : coreType := @core

def cocoreType := ∀ k q, Set (Handle k q)
def cocoreValue : cocoreType := @cocore

def beltType := ∀ k q, Set (Handle k q)
def beltValue : beltType := @belt

def attachingSphereType := ∀ k q, Set (Wall k q)
def attachingSphereValue : attachingSphereType := @attachingSphere

def framedType := ∀ {n k q : ℕ} (W : Body.{u} n), (Wall k q → W.X) → Prop
def framedValue : framedType := @framed

def PushoutType := ∀ {n k q : ℕ} (W Y : Body.{u} n), (Wall k q → W.X) → Type u
def PushoutValue : PushoutType := @Pushout

def RoundingType := ∀ {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X}, Pushout W Y a → Type u
def RoundingValue : RoundingType := @Rounding

def AttachmentType := ∀ {n k q : ℕ} (W Y : Body.{u} n), (Wall k q → W.X) → Type u
def AttachmentValue : AttachmentType := @Attachment

def LayerType := ∀ {n : ℕ}, Body.{u} n → Body.{u} n → Closed.{u} (n-1) → Type u
def LayerValue : LayerType := @Layer

def transportFootType := ∀ {n k q : ℕ} {W Y : Body.{u} n}, (W.X → Y.X) → (Wall k q → W.X) → Wall k q → Y.X
def transportFootValue : transportFootType := @transportFoot

def PresentationType := ∀ {n : ℕ} {I : Type u}, Set I → (W : Body.{u} n) → (I → W.X) → List ℕ → (Y : Body.{u} n) → (I → Y.X) → Type (u+1)
def PresentationValue : PresentationType := @Presentation

def closedPresentationType := ∀ {n : ℕ}, Closed.{u} n → List ℕ → Prop
def closedPresentationValue : closedPresentationType := @closedPresentation

def relativePresentationType := ∀ {n : ℕ} {A B : Closed.{u} n} {C : Cobordism A B}, Collared C → List ℕ → Prop
def relativePresentationValue : relativePresentationType := @relativePresentation

end JointTopology.HandleData
