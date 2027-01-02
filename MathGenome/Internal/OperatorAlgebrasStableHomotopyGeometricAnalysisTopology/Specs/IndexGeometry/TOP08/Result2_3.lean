import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Smooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open JointTopology.HandleData Set
namespace IndexGeometry.TOP08.Surgery
open Geometry

/- p is the attaching sphere dimension, q the belt sphere dimension.
   Thus m = p + (q+1), with both zero-sphere cases included. -/
abbrev S (p : ℕ) := ↥(Metric.sphere (0 : V (p+1)) 1)
abbrev D (q : ℕ) := Disk (q+1)
abbrev Foot (p q : ℕ) := S p × D q
abbrev RingFace (p q : ℕ) := S p × S q
variable {p q : ℕ} {M : Space}

def center (q : ℕ) : D q := ⟨0, by simp⟩
def edge (x : S p) : D p := ⟨x.val, (mem_sphere_zero_iff_norm.mp x.property).le⟩
def cut (p q : ℕ) : Set (S p × V (q+1)) := {z | ‖z.2‖ ≤ 1}

open scoped Classical in
def extend (a : Foot p q → M) (z : S p × V (q+1)) : M :=
  a (z.1, if h : ‖z.2‖ ≤ 1 then ⟨z.2,h⟩ else center q)

abbrev model (p q : ℕ) := (𝓘(ℝ, V p)).prod 𝓘(ℝ, V (q+1))

def differential (a : Foot p q → M) (z : S p × V (q+1)) :=
  mfderivWithin (model p q) M.model (extend (M := M) a) (cut p q) z

/-- Full rank up to and including the rim. The derivative is within the
closed disk, so the arbitrary off-disk values in extend do not enter. -/
structure Datum (M : Space) (p q : ℕ) where
  dim : M.dim = p + (q+1)
  a : Foot p q → M
  inside : range a ⊆ M.model.interior M
  embedding : Topology.IsEmbedding a
  smooth : ContMDiffOn (model p q) M.model ∞ (extend (M := M) a) (cut p q)
  rank : ∀ z ∈ cut p q, Function.Bijective (differential (M := M) a z)

variable (A : Datum M p q)
def core (x : S p) : M := A.a (x,center q)

def splitting (x : S p) : (V p × V (q+1)) ≃ₗ[ℝ] GEO12.Tangent M (core A x) :=
  LinearEquiv.ofBijective (differential (M := M) A.a (x,0)).toLinearMap
    (A.rank (x,0) (by simp [cut]))

def corePlane (x : S p) :=
  LinearMap.range ((splitting A x).toLinearMap.comp (LinearMap.inl ℝ (V p) (V (q+1))))
abbrev Normal (x : S p) := GEO12.Tangent M (core A x) ⧸ corePlane A x

def diskDerivative (x : S p) : V (q+1) →ₗ[ℝ] Normal A x :=
  (corePlane A x).mkQ.comp ((splitting A x).toLinearMap.comp (LinearMap.inr ℝ _ _))

def exterior := (A.a '' {z | ‖z.2.val‖ < 1})ᶜ
def lip (z : RingFace p q) : ↥(exterior A) :=
  ⟨A.a (z.1,edge z.2), by
    rintro ⟨w,h,e⟩
    have hw := A.embedding.injective e
    subst w
    exact (mem_sphere_zero_iff_norm.mp z.2.property).not_lt h⟩

def glue {X Y Z : Type} (f : Z → X) (g : Z → Y) (u v : X ⊕ Y) :=
  ∃ z, u = .inl (f z) ∧ v = .inr (g z)

abbrev Outgoing := Quot (glue (lip A) (fun z => (edge z.1,z.2)))
abbrev Trace := Quot (glue (fun z => (A.a z,(1 : unitInterval)))
  (fun z => (edge z.1,z.2)))

def keep (x : ↥(exterior A)) : Outgoing A := Quot.mk _ (.inl x)
def insertFace (z : D p × S q) : Outgoing A := Quot.mk _ (.inr z)
def cylinder (z : M × unitInterval) : Trace A := Quot.mk _ (.inl z)
def block (z : D p × D q) : Trace A := Quot.mk _ (.inr z)
def incoming (x : M) := cylinder A (x,0)
def outgoingMap : Outgoing A → Trace A :=
  Quot.lift (Sum.elim (fun x => cylinder A (x.val,1))
    (fun z => block A (z.1,edge z.2))) (by
      rintro u v ⟨z,rfl,rfl⟩
      exact Quot.sound ⟨(z.1,edge z.2),rfl,rfl⟩)

def coreDisk (x : D p) := block A (x,center q)
def cocoreDisk (y : D q) := block A (center p,y)
def beltSphere (y : S q) := insertFace A (center p,y)

/-- A smooth continuation of the radial germ through the lip, and
the prescribed product germ along the possibly empty old boundary. -/
structure Germs where
  width : ℝ
  small : width ∈ Ioo (0 : ℝ) 1
  radial : RingFace p q × Ioo (-width) width → M
  patch : openProduct (ambient (fun z => (z.1.1.val,z.1.2.val,z.2.val)))
    (charts M.presentation) radial
  agrees : ∀ z (y : D q), y.val = (1 + z.2.val) • z.1.2.val →
    radial z = A.a (z.1.1,y)
  B : Space
  side : BoundaryMarking B M
  full : range side.incl = M.model.boundary M
  product : CollarChart side

def ray (r t : ℝ) : Plane := (r * Real.cos t, r * Real.sin t)

/-- Use a half-plane for smooth tests. For the underlying point in
the pushout multiply its polar angle by k. No smoothness of the
polar parameters themselves is required at the origin. -/
def sector {X Y : Type} (P : Plots X) (k w : ℝ) (R : X → Plane → Y → Prop) :
    Plots Y :=
  fun s f x => ∃ (g : s → X) (r t : s → ℝ), P s g x ∧ r x = 0 ∧
    ambient id s (fun y => ray (r y) (t y)) x ∧
    ∀ᶠ y in 𝓝 x, r y ∈ Ico 0 w ∧ t y ∈ Icc 0 Real.pi ∧
      R (g y) (ray (r y) (k * t y)) (f y)

variable (G : Germs A)

/-- Coordinates are outward disk radius minus one and depth below
the top. Negative depth enters the handle along its first radius. -/
def corner (z : RingFace p q) (u : Plane) (b : Trace A) : Prop :=
  (∃ (v : Ioo (-G.width) G.width) (t : unitInterval),
    v.val = u.1 ∧ t.val = 1 - u.2 ∧ b = cylinder A (G.radial (z,v),t)) ∨
  (∃ h : D p × D q, h.1.val = (1 + u.2) • z.1.val ∧
    h.2.val = (1 + u.1) • z.2.val ∧ b = block A h)

def sideCorner (top : Bool) (z : G.B) (u : Plane) (b : Trace A) : Prop :=
  ∃ t : unitInterval, t.val = (if top then 1 - u.2 else u.2) ∧
    b = cylinder A (G.product.enter (z,u.1),t)

/-- The open attaching wall uses the signed product of the cylinder
height collar and the inward radial collar in the first disk. -/
def wallPoint (z : Foot p q) (u : ℝ) (b : Trace A) : Prop :=
  (∃ t : unitInterval, t.val = 1 + u ∧ b = cylinder A (A.a z,t)) ∨
  (∃ x : D p, x.val = (1-u) • z.1.val ∧ b = block A (x,z.2))

def wallSmooth : Plots (Trace A) :=
  fun s f x => ∃ (z : s → Foot p q) (u : s → ℝ), ‖(z x).2.val‖ < 1 ∧ u x = 0 ∧
    ambient id s (fun y => ((z y).1.val,(z y).2.val,u y)) x ∧
    ∀ᶠ y in 𝓝 x, wallPoint A (z y) (u y) (f y)

def oldSmooth : Plots (Trace A) :=
  fun s f x => ∃ g : s → M × unitInterval,
    ((g x).2 = 1 → (g x).1 ∉ range A.a) ∧
    ((g x).1 ∈ M.model.boundary M → (g x).2 ≠ 0 ∧ (g x).2 ≠ 1) ∧
    pair (charts M.presentation) (ambient Subtype.val) s g x ∧
    f =ᶠ[𝓝 x] cylinder A ∘ g

def newSmooth : Plots (Trace A) :=
  fun s f x => ∃ g : s → D p × D q, ‖(g x).1.val‖ < 1 ∧
    handlePlots _ _ s g x ∧ f =ᶠ[𝓝 x] block A ∘ g

/-- Smooth plot germs on the actual quotient. A reentrant corner
has angle 3π/2 and a cylinder corner has angle π/2. Rounding by
angle rescaling is smooth off the vertex and preserves distance
on each boundary ray. -/
def tracePlots : Plots (Trace A) :=
  fun s f x => oldSmooth A s f x ∨ newSmooth A s f x ∨ wallSmooth A s f x ∨
    sector (ambient (fun z => (z.1.val,z.2.val))) (3/2) G.width (corner A G) s f x ∨
    ∃ top, sector (charts G.B.presentation) (1/2) (min G.product.width 1)
      (sideCorner A G top) s f x

def outgoingPlots : Plots (Outgoing A) :=
  fun s f x => tracePlots A G s (outgoingMap A ∘ f) x

/-- Smooth manifold presentations of the two specified quotients.
The full rounded boundary collar restricts to both ends, including
where they meet the vertical boundary. -/
structure Presentation where
  N : Space
  W : Space
  levelDim : N.dim = M.dim
  traceDim : W.dim = M.dim + 1
  level : Outgoing A ≃ₜ N
  body : Trace A ≃ₜ W
  levelAtlas : ∀ z, matchesAt (outgoingPlots A G) (charts N.presentation) level z
  traceAtlas : ∀ z, matchesAt (tracePlots A G) (charts W.presentation) body z
  boundary : W.model.boundary W = range (body ∘ incoming A) ∪
    range (body ∘ outgoingMap A) ∪
    (body ∘ cylinder A) '' {z | z.1 ∈ M.model.boundary M}
  face : Space
  marking : BoundaryMarking face W
  covers : range marking.incl = W.model.boundary W
  collar : Geometry.Collar marking

/-- This holds for every full disk parametrization, in particular
for the restriction of a framed tubular chart. -/
def normalFrameType : Prop :=
  ∀ {M : Space} {p q : ℕ} (A : Datum M p q) (x : S p),
    Function.Bijective (diskDerivative A x)

abbrev DatumType := type_of% @Datum
def DatumValue : DatumType := @Datum
abbrev coreType := type_of% @core
def coreValue : coreType := @core
abbrev corePlaneType := type_of% @corePlane
def corePlaneValue : corePlaneType := @corePlane
abbrev NormalType := type_of% @Normal
def NormalValue : NormalType := @Normal
abbrev diskDerivativeType := type_of% @diskDerivative
def diskDerivativeValue : diskDerivativeType := @diskDerivative
abbrev exteriorType := type_of% @exterior
def exteriorValue : exteriorType := @exterior
abbrev OutgoingType := type_of% @Outgoing
def OutgoingValue : OutgoingType := @Outgoing
abbrev TraceType := type_of% @Trace
def TraceValue : TraceType := @Trace
abbrev keepType := type_of% @keep
def keepValue : keepType := @keep
abbrev insertFaceType := type_of% @insertFace
def insertFaceValue : insertFaceType := @insertFace
abbrev cylinderType := type_of% @cylinder
def cylinderValue : cylinderType := @cylinder
abbrev blockType := type_of% @block
def blockValue : blockType := @block
abbrev incomingType := type_of% @incoming
def incomingValue : incomingType := @incoming
abbrev outgoingMapType := type_of% @outgoingMap
def outgoingMapValue : outgoingMapType := @outgoingMap
abbrev coreDiskType := type_of% @coreDisk
def coreDiskValue : coreDiskType := @coreDisk
abbrev cocoreDiskType := type_of% @cocoreDisk
def cocoreDiskValue : cocoreDiskType := @cocoreDisk
abbrev beltSphereType := type_of% @beltSphere
def beltSphereValue : beltSphereType := @beltSphere
abbrev GermsType := type_of% @Germs
def GermsValue : GermsType := @Germs
abbrev tracePlotsType := type_of% @tracePlots
def tracePlotsValue : tracePlotsType := @tracePlots
abbrev outgoingPlotsType := type_of% @outgoingPlots
def outgoingPlotsValue : outgoingPlotsType := @outgoingPlots
abbrev PresentationType := type_of% @Presentation
def PresentationValue : PresentationType := @Presentation

end IndexGeometry.TOP08.Surgery
