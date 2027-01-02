import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Smooth
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.LocallyFinite

noncomputable section
open scoped ContDiff unitInterval
open SmoothManifolds.ModelData
open SmoothManifolds (ModelKind)

namespace IndexGeometry.TOP08.Structures

/-- We record simplices including the empty face. The vertex type may
contain unused labels. Local finiteness allows noncompact smoothings. -/
structure Complex (V : Type) where
  faces : Set (Finset V)
  empty : ∅ ∈ faces
  down : ∀ {s t}, t ∈ faces → s ⊆ t → s ∈ faces
  finiteStar : ∀ v, {s ∈ faces | v ∈ s}.Finite

open Classical in
def link {V : Type} (K : Complex V) (v : V) (hv : {v} ∈ K.faces) : Complex V where
  faces := {s ∈ K.faces | v ∉ s ∧ insert v s ∈ K.faces}
  empty := ⟨K.empty, by simp, by simpa using hv⟩
  down := by
    intro s t h sub
    exact ⟨K.down h.1 sub, fun a => h.2.1 (sub a),
      K.down h.2.2 (Finset.insert_subset_insert v sub)⟩
  finiteStar w := (K.finiteStar w).subset fun _ h => ⟨h.1.1, h.2⟩

open Classical in
def closedStar {V : Type} (K : Complex V) (v : V) (hv : {v} ∈ K.faces) :=
  (link K v hv).faces ∪ (insert v '' (link K v hv).faces)

open Classical in
def faceSet {V : Type} (s : Finset V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, i ∉ s → x i = 0) ∧ ∑ i ∈ s, x i = 1}

def realization {V : Type} (K : Complex V) := ⋃ s ∈ K.faces, faceSet s

abbrev Triangulation {V : Type} (K : Complex V) (X : Type) [TopologicalSpace X] :=
  ↥(realization K) ≃ₜ X

section Linear
variable {X E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F]

/-- On the indicated part of X, read b in the coordinates a.
The simplices cover exactly the coordinate domain, meet in common
faces, and are locally finite relative to that domain. All subfaces
can equivalently be adjoined. -/
def PLOn (D : Set X) (a : X → E) (b : X → F) : Prop :=
  let S := a '' D
  ∃ T : Set (Finset E),
    (∀ s ∈ T, AffineIndependent ℝ (fun x : ↥s => x.val)) ∧
    (⋃ s ∈ T, convexHull ℝ (s : Set E)) = S ∧
    LocallyFinite (fun s : ↥T => {x : ↥S | x.val ∈ convexHull ℝ (s.val : Set E)}) ∧
    (∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((s : Set E) ∩ (t : Set E))) ∧
    ∀ s ∈ T, ∃ L : E →ᵃ[ℝ] F, ∀ x ∈ D, a x ∈ convexHull ℝ (s : Set E) → L (a x) = b x

end Linear

variable {V W X : Type} {n : ℕ} {k : ModelKind}

/-- Linear coordinates of the realization use all barycentric coordinates. -/
def PLHomeomorphism (K : Complex V) (L : Complex W) :=
  {h : Triangulation K ↥(realization L) //
    PLOn Set.univ Subtype.val (fun x => (h x).val) ∧
    PLOn Set.univ Subtype.val (fun x => (h.symm x).val)}

def sphereBoundary (n : ℕ) : Complex (Fin (n+1)) where
  faces := {s | s ≠ Finset.univ}
  empty := by
    intro h
    have he : (∅ : Finset (Fin (n+1))) = Finset.univ := h
    exact Finset.notMem_empty (0 : Fin (n+1)) (he.symm ▸ Finset.mem_univ 0)
  down := by
    intro s t ht h e
    exact ht (Finset.univ_subset_iff.mp (e ▸ h))
  finiteStar _ := Set.toFinite _

def SphericalLinks (K : Complex V) (n : ℕ) : Prop :=
  ∀ (v : V) (hv : {v} ∈ K.faces),
    Nonempty (PLHomeomorphism (link K v hv) (sphereBoundary n))

variable [TopologicalSpace X]

abbrev TopologicalAtlas (A : Set (ModelChart n k X)) := SmoothManifolds.AtlasData.IsAtlas A
abbrev SmoothAtlas (A : Set (ModelChart n k X)) :=
  SmoothManifolds.AtlasData.IsContDiffAtlas ⊤ A

def PLAtlas (A : Set (ModelChart n k X)) : Prop :=
  TopologicalAtlas A ∧ ∀ c ∈ A, ∀ d ∈ A,
    PLOn (c.source ∩ d.source) (fun x => (c x).val) (fun x => (d x).val)

structure TopManifold where
  dim : ℕ
  kind : ModelKind
  carrier : Type
  [top : TopologicalSpace carrier]
  data : TopologicalManifold dim kind carrier

attribute [instance] TopManifold.top
instance : CoeSort TopManifold Type := ⟨TopManifold.carrier⟩

structure PLManifold extends TopManifold where
  pl : PLAtlas data.atlas

instance : CoeSort PLManifold Type := ⟨fun P => P.carrier⟩
instance (P : PLManifold) : TopologicalSpace P := P.top

abbrev Marking (P : PLManifold) (M : TopManifold) := P ≃ₜ M

def Combinatorial (M : TopManifold) (K : Complex V) (_ : Triangulation K M) : Prop :=
  K.faces.Finite ∧ CompactSpace M ∧
  (∀ c ∈ M.data.atlas, ∀ x ∈ c.source,
    (c x).val ∈ interior (modelSet M.dim M.kind)) ∧ SphericalLinks K M.dim

/-- Ambient coordinates on an open patch, also used for transported charts. -/
structure Patch (Y E : Type) where
  dom : Set Y
  coord : Y → E

def patches (A : Set (ModelChart n k X)) : Set (Patch X (Euclidean n)) :=
  (fun c : ModelChart n k X => Patch.mk c.source (fun x => (c x).val)) '' A

def PLTriangulation {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (A : Set (Patch X E)) (K : Complex V) (h : Triangulation K X) : Prop :=
  ∀ c ∈ A, PLOn (h ⁻¹' c.dom) Subtype.val (c.coord ∘ h) ∧
    PLOn c.dom c.coord (fun x => (h.symm x).val)

/-- Restrict to the coordinates on the actual face. In these coordinates
the affine span is sum = 1 and the translation space is sum = 0.
Ambient chart extensions need not stay in the target half-space. -/
def SmoothTriangulation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set (Patch X E)) (K : Complex V) (h : Triangulation K X) : Prop :=
  ∀ s ∈ K.faces, ∀ c ∈ A, ∀ x : ↥(realization K), x.val ∈ faceSet s → h x ∈ c.dom →
    let r := fun y : ↥(realization K) => fun i : ↥s => y.val i.val
    ∃ U : Set (↥s → ℝ), IsOpen U ∧ r x ∈ U ∧
      ∃ g : (↥s → ℝ) → E, ContDiffOn ℝ ∞ g U ∧
        Set.InjOn (fderiv ℝ g (r x)) {w | ∑ i, w i = 0} ∧
        ∀ y : ↥(realization K), y.val ∈ faceSet s → r y ∈ U →
          h y ∈ c.dom ∧ g (r y) = c.coord (h y)

def Compatible (P : PLManifold) (N : Geometry.Space) (f : P ≃ₜ N) : Prop :=
  ∃ (B : Type) (K : Complex B) (h : Triangulation K P),
    PLTriangulation (patches P.data.atlas) K h ∧
    SmoothTriangulation (patches N.presentation.smoothStructure.val) K (h.trans f)

structure MarkedSmoothing (P : PLManifold) where
  target : Geometry.Space
  map : P ≃ₜ target
  compatible : Compatible P target map

/-- A marked structure is read on the base via its marking.
The two directions of marking therefore entail opposite transports. -/
def markedPL {P : PLManifold} {M : TopManifold} (f : Marking P M) :=
  (fun c : Patch P (Euclidean P.dim) =>
    Patch.mk (f.symm ⁻¹' c.dom) (c.coord ∘ f.symm)) '' patches P.data.atlas

def markedSmooth {P : PLManifold} (s : MarkedSmoothing P) :=
  (fun c : Patch s.target (Euclidean s.target.dim) =>
    Patch.mk (s.map ⁻¹' c.dom) (c.coord ∘ s.map)) '' patches s.target.presentation.smoothStructure.val

abbrev CylinderModel (n : ℕ) := ModelSpace n .halfSpace × I
abbrev Ambient (n : ℕ) := Euclidean n × ℝ

def productCharts (A : Set (Patch X (Euclidean n))) : Set (Patch (X × I) (Ambient n)) :=
  (fun c : Patch X (Euclidean n) =>
    Patch.mk (Prod.fst ⁻¹' c.dom) (fun z : X × I => (c.coord z.1, z.2.val))) '' A

/-- The cylinder model allows corners where the side meets an end.
Smooth regularity below limits where these corners occur. -/
structure CylinderAtlas (Y : Type) [TopologicalSpace Y] (n : ℕ) where
  charts : Set (OpenPartialHomeomorph (Y × I) (CylinderModel n))
  cover : ∀ z, ∃ c ∈ charts, z ∈ c.source

def cylinderCharts (C : CylinderAtlas X n) : Set (Patch (X × I) (Ambient n)) :=
  (fun c : OpenPartialHomeomorph (X × I) (CylinderModel n) =>
    Patch.mk c.source (fun z => ((c z).1.val, (c z).2.val))) '' C.charts

inductive Category where
  | topological
  | pl
  | smooth

/-- Restrictions to a fixed subset compare the induced structures.
For a non-open subset take local extensions of the coordinate
changes. On open overlaps the PL condition uses subdivisions directly. -/
def Change (r : Category) (D : Set (X × I)) (a b : X × I → Ambient n) : Prop :=
  match r with
  | .topological => ∃ g : Ambient n → Ambient n, ContinuousOn g (a '' D) ∧
      ∀ y ∈ D, g (a y) = b y
  | .pl => ∀ x ∈ D, ∃ U : Set (Ambient n), IsOpen U ∧ a x ∈ U ∧
      ∃ g : Ambient n → Ambient n, PLOn U id g ∧ ∀ y ∈ D, a y ∈ U → g (a y) = b y
  | .smooth => ∀ x ∈ D, ∃ U : Set (Ambient n), IsOpen U ∧ a x ∈ U ∧
      ∃ g : Ambient n → Ambient n, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ D, a y ∈ U → g (a y) = b y

def Matches (r : Category) (D : Set (X × I))
    (A B : Set (Patch (X × I) (Ambient n))) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B,
    let S := D ∩ a.dom ∩ b.dom
    Change r S a.coord b.coord ∧ Change r S b.coord a.coord

def RegularCylinder (r : Category) (C : CylinderAtlas X n) : Prop :=
  match r with
  | .pl => ∀ a ∈ cylinderCharts C, ∀ b ∈ cylinderCharts C,
      PLOn (a.dom ∩ b.dom) a.coord b.coord
  | .topological => Matches .topological Set.univ (cylinderCharts C) (cylinderCharts C)
  | .smooth =>
      Matches .smooth Set.univ (cylinderCharts C) (cylinderCharts C) ∧
      -- Away from the ends at most one model inequality can be active.
      -- Either factor may supply the local half-space coordinate.
      ∀ c ∈ C.charts, ∀ z ∈ c.source, 0 < z.2.val → z.2.val < 1 →
        (c z).1.val ∈ halfSpaceFace n → 0 < (c z).2.val ∧ (c z).2.val < 1

/-- End data are transported charts, so agreement with their products
includes the specified markings. Strips are relative neighborhoods in I. -/
def Concordance (r : Category) (A B : Set (Patch X (Euclidean n))) :=
  {C : CylinderAtlas X n // RegularCylinder r C ∧
    ∃ ε : ℝ, 0 < ε ∧
      Matches r {z | z.2.val < ε} (cylinderCharts C) (productCharts A) ∧
      Matches r {z | 1 - ε < z.2.val} (cylinderCharts C) (productCharts B)}

def Relative {r : Category} {A B : Set (Patch X (Euclidean n))}
    (C : Concordance r A B) (fixed : Set X) (prescribed : Set (Patch X (Euclidean n))) : Prop :=
  (∀ x ∈ fixed, ∃ a ∈ prescribed, x ∈ a.dom) ∧
    Matches r (Prod.fst ⁻¹' fixed) (cylinderCharts C.val) (productCharts prescribed)

abbrev PLConcordance {P Q : PLManifold} {M : TopManifold}
    (f : Marking P M) (g : Marking Q M) (e : Q.dim = P.dim) :=
  Concordance .pl (markedPL f) (e ▸ markedPL g)

/-- For smoothings the cylinder itself must be compatible with
the product PL structure on the source. -/
def SmoothingConcordance {P : PLManifold} (s t : MarkedSmoothing P)
    (e : t.target.dim = s.target.dim) :=
  {C : Concordance .smooth (markedSmooth s) (e ▸ markedSmooth t) //
    ∃ (B : Type) (K : Complex B) (h : Triangulation K (P × I)),
      PLTriangulation (productCharts (patches P.data.atlas)) K h ∧
      SmoothTriangulation (cylinderCharts C.val) K h}

/-- Use the prescribed restriction of the initial marked structure.
The product test also compares this restriction to the terminal one. -/
abbrev RelativePLConcordance {P Q : PLManifold} {M : TopManifold}
    (f : Marking P M) (g : Marking Q M) (e : Q.dim = P.dim) (fixed : Set M) :=
  {C : PLConcordance f g e // Relative C fixed (markedPL f)}

abbrev RelativeSmoothingConcordance {P : PLManifold} (s t : MarkedSmoothing P)
    (e : t.target.dim = s.target.dim) (fixed : Set P) :=
  {C : SmoothingConcordance s t e // Relative C.val fixed (markedSmooth s)}

end IndexGeometry.TOP08.Structures

namespace Specs.IndexGeometry.TOP08.Structures
open _root_.IndexGeometry.TOP08.Structures

abbrev ComplexType := Type → Type
def ComplexValue := @_root_.IndexGeometry.TOP08.Structures.Complex
abbrev linkType := {V : Type} → (K : Complex V) → (v : V) → {v} ∈ K.faces → Complex V
abbrev closedStarType := {V : Type} → (K : Complex V) → (v : V) → {v} ∈ K.faces → Set (Finset V)
abbrev faceSetType := {V : Type} → Finset V → Set (V → ℝ)
abbrev realizationType := {V : Type} → Complex V → Set (V → ℝ)
abbrev TriangulationType := {V : Type} → Complex V → (X : Type) → [TopologicalSpace X] → Type
abbrev PLOnType := {X E F : Type} → [AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → [AddCommGroup F] → [Module ℝ F] → Set X → (X → E) → (X → F) → Prop
abbrev PLHomeomorphismType := {V W : Type} → Complex V → Complex W → Type
abbrev sphereBoundaryType := (n : ℕ) → Complex (Fin (n+1))
abbrev SphericalLinksType := {V : Type} → Complex V → ℕ → Prop
abbrev TopologicalAtlasType := {X : Type} → {n : ℕ} → {k : ModelKind} → [TopologicalSpace X] → Set (ModelChart n k X) → Prop
abbrev SmoothAtlasType := {X : Type} → {n : ℕ} → {k : ModelKind} → [TopologicalSpace X] → Set (ModelChart n k X) → Prop
abbrev PLAtlasType := {X : Type} → {n : ℕ} → {k : ModelKind} → [TopologicalSpace X] → Set (ModelChart n k X) → Prop
abbrev TopManifoldType := Type 1
def TopManifoldValue := @TopManifold
abbrev PLManifoldType := Type 1
def PLManifoldValue := @PLManifold
abbrev MarkingType := PLManifold → TopManifold → Type
abbrev CombinatorialType := {V : Type} → (M : TopManifold) → (K : Complex V) → Triangulation K M → Prop
abbrev PLTriangulationType := {V X : Type} → [TopologicalSpace X] → {E : Type} → [AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set (Patch X E) → (K : Complex V) → Triangulation K X → Prop
abbrev SmoothTriangulationType := {V X : Type} → [TopologicalSpace X] → {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → Set (Patch X E) → (K : Complex V) → Triangulation K X → Prop
abbrev CompatibleType := (P : PLManifold) → (N : _root_.IndexGeometry.TOP08.Geometry.Space) → (P ≃ₜ N) → Prop
abbrev MarkedSmoothingType := PLManifold → Type 1
def MarkedSmoothingValue := @MarkedSmoothing
abbrev ConcordanceType := {X : Type} → {n : ℕ} → [TopologicalSpace X] → Category → Set (Patch X (Euclidean n)) → Set (Patch X (Euclidean n)) → Type
abbrev RelativeType := {X : Type} → {n : ℕ} → [TopologicalSpace X] → {r : Category} → {A B : Set (Patch X (Euclidean n))} → Concordance r A B → Set X → Set (Patch X (Euclidean n)) → Prop
abbrev PLConcordanceType := {P Q : PLManifold} → {M : TopManifold} → Marking P M → Marking Q M → Q.dim = P.dim → Type
abbrev SmoothingConcordanceType := {P : PLManifold} → (s t : MarkedSmoothing P) → t.target.dim = s.target.dim → Type
abbrev RelativePLConcordanceType := {P Q : PLManifold} → {M : TopManifold} → Marking P M → Marking Q M → Q.dim = P.dim → Set M → Type
abbrev RelativeSmoothingConcordanceType := {P : PLManifold} → (s t : MarkedSmoothing P) → t.target.dim = s.target.dim → Set P → Type

end Specs.IndexGeometry.TOP08.Structures
