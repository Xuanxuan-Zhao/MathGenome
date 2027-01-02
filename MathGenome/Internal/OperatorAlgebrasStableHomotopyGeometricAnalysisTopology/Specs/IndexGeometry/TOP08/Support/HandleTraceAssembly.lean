import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMeshGluing

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Filter Structures Classical JointTopology HandleData
open SmoothManifolds.CornerData SmoothManifolds.ModelData
open scoped unitInterval
variable {X : Type} [TopologicalSpace X]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d k q m : ℕ} {B : Atlas X (d+1)} {S : Set X} {T : Trace B S k q m} {r : ℝ}

abbrev traceAtlas {n : ℕ} (A : Atlas X n) (Y : Set X) : Atlas ↥Y n :=
  (fun a : Patch X (Euclidean n) =>
    (⟨Subtype.val ⁻¹' a.dom, a.coord ∘ Subtype.val⟩ : Patch ↥Y (Euclidean n))) '' A

/-- Allow all open restrictions so each working box has a buffer. -/
def windows (A : Set (Patch X F)) : Set (Patch X F) :=
  {a | IsOpen a.dom ∧ ∃ b ∈ A, a.dom ⊆ b.dom ∧ a.coord = b.coord}

/-- Metric control near each point for a collection of closed faces. -/
def PathsNear (P : Set E) (x : E) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧
    ∀ y ∈ P ∩ V, ∀ z ∈ P ∩ V, ∃ w,
      segment ℝ y w ⊆ P ∩ U ∧ segment ℝ z w ⊆ P ∩ U ∧
        dist y w + dist z w ≤ C * dist y z

/-- The initial image admits local coordinates with short paths. This
can be tested in a single suitable chart at each point. -/
def LocalPaths (A : Set (Patch X F)) (D : Set X) : Prop :=
  ∀ x ∈ D, ∃ a ∈ A, x ∈ a.dom ∧ PathsNear (a.coord '' (D ∩ a.dom)) (a.coord x)

def scaleTime (hr : r ∈ Ioo 0 1) (t : I) : I :=
  ⟨r*t.val,mul_nonneg hr.1.le t.property.1,
    (mul_le_of_le_one_right hr.1.le t.property.2).trans hr.2.le⟩

theorem scaleEmbedding (hr : r ∈ Ioo 0 1) : IsEmbedding (scaleTime hr) := by
  have co : Continuous (scaleTime hr) := by unfold scaleTime; fun_prop
  exact (co.isClosedEmbedding fun x y h => Subtype.ext (mul_left_cancel₀ hr.1.ne'
    (show r*x.val = r*y.val from congrArg Subtype.val h))).isEmbedding

def shortened (R : ProductRegion X) (hr : r ∈ Ioo 0 1) : ProductRegion X where
  base := R.base
  map z := R.map (z.1,scaleTime hr z.2)
  emb := R.emb.comp (IsEmbedding.id.prodMap (scaleEmbedding hr))
  zero x := by
    rw [show scaleTime hr 0 = 0 from Subtype.ext (mul_zero _)]
    exact R.zero x

structure MarkedBase (B : Atlas X (d+1)) (S : Set X) (R : ProductRegion X) where
  mesh : Simplices ↥R.base
  regular : SmoothTriangulation (traceAtlas B R.base) mesh.K mesh.h
  side : mesh.carries {x | x.val ∈ S}

/-- Agreement only on the closed exterior suffices. The forbidden portion of
the cylinder is the complement of a relatively open interval at the end. -/
structure EndAgreement (R V : ProductRegion X) where
  u : ↥R.base → ↥V.base
  emb : IsEmbedding u
  time : I → I
  affine : ℝ →ᵃ[ℝ] ℝ
  coord : ∀ t, 2*(time t).val - 1 = affine t.val
  agree : ∀ x t, V.map (u x,t) = R.map (x,time t)
  near : ∀ z, R.map z ∈ V.base → range time ∈ 𝓝 z.2


/-- The two bands use the same outward coordinate at each attachment. -/
structure TraceCollars (C : AttachmentCharts T) where
  F : T.Enlargement
  E : T.Enlargement
  zone : ∀ i z, T.cyl z ∈ closure (C.rimChart i).zone → z.1 ∈ interior (F.footprint i)
  nested : ∀ i, F.footprint i ⊆ interior (E.footprint i)
  tube : ∀ i, E.footprint i ⊆ C.tube i
  sub : E.outside ⊆ interior F.outside
  bands : ∀ i, ∃ f : Rim k q × Ico (0:ℝ) 1 → T.N.X,
    IsEmbedding f ∧
    (∀ z, matchesAt (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
      (charts T.N.smooth) f z) ∧
    (∀ z, z.2.val = 0 → f z = T.foot i (rim z.1)) ∧
    (∀ z, f z ∈ range (T.foot i) ↔ z.2.val = 0) ∧
    C.tube i = range (T.foot i) ∪ range f ∧
    ∃ (r s : ℝ) (hr : 0 < r) (hrs : r < s) (hs : s < 1),
      (∀ z, F.band i z = f (z.1, ⟨r*z.2.val, mul_nonneg hr.le z.2.property.1,
        (mul_le_of_le_one_right hr.le z.2.property.2).trans_lt (hrs.trans hs)⟩)) ∧
      (∀ z, E.band i z = f (z.1, ⟨s*z.2.val, mul_nonneg (hr.trans hrs).le z.2.property.1,
        (mul_le_of_le_one_right (hr.trans hrs).le z.2.property.2).trans_lt hs⟩))
  L : ProductRegion X
  U : ProductRegion X
  lo : IsEnd B S T.low T.region L
  hi : IsEnd B S T.high T.region U
  O : Set T.N.X
  op : IsOpen O
  buffer : F.outside ⊆ O
  off : ∀ i, Disjoint O (range (T.foot i))
  a : ℝ
  b : ℝ
  ha : a ∈ Ioo 0 (1/2)
  hb : b ∈ Ioo 0 (1/2)
  exterior : ∀ x ∈ O, ∀ t : I,
    (∃ y : ↥L.base, y.val = T.cyl (x,0) ∧
      ∀ u : I, u.val = a*t.val → L.map (y,t) = T.cyl (x,u)) ∧
    (∃ y : ↥U.base, y.val = T.cyl (x,1) ∧
      ∀ u : I, u.val = 1-b*t.val → U.map (y,t) = T.cyl (x,u))
  p : EndAgreement (exteriorProduct F) L
  h : EndAgreement (exteriorProduct F) U
  below : ∀ t, (p.time t).val = a*t.val
  above : ∀ t, (h.time t).val = 1-b*t.val
  lowerOverlap : range (exteriorProduct F).map ∩ range L.map =
    range (fun z : ↥(exteriorProduct F).base × I => L.map (p.u z.1,z.2))
  upperOverlap : range (exteriorProduct F).map ∩ range U.map =
    range (fun z : ↥(exteriorProduct F).base × I => U.map (h.u z.1,z.2))

variable {C : AttachmentCharts T}

structure TraceBases (J : TraceCollars C) where
  ext : MarkedBase B S (exteriorProduct J.F)
  a : MarkedBase B S J.L
  b : MarkedBase B S J.U
  wall : ext.mesh.carries {x | x.val ∈ (exteriorProduct J.E).base}
  left : ∀ s ∈ ext.mesh.K.faces, ∃ l : (ext.mesh.V → ℝ) →ᵃ[ℝ] (a.mesh.V → ℝ),
    ∀ z, (ext.mesh.h.symm z).val ∈ faceSet s →
      l (ext.mesh.h.symm z).val = (a.mesh.h.symm (J.p.u z)).val
  right : ∀ s ∈ ext.mesh.K.faces, ∃ l : (ext.mesh.V → ℝ) →ᵃ[ℝ] (b.mesh.V → ℝ),
    ∀ z, (ext.mesh.h.symm z).val ∈ faceSet s →
      l (ext.mesh.h.symm z).val = (b.mesh.h.symm (J.h.u z)).val

def TracePaths (W : CornerManifold (d+1) X) (J : TraceCollars C) : Prop :=
  ∀ {r s : ℝ} (hr : r ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1),
    Disjoint (range (shortened J.L hr).map) (range (shortened J.U hs).map) →
    LocalPaths (windows (traceAtlas (cornerAtlas W) T.region))
      (Subtype.val ⁻¹' (J.F.exterior ∪ range (shortened J.L hr).map ∪
        range (shortened J.U hs).map))

def traceMeshesFromProductsSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {d : ℕ} {B : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ},
    Describes (tests B) B → ∀ D : Schedule B L U S c, SmoothSchedule D →
    (∀ (W : CornerManifold (d+1) X),
      (∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x) →
      (∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
        modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0)) →
      ∀ i : Fin (d+2), c i.val ≠ 0 → ∀ C : AttachmentCharts (D.trace i),
        JointCut B S (D.trace i).low (range (Before D.initial D.after i).map) (D.trace i).region →
        JointCut B S (D.trace i).high (D.trace i).region (range (D.after i).map) →
        ∃ J : TraceCollars C, Nonempty (TraceBases J) ∧ TracePaths W J) →
      ∀ i : Fin (d+2), ∃ P : Piece X, TraceMesh B S (D.trace i) P

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
