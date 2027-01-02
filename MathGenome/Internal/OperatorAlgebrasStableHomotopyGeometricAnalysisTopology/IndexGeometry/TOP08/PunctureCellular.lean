import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.PunctureCellular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_4
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures

noncomputable section
namespace IndexGeometry.TOP08.Puncture
open Geometry Structures Set P202.Cellular
open Topology P202.Topology

variable {V : Type}

def simplices (K : Structures.Complex V) : AbstractSimplicialComplex V where
  simplices := {s | s ∈ K.faces ∧ s.Nonempty}
  nonempty _ hs := hs.2
  face hs sub ne := ⟨K.down hs.1 sub, ne⟩

lemma compactWeak (L : AbstractSimplicialComplex V) (hf : L.simplices.Finite) :
    CompactSpace L.Realization := by
  have : Finite L.Simplex := hf
  have h : (univ : Set L.Realization) = ⋃ s : L.Simplex, range (L.simplexChart s) := by
    refine univ_subset_iff.mp ?_ |>.symm
    intro p _
    exact mem_iUnion.mpr ⟨⟨_, p.2⟩, (simplicialChart_range L _ p).mpr (Finset.Subset.refl _)⟩
  exact ⟨h ▸ isCompact_iUnion fun s => isCompact_range (simplicialChartContinuous L s)⟩

variable (K : Structures.Complex V)

def coordinates (p : (simplices K).Realization) : ↥(realization K) :=
  ⟨p.1.weights, mem_iUnion₂.mpr ⟨_, p.2.1, p.1.nonneg,
    fun _ => Finsupp.notMem_support_iff.mp, p.1.total⟩⟩

lemma continuous_coordinates : Continuous (coordinates K) := by
  apply Continuous.subtype_mk
  let L := simplices K
  change Continuous[⨆ s : L.Simplex,
    TopologicalSpace.coinduced (L.simplexChart s) inferInstance, _]
      (fun p : L.Realization => (p.1.weights : V → ℝ))
  rw [continuous_iSup_dom]
  intro s
  rw [continuous_coinduced_dom]
  apply continuous_pi
  intro v
  exact (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) v).comp
    (Convexity.StdSimplex.continuous_map ℝ (Subtype.val : s.1 → V))

lemma face_support {s : Finset V} {x : V → ℝ} (hx : x ∈ faceSet s) :
    ∃ p : Convexity.StdSimplex ℝ V, (p.weights : V → ℝ) = x ∧ p.weights.support ⊆ s := by
  classical
  let w := Finsupp.onFinset s x (fun i hi => by_contra fun hn => hi (hx.2.1 i hn))
  have sub : w.support ⊆ s := by
    intro i hi
    by_contra h
    exact Finsupp.mem_support_iff.mp hi (hx.2.1 i h)
  have tot : ∑ i ∈ w.support, w i = 1 := by
    rw [Finset.sum_subset sub (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
    exact hx.2.2
  exact ⟨⟨w, hx.1, tot⟩, rfl, sub⟩

def comparison (hf : K.faces.Finite) : (simplices K).Realization ≃ₜ ↥(realization K) := by
  letI := compactWeak (simplices K) (hf.subset fun _ hs => hs.1)
  have bij : Function.Bijective (coordinates K) := by
    constructor
    · intro p q hpq
      exact Subtype.ext (Convexity.StdSimplex.ext (Finsupp.ext
        (congrFun (congrArg Subtype.val hpq))))
    · intro x
      obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp x.2
      obtain ⟨p, he, sub⟩ := face_support hx
      exact ⟨⟨p, K.down hs sub, p.support_weights_nonempty⟩, Subtype.ext he⟩
  exact (continuous_coordinates K).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bij)

lemma pair_of_cells {X Y : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set Y) (hc : IsClosed A)
    (hs : ∀ n (c : Cell X n) (x y : X), x ∈ openCell X n c → y ∈ openCell X n c →
      e x ∈ A → e y ∈ A) : LiftedTestSpec.cwPairType A := by
  let cells := fun n => {c : Cell X n | openCell X n c ⊆ e ⁻¹' A}
  have eq : (⋃ n, ⋃ c : cells n, openCell X n c.val) = e ⁻¹' A := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,c,h⟩ := mem_iUnion₂.mp hx
      exact c.property h
    · intro hx
      have h : x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c := by
        rw [CWStructure.cover]
        trivial
      obtain ⟨n,c,h⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨n, ⟨c, fun y hy => hs n c x y h hy hx⟩, h⟩
  let D : Subcomplex X := ⟨cells, by
    intro n c h
    rw [eq]
    exact closure_minimal h (hc.preimage e.continuous)⟩
  have he : D.carrier = e ⁻¹' A := eq
  let g : ↥D.carrier ≃ₜ ↥A := e.subtype (fun x => Set.ext_iff.mp he x)
  exact ⟨X, inferInstance, inferInstance, D, e.toHomotopyEquiv, g.toHomotopyEquiv, fun _ => rfl⟩

lemma boundary_part {B W : Space} (b : BoundaryMarking B W) (cb : CompactSpace B)
    {T : Set W} (ht : IsPreconnected T) (sub : T ⊆ W.model.boundary W)
    {x : W} (hx : x ∈ T) (ha : x ∈ range b.incl) : T ⊆ range b.incl := by
  obtain ⟨U,ho,eq⟩ := b.face
  have hc := (isCompact_range b.embedding.2.continuous).isClosed
  intro y hy
  by_contra h
  have cov : T ⊆ U ∪ (range b.incl)ᶜ := by
    intro z _
    by_cases hz : z ∈ range b.incl
    · exact Or.inl ((eq ▸ hz : z ∈ U ∩ W.model.boundary W).1)
    exact Or.inr hz
  obtain ⟨z,hz,hU,hn⟩ := ht _ _ ho hc.isOpen_compl cov
    ⟨x,hx,(eq ▸ ha : x ∈ U ∩ W.model.boundary W).1⟩ ⟨y,hy,h⟩
  exact hn (eq.symm ▸ (show z ∈ U ∩ W.model.boundary W from ⟨hU,sub hz⟩))

lemma in_subcomplex (S : Structures.Complex V) (p : (simplices K).Realization) :
    (coordinates K p).val ∈ realization S ↔ p.1.weights.support ∈ S.faces := by
  constructor
  · intro hp
    obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp hp
    apply S.down hs
    intro i hi
    by_contra hn
    exact Finsupp.mem_support_iff.mp hi (h.2.1 i hn)
  · intro hp
    exact mem_iUnion₂.mpr ⟨_, hp, p.1.nonneg,
      fun _ => Finsupp.notMem_support_iff.mp, p.1.total⟩

lemma marked_pair {B W : Space} (b : BoundaryMarking B W) (cb : CompactSpace B)
    (cw : CompactSpace W) : LiftedTestSpec.cwPairType (range b.incl) := by
  obtain ⟨V,L,h,reg,S,_,bd,_⟩ := Triangulations.compact W cw
  let X := (simplices L).Realization
  let e : X ≃ₜ W := (comparison L reg.1).trans h
  obtain ⟨C,idx,desc⟩ := simplicialRealizationCW (simplices L)
  letI : CWStructure X := C
  apply pair_of_cells e _ (isCompact_range b.embedding.2.continuous).isClosed
  intro n c x y hx hy ha
  have mem (p : X) (hp : p ∈ openCell X n c) :
      p.1.weights.support = (idx n c).1.val := by
    rw [(desc n c).1] at hp
    exact (simplicialChart_interior _ _ p).mp hp
  have iff (p : X) : e p ∈ W.model.boundary W ↔ p.1.weights.support ∈ S.faces :=
    (bd (coordinates L p)).symm.trans (in_subcomplex L S p)
  have hbx : e x ∈ W.model.boundary W := by
    obtain ⟨U,_,eq⟩ := b.face
    rw [eq] at ha
    exact ha.2
  have sub : e '' openCell X n c ⊆ W.model.boundary W := by
    rintro _ ⟨p,hp,rfl⟩
    rw [iff, mem p hp, ← mem x hx]
    exact (iff x).mp hbx
  have pc : IsPreconnected (openCell X n c) := by
    have : PreconnectedSpace (OpenDisk n) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
    exact isPreconnected_range (CWStructure.interior_embedding n c).continuous
  exact boundary_part b cb (pc.image e e.continuous.continuousOn) sub
    (mem_image_of_mem e hx) ha (mem_image_of_mem e hy)

theorem cellular : cellularStatement := by
  intro B C
  exact ⟨marked_pair C.incoming B.closed.1 C.compact,
    marked_pair C.outgoing C.closed₁.1 C.compact⟩

end IndexGeometry.TOP08.Puncture
