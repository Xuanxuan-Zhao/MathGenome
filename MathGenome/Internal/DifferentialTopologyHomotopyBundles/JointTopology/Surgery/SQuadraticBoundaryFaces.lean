import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticBoundaryFaces
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue

noncomputable section
namespace JointTopology.QuadraticFaces
open SmoothManifolds ModelData HandleData Topology Set Filter BoundaryOrientationData
universe u
variable {d : ℕ} {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]

private theorem facePlots (S : Manifold (d+1) .halfSpace Y)
    (B : Manifold d .euclidean (boundary S)) (h : IsNaturalBoundary S B)
    {k : ℕ} (s : Set (ModelData.Euclidean k)) (f : s → boundary S) (x : s) :
    charts B s f x ↔ charts S s (Subtype.val ∘ f) x := by
  refine ⟨DGlue.smoothPlots h.1, fun H => ?_⟩
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (f x).val
  obtain ⟨b,hb,hs,_,he⟩ := h.2 c hc ⟨⟨f x,hx⟩⟩
  have hx' : f x ∈ b.source := by rw [hs]; exact hx
  have hf : ContinuousAt f x := IsInducing.subtypeVal.continuousAt_iff.mpr H.1
  apply (DGlue.testChart B hb s f x hx').mpr
  obtain ⟨U,ho,hu,g,hg,eg⟩ := H.2 c hc hx
  refine ⟨hf,U,ho,hu,(fun y (i : Fin d) => g y i.castSucc),?_,?_⟩
  · exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mp hg i.castSucc
  filter_upwards [eg,hf.eventually (b.open_source.eventually_mem hx')] with y hy hy'
  funext i
  exact (congrFun hy i.castSucc).trans (he _ hy' i).symm

private theorem pull (B : Manifold d .euclidean Y) {j : Z → Y} (hj : IsOpenEmbedding j) :
    ∃ T : Manifold d .euclidean Z, IsBoundaryless T ∧
      ∀ z, matchesAt (charts T) (charts B) j z := by
  have := B.topologicalManifold.hausdorff
  have := B.topologicalManifold.secondCountable
  have := hj.isEmbedding.t2Space
  have := hj.isEmbedding.secondCountableTopology
  let P : Plots Z := fun s f x => charts B s (j ∘ f) x
  let A : Set (ModelData.ModelChart d .euclidean Z) := {c | DGlue.Tests P c}
  have cov : AtlasData.IsAtlas A := by
    intro z
    let : Nonempty Z := ⟨z⟩
    obtain ⟨c,hc,hz⟩ := B.smoothStructure.property.1.1 (j z)
    let e := hj.toOpenPartialHomeomorph j
    refine ⟨e.trans c,?_,mem_univ _,hz⟩
    intro k s f x hx
    exact (DGlue.testChart B hc s (j ∘ f) x hx.2).trans
      (and_congr_left fun _ => hj.isEmbedding.isInducing.continuousAt_iff.symm)
  obtain ⟨T,_,ht,h⟩ := DGlue.assemble P ∅ cov (fun _ hc => hc)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ h => False.elim h)
  exact ⟨T,ht,fun _ _ s f x _ => h s f x⟩

theorem realize : realizeType.{u} := by
  intro d L Y Z _ _ _ _ S i j hi hj dis cov hm
  have := S.topologicalManifold.hausdorff
  have : CompactSpace L.X := L.closed.1
  let a : L.X → boundary S := fun x => ⟨i x, by rw [← cov]; exact Or.inl ⟨x,rfl⟩⟩
  let b : Z → boundary S := fun x => ⟨j x, by rw [← cov]; exact Or.inr ⟨x,rfl⟩⟩
  have ha : IsEmbedding a := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp hi
  have hb : IsEmbedding b := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp hj
  have sep : Disjoint (range a) (range b) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨z,hz⟩
    exact disjoint_left.mp dis (mem_range_self x) ⟨z,congrArg Subtype.val hz⟩
  have cover : range a ∪ range b = univ := by
    apply eq_univ_of_forall
    intro p
    rcases (show p.val ∈ range i ∪ range j by rw [cov]; exact p.property) with
      ⟨x,hx⟩ | ⟨z,hz⟩
    · exact Or.inl ⟨x,Subtype.ext hx⟩
    · exact Or.inr ⟨z,Subtype.ext hz⟩
  have compl : IsCompl (range a) (range b) := ⟨sep,codisjoint_iff.mpr cover⟩
  have ca := (isCompact_range ha.continuous).isClosed
  have cb := (isCompact_range hb.continuous).isClosed
  have oa : IsOpen (range a) := compl.symm.compl_eq ▸ cb.isOpen_compl
  have ob : IsOpen (range b) := compl.compl_eq ▸ ca.isOpen_compl
  obtain ⟨B,hB,_,_⟩ := DCoordinates.boundary.{u,u} S
  have hn : IsNaturalBoundary S B := ⟨hB.1,hB.2⟩
  obtain ⟨T,ht,htb⟩ := pull B (j := b) ⟨hb,ob⟩
  have hla : ∀ x, matchesAt (charts L.smooth) (charts B) a x := by
    intro x k s f p hp
    exact (hm x k s f p hp).trans (facePlots S B hn s (a ∘ f) p).symm
  have ea := DGlue.embeddingOfMatches ha (DGlue.smoothOfMatches ha.continuous hla) hla
  have eb := DGlue.embeddingOfMatches hb (DGlue.smoothOfMatches hb.continuous htb) htb
  refine ⟨T,⟨inferInstance,ht⟩,?_,⟨a,B,hn,ea,?_⟩,⟨b,B,hn,eb,?_⟩,rfl,rfl,sep,cover⟩
  · intro z k s f p hp
    exact (htb z k s f p hp).trans (facePlots S B hn s (b ∘ f) p)
  · exact ⟨ca,oa⟩
  · exact ⟨cb,ob⟩
end JointTopology.QuadraticFaces
