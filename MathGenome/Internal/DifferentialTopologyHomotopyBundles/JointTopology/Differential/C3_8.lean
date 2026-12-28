import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSmoothHandle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSharpShell
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCore
import Mathlib.Topology.Homotopy.Basic

noncomputable section
namespace JointTopology.CriticalChange
open SmoothManifolds ModelData MorseData HandleData HandleBlock SmoothHandle Filter Topology Set
universe u
variable {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M}

private lemma glueTopology {X : Type*} [TopologicalSpace X] {A : Set M} {j : X → M}
    (hA : IsClosed A) (hj : IsClosedEmbedding j) :
    IsEmbedding (piece A j) ∧ IsQuotientMap (Sum.elim (old A j) (piece A j)) := by
  have e : IsEmbedding (Subtype.val : ↥(A ∪ range j) → M) := .subtypeVal
  have l : IsClosedEmbedding (old A j) := .of_comp e hA.isClosedEmbedding_subtypeVal
  have r : IsClosedEmbedding (piece A j) := .of_comp e hj
  refine ⟨r.isEmbedding, ?_⟩
  apply (isClosedMap_sumElim.mpr ⟨l.isClosedMap,r.isClosedMap⟩).isQuotientMap
    (continuous_sum_dom.mpr ⟨l.continuous,r.continuous⟩)
  intro z
  rcases z.property with h | ⟨x,hx⟩
  · exact ⟨.inl ⟨z.val,h⟩, rfl⟩
  · exact ⟨.inr x, Subtype.ext hx⟩

private lemma concatenate {A : Set M} (F G : unitInterval × M → M)
    (hf : Continuous F) (hg : Continuous G)
    (start : ∀ x, F (0,x) = x) (join : ∀ x, G (0,x) = F (1,x))
    (finish : ∀ x, G (1,x) ∈ A)
    (fixed : ∀ t x, x ∈ A → F (t,x) = x ∧ G (t,x) = x) :
    ∃ H, CoreData.Strong A H := by
  let r : C(M,M) := ⟨fun x => F (1,x), hf.comp (continuous_const.prodMk continuous_id)⟩
  let s : C(M,M) := ⟨fun x => G (1,x), hg.comp (continuous_const.prodMk continuous_id)⟩
  let U : (ContinuousMap.id M).Homotopy r := ⟨⟨F,hf⟩,start,fun _ => rfl⟩
  let V : r.Homotopy s := ⟨⟨G,hg⟩,join,fun _ => rfl⟩
  refine ⟨U.trans V, (U.trans V).continuous, (U.trans V).map_zero_left, ?_, ?_⟩
  · intro x
    rw [show (U.trans V) (1,x) = s x from (U.trans V).map_one_left x]
    exact finish x
  · intro t x hx
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact (fixed _ x hx).1
    · exact (fixed _ x hx).2

private lemma combine {B Y A : Set M} (hy : Y ⊆ B) (ha : A ⊆ Y)
    (F : M × unitInterval → M) (hf : ContinuousOn F (B ×ˢ univ))
    (stay : ∀ x ∈ B, ∀ t, F (x,t) ∈ B)
    (start : ∀ x ∈ B, F (x,0) = x) (hit : ∀ x ∈ B, F (x,1) ∈ Y)
    (fix : ∀ x ∈ Y, ∀ t, F (x,t) = x)
    (G : unitInterval × Y → Y) (hg : CoreData.Strong (Subtype.val ⁻¹' A) G) :
    ∃ H : unitInterval × B → B, CoreData.Strong (Subtype.val ⁻¹' A) H := by
  let R : B → Y := fun x => ⟨F (x.val,1),hit x x.property⟩
  have cr : Continuous R := (hf.comp_continuous
    (continuous_subtype_val.prodMk continuous_const)
    (fun x => ⟨x.property,mem_univ _⟩)).subtype_mk _
  let U : unitInterval × B → B := fun z => ⟨F (z.2.val,z.1),stay _ z.2.property _⟩
  let W : unitInterval × B → B := fun z =>
    ⟨(G (z.1,R z.2)).val,hy (G (z.1,R z.2)).property⟩
  apply concatenate U W
  · exact (hf.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
      (fun z => ⟨z.2.property,mem_univ _⟩)).subtype_mk _
  · exact (continuous_subtype_val.comp (hg.1.comp
      (continuous_fst.prodMk (cr.comp continuous_snd)))).subtype_mk _
  · exact fun x => Subtype.ext (start _ x.property)
  · exact fun x => Subtype.ext (congrArg (Subtype.val : Y → M) (hg.2.1 (R x)))
  · exact fun x => hg.2.2.1 (R x)
  · intro t x hx
    have e : (R x).val = x.val := fix _ (ha hx) 1
    have h : (R x).val ∈ A := e.symm ▸ (show x.val ∈ A from hx)
    exact ⟨Subtype.ext (fix _ (ha hx) t), Subtype.ext
      ((congrArg Subtype.val (hg.2.2.2 t (R x) h)).trans e)⟩

private lemma axisRange : range (axis (k := k) q) = core k q := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro h
    exact ⟨z.1, Prod.ext rfl (Subtype.ext (Eq.symm h))⟩

private lemma axisClosed : IsClosedEmbedding (axis (k := k) q) := by
  refine ⟨isEmbedding_prodMkLeft _, ?_⟩
  rw [axisRange]
  exact isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const

private lemma cellOfInput {L : LocalModel S f p k q} {ε d : ℝ} (I : Input L ε d) :
    Cell (sublevel f (f p - ε)) (sublevel f (f p + ε)) (attach L ε ∘ axis q) := by
  let := S.topologicalManifold.hausdorff
  let A := sublevel f (f p - ε)
  let j := attach L ε
  have hA : IsClosed A := isClosed_le (scalarCont I.smooth) continuous_const
  have hj : IsClosedEmbedding j := ⟨I.block.embedding,I.block.compact.isClosed⟩
  have meet : ∀ z, j z ∈ A ↔ z ∈ range wall := by
    intro z
    rw [← I.block.wallEq z]
    exact ⟨fun h => le_antisymm h (I.block.bounds z).1, fun h => h.le⟩
  have sub : A ∪ range (j ∘ axis q) ⊆ unionSet L ε :=
    union_subset_union_right _ (range_comp_subset_range _ _)
  obtain ⟨⟨F,hF⟩,flow⟩ := SharpShell.deform L ε I.smooth I.pos I.block I.sharp
  obtain ⟨τ,R⟩ := flow F hF
  have hc := hj.comp (axisClosed (k := k) (q := q))
  refine ⟨hc.isEmbedding, ?_, (glueTopology hA hc).2, sub.trans R.subset, ?_⟩
  · intro x
    rw [Function.comp_apply, meet]
    constructor
    · rintro ⟨w,hw⟩
      exact (congrArg (fun z : Handle k q => ‖z.1.val‖) hw).symm.trans w.1.property
    · intro hx
      exact ⟨(⟨x.val,hx⟩,(axis q x).2),rfl⟩
  obtain ⟨e,Q⟩ := glueTopology hA hj
  obtain ⟨_,_,extend⟩ := DCore.coreDeformation.{u,u} k q
  have inter : ∀ z, piece A j z ∈ range (old A j) ↔ z ∈ range wall := by
    intro z
    rw [← meet]
    constructor
    · rintro ⟨x,hx⟩
      have eq : x.val = j z := congrArg Subtype.val hx
      exact eq ▸ x.property
    · exact fun h => ⟨⟨j z,h⟩,rfl⟩
  obtain ⟨G,hG,_⟩ := extend _ _ e Q inter
  have eq : range (old A j) ∪ piece A j '' core k q =
      Subtype.val ⁻¹' (A ∪ range (j ∘ axis q)) := by
    rw [← axisRange, ← range_comp]
    ext z
    constructor
    · rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
      · exact Or.inl x.property
      · exact Or.inr ⟨x,rfl⟩
    · rintro (h | ⟨x,hx⟩)
      · exact Or.inl ⟨⟨z.val,h⟩,rfl⟩
      · exact Or.inr ⟨x,Subtype.ext hx⟩
  rw [eq] at hG
  obtain ⟨U,cU,hU,fix⟩ := R.homotopy
  exact combine R.subset sub U cU (fun x h t => ((hU x h).1 t).2)
    (fun x h => (hU x h).2.1) (fun x h => (hU x h).2.2) fix G hG

theorem handle : result.{u} := by
  intro n k a M _ S f p d hf hp hi hd hc hg
  obtain ⟨q,hq,L,hL⟩ := HandleBlock.construct S f p d hf hp hi hd hc hg
  refine ⟨q,hq,L,?_⟩
  filter_upwards [self_mem_nhdsWithin,hL] with ε he h
  obtain ⟨hs,B,R,T,X,_,hz⟩ := h
  have I : Input L ε d := ⟨hq,hf,he,hs,hc,hg,B,R,T,X⟩
  obtain ⟨C,D,H,_,F,diff,_,_,fixed⟩ := SmoothHandle.construct L ε d I
  exact ⟨he,hs,B,R,hz,cellOfInput I,C,D,H,F,diff,fixed⟩

end JointTopology.CriticalChange
