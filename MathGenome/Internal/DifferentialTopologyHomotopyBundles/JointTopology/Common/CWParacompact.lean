import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CWParacompact
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import Mathlib.Topology.Compactness.LocallyFinite

open P202.Cellular P202.Topology P202.Topology.HomotopyExtension Set Topology
universe u v
namespace JointTopology.CWParacompact
noncomputable section

/-- At a point we record the open members containing it and a finite
upper bound which may only decrease in a neighborhood. -/
@[ext] private structure Mark (ι : Type u) where
  low : Set ι
  high : Set ι
  le : low ⊆ high
  fin : high.Finite

variable {ι : Type u} {B D : Type v} [TopologicalSpace B] [TopologicalSpace D]

private instance : TopologicalSpace (Mark ι) :=
  TopologicalSpace.generateFrom
    {s | (∃ i, s = {a | i ∈ a.low}) ∨ (∃ t : Set ι, s = {a | Disjoint a.high t})}

private lemma lowOpen (f : C(B, Mark ι)) (i : ι) : IsOpen {x | i ∈ (f x).low} :=
  continuous_generateFrom_iff.mp f.continuous _ (Or.inl ⟨i,rfl⟩)

private lemma avoidOpen (f : C(B, Mark ι)) (t : Set ι) :
    IsOpen {x | Disjoint (f x).high t} :=
  continuous_generateFrom_iff.mp f.continuous _ (Or.inr ⟨t,rfl⟩)

private lemma highClosed (f : C(B, Mark ι)) (i : ι) : IsClosed {x | i ∈ (f x).high} := by
  apply isOpen_compl_iff.mp
  simpa only [disjoint_singleton_right, compl_ofPred] using avoidOpen f {i}

private lemma highLocal (f : C(B, Mark ι)) :
    LocallyFinite (fun i => {x | i ∈ (f x).high}) := by
  intro x
  refine ⟨_, (avoidOpen f (f x).highᶜ).mem_nhds disjoint_compl_right,
    (f x).fin.subset ?_⟩
  rintro i ⟨y,hi,hy⟩
  exact not_not.mp (disjoint_left.mp hy hi)

private lemma constructMark (L H : ι → Set D) (s : Set ι) (hs : s.Finite)
    (ho : ∀ i, IsOpen (L i)) (hc : ∀ i, IsClosed (H i))
    (hl : ∀ i, L i ⊆ H i) (hf : ∀ i, (H i).Nonempty → i ∈ s) :
    ∃ f : C(D, Mark ι), ∀ x i, (i ∈ (f x).low ↔ x ∈ L i) ∧
      (i ∈ (f x).high ↔ x ∈ H i) := by
  let f : D → Mark ι := fun x => ⟨{i | x ∈ L i}, {i | x ∈ H i},
    fun i h => hl i h, hs.subset fun i h => hf i ⟨x,h⟩⟩
  refine ⟨⟨f,continuous_generateFrom_iff.mpr ?_⟩, fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  rintro _ (⟨i,rfl⟩|⟨t,rfl⟩)
  · exact ho i
  · change IsOpen {x | Disjoint (f x).high t}
    have eq : {x | Disjoint (f x).high t} = (⋃ i ∈ s ∩ t, H i)ᶜ := by
      ext x
      simp only [mem_ofPred_eq, disjoint_left, mem_compl_iff, mem_iUnion, mem_inter_iff]
      exact ⟨fun h ⟨i,⟨_,hi⟩,hx⟩ => h hx hi,
        fun h i hx hi => h ⟨i,⟨hf i ⟨x,hx⟩,hi⟩,hx⟩⟩
    rw [eq]
    exact ((hs.inter_of_left t).isClosed_biUnion fun i _ => hc i).isOpen_compl

private lemma thicken [CompletelyNormalSpace D] {e : B → D} (he : IsClosedEmbedding e)
    {l h : Set B} (lo : IsOpen l) (hc : IsClosed h) (lh : l ⊆ h) :
    ∃ V : Set D, IsOpen V ∧ (∀ x, e x ∈ V ↔ x ∈ l) ∧
      (∀ x, e x ∈ closure V → x ∈ h) ∧ (V.Nonempty → h.Nonempty) := by
  by_cases hn : h.Nonempty
  · have sep (s : Set B) : Disjoint (e '' s) (e '' sᶜ) := by
      exact disjoint_left.mpr fun _ ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩ =>
        hy (he.injective (hx'.trans hy'.symm) ▸ hx)
    have hd : Disjoint (closure (e '' l)) (e '' hᶜ) :=
      (sep h).mono_left (closure_minimal (image_mono lh)
        (he.isClosed_iff_image_isClosed.mp hc))
    have hd' : Disjoint (e '' l) (closure (e '' hᶜ)) :=
      (sep l).mono_right (closure_minimal (image_mono (compl_subset_compl.mpr lh))
        (he.isClosed_iff_image_isClosed.mp lo.isClosed_compl))
    obtain ⟨U,V,uo,vo,hu,hv,d⟩ := separatedNhds_iff_disjoint.mpr (completely_normal hd hd')
    refine ⟨U ∩ (e '' lᶜ)ᶜ, uo.inter
      (he.isClosed_iff_image_isClosed.mp lo.isClosed_compl).isOpen_compl, ?_, ?_, fun _ => hn⟩
    · exact fun x => ⟨fun a => not_not.mp fun b => a.2 ⟨x,b,rfl⟩,
        fun b => ⟨hu ⟨x,b,rfl⟩,disjoint_left.mp (sep l) ⟨x,b,rfl⟩⟩⟩
    · exact fun x a => not_not.mp fun b => disjoint_left.mp (d.closure_left vo)
        (closure_mono inter_subset_left a) (hv ⟨x,b,rfl⟩)
  · refine ⟨∅,isOpen_empty,fun x => ⟨False.elim,fun b => (hn ⟨x,lh b⟩).elim⟩,
      by simp, by simp⟩

/-- Extend the marks on the boundary. Away from the boundary a single
open set carrying the labels of a finite subcover suffices. -/
private lemma extendMarks [CompactSpace B] [CompactSpace D] [CompletelyNormalSpace D]
    {e : B → D} (he : IsClosedEmbedding e)
    (U : ι → Set D) (uo : ∀ i, IsOpen (U i)) (uc : ∀ x, ∃ i, x ∈ U i)
    (f : C(B, Mark ι)) (good : ∀ x, ∃ i ∈ (f x).low, e x ∈ U i) :
    ∃ g : C(D, Mark ι), (∀ x, g (e x) = f x) ∧ ∀ x, ∃ i ∈ (g x).low, x ∈ U i := by
  classical
  choose V vo vl vh vn using fun i =>
    thicken he (lowOpen f i) (highClosed f i) (fun x hx => (f x).le hx)
  let W := ⋃ i, V i ∩ U i
  have wo : IsOpen W := isOpen_iUnion fun i => (vo i).inter (uo i)
  have ew : range e ⊆ W := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi,h⟩ := good x
    exact mem_iUnion.mpr ⟨i,(vl i x).mpr hi,h⟩
  obtain ⟨O,oo,co,oc⟩ := normal_exists_closure_subset wo.isClosed_compl
    he.isClosed_range.isOpen_compl (compl_subset_compl.mpr ew)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U uo
    (fun x _ => mem_iUnion.mpr (uc x))
  let A (i : ι) := if i ∈ t then O else ∅
  let L (i : ι) := V i ∪ A i
  let H (i : ι) := closure (L i) ∪ e '' {x | i ∈ (f x).high}
  have ao (i) : IsOpen (A i) := by unfold A; split <;> first | exact oo | exact isOpen_empty
  have ac (i) : A i ⊆ O := by unfold A; split <;> simp
  have ltrace (x : B) (i : ι) : e x ∈ L i ↔ i ∈ (f x).low := by
    refine ⟨fun h => (vl i x).mp (h.resolve_right ?_),fun h => Or.inl ((vl i x).mpr h)⟩
    exact fun a => oc (subset_closure (ac i a)) (mem_range_self x)
  have htrace (x : B) (i : ι) : e x ∈ H i ↔ i ∈ (f x).high := by
    refine ⟨?_,fun h => Or.inr ⟨x,h,rfl⟩⟩
    rintro (a|⟨y,hy,eq⟩)
    · rw [show L i = V i ∪ A i from rfl, closure_union] at a
      exact vh i x (a.resolve_right fun b => oc (closure_mono (ac i) b) (mem_range_self x))
    · exact he.injective eq ▸ hy
  have bound (i) (hi : (H i).Nonempty) :
      {x | i ∈ (f x).high}.Nonempty ∨ i ∈ t := by
    by_contra! h
    have ve := not_nonempty_iff_eq_empty.mp (mt (vn i) (not_nonempty_iff_eq_empty.mpr h.1))
    obtain ⟨x,hx⟩ := hi
    unfold H L A at hx
    rw [ve, ite_eq_right h.2, h.1] at hx
    simp at hx
  obtain ⟨g,hg⟩ := constructMark L H _
    ((highLocal f).finite_nonempty_of_compact.union t.finite_toSet)
    (fun i => (vo i).union (ao i))
    (fun i => isClosed_closure.union (he.isClosed_iff_image_isClosed.mp (highClosed f i)))
    (fun _ => subset_closure.trans subset_union_left) bound
  refine ⟨g,fun x => Mark.ext (Set.ext fun i => (hg _ i).1.trans (ltrace x i))
    (Set.ext fun i => (hg _ i).2.trans (htrace x i)), ?_⟩
  intro x
  by_cases h : x ∈ W
  · obtain ⟨i,hi,hu⟩ := mem_iUnion.mp h
    exact ⟨i,(hg x i).1.mpr (Or.inl hi),hu⟩
  · obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨i,(hg x i).1.mpr (Or.inr (by simpa [A,hi] using co h)),hu⟩

variable {X : Type u} [TopologicalSpace X] [CWStructure X]
private def Stage (U : ι → Set X) (n : ℕ) :=
  {f : C(skeletonLT X n, Mark ι) // ∀ x, ∃ i ∈ (f x).low, x.val ∈ U i}

private lemma advance (U : ι → Set X) (uo : ∀ i, IsOpen (U i))
    (uc : ∀ x, ∃ i, x ∈ U i) (n : ℕ) (s : Stage U n) :
    ∃ r : Stage U (n+1), ∀ x, r.val (oldSkeletonInclusion X n x) = s.val x := by
  have he : IsClosedEmbedding (boundaryInclusion n) := by
    have h : Continuous (boundaryInclusion n) := continuous_subtype_val.subtype_mk _
    exact h.isClosedEmbedding fun _ _ eq => Subtype.ext (congrArg (fun z : Disk n => z.val) eq)
  choose g agree cover using fun c : Cell X n =>
    extendMarks he (fun i => characteristic X n c ⁻¹' U i)
      (fun i => (uo i).preimage (characteristic X n c).continuous)
      (fun x => uc (characteristic X n c x))
      (s.val.comp (attachingMap n c)) (fun x => s.property (attachingMap n c x))
  obtain ⟨k,hk,_⟩ := attachmentPushout n s.val g agree
  refine ⟨⟨k,?_⟩,hk.1⟩
  intro x
  obtain ⟨p,rfl⟩ := (CWStructure.attachment_quotient n).surjective x
  rcases p with a | ⟨c,z⟩
  · change ∃ i ∈ (k (oldSkeletonInclusion X n a)).low, a.val ∈ U i
    rw [hk.1]
    exact s.property a
  · change ∃ i ∈ (k (diskToSkeleton X CWStructure.boundary_lands n c z)).low,
      characteristic X n c z ∈ U i
    rw [hk.2]
    exact cover c z

private lemma globalMarks (U : ι → Set X) (uo : ∀ i, IsOpen (U i))
    (uc : ∀ x, ∃ i, x ∈ U i) :
    ∃ f : C(X, Mark ι), ∀ x, ∃ i ∈ (f x).low, x ∈ U i := by
  have : IsEmpty (skeletonLT X 0) := by rw [skeletonLT_zero]; infer_instance
  let init : Stage U 0 := ⟨⟨isEmptyElim,continuous_of_const fun x => isEmptyElim x⟩,
    fun x => isEmptyElim x⟩
  let seq : ∀ n, Stage U n :=
    Nat.rec init (fun n s => (advance U uo uc n s).choose)
  have step (n) (x : skeletonLT X n) :
      (seq (n+1)).val (oldSkeletonInclusion X n x) = (seq n).val x :=
    (advance U uo uc n (seq n)).choose_spec x
  have compat (m n : ℕ) (h : m ≤ n) (x : skeletonLT X m) :
      (seq n).val ⟨x.val,HomotopyExtension.skeletonLT_mono h x.property⟩ = (seq m).val x := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact (step n ⟨_,HomotopyExtension.skeletonLT_mono h x.property⟩).trans ih
  choose level mem using fun x : X => mem_some_skeleton x
  let f (x : X) := (seq (level x)).val ⟨x,mem x⟩
  have eq (n) (x : skeletonLT X n) : f x.val = (seq n).val x := by
    rcases le_total (level x.val) n with h|h
    · exact (compat _ _ h ⟨_,mem x.val⟩).symm
    · exact compat _ _ h x
  refine ⟨⟨f,continuous_iff_isClosed.mpr ?_⟩, fun x => (seq (level x)).property ⟨x,mem x⟩⟩
  intro S hs
  apply (CWStructure.weak_topology _).mpr
  intro n c
  have hd : Continuous (diskToSkeleton X CWStructure.boundary_lands n c) :=
    (characteristic X n c).continuous.subtype_mk _
  have h : Continuous (f ∘ characteristic X n c) :=
    ((seq (n+1)).val.continuous.comp hd).congr fun z =>
      (eq _ (diskToSkeleton X CWStructure.boundary_lands n c z)).symm
  exact hs.preimage h

theorem base : CWParacompactSpec.base.{u} := by
  intro X _ _
  constructor
  intro ι U uo uc
  obtain ⟨f,hf⟩ := globalMarks U uo fun x => mem_iUnion.mp (uc.symm ▸ mem_univ x)
  refine ⟨ι,fun i => {x | i ∈ (f x).low} ∩ U i,
    fun i => (lowOpen f i).inter (uo i), eq_univ_of_forall ?_,
    (highLocal f).subset (fun i x h => (f x).le h.1),fun i => ⟨i,inter_subset_right⟩⟩
  intro x
  obtain ⟨i,h,u⟩ := hf x
  exact mem_iUnion.mpr ⟨i,h,u⟩

theorem cylinder : CWParacompactSpec.cylinder.{u} := by
  intro X _ _
  have : ParacompactSpace X := base X
  infer_instance

end
end JointTopology.CWParacompact
