import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPanelMotion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLevelIsotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SPanelTrace
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SIsolateLower

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPanelTrace
noncomputable section
namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {f : W.X → Y.X} {ms : List (Mark L Y k q)}

theorem outgoingCases (b : Batch F k q G f ms) (x : M.X) :
    G.map x ∈ range (f ∘ F.map) ∨ ∃ m ∈ ms, G.map x ∈ m.2 '' freeFace k q := by
  induction b with
  | start G f hf hG => exact Or.inl (hG ▸ mem_range_self x : G.map x ∈ range (f ∘ F.map))
  | @add X N H g ls prev Y M G a c step transport apart loc ih =>
    obtain ⟨z,hz⟩ := step.endMap.quotientMap.surjective x
    cases z with
    | inl y =>
      change step.endMap.keep y = x at hz
      rw [← hz, step.oldEnd]
      rcases ih y.val with ⟨p,hp⟩ | ⟨m,hm,p,hp,he⟩
      · exact .inl ⟨p,congrArg step.glue.old hp⟩
      · exact .inr ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hm),p,hp,
          congrArg step.glue.old he⟩
    | inr p =>
      change step.endMap.insert p = x at hz
      rw [← hz, step.newEnd]
      exact .inr ⟨_,List.mem_cons_self,free p,p.1.property,rfl⟩

theorem batchMark (b : Batch F k q G f ms) (m : Mark L Y k q) (hm : m ∈ ms) :
    IsEmbedding m.2 ∧ ∀ z, m.2 (wall z) = f (F.map (m.1.a z)) := by
  induction b with
  | start => simp at hm
  | @add X N H g ls prev Y M G a c step transport apart loc ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · refine ⟨step.glue.blockEmb,fun z => ?_⟩
      exact ((step.glue.meet _ _).mpr ⟨z,congrFun transport z,rfl⟩).symm
    · obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hm
      obtain ⟨e,h⟩ := ih m hmem
      exact ⟨step.glue.oldEmb.comp e,fun z => congrArg step.glue.old (h z)⟩

theorem batchInj (b : Batch F k q G f ms) : Function.Injective f := by
  induction b with
  | start G f hf hG =>
    obtain ⟨_,g,_,h,_⟩ := hf
    exact h.injective
  | add _ _ _ step _ _ _ ih => exact step.glue.oldEmb.injective.comp ih

theorem faceInj (F : Face W L) : Function.Injective F.map :=
  Subtype.val_injective.comp F.embedding.2.1

/-- A wall point still visible at the cut must lie on the rim. -/
theorem visible (b : Batch F k q G f ms) (m : Mark L Y k q) (hm : m ∈ ms)
    (x : M.X) (z : Wall k q) (hx : G.map x = f (F.map (m.1.a z))) :
    ‖z.2.val‖ = 1 := by
  induction b with
  | start => simp at hm
  | @add X N H g ls prev Y M G a c step transport apart loc ih =>
    obtain ⟨v,hv⟩ := step.endMap.quotientMap.surjective x
    cases v with
    | inl y =>
      change step.endMap.keep y = x at hv
      rw [← hv,step.oldEnd] at hx
      have he := step.glue.oldEmb.injective hx
      rcases List.mem_cons.mp hm with rfl | hm
      · have hy : y.val = c.a z := faceInj H (he.trans (congrFun transport z).symm)
        exact le_antisymm z.2.property (le_of_not_gt fun h =>
          y.property ⟨z,h,hy.symm⟩)
      · obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hm
        exact ih m hmem y.val he
    | inr p =>
      change step.endMap.insert p = x at hv
      rw [← hv,step.newEnd] at hx
      obtain ⟨t,ht,he⟩ := (step.glue.meet _ _).mp hx.symm
      have eq := faceInj F (batchInj prev ((congrFun transport t).symm.trans ht))
      rcases List.mem_cons.mp hm with rfl | hm
      · have e : t = z := a.emb.injective eq
        rw [← e]
        exact (congrArg (fun w : Handle k q => ‖w.2.val‖) he).trans p.1.property
      · obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hm
        exact False.elim (Set.disjoint_left.mp (apart m hmem) (mem_range_self t) ⟨z,eq.symm⟩)

private theorem diskCompact (k : ℕ) : CompactSpace (Disk k) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.closedBall] using! isCompact_closedBall (0 : V k) 1

theorem closedFace (H : HandleLayer F G k q) (i : Index H) :
    IsClosed (faceSet H i) := by
  let := diskCompact k
  let := diskCompact q
  let := H.cut.smooth.topologicalManifold.hausdorff
  have hc : IsClosed (freeFace k q) :=
    isClosed_eq (continuous_snd.subtype_val.norm) continuous_const
  have he := (batchMark H.handles _ (List.get_mem H.marks i)).1
  apply (hc.isCompact.image he.continuous).isClosed.preimage
  obtain ⟨e,he⟩ := H.outgoing.embedding.2.2.2
  have eq : H.outgoing.incl = Subtype.val ∘ e := funext fun x => (he x).symm
  unfold Face.map
  rw [eq]
  exact continuous_subtype_val.comp (continuous_subtype_val.comp e.continuous)

theorem openPatch (H : HandleLayer F G k q) (i : Index H) : IsOpen (patch H i) := by
  have e : patch H i = ⋂ j : Index H, ⋂ (_ : j ≠ i), (faceSet H j)ᶜ := by
    ext x
    simp [patch]
  rw [e]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    (closedFace H j).isOpen_compl

theorem patchMisses (H : HandleLayer F G k q) (i : Index H) (x : M.X)
    (hx : x ∈ patch H i) (j : Index H) (hj : j ≠ i) :
    H.outgoing.map x ∉ range (H.beforeStrip ∘ F.map ∘ (H.marks.get j).1.a) := by
  rintro ⟨z,hz⟩
  have hm := List.get_mem H.marks j
  exact hx j hj ⟨wall z, visible H.handles _ hm x z hz.symm,
    ((batchMark H.handles _ hm).2 z).trans hz⟩

theorem commonRegion (H : HandleLayer F G k q) (i : Index H) {r : ℕ}
    (b : Framing M (k+1) r)
    (apart : ∀ j, j ≠ i → Disjoint (range b.a) (faceSet H j ∪ collarSet H j)) :
    Common H i b := by
  refine ⟨openPatch H i, fun x hx j hj h => Set.disjoint_left.mp (apart j hj) hx (.inl h),
    fun j hj => (apart j hj).mono_right subset_union_right, ?_⟩
  intro x hx
  refine ⟨?_,patchMisses H i x hx⟩
  rcases outgoingCases H.handles x with ⟨y,hy⟩ | ⟨m,hm,he⟩
  · refine .inr ⟨y,hy.symm,?_⟩
    rintro j hj ⟨z,rfl⟩
    exact patchMisses H i x hx j hj ⟨z,hy⟩
  · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
    by_cases h : j = i
    · subst j
      exact .inl he
    · exact False.elim (hx j h he)

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {f : W.X → Y.X} {ms : List (Mark L Y k q)}

theorem batchContinuous (b : Batch F k q G f ms) : Continuous f := by
  induction b with
  | start G f hf hG => exact continuous_iff_continuousAt.mpr fun x => (hf.1 x).1
  | add _ _ _ step _ _ _ ih => exact step.glue.oldEmb.continuous.comp ih

theorem batchMeet (b : Batch F k q G f ms) (m : Mark L Y k q) (hm : m ∈ ms)
    (x : W.X) (p : Handle k q) :
    f x = m.2 p ↔ ∃ z, F.map (m.1.a z) = x ∧ wall z = p := by
  constructor
  · induction b with
    | start => simp at hm
    | @add X N H g ls prev Y M G a c step transport apart loc ih =>
      intro he
      rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨z,hz,hp⟩ := (step.glue.meet _ _).mp he
        exact ⟨z,batchInj prev ((congrFun transport z).symm.trans hz),hp⟩
      · obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hm
        exact ih m hmem (step.glue.oldEmb.injective he)
  · rintro ⟨z,rfl,rfl⟩
    exact ((batchMark b m hm).2 z).symm

theorem faceEmbedding (G : Face Y M) : IsEmbedding G.map := by
  obtain ⟨e,he⟩ := G.embedding.2.2.2
  have eq : G.incl = Subtype.val ∘ e := funext fun x => (he x).symm
  unfold Face.map
  rw [eq]
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp e.isEmbedding)

theorem oldSurvives (b : Batch F k q G f ms) (y : L.X)
    (h : ∀ m ∈ ms, y ∈ SurgeryData.complement m.1) :
    f (F.map y) ∈ range G.map := by
  induction b with
  | start G f hf hG =>
    rw [hG]
    exact mem_range_self y
  | @add X N H g ls prev Y M G a c step transport apart loc ih =>
    obtain ⟨x,hx⟩ := ih (fun m hm =>
      h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)))
    have hc : x ∈ SurgeryData.complement c := by
      rintro ⟨z,hz,rfl⟩
      exact h _ List.mem_cons_self ⟨z,hz,faceInj F (batchInj prev
        ((congrFun transport z).symm.trans hx))⟩
    exact ⟨step.endMap.keep ⟨x,hc⟩,(step.oldEnd _).trans (congrArg step.glue.old hx)⟩

theorem blockMissesFoot (b : Batch F k q G f ms) (m : Mark L Y k q) (hm : m ∈ ms)
    (a : Framing L k q) (ha : Disjoint (range a.a) (range m.1.a)) (z : Wall k q)
    (p : Handle k q) : f (F.map (a.a z)) ≠ m.2 p := by
  intro he
  obtain ⟨t,ht,_⟩ := (batchMeet b m hm _ _).mp he
  exact Set.disjoint_left.mp ha (mem_range_self z) ⟨t,faceInj F ht⟩

theorem freeSurvives (b : Batch F k q G f ms) (m : Mark L Y k q) (hm : m ∈ ms)
    (p : Handle k q) (hp : p ∈ freeFace k q) : m.2 p ∈ range G.map := by
  induction b with
  | start => simp at hm
  | @add X N H g ls prev Y M G a c step transport apart loc ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · let w : Wall q k := (⟨p.2.val,hp⟩,p.1)
      exact ⟨_,step.newEnd w⟩
    · obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hm
      obtain ⟨x,hx⟩ := ih m hmem
      have hc : x ∈ SurgeryData.complement c := by
        rintro ⟨z,hz,rfl⟩
        exact blockMissesFoot prev m hmem a (apart m hmem) z p
          ((congrFun transport z).symm.trans hx)
      exact ⟨step.endMap.keep ⟨x,hc⟩,(step.oldEnd _).trans (congrArg step.glue.old hx)⟩

theorem blocksApart (b : Batch F k q G f ms) :
    ms.Pairwise (fun m n => Disjoint (range m.2) (range n.2)) := by
  induction b with
  | start => exact .nil
  | @add X N H g ls prev Y M G a c step transport apart loc ih =>
    apply List.pairwise_cons.mpr
    constructor
    · intro m hm
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
      apply Set.disjoint_left.mpr
      rintro _ ⟨p,rfl⟩ ⟨t,ht⟩
      obtain ⟨z,hz,_⟩ := (step.glue.meet _ _).mp ht
      exact blockMissesFoot prev n hn a (apart n hn) z t
        ((congrFun transport z).symm.trans hz)
    · apply List.pairwise_map.mpr
      apply ih.imp
      intro m n h
      apply Set.disjoint_left.mpr
      rintro _ ⟨p,rfl⟩ ⟨t,ht⟩
      exact Set.disjoint_left.mp h (mem_range_self p) ⟨t,step.glue.oldEmb.injective ht⟩

theorem blocksDisjoint (H : HandleLayer F G k q) (i j : Index H) (h : i ≠ j) :
    Disjoint (range (H.marks.get i).2) (range (H.marks.get j).2) := by
  have hp := List.pairwise_iff_get.mp (blocksApart H.handles)
  rcases lt_or_gt_of_ne h with h | h
  · exact hp i j h
  · exact (hp j i h).symm


end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M D : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {f : W.X → Y.X} {ms : List (Mark L Y k q)}

theorem closedFoot (a : Framing L k q) : IsClosed (range a.a) := by
  let := L.smooth.topologicalManifold.hausdorff
  let := diskCompact q
  let : CompactSpace (HandleData.Sphere k) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V k) 1
  exact (isCompact_range a.emb.continuous).isClosed

theorem offFoot {a : Framing L k q} (R : Replacement a M)
    (x : SurgeryData.complement a) : R.keep x ∉ range R.insert ↔ x.val ∉ range a.a := by
  rw [not_iff_not]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨z,hz,_⟩ := (R.meet x p).mp hp.symm
    exact ⟨_,hz.symm⟩
  · rintro ⟨p,hp⟩
    have e : ‖p.2.val‖ = 1 :=
      le_antisymm p.2.property (le_of_not_gt fun h => x.property ⟨p,h,hp⟩)
    let z : Rim k q := (p.1,⟨p.2.val,e⟩)
    exact ⟨_,((R.meet x _).mpr ⟨z,hp.symm,rfl⟩).symm⟩

abbrev patchPlots (D : Closed.{u} d) (U : Set D.X) : Plots U :=
  fun s f x => charts D.smooth s (Subtype.val ∘ f) x

/-- Pull an entire open family through a surgery away from its free face.
The old points miss the whole closed foot. Plot compatibility holds on
the full family, including points on earlier retained seams. -/
theorem pullAcross {a : Framing L k q} (S : Step F G a)
    {X : Type u} [TopologicalSpace X] {P : Plots X} {e : X → M.X}
    (he : openProduct P (charts M.smooth) e)
    (miss : ∀ x, e x ∉ range S.endMap.insert) :
    ∃ g : X → L.X, openProduct P (charts L.smooth) g ∧
      (∀ x, G.map (e x) = S.glue.old (F.map (g x))) ∧
      ∀ x, g x ∉ range a.a := by
  have existsOld : ∀ x, ∃ y, S.endMap.keep y = e x := by
    intro x
    obtain ⟨p,hp⟩ := S.endMap.quotientMap.surjective (e x)
    cases p with
    | inl y => exact ⟨y,hp⟩
    | inr z => exact False.elim (miss x ⟨z,hp⟩)
  choose l hl using existsOld
  have eq : S.endMap.keep ∘ l = e := funext hl
  have emb : IsEmbedding l := S.endMap.kept.of_comp_iff.mp (eq.symm ▸ he.1.isEmbedding)
  have avoids (x) : (l x).val ∉ range a.a :=
    (offFoot S.endMap _).mp (by rw [hl]; exact miss x)
  refine ⟨Subtype.val ∘ l, ⟨⟨IsEmbedding.subtypeVal.comp emb,?_⟩,?_⟩,?_,avoids⟩
  · have op : IsOpen (range l) := by
      rw [show range l = S.endMap.keep ⁻¹' range e by
        rw [← eq,range_comp,preimage_image_eq _ S.endMap.kept.injective]]
      exact he.1.isOpen_range.preimage S.endMap.kept.continuous
    obtain ⟨V,hV,h⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp op
    have h' : range (Subtype.val ∘ l) = V ∩ (range a.a)ᶜ := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨show l x ∈ Subtype.val ⁻¹' V by rw [h]; exact mem_range_self _,avoids x⟩
      · rintro ⟨hy,ha⟩
        let z : SurgeryData.complement a := ⟨y,by
          rintro ⟨p,_,hp⟩
          exact ha ⟨p,hp⟩⟩
        have hz : z ∈ range l := h ▸ (show z ∈ Subtype.val ⁻¹' V from hy)
        obtain ⟨x,hx⟩ := hz
        exact ⟨x,congrArg Subtype.val hx⟩
    rw [h']
    exact hV.inter (closedFoot a).isOpen_compl
  · intro z n s p x hx
    have hh := S.endMap.keepSmooth _ n s (l ∘ p) x rfl
    rw [← Function.comp_assoc S.endMap.keep,eq] at hh
    exact (he.2 z n s p x hx).trans hh.symm
  · intro x
    rw [← hl x]
    exact S.oldEnd _


/-- One actual step, including its prefix and its own smooth seam. -/
structure Stage (F : Face W L) (a : Framing L k q) where
  body : Body.{u} (d+1)
  level : Closed.{u} d
  before : Face body level
  base : W.X → body.X
  earlier : List (Mark L body k q)
  pre : Batch F k q before base earlier
  cut : Body.{u} (d+1)
  out : Closed.{u} d
  after : Face cut out
  foot : Framing level k q
  step : Step before after foot
  coord : before.map ∘ foot.a = base ∘ F.map ∘ a.a
  apart : ∀ n ∈ earlier, Disjoint (range a.a) (range n.1.a)
  localZone : ∀ n ∈ earlier, Disjoint (range (step.glue.old ∘ n.2)) step.glue.rounding.zone

/-- Remove the suffix after a chosen step, preserving the plots of
the whole open patch, even where it straddles the chosen seam. -/
theorem descendBatch (b : Batch F k q G f ms)
    (m : Mark L Y k q) (hm : m ∈ ms)
    {X : Type u} [TopologicalSpace X] {P : Plots X} (e : X → M.X)
    (he : openProduct P (charts M.smooth) e)
    (avoid : ∀ n ∈ ms, ∀ x t, t ∈ freeFace k q →
      G.map (e x) = n.2 t → n.2 t = m.2 t) :
    ∃ (A : Stage F m.1) (l : X → A.out.X),
      openProduct P (charts A.out.smooth) l ∧
      (∀ x t, G.map (e x) = m.2 t ↔ A.after.map (l x) = A.step.glue.block t) ∧
      (∀ x y, G.map (e x) = f (F.map y) ↔
        A.after.map (l x) = A.step.glue.old (A.base (F.map y))) ∧
      ∀ n ∈ A.earlier, ∀ x t, t ∈ freeFace k q →
        A.after.map (l x) ≠ A.step.glue.old (n.2 t) := by
  induction b with
  | start => simp at hm
  | @add B N H g ls prev Y M G a c step transport apart loc ih =>
    have sep (n) (hn : n ∈ ls) (t p) : step.glue.old (n.2 t) ≠ step.glue.block p := by
      intro ht
      obtain ⟨z,hz,_⟩ := (step.glue.meet _ _).mp ht
      exact blockMissesFoot prev n hn a (apart n hn) z t
        ((congrFun transport z).symm.trans hz)
    rcases List.mem_cons.mp hm with rfl | hm
    · refine ⟨⟨B,N,H,g,ls,prev,Y,M,G,c,step,transport,apart,loc⟩,e,he,
        fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,?_⟩
      intro n hn x t ht h
      exact sep n hn t t (avoid _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hn)) x t ht h)
    · obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hm
      have miss : ∀ x, e x ∉ range step.endMap.insert := by
        rintro x ⟨p,hp⟩
        have h := (congrArg G.map hp.symm).trans (step.newEnd p)
        exact sep m hmem (free p) (free p)
          (avoid _ List.mem_cons_self x (free p) p.1.property h).symm
      obtain ⟨l,hl,eq,_⟩ := pullAcross step he miss
      have hprev : ∀ n ∈ ls, ∀ x t, t ∈ freeFace k q →
          H.map (l x) = n.2 t → n.2 t = m.2 t := by
        intro n hn x t ht h
        exact step.glue.oldEmb.injective
          (avoid _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hn)) x t ht
            ((eq x).trans (congrArg step.glue.old h)))
      obtain ⟨A,r,hr,hb,ho,ha⟩ := ih m hmem l hl hprev
      refine ⟨A,r,hr,?_,?_,ha⟩
      · intro x t
        change G.map (e x) = step.glue.old (m.2 t) ↔ _
        rw [eq x,step.glue.oldEmb.injective.eq_iff]
        exact hb x t
      · intro x y
        rw [eq x,Function.comp_apply,step.glue.oldEmb.injective.eq_iff]
        exact ho x y


theorem ownFace (H : HandleLayer F G k q) (i : Index H) :
    faceSet H i ⊆ patch H i := by
  rintro x ⟨p,_,hp⟩ j hj ⟨z,_,hz⟩
  exact Set.disjoint_left.mp (blocksDisjoint H i j hj.symm) ⟨p,hp⟩ ⟨z,hz⟩

/-- The comparison uses the smooth level of the step that created
the chosen handle. The image includes all of its inserted face. -/
theorem markedPatch (H : HandleLayer F G k q) (i : Index H) :
    ∃ (A : Stage F (H.marks.get i).1) (l : patch H i → A.out.X),
      openProduct (patchPlots M (patch H i)) (charts A.out.smooth) l ∧
      (∀ x t, H.outgoing.map x.val = (H.marks.get i).2 t ↔
        A.after.map (l x) = A.step.glue.block t) ∧
      (∀ x y, H.outgoing.map x.val = H.beforeStrip (F.map y) ↔
        A.after.map (l x) = A.step.glue.old (A.base (F.map y))) ∧
      (∀ n ∈ A.earlier, ∀ x t, t ∈ freeFace k q →
        A.after.map (l x) ≠ A.step.glue.old (n.2 t)) ∧
      range A.step.endMap.insert ⊆ range l := by
  have he : openProduct (patchPlots M (patch H i)) (charts M.smooth) Subtype.val :=
    ⟨(openPatch H i).isOpenEmbedding_subtypeVal,fun _ _ _ _ _ _ => Iff.rfl⟩
  have av : ∀ n ∈ H.marks, ∀ (x : patch H i) t, t ∈ freeFace k q →
      H.outgoing.map x.val = n.2 t → n.2 t = (H.marks.get i).2 t := by
    intro n hn x t ht h
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hn
    by_cases hj : j = i
    · rw [hj]
    · exact False.elim (x.property j hj ⟨t,ht,h.symm⟩)
  obtain ⟨A,l,hl,hb,ho,ha⟩ :=
    descendBatch H.handles _ (List.get_mem _ i) Subtype.val he av
  refine ⟨A,l,hl,hb,ho,ha,?_⟩
  rintro _ ⟨p,rfl⟩
  obtain ⟨x,hx⟩ := freeSurvives H.handles _ (List.get_mem _ i) (free p) p.1.property
  have h : x ∈ patch H i := ownFace H i ⟨free p,p.1.property,hx.symm⟩
  exact ⟨⟨x,h⟩,faceInj A.after (((hb _ _).mp hx).trans (A.step.newEnd p).symm)⟩

/-- Push a full framing, including its boundary, through a smooth open patch. -/
def pushFraming (b : Framing M k q) {U : Set M.X} {l : U → D.X}
    (hl : openProduct (patchPlots M U) (charts D.smooth) l)
    (h : range b.a ⊆ U) : Framing D k q where
  dim := b.dim
  a := l ∘ fun t => ⟨b.a t,h (mem_range_self t)⟩
  emb := hl.1.isEmbedding.comp (IsEmbedding.subtypeVal.of_comp_iff.mp b.emb)
  smooth := by
    intro t n s p x hx
    let g : Wall k q → U := fun z => ⟨b.a z,h (mem_range_self _)⟩
    exact (b.smooth t n s p x hx).trans (hl.2 _ n s (g ∘ p) x rfl)

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W : Body.{u} (d+1)}

theorem identityDiffeo (W : Body.{u} d) : IsDiffeomorphism W.smooth W.smooth id := by
  have h : IsSmooth W.smooth W.smooth id :=
    SmoothManifolds.manifoldContDiff_id _ _ W.smooth.smoothStructure.property.1
  exact ⟨h,id,h,fun _ => rfl,fun _ => rfl⟩

def emptyLayer (F : Face W L) (hd : k + q = d+1) : HandleLayer F F k q where
  dim := hd
  cut := W
  outgoing := F
  beforeStrip := id
  marks := []
  handles := .start F id (identityDiffeo W) rfl
  afterStrip := id
  extension := .skip

def emptyPatch (L M : Closed.{u} d) : PatchMap L M where
  src := ∅
  op := isOpen_empty
  map := fun x => False.elim x.property
  smooth := ⟨IsOpenEmbedding.of_isEmpty _,fun z => False.elim z.property⟩

def identityPatch (L : Closed.{u} d) : PatchMap L L where
  src := univ
  op := isOpen_univ
  map := Subtype.val
  smooth := ⟨isOpen_univ.isOpenEmbedding_subtypeVal,fun _ _ _ _ _ _ => Iff.rfl⟩

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology
universe u
variable {d k q r : ℕ} {L M D L' M' D' : Closed.{u} d}
  {W Y Z W' Y' Z' : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {J : Face Z D}
  {F' : Face W' L'} {G' : Face Y' M'} {J' : Face Z' D'}

theorem feetDisjoint (H : HandleLayer F G k q) (i j : Index H) (h : i ≠ j) :
    Disjoint (range (H.marks.get i).1.a) (range (H.marks.get j).1.a) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨z,hz⟩
  apply Set.disjoint_left.mp (blocksDisjoint H i j h) (mem_range_self (wall p))
  have h₁ := (batchMark H.handles _ (List.get_mem _ i)).2 p
  have h₂ := (batchMark H.handles _ (List.get_mem _ j)).2 z
  rw [hz] at h₂
  exact ⟨_,h₂.trans h₁.symm⟩

/-- The old open part of the replacement is a smooth patch. -/
def oldOpen {a : Framing L k q} (R : Replacement a M) : PatchMap L M := by
  let U := (range a.a)ᶜ
  let g : U → SurgeryData.complement a := fun x => ⟨x.val,by
    rintro ⟨z,_,hz⟩
    exact x.property ⟨z,hz⟩⟩
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  refine ⟨U,(closedFoot a).isOpen_compl,R.keep ∘ g,⟨R.kept.comp hg,?_⟩,?_⟩
  · have hr : range (R.keep ∘ g) = (range R.insert)ᶜ := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact (offFoot R (g y)).mpr y.property
      · intro hx
        obtain ⟨v,hv⟩ := R.quotientMap.surjective x
        cases v with
        | inr p => exact False.elim (hx ⟨p,hv⟩)
        | inl p =>
          change R.keep p = x at hv
          subst x
          exact ⟨⟨p.val,(offFoot R p).mp hx⟩,rfl⟩
    rw [hr]
    let := M.smooth.topologicalManifold.hausdorff
    let := diskCompact k
    let : CompactSpace (HandleData.Sphere q) := by
      apply isCompact_iff_compactSpace.mp
      simpa [Metric.sphere] using! isCompact_sphere (0 : V q) 1
    exact (isCompact_range R.inserted.continuous).isClosed.isOpen_compl
  · intro z n s p x hx
    exact R.keepSmooth _ n s (g ∘ p) x rfl

def composePatch (e : PatchMap L M) (f : PatchMap M D) : PatchMap L D := by
  let U := Subtype.val '' (e.map ⁻¹' f.src)
  have op := e.op.isOpenEmbedding_subtypeVal.isOpenMap _
    (f.op.preimage e.smooth.1.continuous)
  have sub : U ⊆ e.src := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let a : U → e.src := fun x => ⟨x.val,sub x.property⟩
  have ha : IsOpenEmbedding a := IsOpenEmbedding.id.restrict
    (show MapsTo id U e.src from sub) op
  have h (x : U) : e.map (a x) ∈ f.src := by
    obtain ⟨z,hz,he⟩ := x.property
    rw [show a x = z from Subtype.ext he.symm]
    exact hz
  let b : U → f.src := fun x => ⟨e.map (a x),h x⟩
  have hb : IsOpenEmbedding b := (f.op.isOpenEmbedding_subtypeVal.of_comp_iff b).mp
    (e.smooth.1.comp ha)
  refine ⟨U,op,f.map ∘ b,f.smooth.1.comp hb,?_⟩
  intro z n s p x hx
  exact (e.smooth.2 _ n s (a ∘ p) x rfl).trans (f.smooth.2 _ n s (b ∘ p) x rfl)

theorem carriesCompose {X : Type*} {e : PatchMap L M} {f : PatchMap M D}
    {a : X → L.X} {b : X → M.X} {c : X → D.X}
    (he : Carries e a b) (hf : Carries f b c) :
    Carries (composePatch e f) a c := by
  intro t
  obtain ⟨ha,heq⟩ := he t
  obtain ⟨hb,hfq⟩ := hf t
  have h : e.map ⟨a t,ha⟩ ∈ f.src := heq.symm ▸ hb
  refine ⟨⟨⟨a t,ha⟩,h,rfl⟩,?_⟩
  exact (congrArg f.map (show (⟨e.map ⟨a t,ha⟩,h⟩ : f.src) = ⟨b t,hb⟩
    from Subtype.ext heq)).trans hfq


theorem oldCoords {a : Framing L k q} (S : Step F G a)
    (x : (oldOpen S.endMap).src) :
    G.map ((oldOpen S.endMap).map x) = S.glue.old (F.map x.val) := by
  exact S.oldEnd ⟨x.val,by
    rintro ⟨t,_,ht⟩
    exact x.property ⟨t,ht⟩⟩

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology SmoothManifolds
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {f : W.X → Y.X} {ms : List (Mark L Y k q)}

theorem smoothPlot {m n : ℕ} {A : Body.{u} m} {B : Body.{u} n}
    {g : A.X → B.X} (hg : IsSmooth A.smooth B.smooth g)
    {l : ℕ} {s : Set (ModelData.Euclidean l)} {p : s → A.X} {x : s}
    (hp : charts A.smooth s p x) : charts B.smooth s (g ∘ p) x := by
  refine ⟨(hg (p x)).1.comp hp.1,?_⟩
  intro b hb hx
  obtain ⟨a,ha,hx'⟩ := A.smooth.smoothStructure.property.1.1 (p x)
  have h := (hg (p x)).2 a ha b hb hx' hx
  have ext := LocalCoordinateExtension.precomp (h := p) h hp.1 rfl
  exact LocalCoordinateExtension.comp ext
    (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (a (p y)).val) x
      from hp.2 a ha hx')

theorem facePlots (F : Face W L) (z : L.X) :
    matchesAt (charts L.smooth) (charts W.smooth) F.map z := by
  have emb : IsSmoothEmbedding L.smooth W.smooth F.map :=
    TransversePreimage.smoothEmbedding_comp _ _ _ _ _ F.embedding
      (TransversePreimage.natural_boundary_embedding W.smooth F.natural F.induced)
  intro l s p x hx
  constructor
  · exact smoothPlot (A := L.toBody) (B := W) emb.1
  intro h
  have cp : ContinuousAt p x := (faceEmbedding F).isInducing.continuousAt_iff.mpr h.1
  refine ⟨cp,?_⟩
  intro a ha hx'
  obtain ⟨b,hb,hy⟩ := W.smooth.smoothStructure.property.1.1 (F.map (p x))
  have r := TransversePreimage.immersion_coordinate_retraction _ _ _ emb.1 (p x)
    (emb.2.2.1 (p x)) a b ha hb hx' hy
  exact LocalCoordinateExtension.comp (LocalCoordinateExtension.precomp r cp rfl)
    (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (b (F.map (p y))).val) x
      from h.2 b hb hy)

/-- The initial reparametrization of a batch induces a genuine smooth
equivalence on the two marked levels, with arbitrary boundary charts. -/
theorem startPatch (hf : IsDiffeomorphism W.smooth Y.smooth f)
    (hr : range G.map = range (f ∘ F.map)) :
    ∃ e : L.X → M.X, openProduct (charts L.smooth) (charts M.smooth) e ∧
      Function.Surjective e ∧ G.map ∘ e = f ∘ F.map := by
  obtain ⟨hs,g,hg,hl,hu⟩ := hf
  have eq : ∀ x, ∃ y, G.map y = f (F.map x) :=
    fun x => show f (F.map x) ∈ range G.map by rw [hr]; exact mem_range_self x
  choose e he using eq
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x => (hs x).1
  have ce : Continuous e := (faceEmbedding G).continuous_iff.mpr
    (by rw [show G.map ∘ e = f ∘ F.map from funext he]
        exact c.comp (faceEmbedding F).continuous)
  have ie : Function.Injective e := fun x y h => faceInj F
    (hl.injective ((he x).symm.trans ((congrArg G.map h).trans (he y))))
  have se : Function.Surjective e := by
    intro y
    obtain ⟨x,hx⟩ := (show G.map y ∈ range (f ∘ F.map) by rw [← hr]; exact mem_range_self y)
    exact ⟨x,faceInj G ((he x).trans hx)⟩
  let := L.closed.1
  let := M.smooth.topologicalManifold.hausdorff
  refine ⟨e,⟨⟨(ce.isClosedEmbedding ie).isEmbedding,by rw [se.range_eq]; exact isOpen_univ⟩,
    ?_⟩,se,funext he⟩
  intro z l s p x hx
  rw [facePlots F _ l s p x rfl,facePlots G _ l s (e ∘ p) x rfl,
    ← Function.comp_assoc G.map,show G.map ∘ e = f ∘ F.map from funext he]
  constructor
  · exact smoothPlot (A := W) (B := Y) hs
  · intro h
    have h' := smoothPlot (A := Y) (B := W) hg h
    rwa [← Function.comp_assoc g,← Function.comp_assoc g,hl.id,Function.id_comp] at h'


theorem pushBatch (b : Batch F k q G f ms)
    {X : Type u} [TopologicalSpace X] {P : Plots X} (e : X → L.X)
    (he : openProduct P (charts L.smooth) e)
    (miss : ∀ m ∈ ms, ∀ x, e x ∉ range m.1.a) :
    ∃ l : X → M.X, openProduct P (charts M.smooth) l ∧
      ∀ x, G.map (l x) = f (F.map (e x)) := by
  induction b with
  | start G f hf hr =>
    obtain ⟨g,hg,_,eq⟩ := startPatch hf hr
    refine ⟨g ∘ e,⟨hg.1.comp he.1,?_⟩,fun x => congrFun eq (e x)⟩
    intro z n s p x hx
    exact (he.2 z n s p x hx).trans (hg.2 _ n s (e ∘ p) x rfl)
  | @add B N H g ls prev Y M G a c step transport apart loc ih =>
    obtain ⟨l,hl,eq⟩ := ih (fun m hm x =>
      miss _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)) x)
    let u := oldOpen step.endMap
    have hu (x) : l x ∈ u.src := by
      rintro ⟨t,ht⟩
      apply miss _ List.mem_cons_self x
      exact ⟨t,faceInj F (batchInj prev ((congrFun transport t).symm.trans
        ((congrArg H.map ht).trans (eq x))))⟩
    let j := fun x => (⟨l x,hu x⟩ : u.src)
    have hj : IsOpenEmbedding j :=
      (u.op.isOpenEmbedding_subtypeVal.of_comp_iff j).mp hl.1
    refine ⟨u.map ∘ j,⟨u.smooth.1.comp hj,?_⟩,fun x =>
      (oldCoords step (j x)).trans (congrArg step.glue.old (eq x))⟩
    intro z n s p x hx
    exact (hl.2 z n s p x hx).trans (u.smooth.2 _ n s (j ∘ p) x rfl)

/-- A single smooth open patch covering the entire untouched part
of the original level. It parametrizes exactly the complement of
all closed free faces in the cut, even for a renamed initial stage. -/
theorem untouched (H : HandleLayer F G k q) :
    ∃ e : PatchMap L M,
      e.src = {x | ∀ i : Index H, x ∉ range (H.marks.get i).1.a} ∧
      range e.map = {y | ∀ i : Index H, y ∉ faceSet H i} ∧
      ∀ x, H.outgoing.map (e.map x) = H.beforeStrip (F.map x.val) := by
  let U := {x | ∀ i : Index H, x ∉ range (H.marks.get i).1.a}
  have op : IsOpen U := by
    rw [show U = ⋂ i : Index H, (range (H.marks.get i).1.a)ᶜ by ext; simp [U]]
    exact isOpen_iInter_of_finite fun i => (closedFoot _).isOpen_compl
  have h : openProduct (patchPlots L U) (charts L.smooth) Subtype.val :=
    ⟨op.isOpenEmbedding_subtypeVal,fun _ _ _ _ _ _ => Iff.rfl⟩
  have av : ∀ m ∈ H.marks, ∀ x : U, x.val ∉ range m.1.a := by
    intro m hm x
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    exact x.property i
  obtain ⟨l,hl,eq⟩ := pushBatch H.handles Subtype.val h av
  refine ⟨⟨U,op,l,hl⟩,rfl,?_,eq⟩
  change range l = _
  ext y
  constructor
  · rintro ⟨x,rfl⟩ i ⟨t,_,ht⟩
    obtain ⟨z,hz,_⟩ := (batchMeet H.handles _ (List.get_mem _ i) _ _).mp
      ((eq x).symm.trans ht.symm)
    exact x.property i ⟨z,faceInj F hz⟩
  intro hy
  rcases outgoingCases H.handles y with ⟨x,hx⟩ | ⟨m,hm,hf⟩
  · have hx' : x ∈ U := by
      rintro i ⟨t,rfl⟩
      have hm := List.get_mem H.marks i
      exact hy i ⟨wall t,visible H.handles _ hm y t hx.symm,
        ((batchMark H.handles _ hm).2 t).trans hx⟩
    exact ⟨⟨x,hx'⟩,faceInj H.outgoing ((eq _).trans hx)⟩
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    exact False.elim (hy i hf)


theorem freeInjective : Function.Injective (@free k q) := by
  intro p p' h
  exact Prod.ext (Subtype.ext (congrArg (fun z : Handle k q => z.2.val) h))
    (congrArg Prod.fst h)

/-- The abstract one-handle replacement embeds into the full cut.
The bodies used to build the two quotients need not be the same. -/
theorem boundaryEmbedding (H : HandleLayer F G k q) (i : Index H)
    {N : Closed.{u} d} (R : Replacement (H.marks.get i).1 N) :
    ∃ e : N.X → H.cut.X, IsEmbedding e ∧
      (∀ x, e (R.keep x) = H.beforeStrip (F.map x.val)) ∧
      ∀ p, e (R.insert p) = (H.marks.get i).2 (free p) := by
  let m := H.marks.get i
  let a := H.beforeStrip ∘ F.map ∘ (@Subtype.val _ (· ∈ SurgeryData.complement m.1))
  let b := m.2 ∘ free
  have hm : m ∈ H.marks := List.get_mem _ i
  have ha : Function.Injective a :=
    (batchInj H.handles).comp ((faceInj F).comp Subtype.val_injective)
  have hb := (batchMark H.handles m hm).1
  have ib : Function.Injective b := hb.injective.comp freeInjective
  have hmeet (x) (p) : R.keep x = R.insert p ↔ a x = b p := by
    rw [R.meet]
    change _ ↔ H.beforeStrip (F.map x.val) = m.2 (free p)
    rw [batchMeet H.handles m hm]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨rim z,congrArg F.map hz.symm,rfl⟩
    · rintro ⟨t,ht,hp⟩
      have et : t.2 = (rim (t.1,p.1)).2 := congrArg (fun p : Handle k q => p.2) hp
      have ep : (rim (p.1,t.1)).2 = p.2 := congrArg Prod.fst hp
      refine ⟨(t.1,p.1),?_,Prod.ext rfl ep.symm⟩
      exact (faceInj F ht).symm.trans (congrArg m.1.a (Prod.ext rfl et))
  let g := Sum.elim a b
  let s := Sum.elim R.keep R.insert
  have cf : Continuous (@free k q) := by unfold free wall; fun_prop
  have cg : Continuous g := continuous_sum_dom.mpr
    ⟨(batchContinuous H.handles).comp ((faceEmbedding F).continuous.comp continuous_subtype_val),
      hb.continuous.comp cf⟩
  have eq : ∀ x y, s x = s y ↔ g x = g y := by
    rintro (x|x) (y|y)
    · exact R.kept.injective.eq_iff.trans ha.eq_iff.symm
    · exact hmeet x y
    · exact eq_comm.trans ((hmeet y x).trans eq_comm)
    · exact R.inserted.injective.eq_iff.trans ib.eq_iff.symm
  have hs : IsQuotientMap s := R.quotientMap
  let e := g ∘ Function.surjInv hs.surjective
  have comm : e ∘ s = g := funext fun x =>
    (eq _ _).mp (Function.rightInverse_surjInv hs.surjective (s x))
  have ce : Continuous e := hs.continuous_iff.mpr (comm.symm ▸ cg)
  have inj : Function.Injective e := by
    intro a b h
    obtain ⟨x,rfl⟩ := hs.surjective a
    obtain ⟨y,rfl⟩ := hs.surjective b
    exact (eq x y).mpr ((congrFun comm x).symm.trans (h.trans (congrFun comm y)))
  let := H.cut.smooth.topologicalManifold.hausdorff
  let := N.closed.1
  exact ⟨e,(ce.isClosedEmbedding inj).isEmbedding,fun x => congrFun comm (.inl x),
    fun x => congrFun comm (.inr x)⟩


/-- Open comparison with any one-handle replacement, in particular
one supplied by the trace theorem with a fresh cylinder. -/
theorem replacementPatch (H : HandleLayer F G k q) (i : Index H)
    {N : Closed.{u} d} (R : Replacement (H.marks.get i).1 N) :
    ∃ (e : N.X → H.cut.X) (l : patch H i → N.X),
      IsEmbedding e ∧ IsOpenEmbedding l ∧
      (∀ x, e (R.keep x) = H.beforeStrip (F.map x.val)) ∧
      (∀ p, e (R.insert p) = (H.marks.get i).2 (free p)) ∧
      (∀ x, e (l x) = H.outgoing.map x.val) ∧
      range l = {y | ∀ j, j ≠ i → e y ∉
        range (H.beforeStrip ∘ F.map ∘ (H.marks.get j).1.a)} := by
  obtain ⟨e,he,ho,hb⟩ := boundaryEmbedding H i R
  have h : ∀ x : patch H i, ∃ y, e y = H.outgoing.map x.val := by
    intro x
    rcases outgoingCases H.handles x.val with ⟨y,hy⟩ | ⟨m,hm,p,hp,heq⟩
    · have hy' : y ∈ SurgeryData.complement (H.marks.get i).1 := by
        rintro ⟨z,hz,rfl⟩
        exact (ne_of_lt hz) (visible H.handles _ (List.get_mem _ i) x.val z hy.symm)
      exact ⟨_,(ho ⟨y,hy'⟩).trans hy⟩
    · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
      have hji : j = i := by
        by_contra hj
        exact x.property j hj ⟨p,hp,heq⟩
      subst j
      exact ⟨_,(hb (⟨p.2.val,hp⟩,p.1)).trans heq⟩
  choose l hl using h
  have hem : IsEmbedding l := by
    apply he.of_comp_iff.mp
    rw [show e ∘ l = H.outgoing.map ∘ Subtype.val from funext hl]
    exact (faceEmbedding _).comp IsEmbedding.subtypeVal
  let A := fun j : Index H => range (H.beforeStrip ∘ F.map ∘ (H.marks.get j).1.a)
  have eq : range l = {y | ∀ j, j ≠ i → e y ∉ A j} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩ j hj
      rw [hl]
      exact patchMisses H i _ x.property j hj
    intro hy
    obtain ⟨z,hz⟩ := R.quotientMap.surjective y
    cases z with
    | inr p =>
      change R.insert p = y at hz
      subst y
      obtain ⟨x,hx⟩ := freeSurvives H.handles _ (List.get_mem _ i) (free p) p.1.property
      have hp : x ∈ patch H i := ownFace H i ⟨free p,p.1.property,hx.symm⟩
      exact ⟨⟨x,hp⟩,he.injective ((hl _).trans (hx.trans (hb p).symm))⟩
    | inl p =>
      change R.keep p = y at hz
      subst y
      have miss : ∀ j, j ≠ i → p.val ∉ range (H.marks.get j).1.a := by
        rintro j hj ⟨t,ht⟩
        exact hy j hj ⟨t,(congrArg (H.beforeStrip ∘ F.map) ht).trans (ho p).symm⟩
      have keep : ∀ m ∈ H.marks, p.val ∈ SurgeryData.complement m.1 := by
        intro m hm
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
        by_cases h : j = i
        · subst j
          exact p.property
        · rintro ⟨t,_,ht⟩
          exact miss j h ⟨t,ht⟩
      obtain ⟨x,hx⟩ := oldSurvives H.handles _ keep
      have hp : x ∈ patch H i := by
        rintro j hj ⟨t,_,ht⟩
        obtain ⟨z,hz,_⟩ := (batchMeet H.handles _ (List.get_mem _ j) _ _).mp
          (hx.symm.trans ht.symm)
        exact miss j hj ⟨z,faceInj F hz⟩
      exact ⟨⟨x,hp⟩,he.injective ((hl _).trans (hx.trans (ho p).symm))⟩
  refine ⟨e,l,he,⟨hem,?_⟩,ho,hb,hl,eq⟩
  rw [eq,show {y | ∀ j, j ≠ i → e y ∉ A j} =
    ⋂ j : Index H, ⋂ (_ : j ≠ i), e ⁻¹' (A j)ᶜ by ext; simp]
  let := H.cut.smooth.topologicalManifold.hausdorff
  let := L.closed.1
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  have hc : IsClosed (A j) := by
    unfold A
    rw [← Function.comp_assoc,range_comp]
    exact ((closedFoot _).isCompact.image
      ((batchContinuous H.handles).comp (faceEmbedding F).continuous)).isClosed
  exact hc.isOpen_compl.preimage he.continuous


end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology SmoothManifolds Filter
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {f : W.X → Y.X} {ms : List (Mark L Y k q)}
  {n : ℕ} {s : Set (ModelData.Euclidean n)} {x : s}

/-- Smoothness of arbitrary plots retained from the initial level,
including those meeting rims on the retained side. -/
theorem batchOldPlots (b : Batch F k q G f ms) (p : s → L.X) (r : s → M.X)
    (eq : ∀ t, G.map (r t) = f (F.map (p t))) :
    charts M.smooth s r x ↔ charts L.smooth s p x := by
  induction b with
  | start G f hf hr =>
    obtain ⟨e,he,_,h⟩ := startPatch hf hr
    have er : r = e ∘ p := funext fun t => faceInj G ((eq t).trans (congrFun h _).symm)
    rw [er]
    exact (he.2 _ n s p x rfl).symm
  | @add B N H g ls prev Y M G a c step transport apart loc ih =>
    have old (t) : ∃ y : SurgeryData.complement c, H.map y.val = g (F.map (p t)) := by
      have kept : ∀ m ∈ ls, p t ∈ SurgeryData.complement m.1 := by
        rintro m hm ⟨z,hz,he⟩
        have hv := visible (Batch.add prev a c step transport apart loc)
          (m.1,step.glue.old ∘ m.2) (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
          (r t) z ((eq t).trans (congrArg (step.glue.old ∘ g ∘ F.map) he.symm))
        exact (ne_of_lt hz hv).elim
      obtain ⟨y,hy⟩ := oldSurvives prev _ kept
      refine ⟨⟨y,?_⟩,hy⟩
      rintro ⟨z,hz,hz'⟩
      have e := (congrFun transport z).symm.trans ((congrArg H.map hz').trans hy)
      exact ne_of_lt hz (visible (Batch.add prev a c step transport apart loc)
        _ List.mem_cons_self (r t) z ((eq t).trans (congrArg step.glue.old e.symm)))
    choose y hy using old
    have er : r = step.endMap.keep ∘ y := funext fun t =>
      faceInj G ((eq t).trans ((congrArg step.glue.old (hy t).symm).trans (step.oldEnd _).symm))
    rw [er]
    exact (step.endMap.keepSmooth _ n s y x rfl).symm.trans (ih _ hy)

theorem batchOldGerm (b : Batch F k q G f ms) (p : s → L.X) (r : s → M.X)
    (eq : ∀ᶠ t in 𝓝 x, G.map (r t) = f (F.map (p t))) :
    charts M.smooth s r x ↔ charts L.smooth s p x := by
  classical
  let h := fun t => if G.map (r t) = f (F.map (p t)) then t else x
  have eh : h =ᶠ[𝓝 x] id := eq.mono fun t ht => ite_eq_left ht
  have e : ∀ t, G.map ((r ∘ h) t) = f (F.map ((p ∘ h) t)) := by
    intro t
    simp only [Function.comp_apply,h]
    split
    · assumption
    · exact eq.self_of_nhds
  exact (DGlue.chartsCongr M.smooth (eh.fun_comp r)).symm.trans
    ((batchOldPlots b _ _ e).trans (DGlue.chartsCongr L.smooth (eh.fun_comp p)))


/-- Paste a smooth atlas specified on one open patch into a closed
level. The overlap is checked on plots, including inverse germs. -/
theorem overlay (N M : Closed.{u} d) (r : OpenPartialHomeomorph N.X M.X)
    (V : Set N.X) (hV : IsOpen V) (cover : ∀ y, y ∈ r.source ∨ y ∈ V)
    (agree : ∀ {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → N.X) (x : s),
      p x ∈ r.source → p x ∈ V → ContinuousAt p x →
      (charts N.smooth s p x ↔ charts M.smooth s (r ∘ p) x)) :
    ∃ S : Manifold d .euclidean N.X, boundary S = ∅ ∧
      (∀ {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → N.X) (x : s),
        p x ∈ r.source → (charts S s p x ↔ ContinuousAt p x ∧ charts M.smooth s (r ∘ p) x)) ∧
      (∀ {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → N.X) (x : s),
        p x ∈ V → (charts S s p x ↔ charts N.smooth s p x)) := by
  let P : Plots N.X := fun s p x =>
    ContinuousAt p x ∧ (p x ∈ r.source → charts M.smooth s (r ∘ p) x) ∧
      (p x ∈ V → charts N.smooth s p x)
  have left {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → N.X) (x : s)
      (hx : p x ∈ r.source) :
      P s p x ↔ ContinuousAt p x ∧ charts M.smooth s (r ∘ p) x :=
    ⟨fun h => ⟨h.1,h.2.1 hx⟩,fun h => ⟨h.1,fun _ => h.2,
      fun hv => (agree s p x hx hv h.1).mpr h.2⟩⟩
  have right {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → N.X) (x : s)
      (hv : p x ∈ V) : P s p x ↔ charts N.smooth s p x :=
    ⟨fun h => h.2.2 hv,fun h => ⟨h.1,fun hx => (agree s p x hx hv h.1).mp h,fun _ => h⟩⟩
  obtain ⟨T,hT,hT'⟩ := exists_boundaryless_euclidean_smoothManifold M.smooth M.closed.2
  obtain ⟨U,hU,hU'⟩ := exists_boundaryless_euclidean_smoothManifold N.smooth N.closed.2
  let A := {c : ModelData.ModelChart d .euclidean N.X | DGlue.Tests P c}
  have cov : AtlasData.IsAtlas A := by
    intro y
    rcases cover y with hy | hy
    · obtain ⟨c,hc,hcy⟩ := T.smoothStructure.property.1.1 (r y)
      refine ⟨r.trans c,?_,hy,hcy⟩
      intro n s p x hx
      refine (left s p x hx.1).trans ?_
      have t : charts M.smooth s (r ∘ p) x ↔ charts T s (r ∘ p) x :=
        ⟨DGlue.smoothPlots hT, DGlue.smoothPlots hT'⟩
      exact and_congr_right fun hp => (t.trans (DGlue.testChart T hc s _ _ hx.2)).trans
        (and_iff_right ((r.continuousAt hx.1).comp hp))
    · obtain ⟨c,hc,hcy⟩ := U.smoothStructure.property.1.1 y
      refine ⟨c.restr V,?_,by rw [c.restr_source' V hV]; exact ⟨hcy,hy⟩⟩
      intro n s p x hx
      rw [c.restr_source' V hV] at hx
      have t : charts N.smooth s p x ↔ charts U s p x :=
        ⟨DGlue.smoothPlots hU, DGlue.smoothPlots hU'⟩
      exact (right s p x hx.2).trans (t.trans (DGlue.testChart U hc s p x hx.1))
  let := N.smooth.topologicalManifold.hausdorff
  let := N.smooth.topologicalManifold.secondCountable
  obtain ⟨S,_,hb,hs⟩ := DGlue.assemble P ∅ cov (fun _ h => h)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ h => False.elim h)
  exact ⟨S,hb,fun s p x h => (hs s p x).trans (left s p x h),
    fun s p x h => (hs s p x).trans (right s p x h)⟩

variable {N : Closed.{u} d}

/-- Put the original cut's smooth structure on the entire marked
patch. Off the inserted face both tests reduce to old plots. -/
theorem isolateAtlas (H : HandleLayer F G k q) (i : Index H)
    [Nonempty (patch H i)] (R : Replacement (H.marks.get i).1 N)
    (e : N.X → H.cut.X) (l : patch H i → N.X)
    (hl : IsOpenEmbedding l)
    (ho : ∀ y, e (R.keep y) = H.beforeStrip (F.map y.val))
    (hx : ∀ x, e (l x) = H.outgoing.map x.val)
    (hi : range R.insert ⊆ range l) :
    ∃ S : Manifold d .euclidean N.X, boundary S = ∅ ∧
      openProduct (patchPlots M (patch H i)) (charts S) l ∧
      ∀ y, matchesAt (patchPlots L (SurgeryData.complement (H.marks.get i).1))
        (charts S) R.keep y := by
  let a := hl.toOpenPartialHomeomorph l
  let b := (openPatch H i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let r := a.symm.trans b
  have src : r.source = range l := by
    simp [r,a,b,
      IsOpenEmbedding.toOpenPartialHomeomorph_source,IsOpenEmbedding.toOpenPartialHomeomorph_target]
  have inv (y : patch H i) : r (l y) = y.val :=
    congrArg Subtype.val (hl.toOpenPartialHomeomorph_left_inv l (x := y))
  have rel (y) (hy : y ∈ r.source) : H.outgoing.map (r y) = e y := by
    rw [src] at hy
    obtain ⟨z,rfl⟩ := hy
    rw [inv,hx]
  let V := range (oldOpen R).map
  have op : IsOpen V := (oldOpen R).smooth.1.isOpen_range
  have cover : ∀ y, y ∈ r.source ∨ y ∈ V := by
    intro y
    by_cases h : y ∈ range R.insert
    · exact .inl (src.symm ▸ hi h)
    obtain ⟨z,hz⟩ := R.quotientMap.surjective y
    cases z with
    | inr p => exact False.elim (h ⟨p,hz⟩)
    | inl p =>
      change R.keep p = y at hz
      subst y
      exact .inr ⟨⟨p.val,(offFoot R p).mp h⟩,rfl⟩
  have test {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → N.X) (x : s)
      (hs : p x ∈ r.source) (hv : p x ∈ V) (cp : ContinuousAt p x) :
      charts N.smooth s p x ↔ charts M.smooth s (r ∘ p) x := by
    let u := oldOpen R
    let : Nonempty u.src := ⟨hv.choose⟩
    let g := (u.smooth.1.toOpenPartialHomeomorph u.map).symm ∘ p
    have hg : u.map ∘ g =ᶠ[𝓝 x] p := by
      filter_upwards [cp.eventually (op.eventually_mem hv)] with t ht
      exact u.smooth.1.toOpenPartialHomeomorph_right_inv u.map ht
    have h := batchOldGerm H.handles (Subtype.val ∘ g) (r ∘ p) (x := x) (by
      filter_upwards [hg,cp.eventually (r.open_source.eventually_mem hs)] with t ht hts
      change H.outgoing.map (r (p t)) = _
      rw [rel _ hts,← ht]
      exact ho ⟨(g t).val,by
        rintro ⟨z,_,hz⟩
        exact (g t).property ⟨z,hz⟩⟩)
    exact (DGlue.chartsCongr N.smooth hg).symm.trans
      ((u.smooth.2 _ n s g x rfl).symm.trans h.symm)
  obtain ⟨S,hS,hs,hv⟩ := overlay N M r V op cover test
  refine ⟨S,hS,⟨hl,?_⟩,?_⟩
  · intro y n s p x _
    have h : (l ∘ p) x ∈ r.source := src.symm ▸ mem_range_self (p x)
    refine Iff.trans ?_ (hs s (l ∘ p) x h).symm
    rw [show r ∘ l ∘ p = Subtype.val ∘ p from funext fun t => inv (p t)]
    exact ⟨fun hp => ⟨hl.continuous.continuousAt.comp
      (IsInducing.subtypeVal.continuousAt_iff.mpr hp.1),hp⟩,fun hp => hp.2⟩
  · intro y n s p x _
    rcases cover (R.keep (p x)) with h | h
    · refine Iff.trans ?_ (hs s (R.keep ∘ p) x h).symm
      have aux (hc : ContinuousAt (R.keep ∘ p) x) :=
        batchOldGerm H.handles (Subtype.val ∘ p) (r ∘ R.keep ∘ p) (x := x) (by
          filter_upwards [hc.eventually (r.open_source.eventually_mem h)] with t ht
          exact (rel _ ht).trans (ho (p t)))
      constructor
      · intro hp
        have hc := ((R.keepSmooth _ n s p x rfl).mp hp).1
        exact ⟨hc,(aux hc).mpr hp⟩
      · exact fun hp => (aux hp.1).mp hp.2
    · exact (R.keepSmooth _ n s p x rfl).trans (hv s _ x h).symm

abbrev SeamStrip (k q : ℕ) (w : ℝ) := Rim k q × Ioo (-w) w
abbrev seamTest (k q : ℕ) (w : ℝ) : Plots (SeamStrip k q w) :=
  ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))

private theorem compactSphere (k : ℕ) : CompactSpace (HandleData.Sphere k) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using! isCompact_sphere (0 : V k) 1

/-- A uniform signed band about the full compact rim inside a
prescribed open neighborhood. -/
theorem shortSeam {a : Framing L k q} (R : Replacement a N)
    (U : Set N.X) (op : IsOpen U) (sub : range R.insert ⊆ U) :
    ∃ (w : ℝ) (j : SeamStrip k q w → N.X), 0 < w ∧
      openProduct (seamTest k q w) (charts N.smooth) j ∧
      range j ⊆ U ∧
      (∀ p, p.2.val = 0 → j p = R.insert (rim p.1.swap)) ∧
      ∀ p, (j p ∈ range R.keep ↔ 0 ≤ p.2.val) ∧
        (j p ∈ range R.insert ↔ p.2.val ≤ 0) := by
  let := compactSphere k
  let := compactSphere q
  let z : Ioo (-R.width) R.width := ⟨0,neg_lt_zero.mpr R.pos,R.pos⟩
  have h : (univ : Set (Rim k q)) ×ˢ ({z} : Set _) ⊆ R.seam ⁻¹' U := by
    rintro ⟨p,t⟩ ⟨_,ht⟩
    obtain rfl : t = z := ht
    exact sub ⟨_,(R.center (p,z) rfl).symm⟩
  obtain ⟨A,B,_,bo,ha,hb,hab⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (op.preimage R.product.1.continuous) h
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (bo.mem_nhds (hb (mem_singleton z)))
  let w := min δ R.width
  have incl : Ioo (-w) w ⊆ Ioo (-R.width) R.width :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  let g : Ioo (-w) w → Ioo (-R.width) R.width := fun t => ⟨t.val,incl t.property⟩
  have hg : IsOpenEmbedding g := IsOpenEmbedding.id.restrict
    (show MapsTo id (Ioo (-w) w) (Ioo (-R.width) R.width) from incl) isOpen_Ioo
  let f := Prod.map (id : Rim k q → Rim k q) g
  refine ⟨w,R.seam ∘ f,lt_min hδ R.pos,⟨R.product.1.comp (IsOpenEmbedding.id.prodMap hg),?_⟩,
    ?_,fun p => R.center (f p), fun p => R.sides (f p)⟩
  · intro y n s p x _
    exact R.product.2 _ n s (f ∘ p) x rfl
  · rintro _ ⟨⟨p,t⟩,rfl⟩
    have ht : dist (g t) z < δ := by
      change dist t.val (0:ℝ) < δ
      rw [Real.dist_eq,sub_zero]
      exact lt_of_lt_of_le (abs_lt.mpr t.property) (min_le_left _ _)
    exact hab (show f (p,t) ∈ A ×ˢ B from ⟨ha (mem_univ p),hd ht⟩)

/-- For a point on the inserted face, membership in the retained
piece is precisely the rim condition, independent of the foot. -/
theorem insertedRim {a : Framing L k q} (R : Replacement a N) (p : Wall q k) :
    R.insert p ∈ range R.keep ↔ ∃ z : Rim k q, p = rim z.swap := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,_,hz⟩ := (R.meet _ _).mp hy
    exact ⟨z,hz⟩
  · rintro ⟨z,rfl⟩
    have h : a.a (rim z) ∈ SurgeryData.complement a := by
      rintro ⟨p,hp,he⟩
      have eq := a.emb.injective he
      subst p
      exact ne_of_lt hp z.2.property
    exact ⟨⟨_,h⟩,(R.meet _ _).mpr ⟨z,rfl,rfl⟩⟩

theorem keepOrInsert {a : Framing L k q} (R : Replacement a N) (y : N.X)
    (h : y ∉ range R.insert) : y ∈ range R.keep := by
  obtain ⟨p,hp⟩ := R.quotientMap.surjective y
  cases p with
  | inl x => exact ⟨x,hp⟩
  | inr z => exact (h ⟨z,hp⟩).elim

def remodel (N : Closed.{u} d) (S : Manifold d .euclidean N.X) (hb : boundary S = ∅) :
    Closed.{u} d where
  X := N.X
  top := N.top
  kind := .euclidean
  smooth := S
  closed := ⟨N.closed.1,hb⟩

/-- Both inserted coordinates and the signed seam come from the
same open chart of the original surgery. -/
theorem transferSeam {D B : Closed.{u} d} {a : Framing L k q} {b : Framing D k q}
    (R : Replacement a N) (T : Replacement b B)
    {X : Type u} [TopologicalSpace X] {P : Plots X} {g : X → B.X}
    (hg : openProduct P (charts B.smooth) g)
    {S : Manifold d .euclidean N.X} (hb : boundary S = ∅) {l : X → N.X}
    (hl : openProduct P (charts S) l)
    (hk : ∀ y, matchesAt (patchPlots L (SurgeryData.complement a)) (charts S) R.keep y)
    (agree : ∀ p, ∃ x, g x = T.insert p ∧ l x = R.insert p) :
    ∃ R' : Replacement a (remodel N S hb), R'.keep = R.keep ∧ R'.insert = R.insert := by
  choose f hf hf' using agree
  have sub : range T.insert ⊆ range g := by
    rintro _ ⟨p,rfl⟩
    exact ⟨f p,hf p⟩
  obtain ⟨w,j,hw,hj,hsub,center,sides⟩ := shortSeam T _ hg.1.isOpen_range sub
  have ex (p) : ∃ x, g x = j p := hsub (mem_range_self p)
  choose z hz using ex
  have hz' : IsOpenEmbedding z :=
    (hg.1.of_comp_iff z).mp (by rw [show g ∘ z = j from funext hz]; exact hj.1)
  have ins (x) (p) : l x = R.insert p ↔ g x = T.insert p := by
    rw [← hf' p,← hf p,hl.1.injective.eq_iff,hg.1.injective.eq_iff]
  have ki (x) : l x ∈ range R.keep ↔ g x ∈ range T.keep := by
    by_cases h : g x ∈ range T.insert
    · obtain ⟨p,hp⟩ := h
      rw [(ins x p).mpr hp.symm,← hp,insertedRim R,insertedRim T]
    · have h' : l x ∉ range R.insert := by
        rintro ⟨p,hp⟩
        exact h ⟨p,((ins x p).mp hp.symm).symm⟩
      exact iff_of_true (keepOrInsert R _ h') (keepOrInsert T _ h)
  have ii (x) : l x ∈ range R.insert ↔ g x ∈ range T.insert := by
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,((ins x p).mp hp.symm).symm⟩
    · rintro ⟨p,hp⟩
      exact ⟨p,((ins x p).mpr hp.symm).symm⟩
  refine ⟨{
    keep := R.keep
    insert := R.insert
    kept := R.kept
    inserted := R.inserted
    keepSmooth := hk
    insertSmooth := ?_
    meet := R.meet
    quotientMap := R.quotientMap
    width := w
    pos := hw
    seam := l ∘ z
    product := ⟨hl.1.comp hz',?_⟩
    center := fun p hp => (ins _ _).mpr ((hz p).trans (center p hp))
    sides := fun p => ⟨(ki _).trans (by rw [hz]; exact (sides p).1),
      (ii _).trans (by rw [hz]; exact (sides p).2)⟩ },rfl,rfl⟩
  · intro y n s p x h
    have eq := (hg.2 _ n s (f ∘ p) x rfl).symm.trans (hl.2 _ n s (f ∘ p) x rfl)
    rw [← Function.comp_assoc,← Function.comp_assoc l,
      show g ∘ f = T.insert from funext hf,show l ∘ f = R.insert from funext hf'] at eq
    exact (T.insertSmooth y n s p x h).trans eq
  · intro y n s p x h
    have eq := (hg.2 _ n s (z ∘ p) x rfl).symm.trans (hl.2 _ n s (z ∘ p) x rfl)
    rw [← Function.comp_assoc g,show g ∘ z = j from funext hz] at eq
    exact (hj.2 y n s p x h).trans eq

/-- Isolate any lower handle on the level of smooth replacement
manifolds. The comparison is smooth through the entire chosen seam
and its image omits exactly the old closed feet of the other handles. -/
theorem smoothReplacement
    (H : HandleLayer F G k q) (i : Index H) :
    ∃ (B : Closed.{u} d) (R : Replacement (H.marks.get i).1 B)
      (e : B.X → H.cut.X) (l : patch H i → B.X),
      IsEmbedding e ∧ openProduct (patchPlots M (patch H i)) (charts B.smooth) l ∧
      (∀ y, e (R.keep y) = H.beforeStrip (F.map y.val)) ∧
      (∀ p, e (R.insert p) = (H.marks.get i).2 (free p)) ∧
      (∀ x, e (l x) = H.outgoing.map x.val) ∧
      range l = {y | ∀ j, j ≠ i → e y ∉
        range (H.beforeStrip ∘ F.map ∘ (H.marks.get j).1.a)} := by
  obtain ⟨N,C,T,_⟩ := Surgery.trace (H.marks.get i).1
  let R := T.step.endMap
  obtain ⟨e,l,he,hl,ho,hb,hx,hr⟩ := replacementPatch H i R
  cases isEmpty_or_nonempty (patch H i) with
  | inl h =>
    exact ⟨N,R,e,l,he,⟨hl,fun z => (h.false z).elim⟩,ho,hb,hx,hr⟩
  | inr h =>
    let := h
    obtain ⟨A,g,hg,hbg,_,_,hi⟩ := markedPatch H i
    have agree : ∀ p, ∃ x, g x = A.step.endMap.insert p ∧ l x = R.insert p := by
      intro p
      obtain ⟨x,hpx⟩ := hi (mem_range_self p)
      have hface := (hbg x (free p)).mpr
        ((congrArg A.after.map hpx).trans (A.step.newEnd p))
      exact ⟨x,hpx,he.injective ((hx x).trans (hface.trans (hb p).symm))⟩
    have hi' : range R.insert ⊆ range l := by
      rintro _ ⟨p,rfl⟩
      obtain ⟨x,_,hp⟩ := agree p
      exact ⟨x,hp⟩
    obtain ⟨S,hS,hs,hk⟩ := isolateAtlas H i R e l hl ho hx hi'
    obtain ⟨R',h1,h2⟩ := transferSeam R A.step.endMap hg hS hs hk agree
    refine ⟨remodel N S hS,R',e,l,he,hs,?_,?_,hx,hr⟩
    · intro y
      rw [h1]
      exact ho y
    · intro p
      rw [h2]
      exact hb p

/-- One transverse crossing stated on a replacement level before
choosing a body that realizes the marked free face. -/
def levelCrossing {a : Framing L k q} (R : Replacement a N)
    {r : ℕ} (b : Framing N (k+1) r) : Prop :=
  let f := fun s : HandleData.Sphere (k+1) => b.a (s,⟨0,by simp⟩)
  ∃ s, (∀ t, f t ∈ beltSphere R ↔ t = s) ∧
    ∃ U : Set (HandleData.Sphere (k+1)), IsOpen U ∧ ∃ _h : s ∈ U,
      ∃ p : U → Wall q k, (∀ t, R.insert (p t) = f t.val) ∧
        openProduct (ambient (fun t : U => t.val.val)) (ambient (id : V k → V k))
          (fun t => (p t).2.val)

def freeParam (z : Handle k q) (h : z ∈ freeFace k q) : Wall q k :=
  (⟨z.2.val,h⟩,z.1)

theorem toLevelCrossing {H : HandleLayer F G k q} {i : Index H}
    {R : Replacement (H.marks.get i).1 N} {r : ℕ}
    {b : Framing M (k+1) r} {c : Framing N (k+1) r} (h : Crossing H i b)
    (eq : ∀ t p, H.outgoing.map (b.a t) = (H.marks.get i).2 (free p) ↔
      c.a t = R.insert p) : levelCrossing R c := by
  obtain ⟨s,hs,U,hU,hu,p,hp,he⟩ := h
  refine ⟨s,?_,U,hU,hu,fun t => freeParam (p t) (hp t).1,?_,he⟩
  · intro t
    rw [← hs t]
    constructor
    · rintro ⟨z,hz,hzt⟩
      exact ⟨free z,hz,((eq _ z).mpr hzt.symm).symm⟩
    · rintro ⟨z,hz,hzt⟩
      exact ⟨freeParam z hz.2,hz,((eq _ (freeParam z hz.2)).mp hzt.symm).symm⟩
  · intro t
    exact ((eq _ (freeParam (p t) (hp t).1)).mp (hp t).2.symm).symm

theorem fromLevelCrossing {H : HandleLayer F G k q} {i : Index H}
    {R : Replacement (H.marks.get i).1 M} {r : ℕ}
    {b : Framing M (k+1) r} (h : levelCrossing R b)
    (eq : ∀ p, H.outgoing.map (R.insert p) = (H.marks.get i).2 (free p)) :
    Crossing H i b := by
  obtain ⟨s,hs,U,hU,hu,p,hp,he⟩ := h
  refine ⟨s,?_,U,hU,hu,fun t => free (p t),?_,he⟩
  · intro t
    rw [← hs t]
    constructor
    · rintro ⟨z,hz,hzt⟩
      exact ⟨freeParam z hz.2,hz,faceInj H.outgoing ((eq (freeParam z hz.2)).trans hzt)⟩
    · rintro ⟨z,hz,hzt⟩
      exact ⟨free z,hz,(eq z).symm.trans (congrArg H.outgoing.map hzt)⟩
  · intro t
    exact ⟨(p t).1.property,(eq (p t)).symm.trans (congrArg H.outgoing.map (hp t))⟩

variable {D : Closed.{u} d} {Z : Body.{u} (d+1)} {J : Face Z D} {r : ℕ}

/-- Consecutive surgeries starting at the original level. The first
replacement is isolated with the chosen seam, the second has a
trace, and all remaining lower feet are on the unaltered open patch
of both surgeries with the original parameters. -/
theorem firstPairLevels
    {H : HandleLayer F G k q} {K : HandleLayer G J (k+1) r}
    (m : Matching H K) (i : Index H) :
    ∃ (B : Closed.{u} d) (R : Replacement (H.marks.get i).1 B)
      (u : PatchMap M B) (b : Framing B (k+1) r)
      (E : Closed.{u} d) (C : Cobordism B E) (T : Trace b C)
      (a : {j : Index H // j ≠ i} → Framing E k q),
      u.src = patch H i ∧
      (∀ x : u.src, ∀ p, H.outgoing.map x.val = (H.marks.get i).2 (free p) ↔
        u.map x = R.insert p) ∧
      Carries u (K.marks.get (m.partner i)).1.a b.a ∧
      levelCrossing R b ∧
      (∀ j, Carries (composePatch (oldOpen R) (oldOpen T.step.endMap))
        (H.marks.get j.val).1.a (a j).a) ∧
      Pairwise (fun j j' => Disjoint (range (a j).a) (range (a j').a)) := by
  obtain ⟨B,R,e,l,he,hl,ho,hb,hx,hr⟩ := smoothReplacement H i
  let c := (K.marks.get (m.partner i)).1
  have sub : range c.a ⊆ patch H i := (commonRegion H i c (m.apart i)).2.1
  let b := pushFraming c hl sub
  have block (x : patch H i) (p) :
      H.outgoing.map x.val = (H.marks.get i).2 (free p) ↔ l x = R.insert p := by
    rw [← he.injective.eq_iff,hx,hb]
  have cross : levelCrossing R b := toLevelCrossing (m.cross i)
    (fun t => block ⟨c.a t,sub (mem_range_self t)⟩)
  obtain ⟨E,C,T,_⟩ := Surgery.trace b
  let v := oldOpen R
  let w := oldOpen T.step.endMap
  let dmap := composePatch v w
  have rest (j : {j : Index H // j ≠ i}) : range (H.marks.get j.val).1.a ⊆ dmap.src := by
    rintro _ ⟨z,rfl⟩
    have hz : (H.marks.get j.val).1.a z ∈ v.src :=
      Set.disjoint_left.mp (feetDisjoint H j.val i j.property) (mem_range_self z)
    let y : v.src := ⟨_,hz⟩
    have hy : v.map y ∈ w.src := by
      rintro ⟨t,ht⟩
      have h : v.map y ∈ range l := ⟨⟨c.a t,sub (mem_range_self t)⟩,ht⟩
      rw [hr] at h
      apply h j.val j.property
      have hkeep : y.val ∈ SurgeryData.complement (H.marks.get i).1 := by
        rintro ⟨p,_,hp⟩
        exact y.property ⟨p,hp⟩
      exact ⟨z,(ho ⟨y.val,hkeep⟩).symm⟩
    exact ⟨y,hy,rfl⟩
  let a := fun j : {j : Index H // j ≠ i} =>
    pushFraming (H.marks.get j.val).1 dmap.smooth (rest j)
  refine ⟨B,R,⟨_,openPatch H i,l,hl⟩,b,E,C,T,a,rfl,block,
    fun t => ⟨sub (mem_range_self t),rfl⟩,cross,fun j t => ⟨rest j (mem_range_self t),rfl⟩,?_⟩
  intro j j' h
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ ⟨z,heq⟩
  have eq := dmap.smooth.1.injective
    (show dmap.map ⟨_,rest j' (mem_range_self z)⟩ = dmap.map ⟨_,rest j (mem_range_self t)⟩ from heq)
  exact Set.disjoint_left.mp (feetDisjoint H j.val j'.val (Subtype.val_injective.ne h))
    (mem_range_self t) ⟨z,congrArg Subtype.val eq⟩

section Swap
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- The identical marked quotient can be formed in the other order.
Given the first new pushout, the last pushout has the original final
body and the original block maps. This part is purely topological. -/
theorem swapPushout (P : Pushout U V a) (Q : Pushout V T (P.old ∘ b))
    (S : Pushout U B b) [CompactSpace B.X] :
    ∃ R : Pushout B T (S.old ∘ a), R.old ∘ S.old = Q.old ∘ P.old ∧
      R.old ∘ S.block = Q.block ∧ R.block = Q.old ∘ P.block := by
  let j := Q.old ∘ P.old
  let i := Q.old ∘ P.block
  let g := Sum.elim j Q.block
  let s := Sum.elim S.old S.block
  have ej := Q.oldEmb.comp P.oldEmb
  have ei := Q.oldEmb.comp P.blockEmb
  have mix (x t) : S.old x = S.block t ↔ j x = Q.block t := by
    rw [S.meet,show j x = Q.old (P.old x) from rfl,Q.meet]
    simp only [Function.comp_apply,P.oldEmb.injective.eq_iff]
  have eq : ∀ x y, s x = s y ↔ g x = g y := by
    rintro (x|x) (y|y)
    · exact S.oldEmb.injective.eq_iff.trans ej.injective.eq_iff.symm
    · exact mix x y
    · exact eq_comm.trans ((mix y x).trans eq_comm)
    · exact S.blockEmb.injective.eq_iff.trans Q.blockEmb.injective.eq_iff.symm
  have hs : IsQuotientMap s := S.quotientMap
  have cg : Continuous g := continuous_sum_dom.mpr ⟨ej.continuous,Q.blockEmb.continuous⟩
  let e := g ∘ Function.surjInv hs.surjective
  have comm : e ∘ s = g := funext fun x =>
    (eq _ _).mp (Function.rightInverse_surjInv hs.surjective (s x))
  have ce : Continuous e := hs.continuous_iff.mpr (comm.symm ▸ cg)
  have inj : Function.Injective e := by
    intro x y hxy
    obtain ⟨p,rfl⟩ := hs.surjective x
    obtain ⟨z,rfl⟩ := hs.surjective y
    exact (eq p z).mpr ((congrFun comm p).symm.trans (hxy.trans (congrFun comm z)))
  have eo (x) : e (S.old x) = Q.old (P.old x) := congrFun comm (.inl x)
  have eb (p) : e (S.block p) = Q.block p := congrFun comm (.inr p)
  have meet (x p) : e x = i p ↔ ∃ z, S.old (a z) = x ∧ wall z = p := by
    constructor
    · intro hx
      obtain ⟨v,hv⟩ := S.quotientMap.surjective x
      cases v with
      | inl y =>
        change S.old y = x at hv
        subst x
        obtain ⟨z,hz,hp⟩ := (P.meet y p).mp (Q.oldEmb.injective ((eo y).symm.trans hx))
        exact ⟨z,congrArg S.old hz,hp⟩
      | inr t =>
        change S.block t = x at hv
        subst x
        obtain ⟨w,hw,ht⟩ := (Q.meet (P.block p) t).mp (hx.symm.trans (eb t))
        obtain ⟨z,hz,hp⟩ := (P.meet (b w) p).mp hw
        exact ⟨z,(S.meet _ _).mpr ⟨w,hz.symm,ht⟩,hp⟩
    · rintro ⟨z,rfl,rfl⟩
      exact (eo _).trans (congrArg Q.old ((P.meet _ _).mpr ⟨z,rfl,rfl⟩))
  have sur : Function.Surjective (Sum.elim e i) := by
    intro y
    obtain ⟨v,hv⟩ := Q.quotientMap.surjective y
    cases v with
    | inr p => exact ⟨.inl (S.block p),(eb p).trans hv⟩
    | inl x =>
      obtain ⟨u,hu⟩ := P.quotientMap.surjective x
      cases u with
      | inl z => exact ⟨.inl (S.old z),(eo z).trans ((congrArg Q.old hu).trans hv)⟩
      | inr p => exact ⟨.inr p,(congrArg Q.old hu).trans hv⟩
  let := diskCompact k
  let := diskCompact q
  let := T.smooth.topologicalManifold.hausdorff
  have quot := IsQuotientMap.of_surjective_continuous sur
    (continuous_sum_dom.mpr ⟨ce,ei.continuous⟩)
  exact ⟨⟨e,i,(ce.isClosedEmbedding inj).isEmbedding,ei,meet,quot⟩,funext eo,funext eb,rfl⟩

theorem swapDisjoint (P : Pushout U V a) (Q : Pushout V T (P.old ∘ b))
    (hab : Disjoint (range a) (range b)) :
    Disjoint (range (Q.old ∘ P.block)) (range Q.block) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨t,h⟩
  obtain ⟨w,hw,_⟩ := (Q.meet _ _).mp h.symm
  obtain ⟨z,hz,_⟩ := (P.meet (b w) p).mp hw
  exact Set.disjoint_left.mp hab ⟨z,hz⟩ (mem_range_self w)

end Swap

section RoundingTransfer
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- The old summand contains an open neighborhood of every old
point off the closed attaching region. -/
theorem oldNeighborhood (P : Pushout U V a) (x : U.X) (hx : x ∉ range a) :
    range P.old ∈ 𝓝 (P.old x) := by
  let := diskCompact k
  let := diskCompact q
  let := V.smooth.topologicalManifold.hausdorff
  have h : P.old x ∉ range P.block := by
    rintro ⟨p,hp⟩
    obtain ⟨z,hz,_⟩ := (P.meet _ _).mp hp.symm
    exact hx ⟨z,hz⟩
  apply mem_of_superset ((isCompact_range P.blockEmb.continuous).isClosed.isOpen_compl.mem_nhds h)
  intro y hy
  obtain ⟨v,hv⟩ := P.quotientMap.surjective y
  cases v with
  | inl t => exact ⟨t,hv⟩
  | inr p => exact (hy ⟨p,hv⟩).elim

/-- Transport a whole product chart through the unaffected part
of an attachment. Both directions of the smooth plot test survive. -/
theorem carryProduct (P : Attachment U V a)
    {X : Type*} [TopologicalSpace X] {p : Plots X} {j : X → U.X}
    (hj : openProduct p (charts U.smooth) j)
    (away : ∀ x, j x ∉ range a ∧ P.old (j x) ∉ P.rounding.zone) :
    openProduct p (charts V.smooth) (P.old ∘ j) := by
  refine ⟨⟨P.oldEmb.comp hj.1.isEmbedding,?_⟩,?_⟩
  · rw [range_comp]
    obtain ⟨A,ha,e⟩ := P.oldEmb.isInducing.image_eq_isOpen_inter_range hj.1.isOpen_range
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    have h : P.old (j x) ∈ A ∩ range P.old := e ▸
      (show P.old (j x) ∈ P.old '' range j from ⟨_,mem_range_self _,rfl⟩)
    rw [e]
    exact inter_mem (ha.mem_nhds h.1) (oldNeighborhood P.toPushout _ (away x).1)
  · intro y d s f x hx
    exact (hj.2 y d s f x hx).trans
      (P.original _ (away y).2 (away y).1 d s (j ∘ f) x (congrArg j hx))

/-- A common plot test determines transition germs even for charts
whose images are half spaces. Test the inverse chart on its entire
model set as a Euclidean subset. -/
theorem transitionPlots {X : Type*} [TopologicalSpace X] {p : Plots X}
    {i j : ModelKind} {c : ModelData.ModelChart n i X}
    {d : ModelData.ModelChart n j X} (hc : DGlue.Tests p c) (hd : DGlue.Tests p d)
    {x : X} (cx : x ∈ c.source) (dx : x ∈ d.source) :
    MapData.ChartContDiffAt (⊤ : ℕ∞) c d id x := by
  have hz := c.map_source cx
  have eq := c.left_inv cx
  have h : p (ModelData.modelSet n i) c.symm (c x) := by
    apply (hc _ _ _ (c.map_target hz)).mpr
    refine ⟨c.symm.continuousAt hz,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,?_⟩
    filter_upwards [c.open_target.eventually_mem hz] with t ht
    exact congrArg Subtype.val (c.right_inv ht).symm
  have hdx : c.symm (c x) ∈ d.source := eq.symm ▸ dx
  obtain ⟨O,hO,ho,g,hg,eg⟩ := ((hd _ _ _ hdx).mp h).2
  refine ⟨O,hO,ho,g,hg,?_⟩
  filter_upwards [(c.continuousAt cx).eventually eg,c.open_source.eventually_mem cx] with y hy he
  exact hy.trans (congrArg (fun z => (d z).val) (c.left_inv he))

theorem openTests {X : Type*} [TopologicalSpace X] [Nonempty X] {p : Plots X}
    {j : X → U.X} (hj : openProduct p (charts U.smooth) j)
    {c : ModelData.ModelChart n U.kind U.X} (hc : c ∈ U.smooth.smoothStructure.val) :
    DGlue.Tests p ((hj.1.toOpenPartialHomeomorph j).trans c) := by
  intro m s f x hx
  refine (hj.2 _ m s f x rfl).trans ?_
  exact (DGlue.testChart U.smooth hc s (j ∘ f) x hx.2).trans
    (and_congr hj.1.isInducing.continuousAt_iff.symm Iff.rfl)

theorem sameBoundary {X : Type*} [TopologicalSpace X] {p : Plots X}
    {j : X → U.X} {l : X → V.X} (hj : openProduct p (charts U.smooth) j)
    (hl : openProduct p (charts V.smooth) l) (x : X) :
    j x ∈ boundary U.smooth ↔ l x ∈ boundary V.smooth := by
  let : Nonempty X := ⟨x⟩
  obtain ⟨c,hc,hx⟩ := U.smooth.smoothStructure.property.1.1 (j x)
  obtain ⟨d,hd,hy⟩ := V.smooth.smoothStructure.property.1.1 (l x)
  let c' := (hj.1.toOpenPartialHomeomorph j).trans c
  let d' := (hl.1.toOpenPartialHomeomorph l).trans d
  have hx' : x ∈ c'.source := ⟨mem_univ _,hx⟩
  have hy' : x ∈ d'.source := ⟨mem_univ _,hy⟩
  have tc : DGlue.Tests p c' := openTests hj hc
  have td : DGlue.Tests p d' := openTests hl hd
  exact (intrinsicBoundary_iff_chart U.smooth c hc _ hx).trans
    ((modelFace_chart_independent c' d' x hx' hy'
      (transitionPlots tc td hx' hy') (transitionPlots td tc hy' hx')).trans
        (intrinsicBoundary_iff_chart V.smooth d hd _ hy).symm)

/-- Move the rounding of the first handle to the second position.
In this square the original product neighborhoods are kept away
from the other gluing and its modified seam. The same signed
coordinates, graph and support are used. -/
theorem swapRounding (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Attachment U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (block : R.block = Q.old ∘ P.block)
    (left : ∀ p, P.rounding.left p ∉ range b ∧
      S.old (P.rounding.left p) ∉ S.rounding.zone)
    (chart : ∀ p, P.rounding.chart p ∉ range (P.old ∘ b) ∧
      Q.old (P.rounding.chart p) ∉ Q.rounding.zone) :
    ∃ D : Rounding R, D.zone = Q.old '' P.rounding.zone ∧
      Disjoint D.zone Q.rounding.zone := by
  let C := P.rounding
  let D : Rounding R := {
    radius := C.radius
    support := C.support
    pos := C.pos
    small := C.small
    graph := C.graph
    smooth := C.smooth
    domain := C.domain
    shape := C.shape
    change := C.change
    fixed := C.fixed
    chart := Q.old ∘ C.chart
    product := carryProduct Q C.product chart
    left := S.old ∘ C.left
    right := C.right
    leftProduct := carryProduct S C.leftProduct left
    rightProduct := C.rightProduct
    leftFace := fun p => (sameBoundary (carryProduct S C.leftProduct left) C.leftProduct p).trans (C.leftFace p)
    rightWall := C.rightWall
    rightFree := C.rightFree
    center := C.center
    oldChart := fun p => (congrFun base _).trans (congrArg Q.old (C.oldChart p))
    blockChart := fun p => (congrFun block _).trans (congrArg Q.old (C.blockChart p)) }
  refine ⟨D,?_,?_⟩
  · unfold Rounding.zone
    rw [image_image]
    rfl
  · apply Set.disjoint_left.mpr
    rintro _ ⟨p,_,rfl⟩
    exact (chart p).2

end RoundingTransfer

section SignedTransfer
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- One-sided bands are open relative to the half interval. -/
theorem heightInclusion {w t : ℝ} (ht : t ≤ w) :
    IsOpenEmbedding (fun x : Ico (0:ℝ) t =>
      (⟨x.val,x.property.1,x.property.2.trans_le ht⟩ : Ico (0:ℝ) w)) := by
  let f := fun x : Ico (0:ℝ) t => (⟨x.val,x.property.1,x.property.2.trans_le ht⟩ :
    Ico (0:ℝ) w)
  have ef : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have eq : range f = Subtype.val ⁻¹' Iio t := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property.2
    · intro h
      exact ⟨⟨x.val,x.property.1,h⟩,rfl⟩
  exact ⟨ef,eq.symm ▸ isOpen_Iio.preimage continuous_subtype_val⟩

/-- Shrink a signed collar at a wall point so that both its old
half and the signed chart stay inside the indicated regular loci. -/
theorem swapSigned (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Attachment U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (block : R.block = Q.old ∘ P.block)
    (z : Wall k q) (hz : P.old (a z) ∉ P.rounding.zone)
    (hs : ∀ᶠ x in 𝓝 (a z), x ∉ range b ∧ S.old x ∉ S.rounding.zone)
    (hq : ∀ᶠ y in 𝓝 (P.old (a z)), y ∉ range (P.old ∘ b) ∧ Q.old y ∉ Q.rounding.zone) :
    signedPatch R z := by
  obtain ⟨A,w,op,ha,hw,inside,j,l,g,hj,hl,hg,center,sides⟩ := P.glue z hz
  let u : A := ⟨z,ha⟩
  let t : Ico (0:ℝ) w := ⟨0,le_rfl,hw⟩
  let o : Ioo (-w) w := ⟨0,neg_lt_zero.mpr hw,hw⟩
  have a0 : l (u,t) = a z := (center (u,t) rfl).1
  have b0 : j (u,o) = P.old (a z) := (sides (u,t) o rfl).1.trans (congrArg P.old a0)
  rw [← a0] at hs
  rw [← b0] at hq
  obtain ⟨A₁,I,op₁,hu₁,oi,ht,h₁⟩ := mem_nhds_prod_iff'.mp
    ((hl.1.continuous.continuousAt (x := (u,t))).eventually hs)
  obtain ⟨A₂,J,op₂,hu₂,oj,ho,h₂⟩ := mem_nhds_prod_iff'.mp
    ((hj.1.continuous.continuousAt (x := (u,o))).eventually hq)
  obtain ⟨δ,hδ,hI⟩ := Metric.mem_nhds_iff.mp (oi.mem_nhds ht)
  obtain ⟨ε,hε,hJ⟩ := Metric.mem_nhds_iff.mp (oj.mem_nhds ho)
  let D := Subtype.val '' (A₁ ∩ A₂)
  have od : IsOpen D := op.isOpenEmbedding_subtypeVal.isOpenMap _ (op₁.inter op₂)
  have sub : D ⊆ A := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let i : D → A := fun x => ⟨x.val,sub x.property⟩
  have hi : IsOpenEmbedding i := IsOpenEmbedding.id.restrict (show MapsTo id D A from sub) od
  have im (x : D) : i x ∈ A₁ ∩ A₂ := by
    obtain ⟨y,hy,he⟩ := x.property
    rw [show i x = y from Subtype.ext he.symm]
    exact hy
  let v := min w (min δ ε)
  have hv : 0 < v := lt_min hw (lt_min hδ hε)
  have vw : v ≤ w := min_le_left _ _
  let pos : Ico (0:ℝ) v → Ico (0:ℝ) w := fun x =>
    ⟨x.val,x.property.1,x.property.2.trans_le vw⟩
  let full : Ioo (-v) v → Ioo (-w) w := fun x =>
    ⟨x.val,Ioo_subset_Ioo (neg_le_neg vw) vw x.property⟩
  have ofull : IsOpenEmbedding full := IsOpenEmbedding.id.restrict
    (show MapsTo id (Ioo (-v) v) (Ioo (-w) w) from Ioo_subset_Ioo (neg_le_neg vw) vw)
    isOpen_Ioo
  let p := Prod.map i pos
  let f := Prod.map i full
  have ep : IsOpenEmbedding p := hi.prodMap (heightInclusion vw)
  have ef : IsOpenEmbedding f := hi.prodMap ofull
  have il (x : D × Ico (0:ℝ) v) : p x ∈ A₁ ×ˢ I := by
    refine ⟨(im x.1).1,hI ?_⟩
    change dist x.2.val 0 < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg x.2.property.1]
    exact x.2.property.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ij (x : Band D v) : f x ∈ A₂ ×ˢ J := by
    refine ⟨(im x.1).2,hJ ?_⟩
    change dist x.2.val 0 < ε
    rw [Real.dist_eq,sub_zero]
    exact (abs_lt.mpr x.2.property).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨D,v,od,⟨u,⟨hu₁,hu₂⟩,rfl⟩,hv,sub.trans inside,
    Q.old ∘ (j ∘ f), S.old ∘ (l ∘ p),g ∘ p,
    carryProduct Q ⟨hj.1.comp ef,?_⟩ (fun x => h₂ (ij x)),
    carryProduct S ⟨hl.1.comp ep,?_⟩ (fun x => h₁ (il x)),
    ⟨hg.1.comp ep,?_⟩,?_,?_⟩
  · intro y n s v x _
    exact hj.2 _ n s (f ∘ v) x rfl
  · intro y n s v x _
    exact hl.2 _ n s (p ∘ v) x rfl
  · intro y n s v x _
    exact hg.2 _ n s (p ∘ v) x rfl
  · intro x he
    exact ⟨congrArg S.old (center (p x) he).1,(center (p x) he).2⟩
  · intro x y he
    have hxy := sides (p x) (full y) he
    exact ⟨(congrArg Q.old hxy.1).trans (congrFun base _).symm,
      fun t ht => (congrArg Q.old (hxy.2 (full t) ht)).trans (congrFun block _).symm⟩

end SignedTransfer

section SmoothSquare
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- Cancel a marked parametrization locally. The parameter space may
have a boundary or corners and only the germ of its image is used. -/
theorem cancelChart {m : ℕ} {B : Body.{u} m} {X : Type*} [TopologicalSpace X] {p : Plots X}
    {j : X → B.X} {e : B.X → T.X} {z : X}
    (hj : IsEmbedding j) (he : IsEmbedding e)
    (near : range j ∈ 𝓝 (j z))
    (left : matchesAt p (charts B.smooth) j z)
    (right : matchesAt p (charts T.smooth) (e ∘ j) z) :
    matchesAt (charts B.smooth) (charts T.smooth) e (j z) := by
  intro d s f x hx
  by_cases h : ContinuousAt f x
  · let : Nonempty X := ⟨z⟩
    let g := Function.invFun j ∘ f
    have eg : j ∘ g =ᶠ[𝓝 x] f := by
      have nh : range j ∈ 𝓝 (f x) := hx.symm ▸ near
      filter_upwards [h.preimage_mem_nhds nh] with t ht
      exact Function.invFun_eq ht
    have hg : g x = z := hj.injective (eg.eq_of_nhds.trans hx)
    exact (DGlue.chartsCongr B.smooth eg).symm.trans
      (((left d s g x hg).symm.trans (right d s g x hg)).trans
        (DGlue.chartsCongr T.smooth (eg.fun_comp e)))
  · exact iff_of_false (fun hp => h hp.1)
      (fun hp => h (he.isInducing.continuousAt_iff.mpr hp.1))

theorem blockNeighborhood (P : Pushout U V a) [CompactSpace U.X]
    (x : Handle k q) (hx : x ∉ range wall) :
    range P.block ∈ 𝓝 (P.block x) := by
  let := V.smooth.topologicalManifold.hausdorff
  have h : P.block x ∉ range P.old := by
    rintro ⟨p,hp⟩
    obtain ⟨z,_,hz⟩ := (P.meet _ _).mp hp
    exact hx ⟨z,hz⟩
  apply mem_of_superset ((isCompact_range P.oldEmb.continuous).isClosed.isOpen_compl.mem_nhds h)
  intro y hy
  obtain ⟨v,hv⟩ := P.quotientMap.surjective y
  cases v with
  | inl t => exact (hy ⟨t,hv⟩).elim
  | inr p => exact ⟨p,hv⟩
end SmoothSquare

section SmoothSwap
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

theorem carryFramed (S : Attachment U B b) (ha : framed U a)
    (hs : ∀ z, ∀ᶠ x in 𝓝 (a z), x ∉ range b ∧ S.old x ∉ S.rounding.zone) :
    framed B (S.old ∘ a) := by
  refine ⟨ha.1,?_,S.oldEmb.comp ha.2.2.1,?_⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨O,sub,op,hz⟩ := mem_nhds_iff.mp (hs z)
    let p : Plots O := fun s f x => charts U.smooth s (Subtype.val ∘ f) x
    have hj : openProduct p (charts U.smooth) Subtype.val :=
      ⟨op.isOpenEmbedding_subtypeVal,fun _ _ _ _ _ _ => Iff.rfl⟩
    exact (sameBoundary hj (carryProduct S hj (fun x => sub x.property)) ⟨a z,hz⟩).mp
      (ha.2.1 (mem_range_self z))
  · intro z d s f x hx
    have h := (hs z).self_of_nhds
    exact (ha.2.2.2 z d s f x hx).trans
      (S.original _ h.2 h.1 d s (a ∘ f) x (congrArg a hx))

theorem swapOriginal [CompactSpace U.X]
    (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Attachment U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (eb : R.old ∘ S.block = Q.block)
    (shared : ∀ x, x ∈ S.rounding.zone ∨ R.old x ∈ Q.rounding.zone ∨ x ∈ range (S.old ∘ b) →
      matchesAt (charts B.smooth) (charts T.smooth) R.old x)
    (x : B.X) (hx : R.old x ∉ Q.old '' P.rounding.zone) (ha : x ∉ range (S.old ∘ a)) :
    matchesAt (charts B.smooth) (charts T.smooth) R.old x := by
  by_cases hit : x ∈ S.rounding.zone ∨ R.old x ∈ Q.rounding.zone ∨ x ∈ range (S.old ∘ b)
  · exact shared x hit
  push Not at hit
  obtain ⟨v,hv⟩ := S.quotientMap.surjective x
  cases v with
  | inl u =>
    change S.old u = x at hv
    subst x
    have hb : u ∉ range b := by
      rintro ⟨w,rfl⟩
      exact hit.2.2 (mem_range_self w)
    have he : R.old (S.old u) = Q.old (P.old u) := congrFun base u
    have hp : P.old u ∉ P.rounding.zone := fun m => hx ⟨_,m,he.symm⟩
    have hpa : u ∉ range a := by
      rintro ⟨w,rfl⟩
      exact ha (mem_range_self w)
    have hqb : P.old u ∉ range (P.old ∘ b) := by
      rintro ⟨w,hw⟩
      exact hb ⟨w,P.oldEmb.injective hw⟩
    refine cancelChart S.oldEmb R.oldEmb (oldNeighborhood S.toPushout u hb)
      (S.original _ hit.1 hb) ?_
    rw [base]
    intro d s f y hy
    exact (P.original _ hp hpa d s f y hy).trans
      (Q.original _ (he ▸ hit.2.1) hqb d s (P.old ∘ f) y (congrArg P.old hy))
  | inr p =>
    change S.block p = x at hv
    subst x
    have hw : p ∉ range wall := by
      rintro ⟨w,rfl⟩
      exact hit.2.2 ⟨w,(S.meet _ _).mpr ⟨w,rfl,rfl⟩⟩
    refine cancelChart S.blockEmb R.oldEmb (blockNeighborhood S.toPushout p hw)
      (S.added _ hit.1 hw) ?_
    rw [eb]
    have ep : R.old (S.block p) = Q.block p := congrFun eb p
    exact Q.added _ (ep ▸ hit.2.1) hw

end SmoothSwap

section SmoothSwapAssembly
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- Complete the smooth attachment square when the product charts
are separated and the second seam uses common local coordinates.
The final body and both marked block maps remain unchanged. -/
theorem swapAttachment [CompactSpace U.X]
    (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Attachment U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (eb : R.old ∘ S.block = Q.block)
    (block : R.block = Q.old ∘ P.block)
    (left : ∀ p, P.rounding.left p ∉ range b ∧
      S.old (P.rounding.left p) ∉ S.rounding.zone)
    (chart : ∀ p, P.rounding.chart p ∉ range (P.old ∘ b) ∧
      Q.old (P.rounding.chart p) ∉ Q.rounding.zone)
    (hs : ∀ z, ∀ᶠ x in 𝓝 (a z), x ∉ range b ∧ S.old x ∉ S.rounding.zone)
    (hq : ∀ z, ∀ᶠ y in 𝓝 (P.old (a z)), y ∉ range (P.old ∘ b) ∧ Q.old y ∉ Q.rounding.zone)
    (loc : ∀ p, Q.old (P.block p) ∉ Q.rounding.zone)
    (shared : ∀ x, x ∈ S.rounding.zone ∨ R.old x ∈ Q.rounding.zone ∨ x ∈ range (S.old ∘ b) →
      matchesAt (charts B.smooth) (charts T.smooth) R.old x) :
    ∃ A : Attachment B T (S.old ∘ a), A.toPushout = R ∧
      A.rounding.zone = Q.old '' P.rounding.zone ∧ Disjoint A.rounding.zone Q.rounding.zone := by
  obtain ⟨D,ed,dis⟩ := swapRounding P Q S R base block left chart
  refine ⟨⟨R,carryFramed S P.foot hs,D,?_,?_,?_⟩,rfl,ed,dis⟩
  · intro x hx
    rw [ed] at hx
    exact swapOriginal P Q S R base eb shared x hx
  · intro p hp hw
    rw [ed,block] at hp
    have hoff : P.block p ∉ P.rounding.zone := fun hm => hp ⟨_,hm,rfl⟩
    have hb : P.block p ∉ range (P.old ∘ b) := by
      rintro ⟨z,hz⟩
      obtain ⟨w,_,ew⟩ := (P.meet (b z) p).mp hz
      exact hw ⟨w,ew⟩
    rw [block]
    intro d s f x hx
    exact (P.added p hoff hw d s f x hx).trans
      (Q.original _ (loc p) hb d s (P.block ∘ f) x (congrArg P.block hx))
  · intro z hz
    rw [ed] at hz
    exact swapSigned P Q S R base block z (fun hm => hz ⟨_,hm,(congrFun base _).symm⟩)
      (hs z) (hq z)

end SmoothSwapAssembly
end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology SmoothManifolds Filter
universe u
variable {d : ℕ} {X : Type u} [TopologicalSpace X]

/-- Smooth plots determine the boundary as well as the transition
germs, so a cover by local half-space tests suffices. -/
theorem assembleLocal [T2Space X] [SecondCountableTopology X] (P : Plots X)
    (cover : ∀ x : X, ∃ c : DGlue.HalfChart d X, x ∈ c.source ∧ DGlue.Tests P c) :
    ∃ S : Manifold (d+1) .halfSpace X,
      ∀ {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → X) (x : s),
        charts S s p x ↔ P s p x := by
  let A := {c : DGlue.HalfChart d X | DGlue.Tests P c}
  let B := {x | ∃ c ∈ A, x ∈ c.source ∧
    (c x).val ∈ BoundaryData.modelFace (d+1) .halfSpace}
  have cov : AtlasData.IsAtlas A := by
    intro x
    obtain ⟨c,hx,hc⟩ := cover x
    exact ⟨c,hc,hx⟩
  have marks : ∀ c ∈ A, ∀ x ∈ c.source,
      x ∈ B ↔ (c x).val ∈ BoundaryData.modelFace (d+1) .halfSpace := by
    intro c hc x hx
    refine ⟨?_,fun h => ⟨c,hc,hx,h⟩⟩
    rintro ⟨e,he,hy,h⟩
    exact (modelFace_chart_independent e c x hy hx
      (transitionPlots he hc hy hx) (transitionPlots hc he hx hy)).mp h
  obtain ⟨S,_,_,hs⟩ := DGlue.assemble P B cov (fun _ h => h) marks
    (fun _ hc _ he _ _ hx hy => transitionPlots hc he hx hy)
  exact ⟨S,hs⟩

theorem openPart {Y : Type u} [TopologicalSpace Y] [Nonempty X]
    {i : X → Y} (hi : IsEmbedding i) {O : Set X} (ho : IsOpen O)
    (op : IsOpen (i '' O)) :
    ∃ r : OpenPartialHomeomorph X Y, ⇑r = i ∧ r.source = O ∧ r.target = i '' O := by
  have hmap : IsOpenMap (O.domRestrict i) := by
    intro t ht
    obtain ⟨A,hA,eq⟩ := hi.isInducing.image_eq_isOpen_inter_range
      (ho.isOpenMap_subtype_val _ ht)
    change IsOpen ((i ∘ Subtype.val) '' t)
    rw [image_comp]
    have sub : i '' (Subtype.val '' t) ⊆ i '' O :=
      image_mono (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    rw [eq] at sub ⊢
    rw [show A ∩ range i = A ∩ i '' O from le_antisymm
      (subset_inter inter_subset_left sub) (inter_subset_inter_right _ (image_subset_range _ _))]
    exact hA.inter op
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.injective.injOn.toPartialEquiv i O) hi.continuous.continuousOn hmap ho,rfl,rfl,rfl⟩

variable {U T : Body.{u} (d+1)}

theorem localTest (P : Plots X) (U : Body.{u} (d+1)) (r : OpenPartialHomeomorph X U.X)
    (h : ∀ {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → X) (x : s),
      p x ∈ r.source → (P s p x ↔ ContinuousAt p x ∧ charts U.smooth s (r ∘ p) x))
    (x : X) (hx : x ∈ r.source) :
    ∃ c : DGlue.HalfChart d X, x ∈ c.source ∧ DGlue.Tests P c := by
  obtain ⟨c,hc,tc,_⟩ := DGlue.standard U.smooth (r x)
  refine ⟨r.trans c,⟨hx,hc⟩,?_⟩
  intro n s p y hy
  exact (h s p y hy.1).trans (and_congr_right fun hp =>
    (tc s (r ∘ p) y hy.2).trans (and_iff_right ((r.continuousAt hy.1).comp hp)))

/-- Smooth the intermediate subspace by charts from the old body via i
and charts of the final body via e. Only the overlap needs a comparison. -/
theorem subbodyAtlas [T2Space X] [SecondCountableTopology X] [Nonempty X] [Nonempty U.X]
    {i : U.X → X} {e : X → T.X} (hi : IsEmbedding i) (he : IsEmbedding e)
    {O : Set U.X} {D : Set X} (ho : IsOpen O) (hd : IsOpen D)
    (hoi : IsOpen (i '' O)) (hde : IsOpen (e '' D))
    (cover : ∀ y, y ∈ i '' O ∨ y ∈ D)
    (agree : ∀ z ∈ O, i z ∈ D → matchesAt (charts U.smooth) (charts T.smooth) (e ∘ i) z) :
    ∃ S : Manifold (d+1) .halfSpace X,
      (∀ z ∈ O, matchesAt (charts U.smooth) (charts S) i z) ∧
      (∀ y ∈ D, matchesAt (charts S) (charts T.smooth) e y) := by
  obtain ⟨a,ea,sa,ta⟩ := openPart hi ho hoi
  obtain ⟨b,eb,sb,_⟩ := openPart he hd hde
  let P : Plots X := fun s p x =>
    ContinuousAt p x ∧ (p x ∈ a.target → charts U.smooth s (a.symm ∘ p) x) ∧
      (p x ∈ D → charts T.smooth s (e ∘ p) x)
  have both {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → X) (x : s)
      (ha : p x ∈ a.target) (hb : p x ∈ D) (hp : ContinuousAt p x) :
      charts U.smooth s (a.symm ∘ p) x ↔ charts T.smooth s (e ∘ p) x := by
    have eq (y) (hy : y ∈ a.target) : i (a.symm y) = y := by rw [← ea]; exact a.right_inv hy
    have h := agree (a.symm (p x)) (sa ▸ a.map_target ha) (by rwa [eq _ ha])
    refine (h n s (a.symm ∘ p) x rfl).trans (DGlue.chartsCongr T.smooth ?_)
    filter_upwards [hp.eventually (a.open_target.eventually_mem ha)] with y hy
    exact congrArg e (eq _ hy)
  have l {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → X) (x : s)
      (ha : p x ∈ a.target) : P s p x ↔ ContinuousAt p x ∧ charts U.smooth s (a.symm ∘ p) x :=
    ⟨fun h => ⟨h.1,h.2.1 ha⟩,fun h => ⟨h.1,fun _ => h.2,fun hb => (both s p x ha hb h.1).mp h.2⟩⟩
  have r {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → X) (x : s)
      (hb : p x ∈ D) : P s p x ↔ charts T.smooth s (e ∘ p) x :=
    ⟨fun h => h.2.2 hb,fun h =>
      have hp := he.isInducing.continuousAt_iff.mpr h.1
      ⟨hp,fun ha => (both s p x ha hb hp).mpr h,fun _ => h⟩⟩
  have cov (x : X) : ∃ c : DGlue.HalfChart d X, x ∈ c.source ∧ DGlue.Tests P c := by
    rcases cover x with hx|hx
    · exact localTest P U a.symm l x (ta.symm ▸ hx : x ∈ a.target)
    · refine localTest P T b ?_ x (sb.symm ▸ hx)
      intro n s p y hy
      rw [eb]
      exact (r s p y (sb ▸ hy)).trans
        ⟨fun h => ⟨he.isInducing.continuousAt_iff.mpr h.1,h⟩,fun h => h.2⟩
  obtain ⟨S,hs⟩ := assembleLocal P cov
  refine ⟨S,?_,fun y hy n s p x hx => (hs s p x).trans (r s p x (hx.symm ▸ hy))⟩
  intro z hz n s p x hx
  have ha : p x ∈ a.source := by rwa [sa,hx]
  have ht : (i ∘ p) x ∈ a.target := by rw [← ea]; exact a.map_source ha
  change charts U.smooth s p x ↔ charts S s (i ∘ p) x
  rw [hs,l _ _ _ ht]
  by_cases hp : ContinuousAt p x
  case neg => exact iff_of_false (fun h => hp h.1) (fun h => hp (hi.isInducing.continuousAt_iff.mpr h.1))
  have eq : a.symm ∘ (i ∘ p) =ᶠ[𝓝 x] p := by
    rw [← ea]
    filter_upwards [hp.eventually (a.open_source.eventually_mem ha)] with y hy
    exact a.left_inv hy
  rw [DGlue.chartsCongr U.smooth eq]
  exact ⟨fun h => ⟨hi.continuous.continuousAt.comp h.1,h⟩,fun h => h.2⟩


section Intermediate
variable {k q h r : ℕ} {V B : Body.{u} (d+1)}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- Cut out the first block while retaining its attaching wall.
Separated closed neighborhoods of the two modifications let the
two smooth structures cover the resulting intermediate space. -/
theorem intermediateBody [CompactSpace U.X] [Nonempty U.X]
    (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    {K J : Set T.X} (ck : IsClosed K) (cj : IsClosed J) (dis : Disjoint K J)
    (pk : range (Q.old ∘ P.block) ⊆ K) (qj : range Q.block ⊆ J)
    (pz : Q.old '' P.rounding.zone ⊆ K) (qz : Q.rounding.zone ⊆ J) :
    ∃ (B : Body.{u} (d+1)) (S : Pushout U B b) (R : Pushout B T (S.old ∘ a)),
      CompactSpace B.X ∧ R.old ∘ S.old = Q.old ∘ P.old ∧ R.old ∘ S.block = Q.block ∧
      R.block = Q.old ∘ P.block ∧
      (∀ z, Q.old (P.old z) ∉ J → matchesAt (charts U.smooth) (charts B.smooth) S.old z) ∧
      (∀ x, R.old x ∉ K → matchesAt (charts B.smooth) (charts T.smooth) R.old x) := by
  let := T.smooth.topologicalManifold.hausdorff
  let := T.smooth.topologicalManifold.secondCountable
  let := diskCompact h
  let := diskCompact r
  let j := Q.old ∘ P.old
  have hj : IsEmbedding j := Q.oldEmb.comp P.oldEmb
  let E := range j ∪ range Q.block
  let e : E → T.X := Subtype.val
  let i : U.X → E := fun z => ⟨j z,.inl (mem_range_self z)⟩
  let g : Handle h r → E := fun p => ⟨Q.block p,.inr (mem_range_self p)⟩
  have he : IsEmbedding e := IsEmbedding.subtypeVal
  have hi : IsEmbedding i := he.of_comp_iff.mp hj
  have hg : IsEmbedding g := he.of_comp_iff.mp Q.blockEmb
  let : Nonempty E := Nonempty.map i inferInstance
  have compact : IsCompact E :=
    (isCompact_range hj.continuous).union (isCompact_range Q.blockEmb.continuous)
  let : CompactSpace E := isCompact_iff_compactSpace.mp compact
  let O := j ⁻¹' Jᶜ
  let D := e ⁻¹' Kᶜ
  have hO : IsOpen O := cj.isOpen_compl.preimage hj.continuous
  have hD : IsOpen D := ck.isOpen_compl.preimage he.continuous
  have oi : i '' O = e ⁻¹' Jᶜ := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      obtain ⟨z,hz⟩ := Or.resolve_right x.property (fun h => hx (qj h))
      exact ⟨z,show j z ∉ J by rw [hz]; exact hx,Subtype.ext hz⟩
  have de : e '' D = Kᶜ := by
    apply image_preimage_eq_of_subset
    intro t ht
    have hm : t ∈ E := by
      obtain ⟨y,hy⟩ := Q.quotientMap.surjective t
      cases y with
      | inr p => exact .inr ⟨p,hy⟩
      | inl y =>
        obtain ⟨x,hx⟩ := P.quotientMap.surjective y
        cases x with
        | inl z => exact .inl ⟨z,(congrArg Q.old hx).trans hy⟩
        | inr p => exact (ht (pk ⟨p,(congrArg Q.old hx).trans hy⟩)).elim
    exact ⟨⟨t,hm⟩,rfl⟩
  have cov (x : E) : x ∈ i '' O ∨ x ∈ D := by
    rw [oi]
    exact or_iff_not_imp_right.mpr fun hn =>
      Set.disjoint_left.mp dis (not_not.mp (show ¬ e x ∉ K from hn))
  have agree (z : U.X) (hz : z ∈ O) (hd : i z ∈ D) :
      matchesAt (charts U.smooth) (charts T.smooth) (e ∘ i) z := by
    have ha : z ∉ range a := by
      rintro ⟨w,rfl⟩
      exact hd (pk ⟨wall w,congrArg Q.old ((P.meet _ _).mpr ⟨w,rfl,rfl⟩).symm⟩)
    have hb : P.old z ∉ range (P.old ∘ b) := by
      rintro ⟨w,hw⟩
      exact hz (qj ⟨wall w,((Q.meet _ _).mpr ⟨w,hw,rfl⟩).symm⟩)
    intro n s p x hx
    exact (P.original z (fun h => hd (pz ⟨_,h,rfl⟩)) ha n s p x hx).trans
      (Q.original _ (fun h => hz (qz h)) hb n s (P.old ∘ p) x (congrArg P.old hx))
  obtain ⟨A,l,t⟩ := subbodyAtlas (U := U) (T := T) hi he hO hD
    (oi.symm ▸ cj.isOpen_compl.preimage he.continuous) (de.symm ▸ ck.isOpen_compl) cov agree
  let B : Body.{u} (d+1) := ⟨E,.halfSpace,A⟩
  have meet (z p) : i z = g p ↔ ∃ w, b w = z ∧ wall w = p := by
    rw [← he.injective.eq_iff]
    change Q.old (P.old z) = Q.block p ↔ _
    rw [Q.meet]
    simp only [Function.comp_apply,P.oldEmb.injective.eq_iff]
  have sur : Function.Surjective (Sum.elim i g) := by
    intro x
    rcases x.property with ⟨z,hz⟩|⟨p,hp⟩
    · exact ⟨.inl z,Subtype.ext hz⟩
    · exact ⟨.inr p,Subtype.ext hp⟩
  let S : Pushout U B b := ⟨i,g,hi,hg,meet,IsQuotientMap.of_surjective_continuous sur
    (continuous_sum_dom.mpr ⟨hi.continuous,hg.continuous⟩)⟩
  let : CompactSpace B.X := isCompact_iff_compactSpace.mp compact
  obtain ⟨R,base,eb,block⟩ := swapPushout P.toPushout Q.toPushout S
  refine ⟨B,S,R,inferInstance,base,eb,block,l,?_⟩
  have eq : R.old = e := by
    funext x
    obtain ⟨y,rfl⟩ := sur x
    cases y with
    | inl z => exact congrFun base z
    | inr p => exact congrFun eb p
  rw [eq]
  exact t


/-- Lift a product chart whose image lies in the regular part of an embedding. -/
theorem liftProduct {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : Plots X} {q : Plots Y} {r : Plots Z}
    {f : Y → Z} {j : X → Z} (hf : IsEmbedding f) (hj : openProduct p r j)
    (h : ∀ x, j x ∈ range f) (reg : ∀ x y, f y = j x → matchesAt q r f y) :
    ∃ l : X → Y, openProduct p q l ∧ ∀ x, f (l x) = j x := by
  choose l hl using h
  have eq : f ∘ l = j := funext hl
  have ran : range l = f ⁻¹' range j := by
    rw [← eq,range_comp,hf.injective.preimage_image]
  refine ⟨l,⟨⟨hf.of_comp_iff.mp (eq.symm ▸ hj.1.isEmbedding),
    ran.symm ▸ hj.1.isOpen_range.preimage hf.continuous⟩,?_⟩,hl⟩
  intro z n s g x hx
  refine (hj.2 z n s g x hx).trans ?_
  rw [← eq, Function.comp_assoc]
  exact (reg z _ (hl z) n s (l ∘ g) x (congrArg l hx)).symm

theorem oldRange (P : Pushout U V a) {y : V.X} (hy : y ∉ range P.block) :
    y ∈ range P.old := by
  obtain ⟨v,hv⟩ := P.quotientMap.surjective y
  cases v with
  | inl x => exact ⟨x,hv⟩
  | inr z => exact (hy ⟨z,hv⟩).elim

theorem pullRounding (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Pushout U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (eb : R.old ∘ S.block = Q.block)
    (block : R.block = Q.old ∘ P.block)
    {K : Set T.X} (pk : range R.block ⊆ K) (pz : Q.old '' P.rounding.zone ⊆ K)
    (chart : ∀ p, Q.rounding.chart p ∉ K)
    (reg : ∀ x, R.old x ∉ K → matchesAt (charts B.smooth) (charts T.smooth) R.old x) :
    ∃ D : Rounding S, (∀ x, x ∈ D.zone ↔ R.old x ∈ Q.rounding.zone) ∧
      ∀ p, R.old (D.chart p) ∈ range Q.rounding.chart := by
  let C := Q.rounding
  have off (p) : Q.old (C.left p) ∉ K := by rw [C.oldChart]; exact chart _
  have miss (p) : C.left p ∉ range P.block := by
    rintro ⟨z,hz⟩
    exact off p (pk ⟨z,(congrFun block z).trans (congrArg Q.old hz)⟩)
  obtain ⟨l,hl,el⟩ := liftProduct (q := charts U.smooth) P.oldEmb C.leftProduct
    (fun p => oldRange P.toPushout (miss p)) (by
      intro p x hx
      apply P.original
      · rw [hx]
        exact fun m => off p (pz ⟨_,m,rfl⟩)
      · rintro ⟨w,rfl⟩
        exact miss p ⟨wall w,((P.meet _ _).mpr ⟨w,rfl,rfl⟩).symm.trans hx⟩)
  obtain ⟨j,hj,ej⟩ := liftProduct (q := charts B.smooth) R.oldEmb C.product
    (fun p => oldRange R (fun h => chart p (pk h)))
    (fun p x hx => reg x (hx.symm ▸ chart p))
  let D : Rounding S := {
    radius := C.radius
    support := C.support
    pos := C.pos
    small := C.small
    graph := C.graph
    smooth := C.smooth
    domain := C.domain
    shape := C.shape
    change := C.change
    fixed := C.fixed
    chart := j
    product := hj
    left := l
    right := C.right
    leftProduct := hl
    rightProduct := C.rightProduct
    leftFace := fun p => (sameBoundary hl C.leftProduct p).trans (C.leftFace p)
    rightWall := C.rightWall
    rightFree := C.rightFree
    center := C.center
    oldChart := fun p => R.oldEmb.injective ((congrFun base _).trans
      ((congrArg Q.old (el p)).trans ((C.oldChart p).trans (ej _).symm)))
    blockChart := fun p => R.oldEmb.injective ((congrFun eb _).trans
      ((C.blockChart p).trans (ej _).symm)) }
  refine ⟨D,(fun x => ⟨?_,?_⟩),fun p => ⟨p,(ej p).symm⟩⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,(ej p).symm⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨p,hp,R.oldEmb.injective ((ej p).trans he)⟩

theorem pullSigned (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Pushout U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (eb : R.old ∘ S.block = Q.block)
    (block : R.block = Q.old ∘ P.block)
    {K : Set T.X} (ck : IsClosed K) (pk : range R.block ⊆ K) (pz : Q.old '' P.rounding.zone ⊆ K)
    (reg : ∀ x, R.old x ∉ K → matchesAt (charts B.smooth) (charts T.smooth) R.old x)
    (z : Wall h r) (hz : Q.old (P.old (b z)) ∉ Q.rounding.zone)
    (away : Q.old (P.old (b z)) ∉ K) : signedPatch S z := by
  have hs := (Q.oldEmb.continuous.continuousAt (x := P.old (b z))).eventually
    (ck.isOpen_compl.eventually_mem away)
  have hq := ck.isOpen_compl.eventually_mem away
  obtain ⟨A,w,op,ha,hw,inside,j,l,g,hj,hl,hg,center,sides⟩ := Q.glue z hz
  let u : A := ⟨z,ha⟩
  let t : Ico (0:ℝ) w := ⟨0,le_rfl,hw⟩
  let o : Ioo (-w) w := ⟨0,neg_lt_zero.mpr hw,hw⟩
  have a0 : l (u,t) = P.old (b z) := (center (u,t) rfl).1
  have b0 : j (u,o) = Q.old (P.old (b z)) := (sides (u,t) o rfl).1.trans (congrArg Q.old a0)
  rw [← a0] at hs
  rw [← b0] at hq
  obtain ⟨A₁,I,op₁,hu₁,oi,ht,h₁⟩ := mem_nhds_prod_iff'.mp
    ((hl.1.continuous.continuousAt (x := (u,t))).eventually hs)
  obtain ⟨A₂,J,op₂,hu₂,oj,ho,h₂⟩ := mem_nhds_prod_iff'.mp
    ((hj.1.continuous.continuousAt (x := (u,o))).eventually hq)
  obtain ⟨δ,hδ,hI⟩ := Metric.mem_nhds_iff.mp (oi.mem_nhds ht)
  obtain ⟨ε,hε,hJ⟩ := Metric.mem_nhds_iff.mp (oj.mem_nhds ho)
  let D := Subtype.val '' (A₁ ∩ A₂)
  have od : IsOpen D := op.isOpenEmbedding_subtypeVal.isOpenMap _ (op₁.inter op₂)
  have sub : D ⊆ A := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let i : D → A := fun x => ⟨x.val,sub x.property⟩
  have hi : IsOpenEmbedding i := IsOpenEmbedding.id.restrict (show MapsTo id D A from sub) od
  have im (x : D) : i x ∈ A₁ ∩ A₂ := by
    obtain ⟨y,hy,he⟩ := x.property
    rw [show i x = y from Subtype.ext he.symm]
    exact hy
  let v := min w (min δ ε)
  have hv : 0 < v := lt_min hw (lt_min hδ hε)
  have vw : v ≤ w := min_le_left _ _
  let pos : Ico (0:ℝ) v → Ico (0:ℝ) w := fun x =>
    ⟨x.val,x.property.1,x.property.2.trans_le vw⟩
  let full : Ioo (-v) v → Ioo (-w) w := fun x =>
    ⟨x.val,Ioo_subset_Ioo (neg_le_neg vw) vw x.property⟩
  have ofull : IsOpenEmbedding full := IsOpenEmbedding.id.restrict
    (show MapsTo id (Ioo (-v) v) (Ioo (-w) w) from Ioo_subset_Ioo (neg_le_neg vw) vw)
    isOpen_Ioo
  let p := Prod.map i pos
  let f := Prod.map i full
  have ep : IsOpenEmbedding p := hi.prodMap (heightInclusion vw)
  have ef : IsOpenEmbedding f := hi.prodMap ofull
  have il (x : D × Ico (0:ℝ) v) : p x ∈ A₁ ×ˢ I := by
    refine ⟨(im x.1).1,hI ?_⟩
    change dist x.2.val 0 < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg x.2.property.1]
    exact x.2.property.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ij (x : Band D v) : f x ∈ A₂ ×ˢ J := by
    refine ⟨(im x.1).2,hJ ?_⟩
    change dist x.2.val 0 < ε
    rw [Real.dist_eq,sub_zero]
    exact (abs_lt.mpr x.2.property).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have lj : openProduct (bandPlots D v) (charts T.smooth) (j ∘ f) :=
    ⟨hj.1.comp ef,fun _ n s g x _ => hj.2 _ n s (f ∘ g) x rfl⟩
  have ll : openProduct (ambient (fun x : D × Ico (0:ℝ) v =>
      (x.1.val.1.val,x.1.val.2.val,x.2.val))) (charts V.smooth) (l ∘ p) :=
    ⟨hl.1.comp ep,fun _ n s g x _ => hl.2 _ n s (p ∘ g) x rfl⟩
  have miss (x) : l (p x) ∉ range P.block := by
    rintro ⟨z,hz⟩
    exact h₁ (il x) (pk ⟨z,(congrFun block z).trans (congrArg Q.old hz)⟩)
  obtain ⟨L,hL,eL⟩ := liftProduct (q := charts U.smooth) P.oldEmb ll
    (fun x => oldRange P.toPushout (miss x)) (by
      intro x y hy
      apply P.original
      · rw [hy]
        exact fun m => h₁ (il x) (pz ⟨_,m,rfl⟩)
      · rintro ⟨w,rfl⟩
        exact miss x ⟨wall w,((P.meet _ _).mpr ⟨w,rfl,rfl⟩).symm.trans hy⟩)
  obtain ⟨J',hJ',eJ⟩ := liftProduct (q := charts B.smooth) R.oldEmb lj
    (fun x => oldRange R (fun h => h₂ (ij x) (pk h)))
    (fun x y hy => reg y (by rw [hy]; exact h₂ (ij x)))
  refine ⟨D,v,od,⟨u,⟨hu₁,hu₂⟩,rfl⟩,hv,sub.trans inside,J',L,g ∘ p,hJ',hL,
    ⟨hg.1.comp ep,fun _ n s g x _ => hg.2 _ n s (p ∘ g) x rfl⟩,?_,?_⟩
  · intro x he
    exact ⟨P.oldEmb.injective ((eL x).trans (center (p x) he).1),(center (p x) he).2⟩
  · intro x y he
    have hxy := sides (p x) (full y) he
    exact ⟨R.oldEmb.injective ((eJ _).trans (hxy.1.trans
      ((congrArg Q.old (eL x).symm).trans (congrFun base _).symm))),
      fun t ht => R.oldEmb.injective ((eJ _).trans
        ((hxy.2 (full t) ht).trans (congrFun eb _).symm))⟩

theorem pullAttachment (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Pushout U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (eb : R.old ∘ S.block = Q.block)
    (block : R.block = Q.old ∘ P.block) (hb : framed U b)
    {K J : Set T.X} (ck : IsClosed K) (dis : Disjoint K J)
    (pk : range R.block ⊆ K) (pz : Q.old '' P.rounding.zone ⊆ K)
    (qj : range Q.block ⊆ J) (chart : ∀ p, Q.rounding.chart p ∈ J)
    (left : ∀ z, Q.old (P.old z) ∉ J → matchesAt (charts U.smooth) (charts B.smooth) S.old z)
    (reg : ∀ x, R.old x ∉ K → matchesAt (charts B.smooth) (charts T.smooth) R.old x) :
    ∃ A : Attachment U B b, A.toPushout = S ∧
      (∀ x, x ∈ A.rounding.zone ↔ R.old x ∈ Q.rounding.zone) ∧
      ∀ p, R.old (A.rounding.chart p) ∈ J := by
  have off := fun y (h : y ∈ J) => Set.disjoint_right.mp dis h
  obtain ⟨D,zone,track⟩ := pullRounding P Q S R base eb block pk pz (fun p => off _ (chart p)) reg
  refine ⟨⟨S,hb,D,?_,?_,?_⟩,rfl,zone,?_⟩
  · intro x hx hx'
    by_cases h : Q.old (P.old x) ∈ J
    · have eq : R.old (S.old x) = Q.old (P.old x) := congrFun base x
      have hp : P.old x ∉ P.rounding.zone := fun m => off _ h (pz ⟨_,m,rfl⟩)
      have ha : x ∉ range a := by
        rintro ⟨z,rfl⟩
        exact off _ h (pk ⟨wall z,(congrFun block _).trans
          (congrArg Q.old ((P.meet _ _).mpr ⟨z,rfl,rfl⟩).symm)⟩)
      have hq : Q.old (P.old x) ∉ Q.rounding.zone := by rw [← eq,← zone]; exact hx
      have hqb : P.old x ∉ range (P.old ∘ b) := by
        rintro ⟨z,hz⟩
        exact hx' ⟨z,P.oldEmb.injective hz⟩
      intro n s f y hy
      refine (P.original x hp ha n s f y hy).trans
        ((Q.original _ hq hqb n s (P.old ∘ f) y (congrArg P.old hy)).trans ?_)
      have goal := reg _ (eq.symm ▸ off _ h) n s (S.old ∘ f) y (congrArg S.old hy)
      rw [← Function.comp_assoc,base] at goal
      exact goal.symm
    · exact left x h
  · intro p hp hw
    have eq : R.old (S.block p) = Q.block p := congrFun eb p
    have hq : Q.block p ∉ Q.rounding.zone := by rw [← eq,← zone]; exact hp
    intro n s f y hy
    have goal := reg (S.block p) (eq.symm ▸ off _ (qj (mem_range_self p))) n s
      (S.block ∘ f) y (congrArg S.block hy)
    rw [← Function.comp_assoc,eb] at goal
    exact (Q.added p hq hw n s f y hy).trans goal.symm
  · intro z hz
    apply pullSigned P Q S R base eb block ck pk pz reg z
    · rw [← show R.old (S.old (b z)) = Q.old (P.old (b z)) from congrFun base _,← zone]
      exact hz
    · exact off _ (qj ⟨wall z,((Q.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩)
  · intro p
    obtain ⟨v,hv⟩ := track p
    exact hv ▸ chart v

/-- Reorder the two marked attachments when their block and rounding
neighborhoods are separated. No new body is needed at the final stage. -/
theorem separatedSquare [CompactSpace U.X] [Nonempty U.X]
    (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b)) (hb : framed U b)
    {K J : Set T.X} (ck : IsClosed K) (cj : IsClosed J) (dis : Disjoint K J)
    (pk : range (Q.old ∘ P.block) ⊆ K) (qj : range Q.block ⊆ J)
    (pc : ∀ p, Q.old (P.rounding.chart p) ∈ K) (qc : ∀ p, Q.rounding.chart p ∈ J) :
    ∃ (B : Body.{u} (d+1)) (S : Attachment U B b) (R : Attachment B T (S.old ∘ a)),
      CompactSpace B.X ∧ R.old ∘ S.old = Q.old ∘ P.old ∧ R.old ∘ S.block = Q.block ∧
      R.block = Q.old ∘ P.block ∧ R.rounding.zone = Q.old '' P.rounding.zone ∧
      (∀ x, x ∈ S.rounding.zone ↔ R.old x ∈ Q.rounding.zone) ∧
      Disjoint (range (R.old ∘ S.block)) R.rounding.zone ∧
      (∀ p, R.old (S.rounding.chart p) ∈ J) := by
  have pz : Q.old '' P.rounding.zone ⊆ K := by
    rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
    exact pc p
  have qz : Q.rounding.zone ⊆ J := by
    rintro _ ⟨p,_,rfl⟩
    exact qc p
  obtain ⟨B,S,R,cb,base,eb,block,l,t⟩ := intermediateBody P Q ck cj dis pk qj pz qz
  obtain ⟨A,eq,zone,track⟩ := pullAttachment P Q S R base eb block hb ck dis
    (block.symm ▸ pk) pz qj qc l t
  subst S
  have wallJ (z) : Q.old (P.old (b z)) ∈ J :=
    qj ⟨wall z,((Q.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩
  have wallK (z) : Q.old (P.old (a z)) ∈ K :=
    pk ⟨wall z,congrArg Q.old ((P.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩
  have left (x) (hx : Q.old (P.old x) ∉ J) : x ∉ range b ∧ A.old x ∉ A.rounding.zone := by
    refine ⟨?_,fun h => hx (qz ?_)⟩
    · rintro ⟨z,rfl⟩
      exact hx (wallJ z)
    · exact (show R.old (A.old x) = Q.old (P.old x) from congrFun base _) ▸ (zone _).mp h
  have right (x) (hx : Q.old x ∉ J) :
      x ∉ range (P.old ∘ b) ∧ Q.old x ∉ Q.rounding.zone := by
    refine ⟨?_,fun h => hx (qz h)⟩
    rintro ⟨z,rfl⟩
    exact hx (wallJ z)
  have away (x) (hx : x ∈ K) := Set.disjoint_left.mp dis hx
  obtain ⟨D,ed,zd,_⟩ := swapAttachment P Q A R base eb block
    (fun p => left _ (by rw [P.rounding.oldChart]; exact away _ (pc _)))
    (fun p => right _ (away _ (pc _)))
    (fun z => ((Q.oldEmb.continuous.comp P.oldEmb.continuous).continuousAt.eventually
      (cj.isOpen_compl.eventually_mem (away _ (wallK z)))).mono left)
    (fun z => (Q.oldEmb.continuous.continuousAt.eventually
      (cj.isOpen_compl.eventually_mem (away _ (wallK z)))).mono right)
    (fun p h => away _ (pk (mem_range_self p)) (qz h)) (by
      intro x hx
      apply t
      apply Set.disjoint_right.mp dis
      rcases hx with h|h|⟨z,rfl⟩
      · exact qz ((zone _).mp h)
      · exact qz h
      · exact (show R.old (A.old (b z)) = Q.old (P.old (b z)) from congrFun base _).symm ▸ wallJ z)
  subst R
  refine ⟨B,A,D,cb,base,eb,block,zd,zone,?_,track⟩
  rw [eb,zd]
  exact dis.symm.mono qj pz

end Intermediate

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology Filter
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {f : W.X → Y.X} {ms : List (Mark L Y k q)}

theorem rimZone {a : Framing L k q} (S : Step F G a) (z : Rim k q) :
    S.glue.rounding.zone ∈ 𝓝 (S.glue.block (wall (rim z))) := by
  let C := S.glue.rounding
  have hr := C.pos.trans C.small
  have sq {r : ℝ} (h : 0 < r) : ((0,0) : Plane) ∈ square r := by simp [square,h]
  let p : Rim k q × quadrant C.radius := (z,⟨(0,0),sq hr,le_rfl,le_rfl⟩)
  let t : angle C.radius := ⟨(0,0),sq hr,.inl le_rfl⟩
  have e : S.glue.block (wall (rim z)) = C.chart (z,C.change t) :=
    (congrArg S.glue.block (C.center p rfl).symm).trans (C.blockChart p)
  rw [e]
  have op : IsOpen (square C.support) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  apply (C.product.1.isOpenMap _ (op.preimage
    (continuous_subtype_val.comp (C.change.symm.continuous.comp continuous_snd)))).mem_nhds
  refine ⟨(z,C.change t),?_,rfl⟩
  change (C.change.symm (C.change t)).val ∈ square C.support
  rw [Homeomorph.symm_apply_apply]
  exact sq C.pos

theorem newFaceNeighborhood {a : Framing L k q} (S : Step F G a) (w : Wall q k) :
    G.map ⁻¹' (S.glue.block '' freeFace k q ∪ S.glue.rounding.zone) ∈ 𝓝 (S.endMap.insert w) := by
  by_cases h : S.endMap.insert w ∈ range S.endMap.keep
  · obtain ⟨z,rfl⟩ := (insertedRim S.endMap w).mp h
    have hz : S.glue.rounding.zone ∈ 𝓝 (G.map (S.endMap.insert (rim z.swap))) := by
      rw [S.newEnd]; exact rimZone S z
    exact mem_of_superset ((faceEmbedding G).continuous.continuousAt.preimage_mem_nhds hz)
      (preimage_mono subset_union_right)
  have op : IsOpen (range S.endMap.keep)ᶜ := by
    rw [← S.endMap.quotientMap.isCoinducing.isOpen_preimage,isOpen_sum_iff]
    constructor
    · convert isOpen_empty using 1
      exact eq_empty_of_forall_notMem fun x hx => hx (mem_range_self x)
    · have eq : S.endMap.insert ⁻¹' range S.endMap.keep = {p | ‖p.2.val‖ = 1} := by
        ext p
        rw [mem_preimage,insertedRim]
        exact ⟨by rintro ⟨z,rfl⟩; exact z.1.property,fun hp => ⟨(⟨p.2.val,hp⟩,p.1),rfl⟩⟩
      change IsOpen (S.endMap.insert ⁻¹' range S.endMap.keep)ᶜ
      rw [eq]
      exact (isClosed_eq continuous_snd.subtype_val.norm continuous_const).isOpen_compl
  apply mem_of_superset (op.mem_nhds h)
  intro x hx
  obtain ⟨v,hv⟩ := S.endMap.quotientMap.surjective x
  cases v with
  | inl t => exact (hx ⟨t,hv⟩).elim
  | inr t => exact .inl ⟨free t,t.1.property,(S.newEnd t).symm.trans (congrArg G.map hv)⟩

theorem batchNeighborhood (b : Batch F k q G f ms) (m : Mark L Y k q) (hm : m ∈ ms)
    (x : M.X) (hx : G.map x ∈ m.2 '' freeFace k q) :
    G.map ⁻¹' (m.2 '' freeFace k q ∪ zone b m.1) ∈ 𝓝 x := by
  obtain ⟨p,hp,he⟩ := hx
  induction b with
  | start => simp at hm
  | @add X N H g ls prev Y M G a c step transport apart loc ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · have e : step.endMap.insert (freeParam p hp) = x :=
        faceInj G ((step.newEnd _).trans he)
      rw [← e]
      apply mem_of_superset (newFaceNeighborhood step _)
      intro y hy
      rcases hy with h|h
      · exact .inl h
      · exact .inr (.inr ⟨rfl,h⟩)
    obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hm
    obtain ⟨y,ey⟩ := freeSurvives prev m hmem p hp
    let e := oldOpen step.endMap
    have hy : y ∈ e.src := by
      rintro ⟨t,rfl⟩
      exact blockMissesFoot prev m hmem a (apart m hmem) t p
        ((congrFun transport t).symm.trans ey)
    let z : e.src := ⟨y,hy⟩
    have ez : e.map z = x :=
      faceInj G ((oldCoords step z).trans ((congrArg step.glue.old ey).trans he))
    have h := ih m hmem y ey.symm
    rw [← ez,← e.smooth.1.map_nhds_eq]
    apply mem_map.mpr
    apply mem_of_superset ((continuous_subtype_val.continuousAt (x := z)).preimage_mem_nhds h)
    intro t ht
    change G.map ((oldOpen step.endMap).map t) ∈ (step.glue.old ∘ m.2) '' freeFace k q ∪ zone (.add prev a c step transport apart loc) m.1
    rw [oldCoords step t]
    rcases ht with ⟨w,hw,ew⟩|h
    · exact .inl ⟨w,hw,congrArg step.glue.old ew⟩
    · exact .inr (.inl ⟨_,h,rfl⟩)

theorem faceNeighborhood (H : HandleLayer F G k q) (i : Index H) :
    faceSet H i ⊆ interior (faceSet H i ∪ collarSet H i) := by
  intro x hx
  exact mem_interior_iff_mem_nhds.mpr (batchNeighborhood H.handles _ (List.get_mem _ i) x hx)


/-- Shrink around every residual free face at the prescribed cut.
The closed neighborhoods remain in the patch and pull back inside
the original marked face together with its modified collar. -/
theorem localizedFaces {D N : Closed.{u} d} {Z : Body.{u} (d+1)} {J : Face Z D}
    {H : HandleLayer F G k q} {r : ℕ} {K : HandleLayer G J (k+1) r}
    (m : Matching H K) (i : Index H) (e : PatchMap M N)
    (src : e.src = (range (K.marks.get (m.partner i)).1.a)ᶜ) :
    ∃ U : {j : Index H // j ≠ i} → Set N.X,
      (∀ j, IsOpen (U j) ∧ (∀ x : e.src, x.val ∈ faceSet H j.val → e.map x ∈ U j) ∧
        closure (U j) ⊆ e.map '' {x | x.val ∈ faceSet H j.val ∪ collarSet H j.val}) ∧
      Pairwise (fun j l => Disjoint (closure (U j)) (closure (U l))) := by
  let := M.closed.1
  let := N.closed.1
  let := M.smooth.topologicalManifold.hausdorff
  let := N.smooth.topologicalManifold.hausdorff
  let I := {j : Index H // j ≠ i}
  let A (j : I) := e.map '' (Subtype.val ⁻¹' faceSet H j.val)
  have cl (j : I) : IsClosed (A j) := by
    have sub : faceSet H j.val ⊆ e.src := by
      rw [src]
      exact fun x hx hy => Set.disjoint_left.mp (m.apart i j.val j.property) hy (.inl hx)
    have cp : IsCompact (Subtype.val ⁻¹' faceSet H j.val : Set e.src) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_of_subset]
      · exact (closedFace H j.val).isCompact
      · exact fun x hx => ⟨⟨x,sub hx⟩,rfl⟩
    exact (cp.image e.smooth.1.continuous).isClosed
  have apart (j l : I) (h : j ≠ l) : Disjoint (A j) (A l) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    obtain rfl := e.smooth.1.injective eq
    obtain ⟨p,_,hp⟩ := hx
    obtain ⟨t,_,ht⟩ := hy
    exact Set.disjoint_left.mp (blocksDisjoint H j.val l.val (Subtype.val_injective.ne h))
      ⟨p,hp⟩ ⟨t,ht⟩
  have pass (j : I) : ∃ O, IsOpen O ∧ A j ⊆ O ∧ closure O ⊆
      (e.map '' {x | x.val ∈ faceSet H j.val ∪ collarSet H j.val}) ∩
        (⋂ l : I, ⋂ (_ : l ≠ j), (A l)ᶜ) := by
    let V := e.map '' (Subtype.val ⁻¹' interior (faceSet H j.val ∪ collarSet H j.val))
    have op : IsOpen V := e.smooth.1.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)
    have op' : IsOpen (⋂ l : I, ⋂ (_ : l ≠ j), (A l)ᶜ) :=
      isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ => (cl l).isOpen_compl
    obtain ⟨O,hO,s,c⟩ := normal_exists_closure_subset (cl j) (op.inter op') (by
      intro y hy
      refine ⟨image_mono (preimage_mono (faceNeighborhood H j.val)) hy,?_⟩
      exact mem_iInter.mpr fun l => mem_iInter.mpr fun h => Set.disjoint_left.mp (apart j l h.symm) hy)
    exact ⟨O,hO,s,c.trans (inter_subset_inter (image_mono (preimage_mono interior_subset)) Subset.rfl)⟩
  choose O op sub bound using pass
  have shrink (j : I) := normal_exists_closure_subset (cl j)
    ((op j).inter (isOpen_iInter_of_finite fun l : I =>
      isOpen_iInter_of_finite fun _ : l ≠ j => (isClosed_closure (s := O l)).isOpen_compl))
    (by
      intro x hx
      refine ⟨sub j hx,mem_iInter.mpr fun l => mem_iInter.mpr fun h => ?_⟩
      exact fun h' => mem_iInter₂.mp (bound l h').2 j h.symm hx)
  choose U hu su bu using shrink
  refine ⟨U,fun j => ⟨hu j,fun x hx => su j ⟨x,hx,rfl⟩,
    fun x hx => (bound j (subset_closure (bu j hx).1)).1⟩,?_⟩
  exact fun j l h => Set.disjoint_left.mpr fun x hx hy =>
    mem_iInter₂.mp (bu j hx).2 l h.symm (subset_closure (bu l hy).1)

/-- The chosen neighborhoods accommodate every residual block parameter.
To prove the required zone condition it suffices to keep each new collar
inside the corresponding closed neighborhood. -/
theorem residualNeighborhoods {D N : Closed.{u} d} {Z : Body.{u} (d+1)} {J : Face Z D}
    {H : HandleLayer F G k q} {r : ℕ} {K : HandleLayer G J (k+1) r}
    (m : Matching H K) (i : Index H) (e : PatchMap M N)
    (src : e.src = (range (K.marks.get (m.partner i)).1.a)ᶜ) :
    ∃ U : {j : Index H // j ≠ i} → Set N.X,
      (∀ j, IsOpen (U j) ∧
        (∀ z ∈ freeFace k q, ∃ x : e.src, H.outgoing.map x.val = (H.marks.get j.val).2 z ∧
          e.map x ∈ U j) ∧
        (∀ x : e.src, e.map x ∈ closure (U j) →
          x.val ∈ faceSet H j.val ∪ collarSet H j.val)) ∧
      Pairwise (fun j l => Disjoint (closure (U j)) (closure (U l))) := by
  obtain ⟨U,hU,dis⟩ := localizedFaces m i e src
  refine ⟨U,fun j => ⟨(hU j).1,?_,?_⟩,dis⟩
  · intro z hz
    obtain ⟨y,hy⟩ := freeSurvives H.handles _ (List.get_mem _ j.val) z hz
    have hf : y ∈ faceSet H j.val := ⟨z,hz,hy.symm⟩
    have h : y ∈ e.src := by
      rw [src]
      exact fun h => Set.disjoint_left.mp (m.apart i j.val j.property) h (.inl hf)
    exact ⟨⟨y,h⟩,hy,(hU j).2.1 _ hf⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := (hU j).2.2 hx
    obtain rfl := e.smooth.1.injective he
    exact hy

/-- Localize the actual signed product coordinates of an arbitrary marked
step and transport them through the given open cut patch. The negative
side is precisely the original free face in these coordinates. -/
theorem markedBand {N : Closed.{u} d} (H : HandleLayer F G k q)
    (i : Index H) (e : PatchMap M N) (U : Set N.X) (op : IsOpen U)
    (inside : faceSet H i ⊆ e.src) (sub : ∀ x : e.src, x.val ∈ faceSet H i → e.map x ∈ U) :
    ∃ (w : ℝ) (j : SeamStrip k q w → e.src), 0 < w ∧
      openProduct (seamTest k q w) (charts N.smooth) (e.map ∘ j) ∧
      range (e.map ∘ j) ⊆ U ∧
      (∀ p, p.2.val = 0 → H.outgoing.map (j p).val = (H.marks.get i).2 (wall (rim p.1))) ∧
      (∀ p, (j p).val ∈ faceSet H i ↔ p.2.val ≤ 0) := by
  obtain ⟨A,l,hl,hb,_,_,ran⟩ := markedPatch H i
  let V := Subtype.val '' (e.map ⁻¹' U)
  have vo : IsOpen V := e.op.isOpenEmbedding_subtypeVal.isOpenMap _ (op.preimage e.smooth.1.continuous)
  let O := l '' (Subtype.val ⁻¹' V)
  have oo : IsOpen O := hl.1.isOpenMap _ (vo.preimage continuous_subtype_val)
  have insert (x : patch H i) (t) :
      H.outgoing.map x.val = (H.marks.get i).2 (free t) ↔ l x = A.step.endMap.insert t := by
    rw [hb,← A.step.newEnd,(faceInj A.after).eq_iff]
  have so : range A.step.endMap.insert ⊆ O := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨x,hx⟩ := ran (mem_range_self t)
    have hf : x.val ∈ faceSet H i := ⟨free t,t.1.property,((insert x t).mpr hx).symm⟩
    exact ⟨x,⟨⟨_,inside hf⟩,sub _ hf,rfl⟩,hx⟩
  obtain ⟨w,g,hw,hg,rg,center,sides⟩ := shortSeam A.step.endMap O oo so
  obtain ⟨f,hf,ef⟩ := liftProduct hl.1.isEmbedding hg
    (fun p => image_subset_range _ _ (rg (mem_range_self p))) (fun _ y _ => hl.2 y)
  have hv (p) : (f p).val ∈ V := by
    obtain ⟨x,hx,ex⟩ := rg (mem_range_self p)
    rwa [← hl.1.injective (ex.trans (ef p).symm)]
  have he (p) : ∃ z : e.src, e.map z ∈ U ∧ z.val = (f p).val := hv p
  choose j hj ej using he
  have eq : (Subtype.val ∘ j) = Subtype.val ∘ f := funext ej
  have oj : IsOpenEmbedding j := (e.op.isOpenEmbedding_subtypeVal.of_comp_iff j).mp
    (eq.symm ▸ (openPatch H i).isOpenEmbedding_subtypeVal.comp hf.1)
  refine ⟨w,j,hw,⟨e.smooth.1.comp oj,?_⟩,?_,?_,?_⟩
  · intro y n s u x hx
    refine Iff.trans ?_ (e.smooth.2 _ n s (j ∘ u) x rfl)
    change seamTest k q w s u x ↔ charts M.smooth s (Subtype.val ∘ j ∘ u) x
    rw [← Function.comp_assoc,eq,Function.comp_assoc]
    exact hf.2 _ n s u x hx
  · rintro _ ⟨p,rfl⟩
    exact hj p
  · intro p hp
    rw [ej]
    exact (insert _ _).mpr ((ef p).trans (center p hp))
  · intro p
    rw [ej,← (sides p).2,← ef]
    constructor
    · rintro ⟨z,hz,ez⟩
      exact ⟨freeParam z hz,((insert _ _).mp ez.symm).symm⟩
    · rintro ⟨t,ht⟩
      exact ⟨free t,t.1.property,((insert _ _).mpr ht.symm).symm⟩

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology Filter SmoothManifolds
universe u
variable {d k q : ℕ} {L M A B : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {f : W.X → Y.X} {ms : List (Mark L Y k q)}

/-- Regular points of a marked inclusion of bodies, with a neighborhood
on which both directions of the smooth plot test hold. -/
def regularPart (W Y : Body.{u} (d+1)) (f : W.X → Y.X) : Set W.X :=
  {x | range f ∈ 𝓝 (f x) ∧ matchesAt (charts W.smooth) (charts Y.smooth) f x}

def RegularNear (W Y : Body.{u} (d+1)) (f : W.X → Y.X) (x : W.X) :=
  IsEmbedding f ∧ regularPart W Y f ∈ 𝓝 x

theorem regularProduct {T : Type*} [TopologicalSpace T] {p : Plots T} {j : T → W.X}
    (hf : IsEmbedding f) (hj : openProduct p (charts W.smooth) j)
    (reg : ∀ z, j z ∈ regularPart W Y f) :
    openProduct p (charts Y.smooth) (f ∘ j) := by
  refine ⟨⟨hf.comp hj.1.isEmbedding,?_⟩,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,rfl⟩
    rw [Function.comp_apply,← hf.map_nhds_of_mem _ (reg z).1,range_comp]
    exact image_mem_map (hj.1.isOpen_range.mem_nhds (mem_range_self z))
  · intro z n s g x hx
    exact (hj.2 z n s g x hx).trans ((reg z).2 _ _ _ x (congrArg j hx))

theorem regularBoundary {x : W.X} (h : RegularNear W Y f x) :
    f x ∈ boundary Y.smooth ↔ x ∈ boundary W.smooth := by
  obtain ⟨O,sub,op,hx⟩ := mem_nhds_iff.mp h.2
  let p : Plots O := fun s g t => charts W.smooth s (Subtype.val ∘ g) t
  have j : openProduct p (charts W.smooth) Subtype.val :=
    ⟨op.isOpenEmbedding_subtypeVal,fun _ _ _ _ _ _ => Iff.rfl⟩
  exact sameBoundary (regularProduct h.1 j (fun z => sub z.property)) j ⟨x,hx⟩

theorem regularComp {x : W.X} {g : Y.X → Z.X}
    (h : RegularNear W Y f x) (t : RegularNear Y Z g (f x)) :
    RegularNear W Z (g ∘ f) x := by
  refine ⟨t.1.comp h.1,?_⟩
  filter_upwards [h.2,h.1.continuous.continuousAt.preimage_mem_nhds t.2] with y hy ht
  change f y ∈ regularPart Y Z g at ht
  refine ⟨?_,fun n s p u hu => (hy.2 n s p u hu).trans (ht.2 n s (f ∘ p) u (congrArg f hu))⟩
  rw [Function.comp_apply,← t.1.map_nhds_of_mem _ ht.1,range_comp]
  exact image_mem_map hy.1

theorem regularDiffeo (h : IsDiffeomorphism W.smooth Y.smooth f) (x : W.X) :
    RegularNear W Y f x := by
  obtain ⟨hs,g,hg,hl,hu⟩ := h
  let e : W.X ≃ₜ Y.X := {
    toFun := f
    invFun := g
    left_inv := hl
    right_inv := hu
    continuous_toFun := continuous_iff_continuousAt.mpr fun z => (hs z).1
    continuous_invFun := continuous_iff_continuousAt.mpr fun z => (hg z).1 }
  refine ⟨e.isEmbedding,Eventually.of_forall fun z => ⟨?_,?_⟩⟩
  · rw [hu.surjective.range_eq]; exact univ_mem
  intro n s p y hy
  refine ⟨fun h => smoothPlot (A := W) (B := Y) hs h, fun h => ?_⟩
  have hh := smoothPlot (A := Y) (B := W) hg h
  rwa [← Function.comp_assoc,hl.id,Function.id_comp] at hh

/-- Every old boundary point in the left rounding chart belongs to the
outgoing components. Move vertically to the marked rim at fixed parameter. -/
theorem leftBoundary {a : Framing L k q} (S : Step F G a)
    (p : Rim k q × leftHalf S.glue.rounding.radius)
    (hp : S.glue.rounding.left p ∈ boundary W.smooth) :
    S.glue.rounding.left p ∈ range F.map := by
  let R := S.glue.rounding
  have hr := R.pos.trans R.small
  let I := Ioo (-R.radius) R.radius
  let y : I := ⟨0,neg_lt_zero.mpr hr,hr⟩
  let v : I → Rim k q × leftHalf R.radius := fun t =>
    (p.1,⟨(0,t.val),⟨by simpa using hr,abs_lt.mpr t.property⟩,le_rfl⟩)
  let g : I → boundary W.smooth := fun t => ⟨R.left (v t),(R.leftFace _).mpr rfl⟩
  have cv : Continuous v := continuous_const.prodMk
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)
  have cg : Continuous g := (R.leftProduct.1.continuous.comp cv).subtype_mk _
  let z : Rim k q × quadrant R.radius := (p.1,⟨(0,0),by simp [square,hr],le_rfl,le_rfl⟩)
  have same : S.glue.old (R.left (v y)) = S.glue.block (R.right z) :=
    (R.oldChart _).trans (R.blockChart z).symm
  obtain ⟨w,hw,_⟩ := (S.glue.meet _ _).mp same
  have hit : y ∈ g ⁻¹' range F.incl := ⟨a.a w,Subtype.ext hw⟩
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have all := (F.components.preimage cg).eq_univ ⟨y,hit⟩
  let t : I := ⟨p.2.val.2,abs_lt.mp p.2.property.1.2⟩
  obtain ⟨l,hl⟩ := (show t ∈ g ⁻¹' range F.incl by rw [all]; exact mem_univ t)
  have eq : v t = p := Prod.ext rfl (Subtype.ext (Prod.ext ((R.leftFace p).mp hp).symm rfl))
  exact ⟨l,(congrArg Subtype.val hl).trans (congrArg R.left eq)⟩

theorem regularStep {a : Framing L k q} (S : Step F G a)
    {x : W.X} (hx : x ∈ boundary W.smooth) (away : x ∉ range F.map) :
    RegularNear W Y S.glue.old x ∧ S.glue.old x ∉ range G.map := by
  let R := S.glue.rounding
  let := W.smooth.topologicalManifold.hausdorff
  let := compactSphere k
  let := compactSphere q
  let := diskCompact q
  let T := Icc (0:ℝ) R.support ×ˢ Icc (-R.support) R.support
  have cp : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have sub : T ⊆ leftHalf R.radius := by
    intro y hy
    exact ⟨⟨by rw [abs_of_nonneg hy.1.1]; exact hy.1.2.trans_lt R.small,
      (abs_le.mpr hy.2).trans_lt R.small⟩,hy.1.1⟩
  let v : Rim k q × T → Rim k q × leftHalf R.radius :=
    fun p => (p.1,⟨p.2.val,sub p.2.property⟩)
  have cv : Continuous v :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have cl := (isCompact_range (R.leftProduct.1.continuous.comp cv)).isClosed
  have miss : x ∉ range (R.left ∘ v) := by
    rintro ⟨p,rfl⟩
    exact away (leftBoundary S _ hx)
  have cf := (isCompact_range ((faceEmbedding F).continuous.comp a.emb.continuous)).isClosed
  have ax : x ∉ range (F.map ∘ a.a) := fun h => away (range_comp_subset_range _ _ h)
  refine ⟨⟨S.glue.oldEmb,?_⟩,?_⟩
  · filter_upwards [cl.isOpen_compl.mem_nhds miss,cf.isOpen_compl.mem_nhds ax] with y hy ha
    refine ⟨oldNeighborhood S.glue.toPushout y ha, S.glue.original y ?_ ha⟩
    rintro ⟨⟨z,w⟩,hw,eq⟩
    let p := R.change.symm w
    have ew : R.change p = w := R.change.apply_symm_apply _
    have hs : p.val ∈ square R.support := hw
    by_cases h : 0 ≤ p.val.1
    · let t : T := ⟨p.val,⟨h,(le_abs_self _).trans hs.1.le⟩,abs_le.mp hs.2.le⟩
      apply hy
      refine ⟨(z,t),S.glue.oldEmb.injective ?_⟩
      exact (R.oldChart (v (z,t))).trans ((congrArg (fun u => R.chart (z,u)) ew).trans eq)
    · let t : quadrant R.radius :=
        ⟨p.val,p.property.1,le_of_not_ge h,p.property.2.resolve_left h⟩
      have he : S.glue.block (R.right (z,t)) = S.glue.old y :=
        (R.blockChart (z,t)).trans ((congrArg (fun u => R.chart (z,u)) ew).trans eq)
      obtain ⟨u,hu,_⟩ := (S.glue.meet _ _).mp he.symm
      exact ha ⟨u,hu⟩
  · rintro ⟨y,hy⟩
    obtain ⟨p,rfl⟩ := S.endMap.quotientMap.surjective y
    cases p with
    | inl t => exact away ⟨_,S.glue.oldEmb.injective ((S.oldEnd t).symm.trans hy)⟩
    | inr t =>
      obtain ⟨u,hu,_⟩ := (S.glue.meet _ _).mp (hy.symm.trans (S.newEnd t))
      exact ax ⟨u,hu⟩

theorem regularBatch (b : Batch F k q G f ms) {x : W.X}
    (hx : x ∈ boundary W.smooth) (away : x ∉ range F.map) :
    RegularNear W Y f x ∧ f x ∉ range G.map := by
  induction b with
  | start G f hf hr =>
    rw [hr]
    have h := regularDiffeo (W := W) (Y := _) hf x
    exact ⟨h,by rintro ⟨z,hz⟩; exact away ⟨z,h.1.injective hz⟩⟩
  | add prev a c step _ _ _ ih =>
    obtain ⟨h,t⟩ := regularStep step ((regularBoundary ih.1).mpr hx) ih.2
    exact ⟨regularComp ih.1 h,t⟩

theorem regularExtension {G : Face Y L} (e : Extension F G f)
    {x : W.X} (away : x ∉ range F.map) : RegularNear W Y f x := by
  cases e with
  | skip =>
    exact ⟨IsEmbedding.id,Eventually.of_forall fun y =>
      ⟨by rw [range_id]; exact univ_mem,fun _ _ _ _ _ => Iff.rfl⟩⟩
  | @strip Y G s bottom top =>
    let := L.closed.1
    let := Y.smooth.topologicalManifold.hausdorff
    have emb := s.oldEmb
    have he : IsEmbedding s.old := by
      obtain ⟨i,hi⟩ := emb.2.2.2
      rw [show s.old = Subtype.val ∘ i from funext fun z => (hi z).symm]
      exact IsEmbedding.subtypeVal.comp i.isEmbedding
    have h : s.old x ∉ range s.strip := by
      rintro ⟨⟨y,t⟩,eq⟩
      obtain rfl : t = 0 := (s.meet (y,t)).mp ⟨x,eq.symm⟩
      exact away ⟨y, (bottom y).symm.trans (he.injective ((s.bottom y).symm.trans eq))⟩
    have op := (isCompact_range s.stripEmb.continuous).isClosed.isOpen_compl
    refine ⟨he,?_⟩
    filter_upwards [he.continuous.continuousAt.preimage_mem_nhds (op.mem_nhds h)] with y hy
    refine ⟨mem_of_superset (op.mem_nhds hy) ?_,?_⟩
    · intro z hz
      exact Or.resolve_left (show z ∈ range s.strip ∪ range s.old by rw [s.cover]; trivial) hz
    intro n t p z hz
    constructor
    · exact smoothPlot (A := W) (B := Y) emb.1
    intro h
    have cp : ContinuousAt p z := he.isInducing.continuousAt_iff.mpr h.1
    refine ⟨cp,?_⟩
    intro a ha hx'
    obtain ⟨b,hb,hy⟩ := Y.smooth.smoothStructure.property.1.1 (s.old (p z))
    have r := TransversePreimage.immersion_coordinate_retraction _ _ _ emb.1 (p z)
      (emb.2.2.1 (p z)) a b ha hb hx' hy
    exact LocalCoordinateExtension.comp (LocalCoordinateExtension.precomp r cp rfl)
      (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (b (s.old (p y))).val) z
        from h.2 b hb hy)

theorem separateEnds (C : Cobordism A B) (a : A.X) :
    C.incoming.map a ∉ range C.outgoing.map := by
  rintro ⟨b,hb⟩
  exact Set.disjoint_left.mp C.separate (mem_range_self a) ⟨b,Subtype.ext hb⟩

theorem regularLayer {C : Cobordism A L} (H : HandleLayer C.outgoing G k q) (a : A.X) :
    RegularNear C.W Y H.old (C.incoming.map a) := by
  obtain ⟨r,t⟩ := regularBatch H.handles (C.incoming.incl a).property (separateEnds C a)
  exact regularComp r (regularExtension H.extension t)

theorem cylinderCollar {C : Cobordism A L} (c : Cylinder C) :
    ∃ b : Collar A.smooth C.W C.incoming.map, b.width = 1 ∧
      ∀ a (s : Ico (0:ℝ) b.width) (t : unitInterval), s.val = t.val →
        b.j (a,s) = c.j (a,t) := by
  let i : Ico (0:ℝ) 1 → unitInterval := fun s => ⟨s.val,s.property.1,s.property.2.le⟩
  have ei : IsOpenEmbedding i := by
    have h : range i = Subtype.val ⁻¹' Iio (1:ℝ) := by
      ext t
      constructor
      · rintro ⟨s,rfl⟩
        exact s.property.2
      · intro ht
        exact ⟨⟨_,t.property.1,ht⟩,rfl⟩
    exact ⟨IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal,
      h.symm ▸ isOpen_Iio.preimage continuous_subtype_val⟩
  let v := Prod.map (id : A.X → A.X) i
  have prod : openProduct (pair (charts A.smooth) (ambient Subtype.val))
      (charts C.W.smooth) (c.j ∘ v) :=
    ⟨c.product.1.1.comp (IsOpenEmbedding.id.prodMap ei),
      fun z n s p y hy => c.product.1.2 _ n s (v ∘ p) y rfl⟩
  have inward (p : A.X × Ico (0:ℝ) 1) :
      c.j (v p) ∈ boundary C.W.smooth ↔ p.2.val = 0 := by
    constructor
    · intro hp
      have h : (⟨_,hp⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
        by rw [C.cover]; trivial
      rcases h with ⟨a,ha⟩|⟨b,hb⟩
      · have he := c.product.1.1.injective ((c.base a).trans (congrArg Subtype.val ha))
        exact (congrArg (fun z : A.X × unitInterval => z.2.val) he).symm
      · obtain ⟨a,ha⟩ := (show C.outgoing.map b ∈ range (fun x => c.j (x,1)) by
          rw [c.top]; exact mem_range_self _)
        have he := c.product.1.1.injective (ha.trans (congrArg Subtype.val hb))
        exact (ne_of_lt p.2.property.2 (congrArg (fun z : A.X × unitInterval => z.2.val) he).symm).elim
    · intro hp
      rw [show v p = (p.1,0) from Prod.ext rfl (Subtype.ext hp),c.base]
      exact (C.incoming.incl p.1).property
  exact ⟨⟨1,one_pos,c.j ∘ v,c.base,inward,prod⟩,rfl,
    fun a s t h => congrArg (fun y => c.j (a,y)) (Subtype.ext h)⟩

theorem carryCollar {C : Cobordism A L} {D : Cobordism A M}
    (c : Collar A.smooth C.W C.incoming.map) (g : C.W.X → D.W.X)
    (base : g ∘ C.incoming.map = D.incoming.map)
    (reg : ∀ a, RegularNear C.W D.W g (C.incoming.map a)) :
    ∃ b : Collar A.smooth D.W D.incoming.map, b.width ≤ c.width ∧
      ∀ a (s : Ico (0:ℝ) c.width) (t : Ico (0:ℝ) b.width), s.val = t.val →
        g (c.j (a,s)) = b.j (a,t) := by
  let := A.closed.1
  let z : Ico (0:ℝ) c.width := ⟨0,le_rfl,c.pos⟩
  have sub : (univ : Set A.X) ×ˢ {z} ⊆ c.j ⁻¹' interior (regularPart C.W D.W g) := by
    rintro ⟨a,s⟩ ⟨_,hs⟩
    obtain rfl : s = z := hs
    exact mem_interior_iff_mem_nhds.mpr (by rw [show c.j (a,z) = _ from c.base a]; exact (reg a).2)
  obtain ⟨U,V,_,op,hU,hV,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (isOpen_interior.preimage c.product.1.continuous) sub
  obtain ⟨r,hr,hit⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (hV (mem_singleton z)))
  let w := min r c.width
  let i : Ico (0:ℝ) w → Ico (0:ℝ) c.width :=
    fun s => ⟨s.val,s.property.1,s.property.2.trans_le (min_le_right _ _)⟩
  let v := Prod.map (id : A.X → A.X) i
  have small (p : A.X × Ico (0:ℝ) w) : c.j (v p) ∈ regularPart C.W D.W g := by
    apply interior_subset
    apply h
    refine ⟨hU (mem_univ _),hit ?_⟩
    change dist p.2.val 0 < r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg p.2.property.1]
    exact p.2.property.2.trans_le (min_le_left _ _)
  have cp : openProduct (pair (charts A.smooth) (ambient Subtype.val))
      (charts C.W.smooth) (c.j ∘ v) :=
    ⟨c.product.1.comp (IsOpenEmbedding.id.prodMap (heightInclusion (min_le_right r c.width))),
      fun _ n s p x _ => c.product.2 _ n s (v ∘ p) x rfl⟩
  have gp : openProduct (pair (charts A.smooth) (ambient Subtype.val))
      (charts D.W.smooth) (g ∘ c.j ∘ v) := by
    rcases isEmpty_or_nonempty A.X with he|⟨a⟩
    · exact ⟨IsOpenEmbedding.of_isEmpty _,fun p => isEmptyElim p.1⟩
    exact regularProduct (reg (Classical.choice a)).1 cp small
  refine ⟨⟨w,lt_min hr c.pos,g ∘ c.j ∘ v,fun a =>
    (congrArg g (c.base a)).trans (congrFun base a),fun p =>
    (sameBoundary gp cp p).trans (c.inward (v p)),gp⟩,min_le_right _ _,?_⟩
  intro a s t ht
  exact congrArg (fun y => g (c.j (a,y))) (show s = i t from Subtype.ext ht)

/-- Construct the incoming germ directly from the cylinder and the two
layers. The outgoing collar is independent of these choices. -/
theorem pairCollars {I : Cobordism A L} {T : Cobordism A M} {D : Cobordism A B}
    (c : Cylinder I) (H : HandleLayer I.outgoing T.outgoing k (d+1-k))
    (K : HandleLayer T.outgoing D.outgoing (k+1) (d-k))
    (h : H.old ∘ I.incoming.map = T.incoming.map)
    (t : K.old ∘ T.incoming.map = D.incoming.map) :
    ∃ b : Collar A.smooth D.W D.incoming.map, ∃ r δ : ℝ,
      0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < b.width ∧
      ∀ a (u : unitInterval) (s : Ico (0:ℝ) b.width), u.val ≤ δ →
        s.val = r * u.val → K.old (H.old (c.j (a,u))) = b.j (a,s) := by
  obtain ⟨a,ha,ea⟩ := cylinderCollar c
  obtain ⟨b,hb,eb⟩ := carryCollar (C := I) (D := T) a H.old h (regularLayer H)
  obtain ⟨p,hp,ep⟩ := carryCollar (C := T) (D := D) b K.old t (regularLayer K)
  have lt := half_lt_self p.pos
  refine ⟨p,1,p.width / 2,one_pos,half_pos p.pos,
    lt.le.trans (hp.trans (hb.trans ha.le)),by rw [one_mul]; exact lt,?_⟩
  intro x u s hu hs
  rw [one_mul] at hs
  let v : Ico (0:ℝ) b.width := ⟨_,s.property.1,s.property.2.trans_le hp⟩
  let w : Ico (0:ℝ) a.width := ⟨_,v.property.1,v.property.2.trans_le hb⟩
  rw [← ea x w u hs,eb x w v rfl,ep x v s rfl]

theorem compareIncoming {D : Cobordism A M}
    (c b : Collar A.smooth D.W D.incoming.map) :
    ∃ (g : D.W.X → D.W.X) (δ : ℝ), IsDiffeomorphism D.W.smooth D.W.smooth g ∧
      g ∘ D.incoming.map = D.incoming.map ∧ g ∘ D.outgoing.map = D.outgoing.map ∧
      0 < δ ∧ ∀ a (s : Ico (0:ℝ) c.width) (t : Ico (0:ℝ) b.width),
        s.val = t.val → s.val < δ → g (c.j (a,s)) = b.j (a,t) := by
  let := A.closed.1
  let := M.closed.1
  let := D.W.smooth.topologicalManifold.hausdorff
  have op := (isCompact_range (faceEmbedding D.outgoing).continuous).isClosed.isOpen_compl
  obtain ⟨g,r,hg,supp,eq,hr,_,_,e⟩ := CollarComparison.compareCollars c b univ isCompact_univ
    _ op (by rintro _ ⟨x,_,rfl⟩; exact separateEnds D x)
  refine ⟨g,r,hg,funext fun a => eq ⟨a,mem_univ _,rfl⟩,?_,hr,fun x => e x (mem_univ x)⟩
  funext x
  by_contra h
  exact supp (subset_closure h) (mem_range_self x)

theorem pullCollar {C : Cobordism A L} {D : Cobordism A M}
    (c : Collar A.smooth D.W D.incoming.map) (g : C.W.X → D.W.X)
    (base : g ∘ C.incoming.map = D.incoming.map)
    (reg : ∀ a, RegularNear C.W D.W g (C.incoming.map a)) :
    ∃ b : Collar A.smooth C.W C.incoming.map, b.width ≤ c.width ∧
      ∀ a (s : Ico (0:ℝ) b.width) (t : Ico (0:ℝ) c.width), s.val = t.val →
        g (b.j (a,s)) = c.j (a,t) := by
  rcases isEmpty_or_nonempty A.X with he|ha
  · exact ⟨⟨c.width,c.pos,fun z => isEmptyElim z.1,fun x => isEmptyElim x,
      fun z => isEmptyElim z.1,IsOpenEmbedding.of_isEmpty _,fun z => isEmptyElim z.1⟩,
      le_rfl,fun x => isEmptyElim x⟩
  let := A.closed.1
  have hg := (reg (Classical.choice ha)).1
  let z : Ico (0:ℝ) c.width := ⟨0,le_rfl,c.pos⟩
  let R := regularPart C.W D.W g
  have sub : (univ : Set A.X) ×ˢ {z} ⊆ c.j ⁻¹' interior (g '' R) := by
    rintro ⟨a,s⟩ ⟨_,hs⟩
    obtain rfl : s = z := hs
    rw [mem_preimage,show c.j (a,z) = _ from c.base a,← congrFun base a,mem_interior_iff_mem_nhds]
    have h : R ∈ 𝓝 (C.incoming.map a) := (reg a).2
    rw [Function.comp_apply,← hg.map_nhds_of_mem _ (mem_of_mem_nhds h).1]
    exact image_mem_map h
  obtain ⟨U,V,_,op,hU,hV,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (isOpen_interior.preimage c.product.1.continuous) sub
  obtain ⟨r,hr,hit⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (hV (mem_singleton z)))
  let w := min r c.width
  let i : Ico (0:ℝ) w → Ico (0:ℝ) c.width :=
    fun s => ⟨s.val,s.property.1,s.property.2.trans_le (min_le_right _ _)⟩
  let v := Prod.map (id : A.X → A.X) i
  have small (p : A.X × Ico (0:ℝ) w) : c.j (v p) ∈ g '' R := by
    apply interior_subset
    apply h
    refine ⟨hU (mem_univ _),hit ?_⟩
    change dist p.2.val 0 < r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg p.2.property.1]
    exact p.2.property.2.trans_le (min_le_left _ _)
  have cp : openProduct (pair (charts A.smooth) (ambient Subtype.val))
      (charts D.W.smooth) (c.j ∘ v) :=
    ⟨c.product.1.comp (IsOpenEmbedding.id.prodMap (heightInclusion (min_le_right r c.width))),
      fun _ n s p x _ => c.product.2 _ n s (v ∘ p) x rfl⟩
  obtain ⟨j,hj,ej⟩ := liftProduct (q := charts C.W.smooth) hg cp
    (fun p => image_subset_range _ _ (small p)) (by
      intro p y hy
      obtain ⟨x,hx,ex⟩ := small p
      obtain rfl := hg.injective (ex.trans hy.symm)
      exact hx.2)
  refine ⟨⟨w,lt_min hr c.pos,j,?_,fun p =>
    (sameBoundary hj cp p).trans (c.inward (v p)),hj⟩,min_le_right _ _,?_⟩
  · intro a
    exact hg.injective ((ej _).trans ((c.base a).trans (congrFun base a).symm))
  · intro a s t ht
    exact (ej (a,s)).trans (congrArg (fun y => c.j (a,y)) (show i s = t from Subtype.ext ht))

theorem rebaseBatch (b : Batch F k q G f ms) (g : W.X → W.X)
    (hg : IsDiffeomorphism W.smooth W.smooth g) (fixed : g ∘ F.map = F.map) :
    ∃ b' : Batch F k q G (f ∘ g) ms, ∀ a, zone b' a = zone b a := by
  induction b with
  | @start Y M G f hf hr =>
    have h : IsDiffeomorphism W.smooth Y.smooth (f ∘ g) := by
      obtain ⟨hs,l,hl,il,li⟩ := hf
      obtain ⟨ht,r,hr,ir,ri⟩ := hg
      have a := W.smooth.smoothStructure.property.1.1
      exact ⟨manifoldContDiff_comp _ _ _ _ a g f ht hs,r ∘ l,
        manifoldContDiff_comp _ _ _ _ a l r hl hr,
        fun x => (congrArg r (il (g x))).trans (ir x),
        fun y => (congrArg f (ri (l y))).trans (li y)⟩
    exact ⟨.start G _ h (by rw [Function.comp_assoc,fixed,hr]),fun _ => rfl⟩
  | @add X N H f ms prev Y M G a c step transport apart loc ih =>
    obtain ⟨p,hp⟩ := ih
    have eq : H.map ∘ c.a = (f ∘ g) ∘ F.map ∘ a.a := by
      rw [Function.comp_assoc,← Function.comp_assoc g,fixed,transport]
    refine ⟨.add p a c step eq apart loc,fun t => ?_⟩
    simp only [zone,hp]

/-- Correct the incoming collar germ without changing the marked feet,
the outgoing block coordinates or any recorded rounding zone. -/
theorem alignLayer {C : Cobordism A L} {D : Cobordism A M}
    (c : Collar A.smooth C.W C.incoming.map) (b : Collar A.smooth D.W D.incoming.map)
    (H : HandleLayer C.outgoing D.outgoing k q)
    (base : H.old ∘ C.incoming.map = D.incoming.map) :
    ∃ (K : HandleLayer C.outgoing D.outgoing k q) (e : Index H ≃ Index K),
      (∀ j, (K.marks.get (e j)).1 = (H.marks.get j).1) ∧
      (∀ j x z, K.outgoing.map x = (K.marks.get (e j)).2 z ↔
        H.outgoing.map x = (H.marks.get j).2 z) ∧
      (∀ j, collarSet K (e j) = collarSet H j) ∧
      K.old ∘ C.incoming.map = D.incoming.map ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ a (s : Ico (0:ℝ) c.width) (t : Ico (0:ℝ) b.width),
        s.val = t.val → s.val < δ → K.old (c.j (a,s)) = b.j (a,t) := by
  obtain ⟨v,_,ev⟩ := pullCollar (C := C) (D := D) b H.old base (regularLayer H)
  obtain ⟨g,r,hg,gi,go,hr,eg⟩ := compareIncoming (D := C) c v
  obtain ⟨p,hp⟩ := rebaseBatch H.handles g hg go
  let K : HandleLayer C.outgoing D.outgoing k q :=
    ⟨H.dim,H.cut,H.outgoing,H.beforeStrip ∘ g,H.marks,p,H.afterStrip,H.extension⟩
  refine ⟨K,Equiv.refl _,fun _ => rfl,fun _ _ _ => Iff.rfl,?_,?_,
    min r v.width,lt_min hr v.pos,?_⟩
  · intro j
    exact congrArg (fun U => H.outgoing.map ⁻¹' U) (hp (H.marks.get j).1)
  · change H.old ∘ g ∘ C.incoming.map = _
    rw [gi,base]
  · intro a s t h ht
    let z : Ico (0:ℝ) v.width := ⟨_,s.property.1,(lt_min_iff.mp ht).2⟩
    exact (congrArg H.old (eg a s z rfl (lt_min_iff.mp ht).1)).trans (ev a z t h)

def oneStep {a : Framing L k q} (S : Step F G a) : HandleLayer F G k q where
  dim := a.dim
  cut := Y
  outgoing := G
  beforeStrip := S.glue.old
  marks := [(a,S.glue.block)]
  handles := .add (.start F id (identityDiffeo W) rfl) a a S rfl
    (by simp) (by simp)
  afterStrip := id
  extension := .skip

/-- With no other lowers, use the original lower layer (including its
strip) and the specified upper step. The empty final layer implements
the collar comparison, even for unrelated incoming parametrizations. -/
theorem singletonCut {C : Cobordism A B} (P : TwoLayer C k)
    (m : Matching P.lower P.upper) (i : Index P.lower) (only : ∀ j : Index P.lower, j = i)
    {N : Closed.{u} d} (D : Cobordism A N) (L : Collared D)
    (S : Step P.intermediate.outgoing D.outgoing (P.upper.marks.get (m.partner i)).1)
    (base : S.glue.old ∘ P.intermediate.incoming.map = D.incoming.map)
    (e : PatchMap P.middle N) :
    let c := (P.upper.marks.get (m.partner i)).1
  ∃ (endPair : Closed.{u} d) (pairBody : Cobordism A endPair)
    (first : TwoLayer pairBody k) (sameStart : first.initialLevel = P.initialLevel)
    (single : Matching first.lower first.upper) (chosen : Index first.lower),
    (∀ j : Index first.lower, j = chosen) ∧
    HEq (first.lower.marks.get chosen).1 (P.lower.marks.get i).1 ∧
  ∃ common : PatchMap P.middle first.middle,
    common.src ⊆ patch P.lower i ∧ faceSet P.lower i ⊆ common.src ∧
    (∀ x : common.src, ∀ z,
      P.lower.outgoing.map x.val = (P.lower.marks.get i).2 z ↔
      first.lower.outgoing.map (common.map x) = (first.lower.marks.get chosen).2 z) ∧
    Carries common c.a (first.upper.marks.get (single.partner chosen)).1.a ∧
  ∃ (lowerRest : HandleLayer pairBody.outgoing D.outgoing k (d+1-k))
    (labels : {j : Index P.lower // j ≠ i} ≃ Index lowerRest)
    (oldPatch : PatchMap P.initialLevel endPair),
    (∀ x : oldPatch.src,
      first.upper.outgoing.map (oldPatch.map x) =
        first.upper.beforeStrip (first.lower.old
          (first.initial.outgoing.map (cast (congrArg (fun T : Closed d => T.X) sameStart.symm) x.val)))) ∧
    (∀ j, Carries oldPatch (P.lower.marks.get j.val).1.a
      (lowerRest.marks.get (labels j)).1.a) ∧
    lowerRest.old ∘ pairBody.incoming.map = D.incoming.map ∧
    (∀ j, ∀ z ∈ freeFace k (d+1-k), ∃ x : e.src,
      P.lower.outgoing.map x.val = (P.lower.marks.get j.val).2 z ∧
      lowerRest.outgoing.map (e.map x) = (lowerRest.marks.get (labels j)).2 z) ∧
    (∀ j (x : e.src), e.map x ∈ collarSet lowerRest (labels j) →
      x.val ∈ faceSet P.lower j.val ∪ collarSet P.lower j.val) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ a (s : Ico (0:ℝ) first.collars.left.width)
      (t : Ico (0:ℝ) L.left.width), s.val = t.val → s.val < δ →
        lowerRest.old (first.collars.left.j (a,s)) = L.left.j (a,t) := by
  intro c
  let K := oneStep S
  have kg : K.old ∘ P.intermediate.incoming.map = D.incoming.map := base
  obtain ⟨b,hb⟩ := pairCollars P.cylinder P.lower K P.lowerBase kg
  let Q : TwoLayer D k := {
    collars := ⟨b,L.right⟩
    initialLevel := P.initialLevel
    middle := P.middle
    initial := P.initial
    cylinder := P.cylinder
    intermediate := P.intermediate
    lower := P.lower
    upper := K
    lowerBase := P.lowerBase
    upperBase := kg
    incomingGerm := hb }
  let u : Index K := ⟨0,Nat.zero_lt_one⟩
  let p : Index P.lower ≃ Index K :=
    ⟨fun _ => u,fun _ => i,fun j => (only j).symm,fun j => Fin.ext
      (by have h : j.val < 1 := j.isLt; change 0 = j.val; omega)⟩
  let mm : Matching Q.lower Q.upper :=
    ⟨p,fun j => by change Crossing P.lower j c; rw [only j]; exact m.cross i,
      fun j l h => (h ((only l).trans (only j).symm)).elim⟩
  obtain ⟨R,labels,_,_,_,hr,rel⟩ := alignLayer (C := D) (D := D) b L.left
    (emptyLayer D.outgoing P.lower.dim) rfl
  let I := {j : Index P.lower // j ≠ i}
  have no (j : I) : False := j.property (only j.val)
  let : IsEmpty I := ⟨no⟩
  let : IsEmpty (Index R) := ⟨fun j => Nat.not_lt_zero _ (labels.symm j).isLt⟩
  refine ⟨N,D,Q,rfl,mm,i,only,HEq.rfl,identityPatch P.middle,?_,
    fun _ _ => mem_univ _,fun _ _ => Iff.rfl,fun _ => ⟨mem_univ _,rfl⟩,
    R,Equiv.equivOfIsEmpty I _,emptyPatch _ _,fun x => False.elim x.property,
    fun j => (no j).elim,hr,fun j => (no j).elim,fun j => (no j).elim,rel⟩
  exact fun _ _ j hj => (hj (only j)).elim

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology Filter SmoothManifolds
universe u
variable {d k q : ℕ} {L M A B : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {J : Face Z M}
  {f : W.X → Y.X} {ms : List (Mark L Y k q)} {g : Y.X → Z.X}

theorem diffeoProduct (hg : IsDiffeomorphism Y.smooth Z.smooth g) :
    openProduct (charts Y.smooth) (charts Z.smooth) g ∧ Function.Surjective g := by
  have sur : Function.Surjective g := by
    obtain ⟨_,_,_,_,r⟩ := hg
    exact r.surjective
  have emb : IsEmbedding g := by
    obtain ⟨hs,i,hi,l,r⟩ := hg
    let e : Y.X ≃ₜ Z.X := {
      toFun := g
      invFun := i
      left_inv := l
      right_inv := r
      continuous_toFun := continuous_iff_continuousAt.mpr fun z => (hs z).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun z => (hi z).1 }
    exact e.isEmbedding
  exact ⟨⟨⟨emb,by rw [sur.range_eq]; exact isOpen_univ⟩,
    fun x => (mem_of_mem_nhds (regularDiffeo (W := Y) (Y := Z) hg x).2).2⟩,sur⟩

theorem composeDiffeo (hf : IsDiffeomorphism W.smooth Y.smooth f)
    (hg : IsDiffeomorphism Y.smooth Z.smooth g) : IsDiffeomorphism W.smooth Z.smooth (g ∘ f) := by
  obtain ⟨hs,l,hl,il,li⟩ := hg
  obtain ⟨ht,r,hr,ir,ri⟩ := hf
  have a := Y.smooth.smoothStructure.property.1.1
  exact ⟨manifoldContDiff_comp _ _ _ _ a f g ht hs,r ∘ l,
    manifoldContDiff_comp _ _ _ _ a l r hl hr,
    fun x => (congrArg r (il (f x))).trans (ir x),
    fun y => (congrArg g (ri (l y))).trans (li y)⟩

/-- Carry a complete step to a new target body. The signed charts and
the rounding change are preserved with their original parameters. -/
theorem retargetStep {a : Framing L k q} (S : Step F G a)
    (hg : IsDiffeomorphism Y.smooth Z.smooth g) (top : g ∘ G.map = J.map) :
    ∃ T : Step F J a, T.glue.old = g ∘ S.glue.old ∧ T.glue.block = g ∘ S.glue.block ∧
      T.glue.rounding.zone = g '' S.glue.rounding.zone := by
  obtain ⟨p,sur⟩ := diffeoProduct (Y := Y) (Z := Z) hg
  let P := S.glue
  let Q : Pushout W Z (F.map ∘ a.a) := {
    old := g ∘ P.old
    block := g ∘ P.block
    oldEmb := p.1.isEmbedding.comp P.oldEmb
    blockEmb := p.1.isEmbedding.comp P.blockEmb
    meet := fun x z => p.1.injective.eq_iff.trans (P.meet x z)
    quotientMap := by
      rw [show Sum.elim (g ∘ P.old) (g ∘ P.block) = g ∘ Sum.elim P.old P.block from
        funext fun y => by cases y <;> rfl]
      exact (p.1.isOpenMap.isQuotientMap p.1.continuous sur).comp P.quotientMap }
  let C := P.rounding
  let R : Rounding Q := {
    radius := C.radius
    support := C.support
    pos := C.pos
    small := C.small
    graph := C.graph
    smooth := C.smooth
    domain := C.domain
    shape := C.shape
    change := C.change
    fixed := C.fixed
    chart := g ∘ C.chart
    product := regularProduct p.1.isEmbedding C.product
      (fun x => mem_of_mem_nhds (regularDiffeo hg _).2)
    left := C.left
    right := C.right
    leftProduct := C.leftProduct
    rightProduct := C.rightProduct
    leftFace := C.leftFace
    rightWall := C.rightWall
    rightFree := C.rightFree
    center := C.center
    oldChart := fun x => congrArg g (C.oldChart x)
    blockChart := fun x => congrArg g (C.blockChart x) }
  have eq : R.zone = g '' C.zone := by
    unfold Rounding.zone
    rw [image_image]
    rfl
  have off (x) (h : g x ∉ R.zone) : x ∉ C.zone := fun hx => h (eq.symm ▸ mem_image_of_mem g hx)
  have orig (x) (hx : Q.old x ∉ R.zone) (ha : x ∉ range (F.map ∘ a.a)) :
      matchesAt (charts W.smooth) (charts Z.smooth) Q.old x :=
    fun n s u z hz => (P.original x (off _ hx) ha n s u z hz).trans
      (p.2 _ n s (P.old ∘ u) z (congrArg P.old hz))
  have added (x) (hx : Q.block x ∉ R.zone) (ha : x ∉ range wall) :
      matchesAt (handlePlots k q) (charts Z.smooth) Q.block x :=
    fun n s u z hz => (P.added x (off _ hx) ha n s u z hz).trans
      (p.2 _ n s (P.block ∘ u) z (congrArg P.block hz))
  have glue (z) (hz : Q.old ((F.map ∘ a.a) z) ∉ R.zone) : signedPatch Q z := by
    obtain ⟨U,r,op,hz',hr,sub,j,l,h,hj,hl,hh,h0,h1⟩ := P.glue z (off _ hz)
    refine ⟨U,r,op,hz',hr,sub,g ∘ j,l,h,regularProduct p.1.isEmbedding hj
      (fun x => mem_of_mem_nhds (regularDiffeo hg _).2),hl,hh,h0,?_⟩
    intro x t ht
    exact ⟨congrArg g (h1 x t ht).1,fun v hv => congrArg g ((h1 x t ht).2 v hv)⟩
  let T : Step F J a := {
    glue := ⟨Q,P.foot,R,orig,added,glue⟩
    endMap := S.endMap
    oldEnd := fun x => (congrFun top _).symm.trans (congrArg g (S.oldEnd x))
    newEnd := fun x => (congrFun top _).symm.trans (congrArg g (S.newEnd x)) }
  exact ⟨T,rfl,rfl,eq⟩

theorem retargetBatch (b : Batch F k q G f ms)
    (hg : IsDiffeomorphism Y.smooth Z.smooth g) (top : g ∘ G.map = J.map) :
    ∃ (v : W.X → Z.X) (ns : List (Mark L Z k q)) (p : Batch F k q J v ns),
      v = g ∘ f ∧ ns = ms.map (fun m => (m.1,g ∘ m.2)) ∧
      ∀ a, zone p a = g '' zone b a := by
  cases b with
  | start G f hf hr =>
    have e : range J.map = range ((g ∘ f) ∘ F.map) := by
      rw [← top,range_comp,hr,Function.comp_assoc,range_comp g]
    refine ⟨_,_,.start J _ (composeDiffeo hf hg) e,rfl,rfl,fun a => ?_⟩
    simp [zone]
  | @add X N H f ms prev Y M G a c s transport apart loc =>
    obtain ⟨t,eo,eb,ez⟩ := retargetStep s hg top
    have sep : ∀ m ∈ ms, Disjoint (range (t.glue.old ∘ m.2)) t.glue.rounding.zone := by
      intro m hm
      rw [eo,ez,Function.comp_assoc,range_comp]
      exact Set.disjoint_image_of_injective (diffeoProduct hg).1.1.injective (loc m hm)
    refine ⟨_,_,.add prev a c t transport apart sep,?_,?_,?_⟩
    · rw [eo,Function.comp_assoc]
    · simp only [List.map_cons,List.map_map,eb,eo]; rfl
    · intro u
      simp only [zone,eo,ez,image_union,image_image]
      by_cases ha : a = u
      · simp [ha,Function.comp_def]; rfl
      · simp [ha,Function.comp_def]

theorem retargetStrip {I : Face W M} (s : Layer W Y M)
    (bottom : ∀ x, (s.foot x).val = I.map x) (endEq : ∀ x, s.strip (x,1) = G.map x)
    (hg : IsDiffeomorphism Y.smooth Z.smooth g) (top : g ∘ G.map = J.map) :
    Nonempty (Extension I J (g ∘ s.old)) := by
  obtain ⟨p,sur⟩ := diffeoProduct (Y := Y) (Z := Z) hg
  have emb : IsSmoothEmbedding Y.smooth Z.smooth g :=
    DGlue.embeddingOfMatches p.1.isEmbedding hg.1 p.2
  let t : Layer W Z M := {
    old := g ∘ s.old
    foot := s.foot
    clopen := s.clopen
    footEmb := s.footEmb
    oldEmb := TransversePreimage.smoothEmbedding_comp _ _ _ _ _ s.oldEmb emb
    strip := g ∘ s.strip
    stripEmb := p.1.isEmbedding.comp s.stripEmb
    product := fun x n t u y hy => (s.product x n t u y hy).trans
      (p.2 _ n t _ y (congrArg s.strip hy))
    bottom := fun x => congrArg g (s.bottom x)
    meet := fun x => by
      rw [Function.comp_apply,range_comp,p.1.injective.mem_set_image,s.meet]
    cover := by rw [range_comp,range_comp,← image_union,s.cover,image_univ,sur.range_eq]
    top := fun x => (regularBoundary (regularDiffeo hg _)).trans (s.top x) }
  exact ⟨.strip J t bottom (fun x => (congrArg g (endEq x)).trans (congrFun top x))⟩

/-- Absorb a final diffeomorphism into either the last attachment
or the regular extension. Block tests are stated at the cut. -/
theorem retargetLayer (H : HandleLayer F G k q)
    (hg : IsDiffeomorphism Y.smooth Z.smooth g) (top : g ∘ G.map = J.map) :
    ∃ (K : HandleLayer F J k q) (e : Index H ≃ Index K),
      K.old = g ∘ H.old ∧
      (∀ j, (K.marks.get (e j)).1 = (H.marks.get j).1) ∧
      (∀ j x z, K.outgoing.map x = (K.marks.get (e j)).2 z ↔
        H.outgoing.map x = (H.marks.get j).2 z) ∧
      ∀ j, collarSet K (e j) = collarSet H j := by
  obtain ⟨hd,U,I,v,ns,b,l,h⟩ := H
  cases h with
  | strip G s bottom endEq =>
    obtain ⟨t⟩ := retargetStrip s bottom endEq hg top
    exact ⟨⟨hd,U,I,v,ns,b,_,t⟩,Equiv.refl _,rfl,fun _ => rfl,
      fun _ _ _ => Iff.rfl,fun _ => rfl⟩
  | skip =>
    obtain ⟨v',ns',b',ev,en,ez⟩ := retargetBatch b hg top
    subst ns'
    let r : Mark L Y k q → Mark L Z k q := fun m => (m.1,g ∘ m.2)
    let K : HandleLayer F J k q := ⟨hd,Z,J,v',ns.map r,b',id,.skip⟩
    let e : Fin ns.length ≃ Fin (ns.map r).length := finCongr (by simp)
    have get (j : Fin ns.length) : (ns.map r).get (e j) = r (ns.get j) := by
      simp only [List.get_eq_getElem,List.getElem_map]
      rfl
    have inj := (diffeoProduct (Y := Y) (Z := Z) hg).1.1.injective
    refine ⟨K,e,ev,fun j => congrArg Prod.fst (get j),?_,?_⟩
    · intro j x z
      change J.map x = ((ns.map r).get (e j)).2 z ↔ G.map x = (ns.get j).2 z
      rw [get,← top]
      exact inj.eq_iff
    · intro j
      ext x
      change J.map x ∈ zone b' ((ns.map r).get (e j)).1 ↔ G.map x ∈ zone b (ns.get j).1
      rw [ez,get,← top,Function.comp_apply,inj.mem_set_image]

/-- Only free coordinates can be seen from the far face of a batch. -/
theorem visibleBlock (b : Batch F k q G f ms) (m : Mark L Y k q) (hm : m ∈ ms)
    (x : M.X) (p : Handle k q) (hx : G.map x = m.2 p) : p ∈ freeFace k q := by
  rcases outgoingCases b x with ⟨y,hy⟩|⟨n,hn,t,ht,he⟩
  · obtain ⟨z,hz,rfl⟩ := (batchMeet b m hm _ _).mp (hy.trans hx)
    exact visible b m hm x z (hx.trans ((batchMark b m hm).2 z))
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hn
    by_cases h : i = j
    · subst j
      rwa [← (batchMark b _ (List.get_mem ms i)).1.injective (he.trans hx)]
    have pair := List.pairwise_iff_get.mp (blocksApart b)
    have dis : Disjoint (range (ms.get i).2) (range (ms.get j).2) := by
      rcases lt_or_gt_of_ne h with h|h
      · exact pair _ _ h
      · exact (pair _ _ h).symm
    exact (Set.disjoint_left.mp dis (mem_range_self p) ⟨t,he.trans hx⟩).elim

theorem stepCorrespondence (H : HandleLayer F G k q) (i : Index H)
    {D : Closed.{u} d} {E : Face Z D} (S : Step F E (H.marks.get i).1)
    (u : PatchMap M D)
    (eq : ∀ x : u.src, ∀ p, H.outgoing.map x.val = (H.marks.get i).2 (free p) ↔
      u.map x = S.endMap.insert p) (x : u.src) (z : Handle k q) :
    H.outgoing.map x.val = (H.marks.get i).2 z ↔ E.map (u.map x) = S.glue.block z := by
  have h (hz : z ∈ freeFace k q) :
      H.outgoing.map x.val = (H.marks.get i).2 z ↔ E.map (u.map x) = S.glue.block z := by
    have t := eq x (freeParam z hz)
    rw [← (faceInj E).eq_iff,S.newEnd] at t
    exact t
  constructor
  · intro e
    exact (h (visibleBlock H.handles _ (List.get_mem _ i) _ _ e)).mp e
  · intro e
    exact (h (visibleBlock (oneStep S).handles _ List.mem_cons_self _ _ e)).mpr e

theorem composedCoords {D : Closed.{u} d} {E : Face Z D} {a : Framing L k q}
    {r t : ℕ} {b : Framing M r t} (S : Step F G a) (T : Step G E b)
    (x : (composePatch (oldOpen S.endMap) (oldOpen T.endMap)).src) :
    E.map ((composePatch (oldOpen S.endMap) (oldOpen T.endMap)).map x) =
      T.glue.old (S.glue.old (F.map x.val)) := by
  obtain ⟨z,hz,ez⟩ := x.property
  let y : (oldOpen T.endMap).src := ⟨_,hz⟩
  have eq : x = ⟨z.val,⟨z,hz,rfl⟩⟩ := Subtype.ext ez.symm
  rw [eq]
  exact (oldCoords T y).trans (congrArg T.glue.old (oldCoords S z))

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology Filter SmoothManifolds
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y L} {J : Face Z M}

theorem pullSource [CompactSpace W.X] {N : Closed.{u} d} {K : Face Y N}
    {a : Framing L k q} {b : Framing N k q} (S : Step K J b)
    (g : W.X → Y.X) (hg : IsDiffeomorphism W.smooth Y.smooth g)
    (top : K.map ∘ b.a = g ∘ F.map ∘ a.a) :
    ∃ A : Attachment W Z (F.map ∘ a.a), A.old = S.glue.old ∘ g ∧
      A.block = S.glue.block ∧ A.rounding.zone = S.glue.rounding.zone := by
  let := Z.smooth.topologicalManifold.hausdorff
  let := diskCompact k
  let := diskCompact q
  obtain ⟨p,sur⟩ := diffeoProduct (Y := W) (Z := Y) hg
  obtain ⟨hs,i,hi,ig,gi⟩ := hg
  have h : IsDiffeomorphism Y.smooth W.smooth i := ⟨hi,g,hs,gi,ig⟩
  let P := S.glue
  have hit (x) : g (F.map (a.a x)) = K.map (b.a x) := (congrFun top x).symm
  have eq (x z) : P.old (g x) = P.block z ↔
      ∃ t, (F.map ∘ a.a) t = x ∧ wall t = z := by
    rw [P.meet]
    simp only [Function.comp_apply,← hit,p.1.injective.eq_iff]
  have oe := P.oldEmb.comp p.1.isEmbedding
  let Q : Pushout W Z (F.map ∘ a.a) := {
    old := P.old ∘ g
    block := P.block
    oldEmb := oe
    blockEmb := P.blockEmb
    meet := eq
    quotientMap := by
      refine IsQuotientMap.of_surjective_continuous ?_
        (continuous_sum_dom.mpr ⟨oe.continuous,P.blockEmb.continuous⟩)
      intro z
      obtain ⟨u,hu⟩ := P.quotientMap.surjective z
      cases u with
      | inl y => exact ⟨.inl (i y),(congrArg P.old (gi y)).trans hu⟩
      | inr y => exact ⟨.inr y,hu⟩ }
  have foot : framed W (F.map ∘ a.a) :=
    ⟨a.dim,by rintro _ ⟨z,rfl⟩; exact (F.incl _).property,
      (faceEmbedding F).comp a.emb,fun z n s f x hx =>
        (a.smooth z n s f x hx).trans (facePlots F _ n s _ x (congrArg a.a hx))⟩
  let C := P.rounding
  have carry {X : Type} [TopologicalSpace X] {p : Plots X} {j : X → Y.X}
      (hj : openProduct p (charts Y.smooth) j) : openProduct p (charts W.smooth) (i ∘ j) :=
    regularProduct (diffeoProduct h).1.1.isEmbedding hj
      (fun _ => mem_of_mem_nhds (regularDiffeo h _).2)
  let R : Rounding Q := {
    radius := C.radius
    support := C.support
    pos := C.pos
    small := C.small
    graph := C.graph
    smooth := C.smooth
    domain := C.domain
    shape := C.shape
    change := C.change
    fixed := C.fixed
    chart := C.chart
    product := C.product
    left := i ∘ C.left
    right := C.right
    leftProduct := carry C.leftProduct
    rightProduct := C.rightProduct
    leftFace := fun x => (regularBoundary (regularDiffeo h _)).trans (C.leftFace x)
    rightWall := C.rightWall
    rightFree := C.rightFree
    center := C.center
    oldChart := fun x => (congrArg P.old (gi _)).trans (C.oldChart x)
    blockChart := C.blockChart }
  have orig (x) (hx : Q.old x ∉ R.zone) (ha : x ∉ range (F.map ∘ a.a)) :
      matchesAt (charts W.smooth) (charts Z.smooth) Q.old x := by
    have ax : g x ∉ range (K.map ∘ b.a) := by
      rintro ⟨t,ht⟩
      exact ha ⟨t,p.1.injective ((hit t).trans ht)⟩
    exact fun n s u z hz => (p.2 x n s u z hz).trans
      (P.original _ hx ax n s (g ∘ u) z (congrArg g hz))
  have glue (z) (hz : Q.old ((F.map ∘ a.a) z) ∉ R.zone) : signedPatch Q z := by
    have h0 : P.old ((K.map ∘ b.a) z) ∉ C.zone := by
      rw [Function.comp_apply,← hit]
      exact hz
    obtain ⟨U,r,op,hu,hr,sub,j,l,b,hj,hl,hb,center,sides⟩ := P.glue z h0
    refine ⟨U,r,op,hu,hr,sub,j,i ∘ l,b,hj,carry hl,hb,?_,?_⟩
    · intro x hx
      exact ⟨(congrArg i ((center x hx).1.trans (hit _).symm)).trans (ig _),(center x hx).2⟩
    · intro x t ht
      exact ⟨(sides x t ht).1.trans (congrArg P.old (gi _).symm),(sides x t ht).2⟩
  exact ⟨⟨Q,foot,R,orig,P.added,glue⟩,rfl,rfl,rfl⟩

/-- A change of the source compatible with the marked level leaves the
entire replacement, including its seam and both markings, unchanged. -/
theorem changeSource [CompactSpace W.X] {a : Framing L k q} (S : Step G J a)
    (g : W.X → Y.X) (hg : IsDiffeomorphism W.smooth Y.smooth g) (top : g ∘ F.map = G.map) :
    ∃ T : Step F J a, T.glue.old = S.glue.old ∘ g ∧ T.glue.block = S.glue.block ∧
      T.glue.rounding.zone = S.glue.rounding.zone ∧ T.endMap = S.endMap := by
  obtain ⟨A,old,block,zoneEq⟩ := pullSource (F := F) (a := a) S g hg
    (by rw [← top]; rfl)
  let T : Step F J a := {
    glue := A
    endMap := S.endMap
    oldEnd := by
      intro x
      rw [old,Function.comp_apply,show g (F.map x.val) = G.map x.val from congrFun top _]
      exact S.oldEnd x
    newEnd := by intro x; rw [block]; exact S.newEnd x }
  exact ⟨T,old,block,zoneEq,rfl⟩

variable {A : Closed.{u} d}

theorem cylinderTop {C : Cobordism A L} (c : Cylinder C) :
    ∃ e : A.X → L.X, openProduct (charts A.smooth) (charts L.smooth) e ∧
      Function.Surjective e ∧ ∀ x, C.outgoing.map (e x) = c.j (x,1) := by
  have he (x : A.X) : ∃ y, C.outgoing.map y = c.j (x,1) := by
    change c.j (x,1) ∈ range C.outgoing.map
    rw [← c.top]
    exact mem_range_self _
  choose e eq using he
  have sur : Function.Surjective e := by
    intro y
    obtain ⟨x,hx⟩ := (show C.outgoing.map y ∈ range (fun x => c.j (x,1)) by
      rw [c.top]; exact mem_range_self _)
    exact ⟨x,faceInj _ ((eq x).trans hx)⟩
  have emb : IsEmbedding e := by
    apply (faceEmbedding C.outgoing).of_comp_iff.mp
    rw [show C.outgoing.map ∘ e = fun x => c.j (x,1) from funext eq]
    exact c.product.1.1.isEmbedding.comp (isEmbedding_graph continuous_const)
  refine ⟨e,⟨⟨emb,by rw [sur.range_eq]; exact isOpen_univ⟩,?_⟩,sur,eq⟩
  intro z n s f x hx
  let u := fun t => (f t,(1:unitInterval))
  have const : ambient Subtype.val s (Prod.snd ∘ u) x :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => (1:ℝ),contDiff_const.contDiffOn,
      EventuallyEq.rfl⟩
  rw [facePlots C.outgoing _ n s (e ∘ f) x rfl,
    show C.outgoing.map ∘ e ∘ f = c.j ∘ u from funext fun t => eq (f t),
    ← c.product.1.2 _ n s u x rfl]
  exact (and_iff_left const).symm

theorem productIdentification {X : Type*} [TopologicalSpace X] {p : Plots X}
    {j : X → W.X} {l : X → Y.X}
    (hj : openProduct p (charts W.smooth) j) (sj : Function.Surjective j)
    (hl : openProduct p (charts Y.smooth) l) (sl : Function.Surjective l) :
    ∃ g : W.X → Y.X, IsDiffeomorphism W.smooth Y.smooth g ∧ ∀ x, g (j x) = l x := by
  let a := (Equiv.ofBijective j ⟨hj.1.injective,sj⟩).toHomeomorphOfContinuousOpen
    hj.1.continuous hj.1.isOpenMap
  let b := (Equiv.ofBijective l ⟨hl.1.injective,sl⟩).toHomeomorphOfContinuousOpen
    hl.1.continuous hl.1.isOpenMap
  let e := a.symm.trans b
  have h (x : X) : e (j x) = l x := congrArg b (a.symm_apply_apply x)
  have r (x : X) : e.symm (l x) = j x := congrArg a (b.symm_apply_apply x)
  refine ⟨e,⟨DGlue.smoothOfMatches e.continuous ?_,e.symm,
    DGlue.smoothOfMatches e.symm.continuous ?_,e.symm_apply_apply,e.apply_symm_apply⟩,h⟩
  · intro y
    obtain ⟨x,rfl⟩ := sj y
    apply cancelChart hj.1.isEmbedding e.isEmbedding (hj.1.isOpenMap.range_mem_nhds x) (hj.2 x)
    rw [show ⇑e ∘ j = l from funext h]
    exact hl.2 x
  · intro y
    obtain ⟨x,rfl⟩ := sl y
    apply cancelChart hl.1.isEmbedding e.symm.isEmbedding (hl.1.isOpenMap.range_mem_nhds x) (hl.2 x)
    rw [show ⇑e.symm ∘ l = j from funext r]
    exact hj.2 x

/-- Use an arbitrary marked trace on the actual incoming cylinder.
The outgoing replacement and its block coordinates remain unchanged. -/
theorem traceOnCylinder {I : Cobordism A L} (c : Cylinder I)
    {a : Framing L k q} {D : Cobordism L M} (T : Trace a D) :
    ∃ (C : Cobordism A M) (S : Step I.outgoing C.outgoing a),
      S.glue.old ∘ I.incoming.map = C.incoming.map ∧ S.endMap = T.step.endMap ∧
      Nonempty (Collar M.smooth C.W C.outgoing.map) := by
  let := I.compact
  obtain ⟨e,he,sur,eq⟩ := cylinderTop c
  let v := Prod.map e (id : unitInterval → unitInterval)
  have hv : openProduct (pair (charts A.smooth) (ambient Subtype.val))
      (charts T.cylinder.smooth) (T.parametrization ∘ v) := by
    refine ⟨T.product.1.1.comp (he.1.prodMap IsOpenEmbedding.id),?_⟩
    intro z n s f x hx
    refine Iff.trans ?_ (T.product.1.2 _ n s (v ∘ f) x rfl)
    exact and_congr (he.2 _ n s (Prod.fst ∘ f) x rfl) Iff.rfl
  have sv : Function.Surjective v := by
    rintro ⟨y,t⟩
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨(x,t),rfl⟩
  obtain ⟨g,hg,eg⟩ := productIdentification c.product.1 c.product.2 hv (T.product.2.comp sv)
  have top : g ∘ I.outgoing.map = T.top.map := by
    funext y
    obtain ⟨x,rfl⟩ := sur y
    rw [Function.comp_apply,eq,eg,T.level]
    rfl
  obtain ⟨S,eo,_,_,es⟩ := changeSource T.step g hg top
  have emb := DGlue.embeddingOfMatches he.1.isEmbedding
    (DGlue.smoothOfMatches he.1.continuous he.2) he.2
  have ran : range (D.incoming.incl ∘ e) = range D.incoming.incl := by
    rw [range_comp,sur.range_eq,image_univ]
  let F : Face D.W A := {
    incl := D.incoming.incl ∘ e
    natural := D.incoming.natural
    induced := D.incoming.induced
    embedding := TransversePreimage.smoothEmbedding_comp _ _ _ _ _ emb D.incoming.embedding
    components := ran.symm ▸ D.incoming.components }
  let C : Cobordism A M := {
    W := D.W
    compact := D.compact
    incoming := F
    outgoing := D.outgoing
    separate := by change Disjoint (range (D.incoming.incl ∘ e)) _; rw [ran]; exact D.separate
    cover := by change range (D.incoming.incl ∘ e) ∪ _ = _; rw [ran]; exact D.cover }
  refine ⟨C,S,?_,es,⟨T.collars.right⟩⟩
  funext x
  rw [eo,Function.comp_apply,Function.comp_apply,← c.base,eg]
  exact T.bottom (e x)

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology Filter SmoothManifolds
universe u
variable {d k q : ℕ} {A B L M N : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {J : Face Z N}

theorem boundaryEmbeddingOfPlots {T : Manifold d .euclidean (boundary W.smooth)}
    (ht : BoundaryOrientationData.IsNaturalBoundary W.smooth T) (i : L.X → boundary W.smooth)
    (emb : IsEmbedding (Subtype.val ∘ i))
    (hm : ∀ x, matchesAt (charts L.smooth) (charts W.smooth) (Subtype.val ∘ i) x) :
    IsSmoothEmbedding L.smooth T i := by
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.of_comp_iff.mp emb
  have h (x) : matchesAt (charts L.smooth) (charts T) i x := by
    intro n s p z hz
    exact (hm x n s p z hz).trans
      (Surgery.TraceCharts.Prepared.paramPlots (C3_1.boundaryParam (W := W) ht)
        IsEmbedding.subtypeVal (i ∘ p) z).symm
  exact DGlue.embeddingOfMatches hi (DGlue.smoothOfMatches hi.continuous h) h
/-- Information on the components away from the active end. It passes
through the whole construction, even if the intermediate bodies have
not yet been identified as cobordisms. -/
def PreservesEnds (F : Face W L) (G : Face Y M) (f : W.X → Y.X) : Prop :=
  IsEmbedding f ∧ ∀ x ∈ boundary W.smooth, x ∉ range F.map →
    RegularNear W Y f x ∧ f x ∉ range G.map

theorem PreservesEnds.comp {f : W.X → Y.X} {g : Y.X → Z.X}
    (h : PreservesEnds F G f) (t : PreservesEnds G J g) :
    PreservesEnds F J (g ∘ f) := by
  refine ⟨t.1.comp h.1,fun x hx ha => ?_⟩
  obtain ⟨r,s⟩ := h.2 x hx ha
  obtain ⟨u,v⟩ := t.2 _ ((regularBoundary r).mpr hx) s
  exact ⟨regularComp r u,v⟩

theorem stepEnds {a : Framing L k q} (S : Step F G a) :
    PreservesEnds F G S.glue.old :=
  ⟨S.glue.oldEmb,fun _ hx ha => regularStep S hx ha⟩

theorem layerEnds (H : HandleLayer F G k q) :
    PreservesEnds F G H.old := by
  have ext {W Y : Body.{u} (d+1)} {L : Closed.{u} d} {F : Face W L} {G : Face Y L} {f : W.X → Y.X} (e : Extension F G f) :
      PreservesEnds F G f := by
    cases e with
    | skip =>
      exact ⟨IsEmbedding.id,fun x _ h => ⟨regularExtension .skip h,h⟩⟩
    | @strip Y G s bottom top =>
      obtain ⟨i,hi⟩ := s.oldEmb.2.2.2
      have he : IsEmbedding s.old := by
        rw [show s.old = Subtype.val ∘ i from funext fun z => (hi z).symm]
        exact IsEmbedding.subtypeVal.comp i.isEmbedding
      refine ⟨he,fun x _ h => ⟨regularExtension (.strip G s bottom top) h,?_⟩⟩
      rintro ⟨y,hy⟩
      exact one_ne_zero ((s.meet (y,1)).mp ⟨x,((top y).trans hy).symm⟩)
  have hb : IsEmbedding H.beforeStrip := by
    have aux {Y : Body.{u} (d+1)} {M : Closed.{u} d} {G : Face Y M}
        {f : W.X → Y.X} {ms} (b : Batch F k q G f ms) : IsEmbedding f := by
      induction b with
      | start G f hf hr =>
        obtain ⟨hs,g,hg,hl,hu⟩ := hf
        exact (show W.X ≃ₜ _ from
          ⟨⟨f,g,hl,hu⟩,continuous_iff_continuousAt.mpr fun x => (hs x).1,
            continuous_iff_continuousAt.mpr fun x => (hg x).1⟩).isEmbedding
      | add prev a b S t ap loc ih => exact S.glue.oldEmb.comp ih
    exact aux H.handles
  exact PreservesEnds.comp (F := F) (G := H.outgoing) (f := H.beforeStrip) (g := H.afterStrip)
    ⟨hb,fun _ hx ha => regularBatch H.handles hx ha⟩
    (by
      clear hb
      exact ext H.extension)

theorem compactStep [CompactSpace W.X] {a : Framing L k q} (S : Step F G a) :
    CompactSpace Y.X := by
  let := diskCompact k
  let := diskCompact q
  apply isCompact_univ_iff.mp
  rw [← S.glue.quotientMap.surjective.range_eq]
  exact isCompact_range S.glue.quotientMap.continuous

/-- Recover the missing incoming face at a cut. Completeness of its
boundary follows by mapping every extra component into the final end
partition and using injectivity there. -/
theorem cutFace {C : Cobordism A L} {D : Cobordism A N}
    {f : C.W.X → Y.X} {g : Y.X → D.W.X}
    (before : PreservesEnds C.outgoing G f) (after : PreservesEnds G D.outgoing g)
    (base : g ∘ f ∘ C.incoming.map = D.incoming.map) :
    ∃ I : Face Y A, I.map = f ∘ C.incoming.map ∧
      Disjoint (range I.incl) (range G.incl) ∧ range I.incl ∪ range G.incl = univ := by
  let j := f ∘ C.incoming.map
  have h (a : A.X) := before.2 _ (C.incoming.incl a).property (separateEnds C a)
  let i : A.X → boundary Y.smooth := fun a =>
    ⟨j a,(regularBoundary (h a).1).mpr (C.incoming.incl a).property⟩
  have eq : range i = (range G.incl)ᶜ := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩ ⟨b,hb⟩
      exact (h a).2 ⟨b,congrArg Subtype.val hb⟩
    intro hx
    have hy : x.val ∉ range G.map := by
      rintro ⟨a,ha⟩
      exact hx ⟨a,Subtype.ext ha⟩
    obtain ⟨r,t⟩ := after.2 _ x.property hy
    let y : boundary D.W.smooth := ⟨g x.val,(regularBoundary r).mpr x.property⟩
    have mem : y ∈ range D.incoming.incl ∪ range D.outgoing.incl := by
      rw [D.cover]; trivial
    rcases mem with ⟨a,ha⟩|⟨b,hb⟩
    · exact ⟨a,Subtype.ext (after.1.injective
        ((congrFun base a).trans (congrArg Subtype.val ha)))⟩
    · exact (t ⟨b,congrArg Subtype.val hb⟩).elim
  have emb : IsEmbedding j := before.1.comp (faceEmbedding C.incoming)
  have hm (a) : matchesAt (charts A.smooth) (charts Y.smooth) j a := by
    intro n s p x hx
    exact (facePlots C.incoming a n s p x hx).trans
      ((mem_of_mem_nhds (h a).1.2).2 n s (C.incoming.map ∘ p) x (congrArg C.incoming.map hx))
  have hi := boundaryEmbeddingOfPlots (W := Y) (L := A) G.induced i emb hm
  refine ⟨⟨i,G.natural,G.induced,hi,eq.symm ▸ G.components.compl⟩,rfl,?_,?_⟩
  · change Disjoint (range i) _
    rw [eq]
    exact disjoint_compl_left
  · change range i ∪ _ = _
    rw [eq,compl_union_self]


/-- Assemble marked single steps and an arbitrarily presented residual
layer. The residual target can be any copy of the prescribed cut with
a boundary preserving diffeomorphism. Only the composite base equation is needed. -/
theorem assembleCut {C : Cobordism A B} (P : TwoLayer C k)
    (m : Matching P.lower P.upper) (i : Index P.lower)
    {N : Closed.{u} d} (D : Cobordism A N) (L : Collared D) (e : PatchMap P.middle N)
    {X E : Closed.{u} d}
    {U V₀ : Body.{u} (d+1)} {F₀ : Face U X} {G₀ : Face V₀ E}
    (S : Step P.initial.outgoing F₀ (P.lower.marks.get i).1)
    {b : Framing X (k+1) (d-k)} (T : Step F₀ G₀ b)
    (u : PatchMap P.middle X) (src : u.src = patch P.lower i)
    (eq : ∀ x : u.src, ∀ p, P.lower.outgoing.map x.val = (P.lower.marks.get i).2 (free p) ↔
      u.map x = S.endMap.insert p)
    (car : Carries u (P.upper.marks.get (m.partner i)).1.a b.a)
    {D' : Cobordism A N} (H : HandleLayer G₀ D'.outgoing k (d+1-k))
    (total : H.old ∘ T.glue.old ∘ S.glue.old ∘ P.initial.incoming.map = D'.incoming.map)
    (labels : {j : Index P.lower // j ≠ i} ≃ Index H)
    (feet : ∀ j, Carries (composePatch (oldOpen S.endMap) (oldOpen T.endMap))
      (P.lower.marks.get j.val).1.a (H.marks.get (labels j)).1.a)
    (blocks : ∀ j, ∀ z ∈ freeFace k (d+1-k), ∃ x : e.src,
      P.lower.outgoing.map x.val = (P.lower.marks.get j.val).2 z ∧
      H.outgoing.map (e.map x) = (H.marks.get (labels j)).2 z)
    (zones : ∀ j (x : e.src), e.map x ∈ collarSet H (labels j) →
      x.val ∈ faceSet P.lower j.val ∪ collarSet P.lower j.val)
    (φ : D'.W.X → D.W.X) (hφ : IsDiffeomorphism D'.W.smooth D.W.smooth φ)
    (hi : φ ∘ D'.incoming.map = D.incoming.map) (ho : φ ∘ D'.outgoing.map = D.outgoing.map) :
    let c := (P.upper.marks.get (m.partner i)).1
  ∃ (endPair : Closed.{u} d) (pairBody : Cobordism A endPair)
    (first : TwoLayer pairBody k) (sameStart : first.initialLevel = P.initialLevel)
    (single : Matching first.lower first.upper) (chosen : Index first.lower),
    (∀ j : Index first.lower, j = chosen) ∧
    HEq (first.lower.marks.get chosen).1 (P.lower.marks.get i).1 ∧
  ∃ common : PatchMap P.middle first.middle,
    common.src ⊆ patch P.lower i ∧ faceSet P.lower i ⊆ common.src ∧
    (∀ x : common.src, ∀ z,
      P.lower.outgoing.map x.val = (P.lower.marks.get i).2 z ↔
      first.lower.outgoing.map (common.map x) = (first.lower.marks.get chosen).2 z) ∧
    Carries common c.a (first.upper.marks.get (single.partner chosen)).1.a ∧
  ∃ (lowerRest : HandleLayer pairBody.outgoing D.outgoing k (d+1-k))
    (labels : {j : Index P.lower // j ≠ i} ≃ Index lowerRest)
    (oldPatch : PatchMap P.initialLevel endPair),
    (∀ x : oldPatch.src,
      first.upper.outgoing.map (oldPatch.map x) =
        first.upper.beforeStrip (first.lower.old
          (first.initial.outgoing.map (cast (congrArg (fun T : Closed d => T.X) sameStart.symm) x.val)))) ∧
    (∀ j, Carries oldPatch (P.lower.marks.get j.val).1.a
      (lowerRest.marks.get (labels j)).1.a) ∧
    lowerRest.old ∘ pairBody.incoming.map = D.incoming.map ∧
    (∀ j, ∀ z ∈ freeFace k (d+1-k), ∃ x : e.src,
      P.lower.outgoing.map x.val = (P.lower.marks.get j.val).2 z ∧
      lowerRest.outgoing.map (e.map x) = (lowerRest.marks.get (labels j)).2 z) ∧
    (∀ j (x : e.src), e.map x ∈ collarSet lowerRest (labels j) →
      x.val ∈ faceSet P.lower j.val ∪ collarSet P.lower j.val) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ a (s : Ico (0:ℝ) first.collars.left.width)
      (t : Ico (0:ℝ) L.left.width), s.val = t.val → s.val < δ →
        lowerRest.old (first.collars.left.j (a,s)) = L.left.j (a,t) := by
  intro c
  let := P.initial.compact
  let := compactStep S
  let := compactStep T
  obtain ⟨I,hI,dI,cI⟩ := cutFace (C := P.initial) (D := D') (stepEnds S)
    ((stepEnds T).comp (layerEnds H)) total
  let V : Cobordism A X := ⟨U,inferInstance,I,F₀,dI,cI⟩
  have baseS : S.glue.old ∘ P.initial.incoming.map = V.incoming.map := hI.symm
  have total' : H.old ∘ T.glue.old ∘ V.incoming.map = D'.incoming.map := by
    rw [← baseS]
    exact total
  obtain ⟨I',hI',dI',cI'⟩ := cutFace (C := V) (D := D') (stepEnds T)
    (layerEnds H) total'
  let Q : Cobordism A E := ⟨V₀,inferInstance,I',G₀,dI',cI'⟩
  have baseT : T.glue.old ∘ V.incoming.map = Q.incoming.map := hI'.symm
  have base : H.old ∘ Q.incoming.map = D'.incoming.map := by
    rw [← baseT]
    exact total'
  obtain ⟨_,right,_⟩ := DCollar.disjoint Q.incoming Q.outgoing Q.separate
  let H₀ := oneStep S
  let K₀ := oneStep T
  obtain ⟨l,hl⟩ := pairCollars (T := V) (D := Q) P.cylinder H₀ K₀ baseS baseT
  let R : TwoLayer Q k := {
    collars := ⟨l,right⟩
    initialLevel := P.initialLevel
    middle := X
    initial := P.initial
    cylinder := P.cylinder
    intermediate := V
    lower := H₀
    upper := K₀
    lowerBase := baseS
    upperBase := baseT
    incomingGerm := hl }
  let j : Index H₀ := ⟨0,Nat.zero_lt_one⟩
  have only (a : Index H₀) : a = j := Fin.ext (by
    have h : a.val < 1 := a.isLt
    change a.val = 0
    omega)
  have cr : levelCrossing S.endMap b := by
    apply toLevelCrossing (m.cross i)
    intro t p
    obtain ⟨h,eh⟩ := car t
    rw [← eh]
    exact eq ⟨_,h⟩ p
  have cross : Crossing H₀ j b := fromLevelCrossing (H := H₀) (i := j)
    (R := S.endMap) cr S.newEnd
  let mm : Matching R.lower R.upper := {
    partner := Equiv.refl _
    cross := fun a => by rw [only a]; exact cross
    apart := fun a t h => (h ((only t).trans (only a).symm)).elim }
  obtain ⟨H₁,p,ep,fp,bp,zp⟩ := retargetLayer H hφ ho
  have base₁ : H₁.old ∘ Q.incoming.map = D.incoming.map := by
    rw [ep,Function.comp_assoc,base,hi]
  obtain ⟨H₂,r,fr,br,zr,base₂,rel⟩ := alignLayer (C := Q) (D := D) l L.left H₁ base₁
  let α := (labels.trans p).trans r
  let old := composePatch (oldOpen S.endMap) (oldOpen T.endMap)
  refine ⟨E,Q,R,rfl,mm,j,only,HEq.rfl,u,src.subset,src.symm ▸ ownFace P.lower i,
    stepCorrespondence P.lower i S u eq,car,H₂,α,old,composedCoords S T,?_,base₂,?_,?_,rel⟩
  · intro t
    change Carries old _ (H₂.marks.get (r (p (labels t)))).1.a
    rw [fr,fp]
    exact feet t
  · intro t z hz
    obtain ⟨x,hx,ex⟩ := blocks t z hz
    exact ⟨x,hx,(br _ _ _).mpr ((bp _ _ _).mpr ex)⟩
  · intro t x hx
    change e.map x ∈ collarSet H₂ (r (p (labels t))) at hx
    rw [zr,zp] at hx
    exact zones t x hx

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology
universe u
variable {d k q r t : ℕ} {L M N : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {J : Face Z N}

/-- Pull back an open region of the cut through an entire residual
layer. The comparison is made before its regular strip. -/
theorem pullLayer (H : HandleLayer F G k q) (U : Set M.X) (op : IsOpen U)
    (away : ∀ x ∈ U, ∀ j, x ∉ faceSet H j) :
    ∃ l : U → L.X, openProduct (patchPlots M U) (charts L.smooth) l ∧
      (∀ x, H.outgoing.map x.val = H.beforeStrip (F.map (l x))) ∧
      ∀ x j, l x ∉ range (H.marks.get j).1.a := by
  obtain ⟨e,src,ran,coord⟩ := untouched H
  have ex (x : U) : ∃ y, e.map y = x.val := by
    change x.val ∈ range e.map
    rw [ran]
    exact away _ x.property
  choose y hy using ex
  have eq : e.map ∘ y = Subtype.val := funext hy
  have he : IsOpenEmbedding y := (e.smooth.1.of_comp_iff y).mp
    (by rw [eq]; exact op.isOpenEmbedding_subtypeVal)
  refine ⟨Subtype.val ∘ y,⟨e.op.isOpenEmbedding_subtypeVal.comp he,?_⟩,?_,?_⟩
  · intro z n s p x hx
    have h := e.smooth.2 _ n s (y ∘ p) x rfl
    rw [← Function.comp_assoc e.map,eq] at h
    exact h.symm
  · intro x
    exact (congrArg H.outgoing.map (hy x).symm).trans (coord _)
  · intro x
    exact src.subset (y x).property

/-- Lift the actual upper foot through a factorization of the lower layer.
It misses every residual closed foot. The free coordinates are unchanged,
including at the seam, so no extension of the lifted framing is needed. -/
theorem splitLevels (H : HandleLayer F J k q) (i : Index H)
    (S : Step F G (H.marks.get i).1) (R : HandleLayer G J k q)
    (faces : ∀ j, ∃ l, l ≠ i ∧ faceSet R j ⊆ faceSet H l)
    (marked : ∀ y p, H.outgoing.map y = (H.marks.get i).2 (free p) ↔
      R.outgoing.map y = R.beforeStrip (S.glue.block (free p)))
    (c : Framing N r t) (inside : range c.a ⊆ patch H i) :
    ∃ (u : PatchMap N M) (b : Framing M r t),
      u.src = patch H i ∧
      (∀ x : u.src, ∀ p, H.outgoing.map x.val = (H.marks.get i).2 (free p) ↔
        u.map x = S.endMap.insert p) ∧ Carries u c.a b.a ∧
      R.outgoing.map ∘ c.a = R.beforeStrip ∘ G.map ∘ b.a ∧
      ∀ j, Disjoint (range b.a) (range (R.marks.get j).1.a) := by
  obtain ⟨l,hl,coord,miss⟩ := pullLayer R _ (openPatch H i) (by
    intro x hx j
    obtain ⟨a,ha,sub⟩ := faces j
    exact fun h => hx a ha (sub h))
  let b := pushFraming c hl inside
  refine ⟨⟨_,openPatch H i,l,hl⟩,b,rfl,?_,fun z => ⟨inside (mem_range_self z),rfl⟩,
    funext fun z => coord ⟨c.a z,inside (mem_range_self z)⟩,?_⟩
  · intro x p
    change H.outgoing.map x.val = _ ↔ l x = _
    rw [marked,coord,← S.newEnd,(batchInj R.handles).eq_iff,(faceInj G).eq_iff]
  · intro j
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ h
    exact miss ⟨c.a z,inside (mem_range_self z)⟩ j h

/-- Push all the residual feet past a single lifted upper operation. -/
theorem pushResidual (R : HandleLayer F G k q) {b : Framing L r t}
    (T : Step F J b) (miss : ∀ j, Disjoint (range b.a) (range (R.marks.get j).1.a)) :
    ∃ a : Index R → Framing N k q,
      (∀ j, Carries (oldOpen T.endMap) (R.marks.get j).1.a (a j).a) ∧
      Pairwise (fun j j' => Disjoint (range (a j).a) (range (a j').a)) := by
  let e := oldOpen T.endMap
  have sub (j) : range (R.marks.get j).1.a ⊆ e.src :=
    fun _ h => Set.disjoint_right.mp (miss j) h
  let a := fun j => pushFraming (R.marks.get j).1 e.smooth (sub j)
  refine ⟨a,fun j z => ⟨sub j (mem_range_self z),rfl⟩,?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have h := e.smooth.1.injective
    (show e.map ⟨_,sub j (mem_range_self y)⟩ = e.map ⟨_,sub i (mem_range_self x)⟩ from hy)
  exact Set.disjoint_left.mp (feetDisjoint R i j hij) (mem_range_self x)
    ⟨y,congrArg Subtype.val h⟩

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology Filter SmoothManifolds
universe u
variable {d k q : ℕ} {L M N : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M}

theorem faceNear (F : Face W L) (U : Set L.X) (op : IsOpen U) (z : U) :
    ∀ᶠ y in 𝓝 (F.map z.val), y ∈ boundary W.smooth → y ∈ F.map '' U := by
  have he : IsOpenEmbedding F.incl :=
    ⟨IsEmbedding.subtypeVal.of_comp_iff.mp (faceEmbedding F),F.components.2⟩
  have h : ∀ᶠ y in 𝓝 (F.incl z.val), y ∈ F.incl '' U :=
    (he.isOpenMap U op).eventually_mem (mem_image_of_mem _ z.property)
  rw [show 𝓝 (F.incl z.val) = comap Subtype.val (𝓝 (F.map z.val)) from
    nhds_subtype_eq_comap,eventually_comap] at h
  filter_upwards [h] with y hy hb
  obtain ⟨x,hx,ex⟩ := hy ⟨y,hb⟩ rfl
  exact ⟨x,hx,congrArg Subtype.val ex⟩

theorem regularBoundaryNear {f : W.X → Y.X} {x : W.X} (h : RegularNear W Y f x) :
    ∀ᶠ z in 𝓝 x, f z ∈ boundary Y.smooth ↔ z ∈ boundary W.smooth := by
  filter_upwards [eventually_eventually_nhds.mpr
    (show ∀ᶠ z in 𝓝 x, z ∈ regularPart W Y f from h.2)] with z hz
  exact regularBoundary (x := z) ⟨h.1,hz⟩

theorem faceOfLocal {j : L.X → W.X} (emb : IsEmbedding j)
    (plots : ∀ x, matchesAt (charts L.smooth) (charts W.smooth) j x)
    (bd : ∀ x, j x ∈ boundary W.smooth)
    (near : ∀ x, ∀ᶠ y in 𝓝 (j x), y ∈ boundary W.smooth → y ∈ range j) :
    ∃ F : Face W L, F.map = j := by
  obtain ⟨T,hT,_⟩ := DCollar.full W
  let i : L.X → boundary W.smooth := fun x => ⟨j x,bd x⟩
  have ci : Continuous i := emb.continuous.subtype_mk _
  have := L.closed.1
  have := W.smooth.topologicalManifold.hausdorff
  have hi := boundaryEmbeddingOfPlots (W := W) (L := L) hT i emb plots
  refine ⟨⟨i,T,hT,hi,(isCompact_range ci).isClosed,?_⟩,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,rfl⟩
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (show {y | y ∈ boundary W.smooth → y ∈ range j} ∈ 𝓝 ((i x).val) from near x)] with y hy
  obtain ⟨a,ha⟩ := hy y.property
  exact ⟨a,Subtype.ext ha⟩

/-- Realize a marked replacement inside a new body. Each point has
one of two descriptions, by a regular inclusion of the original body
or by a regular inclusion into the final cut. -/
theorem isolatedStep (H : HandleLayer F G k q) (i : Index H)
    (A : Attachment W Z (F.map ∘ (H.marks.get i).1.a))
    (g : Z.X → H.cut.X) (hg : IsEmbedding g)
    (base : g ∘ A.old = H.beforeStrip) (block : g ∘ A.block = (H.marks.get i).2)
    {K : Set Z.X} (closed : IsClosed K) (zones : A.rounding.zone ⊆ K)
    (blocks : range A.block ⊆ K)
    (regK : ∀ y ∈ K, RegularNear Z H.cut g y)
    (apart : ∀ y ∈ K, ∀ j, j ≠ i →
        g y ∉ range (H.beforeStrip ∘ F.map ∘ (H.marks.get j).1.a)) :
    ∃ (B : Closed.{u} d) (J : Face Z B) (S : Step F J (H.marks.get i).1)
      (u : PatchMap M B), S.glue = A ∧ u.src = patch H i ∧
      (∀ x : u.src, g (J.map (u.map x)) = H.outgoing.map x.val) ∧
      (∀ x : u.src, ∀ p, H.outgoing.map x.val = (H.marks.get i).2 (free p) ↔
        u.map x = S.endMap.insert p) := by
  obtain ⟨B,R,e,l,he,hl,ho,hb,hx,hr⟩ := smoothReplacement H i
  have sub (x) : e x ∈ range g := by
    obtain ⟨z,rfl⟩ := R.quotientMap.surjective x
    cases z with
    | inl y => exact ⟨_,(congrFun base (F.map y.val)).trans (ho y).symm⟩
    | inr p => exact ⟨_,(congrFun block (free p)).trans (hb p).symm⟩
  choose j hj using sub
  have ej : g ∘ j = e := funext hj
  have emb : IsEmbedding j := hg.of_comp_iff.mp (ej.symm ▸ he)
  have keep (y) : j (R.keep y) = A.old (F.map y.val) :=
    hg.injective ((hj _).trans ((ho y).trans (congrFun base _).symm))
  have ins (p) : j (R.insert p) = A.block (free p) :=
    hg.injective ((hj _).trans ((hb p).trans (congrFun block _).symm))
  have localInfo (x) : matchesAt (charts B.smooth) (charts Z.smooth) j x ∧
      j x ∈ boundary Z.smooth ∧
      ∀ᶠ y in 𝓝 (j x), y ∈ boundary Z.smooth → y ∈ range j := by
    have mem : j x ∈ range (A.old ∘ F.map) ∪ range A.block := by
      obtain ⟨z,rfl⟩ := R.quotientMap.surjective x
      cases z with
      | inl y => exact Or.inl ⟨y.val,(keep y).symm⟩
      | inr p => exact Or.inr ⟨_,(ins p).symm⟩
    have cover : (∃ z : ((range (H.marks.get i).1.a)ᶜ : Set L.X), j x = A.old (F.map z.val) ∧
        RegularNear W Z A.old (F.map z.val)) ∨
      (RegularNear Z H.cut g (j x) ∧ ∀ a, a ≠ i →
        g (j x) ∉ range (H.beforeStrip ∘ F.map ∘ (H.marks.get a).1.a)) := by
      by_cases hK : j x ∈ K
      · exact Or.inr ⟨regK _ hK,apart _ hK⟩
      obtain ⟨t,et⟩ := mem.resolve_right (fun h => hK (blocks h))
      have miss (y) (hy : A.old y ∉ K) : y ∉ range (F.map ∘ (H.marks.get i).1.a) := by
        rintro ⟨z,rfl⟩
        exact hy (blocks ⟨wall z,((A.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩)
      have ht : A.old (F.map t) ∉ K := fun h => hK (et ▸ h)
      have freeT : t ∉ range (H.marks.get i).1.a := by
        rintro ⟨z,rfl⟩
        exact miss _ ht (mem_range_self z)
      refine Or.inl ⟨⟨t,freeT⟩,et.symm,A.oldEmb,?_⟩
      filter_upwards [A.oldEmb.continuous.continuousAt.preimage_mem_nhds
        (closed.isOpen_compl.mem_nhds ht)] with y hy
      exact ⟨oldNeighborhood A.toPushout y (miss y hy),
        A.original y (fun h => hy (zones h)) (miss y hy)⟩
    rcases cover with ⟨z,eq,reg⟩|⟨reg,away⟩
    · let v := oldOpen R
      have old (t : v.src) : j (v.map t) = A.old (F.map t.val) :=
        keep ⟨t.val,by rintro ⟨p,_,hp⟩; exact t.property ⟨p,hp⟩⟩
      have ox : v.map z = x := emb.injective ((old z).trans eq.symm)
      refine ⟨?_,eq.symm ▸ (regularBoundary reg).mpr (F.incl z.val).property,?_⟩
      · rw [← ox]
        apply cancelChart (B := B.toBody) (T := Z) v.smooth.1.isEmbedding emb
          (v.smooth.1.isOpen_range.mem_nhds (mem_range_self z)) (v.smooth.2 z)
        rw [show j ∘ v.map = A.old ∘ F.map ∘ Subtype.val from funext old]
        intro n s p a ha
        exact (facePlots F z.val n s (Subtype.val ∘ p) a (congrArg Subtype.val ha)).trans
          ((mem_of_mem_nhds reg.2).2 n s (F.map ∘ Subtype.val ∘ p) a
            (congrArg (F.map ∘ Subtype.val) ha))
      · rw [eq,← reg.1.map_nhds_of_mem _ (mem_of_mem_nhds reg.2).1,eventually_map]
        filter_upwards [regularBoundaryNear reg,faceNear F v.src v.op z] with y hy hm h
        obtain ⟨t,ht,rfl⟩ := hm (hy.mp h)
        exact ⟨_,old ⟨t,ht⟩⟩
    · have mem : x ∈ range l := by
        rw [hr]
        rw [hj] at away
        exact away
      obtain ⟨z,rfl⟩ := mem
      have coord (t) : g (j (l t)) = H.outgoing.map t.val := (hj _).trans (hx t)
      refine ⟨?_,(regularBoundary reg).mp ?_,?_⟩
      · apply cancelChart (B := B.toBody) (T := Z) hl.1.isEmbedding emb
          (hl.1.isOpen_range.mem_nhds (mem_range_self z)) (hl.2 z)
        intro n s p a ha
        have h := (mem_of_mem_nhds reg.2).2 n s (j ∘ l ∘ p) a (congrArg (j ∘ l) ha)
        rw [← Function.comp_assoc g j,← Function.comp_assoc (g ∘ j) l,
          show (g ∘ j) ∘ l = H.outgoing.map ∘ Subtype.val from funext coord] at h
        exact (facePlots H.outgoing z.val n s (Subtype.val ∘ p) a
          (congrArg Subtype.val ha)).trans h.symm
      · rw [coord]
        exact (H.outgoing.incl z.val).property
      · have h := faceNear H.outgoing _ (openPatch H i) z
        rw [← coord] at h
        filter_upwards [regularBoundaryNear reg,hg.continuous.continuousAt.eventually h]
          with y hy hm hb'
        obtain ⟨t,ht,et⟩ := hm (hy.mpr hb')
        exact ⟨_,hg.injective ((coord ⟨t,ht⟩).trans et)⟩
  obtain ⟨J,hJ⟩ := faceOfLocal (W := Z) (L := B) emb (fun x => (localInfo x).1)
    (fun x => (localInfo x).2.1) (fun x => (localInfo x).2.2)
  let S : Step F J (H.marks.get i).1 :=
    ⟨A,R,by rw [hJ]; exact keep,by rw [hJ]; exact ins⟩
  refine ⟨B,J,S,⟨_,openPatch H i,l,hl⟩,rfl,rfl,?_,?_⟩
  · intro x
    rw [hJ]
    exact (hj _).trans (hx x)
  · intro x p
    change _ ↔ l x = R.insert p
    rw [← he.injective.eq_iff,hx,hb]

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology Filter SmoothManifolds
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M}

/-- For a separated pair the second attachment can be made into an
actual first Step, including its marked smooth outgoing face. -/
theorem separatedFirst [CompactSpace W.X] [Nonempty W.X]
    (H : HandleLayer F G k q) (i : Index H) {a : Wall k q → W.X}
    (P : Attachment W Z a)
    (Q : Attachment Z H.cut (P.old ∘ F.map ∘ (H.marks.get i).1.a))
    (old : Q.old ∘ P.old = H.beforeStrip) (mark : Q.block = (H.marks.get i).2)
    (others : ∀ j, j ≠ i → (H.marks.get j).2 = Q.old ∘ P.block)
    {K J : Set H.cut.X} (ck : IsClosed K) (cj : IsClosed J) (dis : Disjoint K J)
    (pk : range (Q.old ∘ P.block) ⊆ K) (qj : range Q.block ⊆ J)
    (pc : ∀ p, Q.old (P.rounding.chart p) ∈ K) (qc : ∀ p, Q.rounding.chart p ∈ J) :
    ∃ (U : Body.{u} (d+1)) (B : Closed.{u} d) (E : Face U B)
      (S : Step F E (H.marks.get i).1) (R : Attachment U H.cut (S.glue.old ∘ a))
      (u : PatchMap M B),
      CompactSpace U.X ∧ R.old ∘ S.glue.old = H.beforeStrip ∧
      R.old ∘ S.glue.block = (H.marks.get i).2 ∧ R.block = Q.old ∘ P.block ∧
      R.rounding.zone = Q.old '' P.rounding.zone ∧
      (∀ x, x ∈ S.glue.rounding.zone ↔ R.old x ∈ Q.rounding.zone) ∧
      Disjoint (range (R.old ∘ S.glue.block)) R.rounding.zone ∧
      (∀ p, R.old (S.glue.rounding.chart p) ∈ J) ∧ u.src = patch H i ∧
      (∀ x : u.src, R.old (E.map (u.map x)) = H.outgoing.map x.val) ∧
      (∀ x : u.src, ∀ p, H.outgoing.map x.val = (H.marks.get i).2 (free p) ↔
        u.map x = S.endMap.insert p) := by
  let b := (H.marks.get i).1
  have foot : framed W (F.map ∘ b.a) :=
    ⟨b.dim,by rintro _ ⟨z,rfl⟩; exact (F.incl _).property,
      (faceEmbedding F).comp b.emb,fun z n s f x hx =>
        (b.smooth z n s f x hx).trans (facePlots F _ n s _ x (congrArg b.a hx))⟩
  obtain ⟨U,A,R,cp,base,blk,br,rz,az,sep,track⟩ := separatedSquare P Q foot ck cj dis pk qj pc qc
  have rblk : range R.block ⊆ K := br.symm ▸ pk
  have rzone : R.rounding.zone ⊆ K := by
    rw [rz]
    rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
    exact pc p
  let D := R.old ⁻¹' J
  have regular (y) (hy : y ∈ D) : RegularNear U H.cut R.old y := by
    refine ⟨R.oldEmb,?_⟩
    have h : R.old y ∉ K := Set.disjoint_right.mp dis hy
    filter_upwards [R.oldEmb.continuous.continuousAt.preimage_mem_nhds
      (ck.isOpen_compl.mem_nhds h)] with x hx
    have off : x ∉ range (A.old ∘ a) := by
      rintro ⟨z,rfl⟩
      exact hx (rblk ⟨wall z,((R.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩)
    exact ⟨oldNeighborhood R.toPushout x off,R.original x (fun t => hx (rzone t)) off⟩
  have zones : A.rounding.zone ⊆ D := by
    intro y hy
    obtain ⟨p,_,hp⟩ := (az y).mp hy
    exact show R.old y ∈ J from hp ▸ qc p
  have blocks : range A.block ⊆ D := by
    rintro _ ⟨z,rfl⟩
    exact qj ⟨z,(congrFun blk z).symm⟩
  have away (y) (hy : y ∈ D) (j) (hj : j ≠ i) :
      R.old y ∉ range (H.beforeStrip ∘ F.map ∘ (H.marks.get j).1.a) := by
    rintro ⟨z,hz⟩
    apply Set.disjoint_right.mp dis hy
    apply pk
    refine ⟨wall z,?_⟩
    rw [← others j hj]
    exact ((batchMark H.handles _ (List.get_mem _ j)).2 z).trans hz
  obtain ⟨B,E,S,u,eq,src,coord,test⟩ := isolatedStep H i A R.old R.oldEmb
    (base.trans old) (blk.trans mark) (cj.preimage R.oldEmb.continuous) zones blocks regular away
  subst A
  exact ⟨U,B,E,S,R,u,cp,base.trans old,blk.trans mark,br,rz,az,sep,track,src,coord,test⟩

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology Filter SmoothManifolds
universe u
variable {d k q : ℕ} {L M N : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {J : Face Z N}

/-- At the last lower attachment the original marking supplies the
whole inserted side and the signed seam. It suffices to identify the
kept side, including its plot test up to the rim. -/
theorem finishStep (H : HandleLayer F G k q) (i : Index H)
    {a : Framing N k q} (A : Attachment Z H.cut (J.map ∘ a.a))
    (block : A.block = (H.marks.get i).2)
    (keep : SurgeryData.complement a → M.X)
    (old : ∀ x, H.outgoing.map (keep x) = A.old (J.map x.val))
    (smooth : ∀ x, matchesAt (patchPlots N (SurgeryData.complement a))
      (charts M.smooth) keep x)
    (cover : ∀ y, y ∉ faceSet H i → y ∈ range keep) :
    ∃ S : Step J H.outgoing a, S.glue = A := by
  have ex (p : Wall q k) : ∃ y, H.outgoing.map y = A.block (free p) := by
    rw [block]
    exact freeSurvives H.handles _ (List.get_mem _ i) _ p.1.property
  choose ins hi using ex
  have face (y) : y ∈ faceSet H i ↔ y ∈ range ins := by
    rw [show faceSet H i = H.outgoing.map ⁻¹' (A.block '' freeFace k q) by
      rw [block]; rfl]
    constructor
    · rintro ⟨p,hp,ep⟩
      exact ⟨freeParam p hp,faceInj _ ((hi _).trans ep)⟩
    · rintro ⟨p,rfl⟩
      exact ⟨free p,p.1.property,(hi p).symm⟩
  have meet (x p) : keep x = ins p ↔ ∃ z : Rim k q,
      x.val = a.a (rim z) ∧ p = rim z.swap := by
    rw [← (faceInj H.outgoing).eq_iff,old,hi,A.meet]
    constructor
    · rintro ⟨t,ht,hp⟩
      have et : t.2 = (rim (t.1,p.1)).2 := congrArg (fun p : Handle k q => p.2) hp
      have ep : (rim (p.1,t.1)).2 = p.2 := congrArg Prod.fst hp
      exact ⟨(t.1,p.1),(faceInj J ht).symm.trans (congrArg a.a (Prod.ext rfl et)),
        Prod.ext rfl ep.symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨rim z,congrArg J.map hz.symm,rfl⟩
  have hk : IsEmbedding keep := by
    apply (faceEmbedding H.outgoing).of_comp_iff.mp
    rw [show H.outgoing.map ∘ keep = A.old ∘ J.map ∘ Subtype.val from funext old]
    exact A.oldEmb.comp ((faceEmbedding J).comp IsEmbedding.subtypeVal)
  have he : IsEmbedding ins := by
    apply (faceEmbedding H.outgoing).of_comp_iff.mp
    rw [show H.outgoing.map ∘ ins = A.block ∘ free from funext hi]
    let := compactSphere q
    let := diskCompact k
    let := H.cut.smooth.topologicalManifold.hausdorff
    have cf : Continuous (@free k q) := by unfold free wall; fun_prop
    exact ((A.blockEmb.continuous.comp cf).isClosedEmbedding
      (A.blockEmb.injective.comp freeInjective)).isEmbedding
  have quotient : IsQuotientMap (Sum.elim keep ins) := by
    let := N.closed.1
    let := compactSphere q
    let := diskCompact k
    let := M.smooth.topologicalManifold.hausdorff
    have : CompactSpace (SurgeryData.complement a) :=
      isCompact_iff_compactSpace.mp (Surgery.open_foot a).isClosed_compl.isCompact
    have hc := hk.continuous.sumElim he.continuous
    apply hc.isClosedMap.isQuotientMap hc
    intro y
    by_cases h : y ∈ faceSet H i
    · obtain ⟨p,hp⟩ := (face y).mp h
      exact ⟨.inr p,hp⟩
    obtain ⟨x,hx⟩ := cover y h
    exact ⟨.inl x,hx⟩
  obtain ⟨D,l,hl,hb,_,_,ran⟩ := markedPatch H i
  let R := D.step.endMap
  have coord (x : patch H i) (p) : x.val = ins p ↔ l x = R.insert p := by
    rw [← (faceInj H.outgoing).eq_iff,hi,block,hb,← D.step.newEnd,(faceInj D.after).eq_iff]
  have test (p : Wall q k) : ins p ∈ range keep ↔ R.insert p ∈ range R.keep := by
    rw [insertedRim]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨z,_,hz⟩ := (meet _ _).mp hx
      exact ⟨z,hz⟩
    · rintro ⟨z,rfl⟩
      have hz : a.a (rim z) ∈ SurgeryData.complement a := by
        rintro ⟨p,hp,ep⟩
        obtain rfl := a.emb.injective ep
        exact ne_of_lt hp z.2.property
      exact ⟨⟨_,hz⟩,(meet _ _).mpr ⟨z,rfl,rfl⟩⟩
  have inserted (x : patch H i) : x.val ∈ range ins ↔ l x ∈ range R.insert :=
    exists_congr fun p => eq_comm.trans ((coord x p).trans eq_comm)
  have kept (x : patch H i) : x.val ∈ range keep ↔ l x ∈ range R.keep := by
    by_cases h : x.val ∈ range ins
    · obtain ⟨p,hp⟩ := h
      rw [(coord _ _).mp hp.symm,← hp]
      exact test p
    exact iff_of_true (cover _ (fun t => h ((face _).mp t)))
      (keepOrInsert R _ (fun t => h ((inserted _).mpr t)))
  obtain ⟨w,g,hw,hg,sub,center,sides⟩ := shortSeam R _ hl.1.isOpen_range ran
  obtain ⟨f,hf,ef⟩ := liftProduct hl.1.isEmbedding hg
    (fun p => sub (mem_range_self p)) (fun _ y _ => hl.2 y)
  let v : Wall q k → patch H i :=
    fun p => ⟨ins p,ownFace H i ((face _).mpr (mem_range_self p))⟩
  have ev : l ∘ v = R.insert := funext fun p => (coord (v p) p).mp rfl
  refine ⟨⟨A,⟨keep,ins,hk,he,smooth,?_,meet,quotient,w,hw,Subtype.val ∘ f,?_,?_,?_⟩,
    old,hi⟩,rfl⟩
  · intro z n s p x hx
    have h := hl.2 _ n s (v ∘ p) x rfl
    rw [← Function.comp_assoc l,ev] at h
    exact (R.insertSmooth z n s p x hx).trans h.symm
  · exact ⟨(openPatch H i).isOpenEmbedding_subtypeVal.comp hf.1,hf.2⟩
  · intro p hp
    exact (coord (f p) _).mpr ((ef p).trans (center p hp))
  · intro p
    rw [Function.comp_apply,kept,inserted,ef]
    exact sides p

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology Filter SmoothManifolds
universe u
variable {d k q : ℕ} {L M N : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {J : Face Z N}

/-- Complete the last step of a reordered batch. The pre-existing
blocks must be protected from this step's zone, exactly as in Batch.add.
Old points near the new foot are compared using the two batch plot tests. -/
theorem completeLast (H : HandleLayer F G k q) (i : Index H)
    {f : W.X → Z.X} {ms : List (Mark L Z k q)} (P : Batch F k q J f ms)
    {a : Framing N k q} (A : Attachment Z H.cut (J.map ∘ a.a))
    (base : A.old ∘ f = H.beforeStrip)
    (block : A.block = (H.marks.get i).2)
    (feet : J.map ∘ a.a = f ∘ F.map ∘ (H.marks.get i).1.a)
    (tracks : ∀ m ∈ ms, ∃ j, j ≠ i ∧ (m.1,A.old ∘ m.2) = H.marks.get j)
    (all : ∀ j, j ≠ i → ∃ m ∈ ms, (m.1,A.old ∘ m.2) = H.marks.get j)
    (loc : ∀ m ∈ ms, Disjoint (range (A.old ∘ m.2)) A.rounding.zone) :
    ∃ S : Step J H.outgoing a, S.glue = A := by
  have past (y) (x)
      (hx : f (F.map x) = J.map y) (m) (hm : m ∈ ms) :
      x ∈ SurgeryData.complement m.1 := by
    rintro ⟨z,hz,rfl⟩
    exact ne_of_lt hz (visible P m hm y z hx.symm)
  have ex (y : SurgeryData.complement a) : A.old (J.map y.val) ∈ range H.outgoing.map := by
    rcases outgoingCases P y.val with ⟨x,hx⟩|⟨m,hm,p,hp,ep⟩
    · change f (F.map x) = J.map y.val at hx
      rw [← hx,show A.old (f (F.map x)) = H.beforeStrip (F.map x) from congrFun base _]
      apply oldSurvives H.handles
      intro m hm
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
      by_cases hj : j = i
      · subst j
        rintro ⟨z,hz,rfl⟩
        exact y.property ⟨z,hz,faceInj J ((congrFun feet z).trans hx)⟩
      obtain ⟨n,hn,en⟩ := all j hj
      rw [← en]
      exact past y.val x hx n hn
    · obtain ⟨j,_,ej⟩ := tracks m hm
      rw [← ep]
      have h := freeSurvives H.handles _ (List.get_mem _ j) p hp
      rw [← ej] at h
      exact h
  choose keep old using ex
  have kept : IsEmbedding keep := by
    apply (faceEmbedding H.outgoing).of_comp_iff.mp
    rw [show H.outgoing.map ∘ keep = A.old ∘ J.map ∘ Subtype.val from funext old]
    exact A.oldEmb.comp ((faceEmbedding J).comp IsEmbedding.subtypeVal)
  refine finishStep H i A block keep old ?_ ?_
  · intro y n s p x hx
    by_cases h : ∃ m ∈ ms, J.map y.val ∈ range m.2
    · obtain ⟨m,hm,z,hz⟩ := h
      have off : J.map y.val ∉ range (J.map ∘ a.a) := by
        rintro ⟨v,ev⟩
        obtain ⟨j,hj,ej⟩ := tracks m hm
        have he := (A.meet _ _).mpr (show ∃ t, (J.map ∘ a.a) t = J.map y.val ∧ wall t = wall v
          from ⟨v,ev,rfl⟩)
        apply Set.disjoint_left.mp (blocksDisjoint H j i hj)
        · rw [← ej]
          exact ⟨z,congrArg A.old hz⟩
        · rw [← block]
          exact ⟨_,he.symm⟩
      have out : A.old (J.map y.val) ∉ A.rounding.zone :=
        Set.disjoint_left.mp (loc m hm) ⟨z,congrArg A.old hz⟩
      have ht := A.original _ out off n s (J.map ∘ Subtype.val ∘ p) x
        (congrArg (J.map ∘ Subtype.val) hx)
      have eq : A.old ∘ J.map ∘ Subtype.val ∘ p = H.outgoing.map ∘ keep ∘ p :=
        funext fun t => (old _).symm
      rw [eq] at ht
      exact ((facePlots J _ n s (Subtype.val ∘ p) x rfl).trans ht).trans
        (facePlots H.outgoing _ n s (keep ∘ p) x rfl).symm
    let K : HandleLayer F J k q :=
      ⟨a.dim,Z,J,f,ms,P,id,.skip⟩
    obtain ⟨u,_,ran,coord⟩ := untouched K
    have mem : y.val ∈ range u.map := by
      rw [ran]
      rintro j ⟨z,_,hz⟩
      exact h ⟨_,List.get_mem ms j,z,hz⟩
    by_cases cp : ContinuousAt p x
    · let : Nonempty u.src := ⟨mem.choose⟩
      let l := Function.invFun u.map ∘ Subtype.val ∘ p
      have e : ∀ᶠ t in 𝓝 x, J.map (p t).val = f (F.map (l t).val) := by
        have near : range u.map ∈ 𝓝 (p x).val := hx.symm ▸ u.smooth.1.isOpen_range.mem_nhds mem
        filter_upwards [(continuous_subtype_val.continuousAt.comp cp).preimage_mem_nhds near]
          with t ht
        exact (congrArg J.map (Function.invFun_eq ht).symm).trans (coord _)
      have e' : ∀ᶠ t in 𝓝 x, H.outgoing.map (keep (p t)) = H.beforeStrip (F.map (l t).val) := by
        filter_upwards [e] with t ht
        rw [old,ht,← base]; rfl
      exact (batchOldGerm P (Subtype.val ∘ l) (Subtype.val ∘ p) e).trans
        (batchOldGerm H.handles (Subtype.val ∘ l) (keep ∘ p) e').symm
    exact iff_of_false (fun hp => cp (IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr hp.1))
      (fun hp => cp (kept.isInducing.continuousAt_iff.mpr hp.1))
  · intro y hy
    have existsPoint : H.outgoing.map y ∈ range (A.old ∘ J.map) := by
      rcases outgoingCases H.handles y with ⟨x,hx⟩|⟨m,hm,z,hz,ez⟩
      · have h (m) (hm : m ∈ ms) : x ∈ SurgeryData.complement m.1 := by
          obtain ⟨j,_,ej⟩ := tracks m hm
          rintro ⟨z,hz,rfl⟩
          have ht := visible H.handles _ (List.get_mem _ j) y z
          rw [← ej] at ht
          exact ne_of_lt hz (ht hx.symm)
        obtain ⟨w,hw⟩ := oldSurvives P x h
        exact ⟨w,(congrArg A.old hw).trans ((congrFun base _).trans hx)⟩
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
      have hj : j ≠ i := by rintro rfl; exact hy ⟨z,hz,ez⟩
      obtain ⟨n,hn,en⟩ := all j hj
      obtain ⟨w,hw⟩ := freeSurvives P n hn z hz
      rw [← en] at ez
      exact ⟨w,(congrArg A.old hw).trans ez⟩
    obtain ⟨w,hw⟩ := existsPoint
    have miss : w ∈ SurgeryData.complement a := by
      rintro ⟨z,_,rfl⟩
      have eq : H.outgoing.map y = H.beforeStrip (F.map ((H.marks.get i).1.a z)) :=
        hw.symm.trans ((congrArg A.old (congrFun feet z)).trans (congrFun base _))
      exact hy ⟨wall z,visible H.handles _ (List.get_mem _ i) y z eq,
        ((batchMark H.handles _ (List.get_mem _ i)).2 z).trans eq.symm⟩
    exact ⟨⟨w,miss⟩,faceInj _ ((old _).trans hw)⟩

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology Filter SmoothManifolds
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M}

theorem changeFoot {a b : Wall k q → W.X} (A : Attachment W Y a) (eq : a = b) :
    ∃ B : Attachment W Y b, B.old = A.old ∧ B.block = A.block ∧
      B.rounding.zone = A.rounding.zone := by
  subst b
  exact ⟨A,rfl,rfl,rfl⟩

/-- Two separated lower attachments can be interchanged as marked
steps with the original target, preserving both recorded zones. -/
theorem separatedStepsTracked [CompactSpace W.X] [Nonempty W.X]
    (H : HandleLayer F G k q) (i j : Index H) (ne : j ≠ i)
    (only : ∀ l, l ≠ i → l = j)
    (P : Attachment W Z (F.map ∘ (H.marks.get j).1.a))
    (Q : Attachment Z H.cut (P.old ∘ F.map ∘ (H.marks.get i).1.a))
    (old : Q.old ∘ P.old = H.beforeStrip) (mark : Q.block = (H.marks.get i).2)
    (other : Q.old ∘ P.block = (H.marks.get j).2)
    {K J : Set H.cut.X} (ck : IsClosed K) (cj : IsClosed J) (dis : Disjoint K J)
    (pk : range (Q.old ∘ P.block) ⊆ K) (qj : range Q.block ⊆ J)
    (pc : ∀ p, Q.old (P.rounding.chart p) ∈ K) (qc : ∀ p, Q.rounding.chart p ∈ J) :
    ∃ (U : Body.{u} (d+1)) (B : Closed.{u} d) (E : Face U B)
      (S : Step F E (H.marks.get i).1) (b : Framing B k q) (T : Step E H.outgoing b)
      (u : PatchMap M B),
      CompactSpace U.X ∧ T.glue.old ∘ S.glue.old = H.beforeStrip ∧
      T.glue.old ∘ S.glue.block = (H.marks.get i).2 ∧ T.glue.block = (H.marks.get j).2 ∧
      E.map ∘ b.a = S.glue.old ∘ F.map ∘ (H.marks.get j).1.a ∧
      Carries (oldOpen S.endMap) (H.marks.get j).1.a b.a ∧
      T.glue.rounding.zone = Q.old '' P.rounding.zone ∧
      (∀ x, x ∈ S.glue.rounding.zone ↔ T.glue.old x ∈ Q.rounding.zone) ∧
      Disjoint (range (T.glue.old ∘ S.glue.block)) T.glue.rounding.zone ∧
      (∀ p, T.glue.old (S.glue.rounding.chart p) ∈ J) ∧
      u.src = patch H i ∧
      (∀ x : u.src, T.glue.old (E.map (u.map x)) = H.outgoing.map x.val) ∧
      (∀ x : u.src, ∀ p, H.outgoing.map x.val = (H.marks.get i).2 (free p) ↔
        u.map x = S.endMap.insert p) := by
  obtain ⟨U,B,E,S,R,u,cp,base,blk,br,rz,az,sep,track,src,coord,test⟩ :=
    separatedFirst H i P Q old mark (fun l h => by rw [only l h,other]) ck cj dis pk qj pc qc
  let v := oldOpen S.endMap
  have sub : range (H.marks.get j).1.a ⊆ v.src :=
    fun _ h => Set.disjoint_left.mp (feetDisjoint H j i ne) h
  let b := pushFraming (H.marks.get j).1 v.smooth sub
  have eq : E.map ∘ b.a = S.glue.old ∘ F.map ∘ (H.marks.get j).1.a :=
    funext fun z => oldCoords S ⟨_,sub (mem_range_self z)⟩
  obtain ⟨A,eo,eb,ez⟩ := changeFoot R eq.symm
  have base' : A.old ∘ S.glue.old = H.beforeStrip := by rw [eo,base]
  have bi : A.old ∘ S.glue.block = (H.marks.get i).2 := by rw [eo,blk]
  have bj : A.block = (H.marks.get j).2 := eb.trans (br.trans other)
  have se : Disjoint (range (A.old ∘ S.glue.block)) A.rounding.zone := by rw [eo,ez]; exact sep
  have pair : ((H.marks.get i).1,A.old ∘ S.glue.block) = H.marks.get i := by rw [bi]
  obtain ⟨T,hT⟩ := completeLast H j (oneStep S).handles A base' bj eq
    (by
      intro m hm
      have em : m = ((H.marks.get i).1,S.glue.block) := List.mem_singleton.mp hm
      exact ⟨i,Ne.symm ne,em.symm ▸ pair⟩)
    (by
      intro l hl
      have el : l = i := by by_contra h; exact hl (only l h)
      subst l
      exact ⟨_,List.mem_cons_self,pair⟩)
    (by
      intro m hm
      have em : m = ((H.marks.get i).1,S.glue.block) := List.mem_singleton.mp hm
      subst m
      exact se)
  subst A
  rw [← eo] at az coord track
  exact ⟨U,B,E,S,b,T,u,cp,base',bi,bj,eq,fun z => ⟨sub (mem_range_self z),rfl⟩,
    ez.trans rz,az,se,track,src,coord,test⟩

theorem separatedSteps [CompactSpace W.X] [Nonempty W.X]
    (H : HandleLayer F G k q) (i j : Index H) (ne : j ≠ i)
    (only : ∀ l, l ≠ i → l = j)
    (P : Attachment W Z (F.map ∘ (H.marks.get j).1.a))
    (Q : Attachment Z H.cut (P.old ∘ F.map ∘ (H.marks.get i).1.a))
    (old : Q.old ∘ P.old = H.beforeStrip) (mark : Q.block = (H.marks.get i).2)
    (other : Q.old ∘ P.block = (H.marks.get j).2)
    {K J : Set H.cut.X} (ck : IsClosed K) (cj : IsClosed J) (dis : Disjoint K J)
    (pk : range (Q.old ∘ P.block) ⊆ K) (qj : range Q.block ⊆ J)
    (pc : ∀ p, Q.old (P.rounding.chart p) ∈ K) (qc : ∀ p, Q.rounding.chart p ∈ J) :
    ∃ (U : Body.{u} (d+1)) (B : Closed.{u} d) (E : Face U B)
      (S : Step F E (H.marks.get i).1) (b : Framing B k q) (T : Step E H.outgoing b)
      (u : PatchMap M B),
      CompactSpace U.X ∧ T.glue.old ∘ S.glue.old = H.beforeStrip ∧
      T.glue.old ∘ S.glue.block = (H.marks.get i).2 ∧ T.glue.block = (H.marks.get j).2 ∧
      E.map ∘ b.a = S.glue.old ∘ F.map ∘ (H.marks.get j).1.a ∧
      Carries (oldOpen S.endMap) (H.marks.get j).1.a b.a ∧
      T.glue.rounding.zone = Q.old '' P.rounding.zone ∧
      (∀ x, x ∈ S.glue.rounding.zone ↔ T.glue.old x ∈ Q.rounding.zone) ∧
      Disjoint (range (T.glue.old ∘ S.glue.block)) T.glue.rounding.zone ∧
      u.src = patch H i ∧
      (∀ x : u.src, T.glue.old (E.map (u.map x)) = H.outgoing.map x.val) ∧
      (∀ x : u.src, ∀ p, H.outgoing.map x.val = (H.marks.get i).2 (free p) ↔
        u.map x = S.endMap.insert p) := by
  obtain ⟨U,B,E,S,b,T,u,cp,base,bi,bj,eq,c,z,az,se,_,rest⟩ :=
    separatedStepsTracked H i j ne only P Q old mark other ck cj dis pk qj pc qc
  exact ⟨U,B,E,S,b,T,u,cp,base,bi,bj,eq,c,z,az,se,rest⟩

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M N : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {J : Face Z N}
  {f : W.X → Y.X} {ms : List (Mark L Y k q)}

/-- A factorization before any regular strip. Full block equations let us
retain all later locality proofs when extending this factorization. -/
def ExactSplit (b : Batch F k q G f ms) (a : Framing L k q) (h : Handle k q → Y.X) : Prop :=
  ∃ (U : Body.{u} (d+1)) (X : Closed.{u} d) (E : Face U X)
    (S : Step F E a) (g : U.X → Y.X) (rs : List (Mark X Y k q))
    (r : Batch E k q G g rs),
    g ∘ S.glue.old = f ∧ g ∘ S.glue.block = h ∧
    (∀ m ∈ ms, m.1 ≠ a → ∃ n ∈ rs, n.2 = m.2 ∧
      E.map ∘ n.1.a = S.glue.old ∘ F.map ∘ m.1.a ∧ zone r n.1 ⊆ zone b m.1) ∧
    ∀ n ∈ rs, ∃ m ∈ ms, m.1 ≠ a ∧ n.2 = m.2 ∧
      E.map ∘ n.1.a = S.glue.old ∘ F.map ∘ m.1.a

theorem splitAdd (w : Wall k q) (b : Batch F k q G f ms) (a : Framing L k q) (h : Handle k q → Y.X)
    (mem : (a,h) ∈ ms) (hs : ExactSplit b a h)
    (c : Framing L k q) (e : Framing M k q) (T : Step G J e)
    (tr : G.map ∘ e.a = f ∘ F.map ∘ c.a)
    (ap : ∀ m ∈ ms, Disjoint (range c.a) (range m.1.a))
    (loc : ∀ m ∈ ms, Disjoint (range (T.glue.old ∘ m.2)) T.glue.rounding.zone) :
    ExactSplit (.add b c e T tr ap loc) a (T.glue.old ∘ h) := by
  obtain ⟨U,X,E,S,g,rs,r,base,blk,forward,back⟩ := hs
  have sub : range c.a ⊆ (oldOpen S.endMap).src :=
    fun _ hx => Set.disjoint_left.mp (ap _ mem) hx
  let l := pushFraming c (oldOpen S.endMap).smooth sub
  have el : E.map ∘ l.a = S.glue.old ∘ F.map ∘ c.a :=
    funext fun z => oldCoords S ⟨_,sub (mem_range_self z)⟩
  have tr' : G.map ∘ e.a = g ∘ E.map ∘ l.a := by
    rw [tr,el,← base,Function.comp_assoc]
  have sep (n) (hn : n ∈ rs) : Disjoint (range l.a) (range n.1.a) := by
    obtain ⟨m,hm,_,_,eq⟩ := back n hn
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have he := (congrFun eq y).symm.trans ((congrArg E.map hy).trans (congrFun el x))
    exact Set.disjoint_left.mp (ap m hm) (mem_range_self x)
      ⟨y,faceInj F (S.glue.oldEmb.injective he)⟩
  have away (n) (hn : n ∈ rs) :
      Disjoint (range (T.glue.old ∘ n.2)) T.glue.rounding.zone := by
    obtain ⟨m,hm,_,eq,_⟩ := back n hn
    rw [eq]
    exact loc _ hm
  let R := Batch.add r l e T tr' sep away
  refine ⟨U,X,E,S,_,_,R,congrArg (T.glue.old ∘ ·) base,congrArg (T.glue.old ∘ ·) blk,?_,?_⟩
  · intro m hm ne
    rcases List.mem_cons.mp hm with rfl|hm
    · refine ⟨_,List.mem_cons_self,rfl,el,?_⟩
      intro x hx
      rcases (show x ∈ T.glue.old '' zone r l ∪
          {y | l = l ∧ y ∈ T.glue.rounding.zone} from hx) with ⟨y,hy,_⟩|hy
      · have empty : ∀ {B : Body.{u} (d+1)} {D : Closed.{u} d} {K : Face B D}
            {v ns} (p : Batch E k q K v ns),
            (∀ n ∈ ns, n.1 ≠ l) → zone p l = ∅ := by
          intro B D K v ns p
          induction p with
          | start => intro; rfl
          | add prev c' e' T' tr'' ap' loc' ih =>
            intro hh
            have hn : c' ≠ l := hh _ List.mem_cons_self
            rw [zone,ih (fun n hmem => hh _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem)))]
            simp [hn]
        have absent (n) (hn : n ∈ rs) : n.1 ≠ l := by
          intro eq
          obtain ⟨m,hm,_,_,_⟩ := back n hn
          have hz := sep n hn
          rw [eq] at hz
          exact Set.disjoint_left.mp hz (mem_range_self w) (mem_range_self w)
        rw [empty r absent] at hy
        exact False.elim hy
      · exact Or.inr ⟨rfl,hy.2⟩
    · obtain ⟨m,hm',rfl⟩ := List.mem_map.mp hm
      obtain ⟨n,hn,eq,foot,inc⟩ := forward _ hm' ne
      refine ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hn),
        congrArg (T.glue.old ∘ ·) eq,foot,?_⟩
      intro x hx
      rcases (show x ∈ T.glue.old '' zone r n.1 ∪
          {y | l = n.1 ∧ y ∈ T.glue.rounding.zone} from hx) with ⟨y,hy,ey⟩|hy
      · exact Or.inl ⟨y,inc hy,ey⟩
      · have hz := sep n hn
        rw [hy.1] at hz
        exact False.elim (Set.disjoint_left.mp hz (mem_range_self w) (mem_range_self w))
  · intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · refine ⟨_,List.mem_cons_self,?_,rfl,el⟩
      intro he
      have hz : Disjoint (range c.a) (range a.a) := ap _ mem
      change c = a at he
      rw [he] at hz
      exact Set.disjoint_left.mp hz (mem_range_self w) (mem_range_self w)
    · obtain ⟨n,hn',rfl⟩ := List.mem_map.mp hn
      obtain ⟨m,hm,ne,eq,foot⟩ := back n hn'
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hm),ne,
        congrArg (T.glue.old ∘ ·) eq,foot⟩

theorem splitStart [CompactSpace W.X]
    (df : IsDiffeomorphism W.smooth Y.smooth f)
    (ran : range G.map = range (f ∘ F.map))
    (a : Framing L k q) (e : Framing M k q) (T : Step G J e)
    (tr : G.map ∘ e.a = f ∘ F.map ∘ a.a) (ap loc) :
    ExactSplit (.add (.start G f df ran) a e T tr ap loc) a T.glue.block := by
  let b : Batch F k q J (T.glue.old ∘ f) [(a,T.glue.block)] :=
    .add (.start G f df ran) a e T tr ap loc
  let H : HandleLayer F J k q := ⟨a.dim,Z,J,_,_,b,id,.skip⟩
  let i : Index H := ⟨0,by exact Nat.zero_lt_one⟩
  obtain ⟨A,old,block,_⟩ := pullSource (F := F) (a := a) T f df tr
  obtain ⟨S,eq⟩ := completeLast H i (.start F id (identityDiffeo W) rfl) (a := a)
    A old block rfl (by simp) (by
      intro j hj
      exact False.elim (hj (Subsingleton.elim (α := Fin 1) j i))) (by simp)
  refine ⟨Z,N,J,S,id,[],.start J id (identityDiffeo Z) rfl,?_,?_,?_,by simp⟩
  · rw [eq]; exact old
  · rw [eq]; exact block
  · intro m hm ne
    have em : m = (a,T.glue.block) := List.mem_singleton.mp hm
    exact (ne (congrArg Prod.fst em)).elim

theorem splitEarliest [CompactSpace W.X] (w : Wall k q) (b : Batch F k q G f ms)
    (a : Framing L k q) (h : Handle k q → Y.X) (first : ms.getLast? = some (a,h)) :
    ExactSplit b a h := by
  induction b with
  | start => simp at first
  | @add X D K g ls prev Y M G c e T tr ap loc ih =>
    by_cases hl : ls = []
    ·
      subst ls
      cases prev with
      | start _ _ df ran =>
        simp only [List.map_nil,List.getLast?_singleton,Option.some.injEq,Prod.mk.injEq] at first
        obtain ⟨rfl,rfl⟩ := first
        exact splitStart df ran c e T tr ap loc
    ·
      rw [List.getLast?_cons_of_ne_nil (by simp [hl]),List.getLast?_map] at first
      obtain ⟨⟨a',h'⟩,ha,eq⟩ := Option.map_eq_some_iff.mp first
      change (a',T.glue.old ∘ h') = (a,h) at eq
      cases eq
      exact splitAdd w prev a h' (List.mem_of_getLast? ha) (ih h' ha) c e T tr ap loc

theorem blockIndex (H : HandleLayer F G k q) {i j : Index H}
    (eq : (H.marks.get i).2 = (H.marks.get j).2) : i = j := by
  by_contra ne
  have hd := blocksDisjoint H i j ne
  rw [eq] at hd
  let z : Handle k q := (⟨0,by simp⟩,⟨0,by simp⟩)
  exact Set.disjoint_left.mp hd (mem_range_self z) (mem_range_self z)

theorem labelSplit (w : Wall k q) (H : HandleLayer F G k q) (i : Index H)
    (hs : ExactSplit H.handles (H.marks.get i).1 (H.marks.get i).2) :
    let I := {j : Index H // j ≠ i}
    ∃ (U : Body.{u} (d+1)) (X : Closed.{u} d) (E : Face U X)
      (S : Step F E (H.marks.get i).1) (g : U.X → H.cut.X)
      (rs : List (Mark X H.cut k q)) (r : Batch E k q H.outgoing g rs)
      (α : I ≃ Fin rs.length),
      g ∘ S.glue.old = H.beforeStrip ∧ g ∘ S.glue.block = (H.marks.get i).2 ∧
      ∀ j : I, (rs.get (α j)).2 = (H.marks.get j.val).2 ∧
        E.map ∘ (rs.get (α j)).1.a = S.glue.old ∘ F.map ∘ (H.marks.get j.val).1.a ∧
        zone r (rs.get (α j)).1 ⊆ zone H.handles (H.marks.get j.val).1 := by
  intro I
  obtain ⟨U,X,E,S,g,rs,r,base,blk,forward,back⟩ := hs
  let R : HandleLayer E H.outgoing k q := ⟨H.dim,H.cut,H.outgoing,g,rs,r,id,.skip⟩
  have ex (j : I) : ∃ l : Fin rs.length, (rs.get l).2 = (H.marks.get j.val).2 ∧
      E.map ∘ (rs.get l).1.a = S.glue.old ∘ F.map ∘ (H.marks.get j.val).1.a ∧
      zone r (rs.get l).1 ⊆ zone H.handles (H.marks.get j.val).1 := by
    have ne : (H.marks.get j.val).1 ≠ (H.marks.get i).1 := by
      intro eq
      have hd := feetDisjoint H j.val i j.property
      rw [eq] at hd
      exact Set.disjoint_left.mp hd (mem_range_self w) (mem_range_self w)
    obtain ⟨n,hn,h⟩ := forward _ (List.get_mem _ j.val) ne
    obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hn
    exact ⟨l,h⟩
  choose α ha using ex
  have inj : Function.Injective α := by
    intro x y he
    apply Subtype.ext
    apply blockIndex H
    rw [← (ha x).1,← (ha y).1,he]
  have sur : Function.Surjective α := by
    intro l
    obtain ⟨m,hm,ne,eq,_⟩ := back _ (List.get_mem _ l)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
    let x : I := ⟨j,fun h => ne (by rw [h])⟩
    exact ⟨x,blockIndex R ((ha x).1.trans eq.symm)⟩
  exact ⟨U,X,E,S,g,rs,r,Equiv.ofBijective α ⟨inj,sur⟩,base,blk,ha⟩

theorem isolateOfExact :
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, ∀ (_hk : 1 ≤ k), k < d →
  ∀ (P : TwoLayer C k) (_m : Matching P.lower P.upper) (i : Index P.lower),
  let H := P.lower
  let F := P.initial.outgoing
  let I := {j : Index H // j ≠ i}
  let q := d+1-k
  ExactSplit H.handles (H.marks.get i).1 (H.marks.get i).2 →
  ∃ (U : Body.{u} (d+1)) (X : Closed.{u} d) (E : Face U X)
    (S : Step F E (H.marks.get i).1) (f : U.X → H.cut.X)
    (ms : List (Mark X H.cut k q)) (p : Batch E k q H.outgoing f ms)
    (α : I ≃ Fin ms.length),
    let R : HandleLayer E H.outgoing k q := ⟨H.dim,H.cut,H.outgoing,f,ms,p,id,.skip⟩
    f ∘ S.glue.old ∘ P.initial.incoming.map = H.beforeStrip ∘ P.initial.incoming.map ∧
    (∀ y : P.middle.X, ∀ w : Wall q k,
      H.outgoing.map y = (H.marks.get i).2 (free w) ↔
      H.outgoing.map y = f (S.glue.block (free w))) ∧
    (∀ j : I, E.map ∘ (ms.get (α j)).1.a =
      S.glue.old ∘ F.map ∘ (H.marks.get j.val).1.a) ∧
    (∀ j : I, ∀ y : P.middle.X, ∀ z ∈ freeFace k q,
      H.outgoing.map y = (H.marks.get j.val).2 z ↔
      H.outgoing.map y = (ms.get (α j)).2 z) ∧
    ∀ j : I, collarSet R (α j) ⊆ faceSet H j.val ∪ collarSet H j.val := by
  intro d k A B C hk _ P _ i H F I q hs
  let w : Wall k q := (⟨PiLp.single 2 (⟨0,hk⟩ : Fin k) (1 : ℝ),
      by rw [PiLp.norm_single]; simp⟩,⟨0,by simp⟩)
  obtain ⟨U,X,E,S,g,rs,r,α,base,blk,h⟩ :=
    labelSplit w H i hs
  refine ⟨U,X,E,S,g,rs,r,α,?_⟩
  intro R
  refine ⟨congrArg (· ∘ P.initial.incoming.map) base,?_,fun j => (h j).2.1,?_,?_⟩
  · intro y z
    rw [← blk]
    rfl
  · intro j y z _
    rw [(h j).1]
  · intro j x hx
    exact Or.inr ((h j).2.2 hx)

/-- The full isolation conclusion when the selected handle was attached
first, including the case of an arbitrary initial change of coordinates. -/
theorem isolateEarliest :
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, ∀ (_hk : 1 ≤ k), k < d →
  ∀ (P : TwoLayer C k) (_m : Matching P.lower P.upper) (i : Index P.lower),
  let H := P.lower
  let F := P.initial.outgoing
  let I := {j : Index H // j ≠ i}
  let q := d+1-k
  H.marks.getLast? = some (H.marks.get i) →
  ∃ (U : Body.{u} (d+1)) (X : Closed.{u} d) (E : Face U X)
    (S : Step F E (H.marks.get i).1) (f : U.X → H.cut.X)
    (ms : List (Mark X H.cut k q)) (p : Batch E k q H.outgoing f ms)
    (α : I ≃ Fin ms.length),
    let R : HandleLayer E H.outgoing k q := ⟨H.dim,H.cut,H.outgoing,f,ms,p,id,.skip⟩
    f ∘ S.glue.old ∘ P.initial.incoming.map = H.beforeStrip ∘ P.initial.incoming.map ∧
    (∀ y : P.middle.X, ∀ w : Wall q k,
      H.outgoing.map y = (H.marks.get i).2 (free w) ↔
      H.outgoing.map y = f (S.glue.block (free w))) ∧
    (∀ j : I, E.map ∘ (ms.get (α j)).1.a =
      S.glue.old ∘ F.map ∘ (H.marks.get j.val).1.a) ∧
    (∀ j : I, ∀ y : P.middle.X, ∀ z ∈ freeFace k q,
      H.outgoing.map y = (H.marks.get j.val).2 z ↔
      H.outgoing.map y = (ms.get (α j)).2 z) ∧
    ∀ j : I, collarSet R (α j) ⊆ faceSet H j.val ∪ collarSet H j.val := by
  intro d k A B C hk kd P m i H F I q first
  let w : Wall k q := (⟨PiLp.single 2 (⟨0,hk⟩ : Fin k) (1 : ℝ),
      by rw [PiLp.norm_single]; simp⟩,⟨0,by simp⟩)
  let := P.initial.compact
  exact isolateOfExact hk kd P m i (splitEarliest w H.handles _ _ first)

/-- Swapping a separated pair puts the factorization in the form needed
for extending it through an arbitrary suffix. -/
theorem splitSeparatedPair (w : Wall k q) [CompactSpace W.X] [Nonempty W.X]
    (H : HandleLayer F G k q) (i j : Index H) (ne : j ≠ i)
    (only : ∀ l, l ≠ i → l = j)
    (P : Attachment W Z (F.map ∘ (H.marks.get j).1.a))
    (Q : Attachment Z H.cut (P.old ∘ F.map ∘ (H.marks.get i).1.a))
    (old : Q.old ∘ P.old = H.beforeStrip) (mark : Q.block = (H.marks.get i).2)
    (other : Q.old ∘ P.block = (H.marks.get j).2)
    {K J : Set H.cut.X} (ck : IsClosed K) (cj : IsClosed J) (dis : Disjoint K J)
    (pk : range (Q.old ∘ P.block) ⊆ K) (qj : range Q.block ⊆ J)
    (pc : ∀ p, Q.old (P.rounding.chart p) ∈ K) (qc : ∀ p, Q.rounding.chart p ∈ J)
    (tracked : Q.old '' P.rounding.zone ⊆ zone H.handles (H.marks.get j).1) :
    ExactSplit H.handles (H.marks.get i).1 (H.marks.get i).2 := by
  obtain ⟨U,B,E,S,b,T,_,_,base,blk,other',foot,_,z,_,_⟩ :=
    separatedSteps H i j ne only P Q old mark other ck cj dis pk qj pc qc
  have hn : (H.marks.get j).1 ≠ (H.marks.get i).1 := by
    intro eq
    have hd := feetDisjoint H j i ne
    rw [eq] at hd
    exact Set.disjoint_left.mp hd (mem_range_self w) (mem_range_self w)
  refine ⟨U,B,E,S,_,_,(oneStep T).handles,base,blk,?_,?_⟩
  · intro m hm h
    obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hm
    have el := only l (fun he => h (by rw [he]))
    rw [el]
    refine ⟨(b,T.glue.block),List.mem_cons_self,other',foot,?_⟩
    intro x hx
    have hz : x ∈ T.glue.rounding.zone := by
      rcases (show x ∈ T.glue.old '' (∅ : Set U.X) ∪
          {y | b = b ∧ y ∈ T.glue.rounding.zone} from hx) with ⟨y,hy,_⟩|hy
      · exact False.elim hy
      · exact hy.2
    exact tracked (z ▸ hz)
  · intro n hn'
    have en : n = (b,T.glue.block) := List.mem_singleton.mp hn'
    subst n
    exact ⟨_,List.get_mem _ j,hn,other',foot⟩

theorem batchCompact [CompactSpace W.X] (b : Batch F k q G f ms) : CompactSpace Y.X := by
  induction b with
  | start G f hf _ =>
    obtain ⟨p,sur⟩ := diffeoProduct (Y := W) hf
    exact isCompact_univ_iff.mp (sur.range_eq ▸ isCompact_range p.1.continuous)
  | add prev a e T tr ap loc ih => exact compactStep T

/-- Closed neighborhoods of the whole blocks can be kept disjoint in
the body, with the prescribed control on their outgoing traces. -/
theorem localizedBlocks [CompactSpace W.X] (H : HandleLayer F G k q)
    (D : Set W.X) (cp : IsCompact D) (away : Disjoint D (range F.map)) :
    ∃ O : Index H → Set H.cut.X,
      (∀ i, IsOpen (O i) ∧ range (H.marks.get i).2 ⊆ O i ∧
        Disjoint (closure (O i)) (H.beforeStrip '' D) ∧
        H.outgoing.map ⁻¹' closure (O i) ⊆ faceSet H i ∪ collarSet H i) ∧
      Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j))) := by
  let := batchCompact H.handles
  let := H.cut.smooth.topologicalManifold.hausdorff
  let := M.closed.1
  let := diskCompact k
  let := diskCompact q
  let A (i : Index H) := range (H.marks.get i).2
  let B (i : Index H) := H.outgoing.map '' (interior (faceSet H i ∪ collarSet H i))ᶜ
  let C := H.beforeStrip '' D
  have cl (i) : IsClosed (A i) :=
    (isCompact_range (batchMark H.handles _ (List.get_mem _ i)).1.continuous).isClosed
  have cb (i) : IsClosed (B i) :=
    (isOpen_interior.isClosed_compl.isCompact.image (faceEmbedding H.outgoing).continuous).isClosed
  have cc : IsClosed C := (cp.image (batchContinuous H.handles)).isClosed
  have pass (i) : ∃ O, IsOpen O ∧ A i ⊆ O ∧ closure O ⊆
      (Cᶜ ∩ (B i)ᶜ) ∩ (⋂ j : Index H, ⋂ (_ : j ≠ i), (A j)ᶜ) := by
    apply normal_exists_closure_subset (cl i)
      ((cc.isOpen_compl.inter (cb i).isOpen_compl).inter
        (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => (cl j).isOpen_compl))
    rintro _ ⟨p,rfl⟩
    refine ⟨⟨?_,?_⟩,mem_iInter.mpr fun j => mem_iInter.mpr fun h =>
      Set.disjoint_left.mp (blocksDisjoint H i j h.symm) (mem_range_self p)⟩
    · rintro ⟨x,hx,eq⟩
      obtain ⟨z,hz,_⟩ := (batchMeet H.handles _ (List.get_mem _ i) x p).mp eq
      exact Set.disjoint_left.mp away hx ⟨_,hz⟩
    · rintro ⟨x,hx,eq⟩
      exact hx (faceNeighborhood H i ⟨p,visibleBlock H.handles _ (List.get_mem _ i) x p eq,eq.symm⟩)
  choose O op sub bound using pass
  have shrink (i) := normal_exists_closure_subset (cl i)
    ((op i).inter (isOpen_iInter_of_finite fun j : Index H =>
      isOpen_iInter_of_finite fun _ : j ≠ i => (isClosed_closure (s := O j)).isOpen_compl))
    (by
      intro x hx
      refine ⟨sub i hx,mem_iInter.mpr fun j => mem_iInter.mpr fun h => ?_⟩
      exact fun h' => mem_iInter₂.mp (bound j h').2 i h.symm hx)
  choose U hu su bu using shrink
  refine ⟨U,fun i => ⟨hu i,su i,Set.disjoint_left.mpr fun _ hx =>
    (bound i (subset_closure (bu i hx).1)).1.1,?_⟩,?_⟩
  · intro x hx
    apply interior_subset
    by_contra h
    exact (bound i (subset_closure (bu i hx).1)).1.2 ⟨x,h,rfl⟩
  · exact fun i j h => Set.disjoint_left.mpr fun x hx hy =>
      mem_iInter₂.mp (bu i hx).2 j h.symm (subset_closure (bu j hy).1)

/-- Uniform small squares in the original angle coordinates lie in
any prescribed open neighborhood of the transported block. -/
theorem smallSquares {a : Wall k q → W.X} (P : Attachment W Y a)
    {X : Type*} [TopologicalSpace X] {g : Y.X → X} (cg : Continuous g)
    {O : Set X} (op : IsOpen O) (sub : range (g ∘ P.block) ⊆ O) :
    let R := P.rounding
    ∃ δ : ℝ, 0 < δ ∧ δ < R.support ∧ ∀ z : Rim k q, ∀ p : angle R.radius,
      p.val ∈ square δ → g (R.chart (z,R.change p)) ∈ O := by
  intro R
  let := compactSphere k
  let := compactSphere q
  have hr := R.pos.trans R.small
  let o : angle R.radius := ⟨(0,0),by simp [angle,square,hr]⟩
  let j : Rim k q × angle R.radius → X := fun x => g (R.chart (x.1,R.change x.2))
  have cj : Continuous j := cg.comp (R.product.1.continuous.comp
    (continuous_fst.prodMk (R.change.continuous.comp continuous_snd)))
  have h : (univ : Set (Rim k q)) ×ˢ ({o} : Set _) ⊆ j ⁻¹' O := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    obtain rfl : t = o := ht
    let u : quadrant R.radius := ⟨(0,0),by simp [quadrant,square,hr]⟩
    exact sub ⟨_,congrArg g (R.blockChart (z,u))⟩
  obtain ⟨A,B,_,bo,ha,hb,hab⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (op.preimage cj) h
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (bo.mem_nhds (hb (mem_singleton o)))
  obtain ⟨ε,he,he'⟩ := exists_between (lt_min hδ R.pos)
  refine ⟨ε,he,(lt_min_iff.mp he').2,fun z p hp => hab (a := (z,p)) ⟨ha (mem_univ _),hd ?_⟩⟩
  rw [Metric.mem_ball,Subtype.dist_eq]
  change dist p.val (0 : Plane) < δ
  rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (max_lt hp.1 hp.2).trans (lt_min_iff.mp he').1

end JointTopology.ReorderData.Lower

namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {f : W.X → Y.X} {ms : List (Mark L Y k q)}

def Stage.through {a : Framing L k q} (A : Stage F a) :=
  Batch.add A.pre a A.foot A.step A.coord A.apart A.localZone

/-- Locate the original attachment and carry both its footprint in the
body and a factorization of the prefix through all subsequent steps. -/
theorem markedStage (w : Wall k q) (b : Batch F k q G f ms) (m : Mark L Y k q) (hm : m ∈ ms) :
    ∃ (A : Stage F m.1) (g : A.cut.X → Y.X),
      IsEmbedding g ∧ g ∘ A.step.glue.old ∘ A.base = f ∧
      g ∘ A.step.glue.block = m.2 ∧
      g '' A.step.glue.rounding.zone ⊆ zone b m.1 ∧
      (ExactSplit A.through m.1 A.step.glue.block → ExactSplit b m.1 m.2) := by
  induction b with
  | start => simp at hm
  | @add X N E u ns p Y M G c e T tr ap loc ih =>
    rcases List.mem_cons.mp hm with rfl|hm
    · let A : Stage F c := ⟨X,N,E,u,ns,p,Y,M,G,e,T,tr,ap,loc⟩
      refine ⟨A,id,IsEmbedding.id,rfl,rfl,?_,fun h => h⟩
      rintro _ ⟨x,hx,rfl⟩
      exact Or.inr ⟨rfl,hx⟩
    · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
      obtain ⟨A,g,emb,base,blk,inc,extend⟩ := ih n hn
      refine ⟨A,T.glue.old ∘ g,T.glue.oldEmb.comp emb,
        congrArg (T.glue.old ∘ ·) base,congrArg (T.glue.old ∘ ·) blk,?_,?_⟩
      · rintro _ ⟨x,hx,rfl⟩
        exact Or.inl ⟨_,inc ⟨x,hx,rfl⟩,rfl⟩
      · intro h
        exact splitAdd w p n.1 n.2 hn (extend h) c e T tr ap loc

/-- Simultaneous neighborhoods and small angle squares at the actual
stages, with the incoming end and all outgoing markings controlled.
No change of the given smooth structures is asserted here. -/
theorem localizedStages [CompactSpace W.X] (w : Wall k q) (H : HandleLayer F G k q)
    (D : Set W.X) (cp : IsCompact D) (away : Disjoint D (range F.map)) :
    ∃ O : Index H → Set H.cut.X,
      Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j))) ∧
      ∀ i, IsOpen (O i) ∧ range (H.marks.get i).2 ⊆ O i ∧
        Disjoint (closure (O i)) (H.beforeStrip '' D) ∧
        H.outgoing.map ⁻¹' closure (O i) ⊆ faceSet H i ∪ collarSet H i ∧
        ∃ (A : Stage F (H.marks.get i).1) (g : A.cut.X → H.cut.X),
          let R := A.step.glue.rounding
          IsEmbedding g ∧ g ∘ A.step.glue.old ∘ A.base = H.beforeStrip ∧
          g ∘ A.step.glue.block = (H.marks.get i).2 ∧
          g '' R.zone ⊆ zone H.handles (H.marks.get i).1 ∧
          (ExactSplit A.through (H.marks.get i).1 A.step.glue.block →
            ExactSplit H.handles (H.marks.get i).1 (H.marks.get i).2) ∧
          ∃ δ : ℝ, 0 < δ ∧ δ < R.support ∧ ∀ z : Rim k q, ∀ p : angle R.radius,
            p.val ∈ square δ → g (R.chart (z,R.change p)) ∈ O i := by
  obtain ⟨O,hO,dis⟩ := localizedBlocks H D cp away
  refine ⟨O,dis,?_⟩
  intro i
  obtain ⟨op,sub,sep,control⟩ := hO i
  obtain ⟨A,g,emb,base,blk,inc,extend⟩ := markedStage w H.handles _ (List.get_mem _ i)
  refine ⟨op,sub,sep,control,A,g,emb,base,blk,inc,extend,?_⟩
  exact smallSquares A.step.glue emb.continuous op (by rw [blk]; exact sub)

end JointTopology.ReorderData.Lower


namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M N D : Closed.{u} d} {W Y Z V : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {E : Face Z N} {B : Face V D}
  {f : W.X → Y.X} {ms : List (Mark L Y k q)}

/-- All blocks and whole rounding charts, transported to the last body. -/
def footprint {Y : Body.{u} (d+1)} {M : Closed.{u} d} {G : Face Y M}
    {f ms} (b : Batch F k q G f ms) : Set Y.X :=
  match b with
  | .start _ _ _ _ => ∅
  | .add p _ _ S _ _ _ =>
    S.glue.old '' footprint p ∪ range S.glue.block ∪ range S.glue.rounding.chart

theorem markFootprint (b : Batch F k q G f ms) (m) (hm : m ∈ ms) :
    range m.2 ⊆ footprint b := by
  induction b with
  | start => simp at hm
  | add p a e S tr ap loc ih =>
    rcases List.mem_cons.mp hm with rfl|hm
    · exact fun _ hx => Or.inl (Or.inr hx)
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    rintro _ ⟨x,rfl⟩
    exact Or.inl (Or.inl ⟨_,ih n hn (mem_range_self x),rfl⟩)

theorem liftFoot (b : Batch F k q G f ms) (a : Framing L k q)
    (ap : ∀ m ∈ ms, Disjoint (range a.a) (range m.1.a)) :
    ∃ e : Framing M k q, G.map ∘ e.a = f ∘ F.map ∘ a.a := by
  let H : HandleLayer F G k q := ⟨a.dim,Y,G,f,ms,b,id,.skip⟩
  obtain ⟨u,src,_,eq⟩ := untouched H
  have sub : range a.a ⊆ u.src := by
    rw [src]
    exact fun _ hx j => Set.disjoint_left.mp (ap _ (List.get_mem ms j)) hx
  exact ⟨pushFraming a u.smooth sub,funext fun z => eq ⟨_,sub (mem_range_self z)⟩⟩

theorem recastFoot {a b : Wall k q → Y.X} (A : Attachment Y Z a) (eq : a = b) :
    ∃ Q : Attachment Y Z b, Q.old = A.old ∧ Q.block = A.block ∧
      Q.rounding.zone = A.rounding.zone ∧ range Q.rounding.chart = range A.rounding.chart := by
  subst b
  exact ⟨A,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1200000 in
theorem interchange [CompactSpace Y.X] (w : Wall k q)
    {c a : Framing M k q} {e : Framing N k q}
    (P : Step G E c) (Q : Step E B e)
    (tr : E.map ∘ e.a = P.glue.old ∘ G.map ∘ a.a)
    (ap : Disjoint (range a.a) (range c.a))
    {K J : Set V.X} (ck : IsClosed K) (cj : IsClosed J) (dis : Disjoint K J)
    (pk : range (Q.glue.old ∘ P.glue.block) ⊆ K)
    (qj : range Q.glue.block ⊆ J)
    (pc : ∀ p, Q.glue.old (P.glue.rounding.chart p) ∈ K)
    (qc : ∀ p, Q.glue.rounding.chart p ∈ J) :
    ∃ (U : Body.{u} (d+1)) (X : Closed.{u} d) (I : Face U X)
      (S : Step G I a) (l : Framing X k q) (T : Step I B l),
      T.glue.old ∘ S.glue.old = Q.glue.old ∘ P.glue.old ∧
      T.glue.old ∘ S.glue.block = Q.glue.block ∧
      T.glue.block = Q.glue.old ∘ P.glue.block ∧
      I.map ∘ l.a = S.glue.old ∘ G.map ∘ c.a ∧
      T.glue.rounding.zone = Q.glue.old '' P.glue.rounding.zone ∧
      Disjoint (range (T.glue.old ∘ S.glue.block)) T.glue.rounding.zone ∧
      ∀ p, T.glue.old (S.glue.rounding.chart p) ∈ J := by
  let : Nonempty Y.X := ⟨G.map (a.a w)⟩
  have loc : Disjoint (range (Q.glue.old ∘ P.glue.block)) Q.glue.rounding.zone :=
    dis.mono pk (by rintro _ ⟨p,_,rfl⟩; exact qc p)
  let p := Batch.add (oneStep P).handles a e Q tr
    (by intro m hm; obtain rfl := List.mem_singleton.mp hm; exact ap)
    (by intro m hm; obtain rfl := List.mem_singleton.mp hm; exact loc)
  let H : HandleLayer G B k q := ⟨a.dim,V,B,_,_,p,id,.skip⟩
  let i : Index H := ⟨0,by change 0 < 2; decide⟩
  let j : Index H := ⟨1,by change 1 < 2; decide⟩
  have only : ∀ l : Index H, l ≠ i → l = j := by
    change ∀ l : Fin 2, l ≠ 0 → l = 1
    decide
  obtain ⟨R,eo,eb,_,ec⟩ := recastFoot Q.glue tr
  have sub : range R.rounding.chart ⊆ J := by
    rw [ec]
    rintro _ ⟨x,rfl⟩
    exact qc x
  obtain ⟨U,X,I,S,l,T,_,_,base,blk,other,foot,_,zoneEq,_,away,track,_⟩ :=
    separatedStepsTracked H i j (by exact Fin.ne_of_val_ne (by decide : (1:ℕ) ≠ 0))
      only P.glue R (congrArg (· ∘ P.glue.old) eo) eb
      (congrArg (· ∘ P.glue.block) eo) ck cj dis
      (by rw [eo]; exact pk) (by rw [eb]; exact qj)
      (by rw [eo]; exact pc) (fun x => sub (mem_range_self x))
  rw [eo] at zoneEq
  exact ⟨U,X,I,S,l,T,base,blk,other,foot,zoneEq,away,track⟩

theorem transferSplit {g : W.X → Y.X} {ns : List (Mark L Y k q)}
    {b : Batch F k q G f ms} {p : Batch F k q G g ns}
    {a : Framing L k q} {h : Handle k q → Y.X}
    (hs : ExactSplit p a h) (eq : g = f)
    (same : ∀ m, m ∈ ns ↔ m ∈ ms)
    (sub : ∀ c, c ≠ a → zone p c ⊆ zone b c) :
    ExactSplit b a h := by
  obtain ⟨U,X,I,S,r,rs,R,base,blk,fw,bw⟩ := hs
  refine ⟨U,X,I,S,r,rs,R,base.trans eq,blk,?_,?_⟩
  · intro m hm ne
    obtain ⟨n,hn,e,t,z⟩ := fw m ((same m).mpr hm) ne
    exact ⟨n,hn,e,t,z.trans (sub _ ne)⟩
  · intro n hn
    obtain ⟨m,hm,rest⟩ := bw n hn
    exact ⟨m,(same m).mp hm,rest⟩

/- Move the latest handle past a prefix of any length. Only the chosen
handle needs to be separated from that prefix. -/
set_option maxHeartbeats 1800000 in
theorem splitLatest [CompactSpace W.X] (w : Wall k q)
    (b : Batch F k q G f ms)
    (a : Framing L k q) (e : Framing M k q) (Q : Step G E e)
    (tr : G.map ∘ e.a = f ∘ F.map ∘ a.a)
    (ap : ∀ m ∈ ms, Disjoint (range a.a) (range m.1.a))
    (loc : ∀ m ∈ ms, Disjoint (range (Q.glue.old ∘ m.2)) Q.glue.rounding.zone)
    {K J : Set Z.X} (ck : IsClosed K) (cj : IsClosed J) (dis : Disjoint K J)
    (pk : Q.glue.old '' footprint b ⊆ K)
    (qj : range Q.glue.block ⊆ J) (qc : ∀ p, Q.glue.rounding.chart p ∈ J) :
    ExactSplit (.add b a e Q tr ap loc) a Q.glue.block := by
  induction b generalizing Z N with
  | start G f df ran => exact splitStart df ran a e Q tr ap loc
  | @add Y M G f ms b V D B c l P t h sep ih =>
    let := batchCompact b
    have am (m) (hm : m ∈ ms) : Disjoint (range a.a) (range m.1.a) :=
      ap _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
    obtain ⟨u,hu⟩ := liftFoot b a am
    have ac : Disjoint (range a.a) (range c.a) := ap _ List.mem_cons_self
    have ul : Disjoint (range u.a) (range l.a) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
      have eq := (congrFun t y).symm.trans ((congrArg G.map hy).trans (congrFun hu x))
      exact Set.disjoint_left.mp ac (mem_range_self x) ⟨y,faceInj F (batchInj b eq)⟩
    have coord : B.map ∘ e.a = P.glue.old ∘ G.map ∘ u.a := by
      rw [hu]; exact tr
    obtain ⟨U,X,I,S,v,T,base,blk,other,foot,zt,away,track⟩ :=
      interchange w P Q coord ul ck cj dis
        (by rintro _ ⟨x,rfl⟩; exact pk ⟨_,Or.inl (Or.inr (mem_range_self x)),rfl⟩)
        qj (fun p => pk ⟨_,Or.inr (mem_range_self p),rfl⟩) qc
    have past : S.glue.old '' footprint b ⊆ T.glue.old ⁻¹' K := by
      rintro _ ⟨x,hx,rfl⟩
      exact pk ⟨_,Or.inl (Or.inl ⟨x,hx,rfl⟩),(congrFun base x).symm⟩
    have ls (m) (hm : m ∈ ms) :
        Disjoint (range (S.glue.old ∘ m.2)) S.glue.rounding.zone := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨p,_,hp⟩
      apply Set.disjoint_left.mp dis (past ⟨_,markFootprint b m hm (mem_range_self x),rfl⟩)
      exact (congrArg T.glue.old hp) ▸ track p
    let r := Batch.add b a u S hu am ls
    have hs : ExactSplit r a S.glue.block :=
      ih u S hu am ls (ck.preimage T.glue.oldEmb.continuous)
        (cj.preimage T.glue.oldEmb.continuous) (dis.preimage _) past
        (by rintro _ ⟨x,rfl⟩; exact qj ⟨x,(congrFun blk x).symm⟩) track
    have tv : I.map ∘ v.a = (S.glue.old ∘ f) ∘ F.map ∘ c.a := by
      rw [foot,t]; rfl
    have ar (m) (hm : m ∈ (a,S.glue.block) :: ms.map
        (fun n => (n.1,S.glue.old ∘ n.2))) : Disjoint (range c.a) (range m.1.a) := by
      rcases List.mem_cons.mp hm with rfl|hm
      · exact ac.symm
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
      exact h n hn
    have lr (m) (hm : m ∈ (a,S.glue.block) :: ms.map
        (fun n => (n.1,S.glue.old ∘ n.2))) :
        Disjoint (range (T.glue.old ∘ m.2)) T.glue.rounding.zone := by
      rcases List.mem_cons.mp hm with rfl|hm
      · exact away
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
      rw [zt]
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,hy,ey⟩
      exact Set.disjoint_left.mp (sep n hn)
        ⟨x,Q.glue.oldEmb.injective (((congrFun base (n.2 x)).symm).trans ey.symm)⟩ hy
    have result := splitAdd w r a _ List.mem_cons_self hs c v T tv ar lr
    rw [blk] at result
    refine transferSplit result (congrArg (· ∘ f) base) ?_ ?_
    · intro m
      simp only [List.map_cons,List.map_map,List.mem_cons,Function.comp_def]
      have old (x) : T.glue.old (S.glue.old x) = Q.glue.old (P.glue.old x) :=
        congrFun base x
      simp only [other, Function.comp_def, funext (fun x => show
        T.glue.old (S.glue.block x) = Q.glue.block x from congrFun blk x),old]
      exact or_left_comm
    · intro d ne x hx
      rw [zone] at hx
      rcases hx with ⟨y,hy,rfl⟩|⟨eq,hx⟩
      · change y ∈ S.glue.old '' zone b d ∪ {z | a = d ∧ z ∈ S.glue.rounding.zone} at hy
        rcases hy with ⟨z,hz,rfl⟩|⟨eq,_⟩
        · exact Or.inl ⟨_,Or.inl ⟨z,hz,rfl⟩,(congrFun base z).symm⟩
        · exact (ne eq.symm).elim
      · rw [zt] at hx
        obtain ⟨y,hy,rfl⟩ := hx
        exact Or.inl ⟨y,Or.inr ⟨eq,hy⟩,rfl⟩


/-- Separation in the actual stage bodies, before transporting the
remaining handles. The two closed sets may vary with the stage. -/
def Separated {Y : Body.{u} (d+1)} {M : Closed.{u} d} {G : Face Y M}
    {f ms} (b : Batch F k q G f ms) : Prop :=
  match b with
  | .start _ _ _ _ => True
  | .add p _ _ S _ _ _ =>
    Separated p ∧ ∃ K J, IsClosed K ∧ IsClosed J ∧ Disjoint K J ∧
      S.glue.old '' footprint p ⊆ K ∧ range S.glue.block ⊆ J ∧
      ∀ x, S.glue.rounding.chart x ∈ J

theorem splitSeparated [CompactSpace W.X] (w : Wall k q) (b : Batch F k q G f ms)
    (sep : Separated b) (m) (hm : m ∈ ms) : ExactSplit b m.1 m.2 := by
  induction b with
  | start => simp at hm
  | add p a e S tr ap loc ih =>
    rw [Separated] at sep
    rcases List.mem_cons.mp hm with rfl|hm
    · obtain ⟨_,K,J,ck,cj,dis,pk,qj,qc⟩ := sep
      exact splitLatest w p a e S tr ap loc ck cj dis pk qj qc
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    exact splitAdd w p n.1 n.2 hn (ih sep.1 n hn) a e S tr ap loc

/-- A comparison need only control the boundary data, even when
the new quotient maps differ on the interiors of the old pieces. -/
def Localized (H : HandleLayer F G k q) (D : Set W.X) : Prop :=
  ∃ (g : W.X → H.cut.X) (ns : List (Mark L H.cut k q))
    (p : Batch F k q H.outgoing g ns) (β : Index H ≃ Fin ns.length),
    Separated p ∧ EqOn g H.beforeStrip D ∧
    ∀ j : Index H, (ns.get (β j)).1 = (H.marks.get j).1 ∧
      EqOn (ns.get (β j)).2 (H.marks.get j).2 (freeFace k q) ∧
      H.outgoing.map ⁻¹' zone p (ns.get (β j)).1 ⊆ faceSet H j ∪ collarSet H j

theorem isolateLocalized :
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, ∀ (_hk : 1 ≤ k), k < d →
  ∀ (P : TwoLayer C k) (_m : Matching P.lower P.upper) (i : Index P.lower),
  let H := P.lower
  let F := P.initial.outgoing
  let I := {j : Index H // j ≠ i}
  let q := d+1-k
  Localized H (range P.initial.incoming.map) →
  ∃ (U : Body.{u} (d+1)) (X : Closed.{u} d) (E : Face U X)
    (S : Step F E (H.marks.get i).1) (f : U.X → H.cut.X)
    (ms : List (Mark X H.cut k q)) (p : Batch E k q H.outgoing f ms)
    (α : I ≃ Fin ms.length),
    let R : HandleLayer E H.outgoing k q := ⟨H.dim,H.cut,H.outgoing,f,ms,p,id,.skip⟩
    f ∘ S.glue.old ∘ P.initial.incoming.map = H.beforeStrip ∘ P.initial.incoming.map ∧
    (∀ y : P.middle.X, ∀ w : Wall q k,
      H.outgoing.map y = (H.marks.get i).2 (free w) ↔
      H.outgoing.map y = f (S.glue.block (free w))) ∧
    (∀ j : I, E.map ∘ (ms.get (α j)).1.a =
      S.glue.old ∘ F.map ∘ (H.marks.get j.val).1.a) ∧
    (∀ j : I, ∀ y : P.middle.X, ∀ z ∈ freeFace k q,
      H.outgoing.map y = (H.marks.get j.val).2 z ↔
      H.outgoing.map y = (ms.get (α j)).2 z) ∧
    ∀ j : I, collarSet R (α j) ⊆ faceSet H j.val ∪ collarSet H j.val := by
  intro d k A B C hk _ P _ i H F I q hloc
  let w : Wall k q := (⟨PiLp.single 2 (⟨0,hk⟩ : Fin k) (1 : ℝ),
      by rw [PiLp.norm_single]; simp⟩,⟨0,by simp⟩)
  let := P.initial.compact
  obtain ⟨g,ns,p,β,sep,old,h⟩ := hloc
  let R : HandleLayer F H.outgoing k q := ⟨H.dim,H.cut,H.outgoing,g,ns,p,id,.skip⟩
  have hs := splitSeparated w p sep _ (List.get_mem ns (β i))
  obtain ⟨U,X,E,S,r,rs,b,α,base,blk,marks⟩ := labelSplit w R (β i) hs
  let γ : I ≃ {j : Fin ns.length // j ≠ β i} :=
    β.subtypeEquiv (fun j => not_congr β.injective.eq_iff.symm)
  have changeStep : ∃ T : Step F E (H.marks.get i).1,
      T.glue.old = S.glue.old ∧ T.glue.block = S.glue.block := by
    rw [← (h i).1]
    exact ⟨S,rfl,rfl⟩
  obtain ⟨T,eo,eb⟩ := changeStep
  refine ⟨U,X,E,T,r,rs,b,γ.trans α,?_⟩
  intro R'
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [eo,← Function.comp_assoc,base]
    exact funext fun x => old (mem_range_self x)
  · intro y z
    rw [eb]
    have eq : r (S.glue.block (free z)) = (H.marks.get i).2 (free z) :=
      (congrFun blk _).trans ((h i).2.1 z.1.property)
    rw [eq]
  · intro j
    rw [eo,← (h j.val).1]
    exact (marks (γ j)).2.1
  · intro j y z hz
    have eq : (rs.get ((γ.trans α) j)).2 z = (H.marks.get j.val).2 z :=
      (congrFun (marks (γ j)).1 z).trans ((h j.val).2.1 hz)
    rw [eq]
  · intro j y hy
    exact (h j.val).2.2 ((marks (γ j)).2.2 hy)


/-- Single-step comparison problem. A compact part of the old body,
disjoint from the attaching region, must stay outside the closed chart.
The same replacement determines all visible coordinates. -/
def SmallStep {a : Framing L k q} (S : Step F G a) : Prop :=
  ∀ A : Set W.X, IsCompact A → Disjoint A (range (F.map ∘ a.a)) →
    ∃ (T : Step F G a) (J : Set Y.X), T.endMap = S.endMap ∧
      IsClosed J ∧ range T.glue.block ⊆ J ∧ range T.glue.rounding.chart ⊆ J ∧
      Disjoint (T.glue.old '' A) J ∧
      (∀ x ∈ boundary W.smooth, x ∉ range F.map → T.glue.old x = S.glue.old x) ∧
      G.map ⁻¹' T.glue.rounding.zone ⊆ G.map ⁻¹' S.glue.rounding.zone

theorem smallOff {a : Framing L k q} {S T : Step F G a} (eq : T.endMap = S.endMap)
    {x : W.X} (hx : x ∈ range F.map) (off : x ∉ range (F.map ∘ a.a)) :
    T.glue.old x = S.glue.old x := by
  obtain ⟨y,rfl⟩ := hx
  have hy : y ∈ SurgeryData.complement a := by
    rintro ⟨z,_,rfl⟩
    exact off (mem_range_self z)
  rw [← T.oldEnd ⟨y,hy⟩,← S.oldEnd ⟨y,hy⟩,eq]

theorem smallVisible {a : Framing L k q} {S T : Step F G a} (eq : T.endMap = S.endMap)
    {x : W.X} (hx : T.glue.old x ∈ range G.map) (off : x ∉ range (F.map ∘ a.a)) :
    x ∈ range F.map ∧ T.glue.old x = S.glue.old x := by
  suffices h : x ∈ range F.map from ⟨h,smallOff eq h off⟩
  obtain ⟨y,hy⟩ := hx
  obtain ⟨z,rfl⟩ := T.endMap.quotientMap.surjective y
  cases z with
  | inl t =>
    exact ⟨_,T.glue.oldEmb.injective ((T.oldEnd t).symm.trans hy)⟩
  | inr t =>
    obtain ⟨w,hw,_⟩ := (T.glue.meet _ _).mp (hy.symm.trans (T.newEnd t))
    exact (off ⟨w,hw⟩).elim

theorem zoneFootprint (b : Batch F k q G f ms) (c : Framing L k q) :
    zone b c ⊆ footprint b := by
  induction b with
  | start => exact subset_rfl
  | add p a e S tr ap loc ih =>
    rw [zone,footprint]
    rintro x (⟨y,hy,rfl⟩|⟨_,v,_,rfl⟩)
    · exact Or.inl (Or.inl ⟨_,ih hy,rfl⟩)
    · exact Or.inr (mem_range_self v)

/-- Rebuild a prefix while reserving a compact set D for subsequent
attachments. No comparison of interior points of old blocks is required. -/
def Reserved (b : Batch F k q G f ms) (D : Set L.X) : Prop :=
  ∃ (g : W.X → Y.X) (ns : List (Mark L Y k q)) (p : Batch F k q G g ns)
    (len : ms.length = ns.length),
    Separated p ∧ Disjoint (closure (footprint p)) ((g ∘ F.map) '' D) ∧
    EqOn (g ∘ F.map) (f ∘ F.map) D ∧
    (∀ x ∈ boundary W.smooth, x ∉ range F.map → g x = f x) ∧
    (∀ i : Fin ms.length, (ns.get (Fin.cast len i)).1 = (ms.get i).1 ∧
      EqOn (ns.get (Fin.cast len i)).2 (ms.get i).2 (freeFace k q)) ∧
    ∀ c, G.map ⁻¹' zone p c ⊆ G.map ⁻¹' zone b c

set_option maxHeartbeats 1600000 in
theorem reserveAdd [CompactSpace W.X] (b : Batch F k q G f ms)
    (a : Framing L k q) (e : Framing M k q) (S : Step G E e)
    (tr : G.map ∘ e.a = f ∘ F.map ∘ a.a)
    (ap : ∀ m ∈ ms, Disjoint (range a.a) (range m.1.a))
    (loc : ∀ m ∈ ms, Disjoint (range (S.glue.old ∘ m.2)) S.glue.rounding.zone)
    (D : Set L.X) (cp : IsCompact D)
    (miss : ∀ m ∈ ms, Disjoint D (range m.1.a)) (da : Disjoint D (range a.a))
    (prev : Reserved b (D ∪ range a.a)) (small : SmallStep S) :
    Reserved (.add b a e S tr ap loc) D := by
  let := batchCompact b
  let := Z.smooth.topologicalManifold.hausdorff
  obtain ⟨g,ns,p,len,sep,dis,ag,ends,marks,zones⟩ := prev
  have tr' : G.map ∘ e.a = g ∘ F.map ∘ a.a :=
    tr.trans (funext fun x => (ag (Or.inr (mem_range_self x))).symm)
  let A := closure (footprint p)
  let C := (g ∘ F.map) '' D
  have ca : IsCompact A := isClosed_closure.isCompact
  have cc : IsCompact C := cp.image ((batchContinuous p).comp (faceEmbedding F).continuous)
  have af : Disjoint A (range (G.map ∘ e.a)) := by
    rw [tr']
    exact dis.mono_right (by rintro _ ⟨x,rfl⟩; exact ⟨_,Or.inr (mem_range_self x),rfl⟩)
  have cf : Disjoint C (range (G.map ∘ e.a)) := by
    rw [tr']
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨t,ht⟩
    exact Set.disjoint_left.mp da hx ⟨t,faceInj F (batchInj p ht)⟩
  obtain ⟨T,J,eq,cj,bj,rj,avoid,fix,inc⟩ :=
    small (A ∪ C) (ca.union cc) (disjoint_union_left.mpr ⟨af,cf⟩)
  let K := T.glue.old '' A
  have ck : IsClosed K := (ca.image T.glue.oldEmb.continuous).isClosed
  have kj : Disjoint K J := avoid.mono_left (image_mono subset_union_left)
  have pk : T.glue.old '' footprint p ⊆ K := image_mono subset_closure
  have ap' (m) (hm : m ∈ ns) : Disjoint (range a.a) (range m.1.a) := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    obtain ⟨j,rfl⟩ := (finCongr len).surjective i
    change Disjoint _ (range (ns.get (Fin.cast len j)).1.a)
    rw [(marks j).1]
    exact ap _ (List.get_mem _ j)
  have loc' (m) (hm : m ∈ ns) :
      Disjoint (range (T.glue.old ∘ m.2)) T.glue.rounding.zone := by
    apply kj.mono
    · rintro _ ⟨x,rfl⟩
      exact pk ⟨_,markFootprint p m hm (mem_range_self x),rfl⟩
    · rintro _ ⟨x,_,rfl⟩
      exact rj (mem_range_self x)
  let r := Batch.add p a e T tr' ap' loc'
  have leq : ((a,S.glue.block) :: ms.map (fun m => (m.1,S.glue.old ∘ m.2))).length =
      ((a,T.glue.block) :: ns.map (fun m => (m.1,T.glue.old ∘ m.2))).length := by simp [len]
  refine ⟨_,_,r,leq,⟨sep,K,J,ck,cj,kj,pk,bj,fun x => rj (mem_range_self x)⟩,?_,?_,?_,?_,?_⟩
  · have sub : closure (footprint r) ⊆ K ∪ J := by
      apply closure_minimal _ (ck.union cj)
      exact union_subset (union_subset (pk.trans subset_union_left)
        (bj.trans subset_union_right)) (rj.trans subset_union_right)
    apply Set.disjoint_left.mpr
    rintro _ hh ⟨x,hx,rfl⟩
    rcases sub hh with ⟨y,hy,ey⟩|h
    · exact Set.disjoint_left.mp dis hy ⟨x,Or.inl hx,(T.glue.oldEmb.injective ey).symm⟩
    · exact Set.disjoint_left.mp avoid ⟨_,Or.inr ⟨x,hx,rfl⟩,rfl⟩ h
  · intro x hx
    have eg : g (F.map x) = f (F.map x) := ag (Or.inl hx)
    have vis : g (F.map x) ∈ range G.map := by
      rw [eg]
      apply oldSurvives b
      rintro m hm ⟨t,_,ht⟩
      exact Set.disjoint_left.mp (miss m hm) hx ⟨t,ht⟩
    exact (smallOff eq vis (Set.disjoint_left.mp cf ⟨x,hx,rfl⟩)).trans
      (congrArg S.glue.old eg)
  · intro x hx ho
    obtain ⟨reg,off⟩ := regularBatch b hx ho
    exact (congrArg T.glue.old (ends x hx ho)).trans (fix _ ((regularBoundary reg).mpr hx) off)
  · intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨rfl,?_⟩
      intro z hz
      change T.glue.block z = S.glue.block z
      exact (T.newEnd (freeParam z hz)).symm.trans (by rw [eq]; exact S.newEnd _)
    | succ i =>
      let j : Fin ms.length := ⟨i.val,by simpa using i.isLt⟩
      have index : Fin.cast leq i.succ =
          (⟨(Fin.cast len j).val, by rw [List.length_map]; exact (Fin.cast len j).isLt⟩ : Fin (ns.map
            (fun m => (m.1,T.glue.old ∘ m.2))).length).succ := rfl
      rw [index]
      simp only [List.get_eq_getElem,Fin.val_succ,List.getElem_cons_succ,List.getElem_map]
      refine ⟨(marks j).1,?_⟩
      intro z hz
      have eg := (marks j).2 hz
      have vis := freeSurvives b _ (List.get_mem ms j) z hz
      have off : (ms.get j).2 z ∉ range (G.map ∘ e.a) := by
        rintro ⟨t,ht⟩
        exact blockMissesFoot b _ (List.get_mem ms j) a (ap _ (List.get_mem ms j)) t z
          ((congrFun tr t).symm.trans ht)
      exact (congrArg T.glue.old eg).trans (smallOff eq vis off)
  · intro c y hy
    change E.map y ∈ T.glue.old '' zone p c ∪ {x | a = c ∧ x ∈ T.glue.rounding.zone} at hy
    rcases hy with ⟨x,hx,ex⟩|⟨he,hy⟩
    · obtain ⟨⟨z,ez⟩,same⟩ := smallVisible eq ⟨y,ex.symm⟩
        (Set.disjoint_left.mp af (subset_closure (zoneFootprint p c hx)))
      exact Or.inl ⟨x,ez ▸ (show G.map z ∈ zone b c from zones c (show G.map z ∈ zone p c by rw [ez]; exact hx)),
        same.symm.trans ex⟩
    · exact Or.inr ⟨he,inc hy⟩

def CanShrink {Y : Body.{u} (d+1)} {M : Closed.{u} d} {G : Face Y M}
    {f ms} (b : Batch F k q G f ms) : Prop :=
  match b with
  | .start _ _ _ _ => True
  | .add p _ _ S _ _ _ => CanShrink p ∧ SmallStep S

theorem reserveBatch [CompactSpace W.X] (b : Batch F k q G f ms) (sh : CanShrink b)
    (D : Set L.X) (cp : IsCompact D) (miss : ∀ m ∈ ms, Disjoint D (range m.1.a)) :
    Reserved b D := by
  induction b generalizing D with
  | start G f df hr =>
    refine ⟨_,_,.start G f df hr,rfl,trivial,?_,fun _ _ => rfl,fun _ _ _ => rfl,
      by simp,fun _ => subset_rfl⟩
    simp [footprint]
  | @add X N H u ns b Y M G a e S tr ap loc ih =>
    rw [CanShrink] at sh
    have m (n) (hn : n ∈ ns) : Disjoint D (range n.1.a) :=
      miss _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hn))
    let := L.closed.1
    exact reserveAdd b a e S tr ap loc D cp m (miss _ List.mem_cons_self)
      (ih sh.1 _ (cp.union (closedFoot a).isCompact)
        (fun n hn => disjoint_union_left.mpr ⟨m n hn,ap n hn⟩)) sh.2

theorem localizeBatch {A : Closed.{u} d} {C : Cobordism A L}
    (H : HandleLayer C.outgoing G k q) (sh : CanShrink H.handles) :
    Localized H (range C.incoming.map) := by
  let := C.compact
  obtain ⟨g,ns,p,len,sep,_,_,ends,marks,zones⟩ :=
    reserveBatch H.handles sh ∅ isCompact_empty (by simp)
  refine ⟨g,ns,p,finCongr len,sep,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ends _ (C.incoming.incl x).property (separateEnds C x)
  · intro i
    refine ⟨(marks i).1,(marks i).2,?_⟩
    change H.outgoing.map ⁻¹' zone p (ns.get (Fin.cast len i)).1 ⊆ _
    rw [(marks i).1]
    exact (zones _).trans subset_union_right

theorem isolateOfShrink :
    (∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, 1 ≤ k → k < d →
      ∀ (P : TwoLayer C k), Matching P.lower P.upper →
        (∃ i j : Index P.lower, j ≠ i) → CanShrink P.lower.handles) →
    isolateLowerType.{u} := by
  intro shrink d k A B C hk kd P m i H F I q ne
  exact isolateLocalized hk kd P m i
    (localizeBatch (C := P.initial) P.lower (shrink hk kd P m ⟨i,ne⟩))


/-- The comparison needed in the raw angle coordinates. The image
conditions only involve the two summands, before quotienting. -/
def Compressible {a : Framing L k q} (S : Step F G a) : Prop :=
  let R := S.glue.rounding
  ∀ δ : ℝ, 0 < δ → δ < R.support →
    ∃ T : Step F G a, T.endMap = S.endMap ∧
      (∀ x ∈ boundary W.smooth, x ∉ range F.map → T.glue.old x = S.glue.old x) ∧
      (∀ p, ∃ t, T.glue.rounding.left p = R.left t ∧ t.2.val ∈ square δ) ∧
      ∀ p, ∃ t, T.glue.rounding.right p = R.right t ∧ t.2.val ∈ square δ

theorem chartPieces {a : Framing L k q} (T : Step F G a) (p) :
    (∃ t, T.glue.rounding.chart p = T.glue.old (T.glue.rounding.left t)) ∨
    (∃ t, T.glue.rounding.chart p = T.glue.block (T.glue.rounding.right t)) := by
  let R := T.glue.rounding
  obtain ⟨z,x⟩ := p
  obtain ⟨⟨⟨u,v⟩,sq,side⟩,rfl⟩ := R.change.surjective x
  by_cases hu : 0 ≤ u
  · exact Or.inl ⟨(z,⟨(u,v),sq,hu⟩),(R.oldChart (z,⟨(u,v),sq,hu⟩)).symm⟩
  · exact Or.inr ⟨(z,⟨(u,v),sq,le_of_not_ge hu,side.resolve_left hu⟩),(R.blockChart (z,⟨(u,v),sq,le_of_not_ge hu,side.resolve_left hu⟩)).symm⟩

theorem sameOldVisible {a : Framing L k q} {T S : Step F G a} (eq : T.endMap = S.endMap)
    (y : M.X) (x : W.X) (hx : G.map y = T.glue.old x) : G.map y = S.glue.old x := by
  obtain ⟨z,hz⟩ := T.endMap.quotientMap.surjective y
  cases z with
  | inl t =>
    change T.endMap.keep t = y at hz
    subst y
    have h := T.glue.oldEmb.injective ((T.oldEnd t).symm.trans hx)
    rw [eq,← h,S.oldEnd]
  | inr t =>
    change T.endMap.insert t = y at hz
    subst y
    obtain ⟨w,rfl,h⟩ := (T.glue.meet _ _).mp (hx.symm.trans (T.newEnd t))
    rw [eq,S.newEnd]
    exact ((S.glue.meet _ _).mpr ⟨w,rfl,h⟩).symm

theorem smallOfCompressible [CompactSpace W.X] {a : Framing L k q} (S : Step F G a)
    (compress : Compressible S) : SmallStep S := by
  intro A ca off
  let := compactStep S
  let := Y.smooth.topologicalManifold.hausdorff
  let := diskCompact k
  let := diskCompact q
  have sub : range S.glue.block ⊆ (S.glue.old '' A)ᶜ := by
    rintro _ ⟨p,rfl⟩ ⟨x,hx,h⟩
    obtain ⟨z,hz,_⟩ := (S.glue.meet _ _).mp h
    exact Set.disjoint_left.mp off hx ⟨z,hz⟩
  obtain ⟨O,op,inc,avoid⟩ := normal_exists_closure_subset
    (isCompact_range S.glue.blockEmb.continuous).isClosed
    (ca.image S.glue.oldEmb.continuous).isClosed.isOpen_compl sub
  obtain ⟨δ,pos,sm,sq⟩ := smallSquares S.glue continuous_id op inc
  obtain ⟨T,eq,fix,left,right⟩ := compress δ pos sm
  let R := S.glue.rounding
  have zoneSq (z : Rim k q) (t : angle R.radius) (ht : t.val ∈ square δ) :
      R.chart (z,R.change t) ∈ R.zone := by
    refine ⟨(z,R.change t),?_,rfl⟩
    change (R.change.symm (R.change t)).val ∈ square R.support
    rw [Homeomorph.symm_apply_apply]
    exact ⟨ht.1.trans sm,ht.2.trans sm⟩
  have lc (p) : S.glue.old (T.glue.rounding.left p) ∈ O ∩ R.zone := by
    obtain ⟨t,et,ht⟩ := left p
    rw [et,R.oldChart]
    exact ⟨sq _ _ ht,zoneSq _ _ ht⟩
  have rc (p) : S.glue.block (T.glue.rounding.right p) ∈ R.zone := by
    obtain ⟨t,et,ht⟩ := right p
    rw [et,R.blockChart]
    exact zoneSq _ _ ht
  let J := T.glue.old '' (S.glue.old ⁻¹' closure O) ∪ range T.glue.block
  have cl : IsClosed J :=
    ((isClosed_closure.preimage S.glue.oldEmb.continuous).isCompact.image
      T.glue.oldEmb.continuous).isClosed.union
        (isCompact_range T.glue.blockEmb.continuous).isClosed
  refine ⟨T,J,eq,cl,subset_union_right,?_,?_,fix,?_⟩
  · rintro _ ⟨p,rfl⟩
    rcases chartPieces T p with ⟨t,h⟩|⟨t,h⟩
    · exact Or.inl ⟨_,subset_closure (lc t).1,h.symm⟩
    · exact Or.inr ⟨_,h.symm⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ (⟨y,hy,he⟩|⟨p,hp⟩)
    · exact avoid hy ⟨x,hx,congrArg S.glue.old (T.glue.oldEmb.injective he).symm⟩
    · obtain ⟨z,hz,_⟩ := (T.glue.meet _ _).mp hp.symm
      exact Set.disjoint_left.mp off hx ⟨z,hz⟩
  · rintro y ⟨p,_,hp⟩
    change G.map y ∈ R.zone
    rcases chartPieces T p with ⟨t,h⟩|⟨t,h⟩
    · rw [sameOldVisible eq y _ (hp.symm.trans h)]
      exact (lc t).2
    · have ht := hp.symm.trans h
      have hz := visibleBlock (oneStep T).handles _ List.mem_cons_self y _ ht
      let w := freeParam _ hz
      have hy : y = T.endMap.insert w := faceInj G (ht.trans (T.newEnd w).symm)
      rw [hy,eq,S.newEnd]
      exact rc t


theorem isolateOfCompression
    (compress : ∀ {d k : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
      {F : Face W L} {G : Face Y M} {a : Framing L k (d+1-k)},
      1 ≤ k → k < d → CompactSpace W.X → ∀ S : Step F G a, Compressible S) :
    isolateLowerType.{u} := by
  apply isolateOfShrink
  intro d k A B C hk kd P _ _
  let := P.initial.compact
  suffices h : ∀ {Y : Body.{u} (d+1)} {M : Closed.{u} d} {G : Face Y M}
      {f ms} (b : Batch P.initial.outgoing k (d+1-k) G f ms), CanShrink b from
    h P.lower.handles
  intro Y M G f ms b
  induction b with
  | start => exact True.intro
  | add p a e S tr ap loc ih =>
    let := batchCompact p
    exact ⟨ih,smallOfCompressible S (compress hk kd inferInstance S)⟩

end JointTopology.ReorderData.Lower
noncomputable section
namespace JointTopology.ReorderData.Lower
open HandleData SurgeryData Topology Set Filter
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {a : Framing L k q}

section Trim
variable {b : Wall k q → W.X} {P : Pushout W Y b}

theorem squareNorm (p : Plane) (r : ℝ) : p ∈ square r ↔ ‖p‖ < r := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
  rfl

/-- Bound the image of the closed support square strictly inside the
original chart. The change need not preserve the support square. -/
theorem stableSquare (R : Rounding P) :
    ∃ r, R.support < r ∧ r < R.radius ∧
      ∀ p, p.val ∈ square r ↔ (R.change p).val ∈ square r := by
  let K := Metric.closedBall (0 : Plane) R.support ∩
    {p : Plane | 0 ≤ p.1 ∨ 0 ≤ p.2}
  have cp : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_const continuous_snd))
  have sub : K ⊆ angle R.radius := by
    intro p hp
    refine ⟨(squareNorm _ _).mpr ?_,hp.2⟩
    exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using hp.1 : ‖p‖ ≤ R.support) R.small
  let h : K → ℝ := fun p => ‖(R.change (inclusion sub p)).val‖
  have ch : Continuous h := (continuous_subtype_val.comp
    (R.change.continuous.comp (continuous_subtype_val.subtype_mk _))).norm
  let := isCompact_iff_compactSpace.mp cp
  have zero : (0 : Plane) ∈ K :=
    ⟨Metric.mem_closedBall_self R.pos.le,Or.inl le_rfl⟩
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set K).Nonempty from ⟨⟨0,zero⟩,mem_univ _⟩) ch.continuousOn
  have bound : h z < R.radius := by
    apply (squareNorm _ _).mp
    have he := (R.change (inclusion sub z)).property
    have hsub : R.domain ⊆ square R.radius := by rw [R.shape]; exact fun _ h => h.1
    exact hsub he
  obtain ⟨r,lo,hi⟩ := exists_between (max_lt R.small bound)
  obtain ⟨sr,hr⟩ := max_lt_iff.mp lo
  refine ⟨r,sr,hi,fun p => ?_⟩
  by_cases hp : p.val ∈ square R.support
  · have hK : p.val ∈ K := ⟨by
      simpa [Metric.mem_closedBall] using ((squareNorm _ _).mp hp).le,p.property.2⟩
    exact iff_of_true ((squareNorm _ _).mpr (((squareNorm _ _).mp hp).trans sr))
      ((squareNorm _ _).mpr ((show h ⟨p.val,hK⟩ ≤ h z from hz (mem_univ _)).trans_lt hr))
  · rw [R.fixed p hp]

theorem panelInclusion {D A : Set Plane} {r : ℝ} (sub : D ⊆ A)
    (cut : ∀ x ∈ A, x ∈ square r → x ∈ D) (small : D ⊆ square r) :
    openProduct (seamPlots k q D) (seamPlots k q A)
      (Prod.map id (inclusion sub)) := by
  have op : IsOpen (square r) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have he : (Subtype.val : A → Plane) ⁻¹' D = Subtype.val ⁻¹' square r := by
    ext x
    exact ⟨fun h => small h,fun h => cut _ x.property h⟩
  exact ⟨IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inclusion sub
    (by rw [he]; exact op.preimage continuous_subtype_val)),fun _ _ _ _ _ _ => Iff.rfl⟩

theorem plotComp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : Plots X} {s : Plots Y} {t : Plots Z} {i : X → Y} {j : Y → Z}
    (hi : openProduct p s i) (hj : openProduct s t j) :
    openProduct p t (j ∘ i) :=
  ⟨hj.1.comp hi.1,fun x n D g z e =>
    (hi.2 x n D g z e).trans (hj.2 _ n D (i ∘ g) z (congrArg i e))⟩

theorem trimRounding (R : Rounding P) :
    ∃ r : ℝ, R.support < r ∧ r < R.radius ∧
    ∃ T : Rounding P, T.zone = R.zone ∧
      (∀ p, ∃ t, T.left p = R.left t ∧ t.2.val ∈ square r) ∧
      (∀ p, ∃ t, T.right p = R.right t ∧ t.2.val ∈ square r) := by
  obtain ⟨r,sr,hr,stable⟩ := stableSquare R
  have sq : square r ⊆ square R.radius :=
    fun _ h => ⟨h.1.trans hr,h.2.trans hr⟩
  have l : leftHalf r ⊆ leftHalf R.radius := fun _ h => ⟨sq h.1,h.2⟩
  have g : quadrant r ⊆ quadrant R.radius := fun _ h => ⟨sq h.1,h.2⟩
  have i : angle r ⊆ angle R.radius := fun _ h => ⟨sq h.1,h.2⟩
  let D := R.domain ∩ square r
  have j : D ⊆ R.domain := inter_subset_left
  let u : angle r → D := fun p =>
    ⟨(R.change (inclusion i p)).val,(R.change _).property,
      (stable _).mp p.property.1⟩
  let v : D → angle r := fun p =>
    ⟨(R.change.symm (inclusion j p)).val,
      (stable _).mpr (by rw [Homeomorph.apply_symm_apply]; exact p.property.2),
      (R.change.symm _).property.2⟩
  have eu (x) : inclusion j (u x) = R.change (inclusion i x) := rfl
  have ev (x) : inclusion i (v x) = R.change.symm (inclusion j x) := rfl
  let C : angle r ≃ₜ D := {
    toFun := u
    invFun := v
    left_inv := fun x => Set.inclusion_injective i (by rw [ev,eu,Homeomorph.symm_apply_apply])
    right_inv := fun x => Set.inclusion_injective j (by rw [eu,ev,Homeomorph.apply_symm_apply])
    continuous_toFun := (continuous_subtype_val.comp
      (R.change.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp
      (R.change.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  let T : Rounding P := {
    radius := r
    support := R.support
    pos := R.pos
    small := sr
    graph := R.graph
    smooth := R.smooth
    domain := D
    shape := by
      dsimp [D]
      rw [R.shape]
      ext p
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sq h.1,h.2⟩,h.1⟩⟩
    change := C
    fixed := fun p h => R.fixed (inclusion i p) h
    chart := R.chart ∘ Prod.map id (inclusion j)
    product := plotComp (panelInclusion j (fun _ h a => ⟨h,a⟩) inter_subset_right) R.product
    left := R.left ∘ Prod.map id (inclusion l)
    right := R.right ∘ Prod.map id (inclusion g)
    leftProduct := plotComp (panelInclusion (r := r) l (fun _ h a => ⟨a,h.2⟩)
      (fun _ h => h.1)) R.leftProduct
    rightProduct := plotComp (panelInclusion (r := r) g (fun _ h a => ⟨a,h.2⟩)
      (fun _ h => h.1)) R.rightProduct
    leftFace := fun p => R.leftFace (p.1,inclusion l p.2)
    rightWall := fun p => R.rightWall (p.1,inclusion g p.2)
    rightFree := fun p => R.rightFree (p.1,inclusion g p.2)
    center := fun p h => R.center (p.1,inclusion g p.2) h
    oldChart := fun p => R.oldChart (p.1,inclusion l p.2)
    blockChart := fun p => R.blockChart (p.1,inclusion g p.2) }
  refine ⟨r,sr,hr,T,?_,fun p => ⟨_,rfl,p.2.property.1⟩,fun p => ⟨_,rfl,p.2.property.1⟩⟩
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(p.1,inclusion j p.2),hp,rfl⟩
  · rintro ⟨⟨z,x⟩,hx,rfl⟩
    change (R.change.symm x).val ∈ square R.support at hx
    have hx' := (stable (R.change.symm x)).mp ⟨hx.1.trans sr,hx.2.trans sr⟩
    rw [Homeomorph.apply_symm_apply] at hx'
    exact ⟨(z,⟨x.val,x.property,hx'⟩),hx,rfl⟩

end Trim

theorem ambientSplit {X : Type*} {B C : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (i : X → B) (j : X → C) {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    (f : s → X) (x : s) :
    ambient (fun p => (i p,j p)) s f x ↔ ambient i s f x ∧ ambient j s f x := by
  constructor
  · rintro ⟨U,op,h,g,c,e⟩
    exact ⟨⟨U,op,h,_,c.fst,e.mono fun y hy => congrArg Prod.fst hy⟩,
      ⟨U,op,h,_,c.snd,e.mono fun y hy => congrArg Prod.snd hy⟩⟩
  · rintro ⟨⟨U,op,h,g,c,e⟩,⟨V,op',h',g',c',e'⟩⟩
    refine ⟨U ∩ V,op.inter op',⟨h,h'⟩,_,(c.mono inter_subset_left).prodMk
      (c'.mono inter_subset_right),?_⟩
    exact (e.and e').mono fun y hy => Prod.ext hy.1 hy.2

def stripPlots (U : Set (Wall k q)) (I : Set ℝ) : Plots (U × I) :=
  ambient (fun p => (p.1.val.1.val,p.1.val.2.val,p.2.val))

theorem splitStrip {U : Set (Wall k q)} {I : Set ℝ} {n}
    {s : Set (SmoothManifolds.ModelData.Euclidean n)} (f : s → U × I) (x : s) :
    stripPlots U I s f x ↔ wallPlots k q s (fun y => (f y).1.val) x ∧
      ambient (Subtype.val : I → ℝ) s (fun y => (f y).2) x := by
  unfold stripPlots wallPlots
  simp only [ambientSplit]
  exact and_assoc.symm

theorem stripChange (σ : Wall k q ≃ₜ Wall k q)
    (hs : openProduct (wallPlots k q) (wallPlots k q) σ)
    {U V : Set (Wall k q)} (e : V ≃ₜ U) (he : ∀ x, (e x).val = σ x.val)
    (I : Set ℝ) : openProduct (stripPlots V I) (stripPlots U I) (Prod.map e id) := by
  refine ⟨e.isOpenEmbedding.prodMap IsOpenEmbedding.id,?_⟩
  intro z n s f x hx
  refine (splitStrip f x).trans (Iff.trans ?_ (splitStrip (Prod.map e id ∘ f) x).symm)
  simp only [Function.comp_apply,Prod.map_fst,he]
  exact and_congr (hs.2 _ n s (fun y => (f y).1.val) x rfl) Iff.rfl

theorem inverseProduct {X : Type*} [TopologicalSpace X] {p : Plots X}
    {e : X ≃ₜ X} (h : openProduct p p e) : openProduct p p e.symm := by
  refine ⟨e.symm.isOpenEmbedding,fun z n s f x hx => ?_⟩
  have m := h.2 _ n s (e.symm ∘ f) x rfl
  rw [show e ∘ (e.symm ∘ f) = f by ext y; exact e.apply_symm_apply _] at m
  exact m.symm

/-- Simultaneous changes of coordinates on the two pieces and their
quotient. Only the restrictions on the attaching wall must agree. -/
structure SeamChange (S : Step F G a) where
  base : W.X ≃ₜ W.X
  disk : Handle k q ≃ₜ Handle k q
  target : Y.X ≃ₜ Y.X
  edge : Wall k q ≃ₜ Wall k q
  baseSmooth : openProduct (charts W.smooth) (charts W.smooth) base
  diskSmooth : openProduct (handlePlots k q) (handlePlots k q) disk
  targetSmooth : openProduct (charts Y.smooth) (charts Y.smooth) target
  baseEdge : ∀ z, base (F.map (a.a z)) = F.map (a.a (edge z))
  diskEdge : ∀ z, disk (wall z) = wall (edge z)
  boundaryMap : ∀ x, base x ∈ boundary W.smooth ↔ x ∈ boundary W.smooth
  freeMap : ∀ x, disk x ∈ freeFace k q ↔ x ∈ freeFace k q
  center : ∀ z, disk (wall (rim z)) = wall (rim z)
  keep : ∀ x : SurgeryData.complement a,
    target (S.glue.old (base.symm (F.map x.val))) = S.glue.old (F.map x.val)
  insert : ∀ x, target (S.glue.block (disk.symm (free x))) = S.glue.block (free x)
  off : ∀ x ∈ boundary W.smooth, x ∉ range F.map →
    target (S.glue.old (base.symm x)) = S.glue.old x

namespace SeamChange
variable {S : Step F G a} (c : SeamChange S)

theorem edgeSmooth : openProduct (wallPlots k q) (wallPlots k q) c.edge := by
  refine ⟨c.edge.isOpenEmbedding,?_⟩
  intro z n s f x hx
  have m := c.diskSmooth.2 _ n s (wall ∘ f) x rfl
  rw [show c.disk ∘ (wall ∘ f) = wall ∘ (c.edge ∘ f) from funext fun y => c.diskEdge (f y)] at m
  exact m

theorem edgeInterior (z : Wall k q) : ‖(c.edge z).2.val‖ < 1 ↔ ‖z.2.val‖ < 1 := by
  have m := c.freeMap (wall z)
  rw [c.diskEdge] at m
  change (‖(c.edge z).2.val‖ = 1 ↔ ‖z.2.val‖ = 1) at m
  exact ⟨fun h => lt_of_le_of_ne z.2.property (mt m.mpr h.ne),
    fun h => lt_of_le_of_ne (c.edge z).2.property (mt m.mp h.ne)⟩

theorem wallMap (p : Handle k q) : c.disk p ∈ range wall ↔ p ∈ range wall := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨t,rfl⟩ := c.edge.surjective z
    exact ⟨t,c.disk.injective ((c.diskEdge t).trans h)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(c.diskEdge z).symm⟩

def push [CompactSpace W.X] : Pushout W Y (F.map ∘ a.a) := by
  let := Y.smooth.topologicalManifold.hausdorff
  letI : CompactSpace (Disk k) := isCompact_iff_compactSpace.mp
    (by simpa [Metric.closedBall] using! isCompact_closedBall (0 : V k) 1)
  letI : CompactSpace (Disk q) := isCompact_iff_compactSpace.mp
    (by simpa [Metric.closedBall] using! isCompact_closedBall (0 : V q) 1)
  have bo := c.target.isEmbedding.comp (S.glue.oldEmb.comp c.base.symm.isEmbedding)
  have bd := c.target.isEmbedding.comp (S.glue.blockEmb.comp c.disk.symm.isEmbedding)
  refine ⟨c.target ∘ S.glue.old ∘ c.base.symm,c.target ∘ S.glue.block ∘ c.disk.symm,
    bo,bd,?_,IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨bo.continuous,bd.continuous⟩)⟩
  · intro x p
    simp only [Function.comp_apply,c.target.injective.eq_iff,S.glue.meet]
    constructor
    · rintro ⟨z,hx,hp⟩
      exact ⟨c.edge z,(c.baseEdge z).symm.trans (c.base.eq_symm_apply.mp hx),
        (c.diskEdge z).symm.trans (c.disk.eq_symm_apply.mp hp)⟩
    · rintro ⟨z,rfl,rfl⟩
      obtain ⟨t,rfl⟩ := c.edge.surjective z
      exact ⟨t,c.base.eq_symm_apply.mpr (c.baseEdge t),
        c.disk.eq_symm_apply.mpr (c.diskEdge t)⟩
  · intro y
    obtain ⟨v,h⟩ := S.glue.quotientMap.surjective (c.target.symm y)
    cases v with
    | inl x =>
      refine ⟨Sum.inl (c.base x),?_⟩
      change c.target (S.glue.old (c.base.symm (c.base x))) = y
      rw [Homeomorph.symm_apply_apply]
      exact c.target.eq_symm_apply.mp h
    | inr p =>
      refine ⟨Sum.inr (c.disk p),?_⟩
      change c.target (S.glue.block (c.disk.symm (c.disk p))) = y
      rw [Homeomorph.symm_apply_apply]
      exact c.target.eq_symm_apply.mp h

variable [CompactSpace W.X]

theorem oldMove (x : W.X) : c.push.old (c.base x) = c.target (S.glue.old x) := by
  change c.target (S.glue.old (c.base.symm (c.base x))) = _
  rw [Homeomorph.symm_apply_apply]

theorem diskMove (x : Handle k q) : c.push.block (c.disk x) = c.target (S.glue.block x) := by
  change c.target (S.glue.block (c.disk.symm (c.disk x))) = _
  rw [Homeomorph.symm_apply_apply]

theorem signed (z : Wall k q) (h : signedPatch S.glue.toPushout z) :
    signedPatch c.push (c.edge z) := by
  obtain ⟨U,r,op,hz,hr,hi,j,l,g,hj,hl,hg,zero,side⟩ := h
  let V := c.edge.symm ⁻¹' U
  let e : V ≃ₜ U := c.edge.symm.subtype (fun x => Iff.rfl)
  have he (x : V) : c.edge (e x).val = x.val := c.edge.apply_symm_apply _
  have changeI (I : Set ℝ) :=
    stripChange c.edge.symm (inverseProduct c.edgeSmooth) e (fun _ => rfl) I
  refine ⟨V,r,op.preimage c.edge.symm.continuous,by
    change c.edge.symm (c.edge z) ∈ U
    rwa [Homeomorph.symm_apply_apply],hr,?_,
    c.target ∘ j ∘ Prod.map e id,c.base ∘ l ∘ Prod.map e id,c.disk ∘ g ∘ Prod.map e id,
    plotComp (plotComp (changeI _) hj) c.targetSmooth,
    plotComp (plotComp (changeI _) hl) c.baseSmooth,
    plotComp (plotComp (changeI _) hg) c.diskSmooth,?_,?_⟩
  · intro x hx
    have ht := (c.edgeInterior _).mpr (hi (show c.edge.symm x ∈ U from hx))
    rwa [Homeomorph.apply_symm_apply] at ht
  · intro p hp
    obtain ⟨hl,hg⟩ := zero (e p.1,p.2) hp
    change c.base (l (e p.1,p.2)) = F.map (a.a p.1.val) ∧
      c.disk (g (e p.1,p.2)) = wall p.1.val
    simp only [hl,hg,Function.comp_apply,c.baseEdge,c.diskEdge,he]
    exact ⟨True.intro,True.intro⟩
  · intro p t ht
    obtain ⟨hj,hg⟩ := side (e p.1,p.2) t ht
    exact ⟨(congrArg c.target hj).trans (c.oldMove _).symm,
      fun s hs => (congrArg c.target (hg s hs)).trans (c.diskMove _).symm⟩

def rounding (R : Rounding S.glue.toPushout) : Rounding c.push where
  radius := R.radius
  support := R.support
  pos := R.pos
  small := R.small
  graph := R.graph
  smooth := R.smooth
  domain := R.domain
  shape := R.shape
  change := R.change
  fixed := R.fixed
  chart := c.target ∘ R.chart
  left := c.base ∘ R.left
  right := c.disk ∘ R.right
  product := plotComp R.product c.targetSmooth
  leftProduct := plotComp R.leftProduct c.baseSmooth
  rightProduct := plotComp R.rightProduct c.diskSmooth
  leftFace := fun p => (c.boundaryMap _).trans (R.leftFace p)
  rightWall := fun p => (c.wallMap _).trans (R.rightWall p)
  rightFree := fun p => (c.freeMap _).trans (R.rightFree p)
  center := fun p h => (congrArg c.disk (R.center p h)).trans (c.center _)
  oldChart := fun p => (c.oldMove _).trans (congrArg c.target (R.oldChart p))
  blockChart := fun p => (c.diskMove _).trans (congrArg c.target (R.blockChart p))

theorem movedZone (R : Rounding S.glue.toPushout) :
    (c.rounding R).zone = c.target '' R.zone := by
  unfold Rounding.zone
  rw [image_image]
  rfl

def transport (R : Rounding S.glue.toPushout) (hz : R.zone = S.glue.rounding.zone) :
    Step F G a := by
  have off (x) (h : c.target x ∉ (c.rounding R).zone) :
      x ∉ S.glue.rounding.zone := by
    rw [c.movedZone,hz] at h
    exact fun hx => h (mem_image_of_mem _ hx)
  refine ⟨⟨c.push,S.glue.foot,c.rounding R,?_,?_,?_⟩,S.endMap,
    fun x => (S.oldEnd x).trans (c.keep x).symm,
    fun x => (S.newEnd x).trans (c.insert x).symm⟩
  · intro x hx ha
    have miss : c.base.symm x ∉ range (F.map ∘ a.a) := by
      rintro ⟨z,hz⟩
      exact ha ⟨c.edge z,(c.baseEdge z).symm.trans (c.base.eq_symm_apply.mp hz)⟩
    have h := S.glue.original _ (off _ hx) miss
    intro n s f y hy
    exact ((inverseProduct c.baseSmooth).2 _ n s f y hy).trans
      ((h n s _ y (congrArg c.base.symm hy)).trans
        (c.targetSmooth.2 _ n s (S.glue.old ∘ c.base.symm ∘ f) y rfl))
  · intro x hx ha
    have miss : c.disk.symm x ∉ range wall := by
      rw [← c.wallMap, Homeomorph.apply_symm_apply]
      exact ha
    have h := S.glue.added _ (off _ hx) miss
    intro n s f y hy
    exact ((inverseProduct c.diskSmooth).2 _ n s f y hy).trans
      ((h n s _ y (congrArg c.disk.symm hy)).trans
        (c.targetSmooth.2 _ n s (S.glue.block ∘ c.disk.symm ∘ f) y rfl))
  · intro z hx
    obtain ⟨t,rfl⟩ := c.edge.surjective z
    apply c.signed
    apply S.glue.glue
    apply off
    rwa [← c.oldMove,Function.comp_apply,c.baseEdge]

end SeamChange

theorem wallAction (h : Handle k q ≃ₜ Handle k q)
    (m : ∀ p, h p ∈ range wall ↔ p ∈ range wall) :
    ∃ e : Wall k q ≃ₜ Wall k q, ∀ z, h (wall z) = wall (e z) := by
  have w : IsEmbedding (@wall k q) := by
    let i : HandleData.Sphere k → Disk k := fun x => ⟨x.val,x.property.le⟩
    have hi : IsEmbedding i := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
    exact hi.prodMap IsEmbedding.id
  let u := w.toHomeomorph
  let v : range (@wall k q) ≃ₜ range (@wall k q) := h.subtype (fun p => (m p).symm)
  refine ⟨(u.trans v).trans u.symm,fun z => ?_⟩
  exact congrArg Subtype.val (u.apply_symm_apply (v (u z))).symm

/-- Move a relatively compact part of each raw panel into a prescribed
square, by diffeomorphisms with the indicated wall and boundary values. -/
def CanMovePanels (S : Step F G a) : Prop :=
  let R := S.glue.rounding
  ∀ r δ : ℝ, R.support < r → r < R.radius → 0 < δ → δ < R.support →
    ∃ c : SeamChange S,
      (∀ p : Rim k q × leftHalf R.radius, p.2.val ∈ square r →
        ∃ t, c.base (R.left p) = R.left t ∧ t.2.val ∈ square δ) ∧
      (∀ p : Rim k q × quadrant R.radius, p.2.val ∈ square r →
        ∃ t, c.disk (R.right p) = R.right t ∧ t.2.val ∈ square δ)

theorem compressOfPanels [CompactSpace W.X] (S : Step F G a) (h : CanMovePanels S) :
    Compressible S := by
  unfold Compressible
  intro R δ hd hs
  obtain ⟨r,lo,hi,T,zone,left,right⟩ := trimRounding R
  obtain ⟨c,l,g⟩ := h r δ lo hi hd hs
  refine ⟨c.transport T zone,rfl,c.off,?_,?_⟩
  · intro p
    change ∃ t, c.base (T.left p) = R.left t ∧ t.2.val ∈ square δ
    obtain ⟨t,e,ht⟩ := left p
    rw [e]
    exact l t ht
  · intro p
    change ∃ t, c.disk (T.right p) = R.right t ∧ t.2.val ∈ square δ
    obtain ⟨t,e,ht⟩ := right p
    rw [e]
    exact g t ht

def Corrected (S : Step F G a) {r δ : ℝ}
    (m : PanelMotion k q S.glue.rounding.radius r δ) : Prop :=
  let R := S.glue.rounding
  ∃ t : Y.X ≃ₜ Y.X, openProduct (charts Y.smooth) (charts Y.smooth) t ∧
    (∀ x : SurgeryData.complement a, ∀ p, R.left p = F.map x.val →
      t (S.glue.old (R.left (m.l.symm p))) = S.glue.old (R.left p)) ∧
    (∀ x : SurgeryData.complement a, F.map x.val ∉ range R.left →
      t (S.glue.old (F.map x.val)) = S.glue.old (F.map x.val)) ∧
    (∀ x, ∀ p, R.right p = free x →
      t (S.glue.block (R.right (m.h.symm p))) = S.glue.block (R.right p)) ∧
    (∀ x, free x ∉ range R.right → t (S.glue.block (free x)) = S.glue.block (free x)) ∧
    ∀ x ∈ boundary W.smooth, x ∉ range F.map → t (S.glue.old x) = S.glue.old x

theorem coordinatedWall (wallCover : wallInRightType.{u}) (S : Step F G a) {r δ : ℝ}
    (m : PanelMotion k q S.glue.rounding.radius r δ)
    (f : W.X ≃ₜ W.X) (g : Handle k q ≃ₜ Handle k q)
    (fl : ∀ x, f (S.glue.rounding.left x) = S.glue.rounding.left (m.l x))
    (fo : ∀ x, x ∉ range S.glue.rounding.left → f x = x)
    (gr : ∀ x, g (S.glue.rounding.right x) = S.glue.rounding.right (m.h x))
    (go : ∀ x, x ∉ range S.glue.rounding.right → g x = x)
    (z : Wall k q) :
    S.glue.old (f (F.map (a.a z))) = S.glue.block (g (wall z)) := by
  let R := S.glue.rounding
  have hit : S.glue.old (F.map (a.a z)) = S.glue.block (wall z) :=
    (S.glue.meet _ _).mpr ⟨z,rfl,rfl⟩
  by_cases hx : F.map (a.a z) ∈ range R.left
  · obtain ⟨y,hy⟩ := (wallCover S z).mp hx
    obtain ⟨x,hx⟩ := hx
    have same := R.product.1.injective (((R.oldChart x).symm.trans
      ((congrArg S.glue.old hx).trans hit)).trans
        ((congrArg S.glue.block hy).symm.trans (R.blockChart y)))
    have normal := congrArg Subtype.val (R.change.injective (congrArg Prod.snd same))
    obtain ⟨e,u⟩ := m.agree x y (congrArg Prod.fst same) normal
    rw [← hx,← hy,fl,gr,R.oldChart,R.blockChart]
    exact congrArg R.chart (Prod.ext e (congrArg R.change (Subtype.ext u)))
  · rw [fo _ hx,go _ (mt (wallCover S z).mpr hx)]
    exact hit

set_option maxHeartbeats 700000 in
theorem moveByPanels (wallCover : wallInRightType.{u}) (S : Step F G a)
    (h : ∀ r δ : ℝ, S.glue.rounding.support < r → r < S.glue.rounding.radius →
      0 < δ → δ < S.glue.rounding.support →
        ∃ m : PanelMotion k q S.glue.rounding.radius r δ, Corrected S m) :
    CanMovePanels S := by
  let := W.smooth.topologicalManifold.hausdorff
  unfold CanMovePanels
  intro R r δ hr hr' hd hd'
  obtain ⟨m,ht⟩ := h r δ hr hr' hd hd'
  obtain ⟨t,st,tl,tl',tg,tg',toff⟩ := ht
  obtain ⟨K,ck,fixl⟩ := m.kl
  obtain ⟨J,cj,fixh⟩ := m.kh
  obtain ⟨f,sf,fl,fo⟩ := extendMotion (chartGerms W) R.leftProduct m.l m.sl ck fixl
  obtain ⟨g,sg,gr,go⟩ := extendMotion handleGerms R.rightProduct m.h m.sh cj fixh
  have gw (p) : g p ∈ range wall ↔ p ∈ range wall := by
    by_cases h : p ∈ range R.right
    · obtain ⟨x,rfl⟩ := h
      rw [gr,R.rightWall,R.rightWall,m.side]
    · rw [go p h]
  obtain ⟨e,he⟩ := wallAction g gw
  have fe (z) : f (F.map (a.a z)) = F.map (a.a (e z)) := by
    apply S.glue.oldEmb.injective
    rw [coordinatedWall wallCover S m f g fl fo gr go,he]
    exact ((S.glue.meet _ _).mpr ⟨e z,rfl,rfl⟩).symm
  have bf (p) : f p ∈ boundary W.smooth ↔ p ∈ boundary W.smooth := by
    by_cases h : p ∈ range R.left
    · obtain ⟨x,rfl⟩ := h
      rw [fl,R.leftFace,R.leftFace,m.face]
    · rw [fo p h]
  have bg (p) : g p ∈ freeFace k q ↔ p ∈ freeFace k q := by
    by_cases h : p ∈ range R.right
    · obtain ⟨x,rfl⟩ := h
      rw [gr,R.rightFree,R.rightFree,m.top]
    · rw [go p h]
  have center (z) : g (wall (rim z)) = wall (rim z) := by
    have hr := R.pos.trans R.small
    let p : Rim k q × quadrant R.radius := (z,⟨(0,0),by simp [quadrant,square,hr]⟩)
    have eq : R.right p = wall (rim z) := R.center p rfl
    rw [← eq,gr,m.center p rfl]
  have old (x : SurgeryData.complement a) :
      t (S.glue.old (f.symm (F.map x.val))) = S.glue.old (F.map x.val) := by
    by_cases h : F.map x.val ∈ range R.left
    · obtain ⟨p,hp⟩ := h
      have eq : f.symm (R.left p) = R.left (m.l.symm p) :=
        f.symm_apply_eq.mpr (by rw [fl,Homeomorph.apply_symm_apply])
      rw [← hp,eq]
      exact tl x p hp
    · rw [f.symm_apply_eq.mpr (fo _ h).symm]
      exact tl' x h
  have disk (x) :
      t (S.glue.block (g.symm (free x))) = S.glue.block (free x) := by
    by_cases h : free x ∈ range R.right
    · obtain ⟨p,hp⟩ := h
      have eq : g.symm (R.right p) = R.right (m.h.symm p) :=
        g.symm_apply_eq.mpr (by rw [gr,Homeomorph.apply_symm_apply])
      rw [← hp,eq]
      exact tg x p hp
    · rw [g.symm_apply_eq.mpr (go _ h).symm]
      exact tg' x h
  have off (x) (hx : x ∈ boundary W.smooth) (ha : x ∉ range F.map) :
      t (S.glue.old (f.symm x)) = S.glue.old x := by
    have h : x ∉ range R.left := by
      rintro ⟨p,rfl⟩
      exact ha (leftBoundary S p hx)
    rw [f.symm_apply_eq.mpr (fo _ h).symm]
    exact toff x hx ha
  exact ⟨⟨f,g,t,e,sf,sg,st,fe,he,bf,bg,center,old,disk,off⟩,
    fun p hp => ⟨m.l p,fl p,m.leftSmall p hp⟩,
    fun p hp => ⟨m.h p,gr p,m.rightSmall p hp⟩⟩

/-- The level isotopy corrects the inverse panel motions on both exposed
faces. Its extension fixes the other boundary components of the old body. -/
theorem correctedOfPanelTrace (tracePanels : panelTraceType.{u})
    (hk : 1 ≤ k) (kd : k < d) (S : Step F G a) {r δ : ℝ}
    (hd : 0 < δ) (hs : δ < S.glue.rounding.support)
    (hr : S.glue.rounding.support < r) (hi : r < S.glue.rounding.radius)
    (m : PanelMotion k q S.glue.rounding.radius r δ) (path : PanelPath m) :
    Corrected S m := by
  obtain ⟨φ,keepIn,keepOut,freeIn,freeOut⟩ := tracePanels hk kd a.dim S hd hs hr hi m path
  obtain ⟨t,smooth,onFace,offFace⟩ := extendLevelPath G φ
  have restore {v w : Y.X}
      (h : ∃ y : M.X, G.map y = v ∧ G.map (φ.act 1 y) = w) : t v = w := by
    obtain ⟨y,rfl,rfl⟩ := h
    exact onFace y
  refine ⟨t,smooth,fun x p hp => restore (keepIn x p hp),
    fun x hx => restore (keepOut x hx),fun x p hp => restore (freeIn x p hp),
    fun x hx => restore (freeOut x hx),?_⟩
  intro x hx away
  obtain ⟨reg,miss⟩ := regularStep S hx away
  exact offFace _ ((regularBoundary reg).mpr hx) miss

end JointTopology.ReorderData.Lower

namespace JointTopology.Surgery
open ReorderData ReorderData.Lower
universe u

/-- Localize the rounding charts and move the selected lower handle first,
retaining the incoming map, all marked free faces and the residual collar bounds. -/
theorem isolateLower_conditional :
    panelTraceType.{u} → wallInRightType.{u} → isolateLowerType.{u} := by
  intro tracePanels wallCover
  apply isolateOfCompression
  intro d k L M W Y F G a hk kd compactW S
  let := compactW
  apply compressOfPanels S
  apply moveByPanels wallCover S
  intro r δ hr hi hd hs
  obtain ⟨m,path⟩ := panelMotionExists (k := k) (q := d+1-k) hd (hs.trans hr) hi
  exact ⟨m,correctedOfPanelTrace tracePanels hk kd S hd hs hr hi m path⟩

end JointTopology.Surgery

universe v8_closure_29d88371d26b8160_u0
theorem _root_.«JointTopology».«Surgery».«isolateLower» : _root_.«JointTopology».«ReorderData».«isolateLowerType».{v8_closure_29d88371d26b8160_u0} :=
  @_root_.«JointTopology».«Surgery».«isolateLower_conditional».{v8_closure_29d88371d26b8160_u0} (@_root_.«JointTopology».«ReorderData».«Lower».«panelTrace».{v8_closure_29d88371d26b8160_u0}) (@_root_.«JointTopology».«ReorderData».«Lower».«wallInRight».{v8_closure_29d88371d26b8160_u0})
