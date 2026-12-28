import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelUpperEnds
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1

noncomputable section
namespace JointTopology.Cancellation
open HandleData SurgeryData Surgery Surgery.TraceCharts Set Filter Topology C3_1
open scoped ContDiff
universe u
attribute [local instance] Radial.sphereCompact Radial.ballCompact
set_option maxHeartbeats 800000

namespace MarkedAttachment
variable {d k q : ℕ} [NeZero k] [NeZero q] {A M P : Closed.{u} d}
    {D : Cobordism A M} {E : Cobordism A P} {N : Framing M (k+1) q}
    (B : MarkedAttachment D E N)

lemma faceEmb {W : Body.{u} (d+1)} (F : Face W M) : IsEmbedding F.map := by
  have := M.closed.1
  have := W.smooth.topologicalManifold.hausdorff
  have h := faceParam F
  exact ((continuous_iff_continuousAt.mpr fun x => (h.sm x).1).isClosedEmbedding h.inj).isEmbedding

def keep (x : complement N) : P.X :=
  Classical.choose (show B.glue.old (D.outgoing.map x.val) ∈ range E.outgoing.map by
    rw [B.cover]; exact Or.inl ⟨x,rfl⟩)

def ins (y : Wall q (k+1)) : P.X :=
  Classical.choose (show B.glue.block (free y) ∈ range E.outgoing.map by
    rw [B.cover]; exact Or.inr ⟨y,rfl⟩)

lemma kept (x : complement N) : E.outgoing.map (B.keep x) = B.glue.old (D.outgoing.map x.val) :=
  Classical.choose_spec (show B.glue.old (D.outgoing.map x.val) ∈ range E.outgoing.map by
    rw [B.cover]; exact Or.inl ⟨x,rfl⟩)

lemma inserted (y : Wall q (k+1)) : E.outgoing.map (B.ins y) = B.glue.block (free y) :=
  Classical.choose_spec (show B.glue.block (free y) ∈ range E.outgoing.map by
    rw [B.cover]; exact Or.inr ⟨y,rfl⟩)

lemma covers (x : P.X) : x ∈ range B.keep ∪ range B.ins := by
  have h := mem_range_self (f := E.outgoing.map) x
  rw [B.cover] at h
  rcases h with ⟨y,hy⟩|⟨y,hy⟩
  · exact Or.inl ⟨y,(faceEmb _).injective ((B.kept y).trans hy)⟩
  · exact Or.inr ⟨y,(faceEmb _).injective ((B.inserted y).trans hy)⟩

lemma meet (x : complement N) (y : Wall q (k+1)) :
    B.keep x = B.ins y ↔ ∃ z : Rim (k+1) q, x.val = N.a (rim z) ∧ y = rim z.swap := by
  rw [← (faceEmb E.outgoing).injective.eq_iff,B.kept,B.inserted,B.glue.meet]
  constructor
  · rintro ⟨w,h,e⟩
    have h₁ := congrArg (fun p : Handle (k+1) q => p.1.val) e
    have h₂ := congrArg (fun p : Handle (k+1) q => p.2.val) e
    exact ⟨(w.1,y.1),((faceEmb D.outgoing).injective h).symm.trans
      (congrArg N.a (Prod.ext rfl (Subtype.ext h₂))),Prod.ext rfl (Subtype.ext h₁.symm)⟩
  · rintro ⟨z,h,rfl⟩
    exact ⟨rim z,congrArg D.outgoing.map h.symm,rfl⟩

lemma topology : IsEmbedding B.keep ∧ IsEmbedding B.ins ∧
    IsQuotientMap (Sum.elim B.keep B.ins) := by
  have := M.closed.1
  have := P.smooth.topologicalManifold.hausdorff
  have : CompactSpace (complement N) :=
    isCompact_iff_compactSpace.mp (open_foot N).isClosed_compl.isCompact
  have F := faceEmb E.outgoing
  have hk : IsEmbedding (E.outgoing.map ∘ B.keep) := by
    rw [show E.outgoing.map ∘ B.keep = B.glue.old ∘ D.outgoing.map ∘ Subtype.val from funext B.kept]
    exact B.glue.oldEmb.comp ((faceEmb _).comp .subtypeVal)
  have hi : IsEmbedding (E.outgoing.map ∘ B.ins) := by
    rw [show E.outgoing.map ∘ B.ins = B.glue.block ∘ free from funext B.inserted]
    apply B.glue.blockEmb.comp
    have := E.W.smooth.topologicalManifold.hausdorff
    have hc : Continuous (@free (k+1) q) := by unfold free wall; fun_prop
    refine (hc.isClosedEmbedding ?_).isEmbedding
    intro x y e
    exact Prod.ext (Subtype.ext (congrArg (fun p : Handle (k+1) q => p.2.val) e))
      (congrArg Prod.fst e)
  have h := F.isInducing.continuous_iff.mpr hk.continuous
  have i := F.isInducing.continuous_iff.mpr hi.continuous
  have c := h.sumElim i
  refine ⟨.of_comp h F.continuous hk,.of_comp i F.continuous hi,c.isClosedMap.isQuotientMap c ?_⟩
  intro x
  rcases B.covers x with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact ⟨.inl y,rfl⟩
  · exact ⟨.inr y,rfl⟩


local notation "Strip" => Rim (k+1) q × Both B.glue.rounding.radius

def edge (p : Strip) : Rim (k+1) q × B.glue.rounding.domain := (p.1,B.glue.rounding.change (edgePoint p.2))

lemma onGraph (p : angle B.glue.rounding.radius) (z : Rim (k+1) q) :
    B.glue.rounding.chart (z,B.glue.rounding.change p) ∈ range E.outgoing.map ↔
      p.val.1 + p.val.2 = -|p.val.1-p.val.2| := by
  rw [B.graph]
  obtain ⟨h,e⟩ := B.axes p
  change _ + _ = B.glue.rounding.graph ((B.glue.rounding.change p).val.1 - (B.glue.rounding.change p).val.2) ↔ _
  rw [h]
  exact e

lemma edgeMem (p : Strip) : B.glue.rounding.chart (B.edge p) ∈ range E.outgoing.map := by
  apply (B.onGraph _ _).mpr
  rw [(edgePoint_eq p.2).1,(edgePoint_eq p.2).2]

def seam (p : Strip) := Classical.choose (B.edgeMem p)
lemma mapped (p : Strip) : E.outgoing.map (B.seam p) = B.glue.rounding.chart (B.edge p) :=
  Classical.choose_spec (B.edgeMem p)

lemma seamRange : range B.seam = E.outgoing.map ⁻¹' range B.glue.rounding.chart := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,(B.mapped p).symm⟩
  rintro ⟨⟨z,b⟩,h⟩
  obtain ⟨p,rfl⟩ := B.glue.rounding.change.surjective b
  obtain ⟨t,rfl⟩ := edgeRange p ((B.onGraph p z).mp ⟨x,h.symm⟩)
  exact ⟨(z,t),(faceEmb E.outgoing).injective ((B.mapped _).trans h)⟩

lemma seamOpen : IsOpenEmbedding B.seam := by
  have hi : IsEmbedding B.edge :=
    IsEmbedding.id.prodMap (B.glue.rounding.change.isEmbedding.comp edgeEmbedding)
  have h : IsEmbedding (E.outgoing.map ∘ B.seam) := by
    rw [show E.outgoing.map ∘ B.seam = B.glue.rounding.chart ∘ B.edge from funext B.mapped]
    exact B.glue.rounding.product.1.isEmbedding.comp hi
  have F := faceEmb E.outgoing
  refine ⟨.of_comp (F.isInducing.continuous_iff.mpr h.continuous) F.continuous h,?_⟩
  rw [B.seamRange]
  exact B.glue.rounding.product.1.isOpen_range.preimage F.continuous

lemma leftAxis (p : Strip) (h : 0 ≤ p.2.val) :
    ∃ l : Rim (k+1) q × leftHalf B.glue.rounding.radius, l.1 = p.1 ∧ l.2.val = (0,-p.2.val) ∧
      E.outgoing.map (B.seam p) = B.glue.old (B.glue.rounding.left l) := by
  have e : (edgePoint p.2).val = (0,-p.2.val) := by
    simp [edgePoint,min_eq_right h,min_eq_left (neg_nonpos.mpr h)]
  let l : Rim (k+1) q × leftHalf B.glue.rounding.radius :=
    (p.1,⟨_,(edgePoint p.2).property.1,by rw [e]⟩)
  exact ⟨l,rfl,e,(B.mapped p).trans (B.glue.rounding.oldChart l).symm⟩

lemma rightAxis (p : Strip) (h : p.2.val ≤ 0) :
    ∃ l : Rim (k+1) q × quadrant B.glue.rounding.radius, l.1 = p.1 ∧ l.2.val = (p.2.val,0) ∧
      E.outgoing.map (B.seam p) = B.glue.block (B.glue.rounding.right l) := by
  have e : (edgePoint p.2).val = (p.2.val,0) := by
    simp [edgePoint,min_eq_left h,min_eq_right (neg_nonneg.mpr h)]
  let l : Rim (k+1) q × quadrant B.glue.rounding.radius :=
    (p.1,⟨_,(edgePoint p.2).property.1,by rw [e]; exact h,by rw [e]⟩)
  exact ⟨l,rfl,e,(B.mapped p).trans (B.glue.rounding.blockChart l).symm⟩

lemma center (p : Strip) (h : p.2.val = 0) : B.seam p = B.ins (rim p.1.swap) := by
  obtain ⟨l,hl,e,he⟩ := B.rightAxis p h.le
  apply (faceEmb E.outgoing).injective
  rw [he,B.inserted,B.glue.rounding.center l (by rw [e,h]),hl]
  rfl


lemma pos : 0 < B.glue.rounding.radius := B.glue.rounding.pos.trans B.glue.rounding.small

def mid (z : Rim (k+1) q) : Strip := (z,⟨0,neg_lt_zero.mpr B.pos,B.pos⟩)

lemma rimIns (z : Rim (k+1) q) : B.ins (rim z.swap) = B.seam (B.mid z) :=
  (B.center (B.mid z) rfl).symm

lemma sides (p : Strip) :
    (B.seam p ∈ range B.keep ↔ 0 ≤ p.2.val) ∧
    (B.seam p ∈ range B.ins ↔ p.2.val ≤ 0) := by
  have hk : B.seam p ∈ range B.keep → 0 ≤ p.2.val := by
    rintro ⟨x,hx⟩
    by_contra! hn
    obtain ⟨l,_,e,he⟩ := B.rightAxis p hn.le
    rw [← hx,B.kept] at he
    obtain ⟨z,_,hz⟩ := (B.glue.meet _ _).mp he
    have ht := (B.glue.rounding.rightWall l).mp ⟨z,hz⟩
    rw [e] at ht
    exact hn.ne ht
  have hi : B.seam p ∈ range B.ins → p.2.val ≤ 0 := by
    rintro ⟨y,hy⟩
    by_contra! hp
    obtain ⟨l,_,_,he⟩ := B.leftAxis p hp.le
    rw [← hy,B.inserted] at he
    obtain ⟨w,_,hw⟩ := (B.glue.meet _ _).mp he.symm
    have ey : y = rim (w.1,y.1).swap :=
      Prod.ext rfl (Subtype.ext (congrArg (fun v : Handle (k+1) q => v.1.val) hw).symm)
    rw [ey,B.rimIns] at hy
    exact hp.ne (congrArg (fun t : Strip => t.2.val) (B.seamOpen.injective hy))
  refine ⟨⟨hk,fun h => ?_⟩,⟨hi,fun h => ?_⟩⟩
  · rcases B.covers (B.seam p) with a|a
    · exact a
    have hm : N.a (rim p.1) ∈ complement N := by
      rintro ⟨z,hz,ez⟩
      rw [N.emb.injective ez] at hz
      exact (not_lt.mpr p.1.2.property.ge) hz
    exact ⟨⟨_,hm⟩,((B.meet _ _).mpr ⟨p.1,rfl,rfl⟩).trans (B.center p (le_antisymm (hi a) h)).symm⟩
  · rcases B.covers (B.seam p) with a|a
    · exact ⟨_,(B.center p (le_antisymm h (hk a))).symm⟩
    exact a

lemma outside (x : P.X) (hx : x ∉ range B.seam) : E.outgoing.map x ∉ B.glue.rounding.zone := by
  rw [B.seamRange] at hx
  rintro ⟨w,_,e⟩
  exact hx ⟨w,e⟩

lemma awayKeep (x : complement N) (hx : B.keep x ∉ range B.seam) :
    D.outgoing.map x.val ∉ range (D.outgoing.map ∘ N.a) := by
  rintro ⟨w,hw⟩
  have e : N.a w = x.val := (faceEmb D.outgoing).injective hw
  have hn : ‖w.2.val‖ = 1 :=
    le_antisymm w.2.property (not_lt.mp fun h => x.property ⟨w,h,e⟩)
  let z : Rim (k+1) q := (w.1,⟨_,hn⟩)
  exact hx ⟨B.mid z,((B.meet x _).mpr ⟨z,e.symm,rfl⟩ |>.trans (B.rimIns z)).symm⟩

lemma awayIns (y : Wall q (k+1)) (hy : B.ins y ∉ range B.seam) :
    free y ∉ range wall := by
  rintro ⟨w,hw⟩
  have ey : y = rim (w.1,y.1).swap :=
    Prod.ext rfl (Subtype.ext (congrArg (fun v : Handle (k+1) q => v.1.val) hw).symm)
  exact hy ⟨_,(B.rimIns (w.1,y.1)).symm.trans (congrArg B.ins ey.symm)⟩

open Radial SmoothManifolds
variable {n : ℕ} {s : Set (ModelData.Euclidean n)} {x : s}

lemma line (t : Both B.glue.rounding.radius) :
    (B.glue.rounding.change (edgePoint t)).val = ((B.glue.rounding.graph t.val + t.val)/2,(B.glue.rounding.graph t.val - t.val)/2) := by
  obtain ⟨hd,hs⟩ := B.axes (edgePoint t)
  rw [(edgePoint_eq t).1] at hd hs
  have he := hs.mpr (edgePoint_eq t).2
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

lemma seamTest (f : s → Strip) (x : s) :
    ambient (fun p : Strip => (p.1.1.val,p.1.2.val,p.2.val)) s f x ↔
      charts P.smooth s (B.seam ∘ f) x := by
  rw [Prepared.paramPlots (faceParam E.outgoing) (faceEmb _) (B.seam ∘ f),
    ← Function.comp_assoc,show E.outgoing.map ∘ B.seam = B.glue.rounding.chart ∘ B.edge from funext B.mapped,
    Function.comp_assoc]
  refine Iff.trans ?_ (B.glue.rounding.product.2 _ n s (B.edge ∘ f) x rfl)
  change Good x (fun t => ((f t).1.1.val,(f t).1.2.val,(f t).2.val)) ↔
    Good x (fun t => ((f t).1.1.val,(f t).1.2.val,(B.glue.rounding.change (edgePoint (f t).2)).val))
  refine goodPair.trans (Iff.trans ?_ goodPair.symm)
  refine and_congr Iff.rfl (goodPair.trans (Iff.trans ?_ goodPair.symm))
  refine and_congr Iff.rfl ?_
  constructor
  · intro h
    simp only [B.line]
    have hg : ContDiff ℝ ∞ (fun t => ((B.glue.rounding.graph t + t)/2,(B.glue.rounding.graph t - t)/2)) :=
      ((B.glue.rounding.smooth.add contDiff_id).div_const _).prodMk ((B.glue.rounding.smooth.sub contDiff_id).div_const _)
    exact ambient_comp (i := id) h isOpen_univ (mem_univ _) hg.contDiffOn
  · intro h
    have he : (fun t => (f t).2.val) = fun t =>
        (B.glue.rounding.change (edgePoint (f t).2)).val.1 - (B.glue.rounding.change (edgePoint (f t).2)).val.2 :=
      funext fun t => ((B.axes _).1.trans (edgePoint_eq (f t).2).1).symm
    rw [he]
    exact ambient_comp (i := id) h isOpen_univ (mem_univ _)
      (g := fun z : Plane => z.1-z.2) (contDiff_fst.sub contDiff_snd).contDiffOn

lemma lift {X : Type*} [TopologicalSpace X] (f : s → X) (i : X → P.X)
    (hi : Continuous i) (h : ContinuousAt f x) (hx : i (f x) ∈ range B.seam) :
    ∃ g : s → Strip, (∀ t, B.seam (g t) ∈ range i) ∧ B.seam ∘ g =ᶠ[𝓝 x] i ∘ f := by
  classical
  obtain ⟨p,hp⟩ := hx
  let g (t : s) := if ht : i (f t) ∈ range B.seam then Classical.choose ht else p
  have eq (t : s) (ht : i (f t) ∈ range B.seam) : B.seam (g t) = i (f t) := by
    rw [show g t = Classical.choose ht from dite_eq_left ht]
    exact Classical.choose_spec ht
  refine ⟨g,fun t => ?_,((hi.continuousAt.comp h).eventually
    (B.seamOpen.isOpen_range.eventually_mem ⟨p,hp⟩)).mono eq⟩
  by_cases ht : i (f t) ∈ range B.seam
  · exact ⟨_,(eq t ht).symm⟩
  rw [show g t = p from dite_eq_right ht]
  exact ⟨_,hp.symm⟩


lemma keepTest (f : s → complement N) (x : s) :
    charts M.smooth s (Subtype.val ∘ f) x ↔ charts P.smooth s (B.keep ∘ f) x := by
  by_cases hf : ContinuousAt f x
  · refine (Prepared.paramPlots (faceParam D.outgoing) (faceEmb _) _ _).trans ?_
    by_cases hx : B.keep (f x) ∈ range B.seam
    · obtain ⟨g,hg,eg⟩ := B.lift f B.keep B.topology.1.continuous hf hx
      choose l hl he el using fun t => B.leftAxis (g t) ((B.sides _).1.mp (hg t))
      have ej : B.glue.rounding.left ∘ l =ᶠ[𝓝 x] D.outgoing.map ∘ Subtype.val ∘ f := by
        filter_upwards [eg] with t ht
        exact B.glue.oldEmb.injective ((el t).symm.trans
          ((congrArg E.outgoing.map ht).trans (B.kept _)))
      refine (DGlue.chartsCongr D.W.smooth ej).symm.trans ?_
      refine (B.glue.rounding.leftProduct.2 _ n s l x rfl).symm.trans ?_
      refine Iff.trans ?_ ((B.seamTest g x).trans (DGlue.chartsCongr P.smooth eg))
      refine (goodSeam l).trans ?_
      change _ ↔ Good x (fun t => ((g t).1.1.val,(g t).1.2.val,(g t).2.val))
      simp only [hl,he,goodPair,goodNeg]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        ⟨And.right,fun h => ⟨Prepared.goodZero,h⟩⟩
    have hz := B.outside _ hx
    rw [B.kept] at hz
    rw [Prepared.paramPlots (faceParam E.outgoing) (faceEmb _) (B.keep ∘ f),
      ← Function.comp_assoc (f := E.outgoing.map) (g := B.keep),
      show E.outgoing.map ∘ B.keep = B.glue.old ∘ D.outgoing.map ∘ Subtype.val from funext B.kept]
    exact B.glue.original _ hz (B.awayKeep _ hx) n s (D.outgoing.map ∘ Subtype.val ∘ f) x rfl
  exact iff_of_false (fun h => hf (IsInducing.subtypeVal.continuousAt_iff.mpr h.1))
    (fun h => hf (B.topology.1.isInducing.continuousAt_iff.mpr h.1))


lemma insTest (f : s → Wall q (k+1)) (x : s) :
    wallPlots q (k+1) s f x ↔ charts P.smooth s (B.ins ∘ f) x := by
  by_cases hf : ContinuousAt f x
  · refine (Prepared.handleSwap f).symm.trans ?_
    by_cases hx : B.ins (f x) ∈ range B.seam
    · obtain ⟨g,hg,eg⟩ := B.lift f B.ins B.topology.2.1.continuous hf hx
      choose l hl he el using fun t => B.rightAxis (g t) ((B.sides _).2.mp (hg t))
      have ej : B.glue.rounding.right ∘ l =ᶠ[𝓝 x] free ∘ f := by
        filter_upwards [eg] with t ht
        exact B.glue.blockEmb.injective ((el t).symm.trans
          ((congrArg E.outgoing.map ht).trans (B.inserted _)))
      refine (Prepared.handleCongr ej).symm.trans ?_
      refine (B.glue.rounding.rightProduct.2 _ n s l x rfl).symm.trans ?_
      refine Iff.trans ?_ ((B.seamTest g x).trans (DGlue.chartsCongr P.smooth eg))
      refine (goodSeam l).trans ?_
      change _ ↔ Good x (fun t => ((g t).1.1.val,(g t).1.2.val,(g t).2.val))
      simp only [hl,he,goodPair]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        ⟨And.left,fun h => ⟨h,Prepared.goodZero⟩⟩
    have hz := B.outside _ hx
    rw [B.inserted] at hz
    rw [Prepared.paramPlots (faceParam E.outgoing) (faceEmb _) (B.ins ∘ f),
      ← Function.comp_assoc,
      show E.outgoing.map ∘ B.ins = B.glue.block ∘ free from funext B.inserted]
    exact B.glue.added _ hz (B.awayIns _ hx) n s (free ∘ f) x rfl
  refine iff_of_false ?_ (fun h => hf (B.topology.2.1.isInducing.continuousAt_iff.mpr h.1))
  rintro ⟨U,ho,hx,G,hG,he⟩
  have ee : IsEmbedding (fun p : Wall q (k+1) => (p.1.val,p.2.val)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  exact hf (ee.isInducing.continuousAt_iff.mpr
    (((hG.contDiffAt (ho.mem_nhds hx)).continuousAt.comp continuous_subtype_val.continuousAt).congr he))

def replacement : Replacement N P where
  keep := B.keep
  insert := B.ins
  kept := B.topology.1
  inserted := B.topology.2.1
  keepSmooth := fun _ _ _ f x _ => B.keepTest f x
  insertSmooth := fun _ _ _ f x _ => B.insTest f x
  meet := B.meet
  quotientMap := B.topology.2.2
  width := B.glue.rounding.radius
  pos := B.pos
  seam := B.seam
  product := ⟨B.seamOpen,fun _ _ _ f x _ => B.seamTest f x⟩
  center := B.center
  sides := B.sides

end MarkedAttachment

theorem completeStep : completeStepType.{u} := by
  intro d k q _ _ A M P D E N B
  exact ⟨⟨B.glue,B.replacement,B.kept,B.inserted⟩,rfl⟩

end JointTopology.Cancellation

