import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SLayerRetract
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace JointTopology.LayerRetract
open HandleData SurgeryData CoreData LayerData Set Topology
universe u

private def gap (a b : ℝ) := max 0 (-max a b)

private lemma gap_zero {a b : ℝ} (h : 0 ≤ a ∨ 0 ≤ b) : gap a b = 0 :=
  max_eq_left (neg_nonpos.mpr (le_max_iff.mpr h))

private lemma stay {r a b : ℝ} (ha : |a| < r) (_hb : |b| < r) (t : unitInterval) :
    |a + t.val * gap a b| < r := by
  have lo : 0 ≤ gap a b := le_max_left _ _
  have up : a + gap a b < r := by
    unfold gap
    rcases max_choice 0 (-max a b) with e|e <;> rw [e] <;>
      linarith [(abs_lt.mp ha).2, le_max_left a b, abs_nonneg a]
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp ha).1, mul_nonneg t.property.1 lo],
    by linarith [mul_le_of_le_one_left lo t.property.2]⟩

theorem seamMotion : LayerData.seamMotion := by
  intro r φ h D
  constructor
  · rintro ⟨a,b⟩ ⟨hs,ha⟩
    refine ⟨hs,?_⟩
    change -φ (a-b) ≤ a+b
    change 0 ≤ a ∨ 0 ≤ b at ha
    rcases ha with ha|ha <;> linarith [h (a-b),le_abs_self (a-b), neg_le_abs (a-b)]
  let H : unitInterval × D → D := fun z =>
    let a := z.2.val.1
    let b := z.2.val.2
    let c := z.1.val * gap a b
    have hs : |a| < r ∧ |b| < r := z.2.property.1
    ⟨(a+c,b+c), ⟨stay hs.1 hs.2 z.1, by
      change |b + z.1.val * gap a b| < r
      unfold gap
      rw [max_comm a b]
      exact stay hs.2 hs.1 z.1⟩, by
      change -φ (a+c-(b+c)) ≤ a+c+(b+c)
      rw [add_sub_add_right_eq_sub]
      have hp : -φ (a-b) ≤ a+b := z.2.property.2
      have hc : 0 ≤ c := mul_nonneg z.1.property.1 (le_max_left _ _)
      linarith⟩
  refine ⟨H,⟨?_,?_,?_,?_⟩,?_⟩
  · apply IsEmbedding.subtypeVal.continuous_iff.mpr
    dsimp [Function.comp_def,H,gap]
    fun_prop
  · intro p
    apply Subtype.ext
    simp [H]
  · rintro ⟨⟨a,b⟩,hp⟩
    refine ⟨(H (1,⟨(a,b),hp⟩)).property.1,?_⟩
    change 0 ≤ a + (1 : unitInterval).val * gap a b ∨ 0 ≤ b + (1 : unitInterval).val * gap a b
    simp only [show (1 : unitInterval).val = 1 from rfl, one_mul]
    have e : -max a b ≤ gap a b := le_max_right _ _
    rcases max_choice a b with h|h <;> rw [h] at e
    · left; linarith
    · right; linarith
  · intro t p hp
    have e := gap_zero (a := p.val.1) (b := p.val.2) hp.2
    apply Subtype.ext
    simp [H,e]
  · rintro t ⟨⟨a,b⟩,hp⟩
    have e : max (a+b) (-|a-b|) = a+b+2*gap a b := by
      unfold gap
      rcases le_total a b with h|h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        rcases le_total 0 b with h'|h'
        · rw [max_eq_left (by linarith : -( -(a-b)) ≤ a+b), max_eq_left (neg_nonpos.mpr h')]
          ring
        · rw [max_eq_right (by linarith : a+b ≤ - -(a-b)), max_eq_right (neg_nonneg.mpr h')]
          ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        rcases le_total 0 a with h'|h'
        · rw [max_eq_left (by linarith : -(a-b) ≤ a+b), max_eq_left (neg_nonpos.mpr h')]
          ring
        · rw [max_eq_right (by linarith : a+b ≤ -(a-b)), max_eq_right (neg_nonneg.mpr h')]
          ring
    dsimp only [H]
    rw [e]
    constructor <;> ring

private lemma closedLeft {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Z} {g : Y → Z}
    (hq : IsQuotientMap (Sum.elim f g)) (hc : IsClosed (g ⁻¹' range f)) :
    IsClosed (range f) := by
  apply hq.isCoinducing.isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  exact ⟨by change IsClosed (f ⁻¹' range f); simp, hc⟩

theorem gluedCut : LayerData.gluedCut.{u} := by
  intro d M W Y s h
  apply closedLeft h
  have e : s.strip ⁻¹' range s.old = {z | z.2 = 0} := Set.ext s.meet
  rw [e]
  exact isClosed_eq continuous_snd continuous_const

private lemma paste {X Y Z T : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Z} {g : Y → Z}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hq : IsQuotientMap (Sum.elim f g))
    {A : unitInterval × X → T} {B : unitInterval × Y → T}
    (ha : Continuous A) (hb : Continuous B)
    (eq : ∀ t x y, f x = g y → A (t,x) = B (t,y)) :
    ∃ H : unitInterval × Z → T, Continuous H ∧
      (∀ t x, H (t,f x) = A (t,x)) ∧ ∀ t y, H (t,g y) = B (t,y) := by
  choose s hs using hq.surjective
  let J (t : unitInterval) := Sum.elim (fun x => A (t,x)) (fun y => B (t,y))
  let H := fun p : unitInterval × Z => J p.1 (s p.2)
  have e (t : unitInterval) (z : X ⊕ Y) : H (t,Sum.elim f g z) = J t z := by
    change J t (s _) = _
    generalize hx : Sum.elim f g z = w
    have h := (hs w).trans hx.symm
    revert h
    generalize s w = v
    cases v <;> cases z
    · exact fun h => congrArg (fun x => A (t,x)) (hf h)
    · exact eq t _ _
    · exact fun h => (eq t _ _ h.symm).symm
    · exact fun h => congrArg (fun y => B (t,y)) (hg h)
  refine ⟨H,?_,fun t x => e t (.inl x),fun t y => e t (.inr y)⟩
  apply hq.continuous_lift_prod_right
  apply ((ha.sumElim hb).comp Homeomorph.prodSumDistrib.continuous).congr
  rintro ⟨t,x|y⟩
  · exact (e t (.inl x)).symm
  · exact (e t (.inr y)).symm

variable {d k q : ℕ} {L M : Closed.{u} d} {W X Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M}

private lemma diskCompact (k : ℕ) : CompactSpace (Disk k) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V k) 1

private lemma closedOld {a : Wall k q → W.X} (P : Pushout W Y a) :
    IsClosedEmbedding P.old := by
  refine ⟨P.oldEmb,closedLeft P.quotientMap ?_⟩
  have e : P.block ⁻¹' range P.old = {p | ‖p.1.val‖ = 1} := by
    ext p
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨z,_,rfl⟩ := (P.meet x p).mp hx
      exact z.1.property
    · intro hp
      let z : Wall k q := (⟨p.1.val,hp⟩,p.2)
      exact ⟨a z,(P.meet _ _).mpr ⟨z,rfl,rfl⟩⟩
  rw [e]
  exact isClosed_eq (by fun_prop) continuous_const

private lemma carry {f : W.X → X.X} {ms : List (Mark L X k q)}
    (m : marked F f ms) {j : X.X → Y.X} (hj : IsClosedEmbedding j) :
    marked F (j ∘ f) (ms.map (fun a => (a.1,j ∘ a.2))) := by
  refine ⟨hj.comp m.1,?_,List.pairwise_map.mpr (m.2.2.imp ?_)⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    refine ⟨hj.comp (m.2.1 b hb).1,fun x p => ?_⟩
    exact hj.injective.eq_iff.trans ((m.2.1 b hb).2 x p)
  · intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ ⟨z,hz⟩
    exact Set.disjoint_left.mp hab ⟨p,rfl⟩ ⟨z,hj.injective hz⟩

private lemma faceInj (F : Face W L) : Function.Injective F.map :=
  Subtype.val_injective.comp F.embedding.2.1

private lemma assemble {f : W.X → Y.X} {ms : List (Mark L Y k q)}
    (m : marked F f ms) (cover : ∀ y, y ∈ range f ∨ ∃ a ∈ ms, y ∈ range a.2)
    {H : unitInterval × Y.X → Y.X} {B : unitInterval × Handle k q → Handle k q}
    (c : Continuous H) (b : Strong (range wall ∪ core k q) B)
    (o : ∀ t x, H (t,f x) = f x)
    (e : ∀ a ∈ ms, ∀ t p, H (t,a.2 p) = a.2 (B (t,p))) :
    Strong (cells (W := W) f ms) H := by
  refine ⟨c,?_,?_,?_⟩
  · intro y
    rcases cover y with ⟨x,rfl⟩|⟨a,ha,p,rfl⟩
    · exact o _ _
    · rw [e a ha,b.2.1]
  · intro y
    rcases cover y with ⟨x,rfl⟩|⟨a,ha,p,rfl⟩
    · rw [o]
      exact Or.inl ⟨x,rfl⟩
    · rw [e a ha]
      rcases b.2.2.1 p with ⟨z,hz⟩|h
      · exact Or.inl ⟨_,((m.2.1 a ha).2 _ _).mpr ⟨z,rfl,hz⟩⟩
      · exact Or.inr ⟨a,ha,_,h,rfl⟩
  · rintro t _ (⟨x,rfl⟩|⟨a,ha,p,hp,rfl⟩)
    · exact o t x
    · rw [e a ha,b.2.2.2 t p (Or.inr hp)]

set_option maxHeartbeats 800000 in
theorem batchMotion : LayerData.batchMotion.{u} := by
  intro d k q L M W Y F G f ms batch
  induction batch with
  | start G f hf _ =>
    obtain ⟨hf,g,hg,l,r⟩ := hf
    let e : W.X ≃ₜ _ := ⟨⟨f,g,l,r⟩,continuous_iff_continuousAt.mpr (fun x => (hf x).1),
      continuous_iff_continuousAt.mpr (fun x => (hg x).1)⟩
    obtain ⟨B,b,_⟩ := DCore.coreDeformation.{u,u} k q
    refine ⟨⟨e.isClosedEmbedding,by simp,by simp⟩,fun y => Or.inl ⟨g y,r y⟩,
      Prod.snd,B,⟨continuous_snd,fun _ => rfl,fun y => Or.inl ⟨g y,r y⟩,
        fun _ _ _ => rfl⟩,b,by simp⟩
  | @add X N H f ms prev Y M G a b step tr apart _ ih =>
    obtain ⟨m,cov,K,B,hK,hB,tracks⟩ := ih
    let P := step.glue.toPushout
    let j := P.old
    let h := P.block
    let tail : List (Mark L Y k q) := ms.map (fun z => (z.1,j ∘ z.2))
    let all : List (Mark L Y k q) := (a,h)::tail
    have hj : IsClosedEmbedding j := closedOld P
    have ht (z) : H.map (b.a z) = f (F.map (a.a z)) := congrFun tr z
    have meet (x) (p) : j (f x) = h p ↔ ∃ z, F.map (a.a z) = x ∧ wall z = p := by
      rw [show j (f x) = h p ↔ _ from P.meet _ _]
      simp only [Function.comp_apply,ht,m.1.injective.eq_iff]
    have mm : marked F (j ∘ f) all := by
      have mt := carry m hj
      refine ⟨mt.1,?_,List.pairwise_cons.mpr ⟨?_,mt.2.2⟩⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · let := diskCompact k
          let := diskCompact q
          let := Y.smooth.topologicalManifold.hausdorff
          exact ⟨P.blockEmb.continuous.isClosedEmbedding P.blockEmb.injective,meet⟩
        · exact mt.2.1 z hz
      · intro z hz
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
        apply Set.disjoint_left.mpr
        rintro _ ⟨p,rfl⟩ ⟨v,hv⟩
        obtain ⟨s,hs,_⟩ := (P.meet (w.2 v) p).mp hv
        have he : f (F.map (a.a s)) = w.2 v := (ht s).symm.trans hs
        obtain ⟨t,he',_⟩ := ((m.2.1 w hw).2 _ _).mp he
        exact Set.disjoint_left.mp (apart w hw) ⟨s,rfl⟩ ⟨t,faceInj F he'⟩
    have cv : ∀ y, y ∈ range (j ∘ f) ∨ ∃ z ∈ all, y ∈ range z.2 := by
      intro y
      obtain ⟨x|p,rfl⟩ := P.quotientMap.surjective y
      · rcases cov x with ⟨w,rfl⟩|⟨z,hz,v,rfl⟩
        · exact Or.inl ⟨w,rfl⟩
        · exact Or.inr ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hz),v,rfl⟩
      · exact Or.inr ⟨(a,h),List.mem_cons_self,p,rfl⟩
    have fix (t x) : K (t,f x) = f x := hK.2.2.2 t _ (Or.inl ⟨x,rfl⟩)
    obtain ⟨J,cJ,jo,jb⟩ := paste P.oldEmb.injective P.blockEmb.injective P.quotientMap
      (hj.continuous.comp hK.1) (P.blockEmb.continuous.comp hB.1) (by
        intro t x p e
        obtain ⟨z,rfl,rfl⟩ := (P.meet x p).mp e
        dsimp only [Function.comp_apply]
        rw [hB.2.2.2 t _ (Or.inl ⟨z,rfl⟩), ht,fix,← ht]
        exact e)
    have old (t x) : J (t,(j ∘ f) x) = (j ∘ f) x := (jo t (f x)).trans (congrArg j (fix t x))
    have track : ∀ z ∈ all, ∀ t p, J (t,z.2 p) = z.2 (B (t,p)) := by
      intro z hz t p
      rcases List.mem_cons.mp hz with rfl|hz
      · exact jb t p
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact (jo t (w.2 p)).trans (congrArg j (tracks w hw t p))
    exact ⟨mm,cv,J,B,assemble mm cv cJ hB old track,hB,track⟩

private lemma compactCut {f : W.X → Y.X} {ms : List (Mark L Y k q)}
    (batch : Batch F k q G f ms) (cw : CompactSpace W.X) : CompactSpace Y.X := by
  induction batch with
  | start G f hf _ =>
    obtain ⟨hf,g,_,_,r⟩ := hf
    exact r.surjective.compactSpace (continuous_iff_continuousAt.mpr (fun x => (hf x).1))
  | add prev a b step _ _ _ ih =>
    let := diskCompact k
    let := diskCompact q
    exact step.glue.quotientMap.surjective.compactSpace step.glue.quotientMap.continuous

private lemma collar {F : Face W M} {j : W.X → Y.X} (ex : Extension F G j)
    (hc : CompactSpace W.X ∨ IsClosed (range j)) :
    IsClosedEmbedding j ∧ ∃ H, Strong (range j) H := by
  cases ex with
  | skip =>
    exact ⟨(Homeomorph.refl _).isClosedEmbedding,Prod.snd,continuous_snd,
      fun _ => rfl,fun y => ⟨y,rfl⟩,fun _ _ _ => rfl⟩
  | strip G s bot top =>
    let := Y.smooth.topologicalManifold.hausdorff
    let := M.closed.1
    have hj : IsClosedEmbedding s.old := by
      obtain ⟨e,he⟩ := s.oldEmb.2.2.2
      have emb : IsEmbedding s.old := by
        rw [show s.old = Subtype.val ∘ e from (funext he).symm]
        exact IsEmbedding.subtypeVal.comp e.isEmbedding
      refine ⟨emb,?_⟩
      rcases hc with hc|hc
      · exact (isCompact_range emb.continuous).isClosed
      · exact hc
    have hq : IsQuotientMap (Sum.elim s.old s.strip) := by
      apply (hj.isClosedMap.sumElim s.stripEmb.continuous.isClosedMap).isQuotientMap
        (hj.continuous.sumElim s.stripEmb.continuous)
      intro y
      have hy : y ∈ range s.strip ∪ range s.old := by rw [s.cover]; trivial
      rcases hy with ⟨p,rfl⟩|⟨x,rfl⟩
      · exact ⟨.inr p,rfl⟩
      · exact ⟨.inl x,rfl⟩
    let D : unitInterval × (M.X × unitInterval) → Y.X :=
      fun z => s.strip (z.2.1,unitInterval.symm z.1 * z.2.2)
    have cd : Continuous D := by
      apply s.stripEmb.continuous.comp (f := fun z : unitInterval × (M.X × unitInterval) =>
        (z.2.1,unitInterval.symm z.1 * z.2.2))
      exact continuous_snd.fst.prodMk
        ((unitInterval.symmHomeomorph.continuous.comp continuous_fst).mul continuous_snd.snd)
    obtain ⟨H,cH,ho,hs⟩ := paste hj.injective s.stripEmb.injective hq
      (hj.continuous.comp (continuous_snd : Continuous (Prod.snd : unitInterval × W.X → W.X)))
      cd (by
        rintro t x ⟨l,u⟩ e
        have hu : u = 0 := (s.meet _).mp ⟨x,e⟩
        subst u
        simpa [D] using e)
    refine ⟨hj,H,cH,?_,?_,?_⟩
    · intro y
      obtain ⟨x|p,rfl⟩ := hq.surjective y
      · exact ho 0 x
      · change H (0,s.strip p) = s.strip p
        rw [hs]
        simp [D]
    · intro y
      obtain ⟨x|p,rfl⟩ := hq.surjective y
      · exact ⟨x,(ho 1 x).symm⟩
      · change H (1,s.strip p) ∈ range s.old
        rw [hs]
        apply (s.meet _).mpr
        simp
    · rintro t _ ⟨x,rfl⟩
      exact ho t x

private lemma combine {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : X → Y} (hj : IsEmbedding j) {S : Set X}
    {A : unitInterval × Y → Y} {B : unitInterval × X → X}
    (a : Strong (range j) A) (b : Strong S B) :
    ∃ H, Strong (j '' S) H := by
  choose r hr using a.2.2.1
  have cr : Continuous r := by
    apply hj.continuous_iff.mpr
    rw [show j ∘ r = fun y => A (1,y) from funext hr]
    exact a.1.comp (continuous_const.prodMk continuous_id)
  have re (x) : r (j x) = x := hj.injective ((hr _).trans (a.2.2.2 1 _ ⟨x,rfl⟩))
  let C : unitInterval × Y → Y := fun z => j (B (z.1,r z.2))
  have cc : Continuous C :=
    hj.continuous.comp (b.1.comp (continuous_fst.prodMk (cr.comp continuous_snd)))
  let f : C(Y,Y) := ⟨fun y => A (1,y),a.1.comp (continuous_const.prodMk continuous_id)⟩
  let g : C(Y,Y) := ⟨fun y => C (1,y),cc.comp (continuous_const.prodMk continuous_id)⟩
  let U : ContinuousMap.Homotopy (ContinuousMap.id Y) f :=
    ⟨⟨A,a.1⟩,a.2.1,fun _ => rfl⟩
  let V : ContinuousMap.Homotopy f g :=
    ⟨⟨C,cc⟩,fun y => (congrArg j (b.2.1 (r y))).trans (hr y),fun _ => rfl⟩
  refine ⟨U.trans V,(U.trans V).continuous_toFun,(U.trans V).apply_zero,?_,?_⟩
  · intro y
    rw [ContinuousMap.Homotopy.apply_one]
    exact ⟨_,b.2.2.1 (r y),rfl⟩
  · rintro t _ ⟨x,hx,rfl⟩
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact a.2.2.2 _ _ ⟨x,rfl⟩
    · change j (B (_,r (j x))) = j x
      rw [re,b.2.2.2 _ x hx]

theorem layerMotion : LayerData.layerMotion.{u} := by
  intro d k q L M W Y F G P hc
  obtain ⟨m,_,B,_,b,_⟩ := batchMotion P.handles
  obtain ⟨hj,A,a⟩ := collar P.extension (hc.imp_left (compactCut P.handles))
  refine ⟨carry m hj,⟨A,a⟩,?_⟩
  have e : cells (W := W) P.old (blocks P) =
      P.afterStrip '' cells (W := W) P.beforeStrip P.marks := by
    ext y
    constructor
    · rintro (⟨x,rfl⟩|⟨z,hz,p,hp,rfl⟩)
      · exact ⟨_,Or.inl ⟨x,rfl⟩,rfl⟩
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact ⟨_,Or.inr ⟨w,hw,p,hp,rfl⟩,rfl⟩
    · rintro ⟨_,(⟨x,rfl⟩|⟨z,hz,p,hp,rfl⟩),rfl⟩
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inr ⟨_,List.mem_map_of_mem hz,p,hp,rfl⟩
  rw [e]
  exact combine hj.isEmbedding a b

theorem cellTopology : LayerData.cellTopology.{u} := by
  intro d k q L W Y F f ms m
  let := diskCompact k
  let := Y.smooth.topologicalManifold.hausdorff
  have axes (z : Mark L Y k q) (hz : z ∈ ms) : IsClosedEmbedding (z.2 ∘ axis k q) := by
    have ha : Continuous (axis k q) := continuous_id.prodMk continuous_const
    exact ((m.2.1 z hz).1.continuous.comp ha).isClosedEmbedding
      (fun _ _ e => congrArg Prod.fst ((m.2.1 z hz).1.injective e))
  constructor
  · intro z hz
    refine ⟨axes z hz,fun x v => ?_⟩
    rw [(m.2.1 z hz).2]
    constructor
    · rintro ⟨⟨⟨u,hu⟩,w⟩,he,hw⟩
      have hv : u = v.val := congrArg (fun p => p.1.val) hw
      have hw' : w = (axis k q v).2 := congrArg Prod.snd hw
      subst u w
      exact ⟨hu,he⟩
    · rintro ⟨h,he⟩
      exact ⟨(⟨v.val,h⟩,(axis k q v).2),he,rfl⟩
  intro T hT
  constructor
  · exact fun h => ⟨h.preimage m.1.continuous,fun z hz => h.preimage (axes z hz).continuous⟩
  rintro ⟨ho,hb⟩
  let part : Mark L Y k q → Set Y.X :=
    fun z => (z.2 ∘ axis k q) '' ((z.2 ∘ axis k q) ⁻¹' T)
  have e : T = f '' (f ⁻¹' T) ∪ ⋃ z ∈ ms, part z := by
    ext y
    constructor
    · intro hy
      rcases hT hy with ⟨x,rfl⟩|⟨z,hz,⟨v,w⟩,hw,rfl⟩
      · exact Or.inl ⟨x,hy,rfl⟩
      have he : w = (axis k q v).2 := Subtype.ext hw
      subst w
      exact Or.inr (mem_iUnion₂.mpr ⟨z,hz,v,hy,rfl⟩)
    · rintro (⟨x,hx,rfl⟩|h)
      · exact hx
      obtain ⟨z,_,v,hv,rfl⟩ := mem_iUnion₂.mp h
      exact hv
  rw [e]
  exact (m.1.isClosedMap _ ho).union (ms.finite_toSet.isClosed_biUnion
    (fun z hz => (axes z hz).isClosedMap _ (hb z hz)))

theorem stripMotion : LayerData.stripMotion.{u} := by
  intro d M X Y F G j ex hc
  obtain ⟨hj,A,a⟩ := collar ex hc
  exact ⟨hj,⟨A,a⟩,fun _ ⟨_,b⟩ => combine hj.isEmbedding a b⟩

private lemma glueMap {E A X Y : Type u} [TopologicalSpace E] [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] {i : E → X} {a : A → X}
    (hi : Function.Injective i) (ha : Function.Injective a)
    (hq : IsQuotientMap (Sum.elim i a)) {j : E → Y} {b : A → Y}
    (cj : Continuous j) (cb : Continuous b) (eq : ∀ z p, i z = a p → j z = b p) :
    ∃ h : X → Y, Continuous h ∧ (∀ z, h (i z) = j z) ∧ ∀ p, h (a p) = b p := by
  obtain ⟨H,c,l,r⟩ := paste hi ha hq (cj.comp continuous_snd) (cb.comp continuous_snd)
    (fun _ => eq)
  exact ⟨fun x => H (0,x),c.comp (continuous_const.prodMk continuous_id),l 0,r 0⟩

theorem compareCuts : LayerData.compareCuts.{u} := by
  intro E A B X Y _ _ _ _ _ i j a b e hi hj ha hb q s eq
  obtain ⟨f,cf,fl,fr⟩ := glueMap hi ha q
    (s.continuous.comp continuous_inl) ((s.continuous.comp continuous_inr).comp e.continuous)
    (fun z p => (eq z p).mp)
  obtain ⟨g,cg,gl,gr⟩ := glueMap hj hb s
    (q.continuous.comp continuous_inl) ((q.continuous.comp continuous_inr).comp e.symm.continuous)
    (fun z p h => (eq z (e.symm p)).mpr (by simpa using h))
  change ∀ z, f (i z) = j z at fl
  change ∀ z, g (j z) = i z at gl
  change ∀ p, f (a p) = b (e p) at fr
  change ∀ p, g (b p) = a (e.symm p) at gr
  have l : Function.LeftInverse g f := by
    intro x
    obtain ⟨z|p,rfl⟩ := q.surjective x <;> simp [fl,gl,fr,gr]
  have r : Function.RightInverse g f := by
    intro y
    obtain ⟨z|p,rfl⟩ := s.surjective y <;> simp [fl,gl,fr,gr]
  let h : X ≃ₜ Y := ⟨⟨f,g,l,r⟩,cf,cg⟩
  refine ⟨h,fl,fr,?_⟩
  rintro S ⟨H,c,o,w,k⟩
  refine ⟨fun p => f (H (p.1,g p.2)),cf.comp (c.comp
    (continuous_fst.prodMk (cg.comp continuous_snd))),fun y => ?_,fun y => ⟨_,w _,rfl⟩,?_⟩
  · dsimp only; rw [o,r y]
  · rintro t _ ⟨x,hx,rfl⟩
    change f (H (t,g (f x))) = f x
    rw [l x,k t x hx]

private lemma onPieces {f : W.X → Y.X} {ms : List (Mark L Y k q)}
    (m : marked F f ms) {H : unitInterval × Y.X → Y.X}
    {B : unitInterval × Handle k q → Handle k q} (b : Continuous B)
    (o : ∀ t x, H (t,f x) = f x)
    (e : ∀ a ∈ ms, ∀ t p, H (t,a.2 p) = a.2 (B (t,p))) :
    Continuous (fun p : unitInterval × unionPieces (W := W) f ms => H (p.1,p.2.val)) := by
  apply continuous_iff_isClosed.mpr
  intro T hT
  let U := unionPieces (W := W) f ms
  let l := Prod.map (id : unitInterval → unitInterval) f
  let g (a : Mark L Y k q) := Prod.map (id : unitInterval → unitInterval) a.2
  let P := l '' ((f ∘ Prod.snd) ⁻¹' T)
  let Q (a : Mark L Y k q) := g a '' ((a.2 ∘ B) ⁻¹' T)
  have cid : IsClosedEmbedding (id : unitInterval → unitInterval) :=
    (Homeomorph.refl _).isClosedEmbedding
  have cp : IsClosed P := (cid.prodMap m.1).isClosedMap _
    (hT.preimage (m.1.continuous.comp continuous_snd))
  have cq (a) (ha : a ∈ ms) : IsClosed (Q a) :=
    (cid.prodMap (m.2.1 a ha).1).isClosedMap _
      (hT.preimage ((m.2.1 a ha).1.continuous.comp b))
  let v := Prod.map (id : unitInterval → unitInterval) (Subtype.val : U → Y.X)
  have cv : Continuous v := continuous_id.prodMap continuous_subtype_val
  convert (cp.union (ms.finite_toSet.isClosed_biUnion cq)).preimage cv using 1
  ext z
  change H (z.1,z.2.val) ∈ T ↔ (z.1,z.2.val) ∈ P ∪ ⋃ a ∈ ms, Q a
  constructor
  · intro h
    rcases z.2.property with ⟨x,hx⟩|⟨a,ha,p,hp⟩
    · rw [← hx,o] at h
      exact Or.inl ⟨(z.1,x),h,Prod.ext rfl hx⟩
    · rw [← hp,e a ha] at h
      exact Or.inr (mem_iUnion₂.mpr ⟨a,ha,(z.1,p),h,Prod.ext rfl hp⟩)
  · rintro (⟨⟨t,x⟩,h,he⟩|h)
    · rw [← he]
      exact (o t x).symm ▸ (show f x ∈ T from h)
    obtain ⟨a,ha,⟨t,p⟩,h,he⟩ := mem_iUnion₂.mp h
    rw [← he]
    change H (t,a.2 p) ∈ T
    rw [e a ha]
    exact h

private lemma piecesMotion {f : W.X → Y.X} {ms : List (Mark L Y k q)}
    (m : marked F f ms) :
    let U := unionPieces (W := W) f ms
    ∃ H, Strong {y : U | y.val ∈ cells (W := W) f ms} H := by
  classical
  intro U
  obtain ⟨B,b,_⟩ := DCore.coreDeformation.{u,u} k q
  let R (y : Y.X) (z : Mark L Y k q × Handle k q) := z.1 ∈ ms ∧ z.1.2 z.2 = y
  let H (s : unitInterval × Y.X) :=
    if h : ∃ z, R s.2 z then h.choose.1.2 (B (s.1,h.choose.2)) else s.2
  have unique : ∀ ⦃a⦄, a ∈ ms → ∀ ⦃c⦄, c ∈ ms →
      a = c ∨ Disjoint (range a.2) (range c.2) :=
    List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl)
      (m.2.2.imp (fun h => .inr h)) (m.2.2.imp (fun h => Or.inr h.symm))
  have track (a) (ha : a ∈ ms) (t p) : H (t,a.2 p) = a.2 (B (t,p)) := by
    have h : ∃ z, R (a.2 p) z := ⟨(a,p),ha,rfl⟩
    dsimp only [H]
    rw [dif_pos h]
    obtain ⟨hc,hp⟩ := h.choose_spec
    have he : h.choose.1 = a := (unique hc ha).resolve_right (fun hd =>
      Set.disjoint_left.mp hd ⟨_,hp⟩ ⟨p,rfl⟩)
    rw [he] at hp ⊢
    rw [(m.2.1 a ha).1.injective hp]
  have old (t x) : H (t,f x) = f x := by
    by_cases h : ∃ z, R (f x) z
    · obtain ⟨⟨a,p⟩,ha,hp⟩ := h
      change a.2 p = f x at hp
      obtain ⟨z,_,hz⟩ := ((m.2.1 a ha).2 x p).mp hp.symm
      rw [← hp,track a ha,b.2.2.2 t p (.inl ⟨z,hz⟩)]
    · exact dif_neg h
  have stayU (t) (y : U) : H (t,y.val) ∈ U := by
    rcases y with ⟨_,⟨x,rfl⟩|⟨a,ha,p,rfl⟩⟩
    · dsimp only
      rw [old]
      exact Or.inl ⟨x,rfl⟩
    · dsimp only
      rw [track a ha]
      exact Or.inr ⟨a,ha,_,rfl⟩
  refine ⟨fun s => ⟨_,stayU s.1 s.2⟩,(onPieces m b.1 old track).subtype_mk _,?_,?_,?_⟩
  · rintro ⟨_,⟨x,rfl⟩|⟨a,ha,p,rfl⟩⟩
    · exact Subtype.ext (old 0 x)
    · exact Subtype.ext ((track a ha 0 p).trans (congrArg a.2 (b.2.1 p)))
  · intro y
    change H (1,y.val) ∈ cells (W := W) f ms
    rcases y.property with ⟨x,hx⟩|⟨a,ha,p,hp⟩
    · rw [← hx,old]
      exact Or.inl ⟨x,rfl⟩
    rw [← hp,track a ha]
    rcases b.2.2.1 p with ⟨z,hz⟩|h
    · exact Or.inl ⟨_,((m.2.1 a ha).2 _ _).mpr ⟨z,rfl,hz⟩⟩
    exact Or.inr ⟨a,ha,_,h,rfl⟩
  · intro t y hy
    apply Subtype.ext
    change H (t,y.val) = y.val
    rcases hy with ⟨x,hx⟩|⟨a,ha,p,hp,he⟩
    · rw [← hx,old]
    rw [← he,track a ha,b.2.2.2 t p (.inr hp)]

theorem outward : LayerData.outward.{u} := by
  intro d k q L W Y F f ms m Z _ r φ h D U j hj hq meet
  obtain ⟨_,B,b,formula⟩ := seamMotion r φ h
  have cj : Continuous j := hq.continuous.comp continuous_inr
  let J (s : unitInterval × (Z × D)) := j (s.2.1,B (s.1,s.2.2))
  have cJ : Continuous J := cj.comp (continuous_snd.fst.prodMk
    (b.1.comp (continuous_fst.prodMk continuous_snd.snd)))
  obtain ⟨H,cH,left,right⟩ := paste Subtype.val_injective hj hq
    (continuous_subtype_val.comp continuous_snd) cJ (by
      rintro t x ⟨z,p⟩ he
      have hp := (meet z p).mp (he ▸ x.property : j (z,p) ∈ U)
      change x.val = j (z,B (t,p))
      rw [b.2.2.2 t p hp]
      exact he)
  have a : Strong U H := by
    refine ⟨cH,?_,?_,fun t y hy => left t ⟨y,hy⟩⟩
    · intro y
      obtain ⟨x|⟨z,p⟩,rfl⟩ := hq.surjective y
      · exact left 0 x
      · exact (right 0 (z,p)).trans (congrArg (fun w => j (z,w)) (b.2.1 p))
    · intro y
      obtain ⟨x|⟨z,p⟩,rfl⟩ := hq.surjective y
      · change H (1,x.val) ∈ U
        rw [left]
        exact x.property
      · change H (1,j (z,p)) ∈ U
        rw [right]
        exact (meet z _).mpr (b.2.2.1 p)
  refine ⟨⟨H,a,fun t z p => ⟨_,right t (z,p),formula t p⟩⟩,?_⟩
  obtain ⟨K,hK⟩ := piecesMotion m
  have ha : Strong (range (Subtype.val : U → Y.X)) H := by
    rw [Subtype.range_val]
    exact a
  have sub : cells (W := W) f ms ⊆ U := by
    rintro _ (hx|⟨w,hw,p,_,rfl⟩)
    · exact Or.inl hx
    exact Or.inr ⟨w,hw,p,rfl⟩
  have eq : (Subtype.val : U → Y.X) '' {y : U | y.val ∈ cells (W := W) f ms} =
      cells (W := W) f ms := by
    ext y
    exact ⟨fun ⟨x,hx,he⟩ => he ▸ (show x.val ∈ cells (W := W) f ms from hx),
      fun hy => ⟨⟨y,sub hy⟩,hy,rfl⟩⟩
  rw [← eq]
  exact combine IsEmbedding.subtypeVal ha hK

end JointTopology.LayerRetract
