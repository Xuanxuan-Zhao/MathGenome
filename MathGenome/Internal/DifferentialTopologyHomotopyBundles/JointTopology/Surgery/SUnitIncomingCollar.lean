import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SUnitIncomingCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualModelTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleBlock
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Surgery.UnitIncoming
open HandleData SurgeryData SmoothManifolds ModelData Topology Set TraceCharts ModelTrace
variable {L N M : Closed.{0} 2} {C : Cobordism L N} {a : Framing L 1 2}
  (T : Trace a C)

/-- The zero normal coordinate stays in the clopen top face along each rim fiber. -/
private lemma leftAway (z : Rim 1 2) (p : leftHalf T.step.glue.rounding.radius) (x : L.X) :
    T.step.glue.rounding.left (z,p) ≠ T.parametrization (x,0) := by
  let R := T.step.glue.rounding
  intro e
  obtain ⟨P⟩ := productCylinder L
  have bd := cylinderBoundary T.product P.S (fun _ => P.product) P.bd
  have h0 : p.val.1 = 0 := by
    apply (R.leftFace (z,p)).mp
    rw [e,bd]
    exact Or.inl ⟨x,rfl⟩
  have hr := R.pos.trans R.small
  let D := Ioo (-R.radius) R.radius
  let l : D → leftHalf R.radius := fun v =>
    ⟨(0,v.val),⟨by simpa using hr,abs_lt.mpr v.property⟩,le_rfl⟩
  let f : D → boundary T.cylinder.smooth := fun v =>
    ⟨R.left (z,l v),(R.leftFace _).mpr rfl⟩
  have cf : Continuous f := by
    have cl : Continuous l := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    exact (R.leftProduct.1.continuous.comp (continuous_const.prodMk cl)).subtype_mk _
  let o : D := ⟨0,neg_lt_zero.mpr hr,hr⟩
  have center : f o ∈ range T.top.incl := by
    let q : quadrant R.radius := ⟨(0,0),(l o).property.1,le_rfl,le_rfl⟩
    have he : T.step.glue.old (R.left (z,l o)) = T.step.glue.block (R.right (z,q)) :=
      (R.oldChart (z,l o)).trans (R.blockChart (z,q)).symm
    obtain ⟨w,hw,_⟩ := (T.step.glue.meet _ _).mp he
    exact ⟨a.a w,Subtype.ext hw⟩
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have all := (T.top.components.preimage cf).eq_univ ⟨o,center⟩
  let v : D := ⟨p.val.2,abs_lt.mp p.property.1.2⟩
  have hv : v ∈ f ⁻¹' range T.top.incl := all.symm ▸ mem_univ v
  obtain ⟨y,hy⟩ := hv
  have hy' : T.top.map y = R.left (z,l v) := congrArg Subtype.val hy
  have ep : l v = p := Subtype.ext (Prod.ext h0.symm rfl)
  rw [T.level,ep,e] at hy'
  exact one_ne_zero (congrArg Prod.snd (T.product.1.1.injective hy'))

private lemma offWall (x : L.X) (t : unitInterval) (ht : t.val < 1) :
    T.parametrization (x,t) ∉ range (T.top.map ∘ a.a) := by
  rintro ⟨z,hz⟩
  rw [Function.comp_apply,T.level] at hz
  exact ht.ne (congrArg Subtype.val (congrArg Prod.snd (T.product.1.1.injective hz.symm)))

private lemma offBlock (x : L.X) (t : unitInterval) (ht : t.val < 1) (y : Handle 1 2) :
    T.step.glue.old (T.parametrization (x,t)) ≠ T.step.glue.block y := by
  intro h
  obtain ⟨z,hz,_⟩ := (T.step.glue.meet _ _).mp h
  exact offWall T x t ht ⟨z,hz⟩

/-- Exclude the compact closed support box on the old side before taking a uniform tube. -/
private lemma strip {U : Set C.W.X} (ho : IsOpen U) (hu : range C.incoming.map ⊆ U) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ x (t : unitInterval), t.val < b →
      T.step.glue.old (T.parametrization (x,t)) ∈ U ∧
      T.step.glue.old (T.parametrization (x,t)) ∉ T.step.glue.rounding.zone := by
  let R := T.step.glue.rounding
  let := L.closed.1
  let := T.cylinder.smooth.topologicalManifold.hausdorff
  let := HandleBlock.compactDirections 1 2
  let A := Icc (0 : ℝ) R.support
  let B := Icc (-R.support) R.support
  let g : Rim 1 2 × A × B → T.cylinder.X := fun p =>
    R.left (p.1,⟨(p.2.1.val,p.2.2.val),⟨by
      rw [abs_of_nonneg p.2.1.property.1]
      exact p.2.1.property.2.trans_lt R.small,
      (abs_le.mpr p.2.2.property).trans_lt R.small⟩,p.2.1.property.1⟩)
  have cg : Continuous g := by
    apply R.leftProduct.1.continuous.comp
    exact continuous_fst.prodMk (((continuous_snd.fst.subtype_val).prodMk
      continuous_snd.snd.subtype_val).subtype_mk _)
  have hopen := ((ho.preimage T.step.glue.oldEmb.continuous).inter
    (isCompact_range cg).isClosed.isOpen_compl).preimage T.product.1.1.continuous
  obtain ⟨V,D,_,hd,hv,hz,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := L.X)) (isCompact_singleton (x := (0 : unitInterval))) hopen (by
      rintro ⟨x,t⟩ ⟨_,ht⟩
      change t = 0 at ht
      subst t
      refine ⟨hu ⟨x,(T.bottom x).symm⟩,?_⟩
      rintro ⟨p,hp⟩
      exact leftAway T p.1 _ x hp)
  obtain ⟨E,hE,rfl⟩ := isOpen_induced_iff.mp hd
  have he : (0 : ℝ) ∈ E := hz (mem_singleton _)
  obtain ⟨b,hb,hb'⟩ : ∃ b, 0 < b ∧ Ico 0 b ⊆ E :=
    exists_Ico_subset_of_mem_nhds (hE.mem_nhds he) ⟨1,zero_lt_one⟩
  refine ⟨min b 1,lt_min hb zero_lt_one,min_le_right _ _,?_⟩
  intro x t ht
  have hs := sub (a := (x,t)) ⟨hv (mem_univ _),hb' ⟨t.property.1,(lt_min_iff.mp ht).1⟩⟩
  refine ⟨hs.1,?_⟩
  rintro ⟨⟨z,w⟩,hw,eq⟩
  let p := R.change.symm w
  have small : p.val ∈ square R.support := hw
  by_cases hp : 0 ≤ p.val.1
  · let l : leftHalf R.radius := ⟨p.val,p.property.1,hp⟩
    have e : R.change ⟨l.val,l.property.1,Or.inl l.property.2⟩ = w :=
      R.change.apply_symm_apply w
    have hl := R.oldChart (z,l)
    change T.step.glue.old (R.left (z,l)) =
      R.chart (z,R.change ⟨l.val,l.property.1,Or.inl l.property.2⟩) at hl
    rw [e] at hl
    exact hs.2 ⟨(z,⟨p.val.1,hp,(le_abs_self _).trans small.1.le⟩,
      ⟨p.val.2,abs_le.mp small.2.le⟩),T.step.glue.oldEmb.injective (hl.trans eq)⟩
  · let q : quadrant R.radius :=
      ⟨p.val,p.property.1,le_of_not_ge hp,p.property.2.resolve_left hp⟩
    have e : R.change ⟨q.val,q.property.1,Or.inr q.property.2.2⟩ = w :=
      R.change.apply_symm_apply w
    have hq := R.blockChart (z,q)
    change T.step.glue.block (R.right (z,q)) =
      R.chart (z,R.change ⟨q.val,q.property.1,Or.inr q.property.2.2⟩) at hq
    rw [e] at hq
    exact offBlock T x t (lt_min_iff.mp ht).2 _ (hq.trans eq).symm

private lemma incomingOnly (x : L.X) (t : unitInterval) (ht : t.val < 1)
    (hb : T.step.glue.old (T.parametrization (x,t)) ∈ boundary C.W.smooth) :
    t.val = 0 := by
  have mem : (⟨_,hb⟩ : boundary C.W.smooth) ∈
      range C.incoming.incl ∪ range C.outgoing.incl := C.cover.symm ▸ mem_univ _
  rcases mem with ⟨y,hy⟩|⟨y,hy⟩
  · have e := (T.bottom y).trans (congrArg Subtype.val hy)
    exact congrArg Subtype.val (congrArg Prod.snd
      (T.product.1.1.injective (T.step.glue.oldEmb.injective e.symm)))
  · have e : C.outgoing.map y = T.step.glue.old (T.parametrization (x,t)) :=
      congrArg Subtype.val hy
    obtain ⟨z,rfl⟩ := T.step.endMap.quotientMap.surjective y
    cases z with
    | inl z =>
      change C.outgoing.map (T.step.endMap.keep z) = _ at e
      rw [T.step.oldEnd,T.level] at e
      exact False.elim (ht.ne (congrArg Subtype.val (congrArg Prod.snd
        (T.product.1.1.injective (T.step.glue.oldEmb.injective e.symm)))))
    | inr z =>
      change C.outgoing.map (T.step.endMap.insert z) = _ at e
      rw [T.step.newEnd] at e
      exact False.elim (offBlock T x t ht _ e.symm)

private lemma stripOpen {b : ℝ} (hb : b ≤ 1)
    (g : Ico (0 : ℝ) b → unitInterval) (hg : ∀ t, (g t).val = t.val) :
    IsOpenEmbedding (T.step.glue.old ∘ T.parametrization ∘ Prod.map id g) := by
  have og : IsOpenEmbedding g := by
    have h : IsEmbedding (Subtype.val ∘ g) := by
      rw [show Subtype.val ∘ g = Subtype.val from funext hg]
      exact IsEmbedding.subtypeVal
    refine ⟨IsEmbedding.of_comp (IsInducing.subtypeVal.continuous_iff.mpr h.continuous)
      continuous_subtype_val h,?_⟩
    have eq : range g = Subtype.val ⁻¹' Iio b := by
      ext t
      constructor
      · rintro ⟨s,rfl⟩
        change (g s).val < b
        rw [hg]
        exact s.property.2
      · intro h
        exact ⟨⟨t.val,t.property.1,h⟩,Subtype.ext (hg _)⟩
    rw [eq]
    exact isOpen_Iio.preimage continuous_subtype_val
  have of' := T.product.1.1.comp (IsOpenEmbedding.id.prodMap og)
  let f := T.parametrization ∘ Prod.map id g
  refine ⟨T.step.glue.oldEmb.comp of'.isEmbedding,?_⟩
  rw [← T.step.glue.quotientMap.isCoinducing.isOpen_preimage,isOpen_sum_iff]
  change IsOpen (T.step.glue.old ⁻¹' range (T.step.glue.old ∘ f)) ∧
    IsOpen (T.step.glue.block ⁻¹' range (T.step.glue.old ∘ f))
  rw [range_comp,preimage_image_eq _ T.step.glue.oldEmb.injective]
  refine ⟨of'.isOpen_range,?_⟩
  convert isOpen_empty using 1
  apply eq_empty_of_forall_notMem
  rintro y ⟨_,⟨⟨x,t⟩,rfl⟩,he⟩
  exact offBlock T x (g t) (by rw [hg]; exact t.property.2.trans_le hb) y he

open private openWithin from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal

/-- Use the retained cylinder time itself as the incoming collar coordinate. -/
theorem existsCollar : statement := by
  intro L N M C a T W i hi base near
  obtain ⟨U,ho,hu,hoi,localData⟩ := near
  obtain ⟨b,hb,h1,hs⟩ := strip T ho hu
  let g : Ico (0 : ℝ) b → unitInterval :=
    fun t => ⟨t.val,t.property.1,(t.property.2.trans_le h1).le⟩
  let f := T.step.glue.old ∘ T.parametrization ∘ Prod.map id g
  have sub : range f ⊆ U := by
    rintro _ ⟨p,rfl⟩
    exact (hs p.1 (g p.2) p.2.property.2).1
  have atZero (x) : (i ∘ f) (x,⟨0,le_rfl,hb⟩) = W.incoming.map x :=
    (congrArg i (T.bottom x)).trans (congrFun base x)
  have inward (p) : (i ∘ f) p ∈ boundary W.W.smooth ↔ p.2.val = 0 := by
    constructor
    · intro h
      exact incomingOnly T p.1 (g p.2) (p.2.property.2.trans_le h1)
        ((localData _ (sub ⟨p,rfl⟩)).2.mp h)
    · intro h
      have e : p = (p.1,⟨0,le_rfl,hb⟩) := Prod.ext rfl (Subtype.ext h)
      rw [e,atZero]
      exact (W.incoming.incl _).property
  have prod : openProduct (pair (charts L.smooth) (ambient Subtype.val))
      (charts W.W.smooth) (i ∘ f) := by
    refine ⟨openWithin hi (stripOpen T h1 g (fun _ => rfl)) hoi sub,?_⟩
    intro p n s F y hy
    subst p
    let z := F y
    have sm := T.step.glue.original (T.parametrization (z.1,g z.2))
      (hs z.1 (g z.2) z.2.property.2).2
      (offWall T z.1 (g z.2) (z.2.property.2.trans_le h1))
    exact (T.product.1.2 _ n s (Prod.map id g ∘ F) y rfl).trans
      ((sm n s (T.parametrization ∘ Prod.map id g ∘ F) y rfl).trans
        ((localData _ (sub ⟨z,rfl⟩)).1 n s (f ∘ F) y rfl))
  obtain ⟨_,right,_⟩ := DCollar.disjoint W.incoming W.outgoing W.separate
  let c : Collared W := ⟨⟨b,hb,i ∘ f,atZero,inward,prod⟩,right⟩
  refine ⟨c,1,b/2,zero_lt_one,half_pos hb,(half_lt_self hb).le.trans h1,?_,?_⟩
  · rw [one_mul]
    exact half_lt_self hb
  · intro x t h _ he
    rw [one_mul] at he
    have et : t = g h := Subtype.ext he.symm
    rw [et]
    rfl

end JointTopology.Surgery.UnitIncoming
