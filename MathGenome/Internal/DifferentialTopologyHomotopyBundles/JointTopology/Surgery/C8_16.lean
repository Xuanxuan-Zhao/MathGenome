import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFlowProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_5

namespace JointTopology.CompatibleFlows
open SmoothManifolds ModelData Whitney BoxFlow Control TargetFlow MaximalFlowData Filter Topology
noncomputable section
universe u v w r s a b c d
variable {q : ℕ} {k : ModelKind} {P : Type w} [TopologicalSpace P]
  {T : Manifold q k P} {p : P} {U : Set P}
  {n : ℕ} {l : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n l M} {X : Set M} {ι : Type v}

variable {B : Box T p U} {D : Stratification S X ι} {f : X → P}

private lemma smoothPiece (A : Stratum S) (H : Presentation A)
    (F : CurveFamily A.carrier) {Z : Type*} [TopologicalSpace Z]
    (x : Z → A.carrier) (t : Z → ℝ) (cx : Continuous x) (ct : Continuous t)
    (z : Z) (sm : FlowSmoothAt H.atlas F (t z,x z))
    (c d : SmoothManifolds.ModelChart n l M) (hc : c ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val) (hx : (x z).val ∈ c.source)
    (hy : (F.curve (x z) (t z)).val ∈ d.source) :
    Germ (fun a => ((c (x a).val).val,t a))
      (fun a => (d (F.curve (x a) (t a)).val).val) z := by
  let y := fun a => F.curve (x a) (t a)
  obtain ⟨e,he,xe⟩ := A.smooth.smoothStructure.property.1.1 (x z)
  obtain ⟨e',he',xe'⟩ := H.atlas.smoothStructure.property.1.1 (x z)
  obtain ⟨b,hb,yb⟩ := A.smooth.smoothStructure.property.1.1 (y z)
  obtain ⟨b',hb',yb'⟩ := H.atlas.smoothStructure.property.1.1 (y z)
  have toH : Germ (fun a => (e a).val) (fun a => (e' a).val) (x z) :=
    (H.toAtlas (x z)).2 e he e' he' xe xe'
  have fromH : Germ (fun a => (b' a).val) (fun a => (b a).val) (y z) :=
    (H.fromAtlas (y z)).2 b' hb' b hb yb' yb
  have out : Germ (fun a => (b a).val) (fun a => (d a.val).val) (y z) :=
    (A.embedded.1 (y z)).2 b hb d hd yb hy
  have first := ((toH.comp (recover A _ c hc hx e he xe)).pull cx)
  have mid : Germ (fun w : ℝ × A.carrier => (w.1,(e' w.2).val))
      (fun w => (b' (flow F w)).val) (t z,x z) :=
    sm.2 e' he' b' hb' xe' yb'
  have src := same (fun a => ((c (x a).val).val,t a)) z
  have g := (mid.pull (a := fun a => (t a,x a)) (w := z) (ct.prodMk cx)).comp
    ((src.post Prod.snd contDiff_snd).pair (first.comp (src.post Prod.fst contDiff_fst)))
  have cy : ContinuousAt y z := sm.1.comp (f := fun a => (t a,x a)) (ct.prodMk cx).continuousAt
  obtain ⟨V,o,v,G,hg,eq⟩ := out.comp fromH
  have last : Germ (fun a => (b' (y a)).val) (fun a => (d (y a).val).val) z :=
    ⟨V,o,v,G,hg,eq.comp_tendsto cy⟩
  exact last.comp g

private lemma convexBox (B : Box T p U) : Convex ℝ (rectangle B) := by
  intro x hx y hy a b ha hb hab i
  exact (B.intervals i).2.convex (hx i) (hy i) ha hb hab

variable (A : Family.{u,v,w,a,b} B D f)

private abbrev proj := inChart B f A.inside

private lemma valid (j : Fin q) (z : Times B f j) :
    (proj A z.val.1.val).val + z.val.2 • axis j ∈ rectangle B := by
  intro i
  change (proj A z.val.1.val).val i + z.val.2 * (if i = j then 1 else 0) ∈ B.I i
  split
  · subst i
    rw [mul_one]
    exact z.property
  · rw [mul_zero,add_zero]
    exact (proj A z.val.1.val).property i

private lemma build :
    ∃ L : Flows B D f, ∀ j i, ∃ F : CurveFamily (D.piece i).carrier,
      IsMaximalFamily (A.field j i) F ∧
      ∀ (z : Times B f j) (x : (D.piece i).carrier), z.val.1.val = inclusion D i x →
        z.val.2 ∈ (F.interval x).carrier ∧
        (L.act j z).val = inclusion D i (F.curve x z.val.2) := by
  classical
  choose Φ hc pieces laws using fun j => assembly D A.tubes A.pres (A.field j)
    (rectangle B) (proj A) (axis j) A.finite A.compat (convexBox B) A.proper (A.lifts j)
  choose F maxF op sm dom using pieces
  let act : ∀ j, Times B f j → OverSet f U :=
    fun j z => ⟨Φ j (z.val.2,z.val.1.val),A.inside _⟩
  have agree (j i) (z : Times B f j) (x : (D.piece i).carrier)
      (eq : z.val.1.val = inclusion D i x) :
      z.val.2 ∈ ((F j i).interval x).carrier ∧
      (act j z).val = inclusion D i ((F j i).curve x z.val.2) := by
    have hv := valid A j z
    rw [eq] at hv
    have ht := (dom j i x z.val.2).1.mpr hv
    refine ⟨ht,?_⟩
    change Φ j (_,z.val.1.val) = _
    rw [eq]
    exact (dom j i x z.val.2).2 ht
  refine ⟨⟨A.subm,act,?_,?_,?_,?_,?_⟩,fun j i => ⟨F j i,maxF j i,agree j i⟩⟩
  · intro j
    have cu : Continuous (fun z : Times B f j => (z.val.2,z.val.1.val)) :=
      continuous_subtype_val.snd.prodMk continuous_subtype_val.fst.subtype_val
    exact ((hc j).comp_continuous cu (valid A j)).subtype_mk _
  · intro j z i
    have eq := congrFun (((laws j z.val.1.val).2 z.val.2 (valid A j z)).1) i
    change _ = (proj A z.val.1.val).val i + z.val.2 * (if i = j then 1 else 0) at eq
    by_cases h : i = j
    · subst i
      simp only [ite_true,mul_one] at eq ⊢
      exact eq
    · simp only [ite_eq_right h,mul_zero,add_zero] at eq ⊢
      exact eq
  · intro j z w hw ht
    apply Subtype.ext
    change Φ j (w.val.2,w.val.1.val) = _
    rw [hw,ht]
    exact ((laws j z.val.1.val).2 z.val.2 (valid A j z)).2.2.1
  · intro j z i hi
    rw [(agree j i z ⟨_,hi⟩ rfl).2]
    exact ((F j i).curve ⟨_,hi⟩ z.val.2).property
  · intro j i z c hc' d hd hx hy
    let Z := {a : Times B f j // a.val.1.val.val ∈ (D.piece i).carrier}
    let x : Z → (D.piece i).carrier := fun a => ⟨_,a.property⟩
    let t : Z → ℝ := fun a => a.val.val.2
    have cx : Continuous x :=
      continuous_subtype_val.subtype_val.fst.subtype_val.subtype_val.subtype_mk _
    have ct : Continuous t := continuous_subtype_val.subtype_val.snd
    have eq (a : Z) : (act j a.val).val.val = ((F j i).curve (x a) (t a)).val :=
      congrArg Subtype.val (agree j i a.val (x a) rfl).2
    rw [eq z] at hy
    have g := smoothPiece (D.piece i) (A.pres i) (F j i) x t cx ct z
      (sm j i _ (agree j i z.val (x z) rfl).1) c d hc' hd hx hy
    have e : (fun a : Z => (d ((F j i).curve (x a) (t a)).val).val) =
        (fun a : Z => (d (act j a.val).val.val).val) := by
      funext a
      rw [eq a]
    rw [e] at g
    exact g

theorem compatible : compatibleType.{u,v,w,r,s,a,b,c,d} := by
  intro q k P _ T p U n l M _ S X ι m o N _ R Y κ B D E f g A C rel
  obtain ⟨L,hL⟩ := build A
  obtain ⟨K,hK⟩ := build C
  obtain ⟨e,_,_,nat⟩ := BoxFlow.product.{u,v,w,r,s} L
  refine ⟨e,nat g K ?_⟩
  intro j z
  have mem : z.val.1.val.val ∈ ⋃ i, (E.piece i).carrier := by
    rw [E.cover]
    exact z.val.1.val.property
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp mem
  let x : (E.piece i).carrier := ⟨_,hi⟩
  obtain ⟨h,r,eq,push⟩ := rel i
  obtain ⟨F,hF,src⟩ := hK j i
  obtain ⟨G,hG,tgt⟩ := hL j h
  obtain ⟨ht,hs⟩ := src z x rfl
  let w : Times B f j := ⟨(⟨g z.val.1.val,z.val.1.property⟩,z.val.2),z.property⟩
  have hw := (tgt w (r x) (eq x)).2
  have vel (t) (ht' : t ∈ (F.interval x).carrier) :
      Velocity (A.pres h) (A.field j h) (r ∘ F.curve x) t :=
    push j _ _ ⟨(hF x).2.2.1.1.continuousAt ((F.interval x).isOpen.mem_nhds ht'),
      (hF x).2.2.1.2 t ht'⟩
  have uniq := (hG (r x)).2.2.2 (F.interval x) (r ∘ F.curve x) (hF x).1
    (congrArg r (hF x).2.1)
    ⟨fun t ht' => (vel t ht').1.continuousWithinAt,fun t ht' => (vel t ht').2⟩
  change g (K.act j z).val = (L.act j w).val
  rw [hs,eq,hw]
  exact congrArg (inclusion D h) (uniq.2 ht).symm

end
end JointTopology.CompatibleFlows
