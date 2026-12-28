import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPairLow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_2

noncomputable section
universe u
open scoped unitInterval
open P202Specs.Topology
namespace JointTopology.Homotopy.HPairLow
open HRel.Spec C1_2.Spec Spec
variable {X : Type u} [TopologicalSpace X] {A : Set X} {x a b : A}

theorem represented (r : relativePi 0 A x) : ∃ (a : A) (p : Path x.val a.val), rep x p = r := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep r
  let p := C1_2.readPath f
  refine ⟨⟨p.map 1,p.target_mem⟩, ⟨p.map,p.source,rfl⟩, ?_⟩
  apply (C1_2.pathEquiv A x).injective
  rfl

theorem end_rep (p : Path x.val a.val) : endpoint (rep x p) = ZerothHomotopy.mk a := by
  apply congrArg ZerothHomotopy.mk
  exact Subtype.ext p.target

theorem fixed {p q : Path x.val a.val} (h : p.Homotopic q) : rep x p = rep x q := by
  obtain ⟨H⟩ := h
  apply (C1_2.pathEquiv A x).injective
  apply Quotient.sound
  refine ⟨⟨H.toHomotopy, fun t => ⟨?_,?_⟩⟩⟩
  · exact H.source t
  · change H (t,1) ∈ A
    rw [H.target]
    exact a.property

theorem append (p : Path x.val a.val) (d : Path a b) :
    rep x p = rep x (p.trans (d.map continuous_subtype_val)) := by
  let e (t : I) : Path a.val (d t).val :=
    ⟨⟨fun s => (d (t*s)).val, by fun_prop⟩, by simp, by simp⟩
  have hc := Path.trans_continuous_family (a := fun _ : I => x.val)
    (b := fun _ => a.val) (c := fun t => (d t).val)
    (fun _ => p) (p.continuous.comp continuous_snd) e
    (show Continuous (fun z : I × I => (d (z.1*z.2)).val) by fun_prop)
  refine (fixed (Path.Homotopic.trans_refl p).symm).trans ?_
  apply (C1_2.pathEquiv A x).injective
  apply Quotient.sound
  refine ⟨{
    toFun := fun z => (p.trans (e z.1)) z.2
    continuous_toFun := hc
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro s
    change (p.trans (e 0)) s = (p.trans (Path.refl a.val)) s
    simp [Path.trans_apply,e]
  · intro s
    change (p.trans (e 1)) s = (p.trans (d.map continuous_subtype_val)) s
    simp [Path.trans_apply,e]
  · intro t
    refine ⟨(p.trans (e t)).source, ?_⟩
    change (p.trans (e t)) 1 ∈ A
    rw [Path.target]
    exact (d t).property

theorem link {p : Path x.val a.val} {q : Path x.val b.val}
    (h : rep x p = rep x q) :
    ∃ d : Path a b, (p.trans (d.map continuous_subtype_val)).Homotopic q := by
  obtain ⟨H⟩ := Quotient.exact (congrArg (C1_2.pathEquiv A x) h)
  change ContinuousMap.HomotopyWith p.toContinuousMap q.toContinuousMap
    (fun f => f 0 = x.val ∧ f 1 ∈ A) at H
  let d : Path a b := {
    toFun := fun t => ⟨H (t,1),(H.prop t).2⟩
    continuous_toFun := (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
    source' := Subtype.ext ((H.apply_zero 1).trans p.target)
    target' := Subtype.ext ((H.apply_one 1).trans q.target) }
  have hs : (H.toHomotopy.evalAt 0).cast p.source.symm q.source.symm = Path.refl x.val :=
    Path.ext (funext fun t => (H.prop t).1)
  have k := (Path.Homotopic.map_trans_evalAt H.toHomotopy Path.id).pathCast
    p.source.symm q.target.symm
  refine ⟨d, Path.Homotopic.trans ?_ (Path.Homotopic.refl_trans q)⟩
  rw [← hs]
  exact k

theorem loop_rep {z : X} (g : Pi1 X z) : ∃ l : Path z z, loopClass l = g := by
  obtain ⟨l,h⟩ := Path.Homotopic.Quotient.mk_surjective (pathClass g)
  exact ⟨l, congrArg ofClass h⟩

theorem prepend_exists (g : Pi1 X x.val) (r : relativePi 0 A x) :
    ∃ s : relativePi 0 A x, ∀ (l : Path x.val x.val) (a : A) (p : Path x.val a.val),
      loopClass l = g → rep x p = r → s = rep x (l.trans p) := by
  obtain ⟨m,rfl⟩ := loop_rep g
  obtain ⟨b,q,rfl⟩ := represented r
  refine ⟨rep x (m.trans q), ?_⟩
  intro l a p hl hp
  obtain ⟨d,hd⟩ := link hp
  have hm := Path.Homotopic.Quotient.exact (congrArg pathClass hl)
  change l.Homotopic m at hm
  symm
  refine (append (l.trans p) d).trans (fixed ?_)
  exact (Path.Homotopic.trans_assoc _ _ _).trans (hm.hcomp hd)

def act (g : Pi1 X x.val) (r : relativePi 0 A x) := (prepend_exists g r).choose

theorem act_rep (l : Path x.val x.val) (p : Path x.val a.val) :
    act (loopClass l) (rep x p) = rep x (l.trans p) :=
  (prepend_exists _ _).choose_spec l a p rfl rfl

theorem close {y z w : X} (p : Path y z) (q : Path w z) :
    ((p.trans q.symm).trans q).Homotopic p :=
  (Path.Homotopic.trans_assoc _ _ _).trans
    (((Path.Homotopic.refl p).hcomp (Path.Homotopic.symm_trans q)).trans
      (Path.Homotopic.trans_refl p))

theorem orbit (r s : relativePi 0 A x) :
    endpoint r = endpoint s ↔ ∃ g, act g r = s := by
  obtain ⟨a,p,rfl⟩ := represented r
  constructor
  · obtain ⟨b,q,rfl⟩ := represented s
    rw [end_rep,end_rep]
    intro h
    obtain ⟨d⟩ : Joined b a := Quotient.exact h.symm
    refine ⟨loopClass ((q.trans (d.map continuous_subtype_val)).trans p.symm), ?_⟩
    rw [act_rep]
    exact (fixed (close _ _)).trans (append q d).symm
  · rintro ⟨g,rfl⟩
    obtain ⟨l,rfl⟩ := loop_rep g
    rw [act_rep,end_rep,end_rep]

theorem stabilizer (p : Path x.val a.val) (g : Pi1 X x.val) :
    act g (rep x p) = rep x p ↔
      ∃ d : Path a a, g = loopClass ((p.trans (d.map continuous_subtype_val)).trans p.symm) := by
  constructor
  · obtain ⟨l,rfl⟩ := loop_rep g
    rw [act_rep]
    intro h
    obtain ⟨d,hd⟩ := link h.symm
    refine ⟨d, congrArg ofClass (Path.Homotopic.Quotient.eq.mpr ?_)⟩
    exact ((hd.hcomp (Path.Homotopic.refl p.symm)).trans
      ((Path.Homotopic.trans_assoc _ _ _).trans
        (((Path.Homotopic.refl l).hcomp (Path.Homotopic.trans_symm p)).trans
          (Path.Homotopic.trans_refl l)))).symm
  · rintro ⟨d,rfl⟩
    rw [act_rep]
    exact (fixed (close _ _)).trans (append p d).symm

def loopCube {z : X} (l : Path z z) : CubeMap 1 z :=
  ⟨⟨fun t => l (t (Fin.last 0)), l.continuous.comp (continuous_apply _)⟩, by
    rintro t ⟨i,hi⟩
    rw [Subsingleton.elim i (Fin.last 0)] at hi
    change l (t (Fin.last 0)) = z
    rcases hi with h|h
    · rw [h,l.source]
    · rw [h,l.target]⟩

theorem exact_relative (j : HigherPi 1 X x.val → relativePi 0 A x) (hj : includes j)
    (r : relativePi 0 A x) : r ∈ Set.range j ↔ endpoint r = ZerothHomotopy.mk x := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨f,rfl⟩ := P202.Topology.cubeClass_surjective g
    obtain ⟨b,hb,hj'⟩ := hj f
    rw [hj']
    apply congrArg ZerothHomotopy.mk
    apply Subtype.ext
    exact (hb (0,1)).trans (f.property _ (C1_2.snocBoundary (0,1) (Or.inr rfl)))
  · obtain ⟨a,p,rfl⟩ := represented r
    rw [end_rep]
    intro h
    obtain ⟨d⟩ : Joined a x := Quotient.exact h
    let l := p.trans (d.map continuous_subtype_val)
    obtain ⟨b,hb,hj'⟩ := hj (loopCube l)
    refine ⟨cubeClass (loopCube l), hj'.trans (Eq.trans ?_ (append p d).symm)⟩
    apply congrArg cls
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    exact (hb z).trans (congrArg l (Fin.snoc_last ..))

theorem tail : Spec.tail.{u} := by
  intro X _ A x
  refine ⟨exact_relative, ?_, act, ?_, ?_, fun l _ p => act_rep l p, orbit,
    fun _ p => stabilizer p⟩
  · intro c
    constructor
    · rintro ⟨r,rfl⟩
      obtain ⟨a,p,rfl⟩ := represented r
      rw [end_rep]
      exact ZerothHomotopy.sound p.symm
    · obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective c
      intro h
      obtain ⟨p⟩ : Joined a.val x.val := Quotient.exact h
      exact ⟨rep x p.symm, end_rep _⟩
  · intro r
    obtain ⟨a,p,rfl⟩ := represented r
    exact (act_rep (Path.refl x.val) p).trans (fixed (Path.Homotopic.refl_trans p))
  · intro g h r
    obtain ⟨a,p,rfl⟩ := represented r
    obtain ⟨l,rfl⟩ := loop_rep g
    obtain ⟨m,rfl⟩ := loop_rep h
    change act (loopClass (l.trans m)) _ = _
    rw [act_rep,act_rep,act_rep]
    exact fixed (Path.Homotopic.trans_assoc _ _ _)

end JointTopology.Homotopy.HPairLow
