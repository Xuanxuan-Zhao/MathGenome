import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_03
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core Core.ClassRec Core.Los
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private rangeInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private smaller decideSide realInitial from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize

theorem measureCountable : Specs.JointFoundations.FND02.measureCountable_type.{w} := by
  intro V _ E H k I U hk cc A sub h
  apply cc A sub
  obtain ⟨o,ho,ok⟩ := hk.2
  obtain ⟨t,ht,sz⟩ := h
  have ot := (UP.omegaReal (E := E) t).mp ht
  have oo := (UP.omegaReal (E := E) o).mp ho
  have e : t = o := extSet H fun x => ⟨ot.2 o oo.1 x, oo.2 t ot.1 x⟩
  subst t
  have ini : isInitial E k := (realInitial () (fun _ => k)).mp hk.1
  rcases sz with ⟨a,ha,s⟩ | s
  · exact ⟨a,ini.1.1 o ok a ha,s⟩
  · exact ⟨o,ok,s⟩

namespace MeasureProof
variable {V : Type w} [Nonempty V] {E : V → V → Prop} {k I U a f : V}
local macro "definable" : tactic =>
  `(tactic| (repeat' first | apply DP.both | apply DP.iffD | apply DP.notD | apply DP.impD | apply DP.orD | apply exD | apply allD | apply onD | apply valD | apply memD | apply eqD | apply constD | apply atD | apply varD))

theorem fiber (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (hk : isInitial E k) (u : Core.powerUltrafilter E I U) (cc : Core.kappaComplete E k I U)
    (ha : E a k) (f : V) (h : Los.Large E U (fun i => E (atG E f i) a)) :
    ∃ x, E x a ∧ Scott.test E I U (fun i => atG E f i = x) := by
  by_contra bad
  let P (x b : V) := E b U ∧ ∀ i, E i b → ¬ atG E f i = x
  have ex (x) (hx : E x a) : ∃ b, P x b := by
    obtain ⟨c,hc⟩ := sep H I (fun i => atG E f i = x) (by unfold Unary; definable)
    obtain ⟨b,hb,r⟩ := decideSide H u (fun i hi => ((hc i).mp hi).1)
      (fun e => bad ⟨x,hx,c,e,hc⟩)
    exact ⟨b,hb,fun i hi e => ((r i).mp hi).2 ((hc i).mpr ⟨((r i).mp hi).1,e⟩)⟩
  obtain ⟨g,hg,pg⟩ := UP.chooseOn H ac a P (by unfold Binary P; definable) ex
  obtain ⟨A,r,_⟩ := existsRange E H g
  have sub : Core.boolSubset E A U := by
    intro b hb
    obtain ⟨x,v⟩ := (r b).mp hb
    rw [← readEq hg v]
    exact (pg x ((hg.1.1 x).mpr ⟨_,v⟩)).1
  obtain ⟨B,hB,t⟩ := cc A sub (smaller H ac hk ha (rangeInj H (ordMember hk.1 ha) hg r))
  obtain ⟨c,hc,v⟩ := h
  obtain ⟨d,hd,s⟩ := u.1.1.2.2.2 B c hB hc
  obtain ⟨i,hi⟩ := u.1.2 d hd
  obtain ⟨ib,ic⟩ := (s i).mp hi
  exact (pg _ (v i ic)).2 i (((t i).mp ib).2 _ ((r _).mpr ⟨_,readG hg (v i ic)⟩)) rfl

end MeasureProof

theorem measureEmbedding : Specs.JointFoundations.FND02.measureEmbedding_type.{w} := by
  intro V _ E H ac k I U unc u cc R S T D M F j laws dom iso emb const
  have hk : isInitial E k := (realInitial () (fun _ => k)).mp unc.1
  have rel := iso.2.2.2.2.2
  have tests := laws.2.2.2.2.1
  -- Each predecessor of a small constant is another constant.
  have pred (a) (ha : E a k) (z) (hz : E z (j a).val) :
      ∃ x, E x a ∧ z = (j x).val := by
    obtain ⟨g,B,hg,cg,sg,fb⟩ := const a
    obtain ⟨A,fa⟩ := (iso.2.2.2.1 z).mp (emb.1 hz (j a).property)
    have da := iso.2.1 A z fa
    obtain ⟨f,sf⟩ := (dom A).mp da
    have hf := ((laws.1 f A).mp sf).1
    obtain ⟨b,hb,r⟩ := (tests _ _ _ _ sf sg).2.mp ((rel _ _ _ _ fa fb).mpr hz)
    have large : JointFoundations.FND02.Los.Large E U (fun i => E (atG E f i) a) := by
      refine ⟨b,hb,?_⟩
      intro i hi
      obtain ⟨ii,x,y,v,w,xy⟩ := (r i).mp hi
      rw [readEq hf v, ← (hg.1.2 i ii).unique w (cg i ii)]
      exact xy
    obtain ⟨x,hx,t⟩ := MeasureProof.fiber H ac hk u cc ha f large
    obtain ⟨h,C,hh,ch,sh,fc⟩ := const x
    have eq : A = C := by
      apply (tests _ _ _ _ sf sh).1.mpr
      refine (JointFoundations.FND02.Los.testCongr ?_).mp t
      intro i hi
      constructor
      · intro e
        exact ⟨x,e ▸ readG hf hi,ch i hi⟩
      · rintro ⟨y,v,w⟩
        exact (readEq hf v).trans ((hh.1.2 i hi).unique w (ch i hi))
    subst C
    exact ⟨x,hx,(iso.2.2.1 A da).unique fa fc⟩
  -- Induct internally using the restriction of j to k.
  obtain ⟨g,hg,vg⟩ := emb.2.1 k
  have gg : graphOn E g k := (realGraph _ _ _).mp hg
  have val (x) (hx : E x k) : atG E g x = (j x).val :=
    readEq gg ((realEval _ _ _ _).mp (vg x hx))
  have fixed (a) (ha : E a k) : (j a).val = a := by
    rw [← val a ha]
    refine internalInduction H k (fun x => atG E g x = x)
      (by unfold Unary; exact eqD (atD (constD _) (varD _)) (varD _)) ?_ a ha
    intro x hx ih
    rw [val x hx]
    have fy (y) (hy : E y x) : (j y).val = y :=
      (val y (hk.1.1 x hx y hy)).symm.trans (ih y hy (hk.1.1 x hx y hy))
    apply extSet H
    intro y
    constructor
    · intro m
      obtain ⟨b,hb,rfl⟩ := pred x hx y m
      rwa [fy b hb]
    · intro m
      rw [← fy y m]
      exact (classMap_mem (emb.2.2 _) y x).mp m
  refine ⟨fixed,?_⟩
  intro e np
  subst I
  obtain ⟨f,hf,vf⟩ := UP.chooseOn H ac k (fun x y => y = x)
    (by unfold Binary; exact eqD (varD _) (varD _)) (fun x _ => ⟨x,rfl⟩)
  have idv (i) (hi : E i k) : graphValue E f i i := by
    have v := readG hf hi
    rwa [vf i hi] at v
  obtain ⟨A,sf,_⟩ := laws.2.1 f hf
  obtain ⟨z,fz,_⟩ := iso.2.2.1 A ((dom A).mpr ⟨f,sf⟩)
  have zk : E z (j k).val := by
    obtain ⟨h,B,_,ch,sh,fb⟩ := const k
    apply (rel _ _ _ _ fz fb).mp
    apply (tests _ _ _ _ sf sh).2.mpr
    exact ⟨k,u.1.1.2.1,fun i => ⟨fun hi => ⟨hi,i,k,idv i hi,ch i hi,hi⟩,And.left⟩⟩
  have nz : ¬ E z k := by
    intro h
    obtain ⟨c,B,hc,vc,sc,fb⟩ := const z
    rw [fixed z h] at fb
    obtain ⟨b,hb,r⟩ := (tests _ _ _ _ sf sc).1.mp (iso.2.2.2.2.1 _ _ _ fz fb)
    apply np.2 z h b _ hb
    intro i
    constructor
    · intro hi
      obtain ⟨ik,y,v,w⟩ := (r i).mp hi
      exact ((hf.1.2 i ik).unique (idv i ik) v).trans ((hc.1.2 i ik).unique w (vc i ik))
    · rintro rfl
      exact (r i).mpr ⟨h,i,idv i h,vc i h⟩
  have moved : (j k).val ≠ k := fun e => nz (e ▸ zk)
  have ord := UP.ordinals H emb k hk.1
  have lt := ord.2.1.resolve_right (Ne.symm moved)
  refine ⟨⟨(ordinalRealize E (fun _ => k) ()).2.1.mpr hk.1,moved,fixed⟩,
    lt,f,A,z,hf,idv,sf,fz,zk,?_⟩
  intro a ha
  rcases ord.1.2.2.2.1 a (ord.1.1 k lt a ha) z zk with e | l | l
  · exact (nz (e ▸ ha)).elim
  · exact l
  · exact (nz (hk.1.1 a ha z l)).elim

end JointFoundations.FND02
