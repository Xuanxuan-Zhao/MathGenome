import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TransitiveClosure
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClosureFormula
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega
open private extSet two unionSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noLoop indBy realEval restrOn closeZero closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))

-- Take the union of the last value of the history.
private def unionStep : Form (Option (Option (Fin 0))) :=
  exist (exist (Core.eval v3 v1 v0 ⊓
    univ (univ ((Core.eval v5 v1 v0).imp (Core.mem v3 v1).not)) ⊓
    univ ((Core.mem v0 v3).iff (bex v1 (Core.mem v1 v0)))))

private def isUnion (E : M → M → Prop) (x y : M) :=
  ∀ t, E t y ↔ ∃ u, E u x ∧ E t u

private theorem stepSpec (H : modelsZF E) {r n s x y : M} (hr : graphOn E r s)
    (hs : nextSet E n s) (hx : graphValue E r n x) :
    instanceRel E unionStep Fin.elim0 r y ↔ isUnion E x y := by
  let _ := Core.interpret E
  simp only [instanceRel, Core.satisfies, unionStep, Core.bex, existClause, univClause,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_not, Formula.realize_iff,
    realEval, memReal, Option.elim]
  have hn := (hs n).mpr (.inr rfl)
  constructor
  · rintro ⟨i,u,⟨hu,hmax⟩,hy⟩
    rcases (hs i).mp ((hr.1.1 i).mpr ⟨u,hu⟩) with h | rfl
    · exact (hmax n x hx h).elim
    · rwa [← (hr.1.2 i hn).unique hu hx]
  · intro hy
    refine ⟨n,x,⟨hx,?_⟩,hy⟩
    intro j t ht h
    rcases (hs j).mp ((hr.1.1 j).mpr ⟨t,ht⟩) with hj | rfl
    · obtain ⟨d,hd⟩ := two H n j
      have a := (hd n).mpr (.inl rfl)
      have b := (hd j).mpr (.inr rfl)
      obtain ⟨z,hz,k⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) d ⟨n,a⟩
      rcases (hd z).mp hz with rfl | rfl
      · exact k j hj b
      · exact k n h a
    · exact noLoop H j h

private theorem closureIff (a b : M) :
    Core.closureGraph E a b ↔ (transSet E b ∧ incl E a b) ∧
      ∀ c, (transSet E c ∧ incl E a c) → incl E b c :=
  TCClause E (fun i : Bool => if i then b else a) false true

theorem unionIteration : Specs.JointFoundations.FND02.unionIteration_type.{w} := by
  intro M _ E H o ho a
  have ord := omegaOrder E H o ho
  have total : ∀ i, E i o → ¬ voidSet E i → ∀ r, graphOn E r i →
      ∃! y, instanceRel E unionStep Fin.elim0 r y := by
    intro i hi h r hr
    obtain ⟨n,hn,hs⟩ := ((ord.2 i hi).2.2.1).resolve_left h
    obtain ⟨x,hx⟩ := (hr.1.1 n).mp ((hs n).mpr (.inr rfl))
    obtain ⟨y,hy⟩ := unionSet H x
    refine ⟨y,(stepSpec H hr hs hx).mpr hy,?_⟩
    intro z hz
    have k := (stepSpec H hr hs hx).mp hz
    exact extSet H fun t => (k t).trans (hy t).symm
  obtain ⟨f,hf⟩ := (omegaRecursion E H o ho unionStep Fin.elim0 a total).2.1.exists
  have base (z : M) (hz : voidSet E z) : graphValue E f z a := by
    obtain ⟨y,hy,r,_,k⟩ := hf.2 z (closeZero H ho.1 hz)
    rwa [← (k.resolve_right (fun h => h.1 hz)).2]
  have step (n s x y : M) (hn : E n o) (hs : nextSet E n s)
      (hx : graphValue E f n x) (hy : graphValue E f s y) : isUnion E x y := by
    have l := closeNext H ho.1 hn hs
    obtain ⟨u,hu,r,hr,k⟩ := hf.2 s l
    have e := (hf.1.1.2 s l).unique hu hy
    subst u
    have m := (hs n).mpr (.inr rfl)
    have hxr : graphValue E r n x := by
      obtain ⟨p,hp,q⟩ := hx
      exact ⟨p,(hr p).mpr ⟨hp,n,m,x,q⟩,q⟩
    exact (stepSpec H (restrOn H hf.1 (ord.1 s l) hr) hs hxr).mp
      (k.resolve_left (fun h => h.1 n m)).2
  obtain ⟨d,hd,_⟩ := existsRange E H f
  obtain ⟨b,hb⟩ := unionSet H d
  have memB (t : M) : E t b ↔ ∃ n, E n o ∧ ∃ x, graphValue E f n x ∧ E t x := by
    rw [hb]
    constructor
    · rintro ⟨x,hx,ht⟩
      obtain ⟨n,hn⟩ := (hd x).mp hx
      exact ⟨n,(hf.1.1.1 n).mpr ⟨x,hn⟩,x,hn,ht⟩
    · rintro ⟨n,_,x,hx,ht⟩
      exact ⟨x,(hd x).mpr ⟨n,hx⟩,ht⟩
  have tr : transSet E b := by
    intro t ht u hu
    obtain ⟨n,hn,x,hx,k⟩ := (memB t).mp ht
    obtain ⟨s,l,hs⟩ := ho.1.2 n hn
    obtain ⟨y,hy⟩ := (hf.1.1.1 s).mp l
    exact (memB u).mpr ⟨s,l,y,hy,(step n s x y hn hs hx hy u).mpr ⟨t,k,hu⟩⟩
  have sub : incl E a b := by
    obtain ⟨z,hz,k⟩ := ho.1.1
    exact fun t ht => (memB t).mpr ⟨z,hz,a,base z k,ht⟩
  have least (c : M) (hc : transSet E c) (ha : incl E a c) : incl E b c := by
    have all : ∀ n, E n o → ∀ x, graphValue E f n x → incl E x c := by
      refine indBy H ho (fun n => ∀ x, graphValue E f n x → incl E x c)
        (k := 2) (univ ((Core.eval (some (some 0)) v1 v0).imp
          (Core.subset v0 (some (some 1))))) ![f,c] ?_ ?_ ?_
      · intro n
        let _ := Core.interpret E
        simp only [Core.satisfies, Core.subset, Core.ball, univClause, Formula.realize_imp,
          realEval, memReal, Option.elim, incl]
        rfl
      · intro z hz x hx
        rw [(hf.1.1.2 z (closeZero H ho.1 hz)).unique hx (base z hz)]
        exact ha
      · intro n s hn hs ih y hy t ht
        obtain ⟨x,hx⟩ := (hf.1.1.1 n).mp hn
        obtain ⟨u,hu,k⟩ := (step n s x y hn hs hx hy t).mp ht
        exact hc u (ih x hx u hu) t k
    intro t ht
    obtain ⟨n,hn,x,hx,k⟩ := (memB t).mp ht
    exact all n hn x hx t k
  refine ⟨f,b,hf.1,base,step,memB,tr,sub,least,
    (closureIff a b).mpr ⟨⟨tr,sub⟩,fun c h => least c h.1 h.2⟩,?_⟩
  intro c h
  obtain ⟨⟨hc,k⟩,l⟩ := (closureIff a c).mp h
  exact extSet H fun t => ⟨l b ⟨tr,sub⟩ t,least c hc k t⟩

theorem closureExists : Specs.JointFoundations.FND02.closureExists_type.{w} := by
  intro M _ E H a
  obtain ⟨o,ho,_⟩ := (omegaExists E H).exists
  obtain ⟨_,b,_,_,_,_,_,_,_,hb,huniq⟩ := unionIteration E H o ho a
  exact ⟨b,hb,huniq⟩

theorem singletonClosure : Specs.JointFoundations.FND02.singletonClosure_type.{w} := by
  intro M _ E H a
  obtain ⟨s,hs⟩ := two H a a
  obtain ⟨b,hb⟩ := (closureExists E H s).exists
  obtain ⟨tr,sub⟩ := ((closureIff s b).mp hb).1
  refine ⟨s,b,fun x => (hs x).trans or_self_iff,hb,tr,sub a ((hs a).mpr (.inl rfl)),?_⟩
  intro d _ hd
  obtain ⟨x,hx,k⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) d hd
  exact ⟨x,hx,fun y hy h => k y h hy⟩

end JointFoundations.FND02
