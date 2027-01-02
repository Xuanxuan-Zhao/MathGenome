import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PredicateCondensation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Reflection
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.CountableLevels
open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Constructible Core.Omega Core.Truth Codes Codes.Grid Condense
open PC2D1.FND06.Constructible
open private collect from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Reflection
open private heightEx heightOrd limSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {P : Programs}
  {o r x t X B f : M} {D : Machine E o} {T : Finset L.Sentence}
set_option quotPrecheck false in
local notation "carrier" m:max => ↥(domain E m)
local notation "rel" m:max => sub E (domain E m)
set_option maxHeartbeats 800000

/-- Keep the predicate as the free variable across all three structures. -/
private def covers (P : Programs) : TupleForm 1 :=
  Core.univ (Core.exist (Core.exist
    (Formula.relabel ![some (some (some 0)),some none,none]
      (stage P none (some (0 : Fin 3)) 1 2) ⊓ Core.mem (some (some none)) none)))

private theorem covers_iff (E : M → M → Prop) (P : Programs) (r : M) :
    truth E (covers P) (fun _ => r) ↔ ∀ x, x ∈ relativeL E P r := by
  let _ := Core.interpret E
  change Core.satisfies E _ _ ↔ ∀ x, ∃ i m, level E P false true r i m ∧ E x m
  simp only [covers,sat_all,sat_ex,sat_inf,memClause,Option.elim]
  refine forall_congr' fun x => exists_congr fun i => exists_congr fun m =>
    and_congr_left' ?_
  unfold level Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem segment (C : Context D P) (hT : (T : L.Theory) ⊆ Core.ZF)
    (cov : ∀ y, y ∈ relativeL E P r) (x : M) :
    ∃ t, Core.transSet E t ∧ E o t ∧ E x t ∧ ∃ hr : E r t,
      (∀ σ ∈ T, truth (rel t) σ default) ∧
      truth (rel t) (covers P) (fun _ => ⟨r,hr⟩) := by
  classical
  obtain ⟨_,_,_,ref⟩ := PC2D1.FND06.Reflection.reflection.{u}
  obtain ⟨h,reflist,_⟩ := (ref E).1 C.H
  obtain ⟨a,oa,ha⟩ := collect C.H o ![x,r]
  let lift : L.Sentence → Σ n, TupleForm n :=
    fun σ => ⟨0, Formula.relabel Empty.elim σ⟩
  let Φ := (⟨1,covers P⟩ : Σ n, TupleForm n) :: T.toList.map lift
  obtain ⟨η,t,_,_,ht,_,inc,ag⟩ := reflist Φ o
    ((JointFoundations.FND02.Reflection.ordIff E o).mpr (Verify.omegaOrd C.H C.ho)) a
  have rt : E r t := inc _ (ha 1)
  refine ⟨t,(h.2.2.2.1 η t ht).1,inc _ oa,inc _ (ha 0),rt,?_,?_⟩
  · intro σ hs
    have mem : lift σ ∈ Φ := List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨σ,Finset.mem_toList.mpr hs,rfl⟩)
    exact (sentRel (rel t) σ default).mp ((ag _ _ mem default).mp
      ((sentRel E σ _).mpr (C.H σ (hT hs))))
  exact (ag 1 (covers P) (by simp [Φ]) (fun _ => ⟨r,rt⟩)).mp
    ((covers_iff E P r).mpr cov)

/-- A minimum moved integer would have all its members fixed. Separation
uses the graph in the model, even when the integers are nonstandard. -/
private theorem fixesReal (H : modelsZF E) (ord : isOrdSet E o) (inc : incl E o X)
    (I : Collapse.iso E (fun y => E y X) E (fun y => E y B) (graphValue E f))
    (rx : E r X) (hr : setIncl E r o) : graphValue E f r r := by
  obtain ⟨tr,dom,fn,ran,_,pres⟩ := I
  have step (a) (ha : E a X) (ih : ∀ b, E b a → graphValue E f b b) :
      graphValue E f a a := by
    obtain ⟨c,hc,_⟩ := fn a ha
    suffices c = a by rwa [this] at hc
    apply extSet H
    intro b
    refine ⟨fun hb => ?_, fun hb => (pres _ _ _ _ (ih b hb) hc).mp hb⟩
    obtain ⟨d,hd⟩ := (ran b).mp (tr c ((ran c).mpr ⟨a,hc⟩) b hb)
    have da := (pres _ _ _ _ hd hc).mpr hb
    rwa [(fn d (dom _ _ hd)).unique hd (ih d da)]
  obtain ⟨s,hs⟩ := cut H o (fun y => ¬ graphValue E f y y) (k := 1)
    (Core.eval (some 0) none none).not ![f] (fun _ => (sat_not ..).trans (not_congr (sat_eval ..)))
  apply step r rx
  intro y hy
  by_contra bad
  obtain ⟨i,hi,min⟩ := ord.2.1 s (fun z hz => ((hs z).mp hz).1)
    ⟨y,(hs y).mpr ⟨hr y hy,bad⟩⟩
  obtain ⟨io,moved⟩ := (hs i).mp hi
  apply moved
  apply step i (inc i io)
  intro z hz
  by_contra h
  exact min z ((hs z).mpr ⟨ord.1 i io z hz,h⟩) hz

omit [Nonempty M] in
private theorem mapFormula
    (I : Collapse.iso E (fun y => E y X) E (fun y => E y B) (graphValue E f))
    (a : carrier X) (b : carrier B) (hab : graphValue E f a.val b.val)
    (p : TupleForm 1) :
    truth (rel X) p (fun _ => a) → truth (rel B) p (fun _ => b) := by
  classical
  obtain ⟨_,dom,fn,ran,inj,pres⟩ := I
  choose g hg hu using fun z : carrier X => show ∃ y, graphValue E f z.val y ∧ ∀ w, graphValue E f z.val w → w = y from fn z.val z.property
  let h : carrier X → carrier B := fun z => ⟨g z,(ran _).mpr ⟨_,hg z⟩⟩
  have bij : Function.Bijective h := by
    constructor
    · intro y z e
      have eq : g y = g z := congrArg Subtype.val e
      exact Subtype.ext (inj _ _ _ (eq ▸ hg y) (hg z))
    · intro z
      obtain ⟨y,hy⟩ := (ran _).mp z.property
      exact ⟨⟨y,dom _ _ hy⟩,Subtype.ext (hu _ _ hy).symm⟩
  let _ := Core.interpret (rel X)
  let _ := Core.interpret (rel B)
  let e : carrier X ≃[L] carrier B :=
    { toEquiv := _root_.Equiv.ofBijective h bij
      map_fun' := fun j => nomatch j
      map_rel' := fun j v => (pres _ _ _ _
        (hg (v (Fin.cast j.down.symm 0))) (hg (v (Fin.cast j.down.symm 1)))).symm }
  have eq : b = e a := Subtype.ext (hu a _ hab)
  subst b
  exact (StrongHomClass.realize_formula e p (v := fun _ => a)).mpr

/-- The ordinals of the collapse index exactly the levels whose union it is. -/
private theorem identify (C : Context D P) [Nonempty (carrier B)]
    (tr : Core.transSet E B) (st : Stages E (domain E B) P) (a : carrier B)
    (cov : ∀ y, y ∈ relativeL (rel B) P a) :
    ∃ δ, height E B δ ∧ isOrdSet E δ ∧ OrdinalRec.limitAt E δ ∧
      level E P false true a.val δ B := by
  obtain ⟨δ,hd⟩ := heightEx C.H B
  have od := heightOrd C.H tr hd
  have A := hierarchyLaws C false true a.val
  have unionB (y) : E y B ↔
      ∃ i, E i δ ∧ ∃ m, level E P false true a.val i m ∧ E y m := by
    constructor
    · intro hy
      obtain ⟨i,m,hm,h⟩ := cov ⟨y,hy⟩
      have l := ((st.2.2.2 false true a i).2.2 m).mp hm
      exact ⟨i.val,(hd _).mpr ⟨i.property,(A.2.1 _ _ l).1⟩,m.val,l,h⟩
    rintro ⟨i,hi,m,hm,h⟩
    obtain ⟨ib,oi⟩ := (hd i).mp hi
    have s := st.2.2.2 false true a ⟨i,ib⟩
    obtain ⟨n,hn,_⟩ := s.2.1 oi
    have eq : m = n.val := (A.1 i oi).unique hm ((s.2.2 n).mp hn)
    exact tr _ n.property y (eq ▸ h)
  obtain ⟨i,hi,_⟩ := (unionB a.val).mp a.property
  have lim := JointFoundations.FND02.Reflection.limitTruth od ⟨i,hi⟩ (by
    intro j hj
    obtain ⟨jb,oj⟩ := (hd j).mp hj
    obtain ⟨k,hk,m,hm,e⟩ := (unionB j).mp jb
    exact ⟨k,((A.2.1 k m hm).2.2.2.2.2 rfl j).mpr ⟨e,oj⟩,hk⟩)
  have ld := ((limSpec (E := E) (fun _ => δ) ()).mp lim).2
  obtain ⟨m,hm,_⟩ := A.1 δ od
  have eq : m = B := extSet C.H fun y =>
    ((A.2.1 δ m hm).2.2.2.2.1 ld y).trans (unionB y).symm
  exact ⟨δ,hd,od,ld,eq ▸ hm⟩

theorem realStages : Expected.realStages.{u} := by
  intro M _ E o r D P T C ac hr hT agree cov x hx
  obtain ⟨t,tr,ot,xt,rt,mt,ct⟩ := segment C hT cov x
  let nt : Nonempty (domain E t) := ⟨⟨o,ot⟩⟩
  have bound : Hull.Bound E o o :=
    ⟨C.H,C.ho,ac,omegaInitial C.H ac C.ho,fun _ h => h⟩
  obtain ⟨q,qt,iq,oq,rq⟩ := GCHProof.adjoin bound
    (inclusionInjection C.H bound.le) (tr o ot) rt
  obtain ⟨p,pt,ip,qp,xp⟩ := GCHProof.adjoin bound iq qt xt
  obtain ⟨e,ok,me,_⟩ := setSatGuard E C.H o C.ho D P C.Lw C.R t (fun no => no o ot)
  obtain ⟨X,px,ix,d,s,ag,_⟩ := skolemHull E C.H ac o C.ho D P C.Lw C.R
    t e ok o bound.hk bound.le p pt ip
  have inc := s.2.2.1
  have md : Core.membershipGraph E X d :=
    ⟨s.1,fun y z hy hz => ((s.2.2.2 y hy).2 z hz).trans (me y z (inc y hy) (inc z hz))⟩
  have el := (elementaryMembership_iff E C.H o C.ho D P C.Lw C.R X t).mpr
    ⟨inc,d,e,md,⟨ok,me⟩,ag⟩
  obtain ⟨B,f,gr,I,nb,transfer,_⟩ := collapseOf C tr el
  have ox : incl E o X := fun y h => px y (qp y (oq y h))
  have rx := px r (qp r rq)
  have fr := fixesReal C.H bound.hk.1 ox I rx hr
  have fx := fixesReal C.H bound.hk.1 ox I (px x xp) hx
  let a : domain E B := ⟨r,(I.2.2.2.1 r).mpr ⟨r,fr⟩⟩
  let b : domain E X := ⟨r,rx⟩
  have smallCov := (standard C md ⟨ok,me⟩ inc ag (covers P) (fun _ => b)).mpr ct
  have cb := (covers_iff (sub E (domain E B)) P a).mp
    (mapFormula I b a fr (covers P) smallCov)
  obtain ⟨_,_,_,_,_,st⟩ := agree (domain E B) (fun y z h k => I.1 z k y h)
    (fun σ hs => transfer σ (mt σ hs))
  obtain ⟨δ,hd,od,ld,lb⟩ := identify C I.1 st a cb
  have xb : sameSize E X B := ⟨f,gr,I.2.2.2.1,I.2.2.2.2.1⟩
  have db : setIncl E δ B := fun y h => ((hd y).mp h).1
  exact ⟨δ,B,od,ld,injectionTrans C.H (inclusionInjection C.H db)
    (injectionTrans C.H (sizeInjections C.H xb).2 ix),lb,(I.2.2.2.1 x).mpr ⟨x,fx⟩⟩

end PC2D1.FND06.CountableLevels
