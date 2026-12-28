import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Stationarity
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
namespace Reflection
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private selfCard selfCof from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private realOmegaSet realRegular from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
variable {V : Type w} [Nonempty V] {E : V → V → Prop} {M : Set V} {α : Type}
local notation "R" => (fun x y : M => E (Subtype.val x) (Subtype.val y))

private def Lim (e : V → V → Prop) (a : V) :=
  isOrdSet e a ∧ ¬ Omega.voidSet e a ∧ ¬ ∃ x, e x a ∧ Omega.nextSet e x a

private def ClubAt (e : V → V → Prop) (a c : V) :=
  Lim e a ∧ setIncl e c a ∧
  (∀ d, e d a → (Lim e d ∧ ∀ x, e x d → ∃ y, e y d ∧ e y c ∧ (e x y ∨ x = y)) → e d c) ∧
  Lim e a ∧ isCofinalIn e a c

private def Stat (e : V → V → Prop) (a s : V) :=
  Lim e a ∧ ∀ c, ClubAt e a c → ∃ x, e x c ∧ e x s

private theorem statReal (a s : α) (v : α → V) :
    @Formula.Realize L V (interpret E) α (Core.stationaryBelow a s) v ↔ Stat E (v a) (v s) := by
  let _ := interpret E
  simp only [Core.stationaryBelow,Core.club,Core.closed,Core.unbounded,Core.nonzeroLimit,
    Core.ordinalZero,Core.ordinalSucc,Core.empty,Core.successor,Core.unboundedBelow,
    Core.cofinalSubset,Core.ordinalLt,Core.subset,Core.ball,Core.bex,univClause,existClause,
    Formula.realize_inf,Formula.realize_imp,Formula.realize_iff,Formula.realize_not,
    Formula.realize_sup,memReal,eqReal,Hartogs.ro,Option.elim,and_assoc,Stat,ClubAt,Lim,
    Omega.voidSet,Omega.nextSet,isCofinalIn,setIncl]

private theorem cfReal (a b : α) (v : α → V) :
    @Formula.Realize L V (interpret E) α (Core.cofinality a b) v ↔ isCofinality E (v a) (v b) :=
  (cofinalRealize E v a b).2.1

omit [Nonempty V] in
private theorem down (tr : transitiveTarget E M) (a : M) (h : Lim E a.val) : Lim R a := by
  obtain ⟨⟨t,w,i,c,u⟩,ne,ns⟩ := h
  refine ⟨⟨fun x hx y hy => t _ hx _ hy,?_,fun x hx => i _ hx,?_,?_⟩,?_,?_⟩
  · rintro b sub ⟨x,hx⟩
    obtain ⟨y,hy,m⟩ := w b.val (fun z hz => sub ⟨z,tr hz b.property⟩ hz) ⟨x.val,hx⟩
    exact ⟨⟨y,tr hy b.property⟩,hy,fun z hz => m _ hz⟩
  · intro x hx y hy
    exact (c _ hx _ hy).imp Subtype.ext id
  · exact fun x hx y hy z hz => u _ hx _ hy _ hz
  · exact fun v => ne fun x hx => v ⟨x,tr hx a.property⟩ hx
  · rintro ⟨x,hx,n⟩
    apply ns
    refine ⟨x.val,hx,fun y => ⟨fun hy => ?_,fun hy => ?_⟩⟩
    · exact ((n ⟨y,tr hy a.property⟩).mp hy).imp_right (congrArg Subtype.val)
    · rcases hy with hy|rfl
      · exact (n ⟨y,tr hy x.property⟩).mpr (.inl hy)
      · exact hx

omit [Nonempty V] in
private theorem liftCof (tr : transitiveTarget E M) {a c : M} (o : isOrdSet E a.val)
    (h : isCofinalIn R a c) : isCofinalIn E a.val c.val := by
  refine ⟨o,fun x hx => h.2.1 ⟨x,tr hx c.property⟩ hx,?_⟩
  intro x hx
  obtain ⟨y,hy,l⟩ := h.2.2 ⟨x,tr hx a.property⟩ hx
  exact ⟨y.val,hy,l.imp_right (congrArg Subtype.val)⟩

omit [Nonempty V] in
private theorem liftClub (tr : transitiveTarget E M) {a c : M} (l : Lim E a.val)
    (h : ClubAt R a c) : ClubAt E a.val c.val := by
  have co := liftCof tr l.1 h.2.2.2.2
  refine ⟨l,co.2.1,?_,l,co⟩
  rintro d hd ⟨ld,ub⟩
  refine h.2.2.1 ⟨d,tr hd a.property⟩ hd ⟨down tr _ ld,?_⟩
  intro x hx
  obtain ⟨y,hy,cy,r⟩ := ub x.val hx
  exact ⟨⟨y,tr cy c.property⟩,hy,cy,r.imp_right Subtype.ext⟩

omit [Nonempty V] in
private theorem liftTwo (tr : transitiveTarget E M) {a b c : M} (h : twoSet R a b c) :
    twoSet E a.val b.val c.val := by
  intro x
  constructor
  · intro hx
    exact ((h ⟨x,tr hx c.property⟩).mp hx).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · rintro (rfl|rfl)
    · exact (h a).mpr (.inl rfl)
    · exact (h b).mpr (.inr rfl)

omit [Nonempty V] in
private theorem liftPair (tr : transitiveTarget E M) {x y z : M} (h : kuratowski R x y z) :
    kuratowski E x.val y.val z.val := by
  obtain ⟨s,hs,p,hp,hz⟩ := h
  exact ⟨s.val,liftTwo tr hs,p.val,liftTwo tr hp,liftTwo tr hz⟩

-- Transitivity lifts the pairs. Pair uniqueness rules out any additional external values.
private theorem liftSize (H : modelsZF E) (tr : transitiveTarget E M) {a b : M}
    (h : sameSize R a b) : sameSize E a.val b.val := by
  obtain ⟨f,g,r,i⟩ := h
  have up {x y : M} (v : graphValue R f x y) : graphValue E f.val x.val y.val := by
    obtain ⟨p,hp,t⟩ := v
    exact ⟨p.val,hp,liftPair tr t⟩
  have coord {x y : V} (v : graphValue E f.val x y) :
      ∃ u w : M, u.val = x ∧ w.val = y ∧ graphValue R f u w := by
    obtain ⟨p,hp,t⟩ := v
    let q : M := ⟨p,tr hp f.property⟩
    obtain ⟨u,_,w,l⟩ := g.2 q hp
    have e := (pairEquality E H _ _ _ _ _ _ (liftPair tr l) t).mp rfl
    exact ⟨u,w,e.1,e.2,q,hp,l⟩
  refine ⟨f.val,⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (g.1.1 ⟨x,tr hx a.property⟩).mp hx
      exact ⟨y.val,up hy⟩
    · rintro ⟨y,v⟩
      obtain ⟨u,w,rfl,rfl,l⟩ := coord v
      exact (g.1.1 u).mpr ⟨w,l⟩
  · intro x hx
    let u : M := ⟨x,tr hx a.property⟩
    obtain ⟨w,v,uniq⟩ := g.1.2 u hx
    refine ⟨w.val,up v,?_⟩
    intro y hy
    obtain ⟨u',w',e,rfl,l⟩ := coord hy
    have eu : u' = u := Subtype.ext e
    exact congrArg Subtype.val (uniq w' (eu ▸ l))
  · intro p hp
    obtain ⟨x,hx,y,l⟩ := g.2 ⟨p,tr hp f.property⟩ hp
    exact ⟨x.val,hx,y.val,liftPair tr l⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := (r ⟨y,tr hy b.property⟩).mp hy
      exact ⟨x.val,up hx⟩
    · rintro ⟨x,hx⟩
      obtain ⟨u,w,rfl,rfl,l⟩ := coord hx
      exact (r w).mpr ⟨u,l⟩
  · intro x y z hx hy
    obtain ⟨u,w,rfl,rfl,l⟩ := coord hx
    obtain ⟨u',w',rfl,e,l'⟩ := coord hy
    exact congrArg Subtype.val (i u u' w l ((show w' = w from Subtype.ext e) ▸ l'))

private theorem targetZF [Nonempty M] {j : V → M} (H : modelsZF E)
    (emb : classEmbedding E M j) : modelsZF R := by
  intro σ hσ
  have t := emb.2.2 (Formula.relabel (Empty.elim : Empty → Fin 0) σ) default
  simp only [Core.satisfies,Formula.realize_relabel] at t
  rw [Subsingleton.elim ((default : Fin 0 → V) ∘ (Empty.elim : Empty → Fin 0)) default,
    Subsingleton.elim ((j ∘ (default : Fin 0 → V)) ∘ (Empty.elim : Empty → Fin 0)) default] at t
  exact t.mp (H σ hσ)

-- The external cardinal of an internal cofinal set is at most its internal cardinal.
private theorem regularDown [Nonempty M] (H : modelsZF E) (ac : satisfies E choiceAx default)
    (tr : transitiveTarget E M) (hm : modelsZF R) (a : M) (l : Lim E a.val)
    (ini : isInitial E a.val) (reg : isCofinality E a.val a.val) :
    isCofinality R a a := by
  have oi := (down tr a l).1
  have ii : isInitial R a := ⟨oi,fun t ht s => ini.2 t.val ht (liftSize H tr s)⟩
  refine ⟨⟨a,selfCof oi,selfCard hm ii⟩,?_⟩
  rintro t ht ⟨c,co,ct⟩
  obtain ⟨m,⟨cm,_⟩,_⟩ := cardinalExists E H ac c.val
  have mt : E m t.val ∨ m = t.val := by
    have ot := (ordinalSegments E H _ _ l.1).2 ht
    rcases (ordinalComparison E H _ _ cm.1 ot).1 with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (cm.2.2 _ h (liftSize H tr ct.2.1)).elim
  have ma : E m a.val := mt.elim (fun h => l.1.1 _ ht _ h) (fun e => e.symm ▸ ht)
  exact reg.2 m ma ⟨c.val,liftCof tr l.1 co,cm⟩

private theorem reflectAux (E : V → V → Prop) (Z : ∀ σ ∈ ZFC, satisfies E σ default)
    (k s : V) (h : measurableCardinal E k) (hs : setIncl E s k) (st : Stat E k s) :
    ∃ a, E a k ∧ (∃ b, isCofinality E a b ∧ ∃ o, Omega.leastInductive E o ∧ E o b) ∧
      Stat E a s := by
  have H : modelsZF E := fun σ u => Z σ ((memZFC σ).mpr (.inr u))
  have ac := Z _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨ia,eqv,_⟩ := measurabilityEquivalences E Z k h.1
  obtain ⟨T,j,emb,crit⟩ := eqv.mp h
  let : Nonempty T := Nonempty.map j inferInstance
  let r := fun x y : T => E x.val y.val
  have moved := Seed.movedUp H emb crit
  let K : T := ⟨k,emb.1 moved (j k).property⟩
  have strong := ia h
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf,realRegular] at strong
  have reg := regularDown H ac emb.1 (targetZF H emb) K st.1 strong.1.1.1.1 strong.1.1.2
  obtain ⟨o,ho,ok⟩ := h.1.2
  have om := emb.2.2 (Core.omegaSet (0 : Fin 1)) (fun _ => o)
  simp only [Core.satisfies,realOmegaSet,Function.comp_apply] at om ho
  have small : r (j o) K := show E (j o).val k by rw [crit.2.2 o ok]; exact ok
  -- Testing against clubs below K reads only the trace of j(s) on K.
  have stat : Stat r K (j s) := by
    refine ⟨down emb.1 K st.1,?_⟩
    intro c hc
    have cc := liftClub emb.1 st.1 (a := K) (c := c) hc
    obtain ⟨x,hx,xs⟩ := st.2 c.val cc
    refine ⟨j x,?_,(classMap_mem (emb.2.2 _) x s).mp xs⟩
    show E (j x).val c.val
    rw [crit.2.2 x (hs _ xs)]
    exact hx
  have elem := emb.2.2 (Core.bex (0 : Fin 2)
    (Core.uncountableCofinality none ⊓ Core.stationaryBelow none (some 1))) ![k,s]
  simp only [Core.satisfies,Core.bex,Core.uncountableCofinality,Core.ordinalLt,
    existClause,Formula.realize_inf,memReal,statReal,cfReal,realOmegaSet,
    Option.elim,Function.comp_apply] at elem
  exact elem.mpr ⟨K,moved,⟨K,reg,j o,om.mp ho,small⟩,stat⟩

private theorem proveReflection : Specs.JointFoundations.FND02.measurableReflection_type.{w} := by
  intro V _ E Z k s h st
  let _ := interpret E
  simp only [Core.satisfies,Core.stationary,Core.reflects,Core.subset,Core.ball,Core.bex,
    Core.uncountableCofinality,Core.ordinalLt,univClause,existClause,Formula.realize_imp,
    Formula.realize_inf,memReal,statReal,cfReal,realOmegaSet,Hartogs.ro,Option.elim] at st ⊢
  exact ⟨⟨st.2.1.1,st.1⟩,reflectAux E Z k s h st.1 st.2⟩

end Reflection

theorem measurableReflection : Specs.JointFoundations.FND02.measurableReflection_type.{w} :=
  Reflection.proveReflection

end JointFoundations.FND02
