import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CompleteFilters
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallUnions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private extSet two power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private realCard selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private Arithmetic.uniform Arithmetic.chooseInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02

namespace Complete
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {k o a b X F U P l f : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

private structure Context (E : M → M → Prop) (k o : M) : Prop where
  zf : modelsZF E
  ac : satisfies E choiceAx default
  init : isInitial E k
  omega : Omega.leastInductive E o
  lt : E o k
  reg : isCofinality E k k

private theorem sm : sizeBelow E a k ↔ ∃ t, isCardOf E a t ∧ E t k := by
  unfold sizeBelow measureCardinality
  simp only [fun t => (sizeRealize E (fun i : Bool => if i then t else a) false true).2.1]
  exact exists_congr fun _ => and_comm

private theorem below (C : Context E k o) (i : injectsInto E a b) (hb : E b k) :
    sizeBelow E a k := by
  obtain ⟨t,⟨ht,_⟩,_⟩ := cardinalExists E C.zf C.ac a
  refine sm.mpr ⟨t,ht,?_⟩
  by_contra h
  have sub : setIncl E k t := by
    have r := ordinalComparison E C.zf k t C.init.1 ht.1
    apply r.2.2.2.1.mpr
    rcases r.1 with e|e|e
    · exact .inl e
    · exact .inr e
    · exact (h e).elim
  exact C.init.2 b hb (cantorBernstein E C.zf k b
    (injectionTrans C.zf (inclusionInjection C.zf sub)
      (injectionTrans C.zf (sizeInjections C.zf ht.2.1).2 i))
    (inclusionInjection C.zf (C.init.1.1 b hb)))

private theorem smaller (C : Context E k o) (i : injectsInto E a b) (hb : sizeBelow E b k) :
    sizeBelow E a k := by
  obtain ⟨t,ht,lt⟩ := sm.mp hb
  exact below C (injectionTrans C.zf i (sizeInjections C.zf ht.2.1).1) lt

private theorem smallPair (C : Context E k o) (x y : M) (h : twoSet E x y a) :
    sizeBelow E a k := by
  obtain ⟨z,hz,empty⟩ := C.omega.1.1
  obtain ⟨u,hu,succ⟩ := C.omega.1.2 z hz
  have ne : z ≠ u := fun e => empty z (e.symm ▸ (succ z).mpr (.inr rfl) : E z z)
  let R := fun t i => (t = x ∧ i = z) ∨ (t = y ∧ i = u)
  apply below C _ C.lt
  refine Arithmetic.chooseInj C.zf C.ac a o R (n := 4)
    ((Core.eq v1 (↑₂ 0) ⊓ Core.eq v0 (↑₂ 1)) ⊔ (Core.eq v1 (↑₂ 2) ⊓ Core.eq v0 (↑₂ 3)))
    ![x,z,y,u] ?_ ?_ ?_
  · intro t i
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,Formula.realize_sup,Formula.realize_inf,eqReal,Option.elim]
    rfl
  · intro t ht
    rcases (h t).mp ht with e|e
    · exact ⟨z,hz,.inl ⟨e,rfl⟩⟩
    · exact ⟨u,hu,.inr ⟨e,rfl⟩⟩
  · rintro t s i _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨rfl,e⟩|⟨rfl,e⟩)
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · rfl

private theorem smallRange (C : Context E k o) (hf : graphOn E f a) (ha : sizeBelow E a k)
    (hr : isRange E f b) : sizeBelow E b k := by
  apply smaller C _ ha
  refine Arithmetic.chooseInj C.zf C.ac b a (fun y x => graphValue E f x y)
    (Core.eval (↑₂ (0 : Fin 1)) v0 v1) (fun _ => f) (fun _ _ => realEval _ _ _ _) ?_ ?_
  · intro y hy
    obtain ⟨x,h⟩ := (hr y).mp hy
    exact ⟨x,(hf.1.1 x).mpr ⟨y,h⟩,h⟩
  · exact fun y z x _ _ h g => (hf.1.2 x ((hf.1.1 x).mpr ⟨y,h⟩)).unique h g

private def Covers (R : M → M → Prop) (E : M → M → Prop) (a t : M) :=
  ∀ x, R t x → E x a

private def Directed (E : M → M → Prop) (k T : M) (R : M → M → Prop) :=
  ∀ A, boolSubset E A T → sizeBelow E A k →
    ∃ t, E t T ∧ ∀ u, E u A → ∀ x, R t x → R u x

private def Generates (E : M → M → Prop) (T X F : M) (R : M → M → Prop) :=
  ∀ a, E a F ↔ boolSubset E a X ∧ ∃ t, E t T ∧ Covers R E a t

private theorem generate (C : Context E k o) (T X : M) (R : M → M → Prop)
    {n : ℕ} (p : Form (Option (Option (Fin n)))) (v : Fin n → M)
    (spec : ∀ a t, instanceRel E p v a t ↔ Covers R E a t)
    (top : ∃ t, E t T) (into : ∀ t, E t T → Covers R E X t)
    (proper : ∀ t, E t T → ∃ x, R t x) (dir : Directed E k T R) :
    ∃ F, Generates E T X F R ∧ properPowerFilter E X F ∧ kappaComplete E k X F := by
  obtain ⟨B,hB⟩ := power C.zf X
  let r : Option (Option (Fin n)) → Option (Option (Fin (n+1))) :=
    Option.map (Option.map Fin.succ)
  obtain ⟨F,hF⟩ := cut C.zf B (fun a => ∃ t, E t T ∧ Covers R E a t)
    (bex (some 0) (Formula.relabel r p)) (Fin.cons T v) (by
      intro a
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,Formula.realize_relabel,
        Option.elim,Fin.cons_zero]
      apply exists_congr
      intro t
      apply and_congr_right'
      rw [← spec]
      unfold instanceRel Core.satisfies
      apply Iff.of_eq
      apply congrArg (Formula.Realize p)
      funext i
      rcases i with _|(_|i)
      · rfl
      · rfl
      · simp [r])
  have gen : Generates E T X F R := fun a => (hF a).trans (and_congr_left' (hB a))
  have sub := fun a (ha : E a F) => ((gen a).mp ha).1
  have complete : kappaComplete E k X F := by
    intro A hA small
    obtain ⟨g,hg,vals⟩ := Arithmetic.uniform C.zf C.ac A T (Covers R E) p v spec
      (fun a ha => ((gen a).mp (hA a ha)).2)
    obtain ⟨D,hD,_⟩ := existsRange E C.zf g
    have inc : boolSubset E D T := by
      intro t ht
      obtain ⟨a,h⟩ := (hD t).mp ht
      exact (vals a t h).1
    obtain ⟨t,ht,low⟩ := dir D inc (smallRange C hg small hD)
    obtain ⟨b,hb⟩ := cut C.zf X (fun x => ∀ a, E a A → E x a)
      (ball (some (0 : Fin 1)) (Core.mem v1 v0)) (fun _ => A) (by
        intro x
        let _ := interpret E
        simp only [Core.satisfies,Core.ball,univClause,Formula.realize_imp,memReal,Option.elim])
    refine ⟨b,(gen b).mpr ⟨fun x hx => ((hb x).mp hx).1,t,ht,?_⟩,hb⟩
    intro x hx
    refine (hb x).mpr ⟨into t ht x hx,fun a ha => ?_⟩
    obtain ⟨u,hu,_⟩ := hg.1.2 a ha
    exact (vals a u hu).2 x (low u ((hD u).mpr ⟨a,hu⟩) x hx)
  obtain ⟨t,ht⟩ := top
  refine ⟨F,gen,⟨⟨sub,(gen X).mpr ⟨fun _ h => h,t,ht,into t ht⟩,?_,?_⟩,?_⟩,complete⟩
  · intro a b ha hb hab
    obtain ⟨_,u,hu,c⟩ := (gen a).mp ha
    exact (gen b).mpr ⟨hb,u,hu,fun x h => hab x (c x h)⟩
  · intro a b ha hb
    obtain ⟨d,hd⟩ := two C.zf a b
    have sd : boolSubset E d F := by
      intro u hu
      rcases (hd u).mp hu with rfl|rfl
      · exact ha
      · exact hb
    obtain ⟨c,hc,eq⟩ := complete d sd (smallPair C a b hd)
    refine ⟨c,hc,fun x => (eq x).trans ⟨fun h =>
      ⟨h.2 a ((hd a).mpr (.inl rfl)),h.2 b ((hd b).mpr (.inr rfl))⟩,?_⟩⟩
    rintro ⟨u,w⟩
    refine ⟨sub a ha x u,fun y hy => ?_⟩
    rcases (hd y).mp hy with rfl|rfl
    · exact u
    · exact w
  · intro a ha
    obtain ⟨_,u,hu,c⟩ := (gen a).mp ha
    obtain ⟨x,hx⟩ := proper u hu
    exact ⟨x,c x hx⟩

private theorem cone (C : Context E k o) (l : M) :
    ∃ P F, smallSubsetSpace E k l P ∧ properPowerFilter E P F ∧ kappaComplete E k P F ∧
      ∀ i, E i l → ∃ B, E B F ∧ ∀ s, E s B ↔ E s P ∧ E i s := by
  obtain ⟨B,hB⟩ := power C.zf l
  obtain ⟨P,hP⟩ := cut C.zf B (fun a => sizeBelow E a k)
    (bex (some (0 : Fin 1)) (Core.cardinalOf v1 v0)) (fun _ => k) (by
      intro a
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realCard,Option.elim]
      exact (exists_congr fun _ => and_comm).trans sm.symm)
  have space : smallSubsetSpace E k l P := fun s => (hP s).trans (and_congr_left' (hB s))
  let R := fun t s => E s P ∧ boolSubset E t s
  have dir : Directed E k P R := by
    intro A sub small
    obtain ⟨g,hg,vals⟩ := Arithmetic.uniform C.zf C.ac A P (fun x y => x = y)
      (Core.eq v1 v0) (fun _ : Fin 1 => k) (fun _ _ => Iff.rfl)
      (fun x hx => ⟨x,sub x hx,rfl⟩)
    obtain ⟨u,hu,su⟩ := (smallUnions E C.zf C.ac k o C.init C.omega
      (C.init.1.1 o C.lt) C.reg A g hg (sm.mp small)
      (fun j a h => sm.mp (((space a).mp (vals j a h).1).2))).2
    refine ⟨u,(space u).mpr ⟨?_,sm.mpr su⟩,?_⟩
    · intro x hx
      obtain ⟨j,a,h,ha⟩ := (hu x).mp hx
      exact ((space a).mp (vals j a h).1).1 x ha
    · intro a ha s hs
      obtain ⟨b,hb,_⟩ := hg.1.2 a ha
      obtain rfl := (vals a b hb).2
      exact ⟨hs.1,fun x hx => hs.2 x ((hu x).mpr ⟨_,_,hb,hx⟩)⟩
  obtain ⟨z,_,hz⟩ := C.omega.1.1
  have ez (b : M) : setIncl E z b := fun x hx => (hz x hx).elim
  have zp := (space z).mpr ⟨ez l,below C (inclusionInjection C.zf (ez o)) C.lt⟩
  let p : Form (Option (Option (Fin 1))) :=
    univ ((Core.mem v0 (↑₃ 0) ⊓ Core.subset v1 v0).imp (Core.mem v0 v2))
  have spec (a t) : instanceRel E p (fun _ => P) a t ↔ Covers R E a t := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,Core.subset,Core.ball,univClause,Formula.realize_imp,
      Formula.realize_inf,memReal,Option.elim,Covers,R,boolSubset]
  obtain ⟨F,gen,proper,comp⟩ := generate C P P R p _ spec ⟨z,zp⟩
    (fun _ _ _ h => h.1) (fun t ht => ⟨t,ht,fun _ h => h⟩) dir
  refine ⟨P,F,space,proper,comp,?_⟩
  intro i hi
  obtain ⟨t,ht⟩ := two C.zf i i
  have tp := (space t).mpr ⟨fun x hx => (or_self_iff.mp ((ht x).mp hx)) ▸ hi,
    smallPair C i i ht⟩
  obtain ⟨D,hD⟩ := cut C.zf P (E i) (Core.mem (some (0 : Fin 1)) v0)
    (fun _ => i) (fun _ => Iff.rfl)
  exact ⟨D,(gen D).mpr ⟨fun s hs => ((hD s).mp hs).1,t,tp,fun s hs =>
    (hD s).mpr ⟨hs.1,hs.2 i ((ht i).mpr (.inl rfl))⟩⟩,hD⟩

private theorem directedOf (comp : kappaComplete E k P U) (R : M → M → Prop)
    (mono : ∀ t u, boolSubset E t u → ∀ x, R t x → R u x) : Directed E k U R := by
  intro A sub small
  obtain ⟨t,ht,h⟩ := comp A sub small
  exact ⟨t,ht,fun u hu => mono t u (fun x hx => ((h x).mp hx).2 u hu)⟩

-- A subset meeting every member of a maximal filter belongs to it.
private theorem meets (C : Context E k o) (ul : powerUltrafilter E P U)
    (comp : kappaComplete E k P U) (sub : boolSubset E b P)
    (hit : ∀ t, E t U → ∃ x, E x t ∧ E x b) : E b U := by
  let R := fun t x => E x t ∧ E x b
  let p : Form (Option (Option (Fin 1))) :=
    univ ((Core.mem v0 v1 ⊓ Core.mem v0 (↑₃ 0)).imp (Core.mem v0 v2))
  have spec (a t) : instanceRel E p (fun _ => b) a t ↔ Covers R E a t := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,univClause,Formula.realize_imp,
      Formula.realize_inf,memReal,Option.elim,Covers,R]
  have top := ul.1.1.2.1
  obtain ⟨V,gen,pr,_⟩ := generate C U P R p _ spec ⟨P,top⟩
    (fun _ _ x h => sub x h.2) hit
    (directedOf comp R (fun _ _ s x h => ⟨s x h.1,h.2⟩))
  have eq := ul.2 V pr (fun a ha =>
    (gen a).mpr ⟨ul.1.1.1 a ha,a,ha,fun _ h => h.1⟩)
  exact eq ▸ (show E b V from (gen b).mpr ⟨sub,P,top,fun _ h => h.2⟩)

private def imageRel (E : M → M → Prop) (f t y : M) :=
  ∃ x, E x t ∧ graphValue E f x y

private theorem push (C : Context E k o) (ul : powerUltrafilter E P U)
    (comp : kappaComplete E k P U) (hf : graphOn E f P)
    (into : ∀ x y, graphValue E f x y → E y X) :
    ∃ V, powerUltrafilter E X V ∧ kappaComplete E k X V ∧
      Generates E U X V (imageRel E f) := by
  let R := imageRel E f
  let p : Form (Option (Option (Fin 1))) :=
    univ ((bex v1 (Core.eval (↑₄ 0) v0 v1)).imp (Core.mem v0 v2))
  have spec (a t) : instanceRel E p (fun _ => f) a t ↔ Covers R E a t := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,Core.bex,univClause,existClause,Formula.realize_imp,
      Formula.realize_inf,memReal,realEval,Option.elim,Covers,R,imageRel]
  have inside (t) (_ : E t U) : Covers R E X t := by
    rintro y ⟨x,_,h⟩
    exact into x y h
  have ne (t) (ht : E t U) : ∃ y, R t y := by
    obtain ⟨x,hx⟩ := ul.1.2 t ht
    obtain ⟨y,h⟩ := (hf.1.1 x).mp (ul.1.1.1 t ht x hx)
    exact ⟨y,x,hx,h⟩
  have dir : Directed E k U R := by
    apply directedOf comp
    rintro t u s y ⟨x,hx,h⟩
    exact ⟨x,s x hx,h⟩
  obtain ⟨V,gen,pr,cv⟩ := generate C U X R p _ spec ⟨P,ul.1.1.2.1⟩ inside ne dir
  refine ⟨V,⟨pr,?_⟩,cv,gen⟩
  intro W hw sub
  apply extSet C.zf
  intro a
  refine ⟨?_,sub a⟩
  intro ha
  obtain ⟨b,hb⟩ := cut C.zf P (fun x => ∃ y, E y a ∧ graphValue E f x y)
    (bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v1 v0)) ![a,f] (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
      rfl)
  refine (gen a).mpr ⟨hw.1.1 a ha,b,meets C ul comp (fun x hx => ((hb x).mp hx).1) ?_,?_⟩
  · intro t ht
    obtain ⟨d,hd⟩ := cut C.zf X (R t)
      (bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v0 v1)) ![t,f] (by
        intro y
        let _ := interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
        rfl)
    have dv := (gen d).mpr ⟨fun y hy => ((hd y).mp hy).1,t,ht,
      fun y h => (hd y).mpr ⟨inside t ht y h,h⟩⟩
    obtain ⟨c,hc,h⟩ := hw.1.2.2.2 a d ha (sub d dv)
    obtain ⟨y,hy⟩ := hw.2 c hc
    obtain ⟨ya,yd⟩ := (h y).mp hy
    obtain ⟨_,x,hx,g⟩ := (hd y).mp yd
    exact ⟨x,hx,(hb x).mpr ⟨ul.1.1.1 t ht x hx,y,ya,g⟩⟩
  · rintro y ⟨x,hx,g⟩
    obtain ⟨xp,z,hz,h⟩ := (hb x).mp hx
    exact (hf.1.2 x xp).unique h g ▸ hz

private theorem indexSet (C : Context E k o) (F : M) :
    ∃ l, isInitial E l ∧ setIncl E k l ∧ injectsInto E F l := by
  obtain ⟨m,⟨hm,im⟩,_⟩ := cardinalExists E C.zf C.ac F
  have inj := (sizeInjections C.zf hm.2.1).1
  rcases (ordinalComparison E C.zf k m C.init.1 im.1).1 with h|h|h
  · exact ⟨m,im,im.1.1 k h,inj⟩
  · subst m
    exact ⟨k,C.init,fun _ e => e,inj⟩
  · exact ⟨k,C.init,fun _ e => e,injectionTrans C.zf inj
      (inclusionInjection C.zf (C.init.1.1 m h))⟩

private theorem extend (C : Context E k o) (pr : properPowerFilter E X F)
    (comp : kappaComplete E k X F) (idx : injectsInto E F l)
    (fine : fineUltrafilter E k l P U) (cu : kappaComplete E k P U) :
    ∃ V, powerUltrafilter E X V ∧ kappaComplete E k X V ∧ boolSubset E F V := by
  obtain ⟨g,hg,into,inj⟩ := idx
  let R := fun s x => ∀ a i, graphValue E g a i → E i s → E x a
  let p : Form (Option (Option (Fin 1))) :=
    univ (univ ((Core.eval (↑₄ 0) v1 v0).imp ((Core.mem v0 v3).imp (Core.mem v2 v1))))
  have spec (s x) : instanceRel E p (fun _ => g) s x ↔ R s x := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,univClause,Formula.realize_imp,
      memReal,realEval,Option.elim,R]
  have total (s) (hs : E s P) : ∃ x, E x X ∧ R s x := by
    obtain ⟨A,hA⟩ := cut C.zf F (fun a => ∃ i, E i s ∧ graphValue E g a i)
      (bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v1 v0)) ![s,g] (by
        intro a
        let _ := interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
        rfl)
    have emb : injectsInto E A s := by
      refine Arithmetic.chooseInj C.zf C.ac A s (graphValue E g)
        (Core.eval (↑₂ (0 : Fin 1)) v1 v0) (fun _ => g) (fun _ _ => realEval _ _ _ _)
        (fun a ha => ((hA a).mp ha).2) (fun a b i _ _ => inj a b i)
    obtain ⟨b,hb,h⟩ := comp A (fun a ha => ((hA a).mp ha).1)
      (smaller C emb (((fine.1 s).mp hs).2))
    obtain ⟨x,hx⟩ := pr.2 b hb
    obtain ⟨xx,all⟩ := (h x).mp hx
    exact ⟨x,xx,fun a i e hi => all a ((hA a).mpr ⟨(hg.1.1 a).mpr ⟨i,e⟩,i,hi,e⟩)⟩
  obtain ⟨f,hf,vals⟩ := Arithmetic.uniform C.zf C.ac P X R p _ spec total
  obtain ⟨V,uv,cv,gen⟩ := push C fine.2.1 cu hf (fun x y h => (vals x y h).1)
  refine ⟨V,uv,cv,?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := (hg.1.1 a).mp ha
  obtain ⟨B,hB,h⟩ := fine.2.2 i (into a i hi)
  refine (gen a).mpr ⟨pr.1.1 a ha,B,hB,?_⟩
  rintro x ⟨s,hs,e⟩
  exact (vals s x e).2 a i hi (((h s).mp hs).2)

end Complete

theorem completeFilters : Specs.JointFoundations.FND02.completeFilters_type.{w} := by
  intro M _ E H ac k unc reg
  obtain ⟨hk,o,ho,lt⟩ := unc
  have init : isInitial E k := (sizeRealize E (fun _ : Unit => k) () ()).2.2.1.mp hk
  have om : Omega.leastInductive E o := by
    let _ := interpret E
    simp only [Core.satisfies,Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,
      Core.successor,Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,
      Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim] at ho
    exact ho
  have C : Complete.Context E k o := ⟨H,ac,init,om,lt,reg⟩
  constructor
  · intro extend l _ _
    obtain ⟨P,F,space,pr,cf,cones⟩ := Complete.cone C l
    obtain ⟨U,ul,cu,sub⟩ := extend P F pr cf
    refine ⟨P,U,⟨space,ul,?_⟩,cu⟩
    intro i hi
    obtain ⟨B,hB,h⟩ := cones i hi
    exact ⟨B,sub B hB,h⟩
  · intro fine X F pr cf
    obtain ⟨l,il,sub,idx⟩ := Complete.indexSet C F
    obtain ⟨P,U,ul,cu⟩ := fine l il sub
    exact Complete.extend C pr cf idx ul cu

end JointFoundations.FND02
