import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Condensation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SkolemHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LevelSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Truth Core.Constructible Core.Absolute Core.Canonical Codes Codes.Grid
open private extSet two power graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut seqIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
namespace GCHProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o k a b t X f B : M}
  {D : Machine E o} {P : Programs}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))

theorem adjoin (h : Hull.Bound E o k) (small : injectsInto E b k)
    (bt : incl E b t) (at' : E a t) :
    ∃ p, incl E p t ∧ injectsInto E p k ∧ incl E b p ∧ E a p := by
  obtain ⟨z,hz,zero⟩ := h.ho.1.1
  obtain ⟨u,hu,one⟩ := h.ho.1.2 z hz
  have ne : u ≠ z := fun e => zero z (e ▸ (one z).mpr (.inr rfl))
  let R := fun j x => (j = z → x = a) ∧ (j ≠ z → E x b)
  let φ : Form (Option (Option (Fin 3))) :=
    ((Core.eq v1 (u2 0)).imp (Core.eq v0 (u2 1))) ⊓
      ((Core.eq v1 (u2 0)).not.imp (Core.mem v0 (u2 2)))
  have sp (j x) : instanceRel E φ ![z,a,b] j x ↔ R j x := by
    simp only [instanceRel,φ,sat_inf,sat_imp,sat_eq,sat_not,memClause,Option.elim]
    rfl
  have sm (j) (_ : E j o) : Hull.Small E k (R j) := by
    by_cases e : j = z
    · obtain ⟨s,hs⟩ := two h.H a a
      have eq (x) (hx : E x s) := ((hs x).mp hx).elim id id
      refine ⟨s,?_,fun x hx => (hs x).mpr (.inl (hx.1 e))⟩
      exact (buildInjection h.H s k (fun _ y => y = z)
        (Core.eq v0 (u2 (0 : Fin 1))) (fun _ => z) (fun _ _ => Iff.rfl)
        (fun _ _ => ⟨z,rfl,fun _ l => l⟩) (fun _ _ _ l => l.symm ▸ h.le z hz)
        (fun x y _ hx hy _ _ => (eq x hx).trans (eq y hy).symm)).1
    exact ⟨b,small,fun _ hx => hx.2 e⟩
  obtain ⟨s,hs,sub⟩ := Hull.smallEx h t (inclusionInjection h.H h.le) R φ ![z,a,b] sp sm
  obtain ⟨p,hp⟩ := cut h.H s (fun x => E x t) (k := 1) (Core.mem none (some 0))
    ![t] (fun _ => Iff.rfl)
  refine ⟨p,fun x hx => ((hp x).mp hx).2,
    injectionTrans h.H (inclusionInjection h.H fun x hx => ((hp x).mp hx).1) hs,?_,?_⟩
  · intro x hx
    exact (hp x).mpr ⟨sub x ⟨bt x hx,u,hu,fun l => (ne l).elim,fun _ => hx⟩,bt x hx⟩
  exact (hp a).mpr ⟨sub a ⟨at',z,hz,fun _ => rfl,fun l => (l rfl).elim⟩,at'⟩

theorem fixed (H : modelsZF E) (ok : isOrdSet E k) (kx : incl E k X)
    (iso : Collapse.iso E (fun x => E x X) E (fun z => E z B) (graphValue E f))
    (ax : E a X) (ak : incl E a k) : E a B := by
  obtain ⟨tr,dom,fn,ran,_,rel⟩ := iso
  have fix (x) (hx : E x X) (sub : incl E x X)
      (ih : ∀ y, E y x → graphValue E f y y) : graphValue E f x x := by
    obtain ⟨z,hz,_⟩ := fn x hx
    have eq : z = x := by
      apply extSet H
      intro y
      constructor
      · intro hy
        obtain ⟨v,hv⟩ := (ran y).mp (tr z ((ran z).mpr ⟨x,hz⟩) y hy)
        have vx := (rel v x y z hv hz).mpr hy
        exact (fn v (dom v y hv)).unique hv (ih v vx) ▸ vx
      exact fun hy => (rel y x y z (ih y hy) hz).mp hy
    exact eq ▸ hz
  obtain ⟨s,hs⟩ := cut H k (fun x => ¬ graphValue E f x x) (k := 1)
    (Core.eval (some 0) none none).not ![f] (fun _ => sat_not .. |>.trans (not_congr (sat_eval ..)))
  have all (x) (hx : E x k) : graphValue E f x x := by
    by_contra bad
    obtain ⟨i,hi,min⟩ := ok.2.1 s (fun y hy => ((hs y).mp hy).1)
      ⟨x,(hs x).mpr ⟨hx,bad⟩⟩
    obtain ⟨ik,no⟩ := (hs i).mp hi
    apply no
    apply fix i (kx i ik) (fun y hy => kx y (ok.1 i ik y hy))
    intro y hy
    by_contra n
    exact min y ((hs y).mpr ⟨ok.1 i ik y hy,n⟩) hy
  exact (ran a).mpr ⟨a,fix a ax (fun y hy => kx y (ak y hy)) (fun y hy => all y (ak y hy))⟩

set_option maxHeartbeats 800000 in
theorem subsetLevel {F : Finset L.Sentence} {l m : M}
    (C : Context D P) (h : Hull.Bound E o k)
    (cover : ∀ x, ∃ i n, level E P false false k i n ∧ E x n)
    (sel : Condensation.Selected E P F)
    (succ : isSuccessorCardinal E k l) (lm : level E P false false k l m)
    (ak : setIncl E a k) : E a m := by
  obtain ⟨p,hp⟩ := two C.H k a
  obtain ⟨i,n,hn,pn⟩ := cover p
  have L := hierarchyLaws C false false k
  obtain ⟨θ,t,gt,_,_,ht,_,cond⟩ := sel i (L.2.1 i n hn).1
  have facts := L.2.1 θ t ((Condense.changeArg C i k θ t).mp ht)
  have pt := (facts.2.2.2.1 i n gt hn).1 p pn
  have kt := facts.2.1 p pt k ((hp k).mpr (.inl rfl))
  have at' := facts.2.1 p pt a ((hp a).mpr (.inr rfl))
  obtain ⟨q,qt,iq,kq,k'⟩ := adjoin h
    (inclusionInjection C.H (a := k) fun _ hx => hx) (facts.2.1 k kt) kt
  obtain ⟨r,rt,ir,qr,ar⟩ := adjoin h iq qt at'
  obtain ⟨e,ok,me,_⟩ := setSatGuard E C.H o C.ho D P C.Lw C.R t (fun no => no k kt)
  obtain ⟨X,rx,ix,d,s,ag,_⟩ := skolemHull E C.H h.ac o C.ho D P C.Lw C.R
    t e ok k h.hk h.le r rt ir
  have xt := s.2.2.1
  have el : Core.elementaryMembership E P X t := by
    apply (elementaryMembership_iff E C.H o C.ho D P C.Lw C.R X t).mpr
    refine ⟨xt,d,e,⟨s.1,?_⟩,⟨ok,me⟩,ag⟩
    intro x y hx hy
    exact ((s.2.2.2 x hx).2 y hy).trans (me x y (xt x hx) (xt y hy))
  obtain ⟨B,f,δ,gr,iso,heightB,od,_,_,lb,_⟩ := cond X el
  have ab := fixed C.H h.hk.1 (fun x hx => rx x (qr x (kq x hx))) iso (rx a ar) ak
  have xb : sameSize E X B := ⟨f,gr,iso.2.2.2.1,iso.2.2.2.2.1⟩
  have db : setIncl E δ B := fun x hx => ((heightB x).mp hx).1
  have dl := ((successorBounds E C.H k l succ).2.2 δ).mpr
    ⟨od,injectionTrans C.H (inclusionInjection C.H db)
      (injectionTrans C.H (sizeInjections C.H xb).2 ix)⟩
  exact ((L.2.1 l m lm).2.2.2.1 δ B dl ((Condense.changeArg C i k δ B).mp lb)).1 a ab

variable {z u d p s : M}

omit [Nonempty M] in
theorem binary (zero : voidSet E z) (one : nextSet E z u) (two' : nextSet E u d) :
    ∀ x, E x d ↔ x = z ∨ x = u := by
  intro x
  rw [two' x,one x,or_iff_right (zero x)]

theorem initialTwo (H : modelsZF E) (ho : leastInductive E o) (hd : E d o)
    (zero : voidSet E z) (one : nextSet E z u) (two' : nextSet E u d) :
    isInitial E d := by
  have bin := binary zero one two'
  refine ⟨ordMember (Verify.omegaOrd H ho) hd,?_⟩
  rintro t ht ⟨f,hf,r,j⟩
  obtain ⟨x,hx⟩ := (hf.1.1 z).mp ((bin z).mpr (.inl rfl))
  obtain ⟨y,hy⟩ := (hf.1.1 u).mp ((bin u).mpr (.inr rfl))
  have single (v) (hv : E v t) : v = z := by
    rcases (bin t).mp ht with e|e
    · exact (zero v (e ▸ hv)).elim
    exact ((one v).mp (e ▸ hv)).resolve_left (zero v)
  have xy := (single x ((r x).mpr ⟨z,hx⟩)).trans (single y ((r y).mpr ⟨u,hy⟩)).symm
  have zu := j z u x hx (xy.symm ▸ hy)
  exact zero z (zu.symm ▸ (one z).mpr (.inr rfl))

set_option maxHeartbeats 600000 in
theorem characteristic (H : modelsZF E) (zero : voidSet E z) (one : nextSet E z u)
    (two' : nextSet E u d) (hp : ∀ x, E x p ↔ setIncl E x k)
    (hs : ∀ f, E f s ↔ finiteSeq E d k f) : sameSize E s p := by
  have bin := binary zero one two'
  have ne : z ≠ u := fun e => zero z (e.symm ▸ (one z).mpr (.inr rfl))
  let R := fun f a => ∀ x, E x a ↔ E x k ∧ graphValue E f x u
  let φ : Form (Option (Option (Fin 2))) := Core.univ
    ((Core.mem v0 v1).iff (Core.mem v0 (u3 0) ⊓ Core.eval v2 v0 (u3 1)))
  have sp (f a) : instanceRel E φ ![k,u] f a ↔ R f a := by
    simp only [φ,instanceRel,sat_all,sat_iff,sat_inf,memClause,sat_eval,Option.elim]
    rfl
  have fn (f) (_ : E f s) : ∃! a, R f a := by
    obtain ⟨a,ha⟩ := cut H k (fun x => graphValue E f x u) (k := 2)
      (Core.eval (some 0) none (some 1)) ![f,u] (fun _ => sat_eval ..)
    exact ⟨a,ha,fun b hb => extSet H fun x => (hb x).trans (ha x).symm⟩
  have into (f a) (_ : E f s) (r : R f a) := (hp a).mpr (fun x hx => ((r x).mp hx).1)
  have transfer {f g a} (hf : E f s) (hg : E g s) (r : R f a) (q : R g a)
      (x y) (v : graphValue E f x y) : graphValue E g x y := by
    obtain ⟨F,L⟩ := (hs f).mp hf
    obtain ⟨G,T⟩ := (hs g).mp hg
    have hx := (F.1.1 x).mpr ⟨y,v⟩
    rcases (bin y).mp (L x y v) with rfl|rfl
    · obtain ⟨w,hw⟩ := (G.1.1 x).mp hx
      rcases (bin w).mp (T x w hw) with e|e
      · exact e ▸ hw
      exact (ne ((F.1.2 x hx).unique v (((r x).mp
        ((q x).mpr ⟨hx,e ▸ hw⟩)).2))).elim
    exact ((q x).mp ((r x).mpr ⟨hx,v⟩)).2
  have inj (f g a) (hf : E f s) (hg : E g s) (r : R f a) (q : R g a) : f = g :=
    graphExt H ((hs f).mp hf).1 ((hs g).mp hg).1 fun x y =>
      ⟨transfer hf hg r q x y,transfer hg hf q r x y⟩
  apply (buildInjection H s p R φ ![k,u] sp fn into inj).2
  intro a ha
  let ψ : Form (Option (Option (Fin 3))) :=
    (Core.mem v1 (u2 0) ⊓ Core.eq v0 (u2 1)) ⊔
    ((Core.mem v1 (u2 0)).not ⊓ Core.eq v0 (u2 2))
  have test (x y) : instanceRel E ψ ![a,u,z] x y ↔
      (E x a ∧ y = u) ∨ (¬ E x a ∧ y = z) := by
    simp only [ψ,instanceRel,sat_or,sat_inf,sat_not,memClause,sat_eq,Option.elim]
    rfl
  have single (x) (_ : E x k) : ∃! y, instanceRel E ψ ![a,u,z] x y := by
    simp only [test]
    by_cases e : E x a <;> simp [e]
  obtain ⟨f,⟨hf,v⟩,_⟩ := exactGraph E H ψ ![a,u,z] k single
  simp only [test] at v
  refine ⟨f,(hs f).mpr ⟨hf,fun x y hy => (bin y).mpr ?_⟩,?_⟩
  · exact (((v x y).mp hy).2.imp And.right And.right).symm
  intro x
  rw [v]
  exact ⟨fun h => ⟨(hp a).mp ha x h,(hp a).mp ha x h,.inl ⟨h,rfl⟩⟩,
    fun h => (h.2.2.resolve_right (fun e => ne e.2.symm)).1⟩

theorem functionSpec {α : Type} (v : α → M) (i j r : α)
    (hs : ∀ f, E f (v r) ↔ finiteSeq E (v j) (v i) f) :
    Core.satisfies E (Core.functionSet i j r) v := by
  rw [Core.functionSet,sat_all]
  intro f
  rw [sat_iff,sat_inf]
  change E f (v r) ↔ _
  rw [hs]
  have graph {β : Type} (s : β → M) (x y : β) :
      Core.satisfies E (Core.functionGraph x y) s ↔ graphOn E (s x) (s y) :=
    (graphFormulas E s x y x).2.2.1
  simp only [graph,Core.ball,Core.bex,sat_all,sat_imp,memClause,sat_ex,sat_inf,sat_eval,Option.elim]
  apply and_congr_right
  intro hf
  constructor
  · intro h x hx
    obtain ⟨y,hy⟩ := (hf.1.1 x).mp hx
    exact ⟨y,h x y hy,hy⟩
  intro h x y hy
  have hx := (hf.1.1 x).mpr ⟨y,hy⟩
  obtain ⟨w,hw,vw⟩ := h x hx
  exact (hf.1.2 x hx).unique vw hy ▸ hw

theorem twoPowerOfBound {α : Type} (v : α → M) (i j : α)
    (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (ho : leastInductive E o) (succ : isSuccessorCardinal E (v i) (v j))
    (upper : ∀ p, (∀ x, E x p ↔ setIncl E x (v i)) → injectsInto E p (v j)) :
    Core.satisfies E (Core.twoPower i j) v := by
  obtain ⟨z,hz,zero⟩ := ho.1.1
  obtain ⟨u,hu,one⟩ := ho.1.2 z hz
  obtain ⟨d,hd,two'⟩ := ho.1.2 u hu
  obtain ⟨p,hp⟩ := power H (v i)
  obtain ⟨s,hs,_⟩ := existsMaps E H (v i) d
  have seq (f) := (hs f).trans (seqIff H d (v i) f).symm
  have eq := characteristic H zero one two' hp seq
  obtain ⟨c,⟨hc,_⟩,_⟩ := cardinalExists E H ac p
  have non := (cantorPower E H (v i) p hp).2.1
  have low : injectsInto E (v j) c := by
    rcases (successorBounds E H _ _ succ).2.1 c hc.1
      (fun h => non (injectionTrans H (sizeInjections H hc.2.1).1 h)) with lt|e
    · exact inclusionInjection H (hc.1.1 _ lt)
    exact inclusionInjection H (fun x hx => e ▸ hx)
  have card := Arithmetic.squeezeCard H succ.2.1
    (injectionTrans H (sizeInjections H eq).1 (upper p hp))
    (injectionTrans H low (injectionTrans H (sizeInjections H hc.2.1).2 (sizeInjections H eq).2))
  rw [Core.twoPower,sat_ex]
  refine ⟨d,(sat_inf ..).mpr ⟨?_,?_⟩⟩
  · simp only [Core.numeral,sat_ex,sat_inf,sat_empty,Compiler.sat_succ,Option.elim]
    exact ⟨u,⟨z,zero,one⟩,two'⟩
  rw [Core.cardinalPow,sat_inf,sat_inf,sat_ex]
  refine ⟨⟨(sizeRealize E _ none none).2.2.1.mpr (initialTwo H ho hd zero one two'),
    (sizeRealize E _ (some i) (some i)).2.2.1.mpr succ.1⟩,s,(sat_inf ..).mpr
      ⟨functionSpec _ _ _ _ seq,(sizeRealize E _ none (u2 j)).2.1.mpr card⟩⟩

theorem bounds {F : Finset L.Sentence} (C : Context D P)
    (ac : Core.satisfies E choiceAx default) (sel : Condensation.Selected E P F)
    (cover : ∀ a x, ∃ i m, level E P false false a i m ∧ E x m)
    {w : M} (hw : leastInductive E w) (hk : isInitial E k) (wk : setIncl E w k) :
    ∃ l m, isSuccessorCardinal E k l ∧ level E P false false k l m ∧
      (∀ a, setIncl E a k → E a m) ∧ sameSize E m l := by
  have le : setIncl E o k := fun x hx => wk x (C.ho.2 w hw.1 x hx)
  obtain ⟨l,hl,_⟩ := hartogsSuccessor E C.H k hk
  obtain ⟨m,hm,_,size⟩ := levelSizes E C.H ac o C.ho D P C.Lw C.R false k l hl.2.1.1
  exact ⟨l,m,hl,hm,fun _ ha => subsetLevel C ⟨C.H,C.ho,ac,hk,le⟩ (cover k) sel hl hm ha,
    size (fun x hx => hl.2.1.1.1 k hl.2.2.1 x (le x hx))⟩

theorem gch {F : Finset L.Sentence} (C : Context D P)
    (ac : Core.satisfies E choiceAx default) (sel : Condensation.Selected E P F)
    (cover : ∀ a x, ∃ i m, level E P false false a i m ∧ E x m) :
    Core.satisfies E Core.GCH default := by
  rw [Core.GCH,sat_all]
  intro k
  rw [sat_imp]
  intro inf
  obtain ⟨hk,w,hw,le⟩ := (sizeRealize E _ none none).2.2.2.mp inf
  obtain ⟨l,m,hl,_,inc,size⟩ := bounds C ac sel cover hw hk le
  rw [sat_ex]
  refine ⟨l,(sat_inf ..).mpr ⟨(successorRealize E _ v1 v0).1.mpr hl,
    twoPowerOfBound _ _ _ C.H ac hw hl ?_⟩⟩
  intro p hp
  exact injectionTrans C.H (inclusionInjection C.H fun x hx => inc x ((hp x).mp hx))
    (sizeInjections C.H size).1

end GCHProof

theorem constructibleGCH : Specs.JointFoundations.FND02.constructibleGCH_type.{w} := by
  obtain ⟨P,F,hF,base⟩ := condensation.{w}
  obtain ⟨q,hq⟩ := ordersExist.{w} P false
  refine ⟨P,F,hF,?_⟩
  intro M _ E H
  obtain ⟨machines,abs,_,model,ne,sel⟩ := base E H
  refine ⟨machines,model,ne,sel,?_⟩
  let K := {x : M | Core.satisfies E (Core.Constructible.inL P ()) (fun _ => x)}
  let : Nonempty K := ne
  let R := sub E K
  have Z : modelsZF R := model.2.2
  obtain ⟨o,ho,hw,_,⟨D,l,r,_,I,A,_⟩,st⟩ := abs K model.1 (fun σ hs => Z σ (hF hs))
  have C : Context D P := ⟨H,hw,l,r⟩
  have J : Context I P := ⟨Z,ho,A.1,A.2.1⟩
  have cover (a x : K) : ∃ i m, level R P false false a i m ∧ R x m := by
    obtain ⟨i,m,hm,hx⟩ := (inL_iff_level C (fun _ => x.val) () a.val).mp x.property
    have L := hierarchyLaws C false false a.val
    have oi := (L.2.1 i m hm).1
    let j : K := ⟨i,model.2.1 i ((Reflection.ordIff E i).mpr oi)⟩
    have step := st.2.2.2 false false a j
    obtain ⟨n,hn,_⟩ := step.2.1 oi
    have e : m = n.val := (L.1 i oi).unique hm ((step.2.2 n).mp hn)
    exact ⟨j,n,hn,show E x.val n.val from e ▸ hx⟩
  have ac := choiceOfLevelCover Z (hierarchyLaws J false false o)
    (orderLaws J (hq J o)) (cover o)
  refine ⟨ac,GCHProof.gch J ac sel cover,?_⟩
  intro w k hw hk le
  obtain ⟨l,m,hl,hm,inc,_⟩ := GCHProof.bounds J ac sel cover hw hk le
  exact ⟨l,m,hl,hm,inc⟩

end JointFoundations.FND02
