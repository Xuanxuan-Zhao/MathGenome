import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CollapseMeasure
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Truth Core.Collapse Codes
open private extSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private smaller decideSide realInitial from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
  {Y e A r k U B f s o : M} {D : Machine E o} {P : Programs}

private theorem reflectSubset (C : Context D P) (tr : Core.transSet E A)
    (ey : ∀ x y, E x Y → E y Y → (graphValue E e x y ↔ E x y))
    (ea : ∀ x y, E x A → E y A → (graphValue E r x y ↔ E x y))
    (el : Core.satisfies E (inclusion P false 0 1 2 3 4 5) ![Y,e,Y,A,r,A])
    (x y : M) (hx : E x Y) (hy : E y Y)
    (sub : ∀ z, E z Y → E z x → E z y) : setIncl E x y := by
  obtain ⟨h,ag⟩ := (elementaryTruth E C.H o C.ho D P C.Lw C.R false Y e Y A r A).mp el
  let p : TupleForm 2 := Core.ball (0 : Fin 2) (Core.mem none (some 1))
  let v : Fin 2 → {t // E t Y} := ![⟨x,hx⟩,⟨y,hy⟩]
  let u : Fin 2 → {t // E t A} := fun i => ⟨(v i).val,h.2.2.1 _ (v i).property⟩
  obtain ⟨a,ha,hv⟩ := (finiteSat E C.H o C.ho D P C.Lw C.R Y e h.1 2 p v).1
  have hu : Omega.finiteSeq E A o a := ⟨ha.1, fun i z hz => h.2.2.1 z (ha.2 i z hz)⟩
  have g := (finiteAgreement C h).mpr ag (D.ops.num (code (tree Fin.val p)))
    ((C.Lw.accept_num false 0 _).mpr
      ((treeAgreement.2.2 _ _ _).mpr ⟨_,rfl,formulaAgreement.1 Fin.val p⟩)) a ha
  have sem {T : M} (w : Fin 2 → {z // E z T}) :
      truth (fun i j : {z // E z T} => E i.val j.val) p w ↔
        ∀ z : {z // E z T}, E z.val (w 0).val → E z.val (w 1).val := by
    let _ := interpret (fun i j : {z // E z T} => E i.val j.val)
    simp only [truth,p,Core.ball,univClause,Formula.realize_imp,memReal,Option.elim]
  have left := standardSat E C.H o C.ho D P C.Lw C.R Y e h.1
    (fun i j => E i.val j.val) (fun i j => ey _ _ i.property j.property) p Fin.val v a ha hv
  have right := standardSat E C.H o C.ho D P C.Lw C.R A r h.2.1
    (fun i j => E i.val j.val) (fun i j => ea _ _ i.property j.property) p Fin.val u a hu hv
  intro z hz
  exact (sem u).mp (right.mp (g.mp (left.mpr ((sem v).mpr
    fun i => sub i.val i.property)))) ⟨z,tr x (h.2.2.1 x hx) z hz⟩ hz

omit [Nonempty M] in
private theorem imageTrans {x a : M}
    (eqn : equation E (fun t => E t Y) E (graphValue E f))
    (tx : Core.transSet E x) (fx : graphValue E f x a) : Core.transSet E a := by
  intro b hb c hc
  obtain ⟨y,_,hy,fy⟩ := (eqn x a fx b).mp hb
  obtain ⟨z,hz,zy,fz⟩ := (eqn y b fy c).mp hc
  exact (eqn x a fx c).mpr ⟨z,hz,tx y hy z zy,fz⟩

-- Separate counterexamples inside the model so Foundation applies even in nonstandard models.
private theorem imageLe (H : modelsZF E)
    (eqn : equation E (fun t => E t Y) E (graphValue E f))
    (hk : isOrdSet E k) (x a : M) (hx : E x k) (fx : graphValue E f x a) :
    a = x ∨ E a x := by
  let _ := interpret E
  let bad (t : M) := ∃ b, graphValue E f t b ∧ ¬ setIncl E b t
  obtain ⟨d,hd⟩ := cut H k bad (Core.exist
    (Core.eval (some (some (0 : Fin 1))) (some none) none ⊓
      (Core.subset none (some none)).not)) (fun _ => f) (by
        intro t
        simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,
          Formula.realize_not,Core.subset,Core.ball,univClause,Formula.realize_imp,
          memReal,Option.elim,bad,setIncl])
  have step {t b : M} (ht : E t k) (fb : graphValue E f t b) (sub : setIncl E b t) :
      b = t ∨ E b t := by
    by_cases q : b = t
    · exact Or.inl q
    exact Or.inr ((ordinalSegments E H t b (ordMember hk ht)).1.mpr
      ⟨sub,q,fun y hy z _ => imageTrans eqn (ordMember hk ht).1 fb y hy z⟩)
  apply step hx fx
  by_contra n
  obtain ⟨t,ht,least⟩ := minimalMember H d ⟨x,(hd x).mpr ⟨hx,a,fx,n⟩⟩
  obtain ⟨tk,b,fb,nb⟩ := (hd t).mp ht
  apply nb
  intro c hc
  obtain ⟨y,_,yt,fy⟩ := (eqn t b fb c).mp hc
  have yk := hk.1 t tk y yt
  rcases step yk fy (by
    by_contra h
    exact least y ((hd y).mpr ⟨yk,c,fy,h⟩) yt) with rfl|cy
  · exact yt
  · exact (ordMember hk tk).1 y yt c cy

private theorem imageFixed (H : modelsZF E)
    (eqn : equation E (fun t => E t Y) E (graphValue E f))
    (gf : graphOn E f Y) {x : M} (hx : E x Y)
    (fix : ∀ t, E t x → E t Y ∧ graphValue E f t t) : graphValue E f x x := by
  obtain ⟨a,ha,_⟩ := gf.1.2 x hx
  suffices a = x by exact this ▸ ha
  apply extSet H
  intro b
  rw [eqn x a ha b]
  constructor
  · rintro ⟨t,ty,tx,ft⟩
    rwa [(gf.1.2 t ty).unique ft (fix t tx).2]
  · exact fun h => ⟨b,(fix b h).1,h,(fix b h).2⟩

open private Enumeration.restrictVal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice

-- Restrict the collapse graph to a positive set of moved points to contradict normality.
private theorem fixedPositive (H : modelsZF E) (hk : isOrdSet E k)
    (n : Core.normalMeasure E k U) (gf : graphOn E f Y)
    (inj : ∀ x y z, graphValue E f x z → graphValue E f y z → x = y)
    (eqn : equation E (fun t => E t Y) E (graphValue E f))
    (hs : E s U) (mems : ∀ x, E x s ↔ E x Y ∧ E x k) :
    ∃ b, E b U ∧ ∀ x, E x b ↔ E x Y ∧ E x k ∧ graphValue E f x x := by
  let _ := interpret E
  obtain ⟨b,hb⟩ := cut H s (fun x => graphValue E f x x)
    (Core.eval (some (0 : Fin 1)) none none) (fun _ => f)
    (fun _ => realEval ..)
  have ultra := n.2.1.1.1
  have fil := ultra.1.1
  refine ⟨b,?_,fun x => by rw [hb,mems,and_assoc]⟩
  by_contra neg
  obtain ⟨d,hd,md⟩ := decideSide H ultra
    (fun x hx => fil.1 s hs x ((hb x).mp hx).1) neg
  obtain ⟨a,ha,ma⟩ := fil.2.2.2 s d hs hd
  obtain ⟨g,hg,_⟩ := existsRestriction E H f a
  have ga := restrOn H gf (fun x hx => ((mems x).mp ((ma x).mp hx).1).1) hg
  have reg (x y) (hx : E x a) (v : graphValue E g x y) : E y x := by
    obtain ⟨xs,xd⟩ := (ma x).mp hx
    have fx := ((Enumeration.restrictVal H hg x y).mp v).2
    rcases imageLe H eqn hk x y ((mems x).mp xs).2 fx with rfl|lt
    · exact (((md _).mp xd).2 ((hb _).mpr ⟨xs,fx⟩)).elim
    · exact lt
  obtain ⟨c,t,ht,mt⟩ := n.2.2 a ha g ga reg
  obtain ⟨x,hx⟩ := ultra.1.2 t ht
  have value (y) (hy : E y t) :=
    ((Enumeration.restrictVal H hg y c).mp ((mt y).mp hy).2).2
  apply n.2.1.1.2 x (fil.1 t ht x hx) t _ ht
  intro y
  exact ⟨fun hy => inj y x c (value y hy) (value x hx),fun h => h.symm ▸ hx⟩

omit [Nonempty M] in
private theorem positiveCongr (u : powerUltrafilter E k U)
    {b a c : M} (hb : E b U) (ha : E a U) (hc : setIncl E c k)
    (same : ∀ x, E x b → E x a → E x c) : E c U := by
  obtain ⟨d,hd,h⟩ := u.1.1.2.2.2 b a hb ha
  exact u.1.1.2.2.1 d c hd hc fun x hx =>
    same x ((h x).mp hx).1 ((h x).mp hx).2

private theorem allFixed (H : modelsZF E) (hk : isOrdSet E k)
    (gf : graphOn E f Y) (eqn : equation E (fun t => E t Y) E (graphValue E f))
    (full : setIncl E k Y) (x : M) (hx : E x k) : graphValue E f x x := by
  let _ := interpret E
  obtain ⟨d,hd⟩ := cut H k (fun t => ¬ graphValue E f t t)
    (Core.eval (some (0 : Fin 1)) none none).not (fun _ => f)
    (by intro t; simp only [Core.satisfies,Formula.realize_not,realEval,Option.elim])
  by_contra h
  obtain ⟨t,ht,minimal⟩ := minimalMember H d ⟨x,(hd x).mpr ⟨hx,h⟩⟩
  obtain ⟨tk,nt⟩ := (hd t).mp ht
  apply nt
  apply imageFixed H eqn gf (full t tk)
  intro y hy
  have yk := hk.1 t tk y hy
  exact ⟨full y yk,Classical.byContradiction fun n =>
    minimal y ((hd y).mpr ⟨yk,n⟩) hy⟩

private theorem fixCardinal (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (n : Core.normalMeasure E k U) (gf : graphOn E f Y)
    (eqn : equation E (fun t => E t Y) E (graphValue E f))
    (ky : E k Y) {b : M} (hb : E b U)
    (mb : ∀ x, E x b ↔ E x Y ∧ E x k ∧ graphValue E f x x) :
    graphValue E f k k := by
  have hk : isInitial E k := (realInitial () (fun _ => k)).mp n.1.1
  obtain ⟨a,fa,_⟩ := gf.1.2 k ky
  have sub : setIncl E a k := by
    intro c hc
    obtain ⟨x,_,hx,fx⟩ := (eqn k a fa c).mp hc
    rcases imageLe H eqn hk.1 x c hx fx with rfl|lt
    · exact hx
    · exact hk.1.1 x hx c lt
  by_cases eq : a = k
  · exact eq ▸ fa
  have lt := (ordinalSegments E H k a hk.1).1.mpr
    ⟨sub,eq,fun x hx y _ => imageTrans eqn hk.1.1 fa x hx y⟩
  have ba : setIncl E b a := by
    intro x hx
    obtain ⟨xy,xk,fx⟩ := (mb x).mp hx
    exact (eqn k a fa x).mpr ⟨x,xy,xk,fx⟩
  exact (measureUniform E H ac k U n.1 n.2.1 b
    (smaller H ac hk lt (inclusionInjection H ba)) hb).elim

-- On the positive fixed set, a subset of k and its image have identical membership.
theorem collapseMeasure : Specs.JointFoundations.FND02.collapseMeasure_type.{w} := by
  intro M _ E H ac o ho D P law rep k U Y e A r n tr ky uy ey ea el large
  have ctx : Context D P := ⟨H,ho,law,rep⟩
  have reflect := reflectSubset ctx tr ey ea el
  have wf : Recursion.minimalProperty E Y e := by
    intro a sub ne
    obtain ⟨x,hx,minimal⟩ := minimalMember H a ne
    exact ⟨x,hx,fun y hy h => minimal y hy ((ey y x (sub y hy) (sub x hx)).mp h)⟩
  have ex : extensional (fun x => E x Y) (graphValue E e) := by
    intro x hx y hy h
    have g (z) (hz : E z Y) := (ey z x hz hx).symm.trans ((h z hz).trans (ey z y hz hy))
    exact extSet H fun t => ⟨reflect x y hx hy (fun z hz => (g z hz).mp) t,
      reflect y x hy hx (fun z hz => (g z hz).mpr) t⟩
  obtain ⟨B,f,iso,eqn,_⟩ := mostowski E H Y e wf ex
  have gf := iso.1
  obtain ⟨_,dom,_,ran,inj,rel⟩ := iso.2
  have mem {x y a b} (fx : graphValue E f x a) (fy : graphValue E f y b) :
      E x y ↔ E a b :=
    (ey x y (dom x a fx) (dom y b fy)).symm.trans (rel x y a b fx fy)
  have eq' : equation E (fun t => E t Y) E (graphValue E f) := by
    intro x a fx b
    rw [eqn x a fx b]
    exact exists_congr fun t => and_congr_right fun ht =>
      and_congr_left' (ey t x ht (dom x a fx))
  have hk : isInitial E k := (realInitial () (fun _ => k)).mp n.1.1
  have ultra := n.2.1.1.1
  obtain ⟨s,hs,ms⟩ : ∃ s, E s U ∧ ∀ x, E x s ↔ E x Y ∧ E x k := by
    rcases large with h|h
    · exact ⟨k,ultra.1.1.2.1,fun x => ⟨fun hx => ⟨h x hx,hx⟩,And.right⟩⟩
    · exact h
  obtain ⟨b,hb,mb⟩ := fixedPositive H hk.1 n gf inj eq' hs ms
  have fk := fixCardinal H ac n gf eq' ky hb mb
  obtain ⟨u,fu,_⟩ := gf.1.2 U uy
  refine ⟨wf,ex,B,f,iso,eqn,fk,⟨u,fu,?_⟩,?_,b,hb,mb⟩
  · intro a
    constructor
    · intro ha
      obtain ⟨x,xy,xu,fx⟩ := (eq' U u fu a).mp ha
      have sub : setIncl E a k := by
        intro t ht
        obtain ⟨z,_,zx,fz⟩ := (eq' x a fx t).mp ht
        exact (mem fz fk).mp (ultra.1.1.1 x xu z zx)
      exact ⟨positiveCongr ultra hb xu sub (fun z hz =>
        (mem ((mb z).mp hz).2.2 fx).mp), (ran a).mpr ⟨x,fx⟩⟩
    · rintro ⟨ha,ab⟩
      obtain ⟨x,fx⟩ := (ran a).mp ab
      have sub : setIncl E x k := by
        apply reflect x k (dom x a fx) ky
        intro z hz zx
        obtain ⟨t,ft,_⟩ := gf.1.2 z hz
        exact (mem ft fk).mpr (ultra.1.1.1 a ha t ((mem ft fx).mp zx))
      exact (mem fx fu).mp (positiveCongr ultra hb ha sub fun z hz =>
        (mem ((mb z).mp hz).2.2 fx).mpr)
  · intro full x hx sub
    exact imageFixed H eq' gf hx fun t ht =>
      ⟨full t (sub t ht),allFixed H hk.1 gf eq' full t (sub t ht)⟩

end JointFoundations.FND02
