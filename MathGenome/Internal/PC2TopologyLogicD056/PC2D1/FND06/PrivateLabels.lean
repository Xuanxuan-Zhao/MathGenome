import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PrivateLabels
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.OrdinalLabels
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.Erasure
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Recursion
open InternalPlays.Meaning Recode
open private satAll satEx satImp satAnd satEq satMem satSucc satGraph satVal satPair from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalPlays
open private indBy cut restrOn valSub voidEq nextEq closeNext restrOfSub extendGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

namespace Projection
variable {M : Type u} [Nonempty M] {E : M → M → Prop}
  {w a t k p A T S x r s n m u v i y z : M}

def Reads (E : M → M → Prop) (r x : M) :=
  ∀ i z, graphValue E r i z → ∃ d l, graphValue E x i d ∧ kuratowski E d l z

def readsF {α : Type} (r x : α) : Form α :=
  Core.univ (Core.univ ((Core.eval (some (some r)) (some none) none).imp
    (Core.exist (Core.exist (Core.eval (some (some (some (some x)))) (some (some (some none))) (some none) ⊓
      Core.pair (some none) none (some (some none)))))))

theorem readsReal {α : Type} (ρ : α → M) (r x : α) :
    Core.satisfies E (readsF r x) ρ ↔ Reads E (ρ r) (ρ x) := by
  simp only [readsF, Reads, satAll, satImp, satVal, satEx, satAnd, satPair, Option.elim]

def Over (E : M → M → Prop) (S x n r : M) :=
  E r S ∧ graphOn E r n ∧ Reads E r x

def overF {α : Type} (S x n r : α) : Form α :=
  Core.mem r S ⊓ (Core.functionGraph r n ⊓ readsF r x)

theorem overReal {α : Type} (ρ : α → M) (S x n r : α) :
    Core.satisfies E (overF S x n r) ρ ↔ Over E (ρ S) (ρ x) (ρ n) (ρ r) := by
  simp only [overF, Over, satMem, satAnd, satGraph, readsReal]

theorem Reads.sub (h : Reads E r x) (le : incl E u r) : Reads E u x :=
  fun _ _ g => h _ _ (valSub le g)

theorem Reads.extend (h : Reads E r x) (le : incl E x y) : Reads E r y := by
  intro i z g
  obtain ⟨d,l,v,k⟩ := h i z g
  exact ⟨d,l,valSub le v,k⟩

theorem Reads.trim (h : Reads E r x) (gr : graphOn E r n)
    (c : isRestriction E x n s) : Reads E r s := by
  intro i z g
  obtain ⟨d,l,v,k⟩ := h i z g
  exact ⟨d,l,atRestr c ((gr.1.1 i).mpr ⟨z,g⟩) v,k⟩

variable (H : modelsZF E) (hw : leastInductive E w)
  (D : Decorated E w a t k p A T) (st : strategy E w A T p S)
include H in
theorem Reads.eq (gx : graphOn E x n) (gy : graphOn E y n)
    (gr : graphOn E r n) (h : Reads E r x) (j : Reads E r y) : x = y := by
  apply graphSame H gx gy
  intro i d v
  obtain ⟨z,g⟩ := (gr.1.1 i).mp ((gx.1.1 i).mpr ⟨d,v⟩)
  obtain ⟨b,l,f,e⟩ := h i z g
  obtain ⟨c,o,f',e'⟩ := j i z g
  rw [single gx v f, ((pairEquality E H b l c o z z e e').mp rfl).1]
  exact f'

include H D st in
theorem down (hr : E r S) (gr : graphOn E r n) :
    ∃ x, E x t ∧ word E w a n x ∧ Reads E r x := by
  obtain ⟨m,x,hx,gx,g,f⟩ := (D.2 r).mp (st.1.2.2.1 r hr)
  cases domEq H g gr
  refine ⟨x,hx,gx,?_⟩
  intro i z v
  obtain ⟨d,l,b,e,_⟩ := f i z v
  exact ⟨d,l,b,e⟩

include H D st in
theorem dummy (hr : E r S) (off : ¬ E i p) (g : graphValue E r i z)
    (e : kuratowski E y u z) : voidSet E u := by
  obtain ⟨_,_,_,_,_,f⟩ := (D.2 r).mp (st.1.2.2.1 r hr)
  obtain ⟨b,l,_,e',_,j⟩ := f i z g
  rw [((pairEquality E H y u b l z z e e').mp rfl).2]
  exact j off

include H hw D st in
theorem unique (gx : graphOn E x m) :
    ∀ n, E n w → ∀ r s, Over E S x n r → Over E S x n s → r = s := by
  let F : Form (Option (Fin 2)) := Core.univ (Core.univ
    ((overF (some (some (some 0))) (some (some (some 1))) (some (some none)) (some none)).imp
      ((overF (some (some (some 0))) (some (some (some 1))) (some (some none)) none).imp
        (Core.eq (some none) none))))
  refine indBy H hw (fun n => ∀ r s, Over E S x n r → Over E S x n s → r = s)
    F ![S,x] ?_ ?_ ?_
  · intro j
    simp only [F,satAll,satImp,overReal,satEq,Option.elim]
    rfl
  · intro j hj r s b c
    exact voidEq H ((graphVoid b.2.1).mpr hj) ((graphVoid c.2.1).mpr hj)
  intro i j hi sn ih r s b c
  have ij := (sn i).mpr (.inr rfl)
  have le : incl E i j := fun d h => (sn d).mpr (.inl h)
  obtain ⟨u,hu,ru⟩ := (st.1.2.1.atLength H b.1 b.2.1).2.1 i ij
  obtain ⟨v,hv,rv⟩ := (st.1.2.1.atLength H c.1 c.2.1).2.1 i ij
  have gu := restrOn H b.2.1 le ru
  have eq := ih u v ⟨hu,gu,b.2.2.sub (subRestr ru)⟩
    ⟨hv,restrOn H c.2.1 le rv,c.2.2.sub (subRestr rv)⟩
  subst v
  have hj := closeNext H hw.1 hi sn
  have cr : child E w i u r := ⟨j,hj,sn,b.2.1,ru⟩
  have cs : child E w i u s := ⟨j,hj,sn,c.2.1,rv⟩
  by_cases h : E i p
  · exact st.2 u i ⟨hu,(st.1.2.1.atLength H hu gu).1,h⟩ r s ⟨b.1,c.1,cr,cs⟩
  obtain ⟨z,g⟩ := (b.2.1.1.1 i).mp ij
  obtain ⟨y,f⟩ := (c.2.1.1.1 i).mp ij
  obtain ⟨d,l,vd,e⟩ := b.2.2 i z g
  obtain ⟨d',l',vd',e'⟩ := c.2.2 i y f
  have eqz := (pairEquality E H d l d' l' z y e e').mpr
    ⟨single gx vd vd',voidEq H (dummy H D st b.1 h g e) (dummy H D st c.1 h f e')⟩
  subst y
  exact Fault.sameDigit H gu cr cs g f

def Project (E : M → M → Prop) (t S P : M) :=
  incl E P t ∧ ∀ x n, graphOn E x n → (E x P ↔ E x t ∧ ∃ r, Over E S x n r)

include H in
theorem projectExists (t S : M) : ∃ P, Project E t S P := by
  let F : Form (Option (Fin 1)) := Core.exist (Core.exist
    (Core.functionGraph (some (some none)) (some none) ⊓
      overF (some (some (some 0))) (some (some none)) (some none) none))
  obtain ⟨P,h⟩ := cut H t (fun x => ∃ n r, graphOn E x n ∧ Over E S x n r)
    F (fun _ => S) (by
      intro x
      simp only [F,satEx,satAnd,satGraph,overReal,Option.elim])
  refine ⟨P,fun x hx => ((h x).mp hx).1,?_⟩
  intro x n gx
  rw [h]
  exact and_congr_right' ⟨by
    rintro ⟨m,r,g,b⟩
    rw [domEq H gx g]
    exact ⟨r,b⟩,by
    rintro ⟨r,b⟩
    exact ⟨n,r,gx,b⟩⟩

include H hw D st in
theorem liftOff (tr : treeCode E w a t) (b : Over E S x n r) (off : ¬ E n p)
    (hy : E y t) (c : child E w n x y) :
    ∃ m s, graphOn E y m ∧ Over E S y m s := by
  obtain ⟨m,hm,sn,gy,ry⟩ := c
  obtain ⟨d,vd⟩ := (gy.1.1 n).mp ((sn n).mpr (.inr rfl))
  obtain ⟨l,_,hl⟩ := hw.1.1
  obtain ⟨z,kz,_⟩ := pairExists E H d l
  obtain ⟨s,app,gs⟩ := extendGraph H b.2.1 sn z
  obtain ⟨o,ko,_⟩ := pairExists E H n z
  have vz : graphValue E s n z := ⟨o,(app o).mpr (.inr ko),ko⟩
  have rs := restrOfSub H gs b.2.1 (fun j h => (app j).mpr (.inl h))
  obtain ⟨j,u,_,gu,gr,f⟩ := (D.2 r).mp (st.1.2.2.1 r b.1)
  rw [domEq H gr b.2.1] at gu
  have read : Reads E r u := by
    intro i v g
    obtain ⟨a',l',h,e,_⟩ := f i v g
    exact ⟨a',l',h,e⟩
  have ux := Reads.eq H gu.2.1 (restrOn H gy (fun i h => (sn i).mpr (.inl h)) ry)
    b.2.1 read b.2.2
  subst u
  have mem : E s T := by
    refine (D.2 s).mpr ⟨m,y,hy,(tr.atLength H hy gy).1,gs,?_⟩
    intro i v g
    rcases (sn i).mp ((gs.1.1 i).mpr ⟨v,g⟩) with hi|hi
    · obtain ⟨a',l',h,e,hp,hq⟩ := f i v (atRestr rs hi g)
      exact ⟨a',l',valSub (subRestr ry) h,e,hp,hq⟩
    · subst i
      rw [single gs g vz]
      exact ⟨d,l,vd,kz,fun h => (off h).elim,fun _ => hl⟩
  have hs := st.1.2.2.2 r n ⟨b.1,(st.1.2.1.atLength H b.1 b.2.1).1,off⟩
    s ⟨mem,m,hm,sn,gs,rs⟩
  refine ⟨m,s,gy,hs,gs,?_⟩
  intro i v g
  rcases (sn i).mp ((gs.1.1 i).mpr ⟨v,g⟩) with hi|hi
  · exact (b.2.2.extend (subRestr ry)) i v (atRestr rs hi g)
  · subst i
    rw [single gs g vz]
    exact ⟨d,l,vd,kz⟩

variable {P : M} (tr : treeCode E w a t) (pr : Project E t S P)

include H hw D st tr pr in
theorem projected : strategy E w a t p P := by
  have ord := omegaOrder E H w hw
  have tree : treeCode E w a P := by
    constructor
    · obtain ⟨z,hz,e⟩ := tr.1
      obtain ⟨r,hr,f⟩ := st.1.2.1.1
      rw [voidEq H f e] at hr
      refine ⟨z,(pr.2 z z (emptyGraph e)).mpr ⟨hz,z,hr,emptyGraph e,?_⟩,e⟩
      rintro i v ⟨l,h,_⟩
      exact (e l h).elim
    intro x hx
    obtain ⟨n,gx,pre,_⟩ := tr.2 x (pr.1 x hx)
    obtain ⟨_,r,b⟩ := (pr.2 x n gx.2.1).mp hx
    refine ⟨n,gx,?_,?_⟩
    · intro i hi
      obtain ⟨y,hy,ry⟩ := pre i hi
      obtain ⟨s,hs,rs⟩ := (st.1.2.1.atLength H b.1 b.2.1).2.1 i hi
      have le := (ord.2 n gx.1).1 i hi
      have gs := restrOn H b.2.1 le rs
      exact ⟨y,(pr.2 y i (restrOn H gx.2.1 le ry)).mpr
        ⟨hy,s,hs,gs,(b.2.2.sub (subRestr rs)).trim gs ry⟩,ry⟩
    obtain ⟨s,hs,m,hm,sn,gs,rs⟩ := (st.1.2.1.atLength H b.1 b.2.1).2.2
    obtain ⟨y,hy,gy,j⟩ := down H D st hs gs
    obtain ⟨u,_,ru⟩ := (tr.atLength H hy gy.2.1).2.1 n ((sn n).mpr (.inr rfl))
    have gu := restrOn H gy.2.1 (fun i h => (sn i).mpr (.inl h)) ru
    have eq := Reads.eq H gu gx.2.1 b.2.1 ((j.sub (subRestr rs)).trim b.2.1 ru) b.2.2
    subst u
    exact ⟨y,(pr.2 y m gy.2.1).mpr ⟨hy,s,hs,gs,j⟩,m,hm,sn,gy.2.1,ru⟩
  refine ⟨⟨st.1.1,tree,pr.1,?_⟩,?_⟩
  · rintro x n ⟨hx,gx,off⟩ y ⟨hy,c⟩
    obtain ⟨_,r,b⟩ := (pr.2 x n gx.2.1).mp hx
    obtain ⟨m,s,gy,j⟩ := liftOff H hw D st tr b off hy c
    exact (pr.2 y m gy).mpr ⟨hy,s,j⟩
  rintro x n ⟨hx,gx,on⟩ y z ⟨hy,hz,⟨m,hm,sn,gy,ry⟩,⟨j,hj,sj,gz,rz⟩⟩
  have eq := nextEq H sj sn
  subst j
  obtain ⟨_,r,b⟩ := (pr.2 y m gy).mp hy
  obtain ⟨_,s,c⟩ := (pr.2 z m gz).mp hz
  have nm := (sn n).mpr (.inr rfl)
  obtain ⟨u,hu,ru⟩ := (st.1.2.1.atLength H b.1 b.2.1).2.1 n nm
  obtain ⟨v,hv,rv⟩ := (st.1.2.1.atLength H c.1 c.2.1).2.1 n nm
  have le : incl E n m := fun i h => (sn i).mpr (.inl h)
  have gu := restrOn H b.2.1 le ru
  have gv := restrOn H c.2.1 le rv
  have eq := unique H hw D st gx.2.1 n gx.1 u v
    ⟨hu,gu,(b.2.2.sub (subRestr ru)).trim gu ry⟩
    ⟨hv,gv,(c.2.2.sub (subRestr rv)).trim gv rz⟩
  subst v
  have e := st.2 u n ⟨hu,(st.1.2.1.atLength H hu gu).1,on⟩ r s
    ⟨b.1,c.1,⟨m,hm,sn,b.2.1,ru⟩,m,hm,sn,c.2.1,rv⟩
  subst s
  exact Reads.eq H gy gz b.2.1 b.2.2 c.2.2

/-- Values in the union of all strategy positions reading a prefix of x. -/
def Entry (E : M → M → Prop) (S x i z : M) :=
  ∃ r, E r S ∧ Reads E r x ∧ graphValue E r i z

include H hw D st in
theorem below (gx : graphOn E x w) (b : Over E S x n r) (c : Over E S x m s)
    (lt : E n m) : incl E r s := by
  obtain ⟨gm,pre,_⟩ := st.1.2.1.atLength H c.1 c.2.1
  obtain ⟨u,hu,ru⟩ := pre n lt
  have ord := omegaOrder E H w hw
  have gu := restrOn H c.2.1 ((ord.2 m gm.1).1 n lt) ru
  rw [unique H hw D st gx n (ord.1 m gm.1 n lt) r u b
    ⟨hu,gu,c.2.2.sub (subRestr ru)⟩]
  exact subRestr ru

include H hw D st in
theorem entryUnique (gx : graphOn E x w) (e : Entry E S x i y)
    (f : Entry E S x i z) : y = z := by
  obtain ⟨r,hr,j,g⟩ := e
  obtain ⟨s,hs,l,h⟩ := f
  obtain ⟨n,gn,_⟩ := st.1.2.1.2 r hr
  obtain ⟨m,gm,_⟩ := st.1.2.1.2 s hs
  have b : Over E S x n r := ⟨hr,gn.2.1,j⟩
  have c : Over E S x m s := ⟨hs,gm.2.1,l⟩
  rcases ((omegaOrder E H w hw).2 m gm.1).2.2.2.1 n gn.1 with lt | eq | gt
  · exact single gm.2.1 (valSub (below H hw D st gx b c lt) g) h
  · subst m
    rw [unique H hw D st gx n gn.1 r s b c] at g
    exact single gm.2.1 g h
  · exact single gn.2.1 g (valSub (below H hw D st gx c b gt) h)

include H hw D st pr in
theorem liftBranch (hx : branch E w a P x) :
    ∃ y, branch E w A S y ∧ Reads E y x := by
  have lev (n) (hn : E n w) : ∃ r, Over E S x n r := by
    obtain ⟨u,hu,c⟩ := hx.2 n hn
    have gu := restrOn H hx.1.1 ((omegaOrder E H w hw).1 n hn) c
    obtain ⟨_,r,b⟩ := (pr.2 u n gu).mp hu
    exact ⟨r,b.1,b.2.1,b.2.2.extend (subRestr c)⟩
  have total (i) (hi : E i w) : ∃! z, Entry E S x i z := by
    obtain ⟨n,hn,sn⟩ := hw.1.2 i hi
    obtain ⟨r,b⟩ := lev n hn
    obtain ⟨z,g⟩ := (b.2.1.1.1 i).mp ((sn i).mpr (.inr rfl))
    have e : Entry E S x i z := ⟨r,b.1,b.2.2,g⟩
    exact ⟨z,e,fun _ f => entryUnique H hw D st hx.1.1 f e⟩
  let F : Form (Option (Option (Fin 2))) := Core.exist
    (Core.mem none (some (some (some 0))) ⊓
      (readsF none (some (some (some 1))) ⊓ Core.eval none (some (some none)) (some none)))
  obtain ⟨y,gy,hy⟩ := graphOfFormula H w (Entry E S x) F ![S,x] (by
    intro i z
    simp only [instanceRel,F,Entry,satEx,satAnd,satMem,readsReal,satVal,Option.elim]
    rfl) total
  refine ⟨y,⟨⟨gy,?_⟩,?_⟩,?_⟩
  · intro i z v
    obtain ⟨_,r,hr,_,g⟩ := (hy i z).mp v
    obtain ⟨_,gr,_⟩ := st.1.2.1.2 r hr
    exact gr.2.2 i z g
  · intro n hn
    obtain ⟨r,b⟩ := lev n hn
    refine ⟨r,b.1,restrOfSub H gy b.2.1 (graphIncl H b.2.1 ?_)⟩
    intro i z v
    exact (hy i z).mpr ⟨(omegaOrder E H w hw).1 n hn i ((b.2.1.1.1 i).mpr ⟨z,v⟩),
      r,b.1,b.2.2,v⟩
  · intro i z v
    obtain ⟨_,r,_,j,g⟩ := (hy i z).mp v
    exact j i z g

end Projection
open Projection

theorem erase : Expected.erase.{u} := by
  intro M inst E Z k hk w a t b p q D V G _ _ _ pres A T S dec sol
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  obtain ⟨P,pr⟩ := projectExists H t S
  refine ⟨P,projected H G.1 dec sol.1 G.2.1 pr,?_⟩
  intro x hx
  obtain ⟨y,hy,j⟩ := liftBranch H G.1 dec sol.1 pr hx
  obtain ⟨z,R,f,hz,v,e,l⟩ := (sol.2 y hy).mpr rfl
  have reads : Reads E y z := by
    intro i o g
    obtain ⟨d,u,h,k',_⟩ := l.2 i o g
    exact ⟨d,u,h,k'⟩
  have eq := Reads.eq H hx.1.1 ((pres.1 z).mp hz).1.1 l.1 j reads
  rw [eq]
  exact (pres.2.2 z R v).mpr (labelsSound E Z k hk w R f e)

end PC2D1.FND06.Erasure
