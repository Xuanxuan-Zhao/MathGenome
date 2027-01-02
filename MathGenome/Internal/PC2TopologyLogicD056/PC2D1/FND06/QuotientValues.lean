import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.QuotientValues
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceAtomic
import Batteries.Tactic.OpenPrivate

universe u
open FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.BorelForcing
open private two memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open JointFoundations.FND02.NameProof
namespace PC2D1.FND06.QuotientValues
variable {M : Type u} [Nonempty M] {E : M → M → Prop}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))

private theorem pairCount {o x y F : M} (H : modelsZF E) (ho : leastInductive E o)
    (h : twoSet E x y F) : Core.Forcing.atMostCountable E F := by
  obtain ⟨z,hz,empty⟩ := ho.1.1
  obtain ⟨w,hw,next⟩ := ho.1.2 z hz
  have ne : z ≠ w := fun e => empty z (e.symm ▸ (next z).mpr (.inr rfl) : E z z)
  let p : Form (Option (Option (Fin 3))) :=
    (Core.eq v1 (some (some 0)) ⊓ Core.eq v0 (some (some 1))) ⊔
    ((Core.eq v1 (some (some 0))).not ⊓ Core.eq v0 (some (some 2)))
  have spec (a b : M) : instanceRel E p ![x,z,w] a b ↔
      (a = x ∧ b = z) ∨ (a ≠ x ∧ b = w) := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,p,Formula.realize_sup,Formula.realize_inf,
      Formula.realize_not,eqReal,Option.elim]
    rfl
  obtain ⟨f,⟨hf,k⟩,_⟩ := exactGraph E H p ![x,z,w] F (by
    intro a _
    simp only [spec]
    by_cases ha : a = x
    · simp [ha]
    · simp [ha])
  simp only [spec] at k
  refine ⟨o,ho,f,hf,?_,?_⟩
  · intro a b hab
    rcases ((k a b).mp hab).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hz
    · exact hw
  intro a b c ha hb
  unfold twoSet at h
  rw [k,h] at ha hb
  grind

private structure Algebra (E : M → M → Prop) (o a : M) (I : GroundCodes.Ideal) (B : Data M) : Prop where
  zf : modelsZF E
  omega : leastInductive E o
  pres : Presentation E o a I B
  comp : Complete E o a B

namespace Algebra
variable {o a : M} {I : GroundCodes.Ideal} {B : Data M} (h : Algebra E o a I B)
local notation "Q" => graphValue E B.Q
local notation "Lr" => graphValue E B.T
local notation "Pos" => (fun x => E x B.P)
local notation "Car" => (fun x => E x B.B)
variable {x y p q r b j : M}
include h
private theorem car (k : Q x p) : Car p := (h.pres.2.2.2.2.2.2.2.2.1 x p k).1
private theorem rep (k : Car p) : ∃ x, Q x p := h.pres.2.2.2.2.2.2.2.2.2.1 p k
private theorem sub (k : Q x p) {z} (hz : E z x) : finiteSeq E a o z := by
  obtain ⟨c,_,e⟩ := (h.pres.2.2.2.2.2.2.2.2.1 x p k).2
  exact ((e z).mp hz).1
private theorem le (k : Q x p) (l : Q y q) :
    Lr p q ↔ Below E o a I x y := h.pres.2.2.2.2.2.2.2.2.2.2.1 x y p q k l
private theorem small (k : Q x p) :
    p = B.zero ↔ ∃ f, GroundCodes.Cover E o a I f ∧ ∀ z, E z x → GroundCodes.Covered E o I f z := by
  obtain ⟨c,hc⟩ := (h.pres.2.2.2.2.2.2.2.2.1 x p k).2
  rw [h.pres.2.2.2.2.2.2.2.2.2.2.2 c p ⟨x,hc,k⟩]
  simp only [GroundCodes.Small,hc.2,and_imp]
private theorem pos (k : Pos p) : Car p ∧ p ≠ B.zero := (h.pres.2.2.2.1 p).mp k
private theorem refl (k : Car p) : Lr p p := h.pres.1.1.1.2.2.1 p k
private theorem trans (k : Car p) (l : Car q) (m : Car r) (u : Lr p q) (v : Lr q r) :
    Lr p r := h.pres.1.1.1.2.2.2 p q r k l m u v
private theorem anti (k : Car p) (l : Car q) (u : Lr p q) (v : Lr q p) :
    p = q := h.pres.1.1.2 p q k l u v
private theorem inclLe (k : Q x p) (l : Q y q) (i : incl E x y) : Lr p q := by
  obtain ⟨f,hf,_⟩ := (h.le k k).mp (h.refl (h.car k))
  exact (h.le k l).mpr ⟨f,hf,fun z hz n => (n (i z hz)).elim⟩

private theorem unionRep (k : Q x p) (l : Q y q) :
    ∃ z t, Q z t ∧ (∀ i, E i z ↔ E i x ∨ E i y) ∧
      ∀ r, Car r → Lr p r → Lr q r → Lr t r := by
  obtain ⟨F,hF⟩ := two h.zf x y
  unfold twoSet at hF
  obtain ⟨A,z,t,hA,hz,ht,hj⟩ := h.comp.2.2 F (pairCount h.zf h.omega hF) (by
    intro d hd
    rcases (hF d).mp hd with rfl|rfl
    · exact ⟨_,k⟩
    · exact ⟨_,l⟩)
  refine ⟨z,t,ht,fun i => (hz i).trans ?_,?_⟩
  · simp only [hF,or_and_right,exists_or,exists_eq_left]
  intro r hr u v
  apply hj.2.2 r hr
  intro d hd
  obtain ⟨w,hw,g⟩ := (hA d).mp hd
  have uniq := (h.pres.2.2.2.2.2.2.2.1 w).mp (h.pres.2.2.2.2.2.2.2.2.1 w d g).2
  rcases (hF w).mp hw with rfl|rfl
  · rwa [uniq.unique g k]
  · rwa [uniq.unique g l]

private theorem disjoint (c : Complement E B o a j b) (hr : Pos r)
    (u : Lr r j) (v : Lr r b) : False := by
  obtain ⟨x,y,k,l,cy⟩ := c
  obtain ⟨z,m⟩ := h.rep (h.pos hr).1
  obtain ⟨w,d,n,cw⟩ := h.comp.1 z r m
  obtain ⟨t,e,g,ct,lub⟩ := h.unionRep k l
  have i : Lr j d := by
    obtain ⟨f,hf,s⟩ := (h.le m l).mp v
    apply (h.le k n).mpr
    refine ⟨f,hf,fun i hi hn => s i ?_ (fun hy => ((cy i).mp hy).2 hi)⟩
    exact Classical.byContradiction fun nz => hn ((cw i).mpr ⟨h.sub k hi,nz⟩)
  have i' : Lr b d := by
    obtain ⟨f,hf,s⟩ := (h.le m k).mp u
    apply (h.le l n).mpr
    refine ⟨f,hf,fun i hi hn => s i ?_ ((cy i).mp hi).2⟩
    exact Classical.byContradiction fun nz => hn ((cw i).mpr ⟨h.sub l hi,nz⟩)
  obtain ⟨f,hf,s⟩ := (h.le g n).mp (lub d (h.car n) i i')
  apply (h.pos hr).2
  apply (h.small m).mpr
  refine ⟨f,hf,fun i hi => s i ((ct i).mpr ?_) (fun hw => ((cw i).mp hw).2 hi)⟩
  exact or_iff_not_imp_left.mpr fun nx => (cy i).mpr ⟨h.sub m hi,nx⟩

private theorem separate (hp : Car p) (hq : Car q) (ne : ¬ Lr p q) :
    ∃ r, Pos r ∧ Lr r p ∧ (∀ t, Pos t → Lr t r → Lr t q → False) ∧
      ∀ b, Complement E B o a q b → Lr r b := by
  obtain ⟨x,k⟩ := h.rep hp
  obtain ⟨y,l⟩ := h.rep hq
  obtain ⟨w,d,n,cw⟩ := h.comp.1 x p k
  obtain ⟨z,e,g,cz,_⟩ := h.unionRep n l
  obtain ⟨v,t,m,cv⟩ := h.comp.1 z e g
  have diff (i) : E i v ↔ E i x ∧ ¬ E i y := by
    rw [cv,cz,cw]
    have : E i x → finiteSeq E a o i := h.sub k
    grind
  refine ⟨t,(h.pres.2.2.2.1 t).mpr ⟨h.car m,?_⟩,
    h.inclLe m k (fun i hi => ((diff i).mp hi).1),?_⟩
  · intro eq
    obtain ⟨f,hf,s⟩ := (h.small m).mp eq
    exact ne ((h.le k l).mpr ⟨f,hf,fun i hi hn => s i ((diff i).mpr ⟨hi,hn⟩)⟩)
  constructor
  case right =>
    rintro b ⟨y2,b2,l2,m2,cb⟩
    obtain ⟨f,hf,s⟩ := (h.le l2 l).mp (h.refl hq)
    apply (h.le m m2).mpr
    refine ⟨f,hf,fun i hi hn => s i ?_ ((diff i).mp hi).2⟩
    exact Classical.byContradiction fun ny => hn ((cb i).mpr ⟨h.sub m hi,ny⟩)
  intro r hr u v'
  exact h.disjoint ⟨z,v,g,m,cv⟩ hr
    (h.trans (h.pos hr).1 hq (h.car g) v'
      (h.inclLe l g (fun i hi => (cz i).mpr (.inr hi)))) u

private theorem denseChoice {A : M} (ha : incl E A B.B) (hj : Join E B A j)
    (c : Complement E B o a j b) :
    ∃ D, Core.Forcing.dense E B.P B.R D ∧
      ∀ p, E p D → Lr p b ∨ ∃ q, E q A ∧ Lr p q := by
  obtain ⟨D,hd⟩ := cut h.zf B.P (fun p => Lr p b ∨ ∃ q, E q A ∧ Lr p q)
    (Core.eval (some 0) v0 (some 1) ⊔ Core.exist
      (Core.mem v0 (some (some 2)) ⊓ Core.eval (some (some 0)) v1 v0)) ![B.T,b,A] (by
        intro z
        let _ := Core.interpret E
        simp only [Core.satisfies,Formula.realize_sup,existClause,Formula.realize_inf,
          realEval,memReal,Option.elim]
        rfl)
  refine ⟨D,⟨fun p hp => ((hd p).mp hp).1,?_⟩,fun p hp => ((hd p).mp hp).2⟩
  intro p hp
  by_cases e : Lr p j
  · obtain ⟨l,hl⟩ := h.comp.2.1 A ha
    have eq := h.anti hj.1 hl.1.1 (hj.2.2 l hl.1.1 hl.1.2.1) (hl.1.2.2 j hj.1 hj.2.1)
    subst l
    obtain ⟨q,hq,t,ht,u,v⟩ := hl.2 p hp e
    exact ⟨t,(hd t).mpr ⟨ht,.inr ⟨q,hq,v⟩⟩,(h.pres.2.2.2.2.1 t p ht hp).mpr u⟩
  obtain ⟨t,ht,u,_,v⟩ := h.separate (h.pos hp).1 hj.1 e
  exact ⟨t,(hd t).mpr ⟨ht,.inl (v b c)⟩,(h.pres.2.2.2.2.1 t p ht hp).mpr u⟩
end Algebra

variable {P R top U : M} {N : Names.Codes} {C : Atomic.Codes}
local notation "F" => InFilter E P R top U N C
local notation "S" => graphValue E R

private def memberForm {α : Type} (n : Names.Codes) (c : Atomic.Codes)
    (p r t u s b : α) : Form α :=
  Core.exist (useOne n.checkF (some t) (some b) v0 ⊓
    Formula.relabel ![some p,some r,v0,some u,some s] c.member)

private theorem memberReal {α : Type} (n : Names.Codes) (c : Atomic.Codes)
    (p r t u s b : α) (v : α → M) :
    @Formula.Realize L M (Core.interpret E) α (memberForm n c p r t u s b) v ↔
      InFilter E (v p) (v r) (v t) (v u) n c (v s) (v b) := by
  let _ := Core.interpret E
  simp only [memberForm,existClause,Formula.realize_inf,oneReal,
    Formula.realize_relabel,Option.elim,InFilter,Names.check,Atomic.test,Core.satisfies]
  apply exists_congr
  intro x
  apply and_congr_right'
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem excluded (H : modelsZF E) (K s : M) :
    ∃ A, ∀ d, E d A ↔ E d K ∧ ¬ ∃ t, E t P ∧ S t s ∧ F t d := by
  let i : Fin 5 → Option (Option (Fin 5)) := fun j => some (some j)
  apply cut H K _ (Core.exist (Core.mem v0 (i 0) ⊓
    (Core.eval (i 1) v0 (i 4) ⊓ memberForm N C (i 0) (i 1) (i 2) (i 3) v0 v1))).not
    ![P,R,top,U,s]
  intro d
  let _ := Core.interpret E
  simp only [Core.satisfies,Formula.realize_not,existClause,Formula.realize_inf,
    i,memReal,realEval,memberReal,Option.elim]
  rfl

variable {B : Data M}
local notation "Lr" => graphValue E B.T
local notation "Pos" => (fun x => E x B.P)
local notation "Car" => (fun x => E x B.B)
private def LeastValue (E : M → M → Prop) (B : Data M) (P R top U : M)
    (N : Names.Codes) (C : Atomic.Codes) (s b : M) :=
  E b B.B ∧ InFilter E P R top U N C s b ∧
    ∀ d, E d B.B → InFilter E P R top U N C s d → graphValue E B.T b d

local notation "MinVal" => LeastValue E B P R top U N C
private theorem collect (H : modelsZF E) (k : ∀ s, E s P → ∃! b, MinVal s b) :
    ∃ f, graphOn E f P ∧ ∀ s b, graphValue E f s b ↔ E s P ∧ MinVal s b := by
  let i : Fin 6 → Option (Option (Fin 6)) := fun j => some (some j)
  let j := fun l => some (i l)
  let p : Form (Option (Option (Fin 6))) :=
    Core.mem v0 (i 4) ⊓ (memberForm N C (i 0) (i 1) (i 2) (i 3) v1 v0 ⊓
      Core.univ ((Core.mem v0 (j 4)).imp ((memberForm N C (j 0) (j 1) (j 2) (j 3) v2 v0).imp
        (Core.eval (j 5) v1 v0))))
  let v := ![P,R,top,U,B.B,B.T]
  have spec (s b : M) : instanceRel E p v s b ↔ MinVal s b := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,p,j,i,Formula.realize_inf,univClause,
      Formula.realize_imp,memReal,memberReal,realEval,Option.elim]
    rfl
  obtain ⟨f,⟨hf,e⟩,_⟩ := exactGraph E H p v P (by simp only [spec]; exact k)
  simp only [spec] at e
  exact ⟨f,hf,e⟩

private theorem imageBelow (H : modelsZF E) (K D s f : M) :
    ∃ A, ∀ d, E d A ↔ E d K ∧ ∃ t, E t D ∧ S t s ∧ graphValue E f t d := by
  let i : Fin 4 → Option (Option (Fin 4)) := fun j => some (some j)
  apply cut H K _ (Core.exist (Core.mem v0 (i 0) ⊓
    (Core.eval (i 1) v0 (i 2) ⊓ Core.eval (i 3) v0 v1))) ![D,R,s,f]
  intro d
  let _ := Core.interpret E
  simp only [Core.satisfies,existClause,Formula.realize_inf,i,memReal,realEval,Option.elim]
  rfl

private structure ForcingFacts (E : M → M → Prop) (B : Data M) (P R top U : M)
    (N : Names.Codes) (C : Atomic.Codes) : Prop where
  ord : Core.Forcing.isPreorder E P R
  gen : ForcesGeneric E B P R top U N C
  names : Names.laws E N
  reg : Atomic.regular E P R (Atomic.test E C.member P R)

namespace ForcingFacts
variable (g : ForcingFacts E B P R top U N C) {s t b d : M}
include g
private theorem down (hs : E s P) (ht : E t P) (e : S t s) (k : F s b) : F t b := by
  obtain ⟨x,hx,k⟩ := k
  exact ⟨x,hx,(g.reg x U).2.1 s t hs ht e k⟩

private theorem dense (hs : E s P) (k : Atomic.denseAt E P R (fun t => F t b) s) :
    F s b := by
  have un := (g.names.2.2.1 top).1 b
  obtain ⟨x,hx,unique⟩ := un
  refine ⟨x,hx,((g.reg x U).2.2 s hs).mp ?_⟩
  intro q hq eq
  obtain ⟨r,hr,e,y,hy,m⟩ := k q hq eq
  rw [unique y hy] at m
  exact ⟨r,hr,e,m⟩
end ForcingFacts

variable {o a : M} {I : GroundCodes.Ideal}
variable (h : Algebra E o a I B) (g : ForcingFacts E B P R top U N C)
include h g

/-- The complement of the excluded join is the least forced member. -/
private theorem value (s : M) (hs : E s P) :
    ∃ b, MinVal s b ∧ Pos b ∧
      (∃ A j, (∀ d, E d A ↔ Car d ∧ ¬ ∃ t, E t P ∧ S t s ∧ F t d) ∧
        Join E B A j ∧ Complement E B o a j b) ∧
      ∀ d, Pos d → Lr d b → ∃ t, E t P ∧ S t s ∧ F t d := by
  obtain ⟨A,hA⟩ := excluded (P := P) (R := R) (top := top) (U := U) (N := N)
    (C := C) h.zf B.B s
  have inc : incl E A B.B := fun d hd => ((hA d).mp hd).1
  obtain ⟨j,hj,_⟩ := h.comp.2.1 A inc
  obtain ⟨x,hx⟩ := h.rep hj.1
  obtain ⟨y,b,hy,e⟩ := h.comp.1 x j hx
  have cb : Complement E B o a j b := ⟨x,y,hx,hy,e⟩
  have hb := h.car hy
  have possible (d) (hd : Pos d) (v : Lr d b) : ∃ t, E t P ∧ S t s ∧ F t d := by
    by_contra n
    exact h.disjoint cb hd (hj.2.1 d ((hA d).mpr ⟨(h.pos hd).1,n⟩)) v
  have fb : F s b := by
    obtain ⟨D,hd,k⟩ := h.denseChoice inc hj cb
    apply g.dense hs
    intro q hq u
    obtain ⟨t,ht,v,p,hp,fp⟩ := g.gen.2.2.2 D hd s hs q hq u
    have cp := (h.pos (hd.1 p hp)).1
    rcases k p hp with l|⟨d,dA,l⟩
    · exact ⟨t,ht,v,g.gen.2.1 t ht p b cp hb l fp⟩
    · exact (((hA d).mp dA).2 ⟨t,ht,g.ord.2.2.2 t q s ht hq hs v u,
        g.gen.2.1 t ht p d cp (inc d dA) l fp⟩).elim
  have pb : Pos b := (h.pres.2.2.2.1 b).mpr ⟨hb,fun eq => g.gen.1 s hs (eq ▸ fb)⟩
  refine ⟨b,⟨hb,fb,?_⟩,pb,⟨A,j,hA,hj,cb⟩,possible⟩
  intro d hd fd
  by_contra n
  obtain ⟨r,hr,u,dis,_⟩ := h.separate hb hd n
  obtain ⟨t,ht,v,fr⟩ := possible r hr u
  obtain ⟨_,_,_,p,hp,i,k,_⟩ := g.gen.2.2.1 t ht r d (h.pos hr).1 hd fr
    (g.down hs ht v fd) t ht (g.ord.2.2.1 t ht)
  exact dis p hp i k

private theorem build : ∃ f, Values E B P R top U N C o a f := by
  have uniq (s b d) (k : MinVal s b) (l : MinVal s d) : b = d :=
    h.anti k.1 l.1 (k.2.2 d l.1 l.2.1) (l.2.2 b k.1 k.2.1)
  obtain ⟨f,hf,spec⟩ := collect (B := B) (P := P) (R := R) (top := top) (U := U)
    (N := N) (C := C) h.zf (by
      intro s hs
      obtain ⟨b,k,_⟩ := value h g s hs
      exact ⟨b,k,fun d l => uniq s d b l k⟩)
  refine ⟨f,hf,?_⟩
  intro s b k
  obtain ⟨hs,m⟩ := (spec s b).mp k
  obtain ⟨d,l,p,c,u⟩ := value h g s hs
  obtain rfl := uniq s b d m l
  refine ⟨p,c,m.2.1,u,?_⟩
  intro D hd
  obtain ⟨A,hA⟩ := imageBelow (R := R) h.zf B.B D s f
  have rangeA (d) : E d A ↔ ∃ t, E t D ∧ S t s ∧ graphValue E f t d := by
    refine (hA d).trans (and_iff_right_of_imp ?_)
    rintro ⟨t,_,_,e⟩
    exact ((spec t d).mp e).2.1
  refine ⟨A,rangeA,m.1,?_,?_⟩
  · intro d hd'
    obtain ⟨t,_,v,e⟩ := (rangeA d).mp hd'
    obtain ⟨ht,w⟩ := (spec t d).mp e
    exact w.2.2 b m.1 (g.down hs ht v m.2.1)
  intro q hq ub
  apply m.2.2 q hq
  apply g.dense hs
  intro r hr v
  obtain ⟨t,td,w⟩ := hd.2 r hr
  have ht := hd.1 t td
  obtain ⟨d,e,_⟩ := hf.1.2 t ht
  have md := ((spec t d).mp e).2
  have da := (rangeA d).mpr ⟨t,td,g.ord.2.2.2 t r s ht hr hs w v,e⟩
  exact ⟨t,ht,w,g.gen.2.1 t ht d q md.1 hq (ub d da) md.2.1⟩

omit h g [Nonempty M] in
theorem quotientValues_conditional : Expected.quotientValues.{u} := by
  intro W _ hw o a ho _ I B hp hc P R top U ord _ N C hn prog gen
  have H := (ForceAtomic.groundZF W hw).2
  obtain ⟨_,_,laws⟩ := prog
  exact build (Algebra.mk H ho hp hc)
    (ForcingFacts.mk ord.1.1 gen hn (((laws (rel W) H P R).2.2 ord.1.1).1))

end PC2D1.FND06.QuotientValues

theorem _root_.«PC2D1».«FND06».«QuotientValues».«quotientValues» : _root_.«PC2D1».«FND06».«QuotientValues».«Expected».«quotientValues» :=
  @_root_.«PC2D1».«FND06».«QuotientValues».«quotientValues_conditional»
