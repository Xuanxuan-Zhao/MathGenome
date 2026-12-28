import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SplittingPreparation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_05
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.OrdinalRec
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private higher tooSmall cfInit selfCof from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private limReal clubR Clubs.strictTail Clubs.both from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubIntersections
open private ClubProof.build ClubProof.least ClubProof.firstEx ClubProof.nextBelow
  ClubProof.dom ClubProof.Run from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubCofinality

namespace Splitting
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {k c a s t f h : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

theorem points (C : Clubs.Context E k) (m : meetsTails E k c) :
    ∃ u, (∀ d, E d u ↔ E d k ∧ isLimitOrdinal E d ∧ meetsTails E d c) ∧ isClub E k u := by
  obtain ⟨u,hu⟩ := cut C.zf k (fun d => isLimitOrdinal E d ∧ meetsTails E d c)
    (Core.nonzeroLimit v0 ⊓ Core.unboundedBelow v0 (some (0 : Fin 1))) ![c] (by
      intro d
      let _ := interpret E
      simp only [Core.satisfies,Core.unboundedBelow,Core.ball,Core.bex,Core.ordinalLt,
        univClause,existClause,Formula.realize_inf,Formula.realize_sup,Formula.realize_imp,
        limReal,memReal,eqReal,Option.elim,meetsTails]
      rfl)
  refine ⟨u,hu,C.lim,fun d hd => ((hu d).mp hd).1,?_,?_⟩
  · intro d hd ld md
    refine (hu d).mpr ⟨hd,ld,fun x hx => ?_⟩
    obtain ⟨z,hz,zu,xz⟩ := Clubs.strictTail ld md hx
    obtain ⟨y,yz,yc,e⟩ := ((hu z).mp zu).2.2 x xz
    exact ⟨y,ld.1.1 z hz y yz,yc,e⟩
  intro b hb
  obtain ⟨d,hd,ld,bd,up⟩ := Clubs.approach C (fun x y => E x y ∧ E y c)
    (Core.mem v1 v0 ⊓ Core.mem v0 (↑₂ (0 : Fin 1))) ![c] (by
      intro x y
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,Formula.realize_inf,memReal,Option.elim]
      rfl) (by
        intro x hx
        obtain ⟨y,hy,yc,xy⟩ := Clubs.strictTail C.lim m hx
        exact ⟨y,hy,xy,yc⟩) (fun _ _ e => e.1) hb
  refine ⟨d,hd,(hu d).mpr ⟨hd,ld,fun x hx => ?_⟩,.inl bd⟩
  obtain ⟨z,y,xz,_,yd,zy,yc⟩ := up x hx
  exact ⟨y,yd,yc,.inl ((ordMember ld.1 yd).1 z zy x xz)⟩


private theorem continuous (C : Clubs.Context E a) (hc : isClub E a c)
    (r : ClubProof.Run E a a c h f) (i x : M) (v : graphValue E f i x)
    (li : limitAt E i) :
    ∀ b, E b x → ∃ j y, E j i ∧ graphValue E f j y ∧ E b y := by
  have ia := ClubProof.dom (ClubProof.Run.graph r) v
  have oi := ordMember C.ord ia
  let P (d : M) := ∀ j, E j i → ∀ y, graphValue E f j y → E y d
  obtain ⟨d,⟨da,pd,mn⟩,_⟩ := ClubProof.least C.zf C.ord P
    (Core.ball (some (0 : Fin 2)) (univ ((Core.eval (↑₃ 1) v1 v0).imp (Core.mem v0 v2))))
    ![i,f] (by
      intro d
      let _ := interpret E
      simp only [Core.satisfies,P,Core.ball,univClause,Formula.realize_imp,memReal,realEval,
        Option.elim]
      rfl) ⟨x,(ClubProof.Run.into r) v,fun _ ji _ w => (ClubProof.Run.inc r) ji w v⟩
  have od := ordMember C.ord da
  have reach (b) (bd : E b d) : ∃ j y, E j i ∧ graphValue E f j y ∧ E b y := by
    by_contra no
    apply mn b bd
    intro j ji y w
    obtain ⟨l,li',jl⟩ := higher oi li ji
    obtain ⟨z,u⟩ := ((ClubProof.Run.graph r).1.1 l).mp (C.ord.1 i ia l li')
    rcases od.2.2.2.1 b bd y (pd j ji y w) with e|e|e
    · exact (no ⟨l,z,li',u,e.symm ▸ (ClubProof.Run.inc r) jl w u⟩).elim
    · exact (no ⟨j,y,ji,w,e⟩).elim
    · exact e
  have ld : isLimitOrdinal E d := by
    refine ⟨od,fun z => li.1 (fun j ji => ?_),?_⟩
    · obtain ⟨y,w⟩ := ((ClubProof.Run.graph r).1.1 j).mp (C.ord.1 i ia j ji)
      exact z y (pd j ji y w)
    rintro ⟨b,n⟩
    obtain ⟨j,y,ji,w,by'⟩ := reach b ((n b).mpr (.inr rfl))
    rcases (n y).mp (pd j ji y w) with e|rfl
    · exact noSelf C.zf y ((ordMember od (pd j ji y w)).1 b by' y e)
    · exact noSelf C.zf y by'
  have dc := hc.2.2.1 d da ld (by
    intro b hb
    obtain ⟨j,y,ji,w,by'⟩ := reach b hb
    exact ⟨y,pd j ji y w,(ClubProof.Run.hit r) w,.inl by'⟩)
  rcases C.ord.2.2.2.1 d da x ((ClubProof.Run.into r) v) with e|e|e
  · subst d
    exact reach
  · exact ((ClubProof.Run.minimal r) v d e dc (fun j y ji => pd j ji y) (fun n => (n li).elim)).elim
  · exact (mn x e (fun _ ji _ w => (ClubProof.Run.inc r) ji w v)).elim

private theorem rangeClosed (C : Clubs.Context E a) (hc : isClub E a c)
    (r : ClubProof.Run E a a c h f) (rs : isRange E f s) (m : meetsTails E a s) :
    isClub E a s := by
  have sub : setIncl E s a := by
    intro y hy
    obtain ⟨_,w⟩ := (rs y).mp hy
    exact (ClubProof.Run.into r) w
  refine ⟨C.lim,sub,?_,m⟩
  intro d da ld md
  by_contra miss
  obtain ⟨z,_,zs,dz⟩ := Clubs.strictTail C.lim m da
  obtain ⟨l,u⟩ := (rs z).mp zs
  obtain ⟨i,⟨ia,⟨x,v,dx⟩,mn⟩,_⟩ := ClubProof.firstEx C.zf C.ord (ClubProof.Run.graph r) (b := d)
    ⟨l,z,u,dz⟩
  have prev (j y) (ji : E j i) (w : graphValue E f j y) : E y d := by
    rcases C.ord.2.2.2.1 y ((ClubProof.Run.into r) w) d da with e|e|e
    · exact (miss (e ▸ (rs y).mpr ⟨j,w⟩)).elim
    · exact e
    · exact (mn j ji ⟨y,w,e⟩).elim
  have reach (b) (bd : E b d) : ∃ j y, E j i ∧ graphValue E f j y ∧ E b y := by
    obtain ⟨y,yd,ys,by'⟩ := Clubs.strictTail ld md bd
    obtain ⟨j,w⟩ := (rs y).mp ys
    have yx := (ordMember C.ord ((ClubProof.Run.into r) v)).1 d dx y yd
    rcases C.ord.2.2.2.1 j (ClubProof.dom (ClubProof.Run.graph r) w) i ia with e|e|e
    · subst j
      rw [((ClubProof.Run.graph r).1.2 i ia).unique w v] at yx
      exact (noSelf C.zf x yx).elim
    · exact ⟨j,y,e,w,by'⟩
    · exact (noSelf C.zf y ((ordMember C.ord ((ClubProof.Run.into r) w)).1 x ((ClubProof.Run.inc r) e v w) y yx)).elim
  have li : limitAt E i := by
    constructor
    · intro zero
      apply ld.2.1
      intro b bd
      obtain ⟨j,_,ji,_⟩ := reach b bd
      exact zero j ji
    rintro ⟨b,n⟩
    have bi := (n b).mpr (.inr rfl)
    have ba := C.ord.1 i ia b bi
    obtain ⟨y,w⟩ := ((ClubProof.Run.graph r).1.1 b).mp ba
    obtain ⟨j,p,ji,q,yp⟩ := reach y (prev b y bi w)
    rcases (n j).mp ji with e|rfl
    · exact noSelf C.zf y ((ordMember C.ord ((ClubProof.Run.into r) w)).1 p ((ClubProof.Run.inc r) e q w) y yp)
    · rw [((ClubProof.Run.graph r).1.2 j ba).unique q w] at yp
      exact noSelf C.zf y yp
  obtain ⟨j,y,ji,w,dy⟩ := continuous C hc r i x v li d dx
  exact noSelf C.zf d (ld.1.1 y (prev j y ji w) d dy)


theorem enumerate (C : Clubs.Context E a) (hc : isClub E a c)
    (miss : ∀ x, E x c → ¬ E x t) : avoidingEnumeration E t a a := by
  have co : isCofinalIn E a c := by
    refine ⟨C.ord,hc.2.1,fun x hx => ?_⟩
    obtain ⟨y,_,hy,e⟩ := hc.2.2.2 x hx
    exact ⟨y,hy,e⟩
  obtain ⟨_,_,h,seq⟩ :=
    ((cofinalSequences E C.zf C.ac a C.ord).2 a C.reg.2.1).2.2.2.1 C.lim.2
  obtain ⟨f,r⟩ := ClubProof.build C.zf C.ac C.lim.2 co C.reg.2.1 C.ord (fun _ e => e) seq
  obtain ⟨s,rs,_⟩ := existsRange E C.zf f
  have m : meetsTails E a s := by
    intro b hb
    obtain ⟨p,rp,cp⟩ := seq.2.1
    obtain ⟨x,hx,bx⟩ := cp.2.2 b hb
    obtain ⟨i,w⟩ := (rp x).mp hx
    obtain ⟨j,ja,n⟩ := ClubProof.nextBelow C.zf C.ord C.lim.2 (ClubProof.dom seq.1 w)
    obtain ⟨y,u⟩ := (seq.1.1.1 j).mp ja
    obtain ⟨z,v⟩ := ((ClubProof.Run.graph r).1.1 j).mp ja
    have yz := (ClubProof.Run.target r) (fun l => l.2 ⟨i,n⟩) u v
    have oz := ordMember C.ord ((ClubProof.Run.into r) v)
    have xz := oz.1 y yz x (seq.2.2 i j x y ((n i).mpr (.inr rfl)) w u)
    refine ⟨z,(ClubProof.Run.into r) v,(rs z).mpr ⟨j,v⟩,.inl ?_⟩
    rcases bx with e|rfl
    · exact oz.1 x xz b e
    · exact xz
  have cs := rangeClosed C hc r rs m
  refine ⟨f,s,⟨(ClubProof.Run.graph r),⟨s,rs,C.ord,cs.2.1,?_⟩,fun _ _ _ _ => (ClubProof.Run.inc r)⟩,rs,cs,?_,
    continuous C hc r⟩
  · intro b hb
    obtain ⟨x,_,hx,bx⟩ := m b hb
    exact ⟨x,hx,bx⟩
  · intro x hx
    obtain ⟨_,w⟩ := (rs x).mp hx
    exact miss x ((ClubProof.Run.hit r) w)

theorem regularPart (C : Clubs.Context E k) (hs : isStationary E k s)
    (reg : ∀ a, E a s → regularUncountable E a) :
    ∃ t, setIncl E t s ∧ isStationary E k t ∧
      ∀ a, E a t → regularUncountable E a ∧ avoidingEnumeration E t a a := by
  let P (a : M) := ∃ c, isClub E a c ∧ ∀ x, E x c → ¬ E x s
  obtain ⟨t,ht⟩ := cut C.zf s P
    (exist (Core.club v1 v0 ⊓ Core.ball v0 (Core.mem v0 (↑₃ (0 : Fin 1))).not))
    ![s] (by
      intro a
      let _ := interpret E
      simp only [P,Core.satisfies,existClause,Core.ball,univClause,Formula.realize_inf,
        Formula.realize_imp,Formula.realize_not,clubR,memReal,Option.elim]
      rfl)
  have sub : setIncl E t s := fun x hx => ((ht x).mp hx).1
  refine ⟨t,sub,⟨fun x hx => hs.1 x (sub x hx),C.lim,?_⟩,?_⟩
  · intro c hc
    obtain ⟨u,hu,cu⟩ := points C hc.2.2.2
    obtain ⟨v,hv,sv⟩ := Clubs.stationaryIntersection C hs cu
    obtain ⟨a,av,mn⟩ := C.ord.2.1 v sv.1 (by
      obtain ⟨x,_,xv⟩ := sv.2.2 c hc
      exact ⟨x,xv⟩)
    obtain ⟨as',au⟩ := (hv a).mp av
    obtain ⟨ak,la,ma⟩ := (hu a).mp au
    obtain ⟨p,hp,cp⟩ := points (k := a) ⟨C.zf,C.ac,reg a as'⟩ ma
    refine ⟨a,hc.2.2.1 a ak la ma,(ht a).mpr ⟨as',p,cp,fun x xp xs => ?_⟩⟩
    obtain ⟨xa,h⟩ := (hp x).mp xp
    exact mn x ((hv x).mpr ⟨xs,(hu x).mpr ⟨C.ord.1 a ak x xa,h⟩⟩) xa
  · intro a ha
    obtain ⟨as',c,hc,miss⟩ := (ht a).mp ha
    have ra := reg a as'
    exact ⟨ra,enumerate ⟨C.zf,C.ac,ra⟩ hc (fun x hx e => miss x hx (sub x e))⟩


theorem singularPart (C : Clubs.Context E k) (hs : isStationary E k s)
    (lim : ∀ a, E a s → isLimitOrdinal E a)
    (sing : ∀ a, E a s → ¬ isCofinality E a a) :
    ∃ t, setIncl E t s ∧ isStationary E k t ∧ ∃ m, E m k ∧
      ∀ a, E a t → E m a ∧ isCofinality E a m ∧ avoidingEnumeration E t a m := by
  let R (a m : M) := E m a ∧ isCofinality E a m
  have ex (a) (ha : E a s) : ∃ m, E m k ∧ R a m := by
    have oa := (lim a ha).1
    obtain ⟨m,cm,_⟩ := (cofinalSequences E C.zf C.ac a oa).1
    rcases (ordinalComparison E C.zf m a (cfInit C.zf cm).1 oa).1 with e|e|e
    · exact ⟨m,C.ord.1 a (hs.1 a ha) m e,e,cm⟩
    · exact (sing a ha (e ▸ cm)).elim
    · exact (tooSmall C.zf C.ac cm e (selfCof oa)
        (inclusionInjection C.zf (fun _ h => h))).elim
  obtain ⟨f,gf,hf⟩ := Clubs.choose C.zf C.ac s k R
    (Core.mem v0 v1 ⊓ Core.cofinality v1 v0) (Fin.elim0 : Fin 0 → M) (by
      intro a m
      let v := fun i : Option (Option (Fin 0)) => i.elim m (fun j => j.elim a Fin.elim0)
      let _ := interpret E
      have r : @Formula.Realize L M (interpret E) _ (Core.cofinality v1 v0) v ↔
          isCofinality E a m := (cofinalRealize E v v1 v0).2.1
      change Core.satisfies E _ v ↔ _
      simp only [Core.satisfies,Formula.realize_inf,memReal,r,R]
      rfl) ex
  obtain ⟨m,t,mk,ht,st⟩ := pressingDown E C.zf C.ac k C.reg s f hs gf
    (fun a y h => (hf a y h).1) (fun a y h _ => (hf a y h).2.1)
  have get (a) (ha : E a t) := (hf a m ((ht a).mp ha).2).2
  refine ⟨t,fun a ha => ((ht a).mp ha).1,st,m,mk,fun a ha =>
    ⟨(get a ha).1,(get a ha).2,?_⟩⟩
  have la := lim a ((ht a).mp ha).1
  obtain ⟨g,c,seq,rc,hc,small,cont⟩ :=
    continuousCofinalClub E C.zf C.ac a la.1 la.2 m (get a ha).2
  refine ⟨g,c,seq,rc,(clubRealize E ![a,c] 0 0 1).1.mp hc,?_,
    fun i x v => (cont i x v).1⟩
  intro x xc xt
  obtain ⟨b,cb,bm⟩ := small x xc
  exact (get x xt).2.2 b bm cb.1

end Splitting
open Splitting

theorem splittingPreparation : Specs.JointFoundations.FND02.splittingPreparation_type.{w} := by
  intro M _ E H ac k reg s hs
  have C : Clubs.Context E k := ⟨H,ac,reg⟩
  obtain ⟨o,ho,ok⟩ := reg.2.2
  obtain ⟨u,hu⟩ := cut H k (fun d => isLimitOrdinal E d ∧ E o d)
    (Core.nonzeroLimit none ⊓ Core.mem (some (0 : Fin 1)) none) ![o] (by
      intro d
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_inf,limReal,memReal,Option.elim]
      rfl)
  have cu : isClub E k u := by
    refine ⟨C.lim,fun x hx => ((hu x).mp hx).1,?_,?_⟩
    · intro d hd ld md
      obtain ⟨x,hx⟩ : ∃ x, E x d := by
        by_contra n
        exact ld.2.1 fun x hx => n ⟨x,hx⟩
      obtain ⟨y,yd,yu,_⟩ := md x hx
      exact (hu d).mpr ⟨hd,ld,ld.1.1 y yd o ((hu y).mp yu).2.2⟩
    · intro b hb
      obtain ⟨p,hp,cp⟩ := points C (c := k) (fun x hx => ⟨x,hx,hx,.inr rfl⟩)
      obtain ⟨x,xk,bx,ox⟩ := Clubs.both C.lim hb ok
      obtain ⟨y,yk,yp,xy⟩ := Clubs.strictTail C.lim cp.2.2.2 xk
      have oy := ordMember C.ord yk
      have ly : isLimitOrdinal E y := by
        exact ((hp y).mp yp).2.1
      exact ⟨y,yk,(hu y).mpr ⟨yk,ly,oy.1 x xy o ox⟩,.inl (oy.1 x xy b bx)⟩
  obtain ⟨v,hv,sv⟩ := Clubs.stationaryIntersection C hs cu
  have sub (a) (ha : E a v) := ((hv a).mp ha).1
  have good (a) (ha : E a v) := ((hu a).mp ((hv a).mp ha).2).2
  obtain ⟨q,hq⟩ := cut H v (fun a => ¬ isCofinality E a a)
    (Core.cofinality none none).not (Fin.elim0 : Fin 0 → M) (by
      intro a
      let _ := interpret E
      exact Formula.realize_not.trans (not_congr
        (cofinalRealize E (fun i : Option (Fin 0) => i.elim a Fin.elim0) none none).2.1))
  by_cases sq : isStationary E k q
  · obtain ⟨t,tq,st,h⟩ := singularPart C sq
      (fun a ha => (good a ((hq a).mp ha).1).1) (fun a ha => ((hq a).mp ha).2)
    have tv (a) (ha : E a t) := ((hq a).mp (tq a ha)).1
    exact ⟨t,fun a ha => sub a (tv a ha),st,fun a ha => (good a (tv a ha)).1,.inl h⟩
  obtain ⟨c,hc,miss⟩ : ∃ c, isClub E k c ∧ ¬ ∃ x, E x c ∧ E x q := by
    by_contra no
    exact sq ⟨fun a ha => sv.1 a ((hq a).mp ha).1,C.lim,
      fun c hc => Classical.byContradiction (fun n => no ⟨c,hc,n⟩)⟩
  obtain ⟨r,hr,sr⟩ := Clubs.stationaryIntersection C sv hc
  have rv (a) (ha : E a r) := ((hr a).mp ha).1
  have rr (a) (ha : E a r) : regularUncountable E a := by
    have ca : isCofinality E a a := by
      by_contra n
      exact miss ⟨a,((hr a).mp ha).2,(hq a).mpr ⟨rv a ha,n⟩⟩
    exact ⟨cfInit H ca,ca,o,ho,(good a (rv a ha)).2⟩
  obtain ⟨t,tr,st,h⟩ := regularPart C sr rr
  exact ⟨t,fun a ha => sub a (rv a (tr a ha)),st,
    fun a ha => (good a (rv a (tr a ha))).1,.inr h⟩

end JointFoundations.FND02
