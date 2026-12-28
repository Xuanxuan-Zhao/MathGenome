import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClubCofinality
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Stationarity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.OrdinalRec Core.Recursion
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private higher tooSmall rangeInj cfInit from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

namespace ClubProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {a m k s f i j x y b t : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

private theorem limReal (a : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (Core.nonzeroLimit a) v ↔
      isOrdSet E (v a) ∧ limitAt E (v a) := by
  let _ := interpret E
  simp only [Core.nonzeroLimit,Core.ordinalZero,Core.ordinalSucc,Core.empty,Core.successor,
    Core.bex,existClause,univClause,Formula.realize_inf,Formula.realize_sup,Formula.realize_iff,
    Formula.realize_not,memReal,eqReal,Hartogs.ro,Option.elim,limitAt,Omega.voidSet,Omega.nextSet,
    and_assoc]
  exact and_congr_right' (and_congr_right' (not_congr
    ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,(h x).mpr (.inr rfl),h⟩⟩))

private def ClosedAt (E : M → M → Prop) (a s : M) :=
  ∀ d, E d a → (isOrdSet E d ∧ limitAt E d) →
    (∀ b, E b d → ∃ x, E x d ∧ E x s ∧ (E b x ∨ b = x)) → E d s

private theorem clubReal (a s : α) (v : α → M) :
    Core.satisfies E (Core.club a s) v ↔
    (((isOrdSet E (v a) ∧ limitAt E (v a)) ∧ setIncl E (v s) (v a) ∧
      ClosedAt E (v a) (v s)) ∧
      (isOrdSet E (v a) ∧ limitAt E (v a)) ∧ isCofinalIn E (v a) (v s)) := by
  let _ := interpret E
  have co : @Formula.Realize L M (interpret E) α (Core.cofinalSubset a s) v ↔
      isCofinalIn E (v a) (v s) := (cofinalRealize E v a s).1
  simp only [Core.satisfies,Core.club,Core.closed,Core.unbounded,Core.unboundedBelow,
    Core.subset,Core.ordinalLt,Core.ball,Core.bex,existClause,univClause,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_imp,limReal,memReal,eqReal,Option.elim,co,
    ClosedAt,setIncl,and_assoc,and_imp]

private theorem least (H : modelsZF E) (oa : isOrdSet E a) (P : M → Prop)
    {n : ℕ} (p : Form (Option (Fin n))) (v : Fin n → M)
    (r : ∀ x, Core.satisfies E p (fun i => i.elim x v) ↔ P x)
    (ex : ∃ x, E x a ∧ P x) :
    ∃! x, E x a ∧ P x ∧ ∀ z, E z x → ¬ P z := by
  obtain ⟨u,hu⟩ := cut H a P p v r
  obtain ⟨b,hb⟩ := ex
  obtain ⟨x,hx,mn⟩ := oa.2.1 u (fun z hz => ((hu z).mp hz).1) ⟨b,(hu b).mpr hb⟩
  obtain ⟨xa,px⟩ := (hu x).mp hx
  refine ⟨x,⟨xa,px,fun z zx pz => mn z ((hu z).mpr ⟨oa.1 x xa z zx,pz⟩) zx⟩,?_⟩
  rintro z ⟨za,pz,nz⟩
  rcases oa.2.2.2.1 z za x xa with e|e|e
  · exact e
  · exact (mn z ((hu z).mpr ⟨za,pz⟩) e).elim
  · exact (nz x e px).elim

private theorem bounded (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (oa : isOrdSet E a) (c : isCofinality E a k) (ik : E i k)
    (gf : graphOn E f i) (rt : isRange E f t) (ta : setIncl E t a) :
    ∃ b, E b a ∧ setIncl E t b := by
  by_contra bad
  refine tooSmall H ac c ik ⟨oa,ta,?_⟩ (rangeInj H (ordMember (cfInit H c).1 ik) gf rt)
  intro b hb
  by_contra n
  apply bad
  refine ⟨b,hb,fun x hx => ?_⟩
  rcases oa.2.2.2.1 b hb x (ta x hx) with e|e|e
  · exact (n ⟨x,hx,.inr e⟩).elim
  · exact (n ⟨x,hx,.inl e⟩).elim
  · exact e

private def fits (E : M → M → Prop) (s h i g y : M) :=
  E y s ∧ (∀ j z, graphValue E g j z → E z y) ∧
    (¬ limitAt E i → ∀ z, graphValue E h i z → E z y)

private def fitsF (s h i g y : α) : Form α :=
  Core.mem y s ⊓ univ (univ ((Core.eval (↑₂ g) v1 v0).imp (Core.mem v0 (↑₂ y)))) ⊓
  ((Core.empty i ⊔ exist (Core.successor v0 (some i))).imp
    (univ ((Core.eval (some h) (some i) v0).imp (Core.mem v0 (some y)))))

private theorem fitsReal (s h i g y : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (fitsF s h i g y) v ↔
    fits E (v s) (v h) (v i) (v g) (v y) := by
  let _ := interpret E
  simp only [fitsF,fits,Core.empty,Core.successor,univClause,existClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_iff,Formula.realize_sup,Formula.realize_not,realEval,memReal,eqReal,
    Option.elim,limitAt,Omega.voidSet,Omega.nextSet,and_assoc,not_and_or,not_not]

private def pick : Rule 4 :=
  let a := ↑₃ 0
  let s := ↑₃ 1
  let h := ↑₃ 2
  let test := (fitsF (some s) (some h) (some v2) (some v1) v0).not
  (Core.mem v0 a ⊓ fitsF s h v2 v1 v0 ⊓ Core.ball v0 test) ⊔
    (Core.eq v0 (↑₃ 3) ⊓ Core.ball a test)

private theorem pickReal (a s h d i g y : M) :
    ruleValue E pick ![a,s,h,d] i g y ↔
    (E y a ∧ fits E s h i g y ∧ ∀ z, E z y → ¬ fits E s h i g z) ∨
    (y = d ∧ ∀ z, E z a → ¬ fits E s h i g z) := by
  let _ := interpret E
  simp only [ruleValue,Core.satisfies,pick,Core.ball,univClause,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_not,Formula.realize_imp,memReal,eqReal,
    fitsReal,Option.elim,and_assoc]
  rfl

private theorem totalPick (H : modelsZF E) (oa : isOrdSet E a) (s h d : M) :
    total E pick ![a,s,h,d] := by
  intro i _ g _
  simp only [pickReal]
  by_cases ex : ∃ y, E y a ∧ fits E s h i g y
  · obtain ⟨y,hy,u⟩ := least H oa _ (fitsF (some 0) (some 1) (some 2) (some 3) v0)
      ![s,h,i,g] (fun _ => fitsReal _ _ _ _ _ _) ex
    refine ⟨y,.inl hy,?_⟩
    rintro z (hz|⟨_,nz⟩)
    · exact u z hz
    · exact (nz y hy.1 hy.2.1).elim
  · refine ⟨d,.inr ⟨rfl,fun z za hz => ex ⟨z,za,hz⟩⟩,?_⟩
    rintro z (⟨za,hz,_⟩|⟨e,_⟩)
    · exact (ex ⟨z,za,hz⟩).elim
    · exact e

private structure Run (E : M → M → Prop) (a m s h f : M) : Prop where
  graph : graphOn E f m
  into : ∀ {i y}, graphValue E f i y → E y a
  hit : ∀ {i y}, graphValue E f i y → E y s
  inc : ∀ {i j x y}, E i j → graphValue E f i x → graphValue E f j y → E x y
  target : ∀ {i x y}, ¬ limitAt E i → graphValue E h i x → graphValue E f i y → E x y
  minimal : ∀ {i y}, graphValue E f i y → ∀ z, E z y → E z s →
    (∀ j x, E j i → graphValue E f j x → E x z) →
    (¬ limitAt E i → ∀ x, graphValue E h i x → E x z) → False

omit [Nonempty M] in
private theorem dom {g : M} (gf : graphOn E g m) (v : graphValue E g i x) : E i m :=
  (gf.1.1 i).mpr ⟨x,v⟩

omit [Nonempty M] in
private theorem up (oa : isOrdSet E a) (ya : E y a) (bx : E b x) (xy : E x y ∨ x = y) :
    E b y := by
  rcases xy with xy|rfl
  · exact (ordMember oa ya).1 x xy b bx
  · exact bx

private theorem build (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (la : limitAt E a) (co : isCofinalIn E a s) (c : isCofinality E a k)
    (om : isOrdSet E m) (mk : setIncl E m k) {h : M} (seq : increasingCofinal E a k h) :
    ∃ f, Run E a m s h f := by
  have oa := co.1
  obtain ⟨gh,⟨u,ru,_,ua,_⟩,_⟩ := seq
  obtain ⟨d,hd⟩ : ∃ d, E d a := by
    by_contra n
    exact la.1 fun x hx => n ⟨x,hx⟩
  obtain ⟨_,recH⟩ := transfiniteRecursion.{w} pick
  obtain ⟨f,⟨gf,steps⟩,_⟩ := (recH E H ![a,s,h,d] (totalPick H oa s h d)).2.1 m om
  have into {i y} (v : graphValue E f i y) : E y a := by
    obtain ⟨g,_,z,w,r⟩ := steps i (dom gf v)
    obtain rfl := (gf.1.2 i (dom gf v)).unique v w
    rcases (pickReal _ _ _ _ _ _ _).mp r with e|⟨e,_⟩
    · exact e.1
    · exact e.symm ▸ hd
  have step {i y} (v : graphValue E f i y) :
      ∃ g, isRestriction E f i g ∧ graphOn E g i ∧ fits E s h i g y ∧
        ∀ z, E z y → ¬ fits E s h i g z := by
    have hi := dom gf v
    obtain ⟨g,rg,z,w,r⟩ := steps i hi
    obtain rfl := (gf.1.2 i hi).unique v w
    have gg := restrOn H gf (om.1 i hi) rg
    rcases (pickReal _ _ _ _ _ _ _).mp r with ⟨_,fit,mn⟩|⟨_,n⟩
    · exact ⟨g,rg,gg,fit,mn⟩
    obtain ⟨t,rt,_⟩ := existsRange E H g
    have ta : setIncl E t a := by
      intro x hx
      obtain ⟨j,p,hp,q⟩ := (rt x).mp hx
      exact into (i := j) ⟨p,((rg p).mp hp).1,q⟩
    obtain ⟨b,hb,sub⟩ := bounded H ac oa c (mk i hi) gg rt ta
    obtain ⟨x,hx⟩ := (gh.1.1 i).mp (mk i hi)
    have xa := ua x ((ru x).mpr ⟨i,hx⟩)
    obtain ⟨l,hl,bl,xl⟩ : ∃ l, E l a ∧ setIncl E t l ∧ E x l := by
      rcases oa.2.2.2.1 b hb x xa with e|e|e
      · subst b
        obtain ⟨l,hl,xl⟩ := higher oa la xa
        exact ⟨l,hl,fun z hz => (ordMember oa hl).1 x xl z (sub z hz),xl⟩
      · obtain ⟨l,hl,xl⟩ := higher oa la xa
        exact ⟨l,hl,fun z hz => (ordMember oa hl).1 x xl z
          ((ordMember oa xa).1 b e z (sub z hz)),xl⟩
      · exact ⟨b,hb,sub,e⟩
    obtain ⟨p,hp,lp⟩ := co.2.2 l hl
    have pa := co.2.1 p hp
    exfalso
    refine n p pa ⟨hp,fun j z vz => up oa pa (bl z ((rt z).mpr ⟨j,vz⟩)) lp,?_⟩
    intro _ z vz
    rw [(gh.1.2 i (mk i hi)).unique vz hx]
    exact up oa pa xl lp
  refine ⟨f,gf,into,?_,?_,?_,?_⟩
  · intro i y v
    obtain ⟨_,_,_,fit,_⟩ := step v
    exact fit.1
  · intro i j x y ij vx vy
    obtain ⟨g,rg,_,fit,_⟩ := step vy
    obtain ⟨p,hp,q⟩ := vx
    exact fit.2.1 i x ⟨p,(rg p).mpr ⟨hp,i,ij,x,q⟩,q⟩
  · intro i x y n vx vy
    obtain ⟨_,_,_,fit,_⟩ := step vy
    exact fit.2.2 n x vx
  · intro i y vy z zy zs prev tar
    obtain ⟨g,rg,gg,_,mn⟩ := step vy
    refine mn z zy ⟨zs,?_,tar⟩
    intro j x vx
    apply prev j x (dom gg vx)
    obtain ⟨p,hp,q⟩ := vx
    exact ⟨p,((rg p).mp hp).1,q⟩

private def crosses (E : M → M → Prop) (f b i : M) :=
  ∃ x, graphValue E f i x ∧ E b x

private def crossesF (f b i : α) : Form α :=
  exist (Core.eval (some f) (some i) v0 ⊓ Core.mem (some b) v0)

private theorem crossReal (f b i : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (crossesF f b i) v ↔
      crosses E (v f) (v b) (v i) := by
  let _ := interpret E
  simp only [crossesF,crosses,existClause,Formula.realize_inf,realEval,memReal,Option.elim]

private def first (E : M → M → Prop) (m f b i : M) :=
  E i m ∧ crosses E f b i ∧ ∀ j, E j i → ¬ crosses E f b j

private theorem firstEx (H : modelsZF E) (om : isOrdSet E m) (gf : graphOn E f m)
    (ex : ∃ i x, graphValue E f i x ∧ E b x) : ∃! i, first E m f b i := by
  obtain ⟨i,x,v,bx⟩ := ex
  exact least H om (crosses E f b) (crossesF (some 0) (some 1) v0) ![f,b]
    (fun _ => crossReal _ _ _ _) ⟨i,dom gf v,x,v,bx⟩

omit [Nonempty M] in
private theorem strictCo (ld : limitAt E a) (co : isCofinalIn E a s) (ba : E b a) :
    ∃ x, E x s ∧ E b x := by
  obtain ⟨z,za,bz⟩ := higher co.1 ld ba
  obtain ⟨x,hx,zx⟩ := co.2.2 z za
  exact ⟨x,hx,up co.1 (co.2.1 x hx) bz zx⟩

-- Pull a shorter cofinal sequence back to the first indices strictly above its values.
private theorem exactCf (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (cm : isCofinality E m m) (la : limitAt E a)
    (seq : increasingCofinal E a m f) : isCofinality E a m := by
  have om := (cfInit H cm).1
  obtain ⟨gf,⟨s,rs,co⟩,inc⟩ := seq
  have oa := co.1
  obtain ⟨t,ct,_⟩ := (cofinalSequences E H ac a oa).1
  rcases (ordinalComparison E H t m (cfInit H ct).1 om).1 with tm|e|mt
  · obtain ⟨_,_,g,gg,⟨u,ru,cu⟩,_⟩ := (cofinalSequences E H ac a oa).2 t ct |>.2.2.2.1 la
    let p : Form (Option (Option (Fin 3))) :=
      exist (Core.eval (↑₃ 0) v2 v0 ⊓ Core.mem v1 (↑₃ 1) ⊓ crossesF (↑₃ 2) v0 v1 ⊓
        Core.ball v1 (crossesF (some (↑₃ 2)) v1 v0).not)
    have spec (j i) : instanceRel E p ![g,m,f] j i ↔
        ∃ b, graphValue E g j b ∧ first E m f b i := by
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,p,Core.ball,existClause,univClause,
        Formula.realize_inf,Formula.realize_imp,Formula.realize_not,realEval,
        memReal,crossReal,Option.elim,first,and_assoc]
      rfl
    have single (j) (hj : E j t) : ∃! i, instanceRel E p ![g,m,f] j i := by
      obtain ⟨b,v⟩ := (gg.1.1 j).mp hj
      obtain ⟨x,hx,bx⟩ := strictCo la co (cu.2.1 b ((ru b).mpr ⟨j,v⟩))
      obtain ⟨l,w⟩ := (rs x).mp hx
      obtain ⟨i,hi,un⟩ := firstEx H om gf (b := b) ⟨l,x,w,bx⟩
      refine ⟨i,(spec j i).mpr ⟨b,v,hi⟩,fun z hz => ?_⟩
      obtain ⟨b',v',h'⟩ := (spec j z).mp hz
      obtain rfl := (gg.1.2 j hj).unique v' v
      exact un z h'
    obtain ⟨r,⟨gr,vr⟩,_⟩ := exactGraph E H p ![g,m,f] t single
    simp only [spec] at vr
    obtain ⟨q,rq,_⟩ := existsRange E H r
    have qm : setIncl E q m := by
      intro i hi
      obtain ⟨j,v⟩ := (rq i).mp hi
      obtain ⟨_,_,_,h⟩ := (vr j i).mp v
      exact h.1
    obtain ⟨l,hl,sub⟩ := bounded H ac om cm tm gr rq qm
    obtain ⟨x,v⟩ := (gf.1.1 l).mp hl
    obtain ⟨b,hb,xb⟩ := strictCo la cu (co.2.1 x ((rs x).mpr ⟨l,v⟩))
    obtain ⟨j,w⟩ := (ru b).mp hb
    obtain ⟨i,ri⟩ := (gr.1.1 j).mp (dom gg w)
    obtain ⟨hj,b',w',_,⟨y,vy,by'⟩,_⟩ := (vr j i).mp ri
    obtain rfl := (gg.1.2 j hj).unique w' w
    have yx := inc i l y x (sub i ((rq i).mpr ⟨j,ri⟩)) vy v
    have ox := ordMember oa (co.2.1 x ((rs x).mpr ⟨l,v⟩))
    exact (noSelf H x (ox.1 b' (ox.1 y yx b' by') x xb)).elim
  · exact e ▸ ct
  · exact (tooSmall H ac ct mt co (rangeInj H om gf rs)).elim

private theorem supPoint (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (c : isCofinality E a a) (cm : isCofinality E m m) (ma : E m a)
    (lm : limitAt E m) {h : M} (r : Run E a m s h f) (cl : ClosedAt E a s) :
    ∃ d, E d s ∧ isCofinality E d m := by
  have oa := (cfInit H c).1
  have om := (cfInit H cm).1
  obtain ⟨u,ru,_⟩ := existsRange E H f
  have ua : setIncl E u a := by
    intro x hx
    obtain ⟨i,v⟩ := (ru x).mp hx
    exact r.into v
  obtain ⟨d,⟨da,ud,mn⟩,_⟩ := least H oa (setIncl E u)
    (Core.subset (some (0 : Fin 1)) v0) (fun _ => u) (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,Core.subset,Core.ball,univClause,Formula.realize_imp,
        memReal,Option.elim,setIncl]) (bounded H ac oa c ma r.graph ru ua)
  have od := ordMember oa da
  have co : isCofinalIn E d u := by
    refine ⟨od,ud,fun b hb => ?_⟩
    by_contra n
    apply mn b hb
    intro x hx
    rcases od.2.2.2.1 b hb x (ud x hx) with e|e|e
    · exact (n ⟨x,hx,.inr e⟩).elim
    · exact (n ⟨x,hx,.inl e⟩).elim
    · exact e
  have ld : limitAt E d := by
    constructor
    · intro z
      apply lm.1
      intro i hi
      obtain ⟨x,v⟩ := (r.graph.1.1 i).mp hi
      exact z x (ud x ((ru x).mpr ⟨i,v⟩))
    rintro ⟨b,n⟩
    obtain ⟨x,hx,bx⟩ := co.2.2 b ((n b).mpr (.inr rfl))
    obtain ⟨i,v⟩ := (ru x).mp hx
    obtain ⟨j,hj,ij⟩ := higher om lm (dom r.graph v)
    obtain ⟨y,w⟩ := (r.graph.1.1 j).mp hj
    have xy := r.inc ij v w
    have xd := ud x hx
    have yb := (n y).mp (ud y ((ru y).mpr ⟨j,w⟩))
    have xb := up od ((n b).mpr (.inr rfl)) xy yb
    rcases bx with bx|rfl
    · exact noSelf H b ((ordMember od ((n b).mpr (.inr rfl))).1 x xb b bx)
    · exact noSelf H b xb
  refine ⟨d,cl d da ⟨od,ld⟩ ?_,exactCf H ac cm ld
    ⟨r.graph,⟨u,ru,co⟩,fun _ _ _ _ => r.inc⟩⟩
  intro b hb
  obtain ⟨x,hx,bx⟩ := co.2.2 b hb
  obtain ⟨i,v⟩ := (ru x).mp hx
  exact ⟨x,ud x hx,r.hit v,bx⟩

private theorem nextBelow (H : modelsZF E) (om : isOrdSet E m) (lm : limitAt E m)
    (im : E i m) : ∃ j, E j m ∧ Omega.nextSet E i j := by
  obtain ⟨j,⟨jm,ij,mn⟩,_⟩ := least H om (E i)
    (Core.mem (some (0 : Fin 1)) v0) (fun _ => i)
    (fun _ => memReal E _ _ _) (higher om lm im)
  have oj := ordMember om jm
  refine ⟨j,jm,fun x => ⟨fun xj => ?_,?_⟩⟩
  · rcases oj.2.2.2.1 x xj i ij with e|e|e
    · exact .inr e
    · exact .inl e
    · exact (mn x xj e).elim
  · rintro (e|rfl)
    · exact oj.1 i ij x e
    · exact ij

variable {h d : M}

-- At a nonlimit index the history has at most one last value.
omit [Nonempty M] in
private theorem prevBound (r : Run E a m a h f) (im : E i m) (om : isOrdSet E m)
    (ni : ¬ limitAt E i) (od : isOrdSet E d) (ld : limitAt E d) (bd : E b d)
    (prev : ∀ j x, E j i → graphValue E f j x → E x d) :
    ∃ z, E z d ∧ E b z ∧ ∀ j x, E j i → graphValue E f j x → E x z := by
  obtain ⟨u,ud,bu⟩ := higher od ld bd
  by_cases empty : Omega.voidSet E i
  · exact ⟨u,ud,bu,fun j _ ji _ => (empty j ji).elim⟩
  obtain ⟨l,n⟩ : ∃ l, Omega.nextSet E l i := by
    by_contra no
    exact ni ⟨empty,no⟩
  have li := (n l).mpr (.inr rfl)
  have hl := om.1 i im l li
  obtain ⟨y,w⟩ := (r.graph.1.1 l).mp hl
  have yd := prev l y li w
  obtain ⟨z,zd,bz,yz⟩ : ∃ z, E z d ∧ E b z ∧ E y z := by
    rcases od.2.2.2.1 b bd y yd with e|e|e
    · exact ⟨u,ud,bu,e ▸ bu⟩
    · obtain ⟨z,zd,yz⟩ := higher od ld yd
      exact ⟨z,zd,(ordMember od zd).1 y yz b e,yz⟩
    · exact ⟨u,ud,bu,(ordMember od ud).1 b bu y e⟩
  refine ⟨z,zd,bz,fun j x ji v => ?_⟩
  rcases (n j).mp ji with jl|rfl
  · exact (ordMember od zd).1 y yz x (r.inc jl v w)
  · rwa [(r.graph.1.2 j hl).unique v w]

omit [Nonempty M] in
private theorem continuous (om : isOrdSet E m) (oa : isOrdSet E a) (r : Run E a m a h f)
    (v : graphValue E f i x) (li : limitAt E i) (bx : E b x) :
    ∃ j y, E j i ∧ graphValue E f j y ∧ E b y := by
  have xa := r.into v
  have ox := ordMember oa xa
  by_contra no
  apply r.minimal v b bx (oa.1 x xa b bx) _ (fun n => (n li).elim)
  intro j y ji w
  rcases ox.2.2.2.1 b bx y (r.inc ji w v) with e|e|e
  · have oi := ordMember om (dom r.graph v)
    obtain ⟨l,li',jl⟩ := higher oi li ji
    obtain ⟨z,u⟩ := (r.graph.1.1 l).mp (om.1 i (dom r.graph v) l li')
    exact (no ⟨l,z,li',u,e.symm ▸ r.inc jl w u⟩).elim
  · exact (no ⟨j,y,ji,w,e⟩).elim
  · exact e

omit [Nonempty M] in
private theorem successorValue (oa : isOrdSet E a) (om : isOrdSet E m)
    (gh : graphOn E h m) (r : Run E a m a h f) (v : graphValue E f i x)
    (ni : ¬ limitAt E i) : ∃ b, Omega.nextSet E b x := by
  have im := dom r.graph v
  obtain ⟨b,w⟩ := (gh.1.1 i).mp im
  have bx := r.target ni w v
  by_contra no
  have lx : limitAt E x := ⟨fun z => z b bx,no⟩
  have xa := r.into v
  obtain ⟨z,zx,bz,prev⟩ := prevBound r im om ni (ordMember oa xa) lx bx
    (fun _ _ ji u => r.inc ji u v)
  apply r.minimal v z zx (oa.1 x xa z zx) prev
  intro _ y u
  rwa [(gh.1.2 i im).unique u w]

private theorem cofinalRun (H : modelsZF E) (lm : limitAt E m) (om : isOrdSet E m)
    (seq : increasingCofinal E a m h) (r : Run E a m a h f) (rs : isRange E f s) :
    isCofinalIn E a s := by
  obtain ⟨gh,⟨u,ru,co⟩,inc⟩ := seq
  refine ⟨co.1,?_,fun b hb => ?_⟩
  · intro x hx
    obtain ⟨i,v⟩ := (rs x).mp hx
    exact r.into v
  obtain ⟨x,hx,bx⟩ := co.2.2 b hb
  obtain ⟨i,v⟩ := (ru x).mp hx
  obtain ⟨j,jm,n⟩ := nextBelow H om lm (dom gh v)
  obtain ⟨y,w⟩ := (gh.1.1 j).mp jm
  obtain ⟨z,p⟩ := (r.graph.1.1 j).mp jm
  have xy := inc i j x y ((n i).mpr (.inr rfl)) v w
  have yz := r.target (fun l => l.2 ⟨i,n⟩) w p
  have oz := ordMember co.1 (r.into p)
  have xz := oz.1 y yz x xy
  refine ⟨z,(rs z).mpr ⟨j,p⟩,.inl ?_⟩
  rcases bx with bx|rfl
  · exact oz.1 x xz b bx
  · exact xz

private theorem closedRun (H : modelsZF E) (la : limitAt E a) (om : isOrdSet E m)
    (r : Run E a m a h f) (rs : isRange E f s) (co : isCofinalIn E a s) :
    ClosedAt E a s := by
  rintro d da ⟨od,ld⟩ unb
  by_contra miss
  obtain ⟨y,hy,dy⟩ := strictCo la co da
  obtain ⟨l,w⟩ := (rs y).mp hy
  obtain ⟨i,⟨im,⟨x,v,dx⟩,mn⟩,_⟩ := firstEx H om r.graph (b := d) ⟨l,y,w,dy⟩
  have prev (j z) (ji : E j i) (u : graphValue E f j z) : E z d := by
    rcases co.1.2.2.2.1 z (r.into u) d da with e|e|e
    · exact (miss (e ▸ (rs z).mpr ⟨j,u⟩)).elim
    · exact e
    · exact (mn j ji ⟨z,u,e⟩).elim
  by_cases li : limitAt E i
  · exact r.minimal v d dx da prev (fun n => (n li).elim)
  obtain ⟨b,bd⟩ : ∃ b, E b d := by
    by_contra n
    exact ld.1 fun z hz => n ⟨z,hz⟩
  obtain ⟨z,zd,_,bound⟩ := prevBound r im om li od ld bd prev
  obtain ⟨p,pd,ps,zp⟩ := unb z zd
  obtain ⟨j,u⟩ := (rs p).mp ps
  have px := (ordMember co.1 (r.into v)).1 d dx p pd
  rcases om.2.2.2.1 j (dom r.graph u) i im with e|e|e
  · subst j
    exact noSelf H x (by rwa [(r.graph.1.2 i im).unique u v] at px)
  · exact noSelf H p (up od pd (bound j p e u) zp)
  · exact noSelf H p ((ordMember co.1 (r.into u)).1 x (r.inc e v u) p px)

private theorem small (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (oa : isOrdSet E a) (om : isOrdSet E m) (lm : limitAt E m)
    (gh : graphOn E h m) (r : Run E a m a h f) (v : graphValue E f i x) :
    ∃ t, isCofinality E x t ∧ E t m := by
  have ox := ordMember oa (r.into v)
  have im := dom r.graph v
  obtain ⟨t,ct,_⟩ := (cofinalSequences E H ac x ox).1
  refine ⟨t,ct,?_⟩
  have cmp := ordinalComparison E H m t om (cfInit H ct).1
  by_contra bad
  have mt : setIncl E m t := by
    apply cmp.2.2.2.1.mpr
    rcases cmp.1 with e|e|e
    · exact .inl e
    · exact .inr e
    · exact (bad e).elim
  by_cases li : limitAt E i
  · obtain ⟨g,rg,_⟩ := existsRestriction E H f i
    have gg := restrOn H r.graph (om.1 i im) rg
    obtain ⟨q,rq,_⟩ := existsRange E H g
    refine tooSmall H ac ct (mt i im) (s := q) ⟨ox,?_,?_⟩
      (rangeInj H (ordMember om im) gg rq)
    · intro y hy
      obtain ⟨j,u⟩ := (rq y).mp hy
      apply r.inc (dom gg u) _ v
      obtain ⟨p,hp,l⟩ := u
      exact ⟨p,((rg p).mp hp).1,l⟩
    · intro b bx
      obtain ⟨j,y,ji,⟨p,hp,l⟩,by'⟩ := continuous om oa r v li bx
      exact ⟨y,(rq y).mpr ⟨j,p,(rg p).mpr ⟨hp,j,ji,y,l⟩,l⟩,.inl by'⟩
  obtain ⟨b,n⟩ := successorValue oa om gh r v li
  obtain ⟨z,hz,nz⟩ := ((cofinalSequences E H ac x ox).2 t ct).2.2.1 b n
  obtain ⟨j,jm,ij⟩ := higher om lm im
  rcases (nz j).mp (mt j jm) with e|e
  · exact hz j e
  · exact hz i (e ▸ ij)

end ClubProof
open ClubProof

theorem clubCofinality : Specs.JointFoundations.FND02.clubCofinality_type.{w} := by
  intro M _ E H ac k m s hk hm mk hs
  obtain ⟨_,ck⟩ := (cofinalRealize E ![k,m,s] 0 0).2.2.mp hk
  obtain ⟨inf,cm⟩ := (cofinalRealize E ![k,m,s] 1 1).2.2.mp hm
  obtain ⟨init,o,ho,sub⟩ := (sizeRealize E ![k,m,s] 1 1).2.2.2.mp inf
  have lm := infiniteInitialLimit E H m o init ho sub
  obtain ⟨⟨⟨ok,lk⟩,_,cl⟩,_,co⟩ := (clubReal 0 2 ![k,m,s]).mp hs
  obtain ⟨_,_,h,seq⟩ := ((cofinalSequences E H ac k ok).2 k ck).2.2.2.1 lk
  obtain ⟨f,r⟩ := build H ac lk co ck init.1 (ok.1 m mk) seq
  exact supPoint H ac ck cm mk lm r cl

theorem continuousCofinalClub :
    Specs.JointFoundations.FND02.continuousCofinalClub_type.{w} := by
  intro M _ E H ac a oa la m c
  have init := cfInit H c
  obtain ⟨⟨o,ho,sub⟩,_,h,seq⟩ := ((cofinalSequences E H ac a oa).2 m c).2.2.2.1 la
  have lm := infiniteInitialLimit E H m o init ho sub
  have self : isCofinalIn E a a := ⟨oa,fun _ t => t,fun b hb => ⟨b,hb,.inr rfl⟩⟩
  obtain ⟨f,r⟩ := build H ac la self c init.1 (fun _ t => t) seq
  obtain ⟨s,rs,_⟩ := existsRange E H f
  have co := cofinalRun H lm init.1 seq r rs
  refine ⟨f,s,⟨r.graph,⟨s,rs,co⟩,fun _ _ _ _ => r.inc⟩,rs,
    (clubReal 0 1 ![a,s]).mpr ⟨⟨⟨oa,la⟩,co.2.1,closedRun H la init.1 r rs co⟩,⟨oa,la⟩,co⟩,
    ?_,fun i x v => ⟨fun li _ bx => ClubProof.continuous init.1 oa r v li bx,
      successorValue oa init.1 seq.1 r v⟩⟩
  intro x hx
  obtain ⟨i,v⟩ := (rs x).mp hx
  exact small H ac oa init.1 lm seq.1 r v

end JointFoundations.FND02
