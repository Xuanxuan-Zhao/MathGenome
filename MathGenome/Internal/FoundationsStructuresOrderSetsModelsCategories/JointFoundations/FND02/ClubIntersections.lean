import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClubIntersections
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Stationarity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.OrdinalRec
open private extSet memReal eqReal power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private higher tooSmall from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {a b k l s f i j x y d t I : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

private theorem limReal (a : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.nonzeroLimit a) s ↔ isLimitOrdinal E (s a) := by
  let _ := interpret E
  simp only [Core.nonzeroLimit,Core.ordinalZero,Core.ordinalSucc,Core.empty,Core.successor,
    Core.bex,existClause,univClause,Formula.realize_inf,Formula.realize_sup,Formula.realize_not,
    Formula.realize_iff,Hartogs.ro,memReal,eqReal,Option.elim,isLimitOrdinal,limitAt,
    Omega.voidSet,Omega.nextSet,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => not_congr
    ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,(h x).mpr (.inr rfl),h⟩⟩

private theorem clubR (a t : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.club a t) s ↔ isClub E (s a) (s t) := by
  let _ := interpret E
  simp only [Core.club,Core.closed,Core.unbounded,Core.unboundedBelow,Core.cofinalSubset,
    Core.ordinalLt,Core.subset,Core.ball,Core.bex,existClause,univClause,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_imp,limReal,Hartogs.ro,memReal,eqReal,Option.elim,
    isClub,setIncl,meetsTails,and_assoc]
  constructor
  · rintro ⟨h,u,c,_,_,_,r⟩
    refine ⟨h,u,fun d hd l m => c d hd ⟨l,m⟩,fun x hx => ?_⟩
    obtain ⟨y,hy,e⟩ := r x hx
    exact ⟨y,u y hy,hy,e⟩
  · rintro ⟨h,u,c,r⟩
    refine ⟨h,u,fun d hd m => c d hd m.1 m.2,h,h.1,u,fun x hx => ?_⟩
    obtain ⟨y,_,hy,e⟩ := r x hx
    exact ⟨y,hy,e⟩

theorem clubRealize : Specs.JointFoundations.FND02.clubRealize_type.{w} := by
  intro M _ E α s a f t
  let _ := interpret E
  refine ⟨clubR _ _ _,?_⟩
  simp only [Core.satisfies,Core.stationary,Core.stationaryBelow,Core.diagonalIntersection,
    Core.subset,Core.ball,Core.bex,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_iff,limReal,Hartogs.ro,memReal,clubR,realGraph,
    realEval,Option.elim,isStationary,setIncl,isDiagonal,and_assoc,iff_self,and_self]

namespace Clubs
variable {n : ℕ}

private theorem appR (p : Form (Option (Option (Fin n)))) (x y : α) (u : Fin n → α)
    (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.applyReplacement p x y u) s ↔
    instanceRel E p (fun i => s (u i)) (s x) (s y) := by
  let _ := interpret E
  simp only [Core.applyReplacement,Formula.realize_relabel,instanceRel,Core.satisfies]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with (_|_|i) <;> rfl

/-- Separate the fibers of a definable relation, then apply the model’s choice axiom. -/
theorem choose (H : modelsZF E) (ac : satisfies E choiceAx default)
    (I A : M) (R : M → M → Prop) (p : Form (Option (Option (Fin n)))) (v : Fin n → M)
    (spec : ∀ x y, instanceRel E p v x y ↔ R x y)
    (ex : ∀ x, E x I → ∃ y, E y A ∧ R x y) :
    ∃ f, graphOn E f I ∧ ∀ x y, graphValue E f x y → E y A ∧ R x y := by
  let q : Form (Option (Option (Fin (n+1)))) := univ
    ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓
      Core.applyReplacement p v2 v0 (fun i => ↑₃ i.succ)))
  let w : Fin (n+1) → M := Fin.cons A v
  have qs (x b) : instanceRel E q w x b ↔ ∀ y, E y b ↔ E y A ∧ R x y := by
    let _ := interpret E
    unfold instanceRel
    simp only [Core.satisfies,q,w,univClause,Formula.realize_iff,Formula.realize_inf,
      memReal,appR,Option.elim,Fin.cons_zero,Fin.cons_succ,spec]
  have fn (x) (_ : E x I) : ∃! b, instanceRel E q w x b := by
    let r : Form (Option (Fin (n+1))) :=
      Core.applyReplacement p (some 0) v0 (fun i => some i.succ)
    obtain ⟨b,hb⟩ := cut H A (R x) r (Fin.cons x v) (by
      intro y
      let _ := interpret E
      simp only [Core.satisfies,r,appR,Option.elim,Fin.cons_zero,Fin.cons_succ,spec])
    exact ⟨b,(qs x b).mpr hb,fun c hc => extSet H fun y =>
      ((qs x c).mp hc y).trans (hb y).symm⟩
  obtain ⟨g,⟨gg,hg⟩,_⟩ := exactGraph E H q w I fn
  have ne (x) (hx : E x I) (b) (h : graphValue E g x b) : ∃ y, E y b := by
    obtain ⟨y,hy⟩ := ex x hx
    exact ⟨y,((qs x b).mp ((hg x b).mp h).2 y).mpr hy⟩
  obtain ⟨f,gf,hf⟩ := (choiceSemantics E).mp ac I g ⟨gg,ne⟩
  refine ⟨f,gf,fun x y h => ?_⟩
  have hx := (gf.1.1 x).mpr ⟨y,h⟩
  obtain ⟨b,hb⟩ := (gg.1.1 x).mp hx
  obtain ⟨z,hz,hv⟩ := hf x hx b hb
  obtain rfl := (gf.1.2 x hx).unique h hv
  exact ((qs x b).mp ((hg x b).mp hb).2 y).mp hz

structure Context (E : M → M → Prop) (k : M) : Prop where
  zf : modelsZF E
  ac : satisfies E choiceAx default
  reg : regularUncountable E k

variable (C : Context E k)
include C

theorem Context.ord : isOrdSet E k := C.reg.1.1
theorem Context.lim : isLimitOrdinal E k := by
  obtain ⟨o,ho,h⟩ := C.reg.2.2
  exact ⟨C.ord,infiniteInitialLimit E C.zf k o C.reg.1 ho (C.ord.1 o h)⟩

/-- Choose preimages to inject the range into the domain and apply regularity. -/
theorem bound (hi : injectsInto E I l) (hl : E l k) (gf : graphOn E f I)
    (into : ∀ x y, graphValue E f x y → E y k) :
    ∃ b, E b k ∧ ∀ x y, graphValue E f x y → E y b := by
  obtain ⟨s,rs,_⟩ := existsRange E C.zf f
  let p : Form (Option (Option (Fin 1))) := Core.eval (↑₂ 0) v0 v1
  obtain ⟨g,gg,hg⟩ := choose C.zf C.ac s I (fun y x => graphValue E f x y)
    p (fun _ => f) (fun _ _ => realEval _ _ _ _) (by
      intro y hy
      obtain ⟨x,hx⟩ := (rs y).mp hy
      exact ⟨x,(gf.1.1 x).mpr ⟨y,hx⟩,hx⟩)
  have inj : injectsInto E s I :=
    ⟨g,gg,fun x y h => (hg x y h).1,fun x y z u v =>
      (gf.1.2 z (hg x z u).1).unique (hg x z u).2 (hg y z v).2⟩
  have sub : setIncl E s k := by
    intro y hy
    obtain ⟨x,hx⟩ := (rs y).mp hy
    exact into x y hx
  by_contra bad
  refine tooSmall C.zf C.ac C.reg.2.1 hl ⟨C.ord,sub,?_⟩ (injectionTrans C.zf inj hi)
  intro b hb
  by_contra no
  refine bad ⟨b,hb,fun x y h => ?_⟩
  have hy := (rs y).mpr ⟨x,h⟩
  rcases C.ord.2.2.2.1 b hb y (into x y h) with e|e|e
  · exact (no ⟨y,hy,.inr e⟩).elim
  · exact (no ⟨y,hy,.inl e⟩).elim
  · exact e


open Core.Recursion

/-- The successor rule defaults to a on inputs outside k, making it total on all histories. -/
theorem iterateGraph (gf : graphOn E f k) (into : ∀ x y, graphValue E f x y → E y k)
    (ha : E a k) {o : M} (ho : Omega.leastInductive E o) :
    ∃ g, graphOn E g o ∧ (∃ i, graphValue E g i a) ∧
      ∀ i x, graphValue E g i x → E x k ∧
        ∃ j y, graphValue E g j y ∧ graphValue E f x y := by
  let S : Rule 3 := Core.eval (↑₃ 0) v1 v0 ⊔
    ((Core.mem v1 (↑₃ 1)).not ⊓ Core.eq v0 (↑₃ 2))
  let v := ![f,k,a]
  have sr (i x y) : ruleValue E S v i x y ↔ graphValue E f x y ∨ (¬ E x k ∧ y = a) := by
    let _ := interpret E
    simp only [ruleValue,Core.satisfies,S,Formula.realize_sup,Formula.realize_inf,
      Formula.realize_not,memReal,realEval,eqReal,Option.elim]
    rfl
  have fn (i) (_ : isOrdSet E i) (x) : ∃! y, ruleValue E S v i x y := by
    simp only [sr]
    by_cases hx : E x k
    · simpa only [hx,not_true_eq_false,false_and,or_false] using gf.1.2 x hx
    · refine ⟨a,.inr ⟨hx,rfl⟩,?_⟩
      rintro y (h|h)
      · exact (hx ((gf.1.1 x).mpr ⟨y,h⟩)).elim
      · exact h.2
  obtain ⟨p,hp⟩ := ordinalCaseRule.{w} S S
  obtain ⟨spec,tot⟩ := hp E C.zf v a
  have nat := omegaOrder E C.zf o ho
  have oo := ordOfTransitiveMembers C.zf (a := o) nat.1 (fun i hi => (nat.2 i hi).1)
  obtain ⟨_,recH⟩ := transfiniteRecursion.{w} p
  obtain ⟨g,⟨gg,steps⟩,_⟩ :=
    (recH E C.zf _ (tot fn (fun i oi _ x _ => fn i oi x))).2.1 o oo
  have casesG (i x) (h : graphValue E g i x) :
      (Omega.voidSet E i → x = a) ∧
      ∀ j, Omega.nextSet E j i → ∀ z, graphValue E g j z →
        graphValue E f z x ∨ (¬ E z k ∧ x = a) := by
    have hi := (gg.1.1 i).mpr ⟨x,h⟩
    obtain ⟨r,hr,y,hy,w⟩ := steps i hi
    obtain rfl := (gg.1.2 i hi).unique h hy
    have c := (spec i r x).mp w
    refine ⟨c.1,?_⟩
    rintro j nj z ⟨u,hu,q⟩
    exact (sr j z x).mp (c.2.1 j nj z ⟨u,(hr u).mpr
      ⟨hu,j,(nj j).mpr (.inr rfl),z,q⟩,q⟩)
  refine ⟨g,gg,?_,fun i x h => ?_⟩
  · obtain ⟨i,hi,zi⟩ := ho.1.1
    obtain ⟨x,hx⟩ := (gg.1.1 i).mp hi
    exact ⟨i,(casesG i x hx).1 zi ▸ hx⟩
  · have hi := (gg.1.1 i).mpr ⟨x,h⟩
    have hx : E x k := by
      rcases (nat.2 i hi).2.2.1 with z|⟨j,hj,nj⟩
      · rwa [(casesG i x h).1 z]
      obtain ⟨z,hz⟩ := (gg.1.1 j).mp hj
      rcases (casesG i x h).2 j nj z hz with e|⟨_,rfl⟩
      · exact into z x e
      · exact ha
    obtain ⟨j,hj,nj⟩ := ho.1.2 i hi
    obtain ⟨y,hy⟩ := (gg.1.1 j).mp hj
    exact ⟨hx,j,y,hy,((casesG j y hy).2 i nj x h).resolve_right (fun e => e.1 hx)⟩

/-- Iterate a choice of R-successors through internal omega. The union of the range
is a limit below k with entire R-steps arbitrarily high below it. -/
theorem approach (R : M → M → Prop) (p : Form (Option (Option (Fin n)))) (v : Fin n → M)
    (spec : ∀ x y, instanceRel E p v x y ↔ R x y)
    (ex : ∀ x, E x k → ∃ y, E y k ∧ R x y)
    (inc : ∀ x y, R x y → E x y) (ha : E a k) :
    ∃ d, E d k ∧ isLimitOrdinal E d ∧ E a d ∧
      ∀ x, E x d → ∃ u v, E x u ∧ E u d ∧ E v d ∧ R u v := by
  obtain ⟨f,gf,hf⟩ := choose C.zf C.ac k k R p v spec ex
  obtain ⟨o,ho,ok⟩ := C.reg.2.2
  obtain ⟨g,gg,⟨i,ia⟩,step⟩ := iterateGraph C gf (fun x y h => (hf x y h).1) ha ho
  obtain ⟨b,hb,bd⟩ := bound C (inclusionInjection C.zf (a := o) (fun _ h => h))
    ok gg (fun j x h => (step j x h).1)
  obtain ⟨s,rs,_⟩ := existsRange E C.zf g
  obtain ⟨d,ud⟩ := unionSet C.zf s
  have lt (j x) (h : graphValue E g j x) : E x d := by
    obtain ⟨t,y,ty,xy⟩ := (step j x h).2
    exact (ud x).mpr ⟨y,(rs y).mpr ⟨t,ty⟩,inc x y (hf x y xy).2⟩
  have sub : setIncl E d b := by
    intro x hx
    obtain ⟨y,hy,xy⟩ := (ud x).mp hx
    obtain ⟨j,hj⟩ := (rs y).mp hy
    exact (ordMember C.ord hb).1 y (bd j y hj) x xy
  have od : isOrdSet E d := by
    refine ordOfTransitiveMembers C.zf (a := d) ?_
      (fun x hx => (ordMember (ordMember C.ord hb) (sub x hx)).1)
    intro x hx t tx
    obtain ⟨y,hy,xy⟩ := (ud x).mp hx
    obtain ⟨j,hj⟩ := (rs y).mp hy
    exact (ud t).mpr ⟨y,hy,(ordMember C.ord (step j y hj).1).1 x xy t tx⟩
  have dk : E d k := by
    rcases (ordinalComparison E C.zf d b od (ordMember C.ord hb)).2.2.2.1.mp sub with e|rfl
    · exact C.ord.1 b hb d e
    · exact hb
  have up (x) (hx : E x d) : ∃ u v, E x u ∧ E u d ∧ E v d ∧ R u v := by
    obtain ⟨u,hu,xu⟩ := (ud x).mp hx
    obtain ⟨j,hj⟩ := (rs u).mp hu
    obtain ⟨t,y,ty,uy⟩ := (step j u hj).2
    exact ⟨u,y,xu,lt j u hj,lt t y ty,(hf u y uy).2⟩
  refine ⟨d,dk,⟨od,fun z => z a (lt i a ia),?_⟩,lt i a ia,up⟩
  rintro ⟨x,nx⟩
  have xd := (nx x).mpr (.inr rfl)
  obtain ⟨u,_,xu,hu,_⟩ := up x xd
  apply noSelf C.zf x
  rcases (nx u).mp hu with ux|rfl
  · exact (ordMember od xd).1 u ux x xu
  · exact xu


omit C [Nonempty M] in
private theorem strictTail (lim : isLimitOrdinal E d) (m : meetsTails E d s)
    (hx : E x d) : ∃ y, E y d ∧ E y s ∧ E x y := by
  obtain ⟨z,hz,xz⟩ := higher lim.1 lim.2 hx
  obtain ⟨y,hy,ys,e⟩ := m z hz
  refine ⟨y,hy,ys,?_⟩
  rcases e with e|rfl
  · exact (ordMember lim.1 hy).1 z e x xz
  · exact xz

omit C [Nonempty M] in
private theorem both (lim : isLimitOrdinal E d) (hi : E i d) (hx : E x d) :
    ∃ z, E z d ∧ E i z ∧ E x z := by
  rcases lim.1.2.2.2.1 i hi x hx with e|e|e
  · subst i
    obtain ⟨z,hz,xz⟩ := higher lim.1 lim.2 hx
    exact ⟨z,hz,xz,xz⟩
  · obtain ⟨z,hz,xz⟩ := higher lim.1 lim.2 hx
    exact ⟨z,hz,(ordMember lim.1 hz).1 x xz i e,xz⟩
  · obtain ⟨z,hz,iz⟩ := higher lim.1 lim.2 hi
    exact ⟨z,hz,iz,(ordMember lim.1 hz).1 i iz x e⟩

/-- At stage x meet the clubs indexed by I ∩ (J ∪ x). For small intersections J = I,
while for diagonal intersections I = k and J is empty. -/
private theorem family (J : M) (gf : graphOn E f I)
    (clubs : ∀ i c, graphValue E f i c → isClub E k c)
    (small : ∀ x, E x k → ∃ A l, injectsInto E A l ∧ E l k ∧
      ∀ i, E i A ↔ E i I ∧ (E i J ∨ E i x)) :
    ∃ t, (∀ d, E d t ↔ E d k ∧
      ∀ i c, graphValue E f i c → (E i J ∨ E i d) → E d c) ∧ isClub E k t := by
  let P (d : M) := ∀ i c, graphValue E f i c → (E i J ∨ E i d) → E d c
  let q : Form (Option (Fin 2)) := univ (univ
    ((Core.eval (↑₃ 0) v1 v0).imp
      ((Core.mem v1 (↑₃ 1) ⊔ Core.mem v1 v2).imp (Core.mem v2 v0))))
  obtain ⟨t,ht⟩ := cut C.zf k P q ![f,J] (by
    intro d
    let _ := interpret E
    simp only [Core.satisfies,P,q,univClause,Formula.realize_imp,Formula.realize_sup,
      realEval,memReal,Option.elim]
    rfl)
  have sub : setIncl E t k := fun d h => ((ht d).mp h).1
  refine ⟨t,ht,C.lim,sub,?_,?_⟩
  · intro d hd lim m
    refine (ht d).mpr ⟨hd,fun i c h act => (clubs i c h).2.2.1 d hd lim ?_⟩
    intro x hx
    obtain ⟨z,hz,iz,xz⟩ : ∃ z, E z d ∧ (E i J ∨ E i z) ∧ E x z := by
      rcases act with e|e
      · obtain ⟨z,hz,xz⟩ := higher lim.1 lim.2 hx
        exact ⟨z,hz,.inl e,xz⟩
      obtain ⟨z,hz,iz,xz⟩ := both lim e hx
      exact ⟨z,hz,.inr iz,xz⟩
    obtain ⟨y,hy,yt,zy⟩ := strictTail lim m hz
    have tr := (ordMember lim.1 hy).1 z zy
    exact ⟨y,hy,((ht y).mp yt).2 i c h (iz.imp_right (tr i)),.inl (tr x xz)⟩
  let R (x y : M) := E x y ∧ ∀ i c, graphValue E f i c → (E i J ∨ E i x) →
    ∃ z, E z y ∧ E z c ∧ E x z
  let p : Form (Option (Option (Fin 2))) := Core.mem v1 v0 ⊓ univ (univ
    ((Core.eval (some (↑₃ 0)) v1 v0).imp
      ((Core.mem v1 (some (↑₃ 1)) ⊔ Core.mem v1 (↑₃ v0)).imp
        (Core.bex v2 (Core.mem v0 v1 ⊓ Core.mem (some (↑₃ v0)) v0)))))
  have spec (x y) : instanceRel E p ![f,J] x y ↔ R x y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,R,Core.bex,univClause,existClause,
      Formula.realize_imp,Formula.realize_inf,Formula.realize_sup,realEval,memReal,Option.elim]
    rfl
  have ex (x) (hx : E x k) : ∃ y, E y k ∧ R x y := by
    obtain ⟨A,l,il,hl,hA⟩ := small x hx
    let T (i z : M) := ∃ c, graphValue E f i c ∧ E z c ∧ E x z
    let r : Form (Option (Option (Fin 2))) := exist
      (Core.eval (↑₃ 0) v2 v0 ⊓ Core.mem v1 v0 ⊓ Core.mem (↑₃ 1) v1)
    obtain ⟨g,gg,hg⟩ := choose C.zf C.ac A k T r ![f,x] (by
      intro i z
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,r,T,existClause,Formula.realize_inf,
        realEval,memReal,Option.elim,and_assoc]
      rfl) (by
      intro i hi
      obtain ⟨c,hc⟩ := (gf.1.1 i).mp ((hA i).mp hi).1
      obtain ⟨z,hz,zc,xz⟩ := strictTail C.lim (clubs i c hc).2.2.2 hx
      exact ⟨z,hz,c,hc,zc,xz⟩)
    obtain ⟨b,hb,bd⟩ := bound C il hl gg (fun i z h => (hg i z h).1)
    obtain ⟨y,hy,by',xy⟩ := both C.lim hb hx
    refine ⟨y,hy,xy,fun i c h act => ?_⟩
    have hi := (gf.1.1 i).mpr ⟨c,h⟩
    obtain ⟨z,hz⟩ := (gg.1.1 i).mp ((hA i).mpr ⟨hi,act⟩)
    obtain ⟨_,u,hu,zu,xz⟩ := hg i z hz
    obtain rfl := (gf.1.2 i hi).unique h hu
    exact ⟨z,(ordMember C.ord hy).1 b by' z (bd i z hz),zu,xz⟩
  intro a ha
  obtain ⟨d,hd,lim,ad,up⟩ := approach C R p ![f,J] spec ex (fun _ _ h => h.1) ha
  refine ⟨d,hd,(ht d).mpr ⟨hd,fun i c h act =>
    (clubs i c h).2.2.1 d hd lim ?_⟩,.inl ad⟩
  intro x hx
  obtain ⟨w,hw,iw,xw⟩ : ∃ w, E w d ∧ (E i J ∨ E i w) ∧ E x w := by
    rcases act with e|e
    · obtain ⟨w,hw,xw⟩ := higher lim.1 lim.2 hx
      exact ⟨w,hw,.inl e,xw⟩
    obtain ⟨w,hw,iw,xw⟩ := both lim e hx
    exact ⟨w,hw,.inr iw,xw⟩
  obtain ⟨u,v,wu,hu,hv,r⟩ := up w hw
  have tr := (ordMember lim.1 hu).1 w wu
  obtain ⟨z,zv,zc,uz⟩ := r.2 i c h (iw.imp_right (tr i))
  have hz := lim.1.1 v hv z zv
  exact ⟨z,hz,zc,.inl ((ordMember lim.1 hz).1 u uz x (tr x xw))⟩


theorem smallIntersection (hi : injectsInto E I l) (hl : E l k) (gf : graphOn E f I)
    (clubs : ∀ i c, graphValue E f i c → isClub E k c) :
    ∃ t, (∀ d, E d t ↔ E d k ∧ ∀ i c, graphValue E f i c → E d c) ∧ isClub E k t := by
  obtain ⟨t,ht,ct⟩ := family C I gf clubs (fun x _ =>
    ⟨I,l,hi,hl,fun i => ⟨fun h => ⟨h,.inl h⟩,And.left⟩⟩)
  refine ⟨t,fun d => (ht d).trans (and_congr_right fun _ => ⟨?_,?_⟩),ct⟩
  · exact fun h i c v => h i c v (.inl ((gf.1.1 i).mpr ⟨c,v⟩))
  · exact fun h i c v _ => h i c v

theorem diagonal (gf : graphOn E f k)
    (clubs : ∀ i c, graphValue E f i c → isClub E k c) :
    ∃ t, isDiagonal E k f t ∧ isClub E k t := by
  obtain ⟨o,ho,_⟩ := C.reg.2.2
  obtain ⟨z,_,hz⟩ := ho.1.1
  obtain ⟨t,ht,ct⟩ := family C z gf clubs (fun x hx =>
    ⟨x,x,inclusionInjection C.zf (fun _ h => h),hx,fun i =>
      ⟨fun h => ⟨C.ord.1 x hx i h,.inr h⟩,fun h => h.2.resolve_left (hz i)⟩⟩)
  refine ⟨t,⟨C.ord,gf,fun d => (ht d).trans (and_congr_right fun hd => ⟨?_,?_⟩)⟩,ct⟩
  · intro h i hi
    obtain ⟨c,hc⟩ := (gf.1.1 i).mp (C.ord.1 d hd i hi)
    exact ⟨c,hc,h i c hc (.inr hi)⟩
  · intro h i c v act
    obtain ⟨u,hu,m⟩ := h i (act.resolve_left (hz i))
    rwa [(gf.1.2 i ((gf.1.1 i).mpr ⟨c,v⟩)).unique v hu]

open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

/-- At each stage x bound the image of x. The limit of the stages is closed under b. -/
theorem closure (gb : graphOn E b k) (into : ∀ i y, graphValue E b i y → E y k) :
    ∃ t, (∀ d, E d t ↔ E d k ∧ isLimitOrdinal E d ∧
      ∀ i y, E i d → graphValue E b i y → E y d) ∧ isClub E k t := by
  let P (d : M) := ∀ i y, E i d → graphValue E b i y → E y d
  let q : Form (Option (Fin 1)) := Core.nonzeroLimit v0 ⊓
    univ (univ ((Core.mem v1 v2).imp ((Core.eval (↑₃ 0) v1 v0).imp (Core.mem v0 v2))))
  obtain ⟨t,ht⟩ := cut C.zf k (fun d => isLimitOrdinal E d ∧ P d) q (fun _ => b) (by
    intro d
    let _ := interpret E
    simp only [Core.satisfies,q,P,Formula.realize_inf,Formula.realize_imp,
      univClause,limReal,memReal,realEval,Option.elim])
  refine ⟨t,ht,C.lim,fun d h => ((ht d).mp h).1,?_,?_⟩
  · intro d hd lim m
    refine (ht d).mpr ⟨hd,lim,fun i y hi v => ?_⟩
    obtain ⟨z,hz,zt,iz⟩ := strictTail lim m hi
    exact lim.1.1 z hz y (((ht z).mp zt).2.2 i y iz v)
  let R (x y : M) := E x y ∧ ∀ i z, E i x → graphValue E b i z → E z y
  let p : Form (Option (Option (Fin 1))) := Core.mem v1 v0 ⊓
    univ (univ ((Core.mem v1 (↑₃ v0)).imp
      ((Core.eval (some (↑₃ 0)) v1 v0).imp (Core.mem v0 v2))))
  have spec (x y) : instanceRel E p (fun _ => b) x y ↔ R x y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,R,Formula.realize_inf,Formula.realize_imp,
      univClause,memReal,realEval,Option.elim]
  have ex (x) (hx : E x k) : ∃ y, E y k ∧ R x y := by
    obtain ⟨g,rg,_⟩ := existsRestriction E C.zf b x
    have gg := restrOn C.zf gb (C.ord.1 x hx) rg
    obtain ⟨w,hw,bd⟩ := bound C (inclusionInjection C.zf (fun _ h => h)) hx gg (by
      rintro i z ⟨u,hu,r⟩
      exact into i z ⟨u,((rg u).mp hu).1,r⟩)
    obtain ⟨y,hy,xy,wy⟩ := both C.lim hx hw
    refine ⟨y,hy,xy,?_⟩
    rintro i z hi ⟨u,hu,r⟩
    exact (ordMember C.ord hy).1 w wy z
      (bd i z ⟨u,(rg u).mpr ⟨hu,i,hi,z,r⟩,r⟩)
  intro a ha
  obtain ⟨d,hd,lim,ad,up⟩ := approach C R p (fun _ => b) spec ex (fun _ _ h => h.1) ha
  refine ⟨d,hd,(ht d).mpr ⟨hd,lim,fun i y hi v => ?_⟩,.inl ad⟩
  obtain ⟨u,w,iu,_,hw,h⟩ := up i hi
  exact lim.1.1 w hw y (h.2 i y iu v)

theorem pairClub (ha : isClub E k a) (hb : isClub E k b) :
    ∃ t, (∀ d, E d t ↔ E d a ∧ E d b) ∧ isClub E k t := by
  obtain ⟨o,ho,ok⟩ := C.reg.2.2
  obtain ⟨z,hz,zero⟩ := ho.1.1
  obtain ⟨u,hu,nu⟩ := ho.1.2 z hz
  have ne : u ≠ z := fun e => zero z (e ▸ (nu z).mpr (.inr rfl))
  let p : Form (Option (Option (Fin 3))) :=
    (Core.eq v1 (↑₂ 0) ⊓ Core.eq v0 (↑₂ 1)) ⊔
    ((Core.eq v1 (↑₂ 0)).not ⊓ Core.eq v0 (↑₂ 2))
  let v := ![z,a,b]
  have spec (x y) : instanceRel E p v x y ↔ (x = z ∧ y = a) ∨ (x ≠ z ∧ y = b) := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_not,eqReal,Option.elim]
    rfl
  obtain ⟨g,⟨gg,hg⟩,_⟩ := exactGraph E C.zf p v o (by
    intro x _
    simp only [spec]
    by_cases h : x = z
    · exact ⟨a,.inl ⟨h,rfl⟩,fun _ e => (e.resolve_right (fun w => w.1 h)).2⟩
    · exact ⟨b,.inr ⟨h,rfl⟩,fun _ e => (e.resolve_left (fun w => h w.1)).2⟩)
  have vals (i c) (h : graphValue E g i c) := (spec i c).mp ((hg i c).mp h).2
  obtain ⟨t,ht,ct⟩ := smallIntersection C (inclusionInjection C.zf (fun _ h => h)) ok gg (by
    intro i c h
    rcases vals i c h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption)
  refine ⟨t,fun d => (ht d).trans ⟨fun h => ⟨?_,?_⟩,fun h => ⟨ha.2.1 d h.1,?_⟩⟩,ct⟩
  · exact h.2 z a ((hg z a).mpr ⟨hz,(spec z a).mpr (.inl ⟨rfl,rfl⟩)⟩)
  · exact h.2 u b ((hg u b).mpr ⟨hu,(spec u b).mpr (.inr ⟨ne,rfl⟩)⟩)
  · intro i c e
    rcases vals i c e with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact h.1
    · exact h.2


theorem stationaryIntersection (hs : isStationary E k s) (hc : isClub E k a) :
    ∃ t, (∀ d, E d t ↔ E d s ∧ E d a) ∧ isStationary E k t := by
  obtain ⟨t,ht⟩ := cut C.zf s (fun x => E x a) (Core.mem v0 (some (0 : Fin 1)))
    (fun _ => a) (fun _ => memReal _ _ _ _)
  refine ⟨t,ht,fun d h => hs.1 d ((ht d).mp h).1,C.lim,fun b hb => ?_⟩
  obtain ⟨u,hu,cu⟩ := pairClub C hc hb
  obtain ⟨x,xu,xs⟩ := hs.2.2 u cu
  obtain ⟨xa,xb⟩ := (hu x).mp xu
  exact ⟨x,xb,(ht x).mpr ⟨xs,xa⟩⟩

theorem avoidingClubs (gf : graphOn E f I)
    (ns : ∀ i s, graphValue E f i s → setIncl E s k ∧ ¬ isStationary E k s) :
    ∃ g, graphOn E g I ∧ ∀ i c, graphValue E g i c →
      isClub E k c ∧ ∀ s, graphValue E f i s → ∀ x, E x c → ¬ E x s := by
  obtain ⟨A,hA⟩ := power C.zf k
  let R (i c : M) := isClub E k c ∧
    ∀ s, graphValue E f i s → ∀ x, E x c → ¬ E x s
  let p : Form (Option (Option (Fin 2))) := Core.club (↑₂ 0) v0 ⊓
    univ ((Core.eval (↑₃ 1) v2 v0).imp (Core.ball v1 (Core.mem v0 v1).not))
  have spec (i c) : instanceRel E p ![k,f] i c ↔ R i c := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,R,Core.ball,univClause,Formula.realize_inf,
      Formula.realize_imp,Formula.realize_not,clubR,realEval,memReal,Option.elim]
    rfl
  have ex (i) (hi : E i I) : ∃ c, E c A ∧ R i c := by
    obtain ⟨s,h⟩ := (gf.1.1 i).mp hi
    obtain ⟨sub,non⟩ := ns i s h
    by_contra bad
    refine non ⟨sub,C.lim,fun c hc => ?_⟩
    by_contra no
    refine bad ⟨c,(hA c).mpr hc.2.1,hc,fun t ht x hx xt => ?_⟩
    obtain rfl := (gf.1.2 i hi).unique h ht
    exact no ⟨x,hx,xt⟩
  obtain ⟨g,gg,hg⟩ := choose C.zf C.ac I A R p ![k,f] spec ex
  exact ⟨g,gg,fun i c h => (hg i c h).2⟩

theorem nonstationaryUnion (hi : injectsInto E I l) (hl : E l k) (gf : graphOn E f I)
    (ns : ∀ i s, graphValue E f i s → setIncl E s k ∧ ¬ isStationary E k s) :
    ∃ t, (∀ d, E d t ↔ ∃ i s, graphValue E f i s ∧ E d s) ∧
      setIncl E t k ∧ ¬ isStationary E k t := by
  obtain ⟨r,hr,_⟩ := existsRange E C.zf f
  obtain ⟨t,ht⟩ := unionSet C.zf r
  have mem (d) : E d t ↔ ∃ i s, graphValue E f i s ∧ E d s := by
    rw [ht]
    constructor
    · rintro ⟨s,hs,ds⟩
      obtain ⟨i,h⟩ := (hr s).mp hs
      exact ⟨i,s,h,ds⟩
    · rintro ⟨i,s,h,ds⟩
      exact ⟨s,(hr s).mpr ⟨i,h⟩,ds⟩
  refine ⟨t,mem,?_,?_⟩
  · intro d hd
    obtain ⟨i,s,h,ds⟩ := (mem d).mp hd
    exact (ns i s h).1 d ds
  intro st
  obtain ⟨g,gg,hg⟩ := avoidingClubs C gf ns
  obtain ⟨u,hu,cu⟩ := smallIntersection C hi hl gg (fun i c h => (hg i c h).1)
  obtain ⟨x,xu,xt⟩ := st.2.2 u cu
  obtain ⟨i,s,h,xs⟩ := (mem x).mp xt
  obtain ⟨c,hc⟩ := (gg.1.1 i).mp ((gf.1.1 i).mpr ⟨s,h⟩)
  exact (hg i c hc).2 s h x (((hu x).mp xu).2 i c hc) xs

end Clubs

theorem clubIntersections : Specs.JointFoundations.FND02.clubIntersections_type.{w} := by
  intro M _ E H ac k reg
  have C : Clubs.Context E k := ⟨H,ac,reg⟩
  exact ⟨fun _ _ _ h => Clubs.smallIntersection C (sizeInjections H h.2.1).1,
    fun _ => Clubs.diagonal C,fun _ => Clubs.closure C,
    fun _ _ => Clubs.stationaryIntersection C,
    fun _ _ _ h => Clubs.nonstationaryUnion C (sizeInjections H h.2.1).1⟩

end JointFoundations.FND02
