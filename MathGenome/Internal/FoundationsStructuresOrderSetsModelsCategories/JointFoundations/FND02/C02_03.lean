import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOperations
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Arithmetic Core.Cantor Core.OrdinalRec Core.ClassRec Iteration
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval realGraph voidEq nextEq extendGraph restrOn valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
namespace Normal
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
  {a b c x y z u o i j m f g t n r : M} {A B C : Rel 1} {add mul pow : M → M → M}

structure Data (E : M → M → Prop) [Nonempty M] (o : M) (A B C : Rel 1)
    (add mul pow : M → M → M) (z u : M) : Prop where
  H : modelsZF E
  ho : leastInductive E o
  d : ProdLaws E A B add mul z
  p : PowerLaws E B C mul pow u
  oo : isOrdSet E o
  two : atLeastTwo E o
  inflate : ∀ b, isOrdSet E b → setIncl E b (pow o b)

variable (D : Data E o A B C add mul pow z u)

structure Head (E : M → M → Prop) (o : M) (add mul pow : M → M → M)
    (x a n r : M) : Prop where
  oa : isOrdSet E a
  hn : E n o
  pos : ¬ voidSet E n
  small : E r (pow o a)
  sum : x = add (mul (pow o a) n) r

include D
theorem powerOrd (ha : isOrdSet E a) : isOrdSet E (pow o a) :=
  (D.p.closed o D.oo D.two a ha).1

theorem powerPos (ha : isOrdSet E a) : ¬ voidSet E (pow o a) :=
  D.p.positive o D.oo D.two a ha

theorem zeroLt (hz : voidSet E z) (ha : isOrdSet E a) (p : ¬ voidSet E a) : E z a := by
  rcases (ordinalComparison E D.H _ _ (emptyOrd D.H hz) ha).1 with h|h|h
  · exact h
  · exact (p (h ▸ hz)).elim
  · exact (hz _ h).elim

/-- Apply the first crossing lemma twice, then read the remainder from
the enumeration of the final copy in the product. -/
theorem splitHead (hx : isOrdSet E x) (pos : ¬ voidSet E x) :
    ∃ a n r, Head E o add mul pow x a n r := by
  obtain ⟨s,hs,_⟩ := successorOf D.H x
  have os := succOrd D.H hx hs
  have nu : ¬ E x u := by
    obtain ⟨v,hv,h⟩ := D.p.init
    intro k
    exact ((h x).mp k).elim (hv x) fun e => pos (e.symm ▸ hv)
  obtain ⟨a,ha,lo,b,hb,hi⟩ := (D.p.run o D.oo D.two).first D.H os
    (D.inflate s os x (prev hs)) nu
  have oa := ordMember os ha
  have od := powerOrd D oa
  rw [D.p.succ o D.oo D.two b (succOrd D.H oa hb) a hb] at hi
  obtain ⟨n,hn,low,j,hj,high⟩ := (D.d.run _ od).first D.H D.oo hi (D.d.empty x)
  have on' := ordMember D.oo hn
  rw [D.d.succ od (succOrd D.H on' hj) hj] at high
  have np : ¬ voidSet E n := by
    intro e
    rw [(D.d.run _ od).zero _ on' e] at high
    rcases (D.d.sum.range D.H (emptyOrd D.H D.d.empty) od x).mp high with k|⟨i,hi',eq⟩
    · exact D.d.empty _ k
    have sub : setIncl E (pow o a) x := by
      rcases (ordinalComparison E D.H _ _ od hx).1 with k|k|k
      · exact hx.1 _ k
      · rw [k]; exact fun _ => id
      · exact (lo k).elim
    -- The first block has order type d. Prove 0+i = i below.
    have oz := emptyOrd D.H D.d.empty
    have idz : ∀ v, isOrdSet E v → add z v = v := by
      refine ind D.H (fun v => add z v = v)
        (app A (some 0) none none) (fun _ : Fin 1 => z) ?_ ?_
      · intro v hv
        let _ := Core.interpret E
        simp only [Core.satisfies, appReal, Option.elim]
        exact ((D.d.sum.run z oz).code v hv v).trans eq_comm
      intro v hv ih
      apply extSet D.H
      intro w
      rw [D.d.sum.range D.H oz hv]
      exact ⟨fun h => h.elim (fun l => (D.d.empty w l).elim)
        (fun ⟨k,hk,e'⟩ => (e'.trans (ih k hk)).symm ▸ hk),
        fun h => .inr ⟨w,h,(ih w h).symm⟩⟩
    rw [idz i (ordMember od hi')] at eq
    exact noSelf D.H x (eq.symm ▸ sub _ hi')
  rcases (D.d.sum.range D.H (D.d.ord od on') od x).mp high with e|⟨r,hr,eq⟩
  · exact (low e).elim
  exact ⟨a,n,r,oa,hn,np,hr,eq⟩

theorem Head.base (h : Head E o add mul pow x a n r) :
    setIncl E (mul (pow o a) n) x := by
  rw [h.sum]
  have od := powerOrd D h.oa
  exact D.d.sum.left D.H (D.d.ord od (ordMember D.oo h.hn)) (ordMember od h.small)

theorem Head.lowerPow (h : Head E o add mul pow x a n r) : setIncl E (pow o a) x := by
  have od := powerOrd D h.oa
  have on' := ordMember D.oo h.hn
  obtain ⟨k,hk⟩ := inhabitedOf h.pos
  have om := D.d.ord od (ordMember on' hk)
  have inc := (D.d.sum.run _ om).inflate D.H (fun _ => D.d.sum.ord om)
    (D.d.sum.strict D.H om) _ od
  exact fun v hv => h.base D v (D.d.block D.H od on' (powerPos D h.oa) hk v (inc v hv))

theorem Head.above (h : Head E o add mul pow x a n r) (hb : isOrdSet E b) (e : E n b) :
    E x (mul (pow o a) b) := by
  rw [h.sum]
  exact D.d.point D.H (powerOrd D h.oa) hb e h.small

theorem Head.upperPow (h : Head E o add mul pow x a n r) (hb : isOrdSet E b) (e : E a b) :
    E x (pow o b) := by
  obtain ⟨s,hs,_⟩ := successorOf D.H a
  have os := succOrd D.H h.oa hs
  have k : E x (pow o s) := by
    rw [D.p.succ o D.oo D.two s os a hs]
    exact h.above D D.oo h.hn
  have sub : setIncl E s b := fun v hv =>
    ((hs v).mp hv).elim (hb.1 _ e v) fun l => l.symm ▸ e
  rcases (ordinalComparison E D.H _ _ os hb).2.2.2.1.mp sub with l|rfl
  · exact (powerOrd D hb).1 _ (D.p.strict _ D.oo D.two b hb s l) _ k
  · exact k

theorem Head.unique {n' r' : M} (h : Head E o add mul pow x a n r)
    (k : Head E o add mul pow x b n' r') : a = b ∧ n = n' ∧ r = r' := by
  have ea : a = b := by
    rcases (ordinalComparison E D.H _ _ h.oa k.oa).1 with e|e|e
    · exact (noSelf D.H x (k.lowerPow D _ (h.upperPow D k.oa e))).elim
    · exact e
    · exact (noSelf D.H x (h.lowerPow D _ (k.upperPow D h.oa e))).elim
  subst b
  have hn := ordMember D.oo h.hn
  have kn := ordMember D.oo k.hn
  have en : n = n' := by
    rcases (ordinalComparison E D.H _ _ hn kn).1 with e|e|e
    · exact (noSelf D.H x (k.base D _ (h.above D kn e))).elim
    · exact e
    · exact (noSelf D.H x (h.base D _ (k.above D hn e))).elim
  subst n'
  refine ⟨rfl,rfl,?_⟩
  have od := powerOrd D h.oa
  have st := D.d.sum.strict D.H (D.d.ord od hn)
  have eq := h.sum.symm.trans k.sum
  have hr := ordMember od h.small
  have kr := ordMember od k.small
  rcases (ordinalComparison E D.H _ _ hr kr).1 with e|e|e
  · exact (noSelf D.H _ (eq ▸ st _ kr _ e : E (add (mul (pow o a) n) r') _)).elim
  · exact e
  · exact (noSelf D.H _ (eq ▸ st r hr r' e : E (add (mul (pow o a) n) r') _)).elim


local macro "decodeCN" : tactic => `(tactic|
  simp only [Core.satisfies, univClause, existClause, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iff, Formula.realize_imp, Formula.realize_not, realEval, realGraph, appReal,
    ordReal, memReal, eqReal, Option.elim, Function.comp_def, Fin.cons_zero, Fin.cons_succ])

omit D [Nonempty M] in
theorem agree (h : graphOn E f m) (v : graphValue E f i a) (w : graphValue E f i b) :
    a = b := (h.1.2 i ((h.1.1 i).mpr ⟨a,v⟩)).unique v w

local notation "v0" => none
local notation "v1" => some (none)
local notation "v2" => some (some (none))
local notation "v3" => some (some (some (none)))
local notation "v4" => some (some (some (some (none))))
local notation "v5" => some (some (some (some (some (none)))))
local notation "v6" => some (some (some (some (some (some (none))))))
local notation "v7" => some (some (some (some (some (some (some (none)))))))
local notation "↑₄" x:max => some (some (some (some (x))))
local notation "↑₆" x:max => some (some (some (some (some (some (x))))))
local notation "↑₈" x:max => some (some (some (some (some (some (some (some (x))))))))

/-- Induction on a row index inside the model bounds the sum at that index
by every power of ω with strictly greater exponent. -/
theorem tailBound (h : expression E o add mul pow x m f g t) :
    ∀ i, isOrdSet E i → E i m → ∀ a y b v, graphValue E f i a → graphValue E t i y →
      isOrdSet E b → E a b → val E C o b v → E y v := by
  refine ind D.H (fun i => E i m → ∀ a y b v, graphValue E f i a → graphValue E t i y →
      isOrdSet E b → E a b → val E C o b v → E y v)
    ((Core.mem none (some 0)).imp (univ (univ (univ (univ
      ((Core.eval (some (some (some (some (some 1))))) v4 v3).imp
        ((Core.eval (some (some (some (some (some 2))))) v4 v2).imp
          ((Core.ordinal v1).imp ((Core.mem v3 v1).imp
            ((app C (some (some (some (some (some 3))))) v1 v0).imp (Core.mem v2 v0)))))))))))
    ![m,f,t,o] ?_ ?_
  · intro i _
    let _ := Core.interpret E
    decodeCN
    rfl
  intro i oi ih hi a y b v va vy ob ab hv
  obtain ⟨a',k,y',s,fa,gk,ty,oa,hk,pk,_,eq,pre⟩ := h.2.2.2.2.1 i hi
  obtain rfl := agree h.2.1 va fa
  obtain rfl := agree h.2.2.2.1 vy ty
  have small : E s (pow o a) := by
    rcases pre with ⟨_,hs⟩|⟨j,c,hj,fc,ca,ts⟩
    · have es := voidEq D.H hs D.d.empty
      subst s
      exact zeroLt D D.d.empty (powerOrd D oa) (powerPos D oa)
    exact ih j (prev hj) ((ordMember D.oo h.1).1 i hi j (prev hj))
      c s a _ fc ts oa ca (((D.p.run o D.oo D.two).code a oa _).mpr rfl)
  rw [((D.p.run o D.oo D.two).code b ob v).mp hv]
  exact Head.upperPow D (x := y) (n := k) (r := s) ⟨oa,hk,pk,small,eq⟩ ob ab


omit D
variable {α : Type}
-- The formulas below permit induction on the original ordinal with the
-- existence and uniqueness of all four set witnesses as induction predicate.
def rowCode (A B C : Rel 1) (o f g t i : α) : Form α :=
  exist (exist (exist (exist (
    Core.eval (↑₄ f) (↑₄ i) v3 ⊓
    (Core.eval (↑₄ g) (↑₄ i) v2 ⊓
    (Core.eval (↑₄ t) (↑₄ i) v1 ⊓
    (Core.ordinal v3 ⊓ (Core.mem v2 (↑₄ o) ⊓
    ((Core.empty v2).not ⊓ (Core.ordinal v0 ⊓
    ((exist (exist (app C (↑₆ o) v5 v1 ⊓
      (app B v1 v4 v0 ⊓ app A v0 v2 v3)))) ⊓
    ((Core.empty (↑₄ i) ⊓ Core.empty v0) ⊔
      exist (exist (Core.successor v1 (↑₆ i) ⊓
        (Core.eval (↑₆ f) v1 v0 ⊓
        (Core.mem v0 v5 ⊓ Core.eval (↑₆ t) v1 v2))))))))))))))))

def exprCode (A B C : Rel 1) (o x m f g t : α) : Form α :=
  Core.mem m o ⊓ (Core.functionGraph f m ⊓ (Core.functionGraph g m ⊓
    (Core.functionGraph t m ⊓
    (univ ((Core.mem none (some m)).imp (rowCode A B C (some o) (some f) (some g) (some t) none)) ⊓
    ((Core.empty m ⊓ Core.empty x) ⊔
      exist (Core.successor none (some m) ⊓ Core.eval (some t) none (some x)))))))

def uniqueCode (A B C : Rel 1) (o x : α) : Form α :=
  exist (exist (exist (exist (
    exprCode A B C (↑₄ o) (↑₄ x) v3 v2 v1 v0 ⊓
    univ (univ (univ (univ (
      (exprCode A B C (↑₈ o) (↑₈ x) v3 v2 v1 v0).imp
        (Core.eq v3 v7 ⊓ (Core.eq v2 v6 ⊓
          (Core.eq v1 v5 ⊓ Core.eq v0 v4)))
    ))))))))

include D
theorem rowReal (s : α → M) (w f g t i : α) (e : s w = o) :
    @Formula.Realize L M (Core.interpret E) α (rowCode A B C w f g t i) s ↔
      row E o add mul pow (s f) (s g) (s t) (s i) := by
  let _ := Core.interpret E
  unfold rowCode row
  simp only [Core.empty, Core.successor, nextSet, voidSet, univClause, existClause,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_iff, Formula.realize_not,
    realEval, appReal, ordReal, memReal, eqReal, Option.elim, e]
  refine exists_congr fun a => exists_congr fun n => exists_congr fun x => exists_congr fun r => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun oa => and_congr_right fun hn => and_congr_right fun _ =>
    and_congr_right fun hr => and_congr_left' ?_
  have od := powerOrd D oa
  have on' := ordMember D.oo hn
  constructor
  · rintro ⟨d,p,hd,hp,hx⟩
    obtain rfl := ((D.p.run o D.oo D.two).code a oa d).mp hd
    obtain rfl := ((D.d.run _ od).code n on' p).mp hp
    exact ((D.d.sum.run _ (D.d.ord od on')).code r hr x).mp hx
  · intro hx
    exact ⟨_,_,((D.p.run o D.oo D.two).code a oa _).mpr rfl,
      ((D.d.run _ od).code n on' _).mpr rfl,
      ((D.d.sum.run _ (D.d.ord od on')).code r hr x).mpr hx⟩

theorem exprReal (s : α → M) (w x m f g t : α) (e : s w = o) :
    @Formula.Realize L M (Core.interpret E) α (exprCode A B C w x m f g t) s ↔
      expression E o add mul pow (s x) (s m) (s f) (s g) (s t) := by
  let _ := Core.interpret E
  unfold exprCode expression
  simp only [Core.empty, Core.successor, nextSet, voidSet, univClause, existClause,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_iff, Formula.realize_not,
    Formula.realize_imp, realEval, realGraph, memReal, eqReal, Option.elim, e]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
    (and_congr_left' (forall_congr' fun j => imp_congr_right fun _ => ?_)))))
  exact rowReal D (fun k : Option α => k.elim j s) (some w) (some f) (some g) (some t) none e

theorem uniqueReal (x : M) :
    satisfies E (uniqueCode A B C (some 0) none) (fun i => i.elim x (fun _ : Fin 1 => o)) ↔
      uniqueExpression E o add mul pow x := by
  let _ := Core.interpret E
  unfold uniqueCode uniqueExpression
  decodeCN
  refine exists_congr fun m => exists_congr fun f => exists_congr fun g =>
    exists_congr fun t => and_congr ?_ (forall_congr' fun l => forall_congr' fun h =>
      forall_congr' fun k => forall_congr' fun s => imp_congr ?_ Iff.rfl)
  · apply exprReal D
    rfl
  · apply exprReal D
    rfl


theorem lastHead (h : expression E o add mul pow x m f g t)
    (hi : nextSet E i m) (v : graphValue E t i x) :
    ∃ a n r, Head E o add mul pow x a n r ∧ graphValue E f i a ∧ graphValue E g i n ∧
      ((voidSet E i ∧ voidSet E r) ∨ ∃ j, nextSet E j i ∧ graphValue E t j r) := by
  obtain ⟨a,n,y,r,fa,gn,ty,oa,hn,np,_,eq,pre⟩ := h.2.2.2.2.1 i (prev hi)
  obtain rfl := agree h.2.2.2.1 v ty
  refine ⟨a,n,r,⟨oa,hn,np,?_,eq⟩,fa,gn,?_⟩
  · rcases pre with ⟨_,hr⟩|⟨j,b,hj,fb,ba,tr⟩
    · rw [voidEq D.H hr D.d.empty]
      exact zeroLt D D.d.empty (powerOrd D oa) (powerPos D oa)
    have jm := (hi j).mpr (.inl (prev hj))
    exact tailBound D h j (ordMember (ordMember D.oo h.1) jm) jm b r a _ fb tr oa ba
      (((D.p.run _ D.oo D.two).code a oa _).mpr rfl)
  · rcases pre with k|⟨j,_,hj,_,_,tr⟩
    · exact .inl k
    · exact .inr ⟨j,hj,tr⟩

omit D
omit [Nonempty M] in
theorem transport {F G T : M} (om : isOrdSet E m) (hi : E i m)
    (hf : ∀ j, E j m → ∀ y, graphValue E f j y → graphValue E F j y)
    (hg : ∀ j, E j m → ∀ y, graphValue E g j y → graphValue E G j y)
    (ht : ∀ j, E j m → ∀ y, graphValue E t j y → graphValue E T j y)
    (h : row E o add mul pow f g t i) : row E o add mul pow F G T i := by
  obtain ⟨a,n,x,r,fa,gn,tx,oa,hn,np,hr,eq,pre⟩ := h
  refine ⟨a,n,x,r,hf i hi a fa,hg i hi n gn,ht i hi x tx,oa,hn,np,hr,eq,?_⟩
  rcases pre with k|⟨j,b,hj,fb,ba,tr⟩
  · exact .inl k
  have jm := om.1 i hi j (prev hj)
  exact .inr ⟨j,b,hj,hf j jm b fb,ba,ht j jm r tr⟩

omit [Nonempty M] in
theorem keep {F : M} (h : isRestriction E f i F) (j : M) (hj : E j i) (y : M)
    (v : graphValue E f j y) : graphValue E F j y := by
  obtain ⟨w,hw,p⟩ := v
  exact ⟨w,(h w).mpr ⟨hw,j,hj,y,p⟩,p⟩

include D
theorem removeLast {F : M} (hf : graphOn E f m) (hi : nextSet E i m)
    (v : graphValue E f i a) (hr : isRestriction E f i F) : appended E F i a f := by
  intro w
  constructor
  · intro hw
    obtain ⟨j,hj,y,p⟩ := hf.2 w hw
    rcases (hi j).mp hj with k|rfl
    · exact .inl ((hr w).mpr ⟨hw,j,k,y,p⟩)
    have e := agree hf v (show graphValue E f j y from ⟨w,hw,p⟩)
    exact .inr (e.symm ▸ p)
  · rintro (h|p)
    · exact ((hr w).mp h).1
    obtain ⟨q,hq,k⟩ := v
    rwa [(pairExists E D.H _ _).unique p k]

theorem peel (h : expression E o add mul pow x m f g t)
    (hi : nextSet E i m) (v : graphValue E t i x) :
    ∃ a n r F G T, Head E o add mul pow x a n r ∧
      expression E o add mul pow r i F G T ∧
      appended E F i a f ∧ appended E G i n g ∧ appended E T i x t := by
  obtain ⟨a,n,r,k,fa,gn,pre⟩ := lastHead D h hi v
  obtain ⟨F,hf,_⟩ := existsRestriction E D.H f i
  obtain ⟨G,hg,_⟩ := existsRestriction E D.H g i
  obtain ⟨T,ht,_⟩ := existsRestriction E D.H t i
  have sub : incl E i m := fun j hj => (hi j).mpr (.inl hj)
  have io := D.oo.1 _ h.1 _ (prev hi)
  refine ⟨a,n,r,F,G,T,k,⟨io,restrOn D.H h.2.1 sub hf,restrOn D.H h.2.2.1 sub hg,
    restrOn D.H h.2.2.2.1 sub ht,?_,?_⟩,removeLast D h.2.1 hi fa hf,
    removeLast D h.2.2.1 hi gn hg,removeLast D h.2.2.2.1 hi v ht⟩
  · exact fun j hj => transport (ordMember D.oo io) hj (keep hf) (keep hg) (keep ht)
      (h.2.2.2.2.1 j (sub j hj))
  · rcases pre with l|⟨j,hj,tr⟩
    · exact .inl l
    exact .inr ⟨j,hj,keep ht j (prev hj) _ tr⟩

theorem extend {s : M} (hf : graphOn E f m) (hs : nextSet E m s) (a : M) :
    ∃ F, appended E f m a F ∧ graphOn E F s ∧ graphValue E F m a ∧
      ∀ j, E j m → ∀ y, graphValue E f j y → graphValue E F j y := by
  obtain ⟨F,h,k⟩ := extendGraph D.H hf hs a
  obtain ⟨w,p,_⟩ := pairExists E D.H m a
  exact ⟨F,h,k,⟨w,(h w).mpr (.inr p),p⟩,fun _ _ _ => valSub
    (show incl E f F from fun q hq => (h q).mpr (.inl hq))⟩

theorem prepend (h : Head E o add mul pow x a n r)
    (k : expression E o add mul pow r m f g t) :
    ∃ s F G T, expression E o add mul pow x s F G T ∧ nextSet E m s ∧
      appended E f m a F ∧ appended E g m n G ∧ appended E t m x T := by
  obtain ⟨s,so,hs⟩ := D.ho.1.2 m k.1
  obtain ⟨F,af,hf,fa,sf⟩ := extend D k.2.1 hs a
  obtain ⟨G,ag,hg,gn,sg⟩ := extend D k.2.2.1 hs n
  obtain ⟨T,at',ht,tx,st⟩ := extend D k.2.2.2.1 hs x
  refine ⟨s,F,G,T,⟨so,hf,hg,ht,?_,.inr ⟨m,hs,tx⟩⟩,hs,af,ag,at'⟩
  intro i hi
  rcases (hs i).mp hi with l|rfl
  · exact transport (ordMember D.oo k.1) l sf sg st (k.2.2.2.2.1 i l)
  refine ⟨a,n,x,r,fa,gn,tx,h.oa,h.hn,h.pos,ordMember (powerOrd D h.oa) h.small,h.sum,?_⟩
  rcases k.2.2.2.2.2 with l|⟨j,hj,tr⟩
  · exact .inl l
  obtain ⟨b,_,_,hb,fb,_⟩ := lastHead D k hj tr
  refine .inr ⟨j,b,hj,sf _ (prev hj) _ fb,?_,st _ (prev hj) _ tr⟩
  rcases (ordinalComparison E D.H _ _ hb.oa h.oa).1 with l|l|l
  · exact l
  · subst b
    exact (noSelf D.H r (hb.lowerPow D _ h.small)).elim
  · have e := D.p.strict _ D.oo D.two _ hb.oa _ l
    exact (noSelf D.H r (hb.lowerPow D _ ((powerOrd D hb.oa).1 _ e _ h.small))).elim


theorem emptyUnique (hx : voidSet E x) : uniqueExpression E o add mul pow x := by
  obtain ⟨v,vo,hv⟩ := D.ho.1.1
  have gr : graphOn E v v := by
    refine ⟨⟨fun i => ⟨fun e => (hv i e).elim,?_⟩,fun i e => (hv i e).elim⟩,
      fun i e => (hv i e).elim⟩
    rintro ⟨_,q,hq,_⟩
    exact (hv q hq).elim
  refine ⟨v,v,v,v,⟨vo,gr,gr,gr,fun i e => (hv i e).elim,.inl ⟨hv,hx⟩⟩,?_⟩
  intro l f g t h
  rcases h.2.2.2.2.2 with ⟨hl,_⟩|⟨i,hi,tx⟩
  · have eg : ∀ q, graphOn E q l → q = v := by
      intro q k
      apply voidEq D.H _ hv
      intro w hw
      obtain ⟨j,hj,_⟩ := k.2 w hw
      exact hl _ hj
    exact ⟨voidEq D.H hl hv,eg _ h.2.1,eg _ h.2.2.1,eg _ h.2.2.2.1⟩
  obtain ⟨a,n,r,k,_⟩ := lastHead D h hi tx
  exact (hx _ (k.lowerPow D _ k.small)).elim

theorem appEq {F G : M} (h : appended E f i a F) (k : appended E f i a G) : F = G :=
  extSet D.H fun w => (h w).trans (k w).symm

/-- The remainder belongs to the original ordinal, so internal transfinite
induction gives termination and uniqueness together. -/
theorem normal : ∀ x, isOrdSet E x → uniqueExpression E o add mul pow x := by
  refine ind D.H (uniqueExpression E o add mul pow) (uniqueCode A B C (some 0) none)
    (fun _ : Fin 1 => o) (fun x _ => uniqueReal D x) ?_
  intro x hx ih
  by_cases pos : voidSet E x
  · exact emptyUnique D pos
  obtain ⟨a,n,r,h⟩ := splitHead D hx pos
  obtain ⟨m,f,g,t,k,uk⟩ := ih r (h.lowerPow D _ h.small)
  obtain ⟨s,F,G,T,e,hs,af,ag,at'⟩ := prepend D h k
  refine ⟨s,F,G,T,e,?_⟩
  intro l U V W q
  rcases q.2.2.2.2.2 with ⟨_,hz⟩|⟨j,hj,v⟩
  · exact (pos hz).elim
  obtain ⟨b,c,y,P,Q,R,h',q',ap,aq,ar⟩ := peel D q hj v
  obtain ⟨rfl,rfl,rfl⟩ := h.unique D h'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := uk _ _ _ _ q'
  exact ⟨nextEq D.H hj hs,appEq D ap af,appEq D aq ag,appEq D ar at'⟩

end Normal

theorem cantorNormalForm : Specs.JointFoundations.FND02.cantorNormalForm_type.{w} := by
  obtain ⟨A,ha⟩ := Iteration.sums.{w}
  obtain ⟨B,hb⟩ := Iteration.products.{w} A
  obtain ⟨C,hc⟩ := Iteration.powers.{w} B
  refine ⟨A,B,C,?_⟩
  intro M _ E H
  obtain ⟨add,s⟩ := ha E H
  obtain ⟨mul,z,d⟩ := hb E H add s
  obtain ⟨pow,u,p⟩ := hc E H A add mul z d
  have laws := Iteration.combine H d p
  refine ⟨add,mul,pow,laws,?_⟩
  intro o ho x hx pos
  obtain ⟨oo,two,inflate⟩ := laws.2 o ho
  have D : Normal.Data E o A B C add mul pow z u := ⟨H,ho,d,p,oo,two,inflate⟩
  refine ⟨Normal.normal D x hx,?_⟩
  intro m f g t h hm
  rcases h.2.2.2.2.2 with ⟨_,hz⟩|⟨i,hi,_⟩
  · exact pos hz
  exact hm i (prev hi)

end JointFoundations.FND02

