import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMCantorCover
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMReals

namespace PC2D1.FND05.RMCantorCover
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMArithmetic RMReals Function
open D03 hiding unchanged
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (w : World)
local notation "N" => w.Num

def edge (a d k i : N) : F N := ⟨k*a+i,0,k*d⟩

theorem forceLeft {q : F N} {a d p : N} (hq : 0 < q.d) (hp : 12*d < p)
    (h : ¬ Less w (edge w a d 3 1) (B w q p)) :
    Less w q (edge w a d 2 1) := by
  have h6 : 6*d < p := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by norm_num : (6 : N) ≤ 12) (w.nn d)) hp
  by_contra bad
  have e := mul_le_mul_of_nonneg_left (le_of_not_gt h) (w.nn 2)
  have f := mul_le_mul_of_nonneg_left (le_of_not_gt bad) (w.nn (3*p))
  apply not_lt_of_ge (add_le_add e f)
  calc
    _ = 6*p*d*q.p + (6*a+2)*p*q.d + 6*p*d*q.n + p*q.d := by
      simp only [edge,C,B,A]; ring
    _ > 6*p*d*q.p + (6*a+2)*p*q.d + 6*p*d*q.n + 6*d*q.d :=
      add_lt_add_right (mul_lt_mul_of_pos_right h6 hq) _
    _ = _ := by simp only [edge,C,B,A]; ring

theorem forceRight {q : F N} {a d p : N} (hq : 0 < q.d) (hp : 12*d < p)
    (h : ¬ Less w (U' w q p) (edge w a d 3 2)) :
    Less w (edge w a d 2 1) q := by
  have h6 : 6*d < p := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by norm_num : (6 : N) ≤ 12) (w.nn d)) hp
  by_contra bad
  have e := mul_le_mul_of_nonneg_left (le_of_not_gt h) (w.nn 2)
  have f := mul_le_mul_of_nonneg_left (le_of_not_gt bad) (w.nn (3*p))
  apply not_lt_of_ge (add_le_add e f)
  calc
    _ = 6*p*d*q.p + (6*a+3)*p*q.d + 6*p*d*q.n + p*q.d := by
      simp only [edge,C,U',A]; ring
    _ > 6*p*d*q.p + (6*a+3)*p*q.d + 6*p*d*q.n + 6*d*q.d :=
      add_lt_add_right (mul_lt_mul_of_pos_right h6 hq) _
    _ = _ := by simp only [edge,C,U',A]; ring

def AtTest (x : Nat) (d : N) (T : F N → N → Prop) :=
  ∃ p u t c, G w x (12*d) (P w (P w u t) c) ∧ Pow w 0 (12*d) p ∧ T (Q w u t c) p

theorem sTest (r : Env w) (x : Nat) (f : Formula)
    (T : F N → N → Prop)
    (h : ∀ i j p d u t c, S w (RMReals.fill w r 10 i j p d u t c) f ↔ T (Q w u t c) p) :
    S w r (test x f) ↔ AtTest w x (r 41) T := by
  unfold AtTest
  simp only [test,sample,sEx,sAnd]
  unfold RMReals.fill at h
  simp only [h,entryAt,dyadic,sEx,sAnd,sEq,sG,sPower,sTri,ev,ez]
  simp [precision,three,two,D03.em]
  <;> norm_num


theorem atTest_iff (x : Nat) (d : N) (T : F N → N → Prop) :
    AtTest w x d T ↔ ∃ p q, Hit w x q p ∧ 12*d < p ∧
      (∃ u t c, G w x (12*d) (P w (P w u t) c) ∧ Pow w 0 (12*d) p ∧ q = Q w u t c) ∧ T q p := by
  constructor
  · rintro ⟨p,u,t,c,h,e,k⟩
    exact ⟨p,_,⟨_,u,t,c,h,e,rfl⟩,powBound w e,⟨u,t,c,h,e,rfl⟩,k⟩
  · rintro ⟨p,_,_,_,⟨u,t,c,h,e,rfl⟩,k⟩
    exact ⟨p,u,t,c,h,e,k⟩

theorem atTest_of_full {x} (h : Full w x) (d : N) {T : F N → N → Prop}
    (s : ∀ q p, Hit w x q p → 12*d < p → T q p) : AtTest w x d T := by
  obtain ⟨j,g⟩ := (h (12*d)).1
  obtain ⟨c,b,e⟩ := ontoP w j
  obtain ⟨a,t,f⟩ := ontoP w c
  rw [e,f] at g
  obtain ⟨p,k⟩ := (powTot w 0 (12*d)).1
  exact ⟨p,a,t,b,g,k,s _ _ ⟨_,a,t,b,g,k,rfl⟩ (powBound w k)⟩

theorem sLeft (r : Env w) (x) : S w r (chooseLeft x) ↔
    AtTest w x (r 41) (fun q _ => Less w q (edge w (r 40) (r 41) 2 1)) := by
  apply sTest
  intros
  norm_num [sLtF,evalF,raw,mid,cut,two,ea,D03.em,RMReals.fill,RMReals.Q,edge]

theorem sRight (r : Env w) (x) : S w r (chooseRight x) ↔
    AtTest w x (r 41) (fun q _ => Less w (edge w (r 40) (r 41) 2 1) q) := by
  apply sTest
  intros
  norm_num [sLtF,evalF,raw,mid,cut,two,ea,D03.em,RMReals.fill,RMReals.Q,edge]

theorem sAfter (r : Env w) (x) : S w r (above x leftEdge) ↔
    After w x (edge w (r 40) (r 41) 3 1) := by
  apply sSample w r x 10 (by decide) _ (fun q p => Less w _ (B w q p))
  intros
  simp only [sLtF,lower,evA]
  norm_num [evalF,raw,leftEdge,cut,three,two,ea,D03.em,RMReals.fill,RMReals.Q,edge,B]

theorem sBefore (r : Env w) (x) : S w r (below x rightEdge) ↔
    Before w x (edge w (r 40) (r 41) 3 2) := by
  apply sSample w r x 10 (by decide) _ (fun q p => Less w (U' w q p) _)
  intros
  simp only [sLtF,upper,evA]
  norm_num [evalF,raw,rightEdge,cut,three,two,ea,D03.em,RMReals.fill,RMReals.Q,edge,U']


theorem midpoint : Expected.midpoint := by
  intro x
  apply prove
  intro W r
  rw [sImp,sFast,sImp,sAnd,sTest W r x _ (fun _ p => 12*r 41 < p)]
  · simp only [sAnd,sImp,sNeg,sAfter,sBefore,sLeft,sRight]
    intro h _
    refine ⟨atTest_of_full W h.1 _ (fun _ _ _ hp => hp),?_,?_⟩
    · intro ha
      have k (q p) (g : Hit W x q p) (hp : 12*r 41 < p) :=
        forceLeft W (a := r 40) (valid W g).1 hp (fun e => ha ⟨_,_,g,e⟩)
      refine ⟨atTest_of_full W h.1 _ k,?_⟩
      rw [atTest_iff]
      rintro ⟨p,q,g,hp,_,e⟩
      exact lt_asymm (k q p g hp) e
    · intro hb
      have k (q p) (g : Hit W x q p) (hp : 12*r 41 < p) :=
        forceRight W (a := r 40) (valid W g).1 hp (fun e => hb ⟨_,_,g,e⟩)
      refine ⟨atTest_of_full W h.1 _ k,?_⟩
      rw [atTest_iff]
      rintro ⟨p,q,g,hp,_,e⟩
      exact lt_asymm (k q p g hp) e
  · intros
    norm_num [sLt,precision,two,three,D03.em,RMReals.fill]


/-- A finite list of exactly the stages through k where a positive test succeeds.
All parameters, including those in the environment, stay fixed. -/
theorem finiteTests (r : Env w) (x : Nat) (a : Formula) (ha : normalized a) (k : N) :
    ∃ l b d : N, ∀ i, i ≤ k →
      (S w (update r x i) a ↔ RMTables.Hit l b d i) := by
  obtain ⟨_,⟨xs,f,hf,rfl⟩,eq⟩ := ha
  let n := fresh (insert x (xs.toFinset ∪ f.fv))
  have h : RMTables.Fresh n x xs f :=
    ⟨freshGt _ _ (by simp),fun i hi => freshGt _ _ (by simp [hi]),
      fun i hi => freshGt _ _ (by simp [hi])⟩
  have hx := h.1
  let σ := update (rep w ∘ r) n (rep w (k+1))
  have t := w.satProof σ (RMTables.tables n x xs f h hf)
  simp only [RMTables.table,w.satEx,w.satConj,w.satAL] at t
  obtain ⟨u,l,b,d,_,_,g⟩ := t
  let τ := update (update (update (update σ (n+1) u) (n+2) l) (n+3) b) (n+4) d
  refine ⟨w.val l,w.val b,w.val d,?_⟩
  intro i hi
  have e : RMTables.Same n (update τ x (rep w i)) (update (rep w ∘ r) x (rep w i)) := by
    apply RMTables.Same.up
    intro j hj
    simp [τ,σ,hj.ne,show j ≠ n+1 by omega,show j ≠ n+2 by omega,
      show j ≠ n+3 by omega,show j ≠ n+4 by omega]
  have j := g (rep w i) (by simpa [σ,w.eV,hx.ne',RMTables.ltNext] using hi)
  have z := j.1
  rw [RMTables.satIff,RMTables.satSame w h e,
    RMTables.satHit w _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)] at z
  rw [← normS w _ eq]
  unfold S
  rw [congSat w _ _ (update (rep w ∘ r) x (rep w i)) (by
    intro j _
    by_cases hj : j = x <;> simp [hj])]
  simpa [show n+2 ≠ x by omega,show n+3 ≠ x by omega,show n+4 ≠ x by omega] using z


/-- Induct on absence from a fixed table, so the induction matrix is bounded
even though the actual failure predicate is existential. -/
theorem noFailure (r : Env w) (x : Nat) (a : Formula) (ha : normalized a)
    (bad : N → Prop) (spec : ∀ i, S w (update r x i) a ↔ bad i)
    (start : ¬ bad 0) (k : N) (step : ∀ i, i < k → ¬ bad i → ¬ bad (i+1)) : ¬ bad k := by
  obtain ⟨l,b,d,g⟩ := finiteTests w r x a ha k
  have test (i) (h : i ≤ k) := (spec i).symm.trans (g i h)
  let ρ : Env w := update (update (update (update (fun _ => 0) 1 l) 2 b) 3 d) 4 k
  let f := Formula.imp (le (v 0) (v 4)) (RMTables.hit 1 2 3 0 5).neg
  have df : Delta0 f := .imp (.cmp false ..) (.neg (.ex true _ _ (by decide) (readD ..)))
  let p := fun i => i ≤ k → ¬ bad i
  have repr (i) : S w (update ρ 0 i) f ↔ p i := by
    rw [sImp,sLe,sNeg,ev,ev]
    unfold S
    rw [RMTables.satHit w _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
    simp [ρ,p]
    exact imp_congr_right fun hi => not_congr (test i hi).symm
  refine inductionS w ρ 0 f (sd df) p repr (fun _ => start) ?_ k le_rfl
  intro i ih h
  exact step i ((w.discrete ..).mp h) (ih ((w.discrete ..).mp h).le)


open Arithmetic (zero succ)
def frac (a d : N) : F N := ⟨a,0,d⟩
def outside (x : Nat) (a d : N) :=
  Before w x (frac w a d) ∨ After w x (frac w (a+1) d)

def failure (x : Nat) := Formula.ex 40 (.ex 41
  (.conj (read (v 50) (v 51) (v 0) (v 40))
    (.conj (read (v 52) (v 53) (v 0) (v 41))
      (.disj (below x ⟨v 40,zero,v 41⟩) (above x ⟨succ (v 40),zero,v 41⟩)))))

theorem failureNorm (x) : normalized (failure x) :=
  normal _ (.ex _ (.ex _ (.both (.basic (readD ..)) (.both (.basic (readD ..))
    (.either (samplePos _ _ (.basic (.cmp true ..))) (samplePos _ _ (.basic (.cmp true ..))))))))

theorem sFailure (r : Env w) (x) : S w r (failure x) ↔
    outside w x (entry w (r 50) (r 51) (r 0)) (entry w (r 52) (r 53) (r 0)) := by
  have bl (s : Env w) : S w s (below x ⟨v 40,zero,v 41⟩) ↔ Before w x (frac w (s 40) (s 41)) := by
    apply sSample w s x 10 (by decide) _ (fun q p => Less w (U' w q p) _)
    intros
    simp only [sLtF,upper,evA]
    simp [evalF,raw,RMReals.fill,RMReals.Q,frac,U']
  have ab (s : Env w) : S w s (above x ⟨succ (v 40),zero,v 41⟩) ↔
      After w x (frac w (s 40+1) (s 41)) := by
    apply sSample w s x 10 (by decide) _ (fun q p => Less w _ (B w q p))
    intros
    simp only [sLtF,lower,evA]
    simp [evalF,raw,RMReals.fill,RMReals.Q,frac,B]
  simp [failure,sEx,sAnd,sRead,sOr,bl,ab,outside]

theorem scaleBefore (x) (a d : N) :
    Before w x (frac w (3*a) (3*d)) ↔ Before w x (frac w a d) := by
  unfold Before
  apply exists_congr; intro q; apply exists_congr; intro p
  apply and_congr_right; intro _
  simp only [Less,C,frac,zero_mul,add_zero]
  have h : (0 : N) < 3 := by norm_num
  refine Iff.trans ?_ (mul_lt_mul_iff_right₀ h)
  ring_nf

theorem scaleAfter (x) (a d : N) :
    After w x (frac w (3*a) (3*d)) ↔ After w x (frac w a d) := by
  unfold After
  apply exists_congr; intro q; apply exists_congr; intro p
  apply and_congr_right; intro _
  simp only [Less,C,frac,zero_mul,add_zero]
  have h : (0 : N) < 3 := by norm_num
  refine Iff.trans ?_ (mul_lt_mul_iff_right₀ h)
  ring_nf


def LeftTest (x : Nat) (a d : N) :=
  AtTest w x d (fun q _ => Less w q (edge w a d 2 1))

theorem retained {x : Nat} (full : Full w x) {a d : N}
    (start : ¬ outside w x a d)
    (gapFree : ¬ (After w x (edge w a d 3 1) ∧ Before w x (edge w a d 3 2))) :
    (LeftTest w x a d → ¬ outside w x (3*a) (3*d)) ∧
    (¬ LeftTest w x a d → ¬ outside w x (3*a+2) (3*d)) := by
  constructor
  · intro h
    rintro (g|g)
    · exact start (.inl ((scaleBefore w x a d).mp g))
    · have m : ¬ Before w x (edge w a d 3 2) := fun e => gapFree ⟨g,e⟩
      obtain ⟨p,q,t,hp,_,e⟩ := (atTest_iff w ..).mp h
      exact lt_asymm e (forceRight w (valid w t).1 hp (fun f => m ⟨_,_,t,f⟩))
  · intro h
    rintro (g|g)
    · have m : ¬ After w x (edge w a d 3 1) := fun e => gapFree ⟨e,g⟩
      exact h (atTest_of_full w full d (fun q p t hp =>
        forceLeft w (valid w t).1 hp (fun f => m ⟨_,_,t,f⟩)))
    · rw [show 3*a+2+1 = 3*(a+1) by ring] at g
      exact start (.inr ((scaleAfter w x _ _).mp g))

/-- Any finite computation following the midpoint decision stays in
the retained closed cells if the point avoids the open gaps. -/
theorem confinement {x : Nat} (full : Full w x) (k b c u v' : N)
    (start : ¬ outside w x (entry w b c 0) (entry w u v' 0))
    (step : ∀ i, i < k →
      let a := entry w b c i
      let d := entry w u v' i
      (¬ (After w x (edge w a d 3 1) ∧ Before w x (edge w a d 3 2))) ∧
      entry w u v' (i+1) = 3*d ∧
      (LeftTest w x a d → entry w b c (i+1) = 3*a) ∧
      (¬ LeftTest w x a d → entry w b c (i+1) = 3*a+2)) :
    ¬ outside w x (entry w b c k) (entry w u v' k) := by
  let r : Env w := update (update (update (update (fun _ => 0) 50 b) 51 c) 52 u) 53 v'
  refine noFailure w r 0 _ (failureNorm x)
    (fun i => outside w x (entry w b c i) (entry w u v' i))
    (by intro i; simp [sFailure,r]) start k ?_
  intro i hi ih
  obtain ⟨g,e,l,j⟩ := step i hi
  have m := retained w full ih g
  rw [e]
  by_cases t : LeftTest w x (entry w b c i) (entry w u v' i)
  · rw [l t]; exact m.1 t
  · rw [j t]; exact m.2 t


/-- The enlargement has endpoints (4a-1)/(4d) and (4a+5)/(4d).
The signed code is essential at the leftmost cell. -/
def extraL (a d : N) : F N := ⟨4*a,1,4*d⟩
def extraR (a d : N) : F N := ⟨4*a+5,0,4*d⟩

theorem enlarged {a d : N} (hd : 0 < d) :
    Less w (extraL w a d) (frac w a d) ∧ Less w (frac w (a+1) d) (extraR w a d) := by
  constructor
  · simp only [Less,C,extraL,frac,zero_mul,one_mul,add_zero]
    rw [show 4*a*d = a*(4*d) by ring]
    exact lt_add_of_pos_right _ hd
  · simp only [Less,C,extraR,frac,zero_mul,add_zero]
    rw [show (4*a+5)*d = (a+1)*(4*d)+d by ring]
    exact lt_add_of_pos_right _ hd

theorem coversCell {x a d} (full : Full w x) (hd : 0 < d) (h : ¬ outside w x a d) :
    After w x (extraL w a d) ∧ Before w x (extraR w a d) :=
  ⟨(bridge w full (enlarged w hd).1).resolve_right (fun e => h (.inl e)),
   (bridge w full (enlarged w hd).2).resolve_left (fun e => h (.inr e))⟩

theorem separatedLeft {a b d : N} (hd : 0 < d) (h : a+2 ≤ b) :
    Less w (frac w (a+1) d) (extraL w b d) := by
  simp only [Less,C,extraL,frac,zero_mul,one_mul,add_zero]
  calc
    _ < (a+1)*(4*d)+d+3*d := lt_add_of_pos_right _ (mul_pos (by norm_num) hd)
    _ = 4*(a+2)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (w.nn _)) (w.nn _)

theorem separatedRight {a b d : N} (hd : 0 < d) (h : a+2 ≤ b) :
    Less w (extraR w a d) (frac w b d) := by
  simp only [Less,C,extraR,frac,zero_mul,add_zero]
  calc
    _ < (4*a+5)*d+3*d := lt_add_of_pos_right _ (mul_pos (by norm_num) hd)
    _ = (a+2)*(4*d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (w.nn _)

theorem missesOtherCell {x a b d} (hd : 0 < d) (h : ¬ outside w x a d)
    (apart : a+2 ≤ b ∨ b+2 ≤ a) :
    ¬ (After w x (extraL w b d) ∧ Before w x (extraR w b d)) := by
  rintro ⟨⟨q,p,t,f⟩,⟨u,s,g,j⟩⟩
  have pos4 : 0 < 4*d := mul_pos (by norm_num) hd
  apply h
  rcases apart with e|e
  · exact .inr ⟨_,_,t,transLess w _ _ _ hd pos4 (down w t) (separatedLeft w hd e) f⟩
  · exact .inl ⟨_,_,g,transLess w _ _ _ (up w g) pos4 hd j (separatedRight w hd e)⟩


theorem positiveInd (r : Env w) (x : Nat) (a : Formula) (ha : Pos a)
    (p : N → Prop) (e : ∀ i, S w (update r x i) a ↔ p i)
    (start : p 0) (step : ∀ i, p i → p (i+1)) (k : N) : p k := by
  obtain ⟨b,hb,eq⟩ := normal a ha
  exact inductionS w r x b hb p (fun i => (normS w _ eq).trans (e i)) start step k

/-- Once a strict violation occurs, it persists down either branch. -/
theorem outsideChild {x a d} (hd : 0 < d) (h : outside w x a d) :
    outside w x (3*a) (3*d) ∧ outside w x (3*a+2) (3*d) := by
  have hd3 : 0 < 3*d := mul_pos (by norm_num) hd
  have inc (m : N) : Less w (frac w m (3*d)) (frac w (m+2) (3*d)) := by
    simp only [Less,C,frac,zero_mul,add_zero,add_mul]
    exact lt_add_of_pos_right _ (mul_pos (by norm_num) hd3)
  rcases h with f|f
  · have g := (scaleBefore w x a d).mpr f
    refine ⟨.inl g,.inl ?_⟩
    obtain ⟨q,p,t,j⟩ := g
    exact ⟨q,p,t,transLess w _ _ _ (up w t) hd3 hd3 j (inc _)⟩
  · have g := (scaleAfter w x (a+1) d).mpr f
    rw [show 3*(a+1) = 3*a+2+1 by ring] at g
    refine ⟨.inr ?_,.inr g⟩
    obtain ⟨q,p,t,j⟩ := g
    rw [show 3*a+2+1 = 3*a+1+2 by ring] at j
    exact ⟨q,p,t,transLess w _ _ _ hd3 hd3 (down w t) (inc _) j⟩

structure Cells (k : N) where
  b : N
  c : N
  u : N
  t : N
  root : entry w b c 0 = 0 ∧ entry w u t 0 = 1
  pos : ∀ i, i ≤ k → 0 < entry w u t i
  child : ∀ i, i < k → entry w u t (i+1) = 3*entry w u t i ∧
    (entry w b c (i+1) = 3*entry w b c i ∨ entry w b c (i+1) = 3*entry w b c i+2)

variable {w} {k : w.Num}
def Cells.num (z : Cells w k) := entry w z.b z.c
def Cells.den (z : Cells w k) := entry w z.u z.t

theorem Cells.nested (z : Cells w k) {x : Nat}
    (endpt : ¬ outside w x (z.num k) (z.den k)) {j : w.Num} (hj : j ≤ k) :
    ¬ outside w x (z.num j) (z.den j) := by
  intro bad
  let r : Env w := update (update (update (update (update (update (fun _ => 0)
    50 z.b) 51 z.c) 52 z.u) 53 z.t) 54 j) 55 k
  let a := Formula.disj (lt (v 0) (v 54)) (.disj (lt (v 55) (v 0)) (failure x))
  have h : Pos a := .either (.basic (.cmp true ..)) (.either (.basic (.cmp true ..))
    (.ex _ (.ex _ (.both (.basic (readD ..)) (.both (.basic (readD ..))
      (.either (samplePos _ _ (.basic (.cmp true ..))) (samplePos _ _ (.basic (.cmp true ..)))))))))
  let p := fun i => j ≤ i → i ≤ k → outside w x (z.num i) (z.den i)
  have e (i) : S w (update r 0 i) a ↔ p i := by
    simp [a,sOr,sLt,sFailure,r,p,num,den,← not_le,imp_iff_not_or]
  apply endpt
  refine positiveInd w r 0 a h p e ?_ ?_ k hj le_rfl
  · intro h0 _
    rwa [← le_antisymm h0 (w.nn j)]
  intro i ih lo hi
  rcases lt_or_eq_of_le lo with l|l
  · have m := (w.discrete ..).mp hi
    have f := outsideChild w (z.pos i m.le) (ih (RMTables.ltNext.mp l) m.le)
    obtain ⟨d,g⟩ := z.child i m
    unfold num den
    rw [d]
    rcases g with g|g
    · rw [g]; exact f.1
    · rw [g]; exact f.2
  · rw [← l]; exact bad


/-- A cell trace labelled by the original residue record. -/
structure Labelled (w : World) (k : w.Num) extends Cells w k where
  bits : w.Num
  stepSize : w.Num
  follows : ∀ i, i < k →
    (entry w bits stepSize i = 0 ∧ toCells.num (i+1) = 3*toCells.num i) ∨
    (entry w bits stepSize i = 1 ∧ toCells.num (i+1) = 3*toCells.num i+2)

def Labelled.bit (z : Labelled w k) := entry w z.bits z.stepSize
def Apart (a b : w.Num) := a+2 ≤ b ∨ b+2 ≤ a

def compareAt :=
  let sameBit := Formula.ex 12 (.conj (read (v 5) (v 6) (v 11) (v 12))
    (read (v 7) (v 8) (v 11) (v 12)))
  Formula.ex 9 (.ex 10 (.conj (read (v 1) (v 2) (v 0) (v 9))
    (.conj (read (v 3) (v 4) (v 0) (v 10))
      (.disj (.disj (le (Arithmetic.add (v 9) two) (v 10))
                     (le (Arithmetic.add (v 10) two) (v 9)))
        (.conj (.equal (v 9) (v 10)) (boundedAll true 11 (v 0) sameBit))))))

theorem comparePos : Pos compareAt :=
  .ex _ (.ex _ (.both (.basic (readD ..)) (.both (.basic (readD ..))
    (.either (.either (.basic (.cmp false ..)) (.basic (.cmp false ..)))
      (.both (.basic (.equal ..)) (.loop _ _ (by decide)
        (.ex _ (.both (.basic (readD ..)) (.basic (readD ..))))))))))

theorem compareSpec (r : Env w) : S w r compareAt ↔
    let a := entry w (r 1) (r 2) (r 0)
    let b := entry w (r 3) (r 4) (r 0)
    Apart a b ∨ (a = b ∧ ∀ i, i < r 0 →
      entry w (r 5) (r 6) i = entry w (r 7) (r 8) i) := by
  norm_num [compareAt,sEx,sAnd,sRead,sOr,sLe,sEq,ea,two,sLoop _ _ 11 0 _ (by decide),Apart]

theorem apartNext {a b c d : w.Num} (h : a+2 ≤ b)
    (f : c = 3*a ∨ c = 3*a+2) (g : d = 3*b ∨ d = 3*b+2) : c+2 ≤ d := by
  calc
    _ ≤ 3*a+2+2 := by
      rcases f with rfl|rfl
      · exact le_add_of_nonneg_right (w.nn _)
      · exact le_rfl
    _ ≤ 3*(a+2) := by
      rw [show 3*(a+2) = 3*a+2+2+2 by ring]
      exact le_add_of_nonneg_right (w.nn _)
    _ ≤ 3*b := mul_le_mul_of_nonneg_left h (w.nn _)
    _ ≤ d := by rcases g with rfl|rfl; exact le_rfl; exact le_add_of_nonneg_right (w.nn _)

theorem Labelled.compare {m : w.Num} (z : Labelled w k) (y : Labelled w m)
    (mk : m ≤ k) :
    Apart (z.num m) (y.num m) ∨ (z.num m = y.num m ∧ ∀ i, i < m → z.bit i = y.bit i) := by
  let r : Env w := update (update (update (update (update (update (update (update
    (fun _ => 0) 1 z.b) 2 z.c) 3 y.b) 4 y.c) 5 z.bits) 6 z.stepSize) 7 y.bits) 8 y.stepSize
  let P := fun i => Apart (z.num i) (y.num i) ∨
    (z.num i = y.num i ∧ ∀ j, j < i → z.bit j = y.bit j)
  have base : P 0 := .inr ⟨z.root.1.trans y.root.1.symm,
    fun i hi => (not_lt_of_ge (w.nn i) hi).elim⟩
  let s := update r 13 m
  let f := Formula.disj (lt (v 13) (v 0)) compareAt
  have d : Pos f := .either (.basic (.cmp true ..)) comparePos
  have e (i) : S w (update s 0 i) f ↔ (m < i ∨ P i) := by
    simp [f,sOr,sLt,compareSpec,s,r,P,Cells.num,bit]
  suffices m < m ∨ P m from this.resolve_left (lt_irrefl m)
  refine positiveInd w s 0 f d _ e (.inr base) ?_ m
  intro i ih
  by_cases hi : m < i+1
  · exact .inl hi
  have l := (w.discrete ..).mp (le_of_not_gt hi)
  have u := l.trans_le mk
  right
  rcases ih.resolve_left (not_lt_of_ge l.le) with (h|h)|⟨h,t⟩
  · exact .inl (.inl (apartNext h (z.child i u).2 (y.child i l).2))
  · exact .inl (.inr (apartNext h (y.child i l).2 (z.child i u).2))
  have more (eq : z.bit i = y.bit i) : ∀ j, j < i+1 → z.bit j = y.bit j := by
    intro j hj
    rcases RMGraphs.below w hj with v|rfl
    · exact t j v
    · exact eq
  unfold P
  rcases z.follows i u with ⟨a,b⟩|⟨a,b⟩ <;> rcases y.follows i l with ⟨c,d⟩|⟨c,d⟩ <;>
    rw [b,d,h]
  · exact .inr ⟨rfl,more (a.trans c.symm)⟩
  · exact .inl (.inl le_rfl)
  · exact .inl (.inr le_rfl)
  · exact .inr ⟨rfl,more (a.trans c.symm)⟩


theorem Cells.denEq {m : w.Num} (z : Cells w k) (y : Cells w m) (mk : m ≤ k) :
    z.den m = y.den m := by
  refine agreeInd w z.u z.t y.u y.t m (z.root.2.trans y.root.2.symm) ?_
  intro i hi e
  rw [(z.child i (hi.trans_le mk)).1,(y.child i hi).1,e]

theorem Labelled.avoidMissing {m : w.Num} (z : Labelled w k) (y : Labelled w m)
    (mk : m ≤ k) {x : Nat} (endpt : ¬ outside w x (z.num k) (z.den k))
    (missing : ¬ ∀ i, i < m → z.bit i = y.bit i) :
    ¬ (After w x (extraL w (y.num m) (y.den m)) ∧
       Before w x (extraR w (y.num m) (y.den m))) := by
  have apart := (z.compare y mk).resolve_right (fun h => missing h.2)
  rw [← z.denEq y.toCells mk]
  exact missesOtherCell w (z.pos m mk) (z.nested endpt mk) apart

theorem Cells.ownGap (z : Cells w k) {i : w.Num} (hi : i < k)
    {x : Nat} (endpt : ¬ outside w x (z.num k) (z.den k)) :
    ¬ (After w x (edge w (z.num i) (z.den i) 3 1) ∧
       Before w x (edge w (z.num i) (z.den i) 3 2)) := by
  have h := z.nested endpt ((w.discrete ..).mpr hi)
  obtain ⟨d,g⟩ := z.child i hi
  unfold Cells.num Cells.den at h
  rw [d] at h
  intro f
  rcases g with g|g <;> rw [g] at h
  · exact h (.inr f.1)
  · exact h (.inl f.2)

theorem Labelled.avoidGap {m : w.Num} (z : Labelled w k) (y : Labelled w m)
    (mk : m < k) {x : Nat} (endpt : ¬ outside w x (z.num k) (z.den k)) :
    ¬ (After w x (edge w (y.num m) (y.den m) 3 1) ∧
       Before w x (edge w (y.num m) (y.den m) 3 2)) := by
  rw [← z.denEq y.toCells mk.le]
  rcases z.compare y mk.le with apart|⟨e,_⟩
  · let a := y.num m
    let d := z.den m
    have hd : 0 < d := z.pos m mk.le
    have l : Less w (extraL w a d) (edge w a d 3 1) := by
      simp only [Less,C,edge,extraL,zero_mul,one_mul,add_zero]
      rw [show (3*a+1)*(4*d)+3*d = 4*a*(3*d)+7*d by ring]
      exact lt_add_of_pos_right _ (mul_pos (by norm_num) hd)
    have r : Less w (edge w a d 3 2) (extraR w a d) := by
      simp only [Less,C,edge,extraR,zero_mul,add_zero]
      rw [show (4*a+5)*(3*d) = (3*a+2)*(4*d)+7*d by ring]
      exact lt_add_of_pos_right _ (mul_pos (by norm_num) hd)
    have h3 : 0 < 3*d := mul_pos (by norm_num) hd
    have h4 : 0 < 4*d := mul_pos (by norm_num) hd
    rintro ⟨⟨q,p,t,f⟩,⟨u,s,g,j⟩⟩
    exact missesOtherCell w hd (z.nested endpt mk.le) apart
      ⟨⟨q,p,t,transLess w _ _ _ h4 h3 (down w t) l f⟩,
       ⟨u,s,g,transLess w _ _ _ (up w g) h3 h4 j r⟩⟩
  · rw [← e]; exact z.ownGap mk endpt


open Arithmetic (add mul)
def zeroStart := Formula.equal (v 3) zero
def appendDigit := Formula.ex 10 (.conj (read (v 20) (v 21) (v 1) (v 10))
    (.equal (v 3) (add (mul three (v 2)) (mul two (v 10)))))

theorem digitCompat : compatible zeroStart appendDigit := by
  constructor
  · intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide

variable (w)
theorem numeratorTrace (n b c : N) :
    ∃ u t, entry w u t 0 = 0 ∧ ∀ i, i < n →
      entry w u t (i+1) = 3*entry w u t i + 2*entry w b c i := by
  let r : Env w := update (update (fun _ => 0) 20 b) 21 c
  have g : Tot w (Init w r zeroStart) := by simp [Tot,Un,Init,zeroStart,sEq]
  have e (i x y) : Step w r appendDigit i x y ↔ y = 3*x+2*entry w b c i := by
    norm_num [Step,r,appendDigit,sEx,sAnd,sRead,sEq,ea,D03.em,two,three]
  have f (i x) : Tot w (Step w r appendDigit i x) := by simp [Tot,Un,e]
  obtain ⟨_,u,t,⟨h,j⟩,_⟩ := (runTot w r (.basic (.equal ..))
    (.ex _ (.both (.basic (readD ..)) (.basic (.equal ..)))) digitCompat g f n).1
  exact ⟨u,t,by simpa [Init,zeroStart,sEq] using h,fun i hi => (e ..).mp (j i hi)⟩

theorem labelledExists (n b c : N)
    (binary : ∀ i, i < n → entry w b c i = 0 ∨ entry w b c i = 1) :
    ∃ z : Labelled w n, z.bits = b ∧ z.stepSize = c := by
  obtain ⟨u,t,h,j⟩ := numeratorTrace w n b c
  obtain ⟨_,v',s,⟨a,f⟩,_⟩ := (powTot w 1 n).1
  have d (i) (hi : i < n) : entry w v' s (i+1) = 3*entry w v' s i := by
    rw [f i hi]; ring
  have p (i) (hi : i ≤ n) : 0 < entry w v' s i :=
    (w.nn i).trans_lt (powBound w (b := 1) (n := i) ⟨v',s,⟨a,fun m hm => f m (hm.trans_le hi)⟩,rfl⟩)
  have branch (i) (hi : i < n) :
      (entry w b c i = 0 ∧ entry w u t (i+1) = 3*entry w u t i) ∨
      (entry w b c i = 1 ∧ entry w u t (i+1) = 3*entry w u t i+2) := by
    rcases binary i hi with l|l
    · exact .inl ⟨l,by rw [j i hi,l,mul_zero,add_zero]⟩
    · exact .inr ⟨l,by rw [j i hi,l,mul_one]⟩
  exact ⟨⟨⟨u,t,v',s,⟨h,a⟩,p,fun i hi => ⟨d i hi,(branch i hi).imp And.right And.right⟩⟩,
    b,c,branch⟩,rfl,rfl⟩


theorem constantInCell {x : Nat} {a d : N} (hd : 0 < d)
    (hc : Const w x (frac w a d)) : ¬ outside w x a d := by
  rintro (⟨q,p,h,e⟩|⟨q,p,h,e⟩)
  · exact lt_asymm (brackets w hd hc h).2 e
  · have step : Less w (frac w a d) (frac w (a+1) d) := by
      simp only [Less,frac,C,zero_mul,add_zero,add_mul,one_mul]
      exact lt_add_of_pos_right _ hd
    exact lt_asymm (brackets w hd hc h).1
      (transLess w _ _ _ hd hd (down w h) step e)

theorem constantFast {x : Nat} {z : F N} (hz : 0 < z.d) (hc : Const w x z) :
    Agree w x x := by
  suffices ¬ Sep w x x from ⟨this,this⟩
  rintro ⟨q,p,h,t,s,g,k⟩
  exact lt_asymm (brackets w hz hc g).1
    (transLess w _ _ _ hz (up w h) (down w g) (brackets w hz hc h).2 k)

variable {w}
theorem Labelled.leftEndpoint (z : Labelled w k) {x : Nat}
    (hc : Const w x (frac w (z.num k) (z.den k))) :
    Agree w x x ∧ ¬ outside w x 0 1 ∧
    ∀ m, m < k → ∀ y : Labelled w m,
      (¬ (After w x (edge w (y.num m) (y.den m) 3 1) ∧
          Before w x (edge w (y.num m) (y.den m) 3 2))) ∧
      ((¬ ∀ i, i < m → z.bit i = y.bit i) →
        ¬ (After w x (extraL w (y.num m) (y.den m)) ∧
           Before w x (extraR w (y.num m) (y.den m)))) := by
  have h := constantInCell w (z.pos k le_rfl) hc
  refine ⟨constantFast w (z.pos k le_rfl) hc,?_,fun m hm y =>
    ⟨z.avoidGap y hm h,z.avoidMissing y hm.le h⟩⟩
  have f := z.nested h (w.nn k)
  unfold Cells.num Cells.den at f
  rwa [z.root.1,z.root.2] at f


local notation "D" => Derives RCA0
open private unchanged updateId from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation

theorem existsSetIntro (i : Nat) (a : Formula) : D (.imp a (.exSet i a)) := by
  have h : D (.imp (.allSet i a.neg) a.neg) :=
    ⟨.instSet i a.neg i _ (by simp [Formula.instSet,updateId,unchanged,Formula.Alpha])⟩
  apply prove
  intro W r
  have e := RMGraphs.sound W r h
  simp only [Formula.exSet,sImp,sNeg] at e ⊢
  exact fun g l => e l g

theorem existsSetElim {i : Nat} {a b : Formula} (hi : i ∉ b.fs)
    (h : D (.imp a b)) : D (.imp (.exSet i a) b) := by
  have e : D (.imp b.neg (.allSet i a.neg)) :=
    ⟨.mp (.distSet i b.neg a.neg hi) (.genSet i (contraposeD h).some)⟩
  apply prove
  intro W r
  have f := RMGraphs.sound W r e
  simp only [Formula.exSet,sImp,sNeg] at f ⊢
  exact fun g => Classical.byContradiction fun l => g (f l)

theorem existsSetMap {i : Nat} {a b : Formula} (h : D (.imp a b)) :
    D (.imp (.exSet i a) (.exSet i b)) :=
  existsSetElim (by simp [Formula.exSet,Formula.fs]) (composeD (existsSetIntro i b) h)

/-- Constant output with rational digits in slots 30,31,32. -/
def constPairs := boundedEx false 0 (v 9) (boundedEx false 3 (v 9)
  (boundedEx false 5 (v 9) (.conj (.equal (v 9) (pair (v 0) (v 3)))
    (.conj (tri (v 30) (v 31) (v 5)) (tri (v 5) (v 32) (v 3))))))
def constGraph (x : Nat) := Formula.all 9 (.iff (.mem (v 9) x) constPairs)

theorem constGraphExists (x : Nat) : D (.exSet x (constGraph x)) := by
  have h : x ∉ constPairs.fs := by rw [show constPairs.fs = ∅ by decide]; simp
  have d : Delta0 constPairs := .ex false _ _ (by decide) (.ex false _ _ (by decide)
    (.ex false _ _ (by decide) (dc (.equal ..) (dc (.equal ..) (.equal ..)))))
  have mem : deltaInstance 9 x constPairs constPairs.neg ∈ RCA0 :=
    Or.inr ⟨9,x,_,_,sd d,sd (.neg d),h,h,rfl⟩
  refine mp (RMLogic.specializeClosure ⟨.premise _ mem⟩) (prove _ ?_)
  intro W r
  simp [sAll,sIff,sNeg]


variable (w)
theorem sConstPairs (r : Env w) : S w r constPairs ↔
    ∃ i, r 9 = pairN w i (P w (P w (r 30) (r 31)) (r 32)) := by
  simp [constPairs,sBound _ _ 0 9 _ (by decide),sBound _ _ 3 9 _ (by decide),
    sBound _ _ 5 9 _ (by decide),sEq,sTri,sAnd,ep]
  constructor
  · rintro ⟨i,_,_,_,e⟩; exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    let t := P w (r 30) (r 31)
    let j := P w t (r 32)
    obtain ⟨hi,hj⟩ := pBound w i j
    rw [e]
    exact ⟨i,hi,hj,(coord w t _).1.trans hj,rfl⟩

theorem sMemGraph (r : Env w) (x) (i j : N) :
    S w (update r 9 (pairN w i j)) (.mem (v 9) x) ↔ G w x i j := by
  let s : Env w := update (update (fun _ => 0) 0 i) 3 j
  have e : E w (update r 9 (pairN w i j)) (v 9) = E w s (pair (v 0) (v 3)) := by simp [s,ep]
  unfold E at e
  unfold World.E at e
  refine Iff.trans (congSat w (.mem (v 9) x) _ (update v 9 ((pair (v 0) (v 3)).subst (rep w ∘ s))) ?_) Iff.rfl
  intro l hl
  have he : l = 9 := by simpa [Formula.fv,v,FirstOrder.Language.Term.varFinset] using hl
  subst l
  rw [update_self]
  exact e


theorem constGraphFacts (r : Env w) (x) (h : S w r (constGraph x)) :
    Full w x ∧ Const w x (evalF w r (raw true 30)) := by
  have g (i j : N) : G w x i j ↔ j = P w (P w (r 30) (r 31)) (r 32) := by
    have f := (sAll ..).mp h (pairN w i j)
    rw [sIff,sMemGraph,sConstPairs] at f
    simp at f
    rw [f]
    exact ⟨fun ⟨_,e⟩ => (pInj w e).2,fun e => ⟨i,by rw [e]⟩⟩
  constructor
  · intro i; simp [Tot,Un,g]
  · rintro _ _ ⟨i,a,b,c,k,_,rfl⟩
    obtain ⟨e,rfl'⟩ := D03.inject w ((g _ _).mp k)
    obtain ⟨ha,hb⟩ := D03.inject w e
    subst a b c
    simp [Eqv,evalF,raw,RMReals.Q]

theorem constantRealExists (x : Nat) :
    D (.exSet x (.conj (fast x) (constantName x))) := by
  refine mp (existsSetMap ?_) (constGraphExists x)
  apply prove
  intro W r
  rw [sImp,sAnd,sFast,sConst]
  intro g
  obtain ⟨f,h⟩ := constGraphFacts W r x g
  exact ⟨⟨f,constantFast W (by simp [evalF,raw,pos]) h⟩,h⟩


theorem sGraphAt (r : Env w) (x) (a b : Tm) :
    S w r (graphAt x a b) ↔ G w x (E w r a) (E w r b) := by
  rw [← sMemGraph w r]
  have e : E w r (pair a b) =
      E w (update r 9 (pairN w (E w r a) (E w r b))) (v 9) := by simp [ep]
  unfold E World.E at e
  refine Iff.trans Iff.rfl (congSat w (.mem (v 9) x)
    (update v 9 ((pair a b).subst (rep w ∘ r))) _ ?_)
  intro l hl
  have he : l = 9 := by simpa [Formula.fv,v,FirstOrder.Language.Term.varFinset] using hl
  subst l
  rw [update_self]
  exact e

theorem sPoint (r : Env w) (x) :
    S w r (point x) ↔ (Full w x ∧ Agree w x x) ∧ ¬ outside w x 0 1 := by
  have bz : S w r (below x Z) ↔ Before w x (frac w 0 1) := by
    apply sSample w r x 10 (by decide) _ (fun q p => Less w (U' w q p) _)
    intros
    simp only [sLtF,upper,evA]
    simp [evalF,raw,RMReals.fill,RMReals.Q,frac,U',Z,natF]
  have au : S w r (above x U) ↔ After w x (frac w (0+1) 1) := by
    apply sSample w r x 10 (by decide) _ (fun q p => Less w _ (B w q p))
    intros
    simp only [sLtF,lower,evA]
    simp [evalF,raw,RMReals.fill,RMReals.Q,frac,B,U,natF]
  simp only [point,sAnd,sFast,sNeg,bz,au,outside,not_or]

def Inside (l u x : Nat) (i : N) := ∃ j k, G w l i j ∧ G w u i k ∧
  After w x (valF w true j) ∧ Before w x (valF w true k)

theorem sInside (r : Env w) (l u x) : S w r (inside l u x) ↔ Inside w l u x (r 0) := by
  have ab (s : Env w) : S w s (above x (raw true 20)) ↔
      After w x (evalF w s (raw true 20)) := by
    apply sSample w s x 10 (by decide) _ (fun q p => Less w _ (B w q p))
    intros
    simp only [sLtF,lower,evA]
    simp [evalF,raw,RMReals.fill,RMReals.Q,B]
  have bl (s : Env w) : S w s (below x (raw true 30)) ↔
      Before w x (evalF w s (raw true 30)) := sGapL w s x
  simp [inside,endpoints,sEx,sAnd,sGraphAt,sUnpack _ _ 1 20 _ (by decide),
    sUnpack _ _ 2 30 _ (by decide),ab,bl,Inside,evalRaw,valF]

theorem sTotalGraph (r : Env w) (x) : S w r (RMTrees.totalGraph x) ↔ Full w x := by
  have vv (s : Env w) (i : Nat) : E w s (.var i) = s i := ev ..
  simp [RMTrees.totalGraph,functionOn,vv,sAll,sImp,sEq,sEx,sAnd,sGraphAt,Full,Tot,Un]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨y,h,t⟩
    exact ⟨⟨y,h⟩,fun j e k f => (t k f).trans (t j e).symm⟩
  · rintro ⟨⟨y,h⟩,t⟩
    exact ⟨y,h,t y h⟩


def finiteHead (l u x : Nat) :=
  Formula.allSet x (.imp (point x) (boundedEx true 0 (v 8) (inside l u x)))

theorem finiteHeadElim (l u x : Nat) :
    D (.imp (finiteHead l u x) (.imp (point x) (boundedEx true 0 (v 8) (inside l u x)))) :=
  ⟨.instSet x _ x _ (by simp [Formula.instSet,updateId,unchanged,Formula.Alpha])⟩

theorem sIntervals (r : Env w) (l u) : S w r (intervals l u) ↔
    Full w l ∧ Full w u ∧ ∀ i, ∃ j k, G w l i j ∧ G w u i k ∧
      Less w (valF w true j) (valF w true k) := by
  simp [intervals,sAnd,sTotalGraph,sAll,endpoints,sEx,sGraphAt,sUnpack _ _ 1 20 _ (by decide),
    sUnpack _ _ 2 30 _ (by decide),sLtF,evalRaw,valF]

theorem sHeadBody (r : Env w) (l u x) :
    S w r (boundedEx true 0 (v 8) (inside l u x)) ↔
      ∃ i, i < r 8 ∧ Inside w l u x i := by
  change S w r (.ex 0 (.conj (lt (v 0) (v 8)) (inside l u x))) ↔ _
  simp [sEx,sAnd,sLt,sInside]

/-- Discharge the fresh real variable using genuine RCA₀ comprehension.
The certificate may have arbitrary number parameters. Slots 30–32
specify the constant rational point refuting this initial segment. -/
theorem refuteHead {h : Formula} {l u x : Nat} (fresh : x ∉ h.fs)
    (miss : ∀ W r, S W r h → Full W x → Const W x (evalF W r (raw true 30)) →
      ¬ outside W x 0 1 ∧ ∀ i, i < r 8 → ¬ Inside W l u x i) :
    D (.imp h (finiteHead l u x).neg) := by
  have f : D (.imp (constGraph x) (.imp h (finiteHead l u x).neg)) := by
    apply prove
    intro W r
    rw [sImp,sImp,sNeg]
    intro g e t
    obtain ⟨full,c⟩ := constGraphFacts W r x g
    obtain ⟨pt,avoid⟩ := miss W r e full c
    have m := RMGraphs.sound W r (finiteHeadElim l u x)
    rw [sImp,sImp,sPoint,sHeadBody] at m
    obtain ⟨i,hi,j⟩ := m t ⟨⟨full,constantFast W (by simp [evalF,raw,pos]) c⟩,pt⟩
    exact avoid i hi j
  exact mp (existsSetElim (by simp [Formula.fs,finiteHead,fresh]) f) (constGraphExists x)


def SameBits (l b c u t : N) := ∀ i, i < l → entry w b c i = entry w u t i

theorem sBA (r : Env w) (i : Nat) (t : Tm) (f : Formula) :
    S w r (boundedAll false i t f) ↔ ∀ a, a ≤ E w (update r i a) t →
      S w (update r i a) f := by
  change S w r (.all i (.imp (le (v i) t) f)) ↔ _
  simp [sAll,sImp,sLe]

theorem sBits (r : Env w) (l b c u t : Nat) :
    S w r (agrees (v l) (v b) (v c) (v u) (v t)) ↔
    SameBits w (r l) (r b) (r c) (r u) (r t) := by
  let s := (v l).varFinset ∪ (v b).varFinset ∪ (v c).varFinset ∪
    (v u).varFinset ∪ (v t).varFinset
  let i := fresh s
  have h : l < i ∧ b < i ∧ c < i ∧ u < i ∧ t < i := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> apply freshGt <;> simp [s,v,FirstOrder.Language.Term.varFinset]
  change S w r (boundedAll true i (v l) (boundedAll false (i+1) (v b)
    (.imp (read (v b) (v c) (v i) (v (i+1))) (read (v u) (v t) (v i) (v (i+1)))))) ↔ _
  simp only [sLoop _ _ _ _ _ (show i ≠ l by omega),sBA,sImp,sRead,ev,update_self,
    update_of_ne (show b ≠ i+1 by omega),update_of_ne (show b ≠ i by omega),
    update_of_ne (show c ≠ i+1 by omega),update_of_ne (show c ≠ i by omega),
    update_of_ne (show u ≠ i+1 by omega),update_of_ne (show u ≠ i by omega),
    update_of_ne (show t ≠ i+1 by omega),update_of_ne (show t ≠ i by omega),
    update_of_ne (show i ≠ i+1 by omega)]
  constructor
  · exact fun e j hj => e j hj _ (remEntry w _ _ _).le rfl
  · rintro e j hj _ _ rfl
    exact e j hj

def rc (l b c : N) := pairN w l (pairN w b c)
def Canonical (l b c : N) :=
  ∀ u t, SameBits w l b c u t → rc w l b c ≤ rc w l u t

theorem rcBounds (l b c : N) : b ≤ rc w l b c ∧ c ≤ rc w l b c :=
  ⟨(pBound w b c).1.trans (pBound w l _).2,(pBound w b c).2.trans (pBound w l _).2⟩

theorem sCanonical (r : Env w) (l b c : Nat) :
    S w r (RMTrees.canonical (v l) (v b) (v c)) ↔ Canonical w (r l) (r b) (r c) := by
  let s := (v l).varFinset ∪ (v b).varFinset ∪ (v c).varFinset
  let i := fresh s
  have h : l < i ∧ b < i ∧ c < i := by
    refine ⟨?_,?_,?_⟩ <;> apply freshGt <;> simp [s,v,FirstOrder.Language.Term.varFinset]
  let n := RMTrees.recordCode (v l) (v b) (v c)
  change S w r (boundedAll false i n (boundedAll false (i+1) n
    (.imp (agrees (v l) (v b) (v c) (v i) (v (i+1)))
      (le n (RMTrees.recordCode (v l) (v i) (v (i+1))))))) ↔ _
  simp only [sBA,sImp,sBits,sLe,n,RMTrees.recordCode,ep,ev,update_self,
    update_of_ne (show l ≠ i+1 by omega),update_of_ne (show l ≠ i by omega),
    update_of_ne (show b ≠ i+1 by omega),update_of_ne (show b ≠ i by omega),
    update_of_ne (show c ≠ i+1 by omega),update_of_ne (show c ≠ i by omega),
    update_of_ne (show i ≠ i+1 by omega)]
  constructor
  · intro e u t f
    by_contra bad
    have m := (lt_of_not_ge bad).le
    exact bad (e u ((rcBounds w _ _ _).1.trans m) t ((rcBounds w _ _ _).2.trans m) f)
  · exact fun g u _ t _ => g u t


def shortRecord := Formula.ex 4 (.ex 5
  (.conj (lt (RMTrees.recordCode (v 1) (v 4) (v 5)) (v 0))
    (agrees (v 1) (v 2) (v 3) (v 4) (v 5))))

theorem canonicalExists (l b c : N) :
    ∃ u t, SameBits w l b c u t ∧ Canonical w l u t := by
  by_contra hn
  let r : Env w := update (update (update (fun _ => 0) 1 l) 2 b) 3 c
  let bad := fun i => ∃ u t, rc w l u t < i ∧ SameBits w l b c u t
  have e (i) : S w (update r 0 i) shortRecord ↔ bad i := by
    simp [shortRecord,sEx,sAnd,sLt,RMTrees.recordCode,ep,sBits,r,bad,rc]
  have h : normalized shortRecord :=
    normal _ (.ex _ (.ex _ (.both (.basic (.cmp true ..)) (.basic (agreesD ..)))))
  have z : ¬ bad 0 := fun ⟨_,_,f,_⟩ => (w.nn _).not_gt f
  have step (i) (ih : ¬ bad i) : ¬ bad (i+1) := by
    rintro ⟨u,t,hi,g⟩
    refine hn ⟨u,t,g,?_⟩
    intro y s m
    by_contra k
    exact ih ⟨y,s,(lt_of_not_ge k).trans_le (RMTables.ltNext.mp hi),
      fun j hj => (g j hj).trans (m j hj)⟩
  exact noFailure w r 0 shortRecord h bad e z (rc w l b c + 1) (fun i _ => step i)
    ⟨b,c,RMTables.ltNext.mpr le_rfl,fun _ _ => rfl⟩

theorem canonicalUnique {l b c u t : N} (h : Canonical w l b c)
    (f : Canonical w l u t) (e : SameBits w l b c u t) : b = u ∧ c = t :=
  pInj w (pInj w (le_antisymm (h _ _ e) (f _ _ (fun j hj => (e j hj).symm)))).2

def Mem (x : Nat) (n : N) := S w (fun _ => n) (.mem (v 0) x)

theorem sMem (r : Env w) (x) (t : Tm) :
    S w r (.mem t x) ↔ Mem w x (E w r t) := by
  refine Iff.trans Iff.rfl (congSat w (.mem (v 0) x)
    (update v 0 (t.subst (rep w ∘ r))) (rep w ∘ (fun _ => E w r t)) ?_)
  intro l hl
  have he : l = 0 := by simpa [Formula.fv,v,FirstOrder.Language.Term.varFinset] using hl
  subst l
  simp [E,World.E]

def InTree (T : Nat) (l b c : N) := Canonical w l b c ∧ Mem w T (rc w l b c)

theorem sNode (r : Env w) (T l b c : Nat) :
    S w r (RMTrees.node T (v l) (v b) (v c)) ↔ InTree w T (r l) (r b) (r c) := by
  rw [RMTrees.node,sAnd,sCanonical,sMem]
  simp [InTree,RMTrees.recordCode,ep,rc]

def PrefixClosed (T : Nat) := ∀ l b c, InTree w T l b c →
    ∀ m, m ≤ l → ∃ u t, InTree w T m u t ∧ SameBits w m b c u t
def Binary (b c l : N) := ∀ i, i < l → entry w b c i = 0 ∨ entry w b c i = 1

theorem treeFacts (r : Env w) (T : Nat) (h : S w r (RMTrees.infiniteTree T))
    (g : S w r (RMTrees.binaryTree T)) :
    PrefixClosed w T ∧ (∀ l, ∃ b c, InTree w T l b c) ∧
    ∀ l b c, InTree w T l b c → Binary w b c l := by
  simp only [RMTrees.infiniteTree,sAnd] at h
  obtain ⟨f,h⟩ := h
  simp [RMTrees.tree,sAll,sImp,sMem,sEx,sAnd,sEq,sBA,sBits,sNode,sCanonical,
    RMTrees.recordCode,ep] at f
  simp [sAll,sEx,sNode] at h
  have j := ((sAnd ..).mp g).2
  simp [RMTrees.allNodes,sAll,sImp,sNode,sLoop _ _ 3 0 _ (by decide),sOr,sRead] at j
  refine ⟨?_,h,?_⟩
  · intro l b c e
    obtain ⟨k,u,t,a,_,m⟩ := f _ e.2
    obtain ⟨rfl,p⟩ := pInj w a
    obtain ⟨rfl,rfl⟩ := pInj w p
    exact m
  · intro l b c e i hi
    exact (j l b c e i hi).imp Eq.symm Eq.symm


/-- Certificate slots 10–16 are length, label record, numerator record and
denominator record. The latter two include their final entries. -/
def checkStep :=
  boundedEx false 18 (v 13) (boundedEx false 19 (v 15)
    (.conj (read (v 13) (v 14) (v 17) (v 18))
      (.conj (read (v 15) (v 16) (v 17) (v 19))
        (.conj (read (v 15) (v 16) (succ (v 17)) (mul three (v 19)))
          (.disj
            (.conj (read (v 11) (v 12) (v 17) zero)
              (read (v 13) (v 14) (succ (v 17)) (mul three (v 18))))
            (.conj (read (v 11) (v 12) (v 17) one)
              (read (v 13) (v 14) (succ (v 17)) (add (mul three (v 18)) two))))))))
def checkTrace := Formula.conj (read (v 13) (v 14) zero zero)
  (.conj (read (v 15) (v 16) zero one) (boundedAll true 17 (v 10) checkStep))

def LabelTrace (m b c u t f g : N) :=
  entry w u t 0 = 0 ∧ entry w f g 0 = 1 ∧ ∀ i, i < m →
    entry w f g (i+1) = 3*entry w f g i ∧
    ((entry w b c i = 0 ∧ entry w u t (i+1) = 3*entry w u t i) ∨
     (entry w b c i = 1 ∧ entry w u t (i+1) = 3*entry w u t i+2))

def labelOf {m b c u t f g : N} (h : LabelTrace w m b c u t f g) : Labelled w m :=
  ⟨⟨u,t,f,g,⟨h.1,h.2.1⟩,fun i hi =>
    (w.nn i).trans_lt (powBound w (b := 1) (n := i)
      ⟨f,g,⟨h.2.1,fun j hj => by rw [(h.2.2 j (hj.trans_le hi)).1]; ring⟩,rfl⟩),
    fun i hi => ⟨(h.2.2 i hi).1,(h.2.2 i hi).2.imp And.right And.right⟩⟩,
    b,c,fun i hi => (h.2.2 i hi).2⟩

theorem labelTrace {m : N} (z : Labelled w m) :
    LabelTrace w m z.bits z.stepSize z.b z.c z.u z.t :=
  ⟨z.root.1,z.root.2,fun i hi => ⟨(z.child i hi).1,z.follows i hi⟩⟩

theorem sTraceCheck (r : Env w) :
    S w r checkTrace ↔ LabelTrace w (r 10) (r 11) (r 12) (r 13) (r 14) (r 15) (r 16) := by
  norm_num [checkTrace,sAnd,sLoop _ _ 17 10 _ (by decide),checkStep,
    sBound _ _ 18 13 _ (by decide),sBound _ _ 19 15 _ (by decide),sOr,sRead,
    two,three,D03.em,ea,LabelTrace,(remEntry w _ _ _).le,eq_comm (a := (0 : N)),
    eq_comm (a := (1 : N))]
  grind


def four := succ three
def five := succ four
def exactCode (i : Nat) (p n d : Tm) := unpack i 30
  (.conj (.equal (v 30) p) (.conj (.equal (v 31) n) (.equal (succ (v 32)) d)))

def checkEdges (T : Nat) :=
  let a := v 18
  let d := v 19
  let gapPair := Formula.conj (exactCode 1 (add (mul three a) one) zero (mul three d))
    (exactCode 2 (add (mul three a) two) zero (mul three d))
  let missing := Formula.conj (RMTrees.canonical (v 10) (v 11) (v 12))
    (Formula.mem (RMTrees.recordCode (v 10) (v 11) (v 12)) T).neg
  let extra := Formula.conj (exactCode 1 (mul four a) one (mul four d))
    (exactCode 2 (add (mul four a) five) zero (mul four d))
  boundedEx false 18 (v 13) (boundedEx false 19 (v 15)
    (.conj (read (v 13) (v 14) (v 10) a) (.conj (read (v 15) (v 16) (v 10) d)
      (.disj gapPair (.conj missing extra)))))

def Edges (T : Nat) (l b c a d j k : N) :=
  (valF w true j = edge w a d 3 1 ∧ valF w true k = edge w a d 3 2) ∨
  ((Canonical w l b c ∧ ¬ Mem w T (rc w l b c)) ∧
    valF w true j = extraL w a d ∧ valF w true k = extraR w a d)

theorem fExt (x y : F N) : x = y ↔ x.p = y.p ∧ x.n = y.n ∧ x.d = y.d := by
  cases x; cases y; simp

theorem sEdges (r : Env w) (T : Nat) :
    S w r (checkEdges T) ↔ Edges w T (r 10) (r 11) (r 12)
      (entry w (r 13) (r 14) (r 10)) (entry w (r 15) (r 16) (r 10)) (r 1) (r 2) := by
  norm_num [checkEdges,sBound _ _ 18 13 _ (by decide),sBound _ _ 19 15 _ (by decide),
    sAnd,sOr,sNeg,sMem,sRead,sCanonical,exactCode,sUnpack _ _ 1 30 _ (by decide),
    sUnpack _ _ 2 30 _ (by decide),sEq,ea,D03.em,ep,RMTrees.recordCode,rc,
    two,three,four,five,Edges,fExt,edge,extraL,extraR,valF,digit,(remEntry w _ _ _).le]

def certified (T : Nat) :=
  boundedEx false 10 (v 0) (boundedEx false 11 (v 0) (boundedEx false 12 (v 0)
  (boundedEx false 13 (v 0) (boundedEx false 14 (v 0) (boundedEx false 15 (v 0)
  (boundedEx false 16 (v 0) (.conj checkTrace (checkEdges T))))))))

def Certified (T : Nat) (i j k : N) :=
  ∃ l, l ≤ i ∧ ∃ b, b ≤ i ∧ ∃ c, c ≤ i ∧ ∃ u, u ≤ i ∧ ∃ t, t ≤ i ∧
  ∃ f, f ≤ i ∧ ∃ g, g ≤ i ∧ LabelTrace w l b c u t f g ∧
    Edges w T l b c (entry w u t l) (entry w f g l) j k

theorem sCertified (r : Env w) (T : Nat) :
    S w r (certified T) ↔ Certified w T (r 0) (r 1) (r 2) := by
  simp [certified,sBound _ _ 10 0 _ (by decide),sBound _ _ 11 0 _ (by decide),
    sBound _ _ 12 0 _ (by decide),sBound _ _ 13 0 _ (by decide),
    sBound _ _ 14 0 _ (by decide),sBound _ _ 15 0 _ (by decide),
    sBound _ _ 16 0 _ (by decide),sAnd,sTraceCheck,sEdges,Certified]


def ticket (T : Nat) :=
  boundedEx false 3 (v 0) (.conj (.equal (v 0) (pair (v 3) (pair (v 1) (v 2)))) (certified T))

def Ticket (T : Nat) (i j k : N) := (∃ a, i = pairN w a (pairN w j k)) ∧ Certified w T i j k

theorem sTicket (r : Env w) (T) :
    S w r (ticket T) ↔ Ticket w T (r 0) (r 1) (r 2) := by
  simp [ticket,sBound _ _ 3 0 _ (by decide),sAnd,sEq,ep,sCertified,Ticket]
  constructor
  · rintro ⟨a,_,e,g⟩; exact ⟨⟨a,e⟩,g⟩
  · rintro ⟨⟨a,e⟩,g⟩
    exact ⟨a,by rw [e]; exact (pBound ..).1,e,g⟩

def validIndex (T : Nat) := boundedEx false 1 (v 0) (boundedEx false 2 (v 0) (ticket T))

/-- If the bounded certificate fails, repeat the empty string's gap. -/
def output (T : Nat) (left : Bool) :=
  Formula.disj
    (boundedEx false 1 (v 0) (boundedEx false 2 (v 0)
      (.conj (ticket T) (.equal (v 6) (if left then v 1 else v 2)))))
    (.conj (validIndex T).neg (exactCode 6 (if left then one else two) zero three))

def listed (T : Nat) (left : Bool) :=
  boundedEx false 0 (v 9) (boundedEx false 6 (v 9)
    (.conj (.equal (v 9) (pair (v 0) (v 6))) (output T left)))

def lists (T l u : Nat) := Formula.conj
  (.all 9 (.iff (.mem (v 9) l) (listed T true)))
  (.all 9 (.iff (.mem (v 9) u) (listed T false)))

theorem traceD : Delta0 checkTrace := by
  refine dc (readD ..) (dc (readD ..) (dl (by decide) ?_))
  exact .ex false _ _ (by decide) (.ex false _ _ (by decide)
    (dc (readD ..) (dc (readD ..) (dc (readD ..)
      (.imp (.neg (dc (readD ..) (readD ..))) (dc (readD ..) (readD ..)))))))

theorem codeD {i : Nat} (hi : i < 30) (a b d) : Delta0 (exactCode i a b d) :=
  unpackD hi (dc (.equal ..) (dc (.equal ..) (.equal ..)))

theorem ticketD (T) : Delta0 (ticket T) := by
  have ca : Delta0 (RMTrees.canonical (v 10) (v 11) (v 12)) :=
    .all false _ _ (by decide) (.all false _ _ (by decide)
      (.imp (agreesD ..) (.cmp false ..)))
  have e : Delta0 (checkEdges T) :=
    .ex false _ _ (by decide) (.ex false _ _ (by decide)
      (dc (readD ..) (dc (readD ..)
        (.imp (.neg (dc (codeD (by decide) _ _ _) (codeD (by decide) _ _ _)))
         (dc (dc ca (.neg (.mem ..))) (dc (codeD (by decide) _ _ _) (codeD (by decide) _ _ _)))))))
  refine .ex false _ _ (by decide) (dc (.equal ..) ?_)
  unfold certified
  iterate 7 refine .ex false _ _ (by decide) ?_
  exact dc traceD e

theorem listedD (T left) : Delta0 (listed T left) :=
  .ex false _ _ (by decide) (.ex false _ _ (by decide)
    (dc (.equal ..) (.imp
      (.neg (.ex false _ _ (by decide) (.ex false _ _ (by decide) (dc (ticketD T) (.equal ..)))))
      (dc (.neg (.ex false _ _ (by decide) (.ex false _ _ (by decide) (ticketD T))))
        (codeD (by decide) _ _ _)))))


def Output (T : Nat) (left : Bool) (i z : N) :=
  (∃ j k, Ticket w T i j k ∧ z = if left then j else k) ∨
  ((¬ ∃ j k, Ticket w T i j k) ∧ valF w true z = edge w 0 1 3 (if left then 1 else 2))

theorem ticketBounds {T i j k} (t : Ticket w T i j k) : j ≤ i ∧ k ≤ i := by
  obtain ⟨a,e⟩ := t.1
  rw [e]
  exact rcBounds w a j k

theorem sOutput (r : Env w) (T left) :
    S w r (output T left) ↔ Output w T left (r 0) (r 6) := by
  have e (f : N → N → Prop) :
      (∃ j, j ≤ r 0 ∧ ∃ k, k ≤ r 0 ∧ Ticket w T (r 0) j k ∧ f j k) ↔
      (∃ j k, Ticket w T (r 0) j k ∧ f j k) :=
    ⟨fun ⟨j,_,k,_,t,g⟩ => ⟨j,k,t,g⟩,fun ⟨j,k,t,g⟩ =>
      ⟨j,(ticketBounds w t).1,k,(ticketBounds w t).2,t,g⟩⟩
  have vld : S w r (validIndex T) ↔ ∃ j k, Ticket w T (r 0) j k := by
    simpa [validIndex,sBound _ _ 1 0 _ (by decide),sBound _ _ 2 0 _ (by decide),
      sTicket] using (e (fun _ _ => True))
  cases left <;>
    norm_num [output,sOr,sAnd,sNeg,vld,sBound _ _ 1 0 _ (by decide),
      sBound _ _ 2 0 _ (by decide),sTicket,sEq,exactCode,sUnpack _ _ 6 30 _ (by decide),
      two,three,Output,edge,fExt,valF,digit,e]
  apply or_congr_left'
  intro _
  exact ⟨fun ⟨j,_,_,t⟩ => ⟨j,t⟩,fun ⟨j,t⟩ => ⟨j,(ticketBounds w t).1,(ticketBounds w t).2,t⟩⟩

theorem sListed (r : Env w) (T left) : S w r (listed T left) ↔
    ∃ i z, r 9 = pairN w i z ∧ Output w T left i z := by
  simp [listed,sBound _ _ 0 9 _ (by decide),sBound _ _ 6 9 _ (by decide),sAnd,sEq,ep,sOutput]
  constructor
  · rintro ⟨i,_,z,_,e,g⟩; exact ⟨i,z,e,g⟩
  · rintro ⟨i,z,e,g⟩
    rw [e]
    exact ⟨i,(pBound ..).1,z,(pBound ..).2,rfl,g⟩

def Listing (T l u : Nat) := ∀ i z,
    (G w l i z ↔ Output w T true i z) ∧ (G w u i z ↔ Output w T false i z)

theorem listingOf (r : Env w) (T l u) (h : S w r (lists T l u)) :
    Listing w T l u := by
  have eq (x left) (e : S w r (.all 9 (.iff (.mem (v 9) x) (listed T left)))) (i z : N) :
      G w x i z ↔ Output w T left i z := by
    have f := (sAll ..).mp e (pairN w i z)
    rw [sIff,sMemGraph,sListed,update_self] at f
    rw [f]
    constructor
    · rintro ⟨a,b,g,m⟩
      obtain ⟨rfl,rfl⟩ := pInj w g
      exact m
    · exact fun m => ⟨i,z,rfl,m⟩
  exact fun i z => ⟨eq l true ((sAnd ..).mp h).1 i z,eq u false ((sAnd ..).mp h).2 i z⟩


theorem codeFor (x : F N) (h : 0 < x.d) : ∃ j, valF w true j = x := by
  obtain ⟨c,e⟩ := w.diff (w.oneLe h)
  refine ⟨P w (P w x.p x.n) c,?_⟩
  simp [valF,digit,add_comm c 1,e]

theorem codeInj {j k} (h : valF w true j = valF w true k) : j = k := by
  simp [valF,digit] at h
  calc
    j = P w (P w (L w (L w j)) (H w (L w j))) (H w j) :=
      (splitP w j).trans (congrArg (fun t => P w t (H w j)) (splitP w (L w j)))
    _ = k := by rw [h.1,h.2.1,h.2.2,← splitP,← splitP]

theorem outTot (T : Nat) (left : Bool) (i : N) : Tot w (Output w T left i) := by
  by_cases vld : ∃ j k, Ticket w T i j k
  · obtain ⟨j,k,h⟩ := vld
    have eq (z) (g : Output w T left i z) : z = if left then j else k := by
      rcases g with ⟨a,b,t,e⟩|⟨f,_⟩
      · obtain ⟨_,p⟩ := h.1
        obtain ⟨_,q⟩ := t.1
        obtain ⟨rfl,rfl⟩ := pInj w (pInj w (p.symm.trans q)).2
        exact e
      · exact (f ⟨j,k,h⟩).elim
    exact ⟨⟨_,.inl ⟨j,k,h,rfl⟩⟩,fun x a y b => (eq y b).trans (eq x a).symm⟩
  · obtain ⟨z,e⟩ := codeFor w (edge w 0 1 3 (if left then 1 else 2)) (by norm_num [edge])
    have eq (a) (g : Output w T left i a) : a = z := by
      rcases g with ⟨j,k,h,_⟩|⟨_,h⟩
      · exact (vld ⟨j,k,h⟩).elim
      · exact codeInj w (h.trans e.symm)
    exact ⟨⟨z,.inr ⟨vld,e⟩⟩,fun x a y b => (eq y b).trans (eq x a).symm⟩

theorem listingFull {T l u} (h : Listing w T l u) : Full w l ∧ Full w u := by
  constructor
  · intro i
    simp only [Tot,Un,fun z => (h i z).1]
    exact outTot w T true i
  · intro i
    simp only [Tot,Un,fun z => (h i z).2]
    exact outTot w T false i


theorem classify {T l u i j k} (h : Listing w T l u) (a : G w l i j) (b : G w u i k) :
    Certified w T i j k ∨
    (valF w true j = edge w 0 1 3 1 ∧ valF w true k = edge w 0 1 3 2) := by
  rcases (h i j).1.mp a with ⟨p,q,t,rfl⟩|⟨f,g⟩
  · have e := ((listingFull w h).2 i).2 q ((h i q).2.mpr (.inl ⟨j,q,t,rfl⟩)) k b
    subst k
    exact .inl t.2
  · rcases (h i k).2.mp b with ⟨p,q,t,_⟩|⟨_,s⟩
    · exact (f ⟨p,q,t⟩).elim
    · exact .inr ⟨g,s⟩

theorem gapLt (a d : N) (hd : 0 < d) : Less w (edge w a d 3 1) (edge w a d 3 2) := by
  simp only [Less,C,edge,zero_mul,add_zero]
  exact mul_lt_mul_of_pos_right (add_lt_add_right (by norm_num) _) (mul_pos (by norm_num) hd)

theorem extraLt (a d : N) (hd : 0 < d) : Less w (extraL w a d) (extraR w a d) := by
  simp only [Less,C,extraL,extraR,zero_mul,one_mul,add_zero]
  exact lt_add_of_lt_of_nonneg
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by norm_num)) (mul_pos (by norm_num) hd))
    (w.nn _)

theorem properListing {T l u} (h : Listing w T l u) (r : Env w) : S w r (intervals l u) := by
  obtain ⟨f,g⟩ := listingFull w h
  rw [sIntervals]
  refine ⟨f,g,?_⟩
  intro i
  obtain ⟨j,a⟩ := (f i).1
  obtain ⟨k,b⟩ := (g i).1
  refine ⟨j,k,a,b,?_⟩
  rcases classify w h a b with
    ⟨m,_,_,_,_,_,_,_,_,_,_,_,_,_,t,e⟩|⟨p,q⟩
  · have hd := (labelOf w t).pos m le_rfl
    rcases e with ⟨p,q⟩|⟨_,p,q⟩
    · rw [p,q]; exact gapLt w _ _ hd
    · rw [p,q]; exact extraLt w _ _ hd
  · rw [p,q]; exact gapLt w _ _ zero_lt_one

theorem listedEdges {T l u m} (h : Listing w T l u) (z : Labelled w m) {j k}
    (e : Edges w T m z.bits z.stepSize (z.num m) (z.den m) j k) :
    ∃ i, G w l i j ∧ G w u i k := by
  let a := max m (max z.bits (max z.stepSize (max z.b (max z.c (max z.u z.t)))))
  let i := pairN w a (pairN w j k)
  have ha : a ≤ i := (pBound ..).1
  have t : Ticket w T i j k := by
    refine ⟨⟨a,rfl⟩,m,?_,z.bits,?_,z.stepSize,?_,z.b,?_,z.c,?_,z.u,?_,z.t,?_,labelTrace w z,e⟩
    all_goals exact le_trans (by unfold a; simp [le_max_iff]) ha
  exact ⟨i,(h i j).1.mpr (.inl ⟨j,k,t,rfl⟩),(h i k).2.mpr (.inl ⟨j,k,t,rfl⟩)⟩


theorem missesListing {T l u x m} (h : Listing w T l u) (p : PrefixClosed w T)
    (z : Labelled w m) (node : InTree w T m z.bits z.stepSize)
    (hc : Const w x (frac w (z.num m) (z.den m))) (i) (hi : i < m) :
    ¬ Inside w l u x i := by
  rintro ⟨j,k,a,b,f,g⟩
  rcases classify w h a b with
    ⟨n,hn,v',_,s,_,_,_,_,_,_,_,_,_,t,e⟩|⟨e,d⟩
  · have nm := hn.trans_lt hi
    have mss := (z.leftEndpoint hc).2.2 n nm (labelOf w t)
    rcases e with ⟨e,d⟩|⟨⟨can,absent⟩,e,d⟩
    · rw [e] at f; rw [d] at g
      exact mss.1 ⟨f,g⟩
    · rw [e] at f; rw [d] at g
      refine mss.2 ?_ ⟨f,g⟩
      intro eq
      obtain ⟨o,r,⟨ca,mem⟩,same⟩ := p _ _ _ node n nm.le
      obtain ⟨rfl,rfl⟩ := canonicalUnique w can ca
        (fun j hj => (eq j hj).symm.trans (same j hj))
      exact absent mem
  · rw [e] at f; rw [d] at g
    have no := z.ownGap ((w.nn i).trans_lt hi) (constantInCell w (z.pos m le_rfl) hc)
    unfold Cells.num Cells.den at no
    rw [z.root.1,z.root.2] at no
    exact no ⟨f,g⟩

def hyp := Formula.conj (RMTrees.infiniteTree 0) (RMTrees.binaryTree 0)
def certPoint := Formula.conj (.conj hyp (lists 0 2 3))
  (.conj (Formula.equal (v 10) (v 8))
    (.conj (RMTrees.node 0 (v 10) (v 11) (v 12))
      (.conj checkTrace (.conj (read (v 13) (v 14) (v 10) (v 30))
        (.conj (.equal (v 31) zero) (read (v 15) (v 16) (v 10) (succ (v 32))))))))

theorem certMiss : D (.imp certPoint (finiteHead 2 3 4).neg) := by
  apply refuteHead (by decide)
  intro W r h _ hc
  simp only [certPoint,hyp,sAnd,sEq,sNode,sTraceCheck,sRead,ev,ez,es] at h
  obtain ⟨⟨⟨inf,bin⟩,ls⟩,len,n,t,a,b,d⟩ := h
  let z := labelOf W t
  have e : evalF W r (raw true 30) = frac W (z.num (r 10)) (z.den (r 10)) := by
    simp [evalF,raw,a,b,d,frac,z,labelOf,Cells.num,Cells.den]
  rw [e] at hc
  rw [← len]
  exact ⟨(z.leftEndpoint hc).2.1,
    missesListing W (listingOf W _ _ _ _ ls) (treeFacts W r 0 inf bin).1 z n hc⟩


def somePoint := Formula.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16
  (.ex 30 (.ex 31 (.ex 32 certPoint)))))))))

theorem someMiss : D (.imp somePoint (finiteHead 2 3 4).neg) := by
  unfold somePoint
  iterate 10 apply existsElimD _ (by decide)
  exact certMiss

theorem pointCert (r : Env w) (h : S w r hyp) (ls : S w r (lists 0 2 3)) :
    S w r somePoint := by
  obtain ⟨inf,bin⟩ := (sAnd ..).mp h
  obtain ⟨_,every,binary⟩ := treeFacts w r 0 inf bin
  obtain ⟨b,c,n⟩ := every (r 8)
  obtain ⟨z,hb,hc⟩ := labelledExists w _ _ _ (binary _ _ _ n)
  obtain ⟨d,hd⟩ := w.diff (w.oneLe (z.pos (r 8) le_rfl))
  have hd' := (add_comm d 1).trans hd
  have tr := labelTrace w z
  rw [hb,hc] at tr
  have keep (s : Env w) : S w s (.conj hyp (lists 0 2 3)) := by
    apply (congSat w _ _ (rep w ∘ r) ?_).mpr
    · exact (sAnd ..).mpr ⟨h,ls⟩
    · intro i hi
      rw [show (Formula.conj hyp (lists 0 2 3)).fv = ∅ by decide] at hi
      simp at hi
  simp only [somePoint,sEx]
  refine ⟨r 8,b,c,z.b,z.c,z.u,z.t,z.num (r 8),0,d,?_⟩
  rw [certPoint,sAnd]
  refine ⟨keep _,?_⟩
  simp [sAnd,sEq,sNode,sTraceCheck,sRead,n,tr,hd',Cells.num]

theorem noFinite : D (.imp (.conj hyp (lists 0 2 3)) (finiteCover 2 3 4).neg) := by
  apply prove
  intro W r
  rw [sImp,sAnd,sNeg,finiteCover,sEx]
  rintro ⟨h,ls⟩ ⟨k,hk⟩
  have e := RMGraphs.sound W (update r 8 k) someMiss
  rw [sImp,sNeg] at e
  exact e (pointCert W _ ((sIdle W r (a := hyp) (by decide) k).mpr h)
    ((sIdle W r (a := lists 0 2 3) (by decide) k).mpr ls)) hk


def testBit := Formula.disj
  (.conj (chooseLeft 4) (.equal (v 42) zero))
  (.conj (test 4 (ltF (raw true 14) mid).neg) (.equal (v 42) one))

def decision := Formula.ex 40 (.ex 41 (.ex 42
  (.conj (read (v 13) (v 14) (v 17) (v 40))
    (.conj (read (v 15) (v 16) (v 17) (v 41))
      (.conj (read (v 11) (v 12) (v 17) (v 42)) testBit)))))

def guided (body : Formula) :=
  Formula.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 (.ex 16
    (.conj checkTrace (.conj (boundedAll true 17 (v 10) decision) body)))))))

def Decides (a d v' : N) :=
  (LeftTest w 4 a d ∧ v' = 0) ∨ (¬ LeftTest w 4 a d ∧ v' = 1)

def Guided {m : N} (z : Labelled w m) :=
  ∀ i, i < m → Decides w (z.num i) (z.den i) (z.bit i)

theorem atTestNeg {d : N} {t : F N → N → Prop} (h : Full w 4) :
    AtTest w 4 d (fun q p => ¬ t q p) ↔ ¬ AtTest w 4 d t := by
  have eq (u v' c y z b : N)
      (e : G w 4 (12*d) (P w (P w u v') c)) (f : G w 4 (12*d) (P w (P w y z) b)) :
      Q w u v' c = Q w y z b := by
    obtain ⟨g,rfl⟩ := D03.inject w ((h _).2 _ f _ e)
    obtain ⟨rfl,rfl⟩ := D03.inject w g
    rfl
  constructor
  · rintro ⟨p,u,v',c,e,f,m⟩ ⟨s,y,z,b,g,k,n⟩
    rw [eq _ _ _ _ _ _ e g,(powTot w _ _).2 _ k _ f] at m
    exact m n
  · intro hn
    obtain ⟨p,u,v',c,e,f,_⟩ := atTest_of_full w h d (T := fun _ _ => True) (by simp)
    exact ⟨p,u,v',c,e,f,fun m => hn ⟨p,u,v',c,e,f,m⟩⟩

theorem sDecision (r : Env w) (h : Full w 4) : S w r decision ↔
    Decides w (entry w (r 13) (r 14) (r 17)) (entry w (r 15) (r 16) (r 17))
      (entry w (r 11) (r 12) (r 17)) := by
  have neg (s : Env w) : S w s (test 4 (ltF (raw true 14) mid).neg) ↔
      ¬ LeftTest w 4 (s 40) (s 41) := by
    unfold LeftTest
    rw [← atTestNeg w h]
    apply sTest
    intros
    norm_num [sNeg,sLtF,evalF,raw,mid,cut,two,ea,D03.em,RMReals.fill,RMReals.Q,edge]
  simp [decision,sEx,sAnd,sRead,testBit,sOr,sLeft,sEq,neg,Decides,LeftTest]

theorem guidedPos {body} (d : Pos body) : Pos (guided body) := by
  have left : Pos (chooseLeft 4) :=
    samplePos _ _ (.both (.basic (.equal ..)) (.basic (.cmp true ..)))
  have right : Pos (test 4 (ltF (raw true 14) mid).neg) :=
    samplePos _ _ (.both (.basic (.equal ..)) (.basic (.neg (.cmp true ..))))
  have b : Pos testBit := .either (.both left (.basic (.equal ..))) (.both right (.basic (.equal ..)))
  have e : Pos decision := .ex _ (.ex _ (.ex _ (.both (.basic (readD ..))
      (.both (.basic (readD ..)) (.both (.basic (readD ..)) b)))))
  exact .ex _ (.ex _ (.ex _ (.ex _ (.ex _ (.ex _
    (.both (.basic traceD) (.both (.loop _ _ (by decide) e) d)))))))

def guideEnv (r : Env w) {m : N} (z : Labelled w m) :=
  update (update (update (update (update (update r 11 z.bits) 12 z.stepSize)
    13 z.b) 14 z.c) 15 z.u) 16 z.t

theorem sGuided (r : Env w) (h : Full w 4) (body) :
    S w r (guided body) ↔ ∃ z : Labelled w (r 10), Guided w z ∧ S w (guideEnv w r z) body := by
  simp only [guided,sEx,sAnd,sTraceCheck,sLoop _ _ 17 10 _ (by decide),sDecision _ _ h]
  simp
  constructor
  · rintro ⟨b,c,u,t,f,g,e,p,m⟩
    exact ⟨labelOf w e,p,m⟩
  · rintro ⟨z,p,m⟩
    exact ⟨_,_,_,_,_,_,labelTrace w z,p,m⟩


variable {w}
theorem Labelled.next {m : w.Num} (z : Labelled w m) {i} (hi : i < m) :
    z.num (i+1) = 3*z.num i + 2*z.bit i := by
  rcases z.follows i hi with ⟨a,b⟩|⟨a,b⟩ <;> rw [b] <;> unfold bit <;> rw [a] <;> ring

theorem Labelled.sameNum {m : w.Num} (z : Labelled w k) (y : Labelled w m)
    {i} (a : i ≤ k) (b : i ≤ m) (h : ∀ j, j < i → z.bit j = y.bit j) :
    z.num i = y.num i := by
  refine agreeInd w z.b z.c y.b y.c i (z.root.1.trans y.root.1.symm) ?_
  intro j hj e
  change z.num (j+1) = y.num (j+1)
  change z.num j = y.num j at e
  rw [z.next (hj.trans_le a),y.next (hj.trans_le b),e,h j hj]

theorem Labelled.sameDen {m : w.Num} (z : Labelled w k) (y : Labelled w m)
    {i} (a : i ≤ k) (b : i ≤ m) : z.den i = y.den i := by
  refine agreeInd w z.u z.t y.u y.t i (z.root.2.trans y.root.2.symm) ?_
  intro j hj e
  rw [(z.child j (hj.trans_le a)).1,(y.child j (hj.trans_le b)).1,e]

theorem guidedUnique {m} {z : Labelled w k} {y : Labelled w m}
    (f : Guided w z) (g : Guided w y) {i} (a : i < k) (b : i < m) : z.bit i = y.bit i := by
  have uniq (j) (l : j < k) (r : j < m) (e : z.num j = y.num j) : z.bit j = y.bit j := by
    have p := f j l
    rw [e,z.sameDen y l.le r.le] at p
    rcases p with ⟨s,t⟩|⟨s,t⟩ <;> rcases g j r with ⟨u,v'⟩|⟨u,v'⟩ <;> first
      | exact t.trans v'.symm
      | contradiction
  apply uniq i a b
  refine agreeInd w z.b z.c y.b y.c i (z.root.1.trans y.root.1.symm) ?_
  intro j hj e
  change z.num (j+1) = y.num (j+1)
  change z.num j = y.num j at e
  rw [z.next (hj.trans a),y.next (hj.trans b),uniq j (hj.trans a) (hj.trans b) e,e]

theorem extendGuided {z : Labelled w k} (f : Guided w z) :
    ∃ y : Labelled w (k+1), Guided w y := by
  obtain ⟨x,hx,dx⟩ : ∃ x, (x = (0 : w.Num) ∨ x = 1) ∧ Decides w (z.num k) (z.den k) x := by
    by_cases e : LeftTest w 4 (z.num k) (z.den k)
    · exact ⟨0,.inl rfl,.inl ⟨e,rfl⟩⟩
    · exact ⟨1,.inr rfl,.inr ⟨e,rfl⟩⟩
  obtain ⟨b,c,p,q⟩ := push w z.bits z.stepSize k x
  have bin : Binary w b c (k+1) := by
    intro i hi
    rcases RMGraphs.below w hi with l|rfl
    · rw [p i l]
      exact (z.follows i l).imp And.left And.left
    · rwa [q]
  obtain ⟨y,eb,ec⟩ := labelledExists w _ _ _ bin
  have same (i) (hi : i < k) : y.bit i = z.bit i := by
    unfold Labelled.bit; rw [eb,ec,p i hi]
  refine ⟨y,?_⟩
  intro i hi
  have h := RMTables.ltNext.mp hi
  rw [y.sameNum z hi.le h (fun j hj => same j (hj.trans_le h)),y.sameDen z hi.le h]
  rcases lt_or_eq_of_le h with l|rfl
  · rw [same i l]; exact f i l
  · unfold Labelled.bit
    rw [eb,ec,q]
    exact dx

variable (w)
theorem guidesExist (h : Full w 4) (n : N) : ∃ z : Labelled w n, Guided w z := by
  let r : Env w := fun _ => 0
  refine positiveInd w r 10 _ (guidedPos (.basic (.equal zero zero)))
    (fun i => ∃ z : Labelled w i, Guided w z) ?_ ?_ ?_ n
  · intro i
    rw [sGuided w _ h,update_self]
    simp [sEq]
  · obtain ⟨z,_,_⟩ := labelledExists w 0 0 0 (fun i hi => ((w.nn i).not_gt hi).elim)
    exact ⟨z,fun i hi => ((w.nn i).not_gt hi).elim⟩
  · rintro i ⟨z,g⟩
    exact extendGuided g


def route := Formula.ex 10 (.conj (.equal (v 10) (succ (v 0)))
  (guided (read (v 11) (v 12) (v 0) (v 3))))

def Route (i j : N) := ∃ z : Labelled w (i+1), Guided w z ∧ j = z.bit i

theorem routePos : Pos route := .ex _ (.both (.basic (.equal ..)) (guidedPos (.basic (readD ..))))

theorem sRoute (r : Env w) (h : Full w 4) : S w r route ↔ Route w (r 0) (r 3) := by
  simp [route,sEx,sAnd,sEq]
  rw [sGuided w _ h,update_self]
  simp [sRead,guideEnv,Route,Labelled.bit]

theorem routeTotal (h : Full w 4) (i) : Tot w (Route w i) := by
  obtain ⟨z,g⟩ := guidesExist w h (i+1)
  refine ⟨⟨_,z,g,rfl⟩,?_⟩
  rintro _ ⟨y,f,rfl⟩ _ ⟨t,e,rfl⟩
  exact guidedUnique e f (RMTables.ltNext.mpr le_rfl) (RMTables.ltNext.mpr le_rfl)

theorem routeFunction : D (.imp (fast 4) (function false route)) := by
  apply prove
  intro W r
  rw [sImp,sFast]
  intro h
  simp [function,inputs,sAll,sTotal _ _ 3 route (by decide) (by decide),sRoute _ _ h.1]
  exact routeTotal W h.1

def routeGraph (g : Nat) := Formula.all 9 (.iff (.mem (v 9) g) (code false route))

theorem routeFacts (r : Env w) (h : Full w 4) (g) (f : S w r (routeGraph g)) :
    ∀ i j, G w g i j ↔ Route w i j := by
  intro i j
  have e := (sAll ..).mp f (pairN w i j)
  rw [sIff,sMemGraph] at e
  simp [code,sEx,sAnd,sEq,ep,sRoute _ _ h] at e
  rw [e]
  constructor
  · rintro ⟨a,b,m,t⟩
    obtain ⟨rfl,rfl⟩ := pInj w m
    exact t
  · exact fun t => ⟨i,j,rfl,t⟩


def Escapes := ∀ i, ¬ Inside w 2 3 4 i

theorem noGap (ls : Listing w 0 2 3) (e : Escapes w) {m} (z : Labelled w m) (i) (hi : i ≤ m) :
    ¬ (After w 4 (edge w (z.num i) (z.den i) 3 1) ∧
       Before w 4 (edge w (z.num i) (z.den i) 3 2)) := by
  let y : Labelled w i := ⟨⟨z.b,z.c,z.u,z.t,z.root,fun j hj => z.pos j (hj.trans hi),
    fun j hj => z.child j (hj.trans_le hi)⟩,z.bits,z.stepSize,fun j hj => z.follows j (hj.trans_le hi)⟩
  have hd : 0 < 3*z.den i := mul_pos (by norm_num) (z.pos i hi)
  obtain ⟨j,a⟩ := codeFor w (edge w (z.num i) (z.den i) 3 1) hd
  obtain ⟨k,b⟩ := codeFor w (edge w (z.num i) (z.den i) 3 2) hd
  obtain ⟨n,p,q⟩ := listedEdges w ls y (j := j) (k := k) (.inl ⟨a,b⟩)
  rw [← a,← b]
  exact fun h => e n ⟨j,k,p,q,h⟩

theorem guidedStays (ls : Listing w 0 2 3) (e : Escapes w) (full : Full w 4)
    (pt : ¬ outside w 4 0 1) {m} {z : Labelled w m} (g : Guided w z) :
    ¬ outside w 4 (z.num m) (z.den m) := by
  refine confinement w full m z.b z.c z.u z.t ?_ ?_
  · rwa [z.root.1,z.root.2]
  intro i hi
  refine ⟨noGap w ls e z i hi.le,(z.child i hi).1,?_⟩
  have f := g i hi
  unfold Decides Labelled.bit Cells.num Cells.den at f
  rw [show entry w z.b z.c (i+1) = 3*entry w z.b z.c i + 2*entry w z.bits z.stepSize i
    from z.next hi]
  rcases f with ⟨l,b⟩|⟨l,b⟩ <;> simp [b,l]

theorem guidedPrefix (ls : Listing w 0 2 3) (e : Escapes w) (full : Full w 4)
    (pt : ¬ outside w 4 0 1) {m} {z : Labelled w m} (g : Guided w z) :
    ∃ b c, InTree w 0 m b c ∧ SameBits w m z.bits z.stepSize b c := by
  obtain ⟨b,c,h,ca⟩ := canonicalExists w m z.bits z.stepSize
  let y : Labelled w m := ⟨z.toCells,b,c,fun i hi => by
    rw [← h i hi]; exact z.follows i hi⟩
  refine ⟨b,c,⟨ca,?_⟩,h⟩
  by_contra bad
  have hd : 0 < 4*z.den m := mul_pos (by norm_num) (z.pos m le_rfl)
  obtain ⟨j,a⟩ := codeFor w (extraL w (z.num m) (z.den m)) hd
  obtain ⟨k,d⟩ := codeFor w (extraR w (z.num m) (z.den m)) hd
  obtain ⟨n,p,q⟩ := listedEdges w ls y (j := j) (k := k) (.inr ⟨⟨ca,bad⟩,a,d⟩)
  apply e n
  refine ⟨j,k,p,q,?_⟩
  rw [a,d]
  exact coversCell w full (z.pos m le_rfl) (guidedStays w ls e full pt g)

theorem pathOfRoute (r : Env w) (ls : Listing w 0 2 3) (e : Escapes w)
    (full : Full w 4) (pt : ¬ outside w 4 0 1) (g) (f : S w r (routeGraph g)) :
    S w r (RMTrees.path 0 g) := by
  have eq := routeFacts w r full g f
  rw [RMTrees.path,sAnd,sTotalGraph]
  constructor
  · intro i; simp only [Tot,Un,eq]; exact routeTotal w full i
  simp [sAll,sEx,sAnd,sNode,sLoop _ _ 3 0 _ (by decide),sBA,sImp,sRead,sGraphAt,eq]
  intro m
  obtain ⟨z,h⟩ := guidesExist w full m
  obtain ⟨b,c,n,s⟩ := guidedPrefix w ls e full pt h
  refine ⟨b,c,n,?_⟩
  intro i hi
  obtain ⟨y,t⟩ := guidesExist w full (i+1)
  have l : entry w b c i = y.bit i :=
    (s i hi).symm.trans (guidedUnique h t hi (RMTables.ltNext.mpr le_rfl))
  rintro _ _ rfl; exact ⟨y,t,l⟩


open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

theorem instAll (i : Nat) (a : Formula) (x y) :
    (Formula.all i a).instSet x y = Formula.all i (a.instSet x y) := by
  simp [Formula.instSet,Formula.subst,Formula.binder]

theorem instFixed (a : Formula) (ha : Formula.IsArithmetic a) (x y : Nat)
    (h : x ∉ a.fs) : a.instSet x y = a := by
  induction a with
  | all i a ih => rw [instAll,ih ha h]
  | allSet => contradiction
  | imp a b i j =>
    simp only [Formula.fs,Finset.mem_union,not_or] at h
    exact congrArg₂ Formula.imp (i ha.1 h.1) (j ha.2 h.2)
  | neg a i => exact congrArg Formula.neg (i ha h)
  | equal => simp [Formula.instSet,Formula.subst,tid]
  | mem t u =>
    have e : u ≠ x := by simpa [Formula.fs,ne_comm] using h
    simp [Formula.instSet,Formula.subst,tid,e]
  | setEq u v' =>
    simp [Formula.fs] at h
    simp [Formula.instSet,Formula.subst,Ne.symm h.1,Ne.symm h.2]

def arithTest : Formula → Bool
  | .neg a | .all _ a => arithTest a
  | .imp a b => arithTest a && arithTest b
  | .allSet .. => false
  | _ => true

theorem arithOf (a : Formula) : arithTest a = true → Formula.IsArithmetic a := by
  induction a <;> simp_all [arithTest,Formula.IsArithmetic] <;> tauto

theorem pathInst (g : Nat) : (RMTrees.path 0 1).instSet 1 g = RMTrees.path 0 g := by
  have imp (a b : Formula) : (Formula.imp a b).instSet 1 g =
      .imp (a.instSet 1 g) (b.instSet 1 g) := rfl
  have neg (a : Formula) : a.neg.instSet 1 g = (a.instSet 1 g).neg := rfl
  have mem (a b) : (graphAt 1 a b).instSet 1 g = graphAt g a b := by
    simp [graphAt,pairMem,Formula.instSet,Formula.subst,tid]
  have fixed (a : Formula) (ha : Formula.IsArithmetic a) (h : 1 ∉ a.fs) :
      a.instSet 1 g = a := instFixed a ha _ _ h
  simp only [RMTrees.path,RMTrees.totalGraph,functionOn,Formula.conj,Formula.ex,boundedAll,
    imp,neg,instAll,mem]

  repeat' first
    | rfl
    | exact fixed _ (arithOf _ (by decide)) (by decide)
    | apply congrArg₂ Formula.imp
    | apply congrArg Formula.neg
    | apply congrArg (Formula.all _)

theorem pathIntro (g : Nat) :
    D (.imp (RMTrees.path 0 g) (.exSet 1 (RMTrees.path 0 1))) := by
  have h : D (.imp (.allSet 1 (RMTrees.path 0 1).neg) (RMTrees.path 0 g).neg) := by
    refine ⟨.instSet 1 _ g _ ?_⟩
    change ((RMTrees.path 0 1).instSet 1 g).neg.Alpha _
    rw [pathInst]
    rfl
  apply prove
  intro W r
  have e := RMGraphs.sound W r h
  simp only [Formula.exSet,sImp,sNeg] at e ⊢
  exact fun g l => e l g


def escaped := Formula.conj (lists 0 2 3)
  (.conj (point 4) (Formula.ex 0 (inside 2 3 4)).neg)

theorem pathFromGraph (g : Nat) :
    D (.imp (routeGraph g) (.imp escaped (.exSet 1 (RMTrees.path 0 1)))) := by
  apply prove
  intro W r
  have a := RMGraphs.sound W r (pathIntro g)
  rw [sImp] at a
  simp only [sImp,escaped,sAnd,sPoint,sNeg,sEx,sInside,update_self]
  rintro f ⟨ls,⟨⟨h,_⟩,pt⟩,e⟩
  exact a (pathOfRoute W r (listingOf W r _ _ _ ls) (fun i b => e ⟨i,b⟩) h pt g f)


theorem escapePath : D (.imp escaped (.exSet 1 (RMTrees.path 0 1))) := by
  let b := Formula.imp escaped (.exSet 1 (RMTrees.path 0 1))
  obtain ⟨_,_,p,q,_,hp,hq,_,_,_,dp,c,_⟩ :=
    makeGraph routePos (by decide) (by decide) routeFunction
  let g := fresh (p.fs ∪ q.fs ∪ b.fs)
  have h : g ∉ p.fs ∪ q.fs ∪ b.fs := fun e => lt_irrefl _ (freshGt _ _ e)
  simp only [Finset.mem_union,not_or] at h
  have mem : deltaInstance 9 g p q ∈ RCA0 := Or.inr ⟨_,_,_,_,hp,hq,h.1.1,h.1.2,rfl⟩
  let a := Formula.all 9 (.iff (.mem (v 9) g) p)
  have graph : D (.imp (fast 4) (.exSet g a)) :=
    applyD (liftD _ (RMLogic.specializeClosure ⟨.premise _ mem⟩)) c
  have conv : D (.imp a (routeGraph g)) := by
    apply prove
    intro W r
    simp only [a,routeGraph,sImp,sAll,sIff,normS _ _ dp]
    exact id
  have elim : D (.imp (.exSet g a) b) :=
    existsSetElim h.2 (composeD (pathFromGraph g) conv)
  apply prove
  intro W r
  have f := RMGraphs.sound W r (composeD elim graph)
  unfold b at f
  rw [sImp,sImp] at f
  rw [sImp]
  intro e
  have h' := e
  simp only [escaped,point,sAnd] at h'
  exact f h'.2.1.1 e

def noPath := (Formula.exSet 1 (RMTrees.path 0 1)).neg

theorem coverage : D (.imp (.conj noPath (lists 0 2 3)) (covers 2 3 4)) := by
  have h : D (.imp (.conj noPath (lists 0 2 3))
      (.imp (point 4) (.ex 0 (inside 2 3 4)))) := by
    apply prove
    intro W r
    have e := RMGraphs.sound W r escapePath
    simp only [escaped,noPath,sImp,sAnd,sNeg] at e ⊢
    exact fun ⟨n,l⟩ p => Classical.byContradiction fun m => n (e ⟨l,p,m⟩)
  exact ⟨.mp (.distSet 4 _ _ (by decide)) (.genSet 4 h.some)⟩

def goodListing := Formula.conj (intervals 2 3)
  (.conj (covers 2 3 4) (finiteCover 2 3 4).neg)
def counter := Formula.exSet 2 (.exSet 3 goodListing)
def premise := Formula.conj hyp noPath

theorem fromLists : D (.imp (lists 0 2 3) (.imp premise counter)) := by
  have introD : D (.imp goodListing counter) :=
    composeD (existsSetIntro 2 _) (existsSetIntro 3 _)
  apply prove
  intro W r
  have i := RMGraphs.sound W r introD
  have a := RMGraphs.sound W r coverage
  have b := RMGraphs.sound W r noFinite
  simp only [sImp,goodListing,premise,sAnd] at i a b ⊢
  exact fun l ⟨h,n⟩ =>
    i ⟨properListing W (listingOf W r _ _ _ l) r,a ⟨n,l⟩,b ⟨h,l⟩⟩


def side (g : Nat) (left : Bool) :=
  Formula.all 9 (.iff (.mem (v 9) g) (listed 0 left))

theorem sideExists (g : Nat) (left : Bool) (hg : g = 2 ∨ g = 3) :
    D (.exSet g (side g left)) := by
  have h : g ∉ (listed 0 left).fs := by
    rcases hg with rfl|rfl <;> cases left <;> decide
  have d := listedD 0 left
  have mem : deltaInstance 9 g (listed 0 left) (listed 0 left).neg ∈ RCA0 :=
    Or.inr ⟨9,g,_,_,sd d,sd (.neg d),h,h,rfl⟩
  refine mp (RMLogic.specializeClosure ⟨.premise _ mem⟩) (prove _ ?_)
  intro W r
  simp [sAll,sIff,sNeg]

theorem reversal : Expected.reversal := by
  have d : D (.imp (side 3 false) (.imp (side 2 true) (.imp premise counter))) :=
    flipD (curryD fromLists)
  have e : D (.imp (side 2 true) (.imp premise counter)) :=
    mp (existsSetElim (by decide) d) (sideExists 3 false (.inr rfl))
  exact mp (existsSetElim (by decide) e) (sideExists 2 true (.inl rfl))

end
end PC2D1.FND05.RMCantorCover

