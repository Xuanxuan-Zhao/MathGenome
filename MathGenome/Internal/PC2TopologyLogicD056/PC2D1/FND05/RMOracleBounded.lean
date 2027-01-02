import Mathlib.Logic.Godel.GodelBetaFunction
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMOracleBounded
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Oracle

namespace PC2D1.FND05.RMOracleBounded
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function
open D03 hiding unchanged
open Arithmetic (zero succ add mul numeral)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem bindP (xs) {a} (p : Pos a) : Pos (bind xs a) := by
  induction xs with
  | nil => exact p
  | cons x xs ih => exact .ex x ih

theorem incP (r i c) : Pos (incCode r i c) :=
  .ex _ (.both (.basic (.equal ..)) (.basic (.equal ..)))
theorem branchP (q r i j c) : Pos (branchCode q r i j c) :=
  .ex _ (.ex _ (.both (.basic (.equal ..)) (.both (.basic (.equal ..)) (.basic (.equal ..)))))
theorem regP (t i x) : Pos (reg t i x) := .basic (readD ..)
theorem frameP : Pos frame :=
  .loop _ _ (by decide) (.either (.basic (.equal ..)) (.ex _ (.both (regP ..) (regP ..))))
theorem actionP (u) : Pos (action u) :=
  .either (.both (incP ..) (.basic (.equal ..)))
    (.either (.both (branchP ..) (.either (.both (.basic (.equal ..)) (.basic (.equal ..)))
      (.both (.basic (.equal ..)) (.both (.basic (.equal ..)) (.basic (.equal ..))))))
    (.both (branchP ..) (.both (.basic (.equal ..))
      (.either (.both (.basic (.mem ..)) (.basic (.equal ..)))
        (.both (.basic (.neg (.mem ..))) (.basic (.equal ..)))))))
theorem fetchP (t c) {a} (p : Pos a) : Pos (fetch t c a) :=
  .ex _ (.both (.basic (readD ..)) (.both (.basic (.cmp true ..)) (.both (.basic (readD ..)) p)))
theorem transitionP (u) : Pos (transition u) :=
  bindP _ (fetchP _ _ (.both (.basic (readD ..)) (.both (.basic (.cmp true ..))
    (.both (regP ..) (.both (regP ..) (.both frameP (actionP u)))))))
theorem traceP (u) {a} (p : Pos a) : Pos (trace u a) :=
  bindP _ (.both (.basic (.equal ..)) (.both (packP ..) (.both (.basic (.cmp true ..))
    (.both (.basic (readD ..)) (.both p (.both (.loop _ _ (by decide) (transitionP u))
      (fetchP _ _ (regP ..))))))))
theorem clearP (k) : Pos (clearFrom k) :=
  .loop _ _ (by decide) (.either (.basic (.cmp true ..)) (regP ..))
theorem testP (u k) : Pos (test u k) := by
  have h : Pos (load k) := by
    induction k with
    | zero => exact .basic (.equal ..)
    | succ k ih => exact .both ih (regP ..)
  exact traceP _ (.both (.basic (.cmp false ..)) (.both h (clearP _)))
theorem transcripts : Expected.transcripts := by
  intro u
  have p : Pos (result u) := traceP _ (.both (regP ..) (clearP _))
  exact ⟨p, normal _ p, normal _ (.ex _ p),
    normal _ (.both p (.either (.basic (.equal ..)) (.basic (.equal ..))))⟩

theorem movedP : Pos moved :=
  bindP _ (.both (.basic (readD ..)) (.either (.both (.basic (.equal ..)) (.basic (.equal ..)))
    (.either (.both (incP ..) (incP ..)) (.either (.both (branchP ..) (branchP ..))
      (.both (branchP ..) (branchP ..))))))
theorem relocateP : Pos relocate :=
  bindP _ (.both (packP ..) (rebuildP movedP))
theorem constantsP (r) : Pos (constants r) :=
  .ex _ (.both (.basic (.equal ..)) (rebuildP (incP ..)))

variable (w : World)
local notation "N" => w.Num
def dbl (x : N) := x+x
def inc (r i : N) := dbl w (dbl w (P w r i)+1)
def br (q : Bool) (r i j : N) :=
  let x := P w r (P w i j)
  if q then dbl w x+1 else dbl w (dbl w x+1+1)
def cv (r : Nat) (a i : N) := inc w (r:N) (a+i+1)

theorem enumE (ρ : Env w) (r : Nat) : E w ρ (numeral r) = (r:N) := by
  induction r <;> simp [numeral, *]

theorem sConstEntry (ρ : Env w) (r : Nat) :
    S w ρ (incCode (numeral r) (succ (add (v 7) (v 14))) (v 15)) ↔
    ρ 15 = cv w r (ρ 7) (ρ 14) := by
  simp [incCode,sEx,sAnd,sTri,sEq,ea,enumE,twiceT,cv,inc,dbl]

theorem sConstants (ρ : Env w) (r : Nat) :
    S w ρ (constants r) ↔ Build w (fun i y => y = cv w r (ρ 7) i) (ρ 0) (ρ 3) := by
  simp [constants,rebuild,tab,sLoop _ _ 14 11 _ (by decide),sEx,sAnd,sEq,sRead,sConstEntry,
    sPack _ _ _ 11 12 13 3 (by decide) (by decide) (by decide) (by decide),Build]

theorem constTot (ρ : Env w) (r : Nat) :
    Tot w (fun y => Build w (fun i z => z = cv w r (ρ 7) i) (ρ 0) y) := by
  constructor
  · obtain ⟨b,d,h⟩ := tabulate w ρ (incP (numeral r) (succ (add (v 7) (v 14))) (v 15))
      (fun i z => z = cv w r (ρ 7) i) (by intros; simp [sConstEntry]) (fun i => ⟨_,rfl⟩) (ρ 0)
    obtain ⟨y,k⟩ := encode w false (ρ 0) b d
    exact ⟨y,b,d,h,k⟩
  rintro y ⟨b,d,h,k⟩ z ⟨B,D,g,m⟩
  exact (eqPack w m k).mpr fun i hi => (g i hi).trans (h i hi).symm

theorem numFV (r : Nat) : (numeral (P := []) r).varFinset = ∅ := by
  induction r <;> simp [numeral,succ,zero,FirstOrder.Language.Term.varFinset, *]

theorem fvAdd (a b : Tm) : (add a b).varFinset = a.varFinset ∪ b.varFinset := by
  ext i
  simp [add,FirstOrder.Language.Term.varFinset,Fin.exists_fin_two]
theorem fvMul (a b : Tm) : (mul a b).varFinset = a.varFinset ∪ b.varFinset := by
  ext i
  simp [mul,FirstOrder.Language.Term.varFinset,Fin.exists_fin_two]
theorem fvSucc (a : Tm) : (succ a).varFinset = a.varFinset := by
  simp [succ,FirstOrder.Language.Term.varFinset]

theorem constGraph (r : Nat) : computed true (constants r) := by
  have e : (constants r).fv = (constants 0).fv := by
    simp only [constants,rebuild,tab,incCode,tri,twiceT,Formula.ex,Formula.conj,Formula.fv,
      boundedAll,fvAdd,fvMul,fvSucc,numFV]
  refine binaryGraph (constantsP r) (by rw [e]; decide) (by rw [e]; decide) ?_
  intro W ρ
  simpa [Tot,Un,sConstants] using constTot W ρ r

theorem parity (x : N) : ∃ a, x = dbl w a ∨ x = dbl w a+1 := by
  obtain ⟨r,a,e,h⟩ := w.divRem x (1+1) (by positivity)
  rw [mul_add,mul_one] at e
  refine ⟨a,?_⟩
  rcases below w h with l|rfl
  · have z := le_antisymm (le_of_not_gt fun k => l.not_ge (w.oneLe k)) (w.nn r)
    exact .inl (by simpa [z,dbl] using e)
  · exact .inr e

theorem evenOdd (x y : N) : dbl w x ≠ dbl w y+1 := by
  rcases le_or_gt x y with h|h
  · exact ((add_le_add h h).trans_lt ((w.discrete _ _).mp le_rfl)).ne
  have k := (w.discrete ..).mpr h
  exact ((show y+y+1 < x+x by
    rw [add_assoc]
    exact add_lt_add_of_lt_of_le h k)).ne'

theorem dblInj {x y : N} (h : dbl w x = dbl w y) : x = y := (twiceInj w).mp h
theorem positiveD (x : N) : dbl w (x+1) ≠ 0 := by
  intro h
  exact (show x < x+1 from (w.discrete ..).mp le_rfl).not_ge
    ((dblInj w (y := 0) (by simpa [dbl] using h)).le.trans (w.nn x))

def Moves (a x y : N) := ∃ r i j : N,
  (x = 0 ∧ y = 0) ∨
  (x = inc w r i ∧ y = inc w r (a+i)) ∨
  (x = br w false r i j ∧ y = br w false r (a+i) (a+j)) ∨
  (x = br w true r i j ∧ y = br w true r (a+i) (a+j))

theorem moveExists (a x : N) : ∃ y, Moves w a x y := by
  obtain ⟨b,h|h⟩ := parity w x
  · rcases splitN w b with z|⟨c,z⟩
    · exact ⟨0,0,0,0,.inl ⟨by simp [h,z,dbl],rfl⟩⟩
    obtain ⟨t,u|u⟩ := parity w c
    · obtain ⟨r,i,e⟩ := ontoP w t
      exact ⟨_,r,i,0,.inr (.inl ⟨by rw [h,z,u,e]; rfl,rfl⟩)⟩
    · obtain ⟨r,p,e⟩ := ontoP w t
      obtain ⟨i,j,f⟩ := ontoP w p
      exact ⟨_,r,i,j,.inr (.inr (.inl ⟨by rw [h,z,u,e,f]; rfl,rfl⟩))⟩
  · obtain ⟨r,p,e⟩ := ontoP w b
    obtain ⟨i,j,f⟩ := ontoP w p
    exact ⟨_,r,i,j,.inr (.inr (.inr ⟨by rw [h,e,f]; rfl,rfl⟩))⟩

theorem moveUnique (a x : N) : Un w (Moves w a x) := by
  have pd (i j k l : N) : P w i j = P w k l ↔ i = k ∧ j = l :=
    ⟨inject w,by rintro ⟨rfl,rfl⟩; rfl⟩
  have dd (i j : N) : dbl w i = dbl w j ↔ i = j := twiceInj w
  have nz (i : N) : dbl w i + 1 ≠ 0 :=
    ((w.nn _).trans_lt ((w.discrete ..).mp le_rfl)).ne'
  have mix (i j : N) : dbl w j + 1 ≠ dbl w i := (evenOdd w i j).symm
  rintro y ⟨r,i,j,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ z
    ⟨s,k,l,⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩⟩
  all_goals
    simp [inc,br,positiveD,nz,Ne.symm (nz _),Ne.symm (positiveD w _),
      evenOdd,mix,dd,pd] at e
  all_goals simp_all [inc,br]

theorem sMoved (ρ : Env w) :
    S w ρ moved ↔ Moves w (ρ 7) (entry w (ρ 1) (ρ 2) (ρ 14)) (ρ 15) := by
  simp [moved,bind,relocateBranch,incCode,branchCode,twiceT,sEx,sAnd,sRead,sOr,sEq,
    sTri,ea,Moves,inc,br,dbl]

theorem sRelocate (ρ : Env w) :
    S w ρ relocate ↔ ∃ l b d, Pack w false l b d (ρ 0) ∧
      Build w (fun i => Moves w (ρ 7) (entry w b d i)) l (ρ 3) := by
  simp [relocate,bind,rebuild,tab,sLoop _ _ 14 11 _ (by decide),sEx,sAnd,sRead,sMoved,
    sPack _ _ _ 11 12 13 3 (by decide) (by decide) (by decide) (by decide),
    sPack _ _ _ 11 1 2 0 (by decide) (by decide) (by decide) (by decide),Build]

theorem relocationGraph : computed true relocate := by
  refine binaryGraph relocateP (by decide) (by decide) ?_
  intro W ρ
  simp only [Tot,Un,sRelocate,update_of_ne (show 0 ≠ (3:Nat) by decide),
    update_of_ne (show 7 ≠ (3:Nat) by decide),update_self]
  constructor
  · obtain ⟨l,b,d,_,h⟩ := decode W (ρ 0)
    obtain ⟨B,Q,g⟩ := tabulate W (update (update ρ 1 b) 2 d) movedP
      (fun i => Moves W (ρ 7) (entry W b d i)) (by intros; simp [sMoved])
      (fun _ => moveExists W _ _) l
    obtain ⟨y,k⟩ := encode W false l B Q
    exact ⟨y,l,b,d,h,B,Q,g,k⟩
  rintro y ⟨l,b,d,h,a,c,f,k⟩ z ⟨m,B,Q,H,A,C,F,K⟩
  obtain rfl := lenEq W h H
  apply (eqPack W K k).mpr
  intro i hi
  have p := f i hi
  dsimp only at p
  rw [dataEq W h H i hi] at p
  exact moveUnique W _ _ _ p _ (F i hi)

theorem assembly : Expected.assembly := ⟨strings.2.2.2.1,constGraph,relocationGraph⟩

namespace Std
open PairData
local instance : (Arithmetic.lang []).Structure Nat := Arithmetic.standard
variable {I : Set (Set Nat)} [Nonempty I] (ρ : Nat → Nat) (η : Nat → I)

theorem ex (i a) : (Formula.ex i a).Realize I ρ η ↔ ∃ x, a.Realize I (update ρ i x) η := by
  simp [Formula.ex,Formula.Realize]
theorem conj (a b) : (Formula.conj a b).Realize I ρ η ↔ a.Realize I ρ η ∧ b.Realize I ρ η := by
  simp [Formula.conj,Formula.Realize]
theorem disj (a b) : (Formula.disj a b).Realize I ρ η ↔ a.Realize I ρ η ∨ b.Realize I ρ η := by
  simp [Formula.disj,Formula.Realize,imp_iff_not_or]
theorem eq (s t : Tm) : (Formula.equal s t).Realize I ρ η ↔ s.realize ρ = t.realize ρ := by
  rw [Formula.Realize]
@[simp] theorem rv (i) : (v i).realize ρ = ρ i := rfl
@[simp] theorem ra (a b : Tm) : (add a b).realize ρ = a.realize ρ + b.realize ρ := rfl
@[simp] theorem rm (a b : Tm) : (mul a b).realize ρ = a.realize ρ * b.realize ρ := rfl
@[simp] theorem rs (a : Tm) : (succ a).realize ρ = a.realize ρ + 1 := rfl
@[simp] theorem rz : (zero (P:=[])).realize ρ = 0 := rfl
@[simp] theorem ro : one.realize ρ = 1 := rfl

theorem diff (x y : Nat) : RMLogic.difference true x y ↔ x < y := by
  change (∃ z, z+(x+1) = y) ↔ _
  constructor
  · rintro ⟨z,h⟩; omega
  · exact fun h => ⟨y-(x+1),by omega⟩
theorem rlt (s t : Tm) : (lt s t).Realize I ρ η ↔ s.realize ρ < t.realize ρ :=
  (RMLogic.order I true s t ρ η).trans (diff ..)
theorem rle (s t : Tm) : (le s t).Realize I ρ η ↔ s.realize ρ ≤ t.realize ρ := by
  refine (RMLogic.order I false s t ρ η).trans ?_
  change (∃ z, z+s.realize ρ = t.realize ρ) ↔ _
  constructor
  · rintro ⟨z,h⟩; omega
  · exact fun h => ⟨t.realize ρ-s.realize ρ,by omega⟩
theorem loop (i j a) (h : i ≠ j) :
    (boundedAll true i (v j) a).Realize I ρ η ↔
      ∀ n, n < ρ j → a.Realize I (update ρ i n) η := by
  rw [(RMLogic.bounds I true i (v j) a ρ η (by simp [v,FirstOrder.Language.Term.varFinset,h])).1]
  simp [diff]
def atN (b d i : Nat) := b % (1+(i+1)*d)
theorem record (l : Nat) (f : Nat → Nat) :
    ∃ b d, ∀ i, i < l → atN b d i = f i := by
  let L := (List.range l).map f
  refine ⟨(Nat.unbeta L).unpair.1,(Nat.unbeta L).unpair.2,?_⟩
  intro i hi
  have e := Nat.beta_unbeta_coe L ⟨i,by simpa [L]⟩
  simpa [Nat.beta,L,atN,Nat.add_comm 1] using e

theorem modIff (x m y : Nat) (hm : 0 < m) :
    (∃ q, q ≤ x ∧ x = q*m+y ∧ y < m ∧ q ≤ x ∧ y ≤ x) ↔ y = x % m := by
  constructor
  · rintro ⟨q,_,rfl,h,_⟩
    simp [Nat.add_mod,Nat.mod_eq_of_lt h]
  · rintro rfl
    exact ⟨x/m,Nat.div_le_self ..,(Nat.div_add_mod' x m).symm,Nat.mod_lt _ hm,
      Nat.div_le_self ..,Nat.mod_le ..⟩

theorem read (b d i y : Tm) :
    (RMRecords.read b d i y).Realize I ρ η ↔ y.realize ρ = atN (b.realize ρ) (d.realize ρ) (i.realize ρ) := by
  let m := modulus i d
  let q := fresh (b.varFinset ∪ m.varFinset ∪ y.varFinset)
  have h : q ∉ b.varFinset ∪ m.varFinset ∪ y.varFinset :=
    fun e => lt_irrefl _ (freshGt _ _ e)
  simp only [Finset.mem_union,not_or] at h
  have keep (t : Tm) (k : q ∉ t.varFinset) (x : Nat) :
      t.realize (update ρ q x) = t.realize ρ :=
    FOL.SubProof.termDep _ _ _ (fun j hj => update_of_ne (fun (e : j = q) => k (e ▸ hj)) _ _)
  change (boundedEx false q b (division b m (v q) y)).Realize I ρ η ↔ _
  simp only [boundedEx,ex,conj,show comparison false = le from rfl,division,rle,rlt,eq,ra,rv,
    rm,FirstOrder.Language.Term.realize_var,update_self,keep b h.1.1,keep m h.1.2,keep y h.2]
  exact modIff (b.realize ρ) (m.realize ρ) (y.realize ρ) (by simp [m,modulus])

theorem triN (x y z : Nat) :
    z+z = (x+y)*(x+y+1)+(y+y) ↔ z = pairT x y :=
  externalCodes.2.2.2.2.2.2.2 x y z
theorem rtri (x y z : Tm) :
    (tri x y z).Realize I ρ η ↔ z.realize ρ = pairT (x.realize ρ) (y.realize ρ) := by
  simp only [tri,eq,ra,rs,rm,triN]
theorem rnode (i l x y z : Tm) :
    (node false i l x y z).Realize I ρ η ↔
      z.realize ρ = StringCodes.cons (x.realize ρ) (y.realize ρ) := by
  simp only [node,Bool.false_eq_true,ite_false,eq,ra,rm,rs,ro,StringCodes.cons]
  have h := (triN _ _ (pairT (x.realize ρ) (y.realize ρ))).mpr rfl
  omega

def Packed (l b d c : Nat) := ∃ s q,
  (∀ i, i < l → atN s q i = StringCodes.cons (atN b d i) (atN s q (i+1))) ∧
  c = atN s q 0 ∧ 0 = atN s q l

theorem rsegment :
    (segment false).Realize I ρ η ↔ ∀ i, i < ρ 20 →
      atN (ρ 25) (ρ 26) i = StringCodes.cons (atN (ρ 21) (ρ 22) (ρ 23+i))
        (atN (ρ 25) (ρ 26) (i+1)) := by
  simp [segment,loop _ _ 27 20 _ (by decide),ex,conj,read,rnode]

theorem rpack : (pack false 5 6 7 3).Realize I ρ η ↔ Packed (ρ 5) (ρ 6) (ρ 7) (ρ 3) := by
  simp [pack,ex,conj,eq,read,rsegment,Packed]

open StringCodes in
theorem packed_iff (l b d c : Nat) :
    Packed l b d c ↔ c = code ((List.range l).map (atN b d)) := by
  let L := (List.range l).map (atN b d)
  let f := fun i => code (L.drop i)
  have step (i : Nat) (hi : i < l) : f i = cons (atN b d i) (f (i+1)) := by
    have e := List.drop_eq_getElem_cons (l := L) (i := i) (by simpa [L])
    unfold f
    rw [e,StringCodes.code]
    simp [L]
  have endF : f l = 0 := by unfold f; rw [List.drop_eq_nil_of_le (by simp [L])]; rfl
  constructor
  · rintro ⟨s,q,h,rfl,g⟩
    have e (i : Nat) (hi : i ≤ l) : atN s q i = f i := by
      induction hi using Nat.decreasingInduction with
      | self => exact g.symm.trans endF.symm
      | of_succ i hi ih => rw [h i hi,step i hi,ih]
    simpa [f,L] using e 0 (Nat.zero_le _)
  · intro h
    obtain ⟨s,q,g⟩ := record (l+1) f
    refine ⟨s,q,fun i hi => ?_,?_,?_⟩
    · rw [g i (by omega),g (i+1) (by omega),step i hi]
    · rw [g 0 (by omega)]; simpa [f,L] using h
    · rw [g l (by omega),endF]

def Act (X : Set Nat) (c pc r i j x y : Nat) : Prop :=
  (c = Oracle.encodeInstr (.ordinary (.inc r pc)) ∧ y = x+1) ∨
  (c = Oracle.encodeInstr (.ordinary (.dec r i j)) ∧
    ((x = y+1 ∧ pc = i) ∨ (x = 0 ∧ y = 0 ∧ pc = j))) ∨
  (c = Oracle.encodeInstr (.query r i j) ∧ y = x ∧ ((x ∈ X ∧ pc = i) ∨ (x ∉ X ∧ pc = j)))

theorem raction (u) : (action u).Realize I ρ η ↔
    Act (η u).val (ρ 16) (ρ 17) (ρ 18) (ρ 19) (ρ 20) (ρ 21) (ρ 22) := by
  simp [action,chooseTarget,incCode,branchCode,twiceT,conj,disj,ex,rtri,eq,
    Act,Oracle.encodeInstr,Register.encodeInstr,two_mul,Formula.Realize]

def regs (W B D t i : Nat) := atN B D (t*W+i)
def Step (X : Set Nat) (l b d W p q B D t : Nat) :=
  ∃ c pc r i j x y,
    atN p q t < l ∧ c = atN b d (atN p q t) ∧ pc = atN p q (t+1) ∧ r < W ∧
    x = regs W B D t r ∧ y = regs W B D (t+1) r ∧
    (∀ k, k < W → k = r ∨ regs W B D t k = regs W B D (t+1) k) ∧
    Act X c pc r i j x y

theorem rframe : frame.Realize I ρ η ↔ ∀ k, k < ρ 8 → k = ρ 18 ∨
    regs (ρ 8) (ρ 12) (ρ 13) (ρ 14) k = regs (ρ 8) (ρ 12) (ρ 13) (ρ 14+1) k := by
  simp [frame,loop _ _ 23 8 _ (by decide),disj,eq,ex,conj,reg,read,regs]

theorem rstep (u) : (transition u).Realize I ρ η ↔
    Step (η u).val (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) := by
  simp [transition,bind,fetch,ex,conj,read,rlt,reg,rframe,raction,Step,regs]

def Cert (X : Set Nat) (e x y : Nat) := ∃ c tag l b d W n p q B D,
  e = pairT c tag ∧ Packed l b d c ∧ 0 < W ∧ 0 = atN p q 0 ∧
  (x = regs W B D 0 0 ∧ (∀ k, k < W → k < 1 ∨ 0 = regs W B D 0 k)) ∧
  (∀ t, t < n → Step X l b d W p q B D t) ∧
  atN p q n < l ∧ 0 = atN b d (atN p q n) ∧ y = regs W B D n 0

theorem rresult (u) : (result u).Realize I ρ η ↔ Cert (η u).val (ρ 0) (ρ 1) (ρ 2) := by
  simp [result,trace,bind,fetch,ex,conj,read,rlt,reg,rpack,rtri,clearFrom,
    loop _ _ 23 8 _ (by decide),loop _ _ 14 9 _ (by decide),disj,rstep,Cert,regs]

open Oracle
theorem decEnc (op : Instr) : decodeInstr (encodeInstr op) = op := by
  have f (x y) := (Pair.projections x y).1
  have g (x y) := (Pair.projections x y).2
  have d (x : Nat) : (2*x+1)/2 = x := by omega
  have o (x : Nat) : (2*x+1)%2 = 1 := by omega
  cases op with
  | ordinary op =>
    cases op <;> simp [decodeInstr,encodeInstr,Register.decodeInstr,Register.encodeInstr,
      f,g,d,o,Nat.add_mod]
  | query => simp [decodeInstr,encodeInstr,f,g,d,o]

theorem encDec (c : Nat) : encodeInstr (decodeInstr c) = c := by
  have h (u) := (Pair.reconstruction u).1
  unfold decodeInstr
  split
  · unfold Register.decodeInstr
    dsimp only
    split
    · simp [encodeInstr,Register.encodeInstr]; omega
    split <;> simp only [encodeInstr,Register.encodeInstr,h] <;> omega
  · simp only [encodeInstr,h]; omega

theorem program {l b d c tag e} (pe : e = pairT c tag) (hp : Packed l b d c) :
    decodeProgram e = (List.range l).map (fun i => decodeInstr (atN b d i)) := by
  rw [decodeProgram,pe,(Pair.projections ..).1,(packed_iff ..).mp hp,StringCodes.decode_code,
    List.map_map]
  rfl

theorem fetched {l b d c tag e} (pe : e = pairT c tag) (hp : Packed l b d c) (i : Nat) :
    (decodeProgram e)[i]? = if i < l then some (decodeInstr (atN b d i)) else none := by
  rw [program pe hp]
  split
  · rw [List.getElem?_eq_getElem (by simp [*])]
    simp
  · rw [List.getElem?_eq_none (by simp; omega)]

theorem bitIff (X : Set Nat) (x : Nat) : bit X x = true ↔ x ∈ X := by
  classical
  simp [bit]

def next (X : Set Nat) (e x t : Nat) := (stage e (full X) x t).cfg
theorem nextStep (X : Set Nat) (e x t : Nat) :
    next X e x (t+1) = (step (decodeProgram e) (full X) (stage e (full X) x t)).cfg := rfl

theorem ordinaryStep {X : Set Nat} {e x t : Nat} {op : Register.Instr}
    (h : (next X e x t).tag = .running)
    (a : (decodeProgram e)[(next X e x t).pc]? = some (.ordinary op)) :
    next X e x (t+1) =
      match op with
      | .halt => {next X e x t with tag := .halted}
      | .inc r i => Register.start i ((next X e x t).regs.update r ((next X e x t).regs r + 1))
      | .dec r i j => if (next X e x t).regs r = 0 then Register.start j (next X e x t).regs
          else Register.start i ((next X e x t).regs.update r ((next X e x t).regs r - 1)) := by
  rw [nextStep]
  unfold next at *
  cases op <;> simp [step,h,a,Register.step,eraseQueries]

open Classical in
theorem queryStep {X : Set Nat} {e x t r i j : Nat}
    (h : (next X e x t).tag = .running)
    (a : (decodeProgram e)[(next X e x t).pc]? = some (.query r i j)) :
    next X e x (t+1) = Register.start (if (next X e x t).regs r ∈ X then i else j)
      (next X e x t).regs := by
  classical
  rw [nextStep]
  unfold next at *
  simp [step,h,a,full,bitIff]

theorem advance {X : Set Nat} {e x t pc r i j y c : Nat}
    (h : (next X e x t).tag = .running)
    (a : (decodeProgram e)[(next X e x t).pc]? = some (decodeInstr c))
    (m : Act X c pc r i j ((next X e x t).regs r) y) :
    next X e x (t+1) = Register.start pc ((next X e x t).regs.update r y) := by
  rcases m with ⟨rfl,rfl⟩|⟨rfl,m⟩|⟨rfl,rfl,m⟩ <;> rw [decEnc] at a
  · exact ordinaryStep h a
  · rw [ordinaryStep h a]
    rcases m with ⟨k,rfl⟩|⟨k,rfl,rfl⟩
    · simp [k]
    · simp [k,Register.start]
      ext u
      by_cases g : u = r <;> simp [Finsupp.update_apply,g,k]
  · rw [queryStep h a]
    rcases m with ⟨k,rfl⟩|⟨k,rfl⟩ <;> simp [k]

theorem certSound {X : Set Nat} {e x y} (h : Cert X e x y) :
    ∃ t, (next X e x t).tag = .halted ∧ (next X e x t).regs 0 = y := by
  obtain ⟨c,tag,l,b,d,W,n,p,q,B,D,pe,hp,hw,pc0,⟨z,g⟩,steps,ltl,halt,out⟩ := h
  have inv (t : Nat) (ht : t ≤ n) : (next X e x t).tag = .running ∧
      (next X e x t).pc = atN p q t ∧
      ∀ k, k < W → (next X e x t).regs k = regs W B D t k := by
    induction t with
    | zero =>
      refine ⟨rfl,pc0,?_⟩
      intro k hk
      change (Finsupp.single 0 x : Register.Registers) k = _
      by_cases e : k = 0
      · simpa [e] using z
      · simpa [Finsupp.single_apply,e,Ne.symm e] using (g k hk).resolve_left (by omega)
    | succ t ih =>
      obtain ⟨run,pc,reg⟩ := ih (by omega)
      obtain ⟨a,m,r,i,j,v,y,l1,rfl,rfl,hr,rfl,rfl,f,act⟩ := steps t ht
      rw [← reg r hr] at act
      have fetch := fetched pe hp (next X e x t).pc
      rw [pc,if_pos l1] at fetch
      have fetch' : (decodeProgram e)[(next X e x t).pc]? =
          some (decodeInstr (atN b d (atN p q t))) := by rw [pc]; exact fetch
      rw [advance run fetch' act]
      refine ⟨rfl,rfl,?_⟩
      intro k hk
      simp only [Register.start,Finsupp.update_apply]
      split
      · subst k; rfl
      · exact (reg k hk).trans ((f k hk).resolve_left (by assumption))
  obtain ⟨run,pc,reg⟩ := inv n le_rfl
  have a : (decodeProgram e)[(next X e x n).pc]? = some (.ordinary .halt) := by
    rw [pc,fetched pe hp,if_pos ltl,← halt]; rfl
  refine ⟨n+1,?_⟩
  rw [ordinaryStep run a]
  exact ⟨rfl,(reg 0 hw).trans out.symm⟩

theorem stuck {X : Set Nat} {e x t : Nat} (h : (next X e x t).tag ≠ .running) :
    next X e x (t+1) = next X e x t := by
  rw [nextStep]
  unfold next at *
  cases g : (stage e (full X) x t).cfg.tag <;> simp_all [step]

theorem stable {X : Set Nat} {e x t : Nat} (h : (next X e x t).tag ≠ .running)
    {s : Nat} (le : t ≤ s) : next X e x s = next X e x t := by
  induction le with
  | refl => rfl
  | step _ ih => rw [stuck (by rw [ih]; exact h),ih]

theorem live {X : Set Nat} {e x t : Nat} (h : (next X e x t).tag = .running)
    (k : (next X e x (t+1)).tag ≠ .looping) :
    ∃ op, (decodeProgram e)[(next X e x t).pc]? = some op := by
  cases a : (decodeProgram e)[(next X e x t).pc]? with
  | some op => exact ⟨_,rfl⟩
  | none =>
    rw [nextStep] at k
    unfold next at *
    simp [step,Register.step,h,a,eraseQueries] at k

theorem lastOp {X : Set Nat} {e x t : Nat} (h : (next X e x t).tag = .running)
    (k : (next X e x (t+1)).tag = .halted) :
    (decodeProgram e)[(next X e x t).pc]? = some (.ordinary .halt) := by
  obtain ⟨op,a⟩ := live h (by simp [k])
  cases op with
  | query => rw [queryStep h a] at k; contradiction
  | ordinary op =>
    rw [ordinaryStep h a] at k
    cases op <;> simp [Register.start,apply_ite (fun c : Register.Config => c.tag)] at k
    exact a

def Tick (X : Set Nat) (e x t r : Nat) :=
  ∃ op i j, (decodeProgram e)[(next X e x t).pc]? = some op ∧
    (∀ k, k = r ∨ (next X e x t).regs k = (next X e x (t+1)).regs k) ∧
    Act X (encodeInstr op) (next X e x (t+1)).pc r i j
      ((next X e x t).regs r) ((next X e x (t+1)).regs r)

theorem tick {X : Set Nat} {e x t : Nat} (h : (next X e x t).tag = .running)
    (k : (next X e x (t+1)).tag = .running) : ∃ r, Tick X e x t r := by
  obtain ⟨op,a⟩ := live h (by simp [k])
  have fr (R : Register.Registers) (r y i : Nat) :
      i = r ∨ R i = (R.update r y) i := by
    by_cases e : i = r <;> simp [e,Finsupp.update_apply]
  cases op with
  | query r i j =>
    refine ⟨r,_,i,j,a,?_⟩
    rw [queryStep h a]
    refine ⟨fun _ => .inr rfl,.inr (.inr ⟨rfl,rfl,?_⟩)⟩
    by_cases m : (next X e x t).regs r ∈ X <;> simp [m,Register.start]
  | ordinary op =>
    cases op with
    | halt => rw [ordinaryStep h a] at k; contradiction
    | inc r i =>
      refine ⟨r,_,0,0,a,?_⟩
      rw [ordinaryStep h a]
      exact ⟨fr _ _ _,.inl ⟨rfl,by simp [Register.start]⟩⟩
    | dec r i j =>
      refine ⟨r,_,i,j,a,?_⟩
      rw [ordinaryStep h a]
      by_cases m : (next X e x t).regs r = 0
      · simp only [if_pos m]
        exact ⟨fun _ => .inr rfl,.inr (.inl ⟨rfl,.inr ⟨m,m,rfl⟩⟩)⟩
      · simp only [if_neg m]
        exact ⟨fr _ _ _,.inr (.inl ⟨rfl,.inl ⟨by simp [Register.start]; omega,rfl⟩⟩)⟩

theorem table (n W : Nat) (f : Nat → Nat → Nat) :
    ∃ B D, ∀ t, t ≤ n → ∀ i, i < W → regs W B D t i = f t i := by
  obtain ⟨B,D,h⟩ := record ((n+1)*W) (fun k => f (k/W) (k%W))
  refine ⟨B,D,fun t ht i hi => ?_⟩
  have a : t*W+i < (n+1)*W :=
    (Nat.add_lt_add_left hi (t*W)).trans_le (by rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right W ht) _)
  rw [regs,h _ a,Nat.add_comm (t*W),Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hi,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi,zero_add]

theorem text (e : Nat) : ∃ c tag l b d, e = pairT c tag ∧ Packed l b d c := by
  let L := StringCodes.decode (fstT e)
  obtain ⟨b,d,h⟩ := record L.length (fun i => L.getD i 0)
  refine ⟨_,_,_,b,d,(Pair.reconstruction e).1.symm,(packed_iff L.length ..).mpr ?_⟩
  have g : (List.range L.length).map (atN b d) = L := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp [h i hj,List.getD,List.getElem?_eq_getElem hj]
  rw [g]
  exact (StringCodes.code_decode _).symm

theorem certComplete {X : Set Nat} {e x n : Nat}
    (running : ∀ t, t ≤ n → (next X e x t).tag = .running)
    (halt : (next X e x (n+1)).tag = .halted) :
    Cert X e x ((next X e x (n+1)).regs 0) := by
  classical
  obtain ⟨c,tag,l,b,d,pe,hp⟩ := text e
  have get (pc op) (h : (decodeProgram e)[pc]? = some op) :
      pc < l ∧ encodeInstr op = atN b d pc := by
    rw [fetched pe hp] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨by assumption,encDec _⟩
    · contradiction
  have ticks (t : Nat) : ∃ r, t < n → Tick X e x t r := by
    by_cases h : t < n
    · obtain ⟨r,g⟩ := tick (running t h.le) (running (t+1) h)
      exact ⟨r,fun _ => g⟩
    · exact ⟨0,fun k => (h k).elim⟩
  choose r hr using ticks
  let W := (Finset.range n).sup r + 1
  have hw : 0 < W := Nat.succ_pos _
  obtain ⟨p,q,pcs⟩ := record (n+1) (fun t => (next X e x t).pc)
  obtain ⟨B,D,rs⟩ := table n W (fun t i => (next X e x t).regs i)
  refine ⟨c,tag,l,b,d,W,n,p,q,B,D,pe,hp,hw,(pcs 0 (by omega)).symm,
    ⟨?_,?_⟩,?_,?_⟩
  · rw [rs 0 (by omega) 0 hw]
    change x = (Finsupp.single 0 x : Register.Registers) 0
    simp
  · intro k hk
    rw [rs 0 (by omega) k hk]
    by_cases h : k = 0
    · exact .inl (by omega)
    · right
      change 0 = (Finsupp.single 0 x : Register.Registers) k
      simp [Finsupp.single_apply,Ne.symm h]
  · intro t ht
    obtain ⟨op,i,j,h,f,m⟩ := hr t ht
    obtain ⟨l1,g⟩ := get _ _ h
    have k : r t < W := Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_range.mpr ht))
    refine ⟨encodeInstr op,(next X e x (t+1)).pc,r t,i,j,(next X e x t).regs (r t),
      (next X e x (t+1)).regs (r t),?_⟩
    rw [pcs t (by omega),pcs (t+1) (by omega),rs t ht.le _ k,rs (t+1) ht _ k]
    exact ⟨l1,g,rfl,k,rfl,rfl,fun u hu => by rw [rs t ht.le _ hu,rs (t+1) ht _ hu]; exact f u,m⟩
  · have a := lastOp (running n le_rfl) halt
    obtain ⟨ll,g⟩ := get _ _ a
    rw [pcs n (by omega),rs n le_rfl 0 hw,ordinaryStep (running n le_rfl) a]
    exact ⟨ll,g,rfl⟩

theorem certIff (X : Set Nat) (e x y) : Cert X e x y ↔ y ∈ phi e X x := by
  classical
  constructor
  · intro h
    obtain ⟨t,k,out⟩ := certSound h
    have a : ∃ s, haltsAt e (full X) x s := ⟨t,k⟩
    refine ⟨a,?_⟩
    change (next X e x (Nat.find a)).regs 0 = y
    have g : (next X e x (Nat.find a)).tag = .halted := Nat.find_spec a
    rwa [← stable (by simp [g] : (next X e x (Nat.find a)).tag ≠ .running)
      (Nat.find_min' a (show haltsAt e (full X) x t from k))]
  · rintro ⟨a,rfl⟩
    change ∃ s, haltsAt e (full X) x s at a
    change Cert X e x ((next X e x (Nat.find a)).regs 0)
    have g : (next X e x (Nat.find a)).tag = .halted := Nat.find_spec a
    have r (t) (h : t < Nat.find a) : (next X e x t).tag = .running := by
      by_contra b
      rw [stable b h.le] at g
      exact Nat.find_min a h g
    cases ht : Nat.find a with
    | zero => rw [ht] at g; contradiction
    | succ n =>
      rw [ht] at g
      exact certComplete (fun t h => r t (by omega)) g

end Std

theorem standard : Expected.standard := by
  letI := Arithmetic.standard
  intro I _ ρ η u
  have h (r) := (Std.rresult r η u).trans (Std.certIff ..)
  refine ⟨h ρ,?_,?_⟩
  · rw [halts,Std.ex]
    simp only [h,update_self,update_of_ne (show (0:Nat) ≠ 2 by decide),
      update_of_ne (show (1:Nat) ≠ 2 by decide)]
    exact ⟨fun ⟨_,a,_⟩ => a,fun a => ⟨_,Part.get_mem a⟩⟩
  · simp only [outputsBit,Std.conj,h,Std.disj,Std.eq,Std.rv,Std.rz,Std.ro]

local notation "D" => Derives RCA0

def question (j : Nat) (x : N) := w.holds (.mem (rep w x) j)

theorem sMem (ρ : Env w) (t : Tm) (j : Nat) :
    S w ρ (.mem t j) ↔ question w j (E w ρ t) := by
  have transport (a b : Tm) (e : w.val a = w.val b) :
      w.holds (.mem a j) → w.holds (.mem b j) := by
    have d : D (.imp (.equal a b) (.imp (.mem a j) (.mem b j))) :=
      ⟨.replace 0 (.mem (v 0) j) a b _ _ rfl rfl⟩
    exact w.elim₂ d ((w.eq ..).mpr e)
  let x := t.subst (rep w ∘ ρ)
  exact ⟨transport x _ (vr w (w.val x)).symm,transport _ x (vr w (w.val x))⟩

def tags : List Nat → Formula
  | [] => (Formula.equal zero zero).neg
  | j :: l => .disj (boundedEx false 51 (v 50)
      (.conj (.equal (v 50) (pair (numeral j) (v 51))) (.mem (v 51) j))) (tags l)

theorem tagsD (l : List Nat) : Delta0 (tags l) := by
  induction l with
  | nil => exact .neg (.equal ..)
  | cons j l ih => exact .imp (.neg (.ex _ _ _ (by decide) (dc (.equal ..) (.mem ..)))) ih

theorem tagsFS (l : List Nat) (u : Nat) : u ∈ (tags l).fs ↔ u ∈ l := by
  induction l with
  | nil => simp [tags,Formula.fs]
  | cons j l ih =>
    have h : (comparison false (.var 51) (v 50)).fs = ∅ := by decide
    simp [tags,Formula.disj,Formula.ex,boundedEx,Formula.conj,Formula.fs,h,ih]

theorem sTags (ρ : Env w) (l) :
    S w ρ (tags l) ↔ ∃ j ∈ l, ∃ x, ρ 50 = pairN w j x ∧ question w j x := by
  induction l with
  | nil => simp [tags,sNeg,sEq]
  | cons j l ih =>
    rw [tags,sOr,ih,sBound _ _ 51 50 _ (by decide)]
    simp only [sAnd,sEq,ev,ep,enumE,sMem,update_self,update_of_ne (show (50:Nat) ≠ 51 by decide)]
    constructor
    · rintro (⟨x,_,e,h⟩|⟨i,g,h⟩)
      · exact ⟨j,by simp,x,e,h⟩
      · exact ⟨i,List.mem_cons_of_mem _ g,h⟩
    · rintro ⟨i,g,x,e,h⟩
      rcases List.mem_cons.mp g with rfl|k
      · exact .inl ⟨x,e.symm ▸ (pBound w _ x).2,e,h⟩
      · exact .inr ⟨i,k,x,e,h⟩

theorem sColumns (ρ : Env w) (u) (a : Formula) :
    S w ρ (columns u a) ↔ ∀ j ∈ a.fs, ∀ x, question w u (pairN w j x) ↔ question w j x := by
  unfold columns
  generalize h : a.fs.sort (· ≤ ·) = l
  have mem (j) : j ∈ a.fs ↔ j ∈ l := by rw [← h]; simp
  simp only [mem]
  clear h mem
  induction l with
  | nil => simp [sEq]
  | cons j l ih =>
    simp only [List.foldr_cons,sAnd,sAll,sIff,column,pairMem,sMem,ep,enumE,ev,update_self]
    simp
    exact fun _ => ih

open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
theorem setMono {a b : Formula} (u : Nat) (d : D (.imp a b)) :
    D (.imp (.exSet u a) (.exSet u b)) := by
  have g := contraposeD d
  have lift : D (.imp (.allSet u b.neg) (.allSet u a.neg)) := by
    have f : D (.imp (.allSet u b.neg) b.neg) := by
      have h : (b.neg.instSet u u).Alpha b.neg := by
        unfold Formula.instSet
        rw [show update (id : Nat → Nat) u u = id from update_eq_self u id]
        rw [unchanged]
        rfl
      exact ⟨.instSet _ _ _ _ h⟩
    have k := applyD (liftD _ g) f
    exact mp ⟨.distSet u _ _ (by simp [Formula.fs])⟩ ⟨.genSet u k.some⟩
  exact contraposeD lift

theorem columnsExist (u : Nat) (a : Formula) (hu : u ∉ a.fs) : D (.exSet u (columns u a)) := by
  let l := a.fs.sort (· ≤ ·)
  have hd := tagsD l
  have k : u ∉ (tags l).fs := by simpa [tagsFS,l]
  have mem : deltaInstance 50 u (tags l) (tags l).neg ∈ RCA0 :=
    Or.inr ⟨_,_,_,_,⟨[],_,hd,rfl⟩,⟨[],_,.neg hd,rfl⟩,k,k,rfl⟩
  have d := RMLogic.specializeClosure ⟨.premise _ mem⟩
  have f := mp d (prove _ (by intros; simp [sAll,sIff,sNeg]))
  refine mp (setMono u (prove _ ?_)) f
  intro W ρ
  have v50 (r : Env W) : E W r (.var 50) = r 50 := ev W r 50
  simp only [sImp,sAll,sIff,sMem,v50,update_self,sTags,sColumns]
  intro h j hj x
  rw [h]
  constructor
  · rintro ⟨i,_,y,e,g⟩
    obtain ⟨ij,rfl⟩ := pInj W e
    obtain rfl := Nat.cast_injective ij
    exact g
  · exact fun g => ⟨j,by simpa [l],x,rfl,g⟩

/-- A semantic presentation in the number sort of an arbitrary Henkin
world. A row of the register table has the internal width W. -/
def row (W B Q t i : N) := entry w B Q (t*W+i)
def Effect (u : Nat) (c pc r i j x y : N) :=
  (c = inc w r pc ∧ y = x+1) ∨
  (c = br w false r i j ∧ ((x = y+1 ∧ pc = i) ∨ (x = 0 ∧ y = 0 ∧ pc = j))) ∨
  (c = br w true r i j ∧ y = x ∧
    ((question w u x ∧ pc = i) ∨ (¬question w u x ∧ pc = j)))

def NextRow (u : Nat) (l b d W p q B Q t : N) :=
  ∃ c pc r i j x y,
    entry w p q t < l ∧ c = entry w b d (entry w p q t) ∧ pc = entry w p q (t+1) ∧ r < W ∧
    x = row w W B Q t r ∧ y = row w W B Q (t+1) r ∧
    (∀ k, k < W → k = r ∨ row w W B Q t k = row w W B Q (t+1) k) ∧
    Effect w u c pc r i j x y

theorem sAction (ρ : Env w) (u) :
    S w ρ (action u) ↔ Effect w u (ρ 16) (ρ 17) (ρ 18) (ρ 19) (ρ 20) (ρ 21) (ρ 22) := by
  simp [action,chooseTarget,incCode,branchCode,twiceT,sAnd,sOr,sEx,sTri,sEq,sNeg,sMem,
    Effect,inc,br,dbl,ea]
theorem sFrame (ρ : Env w) : S w ρ frame ↔ ∀ k, k < ρ 8 → k = ρ 18 ∨
    row w (ρ 8) (ρ 12) (ρ 13) (ρ 14) k = row w (ρ 8) (ρ 12) (ρ 13) (ρ 14+1) k := by
  simp [frame,sLoop _ _ 23 8 _ (by decide),sOr,sEq,sEx,sAnd,reg,sRead,row,ea,D03.em]
theorem sTransition (ρ : Env w) (u) : S w ρ (transition u) ↔
    NextRow w u (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) := by
  simp [transition,bind,fetch,sEx,sAnd,sRead,sLt,reg,sFrame,sAction,NextRow,row,ea,D03.em]

def Record (u : Nat) (e y : N) (init : N → N → N → Prop) :=
  ∃ c tag l b d W n p q B Q,
    e = P w c tag ∧ Pack w false l b d c ∧ 0 < W ∧ 0 = entry w p q 0 ∧
    init W B Q ∧ (∀ t, t < n → NextRow w u l b d W p q B Q t) ∧
    entry w p q n < l ∧ 0 = entry w b d (entry w p q n) ∧ y = row w W B Q n 0

def input (x W B Q : N) :=
  x = row w W B Q 0 0 ∧ ∀ k, k < W → k < 1 ∨ 0 = row w W B Q 0 k

theorem sResult (ρ : Env w) (u) :
    S w ρ (result u) ↔ Record w u (ρ 0) (ρ 2) (input w (ρ 1)) := by
  simp [result,trace,bind,fetch,sEx,sAnd,sRead,sLt,reg,sTri,clearFrom,
    sPack _ _ _ 5 6 7 3 (by decide) (by decide) (by decide) (by decide),
    sLoop _ _ 23 8 _ (by decide),sLoop _ _ 14 9 _ (by decide),sOr,sTransition,
    Record,input,row,ea,D03.em]

def loaded (k : Nat) (args : Env w) (W B Q : N) :=
  (k:N) ≤ W ∧ (∀ j : Nat, j < k → args j = row w W B Q 0 j) ∧
    ∀ z, z < W → z < (k:N) ∨ 0 = row w W B Q 0 z

theorem sLoad (ρ : Env w) (k : Nat) :
    S w ρ (load k) ↔ ∀ j : Nat, j < k → ρ (60+j) = entry w (ρ 12) (ρ 13) j := by
  induction k with
  | zero => simp [load,sEq]
  | succ k ih =>
    rw [load,sAnd,ih]
    simp only [reg,sRead,ea,D03.em,ez,ev,zero_mul,zero_add,enumE]
    exact ⟨fun ⟨h,g⟩ j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (h j)
      (fun e => e.symm ▸ g),fun h => ⟨fun j hj => h j (by omega),h k (by omega)⟩⟩

theorem sTest (ρ : Env w) (u k) :
    S w ρ (test u k) ↔ Record w u (ρ 0) (ρ 2) (loaded w k (fun i => ρ (60+i))) := by
  have high (i j : Nat) (h : j < 60) : 60+i ≠ j := by omega
  simp [test,trace,bind,fetch,sEx,sAnd,sRead,sLt,sLe,reg,sTri,clearFrom,
    sPack _ _ _ 5 6 7 3 (by decide) (by decide) (by decide) (by decide),
    sLoop _ _ 23 8 _ (by decide),sLoop _ _ 14 9 _ (by decide),sOr,sTransition,
    Record,loaded,row,ea,D03.em,sLoad,enumE,update_of_ne (high _ 3 (by decide)),
    update_of_ne (high _ 4 (by decide)),update_of_ne (high _ 5 (by decide)),
    update_of_ne (high _ 6 (by decide)),update_of_ne (high _ 7 (by decide)),
    update_of_ne (high _ 8 (by decide)),update_of_ne (high _ 9 (by decide)),
    update_of_ne (high _ 10 (by decide)),update_of_ne (high _ 11 (by decide)),
    update_of_ne (high _ 12 (by decide)),update_of_ne (high _ 13 (by decide))]

theorem sTruth (ρ : Env w) (a : Formula) :
    S w ρ (truth a) ↔ S w (fun i => ρ (60+i)) a :=
  w.alpha (RMLogic.Derivation.substComp a (fun j => v (60+j)) id (rep w ∘ ρ) id)

def Tests (a : Formula) (k u : Nat) (p : Oracle.Program) :=
  ∀ (W : World) (args : Env W) (y : W.Num),
    (∀ j ∈ a.fs, ∀ x, question W u (pairN W j x) ↔ question W j x) →
    (Record W u (Oracle.encodeProgram p 0) y (loaded W k args) ↔
      (S W args a ∧ y = 1) ∨ (¬S W args a ∧ y = 0))

theorem testing_of_blocks (blocks : ∀ a : Formula, Delta0 a → ∀ k, (∀ i ∈ a.fv, i < k) →
    ∀ u, u ∉ a.fs → ∃ p, Tests a k u p) : Expected.testing := by
  intro a ha k hk u hu
  obtain ⟨p,g⟩ := blocks a ha k hk u hu
  refine ⟨columnsExist u a hu,p,prove _ ?_⟩
  intro W ρ
  simp only [sImp,sColumns,sEq,ev,enumE,sIff,sTest,answer,sOr,sAnd,sNeg,sTruth,eo,ez]
  intro h e
  rw [e]
  exact g W _ _ h


theorem effectNonzero {u c pc r i j x y} (h : Effect w u c pc r i j x y) : c ≠ 0 := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact positiveD w _
  · exact positiveD w _
  · exact ((w.nn _).trans_lt ((w.discrete ..).mp le_rfl)).ne'

theorem effectUnique {u c pc r i j x y pc' r' i' j' x' y'}
    (h : Effect w u c pc r i j x y) (k : Effect w u c pc' r' i' j' x' y')
    (g : r = r' → x = x') : r = r' ∧ pc = pc' ∧ y = y' := by
  have pd (i j k l : N) : P w i j = P w k l ↔ i = k ∧ j = l :=
    ⟨inject w,by rintro ⟨rfl,rfl⟩; rfl⟩
  have dd (i j : N) : dbl w i = dbl w j ↔ i = j := twiceInj w
  have mix (i j : N) : dbl w j + 1 ≠ dbl w i := (evenOdd w i j).symm
  rcases h with ⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩ <;>
    rcases k with ⟨e,b⟩|⟨e,b⟩|⟨e,b⟩ <;> simp [inc,br,evenOdd,mix,dd,pd] at e
  · obtain ⟨rfl,rfl⟩ := e
    exact ⟨rfl,rfl,a.trans ((congrArg (· + 1) (g rfl)).trans b.symm)⟩
  · obtain ⟨rfl,rfl,rfl⟩ := e
    obtain rfl := g rfl
    have nz (z : N) : z+1 ≠ 0 := ((w.nn _).trans_lt ((w.discrete ..).mp le_rfl)).ne'
    rcases a with ⟨ha,rfl⟩|⟨ha,rfl,rfl⟩ <;> rcases b with ⟨hb,rfl⟩|⟨hb,rfl,rfl⟩
    · exact ⟨rfl,rfl,add_right_cancel (ha.symm.trans hb)⟩
    · exact (nz _ (ha.symm.trans hb)).elim
    · exact (nz _ (hb.symm.trans ha)).elim
    · exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨rfl,rfl,rfl⟩ := e
    obtain rfl := g rfl
    rcases a with ⟨rfl,⟨ha,rfl⟩|⟨ha,rfl⟩⟩ <;> rcases b with ⟨rfl,⟨hb,rfl⟩|⟨hb,rfl⟩⟩ <;>
      first | contradiction | exact ⟨rfl,rfl,rfl⟩

structure Table (w : World) where
  width : w.Num
  p : w.Num
  q : w.Num
  b : w.Num
  d : w.Num
namespace Table
variable {w} (T U : Table w)
def pc (i : w.Num) := entry w T.p T.q i
def val (i : w.Num) := row w T.width T.b T.d i
def same (t : w.Num) := T.pc t = U.pc t ∧
  ∀ k, k < min T.width U.width → T.val t k = U.val t k
def runs (u : Nat) (l b d t : w.Num) := NextRow w u l b d T.width T.p T.q T.b T.d t

theorem nextSame {u l b d B Q t} (h : T.runs u l b d t) (k : U.runs u l B Q t)
    (eq : ∀ i, i < l → entry w b d i = entry w B Q i) (s : T.same U t) :
    T.same U (t+1) := by
  obtain ⟨c,m,r,i,j,x,y,ltc,rfl,rfl,hr,rfl,rfl,f,a⟩ := h
  obtain ⟨c',m',r',i',j',x',y',_,rfl,rfl,hr',rfl,rfl,F,A⟩ := k
  have p : entry w T.p T.q t = entry w U.p U.q t := s.1
  rw [eq _ ltc,p] at a
  obtain ⟨rfl,hpc,he⟩ := effectUnique w a A (fun e => by subst r'; exact s.2 _ (lt_min hr hr'))
  refine ⟨hpc,fun z hz => ?_⟩
  by_cases e : z = r
  · subst z; exact he
  · exact ((f z (lt_min_iff.mp hz).1).resolve_left e).symm.trans
      ((s.2 z hz).trans ((F z (lt_min_iff.mp hz).2).resolve_left e))

def rowEq : Formula :=
  Formula.disj (lt (v 0) (v 1))
    (.conj (.ex 12 (.conj (read (v 2) (v 3) (v 1) (v 12)) (read (v 4) (v 5) (v 1) (v 12))))
      (boundedAll true 13 (v 6) (.ex 12
        (.conj (read (v 7) (v 8) (add (mul (v 1) (v 9)) (v 13)) (v 12))
          (read (v 10) (v 11) (add (mul (v 1) (v 14)) (v 13)) (v 12))))))

theorem rowEqP : Pos rowEq :=
  .either (.basic (.cmp true ..)) (.both (.ex _ (.both (.basic (readD ..)) (.basic (readD ..))))
    (.loop _ _ (by decide) (.ex _ (.both (.basic (readD ..)) (.basic (readD ..))))))

theorem sameInd (n : w.Num) (base : T.same U 0)
    (step : ∀ i, i < n → T.same U i → T.same U (i+1)) : T.same U n := by
  let r : Env w := ![n,0,T.p,T.q,U.p,U.q,min T.width U.width,T.b,T.d,T.width,U.b,U.d,0,0,U.width]
    ∘ (fun i => ⟨i%15, Nat.mod_lt _ (by decide)⟩)
  suffices n < n ∨ T.same U n from this.resolve_left (lt_irrefl _)
  refine ind w r 1 rowEqP (fun i => n < i ∨ T.same U i) ?_ (.inr base) ?_ n
  · intro i
    simp [rowEq,sOr,sLt,sAnd,sEx,sRead,sLoop _ _ 13 6 _ (by decide),ea,D03.em,
      same,pc,val,row,r]
  · intro i ih
    rcases lt_or_ge n (i+1) with h|h
    · exact .inl h
    have e := (w.discrete ..).mp h
    exact .inr (step _ e (ih.resolve_left e.not_gt))
end Table

def coherent (init : N → N → N → Prop) : Prop :=
  ∀ W B Q V C R, init W B Q → init V C R →
    ∀ i, i < min W V → row w W B Q 0 i = row w V C R 0 i

theorem recordUnique (init) (hc : coherent w init) (u e) :
    Un w (fun y => Record w u e y init) := by
  rintro y ⟨c,g,l,b,d,W,n,p,q,B,Q,rfl,h,hw,h0,hi,f,hl,he,rfl⟩
    z ⟨c',g',l',b',d',V,m,p',q',C,R,a,h',hv,h0',hi',f',hl',he',rfl⟩
  obtain ⟨rfl,rfl⟩ := inject w a
  obtain rfl := lenEq w h h'
  let A : Table w := ⟨W,p,q,B,Q⟩
  let A' : Table w := ⟨V,p',q',C,R⟩
  have agree (i : N) (i1 : i ≤ n) (i2 : i ≤ m) : A.same A' i := by
    refine Table.sameInd A A' i ⟨h0.symm.trans h0',hc _ _ _ _ _ _ hi hi'⟩ ?_
    intro j hj
    exact Table.nextSame A A' (f j (hj.trans_le i1)) (f' j (hj.trans_le i2)) (dataEq w h h')
  rcases lt_trichotomy n m with g|rfl|g
  · have pc : entry w p q n = entry w p' q' n := (agree n le_rfl g.le).1
    rw [dataEq w h h' _ hl,pc] at he
    obtain ⟨_,_,_,_,_,_,_,_,rfl,_,_,_,_,_,k⟩ := f' n g
    exact (effectNonzero w k he.symm).elim
  · exact ((agree n le_rfl le_rfl).2 _ (lt_min hw hv)).symm
  · have pc : entry w p q m = entry w p' q' m := (agree m g.le le_rfl).1
    rw [dataEq w h' h _ hl',← pc] at he'
    obtain ⟨_,_,_,_,_,_,_,_,rfl,_,_,_,_,_,k⟩ := f m g
    exact (effectNonzero w k he'.symm).elim

theorem belowCast (i : N) (k : Nat) (h : i < (k:N)) : ∃ j : Nat, j < k ∧ i = j := by
  induction k with
  | zero => exact ((w.nn _).not_gt (by simpa using h)).elim
  | succ k ih =>
    rw [Nat.cast_succ] at h
    rcases below w h with e|e
    · obtain ⟨j,hj,g⟩ := ih e
      exact ⟨j,by omega,g⟩
    · exact ⟨k,by omega,e⟩

theorem loadedCoherent (k args) : coherent w (loaded w k args) := by
  rintro W B Q V C R ⟨_,a,b⟩ ⟨_,c,d⟩ i h
  by_cases g : i < (k:N)
  · obtain ⟨j,hj,rfl⟩ := belowCast w i k g
    exact (a j hj).symm.trans (c j hj)
  · exact ((b i (lt_min_iff.mp h).1).resolve_left g).symm.trans
      ((d i (lt_min_iff.mp h).2).resolve_left g)

theorem inputCoherent (x) : coherent w (input w x) := by
  rintro W B Q V C R ⟨a,b⟩ ⟨c,d⟩ i h
  by_cases g : i < 1
  · obtain rfl := le_antisymm (le_of_not_gt fun e => g.not_ge (w.oneLe e)) (w.nn i)
    exact a.symm.trans c
  · exact ((b i (lt_min_iff.mp h).1).resolve_left g).symm.trans
      ((d i (lt_min_iff.mp h).2).resolve_left g)

def ComputesTest (a : Formula) (k u : Nat) (p : Oracle.Program) :=
  ∀ (W : World) (args : Env W),
    (∀ j ∈ a.fs, ∀ x, question W u (pairN W j x) ↔ question W j x) →
    ∃ y, Record W u (Oracle.encodeProgram p 0) y (loaded W k args) ∧
      ((S W args a ∧ y = 1) ∨ (¬S W args a ∧ y = 0))

theorem tests_of_computes {a k u p} (h : ComputesTest a k u p) : Tests a k u p := by
  intro W args y cols
  obtain ⟨z,r,b⟩ := h W args cols
  constructor
  · intro t
    rw [recordUnique W _ (loadedCoherent W k args) _ _ _ r _ t]
    exact b
  · intro g
    have e : y = z := by rcases b with ⟨h,rfl⟩|⟨h,rfl⟩ <;> simpa [h] using g
    exact e.symm ▸ r

theorem resultUnique (u : Nat) :
    D (.all 4 (.imp (.ex 2 (.conj (result u) (.equal (v 2) (v 4))))
      (.all 2 (.imp (result u) (.equal (v 2) (v 4)))))) := by
  apply prove
  intro W ρ
  simp [sAll,sImp,sEx,sAnd,sResult,sEq]
  intros
  apply recordUnique W _ (inputCoherent W _) u (ρ 0)
  all_goals assumption

theorem castPair (x y : Nat) : (PairData.pairT x y : N) = P w x y := by
  have h := (Std.triN x y (PairData.pairT x y)).mpr rfl
  have e := congrArg (Nat.cast : Nat → N) h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at e
  apply (twiceInj w).mp
  rw [e,P,← twice]
  ring

theorem fixedText (l : List Nat) :
    ∃ b d, Pack w false l.length b d (StringCodes.code l) ∧
      ∀ i : Nat, ∀ h : i < l.length, entry w b d i = (l[i]:N) := by
  induction l with
  | nil =>
    refine ⟨0,0,⟨0,0,?_,?_,?_⟩,?_⟩
    · intro i hi
      exact ((w.nn i).not_gt (by simpa using hi)).elim
    · simpa [StringCodes.code] using (remEntry w 0 0 0).le.antisymm (w.nn _) |>.symm
    · simpa using ((remEntry w 0 0 0).le.antisymm (w.nn _)).symm
    · simp
  | cons a l ih =>
    obtain ⟨b,d,⟨p,q,f,g,z⟩,h⟩ := ih
    let n : N := l.length
    obtain ⟨B,Q,b0,bs⟩ := shift w b d a n
    obtain ⟨s,t,s0,ss⟩ := shift w p q (StringCodes.code (a::l)) (n+1)
    simp only [List.length_cons,Nat.cast_succ]
    refine ⟨B,Q,⟨s,t,?_,s0.symm,?_⟩,?_⟩
    · intro i hi
      rw [zero_add,ss i hi]
      rcases splitN w i with rfl|⟨j,rfl⟩
      · change entry w s t 0 = P w (entry w B Q 0) (entry w p q 0) + 1
        rw [s0,b0,← g,StringCodes.code,StringCodes.cons,Nat.cast_add,Nat.cast_one,castPair,add_comm]
      · have hj : j < n := (w.discrete ..).mp ((ltNext w).mp hi)
        rw [bs j hj,ss j ((ltNext w).mpr hj.le)]
        simpa [Node] using f j hj
    · rw [ss n ((ltNext w).mpr le_rfl)]
      exact z
    · intro i hi
      cases i with
      | zero => simpa using b0
      | succ j =>
        have hj : j < l.length := Nat.lt_of_succ_lt_succ hi
        rw [Nat.cast_succ,bs j (by unfold n; exact_mod_cast hj),h j hj]
        rfl

structure Text (w : World) (p : Oracle.Program) where
  b : w.Num
  d : w.Num
  packed : Pack w false p.length b d (StringCodes.code (p.map Oracle.encodeInstr))
  get : ∀ (i : Nat) (op : Oracle.Instr), p[i]? = some op → (i:w.Num) < p.length ∧
    entry w b d i = Oracle.encodeInstr op

theorem textExists (p : Oracle.Program) : Nonempty (Text w p) := by
  obtain ⟨b,d,h,g⟩ := fixedText w (p.map Oracle.encodeInstr)
  rw [List.length_map] at h
  refine ⟨b,d,h,?_⟩
  intro i op e
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp e
  refine ⟨by exact_mod_cast hi,?_⟩
  rw [g i (by simpa), List.getElem_map]

namespace Text
variable {w} {p : Oracle.Program} (L : Text w p)
def line (u : Nat) (A : Table w) (t : w.Num) := A.runs u p.length L.b L.d t

theorem step {u : Nat} (A : Table w) (t : w.Num) (m : Nat) (op : Oracle.Instr)
    (code : p[m]? = some op) (pc : A.pc t = m) (r i j : w.Num) (hr : r < A.width)
    (unchangedRegs : ∀ k, k < A.width → k = r ∨ A.val t k = A.val (t+1) k)
    (eff : Effect w u (Oracle.encodeInstr op) (A.pc (t+1)) r i j (A.val t r) (A.val (t+1) r)) :
    L.line u A t := by
  obtain ⟨hm,g⟩ := L.get _ _ code
  refine ⟨_,_,r,i,j,_,_,?_,?_,rfl,hr,rfl,rfl,unchangedRegs,eff⟩
  · exact pc.trans_lt hm
  · change _ = entry w L.b L.d (A.pc t)
    rw [pc,g]

theorem finish {u : Nat} (A : Table w) (n : w.Num) (m : Nat) (init)
    (hw : 0 < A.width) (pc : A.pc 0 = 0) (initial : init A.width A.b A.d)
    (run : ∀ i, i < n → L.line u A i)
    (atEnd : A.pc n = m) (endCode : p[m]? = some (.ordinary .halt)) :
    Record w u (Oracle.encodeProgram p 0) (A.val n 0) init := by
  obtain ⟨hm,g⟩ := L.get _ _ endCode
  refine ⟨_,0,p.length,L.b,L.d,A.width,n,A.p,A.q,A.b,A.d,?_,L.packed,hw,pc.symm,initial,
    run,atEnd.trans_lt hm,?_,rfl⟩
  · simp [Oracle.encodeProgram,castPair]
  · change 0 = entry w L.b L.d (A.pc n)
    rw [atEnd,g]
    simp [Oracle.encodeInstr,Register.encodeInstr]

theorem incCast (r i : Nat) (W : World) :
    (Oracle.encodeInstr (.ordinary (.inc r i)) : W.Num) = inc W r i := by
  simp [Oracle.encodeInstr,Register.encodeInstr,castPair,inc,dbl,two_mul]
theorem decCast (r i j : Nat) (W : World) :
    (Oracle.encodeInstr (.ordinary (.dec r i j)) : W.Num) = br W false r i j := by
  simp [Oracle.encodeInstr,Register.encodeInstr,castPair,br,dbl,two_mul]
  ring
theorem queryCast (r i j : Nat) (W : World) :
    (Oracle.encodeInstr (.query r i j) : W.Num) = br W true r i j := by
  simp [Oracle.encodeInstr,castPair,br,dbl,two_mul]

variable {u : Nat} {A : Table w} {t : w.Num} {m r i j : Nat}
theorem increment (code : p[m]? = some (.ordinary (.inc r i))) (pc : A.pc t = m)
    (hr : (r:w.Num) < A.width)
    (frame : ∀ k, k < A.width → k = r ∨ A.val t k = A.val (t+1) k)
    (jump : A.pc (t+1) = i) (write : A.val (t+1) r = A.val t r + 1) : L.line u A t := by
  exact L.step A t _ _ code pc r 0 0 hr frame (.inl ⟨by rw [jump,incCast],write⟩)

theorem decrement (code : p[m]? = some (.ordinary (.dec r i j))) (pc : A.pc t = m)
    (hr : (r:w.Num) < A.width)
    (frame : ∀ k, k < A.width → k = r ∨ A.val t k = A.val (t+1) k)
    (outcome : (A.val t r = A.val (t+1) r + 1 ∧ A.pc (t+1) = i) ∨
      (A.val t r = 0 ∧ A.val (t+1) r = 0 ∧ A.pc (t+1) = j)) : L.line u A t := by
  exact L.step A t _ _ code pc r i j hr frame (.inr (.inl ⟨decCast ..,outcome⟩))

theorem query (code : p[m]? = some (.query r i j)) (pc : A.pc t = m)
    (hr : (r:w.Num) < A.width)
    (frame : ∀ k, k < A.width → A.val t k = A.val (t+1) k)
    (yes : question w u (A.val t r) → A.pc (t+1) = i)
    (no : ¬question w u (A.val t r) → A.pc (t+1) = j) : L.line u A t := by
  refine L.step A t _ _ code pc r i j hr (fun k hk => .inr (frame k hk))
    (.inr (.inr ⟨queryCast ..,(frame _ hr).symm,?_⟩))
  exact (Classical.em _).imp (fun h => ⟨h,yes h⟩) (fun h => ⟨h,no h⟩)

end Text
end
end PC2D1.FND05.RMOracleBounded

namespace PC2D1.FND05.RMOracleBounded
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function
open D03 hiding unchanged
open Arithmetic (zero succ add mul numeral)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Compiler
variable {w : World}
local notation "M" => w.Num
abbrev State (w : World) := Nat → w.Num
abbrev Pred (w : World) := State w → Prop

/- The two coordinates are elapsed and remaining iterations. Coefficients
can be nonstandard. Each register in a loop invariant has the form
a + elapsed*b + remaining*c, so no subtraction operation is needed. -/
def Linear (f : M → M → State w) :=
  ∀ j, ∃ a b c : M, ∀ i z, f i z j = a + i*b + z*c

def Closed (A : Pred w) :=
  ∀ (m : M) (f : M → M → State w), Linear f →
    A (f 0 m) →
    (∀ i z, i+(z+1) = m → A (f i (z+1)) → A (f (i+1) z)) →
    A (f m 0)

inductive Block where
  | go (b : Bool)
  | up (r : Nat)
  | down (r : Nat)
  | ask (r : Nat)
  | branch (test yes no : Block)
  | loop (r : Nat) (body : Block)
open Block

/-- Forward control flow from an entry predicate to two exit predicates.
A loop consumes its counter before entering the body. A true result
continues at the loop head, a false result leaves through the false exit.
Only loop heads require induction. -/
def Flow (w : World) (u : Nat) : Block → Pred w → Pred w → Pred w → Prop
  | go b,A,Y,Z => ∀ s, A s → (if b then Y else Z) s
  | up r,A,Y,_ => ∀ s, A s → Y (update s r (s r + 1))
  | down r,A,Y,Z => ∀ s, A s → (s r = 0 → Z s) ∧ ∀ z, s r = z+1 → Y (update s r z)
  | ask r,A,Y,Z => ∀ s, A s → (question w u (s r) → Y s) ∧ (¬question w u (s r) → Z s)
  | branch t y n,A,Y,Z => ∃ B C, Flow w u t A B C ∧ Flow w u y B Y Z ∧ Flow w u n C Y Z
  | loop r b,A,Y,Z => Closed A ∧ ∃ B, Flow w u (.down r) A B Y ∧ Flow w u b B A Z
termination_by c _ _ _ => (sizeOf c, match c with | .loop .. => 1 | _ => 0)
decreasing_by all_goals simp_wf; all_goals omega

/-- Preserve every such flow. Instantiation with actual reachability
will produce one history for the whole computation. -/
def Run (u : Nat) (c : Block) (s : State w) (b : Bool) (t : State w) :=
  ∀ A Y Z, Flow w u c A Y Z → A s → (if b then Y else Z) t

variable {u r : Nat} {s t v' : State w} {b : Bool} {c x y : Block}

theorem jump (b) : Run u (go b) s b s := by
  intro A Y Z h a
  rw [Flow] at h
  exact h s a

theorem incRun (r) : Run u (up r) s true (update s r (s r+1)) := by
  intro A Y Z h a
  rw [Flow] at h
  exact h s a

theorem decRun {z} (e : s r = z+1) : Run u (down r) s true (update s r z) := by
  intro A Y Z h a
  rw [Flow] at h
  exact (h s a).2 _ e

theorem zeroRun (e : s r = 0) : Run u (down r) s false s := by
  intro A Y Z h a
  rw [Flow] at h
  exact (h s a).1 e

theorem yesRun (h : Run u c s true t) (k : Run u x t b v') : Run u (branch c x y) s b v' := by
  intro A Y Z f a
  rw [Flow] at f
  obtain ⟨B,C,l,m,n⟩ := f
  exact k B Y Z m (h _ _ _ l a)

theorem noRun (h : Run u c s false t) (k : Run u y t b v') : Run u (branch c x y) s b v' := by
  intro A Y Z f a
  rw [Flow] at f
  obtain ⟨B,C,l,m,n⟩ := f
  exact k C Y Z n (h _ _ _ l a)

def seqB (x y : Block) := branch x y (go false)
theorem chain (h : Run u c s true t) (k : Run u x t b v') : Run u (seqB c x) s b v' :=
  yesRun h k

/-- Reachability at an internal time, testing only the standard finite set of
register positions below W. -/
structure Machine (w : World) where
  p : Oracle.Program
  L : Text w p
  u : Nat
  W : Nat
  init : State w

def Reach (a : Machine w) (pc : Nat) (s : State w) :=
  ∃ n p q B Q : M,
    0 = entry w p q 0 ∧ (pc:M) = entry w p q n ∧
    (∀ j : Nat, j < a.W → a.init j = row w a.W B Q 0 j ∧ s j = row w a.W B Q n j) ∧
    ∀ i, i < n → NextRow w a.u a.p.length a.L.b a.L.d a.W p q B Q i

/- Slots 0,1,2 hold the elapsed, remaining and original counts.
Slot 4 is the target address. Each register has four parameter slots
above 59 for its initial value and the three coefficients. -/
def endpoints : Nat → Formula
  | 0 => .equal zero zero
  | j+1 =>
    let k := 60+4*j
    .conj (endpoints j) (.conj (reg zero (numeral j) (v k))
      (reg (v 9) (numeral j)
        (add (add (v (k+1)) (mul (v 0) (v (k+2)))) (mul (v 1) (v (k+3))))))

def closeF (u W : Nat) :=
  Formula.disj (lt (v 2) (v 0))
    (.ex 1 (.conj (.equal (add (v 0) (v 1)) (v 2))
      (bind [9,10,11,12,13] (.conj (read (v 10) (v 11) zero zero)
        (.conj (read (v 10) (v 11) (v 9) (v 4))
          (.conj (endpoints W) (boundedAll true 14 (v 9) (transition u))))))))

theorem closePos (u W) : Pos (closeF u W) := by
  have p : Pos (endpoints W) := by
    induction W with
    | zero => exact .basic (.equal ..)
    | succ j ih => exact .both ih (.both (regP ..) (regP ..))
  exact .either (.basic (.cmp true ..)) (.ex _ (.both (.basic (.equal ..))
    (bindP _ (.both (.basic (readD ..)) (.both (.basic (readD ..))
      (.both p (.loop _ _ (by decide) (transitionP _))))))))

theorem sEndpoints (ρ : Env w) (W) :
    S w ρ (endpoints W) ↔ ∀ j : Nat, j < W →
      ρ (60+4*j) = row w (ρ 8) (ρ 12) (ρ 13) 0 j ∧
      ρ (60+4*j+1) + ρ 0 * ρ (60+4*j+2) + ρ 1 * ρ (60+4*j+3) =
        row w (ρ 8) (ρ 12) (ρ 13) (ρ 9) j := by
  induction W with
  | zero => simp [endpoints,sEq]
  | succ j ih =>
    rw [endpoints]
    simp only [sAnd,ih,reg,sRead,ea,D03.em,enumE,ev,ez,row]
    exact ⟨fun ⟨h,g⟩ i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (h i)
      (fun e => e.symm ▸ g),fun h => ⟨fun i hi => h i (by omega),h j (by omega)⟩⟩

theorem sClose (ρ : Env w) (u W) :
    S w ρ (closeF u W) ↔ ρ 2 < ρ 0 ∨ ∃ z, ρ 0 + z = ρ 2 ∧ ∃ n p q B Q : M,
      0 = entry w p q 0 ∧ ρ 4 = entry w p q n ∧
      (∀ j : Nat, j < W →
        ρ (60+4*j) = row w (ρ 8) B Q 0 j ∧
        ρ (60+4*j+1) + ρ 0 * ρ (60+4*j+2) + z * ρ (60+4*j+3) = row w (ρ 8) B Q n j) ∧
      ∀ i, i < n → NextRow w u (ρ 5) (ρ 6) (ρ 7) (ρ 8) p q B Q i := by
  have high (i j : Nat) (h : j < 60) : 60+i ≠ j := by omega
  have aux (i j k : Nat) (h : j < 60) : 60+i+k ≠ j := by omega
  simp [closeF,bind,sEx,sAnd,sOr,sEq,sRead,sLt,ea,sEndpoints,sTransition,
    sLoop _ _ 14 9 _ (by decide),update_of_ne (high _ 1 (by decide)),
    update_of_ne (high _ 9 (by decide)),update_of_ne (high _ 10 (by decide)),
    update_of_ne (high _ 11 (by decide)),update_of_ne (high _ 12 (by decide)),
    update_of_ne (high _ 13 (by decide)),
    update_of_ne (aux _ 9 _ (by decide)),update_of_ne (aux _ 10 _ (by decide)),
    update_of_ne (aux _ 11 _ (by decide)),update_of_ne (aux _ 12 _ (by decide)),
    update_of_ne (aux _ 13 _ (by decide))]

/-- Internal induction on existence of a valid history with prescribed
initial and final rows. The duration of this history is existential. -/
theorem reachClosed (a : Machine w) (pc : Nat) : Closed (Reach a pc) := by
  intro m f lin base step
  choose x y z e using lin
  let ρ : Env w := fun j =>
    if j < 60 then
      match j with
      | 2 => m
      | 4 => pc
      | 5 => a.p.length
      | 6 => a.L.b
      | 7 => a.L.d
      | 8 => a.W
      | _ => 0
    else
      let k := (j-60)/4
      match (j-60)%4 with
      | 0 => a.init k
      | 1 => x k
      | 2 => y k
      | _ => z k
  let H := fun i => m < i ∨ ∃ d, i+d = m ∧ Reach a pc (f i d)
  have repH (i : M) : S w (update ρ 0 i) (closeF a.u a.W) ↔ H i := by
    have t (j : Nat) : update ρ 0 i (60+4*j) = a.init j ∧
        update ρ 0 i (60+4*j+1) = x j ∧ update ρ 0 i (60+4*j+2) = y j ∧
        update ρ 0 i (60+4*j+3) = z j := by
      simp only [update_of_ne (by omega : 60+4*j ≠ 0), update_of_ne (by omega : 60+4*j+1 ≠ 0),
        update_of_ne (by omega : 60+4*j+2 ≠ 0), update_of_ne (by omega : 60+4*j+3 ≠ 0)]
      simp [ρ,show 60+4*j+1-60 = 4*j+1 by omega,show 60+4*j+2-60 = 4*j+2 by omega,
        show 60+4*j+3-60 = 4*j+3 by omega,Nat.mul_add_div (by decide : 0 < 4)]
      grind
    rw [sClose]
    simp only [H,Reach,e,(t _).1,(t _).2.1,(t _).2.2.1,(t _).2.2.2]
    rfl
  have h := ind w ρ 0 (closePos a.u a.W) H repH (.inr ⟨m,zero_add _,base⟩) (by
    intro i ih
    rcases lt_or_ge m (i+1) with g|g
    · exact .inl g
    have l := (w.discrete ..).mp g
    obtain ⟨d,hd,k⟩ := ih.resolve_left l.not_gt
    rcases splitN w d with rfl|⟨q,rfl⟩
    · rw [add_zero] at hd; exact (l.ne hd).elim
    exact .inr ⟨q,by rw [← hd]; ring,step _ _ hd k⟩) m
  obtain ⟨d,g,k⟩ := h.resolve_left (lt_irrefl _)
  obtain rfl : d = 0 := add_left_cancel (g.trans (add_zero m).symm)
  exact k

theorem appendRow (b d l : M) (s : State w) (W : Nat) :
    ∃ B Q, (∀ i, i < l → entry w B Q i = entry w b d i) ∧
      ∀ j : Nat, j < W → entry w B Q (l+j) = s j := by
  induction W with
  | zero => exact ⟨b,d,fun _ _ => rfl,by simp⟩
  | succ W ih =>
    obtain ⟨b',d',e,g⟩ := ih
    obtain ⟨B,Q,h,k⟩ := push w b' d' (l+W) (s W)
    refine ⟨B,Q,fun i hi => (h i (hi.trans_le (le_add_of_nonneg_right (w.nn _)))).trans (e i hi),?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact (h _ (add_lt_add_right (by exact_mod_cast lt) _)).trans (g j lt)
    exact k

theorem start (a : Machine w) : Reach a 0 a.init := by
  obtain ⟨B,Q,_,h⟩ := appendRow 0 0 (0:w.Num) a.init a.W
  obtain ⟨p,q,_,g⟩ := push w 0 0 0 0
  refine ⟨0,p,q,B,Q,g.symm,by simp [g],?_,fun i hi => ((w.nn i).not_gt hi).elim⟩
  intro j hj
  simp [row,← h j hj]

theorem preserve {u : Nat} {l b d W p q B Q p' q' B' Q' i : M}
    (h : NextRow w u l b d W p q B Q i)
    (hp : ∀ t, t ≤ i+1 → entry w p' q' t = entry w p q t)
    (hr : ∀ t, t ≤ i+1 → ∀ j, j < W → row w W B' Q' t j = row w W B Q t j) :
    NextRow w u l b d W p' q' B' Q' i := by
  obtain ⟨c,m,r,x,y,z,v',k,g,e,lt,f,F,a,h⟩ := h
  have li := le_add_of_nonneg_right (a := i) (w.nn 1)
  refine ⟨c,m,r,x,y,z,v',?_⟩
  rw [hp i li,hp _ le_rfl,hr i li _ lt,hr _ le_rfl _ lt]
  exact ⟨k,g,e,lt,f,F,fun j hj => by rw [hr i li _ hj,hr _ le_rfl _ hj]; exact a j hj,h⟩

theorem reachStep {a : Machine w} {m n r : Nat} {op : Oracle.Instr}
    (code : a.p[m]? = some op) (hr : r < a.W) (h : Reach a m s)
    (frame : ∀ j, j < a.W → j ≠ r → s j = t j)
    (eff : ∃ i j, Effect w a.u (Oracle.encodeInstr op) n r i j (s r) (t r)) : Reach a n t := by
  obtain ⟨l,p,q,B,Q,p0,pc,g,hist⟩ := h
  obtain ⟨p',q',hp,hn⟩ := push w p q (l+1) n
  obtain ⟨B',Q',hb,ht⟩ := appendRow B Q ((l+1)*a.W) t a.W
  have pp (i) (hi : i ≤ l) := hp i ((ltNext w).mpr hi)
  have rr (i) (hi : i ≤ l) (j : M) (hj : j < a.W) :
      row w a.W B' Q' i j = row w a.W B Q i j := by
    apply hb
    rw [add_mul,one_mul]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hi (w.nn _)) hj
  have last (j : Nat) (hj : j < a.W) :
      row w a.W B' Q' l j = s j :=
    (rr _ le_rfl _ (by exact_mod_cast hj)).trans (g j hj).2.symm
  refine ⟨l+1,p',q',B',Q',p0.trans (pp _ (w.nn _)).symm,hn.symm,?_,?_⟩
  · intro j hj
    exact ⟨(g j hj).1.trans (rr _ (w.nn _) _ (by exact_mod_cast hj)).symm,(ht j hj).symm⟩
  intro i hi
  rcases below w hi with k|he
  · exact preserve (hist _ k) (fun i hi => pp i (hi.trans ((w.discrete ..).mpr k)))
      (fun i hi => rr i (hi.trans ((w.discrete ..).mpr k)))
  subst i
  obtain ⟨x,y,e⟩ := eff
  let A : Table w := ⟨a.W,p',q',B',Q'⟩
  refine a.L.step A l m op code ((pp l le_rfl).trans pc.symm) r x y
    (by change (r:M) < a.W; exact_mod_cast hr) ?_ ?_
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := belowCast w z a.W hz
    by_cases k : j = r
    · exact .inl (by rw [k])
    exact .inr ((last j hj).trans ((frame j hj k).trans (ht j hj).symm))
  · change Effect w _ _ (entry w p' q' (l+1)) _ _ _ (row w _ B' Q' l _) (entry w B' Q' _)
    rwa [hn,last r hr,ht r hr]

def Placed (p : Oracle.Program) (m : Nat) (l : Oracle.Program) :=
  ∀ i op, l[i]? = some op → p[m+i]? = some op

theorem placedAppend {p l q : Oracle.Program} {m} (h : Placed p m (l++q)) :
    Placed p m l ∧ Placed p (m+l.length) q := by
  constructor
  · intro i op hi
    have k := (List.getElem?_eq_some_iff.mp hi).choose
    exact h i op (by rwa [List.getElem?_append_left k])
  · intro i op hi
    rw [add_assoc]
    refine h _ _ ?_
    rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem placedOne {p : Oracle.Program} {m op} (h : Placed p m [op]) : p[m]? = some op :=
  h 0 op rfl

def width : Block → Nat
  | go _ => 1
  | up r | down r | ask r => r+1
  | branch c x y => max (width c) (max (width x) (width y))
  | loop r c => max (r+1) (width c)

def layout : Block → Nat → Nat → Nat → Oracle.Program
  | go b,_,i,j => let k := if b then i else j; [.query 0 k k]
  | up r,_,i,_ => [.ordinary (.inc r i)]
  | down r,_,i,j => [.ordinary (.dec r i j)]
  | ask r,_,i,j => [.query r i j]
  | loop r c,m,i,j => [.ordinary (.dec r (m+1) i)] ++ layout c (m+1) m j
  | branch c x y,m,i,j =>
    let a := m + (layout c m 0 0).length
    let b := a + (layout x a i j).length
    layout c m a b ++ (layout x a i j ++ layout y b i j)

theorem layoutLength (c : Block) (m i j) :
    (layout c m i j).length = (layout c 0 0 0).length := by
  induction c generalizing m i j with
  | branch c x y hc hx hy =>
    simp only [layout,List.length_append]
    simp only [hc,hx,hy]
  | loop r c hc =>
    simp only [layout,List.length_append]
    simp only [hc,List.length_cons,List.length_nil]
  | _ => rfl

theorem downFlow (a : Machine w) (m i j r : Nat)
    (hr : r < a.W) (code : a.p[m]? = some (.ordinary (.dec r i j))) :
    Flow w a.u (.down r) (Reach a m) (Reach a i) (Reach a j) := by
  rw [Flow]
  intro s h
  constructor
  · intro g
    refine reachStep code hr h (fun _ _ _ => rfl) ⟨i,j,.inr (.inl ⟨Text.decCast ..,?_⟩)⟩
    exact .inr ⟨g,g,rfl⟩
  · intro z e
    refine reachStep code hr h (fun k _ hk => (update_of_ne hk _ _).symm)
      ⟨i,j,.inr (.inl ⟨Text.decCast ..,.inl ⟨?_,rfl⟩⟩)⟩
    simpa

theorem layoutFlow (a : Machine w) (c : Block) (m i j)
    (hw : width c ≤ a.W) (h : Placed a.p m (layout c m i j)) :
    Flow w a.u c (Reach a m) (Reach a i) (Reach a j) := by
  induction c generalizing m i j with
  | go b =>
    rw [Flow]
    intro s g
    have code := placedOne (show Placed a.p m [.query 0 (if b then i else j) (if b then i else j)] from h)
    have k : Reach a (if b then i else j) s := by
      refine reachStep code (r:=0) hw g (fun _ _ _ => rfl)
        ⟨_,_,.inr (.inr ⟨Text.queryCast ..,rfl,?_⟩)⟩
      exact (Classical.em _).imp (fun e => ⟨e,rfl⟩) (fun e => ⟨e,rfl⟩)
    cases b <;> exact k
  | up r =>
    rw [Flow]
    intro s g
    rw [layout] at h
    exact reachStep (placedOne h) (r:=r) hw g (fun k _ hk => (update_of_ne hk _ _).symm)
      ⟨0,0,.inl ⟨Text.incCast ..,by simp⟩⟩
  | down r => exact downFlow a m i j r hw (placedOne h)
  | ask r =>
    rw [Flow]
    intro s g
    rw [layout] at h
    constructor
    · exact fun e => reachStep (placedOne h) (r:=r) hw g (fun _ _ _ => rfl)
        ⟨i,j,.inr (.inr ⟨Text.queryCast ..,rfl,.inl ⟨e,rfl⟩⟩)⟩
    · exact fun e => reachStep (placedOne h) (r:=r) hw g (fun _ _ _ => rfl)
        ⟨i,j,.inr (.inr ⟨Text.queryCast ..,rfl,.inr ⟨e,rfl⟩⟩)⟩
  | loop r c ih =>
    rw [Flow]
    rw [layout] at h
    obtain ⟨g,k⟩ := placedAppend h
    exact ⟨reachClosed a m,_,downFlow a m (m+1) i r (max_le_iff.mp hw).1 (placedOne g),
      ih _ _ _ (max_le_iff.mp hw).2 k⟩
  | branch c x y hc hx hy =>
    rw [Flow]
    simp only [width,max_le_iff] at hw
    simp only [layout] at h
    obtain ⟨g,k⟩ := placedAppend h
    rw [layoutLength c m,← layoutLength c m 0 0] at k
    obtain ⟨e,f⟩ := placedAppend k
    exact ⟨_,_,hc _ _ _ hw.1 g,hx _ _ _ hw.2.1 e,hy _ _ _ hw.2.2 f⟩

theorem runLoop {m : M} {f : M → M → State w} (lin : Linear f)
    (initial : f 0 m = s)
    (step : ∀ i z, i+(z+1) = m → ∃ d, f i (z+1) r = d+1 ∧
      (Run u c (update (f i (z+1)) r d) true (f (i+1) z) ∨
       (b = false ∧ Run u c (update (f i (z+1)) r d) false t)))
    (last : (f m 0 r = 0 ∧ b = true ∧ f m 0 = t) ∨
      ∃ d, f m 0 r = d+1 ∧ b = false ∧ Run u c (update (f m 0) r d) false t) :
    Run u (loop r c) s b t := by
  intro A Y Z h g
  rw [Flow] at h
  obtain ⟨cl,B,dn,body⟩ := h
  rw [Flow] at dn
  by_contra ne
  have stop (e : b = false) : ¬Z t := by simpa [e] using ne
  have k : A (f m 0) := by
    refine cl m f lin (initial.symm ▸ g) ?_
    intro i z a ih
    obtain ⟨d,e,o⟩ := step i z a
    have hd := (dn _ ih).2 d e
    rcases o with l|⟨l,n⟩
    · exact l _ _ _ body hd
    · exact (stop l (n _ _ _ body hd)).elim
  rcases last with ⟨a,e,l⟩|⟨d,a,e,l⟩
  · apply ne
    rw [e,← l]
    exact (dn _ k).1 a
  · exact stop e (l _ _ _ body ((dn _ k).2 _ a))

theorem linConst (s : State w) : Linear (fun _ _ => s) :=
  fun j => ⟨s j,0,0,by simp⟩
theorem linWrite {f : M → M → State w} (l : Linear f) (r : Nat)
    (a b c : M) : Linear (fun i z => update (f i z) r (a+i*b+z*c)) := by
  intro j
  by_cases h : j = r
  · exact ⟨a,b,c,by simp [h]⟩
  simpa [h] using l j
theorem linRem {f : M → M → State w} (l : Linear f) (r : Nat) (a : M) :
    Linear (fun i z => update (f i z) r (a+z)) := by
  simpa using linWrite l r a 0 1
theorem linAcc {f : M → M → State w} (l : Linear f) (r : Nat) (a b : M) :
    Linear (fun i z => update (f i z) r (a+i*b)) := by
  simpa using linWrite l r a b 0
theorem linCounter {f : M → M → State w} (l : Linear f) (r : Nat) :
    Linear (fun i z => update (f i z) r z) := by
  simpa using linRem l r 0

theorem countdown {f : M → M → State w} (lin : Linear f)
    (init : f 0 (s r) = s) (val : ∀ i z, f i z r = z)
    (step : ∀ i z, Run u c (update (f i (z+1)) r z) true (f (i+1) z)) :
    Run u (loop r c) s true (f (s r) 0) :=
  runLoop lin init (fun i z _ => ⟨z,val ..,.inl (step i z)⟩) (.inl ⟨val ..,rfl,rfl⟩)

def clear (r : Nat) := loop r (go true)

theorem clearRun (r) : Run u (clear r) s true (update s r 0) :=
  countdown (linCounter (linConst s) r) (by simp) (by simp)
    (by intros; simp; exact jump _)

def move (r d : Nat) := loop r (up d)

theorem moveRun {d} (e : r ≠ d) :
    Run u (move r d) s true (update (update s d (s d+s r)) r 0) := by
  have k := countdown (u:=u) (r:=r) (s:=s) (c:=up d)
    (linCounter (linAcc (linConst s) d (s d) 1) r)
    (by simp) (by simp) (by
      intro i z
      simpa [e.symm,update_comm e.symm,add_assoc] using
        (incRun (u:=u) (s:=update (update s d (s d+i)) r z) d))
  simpa [move] using k

def copyAdd (r d a : Nat) := seqB (loop r (seqB (up d) (up a))) (move a r)

theorem copyRun {d a} (rd : r ≠ d) (ra : r ≠ a) (da : d ≠ a) (ha : s a = 0) :
    Run u (copyAdd r d a) s true (update s d (s d+s r)) := by
  have ea : update s a 0 = s := by rw [← ha,update_eq_self]
  have k := countdown (u:=u) (r:=r) (s:=s) (c:=seqB (up d) (up a))
    (linCounter (linAcc (linAcc (linConst s) d (s d) 1) a 0 1) r)
    (by simp [ea]) (by simp) (by
      intro i z
      simp only [zero_add,mul_one,update_idem]
      apply chain (incRun _)
      simpa [rd.symm,ra.symm,da,da.symm,update_comm rd.symm,update_comm ra.symm,
        update_comm da.symm,add_assoc] using
        (incRun (u:=u) (s:=update (update (update s d (s d+i+1)) a i) r z) a))
  refine chain k ?_
  simpa [rd,ra,da,rd.symm,ra.symm,da.symm,update_comm rd.symm,update_comm ra.symm,
    update_comm da,ea] using
    (moveRun (s:=update (update (update s d (s d+s r)) a (s r)) r 0) (u:=u) ra.symm)

def Clean (s : State w) (k : Nat) := ∀ j, k ≤ j → s j = 0

theorem Clean.write {k r : Nat} (h : Clean s k) (hr : r < k) (v : M) :
    Clean (update s r v) k :=
  fun j hj => (update_of_ne (show j ≠ r by omega) _ _).trans (h _ hj)

theorem Clean.next {k : Nat} (h : Clean s k) : Clean s (k+1) :=
  fun j hj => h j (by omega)

def Below (σ : Nat → Nat) (d : Nat) := ∀ i, σ i < d
theorem Below.mono {σ d k} (h : Below σ d) (e : d ≤ k) : Below σ k :=
  fun i => lt_of_lt_of_le (h i) e

theorem Below.env {σ d} (h : Below σ d) (s : State w) (v : M) :
    update s d v ∘ σ = s ∘ σ :=
  funext fun i => update_of_ne (h i).ne _ _

theorem restored {r d : Nat} {y : M} (h : s r = 0) (k : r ≠ d) :
    update (update s d y) r 0 = update s d y := by
  rw [update_comm k.symm,← h,update_eq_self]

/-- Accumulate the term into register d. Variables use registers below
d, and all temporaries from k onward are initially zero and restored. -/
def ArithmeticBlock (a : Tm) :=
  ∀ (σ : Nat → Nat) (d k : Nat), Below σ d → d < k →
    ∃ c : Block, ∀ (w : World) (u : Nat) (s : State w), Clean s k →
      Run u c s true (update s d (s d + E w (s ∘ σ) a))

theorem plusBlock {a b : Tm} (ha : ArithmeticBlock a) (hb : ArithmeticBlock b) :
    ArithmeticBlock (add a b) := by
  intro σ d k low dk
  obtain ⟨x,hx⟩ := ha σ d k low dk
  obtain ⟨y,hy⟩ := hb σ d k low dk
  refine ⟨seqB x y,fun W u s h => chain (hx W u s h) ?_⟩
  simpa [low.env,ea,add_assoc] using hy W u _ (h.write dk (s d + E W (s ∘ σ) a))

theorem timesBlock {a b : Tm} (ha : ArithmeticBlock a) (hb : ArithmeticBlock b) :
    ArithmeticBlock (mul a b) := by
  intro σ d k low dk
  have lk := low.mono dk.le
  obtain ⟨x,hx⟩ := ha σ k (k+1) lk (by omega)
  obtain ⟨y,hy⟩ := hb σ d (k+1) low (by omega)
  refine ⟨seqB x (loop k y),?_⟩
  intro W u s h
  let m := E W (s ∘ σ) a
  let n := E W (s ∘ σ) b
  have e := h k le_rfl
  have first : Run u x s true (update s k m) := by simpa [e,m] using hx W u s h.next
  apply chain first
  have run := countdown (s:=update s k m) (u:=u) (c:=y) (r:=k)
    (linCounter (linAcc (linConst s) d (s d) n) k)
    (by simp) (by simp) (by
      intro i z
      rw [update_idem]
      have g := hy W u _ ((h.next.write (show d < k+1 by omega) (s d+i*n)).write
        (show k < k+1 by omega) z)
      simpa [lk.env,low.env,dk.ne,update_comm dk.ne',add_mul,add_assoc,n] using g)
  simpa [m,n,D03.em,restored e dk.ne'] using run

theorem termBlock (a : Tm) : ArithmeticBlock a := by
  induction a with
  | var i =>
    intro σ d k low dk
    have hi := low i
    refine ⟨copyAdd (σ i) d k,fun W u s h => ?_⟩
    change Run u _ s true (update s d (s d + E W (s ∘ σ) (v i)))
    rw [ev]
    exact copyRun hi.ne (by omega) dk.ne (h k le_rfl)
  | @func n op args ih =>
    cases op with
    | zero =>
      have e : args = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [e]
      change ArithmeticBlock zero
      intro σ d k low dk
      refine ⟨go true,fun W u s h => ?_⟩
      simp
      exact jump _
    | succ =>
      have e : FirstOrder.Language.Term.func (L := Arithmetic.lang []) Arithmetic.Op.succ args =
          succ (args 0) := by
        unfold succ
        congr 1
        exact funext fun i => congrArg args (Subsingleton.elim _ _)
      rw [e]
      intro σ d k low dk
      obtain ⟨c,g⟩ := ih 0 σ d k low dk
      refine ⟨seqB c (up d),fun W u s h => chain (g W u s h) ?_⟩
      simpa [add_assoc] using incRun (u:=u) (s:=update s d (s d + E W (s ∘ σ) (args 0))) d
    | add =>
      have e : args = fun i => if i.val = 0 then args 0 else args 1 := by
        funext i
        by_cases h : i.val = 0
        · rw [ite_eq_left h,show i = 0 from Fin.ext h]
        · rw [ite_eq_right h,show i = 1 from Fin.ext (by simp; omega)]
      exact (congrArg (fun f => ArithmeticBlock (FirstOrder.Language.Term.func
        (L:=Arithmetic.lang []) Arithmetic.Op.add f)) e).mpr (plusBlock (ih 0) (ih 1))
    | mul =>
      have e : args = fun i => if i.val = 0 then args 0 else args 1 := by
        funext i
        by_cases h : i.val = 0
        · rw [ite_eq_left h,show i = 0 from Fin.ext h]
        · rw [ite_eq_right h,show i = 1 from Fin.ext (by simp; omega)]
      exact (congrArg (fun f => ArithmeticBlock (FirstOrder.Language.Term.func
        (L:=Arithmetic.lang []) Arithmetic.Op.mul f)) e).mpr (timesBlock (ih 0) (ih 1))

def cleanup (r : Nat) (b : Bool) := seqB (clear r) (go b)
def reset (r d : Nat) (b : Bool) := seqB (clear d) (cleanup r b)
def leCode (r d : Nat) := branch (loop r (down d)) (reset r d true) (reset r d false)

theorem cleanRun {r} (h : s r = 0) (z : M) (b : Bool) :
    Run u (cleanup r b) (update s r z) b s := by
  unfold cleanup
  apply chain (clearRun _)
  rw [update_idem,← h,update_eq_self]
  exact jump _

theorem resetRun {r d} (rd : r ≠ d) (hr : s r = 0) (hd : s d = 0) (x y : M) (b) :
    Run u (reset r d b) (update (update s r x) d y) b s := by
  unfold reset
  apply chain (clearRun _)
  rw [update_idem,restored hd rd.symm]
  exact cleanRun hr x b

theorem compareRun {r d} (rd : r ≠ d) (hr : s r = 0) (hd : s d = 0)
    (a b m : M) (o : Bool) (out : (a = 0 ∧ o = true) ∨ (0 < a ∧ b = 0 ∧ o = false)) :
    Run u (leCode r d) (update (update s r (a+m)) d (b+m)) o s := by
  let f := fun (_ z : M) => update (update s r (a+z)) d (b+z)
  have step (i z : M) (e : i+(z+1) = m) : ∃ y, f i (z+1) r = y+1 ∧
      Run u (down d) (update (f i (z+1)) r y) true (f (i+1) z) := by
    refine ⟨a+z,by simp [f,rd,add_assoc],?_⟩
    simp only [f,update_comm rd.symm,update_idem]
    have g := decRun (u:=u) (r:=d) (s:=update (update s r (a+z)) d (b+(z+1)))
      (z:=b+z) (by simp [add_assoc])
    simpa using g
  have l : Linear f := linRem (linRem (linConst s) r a) d b
  unfold leCode
  rcases out with ⟨rfl,rfl⟩|⟨ha,rfl,rfl⟩
  · refine yesRun (t:=f m 0) (runLoop (m:=m) l rfl ?_ (.inl ⟨by simp [f,rd],rfl,rfl⟩))
      (resetRun rd hr hd _ _ _)
    intro i z e
    obtain ⟨y,g,h⟩ := step i z e
    exact ⟨y,g,.inl h⟩
  · obtain ⟨y,rfl⟩ := (splitN w a).resolve_left ha.ne'
    refine noRun (t:=update (update s r y) d 0)
      (runLoop (m:=m) l rfl ?_ (.inr ⟨y,by simp [f,rd],rfl,?_⟩)) (resetRun rd hr hd _ _ _)
    · intro i z e
      obtain ⟨v,g,h⟩ := step i z e
      exact ⟨v,g,.inl h⟩
    · simp only [f,add_zero,update_comm rd.symm,update_idem]
      exact zeroRun (by simp)

def Decides (u : Nat) (c : Block) (s : State w) (P : Prop) :=
  (P → Run u c s true s) ∧ (¬P → Run u c s false s)

theorem compareCorrect {r d} (rd : r ≠ d) (hr : s r = 0) (hd : s d = 0) (x y : M) :
    (x ≤ y → Run u (leCode r d) (update (update s r x) d y) true s) ∧
    (¬x ≤ y → Run u (leCode r d) (update (update s r x) d y) false s) := by
  constructor
  · intro h
    obtain ⟨z,rfl⟩ := w.diff h
    simpa [add_comm z x] using compareRun (u:=u) rd hr hd 0 z x true (.inl ⟨rfl,rfl⟩)
  · intro h
    obtain ⟨z,e⟩ := w.diff (le_of_not_ge h)
    have g : 0 < z := (w.nn z).lt_of_ne (by intro f; rw [← f,add_zero] at e; exact h e.ge)
    subst x
    simpa [add_comm z y] using compareRun (u:=u) rd hr hd z 0 y false (.inr ⟨g,rfl,rfl⟩)

def Columns (w : World) (u : Nat) (a : Formula) :=
  ∀ j ∈ a.fs, ∀ x, question w u (pairN w j x) ↔ question w j x

def Check (a : Formula) :=
  ∀ (σ : Nat → Nat) (k : Nat), Below σ k →
    ∃ c : Block, ∀ (w : World) (u : Nat) (s : State w), Clean s k → Columns w u a →
      Decides u c s (S w (s ∘ σ) a)

theorem leBlock (a b : Tm) : Check (le a b) := by
  intro σ k low
  have low' := low.mono (Nat.le_succ k)
  obtain ⟨x,hx⟩ := termBlock a σ k (k+1) low (by omega)
  obtain ⟨y,hy⟩ := termBlock b σ (k+1) (k+2) low' (by omega)
  refine ⟨seqB x (seqB y (leCode k (k+1))),?_⟩
  intro W u s h _
  have e := h k le_rfl
  have g := h (k+1) (by omega)
  let v := E W (s ∘ σ) a
  have first : Run u x s true (update s k v) := by simpa [v,e] using hx W u s h.next
  have second : Run u y (update s k v) true (update (update s k v) (k+1) (E W (s ∘ σ) b)) := by
    simpa [low.env,g] using hy W u _ (h.next.next.write (r:=k) (by omega) v)
  have cmp := compareCorrect (u:=u) (by omega : k ≠ k+1) e g v (E W (s ∘ σ) b)
  rw [sLe]
  exact ⟨fun p => chain first (chain second (cmp.1 p)),fun p => chain first (chain second (cmp.2 p))⟩

theorem Columns.restrict {a b : Formula} (h : Columns w u b) (k : a.fs ⊆ b.fs) : Columns w u a :=
  fun j hj => h j (k hj)

theorem memBlock (a : Tm) (j : Nat) : Check (.mem a j) := by
  intro σ k low
  obtain ⟨x,hx⟩ := termBlock (pair (numeral j) a) σ k (k+1) low (by omega)
  refine ⟨seqB x (branch (ask k) (cleanup k true) (cleanup k false)),?_⟩
  intro W u s h cols
  let m := pairN W j (E W (s ∘ σ) a)
  have e := h k le_rfl
  have first : Run u x s true (update s k m) := by simpa [m,ep,enumE,e] using hx W u s h.next
  have g : question W u ((update s k m) k) ↔ S W (s ∘ σ) (.mem a j) := by
    rw [update_self,sMem]
    exact cols j (by simp [Formula.fs]) _
  constructor
  · intro t
    refine chain first (yesRun (t:=update s k m) ?_ (cleanRun e m true))
    intro A Y Z f p
    rw [Flow] at f
    exact (f _ p).1 (g.mpr t)
  · intro t
    refine chain first (noRun (t:=update s k m) ?_ (cleanRun e m false))
    intro A Y Z f p
    rw [Flow] at f
    exact (f _ p).2 (mt g.mp t)

theorem negBlock {a} (ha : Check a) : Check a.neg := by
  intro σ k low
  obtain ⟨x,hx⟩ := ha σ k low
  refine ⟨branch x (go false) (go true),?_⟩
  intro W u s h cols
  have g := hx W u s h cols
  rw [sNeg]
  exact ⟨fun p => noRun (g.2 p) (jump _),fun p => yesRun (g.1 (not_not.mp p)) (jump _)⟩

theorem impBlock {a b} (ha : Check a) (hb : Check b) : Check (.imp a b) := by
  intro σ k low
  obtain ⟨x,hx⟩ := ha σ k low
  obtain ⟨y,hy⟩ := hb σ k low
  refine ⟨branch x y (go true),?_⟩
  intro W u s h cols
  have g := hx W u s h (cols.restrict Finset.subset_union_left)
  have l := hy W u s h (cols.restrict Finset.subset_union_right)
  rw [sImp]
  constructor
  · intro p
    by_cases e : S W (s ∘ σ) a
    · exact yesRun (g.1 e) (l.1 (p e))
    · exact noRun (g.2 e) (jump _)
  · intro p
    exact yesRun (g.1 (Classical.byContradiction (fun e => p (fun q => (e q).elim))))
      (l.2 (fun e => p (fun _ => e)))

theorem transfer {a b} (ha : Check a) (fs : a.fs ⊆ b.fs)
    (h : ∀ (W : World) ρ, S W ρ a ↔ S W ρ b) : Check b := by
  intro σ k low
  obtain ⟨x,hx⟩ := ha σ k low
  refine ⟨x,?_⟩
  intro W u s g cols
  rw [← h]
  exact hx _ _ _ g (cols.restrict fs)

theorem leFS (a b : Tm) : (le a b).fs = ∅ := by
  simp [le,Arithmetic.le,HilbertSyntax.Formula.ex,ofArithmetic,Formula.fs]

theorem eqBlock (a b : Tm) : Check (.equal a b) := by
  refine transfer (negBlock (impBlock (leBlock a b) (negBlock (leBlock b a)))) ?_ ?_
  · simp [Formula.fs,leFS]
  intro W ρ
  simp [sNeg,sImp,sLe,sEq,le_antisymm_iff]

def mentions (j : Nat) : Formula → Prop
  | .equal .. => False
  | .mem _ u => u = 2*j
  | .setEq u v => u = 2*j ∨ v = 2*j
  | .neg a | .all _ a | .allSet _ a => mentions j a
  | .imp a b => mentions j a ∨ mentions j b

theorem mentionsAlpha (j : Nat) (a : Formula) (xs us : List Nat) :
    mentions j (a.alphaCode xs us) ↔ j ∈ a.fs ∧ j ∉ us := by
  have leaf (us : List Nat) (u : Nat) : FOL.Formula.leafCode us u = 2*j ↔ j = u ∧ j ∉ us := by
    unfold FOL.Formula.leafCode
    split <;> grind
  induction a generalizing xs us <;> simp only [Formula.alphaCode,mentions,Formula.fs,
    Finset.mem_singleton,Finset.mem_insert,Finset.mem_erase,Finset.notMem_empty,Finset.mem_union,
    List.mem_cons, *] <;> grind

theorem alphaBlock {a b} (ha : Check a) (e : a.Alpha b) : Check b := by
  apply transfer ha
  · intro j h
    have g := (mentionsAlpha j a [] []).mpr ⟨h,by simp⟩
    rw [show a.alphaCode [] [] = b.alphaCode [] [] from e] at g
    exact ((mentionsAlpha ..).mp g).1
  intro W ρ
  exact W.alpha (RMLogic.Derivation.substCongr a b _ _ _ _ e (by intros; rfl) (by intros; rfl))

def every (r : Nat) (c : Block) := loop r (branch c (go true) (cleanup r false))

/-- Check values in descending order. Given a counterexample x, induct
only through the part above x. Any earlier failure also exits with
all scratch registers reset. -/
theorem everyRun {P : M → Prop} (e : s r = 0) (m : M)
    (test : ∀ v : M, Decides u c (update s r v) (P v)) :
    ((∀ v, v < m → P v) → Run u (every r c) (update s r m) true s) ∧
    (¬(∀ v, v < m → P v) → Run u (every r c) (update s r m) false s) := by
  constructor
  · intro g
    refine runLoop (m:=m) (linCounter (linConst s) r) rfl ?_
      (.inl ⟨by simp,rfl,by rw [← e,update_eq_self]⟩)
    intro i z h
    refine ⟨z,by simp,.inl ?_⟩
    rw [update_idem]
    have lt : z < m := by
      rw [← h]
      exact (w.discrete ..).mp (le_add_of_nonneg_left (w.nn i))
    exact yesRun ((test z).1 (g z lt)) (jump _)
  · intro g
    obtain ⟨x,f⟩ := not_forall.mp g
    obtain ⟨lt,bad⟩ := not_imp.mp f
    obtain ⟨n,eq⟩ := w.diff ((w.discrete ..).mpr lt)
    refine runLoop (m:=n) (linRem (linConst s) r (x+1)) (by rw [eq]) ?_
      (.inr ⟨x,by simp,rfl,?_⟩)
    · intro i z _
      refine ⟨x+1+z,by simp [add_assoc],?_⟩
      rw [update_idem]
      by_cases h : P (x+1+z)
      · exact .inl (yesRun ((test _).1 h) (jump _))
      · exact .inr ⟨rfl,noRun ((test _).2 h) (cleanRun e _ _)⟩
    · rw [update_idem]
      exact noRun ((test _).2 bad) (cleanRun e _ _)

theorem eIdle (ρ : State w) (t : Tm) (x : Nat) (h : x ∉ t.varFinset) (v : M) :
    E w (update ρ x v) t = E w ρ t := by
  have g : rep w ∘ update ρ x v = update (rep w ∘ ρ) x (rep w v) := by
    ext j
    by_cases k : j = x <;> simp [k]
  unfold E
  rw [g,w.eUpd _ _ _ _ h]

theorem sEvery (ρ : State w) (x : Nat) (t : Tm) (h : x ∉ t.varFinset) (a : Formula) :
    S w ρ (boundedAll true x t a) ↔ ∀ v, v < E w ρ t → S w (update ρ x v) a := by
  change S w ρ (.all x (.imp (lt (v x) t) a)) ↔ _
  simp [sAll,sImp,sLt,eIdle ρ t x h]

theorem allStrict (x : Nat) (t : Tm) (h : x ∉ t.varFinset) {a} (ha : Check a) :
    Check (boundedAll true x t a) := by
  intro σ k low
  obtain ⟨b,hb⟩ := termBlock t σ k (k+1) low (by omega)
  have low' : Below (update σ x k) (k+1) := by
    intro j
    by_cases e : j = x
    · simp [e]
    · rw [update_of_ne e]; exact Nat.lt_succ_of_lt (low j)
  obtain ⟨c,hc⟩ := ha _ _ low'
  refine ⟨seqB b (every k c),?_⟩
  intro W u s g cols
  let m := E W (s ∘ σ) t
  have e := g k le_rfl
  have first : Run u b s true (update s k m) := by simpa [e,m] using hb W u s g.next
  have test (v : W.Num) : Decides u c (update s k v) (S W (update (s ∘ σ) x v) a) := by
    have d : update s k v ∘ update σ x k = update (s ∘ σ) x v := by
      funext j
      by_cases l : j = x
      · simp [l]
      · simp [l,(low j).ne]
    rw [← d]
    exact hc W u _ (g.next.write (Nat.lt_succ_self _) v) (cols.restrict Finset.subset_union_right)
  rw [sEvery _ _ _ h]
  have out := everyRun e m test
  exact ⟨fun p => chain first (out.1 p),fun p => chain first (out.2 p)⟩

theorem allBlock (strict : Bool) (x : Nat) (t : Tm) (h : x ∉ t.varFinset) {a} (ha : Check a) :
    Check (boundedAll strict x t a) := by
  cases strict
  · refine transfer (allStrict x (succ t) (by rwa [fvSucc]) ha) ?_ ?_
    · change (lt (v x) (succ t)).fs ∪ a.fs ⊆ (le (v x) t).fs ∪ a.fs
      change (le (succ (v x)) (succ t)).fs ∪ a.fs ⊆ _
      simp [leFS]
    intro W ρ
    change _ ↔ S W ρ (.all x (.imp (le (v x) t) a))
    simp [sEvery _ _ _ (by rwa [fvSucc] : x ∉ (succ t).varFinset),sAll,sImp,sLe,eIdle ρ t x h,ltNext]
  · exact allStrict x t h ha

theorem compileFormula (a : Formula) (ha : Delta0 a) : Check a := by
  induction ha with
  | equal a b => exact eqBlock a b
  | mem t j => exact memBlock t j
  | cmp d a b =>
    cases d
    · exact leBlock a b
    · exact leBlock (succ a) b
  | neg _ g => exact negBlock g
  | imp _ _ g h => exact impBlock g h
  | all d x t h _ g => exact allBlock d x t h g
  | @ex d x t b h _ g =>
    refine transfer (negBlock (allBlock d x t h (negBlock g))) ?_ ?_
    · simp [boundedEx,boundedAll,Formula.ex,Formula.conj,Formula.fs]
    intro W ρ
    simp [boundedEx,boundedAll,sNeg,sAll,sImp,sEx,sAnd]
  | alpha _ e g => exact alphaBlock g e

def initialRegs (k : Nat) (args : State w) : State w :=
  fun i => if i < k then args i else 0

theorem reachRecord {a : Machine w} {k m : Nat} {args : State w}
    (hk : k ≤ a.W) (hw : 0 < a.W) (init : a.init = initialRegs k args)
    (halt : a.p[m]? = some (.ordinary .halt)) (h : Reach a m s) :
    Record w a.u (Oracle.encodeProgram a.p 0) (s 0) (loaded w k args) := by
  obtain ⟨n,p,q,B,Q,p0,pc,g,hist⟩ := h
  let A : Table w := ⟨a.W,p,q,B,Q⟩
  have startVal : loaded w k args A.width B Q := by
    refine ⟨by change (k:M) ≤ (a.W:M); exact_mod_cast hk,?_,?_⟩
    · intro j hj
      have e := (g j (hj.trans_le hk)).1
      rw [init] at e
      simpa [initialRegs,hj] using e
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := belowCast w z a.W hz
      by_cases l : j < k
      · exact .inl (by exact_mod_cast l)
      · have e := (g j hj).1
        rw [init] at e
        exact .inr (by simpa [initialRegs,l] using e)
  have out : s 0 = A.val n 0 := by simpa [A,Table.val] using (g 0 hw).2
  rw [out]
  exact a.L.finish A n m _ (by change (0:M) < (a.W:M); exact_mod_cast hw)
    p0.symm startVal hist pc.symm halt

def emit (c : Block) := branch c (seqB (clear 0) (up 0)) (clear 0)

theorem emitRun {P : Prop} (h : Decides u c s P) :
    ∃ t : State w, Run u (emit c) s true t ∧ ((P ∧ t 0 = 1) ∨ (¬P ∧ t 0 = 0)) := by
  by_cases e : P
  · refine ⟨_,yesRun (h.1 e) (chain (clearRun 0) (incRun 0)),.inl ⟨e,by simp⟩⟩
  · exact ⟨_,noRun (h.2 e) (clearRun 0),.inr ⟨e,by simp⟩⟩

/-- Even when k is zero, reserve register zero for the eventual output.
Names outside the input range map to a spare register until shadowed. -/
theorem blocks (a : Formula) (ha : Delta0 a) (k : Nat) (hk : ∀ i ∈ a.fv, i < k) (u : Nat) :
    ∃ p, ComputesTest a k u p := by
  let σ : Nat → Nat := fun j => if j < k then j else k
  have low : Below σ (k+1) := by intro j; unfold σ; split <;> omega
  obtain ⟨c,hc⟩ := compileFormula a ha σ _ low
  let n := (layout (emit c) 0 0 0).length
  let l := layout (emit c) 0 n n
  let p : Oracle.Program := l ++ [.ordinary .halt]
  have len : l.length = n := layoutLength ..
  have halt : p[n]? = some (.ordinary .halt) := by
    unfold p
    rw [List.getElem?_append_right len.le,len,Nat.sub_self]
    rfl
  have placed : Placed p 0 l := by
    apply (placedAppend (p:=p) (l:=l) (q:=[.ordinary .halt]) (m:=0) ?_).1
    intro i op h
    rwa [zero_add]
  refine ⟨p,?_⟩
  intro W args cols
  obtain ⟨L⟩ := textExists W p
  let s := initialRegs k args
  let machine : Machine W := ⟨p,L,u,max (width (emit c)) (k+1),s⟩
  have clean : Clean s (k+1) := fun j hj => by simp [s,initialRegs,show ¬j < k by omega]
  have truth : S W (s ∘ σ) a ↔ S W args a := by
    apply congSat
    intro j hj
    simp [s,initialRegs,σ,hk j hj]
  have dec := hc W u s clean cols
  rw [truth] at dec
  obtain ⟨t,h,b⟩ := emitRun dec
  have flow := layoutFlow machine (emit c) 0 n n (le_max_left ..) placed
  have reach : Reach machine n t := h _ _ _ flow (start machine)
  have hw : k+1 ≤ machine.W := le_max_right ..
  exact ⟨t 0,reachRecord (by omega) (by omega) rfl halt reach,b⟩

end Compiler

theorem testing : Expected.testing := by
  apply testing_of_blocks
  intro a ha k hk u _
  obtain ⟨p,g⟩ := Compiler.blocks a ha k hk u
  exact ⟨p,tests_of_computes g⟩

end
end PC2D1.FND05.RMOracleBounded
