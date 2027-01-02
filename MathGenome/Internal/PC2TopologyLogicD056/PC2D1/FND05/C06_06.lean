import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C06_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C06_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EffectiveSyntax

namespace PC2D1.FND05.Presburger
open Affine Primrec
set_option maxHeartbeats 1000000

abbrev Lit := ℕ × Term
def mass (i : ℕ) (b : Bool) (t : Term) :=
  t.foldr (fun p s => if p.2.2 = i then if p.1 = b then p.2.1 + s else s else s) 0

def rest (t : Term) : Term :=
  t.map fun p => (p.1, if p.2.2 = 1 then 0 else p.2.1, p.2.2.pred)

def push (x : ℤ) (y : Env) : Env := fun i => Nat.casesOn i x y

lemma splitValue (x : ℤ) (y : Env) (t : Term) :
    value (push x y) t = ((mass 1 false t : ℤ) - mass 1 true t)*x + value y (rest t) := by
  induction t with
  | nil => simp [value, rest, mass]
  | cons p t ih =>
    unfold value rest mass at *
    obtain ⟨b,n,_|_|i⟩ := p <;> cases b <;>
      simp [signed, push] at * <;> rw [ih] <;> ring

lemma zeroValue (t : Term) :
    value (fun _ => 0) t = (mass 0 false t : ℤ) - mass 0 true t := by
  induction t with
  | nil => simp [value, mass]
  | cons p t ih =>
    unfold value mass at *
    obtain ⟨b,n,_|i⟩ := p <;> cases b <;> simp [signed] at * <;> omega

def liftLit (bind : Bool) (a : Lit) : Atom :=
  let p := mass 1 false a.2
  let n := mass 1 true a.2
  bif bind then (decide (p ≤ n), (p-n)+(n-p), a.1, rest a.2)
  else (false,0,a)

def env (b : Bool) (x : ℤ) (y : Env) := bif b then push x y else y

lemma lift_ok (b : Bool) (x : ℤ) (y : Env) (a : Lit) :
    holds y x (liftLit b a) ↔ test a.1 (value (env b x y) a.2) := by
  cases b
  · simp [env, liftLit, holds, signed]
  simp only [env, liftLit, holds, Bool.cond_true, splitValue, signed, decide_eq_true_eq]
  split
  · rw [← neg_mul, show -((↑(mass 1 false a.2 - mass 1 true a.2 +
      (mass 1 true a.2 - mass 1 false a.2))) : ℤ) =
      (mass 1 false a.2 : ℤ) - mass 1 true a.2 by omega]
  · rw [show ((↑(mass 1 false a.2 - mass 1 true a.2 + (mass 1 true a.2 - mass 1 false a.2))) : ℤ) = (mass 1 false a.2 : ℤ) - mass 1 true a.2 by omega]

def atom (a : Atom) : Formula := [(true,a,0,0)]
def nand (f g : Formula) : Formula := (false,(false,0,0,[]),0,f.length) :: (f ++ g)
def neg (f : Formula) := (false,(false,0,0,[]),0,0) :: f
def conj (f g : Formula) := neg (nand f g)
def disj (f g : Formula) := nand (neg f) (neg g)
def topF := atom (false,0,0,[])
def clause (b : Bool) (c : List Lit) := c.foldr (fun a f => conj (atom (liftLit b a)) f) topF
def circuit (b : Bool) (d : ParamDNF) :=
  d.foldr (fun c f => disj (clause b c) f) (neg topF)

section
variable (y : Env) (x : ℤ)
lemma skip (f g : Formula) :
    (run y x (f ++ g)).getD f.length False = eval y x g := by
  induction f with
  | nil => rfl
  | cons _ _ ih => exact ih

lemma nand_ok (f g s : Formula) :
    eval y x (nand f g ++ s) ↔ ¬ (eval y x (f ++ (g ++ s)) ∧ eval y x (g ++ s)) := by
  rw [nand, List.cons_append, List.append_assoc]
  change (¬ (eval y x (f ++ (g ++ s)) ∧
    (run y x (f ++ (g ++ s))).getD f.length False)) ↔ _
  rw [skip]

lemma neg_ok (f s : Formula) : eval y x (neg f ++ s) ↔ ¬eval y x (f ++ s) := by
  change (¬ (eval y x (f ++ s) ∧ eval y x (f ++ s))) ↔ _
  simp

lemma conj_ok (f g s : Formula) :
    eval y x (conj f g ++ s) ↔ (eval y x (f ++ (g ++ s)) ∧ eval y x (g ++ s)) := by
  rw [conj, neg_ok, nand_ok, not_not]

lemma top_ok (s : Formula) : eval y x (topF ++ s) := by
  change holds y x (false,0,0,[])
  simp [holds, signed, test, value]

lemma clause_ok (b : Bool) (c : List Lit) (s : Formula) :
    eval y x (clause b c ++ s) ↔ ∀ a ∈ c, test a.1 (value (env b x y) a.2) := by
  induction c with
  | nil => simp [clause, top_ok]
  | cons a c ih =>
    change eval y x (conj (atom (liftLit b a)) (clause b c) ++ s) ↔ _
    rw [conj_ok, ih, List.forall_mem_cons]
    exact and_congr (lift_ok b x y a) Iff.rfl

lemma circuit_ok (b : Bool) (d : ParamDNF) (s : Formula) :
    eval y x (circuit b d ++ s) ↔ evalParams (env b x y) d := by
  induction d with
  | nil => simp [circuit, neg_ok, top_ok, evalParams]
  | cons c d ih =>
    change eval y x (disj (clause b c) (circuit b d) ++ s) ↔ _
    rw [disj, nand_ok, neg_ok, neg_ok, clause_ok, ih]
    rw [not_and_or, not_not, not_not]
    simp [evalParams]
end

def linear (s : List ℕ) : Term := s.map fun i => (false,1,i)
def compareSums (s t : List ℕ) : ParamDNF := [[(0,Projection.diff (linear s) (linear t))]]
def castEnv (ρ : ℕ → ℕ) : Env := fun i => ρ i

lemma linear_ok (ρ : ℕ → ℕ) (s : List ℕ) : value (castEnv ρ) (linear s) = sum ρ s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    unfold value linear sum at *
    cases i <;> simp [signed, castEnv] at * <;> omega

def guardF := atom (true,1,0,[])
def quantify (d : ParamDNF) := conj guardF (circuit true d)
def combine (d e : ParamDNF) := nand (circuit false d) (circuit false e)

lemma quantify_ok (y : Env) (d : ParamDNF) :
    (∃ x, eval y x (quantify d)) ↔ ∃ n : ℕ, evalParams (push n y) d := by
  have h (x : ℤ) : eval y x (quantify d) ↔ 0 ≤ x ∧ evalParams (push x y) d := by
    unfold quantify
    rw [← List.append_nil (conj _ _), conj_ok, circuit_ok]
    change (holds y x (true,1,0,[]) ∧ evalParams (push x y) d) ↔ _
    simp [holds, signed, test, value]
  simp only [h]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x.toNat, by simpa [Int.toNat_of_nonneg hx] using h⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by omega,hn⟩

lemma combine_ok (y : Env) (d e : ParamDNF) :
    (∃ x, eval y x (combine d e)) ↔ ¬(evalParams y d ∧ evalParams y e) := by
  have h (x : ℤ) : eval y x (combine d e) ↔ ¬(evalParams y d ∧ evalParams y e) := by
    unfold combine
    rw [← List.append_nil (nand _ _), nand_ok, circuit_ok, circuit_ok]
    rfl
  simp [h]

open EffectiveSyntax
abbrev State := Bool × ℕ × ParamDNF
def invalid : State := (false,0,[])
def branch (E : Formula → ParamDNF) (u : Input State) : State :=
  let l := u.2.2.2.1
  let r := u.2.2.2.2
  let s := Denumerable.ofNat (List ℕ) u.2.1
  let t := Denumerable.ofNat (List ℕ) u.2.2.1
  if u.1 = 0 then (true,(s ++ t).foldr max 0, compareSums s t)
  else if u.1 = 1 then (l.1 && r.1, max l.2.1 r.2.1, E (combine l.2.2 r.2.2))
  else if u.1 = 2 then (l.1 && (u.2.2.1 == 0), l.2.1.pred, E (quantify l.2.2))
  else invalid

def compile (E : Formula → ParamDNF) := fold invalid (branch E)

section
variable (E : Formula → ParamDNF)
lemma compile_node (k a b : ℕ) :
    compile E (node k a b) = branch E (k,a,b,compile E a,compile E b) := fold_node ..

lemma valid (n : ℕ) (h : (compile E n).1 = true) : ∃ p : Expr, p.code = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [compile,invalid] at h
    | succ n =>
      let a := n.unpair.2.unpair.1
      let b := n.unpair.2.unpair.2
      have ha : a < n+1 := Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
      have hb : b < n+1 := Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))
      have eqn : n+1 = node n.unpair.1 a b := by simp [node,a,b]
      rw [eqn, compile_node] at h
      rw [eqn]
      generalize n.unpair.1 = tag at h ⊢
      match tag with
      | 0 => exact ⟨.le (Denumerable.ofNat _ a) (Denumerable.ofNat _ b),
          by simp [Expr.code]⟩
      | 1 =>
        simp [branch] at h
        obtain ⟨p,hp⟩ := ih a ha h.1
        obtain ⟨q,hq⟩ := ih b hb h.2
        exact ⟨.nand p q, by rw [Expr.code,hp,hq]⟩
      | 2 =>
        simp [branch] at h
        obtain ⟨p,hp⟩ := ih a ha h.1
        exact ⟨.ex p, by rw [Expr.code,hp,h.2]⟩
      | k+3 => simp [branch,invalid] at h

variable (he : ∀ f y, evalParams y (E f) ↔ ∃ x, eval y x f)
include he in
lemma correct (p : Expr) :
    (compile E p.code).1 = true ∧ (compile E p.code).2.1 = p.arity ∧
    ∀ ρ, evalParams (castEnv ρ) (compile E p.code).2.2 ↔ p.holds ρ := by
  induction p with
  | le s t =>
    simp only [Expr.code, compile_node, branch, ite_true, Denumerable.ofNat_encode, Expr.arity,
      true_and, Expr.holds]
    intro ρ
    simp [compareSums,evalParams,test,Projection.value_diff,linear_ok]
  | nand p q ih jh =>
    simp [Expr.code, compile_node, branch, Expr.arity, ih.1, jh.1, ih.2.1, jh.2.1,
      he, combine_ok, ih.2.2, jh.2.2, Expr.holds]
  | ex p ih =>
    simp only [Expr.code,compile_node,branch, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide,
      ite_false,ite_true,ih.1,ih.2.1,Expr.arity, Expr.holds, he, quantify_ok]
    refine ⟨rfl,trivial,fun ρ => exists_congr fun n => ?_⟩
    rw [show push (n : ℤ) (castEnv ρ) = castEnv (fun i => Nat.casesOn i n ρ) by
      funext i; cases i <;> rfl]
    exact ih.2.2 _
end

lemma mass_pr (i : ℕ) (b : Bool) : Primrec (mass i b) := by
  unfold mass
  refine list_foldr (h := fun (_ : Term) (q : (Bool × ℕ × ℕ) × ℕ) =>
    if q.1.2.2 = i then if q.1.1 = b then q.1.2.1 + q.2 else q.2 else q.2)
    Primrec.id (const 0) ?_
  exact (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp (fst.comp snd))) (const i))
    (Primrec.ite (Primrec.eq.comp (fst.comp (fst.comp snd)) (const b))
      (nat_add.comp (fst.comp (snd.comp (fst.comp snd))) (snd.comp snd)) (snd.comp snd))
    (snd.comp snd)).to₂

lemma rest_pr : Primrec rest := by
  unfold rest
  refine list_map Primrec.id ?_
  exact (pair (fst.comp snd) (pair
    (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp snd)) (const 1)) (const 0)
      (fst.comp (snd.comp snd))) (pred.comp (snd.comp (snd.comp snd))))).to₂

lemma lift_pr (b : Bool) : Primrec (liftLit b) := by
  have p : Primrec (fun a : Lit => mass 1 false a.2) := (mass_pr 1 false).comp snd
  have n : Primrec (fun a : Lit => mass 1 true a.2) := (mass_pr 1 true).comp snd
  exact Primrec.cond (const b) (pair (nat_le.decide.comp p n)
    (pair (nat_add.comp (nat_sub.comp p n) (nat_sub.comp n p)) (pair fst (rest_pr.comp snd))))
    (pair (const false) (pair (const 0) Primrec.id))

lemma atom_pr : Primrec atom :=
  single_pr (pair (const true) (pair Primrec.id (const (0,0))))
lemma nand_pr : Primrec₂ nand :=
  (list_cons.comp (pair (const false) (pair (const (false,0,0,[]))
    (pair (const 0) (list_length.comp fst)))) (list_append.comp fst snd)).to₂
lemma neg_pr : Primrec neg := list_cons.comp (const _) Primrec.id
lemma conj_pr : Primrec₂ conj := (neg_pr.comp (nand_pr.comp fst snd)).to₂
lemma disj_pr : Primrec₂ disj := (nand_pr.comp (neg_pr.comp fst) (neg_pr.comp snd)).to₂

lemma clause_pr (b : Bool) : Primrec (clause b) := by
  unfold clause
  refine list_foldr (h := fun (_ : List Lit) (q : Lit × Formula) =>
    conj (atom (liftLit b q.1)) q.2) Primrec.id (const topF) ?_
  exact (conj_pr.comp (atom_pr.comp ((lift_pr b).comp (fst.comp snd))) (snd.comp snd)).to₂

lemma circuit_pr (b : Bool) : Primrec (circuit b) := by
  unfold circuit
  refine list_foldr (h := fun (_ : ParamDNF) (q : List Lit × Formula) =>
    disj (clause b q.1) q.2) Primrec.id (const _) ?_
  exact (disj_pr.comp ((clause_pr b).comp (fst.comp snd)) (snd.comp snd)).to₂

lemma linear_pr : Primrec linear := by
  unfold linear
  exact list_map Primrec.id (pair (const false) (pair (const 1) snd)).to₂

lemma branch_pr {E : Formula → ParamDNF} (hE : Primrec E) : Primrec (branch E) := by
  have l : Primrec (fun u : Input State => u.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have r : Primrec (fun u : Input State => u.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have s : Primrec (fun u : Input State => Denumerable.ofNat (List ℕ) u.2.1) :=
    (Primrec.ofNat _).comp (fst.comp snd)
  have t : Primrec (fun u : Input State => Denumerable.ofNat (List ℕ) u.2.2.1) :=
    (Primrec.ofNat _).comp (fst.comp (snd.comp snd))
  have ar := list_foldr (h := fun (_ : Input State) (q : ℕ × ℕ) => max q.1 q.2)
    (list_append.comp s t) (const 0) (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂
  have d := snd.comp (snd.comp l)
  have e := snd.comp (snd.comp r)
  have a := fst.comp (snd.comp l)
  have both := dom_bool₂ (· && ·)
  exact Primrec.ite (Primrec.eq.comp fst (const 0))
    (pair (const true) (pair ar (single_pr (single_pr (pair (const 0)
      (Projection.diff_pr.comp (linear_pr.comp s) (linear_pr.comp t)))))))
    (Primrec.ite (Primrec.eq.comp fst (const 1))
      (pair (both.comp (fst.comp l) (fst.comp r))
        (pair (nat_max.comp a (fst.comp (snd.comp r)))
          (hE.comp (nand_pr.comp ((circuit_pr false).comp d) ((circuit_pr false).comp e)))))
      (Primrec.ite (Primrec.eq.comp fst (const 2))
        (pair (both.comp (fst.comp l) (Primrec.beq.comp (fst.comp (snd.comp snd)) (const 0)))
          (pair (pred.comp a) (hE.comp (conj_pr.comp (const guardF) ((circuit_pr true).comp d)))))
        (const invalid)))

lemma compile_comp {E : Formula → ParamDNF} (hE : Primrec E) : Computable (compile E) :=
  (fold_comp (A := ℕ) (g := fun _ => branch E) invalid
    ((branch_pr hE).to_comp.comp Computable.snd).to₂).comp Computable.id Computable.id

def checkLit (a : Lit) : Bool :=
  let p := mass 0 false a.2
  let n := mass 0 true a.2
  if a.1 = 0 then decide (p ≤ n) else ((p-n)+(n-p)) % a.1 == 0

lemma checkLit_pr : Primrec checkLit := by
  have p : Primrec (fun a : Lit => mass 0 false a.2) := (mass_pr 0 false).comp snd
  have n : Primrec (fun a : Lit => mass 0 true a.2) := (mass_pr 0 true).comp snd
  exact Primrec.ite (Primrec.eq.comp fst (const 0)) (nat_le.decide.comp p n)
    (Primrec.beq.comp (nat_mod.comp (nat_add.comp (nat_sub.comp p n) (nat_sub.comp n p))
      fst) (const 0))

lemma checkLit_ok (a : Lit) :
    checkLit a = true ↔ test a.1 (value (fun _ => 0) a.2) := by
  rw [zeroValue]
  unfold checkLit test
  dsimp only
  split
  · simp
  · rw [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd_natCast]
    generalize mass 0 false a.2 = p
    generalize mass 0 true a.2 = n
    by_cases h : n ≤ p
    · rw [show (↑(p-n+(n-p)) : ℤ) = (p:ℤ)-n by omega]
    · rw [show (↑(p-n+(n-p)) : ℤ) = -((p:ℤ)-n) by omega, Int.dvd_neg]

def checkClause (c : List Lit) := c.foldr (fun a b => checkLit a && b) true
def checkDNF (d : ParamDNF) := d.foldr (fun c b => checkClause c || b) false

lemma checkClause_ok (c : List Lit) :
    checkClause c = true ↔ ∀ a ∈ c, test a.1 (value (fun _ => 0) a.2) := by
  induction c with
  | nil => simp [checkClause]
  | cons a c ih =>
    change (checkLit a && checkClause c) = true ↔ _
    rw [Bool.and_eq_true,checkLit_ok,ih,List.forall_mem_cons]

lemma checkDNF_ok (d : ParamDNF) :
    checkDNF d = true ↔ evalParams (fun _ => 0) d := by
  induction d with
  | nil => simp [checkDNF,evalParams]
  | cons c d ih =>
    change (checkClause c || checkDNF d) = true ↔ _
    rw [Bool.or_eq_true,checkClause_ok,ih]
    simp [evalParams]

lemma checkDNF_pr : Primrec checkDNF := by
  have hc : Primrec checkClause := by
    unfold checkClause
    refine list_foldr (h := fun (_ : List Lit) (q : Lit × Bool) => checkLit q.1 && q.2)
      Primrec.id (const true) ?_
    exact ((dom_bool₂ (· && ·)).comp (checkLit_pr.comp (fst.comp snd)) (snd.comp snd)).to₂
  unfold checkDNF
  refine list_foldr (h := fun (_ : ParamDNF) (q : List Lit × Bool) => checkClause q.1 || q.2)
    Primrec.id (const false) ?_
  exact ((dom_bool₂ (· || ·)).comp (hc.comp (fst.comp snd)) (snd.comp snd)).to₂

def accept (u : State) := u.1 && (u.2.1 == 0) && checkDNF u.2.2

lemma accept_pr : Primrec accept := by
  have both := dom_bool₂ (· && ·)
  exact both.comp (both.comp fst (Primrec.beq.comp (fst.comp snd) (const 0)))
    (checkDNF_pr.comp (snd.comp snd))

theorem decision : Decision := by
  obtain ⟨E,hE,he⟩ := elimination
  refine ⟨fun n => accept (compile E n), accept_pr.to_comp.comp (compile_comp hE), fun n => ?_⟩
  simp only [accept,Bool.and_eq_true,beq_iff_eq,checkDNF_ok]
  constructor
  · rintro ⟨⟨hv,ha⟩,ht⟩
    obtain ⟨p,rfl⟩ := valid E n hv
    obtain ⟨_,har,hp⟩ := correct E he p
    exact ⟨p,rfl,har.symm.trans ha,(hp _).mp ht⟩
  · rintro ⟨p,rfl,ha,ht⟩
    obtain ⟨hv,har,hp⟩ := correct E he p
    exact ⟨⟨hv,har.trans ha⟩,(hp _).mpr ht⟩

def modulus (m : ℕ) := if m = 0 then 1 else m

lemma stable (a b : ℤ) (m : ℕ) (x k : ℕ) (hx : b.natAbs + 1 ≤ x)
    (hk : modulus m ∣ k) :
    test m (a*x+b) ↔ test m (a*((x+k:ℕ):ℤ)+b) := by
  unfold test
  split
  · by_cases ha : a = 0
    · simp [ha]
    by_cases hp : 0 < a
    · have h (z : ℕ) (hz : x ≤ z) : 0 < a*z+b := by
        have hh := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega)
          (show (0:ℤ) ≤ z by omega)
        rw [one_mul] at hh
        omega
      exact iff_of_false (not_le.mpr (h x le_rfl)) (not_le.mpr (h (x+k) (by omega)))
    · have h (z : ℕ) (hz : x ≤ z) : a*z+b ≤ 0 := by
        have hh := Int.mul_le_mul_of_nonneg_right (show a ≤ -1 by omega)
          (show (0:ℤ) ≤ z by omega)
        rw [neg_one_mul] at hh
        omega
      exact iff_of_true (h x le_rfl) (h (x+k) (by omega))
  · rename_i hm
    rw [modulus, if_neg hm] at hk
    have hd : (m:ℤ) ∣ a*k := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hk) _
    rw [show a*((x+k:ℕ):ℤ)+b = a*k+(a*x+b) by push_cast; ring, Int.dvd_add_right hd]

def common (l : List Lit) := l.foldr (fun a k => modulus a.1 * k) 1

lemma common_ok (y : Env) (l : List Lit) :
    0 < common l ∧ ∃ N : ℕ, ∀ x ≥ N, ∀ k : ℕ, common l ∣ k →
      ∀ a ∈ l, test a.1 (value (push x y) a.2) ↔ test a.1 (value (push (↑(x+k : ℕ)) y) a.2) := by
  induction l with
  | nil => exact ⟨by decide,0,by simp⟩
  | cons a l ih =>
    obtain ⟨hp,N,h⟩ := ih
    have hm : 0 < modulus a.1 := by unfold modulus; split <;> omega
    refine ⟨Nat.mul_pos hm hp,max N ((value y (rest a.2)).natAbs+1),fun x hx k hk u hu => ?_⟩
    change modulus a.1 * common l ∣ k at hk
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [splitValue, splitValue]
      exact stable _ _ _ _ _ (le_trans (le_max_right _ _) hx) ((dvd_mul_right _ _).trans hk)
    · exact h x (le_trans (le_max_left _ _) hx) k ((dvd_mul_left _ _).trans hk) u hu

lemma dnf_period (y : Env) (d : ParamDNF) :
    ∃ N M : ℕ, 0 < M ∧ ∀ x ≥ N,
      evalParams (push x y) d ↔ evalParams (push (↑(x+M : ℕ)) y) d := by
  obtain ⟨hp,N,h⟩ := common_ok y d.flatten
  refine ⟨N,common d.flatten,hp,fun x hx => ?_⟩
  specialize h x hx _ (dvd_refl _)
  constructor
  · rintro ⟨c,hc,hc'⟩
    exact ⟨c,hc,fun a ha => (h a (List.mem_flatten.mpr ⟨c,hc,ha⟩)).mp (hc' a ha)⟩
  · rintro ⟨c,hc,hc'⟩
    exact ⟨c,hc,fun a ha => (h a (List.mem_flatten.mpr ⟨c,hc,ha⟩)).mpr (hc' a ha)⟩

theorem periodicity : Periodicity := by
  intro p ρ
  obtain ⟨E,_,he⟩ := elimination
  obtain ⟨N,M,hM,h⟩ := dnf_period (castEnv ρ) (compile E p.code).2.2
  refine ⟨N,M,hM,fun x hx => ?_⟩
  have e (n : ℕ) : castEnv (fun i => Nat.casesOn i n ρ) = push n (castEnv ρ) := by
    funext i
    cases i <;> rfl
  have hp := (correct E he p).2.2
  rw [← hp, ← hp, e, e]
  exact h x hx

end PC2D1.FND05.Presburger
