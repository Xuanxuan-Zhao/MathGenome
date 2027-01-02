import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.FullSecondOrder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ArithCodes

namespace PC2D1.FND05.FullSecondOrder
open PC2D1.FND04 Arithmetic SyntaxCodes Pack
universe u
namespace Interface
def SO := @PC2D1.FND05.FullSecondOrder.SO
def code := @PC2D1.FND05.FullSecondOrder.code
def Sat := @PC2D1.FND05.FullSecondOrder.Sat
def B := @PC2D1.FND05.FullSecondOrder.B
def Valid := @PC2D1.FND05.FullSecondOrder.Valid.{u}
def reduceCode := @PC2D1.FND05.FullSecondOrder.reduceCode
def Truth := @PC2D1.FND05.FullSecondOrder.Truth
def sentence := @PC2D1.FND05.FullSecondOrder.sentence
end Interface

theorem closedB : Spec.closedB := by
  simp [Spec.closedB, Closed, B, inductionSO, fv, rv, HilbertSyntax.Formula.fv,
    HilbertSyntax.Formula.toFOL, FOL.Formula.neg, FOL.Formula.fv, zero, succ, add, mul,
    FirstOrder.Language.Term.varFinset, Finset.ext_iff, Fin.exists_fin_succ]
  grind

section
variable {D : Type u} [(lang []).Structure D]

def Laws (D : Type u) [(lang []).Structure D] :=
  Function.Injective (S (D := D)) ∧ (∀ x : D, S x ≠ Z) ∧
  (∀ x : D, A x Z = x) ∧ (∀ x y : D, A x (S y) = S (A x y)) ∧
  (∀ x : D, M x Z = Z) ∧ (∀ x y : D, M x (S y) = A (M x y) x) ∧
  ∀ P : D → Prop, P Z → (∀ x, P x → P (S x)) → ∀ x, P x

open FirstOrder.Language.Term

theorem evZ (v : ℕ → D) : realize v (zero (P := [])) = Z := by
  rw [zero, realize_func, Z]
  congr 1
  exact Subsingleton.elim _ _

theorem evA (v : ℕ → D) (x y : Tm []) :
    realize v (add x y) = A (realize v x) (realize v y) := by
  rw [add, realize_func, A]
  congr 1
  funext i
  split <;> rfl

theorem evM (v : ℕ → D) (x y : Tm []) :
    realize v (mul x y) = M (realize v x) (realize v y) := by
  rw [mul, realize_func, M]
  congr 1
  funext i
  split <;> rfl

theorem evS (v : ℕ → D) (x : Tm []) : realize v (succ x) = S (realize v x) := rfl

variable [Nonempty D]
theorem satB (v : ℕ → D) (e : Env D) : Sat B v e ↔ Laws D := by
  simp only [B, inductionSO, Sat, HilbertSyntax.Formula.toFOL, FOL.Formula.neg,
    FOL.Formula.Realize, evZ, evA, evM, evS, realize_var,
    Function.update_self, Function.update_of_ne (show (0:ℕ) ≠ 1 by decide)]
  constructor
  · rintro ⟨i,z,a,b,c,d,h⟩
    exact ⟨fun {_ _} => i _ _,z,a,b,c,d,fun P p q => h (fun t => P (t 0)) ⟨p,q⟩⟩
  · rintro ⟨i,z,a,b,c,d,h⟩
    exact ⟨fun _ _ h => i h,z,a,b,c,d,fun R p => h (fun x => R (fun _ => x)) p.1 p.2⟩

theorem standardB : Spec.standardB := by
  letI := standard
  intro v e
  exact (satB v e).mpr ⟨fun {_ _} => Nat.succ.inj, Nat.succ_ne_zero, Nat.add_zero, Nat.add_succ,
    Nat.mul_zero, Nat.mul_succ, fun P z s => Nat.rec z s⟩

omit [Nonempty D] in
theorem iterS (n : ℕ) : (iter (n+1) : D) = S (iter n) :=
  Function.iterate_succ_apply' _ _ _

theorem categorical : Spec.categorical.{u} := by
  intro D _ _ v e h
  obtain ⟨i,z,a,b,c,d,ind⟩ := (satB v e).mp h
  have onto : Function.Surjective (iter (D := D)) := by
    apply ind (Set.range iter) ⟨0,rfl⟩
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,iterS n⟩
  have plus (m n : ℕ) : (iter (m+n) : D) = A (iter m) (iter n) := by
    induction n with
    | zero => exact (a _).symm
    | succ n ih => rw [Nat.add_succ, iterS, ih, iterS, b]
  refine ⟨⟨?_,onto⟩,rfl,iterS,plus,?_⟩
  · intro m n
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => exact fun _ => rfl
      | succ n => rw [iterS]; exact fun h => (z _ h.symm).elim
    | succ m ih =>
      rw [iterS]
      cases n with
      | zero => exact fun h => (z _ h).elim
      | succ n => rw [iterS]; exact fun h => congrArg Nat.succ (ih (i h))
  · intro m n
    induction n with
    | zero => rw [Nat.mul_zero]; exact (c _).symm
    | succ n ih => rw [Nat.mul_succ, plus, ih, iterS, d]
end

private theorem small (t : ℕ) (l : List ℕ) (x : ℕ) (h : x ∈ l) :
    x < pack t (payload l) := lt_trans (smaller l x h) (bounds _ _).2

private theorem firstRead (x : ℕ) (l : List ℕ) : read (payload (x::l)) 0 = x :=
  (project _ _).2
private theorem secondRead (x y : ℕ) (l : List ℕ) : read (payload (x::y::l)) 1 = y :=
  (project _ _).2
private theorem lp (x y : ℕ) : left (pack x y) = x := (Pack.decode x y).1
private theorem rp (x y : ℕ) : right (pack x y) = y := (Pack.decode x y).2
private theorem keyRead (r : Key) : readRel (relCode r) = r := by
  simp only [readRel, relCode, rp, firstRead, secondRead, Prod.mk.eta]

theorem decodeFuel (a : SO) (n : ℕ) (h : code a ≤ n) : decode n (code a) = a := by
  induction a generalizing n <;> rw [code] at h ⊢ <;> cases n
  all_goals try exact (Nat.not_lt_zero _ (lt_of_lt_of_le (bounds _ _).1 h)).elim
  all_goals simp only [decode, lp, rp, firstRead, secondRead, keyRead, parseF]
  case app r ts n =>
    rw [rp, firstRead, keyRead]
    apply congrArg (SO.app r)
    funext i
    rw [(project _ _).2]
    simp [List.getD_eq_getElem?_getD, parseT]
  all_goals
    congr 1 <;> apply_assumption <;>
      exact Nat.le_of_lt_succ (lt_of_lt_of_le (small _ _ _ (by simp)) h)

theorem roundtrip : Spec.roundtrip := fun a => decodeFuel a _ le_rfl
theorem code_injective : Function.Injective code := by
  intro a b h
  exact (roundtrip a).symm.trans (by rw [h, roundtrip b])
theorem recognition : Spec.recognition := by
  intro k
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨a,rfl,ha⟩
    unfold sentence
    rw [roundtrip a]
    exact ⟨rfl,ha⟩

theorem inputPR : PrimrecPred input := by
  refine ((SyntaxCodes.recognition []).2.1.and (Primrec.eq.comp (Primrec.snd.comp (fvPR []))
    (.const []))).of_eq ?_
  intro k
  change validF [] k ∧ fvList (parse [] k).2 = [] ↔ _
  unfold input
  exact and_congr_right fun _ => by
    simp only [Finset.ext_iff, ← mem_fvList, Finset.notMem_empty, iff_false]
    cases fvList (parse [] k).2 <;> simp
    exact ⟨_, fun h => False.elim (h rfl)⟩

theorem primitive : Spec.primitive := by
  let f := fun k => pack 13 (payload [code B,pack 10 (payload [k])])
  have p : Primrec f := packPR.comp (.const _) (payloadPR.comp
    (Primrec.list_cons.comp (.const _) (Primrec.list_cons.comp
      (packPR.comp (.const _) (payloadPR.comp (Primrec.list_cons.comp .id (.const [])))) (.const []))))
  refine (Primrec.ite inputPR p (.const (code bad))).of_eq ?_
  intro k
  unfold reduceCode
  split
  · rename_i h
    rw [code, code, show form (parse [] k).2 = k from h.1]
  · rfl

theorem transform : Spec.transform := by
  have ok (a : Fm []) (h : a.fv = ∅) :
      reduceCode (form a) = code (.imp B (.fo a)) := by
    have i : input (form a) := ⟨by unfold validF; rw [parseF], by rw [parseF]; exact h⟩
    rw [reduceCode, ite_eq_left i, parseF]
  refine ⟨ok,fun k h => ite_eq_right h,fun k => (recognition (reduceCode k)).mpr ?_⟩
  by_cases h : input k
  · rw [reduceCode, ite_eq_left h]
    have b : Closed B := closedB
    exact ⟨_,rfl,by simp [Closed, fv, rv, b.1, b.2, h.2]⟩
  · rw [reduceCode, ite_eq_right h]
    exact ⟨_,rfl,by simp [Closed, bad, fv, rv, HilbertSyntax.Formula.fv,
      HilbertSyntax.Formula.toFOL, FOL.Formula.fv, zero, FirstOrder.Language.Term.varFinset]⟩

section
variable {D : Type u} [(lang []).Structure D]
open FirstOrder.Language.Structure

def Preserves (f : ℕ → D) := ∀ {n} (o : Op n) (t : Fin n → ℕ),
  funMap (L := lang []) o (fun j => f (t j)) = f (natOp o t)

theorem iterPreserves [Nonempty D] (v : ℕ → D) (e : Env D) (h : Sat B v e) :
    Preserves (iter (D := D)) := by
  obtain ⟨_,hz,hs,ha,hm⟩ := categorical D v e h
  intro n o t
  cases o with
  | zero =>
    rw [natOp, hz, Z]
    congr 1
    exact Subsingleton.elim _ _
  | succ =>
    rw [natOp, hs, S]
    congr 1
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  | add | mul =>
    simp only [natOp, ha, hm, A, M]
    congr 1
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

theorem mapTerm {f : ℕ → D} (hf : Preserves f) (v : ℕ → ℕ) (t : Tm []) :
    t.realize (f ∘ v) = f (letI := standard; t.realize v) := by
  induction t with
  | var => rfl
  | func o ts ih =>
    simp only [FirstOrder.Language.Term.realize_func, ih]
    exact hf o _

theorem transport [Nonempty D] {f : ℕ → D} (hf : Preserves f) (bij : Function.Bijective f)
    (a : Fm []) (v : ℕ → ℕ) : a.toFOL.Realize (f ∘ v) ↔ TrueInNat a v := by
  letI := standard
  unfold TrueInNat
  induction a generalizing v with
  | atom r => exact Fin.elim0 r.val
  | equal s t =>
    simp only [HilbertSyntax.Formula.toFOL, FOL.Formula.Realize, mapTerm hf, bij.1.eq_iff]
  | neg a ih =>
    simp only [HilbertSyntax.Formula.toFOL, FOL.Formula.neg, FOL.Formula.Realize, ih]
  | imp a b ih jh =>
    simp only [HilbertSyntax.Formula.toFOL, FOL.Formula.Realize, ih, jh]
  | all i a ih =>
    simp only [HilbertSyntax.Formula.toFOL, FOL.Formula.Realize]
    rw [bij.2.forall]
    apply forall_congr'
    intro n
    rw [← Function.comp_update]
    exact ih _
end

@[instance_reducible] def lifted : (lang []).Structure (ULift.{u} ℕ) where
  funMap o t := ⟨natOp o (fun i => (t i).down)⟩
  RelMap r := Fin.elim0 r.val

theorem liftedB : letI := lifted.{u}
    ∀ (v : ℕ → ULift.{u} ℕ) (e : Env (ULift.{u} ℕ)), Sat B v e := by
  letI := lifted.{u}
  intro v e
  apply (satB v e).mpr
  refine ⟨?_,?_,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,?_⟩
  · intro x y h
    exact ULift.ext (Nat.succ.inj (congrArg ULift.down h))
  · exact fun x h => Nat.succ_ne_zero x.down (congrArg ULift.down h)
  · intro P z s x
    cases x with
    | up n =>
      induction n with
      | zero => exact z
      | succ n ih => exact s ⟨n⟩ ih

theorem reduction : Spec.reduction.{u} := by
  intro k
  constructor
  · rintro ⟨a,ha,_,valid⟩
    letI := lifted.{u}
    let e : Env (ULift.{u} ℕ) := fun _ _ => False
    by_cases h : input k
    · rw [reduceCode, ite_eq_left h] at ha
      have eq := code_injective ha
      subst a
      refine ⟨_,h.1,h.2,fun v => ?_⟩
      have p : Preserves (ULift.up : ℕ → ULift.{u} ℕ) := fun {_} _ _ => rfl
      have b : Function.Bijective (ULift.up : ℕ → ULift.{u} ℕ) :=
        ⟨fun _ _ q => congrArg ULift.down q, fun x => ⟨x.down,rfl⟩⟩
      apply (transport p b _ v).mp
      have t := valid _ (ULift.up ∘ v) e
      rw [Sat, Sat] at t
      exact t (liftedB _ _)
    · rw [transform.2.1 k h] at ha
      have eq := code_injective ha
      subst a
      have t := valid _ (fun _ => ⟨0⟩) e
      simp [bad, Sat, HilbertSyntax.Formula.toFOL, FOL.Formula.Realize] at t
  · rintro ⟨a,rfl,closed,trueNat⟩
    rw [transform.1 a closed]
    have hb : Closed B := closedB
    refine ⟨_,rfl,by simp [Closed, fv, rv, hb.1, hb.2, closed],?_⟩
    intro D _ _ v e
    rw [Sat, Sat]
    intro h
    have bij := (categorical D v e h).1
    choose w hw using fun i => bij.2 (v i)
    have eq : (iter (D := D)) ∘ w = v := funext hw
    exact eq ▸ (transport (iterPreserves v e h) bij a w).mpr (trueNat w)

end PC2D1.FND05.FullSecondOrder
