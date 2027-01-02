import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C06_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RemoveFunctions
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RemoveEquality
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.GraphTags

namespace PC2D1.FND05.C06_03
open FirstOrder FirstOrder.Language EffectiveSyntax GraphTags RemoveEquality
universe u v w
variable {L : Language.{u,v}} (h : L.IsRelational) (S : Signature L) {n : ℕ}
set_option maxHeartbeats 800000

def index : L.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl x) => nomatch x
  | .var (.inr i) => i
  | .func f _ => (h _).elim f

-- Reserve a nullary atom for the contradiction representing falsum.
def absurdF : RelF := .conj (.atom 0 []) (.neg (.atom 0 []))

def named : ∀ {n}, L.BoundedFormula Empty n → RelF
  | _, .falsum => absurdF
  | _, .equal _ _ => absurdF
  | _, .rel r ts => .atom (S.rel.num r + 1) (List.ofFn fun i => (index h (ts i)).val)
  | _, .imp p q => .neg (.conj (named p) (.neg (named q)))
  | n, .all p => .neg (.ex n (.neg (named p)))

theorem arities [Finite (Σ k, L.Relations k)] :
    ∃ s : List ℕ, s[0]? = some 0 ∧ ∀ {k} (r : L.Relations k),
      s[S.rel.num r + 1]? = some k := by
  classical
  let := Fintype.ofFinite (Σ k, L.Relations k)
  let f := fun i : Σ k, L.Relations k => S.rel.num i.2
  let b := Finset.univ.sup f
  refine ⟨0 :: (List.range (b+1)).map (fun i => (S.rel.test i).pred), rfl, ?_⟩
  intro k r
  have lt : S.rel.num r < b+1 := Nat.lt_succ_of_le
    (Finset.le_sup (f := f) (Finset.mem_univ ⟨k,r⟩))
  have e := (S.rel.exactArity (S.rel.num r) k).mpr ⟨r,rfl⟩
  simp [lt,e]

theorem valid {s : List ℕ} (z : s[0]? = some 0)
    (a : ∀ {k} (r : L.Relations k), s[S.rel.num r + 1]? = some k)
    (p : L.BoundedFormula Empty n) (l : List ℕ) (hl : ∀ i : Fin n, i.val ∈ l) :
    (named h S p).valid s l := by
  induction p generalizing l with
  | falsum | equal => simp [named,absurdF,RelF.valid,z]
  | rel r ts =>
    simp only [named,RelF.valid,List.length_ofFn,a,true_and]
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hl _
  | imp p q i j => exact ⟨i l hl,j l hl⟩
  | all p i =>
    apply i
    intro x
    cases x using Fin.lastCases with
    | last => simp
    | cast y => exact List.mem_cons_of_mem _ (hl y)

variable {M : Type w}

def agrees (A : L.Structure M) (R : GraphTags.Relations M) :=
  ∀ {k} (r : L.Relations k) (xs : Fin k → M),
    R (S.rel.num r + 1) (List.ofFn xs) ↔ A.RelMap r xs

theorem expand (A : L.Structure M) : ∃ R, agrees S A R := by
  refine ⟨fun i l => ∃ (k : ℕ) (r : L.Relations k) (xs : Fin k → M),
    S.rel.num r + 1 = i ∧ List.ofFn xs = l ∧ A.RelMap r xs, ?_⟩
  intro k r xs
  refine ⟨?_,fun e => ⟨k,r,xs,rfl,rfl,e⟩⟩
  rintro ⟨j,t,ys,e,d,g⟩
  have eq : (⟨j,t⟩ : Σ n, L.Relations n) = ⟨k,r⟩ :=
    RemoveFunctions.num_inj S.rel (Nat.succ.inj e)
  cases eq
  rwa [List.ofFn_injective d] at g

theorem truth [A : L.Structure M] {R : GraphTags.Relations M} (ha : agrees S A R)
    (p : L.BoundedFormula Empty n) (hp : noEq p) (ρ : ℕ → M) :
    (named h S p).holds R ρ ↔ p.Realize default (fun i => ρ i.val) := by
  classical
  induction p generalizing ρ with
  | falsum => simp [named,absurdF,RelF.holds,BoundedFormula.Realize]
  | equal => exact False.elim hp
  | rel r ts =>
    rw [named,RelF.holds,List.map_ofFn,ha,BoundedFormula.Realize]
    rw [iff_eq_eq]
    apply congrArg (A.RelMap r)
    funext i
    simp only [Function.comp_apply]
    cases ts i with
    | var x => cases x with
      | inl e => cases e
      | inr i => rfl
    | func f => exact (h _).elim f
  | imp p q i j =>
    simp only [noEq] at hp
    simp only [named,RelF.holds,i hp.1,j hp.2,BoundedFormula.Realize]
    tauto
  | @all n p ih =>
    simp only [named,RelF.holds,not_exists,not_not,BoundedFormula.Realize]
    apply forall_congr'
    intro m
    rw [ih hp]
    have e : (fun i : Fin (n+1) => Function.update ρ n m i.val) =
        Fin.snoc (fun i : Fin n => ρ i.val) m := by
      funext i
      cases i using Fin.lastCases with
      | last => simp
      | cast j => simp [Function.update_of_ne j.isLt.ne]
    rw [e]

theorem satNamed (p : L.Sentence) (hp : noEq p) :
    Sat.{u,v,w} p ↔ ∃ (M : Type w) (_ : Nonempty M) (R : GraphTags.Relations M)
      (ρ : ℕ → M), (named h S p).holds R ρ := by
  have aux {M : Type w} [A : L.Structure M] {R} (ha : agrees S A R) (ρ : ℕ → M) :
      (named h S p).holds R ρ ↔ M ⊨ p := by
    rw [truth h S ha p hp, Subsingleton.elim (fun i : Fin 0 => ρ i.val) default]
    rfl
  constructor
  · rintro ⟨M,ne,A,e⟩
    obtain ⟨R,a⟩ := expand S A
    exact ⟨M,ne,R,_,(aux a (fun _ => Classical.choice ne)).mpr e⟩
  · rintro ⟨M,ne,R,ρ,e⟩
    let A : L.Structure M := {
      funMap := fun {k} f => (h k).elim f
      RelMap := fun r xs => R (S.rel.num r + 1) (List.ofFn xs) }
    exact ⟨M,ne,A,(aux (A := A) (R := R) (fun _ _ => Iff.rfl) ρ).mp e⟩

open Computable
open RemoveFunctions (tab get_tab tab_comp)

/-- Read the bound-variable indices out of a packed argument list. -/
def args := fold ([] : List ℕ) fun p =>
  p.2.1.pred.unpair.2.unpair.1 :: p.2.2.2.2

theorem argsComp : Computable args := by
  have a : Computable (fun p : ℕ × Input (List ℕ) => p.2.2.1) := fst.comp (snd.comp snd)
  exact (fold_comp [] (g := fun _ : ℕ => fun p =>
    p.2.1.pred.unpair.2.unpair.1 :: p.2.2.2.2)
    (list_cons.comp (fst.comp (unpair.comp (snd.comp (unpair.comp (pred.comp a)))))
      (snd.comp (snd.comp (snd.comp (snd.comp snd))))).to₂).comp (const 0) Computable.id

theorem argsCode (xs : List ℕ) : args (pack (xs.map bound)) = xs := by
  induction xs with
  | nil => simp [args,pack]
  | cons x xs i =>
    change args (node 0 (bound x) (pack (xs.map bound))) = _
    unfold args at *
    rw [fold_node]
    simp only [i,bound,node,Nat.pred_succ,Nat.unpair_pair]

def negC (x : ℕ) := node 4 0 x

def entry (p : Input (List ℕ)) (d : ℕ) :=
  let l := p.2.2.2.1
  let r := p.2.2.2.2
  bif p.1 == 6 then node 6 (p.2.1 + 1) (pack (args p.2.2.1)) else
  bif p.1 == 7 then negC (node 7 (l.getD d 0) (negC (r.getD d 0))) else
  bif p.1 == 8 then negC (node 8 d (negC (r.getD (d+1) 0))) else absurdF.code

def codes (b : ℕ) := fold [] (fun p => tab b (entry p))

theorem entryComp : Computable₂ entry := by
  have p : Computable (fun x : Input (List ℕ) × ℕ => x.1) := fst
  have a := fst.comp (snd.comp p)
  have c := fst.comp (snd.comp (snd.comp p))
  have l := fst.comp (snd.comp (snd.comp (snd.comp p)))
  have r := snd.comp (snd.comp (snd.comp (snd.comp p)))
  have t := fun i : ℕ => Primrec.beq.to_comp.comp (fst.comp p) (const i)
  have get := (Primrec.list_getD (0 : ℕ)).to_comp
  have neg : Computable negC := node_pr.to_comp.comp
    ((const 4).pair ((const 0).pair Computable.id))
  exact (cond (t 6) (node_pr.to_comp.comp ((const 6).pair
    ((succ.comp a).pair (pack_pr.to_comp.comp (argsComp.comp c)))))
    (cond (t 7) (neg.comp (node_pr.to_comp.comp ((const 7).pair
      ((get.comp l snd).pair (neg.comp (get.comp r snd))))))
    (cond (t 8) (neg.comp (node_pr.to_comp.comp ((const 8).pair
      (snd.pair (neg.comp (get.comp r (succ.comp snd))))))) (const _)))).to₂

theorem codesComp : Computable₂ codes :=
  fold_comp [] (g := fun b p => tab b (entry p))
    (tab_comp (g := fun x : ℕ × Input (List ℕ) => entry x.2) fst
      (entryComp.comp (snd.comp fst) snd).to₂).to₂

theorem codesCorrect (b : ℕ) (p : L.BoundedFormula Empty n)
    (hb : n + fc S Empty.elim p ≤ b) :
    (codes b (fc S Empty.elim p)).getD n 0 = (named h S p).code := by
  have left (i a c) : a < node i a c :=
    Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))
  have right (i a c) : c < node i a c :=
    Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))
  have hn := Nat.le_of_add_right_le hb
  induction p with
  | falsum | equal => simp only [fold_node,fc,codes,get_tab _ _ hn,entry,named]; rfl
  | @rel n k r ts =>
    have e : (List.ofFn fun i => tc S (vc Empty.elim) (ts i)) =
        (List.ofFn fun i => (index h (ts i)).val).map bound := by
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      simp only [Function.comp_apply]
      cases ts i with
      | var x => cases x with
        | inl e => cases e
        | inr i => rfl
      | func f => exact (h _).elim f
    simp only [fold_node,fc,codes,get_tab _ _ hn,entry,named,RelF.code,e,argsCode]; rfl
  | imp p q i j =>
    rw [fc] at hb
    have a := left 7 (fc S Empty.elim p) (fc S Empty.elim q)
    have c := right 7 (fc S Empty.elim p) (fc S Empty.elim q)
    specialize i (by omega) hn
    specialize j (by omega) hn
    unfold codes at *
    simp only [fold_node,fc,get_tab _ _ hn,entry,named,RelF.code,negC,i,j]; rfl
  | all p i =>
    rw [fc] at hb
    have a := right 8 0 (fc S Empty.elim p)
    specialize i (by omega) (by omega)
    unfold codes at *
    simp only [fold_node,fc,get_tab _ _ hn,entry,named,RelF.code,negC,i]; rfl

def convert (c : ℕ) := (codes c c).getD 0 0

theorem convertComp : Computable convert :=
  (Primrec.list_getD 0).to_comp.comp (codesComp.comp Computable.id Computable.id) (const 0)

theorem convertCode (p : L.Sentence) : convert (sent S p) = (named h S p).code :=
  codesCorrect h S (sent S p) p (by simp [sent])

theorem reduction : reductionSpec.{u,v,w} := by
  intro L fin
  obtain ⟨hr,fr,sl,⟨T⟩,ax,_,tr,eff,models⟩ := RemoveFunctions.reduction.{u,v,w} L
  have : Finite (Σ k, (RemoveFunctions.relational L).Relations k) :=
    Finite.of_injective (Sum.inr : _ → (RemoveFunctions.relational L).Symbols) Sum.inr_injective
  obtain ⟨he,fe,U,law,g,_,_,hg,eg⟩ := RemoveEquality.reduction.{0,max u v,w} hr T
  obtain ⟨s,z,a⟩ := arities U
  obtain ⟨_,inj,ge⟩ := GraphTags.effective
  obtain ⟨k,hk,ek⟩ := ge s
  let q := fun p => ax ⊓ tr p
  let t := fun p => law ⊓ body hr (q p)
  refine ⟨sl,inj,fun p => sentence s (named he U (t p)),?_,?_⟩
  · intro S
    obtain ⟨f,hf,ef⟩ := eff S T
    refine ⟨fun c => k (convert (g (f c))),hk.comp (convertComp.comp (hg.comp hf)),?_⟩
    intro p
    dsimp only
    rw [ef, (eg (ax ⊓ tr p)).2.1, convertCode he U, ek]
  intro p
  have hv := valid he U z a (t p) [] (fun i => Fin.elim0 i)
  refine ⟨GraphTags.closed _ _ hv, Iff.trans ?_ ((eg (q p)).2.2.trans
    ((satNamed he U (t p) (eg (q p)).1).trans (GraphTags.sat.{w} _ _ hv)))⟩
  constructor
  · rintro ⟨M,ne,A,hp⟩
    obtain ⟨B,hq⟩ := ((models M).2.2.2 p).mp ⟨A,hp⟩
    exact ⟨M,ne,B,hq⟩
  · rintro ⟨M,ne,B,hq⟩
    obtain ⟨A,hp⟩ := ((models M).2.2.2 p).mpr ⟨B,hq⟩
    exact ⟨M,ne,A,hp⟩

end PC2D1.FND05.C06_03
