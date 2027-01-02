import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ClassicalBridge
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ProofCheck
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.HAEquality
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert

namespace PC2D1.FND04.ClassicalBridge
open Arithmetic HA FOL Deductions Function
open HilbertSyntax (Pattern)
open FirstOrder.Language (Term.var)
set_option maxHeartbeats 1200000

theorem certificates : Expected.certificates := by
  intro P scope a
  rw [ProofCheck.decoration]
  have e : ProofCheck.certified P ⟨true, some scope⟩ (fun _ _ => 0) = peano P scope := by
    ext s
    cases scope <;> simp [ProofCheck.certified, ProofCheck.theory, ProofCheck.allowed, peano]
  rw [e]

variable {P : List Nat} {A B C : Form P}
abbrev Ctx (P : List Nat) := Context (lang P) true
variable {G H : Ctx P}

def D (G : Ctx P) (A : Form P) := Distinct G → ∃ p, Checks true G p A

theorem D.weak (h : D G A) (dg : Distinct G) (sub : G ⊆ H) : D H A := by
  intro hd
  obtain ⟨p,hp⟩ := h dg
  obtain ⟨_,_,_,q⟩ := Insertion.weakening ⟨dg,hp⟩ hd (fun _ => @sub _) 0
  exact ⟨_,q⟩

theorem D.push (h : D G A) {i : Nat} {B : Form P} : D ((i,B)::G) A :=
  fun hd => h.weak (List.nodup_cons.mp hd).2 (List.subset_cons_of_subset _ (by exact fun _ h => h)) hd

theorem headD {i : Nat} : D ((i,A)::G) A := fun _ => ⟨_, .hyp (i := i) (by simp)⟩

theorem freshLabel (G : Ctx P) : ∃ i, Available i G := by
  let s := (G.map Prod.fst).toFinset
  exact ⟨s.sup id + 1, fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id)
    (show s.sup id + 1 ∈ s from List.mem_toFinset.mpr h))⟩

theorem introD (h : ∀ i, D ((i,A)::G) B) : D G (.imp A B) := by
  intro hd
  obtain ⟨i,hi⟩ := freshLabel G
  obtain ⟨_,hp⟩ := h i (List.nodup_cons.mpr ⟨hi,hd⟩)
  exact ⟨_,.lam hi hp⟩

theorem contraD (h : ∀ i, D ((i,A.neg)::G) .bot) : D G A := by
  intro hd
  obtain ⟨i,hi⟩ := freshLabel G
  obtain ⟨_,hp⟩ := h i (List.nodup_cons.mpr ⟨hi,hd⟩)
  exact ⟨_,.raa rfl hi hp⟩

theorem mp (h : D G (.imp A B)) (a : D G A) : D G B := by
  intro hd
  obtain ⟨_,h⟩ := h hd
  obtain ⟨_,a⟩ := a hd
  exact ⟨_,.app h a⟩

theorem absurdD (h : D G .bot) : D G A := by
  intro hd
  obtain ⟨_,h⟩ := h hd
  exact ⟨_,.abort h⟩

theorem byCasesD (A : Form P) (h : ∀ i, D ((i,A)::G) B)
    (k : ∀ i, D ((i,A.neg)::G) B) : D G B := by
  have f := introD h
  have g := introD k
  exact contraD fun _ => mp headD (mp g.push
    (introD fun _ => mp headD.push (mp f.push.push headD)))

theorem D.alpha (h : D G A) (e : A.Alpha B) : D G B := by
  intro hd
  obtain ⟨_,h⟩ := h hd
  exact ⟨_,.alpha h e⟩

theorem D.spec {x} (h : D G (.all x A)) (t : Tm P) : D G (A.inst x t) := by
  intro hd
  obtain ⟨_,h⟩ := h hd
  exact ⟨_,.spec t h⟩

theorem gen {x} (fr : Fresh x G) (h : D G A) : D G (.all x A) := by
  intro hd
  obtain ⟨p,h⟩ := h hd
  refine ⟨_, .gen (p := p) fr (by simp [Formula.fv]) ?_⟩
  simpa [Formula.inst,single,SubProof.identity] using h

variable {n : Nat}
def Signed (G : Ctx P) (b : Bool) (A : Form P) :=
  if b then D G A else D G A.neg

theorem table (p : Pattern n) (f : Fin n → Fm P) (v : Fin n → Bool)
    (h : ∀ i, Signed G (v i) (f i).toFOL) :
    Signed G (p.eval v) (p.fill f).toFOL := by
  induction p with
  | letter i => exact h i
  | neg a ih =>
    cases e : a.eval v <;>
      simp [Signed, Pattern.eval, Pattern.fill, HilbertSyntax.Formula.toFOL,e] at ih ⊢
    · exact ih
    · exact introD fun _ => mp headD ih.push
  | imp a b ia ib =>
    cases ea : a.eval v <;> cases eb : b.eval v <;>
      simp [Signed, Pattern.eval, Pattern.fill, HilbertSyntax.Formula.toFOL,ea,eb] at ia ib ⊢
    · exact introD fun _ => absurdD (mp ia.push headD)
    · exact introD fun _ => ib.push
    · exact introD fun _ => mp ib.push (mp headD ia.push)
    · exact introD fun _ => ib.push

theorem taut (p : Pattern n) (f : Fin n → Fm P) (h : ∀ v, p.eval v = true) :
    D G (p.fill f).toFOL := by
  suffices aux : ∀ s : Finset (Fin n), ∀ H : Ctx P,
      (∀ i ∉ s, ∃ b, Signed H b (f i).toFOL) → D H (p.fill f).toFOL from
    aux .univ G (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro H k
    choose v hv using fun i => k i (by simp)
    simpa [Signed,h] using table p f v hv
  | @insert i s hi ih =>
    intro H k
    apply byCasesD (f i).toFOL <;> intro j <;> apply ih <;> intro r hr
    · by_cases e : r = i
      · subst r; exact ⟨true,headD⟩
      obtain ⟨b,hb⟩ := k r (by simp [hr,e])
      exact ⟨b, by cases b <;> exact D.push hb⟩
    · by_cases e : r = i
      · subst r; exact ⟨false,headD⟩
      obtain ⟨b,hb⟩ := k r (by simp [hr,e])
      exact ⟨b, by cases b <;> exact D.push hb⟩


theorem D.selfSpec {x} (h : D G (.all x A)) : D G A := by
  simpa [Formula.inst,single,SubProof.identity] using h.spec (.var x)

theorem D.pair (h : D G A) (k : D G B) : D G (.conj A B) := by
  intro hd
  obtain ⟨_,h⟩ := h hd
  obtain ⟨_,k⟩ := k hd
  exact ⟨_,.pair h k⟩

theorem D.fst (h : D G (.conj A B)) : D G A := by
  intro hd
  obtain ⟨_,h⟩ := h hd
  exact ⟨_,.fst h⟩

theorem D.snd (h : D G (.conj A B)) : D G B := by
  intro hd
  obtain ⟨_,h⟩ := h hd
  exact ⟨_,.snd h⟩

theorem D.left (h : D G A) : D G (.disj A B) := by
  intro hd
  obtain ⟨_,h⟩ := h hd
  exact ⟨_,.inl h⟩

theorem D.right (h : D G B) : D G (.disj A B) := by
  intro hd
  obtain ⟨_,h⟩ := h hd
  exact ⟨_,.inr h⟩

theorem splitD (d : D G (.disj A B)) (l : ∀ i, D ((i,A)::G) C)
    (r : ∀ i, D ((i,B)::G) C) : D G C := by
  intro hd
  obtain ⟨i,hi⟩ := freshLabel G
  obtain ⟨_,hp⟩ := l i (List.nodup_cons.mpr ⟨hi,hd⟩)
  obtain ⟨_,hq⟩ := r i (List.nodup_cons.mpr ⟨hi,hd⟩)
  obtain ⟨_,d⟩ := d hd
  exact ⟨_,.split d hi hp hi hq⟩

theorem D.pack {x} (h : D G A) : D G (.ex x A) := by
  intro hd
  obtain ⟨p,h⟩ := h hd
  refine ⟨_,.pack (p := p) (t := .var x) ?_⟩
  simpa [Formula.inst,single,SubProof.identity] using h

theorem unpackD {x} (d : D G (.ex x A)) (fr : Fresh x G)
    (h : ∀ i, D ((i,A)::G) .bot) : D G .bot := by
  intro hd
  obtain ⟨i,hi⟩ := freshLabel G
  obtain ⟨p,hp⟩ := h i (List.nodup_cons.mpr ⟨hi,hd⟩)
  obtain ⟨_,d⟩ := d hd
  refine ⟨_,.unpack (p := p) d fr (by simp [Formula.fv]) (by simp [Formula.fv]) hi ?_⟩
  simpa [Formula.inst,single,SubProof.identity] using hp

def Closed (G : Ctx P) := ∀ x, Fresh x G

theorem logic {a : Fm P} {d} (h : ProofCheck.Logical P d a) (c : Closed G) :
    D G a.toFOL := by
  cases h with
  | taut p f h => exact taut p f h
  | refl t => exact fun _ => ⟨_,.refl rfl t⟩
  | inst x a t b h =>
    unfold HilbertSyntax.Formula.Alpha HilbertSyntax.Formula.inst at h
    rw [Hilbert.toSub] at h
    exact introD fun _ => ((headD (A := .all x a.toFOL)).spec t).alpha h
  | dist x a b h =>
    refine introD fun i => introD fun j => gen ?_ (mp (D.selfSpec (x := x) headD.push) headD)
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact h
    rcases List.mem_cons.mp hy with rfl|hy
    · simp [HilbertSyntax.Formula.toFOL,Formula.fv]
    exact c x y hy
  | replace x a s t b f hb hf =>
    unfold HilbertSyntax.Formula.Alpha HilbertSyntax.Formula.inst at hb hf
    rw [Hilbert.toSub] at hb hf
    refine introD fun i => introD fun j => D.alpha (A := a.toFOL.inst x t) ?_ hf
    intro hd
    exact ⟨_,.replace (B := a.toFOL) (x := x) (t := s) rfl
      (.hyp (i := i) (by simp [HilbertSyntax.Formula.toFOL])) (.alpha (.hyp (i := j) (A := b.toFOL) (by simp)) hb.symm)⟩

def Good (G : Ctx P) := Distinct G ∧ Closed G ∧ ∀ h ∈ G, h.2 ∈ HA.axioms P
def Prov (A : Form P) := ∀ G : Ctx P, Good G → ∃ H : Ctx P, Good H ∧ G ⊆ H ∧ D H A

theorem Prov.applyD (h : Prov A) (f : ∀ G : Ctx P, Closed G → D G A → D G B) :
    Prov B := by
  intro G g
  obtain ⟨H,c,s,d⟩ := h G g
  exact ⟨H,c,s,f H c.2.1 d⟩

theorem Prov.app (f : Prov (.imp A B)) (a : Prov A) : Prov B := by
  intro G g
  obtain ⟨H,c,s,d⟩ := f G g
  obtain ⟨I,k,t,e⟩ := a H c
  exact ⟨I,k,List.Subset.trans s t,mp (d.weak c.1 t) e⟩

theorem ax (h : A ∈ HA.axioms P) (cl : A.fv = ∅) : Prov A := by
  intro G g
  obtain ⟨i,hi⟩ := freshLabel G
  refine ⟨(i,A)::G,⟨List.nodup_cons.mpr ⟨hi,g.1⟩,?_,?_⟩,List.subset_cons_of_subset _ (by exact fun _ h => h),headD⟩
  · intro x y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp [cl]
    exact g.2.1 x y hy
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact h
    exact g.2.2 y hy

def block (xs : List Nat) (A : Form P) := xs.foldr Formula.all A

theorem blockClosed (A : Form P) : (universalClosure A).fv = ∅ := by
  have aux (xs : List Nat) (x : Nat) : x ∈ (block xs A).fv ↔ x ∈ A.fv ∧ x ∉ xs := by
    induction xs with
    | nil => simp [block]
    | cons y ys ih =>
      change x ∈ (block ys A).fv.erase y ↔ _
      rw [Finset.mem_erase,ih,List.mem_cons]
      grind
  ext x
  change x ∈ (block _ A).fv ↔ _
  simp [aux]

theorem strip (xs : List Nat) (d : D G (block xs A)) : D G A := by
  induction xs with
  | nil => exact d
  | cons x xs ih => exact ih (D.selfSpec (x := x) d)

theorem inductionD (x : Nat) (A : Form P) :
    Prov (.imp (.conj (A.inst x zero) (.all x (.imp A (A.inst x (succ (.var x)))))) (.all x A)) :=
  (ax (A := HA.inductionAxiom x A) (Or.inr ⟨x,A,rfl⟩) (blockClosed _)).applyD
    fun _ _ h => strip _ h


theorem blockTo (xs : List Nat) (a : Fm P) : (allBlock xs a).toFOL = block xs a.toFOL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Formula.all x) ih

theorem closeD (xs : List Nat) (c : Closed G) (h : D G A) : D G (block xs A) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact gen (c x) ih

theorem hilbInd (x : Nat) (a : Fm P) : Prov (Arithmetic.inductionAxiom x a).val.toFOL := by
  apply (inductionD x a.toFOL).applyD
  intro G c d
  simp only [Arithmetic.inductionAxiom,close,blockTo,HilbertSyntax.Formula.conj,
    HilbertSyntax.Formula.toFOL,HilbertSyntax.Formula.inst,Hilbert.toSub]
  apply closeD _ c
  refine introD fun i => mp d.push (D.pair ?_ ?_)
  · exact contraD fun j => mp headD.push (introD fun k => absurdD (mp headD.push headD))
  · exact contraD fun j => mp headD.push (introD fun k => headD.push)

abbrev predBody (P : List Nat) : Form P :=
  .imp (.neg (.equal rfl (.var 0) zero))
    (.neg (.all 1 (.neg (.equal rfl (.var 0) (succ (.var 1))))))

theorem predProof (P : List Nat) : Prov (.all 0 (predBody P)) := by
  apply (inductionD 0 (predBody P)).applyD
  intro G c d
  apply mp d
  apply D.pair
  · have z : (zero : Tm P).subst (single 0 zero) = zero := by
      simp only [zero,FirstOrder.Language.Term.subst]
      congr 1
      funext i
      exact Fin.elim0 i
    simp only [Formula.inst,Formula.subst,Formula.neg,z]
    exact introD fun _ => absurdD (mp headD (fun _ => ⟨_,.refl rfl zero⟩))
  · refine gen (c 0) (introD fun _ => ?_)
    have eq : (predBody P).inst 0 (succ (.var 0)) =
        Formula.imp (.neg (.equal rfl (succ (.var 0)) zero))
          (.neg (.all 1 (.neg (.equal rfl (succ (.var 0)) (succ (.var 1)))))) := by
      simp [Formula.inst,Formula.subst,Formula.binderName,Formula.neg,Formula.fv,
        single,succ,zero,FirstOrder.Language.Term.subst,update_apply,Finset.erase_insert_of_ne]
      funext i
      exact Fin.elim0 i
    rw [eq]
    refine introD fun _ => introD fun _ => ?_
    have u : ∀ H : Ctx P, D H (.all 1 (.neg (.equal rfl (succ (.var 0)) (succ (.var 1))))) →
        D H .bot := by
      intro H h
      exact mp (h.spec (.var 0)) (fun _ => ⟨_,.refl rfl (succ (.var 0))⟩)
    exact u _ headD

@[local simp] theorem vz : (zero : Tm P).varFinset = ∅ := by ext; simp [zero]
@[local simp] theorem vs (t : Tm P) : (succ t).varFinset = t.varFinset := by ext; simp [succ]
@[local simp] theorem va (s t : Tm P) : (add s t).varFinset = s.varFinset ∪ t.varFinset := by
  ext; simp [add,Fin.exists_fin_two]
@[local simp] theorem vm (s t : Tm P) : (mul s t).varFinset = s.varFinset ∪ t.varFinset := by
  ext; simp [mul,Fin.exists_fin_two]

theorem bases (P : List Nat) :
    ((qBodies P).map close).map (fun s => s.val.toFOL) =
    (basic P).take 2 ++ [.all 0 (predBody P)] ++ (basic P).drop 2 := by
  have sort2 : ({0,1} : Finset Nat).sort (· ≤ ·) = [0,1] := by rw [Finset.sort_insert _ (by simp) (by simp)]; simp
  have sort3 : ({1,0} : Finset Nat).sort (· ≤ ·) = [0,1] := by rw [Finset.pair_comm,sort2]
  simp [qBodies,close,HilbertSyntax.Formula.fv,HilbertSyntax.Formula.toFOL,
    HilbertSyntax.Formula.ex,Formula.neg,Formula.fv,basic,predBody,
    Finset.erase_insert_of_ne,sort2,sort3,allBlock]
  rfl


theorem baseMem (A : Form P) :
    (∃ s ∈ Q P, s.val.toFOL = A) ↔ A ∈ basic P ∨ A = .all 0 (predBody P) := by
  change (∃ s ∈ (qBodies P).map close, s.val.toFOL = A) ↔ _
  rw [← List.mem_map (f := fun s : HilbertSyntax.Sentence (lang P) => s.val.toFOL),bases]
  simp only [List.mem_append,List.mem_singleton]
  conv_rhs => lhs; rw [← List.take_append_drop 2 (basic P),List.mem_append]
  tauto

theorem simulate {scope} {a : Fm P} (h : HilbertSyntax.Derives (peano P scope) a) :
    Prov a.toFOL := by
  refine ProofCheck.deriveInduction (C := fun b => Prov b.toFOL) ?_ ?_ ?_ ?_ h
  · intro s hs
    rcases hs with hs|⟨x,b,_,rfl⟩
    · rcases (baseMem _).mp ⟨s,hs,rfl⟩ with e|e
      · exact ax (Or.inl e) s.property
      rw [e]
      exact predProof P
    exact hilbInd x b
  · intro d b hb G g
    exact ⟨G,g,fun _ h => h,logic hb g.2.1⟩
  · intro a b f d
    exact Prov.app f d
  · intro x a d
    exact d.applyD fun _ c e => gen (c x) e

def EqD (A B : Form P) := ∀ G : Ctx P, D G A ↔ D G B

theorem liftImp (f : D [] (.imp A B)) (a : D G A) : D G B :=
  mp (fun hd => f.weak (by simp [Distinct]) (by simp) hd) a

theorem EqD.imp {A' B' : Form P} (a : EqD A A') (b : EqD B B') :
    EqD (.imp A B) (.imp A' B') := fun _ =>
  ⟨fun h => introD fun _ => (b _).mp (mp h.push ((a _).mpr headD)),
   fun h => introD fun _ => (b _).mpr (mp h.push ((a _).mp headD))⟩

theorem EqD.all (x : Nat) (e : EqD A B) : EqD (.all x A) (.all x B) := by
  intro G
  constructor
  · exact liftImp (introD fun _ => gen (by simp [Fresh,Formula.fv]) ((e _).mp headD.selfSpec))
  · exact liftImp (introD fun _ => gen (by simp [Fresh,Formula.fv]) ((e _).mpr headD.selfSpec))

theorem EqD.ex (x : Nat) (e : EqD A B) : EqD (.ex x A) (.neg (.all x B.neg)) := by
  intro G
  constructor
  · apply liftImp
    refine introD fun i => introD fun j =>
      unpackD headD.push (by simp [Fresh,Formula.fv,Formula.neg]) fun k => ?_
    exact mp (D.selfSpec (x := x) headD.push) ((e _).mp headD)
  · apply liftImp
    refine introD fun i => contraD fun j => mp headD.push
      (gen (by simp [Fresh,Formula.fv,Formula.neg]) (introD fun k => ?_))
    exact mp headD.push ((e _).mpr headD).pack

theorem EqD.conj {A' B' : Form P} (a : EqD A A') (b : EqD B B') :
    EqD (.conj A B) (.neg (.imp A' B'.neg)) := by
  intro G
  constructor
  · intro h
    exact introD fun _ => mp (mp headD ((a _).mp h.fst.push)) ((b _).mp h.snd.push)
  · intro h
    exact D.pair ((a _).mpr (contraD fun _ =>
      mp h.push (introD fun _ => absurdD (mp headD.push headD))))
      ((b _).mpr (contraD fun _ => mp h.push (introD fun _ => headD.push)))

theorem EqD.disj {A' B' : Form P} (a : EqD A A') (b : EqD B B') :
    EqD (.disj A B) (.imp A'.neg B') := by
  intro G
  constructor
  · intro h
    exact introD fun _ => splitD h.push (fun _ => absurdD (mp headD.push ((a _).mp headD)))
      (fun _ => (b _).mp headD)
  · intro h
    exact byCasesD A' (fun _ => ((a _).mpr headD).left)
      (fun _ => ((b _).mpr (mp h.push headD)).right)

theorem expansion (A : Form P) : EqD A (HilbertSyntax.Formula.expand A).toFOL := by
  induction A with
  | atom | equal => exact fun _ => Iff.rfl
  | bot =>
    intro G
    refine ⟨absurdD,liftImp (introD fun i => mp headD ?_)⟩
    exact gen (by simp [Fresh,HilbertSyntax.Formula.expand,HilbertSyntax.Formula.falsum,
      HilbertSyntax.Formula.toFOL,Formula.neg,Formula.fv]) (fun _ => ⟨_,.refl rfl (.var 0)⟩)
  | imp a b ia ib =>
    cases b with
    | bot => exact ia.imp (B := .bot) (B' := .bot) (fun _ => Iff.rfl)
    | _ => exact ia.imp ib
  | all x a ih => exact ih.all x
  | ex x a ih => exact ih.ex x
  | conj a b ia ib => exact ia.conj ib
  | disj a b ia ib => exact ia.disj ib

theorem fromHilbert {scope} (h : HilbertSyntax.Derives (peano P scope)
    (HilbertSyntax.Formula.expand A)) : HA.derives true ∅ A := by
  obtain ⟨G,g,_,d⟩ := simulate h [] (by simp [Good,Distinct,Closed,Fresh])
  obtain ⟨p,hp⟩ := (expansion A G).mpr d g.1
  exact ⟨G,fun i hi => Or.inl (g.2.2 i hi),⟨⟨p,g.1,hp⟩⟩⟩


section Semantics
variable {M : Type} [(lang P).Structure M] [Nonempty M]
open Formula (Realize alphaCode leafCode)

def extend (η : Nat → M) (m : M) (i : Nat) :=
  if i = 1 then m else if i % 2 = 0 then η i else η (i-2)

omit [Nonempty M] in
theorem extend_eq (η : Nat → M) (m : M) (xs : List Nat) (x : Nat) :
    extend η m ∘ leafCode (x::xs) = update (η ∘ leafCode xs) x m := by
  funext y
  by_cases e : y = x
  · simp [e,extend,leafCode]
  by_cases h : y ∈ xs
  · simp [extend,leafCode,h,e,Ne.symm e, update_of_ne]
    congr 1
  · simp [extend,leafCode,h,e,update_of_ne]


/-- Evaluate the tagged leaves using a stack, ignoring dummy binder names. -/
def readSat : Form P → (Nat → M) → Prop
  | .atom r ts, η => FirstOrder.Language.Structure.RelMap r fun i => (ts i).realize η
  | .equal _ s t, η => s.realize η = t.realize η
  | .bot, _ => False
  | .conj a b, η => readSat a η ∧ readSat b η
  | .disj a b, η => readSat a η ∨ readSat b η
  | .imp a b, η => readSat a η → readSat b η
  | .all _ a, η => ∀ m, readSat a (extend η m)
  | .ex _ a, η => ∃ m, readSat a (extend η m)

theorem codeSat (A : Form P) (xs : List Nat) (η : Nat → M) :
    readSat (A.alphaCode xs) η ↔ A.Realize (η ∘ leafCode xs) := by
  induction A generalizing xs η <;> simp [alphaCode,readSat,Realize, *,extend_eq]

theorem alphaSat (e : A.Alpha B) (ρ : Nat → M) : A.Realize ρ ↔ B.Realize ρ := by
  let η := fun i => ρ (i/2)
  have k : η ∘ leafCode [] = ρ := by funext i; simp [η,leafCode]
  have a := codeSat A [] η
  have b := codeSat B [] η
  unfold Formula.Alpha at e
  rw [k,e] at a
  rw [k] at b
  exact a.symm.trans b

def Holds (G : Ctx P) (ρ : Nat → M) := ∀ h ∈ G, h.2.Realize ρ

theorem Holds.cons {ρ : Nat → M} (d : Holds G ρ) {i} (a : A.Realize ρ) :
    Holds ((i,A)::G) ρ := by
  intro h hh
  rcases List.mem_cons.mp hh with rfl|hh
  · exact a
  exact d h hh

theorem vary (A : Form P) (ρ : Nat → M) (x : Nat) (m : M) (h : x ∉ A.fv) :
    A.Realize (update ρ x m) ↔ A.Realize ρ :=
  SubProof.dep _ _ _ fun y hy => update_of_ne (show y ≠ x by rintro rfl; contradiction) ..

theorem Holds.varyAt {ρ : Nat → M} (d : Holds G ρ) {x} (fr : Fresh x G) (m : M) :
    Holds G (update ρ x m) := fun h hh => (vary _ _ _ _ (fr h hh)).mpr (d h hh)

theorem eigen (A : Form P) (ρ : Nat → M) (x a : Nat) (m : M) (h : a ∉ A.fv.erase x) :
    (A.inst x (.var a)).Realize (update ρ a m) ↔ A.Realize (update ρ x m) := by
  rw [SubProof.satInst]
  simp only [FirstOrder.Language.Term.realize,update_self]
  apply SubProof.dep
  intro y hy
  by_cases e : y = x
  · simp [e]
  have u : y ≠ a := fun eq => h (eq ▸ Finset.mem_erase.mpr ⟨e,hy⟩)
  simp [update_of_ne,e,u]

theorem soundChecks {p} (d : Checks true G p A) (ρ : Nat → M) (hg : Holds G ρ) :
    A.Realize ρ := by
  induction d generalizing ρ with
  | hyp h => exact hg _ h
  | pair _ _ ia ib => exact And.intro (ia ρ hg) (ib ρ hg)
  | fst _ ih => exact (ih ρ hg).1
  | snd _ ih => exact (ih ρ hg).2
  | inl _ ih => exact Or.inl (ih ρ hg)
  | inr _ ih => exact Or.inr (ih ρ hg)
  | split _ _ _ _ _ id ia ib =>
    exact Or.elim (id ρ hg) (fun a => ia ρ (hg.cons a)) (fun b => ib ρ (hg.cons b))
  | lam _ _ ih => exact fun a => ih ρ (hg.cons a)
  | app _ _ ia ib => exact ia ρ hg (ib ρ hg)
  | abort _ ih => exact False.elim (ih ρ hg)
  | gen fr hv _ ih =>
    intro m
    exact (eigen _ ρ _ _ m hv).mp (ih _ (hg.varyAt fr m))
  | spec t _ ih => exact (SubProof.satInst _ _ _ _).mpr (ih ρ hg _)
  | pack _ ih => exact Exists.intro _ ((SubProof.satInst _ _ _ _).mp (ih ρ hg))
  | unpack _ fr hv hc _ _ id ih =>
    obtain ⟨m,hm⟩ := id ρ hg
    exact (vary _ ρ _ m hc).mp (ih _ ((hg.varyAt fr m).cons ((eigen _ ρ _ _ m hv).mpr hm)))
  | raa _ _ _ ih => exact Classical.byContradiction fun h => ih ρ (hg.cons h)
  | refl => rfl
  | replace _ _ _ ie ih =>
    apply (SubProof.satInst _ _ _ _).mpr
    rw [← show _ = _ from ie ρ hg]
    exact (SubProof.satInst _ _ _ _).mp (ih ρ hg)
  | alpha _ e ih => exact (alphaSat e ρ).mp (ih ρ hg)


theorem blockSat (xs : List Nat) (A : Form P) :
    (∀ ρ : Nat → M, (block xs A).Realize ρ) ↔ ∀ ρ : Nat → M, A.Realize ρ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [← ih]
    change (∀ ρ : Nat → M, ∀ m, (block xs A).Realize (update ρ x m)) ↔ _
    exact ⟨fun h ρ => by simpa using h ρ (ρ x),fun h ρ m => h _⟩

theorem closeSat (a : Fm P) :
    (∀ ρ : Nat → M, (close a).val.toFOL.Realize ρ) ↔ ∀ ρ : Nat → M, a.toFOL.Realize ρ := by
  simp only [close,blockTo,blockSat]

theorem expInst (A : Form P) (x : Nat) (t : Tm P) (ρ : Nat → M) :
    ((HilbertSyntax.Formula.expand A).inst x t).toFOL.Realize ρ ↔ (A.inst x t).Realize ρ := by
  rw [HilbertSyntax.Formula.inst,Hilbert.toSub,SubProof.satInst]
  exact (SubProof.satInst _ _ _ _).trans (Hilbert.truth A _).2

variable {scope : InductionScope}

def Full (P : List Nat) (scope : InductionScope) :=
  ∀ a : Fm P, scope = .expanded ∨ IsArithmetic a

theorem modelAx (full : Full P scope) (mod : Hilbert.Models (peano P scope) M)
    (A : Form P) (ha : A ∈ HA.axioms P) : ∀ ρ : Nat → M, A.Realize ρ := by
  rcases ha with ha|⟨x,B,rfl⟩
  · obtain ⟨s,hs,rfl⟩ := (baseMem _).mpr (Or.inl ha)
    exact mod s (Or.inl hs)
  · let b := HilbertSyntax.Formula.expand B
    have ind := mod (Arithmetic.inductionAxiom x b) (Or.inr ⟨x,b,full b,rfl⟩)
    have h := (closeSat _).mp ind
    apply (blockSat _ _).mpr
    intro ρ
    specialize h ρ
    simp only [HilbertSyntax.Formula.conj,HilbertSyntax.Formula.toFOL,Formula.neg,
      Realize,b,expInst,(Hilbert.truth B _).2] at h
    simp only [Realize]
    exact fun k => h (fun f => f k.1 k.2)

theorem sound (full : Full P scope) (mod : Hilbert.Models (peano P scope) M)
    (h : HA.derives true ∅ A) (ρ : Nat → M) : A.Realize ρ := by
  obtain ⟨G,hg,⟨⟨p,_,d⟩⟩⟩ := h
  apply soundChecks d
  intro i hi
  rcases hg i hi with ha|ha
  · exact modelAx full mod _ ha ρ
  · exact False.elim ha

end Semantics

theorem stripH {T : HilbertSyntax.Theory (lang P)} (xs : List Nat) (a : Fm P)
    (d : HilbertSyntax.Derives T (allBlock xs a)) : HilbertSyntax.Derives T a := by
  induction xs with
  | nil => exact d
  | cons x xs ih =>
    apply ih
    have e : ((allBlock xs a).inst x (.var x)).Alpha (allBlock xs a) := by
      rw [HilbertSyntax.Formula.Alpha,HilbertSyntax.Formula.inst,Hilbert.toSub,
        single,update_eq_self,SubProof.identity]
      rfl
    exact ⟨.mp (.inst x _ _ _ e) d.some⟩

theorem equivalence {scope} (full : Full P scope) (A : Form P) :
    HA.derives true ∅ A ↔ HilbertSyntax.Derives (peano P scope) (HilbertSyntax.Formula.expand A) := by
  refine ⟨fun h => ?_,fromHilbert⟩
  let a := HilbertSyntax.Formula.expand A
  suffices d : HilbertSyntax.Proves (peano P scope) (close a) from stripH _ a d
  apply (Hilbert.complete _ _).mpr
  intro M st ne mod
  apply (closeSat a).mpr
  intro ρ
  exact (Hilbert.truth A ρ).2.mpr (sound full mod h ρ)

theorem pa : Expected.pa := by
  apply equivalence (P := []) (scope := .arithmetic)
  intro a
  right
  induction a with
  | atom r => exact Fin.elim0 r.val
  | equal => trivial
  | neg a ih | all _ a ih => exact ih
  | imp a b ia ib => exact ⟨ia,ib⟩

theorem pax : Expected.pax := equivalence (P := [1]) (scope := .expanded) (fun _ => Or.inl rfl)

end PC2D1.FND04.ClassicalBridge

