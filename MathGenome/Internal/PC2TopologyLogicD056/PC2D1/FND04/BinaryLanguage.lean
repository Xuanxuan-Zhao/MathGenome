import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BinaryLanguage
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Kleene

namespace PC2D1.FND04.BinaryLanguage
open BinaryTheory PairData

namespace Interface
def Val := @PC2D1.FND04.BinaryLanguage.Val
def Env := @PC2D1.FND04.BinaryLanguage.Env
def Names := @PC2D1.FND04.BinaryLanguage.Names
def setVar := @PC2D1.FND04.BinaryLanguage.setVar
def eval := @PC2D1.FND04.BinaryLanguage.eval
def realizes := @PC2D1.FND04.BinaryLanguage.realizes
end Interface

theorem eval_congr : Expected.eval_congr := by
  intro k t
  induction t with
  | var x => exact fun ρ τ h => by rw [eval, eval]; exact h _ _ (by simp [Tm.fv])
  | arith op ts ih =>
    intro ρ τ h
    rw [eval, eval]
    apply congrArg (Arithmetic.natOp op)
    funext i
    exact ih i ρ τ fun j x hx => h j x (by simp [Tm.fv]; exact ⟨i,hx⟩)
  | apply a t ia it =>
    intro ρ τ h
    rw [eval, eval, ia ρ τ (fun j x hx => h j x (Finset.mem_union_left _ hx)),
      it ρ τ (fun j x hx => h j x (Finset.mem_union_right _ hx))]
  | even a ih =>
    intro ρ τ h
    rw [eval, eval, ih ρ τ h]

theorem eval_subst : Expected.eval_subst := by
  intro k t
  induction t <;> intros <;> simp only [Tm.subst, eval, *] <;> rfl

theorem setVar_other (ρ : Env) {k x} (v : Val k) {j y}
    (h : (j,y) ≠ (k,x)) : setVar ρ k x v j y = ρ j y := by
  by_cases e : k = j
  · subst j
    simp [setVar, show x ≠ y from fun he => h (by rw [he])]
  · simp [setVar,e]

theorem realizes_congr : Expected.realizes_congr := by
  intro A
  induction A with
  | bot => intros; simp [realizes]
  | equal s t =>
    intro ρ τ h e
    rw [realizes, realizes, eval_congr s ρ τ (fun j x hx => h j x (Finset.mem_union_left _ hx)),
      eval_congr t ρ τ (fun j x hx => h j x (Finset.mem_union_right _ hx))]
  | conj A B ia ib | disj A B ia ib | imp A B ia ib =>
    intro ρ τ h e
    have l := ia ρ τ (fun j x hx => h j x (Finset.mem_union_left _ hx))
    have r := ib ρ τ (fun j x hx => h j x (Finset.mem_union_right _ hx))
    simp only [realizes,l,r]
  | all k x A ih | ex k x A ih =>
    intro ρ τ h e
    have q (a : Val k) := ih (setVar ρ k x a) (setVar τ k x a) (by
      intro j y hy
      by_cases he : (j,y) = (k,x)
      · cases he
        simp [setVar]
      · rw [setVar_other _ _ he, setVar_other _ _ he]
        exact h _ _ (Finset.mem_erase.mpr ⟨he,hy⟩))
    simp only [realizes,q]

private theorem binder_fresh (σ : Sub) (k x) (A : Form) (j y)
    (h : (j,y) ∈ A.fv.erase (k,x)) :
    (k,binderName σ k x A) ∉ (σ j y).fv := by
  let used := (A.fv.erase (k,x)).biUnion fun p => (σ p.1 p.2).fv
  intro hm
  have hu : (k,binderName σ k x A) ∈ used := Finset.mem_biUnion.mpr ⟨(j,y),h,hm⟩
  by_cases hx : (k,x) ∈ used
  · have hl : binderName σ k x A ≤ used.sup Prod.snd := Finset.le_sup (f := Prod.snd) hu
    have eq : binderName σ k x A = used.sup Prod.snd + 1 := ite_eq_left hx
    exact Nat.not_succ_le_self _ (eq ▸ hl)
  · exact hx (by rwa [show binderName σ k x A = x from ite_eq_right hx] at hu)

private theorem binder_env (σ : Sub) (k x) (A : Form) (ρ : Env) (v : Val k) :
    let b := binderName σ k x A
    ∀ j y, (j,y) ∈ A.fv →
      eval (setVar ρ k b v) (update σ x (.var (k := k) b) j y) =
      setVar (fun l z => eval ρ (σ l z)) k x v j y := by
  intro b j y hy
  by_cases he : (j,y) = (k,x)
  · cases he
    simp [update,eval,setVar]
  rw [setVar_other _ _ he]
  have hu : update σ x (.var (k := k) b) j y = σ j y := by
    by_cases hj : k = j
    · subst j
      simp [update, show x ≠ y from fun h => he (by rw [h])]
    · simp [update,hj]
  rw [hu]
  apply eval_congr
  intro l z hz
  apply setVar_other
  intro hh
  exact binder_fresh σ k x A j y (Finset.mem_erase.mpr ⟨he,hy⟩) (hh ▸ hz)

theorem realizes_subst : Expected.realizes_subst := by
  intro A
  induction A with
  | all k x A ih | ex k x A ih =>
    intro σ ρ e
    have h (v : Val k) := realizes_congr A _ _ (binder_env σ k x A ρ v)
    simp only [Form.subst,realizes,ih,h]
  | equal s t =>
    intro σ ρ e
    rw [Form.subst,realizes,realizes,eval_subst s σ ρ,eval_subst t σ ρ]
  | _ => intros; simp only [Form.subst,realizes, *]

theorem realizes_inst : Expected.realizes_inst := by
  intro A k x t ρ e
  rw [Form.inst, realizes_subst]
  apply realizes_congr
  intro j y _
  by_cases h : k = j
  · subst j
    by_cases hxy : x = y <;> simp [update,setVar,hxy,eval]
  · simp [update,setVar,h,eval]

theorem evenIndex : Expected.evenIndex := by
  have h : Partrec₂ (fun i n : Nat => Kleene.app i (n * 2)) :=
    Partrec₂.comp Kleene.universal .fst (Primrec.nat_mul.to_comp.comp .snd (.const 2))
  obtain ⟨e,he⟩ := (Kleene.representation _).mp
    (Partrec₂.comp h Pair.fstT_pr.to_comp Pair.sndT_pr.to_comp)
  obtain ⟨s,hs,es⟩ := Kleene.specialization
  have eq (i n) : Kleene.app (s e i) n = Kleene.app i (n * 2) := by
    simp only [(es e i n).1, he, (Pair.projections i n).1, (Pair.projections i n).2]
  refine ⟨s e, hs.comp (.const e) .id, eq, ?_⟩
  intro i a ha
  simp only [Names] at ha ⊢
  intro n
  rw [eq]
  exact ha _

private theorem combine {f g : Nat → Part Nat} {op : Nat → Nat → Part Nat}
    (hf : Partrec f) (hg : Partrec g) (ho : Partrec₂ op) :
    Partrec fun u => (f u).bind fun i => (g u).bind (op i) := by
  apply Partrec.bind hf
  exact Partrec.bind (hg.comp Computable.fst)
    (ho.comp (Computable.snd.comp Computable.fst) Computable.snd)

theorem compileTerm : Expected.compileTerm := by
  intro k t read hr
  induction t with
  | @var j x =>
    refine ⟨_, (hr j x).partrec, fun u ρ h => ⟨_, Part.mem_some _, ?_⟩⟩
    rw [eval]
    exact h _ _ (by simp [Tm.fv])
  | even a ih =>
    obtain ⟨s,hs,_,es⟩ := evenIndex
    obtain ⟨f,hf,ef⟩ := ih
    refine ⟨fun u => (f u).map s, hf.map (hs.comp Computable.snd), ?_⟩
    intro u ρ h
    obtain ⟨i,hi,ei⟩ := ef u ρ h
    rw [eval]
    exact ⟨_, Part.mem_map s hi, es _ _ ei⟩
  | apply a t ia it =>
    obtain ⟨f,hf,ef⟩ := ia
    obtain ⟨g,hg,eg⟩ := it
    refine ⟨_, combine hf hg Kleene.universal, ?_⟩
    intro u ρ h
    obtain ⟨i,hi,ei⟩ := ef u ρ fun j x hx => h j x (Finset.mem_union_left _ hx)
    obtain ⟨n,hn,en⟩ := eg u ρ fun j x hx => h j x (Finset.mem_union_right _ hx)
    simp only [Names] at ei en
    rw [en] at hn
    rw [eval]
    exact ⟨_, Part.mem_bind hi (Part.mem_bind hn (ei _).1), rfl⟩
  | arith op ts ih =>
    simp only [Tm.fv, Finset.mem_biUnion, Finset.mem_univ, true_and, eval, Names] at *
    cases op with
    | zero => exact ⟨_, (Computable.const 0).partrec, fun _ _ _ => ⟨_,Part.mem_some _,rfl⟩⟩
    | succ =>
      obtain ⟨f,hf,ef⟩ := ih 0
      refine ⟨fun u => (f u).map Nat.succ, hf.map (Primrec.succ.to_comp.comp Computable.snd), ?_⟩
      intro u ρ h
      obtain ⟨i,hi,ei⟩ := ef u ρ fun j x hx => h j x ⟨0,hx⟩
      rw [ei] at hi
      exact ⟨_,Part.mem_map _ hi,rfl⟩
    | add =>
      obtain ⟨f,hf,ef⟩ := ih 0
      obtain ⟨g,hg,eg⟩ := ih 1
      refine ⟨_, combine hf hg Primrec.nat_add.to_comp.partrec₂, ?_⟩
      intro u ρ h
      obtain ⟨i,hi,ei⟩ := ef u ρ fun j x hx => h j x ⟨0,hx⟩
      obtain ⟨n,hn,en⟩ := eg u ρ fun j x hx => h j x ⟨1,hx⟩
      rw [ei] at hi
      rw [en] at hn
      exact ⟨_,Part.mem_bind hi (Part.mem_bind hn (Part.mem_some _)),rfl⟩
    | mul =>
      obtain ⟨f,hf,ef⟩ := ih 0
      obtain ⟨g,hg,eg⟩ := ih 1
      refine ⟨_, combine hf hg Primrec.nat_mul.to_comp.partrec₂, ?_⟩
      intro u ρ h
      obtain ⟨i,hi,ei⟩ := ef u ρ fun j x hx => h j x ⟨0,hx⟩
      obtain ⟨n,hn,en⟩ := eg u ρ fun j x hx => h j x ⟨1,hx⟩
      rw [ei] at hi
      rw [en] at hn
      exact ⟨_,Part.mem_bind hi (Part.mem_bind hn (Part.mem_some _)),rfl⟩

theorem eval_lift (t : Arithmetic.Tm []) (ρ : Env) :
    eval ρ (liftTerm t) = Realizability.value (ρ .num) t := by
  induction t with
  | var => rfl
  | func op ts ih =>
    rw [liftTerm,eval]
    exact congrArg (Arithmetic.natOp op) (funext ih)

private theorem num_set (ρ : Env) (x n : Nat) :
    setVar ρ .num x n .num = Function.update (ρ .num) x n := by
  funext y
  by_cases h : x = y
  · subst y; simp [setVar,Function.update]; rfl
  · simp [setVar,h,Function.update,Ne.symm h]

theorem ordinary_lift : Expected.ordinary_lift := by
  intro A
  unfold Realizability.ordinary
  induction A with
  | atom r _ => exact Fin.elim0 r.val
  | equal _ t u =>
    intro ρ e
    erw [liftForm, realizes, eval_lift, eval_lift, Realizability.realizes.eq_def]
    simp; rfl
  | all x A ih | ex x A ih =>
    intro ρ e
    erw [liftForm,realizes,Realizability.realizes.eq_def]
    simp only [ih,Names,Val]
    simp [num_set]; rfl
  | _ =>
    intro ρ e
    erw [liftForm,realizes,Realizability.realizes.eq_def]
    simp [*]

end PC2D1.FND04.BinaryLanguage
