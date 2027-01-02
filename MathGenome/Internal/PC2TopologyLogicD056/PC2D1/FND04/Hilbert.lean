import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Hilbert
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

namespace PC2D1.FND04.Hilbert
open FirstOrder HilbertSyntax Function
universe u v w
variable {L : Language.{u,v}} {n : Nat}
local notation "V" => Language.Term.var
local notation "BF" => Language.BoundedFormula
local notation "FO" => FOL.Formula
local notation "A" => FOL.WithEq
local notation "J" => JointFoundations.FND03.NamedFormula

private theorem trVar (t : FOL.Term L) (g : Nat → Nat ⊕ Fin n) (x : Nat) :
    x ∈ (t.relabel g).varFinsetLeft ↔ ∃ z ∈ t.varFinset, g z = .inl x := by
  induction t with
  | var z => cases h : g z <;> simp [h,eq_comm]
  | func f ts ih => simp [ih]; grind

private theorem freeAt (a : A L) (g : Nat → Nat ⊕ Fin n) (x : Nat) :
    x ∈ (encodeAt g a).freeVarFinset ↔ ∃ z ∈ a.fv, g z = .inl x := by
  induction a generalizing n with
  | all y a ih | ex y a ih =>
    simp only [encodeAt,Language.BoundedFormula.ex,Language.BoundedFormula.not,Language.BoundedFormula.freeVarFinset,Finset.mem_union,
      Finset.notMem_empty,or_false,ih,FOL.Formula.fv,Finset.mem_erase]
    have e (z : Nat) : push g y z = .inl x ↔ z ≠ y ∧ g z = .inl x := by
      by_cases h : z = y
      · simp [push,h]
      cases hz : g z <;> simp [push,h,hz]
    simp only [e]
    grind
  | _ => simp [encodeAt,FOL.Formula.fv,Language.BoundedFormula.not,trVar, *] <;> grind

theorem free (a : A L) : (encode a).freeVarFinset = a.fv := by
  ext x
  simp [encode,freeAt]

private theorem termCong {α β γ : Type} [DecidableEq α] (t : L.Term α)
    (f : α → β) (g : β → γ) (k : α → γ) (h : ∀ x ∈ t.varFinset, g (f x) = k x) :
    (t.relabel f).relabel g = t.relabel k := by
  induction t with
  | var x => simp [h x (by simp)]
  | func r ts ih =>
    simp only [Language.Term.relabel]
    congr 1
    funext i
    exact ih i fun x hx => h x (by simp; exact ⟨i,hx⟩)

private theorem encRel (a : A L) {m : Nat} (g : Nat → Nat ⊕ Fin n)
    (f : Nat → Nat ⊕ Fin m) :
    (encodeAt g a).relabel f = encodeAt (Language.BoundedFormula.relabelAux f n ∘ g) a := by
  induction a generalizing n with
  | atom r ts =>
    simp only [encodeAt,Language.BoundedFormula.relabel,Language.BoundedFormula.mapTermRel]
    congr 1
    funext i
    exact termCong _ _ _ _ fun _ _ => rfl
  | equal =>
    simp only [encodeAt,Language.BoundedFormula.relabel,Language.BoundedFormula.mapTermRel]
    congr 1 <;> exact termCong _ _ _ _ fun _ _ => rfl
  | all x a ih | ex x a ih =>
    have e : Language.BoundedFormula.relabelAux f (n+1) ∘ push g x = push (Language.BoundedFormula.relabelAux f n ∘ g) x := by
      funext z
      by_cases hz : z = x
      · simp [hz,push,Language.BoundedFormula.relabelAux,Fin.ext_iff]
      cases hg : g z with
      | inl i => cases hf : f i <;> simp [hz,push,hg,hf,Language.BoundedFormula.relabelAux,Fin.ext_iff]
      | inr i => simp [hz,push,hg,Language.BoundedFormula.relabelAux,Fin.ext_iff]
    simp [encodeAt,ih,e]
  | _ => simp [encodeAt, *]

theorem encAll (x : Nat) (a : A L) :
    encode (.all x a) = JointFoundations.FND03.forallName x (encode a) := by
  unfold encode JointFoundations.FND03.forallName JointFoundations.FND03.bindName
  rw [encodeAt,encRel]
  congr 2
  funext z
  by_cases h : z = x <;> simp [push,h,Language.BoundedFormula.relabelAux]
  rfl

private def liftT (n : Nat) (τ : Nat → FOL.Term L) : Nat ⊕ Fin n → L.Term (Nat ⊕ Fin n) :=
  Sum.elim (Language.Term.relabel Sum.inl ∘ τ) (V ∘ Sum.inr)

private theorem termSub (t : FOL.Term L) (g k : Nat → Nat ⊕ Fin n) (σ τ : Nat → FOL.Term L)
    (h : ∀ z ∈ t.varFinset, (σ z).relabel k = liftT n τ (g z)) :
    (t.subst σ).relabel k = (t.relabel g).subst (liftT n τ) := by
  induction t with
  | var z => exact h z (by simp)
  | func r ts ih =>
    simp only [Language.Term.relabel,Language.Term.subst]
    congr 1
    funext i
    exact ih i fun z hz => h z (by simp; exact ⟨i,hz⟩)

private theorem subAt (a : A L) (g k : Nat → Nat ⊕ Fin n) (σ τ : Nat → FOL.Term L)
    (h : ∀ z ∈ a.fv, (σ z).relabel k = liftT n τ (g z)) :
    encodeAt k (a.subst σ) = (encodeAt g a).subst τ := by
  induction a generalizing n σ with
  | atom r ts =>
    simp only [FOL.Formula.subst,encodeAt,Language.BoundedFormula.subst,Language.BoundedFormula.mapTermRel]
    congr 1
    funext i
    exact termSub _ _ _ _ _ fun z hz => h z (by simp [FOL.Formula.fv]; exact ⟨i,hz⟩)
  | equal =>
    simp only [FOL.Formula.subst,encodeAt,Language.BoundedFormula.subst,Language.BoundedFormula.mapTermRel]
    congr 1
    · exact termSub _ _ _ _ _ fun z hz => h z (Finset.mem_union_left _ hz)
    · exact termSub _ _ _ _ _ fun z hz => h z (Finset.mem_union_right _ hz)
  | bot => rfl
  | conj a b ih jh | disj a b ih jh | imp a b ih jh =>
    have i := ih g k σ (fun z hz => h z (Finset.mem_union_left _ hz))
    have j := jh g k σ (fun z hz => h z (Finset.mem_union_right _ hz))
    simp only [FOL.Formula.subst,encodeAt,i,j]
    rfl
  | all x a ih | ex x a ih =>
    let y := a.binderName x σ
    have e := ih (push g x) (push k y) (update σ x (V y)) (by
      intro z hz
      by_cases hx : z = x
      · simp [hx,push,liftT]
      let f : Nat ⊕ Fin n → Nat ⊕ Fin (n+1) := Sum.map id Fin.castSucc
      rw [update_of_ne hx, ← termCong (σ z) k f (push k y) (by
        intro i hi
        have ne : i ≠ y := fun q => FOL.SubProof.fresh a x σ z
          (Finset.mem_erase.mpr ⟨hx,hz⟩) (q ▸ hi : y ∈ (σ z).varFinset)
        simp [push,ne,f]),h z (Finset.mem_erase.mpr ⟨hx,hz⟩)]
      cases hg : g z <;> simp [push,hx,hg,liftT,f,comp_def])
    simp only [FOL.Formula.subst,encodeAt,e,y]
    rfl

theorem substitution (a : A L) (σ : Nat → FOL.Term L) :
    encode (a.subst σ) = (encode a).subst σ :=
  subAt a _ _ _ _ fun _ _ => rfl

private theorem restrictBack (p : L.BoundedFormula Nat n) (f : p.freeVarFinset → Empty) :
    (p.restrictFreeVar f).relabel (n := 0) (Sum.inl ∘ Empty.elim : Empty → Nat ⊕ Fin 0) =
      p.castLE (ge_of_eq (Nat.zero_add n)) := by
  rw [← Language.BoundedFormula.relabel_sumInl]
  have ht {m} (t : L.Term (Nat ⊕ Fin m)) (k : t.varFinsetLeft → Empty) :
      (t.restrictVarLeft k).relabel (Language.BoundedFormula.relabelAux (Sum.inl ∘ Empty.elim : Empty → Nat ⊕ Fin 0) m) =
      t.relabel (Language.BoundedFormula.relabelAux (Sum.inl : Nat → Nat ⊕ Fin 0) m) := by
    induction t with
    | var z =>
      cases z with
      | inl i => exact (k ⟨i,by simp⟩).elim
      | inr => rfl
    | func r ts ih => simp [Language.Term.restrictVarLeft,ih]
  induction p with
  | equal | rel => simp [Language.BoundedFormula.restrictFreeVar,Language.BoundedFormula.relabel,Language.BoundedFormula.mapTermRel,ht]
  | all p ih => rw [Language.BoundedFormula.restrictFreeVar,Language.BoundedFormula.relabel_all,Language.BoundedFormula.relabel_all]; exact congrArg Language.BoundedFormula.all (ih f)
  | _ => simp [-Language.BoundedFormula.relabel_sumInl,Language.BoundedFormula.restrictFreeVar, *]

theorem closed (s : Sentence L) :
    ∃ p : L.Sentence, JointFoundations.FND03.asNamed p = encode s.val.toFOL := by
  let f : (encode s.val.toFOL).freeVarFinset → Empty := fun i =>
    False.elim (by obtain ⟨i,h⟩ := i; rw [free,show s.val.toFOL.fv = ∅ from s.property] at h; simp at h)
  refine ⟨(encode s.val.toFOL).restrictFreeVar f, ?_⟩
  simpa [JointFoundations.FND03.asNamed,Language.Formula.relabel] using restrictBack (encode s.val.toFOL) f

private theorem ontoAt (p : L.BoundedFormula Nat n) (g : Nat → Nat ⊕ Fin n)
    (hf : ∀ z ∈ p.freeVarFinset, g z = .inl z)
    (hb : ∀ i, ∃ z, g z = .inr i) :
    ∃ a : A L, Basic a ∧ encodeAt g a = p := by
  have ht {n : Nat} (g : Nat → Nat ⊕ Fin n) (k : Fin n → Nat) (hk : ∀ i, g (k i) = .inr i) (t : L.Term (Nat ⊕ Fin n)) (h : ∀ z ∈ t.varFinsetLeft, g z = .inl z) :
      (t.relabel (Sum.elim id k)).relabel g = t := by
    induction t with
    | var z => cases z <;> simp [hk]; exact h _ (by simp)
    | func r ts ih =>
      simp only [Language.Term.relabel]
      congr 1
      funext i
      exact ih i fun z hz => h z (by simp; exact ⟨i,hz⟩)
  induction p with
  | falsum => exact ⟨_,.bot,rfl⟩
  | equal t s =>
    choose k hk using hb
    refine ⟨_,.equal (t.relabel (Sum.elim id k)) (s.relabel (Sum.elim id k)),?_⟩
    rw [encodeAt,ht g k hk t (fun z hz => hf z (Finset.mem_union_left _ hz)),
      ht g k hk s (fun z hz => hf z (Finset.mem_union_right _ hz))]
  | rel r ts =>
    choose k hk using hb
    refine ⟨_,.atom r (fun i => (ts i).relabel (Sum.elim id k)),?_⟩
    rw [encodeAt]
    congr 1
    funext i
    exact ht g k hk _ fun z hz => hf z (by simp; exact ⟨i,hz⟩)
  | imp p q ih jh =>
    obtain ⟨a,ha,ea⟩ := ih g (fun z hz => hf z (Finset.mem_union_left _ hz)) hb
    obtain ⟨b,hb,eb⟩ := jh g (fun z hz => hf z (Finset.mem_union_right _ hz)) hb
    exact ⟨_,.imp ha hb,by rw [encodeAt,ea,eb]⟩
  | @all m p ih =>
    choose k hk using hb
    let x := (p.freeVarFinset ∪ Finset.univ.image k).sup id + 1
    have hx : x ∉ p.freeVarFinset ∪ Finset.univ.image k :=
      fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
    have hf' (z) (hz : z ∈ p.freeVarFinset) : push g x z = .inl z := by
      have ne : z ≠ x := fun e => hx (Finset.mem_union_left _ (e ▸ hz))
      simp [push,ne,hf z hz]
    have hb' (i : Fin (m+1)) : ∃ z, push g x z = .inr i := by
      refine Fin.lastCases ⟨x,by simp [push]⟩ (fun j => ?_) i
      have ne : k j ≠ x := fun e => hx (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩))
      refine ⟨k j,by simp [push,ne,hk]⟩
    obtain ⟨a,ha,ea⟩ := ih (push g x) hf' hb'
    exact ⟨_,.all x ha,by rw [encodeAt,ea]⟩

theorem onto (p : J L) : ∃ a : A L, Basic a ∧ encode a = p :=
  ontoAt p Sum.inl (fun _ _ => rfl) fun i => Fin.elim0 i

theorem basicLocal (a : Formula L) : Basic a.toFOL := by
  induction a with
  | atom => exact .atom _ _
  | equal => exact .equal _ _
  | neg _ ih => exact .imp ih .bot
  | imp _ _ ih jh => exact .imp ih jh
  | all _ _ ih => exact .all _ ih

private def tag (n : Nat) : Nat ⊕ Fin n → Nat
  | .inl x => 2*x
  | .inr i => 2*(n-1-i.val)+1

private theorem tagInj (n : Nat) : Injective (tag n) := by
  intro x y h
  cases x <;> cases y <;> simp [tag,Fin.ext_iff] at * <;> omega

private def readCode : ∀ {n}, L.BoundedFormula Nat n → A L
  | _, .falsum => .bot
  | n, .equal t s => .equal rfl (t.relabel (tag n)) (s.relabel (tag n))
  | n, .rel r ts => .atom r fun i => (ts i).relabel (tag n)
  | _, .imp a b => .imp (readCode a) (readCode b)
  | _, .all a => .all 0 (readCode a)

private theorem readInj {p q : L.BoundedFormula Nat n} (h : readCode p = readCode q) :
    p = q := by
  classical
  let undo (n : Nat) := Function.invFun (tag n)
  have et {m} (t : L.Term (Nat ⊕ Fin m)) : (t.relabel (tag m)).relabel (undo m) = t := by
    rw [Language.Term.relabel_relabel,show undo m ∘ tag m = id from
      funext (Function.leftInverse_invFun (tagInj m)),Language.Term.relabel_id]
  induction p with
  | falsum => cases q <;> simp_all [readCode]
  | equal t s =>
    cases q <;> simp [readCode] at h
    obtain ⟨h1,h2⟩ := h
    rw [← et t, ← et s,h1,h2,et,et]
  | @rel m l r ts =>
    cases q <;> simp [readCode] at h
    obtain ⟨rfl,he,hs⟩ := h
    cases he
    congr 1
    funext i
    have e := congrFun (eq_of_heq hs) i
    rw [← et (ts i),e,et]
  | imp a b ih jh => cases q <;> simp [readCode] at h; rw [ih h.1,jh h.2]
  | all a ih => cases q <;> simp [readCode] at h; rw [ih h]

private theorem readAt {a : A L} (ha : Basic a) (g : Nat → Nat ⊕ Fin n) (Γ : List Nat)
    (h : tag n ∘ g = FOL.Formula.leafCode Γ) :
    readCode (encodeAt g a) = a.alphaCode Γ := by
  induction ha generalizing n Γ with
  | all x ha ih =>
    rw [encodeAt,readCode,FOL.Formula.alphaCode,ih _ (x::Γ)]
    funext z
    have e := congrFun h z
    by_cases hz : z = x
    · simp [push,hz,tag,FOL.Formula.leafCode]
    by_cases hm : z ∈ Γ <;> cases hg : g z <;>
      simp [comp_apply,hg,tag,push,hz,Ne.symm hz,hm,FOL.Formula.leafCode] at e ⊢ <;> omega
  | imp _ _ ih jh => rw [encodeAt,readCode,FOL.Formula.alphaCode,ih g Γ h,jh g Γ h]
  | _ => simp [encodeAt,readCode,FOL.Formula.alphaCode,h, *]

private theorem readEnc {a : A L} (ha : Basic a) : readCode (encode a) = a.alphaCode [] :=
  readAt ha _ [] (by funext z; simp [tag,FOL.Formula.leafCode])

theorem alpha (a b : Formula L) (h : a.Alpha b) : encode a.toFOL = encode b.toFOL :=
  readInj ((readEnc (basicLocal a)).trans (h.trans (readEnc (basicLocal b)).symm))

section Semantics
variable {M : Type w} [L.Structure M] [Nonempty M]

private theorem satAt (a : A L) (ρ : Nat → M) (v : Fin n → M) (g : Nat → Nat ⊕ Fin n) :
    (encodeAt g a).Realize ρ v ↔ a.Realize (Sum.elim ρ v ∘ g) := by
  classical
  induction a generalizing n with
  | all x a ih | ex x a ih =>
    have e (m : M) : Sum.elim ρ (Fin.snoc v m) ∘ push g x =
        update (Sum.elim ρ v ∘ g) x m := by
      funext z
      by_cases hz : z = x
      · simp [push,hz]
      cases hg : g z <;> simp [push,hz,hg]
    simp only [encodeAt,Language.BoundedFormula.realize_all,Language.BoundedFormula.realize_ex,FOL.Formula.Realize,ih,e]
  | _ => simp [encodeAt,Language.BoundedFormula.Realize,FOL.Formula.Realize,Language.Term.realize_relabel, *] <;> tauto

private theorem expandSat (a : A L) (ρ : Nat → M) :
    (Formula.expand a).toFOL.Realize ρ ↔ a.Realize ρ := by
  classical
  induction a generalizing ρ with
  | imp a b ih jh =>
    cases b <;> simp only [Formula.expand,Formula.toFOL,FOL.Formula.neg,FOL.Formula.Realize,ih] <;>
      first | rfl | exact imp_congr Iff.rfl (by simpa only [Formula.expand,Formula.toFOL,FOL.Formula.neg,FOL.Formula.Realize] using jh ρ)
  | _ => simp [Formula.expand,Formula.toFOL,Formula.ex,Formula.conj,Formula.disj,
      Formula.falsum,FOL.Formula.neg,FOL.Formula.Realize, *] <;> tauto

end Semantics

theorem truth (a : A L) {M : Type w} [L.Structure M] [Nonempty M] (ρ : Nat → M) :
    (Language.Formula.Realize (encode a) ρ ↔ a.Realize ρ) ∧
    ((Formula.expand a).toFOL.Realize ρ ↔ a.Realize ρ) :=
  ⟨satAt a ρ default Sum.inl,expandSat a ρ⟩

theorem toSub (a : Formula L) (σ : Nat → FOL.Term L) :
    (a.subst σ).toFOL = a.toFOL.subst σ := by
  induction a generalizing σ <;>
    simp [Formula.subst,Formula.toFOL,FOL.Formula.neg,FOL.Formula.subst, *]

private def patternJ : Pattern n → JointFoundations.FND03.PropPattern n
  | .letter i => .atom i
  | .neg p => .imp (patternJ p) .falsum
  | .imp p q => .imp (patternJ p) (patternJ q)

private theorem patEval (p : Pattern n) (v : Fin n → Prop) [DecidablePred v] :
    (patternJ p).eval v ↔ p.eval (fun i => decide (v i)) = true := by
  induction p <;> simp [patternJ,JointFoundations.FND03.PropPattern.eval,Pattern.eval, *,-Bool.not_eq_true,Bool.eq_false_iff] <;> tauto

@[simp] theorem encImp (a b : A L) : encode (.imp a b) = (encode a).imp (encode b) := rfl

private theorem patFill (p : Pattern n) (f : Fin n → Formula L) :
    encode (p.fill f).toFOL = (patternJ p).instantiate (fun i => encode (f i).toFOL) := by
  induction p <;> simp [patternJ,Pattern.fill,Formula.toFOL,FOL.Formula.neg,
    JointFoundations.FND03.PropPattern.instantiate, *] <;> rfl

private theorem encInst (a b : Formula L) (x : Nat) (t : FOL.Term L) (h : (a.inst x t).Alpha b) :
    encode b.toFOL = JointFoundations.FND03.substName x t (encode a.toFOL) := by
  rw [← alpha _ _ h,Formula.inst,toSub,substitution]
  rfl

theorem forward {T : Theory L} {a : Formula L} (h : Derives T a) :
    JointFoundations.FND03.Hilbert.Derives (translate T) (encode a.toFOL) := by
  classical
  obtain ⟨d⟩ := h
  induction d with
  | premise s hs =>
    obtain ⟨p,hp⟩ := closed s
    rw [← hp]
    exact ⟨.premise p ⟨s,hs,hp⟩⟩
  | taut p f h =>
    rw [patFill]
    exact ⟨.taut _ _ fun v => (patEval p v).mpr (h _)⟩
  | inst x a t b h =>
    rw [Formula.toFOL,encImp,Formula.toFOL,encAll,encInst _ _ _ _ h]
    exact ⟨.inst _ _ _⟩
  | dist x a b hx =>
    simp only [Formula.toFOL,encImp,encAll]
    exact ⟨.dist _ _ _ (by rw [free]; exact hx)⟩
  | refl t => exact ⟨.refl t⟩
  | replace x a s t b c hs ht =>
    simp only [Formula.toFOL,encImp,encInst _ _ _ _ hs,encInst _ _ _ _ ht]
    exact ⟨.replace x (encode a.toFOL) s t⟩
  | mp _ _ ih jh => exact JointFoundations.FND03.Derives.mp ih jh
  | gen x _ ih =>
    rw [Formula.toFOL,encAll]
    exact JointFoundations.FND03.Derives.gen ih x

theorem sound {T : Theory L} {a : Formula L} (h : Derives T a)
    (M : Type w) [L.Structure M] [Nonempty M] (hm : Models T M) (ρ : Nat → M) :
    a.toFOL.Realize ρ := by
  haveI : M ⊨ translate T := by
    constructor
    rintro s ⟨b,hb,e⟩
    apply (JointFoundations.FND03.realizeAsNamed s ρ).mp
    rw [e]
    exact (truth _ ρ).1.mpr (hm b hb ρ)
  exact (truth _ ρ).1.mp (JointFoundations.FND03.derivesSound (forward h) M ρ)

private def render : A L → Formula L
  | .bot => Formula.falsum
  | .atom r ts => .atom r ts
  | .equal _ t s => .equal t s
  | .imp a b => .imp (render a) (render b)
  | .all x a => .all x (render a)
  | .ex x a => Formula.ex x (render a)
  | .conj a b => Formula.conj (render a) (render b)
  | .disj a b => Formula.disj (render a) (render b)

private theorem renderFree {a : A L} (ha : Basic a) : (render a).toFOL.fv = a.fv := by
  induction ha <;> simp [render,Formula.falsum,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv, *]

private def fixBot : A L → A L
  | .bot => .imp (.all 0 (.equal rfl (.var 1) (.var 1))) .bot
  | .imp a b => .imp (fixBot a) (fixBot b)
  | .all x a => .all x (fixBot a)
  | a => a

private theorem renderCode {a : A L} (ha : Basic a) (Γ : List Nat) :
    (render a).toFOL.alphaCode Γ = fixBot (a.alphaCode Γ) := by
  induction ha generalizing Γ <;>
    simp [render,Formula.falsum,Formula.toFOL,FOL.Formula.neg,FOL.Formula.alphaCode,
      FOL.Formula.leafCode,fixBot, *]

private theorem subBasic {a : A L} (ha : Basic a) (σ : Nat → FOL.Term L) :
    Basic (a.subst σ) := by
  induction ha generalizing σ <;> simp only [FOL.Formula.subst] <;> constructor <;> solve_by_elim

private theorem renderSub {a : A L} (ha : Basic a) (σ : Nat → FOL.Term L) :
    render (a.subst σ) = (render a).subst σ := by
  induction ha generalizing σ with
  | all x ha ih =>
    simp only [render,FOL.Formula.subst,Formula.subst,ih,FOL.Formula.binderName,renderFree ha]
  | bot => simp [FOL.Formula.subst,render,Formula.falsum,Formula.subst,Formula.toFOL,FOL.Formula.binderName,
      FOL.Formula.fv]
  | _ => simp [render,Formula.subst,FOL.Formula.subst, *]

variable {T : Theory L} {a b c d : Formula L}

private theorem mp (h : Derives T (a.imp b)) (k : Derives T a) : Derives T b :=
  h.elim fun f => k.elim fun g => ⟨.mp f g⟩

private theorem gen (x : Nat) (h : Derives T a) : Derives T (.all x a) :=
  h.elim fun f => ⟨.gen x f⟩

private theorem selfInst (a : Formula L) (x : Nat) : (a.inst x (.var x)).Alpha a := by
  unfold Formula.Alpha Formula.inst
  rw [toSub,FOL.single,update_eq_self,FOL.SubProof.identity]
  rfl

private theorem transfer (h : a.Alpha b) : Derives T (a.imp b) :=
  mp ⟨.replace 0 a (.var 0) (.var 0) a b (selfInst a 0) ((selfInst a 0).trans h)⟩
    ⟨.refl _⟩

private theorem sameRender {p q : A L} (hp : Basic p) (hq : Basic q)
    (h : encode p = encode q) : (render p).Alpha (render q) := by
  unfold Formula.Alpha FOL.Formula.Alpha
  rw [renderCode hp,renderCode hq,← readEnc hp,← readEnc hq,h]

open Pattern in
private theorem compose (h : Derives T (a.imp b)) (k : Derives T (b.imp c)) :
    Derives T (a.imp c) := by
  have t : Derives T ((a.imp b).imp ((b.imp c).imp (a.imp c))) :=
    ⟨.taut (k := 3) (.imp (.imp (.letter 0) (.letter 1)) (.imp (.imp (.letter 1) (.letter 2))
      (.imp (.letter 0) (.letter 2)))) ![a,b,c] (by
        intro v; simp only [Pattern.eval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)⟩
  exact mp (mp t h) k

private theorem allMono (x : Nat) (h : Derives T (a.imp b)) :
    Derives T ((a.all x).imp (b.all x)) :=
  mp ⟨.dist x _ _ (by simp [Formula.fv,Formula.toFOL,FOL.Formula.fv])⟩
    (gen x (compose ⟨.inst x a (.var x) a (selfInst a x)⟩ h))

private theorem impMono (h : Derives T (c.imp a)) (k : Derives T (b.imp d)) :
    Derives T ((a.imp b).imp (c.imp d)) := by
  have t : Derives T ((c.imp a).imp ((b.imp d).imp ((a.imp b).imp (c.imp d)))) :=
    ⟨.taut (k := 4) (.imp (.imp (.letter 2) (.letter 0)) (.imp (.imp (.letter 1) (.letter 3))
      (.imp (.imp (.letter 0) (.letter 1)) (.imp (.letter 2) (.letter 3))))) ![a,b,c,d] (by
        intro v; simp only [Pattern.eval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)⟩
  exact mp (mp t h) k

private def yesF : Formula L := .all 0 (.equal (.var 0) (.var 0))
private theorem yesD : Derives T yesF := ⟨.gen 0 (.refl _)⟩

private def EquivD (T : Theory L) (a b : Formula L) :=
  Derives T (a.imp b) ∧ Derives T (b.imp a)

private theorem eqSelf (a : Formula L) : EquivD T a a :=
  ⟨transfer rfl,transfer rfl⟩

private theorem negEquiv (a : Formula L) : EquivD T (a.imp Formula.falsum) a.neg := by
  have h : Derives T (yesF.imp ((a.imp Formula.falsum).imp a.neg)) :=
    ⟨.taut (k := 2) (.imp (.letter 1) (.imp (.imp (.letter 0) (.neg (.letter 1)))
      (.neg (.letter 0)))) ![a,yesF] (by
        intro v; simp only [Pattern.eval]; cases v 0 <;> cases v 1 <;> rfl)⟩
  exact ⟨mp h yesD,⟨.taut (k := 2) (.imp (.neg (.letter 0)) (.imp (.letter 0) (.letter 1)))
    ![a,Formula.falsum] (by intro v; simp only [Pattern.eval]; cases v 0 <;> rfl)⟩⟩

private theorem expEquiv {p : A L} (hp : Basic p) :
    EquivD T (render p) (Formula.expand p) := by
  induction hp with
  | atom | equal | bot => exact eqSelf _
  | all x _ ih => exact ⟨allMono x ih.1, allMono x ih.2⟩
  | @imp p q _ _ ih jh =>
    have h := impMono ih.2 jh.1
    have k := impMono ih.1 jh.2
    cases q
    case bot =>
      exact ⟨compose h (negEquiv _).1,compose (negEquiv _).2 k⟩
    all_goals exact ⟨h,k⟩

theorem expandLocal (a : Formula L) : Formula.expand a.toFOL = a := by
  induction a with
  | imp a b ih jh =>
    cases b <;> simp only [Formula.toFOL,Formula.expand,FOL.Formula.neg] at jh ⊢ <;> simp only [ih,jh]
  | _ => simp [Formula.toFOL,Formula.expand,FOL.Formula.neg, *]

private def backPat : JointFoundations.FND03.PropPattern n → Pattern (n+1)
  | .atom i => .letter i.succ
  | .falsum => .neg (.letter 0)
  | .imp p q => .imp (backPat p) (backPat q)

private theorem backEval (p : JointFoundations.FND03.PropPattern n) (v : Fin (n+1) → Bool)
    (hv : v 0 = true) : (backPat p).eval v = true ↔ p.eval (fun i => v i.succ = true) := by
  induction p <;> simp [backPat,Pattern.eval,JointFoundations.FND03.PropPattern.eval,
    hv,-Bool.not_eq_true,Bool.eq_false_iff, *] <;> tauto

private def fillCore (f : Fin n → A L) : JointFoundations.FND03.PropPattern n → A L
  | .atom i => f i
  | .falsum => .bot
  | .imp p q => .imp (fillCore f p) (fillCore f q)

private theorem fillFacts (p : JointFoundations.FND03.PropPattern n) (f : Fin n → A L)
    (h : ∀ i, Basic (f i)) :
    Basic (fillCore f p) ∧ encode (fillCore f p) = p.instantiate (fun i => encode (f i)) ∧
    render (fillCore f p) = (backPat p).fill (Fin.cons yesF (render ∘ f)) := by
  induction p with
  | atom i => exact ⟨h i,rfl,by simp [fillCore,backPat,Pattern.fill]⟩
  | falsum => exact ⟨.bot,rfl,rfl⟩
  | imp a b ih jh =>
    exact ⟨.imp ih.1 jh.1,by rw [fillCore,encImp,ih.2.1,jh.2.1]; rfl,
      by rw [fillCore,render,ih.2.2,jh.2.2]; rfl⟩

private def Pulled (T : Theory L) (p : J L) :=
  ∃ a : A L, Basic a ∧ encode a = p ∧ Derives T (render a)

private theorem pull {p : J L} (h : JointFoundations.FND03.Hilbert.Derives (translate T) p) :
    Pulled T p := by
  classical
  obtain ⟨d⟩ := h
  induction d with
  | premise s hs =>
    obtain ⟨a,ha,e⟩ := hs
    refine ⟨_,basicLocal a.val,e.symm,mp (expEquiv (basicLocal a.val)).2 ?_⟩
    rw [expandLocal]
    exact ⟨.premise a ha⟩
  | taut p f h =>
    choose g hg he using fun i => onto (f i)
    obtain ⟨hb,eq,er⟩ := fillFacts p g hg
    refine ⟨_,hb,by simpa only [he] using eq,?_⟩
    rw [er]
    have ht : Derives T (yesF.imp ((backPat p).fill (Fin.cons yesF (render ∘ g)))) :=
      ⟨.taut (k := _+1) (.imp (.letter 0) (backPat p)) (Fin.cons yesF (render ∘ g)) (by
        intro v
        cases e : v 0 with
        | false => simp [Pattern.eval,e]
        | true => simp [Pattern.eval,e,(backEval p v e).mpr (h _)])⟩
    exact mp ht yesD
  | inst x p t =>
    obtain ⟨a,ha,rfl⟩ := onto p
    refine ⟨_,.imp (.all x ha) (subBasic ha (FOL.single x t)),?_,?_⟩
    · rw [encImp,encAll,substitution]; rfl
    · rw [render,render,renderSub ha]
      exact ⟨.inst x (render a) t _ rfl⟩
  | dist x p q h =>
    obtain ⟨a,ha,rfl⟩ := onto p
    obtain ⟨b,hb,rfl⟩ := onto q
    refine ⟨_,.imp (.all x (.imp ha hb)) (.imp ha (.all x hb)),?_,?_⟩
    · simp only [encImp,encAll]
    · simp only [render]
      exact ⟨.dist x _ _ (by rw [Formula.fv,renderFree ha,← free]; exact h)⟩
  | refl t => exact ⟨_,.equal t t,rfl,⟨.refl t⟩⟩
  | replace x p s t =>
    obtain ⟨a,ha,rfl⟩ := onto p
    refine ⟨_,.imp (.equal s t) (.imp (subBasic ha (FOL.single x s))
      (subBasic ha (FOL.single x t))),?_,?_⟩
    · rw [encImp,encImp,substitution,substitution]; rfl
    · simp only [render,renderSub ha]
      exact ⟨.replace x (render a) s t _ _ rfl rfl⟩
  | @mp p q _ _ ih jh =>
    obtain ⟨a,ha,ea,da⟩ := ih
    obtain ⟨b,hb,eb,db⟩ := jh
    obtain ⟨c,hc,ec⟩ := onto q
    have e : encode a = encode (b.imp c) := by rw [encImp,eb,ec,ea]
    have d := mp (transfer (sameRender ha (.imp hb hc) e)) da
    exact ⟨_,hc,ec,mp d db⟩
  | gen x _ ih =>
    obtain ⟨a,ha,ea,da⟩ := ih
    exact ⟨_,.all x ha,by rw [encAll,ea],gen x da⟩

private theorem returnProof {p : A L} (hp : Basic p)
    (h : JointFoundations.FND03.Hilbert.Derives (translate T) (encode p)) :
    Derives T (Formula.expand p) := by
  obtain ⟨a,ha,ea,da⟩ := pull h
  exact mp (expEquiv hp).1 (mp (transfer (sameRender ha hp ea)) da)

theorem localBridge (T : Theory L) (a : Formula L) :
    Derives T a ↔ JointFoundations.FND03.Hilbert.Derives (translate T) (encode a.toFOL) := by
  refine ⟨forward,fun h => ?_⟩
  simpa only [expandLocal] using returnProof (basicLocal a) h

theorem complete (T : Theory L) (s : Sentence L) :
    Proves T s ↔ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], Models T M →
      ∀ ρ : Nat → M, s.val.toFOL.Realize ρ := by
  refine ⟨fun h => sound h,fun h => ?_⟩
  apply (localBridge T s.val).mpr
  obtain ⟨p,hp⟩ := closed s
  rw [← hp]
  apply (JointFoundations.FND03.strongCompleteness (translate T) p).mpr
  apply Language.Theory.models_sentence_iff.mpr
  intro M
  let ρ : Nat → M := fun _ => Classical.arbitrary M
  apply (JointFoundations.FND03.realizeAsNamed p ρ).mp
  rw [hp]
  apply (truth _ ρ).1.mpr
  apply h M _ ρ
  intro a ha η
  obtain ⟨q,hq⟩ := closed a
  apply (truth _ η).1.mp
  rw [← hq]
  exact (JointFoundations.FND03.realizeAsNamed q η).mpr
    ((translate T).realize_sentence_of_mem (show q ∈ translate T from ⟨a,ha,hq⟩))

section Library
open JointFoundations.FND03
variable {U : L.Theory} {p q r s : J L}

private theorem jImp (h : JointFoundations.FND03.Derives U (r.imp p))
    (k : JointFoundations.FND03.Derives U (q.imp s)) :
    JointFoundations.FND03.Derives U ((p.imp q).imp (r.imp s)) := by
  have t : JointFoundations.FND03.Derives U
      ((r.imp p).imp ((q.imp s).imp ((p.imp q).imp (r.imp s)))) :=
    ⟨.taut (k := 4) (.imp (.imp (.atom 2) (.atom 0)) (.imp (.imp (.atom 1) (.atom 3))
      (.imp (.imp (.atom 0) (.atom 1)) (.imp (.atom 2) (.atom 3))))) ![p,q,r,s]
      (fun _ a b c d => b (c (a d)))⟩
  exact (t.mp h).mp k

private theorem jSelf (p : J L) : JointFoundations.FND03.Derives U (p.imp p) :=
  ⟨.taut (k := 1) (.imp (.atom 0) (.atom 0)) (fun _ => p) (fun _ a => a)⟩

private theorem jRender {a : A L} (ha : Basic a) :
    JointFoundations.FND03.Derives (translate T) ((encode (render a).toFOL).imp (encode a)) ∧
    JointFoundations.FND03.Derives (translate T) ((encode a).imp (encode (render a).toFOL)) := by
  induction ha with
  | atom | equal => exact ⟨jSelf _,jSelf _⟩
  | bot =>
    let P := encode (yesF (L := L)).toFOL
    have u : JointFoundations.FND03.Derives (translate T) (P.imp ((P.imp ⊥).imp ⊥)) :=
      ⟨.taut (k := 1) (.imp (.atom 0) (.imp (.imp (.atom 0) .falsum) .falsum))
        (fun _ => P) (fun _ a b => b a)⟩
    exact ⟨u.mp (forward yesD),⟨.taut (k := 1) (.imp .falsum (.imp (.atom 0) .falsum))
      (fun _ => P) (fun _ a _ => a)⟩⟩
  | imp _ _ ih jh => exact ⟨jImp ih.2 jh.1,jImp ih.1 jh.2⟩
  | all x _ ih =>
    simp only [render,Formula.toFOL,encAll]
    exact ⟨universalMono x ih.1,universalMono x ih.2⟩
end Library

theorem bridge (T : Theory L) (p : A L) (hp : Basic p) :
    Derives T (Formula.expand p) ↔ JointFoundations.FND03.Hilbert.Derives (translate T) (encode p) :=
  ⟨fun h => (jRender (T := T) hp).1.mp (forward (mp (expEquiv hp).2 h)),returnProof hp⟩

theorem weaken {U : Theory L} (h : Derives T a) (e : T ⊆ U) : Derives U a := by
  obtain ⟨t⟩ := h
  induction t with
  | premise s hs => exact ⟨.premise s (e hs)⟩
  | taut p f h => exact ⟨.taut p f h⟩
  | inst x a t b h => exact ⟨.inst x a t b h⟩
  | dist x a b h => exact ⟨.dist x a b h⟩
  | refl t => exact ⟨.refl t⟩
  | replace x a s t b c hs ht => exact ⟨.replace x a s t b c hs ht⟩
  | mp _ _ ih jh => exact mp ih jh
  | gen x _ ih => exact gen x ih

private theorem addHyp (a : Formula L) (h : Derives T b) : Derives T (a.imp b) :=
  mp ⟨.taut (k := 2) (.imp (.letter 1) (.imp (.letter 0) (.letter 1))) ![a,b]
    (by intro v; simp only [Pattern.eval]; cases v 1 <;> cases v 0 <;> rfl)⟩ h

theorem deduction (s : Sentence L) {a : Formula L} :
    Derives (insert s T) a ↔ Derives T (s.val.imp a) := by
  constructor
  · rintro ⟨t⟩
    induction t with
    | premise p hp =>
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact transfer rfl
      · exact addHyp _ ⟨.premise p hp⟩
    | taut p f h => exact addHyp _ ⟨.taut p f h⟩
    | inst x a t b h => exact addHyp _ ⟨.inst x a t b h⟩
    | dist x a b h => exact addHyp _ ⟨.dist x a b h⟩
    | refl t => exact addHyp _ ⟨.refl t⟩
    | replace x a s t b c hs ht => exact addHyp _ ⟨.replace x a s t b c hs ht⟩
    | @mp a b _ _ ih jh =>
      have m : Derives T ((s.val.imp (a.imp b)).imp ((s.val.imp a).imp (s.val.imp b))) :=
        ⟨.taut (k := 3) (.imp (.imp (.letter 0) (.imp (.letter 1) (.letter 2)))
          (.imp (.imp (.letter 0) (.letter 1)) (.imp (.letter 0) (.letter 2)))) ![s.val,a,b]
          (by intro v; simp only [Pattern.eval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)⟩
      exact mp (mp m ih) jh
    | gen x _ ih =>
      exact mp ⟨.dist x _ _ (by rw [s.property]; simp)⟩ (gen x ih)
  · intro h
    exact mp (weaken h (Set.subset_insert s T)) ⟨.premise s (Set.mem_insert _ _)⟩

end PC2D1.FND04.Hilbert
