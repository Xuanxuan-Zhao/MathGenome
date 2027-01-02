import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Realizability
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion

namespace PC2D1.FND04.Realizability
open FirstOrder Function Arithmetic FOL SubProof Deductions
local notation "T" => Tm []
local notation "F" => HA.Form []
local notation "V" => Language.Term.var
local notation "Ctx" => Context (lang []) true
local notation "N" => (numeral (P := []))

private def Pr (Γ : Ctx) (A : F) := ∃ p, Checks false Γ p A
private def Base (Γ : Ctx) := ∀ A ∈ HA.basic [], Pr Γ A
private abbrev Eqn (Γ : Ctx) (s t : T) := Pr Γ (.equal rfl s t)
private def Fixed (t : T) := ∀ σ : Nat → T, t.subst σ = t

variable {Γ : Ctx} {a b c : T} {A B : F}

private theorem Pr.spec {x : Nat} (h : Pr Γ (.all x A)) (t : T) : Pr Γ (A.inst x t) :=
  let ⟨_,p⟩ := h
  ⟨_,.spec t p⟩

private theorem Pr.transport (h : Eqn Γ a b) (x : Nat) (D : F)
    (k : Pr Γ (D.inst x a)) : Pr Γ (D.inst x b) :=
  let ⟨_,p⟩ := h
  let ⟨_,q⟩ := k
  ⟨_,.replace rfl p q⟩

private theorem Eqn.id (Γ : Ctx) (a : T) : Eqn Γ a a := ⟨_,.refl rfl a⟩

@[local simp] private theorem sz (σ : Nat → T) : (zero : T).subst σ = zero := by
  unfold zero
  simp only [Language.Term.subst]
  congr 1
  funext i
  exact Fin.elim0 i

@[local simp] private theorem ss (σ : Nat → T) (a : T) :
    (succ a).subst σ = succ (a.subst σ) := rfl
@[local simp] private theorem sa (σ : Nat → T) (a b : T) :
    (add a b).subst σ = add (a.subst σ) (b.subst σ) := by
  unfold add
  simp only [Language.Term.subst]
  congr 1
  funext i
  split <;> rfl
@[local simp] private theorem sm (σ : Nat → T) (a b : T) :
    (mul a b).subst σ = mul (a.subst σ) (b.subst σ) := by
  unfold mul
  simp only [Language.Term.subst]
  congr 1
  funext i
  split <;> rfl

@[local simp] private theorem sn (n : Nat) (σ : Nat → T) : (N n).subst σ = N n := by
  induction n <;> simp_all [numeral]

private theorem Eqn.chain (h : Eqn Γ a b) (k : Eqn Γ b c) (ha : Fixed a) :
    Eqn Γ a c := by
  have l := Pr.transport k 0 (.equal rfl a (V 0))
  unfold Fixed at ha
  simp [Formula.inst,Formula.subst,single,ha] at l
  exact l h

private theorem Eqn.rev (h : Eqn Γ a b) (ha : Fixed a) : Eqn Γ b a := by
  have l := Pr.transport h 0 (.equal rfl (V 0) a)
  unfold Fixed at ha
  simp [Formula.inst,Formula.subst,single,ha] at l
  exact l (.id Γ a : Eqn Γ a a)

private theorem Eqn.next (h : Eqn Γ a b) (ha : Fixed a) : Eqn Γ (succ a) (succ b) := by
  have l := Pr.transport h 0 (.equal rfl (succ a) (succ (V 0)))
  unfold Fixed at ha
  simp [Formula.inst,Formula.subst,single,ha] at l
  exact l (Eqn.id _ _)

private theorem plus0 (H : Base Γ) (m : Nat) : Eqn Γ (add (N m) zero) (N m) := by
  have p := (H (.all 0 (.equal rfl (add (.var 0) zero) (.var 0))) (by simp [HA.basic])).spec (N m)
  simpa [Formula.inst,Formula.subst,single] using p

@[local simp] private theorem nf (m : Nat) : (N m).varFinset = ∅ := by
  induction m <;> simp_all [numeral,zero,succ]

private theorem binder (A : F) (m : Nat) : A.binderName 1 (single 0 (N m)) = 1 := by
  unfold Formula.binderName
  apply ite_eq_right
  intro h
  obtain ⟨y,hy,hm⟩ := Finset.mem_biUnion.mp h
  have := (Finset.mem_erase.mp hy).1
  by_cases e : y = 0 <;> simp [single,e,Ne.symm this] at hm

private theorem plusS (H : Base Γ) (m n : Nat) :
    Eqn Γ (add (N m) (succ (N n))) (succ (add (N m) (N n))) := by
  have p := (H (.all 0 (.all 1 (.equal rfl (add (.var 0) (succ (.var 1)))
    (succ (add (.var 0) (.var 1)))))) (by simp [HA.basic])).spec (N m)
  simp only [Formula.inst,Formula.subst,binder] at p
  simp [single] at p
  simpa [Formula.inst,Formula.subst,single] using p.spec (N n)

private theorem times0 (H : Base Γ) (m : Nat) : Eqn Γ (mul (N m) zero) zero := by
  have p := (H (.all 0 (.equal rfl (mul (.var 0) zero) zero)) (by simp [HA.basic])).spec (N m)
  simpa [Formula.inst,Formula.subst,single] using p

private theorem timesS (H : Base Γ) (m n : Nat) :
    Eqn Γ (mul (N m) (succ (N n))) (add (mul (N m) (N n)) (N m)) := by
  have p := (H (.all 0 (.all 1 (.equal rfl (mul (.var 0) (succ (.var 1)))
    (add (mul (.var 0) (.var 1)) (.var 0))))) (by simp [HA.basic])).spec (N m)
  simp only [Formula.inst,Formula.subst,binder] at p
  simp [single] at p
  simpa [Formula.inst,Formula.subst,single] using p.spec (N n)

private theorem plus (H : Base Γ) (m n : Nat) : Eqn Γ (add (N m) (N n)) (N (m+n)) := by
  induction n with
  | zero => exact plus0 H m
  | succ n ih =>
    exact (plusS H m n).chain (ih.next (by intro σ; simp)) (by intro σ; simp)

private theorem times (H : Base Γ) (m n : Nat) : Eqn Γ (mul (N m) (N n)) (N (m*n)) := by
  induction n with
  | zero => exact times0 H m
  | succ n ih =>
    have l := Pr.transport ih 0 (.equal rfl (add (mul (N m) (N n)) (N m)) (add (V 0) (N m)))
    simp [Formula.inst,Formula.subst,single] at l
    rw [Nat.mul_succ]
    exact (timesS H m n).chain (Eqn.chain (l (Eqn.id _ _)) (plus H (m*n) m)
      (by intro σ; simp)) (by intro σ; simp)

private theorem fixedVal (t : T) (ρ : Nat → Nat) :
    Fixed (t.subst fun x => N (ρ x)) := by
  intro σ
  induction t <;> simp_all

private theorem calcTerm (H : Base Γ) (ρ : Nat → Nat) (t : T) :
    Eqn Γ (t.subst fun x => N (ρ x)) (N (value ρ t)) := by
  induction t with
  | var x => exact Eqn.id _ _
  | @func n f ts ih =>
    change Op n at f
    cases f with
    | zero =>
      have e : ts = Fin.elim0 := funext fun i => Fin.elim0 i
      subst ts
      change Eqn Γ ((zero : T).subst _) zero
      rw [sz]
      exact Eqn.id _ _
    | succ =>
      have e : ts = fun _ => ts 0 := funext fun i => congrArg ts (Subsingleton.elim i 0)
      rw [e]
      exact (ih 0).next (fixedVal _ _)
    | add =>
      have e : ts = fun i => if i.val = 0 then ts 0 else ts 1 := by
        funext i
        split
        · exact congrArg ts (Fin.ext (by omega))
        · exact congrArg ts (Fin.ext (by omega))
      rw [e]
      let a := (ts 0).subst fun x => N (ρ x)
      let b := (ts 1).subst fun x => N (ρ x)
      let m := value ρ (ts 0)
      let n := value ρ (ts 1)
      change Eqn Γ ((add (ts 0) (ts 1)).subst (fun x => N (ρ x))) (N (m+n))
      rw [sa]
      have ha : ∀ σ, a.subst σ = a := fixedVal _ _
      have hb : ∀ σ, b.subst σ = b := fixedVal _ _
      have l := Pr.transport (ih 0) 0 (.equal rfl (add a b) (add (V 0) b))
      have r := Pr.transport (ih 1) 0 (.equal rfl (add a b) (add (N m) (V 0)))
      simp [Formula.inst,Formula.subst,single,ha,hb] at l r
      exact Eqn.chain (a := add a b) (r (l (Eqn.id _ _)))
        (plus H m n) (by intro σ; simp [ha,hb])
    | mul =>
      have e : ts = fun i => if i.val = 0 then ts 0 else ts 1 := by
        funext i
        split
        · exact congrArg ts (Fin.ext (by omega))
        · exact congrArg ts (Fin.ext (by omega))
      rw [e]
      let a := (ts 0).subst fun x => N (ρ x)
      let b := (ts 1).subst fun x => N (ρ x)
      let m := value ρ (ts 0)
      let n := value ρ (ts 1)
      change Eqn Γ ((mul (ts 0) (ts 1)).subst (fun x => N (ρ x))) (N (m*n))
      rw [sm]
      have ha : ∀ σ, a.subst σ = a := fixedVal _ _
      have hb : ∀ σ, b.subst σ = b := fixedVal _ _
      have l := Pr.transport (ih 0) 0 (.equal rfl (mul a b) (mul (V 0) b))
      have r := Pr.transport (ih 1) 0 (.equal rfl (mul a b) (mul (N m) (V 0)))
      simp [Formula.inst,Formula.subst,single,ha,hb] at l r
      exact Eqn.chain (a := mul a b) (r (l (Eqn.id _ _)))
        (times H m n) (by intro σ; simp [ha,hb])

private def Valid (Γ : Ctx) := ∀ h ∈ Γ, h.2 ∈ HA.axioms [] ∪ (∅ : Set F)

private theorem extend (L : List F) (hL : ∀ A ∈ L, A ∈ HA.basic [])
    (hd : Distinct Γ) (hv : Valid Γ) :
    ∃ Δ : Ctx, Distinct Δ ∧ Valid Δ ∧ (∀ h ∈ Γ, h ∈ Δ) ∧
      ∀ A ∈ L, ∃ i, (i,A) ∈ Δ := by
  induction L with
  | nil => exact ⟨Γ,hd,hv,fun _ h => h,by simp⟩
  | cons A L ih =>
    obtain ⟨Δ,d,v,s,g⟩ := ih (fun B h => hL B (.tail _ h))
    let i := (Δ.map Prod.fst).toFinset.sup id + 1
    have hi : i ∉ Δ.map Prod.fst := fun h =>
      Nat.not_succ_le_self _ (Finset.le_sup (f := id) (List.mem_toFinset.mpr h))
    refine ⟨(i,A)::Δ,List.nodup_cons.mpr ⟨hi,d⟩,?_,fun j h => .tail _ (s j h),?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact Or.inl (Or.inl (hL A (.head _)))
      exact v j h
    · intro B hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact ⟨i,.head _⟩
      obtain ⟨k,hk⟩ := g B h
      exact ⟨k,.tail _ hk⟩

private theorem liftPr (h : ∀ Γ, Base Γ → Pr Γ A → Pr Γ B) :
    HA.HA ∅ A → HA.HA ∅ B := by
  rintro ⟨Γ,v,⟨⟨p,hp⟩⟩⟩
  obtain ⟨Δ,d,w,s,g⟩ := extend (HA.basic []) (fun _ u => u) hp.1 v
  obtain ⟨_,_,_,q⟩ := Insertion.weakening hp d s 0
  have base : Base Δ := by
    intro D hD
    obtain ⟨i,hi⟩ := g D hD
    exact ⟨_,.hyp hi⟩
  obtain ⟨r,hr⟩ := h Δ base ⟨_,q⟩
  exact ⟨Δ,w,⟨⟨r,d,hr⟩⟩⟩

private theorem Pr.alpha (h : Pr Γ A) (e : A.Alpha B) : Pr Γ B :=
  let ⟨p,q⟩ := h
  ⟨p,.alpha q e⟩

private theorem slot (A : F) (σ : Nat → T) (hs : ∀ z, Fixed (σ z)) (x : Nat) (t : T) :
    ((A.subst (update σ x (V x))).inst x t).Alpha (A.subst (update σ x t)) := by
  unfold Formula.Alpha Formula.inst
  refine Eq.trans (composition A _ _) (congruence A A _ _ rfl ?_)
  intro z _
  by_cases e : z = x
  · simp [e,single]
  rw [update_of_ne e,update_of_ne e]
  exact hs z _

private theorem changeTerms (A : F) (S : Finset Nat) (σ τ : Nat → T)
    (hs : ∀ z, Fixed (σ z)) (ht : ∀ z, Fixed (τ z))
    (he : ∀ z ∈ A.fv, Eqn Γ (σ z) (τ z))
    (same : ∀ z ∈ A.fv, z ∉ S → σ z = τ z)
    (h : Pr Γ (A.subst σ)) : Pr Γ (A.subst τ) := by
  induction S using Finset.induction_on generalizing σ with
  | empty => exact h.alpha (congruence A A _ _ rfl fun z hz => same z hz (by simp))
  | @insert x S hx ih =>
    by_cases hxA : x ∈ A.fv
    · have k := slot A σ hs x (σ x)
      rw [update_eq_self] at k
      have u := Pr.transport (he x hxA) x (A.subst (update σ x (V x))) (h.alpha (Eq.symm k))
      refine ih (update σ x (τ x)) ?_ ?_ ?_ (u.alpha (slot A σ hs x _))
      · intro z
        by_cases e : z = x
        · simpa [e] using ht x
        rw [update_of_ne e]
        exact hs z
      · intro z hz
        by_cases e : z = x
        · simp [e]; exact Eqn.id _ _
        rw [update_of_ne e]
        exact he z hz
      · intro z hz hn
        by_cases e : z = x
        · simp [e]
        rw [update_of_ne e]
        exact same z hz (by simp [e,hn])
    · exact ih σ hs he (fun z hz hn => same z hz (by
        have e : z ≠ x := fun e => hxA (e ▸ hz)
        simp [e,hn])) h

private def Fits (A : F) (ρ η : Nat → Nat) (σ : Nat → T) :=
  ∀ x ∈ A.fv, value ρ (σ x) = η x

private theorem proofSub (A : F) (ρ η : Nat → Nat) (σ : Nat → T) (h : Fits A ρ η σ) :
    HA.HA ∅ (instanceAt ρ (A.subst σ)) ↔ HA.HA ∅ (instanceAt η A) := by
  let s := fun z => (σ z).subst fun x => N (ρ x)
  let t := fun z => N (η z)
  have hs : ∀ z, Fixed (s z) := fun _ => fixedVal _ _
  have ht : ∀ z, Fixed (t z) := fun _ => sn _
  have eq : ∀ Γ, Base Γ → ∀ z ∈ A.fv, Eqn Γ (s z) (t z) := by
    intro Γ H z hz
    unfold t
    rw [← h z hz]
    exact calcTerm H ρ _
  have comp : (instanceAt ρ (A.subst σ)).Alpha (A.subst s) := composition _ _ _
  constructor
  · apply liftPr
    intro Γ H u
    exact changeTerms A A.fv s t hs ht (eq Γ H) (fun _ hz hn => (hn hz).elim) (u.alpha comp)
  · apply liftPr
    intro Γ H u
    exact Pr.alpha (changeTerms A A.fv t s ht hs
      (fun z hz => Eqn.rev (eq Γ H z hz) (hs z)) (fun _ hz hn => (hn hz).elim) u) (Eq.symm comp)

private theorem fitsBind (A : F) (x : Nat) (ρ η : Nat → Nat) (σ : Nat → T)
    (h : ∀ z ∈ A.fv.erase x, value ρ (σ z) = η z) (n : Nat) :
    Fits A (update ρ (A.binderName x σ) n) (update η x n)
      (update σ x (V (A.binderName x σ))) := by
  intro z hz
  by_cases e : z = x
  · simp [e,value]
  rw [update_of_ne e,update_of_ne e]
  have hm := Finset.mem_erase.mpr ⟨e,hz⟩
  refine Eq.trans ?_ (h z hm)
  let _ := Arithmetic.standard
  apply termDep
  intro w hw
  exact update_of_ne (fun (he : w = A.binderName x σ) => fresh A x σ z hm (he ▸ hw)) _ _

private theorem valSub (t : T) (ρ η : Nat → Nat) (σ : Nat → T)
    (h : ∀ z ∈ t.varFinset, value ρ (σ z) = η z) :
    value ρ (t.subst σ) = value η t := by
  let _ := Arithmetic.standard
  exact (SubProof.eval t σ ρ).trans (termDep _ _ _ h)

theorem realizes_subst_of_agree (p : Bool) (ρ η : Nat → Nat) (e : Nat) (A : F) (σ : Nat → T)
    (h : ∀ z ∈ A.fv, value ρ (σ z) = η z) :
    realizes p ρ e (A.subst σ) ↔ realizes p η e A := by
  induction A generalizing ρ η σ e with
  | atom r _ => exact Fin.elim0 r.val
  | bot =>
    rw [Formula.subst,realizes.eq_def p ρ,realizes.eq_def p η]
    simp only [and_false]
  | equal g a b =>
    have ha := valSub a ρ η σ (fun z hz => h z (Finset.mem_union_left _ hz))
    have hb := valSub b ρ η σ (fun z hz => h z (Finset.mem_union_right _ hz))
    rw [realizes.eq_def p ρ,realizes.eq_def p η,proofSub _ _ _ _ h]
    simp only [Formula.subst,ha,hb]
  | conj a b ih jh | disj a b ih jh | imp a b ih jh =>
    have l := fun k => ih ρ η k σ (fun z hz => h z (Finset.mem_union_left _ hz))
    have r := fun k => jh ρ η k σ (fun z hz => h z (Finset.mem_union_right _ hz))
    rw [realizes.eq_def p ρ,realizes.eq_def p η,proofSub _ _ _ _ h]
    simp only [Formula.subst,l,r]
  | all x a ih | ex x a ih =>
    have u := fun n k => ih _ _ k _ (fitsBind a x ρ η σ h n)
    rw [realizes.eq_def p ρ,realizes.eq_def p η,proofSub _ _ _ _ h]
    simp only [Formula.subst,u]

theorem simultaneous (p : Bool) (ρ : Nat → Nat) (e : Nat) (B : F) (σ : Nat → T) :
    realizes p ρ e (B.subst σ) ↔ realizes p (fun x => value ρ (σ x)) e B :=
  realizes_subst_of_agree p ρ _ e B σ (fun _ _ => rfl)

theorem substitution (p : Bool) (ρ : Nat → Nat) (e : Nat) (B : F) (x : Nat) (t : T) :
    realizes p ρ e (B.inst x t) ↔ realizes p (update ρ x (value ρ t)) e B := by
  apply realizes_subst_of_agree p ρ _ e B (single x t)
  intro z _
  by_cases hz : z = x <;> simp [single,hz,value]

theorem replacement (p : Bool) (ρ : Nat → Nat) (e : Nat) (B : F) (x : Nat) (s t : T)
    (h : value ρ s = value ρ t) :
    realizes p ρ e (B.inst x s) ↔ realizes p ρ e (B.inst x t) := by
  rw [substitution,substitution,h]

end PC2D1.FND04.Realizability
