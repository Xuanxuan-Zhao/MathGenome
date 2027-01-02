import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.QFinite
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert

namespace PC2D1.FND04.QFinite
open Arithmetic HilbertSyntax FirstOrder Function
local notation "L₀" => lang []
variable {M : Type} [(lang []).Structure M] [Nonempty M]

private def Sat (ρ : Nat → M) (a : Fm []) := a.toFOL.Realize ρ
private theorem block (xs : List Nat) (a : Fm []) :
    (∀ ρ : Nat → M, Sat ρ (allBlock xs a)) ↔ ∀ ρ : Nat → M, Sat ρ a := by
  induction xs with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    rw [← ih]
    change (∀ ρ : Nat → M, ∀ m, Sat (update ρ x m) (allBlock xs a)) ↔ _
    exact ⟨fun h ρ => by simpa using h ρ (ρ x),fun h ρ m => h _⟩

private theorem prove {a : Fm []}
    (h : ∀ (M : Type) [(lang []).Structure M] [Nonempty M], Hilbert.Models (Q []) M →
      ∀ ρ : Nat → M, Sat ρ a) : Derives (Q []) a := by
  have d : Proves (Q []) (close a) :=
    (Hilbert.complete _ _).mpr fun M _ _ H => (block _ a).mpr (h M H)
  suffices ∀ xs, Derives (Q []) (allBlock xs a) → Derives (Q []) a from this _ d
  intro xs
  induction xs with
  | nil => exact id
  | cons x xs ih =>
    rintro ⟨t⟩
    apply ih
    refine ⟨.mp (.inst x (allBlock xs a) (.var x) _ ?_) t⟩
    unfold Formula.Alpha Formula.inst
    rw [Hilbert.toSub,FOL.single,update_eq_self,FOL.SubProof.identity]
    rfl

private def op {n} (o : Op n) (v : Fin n → M) : M :=
  Language.Structure.funMap (L := L₀) o v
private def Z (M : Type) [(lang []).Structure M] : M := op Op.zero Fin.elim0
private def S (x : M) := op Op.succ (fun _ => x)
private def A (x y : M) := op Op.add (fun i => if i.val = 0 then x else y)
private def B (x y : M) := op Op.mul (fun i => if i.val = 0 then x else y)
private def N (M : Type) [(lang []).Structure M] (m : Nat) := S^[m] (Z M)

omit [Nonempty M] in
private theorem ez (ρ : Nat → M) : (zero : Tm []).realize ρ = Z M := by
  change op Op.zero _ = _
  unfold Z
  congr 1
  funext i
  exact Fin.elim0 i
omit [Nonempty M] in
private theorem es (ρ : Nat → M) (t : Tm []) :
    (succ t).realize ρ = S (t.realize ρ) := rfl
omit [Nonempty M] in
private theorem ea (ρ : Nat → M) (s t : Tm []) :
    (add s t).realize ρ = A (s.realize ρ) (t.realize ρ) := by
  unfold A add
  rw [Language.Term.realize_func]
  unfold op
  congr 1
  funext i
  split <;> rfl
omit [Nonempty M] in
private theorem eb (ρ : Nat → M) (s t : Tm []) :
    (mul s t).realize ρ = B (s.realize ρ) (t.realize ρ) := by
  unfold B mul
  rw [Language.Term.realize_func]
  unfold op
  congr 1
  funext i
  split <;> rfl

omit [Nonempty M] in
private theorem en (ρ : Nat → M) (m : Nat) :
    (numeral m : Tm []).realize ρ = N M m := by
  induction m with
  | zero => exact ez ρ
  | succ m ih => rw [numeral,es,ih]; unfold N; rw [iterate_succ_apply']

private theorem neg (ρ : Nat → M) (a : Fm []) : Sat ρ a.neg ↔ ¬ Sat ρ a := Iff.rfl
private theorem imp (ρ : Nat → M) (a b : Fm []) :
    Sat ρ (a.imp b) ↔ (Sat ρ a → Sat ρ b) := Iff.rfl
private theorem eqn (ρ : Nat → M) (s t : Tm []) :
    Sat ρ (.equal s t) ↔ s.realize ρ = t.realize ρ := Iff.rfl
private theorem ex (ρ : Nat → M) (x) (a : Fm []) :
    Sat ρ (.ex x a) ↔ ∃ m, Sat (update ρ x m) a := by
  change (¬ ∀ m, ¬ Sat (update ρ x m) a) ↔ _
  simp

private structure Laws (M : Type) [(lang []).Structure M] : Prop where
  nz : ∀ x : M, S x ≠ Z M
  inj : ∀ x y : M, S x = S y → x = y
  pred : ∀ x : M, x ≠ Z M → ∃ y, x = S y
  az : ∀ x : M, A x (Z M) = x
  asu : ∀ x y : M, A x (S y) = S (A x y)
  bz : ∀ x : M, B x (Z M) = Z M
  bsu : ∀ x y : M, B x (S y) = A (B x y) x

private theorem laws (H : Hilbert.Models (Q []) M) : Laws M := by
  have h (x y : M) : ∀ a ∈ qBodies [], Sat (fun i => if i = 0 then x else y) a :=
    fun a ha => (block _ a).mp (H (close a) (List.mem_map.mpr ⟨a,ha,rfl⟩)) _
  simp [qBodies,neg,imp,ex,eqn,es,ea,eb,ez,update] at h
  exact ⟨fun x => (h x x).1, fun x y => (h x y).2.1, fun x => (h x x).2.2.1,
    fun x => (h x x).2.2.2.1, fun x y => (h x y).2.2.2.2.1,
    fun x => (h x x).2.2.2.2.2.1, fun x y => (h x y).2.2.2.2.2.2⟩

private def LEq (x y : M) := ∃ z, A z x = y
private def Below (x : M) (n : Nat) := ∃ i < n, x = N M i

omit [Nonempty M] in
private theorem ns (m : Nat) : N M (m+1) = S (N M m) := iterate_succ_apply' _ _ _

omit [Nonempty M] in
private theorem splitAtN (h : Laws M) (x : M) (n : Nat) :
    Below x n ∨ ∃ z, x = S^[n] z := by
  induction n with
  | zero => exact .inr ⟨x,rfl⟩
  | succ n ih =>
    rcases ih with ⟨i,hi,e⟩ | ⟨z,rfl⟩
    · exact .inl ⟨i,by omega,e⟩
    by_cases hz : z = Z M
    · exact .inl ⟨n,by omega,by rw [hz]; rfl⟩
    obtain ⟨y,rfl⟩ := h.pred z hz
    exact .inr ⟨y,rfl⟩

private theorem addN (h : Laws M) (x : M) (n : Nat) : A x (N M n) = S^[n] x := by
  induction n with
  | zero => exact h.az _
  | succ n ih => rw [ns,h.asu,ih,iterate_succ_apply']

private theorem addNN (h : Laws M) (m n : Nat) : A (N M m) (N M n) = N M (m+n) := by
  rw [addN h, Nat.add_comm]
  exact (iterate_add_apply S n m (Z M)).symm

private theorem mulNN (h : Laws M) (m n : Nat) : B (N M m) (N M n) = N M (m*n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact h.bz _
  | succ n ih => rw [ns,h.bsu,ih,addNN h,Nat.mul_succ]

private theorem injN (h : Laws M) : Injective (N M) := by
  intro i j e
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => rw [ns] at e; exact (h.nz _ e.symm).elim
  | succ i ih =>
    rw [ns] at e
    cases j with
    | zero => exact (h.nz _ e).elim
    | succ j => rw [ns] at e; exact congrArg Nat.succ (ih (h.inj _ _ e))

private theorem bounded (h : Laws M) (x : M) (n : Nat) :
    LEq x (N M n) ↔ Below x (n+1) := by
  constructor
  · rintro ⟨z,e⟩
    induction n generalizing x with
    | zero =>
      by_cases hx : x = Z M
      · exact ⟨0,by omega,hx⟩
      obtain ⟨y,rfl⟩ := h.pred x hx
      rw [h.asu] at e
      exact (h.nz _ e).elim
    | succ n ih =>
      by_cases hx : x = Z M
      · exact ⟨0,by omega,hx⟩
      obtain ⟨y,rfl⟩ := h.pred x hx
      rw [h.asu,ns] at e
      obtain ⟨i,hi,rfl⟩ := ih y (h.inj _ _ e)
      exact ⟨i+1,by omega,(ns _).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨N M (n-i), by rw [addNN h,Nat.sub_add_cancel (by omega)]⟩

private theorem strictBound (h : Laws M) (x : M) (n : Nat) :
    LEq (S x) (N M n) ↔ Below x n := by
  rw [bounded h]
  constructor
  · rintro ⟨_|i,hi,e⟩
    · exact (h.nz _ e).elim
    rw [ns] at e
    exact ⟨i,by omega,h.inj _ _ e⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i+1,by omega,(ns _).symm⟩

private theorem sle (ρ : Nat → M) (s t : Tm []) :
    Sat ρ (le s t) ↔ LEq (s.realize ρ) (t.realize ρ) := by
  let u := s.varFinset ∪ t.varFinset
  let z := u.sup id + 1
  have same (v : Tm []) (hv : v.varFinset ⊆ u) (m : M) :
      v.realize (update ρ z m) = v.realize ρ := by
    apply FOL.SubProof.termDep
    intro i hi
    have hl : i ≤ u.sup id := Finset.le_sup (f := id) (hv hi)
    exact update_of_ne (by unfold z; omega) _ _
  unfold le
  rw [ex]
  apply exists_congr
  intro m
  rw [eqn,ea,same s Finset.subset_union_left m,same t Finset.subset_union_right m]
  simp

private theorem seg (ρ : Nat → M) (x n : Nat) : Sat ρ (segment x n) ↔ Below (ρ x) n := by
  induction n with
  | zero => simp [segment,neg,eqn,Below]
  | succ n ih =>
    rw [segment,Formula.disj,imp,neg,ih,eqn,en,Language.Term.realize_var]
    unfold Below
    constructor
    · intro h
      by_cases e : ∃ i < n, ρ x = N M i
      · obtain ⟨i,hi,he⟩ := e
        exact ⟨i,by omega,he⟩
      exact ⟨n,by omega,h e⟩
    · rintro ⟨i,hi,e⟩ hn
      have : i = n := by by_contra h; exact hn ⟨i,by omega,e⟩
      exact this ▸ e

private theorem tail (ρ : Nat → M) (x z n : Nat) (hz : z ≠ x) :
    Sat ρ (tailCase x z n) ↔ ∃ y, ρ x = S^[n] y := by
  rw [tailCase,ex]
  apply exists_congr
  intro y
  rw [eqn,Language.Term.realize_var,update_of_ne hz.symm]
  have e : ((succ^[n] (.var z)) : Tm []).realize (update ρ z y) = S^[n] y := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',es,ih,iterate_succ_apply']
  rw [e]

theorem casesQ : Expected.casesQ := by
  intro x z m hz
  constructor <;> apply prove <;> intro M _ _ H ρ
  · rw [Formula.disj,imp,neg,seg,tail ρ x z m hz]
    exact (splitAtN (laws H) _ _).resolve_left
  · rw [imp,tail ρ x z m hz,sle,en,Language.Term.realize_var]
    rintro ⟨y,e⟩
    exact ⟨y,(addN (laws H) y m).trans e.symm⟩

theorem boundsQ : Expected.boundsQ := by
  intro x m
  refine ⟨?_,?_,?_,?_⟩ <;> apply prove <;> intro M _ _ H ρ <;>
    simp only [imp,seg,lt,sle,es,en,Language.Term.realize_var,strictBound (laws H),bounded (laws H),imp_self]

attribute [local instance] standard

private theorem stdLaws : Laws Nat := by
  refine ⟨fun x => Nat.succ_ne_zero x,fun _ _ => Nat.succ.inj,?_,
    fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  rintro (_|x) h
  · exact (h rfl).elim
  exact ⟨x,rfl⟩

private theorem stdN (m : Nat) : N Nat m = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ns,ih]; rfl

private theorem terms (h : Laws M) (ρ : Nat → Nat) (t : Tm []) :
    t.realize (N M ∘ ρ) = N M (t.realize ρ) := by
  induction t with
  | var i => rfl
  | @func n f ts ih =>
    change Op n at f
    rw [Language.Term.realize_func,Language.Term.realize_func]
    cases f with
    | zero =>
      change op Op.zero _ = N M 0
      change _ = op Op.zero Fin.elim0
      congr 1
      funext i
      exact Fin.elim0 i
    | succ =>
      change op Op.succ _ = N M ((ts 0).realize ρ + 1)
      rw [ns]
      unfold S
      congr 1
      funext i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      exact ih _
    | add =>
      change op Op.add _ = N M ((ts 0).realize ρ + (ts 1).realize ρ)
      rw [← addNN h]
      unfold A
      congr 1
      funext i
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact ih 0
      · exact ih 1
    | mul =>
      change op Op.mul _ = N M ((ts 0).realize ρ * (ts 1).realize ρ)
      rw [← mulNN h]
      unfold B
      congr 1
      funext i
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact ih 0
      · exact ih 1

private def count (b : Bool) (n : Nat) := if b then n else n+1

private theorem cmp (h : Laws M) (ρ : Nat → M) (b : Bool) (s t : Tm [])
    (n : Nat) (e : t.realize ρ = N M n) :
    Sat ρ (comparison b s t) ↔ Below (s.realize ρ) (count b n) := by
  cases b
  · exact (sle ρ s t).trans (by rw [e]; exact bounded h _ _)
  · exact (sle ρ (succ s) t).trans (by rw [e,es]; exact strictBound h _ _)

private theorem belowN (h : Laws M) (m n : Nat) : Below (N M m) n ↔ m < n := by
  constructor
  · rintro ⟨i,hi,e⟩
    exact (injN h e).symm ▸ hi
  · exact fun hm => ⟨m,hm,rfl⟩

private theorem guardSat (h : Laws M) (ρ : Nat → M) (b : Bool) (x : Nat) (t : Tm [])
    (hx : x ∉ t.varFinset) (n : Nat) (e : t.realize ρ = N M n) (y : M) :
    Sat (update ρ x y) (comparison b (.var x) t) ↔ Below y (count b n) := by
  have et : t.realize (update ρ x y) = N M n :=
    (FOL.SubProof.termDep _ _ _ fun i hi =>
      update_of_ne (fun (eq : i = x) => hx (eq ▸ hi)) _ _).trans e
  rw [cmp h _ _ _ _ n et,Language.Term.realize_var,update_self]

private theorem allSat (h : Laws M) (ρ : Nat → M) (b : Bool) (x : Nat) (t : Tm [])
    (hx : x ∉ t.varFinset) (n : Nat) (e : t.realize ρ = N M n) (a : Fm []) :
    Sat ρ (boundedAll b x t a) ↔ ∀ i < count b n, Sat (update ρ x (N M i)) a := by
  change (∀ y, Sat (update ρ x y) (comparison b (.var x) t) → Sat (update ρ x y) a) ↔ _
  simp only [guardSat h ρ b x t hx n e]
  constructor
  · exact fun H i hi => H _ ⟨i,hi,rfl⟩
  · rintro H _ ⟨i,hi,rfl⟩
    exact H i hi

private theorem exSat (h : Laws M) (ρ : Nat → M) (b : Bool) (x : Nat) (t : Tm [])
    (hx : x ∉ t.varFinset) (n : Nat) (e : t.realize ρ = N M n) (a : Fm []) :
    Sat ρ (boundedEx b x t a) ↔ ∃ i < count b n, Sat (update ρ x (N M i)) a := by
  rw [boundedEx,ex]
  simp only [Formula.conj,neg,imp,guardSat h ρ b x t hx n e,not_imp,not_not]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,ha⟩
    exact ⟨i,hi,ha⟩
  · rintro ⟨i,hi,ha⟩
    exact ⟨_,⟨i,hi,rfl⟩,ha⟩

private theorem alphaSat (ρ : Nat → M) {a b : Fm []} (e : a.Alpha b) :
    Sat ρ a ↔ Sat ρ b := by
  unfold Sat
  rw [← (Hilbert.truth _ ρ).1,Hilbert.alpha a b e,(Hilbert.truth _ ρ).1]

private theorem transfer (h : Laws M) {a : Fm []} (ha : Delta0 a) (ρ : Nat → Nat) :
    Sat (N M ∘ ρ) a ↔ Sat ρ a := by
  induction ha generalizing ρ with
  | equal s t => rw [eqn,eqn,terms h,terms h,(injN h).eq_iff]
  | cmp b s t =>
    rw [cmp h _ _ _ _ _ (terms h ρ t),terms h,belowN h,
      cmp stdLaws _ _ _ _ _ (stdN (t.realize ρ)).symm]
    exact (by simpa only [stdN] using (belowN stdLaws (s.realize ρ) (count b (t.realize ρ))).symm)
  | neg _ ih => rw [neg,neg,ih]
  | imp _ _ ia ib => rw [imp,imp,ia,ib]
  | alpha _ e ih => rw [← alphaSat _ e,← alphaSat ρ e,ih]
  | all b x t hx _ ih =>
    rw [allSat h _ b x t hx _ (terms h ρ t),
        allSat stdLaws ρ b x t hx _ (stdN (t.realize ρ)).symm]
    apply forall_congr'
    intro i
    rw [stdN,← ih,comp_update]
  | ex b x t hx _ ih =>
    rw [exSat h _ b x t hx _ (terms h ρ t),
        exSat stdLaws ρ b x t hx _ (stdN (t.realize ρ)).symm]
    apply exists_congr
    intro i
    rw [stdN,← ih,comp_update]

private theorem instanceSat (H : Hilbert.Models (Q []) M) (a : Fm []) (ha : Delta0 a)
    (ρ : Nat → Nat) (η : Nat → M) :
    Sat η (a.subst (numeral ∘ ρ)) ↔ TrueInNat a ρ := by
  unfold Sat
  rw [Hilbert.toSub,FOL.SubProof.sat]
  simp only [comp_apply,en]
  exact transfer (laws H) ha ρ

theorem decideQ : Expected.decideQ := by
  intro a ha ρ
  constructor
  · exact fun h => prove fun _ _ _ H η => (instanceSat H a ha ρ η).mpr h
  · exact fun h => prove fun _ _ _ H η => (neg _ _).mpr (h ∘ (instanceSat H a ha ρ η).mp)

end PC2D1.FND04.QFinite
