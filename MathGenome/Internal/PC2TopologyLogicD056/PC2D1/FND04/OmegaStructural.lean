import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaStructural
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaAlpha
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaNamedSub

namespace PC2D1.FND04.OmegaStructural
open OmegaCalc Arithmetic
universe u
variable {d e k : Nat}

@[simp] theorem dual_dual (a : Form d) : dual (dual a) = a := by
  induction a <;> simp_all [dual]

@[simp] theorem rank_dual (a : Form d) : rank (dual a) = rank a := by
  induction a <;> simp_all [dual, rank]

@[simp] theorem rank_sub (σ : Fin d → Term e) (a : Form d) :
    rank (subForm σ a) = rank a := by
  induction a generalizing e <;> simp_all [rank, subForm]

@[simp] theorem sub_dual (σ : Fin d → Term e) (a : Form d) :
    subForm σ (dual a) = dual (subForm σ a) := by
  induction a generalizing e <;> simp_all [dual, subForm]

theorem rank_nnf (ρ : Nat → Term d) (τ : Nat → Term e) (a : Fm [1]) :
    rank (nnf ρ a) = rank (nnf τ a) := by
  induction a generalizing d e <;> simp only [nnf, rank, rank_dual]
  case neg ih => exact ih _ _
  case imp ih ij => rw [ih ρ τ, ij ρ τ]
  case all ih => rw [ih _ (bindName τ _)]

theorem components {s C I f} (h : Components s C I f) :
    Components (!s) (dual C) I (fun i => dual (f i)) ∧ ∀ i, rank (f i) < rank C := by
  cases h with
  | bin a b =>
    constructor
    · simp only [dual, apply_ite dual]
      exact .bin _ _ _
    · intro i
      simp only [rank]
      split <;> omega
  | quant a =>
    constructor
    · simp only [dual, inst, ← sub_dual]
      exact .quant _ _
    · intro i
      simp [inst, rank]

theorem family_bound {I : Type} (β : I → Ordinal.{u}) :
    (∀ i, β i < ⨆ j, β j + 1) ∧ ∀ α, (∀ i, β i < α) → (⨆ j, β j + 1) ≤ α :=
  ⟨Ordinal.lt_iSup_add_one β, fun _ h => Ordinal.iSup_add_one_le h⟩

theorem weaken {P Q : Option Progression} {r t : Nat} {α β : Ordinal.{u}}
    {Γ Δ : Sequent} (D : Deriv P r α Γ) (sub : Γ ⊆ Δ) (ht : α ≤ β) (hr : r ≤ t)
    (ext : ∀ p, P = some p → Q = some p) : Deriv Q t β Δ := by
  classical
  induction D generalizing Δ β with
  | initial h =>
    apply Deriv.initial
    rcases h with ⟨s,m,n,h,e⟩ | ⟨n,h,g⟩
    · exact Or.inl ⟨s,m,n,sub h,e⟩
    · exact Or.inr ⟨n,sub h,sub g⟩
  | conj h c bs lt _ ih =>
    exact .conj (sub h) c bs (fun i => (lt i).trans_le ht)
      (fun i => ih i (Finset.insert_subset_insert _ sub) le_rfl)
  | disj h c j lt _ ih =>
    exact .disj (sub h) c j (lt.trans_le ht) (ih (Finset.insert_subset_insert _ sub) le_rfl)
  | cut a low l k _ _ ih ij =>
    exact .cut a (low.trans_le hr) (l.trans_le ht) (k.trans_le ht)
      (ih (Finset.insert_subset_insert _ sub) le_rfl)
      (ij (Finset.insert_subset_insert _ sub) le_rfl)
  | prog useP hn h bs lt _ ih =>
    exact .prog (ext _ useP) hn (sub h) bs (fun i => (lt i).trans_le ht)
      (fun i => ih i (Finset.insert_subset_insert _ sub) le_rfl)

theorem add_progression {r : Nat} {α : Ordinal.{u}} {Γ : Sequent}
    (p : Progression) (D : Deriv none r α Γ) : Deriv (some p) r α Γ :=
  weaken D (Finset.Subset.refl Γ) le_rfl le_rfl (fun _ h => nomatch h)

theorem alpha_nnf (ρ : Nat → Term d) (a b : Fm [1]) (h : a.Alpha b) :
    nnf ρ a = nnf ρ b :=
  OmegaAlpha.alpha_nnf ρ a b h

theorem nnf_inst (ρ : Nat → Term d) (a : Fm [1]) (x : Nat) (t : Tm [1]) :
    nnf ρ (a.inst x t) = nnf (Function.update ρ x (normTerm ρ t)) a :=
  OmegaNamedSub.nnf_inst ρ a x t

theorem norm_value {d : Nat} (ρ : Nat → Nat) (t : Tm [1]) :
    letI := standardExpansion [1] (fun _ _ => False)
    normTerm (d := d) (fun i => .inl (ρ i)) t = .inl (t.realize ρ) := by
  let := standardExpansion [1] (fun _ _ => False)
  induction t with
  | var => rfl
  | func op ts ih =>
    change _ = Sum.inl (natOp op fun i => (ts i).realize ρ)
    rw [normTerm]
    simp only [ih]
    cases op <;> rfl

theorem norm_numeral (σ : Nat → Term d) (n : Nat) :
    normTerm σ (numeral n) = .inl n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change OmegaCalc.next (normTerm σ (numeral n)) = _
    rw [ih]
    rfl

/-- A closed term can be replaced by its actual numeral even when
the other names of the formula still stand for open terms. -/
theorem nnf_inst_closed (σ : Nat → Term d) (a : Fm [1]) (x : Nat)
    (t : Tm [1]) (ht : t.varFinset = ∅) (ρ : Nat → Nat) :
    letI := standardExpansion [1] (fun _ _ => False)
    nnf σ (a.inst x t) = nnf σ (a.inst x (numeral (t.realize ρ))) := by
  have he := OmegaNamedSub.norm_congr σ (fun i => .inl (ρ i)) t (by simp [ht])
  rw [nnf_inst, nnf_inst, he, norm_value, norm_numeral]

@[simp] theorem sub_next (σ : Fin d → Term e) (t : Term d) :
    subTerm σ (next t) = next (subTerm σ t) := by cases t <;> rfl

@[simp] theorem sub_binary (σ : Fin d → Term e) (op : Op 2) (s t : Term d) :
    subTerm σ (binary op s t) = binary op (subTerm σ s) (subTerm σ t) := by
  cases s <;> cases t <;> rfl

@[simp] theorem sub_num (σ : Fin d → Term e) (n : Nat) :
    subTerm σ (.inl n) = .inl n := rfl

theorem sub_comp (σ : Fin d → Term e) (τ : Fin e → Term k) (t : Term d) :
    subTerm τ (subTerm σ t) = subTerm (fun i => subTerm τ (σ i)) t := by
  cases t with
  | inl => rfl
  | inr a =>
    change subTerm τ (subOpen σ a) = subOpen (fun i => subTerm τ (σ i)) a
    induction a <;> simp_all [subOpen]

theorem sub_shift (σ : Fin d → Term e) (t : Term d) :
    subTerm (liftSub σ) (shift t) = shift (subTerm σ t) := by
  unfold shift
  rw [sub_comp, sub_comp]
  simp [subTerm, subOpen, liftSub, shift]

theorem sub_norm (σ : Fin d → Term e) (ρ : Nat → Term d) (t : Tm [1]) :
    subTerm σ (normTerm ρ t) = normTerm (fun i => subTerm σ (ρ i)) t := by
  induction t with
  | var => rfl
  | func op ts ih => cases op <;> simp [normTerm, evalOp, ih]

theorem sub_nnf (σ : Fin d → Term e) (ρ : Nat → Term d) (a : Fm [1]) :
    subForm σ (nnf ρ a) = nnf (fun i => subTerm σ (ρ i)) a := by
  induction a generalizing d e with
  | all x a ih =>
    simp only [nnf, subForm, ih]
    congr 2
    funext i
    by_cases h : i = x
    · simp [bindName, h, subTerm, subOpen, liftSub]
    · simp [bindName, h, sub_shift]
  | _ => simp_all [nnf, subForm, sub_norm]

/-- Instantiating the bound position replaces precisely the named variable.
The remaining parameters were already numerals before shifting. -/
theorem inst_bindName (ρ : Nat → Nat) (a : Fm [1]) (x n : Nat) :
    inst (nnf (bindName (d := 0) (fun i => .inl (ρ i)) x) a) n =
      normalize (Function.update ρ x n) a := by
  rw [inst, sub_nnf, normalize]
  congr 1
  funext i
  by_cases h : i = x <;> simp [h, bindName, shift, subTerm, subOpen]

theorem normalize_inst (ρ : Nat → Nat) (a : Fm [1]) (x : Nat) (t : Tm [1]) :
    letI := standardExpansion [1] (fun _ _ => False)
    normalize ρ (a.inst x t) = normalize (Function.update ρ x (t.realize ρ)) a ∧
    normalize ρ (a.inst x t) = inst (nnf (bindName (d := 0) (fun i => .inl (ρ i)) x) a)
      (t.realize ρ) := by
  rw [inst_bindName, and_self]
  unfold normalize
  rw [nnf_inst, norm_value]
  congr 1
  funext i
  by_cases h : i = x <;> simp [h]

end PC2D1.FND04.OmegaStructural
