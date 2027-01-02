import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Evidence

namespace PC2D1.FND04.Evidence
universe u
variable {Atom : Type u} {Γ Δ : Ctx Atom} {A B : Ty Atom}

def Tm.proofTree {Γ : Ctx Atom} {A : Ty Atom} : Tm Γ A → Deduction Γ A
  | .var x h => .hyp x h
  | .star => .truth
  | .pair s t => .introProd s.proofTree t.proofTree
  | .fst p => .left p.proofTree
  | .snd p => .right p.proofTree
  | .lam x D h t => .introArr x D h t.proofTree
  | .app f a => .elimArr f.proofTree a.proofTree

open PC2D1.FND04.Binding (Ptr Var Raw)

/-- Encode rule nodes directly, with the discharge stack innermost first. -/
def Deduction.tree {Γ : Ctx Atom} {A : Ty Atom} : Deduction Γ A → Tree Atom
  | .hyp x _ => .var ((),x)
  | .truth => .node () .star (b := 0) (n := 0) Fin.elim0 Fin.elim0 Fin.elim0
  | .introProd s t => binary .pair s.tree t.tree
  | .left p => .node () .fst (b := 0) (n := 1) Fin.elim0 (fun _ => Fin.elim0) (fun _ => p.tree)
  | .right p => .node () .snd (b := 0) (n := 1) Fin.elim0 (fun _ => Fin.elim0) (fun _ => p.tree)
  | .introArr x D _ t => .node () (.lam D) (b := 1) (n := 1) (fun _ => ((),x))
      (fun _ _ => true) (fun _ => t.tree)
  | .elimArr f a => binary .app f.tree a.tree

abbrev Proofs (Δ Γ : Ctx Atom) :=
  ∀ (x : Nat) (D : Ty Atom), (x,D) ∈ Γ.entries → Deduction Δ D

def readings (ρ : Proofs Δ Γ) : Assignment Δ Γ := fun x D h => (ρ x D h).term

open Classical in
noncomputable def proofImage (ρ : Proofs Δ Γ) (v : Var Unit) : Ptr Unit (Label Atom) :=
  if h : ∃ D, (v.2,D) ∈ Γ.entries then (ρ v.2 h.choose h.choose_spec).tree.pointers
  else .free v

def Grafts (ρ : Proofs Δ Γ) (d : Deduction Γ A) (r : Deduction Δ A) : Prop :=
  r.tree.pointers = d.tree.pointers.graft (proofImage ρ)

def Cut {x : Nat} {h : Γ.Fresh x} (u : Deduction (Γ.extend x A h) B)
    (a : Deduction Γ A) (t : Deduction Γ B) : Prop :=
  t.tree.pointers = u.tree.pointers.graft
    (fun v => if v.2 = x then a.tree.pointers else .free v)

inductive Detour : {Γ : Ctx Atom} → {A : Ty Atom} → Deduction Γ A → Deduction Γ A → Prop where
  | fstPair {Γ : Ctx Atom} {A B : Ty Atom} (s : Deduction Γ A) (t : Deduction Γ B) : Detour (.left (.introProd s t)) s
  | sndPair {Γ : Ctx Atom} {A B : Ty Atom} (s : Deduction Γ A) (t : Deduction Γ B) : Detour (.right (.introProd s t)) t
  | applyLam {Γ : Ctx Atom} {A B : Ty Atom} {x : Nat} {h : Γ.Fresh x} {u : Deduction (Γ.extend x A h) B}
      {a : Deduction Γ A} {t : Deduction Γ B} : Cut u a t → Detour (.elimArr (.introArr x A h u) a) t
  | pairLeft {Γ : Ctx Atom} {A B : Ty Atom} {s s' : Deduction Γ A} (t : Deduction Γ B) : Detour s s' → Detour (.introProd s t) (.introProd s' t)
  | pairRight {Γ : Ctx Atom} {A B : Ty Atom} (s : Deduction Γ A) {t t' : Deduction Γ B} : Detour t t' → Detour (.introProd s t) (.introProd s t')
  | fst {Γ : Ctx Atom} {A B : Ty Atom} {p q : Deduction Γ (.prod A B)} : Detour p q → Detour (.left p) (.left q)
  | snd {Γ : Ctx Atom} {A B : Ty Atom} {p q : Deduction Γ (.prod A B)} : Detour p q → Detour (.right p) (.right q)
  | lam {Γ : Ctx Atom} {A B : Ty Atom} {x : Nat} {h : Γ.Fresh x} {s t : Deduction (Γ.extend x A h) B} :
      Detour s t → Detour (.introArr x A h s) (.introArr x A h t)
  | appLeft {Γ : Ctx Atom} {A B : Ty Atom} {f g : Deduction Γ (.arr A B)} (a : Deduction Γ A) : Detour f g → Detour (.elimArr f a) (.elimArr g a)
  | appRight {Γ : Ctx Atom} {A B : Ty Atom} (f : Deduction Γ (.arr A B)) {a b : Deduction Γ A} : Detour a b → Detour (.elimArr f a) (.elimArr f b)
  | alpha {Γ : Ctx Atom} {A : Ty Atom} {s u v t : Deduction Γ A} : s.Alpha u → Detour u v → v.Alpha t → Detour s t

namespace ReadingExpected

def inverse : Prop := ∀ {Atom : Type u} {Γ : Ctx Atom} {A : Ty Atom},
  (∀ d : Deduction Γ A, d.term.proofTree = d) ∧
  (∀ t : Tm Γ A, t.proofTree.term = t) ∧
  (∀ s t : Tm Γ A, s.proofTree.Alpha t.proofTree ↔ s.Alpha t)

def uniqueType : Prop := ∀ {Atom : Type u} {Γ : Ctx Atom} {A B : Ty Atom}
  {e : Expr Atom}, HasType Γ e A → HasType Γ e B → A = B

def weaken : Prop := ∀ {Atom : Type u} {Γ Δ : Ctx Atom} {A : Ty Atom},
  Γ.entries ⊆ Δ.entries → ∀ t : Tm Γ A, ∃ r : Tm Δ A, r.expr.Alpha t.expr

def substitute : Prop := ∀ {Atom : Type u} {Γ Δ : Ctx Atom} {A : Ty Atom}
  (σ : Assignment Δ Γ) (t : Tm Γ A), ∃ r, Substitutes σ t r

def graft : Prop := ∀ {Atom : Type u} {Γ Δ : Ctx Atom} {A : Ty Atom}
  (ρ : Proofs Δ Γ) (d : Deduction Γ A),
  (∃ r, Grafts ρ d r) ∧ (∀ r, Grafts ρ d r ↔ Substitutes (readings ρ) d.term r.term)

def discharge : Prop := ∀ {Atom : Type u} {Γ : Ctx Atom} {A B : Ty Atom}
  {x : Nat} {h : Γ.Fresh x} (d : Deduction (Γ.extend x A h) B) (a : Deduction Γ A),
  ∃ r, Cut d a r

def detours : Prop := ∀ {Atom : Type u} {Γ : Ctx Atom} {A : Ty Atom}
  (d r : Deduction Γ A), Detour d r ↔ Beta d.term r.term

end ReadingExpected
end PC2D1.FND04.Evidence
