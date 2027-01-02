import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Alpha

namespace PC2D1.FND04.Binding
universe u v
variable {S : Type u} {L : Type v}

namespace Ptr

theorem graft_congr (p : Ptr S L) {f g : Var S → Ptr S L}
    (h : ∀ x, p.FV x → f x = g x) : p.graft f = p.graft g := by
  induction p with
  | free x => exact h x (by simp [FV, freeLeaves])
  | bound => rfl
  | node s l a m c ih =>
    simp only [graft]
    congr 1
    funext i
    exact ih i (fun x hx => h x (child_mem hx))

theorem graft_free (p : Ptr S L) : p.graft free = p := by
  induction p with
  | free | bound => rfl
  | node s l a m c ih => simp [graft, ih]

theorem graft_graft (p : Ptr S L) (f g : Var S → Ptr S L) :
    (p.graft f).graft g = p.graft (fun x => (f x).graft g) := by
  induction p with
  | free | bound => rfl
  | node s l a m c ih => simp [graft, ih]

theorem fv_node {s : S} {l : L} {b n : Nat} {a : Fin b → S}
    {m : Fin n → Fin b → Bool} {c : Fin n → Ptr S L} {x : Var S} :
    (node s l a m c).FV x ↔ ∃ i, (c i).FV x := by
  simp [FV, freeLeaves, List.mem_flatten, List.mem_ofFn]

theorem fv_graft (p : Ptr S L) (f : Var S → Ptr S L) (y : Var S) :
    (p.graft f).FV y ↔ ∃ x, p.FV x ∧ (f x).FV y := by
  induction p with
  | free | bound => simp [graft, FV, freeLeaves]
  | node s l a m c ih =>
    simp only [graft, fv_node, ih]
    constructor
    · rintro ⟨i,x,h,k⟩
      exact ⟨x,⟨i,h⟩,k⟩
    · rintro ⟨x,⟨i,h⟩,k⟩
      exact ⟨i,x,h,k⟩

end Ptr

variable [DecidableEq S]

theorem Raw.pointers_sort (t : Raw S L) : t.pointers.sort = t.sort := by
  cases t <;> rfl

theorem SubstProof.sorted (t : Raw S L) (σ : Assignment S L) :
    (t.subst σ).sort = t.sort := by
  rw [← Raw.pointers_sort, AlphaProof.subst]
  cases t with
  | var x => exact ((σ.value x).pointers_sort.trans (σ.sorted x))
  | node => rfl

theorem SubstProof.congruence (t r : Raw S L) (σ τ : Assignment S L) (e : t.Alpha r)
    (h : ∀ x, t.pointers.FV x → (σ.value x).Alpha (τ.value x)) :
    (t.subst σ).Alpha (r.subst τ) := by
  unfold Raw.Alpha at e ⊢
  rw [AlphaProof.subst, AlphaProof.subst, ← e]
  exact t.pointers.graft_congr h

theorem SubstProof.free (t : Raw S L) (σ : Assignment S L) (y : Var S) :
    (t.subst σ).pointers.FV y ↔ ∃ x, t.pointers.FV x ∧ (σ.value x).pointers.FV y := by
  rw [AlphaProof.subst]
  exact t.pointers.fv_graft _ y

theorem SubstProof.identity (t : Raw S L) : (t.subst .identity).Alpha t := by
  unfold Raw.Alpha
  rw [AlphaProof.subst]
  exact t.pointers.graft_free

def Assignment.compose (σ τ : Assignment S L) : Assignment S L where
  keys := σ.keys ++ τ.keys
  value x := (σ.value x).subst τ
  sorted x := (SubstProof.sorted _ τ).trans (σ.sorted x)
  outside x h := by
    rw [σ.outside x (fun hx => h (List.mem_append_left _ hx))]
    change ((τ.value x).pointers.realize τ.keys) = .var x
    rw [τ.outside x (fun hx => h (List.mem_append_right _ hx))]
    rfl

theorem SubstProof.composition (σ τ : Assignment S L) : ∃ ρ : Assignment S L,
    (∀ x, ρ.value x = (σ.value x).subst τ) ∧
    ∀ t : Raw S L, ((t.subst σ).subst τ).Alpha (t.subst ρ) := by
  refine ⟨σ.compose τ, fun _ => rfl, ?_⟩
  intro t
  simp only [Raw.Alpha, AlphaProof.subst, Ptr.subst, Ptr.graft_graft]
  apply Ptr.graft_congr
  intro x _
  exact (AlphaProof.subst (σ.value x) τ).symm

theorem Ptr.subst_single_absent (p : Ptr S L) (x : Var S) (N : Raw S L)
    (h : N.sort = x.1) (absent : ¬ p.FV x) :
    p.subst (.single x N h) = p := by
  refine Eq.trans ?_ p.graft_free
  apply Ptr.graft_congr
  intro y hy
  have ne : y ≠ x := fun e => absent (e ▸ hy)
  simp [Assignment.single, ne, Raw.pointers, Raw.erase, lookup]

theorem SubstProof.singleton (t N : Raw S L) (σ : Assignment S L) (x : Var S)
    (h : N.sort = x.1) (fixed : (σ.value x).Alpha (.var x))
    (fresh : ∀ y, ¬ (σ.value y).Alpha (.var y) → ¬ (σ.value y).pointers.FV x) :
    ∃ h' : (N.subst σ).sort = x.1,
      ((t.subst (.single x N h)).subst σ).Alpha
        ((t.subst σ).subst (.single x (N.subst σ) h')) := by
  have h' := (sorted N σ).trans h
  refine ⟨h', ?_⟩
  simp only [Raw.Alpha, AlphaProof.subst, Ptr.subst, Ptr.graft_graft]
  apply Ptr.graft_congr
  intro y _
  change ((Assignment.single x N h).value y).pointers.subst σ =
    (σ.value y).pointers.subst (.single x (N.subst σ) h')
  by_cases e : y = x
  · subst y
    unfold Raw.Alpha at fixed
    rw [fixed]
    simp [Assignment.single, Raw.pointers, Raw.erase, lookup, Ptr.subst, Ptr.graft]
    exact (AlphaProof.subst N σ).symm
  have ey : (Assignment.single x N h).value y = .var y := ite_eq_right e
  rw [ey]
  change (σ.value y).pointers = _
  symm
  apply Ptr.subst_single_absent
  by_cases eq : (σ.value y).Alpha (.var y)
  · unfold Raw.Alpha at eq
    rw [eq]
    simp [Ptr.FV, Raw.pointers, Raw.erase, lookup, Ptr.freeLeaves, Ne.symm e]
  exact fresh y eq

theorem SubstProof.annotationBody (s : S) (l : L) (x : Var S)
    (A B : Raw S L) (σ : Assignment S L) :
    let mask := fun (i : Fin 2) (_ : Fin 1) => i.val == 1
    let t := Raw.node s l (fun _ => x) mask (fun i => if i.val = 0 then A else B)
    (t.subst σ).pointers = Ptr.node s l (fun _ => x.1) mask
      (fun i => if i.val = 0 then A.pointers.subst σ else (B.erase [x]).subst σ) := by
  dsimp only
  rw [AlphaProof.subst]
  simp only [Raw.pointers, Raw.erase, Ptr.subst, Ptr.graft]
  congr 1
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> rfl

end PC2D1.FND04.Binding
