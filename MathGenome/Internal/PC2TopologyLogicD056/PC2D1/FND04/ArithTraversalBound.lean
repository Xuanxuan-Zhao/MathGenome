import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ArithTraversalBound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SyntaxCodes

namespace PC2D1.FND04.ArithCodes
open Arithmetic SyntaxCodes Pack

theorem geomPR : Primrec₂ geom := by
  refine (Primrec.nat_rec (g := fun k p => 1 + k * p.2) (Primrec.const (1 : ℕ))
    (Primrec.nat_add.comp₂ (.const 1)
      (Primrec.nat_mul.comp₂ .left (Primrec.snd.comp₂ .right)))).of_eq ?_
  intro k c
  induction c with
  | zero => rfl
  | succ c ih => simp only [Nat.rec, geom, ih]

variable {k : ℕ}

private theorem geomMono (hk : 2 ≤ k) : Monotone (geom k) := by
  apply monotone_nat_of_le_succ
  intro c
  rw [geom]
  have := Nat.mul_le_mul_right (geom k c) (show 1 ≤ k by omega)
  omega

private theorem sumBound (l : List ℕ) (b : ℕ) (h : ∀ x ∈ l, x ≤ b) :
    l.sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (by simp [hy])) (h x (by simp))

private theorem node (hk : 2 ≤ k) (tag : ℕ) (xs ys : List ℕ)
    (hn : ys.length ≤ k) (h : ∀ y ∈ ys, ∃ x ∈ xs, y ≤ geom k x) :
    1 + ys.sum ≤ geom k (pack tag (payload xs)) := by
  apply le_trans _ (geomMono hk (Nat.succ_le_of_lt (bounds tag (payload xs)).2))
  rw [geom]
  apply Nat.add_le_add_left
  refine le_trans (sumBound ys _ ?_) (Nat.mul_le_mul_right _ hn)
  intro y hy
  obtain ⟨x,hx,e⟩ := h y hy
  exact e.trans (geomMono hk (smaller xs x hx).le)

private theorem branch (hk : 2 ≤ k) (tag : ℕ) {n : ℕ} (hn : n ≤ k)
    (f g : Fin n → ℕ) (ih : ∀ i, g i ≤ geom k (f i)) :
    1 + (List.ofFn g).sum ≤ geom k (pack tag (payload (List.ofFn f))) := by
  apply node hk _ _ _ (by simpa using hn)
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact ⟨f i, List.mem_ofFn.mpr ⟨i,rfl⟩, ih i⟩

private theorem binary (hk : 2 ≤ k) (tag : ℕ) {x y u v : ℕ}
    (hu : u ≤ geom k x) (hv : v ≤ geom k y) :
    1 + u + v ≤ geom k (pack tag (payload [x,y])) := by
  have h := node hk tag [x,y] [u,v] (by simpa using hk) (by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact ⟨x, by simp, hu⟩
    · exact ⟨y, by simp, hv⟩)
  simpa [Nat.add_assoc] using h

variable {P : List ℕ}

theorem termBound (hk : 2 ≤ k) (t : Tm P) : countT t ≤ geom k (term t) := by
  induction t with
  | var i =>
    rw [countT]
    exact geomMono hk (Nat.zero_le _)
  | @func n f ts ih =>
    rw [countT, term]
    have hn : n ≤ k := by cases f <;> omega
    exact branch hk _ hn _ _ ih

theorem formBound (hk : 2 ≤ k) (hp : ∀ n ∈ P, n ≤ k) (a : Fm P) :
    countF a ≤ geom k (form a) := by
  induction a with
  | @atom n r ts =>
    rw [countF, form]
    have hn : n ≤ k := r.property ▸ hp _ (List.get_mem P r.val)
    exact branch hk _ hn _ _ (fun i => termBound hk (ts i))
  | equal s t =>
    rw [countF, form]
    exact binary hk _ (termBound hk s) (termBound hk t)
  | imp a b ha hb =>
    rw [countF, form]
    exact binary hk _ ha hb
  | neg a ha =>
    rw [countF, form]
    simpa using node hk 6 [form a] [countF a] (by simp; omega) (by simpa using ha)
  | all i a ha =>
    rw [countF, form]
    simpa using node hk 8 [i,form a] [countF a] (by simp; omega) (by
      intro y hy
      simp at hy
      exact ⟨form a, by simp, hy.symm ▸ ha⟩)

theorem traversalBound : Spec.bound := by
  refine ⟨geomPR, ?_⟩
  intro P k hk hp
  exact ⟨fun t => Nat.mul_le_mul_left 2 (termBound hk t),
    fun a => Nat.mul_le_mul_left 2 (formBound hk hp a)⟩

end PC2D1.FND04.ArithCodes
