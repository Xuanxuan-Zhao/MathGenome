import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Pair
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PR
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PairData

namespace PC2D1.FND04.Pair
open PairData

private def test (u j : ℕ) := decide (u < T (j+1))
private def index := PRScheme.first Nat.succ test

theorem le_T (j : ℕ) : j ≤ T j := by
  cases j <;> simp [T]

private theorem found (u : ℕ) : index u < u+1 ∧ T (index u) ≤ u ∧ u < T (index u+1) := by
  obtain ⟨h, ok, prev, _⟩ := PRScheme.least Nat.succ test u
  change index u ≤ u+1 at h
  have lt : index u < u+1 := by
    by_contra! he
    have w := prev u (show u < index u by omega)
    simp [test, show u < T (u+1) from le_T (u+1)] at w
  refine ⟨lt, ?_, by simpa [test, index] using ok lt⟩
  cases e : index u with
  | zero => simp [T]
  | succ j =>
    have w := prev j (show j < index u by omega)
    simpa [test] using w

private theorem diag_eq (u : ℕ) : diagonalT u = index u := by
  change ((List.range (u+1)).find? (test u)).getD 0 = index u
  rw [List.find?_eq_getElem?_findIdx]
  change (List.range (u+1))[index u]?.getD 0 = index u
  rw [List.getElem?_range (found u).1]
  rfl

theorem T_mono : Monotone T := by
  exact monotone_nat_of_le_succ (fun i => by rw [T]; omega)

theorem diagonal : Spec.diagonal := by
  intro u
  rw [diag_eq]
  obtain ⟨h,a,b⟩ := found u
  refine ⟨by omega,a,b,?_⟩
  intro j c d
  rcases lt_trichotomy j (index u) with l | e | g
  · exact False.elim ((Nat.not_le_of_gt d) ((T_mono l).trans a))
  · exact e
  · exact False.elim ((Nat.not_le_of_gt b) ((T_mono g).trans c))

theorem projections : Spec.projections := by
  intro x y
  have e := (diagonal (pairT x y)).2.2.2 (x+y) (Nat.le_add_right _ _)
    (by unfold pairT; rw [T]; omega)
  simp only [fstT, sndT, ← e]
  simp [pairT]

theorem reconstruction : Spec.reconstruction := by
  intro u
  obtain ⟨h,a,b,_⟩ := diagonal u
  rw [T] at b
  have e : fstT u + sndT u = diagonalT u := by unfold fstT sndT; omega
  unfold pairT
  rw [e]
  unfold fstT sndT
  omega

theorem T_pr : Primrec T := by
  have h : Primrec₂ (fun j v : ℕ => v+j+1) :=
    (Primrec.nat_add.comp (Primrec.nat_add.comp .snd .fst) (.const 1)).to₂
  apply (Primrec.nat_rec₁ 0 h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [T, ih]

theorem pairT_pr : Primrec₂ pairT :=
  (Primrec.nat_add.comp (T_pr.comp (Primrec.nat_add.comp .fst .snd)) .snd).to₂

theorem diagonal_pr : Primrec diagonalT := by
  have h : Primrec₂ test :=
    (Primrec.nat_lt.decide.comp .fst (T_pr.comp (Primrec.nat_add.comp .snd (.const 1)))).to₂
  exact (PRScheme.search Primrec.succ h).of_eq fun u => (diag_eq u).symm

theorem sndT_pr : Primrec sndT := Primrec.nat_sub.comp .id (T_pr.comp diagonal_pr)
theorem fstT_pr : Primrec fstT := Primrec.nat_sub.comp diagonal_pr sndT_pr

private theorem tuple_pr {p : ℕ → ℕ → ℕ} (hp : Primrec₂ p) (f : List ℕ → ℕ)
    (z : f [] = 0) (s : ∀ x, f [x] = x)
    (c : ∀ x y xs, f (x :: y :: xs) = p x (f (y :: xs))) : Primrec f := by
  let step := fun (_ : List ℕ) (q : ℕ × List ℕ × ℕ) =>
    if q.2.1.length = 0 then q.1 else p q.1 q.2.2
  have h : Primrec₂ step :=
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp
      (Primrec.fst.comp (Primrec.snd.comp .snd))) (.const 0))
      (Primrec.fst.comp .snd)
      (hp.comp (Primrec.fst.comp .snd) (Primrec.snd.comp (Primrec.snd.comp .snd)))).to₂
  apply (Primrec.list_rec .id (.const 0) h).of_eq
  intro xs
  induction xs with
  | nil => exact z.symm
  | cons x xs ih =>
    change (if xs.length = 0 then x else p x
      (List.recOn xs 0 fun b l v => step (x :: xs) (b,l,v))) = _
    unfold step at *
    cases xs with
    | nil => exact (s x).symm
    | cons y ys =>
      rw [ite_eq_right (by simp), c]
      exact congrArg (p x) ih

theorem convert_pr {l r : ℕ → ℕ} {p : ℕ → ℕ → ℕ}
    (hl : Primrec l) (hr : Primrec r) (hp : Primrec₂ p) :
    ∀ n, Primrec (convert l r p n)
  | 0 => by simp only [show convert l r p 0 = fun _ => 0 from by funext; rw [convert]]; exact .const _
  | 1 => by rw [show convert l r p 1 = id from by funext; rw [convert]; rfl]; exact .id
  | n+2 => (hp.comp hl ((convert_pr hl hr hp (n+1)).comp hr)).of_eq fun u => by rw [convert]

theorem primitive : Spec.primitive :=
  ⟨T_pr, pairT_pr, diagonal_pr, fstT_pr, sndT_pr,
    tuple_pr pairT_pr tupleT rfl (fun _ => rfl) (fun _ _ _ => rfl),
    tuple_pr Primrec₂.natPair tupleN rfl (fun _ => rfl) (fun _ _ _ => rfl),
    fun n => ⟨convert_pr fstT_pr sndT_pr Primrec₂.natPair n,
      convert_pr (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair) pairT_pr n⟩⟩

theorem recoding : Spec.recoding := by
  intro xs
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons y ys =>
      obtain ⟨a,b⟩ := projections x (tupleT (y :: ys))
      simp only [toNat, toTri, List.length_cons] at ih
      simp only [toNat, toTri, List.length_cons, convert, tupleT, tupleN, a, b,
        Nat.unpair_pair, ih.1, ih.2, and_self]

theorem evaluation : Spec.evaluation := by
  intro f xs
  exact ⟨congrArg f (recoding xs).1, congrArg f (recoding xs).2⟩

end PC2D1.FND04.Pair
