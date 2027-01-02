import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Pack
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PR

namespace PC2D1.FND04.Pack

theorem packPR : Spec.packPR := by
  have s : Primrec (fun p : ℕ × ℕ => p.1 + p.2) := Primrec.nat_add
  exact (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp s s) .fst)).to₂.of_eq
    fun x y => by simp [pack, pow_two]

private theorem separated {x y a b : ℕ} (h : x + y < a + b) : pack x y < pack a b := by
  have e := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at e
  simp only [pack, pow_two, Nat.add_mul, Nat.mul_add]
  omega

theorem injective : Spec.injective := by
  intro x y a b h
  rcases lt_trichotomy (x+y) (a+b) with l|e|g
  · exact False.elim ((separated l).ne h)
  · unfold pack at h
    rw [e] at h
    omega
  · exact False.elim ((separated g).ne h.symm)

theorem bounds : Spec.bounds := by
  intro x y
  have sq (s : ℕ) : s ≤ s*s := by
    cases s with
    | zero => exact Nat.le_refl _
    | succ n => rw [Nat.mul_succ]; omega
  have := sq (x+y)
  simp only [pack, pow_two]
  omega

private theorem rowPR : Primrec₂ row := by
  apply PRScheme.search (b := @Prod.fst ℕ ℕ)
    (p := fun p y => decide (pack p.2 y = p.1)) Primrec.fst
  exact (Primrec.eq.comp (packPR.comp (Primrec.snd.comp .fst) .snd) (Primrec.fst.comp .fst)).decide.to₂

private theorem columnPR : Primrec column :=
  PRScheme.search (p := fun t x => decide (row t x < t)) Primrec.id
    (Primrec.nat_lt.comp (rowPR.comp .fst .snd) .fst).decide.to₂

theorem decodePR : Spec.decodePR :=
  ⟨Primrec.ite (Primrec.nat_lt.comp columnPR .id) columnPR (.const 0),
   Primrec.ite (Primrec.nat_lt.comp columnPR .id) (rowPR.comp .id columnPR) (.const 0)⟩

private theorem row_spec (k x : ℕ) :
    (row k x < k → pack x (row k x) = k) ∧
    (row k x < k ↔ ∃ y < k, pack x y = k) := by
  have h := PRScheme.least (@Prod.fst ℕ ℕ) (fun p y => decide (pack p.2 y = p.1)) (k,x)
  change row k x ≤ k ∧ (row k x < k → decide (pack x (row k x) = k) = true) ∧
    _ ∧ (row k x = k ↔ ∀ i < k, decide (pack x i = k) = false) at h
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h
  refine ⟨h.2.1, fun lt => ⟨_, lt, h.2.1 lt⟩, ?_⟩
  rintro ⟨y,hy,e⟩
  exact lt_of_le_of_ne h.1 fun eq => h.2.2.2.mp eq y hy e

private theorem column_spec (k : ℕ) :
    (column k < k → pack (column k) (row k (column k)) = k) ∧
    (column k < k ↔ ∃ x y, pack x y = k) := by
  have h := PRScheme.least id (fun t x => decide (row t x < t)) k
  change column k ≤ k ∧ (column k < k → decide (row k (column k) < k) = true) ∧
    _ ∧ (column k = k ↔ ∀ i < k, decide (row k i < k) = false) at h
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h
  have ok := (row_spec k (column k)).1 ∘ h.2.1
  refine ⟨ok, fun lt => ⟨_, _, ok lt⟩, ?_⟩
  rintro ⟨x,y,rfl⟩
  exact lt_of_le_of_ne h.1 fun eq => h.2.2.2.mp eq x (bounds x y).1
    ((row_spec _ x).2.mpr ⟨y, (bounds x y).2, rfl⟩)

theorem decode : Spec.decode := by
  intro x y
  have h := column_spec (pack x y)
  have lt := h.2.mpr ⟨x,y,rfl⟩
  unfold left right
  simp only [if_pos lt]
  exact injective (h.1 lt)

theorem fallback : Spec.fallback := by
  intro k h
  have hn : ¬column k < k := fun lt => h _ _ ((column_spec k).1 lt)
  simp [left, right, hn]

theorem payloadPR : Spec.payloadPR :=
  Primrec.list_foldr (h := fun (_ : List ℕ) p => pack p.1 p.2) .id (.const 0)
    (packPR.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂

theorem projectionsPR : Spec.projectionsPR := by
  have r : Primrec₂ rest :=
    Primrec.nat_iterate (h := fun (_ : ℕ × ℕ) => right) .snd .fst (decodePR.2.comp .snd).to₂
  have t : Primrec₂ read := (decodePR.1.comp (r.comp .fst .snd)).to₂
  exact ⟨r, t, Primrec.list_map (g := fun p : ℕ × ℕ => read p.1)
    (Primrec.list_range.comp .snd) (t.comp (Primrec.fst.comp .fst) .snd).to₂⟩

theorem lengthPR : Spec.lengthPR :=
  Primrec.eq.comp (payloadPR.comp (projectionsPR.2.2.comp .fst .snd)) .fst

@[simp] theorem payload_nil : payload [] = 0 := rfl
@[simp] theorem payload_cons (x xs) : payload (x :: xs) = pack x (payload xs) := rfl

theorem project : Spec.project := by
  have z := fallback 0 (fun x y => Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le x) (bounds x y).1))
  intro xs i
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨rfl, z.1⟩
    | cons x xs => exact ⟨rfl, (decode x (payload xs)).1⟩
  | succ i ih =>
    unfold read rest
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      rw [payload_nil, z.2]
      simpa [read, rest] using ih []
    | cons x xs =>
      rw [payload_cons, (decode x (payload xs)).2, List.getD_cons_succ]
      exact ih xs

theorem recover : Spec.recover := by
  intro xs
  apply List.ext_getElem (by simp [entries])
  intro i _ hi
  simp [entries, (project xs i).2, List.getD_eq_getElem?_getD, hi]

theorem length_iff : Spec.length_iff := by
  intro k n
  constructor
  · exact fun h => ⟨entries k n, h, by simp [entries]⟩
  · rintro ⟨xs,rfl,rfl⟩
    unfold HasLength
    rw [recover]

theorem unique : Spec.unique := by
  intro xs ys e
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := (bounds y (payload ys)).1; simp only [payload_nil,payload_cons] at e; omega
  | cons x xs ih =>
    cases ys with
    | nil => have := (bounds x (payload xs)).1; simp only [payload_nil,payload_cons] at e; omega
    | cons y ys =>
      obtain ⟨rfl,h⟩ := injective e
      rw [ih h]

theorem smaller : Spec.smaller := by
  intro xs x h
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|ht
    · exact (bounds _ _).1
    · exact lt_trans (ih ht) (bounds _ _).2

end PC2D1.FND04.Pack
