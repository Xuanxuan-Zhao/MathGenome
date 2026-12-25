import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_07
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_07_Borders

namespace JointGeometry.Bareiss

open Matrix

variable {R : Type*} [CommRing R]

private theorem EventuallyReturns.pure {α : Type*} (a : α) :
    EventuallyReturns (fun _ => some a) a :=
  ⟨0, fun _ _ => rfl⟩

private theorem EventuallyReturns.map {α β : Type*} {p : ℕ → Option α}
    {a : α} (hp : EventuallyReturns p a) (g : α → β) :
    EventuallyReturns (fun f => (p f).map g) (g a) := by
  obtain ⟨m, hm⟩ := hp
  exact ⟨m, fun f hf => by simp [hm f hf]⟩

private theorem runCodeAt_mono {α β : Type*} [Primcodable α] [Primcodable β]
    (program : Nat.Partrec.Code) (a : α) {f g : ℕ} (hfg : f ≤ g) {b : β}
    (hb : runCodeAt program f a = some b) : runCodeAt program g a = some b := by
  unfold runCodeAt at hb ⊢
  cases h : program.evaln f (Encodable.encode a) with
  | none => simp [h] at hb
  | some c =>
    have hm : c ∈ program.evaln f (Encodable.encode a) := by simp [h]
    have hn := Nat.Partrec.Code.evaln_mono hfg hm
    rw [show program.evaln g (Encodable.encode a) = some c from hn]
    simpa [h] using hb

private theorem eventually_realizer {α β : Type*} [Primcodable α] [Primcodable β]
    {pre : α → Prop} {post : α → β → Prop} (r : Realizer α β pre post)
    (a : α) (ha : pre a) :
    ∃ b, EventuallyReturns (fun f => runCodeAt r.program f a) b ∧ post a b := by
  obtain ⟨bound, b, hb⟩ := r.terminates a ha
  exact ⟨b, ⟨bound, fun _ hf => runCodeAt_mono r.program a hf hb⟩,
    r.correct a ha bound b hb⟩

private theorem eventually_collect {α : Type*} {n : ℕ}
    (p : ℕ → Fin n → Option α) (a : Fin n → α)
    (h : ∀ i, EventuallyReturns (fun f => p f i) (a i)) :
    EventuallyReturns (fun f => collect (p f)) a := by
  induction n with
  | zero =>
    exact ⟨0, fun _ _ => congrArg some (funext fun i => i.elim0)⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := h 0
    obtain ⟨k, hk⟩ := ih (fun f i => p f i.succ) (Fin.tail a) (fun i => h i.succ)
    refine ⟨max m k, fun f hf => ?_⟩
    have eh := hm f (le_trans (le_max_left _ _) hf)
    have et := hk f (le_trans (le_max_right _ _) hf)
    simp [collect, eh, et]

private theorem eventually_firstPassing {α : Type*}
    (p : ℕ → α → Option Bool) (test : α → Bool) (l : List α)
    (h : ∀ i ∈ l, EventuallyReturns (fun f => p f i) (test i)) :
    EventuallyReturns (fun f => firstPassing (p f) l) (l.find? test) := by
  induction l with
  | nil => exact EventuallyReturns.pure none
  | cons i is ih =>
    obtain ⟨m, hm⟩ := h i (List.mem_cons_self ..)
    obtain ⟨k, hk⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨max m k, fun f hf => ?_⟩
    have ei := hm f (le_trans (le_max_left _ _) hf)
    have et := hk f (le_trans (le_max_right _ _) hf)
    cases e : test i <;> simp [firstPassing, ei, et, List.find?, e]

private theorem valid_of_decode (E : EffectiveRing R) {c : ℕ} {x : R}
    (h : E.decode c = some x) : E.toScalarCoding.Valid c := ⟨x, h⟩

private theorem value_of_decode (E : EffectiveRing R) {c : ℕ} {x : R}
    (h : E.decode c = some x) : E.toScalarCoding.value c = x := by
  simp [ScalarCoding.value, h]

@[simp] private theorem advance_leading (l : Type*) (n : ℕ) (i : l) :
    advanceEquiv l n (Sum.inl (Sum.inl i)) = Sum.inl i := rfl

@[simp] private theorem advance_pivot (l : Type*) (n : ℕ) (i : Fin 1) :
    advanceEquiv l n (Sum.inl (Sum.inr i)) = Sum.inr 0 := by
  have : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

@[simp] private theorem advance_active (l : Type*) (n : ℕ) (i : Fin n) :
    advanceEquiv l n (Sum.inr i) = Sum.inr i.succ := by
  apply congrArg Sum.inr
  apply Fin.ext
  simp [finSumFinEquiv_apply_right, Fin.val_succ]

private theorem advance_leading_det {l : Type*} [Fintype l] [DecidableEq l] {n : ℕ}
    (A : Matrix (l ⊕ Fin (n + 1)) (l ⊕ Fin (n + 1)) R) :
    ((advanceMatrix A).submatrix Sum.inl Sum.inl).det = borderedMinor A 0 0 := by
  congr 1
  ext (i | i) (j | j) <;> simp [advanceMatrix, borderedMatrix]

private theorem advance_bordered_det {l : Type*} [Fintype l] [DecidableEq l] {n : ℕ}
    (A : Matrix (l ⊕ Fin (n + 1)) (l ⊕ Fin (n + 1)) R) (i j : Fin n) :
    borderedMinor (advanceMatrix A) i j =
      (borderedMatrix A (Fin.cons 0 (fun _ : Fin 1 => i.succ))
        (Fin.cons 0 (fun _ : Fin 1 => j.succ))).det := by
  let e : (l ⊕ Fin 1) ⊕ Fin 1 ≃ l ⊕ Fin 2 :=
    (Equiv.sumAssoc l (Fin 1) (Fin 1)).trans (Equiv.sumCongr (Equiv.refl l) finSumFinEquiv)
  rw [← det_submatrix_equiv_self e]
  unfold borderedMinor
  congr 1
  have hz : ∀ a : Fin 1, a = 0 := fun _ => Subsingleton.elim _ _
  apply Matrix.ext
  intro a b
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp [hz, e, borderedMatrix, advanceMatrix] <;> rfl

private theorem swap_invariant (E : EffectiveRing R)
    {l : Type*} [Fintype l] [DecidableEq l] {n : ℕ}
    (A : Matrix (l ⊕ Fin (n + 1)) (l ⊕ Fin (n + 1)) R) (r : Fin (n + 1))
    {previous : ℕ} {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ}
    (h : StageInvariant E A previous C) :
    StageInvariant E (swapMatrix r A) previous (swapActive r C) := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro i j
  have he : borderedMatrix (swapMatrix r A) (fun _ : Fin 1 => i) (fun _ => j) =
      borderedMatrix A (fun _ : Fin 1 => Equiv.swap 0 r i) (fun _ => j) := by
    ext (a | a) (b | b) <;> rfl
  simpa only [swapActive, submatrix_apply, id_eq, borderedMinor, he] using h.2.2 (Equiv.swap 0 r i) j

private theorem swap_det {l : Type*} [Fintype l] [DecidableEq l] {n : ℕ}
    (A : Matrix (l ⊕ Fin (n + 1)) (l ⊕ Fin (n + 1)) R) (r : Fin (n + 1)) :
    (swapMatrix r A).det = if r = 0 then A.det else -A.det := by
  change (A.submatrix (Equiv.Perm.sumCongr (Equiv.refl l) (Equiv.swap 0 r)) id).det = _
  rw [Equiv.Perm.sumCongr_refl_swap, det_permute, Equiv.Perm.sign_swap']
  by_cases h : r = 0
  · subst r; simp
  · simp [h, Ne.symm h]

/-- Pivoting preserves the minor interpretation and tracks the sign of the exchange. -/
theorem pivoted_invariant : Specs.pivotedInvariant := by
  intro R _ E l _ _ n A previous C h r
  exact ⟨swap_invariant E A r h, swap_det A r⟩

/-- The zero active column test is sound, including after any active row exchanges. -/
theorem zero_column : Specs.zeroColumn := by
  intro R _ _ E l _ _ n A previous C h hz
  apply (show Specs.detZeroOfBorderedColumnZero from det_zero_of_borderedColumn_zero) A 0 h.2.1
  intro i
  rw [← value_of_decode E (h.2.2 i 0), hz]


private theorem eventually_updateEntry [IsDomain R] (E : EffectiveRing R) (D : EffectiveExactDivision E)
    {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ)
    (previous : ℕ) (i j : Fin n) (hC : ∀ a b, E.toScalarCoding.Valid (C a b))
    (hp : E.toScalarCoding.Valid previous) (hnz : E.toScalarCoding.value previous ≠ 0)
    (minor : R)
    (hid : E.toScalarCoding.value previous * minor =
      E.toScalarCoding.value (C 0 0) * E.toScalarCoding.value (C i.succ j.succ) -
      E.toScalarCoding.value (C i.succ 0) * E.toScalarCoding.value (C 0 j.succ)) :
    ∃ out, EventuallyReturns (fun f => updateEntry E D f previous C i j) out ∧
      E.decode out = some minor := by
  obtain ⟨a, ea, ha⟩ :=
    eventually_realizer E.mul (C 0 0, C i.succ j.succ) ⟨hC _ _, hC _ _⟩
  obtain ⟨b, eb, hb⟩ :=
    eventually_realizer E.mul (C i.succ 0, C 0 j.succ) ⟨hC _ _, hC _ _⟩
  obtain ⟨c, ec, hc⟩ := eventually_realizer E.neg b (valid_of_decode E hb)
  obtain ⟨d, ed, hd⟩ :=
    eventually_realizer E.add (a, c) ⟨valid_of_decode E ha, valid_of_decode E hc⟩
  have hdval : E.toScalarCoding.value d = E.toScalarCoding.value previous * minor := by
    rw [value_of_decode E hd, value_of_decode E ha, value_of_decode E hc, value_of_decode E hb,
      hid, sub_eq_add_neg]
  obtain ⟨out, eo, hv, hm⟩ :=
    eventually_realizer D.quotient (d, previous)
      ⟨valid_of_decode E hd, hp, hnz, ⟨minor, hdval⟩⟩
  obtain ⟨x, hx⟩ := hv
  have hxm : x = minor := by
    change E.toScalarCoding.value previous * E.toScalarCoding.value out = _ at hm
    rw [hdval, value_of_decode E hx] at hm
    exact mul_left_cancel₀ hnz hm
  refine ⟨out, ?_, hxm ▸ hx⟩
  obtain ⟨fa, fae⟩ := ea
  obtain ⟨fb, fbe⟩ := eb
  obtain ⟨fc, fce⟩ := ec
  obtain ⟨fd, fde⟩ := ed
  obtain ⟨fo, foe⟩ := eo
  refine ⟨fa + fb + fc + fd + fo, fun f hf => ?_⟩
  have ha' := fae f (by omega)
  have hb' := fbe f (by omega)
  have hc' := fce f (by omega)
  have hd' := fde f (by omega)
  have ho' := foe f (by omega)
  simp_all only [updateEntry, Option.bind_some, bind]

/-- The recurrence makes only exact divisions, and the next entries are the enlarged minors. -/
theorem exact_step : Specs.exactStep := by
  intro R _ _ E D l _ _ n A previous C h hpivot
  have hvp := value_of_decode E h.1
  have hval := fun i j => value_of_decode E (h.2.2 i j)
  have hminor (i j : Fin n) :
      E.toScalarCoding.value previous * borderedMinor (advanceMatrix A) i j =
        E.toScalarCoding.value (C 0 0) * E.toScalarCoding.value (C i.succ j.succ) -
        E.toScalarCoding.value (C i.succ 0) * E.toScalarCoding.value (C 0 j.succ) := by
    simp only [hvp, hval, advance_bordered_det]
    exact (show Specs.borderedMinorIdentity from borderedMinor_identity) A 0 i.succ j.succ h.2.1
  have he (i j : Fin n) := eventually_updateEntry E D C previous i j
    (fun a b => valid_of_decode E (h.2.2 a b)) (valid_of_decode E h.1)
    (hvp ▸ h.2.1) _ (hminor i j)
  choose next hnext hdecode using he
  refine ⟨next, eventually_collect _ _ (fun i => eventually_collect _ _ (hnext i)), ?_, ?_⟩
  · unfold StageInvariant
    rw [advance_leading_det]
    exact ⟨h.2.2 0 0, hval 0 0 ▸ hpivot, hdecode⟩
  · intro i j
    rw [value_of_decode E (hdecode i j)]
    exact hminor i j

private theorem eventually_pivotRow (E : EffectiveRing R) {n : ℕ}
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ)
    (hC : ∀ i, E.toScalarCoding.Valid (C i 0)) :
    ∃ r, EventuallyReturns (fun f => pivotRow E f C) r ∧
      match r with
      | none => ∀ i, E.toScalarCoding.value (C i 0) = 0
      | some i => E.toScalarCoding.value (C i 0) ≠ 0 := by
  classical
  let test (i : Fin (n + 1)) := decide (E.toScalarCoding.value (C i 0) ≠ 0)
  have he (i : Fin (n + 1)) : EventuallyReturns
      (fun f => (runCodeAt E.equal.program f (C i 0, E.zeroCode)).map Bool.not) (test i) := by
    obtain ⟨b, hb, h⟩ :=
      eventually_realizer E.equal (C i 0, E.zeroCode) ⟨hC i, valid_of_decode E E.zero_correct⟩
    change (b = true ↔ E.toScalarCoding.value (C i 0) = E.toScalarCoding.value E.zeroCode) at h
    rw [value_of_decode E E.zero_correct] at h
    have ht : b.not = test i := by
      cases b <;> simp_all [test]
    exact ht ▸ hb.map Bool.not
  let rows := List.finRange (n + 1)
  have hr := eventually_firstPassing _ test rows (fun i _ => he i)
  refine ⟨rows.find? test, hr, ?_⟩
  cases eq : rows.find? test with
  | none =>
    intro i
    have hz := List.find?_eq_none.mp eq i (by simp [rows])
    simpa [test] using hz
  | some i => simpa [test] using List.find?_some eq


private theorem eventually_stage [IsDomain R] (E : EffectiveRing R) (D : EffectiveExactDivision E)
    {n : ℕ} {l : Type*} [Fintype l] [DecidableEq l]
    (A : Matrix (l ⊕ Fin n) (l ⊕ Fin n) R)
    (previous : ℕ) (C : Matrix (Fin n) (Fin n) ℕ)
    (h : StageInvariant E A previous C) :
    ∃ out, EventuallyReturns (fun f => runBareiss E D f previous C) out ∧
      E.decode out = some A.det := by
  induction n generalizing l previous with
  | zero =>
    have hdet : (A.submatrix Sum.inl Sum.inl).det = A.det :=
      det_submatrix_equiv_self (Equiv.sumEmpty l (Fin 0)).symm A
    exact ⟨previous, EventuallyReturns.pure previous, hdet ▸ h.1⟩
  | succ n ih =>
    obtain ⟨row, hrow, htest⟩ :=
      eventually_pivotRow E C (fun i => valid_of_decode E (h.2.2 i 0))
    cases row with
    | none =>
      have hzero := (show Specs.zeroColumn from zero_column) E A previous C h htest
      refine ⟨E.zeroCode, ?_, hzero.symm ▸ E.zero_correct⟩
      obtain ⟨f₀, h₀⟩ := hrow
      exact ⟨f₀, fun f hf => by simp [runBareiss, h₀ f hf]⟩
    | some r =>
      let B := swapActive r C
      let M := swapMatrix r A
      have hp : E.toScalarCoding.value (B 0 0) ≠ 0 := by
        simpa [B, swapActive] using htest
      obtain ⟨next, hnext, hinv, _⟩ :=
        (show Specs.exactStep from exact_step) E D M previous B (swap_invariant E A r h) hp
      obtain ⟨out, hout, hdecode⟩ := ih (advanceMatrix M) (B 0 0) next hinv
      rw [advanceMatrix, det_submatrix_equiv_self, show M = swapMatrix r A from rfl,
        swap_det] at hdecode
      have hfinish : ∃ result, EventuallyReturns
          (fun f => if r = 0 then some out else runCodeAt E.neg.program f out) result ∧
            E.decode result = some A.det := by
        by_cases hr : r = 0
        · exact ⟨out, by simpa [hr] using EventuallyReturns.pure out, by simpa [hr] using hdecode⟩
        · obtain ⟨result, he, hd⟩ := eventually_realizer E.neg out (valid_of_decode E hdecode)
          exact ⟨result, by simpa [hr] using he,
            by simpa [value_of_decode E hdecode, hr] using hd⟩
      obtain ⟨result, hresult, hd⟩ := hfinish
      obtain ⟨fr, hre⟩ := hrow
      obtain ⟨fn, hne⟩ := hnext
      obtain ⟨fo, hoe⟩ := hout
      obtain ⟨ff, hfe⟩ := hresult
      refine ⟨result, ⟨fr + fn + fo + ff, fun f hf => ?_⟩, hd⟩
      have er := hre f (by omega)
      have en := hne f (by omega)
      have eo := hoe f (by omega)
      have ef := hfe f (by omega)
      simpa [runBareiss, er, ← show B = swapActive r C from rfl, en, eo] using ef

private theorem initial_bordered {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    borderedMinor (A.submatrix (Equiv.emptySum (Fin 0) (Fin n))
      (Equiv.emptySum (Fin 0) (Fin n))) i j = A i j := by
  unfold borderedMinor
  rw [← det_submatrix_equiv_self (Equiv.emptySum (Fin 0) (Fin 1)).symm, det_fin_one]
  rfl

/-- Increasing the scalar evaluation budget eventually computes the determinant. -/
theorem determinant_computation : Specs.determinantComputation := by
  intro R _ _ E D n C hC
  let e := Equiv.emptySum (Fin 0) (Fin n)
  let A := C.map E.toScalarCoding.value
  have hbase : StageInvariant E (A.submatrix e e) E.oneCode C := by
    refine ⟨by simpa using E.one_correct, by simp, ?_⟩
    intro i j
    rw [initial_bordered]
    obtain ⟨x, hx⟩ := hC i j
    change E.decode (C i j) = some (E.toScalarCoding.value (C i j))
    rwa [value_of_decode E hx]
  simpa only [det_submatrix_equiv_self] using eventually_stage E D _ _ _ hbase


private def Keeps {α : Type*} (x y : Option α) : Prop :=
  ∀ a, x = some a → y = some a

private theorem Keeps.refl {α : Type*} (x : Option α) : Keeps x x :=
  fun _ h => h

private theorem Keeps.bind {α β : Type*} {x y : Option α}
    {p q : α → Option β} (h : Keeps x y) (h' : ∀ a, Keeps (p a) (q a)) :
    Keeps (x.bind p) (y.bind q) := by
  intro b hb
  cases hx : x with
  | none => simp [hx] at hb
  | some a =>
    rw [h a hx]
    exact h' a b (by simpa [hx] using hb)

private theorem Keeps.map {α β : Type*} {x y : Option α} (h : Keeps x y) (g : α → β) :
    Keeps (x.map g) (y.map g) := by
  intro b hb
  cases hx : x with
  | none => simp [hx] at hb
  | some a => simpa [h a hx] using (show (some a).map g = some b by simpa [hx] using hb)

private theorem keeps_collect {α : Type*} {n : ℕ} (p q : Fin n → Option α)
    (h : ∀ i, Keeps (p i) (q i)) : Keeps (collect p) (collect q) := by
  induction n with
  | zero => exact Keeps.refl _
  | succ n ih =>
    exact (h 0).bind fun head =>
      (ih (fun i => p i.succ) (fun i => q i.succ) (fun i => h i.succ)).bind fun _ =>
        Keeps.refl _

private theorem keeps_firstPassing {α : Type*} (p q : α → Option Bool) (l : List α)
    (h : ∀ i, Keeps (p i) (q i)) : Keeps (firstPassing p l) (firstPassing q l) := by
  induction l with
  | nil => exact Keeps.refl _
  | cons i is ih =>
    intro x hx
    cases ep : p i with
    | none => simp [firstPassing, ep] at hx
    | some b =>
      have eq := h i b ep
      cases b with
      | true => simpa [firstPassing, ep, eq] using hx
      | false => exact (by simpa [firstPassing, eq] using ih x (by simpa [firstPassing, ep] using hx))

/-- A successful evaluation is stable under an increase of the fuel budget. -/
theorem runBareiss_mono (E : EffectiveRing R) (D : EffectiveExactDivision E) {f g : ℕ}
    (hfg : f ≤ g) {n : ℕ} (p : ℕ) (C : Matrix (Fin n) (Fin n) ℕ) {out : ℕ}
    (h : runBareiss E D f p C = some out) : runBareiss E D g p C = some out := by
  have hc {α β : Type} [Primcodable α] [Primcodable β]
      (program : Nat.Partrec.Code) (a : α) :
      Keeps (runCodeAt (B := β) program f a) (runCodeAt program g a) :=
    fun _ h => runCodeAt_mono program a hfg h
  induction n generalizing p out with
  | zero => exact h
  | succ n ih =>
    have hrow : Keeps (pivotRow E f C) (pivotRow E g C) :=
      keeps_firstPassing _ _ _ (fun i => (hc E.equal.program (C i 0, E.zeroCode)).map Bool.not)
    have hupdate (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) :
        Keeps (updateBlock E D f p B) (updateBlock E D g p B) :=
      keeps_collect _ _ fun i => keeps_collect _ _ fun j =>
        (hc E.mul.program (B 0 0, B i.succ j.succ)).bind fun d =>
        (hc E.mul.program (B i.succ 0, B 0 j.succ)).bind fun o =>
        (hc E.neg.program o).bind fun neg =>
        (hc E.add.program (d, neg)).bind fun num => hc D.quotient.program (num, p)
    have hrun : Keeps (runBareiss E D f p C) (runBareiss E D g p C) := by
      refine hrow.bind ?_
      intro row
      cases row with
      | none => exact Keeps.refl _
      | some r =>
        let B := swapActive r C
        refine (hupdate B).bind fun next => Keeps.bind ?_ ?_
        · exact fun _ ho => ih (B 0 0) next ho
        · intro a
          by_cases hr : r = 0
          · simpa [hr] using Keeps.refl (some a)
          · simpa [hr] using (hc (β := ℕ) E.neg.program a)
    exact hrun out h

/-- Every successful evaluation computes the determinant, including the first success. -/
theorem correct_evaluation : Specs.correctEvaluation := by
  intro R _ _ E D n C hC f result hp
  obtain ⟨out, ⟨g, h⟩, hd⟩ :=
    (show Specs.determinantComputation from determinant_computation) E D C hC
  have he := runBareiss_mono E D (le_max_left f g) E.oneCode C hp
  have ho : runBareiss E D (max f g) E.oneCode C = some out := h _ (le_max_right _ _)
  exact (Option.some.inj (ho.symm.trans he)) ▸ hd

/-- Search the bounded evaluations until one succeeds, yielding a certified scalar code. -/
def determinant (E : EffectiveRing R) [IsDomain R] (D : EffectiveExactDivision E)
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ) (hC : ∀ i j, E.toScalarCoding.Valid (C i j)) :
    {out : ℕ // E.decode out = some (C.map E.toScalarCoding.value).det} :=
  let evaluate := fun f => runBareiss E D f E.oneCode C
  have ht : ∃ f, (evaluate f).isSome := by
    obtain ⟨out, ⟨f, h⟩, _⟩ :=
      (show Specs.determinantComputation from determinant_computation) E D C hC
    exact ⟨f, by simp [evaluate, h f le_rfl]⟩
  let f := Nat.find ht
  have hs : (evaluate f).isSome := Nat.find_spec ht
  let result := (evaluate f).get hs
  ⟨result, (show Specs.correctEvaluation from correct_evaluation) E D C hC f result
    (Option.some_get hs).symm⟩

end JointGeometry.Bareiss
