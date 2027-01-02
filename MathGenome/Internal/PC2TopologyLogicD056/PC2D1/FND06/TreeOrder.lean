import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TreeOrder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01

namespace PC2D1.FND06.TreeOrder
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic
open scoped Classical

private theorem closedAll {X I : Type} [TopologicalSpace X] {p : X → I → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

theorem trees_closed : IsClosed trees := by
  change IsClosed {T : Cube | ∀ s t : List ℕ, s <+: t → T t = true → T s = true}
  apply closedAll
  intro s
  apply closedAll
  intro t
  exact (isClosed_discrete {b : Bool × Bool | s <+: t → b.1 = true → b.2 = true}).preimage
    ((continuous_apply (A := fun _ : List ℕ => Bool) t).prodMk (continuous_apply (A := fun _ : List ℕ => Bool) s))

theorem code_continuous : Continuous code := by
  apply continuous_pi
  rintro ⟨i,j⟩
  let g : Bool × Bool → Bool := fun b =>
    if b.1 then
      if b.2 then decide (kb (enumWord i) (enumWord j)) else true
    else if b.2 then false else decide (i < j)
  have h (i : ℕ) : Continuous (fun T : Tr => T.val (enumWord i)) :=
    (continuous_apply _).comp continuous_subtype_val
  exact (continuous_of_discreteTopology (f := g)).comp ((h i).prodMk (h j))

theorem code_linear (T : Tr) : linear (code T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases h : T.val (enumWord i) <;> simp [rel, code, h, decide_eq_true_eq] <;> exact lt_irrefl _
  · intro i j k
    cases hi : T.val (enumWord i) <;> cases hj : T.val (enumWord j) <;>
      cases hk : T.val (enumWord k) <;> simp [rel, code, hi, hj, hk, decide_eq_true_eq] <;>
      exact fun a b => lt_trans a b
  · intro i j
    have inj : toLex (digit (enumWord i)) = toLex (digit (enumWord j)) → i = j := by
      intro h
      apply enumWord.injective
      exact List.ext_getElem? (congrFun (show digit (enumWord i) = digit (enumWord j) from h))
    cases hi : T.val (enumWord i) <;> cases hj : T.val (enumWord j) <;>
      simp [rel, code, hi, hj, decide_eq_true_eq]
    · exact Classical.em _
    · exact or_iff_not_imp_left.mpr fun h => lt_or_gt_of_ne (mt inj h)

private theorem bitContinuous (i : ℕ × ℕ) : Continuous (fun r : Code => r i) :=
  continuous_apply i

theorem linear_borel : MeasurableSet {r : Code | linear r} := by
  apply IsClosed.measurableSet
  unfold linear
  rw [Set.ofPred_and, Set.ofPred_and]
  refine IsClosed.inter (closedAll fun i => ?_) (IsClosed.inter
    (closedAll fun i => closedAll fun j => closedAll fun k => ?_)
    (closedAll fun i => closedAll fun j => ?_))
  · exact (isClosed_discrete {b : Bool | ¬ b = true}).preimage (bitContinuous (i,i))
  · exact (isClosed_discrete {b : Bool × Bool × Bool |
      b.1 = true → b.2.1 = true → b.2.2 = true}).preimage
      ((bitContinuous (i,j)).prodMk ((bitContinuous (j,k)).prodMk (bitContinuous (i,k))))
  · exact (isClosed_discrete {b : Bool × Bool | i = j ∨ b.1 = true ∨ b.2 = true}).preimage
      ((bitContinuous (i,j)).prodMk (bitContinuous (j,i)))

theorem wo_coanalytic : coanalytic WO := by
  let D : Set (Code × Baire) := {p | ∀ n, rel p.1 (p.2 (n+1)) (p.2 n)}
  have hd : IsClosed D := by
    have e : D = {p : Code × Baire | ∀ n i j : ℕ,
        p.2 (n+1) = i → p.2 n = j → rel p.1 i j} := by
      ext p
      simp [D]
    rw [e]
    refine closedAll fun n => closedAll fun i => closedAll fun j => ?_
    exact (isClosed_discrete {b : ℕ × ℕ × Bool |
      b.1 = i → b.2.1 = j → b.2.2 = true}).preimage
      (((continuous_apply (A := fun _ : ℕ => ℕ) (n+1)).comp continuous_snd).prodMk
        (((continuous_apply (A := fun _ : ℕ => ℕ) n).comp continuous_snd).prodMk
        ((bitContinuous (i,j)).comp continuous_fst)))
  have ha : analytic (Prod.fst '' D) := ⟨D, hd, rfl⟩
  have hb := C02_01.analytic_of_borel linear_borel.compl
  change analytic WOᶜ
  have eq : WOᶜ = {r : Code | linear r}ᶜ ∪ Prod.fst '' D := by
    ext r
    change ¬ (linear r ∧ WellFounded (rel r)) ↔ ¬ linear r ∨ _
    rw [not_and_or, wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff]
    apply or_congr_right
    constructor
    · rintro ⟨⟨f,h⟩⟩
      exact ⟨(r,f), h, rfl⟩
    · rintro ⟨⟨s,f⟩, h, rfl⟩
      exact ⟨⟨f,h⟩⟩
  rw [eq, Set.union_eq_iUnion]
  apply C02_01.analytic_iUnion
  rintro (_|_)
  · exact ha
  · exact hb

-- After the first k digits stabilize, the next digit cannot increase.
-- Take the first k+1 digits from a point attaining its minimum on this tail.
private theorem stable (w : ℕ → List ℕ) (h : ∀ n, kb (w (n+1)) (w n)) (k : ℕ) :
    ∃ N, ∀ m ≥ N, ∀ j < k, digit (w m) j = digit (w N) j := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    have anti : StrictAnti (fun n => toLex (digit (w n))) :=
      strictAnti_nat_of_succ_lt h
    obtain ⟨_, ⟨M,hM,rfl⟩, least⟩ := wellFounded_lt.has_min
      ((fun m => digit (w m) k) '' Set.Ici N) ⟨_, N, Nat.le_refl N, rfl⟩
    change N ≤ M at hM
    refine ⟨M, fun m hm j hj => ?_⟩
    have prev (i : ℕ) (hi : i < k) : digit (w m) i = digit (w M) i :=
      (hN m (hM.trans hm) i hi).trans (hN M hM i hi).symm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact prev j hj
    rcases hm.eq_or_lt with rfl | lt
    · rfl
    obtain ⟨i,he,hi⟩ := anti lt
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (hi.ne (prev i hij)).elim
    · exact (least _ ⟨m, hM.trans hm, rfl⟩ hi).elim
    · exact he j hij

private theorem branchOfDescent (T : Tr) (w : ℕ → List ℕ)
    (hw : ∀ n, T.val (w n) = true) (h : ∀ n, kb (w (n+1)) (w n)) :
    (body (asTree T)).Nonempty := by
  -- Every strict decrease after stabilization occurs farther to the right,
  -- so the stable digits are genuine natural numbers.
  have lim (j : ℕ) : ∃ a : ℕ, ∃ N, ∀ m ≥ N, (w m)[j]? = some a := by
    obtain ⟨N,hN⟩ := stable w h (j+1)
    obtain ⟨i,_,hi⟩ := h N
    change digit (w (N+1)) i < digit (w N) i at hi
    have hji : j < i := by
      by_contra! le
      exact hi.ne (hN _ (Nat.le_succ _) _ (Nat.lt_succ_of_le le))
    have hil : i < (w (N+1)).length := by
      by_contra! le
      have e : digit (w (N+1)) i = ⊤ := List.getElem?_eq_none le
      rw [e] at hi
      exact (not_lt_of_ge le_top hi)
    refine ⟨(w (N+1))[j]'(hji.trans hil), N, fun m hm => ?_⟩
    have eq (k : ℕ) (hk : N ≤ k) : (w k)[j]? = (w N)[j]? :=
      hN k hk j (Nat.lt_succ_self _)
    rw [eq m hm, ← eq (N+1) (Nat.le_succ _)]
    exact List.getElem?_eq_getElem (hji.trans hil)
  choose x M hx using lim
  refine ⟨x, fun n => ?_⟩
  obtain ⟨N,hN⟩ := stable w h n
  have dig (j : ℕ) (hj : j < n) : (w N)[j]? = some (x j) :=
    Eq.trans (show (w N)[j]? = (w (max N (M j)))[j]? from
      (hN _ (le_max_left _ _) j hj).symm) (hx j _ (le_max_right _ _))
  apply T.property (t := w N) _ (hw N)
  apply List.prefix_iff_getElem.mpr
  have len : (initial x n).length = n := by simp [initial]
  refine ⟨?_, ?_⟩
  · rw [len]
    by_contra! lt
    exact (Nat.lt_irrefl _ (List.getElem?_eq_some_iff.mp (dig _ lt)).choose).elim
  · intro j hj
    have e := (List.getElem?_eq_some_iff.mp (dig j (len ▸ hj))).choose_spec
    simp [initial, e]

private theorem initial_descends (x : Baire) (n : ℕ) :
    kb (initial x (n+1)) (initial x n) := by
  refine ⟨n, ?_, ?_⟩
  · intro j hj
    change (initial x (n+1))[j]? = (initial x n)[j]?
    simp only [initial, List.getElem?_ofFn, dif_pos hj, dif_pos (Nat.lt_succ_of_lt hj)]
  · change digit (initial x (n+1)) n < digit (initial x n) n
    have a : digit (initial x (n+1)) n = ↑(x n) := by
      change (initial x (n+1))[n]? = some (x n)
      simp only [initial, List.getElem?_ofFn, dif_pos (Nat.lt_succ_self n)]
    have b : digit (initial x n) n = ⊤ := List.getElem?_eq_none (by simp [initial])
    rw [a,b]
    exact WithTop.coe_lt_top _

theorem code_wo (T : Tr) : code T ∈ WO ↔ T ∈ WF := by
  change linear (code T) ∧ WellFounded (rel (code T)) ↔ ¬ (body (asTree T)).Nonempty
  rw [and_iff_right (code_linear T), wellFounded_iff_isEmpty_descending_chain]
  constructor
  · rintro h ⟨x,hx⟩
    change ∀ n, T.val (initial x n) = true at hx
    refine h.false ⟨fun n => enumWord.symm (initial x n), fun n => ?_⟩
    simp [rel, code, hx, initial_descends]
  · intro no
    constructor
    rintro ⟨f,hf⟩
    -- After a least enumeration index, descent cannot continue among nonnodes.
    obtain ⟨_,⟨N,rfl⟩,hN⟩ := wellFounded_lt.has_min (Set.range f) ⟨_,0,rfl⟩
    have mem : ∀ m, T.val (enumWord (f (N+1+m))) = true := by
      intro m
      induction m with
      | zero =>
        have h := hf N
        have hn := hN _ (Set.mem_range_self (f := f) (N+1))
        cases a : T.val (enumWord (f (N+1))) <;>
          cases b : T.val (enumWord (f N)) <;> simp_all [rel, code]
      | succ m ih =>
        have h := hf (N+1+m)
        rw [← Nat.add_assoc]
        cases a : T.val (enumWord (f (N+1+m+1))) <;> simp_all [rel, code]
    apply no
    refine branchOfDescent T (fun m => enumWord (f (N+1+m))) mem (fun m => ?_)
    have h := hf (N+1+m)
    rw [Nat.add_assoc (N+1) m 1] at h
    simpa [rel, code, mem, decide_eq_true_eq] using h

end PC2D1.FND06.TreeOrder
