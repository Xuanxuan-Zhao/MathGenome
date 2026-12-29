import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CechAlternating

open CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.Cech.Choice

variable {X : TopCat.{u}} {U : Cover X} {A : AbSheaf X}

private def invs : List (Idx U) → ℕ
  | [] => 0
  | i :: l => (l.filter (· < i)).length + invs l

private lemma flipParity (s : List (Idx U)) (i j : Idx U) (t : List (Idx U)) (h : i ≠ j) :
    invs (s ++ i :: j :: t) % 2 ≠ invs (s ++ j :: i :: t) % 2 := by
  induction s with
  | nil =>
    rcases lt_or_gt_of_ne h with e | e
    · simp only [List.nil_append, invs, List.filter_cons, decide_eq_true_eq,
        e, not_lt.mpr e.le, ite_true, ite_false, List.length_cons]
      omega
    · simp only [List.nil_append, invs, List.filter_cons, decide_eq_true_eq,
        e, not_lt.mpr e.le, ite_true, ite_false, List.length_cons]
      omega
  | cons a s ih =>
    have p := ((List.Perm.swap j i t).append_left s).filter (fun b => decide (b < a))
    simp only [List.cons_append, invs, p.length_eq]
    omega

private def signed {G : Type*} [AddCommGroup G] (l : List (Idx U)) (x : G) :=
  if invs l % 2 = 0 then x else -x

private lemma signed_swap {G : Type*} [AddCommGroup G]
    (s : List (Idx U)) (i j : Idx U) (t : List (Idx U)) (h : i ≠ j) (x : G) :
    signed (s ++ i :: j :: t) x = -signed (s ++ j :: i :: t) x := by
  have e := flipParity s i j t h
  unfold signed
  split <;> split <;> first | omega | simp

private lemma permClosed (Q : List (Idx U) → Prop)
    (step : ∀ (s : List (Idx U)) i j t, Q (s ++ i :: j :: t) → Q (s ++ j :: i :: t))
    {l r : List (Idx U)} (p : l.Perm r) : Q l → Q r := by
  suffices ∀ s : List (Idx U), Q (s ++ l) → Q (s ++ r) from this []
  induction p with
  | nil => exact fun _ => id
  | cons a _ ih => intro s; simpa using ih (s ++ [a])
  | swap i j t => exact fun s => step s j i t
  | trans _ _ ih ig => exact fun s h => ig s (ih s h)

private lemma signed_zero {G : Type*} [AddCommGroup G] (l : List (Idx U)) :
    signed l (0 : G) = 0 := by simp [signed]

private lemma signed_res {W T : Opens X} (h : T ≤ W) (l : List (Idx U)) (x : Sec A W) :
    res A h (signed l x) = signed l (res A h x) := by
  unfold signed
  split <;> simp

private lemma fits_perm {W : Opens X} {l r : List (Idx U)} (p : l.Perm r)
    (h : Fits U W l) : Fits U W r :=
  fun i hi => h i (p.mem_iff.mpr hi)

theorem alternating : alternatingType.{u} := by
  classical
  intro X U A k P restrictP swapP zeroP existsP
  -- Choose an unsigned family once per permutation class.
  have families : ∀ m : Multiset (Idx U), ∃ b : (W : Opens X) → Sec A W,
      ∀ l : List (Idx U), (l : Multiset (Idx U)) = m →
      ∀ W, Fits U W l →
        (∀ T (h : T ≤ W), res A h (b W) = b T) ∧
        ((l.length ≠ k ∨ ¬l.Nodup) → b W = 0) ∧ P W l (signed l (b W)) := by
    intro m
    refine Quot.inductionOn m ?_
    intro r
    change ∃ _, ∀ l : List (Idx U), (l : Multiset (Idx U)) = ↑r → _
    by_cases valid : r.length = k ∧ r.Nodup
    · let D := ⨅ i ∈ r, U.sets i
      obtain ⟨x,hx⟩ := existsP r valid.1 valid.2
      let y : Sec A D := signed r x
      refine ⟨fun W => if h : W ≤ D then res A h y else 0, ?_⟩
      intro l e W hl
      have p : r.Perm l := Multiset.coe_eq_coe.mp e.symm
      have hr := fits_perm p.symm hl
      have hw : W ≤ D := le_iInf fun i => le_iInf fun hi => hr i hi
      simp only [dite_eq_left hw]
      refine ⟨?_, ?_, ?_⟩
      · intro T h
        rw [dite_eq_left (h.trans hw)]
        exact (A.obj.map_comp_apply (homOfLE hw).op (homOfLE h).op y).symm
      · rintro (h | h)
        · exact (h (p.length_eq.symm.trans valid.1)).elim
        · exact (h (p.nodup_iff.mp valid.2)).elim
      · let z := res A hw y
        let Q := fun t => Fits U W t ∧ P W t (signed t z)
        have start : Q r := by
          refine ⟨hr, ?_⟩
          have hf : Fits U D r := fun i hi => iInf₂_le i hi
          have hy : signed r z = res A hw x := by
            dsimp [z, y]
            rw [signed_res]
            unfold signed
            split <;> simp
          rw [hy]
          exact restrictP D W hw r x hf hx
        suffices Q l from this.2
        refine permClosed Q ?_ p start
        intro s i j t h
        by_cases hij : i = j
        · subst j; exact h
        refine ⟨fits_perm ((List.Perm.swap j i t).append_left s) h.1, ?_⟩
        rw [signed_swap s j i t (Ne.symm hij)]
        exact swapP W s i j t _ h.1 h.2
    · refine ⟨fun _ => 0, ?_⟩
      intro l e W hl
      have p : l.Perm r := Multiset.coe_eq_coe.mp e
      refine ⟨fun _ _ => map_zero _, fun _ => rfl, ?_⟩
      rw [signed_zero]
      apply zeroP W l hl
      by_cases h : l.length = k
      · exact Or.inr fun hn => valid ⟨p.length_eq.symm.trans h, p.nodup_iff.mp hn⟩
      exact Or.inl h
  choose b hb using families
  refine ⟨fun W l => signed l (b l W), ?_, fun W l hl => (hb l l rfl W hl).2.2⟩
  constructor
  · intro W T h l hl
    rw [signed_res, (hb l l rfl W hl).1 T h]
  · intro W l hl h
    rw [(hb l l rfl W hl).2.1 (.inl h), signed_zero]
  · intro W l hl h
    rw [(hb l l rfl W hl).2.1 (.inr h), signed_zero]
  · intro W s i j t hl
    by_cases h : i = j
    · subst j
      have hn : ¬(s ++ i :: i :: t).Nodup := by
        intro hd
        have ht := hd.of_append_right
        simp at ht
      rw [(hb _ _ rfl W hl).2.1 (.inr hn), signed_zero, neg_zero]
    rw [Multiset.coe_eq_coe.mpr ((List.Perm.swap j i t).append_left s)]
    exact signed_swap s i j t h _

end FourVolumes.AN05.Cech.Choice
