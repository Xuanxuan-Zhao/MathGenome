import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RootTransport
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE

namespace JointGeometry.GEO13_RootTransport

open JointGeometry.OrderedRing
open Polynomial IntermediateField
open Specs.JointGeometry.GEO13_RootTransport

universe u v w

abbrev orderedRootFormula := @Specs.JointGeometry.GEO13_RootTransport.orderedRootFormula

section FormulaCorrectness

variable {A : Type u} {R : Type v} [Field A] [Field R] (i : A →+* R)

private theorem eval_polynomialTerm (p : A[X]) (a : R) :
    (polynomialTerm p).eval i (fun _ => a) = p.eval₂ i a := by
  have power (n : ℕ) : (variablePower n).eval i (fun _ => a) = a ^ n := by
    induction n with
    | zero => simp [variablePower, Term.eval]
    | succ n ih => simp [variablePower, Term.eval, ih, pow_succ]
  have sum (n : ℕ) : (coefficientSum p n).eval i (fun _ => a) =
      ∑ j ∈ Finset.range n, i (p.coeff j) * a ^ j := by
    induction n with
    | zero => simp [coefficientSum, Term.eval]
    | succ n ih => simp [coefficientSum, Term.eval, ih, power, Finset.sum_range_succ]
  rw [polynomialTerm, sum, eval₂_eq_sum_range]

variable [LinearOrder R]

private theorem mem_lowerRoots {p : A[X]} (hp : p ≠ 0) {a b : R} :
    b ∈ lowerRoots i p a ↔ p.eval₂ i b = 0 ∧ b < a := by
  rw [lowerRoots, Finset.mem_filter, Multiset.mem_toFinset,
    Polynomial.mem_roots_map_of_injective i.injective hp]

private theorem card_lowerRoots_lt_of_root {p : A[X]} (hp : p ≠ 0) {a b : R}
    (hb : p.eval₂ i b = 0) (hba : b < a) :
    (lowerRoots i p b).card < (lowerRoots i p a).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · obtain ⟨hx, hxb⟩ := (mem_lowerRoots i hp).1 hx
    exact (mem_lowerRoots i hp).2 ⟨hx, hxb.trans hba⟩
  · have hm := (mem_lowerRoots i hp).2 ⟨hb, hba⟩
    rw [← h] at hm
    exact (lt_irrefl b) ((mem_lowerRoots i hp).1 hm).2

theorem orderedRoot_unique : OrderedRootUnique.{u,v} := by
  intro A R _ _ _ i p hp k a b ha hb
  rcases lt_trichotomy a b with h | h | h
  · have hlt := card_lowerRoots_lt_of_root i hp ha.1 h
    rw [ha.2, hb.2] at hlt
    exact (lt_irrefl k hlt).elim
  · exact h
  · have hlt := card_lowerRoots_lt_of_root i hp hb.1 h
    rw [ha.2, hb.2] at hlt
    exact (lt_irrefl k hlt).elim

private theorem succ_le_card_lowerRoots_iff {p : A[X]} (hp : p ≠ 0) (a : R) (k : ℕ) :
    k + 1 ≤ (lowerRoots i p a).card ↔
      ∃ b : R, b < a ∧ p.eval₂ i b = 0 ∧ k ≤ (lowerRoots i p b).card := by
  classical
  constructor
  · intro h
    let L := lowerRoots i p a
    have hL : L.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt h)
    let b := L.max' hL
    have hb : b ∈ L := Finset.max'_mem _ _
    obtain ⟨hbRoot, hba⟩ := (mem_lowerRoots i hp).1 hb
    have hsplit : L = insert b (lowerRoots i p b) := by
      ext x
      rw [Finset.mem_insert]
      constructor
      · intro hx
        rcases (L.le_max' x hx).lt_or_eq with hxb | hxb
        · exact Or.inr ((mem_lowerRoots i hp).2 ⟨((mem_lowerRoots i hp).1 hx).1, hxb⟩)
        · exact Or.inl hxb
      · rintro (rfl | hx)
        · exact hb
        · obtain ⟨hxRoot, hxb⟩ := (mem_lowerRoots i hp).1 hx
          exact (mem_lowerRoots i hp).2 ⟨hxRoot, hxb.trans hba⟩
    have hbNot : b ∉ lowerRoots i p b :=
      fun hm => (lt_irrefl b) ((mem_lowerRoots i hp).1 hm).2
    change k + 1 ≤ L.card at h
    rw [hsplit, Finset.card_insert_of_notMem hbNot] at h
    exact ⟨b, hba, hbRoot, Nat.le_of_succ_le_succ h⟩
  · rintro ⟨b, hba, hb, hcard⟩
    exact Nat.succ_le_of_lt (hcard.trans_lt (card_lowerRoots_lt_of_root i hp hb hba))

variable [IsStrictOrderedRing R]

private theorem realize_atLeastBelow {p : A[X]} (hp : p ≠ 0) (k : ℕ) (a : R) :
    (atLeastBelow (polynomialTerm p) k).realize i (fun _ => a) ↔
      k ≤ (lowerRoots i p a).card := by
  induction k generalizing a with
  | zero => exact iff_of_true trivial (Nat.zero_le _)
  | succ k ih =>
    rw [succ_le_card_lowerRoots_iff i hp]
    change (∃ b : R, (Fin.snoc (α := fun _ => R) (fun _ : Fin 1 => a) b) 1 +
      -(Fin.snoc (α := fun _ => R) (fun _ : Fin 1 => a) b) 0 < 0 ∧
      ((polynomialTerm p).rename (fun _ => (1 : Fin 2))).eval i
        (Fin.snoc (α := fun _ => R) (fun _ : Fin 1 => a) b) = 0 ∧
      ((atLeastBelow (polynomialTerm p) k).rename (fun _ => (1 : Fin 2))).realize i
        (Fin.snoc (α := fun _ => R) (fun _ : Fin 1 => a) b)) ↔ _
    apply exists_congr
    intro b
    rw [Term.eval_rename, Formula.realize_rename]
    have h0 : Fin.snoc (α := fun _ => R) (fun _ : Fin 1 => a) b 0 = a :=
      Fin.snoc_apply_zero (α := fun _ => R) b (fun _ : Fin 1 => a)
    have h1 : Fin.snoc (α := fun _ => R) (fun _ : Fin 1 => a) b 1 = b :=
      Fin.snoc_last (α := fun _ => R) b (fun _ : Fin 1 => a)
    have hcomp : Fin.snoc (α := fun _ => R) (fun _ : Fin 1 => a) b ∘ (fun _ : Fin 1 => (1 : Fin 2)) =
        fun _ => b := funext fun _ => h1
    rw [h0, h1, hcomp, eval_polynomialTerm i, ih, ← sub_eq_add_neg, sub_neg]

theorem orderedRootFormula_correct : OrderedRootFormulaCorrect.{u,v} := by
  intro A R _ _ _ _ i p hp k a
  change ((polynomialTerm p).eval i (fun _ => a) = 0 ∧
    (atLeastBelow (polynomialTerm p) k).realize i (fun _ => a) ∧
    ¬(atLeastBelow (polynomialTerm p) (k + 1)).realize i (fun _ => a)) ↔ _
  rw [eval_polynomialTerm i, realize_atLeastBelow i hp, realize_atLeastBelow i hp, IsRootAt]
  exact and_congr_right fun _ => by omega

end FormulaCorrectness

private theorem realize_closed_exists {A : Type u} {R : Type v}
    [Field A] [Field R] [LinearOrder R] (i : A →+* R) (φ : Formula A 1) :
    (Formula.ex φ).realize i (i ∘ Fin.elim0) ↔ ∃ a : R, φ.realize i (fun _ => a) := by
  change (∃ a : R, φ.realize i (Fin.snoc (i ∘ Fin.elim0) a)) ↔ _
  apply exists_congr
  intro a
  rw [Fin.snoc_zero]

private theorem realize_rootSign {A : Type u} {R : Type v}
    [Field A] [Field R] [LinearOrder R] (φ : Formula A 1) (q : A[X]) (s : Sign)
    (i : A →+* R) (x : R) :
    (Formula.conj φ (.atom s (polynomialTerm q))).realize i (fun _ => x) ↔
      φ.realize i (fun _ => x) ∧ s.holds (q.eval₂ i x) := by
  change (φ.realize i (fun _ => x) ∧ s.holds ((polynomialTerm q).eval i (fun _ => x))) ↔ _
  rw [eval_polynomialTerm i]

theorem transportRoot : TransportRoot.{u,v,w} := by
  intro A R S _ _ _ _ _ _ _ _ _ _ _ i j hi hj p hp k a ha
  have transfer (φ : Formula A 1) :
      (∃ x : R, φ.realize i (fun _ => x)) ↔ (∃ y : S, φ.realize j (fun _ => y)) :=
    (realize_closed_exists i φ).symm.trans
      ((JointGeometry.GEO13_QE.sharedParameterTransfer i j hi hj (Formula.ex φ) Fin.elim0).trans
        (realize_closed_exists j φ))
  let φ := orderedRootFormula p k
  have haφ : φ.realize i (fun _ => a) := (orderedRootFormula_correct i p hp k a).2 ha
  obtain ⟨b, hbφ⟩ := (transfer φ).1 ⟨a, haφ⟩
  have hb : IsRootAt j p k b := (orderedRootFormula_correct j p hp k b).1 hbφ
  refine ⟨b, hb, fun c hc => orderedRoot_unique j p hp k hc hb, ?_⟩
  intro q s
  let ψ := Formula.conj φ (.atom s (polynomialTerm q))
  constructor
  · intro hs
    obtain ⟨c, hc⟩ := (transfer ψ).1 ⟨a, (realize_rootSign φ q s i a).2 ⟨haφ, hs⟩⟩
    obtain ⟨hcφ, hcs⟩ := (realize_rootSign φ q s j c).1 hc
    have hcRoot := (orderedRootFormula_correct j p hp k c).1 hcφ
    rwa [orderedRoot_unique j p hp k hcRoot hb] at hcs
  · intro hs
    obtain ⟨c, hc⟩ := (transfer ψ).2 ⟨b, (realize_rootSign φ q s j b).2 ⟨hbφ, hs⟩⟩
    obtain ⟨hcφ, hcs⟩ := (realize_rootSign φ q s i c).1 hc
    have hcRoot := (orderedRootFormula_correct i p hp k c).1 hcφ
    rwa [orderedRoot_unique i p hp k hcRoot ha] at hcs

theorem extendRealClosures : ExtendRealClosures.{u,v,w} := by
  intro F R S _ _ _ _ _ _ _ _ _ _ _ hR hS E e he a
  have : IsRealClosed R := hR.1
  have : IsRealClosed S := hS.1
  have : IsStrictOrderedRing E := E.toSubfield.toIsStrictOrderedRing
  have haF : IsAlgebraic F a := hR.2.2.1 a
  have ha : IsIntegral E a := haF.isIntegral.tower_top
  let p := minpoly E a
  let g := AdjoinSimple.gen E a
  let k := (lowerRoots (algebraMap E R) p a).card
  have hp : p ≠ 0 := minpoly.ne_zero ha
  have haRoot : IsRootAt (algebraMap E R) p k a := ⟨minpoly.aeval E a, rfl⟩
  have hi : StrictMono (algebraMap E R) := fun _ _ h => h
  obtain ⟨b, hb, huniq, hsign⟩ := transportRoot (algebraMap E R) e.toRingHom hi he p hp k a haRoot
  let : Algebra E S := e.toRingHom.toAlgebra
  have hbAr : b ∈ p.aroots S := mem_aroots.mpr ⟨hp, hb.1⟩
  let f : E⟮a⟯ →ₐ[E] S := (algHomAdjoinIntegralEquiv E ha).symm ⟨b, hbAr⟩
  have hfGen : f g = b := algHomAdjoinIntegralEquiv_symm_apply_gen E ha ⟨b, hbAr⟩
  have hfEval (q : E[X]) : f (aeval g q) = q.eval₂ e.toRingHom b := by
    rw [← aeval_algHom_apply, hfGen, aeval_def]
    rfl
  have hfPos (x : E⟮a⟯) (hx : 0 < x) : 0 < f x := by
    obtain ⟨q, rfl⟩ := (adjoin.powerBasis ha).exists_eq_aeval' x
    change 0 < aeval g q at hx
    change (0 : R) < (aeval g q : R) at hx
    rw [AdjoinSimple.coe_aeval_gen_apply, aeval_def] at hx
    change 0 < f (aeval g q)
    rw [hfEval]
    exact (hsign q .positive).1 hx
  have : IsStrictOrderedRing E⟮a⟯ := (E⟮a⟯).toSubfield.toIsStrictOrderedRing
  have hfMono : StrictMono f := by
    intro x y hxy
    have h := hfPos (y - x) (sub_pos.mpr hxy)
    rwa [map_sub, sub_pos] at h
  refine ⟨b, f.toRingHom, haRoot, hb, huniq, hsign, hfMono, f.commutes, hfGen, ?_⟩
  intro q r
  change f (aeval g q / aeval g r) = _
  rw [map_div₀, hfEval, hfEval]

end JointGeometry.GEO13_RootTransport
