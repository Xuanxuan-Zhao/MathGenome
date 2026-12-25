import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Hilbert17
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BoxIdentity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ClosureExists
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.LinearCombination

namespace JointGeometry.GEO13_Hilbert17

open JointGeometry.GEO13 JointGeometry.OrderedRing MvPolynomial

noncomputable section

private abbrev Pol (F : Type*) [CommRing F] (n : ℕ) := MvPolynomial (Fin n) F
private abbrev Rat (F : Type*) [Field F] (n : ℕ) := FractionRing (Pol F n)

/-- Clear the common denominator and use density to include its zeros. -/
private theorem nonneg_of_weighted {F R : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (i : F →+* R) (hi : StrictMono i) {n : ℕ} (f : Pol F n)
    (hf : algebraMap (Pol F n) (Rat F n) f ∈ weightedSquares F (Rat F n)) :
    ∀ x : Fin n → R, 0 ≤ eval₂ i x f := by
  classical
  obtain ⟨m, c, z, hc, hz⟩ := hf
  let j := algebraMap (Pol F n) (Rat F n)
  change j f = ∑ k, algebraMap F (Rat F n) (c k) * z k ^ 2 at hz
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Pol F n)) z
  choose p hp using hd
  have hp' (k : Fin m) : j (p k) = j d.val * z k := by
    simpa only [Algebra.smul_def] using hp k
  have hC (a : F) : j (C a) = algebraMap F (Rat F n) a := by
    simpa only [C_eq_algebraMap] using
      (IsScalarTower.algebraMap_apply F (Pol F n) (Rat F n) a).symm
  have hpoly : d.val ^ 2 * f = ∑ k, C (c k) * p k ^ 2 := by
    apply IsFractionRing.injective (Pol F n) (Rat F n)
    change j _ = j _
    simp only [map_sum, map_mul, map_pow, hC, hp']
    rw [hz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  let : TopologicalSpace R := Preorder.topology R
  let : OrderTopology R := ⟨rfl⟩
  have hdmap : MvPolynomial.map i d.val ≠ 0 :=
    fun h => (mem_nonZeroDivisors_iff_ne_zero.mp d.prop)
      (MvPolynomial.map_injective i i.injective (h.trans (map_zero _).symm))
  have hclosed : IsClosed {x : Fin n → R | 0 ≤ eval₂ i x f} := by
    apply isClosed_le continuous_const
    simpa only [eval₂_eq_eval_map] using (MvPolynomial.continuous_eval (MvPolynomial.map i f))
  have hsub : {x : Fin n → R | eval x (MvPolynomial.map i d.val) ≠ 0} ⊆
      {x | 0 ≤ eval₂ i x f} := by
    intro x hx
    change 0 ≤ eval₂ i x f
    have he := congrArg (eval₂Hom i x) hpoly
    simp only [map_mul, map_pow, map_sum, eval₂Hom_C, coe_eval₂Hom] at he
    have hsum : 0 ≤ ∑ k, i (c k) * eval₂ i x (p k) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by simpa using hi.monotone (hc k)) (sq_nonneg _)
    have hdpos : 0 < eval₂ i x d.val ^ 2 := by
      apply sq_pos_of_ne_zero
      simpa only [eval₂_eq_eval_map, Set.mem_ofPred_eq] using hx
    exact nonneg_of_mul_nonneg_right (he.symm ▸ hsum) hdpos
  intro x
  exact closure_minimal hsub hclosed
    (JointGeometry.GEO13_BoxIdentity.dense_nonvanishing _ hdmap x)

/-- Adjoining the negative of an element outside a proper preordering of a field
preserves properness. -/
private theorem exists_order_neg {F E : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Field E] [Algebra F E]
    (hT : IsProperPreordering (weightedSquares F E)) {f : E}
    (hf : f ∉ weightedSquares F E) :
    ∃ o : LinearOrder E, letI : LinearOrder E := o
      ∃ _ : IsStrictOrderedRing E, StrictMono (algebraMap F E) ∧ f < 0 := by
  let T := weightedSquares F E
  let P : Set E := {x | ∃ a ∈ T, ∃ b ∈ T, x = a - f * b}
  have hzero : (0 : E) ∈ T := by simpa using hT.1.1 (0 : E)
  have hone : (1 : E) ∈ T := by simpa using hT.1.1 (1 : E)
  have hsub : T ⊆ P := fun x hx => ⟨x, hx, 0, hzero, by simp⟩
  have hneg : -f ∈ P := ⟨0, hzero, 1, hone, by simp⟩
  have hP : IsProperPreordering P := by
    refine ⟨⟨fun x => hsub (hT.1.1 x), ?_, ?_⟩, ?_⟩
    · rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
      exact ⟨a+c, hT.1.2.1 ha hc, b+d, hT.1.2.1 hb hd, by ring⟩
    · rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
      refine ⟨a*c + f^2*(b*d), hT.1.2.1 (hT.1.2.2 ha hc)
        (hT.1.2.2 (hT.1.1 f) (hT.1.2.2 hb hd)), a*d+b*c,
        hT.1.2.1 (hT.1.2.2 ha hd) (hT.1.2.2 hb hc), by ring⟩
    · rintro ⟨a, ha, b, hb, he⟩
      have hb0 : b ≠ 0 := by
        intro h
        have haeq : -1 = a := by simpa [h] using he
        exact hT.2 (haeq.symm ▸ ha)
      have hbinv : b⁻¹ ∈ T := by
        have h : b * (b⁻¹)^2 = b⁻¹ := by field_simp
        rw [← h]
        exact hT.1.2.2 hb (hT.1.1 b⁻¹)
      have h : f = (1 + a) * b⁻¹ := by
        apply (eq_mul_inv_iff_mul_eq₀ hb0).2
        linear_combination he
      apply hf
      rw [h]
      exact hT.1.2.2 (hT.1.2.1 hone ha) hbinv
  obtain ⟨Q, hPQ, hQ⟩ := exists_maximal_properPreordering hP
  obtain ⟨o, ho, hQcone⟩ := maximal_properPreordering_fieldOrder hQ
  let : LinearOrder E := o
  let : IsStrictOrderedRing E := ho
  have hscalar (a : F) (ha : 0 ≤ a) : 0 ≤ algebraMap F E a :=
    (hQcone _).2 (hPQ (hsub ((weightedSquares_isLeast F E).1.2 ⟨a, ha, rfl⟩)))
  have hmono : Monotone (algebraMap F E) := fun a b hab => by
    rw [← sub_nonneg, ← map_sub]
    exact hscalar _ (sub_nonneg.mpr hab)
  have hf0 : f ≠ 0 := fun h => hf (h ▸ hzero)
  exact ⟨o, ho, hmono.strictMono_of_injective (algebraMap F E).injective,
    lt_of_le_of_ne (nonpos_of_neg_nonneg ((hQcone _).2 (hPQ hneg))) hf0⟩

private def closeAll {F : Type*} : {n : ℕ} → Formula F n → Formula F 0
  | 0, φ => φ
  | _ + 1, φ => closeAll (.all φ)

private theorem realize_closeAll {F S : Type*} [CommRing F] [Ring S] [LT S]
    (i : F →+* S) {n : ℕ} (φ : Formula F n) (x : Fin 0 → S) :
    (closeAll φ).realize i x ↔ ∀ y : Fin n → S, φ.realize i y := by
  induction n with
  | zero =>
    change φ.realize i x ↔ _
    exact ⟨fun h y => (Subsingleton.elim x y) ▸ h, fun h => h x⟩
  | succ n ih =>
    rw [closeAll, ih]
    change (∀ (y : Fin n → S) (t : S), φ.realize i (Fin.snoc y t)) ↔ _
    constructor
    · intro h y
      simpa only [Fin.snoc_init_self] using h (Fin.init y) (y (Fin.last n))
    · exact fun h y t => h (Fin.snoc y t)

private theorem realize_nonnegativeSentence {F S : Type*} [CommRing F] [CommRing S]
    [LinearOrder S] (i : F →+* S) {n : ℕ} (p : Term F n) (x : Fin 0 → S) :
    (closeAll (.neg (.atom .negative p))).realize i x ↔
      ∀ y : Fin n → S, 0 ≤ eval₂ i y p.toPolynomial := by
  rw [realize_closeAll]
  change (∀ y : Fin n → S, ¬ p.eval i y < 0) ↔ _
  apply forall_congr'
  intro y
  rw [Term.eval_toPolynomial i y p, not_lt]

theorem hilbert17 : Specs.JointGeometry.GEO13_Hilbert17.Hilbert17 := by
  intro F R _ _ _ _ _ _ _ hR n f
  constructor
  · intro hf
    by_contra hmissing
    let E := Rat F n
    let j := algebraMap (Pol F n) E
    have hT : IsProperPreordering (weightedSquares F E) := by
      refine ⟨(weightedSquares_isLeast F E).1.1, ?_⟩
      intro hbad
      have hc := nonneg_of_weighted (algebraMap F R) hR.2.1 (-1 : Pol F n)
        (by simpa only [map_neg, map_one] using hbad)
      have h := hc (0 : Fin n → R)
      exact (not_le_of_gt (neg_lt_zero.mpr zero_lt_one)) (by simpa only [eval₂_neg, eval₂_one] using h)
    obtain ⟨o, ho, hbase, hnegative⟩ := exists_order_neg hT hmissing
    let : LinearOrder E := o
    let : IsStrictOrderedRing E := ho
    obtain ⟨S, sField, sOrder, sStrict, sAlg, hS⟩ := exists_realClosure E
    let : Field S := sField
    let : LinearOrder S := sOrder
    let : IsStrictOrderedRing S := sStrict
    let : Algebra E S := sAlg
    let : IsRealClosed R := hR.1
    let : IsRealClosed S := hS.1
    let b := algebraMap E S
    let i := b.comp (algebraMap F E)
    have hi : StrictMono i := hS.2.1.comp hbase
    have htransfer : ∀ y : Fin n → S, 0 ≤ eval₂ i y f := by
      obtain ⟨p, rfl⟩ := Term.toPolynomial_surjective f
      let φ := closeAll (.neg (.atom .negative p))
      let x : Fin 0 → F := Fin.elim0
      have h := JointGeometry.GEO13_QE.sharedParameterTransfer
        (algebraMap F R) i hR.2.1 hi φ x
      exact (realize_nonnegativeSentence i p (i ∘ x)).mp
        (h.mp ((realize_nonnegativeSentence (algebraMap F R) p _).mpr hf))
    have hs := htransfer ((b.comp j) ∘ X)
    have hmap : (b.comp j).comp (C : F →+* Pol F n) = i := by
      ext a
      change b (j (C a)) = b (algebraMap F E a)
      rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply F (Pol F n) E]
    rw [← hmap, ← eval₂_comp_left, eval₂_eta] at hs
    have hbneg : b (j f) < b 0 := hS.2.1 hnegative
    exact (not_lt_of_ge hs) (by simpa only [RingHom.comp_apply, map_zero] using hbneg)
  · exact nonneg_of_weighted (algebraMap F R) hR.2.1 f

end

end JointGeometry.GEO13_Hilbert17
