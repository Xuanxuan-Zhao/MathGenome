import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Mixed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C02_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Generated
import Batteries.Tactic.OpenPrivate

/-! The mixed infeasibility criterion of GEO13-C03-03. -/

namespace JointGeometry.GEO13

open JointGeometry.OrderedRing
open private conjoin realize_conjoin from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE
open private conjoin_isQF from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C02_04

universe u v

private theorem compatible_evaluation_iff
    {A K : Type*} [CommRing A] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k l m : ℕ} (w : Fin k → A) (z : Fin l → A) (v : Fin m → A) (f : A →+* K) :
    ((∀ t ∈ generatedPreordering w, 0 ≤ f t) ∧
      (∀ i ∈ Ideal.span (Set.range v), f i = 0) ∧
      (∀ s ∈ Submonoid.closure (Set.range z), f s ≠ 0)) ↔
    (∀ j, 0 ≤ f (w j)) ∧ (∀ j, f (z j) ≠ 0) ∧ (∀ j, f (v j) = 0) := by
  have hw := generatedPreordering_isLeast (g := w)
  constructor
  · rintro ⟨hnonneg, hzero, hne⟩
    exact ⟨fun j => hnonneg _ (hw.1.2 ⟨j, rfl⟩),
      fun j => hne _ (Submonoid.subset_closure ⟨j, rfl⟩),
      fun j => hzero _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  · rintro ⟨hnonneg, hne, hzero⟩
    refine ⟨?_, ?_, ?_⟩
    · let P : Set A := {a | 0 ≤ f a}
      have hP : IsPreordering P := by
        refine ⟨fun a => ?_, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_⟩
        · change 0 ≤ f (a ^ 2)
          rw [map_pow]
          exact sq_nonneg _
        · change 0 ≤ f (a + b)
          rw [map_add]
          exact add_nonneg ha hb
        · change 0 ≤ f (a * b)
          rw [map_mul]
          exact mul_nonneg ha hb
      have hgen : Set.range w ⊆ P := by
        rintro _ ⟨j, rfl⟩
        exact hnonneg j
      exact fun t ht => hw.2 (show P ∈ _ from ⟨hP, hgen⟩) ht
    · intro i hi
      apply RingHom.mem_ker.mp
      refine Ideal.span_le.mpr ?_ hi
      rintro _ ⟨j, rfl⟩
      exact RingHom.mem_ker.mpr (hzero j)
    · intro s hs
      induction hs using Submonoid.closure_induction with
      | mem _ ha =>
        obtain ⟨j, rfl⟩ := ha
        exact hne j
      | one => rw [map_one]; exact one_ne_zero
      | mul a b _ _ ha hb => rw [map_mul]; exact mul_ne_zero ha hb

private noncomputable def polynomialTerm {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) : Term R n :=
  Classical.choose (Term.toPolynomial_surjective p)

private theorem eval_polynomialTerm {R K : Type*} [CommRing R] [CommRing K]
    {n : ℕ} (p : MvPolynomial (Fin n) R) (e : R →+* K) (x : Fin n → K) :
    (polynomialTerm p).eval e x = MvPolynomial.eval₂ e x p := by
  rw [← Term.eval_toPolynomial]
  exact congrArg (MvPolynomial.eval₂ e x) (Classical.choose_spec (Term.toPolynomial_surjective p))

private theorem realize_conjoin_ofFn {R K : Type*} [CommRing R] [Field K] [LinearOrder K]
    {n k : ℕ} (tests : Fin k → Formula R n) (e : R →+* K) (x : Fin n → K) :
    (conjoin (List.ofFn tests)).realize e x ↔ ∀ j, (tests j).realize e x := by
  rw [realize_conjoin, List.forall_mem_ofFn_iff]

private noncomputable def mixedFormula {R : Type*} [CommRing R] {n k l m : ℕ}
    (w : Fin k → MvPolynomial (Fin n) R) (z : Fin l → MvPolynomial (Fin n) R)
    (v : Fin m → MvPolynomial (Fin n) R) : Formula R n :=
  .conj (conjoin (List.ofFn fun j => .neg (.atom .negative (polynomialTerm (w j)))))
    (.conj (conjoin (List.ofFn fun j => .neg (.atom .zero (polynomialTerm (z j)))))
      (conjoin (List.ofFn fun j => .atom .zero (polynomialTerm (v j)))))

private theorem mixedFormula_isQF {R : Type*} [CommRing R] {n k l m : ℕ}
    (w : Fin k → MvPolynomial (Fin n) R) (z : Fin l → MvPolynomial (Fin n) R)
    (v : Fin m → MvPolynomial (Fin n) R) : (mixedFormula w z v).IsQF := by
  have hqf {s : ℕ} (tests : Fin s → Formula R n) (h : ∀ j, (tests j).IsQF) :
      (conjoin (List.ofFn tests)).IsQF := by
    apply conjoin_isQF
    rwa [List.forall_mem_ofFn_iff]
  unfold mixedFormula
  simp only [Formula.IsQF, Formula.isQF, Bool.and_eq_true]
  exact ⟨hqf _ (fun _ => rfl), hqf _ (fun _ => rfl), hqf _ (fun _ => rfl)⟩

private theorem realize_mixedFormula {R K : Type*} [CommRing R] [Field K] [LinearOrder K]
    {n k l m : ℕ} (w : Fin k → MvPolynomial (Fin n) R)
    (z : Fin l → MvPolynomial (Fin n) R) (v : Fin m → MvPolynomial (Fin n) R)
    (e : R →+* K) (x : Fin n → K) :
    (mixedFormula w z v).realize e x ↔ (∀ j, 0 ≤ MvPolynomial.eval₂ e x (w j)) ∧
      (∀ j, MvPolynomial.eval₂ e x (z j) ≠ 0) ∧
      (∀ j, MvPolynomial.eval₂ e x (v j) = 0) := by
  have hconj (p q : Formula R n) :
      (p.conj q).realize e x ↔ p.realize e x ∧ q.realize e x := Iff.rfl
  simp only [mixedFormula, hconj, realize_conjoin_ofFn]
  simp [Formula.realize, Formula.interpret, Sign.holds, eval_polynomialTerm, not_lt]

private theorem descend_mixed_conditions {R : Type u} {K : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n k l m : ℕ} (w : Fin k → MvPolynomial (Fin n) R)
    (z : Fin l → MvPolynomial (Fin n) R) (v : Fin m → MvPolynomial (Fin n) R)
    (e : R →+* K) (y : Fin n → K)
    (hw : ∀ j, 0 ≤ MvPolynomial.eval₂ e y (w j))
    (hz : ∀ j, MvPolynomial.eval₂ e y (z j) ≠ 0)
    (hv : ∀ j, MvPolynomial.eval₂ e y (v j) = 0) :
    ∃ x : Fin n → R, (∀ j, 0 ≤ MvPolynomial.eval x (w j)) ∧
      (∀ j, MvPolynomial.eval x (z j) ≠ 0) ∧ (∀ j, MvPolynomial.eval x (v j) = 0) := by
  obtain ⟨x, hx⟩ := GEO13_C02_04.orderedExtensionDescent e
    (strictMono_ringHom_of_isRealClosed e) (mixedFormula w z v) (mixedFormula_isQF w z v)
    ⟨y, (realize_mixedFormula w z v e y).2 ⟨hw, hz, hv⟩⟩
  exact ⟨x, by simpa only [MvPolynomial.eval₂_id] using (realize_mixedFormula w z v _ x).1 hx⟩

private theorem forall_append {A : Type*} {k l : ℕ}
    (p : Fin k → A) (q : Fin l → A) (P : A → Prop) :
    (∀ j, P (Fin.append p q j)) ↔ (∀ j, P (p j)) ∧ (∀ j, P (q j)) := by
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]

theorem mixed_infeasible_iff_certificate :
    Specs.JointGeometry.GEO13.MixedInfeasibleIffCertificate.{u} := by
  classical
  intro R _ _ _ _ n a b c d g h u v
  let w := Fin.append g h
  let z := Fin.append h u
  let T := generatedPreordering w
  let I := Ideal.span (Set.range v)
  let S := Submonoid.closure (Set.range z)
  have hT : IsPreordering T := (generatedPreordering_isLeast (g := w)).1.1
  have hcert := exists_orderedField_evaluation_iff_no_certificate T I S hT
  constructor
  · intro hno
    by_contra hcertificate
    obtain ⟨K, _, _, _, f, hcompat⟩ := hcert.mpr hcertificate
    obtain ⟨hw, hz, hv⟩ := (compatible_evaluation_iff w z v f).mp hcompat
    let e : R →+* K := f.comp MvPolynomial.C
    let y : Fin n → K := fun j => f (MvPolynomial.X j)
    have hf : MvPolynomial.eval₂Hom e y = f := by
      apply MvPolynomial.ringHom_ext
      · intro r
        exact MvPolynomial.eval₂Hom_C e y r
      · intro j
        exact MvPolynomial.eval₂Hom_X' e y j
    rw [← hf] at hw hz hv
    obtain ⟨x, hxw, hxz, hxv⟩ := descend_mixed_conditions w z v e y hw hz hv
    obtain ⟨hxg, hxh⟩ := (forall_append g h (fun p => 0 ≤ MvPolynomial.eval x p)).mp hxw
    obtain ⟨hxhnz, hxu⟩ := (forall_append h u (fun p => MvPolynomial.eval x p ≠ 0)).mp hxz
    exact hno ⟨x, hxg, fun j => lt_of_le_of_ne (hxh j) (hxhnz j).symm, hxu, hxv⟩
  · rintro hcertificate ⟨x, hxg, hxh, hxu, hxv⟩
    apply hcert.mp _ hcertificate
    refine ⟨R, inferInstance, inferInstance, inferInstance, MvPolynomial.eval x,
      (compatible_evaluation_iff w z v (MvPolynomial.eval x)).mpr ?_⟩
    exact ⟨(forall_append g h (fun p => 0 ≤ MvPolynomial.eval x p)).mpr ⟨hxg, fun j => (hxh j).le⟩,
      (forall_append h u (fun p => MvPolynomial.eval x p ≠ 0)).mpr ⟨fun j => (hxh j).ne', hxu⟩, hxv⟩

end JointGeometry.GEO13
