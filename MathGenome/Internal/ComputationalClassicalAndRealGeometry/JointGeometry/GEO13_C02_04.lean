import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ClosureExists
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ResidueOrders
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealInstance
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.List.OfFn

namespace JointGeometry.GEO13_C02_04

open JointGeometry.OrderedRing
open JointGeometry.GEO13
open Specs.JointGeometry.GEO13_C02_04

open private quantifyBlock realize_quantifyBlock conjoin realize_conjoin
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE

universe u v

private def existentialSentence {A : Type*} {n : ℕ} (φ : Formula A n) : Formula A 0 :=
  quantifyBlock n (φ.rename (Fin.cast (Nat.zero_add n).symm))

private theorem realize_existentialSentence {A K : Type*} [CommRing A]
    [Field K] [LinearOrder K] {n : ℕ} (φ : Formula A n) (e : A →+* K) :
    (existentialSentence φ).realize e Fin.elim0 ↔ ∃ y : Fin n → K, φ.realize e y := by
  rw [existentialSentence, realize_quantifyBlock]
  refine exists_congr fun y => (Formula.realize_rename φ _ e _).trans ?_
  rw [Fin.append_left_nil _ _ rfl]
  have h : (y ∘ Fin.cast (Nat.zero_add n)) ∘ Fin.cast (Nat.zero_add n).symm = y := by
    funext i
    simp
  rw [h]

theorem orderedExtensionDescent : OrderedExtensionDescent.{u,v} := by
  intro R F _ _ _ _ _ _ _ e he n φ hφ
  rintro ⟨y, hy⟩
  obtain ⟨K, fieldK, orderK, orderedK, algebraFK, hK⟩ := exists_realClosure F
  let : Field K := fieldK
  let : LinearOrder K := orderK
  let : IsStrictOrderedRing K := orderedK
  let : Algebra F K := algebraFK
  let : IsRealClosed K := hK.1
  let j : F →+* K := algebraMap F K
  have hj : StrictMono j := hK.2.1
  have hsent : (existentialSentence φ).realize (j.comp e) Fin.elim0 :=
    (realize_existentialSentence φ _).2
      ⟨j ∘ y, (GEO13_QE.qf_realize_map j e hj φ hφ y).1 hy⟩
  have htransfer := GEO13_QE.elementary (j.comp e) (hj.comp he)
    (RingHom.id R) (existentialSentence φ) Fin.elim0
  have hempty : (j.comp e) ∘ (Fin.elim0 : Fin 0 → R) = (Fin.elim0 : Fin 0 → K) :=
    funext fun i => i.elim0
  rw [RingHom.comp_id, hempty] at htransfer
  exact (realize_existentialSentence φ _).1 (htransfer.2 hsent)

private def comparisonFormula {A : Type*} {n : ℕ} (t : Term A n) :
    Comparison → Formula A n
  | .lt => .atom .negative t
  | .le => .neg (.atom .positive t)
  | .eq => .atom .zero t
  | .ge => .neg (.atom .negative t)
  | .gt => .atom .positive t

private theorem realize_comparisonFormula {A K : Type*} [CommRing A] [CommRing K]
    [LinearOrder K] {n : ℕ} (t : Term A n) (s : Comparison) (e : A →+* K)
    (x : Fin n → K) :
    (comparisonFormula t s).realize e x ↔ s.holds (MvPolynomial.eval₂ e x t.toPolynomial) := by
  rw [Term.eval_toPolynomial]
  cases s <;>
    simp [comparisonFormula, Formula.realize, Formula.interpret, Comparison.holds, Sign.holds]

private theorem comparisonFormula_isQF {A : Type*} {n : ℕ}
    (t : Term A n) (s : Comparison) : (comparisonFormula t s).IsQF := by
  cases s <;> rfl

private theorem conjoin_isQF {A : Type*} [CommRing A] {n : ℕ} (l : List (Formula A n))
    (h : ∀ p ∈ l, Formula.IsQF p) : (conjoin l).IsQF := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (p.isQF && (conjoin l).isQF) = true
    exact Bool.and_eq_true_iff.mpr
      ⟨h p (List.mem_cons_self ..), ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

private theorem holdsAtCone_pullback {A K : Type*} [CommRing A] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (f : A →+* K) (s : Comparison) (p : A) :
    s.holdsAtCone (nonnegativePullback f) p ↔ s.holds (f p) := by
  cases s <;>
    simp only [Comparison.holdsAtCone, Comparison.holds, Specs.JointGeometry.GEO13.nonnegativePullback,
      Specs.JointGeometry.GEO13.coneSupport, Set.mem_ofPred_eq, map_neg, neg_nonneg, not_le]
  · exact and_iff_right_of_imp le_of_lt
  · exact ⟨fun h => le_antisymm h.2 h.1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
  · exact and_iff_right_of_imp le_of_lt

theorem primeConeSigns : PrimeConeSigns.{u} := by
  classical
  intro R _ _ _ _ n k P hP p s hs
  obtain ⟨o, _, ho⟩ := residuePullback_bijOn.surjOn (show P ∈ {P | IsPrimeCone P} from hP)
  let := o.isPrime
  let K := FractionRing (MvPolynomial (Fin n) R ⧸ o.ideal)
  let : LinearOrder K := o.order
  let : IsStrictOrderedRing K := o.ordered
  let f : MvPolynomial (Fin n) R →+* K := residueEvaluation o.ideal
  let e : R →+* K := f.comp MvPolynomial.C
  let y : Fin n → K := fun i => f (MvPolynomial.X i)
  have he : StrictMono e := strictMono_ringHom_of_isRealClosed e
  have hf : MvPolynomial.eval₂Hom e y = f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact MvPolynomial.eval₂Hom_C e y a
    · intro i
      exact MvPolynomial.eval₂Hom_X' e y i
  choose t ht using fun i => Term.toPolynomial_surjective (p i)
  let tests (i : Fin k) := comparisonFormula (t i) (s i)
  let φ := conjoin (List.ofFn tests)
  have hφ : φ.IsQF := by
    apply conjoin_isQF
    rintro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact comparisonFormula_isQF (t i) (s i)
  have hy : φ.realize e y := by
    apply (realize_conjoin _ e y).2
    rw [List.forall_mem_ofFn_iff]
    intro i
    apply (realize_comparisonFormula (t i) (s i) e y).2
    rw [ht i]
    change (s i).holds (MvPolynomial.eval₂Hom e y (p i))
    rw [hf]
    apply (holdsAtCone_pullback f (s i) (p i)).1
    change (s i).holdsAtCone (residuePullback o) (p i)
    rw [ho]
    exact hs i
  obtain ⟨x, hx⟩ := orderedExtensionDescent e he φ hφ ⟨y, hy⟩
  have htests := (realize_conjoin _ _ x).1 hx
  rw [List.forall_mem_ofFn_iff] at htests
  refine ⟨x, fun i => ?_⟩
  have hi := (realize_comparisonFormula (t i) (s i) (RingHom.id R) x).1 (htests i)
  simpa only [MvPolynomial.eval₂_id, ht i] using hi

end JointGeometry.GEO13_C02_04
