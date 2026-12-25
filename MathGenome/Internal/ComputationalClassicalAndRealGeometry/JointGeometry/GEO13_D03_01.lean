import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Formula
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Samples

namespace JointGeometry.BoundedCertificate

open OrderedRing
open _root_.Specs.JointGeometry.GEO02
open _root_.Specs.JointGeometry.GEO13_D03_Templates (HasBoundedCertificate)
open JointGeometry.Specs (RealAlgebraic)
open JointGeometry.Specs.CertificateSamples
open JointGeometry.Specs.CAD.Truth (realPoint)
open ExactSearch

open private transfer realPoint_append isolated_value from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Samples

def searchBoundedCertificate : SearchType := @ExactSearch.search

def checkBoundedCertificate : ExactSearch.CheckType := @ExactSearch.check

theorem uniformEncoding : UniformEncoding := test_correct
theorem uniformInputs : UniformInputs := layout_represents

private theorem branch_qf (L : Layout n ng nh nu nf p) (B : ℕ) (b : Exponents nh nu B) :
    (branch L B b).IsQF :=
  (Formula.isQF_replace _ _ _).mpr (matrix_isQF L b)

private theorem branch_iff {R : Type*} [Field R] [CharZero R] [LT R]
    (L : Layout n ng nh nu nf p) (B : ℕ) (b : Exponents nh nu B)
    (a : Fin p → R) (w : Fin (witnessCount n ng nh nf B) → R) :
    (branch L B b).interpret (Sum.elim (Rat.castHom R) a) w ↔
      (matrix L B b).realize (Rat.castHom R) (Fin.append a w) := by
  unfold branch Formula.realize
  rw [Formula.interpret_replace]
  have hcoords :
      (fun i => ((Fin.append (Term.const ∘ Sum.inr) Term.var) i).eval
        (Sum.elim (Rat.castHom R) a) w) = Fin.append a w := by
    funext i
    induction i using Fin.addCases <;>
      simp [Function.comp_def, Term.eval, Fin.append_left]
  rw [hcoords]
  rfl

private theorem branch_certificate {R : Type*} [Field R] [CharZero R] [LT R]
    (L : Layout n ng nh nu nf p) (B : ℕ) (b : Exponents nh nu B)
    (a : Fin p → R) (w : Fin (witnessCount n ng nh nf B) → R) :
    (branch L B b).interpret (Sum.elim (algebraMap ℚ R) a) w ↔
      (decode n ng nh nu nf B p b (Fin.append a w)).IsCertificate (L.system a) (RingHom.id R) := by
  change (branch L B b).interpret (Sum.elim (Rat.castHom R) a) w ↔ _
  exact (branch_iff L B b a w).trans (by
    simpa only [Fin.append_left] using matrix_correct L b (Fin.append a w))

private theorem test_branches {R : Type*} [Field R] [CharZero R] [LT R]
    (L : Layout n ng nh nu nf p) (B : ℕ) (a : Fin p → R) :
    (test L B).realize (Rat.castHom R) a ↔
      ∃ (b : Exponents nh nu B) (w : Fin (witnessCount n ng nh nf B) → R),
        (branch L B b).interpret (Sum.elim (algebraMap ℚ R) a) w := by
  rw [test_witnesses]
  constructor
  · rintro ⟨b, y, hy, hm⟩
    let w := fun i => y (Fin.natAdd p i)
    have hy' : Fin.append a w = y := by
      funext i
      induction i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using (hy i).symm
      | right i => simp [w]
    exact ⟨b, w, (branch_iff L B b a w).mpr (hy'.symm ▸ hm)⟩
  · rintro ⟨b, w, hw⟩
    exact ⟨b, Fin.append a w, fun i => Fin.append_left a w i, (branch_iff L B b a w).mp hw⟩

private theorem encodes_unique {p : ℕ} {c : Codes p} {a a' : Fin p → RealAlgebraic}
    (ha : Encodes c a) (ha' : Encodes c a') : a = a' := by
  funext i
  apply Subtype.ext
  exact ((isolated_value (c i) (a i) (ha i) (a' i)).mp
    ((isolated_value (c i) (a' i) (ha' i) (a' i)).mpr rfl)).symm

theorem checkBoundedCertificate_correct : CheckCorrect := by
  intro s hs n ng nh nu nf p B L c a ha o
  obtain ⟨b, w⟩ := o
  change JointGeometry.Specs.CertificateSamples.check s.backend c (branch L B b) w = true ↔ _
  rw [JointGeometry.CertificateSamples.checkExact s.backend hs c (branch L B b) w (branch_qf L B b)]
  constructor
  · rintro ⟨a', x, ha', hx, h⟩
    obtain rfl := encodes_unique ha ha'
    exact ⟨x, hx, (branch_certificate L B b a x).mp h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨a, x, ha, hx, (branch_certificate L B b a x).mpr h⟩

theorem searchBoundedCertificate_correct : SearchCorrect := by
  intro s ⟨⟨hs⟩, hr⟩ n ng nh nu nf p B L c a ha
  let runBranch := fun b : Exponents nh nu B => solveUsing s.backend s.run c (branch L B b)
  have exactBranch (b : Exponents nh nu B) :=
    JointGeometry.CertificateSamples.solveExact s.backend hs s.run hr c (branch L B b)
      a ha (branch_qf L B b)
  have hsome : (ExactSearch.search s L B c).isSome = true ↔
      ∃ b : Exponents nh nu B, (runBranch b).isSome = true := by
    simp [ExactSearch.search, runBranch, List.findSome?_isSome_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsome, ← test_correct, test_branches]
    exact exists_congr fun b => (exactBranch b).1
  · rw [hsome, ← test_correct, test_branches]
    exact exists_congr fun b => (exactBranch b).2.1
  · rintro ⟨b, w⟩ hout
    obtain ⟨b', _, hb'⟩ := List.exists_of_findSome?_eq_some hout
    have hrun : runBranch b = some w := by
      change (runBranch b').map (fun w' => (b', w')) = some (b, w) at hb'
      cases h : runBranch b' with
      | none => simp [h] at hb'
      | some w' =>
        simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
        rcases hb' with ⟨rfl, rfl⟩
        exact h
    obtain ⟨hc, x, hx, h⟩ := (exactBranch b).2.2 w hrun
    have hmatrix := (branch_iff L B b a x).mp h
    have hreal := (transfer (matrix L B b) (Fin.append a x)).mp hmatrix
    rw [realPoint_append] at hreal
    have hcert := (branch_certificate L B b _ _).mp
      ((branch_iff L B b (realPoint a) (realPoint x)).mpr hreal)
    exact ⟨hc, x, hx, (branch_certificate L B b a x).mp h, decoded_bound b _,
      hcert, certificate_sound _ _ hcert⟩

theorem effectiveBoundedCertificateSearch : EffectiveSearch := by
  obtain ⟨C⟩ := JointGeometry.GEO02_C05_06_Compare.rationalContextExists
  let s := JointGeometry.CertificateSamples.concreteSolver C
  have hs : s.Exact := JointGeometry.CertificateSamples.concreteSolver_exact C
  exact ⟨s, hs, searchBoundedCertificate_correct s hs⟩

private theorem map_inputTerms (a : Fin p → RealAlgebraic)
    (l : List ((Fin n → ℕ) × Fin p)) :
    MvPolynomial.map (algebraMap RealAlgebraic ℝ)
      ((inputTerms 0 l).polynomial (Rat.castHom RealAlgebraic) a) =
      (inputTerms 0 l).polynomial (Rat.castHom ℝ) (realPoint a) := by
  induction l with
  | nil => simp [inputTerms, Sparse.polynomial]
  | cons ei l ih =>
    obtain ⟨e, i⟩ := ei
    simp only [inputTerms, Sparse.polynomial, List.map_cons, List.sum_cons, Term.eval,
      map_add, MvPolynomial.map_monomial] at ih ⊢
    rw [ih]
    rfl

theorem algebraicInputs : AlgebraicInputs := by
  intro n ng nh nu nf S
  obtain ⟨p, L, a, rfl⟩ := layout_represents S
  obtain ⟨c, hc⟩ := JointGeometry.CertificateSamples.encodeAll a
  refine ⟨p, L, c, a, hc, rfl, ?_⟩
  cases L
  simp only [Layout.system, SignSystem.map, SignSystem.mk.injEq]
  exact ⟨funext fun i => (map_inputTerms a _).symm,
    funext fun i => (map_inputTerms a _).symm,
    funext fun i => (map_inputTerms a _).symm,
    funext fun i => (map_inputTerms a _).symm⟩

end JointGeometry.BoundedCertificate
