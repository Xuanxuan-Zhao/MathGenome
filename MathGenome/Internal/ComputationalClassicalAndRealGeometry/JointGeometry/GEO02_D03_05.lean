import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_05_Test
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_02

namespace JointGeometry.GEO02_D03_05

open _root_.Specs.JointGeometry.GEO02
open _root_.Specs.JointGeometry.GEO02_C06_10
open _root_.Specs.JointGeometry.GEO02_D03_05
open BoundedCertificate (InputDegreeLE InputIndex uniformCertificateBounds uniformCertificateBounds_correct)
open MvPolynomial
open JointGeometry.Specs (RealAlgebraic)
open BoundedCertificateSearch.Specs (CompleteAt)
open scoped BigOperators

private theorem polynomialCode_degree {n : ℕ} (p : PolynomialCode ℚ n) :
    (p.denote some).totalDegree ≤ (p.map fun (e, _) => ∑ j : Fin n, e j).foldr max 0 := by
  induction p with
  | nil => simp [PolynomialCode.denote]
  | cons t p ih =>
    obtain ⟨e, a⟩ := t
    simp only [PolynomialCode.denote, List.map_cons, Option.getD_some, List.sum_cons,
      List.foldr_cons] at ih ⊢
    refine (totalDegree_add _ _).trans (max_le_max ?_ ih)
    refine (totalDegree_monomial_le _ _).trans ?_
    simp [Exponent.toFinsupp, Finsupp.sum_fintype]

theorem inputDegreeBound_correct : InputDegreeBoundCorrect := by
  intro n ng nh nu nf s
  let polys : InputIndex ng nh nu nf → PolynomialCode ℚ n :=
    Sum.elim s.weak (Sum.elim s.strict (Sum.elim s.nonzero s.equalities))
  have h (i : InputIndex ng nh nu nf) :
      ((polys i).denote some).totalDegree ≤ inputDegreeBound s :=
    (polynomialCode_degree _).trans <|
      Finset.le_sup (f := fun j =>
        ((polys j).map fun (e, _) => ∑ k : Fin n, e k).foldr max 0) (Finset.mem_univ i)
  exact ⟨fun i => h (.inl i), fun j => h (.inr (.inl j)),
    fun k => h (.inr (.inr (.inl k))), fun l => h (.inr (.inr (.inr l)))⟩

/-- Compute the displayed-term bound from the uniform all-RCF search. -/
def uniformTermBound : UniformBound :=
  fun n ng nh nu nf d => (uniformCertificateBounds n ng nh nu nf d).2

theorem uniformTermBound_correct : UniformBoundCorrect uniformTermBound := by
  intro n ng nh nu nf S d hd hn
  let φ := Rat.castHom RealAlgebraic
  have he : (algebraMap RealAlgebraic ℝ).comp φ = Rat.castHom ℝ :=
    RingHom.ext fun q => map_ratCast (algebraMap RealAlgebraic ℝ) q
  have hm (p : MvPolynomial (Fin n) ℚ) : (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree :=
    Finset.sup_mono (support_map_subset φ p)
  have hd' : InputDegreeLE (S.map φ) d :=
    ⟨fun i => (hm _).trans (hd.1 i), fun j => (hm _).trans (hd.2.1 j),
      fun k => (hm _).trans (hd.2.2.1 k), fun l => (hm _).trans (hd.2.2.2 l)⟩
  have hn' : ¬ (S.map φ).Feasible (RingHom.id RealAlgebraic) := by
    intro h
    have hr := (GEO02_D03_A01.realAlgebraicFeasibilityTransfer (S.map φ)).mp h
    apply hn
    simpa only [SignSystem.Feasible, SignSystem.IsSolution, SignSystem.map, eval₂_map, he] using hr
  obtain ⟨c, hc, _, hdegree, _⟩ :=
    (uniformCertificateBounds_correct.{0} n ng nh nu nf d).2.2 (S.map φ) hd' hn'
  have hid : (S.map φ).map (RingHom.id RealAlgebraic) = S.map φ := by
    cases S
    simp only [SignSystem.map, MvPolynomial.map_id]
  exact ⟨c, by simpa only [SignCertificateData.IsCertificate, hid] using hc,
    by simpa only [SignCertificateData.TermDegreesLE, hid, uniformTermBound,
      uniformCertificateBounds] using hdegree⟩

theorem uniformSearch_correct : UniformSearchComposition := by
  intro bound search hb hs n ng nh nu nf s
  let B := bound n ng nh nu nf (inputDegreeBound s)
  have h : CompleteAt s B := hb s.denote _ (inputDegreeBound_correct s)
  exact ⟨(hs s B).2.2.2 h, (hs s B).2.1⟩

theorem effectiveCertificateSearch : EffectiveCertificateSearch := by
  refine ⟨uniformTermBound, uniformTermBound_correct, CertificateSamples.effectiveSamples, ?_⟩
  intro solver hs
  have h : BoundedCertificateSearch.Specs.SearchExact (BoundedCertificateSearch.searchUsing solver) :=
    BoundedCertificateSearch.effectiveWithSolver solver hs
  exact ⟨h, uniformSearch_correct uniformTermBound (BoundedCertificateSearch.searchUsing solver)
    uniformTermBound_correct h⟩

end JointGeometry.GEO02_D03_05
