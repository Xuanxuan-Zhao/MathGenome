import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_AlgebraicRCF
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_02_Existence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE

namespace JointGeometry.GEO02_D03_A01

open _root_.Specs.JointGeometry.GEO02
open BoundedCertificate MvPolynomial

private theorem layout_system_map {n ng nh nu nf p : ℕ} (L : Layout n ng nh nu nf p)
    (x : Fin p → RealAlgebraic) (e : RealAlgebraic →+* ℝ) :
    (L.system x).map e = L.system (e ∘ x) := by
  have h (slots : List ((Fin n → ℕ) × Fin p)) :
      MvPolynomial.map e ((inputTerms 0 slots).polynomial (Rat.castHom RealAlgebraic) x) =
        (inputTerms 0 slots).polynomial (Rat.castHom ℝ) (e ∘ x) := by
    induction slots with
    | nil => simp [inputTerms, Sparse.polynomial]
    | cons slot slots ih =>
      obtain ⟨m, j⟩ := slot
      simpa only [inputTerms, Sparse.polynomial, List.map_cons, List.sum_cons,
        map_add, map_monomial, OrderedRing.Term.eval, Function.comp_apply, Fin.castAdd_zero]
        using congrArg (monomial (Finsupp.equivFunOnFinite.symm m) (e (x (Fin.castAdd 0 j))) + ·) ih
  cases L
  simp only [Layout.system, SignSystem.map, h]

theorem realAlgebraicFeasibilityTransfer : RealAlgebraicFeasibilityTransfer := by
  intro n ng nh nu nf S
  let degree : InputIndex ng nh nu nf → ℕ :=
    Sum.elim (fun i => (S.weak i).totalDegree)
      (Sum.elim (fun j => (S.strict j).totalDegree)
        (Sum.elim (fun k => (S.nonzero k).totalDegree) (fun l => (S.equalities l).totalDegree)))
  let d := Finset.univ.sup degree
  have hdegree (i : InputIndex ng nh nu nf) : degree i ≤ d :=
    Finset.le_sup (Finset.mem_univ i)
  have hS : InputDegreeLE S d :=
    ⟨fun i => hdegree (.inl i), fun j => hdegree (.inr (.inl j)),
      fun k => hdegree (.inr (.inr (.inl k))), fun l => hdegree (.inr (.inr (.inr l)))⟩
  let L := fullLayout n ng nh nu nf d
  obtain ⟨x, hx⟩ := fullLayoutRepresents S hS
  let e := algebraMap RealAlgebraic ℝ
  have he : e.comp (Rat.castHom RealAlgebraic) = Rat.castHom ℝ := by
    exact RingHom.ext fun q => map_ratCast e q
  have htransfer := GEO13_QE.elementary e RealAlgebraic.strictMono_algebraMap
    (Rat.castHom RealAlgebraic) (infeasibleTest L) x
  rw [he] at htransfer
  have h := (infeasibleTestCorrect L x).symm.trans
    (htransfer.trans (infeasibleTestCorrect L (e ∘ x)))
  have hmap (T : SignSystem RealAlgebraic n ng nh nu nf) :
      (T.map e).Feasible (RingHom.id ℝ) ↔ T.Feasible e := by
    simp [SignSystem.Feasible, SignSystem.IsSolution, SignSystem.map]
  change L.system x = S at hx
  rw [← layout_system_map L x e, hx, hmap] at h
  classical
  exact Decidable.not_iff_not.mp h

theorem uniformRealAlgebraicCertificateDegree : UniformRealAlgebraicCertificateDegree := by
  intro n ng nh nu nf d
  obtain ⟨B, hB⟩ := uniformBound.{0} n ng nh nu nf d
  refine ⟨max (2 * B * d * (nh + nu)) (max (2 * B + (ng + nh) * d) (B + d)), ?_⟩
  intro S hS hn
  obtain ⟨c, hc, hsize⟩ := hB S hS hn
  obtain ⟨hmonoid, _, hsquare, hequality⟩ := displayedDegreeBounds S c hS hsize
  refine ⟨c, hc, ?_⟩
  have hid : S.map (RingHom.id RealAlgebraic) = S := by
    cases S
    simp [SignSystem.map, MvPolynomial.map_id]
  rw [SignCertificateData.TermDegreesLE, hid]
  exact ⟨hmonoid.trans (le_max_left _ _),
    fun s t => (hsquare s t).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun l => (hequality l).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end JointGeometry.GEO02_D03_A01
