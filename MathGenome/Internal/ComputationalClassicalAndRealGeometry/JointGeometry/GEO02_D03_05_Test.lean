import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_05_Test
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_05_Bounded
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Samples
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_10
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.BoundedCertificateSearch

open BoundedCertificate TermDegreeCertificate OrderedRing MvPolynomial
open _root_.Specs.JointGeometry.GEO02
open _root_.Specs.JointGeometry.GEO02_C06_10
open JointGeometry.Specs (RealAlgebraic)
open JointGeometry.Specs.CAD.Verify (RawCoordinate)
open JointGeometry.Specs.CertificateSamples (Solver Codes Encodes solveUsing)
open Encodable (sortedUniv fintypeEquivFin)
open private decode_of_represents certificate_infeasible from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_10

open private InputIndex input parameters parameter_mem layoutPolynomial layout parameter
  specialize solve coefficientCode zeroCode WitnessPolynomial sampledPolynomial sampledCode SearchCase tryCase
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_05_Test

variable {n ng nh nu nf p k B : ℕ}

private theorem layout_polynomial {R : Type} [Field R] [CharZero R]
    (s : SystemCode n ng nh nu nf) (j : InputIndex ng nh nu nf) :
    (inputTerms 0 (layoutPolynomial s j)).polynomial (Rat.castHom R)
        (fun i => Rat.castHom R (parameter s i)) =
      MvPolynomial.map (Rat.castHom R) (PolynomialCode.denote some (input s j)) := by
  simp only [inputTerms, layoutPolynomial, Sparse.polynomial, List.map_map,
    Function.comp_def, Term.eval, parameter, List.get_eq_getElem, Fin.val_castAdd,
    List.getElem_idxOf, PolynomialCode.denote, Option.getD_some]
  rw [List.attach_map_val (f := fun (t : Exponent n × ℚ) =>
    monomial (Finsupp.equivFunOnFinite.symm t.1) (Rat.castHom R t.2))]
  rw [map_list_sum]
  simp [List.map_map, Function.comp_def, Exponent.toFinsupp]

private theorem layout_system {R : Type} [Field R] [CharZero R] (s : SystemCode n ng nh nu nf) :
    (layout s).system (fun i => Rat.castHom R (parameter s i)) =
      s.denote.map (Rat.castHom R) := by
  unfold Layout.system SystemCode.denote SignSystem.map
  congr 1
  · exact funext fun i => layout_polynomial s (.inl i)
  · exact funext fun j => layout_polynomial s (.inr (.inl j))
  · exact funext fun i => layout_polynomial s (.inr (.inr (.inl i)))
  · exact funext fun l => layout_polynomial s (.inr (.inr (.inr l)))

private theorem specialize_qf (q : Fin p → ℚ) (f : Formula ℚ (p + k)) (hf : f.IsQF) :
    (specialize q f).IsQF :=
  (Formula.isQF_replace f _ _).mpr hf

private theorem specialize_exact (q : Fin p → ℚ) (f : Formula ℚ (p + k))
    (x : Fin k → RealAlgebraic) :
    (specialize q f).interpret (Sum.elim (algebraMap ℚ RealAlgebraic) Fin.elim0) x ↔
      f.realize (Rat.castHom RealAlgebraic)
        (Fin.append (fun i => Rat.castHom RealAlgebraic (q i)) x) := by
  unfold specialize
  rw [Formula.interpret_replace]
  change f.interpret (Rat.castHom RealAlgebraic) _ ↔ f.realize (Rat.castHom RealAlgebraic) _
  have he : (fun i => (Fin.addCases (motive := fun _ => Term (ℚ ⊕ Fin 0) k)
      (Term.const ∘ Sum.inl ∘ q) Term.var i).eval
      (Sum.elim (algebraMap ℚ RealAlgebraic) Fin.elim0) x) =
      Fin.append (fun i => Rat.castHom RealAlgebraic (q i)) x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.addCases_left, Fin.append_left]
      rfl
    · rw [Fin.addCases_right, Fin.append_right]
      rfl
  rw [he]
  exact Iff.rfl

private theorem solve_exact (solver : Solver) (hs : solver.Exact)
    (q : Fin p → ℚ) (f : Formula ℚ (p + k)) (hf : f.IsQF) :
    ((solve solver q f).isSome = true ↔ ∃ x : Fin k → RealAlgebraic,
      f.realize (Rat.castHom RealAlgebraic) (Fin.append (fun i => Rat.castHom RealAlgebraic (q i)) x)) ∧
    (∀ w, solve solver q f = some w → ∃ x : Fin k → RealAlgebraic, Encodes w x ∧
      f.realize (Rat.castHom RealAlgebraic) (Fin.append (fun i => Rat.castHom RealAlgebraic (q i)) x)) := by
  obtain ⟨⟨he⟩, hr⟩ := hs
  obtain ⟨_, ha, hw⟩ := CertificateSamples.solveExact solver.backend he solver.run hr
    Fin.elim0 (specialize q f) Fin.elim0 (fun i => i.elim0) (specialize_qf q f hf)
  refine ⟨ha.trans (exists_congr (specialize_exact q f)), fun w h => ?_⟩
  obtain ⟨_, x, hx, ht⟩ := hw w h
  exact ⟨x, hx, (specialize_exact q f x).mp ht⟩

private theorem coefficient_decode {c : RawCoordinate} {x : RealAlgebraic}
    (h : c.denote.Denotes x) : algebraicDecode (coefficientCode c) = some x := by
  obtain ⟨a, hp, hl, hu, h⟩ := h
  apply decode_of_represents
  change Squarefree c.denote.polynomial ∧ 0 < c.denote.polynomial.natDegree ∧
    JointGeometry.Specs.IsolatesRoot (c.denote.polynomial.map (Rat.castHom ℝ))
      c.denote.lower c.denote.upper ∧
    (c.denote.lower : ℝ) < (x : ℝ) ∧ (x : ℝ) < (c.denote.upper : ℝ) ∧
    (c.denote.polynomial.map (Rat.castHom ℝ)).eval (x : ℝ) = 0
  rw [← hp, ← hl, ← hu]
  refine ⟨a.squarefree, a.positive_degree, a.isolates, h.1, h.2.1, ?_⟩
  rw [Polynomial.eval_map]
  exact h.2.2

private theorem zeroCode_valid (j : ZeroIndex nh nu) :
    (zeroCode (n := n) (ng := ng) (nf := nf) j).Valid algebraicDecode := by
  simp [CertificateCode.Valid, PolynomialCode.Valid, zeroCode]

private theorem zeroCode_denote (j : ZeroIndex nh nu) :
    (zeroCode (n := n) (ng := ng) (nf := nf) j).denote algebraicDecode = zeroData j := by
  unfold CertificateCode.denote zeroCode zeroData
  rw [SignCertificateData.mk.injEq]
  refine ⟨rfl, rfl, rfl, heq_of_eq ?_, rfl⟩
  funext s t
  exact Fin.elim0 t

private theorem sampledPolynomial_valid {w : Codes (witnessCount n ng nh nf B)}
    {x : Fin (witnessCount n ng nh nf B) → RealAlgebraic} (hx : Encodes w x)
    (j : WitnessPolynomial n ng nh nf B) : (sampledPolynomial w j).Valid algebraicDecode := by
  intro t ht
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht
  rw [coefficient_decode (hx (fintypeEquivFin ((j, e) : WitnessSlot n ng nh nf B)))]
  rfl

private theorem sampledCode_valid (b : Exponents nh nu B)
    {w : Codes (witnessCount n ng nh nf B)} {x} (hx : Encodes w x) :
    (sampledCode b w).Valid algebraicDecode := by
  constructor
  · intro s v hv
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hv
    exact sampledPolynomial_valid hx (.inl (s, t))
  · intro l
    exact sampledPolynomial_valid hx (.inr l)

private theorem sampledPolynomial_denote {w : Codes (witnessCount n ng nh nf B)} {x}
    (hx : Encodes w x) (q : Fin p → RealAlgebraic) (j : WitnessPolynomial n ng nh nf B) :
    (sampledPolynomial w j).denote algebraicDecode =
      (witnessTerms n ng nh nf B p j).polynomial (Rat.castHom RealAlgebraic) (Fin.append q x) := by
  simp only [sampledPolynomial, PolynomialCode.denote, witnessTerms, Sparse.polynomial,
    List.map_map, Function.comp_def, Exponent.toFinsupp, Term.eval, Fin.append_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  rw [coefficient_decode (hx (fintypeEquivFin ((j, e) : WitnessSlot n ng nh nf B)))]
  rfl

private theorem certificateData_ext {c d : SignCertificateData RealAlgebraic n ng nh nu nf}
    (hh : c.strictExponent = d.strictExponent) (hu : c.nonzeroExponent = d.nonzeroExponent)
    (hc : ∀ s, c.squareCount s = d.squareCount s)
    (hs : ∀ s t, c.square s t = d.square s (Fin.cast (hc s) t))
    (hm : c.multiplier = d.multiplier) : c = d := by
  cases c
  cases d
  obtain rfl := funext hc
  rw [SignCertificateData.mk.injEq]
  exact ⟨hh, hu, rfl, heq_of_eq (funext fun s => funext (hs s)), hm⟩

private theorem sampledCode_denote (b : Exponents nh nu B)
    {w : Codes (witnessCount n ng nh nf B)} {x} (hx : Encodes w x)
    (q : Fin p → RealAlgebraic) :
    (sampledCode b w).denote algebraicDecode =
      decode n ng nh nu nf B p b (Fin.append q x) := by
  refine certificateData_ext rfl rfl (fun _ => List.length_ofFn) ?_ ?_
  · intro s t
    change (PolynomialCode.denote algebraicDecode
      ((List.ofFn fun j : SquareIndex n B => sampledPolynomial w (.inl (s, j))).get t)) = _
    refine (congrArg (PolynomialCode.denote algebraicDecode)
      (List.get_ofFn (fun j : SquareIndex n B => sampledPolynomial w (.inl (s, j))) t)).trans ?_
    exact sampledPolynomial_denote hx q _
  · exact funext fun l => sampledPolynomial_denote hx q (.inr l)

private noncomputable def inputPoint (s : SystemCode n ng nh nu nf) : Fin (parameters s).length → RealAlgebraic :=
  fun i => Rat.castHom RealAlgebraic (parameter s i)

private theorem mapped_layout (s : SystemCode n ng nh nu nf) :
    ((layout s).system (inputPoint s)).map (RingHom.id RealAlgebraic) =
      s.denote.map (Rat.castHom RealAlgebraic) := by
  unfold inputPoint
  rw [layout_system]
  simp only [SignSystem.map, MvPolynomial.map_id]

private theorem zero_append (q : Fin p → RealAlgebraic) (x : Fin 0 → RealAlgebraic) :
    Fin.append q x = q := by
  funext i
  simpa using Fin.append_left q x i

private theorem case_success (solver : Solver) (hs : solver.Exact)
    (s : SystemCode n ng nh nu nf) (B : ℕ) :
    ∀ a : SearchCase nh nu B, (tryCase solver s B a).isSome = true ↔
      match a with
      | .inl j => (zeroMatrix (layout s) j).realize (Rat.castHom RealAlgebraic) (inputPoint s)
      | .inr b => ∃ x : Fin (witnessCount n ng nh nf B) → RealAlgebraic,
          (termMatrix (layout s) B b).realize (Rat.castHom RealAlgebraic)
            (Fin.append (inputPoint s) x) := by
  intro a
  cases a with
  | inl j =>
    simp only [tryCase, Option.isSome_map]
    rw [(solve_exact (k := 0) solver hs (parameter s) (zeroMatrix (layout s) j)
      (zero_matrix_isQF _ _)).1]
    simp only [zero_append]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩
  | inr b =>
    unfold inputPoint
    simpa only [tryCase, Option.isSome_map] using
      (solve_exact solver hs (parameter s) (termMatrix (layout s) B b)
        (term_matrix_isQF _ _)).1

set_option maxHeartbeats 1000000 in
private theorem case_sound (solver : Solver) (hs : solver.Exact)
    (s : SystemCode n ng nh nu nf) (B : ℕ) (a : SearchCase nh nu B)
    (c : CertificateCode AlgebraicCoefficientCode n ng nh nu nf)
    (h : tryCase solver s B a = some c) :
    c.Correct algebraicDecode (Rat.castHom RealAlgebraic) s ∧
    (c.denote algebraicDecode).TermDegreesLE s.denote (Rat.castHom RealAlgebraic) B := by
  cases a with
  | inl j =>
    simp only [tryCase] at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x, _, hx⟩ := (solve_exact (k := 0) solver hs (parameter s) (zeroMatrix (layout s) j)
      (zero_matrix_isQF _ _)).2 w hw
    have hz : (zeroMatrix (layout s) j).realize (Rat.castHom RealAlgebraic) (inputPoint s) := by
      unfold inputPoint
      simpa only [zero_append] using hx
    obtain ⟨hc, hd⟩ := zero_certificate _ j ((zero_matrix_correct _ _ _).mp hz)
    refine ⟨⟨zeroCode_valid j, ?_⟩, ?_⟩
    · rw [zeroCode_denote]
      simpa only [SignCertificateData.IsCertificate, mapped_layout] using hc
    · rw [zeroCode_denote]
      simp only [SignCertificateData.TermDegreesLE, mapped_layout] at hd ⊢
      exact ⟨hd.1.trans (Nat.zero_le _), fun s t => (hd.2.1 s t).trans (Nat.zero_le _),
        fun l => (hd.2.2 l).trans (Nat.zero_le _)⟩
  | inr b =>
    simp only [tryCase] at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x, hx, ht⟩ := (solve_exact solver hs (parameter s) (termMatrix (layout s) B b)
      (term_matrix_isQF _ _)).2 w hw
    have hpoint : Fin.append (inputPoint s) x ∘ Fin.castAdd (witnessCount n ng nh nf B) =
        inputPoint s := funext (Fin.append_left _ _)
    obtain ⟨hc, hd⟩ := (term_matrix_correct (layout s) b (Fin.append (inputPoint s) x)).mp ht
    rw [hpoint] at hc hd
    refine ⟨⟨sampledCode_valid b hx, ?_⟩, ?_⟩
    · rw [sampledCode_denote b hx (inputPoint s)]
      simpa only [SignCertificateData.IsCertificate, mapped_layout] using hc
    · rw [sampledCode_denote b hx (inputPoint s)]
      simpa only [SignCertificateData.TermDegreesLE, mapped_layout] using hd

theorem searchUsing_exact (solver : Solver) (hs : solver.Exact) :
    Specs.SearchExact (searchUsing solver) := by
  intro n ng nh nu nf s B
  have hsound (c) (hc : searchUsing solver s B = some c) :
      c.Correct algebraicDecode (Rat.castHom RealAlgebraic) s ∧
      (c.denote algebraicDecode).TermDegreesLE s.denote (Rat.castHom RealAlgebraic) B := by
    obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hc
    exact case_sound solver hs s B a c ha
  have heq : (searchUsing solver s B).isSome = true ↔ Specs.HasCertificate s B := by
    constructor
    · intro h
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
      exact ⟨c.denote algebraicDecode, (hsound c hc).1.2, (hsound c hc).2⟩
    · rintro ⟨c, hc, hd⟩
      have hcert : HasTermCertificate ((layout s).system (inputPoint s)) B := by
        exact ⟨c, by simpa only [SignCertificateData.IsCertificate, mapped_layout] using hc,
          by simpa only [SignCertificateData.TermDegreesLE, mapped_layout] using hd⟩
      have h := (term_test_witnesses _ _).mp ((term_test_correct _ _).mpr hcert)
      simp only [searchUsing, List.findSome?_isSome_iff, Encodable.mem_sortedUniv, true_and]
      rcases h with ⟨j, hj⟩ | ⟨b, y, hy, hb⟩
      · exact ⟨.inl j, (case_success solver hs s B (.inl j)).mpr hj⟩
      · refine ⟨.inr b, (case_success solver hs s B (.inr b)).mpr
            ⟨fun i => y (Fin.natAdd _ i), ?_⟩⟩
        suffices Fin.append (inputPoint s) (fun i => y (Fin.natAdd _ i)) = y by
          rwa [this]
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left, hy]
        · rw [Fin.append_right]
  have hinfeasible (h : (searchUsing solver s B).isSome = true) :
      ¬ s.denote.Feasible (Rat.castHom ℝ) := by
    obtain ⟨c, hc, _⟩ := heq.mp h
    exact certificate_infeasible s.denote c (algebraicClosure ℚ ℝ).toSubfield.subtype hc
  exact ⟨heq, hsound, hinfeasible, fun h => ⟨hinfeasible, fun hn => heq.mpr (h hn)⟩⟩

theorem effectiveWithSolver : Specs.EffectiveWithSolver :=
  fun solver hs => searchUsing_exact solver hs

theorem effective : Specs.Effective := by
  obtain ⟨solver, hs⟩ := CertificateSamples.effectiveSamples
  exact ⟨searchUsing solver, effectiveWithSolver solver hs⟩

end JointGeometry.BoundedCertificateSearch
