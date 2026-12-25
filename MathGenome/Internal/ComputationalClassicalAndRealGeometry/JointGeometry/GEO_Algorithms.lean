import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Samples
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_D03_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_06

/-!
One specified CAD procedure for both rational quantifier elimination and sampling
with encoded algebraic parameters. The context supplies only effective rational
primitives. In particular neither an abstract exact solver nor an arbitrary
algebraic-arithmetic record is an input of this interface.
-/
namespace JointGeometry.VerifiedAlgorithms

open JointGeometry.Specs JointGeometry.OrderedRing
open JointGeometry.Specs.CAD.Verify JointGeometry.Specs.CADQE
open JointGeometry.Specs.CAD.Truth (Prefix realPoint)
open JointGeometry.Specs.CertificateSamples
open _root_.Specs.JointGeometry.GEO02_C05_06_Compare (RationalContext rationalSubfield)
open _root_.Specs.JointGeometry.GEO13_Cylinders (pointCell)
open private prenex_qf prenex_realize data_wellFormed block_realize_congr
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09
open private schedule_ofPrefix_wellFormed
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_09_Verify

theorem context_exists : Nonempty (RationalContext rationalSubfield) :=
  JointGeometry.GEO02_C05_06_Compare.rationalContextExists

variable (C : RationalContext rationalSubfield)

noncomputable abbrev solver := JointGeometry.CertificateSamples.concreteSolver

theorem solver_exact : (solver C).Exact :=
  JointGeometry.CertificateSamples.concreteSolver_exact C

/-- A single backend certifies its trees, eliminates, decides and extracts
witnesses, including for formulas with parameters given as isolator codes. -/
def BackendLaws : Prop :=
  let B := (solver C).backend
  let run := (solver C).run
  (solver C).Exact ∧
  (∀ (s : Schedule 0) (tree : RawTree 0),
    verifier B s tree = true ↔ s.WellFormed true ∧
      Interprets s tree s.family (pointCell ℝ) Fin.elim0) ∧
  (∀ {n} (f : Formula ℚ n),
    let d := prenex f
    let out := eliminateFrom B d (run d.schedule)
    out.IsQF ∧ ∀ x, out.realize (algebraMap ℚ ℝ) x ↔ f.realize (algebraMap ℚ ℝ) x) ∧
  (∀ f : Formula ℚ 0,
    let d := prenex f
    decideFrom (run d.schedule) = true ↔ f.realize (algebraMap ℚ ℝ) Fin.elim0) ∧
  (∀ {k} (block : Prefix k 0) (f : Formula ℚ k), block.existsOnly →
    let d := prenex f
    let tree := run (Schedule.ofPrefix d.matrix (block.append d.binders))
    ((witnessFrom block tree).isSome = true ↔
      (block.formula f).realize (algebraMap ℚ ℝ) Fin.elim0) ∧
    ∀ s, witnessFrom block tree = some s →
      ∃ (h : s.coordinates.length = k) (a : Fin k → RealAlgebraic),
        (s.denote h).Denotes a ∧ f.realize (algebraMap ℚ ℝ) (realPoint a)) ∧
  EncodeAll ∧ MatrixExact ∧ SentenceExact ∧
  (∀ {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n) (w : Codes n), f.IsQF →
    (CertificateSamples.check B c f w = true ↔
      ∃ (a : Fin k → RealAlgebraic) (x : Fin n → RealAlgebraic),
        Encodes c a ∧ Encodes w x ∧
          f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x)) ∧
  ∀ {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n)
    (a : Fin k → RealAlgebraic), Encodes c a → f.IsQF →
    let out := solveUsing B run c f
    (out.isSome = true ↔
      ∃ x : Fin n → ℝ, f.interpret (Sum.elim (algebraMap ℚ ℝ) (realPoint a)) x) ∧
    (out.isSome = true ↔
      ∃ x : Fin n → RealAlgebraic, f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x) ∧
    ∀ w, out = some w → CertificateSamples.check B c f w = true ∧
      ∃ x : Fin n → RealAlgebraic, Encodes w x ∧
        f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x

theorem backend : BackendLaws C := by
  let B := (solver C).backend
  let run := (solver C).run
  obtain ⟨⟨hB⟩, correct⟩ := solver_exact C
  refine ⟨solver_exact C, JointGeometry.CAD.Verify.verification B hB, ?_, ?_, ?_,
    JointGeometry.CertificateSamples.encodeAll, JointGeometry.CertificateSamples.matrixExact,
    JointGeometry.CertificateSamples.sentenceExact, JointGeometry.CertificateSamples.checkExact B hB,
    JointGeometry.CertificateSamples.solveExact B hB run correct⟩
  · intro n f
    let d := prenex f
    have hm := prenex_qf f
    obtain ⟨hq, he⟩ := JointGeometry.CAD.QE.verifiedElimination B hB d _
      hm (correct _ (data_wellFormed d hm))
    exact ⟨hq, fun x => (he x).trans (prenex_realize f x)⟩
  · intro f
    let d := prenex f
    have hm := prenex_qf f
    exact (JointGeometry.CAD.QE.verifiedDecision B hB d _
      hm (correct _ (data_wellFormed d hm))).trans (prenex_realize f Fin.elim0)
  · intro k block f hb
    let d := prenex f
    have hm := prenex_qf f
    have hw : (Schedule.ofPrefix d.matrix (block.append d.binders)).WellFormed true :=
      schedule_ofPrefix_wellFormed _ hm _ true
    obtain ⟨hex, hs⟩ := JointGeometry.CAD.QE.verifiedWitness B hB block d _ hb hm (correct _ hw)
    refine ⟨hex.trans (block_realize_congr block d.formula f (prenex_realize f) _), ?_⟩
    intro s h
    obtain ⟨hlen, y, hy, hreal⟩ := hs s h
    exact ⟨hlen, y, hy, (prenex_realize f _).mp hreal⟩

end JointGeometry.VerifiedAlgorithms

/- All downstream algorithms use the very same backend and tree function. -/
namespace JointGeometry.VerifiedAlgorithms

open JointGeometry hiding RealAlgebraic
open JointGeometry.Specs (RealAlgebraic)
open JointGeometry.Specs.CertificateSamples (Solver)
open JointGeometry.Specs.CAD.Truth (realPoint)

section RationalCertificates

open _root_.Specs.JointGeometry.GEO02_D03_05
open JointGeometry.GEO02_D03_05 JointGeometry.BoundedCertificateSearch

/-- A bound on the degrees of whole terms, including the nonzero product. -/
structure RationalCertificates (s : Solver) : Prop where
  fixed : JointGeometry.BoundedCertificateSearch.Specs.SearchExact (searchUsing s)
  inputDegree : InputDegreeBoundCorrect
  bound : UniformBoundCorrect uniformTermBound
  uniform : UniformSearchCorrect uniformTermBound (searchUsing s)

theorem rationalCertificates (s : Solver) (hs : s.Exact) : RationalCertificates s := by
  have fixed : JointGeometry.BoundedCertificateSearch.Specs.SearchExact (searchUsing s) :=
    searchUsing_exact s hs
  exact ⟨fixed, inputDegreeBound_correct, uniformTermBound_correct,
    uniformSearch_correct uniformTermBound (searchUsing s) uniformTermBound_correct fixed⟩

end RationalCertificates

section Configurations

open ConfigurationSampleSpec RealizationSpec OrderedRing ProjectiveRealizationSpec
open ConfigurationSample RealRealizabilitySpec
open JointGeometry.Specs.CAD.Verify JointGeometry.Specs.CADQE
def ConfigurationSampling (s : Solver) : Prop :=
  SamplingFor s.backend s.run

theorem configurationSampling (s : Solver) (hs : s.Exact) : ConfigurationSampling s := by
  obtain ⟨hB⟩ := hs.1
  exact sampling_for s.backend s.run hB hs.2

structure RealDecision (s : Solver) : Prop where
  answers : ∀ {p l} (G : Input p l) (chart : OrientedChart ℝ), G.ChartMatches chart →
    (decision s.backend s.run G = true ↔
      ∃ a, IsOrientedRealization G.realGeometry chart G.orientations a) ∧
    ∀ w, solve s.backend s.run G = some w → checkSample s.backend G w = true ∧
      ∃ a, ValidSample G w a ∧ Realizes G chart (representatives (G := G) (realPoint a))
  check : ∀ {p l} (G : Input p l) (chart : OrientedChart ℝ), G.ChartMatches chart →
    ∀ w : RawSample (arity G), checkSample s.backend G w = true ↔
      ∃ a, ValidSample G w a ∧ (matrix G).realize (algebraMap ℚ ℝ) (realPoint a) ∧
        Realizes G chart (representatives (G := G) (realPoint a))
  incidence : IncidenceInputCorrect
  exampleCubic : FramedCubicExample

theorem realDecision (s : Solver) (hs : s.Exact) : RealDecision s := by
  obtain ⟨hB⟩ := hs.1
  refine ⟨configurationSampling s hs, ?_, RealRealizability.incidence_input_correct,
    RealRealizability.framed_cubic_example⟩
  intro p l G chart hchart w
  rw [check_correct s.backend hB G w]
  constructor
  · rintro ⟨a, valid, realizesMatrix⟩
    exact ⟨a, valid, realizesMatrix, sample_realizes G chart hchart a realizesMatrix⟩
  · rintro ⟨a, valid, realizesMatrix, _⟩
    exact ⟨a, valid, realizesMatrix⟩

end Configurations

section AlgebraicSamples

open JointGeometry.Specs.CertificateSamples OrderedRing

structure AlgebraicSamples (s : Solver) : Prop where
  inputs : EncodeAll
  checkSamples : ∀ {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n)
      (w : Codes n), f.IsQF →
    (check s.backend c f w = true ↔
      ∃ (a : Fin k → RealAlgebraic) (x : Fin n → RealAlgebraic),
        Encodes c a ∧ Encodes w x ∧
        f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x)
  solveSamples : ∀ {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n)
      (a : Fin k → RealAlgebraic), Encodes c a → f.IsQF →
    let out := solveUsing s.backend s.run c f
    (out.isSome = true ↔
      ∃ x : Fin n → ℝ, f.interpret (Sum.elim (algebraMap ℚ ℝ) (realPoint a)) x) ∧
    (out.isSome = true ↔
      ∃ x : Fin n → RealAlgebraic, f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x) ∧
    ∀ w, out = some w → check s.backend c f w = true ∧
      ∃ x : Fin n → RealAlgebraic, Encodes w x ∧
        f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x

theorem algebraicSamples (s : Solver) (hs : s.Exact) : AlgebraicSamples s := by
  obtain ⟨hB⟩ := hs.1
  exact ⟨CertificateSamples.encodeAll, CertificateSamples.checkExact s.backend hB,
    CertificateSamples.solveExact s.backend hB s.run hs.2⟩

end AlgebraicSamples

section AlgebraicCertificates

open BoundedCertificate BoundedCertificate.ExactSearch
open JointGeometry.Specs.CertificateSamples (Codes Encodes)

/-- The algebraic-input certificate bound concerns the individual constituents. -/
structure AlgebraicCertificates (s : Solver) : Prop where
  inputs : AlgebraicInputs
  checkCertificates : ∀ {n ng nh nu nf p B : ℕ}
      (L : Layout n ng nh nu nf p) (c : Codes p) (a : Fin p → RealAlgebraic),
    Encodes c a → ∀ o : Output n ng nh nu nf B,
    check s L B c o = true ↔
      ∃ w : Fin (witnessCount n ng nh nf B) → RealAlgebraic,
        Encodes o.2 w ∧
        (decode n ng nh nu nf B p o.1 (Fin.append a w)).IsCertificate
          (L.system a) (RingHom.id RealAlgebraic)
  searchCertificates : SearchCorrectFor s

theorem algebraicCertificates (s : Solver) (hs : s.Exact) : AlgebraicCertificates s := by
  obtain ⟨hB⟩ := hs.1
  exact ⟨algebraicInputs, checkBoundedCertificate_correct s hB,
    searchBoundedCertificate_correct s hs⟩

end AlgebraicCertificates

section Minimum

open _root_.Specs.JointGeometry.GEO13_D03_06
open JointGeometry.GEO13_D03_06 (terminates stageSound inputsRepresentable)
open _root_.Specs.JointGeometry.GEO13_D03_06_Formula (RationalPolynomial)
open BoundedGram MonomialCount OrderedRing MvPolynomial GEO13

structure CertifiedMinimum (s : Solver) : Prop where
  termination : ∀ {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε : ℚ),
    admissible g ε → ∃ r, (stage s f g ε r).isSome
  sound : ∀ {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε : ℚ)
    (r : ℕ) (out : Output n k), stage s f g ε r = some out → certifies f g ε out
  result : ∀ {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε : ℚ), admissible g ε →
    ∃ h : ∃ r, (stage s f g ε r).isSome, certifies f g ε (search s f g ε h)
  polynomials : ∀ {n k : ℕ} (f : RationalPolynomial n) (g : Fin k → RationalPolynomial n) (ε : ℚ),
    let gℝ := fun i => MvPolynomial.map (Rat.castHom ℝ) (g i)
    (basicClosedSet gℝ).Nonempty →
    (∃ N : ℝ, C N - (∑ j : Fin n, X j ^ 2) ∈ generatedQuadraticModule gℝ) →
    0 < ε →
    ∃ (F : Input n) (G : Fin k → Input n),
      F.toPolynomial = f ∧ (∀ i, (G i).toPolynomial = g i) ∧
      ∃ h : ∃ r, (stage s F G ε r).isSome, certifies F G ε (search s F G ε h)

theorem certifiedMinimum (s : Solver) (hs : s.Exact) : CertifiedMinimum s := by
  have result : ∀ {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε : ℚ), admissible g ε →
      ∃ h : ∃ r, (stage s f g ε r).isSome, certifies f g ε (search s f g ε h) := by
    intro n k f g ε ha
    let h := terminates s hs f g ε ha
    exact ⟨h, stageSound s hs f g ε (Nat.find h) _ (Option.some_get (Nat.find_spec h)).symm⟩
  refine ⟨terminates s hs, stageSound s hs, result, ?_⟩
  intro n k f g ε gℝ hK hball hε
  obtain ⟨F, G, hF, hG⟩ := inputsRepresentable f g
  have hgℝ : realPolynomial ∘ G = gℝ := by
    funext i
    simp only [Function.comp_apply, realPolynomial, hG, gℝ]
  exact ⟨F, G, hF, hG, result F G ε ⟨hgℝ ▸ hK, hgℝ ▸ hball, hε⟩⟩

end Minimum

structure Consumers (s : Solver) : Prop where
  exactSolver : s.Exact
  rational : RationalCertificates s
  sampling : ConfigurationSampling s
  realizability : RealDecision s
  samples : AlgebraicSamples s
  algebraic : AlgebraicCertificates s
  minimum : CertifiedMinimum s

theorem consumers (s : Solver) (hs : s.Exact) : Consumers s :=
  ⟨hs, rationalCertificates s hs, configurationSampling s hs, realDecision s hs,
    algebraicSamples s hs, algebraicCertificates s hs, certifiedMinimum s hs⟩

end JointGeometry.VerifiedAlgorithms

namespace JointGeometry.VerifiedAlgorithms

open _root_.Specs.JointGeometry.GEO02_C05_06_Compare (RationalContext rationalSubfield)
open JointGeometry.Specs.CertificateSamples (Solver)

/-- The identity of the program is part of the interface. Semantic
correctness alone is not an implementation witness. -/
def Realized (s : Solver) : Prop :=
  ∃ C : RationalContext rationalSubfield, s = solver C

/-- One rational context fixes every call to CAD, including the producer,
the independent checker, witness extraction and every client. -/
def JointGuarantee (C : RationalContext rationalSubfield) : Prop :=
  BackendLaws C ∧ Consumers (solver C)

theorem verifiedAlgorithms (C : RationalContext rationalSubfield) : JointGuarantee C :=
  ⟨backend C, consumers (solver C) (solver_exact C)⟩

theorem algorithmsExist : ∃ C : RationalContext rationalSubfield, JointGuarantee C := by
  obtain ⟨C⟩ := context_exists
  exact ⟨C, verifiedAlgorithms C⟩

theorem realized_consumers (s : Solver) (h : Realized s) : Consumers s := by
  obtain ⟨C, rfl⟩ := h
  exact (verifiedAlgorithms C).2

end JointGeometry.VerifiedAlgorithms
