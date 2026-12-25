import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_05_Bounded
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_01_Samples
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_10

namespace JointGeometry.BoundedCertificateSearch.Specs

open _root_.Specs.JointGeometry.GEO02
open _root_.Specs.JointGeometry.GEO02_C06_10
open JointGeometry.Specs (RealAlgebraic)
open JointGeometry.Specs.CertificateSamples (Solver)

abbrev Search :=
  ∀ {n ng nh nu nf : ℕ}, SystemCode n ng nh nu nf → ℕ →
    Option (CertificateCode AlgebraicCoefficientCode n ng nh nu nf)

/-- Existence refers to the displayed identity, with each term bounded independently. -/
def HasCertificate {n ng nh nu nf : ℕ} (s : SystemCode n ng nh nu nf) (B : ℕ) : Prop :=
  ∃ c : SignCertificateData RealAlgebraic n ng nh nu nf,
    c.IsCertificate s.denote (Rat.castHom RealAlgebraic) ∧
    c.TermDegreesLE s.denote (Rat.castHom RealAlgebraic) B

def CompleteAt {n ng nh nu nf : ℕ} (s : SystemCode n ng nh nu nf) (B : ℕ) : Prop :=
  (¬ s.denote.Feasible (Rat.castHom ℝ)) → HasCertificate s B

def SearchExact (search : Search) : Prop :=
  ∀ {n ng nh nu nf : ℕ} (s : SystemCode n ng nh nu nf) (B : ℕ),
    ((search s B).isSome = true ↔ HasCertificate s B) ∧
    (∀ c, search s B = some c →
      c.Correct algebraicDecode (Rat.castHom RealAlgebraic) s ∧
      (c.denote algebraicDecode).TermDegreesLE s.denote (Rat.castHom RealAlgebraic) B) ∧
    ((search s B).isSome = true → ¬ s.denote.Feasible (Rat.castHom ℝ)) ∧
    (CompleteAt s B → ((search s B).isSome = true ↔ ¬ s.denote.Feasible (Rat.castHom ℝ)))

end JointGeometry.BoundedCertificateSearch.Specs

namespace JointGeometry.BoundedCertificateSearch

open BoundedCertificate TermDegreeCertificate OrderedRing MvPolynomial
open _root_.Specs.JointGeometry.GEO02
open _root_.Specs.JointGeometry.GEO02_C06_10
open JointGeometry.Specs.CAD.Verify (RawCoordinate)
open JointGeometry.Specs.CertificateSamples (Solver Codes solveUsing)
open Encodable (sortedUniv fintypeEquivFin)

variable {n ng nh nu nf p k B : ℕ}

private abbrev InputIndex (ng nh nu nf : ℕ) :=
  Fin ng ⊕ (Fin nh ⊕ (Fin nu ⊕ Fin nf))

private def input (s : SystemCode n ng nh nu nf) :
    InputIndex ng nh nu nf → PolynomialCode ℚ n :=
  Sum.elim s.weak (Sum.elim s.strict (Sum.elim s.nonzero s.equalities))

private def parameters (s : SystemCode n ng nh nu nf) : List ℚ :=
  (sortedUniv (InputIndex ng nh nu nf)).flatMap fun j => (input s j).map Prod.snd

private theorem parameter_mem (s : SystemCode n ng nh nu nf)
    (j : InputIndex ng nh nu nf) (t : Exponent n × ℚ) (h : t ∈ input s j) :
    t.2 ∈ parameters s := by
  exact List.mem_flatMap.mpr ⟨j, by simp, List.mem_map_of_mem h⟩

private def layoutPolynomial (s : SystemCode n ng nh nu nf)
    (j : InputIndex ng nh nu nf) : List (Exponent n × Fin (parameters s).length) :=
  (input s j).attach.map fun t =>
    (t.1.1, ⟨(parameters s).idxOf t.1.2, List.idxOf_lt_length_iff.mpr
      (parameter_mem s j t.1 t.2)⟩)

private def layout (s : SystemCode n ng nh nu nf) : Layout n ng nh nu nf (parameters s).length :=
  ⟨fun i => layoutPolynomial s (.inl i),
   fun j => layoutPolynomial s (.inr (.inl j)),
   fun i => layoutPolynomial s (.inr (.inr (.inl i))),
   fun l => layoutPolynomial s (.inr (.inr (.inr l)))⟩

private def parameter (s : SystemCode n ng nh nu nf) (i : Fin (parameters s).length) : ℚ :=
  (parameters s).get i

/-- Substitute the rational parameter values while retaining the witness coordinates. -/
private def specialize (q : Fin p → ℚ) (f : Formula ℚ (p + k)) : Formula (ℚ ⊕ Fin 0) k :=
  f.replace (Term.const ∘ Sum.inl) (Fin.addCases (Term.const ∘ Sum.inl ∘ q) Term.var)

private def solve (solver : Solver) (q : Fin p → ℚ) (f : Formula ℚ (p + k)) :
    Option (Codes k) :=
  solveUsing solver.backend solver.run Fin.elim0 (specialize q f)

private def coefficientCode (c : RawCoordinate) : AlgebraicCoefficientCode :=
  (c.coefficients, c.lower, c.upper)

private def zeroCode (j : ZeroIndex nh nu) :
    CertificateCode AlgebraicCoefficientCode n ng nh nu nf where
  strictExponent i := if j = .inl i then 1 else 0
  nonzeroExponent i := if j = .inr i then 1 else 0
  squares _ := []
  multiplier _ := []

private abbrev WitnessPolynomial (n ng nh nf B : ℕ) :=
  (Finset (Fin (ng + nh)) × SquareIndex n B) ⊕ Fin nf

private def sampledPolynomial (w : Codes (witnessCount n ng nh nf B))
    (j : WitnessPolynomial n ng nh nf B) : PolynomialCode AlgebraicCoefficientCode n :=
  (sortedUniv (BoundedGram.Index n B)).map fun e =>
    (e.val, coefficientCode (w (fintypeEquivFin ((j, e) : WitnessSlot n ng nh nf B))))

private def sampledCode (b : Exponents nh nu B) (w : Codes (witnessCount n ng nh nf B)) :
    CertificateCode AlgebraicCoefficientCode n ng nh nu nf where
  strictExponent i := b.1 i
  nonzeroExponent i := b.2 i
  squares s := List.ofFn fun t : SquareIndex n B => sampledPolynomial w (.inl (s, t))
  multiplier l := sampledPolynomial w (.inr l)

private abbrev SearchCase (nh nu B : ℕ) := ZeroIndex nh nu ⊕ Exponents nh nu B

private def tryCase (solver : Solver) (s : SystemCode n ng nh nu nf) (B : ℕ) :
    SearchCase nh nu B → Option (CertificateCode AlgebraicCoefficientCode n ng nh nu nf)
  | .inl j => (solve (k := 0) solver (parameter s) (zeroMatrix (layout s) j)).map
      fun _ => zeroCode j
  | .inr b => (solve solver (parameter s) (termMatrix (layout s) B b)).map (sampledCode b)

/-- Search the zero-generator cases and the finitely many normalized exponent choices. -/
def searchUsing (solver : Solver) : Specs.Search := fun s B =>
  (sortedUniv (SearchCase _ _ B)).findSome? (tryCase solver s B)

end JointGeometry.BoundedCertificateSearch

namespace JointGeometry.BoundedCertificateSearch.Specs

open JointGeometry.Specs.CertificateSamples (Solver)

/-- The result must be obtained by the specified search with this solver. -/
def EffectiveWithSolver : Prop :=
  ∀ solver : Solver, solver.Exact → SearchExact (searchUsing solver)

def Effective : Prop := ∃ search : Search, SearchExact search

end JointGeometry.BoundedCertificateSearch.Specs
