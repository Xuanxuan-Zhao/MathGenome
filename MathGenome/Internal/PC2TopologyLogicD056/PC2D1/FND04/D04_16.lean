import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_16
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_08

namespace PC2D1.FND04.D04_16
open Arithmetic HilbertSyntax ProofCheck C03_03 CertificateRules PABase

theorem certifiedPA :
    certified [] paPresentation.toFlags (tester paPresentation.E) = PA := by
  ext a
  simp [certified, theory, allowed, paPresentation, tester, PA, peano]

private theorem includesPA : containsPA paPresentation :=
  ⟨rfl, .arithmetic, rfl⟩

variable {d : Code} (h : Verified [] paPresentation d) (I : Interpretation)

private theorem fvNeg (a : F) : a.neg.fv = a.fv := by
  change a.fv ∪ ∅ = _
  simp

private theorem fvImp (a b : F) : (a.imp b).fv = a.fv ∪ b.fv := rfl

private theorem fvZero : (Formula.equal zero zero : F).fv = ∅ := by
  simp [Formula.fv, Formula.toFOL, FOL.Formula.fv, zero]

include h in
theorem closed (A : Modal.Formula) : (translate d I A).fv = ∅ := by
  induction A with
  | atom p => exact (I p).property
  | box A => exact C03_07.boxClosed h (translate d I A)
  | _ => simp_all only [translate, PACollect.equivalent, Formula.conj, Formula.disj,
      fvNeg, fvImp, fvZero, Finset.union_empty]

private theorem booleanSat {M : Type} [(lang []).Structure M] [Nonempty M]
    (ρ : Nat → M) (σ : Modal.Atom → Modal.Formula) (A : Modal.Formula)
    (ha : A.depth = 0) :
    sat ρ (translate d I (A.subst σ)) ↔
      A.boolEval (fun p => sat ρ (translate d I (σ p))) := by
  induction A <;>
    simp_all [Modal.Formula.depth, Modal.Formula.subst, Modal.Formula.boolEval,
      translate, PACollect.equivalent, eqn, negn, impn, conjn, disjn]
  exact iff_iff_implies_and_implies.symm

include h in
theorem sound (A : Modal.Formula) (p : Modal.TheoremProof Modal.GL A) :
    Derives PA (translate d I A) := by
  let sentence (B : Modal.Formula) : Sentence (lang []) :=
    ⟨translate d I B, closed h I B⟩
  have rules := C03_07.derivability [] paPresentation d h includesPA
  induction p with
  | boolean A ha σ =>
    apply (Hilbert.complete PA (sentence (A.subst σ))).mpr
    intro M _ _ _ ρ
    exact (booleanSat (d := d) I ρ σ A ha.1).mpr (ha.2 _)
  | distribution A B =>
    exact rules.2.2.1 (sentence A) (sentence B)
  | extra hx =>
    obtain ⟨A,rfl⟩ := hx
    have hl := ((C03_08.loeb [] paPresentation d h includesPA).1 (sentence A)).1
    simp only [certifiedPA, C03_08.boxed, SyntaxCodes.parseF] at hl
    exact hl
  | mp _ _ major minor =>
    obtain ⟨m⟩ := major
    obtain ⟨n⟩ := minor
    exact ⟨.mp m n⟩
  | @nec A _ ih =>
    apply rules.2.1 (sentence A)
    rw [certifiedPA]
    exact ih

theorem arithmeticSoundness : expected := by
  obtain ⟨_,_,codes⟩ := C03_03.certifiedProofs.2.2
  obtain ⟨d,hd,_⟩ := codes [] paPresentation
  exact ⟨⟨d,hd⟩, fun _ hv J A => ⟨closed hv J A, sound hv J A⟩⟩

end PC2D1.FND04.D04_16
