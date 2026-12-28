import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Composition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LiftResidue
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Henselization

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Polynomial
universe u v w t s

def Laws.composite_henselization : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
    {A W : ValuationSubring K} {U : ValuationSubring (Residue W)}
    {B T : ValuationSubring L} {V : ValuationSubring (Residue T)}
    (i : IsValuedEmbedding W T (algebraMap K L)),
    letI := (residueMap i).toAlgebra
    Composite A W U → Composite B T V → IsValuedEmbedding U V (residueMap i) →
    ∀ H G : IntermediateField K L, ∀ R : IntermediateField (Residue W) (Residue T),
    IsHenselizationIn.{u,v,w} A B H → IsHenselizationIn.{u,v,t} W T G →
    IsHenselization.{u,v,s} U (V.comap (algebraMap R (Residue T))) →
    residue T '' (H : Set L) = (R : Set (Residue T)) ∧
    (Henselian U → H = G) ∧ G ≤ H ∧
    ∃ j : IsValuedEmbedding (T.comap (algebraMap G L)) T (algebraMap G L),
      letI := (residueMap j).toAlgebra
      ∃ x : R → T,
        (∀ a : R, IsLocalRing.residue T (x a) = a.val ∧
          IsSeparable (Residue (T.comap (algebraMap G L))) a.val ∧
          UnramifiedGenerator j (x a) ∧
          ∃ p : (T.comap (algebraMap G L))[X], p.Monic ∧
            p.map (IsLocalRing.residue _) = minpoly (Residue (T.comap (algebraMap G L))) a.val ∧
            (p.map (integralMap j)).eval (x a) = 0) ∧
        Directed (· ≤ ·) (fun a => G⟮(x a : L)⟯) ∧
        ∀ y : L, y ∈ H ↔ ∃ a : R, y ∈ G⟮(x a : L)⟯

end JointFoundations.FND03.Valued
