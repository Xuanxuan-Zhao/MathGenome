import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CandidateOps

namespace PC2D1.FND04.C02_06.Expected
open Poly CandidateOps
universe u

def candidateSN : Prop := CandidateOps.Expected.candidateSN.{u}
def candidateArrow : Prop := CandidateOps.Expected.candidateArrow.{u}
def candidateQuant : Prop := CandidateOps.Expected.candidateQuant.{u}

def termExpansion : Prop := ∀ {O : Type u} {S : Set (Tm O)}, Candidate S →
  ∀ (x : Nat) (A : Ty O) (M N : Tm O), SN N →
    M.subst (fun X => .var (.free X)) (tmOne x N) ∈ S →
    TermTree.app (Tm.abs x A M) N ∈ S

def typeExpansion : Prop := ∀ {O : Type u} {S : Set (Tm O)}, Candidate S →
  ∀ (X : Nat) (M : Tm O) (B : Ty O),
    M.subst (tyOne X B) (fun x => .var (.free x)) ∈ S →
    TermTree.tapp (Tm.typeAbs X M) B ∈ S

end PC2D1.FND04.C02_06.Expected
