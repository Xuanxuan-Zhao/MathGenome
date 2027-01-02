import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Poly
import Mathlib.Data.Set.Finite.Basic

namespace PC2D1.FND04.CandidateOps
open Poly
universe u
variable {O : Type u}

structure Candidate (R : Set (Tm O)) : Prop where
  sn : ∀ {M}, M ∈ R → SN M
  closed : ∀ {M N}, M ∈ R → Step M N → N ∈ R
  expand : ∀ {M}, Neutral M → (∀ N, Step M N → N ∈ R) → M ∈ R

def arrow (R S : Set (Tm O)) : Set (Tm O) :=
  {M | ∀ N ∈ R, TermTree.app M N ∈ S}

def quant (S : Ty O → {R : Set (Tm O) // Candidate R} → Set (Tm O)) : Set (Tm O) :=
  {M | ∀ B R, TermTree.tapp M B ∈ S B R}

def LengthFrom (M : Tm O) : Nat → Prop
  | 0 => True
  | k+1 => ∃ N, Step M N ∧ LengthFrom N k

namespace Expected
def CandidateType := {O : Type u} → Set (Tm O) → Prop
def CandidateValue := @Candidate
def arrowType := {O : Type u} → Set (Tm O) → Set (Tm O) → Set (Tm O)
def quantType := {O : Type u} → (Ty O → {R : Set (Tm O) // Candidate R} → Set (Tm O)) → Set (Tm O)
def LengthFromType := {O : Type u} → Tm O → Nat → Prop

def finiteSteps : Prop := ∀ {O : Type u} (M : Tm O), {N | Step M N}.Finite
def longest : Prop := ∀ {O : Type u} {M : Tm O}, SN M →
  ∃ h, LengthFrom M h ∧ ∀ k, LengthFrom M k → k ≤ h
def variable_mem : Prop := ∀ {O : Type u} {R : Set (Tm O)}, Candidate R →
  ∀ x, TermTree.var (.free x) ∈ R
def candidateSN : Prop := ∀ {O : Type u}, Candidate {M : Tm O | SN M}
def candidateArrow : Prop := ∀ {O : Type u} {R S : Set (Tm O)},
  Candidate R → Candidate S → Candidate (arrow R S)
def candidateQuant : Prop := ∀ {O : Type u}
  (S : Ty O → {R : Set (Tm O) // Candidate R} → Set (Tm O)),
  (∀ B R, Candidate (S B R)) → Candidate (quant S)
end Expected
end PC2D1.FND04.CandidateOps
