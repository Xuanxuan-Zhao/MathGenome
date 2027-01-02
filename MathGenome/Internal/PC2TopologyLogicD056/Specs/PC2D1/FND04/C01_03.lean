import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OneCut

namespace PC2D1.FND04.CutElim
open FirstOrder PC2D1.FND04.FOL Sequents
universe u v
variable {L : Language.{u,v}} [DecidableEq (Pure L)]

/-- A result of the bounded single-cut construction at the actual input sizes. -/
def StepK {Γ Δ Ξ Λ : Context L} {D : Pure L}
    (p : LKFree Γ (insert D Δ)) (q : LKFree (insert D Ξ) Λ)
    (w : LKFree (Γ ∪ Ξ) (Δ ∪ Λ)) : Prop :=
  w.height ≤ OneCut.budget D.rank (p.height + q.height)

/-- Bottom-up evaluation. Logical rules preserve all their original data.
A cut combines the two recursively cleaned proofs by a bounded step. -/
def RunK {Γ Δ : Context L} : LK true Γ Δ → LKFree Γ Δ → Prop
  | .leaf h, w => w = .leaf h
  | .conjL h p, w =>
      ∃ u, RunK p u ∧ w = .conjL h u
  | .conjR h p q, w =>
      ∃ u v, RunK p u ∧ RunK q v ∧ w = .conjR h u v
  | .disjL h p q, w =>
      ∃ u v, RunK p u ∧ RunK q v ∧ w = .disjL h u v
  | .disjR h p, w =>
      ∃ u, RunK p u ∧ w = .disjR h u
  | .impL h p q, w =>
      ∃ u v, RunK p u ∧ RunK q v ∧ w = .impL h u v
  | .impR h p, w =>
      ∃ u, RunK p u ∧ w = .impR h u
  | .allL h t p, w =>
      ∃ u, RunK p u ∧ w = .allL h t u
  | .allR h a fresh p, w =>
      ∃ u, RunK p u ∧ w = .allR h a fresh u
  | .exL h a fresh p, w =>
      ∃ u, RunK p u ∧ w = .exL h a fresh u
  | .exR h t p, w =>
      ∃ u, RunK p u ∧ w = .exR h t u
  | .cut _ _ p q, w =>
      ∃ u v, RunK p u ∧ RunK q v ∧ StepK u v w

/-- A result of the bounded single-cut construction at the actual input sizes. -/
def StepJ {Γ Ξ : Context L} {D C : Pure L}
    (p : LJFree Γ D) (q : LJFree (insert D Ξ) C)
    (w : LJFree (Γ ∪ Ξ) C) : Prop :=
  w.height ≤ OneCut.budget D.rank (p.height + q.height)

/-- Bottom-up evaluation. Logical rules preserve all their original data.
A cut combines the two recursively cleaned proofs by a bounded step. -/
def RunJ {Γ : Context L} {C : Pure L} : LJ true Γ C → LJFree Γ C → Prop
  | .leaf h, w => w = .leaf h
  | .conjL h p, w =>
      ∃ u, RunJ p u ∧ w = .conjL h u
  | .conjR p q, w =>
      ∃ u v, RunJ p u ∧ RunJ q v ∧ w = .conjR u v
  | .disjL h p q, w =>
      ∃ u v, RunJ p u ∧ RunJ q v ∧ w = .disjL h u v
  | .disjR₁ p, w =>
      ∃ u, RunJ p u ∧ w = .disjR₁ u
  | .disjR₂ p, w =>
      ∃ u, RunJ p u ∧ w = .disjR₂ u
  | .impL h p q, w =>
      ∃ u v, RunJ p u ∧ RunJ q v ∧ w = .impL h u v
  | .impR p, w =>
      ∃ u, RunJ p u ∧ w = .impR u
  | .allL h t p, w =>
      ∃ u, RunJ p u ∧ w = .allL h t u
  | .allR a fresh p, w =>
      ∃ u, RunJ p u ∧ w = .allR a fresh u
  | .exL h a fresh p, w =>
      ∃ u, RunJ p u ∧ w = .exL h a fresh u
  | .exR t p, w =>
      ∃ u, RunJ p u ∧ w = .exR t u
  | .cut _ _ p q, w =>
      ∃ u v, RunJ p u ∧ RunJ q v ∧ StepJ u v w

namespace Expected

def singleK : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ Δ Ξ Λ : Context L} {D : Pure L}
    (p : LKFree Γ (insert D Δ)) (q : LKFree (insert D Ξ) Λ),
    ∃ w : LKFree (Γ ∪ Ξ) (Δ ∪ Λ), StepK p q w

def eliminateK : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ Δ : Context L} (p : LK true Γ Δ), ∃ w : LKFree Γ Δ, RunK p w

def singleJ : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ Ξ : Context L} {D C : Pure L}
    (p : LJFree Γ D) (q : LJFree (insert D Ξ) C),
    ∃ w : LJFree (Γ ∪ Ξ) C, StepJ p q w

def eliminateJ : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ : Context L} {C : Pure L} (p : LJ true Γ C), ∃ w : LJFree Γ C, RunJ p w

end Expected
end PC2D1.FND04.CutElim
