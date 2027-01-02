import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OneCut

namespace PC2D1.FND04.CutElim
open FirstOrder PC2D1.FND04.FOL Sequents
universe u v w
variable {L : Language.{u,v}} [DecidableEq (Pure L)]

/-- The constructive existence interface used by OneCut. -/
private structure Witness (α : Type w) : Type w where
  result : Nonempty α

private instance : Monad Witness where
  pure x := ⟨⟨x⟩⟩
  bind x f := ⟨x.result.elim fun a => (f a).result⟩

theorem singleK {Γ Δ Ξ Λ : Context L} {D : Pure L}
    (p : LKFree Γ (insert D Δ)) (q : LKFree (insert D Ξ) Λ) :
    ∃ w : LKFree (Γ ∪ Ξ) (Δ ∪ Λ), StepK p q w :=
  OneCut.cutK p q D.rank (p.height + q.height) le_rfl le_rfl

/-- Structural traversal with a single effect for combining cleaned premises.
It also works with Id when the step returns its witness directly. -/
def traverseK {M : Type (max u v) → Type (max u v)} [Monad M]
    (step : ∀ {Γ Δ Ξ Λ : Context L} {D : Pure L}
    (p : LKFree Γ (insert D Δ)) (q : LKFree (insert D Ξ) Λ),
      M {w : LKFree (Γ ∪ Ξ) (Δ ∪ Λ) // StepK p q w})
    {Γ Δ : Context L} (p : LK true Γ Δ) : M {w : LKFree Γ Δ // RunK p w} :=
  match p with
  | .leaf h => pure ⟨.leaf h, by rw [RunK]⟩
  | .conjL h p => do
      let a₁ ← traverseK step p
      return ⟨.conjL h a₁.val, by rw [RunK]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .conjR h p q => do
      let a₁ ← traverseK step p
      let a₂ ← traverseK step q
      return ⟨.conjR h a₁.val a₂.val, by rw [RunK]; exact ⟨a₁.val, a₂.val, a₁.property, a₂.property, rfl⟩⟩
  | .disjL h p q => do
      let a₁ ← traverseK step p
      let a₂ ← traverseK step q
      return ⟨.disjL h a₁.val a₂.val, by rw [RunK]; exact ⟨a₁.val, a₂.val, a₁.property, a₂.property, rfl⟩⟩
  | .disjR h p => do
      let a₁ ← traverseK step p
      return ⟨.disjR h a₁.val, by rw [RunK]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .impL h p q => do
      let a₁ ← traverseK step p
      let a₂ ← traverseK step q
      return ⟨.impL h a₁.val a₂.val, by rw [RunK]; exact ⟨a₁.val, a₂.val, a₁.property, a₂.property, rfl⟩⟩
  | .impR h p => do
      let a₁ ← traverseK step p
      return ⟨.impR h a₁.val, by rw [RunK]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .allL h t p => do
      let a₁ ← traverseK step p
      return ⟨.allL h t a₁.val, by rw [RunK]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .allR h a fresh p => do
      let a₁ ← traverseK step p
      return ⟨.allR h a fresh a₁.val, by rw [RunK]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .exL h a fresh p => do
      let a₁ ← traverseK step p
      return ⟨.exL h a fresh a₁.val, by rw [RunK]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .exR h t p => do
      let a₁ ← traverseK step p
      return ⟨.exR h t a₁.val, by rw [RunK]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .cut _ _ p q => do
      let a₁ ← traverseK step p
      let a₂ ← traverseK step q
      let z ← step a₁.val a₂.val
      return ⟨z.val, by rw [RunK]; exact ⟨a₁.val, a₂.val, a₁.property, a₂.property, z.property⟩⟩

theorem eliminateK {Γ Δ : Context L} (p : LK true Γ Δ) :
    ∃ w : LKFree Γ Δ, RunK p w := by
  have r := traverseK (M := Witness) (fun x y =>
    ⟨(singleK x y).elim fun z hz => ⟨⟨z, hz⟩⟩⟩) p
  obtain ⟨w, hw⟩ := r.result
  exact ⟨w, hw⟩

theorem singleJ {Γ Ξ : Context L} {D C : Pure L}
    (p : LJFree Γ D) (q : LJFree (insert D Ξ) C) :
    ∃ w : LJFree (Γ ∪ Ξ) C, StepJ p q w :=
  OneCut.cutJ p q D.rank (p.height + q.height) le_rfl le_rfl

/-- Structural traversal with a single effect for combining cleaned premises.
It also works with Id when the step returns its witness directly. -/
def traverseJ {M : Type (max u v) → Type (max u v)} [Monad M]
    (step : ∀ {Γ Ξ : Context L} {D C : Pure L}
    (p : LJFree Γ D) (q : LJFree (insert D Ξ) C),
      M {w : LJFree (Γ ∪ Ξ) C // StepJ p q w})
    {Γ : Context L} {C : Pure L} (p : LJ true Γ C) : M {w : LJFree Γ C // RunJ p w} :=
  match p with
  | .leaf h => pure ⟨.leaf h, by rw [RunJ]⟩
  | .conjL h p => do
      let a₁ ← traverseJ step p
      return ⟨.conjL h a₁.val, by rw [RunJ]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .conjR p q => do
      let a₁ ← traverseJ step p
      let a₂ ← traverseJ step q
      return ⟨.conjR a₁.val a₂.val, by rw [RunJ]; exact ⟨a₁.val, a₂.val, a₁.property, a₂.property, rfl⟩⟩
  | .disjL h p q => do
      let a₁ ← traverseJ step p
      let a₂ ← traverseJ step q
      return ⟨.disjL h a₁.val a₂.val, by rw [RunJ]; exact ⟨a₁.val, a₂.val, a₁.property, a₂.property, rfl⟩⟩
  | .disjR₁ p => do
      let a₁ ← traverseJ step p
      return ⟨.disjR₁ a₁.val, by rw [RunJ]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .disjR₂ p => do
      let a₁ ← traverseJ step p
      return ⟨.disjR₂ a₁.val, by rw [RunJ]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .impL h p q => do
      let a₁ ← traverseJ step p
      let a₂ ← traverseJ step q
      return ⟨.impL h a₁.val a₂.val, by rw [RunJ]; exact ⟨a₁.val, a₂.val, a₁.property, a₂.property, rfl⟩⟩
  | .impR p => do
      let a₁ ← traverseJ step p
      return ⟨.impR a₁.val, by rw [RunJ]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .allL h t p => do
      let a₁ ← traverseJ step p
      return ⟨.allL h t a₁.val, by rw [RunJ]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .allR a fresh p => do
      let a₁ ← traverseJ step p
      return ⟨.allR a fresh a₁.val, by rw [RunJ]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .exL h a fresh p => do
      let a₁ ← traverseJ step p
      return ⟨.exL h a fresh a₁.val, by rw [RunJ]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .exR t p => do
      let a₁ ← traverseJ step p
      return ⟨.exR t a₁.val, by rw [RunJ]; exact ⟨a₁.val, a₁.property, rfl⟩⟩
  | .cut _ _ p q => do
      let a₁ ← traverseJ step p
      let a₂ ← traverseJ step q
      let z ← step a₁.val a₂.val
      return ⟨z.val, by rw [RunJ]; exact ⟨a₁.val, a₂.val, a₁.property, a₂.property, z.property⟩⟩

theorem eliminateJ {Γ : Context L} {C : Pure L} (p : LJ true Γ C) :
    ∃ w : LJFree Γ C, RunJ p w := by
  have r := traverseJ (M := Witness) (fun x y =>
    ⟨(singleJ x y).elim fun z hz => ⟨⟨z, hz⟩⟩⟩) p
  obtain ⟨w, hw⟩ := r.result
  exact ⟨w, hw⟩

end PC2D1.FND04.CutElim
