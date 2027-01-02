import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ProjectiveScale
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Order.Prod.Lex.Basic

namespace PC2D1.FND06.MinimizeScale
open PC2D1.FND05.SequenceTrees Projective ProjectiveScale Spaces
universe u v
variable {X : Type u} {B : Set (X × Baire)}

/-- Ordinal position among the distinct realized keys, allowing ties. -/
noncomputable def position {D : Type u} {K : Type v} [LinearOrder K] [WellFoundedLT K]
    (f : D → K) : D → Ordinal.{u} :=
  letI : WellFounded (fun a b => f a < f b) := InvImage.wf f wellFounded_lt
  WellFounded.rank (fun a b => f a < f b)

/-- At length i+1 append norm i and digit i after the preceding list. -/
noncomputable def code (φ : ℕ → B → Ordinal.{v}) : ℕ → B → Ordinal.{u}
  | 0 => fun _ => 0
  | i+1 => position (fun z => toLex (code φ i z, toLex (φ i z, z.val.2 i)))

def graph (φ : ℕ → B → Ordinal.{v}) : Set (X × Baire) :=
  {p | ∃ hp : p ∈ B, ∀ i (z : B), z.val.1 = p.1 → code φ (i+1) ⟨p,hp⟩ ≤ code φ (i+1) z}

def Expected.minimize : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X],
  ∀ (n : ℕ+) (B : Set (X × Baire)) (φ : ℕ → B → Ordinal.{v}),
    IsGammaScale (pi n) B φ →
    IsUniformization B (graph φ) ∧ pi n (graph φ) ∧
    ∃ s : dom B → B, (∀ x, (s x).val.1 = x.val ∧ (s x).val ∈ graph φ) ∧
      IsGammaScale (sigma (n+1)) (dom B) (fun i x => code φ (i+1) (s x))

end PC2D1.FND06.MinimizeScale
