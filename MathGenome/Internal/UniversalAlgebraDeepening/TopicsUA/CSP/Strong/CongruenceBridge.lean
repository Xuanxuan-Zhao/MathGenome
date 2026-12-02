import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.CongruenceBridge
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Basic

namespace TopicsUA.CSP.Strong

open UniversalAlgebra Bridges

universe s u

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- Link two pairs by an `ω`-pair of witnesses. -/
private def bridgeRelation (σ τ ω : Congruence M) : Set ((A × A) × (A × A)) :=
  {p | ∃ z₁ z₂, ω z₁ z₂ ∧
    σ p.1.1 z₁ ∧ σ p.1.2 z₂ ∧ τ z₁ p.2.1 ∧ τ z₂ p.2.2}

private theorem related_iff_of_related_endpoints (θ : Congruence M)
    {a b c d : A} (hac : θ a c) (hbd : θ b d) : θ a b ↔ θ c d := by
  constructor
  · intro hab
    exact θ.toSetoid.trans' (θ.toSetoid.symm' hac) (θ.toSetoid.trans' hab hbd)
  · intro hcd
    exact θ.toSetoid.trans' hac (θ.toSetoid.trans' hcd (θ.toSetoid.symm' hbd))

/-- The bridge in SA13 has diagonal given by the composition of its end congruences. -/
theorem exists_bridge_of_inf_eq {σ τ ω : Congruence M}
    (hσ : IsIrreducible σ) (hτ : IsIrreducible τ)
    (heq : ω ⊓ σ = ω ⊓ τ) (hne : ω ⊓ σ ≠ ω) :
    ∃ R : Set ((A × A) × (A × A)),
      IsBridge σ τ R ∧ diagonal R = {p | Relation.Comp σ τ p.1 p.2} := by
  classical
  have agree {a b : A} (hab : ω a b) : σ a b ↔ τ a b := by
    simpa only [Congruence.inf_rel_iff, hab, true_and] using
      Iff.of_eq (congrArg (fun θ : Congruence M => θ a b) heq)
  obtain ⟨a, b, hab, hnσ⟩ : ∃ a b, ω a b ∧ ¬ σ a b := by
    by_contra h
    apply hne
    refine le_antisymm inf_le_left (le_inf le_rfl ?_)
    intro a b hab
    by_contra hnσ
    exact h ⟨a, b, hab, hnσ⟩
  have hnτ : ¬ τ a b := fun ht => hnσ ((agree hab).2 ht)
  let R := bridgeRelation σ τ ω
  have habR : ((a, b), (a, b)) ∈ R :=
    ⟨a, b, hab, σ.toSetoid.refl' a, σ.toSetoid.refl' b,
      τ.toSetoid.refl' a, τ.toSetoid.refl' b⟩
  refine ⟨R, ⟨hσ.1, hτ.1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f p hp
    choose z₁ z₂ hz hx₁ hx₂ hy₁ hy₂ using hp
    exact ⟨M.op f z₁, M.op f z₂, ω.compatible f z₁ z₂ hz,
      σ.compatible f (fun i => (p i).1.1) z₁ hx₁,
      σ.compatible f (fun i => (p i).1.2) z₂ hx₂,
      τ.compatible f z₁ (fun i => (p i).2.1) hy₁,
      τ.compatible f z₂ (fun i => (p i).2.2) hy₂⟩
  · rintro x₁ x₂ x₁' x₂' y₁ y₂ y₁' y₂' hx₁ hx₂ hy₁ hy₂
      ⟨z₁, z₂, hz, hxz₁, hxz₂, hzy₁, hzy₂⟩
    exact ⟨z₁, z₂, hz,
      σ.toSetoid.trans' (σ.toSetoid.symm' hx₁) hxz₁,
      σ.toSetoid.trans' (σ.toSetoid.symm' hx₂) hxz₂,
      τ.toSetoid.trans' hzy₁ hy₁, τ.toSetoid.trans' hzy₂ hy₂⟩
  · refine lt_of_le_not_ge ?_ (fun h => hnσ (h (mem_leftProjection.2 ⟨(a, b), habR⟩)))
    rintro ⟨x₁, x₂⟩ hx
    exact mem_leftProjection.2 ⟨(x₂, x₂), x₂, x₂, ω.toSetoid.refl' x₂,
      hx, σ.toSetoid.refl' x₂, τ.toSetoid.refl' x₂, τ.toSetoid.refl' x₂⟩
  · refine lt_of_le_not_ge ?_ (fun h => hnτ (h (mem_rightProjection.2 ⟨(a, b), habR⟩)))
    rintro ⟨y₁, y₂⟩ hy
    exact mem_rightProjection.2 ⟨(y₁, y₁), y₁, y₁, ω.toSetoid.refl' y₁,
      σ.toSetoid.refl' y₁, σ.toSetoid.refl' y₁, τ.toSetoid.refl' y₁, hy⟩
  · rintro p q ⟨z₁, z₂, hz, hx₁, hx₂, hy₁, hy₂⟩
    exact (related_iff_of_related_endpoints σ hx₁ hx₂).trans
      ((agree hz).trans (related_iff_of_related_endpoints τ hy₁ hy₂))
  · apply Set.ext
    rintro ⟨x, y⟩
    constructor
    · rintro ⟨z₁, _, _, hx₁, _, hy₁, _⟩
      exact ⟨z₁, hx₁, hy₁⟩
    · rintro ⟨z, hx, hy⟩
      exact ⟨z, z, ω.toSetoid.refl' z, hx, hx, hy, hy⟩

end TopicsUA.CSP.Strong
