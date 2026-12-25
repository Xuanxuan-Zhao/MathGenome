import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin

namespace Specs.JointGeometry.GEO13_Curve

open Set GEO13_OMin
universe u v w

/-- Definable curve selection over an arbitrary o-minimal expansion of a real closed field. -/
def curveSelectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
  ∀ {n : ℕ} {X : Set (Fin n → F)} {a : Fin n → F}, Definable E X →
    letI := Preorder.topology F
    letI := GEO13_RCF.coordinateTopology F n
    a ∈ closure X →
    ∃ γ : Ico (0 : F) 1 → (Fin n → F),
      Continuous γ ∧
      Definable E {z : (Fin 1 ⊕ Fin n) → F | ∃ t : Ico (0 : F) 1,
        z (Sum.inl 0) = t.val ∧ z ∘ Sum.inr = γ t} ∧
      γ ⟨0, le_rfl, zero_lt_one⟩ = a ∧
      ∀ t : Ico (0 : F) 1, 0 < t.val → γ t ∈ X

end Specs.JointGeometry.GEO13_Curve
