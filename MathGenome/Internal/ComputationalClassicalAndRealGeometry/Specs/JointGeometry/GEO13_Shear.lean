import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C04_03

namespace Specs.JointGeometry.GEO13_Shear

open GEO13_OMin GEO13_Dimension GEO13_RCF Set Polynomial

universe u v w

/-- The graph of the polynomial curve uses its parameter as the first coordinate. -/
def polynomialCurveStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m q : ℕ} (W : Set ((Fin m ⊕ Fin (q + 1)) → F)), Definable E W →
      (∀ s, intrinsicDimension E (familyFiber W s) < (↑(q + 1) : WithBot ℕ)) →
      ∃ p : Fin q → Polynomial F,
        (∀ i, (p i).natDegree ≤ m) ∧
        ∀ s, {t : F | Fin.cons t (fun i => (p i).eval t) ∈ familyFiber W s}.Finite

/-- The last-coordinate polynomial shear, with its explicit inverse and finite
vertical fibers on the image of the given lower-dimensional set. -/
def polynomialShearStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} (A : Set (Fin (n + 1) → F)), Definable E A →
      intrinsicDimension E A < (↑(n + 1) : WithBot ℕ) →
      letI := coordinateTopology F (n + 1)
      ∃ (p : Fin n → Polynomial F) (h : (Fin (n + 1) → F) ≃ₜ (Fin (n + 1) → F)),
        (∀ i, (p i).natDegree ≤ n) ∧
        (∀ u : Fin n → F, ∀ t : F,
          h (Fin.snoc u t) = Fin.snoc (fun i => u i - (p i).eval t) t) ∧
        (∀ z : Fin n → F, ∀ t : F,
          h.symm (Fin.snoc z t) = Fin.snoc (fun i => z i + (p i).eval t) t) ∧
        ∀ z : Fin n → F, {t : F | Fin.snoc z t ∈ h '' A}.Finite

end Specs.JointGeometry.GEO13_Shear
