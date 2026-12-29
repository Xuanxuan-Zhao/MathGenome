import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AnalyticData

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19
open AnalyticSpec

/-- On one neighborhood, the homogeneous relations generate every kernel stalk.
An equality on a smaller open represents equality of germs. -/
def localHomogeneousRelationsType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {d n r s : ℕ} (e : coordinateChart A d)
    (b : Fin r → ℤ) (c : Fin s → ℤ)
    (a : Matrix (Fin s) (Fin r) ↥(symbolRing O n (chartDomain e))),
    degreePreservingMatrix O b c a →
    ∀ x ∈ chartDomain e, ∃ (V : Opens X) (h : V ≤ chartDomain e), x ∈ V ∧
      ∃ (p : ℕ) (v : Fin p → shiftedFree O n V b),
      (∀ k, ∃ t : ℤ, homogeneousVector O b t (v k)) ∧
      (∀ (z : V) k i, ∑ j, (a i j).val ⟨z.val,h z.property⟩ * (v k j).val z = 0) ∧
      ∀ (W : Opens X) (l : W ≤ V) (u : shiftedFree O n W b),
      (∀ (z : W) i, ∑ j, (a i j).val ⟨z.val,h (l z.property)⟩ * (u j).val z = 0) →
      ∀ y ∈ W, ∃ (T : Opens X) (q : T ≤ W), y ∈ T ∧
        ∃ f : Fin p → ↥(symbolRing O n T), ∀ (z : T) j,
          ∑ k, (v k j).val ⟨z.val,l (q z.property)⟩ * (f k).val z =
            (u j).val ⟨z.val,q z.property⟩
end JointExpansions.AN19
