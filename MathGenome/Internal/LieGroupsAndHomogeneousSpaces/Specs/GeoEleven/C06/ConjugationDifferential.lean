import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Isotropy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TranslationCalculus

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ConjugationDifferential

open _root_.GeoEleven

def conjugationMapType := ∀ {G : Type*} [Group G] [TopologicalSpace G]
  (T : Subgroup G), TorusDefs.IsMaximalTorusValue T → (G ⧸ T) × T → G

/-- Conjugation by a coset representative is well defined on torus elements. -/
def conjugationMapValue : conjugationMapType := by
  intro G _ _ T hT p
  refine Quotient.liftOn' p.1 (fun g : G => g * (p.2 : G) * g⁻¹) ?_
  intro a b hab
  have hm := (QuotientGroup.leftRel_apply (s := T)).1 hab
  let h : T := ⟨a⁻¹ * b, hm⟩
  have hc : (h : G) * (p.2 : G) = (p.2 : G) * (h : G) :=
    congrArg Subtype.val (hT.1.2.2 h p.2)
  have hb : b = a * (h : G) := by simp [h]
  conv_rhs => rw [hb]
  simp only [mul_inv_rev, mul_assoc]
  rw [← mul_assoc (h : G) (p.2 : G), hc]
  simp [mul_assoc]

/-- The smooth conjugation map and its differential, using the tangent
quotient induced by the projection and the inclusion of the torus Lie algebra.
The ambient differential at a general coset is transported by the left action
on the quotient and conjugation in the group. -/
def conjugationDifferentialType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G] (T : Subgroup G)
    (hT : TorusDefs.IsMaximalTorusValue T),
    T2Space (G ⧸ T) ∧ SecondCountableTopology (G ⧸ T) ∧
    ∃ A B K : Submodule ℝ E, IsCompl A B ∧
      ∃ (torusChart : ChartedSpace K T) (quotientChart : ChartedSpace B (G ⧸ T)),
        letI := torusChart
        letI := quotientChart
        ∃ (torusManifold : IsManifold 𝓘(ℝ, K) ∞ T)
          (torusLie : LieGroup 𝓘(ℝ, K) ∞ T)
          (quotientManifold : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ T)),
          letI := torusManifold
          letI := torusLie
          letI := quotientManifold
          let I := 𝓘(ℝ, E)
          let J := 𝓘(ℝ, K)
          let Q := 𝓘(ℝ, B)
          let π : G → G ⧸ T := QuotientGroup.mk
          let o := π 1
          let i : T → G := Subtype.val
          let q := conjugationMapValue T hT
          let incl := mfderiv J I i (1 : T)
          SmoothEmbedding J I i ∧ LinearMap.range incl.toLinearMap = A ∧
          SmoothSubmersion I Q π ∧
          SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ T) Q ∧
          ContMDiff (Q.prod J) I ∞ q ∧
          (∀ (g : G) (t : T), q (π g, t) = g * (t : G) * g⁻¹) ∧
          ∃ e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace Q o,
            (∀ X, e (A.mkQ X) = mfderiv I Q π (1 : G) X) ∧
            (∀ (t : T) (X : E) (Y : TangentSpace J (1 : T)),
              mfderiv I I (LieGroups.leftTranslationValue (t : G)⁻¹) (t : G)
                (mfderiv (Q.prod J) I q (o, t)
                  (e (A.mkQ X), mfderiv J J (LieGroups.leftTranslationValue t) (1 : T) Y)) =
                Adjoint.adjointLinearValue (E := E) (t : G)⁻¹ X - X + (show E from incl Y)) ∧
            (∀ (t : T) (X X' : E), A.mkQ X = A.mkQ X' →
              Adjoint.adjointLinearValue (E := E) (t : G)⁻¹ X - X =
                Adjoint.adjointLinearValue (E := E) (t : G)⁻¹ X' - X') ∧
            (∀ (g : G) (z : (G ⧸ T) × T),
              q (g • z.1, z.2) = LieGroups.conjugationValue g (q z)) ∧
            ∀ (g : G) (t : T) (U : TangentSpace Q o) (V : TangentSpace J t),
              mfderiv (Q.prod J) I q (π g, t)
                (mfderiv Q Q (fun x : G ⧸ T => g • x) o U, V) =
              mfderiv I I (LieGroups.conjugationValue g) (t : G)
                (mfderiv (Q.prod J) I q (o, t) (U, V))

end Specs.GeoEleven.ConjugationDifferential
