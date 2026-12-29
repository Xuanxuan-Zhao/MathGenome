import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DivisorSolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_02

noncomputable section
universe u
namespace JointExpansions.AN19.Hypersurface
open CategoryTheory CategoryTheory.Limits TopologicalSpace FourVolumes.AN05
open AnalyticSpec OperatorSpec JetSpec SheafSpec SolutionSpec Filtered DivisorSol
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {n : ℕ} (e : coordinateChart A (n+1)) (U : Opens X)
  (Z : filtration O U 0) (P : Fin n → filtration O U 1)

/-- Preimage in D of the quotient order filtration on the cyclic stalk. -/
def induced (x : U) (k : ℤ) : Set (St O x.val) :=
  {a | ∃ b ∈ leftIdeal (Divisor.generators O U Z P x), localOrder O x.val k (a-b)}

/-- The homogeneous annihilator test on representatives. F is the inverse
image of the filtration under the cyclic presentation. -/
def characteristic (x : U) (F : ℤ → Set (St O x.val)) (ζ : Cn (n+1)) : Prop :=
  ∀ (V : Opens X), V ≤ U → ∀ (hx : x.val ∈ V) (d : ℕ) (Q : filtration O V d),
    (∀ k : ℤ, ∀ a ∈ F k,
      (operatorPresheaf O).germ V x.val hx Q.val * a ∈ F (k+d-1)) →
    FiltrationSpec.symbolVanishes O e ⟨x.val,hx⟩ ζ d Q

def comparable {D : Type u} (G F : ℤ → Set D) : Prop :=
  Monotone F ∧ ∃ c : ℕ, ∀ k : ℤ, G k ⊆ F (k+c) ∧ F k ⊆ G (k+c)

attribute [local instance] SolutionSpec.vecFiltered
set_option synthInstance.maxHeartbeats 50000
def expected : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : coordinateChart A (n+1)) (U : Opens X), U ≤ chartDomain e →
    ∃ (z : Scalars O.ring U) (Z : filtration O U 0) (P : Fin n → filtration O U 1),
      (∀ x : U, O.eval U z x = e.val x.val 0) ∧
      (∀ x : U, Z.val.val x = AddMonoid.End.mulLeft
        (TopCat.Presheaf.germ O.ring.obj U x.val x.property z)) ∧
      (∀ j, ∃ a : Coefficients O (n+1) 1 U, Normal O e (P j).val.val a ∧
        ∀ α, a α = if α.val = Pi.single j.succ 1 then 1 else 0) ∧
      (∀ (x : U) (ζ : Cn (n+1)),
        let G := induced O U Z P x
        (characteristic O e U x G ζ ↔ e.val x.val 0 = 0 ∧ ∃ c : ℂ, ζ = Pi.single 0 c) ∧
        ∀ F, comparable G F → (characteristic O e U x F ζ ↔ characteristic O e U x G ζ)) ∧
      ∀ (T : Target O) (I : InjectiveResolution ((restrictModules (operatorSheaf O) U).obj T.obj)),
        ∃ (K : CochainComplex (VectorSheaf (subspace U)) ℕ)
          (a : derived (scalarsOn T.scalars U) (quotient O U Z P) I ⟶ K)
          (b : (HomologicalComplex.single _ up 1).obj (supported e U) ⟶ K),
          QuasiIso a ∧ QuasiIso b

end JointExpansions.AN19.Hypersurface
