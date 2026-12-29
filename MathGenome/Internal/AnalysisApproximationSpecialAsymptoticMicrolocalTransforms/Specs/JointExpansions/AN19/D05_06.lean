import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ConormalTest
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_05
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Analysis.Normed.Operator.LinearIsometry

noncomputable section
universe u
open CategoryTheory TopologicalSpace FourVolumes.AN05 Topology
open scoped Manifold ContDiff
namespace JointExpansions.AN19.Comparison
open SheafSpec AnalyticSpec SolutionSpec DivisorSol FiltrationSpec Horizontal Connection
attribute [local instance] SolutionSpec.vecFiltered
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

def realSystems := ConormalSpec.localSystemSS.{u}
def realClosed := ConormalSpec.closedSS.{u}

abbrev Model (n : ℕ) := ULift.{u} (Cn n)
variable {n : ℕ}
def realCov (ζ : Cn n) : Model.{u} n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (cotangentPairing ζ v.down).re
      map_add' := by intros; simp [cotangentPairing,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        change (∑ j, ζ j * (r • x.down j)).re = r * _
        simp [cotangentPairing,Complex.real_smul,← mul_assoc,mul_comm,mul_sub,
          Finset.mul_sum,Complex.re_sum] }

def identification : Prop :=
  ∀ n, Function.Bijective (@realCov.{u} n) ∧
    ∀ (ζ : Cn n) (P : Submodule ℂ (Cn n)),
      (∀ v ∈ P, realCov.{u} ζ ⟨v⟩ = 0) ↔ ∀ v ∈ P, cotangentPairing ζ v = 0

variable {X : TopCat.{u}} {A : ComplexAtlas X}
def coords (e : coordinateChart A n) (U : Opens X) (x : subspace U) : Model.{u} n :=
  ⟨e.val x.val⟩

/-- Evaluate the half-space microsupport in the given coordinate system,
extending the nonnegative solution complex by zero in negative degrees. -/
def inSS (e : coordinateChart A n) (U : Opens X)
    [EnoughInjectives (VectorSheaf (subspace U))]
    (K : CochainComplex (VectorSheaf (subspace U)) ℕ) (x : U) (ζ : Cn n) : Prop :=
  ∃ h : IsOpenEmbedding (coords e U),
    letI : Nonempty (subspace U) := ⟨x⟩
    letI := h.singletonChartedSpace
    letI : IsManifold 𝓘(ℝ,Model.{u} n) ∞ (subspace U) := h.isManifold_singleton
    (⟨x,realCov ζ⟩ : MicroSpec.Cotangent (Model.{u} n) (subspace U)) ∈
      MicroSpec.microsupport (Model.{u} n) (K.extend ComplexShape.embeddingUpNat) 0

def flatType : Prop :=
  ∀ {X : TopCat.{u}} {B : ComplexAtlas X} (O : HolomorphicRingSheaf B)
    (D : LocalConnection B), Bundle D →
    ∃ R : Reduction D, ∃ M, Realizes O (cover D R) M ∧ coherent M ∧
    ∀ (T : Target O) (I : InjectiveResolution T.obj),
      let K := sol O T I M
      IsDual (cover D R) (K.homology 0) ∧
      ∀ {n} (e : coordinateChart B n) (U : Opens X) (h : U ≤ chartDomain e)
        [EnoughInjectives (VectorSheaf (subspace U))] (x : U) (ζ : Cn n),
        let L := ((restrictVectors X U).mapHomologicalComplex up).obj K
        (inSS e U L x ζ ↔ D.rank x.val ≠ 0 ∧ ζ = 0) ∧
        ∀ F : Pieces O M, goodOn O F U →
          (inSS e U L x ζ ↔ (⟨x.val,h x.property⟩,ζ) ∈ characteristicSet O F e U)

open OperatorSpec Hypersurface JetSpec
def divisorType : Prop :=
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
          QuasiIso a ∧ QuasiIso b ∧
          ∀ [EnoughInjectives (VectorSheaf (subspace U))] (x : U) (ζ : Cn (n+1)),
            (inSS e U (derived (scalarsOn T.scalars U) (quotient O U Z P) I) x ζ ↔
              characteristic O e U x (induced O U Z P x) ζ) ∧
            ∀ F, comparable (induced O U Z P x) F →
            (inSS e U (derived (scalarsOn T.scalars U) (quotient O U Z P) I) x ζ ↔
              characteristic O e U x F ζ)

end JointExpansions.AN19.Comparison
