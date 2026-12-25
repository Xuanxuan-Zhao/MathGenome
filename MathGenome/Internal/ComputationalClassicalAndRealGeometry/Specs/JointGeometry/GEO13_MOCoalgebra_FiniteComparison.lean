import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO

noncomputable section

noncomputable section

open CategoryTheory Opposite
open scoped DirectSum TensorProduct

namespace JointGeometry.MOCoalgebra.Specs.FiniteStages

open JointGeometry.MOCoalgebra.Specs Spectra.Specs MO.Specs UniversalBundle
open EMSpaces.Specs (F₂)
open SpaceCofibers.Specs (pullback)
open MOClasses.Specs (evaluate)
open P202Specs.AlexanderWhitney (Diagonal)

abbrev FiniteTensorDegree (n m N L k : ℕ) :=
  ⨁ i : Diagonal k, (Reduced (T n N) i.val.1 ⊗[F₂] Reduced (T m L) i.val.2)

def finiteInclusion (n N : ℕ) : BasedMap (T n N) (thomStage n) :=
  ⟨⟨finiteToUniversalThom n N, (UniversalBundle.continuousThomInclusion n N).2⟩, rfl⟩

def ambientInclusion (n N : ℕ) : BasedMap (T n N) (T n (N + 1)) :=
  ⟨⟨includeThom n N, (UniversalBundle.continuousThomInclusion n N).1⟩, rfl⟩

def restrictLinear (W : StableModel) (n N : ℕ) (q : ℤ) :
    W.M q →ₗ[F₂] Reduced (T n N) ((n : ℤ) + q) := by
  letI := W.preadditive
  apply AddMonoidHom.toZModLinearMap (n := 2)
  apply AddMonoidHom.mk' (restriction W n N q (finiteInclusion n N))
  intro x y
  unfold restriction evaluate
  rw [Preadditive.comp_add, W.additive]
  exact map_add _ _ _

def finiteComparison (e : ExteriorProducts) (n m N L k : ℕ) :
    FiniteTensorDegree n m N L k →ₗ[F₂] Reduced (StagePair n m N L) k :=
  DirectSum.toModule F₂ _ _ fun i =>
    degreeCast (StagePair n m N L) (congrArg Nat.cast i.property) ∘ₗ
      TensorProduct.lift (e.cross n m N L i.val.1 i.val.2)

def finiteStructure (n N : ℕ) : BasedMap (suspension (T n N)) (T (n + 1) (1 + N)) :=
  let e := (MO.finiteSuspensionModel n N).choose
  ⟨⟨fun x => stabilizeThom n N (e x),
    (UniversalBundle.continuousThomStabilization n N).comp e.continuous⟩,
    by
      change stabilizeThom n N (e (suspension (T n N)).point) = _
      rw [(MO.finiteSuspensionModel n N).choose_spec.1]
      rfl⟩

namespace Expected

def finiteInclusionType := ∀ (n N : ℕ), BasedMap (T n N) (thomStage n)

def ambientInclusionType := ∀ (n N : ℕ), BasedMap (T n N) (T n (N + 1))

def restrictLinearType := ∀ (W : StableModel) (n N : ℕ) (q : ℤ), W.M q →ₗ[F₂] Reduced (T n N) ((n : ℤ) + q)

def finiteComparisonType := ∀ (e : ExteriorProducts) (n m N L k : ℕ), FiniteTensorDegree n m N L k →ₗ[F₂] Reduced (StagePair n m N L) k

def finiteStructureType := ∀ (n N : ℕ), BasedMap (suspension (T n N)) (T (n + 1) (1 + N))

def finiteInclusion_spec : Prop :=
  ∀ n N, IsFiniteInclusion n N (finiteInclusion n N)

def ambientInclusion_spec : Prop :=
  ∀ n N, IsAmbientInclusion n N (ambientInclusion n N)

def finiteInclusion_ambient : Prop :=
  ∀ n N, (finiteInclusion n (N + 1)).comp (ambientInclusion n N) = finiteInclusion n N

def restrictLinear_apply : Prop :=
  ∀ (W : StableModel) (n N : ℕ) (q : ℤ) (x : W.M q),
    restrictLinear W n N q x = restriction W n N q (finiteInclusion n N) x

def restrictLinear_ambient : Prop :=
  ∀ (W : StableModel) (n N : ℕ) (q : ℤ) (x : W.M q),
    pullback F₂ _ (ambientInclusion n N) (restrictLinear W n (N + 1) q x) =
      restrictLinear W n N q x

def finiteStructure_spec : Prop :=
  ∀ n N, IsFiniteStructure n N (finiteStructure n N)

def finiteStructure_natural : Prop :=
  ∀ (W : StableModel) (n N : ℕ),
    (finiteInclusion (n + 1) (1 + N)).comp (finiteStructure n N) =
      (W.maps n).comp (suspMap (finiteInclusion n N))

def finiteBasedCW : Prop :=
  ∀ n N, ∃ (C : BasedCW.{0}), C.toBasedSpace = T n N ∧
    ∀ d, letI := C.cells
      Finite (Topology.CWComplex.cell (Set.univ : Set C.toBasedSpace) d)

def exteriorProducts : Prop :=
  ∃ e : ExteriorProducts, ∀ n m N L k, Function.Bijective (finiteComparison e n m N L k)

def finiteThomPullback_bijective : Prop :=
  ∀ (n N d : ℕ), 0 < d → d + 1 ≤ N →
    Function.Bijective (pullback F₂ (d : ℤ) (finiteInclusion n N))

def finiteThom_belowRank : Prop :=
  ∀ (n N d : ℕ), d < n → Subsingleton (Reduced (T n N) d)

def stableComparison_bijective_of_evaluations : Prop :=
  ∀ {W : StableModel} (r : Restrictions W) (e : ExteriorProducts),
    (∀ n m N L k, Function.Bijective (finiteComparison e n m N L k)) →
    (∀ (q : ℤ) (n : ℕ), q ≤ n →
      Function.Bijective (fun x => W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x))) →
    ∀ q n m N L : ℕ, q + 1 ≤ n → q + 1 ≤ m → n + q + 1 ≤ N → m + q + 1 ≤ L →
      Function.Bijective (comparison r e q n m N L)

def stableRange_of_evaluations : Prop :=
  ∀ {W : StableModel} (r : Restrictions W) (e : ExteriorProducts),
    (∀ n m N L k, Function.Bijective (finiteComparison e n m N L k)) →
    (∀ (q : ℤ) (n : ℕ), q ≤ n →
      Function.Bijective (fun x => W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x))) →
    InStableRange r e

def detectsTensors : Prop :=
  ∀ {W : StableModel} {r : Restrictions W} {e : ExteriorProducts},
    InStableRange r e → DetectsTensors r e

end Expected

end JointGeometry.MOCoalgebra.Specs.FiniteStages
