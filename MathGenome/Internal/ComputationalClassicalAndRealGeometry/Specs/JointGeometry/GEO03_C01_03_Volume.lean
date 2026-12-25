import Mathlib.Analysis.InnerProductSpace.NormDet

/-! The volume part of GEO03-C01-03. -/

open MeasureTheory

namespace JointGeometry.Specs.GEO03

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def EdgeMapType :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ},
    (Fin k → V) → (EuclideanSpace ℝ (Fin k) →ₗ[ℝ] V)

noncomputable def edgeMap {k : ℕ} (v : Fin k → V) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] V :=
  (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.constr ℝ v

def ParallelotopeVolumeType :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ}, (Fin k → V) → ℝ

/-- The real-valued normalized k-dimensional measure of the parallelotope. -/
noncomputable def parallelotopeVolume [FiniteDimensional ℝ V] {k : ℕ} (v : Fin k → V) : ℝ :=
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  (μHE[k] (parallelepiped v)).toReal

def SignedParallelotopeVolumeType :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}
    [Fact (Module.finrank ℝ V = k)], Orientation ℝ V (Fin k) → (Fin k → V) → ℝ

/-- Evaluation of the normalized oriented volume form on the tuple of edges. -/
noncomputable def signedParallelotopeVolume {k : ℕ} [Fact (Module.finrank ℝ V = k)]
    (o : Orientation ℝ V (Fin k)) (v : Fin k → V) : ℝ :=
  o.volumeForm v

end

def ParallelotopeVolumeEqSpanVolume : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (v : Fin k → V),
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = k →
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      let W := Submodule.span ℝ (Set.range v)
      let w : Fin k → W := fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
      parallelotopeVolume v = (volume (parallelepiped w)).toReal

def ParallelotopeVolumeEqNormDet : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (v : Fin k → V), parallelotopeVolume v = (edgeMap v).normDet

def ParallelotopeVolumeZeroIff : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (v : Fin k → V), parallelotopeVolume v = 0 ↔ ¬ LinearIndependent ℝ v

def ParallelotopeVolumeEmpty : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : Fin 0 → V), parallelotopeVolume v = 1

def ParallelotopeVolumeSq : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (v : Fin k → V), parallelotopeVolume v ^ 2 = (Matrix.gram ℝ v).det

def DetGramPosIff : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (v : Fin k → V), 0 < (Matrix.gram ℝ v).det ↔ LinearIndependent ℝ v

def SignedParallelotopeVolumeEqDet : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}
    [Fact (Module.finrank ℝ V = k)] (o : Orientation ℝ V (Fin k)) (v : Fin k → V)
    (b : OrthonormalBasis (Fin k) ℝ V), b.toBasis.orientation = o →
    signedParallelotopeVolume o v = (b.toBasis.toMatrix v).det

def AbsSignedParallelotopeVolume : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} [Fact (Module.finrank ℝ V = k)] (o : Orientation ℝ V (Fin k)) (v : Fin k → V),
    |signedParallelotopeVolume o v| = parallelotopeVolume v

end JointGeometry.Specs.GEO03
