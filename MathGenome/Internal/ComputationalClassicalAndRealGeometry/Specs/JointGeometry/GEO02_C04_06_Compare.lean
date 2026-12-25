import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_ResolutionDefs

namespace Specs.JointGeometry.GEO02.Compare

open ModuleDefs ResolutionDefs

noncomputable section

variable {k : Type*} [Field k] {n r a b : ℕ}
variable {target : Fin r → ℤ} {N : Submodule (Polynomial k n) (FreeModule k n r)}

/-- A linear map preserves the shifted internal degree pieces. -/
def PreservesDegree (source : Fin a → ℤ) (dest : Fin b → ℤ)
    (f : FreeModule k n a →ₗ[Polynomial k n] FreeModule k n b) : Prop :=
  ∀ (d : ℤ) ⦃x⦄, x ∈ freeDegreePiece source d → f x ∈ freeDegreePiece dest d

abbrev LevelMaps (R T : FiniteGradedFreeResolution target N) :=
  (i : ℕ) → FreeModule k n (R.rank i) →ₗ[Polynomial k n] FreeModule k n (T.rank i)

/-- A graded chain map of resolutions that lifts the identity on their common quotient. -/
structure ChainLift (R T : FiniteGradedFreeResolution target N) where
  map : LevelMaps R T
  degree : ∀ i, PreservesDegree (R.shifts i) (T.shifts i) (map i)
  augmentation : T.augmentation.comp (map 0) = R.augmentation
  commutes : ∀ i, (T.differential i).mulVecLin.comp (map (i + 1)) =
    (map i).comp (R.differential i).mulVecLin

/-- A degree-preserving chain homotopy on the free terms. In degree zero its
formula has only the term involving the differential out of degree one. -/
def Homotopic (R T : FiniteGradedFreeResolution target N) (f g : LevelMaps R T) : Prop :=
  ∃ h : (i : ℕ) → FreeModule k n (R.rank i) →ₗ[Polynomial k n] FreeModule k n (T.rank (i + 1)),
    (∀ i, PreservesDegree (R.shifts i) (T.shifts (i + 1)) (h i)) ∧
    (∀ x, f 0 x - g 0 x = (T.differential 0).mulVecLin (h 0 x)) ∧
    ∀ i x, f (i + 1) x - g (i + 1) x =
      (T.differential (i + 1)).mulVecLin (h (i + 1) x) +
      h i ((R.differential i).mulVecLin x)

/-- In internal degree d, reduction modulo the variable ideal is the
constant-coefficient matrix on the basis positions of shift d. -/
def residueMap (source : Fin a → ℤ) (dest : Fin b → ℤ) (d : ℤ)
    (f : FreeModule k n a →ₗ[Polynomial k n] FreeModule k n b) :
    ({j // source j = d} → k) →ₗ[k] ({j // dest j = d} → k) :=
  Matrix.mulVecLin (fun i j => MvPolynomial.constantCoeff (f (Pi.single j.val 1) i.val) :
    Matrix {j // dest j = d} {j // source j = d} k)

def homotopy_existsType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    {R T : FiniteGradedFreeResolution target N} (f g : ChainLift R T),
    Homotopic R T f.map g.map

def chainComparisonType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (R T : FiniteGradedFreeResolution target N),
    ∃ (f : ChainLift R T) (g : ChainLift T R),
      Homotopic R R (fun i => (g.map i).comp (f.map i)) (fun _ => LinearMap.id) ∧
      Homotopic T T (fun i => (f.map i).comp (g.map i)) (fun _ => LinearMap.id)

def minimalComparisonType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    {R T : FiniteGradedFreeResolution target N} (f : ChainLift R T) (g : ChainLift T R),
    isMinimal R → isMinimal T →
    Homotopic R R (fun i => (g.map i).comp (f.map i)) (fun _ => LinearMap.id) →
    Homotopic T T (fun i => (f.map i).comp (g.map i)) (fun _ => LinearMap.id) →
    ∀ (i : ℕ) (d : ℤ),
      let u := residueMap (R.shifts i) (T.shifts i) d (f.map i)
      let v := residueMap (T.shifts i) (R.shifts i) d (g.map i)
      v.comp u = LinearMap.id ∧ u.comp v = LinearMap.id

def bettiNumber_eqType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (R T : FiniteGradedFreeResolution target N),
    isMinimal R → isMinimal T → ∀ (i : ℕ) (d : ℤ), bettiNumber R i d = bettiNumber T i d

end

end Specs.JointGeometry.GEO02.Compare
