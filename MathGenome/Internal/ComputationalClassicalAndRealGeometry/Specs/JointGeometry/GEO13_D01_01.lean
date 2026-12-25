import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Nash

open Set

namespace JointGeometry.Nash

/-- The Cartesian product in the standard concatenated ambient coordinates. -/
noncomputable def cartesian {n m : ℕ} (M : Set (Euclidean n)) (N : Set (Euclidean m)) :
    Set (Euclidean (n + m)) :=
  EuclideanSpace.finAddEquivProd ⁻¹' (M ×ˢ N)

noncomputable def cartesianMap {n m p q : ℕ}
    {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    {P : Set (Euclidean p)} {Q : Set (Euclidean q)}
    (f : M → P) (g : N → Q) : cartesian M N → cartesian P Q :=
  fun x =>
    let z := EuclideanSpace.finAddEquivProd x.val
    ⟨EuclideanSpace.finAddEquivProd.symm
        ((f ⟨z.1, x.property.1⟩).val, (g ⟨z.2, x.property.2⟩).val), by
      change EuclideanSpace.finAddEquivProd (EuclideanSpace.finAddEquivProd.symm _) ∈ P ×ˢ Q
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨(f _).property, (g _).property⟩⟩

/-- A coordinatewise polynomial in the standard ambient coordinates. -/
noncomputable def polynomialMap {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    Euclidean n → Euclidean m :=
  fun x => (coordinates m).symm (fun i => MvPolynomial.eval (coordinates n x) (p i))

end JointGeometry.Nash

namespace Specs.GEO13_D01_01

open JointGeometry.Nash

def Charts : Prop :=
  ∀ {n d : ℕ} {M : Set (Euclidean n)}, IsAffineNashManifoldOfDim M d →
    ∀ x : M, ∃ (U : Set (Euclidean n)) (V : Set (Euclidean d)),
      IsOpen U ∧ x.val ∈ U ∧ IsSemialgebraic U ∧ IsOpen V ∧ IsSemialgebraic V ∧
      ∃ e : (M ∩ U : Set (Euclidean n)) ≃ V, IsNashDiffeomorphism e

def PolynomialRestrictions : Prop :=
  ∀ {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (p : Fin m → MvPolynomial (Fin n) ℝ) (hp : MapsTo (polynomialMap p) M N),
    IsAffineNashManifold M → IsAffineNashManifold N →
    IsNashMap (fun x : M => (⟨polynomialMap p x.val, hp x.property⟩ : N))

def Products : Prop :=
  ∀ {n m p q : ℕ}
    {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    {P : Set (Euclidean p)} {Q : Set (Euclidean q)}
    (f : M → P) (g : N → Q),
    IsNashMap f → IsNashMap g → IsNashMap (cartesianMap f g)

def Compositions : Prop :=
  ∀ {n m p : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    {P : Set (Euclidean p)} (f : M → N) (g : N → P),
    IsNashMap f → IsNashMap g → IsNashMap (g ∘ f)

def Inverses : Prop :=
  ∀ {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)} (e : M ≃ N),
    IsNashMap e → IsAnalyticMap e.symm → IsNashMap e.symm

end Specs.GEO13_D01_01
