import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMAssembly

open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.EMHomologyRigiditySpec
open Cohomology (CW IsObject)
open EMAssemblySpec
universe u

def rigid : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (U : Homology.Theory.{u})
    (e : ∀ j X, U.H j X ≃+ ordinary A j X), ordinaryModel A U e →
    (∀ (m : ℕ) (X : CW.{u}) (g : X.val ≃ₜ LinearizeSpec.S.{u} m),
      g X.val.point = (LinearizeSpec.S m).point →
      ∀ j : ℤ, j ≠ (m : ℤ) → Subsingleton (U.H j X)) →
    ∀ (n : ℕ) (h : IsObject (LinearizeSpec.S.{u} n))
      (a : ∀ X, U.H (n : ℤ) X ≃+ U.H (n : ℤ) X),
      (∀ {X Y : CW.{u}} (f : BasedMap X.val Y.val) (x : U.H n X),
        a Y (U.push n f x) = U.push n f (a X x)) →
      (∀ z, a ⟨LinearizeSpec.S n,h⟩ z = z) →
      ∀ X x, a X x = x

end IndexGeometry.TOP05.EMHomologyRigiditySpec
