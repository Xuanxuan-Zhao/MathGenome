import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ConnectiveK

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.KuStableProductSpec
open OrthogonalSpec ConfigurationSpec ConnectiveSpec AssemblySpec

variable (a : Action) (v : IsSpectrum (diagram a))

def Representatives : Prop :=
  ∀ n : ℕ, ∃ e : Spaces.pi (n+1) (level 1) ≃ PiK a v n,
    (∀ p q, e (p*q) = e p + e q) ∧
    ∀ (g : Rep n) z, Lift a v n g z ↔ e (Quotient.mk' g) = z

def Stages : Prop :=
  ∀ n : ℕ, ∃ e : Spaces.pi (n+2) (level 2) ≃ PiK a v n,
    (∀ p q, e (p*q) = e p + e q) ∧
    ∀ (g : CubicalLoop (n+2) (level 2)) z, Stage a v n g z ↔ e (Quotient.mk' g) = z

abbrev Products := ∀ i j : ℕ, PiK a v i →+ PiK a v j →+ PiK a v (i+j)

def Formula (m : Mult a v) (M : Products a v) : Prop :=
  ∀ i j g k x y, Lift a v i g x → Lift a v j k y →
    ∃ b : CubicalLoop (i+j+2) (level 2), Stage a v (i+j) b (M i j x y) ∧
      ∀ w : Fin (i+j) → I, ∀ s t : I,
        b (Fin.snoc (Fin.snoc w t) s) = m.pair 1 1
          (g (Fin.snoc (fun r => w (Fin.castAdd j r)) s))
          (k (Fin.snoc (fun r => w (Fin.natAdd i r)) t))

def Associative (M : Products a v) : Prop :=
  ∀ i j k : ℕ, ∀ x y z,
    cast (congrArg (fun n : ℕ => PiK a v n) (Nat.add_assoc i j k)) (M (i+j) k (M i j x y) z) =
      M i (j+k) x (M j k y z)

def Laws : Prop :=
  ∀ (a : Action) (v : IsSpectrum (diagram a)) (m : Mult a v),
    Models a → (∀ i j x y, atLabel (m.pair i j x y) = productAt x y) →
    (∀ n, 0 < n → JointTopology.Homotopy.HPi.Spec.weakEquivalence
      (adjoint ((spectrum a v).obj.structureMap n)).hom) →
    Representatives a v → Stages a v →
    ∃ M : Products a v, Formula a v m M ∧ Associative a v M

end IndexGeometry.TOP05.KuStableProductSpec
