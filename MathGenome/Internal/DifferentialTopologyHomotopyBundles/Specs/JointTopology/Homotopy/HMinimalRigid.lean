import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_11

noncomputable section
namespace JointTopology.Homotopy.HMinimalRigid
open PL
universe u v

/-- In degree n the lower algebra accounts for all nonlinear terms.
In degree zero this also removes the scalars. -/
def lowerPart (A : CDGA) (n : ℕ) : Submodule ℚ (A.grade n) :=
  (Algebra.adjoin ℚ {a : A | ∃ i < n, a ∈ A.grade i}).toSubmodule.comap
    (A.grade n).subtype

def rigiditySpec : Prop :=
  ∀ {A : CDGA.{u}} {B : CDGA.{v}}, Minimal A → Minimal B →
  ∀ f : CDGA.Hom A B, f.IsQuasiIso →
  (∃ g : CDGA.Hom B A, Function.LeftInverse g.toAlgHom f.toAlgHom ∧
    Function.RightInverse g.toAlgHom f.toAlgHom) ∧
  ∀ n, ∃ e : ((A.grade n) ⧸ lowerPart A n) ≃ₗ[ℚ] ((B.grade n) ⧸ lowerPart B n),
    ∀ x : A.grade n, e ((lowerPart A n).mkQ x) =
      (lowerPart B n).mkQ ⟨f.toAlgHom x, f.graded x.property⟩

end JointTopology.Homotopy.HMinimalRigid
