import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFormsLayers
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HIntegrate

noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace JointTopology.Homotopy.Compare
open PL PL.Integration Layers SimpCochain
universe u
variable {S : SimplexSystem} (P : PolynomialForms.{u} S)

def df (q : ℕ) (K : SSet.{u}) : Forms P q K →ₗ[ℚ] Forms P (q+1) K where
  toFun a := ⟨(P.obj K).A.d a.val, (P.obj K).A.degree a.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

abbrev Transform := ∀ (q : ℕ) (K : SSet.{u}), Forms P q K →ₗ[ℚ] NC q K
abbrev Differential := ∀ (q : ℕ) (K : SSet.{u}), NC q K →ₗ[ℚ] NC (q+1) K

/-- Exactness of the mapping cone, beginning with forms in degree zero.
R and T select either all elements or the kernels of restriction. -/
def ExactCone (F : Transform P) (d : Differential.{u}) (K : SSet.{u})
    (R : ∀ q, Forms P q K → Prop) (T : ∀ q, NC q K → Prop) : Prop :=
  (∀ a, R 0 a → df P 0 K a = 0 → F 0 K a = 0 → a = 0) ∧
  (∀ x y, R 1 x → T 0 y → df P 1 K x = 0 → F 1 K x = d 0 K y →
    ∃ a, R 0 a ∧ df P 0 K a = x ∧ F 0 K a = y) ∧
  ∀ q x y, R (q+2) x → T (q+1) y → df P (q+2) K x = 0 →
    F (q+2) K x = d (q+1) K y →
    ∃ a b, R (q+1) a ∧ T q b ∧ df P (q+1) K a = x ∧ F (q+1) K a - d q K b = y

def comparison : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S) (I : Integral S), Laws S I →
  ∃ (F : Transform P) (d : Differential.{u}),
    (∀ q K a x, (F q K a).val.val x = I q (((P.obj K).ev ⦋q⦌ x).toAlgHom a.val)) ∧
    (∀ q K a, (d q K a).val = (complex (absSub K)).d q (q+1) a.val) ∧
    (∀ q K a, F (q+1) K (df P q K a) = d q K (F q K a)) ∧
    (∀ {L K} (i : L ⟶ K) q a, F q L (fp P q i a) = cp q i (F q K a)) ∧
    (∀ K, ExactCone P F d K (fun _ _ => True) (fun _ _ => True)) ∧
    ∀ {L K} (i : L ⟶ K) [Mono i], Function.Surjective (P.pull i).toAlgHom ∧
      ExactCone P F d K (fun q a => fp P q i a = 0) (fun q a => cp q i a = 0)
end JointTopology.Homotopy.Compare
