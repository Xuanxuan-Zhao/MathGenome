import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHirschLayer

noncomputable section
universe u
namespace JointTopology.Homotopy.C5_14.Spec
open P202.Cellular HCG.Spec HUniversalPrimitive.Spec HUniversal.Spec
open HReplacements.Spec PL PL.Integration Twist HHirschDisk.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Freeness on the dual classes, in polynomial representatives via 5.13.
The model and all closed representatives of the indicated classes are arbitrary. -/
def FreeEM {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S)
    (h : Hure.{u}) {W : Type u} [AddCommGroup W] [Module ℚ W]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)) (r : ℕ) : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] [CWStructure Z] [PathConnectedSpace Z]
    (N : HUniversal.Spec.Model W r Z) (a : ι → Form P Z (r+1)),
    dual P J b h N a →
    ∀ j : Lambda (V ι (r+1)) →ₐ[ℚ] Alg P Z,
    (∀ i, j (letterAt (r+1) i) = (a i).val) →
    IsoH 0 (Alg P Z).d j.toLinearMap ⊤ ⊥ ⊤ ⊥

/-- We only need path connectedness of the base. -/
def principalStages : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S), Laws S J →
  ∃ h : Hure.{u}, HUniversal.Spec.normalized h ∧
  ∀ (W : Type u) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (ι : Type) [Fintype ι] (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ))
    (r : ℕ) (Y : Type u) [TopologicalSpace Y] [CWStructure Y]
    (M : HUniversal.Spec.Model W (r+1) Y),
    ∃ _ : PathConnectedSpace Y,
    (∃ α, dual P J b h M α) ∧
    (FreeEM P J h b r →
    ∀ (B : Type u) [TopologicalSpace B] [Generated B] [PathConnectedSpace B],
    (∃ (C : Type u) (_ : TopologicalSpace C) (_ : CWStructure C),
      Nonempty (ContinuousMap.HomotopyEquiv C B)) →
    ∀ (k : C(B,Y)) (α : ι → Form P Y (r+2)), dual P J b h M α →
    ∀ (ω : ι → Form P B (r+2)),
    (∀ i, ∃ β : Form P B (r+1),
      (ω i).val = (pull P k).toAlgHom (α i).val + (Alg P B).d β.val) →
    ∃ (p : C(hofib k M.point,B)) (q : C(hofib k M.point,Paths M.point))
      (s : C(Paths M.point,Y)) (D : Extension (Alg P B) (r+1) ω)
      (F : CDGA.Hom D.T (Alg P (hofib k M.point)))
      (a : ι → Form P (hofib k M.point) (r+1)),
      (∀ z, p z = base k M.point z) ∧ (∀ z, q z = forgetBase k M.point z) ∧
      (∀ z, s z = start M.point z) ∧ F.IsQuasiIso ∧
      (∀ z, F.toAlgHom (D.l.toAlgHom z) = (pull P p).toAlgHom z) ∧
      (∀ i, F.toAlgHom (D.j (letterAt (r+1) i)) = (a i).val) ∧
      ∀ x, labelledFiber P J b h M p x q s a ∧ FreeOnFiber P p x (F.toAlgHom.comp D.j))

end JointTopology.Homotopy.C5_14.Spec
