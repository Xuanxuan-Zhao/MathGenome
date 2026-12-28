import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HUniversalPrimitive
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTwist

noncomputable section
universe u
namespace JointTopology.Homotopy.HHirschDisk.Spec
open HUniversalPrimitive.Spec HCG.Spec HPrism.Spec PL Twist
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
  {E D : Type u} [TopologicalSpace E] [TopologicalSpace D]
  {ι : Type} {m : ℕ}

def incl (A : Set E) : C(↥A,E) := ⟨Subtype.val, continuous_subtype_val⟩
def relative (A : Set E) := LinearMap.ker (pull P (incl A)).toAlgHom.toLinearMap

/-- The given generator images on a fiber are closed and their monomials
give exactly its cohomology, expressed on cycle representatives. -/
def FreeOnFiber (p : C(E,D)) (x : D) (j : Lambda (V ι m) →ₐ[ℚ] Alg P E) : Prop :=
  let A := {e | p e = x}
  let f := (pull P (incl A)).toAlgHom.comp j
  (∀ v, (Alg P ↥A).d (f v) = 0) ∧
    IsoH 0 (Alg P ↥A).d f.toLinearMap ⊤ ⊥ ⊤ ⊥

/-- Local comparison for the pulled-back fibration. Both tensor presentations
and the restriction are arbitrary, with restriction acting identically on letters. -/
def diskComparison : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {D E : Type u} [TopologicalSpace D] [TopologicalSpace E] [Generated D] [Generated E]
    (n : ℕ) (e : D ≃ₜ Cube n) (p : C(E,D)), C1_5.Spec.IsHurewiczFibration.{u,u,u} p →
    ∀ (x : D) (ι : Type) [Fintype ι] (r : ℕ) (ω : ι → Form P D (r+2)),
    (∀ i, (Alg P D).d (ω i).val = 0) →
    let A := e ⁻¹' HTransport.Spec.bd n
    let t := pull P (incl A)
    ∀ (U : Extension (Alg P D) (r+1) ω)
      (L : Extension (Alg P ↥A) (r+1) (fun i => res P (incl A) _ (ω i)))
      (R : CDGA.Hom U.T L.T) (F : CDGA.Hom U.T (Alg P E)),
    (∀ a, R.toAlgHom (U.l.toAlgHom a) = L.l.toAlgHom (t.toAlgHom a)) →
    (∀ v, R.toAlgHom (U.j v) = L.j v) →
    (∀ a, F.toAlgHom (U.l.toAlgHom a) = (pull P p).toAlgHom a) →
    FreeOnFiber P p x (F.toAlgHom.comp U.j) →
    let K := LinearMap.ker R.toAlgHom.toLinearMap
    let W := relative P (p ⁻¹' A)
    (∀ z ∈ K, F.toAlgHom z ∈ W) ∧
      IsoH U.T.d (Alg P E).d F.toAlgHom.toLinearMap K ⊥ W ⊥

end JointTopology.Homotopy.HHirschDisk.Spec
