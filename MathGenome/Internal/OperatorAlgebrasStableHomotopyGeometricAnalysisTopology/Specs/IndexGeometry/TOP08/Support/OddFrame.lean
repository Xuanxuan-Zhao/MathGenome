import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleImmersion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonomorphismObstruction

noncomputable section
open scoped Manifold ContDiff unitInterval
open Set IndexGeometry.GEO12
namespace IndexGeometry.TOP08.OddSpec
open TOP05.BordismSpec NormalSpec NormalMapSpec PDSpec MiddleSpec
open P202.Topology.MappingCylinder JointTopology.Homotopy.HRel.Spec

variable {j k : ℕ}
abbrev Sheet (j : ℕ) := ℝ × V j
abbrev Param (j : ℕ) := ℝ × Sheet j
abbrev Target (j : ℕ) := Sheet j × Sheet j

def Cutoff (θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x) ∧ Antitone θ ∧
  (∀ x, x ≤ 1 → θ x = 1) ∧ ∀ x, 4 ≤ x → θ x = 0

def sq (s : ℝ) (z : V j) := s^2 + ∑ i, z i ^ 2
def weight (θ : ℝ → ℝ) (R s : ℝ) (z : V j) :=
  θ (sq s z / R^2) / ((1+s^2) * ∏ i, (1+z i ^ 2))

def kink (θ : ℝ → ℝ) (R t : ℝ) (x : Sheet j) : Target j :=
  let a := weight θ R x.1 x.2
  ((x.1-2*t*x.1*a,x.2), (t*a,(t*x.1*a) • x.2))

/-- Drop the z block of the s column. Its z block vanishes, whereas
the z block of the other columns is the identity. -/
def column (θ : ℝ → ℝ) (R : ℝ) (p : Param j) : Param j :=
  let w := fderiv ℝ (kink θ R p.1) p.2 (1,0)
  (w.1.1,w.2)

def center (j : ℕ) : Param j := (1/2,0,0)

def localKink : Prop :=
  ∀ (j : ℕ) (θ : ℝ → ℝ), Cutoff θ → ∀ R : ℝ, 2 < R →
    ContDiff ℝ ∞ (fun p : Param j => kink θ R p.1 p.2) ∧
    (∀ (p : Param j), p.1 = 0 ∨ 4*R^2 ≤ sq p.2.1 p.2.2 →
      kink θ R p.1 p.2 = (p.2,0)) ∧
    (∀ (p : Param j) (v : Sheet j), (fderiv ℝ (kink θ R p.1) p.2 v).1.2 = v.2) ∧
    (∀ p : Param j, ¬ Function.Injective (fderiv ℝ (kink θ R p.1) p.2) ↔ p = center j) ∧
    column θ R (center j) = 0 ∧ DifferentiableAt ℝ (column θ R) (center j) ∧
    ∀ v : Param j, fderiv ℝ (column θ R) (center j) v = (-2*v.1,-v.2.1,(1/2 : ℝ) • v.2.2)

set_option maxHeartbeats 1600000
variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    (R : Representative (2*k) A) (S : Sphere k)

def Compares (hk : 3 ≤ k) (u : C(S.P,R.M)) (L : S.P → Columns R) : Prop :=
  ∃ J : I → ∀ x : S.P, Tangent S.P x →ₗ[ℝ] V R.b.ambient,
    Continuous (fun p : I × TangentBundle S.P.model S.P => J p.1 p.2.1 p.2.2) ∧
    (∀ t x, Function.Injective (J t x) ∧
      range (J t x) ⊆ range (derivative R.M R.b.emb (u x))) ∧
    (∀ x v, J 0 x v = L x (radial S hk x v 0)) ∧
    ∀ x v, J 1 x v = derivative R.M R.b.emb (u x) (mfderiv S.P.model R.M.model u x v)

/-- Flip the comparison for one sheet, retaining general position with the others. -/
def toggle : Prop :=
  ∀ {k : ℕ} (hk : 3 ≤ k), Odd k → ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    (R : Representative (2*k) A) (S : Sphere k) {n : ℕ} (u : Fin n → C(S.P,R.M)),
    Position S.P R.M (fun i => u i) → ∀ i,
    ∃ (v : C(S.P,R.M)) (h : (u i).Homotopy v),
      Position S.P R.M (fun l => Function.update u i v l) ∧
      (∀ y, h y ∈ R.M.model.interior R.M) ∧
      ∀ (F : Family R (I × S.P)), (∀ y, F.u y = h y) →
      ∀ L, Actual R F L →
      (Compares R S hk v (fun x => L (1,x)) ↔ ¬ Compares R S hk (u i) (fun x => L (0,x)))

def Framed (hk : 3 ≤ k) (F : Family R S.P) : Prop :=
  ∃ r, ∃ T : Triv R F r (fun _ _ => True), ∃ L H,
    Actual R F L ∧ Stable T L H ∧
    ∀ x v, L x (radial S hk x v 0) = derivative R.M R.b.emb (F.u x)
      (mfderiv S.P.model R.M.model F.u x v)

def framedRepresent : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k), Odd k → ∀ {X : TopCat.{0}} [ConnectedSpace X] {A : NormalSpec.Oriented X}
    (R : Representative (2*k) A) [ConnectedSpace R.M],
    relativeConnected k (range (bottom R.f)) →
    ∀ (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y] (p : C(Y,X)),
    IsCoveringMap p →
    let U := CoveringSpec.Pull R.f p
    let g : C(U,Y) := ⟨fun q => q.val.2, continuous_snd.comp continuous_subtype_val⟩
    ∀ (n : ℕ) (a : Fin n → Absolute (TopCat.of U) k),
    (∀ i, degreeOne (TopCat.ofHom g) (a i) 0) →
    ∃ (S : Sphere k) (c : Fin n → Core S.P U Y g),
      (∀ i, degreeOne (TopCat.ofHom (c i).u) S.z (a i)) ∧
      Position S.P R.M (fun i x => ((c i).u x).val.1) ∧
      ∀ i, Framed R S hk
        ⟨⟨fun x => ((c i).u x).val.1,continuous_fst.comp (continuous_subtype_val.comp (c i).u.continuous)⟩,
          p.comp (c i).disk, fun x => (congrArg p ((c i).rim x)).trans ((c i).u x).property.symm⟩
end IndexGeometry.TOP08.OddSpec
