import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_A1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PairedCrossSigns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BeltCancellation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_9

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.BeltSignSpec
open Geometry JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.LocalDegree JointTopology.ChartSignSpec JointTopology.Surgery.Whitehead
open scoped Manifold ContDiff

variable {d : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
abbrev Low (T : TwoLayer C 2) := {m // m ∈ T.lower.marks}
abbrev High (T : TwoLayer C 2) := {m // m ∈ blocks T.upper}

def core (T : TwoLayer C 2) (φ : ReorderData.Lower.LevelPath T.middle)
    (a : High T) (x : Surface 2) :=
  φ.act 1 (a.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))

def contact (T : TwoLayer C 2) (c : Surface 2 → T.middle.X) (b : Low T) (x : Surface 2) :=
  T.lower.outgoing.map (c x) ∈ b.val.2 '' belt 2 (d+1-2)

def reads (T : TwoLayer C 2) (c : Surface 2 → T.middle.X) (b : Low T)
    (f : Surface 2 → E 2) :=
  ∀ x r, T.lower.outgoing.map (c x) = b.val.2 r → f x = r.1.val

def regular (f : Surface 2 → E 2) (x : Surface 2) : Prop :=
  let g := f ∘ (PairedSignSpec.round 2).symm
  let p := PairedSignSpec.round 2 x
  ContMDiffAt 𝓘(ℝ,E 2) 𝓘(ℝ,E 2) 1 g p ∧
    Function.Surjective (mfderiv 𝓘(ℝ,E 2) 𝓘(ℝ,E 2) g p)

def opposite (f : Surface 2 → E 2) (x z : Surface 2) : Prop :=
  ∃ (w : PairedSignSpec.DiskGen 2)
    (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (2+1)))),
    IsGenerator ℤ w ∧
    let v := absoluteToSupported ℤ (Surface 2) 2 (connecting e (↑(2+1 : ℕ)) 2 (by simp) w)
    ∃ (α : Chart 2 x) (β : Chart 2 z) (t u : ℤˣ) (R S : E 2 ≃L[ℝ] E 2),
      Signed ℤ α t (restrictPoint ℤ (mem_univ x) 2 v) ∧
      Signed ℤ β u (restrictPoint ℤ (mem_univ z) 2 v) ∧
      Germ (f ∘ α.e) R ∧ Germ (f ∘ β.e) S ∧
      t.val * LinearSignSpec.sign R = -(u.val * LinearSignSpec.sign S)

def compare : Prop :=
  ∀ (B : IncomingManifold) (D : HCobordism B), 5 ≤ B.M.dim →
  ∀ (L N : HandleData.Closed.{0} B.M.dim) (C : Cobordism L N)
    (T : TwoLayer C 2) (a : B.M → L.X) (b : D.val.M₁ → N.X) (f : D.val.W → C.W.X),
    IsDiffeomorphism B.M.presentation L.smooth a →
    IsDiffeomorphism D.val.M₁.presentation N.smooth b →
    IsDiffeomorphism D.val.W.presentation C.W.smooth f →
    f ∘ D.val.incoming.incl = C.incoming.map ∘ a →
    f ∘ D.val.outgoing.incl = C.outgoing.map ∘ b →
  ∀ (M : GEO12.Manifold), M.dim = B.M.dim → M.model.boundary M = ∅ →
  ∀ (e : T.middle.X ≃ₜ M),
    (∀ {n : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
      (p : s → T.middle.X) (x : s), charts T.middle.smooth s p x ↔
        charts M.presentation s (e ∘ p) x) →
  ∀ (φ : ReorderData.Lower.LevelPath T.middle) (i : High T) (j : Low T)
    (A : Belt.Sphere M 2) (F : Belt.Sphere M (B.M.dim-2))
    (u : A.domain ≃ₜ Surface 2) (v : F.domain ≃ₜ ↥(belt 2 (B.M.dim+1-2))),
    let c := core T φ i
    (∀ y, A.incl y = e (c (u y))) →
    (∀ y, T.lower.outgoing.map (e.symm (F.incl y)) = j.val.2 (v y).val) →
    (∀ x, contact T c j x → ∃ g, reads T c j g ∧ regular g x) →
    (∀ y, PositionSpec.transverse A.domain M A.incl F.toStratum y) ∧
    ∀ x z, x ≠ z → contact T c j x → contact T c j z →
      ∀ g, reads T c j g → opposite g x z →
        ∃ (o : GEO12.Orientation M) (s : ℝ),
          Belt.Crossing o A F (e (c x)) s ∧ Belt.Crossing o A F (e (c z)) (-s)

end IndexGeometry.TOP08.BeltSignSpec
