import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_6

noncomputable section
open CategoryTheory SmoothManifolds ModelData OrientationData
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.EulerPoincare
namespace JointTopology.PoincareHopfSpec
open Indices DiskSpec DiskDegree LinearSignSpec TangentEulerSpec OrientationSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

/-- In a disk and frame the vertical linearization is the derivative of the
section coordinates at the zero. The two signs convert arbitrary coordinates
to the base and tangent fiber orientations. -/
def linearization {M : Type} [TopologicalSpace M] {V : VBundle ℝ M}
    {s : ∀ x, V.E x} {p : LocalChoice ℤ V.rank M} {U : Class V}
    {z : zeros V s} (L : OrientedDisk p U z) : Prop :=
  ∀ (g : E V.rank → E V.rank), (∀ y : D V.rank, g y.val = L.f.map y) →
    ∀ T : E V.rank ≃L[ℝ] E V.rank, HasFDerivAt g T.toContinuousLinearMap 0 →
    ∃ σ τ : ℤˣ,
      Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E V.rank)) σ ((H V.rank).map (intoLocal V.rank) L.a) ∧
      Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E V.rank)) τ ((H V.rank).map (intoLocal V.rank) L.b) ∧
      value L.f (fiberClass U L.toLocalDisk) L.a = σ.val * τ.val * sign T

/-- TOP06-4.7. Fix an oriented presentation of TM before quantifying over
all continuous vector fields. The local degree uses the disk model of 4.5. -/
def poincareHopfType : Prop :=
  ∀ {d : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : JointTopology.Manifold d .euclidean M) (o : DetData.SmoothOrientation S), 0 < d →
    ∃ (fin : HomologyFiniteType ℚ M) (c : SignedCharts S)
      (q : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth S)) (V : VBundle ℝ M)
      (O : BOrientationSpec.Orientation V) (g : ∀ x, BOrientationSpec.H V x)
      (t : BundleOrientationSpec.constLine ℤ M ≅ O.system) (hp : 0 < V.rank)
      (p : LocalChoice ℤ V.rank M) (u : SupportedGroup ℤ M Set.univ V.rank)
      (U : Class V) (C : P202Specs.CohomologyPairs.relativeCohomology ℤ ℤ
        (supportedPair M Set.univ) V.rank),
      V.rank = d ∧ RepresentsSignedCharts o.val c ∧ Matches ℤ c q.val ∧
      tangent c V g ∧ BundleOrientationSpec.LocalChoice V g ∧
      (∀ x, t.hom.app ⟨x⟩ (1 : ℤ) = O.fiber x (g x)) ∧
      HEq p q.val ∧ HasLocalValues ℤ p Set.univ u ∧
      (∃ e : ThomClassSpec.Lift V, (∀ x, BundleOrientationSpec.LiftCompatible V x (e x)) ∧
        ThomSpec.oriented V ℤ (fun x => e x (g x)) U) ∧
      Realizes (EulerSpec.orientedEuler V O ℤ hp t) C ∧
      (∀ w, Chains.relativePairing_value ℤ ℤ _ _ C w = eulerNumber V U w) ∧
      eulerNumber V U u = topologicalEuler M fin ∧
      ∀ s : ∀ x, V.E x, Continuous (fun x => (⟨x,s x⟩ : V.Total)) →
      IsDiscrete (zeros V s) →
      (zeros V s).Finite ∧
      (∀ (z : zeros V s) (W : Set M), IsOpen W → z.val ∈ W →
        ∃ L : OrientedDisk p U z, Function.Injective L.i.map ∧
          ∀ y : D V.rank, L.i.map y ∈ W) ∧
      (∀ [Fintype (zeros V s)] (L : ∀ z : zeros V s, OrientedDisk p U z),
        (∑ z, value (L z).f (fiberClass U (L z).toLocalDisk) (L z).a) = eulerNumber V U u) ∧
      ∀ (z : zeros V s) (L : OrientedDisk p U z), linearization L

end JointTopology.PoincareHopfSpec
