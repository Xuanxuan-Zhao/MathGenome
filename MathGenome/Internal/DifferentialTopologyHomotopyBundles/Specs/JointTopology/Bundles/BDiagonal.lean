import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BNormalOrder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Orientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDiagonal
noncomputable section
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.SingularChains
  P202Specs.CompactOrientation SmoothManifolds ModelData AtlasData TangentData
  BundleOperationsData AbstractTubularData OrientationData
namespace JointTopology.BDiagonalSpec
open EmbeddingSpec ThomSpec BundleOrientationSpec BOrientationSpec NormalOrderSpec
  LocalSystems OrientationSpec
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
def signsType : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (d : ℕ), Module.finrank ℝ X = d → Even d →
    (-1 : ℤ)^(d*d) = 1 ∧
    (∃ L : X ≃ₗ[ℝ] X, (∀ v w, L (v-w) = w-v) ∧ (LinearEquiv.det L).val = 1) ∧
    ∃ A : (X × X) ≃ₗ[ℝ] (X × X), (∀ u z, A (u,z) = (u,u+z)) ∧
      (LinearEquiv.det A).val = 1

variable {M : Type} [TopologicalSpace M] {d : ℕ}
def diag (M : Type) [TopologicalSpace M] : C(M,M × M) :=
  ⟨fun x => (x,x), continuous_id.prodMk continuous_id⟩
abbrev coc (R : Type) [CommRing R] (M : Type) [TopologicalSpace M] :=
  Z (X := TopCat.of M) (constLine R M)
def ev {R : Type} [CommRing R] {X : TopCat.{0}} {n : ℕ}
    (f : Simplex X n → R) (c : Chains R X n) : R := c.sum fun s r => r * f s

def pairings (D : coc ℚ (M × M) d) (x : M) (z : Chains ℚ (TopCat.of M) d)
    (p : cycles ℚ (P202Specs.LocalOrientation.localPair M x) (constLine ℚ M) d) : Prop :=
  let f := TopCat.ofHom (ContinuousMap.fst : C(M × M,M))
  let g := TopCat.ofHom (ContinuousMap.snd : C(M × M,M))
  let pull := fun (h : TopCat.of (M × M) ⟶ TopCat.of M) (k : ℕ)
    (a : Cochain (X := TopCat.of M) (constLine ℚ M) k) =>
      CupCapSpec.restrictAlong h (A := constLine ℚ M) a
  let integrate := fun (a : Cochain (X := TopCat.of (M × M)) (constLine ℚ (M × M)) d) =>
    ev (R := ℚ) (left (X := TopCat.of (M × M)) (constLine ℚ (M × M)) rfl a D.val.val) (DiskSpec.cross ℚ z z)
  integrate (pull f d p.val.val) = 1 ∧
  ∀ k l (h : k+l=d) (a : coc ℚ M k) (b : coc ℚ M l),
    integrate (left (X := TopCat.of (M × M)) (constLine ℚ (M × M)) h (pull f k a.val.val) (pull g l b.val.val)) =
      ev (R := ℚ) (left (X := TopCat.of M) (constLine ℚ M) h a.val.val b.val.val) z

variable {S : Manifold d .euclidean M} {P : Manifold (d+d) .euclidean (M × M)}
  (N : NormalBundle S P (diag M)) (D : Comparison.Presentation (normalBundle N))
  (O : BOrientationSpec.Orientation D.V) (g : ∀ x, H D.V x)
  (t : constLine ℤ M ≅ O.system) (hp : 0 < D.V.rank)
def pushEuler (R : Type) [CommRing R] (a : coc R (M × M) d) : Prop :=
  let L := constLine R (M × M)
  (∃ G, SelfIntersectionSpec.normalConstruction (diag M) L N D O G ∧
    ∃ u, unitValues (diag M) N R D O g u ∧
      HEq (G 0 (Submodule.Quotient.mk u)) (Submodule.Quotient.mk a : EulerSpec.ordinary R (M × M) d)) ∧
  ∃ b : coc R M d, b.val.val = CupCapSpec.restrictAlong (TopCat.ofHom (diag M)) (A := L) a.val.val ∧
    HEq (Submodule.Quotient.mk b : EulerSpec.ordinary R M d) (EulerSpec.orientedEuler D.V O R hp t)

def quot (x : M) (v : TangentSpace P (diag M x)) : NormalFiber N x :=
  QuotientData.quotientProjection (E := fun y => TangentSpace P (diag M y))
    (fun y => LinearMap.range (N.differential y)) x v

def identified (s : SignedCharts S) : Prop :=
  ∃ e : ∀ x, TangentSpace S x ≃ₗ[ℝ] D.V.E x,
    (letI := N.sourceRealization.space.topology
     Comparison.Identifies N.sourceRealization.space.bundle D.V e) ∧
    (∀ x, ∃ E, OrientationProductData.IsProductDifferential S S P (x,x) E ∧
      (∀ u, E (N.differential x u) = (u,u)) ∧
      ∀ v : TangentSpace P (diag M x), D.e x (quot N x v) = e x ((E v).2 - (E v).1)) ∧
    ∀ (c : P202Specs.LocalOrientation.Chart d M) (hc : c ∈ S.smoothStructure.val) (x : c.source), ∃ b : DiskSpec.E d ≃L[ℝ] D.V.E x.val,
      (∀ v, b v = e x.val ((N.sourceTangent.fiberCoordinates.equiv c hc x.val x.property).symm
        (OrientationSpec.frame d v))) ∧
      ∃ a, LinearSignSpec.Oriented ℤ b (unitSign (s.sign c hc x)) a ∧ HEq a (g x.val)

def diagonalType : Prop :=
  ∀ {d : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (S : Manifold d .euclidean M) (o : DetData.SmoothOrientation S), 0 < d → Even d →
    ∃ (P : Manifold (d+d) .euclidean (M × M)), Diagonal.Product S S P ∧
    IsSmoothEmbedding S P (diag M) ∧ IsClosed (Set.range (diag M)) ∧
    ∃ (N : NormalBundle S P (diag M)) (D : Comparison.Presentation (normalBundle N))
      (O : BOrientationSpec.Orientation D.V) (g : ∀ x, H D.V x)
      (t : constLine ℤ M ≅ O.system) (hp : 0 < D.V.rank) (s : SignedCharts S)
      (q : P202Specs.LocalOrientation.Orientation ℚ (P202Specs.LocalOrientation.forgetSmooth S)),
      D.V.rank = d ∧ RepresentsSignedCharts o.val s ∧ Matches ℚ s q.val ∧
      identified N D g s ∧ LocalChoice D.V g ∧
      (∀ x, t.hom.app ⟨x⟩ (1 : ℤ) = O.fiber x (g x)) ∧
      ∃ (a : coc ℤ (M × M) d) (b : coc ℚ (M × M) d),
        pushEuler N D O g t hp ℤ a ∧ pushEuler N D O g t hp ℚ b ∧
        (∀ σ, (b.val.val σ : ℚ) = (Int.castRingHom ℚ) (a.val.val σ)) ∧
        (∀ σ, inside (supportPair (diag M)) σ → (a.val.val σ : ℤ) = 0) ∧
        ∀ x : M, ∃ p : cycles ℚ (P202Specs.LocalOrientation.localPair M x) (constLine ℚ M) d,
          (∀ σ, p.val.val σ = b.val.val (Top03Specs.LocalSingular.postcompose
            (TopCat.ofHom (⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩ : C(M,M × M))) σ)) ∧
          (∀ c, DiskSpec.Represents ℚ (P202Specs.LocalOrientation.localPair M x) c (q.val x) → ev (R := ℚ) p.val.val c = 1) ∧
          ∀ (z : Chains ℚ (TopCat.of M) d) (u : P202Specs.LocalOrientation.SupportedGroup ℚ M Set.univ d),
            DiskSpec.Represents ℚ (P202Specs.LocalOrientation.supportedPair M Set.univ) z u →
            HasLocalValues ℚ q.val Set.univ u → pairings b x z p
end JointTopology.BDiagonalSpec
