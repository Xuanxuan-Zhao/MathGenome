import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PTCollapse
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeSmoothing

/-! The transverse-inverse-image direction of Pontryagin–Thom over a point. -/

namespace JointGeometry.PT.Specs

open JointGeometry.PTCollapse.Specs JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open JointGeometry.UniversalBundle JointGeometry.RelativeSmoothing
open _root_.Specs.JointGeometry.GEO13_Bordism (onePiece HasBordism)
open SmoothManifolds.ModelData (Euclidean)
open Set Matrix
open scoped unitInterval ContDiff Matrix.Norms.Elementwise

noncomputable section

/-- Affine coordinates on the unit-extent cube, extended by clamping at the faces. -/
def toCube {q : ℕ} (x : Euclidean q) : Fin q → I :=
  fun i => Set.projIcc 0 1 zero_le_one ((x i + 1) / 2)

def coordinateMap {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N))
    (x : Euclidean q) : ThomCoordinates N :=
  coordinates (f (toCube x))

/-- The vector coordinate has the same derivative as the unscaled fiber
coordinate at every zero, since the scaling is 1 there. -/
def normalDerivative {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N))
    (x : Euclidean q) : Euclidean q →L[ℝ] (Fin N → ℝ) :=
  fderiv ℝ (fun p => (coordinateMap f p).2.2) x

def zeroLocus {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N)) : Set (Euclidean q) :=
  cubePoint 1 '' (f ⁻¹' zeroSection n N)

/-- Smoothness in the finite open disk bundle near the zeros and surjectivity
of the derivative onto its vertical fiber at each zero. -/
def IsTransverse {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N)) : Prop :=
  ∃ V : Set (Euclidean q), IsOpen V ∧ zeroLocus f ⊆ V ∧
    (∀ x ∈ V, (∀ i, |x i| < 1) ∧ f (toCube x) ≠ basepoint onSphere) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateMap f) V ∧
    ∀ x ∈ zeroLocus f, ∃ p : Disk n (Fin N),
      p.val.val.2 = 0 ∧ f (toCube x) = diskClass onSphere p ∧
      LinearMap.range (normalDerivative f x).toLinearMap = plane p.val.val.1

/-- A transverse finite stage lift and its actual embedded inverse image.
The kernel condition specifies the smooth submanifold tangent spaces. -/
structure TransverseLift {d n : ℕ} (f : CubicalLoop (d + n) (thomStage n)) where
  ambientDim : ℕ
  loop : CubicalLoop (d + n) (finiteThomStage n ambientDim)
  lifts : ∀ x, finiteToUniversalThom n ambientDim (loop x) = f x
  transverse : IsTransverse loop
  preimage : Embedded d n
  carrier_eq : preimage.carrier = zeroLocus loop
  tangent_eq : ∀ x : preimage.carrier,
    JointGeometry.Smooth.ambientTangent preimage.manifold Subtype.val x =
      LinearMap.ker (normalDerivative loop x.val).toLinearMap

/-- Any based map has a transverse representative in a finite stage. -/
def transverseRepresentativeType : Prop :=
  ∀ {d n : ℕ} (f : CubicalLoop (d + n) (thomStage n)),
    ∃ g : CubicalLoop (d + n) (thomStage n),
      GenLoop.Homotopic f g ∧ Nonempty (TransverseLift g)

/-- Relative transversality gives bordism of the actual inverse images of
homotopic representatives, also comparing different finite ambient dimensions. -/
def homotopyInvarianceType : Prop :=
  ∀ {d n : ℕ} {f g : CubicalLoop (d + n) (thomStage n)}
    (F : TransverseLift f) (G : TransverseLift g),
    GenLoop.Homotopic f g →
    HasBordism d (onePiece F.preimage.manifold) (onePiece G.preimage.manifold)

/-- The based suspension followed by adjoining the trivial normal line
preserves the inverse-image bordism class. -/
def suspensionInvarianceType : Prop :=
  ∀ {d n : ℕ} (maps : StructureMaps), UsesLineStabilization maps →
    ∀ {f : CubicalLoop (d + n) (thomStage n)}
      {g : CubicalLoop (d + (n + 1)) (thomStage (n + 1))}
      (F : TransverseLift f) (G : TransverseLift g),
      GenLoop.Homotopic (mapLoop (maps n) (suspendLoop f)) g →
      HasBordism d (onePiece F.preimage.manifold) (onePiece G.preimage.manifold)

/-- The collapse from the original embedded manifold can be represented by
a transverse lift whose inverse image is diffeomorphic to that manifold. -/
def collapseRecoveryType : Prop :=
  ∀ {d n : ℕ} {E : Embedded d n} {f : CubicalLoop (d + n) (thomStage n)},
    IsEmbeddedCollapse E f →
    ∃ g : CubicalLoop (d + n) (thomStage n), GenLoop.Homotopic f g ∧
      ∃ G : TransverseLift g, IsRealization G.preimage (onePiece E.manifold)

/-- Deform the transverse map to a collapse on its own normal tube. The
classifying map is its value along the zero section. The straight-line
fiberwise comparison uses injective maps into the same tautological plane,
from the normal derivative to its isometric representative. -/
def normalFormType : Prop :=
  ∀ {d n : ℕ} {f : CubicalLoop (d + n) (thomStage n)} (F : TransverseLift f),
    ∃ (G : GaussMap F.preimage) (U : Placement F.preimage) (A : NormalMap G F.ambientDim)
      (g : CubicalLoop (d + n) (thomStage n)),
      U.extent = 1 ∧ IsCollapse U A g ∧ GenLoop.Homotopic f g ∧
      ∀ x : F.preimage.carrier,
        (∃ p : Disk n (Fin F.ambientDim),
          p.val.val.1 = A.classifying x ∧ p.val.val.2 = 0 ∧
          F.loop (toCube x.val) = diskClass onSphere p) ∧
        ∀ t : I,
          let D : JointGeometry.Smooth.normalFiber F.preimage.manifold Subtype.val x →
              (Fin F.ambientDim → ℝ) :=
            fun v => (1 - (t : ℝ)) • normalDerivative F.loop x.val v.val +
              (t : ℝ) • (A.matrix x *ᵥ v.val)
          Function.Injective D ∧ Set.range D = (plane (A.classifying x) : Set _)

/-- The geometric inverse is additive and inverts the existing collapse
homomorphism. Its value on each transverse representative is fixed by the
actual inverse-image manifold. -/
def pontryaginThomType : Prop :=
  ∀ (d : ℕ) (maps : StructureMaps) (hm : UsesLineStabilization maps),
    ∃ inv : stablePi (thomSpectrum maps) (d : ℤ) ≃+ JointGeometry.Bordism.N d,
      (∀ x, inv.symm x = PTCollapse.collapseHom d maps hm x) ∧
      ∀ (n : ℕ) (hn : tailStart (d : ℤ) ≤ n)
        (f : CubicalLoop (d + n) (thomStage n)) (F : TransverseLift f),
        ∀ A : _root_.Specs.JointGeometry.GEO13_Bordism.Representative d,
          IsRealization F.preimage A.manifold →
          inv (stableClass maps hn f) = JointGeometry.Bordism.classOf A

def stablePiAddSelfType : Prop :=
  ∀ (d : ℕ) (maps : StructureMaps), UsesLineStabilization maps →
    ∀ x : stablePi (thomSpectrum maps) (d : ℤ), x + x = 0

end

end JointGeometry.PT.Specs
