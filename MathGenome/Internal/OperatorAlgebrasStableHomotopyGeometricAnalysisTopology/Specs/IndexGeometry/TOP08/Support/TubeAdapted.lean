import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Tubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Subdivision

noncomputable section
namespace IndexGeometry.TOP08.TubeAdaptedSpec
open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeSpec P202.Cellular
open Set Structures SimpleSpec Subdivision
open scoped ContDiff

variable {M : Manifold} {m k : ℕ} (a : Fin m → Tube M (k+1) (k+1))

/-- In the actual sphere times disk coordinates, every closed simplex in
the indicated subset is regularly smoothly parametrized. The two sphere
factors on the seam use their usual inclusions in Euclidean space. -/
def ProductSmooth {V : Type} {K : Structures.Complex V} (h : Triangulation K M)
    (D : Set M) : Prop :=
  ∀ s ∈ K.faces, (∀ y : ↥(realization K), y.val ∈ faceSet s → h y ∈ D) →
    ∀ x : ↥(realization K), x.val ∈ faceSet s →
    let r := fun y : ↥(realization K) => fun i : ↥s => y.val i.val
    ∃ i : Fin m, ∃ U : Set (↥s → ℝ), IsOpen U ∧ r x ∈ U ∧
      ∃ g : (↥s → ℝ) → E (k+1) × E (k+1), ContDiffOn ℝ ∞ g U ∧
        Set.InjOn (fderiv ℝ g (r x)) {w | ∑ j, w j = 0} ∧
        ∀ y : ↥(realization K), y.val ∈ faceSet s → r y ∈ U →
          ∃ p : Face (k+1) (k+1), attach (a i) p = h y ∧ g (r y) = (p.1.val,p.2.val)

structure Adapted where
  pair : SmoothPair M (bd M)
  finite : letI := pair.cw
           Finite (Σ n, Cell M n)
  U : letI := pair.cw
      Subcomplex M
  S : letI := pair.cw
      Subcomplex M
  V : letI := pair.cw
      Subcomplex M
  tube_eq : letI := pair.cw
            U.carrier = unionTubes a
  seam_eq : letI := pair.cw
            S.carrier = seam a
  exterior_eq : letI := pair.cw
                V.carrier = exterior a
  cover : letI := pair.cw
          U.carrier ∪ V.carrier = univ
  overlap : letI := pair.cw
            U.carrier ∩ V.carrier = S.carrier
  boundary : letI := pair.cw
             pair.sub.carrier ⊆ V.carrier
  separate : letI := pair.cw
             Disjoint pair.sub.carrier U.carrier
  compare : ∀ P : SmoothPair M (bd M), Preserves P pair (ContinuousMap.id M)
  tubeSmooth : ProductSmooth a pair.h (unionTubes a)
  seamSmooth : ProductSmooth a pair.h (seam a)

def adapted : Prop :=
  TubeSpec.pieces → ∀ {M : Manifold} [CompactSpace M] {m k : ℕ},
    2 ≤ k → M.dim = 2*k+1 → ∀ a : Fin m → Tube M (k+1) (k+1),
    Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2) →
    Nonempty (Adapted a)

end IndexGeometry.TOP08.TubeAdaptedSpec
