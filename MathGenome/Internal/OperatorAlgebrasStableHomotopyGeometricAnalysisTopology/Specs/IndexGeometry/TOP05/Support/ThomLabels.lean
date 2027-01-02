import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result4_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_9
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellTopology

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.ThomLabelSpec
open SpaceBridge Sequential ThomLevels

/-- The structure maps carry the label unchanged. -/
def labeled (E : SequentialSpectrum.{0}) (X : BasedSpace.{0})
    (d : ∀ n, BasedMap (suspension (smash (E.obj.stage n) X))
      (smash (E.obj.stage (n+1)) X)) : Prop :=
  ∀ n t x y, d n (suspMk _ t (smashPoint _ _ x y)) =
    smashPoint _ _ (E.obj.structureMap n (suspMk _ t x)) y

/-- Stable groups use the actual additive colimit of cubical homotopy groups.
For MU the even subsystem is cofinal by ThomLevels.evenComparison. -/
def comparison : Prop :=
  ∀ (X : TopCat.{0}) [CWStructure X], ∃ h : IsCGWH (Spaces.plus X),
    ∀ E : SequentialSpectrum.{0}, ∃ d, labeled E (Spaces.plus X) d ∧
      ∀ (P : TheoriesSpec.Presentation.{0}) (j : ℤ),
        Nonempty (TheoriesSpec.homology P E j X h ≅
          stablePi ⟨fun n => smash (E.obj.stage n) (Spaces.plus X),d⟩ j)

/-- Actual factorization through an embedded finite smash, for every compact
parameter space including a cylinder. Injectivity forces the unique lifts on
all prescribed subsets, in particular on both ends and the basepoint line. -/
def reduction : Prop :=
  ∀ {K : Type} [RCLike K] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
    {ev : ∀ r N, Frame K r N × JointTopology.Bundles.Frames.Std K r → T r N}
    (A : Tower K T ev), A.finiteReduction → ∀ (r : ℕ) (X : TopCat.{0}) [CWStructure X]
    (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
    (f : C(Y,smash (A.level r) (Spaces.plus X))),
    ∃ (N : ℕ) (B : Subcomplex X), B.IsFinite ∧
      ∃ i : BasedMap (smash (compactify (T r N)) (Spaces.plus (TopCat.of B.carrier)))
          (smash (A.level r) (Spaces.plus X)),
        Topology.IsEmbedding i.hom ∧
        (∀ a (x : B.carrier), i (smashPoint _ _ a (Sum.inl x)) =
          smashPoint _ _ ((A.U r).inc N a) (Sum.inl x.val)) ∧
        ∃ g : C(Y,smash (compactify (T r N)) (Spaces.plus (TopCat.of B.carrier))),
          ∀ y, i (g y) = f y
end IndexGeometry.TOP05.ThomLabelSpec
