import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameNatural

noncomputable section
namespace JointTopology.Bundles.FrameNatural.PullGeometry
open P202.Cellular P202Specs.Topology P202Specs.SingularChains Top03Specs.LocalSingular
open Loop Loop.Obstruction Naturality JointTopology.Homotopy.HSphereConn.Spec
open Homotopy.HObChange.Spec (Orientation)
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (m : V.Metric)
  {j n : ℕ}
variable {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (f : C(Y,X))

abbrev restrictSystem (L : LocalSystems.integral.{0,u} X) :=
  LocalSystems.pullback (TopCat.ofHom f) L

section
variable [CWStructure X] {L : LocalSystems.integral.{0,u} X}
def Vanishes {i : ℕ} (w : Co L i) : Prop :=
  ∀ a : Simplex (TopCat.of X) i, (∀ t, simplexEquiv (TopCat.of X) i a t ∈ skeletonLT X i) → w a = 0

def onSphere {B : Type} [TopologicalSpace B] {i : ℕ} (q : Orientation i)
    (b : C(Sphere (i+1),B)) : HigherPi i B (b q.pole) :=
  cubeClass (cubeMap (⟨b,rfl⟩ : PointedMap _ _ q.pole (b q.pole))
    (⟨q.q,fun t h => (q.boundary t).mpr h⟩ : CubeMap i q.pole))

end

def pulledRim {i : ℕ} (s : Section (pullInc (inc V m j) f) i) (c : Cell Y (i+1))
    (T : Chart (pullInc (inc V m j) f) (characteristic Y (i+1) c)) :
    C(Sphere (i+1), D V m j (f (characteristic Y (i+1) c (center _)))) :=
  ⟨fun z => T.e (boundaryInclusion _ z) (s.val (attachingMap _ c z)),
    T.forward ⟨boundaryInclusion _,continuous_subtype_val.subtype_mk _⟩
      (fun z => s.val (attachingMap _ c z)) (s.cont.comp (attachingMap _ c).continuous)⟩

def PullValues (P : Higher V m j n) (z : Z P.L (n+3)) : Prop :=
  ∀ s : Section (pullInc (inc V m j) f) (n+2),
  ∃ w : Z (restrictSystem f P.L) (n+3),
    Same (restrictSystem f P.L) w.val (fun t => z.val (postcompose (TopCat.ofHom f) t)) ∧
    Vanishes w.val ∧
    ∀ c : Cell Y (n+3), ∀ T : Chart (pullInc (inc V m j) f) (characteristic Y (n+3) c),
    ∀ Q : Orientation (n+2), read w.val (characteristic Y (n+3) c) Q.q =
      (P.e _ _ (onSphere Q (pulledRim V m f s c T))).toAdd

/-- Representatives for every pulled-back partial section, with no cellularity assumption. -/
def pullType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
      (V : VBundle ℝ X) (m : V.Metric) (j n : ℕ), V.rank = j+(n+3) →
      ∀ (M : Higher V m j n) (z : Z M.L (n+3)), Realizes M z →
      ∀ {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (f : C(Y,X)),
        PullValues V m f M z

end JointTopology.Bundles.FrameNatural.PullGeometry
end
