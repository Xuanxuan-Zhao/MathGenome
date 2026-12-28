import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BObEdges

noncomputable section
namespace JointTopology.Bundles.Loop.Obstruction.Naturality
open P202.Cellular P202Specs.SingularChains Top03Specs.LocalSingular Difference
open Incidence
open P202Specs.SpheresDisks (diskPair)
open unitInterval
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y E : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  {D : X → Type} [∀ x, TopologicalSpace (D x)] {inc : ∀ x, D x → E}

def pullInc (inc : ∀ x, D x → E) (f : C(Y,X)) (y : Y) (a : D (f y)) : Y × E :=
  (y, inc _ a)

def pull (M : Coefficients inc) (f : C(Y,X)) : Coefficients (pullInc inc f) where
  L := LocalSystems.pullback (TopCat.ofHom f) M.L
  identify y := M.identify (f y)
  change y := M.change (f y)
  move p a l h := M.move (f.comp p) a l (continuous_snd.comp h)

variable [CWStructure X] [CWStructure Y]

def Cellular (f : C(Y,X)) : Prop :=
  ∀ n : ℕ, Set.MapsTo f (skeletonLT Y (n+1)) (skeletonLT X (n+1))

def sectionMap (s : Section inc 1) (f : C(Y,X)) (hf : Cellular f) :
    Section (pullInc inc f) 1 where
  val y := s.val ⟨f y.val,hf 1 y.property⟩
  cont := continuous_subtype_val.prodMk
    (s.cont.comp ((f.continuous.comp continuous_subtype_val).subtype_mk (fun y => hf 1 y.property)))

/-- Normalize a map of disks rel boundary. Both source and summands
use the same oriented model disk. -/
structure Pieces (d : C(Disk 2,X)) where
  G : C(Disk 2 × I,X)
  start : ∀ z, G (z,0) = d z
  fixed : ∀ z : Sphere 2, ∀ t, G (boundaryInclusion 2 z,t) = d (boundaryInclusion 2 z)
  stays : ∀ z, G z ∈ skeletonLT X 3
  n : ℕ
  disks : Family (diskPair 2) 2 n
  cell : Fin n → Cell X 2
  sign : Fin n → ℤ
  unit : ∀ i, sign i = 1 ∨ sign i = -1
  oriented : Oriented.{0} disks sign (LinearEquiv.refl ℤ _)
  rest : ∀ z ∈ disks.rest, G (z,1) ∈ skeletonLT X 2
  onDisk : ∀ i z, G (disks.param i z,1) = characteristic X 2 (cell i) z

def Pieces.route {d : C(Disk 2,X)} (P : Pieces d) (i : Fin P.n) :
    Path (d (center 2)) (characteristic X 2 (P.cell i) (center 2)) where
  toFun t := P.G (radius (P.disks.param i (center 2)) t,t)
  continuous_toFun := by fun_prop
  source' := by rw [Path.source,P.start]
  target' := by rw [Path.target,P.onDisk]

def Values (M : Coefficients inc) (s : Section inc 1) (w : Cells M.L 2) : Prop :=
  ∀ c T, w c = value M s c T

def ClassOf (M : Coefficients inc) (h : H2 M.L) : Prop :=
  Nonempty (Section inc 1) ∧ ∀ s : Section inc 1,
    ∃ w, Values M s w ∧ ∀ k, Represents w k ↔ k = h

def SignedPull (M : Coefficients inc) (s : Section inc 1) (w : Cells M.L 2)
    (f : C(Y,X)) (hf : Cellular f) : Prop :=
  ∀ c : Cell Y 2, ∃ P : Pieces (f.comp (characteristic Y 2 c)),
    ∀ T, value (pull M f) (sectionMap s f hf) c T =
      ∑ i, P.sign i • lifted M.L ⟦P.route i⟧ (w (P.cell i))

def Natural (inc : ∀ x, D x → E) : Prop :=
  Nonempty (Coefficients inc) ∧ ∀ M : Coefficients inc, ∃ h, ClassOf M h ∧
    ∀ {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (f : C(Y,X)),
      (∀ z : AddMonoidHom.ker (δ M.L 2), QuotientAddGroup.mk z = h →
        ∃ v : AddMonoidHom.ker (δ (pull M f).L 2),
          (∀ a, v.val a = z.val (postcompose (TopCat.ofHom f) a)) ∧
          ClassOf (pull M f) (QuotientAddGroup.mk v)) ∧
      ∀ (hf : Cellular f) s w, Values M s w → SignedPull M s w f hf

def sphereType : Prop := ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
  (V : VBundle ℝ X) (m : V.Metric), Simple (UnitFiber V m) → Natural (unitInc V m)

def framesType : Prop := ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
  (V : VBundle ℝ X) (m : V.Metric) (k : ℕ), Simple (FrameFiber V m k) → Natural (frameInc V m k)
end JointTopology.Bundles.Loop.Obstruction.Naturality
