import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BObNatural

noncomputable section
namespace JointTopology.Bundles.FrameNatural
open P202.Cellular P202Specs.Topology P202Specs.SingularChains Top03Specs.LocalSingular
open Stages.FirstGroup Loop Loop.Obstruction CategoryTheory unitInterval
open JointTopology.Homotopy.HSphereConn.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (V : VBundle ℝ X) (m : V.Metric) (j n : ℕ)

abbrev D := FrameFiber V m (j+1)
abbrev inc := frameInc V m (j+1)
abbrev F (X : Type u) [TopologicalSpace X] :=
  LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2))

/-- A character is normalized in every Stiefel coordinate, even if the
coordinate reverses the orientation of the last-vector sphere. -/
def Normal (L : LocalSystems.integral.{0,u} X)
    (e : ∀ x (a : D V m j x), HigherPi (n+1) _ a ≃* Multiplicative (Coeff L x))
    (l : L ⟶ F X) : Prop :=
  ∀ x (h : Frames V.rank j ≃ₜ D V m j x) a (g : GroupAt n a), Generator n a g →
    l.app ⟨x⟩ (e x (h a) (higherInduced n
      (⟨⟨h,h.continuous⟩,rfl⟩ : PointedMap _ _ a (h a)) g)).toAdd = (1 : ZMod 2)

def fiberType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
    (m : V.Metric) (j n : ℕ), V.rank = j + (n+2) →
    (∀ x, Nonempty (Frames V.rank j ≃ₜ D V m j x) ∧ ConnectedBelow (n+1) (D V m j x)) ∧
    ∀ (L : LocalSystems.integral.{0,u} X)
      (e : ∀ x (a : D V m j x), HigherPi (n+1) _ a ≃* Multiplicative (Coeff L x)),
      ∃! l : L ⟶ F X, Normal V m j n L e l

abbrev Co (L : LocalSystems.integral.{0,u} X) (i : ℕ) :=
  LocalSystems.Cochain (X := TopCat.of X) L i
abbrev Z (L : LocalSystems.integral.{0,u} X) (i : ℕ) := AddMonoidHom.ker (δ L i)
def Same {i : ℕ} (L : LocalSystems.integral.{0,u} X) (a b : Co L (i+1)) :=
  ∃ v : Co L i, δ L i v = a - b

structure Higher (r : ℕ) where
  L : LocalSystems.integral.{0,u} X
  e : ∀ x (a : D V m j x), HigherPi (r+2) _ a ≃* Multiplicative (Coeff L x)
  move : ∀ (p : C(I,X)) (a : ∀ t, D V m j (p t)) (b : ∀ t, CubeMap (r+2) (a t)),
    Continuous (fun z : I × UnitCube (r+2) => inc V m j _ (b z.1 z.2)) →
    LocalSystems.transport (X := TopCat.of X) L ⟦(⟨p,rfl,rfl⟩ : Path (p 0) (p 1))⟧
      (e _ _ (cubeClass (b 0))).toAdd = (e _ _ (cubeClass (b 1))).toAdd

variable {V m j}
abbrev loopEquiv (M : Coefficients (inc V m j)) (x : X) (a : D V m j x) :
    HigherPi 1 _ a ≃* Multiplicative (Coeff M.L x) where
  toEquiv := (higherPiOneEquiv a).toEquiv.trans
    (MulOpposite.opEquiv.symm.trans (M.identify x a).toEquiv)
  map_mul' g h := by
    change M.identify x a ((higherPiOneEquiv a) (g*h)).unop = _
    rw [map_mul, MulOpposite.unop_mul, map_mul, mul_comm]
    rfl

/-- Cone with radial coordinate first. Its outer face has positive sign.
The collapsed sides cancel in the ordered cube chain. -/
def cone {i : ℕ} (q : C(UnitCube i,Sphere (i+1))) :
    C(UnitCube (i+1),Disk (i+1)) where
  toFun t := ⟨(t 0).val • (q (fun k => t k.succ)).val, by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (t 0).property.1,
      mem_sphere_zero_iff_norm.mp (q _).property,mul_one]
    exact (t 0).property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have ht : Continuous (fun t : UnitCube (i+1) => fun k : Fin i => t k.succ) :=
      continuous_pi fun k => continuous_apply k.succ
    exact (continuous_subtype_val.comp (continuous_apply (0 : Fin (i+1)))).smul
      (continuous_subtype_val.comp (q.continuous.comp ht))

def read {i : ℕ} {L : LocalSystems.integral.{0,u} X} (z : Co L (i+1))
    (d : C(Disk (i+1),X)) (q : C(UnitCube i,Sphere (i+1))) : Coeff L (d (center _)) :=
  (DiskSpec.boxChain ℤ (i+1)).sum fun a k =>
    let b := (cone q).comp (simplexEquiv _ _ a)
    k • lifted L ⟦(Difference.radius (b (.single 0))).map d.continuous⟧
      (z ((simplexEquiv (TopCat.of X) _).symm (d.comp b)))

variable [CWStructure X]
def rim {i : ℕ} (s : Section (inc V m j) i) (c : Cell X (i+1))
    (T : Chart (inc V m j) (characteristic X (i+1) c)) :
    C(Sphere (i+1), D V m j (characteristic X (i+1) c (center _))) :=
  ⟨fun z => T.e (boundaryInclusion _ z) (s.val (attachingMap _ c z)),
    T.forward ⟨boundaryInclusion _,continuous_subtype_val.subtype_mk _⟩
      (fun z => s.val (attachingMap _ c z)) (s.cont.comp (attachingMap _ c).continuous)⟩

def Realizes {r : ℕ} (M : Higher V m j r) (z : Z M.L (r+3)) : Prop :=
  Nonempty (Section (inc V m j) (r+2)) ∧
  Nonempty (Homotopy.HObChange.Spec.Orientation (r+2)) ∧
  ∀ s : Section (inc V m j) (r+2), ∃ w : Z M.L (r+3),
    Same M.L w.val z.val ∧
    (∀ a : Simplex (TopCat.of X) (r+3), (∀ t, simplexEquiv (TopCat.of X) (r+3) a t ∈ skeletonLT X (r+3)) → w.val a = 0) ∧
    ∀ c : Cell X (r+3), ∀ T : Chart (inc V m j) (characteristic X (r+3) c),
      ∀ Q : Homotopy.HObChange.Spec.Orientation (r+2),
        read w.val (characteristic X (r+3) c) Q.q =
          (M.e _ _ (cubeClass (cubeMap
            (⟨rim s c T,rfl⟩ : PointedMap _ _ Q.pole (rim s c T Q.pole))
            (⟨Q.q,fun t h => (Q.boundary t).mpr h⟩ : CubeMap (r+2) Q.pole)))).toAdd

def ImageOf {i : ℕ} {L : LocalSystems.integral.{0,u} X} (l : L ⟶ F X)
    (z : Z L i) (b : Z (F X) i) : Prop :=
  ∀ a, b.val a = l.app ⟨vertex a 0⟩ (z.val a)

def Primary (V : VBundle ℝ X) (m : V.Metric) (j : ℕ) :
    ∀ n : ℕ, Z (F X) (n+2) → Prop
  | 0, b => ∃ (M : Coefficients (inc V m j)) (z : Z M.L 2) (l : M.L ⟶ F X),
      Naturality.ClassOf M (QuotientAddGroup.mk z) ∧
      Normal V m j 0 M.L (loopEquiv M) l ∧ ImageOf l z b
  | r+1, b => ∃ (M : Higher V m j r) (z : Z M.L (r+3)) (l : M.L ⟶ F X),
      Realizes M z ∧ Normal V m j (r+1) M.L M.e l ∧ ImageOf l z b

def degreeTwoType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
    (m : V.Metric) (j : ℕ), V.rank = j + 2 →
    (∀ i (d : C(Disk i,X)), Nonempty (Chart (inc V m j) d)) ∧
    Naturality.Natural (inc V m j) ∧ ∃ b, Primary V m j 0 b

def naturalType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
    (j n : ℕ), V.rank = j + (n+2) →
    Nonempty V.Metric ∧ ∀ m : V.Metric,
    (∀ i (d : C(Disk i,X)), Nonempty (Chart (inc V m j) d)) ∧
    (∃ b, Primary V m j n b) ∧
    ∀ b, Primary V m j n b →
    ∀ {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (f : C(Y,X))
      (W : VBundle ℝ Y), W.rank = V.rank → Nonempty (W.Iso (V.pullback f)) →
    ∀ (g : W.Metric) a, Primary W g j n a →
      Same (F Y) a.val (fun t => b.val (postcompose (TopCat.ofHom f) t))

end JointTopology.Bundles.FrameNatural
