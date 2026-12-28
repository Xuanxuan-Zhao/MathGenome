import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCircle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BHigherCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHureOne
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringExamples

noncomputable section
namespace JointTopology.Bundles.BCircle
open P202Specs.Topology P202Specs.SingularChains P202Specs.HurewiczOne
open BasicFundamentalGroups CoveringExamples Spec
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

theorem winding : Spec.windingType :=
  ⟨P202.Topology.circleCovering, P202.Topology.windingNumber⟩

private theorem realHigher (r : ℝ) (n : ℕ) : Subsingleton (HigherPi n ℝ r) := by
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := P202.Topology.cubeClass_surjective x
  obtain ⟨b, rfl⟩ := P202.Topology.cubeClass_surjective y
  have h : GenLoop.Homotopic a b := by
    refine ⟨{ toFun := fun p => a.val p.2 + (p.1 : ℝ) * (b.val p.2 - a.val p.2)
              continuous_toFun := by fun_prop
              map_zero_left := by intro x; simp
              map_one_left := by intro x; simp
              prop' := ?_ }⟩
    intro t x hx
    change a.val x + (t : ℝ) * (b.val x - a.val x) = a.val x
    simp [a.property x hx, b.property x hx]
  exact congrArg MulOpposite.op (Quotient.sound h)

theorem higher : Spec.higherType := by
  intro z n
  obtain ⟨r, hr⟩ := winding.1.1.1 z
  let p : PointedMap ℝ Circle r z := ⟨circleCover, hr⟩
  let _ := realHigher r (n+2)
  exact (BHigherCover.higher p winding.1.1 n).2.subsingleton

theorem parity : Spec.parityType := by
  obtain ⟨hc, hf⟩ := P202.Topology.CoveringExamples.circleCovering 2 (by decide)
  refine ⟨hc, hf, ?_⟩
  intro w hw
  let χ : Pi1 Circle 1 →* Multiplicative (ZMod 2) :=
    (Int.castRingHom (ZMod 2)).toAddMonoidHom.toMultiplicative.comp w.toMonoidHom
  refine ⟨χ, ?_, ?_, fun _ => rfl⟩
  · intro z
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective z.toAdd
    refine ⟨w.symm (Multiplicative.ofAdd k), Multiplicative.toAdd.injective ?_⟩
    change ((w (w.symm _)).toAdd : ZMod 2) = _
    rw [w.apply_symm_apply]
    exact hk
  · ext a
    change ((w a).toAdd : ZMod 2) = 0 ↔ ∃ b, (circlePowerPointed 2).induced b = a
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨w.symm (Multiplicative.ofAdd k), w.injective (Multiplicative.toAdd.injective ?_)⟩
      rw [P202.Topology.CoveringExamples.winding_power w hw, w.apply_symm_apply]
      exact hk.symm
    · rintro ⟨b, rfl⟩
      exact ⟨_, P202.Topology.CoveringExamples.winding_power w hw 2 b⟩

open CategoryTheory

private theorem rotation (z : Circle) (a : Path z z)
    (ha : boundary ℤ ℤ X 0 (pathChain (X := X) a) = 0)
    (hb : boundary ℤ ℤ X 0 (pathChain (X := X) (Spec.normalize a)) = 0) :
    cycleClass X _ ha = cycleClass X _ hb := by
  obtain ⟨r, hr⟩ := winding.1.1.1 z
  let f : C(Circle, Circle) := ⟨fun y => y / z, by fun_prop⟩
  let h : TopCat.Homotopy (𝟙 X) (TopCat.ofHom f) :=
    { toFun := fun p => (p.2 : Circle) / circleCover ((p.1 : ℝ) * r)
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; simp [circleCover]
      map_one_left := by intro x; simp only [Set.Icc.coe_one, one_mul, hr]; rfl }
  have he : H.map (𝟙 X) = H.map (TopCat.ofHom f) :=
    (JointTopology.Singular.homology_conditional ℤ ℤ h 1).1
  rw [CategoryTheory.Functor.map_id] at he
  have hm : H.map (TopCat.ofHom f) (cycleClass X _ ha) = cycleClass X _ hb := by
    refine JointTopology.Homotopy.HHureOne.cycle_map (TopCat.ofHom f) ⟨_, ha⟩ ⟨_, hb⟩ ?_
    simp only [pathChain, P202.SingularChains.chainMap_single]
    rfl
  rw [← he] at hm
  exact hm

theorem degree : Spec.degreeType := by
  intro w hw
  let _ : PathConnectedSpace X := winding.1.1.1.pathConnectedSpace circleCover.continuous
  obtain ⟨e, he⟩ := P202.HurewiczOne.hurewiczOne X (1 : Circle)
  let u : Abelianization (Pi1 Circle 1) ≃* Multiplicative ℤ :=
    w.abelianizationCongr.trans Abelianization.equivOfComm.symm
  let d : H.obj X ≃+ ℤ := e.symm.trans (MulEquiv.toAdditiveLeft u)
  have based (a : Path (1 : Circle) 1) :
      ∃ ha : boundary ℤ ℤ X 0 (pathChain (X := X) a) = 0,
        d (cycleClass X _ ha) = (w (loopClass a)).toAdd := by
    obtain ⟨ha, eq⟩ := he a
    refine ⟨ha, ?_⟩
    rw [← eq]
    change (MulEquiv.toAdditiveLeft u) (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    rfl
  have allLoops (z : Circle) (a : Path z z) :
      ∃ ha : boundary ℤ ℤ X 0 (pathChain (X := X) a) = 0,
        d (cycleClass X _ ha) = (w (loopClass (Spec.normalize a))).toAdd := by
    obtain ⟨ha, _⟩ := (P202.HurewiczOne.hurewiczOne X z).choose_spec a
    obtain ⟨hb, eq⟩ := based (Spec.normalize a)
    exact ⟨ha, (congrArg d (rotation z a ha hb)).trans eq⟩
  obtain ⟨ht, eq⟩ := based turn
  have pos : d (cycleClass X _ ht) = 1 := by
    rw [eq]
    apply Int.cast_injective (α := ℝ)
    rw [hw turn ⟨fun t => t, continuous_subtype_val⟩ (fun _ => rfl) rfl]
    simp
  refine ⟨d, allLoops, ⟨ht, pos⟩, ?_⟩
  intro f
  obtain ⟨hb, eb⟩ := allLoops _ (turn.map f.continuous)
  rw [← eb, d.symm_apply_eq.mpr pos.symm]
  apply congrArg d
  refine JointTopology.Homotopy.HHureOne.cycle_map (TopCat.ofHom f) ⟨_, ht⟩ ⟨_, hb⟩ ?_
  simp only [pathChain, P202.SingularChains.chainMap_single]
  rfl

end JointTopology.Bundles.BCircle
