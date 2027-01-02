import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomOddExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling

noncomputable section
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomTowerSpec JointTopology.Homotopy
open P202Specs.Topology P202.Topology.DiskBoundaryFilling
open scoped OnePoint
namespace OddSphere
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {B : BU} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Vanishes (B : BU) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ f : C(X,B.Space), f.Nullhomotopic

lemma transfer (e : X ≃ₜ Y) (h : Vanishes B X) : Vanishes B Y := by
  intro f
  obtain ⟨b,H⟩ := h (f.comp ⟨e,e.continuous⟩)
  have K := H.comp (ContinuousMap.Homotopic.refl (⟨e.symm,e.symm.continuous⟩ : C(Y,X)))
  have he : (f.comp ⟨e,e.continuous⟩).comp (⟨e.symm,e.symm.continuous⟩ : C(Y,X)) = f := by
    ext x
    simp
  rw [he] at K
  exact ⟨b,K⟩

/-- Descend the triviality of the fundamental group along the interval quotient. -/
lemma circle (B : BU) [SimplyConnectedSpace B.Space] : Vanishes B (C1_1.Spec.Sphere 1) := by
  intro f
  obtain ⟨e,_,q,hq,hb,hf,_⟩ := HCubeSphere.oriented 0
  let p := e ∞
  let a : PointedMap _ B.Space p (f p) := ⟨f,rfl⟩
  let b : PointedMap _ B.Space p (f p) := ⟨ContinuousMap.const _ (f p),rfl⟩
  obtain ⟨F,_,_,_,h⟩ := HCubeSphere.descent 0 p q hq hb hf B.Space (f p)
  have eq : cubeClass (F a) = cubeClass (F b) :=
    (higherPiOneEquiv (f p)).injective (Subsingleton.elim _ _)
  obtain ⟨H⟩ := (h a b).1.mp eq
  exact ⟨f p,⟨H.toHomotopy⟩⟩

/-- Transport the actual boundary map to the round disk before coning it off. -/
lemma fill (d : ℕ) (s : UnitSphere d) (h : Vanishes B (UnitSphere d))
    (f : C({x : Disk d // rim x},B.Space)) :
    ∃ g : C(Disk d,B.Space), ∀ x : {x : Disk d // rim x}, g x.val = f x := by
  obtain ⟨e,he⟩ := HCubeSphere.disk d
  let j : P202.Cellular.Disk d ≃ₜ ClosedDisk d :=
    { toFun := fun z => ⟨z.val,by simpa only [P202.Cellular.Disk, Metric.mem_closedBall, dist_zero_right] using z.property⟩
      invFun := fun z => ⟨z.val,by simpa only [P202.Cellular.Disk, Metric.mem_closedBall, dist_zero_right] using z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let k := e.trans j
  have hk (x : Disk d) : (k x).val ∈ UnitSphere d ↔ rim x := he x
  let r : C(UnitSphere d,{x : Disk d // rim x}) :=
    ⟨fun z => ⟨k.symm (sphereInDisk z), (hk _).mp (by rw [k.apply_symm_apply]; exact z.property)⟩,
      (k.symm.continuous.comp continuous_sphereInDisk).subtype_mk _⟩
  obtain ⟨g,hg⟩ := sphere_filling_of_nullhomotopic s (f.comp r) (h _)
  refine ⟨g.comp ⟨k,k.continuous⟩,fun x => ?_⟩
  let z : UnitSphere d := ⟨(k x.val).val,(hk _).mpr x.property⟩
  exact (hg z).trans (congrArg f (Subtype.ext (k.symm_apply_apply x.val)))

open StableGrass BottProductSpec BundleKSpec
variable [CompactSpace X] [T2Space X]

/-- On a connected source the integer coordinate of a reduced class is everywhere zero. -/
lemma reduced_zero (F : BottSystem B) [PathConnectedSpace B.Space] [PreconnectedSpace X]
    (x : X) (h : Vanishes B X) : Subsingleton (red x) := by
  obtain ⟨⟨realize,_,compare,rank,_⟩,_⟩ := F.grass (Y := X)
  have key (a : red x) : ∃ f : C(X,Target B.tower), Represents B.tower a.val f ∧
      f.Homotopic (ContinuousMap.const X (0,B.pt)) := by
    obtain ⟨f,hf⟩ := realize a.val
    have hz : (f x).1 = 0 := (rank _ _ hf x).trans
      ((BundleK.evaluation_zero_iff (𝕜 := ℂ) x a.val).mp a.property)
    let g : C(X,B.Space) := ContinuousMap.snd.comp f
    have he : f = (ContinuousMap.const X (0 : ℤ)).prodMk g := by
      apply ContinuousMap.ext
      intro y
      exact Prod.ext ((PreconnectedSpace.constant (inferInstance : PreconnectedSpace X)
        f.continuous.fst (x := y) (y := x)).trans hz) rfl
    obtain ⟨b,hb⟩ := h g
    have hg : g.Homotopic (ContinuousMap.const X B.pt) :=
      hb.trans ⟨(PathConnectedSpace.somePath b B.pt).toHomotopyConst⟩
    refine ⟨f,hf,?_⟩
    rw [he]
    exact (ContinuousMap.Homotopic.refl (ContinuousMap.const X (0 : ℤ))).prodMk hg
  constructor
  intro a b
  obtain ⟨f,hf,H⟩ := key a
  obtain ⟨g,hg,G⟩ := key b
  exact Subtype.ext ((compare _ _ _ _ hf hg).mpr (H.trans G.symm))

lemma of_reduced (F : BottSystem B) (x : X) (h : Subsingleton (red x)) :
    Vanishes B X := by
  intro f
  obtain ⟨⟨_,realize,compare,rank,_⟩,_⟩ := F.grass (Y := X)
  let c := ContinuousMap.const X B.pt
  have key (g : C(X,B.Space)) : ∃ a : red x, Represents B.tower a.val (liftMap B g) := by
    obtain ⟨a,ha⟩ := realize (liftMap B g)
    exact ⟨⟨a,(BundleK.evaluation_zero_iff (𝕜 := ℂ) x a).mpr
      (rank _ _ ha x).symm⟩,ha⟩
  obtain ⟨a,ha⟩ := key f
  obtain ⟨b,hb⟩ := key c
  have H := (compare _ _ _ _ ha hb).mp (congrArg Subtype.val (h.elim a b))
  exact ⟨B.pt,(ContinuousMap.Homotopic.refl (ContinuousMap.snd :
    C(Target B.tower,B.Space))).comp H⟩

open Products BottSpec GluingSpec JointGeometry.Spectra.Specs Topology
abbrev Coord (n : ℕ) := Fin (2*n+1) → ℝ

/-- The quotient in the Bott formula is the compactification of the product.
The compactly generated product agrees with the ordinary compact Hausdorff product. -/
lemma smash_chart (n : ℕ) :
    Nonempty (space (wedge (∞ : OnePoint (Coord n))) ≃ₜ
      C1_1.Spec.Sphere (2*(n+1)+1)) := by
  let P := wedge (∞ : OnePoint (Coord n))
  have hn : P.sub.Nonempty := ⟨(∞,∞),Or.inl rfl⟩
  let e : OnePoint (Coord n × ℂ) ≃ₜ C1_1.Spec.Sphere (2*(n+1)+1) :=
    onePointEquivSphereOfFinrankEq (by
      simp [Module.finrank_prod,Coord,Complex.finrank_real_complex]
      omega)
  obtain ⟨k,_⟩ := ThomLevels.exteriorOfHausdorff (Coord n) ℂ
  have ht : TopologicalSpace.compactlyGenerated.{0} (OnePoint (Coord n) × OnePoint ℂ) =
      (inferInstance : TopologicalSpace (OnePoint (Coord n) × OnePoint ℂ)) :=
    eq_compactlyGenerated.symm
  change Nonempty (pairSpace P.sub P.closed ≃ₜ _)
  unfold pairSpace
  rw [dite_eq_left hn]
  change @Homeomorph (Quot (collapseRel (· ∈ P.sub))) (OnePoint (Coord n × ℂ))
    (@instTopologicalSpaceQuot _ _ (TopologicalSpace.compactlyGenerated.{0}
      (OnePoint (Coord n) × OnePoint ℂ))) _ at k
  rw [ht] at k
  exact ⟨k.trans e⟩

lemma periodic (F : BottSystem B) (n : ℕ)
    (h : Subsingleton (red (∞ : OnePoint (Coord n)))) :
    Vanishes B (C1_1.Spec.Sphere (2*(n+1)+1)) := by
  let x := (∞ : OnePoint (Coord n))
  let P := wedge x
  have bott := (BottProduct.bott.{0} times tensorRing).1
  obtain ⟨_,e,_⟩ := bott _ x (pb ContinuousMap.fst) (pb ContinuousMap.snd)
    (pb (collapse P.sub P.closed)) (pb_of _) (pb_of _) (pb_of _)
  have hs : Subsingleton (smashK x) :=
    ⟨fun a b => e.symm.injective (h.elim _ _)⟩
  obtain ⟨k⟩ := smash_chart n
  exact transfer k (of_reduced F (space P).point hs)

lemma odd_spheres (F : BottSystem B) [SimplyConnectedSpace B.Space]
    (n : ℕ) :
    Vanishes B (C1_1.Spec.Sphere (2*n+1)) := by
  induction n with
  | zero => exact circle B
  | succ n ih =>
    obtain ⟨e,_⟩ := HCubeSphere.oriented (2*n)
    exact periodic F n (reduced_zero F _ (transfer e.symm ih))

end OddSphere
open OddSphere
theorem oddExtension : oddExtensionSpec := by
  intro B F n f
  let : SimplyConnectedSpace B.Space := Grassmann.connected.2.2 B.tower B.stages
  have h := odd_spheres F n
  obtain ⟨e,_⟩ := HCubeSphere.oriented (2*n)
  exact fill (2*n+2) (e ∞) h f

end IndexGeometry.TOP05.ThomFunctor.Exterior
