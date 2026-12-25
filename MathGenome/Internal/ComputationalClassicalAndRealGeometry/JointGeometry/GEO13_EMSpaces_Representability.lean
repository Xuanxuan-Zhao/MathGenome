import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMSpaces_Representability
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedSimplicialModel
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularPathPullback
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

noncomputable section

open Set CategoryTheory Opposite
open scoped Topology unitInterval Simplicial BigOperators
open JointGeometry.Spectra.Specs
open JointGeometry.EMSpaces.Specs

universe u v

local instance : CategoryTheory.Limits.HasCoproducts.{u} (ModuleCat.{u} F₂) :=
  CategoryTheory.Limits.hasCoproducts_shrink.{u,u}

namespace JointGeometry.EMSpaces

local instance : DiscreteTopology discreteCoefficients.{u} :=
  discreteTopology_bot _

/-- The zeroth space is the discrete two-point coefficient group, based at zero. -/
def zeroModel : BasedCW.{u} where
  toBasedSpace := discreteCoefficients
  hausdorff := inferInstance
  cells := Topology.CWComplex.ofDiscreteTopology
  pointCell := by
    refine ⟨⟨discreteCoefficients.point, mem_univ _⟩, ?_⟩
    rw [Topology.RelCWComplex.openCell_zero_eq_singleton]
    rfl

theorem zeroModel_homotopyGroups : HasHomotopyGroups 0 zeroModel.{u} := by
  refine ⟨fun m _ => ?_, fun m h => by omega, fun h => by omega, fun _ => ⟨Homeomorph.refl _, rfl⟩⟩
  change Subsingleton (π_ (m + 1) discreteCoefficients discreteCoefficients.point)
  have hs : Subsingleton (CubicalLoop (m + 1) discreteCoefficients.{u}) := by
    constructor
    intro a b
    apply GenLoop.ext
    intro x
    have h₀ : (fun _ : Fin (m + 1) => (0 : I)) ∈
        Cube.boundary (Fin (m + 1)) := ⟨0, Or.inl rfl⟩
    exact (PreconnectedSpace.constant inferInstance a.1.continuous (x := x)).trans
      ((a.2 _ h₀).trans
        ((b.2 _ h₀).symm.trans (PreconnectedSpace.constant inferInstance b.1.continuous (y := x))))
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun x y => congrArg Quotient.mk' (hs.elim x y)⟩

/-- A path-invariant function on a CW space with discrete target is continuous. -/
theorem continuous_of_constant_on_paths (X : BasedCW.{u}) {D : Type v}
    [TopologicalSpace D] [DiscreteTopology D] (f : X.toBasedSpace → D)
    (h : ∀ {x y}, Joined x y → f x = f y) : Continuous f := by
  let := X.cells
  let := X.hausdorff
  apply continuous_iff_isClosed.mpr
  intro A _
  apply Topology.CWComplex.closed' _ (subset_univ _)
  intro n j
  let C := Topology.CWComplex.closedCell (C := (univ : Set X.toBasedSpace)) n j
  change IsClosed (f ⁻¹' A ∩ C)
  have hc : IsPathConnected C :=
    (Metric.isPathConnected_closedBall (by norm_num : (0 : ℝ) ≤ 1)).image'
      (Topology.CWComplex.continuousOn n j)
  by_cases hCA : ∃ x ∈ C, f x ∈ A
  · obtain ⟨x, hx, ha⟩ := hCA
    have hsub : C ⊆ f ⁻¹' A := fun y hy => by
      change f y ∈ A
      rwa [← h (hc.joinedIn x hx y hy).joined]
    rw [inter_eq_right.mpr hsub]
    exact Topology.CWComplex.isClosed_closedCell
  · have hn : f ⁻¹' A ∩ C = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => hCA ⟨x, hx.2, hx.1⟩
    rw [hn]
    exact isClosed_empty

local instance : DiscreteTopology zeroModel.{u}.toBasedSpace :=
  inferInstanceAs (DiscreteTopology discreteCoefficients.{u})

private def zeroComponentValues (X : BasedCW.{u})
    (f : BasedMap X.toBasedSpace zeroModel.toBasedSpace) :
    {v : ZerothHomotopy X.toBasedSpace → F₂ // v (ZerothHomotopy.mk X.point) = 0} := by
  let q (x : X.toBasedSpace) : F₂ := (show ULift.{u} F₂ from f x).down
  have hq : ∀ ⦃x y : X.toBasedSpace⦄, Path x y → q x = q y := by
    intro x y p
    have he : f (p 0) = f (p 1) :=
      PreconnectedSpace.constant inferInstance (f.hom.continuous.comp p.continuous)
    rw [p.source, p.target] at he
    exact congrArg ULift.down he
  exact ⟨ZerothHomotopy.lift q hq, congrArg ULift.down f.point_eq⟩

private def zeroMapOfComponents (X : BasedCW.{u})
    (v : {v : ZerothHomotopy X.toBasedSpace → F₂ // v (ZerothHomotopy.mk X.point) = 0}) :
    BasedMap X.toBasedSpace zeroModel.toBasedSpace where
  hom := ⟨fun x => ULift.up (v.val (ZerothHomotopy.mk x)),
    continuous_of_constant_on_paths X _ (fun ⟨p⟩ => congrArg (ULift.up ∘ v.val)
      (ZerothHomotopy.sound p))⟩
  point_eq := congrArg ULift.up v.property

/-- Maps into the discrete degree-zero stage are precisely the functions on
path components taking value zero on the marked component. -/
def zeroComponentEquiv (X : BasedCW.{u}) :
    basedHomotopyClasses X.toBasedSpace zeroModel.toBasedSpace ≃
      {v : ZerothHomotopy X.toBasedSpace → F₂ // v (ZerothHomotopy.mk X.point) = 0} where
  toFun := Quotient.lift (zeroComponentValues X) (by
    intro f g h
    obtain ⟨H⟩ := h
    have e : f = g := by
      apply BasedMap.ext
      intro x
      have hxy : H (0, x) = H (1, x) :=
        PreconnectedSpace.constant inferInstance
          (H.continuous.comp (continuous_id.prodMk continuous_const))
      exact (H.apply_zero x).symm.trans (hxy.trans (H.apply_one x))
    exact congrArg _ e)
  invFun v := Quotient.mk _ (zeroMapOfComponents X v)
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun f => ?_)
    exact congrArg (Quotient.mk _) (BasedMap.ext (fun _ => rfl))
  right_inv := by
    intro v
    apply Subtype.ext
    funext c
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    rfl

/-- Evaluation on the compact-open path space gives the suspension adjunction. -/
def suspensionAdjoint {X Y : BasedSpace.{u}} (f : BasedMap X (loops Y)) :
    BasedMap (suspension X) Y := by
  have he : Continuous (fun p : Path Y.point Y.point × I => p.1 p.2) := continuous_eval
  let g : C(I × X, Y) :=
    ⟨fun p => (show Path Y.point Y.point from f p.2) p.1,
      he.comp ((f.hom.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  refine suspDesc g ?_
  rintro ⟨t, x⟩ (rfl | rfl | rfl)
  · exact (f x).source
  · exact (f x).target
  · change (show Path Y.point Y.point from f X.point) t = _
    rw [f.point_eq]
    rfl

@[simp]
theorem suspensionAdjoint_suspMk {X Y : BasedSpace.{u}} (f : BasedMap X (loops Y))
    (t : I) (x : X) :
    suspensionAdjoint f (suspMk X t x) = (show Path Y.point Y.point from f x) t := rfl

/-- The point-set adjunction, with its actual suspension and loop maps. -/
def suspensionLoopEquiv (X Y : BasedSpace.{u}) :
    BasedMap (suspension X) Y ≃ BasedMap X (loops Y) where
  toFun := loopAdjoint
  invFun := suspensionAdjoint
  left_inv f := by
    apply BasedMap.ext
    intro x
    refine Quot.inductionOn x ?_
    rintro ⟨t, a⟩
    rfl
  right_inv f := by
    apply BasedMap.ext
    intro a
    apply Path.ext
    funext t
    rfl

/-- Normalized simplicial cocycles with mod-two coefficients. -/
structure SimplicialCocycle (X : SSet.{u}) (n : ℕ) where
  cochain : X _⦋n⦌ → F₂
  normalized : ∀ x ∈ X.degenerate n, cochain x = 0
  closed : ∀ x : X _⦋n + 1⦌, ∑ i : Fin (n + 2), cochain (X.δ i x) = 0

namespace SimplicialCocycle

@[ext]
theorem ext_cochain {X : SSet.{u}} {n : ℕ} {a b : SimplicialCocycle X n}
    (h : ∀ x, a.cochain x = b.cochain x) : a = b := by
  cases a
  cases b
  congr
  exact funext h

def zero (X : SSet.{u}) (n : ℕ) : SimplicialCocycle X n :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

def pullback {X Y : SSet.{u}} {n : ℕ} (f : X ⟶ Y) (a : SimplicialCocycle Y n) :
    SimplicialCocycle X n where
  cochain x := a.cochain (f.app _ x)
  normalized x hx := a.normalized _ (SSet.degenerate_app_apply hx f)
  closed x := by
    simpa only [SSet.δ_naturality_apply] using a.closed (f.app _ x)

end SimplicialCocycle

/-- The simplicial set whose simplices are cocycles on standard simplices. -/
def cocycleSpace (n : ℕ) : SSet.{u} where
  obj d := SimplicialCocycle (SSet.stdSimplex.obj d.unop) n
  map f := TypeCat.ofHom (SimplicialCocycle.pullback (SSet.stdSimplex.map f.unop))
  map_id d := by
    rw [unop_id, CategoryTheory.Functor.map_id SSet.stdSimplex]
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  map_comp f g := by
    rw [unop_comp, CategoryTheory.Functor.map_comp]
    apply ConcreteCategory.hom_ext
    intro a
    rfl

/-- A cocycle assigns to each simplex its pullback to that standard simplex. -/
def classifyCocycle {X : SSet.{u}} {n : ℕ} (a : SimplicialCocycle X n) :
    X ⟶ cocycleSpace n where
  app d := TypeCat.ofHom (fun x => a.pullback ((SSet.yonedaEquiv (n := d.unop)).symm x))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro x
    change a.pullback (SSet.yonedaEquiv.symm (X.map f x)) =
      (a.pullback (SSet.yonedaEquiv.symm x)).pullback (SSet.stdSimplex.map f.unop)
    have h := SSet.yonedaEquiv_symm_naturality_left f.unop x
    rw [Quiver.Hom.op_unop] at h
    rw [← h]
    rfl

set_option maxHeartbeats 600000 in
/-- Evaluate at the identity simplex to recover a normalized cocycle. -/
def evaluateCocycle {X : SSet.{u}} {n : ℕ} (f : X ⟶ cocycleSpace n) :
    SimplicialCocycle X n where
  cochain x := (f.app _ x).cochain (SSet.yonedaEquiv (𝟙 _))
  normalized := by
    intro x hx
    obtain ⟨m, hm, g, hg, y, rfl⟩ := (SSet.mem_degenerate_iff X x).mp hx
    rw [f.naturality_apply g.op y]
    change (f.app _ y).cochain ((SSet.stdSimplex.map g).app _ (SSet.yonedaEquiv (𝟙 _))) = 0
    apply (f.app _ y).normalized
    apply (SSet.mem_degenerate_iff _ _).mpr
    exact ⟨m, hm, g, hg, SSet.yonedaEquiv (𝟙 _), rfl⟩
  closed x := by
    convert (f.app _ x).closed (SSet.yonedaEquiv (𝟙 _)) using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [SSet.δ_naturality_apply f]
    rfl

/-- Normalized cocycles are represented by the cocycle simplicial set before
passing to cohomology or homotopy classes. -/
def simplicialCocycleEquiv (X : SSet.{u}) (n : ℕ) :
    SimplicialCocycle X n ≃ (X ⟶ cocycleSpace n) where
  toFun := classifyCocycle
  invFun := evaluateCocycle
  left_inv a := by
    apply SimplicialCocycle.ext_cochain
    intro x
    change a.cochain ((SSet.yonedaEquiv.symm x).app _ (SSet.yonedaEquiv (𝟙 _))) = _
    rw [SSet.yonedaEquiv_symm_app_id]
  right_inv f := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply SimplicialCocycle.ext_cochain
    intro y
    change (f.app _ ((SSet.yonedaEquiv.symm x).app _ y)).cochain (SSet.yonedaEquiv (𝟙 _)) =
      (f.app _ x).cochain y
    change (f.app _ (X.map (SSet.stdSimplex.objEquiv y).op x)).cochain
      (SSet.yonedaEquiv (𝟙 _)) = _
    rw [f.naturality_apply]
    change (f.app _ x).cochain ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv y)).app _
      (SSet.yonedaEquiv (𝟙 _))) = _
    apply congrArg ((f.app _ x).cochain)
    change SSet.stdSimplex.objEquiv.symm (𝟙 _ ≫ SSet.stdSimplex.objEquiv y) = y
    simp

section Realization

attribute [local instance] Classical.propDecidable

open P202.Cellular
open KTheoryFoundations.TopologyModelSpec (realization vertex)

open private diskChart diskChart_ball diskChart_closedBall diskChart_sphere
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
open private realizationOpenCell_eq from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {T : Type u} [TopologicalSpace T] [CWStructure T]

private abbrev maxBall (n : ℕ) := Metric.ball (0 : Fin n → ℝ) 1
private abbrev maxClosedBall (n : ℕ) := Metric.closedBall (0 : Fin n → ℝ) 1

private def openDiskChart (n : ℕ) : OpenDisk n ≃ₜ maxBall n :=
  ((diskChart n).image _).trans (Homeomorph.setCongr (diskChart_ball n))

private def closedDiskChart (n : ℕ) : Disk n ≃ₜ maxClosedBall n :=
  ((diskChart n).image _).trans (Homeomorph.setCongr (diskChart_closedBall n))

private theorem openDiskChart_eq (n : ℕ) (x : OpenDisk n) :
    (closedDiskChart n (interiorInclusion n x)).val = (openDiskChart n x).val := rfl

variable (point : T)

private def characteristicExtended (n : ℕ) (c : Cell T n) (x : Fin n → ℝ) : T :=
  if h : x ∈ maxClosedBall n then
    characteristic T n c ((closedDiskChart n).symm ⟨x, h⟩)
  else point

private theorem characteristicExtended_disk (n : ℕ) (c : Cell T n) (x : Disk n) :
    characteristicExtended point n c (closedDiskChart n x).val = characteristic T n c x := by
  unfold characteristicExtended
  rw [dite_eq_left (closedDiskChart n x).property]
  simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]

private theorem characteristicExtended_open (n : ℕ) (c : Cell T n) (x : OpenDisk n) :
    characteristicExtended point n c (openDiskChart n x).val = interiorMap T n c x :=
  characteristicExtended_disk point n c (interiorInclusion n x)

private def cellPartialEquiv (n : ℕ) (c : Cell T n) : PartialEquiv (Fin n → ℝ) T where
  toFun := characteristicExtended point n c
  invFun y := if h : y ∈ openCell T n c then
    (openDiskChart n ((cellHomeomorph n c).symm ⟨y, h⟩)).val else 0
  source := maxBall n
  target := openCell T n c
  map_source' x hx := by
    obtain ⟨z, hz⟩ := (openDiskChart n).surjective ⟨x, hx⟩
    have he : (openDiskChart n z).val = x := congrArg Subtype.val hz
    change characteristicExtended point n c x ∈ _
    rw [← he, characteristicExtended_open]
    exact mem_range_self z
  map_target' y hy := by
    rw [dite_eq_left hy]
    exact (openDiskChart n _).property
  left_inv' x hx := by
    obtain ⟨z, hz⟩ := (openDiskChart n).surjective ⟨x, hx⟩
    have he : (openDiskChart n z).val = x := congrArg Subtype.val hz
    have hz' : interiorMap T n c z ∈ openCell T n c := mem_range_self z
    rw [← he, characteristicExtended_open, dite_eq_left hz']
    change (openDiskChart n ((cellHomeomorph n c).symm ((cellHomeomorph n c) z))).val = _
    rw [Homeomorph.symm_apply_apply]
  right_inv' y hy := by
    rw [dite_eq_left hy, characteristicExtended_open]
    exact congrArg Subtype.val ((cellHomeomorph n c).apply_symm_apply ⟨y, hy⟩)

private theorem cellPartialEquiv_closed (n : ℕ) (c : Cell T n) :
    cellPartialEquiv point n c '' maxClosedBall n = closedCell T n c := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw⟩ := (closedDiskChart n).surjective ⟨z, hz⟩
    change characteristicExtended point n c z ∈ _
    have he : (closedDiskChart n w).val = z := congrArg Subtype.val hw
    rw [← he, characteristicExtended_disk]
    exact mem_range_self w
  · rintro ⟨z, rfl⟩
    exact ⟨_, (closedDiskChart n z).property, characteristicExtended_disk point n c z⟩

private theorem cellPartialEquiv_open (n : ℕ) (c : Cell T n) :
    cellPartialEquiv point n c '' maxBall n = openCell T n c := by
  exact (cellPartialEquiv point n c).image_source_eq_target

/-- Transport the Euclidean characteristic disks of a P202 cell structure
to the maximum-norm disks of the shared based CW interface. -/
@[instance_reducible] def cwComplexOfCellStructure : Topology.CWComplex (univ : Set T) where
  cell := Cell T
  map := cellPartialEquiv point
  source_eq _ _ := rfl
  continuousOn n c := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (characteristic T n c).continuous.comp (closedDiskChart n).symm.continuous using 1
    funext x
    exact dite_eq_left x.property
  continuousOn_symm n c := by
    change ContinuousOn (cellPartialEquiv point n c).symm (openCell T n c)
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp
      ((openDiskChart n).continuous.comp (cellHomeomorph n c).symm.continuous) using 1
    funext x
    exact dite_eq_left x.property
  pairwiseDisjoint' := by
    intro a ha b hb hab
    rw [Function.onFun, cellPartialEquiv_open, cellPartialEquiv_open]
    exact CWStructure.disjoint_interiors ha hb hab
  mapsTo' n c := by
    classical
    obtain ⟨F, hF⟩ := CWStructure.closure_finite n c
    let indices (m : ℕ) := (F.toList.filterMap
      (fun d => if h : d.1 = m then some (h ▸ d.2) else none)).toFinset
    refine ⟨indices, ?_⟩
    intro x hx
    have hpre : (diskChart n).symm x ∈ Metric.sphere 0 1 := by
      rw [← diskChart_sphere n] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      simpa using hz
    let y : Sphere n := ⟨(diskChart n).symm x, hpre⟩
    let z := boundaryMap T n c y
    have hchart : (closedDiskChart n (boundaryInclusion n y)).val = x :=
      (diskChart n).apply_symm_apply x
    have hz : cellPartialEquiv point n c x = z := by
      change characteristicExtended point n c x = _
      rw [← hchart]
      exact characteristicExtended_disk point n c _
    rw [hz]
    obtain ⟨m, hm, a, ha⟩ := by
      have h := CWStructure.boundary_lands n c (mem_univ y)
      change z ∈ skeletonLT T n at h
      simpa only [skeletonLT, mem_iUnion, exists_prop] using h
    have hzF := hF (mem_range_self (boundaryInclusion n y))
    obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.mp hzF
    have he : (⟨m, a⟩ : Σ j, Cell T j) = d := by
      by_contra hne
      exact Set.disjoint_left.mp
        (CWStructure.disjoint_interiors (mem_univ ⟨m,a⟩) (mem_univ d) hne) ha hzd
    subst d
    have hI : a ∈ indices m := List.mem_toFinset.mpr <| List.mem_filterMap.mpr
      ⟨⟨m,a⟩, Finset.mem_toList.mpr hd, dite_eq_left rfl⟩
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, mem_iUnion.mpr ⟨a,
      mem_iUnion.mpr ⟨hI, ?_⟩⟩⟩⟩
    rw [cellPartialEquiv_closed]
    obtain ⟨v, hv⟩ := ha
    exact ⟨interiorInclusion m v, hv⟩
  closed' A _ h := by
    apply (CWStructure.weak_topology A).mpr
    intro n c
    have hn := h n c
    rw [cellPartialEquiv_closed] at hn
    have hpre := hn.preimage (characteristic T n c).continuous
    convert hpre using 1
    ext x
    exact ⟨fun hx => ⟨hx, mem_range_self x⟩, And.left⟩
  union' := by
    refine subset_antisymm (subset_univ _) ?_
    intro x _
    have hx : x ∈ ⋃ (n : ℕ) (c : Cell T n), openCell T n c := by
      rw [CWStructure.cover]
      exact mem_univ _
    obtain ⟨n, c, y, hy⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨n, c, ?_⟩
    rw [cellPartialEquiv_closed]
    exact ⟨interiorInclusion n y, hy⟩

/-- The CW realization of a simplicial set with a marked vertex. -/
def basedRealization {X : SSet.{u}} (a : X _⦋0⦌) : BasedCW.{u} := by
  let p := vertex a
  letI := KTheoryFoundations.Topology.realizationCWStructure X
  let C := cwComplexOfCellStructure p
  refine ⟨⟨realization.obj X, p⟩, inferInstance, C, ?_⟩
  let c : X.nonDegenerate 0 := ⟨a, by simp⟩
  refine ⟨c, ?_⟩
  change p ∈ cellPartialEquiv p 0 c '' maxBall 0
  rw [cellPartialEquiv_open]
  refine (realizationOpenCell_eq X 0 c p).mpr ?_
  refine ⟨Convexity.StdSimplex.single 0, ?_, rfl⟩
  intro j
  change Fin 1 at j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  simp

/-- The geometric realization with its zero cocycle as based vertex. -/
def realizedCocycleModel (n : ℕ) : BasedCW.{u} :=
  basedRealization (X := cocycleSpace n) (SimplicialCocycle.zero Δ[0] n)

/-- In degrees below the cocycle degree the only simplex is the zero cocycle. -/
theorem cocycleSpace_subsingleton {m n : ℕ} (h : m < n) :
    Subsingleton ((cocycleSpace.{u} n) _⦋m⦌) := by
  constructor
  intro a b
  apply SimplicialCocycle.ext_cochain
  intro x
  have hx : x ∈ (Δ[m] : SSet.{u}).degenerate n := by
    rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
    intro hnd
    have hi := ((SSet.stdSimplex.mem_nonDegenerate_iff_strictMono x).mp hnd).injective
    have hc := Fintype.card_le_of_injective x hi
    simp only [Fintype.card_fin] at hc
    omega
  exact (a.normalized x hx).trans (b.normalized x hx).symm

/-- Positive stages have no cells in dimensions strictly between zero and
the stage degree. -/
theorem realizedCocycleModel_no_intermediate_cells {m n : ℕ}
    (hm : 0 < m) (hn : m < n) :
    let K := realizedCocycleModel.{u} n
    letI := K.cells
    IsEmpty (Topology.CWComplex.cell (univ : Set K.toBasedSpace) m) := by
  change IsEmpty ((cocycleSpace.{u} n).nonDegenerate m)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let X := cocycleSpace.{u} n
  let c : X _⦋d⦌ := SimplicialCocycle.zero Δ[d] n
  let : Subsingleton (X _⦋d + 1⦌) := cocycleSpace_subsingleton hn
  constructor
  intro x
  have eq : x.val = X.σ 0 c := Subsingleton.elim _ _
  have hnd := x.property
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hnd
  exact hnd (eq.symm ▸ SSet.σ_mem_degenerate X 0 c)

/-- Every positive-degree model has one vertex and is path connected. -/
theorem realizedCocycleModel_pathConnected (n : ℕ) (hn : 0 < n) :
    PathConnectedSpace (realizedCocycleModel.{u} n).toBasedSpace := by
  let X := cocycleSpace.{u} n
  let a : X _⦋0⦌ := SimplicialCocycle.zero _ n
  let : Subsingleton (X _⦋0⦌) := cocycleSpace_subsingleton hn
  change PathConnectedSpace (realization.obj X)
  have h : ∀ x : realization.obj X, Joined x (vertex a) := by
    intro x
    obtain ⟨d, z, t, rfl⟩ := KTheoryFoundations.Topology.exists_simplexMap_eq X x
    let α : ⦋0⦌ ⟶ d := SimplexCategory.const _ _ 0
    have hz : X.map α.op z = a := Subsingleton.elim _ _
    let f := KTheoryFoundations.TopologyModelSpec.simplexMap z
    have hf : f (SimplexCategory.toTop.map α default) = vertex a := by
      have he := DFunLike.congr_fun
        (congrArg TopCat.Hom.hom (KTheoryFoundations.Topology.simplexOperators α z)) default
      exact he.trans (congrArg vertex hz)
    rw [← hf]
    exact (PathConnectedSpace.joined t _).map f.hom.continuous
  exact ⟨⟨vertex a⟩, fun x y => (h x).trans (h y).symm⟩

end Realization

section CohomologySuspension

open JointGeometry.Homology.Specs (Pair reducedHC reducedHCR reducedHomologyFunctor
  reducedCohomologyFunctor reducedRelativeCohomologyFunctor)
open JointGeometry.SpaceCofibers (basedCellular reducedPairProjection reducedQuotientComparison
  reducedQuotientComparison_projection)
open JointGeometry.SpaceCofibers.ConeGeometry
  (coneBaseHomeomorph coneQuotientHomeomorph coneGoodPair)
open JointGeometry.SpaceCofibers.Specs (pullback)
open P202Specs.GoodPairQuotient

open private coneSuspension coneSuspension_natural suspensionComparison baseComparison
  coneBoundaryIso pairBoundary from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConnectingComparison
open private reducedPairProjectionIso reducedPairProjection_natural
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

local instance (X : BasedCW.{u}) : T2Space X.toBasedSpace := X.hausdorff
local instance (X : BasedCW.{u}) : T2Space (basedCellular X).toBasedSpace := X.hausdorff

/-- The cone-normalized reduced mod-two suspension isomorphism. -/
def cohomologySuspension (X : BasedCW.{u}) (k : ℤ) :
    reducedHC F₂ X.space k ≅ reducedHC F₂ (suspension X.toBasedSpace).space (k + 1) :=
  coneSuspension F₂ (basedCellular X) k

theorem cohomologySuspension_natural {X Y : BasedCW.{u}}
    (f : BasedMap X.toBasedSpace Y.toBasedSpace) (k : ℤ) :
    pullback F₂ k f ≫ (cohomologySuspension X k).hom =
      (cohomologySuspension Y k).hom ≫ pullback F₂ (k + 1) (suspMap f) :=
  coneSuspension_natural F₂ (A := basedCellular X) (B := basedCellular Y) f k

private theorem singletonReducedHomology (S : BasedSpace.{u}) (j : ℤ) :
    Limits.IsZero ((reducedHomologyFunctor F₂ j).obj
      ((⟨S.space, {S.point}⟩ : Pair).sub)) := by
  let Q : Pair := ⟨S.space, {S.point}⟩
  let e : Q.sub ≃ₜ P202Specs.SingularDegreeZero.point.{u} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨S.point, rfl⟩
      left_inv := fun x => Subtype.ext (mem_singleton_iff.mp x.property).symm
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact (P202.SingularDegreeZero.pointReduced F₂ F₂ j).of_iso
    ((reducedHomologyFunctor F₂ j).mapIso (TopCat.isoOfHomeo e))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem cohomologySuspension_normalized (X : BasedCW.{u}) (k : ℤ) :
    IsSuspensionComparison X k (cohomologySuspension X k) := by
  let A := X.toBasedSpace
  let S := suspension A
  let P := JointGeometry.SpaceCofibers.Specs.ConeGeometry.conePair A
  let Q : Pair := ⟨S.space, {S.point}⟩
  let b : A.space ≅ P.sub := TopCat.isoOfHomeo (coneBaseHomeomorph A)
  let t := TopCat.isoOfHomeo (coneQuotientHomeomorph A)
  let g : quotientPair P ⟶ Q := ⟨t.hom, by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact suspMk_eq_point (Or.inr (Or.inl rfl))⟩
  let f : P ⟶ Q := quotientPairMap P ≫ g
  change ∃ (f : P ⟶ Q) (b : TopCat.of A ⟶ P.sub), _
  refine ⟨f, b.hom, fun _ => rfl, fun _ => rfl, ?_⟩
  intro h
  let := reducedPairProjectionIso F₂ Q (singletonReducedHomology S) (k + 1)
  let q := asIso (reducedPairProjection F₂ Q (k + 1))
  refine ⟨q.symm, rfl, ?_⟩
  let D := coneGoodPair (basedCellular X)
  let e : reducedHC F₂ (quotientSpace P) (k + 1) ≅ reducedHCR F₂ P (k + 1) :=
    reducedQuotientComparison F₂ D (k + 1)
  let F := reducedCohomologyFunctor F₂ (k + 1)
  let Fr := reducedRelativeCohomologyFunctor F₂ (k + 1)
  have hc : q.inv ≫ Fr.map f.op = F.map t.hom.op ≫ e.hom := by
    apply (cancel_epi q.hom).mp
    rw [Iso.hom_inv_id_assoc]
    rw [show f.op = g.op ≫ (quotientPairMap P).op from rfl, Fr.map_comp]
    have hh := reducedPairProjection_natural F₂ g (k + 1)
    change q.hom ≫ F.map t.hom.op =
      Fr.map g.op ≫ reducedPairProjection F₂ (quotientPair P) (k + 1) at hh
    erw [← Category.assoc q.hom, hh, Category.assoc]
    have hp : reducedPairProjection F₂ (quotientPair P) (k + 1) ≫ e.hom =
        Fr.map (quotientPairMap P).op := reducedQuotientComparison_projection F₂ D (k + 1)
    erw [hp]
  change (baseComparison F₂ A k).hom ≫ (cohomologySuspension X k).hom ≫
    q.inv ≫ Fr.map f.op = _
  rw [hc]
  let B := baseComparison F₂ A k
  let E := suspensionComparison F₂ (basedCellular X) (k + 1)
  let boundary := coneBoundaryIso F₂ A k
  change B.hom ≫ ((B.inv ≫ boundary.hom) ≫ E.inv) ≫ E.hom = boundary.hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

end CohomologySuspension

section CochainComplex

open CategoryTheory.Limits

private abbrev coefficient : ModuleCat.{u} F₂ :=
  ModuleCat.of F₂ (ULift.{u} F₂)

private abbrev normalizedChains (X : SSet.{u}) : ChainComplex (ModuleCat.{u} F₂) ℕ :=
  X.normalizedChainComplex coefficient

/-- Normalized cochains are functions that vanish on degenerate simplices. -/
abbrev NormalizedCochain (X : SSet.{u}) (n : ℕ) :=
  { a : X _⦋n⦌ → F₂ // ∀ x ∈ X.degenerate n, a x = 0 }

private def assembleCochain {X : SSet.{u}} {n : ℕ} (a : NormalizedCochain X n) :
    (normalizedChains X).X n ⟶ coefficient :=
  (X.isColimitCofanNormalizedChainComplex coefficient n).desc
    (Cofan.mk _ (fun x => a.val x.val • 𝟙 _))

private def simplexValue {X : SSet.{u}} {n : ℕ}
    (f : (normalizedChains X).X n ⟶ coefficient) (x : X _⦋n⦌) : F₂ :=
  (f.hom ((X.ιNormalizedChainComplex (R := coefficient) x).hom (ULift.up 1))).down

private theorem assembleCochain_ι {X : SSet.{u}} {n : ℕ}
    (a : NormalizedCochain X n) (x : X _⦋n⦌) :
    X.ιNormalizedChainComplex x ≫ assembleCochain a = a.val x • 𝟙 _ := by
  by_cases hx : x ∈ X.degenerate n
  · rw [X.ιNormalizedChainComplex_eq_zero x hx, a.property x hx, zero_smul, zero_comp]
  · have hx' : x ∈ X.nonDegenerate n := by
      rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate]
    exact (X.isColimitCofanNormalizedChainComplex coefficient n).fac
      (Cofan.mk _ (fun y => a.val y.val • 𝟙 _)) ⟨⟨x,hx'⟩⟩

private theorem simplexValue_assembleCochain {X : SSet.{u}} {n : ℕ}
    (a : NormalizedCochain X n) (x : X _⦋n⦌) :
    simplexValue (assembleCochain a) x = a.val x := by
  have h := congrArg (fun f : coefficient.{u} ⟶ coefficient.{u} =>
    (f.hom (ULift.up 1)).down) (assembleCochain_ι a x)
  exact h.trans (mul_one _)

private theorem simplexValue_injective {X : SSet.{u}} {n : ℕ} :
    Function.Injective (simplexValue (X := X) (n := n)) := by
  intro a b h
  apply X.normalizedChainComplex_hom_ext
  intro x _
  apply ModuleCat.hom_ext
  ext ⟨r⟩
  have hr : (ULift.up r : ULift.{u} F₂) = r • ULift.up 1 := by
    apply ULift.ext
    exact (mul_one r).symm
  rw [hr, map_smul, map_smul]
  exact congrArg (r • ·) (congrFun h x)

/-- The componentwise cochains agree with the dual of normalized simplicial chains. -/
def normalizedCochainEquiv (X : SSet.{u}) (n : ℕ) :
    NormalizedCochain X n ≃ ((normalizedChains X).X n ⟶ coefficient) where
  toFun := assembleCochain
  invFun a := ⟨simplexValue a, fun x hx => by
    unfold simplexValue
    rw [X.ιNormalizedChainComplex_eq_zero x hx]
    simp⟩
  left_inv a := Subtype.ext (funext (simplexValue_assembleCochain a))
  right_inv a := simplexValue_injective (funext (simplexValue_assembleCochain _))

/-- On normalized cochains the coboundary is the face sum in characteristic two. -/
def simplicialCoboundary {X : SSet.{u}} {n : ℕ} (a : NormalizedCochain X n) :
    NormalizedCochain X (n + 1) :=
  (normalizedCochainEquiv X (n + 1)).symm
    ((normalizedChains X).d (n + 1) n ≫ assembleCochain a)

private theorem simplexValue_d {X : SSet.{u}} {n : ℕ}
    (a : (normalizedChains X).X n ⟶ coefficient) (x : X _⦋n + 1⦌) :
    simplexValue ((normalizedChains X).d (n + 1) n ≫ a) x =
      ∑ i : Fin (n + 2), simplexValue a (X.δ i x) := by
  have h := X.ιNormalizedChainComplex_d_assoc x a
  let eval : (coefficient.{u} ⟶ coefficient.{u}) →+ F₂ :=
    { toFun := fun f => (f.hom (ULift.up 1)).down
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg eval h
  simp only [Preadditive.sum_comp, map_sum,
    ← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ZMod.neg_eq_self_mod_two, one_pow, one_smul] at he
  exact he

theorem simplicialCoboundary_apply {X : SSet.{u}} {n : ℕ}
    (a : NormalizedCochain X n) (x : X _⦋n + 1⦌) :
    (simplicialCoboundary a).val x = ∑ i : Fin (n + 2), a.val (X.δ i x) := by
  change simplexValue ((normalizedChains X).d (n + 1) n ≫ assembleCochain a) x = _
  rw [simplexValue_d]
  simp only [simplexValue_assembleCochain]

theorem simplicialCoboundary_squared {X : SSet.{u}} {n : ℕ}
    (a : NormalizedCochain X n) :
    (simplicialCoboundary (simplicialCoboundary a)).val = 0 := by
  have h : assembleCochain (simplicialCoboundary a) =
      (normalizedChains X).d (n + 1) n ≫ assembleCochain a :=
    (normalizedCochainEquiv X _).apply_symm_apply _
  funext x
  change simplexValue ((normalizedChains X).d (n + 2) (n + 1) ≫
    assembleCochain (simplicialCoboundary a)) x = 0
  rw [h, HomologicalComplex.d_comp_d_assoc, zero_comp]
  rfl

end CochainComplex

section CocycleHomotopy

open MonoidalCategory CartesianMonoidalCategory

@[reassoc]
theorem classifyCocycle_pullback {X Y : SSet.{u}} {n : ℕ}
    (f : X ⟶ Y) (a : SimplicialCocycle Y n) :
    f ≫ classifyCocycle a = classifyCocycle (a.pullback f) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change a.pullback ((SSet.yonedaEquiv (n := d.unop)).symm (f.app d x)) =
    (a.pullback f).pullback ((SSet.yonedaEquiv (n := d.unop)).symm x)
  rw [← SSet.yonedaEquiv_symm_comp]
  rfl

private def cylinderExtension {X : SSet.{u}} {n : ℕ} (b : NormalizedCochain X n) :
    NormalizedCochain (X ⊗ Δ[1]) n :=
  ⟨fun p => if p.2 0 = 1 then b.val p.1 else 0, by
    intro p hp
    have h := SSet.degenerate_app_apply hp (fst X Δ[1])
    change p.1 ∈ X.degenerate n at h
    simp [b.property p.1 h]⟩

private theorem cylinderExtension_zero {X : SSet.{u}} {n : ℕ}
    (b : NormalizedCochain X n) (x : X _⦋n⦌) :
    (cylinderExtension b).val (SSet.ι₀.app _ x) = 0 := by
  simp [cylinderExtension, SSet.ι₀_app_snd_apply]

private theorem cylinderExtension_one {X : SSet.{u}} {n : ℕ}
    (b : NormalizedCochain X n) (x : X _⦋n⦌) :
    (cylinderExtension b).val (SSet.ι₁.app _ x) = b.val x := by
  simp [cylinderExtension, SSet.ι₁_app_snd_apply, SSet.ι₁_app_fst]

private def cylinderCocycle {X : SSet.{u}} {n : ℕ}
    (a : SimplicialCocycle X (n + 1)) (b : NormalizedCochain X n) :
    SimplicialCocycle (X ⊗ Δ[1]) (n + 1) where
  cochain p := (a.pullback (fst X Δ[1])).cochain p +
    (simplicialCoboundary (cylinderExtension b)).val p
  normalized p hp := by
    rw [(a.pullback _).normalized p hp, (simplicialCoboundary _).property p hp, add_zero]
  closed p := by
    rw [Finset.sum_add_distrib, (a.pullback _).closed, zero_add]
    rw [← simplicialCoboundary_apply, simplicialCoboundary_squared]
    rfl

private theorem cylinderCocycle_zero {X : SSet.{u}} {n : ℕ}
    (a : SimplicialCocycle X (n + 1)) (b : NormalizedCochain X n) :
    (cylinderCocycle a b).pullback SSet.ι₀ = a := by
  apply SimplicialCocycle.ext_cochain
  intro x
  change a.cochain x + (simplicialCoboundary (cylinderExtension b)).val (SSet.ι₀.app _ x) = _
  simp only [simplicialCoboundary_apply, ← SSet.δ_naturality_apply SSet.ι₀,
    cylinderExtension_zero, Finset.sum_const_zero, add_zero]

private theorem cylinderCocycle_one {X : SSet.{u}} {n : ℕ}
    {a a' : SimplicialCocycle X (n + 1)} (b : NormalizedCochain X n)
    (h : ∀ x, a.cochain x + (simplicialCoboundary b).val x = a'.cochain x) :
    (cylinderCocycle a b).pullback SSet.ι₁ = a' := by
  apply SimplicialCocycle.ext_cochain
  intro x
  change a.cochain x + (simplicialCoboundary (cylinderExtension b)).val (SSet.ι₁.app _ x) = _
  simpa only [simplicialCoboundary_apply, ← SSet.δ_naturality_apply SSet.ι₁,
    cylinderExtension_one] using h x

/-- A normalized coboundary yields an actual simplicial homotopy of the
classifying maps by extending the lower cochain from the top end. -/
def homotopyOfCoboundary {X : SSet.{u}} {n : ℕ}
    {a a' : SimplicialCocycle X (n + 1)} (b : NormalizedCochain X n)
    (h : ∀ x, a.cochain x + (simplicialCoboundary b).val x = a'.cochain x) :
    SSet.Homotopy (classifyCocycle a) (classifyCocycle a') where
  h := classifyCocycle (cylinderCocycle a b)
  h₀ := by rw [classifyCocycle_pullback, cylinderCocycle_zero]; rfl
  h₁ := by rw [classifyCocycle_pullback, cylinderCocycle_one b h]; rfl
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact False.elim x.property

private def universalCocycle (n : ℕ) : SimplicialCocycle (cocycleSpace.{u} n) n :=
  evaluateCocycle (𝟙 _)

private theorem universalCocycle_pullback {X : SSet.{u}} {n : ℕ} (a : SimplicialCocycle X n) :
    (universalCocycle n).pullback (classifyCocycle a) = a := by
  change evaluateCocycle (classifyCocycle a) = a
  exact (simplicialCocycleEquiv X n).symm_apply_apply a

private theorem simplexValue_precomp {X Y : SSet.{u}} {n : ℕ} (f : X ⟶ Y)
    (a : (normalizedChains Y).X n ⟶ coefficient) (x : X _⦋n⦌) :
    simplexValue ((SSet.normalizedChainComplexMap f coefficient).f n ≫ a) x =
      simplexValue a (f.app _ x) := by
  unfold simplexValue
  have h := SSet.ι_normalizedChainComplexMap_f f coefficient x
  exact congrArg (fun g : coefficient.{u} ⟶ (normalizedChains Y).X n =>
    (a.hom (g.hom (ULift.up 1))).down) h

private theorem cocycleVanishing {X : SSet.{u}} {n : ℕ} (a : SimplicialCocycle X n) :
    (normalizedChains X).d (n + 1) n ≫ assembleCochain ⟨a.cochain, a.normalized⟩ = 0 := by
  apply simplexValue_injective
  funext x
  rw [simplexValue_d]
  simp only [simplexValue_assembleCochain]
  exact a.closed x

/-- A simplicial homotopy of classifying maps makes the two cocycles
differ by a normalized coboundary. -/
theorem coboundaryOfHomotopy {X : SSet.{u}} {n : ℕ}
    {a a' : SimplicialCocycle X (n + 1)}
    (H : SSet.Homotopy (classifyCocycle a) (classifyCocycle a')) :
    ∃ b : NormalizedCochain X n, ∀ x,
      a.cochain x + (simplicialCoboundary b).val x = a'.cochain x := by
  let Y := cocycleSpace.{u} (n + 1)
  let i := assembleCochain (X := Y)
    ⟨(universalCocycle (n + 1)).cochain, (universalCocycle (n + 1)).normalized⟩
  let h : Homotopy (SSet.normalizedChainComplexMap (classifyCocycle a) coefficient)
      (SSet.normalizedChainComplexMap (classifyCocycle a') coefficient) :=
    ((H.chainComplexMap coefficient).compLeft (X.fromNormalizedChainComplex coefficient)).compRight
      (Y.toNormalizedChainComplex coefficient)
  let b := (normalizedCochainEquiv X n).symm (h.hom n (n + 1) ≫ i)
  refine ⟨b, ?_⟩
  have hb : assembleCochain b = h.hom n (n + 1) ≫ i :=
    (normalizedCochainEquiv X n).apply_symm_apply _
  have hd : (normalizedChains (cocycleSpace (n + 1))).d (n + 1 + 1) (n + 1) ≫ i = 0 :=
    cocycleVanishing (universalCocycle (n + 1))
  have eq := h.comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at eq
  have eq' := congrArg (· ≫ i) eq
  simp only [Preadditive.add_comp, Category.assoc, hd, Limits.comp_zero, add_zero] at eq'
  rw [← hb] at eq'
  intro x
  let eval : ((normalizedChains X).X (n + 1) ⟶ coefficient) →+ F₂ :=
    { toFun := fun f => simplexValue f x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg eval eq'
  rw [map_add] at he
  change simplexValue ((SSet.normalizedChainComplexMap (classifyCocycle a)
      coefficient).f (n + 1) ≫ i) x =
    (simplicialCoboundary b).val x +
      simplexValue ((SSet.normalizedChainComplexMap (classifyCocycle a')
        coefficient).f (n + 1) ≫ i) x at he
  rw [simplexValue_precomp, simplexValue_precomp, simplexValue_assembleCochain,
    simplexValue_assembleCochain] at he
  change ((universalCocycle (n + 1)).pullback (classifyCocycle a)).cochain x =
    _ + ((universalCocycle (n + 1)).pullback (classifyCocycle a')).cochain x at he
  rw [universalCocycle_pullback, universalCocycle_pullback] at he
  rw [he, add_comm ((simplicialCoboundary b).val x), add_assoc, ZModModule.add_self, add_zero]

/-- A coboundary homotopy is stationary on the marked simplicial subspace
when both the lower cochain and the initial cocycle vanish there. -/
theorem homotopyOfCoboundary_constant {X W : SSet.{u}} {n : ℕ}
    {a a' : SimplicialCocycle X (n + 1)} (b : NormalizedCochain X n)
    (h : ∀ x, a.cochain x + (simplicialCoboundary b).val x = a'.cochain x)
    (j : W ⟶ X) (ha : a.pullback j = SimplicialCocycle.zero W (n + 1))
    (hb : ∀ x : W _⦋n⦌, b.val (j.app _ x) = 0) :
    (j ▷ Δ[1]) ≫ (homotopyOfCoboundary b h).h =
      SSet.const (SimplicialCocycle.zero Δ[0] (n + 1)) := by
  change (j ▷ Δ[1]) ≫ classifyCocycle (cylinderCocycle a b) = _
  rw [classifyCocycle_pullback]
  have hz : (cylinderCocycle a b).pullback (j ▷ Δ[1]) =
      SimplicialCocycle.zero (W ⊗ Δ[1]) (n + 1) := by
    apply SimplicialCocycle.ext_cochain
    intro x
    have ha' : a.cochain (j.app _ x.1) = 0 :=
      congrArg (fun a => a.cochain x.1) ha
    change a.cochain (j.app _ x.1) +
      (simplicialCoboundary (cylinderExtension b)).val ((j ▷ Δ[1]).app _ x) = 0
    rw [ha', zero_add, simplicialCoboundary_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [← SSet.δ_naturality_apply (j ▷ Δ[1])]
    change (if _ then b.val (j.app _ (((W ⊗ Δ[1]).δ i x).1)) else 0) = 0
    rw [hb]
    split <;> rfl
  rw [hz]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply SimplicialCocycle.ext_cochain
  intro t
  rfl

end CocycleHomotopy

section SimplicialClasses

open P202Specs.CohomologyPairs (dualComplexFunctor)
open CategoryTheory.Limits

/-- The three consecutive normalized cochain groups used in positive degree. -/
def cochainSlice (X : SSet.{u}) (n : ℕ) : ShortComplex (ModuleCat.{u} F₂) :=
  ((dualComplexFunctor F₂ (ULift.{u} F₂) (ComplexShape.down ℕ)).obj
    (op (normalizedChains X))).sc' n (n + 1) (n + 2)

/-- The degree-`n+1` simplicial cohomology group as cycles modulo boundaries. -/
abbrev SimplicialClasses (X : SSet.{u}) (n : ℕ) :=
  (cochainSlice X n).g.hom.ker ⧸ (cochainSlice X n).moduleCatToCycles.range

private def normalizedCycle {X : SSet.{u}} {n : ℕ} (a : SimplicialCocycle X (n + 1)) :
    (cochainSlice X n).g.hom.ker :=
  ⟨(assembleCochain ⟨a.cochain, a.normalized⟩).hom, by
    change (((normalizedChains X).d (n + 2) (n + 1)) ≫
      assembleCochain ⟨a.cochain, a.normalized⟩).hom = 0
    rw [cocycleVanishing a]
    rfl⟩

def simplicialClass {X : SSet.{u}} {n : ℕ} (a : SimplicialCocycle X (n + 1)) :
    SimplicialClasses X n :=
  Submodule.Quotient.mk (normalizedCycle a)

theorem simplicialClass_surjective (X : SSet.{u}) (n : ℕ) :
    Function.Surjective (simplicialClass (X := X) (n := n)) := by
  intro z
  refine Quotient.inductionOn' z ?_
  intro c
  let f : (normalizedChains X).X (n + 1) ⟶ coefficient := ModuleCat.ofHom c.val
  let a := (normalizedCochainEquiv X (n + 1)).symm f
  have hdf : (normalizedChains X).d (n + 2) (n + 1) ≫ f = 0 :=
    ModuleCat.hom_ext c.property
  let zc : SimplicialCocycle X (n + 1) :=
    ⟨a.val, a.property, fun x => by
      have h := simplexValue_d f x
      rw [hdf] at h
      exact h.symm⟩
  refine ⟨zc, congrArg Submodule.Quotient.mk ?_⟩
  apply Subtype.ext
  exact congrArg ModuleCat.Hom.hom ((normalizedCochainEquiv X _).apply_symm_apply f)

theorem simplicialClass_eq_iff {X : SSet.{u}} {n : ℕ}
    (a a' : SimplicialCocycle X (n + 1)) :
    simplicialClass a = simplicialClass a' ↔
      ∃ b : NormalizedCochain X n, ∀ x,
        a.cochain x + (simplicialCoboundary b).val x = a'.cochain x := by
  let S := cochainSlice X n
  change Submodule.Quotient.mk (normalizedCycle a) =
    (Submodule.Quotient.mk (normalizedCycle a') : SimplicialClasses X n) ↔ _
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨l, hl⟩
    let b := (normalizedCochainEquiv X n).symm (ModuleCat.ofHom l)
    have hb : assembleCochain b = ModuleCat.ofHom l :=
      (normalizedCochainEquiv X n).apply_symm_apply _
    refine ⟨b, fun x => ?_⟩
    have he := congrArg (fun c : S.g.hom.ker =>
      simplexValue (ModuleCat.ofHom c.val) x) hl
    change simplexValue ((normalizedChains X).d (n + 1) n ≫ ModuleCat.ofHom l) x =
      simplexValue (assembleCochain ⟨a.cochain, a.normalized⟩) x -
      simplexValue (assembleCochain ⟨a'.cochain, a'.normalized⟩) x at he
    erw [← hb] at he
    rw [simplexValue_assembleCochain, simplexValue_assembleCochain] at he
    change simplexValue ((normalizedChains X).d (n + 1) n ≫ assembleCochain b) x =
      a.cochain x - a'.cochain x at he
    change _ + simplexValue ((normalizedChains X).d (n + 1) n ≫ assembleCochain b) x = _
    rw [he, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, ← add_assoc, ZModModule.add_self, zero_add]
  · rintro ⟨b, hb⟩
    refine ⟨(assembleCochain b).hom, ?_⟩
    apply Subtype.ext
    have he : (normalizedChains X).d (n + 1) n ≫ assembleCochain b =
        assembleCochain ⟨a.cochain, a.normalized⟩ -
        assembleCochain ⟨a'.cochain, a'.normalized⟩ := by
      apply simplexValue_injective
      funext x
      change (simplicialCoboundary b).val x =
        simplexValue (assembleCochain ⟨a.cochain, a.normalized⟩) x -
        simplexValue (assembleCochain ⟨a'.cochain, a'.normalized⟩) x
      rw [simplexValue_assembleCochain, simplexValue_assembleCochain]
      change _ = a.cochain x - a'.cochain x
      rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, ← hb, ← add_assoc,
        ZModModule.add_self, zero_add]
    exact congrArg ModuleCat.Hom.hom he

/-- Positive simplicial cohomology classes correspond to simplicial homotopy
classes of maps into the cocycle model. -/
theorem simplicialClass_eq_iff_homotopy {X : SSet.{u}} {n : ℕ}
    (a a' : SimplicialCocycle X (n + 1)) :
    simplicialClass a = simplicialClass a' ↔
      Nonempty (SSet.Homotopy (classifyCocycle a) (classifyCocycle a')) := by
  rw [simplicialClass_eq_iff]
  exact ⟨fun ⟨b,h⟩ => ⟨homotopyOfCoboundary b h⟩, fun ⟨H⟩ => coboundaryOfHomotopy H⟩

/-- The simplicial homotopy quotient represents positive simplicial cohomology. -/
def simplicialRepresentability (X : SSet.{u}) (n : ℕ) :
    Quot (fun f g : X ⟶ cocycleSpace (n + 1) => Nonempty (SSet.Homotopy f g)) ≃
      SimplicialClasses X n := by
  let F := simplicialCocycleEquiv X (n + 1)
  let e := Quot.lift (fun f => simplicialClass (F.symm f)) (by
    intro f g h
    apply (simplicialClass_eq_iff_homotopy (F.symm f) (F.symm g)).mpr
    change Nonempty (SSet.Homotopy (F (F.symm f)) (F (F.symm g)))
    simpa only [Equiv.apply_symm_apply] using h)
  apply Equiv.ofBijective e
  constructor
  · intro q r
    refine Quot.inductionOn q (fun f => ?_)
    refine Quot.inductionOn r (fun g => ?_)
    intro he
    apply Quot.sound
    have hh :=
      (simplicialClass_eq_iff_homotopy (F.symm f) (F.symm g)).mp he
    change Nonempty (SSet.Homotopy (F (F.symm f)) (F (F.symm g))) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  · intro z
    obtain ⟨a, rfl⟩ := simplicialClass_surjective X n z
    refine ⟨Quot.mk _ (F a), ?_⟩
    change simplicialClass (F.symm (F a)) = _
    rw [F.symm_apply_apply]

end SimplicialClasses

end JointGeometry.EMSpaces

namespace JointGeometry.EMSpaces

open CategoryTheory.Limits HomologicalComplex
open P202Specs.CohomologyPairs (dualFunctor dualComplexFunctor)
open P202Specs.SingularChains
open JointGeometry.Homology.Specs (reducedCochains reducedCohomologyFunctor reducedHC)

section SingularComparison

private def nonnegativeDegrees : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun n : ℕ => (n : ℤ))
    (by intro i j h; exact Int.ofNat.inj h)
    (by intro i j; change j + 1 = i ↔ (j : ℤ) + 1 = i; exact_mod_cast Iff.rfl)

private instance : nonnegativeDegrees.IsRelIff where
  rel' i j h := by
    change (j : ℤ) + 1 = i at h
    change j + 1 = i
    exact_mod_cast h

private instance : nonnegativeDegrees.op.IsRelIff := inferInstance

private abbrev rawChains : SSet.{u} ⥤ ChainComplex (ModuleCat.{u} F₂) ℕ :=
  (SSet.chainComplexFunctor _).obj coefficient

private abbrev reducedNatChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} F₂) ℕ :=
  reducedFunctor F₂ F₂ ⋙ nonnegativeDegrees.restrictionFunctor _

set_option backward.isDefEq.respectTransparency false in
private def reducedNatIso : reducedNatChains.{u} ≅ chainFunctor F₂ F₂ :=
  NatIso.ofComponents (fun X =>
    Hom.isoOfComponents (reducedNonnegativeIso F₂ F₂ X) (by
      intro i j hij
      change j + 1 = i at hij
      subst i
      apply (cancel_epi (reducedNonnegativeIso F₂ F₂ X (j + 1)).inv).mp
      rw [Iso.inv_hom_id_assoc]
      exact (P202.SingularChains.reduced_boundary F₂ F₂ X j).symm)) (by
    intro X Y f
    apply Hom.ext
    funext i
    have hi : (degreeEmbedding (-1)).f (i + 1) = (i : ℤ) := by
      change (-1 : ℤ) + ((i + 1 : ℕ) : ℤ) = i
      omega
    change (extendMap (augmentedShiftedMap F₂ F₂ f) (degreeEmbedding (-1))).f (i : ℤ) ≫
        (reducedNonnegativeIso F₂ F₂ Y i).hom =
      (reducedNonnegativeIso F₂ F₂ X i).hom ≫ (chainMap F₂ F₂ f).f i
    rw [extendMap_f _ _ hi]
    change (reducedNonnegativeIso F₂ F₂ X i).hom ≫ (chainMap F₂ F₂ f).f i ≫
      (reducedNonnegativeIso F₂ F₂ Y i).inv ≫ (reducedNonnegativeIso F₂ F₂ Y i).hom = _
    simp)

private def singularRawIso : TopCat.toSSet ⋙ rawChains.{u} ≅ chainFunctor F₂ F₂ :=
  Functor.isoWhiskerLeft TopCat.toSSet
    (Functor.isoWhiskerRight
      ((SimplicialObject.whiskering _ _).mapIso
        (P202.SingularDegreeZero.coproductFinsuppNatIso.{0,0,u} F₂ F₂))
      (AlgebraicTopology.alternatingFaceMapComplex _))

private def singularChainComparison :
    reducedNatChains.{u} ≅ TopCat.toSSet ⋙ rawChains.{u} :=
  reducedNatIso ≪≫ singularRawIso.symm

private abbrev dualNat :=
  dualComplexFunctor F₂ (ULift.{u} F₂) (ComplexShape.down ℕ)

private abbrev normalizedCochainFunctor : SSet.{u}ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} F₂) ℕ :=
  (SSet.normalizedChainComplexFunctorObj (coefficient.{u})).op ⋙ dualNat

private abbrev simplicialCohomologyFunctor (n : ℕ) : SSet.{u}ᵒᵖ ⥤ ModuleCat.{u} F₂ :=
  normalizedCochainFunctor ⋙ HomologicalComplex.homologyFunctor _ _ n

private abbrev simplicialHC (X : SSet.{u}) (n : ℕ) :=
  (simplicialCohomologyFunctor n).obj (op X)

private def simplicialClassIso (X : SSet.{u}) (n : ℕ) :
    simplicialHC X (n + 1) ≅ ModuleCat.of F₂ (SimplicialClasses X n) :=
  ((normalizedCochainFunctor.obj (op X)).homologyIsoSc' n (n + 1) (n + 2)
    (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n + 1))) ≪≫ (cochainSlice X n).moduleCatHomologyIso

private def cochainCohomologyClass {X : SSet.{u}} {n : ℕ}
    (a : SimplicialCocycle X (n + 1)) : simplicialHC X (n + 1) :=
  (simplicialClassIso X n).inv (simplicialClass a)

private def dualHomotopyEquiv {K L : ChainComplex (ModuleCat.{u} F₂) ℕ}
    (e : HomotopyEquiv K L) :
    HomotopyEquiv (dualNat.obj (op L)) (dualNat.obj (op K)) :=
  (dualFunctor F₂ (ULift.{u} F₂)).mapHomotopyEquiv
    { hom := (opFunctor _ (.down ℕ)).map e.hom.op
      inv := (opFunctor _ (.down ℕ)).map e.inv.op
      homotopyHomInvId := by simpa using e.homotopyInvHomId.op
      homotopyInvHomId := by simpa using e.homotopyHomInvId.op }

private def normalizedToRawCohomology (n : ℕ) :
    simplicialCohomologyFunctor.{u} n ⟶ rawChains.op ⋙ dualNat ⋙
      HomologicalComplex.homologyFunctor _ _ n :=
  Functor.whiskerRight (NatTrans.op (SSet.toNormalizedChainComplexNatTrans (coefficient.{u})))
    (dualNat ⋙ HomologicalComplex.homologyFunctor _ _ n)

private instance (n : ℕ) (X : SSet.{u}ᵒᵖ) :
    IsIso ((normalizedToRawCohomology.{u} n).app X) :=
  (dualHomotopyEquiv (X.unop.homotopyEquivNormalizedChainComplex coefficient)).toHomologyIso n
    |>.isIso_hom

private def coefficientDualIso :
    dualFunctor F₂ (ULift.{u} F₂) ≅ dualFunctor.{0,0,u} F₂ F₂ :=
  NatIso.ofComponents
    (fun _ => (ULift.moduleEquiv : ULift.{u} F₂ ≃ₗ[F₂] F₂).congrRight.toModuleIso)
    (fun _ => rfl)

private def coefficientDualComplexIso :
    dualNat.{u} ≅ dualComplexFunctor F₂ F₂ (ComplexShape.down ℕ) :=
  Functor.isoWhiskerLeft (opFunctor _ _) (NatIso.mapHomologicalComplex coefficientDualIso _)

private abbrev nonnegativeReducedCochains : TopCat.{u}ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} F₂) ℕ :=
  reducedCochains F₂ ⋙ nonnegativeDegrees.op.restrictionFunctor _

private def nonnegativeReducedCochainsIso :
    (TopCat.toSSet ⋙ rawChains.{u}).op ⋙ dualNat.{u} ≅ nonnegativeReducedCochains.{u} :=
  (Functor.isoWhiskerRight (NatIso.op singularChainComparison) dualNat) ≪≫
  Functor.isoWhiskerLeft reducedNatChains.op coefficientDualComplexIso

private def nonnegativeReducedComparison (n : ℕ) :
    TopCat.toSSet.op ⋙ simplicialCohomologyFunctor.{u} n ≅
      nonnegativeReducedCochains.{u} ⋙ HomologicalComplex.homologyFunctor _ _ n := by
  letI := NatIso.isIso_of_isIso_app (normalizedToRawCohomology.{u} n)
  exact (Functor.isoWhiskerLeft TopCat.toSSet.op (asIso (normalizedToRawCohomology.{u} n))) ≪≫
  Functor.isoWhiskerRight nonnegativeReducedCochainsIso (HomologicalComplex.homologyFunctor _ _ n)

private def reducedHomologyRestrictionIso (n : ℕ) :
    nonnegativeReducedCochains.{u} ⋙ HomologicalComplex.homologyFunctor _ _ (n + 1) ≅
      reducedCohomologyFunctor F₂ (n + 1 : ℤ) := by
  let en := homologyFunctorIso' (ModuleCat.{u} F₂) (.up ℕ) n (n + 1) (n + 2)
    (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n + 1))
  let ez := homologyFunctorIso' (ModuleCat.{u} F₂) (.up ℤ) (n : ℤ) ((n : ℤ) + 1) ((n : ℤ) + 2)
    (show (ComplexShape.up ℤ).prev ((n : ℤ) + 1) = n by simp)
    (CochainComplex.next ℤ ((n : ℤ) + 1))
  exact Functor.isoWhiskerLeft nonnegativeReducedCochains en ≪≫
    (Functor.isoWhiskerLeft (reducedCochains F₂) ez).symm

/-- In positive degrees the normalized cochains of the singular simplicial set
compute the adopted reduced singular cohomology, naturally in the space. -/
private def singularCohomologyComparison (n : ℕ) :
    TopCat.toSSet.op ⋙ simplicialCohomologyFunctor.{u} (n + 1) ≅
      reducedCohomologyFunctor F₂ (n + 1 : ℤ) :=
  nonnegativeReducedComparison (n + 1) ≪≫ reducedHomologyRestrictionIso n

open KTheoryFoundations.SimplicialHomologySpec (normalizedChains)
open private mooreInclusion mooreInclusion_quasiIso from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology

set_option backward.isDefEq.respectTransparency false in
private def finsuppLiftIso :
    finsuppFunctor.{0,0,u} F₂ F₂ ≅ finsuppFunctor F₂ (ULift.{u} F₂) :=
  NatIso.ofComponents (fun J => (Finsupp.mapRange.linearEquiv
    (α := J) (ULift.moduleEquiv : ULift.{u} F₂ ≃ₗ[F₂] F₂).symm).toModuleIso) (by
    intro I J f
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro i a
    simp [finsuppFunctor, Finsupp.mapRange_single])

private def rawFinsuppIso :
    rawChains.{u} ≅ (SimplicialObject.whiskering _ _).obj
      (finsuppFunctor F₂ (ULift.{u} F₂)) ⋙ AlgebraicTopology.alternatingFaceMapComplex _ :=
  Functor.isoWhiskerRight ((SimplicialObject.whiskering _ _).mapIso
    (P202.SingularDegreeZero.coproductFinsuppNatIso.{0,0,u} F₂ F₂ ≪≫ finsuppLiftIso)) _

set_option backward.isDefEq.respectTransparency false in
private theorem unitNormalizedQuasiIso (X : SSet.{u}) :
    QuasiIso ((SSet.normalizedChainComplexFunctorObj coefficient).map (sSetTopAdj.unit.app X)) := by
  let f : X ⟶ TopCat.toSSet.obj (SSet.toTop.obj X) := sSetTopAdj.unit.app X
  let A := coefficient.{u}
  let i := mooreInclusion A
  let e := rawFinsuppIso.{u}
  have := mooreInclusion_quasiIso A X
  have := mooreInclusion_quasiIso A (TopCat.toSSet.obj (SSet.toTop.obj X))
  have : QuasiIso (((KTheoryFoundations.SimplicialHomologySpec.normalizedChains F₂).obj A).map f) :=
    KTheoryFoundations.SimplicialHomology.realizationComparison A X
  have hb : QuasiIso
      (((SimplicialObject.whiskering _ _).obj (finsuppFunctor F₂ (ULift.{u} F₂)) ⋙
        AlgebraicTopology.alternatingFaceMapComplex _).map f) := by
    apply (quasiIso_iff_comp_left (i.app X) _).mp
    exact (i.naturality f) ▸ (quasiIso_comp _ _)
  have hraw : QuasiIso (rawChains.map f) := by
    apply (quasiIso_iff_comp_right _ (e.hom.app _)).mp
    rw [e.hom.naturality f]
    exact quasiIso_comp _ _
  let t := SSet.toNormalizedChainComplexNatTrans A
  have : QuasiIso (t.app X) := X.homotopyEquivNormalizedChainComplex A |>.quasiIso_hom
  have : QuasiIso (t.app (TopCat.toSSet.obj (SSet.toTop.obj X))) :=
    (TopCat.toSSet.obj (SSet.toTop.obj X)).homotopyEquivNormalizedChainComplex A |>.quasiIso_hom
  apply (quasiIso_iff_comp_left (t.app X) _).mp
  exact (t.naturality f) ▸ (quasiIso_comp _ _)

private theorem unitSimplicialCohomologyIso (X : SSet.{u}) (n : ℕ) :
    IsIso ((simplicialCohomologyFunctor n).map (sSetTopAdj.unit.app X).op) := by
  let H := SSet.normalizedChainComplexFunctorObj coefficient.{u}
  let f : H.obj X ⟶ H.obj (TopCat.toSSet.obj (SSet.toTop.obj X)) := H.map (sSetTopAdj.unit.app X)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let (m : ℕ) : Projective ((H.obj X).X m) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis F₂ ((H.obj X).X m))
  let (m : ℕ) : Projective ((H.obj (TopCat.toSSet.obj (SSet.toTop.obj X))).X m) :=
    ModuleCat.projective_of_free
      (Module.Free.chooseBasis F₂ ((H.obj (TopCat.toSSet.obj (SSet.toTop.obj X))).X m))
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective f).mp (unitNormalizedQuasiIso X)
  change IsIso (homologyMap (dualNat.map f.op) n)
  rw [← he]
  exact ((dualHomotopyEquiv e).toHomologyIso n).isIso_hom

private def classOfCycle {S : ShortComplex (ModuleCat.{u} F₂)} (z : S.g.hom.ker) :
    S.homology :=
  S.moduleCatHomologyIso.inv (Submodule.Quotient.mk z)

set_option backward.isDefEq.respectTransparency false in
private theorem classOfCycle_naturality {S T : ShortComplex (ModuleCat.{u} F₂)}
    (φ : S ⟶ T) (z : S.g.hom.ker) (w : T.g.hom.ker) (h : φ.τ₂ z.val = w.val) :
    ShortComplex.homologyMap φ (classOfCycle z) = classOfCycle w := by
  have hc : ShortComplex.cyclesMap φ (S.moduleCatCyclesIso.inv z) =
      T.moduleCatCyclesIso.inv w := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    change (ShortComplex.cyclesMap φ ≫ T.iCycles) (S.moduleCatCyclesIso.inv z) =
      (T.moduleCatCyclesIso.inv ≫ T.iCycles) w
    rw [ShortComplex.cyclesMap_i, ShortComplex.moduleCatCyclesIso_inv_iCycles]
    change φ.τ₂ ((S.moduleCatCyclesIso.inv ≫ S.iCycles) z) = _
    rw [ShortComplex.moduleCatCyclesIso_inv_iCycles]
    exact h
  have hz (A : ShortComplex (ModuleCat.{u} F₂)) (v : A.g.hom.ker) :
      classOfCycle v = A.homologyπ (A.moduleCatCyclesIso.inv v) := by
    exact (DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom A.moduleCatCyclesIso_inv_π) v).symm
  rw [hz S, hz T]
  change (S.homologyπ ≫ ShortComplex.homologyMap φ) (S.moduleCatCyclesIso.inv z) = _
  rw [ShortComplex.homologyπ_naturality]
  exact congrArg T.homologyπ hc

private abbrev hcToSlice (n : ℕ) :=
  homologyFunctorIso' (ModuleCat.{u} F₂) (.up ℕ) n (n + 1) (n + 2)
    (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n + 1))

set_option backward.isDefEq.respectTransparency false in
private theorem cochainCohomologyClass_natural {X Y : SSet.{u}} {n : ℕ}
    (f : X ⟶ Y) (a : SimplicialCocycle Y (n + 1)) :
    (simplicialCohomologyFunctor (n + 1)).map f.op (cochainCohomologyClass a) =
      cochainCohomologyClass (a.pullback f) := by
  let KY := normalizedCochainFunctor.{u}.obj (op Y)
  let KX := normalizedCochainFunctor.{u}.obj (op X)
  let g := normalizedCochainFunctor.{u}.map f.op
  let φ : cochainSlice Y n ⟶ cochainSlice X n :=
    (shortComplexFunctor' _ _ n (n + 1) (n + 2)).map g
  have hc := (hcToSlice n).inv.naturality g
  have hτ : φ.τ₂ (normalizedCycle a).val = (normalizedCycle (a.pullback f)).val := by
    change (((SSet.normalizedChainComplexMap f coefficient).f (n + 1)) ≫
      assembleCochain ⟨a.cochain, a.normalized⟩).hom =
      (assembleCochain ⟨(a.pullback f).cochain, (a.pullback f).normalized⟩).hom
    apply congrArg ModuleCat.Hom.hom
    apply simplexValue_injective
    funext x
    rw [simplexValue_precomp, simplexValue_assembleCochain, simplexValue_assembleCochain]
    rfl
  change ((hcToSlice n).inv.app KY ≫ (simplicialCohomologyFunctor (n + 1)).map f.op)
      (classOfCycle (normalizedCycle a)) =
    (hcToSlice n).inv.app KX (classOfCycle (normalizedCycle (a.pullback f)))
  change ShortComplex.homologyMap φ ≫ (hcToSlice n).inv.app KX =
    (hcToSlice n).inv.app KY ≫ (simplicialCohomologyFunctor (n + 1)).map f.op at hc
  erw [← hc]
  exact congrArg ((hcToSlice n).inv.app KX) (classOfCycle_naturality φ _ _ hτ)

end SingularComparison


section PointedComparison

open MonoidalCategory CartesianMonoidalCategory
open KTheoryFoundations.TopologyModelSpec (realization vertex)
open KTheoryFoundations.Topology (vertexNaturality)

private abbrev realizationAt {X : SSet.{u}} (a : X _⦋0⦌) : BasedSpace.{u} :=
  ⟨realization.obj X, vertex a⟩

private def realizeBasedMap {X Y : SSet.{u}} {a : X _⦋0⦌} {b : Y _⦋0⦌}
    (f : X ⟶ Y) (hf : f.app _ a = b) : BasedMap (realizationAt a) (realizationAt b) :=
  ⟨(realization.map f).hom, (vertexNaturality f a).trans (congrArg vertex hf)⟩

open private productInverse productInverseCurried productProjection productInverse_projection
  productInverse_endpoint intervalVertex_zero intervalVertex_one realizationMap_const
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def vertexTrack {X : SSet.{u}} (a : X _⦋0⦌) : Δ[1] ⟶ X ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _)

private theorem productInverse_onVertex {X : SSet.{u}} (a : X _⦋0⦌)
    (t : realization.obj (Δ[1] : SSet.{u})) :
    productInverse (vertex a, t) = realization.map (vertexTrack a) t := by
  refine (congrArg productInverse ?_).trans (productInverse_projection _ _ _)
  apply Prod.ext
  · change vertex a = realization.map (fst _ _) (realization.map (vertexTrack a) t)
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
    exact (realizationMap_const a t).symm
  · change t = realization.map (snd _ _) (realization.map (vertexTrack a) t)
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
    change t = realization.map (𝟙 _) t
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem realizeBasedHomotopy {X Y : SSet.{u}} {a : X _⦋0⦌} {b : Y _⦋0⦌}
    {f g : X ⟶ Y} (hf : f.app _ a = b) (hg : g.app _ a = b)
    (H : SSet.Homotopy f g) (h : vertexTrack a ≫ H.h = SSet.const b) :
    (realizeBasedMap f hf).hom.HomotopicRel (realizeBasedMap g hg).hom
      {(realizationAt a).point} := by
  let : LocallyCompactSpace (realization.obj (Δ[1] : SSet.{u})) :=
    (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).locallyCompactSpace_iff.mpr inferInstance
  have hc : Continuous (productInverse (X := X) (Y := Δ[1])) :=
    ContinuousMap.continuous_uncurry_of_continuous (productInverseCurried X Δ[1])
  let t (r : I) := SSet.stdSimplex.toTopObjIsoI.{u}.inv (ULift.up r)
  have ht : Continuous t :=
    SSet.stdSimplex.toTopObjIsoI.inv.hom.continuous.comp continuous_uliftUp
  let F : C(I × (realizationAt a), realizationAt b) :=
    ⟨fun p => realization.map H.h (productInverse (p.2, t p.1)),
      (realization.map H.h).hom.continuous.comp
        (hc.comp (continuous_snd.prodMk (ht.comp continuous_fst)))⟩
  refine ⟨⟨⟨F, ?_, ?_⟩, ?_⟩⟩
  · intro x
    change realization.map H.h (productInverse (x, t 0)) = realization.map f x
    rw [show t 0 = vertex (SSet.stdSimplex.obj₀Equiv.symm 0) from intervalVertex_zero.symm,
      productInverse_endpoint]
    change realization.map H.h (realization.map SSet.ι₀ x) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, H.h₀]
  · intro x
    change realization.map H.h (productInverse (x, t 1)) = realization.map g x
    rw [show t 1 = vertex (SSet.stdSimplex.obj₀Equiv.symm 1) from intervalVertex_one.symm,
      productInverse_endpoint]
    change realization.map H.h (realization.map SSet.ι₁ x) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, H.h₁]
  · intro r x hx
    have he : x = (realizationAt a).point := mem_singleton_iff.mp hx
    subst x
    change realization.map H.h (productInverse (vertex a, t r)) = realization.map f (vertex a)
    rw [productInverse_onVertex, ← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, h,
      realizationMap_const, vertexNaturality f a, hf]

private theorem classifyingMap_preserves_vertex {X : SSet.{u}} (a : X _⦋0⦌) {n : ℕ}
    (z : SimplicialCocycle X (n + 1)) :
    (classifyCocycle z).app _ a = SimplicialCocycle.zero Δ[0] (n + 1) :=
  (cocycleSpace_subsingleton (Nat.succ_pos n)).elim _ _

private def realizeClassifyingMap {X : SSet.{u}} (a : X _⦋0⦌) {n : ℕ}
    (z : SimplicialCocycle X (n + 1)) :
    BasedMap (realizationAt a) (realizedCocycleModel (n + 1)).toBasedSpace :=
  realizeBasedMap (classifyCocycle z) (classifyingMap_preserves_vertex a z)

private theorem simplex_degenerate_below_dimension {m n : ℕ} (h : m < n)
    (x : (Δ[m] : SSet.{u}) _⦋n⦌) : x ∈ (Δ[m] : SSet.{u}).degenerate n := by
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
  intro hnd
  have hi := ((SSet.stdSimplex.mem_nonDegenerate_iff_strictMono x).mp hnd).injective
  have hc := Fintype.card_le_of_injective x hi
  simp only [Fintype.card_fin] at hc
  omega

private theorem pointedCoboundary {X : SSet.{u}} (a : X _⦋0⦌) {n : ℕ}
    {z w : SimplicialCocycle X (n + 1)} (h : simplicialClass z = simplicialClass w) :
    ∃ b : NormalizedCochain X n,
      (∀ x, z.cochain x + (simplicialCoboundary b).val x = w.cochain x) ∧
      ∀ x : (Δ[0] : SSet.{u}) _⦋n⦌, b.val ((SSet.const a).app _ x) = 0 := by
  obtain ⟨b, hb⟩ := (simplicialClass_eq_iff z w).mp h
  cases n with
  | zero =>
    let c : NormalizedCochain X 0 :=
      ⟨fun x => b.val x - b.val a, by simp⟩
    refine ⟨c, ?_, ?_⟩
    · intro x
      rw [simplicialCoboundary_apply]
      change z.cochain x + ∑ i : Fin 2, (b.val (X.δ i x) - b.val a) = w.cochain x
      rw [Finset.sum_sub_distrib, Fin.sum_univ_two (fun _ => b.val a), ZModModule.add_self,
        sub_zero, ← simplicialCoboundary_apply]
      exact hb x
    · intro x
      change b.val (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a) - b.val a = 0
      have eq : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      rw [eq, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, sub_self]
  | succ n =>
    exact ⟨b, hb, fun x => b.property _ (SSet.degenerate_app_apply
      (simplex_degenerate_below_dimension (Nat.succ_pos n) x) (SSet.const a))⟩

private theorem realizeClassifyingMap_class {X : SSet.{u}} (a : X _⦋0⦌) {n : ℕ}
    {z w : SimplicialCocycle X (n + 1)} (h : simplicialClass z = simplicialClass w) :
    (realizeClassifyingMap a z).hom.HomotopicRel (realizeClassifyingMap a w).hom
      {(realizationAt a).point} := by
  obtain ⟨b, hb, hb₀⟩ := pointedCoboundary a h
  let j : (Δ[0] : SSet.{u}) ⟶ X := SSet.const a
  have hz : z.pullback j = SimplicialCocycle.zero Δ[0] (n + 1) :=
    (cocycleSpace_subsingleton (Nat.succ_pos n)).elim _ _
  let H := homotopyOfCoboundary b hb
  let l : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  have hl : l ≫ (j ▷ Δ[1]) = vertexTrack a := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [vertexTrack, l, j]
    · simp [vertexTrack, l]
  have hH : vertexTrack a ≫ H.h = SSet.const (SimplicialCocycle.zero Δ[0] (n + 1)) := by
    rw [← hl, Category.assoc, homotopyOfCoboundary_constant b hb j hz hb₀]
    exact SSet.comp_const _ _
  exact realizeBasedHomotopy (classifyingMap_preserves_vertex a z)
    (classifyingMap_preserves_vertex a w) H hH

private def realizationCohomologyIso (X : SSet.{u}) (n : ℕ) :
    reducedHC F₂ (realization.obj X) (n + 1 : ℤ) ≅ simplicialHC X (n + 1) :=
  ((singularCohomologyComparison n).app (op (realization.obj X))).symm ≪≫
    letI := unitSimplicialCohomologyIso X (n + 1)
    asIso ((simplicialCohomologyFunctor (n + 1)).map (sSetTopAdj.unit.app X).op)

set_option backward.isDefEq.respectTransparency false in
private theorem realizationCohomologyIso_natural {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    (reducedCohomologyFunctor F₂ (n + 1 : ℤ)).map (realization.map f).op ≫
        (realizationCohomologyIso X n).hom =
      (realizationCohomologyIso Y n).hom ≫ (simplicialCohomologyFunctor (n + 1)).map f.op := by
  let S := simplicialCohomologyFunctor.{u} (n + 1)
  let T := singularCohomologyComparison.{u} n
  have h := T.inv.naturality (realization.map f).op
  change _ ≫ ((T.inv.app _) ≫ S.map (sSetTopAdj.unit.app X).op) =
    (T.inv.app _ ≫ S.map (sSetTopAdj.unit.app Y).op) ≫ _
  rw [← Category.assoc, h, Category.assoc, Category.assoc]
  congr 1
  change S.map (TopCat.toSSet.map (realization.map f)).op ≫ S.map (sSetTopAdj.unit.app X).op =
    S.map (sSetTopAdj.unit.app Y).op ≫ S.map f.op
  rw [← S.map_comp, ← S.map_comp, ← op_comp, ← op_comp]
  exact S.congr_map (congrArg Quiver.Hom.op (sSetTopAdj.unit.naturality f).symm)

/-- The universal reduced singular class of the positive cocycle stage. -/
def universalRealizationClass (n : ℕ) :
    reducedHC F₂ (realizedCocycleModel.{u} (n + 1)).space (n + 1 : ℤ) :=
  (realizationCohomologyIso (cocycleSpace (n + 1)) n).inv
    (cochainCohomologyClass (universalCocycle (n + 1)))

set_option backward.isDefEq.respectTransparency false in
private theorem realizationClassifies {X : SSet.{u}} (a : X _⦋0⦌) {n : ℕ}
    (z : SimplicialCocycle X (n + 1)) :
    JointGeometry.SpaceCofibers.Specs.pullback F₂ (n + 1 : ℤ)
      (realizeClassifyingMap a z) (universalRealizationClass n) =
      (realizationCohomologyIso X n).inv (cochainCohomologyClass z) := by
  let U := realizationCohomologyIso (cocycleSpace.{u} (n + 1)) n
  let V := realizationCohomologyIso X n
  apply (ModuleCat.mono_iff_injective V.hom).mp inferInstance
  change ((_ ≫ V.hom) (U.inv (cochainCohomologyClass (universalCocycle (n + 1))))) =
    (V.inv ≫ V.hom) (cochainCohomologyClass z)
  change (((reducedCohomologyFunctor F₂ (n + 1 : ℤ)).map
      (realization.map (classifyCocycle z)).op ≫ V.hom)
      (U.inv (cochainCohomologyClass (universalCocycle (n + 1))))) = _
  rw [realizationCohomologyIso_natural, V.inv_hom_id]
  change (simplicialCohomologyFunctor (n + 1)).map (classifyCocycle z).op
      ((U.inv ≫ U.hom) (cochainCohomologyClass (universalCocycle (n + 1)))) = _
  rw [U.inv_hom_id]
  change (simplicialCohomologyFunctor (n + 1)).map (classifyCocycle z).op
      (cochainCohomologyClass (universalCocycle (n + 1))) = cochainCohomologyClass z
  rw [cochainCohomologyClass_natural, universalCocycle_pullback]

open JointGeometry.SpaceCofibers.Specs (pullback HasBasedInverse)

private abbrev IsBasedHomotopic {X Y : BasedSpace.{u}} (f g : BasedMap X Y) :=
  f.hom.HomotopicRel g.hom {X.point}

private theorem precomposeBased {X Y Z : BasedSpace.{u}} {f g : BasedMap Y Z}
    (h : IsBasedHomotopic f g) (e : BasedMap X Y) :
    IsBasedHomotopic (f.comp e) (g.comp e) :=
  h.map fun H =>
    { toHomotopy := H.toHomotopy.compContinuousMap e.hom
      prop' t x hx := H.prop' t (e x) (by
        rw [mem_singleton_iff.mp hx, e.point_eq]
        exact mem_singleton _) }

private theorem postcomposeBased {X Y Z : BasedSpace.{u}} {f g : BasedMap X Y}
    (h : IsBasedHomotopic f g) (e : BasedMap Y Z) :
    IsBasedHomotopic (e.comp f) (e.comp g) :=
  h.comp_continuousMap e.hom

open private exists_pointedLeftInverse from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedSimplicialModel
open private realizationOpenCell_eq from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem basedHomotopyInverse {X Y : BasedSpace.{u}}
    [P202.Cellular.CWStructure X] [P202.Cellular.CWStructure Y]
    (hx : X.point ∈ P202.Cellular.skeleton X 0) (hy : Y.point ∈ P202.Cellular.skeleton Y 0)
    (f : BasedMap X Y) (hf : P202Specs.Topology.HasHomotopyInverse f.hom) :
    HasBasedInverse f := by
  obtain ⟨A, hA⟩ := P202.Topology.CellularApproximation.exists_vertexSubcomplex X.point hx
  obtain ⟨B, hB⟩ := P202.Topology.CellularApproximation.exists_vertexSubcomplex Y.point hy
  obtain ⟨g, ⟨H⟩, K⟩ := hf
  let F : KTheoryFoundations.TopologyModelSpec.BasedMap X.point Y.point := ⟨f.hom, f.point_eq⟩
  obtain ⟨v, hleft, hv⟩ := exists_pointedLeftInverse A hA B hB F g H
  have hfv : (f.hom.comp v.map).Homotopic (ContinuousMap.id Y) :=
    ((ContinuousMap.Homotopic.refl f.hom).comp hv).trans K
  obtain ⟨H'⟩ := hfv
  obtain ⟨w, hright, _⟩ := exists_pointedLeftInverse B hB A hA v f.hom H'
  let V : BasedMap Y X := ⟨v.map, v.point⟩
  let W : BasedMap X Y := ⟨w.map, w.point⟩
  have L : IsBasedHomotopic (V.comp f) (BasedMap.id X) := hleft
  have R : IsBasedHomotopic (W.comp V) (BasedMap.id Y) := hright
  refine ⟨V, L, ?_⟩
  have h₁ := precomposeBased R (f.comp V)
  have h₂ := postcomposeBased (precomposeBased L V) W
  exact h₁.symm.trans (h₂.trans R)

private def singularVertex (X : BasedSpace.{u}) : (TopCat.toSSet.obj X.space) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm X.point

private def singularCounitMap (X : BasedSpace.{u}) :
    BasedMap (realizationAt (singularVertex X)) X :=
  ⟨(sSetTopAdj.counit.app X.space).hom,
    KTheoryFoundations.Homotopy.SingularPathPullback.counit_vertex X.space X.point⟩

private theorem singularCounitBasedInverse (X : BasedCW.{u}) :
    HasBasedInverse (singularCounitMap X.toBasedSpace) := by
  let a := singularVertex X.toBasedSpace
  let : P202.Cellular.CWStructure (realizationAt a) :=
    KTheoryFoundations.Topology.realizationCWStructure _
  let := JointGeometry.SpaceCofibers.cwStructure X
  have hx : (realizationAt a).point ∈ P202.Cellular.skeleton (realizationAt a) 0 := by
    let c : (TopCat.toSSet.obj X.space).nonDegenerate 0 := ⟨a, by simp⟩
    refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨le_refl (0 : ℤ), mem_iUnion.mpr ⟨c, ?_⟩⟩⟩
    apply (realizationOpenCell_eq _ _ c _).mpr
    refine ⟨Convexity.StdSimplex.single 0, ?_, rfl⟩
    intro j
    change Fin 1 at j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    simp
  apply basedHomotopyInverse (X := realizationAt a) (Y := X.toBasedSpace) hx
    (JointGeometry.SpaceCofibers.basedCellular X).vertex
  apply P202.Topology.whitehead
  exact (KTheoryFoundations.Topology.whiteheadCompatibility _).mp
    (KTheoryFoundations.Homotopy.SingularPathPullback.singularCounit_weakEquivalence X.space)

private theorem pullback_comp_apply {X Y Z : BasedSpace.{u}}
    (f : BasedMap X Y) (g : BasedMap Y Z) (k : ℤ) (x : reducedHC F₂ Z.space k) :
    pullback F₂ k (g.comp f) x = pullback F₂ k f (pullback F₂ k g x) := by
  let F := reducedCohomologyFunctor F₂ k
  change F.map (TopCat.ofHom f.hom ≫ TopCat.ofHom g.hom).op x = _
  rw [op_comp, F.map_comp]
  rfl

private theorem pullback_id_apply (X : BasedSpace.{u}) (k : ℤ)
    (x : reducedHC F₂ X.space k) : pullback F₂ k (.id X) x = x := by
  let F := reducedCohomologyFunctor F₂ k
  change F.map (𝟙 (op X.space)) x = x
  rw [F.map_id]
  rfl

private theorem pullback_homotopic {X Y : BasedSpace.{u}} {f g : BasedMap X Y}
    (h : f.hom.Homotopic g.hom) (k : ℤ) : pullback F₂ k f = pullback F₂ k g := by
  obtain ⟨H⟩ := h
  let prism := P202.PrismHomotopy.reducedPrism F₂ F₂
    (X := X.space) (Y := Y.space) (f := TopCat.ofHom f.hom) (g := TopCat.ofHom g.hom) H
  exact (((dualFunctor F₂ F₂).mapHomotopy prism.op).homologyMap_eq k).symm

set_option backward.isDefEq.respectTransparency false in
private theorem counitPullbackComparison (X : BasedSpace.{u}) (n : ℕ) :
    pullback F₂ (n + 1 : ℤ) (singularCounitMap X) ≫
      (realizationCohomologyIso (TopCat.toSSet.obj X.space) n).hom =
      (singularCohomologyComparison n).inv.app (op X.space) := by
  let S := simplicialCohomologyFunctor.{u} (n + 1)
  let T := singularCohomologyComparison.{u} n
  let f : realization.obj (TopCat.toSSet.obj X.space) ⟶ X.space := sSetTopAdj.counit.app X.space
  let t := sSetTopAdj.unit.app (TopCat.toSSet.obj X.space)
  have h := T.inv.naturality f.op
  change (reducedCohomologyFunctor F₂ (n + 1 : ℤ)).map f.op ≫
      T.inv.app (op (realization.obj (TopCat.toSSet.obj X.space))) ≫ S.map t.op =
    T.inv.app (op X.space)
  rw [← Category.assoc, h, Category.assoc]
  change T.inv.app (op X.space) ≫ (S.map (TopCat.toSSet.map f).op ≫ S.map t.op) = _
  rw [← S.map_comp, ← op_comp, sSetTopAdj.right_triangle_components]
  change T.inv.app (op X.space) ≫ S.map (𝟙 (op (TopCat.toSSet.obj X.space))) = _
  erw [S.map_id, Category.comp_id]

private theorem singularClassifies (X : BasedSpace.{u}) {n : ℕ}
    (z : SimplicialCocycle (TopCat.toSSet.obj X.space) (n + 1)) :
    pullback F₂ (n + 1 : ℤ) (realizeClassifyingMap (singularVertex X) z)
        (universalRealizationClass n) =
      pullback F₂ (n + 1 : ℤ) (singularCounitMap X)
        ((singularCohomologyComparison n).hom.app (op X.space) (cochainCohomologyClass z)) := by
  rw [realizationClassifies]
  let E := realizationCohomologyIso (TopCat.toSSet.obj X.space) n
  apply (ModuleCat.mono_iff_injective E.hom).mp inferInstance
  change (E.inv ≫ E.hom) (cochainCohomologyClass z) =
    ((singularCohomologyComparison n).hom.app (op X.space) ≫
      (pullback F₂ (n + 1 : ℤ) (singularCounitMap X) ≫ E.hom)) (cochainCohomologyClass z)
  rw [counitPullbackComparison X n, E.inv_hom_id]
  let e : simplicialHC (TopCat.toSSet.obj X.space) (n + 1) ≅
      reducedHC F₂ X.space (n + 1 : ℤ) := (singularCohomologyComparison n).app (op X.space)
  change cochainCohomologyClass z = (e.hom ≫ e.inv) (cochainCohomologyClass z)
  rw [e.hom_inv_id]
  rfl

private theorem cochainCohomologyClass_eq_iff {X : SSet.{u}} {n : ℕ}
    (z w : SimplicialCocycle X (n + 1)) :
    cochainCohomologyClass z = cochainCohomologyClass w ↔ simplicialClass z = simplicialClass w :=
  (ModuleCat.mono_iff_injective (simplicialClassIso X n).inv).mp inferInstance |>.eq_iff

private theorem cochainCohomologyClass_surjective (X : SSet.{u}) (n : ℕ) :
    Function.Surjective (cochainCohomologyClass (X := X) (n := n)) := by
  intro x
  let E := simplicialClassIso X n
  obtain ⟨z, hz⟩ := simplicialClass_surjective X n (E.hom x)
  exact ⟨z, (congrArg E.inv hz).trans (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom E.hom_inv_id) x)⟩

private theorem cancelBasedCounit {X : BasedCW.{u}} {Y : BasedSpace.{u}}
    {f g : BasedMap X.toBasedSpace Y}
    (h : IsBasedHomotopic (f.comp (singularCounitMap X.toBasedSpace))
      (g.comp (singularCounitMap X.toBasedSpace))) :
    IsBasedHomotopic f g := by
  obtain ⟨e, _, he⟩ := singularCounitBasedInverse X
  have hf := postcomposeBased he f
  have hg := postcomposeBased he g
  exact hf.symm.trans ((precomposeBased h e).trans hg)

private theorem realizeClassifyingMap_naturality {X Y : SSet.{u}}
    {a : X _⦋0⦌} {b : Y _⦋0⦌} (f : X ⟶ Y) (hf : f.app _ a = b) {n : ℕ}
    (w : SimplicialCocycle Y (n + 1)) :
    (realizeClassifyingMap b w).comp (realizeBasedMap f hf) =
      realizeClassifyingMap a (w.pullback f) := by
  apply BasedMap.ext
  intro x
  change realization.map (classifyCocycle w) (realization.map f x) =
    realization.map (classifyCocycle (w.pullback f)) x
  erw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, classifyCocycle_pullback]

set_option backward.isDefEq.respectTransparency false in
private theorem unitPreservesVertex {X : SSet.{u}} (a : X _⦋0⦌) :
    (sSetTopAdj.unit.app X).app _ a = singularVertex (realizationAt a) := by
  apply (TopCat.toSSetObj₀Equiv (X := realization.obj X)).injective
  change _ = TopCat.toSSetObj₀Equiv (TopCat.toSSetObj₀Equiv.symm (vertex a))
  rw [Equiv.apply_symm_apply, ← KTheoryFoundations.KanHomotopyPullback.singularRealization_vertex,
    ← vertexNaturality (sSetTopAdj.unit.app X) a]
  exact ConcreteCategory.congr_hom (sSetTopAdj.left_triangle_components X) (vertex a)

private def basedRealizedUnit {X : SSet.{u}} (a : X _⦋0⦌) :
    BasedMap (realizationAt a) (realizationAt (singularVertex (realizationAt a))) :=
  realizeBasedMap (sSetTopAdj.unit.app X) (unitPreservesVertex a)

private theorem counit_unit_based {X : SSet.{u}} (a : X _⦋0⦌) :
    (singularCounitMap (realizationAt a)).comp (basedRealizedUnit a) =
      BasedMap.id (realizationAt a) := by
  apply BasedMap.ext
  intro x
  change sSetTopAdj.counit.app (realization.obj X)
      (realization.map (sSetTopAdj.unit.app X) x) = x
  exact ConcreteCategory.congr_hom (sSetTopAdj.left_triangle_components X) x

private theorem unit_counit_homotopic (K : BasedCW.{u}) {X : SSet.{u}} (a : X _⦋0⦌)
    (ha : K.toBasedSpace = realizationAt a) :
    IsBasedHomotopic ((basedRealizedUnit a).comp (singularCounitMap (realizationAt a)))
      (BasedMap.id _) := by
  obtain ⟨e, hl, _⟩ := ha ▸ singularCounitBasedInverse K
  let η := basedRealizedUnit a
  let ε := singularCounitMap (realizationAt a)
  have hη := precomposeBased hl η
  change IsBasedHomotopic (e.comp (ε.comp η)) η at hη
  rw [counit_unit_based] at hη
  have hη' : IsBasedHomotopic e η := hη
  exact (precomposeBased hη'.symm ε).trans hl

set_option backward.isDefEq.respectTransparency false in
private theorem singularMapPreservesVertex {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    (TopCat.toSSet.map (TopCat.ofHom f.hom)).app _ (singularVertex X) = singularVertex Y := by
  apply TopCat.toSSetObj₀Equiv.injective
  change _ = TopCat.toSSetObj₀Equiv (TopCat.toSSetObj₀Equiv.symm Y.point)
  rw [Equiv.apply_symm_apply, ← KTheoryFoundations.KanHomotopyPullback.singularRealization_vertex,
    ← vertexNaturality]
  refine (ConcreteCategory.congr_hom
    (sSetTopAdj.counit.naturality (TopCat.ofHom f.hom)) (vertex (singularVertex X))).trans ?_
  exact (congrArg f (KTheoryFoundations.Homotopy.SingularPathPullback.counit_vertex
    X.space X.point)).trans f.point_eq

private def realizeAfterSingular {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    BasedMap (realizationAt (singularVertex X)) (realizationAt (singularVertex Y)) :=
  realizeBasedMap (TopCat.toSSet.map (TopCat.ofHom f.hom)) (singularMapPreservesVertex f)

private theorem singularCounit_natural {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    (singularCounitMap Y).comp (realizeAfterSingular f) = f.comp (singularCounitMap X) := by
  apply BasedMap.ext
  intro x
  exact ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality (TopCat.ofHom f.hom)) x

private theorem counitPullbackInjective (X : BasedSpace.{u}) (n : ℕ) :
    Function.Injective (pullback F₂ (n + 1 : ℤ) (singularCounitMap X)) := by
  let E := (singularCohomologyComparison n).app (op X.space)
  intro x y h
  apply (ModuleCat.mono_iff_injective E.inv).mp inferInstance
  change (singularCohomologyComparison n).inv.app (op X.space) x =
    (singularCohomologyComparison n).inv.app (op X.space) y
  rw [← counitPullbackComparison X n]
  exact congrArg (realizationCohomologyIso (TopCat.toSSet.obj X.space) n).hom h

private theorem universalSingularRepresentative (n : ℕ) :
    ∃ a : SimplicialCocycle (TopCat.toSSet.obj (realizedCocycleModel.{u} (n + 1)).space) (n + 1),
      IsBasedHomotopic (realizeClassifyingMap (singularVertex
        (realizedCocycleModel (n + 1)).toBasedSpace) a)
        (singularCounitMap (realizedCocycleModel (n + 1)).toBasedSpace) := by
  let Y := cocycleSpace.{u} (n + 1)
  let y : Y _⦋0⦌ := SimplicialCocycle.zero Δ[0] (n + 1)
  let K := realizedCocycleModel.{u} (n + 1)
  let ε := singularCounitMap K.toBasedSpace
  let η := basedRealizedUnit y
  let w := universalCocycle.{u} (n + 1)
  let E := (singularCohomologyComparison n).app (op K.space)
  obtain ⟨a, ha⟩ := cochainCohomologyClass_surjective (TopCat.toSSet.obj K.space) n
    (E.inv (universalRealizationClass n))
  refine ⟨a, ?_⟩
  let s := realizeClassifyingMap (singularVertex K.toBasedSpace) a
  have hc : cochainCohomologyClass (a.pullback (sSetTopAdj.unit.app Y)) =
      cochainCohomologyClass w := by
    refine (cochainCohomologyClass_natural (sSetTopAdj.unit.app Y) a).symm.trans ?_
    erw [ha]
    change (realizationCohomologyIso Y n).hom
      ((realizationCohomologyIso Y n).inv (cochainCohomologyClass w)) = cochainCohomologyClass w
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (realizationCohomologyIso Y n).inv_hom_id) _
  have h₀ := realizeClassifyingMap_class y ((cochainCohomologyClass_eq_iff _ _).mp hc)
  have h₁ : s.comp η = realizeClassifyingMap y (a.pullback (sSetTopAdj.unit.app Y)) :=
    realizeClassifyingMap_naturality _ (unitPreservesVertex y) a
  have h₂ : realizeClassifyingMap y w = BasedMap.id K.toBasedSpace := by
    have hw : classifyCocycle w = 𝟙 Y :=
      (simplicialCocycleEquiv Y (n + 1)).apply_symm_apply _
    apply BasedMap.ext
    intro x
    change realization.map (classifyCocycle w) x = x
    rw [hw, CategoryTheory.Functor.map_id]
    rfl
  have hεη : ε.comp η = BasedMap.id K.toBasedSpace := counit_unit_based y
  rw [← h₁, h₂, ← hεη] at h₀
  have hη := unit_counit_homotopic K y rfl
  exact (postcomposeBased hη s).symm.trans
    ((precomposeBased h₀ ε).trans (postcomposeBased hη ε))

private theorem realizedSingularClassOfMap {X : BasedSpace.{u}} {n : ℕ}
    (f : BasedMap X (realizedCocycleModel (n + 1)).toBasedSpace) :
    ∃ a : SimplicialCocycle (TopCat.toSSet.obj X.space) (n + 1),
      IsBasedHomotopic (realizeClassifyingMap (singularVertex X) a)
        (f.comp (singularCounitMap X)) := by
  obtain ⟨b, hb⟩ := universalSingularRepresentative.{u} n
  let g := TopCat.toSSet.map (TopCat.ofHom f.hom)
  refine ⟨b.pullback g, ?_⟩
  have h := realizeClassifyingMap_naturality g (singularMapPreservesVertex f) b
  rw [← h, ← singularCounit_natural f]
  exact precomposeBased hb (realizeAfterSingular f)

/-- The positive stages represent reduced singular cohomology by pullback of
the universal class. -/
theorem realizedCocycleModel_represents (n : ℕ) :
    Represents (n + 1) (realizedCocycleModel.{u} (n + 1)) (universalRealizationClass n) := by
  intro X
  let K := realizedCocycleModel.{u} (n + 1)
  let ι := universalRealizationClass.{u} n
  let ev : basedHomotopyClasses X.toBasedSpace K.toBasedSpace → reducedHC F₂ X.space (n + 1) :=
    Quotient.lift (fun f => pullback F₂ (n + 1) f ι) (fun f g h =>
      congrArg (fun e => e ι) (pullback_homotopic (f := f) (g := g) h.homotopic _))
  have hx : Function.Injective ev := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun f g h => ?_)
    apply Quotient.sound
    apply cancelBasedCounit (X := X)
    obtain ⟨z, hz⟩ := realizedSingularClassOfMap (n := n) f
    obtain ⟨w, hw⟩ := realizedSingularClassOfMap (n := n) g
    have hz' := congrArg (fun e => e ι) (pullback_homotopic hz.homotopic (n + 1))
    have hw' := congrArg (fun e => e ι) (pullback_homotopic hw.homotopic (n + 1))
    rw [realizationClassifies, pullback_comp_apply] at hz' hw'
    change pullback F₂ (n + 1) f ι = pullback F₂ (n + 1) g ι at h
    have he := hz'.trans ((congrArg (pullback F₂ (n + 1) (singularCounitMap X.toBasedSpace)) h).trans hw'.symm)
    have hzw := (ModuleCat.mono_iff_injective (realizationCohomologyIso _ n).inv).mp inferInstance he
    exact hz.symm.trans ((realizeClassifyingMap_class _ ((cochainCohomologyClass_eq_iff z w).mp hzw)).trans hw)
  have hy : Function.Surjective ev := by
    intro x
    let E := (singularCohomologyComparison n).app (op X.space)
    obtain ⟨z, hz⟩ := cochainCohomologyClass_surjective (TopCat.toSSet.obj X.space) n (E.inv x)
    obtain ⟨v, _, hv⟩ := singularCounitBasedInverse X
    let g := realizeClassifyingMap (singularVertex X.toBasedSpace) z
    refine ⟨Quotient.mk _ (g.comp v), ?_⟩
    change pullback F₂ (n + 1) (g.comp v) ι = x
    rw [pullback_comp_apply, singularClassifies, hz]
    change pullback F₂ (n + 1) v (pullback F₂ (n + 1) (singularCounitMap X.toBasedSpace)
      ((E.inv ≫ E.hom) x)) = x
    rw [E.inv_hom_id]
    change pullback F₂ (n + 1) v (pullback F₂ (n + 1) (singularCounitMap X.toBasedSpace) x) = x
    rw [← pullback_comp_apply, pullback_homotopic hv.homotopic, pullback_id_apply]
  exact ⟨Equiv.ofBijective ev ⟨hx, hy⟩, fun _ => rfl⟩

end PointedComparison

section SuspensionHomotopy

/-- Currying the suspension coordinate sends based suspension homotopies to
based homotopies in the compact-open loop space. -/
theorem loopAdjoint_homotopic {X Y : BasedSpace.{u}} {f g : BasedMap (suspension X) Y}
    (h : IsBasedHomotopic f g) : IsBasedHomotopic (loopAdjoint f) (loopAdjoint g) := by
  obtain ⟨H⟩ := h
  let p (v : I × X) : Path Y.point Y.point :=
    { toFun := fun t => H (v.1, suspMk X t v.2)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk
        ((continuous_suspMk X).comp (continuous_id.prodMk continuous_const)))
      source' := by
        rw [suspMk_eq_point (Or.inl rfl), H.eq_fst v.1 (mem_singleton _), f.point_eq]
      target' := by
        rw [suspMk_eq_point (Or.inr (Or.inl rfl)), H.eq_fst v.1 (mem_singleton _), f.point_eq] }
  have hp : Continuous p := by
    apply Path.continuous_uncurry_iff.mp
    exact H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_suspMk X).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  refine ⟨⟨⟨⟨p, hp⟩, ?_, ?_⟩, ?_⟩⟩
  · intro x
    apply Path.ext
    funext t
    exact H.apply_zero (suspMk X t x)
  · intro x
    apply Path.ext
    funext t
    exact H.apply_one (suspMk X t x)
  · intro t x hx
    obtain rfl := mem_singleton_iff.mp hx
    apply Path.ext
    funext r
    change H (t, suspMk X r X.point) = f (suspMk X r X.point)
    rw [suspMk_eq_point (Or.inr (Or.inr rfl))]
    exact H.eq_fst t (mem_singleton _)

/-- Uncurrying descends a based loop homotopy through the very same
reduced-suspension quotient. -/
theorem suspensionAdjoint_homotopic {X Y : BasedSpace.{u}} {f g : BasedMap X (loops Y)}
    (h : IsBasedHomotopic f g) :
    IsBasedHomotopic (suspensionAdjoint f) (suspensionAdjoint g) := by
  obtain ⟨H⟩ := h
  let fₜ (t : I) : BasedMap X (loops Y) :=
    ⟨⟨fun x => H (t, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (H.eq_fst t (mem_singleton _)).trans f.point_eq⟩
  let F : I × suspension X → Y := fun p => suspensionAdjoint (fₜ p.1) p.2
  have hquot : Topology.IsQuotientMap (fun v : I × X => suspMk X v.1 v.2) :=
    isQuotientMap_quot_mk
  have he : Continuous (fun p : Path Y.point Y.point × I => p.1 p.2) := continuous_eval
  have hF : Continuous F := hquot.continuous_lift_prod_right <| he.comp
    ((H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
      (continuous_fst.comp continuous_snd))
  refine ⟨⟨⟨⟨F, hF⟩, ?_, ?_⟩, ?_⟩⟩
  · intro x
    refine Quot.inductionOn x ?_
    rintro ⟨r, a⟩
    exact congrArg (fun p : Path Y.point Y.point => p r) (H.apply_zero a)
  · intro x
    refine Quot.inductionOn x ?_
    rintro ⟨r, a⟩
    exact congrArg (fun p : Path Y.point Y.point => p r) (H.apply_one a)
  · intro t x hx
    obtain rfl := mem_singleton_iff.mp hx
    exact ((suspensionAdjoint (fₜ t)).point_eq).trans (suspensionAdjoint f).point_eq.symm

/-- Suspension–loop adjunction for based homotopy classes. -/
def suspensionLoopHomotopyEquiv (X Y : BasedSpace.{u}) :
    basedHomotopyClasses (suspension X) Y ≃ basedHomotopyClasses X (loops Y) where
  toFun := Quotient.map loopAdjoint (fun _ _ h => loopAdjoint_homotopic h)
  invFun := Quotient.map suspensionAdjoint (fun _ _ h => suspensionAdjoint_homotopic h)
  left_inv := by
    intro z
    refine Quotient.inductionOn z (fun f => ?_)
    exact congrArg (Quotient.mk _) ((suspensionLoopEquiv X Y).left_inv f)
  right_inv := by
    intro z
    refine Quotient.inductionOn z (fun f => ?_)
    exact congrArg (Quotient.mk _) ((suspensionLoopEquiv X Y).right_inv f)

end SuspensionHomotopy

end JointGeometry.EMSpaces

namespace JointGeometry.EMSpaces

open CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains
open P202Specs.SingularDegreeZero (ComponentSums componentSum)
open P202.SingularDegreeZero (componentProjection componentProjectionIsCokernel
  componentProjection_sum boundary_componentProjection)
open JointGeometry.Homology.Specs (reducedCochains reducedCohomologyFunctor reducedHC)
open JointGeometry.SpaceCofibers.Specs (pullback)

section DegreeZero

set_option backward.isDefEq.respectTransparency false

private abbrev zeroChains (X : TopCat.{u}) := reducedComplex F₂ F₂ X

private abbrev zeroCochains (X : TopCat.{u}) := (reducedCochains F₂).obj (op X)

private abbrev zeroSlice (X : TopCat.{u}) := (zeroCochains X).sc' (-1) 0 1

private abbrev zeroToSlice := homologyFunctorIso' (ModuleCat.{u} F₂) (.up ℤ) (-1) 0 1
  (by simp) (by simp)

private def reducedComponentProjection (X : TopCat.{u}) :
    (zeroChains X).X 0 ⟶ ModuleCat.of F₂ (ComponentSums F₂ X) :=
  (reducedNonnegativeIso F₂ F₂ X 0).hom ≫ componentProjection F₂ F₂ X

private theorem zeroBoundary_comm (X : TopCat.{u}) :
    (zeroChains X).d 1 0 ≫ (reducedNonnegativeIso F₂ F₂ X 0).hom =
      (reducedNonnegativeIso F₂ F₂ X 1).hom ≫ (complex F₂ F₂ X).d 1 0 := by
  apply (cancel_epi (reducedNonnegativeIso F₂ F₂ X 1).inv).mp
  rw [Iso.inv_hom_id_assoc]
  exact P202.SingularChains.reduced_boundary F₂ F₂ X 0

private theorem zeroBoundary_projection (X : TopCat.{u}) :
    (zeroChains X).d 1 0 ≫ reducedComponentProjection X = 0 := by
  rw [reducedComponentProjection, ← Category.assoc, zeroBoundary_comm, Category.assoc,
    boundary_componentProjection, comp_zero]

/-- Transport the singular one-boundary cokernel to the reduced chains. -/
private def reducedComponentCokernel (X : TopCat.{u}) :
    IsColimit (CokernelCofork.ofπ (reducedComponentProjection X)
      (zeroBoundary_projection X)) :=
  IsCokernel.ofIso _ (componentProjectionIsCokernel F₂ F₂ X) _
    (reducedNonnegativeIso F₂ F₂ X 1).symm (reducedNonnegativeIso F₂ F₂ X 0).symm
    (Iso.refl _) (by
      apply (cancel_mono (reducedNonnegativeIso F₂ F₂ X 0).hom).mp
      simpa using P202.SingularChains.reduced_boundary F₂ F₂ X 0)
    (by simp [reducedComponentProjection])

private instance (X : TopCat.{u}) : Epi (reducedComponentProjection X) :=
  epi_of_isColimit_cofork (reducedComponentCokernel X)

private abbrev componentBasis (X : TopCat.{u}) :=
  Finsupp.basisSingleOne (ι := ZerothHomotopy X) (R := F₂)

private def componentLinear (X : TopCat.{u}) :=
  (componentBasis X).constr F₂ (M' := F₂)

private def componentCocycle (X : TopCat.{u}) (v : ZerothHomotopy X → F₂) :
    (zeroSlice X).g.hom.ker := by
  refine ⟨(componentLinear X v).comp (reducedComponentProjection X).hom, ?_⟩
  apply LinearMap.ext
  intro z
  change componentLinear X v ((reducedComponentProjection X)
    ((zeroChains X).d 1 0 z)) = 0
  have h := congrArg (fun f => f z) (zeroBoundary_projection X)
  change (reducedComponentProjection X) ((zeroChains X).d 1 0 z) = 0 at h
  rw [h, map_zero]

private abbrev cocycleLinear (X : TopCat.{u}) (z : (zeroSlice X).g.hom.ker) :
    (zeroChains X).X 0 →ₗ[F₂] F₂ := z.val

private theorem componentCocycle_injective (X : TopCat.{u}) :
    Function.Injective (componentCocycle X) := by
  intro v w h
  apply (componentLinear X).injective
  apply LinearMap.ext
  intro t
  have hp := (ModuleCat.epi_iff_surjective (reducedComponentProjection X)).mp inferInstance
  obtain ⟨z, rfl⟩ := hp t
  exact congrArg (fun c => cocycleLinear X c z) h

private theorem componentCocycle_surjective (X : TopCat.{u}) :
    Function.Surjective (componentCocycle X) := by
  intro z
  let e : F₂ ≃ₗ[F₂] ULift.{u} F₂ := ULift.moduleEquiv.symm
  let a : (zeroChains X).X 0 ⟶ ModuleCat.of F₂ (ULift.{u} F₂) :=
    ModuleCat.ofHom (e.toLinearMap.comp z.val)
  have ha : (zeroChains X).d 1 0 ≫ a = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change e (cocycleLinear X z ((zeroChains X).d 1 0 t)) = 0
    have hz := LinearMap.congr_fun z.property t
    change cocycleLinear X z ((zeroChains X).d 1 0 t) = 0 at hz
    rw [hz, map_zero]
  let s := CokernelCofork.ofπ a ha
  let b := (reducedComponentCokernel X).desc s
  obtain ⟨v, hv⟩ := (componentLinear X).surjective (e.symm.toLinearMap.comp b.hom)
  refine ⟨v, Subtype.ext ?_⟩
  change (componentLinear X v).comp (reducedComponentProjection X).hom = z.val
  rw [hv]
  ext t
  apply e.injective
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
  exact congrArg (fun f => f t)
    (Cofork.IsColimit.π_desc (reducedComponentCokernel X) (t := s))

private theorem componentCocycle_sub (X : TopCat.{u}) (v w : ZerothHomotopy X → F₂) :
    componentCocycle X v - componentCocycle X w = componentCocycle X (v - w) := by
  apply Subtype.ext
  change (componentLinear X v).comp _ - (componentLinear X w).comp _ =
    (componentLinear X (v - w)).comp _
  rw [map_sub, LinearMap.sub_comp]

/-- The dual of the reduced augmentation produces a constant component function. -/
private theorem componentCocycle_fromAugmentation (X : TopCat.{u}) (a : (zeroSlice X).X₁) :
    (zeroSlice X).moduleCatToCycles a =
      componentCocycle X (fun _ =>
        (show (zeroChains X).X (-1) →ₗ[F₂] F₂ from a)
          ((reducedAugmentationIso F₂ F₂ X).inv (ULift.up 1))) := by
  let a' : (zeroChains X).X (-1) →ₗ[F₂] F₂ := a
  let e := reducedAugmentationIso F₂ F₂ X
  let s : ModuleCat.of F₂ (ComponentSums F₂ X) ⟶ _ :=
    ModuleCat.ofHom ((ULift.moduleEquiv.symm : F₂ ≃ₗ[F₂] ULift.{u} F₂).toLinearMap.comp
      (componentSum F₂ F₂ X))
  have h : (zeroChains X).d 0 (-1) = reducedComponentProjection X ≫ s ≫ e.inv := by
    apply (cancel_epi (reducedNonnegativeIso F₂ F₂ X 0).inv).mp
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, P202.SingularChains.reduced_augmentation]
    simp only [reducedComponentProjection, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (componentProjection_sum F₂ F₂ X).symm
  apply Subtype.ext
  change a'.comp ((zeroChains X).d 0 (-1)).hom = _
  rw [h]
  have hs : a'.comp ((s ≫ e.inv).hom) =
      componentLinear X (fun _ => a' (e.inv (ULift.up 1))) := by
    apply (componentBasis X).ext
    intro c
    rw [componentLinear, Module.Basis.constr_basis]
    change a' (e.inv (ULift.up (componentSum F₂ F₂ X (Finsupp.single c 1)))) = _
    simp [componentSum, sumCoefficients]
  exact congrArg (fun b => b.comp (reducedComponentProjection X).hom) hs

private theorem componentCocycle_constant (X : TopCat.{u}) (r : F₂) :
    componentCocycle X (fun _ => r) ∈ (zeroSlice X).moduleCatToCycles.range := by
  let e := reducedAugmentationIso F₂ F₂ X
  let a : (zeroSlice X).X₁ :=
    ((LinearMap.id (R := F₂)).smulRight r).comp
      ((ULift.moduleEquiv : ULift.{u} F₂ ≃ₗ[F₂] F₂).toLinearMap.comp e.hom.hom)
  refine ⟨a, ?_⟩
  rw [componentCocycle_fromAugmentation]
  congr 1
  funext c
  change ULift.down ((e.inv ≫ e.hom) (ULift.up 1)) • r = r
  rw [Iso.inv_hom_id]
  exact one_smul _ _

private def degreeZeroClass (X : TopCat.{u}) (v : ZerothHomotopy X → F₂) :
    reducedHC F₂ X 0 :=
  (zeroToSlice.inv.app (zeroCochains X)) (classOfCycle (componentCocycle X v))

private theorem degreeZeroClass_eq_iff (X : TopCat.{u}) (v w : ZerothHomotopy X → F₂) :
    degreeZeroClass X v = degreeZeroClass X w ↔ ∃ r : F₂, ∀ c, v c - w c = r := by
  let S := zeroSlice X
  let e := ((zeroToSlice.app (zeroCochains X)).symm.toLinearEquiv).comp
    S.moduleCatHomologyIso.symm.toLinearEquiv.toLinearMap
  have he : Function.Injective e :=
    (zeroToSlice.app (zeroCochains X)).symm.toLinearEquiv.injective.comp
      S.moduleCatHomologyIso.symm.toLinearEquiv.injective
  change e (Submodule.Quotient.mk (componentCocycle X v)) =
    e (Submodule.Quotient.mk (componentCocycle X w)) ↔ _
  rw [he.eq_iff, Submodule.Quotient.eq, componentCocycle_sub]
  constructor
  · rintro ⟨a, ha⟩
    rw [componentCocycle_fromAugmentation] at ha
    exact ⟨_, fun c => congrFun (componentCocycle_injective X ha).symm c⟩
  · rintro ⟨r, hr⟩
    rw [show v - w = (fun _ => r) from funext hr]
    exact componentCocycle_constant X r

private theorem degreeZeroClass_surjective (X : TopCat.{u}) :
    Function.Surjective (degreeZeroClass X) := by
  intro z
  obtain ⟨a, rfl⟩ := (zeroToSlice.app (zeroCochains X)).symm.toLinearEquiv.surjective z
  obtain ⟨b, rfl⟩ := (zeroSlice X).moduleCatHomologyIso.symm.toLinearEquiv.surjective a
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨v, rfl⟩ := componentCocycle_surjective X c
  exact ⟨v, rfl⟩

/-- Reduced degree-zero cohomology is represented uniquely by functions on path
components whose value at the marked component is zero. -/
def zeroCohomologyEquiv (X : BasedSpace.{u}) :
    {v : ZerothHomotopy X → F₂ // v (ZerothHomotopy.mk X.point) = 0} ≃
      reducedHC F₂ X.space 0 :=
  Equiv.ofBijective (fun v => degreeZeroClass X.space v.val) (by
    constructor
    · intro v w h
      obtain ⟨r, hr⟩ := (degreeZeroClass_eq_iff X.space v.val w.val).mp h
      have h₀ : r = 0 := by simpa [v.property, w.property] using (hr (ZerothHomotopy.mk X.point)).symm
      exact Subtype.ext (funext fun c => sub_eq_zero.mp ((hr c).trans h₀))
    · intro z
      obtain ⟨v, rfl⟩ := degreeZeroClass_surjective X.space z
      refine ⟨⟨fun c => v c - v (ZerothHomotopy.mk X.point), sub_self _⟩, ?_⟩
      apply (degreeZeroClass_eq_iff X.space _ _).mpr
      refine ⟨-v (ZerothHomotopy.mk X.point), fun c => ?_⟩
      rw [sub_right_comm, sub_self, zero_sub])


private theorem componentProjection_single (X : TopCat.{u}) (a : Simplex X 0) :
    componentProjection F₂ F₂ X (Finsupp.single a 1) =
      Finsupp.single (ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv a)) 1 := by
  open P202.SingularDegreeZero in
  let R := coefficientModule.{0,0,u} F₂ F₂
  have hi : (TopCat.toSSet.obj X).ιChainComplex (R := R) a ≫
      (libraryChainIso F₂ F₂ X).hom.f 0 =
      ModuleCat.ofHom ((Finsupp.lsingle a).comp
        (ULift.moduleEquiv : ULift.{u} F₂ ≃ₗ[F₂] F₂).toLinearMap) := by
    exact ι_coproductFinsuppIso_hom F₂ F₂ _ a
  have h : (TopCat.toSSet.obj X).ιChainComplex (R := R) a ≫
      (libraryChainIso F₂ F₂ X).hom.f 0 ≫ componentProjection F₂ F₂ X =
      ModuleCat.ofHom ((Finsupp.lsingle (ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv a))).comp
        (ULift.moduleEquiv : ULift.{u} F₂ ≃ₗ[F₂] F₂).toLinearMap) := by
    simp only [componentProjection, ← Category.assoc]
    have hz : (libraryChainIso F₂ F₂ X).hom.f 0 ≫
        (libraryChainIso F₂ F₂ X).inv.f 0 = 𝟙 _ :=
      congrArg (fun f => f.f 0) (libraryChainIso F₂ F₂ X).hom_inv_id
    rw [Category.assoc ((TopCat.toSSet.obj X).ιChainComplex a), hz, Category.comp_id,
      SSet.π₀.comp_fromChainComplexXZero]
    simp [componentCoproductIso]
    exact Category.id_comp _
  rw [← Category.assoc, hi] at h
  exact congrArg (fun f => f (ULift.up 1)) h

private theorem componentCocycle_single (X : TopCat.{u}) (v : ZerothHomotopy X → F₂)
    (a : Simplex X 0) :
    cocycleLinear X (componentCocycle X v)
        ((reducedNonnegativeIso F₂ F₂ X 0).inv (Finsupp.single a 1)) =
      v (ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv a)) := by
  change componentLinear X v
    (((reducedNonnegativeIso F₂ F₂ X 0).inv ≫ reducedComponentProjection X)
      (Finsupp.single a 1)) = _
  rw [reducedComponentProjection, Iso.inv_hom_id_assoc, componentProjection_single]
  exact (componentBasis X).constr_basis F₂ v _

private theorem reducedMap_zero_single {X Y : TopCat.{u}} (f : X ⟶ Y) (a : Simplex X 0) :
    ((reducedFunctor F₂ F₂).map f).f 0
        ((reducedNonnegativeIso F₂ F₂ X 0).inv (Finsupp.single a 1)) =
      (reducedNonnegativeIso F₂ F₂ Y 0).inv
        (Finsupp.single ((TopCat.toSSet.map f).app (op ⦋0⦌) a) 1) := by
  change (extendMap (augmentedShiftedMap F₂ F₂ f) (degreeEmbedding (-1))).f 0 _ = _
  rw [extendMap_f _ _ (show (degreeEmbedding (-1)).f 1 = 0 by rfl)]
  change ((reducedNonnegativeIso F₂ F₂ X 0).inv ≫
    (reducedNonnegativeIso F₂ F₂ X 0).hom ≫ (chainMap F₂ F₂ f).f 0 ≫
      (reducedNonnegativeIso F₂ F₂ Y 0).inv) (Finsupp.single a 1) = _
  rw [Iso.inv_hom_id_assoc]
  exact congrArg ((reducedNonnegativeIso F₂ F₂ Y 0).inv)
    (P202.SingularChains.chainMap_single F₂ F₂ f 0 a 1)

private def componentMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f) fun {_ _} p =>
    ZerothHomotopy.sound (p.map f.hom.continuous)

private theorem degreeZeroClass_pullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    (v : ZerothHomotopy Y → F₂) :
    (reducedCohomologyFunctor F₂ 0).map f.op (degreeZeroClass Y v) =
      degreeZeroClass X (v ∘ componentMap f) := by
  let g := (reducedCochains F₂).map f.op
  let φ : zeroSlice Y ⟶ zeroSlice X := (shortComplexFunctor' _ _ (-1) 0 1).map g
  have hτ : φ.τ₂ (componentCocycle Y v).val =
      (componentCocycle X (v ∘ componentMap f)).val := by
    let e := (reducedNonnegativeIso F₂ F₂ X 0).symm.toLinearEquiv
    apply LinearMap.ext
    intro z
    obtain ⟨z, rfl⟩ := e.surjective z
    change (((componentCocycle Y v).val.comp (((reducedFunctor F₂ F₂).map f).f 0).hom).comp
      e.toLinearMap) z = ((componentCocycle X (v ∘ componentMap f)).val.comp e.toLinearMap) z
    revert z
    apply LinearMap.congr_fun
    apply (Finsupp.basisSingleOne (ι := Simplex X 0) (R := F₂)).ext
    intro a
    change cocycleLinear Y (componentCocycle Y v) (((reducedFunctor F₂ F₂).map f).f 0
      ((reducedNonnegativeIso F₂ F₂ X 0).inv (Finsupp.single a 1))) =
      cocycleLinear X (componentCocycle X (v ∘ componentMap f))
        ((reducedNonnegativeIso F₂ F₂ X 0).inv (Finsupp.single a 1))
    rw [reducedMap_zero_single, componentCocycle_single, componentCocycle_single]
    rfl
  have hc : ShortComplex.homologyMap φ ≫ zeroToSlice.inv.app (zeroCochains X) =
      zeroToSlice.inv.app (zeroCochains Y) ≫ (reducedCohomologyFunctor F₂ 0).map f.op :=
    zeroToSlice.inv.naturality g
  change (zeroToSlice.inv.app (zeroCochains Y) ≫ (reducedCohomologyFunctor F₂ 0).map f.op)
    (classOfCycle (componentCocycle Y v)) = _
  rw [← hc]
  exact congrArg (zeroToSlice.inv.app (zeroCochains X)) (classOfCycle_naturality φ _ _ hτ)

/-- The degree-zero universal class evaluates a component of the discrete
coefficient space at its coefficient. -/
def zeroUniversalClass : reducedHC F₂ zeroModel.{u}.space 0 :=
  zeroCohomologyEquiv zeroModel.toBasedSpace (zeroComponentValues zeroModel (.id _))

theorem zeroCohomologyEquiv_pullback (X : BasedCW.{u})
    (f : BasedMap X.toBasedSpace zeroModel.toBasedSpace) :
    zeroCohomologyEquiv X.toBasedSpace (zeroComponentValues X f) =
      pullback F₂ 0 f zeroUniversalClass := by
  change degreeZeroClass X.space (zeroComponentValues X f).val =
    (reducedCohomologyFunctor F₂ 0).map (TopCat.ofHom f.hom).op
      (degreeZeroClass zeroModel.space (zeroComponentValues zeroModel (.id _)).val)
  refine Eq.trans ?_ (degreeZeroClass_pullback (TopCat.ofHom f.hom) _).symm
  congr 1
  funext c
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  rfl

theorem zeroModel_represents : Represents 0 zeroModel.{u} zeroUniversalClass := by
  intro X
  exact ⟨(zeroComponentEquiv X).trans (zeroCohomologyEquiv X.toBasedSpace),
    zeroCohomologyEquiv_pullback X⟩

end DegreeZero

/-- The discrete coefficient space in degree zero and the realized normalized
cocycle spaces in positive degrees. -/
def stageModel : ℕ → BasedCW.{u} :=
  Nat.rec zeroModel (fun n _ => realizedCocycleModel (n + 1))

/-- The universal singular cohomology class of each representing stage. -/
def stageClass : (n : ℕ) → reducedHC F₂ (stageModel.{u} n).space n :=
  Nat.rec (motive := fun n => reducedHC F₂ (stageModel.{u} n).space n)
    zeroUniversalClass (fun n _ => universalRealizationClass n)

theorem stageRepresents : ∀ n, Represents n (stageModel.{u} n) (stageClass n) :=
  Nat.rec (motive := fun n => Represents n (stageModel.{u} n) (stageClass n))
    zeroModel_represents (fun n _ => realizedCocycleModel_represents n)

theorem stagePathConnected (n : ℕ) (hn : 0 < n) :
    PathConnectedSpace (stageModel.{u} n).toBasedSpace := by
  cases n with
  | zero => omega
  | succ n => exact realizedCocycleModel_pathConnected (n + 1) hn

theorem stageZeroHomotopyGroups : HasHomotopyGroups 0 (stageModel.{u} 0) :=
  zeroModel_homotopyGroups

theorem stageZeroHomeomorph :
    ∃ e : (stageModel.{u} 0).toBasedSpace ≃ₜ discreteCoefficients.{u},
      e (stageModel.{u} 0).point = discreteCoefficients.{u}.point :=
  stageZeroHomotopyGroups.2.2.2 rfl

@[simp] theorem suspensionLoopHomotopyEquiv_mk {X Y : BasedSpace.{u}}
    (f : BasedMap (suspension X) Y) :
    suspensionLoopHomotopyEquiv X Y (Quotient.mk _ f) = Quotient.mk _ (loopAdjoint f) :=
  rfl

theorem existsRepresentingStages : Specs.Expected.existsRepresentingStages.{u} :=
  ⟨⟨stageModel, stageClass, stageRepresents, stagePathConnected, stageZeroHomotopyGroups⟩,
    ⟨cohomologySuspension, cohomologySuspension_normalized, cohomologySuspension_natural⟩,
    fun X Y => ⟨suspensionLoopHomotopyEquiv X Y, suspensionLoopHomotopyEquiv_mk⟩⟩

end JointGeometry.EMSpaces
