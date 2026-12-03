import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.CellularObstructionCocycle
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeHurewicz
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits Set HomologicalComplex
open P202.Cellular P202Specs.Topology P202Specs.RelativeSingularChains
open P202Specs.CellularChains (referenceDiskPair)
open P202Specs.SingularChains (ordinaryFunctor)
open P202Specs.PrismHomotopy (PairHomotopy)
open scoped unitInterval Topology MonoidAlgebra

namespace KTheoryFoundations.Plus

open TopologyModelSpec CoverSpec CoverHomologySpec PlusCellModelSpec
open RelativeObstructionStageSpec CellularObstructionCocycleSpec
open P202.Topology P202.Topology.DiskBoundaryFilling

universe u v w

section HigherTransport

open P202.Topology P202.Topology.CubeCollar

open private paste continuous_paste paste_boundary from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy

variable {Y : Type v} [TopologicalSpace Y] {x y z : Y} {n : ℕ}

private theorem transport_pathHomotopy {d e : Path x y} (H : d.Homotopy e) :
    (CubeCollar.equiv (n := n) d) = CubeCollar.equiv e := by
  ext b
  obtain ⟨a, rfl⟩ := cubeClass_surjective b
  change cubeClass (cube d a) = cubeClass (cube e a)
  have hAB (t : I) (w : UnitCube (n + 1)) (hw : w ∈ CubeBoundary (n + 1)) :
      a w = H (t, 0) := (GenLoop.boundary a w hw).trans (H.source t).symm
  refine (higherClassEquality _ _ _ _ _).mpr ⟨{
    toFun := paste (fun _ : I => 1) (fun p => a p.2) H
    continuous_toFun := continuous_paste _ _ _ continuous_const
      (a.val.continuous.comp continuous_snd) H.continuous hAB
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro w
    change paste (fun _ : I => 1) (fun p => a p.2) H (0, w) =
      paste id (fun p => a p.2) (fun p => d p.2) (1, w)
    simp only [paste, id_eq, H.apply_zero]
    rfl
  · intro w
    change paste (fun _ : I => 1) (fun p => a p.2) H (1, w) =
      paste id (fun p => a p.2) (fun p => e p.2) (1, w)
    simp only [paste, id_eq, H.apply_one]
    rfl
  · intro t w hw
    change paste (fun _ : I => 1) (fun p => a p.2) H (t, w) = cube d a w
    rw [paste_boundary _ _ _ hAB _ _ hw, H.target, GenLoop.boundary _ _ hw]

private theorem transport_trans (d : Path x y) (e : Path y z) :
    CubeCollar.equiv (n := n) (d.trans e) = (CubeCollar.equiv d).trans (CubeCollar.equiv e) := by
  ext b
  obtain ⟨a, rfl⟩ := cubeClass_surjective b
  let D := CubeCollar.lift d a
  let E := CubeCollar.lift e (cube d a)
  let H : MovingCubeHomotopy (d.trans e) a (cube e (cube d a)) := {
    toHomotopy := ContinuousMap.Homotopy.trans D.toHomotopy E.toHomotopy
    boundary := fun t w hw => by
      rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
      split_ifs
      · exact D.boundary _ _ hw
      · exact E.boundary _ _ hw }
  exact class_eq_of_moving H

private theorem transport_refl :
    CubeCollar.equiv (n := n) (Path.refl x) = MulEquiv.refl _ := by
  ext b
  obtain ⟨a, rfl⟩ := cubeClass_surjective b
  exact class_eq_of_moving {
    toHomotopy := .refl a.val
    boundary := fun _ w hw => GenLoop.boundary a w hw }

/-- A loop acts on higher homotopy by transporting back along that loop. This
is a left action for the first-path-first fundamental group of the cover. -/
def higherLoopAction (n : ℕ) (x : Y) : Pi1 Y x →* MulAut (HigherPi (n + 1) Y x) where
  toFun g := Quotient.lift (fun d : Path x x => CubeCollar.equiv d.symm)
    (fun d e H => transport_pathHomotopy (Classical.choice H).symm₂) (pathClass g)
  map_one' := transport_refl
  map_mul' g h := by
    obtain ⟨d, rfl⟩ := loopClass_surjective g
    obtain ⟨e, rfl⟩ := loopClass_surjective h
    change CubeCollar.equiv (d.trans e).symm = _
    rw [Path.trans_symm, transport_trans]
    rfl

/-- Transport is natural under postcomposition with a continuous map. -/
theorem higherTransport_natural {Z : Type u} [TopologicalSpace Z]
    (F : C(Y, Z)) (d : Path x y) (a : HigherPi (n + 1) Y x) :
    higherInduced n (PointedMap.mk F (x := y) rfl) (CubeCollar.equiv d a) =
      CubeCollar.equiv (d.map F.continuous) (higherInduced n (PointedMap.mk F (x := x) rfl) a) := by
  obtain ⟨a, rfl⟩ := cubeClass_surjective a
  let H := CubeCollar.lift d a
  let f : BasedMap x (F x) := ⟨F, rfl⟩
  let g : BasedMap y (F y) := ⟨F, rfl⟩
  let K : MovingCubeHomotopy (d.map F.continuous) (cubeMap f a) (cubeMap g (cube d a)) :=
    { toFun := fun p => F (H.toHomotopy p)
      continuous_toFun := F.continuous.comp H.toHomotopy.continuous
      map_zero_left := fun w => congrArg F (H.toHomotopy.apply_zero w)
      map_one_left := fun w => congrArg F (H.toHomotopy.apply_one w)
      boundary := fun t w hw => congrArg F (H.boundary t w hw) }
  change higherInduced n g (cubeClass (cube d a)) =
    CubeCollar.equiv (d.map F.continuous) (higherInduced n f (cubeClass a))
  rw [higherInducedFormula, higherInducedFormula]
  exact (class_eq_of_moving K).symm

/-- Transport on the simply connected cover is independent of the chosen path
with the specified endpoints. -/
theorem transport_eq_of_simplyConnected {E : Type u} [TopologicalSpace E]
    [SimplyConnectedSpace E] {x y : E} (d e : Path x y) (n : ℕ) :
    CubeCollar.equiv (n := n) d = CubeCollar.equiv e := by
  obtain ⟨H⟩ := (simply_connected_iff_paths_homotopic'.mp ‹SimplyConnectedSpace E›).2 d e
  exact transport_pathHomotopy H

private theorem higherInduced_transport {E : Type u} [TopologicalSpace E]
    {Y : Type v} [TopologicalSpace Y] (F : C(E, Y)) {x₀ x₁ : E} {y₀ y₁ : Y}
    (h₀ : F x₀ = y₀) (h₁ : F x₁ = y₁) (n : ℕ)
    (d : Path x₀ x₁) (a : HigherPi (n + 1) E x₀) :
    higherInduced n (PointedMap.mk F h₁) (CubeCollar.equiv d a) =
      CubeCollar.equiv ((d.map F.continuous).cast h₀.symm h₁.symm)
        (higherInduced n (PointedMap.mk F h₀) a) := by
  subst y₀
  subst y₁
  exact higherTransport_natural F d a

def projectedDeckLoop {W : TopCat.{u}} {w : W} (U : BasedUniversalCover W w)
    (g : Pi1 W w) (d : Path U.point ((U.deckEquiv g).val U.point)) : Path w w :=
  (d.map U.projection.map.continuous).cast U.projection.point.symm
    ((congrFun (U.deckEquiv g).property U.point).trans U.projection.point).symm

/-- A path from the chosen lift to its deck translate projects to the loop
class that labels that translate. -/
theorem projectedDeckLoop_class {W : TopCat.{u}} {w : W} (U : BasedUniversalCover W w)
    (g : Pi1 W w) (d : Path U.point ((U.deckEquiv g).val U.point)) :
    loopClass (projectedDeckLoop U g d) = g := by
  let p := U.projection.map
  let e : Fiber p w := ⟨U.point, U.projection.point⟩
  let a := projectedDeckLoop U g d
  have hend : (fiberAction p w e (loopClass a)).val = (U.deckEquiv g).val U.point :=
    (monodromyEndpointFormula U.space W p U.regular.1 w e a d.toContinuousMap
      (fun _ => rfl) d.source).trans d.target
  obtain ⟨h, _, huniq⟩ := U.regular.2 w e (deckFiber p w (U.deckEquiv g) e)
  exact (huniq _ ((U.monodromy (loopClass a)).trans (Subtype.ext hend))).trans
    (huniq g rfl).symm

private theorem eq_basedMap_of_map_eq {X : Type u} [TopologicalSpace X]
    {Y : Type v} [TopologicalSpace Y] {x : X} {y : Y}
    (f g : BasedMap x y) (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Taking the higher class of a deck-translated sphere and transporting it back
is the action of the corresponding base loop on its projected class. -/
theorem higherInduced_deckTranslate {W : TopCat.{u}} {w : W} (U : BasedUniversalCover W w)
    {Y : Type v} [TopologicalSpace Y] {y : Y} (F : BasedMap w y)
    (g : Pi1 W w) (d : Path U.point ((U.deckEquiv g).val U.point))
    (n : ℕ) (a : HigherPi (n + 1) U.space U.point) :
    let h : BasedMap U.point ((U.deckEquiv g).val U.point) :=
      ⟨⟨(U.deckEquiv g).val, (U.deckEquiv g).val.continuous⟩, rfl⟩
    let B := F.comp U.projection
    higherInduced n B (CubeCollar.equiv d.symm (higherInduced n h a)) =
      higherLoopAction n y (F.induced g) (higherInduced n B a) := by
  intro h B
  have hEnd : B.map (h.map U.point) = y :=
    (congrArg F.map (congrFun (U.deckEquiv g).property U.point)).trans B.point
  let B' : BasedMap (h.map U.point) y := ⟨B.map, hEnd⟩
  have hcomp : B'.comp h = B := by
    have he : (B'.comp h).map = B.map := by
      ext z : 1
      exact congrArg F.map (congrFun (U.deckEquiv g).property z)
    exact eq_basedMap_of_map_eq _ _ he
  have hloop : ((d.symm.map B.map.continuous).cast hEnd.symm B.point.symm) =
      (((projectedDeckLoop U g d).map F.map.continuous).cast F.point.symm F.point.symm).symm := by
    exact Path.ext (funext fun _ => rfl)
  rw [show B = PointedMap.mk B.map B.point from rfl,
    higherInduced_transport B.map hEnd B.point n d.symm, hloop]
  change CubeCollar.equiv _ (higherInduced n B' (higherInduced n h a)) = _
  have hval : higherInduced n B' (higherInduced n h a) = higherInduced n B a := by
    rw [← MonoidHom.comp_apply, ← higherInduced_comp, hcomp]
  have hclass : F.induced g =
      loopClass (((projectedDeckLoop U g d).map F.map.continuous).cast
        F.point.symm F.point.symm) :=
    (congrArg F.induced (projectedDeckLoop_class U g d).symm).trans
      (P202.Topology.inducedFormula _ _ _ _ F _)
  rw [hval, hclass]
  rfl

end HigherTransport

/-- Represent a cellular obstruction in the cube model of the homotopy
group, based at the value of the attaching map at the quotient pole. -/
def sphereCube {Y : Type v} [TopologicalSpace Y] (n : ℕ) (b : C(Sphere (n + 2), Y)) :
    CubeMap (n + 1) (b (cubeSpherePresentation n).pole) :=
  ⟨b.comp (cubeSpherePresentation n).map,
    fun z hz => congrArg b ((cubeSpherePresentation n).boundary z hz)⟩

theorem sphereCube_class_eq_one_iff {Y : Type v} [TopologicalSpace Y]
    (n : ℕ) (b : C(Sphere (n + 2), Y)) :
    cubeClass (sphereCube n b) = 1 ↔ b.Nullhomotopic := by
  let q := cubeSpherePresentation n
  constructor
  · intro h
    have h' : cubeClass (sphereCube n b) = cubeClass (GenLoop.const : CubeMap (n + 1) (b q.pole)) :=
      h
    obtain ⟨H⟩ := (higherClassEquality _ _ _ _ _).mp h'
    exact sphere_null_of_cube_null q b (sphereCube n b) (fun _ => rfl) H
  · rintro ⟨y, ⟨H⟩⟩
    let d := H.evalAt q.pole
    let K : MovingCubeHomotopy d (sphereCube n b) (GenLoop.const : CubeMap (n + 1) y) :=
      { toFun := fun p => H (p.1, q.map p.2)
        continuous_toFun := H.continuous.comp
          (continuous_fst.prodMk (q.map.continuous.comp continuous_snd))
        map_zero_left := fun z => H.apply_zero (q.map z)
        map_one_left := fun z => H.apply_one (q.map z)
        boundary := fun t z hz => congrArg (fun w => H (t, w)) (q.boundary z hz) }
    exact cubeClass_eq_one_of_moving d (sphereCube n b) K

/-- A sphere based by transport along the specified path to its pole. -/
def transportedSphereClass {Y : Type v} [TopologicalSpace Y] {y : Y} (n : ℕ)
    (b : C(Sphere (n + 2), Y)) (d : Path y (b (cubeSpherePresentation n).pole)) :
    HigherPi (n + 1) Y y :=
  CubeCollar.equiv d.symm (cubeClass (sphereCube n b))

theorem transportedSphereClass_eq_one_iff {Y : Type v} [TopologicalSpace Y] {y : Y} (n : ℕ)
    (b : C(Sphere (n + 2), Y)) (d : Path y (b (cubeSpherePresentation n).pole)) :
    transportedSphereClass n b d = 1 ↔ b.Nullhomotopic := by
  let e := CubeCollar.equiv (n := n) d.symm
  refine Iff.trans ?_ (sphereCube_class_eq_one_iff n b)
  constructor
  · intro h
    exact e.injective (h.trans e.map_one.symm)
  · intro h
    exact (congrArg e h).trans e.map_one

section PrismBoundary

open Topology.RelativeDiskHomotopy (relativeDisk RelativeLoop RelativePi prismPair)
open private Faces horn baseFaces mem_horn mem_baseFaces contractHorn hornMotion_zero
  hornMotion_one extendFaces toPrism fromPrism toPrism_fromPrism fromPrism_toPrism
  mem_prismBoundary fromPrism_boundary diskOfMap diskHomotopy
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeDiskHomotopy
open private prismBoundary from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeDiskHomotopy

/-- Collapse the sides and top of the reference prism using their contraction,
and extend the contraction across the disk while preserving its boundary. -/
private theorem exists_boundaryChart (k : ℕ) : Nonempty (BoundaryChart.{u} k) := by
  let l := horn (baseFaces k)
  let C := contractHorn (baseFaces k)
  have h₀ (x : _) : (C (0, x)).val = x.val := hornMotion_zero _
  obtain ⟨H, H₀, Hside, Hpres⟩ := extendFaces l
    (ContinuousMap.id (I^(Option (Fin k))))
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(Faces l, I^(Option (Fin k)))).comp C) h₀
  have hh (t : I) (x : I^(Option (Fin k))) (hx : x ∈ Faces (prismBoundary k)) :
      H (t, x) ∈ Faces (prismBoundary k) := by
    exact Hpres (prismBoundary k) (Faces (prismBoundary k))
      (fun _ h => h) (fun s y _ =>
        (mem_prismBoundary.{u}).mpr
          (CellularObstructionCocycleSpec.horn_subset k
            (by
              rcases (mem_horn (baseFaces k) _).mp (C (s, y)).property with ht | hs
              · exact Or.inr ht
              · exact Or.inl (mem_baseFaces.mp hs)))) t x hx
  let F : C(I × (I^(Option (Fin k))), (prismPair.{u} k).space) := toPrism.comp H
  let D := diskOfMap (F.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩)
    (fun x hx => (mem_prismBoundary.{u}).mp (hh 1 x hx))
  let hD : PairHomotopy (𝟙 (prismPair.{u} k)) D :=
    diskHomotopy F (fun x => congrArg toPrism (H₀ x))
      (fun x => by change F (1, x) = F (1, fromPrism (toPrism.{u} x))
                   rw [fromPrism_toPrism])
      (fun t x hx => (mem_prismBoundary.{u}).mp (hh t x hx))
  have hm {x : (prismPair.{u} k).space}
      (hx : x ∈ CellularObstructionCocycleSpec.horn k) : fromPrism x ∈ Faces l := by
    apply (mem_horn _ _).mpr
    exact hx.elim (fun h => Or.inr (mem_baseFaces.mpr h)) Or.inl
  refine ⟨⟨D, hD, ?_, ?_⟩⟩
  · intro t x hx
    change toPrism.{u} (H (t, fromPrism x)) ∈ CellularObstructionCocycleSpec.horn k
    rw [Hside t ⟨fromPrism x, hm hx⟩]
    rcases (mem_horn (baseFaces k) _).mp (C (t, ⟨fromPrism x, hm hx⟩)).property with ht | hs
    · exact Or.inr ht
    · exact Or.inl (mem_baseFaces.mp hs)
  · intro x hx
    change toPrism.{u} (H (1, fromPrism x)) = _
    rw [Hside 1 ⟨fromPrism x, hm hx⟩]
    exact congrArg toPrism (hornMotion_one _)

end PrismBoundary

section DiskEvaluation

open P202.Topology.CubeCollar
open RelativeDiskHomotopySpec (relativeBasepoint pointedInclusion RelativeFiber
  RelativePi RelativeLoop relativeDisk prismPair)

variable {P : Pair.{u}} {a : P.sub} {n : ℕ}
variable {Y : TopCat.{v}} {y : Y}

/-- Take the boundary class of a relative disk and move its marked point
back to the selected point in the lower space. -/
private def boundaryValue (b : BoundaryChart.{u} (n + 1))
    (D : prismPair.{u} (n + 1) ⟶ P) (d : Path a (D.restrict (prismPole (n + 1)))) :
    HigherPi (n + 1) P.sub a :=
  CubeCollar.equiv d.symm
    (cubeClass (cubeMap (PointedMap.mk D.restrict.hom rfl) b.cube))

private theorem boundaryValue_path [SimplyConnectedSpace P.sub]
    (b : BoundaryChart.{u} (n + 1)) (D : prismPair.{u} (n + 1) ⟶ P)
    (d e : Path a (D.restrict (prismPole (n + 1)))) :
    boundaryValue b D d = boundaryValue b D e := by
  unfold boundaryValue
  rw [transport_eq_of_simplyConnected d.symm e.symm n]

private theorem boundaryValue_homotopic [SimplyConnectedSpace P.sub]
    (b : BoundaryChart.{u} (n + 1)) {D E : prismPair.{u} (n + 1) ⟶ P}
    (H : PairHomotopy D E) (d : Path a (D.restrict (prismPole (n + 1))))
    (e : Path a (E.restrict (prismPole (n + 1)))) :
    boundaryValue b D d = boundaryValue b E e := by
  let J := P202.PrismHomotopy.restrictHomotopy H
  let p := J.evalAt (prismPole (n + 1))
  let K : MovingCubeHomotopy p
      (cubeMap (PointedMap.mk D.restrict.hom rfl) b.cube)
      (cubeMap (PointedMap.mk E.restrict.hom rfl) b.cube) :=
    { toFun := fun tx => J (tx.1, b.cube tx.2)
      continuous_toFun := J.continuous.comp (continuous_fst.prodMk
        (b.cube.val.continuous.comp continuous_snd))
      map_zero_left := fun x => J.apply_zero (b.cube x)
      map_one_left := fun x => J.apply_one (b.cube x)
      boundary := fun t x hx => congrArg (fun s => J (t, s)) (GenLoop.boundary b.cube x hx) }
  rw [boundaryValue_path b E e (d.trans p)]
  unfold boundaryValue
  rw [Path.trans_symm, transport_trans]
  change _ = CubeCollar.equiv d.symm (CubeCollar.equiv p.symm
    (cubeClass (cubeMap (PointedMap.mk E.restrict.hom rfl) b.cube)))
  rw [← class_eq_of_moving K]
  exact congrArg (CubeCollar.equiv (n := n) d.symm) (transport_inverse p _).symm

private def relativeBottom (a : P.sub) : BasedMap (relativeBasepoint a) a :=
  ⟨fiberProjection (pointedInclusion a).map a.val, rfl⟩

private theorem relativeDisk_horn_value (g : RelativeLoop n a)
    {x : (prismPair.{u} (n + 1)).space} (hx : x ∈ CellularObstructionCocycleSpec.horn (n + 1)) :
    (relativeDisk g).map x = a.val := by
  change (g x.down.1).val.2 x.down.2 = a.val
  rcases hx with h | h
  · rw [GenLoop.boundary g _ h]
    rfl
  · rw [h]
    exact (g x.down.1).property.2

private theorem boundaryValue_relativeDisk [SimplyConnectedSpace P.sub]
    (b : BoundaryChart.{u} (n + 1)) (g : RelativeLoop n a)
    (d : Path a ((relativeDisk g).restrict (prismPole (n + 1)))) :
    boundaryValue b (relativeDisk g) d =
      higherInduced n (relativeBottom a) (cubeClass g) := by
  let D := relativeDisk g
  have hp : D.restrict (prismPole (n + 1)) = a :=
    Subtype.ext (relativeDisk_horn_value g (Or.inr rfl))
  let J := P202.PrismHomotopy.restrictHomotopy b.deformation
  have hb : Continuous (bottom.{u} (n + 1)) :=
    (Homeomorph.ulift.symm.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _
  let m : C(I × UnitCube (n + 1), (prismPair.{u} (n + 1)).sub) :=
    ⟨fun tx => J (tx.1, bottom (n + 1) tx.2),
      J.continuous.comp (continuous_fst.prodMk (hb.comp continuous_snd))⟩
  let e := (Path.refl a).cast rfl hp
  rw [boundaryValue_path b D d e]
  have h₀ (x : UnitCube (n + 1)) :
      D.restrict (m (0, x)) = cubeMap (relativeBottom a) g x := by
    change D.restrict (J (0, bottom (n + 1) x)) = _
    rw [J.apply_zero]
    exact Subtype.ext (g x).property.1
  have h₁ (x : UnitCube (n + 1)) :
      D.restrict (m (1, x)) = cubeMap (PointedMap.mk D.restrict.hom rfl) b.cube x := by
    change D.restrict (J (1, bottom (n + 1) x)) = _
    rw [J.apply_one]
    rfl
  let K : MovingCubeHomotopy e (cubeMap (relativeBottom a) g)
      (cubeMap (PointedMap.mk D.restrict.hom rfl) b.cube) :=
    { toFun := fun tx => D.restrict (m tx)
      continuous_toFun := D.restrict.hom.continuous.comp m.continuous
      map_zero_left := h₀
      map_one_left := h₁
      boundary := fun t x hx => Subtype.ext
        (relativeDisk_horn_value g (b.preservesHorn t _ (Or.inl hx))) }
  rw [higherInducedFormula]
  unfold boundaryValue
  rw [← class_eq_of_moving K]
  exact transport_inverse e (cubeClass (cubeMap (relativeBottom a) g))

end DiskEvaluation

section RelativeEvaluation

open RelativeHurewicz (relativeHurewiczHom)
open RelativeHurewiczSpec (H)
open RelativeDiskHomotopySpec (RelativePi RelativeLoop relativeDisk prismPair)
open Topology.RelativeDiskHomotopy (prismDiskClass_spec)
open private relativeHurewiczHom_injective relativeHurewiczHom_surjective
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeHurewicz

variable {P : Pair.{u}} {a : P.sub} {n : ℕ}
variable {Y : TopCat.{v}} {y : Y}

/-- Relative boundary followed by the induced map on the lower space. -/
private def projectedBoundary (F : BasedMap a y) (j : ℕ) :
    RelativePi (j + 1) a →* HigherPi (j + 2) Y y where
  toFun q := higherInduced (j + 1) (F.comp (relativeBottom a)) (MulOpposite.op q)
  map_one' := map_one _
  map_mul' p q := by
    change higherInduced (j + 1) (F.comp (relativeBottom a))
        (MulOpposite.op q * MulOpposite.op p) = _
    rw [map_mul, mul_comm]

private def firstRelativeEquiv [SimplyConnectedSpace P.sub]
    (a : P.sub) (o : RelativeHurewiczSpec.DiskOrientation.{u} n)
    (hc : ∀ j < n + 2, RelativeDiskCondition j P.subspace) :
    RelativePi n a ≃* Multiplicative (H P ((n + 2 : ℕ) : ℤ)) :=
  MulEquiv.ofBijective (relativeHurewiczHom a o)
    ⟨relativeHurewiczHom_injective a o hc, relativeHurewiczHom_surjective a o hc⟩

private def relativeEvaluation [SimplyConnectedSpace P.sub] (F : BasedMap a y) (j : ℕ)
    (o : RelativeHurewiczSpec.DiskOrientation.{u} (j + 1))
    (hc : ∀ i < j + 3, RelativeDiskCondition i P.subspace) :
    H P ((j + 3 : ℕ) : ℤ) →ₗ[ℤ] Additive (HigherPi (j + 2) Y y) := by
  let J := ((projectedBoundary F j).comp (firstRelativeEquiv a o hc).symm.toMonoidHom).toAdditive
  exact {
    toAddHom := J.toAddHom
    map_smul' := fun r x => by
      exact (congrArg J (int_smul_eq_zsmul (H P ((j + 3 : ℕ) : ℤ)).isModule r x)).trans
        (map_zsmul J r x) }

private def projectedBoundaryValue (F : BasedMap a y) (b : BoundaryChart.{u} (n + 1))
    (D : prismPair.{u} (n + 1) ⟶ P) (d : Path a (D.restrict (prismPole (n + 1)))) :
    HigherPi (n + 1) Y y :=
  higherInduced n F (boundaryValue b D d)

private theorem projectedBoundaryValue_formula
    (F : BasedMap a y) (b : BoundaryChart.{u} (n + 1))
    (D : prismPair.{u} (n + 1) ⟶ P) (d : Path a (D.restrict (prismPole (n + 1)))) :
    projectedBoundaryValue F b D d =
      CubeCollar.equiv (n := n) (((d.map F.map.continuous).cast F.point.symm rfl).symm)
        (cubeClass (cubeMap (PointedMap.mk (F.map.comp D.restrict.hom) rfl) b.cube)) := by
  unfold projectedBoundaryValue boundaryValue
  rw [show F = PointedMap.mk F.map F.point from rfl, higherInduced_transport (h₀ := rfl)]
  have hp : ((d.symm.map F.map.continuous).cast rfl F.point.symm) =
    (((d.map F.map.continuous).cast F.point.symm rfl).symm) := Path.ext (funext fun _ => rfl)
  rw [hp, higherInducedFormula, ← cubeMap_comp]
  rfl

private theorem relativeEvaluation_disk [SimplyConnectedSpace P.sub]
    (F : BasedMap a y) (j : ℕ) (o : RelativeHurewiczSpec.DiskOrientation.{u} (j + 1))
    (hc : ∀ i < j + 3, RelativeDiskCondition i P.subspace)
    (b : BoundaryChart.{u} (j + 2))
    (D : prismPair.{u} (j + 2) ⟶ P) (d : Path a (D.restrict (prismPole (j + 2)))) :
    relativeEvaluation F j o hc
      ((relativeHomologyFunctor ℤ ℤ ((j + 3 : ℕ) : ℤ)).map D (o 1)) =
      Additive.ofMul (projectedBoundaryValue F b D d) := by
  obtain ⟨g, _, ⟨T⟩⟩ := prismDiskClass_spec a D
  let e := PathConnectedSpace.somePath a ((relativeDisk g).restrict (prismPole (j + 2)))
  have hH := (P202.PrismHomotopy.relativeHomology ℤ ℤ T ((j + 3 : ℕ) : ℤ)).1
  rw [hH]
  unfold projectedBoundaryValue
  rw [boundaryValue_homotopic b T d e, boundaryValue_relativeDisk]
  let h := firstRelativeEquiv a o hc
  have hg : h (Quotient.mk _ g) = Multiplicative.ofAdd
      ((relativeHomologyFunctor ℤ ℤ ((j + 3 : ℕ) : ℤ)).map (relativeDisk g) (o 1)) := rfl
  change Additive.ofMul (projectedBoundary F j
     (h.symm (Multiplicative.ofAdd
      ((relativeHomologyFunctor ℤ ℤ ((j + 3 : ℕ) : ℤ)).map (relativeDisk g) (o 1))))) = _
  have hv := (congrArg h.symm hg.symm).trans (h.symm_apply_apply (Quotient.mk _ g))
  apply congrArg Additive.ofMul
  refine (congrArg (projectedBoundary F j) hv).trans ?_
  exact DFunLike.congr_fun (higherInduced_comp (j + 1) (relativeBottom a) F) _

private theorem projectedBoundaryValue_constant (F : BasedMap a y)
    (b : BoundaryChart.{u} (n + 1)) (D : prismPair.{u} (n + 1) ⟶ P)
    (d : Path a (D.restrict (prismPole (n + 1))))
    (h : ∀ z, D.restrict z = D.restrict (prismPole (n + 1))) :
    projectedBoundaryValue F b D d = 1 := by
  unfold projectedBoundaryValue boundaryValue
  have he : cubeMap (PointedMap.mk D.restrict.hom rfl) b.cube = GenLoop.const := by
    apply Subtype.ext
    apply ContinuousMap.ext
    exact fun x => h (b.cube x)
  rw [he, (higherGroupConvention n _ _).2.1, map_one, map_one]

end RelativeEvaluation

section StageGeometry

variable {Z : TopCat.{u}} [CWStructure Z] (A : Subcomplex Z) (k : ℕ)
variable {z : stageSet A (k + 3)} (U : BasedUniversalCover Z z.val)
variable {G : Type w} [Group G] (label : G ≃* Pi1 Z z.val)
variable {Y : TopCat.{v}} {y : Y} (f : BasedMap z y)

private theorem relabelledRegular : IsRegular U.projection.map (deckLabels A k U label) := by
  refine ⟨U.regular.1, ?_⟩
  intro b x x'
  obtain ⟨g, hg, huniq⟩ := U.regular.2 b x x'
  refine ⟨label.symm g, ?_, ?_⟩
  · simpa only [deckLabels, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] using hg
  · intro q hq
    exact label.injective ((huniq (label q) hq).trans (label.apply_symm_apply g).symm)

private def lowerStageHomeomorph :
    (ObstructionLayer A k U).sub ≃ₜ relativeObstructionStage U.projection.map A (k + 2) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, stageSet_mono A (Nat.le_succ _) x.property⟩, x.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  continuous_toFun := by
    have h₁ : Continuous (Subtype.val :
        (ObstructionLayer A k U).sub → (ObstructionLayer A k U).space) :=
      continuous_subtype_val
    have h₂ : Continuous (Subtype.val : (ObstructionLayer A k U).space → U.space) :=
      continuous_subtype_val
    exact (h₂.comp h₁).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem lowerStageSimplyConnected (stageConn : relativeObstructionStageConnectivity.{u,u}) :
    SimplyConnectedSpace (ObstructionLayer A k U).sub :=
  (lowerStageHomeomorph A k U).toHomotopyEquiv.simplyConnectedSpace_iff.mpr
    (stageConn U.projection.map U.regular.1 U.simplyConnected A (k + 2) (by omega)).1

private theorem stageCompression (stageConn : relativeObstructionStageConnectivity.{u,u}) :
    ∀ i < k + 3, RelativeDiskCondition i (ObstructionLayer A k U).subspace := by
  intro i hi L
  let e := P202.Topology.cellularDiskHomeomorph i
  obtain ⟨g, hg, ⟨H⟩⟩ := (stageConn U.projection.map U.regular.1 U.simplyConnected A
    (k + 2) (by omega)).2.1 i (by omega) (L.val.comp ⟨e, e.continuous⟩) (fun z => by
      apply L.property
      change ‖z.val‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using z.property)
  refine ⟨⟨fun x => ⟨g (e.symm x), hg ⟨e.symm x, rfl⟩⟩,
    (g.continuous.comp e.symm.continuous).subtype_mk _⟩, ⟨{
      toFun := fun p : I × ClosedDisk i => H.toHomotopy.toContinuousMap (p.1, e.symm p.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
      map_zero_left := fun x => (H.apply_zero _).trans (congrArg L.val (e.apply_symm_apply x))
      map_one_left := fun x => H.apply_one _
      prop' := ?_ }⟩⟩
  intro t x hx
  have hnorm : ‖x.val‖ = 1 := hx
  have hz : x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin i)) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hnorm
  exact (H.eq_fst t ⟨⟨x.val, hz⟩, Subtype.ext rfl⟩).trans
    (congrArg L.val (e.apply_symm_apply x))

private def lowerInclusion : BasedMap z z.val :=
  ⟨downstairsInclusion A (k + 2), rfl⟩

include U in
private theorem lowerInclusion_bijective
    (stageConn : relativeObstructionStageConnectivity.{u,u}) :
    Function.Bijective (lowerInclusion A k (z := z)).induced := by
  let M := FundamentalGroup.map (downstairsInclusion A (k + 2)) z
  have hM : Function.Bijective M :=
    (stageConn U.projection.map U.regular.1 U.simplyConnected A (k + 2) (by omega)).2.2.2 z
  have hEq : FundamentalGroup.mapOfEq (downstairsInclusion A (k + 2))
      (rfl : downstairsInclusion A (k + 2) z = z.val) = M := by
    ext x
    exact congrArg (fun q : FundamentalGroup Z z.val => q.asHom) (Iso.refl_conj (M x))
  change Function.Bijective (oppositeHom (FundamentalGroup.mapOfEq
    (downstairsInclusion A (k + 2)) (rfl : downstairsInclusion A (k + 2) z = z.val)))
  rw [hEq]
  exact MulOpposite.opEquiv.bijective.comp (hM.comp MulOpposite.opEquiv.symm.bijective)

private def coefficientAction (stageConn : relativeObstructionStageConnectivity.{u,u}) :
    G →* MulAut (HigherPi (k + 2) Y y) :=
  let e := MulEquiv.ofBijective (lowerInclusion A k (z := z)).induced
    (lowerInclusion_bijective A k U stageConn)
  (higherLoopAction (k + 1) y).comp
    (f.induced.comp (e.symm.toMonoidHom.comp label.toMonoidHom))

private theorem coefficientAction_spec (stageConn : relativeObstructionStageConnectivity.{u,u}) :
    IsCoefficientAction A k label f (coefficientAction A k U label f stageConn) := by
  intro q d hq
  let e := MulEquiv.ofBijective (lowerInclusion A k (z := z)).induced
    (lowerInclusion_bijective A k U stageConn)
  have h : e (loopClass d) = label q :=
    (P202.Topology.inducedFormula _ _ _ _ (lowerInclusion A k) d).trans hq
  have he := (congrArg e.symm h).symm.trans (e.symm_apply_apply _)
  change higherLoopAction (k + 1) y (f.induced (e.symm (label q))) = _
  rw [he, P202.Topology.inducedFormula _ _ _ _ f d]
  rfl

end StageGeometry

section GroupRing

variable {G : Type w} [Group G] {M : Type u} {N : Type v}
  [AddCommGroup M] [Module ℤ[G] M] [AddCommGroup N] [Module ℤ[G] N]

private theorem groupRing_smul (F : M →+ N)
    (h : ∀ q : G, ∀ x, F (MonoidAlgebra.of ℤ G q • x) = MonoidAlgebra.of ℤ G q • F x)
    (r : ℤ[G]) (x : M) : F (r • x) = r • F x := by
  induction r using MonoidAlgebra.induction_on with
  | of q => exact h q x
  | smul a r hr =>
    rw [smul_assoc, smul_assoc]
    exact (F.map_zsmul a (r • x)).trans (congrArg (fun t : N => a • t) hr)
  | add r s hr hs =>
    rw [add_smul, map_add, hr, hs, add_smul]

end GroupRing

section Orientation

open RelativeDiskHomotopySpec (prismPair)
open RelativeHurewiczSpec (cubePair)
open P202Specs.GoodPairQuotient (quotientSpace quotientPair quotientPairMap quotientProjection)
open P202Specs.SingularChains (homologyFunctor)
open P202Specs.CellularChains (pairConnecting)
open P202.Homology.CellularDegrees
open P202.Homology.CellularDegrees.ConnectingBridge
open private Faces baseFaces mem_baseFaces isClosed_faces
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeDiskHomotopy

private def prismBoundaryQuotient (m : ℕ) (hm : 0 < m) :
    (prismPair.{u} m).sub ⟶ quotientSpace (cubePair.{u} m) := by
  classical
  let S := (prismPair.{u} m).sub
  let A : Set S := {x | x.val.down.2 = 0}
  let B : Set S := {x | x.val ∈ CellularObstructionCocycleSpec.horn m}
  have hc : Continuous (fun x : S => x.val.down) :=
    Homeomorph.ulift.continuous.comp continuous_subtype_val
  have hB : IsClosed B := by
    change IsClosed {x : S | x.val.down.1 ∈ Cube.boundary (Fin m) ∨ x.val.down.2 = 1}
    have hb : IsClosed (Cube.boundary (Fin m)) := by
      convert isClosed_faces (baseFaces m) using 1
      ext x
      exact mem_baseFaces.symm
    exact (hb.preimage (continuous_fst.comp hc)).union
      (isClosed_eq (continuous_snd.comp hc) continuous_const)
  have hA : IsClosed A := isClosed_eq (continuous_snd.comp hc) continuous_const
  have hunion : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    exact x.property.elim (fun h => Or.inr (Or.inl h))
      (fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr h')))
  let Q := cubePair.{u} m
  let base : Q.space := ULift.up (fun _ => 1)
  let q : C(S, quotientSpace Q) := (quotientProjection Q).hom.comp
    ⟨fun x => ULift.up x.val.down.1,
      Homeomorph.ulift.symm.continuous.comp (continuous_fst.comp hc)⟩
  refine TopCat.ofHom ⟨A.piecewise q (fun _ => quotientProjection Q base), ?_⟩
  apply q.continuous.piecewise _ continuous_const
  intro x hx
  have ha : x ∈ A := hA.closure_eq ▸ hx.1
  have hAB : Aᶜ ⊆ B := fun t ht => (show t ∈ A ∪ B by rw [hunion]; trivial).resolve_left ht
  have hb : x ∈ B := hB.closure_eq ▸ closure_mono hAB (frontier_subset_closure (by rwa [frontier_compl]))
  have he : x.val.down.1 ∈ Cube.boundary (Fin m) :=
    hb.resolve_right (fun h => zero_ne_one (ha.symm.trans h))
  exact Quotient.sound (Or.inr ⟨he, ⟨⟨0, hm⟩, Or.inr rfl⟩⟩)

private theorem prismBoundaryQuotient_comp (m : ℕ) (hm : 0 < m) (b : BoundaryChart.{u} m) :
    prismBoundaryQuotient m hm ≫ sphereMap b.cube = b.disk.restrict := by
  classical
  apply TopCat.ext
  intro x
  change sphereMap b.cube (if x.val.down.2 = 0 then
    quotientProjection (cubePair.{u} m) (ULift.up x.val.down.1) else
    quotientProjection (cubePair.{u} m) (ULift.up (fun _ => 1))) = b.disk.restrict x
  by_cases hx : x.val.down.2 = 0
  · rw [ite_eq_left hx]
    change b.disk.restrict (bottom m x.val.down.1) = _
    congr 1
    apply Subtype.ext
    apply ULift.ext
    exact Prod.ext rfl hx.symm
  · rw [ite_eq_right hx]
    change b.cube (fun _ => 1) = _
    rw [GenLoop.boundary b.cube _ ⟨⟨0, hm⟩, Or.inr rfl⟩]
    exact (Subtype.ext (b.collapse x.val (x.property.elim Or.inl
      (fun h => Or.inr (h.resolve_left hx))))).symm

private theorem referenceBoundaryGenerator (k : ℕ)
    (s : SphereOrientation.{u} (k + 2))
    (b : BoundaryChart.{u} (k + 2))
    (e : referenceDiskPair.{u} (k + 3) ≅ prismPair.{u} (k + 2)) :
    ∃ o : DiskOrientation.{u} k, CalibratesBoundary k s b e o := by
  let m := k + 2
  let H := homologyFunctor ℤ ℤ (m : ℤ)
  let f := H.map (sphereMap b.cube ≫ e.inv.restrict)
  let D := referenceDiskConnectingIso ℤ ℤ m (by dsimp [m]; omega)
  let q := H.map (e.hom.restrict ≫ prismBoundaryQuotient m (by dsimp [m]; omega))
  have hi : e.hom.restrict ≫ e.inv.restrict = 𝟙 _ := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : referenceDiskPair.{u} (k + 3) ⟶ _ => f.map x.val) e.hom_inv_id
  have hs : H.map b.disk.restrict = 𝟙 _ := by
    have h := (P202.PrismHomotopy.homology ℤ ℤ
      (P202.PrismHomotopy.restrictHomotopy b.deformation) (m : ℤ)).1
    have hid : PairMap.restrict (𝟙 (prismPair.{u} m)) = 𝟙 _ := rfl
    rw [hid] at h
    exact h.symm.trans (H.map_id _)
  have hq : q ≫ f = 𝟙 _ := by
    dsimp only [q, f]
    rw [← Functor.map_comp, Category.assoc, ← Category.assoc (prismBoundaryQuotient m _),
      prismBoundaryQuotient_comp, Functor.map_comp, Functor.map_comp, hs, Category.id_comp,
      ← Functor.map_comp, hi]
    exact H.map_id _
  let g := Classical.choice ((P202.Homology.DiskBridge.referenceDiskHomology ℤ ℤ
    (m + 1) (m + 1)).1 rfl)
  let t := g.symm.trans D.toLinearEquiv
  have hf : Function.Bijective f := by
    have hsurj : Function.Surjective f := fun x =>
      ⟨q x, ConcreteCategory.congr_hom hq x⟩
    let F : ℤ →ₗ[ℤ] ℤ := t.symm.toLinearMap.comp (f.hom.comp s.toLinearMap)
    have hF : Function.Surjective F :=
      t.symm.surjective.comp (hsurj.comp s.surjective)
    have hinj : Function.Injective F := by
      obtain ⟨a, ha⟩ := hF 1
      have hlin (x : ℤ) : F x = x * F 1 := by
        simpa only [Int.zsmul_eq_mul, mul_one] using (F.map_smul x (1 : ℤ))
      have hne : F 1 ≠ 0 := fun h => by rw [hlin, h, mul_zero] at ha; exact zero_ne_one ha
      intro x y h
      exact mul_right_cancel₀ hne ((hlin x).symm.trans (h.trans (hlin y)))
    refine ⟨?_, hsurj⟩
    intro x y h
    obtain ⟨a, rfl⟩ := s.surjective x
    obtain ⟨c, rfl⟩ := s.surjective y
    exact congrArg s (hinj (congrArg t.symm h))
  let o := s.trans ((LinearEquiv.ofBijective f.hom hf).trans D.toLinearEquiv.symm)
  refine ⟨o, ?_⟩
  change f (s 1) = D.hom (o 1)
  exact (D.toLinearEquiv.apply_symm_apply (f (s 1))).symm

end Orientation

section DeckAction

open RelativeDiskHomotopySpec (prismPair)
variable {P : Pair.{u}} {a : P.sub} {Y : TopCat.{v}} {y : Y} {n : ℕ}

private theorem projectedBoundaryValue_translate
    (F : BasedMap a y) (T : P ⟶ P) (hT : F.map.comp T.restrict.hom = F.map)
    (d₀ : Path a (T.restrict a)) (b : BoundaryChart.{u} (n + 1))
    (D : prismPair.{u} (n + 1) ⟶ P) (d : Path a (D.restrict (prismPole (n + 1)))) :
    let h₀ : F.map (T.restrict a) = y := (DFunLike.congr_fun hT a).trans F.point
    let l := (d₀.map F.map.continuous).cast F.point.symm h₀.symm
    projectedBoundaryValue F b (D ≫ T) (d₀.trans (d.map T.restrict.hom.continuous)) =
      CubeCollar.equiv (n := n) l.symm (projectedBoundaryValue F b D d) := by
  intro h₀ l
  let T₀ : BasedMap a (T.restrict a) := ⟨T.restrict.hom, rfl⟩
  let F' : BasedMap (T.restrict a) y := ⟨F.map, h₀⟩
  have hFF : F'.comp T₀ = F := eq_basedMap_of_map_eq _ _ hT
  have hpath : ((d.map T.restrict.hom.continuous).symm) =
      d.symm.map T.restrict.hom.continuous := Path.ext (funext fun _ => rfl)
  have hloop : (d₀.symm.map F.map.continuous).cast h₀.symm F.point.symm = l.symm :=
    Path.ext (funext fun _ => rfl)
  let A := cubeMap (PointedMap.mk D.restrict.hom rfl) b.cube
  have hc :
      cubeMap (PointedMap.mk (D ≫ T).restrict.hom rfl) b.cube =
        cubeMap (PointedMap.mk T.restrict.hom (x := D.restrict (prismPole (n + 1))) rfl) A := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    rfl
  unfold projectedBoundaryValue boundaryValue
  refine (congrArg (fun c => higherInduced n F
    (CubeCollar.equiv (n := n) (d₀.trans (d.map T.restrict.hom.continuous)).symm (cubeClass c)))
      hc).trans ?_
  rw [Path.trans_symm, transport_trans, hpath, ← higherInducedFormula]
  change higherInduced n F
    (CubeCollar.equiv d₀.symm
      (CubeCollar.equiv (d.symm.map T.restrict.hom.continuous)
        (higherInduced n (PointedMap.mk T.restrict.hom rfl) (cubeClass A)))) = _
  rw [← higherTransport_natural, show F = PointedMap.mk F.map F.point from rfl,
    higherInduced_transport F.map h₀ F.point n d₀.symm, hloop]
  apply congrArg (CubeCollar.equiv (n := n) l.symm)
  change higherInduced n F' (higherInduced n T₀ (CubeCollar.equiv d.symm (cubeClass A))) =
    higherInduced n F (CubeCollar.equiv d.symm (cubeClass A))
  rw [← MonoidHom.comp_apply, ← higherInduced_comp, hFF]

end DeckAction

section Assemble

open RelativeDiskHomotopySpec (prismPair relativeDisk RelativeLoop)
open RelativeHurewicz (referencePrismIso)
open RelativeHurewiczSpec (H)

variable {Z : TopCat.{u}} [CWStructure Z] (A : Subcomplex Z) (k : ℕ)
variable {z : stageSet A (k + 3)} (U : BasedUniversalCover Z z.val)
variable {G : Type w} [Group G] (label : G ≃* Pi1 Z z.val)
variable {Y : TopCat.{v}} {y : Y} (f : BasedMap z y)

private theorem deckLoop_action
    (ρ : G →* MulAut (HigherPi (k + 2) Y y)) (hρ : IsCoefficientAction A k label f ρ)
    (q : G)
    (d : Path (liftedBasepoint A k U) ((stageLayerDeck U.projection.map A (k + 3)
      (deckLabels A k U label q)).asHom.restrict (liftedBasepoint A k U))) :
    let F := liftedMap A k U f
    let T := (stageLayerDeck U.projection.map A (k + 3) (deckLabels A k U label q)).asHom
    ∀ h : F.map (T.restrict (liftedBasepoint A k U)) = y,
      ρ q = CubeCollar.equiv (n := k + 1)
        (((d.map F.map.continuous).cast F.point.symm h.symm).symm) := by
  intro F T h
  let dlabel := U.deckEquiv (label q)
  have hs : projectLower A k U (liftedBasepoint A k U) = z :=
    Subtype.ext U.projection.point
  have ht : projectLower A k U (T.restrict (liftedBasepoint A k U)) = z :=
    Subtype.ext ((congrFun dlabel.property U.point).trans U.projection.point)
  let l := (d.map (projectLower A k U).continuous).cast hs.symm ht.symm
  let j : C((ObstructionLayer A k U).sub, U.space) :=
    ⟨fun x => x.val.val, continuous_subtype_val.comp continuous_subtype_val⟩
  have hproj : l.map (downstairsInclusion A (k + 2)).continuous =
      projectedDeckLoop U (label q) (d.map j.continuous) :=
    Path.ext (funext fun _ => rfl)
  have he := hρ q l (by rw [hproj]; exact projectedDeckLoop_class U (label q) _)
  have hl : ((l.map f.map.continuous).cast f.point.symm f.point.symm) =
      (d.map F.map.continuous).cast F.point.symm h.symm :=
    Path.ext (funext fun _ => rfl)
  rwa [hl] at he

private theorem relativeEvaluation_deck [SimplyConnectedSpace (ObstructionLayer A k U).sub]
    (ρ : G →* MulAut (HigherPi (k + 2) Y y)) (hρ : IsCoefficientAction A k label f ρ)
    (o : RelativeHurewiczSpec.DiskOrientation.{u} (k + 1))
    (hc : ∀ i < k + 3, RelativeDiskCondition i (ObstructionLayer A k U).subspace)
    (b : BoundaryChart.{u} (k + 2)) (q : G)
    (x : H (ObstructionLayer A k U) ((k + 3 : ℕ) : ℤ)) :
    let T := (stageLayerDeck U.projection.map A (k + 3) (deckLabels A k U label q)).asHom
    relativeEvaluation (liftedMap A k U f) k o hc
      ((relativeHomologyFunctor ℤ ℤ ((k + 3 : ℕ) : ℤ)).map T x) =
      Additive.ofMul (ρ q ((relativeEvaluation (liftedMap A k U f) k o hc x).toMul)) := by
  intro T
  let F := liftedMap A k U f
  let a := liftedBasepoint A k U
  let e := firstRelativeEquiv a o hc
  obtain ⟨r, hr⟩ := e.surjective (Multiplicative.ofAdd x)
  obtain ⟨g, rfl⟩ := Quotient.exists_rep r
  let D := relativeDisk g
  have hx : (relativeHomologyFunctor ℤ ℤ ((k + 3 : ℕ) : ℤ)).map D (o 1) = x :=
    congrArg Multiplicative.toAdd hr
  let d := PathConnectedSpace.somePath a (D.restrict (prismPole (k + 2)))
  let d₀ := PathConnectedSpace.somePath a (T.restrict a)
  rw [← hx, ← ModuleCat.comp_apply, ← Functor.map_comp,
    relativeEvaluation_disk F k o hc b (D ≫ T) (d₀.trans (d.map T.restrict.hom.continuous)),
    relativeEvaluation_disk F k o hc b D d]
  have hT : F.map.comp T.restrict.hom = F.map := by
    ext x : 1
    exact congrArg (fun z' : stageSet A (k + 3) => f.map z')
      (Subtype.ext (congrFun (U.deckEquiv (label q)).property x.val.val))
  have h := projectedBoundaryValue_translate F T hT d₀ b D d
  exact congrArg Additive.ofMul (h.trans (congrArg (fun g : MulAut (HigherPi (k + 2) Y y) =>
    g (projectedBoundaryValue F b D d))
    (deckLoop_action A k U label f ρ hρ q d₀ ((DFunLike.congr_fun hT a).trans F.point)).symm))

private theorem evaluationCharacteristic [SimplyConnectedSpace (ObstructionLayer A k U).sub]
    (o : DiskOrientation.{u} k) (e : referenceDiskPair.{u} (k + 3) ≅ prismPair.{u} (k + 2))
    (hc : ∀ i < k + 3, RelativeDiskCondition i (ObstructionLayer A k U).subspace)
    (b : BoundaryChart.{u} (k + 2)) (L : referenceDiskPair.{u} (k + 3) ⟶ ObstructionLayer A k U)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{u} (k + 3)) ((k + 3 : ℕ) : ℤ))
    (d : Path (liftedBasepoint A k U) ((e.inv ≫ L).restrict (prismPole (k + 2)))) :
    let H := relativeHomologyFunctor ℤ ℤ ((k + 3 : ℕ) : ℤ)
    let O := o.trans (H.mapIso e).toLinearEquiv
    relativeEvaluation (liftedMap A k U f) k O hc (H.map L ω) =
      (o.symm ω) • Additive.ofMul (projectedBoundaryValue (liftedMap A k U f) b (e.inv ≫ L) d) := by
  intro H O
  let r := o.symm ω
  have hw : ω = o r := (o.apply_symm_apply ω).symm
  let E := relativeEvaluation (liftedMap A k U f) k O hc
  let L' := (E.comp (H.map L).hom).comp o.toLinearMap
  have hL : H.map (e.inv ≫ L) (O 1) = H.map L (o 1) := by
    change H.map (e.inv ≫ L) (H.map e.hom (o 1)) = _
    rw [Functor.map_comp, ModuleCat.comp_apply]
    exact congrArg (H.map L) ((H.mapIso e).hom_inv_id_apply _)
  have h := relativeEvaluation_disk (liftedMap A k U f) k O hc b (e.inv ≫ L) d
  rw [hL] at h
  calc
    _ = L' r := congrArg (fun x => E (H.map L x)) hw
    _ = r • L' 1 := by
      simpa only [Int.zsmul_eq_mul, mul_one] using L'.map_smul r (1 : ℤ)
    _ = _ := congrArg (fun z : Additive (HigherPi (k + 2) Y y) => r • z) h

end Assemble


section AbsoluteSphere

open RelativeDiskHomotopySpec (prismPair)
open RelativeHurewiczSpec (cubePair)
open P202Specs.GoodPairQuotient (quotientSpace quotientPair quotientPairMap quotientProjection)
open P202Specs.SingularChains (homology homologyFunctor)
open P202.Homology.CellularDegrees
open P202.Homology.CellularDegrees.ConnectingBridge
open private referenceCubeIso prismCubeIso quotientPairFunctor quotientPairMap_natural
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeHurewicz

private theorem exists_sphere (m : ℕ) (hm : 0 < m) : Nonempty (Sphere m) := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨x, hx⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  exact ⟨⟨x, hx⟩⟩

private theorem cubeQuotientHomology_isIso (m : ℕ) (hm : 0 < m) :
    IsIso ((relativeHomologyFunctor ℤ ℤ (m : ℤ)).map (quotientPairMap (cubePair.{u} m))) := by
  let H := relativeHomologyFunctor ℤ ℤ (m : ℤ)
  let e := referenceCubeIso.{u} m
  obtain ⟨b⟩ := exists_sphere m hm
  let b₀ : (referenceDiskPair.{u} m).sub := ⟨ULift.up (boundaryInclusion m b), by
    change ‖b.val‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using b.property⟩
  let R₁ := P202.Homology.CellularDegrees.AttachingCalculation.diskQuotientRelativeIso ℤ ℤ m b₀
  let eQ : quotientPair (referenceDiskPair.{u} m) ≅ quotientPair (cubePair.{u} m) :=
    quotientPairFunctor.mapIso e
  let J : relativeHomology ℤ ℤ (quotientPair (referenceDiskPair.{u} m)) (m : ℤ) ≅
      relativeHomology ℤ ℤ (quotientPair (cubePair.{u} m)) (m : ℤ) := H.mapIso eQ
  have h : (H.mapIso e).hom ≫ H.map (quotientPairMap (cubePair.{u} m)) = R₁.hom ≫ J.hom :=
    (H.map_comp e.hom (quotientPairMap (cubePair.{u} m))).symm.trans
      ((congrArg H.map (quotientPairMap_natural e.hom)).trans
        (H.map_comp (quotientPairMap (referenceDiskPair.{u} m)) eQ.hom))
  letI : IsIso ((H.mapIso e).hom ≫ H.map (quotientPairMap (cubePair.{u} m))) :=
    h.symm ▸ (R₁ ≪≫ J).isIso_hom
  exact IsIso.of_isIso_comp_left (H.mapIso e).hom _

private def cubeSphereHomologyIso (m : ℕ) (hm : 0 < m) :
    homology ℤ ℤ (quotientSpace (cubePair.{u} m)) (m : ℤ) ≅
      relativeHomology ℤ ℤ (quotientPair (cubePair.{u} m)) (m : ℤ) := by
  let Q := quotientPair (cubePair.{u} m)
  letI : Nonempty Q.sub :=
    ⟨⟨quotientProjection _ (ULift.up fun _ => 1), ULift.up (fun _ => 1),
      ⟨⟨0, hm⟩, Or.inr rfl⟩, rfl⟩⟩
  letI : Subsingleton Q.sub := by
    constructor
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    exact Subtype.ext (Quotient.sound (Or.inr ⟨ha, hb⟩))
  exact singletonSubspaceProjectionIso ℤ ℤ Q m hm

theorem exists_cubicalSphereOrientation (m : ℕ) (hm : 0 < m) :
    Nonempty (SphereOrientation.{u} m) := by
  let H := relativeHomologyFunctor ℤ ℤ (m : ℤ)
  letI := cubeQuotientHomology_isIso.{u} m hm
  obtain ⟨o⟩ := (P202.Homology.DiskBridge.referenceDiskHomology ℤ ℤ m m).1 rfl
  exact ⟨o.symm.trans (((H.mapIso (referenceCubeIso.{u} m)).toLinearEquiv).trans
    ((asIso (H.map (quotientPairMap (cubePair.{u} m)))).toLinearEquiv.trans
      (cubeSphereHomologyIso.{u} m hm).symm.toLinearEquiv))⟩

private def sphereMapHomotopy {m : ℕ} {X : TopCat.{u}} {x y : X} {d : Path x y}
    {g : CubeMap m x} {h : CubeMap m y} (K : MovingCubeHomotopy d g h) :
    TopCat.Homotopy (sphereMap g) (sphereMap h) := by
  let C := cubePair.{u} m
  let f : I × quotientSpace C → X := fun p =>
    Quotient.lift (fun z : C.space => K.toHomotopy (p.1, z.down)) (by
      intro a b h
      change a = b ∨ (a.down ∈ CubeBoundary m ∧ b.down ∈ CubeBoundary m) at h
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · exact (K.boundary p.1 _ ha).trans (K.boundary p.1 _ hb).symm) p.2
  have hq : Topology.IsQuotientMap (quotientProjection C) :=
    isQuotientMap_quotient_mk'
  exact {
    toFun := f
    continuous_toFun := hq.continuous_lift_prod_right
      (K.toHomotopy.continuous.comp
        (continuous_fst.prodMk (Homeomorph.ulift.continuous.comp continuous_snd)))
    map_zero_left := fun z => Quotient.inductionOn z (fun w => K.toHomotopy.apply_zero w.down)
    map_one_left := fun z => Quotient.inductionOn z (fun w => K.toHomotopy.apply_one w.down) }

variable {P : Pair.{u}} {a : P.sub} {Y : TopCat.{v}} {y : Y}

/-- The evaluation kills the relative image of a spherical class in the
ambient space. Transport the sphere to the chosen lower-stage basepoint
before treating its cube as a relative disk with constant boundary. -/
private theorem relativeEvaluation_sphere [SimplyConnectedSpace P.sub] [PathConnectedSpace P.space]
    (F : BasedMap a y) (k : ℕ) (o : RelativeHurewiczSpec.DiskOrientation.{u} (k + 1))
    (hc : ∀ i < k + 3, RelativeDiskCondition i P.subspace)
    (b : BoundaryChart.{u} (k + 2))
    {x : P.space} (g : CubeMap (k + 3) x)
    (t : homology ℤ ℤ (quotientSpace (cubePair.{u} (k + 3))) ((k + 3 : ℕ) : ℤ)) :
    relativeEvaluation F k o hc (homologyMap (projection (ordinaryFunctor ℤ ℤ) P)
      ((k + 3 : ℕ) : ℤ) ((homologyFunctor ℤ ℤ ((k + 3 : ℕ) : ℤ)).map (sphereMap g) t)) = 0 := by
  let m := k + 3
  let d := PathConnectedSpace.somePath x a.val
  let g' := CubeCollar.cube d g
  let C := cubePair.{u} m
  let S := quotientPair C
  let H := homologyFunctor ℤ ℤ (m : ℤ)
  let R := relativeHomologyFunctor ℤ ℤ (m : ℤ)
  let e := prismCubeIso.{u} (k + 2)
  let j := sphereMap g'
  have h_j : ∀ z ∈ S.subspace, j z = a.val := by
    rintro z ⟨u, hu, rfl⟩
    exact GenLoop.boundary g' u.down hu
  let J : S ⟶ P := ⟨j, fun z hz => (h_j z hz).symm ▸ a.property⟩
  let D := e.hom ≫ quotientPairMap C ≫ J
  let sI := cubeSphereHomologyIso.{u} m (by dsimp [m]; omega)
  haveI := cubeQuotientHomology_isIso.{u} m (by dsimp [m]; omega)
  let qI := R.mapIso e ≪≫ asIso (R.map (quotientPairMap C))
  obtain ⟨r, hr⟩ := qI.toLinearEquiv.surjective (sI.hom t)
  let l := PathConnectedSpace.somePath a (D.restrict (prismPole (k + 2)))
  have hconst (z : (prismPair.{u} (k + 2)).sub) :
      D.restrict z = D.restrict (prismPole (k + 2)) := by
    apply Subtype.ext
    let f₀ := e.hom ≫ quotientPairMap C
    have he (w : (prismPair.{u} (k + 2)).sub) : D.map w.val = a.val :=
      h_j (f₀.map w.val) (f₀.mapsTo w.property)
    exact (he z).trans (he _).symm
  have hproj : homologyMap (projection (ordinaryFunctor ℤ ℤ) P) (m : ℤ) (H.map j t) =
      R.map D r := by
    have h' := congrArg (fun f => homologyMap f (m : ℤ))
      (P202Specs.RelativeSingularChains.projection_map (ordinaryFunctor ℤ ℤ) J)
    dsimp only [D]
    rw [Functor.map_comp, Functor.map_comp]
    change _ = R.map J (qI.hom r)
    rw [show qI.hom r = sI.hom t from hr]
    exact (ConcreteCategory.congr_hom
      ((homologyMap_comp _ _ _).symm.trans (h'.trans (homologyMap_comp _ _ _))) t).symm
  have hmove : H.map (sphereMap g) = H.map j :=
    (P202.PrismHomotopy.homology ℤ ℤ (sphereMapHomotopy (CubeCollar.lift d g)) (m : ℤ)).1
  have hz : relativeEvaluation F k o hc (R.map D (o 1)) = 0 := by
    rw [relativeEvaluation_disk F k o hc b D l,
      projectedBoundaryValue_constant F b D l hconst]
    rfl
  change relativeEvaluation F k o hc
    (homologyMap (projection (ordinaryFunctor ℤ ℤ) P) (m : ℤ) (H.map (sphereMap g) t)) = _
  rw [hmove, hproj]
  let a₀ := o.symm r
  let V := ((relativeEvaluation F k o hc).comp (R.map D).hom).comp o.toLinearMap
  calc
    _ = V a₀ :=
      congrArg (fun x => relativeEvaluation F k o hc (R.map D x)) (o.apply_symm_apply r).symm
    _ = a₀ • V 1 := by
      simpa only [Int.zsmul_eq_mul, mul_one] using V.map_smul a₀ (1 : ℤ)
    _ = 0 := by change a₀ • relativeEvaluation F k o hc (R.map D (o 1)) = 0; rw [hz, smul_zero]

end AbsoluteSphere

section Connecting

open RelativeDiskHomotopySpec (prismPair)
open RelativeHurewicz (referencePrismIso)
open P202Specs.CellularChains (pairConnecting)
open P202Specs.SingularChains (homologyFunctor)
open P202.Homology (pairConnecting_natural)

variable {P Q : Pair.{u}} {a : P.sub} {Y : TopCat.{v}} {y : Y}

private theorem relativeEvaluation_connecting [SimplyConnectedSpace P.sub]
    [PathConnectedSpace P.space]
    (F : BasedMap a y) (k : ℕ) (o : RelativeHurewiczSpec.DiskOrientation.{u} (k + 1))
    (hc : ∀ i < k + 3, RelativeDiskCondition i P.subspace)
    (b : BoundaryChart.{u} (k + 2))
    (L : referenceDiskPair.{u} (k + 4) ⟶ Q) (i : Q.sub ⟶ P.space)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{u} (k + 4)) ((k + 4 : ℕ) : ℤ)) :
    relativeEvaluation F k o hc
      (homologyMap ((ordinaryFunctor ℤ ℤ).map i ≫ projection (ordinaryFunctor ℤ ℤ) P)
        ((k + 3 : ℕ) : ℤ) (pairConnecting ℤ ℤ Q (k + 3)
          ((relativeHomologyFunctor ℤ ℤ ((k + 4 : ℕ) : ℤ)).map L ω))) = 0 := by
  let m := k + 3
  let H := homologyFunctor ℤ ℤ (m : ℤ)
  let R := relativeHomologyFunctor ℤ ℤ ((m + 1 : ℕ) : ℤ)
  let e := referencePrismIso.{u} (k + 3)
  obtain ⟨s⟩ := exists_cubicalSphereOrientation m (by dsimp [m]; omega)
  obtain ⟨b'⟩ := exists_boundaryChart m
  obtain ⟨o', ho'⟩ := referenceBoundaryGenerator (k + 1) s b' e
  let f₀ := e.inv.restrict ≫ L.restrict ≫ i
  let g := cubeMap (PointedMap.mk f₀.hom rfl) b'.cube
  have hmap : sphereMap g = sphereMap b'.cube ≫ f₀ := by
    apply TopCat.ext
    intro x
    exact Quotient.inductionOn x (fun _ => rfl)
  have hconn : pairConnecting ℤ ℤ (referenceDiskPair.{u} (m + 1)) m ≫ H.map L.restrict =
      R.map L ≫ pairConnecting ℤ ℤ Q m :=
    pairConnecting_natural ℤ ℤ L m
  have hω : (H.map (L.restrict ≫ i))
      (pairConnecting ℤ ℤ (referenceDiskPair.{u} (m + 1)) m (o' 1)) =
      H.map (sphereMap g) (s 1) := by
    have hcomp : sphereMap g = (sphereMap b'.cube ≫ e.inv.restrict) ≫ L.restrict ≫ i :=
      hmap.trans ((Category.assoc _ _ _).symm)
    have hcomp' := congrArg (fun f => H.map f (s 1)) hcomp
    have he := congrArg (fun f => f (s 1))
      (H.map_comp (sphereMap b'.cube ≫ e.inv.restrict) (L.restrict ≫ i))
    exact (congrArg (H.map (L.restrict ≫ i)) ho'.symm).trans (he.symm.trans hcomp'.symm)
  let π := homologyMap (projection (ordinaryFunctor ℤ ℤ) P) (m : ℤ)
  let D := homologyMap ((ordinaryFunctor ℤ ℤ).map i ≫ projection (ordinaryFunctor ℤ ℤ) P) (m : ℤ)
  let C := pairConnecting ℤ ℤ (referenceDiskPair.{u} (m + 1)) m
  let V := (((relativeEvaluation F k o hc).comp D.hom).comp
    ((R.map L ≫ pairConnecting ℤ ℤ Q m).hom)).comp o'.toLinearMap
  have hz : V 1 = 0 := by
    have hD : D = H.map i ≫ π := homologyMap_comp _ _ _
    have hC : (R.map L ≫ pairConnecting ℤ ℤ Q m) ≫ D =
        C ≫ H.map (L.restrict ≫ i) ≫ π := by
      calc
        _ = (C ≫ H.map L.restrict) ≫ (H.map i ≫ π) := congrArg₂ (· ≫ ·) hconn.symm hD
        _ = C ≫ (H.map L.restrict ≫ H.map i) ≫ π :=
          (Category.assoc C (H.map L.restrict) (H.map i ≫ π)).trans
            (congrArg (fun x => C ≫ x) (Category.assoc (H.map L.restrict) (H.map i) π).symm)
        _ = _ := congrArg (fun x => C ≫ x ≫ π) (H.map_comp L.restrict i).symm
    have hv := ConcreteCategory.congr_hom hC (o' 1)
    change D ((R.map L ≫ pairConnecting ℤ ℤ Q m) (o' 1)) =
      π (H.map (L.restrict ≫ i) (C (o' 1))) at hv
    exact (congrArg (relativeEvaluation F k o hc) (hv.trans (congrArg π hω))).trans
      (relativeEvaluation_sphere F k o hc b g (s 1))
  change relativeEvaluation F k o hc (D ((R.map L ≫ pairConnecting ℤ ℤ Q m) ω)) = 0
  calc
    _ = V (o'.symm ω) := congrArg
      (fun x => relativeEvaluation F k o hc (D ((R.map L ≫ pairConnecting ℤ ℤ Q m) x)))
      (o'.apply_symm_apply ω).symm
    _ = (o'.symm ω) • V 1 := by
      simpa only [Int.zsmul_eq_mul, mul_one] using V.map_smul (o'.symm ω) (1 : ℤ)
    _ = _ := by rw [hz, smul_zero]

end Connecting

section Construct

open RelativeDiskHomotopySpec (prismPair)
open RelativeHurewicz (referencePrismIso)
open RelativeHurewiczSpec (H)
open P202Specs.ChainLES (DegreewiseShortExact connecting)
open P202Specs.CellularChains (pairConnecting pairConnecting_eq)

variable {Z : TopCat.{u}} [CWStructure Z] (A : Subcomplex Z) (k : ℕ)
variable {z : stageSet A (k + 3)} (U : BasedUniversalCover Z z.val)
variable {G : Type w} [Group G] (label : G ≃* Pi1 Z z.val)
variable {Y : TopCat.{v}} {y : Y} (f : BasedMap z y)

private theorem exists_geometricEvaluation
    (stageConn : relativeObstructionStageConnectivity.{u,u})
    (layerCompare : relativeStageLayerComparison.{u,u,w})
    (ρ : G →* MulAut (HigherPi (k + 2) Y y)) (hρ : IsCoefficientAction A k label f ρ)
    (b : BoundaryChart.{u} (k + 2)) (d : referenceDiskPair.{u} (k + 3) ≅ prismPair.{u} (k + 2))
    (o : DiskOrientation.{u} k) :
    ∃ φ : CCell A k U label (k + 3) →ₗ[ℤ[G]] Coefficients ρ,
      IsGeometricCochain A k U label f ρ b d o φ ∧
        ∀ x, φ (cellularBoundary U.projection.map (deckLabels A k U label) A (k + 3) x) = 0 := by
  let P := ObstructionLayer A k U
  let F := liftedMap A k U f
  let a := deckLabels A k U label
  let m := k + 3
  have h₂ : 2 ≤ m := by dsimp [m]; omega
  letI : SimplyConnectedSpace P.sub := lowerStageSimplyConnected A k U stageConn
  let hc := stageCompression A k U stageConn
  obtain ⟨_, _, e, _, hdeck, hchar, shortExact, hdiff⟩ :=
    layerCompare U.projection.map a (relabelledRegular A k U label) A
  let T := relativeHomologyFunctor ℤ ℤ (m : ℤ)
  let O := o.trans (T.mapIso d).toLinearEquiv
  let E := relativeEvaluation F k O hc
  let V := (coefficientRepresentation ρ).asModuleEquiv
  let φ₀ : CCell A k U label m →+ Coefficients ρ :=
    { toFun := fun x => V.symm (E ((e m h₂).hom x))
      map_zero' :=
        (congrArg (fun x => V.symm (E x)) (e m h₂).hom.hom.map_zero).trans
          ((congrArg V.symm E.map_zero).trans V.symm.map_zero)
      map_add' := fun x y =>
        (congrArg (fun x => V.symm (E x)) ((e m h₂).hom.hom.map_add x y)).trans
          ((congrArg V.symm (E.map_add ((e m h₂).hom x) ((e m h₂).hom y))).trans
            (V.symm.map_add _ _)) }
  have heq (q : G) (x : CCell A k U label m) :
      φ₀ (MonoidAlgebra.of ℤ G q • x) = MonoidAlgebra.of ℤ G q • φ₀ x := by
    apply V.injective
    change V (V.symm (E ((e m h₂).hom (MonoidAlgebra.of ℤ G q • x)))) =
      V (MonoidAlgebra.of ℤ G q • φ₀ x)
    rw [V.apply_symm_apply]
    rw [hdeck]
    refine (relativeEvaluation_deck A k U label f ρ hρ O hc b q ((e m h₂).hom x)).trans ?_
    symm
    change V (MonoidAlgebra.single q (1 : ℤ) • φ₀ x) = _
    rw [Representation.single_smul, one_smul]
    rfl
  let φ : CCell A k U label m →ₗ[ℤ[G]] Coefficients ρ :=
    { toAddHom := φ₀, map_smul' := groupRing_smul φ₀ heq }
  refine ⟨φ, ?_, ?_⟩
  · intro c L hL ω x hclass D p
    apply V.injective
    change V (V.symm (E ((e m h₂).hom x))) = _
    rw [V.apply_symm_apply]
    rw [hchar m h₂ c L hL ω x hclass]
    rw [evaluationCharacteristic A k U f o d hc b _ ω p, projectedBoundaryValue_formula]
    rfl
  · let δ := cellularBoundary U.projection.map a A m
    have hreg := relabelledRegular A k U label
    have hL := CoverHomology.cellularLayers U.projection.map a hreg A (m + 1)
    obtain ⟨L, hLproj⟩ := hL.2.1
    obtain ⟨o'⟩ := (P202.Homology.DiskBridge.referenceDiskHomology ℤ ℤ (m + 1) (m + 1)).1 rfl
    obtain ⟨B, hB⟩ := hL.1 o'.symm L hLproj
    have hzero : φ.comp δ.hom = 0 := by
      apply B.ext
      intro c
      apply V.injective
      change V (V.symm (E ((e m h₂).hom (δ (B c))))) = V 0
      rw [V.apply_symm_apply, map_zero]
      let Q := stageLayerPair U.projection.map A (m + 1)
      let i := lowerStageToPrevious U.projection.map A m
      let L' := diskToStageLayer U.projection.map A (m + 1) c.val (L c) (hLproj c)
      have hz := ConcreteCategory.congr_hom (hdiff m h₂) (B c)
      change (e m h₂).hom (δ (B c)) =
        homologyMap ((ordinaryFunctor ℤ ℤ).map i ≫ projection (ordinaryFunctor ℤ ℤ) P) (m : ℤ)
          (connecting (shortExact m) ((m + 1 : ℕ) : ℤ) (m : ℤ) (by simp)
            ((e (m + 1) (Nat.le_succ_of_le h₂)).hom (B c))) at hz
      have hclass := hchar (m + 1) (Nat.le_succ_of_le h₂) c.val (L c) (hLproj c)
        (o'.symm 1) (B c) (hB c)
      rw [hz, hclass, ← pairConnecting_eq ℤ ℤ Q m (shortExact m)]
      letI : SimplyConnectedSpace P.space :=
        (stageConn U.projection.map U.regular.1 U.simplyConnected A (k + 3) (by omega)).1
      exact relativeEvaluation_connecting F k O hc b L' i (o'.symm 1)
    exact fun x => LinearMap.congr_fun hzero x

theorem obstructionCochain : CellularObstructionCocycleSpec.obstructionCochain.{u,v,w} := by
  intro Z _ A k _ z U G _ label Y _ _ y f s
  have stageConn : relativeObstructionStageConnectivity.{u,u} :=
    RelativeObstructionStages.relativeObstructionStageConnectivity
  have layerCompare : relativeStageLayerComparison.{u,u,w} :=
    RelativeObstructionStages.relativeStageLayerComparison
  let ρ := coefficientAction A k U label f stageConn
  have hρ := coefficientAction_spec A k U label f stageConn
  obtain ⟨b⟩ := exists_boundaryChart (k + 2)
  let d := referencePrismIso.{u} (k + 2)
  obtain ⟨o, ho⟩ := referenceBoundaryGenerator k s b d
  obtain ⟨φ, hφ, _⟩ := exists_geometricEvaluation A k U label f stageConn layerCompare ρ hρ b d o
  exact ⟨ρ, hρ, b, d, o, φ, ho, hφ⟩

theorem obstructionCochain_cocycle :
    CellularObstructionCocycleSpec.obstructionCochain_cocycle.{u,v,w} := by
  intro Z _ A k _ z U G _ label Y _ _ y f ρ hρ s b e o φ _ hφ
  have stageConn : relativeObstructionStageConnectivity.{u,u} :=
    RelativeObstructionStages.relativeObstructionStageConnectivity
  have layerCompare : relativeStageLayerComparison.{u,u,w} :=
    RelativeObstructionStages.relativeStageLayerComparison
  obtain ⟨ψ, hψ, hz⟩ := exists_geometricEvaluation A k U label f stageConn layerCompare ρ hρ b e o
  let p := U.projection.map
  let a := deckLabels A k U label
  letI := lowerStageSimplyConnected A k U stageConn
  have layers := CoverHomology.cellularLayers p a (relabelledRegular A k U label) A (k + 3)
  obtain ⟨L, hL⟩ := layers.2.1
  obtain ⟨B, hB⟩ := layers.1 o L hL
  have he : φ = ψ := by
    apply B.ext
    intro c
    let D := e.inv ≫ diskToStageLayer p A (k + 3) c.val (L c) (hL c)
    let d := PathConnectedSpace.somePath (liftedBasepoint A k U) (D.restrict (prismPole (k + 2)))
    exact (hφ c.val (L c) (hL c) (o 1) (B c) (hB c) d).trans
      (hψ c.val (L c) (hL c) (o 1) (B c) (hB c) d).symm
  rw [he]
  exact hz

end Construct

end KTheoryFoundations.Plus
