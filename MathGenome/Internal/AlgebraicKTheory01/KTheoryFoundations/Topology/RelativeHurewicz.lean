import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeHurewicz
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeDiskHomotopy
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisectedDiskHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeSimplexBoundary
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SimplicialComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.WhiteheadDiskReplacement

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped unitInterval Topology Simplicial

universe u
namespace KTheoryFoundations.RelativeHurewicz

open RelativeHurewiczSpec TopologyModelSpec
open P202.Cellular
open P202Specs.RelativeSingularChains P202Specs.GoodPairQuotient
open P202Specs.CellularChains (referenceDiskPair)


/-- The prism is the standard disk, with its sides and both ends forming its boundary. -/
def referencePrismIso (k : ℕ) :
    referenceDiskPair.{u} (k + 1) ≅ prismPair.{u} k := by
  let e := (P202.Topology.DiskCylinder.cube (k + 1)).trans
    (P202.Topology.DiskCylinder.cubeSucc k)
  let e' : (referenceDiskPair.{u} (k + 1)).space ≃ₜ (prismPair.{u} k).space :=
    Homeomorph.ulift.trans (e.trans Homeomorph.ulift.symm)
  apply P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ e'
  intro z
  change ‖z.down.val‖ = 1 ↔ (e z.down).1 ∈ Cube.boundary (Fin k) ∨
      (e z.down).2 = 0 ∨ (e z.down).2 = 1
  exact (P202.Topology.DiskCylinder.cube_boundary _ _).symm.trans
    (P202.Topology.DiskCylinder.cubeSucc_boundary k _)

/-- The reference prism admits a generator of its top relative singular homology. -/
def prismOrientation (n : ℕ) : DiskOrientation.{u} n :=
  (Classical.choice (P202.Homology.DiskBridge.referenceDiskHomology ℤ ℤ
    (n + 2) (n + 2) |>.1 rfl)).symm.trans
    (((relativeIntegralHomology ((n + 2 : ℕ) : ℤ)).mapIso (referencePrismIso (n + 1))).toLinearEquiv)

private def quotientMapOf (P Q : SpacePair.{u}) (f : P ⟶ Q) :
    quotientSpace P ⟶ quotientSpace Q :=
  TopCat.ofHom ⟨Quotient.lift (fun x ↦ quotientProjection Q (f.map x)) (by
    intro x y h
    rcases h with h | ⟨hx, hy⟩
    · rw [h]
    · exact Quotient.sound (Or.inr ⟨f.mapsTo hx, f.mapsTo hy⟩)),
    continuous_quot_lift _ ((quotientProjection Q).hom.continuous.comp f.map.hom.continuous)⟩

private def quotientPairFunctor : SpacePair.{u} ⥤ SpacePair.{u} where
  obj := quotientPair
  map f := ⟨quotientMapOf _ _ f, by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f.map x, f.mapsTo hx, rfl⟩⟩
  map_id P := by
    apply PairMap.ext
    ext z
    refine Quotient.inductionOn z ?_
    intro x
    rfl
  map_comp f g := by
    apply PairMap.ext
    ext z
    refine Quotient.inductionOn z ?_
    intro x
    rfl

private theorem quotientPairMap_natural {P Q : SpacePair.{u}} (f : P ⟶ Q) :
    quotientPairMap P ≫ quotientPairFunctor.map f = f ≫ quotientPairMap Q := by
  apply PairMap.ext
  ext x
  rfl

private def referenceCubeIso (k : ℕ) : referenceDiskPair.{u} k ≅ cubePair.{u} k := by
  let e := P202.Topology.DiskCylinder.cube k
  let e' : (referenceDiskPair.{u} k).space ≃ₜ (cubePair.{u} k).space :=
    Homeomorph.ulift.trans (e.trans Homeomorph.ulift.symm)
  exact P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ e'
    (fun z ↦ (P202.Topology.DiskCylinder.cube_boundary k z.down).symm)

private def referenceDiskBasepoint : Sphere 2 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

private def ambientFunctor : SpacePair.{u} ⥤ TopCat.{u} where
  obj P := P.space
  map f := f.map

/-- The cubical sphere is homeomorphic to the geometric sphere. -/
def cubicalSphereHomeomorph :
    sphereTwo.{u} ≃ₜ ULift.{u} (Sphere 3) :=
  (TopCat.homeoOfIso ((quotientPairFunctor ⋙ ambientFunctor).mapIso (referenceCubeIso 2))).symm.trans
    (P202.Homology.CellularDegrees.Geometry.referenceDiskQuotientSphereHomeomorph 2
      referenceDiskBasepoint)

private def prismCubeIso (n : ℕ) : prismPair.{u} n ≅ cubePair.{u} (n + 1) := by
  let e := P202.Topology.DiskCylinder.cubeSucc n
  let e' : (prismPair.{u} n).space ≃ₜ (cubePair.{u} (n + 1)).space :=
    Homeomorph.ulift.trans (e.symm.trans Homeomorph.ulift.symm)
  apply P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ e'
  intro p
  have h := (P202.Topology.DiskCylinder.cubeSucc_boundary n (e.symm p.down)).symm
  change (e (e.symm p.down)).1 ∈ Cube.boundary (Fin n) ∨
    (e (e.symm p.down)).2 = 0 ∨ (e (e.symm p.down)).2 = 1 ↔
      e.symm p.down ∈ Cube.boundary (Fin (n + 1)) at h
  rw [e.apply_symm_apply] at h
  exact h

open P202.Homology.CellularDegrees in
private theorem cubeQuotientMap_isIso :
    IsIso ((relativeIntegralHomology 2).map (quotientPairMap (cubePair.{u} 2))) := by
  let F := relativeIntegralHomology.{u} 2
  let E := referenceCubeIso.{u} 2
  haveI : IsIso (F.map (quotientPairMap (referenceDiskPair.{u} 2))) := by
    let D : Data.{u} := Geometry.referenceDiskGoodPairData 2 referenceDiskBasepoint
    exact CoefficientAction.goodPairQuotient_relative ℤ ℤ D 2
  let T := F.mapIso (quotientPairFunctor.mapIso E)
  let Q := asIso (F.map (quotientPairMap (referenceDiskPair.{u} 2)))
  let q : referenceDiskPair.{u} 2 ⟶ quotientPair (referenceDiskPair.{u} 2) :=
    quotientPairMap _
  let q' : cubePair.{u} 2 ⟶ quotientPair (cubePair.{u} 2) := quotientPairMap _
  have h₁ : F.map E.hom ≫ F.map q' = F.map (E.hom ≫ q') :=
    (F.map_comp E.hom q').symm
  have h₂ : F.map (E.hom ≫ q') = F.map (q ≫ quotientPairFunctor.map E.hom) :=
    congrArg (fun g : referenceDiskPair.{u} 2 ⟶ quotientPair (cubePair.{u} 2) ↦ F.map g)
      (quotientPairMap_natural E.hom).symm
  have h₃ : F.map (q ≫ quotientPairFunctor.map E.hom) = (Q ≪≫ T).hom :=
    F.map_comp q (quotientPairFunctor.map E.hom)
  have h : F.map E.hom ≫ F.map (quotientPairMap (cubePair.{u} 2)) = (Q ≪≫ T).hom :=
    h₁.trans (h₂.trans h₃)
  haveI : IsIso (F.map E.hom ≫ F.map (quotientPairMap (cubePair.{u} 2))) :=
    h.symm ▸ (Q ≪≫ T).isIso_hom
  exact IsIso.of_isIso_comp_left (F.map E.hom) _

private def sphereProjectionIso :
    absoluteH sphereTwo.{u} 2 ≅ H (quotientPair (cubePair.{u} 2)) 2 := by
  let P := quotientPair (cubePair.{u} 2)
  haveI : Nonempty P.sub :=
    ⟨⟨sphereBasepoint, ULift.up (fun _ ↦ 0), ⟨0, Or.inl rfl⟩, rfl⟩⟩
  haveI : Subsingleton P.sub := by
    constructor
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    apply Subtype.ext
    exact Quotient.sound (Or.inr ⟨ha, hb⟩)
  exact P202.Homology.CellularDegrees.ConnectingBridge.singletonSubspaceProjectionIso ℤ ℤ P 2
    (by decide)

/-- The orientation induced on the degree-two sphere by the quotient
of the oriented reference prism. -/
def sphereOrientationOfPrism (o : DiskOrientation.{u} 0) : SphereOrientation.{u} := by
  haveI := cubeQuotientMap_isIso.{u}
  exact o.trans (((relativeIntegralHomology 2).mapIso (prismCubeIso 1)).toLinearEquiv.trans
    ((asIso ((relativeIntegralHomology 2).map (quotientPairMap (cubePair 2)))).toLinearEquiv.trans
      sphereProjectionIso.symm.toLinearEquiv))

@[simp]
theorem sphereRepresentative_basepoint {X : TopCat.{u}} {x : X}
    (g : ↥(GenLoop (Fin 2) X x)) : sphereRepresentative g sphereBasepoint = x := by
  change g (fun _ ↦ 0) = x
  exact GenLoop.boundary g _ ⟨0, Or.inl rfl⟩

/-- A natural formula on cubical representatives implies the required
naturality on homotopy groups by quotient induction. -/
theorem sphereFormula_naturality {X Y : TopCat.{u}} {x : X} {y : Y}
    (f : BasedMap x y) (g : ↥(GenLoop (Fin 2) X x)) :
    sphereRepresentative (P202Specs.Topology.cubeMap f g) =
      sphereRepresentative g ≫ TopCat.ofHom f.map := by
  apply TopCat.hom_ext
  ext z
  refine Quotient.inductionOn z ?_
  intro z
  rfl

private def sphereRepresentativeHomotopy {X : TopCat.{u}} {x y : X}
    {g : ↥(GenLoop (Fin 2) X x)} {g' : ↥(GenLoop (Fin 2) X y)}
    (h : g.val.Homotopy g'.val)
    (hb : ∀ t a b, a ∈ Cube.boundary (Fin 2) → b ∈ Cube.boundary (Fin 2) →
      h (t, a) = h (t, b)) :
    TopCat.Homotopy (sphereRepresentative g) (sphereRepresentative g') := by
  let c (p : I × sphereTwo.{u}) : X :=
    Quotient.liftOn p.2 (fun z : (cubePair.{u} 2).space ↦ h (p.1, z.down)) (by
      intro a b hab
      change a = b ∨ (a.down ∈ Cube.boundary (Fin 2) ∧ b.down ∈ Cube.boundary (Fin 2)) at hab
      rcases hab with rfl | ⟨ha, hb'⟩
      · rfl
      · exact hb _ _ _ ha hb')
  have hc : Continuous c :=
    isQuotientMap_quotient_mk'.continuous_lift_prod_right
      (h.continuous.comp (continuous_fst.prodMk
        (Homeomorph.ulift.continuous.comp continuous_snd)))
  refine ⟨⟨c, hc⟩, ?_, ?_⟩
  · intro z
    refine Quotient.inductionOn z ?_
    intro w
    exact h.apply_zero w.down
  · intro z
    refine Quotient.inductionOn z ?_
    intro w
    exact h.apply_one w.down

/-- The absolute degree-two formula also descends to the actual homotopy
group on any pointed space. -/
def absoluteClassMap {X : TopCat.{u}} (x : X) (o : SphereOrientation.{u}) :
    PiSucc 1 x → absoluteH X 2 :=
  Quotient.lift (fun g : ↥(GenLoop (Fin 2) X x) ↦
    (integralHomology 2).map (sphereRepresentative g) (o 1)) (by
    rintro g g' ⟨h⟩
    let J := sphereRepresentativeHomotopy h.toHomotopy
      (fun t a b ha hb ↦ (h.eq_fst t ha).trans
        ((GenLoop.boundary g _ ha).trans ((GenLoop.boundary g _ hb).symm.trans
          (h.eq_fst t hb).symm)))
    exact ConcreteCategory.congr_hom ((P202.PrismHomotopy.homology ℤ ℤ J 2).1) (o 1))

theorem absoluteClassMap_naturality {X Y : TopCat.{u}} {x : X} {y : Y}
    (o : SphereOrientation.{u}) (f : BasedMap x y) (z : PiSucc 1 x) :
    absoluteClassMap y o (piSuccMap 1 f z) =
      (integralHomology 2).map (TopCat.ofHom f.map) (absoluteClassMap x o z) := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  change (integralHomology 2).map
    (sphereRepresentative (P202Specs.Topology.cubeMap f g)) (o 1) =
    (integralHomology 2).map (TopCat.ofHom f.map)
      ((integralHomology 2).map (sphereRepresentative g) (o 1))
  rw [sphereFormula_naturality, Functor.map_comp, ModuleCat.comp_apply]

/-- Surjectivity of the degree-two Hurewicz map supplies SC02 on the
geometric sphere, with a single orientation and a specified basepoint. -/
theorem sphereRepresentatives_of_degreeTwo (h : RelativeHurewiczSpec.degreeTwoHurewicz.{u}) :
    RelativeHurewiczSpec.sphereRepresentatives.{u} := by
  obtain ⟨o, φ, hφ, _⟩ := h
  let E : sphereTwo.{u} ≅ TopCat.of (ULift.{u} (Sphere 3)) :=
    TopCat.isoOfHomeo cubicalSphereHomeomorph.{u}
  refine ⟨E.hom sphereBasepoint, o.trans (((integralHomology 2).mapIso E).toLinearEquiv), ?_⟩
  intro X _ _ x z
  obtain ⟨b, hb⟩ := (φ X x).surjective (Multiplicative.ofAdd z)
  obtain ⟨g, rfl⟩ := Quotient.exists_rep b
  let f : BasedMap (E.hom sphereBasepoint) x :=
    ⟨(E.inv ≫ sphereRepresentative g).hom, by
      change sphereRepresentative g (E.inv (E.hom sphereBasepoint)) = x
      rw [E.hom_inv_id_apply, sphereRepresentative_basepoint]⟩
  refine ⟨f, ?_⟩
  change (integralHomology 2).map (E.inv ≫ sphereRepresentative g)
    ((integralHomology 2).map E.hom (o 1)) = z
  rw [Functor.map_comp]
  have e := ((integralHomology 2).mapIso E).hom_inv_id_apply (o 1)
  change (integralHomology 2).map E.inv ((integralHomology 2).map E.hom (o 1)) = o 1 at e
  rw [ModuleCat.comp_apply, e]
  exact congrArg Multiplicative.toAdd ((hφ X x g).symm.trans hb)

open P202Specs.PrismHomotopy in
private def relativeDiskHomotopy {n : ℕ} {P : SpacePair.{u}} {a : P.sub}
    {g g' : RelativeLoop n a} (h : g.val.HomotopyRel g'.val (Cube.boundary (Fin (n + 1)))) :
    PairHomotopy (relativeDisk g) (relativeDisk g') where
  homotopy :=
    { toFun := fun p ↦ (h (p.1, p.2.down.1)).val.2 p.2.down.2
      continuous_toFun := by
        have hd : Continuous (fun p : I × (prismPair.{u} (n + 1)).space ↦ p.2.down) :=
          Homeomorph.ulift.continuous.comp continuous_snd
        have hc := h.toHomotopy.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp hd))
        exact continuous_eval.comp
          ((continuous_snd.comp (continuous_subtype_val.comp hc)).prodMk
            (continuous_snd.comp hd))
      map_zero_left := fun z ↦ by
        change (h (0, z.down.1)).val.2 z.down.2 = (g z.down.1).val.2 z.down.2
        rw [h.apply_zero]
        rfl
      map_one_left := fun z ↦ by
        change (h (1, z.down.1)).val.2 z.down.2 = (g' z.down.1).val.2 z.down.2
        rw [h.apply_one]
        rfl }
  preserves := by
    intro t z
    have hz := z.property
    change z.val.down.1 ∈ Cube.boundary (Fin (n + 1)) ∨
      z.val.down.2 = 0 ∨ z.val.down.2 = 1 at hz
    change (h (t, z.val.down.1)).val.2 z.val.down.2 ∈ P.subspace
    rcases hz with hside | hzero | hone
    · rw [h.eq_fst _ hside]
      exact (relativeDisk g).mapsTo z.property
    · rw [hzero, (h (t, z.val.down.1)).property.1]
      exact (h (t, z.val.down.1)).val.1.property
    · rw [hone, (h (t, z.val.down.1)).property.2]
      exact a.property

/-- The image of the relative fundamental class is independent of the
chosen representative, before any connectivity assumptions. -/
def relativeClassMap {n : ℕ} {P : SpacePair.{u}} (a : P.sub) (o : DiskOrientation.{u} n) :
    RelativePi n a → H P ((n + 2 : ℕ) : ℤ) :=
  Quotient.lift (fun g : RelativeLoop n a ↦
    (relativeIntegralHomology ((n + 2 : ℕ) : ℤ)).map (relativeDisk g) (o 1))
    (fun _ _ ⟨h⟩ ↦ ConcreteCategory.congr_hom
      ((P202.PrismHomotopy.relativeHomology ℤ ℤ (relativeDiskHomotopy h)
        ((n + 2 : ℕ) : ℤ)).1) (o 1))

section RelativeAddition

open BisectedDiskHomologySpec (Chart half halfCoordinate halfMap replace seam)

private theorem relativeDisk_transAt_seam {n : ℕ} {P : SpacePair.{u}} {a : P.sub}
    (i : Fin (n + 1)) (f g : RelativeLoop n a)
    (z : (prismPair.{u} (n + 1)).space) (hz : z ∈ seam i) :
    (relativeDisk (GenLoop.transAt i f g)).map z = a.val := by
  change (z.down.1 i : ℝ) = 1 / 2 at hz
  change ((GenLoop.transAt i f g) z.down.1).val.2 z.down.2 = a.val
  have hproj : projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2)) = (1 : I) := by
    apply Subtype.ext
    norm_num [projIcc, max_def]
  simp only [GenLoop.transAt, GenLoop.coe_copy, hz, le_refl, ite_true, hproj]
  rw [GenLoop.boundary f _ ⟨i, Or.inr (Function.update_self i _ _)⟩]
  rfl

private theorem relativeDisk_transAt_half {n : ℕ} {P : SpacePair.{u}} {a : P.sub}
    (i : Fin (n + 1)) (f g : RelativeLoop n a) (b : Bool)
    (z : (prismPair.{u} (n + 1)).space) :
    (relativeDisk (GenLoop.transAt i f g)).map (half i b z) =
      (relativeDisk (if b then g else f)).map z := by
  let x := z.down.1
  let t := z.down.2
  let w := halfCoordinate b (x i)
  have hproj (y : I) : projIcc (0 : ℝ) 1 zero_le_one (y : ℝ) = y :=
    projIcc_of_mem _ y.property
  change ((GenLoop.transAt i f g) (Function.update x i w)).val.2 t =
    ((if b then g else f) x).val.2 t
  cases b
  · have hw : (w : ℝ) = (x i : ℝ) / 2 := by simp [w, halfCoordinate]
    have hle : (w : ℝ) ≤ 1 / 2 := by rw [hw]; linarith [(x i).property.2]
    have hrescale : 2 * (w : ℝ) = (x i : ℝ) := by rw [hw]; ring
    simp only [GenLoop.transAt, GenLoop.coe_copy, Function.update_self, hle, ite_true,
      hrescale, hproj, Function.update_idem, Function.update_eq_self, Bool.false_eq_true, ite_false]
  · have hw : (w : ℝ) = ((x i : ℝ) + 1) / 2 := by simp [w, halfCoordinate]
    by_cases hx : x i = 0
    · have hz : half i true z ∈ seam i := by
        change ((Function.update x i w i : I) : ℝ) = 1 / 2
        rw [Function.update_self, hw, hx]
        norm_num
      change _ = (g x).val.2 t
      exact (relativeDisk_transAt_seam i f g (half i true z) hz).trans
        (congrArg (fun p : RelativeFiber a ↦ p.val.2 t)
          (GenLoop.boundary g x ⟨i, Or.inl hx⟩)).symm
    · have hpos : 0 < (x i : ℝ) := lt_of_le_of_ne (x i).property.1
        (fun h ↦ hx (Subtype.ext h.symm))
      have hnle : ¬(w : ℝ) ≤ 1 / 2 := by rw [hw]; linarith
      have hrescale : 2 * (w : ℝ) - 1 = (x i : ℝ) := by rw [hw]; ring
      simp only [GenLoop.transAt, GenLoop.coe_copy, Function.update_self, hnle, ite_false,
        hrescale, hproj, Function.update_idem, Function.update_eq_self, ite_true]

/-- The fundamental-class formula is additive by bisection of its representative prism. -/
def relativeHurewiczHom {n : ℕ} {P : SpacePair.{u}} (a : P.sub) (o : DiskOrientation.{u} n) :
    RelativePi n a →* Multiplicative (H P ((n + 2 : ℕ) : ℤ)) :=
  MonoidHom.mk' (fun q ↦ Multiplicative.ofAdd (relativeClassMap a o q)) (by
    intro p q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep p
    obtain ⟨f, rfl⟩ := Quotient.exists_rep q
    let i : Fin (n + 1) := 0
    let D := prismPair.{u} (n + 1)
    let e : Chart (n := n) D := ⟨Homeomorph.refl _, fun _ ↦ Iff.rfl⟩
    let F := relativeDisk (GenLoop.transAt i f g)
    have hf : ∀ z : D.space, e.val z ∈ seam i → F.map z ∈ P.subspace := by
      intro z hz
      exact (relativeDisk_transAt_seam i f g z hz).symm ▸ a.property
    have hl : halfMap e i F hf false = relativeDisk f := by
      apply PairMap.ext
      exact TopCat.ext (relativeDisk_transAt_half i f g false)
    have hr : halfMap e i F hf true = relativeDisk g := by
      apply PairMap.ext
      exact TopCat.ext (relativeDisk_transAt_half i f g true)
    have h := KTheoryFoundations.BisectedDiskHomology.map_eq_add_halves n D e i P F hf (o 1)
    rw [hl, hr] at h
    let qg : RelativePi n a := Quotient.mk _ g
    let qf : RelativePi n a := Quotient.mk _ f
    have hm : qg * qf = Quotient.mk _ (GenLoop.transAt i f g) := HomotopyGroup.mul_spec
    exact (congrArg (fun q : RelativePi n a ↦ Multiplicative.ofAdd (relativeClassMap a o q))
      hm).trans (congrArg Multiplicative.ofAdd (h.trans (add_comm _ _))))

end RelativeAddition

section Fiber

open P202Specs.Topology (CubeMap cubeMap)
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

private def fiberLoopOfHomotopy (f : BasedMap x y) {n : ℕ} (g : CubeMap n x)
    (h : (cubeMap f g).val.HomotopyRel (GenLoop.const (N := Fin n) (x := y)).val
      (Cube.boundary (Fin n))) :
    CubeMap n (fiberBasepoint f) := by
  let p : C((I^Fin n), C(I, Y)) :=
    (h.toHomotopy.toContinuousMap.comp
      ⟨Prod.swap, continuous_snd.prodMk continuous_fst⟩).curry
  refine ⟨⟨fun z ↦ ⟨(g z, p z), h.apply_zero z, h.apply_one z⟩,
    (g.val.continuous.prodMk p.continuous).subtype_mk _⟩, ?_⟩
  intro z hz
  apply Subtype.ext
  change (g z, p z) = (x, ContinuousMap.const I y)
  apply Prod.ext (GenLoop.boundary g _ hz)
  ext t
  change h (t, z) = y
  rw [h.eq_fst _ hz]
  change f.map (g z) = y
  rw [GenLoop.boundary g _ hz, f.point]

/-- Nullity in the homotopy fiber reflects nullity for any generalized loop
whose image is null. -/
theorem higherMap_injective_of_fiber (f : BasedMap x y) (n : ℕ)
    (hf : Subsingleton (PiSucc n (fiberBasepoint f))) :
    Function.Injective (piSuccMap n f) := by
  apply (injective_iff_map_eq_one (piSuccMap n f)).mpr
  intro c hc
  obtain ⟨g, rfl⟩ := Quotient.exists_rep c
  have h : GenLoop.Homotopic (cubeMap f g) GenLoop.const := Quotient.exact hc
  obtain ⟨h⟩ := h
  let p := fiberLoopOfHomotopy f g h
  have hp : GenLoop.Homotopic p GenLoop.const :=
    Quotient.exact (hf.elim (Quotient.mk _ p) 1)
  obtain ⟨hp⟩ := hp
  exact Quotient.sound (show GenLoop.Homotopic g GenLoop.const from
    ⟨hp.compContinuousMap (fiberProjection f.map y)⟩)

private def cylinderLoop (f : BasedMap x y) {n : ℕ} (g : CubeMap (n + 1) y) :
    CubeMap n (fiberBasepoint f) := by
  let e := P202.Topology.DiskCylinder.cubeSucc n
  let b : C((I^Fin n) × I, Y) := g.val.comp ⟨e.symm, e.symm.continuous⟩
  have onBoundary (z : I^Fin n) (t : I)
      (h : z ∈ Cube.boundary (Fin n) ∨ t = 0 ∨ t = 1) : b (z, t) = y := by
    apply GenLoop.boundary
    apply (P202.Topology.DiskCylinder.cubeSucc_boundary n _).mpr
    change (e (e.symm (z, t))).1 ∈ Cube.boundary (Fin n) ∨
      (e (e.symm (z, t))).2 = 0 ∨ (e (e.symm (z, t))).2 = 1
    rw [e.apply_symm_apply (z, t)]
    exact h
  refine ⟨⟨fun z ↦ ⟨(x, b.curry z),
    (onBoundary z 0 (Or.inr (Or.inl rfl))).trans f.point.symm,
    onBoundary z 1 (Or.inr (Or.inr rfl))⟩,
    (continuous_const.prodMk b.curry.continuous).subtype_mk _⟩, ?_⟩
  intro z hz
  apply Subtype.ext
  change (x, b.curry z) = (x, ContinuousMap.const I y)
  refine Prod.ext (show x = x from rfl) ?_
  ext t
  exact onBoundary z t (Or.inl hz)

private def delayedTime (t : I) : I :=
  ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩

private theorem continuous_delayedTime : Continuous delayedTime := by
  apply Continuous.subtype_mk
  exact ((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const

private def advanceTime (t : I) : I :=
  ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩

private theorem continuous_advanceTime : Continuous advanceTime := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul continuous_subtype_val).min continuous_const

@[simp] private theorem delayedTime_zero : delayedTime 0 = 0 := by
  apply Subtype.ext
  norm_num [delayedTime]

@[simp] private theorem delayedTime_one : delayedTime 1 = 1 := by
  apply Subtype.ext
  norm_num [delayedTime]

@[simp] private theorem advanceTime_zero : advanceTime 0 = 0 := by
  apply Subtype.ext
  norm_num [advanceTime]

@[simp] private theorem advanceTime_one : advanceTime 1 = 1 := by
  apply Subtype.ext
  norm_num [advanceTime]

private theorem advance_delayed (t : I) : advanceTime t = 1 ∨ delayedTime t = 0 := by
  rcases le_total 1 (2 * (t : ℝ)) with ht | ht
  · left
    apply Subtype.ext
    exact min_eq_right ht
  · right
    apply Subtype.ext
    exact max_eq_right (sub_nonpos.mpr ht)

private def retime (s t : I) : I :=
  ⟨(1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * delayedTime t, by
    apply add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) t.2.1)
    exact mul_nonneg s.2.1 (delayedTime t).2.1, by
    calc
      _ ≤ (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left t.2.2 (sub_nonneg.mpr s.2.2))
          (mul_le_mul_of_nonneg_left (delayedTime t).2.2 s.2.1)
      _ = 1 := by ring⟩

private theorem continuous_retime : Continuous (fun p : I × I ↦ retime p.1 p.2) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_delayedTime.comp continuous_snd)))

@[simp] private theorem retime_zero (t : I) : retime 0 t = t := by
  apply Subtype.ext
  simp [retime]

@[simp] private theorem retime_one (t : I) : retime 1 t = delayedTime t := by
  apply Subtype.ext
  simp [retime]

@[simp] private theorem retime_at_zero (s : I) : retime s 0 = 0 := by
  apply Subtype.ext
  simp [retime]

@[simp] private theorem retime_at_one (s : I) : retime s 1 = 1 := by
  apply Subtype.ext
  simp [retime]

private theorem cubeRepresentativeLift (f : BasedMap x y) (n : ℕ)
    (g : CubeMap (n + 2) y)
    (hf : Subsingleton (PiSucc n (fiberBasepoint f))) :
    ∃ g' : CubeMap (n + 2) x, GenLoop.Homotopic g (cubeMap f g') := by
  let p := cylinderLoop f g
  have hp : GenLoop.Homotopic p GenLoop.const :=
    Quotient.exact (hf.elim (Quotient.mk _ p) 1)
  obtain ⟨h⟩ := hp
  let e := P202.Topology.DiskCylinder.cubeSucc (n + 1)
  have he (z : I^Fin (n + 2)) (hz : z ∈ Cube.boundary (Fin (n + 2))) :
      (e z).1 ∈ Cube.boundary (Fin (n + 1)) ∨ (e z).2 = 0 ∨ (e z).2 = 1 :=
    (P202.Topology.DiskCylinder.cubeSucc_boundary (n + 1) z).mp hz
  have hc : Continuous (fun q : I × (I^Fin (n + 2)) ↦
      h (min q.1 (advanceTime (e q.2).2), (e q.2).1)) := by
    apply h.toHomotopy.continuous.comp
    exact (continuous_fst.min (continuous_advanceTime.comp
      (continuous_snd.comp (e.continuous.comp continuous_snd)))).prodMk
      (continuous_fst.comp (e.continuous.comp continuous_snd))
  have hzero (z : I^Fin (n + 1)) :
      (h (0, z)).val.1 = x := by
    rw [h.apply_zero]
    change ((cylinderLoop f g z).val.1) = x
    rfl
  have hone (z : I^Fin (n + 1)) :
      h (1, z) = fiberBasepoint f := h.apply_one z
  have hside (s : I) (z : I^Fin (n + 1)) (hz : z ∈ Cube.boundary (Fin (n + 1))) :
      h (s, z) = fiberBasepoint f :=
    (h.eq_fst s hz).trans (GenLoop.boundary p z hz)
  let g' : CubeMap (n + 2) x := ⟨
    ⟨fun z ↦ (h (advanceTime (e z).2, (e z).1)).val.1,
      (continuous_fst.comp continuous_subtype_val).comp
        (h.toHomotopy.continuous.comp
          ((continuous_advanceTime.comp (continuous_snd.comp e.continuous)).prodMk
            (continuous_fst.comp e.continuous)))⟩, by
      intro z hz
      change (h (advanceTime (e z).2, (e z).1)).val.1 = x
      rcases he z hz with hs | h₀ | h₁
      · rw [hside _ _ hs]
        rfl
      · rw [h₀, advanceTime_zero, hzero]
      · rw [h₁, advanceTime_one, hone]
        rfl⟩
  let delayed : C((I^Fin (n + 2)), Y) := g.val.comp
    ⟨fun z ↦ e.symm ((e z).1, delayedTime (e z).2),
      e.symm.continuous.comp
        ((continuous_fst.comp e.continuous).prodMk
          (continuous_delayedTime.comp (continuous_snd.comp e.continuous)))⟩
  refine ⟨g', ⟨ContinuousMap.HomotopyRel.trans
    (f₁ := delayed) ?_ ?_⟩⟩
  · refine { toFun := fun q ↦ g (e.symm ((e q.2).1, retime q.1 (e q.2).2))
             continuous_toFun := g.val.continuous.comp (e.symm.continuous.comp
               ((continuous_fst.comp (e.continuous.comp continuous_snd)).prodMk
                 (continuous_retime.comp (continuous_fst.prodMk
                   (continuous_snd.comp (e.continuous.comp continuous_snd))))))
             map_zero_left := ?_
             map_one_left := ?_
             prop' := ?_ }
    · intro z
      change g (e.symm ((e z).1, retime 0 (e z).2)) = g z
      rw [retime_zero, Prod.eta, e.symm_apply_apply]
    · intro z
      change g (e.symm ((e z).1, retime 1 (e z).2)) =
        g (e.symm ((e z).1, delayedTime (e z).2))
      rw [retime_one]
    · intro s z hz
      change g (e.symm ((e z).1, retime s (e z).2)) = g z
      rw [GenLoop.boundary g _ hz]
      apply GenLoop.boundary
      apply (P202.Topology.DiskCylinder.cubeSucc_boundary (n + 1) _).mpr
      change (e (e.symm ((e z).1, retime s (e z).2))).1 ∈ Cube.boundary (Fin (n + 1)) ∨
        (e (e.symm ((e z).1, retime s (e z).2))).2 = 0 ∨
        (e (e.symm ((e z).1, retime s (e z).2))).2 = 1
      rw [e.apply_symm_apply]
      rcases he z hz with hs | h₀ | h₁
      · exact Or.inl hs
      · exact Or.inr (Or.inl (by simp [h₀]))
      · exact Or.inr (Or.inr (by simp [h₁]))
  · refine
      { toFun := fun q ↦
          (h (min q.1 (advanceTime (e q.2).2), (e q.2).1)).val.2
            (delayedTime (e q.2).2)
        continuous_toFun := continuous_eval.comp
          ((continuous_snd.comp (continuous_subtype_val.comp hc)).prodMk
            (continuous_delayedTime.comp (continuous_snd.comp (e.continuous.comp continuous_snd))))
        map_zero_left := ?_
        map_one_left := ?_
        prop' := ?_ }
    · intro z
      change (h (min 0 (advanceTime (e z).2), (e z).1)).val.2
        (delayedTime (e z).2) = _
      rw [show min (0 : I) (advanceTime (e z).2) = 0 from min_eq_left bot_le, h.apply_zero]
      rfl
    · intro z
      change (h (min 1 (advanceTime (e z).2), (e z).1)).val.2
        (delayedTime (e z).2) = f.map (h (advanceTime (e z).2, (e z).1)).val.1
      rw [show min (1 : I) (advanceTime (e z).2) = advanceTime (e z).2 from min_eq_right le_top]
      rcases advance_delayed (e z).2 with h₁ | h₀
      · rw [h₁, hone]
        exact f.point.symm
      · rw [h₀]
        exact (h (advanceTime (e z).2, (e z).1)).property.1
    · intro s z hz
      change (h (min s (advanceTime (e z).2), (e z).1)).val.2
        (delayedTime (e z).2) = _
      have hdel : delayed z = y := by
        change g (e.symm ((e z).1, delayedTime (e z).2)) = y
        apply GenLoop.boundary
        apply (P202.Topology.DiskCylinder.cubeSucc_boundary (n + 1) _).mpr
        change (e (e.symm ((e z).1, delayedTime (e z).2))).1 ∈ Cube.boundary (Fin (n + 1)) ∨
          (e (e.symm ((e z).1, delayedTime (e z).2))).2 = 0 ∨
          (e (e.symm ((e z).1, delayedTime (e z).2))).2 = 1
        rw [e.apply_symm_apply]
        rcases he z hz with hs | h₀ | h₁
        · exact Or.inl hs
        · exact Or.inr (Or.inl (by simp [h₀]))
        · exact Or.inr (Or.inr (by simp [h₁]))
      rw [hdel]
      rcases he z hz with hs | h₀ | h₁
      · rw [hside _ _ hs]
        rfl
      · rw [h₀, advanceTime_zero, delayedTime_zero,
          show min s (0 : I) = 0 from min_eq_right bot_le]
        exact ((h (0, (e z).1)).property.1).trans (by rw [hzero, f.point])
      · rw [h₁, delayedTime_one]
        exact (h (min s (advanceTime 1), (e z).1)).property.2

/-- The preceding homotopy group of the homotopy fiber controls
surjectivity of the induced map in degrees at least two. -/
theorem higherMap_surjective_of_fiber (f : BasedMap x y) (n : ℕ)
    (hf : Subsingleton (PiSucc n (fiberBasepoint f))) :
    Function.Surjective (piSuccMap (n + 1) f) := by
  intro c
  obtain ⟨g, rfl⟩ := Quotient.exists_rep c
  obtain ⟨g', hg'⟩ := cubeRepresentativeLift f n g hf
  exact ⟨Quotient.mk _ g', (Quotient.sound hg').symm⟩

open P202Specs.Topology (MovingCubeHomotopy cubeClass higherInduced HigherPi) in
private lemma higherInduced_basepoint_square (f : C(X, Y)) (n : ℕ) {a b : X} (d : Path a b) :
    ∃ (eX : HigherPi (n + 1) X a ≃* HigherPi (n + 1) X b)
      (eY : HigherPi (n + 1) Y (f a) ≃* HigherPi (n + 1) Y (f b)),
      ∀ z, eY (higherInduced n (⟨f, rfl⟩ : BasedMap a (f a)) z) =
        higherInduced n (⟨f, rfl⟩ : BasedMap b (f b)) (eX z) := by
  obtain ⟨eX, hX⟩ := P202.Topology.higherBasepointTransport n X a b d
  obtain ⟨eY, hY⟩ := P202.Topology.higherBasepointTransport n Y (f a) (f b)
    (d.map f.continuous)
  refine ⟨eX, eY, ?_⟩
  intro z
  obtain ⟨g, rfl⟩ := P202.Topology.cubeClass_surjective z
  obtain ⟨g', ⟨H⟩⟩ := P202.Topology.movingCubeLift n X a b d g
  let f₀ : BasedMap a (f a) := ⟨f, rfl⟩
  let f₁ : BasedMap b (f b) := ⟨f, rfl⟩
  let H' : MovingCubeHomotopy (d.map f.continuous) (cubeMap f₀ g) (cubeMap f₁ g') :=
    { toHomotopy := {
        toFun := fun t ↦ f (H.toHomotopy t)
        continuous_toFun := f.continuous.comp H.toHomotopy.continuous
        map_zero_left := fun z ↦ congrArg f (H.toHomotopy.apply_zero z)
        map_one_left := fun z ↦ congrArg f (H.toHomotopy.apply_one z) }
      boundary := by
        intro t z hz
        change f (H.toHomotopy (t, z)) = f (d t)
        exact congrArg f (H.boundary t z hz) }
  rw [hX g g' ⟨H⟩, P202.Topology.higherInducedFormula, P202.Topology.higherInducedFormula]
  exact hY _ _ ⟨H'⟩

end Fiber

section SingletonFiber

open P202Specs.Topology (CubeMap)
variable {P : SpacePair.{u}} (a : P.sub) [Subsingleton P.sub]

private abbrev cubeSplit := P202.Topology.DiskCylinder.cubeSucc 1

private def absoluteCubeOfFiber (g : RelativeLoop 0 a) : CubeMap 2 a.val := by
  refine ⟨⟨fun z ↦ (g (cubeSplit z).1).val.2 (cubeSplit z).2, continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp
      (g.val.continuous.comp (continuous_fst.comp cubeSplit.continuous)))).prodMk
      (continuous_snd.comp cubeSplit.continuous))⟩, ?_⟩
  intro z hz
  change (g (cubeSplit z).1).val.2 (cubeSplit z).2 = a.val
  rcases (P202.Topology.DiskCylinder.cubeSucc_boundary 1 z).mp hz with h | h | h
  · rw [GenLoop.boundary g _ h]
    rfl
  · rw [h, (g (cubeSplit z).1).property.1]
    exact congrArg Subtype.val (Subsingleton.elim (g (cubeSplit z).1).val.1 a)
  · rw [h]
    exact (g (cubeSplit z).1).property.2

private def relativeCurry (g : CubeMap 2 a.val) : RelativeLoop 0 a :=
  cylinderLoop (pointedInclusion a) g

private theorem relativeCurry_apply (g : CubeMap 2 a.val) (z : I^Fin 1) (t : I) :
    (relativeCurry a g z).val.2 t = g (cubeSplit.symm (z, t)) := rfl

private def singletonCubeEquiv : CubeMap 2 a.val ≃ RelativeLoop 0 a where
  toFun := relativeCurry a
  invFun := absoluteCubeOfFiber a
  left_inv g := by
    ext z
    change (relativeCurry a g (cubeSplit z).1).val.2 (cubeSplit z).2 = g z
    rw [relativeCurry_apply, Prod.eta, cubeSplit.symm_apply_apply]
  right_inv g := by
    ext z
    apply Subtype.ext
    apply Prod.ext (Subsingleton.elim _ _)
    ext t
    rw [relativeCurry_apply]
    change (g (cubeSplit (cubeSplit.symm (z, t))).1).val.2
      (cubeSplit (cubeSplit.symm (z, t))).2 = (g z).val.2 t
    rw [cubeSplit.apply_symm_apply]

private theorem singletonCube_homotopic (f g : CubeMap 2 a.val) :
    GenLoop.Homotopic f g ↔ GenLoop.Homotopic (relativeCurry a f) (relativeCurry a g) := by
  constructor
  · rintro ⟨H⟩
    let J : C(I × (I^Fin 1), C(I, P.space)) :=
      (H.toHomotopy.toContinuousMap.comp
        ⟨fun q : (I × (I^Fin 1)) × I ↦ (q.1.1, cubeSplit.symm (q.1.2, q.2)),
          (continuous_fst.comp continuous_fst).prodMk (cubeSplit.symm.continuous.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩).curry
    have hJ (s : I) (z : I^Fin 1) (t : I) (ht : t = 0 ∨ t = 1) : J (s, z) t = a.val := by
      have hz : cubeSplit.symm (z, t) ∈ Cube.boundary (Fin 2) := by
        apply (P202.Topology.DiskCylinder.cubeSucc_boundary 1 _).mpr
        change (cubeSplit (cubeSplit.symm (z, t))).1 ∈ Cube.boundary (Fin 1) ∨
          (cubeSplit (cubeSplit.symm (z, t))).2 = 0 ∨ (cubeSplit (cubeSplit.symm (z, t))).2 = 1
        rw [cubeSplit.apply_symm_apply]
        exact Or.inr ht
      change H (s, cubeSplit.symm (z, t)) = a.val
      exact (H.eq_fst s hz).trans (GenLoop.boundary f _ hz)
    refine ⟨{
      toFun := fun q ↦ ⟨(a, J q), hJ _ _ 0 (Or.inl rfl), hJ _ _ 1 (Or.inr rfl)⟩
      continuous_toFun := (continuous_const.prodMk J.continuous).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro z
      apply Subtype.ext
      change (a, J (0, z)) = (relativeCurry a f z).val
      apply Prod.ext (Subsingleton.elim _ _)
      ext t
      change H (0, cubeSplit.symm (z, t)) = (relativeCurry a f z).val.2 t
      rw [H.apply_zero, relativeCurry_apply]
      rfl
    · intro z
      apply Subtype.ext
      change (a, J (1, z)) = (relativeCurry a g z).val
      apply Prod.ext (Subsingleton.elim _ _)
      ext t
      change H (1, cubeSplit.symm (z, t)) = (relativeCurry a g z).val.2 t
      rw [H.apply_one, relativeCurry_apply]
      rfl
    · intro s z hz
      apply Subtype.ext
      change (a, J (s, z)) = (relativeCurry a f z).val
      apply Prod.ext (Subsingleton.elim _ _)
      ext t
      change H (s, cubeSplit.symm (z, t)) = (relativeCurry a f z).val.2 t
      rw [relativeCurry_apply]
      apply H.eq_fst
      apply (P202.Topology.DiskCylinder.cubeSucc_boundary 1 _).mpr
      change (cubeSplit (cubeSplit.symm (z, t))).1 ∈ Cube.boundary (Fin 1) ∨ _
      rw [cubeSplit.apply_symm_apply]
      exact Or.inl hz
  · rintro ⟨H⟩
    refine ⟨{
      toFun := fun q ↦ (H (q.1, (cubeSplit q.2).1)).val.2 (cubeSplit q.2).2
      continuous_toFun := continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp (H.toHomotopy.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp (cubeSplit.continuous.comp continuous_snd)))))).prodMk
          (continuous_snd.comp (cubeSplit.continuous.comp continuous_snd)))
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro z
      change (H (0, (cubeSplit z).1)).val.2 (cubeSplit z).2 = f z
      rw [H.apply_zero]
      change (relativeCurry a f (cubeSplit z).1).val.2 (cubeSplit z).2 = _
      rw [relativeCurry_apply, Prod.eta, cubeSplit.symm_apply_apply]
    · intro z
      change (H (1, (cubeSplit z).1)).val.2 (cubeSplit z).2 = g z
      rw [H.apply_one]
      change (relativeCurry a g (cubeSplit z).1).val.2 (cubeSplit z).2 = _
      rw [relativeCurry_apply, Prod.eta, cubeSplit.symm_apply_apply]
    · intro s z hz
      change (H (s, (cubeSplit z).1)).val.2 (cubeSplit z).2 = f z
      rw [GenLoop.boundary f _ hz]
      rcases (P202.Topology.DiskCylinder.cubeSucc_boundary 1 z).mp hz with h | h | h
      · rw [H.eq_fst s h]
        change (relativeCurry a f (cubeSplit z).1).val.2 (cubeSplit z).2 = _
        rw [GenLoop.boundary (relativeCurry a f) _ h]
        rfl
      · rw [h, (H (s, (cubeSplit z).1)).property.1]
        exact congrArg Subtype.val (Subsingleton.elim _ _)
      · rw [h]
        exact (H (s, (cubeSplit z).1)).property.2

private theorem relativeCurry_transAt (f g : CubeMap 2 a.val) :
    relativeCurry a (GenLoop.transAt (1 : Fin 2) f g) =
      GenLoop.transAt (0 : Fin 1) (relativeCurry a f) (relativeCurry a g) := by
  ext z
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with h₁ h₂
  all_goals first | (exfalso; exact h₂ h₁) | (exfalso; exact h₁ h₂) | skip
  all_goals
    apply Subtype.ext
    apply Prod.ext (Subsingleton.elim _ _)
    ext t
    simp only [relativeCurry_apply, GenLoop.transAt, GenLoop.coe_copy]
    change (if _ then _ else _) = _
    split_ifs with h
    all_goals first | (exfalso; exact h (by assumption)) | (exfalso; exact h₁ h) | skip
    all_goals
      congr 1
      ext i
      exact Fin.cases (by rfl) (fun j ↦ by
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl) i

/-- Relative homotopy with a singleton subspace is absolute homotopy in
the same degree, with representatives identified by currying. -/
def singletonRelativePiIso : PiSucc 1 a.val ≃* RelativePi 0 a where
  toEquiv := Quotient.congr (singletonCubeEquiv a) (singletonCube_homotopic a)
  map_mul' z w := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep z
    obtain ⟨g, rfl⟩ := Quotient.exists_rep w
    let qf : PiSucc 1 a.val := Quotient.mk _ f
    let qg : PiSucc 1 a.val := Quotient.mk _ g
    let rf : RelativePi 0 a := Quotient.mk _ (relativeCurry a f)
    let rg : RelativePi 0 a := Quotient.mk _ (relativeCurry a g)
    have hm : qf * qg = (Quotient.mk _ (GenLoop.transAt (1 : Fin 2) g f) : PiSucc 1 a.val) :=
      HomotopyGroup.mul_spec
    have hr : rf * rg =
        (Quotient.mk _ (GenLoop.transAt (0 : Fin 1) (relativeCurry a g) (relativeCurry a f)) :
          RelativePi 0 a) :=
      HomotopyGroup.mul_spec
    refine (congrArg (Quotient.congr (singletonCubeEquiv a) (singletonCube_homotopic a)) hm).trans ?_
    exact (congrArg (Quotient.mk _) (relativeCurry_transAt a g f)).trans hr.symm

end SingletonFiber

section AbsoluteComparison

open HomologicalComplex
open P202Specs.Topology (cubeClass HigherPi)
open P202.Homology.CellularDegrees.ConnectingBridge (singletonSubspaceProjectionIso)

private theorem exists_vertex (X : TopCat.{u}) [CWStructure X] [Nonempty X] :
    ∃ x : X, x ∈ skeleton X 0 := by
  by_contra h
  have h0 : IsEmpty (Cell X 0) := ⟨fun c ↦ by
    let z : OpenDisk 0 := ⟨0, by simp⟩
    exact h ⟨interiorMap X 0 c z, mem_iUnion.mpr ⟨0, mem_iUnion.mpr
      ⟨by simp, mem_iUnion.mpr ⟨c, ⟨z, rfl⟩⟩⟩⟩⟩⟩
  have hempty (n : ℕ) : IsEmpty (Cell X n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact h0
      | succ n =>
        refine ⟨fun c ↦ ?_⟩
        let b : Sphere (n + 1) := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
        have hb := CWStructure.boundary_lands (n + 1) c (mem_univ b)
        obtain ⟨j, hj⟩ := mem_iUnion.mp hb
        obtain ⟨hlt, hj⟩ := mem_iUnion.mp hj
        obtain ⟨c', _⟩ := mem_iUnion.mp hj
        exact (ih j hlt).false c'
  let x : X := Classical.choice inferInstance
  have hx : x ∈ ⋃ (n : ℕ) (c : Cell X n), openCell X n c := by rw [CWStructure.cover]; trivial
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  obtain ⟨c, _⟩ := mem_iUnion.mp hn
  exact (hempty n).false c

private def spherePairRepresentative {P : SpacePair.{u}} (a : P.sub)
    (g : ↥(GenLoop (Fin 2) P.space a.val)) :
    quotientPair (cubePair.{u} 2) ⟶ P :=
  ⟨sphereRepresentative g, by
    rintro _ ⟨z, hz, rfl⟩
    change g z.down ∈ P.subspace
    rw [GenLoop.boundary g _ hz]
    exact a.property⟩

private theorem relativeDisk_curry {P : SpacePair.{u}} (a : P.sub)
    (g : ↥(GenLoop (Fin 2) P.space a.val)) :
    relativeDisk (relativeCurry a g) =
      (prismCubeIso 1).hom ≫ quotientPairMap (cubePair 2) ≫ spherePairRepresentative a g := by
  apply PairMap.ext
  ext z
  rfl

private theorem sphereProjection_formula {P : SpacePair.{u}} (a : P.sub)
    [Subsingleton P.sub] (o : DiskOrientation.{u} 0)
    (g : ↥(GenLoop (Fin 2) P.space a.val)) :
    letI : Nonempty P.sub := ⟨a⟩
    (singletonSubspaceProjectionIso ℤ ℤ P 2 (by decide)).hom
      ((integralHomology 2).map (sphereRepresentative g) (sphereOrientationOfPrism o 1)) =
        (relativeIntegralHomology 2).map (relativeDisk (relativeCurry a g)) (o 1) := by
  letI : Nonempty P.sub := ⟨a⟩
  let G := spherePairRepresentative a g
  have h := congrArg (fun f ↦ homologyMap f 2) (projection_map integralChains G)
  simp only [homologyMap_comp] at h
  have h' := ConcreteCategory.congr_hom h (sphereOrientationOfPrism o 1)
  change (relativeIntegralHomology 2).map G (sphereProjectionIso.hom (sphereOrientationOfPrism o 1)) =
    (singletonSubspaceProjectionIso ℤ ℤ P 2 (by decide)).hom
      ((integralHomology 2).map (sphereRepresentative g) (sphereOrientationOfPrism o 1)) at h'
  rw [← h', relativeDisk_curry, Functor.map_comp, Functor.map_comp]
  change _ =
    (relativeIntegralHomology 2).map G
      ((relativeIntegralHomology 2).map (quotientPairMap (cubePair 2))
        ((relativeIntegralHomology 2).map (prismCubeIso 1).hom (o 1)))
  unfold sphereOrientationOfPrism
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  change (relativeIntegralHomology 2).map G (sphereProjectionIso.hom (sphereProjectionIso.inv _)) = _
  rw [sphereProjectionIso.inv_hom_id_apply]
  rfl

private theorem exists_degreeTwo_at_vertex (h : RelativeHurewiczSpec.relativeHurewicz.{u}) :
    ∃ o : SphereOrientation.{u}, ∀ (X : TopCat.{u}) [CWStructure X] [SimplyConnectedSpace X]
      (x : X), x ∈ skeleton X 0 →
      ∃ e : PiSucc 1 x ≃* Multiplicative (absoluteH X 2),
        ∀ z, e z = Multiplicative.ofAdd (absoluteClassMap x o z) := by
  obtain ⟨o, h⟩ := h 0
  refine ⟨sphereOrientationOfPrism o, ?_⟩
  intro X _ _ x hx
  obtain ⟨A, hA⟩ := P202.Topology.CellularApproximation.exists_vertexSubcomplex x hx
  let P := cwPair A
  let a : P.sub := ⟨x, by change x ∈ A.carrier; rw [hA]; rfl⟩
  have hSubsingleton : Subsingleton (cwPair A).sub := by
    constructor
    intro y z
    apply Subtype.ext
    have hy : y.val ∈ A.carrier := y.property
    have hz : z.val ∈ A.carrier := z.property
    rw [hA] at hy hz
    exact hy.trans hz.symm
  haveI : Nonempty (cwPair A).sub := ⟨a⟩
  obtain ⟨r, hr⟩ := (h X A a (fun k hk ↦ (Nat.not_lt_zero k hk).elim)).2
  haveI : Subsingleton P.sub := hSubsingleton
  haveI : Nonempty P.sub := ⟨a⟩
  let E := singletonSubspaceProjectionIso ℤ ℤ P 2 (by decide)
  let e := (singletonRelativePiIso a).trans
    (r.trans (AddEquiv.toMultiplicative E.symm.toLinearEquiv.toAddEquiv))
  refine ⟨e, ?_⟩
  intro z
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  apply (AddEquiv.toMultiplicative E.toLinearEquiv.toAddEquiv).injective
  change Multiplicative.ofAdd (E.hom (E.inv (Multiplicative.toAdd
    (r (Quotient.mk _ (relativeCurry a g)))))) =
      Multiplicative.ofAdd (E.hom ((integralHomology 2).map (sphereRepresentative g)
        (sphereOrientationOfPrism o 1)))
  rw [E.inv_hom_id_apply]
  exact (hr (relativeCurry a g)).trans
    (congrArg Multiplicative.ofAdd (sphereProjection_formula (P := P) a o g).symm)

/-- The degree-two absolute specialization of the relative comparison. A
path from a vertex transports the formula to any chosen basepoint. -/
theorem degreeTwoHurewicz_of_relativeHurewicz (h : RelativeHurewiczSpec.relativeHurewicz.{u}) :
    RelativeHurewiczSpec.degreeTwoHurewicz.{u} := by
  obtain ⟨o, h⟩ := exists_degreeTwo_at_vertex h
  have valid (X : TopCat.{u}) [CWStructure X] [SimplyConnectedSpace X] (x : X) :
      ∃ e : PiSucc 1 x ≃* Multiplicative (absoluteH X 2),
        ∀ z, e z = Multiplicative.ofAdd (absoluteClassMap x o z) := by
    obtain ⟨v, hv⟩ := exists_vertex X
    obtain ⟨e, he⟩ := h X v hv
    let d := PathConnectedSpace.somePath v x
    obtain ⟨m, hm⟩ := P202.Topology.higherBasepointTransport 1 X v x d
    let E : PiSucc 1 v ≃* PiSucc 1 x := MulEquiv.unop m
    refine ⟨E.symm.trans e, ?_⟩
    intro z
    obtain ⟨b, rfl⟩ := E.surjective z
    rw [MulEquiv.trans_apply, E.symm_apply_apply, he]
    obtain ⟨g, rfl⟩ := Quotient.exists_rep b
    obtain ⟨g', ⟨J⟩⟩ := P202.Topology.movingCubeLift 1 X v x d g
    have hmove : E (Quotient.mk _ g) = Quotient.mk _ g' :=
      congrArg MulOpposite.unop (hm g g' ⟨J⟩)
    rw [hmove]
    let J' := sphereRepresentativeHomotopy J.toHomotopy
      (fun t a b ha hb ↦ (J.boundary t a ha).trans (J.boundary t b hb).symm)
    exact congrArg Multiplicative.ofAdd
      (ConcreteCategory.congr_hom ((P202.PrismHomotopy.homology ℤ ℤ J' 2).1) (o 1))
  let e (X : TopCat.{u}) [CWStructure X] [SimplyConnectedSpace X] (x : X) :=
    Classical.choose (valid X x)
  have he (X : TopCat.{u}) [CWStructure X] [SimplyConnectedSpace X] (x : X) (z : PiSucc 1 x) :
      e X x z = Multiplicative.ofAdd (absoluteClassMap x o z) :=
    Classical.choose_spec (valid X x) z
  refine ⟨o, @e, fun X _ _ x g ↦ he X x _, ?_⟩
  intro X Y _ _ _ _ x y f z
  rw [he, he, absoluteClassMap_naturality]
  rfl

end AbsoluteComparison

section SkeletonCompression

open P202.Topology.CellularApproximation (extendCellHomotopies selected_disk_mem)
open P202Specs.Topology (RelativeDiskCondition ClosedDisk DiskBoundary)

private theorem compressOneSkeleton {D Y : Type u} [TopologicalSpace D] [TopologicalSpace Y]
    [CWStructure D] (B : Subcomplex D) (A : Set Y)
    (n : ℕ) (f : C(D, Y)) (hf : MapsTo f (B.carrier ∪ skeletonLT D n) A)
    (hc : RelativeDiskCondition n A) :
    ∃ g : C(D, Y), MapsTo g (B.carrier ∪ skeletonLT D (n + 1)) A ∧
      Nonempty (f.HomotopyRel g (B.carrier ∪ skeletonLT D n)) := by
  classical
  let makeDisk (c : Cell D n) : P202Specs.Topology.RelativeDiskMap n A :=
    ⟨⟨f ∘ characteristic D n c ∘ (P202.Topology.cellularDiskHomeomorph n).symm,
      f.continuous.comp ((characteristic D n c).continuous.comp
        (P202.Topology.cellularDiskHomeomorph n).symm.continuous)⟩, by
      intro z hz
      let e := P202.Topology.cellularDiskHomeomorph n
      let b : Sphere n := ⟨z.val, by simpa [DiskBoundary, Metric.mem_sphere, dist_zero_right] using hz⟩
      change f (characteristic D n c (e.symm z)) ∈ A
      have hb : e.symm z = boundaryInclusion n b := rfl
      rw [hb]
      exact hf (Or.inr (CWStructure.boundary_lands n c (mem_univ b)))⟩
  choose replacement H using (fun c : Cell D n ↦ hc (makeDisk c))
  let hCell (c : Cell D n) : C(Disk n, C(Interval, Y)) :=
    if c ∈ B.cells n then (ContinuousMap.const' : C(Y, C(Interval, Y))).comp (f.comp (characteristic D n c))
    else ((H c).some.toHomotopy.toContinuousMap.comp
      ⟨fun p : Disk n × Interval ↦ (p.2, P202.Topology.cellularDiskHomeomorph n p.1),
        continuous_snd.prodMk
          ((P202.Topology.cellularDiskHomeomorph n).continuous.comp continuous_fst)⟩).curry
  have hzero (c : Cell D n) (z : Disk n) : hCell c z 0 = f (characteristic D n c z) := by
    by_cases h : c ∈ B.cells n
    · simp [hCell, h]
    · simp only [hCell, ite_eq_right h, ContinuousMap.curry_apply, ContinuousMap.comp_apply]
      change (H c).some (0, P202.Topology.cellularDiskHomeomorph n z) = _
      rw [(H c).some.apply_zero]
      change f (characteristic D n c ((P202.Topology.cellularDiskHomeomorph n).symm
        (P202.Topology.cellularDiskHomeomorph n z))) = _
      rw [Homeomorph.symm_apply_apply]
  have hfixed (c : Cell D n) (z : Disk n)
      (hz : characteristic D n c z ∈ B.carrier ∪ skeletonLT D n) :
      hCell c z = ContinuousMap.const Interval (f (characteristic D n c z)) := by
    by_cases h : c ∈ B.cells n
    · simp [hCell, h]
    · have hb : P202.Topology.cellularDiskHomeomorph n z ∈ DiskBoundary n := by
        rcases P202.Topology.HomotopyExtension.disk_point_alternative z with ⟨b, rfl⟩ | ⟨a, rfl⟩
        · change ‖b.val‖ = 1
          simpa [Metric.mem_sphere, dist_zero_right] using b.property
        · rcases hz with hz | hz
          · exact (h (P202.Topology.HomotopyExtension.selected_of_openCell_mem B c ⟨a, rfl⟩ hz)).elim
          · exact (Set.disjoint_left.mp (P202.Topology.openCellDisjointSkeletonLT n c)
              (show characteristic D n c (interiorInclusion n a) ∈ openCell D n c from ⟨a, rfl⟩)
              hz).elim
      ext t
      simp only [hCell, ite_eq_right h, ContinuousMap.curry_apply, ContinuousMap.comp_apply,
        ContinuousMap.const_apply]
      change (H c).some (t, P202.Topology.cellularDiskHomeomorph n z) = _
      rw [(H c).some.eq_fst t hb]
      change f (characteristic D n c ((P202.Topology.cellularDiskHomeomorph n).symm
        (P202.Topology.cellularDiskHomeomorph n z))) = _
      rw [Homeomorph.symm_apply_apply]
  have hend (c : Cell D n) (z : Disk n) : hCell c z 1 ∈ A := by
    by_cases h : c ∈ B.cells n
    · have hz : f (characteristic D n c z) ∈ A := hf (Or.inl (selected_disk_mem B c h z))
      simpa [hCell, h] using hz
    · simp only [hCell, ite_eq_right h, ContinuousMap.curry_apply, ContinuousMap.comp_apply]
      change (H c).some (1, P202.Topology.cellularDiskHomeomorph n z) ∈ A
      rw [(H c).some.apply_one]
      exact (replacement c (P202.Topology.cellularDiskHomeomorph n z)).property
  obtain ⟨g, h, he⟩ := extendCellHomotopies B n f hCell hzero hfixed
  refine ⟨g, ?_, ⟨h⟩⟩
  intro z hz
  rcases hz with hz | hz
  · rw [← h.apply_one z, h.eq_fst 1 (Or.inl hz)]
    exact hf (Or.inl hz)
  · obtain ⟨m, hm⟩ := mem_iUnion.mp hz
    obtain ⟨hlt, hc⟩ := mem_iUnion.mp hm
    obtain ⟨c, w, rfl⟩ := mem_iUnion.mp hc
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hEq | hlt
    · subst m
      change g (characteristic D n c (interiorInclusion n w)) ∈ A
      rw [← h.apply_one _, he]
      exact hend _ _
    · have hz' : interiorMap D m c w ∈ skeletonLT D n :=
        mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hlt, mem_iUnion.mpr ⟨c, ⟨w, rfl⟩⟩⟩⟩
      rw [← h.apply_one _, h.eq_fst 1 (Or.inr hz')]
      exact hf (Or.inr hz')

/-- Compress the first `n` skeleta by stationary homotopies on the
previous skeleton, keeping the selected subcomplex fixed. -/
theorem compressSkeleta {D Y : Type u} [TopologicalSpace D] [TopologicalSpace Y]
    [CWStructure D] (B : Subcomplex D) (A : Set Y) (f : C(D, Y))
    (hf : MapsTo f B.carrier A) (n : ℕ) (h : ∀ k < n, RelativeDiskCondition k A) :
    ∃ g : C(D, Y), MapsTo g (B.carrier ∪ skeletonLT D n) A ∧
      Nonempty (f.HomotopyRel g B.carrier) := by
  induction n with
  | zero =>
    exact ⟨f, by simpa [skeletonLT], ⟨ContinuousMap.HomotopyRel.refl _ _⟩⟩
  | succ n ih =>
    obtain ⟨g, hg, ⟨H⟩⟩ := ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))
    obtain ⟨g', hg', ⟨H'⟩⟩ := compressOneSkeleton B A n g hg (h n (Nat.lt_succ_self n))
    have h' : g.HomotopyRel g' B.carrier := { H' with prop' := fun t _ hz ↦ H'.eq_fst t (Or.inl hz) }
    exact ⟨g', hg', ⟨H.trans h'⟩⟩

/-- The lower relative groups give disk compression with the entire
boundary fixed. In dimensions zero and one, paths and simple connectivity
supply the compression directly. -/
theorem diskCompression_of_lowerRelativePi (P : SpacePair.{u}) [SimplyConnectedSpace P.sub]
    [SimplyConnectedSpace P.space] (a₀ : P.sub) (n : ℕ)
    (h : ∀ (k : ℕ) (_ : k < n), Subsingleton (RelativePi k a₀))
    (j : ℕ) (hj : j < n + 2) :
    RelativeDiskCondition j P.subspace := by
  cases j with
  | zero =>
    apply P202.Topology.diskReplacement_zero P.space P.subspace
    have : Nonempty (PiZero P.sub) := (pathConnectedSpace_iff_zerothHomotopy.mp inferInstance).1
    exact (Function.bijective_of_subsingleton' _).2
  | succ j =>
    cases j with
    | zero =>
      intro f
      let a : P.sub := ⟨f.val (P202.Topology.DiskOne.ofInterval 0),
        f.property _ P202.Topology.DiskOne.boundary_zero⟩
      let b : P.sub := ⟨f.val (P202.Topology.DiskOne.ofInterval 1),
        f.property _ P202.Topology.DiskOne.boundary_one⟩
      let p : Path a.val b.val := ⟨f.val.comp P202.Topology.DiskOne.ofInterval, rfl, rfl⟩
      let q := PathConnectedSpace.somePath a b
      obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p (q.map continuous_subtype_val)
      refine ⟨q.toContinuousMap.comp P202.Topology.DiskOne.toInterval, ⟨{
        toFun := fun a ↦ H (a.1, P202.Topology.DiskOne.toInterval a.2)
        continuous_toFun := H.continuous.comp
          (continuous_fst.prodMk (P202.Topology.DiskOne.toInterval.continuous.comp continuous_snd))
        map_zero_left := ?_
        map_one_left := fun z ↦ H.apply_one _
        prop' := ?_ }⟩⟩
      · intro z
        change H (0, P202.Topology.DiskOne.toInterval z) = f.val z
        rw [H.apply_zero]
        change f.val (P202.Topology.DiskOne.ofInterval (P202.Topology.DiskOne.toInterval z)) = f.val z
        rw [P202.Topology.DiskOne.ofInterval_toInterval]
      · intro t z hz
        change H (t, P202.Topology.DiskOne.toInterval z) = f.val z
        rw [H.eq_fst _ ((P202.Topology.DiskOne.boundary_iff _).mp hz)]
        change f.val (P202.Topology.DiskOne.ofInterval (P202.Topology.DiskOne.toInterval z)) = f.val z
        rw [P202.Topology.DiskOne.ofInterval_toInterval]
    | succ j =>
      intro f
      have hlt : j < n := by omega
      have base_inj : Function.Injective (P202Specs.Topology.higherInduced j (pointedInclusion a₀)) := by
        have hi := higherMap_injective_of_fiber (pointedInclusion a₀) j (h j hlt)
        intro z w hzw
        apply MulOpposite.unop_injective
        exact hi (congrArg MulOpposite.unop hzw)
      have base_surj : Function.Surjective
          (P202Specs.Topology.higherInduced (j + 1) (pointedInclusion a₀)) := by
        intro z
        obtain ⟨w, hw⟩ := higherMap_surjective_of_fiber (pointedInclusion a₀) j (h j hlt) z.unop
        exact ⟨MulOpposite.op w, congrArg MulOpposite.op hw⟩
      have hinj (a : P.sub) : Function.Injective
          (P202Specs.Topology.higherInduced j (pointedInclusion a)) := by
        obtain ⟨eX, eY, he⟩ := higherInduced_basepoint_square P.inclusion.hom j
          (PathConnectedSpace.somePath a₀ a)
        intro v w hvw
        apply eX.symm.injective
        apply base_inj
        apply eY.injective
        change ∀ z, eY (P202Specs.Topology.higherInduced j (pointedInclusion a₀) z) =
          P202Specs.Topology.higherInduced j (pointedInclusion a) (eX z) at he
        rwa [he, he, eX.apply_symm_apply, eX.apply_symm_apply]
      have hsurj (a : P.sub) : Function.Surjective
          (P202Specs.Topology.higherInduced (j + 1) (pointedInclusion a)) := by
        obtain ⟨eX, eY, he⟩ := higherInduced_basepoint_square P.inclusion.hom (j + 1)
          (PathConnectedSpace.somePath a₀ a)
        intro z
        obtain ⟨w, hw⟩ := base_surj (eY.symm z)
        refine ⟨eX w, ?_⟩
        exact (he w).symm.trans ((congrArg eY hw).trans (eY.apply_symm_apply z))
      obtain ⟨g, hg⟩ := P202.Topology.diskBoundaryFilling P.space P.subspace j hinj f
      exact P202.Topology.diskFillingCorrection P.space P.subspace j hsurj f g hg

end SkeletonCompression

section SingularDelta

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Opposite HomologicalComplex
open P202Specs.Topology (RelativeDiskCondition)
open P202Specs.SingularChains P202Specs.RelativeParametrizations
open P202.SimplicialComparison

@[reducible] private def singularDelta (X : TopCat.{u}) : DeltaComplex.{u} where
  Simplex := Simplex X
  face a s := (TopCat.toSSet.obj X).map (SimplexCategory.mkHom a.toOrderHom).op s
  face_id n s := by
    have hi : SimplexCategory.mkHom (OrderEmbedding.id (Fin (n + 1))).toOrderHom =
        𝟙 ⦋n⦌ := rfl
    rw [hi, op_id]
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj X).map_id (op ⦋n⦌)) s
  face_comp a b s := by
    change ((TopCat.toSSet.obj X).map (SimplexCategory.mkHom a.toOrderHom).op)
      (((TopCat.toSSet.obj X).map (SimplexCategory.mkHom b.toOrderHom).op) s) = _
    rw [← comp_apply, ← Functor.map_comp]
    rfl

private def singularEvaluation (X : TopCat.{u}) : TopCat.of (singularDelta X).Realization ⟶ X := by
  let D := singularDelta X
  let ev (p : D.SimplexSum) : X := simplexEquiv X p.1 p.2.1 p.2.2
  have h (p q : D.SimplexSum) (hpq : D.faceSetoid.r p q) : ev p = ev q := by
    induction hpq with
    | rel _ _ h =>
      cases h with
      | face a s t =>
        exact TopCat.toSSetObjEquiv_naturality_apply (SimplexCategory.mkHom a.toOrderHom) s t
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  exact TopCat.ofHom ⟨Quotient.lift ev h, by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    apply continuous_sigma_iff.mpr
    intro n
    apply continuous_sigma_iff.mpr
    intro s
    exact (simplexEquiv X n s).continuous⟩

private def singularDeltaSubcomplex (P : SpacePair.{u}) : DeltaSubcomplex (singularDelta P.space) where
  selected n := {s | InSubspace P n s}
  face_closed {m n} a s hs t :=
    (TopCat.toSSetObjEquiv_naturality_apply (SimplexCategory.mkHom a.toOrderHom) s t).symm ▸
      hs (orderedAffineFace a t)

private abbrev singularDeltaPair (P : SpacePair.{u}) : SpacePair.{u} :=
  ⟨TopCat.of (singularDelta P.space).Realization, (singularDeltaSubcomplex P).carrier⟩

private def singularPairEvaluation (P : SpacePair.{u}) : singularDeltaPair P ⟶ P :=
  ⟨singularEvaluation P.space, by
    rintro _ ⟨n, s, hs, t, rfl⟩
    exact hs t⟩

private theorem singularEvaluation_gen (X : TopCat.{u}) (n : ℕ) (s : (singularDelta X).Simplex n) :
    ((TopCat.toSSet.map (singularEvaluation X)).app (op ⦋n⦌))
      (deltaSingularSimplex (singularDelta X) n s) = s := by
  apply (simplexEquiv X n).injective
  rw [P202.SingularChains.simplexEquiv_postcomp]
  exact ContinuousMap.ext (fun z ↦ by
    have hz := Equiv.apply_symm_apply
      (simplexEquiv (TopCat.of (singularDelta X).Realization) n)
      (deltaParametrization (singularDelta X) n s)
    exact congrArg (fun f : C(StandardSimplex n, (singularDelta X).Realization) ↦
      singularEvaluation X (f z)) hz)

private theorem singularDelta_eval_chain (P : SpacePair.{u})
    (F : P202Specs.SimplicialComparison.DeltaComparisonData ℤ ℤ
      (singularDelta P.space) (singularDeltaSubcomplex P)) :
    IsIso (F.relative ≫ singularPairMap ℤ ℤ (singularDeltaPair P).subspace
      P.subspace (singularEvaluation P.space) (fun _ hx ↦ (singularPairEvaluation P).mapsTo hx)) := by
  let D := singularDelta P.space
  let B := singularDeltaSubcomplex P
  let S := singularDeltaPair P
  let e := singularEvaluation P.space
  let T := singularPairMap ℤ ℤ S.subspace P.subspace e (fun _ hx ↦ (singularPairEvaluation P).mapsTo hx)
  change IsIso (F.relative ≫ T)
  suffices ∀ n, IsIso ((F.relative ≫ T).f n) by
    haveI := this
    exact HomologicalComplex.Hom.isIso_of_components _
  intro n
  have heval (x : DeltaChains ℤ D n) :
      (chainMap ℤ ℤ e).f n (deltaParametrizationLinear ℤ ℤ D n x) = x := by
    change (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map e).app (op ⦋n⦌))
      (Finsupp.lmapDomain ℤ ℤ (deltaSingularSimplex D n) x)) = x
    have hcomp : ((TopCat.toSSet.map e).app (op ⦋n⦌)) ∘ deltaSingularSimplex D n =
        id := funext (singularEvaluation_gen P.space n)
    exact congrArg (fun l : DeltaChains ℤ D n →ₗ[ℤ] DeltaChains ℤ D n ↦ l x)
      ((Finsupp.lmapDomain_comp ℤ ℤ _ _).symm.trans
        ((congrArg (Finsupp.lmapDomain ℤ ℤ) hcomp).trans (Finsupp.lmapDomain_id ℤ ℤ)))
  have hEq : (F.relative ≫ T).f n = 𝟙 ((deltaRelativeComplex ℤ ℤ D B).X n) := by
    apply ModuleCat.hom_ext
    ext1 x
    obtain ⟨c, rfl⟩ := ((deltaSelection ℤ ℤ D B).module n).mkQ_surjective x
    change (T.f n).hom ((F.relative.f n).hom (((deltaSelection ℤ ℤ D B).module n).mkQ c)) = _
    rw [F.relative_formula]
    change ((singularSelection ℤ ℤ P.space P.subspace).module n).mkQ
      ((chainMap ℤ ℤ e).f n (deltaParametrizationLinear ℤ ℤ D n c)) = _
    exact congrArg ((singularSelection ℤ ℤ P.space P.subspace).module n).mkQ
      (heval (show DeltaChains ℤ D n from c))
  exact hEq.symm ▸ (Iso.refl _).isIso_hom

private theorem deltaCWCharts (D : DeltaComplex.{u}) (B : DeltaSubcomplex D) :
    ∃ C : CWStructure D.Realization,
      letI := C
      ∃ A : Subcomplex D.Realization, A.carrier = B.carrier ∧
        ∀ n s t, D.simplexChart n s t ∈ skeletonLT D.Realization (n + 1) := by
  obtain ⟨C, index, charts⟩ := P202.Topology.deltaRealizationCW D
  letI := C
  let cells (n : ℕ) : Set (Cell D.Realization n) := fun c ↦ index n c ∈ B.selected n
  let W := ⋃ (n : ℕ) (c : cells n), openCell D.Realization n c.val
  have hW : W = B.carrier := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      obtain ⟨c, hc⟩ := mem_iUnion.mp hn
      rw [(charts n c.val).1] at hc
      obtain ⟨t, _, rfl⟩ := hc
      exact ⟨n, index n c.val, c.property, t, rfl⟩
    · rintro _ ⟨n, s, hs, t, rfl⟩
      obtain ⟨j, _, a, z, hz, hzt⟩ := P202.Topology.DeltaSupport.exists_interior_face t
      let label := D.face a s
      let c : cells j := ⟨(index j).symm label, by
        change index j ((index j).symm label) ∈ B.selected j
        rw [Equiv.apply_symm_apply]
        exact B.face_closed a s hs⟩
      have hx : D.simplexChart n s t ∈ openCell D.Realization j c.val := by
        rw [(charts j c.val).1]
        refine ⟨z, hz, ?_⟩
        change D.simplexChart j (index j ((index j).symm label)) z = _
        rw [Equiv.apply_symm_apply]
        exact (P202.Topology.deltaFaceCompatibility D a s z).trans
          (congrArg (D.simplexChart n s) hzt)
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨c, hx⟩⟩
  have hc : IsClosed W := hW ▸ by
    rw [← deltaSubcomplexRealization_range D B]
    exact (deltaSubcomplexRealization_isClosedEmbedding D B).isClosed_range
  let A : Subcomplex D.Realization :=
    ⟨cells, fun n c h ↦ closure_minimal
      (fun x hx ↦ mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨c, h⟩, hx⟩⟩) hc⟩
  refine ⟨C, A, hW, ?_⟩
  intro n s t
  let c := (index n).symm s
  obtain ⟨e, he⟩ := (charts n c).2
  apply P202.Topology.CellularApproximation.closedCell_subset_skeletonLT n c
  refine ⟨e.symm t, ?_⟩
  change characteristic D.Realization n c (e.symm t) = _
  rw [show (characteristic D.Realization n c : Disk n → D.Realization) (e.symm t) =
    D.simplexChart n (index n c) (e (e.symm t)) from congrFun he (e.symm t)]
  rw [e.apply_symm_apply]
  simp [c]

private theorem homologyMap_zero_of_component_zero
    {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L) (j : ℕ)
    (hz : f.f j = 0) : homologyMap f j = 0 := by
  have hc : cyclesMap f j = 0 := by
    apply (cancel_mono (L.iCycles j)).mp
    rw [cyclesMap_i, hz, comp_zero, zero_comp]
  apply (cancel_epi (K.homologyπ j)).mp
  rw [homologyπ_naturality, hc, zero_comp, comp_zero]

private abbrev supportedRelativeComplex (P : SpacePair.{u}) :=
  singularRelativeComplex ℤ ℤ P.space P.subspace

private abbrev supportedRelativeMap {P Q : SpacePair.{u}} (f : P ⟶ Q) :
    supportedRelativeComplex P ⟶ supportedRelativeComplex Q :=
  singularPairMap ℤ ℤ P.subspace Q.subspace f.map (fun _ hx ↦ f.mapsTo hx)

private def supportedRelativeHomologyIso (P : SpacePair.{u}) (j : ℕ) :
    H P (j : ℤ) ≅ (supportedRelativeComplex P).homology j :=
  P202.Homology.CoefficientExtension.ordinaryRelativeHomologyIso ℤ ℤ P j ≪≫
    (HomologicalComplex.homologyFunctor _ _ j).mapIso (singularRelativeIso ℤ ℤ P.space P.subspace)

private theorem supportedRelativeHomologyIso_natural {P Q : SpacePair.{u}} (f : P ⟶ Q)
    (j : ℕ) :
    (relativeIntegralHomology (j : ℤ)).map f ≫ (supportedRelativeHomologyIso Q j).hom =
      (supportedRelativeHomologyIso P j).hom ≫ homologyMap (supportedRelativeMap f) j := by
  let aP := P202.Homology.CoefficientExtension.ordinaryRelativeHomologyIso ℤ ℤ P j
  let aQ := P202.Homology.CoefficientExtension.ordinaryRelativeHomologyIso ℤ ℤ Q j
  let bP := (singularRelativeIso ℤ ℤ P.space P.subspace).hom
  let bQ := (singularRelativeIso ℤ ℤ Q.space Q.subspace).hom
  let f₀ := relativeMap (chainFunctor ℤ ℤ) f
  change homologyMap (relativeMap integralChains f) (j : ℤ) ≫
      (aQ.hom ≫ homologyMap bQ j) =
    (aP.hom ≫ homologyMap bP j) ≫ homologyMap (supportedRelativeMap f) j
  have h₁ : homologyMap (relativeMap integralChains f) (j : ℤ) ≫ aQ.hom =
      aP.hom ≫ homologyMap f₀ j :=
    P202.Homology.CoefficientExtension.ordinaryRelativeHomologyIso_natural ℤ ℤ f j
  have h₂ : f₀ ≫ bQ = bP ≫ supportedRelativeMap f :=
    singularRelativeIso_natural ℤ ℤ P.subspace Q.subspace f.map (fun _ hx ↦ f.mapsTo hx)
  have h₃ : homologyMap f₀ j ≫ homologyMap bQ j =
      homologyMap bP j ≫ homologyMap (supportedRelativeMap f) j := by
    rw [← homologyMap_comp, ← homologyMap_comp, h₂]
  rw [← Category.assoc, h₁, Category.assoc, h₃, Category.assoc]

private theorem compressedSingularEvaluation (P : SpacePair.{u}) (N : ℕ)
    (hc : ∀ k < N, RelativeDiskCondition k P.subspace) :
    ∃ g : singularDeltaPair P ⟶ P,
      Nonempty (P202Specs.PrismHomotopy.PairHomotopy (singularPairEvaluation P) g) ∧
      ∀ n < N, ∀ s t, g.map ((singularDelta P.space).simplexChart n s t) ∈ P.subspace := by
  let D := singularDelta P.space
  let B := singularDeltaSubcomplex P
  let S := singularDeltaPair P
  let f := singularPairEvaluation P
  obtain ⟨C, A, hA, hchart⟩ := deltaCWCharts D B
  letI := C
  have hm : MapsTo f.map A.carrier P.subspace := by
    rw [hA]
    exact f.mapsTo
  obtain ⟨g₀, hg₀, ⟨J⟩⟩ := compressSkeleta A P.subspace f.map.hom hm N hc
  let g : S ⟶ P := ⟨TopCat.ofHom g₀, fun x hx ↦ hg₀ (Or.inl (hA.symm ▸ hx))⟩
  let T : P202Specs.PrismHomotopy.PairHomotopy f g :=
    ⟨J.toHomotopy, fun t z ↦ by
      change J (t, z.val) ∈ P.subspace
      rw [J.eq_fst t (show z.val ∈ A.carrier by rw [hA]; exact z.property)]
      exact f.mapsTo z.property⟩
  exact ⟨g, ⟨T⟩, fun n hn s t ↦
    hg₀ (Or.inr (P202.Topology.skeletonLT_mono (Nat.succ_le_of_lt hn) (hchart n s t)))⟩

private theorem supportedRelativeMap_homotopic {S P : SpacePair.{u}} {f g : S ⟶ P}
    (T : P202Specs.PrismHomotopy.PairHomotopy f g) (j : ℕ) :
    homologyMap (supportedRelativeMap f) j = homologyMap (supportedRelativeMap g) j := by
  let R := P202Specs.SingularChains.chainFunctor ℤ ℤ
  let Iₛ := singularRelativeIso ℤ ℤ S.space S.subspace
  let Iₚ := singularRelativeIso ℤ ℤ P.space P.subspace
  have hn (b : S ⟶ P) :
      relativeMap R b ≫ Iₚ.hom = Iₛ.hom ≫ supportedRelativeMap b :=
    singularRelativeIso_natural ℤ ℤ S.subspace P.subspace b.map (fun _ hx ↦ b.mapsTo hx)
  let J := P202.PrismHomotopy.quotientPrism R
    (P202.PrismHomotopy.chainPrism ℤ ℤ T.homotopy)
    (P202.PrismHomotopy.chainPrism ℤ ℤ (P202.PrismHomotopy.restrictHomotopy T))
    (P202.PrismHomotopy.chainPrism_subspace ℤ ℤ T)
  have h (b : S ⟶ P) :
      homologyMap (relativeMap R b) j ≫ homologyMap Iₚ.hom j =
        homologyMap Iₛ.hom j ≫ homologyMap (supportedRelativeMap b) j := by
    simpa only [homologyMap_comp] using congrArg (fun g ↦ homologyMap g j) (hn b)
  haveI : Epi (homologyMap Iₛ.hom j) :=
    ((HomologicalComplex.homologyFunctor _ _ j).mapIso Iₛ).isIso_hom.epi_of_iso _
  apply (cancel_epi (homologyMap Iₛ.hom j)).mp
  rw [← h f, ← h g, J.homologyMap_eq]

private theorem supportedRelativeMap_homologyIso_of_homotopic
    {S P : SpacePair.{u}} {f g : S ⟶ P}
    (T : P202Specs.PrismHomotopy.PairHomotopy f g)
    {K : ChainComplex (ModuleCat.{u} ℤ) ℕ} (e : K ⟶ supportedRelativeComplex S)
    (hIso : IsIso (e ≫ supportedRelativeMap f)) (j : ℕ) :
    IsIso (homologyMap (e ≫ supportedRelativeMap g) j) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) j
  have hf : IsIso (homologyMap (e ≫ supportedRelativeMap f) j) :=
    (F.mapIso (asIso (e ≫ supportedRelativeMap f))).isIso_hom
  have h : homologyMap (e ≫ supportedRelativeMap f) j =
      homologyMap (e ≫ supportedRelativeMap g) j := by
    rw [homologyMap_comp, homologyMap_comp, supportedRelativeMap_homotopic T j]
  exact h ▸ hf

/-- Relative singular homology vanishes in any degree through which disks
can be compressed into the subspace. Evaluation from the realization of
the singular simplices recovers the singular relative chains on generators. -/
theorem relativeHomology_isZero_of_diskCompression (P : SpacePair.{u}) (j : ℕ)
    (hc : ∀ k < j + 1, RelativeDiskCondition k P.subspace) :
    IsZero (H P (j : ℤ)) := by
  let D := singularDelta P.space
  let B := singularDeltaSubcomplex P
  let S := singularDeltaPair P
  obtain ⟨g, ⟨T⟩, hg⟩ := compressedSingularEvaluation P (j + 1) hc
  obtain ⟨F⟩ := deltaComparisonData_nonempty ℤ ℤ D B
  let sg := supportedRelativeMap g
  have hiso : IsIso (homologyMap (F.relative ≫ sg) j) :=
    supportedRelativeMap_homologyIso_of_homotopic T F.relative (singularDelta_eval_chain P F) j
  have hzero : (F.relative ≫ sg).f j = 0 := by
    apply ModuleCat.hom_ext
    ext1 z
    obtain ⟨c, rfl⟩ := ((deltaSelection ℤ ℤ D B).module j).mkQ_surjective z
    change (sg.f j).hom ((F.relative.f j).hom (((deltaSelection ℤ ℤ D B).module j).mkQ c)) = 0
    rw [F.relative_formula]
    change ((singularSelection ℤ ℤ P.space P.subspace).module j).mkQ
      ((chainMap ℤ ℤ g.map).f j (deltaParametrizationLinear ℤ ℤ D j c)) = 0
    let Q := (singularSelection ℤ ℤ P.space P.subspace).module j
    let L : DeltaChains ℤ D j →ₗ[ℤ] (Chains ℤ P.space j ⧸ Q) :=
      Q.mkQ.comp (((chainMap ℤ ℤ g.map).f j).hom.comp (deltaParametrizationLinear ℤ ℤ D j))
    have hL : L = 0 := by
      apply Finsupp.lhom_ext
      intro s m
      change Q.mkQ ((chainMap ℤ ℤ g.map).f j
        (deltaParametrizationLinear ℤ ℤ D j (Finsupp.single s m))) = 0
      rw [deltaParametrizationLinear, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        P202.SingularChains.chainMap_single]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply Finsupp.single_mem_supported
      intro t
      change simplexEquiv P.space j
        (((TopCat.toSSet.map g.map).app (op ⦋j⦌)) (deltaSingularSimplex D j s)) t ∈ P.subspace
      rw [P202.SingularChains.simplexEquiv_postcomp]
      change g.map (simplexEquiv S.space j (deltaSingularSimplex D j s) t) ∈ P.subspace
      have hs : simplexEquiv S.space j (deltaSingularSimplex D j s) =
          deltaParametrization D j s := Equiv.apply_symm_apply _ _
      rw [hs]
      exact hg j (Nat.lt_succ_self j) s t
    exact congrArg (fun l : DeltaChains ℤ D j →ₗ[ℤ] (Chains ℤ P.space j ⧸ Q) ↦ l c) hL
  have hz : IsZero ((singularRelativeComplex ℤ ℤ P.space P.subspace).homology j) := by
    have h := homologyMap_zero_of_component_zero _ _ hzero
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (homologyMap (F.relative ≫ sg) j)]
    simp [h]
  exact (singularRelativeHomologyIso ℤ ℤ P.space P.subspace j).isZero_iff.mpr hz

private abbrev liftedSimplexPair := RelativeSimplexBoundarySpec.simplexPair

private def referenceSimplexIso (d : ℕ) :
    referenceDiskPair.{u} d ≅ liftedSimplexPair.{u} d := by
  let e := Classical.choose (P202.Topology.diskSimplexParametrization d)
  have he := Classical.choose_spec (P202.Topology.diskSimplexParametrization d)
  let e' : (referenceDiskPair.{u} d).space ≃ₜ (liftedSimplexPair.{u} d).space :=
    Homeomorph.ulift.trans (e.trans Homeomorph.ulift.symm)
  apply P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ e'
  intro z
  change ‖z.down.val‖ = 1 ↔ e z.down ∉ standardSimplexInterior d
  rw [← not_iff_not, not_not, he]
  have hz := z.down.property
  change dist z.down.val 0 ≤ 1 at hz
  rw [dist_zero_right] at hz
  exact ⟨lt_of_le_of_ne hz, ne_of_lt⟩

private def liftedAffineSimplex (d : ℕ) : Simplex (liftedSimplexPair.{u} d).space d :=
  (simplexEquiv _ d).symm ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩

private theorem liftedAffineSimplex_isCycle (j : ℕ) :
    let L := liftedSimplexPair.{u} (j + 1)
    let K := supportedRelativeComplex L
    K.d (j + 1) j (((singularSelection ℤ ℤ L.space L.subspace).module (j + 1)).mkQ
      (Finsupp.single (liftedAffineSimplex (j + 1)) 1)) = 0 := by
  let L := liftedSimplexPair.{u} (j + 1)
  let Q := singularSelection ℤ ℤ L.space L.subspace
  change ((Q.quotient).d (j + 1) j)
    ((Q.module (j + 1)).mkQ (Finsupp.single (liftedAffineSimplex (j + 1)) 1)) = 0
  have hd : (Q.quotient).d (j + 1) j = ModuleCat.ofHom (Q.quotientBoundary j) :=
    by simp only [ChainSelection.quotient, ChainComplex.of_d]
  rw [hd]
  change (Q.module j).mkQ
    (boundary ℤ ℤ L.space j (Finsupp.single (liftedAffineSimplex (j + 1)) 1)) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [P202.SingularChains.boundary_single]
  apply Submodule.sum_mem
  intro i _
  apply zsmul_mem
  apply Finsupp.single_mem_supported
  intro t
  rw [P202.SingularChains.simplexEquiv_face]
  have e : simplexEquiv L.space (j + 1) (liftedAffineSimplex (j + 1)) =
      ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩ := Equiv.apply_symm_apply _ _
  rw [e]
  change orderedAffineFace i.succAboveOrderEmb t ∉ standardSimplexInterior (j + 1)
  exact P202.Topology.DeltaBoundary.properFace_mem_boundary (Nat.lt_succ_self j) _ _

private def liftedAffineCycle (j : ℕ) :
    (supportedRelativeComplex (liftedSimplexPair.{u} (j + 1))).cycles (j + 1) := by
  let L := liftedSimplexPair.{u} (j + 1)
  let Q := singularSelection ℤ ℤ L.space L.subspace
  exact (supportedRelativeComplex L).cyclesMk
    ((Q.module (j + 1)).mkQ (Finsupp.single (liftedAffineSimplex (j + 1)) 1))
    j (by simp) (liftedAffineSimplex_isCycle j)

private def chartDisk {P : SpacePair.{u}} {d : ℕ} (g : singularDeltaPair P ⟶ P)
    (hg : ∀ n < d, ∀ s t, g.map ((singularDelta P.space).simplexChart n s t) ∈ P.subspace)
    (s : (singularDelta P.space).Simplex d) : liftedSimplexPair.{u} d ⟶ P :=
  ⟨TopCat.ofHom (g.map.hom.comp ((deltaParametrization _ d s).comp
    ⟨ULift.down, Homeomorph.ulift.continuous⟩)), by
    intro z hz
    obtain ⟨n, hn, t, p, _, he⟩ :=
      P202.Topology.deltaBoundaryInteriorCover (singularDelta P.space) d s z.down hz
    change g.map ((singularDelta P.space).simplexChart d s z.down) ∈ P.subspace
    rw [← he]
    exact hg n hn t p⟩

private theorem chartDisk_pushes_affine {P : SpacePair.{u}} {d : ℕ}
    (g : singularDeltaPair P ⟶ P)
    (hg : ∀ n < d, ∀ s t, g.map ((singularDelta P.space).simplexChart n s t) ∈ P.subspace)
    (s : (singularDelta P.space).Simplex d) :
    (TopCat.toSSet.map (chartDisk g hg s).map).app (op ⦋d⦌) (liftedAffineSimplex d) =
      (TopCat.toSSet.map g.map).app (op ⦋d⦌) (deltaSingularSimplex (singularDelta P.space) d s) := by
  apply (simplexEquiv P.space d).injective
  rw [P202.SingularChains.simplexEquiv_postcomp, P202.SingularChains.simplexEquiv_postcomp]
  change (chartDisk g hg s).map.hom.comp
      ((simplexEquiv _ d) ((simplexEquiv _ d).symm _)) =
    g.map.hom.comp ((simplexEquiv _ d) ((simplexEquiv _ d).symm _))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext t
  rfl

set_option maxHeartbeats 800000 in
/-- After compression below a positive degree, classes in that degree are
generated by images from the oriented disk pair. -/
theorem relativeHomology_generated_by_disks (P : SpacePair.{u}) (j : ℕ)
    (hc : ∀ k < j + 1, RelativeDiskCondition k P.subspace)
    (o : ℤ ≃ₗ[ℤ] H (referenceDiskPair.{u} (j + 1)) ((j + 1 : ℕ) : ℤ)) :
    Submodule.span ℤ (Set.range (fun f : referenceDiskPair.{u} (j + 1) ⟶ P ↦
      (relativeIntegralHomology ((j + 1 : ℕ) : ℤ)).map f (o 1))) = ⊤ := by
  let d := j + 1
  let D := singularDelta P.space
  let B := singularDeltaSubcomplex P
  let L := liftedSimplexPair.{u} d
  let P₀ := referenceDiskPair.{u} d
  let B₀ := (deltaSelection ℤ ℤ D B).module d
  let Q := (singularSelection ℤ ℤ P.space P.subspace).module d
  let K := supportedRelativeComplex P
  let U := relativeIntegralHomology (d : ℤ)
  let E := supportedRelativeHomologyIso P d
  let M := Submodule.span ℤ (Set.range (fun f : P₀ ⟶ P ↦ U.map f (o 1)))
  obtain ⟨g, ⟨T⟩, hg⟩ := compressedSingularEvaluation P d hc
  obtain ⟨F⟩ := deltaComparisonData_nonempty ℤ ℤ D B
  let G := F.relative ≫ supportedRelativeMap g
  have hG : IsIso (homologyMap G d) :=
    supportedRelativeMap_homologyIso_of_homotopic T F.relative (singularDelta_eval_chain P F) d
  let disk (s : D.Simplex d) : L ⟶ P := chartDisk g hg s
  let v (s : D.Simplex d) : K.cycles d :=
    cyclesMap (supportedRelativeMap (disk s)) d (liftedAffineCycle j)
  let l : DeltaChains ℤ D d →ₗ[ℤ] K.cycles d :=
    Finsupp.linearCombination ℤ v
  have hl (c : DeltaChains ℤ D d) : K.iCycles d (l c) = G.f d (B₀.mkQ c) := by
    let μ : DeltaChains ℤ D d →ₗ[ℤ] K.X d := (K.iCycles d).hom.comp l
    let ν : DeltaChains ℤ D d →ₗ[ℤ] K.X d := (G.f d).hom.comp B₀.mkQ
    have hμ : μ = ν := by
      apply Finsupp.lhom_ext
      intro s m
      change K.iCycles d (l (Finsupp.single s m)) = G.f d (B₀.mkQ (Finsupp.single s m))
      have hleft : l (Finsupp.single s m) = m • v s :=
        (Finsupp.linearCombination_single ℤ (v := v) m s).trans (int_smul_eq_zsmul _ _ _)
      rw [hleft, map_zsmul]
      have hi := ConcreteCategory.congr_hom (cyclesMap_i (supportedRelativeMap (disk s)) d)
        (liftedAffineCycle j)
      change K.iCycles d (v s) =
        (supportedRelativeMap (disk s)).f d
          ((supportedRelativeComplex L).iCycles d (liftedAffineCycle j)) at hi
      rw [hi]
      have hv : (supportedRelativeComplex L).iCycles d (liftedAffineCycle j) =
          ((singularSelection ℤ ℤ L.space L.subspace).module d).mkQ
            (Finsupp.single (liftedAffineSimplex d) 1) := by
        let v₀ := ((singularSelection ℤ ℤ L.space L.subspace).module d).mkQ
          (Finsupp.single (liftedAffineSimplex d) 1)
        exact HomologicalComplex.i_cyclesMk (supportedRelativeComplex L) v₀ j
          (by simp [d]) (liftedAffineSimplex_isCycle j)
      rw [hv]
      change m • Q.mkQ ((chainMap ℤ ℤ (disk s).map).f d
          (Finsupp.single (liftedAffineSimplex d) 1)) =
        (supportedRelativeMap g).f d (F.relative.f d (B₀.mkQ (Finsupp.single s m)))
      rw [F.relative_formula]
      change m • Q.mkQ ((chainMap ℤ ℤ (disk s).map).f d
          (Finsupp.single (liftedAffineSimplex d) 1)) =
        Q.mkQ ((chainMap ℤ ℤ g.map).f d (deltaParametrizationLinear ℤ ℤ D d (Finsupp.single s m)))
      rw [P202.SingularChains.chainMap_single, chartDisk_pushes_affine, deltaParametrizationLinear,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, P202.SingularChains.chainMap_single,
        ← map_zsmul, Finsupp.smul_single]
      rw [Int.zsmul_eq_mul, mul_one]
    exact congrArg (fun f : DeltaChains ℤ D d →ₗ[ℤ] K.X d ↦ f c) hμ
  have hmem (s : D.Simplex d) : E.inv (K.homologyπ d (v s)) ∈ M := by
    let z := (supportedRelativeComplex L).homologyπ d (liftedAffineCycle j)
    let w := (supportedRelativeHomologyIso L d).inv z
    let i := (referenceSimplexIso.{u} d).hom
    let y := ((U.mapIso (referenceSimplexIso d)).inv) w
    have hn := ConcreteCategory.congr_hom (supportedRelativeHomologyIso_natural (disk s) d) w
    change E.hom (U.map (disk s) w) =
      homologyMap (supportedRelativeMap (disk s)) d ((supportedRelativeHomologyIso L d).hom w) at hn
    rw [Iso.inv_hom_id_apply] at hn
    have hp := ConcreteCategory.congr_hom (homologyπ_naturality (supportedRelativeMap (disk s)) d)
      (liftedAffineCycle j)
    change homologyMap (supportedRelativeMap (disk s)) d z = K.homologyπ d (v s) at hp
    have eq : E.inv (K.homologyπ d (v s)) = U.map (i ≫ disk s) y := by
      rw [← hp, ← hn, E.hom_inv_id_apply, Functor.map_comp, ModuleCat.comp_apply]
      have he := (U.mapIso (referenceSimplexIso d)).inv_hom_id_apply w
      exact congrArg (U.map (disk s)) he.symm
    rw [eq]
    obtain ⟨m, hm⟩ := o.surjective y
    have hm' : y = m • o 1 := hm.symm.trans (by
      have he := map_zsmul o.toAddEquiv m (1 : ℤ)
      change o (m • (1 : ℤ)) = m • o 1 at he
      simpa only [Int.zsmul_eq_mul, mul_one] using he)
    rw [hm', map_zsmul]
    exact M.toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨i ≫ disk s, rfl⟩) _
  apply top_unique
  intro x _
  change x ∈ M
  obtain ⟨h, hh⟩ := (ModuleCat.epi_iff_surjective (homologyMap G d)).mp inferInstance (E.hom x)
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (_ : _ ⟶ _)).mp
    (inferInstance : Epi ((deltaRelativeComplex ℤ ℤ D B).homologyπ d)) h
  obtain ⟨b', hb'⟩ := B₀.mkQ_surjective ((deltaRelativeComplex ℤ ℤ D B).iCycles d c)
  let b : DeltaChains ℤ D d := b'
  have hb : B₀.mkQ b = (deltaRelativeComplex ℤ ℤ D B).iCycles d c := hb'
  have eq : l b = cyclesMap G d c := by
    apply (ModuleCat.mono_iff_injective (K.iCycles d)).mp inferInstance
    rw [hl, hb]
    exact (ConcreteCategory.congr_hom (cyclesMap_i G d) c).symm
  have hh' : K.homologyπ d (l b) = E.hom x := by
    rw [eq]
    exact (ConcreteCategory.congr_hom (homologyπ_naturality G d) c).symm.trans hh
  have h' : x = E.inv (K.homologyπ d (l b)) := by
    rw [hh', E.hom_inv_id_apply]
  rw [h']
  let m : DeltaChains ℤ D d →ₗ[ℤ] H P (d : ℤ) :=
    E.inv.hom.comp ((K.homologyπ d).hom.comp l)
  change m b ∈ M
  refine P202Specs.RelativeParametrizations.map_supported ℤ ℤ Set.univ M m ?_ b (by
    rw [Finsupp.supported_univ]
    trivial)
  intro s _ c
  have hsingle : l (Finsupp.single s c) = c • v s :=
    (Finsupp.linearCombination_single ℤ (v := v) c s).trans (int_smul_eq_zsmul _ _ _)
  change E.inv (K.homologyπ d (l (Finsupp.single s c))) ∈ M
  rw [hsingle, map_zsmul, map_zsmul]
  exact M.toAddSubgroup.zsmul_mem (hmem s) _

/-- Vanishing below the first relative homotopy degree, in the actual
integer-indexed relative integral singular homology. -/
theorem vanishingBelow {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    [SimplyConnectedSpace P.space] (a : P.sub) (n : ℕ)
    (h : ∀ k < n, Subsingleton (RelativePi k a))
    (j : ℤ) (hj : j < ((n + 2 : ℕ) : ℤ)) : IsZero (H P j) := by
  by_cases hn : j < 0
  · exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P j hn).2
  · lift j to ℕ using (by omega)
    exact relativeHomology_isZero_of_diskCompression P j
      (fun k hk ↦ diskCompression_of_lowerRelativePi P a n h k (by omega))

open Topology.RelativeDiskHomotopy (prismDiskClass prismDiskClass_spec)

/-- Every disk generator comes from a normalized representative in the based path fiber. -/
private theorem relativeHurewiczHom_surjective {n : ℕ} {P : SpacePair.{u}}
    [SimplyConnectedSpace P.sub] (a : P.sub) (o : DiskOrientation.{u} n)
    (hc : ∀ k < n + 2, RelativeDiskCondition k P.subspace) :
    Function.Surjective (relativeHurewiczHom a o) := by
  let d := n + 2
  let F := relativeIntegralHomology (d : ℤ)
  let e := referencePrismIso.{u} (n + 1)
  let r := o.trans (F.mapIso e).symm.toLinearEquiv
  let φ := (relativeHurewiczHom a o).toAdditiveLeft
  let M : Submodule ℤ (H P (d : ℤ)) :=
    { φ.range.toAddSubmonoid with
      smul_mem' := fun m x h ↦ by
        change (H P (d : ℤ)).isModule.smul m x ∈ φ.range
        exact (congrArg (fun y : H P (d : ℤ) ↦ y ∈ φ.range)
          (int_smul_eq_zsmul (H P (d : ℤ)).isModule m x)).mpr (φ.range.zsmul_mem h m) }
  have hspan := relativeHomology_generated_by_disks P (n + 1) hc r
  have hs : Submodule.span ℤ (Set.range (fun f : referenceDiskPair.{u} d ⟶ P ↦
      F.map f (r 1))) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    obtain ⟨g, _, ⟨T⟩⟩ := prismDiskClass_spec a (e.inv ≫ f)
    refine ⟨Additive.ofMul (Quotient.mk _ g), ?_⟩
    change F.map (relativeDisk g) (o 1) = F.map f (F.map e.inv (o 1))
    rw [← ModuleCat.comp_apply, ← F.map_comp]
    exact (ConcreteCategory.congr_hom
      ((P202.PrismHomotopy.relativeHomology ℤ ℤ T (d : ℤ)).1) (o 1)).symm
  have htop : M = ⊤ := top_unique (hspan ▸ hs)
  intro z
  have hz : Multiplicative.toAdd z ∈ M := htop.symm ▸ Submodule.mem_top
  obtain ⟨q, hq⟩ := show ∃ q, φ q = Multiplicative.toAdd z from hz
  exact ⟨Additive.toMul q, congrArg Multiplicative.ofAdd hq⟩

open RelativeSimplexBoundarySpec (BoundaryRelation ChartFamily InCodimTwoSkeleton facetMap)
open Topology.RelativeDiskHomotopy
  (prismDiskClass_homotopy prismDiskClass_relativeDisk prismDiskClass_trivial relativePi_mul_comm)
open P202Specs.PrismHomotopy (PairHomotopy)

/-- A point with two zero barycentric coordinates lies in a face of codimension at least two. -/
private theorem compressed_codimTwo {n : ℕ} {P : SpacePair.{u}}
    (g : singularDeltaPair P ⟶ P)
    (hg : ∀ k < n + 2, ∀ s t, g.map ((singularDelta P.space).simplexChart k s t) ∈ P.subspace)
    (s : Simplex P.space (n + 3)) (t : StandardSimplex (n + 3))
    (ht : InCodimTwoSkeleton t) :
    g.map ((singularDelta P.space).simplexChart (n + 3) s t) ∈ P.subspace := by
  obtain ⟨j, k, hjk, hj, hk⟩ := ht
  obtain ⟨m, _, e, v, hv, rfl⟩ := P202.Topology.DeltaSupport.exists_interior_face t
  let S := Finset.univ.map e.toEmbedding
  have hnot (l : Fin (n + 4)) (hl : (orderedAffineFace e v).weights l = 0) : l ∉ S := by
    intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
    change v.weights.mapDomain e (e i) = 0 at hl
    rw [Finsupp.mapDomain_apply_of_injective e.injective] at hl
    exact (show 0 < v.weights i from hv i).ne' hl
  have hsub : S ⊆ ({j, k} : Finset (Fin (n + 4)))ᶜ := by
    intro l hl
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hnot l (h.symm ▸ hj) hl
    · exact hnot l (h.symm ▸ hk) hl
  have hcard := Finset.card_le_card hsub
  simp [S, Finset.card_compl, hjk] at hcard
  let D := singularDelta P.space
  have h := P202.Topology.deltaFaceCompatibility D e s v
  change g.map (D.simplexChart (n + 3) s (orderedAffineFace e v)) ∈ P.subspace
  rw [← h]
  exact hg m (by omega) (D.face e s) v

/-- The signed relation for the characteristic faces of a compressed singular simplex. -/
private theorem compressed_boundary_relation {n : ℕ} {P : SpacePair.{u}}
    [SimplyConnectedSpace P.sub] (a : P.sub) (chart : ChartFamily.{u})
    (hchart : BoundaryRelation chart) (g : singularDeltaPair P ⟶ P)
    (hg : ∀ k < n + 2, ∀ s t, g.map ((singularDelta P.space).simplexChart k s t) ∈ P.subspace)
    (s : Simplex P.space (n + 3)) :
    (List.ofFn fun i : Fin (n + 4) ↦
      let q := prismDiskClass a ((chart n).hom ≫ chartDisk g hg (face i s))
      if Even i.val then q else q⁻¹).prod = 1 := by
  let D := singularDelta P.space
  let sMap := g.map.hom.comp (deltaParametrization D (n + 3) s)
  have hmap : ∀ t, InCodimTwoSkeleton t → sMap t ∈ P.subspace :=
    compressed_codimTwo g hg s
  refine hchart a sMap hmap _ (fun i ↦ ?_)
  have hi : chartDisk g hg (face i s) = facetMap sMap hmap i := by
    apply PairMap.ext
    apply TopCat.ext
    intro z
    exact congrArg g.map (P202.Topology.deltaFaceCompatibility D i.succAboveOrderEmb s z.down)
  rw [hi]
  exact prismDiskClass_spec a _

private abbrev affineImage {P : SpacePair.{u}} {d : ℕ} (f : liftedSimplexPair.{u} d ⟶ P) :
    Simplex P.space d :=
  (TopCat.toSSet.map f.map).app (op ⦋d⦌) (liftedAffineSimplex d)

private theorem affineImage_apply {P : SpacePair.{u}} {d : ℕ} (f : liftedSimplexPair.{u} d ⟶ P)
    (z : StandardSimplex d) :
    simplexEquiv P.space d (affineImage f) z = f.map (ULift.up z) := by
  unfold affineImage
  rw [P202.SingularChains.simplexEquiv_postcomp, liftedAffineSimplex, Equiv.apply_symm_apply]
  rfl

/-- A disk written as a singular simplex lifts to the singular realization as a map of pairs. -/
private def liftAffineDisk {P : SpacePair.{u}} {d : ℕ} (f : liftedSimplexPair.{u} d ⟶ P) :
    liftedSimplexPair.{u} d ⟶ singularDeltaPair P :=
  ⟨TopCat.ofHom ((deltaParametrization _ d (affineImage f)).comp
    ⟨ULift.down, Homeomorph.ulift.continuous⟩), by
    intro z hz
    let D := singularDelta P.space
    let s := affineImage f
    obtain ⟨m, hm, b, v, _, he⟩ := P202.Topology.exists_proper_interior_face z.down hz
    refine ⟨m, D.face b s, ?_, v, ?_⟩
    · intro t
      have h := TopCat.toSSetObjEquiv_naturality_apply
        (SimplexCategory.mkHom b.toOrderHom) s t
      change simplexEquiv P.space m (D.face b s) t ∈ P.subspace
      rw [show simplexEquiv P.space m (D.face b s) t =
          simplexEquiv P.space d s (orderedAffineFace b t) from h, affineImage_apply]
      exact f.mapsTo (P202.Topology.DeltaBoundary.properFace_mem_boundary hm b t)
    · exact (P202.Topology.deltaFaceCompatibility D b s v).trans
        (congrArg (D.simplexChart d s) he)⟩

private theorem liftAffineDisk_eval {P : SpacePair.{u}} {d : ℕ}
    (f : liftedSimplexPair.{u} d ⟶ P) :
    liftAffineDisk f ≫ singularPairEvaluation P = f := by
  apply PairMap.ext
  apply TopCat.ext
  intro z
  exact affineImage_apply f z.down

@[instance_reducible] private def relativePiCommGroup {n : ℕ} {P : SpacePair.{u}}
    [SimplyConnectedSpace P.sub]
    (a : P.sub) : CommGroup (RelativePi n a) :=
  { (inferInstance : Group (RelativePi n a)) with mul_comm := relativePi_mul_comm n a }

/-- After compression, the relative classes of the characteristic disks
give a linear map on relative chains which kills boundaries. -/
private theorem compressedCochain {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub]
    (a : P.sub) (chart : ChartFamily.{u}) (hchart : BoundaryRelation chart)
    (g : singularDeltaPair P ⟶ P)
    (hg : ∀ k < n + 2, ∀ s t, g.map ((singularDelta P.space).simplexChart k s t) ∈ P.subspace) :
    letI := relativePiCommGroup (n := n) a
    let K := supportedRelativeComplex P
    let Q := singularSelection ℤ ℤ P.space P.subspace
    ∃ L : K.X (n + 2) →ₗ[ℤ] Additive (RelativePi n a),
      (∀ s, L ((Q.module (n + 2)).mkQ (Finsupp.single s 1)) =
        Additive.ofMul (prismDiskClass a ((chart n).hom ≫ chartDisk g hg s))) ∧
      ∀ c : K.X (n + 3), L (K.d (n + 3) (n + 2) c) = 0 := by
  classical
  letI := relativePiCommGroup (n := n) a
  let d := n + 2
  let K := supportedRelativeComplex P
  let Q := singularSelection ℤ ℤ P.space P.subspace
  let v (s : Simplex P.space d) : Additive (RelativePi n a) :=
    Additive.ofMul (prismDiskClass a ((chart n).hom ≫ chartDisk g hg s))
  let l : Chains ℤ P.space d →ₗ[ℤ] Additive (RelativePi n a) := Finsupp.linearCombination ℤ v
  have hsingle (s : Simplex P.space d) (m : ℤ) : l (Finsupp.single s m) = m • v s :=
    Finsupp.linearCombination_single ℤ _ _
  have hvanish (s : Simplex P.space d) (hs : InSubspace P d s) (m : ℤ) :
      l (Finsupp.single s m) ∈ (⊥ : Submodule ℤ (Additive (RelativePi n a))) := by
    have hz (z : (prismPair.{u} (n + 1)).space) :
        ((chart n).hom ≫ chartDisk g hg s).map z ∈ P.subspace :=
      g.mapsTo ⟨d, s, hs, ((chart n).hom.map z).down, rfl⟩
    have hv : v s = 0 := congrArg Additive.ofMul (prismDiskClass_trivial a _ hz)
    rw [hsingle, hv, smul_zero]
    exact Submodule.zero_mem _
  have hsub : Q.module d ≤ LinearMap.ker l := by
    intro x hx
    exact LinearMap.mem_ker.mpr ((Submodule.mem_bot ℤ).mp
      (P202Specs.RelativeParametrizations.map_supported ℤ ℤ
        {s | InSubspace P d s} ⊥ l hvanish x hx))
  have hboundary : l.comp (boundary ℤ ℤ P.space d) = 0 := by
    apply Finsupp.lhom_ext
    intro s m
    refine (congrArg l (P202.SingularChains.boundary_single ℤ ℤ P.space d s m)).trans ?_
    simp only [map_sum, map_zsmul, hsingle]
    have h := congrArg (Additive.ofMul : RelativePi n a → Additive (RelativePi n a))
      (compressed_boundary_relation a chart hchart g hg s)
    rw [List.prod_ofFn, ofMul_prod] at h
    have hsum : (∑ i : Fin (n + 4), (-1 : ℤ) ^ i.val • v (face i s)) = 0 := by
      change _ = Additive.ofMul (1 : RelativePi n a)
      rw [← h]
      apply Finset.sum_congr rfl
      intro i _
      let q := prismDiskClass a ((chart n).hom ≫ chartDisk g hg (face i s))
      change (-1 : ℤ) ^ i.val • Additive.ofMul q =
        Additive.ofMul (if Even i.val then q else q⁻¹)
      rw [← ofMul_zpow, neg_one_pow_eq_ite]
      split_ifs <;> simp
    calc
      _ = ∑ i : Fin (n + 4), m • ((-1 : ℤ) ^ i.val • v (face i s)) :=
        Finset.sum_congr rfl (fun _ _ ↦ smul_comm _ _ _)
      _ = 0 := by rw [← Finset.smul_sum, hsum, smul_zero]
  let L := (Q.module d).liftQ l hsub
  have hL (x : Chains ℤ P.space d) : L ((Q.module d).mkQ x) = l x := rfl
  refine ⟨L, fun s ↦ (hL _).trans ((hsingle s 1).trans (one_smul ℤ _)), ?_⟩
  intro c
  obtain ⟨b, rfl⟩ := (Q.module (d + 1)).mkQ_surjective c
  have hd : K.d (d + 1) d = ModuleCat.ofHom (Q.quotientBoundary d) := by
    simp only [K, singularRelativeComplex, ChainSelection.quotient,
      ChainComplex.of_d, Q]
  rw [hd]
  change L ((Q.module d).mkQ (boundary ℤ ℤ P.space d b)) = 0
  rw [hL]
  exact DFunLike.congr_fun hboundary b

/-- A null-homologous relative disk has trivial class. Use the same simplex
chart for the cochain and for the singular simplex parametrizing the disk. -/
private theorem relativeHurewiczHom_injective {n : ℕ} {P : SpacePair.{u}}
    [SimplyConnectedSpace P.sub] (a : P.sub) (o : DiskOrientation.{u} n)
    (hc : ∀ k < n + 2, RelativeDiskCondition k P.subspace) :
    Function.Injective (relativeHurewiczHom a o) := by
  apply (injective_iff_map_eq_one (relativeHurewiczHom a o)).mpr
  intro x hx
  obtain ⟨f, rfl⟩ := Quotient.exists_rep x
  letI := relativePiCommGroup (n := n) a
  let d := n + 2
  let F := relativeIntegralHomology (d : ℤ)
  let K := supportedRelativeComplex P
  let Q := singularSelection ℤ ℤ P.space P.subspace
  let S := liftedSimplexPair.{u} d
  obtain ⟨chart, hchart⟩ := Topology.RelativeSimplexBoundary.relativeSimplexBoundary.{u}
  let e := chart n
  let p : S ⟶ P := e.inv ≫ relativeDisk f
  let s := affineImage p
  obtain ⟨g, ⟨T⟩, hg⟩ := compressedSingularEvaluation P d hc
  obtain ⟨L, hL, hboundary⟩ := compressedCochain a chart hchart g hg
  have hzero (y : H (prismPair.{u} (n + 1)) (d : ℤ)) : F.map (relativeDisk f) y = 0 := by
    change F.map (relativeDisk f) (o 1) = 0 at hx
    obtain ⟨m, rfl⟩ := o.surjective y
    have hm : o m = m • o 1 := by
      simpa only [Int.zsmul_eq_mul, mul_one] using (map_zsmul o m (1 : ℤ))
    rw [hm, map_zsmul, hx]
    exact zsmul_zero m
  let z := liftedAffineCycle.{u} (n + 1)
  let v := cyclesMap (supportedRelativeMap p) d z
  have hv : K.homologyπ d v = 0 := by
    let E := supportedRelativeHomologyIso S d
    let y := E.inv ((supportedRelativeComplex S).homologyπ d z)
    have hy : F.map p y = 0 := by
      change F.map (e.inv ≫ relativeDisk f) y = 0
      rw [F.map_comp, ModuleCat.comp_apply]
      exact hzero _
    have hn := ConcreteCategory.congr_hom (supportedRelativeHomologyIso_natural p d) y
    change (supportedRelativeHomologyIso P d).hom (F.map p y) =
      homologyMap (supportedRelativeMap p) d (E.hom y) at hn
    rw [hy, map_zero, E.inv_hom_id_apply] at hn
    have hπ := ConcreteCategory.congr_hom (homologyπ_naturality (supportedRelativeMap p) d) z
    exact hπ.symm.trans hn.symm
  have hb : (K.sc d).pOpcycles (K.iCycles d v) = 0 := by
    change K.pOpcycles d (K.iCycles d v) = 0
    have h := ConcreteCategory.congr_hom (K.homology_π_ι d) v
    change K.homologyι d (K.homologyπ d v) = K.pOpcycles d (K.iCycles d v) at h
    rw [← h, hv, map_zero]
  have hprev : (ComplexShape.down ℕ).prev d = d + 1 :=
    (ComplexShape.down ℕ).prev_eq' (by simp [ComplexShape.down_Rel])
  have hB : ∃ b : K.X ((ComplexShape.down ℕ).prev d),
      K.d ((ComplexShape.down ℕ).prev d) d b = K.iCycles d v :=
    ((K.sc d).moduleCat_pOpcycles_eq_zero_iff _).mp hb
  rw [hprev] at hB
  obtain ⟨b, hb'⟩ := hB
  have hi : K.iCycles d v = (Q.module d).mkQ (Finsupp.single s 1) := by
    have h := ConcreteCategory.congr_hom (cyclesMap_i (supportedRelativeMap p) d) z
    change K.iCycles d v = (supportedRelativeMap p).f d
      ((supportedRelativeComplex S).iCycles d z) at h
    rw [h]
    let c := ((singularSelection ℤ ℤ S.space S.subspace).module d).mkQ
      (Finsupp.single (liftedAffineSimplex d) 1)
    have hz : (supportedRelativeComplex S).iCycles d z = c :=
      HomologicalComplex.i_cyclesMk (supportedRelativeComplex S) c (n + 1)
        (by simp [d]) (liftedAffineSimplex_isCycle (n + 1))
    rw [hz]
    change (Q.module d).mkQ ((chainMap ℤ ℤ p.map).f d
      (Finsupp.single (liftedAffineSimplex d) 1)) = _
    rw [P202.SingularChains.chainMap_single]
  have hq : prismDiskClass a ((chart n).hom ≫ chartDisk g hg s) = 1 := by
    have h := hboundary b
    change L (K.d (d + 1) d b) = 0 at h
    rw [hb', hi, hL s] at h
    exact congrArg Additive.toMul h
  let B := e.hom ≫ liftAffineDisk p
  have heval : B ≫ singularPairEvaluation P = relativeDisk f := by
    change (e.hom ≫ liftAffineDisk p) ≫ singularPairEvaluation P = _
    rw [Category.assoc, liftAffineDisk_eval]
    exact e.hom_inv_id_assoc _
  have hcomp : B ≫ g = (chart n).hom ≫ chartDisk g hg s := rfl
  have J : PairHomotopy (B ≫ singularPairEvaluation P) (B ≫ g) :=
    ⟨T.homotopy.compContinuousMap B.map.hom, fun t w ↦
      T.preserves t ⟨B.map w.val, B.mapsTo w.property⟩⟩
  rw [heval, hcomp] at J
  exact ((prismDiskClass_relativeDisk a f).symm.trans (prismDiskClass_homotopy a J)).trans hq

/-- The first nonzero relative homotopy group maps isomorphically onto
relative homology by the fundamental class of its representing disk. -/
theorem relativeHurewicz : RelativeHurewiczSpec.relativeHurewicz.{u} := by
  intro n
  let o := prismOrientation.{u} n
  refine ⟨o, ?_⟩
  intro X _ A a hX _ h
  letI : SimplyConnectedSpace (cwPair A).space := hX
  have hc := diskCompression_of_lowerRelativePi (cwPair A) a n h
  let e := MulEquiv.ofBijective (relativeHurewiczHom a o)
    ⟨relativeHurewiczHom_injective a o hc, relativeHurewiczHom_surjective a o hc⟩
  exact ⟨vanishingBelow a n h, e, fun _ ↦ rfl⟩

end SingularDelta

theorem degreeTwoHurewicz : RelativeHurewiczSpec.degreeTwoHurewicz.{u} :=
  degreeTwoHurewicz_of_relativeHurewicz relativeHurewicz

theorem sphereRepresentatives : RelativeHurewiczSpec.sphereRepresentatives.{u} :=
  sphereRepresentatives_of_degreeTwo degreeTwoHurewicz

section HomologyWhitehead

open P202.Topology.MappingCylinder

theorem relativeHomology_isZero_of_homologyIso (P : SpacePair.{u})
    (h : ∀ j : ℤ, IsIso ((integralHomology j).map P.inclusion)) (j : ℤ) :
    IsZero (H P j) := by
  let S := sequence integralChains P
  have hS : S.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _
      (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
  have h' : QuasiIso S.f := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact h n
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hS.acyclic_X₃ h' j)

private def cylinderBottomIso {X Y : TopCat.{u}} [CWStructure X] [CWStructure Y]
    (f : C(X, Y)) (hf : IsCellular f) :
    letI := Cells.cwStructure f hf
    X ≅ (cwPair (X := TopCat.of (Space f)) (bottomSubcomplex f hf)).sub := by
  letI := Cells.cwStructure f hf
  have hr := bottomSubcomplex_carrier f hf
  let e := (bottom_closedEmbedding f).isEmbedding.toHomeomorph
  let e' : X ≃ₜ (cwPair (X := TopCat.of (Space f)) (bottomSubcomplex f hf)).sub :=
    e.trans (Homeomorph.setCongr hr.symm)
  exact TopCat.isoOfHomeo e'

private theorem cylinderBottomIso_inclusion {X Y : TopCat.{u}} [CWStructure X] [CWStructure Y]
    (f : C(X, Y)) (hf : IsCellular f) :
    letI := Cells.cwStructure f hf
    (cylinderBottomIso f hf).hom ≫ (cwPair (X := TopCat.of (Space f)) (bottomSubcomplex f hf)).inclusion =
      TopCat.ofHom (bottom f) := by
  letI := Cells.cwStructure f hf
  rfl

private theorem cylinderRetraction_homologyIso {X Y : TopCat.{u}} (f : C(X, Y)) (j : ℤ) :
    IsIso ((integralHomology j).map (TopCat.ofHom (retract f))) := by
  let r : TopCat.of (Space f) ⟶ Y := TopCat.ofHom (retract f)
  let t : Y ⟶ TopCat.of (Space f) := TopCat.ofHom (top f)
  have e₁ : r ≫ t = TopCat.ofHom ((top f).comp (retract f)) := rfl
  have e₂ : t ≫ r = 𝟙 Y := by
    ext y
    rfl
  exact (P202.PrismHomotopy.equivalence ℤ ℤ r t (e₁ ▸ (slide f).symm)
    (e₂.symm ▸ ContinuousMap.Homotopy.refl (ContinuousMap.id Y)) j).1

/-- The actual mapping-cylinder inclusion is a homology equivalence for a
cellular homology equivalence. Its relative singular complex is acyclic. -/
theorem cylinderRelativeHomology_isZero {X Y : TopCat.{u}} [CWStructure X] [CWStructure Y]
    (f : C(X, Y)) (hf : IsCellular f)
    (h : ∀ j : ℤ, IsIso ((integralHomology j).map (TopCat.ofHom f))) :
    letI := Cells.cwStructure f hf
    ∀ j : ℤ, IsZero (H (cwPair (X := TopCat.of (Space f)) (bottomSubcomplex f hf)) j) := by
  letI := Cells.cwStructure f hf
  let P := cwPair (X := TopCat.of (Space f)) (bottomSubcomplex f hf)
  have hP (j : ℤ) : IsIso ((integralHomology j).map P.inclusion) := by
    let F := integralHomology j
    let i := (cylinderBottomIso f hf).hom
    let r : P.space ⟶ Y := TopCat.ofHom (retract f)
    have hcomp : i ≫ P.inclusion ≫ r = TopCat.ofHom f := by
      rw [← Category.assoc, cylinderBottomIso_inclusion]
      rfl
    haveI : IsIso (F.map r) := cylinderRetraction_homologyIso f j
    haveI : IsIso (F.map (i ≫ P.inclusion ≫ r)) := hcomp ▸ h j
    rw [Functor.map_comp, Functor.map_comp] at this
    haveI := this
    haveI : IsIso (F.map P.inclusion ≫ F.map r) :=
      IsIso.of_isIso_comp_left (F.map i) _
    exact IsIso.of_isIso_comp_right _ (F.map r)
  exact relativeHomology_isZero_of_homologyIso P hP

/-- The first-degree comparison rules out a first nonzero relative group
of a homologically acyclic pair. -/
theorem relativePi_subsingleton_of_acyclic (h : RelativeHurewiczSpec.relativeHurewicz.{u})
    (X : TopCat.{u}) [CWStructure X] (A : Subcomplex X) (a : (cwPair A).sub)
    [SimplyConnectedSpace X] [SimplyConnectedSpace (cwPair A).sub]
    (hA : ∀ j : ℤ, IsZero (H (cwPair A) j)) (n : ℕ) :
    Subsingleton (RelativePi n a) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨_, hn⟩ := h n
    obtain ⟨e, _⟩ := (hn X A a ih).2
    letI := ModuleCat.isZero_iff_subsingleton.mp (hA ((n + 2 : ℕ) : ℤ))
    exact e.injective.subsingleton

private theorem weakEquivalence_of_fiber {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (f : C(X, Y))
    (hf : ∀ (n : ℕ) (x : X), Subsingleton
      (PiSucc n (fiberBasepoint (⟨f, rfl⟩ : BasedMap x (f x))))) :
    IsWeakEquivalence f := by
  have : Nonempty (PiZero X) := (pathConnectedSpace_iff_zerothHomotopy.mp inferInstance).1
  refine ⟨Function.bijective_of_subsingleton' _, ?_⟩
  intro n x
  let f₀ : BasedMap x (f x) := ⟨f, rfl⟩
  cases n with
  | zero =>
    have : Subsingleton (PiSucc 0 x) := (piOneIso x).injective.subsingleton
    have : Subsingleton (PiSucc 0 (f x)) := (piOneIso (f x)).injective.subsingleton
    exact Function.bijective_of_subsingleton' _
  | succ n =>
    exact ⟨higherMap_injective_of_fiber f₀ (n + 1) (hf _ _),
      higherMap_surjective_of_fiber f₀ n (hf _ _)⟩

/-- The homological Whitehead deduction from the first-degree relative
comparison, through the inclusion into the actual cellular mapping cylinder. -/
theorem simplyConnectedHomologyWhitehead_of_relativeHurewicz
    (hRH : RelativeHurewiczSpec.relativeHurewicz.{u}) :
    RelativeHurewiczSpec.simplyConnectedHomologyWhitehead.{u} := by
  intro X Y _ _ _ _ f hf
  obtain ⟨g, hg, ⟨Hfg⟩⟩ := P202.Topology.cellularApproximation
    (P202.Topology.emptySubcomplex X) f.hom (by
      intro n z hz
      simp at hz)
  letI := Cells.cwStructure g hg
  let Z := TopCat.of (Space g)
  let A : Subcomplex Z := bottomSubcomplex g hg
  let P := cwPair A
  let E : X ≅ P.sub := cylinderBottomIso g hg
  have hs : SimplyConnectedSpace P.space :=
    (retractEquivalence g).simplyConnectedSpace
  have hsZ : SimplyConnectedSpace Z := hs
  have hAs : SimplyConnectedSpace P.sub :=
    (TopCat.homeoOfIso E).symm.toHomotopyEquiv.simplyConnectedSpace
  have hHg (j : ℤ) : IsIso ((integralHomology j).map (TopCat.ofHom g)) := by
    have hmap := (P202.PrismHomotopy.homology ℤ ℤ (f := f) (g := TopCat.ofHom g)
      Hfg.toHomotopy j).1
    exact hmap ▸ hf j
  have hrel := cylinderRelativeHomology_isZero g hg hHg
  have hi : IsWeakEquivalence (P.inclusion.hom) :=
    weakEquivalence_of_fiber P.inclusion.hom
      (fun n a ↦ relativePi_subsingleton_of_acyclic hRH Z A a hrel n)
  have hbottom := P202.Topology.weakHomotopyEquivalence_comp E.hom.hom P.inclusion.hom
    (P202.Topology.homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso E))
    ((KTheoryFoundations.Topology.whiteheadCompatibility P.inclusion.hom).mp hi)
  change P202Specs.Topology.IsWeakHomotopyEquivalence ((E.hom ≫ P.inclusion).hom) at hbottom
  rw [show E.hom ≫ P.inclusion = TopCat.ofHom (bottom g) from cylinderBottomIso_inclusion g hg]
    at hbottom
  have hw := P202.Topology.weakHomotopyEquivalence_comp (bottom g) (retract g)
    hbottom (retract_weakHomotopyEquivalence g)
  have he : (retract g).comp (bottom g) = g := by ext x; rfl
  rw [he] at hw
  exact (KTheoryFoundations.Topology.whiteheadCompatibility f.hom).mpr
    (P202.Topology.weakHomotopyEquivalence_of_homotopic ⟨Hfg.toHomotopy.symm⟩ hw)

end HomologyWhitehead

theorem simplyConnectedHomologyWhitehead :
    RelativeHurewiczSpec.simplyConnectedHomologyWhitehead.{u} :=
  simplyConnectedHomologyWhitehead_of_relativeHurewicz relativeHurewicz

end KTheoryFoundations.RelativeHurewicz
