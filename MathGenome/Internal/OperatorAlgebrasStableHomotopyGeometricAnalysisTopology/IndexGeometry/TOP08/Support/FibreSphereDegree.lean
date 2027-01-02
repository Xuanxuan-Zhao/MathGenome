import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_8
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomFibreGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSphereDegree
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCircle
namespace IndexGeometry.TOP08.CellPages.Degree
open CategoryTheory JointTopology.Homotopy P202Specs.Topology C1_1.Spec HDiskClass.Spec
open JointTopology.Incidence (upPair)
open P202Specs.RelativeSingularChains
noncomputable section
universe u
theorem classify (n : ℕ) (x : Sphere (n+2)) (f g : PointedMap _ _ x x)
    (h : (H (n+2)).map (TopCat.ofHom f.map) = (H (n+2)).map (TopCat.ofHom g.map)) :
    Nonempty (f.BasedHomotopy g) := by
  obtain ⟨⟨q,hq⟩,hd⟩ := C2_6.degree n x
  obtain ⟨e,d,_,formula⟩ := hd q hq
  obtain ⟨hq,hb,hf⟩ := hq
  obtain ⟨F,hF,_,_,he⟩ := HCubeSphere.descent (n+1) x q.val hq hb hf _ x
  apply (he f g).1.mp
  have heq (a : PointedMap _ _ x x) : F a = cubeMap a q := Subtype.ext (hF a)
  rw [heq,heq]
  have h' := d.injective ((formula f).trans (by rw [h,formula]))
  exact congrArg Additive.toMul h'

open JointTopology.Incidence.Raise
lemma reflect {P : Pair.{0}} (f g : P ⟶ P) (n : ℕ)
    (h : (R n).map (liftMap.{u} f) = (R n).map (liftMap.{u} g)) :
    (R n).map f = (R n).map g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (equiv.{u} P n).injective
  exact (natural f n x).trans ((ConcreteCategory.congr_hom h _).trans (natural g n x).symm)
end
end IndexGeometry.TOP08.CellPages.Degree

namespace IndexGeometry.TOP08.CellPages.Degree
open CategoryTheory JointTopology.Homotopy P202Specs.Topology C1_1.Spec HDiskClass.Spec
open JointTopology.Incidence (upPair)
open P202Specs.RelativeSingularChains
noncomputable section
universe u

def ptPair {X : Type u} [TopologicalSpace X] (x : X) : Pair.{u} := ⟨TopCat.of X,{x}⟩
def pairMap {X : Type u} [TopologicalSpace X] {x : X} (f : PointedMap _ _ x x) :
    ptPair x ⟶ ptPair x := ⟨TopCat.ofHom f.map, by intro z hz; change z = x at hz; subst z; exact f.point⟩

variable {X : Type u} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y] (e : X ≃ₜ Y)
  {x : X}

def conjugate (f : PointedMap _ _ x x) : PointedMap _ _ (e x) (e x) :=
  ⟨⟨fun z => e (f.map (e.symm z)),by fun_prop⟩,by
    change e (f.map (e.symm (e x))) = _
    rw [e.symm_apply_apply,f.point]⟩

lemma homotopyBack {f g : PointedMap _ _ x x}
    (h : Nonempty ((conjugate e f).BasedHomotopy (conjugate e g))) : Nonempty (f.BasedHomotopy g) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨fun z => e.symm (H (z.1,e z.2)),by fun_prop⟩,?_,?_⟩,?_⟩⟩
  · intro z
    change e.symm (H (0,e z)) = _
    refine (congrArg e.symm (H.map_zero_left (e z))).trans ?_
    change e.symm (e (f.map (e.symm (e z)))) = _
    simp
  · intro z
    change e.symm (H (1,e z)) = _
    refine (congrArg e.symm (H.map_one_left (e z))).trans ?_
    change e.symm (e (g.map (e.symm (e z)))) = _
    simp
  · intro t z hz; change z = x at hz; subst z
    change e.symm (H (t,e x)) = _
    rw [H.eq_fst t (Set.mem_singleton _),(conjugate e f).point,f.point,e.symm_apply_apply]

lemma lower (f g : PointedMap _ _ x x) (n : ℕ)
    (h : (R n).map (pairMap f) = (R n).map (pairMap g)) :
    (R n).map (pairMap (conjugate e f)) = (R n).map (pairMap (conjugate e g)) := by
  let a : upPair.{u} (ptPair (e x)) ⟶ ptPair x :=
    ⟨TopCat.ofHom ⟨fun y => e.symm y.down,e.symm.continuous.comp continuous_uliftDown⟩,by
      intro y hy
      change y.down = e x at hy
      change e.symm y.down = x
      rw [hy,e.symm_apply_apply]⟩
  let b : ptPair x ⟶ upPair.{u} (ptPair (e x)) :=
    ⟨TopCat.ofHom ⟨fun z => ULift.up (e z),continuous_uliftUp.comp e.continuous⟩,by intro z hz; change z = x at hz; subst z; rfl⟩
  apply reflect.{u}
  change (R n).map (a ≫ pairMap f ≫ b) = (R n).map (a ≫ pairMap g ≫ b)
  rw [Functor.map_comp,Functor.map_comp,Functor.map_comp,Functor.map_comp,h]
end
end IndexGeometry.TOP08.CellPages.Degree

namespace IndexGeometry.TOP08.CellPages.Degree
open CategoryTheory JointTopology.Homotopy P202Specs.Topology C1_1.Spec HDiskClass.Spec
open P202Specs.RelativeSingularChains HomologicalComplex TOP05 OrdinarySpec
open private sectionOfRetract from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

lemma absolute {X : Type} [TopologicalSpace X] {x : X} (f g : PointedMap _ _ x x)
    (n : ℕ) (h : (R n).map (pairMap f) = (R n).map (pairMap g)) :
    (H n).map (TopCat.ofHom f.map) = (H n).map (TopCat.ofHom g.map) := by
  let P := ptPair x
  let s : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨x,rfl⟩)
  obtain ⟨r,_,hr⟩ := sectionOfRetract P s (by
    apply TopCat.hom_ext
    exact ContinuousMap.ext fun z => Subtype.ext (show z.val = x from z.property).symm)
  have aux (a : P ⟶ P) :
      homologyMap (projection sing P) (n : ℤ) ≫ (R n).map a ≫ homologyMap r (n : ℤ) =
        (H n).map a.map - (H n).map (s ≫ P.inclusion) := by
    change _ ≫ homologyMap (relativeMap sing a) _ ≫ _ = _
    rw [← Category.assoc,← homologyMap_comp,projection_map,← homologyMap_comp,Category.assoc,hr,
      Preadditive.comp_sub,Category.comp_id,← sing.map_comp,homologyMap_sub]
    rfl
  have t := aux (pairMap f)
  rw [h,aux] at t
  exact (sub_left_inj.mp t).symm

lemma largeSphere {X : Type u} [TopologicalSpace X] {x : X} (n : ℕ)
    (e : X ≃ₜ Sphere (n+2)) (f g : PointedMap _ _ x x)
    (h : (R (n+2)).map (pairMap f) = (R (n+2)).map (pairMap g)) :
    Nonempty (f.BasedHomotopy g) :=
  homotopyBack e (classify n _ _ _ (absolute _ _ _ (lower e f g _ h)))
end
end IndexGeometry.TOP08.CellPages.Degree

namespace IndexGeometry.TOP08.CellPages.Degree
open JointTopology.Homotopy C1_1.Spec Topology
open scoped OnePoint
noncomputable section
universe u
abbrev D (k : ℕ) := ULift.{u} ↥(P202.Cellular.Disk k)

lemma quotientDisk (k : ℕ) :
    ∃ (q : C(D.{u} (k+1),Sphere (k+1))) (p : Sphere (k+1)), IsQuotientMap q ∧
      (∀ z, q z = p ↔ ‖z.down.val‖ = 1) ∧ ∀ a b, q a = q b → a = b ∨ q a = p := by
  obtain ⟨e,_,q,hq,hb,hf,_⟩ := HCubeSphere.oriented k
  obtain ⟨d,hd⟩ := HCubeSphere.disk (k+1)
  let m : D.{u} (k+1) ≃ₜ _ := Homeomorph.ulift.trans d.symm
  refine ⟨⟨fun z => q (m z),q.continuous.comp m.continuous⟩,e ∞,
    hq.comp m.isQuotientMap,?_,fun a b h => (hf (m a) (m b) h).imp_left (fun hh => m.injective hh)⟩
  intro z
  change q (m z) = _ ↔ _
  rw [hb,← hd]
  change (d (d.symm z.down)).val ∈ P202.Cellular.Sphere (k+1) ↔ _
  rw [d.apply_symm_apply,Metric.mem_sphere,dist_zero_right]
end
end IndexGeometry.TOP08.CellPages.Degree

namespace IndexGeometry.TOP08.CellPages.Degree
open JointTopology.Homotopy C1_1.Spec Topology JointGeometry.Spectra.Specs ThomFamily TOP05
open scoped unitInterval
open private rad rnorm radQuot fill fill_rad fill_edge descend from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomFibreGroups
noncomputable section
universe u

abbrev model (k : ℕ) := space (show C(TopCat.of (ULift.{u} ↥(P202.Cellular.Sphere k)),pt.{u})
    from .const _ PUnit.unit)
set_option maxHeartbeats 800000 in
theorem homeo (k : ℕ) : Nonempty (model.{u} (k+1) ≃ₜ Sphere (k+1)) := by
  obtain ⟨x,hx⟩ : (P202.Cellular.Sphere (k+1)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let b : ULift.{u} ↥(P202.Cellular.Sphere (k+1)) := ULift.up ⟨x,hx⟩
  obtain ⟨q,p,hq,hb,hf⟩ := quotientDisk.{u} k
  have fac : Function.FactorsThrough (fill b) q := by
    intro z w h
    rcases hf z w h with rfl | h'
    · rfl
    exact (fill_edge b z ((hb z).mp h')).trans (fill_edge b w ((hb w).mp (h.symm.trans h'))).symm
  let inv := hq.lift (fill b) fac
  have invq (z) : inv (q z) = fill b z := DFunLike.congr_fun (hq.lift_comp (fill b) fac) z
  let S := ULift.{u} ↥(P202.Cellular.Sphere (k+1))
  let v : C(I × S,ULift.{u} (Sphere (k+1))) := ⟨fun z => ULift.up (q (rad (k+1) z)),
    continuous_uliftUp.comp (q.continuous.comp (rad _).continuous)⟩
  have v0 (y : S) : v (0,y) = v (0,b) := by
    apply ULift.ext
    apply congrArg q
    apply ULift.ext
    apply Subtype.ext
    exact (zero_smul ℝ y.down.val).trans (zero_smul ℝ b.down.val).symm
  have v1 (y : S) : v (1,y) = ULift.up p := ULift.ext ((hb _).mpr (rnorm 1 y))
  let f := descend _ _ v v0 v1
  refine ⟨⟨⟨fun z => (f z).down,inv,?_,?_⟩,continuous_uliftDown.comp f.continuous,inv.continuous⟩⟩
  · have ep : inv p = (model.{u} (k+1)).point := by
      rw [← (hb _).mpr (rnorm 1 b),invq]
      exact fill_edge b _ (rnorm 1 b)
    let c := plusMap (show C(TopCat.of S,pt.{u}) from .const _ PUnit.unit)
    refine Cofiber.coneInd c (P := fun z => inv (f z).down = z) ?_ ?_
    · rintro (⟨⟩|⟨⟩)
      · exact (invq _).trans ((fill_rad b b 0).trans (coneCylinder_zero c _))
      · exact ep
    · rintro t (y|⟨⟩)
      · exact (invq _).trans (fill_rad b y t)
      · exact ep.trans (coneCylinder_point c t).symm
  · intro z
    obtain ⟨a,rfl⟩ := hq.surjective z
    obtain ⟨⟨t,y⟩,rfl⟩ := (radQuot b).surjective a
    change (f (inv (q (rad _ (t,y))))).down = _
    rw [invq,fill_rad]
    rfl
end
end IndexGeometry.TOP08.CellPages.Degree

namespace IndexGeometry.TOP08.CellPages.Degree
open CategoryTheory JointTopology.Homotopy P202Specs.Topology C1_1.Spec HDiskClass.Spec
open Submodule
noncomputable section
universe u
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private lemma move (x y : Sphere 1) : ∃ e : Sphere 1 ≃ₜ Sphere 1, e x = y := by
  let R := (ℝ ∙ (x.val - y.val))ᗮ.reflection
  let e : Sphere 1 ≃ₜ Sphere 1 :=
    R.toHomeomorph.subtype fun z => by
      change z ∈ Metric.sphere 0 1 ↔ R z ∈ Metric.sphere 0 1
      simp
  exact ⟨e, Subtype.ext (reflection_sub
    ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere y).symm))⟩

/-- Winding number detects the one-cube class even after abelianization. -/
private lemma detect (x : Sphere 1) :
    Function.Injective (Abelianization.of (G := HPi.Spec.positivePi 0 _ x)) := by
  let L := Complex.orthonormalBasisOneI.repr
  let c : Circle ≃ₜ Sphere 1 := L.toHomeomorph.subtype fun z => by
    change z ∈ Metric.sphere 0 1 ↔ L z ∈ Metric.sphere 0 1
    simp
  obtain ⟨r,hr⟩ := move x (c 1)
  let e := r.trans c.symm
  have hx : e x = 1 := (congrArg c.symm hr).trans (c.symm_apply_apply _)
  let a : PointedMap _ _ x (1 : Circle) := ⟨⟨e,e.continuous⟩,hx⟩
  let b : PointedMap _ _ (1 : Circle) x :=
    ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr hx.symm⟩
  have hi : Function.LeftInverse (HPi.Spec.induced 0 b) (HPi.Spec.induced 0 a) := by
    intro z
    obtain ⟨q,rfl⟩ := C1_1.representatives.1 0 _ x z
    change cubeClass (cubeMap b (cubeMap a q)) = cubeClass q
    exact congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun t => e.symm_apply_apply (q t)))
  obtain ⟨w,_⟩ := JointTopology.Bundles.BCircle.winding.2
  let d := (HPi.Spec.oneEquiv (1 : Circle)).trans w
  let l := d.toMonoidHom.comp (HPi.Spec.induced 0 a)
  intro z z' h
  apply hi.injective
  apply d.injective
  exact congrArg (Abelianization.lift l) h

lemma classifyOne (x : Sphere 1) (f g : PointedMap _ _ x x)
    (h : (H 1).map (TopCat.ofHom f.map) = (H 1).map (TopCat.ofHom g.map)) :
    Nonempty (f.BasedHomotopy g) := by
  obtain ⟨p,q,hq,hb,hf,_⟩ := C1_1.spheres.{0} 0
  obtain ⟨r,hr⟩ := move p x
  have edge (t) : r (q t) = x ↔ t ∈ CubeBoundary 1 := by
    rw [← hr, r.injective.eq_iff, hb]
  let a : CubeMap 1 x := ⟨⟨r ∘ q,r.continuous.comp q.continuous⟩,fun t ht => (edge t).mpr ht⟩
  have fibres (s t) (he : a s = a t) : s = t ∨ a s = x :=
    (hf s t (r.injective he)).imp_right fun hs => (congrArg r hs).trans hr
  obtain ⟨F,hF,_,_,he⟩ := HCubeSphere.descent 0 x a.val
    (r.isQuotientMap.comp hq) edge fibres _ x
  apply (he f g).1.mp
  have heq (b : PointedMap _ _ x x) : F b = cubeMap b a := Subtype.ext (hF b)
  rw [heq,heq]
  let X := TopCat.of (Sphere 1)
  let : PathConnectedSpace X := P202.SpheresDisks.sphere_pathConnected 0
  obtain ⟨e,_,nat⟩ := HHureOne.hurewiczOne.{0}
  let z := Abelianization.of (cubeClass a)
  have eq := nat X X x x f z
  change HHureOne.Spec.H₁.map (TopCat.ofHom f.map) =
    HHureOne.Spec.H₁.map (TopCat.ofHom g.map) at h
  rw [h,← nat X X x x g z] at eq
  exact detect x (congrArg Additive.toMul ((e X x).injective eq))

open JointGeometry.Spectra.Specs ThomFamily FibreEvaluationSpec

theorem degree : FibreSphereDegreeSpec.degree.{u} := by
  intro n a s t h
  let X := space a
  let f : PointedMap _ _ X.point X.point := ⟨s.map.hom,s.map.point_eq⟩
  let g : PointedMap _ _ X.point X.point := ⟨t.map.hom,t.map.point_eq⟩
  have hh : (HDiskClass.Spec.R (n+1)).map (pairMap f) =
      (HDiskClass.Spec.R (n+1)).map (pairMap g) := h
  obtain ⟨e⟩ := homeo.{u} n
  have ht : Nonempty (f.BasedHomotopy g) := by
    cases n with
    | zero => exact homotopyBack e (classifyOne _ _ _ (absolute _ _ _ (lower e f g _ hh)))
    | succ n => exact largeSphere n e f g hh
  obtain ⟨K⟩ := ht
  exact ⟨K.toHomotopy.toContinuousMap,K.map_zero_left,K.map_one_left,fun _ _ => rfl,
    fun t _ => (K.eq_fst t (Set.mem_singleton _)).trans f.point, fun _ _ h => h.elim⟩
end
end IndexGeometry.TOP08.CellPages.Degree
