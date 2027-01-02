import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import Batteries.Tactic.OpenPrivate
noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointTopology.Homotopy.HDiskClass.Spec
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
universe u
namespace IndexGeometry.TOP05.Moore
open SphereDegreeSpec Sequential TriangleSpec

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Triangles
open private sphereStage_step_bijective from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

abbrev obj (i : ℕ) : Spaces.Objects.{u} := ⟨X i,sphereSeq.property _⟩
abbrev T := suspensionSpectrumOf (obj.{u} 0)
abbrev B := stablePiDiagram T.{u}.obj 2

def step (Y : BasedSpace.{u}) (n : ℕ) :=
  AddCommGrpCat.ofHom ((piMap (BasedMap.id (suspension Y)) (n+1)).comp
    (suspendPi Y n)).toAdditive

lemma stepOnto (n : ℕ) : Function.Surjective (B.{u}.map (homOfLE (Nat.le_succ n))) := by
  have h := (sphereStage_step_bijective.{u} n).2
  unfold B stablePiDiagram
  rw [Functor.ofSequence_map_homOfLE_succ]
  unfold stablePiDiagram at h
  rw [Functor.ofSequence_map_homOfLE_succ] at h
  change Function.Surjective (step (T.{u}.obj.stage (0+n)) (0+n))
  change Function.Surjective (step (X.{u} n) (0+n)) at h
  have he : T.{u}.obj.stage (0+n) = X.{u} n := by
    clear h
    rw [Nat.zero_add]
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg suspension ih
  rwa [he]

lemma onto : Function.Surjective (colimit.ι B.{u} 0) := by
  let : PreservesFilteredColimitsOfSize.{0,0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u,u} _
  intro x
  obtain ⟨j,f,y,rfl⟩ := Concrete.exists_hom_ι_eq_of_isColimit B.{u} (colimit.isColimit _) x 0
  clear f
  induction j with
  | zero => exact ⟨y,rfl⟩
  | succ j ih =>
    obtain ⟨z,rfl⟩ := stepOnto j y
    erw [← ConcreteCategory.comp_apply,colimit.w]
    exact ih z

lemma action (m : ℤ) (f : EndSphere.{u} 0) (hf : stem f = m • sphereUnit)
    (x : stablePi T.{u}.obj 2) :
    stablePiMap (freeMap (X := obj 0) (Y := obj 0) f).hom 2 x = m • x := by
  obtain ⟨_,d,hd,_⟩ := sphereDegree.{u}
  let a : B.{u}.obj 0 := Quotient.mk' (q 0)
  let b := (stablePiNatTrans (freeMap (X := obj 0) (Y := obj 0) f).hom 2).app 0
  have hb : b a = m • a := by
    apply (sphereStageBijective.{u} 0).1
    rw [map_zsmul]
    exact hf
  obtain ⟨y,rfl⟩ := onto.{u} x
  let z := d (colimit.ι D.{u} 0 y)
  have hy : y = z • a := by
    apply (sphereStageBijective.{u} 0).1
    apply d.injective
    rw [map_zsmul,map_zsmul]
    change z = z • d sphereUnit
    simp [hd]
  unfold stablePiMap
  erw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply]
  change colimit.ι B.{u} 0 (b y) = _
  rw [hy,map_zsmul (ConcreteCategory.hom b),hb,smul_comm z m,map_zsmul]

lemma multiple : ∃ p : Preadditive (stableCategory.{u}), letI := p
    ∃ hx : IsCGWH (X.{u} 0),
      let A : Spaces.Objects := ⟨X 0,hx⟩
      ∀ (m : ℤ) (f : EndSphere.{u} 0), stem f = m • sphereUnit →
        L.map (freeMap (X := A) (Y := A) f) = m • 𝟙 _ := by
  obtain ⟨S,hS,p,h⟩ := Triangles.spheres.{u}
  have hs : S = sphereSeq := by cases S; cases hS; rfl
  subst S
  letI := p
  obtain ⟨e,he⟩ := h 2
  let V := convenientShift 2 sphereSeq.{u}
  let a : BasedMap (X.{u} 0) (V.obj.stage 0) := BasedMap.id _
  let i : T.{u} ≅ V := liftIso _ (free_iso a (invId _) (fun _ => invId _))
  refine ⟨p,(obj 0).property,?_⟩
  intro A m f hf
  apply (cancel_epi (L.mapIso i).inv).mp
  rw [Preadditive.comp_zsmul,Category.comp_id]
  apply (e T).injective
  rw [he,map_zsmul]
  exact action m f hf _

lemma compute {i : ℕ} (f : EndSphere.{u} i) (e : Orientation.{u} i)
    (m : ℤ) (hm : m ≠ 0) (h : ∀ z, boundary f e z = m * z) :
    Nonempty (cellularH f e 0 ≃+ ZMod m.natAbs) ∧
    (∀ j : ℤ, j ≠ 0 → Subsingleton (cellularH f e j)) ∧
    (m.natAbs = 1 → Subsingleton (cellularH f e 0)) := by
  have hr : (boundary f e).range = AddSubgroup.zmultiples m := by
    ext z
    rw [AddMonoidHom.mem_range,AddSubgroup.mem_zmultiples_iff]
    simp only [h,zsmul_eq_mul,Int.cast_id,mul_comm m]
  have iso : Nonempty (cellularH f e 0 ≃+ ZMod m.natAbs) := by
    unfold cellularH
    rw [if_pos rfl,hr]
    exact ⟨Int.quotientZMultiplesEquivZMod m⟩
  refine ⟨iso,?_,?_⟩
  · intro j hj
    unfold cellularH
    rw [if_neg hj]
    split
    · change Subsingleton ↥(boundary f e).ker
      have zero (x : (boundary f e).ker) : x.val = 0 := by
        have hx : boundary f e x.val = 0 := x.property
        rw [h] at hx
        exact (mul_eq_zero.mp hx).resolve_left hm
      exact ⟨fun x y => Subtype.ext ((zero x).trans (zero y).symm)⟩
    · exact inferInstanceAs (Subsingleton PUnit)
  · intro hu
    haveI : Subsingleton (ZMod m.natAbs) := by rw [hu]; infer_instance
    exact iso.some.injective.subsingleton

theorem sphereMoore : result.{u} := by
  refine ⟨multiple,sphereDegree,?_,?_⟩
  · obtain ⟨⟨d,_⟩,_⟩ := JointGeometry.StableExact.homotopyCofiberExact.{u}
    exact fun A j => ⟨(d A.obj j).symm⟩
  obtain ⟨E,hE,_⟩ := Triangles.suspensionEquivalence.{u}
  obtain ⟨_,d,hd,hs⟩ := sphereDegree.{u}
  refine ⟨E,hE,fun i => ?_⟩
  obtain ⟨hb,ha,e,he⟩ := hs i
  refine ⟨(obj i).property,e,fun m hm => ⟨?_,?_⟩⟩
  · obtain ⟨y,hy⟩ := hb.2 (m • sphereUnit)
    induction y using Quotient.inductionOn' with
    | _ a =>
      obtain ⟨g,hg⟩ := ha a
      exact ⟨g,by unfold stem; rw [hg]; exact hy⟩
  intro f hf
  have h : ∀ z, boundary f e z = m * z := by
    have h1 : boundary f e 1 = m := by
      refine (he f).symm.trans ?_
      change d (stem f) = m
      rw [hf,map_zsmul,hd,zsmul_eq_mul,Int.cast_id,mul_one]
    intro z
    calc
      _ = boundary f e (z • (1 : ℤ)) := by simp
      _ = _ := by rw [map_zsmul,h1,zsmul_eq_mul,Int.cast_id,mul_comm]
  refine ⟨?_,h,compute f e m hm h⟩
  obtain ⟨hc,_,_,_,c,_⟩ := Triangles.freeCofiber (X := obj i) (Y := obj i) f
  exact ⟨hc,⟨(down E (k i + 2)).mapIso (L.mapIso c)⟩⟩

end IndexGeometry.TOP05.Moore
