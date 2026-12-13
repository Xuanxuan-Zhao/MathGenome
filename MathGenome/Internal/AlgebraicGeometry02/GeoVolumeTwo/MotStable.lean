import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStable
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStableCollapse
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStableLimits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStableModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRotation

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOT03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotStableCollapse
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotStableLimits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotStableModel
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotStable
open Mot MotMappingCore MotMappingPointwise SSet
open Mot.MappingUniversal MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
variable {C : SSet.{u}}

/-- Apply naturality to the entire boundary family of arrows into z.
Extend the triangle through η_x and the constant edge first. On the
other triangle cancel η_z relative to the given boundary. -/
theorem zeroOfTransformation [C.Quasicategory] {z : Vertex C}
    (hz : ∀ x, Contractible (mappingSpace z x))
    (η : C ⟶ Arr C) (s : η ≫ src C = 𝟙 C) (t : η ≫ tgt C = SSet.const z) :
    Rotation.Zero z := by
  intro x
  refine ⟨hz x, ?_⟩
  intro n a
  let i := ∂Δ[n].ι
  let f := a ≫ forgetEndpoints x z
  let w := f ≫ act η
  let b : Δ[n] ⟶ Arr C := SSet.const x ≫ η
  let d : Δ[n] ⟶ Arr C := curry (SSet.const z)
  let r : pt ⟶ Arr C := SSet.const z ≫ η
  have rs : r ≫ src C = SSet.const z := by unfold r; rw [Category.assoc,s,Category.comp_id]
  have rt : r ≫ tgt C = SSet.const z := by unfold r; rw [Category.assoc,t,comp_const]
  have hr := readGood r (goodBetween 0 (x := z) (y := z) hz hz r rs rt) (Δ[n] : SSet)
  have de (j : Fin 2) : d ≫ evalAt C 1 j = SSet.const z := by
    unfold d; rw [← end_uncurry,uncurry_curry,comp_const]
  have bs : b ≫ src C = SSet.const x := by unfold b; rw [Category.assoc,s,Category.comp_id]
  have bt : b ≫ tgt C = SSet.const z := by unfold b; rw [Category.assoc,t,comp_const]
  have hb : Square.tri w 0 ≫ edgeRestriction C 2 = i ≫ b := by
    unfold w b; rw [Square.bottom,src,ev, (show f ≫ evalAt C 1 0 = SSet.const x from (MappingUniversal.mem a).1),
        ← Category.assoc,comp_const]
  have hd : Square.tri w 0 ≫ edgeRestriction C 0 = i ≫ d := by
    unfold w d; rw [Square.right]; unfold act; rw [Category.assoc,← CategoryTheory.Functor.map_comp,t]
    apply uncurry_injective
    rw [uncurry_natural_right,comp_const,uncurry_natural_left,uncurry_curry,comp_const]
  obtain ⟨v,l,q,k⟩ := liftSpine i b d (Square.tri w 0) (bt.trans (de 0).symm) hb hd
  have ht : Square.tri w 1 ≫ edgeRestriction C 0 = i ≫ toUnit _ ≫ r := by
    unfold w r; rw [Square.top,tgt,ev,(show f ≫ evalAt C 1 1 = SSet.const z from (MappingUniversal.mem a).2),
        ← Category.assoc (toUnit _),comp_const,← Category.assoc,comp_const]
  obtain ⟨y,yr,ym,yi⟩ := liftRight i (toUnit _ ≫ r) (v ≫ edgeRestriction C 1)
    (Square.tri w 1) (by rw [Category.assoc,rt,comp_const,(faceEnds v).2.1,q]; exact (de 1).symm)
    hr ht (by rw [← Category.assoc,k,Square.seam])
  let g := y ≫ edgeRestriction C 2
  have gs : g ≫ src C = SSet.const x := by
    unfold g; rw [← (faceEnds y).1,ym,(faceEnds v).1,l,bs]
  have gt : g ≫ tgt C = SSet.const z := by
    unfold g; rw [(faceEnds y).2.2,yr,Category.assoc,rs,comp_const]
  refine ⟨restrictTo g gs gt, mapExt ?_⟩
  change i ≫ (y ≫ edgeRestriction C 2) = f
  rw [← Category.assoc,yi,Square.left]; unfold w act; rw [Category.assoc,← CategoryTheory.Functor.map_comp,s,
    CategoryTheory.Functor.map_id,Category.comp_id]

open MotRotation Border

lemma transformationOfEquiv [C.Quasicategory] {f g : C ⟶ C}
    (h : NaturallyEquivalent f g) :
    ∃ a : C ⟶ Arr C, a ≫ src C = f ∧ a ≫ tgt C = g := by
  obtain ⟨j⟩ := h
  obtain ⟨b,_⟩ := Pointwise.representative j.hom
  let a := Pointwise.flip C C 1 b.edge
  have ha : simpOf a = b.edge := Equiv.symm_apply_apply _ _
  refine ⟨a,?_,?_⟩
  · have e : (Mapping C C).δ 1 (simpOf a) = (Mapping C C).δ 1 (simpOf (still f)) := by
      rw [ha,b.src_eq,Cube.flipStill]; exact (δ_comp_σ_succ_apply 0 _).symm
    exact ((endpoint_iff a (still f) 1 1).mp e).trans (stillEnd f 0)
  · have e : (Mapping C C).δ 0 (simpOf a) = (Mapping C C).δ 1 (simpOf (still g)) := by
      rw [ha,b.tgt_eq,Cube.flipStill]; exact (δ_comp_σ_succ_apply 0 _).symm
    exact ((endpoint_iff a (still g) 0 1).mp e).trans (stillEnd g 0)

lemma arrowFromInitialFamily [C.Quasicategory] (f g : C ⟶ C)
    (h : ∀ x y, Contractible (mappingSpace (f.app _ x) y)) :
    ∃ a : C ⟶ Arr C, a ≫ src C = f ∧ a ≫ tgt C = g := by
  have := Pointwise.unitKan.{u}
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have hl (x y : Vertex C) : Local (toUnit C) (f.app _ x) (g.app _ y) := by
    intro K L a b s t _ _ _
    obtain ⟨d,e⟩ := extendContractible (h x _) L (restrictTo a s t)
    refine ⟨_,(MappingUniversal.mem d).1,(MappingUniversal.mem d).2,?_,Cube.unitArrow _ _⟩
    rw [← Category.assoc,e]
    rfl
  obtain ⟨a,l,r,_,_⟩ := relArrowSub (toUnit C) f g
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) hl ⊥ (Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨a,l,r⟩

/-- A map from a left unit to an absorbing initial object points the category.
The absorbing law is needed only objectwise. -/
theorem zeroOfAugmentation [C.Quasicategory] (m : C ⊗ C ⟶ C) {e z : Vertex C}
    (unit : NaturallyEquivalent (lift (SSet.const e) (𝟙 C) ≫ m) (𝟙 C))
    (aug : Edge e z) (hz : ∀ x, Contractible (mappingSpace z x))
    (absorb : ∀ x y, Contractible (mappingSpace (m.app _ (z,x)) y)) :
    Rotation.Zero z := by
  obtain ⟨a,sa,ta⟩ := transformationOfEquiv (MotRotation.sym unit)
  obtain ⟨p,_,l,r⟩ := realizeEdge aug
  let v := toUnit C ≫ p
  let b := curry (lift (uncurry v) (snd Δ[1] C) ≫ m)
  have sideB (i : Fin 2) : b ≫ evalAt C 1 i = lift (v ≫ evalAt C 1 i) (𝟙 C) ≫ m := by
    unfold b; rw [← end_uncurry,uncurry_curry,← Category.assoc,← end_uncurry]
    rfl
  have sb : b ≫ src C = lift (SSet.const e) (𝟙 C) ≫ m := by
    rw [src,sideB]; unfold v; rw [Category.assoc,show p ≫ evalAt C 1 0 = _ from l,comp_const]
  have tb : b ≫ tgt C = lift (SSet.const z) (𝟙 C) ≫ m := by
    rw [tgt,sideB]; unfold v; rw [Category.assoc,show p ≫ evalAt C 1 1 = _ from r,comp_const]
  obtain ⟨d,sd,td⟩ := arrowFromInitialFamily (lift (SSet.const z) (𝟙 C) ≫ m)
    (SSet.const z) (by
      intro x y
      change Contractible (mappingSpace (m.app _ ((SSet.const (X := C) z).app _ x,x)) y)
      rw [constVertex]
      exact absorb x y)
  obtain ⟨w,u,v'⟩ := Comparison.compose a b (ta.trans sb.symm)
  obtain ⟨q,i,j⟩ := Comparison.compose (w ≫ edgeRestriction C 1) d
    (by rw [(faceEnds w).2.1,v',tb,sd])
  exact zeroOfTransformation hz (q ≫ edgeRestriction C 1)
    (by rw [(faceEnds q).1,i,(faceEnds w).1,u,sa]) (by rw [(faceEnds q).2.1,j,td])

abbrev EmptyShape := (∂Δ[0] : SSet.{u})

lemma emptyMaps {A : SSet.{u}} (f g : A ⟶ Mapping EmptyShape C) : f = g := by
  apply uncurry_injective
  ext n x
  exact False.elim (by have h := x.1.property; simp [boundary_zero] at h)

lemma emptySection (f : EmptyShape ⟶ C) :
    ∃ a : C ⟶ cocones f, a ≫ first _ _ = 𝟙 C ∧ first _ _ ≫ a = 𝟙 _ := by
  let b : C ⟶ Arr (Mapping EmptyShape C) := curry (snd _ _ ≫ diagonal _ _)
  let a : C ⟶ cocones f := pack (f := fixedDiagram f) (g := diagonal _ _) (𝟙 C) b
    (emptyMaps _ _) (emptyMaps _ _)
  refine ⟨a,rfl,over_ext ?_ ?_⟩
  · rfl
  · exact uncurry_injective (emptyMaps _ _)

lemma smallN (J : SSet.{u}) (h : Finite J.N) : Small.{v} J.N := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin J.N
  exact small_of_injective e.injective

lemma emptyFinite : Finite EmptyShape.{u}.N := by
  unfold EmptyShape
  infer_instance

lemma existenceEmpty (hc : HasSmallColimits.{u,v} C) :
    ∃ (f : EmptyShape ⟶ C) (c : Vertex (cocones f)), IsColimit f c := by
  have h : Limits.IsInitial EmptyShape.{u} := by
    rw [EmptyShape,boundary_zero]; exact Subcomplex.isInitialBot
  exact ⟨h.to C,hc _ (smallN _ emptyFinite) _⟩

lemma emptyInitial {f : EmptyShape ⟶ C} {c : Vertex (cocones f)}
    (h : IsColimit f c) : ∀ y, Contractible (mappingSpace (apex f c) y) := by
  obtain ⟨a,r,s⟩ := emptySection f
  apply universalRetract (i := 0) a (first _ _) r (apex f c)
  have e : a.app _ (apex f c) = c :=
    ConcreteCategory.congr_hom (NatTrans.congr_app s _) c
  rw [e]
  exact h

lemma emptyPreserved {B : SSet.{u}} {f : EmptyShape ⟶ C} {c : Vertex (cocones f)}
    (h : IsColimit f c) {p : C ⟶ B} (hp : Relations.Preserves.{u,v} p) :
    ∀ y, Contractible (mappingSpace (p.app _ (apex f c)) y) := by
  obtain ⟨d,hd,hi⟩ := hp _ (smallN _ emptyFinite) f c h
  unfold apex
  rw [← hd.1]
  exact emptyInitial hi

/-- An augmentation of the tensor unit to the image of a zero object
suffices. Both initiality and absorption follow from empty colimits. -/
theorem pointedTarget {A : SSet.{u}} [A.Quasicategory] [C.Quasicategory]
    (col : HasSmallColimits.{u,v} A) (a : Vertex A)
    (zero : Rotation.Zero a)
    (σ : A ⟶ C) (pres : Relations.Preserves.{u,v} σ)
    (m : C ⊗ C ⟶ C) (sep : Day.Separately.{v,u} m)
    (b : Vertex A)
    (unit : NaturallyEquivalent (lift (SSet.const (σ.app _ b)) (𝟙 C) ≫ m) (𝟙 C)) :
    ∃ z : Vertex C, Rotation.Zero z := by
  obtain ⟨f,c,hc⟩ := existenceEmpty col
  obtain ⟨d,hd,hi⟩ := pres _ (smallN _ emptyFinite) f c hc
  obtain ⟨p,_⟩ := obtainArrow ((zero b).2)
  obtain ⟨q,_⟩ := obtainArrow ((zero (apex f c)).1)
  let i := edgeOf _ (MappingUniversal.mem p).1 (MappingUniversal.mem p).2
  let j := edgeOf _ (MappingUniversal.mem q).1 (MappingUniversal.mem q).2
  obtain ⟨l,_⟩ := Pointwise.representative
    (HomotopyCategory.homMk i ≫ HomotopyCategory.homMk j)
  refine ⟨_,zeroOfAugmentation m unit (l.map σ) (emptyPreserved hc pres) ?_⟩
  intro x y
  change Contractible (mappingSpace (m.app _ (σ.app _ c.val.1,x)) y)
  rw [← hd.1]
  have h := emptyPreserved hi (sep x).2 y
  change Contractible (mappingSpace (m.app _ (d.val.1,(SSet.const (X := C) x).app _ d.val.1)) y) at h
  rwa [constVertex] at h

lemma finiteCompleteOfLimits (hc : HasSmallColimits.{u,v} C)
    (hl : ∀ J : SSet.{u}, Finite J.N → ∀ f : J ⟶ C, ∃ c, IsLimit f c) :
    Rotation.FiniteComplete C :=
  fun J h f => ⟨hl J h f,hc J (smallN J h) f⟩

lemma suspensionExists [C.Quasicategory] (hc : Rotation.FiniteComplete C)
    {z : Vertex C} (hz : Rotation.Zero z) : ∃ S, Rotation.Suspension z S := by
  obtain ⟨a,l,r⟩ := zeroFamily hz 0 (𝟙 C)
  obtain ⟨w,s,t,h⟩ := completeCorner hc a a 0 rfl
  refine ⟨w ≫ tipAt 1 C,w,?_,?_,?_,rfl,h⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ atI 0 C) s).trans l)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ atI 1 C) s).trans r)
  · have e := ev w (atI 0 C) 1
    rw [← Category.assoc,e.symm,t]
    exact r

lemma stableOfTensor [C.Quasicategory] (hc : Rotation.FiniteComplete C)
    {z : Vertex C} (hz : Rotation.Zero z) {S L R : C ⟶ C}
    (hs : Rotation.Suspension z S) (ht : NaturallyEquivalent S L)
    (l : NaturallyEquivalent (L ≫ R) (𝟙 C)) (r : NaturallyEquivalent (R ≫ L) (𝟙 C)) :
    CategoricalEquivalence S ∧ Rotation.Stable C := by
  have he : CategoricalEquivalence S :=
    ⟨R,MotRotation.join (postcompose ht R) l,MotRotation.join (precompose R ht) r⟩
  exact ⟨he,(MotRotation.criterion hc z hz S hs he).2⟩

open AlgebraicGeometry
open scoped AlgebraicGeometry
open MotSite Mot.Stabilization

theorem sectionOne {k : Type u} [Field k] (d : MOT03.Coordinates k) :
    ∃ a : d.T ⟶ d.W, One d a := by
  let B := MOT03.base k
  let v := AffineSpace.homOfVector (obj d.T).hom (fun _ : PUnit.{u+1} => 1)
  let o := AffineSpace.homOfVector (𝟙 B) (fun _ : PUnit.{u+1} => 0)
  let L := 𝔸(PUnit.{u+1}; B)
  let U := L.basicOpen (AffineSpace.coord B (PUnit.unit : PUnit.{u+1}))
  have hv : v ⁻¹ᵁ U = ⊤ := by
    unfold U v; rw [Scheme.preimage_basicOpen_top,AffineSpace.homOfVector_appTop_coord,Scheme.basicOpen_one]
  have ho : o ⁻¹ᵁ U = ⊥ := by
    unfold U o; rw [Scheme.preimage_basicOpen_top,AffineSpace.homOfVector_appTop_coord,Scheme.basicOpen_zero]
  let j := MotSite.arrow d.puncture ≫ d.affine.hom
  have h : Set.range v ⊆ Set.range j := by
    unfold j
    rw [d.punctureRange]
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have hx : v x ∈ U := show x ∈ v ⁻¹ᵁ U by rw [hv]; trivial
    change o y = v x at hy
    rw [← hy] at hx
    change y ∈ o ⁻¹ᵁ U at hx
    rw [ho] at hx
    exact hx
  have := d.openPuncture
  let l := IsOpenImmersion.lift j v h
  have hl : l ≫ j = v := IsOpenImmersion.lift_fac _ _ _
  have hw : j ≫ (L ↘ B) = (obj d.W).hom := by
    unfold j L B; rw [Category.assoc,d.over]
    exact Over.w ((forgetSite k).map d.puncture)
  have eq : l ≫ (obj d.W).hom = (obj d.T).hom := by
    rw [← hw,← Category.assoc,hl]
    exact AffineSpace.homOfVector_over _ _
  let a : obj d.T ⟶ obj d.W := Over.homMk l eq
  refine ⟨(forgetSite k).preimage a,?_⟩
  unfold Mot.Stabilization.One MotSite.arrow
  rw [Functor.map_preimage]
  exact hl

open Mot.Extension Mot.CompactSmash Mot.Stabilization

/-- Partial specialization of inversion. Coordinates are scheme data alone,
so we can use them with the model returned by inversion. The Nisnevich and
cofiber assertions for that model still require a comparison of models. -/
theorem invertProjectiveLine (charts : MOT03.Expected.construction.{u})
    (inv : Inversion.Expected.inversion.{u}) (k : Type u) [Field k] :
    ∃ (M : Motivic.Model k) (p : Pointed.Construction M) (d : MOT03.Coordinates k)
      (a : d.T ⟶ d.W) (T G : Vertex (category p)),
      Result p ∧ One d a ∧ Marked p d.infinity T ∧ Marked p a G ∧
      Compact.{u+1,u} T ∧ Compact.{u+1,u} G ∧
      ∃ (C D : SM.{u}) (e : Extension.base C ⟶ category p) (x : Vertex (Extension.base C))
        (j : Vertex (strong C D)) (F : Extension.base C ⟶ Extension.base D)
        (σ : category p ⟶ Extension.base D),
        Tensor C p.sm e ∧ Inverse.Same (e.app _ x) T ∧ Presentable.{u+1,u} (Extension.base D) ∧
        Day.Compatible.{u,u+1} D ∧ Underlying j F ∧ Relations.Preserves.{u+1,u} F ∧
        NaturallyEquivalent (e ≫ σ) F ∧ Relations.Preserves.{u+1,u} σ ∧
        Inverse.Invertible D.val (σ.app _ T) ∧ Nonempty (Inversion.Presentation C D x j) ∧
        Inversion.Universal x j := by
  obtain ⟨_,_,_,_,d,_⟩ := charts k
  obtain ⟨a,ha⟩ := sectionOne d
  obtain ⟨M,p,h,C,e,he,I⟩ := inv k
  obtain ⟨⟨T,t⟩,ct⟩ := h.pointed _ _ d.infinity
  obtain ⟨⟨G,g⟩,cg⟩ := h.pointed _ _ a
  obtain ⟨x,D,j,F,σ,rest⟩ := I T (ct T t)
  exact ⟨M,p,d,a,T,G,h,ha,t,g,ct T t,cg G g,C,D,e,x,j,F,σ,he,rest⟩

namespace TensorAction
open Mot.Inverse
variable {A B : SSet.{u}}

lemma trans {x y z : Vertex A} (a : Same x y) (b : Same y z) : Same x z :=
  a.elim fun i => b.elim fun j => ⟨i ≪≫ j⟩

lemma rev {x y : Vertex A} (a : Same x y) : Same y x :=
  a.elim fun i => ⟨i.symm⟩

lemma mapSame (p : A ⟶ B) {x y : Vertex A} (a : Same x y) :
    Same (p.app _ x) (p.app _ y) :=
  a.elim fun i => ⟨(mapHomotopyCategory p).mapIso i⟩

lemma atVertex {f g : A ⟶ B} (h : NaturallyEquivalent f g) (x : Vertex A) :
    Same (f.app _ x) (g.app _ x) := by
  rw [← MotRotation.Inverse.evalName f x,← MotRotation.Inverse.evalName g x]
  exact mapSame (MappingCore.evaluate B x) h

lemma pairSame {x y : Vertex A} {z w : Vertex B} (a : Same x y) (b : Same z w) :
    Same (C := A ⊗ B) (x,z) (y,w) := by
  have h := mapSame (lift (𝟙 A) (SSet.const z)) a
  have k := mapSame (lift (SSet.const y) (𝟙 B)) b
  change Same (C := A ⊗ B) (x,(SSet.const (X := A) z).app _ x)
    (y,(SSet.const (X := A) z).app _ y) at h
  change Same (C := A ⊗ B) ((SSet.const (X := B) y).app _ z,z)
    ((SSet.const (X := B) y).app _ w,w) at k
  rw [constVertex,constVertex] at h k
  exact trans h k

def pairPower (A : SSet.{u}) : A ⊗ A ⟶ power A 2 where
  app _ := ↾fun x i => if i = 0 then x.1 else x.2
  naturality := by
    intros
    ext x
    funext i
    change (if i = 0 then _ else _) = A.map _ (if i = 0 then _ else _)
    split <;> rfl

lemma segalSame (D : SymmetricMonoidal.{u}) {x y : Vertex (value D.val 2)}
    (h : ∀ i, Same ((Mot.projection D.val 2 i).app _ x) ((Mot.projection D.val 2 i).app _ y)) :
    Same x y := by
  obtain ⟨p,l,_⟩ := D.property 2
  let f := segalMap D.val 2
  have e (z : Vertex (value D.val 2)) :
      (pairPower (value D.val 1)).app _ ((Mot.projection D.val 2 0).app _ z,
        (Mot.projection D.val 2 1).app _ z) = f.app _ z := by
    funext i; fin_cases i <;> rfl
  have k := mapSame (pairPower (value D.val 1)) (pairSame (h 0) (h 1))
  rw [e,e] at k
  exact trans (rev (atVertex l x)) (trans (mapSame p k) (atVertex l y))

variable {D : SymmetricMonoidal.{u}} {m : value D.val 1 ⊗ value D.val 1 ⟶ value D.val 1}

/-- Identify the existential Segal product with the chosen Day multiplication. -/
lemma product (ht : Day.Tensor D m) (x y z : Vertex (value D.val 1)) :
    ProductAt D.val x y z ↔ Same (m.app _ (x,y)) z := by
  obtain ⟨p,l,r,t⟩ := ht
  have a : Same ((Mot.projection D.val 2 0).app _ (p.app _ (x,y))) x := atVertex l (x,y)
  have b : Same ((Mot.projection D.val 2 1).app _ (p.app _ (x,y))) y := atVertex r (x,y)
  have c := atVertex t (x,y)
  constructor
  · rintro ⟨w,i,j,k⟩
    have h : Same (p.app _ (x,y)) w := by
      apply segalSame D
      intro n
      fin_cases n
      · exact trans a (rev i)
      · exact trans b (rev j)
    exact trans (rev c) (trans (mapSame (Monoidal.fold D.val) h) k)
  · exact fun h => ⟨_,a,b,trans c h⟩

def mul (p : A ⊗ A ⟶ A) (x : Vertex A) := lift (SSet.const x) (𝟙 A) ≫ p

lemma congrMul (p : A ⊗ A ⟶ A) {x y : Vertex A} (h : Same x y) :
    NaturallyEquivalent (mul p x) (mul p y) := by
  let k := curry ((β_ A A).hom ≫ p)
  have e (a : Vertex A) : k.app _ a = Named (mul p a) := by
    have w : SSet.const (X := pt) a ≫ k = name (mul p a) := by
      unfold k name mul
      rw [← curry_natural_left]
      apply congrArg curry
      rw [← Category.assoc,← Category.assoc]
      congr 1
    have r := ConcreteCategory.congr_hom (NatTrans.congr_app w (Opposite.op ⦋0⦌)) PUnit.unit
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,constVertex] at r
    exact r
  have g := mapSame k h
  rw [e,e] at g
  exact g

/-- The action laws needed below, written at functor level to retain the
equivalences on families. -/
structure Laws (D : SymmetricMonoidal.{u}) (m : value D.val 1 ⊗ value D.val 1 ⟶ value D.val 1) : Prop where
  unit : ∀ e, UnitAt D.val e → NaturallyEquivalent (mul m e) (𝟙 _)
  assoc : ∀ x y, NaturallyEquivalent (mul m x ≫ mul m y) (mul m (m.app _ (y,x)))
  comm : ∀ x y, Same (m.app _ (x,y)) (m.app _ (y,x))

lemma inverseFactor (ht : Day.Tensor D m) (laws : Laws D m)
    {s g t : Vertex (value D.val 1)} (factor : ProductAt D.val s g t)
    (inv : Invertible D.val t) :
    ∃ e v w, UnitAt D.val e ∧ ProductAt D.val t v e ∧ ProductAt D.val g v w ∧
      ProductAt D.val s w e ∧ NaturallyEquivalent (mul m s ≫ mul m w) (𝟙 _) ∧
      NaturallyEquivalent (mul m w ≫ mul m s) (𝟙 _) := by
  obtain ⟨v,e,u,h⟩ := inv
  let w := m.app _ (g,v)
  have a := atVertex (laws.assoc g s) v
  have b : Same (m.app _ (s,w)) (m.app _ (m.app _ (s,g),v)) := by
    unfold mul at a
    change Same (m.app _ ((SSet.const (X := value D.val 1) s).app _ _,
      m.app _ ((SSet.const (X := value D.val 1) g).app _ v,v)))
      (m.app _ ((SSet.const (X := value D.val 1) (m.app _ (s,g))).app _ v,v)) at a
    simp only [constVertex] at a
    exact a
  have c : Same (m.app _ (s,w)) e :=
    trans b (trans (mapSame m (pairSame ((product ht _ _ _).mp factor)
        (show Same v v from ⟨Iso.refl _⟩))) ((product ht _ _ _).mp h))
  refine ⟨e,v,w,u,h,(product ht _ _ _).mpr ⟨Iso.refl _⟩,(product ht _ _ _).mpr c,?_,?_⟩
  · exact MotRotation.join (laws.assoc s w)
      (MotRotation.join (congrMul m (trans (laws.comm w s) c)) (laws.unit e u))
  · exact MotRotation.join (laws.assoc w s)
      (MotRotation.join (congrMul m c) (laws.unit e u))

end TensorAction

open TensorAction
/-- Assemble the categorical part once the tensor coherences, finite limits
and the suspension comparison have been supplied. -/
theorem stableFromAction {k : Type u} [Field k] {M : Motivic.Model k}
    (p : Pointed.Construction M) (D : SM.{u}) (σ : category p ⟶ Extension.base D)
    (pres : Relations.Preserves.{u+1,u} σ)
    (present : Presentable.{u+1,u} (Extension.base D))
    (m : Extension.base D ⊗ Extension.base D ⟶ Extension.base D)
    (ht : Day.Tensor D m) (sep : Day.Separately.{u,u+1} m) (laws : Laws D m)
    (b : Vertex (category p)) (unit : Inverse.UnitAt D.val (σ.app _ b))
    (limits : ∀ J : SSet.{u+1}, Finite J.N → ∀ f : J ⟶ Extension.base D, ∃ c, IsLimit f c)
    {s g t : Vertex (Extension.base D)} (factor : Inverse.ProductAt D.val s g t)
    (inv : Inverse.Invertible D.val t)
    (comparison : ∀ z, Rotation.Zero z → ∀ S, Rotation.Suspension z S →
      NaturallyEquivalent S (mul m s)) :
    StableTarget D t g s := by
  obtain ⟨_,q,_⟩ := present.1
  obtain ⟨_,r,_⟩ := p.presentable.1
  have : (Extension.base D).Quasicategory := q
  have : (category p).Quasicategory := r
  obtain ⟨a,i,j,_⟩ := p.smash
  obtain ⟨z,hz⟩ := pointedTarget p.presentable.2 a (fun x => ⟨i x,j x⟩) σ pres m sep b
    (laws.unit _ unit)
  have hc := finiteCompleteOfLimits present.2 limits
  obtain ⟨S,hS⟩ := suspensionExists hc hz
  have he := comparison z hz S hS
  obtain ⟨e,v,w,hu,hi,hg,hs,l,h⟩ := inverseFactor ht laws factor inv
  exact ⟨z,e,v,w,m,S,hz,hc,hu,hi,hg,hs,ht,sep,hS,he,stableOfTensor hc hz hS he l h⟩


/-- Use the chart coordinates to recognize the line projection even though
the chosen point in the skeleton need only be isomorphic to Spec k. -/
lemma chartProjection {k : Type u} [Field k] (d : MOT03.Coordinates k) :
    ∃ p : d.U ⟶ d.T, Motivic.Line (nerve.edgeMk p).edge := by
  have := d.point
  let i := asIso (obj d.T).hom
  let q : obj d.U ⟶ obj d.T := Over.homMk ((obj d.U).hom ≫ i.inv)
    (by rw [Category.assoc,show (obj d.T).hom = i.hom from rfl,i.inv_hom_id,Category.comp_id])
  let p : d.U ⟶ d.T := (forgetSite k).preimage q
  let J : 𝔸(PUnit.{u+1}; MOT03.base k) ≅ 𝔸(PUnit.{u+1}; (obj d.T).left) :=
    ⟨AffineSpace.map _ i.inv,AffineSpace.map _ i.hom,
      by rw [← AffineSpace.map_comp,i.inv_hom_id,AffineSpace.map_id],
      by rw [← AffineSpace.map_comp,i.hom_inv_id,AffineSpace.map_id]⟩
  refine ⟨p,d.U,d.T,p,rfl,d.affine ≪≫ J,?_⟩
  change (d.affine.hom ≫ AffineSpace.map _ i.inv) ≫ _ = ((forgetSite k).map p).left
  unfold p
  rw [Functor.map_preimage,Category.assoc,AffineSpace.map_over,← Category.assoc,d.over]
  rfl

theorem contractChart {k : Type u} [Field k] {M : Motivic.Model k}
    (p : Pointed.Construction M) (d : MOT03.Coordinates k)
    {A : SSet.{u+1}} (F : category p ⟶ A) :
    ∃ a : d.U ⟶ d.T, Good ((MOT03.represented M).app _ (nerve.edgeMk a).edge) ∧
      Good ((generators p ≫ F).app _ (nerve.edgeMk a).edge) := by
  obtain ⟨a,ha⟩ := chartProjection d
  have h : Good ((MOT03.represented M).app _ (nerve.edgeMk a).edge) :=
    M.line.inverts _ ⟨_,ha,rfl⟩
  exact ⟨a,h,good_map (p.free ≫ F) h⟩

end GeoVolumeTwo.MotStable
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
namespace GeoVolumeTwo.MotStable
open Mot MotMappingCore MotMappingPointwise SSet
open Mot.MappingUniversal MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MotRotation Border MappingUniversal.Square
namespace Suspension
variable {A B C J K : SSet.{u}} {j k : Δ[1] ⟶ J}

lemma legMap (a : K ⟶ Arr (Mapping J A)) (p : A ⟶ B) (j : Δ[1] ⟶ J) :
    legOver (a ≫ act ((ihom J).map p)) j = legOver a j ≫ act (act p) := by
  have e : (ihom J).map p ≫ (pre j).app B = (pre j).app A ≫ act p :=
    (pre j).naturality p
  unfold legOver act
  rw [Category.assoc,Category.assoc,← Functor.map_comp,← Functor.map_comp,e]

lemma normalMap {a : K ⟶ Arr (Mapping J A)} {s : K ⟶ SqC A} (p : A ⟶ B)
    (h : Normal 0 a j k s) :
    Normal 0 (a ≫ act ((ihom J).map p)) j k (s ≫ act (act p)) := by
  unfold MotRotation.Normal NormalLeg
  simp only [legMap,triMap,h.1.1,h.1.2,h.2.1,h.2.2,degMap,edgeMap,and_self]

lemma mapConeAt (p : A ⟶ B) (y : Vertex (Mapping J A))
    (c : Vertex (coneAt 0 y)) (h : Universal 0 c) (hj : Finite J.N)
    (hp : Relations.Preserves.{u,v} p) :
    ∃ d : Vertex (coneAt 0 (((ihom J).map p).app _ y)), Universal 0 d ∧
      d.val.1 = p.app _ c.val.1 ∧ d.val.2 = (act ((ihom J).map p)).app _ c.val.2 := by
  obtain ⟨f,rfl⟩ := MotRotation.unname y
  rw [postName]
  unfold coneAt at *
  revert c
  rw [constName,constName]
  intro c h
  obtain ⟨d,a,b⟩ := hp J (smallN J hj) f c h
  exact ⟨d,b,a⟩

lemma squareEval (p : A ⟶ B) (i l : Fin 2) :
    act (act p) ≫ atI i _ ≫ atI l B = (atI i _ ≫ atI l A) ≫ p := by
  unfold atI act
  rw [← Category.assoc,evaluateMap,Category.assoc,evaluateMap,Category.assoc]

lemma leftMap (p : A ⟶ B) (i : Fin 2) :
    act (act p) ≫ side i B = side i A ≫ act p := by
  unfold side act atI
  rw [← Functor.map_comp,← Functor.map_comp,evaluateMap]

lemma evalEq {X Y Z : SSet.{u}} {a : X ⟶ Y} {b : Y ⟶ Z} {f : X ⟶ Z}
    (e : a ≫ b = f) (x : Vertex X) : b.app _ (a.app _ x) = f.app _ x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e _) x


/-- Only colimits in the source are needed for the cocone criterion.
Normalize a colimit, then use the retraction onto square completions. -/
lemma sectionInitial [A.Quasicategory] (col : HasSmallColimits.{u,v} A)
    (hj : Finite J.N)
    (q : CategoryTheory.IsPushout (stdSimplex.δ (Fin.rev 0)) (stdSimplex.δ (Fin.rev 0)) j k)
    (s : Vertex (SqC A)) (y : Vertex (Mapping J A))
    (l : ((pre j).app A).app _ y = (atI 0 _).app _ s)
    (r : ((pre k).app A).app _ y = (side 0 A).app _ s)
    (a : Rotation.completions s 0 ⟶ coneAt 0 y)
    (ha : MotRotation.Normal 0 (a ≫ Span.hom) j k (incSq s 0))
    (ta : a ≫ Span.obj = incSq s 0 ≫ tipAt 1 A)
    (hs : Rotation.Pushout s) :
    Universal 0 (a.app _ (Rotation.chosen s 0)) := by
  have : (coneAt 0 y).Quasicategory := pathsQuasi _ _
  obtain ⟨c,h⟩ : ∃ c : Vertex (coneAt 0 y), Universal 0 c := by
    obtain ⟨f,rfl⟩ := MotRotation.unname y
    unfold coneAt
    rw [constName]
    exact col J (smallN J hj) f
  obtain ⟨d,w,n,u⟩ := normalCone q c h
  obtain ⟨b,bp,bt,bl⟩ := Frame.make 0 (diagonal J A) _ _ (d ≫ Span.hom)
    (Span.sides d).1 (Span.sides d).2
  have hn : MotRotation.Normal 0 (b ≫ Frame.line) j k w := bl.symm ▸ n
  obtain ⟨i,m,t⟩ := normalBounds b w hn
  rw [bp,comp_const,const_comp,l] at i
  rw [bp,comp_const,const_comp,r] at m
  obtain ⟨g,eg⟩ := squareLift s 0 w i m
  have E : g ≫ a = d := by
    apply Span.ext
    · rw [Category.assoc,ta,← Category.assoc,eg]; exact t.symm.trans bt
    · have nn := normalPre ha g
      rw [eg,← Category.assoc] at nn
      exact normalUnique q nn n
  obtain ⟨z,hz⟩ := squareRetraction q s y l r a ha
  exact (universalSection a z hz (g.app _ PUnit.unit)
    (by rw [evalEq E PUnit.unit]; exact u) _).mp hs

theorem preservesPushout [A.Quasicategory] [B.Quasicategory]
    (col : HasSmallColimits.{u,v} A) {p : A ⟶ B} (hp : Relations.Preserves.{u,v} p)
    (s : Vertex (SqC A)) (hs : Rotation.Pushout s) :
    Rotation.Pushout ((act (act p)).app _ s) := by
  let w : pt ⟶ SqC A := SSet.const s
  obtain ⟨J,hJ,j,k,d,l,r,q⟩ := cornerDiagram (w ≫ atI 0 _) (w ≫ side 0 A) 0 (meet 0 w).symm
  let y : Vertex (Mapping J A) := d.app _ PUnit.unit
  have e : w.app (Opposite.op ⦋0⦌) PUnit.unit = s := constVertex _ _
  have l' := evalEq l PUnit.unit
  have r' := evalEq r PUnit.unit
  simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,e] at l' r'
  obtain ⟨a,ha,ta⟩ := squareSection q s y l' r'
  let x := Rotation.chosen s 0
  have h := sectionInitial col hJ q s y l' r' a ha ta hs
  obtain ⟨b,hb,u,t⟩ := mapConeAt p y _ h hJ hp
  apply normalPoint q _ _ _ _ b hb
  · have n := normalPre ha (SSet.const (X := pt) x)
    rw [const_comp,const_comp] at n
    have g := normalMap p n
    rw [const_comp,const_comp] at g
    change MotRotation.Normal 0 (SSet.const b.val.2) _ _ _
    rw [t]
    exact g
  · change b.val.1 = _
    exact u.trans ((congrArg (p.app _) (evalEq ta x)).trans (evalEq (squareEval p 1 1) s).symm)
  · exact (evalEq ((pre j).naturality p) y).trans ((congrArg ((act p).app _) l').trans
      (evalEq (evaluateMap (act p) 0) s).symm)
  · exact (evalEq ((pre k).naturality p) y).trans ((congrArg ((act p).app _) r').trans
      (evalEq (leftMap p 0) s).symm)

/-- Extend legs with terminal targets across any subcomplex containing all
vertices. The terminal vertices may vary over the parameter. -/
lemma extendTerminal [C.Quasicategory] (L : K.Subcomplex)
    (all : ∀ x : Vertex K, x ∈ L.obj _) (f : K ⟶ C)
    (a : (L : SSet) ⟶ Arr C) (s : a ≫ src C = L.ι ≫ f)
    (h : ∀ x : Vertex (L : SSet), Universal 1 ((a ≫ tgt C).app _ x)) :
    ∃ b : K ⟶ Arr C, b ≫ src C = f ∧ L.ι ≫ b = a := by
  have := Pointwise.unitKan.{u}
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  let v (x : Vertex K) := (a ≫ tgt C).app _ ⟨x,all x⟩
  have localV (x : Vertex C) (y : Vertex K) : Local (toUnit C) x (v y) := by
    intro T U e d m n _ _ _
    obtain ⟨b,l⟩ := extendContractible (h ⟨y,all y⟩ x) U (restrictTo e m n)
    refine ⟨_,(MappingUniversal.mem b).1,(MappingUniversal.mem b).2,?_,Cube.unitArrow _ _⟩
    rw [← Category.assoc,l]
    rfl
  obtain ⟨g,_,eg,w⟩ := relativeLift (toUnit C) (toUnit K) L (a ≫ tgt C)
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) v (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => localV _ _)
  obtain ⟨b,l,_,_,r⟩ := relArrowSub (toUnit C) f g
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) (fun x y => w y ▸ localV _ y)
    L a s eg.symm (Cube.unitArrow _ _)
  exact ⟨b,l,r⟩

def Reduced (w : K ⟶ SqC C) : Prop :=
  (∀ x : Vertex K, Universal 1 ((w ≫ atI 0 _ ≫ tgt C).app _ x)) ∧
  (∀ x : Vertex K, Universal 1 ((w ≫ atI 1 _ ≫ src C).app _ x)) ∧
  (∀ x : Vertex K, Rotation.Pushout (w.app _ x))

lemma initialFrame [C.Quasicategory] (col : HasSmallColimits.{u,v} C)
    (hj : Finite J.N)
    (p : CategoryTheory.IsPushout (stdSimplex.δ (Fin.rev 0)) (stdSimplex.δ (Fin.rev 0)) j k)
    (F : K ⟶ Frame 0 (diagonal J C)) (w : K ⟶ SqC C)
    (h : MotRotation.Normal 0 (F ≫ Frame.line) j k w)
    (hw : ∀ x : Vertex K, Rotation.Pushout (w.app _ x)) (x : Vertex K) :
    Universal 0 (Frame.pin (F.app _ x)) := by
  obtain ⟨u,v,t⟩ := normalBounds F w h
  let s := w.app (Opposite.op ⦋0⦌) x
  obtain ⟨a,n,z⟩ := squareSection p s (Frame.proj.app _ (F.app _ x))
    (evalEq u x).symm (evalEq v x).symm
  have i := sectionInitial col hj p s _ (evalEq u x).symm (evalEq v x).symm a n z (hw x)
  have l := normalPre n (SSet.const (X := pt) (Rotation.chosen s 0))
  have r := normalPre h (SSet.const (X := pt) x)
  rw [const_comp,const_comp] at l r
  have g := normalUnique p l r
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app g (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at e
  have eq : a.app _ (Rotation.chosen s 0) = Frame.pin (F.app _ x) :=
    Subtype.ext (Prod.ext ((evalEq z _).trans (evalEq t x).symm) e)
  exact eq ▸ i

lemma extendReduced [C.Quasicategory] (hc : HasSmallColimits.{u,v} C)
    (L : K.Subcomplex) (all : ∀ x : Vertex K, x ∈ L.obj _)
    (w : (L : SSet) ⟶ SqC C) (h : Reduced w)
    (f : K ⟶ C) (e : w ≫ tipAt 0 C = L.ι ≫ f) :
    ∃ b : K ⟶ C, L.ι ≫ b = w ≫ tipAt 1 C := by
  obtain ⟨a,l,r⟩ := extendTerminal L all f (w ≫ atI 0 _) ((Category.assoc _ _ _).trans e)
    (by rw [Category.assoc]; exact h.1)
  obtain ⟨b,m,n⟩ := extendTerminal L all f (w ≫ side 0 _)
    ((meet 0 w).trans ((Category.assoc _ _ _).trans e))
    (by rw [side,tgt,ev,Category.assoc]; exact h.2.1)
  obtain ⟨J,hJ,j,k,d,i,o,p⟩ := cornerDiagram a b 0 (l.trans m.symm)
  obtain ⟨u,hu,t,l₁,l₂⟩ := normalExists p w
  have base : u ≫ atI 0 _ = L.ι ≫ d := by
    apply cornerExt p
    · rw [l₁,Category.assoc,i,r]
    · rw [l₂,Category.assoc,o,n]
  obtain ⟨F,hF,hT,hU⟩ := Frame.make 0 (diagonal J C) _ _ u base t
  have init := initialFrame hc hJ p F w (by rw [hU]; exact hu) h.2.2
  have := Frame.inner 0 (diagonal J C)
  obtain ⟨g,_,hg,_⟩ := relativeLift Frame.proj d L F hF
    (fun x => F.app _ ⟨x,all x⟩) (fun x => evalEq hF ⟨x,all x⟩) (fun _ => rfl)
    (fun _ _ _ => Frame.localOfUniversal _ _ (init _))
  exact ⟨g ≫ Frame.tip,by rw [← Category.assoc,hg]; exact hT⟩

lemma compareReduced [C.Quasicategory] (hc : HasSmallColimits.{u,v} C)
    {w v : K ⟶ SqC C} (h : Reduced w) (g : Reduced v)
    (e : w ≫ tipAt 0 C = v ≫ tipAt 0 C) :
    NaturallyEquivalent (w ≫ tipAt 1 C) (v ≫ tipAt 1 C) := by
  have pair {X : SSet.{u}} (a b : K ⟶ X) (P : Vertex X → Prop)
      (u : ∀ x : Vertex K, P (a.app _ x)) (t : ∀ x : Vertex K, P (b.app _ x))
      (x : Vertex (Cube.endsI K : SSet)) : P ((Cube.pairI a b).app _ x) := by
    change P (if (x.val.2 0).down = 0 then _ else _)
    split
    · exact u _
    · exact t _
  have hh : Reduced (Cube.pairI w v) := by
    unfold Reduced
    rw [Cube.pairPostI,Cube.pairPostI]
    exact ⟨pair _ _ _ h.1 g.1,pair _ _ _ h.2.1 g.2.1,pair _ _ _ h.2.2 g.2.2⟩
  obtain ⟨q,hq⟩ := extendReduced hc _ Cube.covers _ hh (fst _ _ ≫ v ≫ tipAt 0 C)
    (by rw [Cube.pairPostI,e,Cube.pairSame])
  exact Cube.interpolate _ _ q (by rw [hq,Cube.pairPostI])

def family (p : A ⊗ K ⟶ B) (s : Vertex (SqC A)) : K ⟶ SqC B :=
  curry (curry (lift (uncurry (uncurry (SSet.const (X := K) s)))
    (snd _ _ ≫ snd _ _) ≫ p))

def restrict (p : A ⊗ K ⟶ B) (x : Vertex K) := lift (𝟙 A) (SSet.const x) ≫ p

lemma atPoint (p : A ⊗ K ⟶ B) (s : Vertex (SqC A)) (x : Vertex K) :
    (family p s).app _ x = (act (act (restrict p x))).app _ s := by
  have h : SSet.const (X := pt) x ≫ family p s =
      SSet.const s ≫ act (act (restrict p x)) := by
    apply uncurry_injective
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_natural_left,family,uncurry_curry,uncurry_curry,
      act,uncurry_natural_right,act,uncurry_natural_right,restrict,← Category.assoc,← Category.assoc]
    congr 1
  rw [const_comp,const_comp] at h
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit
  rwa [constVertex,constVertex] at e

lemma corner (p : A ⊗ K ⟶ B) (s : Vertex (SqC A)) (i l : Fin 2) :
    family p s ≫ atI i _ ≫ atI l B =
      lift (SSet.const ((atI i _ ≫ atI l A).app _ s)) (𝟙 K) ≫ p := by
  rw [← Category.assoc,atI,atI,← end_uncurry,← end_uncurry,
    uncurry_natural_left,family,uncurry_curry,uncurry_curry,← Category.assoc,← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc,lift_fst]
    rw [← uncurry_natural_left,end_uncurry,end_uncurry,Category.assoc,const_comp]
  · rfl


lemma preservesComp {p : A ⟶ B} {q : B ⟶ C}
    (hp : Relations.Preserves.{u,v} p) (hq : Relations.Preserves.{u,v} q) :
    Relations.Preserves.{u,v} (p ≫ q) := by
  intro J hj f c h
  obtain ⟨d,⟨e,l⟩,hd⟩ := hp J hj f c h
  obtain ⟨b,⟨i,r⟩,hb⟩ := hq J hj _ d hd
  refine ⟨b,⟨?_,?_⟩,hb⟩
  · rw [i,e]; rfl
  · rw [r,l,Functor.map_comp,Functor.map_comp]; rfl

open TensorAction
lemma terminalImage [A.Quasicategory] [B.Quasicategory]
    (hc : HasSmallColimits.{u,v} A) {a : Vertex A} {b : Vertex B}
    (ha : Rotation.Zero a) (hb : Rotation.Zero b)
    {p : A ⟶ B} (hp : Relations.Preserves.{u,v} p) : Universal 1 (p.app _ a) := by
  obtain ⟨f,c,h⟩ := existenceEmpty hc
  have e := universalIso (i := 0) b (p.app _ (apex f c)) (fun y => (hb y).1) (emptyPreserved h hp)
  have d := universalIso (i := 0) (apex f c) a (emptyInitial h) (fun y => (ha y).1)
  obtain ⟨i⟩ := TensorAction.trans e (mapSame p d)
  obtain ⟨r,w⟩ := representative i.hom
  obtain ⟨q,l,s,t⟩ := realizeEdge r
  apply moveAlong (i := 1) (x := b) q s t _ (fun y => (hb y).2)
  rw [l,good_iff,w]
  exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩

lemma reducedFamily [A.Quasicategory] [B.Quasicategory]
    (col : HasSmallColimits.{u,v} A)
    {a : Vertex A} {b : Vertex B} (ha : Rotation.Zero a) (hb : Rotation.Zero b)
    {p : A ⊗ K ⟶ B} (hp : ∀ x, Relations.Preserves.{u,v} (restrict p x))
    (s : Vertex (SqC A)) (hs : Rotation.Pushout s)
    (l : (atI 0 _ ≫ atI 1 A).app _ s = a) (r : (atI 1 _ ≫ atI 0 A).app _ s = a) :
    Reduced (family p s) := by
  have e (i j : Fin 2) (h : (atI i _ ≫ atI j A).app _ s = a) (x : Vertex K) :
      Universal 1 ((family p s ≫ atI i _ ≫ atI j B).app _ x) := by
    rw [corner,h]
    change Universal 1 (p.app _ ((SSet.const (X := K) a).app _ x,x))
    rw [constVertex]
    have u := terminalImage col ha hb (hp x)
    change Universal 1 (p.app _ (a,(SSet.const (X := A) x).app _ a)) at u
    rwa [constVertex] at u
  refine ⟨e 0 1 l,e 1 0 r,fun x => ?_⟩
  rw [atPoint]
  exact preservesPushout col (hp x) s hs

lemma reducedPre {z : Vertex C} (hz : Rotation.Zero z) {H : C ⟶ SqC C}
    (l : H ≫ atI 0 _ ≫ tgt C = SSet.const z)
    (r : H ≫ atI 1 _ ≫ src C = SSet.const z)
    (h : ∀ x : Vertex C, Rotation.Pushout (H.app _ x)) (p : K ⟶ C) :
    Reduced (p ≫ H) := by
  unfold Reduced
  rw [Category.assoc,l,comp_const,Category.assoc,r,comp_const]
  exact ⟨fun x => by rw [constVertex]; exact fun y => (hz y).2,
    fun x => by rw [constVertex]; exact fun y => (hz y).2,fun x => h (p.app _ x)⟩

/-- A family of left adjoints out of a pointed category takes a suspension
square to the suspension of the family of images of its input. -/
theorem compareFamily [A.Quasicategory] [B.Quasicategory]
    (col : HasSmallColimits.{u,v} A)
    (hl : HasSmallColimits.{u,v} B) {a : Vertex A} {b : Vertex B}
    (ha : Rotation.Zero a) (hb : Rotation.Zero b)
    {S : A ⟶ A} {R : B ⟶ B} (hs : Rotation.Suspension a S) (hr : Rotation.Suspension b R)
    {p : A ⊗ K ⟶ B} (hp : ∀ x, Relations.Preserves.{u,v} (restrict p x))
    (e : Vertex A) :
    NaturallyEquivalent ((lift (SSet.const e) (𝟙 K) ≫ p) ≫ R)
      (lift (SSet.const (S.app _ e)) (𝟙 K) ≫ p) := by
  obtain ⟨F,f,l,r,t,h⟩ := hs
  obtain ⟨G,g,i,j,k,u⟩ := hr
  let E := lift (SSet.const e) (𝟙 K) ≫ p
  have L := reducedPre hb i j u E
  have H := reducedFamily col ha hb hp (F.app _ e) (h e)
    ((evalEq l e).trans (constVertex _ _)) ((evalEq r e).trans (constVertex _ _))
  have W : (E ≫ G) ≫ tipAt 0 B = family p (F.app _ e) ≫ tipAt 0 B := by
    have y : G ≫ atI 0 _ ≫ atI 0 B = 𝟙 _ := g
    rw [Category.assoc,tipAt,y,Category.comp_id,corner,evalEq f e]
    rfl
  have U := compareReduced hl L H W
  have y : G ≫ atI 1 _ ≫ atI 1 B = R := k
  rw [Category.assoc,tipAt,y,corner,evalEq t e] at U
  exact U

/-- Suspension after applying σ is multiplication by the image of the
suspended unit. No preservation of a chosen zero object on the nose is used. -/
theorem tensorFormula [A.Quasicategory] [B.Quasicategory]
    (col : HasSmallColimits.{u,v} A)
    (hl : HasSmallColimits.{u,v} B) {a : Vertex A} {b : Vertex B}
    (ha : Rotation.Zero a) (hb : Rotation.Zero b)
    {S : A ⟶ A} {R : B ⟶ B} (hs : Rotation.Suspension a S) (hr : Rotation.Suspension b R)
    {σ : A ⟶ B} (hσ : Relations.Preserves.{u,v} σ)
    {m : B ⊗ B ⟶ B} (sep : Day.Separately.{v,u} m)
    (e : Vertex A) (unit : NaturallyEquivalent (mul m (σ.app _ e)) (𝟙 B))
    {s : Vertex A} (circle : Mot.Inverse.Same (S.app _ e) s) :
    NaturallyEquivalent R (mul m (σ.app _ s)) := by
  let p := (σ ⊗ₘ 𝟙 B) ≫ m
  have l (x : Vertex A) :
      lift (SSet.const x) (𝟙 B) ≫ p = mul m (σ.app _ x) := by
    unfold p mul
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have r (x : Vertex B) : restrict p x = σ ≫ lift (𝟙 B) (SSet.const x) ≫ m := by
    unfold restrict p
    rw [← Category.assoc,← Category.assoc]
    congr 1
  have h := compareFamily col hl ha hb hs hr (p := p)
    (fun x => by rw [r]; exact preservesComp hσ (sep x).2) e
  rw [l,l] at h
  have v := postcompose unit R
  rw [Category.id_comp] at v
  exact MotRotation.join (MotRotation.sym v) (MotRotation.join h (congrMul m (mapSame σ circle)))

end Suspension

namespace Suspension
open TensorAction
variable {C : SSet.{u}}

/-- Construct suspension using just the colimits of corners. -/
theorem existsOfColimits [C.Quasicategory] (hc : HasSmallColimits.{u,v} C)
    {z : Vertex C} (hz : Rotation.Zero z) : ∃ S, Rotation.Suspension z S := by
  obtain ⟨a,l,r⟩ := zeroFamily hz 0 (𝟙 C)
  obtain ⟨J,hJ,j,k,d,m,n,p⟩ := cornerDiagram a a 0 rfl
  obtain ⟨F,hF,u⟩ := universalFamily 0 (diagonal J C) d (by
    intro x
    obtain ⟨f,h⟩ := MotRotation.unname (d.app _ x)
    rw [← h,constName]
    exact hc J (smallN J hJ) f)
  obtain ⟨w,s,t,h⟩ := normalizeFamily p F u
  rw [hF,m] at s
  rw [hF,n] at t
  refine ⟨w ≫ tipAt 1 C,w,?_,?_,?_,rfl,h⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ atI 0 C) s).trans l)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ atI 1 C) s).trans r)
  · have e := ev w (atI 0 C) 1
    rw [← Category.assoc,e.symm,t]
    exact r

lemma preservesId : Relations.Preserves.{u,v} (𝟙 C) := by
  intro J h f c hc
  refine ⟨c,⟨rfl,?_⟩,hc⟩
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl

open CompactSmash Stabilization
variable {k : Type u} [Field k] {M : Motivic.Model k}

theorem smashFormula (p : Pointed.Construction M)
    {z e : Vertex (category p)} (hz : Rotation.Zero z) (he : UnitObject p.sm e)
    {S : category p ⟶ category p} (hS : Rotation.Suspension z S) :
    NaturallyEquivalent S (mul p.sm (S.app _ e)) := by
  obtain ⟨_,q,_⟩ := p.presentable.1
  have : (category p).Quasicategory := q
  exact tensorFormula p.presentable.2 p.presentable.2 hz hz hS hS preservesId
    p.preserves e he.1 ⟨Iso.refl _⟩

theorem factorsOfSuspension (p : Pointed.Construction M)
    {z e G T : Vertex (category p)} (hz : Rotation.Zero z) (he : UnitObject p.sm e)
    {S : category p ⟶ category p} (hS : Rotation.Suspension z S)
    (h : Inverse.Same (S.app _ G) T) : Factors p T G (S.app _ e) := by
  have g := atVertex (smashFormula p hz he hS) G
  change Inverse.Same (S.app _ G)
    (p.sm.app _ ((SSet.const (X := category p) (S.app _ e)).app _ G,G)) at g
  rw [constVertex] at g
  exact ⟨z,e,S,hz,he,hS,⟨Iso.refl _⟩,h,TensorAction.trans (rev g) h⟩

end Suspension
end GeoVolumeTwo.MotStable
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotStable.TensorAction
open Mot MotRotation SSet
variable {A B C K : SSet.{u}}

lemma reflNat (f : A ⟶ B) : NaturallyEquivalent f f := ⟨Iso.refl _⟩

lemma pairNat {f f' : K ⟶ A} {g g' : K ⟶ B}
    (h : NaturallyEquivalent f f') (i : NaturallyEquivalent g g') :
    NaturallyEquivalent (lift f g) (lift f' g') := by
  let t : Mapping K A ⊗ Mapping K B ⟶ Mapping K (A ⊗ B) :=
    curry (lift (uncurry (fst _ _)) (uncurry (snd _ _)))
  have e (x : K ⟶ A) (y : K ⟶ B) : t.app _ (Named x,Named y) = Named (lift x y) := by
    have w : lift (name x) (name y) ≫ t = name (lift x y) := by
      apply uncurry_injective
      unfold t name
      rw [uncurry_natural_left,uncurry_curry,uncurry_curry]
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc,lift_fst,lift_snd,← uncurry_natural_left,uncurry_curry]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w _) PUnit.unit
  have u := mapSame t (pairSame h i)
  rw [e,e] at u
  exact u

def tuple {n : ℕ} (f : Fin n → (K ⟶ A)) : K ⟶ power A n where
  app m := ↾fun x i => (f i).app m x
  naturality := by intros; ext x; funext i; exact NatTrans.naturality_apply (f i) _ _

def coordinate (A : SSet.{u}) (n : ℕ) (i : Fin n) : power A n ⟶ A where
  app _ := ↾fun x => x i
  naturality := by intros; rfl

variable (D : SymmetricMonoidal.{u})
abbrev V (n : ℕ) := value D.val n
abbrev π (n : ℕ) (i : Fin n) := Mot.projection D.val n i

lemma tupleLift {n : ℕ} (f : Fin n → (K ⟶ V D 1)) :
    ∃ t : K ⟶ V D n, ∀ i, NaturallyEquivalent (t ≫ π D n i) (f i) := by
  obtain ⟨r,_,hr⟩ := D.property n
  refine ⟨tuple f ≫ r,fun i => ?_⟩
  have h := postcompose (precompose (tuple f) hr) (coordinate _ n i)
  rw [Category.comp_id] at h
  exact h

lemma binary {f g : K ⟶ V D 2}
    (l : NaturallyEquivalent (f ≫ π D 2 0) (g ≫ π D 2 0))
    (r : NaturallyEquivalent (f ≫ π D 2 1) (g ≫ π D 2 1)) : NaturallyEquivalent f g := by
  have e (a : K ⟶ V D 2) :
      lift (a ≫ π D 2 0) (a ≫ π D 2 1) ≫ pairPower (V D 1) = a ≫ segalMap D.val 2 := by
    ext m x
    funext i; fin_cases i <;> rfl
  have u := postcompose (pairNat l r) (pairPower _)
  rw [e,e] at u
  obtain ⟨p,hp,_⟩ := D.property 2
  have d (a : K ⟶ V D 2) : NaturallyEquivalent ((a ≫ segalMap D.val 2) ≫ p) a := by
    simpa only [Category.assoc,Category.comp_id] using precompose a hp
  exact MotRotation.join (sym (d f)) (MotRotation.join (postcompose u p) (d g))

lemma evaluateFold {m : V D 1 ⊗ V D 1 ⟶ V D 1} (ht : Day.Tensor D m)
    (t : K ⟶ V D 2) {x y : K ⟶ V D 1}
    (l : NaturallyEquivalent (t ≫ π D 2 0) x)
    (r : NaturallyEquivalent (t ≫ π D 2 1) y) :
    NaturallyEquivalent (t ≫ Monoidal.fold D.val) (lift x y ≫ m) := by
  obtain ⟨a,h,k,w⟩ := ht
  have e : NaturallyEquivalent t (lift x y ≫ a) := by
    apply binary D
    · rw [Category.assoc]
      have u := precompose (lift x y) h
      rw [lift_fst] at u
      exact MotRotation.join l (sym u)
    · rw [Category.assoc]
      have u := precompose (lift x y) k
      rw [lift_snd] at u
      exact MotRotation.join r (sym u)
  have g := postcompose e (Monoidal.fold D.val)
  rw [Category.assoc] at g
  exact MotRotation.join g (precompose _ w)

abbrev Op (n l : ℕ) := Fin n → Option (Fin l)

def runOp {n l : ℕ} (f : Op n l) : V D n ⟶ V D l :=
  let a : (⟨n⟩ : PointedArity.{u+1}) ⟶ (⟨l⟩ : PointedArity.{u+1}) := f
  let e := (nerve.edgeMk a).map D.val
  eqToHom (congrArg underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

abbrev sumOp (n : ℕ) : Op n 1 := fun _ => some 0
abbrev sel {n : ℕ} (i : Fin n) : Op n 1 := fun j => if j = i then some 0 else none

structure Composition : Prop where
  comp : ∀ {n l r : ℕ} (f : Op n l) (g : Op l r) (h : Op n r),
    (∀ i, (f i).bind g = h i) →
      NaturallyEquivalent (runOp D f ≫ runOp D g) (runOp D h)
  id : runOp D (sumOp 1) = 𝟙 _

variable {D}
namespace Composition
variable (H : Composition D)
include H

lemma project {n : ℕ} (a : K ⟶ V D n) (f : Op n 2) (i : Fin 2) (j : Fin n)
    (h : ∀ k, (f k).bind (sel i) = sel j k) :
    NaturallyEquivalent ((a ≫ runOp D f) ≫ π D 2 i) (a ≫ π D n j) := by
  rw [Category.assoc]
  exact precompose _ (H.comp f (sel i) (sel j) h)

lemma fold {n : ℕ} (a : K ⟶ V D n) (f : Op n 2)
    (h : ∀ k, (f k).bind (sumOp 2) = some 0) :
    NaturallyEquivalent (a ≫ runOp D (sumOp n)) ((a ≫ runOp D f) ≫ Monoidal.fold D.val) := by
  rw [Category.assoc]
  exact sym (precompose _ (H.comp f (sumOp 2) (sumOp n) h))

omit H in
lemma empty {x y : K ⟶ V D 0} : NaturallyEquivalent x y := by
  obtain ⟨r,h,_⟩ := D.property 0
  have e : x ≫ segalMap D.val 0 = y ≫ segalMap D.val 0 := by
    ext m t
    funext i; exact Fin.elim0 i
  have a := precompose x h
  have b := precompose y h
  rw [Category.comp_id,← Category.assoc,e] at a
  rw [Category.comp_id,← Category.assoc] at b
  exact MotRotation.join (sym a) b

lemma unit {m : V D 1 ⊗ V D 1 ⟶ V D 1} (ht : Day.Tensor D m)
    (e : Vertex (V D 1)) (he : Mot.Inverse.UnitAt D.val e) :
    NaturallyEquivalent (mul m e) (𝟙 _) := by
  obtain ⟨z,hz⟩ := he
  let i : Op 1 2 := fun _ => some 1
  let o : Op 1 0 := fun _ => none
  let u : Op 0 1 := fun _ => none
  have l : NaturallyEquivalent (runOp D i ≫ π D 2 0)
      (SSet.const ((Mot.Inverse.unitMap D.val).app _ z)) := by
    have h := H.comp i (sel 0) (fun _ => none) (by intro; rfl)
    have k := H.comp o u (fun _ => none) (by intro; rfl)
    have a := postcompose (empty (D := D) (x := runOp D o) (y := SSet.const z)) (runOp D u)
    rw [const_comp] at a
    exact MotRotation.join h (MotRotation.join (sym k) a)
  have r : NaturallyEquivalent (runOp D i ≫ π D 2 1) (𝟙 _) := by
    rw [← H.id]
    exact H.comp i (sel 1) (sumOp 1) (by intro; rfl)
  have t := H.comp i (sumOp 2) (sumOp 1) (by intro; rfl)
  rw [H.id] at t
  exact MotRotation.join (sym (congrMul m hz))
    (MotRotation.join (sym (evaluateFold D ht _ l r)) t)

variable {m : V D 1 ⊗ V D 1 ⟶ V D 1}

lemma merge (ht : Day.Tensor D m) {n : ℕ} (a : K ⟶ V D n)
    (f g : Op n 2) (i : Fin 2) (j k : Fin n)
    (h : ∀ u, (f u).bind (sel i) = (g u).bind (sumOp 2))
    (l : ∀ u, (g u).bind (sel 0) = sel j u)
    (r : ∀ u, (g u).bind (sel 1) = sel k u)
    {x y : K ⟶ V D 1}
    (hx : NaturallyEquivalent (a ≫ π D n j) x) (hy : NaturallyEquivalent (a ≫ π D n k) y) :
    NaturallyEquivalent ((a ≫ runOp D f) ≫ π D 2 i) (lift x y ≫ m) := by
  have e := H.comp f (sel i) (fun u => (g u).bind (sumOp 2)) h
  have b := H.comp g (sumOp 2) (fun u => (g u).bind (sumOp 2)) (fun _ => rfl)
  have w := precompose a (MotRotation.join e (sym b))
  rw [← Category.assoc,← Category.assoc] at w
  exact MotRotation.join w (evaluateFold D ht _
    (MotRotation.join (H.project a g 0 j l) hx) (MotRotation.join (H.project a g 1 k r) hy))

lemma triple (ht : Day.Tensor D m) (x y z : K ⟶ V D 1) :
    NaturallyEquivalent (lift x (lift y z ≫ m) ≫ m) (lift (lift x y ≫ m) z ≫ m) := by
  obtain ⟨a,h⟩ := tupleLift D ![x,y,z]
  have X : NaturallyEquivalent (a ≫ π D 3 0) x := h 0
  have Y : NaturallyEquivalent (a ≫ π D 3 1) y := h 1
  have Z : NaturallyEquivalent (a ≫ π D 3 2) z := h 2
  let f : Op 3 2 := ![some 0,some 1,some 1]
  let g : Op 3 2 := ![some 0,some 0,some 1]
  have l := H.merge ht a f ![none,some 0,some 1] 1 1 2
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl) Y Z
  have r := H.merge ht a g ![some 0,some 1,none] 0 0 1
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl) X Y
  have u := evaluateFold D ht (a ≫ runOp D f)
    (MotRotation.join (H.project a f 0 0 (by intro i; fin_cases i <;> rfl)) X) l
  have v := evaluateFold D ht (a ≫ runOp D g) r
    (MotRotation.join (H.project a g 1 2 (by intro i; fin_cases i <;> rfl)) Z)
  exact MotRotation.join (sym (MotRotation.join (H.fold a f (by intro i; fin_cases i <;> rfl)) u))
    (MotRotation.join (H.fold a g (by intro i; fin_cases i <;> rfl)) v)

lemma swap (ht : Day.Tensor D m) (x y : K ⟶ V D 1) :
    NaturallyEquivalent (lift x y ≫ m) (lift y x ≫ m) := by
  obtain ⟨a,h⟩ := tupleLift D ![x,y]
  have X : NaturallyEquivalent (a ≫ π D 2 0) x := h 0
  have Y : NaturallyEquivalent (a ≫ π D 2 1) y := h 1
  let f : Op 2 2 := ![some 1,some 0]
  have t := evaluateFold D ht (a ≫ runOp D f)
    (MotRotation.join (H.project a f 0 1 (by intro i; fin_cases i <;> rfl)) Y)
    (MotRotation.join (H.project a f 1 0 (by intro i; fin_cases i <;> rfl)) X)
  exact MotRotation.join (sym (evaluateFold D ht a X Y))
    (MotRotation.join (H.fold a f (by intro i; fin_cases i <;> rfl)) t)

lemma laws (ht : Day.Tensor D m) : Laws D m := by
  refine ⟨H.unit ht,?_,?_⟩
  · intro x y
    have a := H.triple ht (SSet.const y) (SSet.const x) (𝟙 (V D 1))
    have e : lift (SSet.const (X := V D 1) y) (SSet.const x) ≫ m =
        SSet.const (m.app _ (y,x)) := by
      rw [← const_comp (X := V D 1) (Y := V D 1 ⊗ V D 1) (y,x) m]
      rfl
    rw [e] at a
    unfold mul
    rw [← Category.assoc]
    have w : (lift (SSet.const x) (𝟙 (V D 1)) ≫ m) ≫ lift (SSet.const y) (𝟙 _) =
        lift (SSet.const y) (lift (SSet.const x) (𝟙 _) ≫ m) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [w]
    exact a
  · intro x y
    have h := atVertex (H.swap ht (SSet.const (X := V D 1) x) (SSet.const y)) x
    change Mot.Inverse.Same (m.app _ ((SSet.const (X := V D 1) x).app _ x,
      (SSet.const (X := V D 1) y).app _ x)) (m.app _ ((SSet.const (X := V D 1) y).app _ x,
        (SSet.const (X := V D 1) x).app _ x)) at h
    simp only [MappingUniversal.constVertex] at h
    exact h

end Composition

end GeoVolumeTwo.MotStable.TensorAction
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotStable.TensorAction
open Mot MotRotation SSet MotMappingCore MotMappingPointwise
open Mot.MappingUniversal Mot.MappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open MappingUniversal.Square

structure Action (C : SSet.{v}) (X : Vertex C → SSet.{u}) where
  map : ∀ {x y}, Edge x y → (X x ⟶ X y)
  id : ∀ x, map (Edge.id x) = 𝟙 _
  comp : ∀ {x y z} {a : Edge x y} {b : Edge y z} {c : Edge x z}, a.CompStruct b c →
    NaturallyEquivalent (map a ≫ map b) (map c)

namespace Action
variable {C J : SSet.{v}} {X : Vertex C → SSet.{u}}

lemma square (M : Action C X) {x y z w : Vertex C} (a : Edge x y) (b : Edge y w)
    (c : Edge x z) (d : Edge z w) (v : pt ⟶ SqC C)
    (s : readSimplex (v ≫ atI 0 _) = a.edge) (t : readSimplex (v ≫ side 1 _) = b.edge)
    (m : readSimplex (v ≫ side 0 _) = c.edge) (n : readSimplex (v ≫ atI 1 _) = d.edge) :
    NaturallyEquivalent (M.map a ≫ M.map b) (M.map c ≫ M.map d) := by
  let r := tri v 0 ≫ edgeRestriction C 1
  have l : r ≫ src C = SSet.const x := by
    unfold r
    rw [(faceEnds _).1,bottom]
    exact (readConst _).trans (congrArg SSet.const
      ((readEnd _ _ 0 (readConst _)).symm.trans ((congrArg (C.δ 1) s).trans a.src_eq)))
  have u : r ≫ tgt C = SSet.const w := by
    unfold r
    rw [(faceEnds _).2.1,right]
    exact (readConst _).trans (congrArg SSet.const
      ((readEnd _ _ 1 (readConst _)).symm.trans ((congrArg (C.δ 0) t).trans b.tgt_eq)))
  let e := edgeOf r l u
  have h₁ : a.CompStruct b e :=
    Edge.CompStruct.mk (readSimplex (tri v 0)) (by rw [readFace,bottom]; exact s)
      (by rw [readFace,right]; exact t) (readFace _ _)
  have h₂ : c.CompStruct d e :=
    Edge.CompStruct.mk (readSimplex (tri v 1)) (by rw [readFace,left]; exact m)
      (by rw [readFace,top]; exact n) (by rw [readFace,← seam]; rfl)
  exact MotRotation.join (M.comp h₁) (sym (M.comp h₂))

variable {F G : J ⟶ C} (a : Vertex (mappingSpace (Named F) (Named G)))

abbrev line : pt ⟶ Arr (Mapping J C) := SSet.const a.val.2

lemma endsLine : line a ≫ src _ = SSet.const (Named F) ∧
    line a ≫ tgt _ = SSet.const (Named G) := by
  have h := MappingUniversal.mem (SSet.const (X := pt) a)
  rw [const_comp] at h
  exact h

def component (x : Vertex J) : Edge (F.app _ x) (G.app _ x) :=
  edgeOf (line a ≫ act (evaluate C x)) (by
    rw [src,ev,(endsLine a).1,const_comp,MotRotation.Inverse.evalName])
    (by rw [tgt,ev,(endsLine a).2,const_comp,MotRotation.Inverse.evalName])

lemma natural (M : Action C X) {x y : Vertex J} (e : Edge x y) :
    NaturallyEquivalent (M.map (e.map F) ≫ M.map (component a y))
      (M.map (component a x) ≫ M.map (e.map G)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  let v := line a ≫ act ((pre f).app C)
  have along (i : Fin 2) (z : Vertex J) (h : J.δ i.rev e.edge = z) :
      v ≫ side i _ = line a ≫ act (evaluate C z) := by
    have w : f.app _ (stdSimplex.const 1 i _) = z := by
      rw [← h]
      fin_cases i
      · exact (readEnd (name f) _ 0 (readConst _)).symm.trans (by
          rw [readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc]; unfold f; simp)
      · exact (readEnd (name f) _ 1 (readConst _)).symm.trans (by
          rw [readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc]; unfold f; simp)
    unfold v side act
    rw [Category.assoc,← Functor.map_comp]
    change _ ≫ (ihom Δ[1]).map (_ ≫ evaluate C (stdSimplex.const 1 i _)) = _
    rw [eval_pre,w]
  apply M.square _ _ _ _ v
  · unfold v
    rw [atI,ev,(endsLine a).1,const_comp,preName]
    exact MotRotation.Inverse.readName _ _
  · rw [along 1 y e.tgt_eq]; rfl
  · rw [along 0 x e.src_eq]; rfl
  · unfold v
    rw [atI,ev,(endsLine a).2,const_comp,preName]
    exact MotRotation.Inverse.readName _ _

end Action

structure Evaluation extends Action Categories.{u} underlying where
  realizes : ∀ {x y} (e : Edge x y), Monoidal.Realizes e.edge (map e)

namespace Evaluation
variable (E : Evaluation.{u}) {D C : SymmetricMonoidal.{u}}

lemma unique {x y : Vertex Categories.{u}} (e : Edge x y) {g : underlying x ⟶ underlying y}
    (h : Monoidal.Realizes e.edge g) : E.map e = g := by
  obtain ⟨s,t,r⟩ := h
  obtain ⟨_,_,k⟩ := E.realizes e
  exact k.symm.trans r

def ar {n l : ℕ} (f : Op n l) : (⟨n⟩ : PointedArity.{u+1}) ⟶ (⟨l⟩ : PointedArity.{u+1}) := f

lemma opEq (D : SymmetricMonoidal.{u}) {n l : ℕ} (f : Op n l) :
    E.map ((nerve.edgeMk (ar f)).map D.val) = runOp D f :=
  E.unique _ ⟨congrArg underlying ((nerve.edgeMk (ar f)).map D.val).src_eq,
    congrArg underlying ((nerve.edgeMk (ar f)).map D.val).tgt_eq,rfl⟩

include E in
lemma composition (D : SymmetricMonoidal.{u}) : Composition D := by
  constructor
  · intro n l r f g h w
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff (ar.{u} f) (ar g) (ar h)).mpr (funext w)
    rw [← E.opEq,← E.opEq,← E.opEq]
    exact E.comp (s.map D.val)
  · rw [← E.opEq]
    have h : ar.{u} (sumOp 1) = 𝟙 _ := by funext i; fin_cases i; rfl
    rw [h,nerve.edgeMk_id]
    erw [Edge.map_id]; exact E.id _

abbrev jmap (a : Vertex (Day.strong C D)) (n : ℕ) : V C n ⟶ V D n :=
  E.map (Action.component (F := C.val) (G := D.val) a (nerveEquiv.symm ⟨n⟩))

lemma natural (a : Vertex (Day.strong C D)) {n l : ℕ} (f : Op n l) :
    NaturallyEquivalent (runOp C f ≫ E.jmap a l) (E.jmap a n ≫ runOp D f) := by
  rw [← E.opEq,← E.opEq]
  exact Action.natural a E.toAction (nerve.edgeMk (ar f))

lemma componentEdge (a : Vertex (Day.strong C D)) (n : ℕ) :
    (Action.component (F := C.val) (G := D.val) a (nerveEquiv.symm ⟨n⟩)).edge =
      SSet.yonedaEquiv (MotYonedaFree.Transport.unname a.val.2 ≫
        Diagram.evaluate Categories (nerveEquiv.symm ⟨n⟩)) := by
  change readSimplex (_ ≫ act _) = _
  rw [readAct,SSet.yonedaEquiv_comp]
  rfl

lemma mapOp (a : Vertex (Day.strong C D)) {n l : ℕ} (f : Op n l)
    (x : Vertex (V C n)) :
    Mot.Inverse.Same ((runOp D f).app _ ((E.jmap a n).app _ x))
      ((E.jmap a l).app _ ((runOp C f).app _ x)) :=
  rev (atVertex (E.natural a f) x)

end Evaluation

open Mot.Extension Mot.CompactSmash Mot.Inverse
variable {C D : SM.{u}} {A : SSet.{u+1}} {e : base C ⟶ A}
  {m : A ⊗ A ⟶ A} {a : Vertex (strong C D)} {F : base C ⟶ base D}
  {σ : A ⟶ base D}

lemma imageObj (ht : Tensor C m e) (x : Vertex A) :
    ∃ t : Vertex (base C), Same (e.app _ t) x := by
  obtain ⟨r,_,h⟩ := ht.1
  exact ⟨r.app _ x,atVertex h x⟩

lemma imageTensor (ht : Tensor C m e) (t : Vertex (V C 2)) :
    Same (e.app _ ((Monoidal.fold C.val).app _ t))
      (m.app _ (e.app _ ((π C 2 0).app _ t),e.app _ ((π C 2 1).app _ t))) :=
  atVertex ht.2 t

lemma unitLift (h : Composition C) (ht : Tensor C m e) {x : Vertex A}
    (hx : UnitObject m x) :
    ∃ z : Vertex (V C 0), Same (e.app _ ((Mot.Inverse.unitMap C.val).app _ z)) x := by
  obtain ⟨y,hy⟩ := imageObj ht x
  let i : Op 1 2 := fun _ => some 1
  let o : Op 1 0 := fun _ => none
  let b : Op 0 1 := fun _ => none
  let w := (runOp C i).app (Opposite.op ⦋0⦌) y
  have l := h.comp i (sel 0) (fun _ => none) (by intro; rfl)
  have r := h.comp o b (fun _ => none) (by intro; rfl)
  have s := h.comp i (sel 1) (sumOp 1) (by intro; rfl)
  have t := h.comp i (sumOp 2) (sumOp 1) (by intro; rfl)
  rw [h.id] at s t
  let z := (runOp C o).app (Opposite.op ⦋0⦌) y
  let v := e.app (Opposite.op ⦋0⦌) ((runOp C b).app _ z)
  have h₀ : Same (e.app _ ((π C 2 0).app _ w)) v :=
    mapSame e (atVertex (MotRotation.join l (sym r)) y)
  have h₁ : Same (e.app _ ((π C 2 1).app _ w)) x :=
    TensorAction.trans (mapSame e (atVertex s y)) hy
  have he : Same (m.app _ (v,x)) x := TensorAction.trans
    (rev (mapSame m (pairSame h₀ h₁))) (TensorAction.trans (rev (imageTensor ht w))
      (TensorAction.trans (mapSame e (atVertex t y)) hy))
  have right := atVertex hx.2 v
  change Same (m.app _ (v,(SSet.const (X := A) x).app _ v)) v at right
  rw [MappingUniversal.constVertex] at right
  exact ⟨z,TensorAction.trans (rev right) he⟩

namespace Evaluation
variable (E : Evaluation.{u+1})

lemma atOne (h : Underlying a F) : E.jmap a 1 = F := by
  apply E.unique
  rw [componentEdge]
  exact h

include E

lemma unitImage (ht : Tensor C m e) (hf : Underlying a F)
    (ce : NaturallyEquivalent (e ≫ σ) F) {x : Vertex A} (hx : UnitObject m x) :
    UnitAt D.val (σ.app _ x) := by
  obtain ⟨z,hz⟩ := unitLift (E.composition C) ht hx
  have p := E.mapOp a (l := 1) (fun _ => none) z
  rw [E.atOne hf] at p
  exact ⟨(E.jmap a 0).app _ z,TensorAction.trans p
    (TensorAction.trans (rev (atVertex ce _)) (mapSame σ hz))⟩

lemma tensorImage (ht : Tensor C m e) (hf : Underlying a F)
    (ce : NaturallyEquivalent (e ≫ σ) F) {x y z : Vertex A}
    (h : Same (m.app _ (x,y)) z) :
    ProductAt D.val (σ.app _ x) (σ.app _ y) (σ.app _ z) := by
  obtain ⟨i,hi⟩ := imageObj ht x
  obtain ⟨j,hj⟩ := imageObj ht y
  obtain ⟨t,k⟩ := tupleLift C ![SSet.const (X := A) i,SSet.const j]
  let w := t.app (Opposite.op ⦋0⦌) x
  have h₀ := atVertex (k 0) x
  have h₁ := atVertex (k 1) x
  change Same ((π C 2 0).app _ w) ((SSet.const (X := A) i).app _ x) at h₀
  change Same ((π C 2 1).app _ w) ((SSet.const (X := A) j).app _ x) at h₁
  rw [MappingUniversal.constVertex] at h₀ h₁
  have l := TensorAction.trans (mapSame e h₀) hi
  have r := TensorAction.trans (mapSame e h₁) hj
  have g := TensorAction.trans (imageTensor ht w)
    (TensorAction.trans (mapSame m (pairSame l r)) h)
  have step (f : Op 2 1) {b : Vertex A}
      (hb : Same (e.app _ ((runOp C f).app _ w)) b) :
      Same ((runOp D f).app _ ((E.jmap a 2).app _ w)) (σ.app _ b) := by
    have p := E.mapOp a f w
    rw [E.atOne hf] at p
    exact TensorAction.trans p (TensorAction.trans (rev (atVertex ce _)) (mapSame σ hb))
  exact ⟨_,step (sel 0) l,step (sel 1) r,step (sumOp 2) g⟩

end Evaluation

end GeoVolumeTwo.MotStable.TensorAction
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotStable
open Mot MotRotation SSet MotMappingCore MotMappingPointwise
open Mot.MappingUniversal Mot.MappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
open Mot.Extension Mot.CompactSmash Mot.Stabilization TensorAction
variable {k : Type u} [Field k] {M : Motivic.Model k}

theorem stableOfFactors (E : Evaluation.{u+1}) (p : Pointed.Construction M)
    {T G S : Vertex (category p)} (f : Factors p T G S)
    {C D : SM.{u}} {e : Extension.base C ⟶ category p}
    (ht : Tensor C p.sm e)
    {j : Vertex (strong C D)} {F : Extension.base C ⟶ Extension.base D}
    (σ : category p ⟶ Extension.base D)
    (present : Presentable.{u+1,u} (Extension.base D)) (day : Day.Compatible.{u,u+1} D)
    (hf : Underlying j F) (ce : NaturallyEquivalent (e ≫ σ) F)
    (pres : Relations.Preserves.{u+1,u} σ)
    (inv : Mot.Inverse.Invertible D.val (σ.app _ T))
    (limits : ∀ J : SSet.{u+1}, Finite J.N → ∀ f : J ⟶ Extension.base D, ∃ c, IsLimit f c) :
    StableTarget D (σ.app _ T) (σ.app _ G) (σ.app _ S) := by
  obtain ⟨z,b,R,hz,hb,hR,hS,_,h⟩ := f
  obtain ⟨m,hm,sep⟩ := day
  have hu := E.unitImage ht hf ce hb
  have laws := (E.composition D).laws hm
  refine stableFromAction p D σ pres present m hm sep laws b hu limits
    (E.tensorImage ht hf ce h) inv ?_
  intro w hw P hP
  obtain ⟨_,q,_⟩ := present.1
  obtain ⟨_,r,_⟩ := p.presentable.1
  have : (Extension.base D).Quasicategory := q
  have : (category p).Quasicategory := r
  exact Suspension.tensorFormula p.presentable.2 present.2 hz hw hR hP pres sep b
    (laws.unit _ hu) hS

end GeoVolumeTwo.MotStable
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotStable.TensorAction
open Mot MotRotation SSet MotMappingCore MotMappingPointwise
open Mot.MappingUniversal Mot.MappingCore MotMappingCore.Pointwise MotMappingCore.Pointwise.Comparison
namespace Read
variable {A B : SSet.{u}}

def slice {n : SimplexCategory} (f : Family n A B) (i : Index n) : A ⟶ B :=
  lift (SSet.const (SSet.stdSimplex.objEquiv.symm (⦋0⦌.const n i))) (𝟙 A) ≫ f

lemma sliceEquiv [B.Quasicategory] (f : Family ⦋1⦌ A B) (h : CoreFamily f) :
    NaturallyEquivalent (slice f 0) (slice f 1) := by
  let a := curry f
  have g : Good (simpOf a) := by
    apply detect
    intro x
    rw [simpOf,eval_flip,← const_comp,uncurry_natural_left]
    unfold a
    rw [uncurry_curry]
    have d := h (𝟙 _) x
    have r : A.σ 0 x = (SSet.const (X := pt) x).app _ (pt.σ 0 (toUnit A |>.app _ x)) :=
      congrArg (fun b : ⦋1⦌ ⟶ ⦋0⦌ => A.map b.op x) (Subsingleton.elim _ _)
    rw [r] at d
    exact d
  have e (i : Fin 2) : a ≫ atI i B = slice f i := by
    unfold a
    rw [← end_uncurry,uncurry_curry]
    rfl
  rw [← e,← e]
  exact Cube.across a g

lemma simplex {n m : SimplexCategory} (U : CoherentSimplex Quasicategory.{u} true n)
    {i j : Index n} {s : Flag n m} (h : Admissible i j s) (b : Index m)
    {l : SimplexCategory} (x : (U.ob i).val.obj (op l))
    {t : Flag n l} (g : Admissible i j t) (e : ∀ a, t a = s b) :
    (slice (U.act i j m s h) b).app _ x = run (U.act i j l t g) x := by
  have eq : t = s ∘ (l.const m b).toOrderHom := funext e
  subst t
  rw [U.natural i j m s h l (l.const m b) g]
  rfl

def skipSet (i : Fin 3) : Set (Index ⦋2⦌) :=
  (SimplexCategory.δ i).toOrderHom '' Set.univ

lemma memOmit (i : Fin 3) (j : Index ⦋2⦌) : j ∈ skipSet i ↔ j ≠ i := by
  change (∃ x : Fin 2, x ∈ (Set.univ : Set (Fin 2)) ∧
    (SimplexCategory.δ i).toOrderHom x = j) ↔ _
  simp only [Set.mem_univ,true_and,Fin.exists_fin_two]
  fin_cases i <;> fin_cases j <;> decide

def bridge : Flag ⦋2⦌ ⦋1⦌ := fun i => if i = 0 then skipSet 1 else Set.univ

lemma valid : Admissible 0 2 bridge := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [bridge] at *
  · intro i
    refine ⟨?_,?_,fun j _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩ <;>
      unfold bridge <;> split <;> simp [memOmit]

lemma leg (i : Fin 3) (m : SimplexCategory) :
    Admissible ((SimplexCategory.δ i).toOrderHom 0)
      ((SimplexCategory.δ i).toOrderHom 1) (fun _ : Index m => skipSet i) :=
  admissible_image (SimplexCategory.δ i) (s := fun _ : Index m => Set.univ)
    ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ =>
      ⟨Fin.zero_le _,Fin.le_last (n := 1) _⟩⟩⟩

lemma triangle (U : Categories.{u} _⦋2⦌) :
    NaturallyEquivalent (edgeFunctor (Categories.δ 2 U) ≫ edgeFunctor (Categories.δ 0 U))
      (edgeFunctor (Categories.δ 1 U)) := by
  have : (U.ob 2).val.Quasicategory := (U.ob 2).property
  have h := sliceEquiv (U.act _ _ _ _ valid) (U.inv _ _ _ _ valid rfl)
  have a : slice (U.act _ _ _ _ valid) 0 = edgeFunctor (Categories.δ 1 U) := by
    ext m x
    exact (simplex U valid 0 x (leg 1 m.unop) (fun _ => rfl)).trans
      (simplex U (leg 1 ⦋0⦌) 0 x (leg 1 m.unop) (fun _ => rfl)).symm
  have b : slice (U.act _ _ _ _ valid) 1 =
      edgeFunctor (Categories.δ 2 U) ≫ edgeFunctor (Categories.δ 0 U) := by
    ext m x
    have t : Admissible 0 2 (fun _ : Index m.unop => Set.univ) :=
      ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ =>
        ⟨Fin.zero_le _,Fin.le_last (n := 2) _⟩⟩⟩
    refine (simplex U valid 1 x t (fun _ => rfl)).trans ?_
    rw [U.comp 0 1 2 _ _ _ _ (leg 2 _) (leg 0 _) t (by
      intro i; ext j; rw [Set.mem_union,memOmit,memOmit]; fin_cases j <;> decide)]
    erw [← simplex U (leg 2 ⦋0⦌) 0 x (leg 2 m.unop) (fun _ => rfl)]
    exact (simplex U (leg 0 ⦋0⦌) 0 _ (leg 0 m.unop) (fun _ => rfl)).symm
  rw [a,b] at h
  exact ⟨h.some.symm⟩

def read {x y : Vertex Categories.{u}} (e : Edge x y) : underlying x ⟶ underlying y :=
  eqToHom (congrArg underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

lemma identity (x : Vertex Categories.{u}) : read (Edge.id x) = 𝟙 _ := by
  ext m z
  have h (l : SimplexCategory) :
      Admissible 0 0 (fun _ : Index l => ({0} : Set (Index ⦋0⦌))) :=
    ⟨monotone_const,fun _ => ⟨rfl,rfl,fun _ _ => ⟨Fin.zero_le _,Fin.le_last (n := 0) _⟩⟩⟩
  let s : Flag ⦋0⦌ ⦋0⦌ := imageFlag (SimplexCategory.σ (0 : Fin 1)) (fun _ => Set.univ)
  have hs : Admissible 0 0 s := by
    have eq : s = fun _ => {0} := by
      funext i
      ext j
      have ej : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
      subst j
      exact iff_of_true ⟨0,Set.mem_univ _,rfl⟩ rfl
    rw [eq]
    exact h _
  refine (simplex x hs 0 z (h m.unop) ?_).trans (x.unit 0 _ _ (h m.unop) (fun _ => rfl) z)
  intro i
  ext j
  have ej : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
  subst j
  exact iff_of_true rfl ⟨0,Set.mem_univ _,rfl⟩

def canonical : Evaluation.{u} where
  map := read
  id := identity
  comp := by
    rintro _ _ _ ⟨a,ha,ka⟩ ⟨b,hb,kb⟩ ⟨c,hc,kc⟩ ⟨U,h,l,r⟩
    subst_vars
    exact triangle U
  realizes := fun e => ⟨congrArg underlying e.src_eq,congrArg underlying e.tgt_eq,rfl⟩

end Read
end GeoVolumeTwo.MotStable.TensorAction
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotStable
open Mot SSet Mot.Extension Mot.CompactSmash Mot.Stabilization TensorAction

/-- Reduction separating the two model comparison and geometry problems from
the existence of limits in the reflective presheaf presentation. -/
theorem reduceStabilization
    (transfer : ∀ {k : Type u} [Field k] (A M : Motivic.Model k)
        (d : MOT03.Coordinates k), MOT03.Nisnevich A → MOT03.Cofiber A d →
          MOT03.Nisnevich M ∧ MOT03.Cofiber M d)
    (collapse : ∀ {k : Type u} [Field k] {M : Motivic.Model k} (p : Pointed.Construction M)
        (d : MOT03.Coordinates k) (a : d.T ⟶ d.W) (T G : Vertex (category p)),
        MOT03.Cofiber M d → One d a → Marked p d.infinity T → Marked p a G →
        ∀ z, Rotation.Zero z → ∀ R, Rotation.Suspension z R → Inverse.Same (R.app _ G) T)
    (limits : ∀ {C D : SM.{u}} {x : Vertex (Extension.base C)} {j : Vertex (strong C D)},
        Inversion.Presentation C D x j → ∀ J : SSet.{u+1}, Finite J.N →
          ∀ f : J ⟶ Extension.base D, ∃ c, IsLimit f c)
    (charts : MOT03.Expected.construction.{u})
    (inv : Inversion.Expected.inversion.{u}) : Expected.stabilization.{u} := by
  intro k _
  obtain ⟨A,_,_,n,d,h⟩ := charts k
  obtain ⟨a,ha⟩ := sectionOne d
  obtain ⟨M,p,hp,C,e,he,I⟩ := inv k
  obtain ⟨nis,cof⟩ := transfer A M d n h
  obtain ⟨⟨T,t⟩,ct⟩ := hp.pointed _ _ d.infinity
  obtain ⟨⟨G,g⟩,_⟩ := hp.pointed _ _ a
  obtain ⟨z,l,r,_⟩ := p.smash
  have hz : Rotation.Zero z := fun x => ⟨l x,r x⟩
  obtain ⟨b,hb,_⟩ := hp.unit
  obtain ⟨_,q,_⟩ := p.presentable.1
  have : (category p).Quasicategory := q
  obtain ⟨R,hR⟩ := Suspension.existsOfColimits p.presentable.2 hz
  have f := Suspension.factorsOfSuspension p hz hb hR (collapse p d a T G cof ha t g z hz R hR)
  obtain ⟨x,D,j,F,σ,hx,pr,day,hf,pf,ce,pσ,it,⟨presentation⟩,univ⟩ := I T (ct T t)
  exact ⟨M,p,d,a,T,G,_,nis,cof,ha,t,g,f,C,D,e,x,j,F,σ,he,hx,pr,hf,pf,ce,pσ,univ,
    stableOfFactors Read.canonical p f he σ pr day hf ce pσ it (limits presentation)⟩

/-- Assemble stabilization at one universe. The chosen coordinates stay fixed
when passing to the model used for inversion. Their affine projection supplies
the line hypothesis for the reduced suspension calculation. -/
theorem stabilization_conditional
    (charts : MOT03.Expected.construction.{u})
    (inv : Inversion.Expected.inversion.{u})
    (collapse : MotStableCollapse.Expected.collapse.{u})
    (limits : StableLimits.Expected.presentationLimits.{u})
    (transfer : MotStableModel.Expected.transfer.{u}) :
    Expected.stabilization.{u} := by
  refine reduceStabilization transfer ?_ limits charts inv
  intro k _ M p d a T G cof one t g
  exact collapse p d a T G cof one t g (chartProjection d)

end GeoVolumeTwo.MotStable
end

universe v8_closure_a49b6ab9aad14d7d_u0
theorem _root_.«GeoVolumeTwo».«MotStable».«stabilization» : _root_.«GeoVolumeTwo».«Mot».«Stabilization».«Expected».«stabilization».{v8_closure_a49b6ab9aad14d7d_u0} :=
  @_root_.«GeoVolumeTwo».«MotStable».«stabilization_conditional».{v8_closure_a49b6ab9aad14d7d_u0} (@_root_.«GeoVolumeTwo».«MOT03».«construction».{v8_closure_a49b6ab9aad14d7d_u0}) (@_root_.«GeoVolumeTwo».«MotInversion».«inversion».{v8_closure_a49b6ab9aad14d7d_u0}) (@_root_.«GeoVolumeTwo».«MotStableCollapse».«collapse».{v8_closure_a49b6ab9aad14d7d_u0}) (@_root_.«GeoVolumeTwo».«MotStableLimits».«presentationLimits».{v8_closure_a49b6ab9aad14d7d_u0}) (@_root_.«GeoVolumeTwo».«MotStableModel».«transfer».{v8_closure_a49b6ab9aad14d7d_u0})
