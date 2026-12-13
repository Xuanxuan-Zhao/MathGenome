import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.AlgebraicGeometry.Noetherian
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RelSpec
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteQuasiCoherentSubalgebras
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaIntegralAlgebras
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.Algebra.Category.Ring.FilteredColimits
open CategoryTheory Limits AlgebraicGeometry
universe u
noncomputable section
namespace GeoVolumeTwo.EtaIntegralAlgebras
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {S : Scheme.{u}}


namespace Approx
open TopologicalSpace
open Opposite Specs.SchemeFoundations.QuasiCoherentAffineTest
open private sections ambient generated generatedOn generatedOn_affine generatedModule
  generatedAlgebra generatedAlgebraInclusion generatedAlgebra_qc exists_subsheaf_containing
  exists_affine_model generated_finite HasAffineModels
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteQuasiCoherentSubalgebras
variable [IsNoetherian S] (C : QCAlgebra S)
  (h : ∀ U, IsAffineOpen U → (algebraSections C.obj U).hom.hom.IsIntegral)
abbrev Key := Σ U : S.affineOpens, (algebraSections C.obj U.val).right
/-- Choose a coherent subsheaf once per section, independently of the finite stage. -/
def part (k : Key C) :=
  (exists_subsheaf_containing (ambient C.obj) C.property k.1.property k.2).choose
abbrev family (s : Finset (Key C)) (k : s) := part C k.val
lemma models (s : Finset (Key C)) (hi : ∀ U, IsAffineOpen U →
    (algebraSections C.obj U).hom.hom.IsIntegral) : HasAffineModels C.obj (family C s) :=
  fun V hV => exists_affine_model C.obj (family C s) C.property
    (fun k => (exists_subsheaf_containing (ambient C.obj) C.property k.val.1.property
      k.val.2).choose_spec.1)
    (fun k => (exists_subsheaf_containing (ambient C.obj) C.property k.val.1.property
      k.val.2).choose_spec.2.1) hV (hi V hV)

def alg (s : Finset (Key C)) : QCAlgebra S :=
  ⟨generatedAlgebra C.obj (family C s) (models C s h),
   generatedAlgebra_qc C.obj (family C s) (models C s h)⟩

lemma mono {s t : Finset (Key C)} (hst : s ≤ t) (U : S.Opens) :
    generatedOn C.obj (family C s) U ≤ generatedOn C.obj (family C t) U := by
  intro x hx V hV hVU
  apply Algebra.adjoin_mono _ (hx V hV hVU)
  exact Set.iUnion_subset fun i _ hi => Set.mem_iUnion.mpr ⟨⟨i.val,hst i.property⟩,hi⟩

include h in
lemma union (U : S.Opens) (x : sections C.obj U) :
    ∃ s : Finset (Key C), x ∈ generatedOn C.obj (family C s) U := by
  classical
  choose W hw hxw le using fun y : U => exists_isAffineOpen_mem_and_subset y.property
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact (U : Set S)).elim_finite_subcover
    (fun y => (W y : Set S)) (fun y => (W y).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hxw _⟩)
  let k : U → Key C := fun y => ⟨⟨W y,hw y⟩,algebraRes C.obj (le y) x⟩
  let t := s.image k
  refine ⟨t,?_⟩
  apply (generatedModule C.obj (family C t) (models C t h)).isSheaf
  intro y hy
  obtain ⟨z,hz,hyz⟩ := Set.mem_iUnion₂.mp (hs hy)
  refine ⟨W z,homOfLE (le z),?_,hyz⟩
  change algebraRes C.obj (le z) x ∈ generatedOn C.obj (family C t) (W z)
  rw [generatedOn_affine C.obj _ (hw z)]
  exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
    ⟨⟨k z,Finset.mem_image_of_mem k hz⟩,
     (exists_subsheaf_containing (ambient C.obj) C.property (k z).1.property
       (k z).2).choose_spec.2.2⟩)

set_option maxHeartbeats 200000
/-- Lift a ring map through an injection containing its image. -/
lemma ringFactor {R A B : CommRingCat.{u}} (a : A ⟶ R) (b : B ⟶ R)
    (hb : Function.Injective b) (h : ∀ x, ∃ y, b y = a x) :
    ∃ f : A ⟶ B, f ≫ b = a := by
  choose f hf using h
  let g : A →+* B := {
    toFun := f
    map_one' := hb (by rw [hf, map_one, map_one])
    map_zero' := hb (by rw [hf, map_zero, map_zero])
    map_add' := fun x y => hb (by rw [hf, map_add, map_add, hf, hf])
    map_mul' := fun x y => hb (by rw [hf, map_mul, map_mul, hf, hf]) }
  refine ⟨CommRingCat.ofHom g, ?_⟩
  apply CommRingCat.hom_ext
  ext1 x
  exact hf x

section
omit [AlgebraicGeometry.IsNoetherian S]
variable {D E T : AlgebraSheaf S} (a : D ⟶ T) (b : E ⟶ T)
  (hb : ∀ U, Function.Injective (b.right.hom.app U))

include hb in
lemma rightMono : Mono b.right := by
  apply (sheafToPresheaf _ _).mono_of_mono_map
  change Mono b.right.hom
  have hm (U) : Mono (b.right.hom.app U) := ConcreteCategory.mono_of_injective _ (hb U)
  exact NatTrans.mono_of_mono_app _

include hb in
lemma factor (p : ∀ U x, ∃ y, b.right.hom.app U y = a.right.hom.app U x) :
    ∃ g : D ⟶ E, g ≫ b = a := by
  choose f hf using fun U => ringFactor _ _ (hb U) (p U)
  let l : D.right ⟶ E.right := ⟨{
    app := f
    naturality := by
      intro U V i
      have := ConcreteCategory.mono_of_injective _ (hb V)
      apply (cancel_mono (b.right.hom.app V)).mp
      rw [Category.assoc, Category.assoc, hf, b.right.hom.naturality,
        ← Category.assoc, hf, a.right.hom.naturality] }⟩
  have hl : l ≫ b.right = a.right := by
    apply CategoryTheory.Sheaf.hom_ext
    exact NatTrans.ext (funext hf)
  have := rightMono b hb
  refine ⟨Under.homMk l ?_, (Under.forget _).map_injective hl⟩
  apply (cancel_mono b.right).mp
  rw [Category.assoc, hl, Under.w, Under.w]
end

def leg (s : Finset (Key C)) : (alg C h s).obj ⟶ C.obj :=
  generatedAlgebraInclusion C.obj (family C s) (models C s h)

lemma legInj (s : Finset (Key C)) (U) :
    Function.Injective ((leg C h s).right.hom.app U) :=
  Subtype.val_injective

instance legMono (s : Finset (Key C)) : Mono (leg C h s) := by
  have := rightMono _ (legInj C h s)
  exact Under.mono_of_mono_right _

lemma transition {s t : Finset (Key C)} (p : s ≤ t) :
    ∃ g : (alg C h s).obj ⟶ (alg C h t).obj, g ≫ leg C h t = leg C h s :=
  factor _ _ (legInj C h t) (fun U x =>
    ⟨(⟨x.val, mono C p U.unop x.property⟩ : generatedOn C.obj (family C t) U.unop), rfl⟩)

def diagram : Finset (Key C) ⥤ AlgebraSheaf S where
  obj s := (alg C h s).obj
  map a := (transition C h (leOfHom a)).choose
  map_id s := by
    apply (cancel_mono (leg C h s)).mp
    rw [Category.id_comp]
    exact (transition C h (le_refl s)).choose_spec
  map_comp {s t r} a b := by
    apply (cancel_mono (leg C h r)).mp
    rw [Category.assoc, (transition C h (leOfHom b)).choose_spec,
      (transition C h (leOfHom a)).choose_spec]
    exact (transition C h (leOfHom (a ≫ b))).choose_spec

def cocone : Cocone (diagram C h) where
  pt := C.obj
  ι := { app := leg C h
         naturality := by
           intro s t a
           exact (transition C h (leOfHom a)).choose_spec.trans (Category.comp_id _).symm }

/-- On each open the legs are injective and jointly surjective. -/
def colim : IsColimit (cocone C h) := by
  have hf : IsFiltered (Finset (Key C)) := inferInstance
  have hc : IsConnected (Finset (Key C)) := IsFiltered.isConnected _
  apply isColimitOfReflects (Under.forget _)
  apply isColimitOfReflects (sheafToPresheaf _ _)
  apply evaluationJointlyReflectsColimits
  intro U
  have hr : ReflectsColimitsOfShape (Finset (Key C)) (forget CommRingCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  apply isColimitOfReflects (forget CommRingCat.{u})
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro b
    obtain ⟨j,hj⟩ := union C h U.unop b
    exact ⟨j,(⟨b,hj⟩ : generatedOn C.obj (family C j) U.unop),rfl⟩
  · intro j a b e
    have eq : a = b := legInj C h j U e
    subst b
    exact ⟨j,𝟙 j,rfl⟩

lemma finiteAlg (s : Finset (Key C)) (V : S.Opens) (hV : IsAffineOpen V) :
    letI := (algebraSections (alg C h s).obj V).hom.hom.toAlgebra
    Module.Finite Γ(S, V) (algebraSections (alg C h s).obj V).right := by
  change Module.Finite Γ(S, V) (generatedOn C.obj (family C s) V)
  rw [generatedOn_affine C.obj _ hV]
  exact generated_finite C.obj (family C s)
    (fun k => (exists_subsheaf_containing (ambient C.obj) C.property k.val.1.property
      k.val.2).choose_spec.1)
    (fun k => (exists_subsheaf_containing (ambient C.obj) C.property k.val.1.property
      k.val.2).choose_spec.2.1) hV (h V hV)

end Approx
open Approx

theorem finiteColimit : Specs.GeoVolumeTwo.EtaIntegralAlgebras.finiteColimit.{u} := by
  intro S _ C h
  classical
  exact ⟨Finset (Key C), inferInstance, inferInstance, diagram C h, cocone C h,
    ⟨colim C h⟩, rfl, fun i => ⟨alg C h i, rfl, finiteAlg C h i⟩⟩

end GeoVolumeTwo.EtaIntegralAlgebras
