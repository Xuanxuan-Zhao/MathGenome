import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupOfIdeal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProj
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.CategoryTheory.Sites.Subsheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial TopologicalSpace
open HomogeneousLocalization
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra)
open Specs.SchemeFoundations.ClosedSubschemes (idealSections)

universe u

namespace SchemeFoundations.BlowupOfIdeal

noncomputable section

def blowup : BlowupType.{u} :=
  Specs.SchemeFoundations.BlowupOfIdeal.blowup

def imageIdeal : ImageIdealType.{u} :=
  Specs.SchemeFoundations.BlowupOfIdeal.imageIdeal

def chartAlgebra : ChartAlgebraType.{u} :=
  Specs.SchemeFoundations.BlowupOfIdeal.chartAlgebra

theorem affineRees : AffineReesStatement.{u} := by
  intro X I M U
  have hm (b : M.algebra.ring U.1) : M.polynomial U.1 b ∈ reesAlgebra (I.ideal U) := by
    rw [mem_reesAlgebra_iff]
    simpa only [powerSections_affine] using
      (M.mem_range U.1 _).mp (Set.mem_range_self b)
  let m := (M.polynomial U.1).codRestrict (reesAlgebra (I.ideal U)) hm
  have hbij : Function.Bijective m := by
    refine ⟨fun x y h => M.injective U.1 (congrArg Subtype.val h), ?_⟩
    intro p
    have hp : ∀ n, p.val.coeff n ∈ powerSections I U.1 n := by
      simpa only [powerSections_affine] using (mem_reesAlgebra_iff _ _).mp p.property
    obtain ⟨b, hb⟩ := (M.mem_range U.1 p.val).mpr hp
    exact ⟨b, Subtype.ext hb⟩
  exact ⟨AlgEquiv.ofBijective m hbij, fun _ => rfl⟩

section ImageIdeal

open Scheme.IdealSheafData

private abbrev topAffine (X : Scheme.{u}) [IsAffine X] : X.affineOpens :=
  ⟨⊤, isAffineOpen_top X⟩

private theorem affineIdeal_le_iff {X : Scheme.{u}} [IsAffine X]
    {I J : X.IdealSheafData} :
    I ≤ J ↔ I.ideal (topAffine X) ≤ J.ideal (topAffine X) :=
  ⟨fun h => h _, le_of_isAffine⟩

private theorem ideal_comap_affineTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (I : X.IdealSheafData) (f : Y ⟶ X) :
    (I.comap f).ideal (topAffine Y) = (I.ideal (topAffine X)).map f.appTop.hom := by
  let A := (I.comap f).ideal (topAffine Y)
  let B := (I.ideal (topAffine X)).map f.appTop.hom
  have h (J : Ideal Γ(Y, ⊤)) : A ≤ J ↔ B ≤ J := by
    let K := ofIdealTop J
    have hK : K.ideal (topAffine Y) = J := by simp [K, topAffine]
    have hmap : (K.map f).ideal (topAffine X) = J.comap f.appTop.hom := by
      rw [ideal_map_of_isAffineHom]
      change (K.ideal (topAffine Y)).comap f.appTop.hom = _
      rw [hK]
    rw [← hK, ← affineIdeal_le_iff, ← le_map_iff_comap_le, affineIdeal_le_iff, hmap, hK]
    exact (Ideal.map_le_iff_le_comap (f := f.appTop.hom)).symm
  exact le_antisymm ((h B).2 le_rfl) ((h A).1 le_rfl)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem ideal_comap_open_top {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    letI : IsAffine U.1 := U.2
    ((I.comap U.1.ι).ideal (topAffine U.1)).map U.1.topIso.hom.hom = I.ideal U := by
  letI : IsAffine U.1 := U.2
  rw [ideal_comap_of_isOpenImmersion]
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  let W : X.affineOpens := ⟨U.1.ι ''ᵁ ⊤, by rw [U.1.ι_image_top]; exact U.2⟩
  have hw : W ≤ U := le_of_eq (Subtype.ext U.1.ι_image_top)
  have hm := I.map_ideal (U := W) (V := U) hw
  have hn : (X.presheaf.map (homOfLE hw).op).hom = U.1.topIso.inv.hom := rfl
  change (I.ideal W).map U.1.topIso.hom.hom = _
  rw [← hm, hn, Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]

set_option backward.isDefEq.respectTransparency false in
theorem imageIdealSections : ImageIdealSectionsStatement.{u} := by
  intro X Y I f U V h
  letI : IsAffine U.1 := U.2
  letI : IsAffine V.1 := V.2
  let g := f.resLE U.1 V.1 h
  have hc : (I.comap f).comap V.1.ι = (I.comap U.1.ι).comap g := by
    rw [← comap_comp, ← comap_comp, f.resLE_comp_ι h]
  have he := ideal_comap_open_top (I.comap f) V
  rw [hc, ideal_comap_affineTop, Ideal.map_map, ← CommRingCat.hom_comp] at he
  have ha : g.appTop ≫ V.1.topIso.hom = U.1.topIso.hom ≫ f.appLE U.1 V.1 h := by
    change (f.resLE U.1 V.1 h).app ⊤ ≫ _ = _
    rw [f.resLE_app_top]
    simp
  rw [ha, CommRingCat.hom_comp, ← Ideal.map_map, ideal_comap_open_top] at he
  exact he.symm

end ImageIdeal

section ReesSections

variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens)

private theorem mem_powerSections (n : ℕ) (x : Γ(X, U)) :
    x ∈ powerSections I U n ↔ ∀ (V : X.affineOpens) (h : V.1 ≤ U),
      X.presheaf.map (homOfLE h).op x ∈ (I.ideal V ^ n : Ideal Γ(X, V)) := by
  simp only [powerSections, idealSections, Ideal.mem_iInf, Ideal.mem_comap,
    Scheme.IdealSheafData.ideal_pow]
  rfl

private theorem powerSections_zero : powerSections I U 0 = ⊤ := by
  ext r
  simp [mem_powerSections]

private theorem mul_mem_powerSections {n m : ℕ} {r s : Γ(X, U)}
    (hr : r ∈ powerSections I U n) (hs : s ∈ powerSections I U m) :
    r * s ∈ powerSections I U (n + m) := by
  rw [mem_powerSections] at hr hs ⊢
  intro V h
  rw [map_mul, pow_add]
  exact Ideal.mul_mem_mul (hr V h) (hs V h)

private theorem res_mem_powerSections {V : X.Opens} (h : V ≤ U) {n : ℕ} {r : Γ(X, U)}
    (hr : r ∈ powerSections I U n) :
    X.presheaf.map (homOfLE h).op r ∈ powerSections I V n := by
  rw [mem_powerSections] at hr ⊢
  intro W hW
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  exact hr W (hW.trans h)

private def sectionsAlgebra : Subalgebra Γ(X, U) (Γ(X, U))[X] where
  carrier := {p | ∀ n, p.coeff n ∈ powerSections I U n}
  zero_mem' n := by simp
  add_mem' hp hq n := by rw [coeff_add]; exact add_mem (hp n) (hq n)
  mul_mem' hp hq n := by
    rw [coeff_mul]
    apply Ideal.sum_mem
    rintro ⟨j, k⟩ hjk
    rw [← Finset.mem_antidiagonal.mp hjk]
    exact mul_mem_powerSections I U (hp j) (hq k)
  one_mem' n := by
    cases n with
    | zero => simp [powerSections_zero I U]
    | succ n => rw [coeff_one]; exact zero_mem _
  algebraMap_mem' r n := by
    change (C r).coeff n ∈ powerSections I U n
    rw [coeff_C]
    split_ifs with h
    · subst n
      rw [powerSections_zero]
      trivial
    · exact zero_mem _

private def sectionsMap {U V : X.Opens} (h : V ≤ U) :
    sectionsAlgebra I U →+* sectionsAlgebra I V :=
  ((Polynomial.mapRingHom (X.presheaf.map (homOfLE h).op).hom).comp
    (sectionsAlgebra I U).val.toRingHom).codRestrict (sectionsAlgebra I V).toSubring
      (fun r n => by
        change ((r.val).map (X.presheaf.map (homOfLE h).op).hom).coeff n ∈ _
        rw [coeff_map]
        exact res_mem_powerSections I U h (r.property n))

private def reesPresheaf : X.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj V := CommRingCat.of (sectionsAlgebra I V.unop)
  map i := CommRingCat.ofHom (sectionsMap I i.unop.le)
  map_id V := by
    ext r : 2
    apply Subtype.ext
    change r.val.map (X.presheaf.map (𝟙 V)).hom = r.val
    simp
  map_comp {V W Z} i j := by
    ext r : 2
    apply Subtype.ext
    change r.val.map (X.presheaf.map (i ≫ j)).hom =
      (r.val.map (X.presheaf.map i).hom).map (X.presheaf.map j).hom
    simp [Polynomial.map_map]

private def reesScalar : X.presheaf ⟶ reesPresheaf I where
  app V := CommRingCat.ofHom (algebraMap Γ(X, V.unop) (sectionsAlgebra I V.unop))
  naturality {V W} i := by
    ext r : 2
    apply Subtype.ext
    change C (X.presheaf.map i r) = (C r).map (X.presheaf.map i).hom
    rw [map_C]

private local instance sectionAlgebra (U : X.Opens) :
    Algebra Γ(X, U) (sectionsAlgebra I U) :=
  ((reesScalar I).app (op U)).hom.toAlgebra

private def polynomialInclusion : sectionsAlgebra I U →ₐ[Γ(X, U)] (Γ(X, U))[X] where
  toFun := Subtype.val
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private def termLinear (n : ℕ) :
    powerSections I U n →ₗ[Γ(X, U)] sectionsAlgebra I U where
  toFun b := ⟨monomial n b.val, fun j => by
    rw [coeff_monomial]
    split_ifs with h
    · subst j
      exact b.property
    · exact zero_mem _⟩
  map_add' b c := Subtype.ext (map_add (monomial n) b.val c.val)
  map_smul' r b := by
    apply Subtype.ext
    rw [Algebra.smul_def]
    change monomial n (r * b.val) = C r * monomial n b.val
    rw [← monomial_zero_left, monomial_mul_monomial, zero_add]

private theorem termLinear_injective (n : ℕ) : Function.Injective (termLinear I U n) := by
  intro b c h
  apply Subtype.ext
  have h' : (monomial n b.val).coeff n = (monomial n c.val).coeff n :=
    congrArg (fun p : sectionsAlgebra I U => p.val.coeff n) h
  simpa only [coeff_monomial, ite_true] using h'

private def sectionsGrade (n : ℕ) : Submodule Γ(X, U) (sectionsAlgebra I U) :=
  (termLinear I U n).range

private def termEquiv (n : ℕ) : powerSections I U n ≃ₗ[Γ(X, U)] sectionsGrade I U n :=
  LinearEquiv.ofInjective _ (termLinear_injective I U n)

private instance sectionsGradeGradedMonoid : SetLike.GradedMonoid (sectionsGrade I U) where
  one_mem := by
    refine ⟨⟨1, by simp [powerSections_zero]⟩, Subtype.ext ?_⟩
    exact monomial_zero_left (R := Γ(X, U)) (a := 1)
  mul_mem {n m b c} hb hc := by
    obtain ⟨r, rfl⟩ := hb
    obtain ⟨s, rfl⟩ := hc
    refine ⟨⟨r.val * s.val, mul_mem_powerSections I U r.property s.property⟩, Subtype.ext ?_⟩
    exact (monomial_mul_monomial n m r.val s.val).symm

private def sectionCoeff (n : ℕ) : sectionsAlgebra I U →ₗ[Γ(X, U)] Γ(X, U) :=
  (lcoeff _ n).comp (polynomialInclusion I U).toLinearMap

set_option maxHeartbeats 600000 in
private theorem sectionsGrade_internal : DirectSum.IsInternal (sectionsGrade I U) := by
  classical
  let G := sectionsGrade I U
  let C := DirectSum.coeLinearMap G
  have hcoeff (n : ℕ) : (sectionCoeff I U n).comp C =
      ((sectionCoeff I U n).comp (G n).subtype).comp
        (DirectSum.component Γ(X, U) ℕ (fun i => G i) n) := by
    apply DirectSum.linearMap_ext
    intro i
    ext x
    obtain ⟨b, rfl⟩ := (termEquiv I U i).surjective x
    by_cases h : i = n
    · subst i
      simp only [LinearMap.comp_apply, C, DirectSum.coeLinearMap_lof,
        DirectSum.component.lof_self, Submodule.subtype_apply]
    · simp only [LinearMap.comp_apply, C, DirectSum.coeLinearMap_lof,
        DirectSum.component.of, dite_eq_right h, map_zero]
      change (monomial i b.val).coeff n = 0
      simp [coeff_monomial, h]
  change Function.Bijective C
  constructor
  · intro x y h
    apply DirectSum.ext_component Γ(X, U)
    intro n
    obtain ⟨b, hb⟩ := (termEquiv I U n).surjective
      (DirectSum.component Γ(X, U) ℕ (fun i => G i) n x)
    obtain ⟨c, hc⟩ := (termEquiv I U n).surjective
      (DirectSum.component Γ(X, U) ℕ (fun i => G i) n y)
    have he := DFunLike.congr_fun (hcoeff n) x
    have he' := DFunLike.congr_fun (hcoeff n) y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hb] at he
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hc] at he'
    have hbval : sectionCoeff I U n (C x) = b.val := by
      change sectionCoeff I U n (C x) = (monomial n b.val).coeff n at he
      simpa only [coeff_monomial, ite_true] using he
    have hcval : sectionCoeff I U n (C y) = c.val := by
      change sectionCoeff I U n (C y) = (monomial n c.val).coeff n at he'
      simpa only [coeff_monomial, ite_true] using he'
    have heq : b = c := Subtype.ext (hbval.symm.trans ((congrArg (sectionCoeff I U n) h).trans hcval))
    rw [← hb, ← hc, heq]
  · intro f
    have hf (n : ℕ) : f.val.coeff n ∈ powerSections I U n := f.property n
    refine ⟨∑ n ∈ f.val.support, DirectSum.of (fun i => G i) n
      (termEquiv I U n ⟨f.val.coeff n, hf n⟩), ?_⟩
    apply Subtype.ext
    have hcoe (n : ℕ) : (C (DirectSum.of (fun i => G i) n
        (termEquiv I U n ⟨f.val.coeff n, hf n⟩))).val = monomial n (f.val.coeff n) := by
      rw [show C = DirectSum.coeLinearMap G from rfl, DirectSum.coeLinearMap_of]
      rfl
    rw [map_sum]
    change (sectionsAlgebra I U).val (∑ n ∈ f.val.support, C _) = f.val
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun n _ => hcoe n)).trans f.val.as_sum_support.symm

@[instance_reducible]
private def sectionsGraded : GradedAlgebra (sectionsGrade I U) :=
  (sectionsGrade_internal I U).gradedAlgebra

private def powerSubmodule (n : ℕ) : (PresheafOfModules.unit X.ringCatSheaf.obj).Submodule where
  obj V := powerSections I V.unop n
  map i := fun _ hr => res_mem_powerSections I _ i.unop.le hr

private theorem powerSubmodule_isSheaf (n : ℕ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (powerSubmodule I n).toPresheafOfModules.presheaf := by
  let N := powerSubmodule I n
  let F := PresheafOfModules.unit X.ringCatSheaf.obj
  have hF : Presieve.IsSheaf (Opens.grothendieckTopology X) (F.presheaf ⋙ forget _) := by
    apply (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp
    exact Presheaf.isSheaf_comp_of_isSheaf _ _ _
      (SheafOfModules.unit X.ringCatSheaf).isSheaf
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
  change Presheaf.IsSheaf _ N.toSubfunctor.toFunctor
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type, N.toSubfunctor.isSheaf_iff hF]
  intro V r hr
  let K := I ^ n
  let q := Specs.SchemeFoundations.ClosedSubschemes.structureMap K.subschemeι
  have hker (W : X.Opens) : RingHom.ker (q.hom.app (op W)).hom = powerSections I W n := by
    exact (SchemeFoundations.ClosedSubschemes.structure_sheaf_quotient K.subschemeι).1 W |>.trans
      (congrArg (fun J : X.IdealSheafData => idealSections J W) K.ker_subschemeι)
  change r ∈ powerSections I V.unop n
  rw [← hker]
  change q.hom.app V r = 0
  apply TopCat.Presheaf.section_ext _ V.unop
  intro x hx
  obtain ⟨W, i, hi, hxW⟩ := hr x hx
  have hri : X.presheaf.map i.op r ∈ powerSections I W n := hi
  rw [← hker] at hri
  have hq : q.hom.app (op W) (X.presheaf.map i.op r) = 0 := hri
  let F' := Specs.SchemeFoundations.ClosedSubschemes.pushedStructure K.subschemeι
  have hnat : q.hom.app (op W) (X.presheaf.map i.op r) =
      F'.obj.map i.op (q.hom.app V r) := q.hom.naturality_apply i.op r
  rw [hq] at hnat
  calc
    _ = TopCat.Presheaf.germ F'.obj W x hxW (F'.obj.map i.op (q.hom.app V r)) :=
      (TopCat.Presheaf.germ_res_apply _ i x hxW _).symm
    _ = _ := by rw [← hnat, map_zero, map_zero]

private def degreeModule (n : ℕ) : X.Modules where
  val := (powerSubmodule I n).toPresheafOfModules
  isSheaf := powerSubmodule_isSheaf I n

set_option backward.isDefEq.respectTransparency false in
private theorem affine_image_top (U : X.affineOpens) : U.2.fromSpec ''ᵁ ⊤ = U.1 := by
  letI : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  exact U.2.fromSpec.image_top_eq_opensRange.trans U.2.opensRange_fromSpec

set_option backward.isDefEq.respectTransparency false in
private def degreeAffineSections (U : X.affineOpens) (n : ℕ)
    (V : (Spec Γ(X, U)).Opens) (W : X.Opens)
    (h : W ≤ U.1) (he : U.2.fromSpec ''ᵁ V = W) :
    letI := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    Γ((degreeModule I n).restrict U.2.fromSpec, V) ≃ₗ[Γ(X, U)] powerSections I W n := by
  let R := Γ(X, U)
  let f := U.2.fromSpec
  let M := degreeModule I n
  let e := M.restrictAppIso f V ≪≫ M.presheaf.mapIso (eqToIso he.symm).op
  letI : Algebra R Γ(X, W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  refine
    { toFun := e.hom
      invFun := e.inv
      left_inv := e.hom_inv_id_apply
      right_inv := e.inv_hom_id_apply
      map_add' := e.hom.hom.map_add
      map_smul' := ?_ }
  intro r m
  have hV : V ≤ f ⁻¹ᵁ U.1 := by rw [U.2.fromSpec_preimage_self]; exact le_top
  have happ : f.appLE U.1 V hV = (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map V.leTop.op := by
    rw [Scheme.Hom.appLE, U.2.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    rfl
  have hring : (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map V.leTop.op ≫
      (f.appIso V).inv ≫ X.presheaf.map (eqToHom he.symm).op =
      X.presheaf.map (homOfLE h).op := by
    rw [← Category.assoc, ← Category.assoc, ← happ, f.appLE_appIso_inv]
    rw [← Functor.map_comp]
    rfl
  change e.hom (r • (show Γ(M.restrict f, V) from m)) = _
  rw [Scheme.Modules.smul_Spec_def]
  simp only [e, Iso.trans_hom, ConcreteCategory.comp_apply,
    Scheme.Modules.smul_restrictAppIso_hom_apply, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  change M.presheaf.map (eqToHom he.symm).op
      ((f.appIso V).inv (((Spec R).presheaf.map V.leTop.op) ((Scheme.ΓSpecIso R).inv r)) •
        (M.restrictAppIso f V).hom m) =
    X.presheaf.map (homOfLE h).op r •
      M.presheaf.map (eqToHom he.symm).op ((M.restrictAppIso f V).hom m)
  rw [M.map_smul]
  congr 1
  exact congrArg (fun k : R ⟶ Γ(X, W) => k r) hring

set_option backward.isDefEq.respectTransparency false in
private theorem degreeAffineSections_natural (U : X.affineOpens) (n : ℕ)
    (s : Γ(X, U)) (x : Γ((degreeModule I n).restrict U.2.fromSpec, ⊤)) :
    let h := X.basicOpen_le s
    let V := PrimeSpectrum.basicOpen s
    letI := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    (degreeAffineSections I U n V (X.basicOpen s) h (U.2.fromSpec_image_basicOpen s)
      (((degreeModule I n).restrict U.2.fromSpec).presheaf.map V.leTop.op x)).val =
    X.presheaf.map (homOfLE h).op
      (degreeAffineSections I U n ⊤ U.1 le_rfl (affine_image_top U) x).val := by
  change (degreeAffineSections I U n (PrimeSpectrum.basicOpen s) (X.basicOpen s)
    (X.basicOpen_le s) (U.2.fromSpec_image_basicOpen s)
    (((degreeModule I n).restrict U.2.fromSpec).presheaf.map
      (PrimeSpectrum.basicOpen s).leTop.op x)).val = _
  let f := U.2.fromSpec
  rw [show ((degreeModule I n).restrict f).presheaf.map (PrimeSpectrum.basicOpen s).leTop.op =
      (degreeModule I n).presheaf.map (f.opensFunctor.map (PrimeSpectrum.basicOpen s).leTop).op
      from rfl]
  change X.presheaf.map (eqToHom (U.2.fromSpec_image_basicOpen s).symm).op
      (X.presheaf.map (f.opensFunctor.map (PrimeSpectrum.basicOpen s).leTop).op x.val) =
    X.presheaf.map (homOfLE (X.basicOpen_le s)).op
      (X.presheaf.map (eqToHom (affine_image_top U).symm).op x.val)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem degreeModule_qc (n : ℕ) : (degreeModule I n).IsQuasicoherent := by
  apply ((SchemeFoundations.QuasiCoherentAffineTest.module_affine_test X (degreeModule I n)).2).mpr
  intro U hU
  let A : X.affineOpens := ⟨U, hU⟩
  let R := Γ(X, U)
  let M := (degreeModule I n).restrict hU.fromSpec
  change IsIso M.fromTildeΓ
  rw [isIso_fromTildeΓ_iff_isLocalizing]
  intro s
  let V := PrimeSpectrum.basicOpen s
  let S := Γ(X, X.basicOpen s)
  let h := X.basicOpen_le s
  letI : Algebra R S := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : IsLocalization.Away s S := hU.isLocalization_basicOpen s
  let N := (I ^ n).ideal A
  let L := N.map (algebraMap R S)
  have he0 : powerSections I U n = N := powerSections_affine I A n
  have he1 : powerSections I (X.basicOpen s) n = L := by
    exact (powerSections_affine I (X.affineBasicOpen (U := A) s) n).trans
      ((I ^ n).map_ideal_basicOpen A s).symm
  let e0' := degreeAffineSections I A n ⊤ U le_rfl (affine_image_top A)
  let e00 : powerSections I U n ≃ₗ[R] N := LinearEquiv.ofEq _ _ he0
  let e0 : Γ(M, ⊤) ≃ₗ[R] N := by
    refine
      { toEquiv := e0'.toEquiv.trans e00.toEquiv
        map_add' := ?_
        map_smul' := ?_ }
    · intro x y
      apply Subtype.ext
      change (e0' (x + y)).val = (e0' x).val + (e0' y).val
      exact congrArg Subtype.val (e0'.map_add x y)
    · intro r x
      apply Subtype.ext
      have hsmul := congrArg Subtype.val (e0'.map_smul r x)
      change (e0' (r • x)).val =
        X.presheaf.map (homOfLE (show U ≤ U from le_rfl)).op r * (e0' x).val at hsmul
      have hid : X.presheaf.map (homOfLE (show U ≤ U from le_rfl)).op r = r := by
        change X.presheaf.map (𝟙 (op U)) r = r
        simp
      rw [hid] at hsmul
      exact hsmul
  let e1 : Γ(M, V) ≃ₗ[R] (L.restrictScalars R) :=
    (degreeAffineSections I A n V (X.basicOpen s) h (hU.fromSpec_image_basicOpen s)).trans
      ((LinearEquiv.ofEq _ _ he1).restrictScalars R)
  let r := ((modulesSpecToSheaf.obj M).obj.map V.leTop.op).hom
  change IsLocalizedModule (.powers s) r
  have he : e1.toLinearMap.comp r = (Algebra.idealMap S N).comp e0.toLinearMap := by
    ext x : 1
    apply Subtype.ext
    exact degreeAffineSections_natural I A n s x
  rw [← IsLocalizedModule.comp_iff_of_bijective_left _ e1.toLinearMap e1.bijective, he,
    IsLocalizedModule.comp_iff_of_bijective_right _ e0.toLinearMap e0.bijective]
  exact Algebra.idealMap_isLocalizedModule S (Submonoid.powers s) N

set_option backward.isDefEq.respectTransparency false in
private def reesAlgebraData (hqc : ∀ n, (degreeModule I n).IsQuasicoherent) :
    QCGradedAlgebra X where
  sections := reesPresheaf I
  scalar := reesScalar I
  grading U := sectionsGrade I U
  graded U := sectionsGraded I U
  degree := degreeModule I
  qc := hqc
  degreeSections U n := termEquiv I U n
  map_mem {U V} h {n x} hx := by
    change x ∈ sectionsGrade I U n at hx
    obtain ⟨b, rfl⟩ := hx
    refine ⟨⟨_, res_mem_powerSections I U h b.property⟩, Subtype.ext ?_⟩
    change monomial n (X.presheaf.map (homOfLE h).op b.val) =
      (monomial n b.val).map (X.presheaf.map (homOfLE h).op).hom
    rw [map_monomial]
  degreeSections_res {U V} h n b := by
    apply Subtype.ext
    change monomial n (X.presheaf.map (homOfLE h).op (show Γ(X, U) from b.val)) =
      (monomial n (show Γ(X, U) from b.val)).map (X.presheaf.map (homOfLE h).op).hom
    rw [map_monomial]
  zero_bijective U := by
    letI := sectionsGraded I U
    change Function.Bijective
      (Specs.SchemeFoundations.ProjAffineBaseChange.scalarToZero (sectionsGrade I U))
    constructor
    · intro r s h
      have hc : (C r).coeff 0 = (C s).coeff 0 :=
        congrArg (fun x : sectionsGrade I U 0 => x.val.val.coeff 0) h
      simpa using hc
    · rintro ⟨p, hp⟩
      obtain ⟨b, rfl⟩ := hp
      refine ⟨b.val, Subtype.ext (Subtype.ext ?_)⟩
      exact (monomial_zero_left (a := b.val)).symm

set_option backward.isDefEq.respectTransparency false in
private def realizeRees (hqc : ∀ n, (degreeModule I n).IsQuasicoherent) : ReesModel I where
  algebra := reesAlgebraData I hqc
  polynomial U := polynomialInclusion I U
  injective _ := Subtype.val_injective
  mem_range _ p := ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun h => ⟨⟨p, h⟩, rfl⟩⟩
  naturality _ _ := rfl
  term := termEquiv I
  polynomial_term _ _ _ := rfl

end ReesSections

theorem reesModel : ReesStatement.{u} := by
  intro X I
  exact ⟨realizeRees I (degreeModule_qc I)⟩

/-- The polynomial realization used to form the blowup. -/
def rees (X : Scheme.{u}) (I : X.IdealSheafData) : ReesModel I :=
  Classical.choice (reesModel X I)

theorem blowup_eq_relativeProj (X : Scheme.{u}) (I : X.IdealSheafData) :
    blowup X I = Specs.SchemeFoundations.RelativeProj.relativeProj X (rees X I).algebra :=
  dite_eq_left (reesModel X I)

theorem blowupModel : BlowupModelStatement.{u} :=
  fun X I => ⟨rees X I, blowup_eq_relativeProj X I⟩

section AffineChart

variable {X : Scheme.{u}} {I : X.IdealSheafData} (M : ReesModel I)
  (U : X.affineOpens) (a : I.ideal U)

private theorem polynomial_affineTerm (n : ℕ) (b : (I.ideal U ^ n : Ideal Γ(X, U))) :
    M.polynomial U.1 (M.affineTerm U n b : M.algebra.ring U.1) = monomial n b.val :=
  M.polynomial_term U.1 n _

private def evaluateAtOne : M.algebra.ring U.1 →+* Γ(X, U) :=
  (evalRingHom (1 : Γ(X, U))).comp (M.polynomial U.1).toRingHom

@[simp]
private theorem evaluateAtOne_term (n : ℕ) (b : (I.ideal U ^ n : Ideal Γ(X, U))) :
    evaluateAtOne M U (M.affineTerm U n b) = b.val := by
  change eval 1 (M.polynomial U.1 (M.affineTerm U n b)) = b.val
  rw [polynomial_affineTerm, eval_monomial, one_pow, mul_one]

private theorem evaluateAtOne_generator :
    evaluateAtOne M U (M.generator U a) = a.val :=
  evaluateAtOne_term M U 1 _

set_option quotPrecheck false in
local notation "grade" => M.algebra.grading U.1

set_option quotPrecheck false in
local notation "den" => (M.generator U a : M.algebra.ring U.1)

local notation "L" => Localization.Away a.val

private theorem evaluateAtOne_powers :
    Submonoid.powers den ≤ (Submonoid.powers a.val).comap (evaluateAtOne M U) := by
  rintro _ ⟨k, rfl⟩
  exact ⟨k, by rw [map_pow, evaluateAtOne_generator]⟩

private def chartToLocalization : Away grade den →+* L :=
  (IsLocalization.map L (evaluateAtOne M U) (evaluateAtOne_powers M U a)).comp
    (algebraMap (Away grade den) (Localization.Away den))

private def chartFraction (n : ℕ) (b : (I.ideal U ^ n : Ideal Γ(X, U))) :
    Away grade den :=
  Away.mk grade (M.generator U a).property n (M.affineTerm U n b) (by simp)

@[simp]
private theorem chartToLocalization_fraction
    (n : ℕ) (b : (I.ideal U ^ n : Ideal Γ(X, U))) :
    chartToLocalization M U a (chartFraction M U a n b) =
      IsLocalization.mk' L b.val (Submonoid.pow a.val n) := by
  unfold chartToLocalization chartFraction
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.map_mk', evaluateAtOne_term]
  congr 1
  apply Subtype.ext
  exact (map_pow (evaluateAtOne M U) den n).trans (by rw [evaluateAtOne_generator]; rfl)

private theorem chartFraction_surjective (z : Away grade den) :
    ∃ n b, chartFraction M U a n b = z := by
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective grade (M.generator U a).property z
  have hx' : x ∈ grade n := by simpa using hx
  obtain ⟨b, hb⟩ := (M.term U.1 n).surjective ⟨x, hx'⟩
  have hba : b.val ∈ (I.ideal U ^ n : Ideal Γ(X, U)) := by
    simpa only [powerSections_affine] using b.property
  refine ⟨n, ⟨b.val, hba⟩, ?_⟩
  have hval : (M.affineTerm U n ⟨b.val, hba⟩ : M.algebra.ring U.1) = x :=
    congrArg Subtype.val hb
  apply HomogeneousLocalization.val_injective
  simp only [chartFraction, Away.val_mk, hval]

private theorem chartToLocalization_injective :
    Function.Injective (chartToLocalization M U a) := by
  apply (injective_iff_map_eq_zero _).2
  intro z hz
  obtain ⟨n, b, rfl⟩ := chartFraction_surjective M U a z
  rw [chartToLocalization_fraction, IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := hz
  have hkill : den ^ k * (M.affineTerm U n b : M.algebra.ring U.1) = 0 := by
    apply M.injective U.1
    have hgen : M.polynomial U.1 den = monomial 1 a.val :=
      polynomial_affineTerm M U 1 _
    rw [map_mul, map_pow, hgen, polynomial_affineTerm, monomial_pow,
      monomial_mul_monomial, hk, monomial_zero_right, map_zero]
  apply HomogeneousLocalization.val_injective
  rw [chartFraction, Away.val_mk, Localization.mk_eq_mk', val_zero,
    IsLocalization.mk'_eq_zero_iff]
  exact ⟨Submonoid.pow den k, hkill⟩

private theorem fraction_mem_chart (n : ℕ) (b : Γ(X, U)) (hb : b ∈ I.ideal U ^ n) :
    IsLocalization.mk' L b (Submonoid.pow a.val n) ∈ chartAlgebra (I.ideal U) a.val := by
  induction n generalizing b with
  | zero =>
    have hd : Submonoid.pow a.val 0 = 1 := Subtype.ext (pow_zero _)
    rw [hd, IsLocalization.mk'_one]
    exact Subalgebra.algebraMap_mem _ _
  | succ n ih =>
    rw [pow_succ'] at hb
    induction hb using Submodule.mul_induction_on' with
    | mem_mul_mem r hr s hs =>
      have hd : Submonoid.pow a.val (n + 1) =
          (⟨a.val, Submonoid.mem_powers a.val⟩ : Submonoid.powers a.val) *
            Submonoid.pow a.val n := Subtype.ext (pow_succ' _ _)
      rw [hd, IsLocalization.mk'_mul]
      exact mul_mem (Algebra.subset_adjoin ⟨⟨r, hr⟩, rfl⟩) (ih s hs)
    | add r s hr hs mr ms =>
      rw [← Localization.mk_eq_mk', ← Localization.add_mk_self]
      simpa only [Localization.mk_eq_mk'] using add_mem mr ms

private def chartAlgebraMap :
    letI := Specs.SchemeFoundations.ProjAffineBaseChange.chartAlgebra grade den
    Away grade den →ₐ[Γ(X, U)] L :=
  letI := Specs.SchemeFoundations.ProjAffineBaseChange.chartAlgebra grade den
  { chartToLocalization M U a with
    commutes' := fun r => by
      change chartToLocalization M U a
        (fromZeroRingHom grade (Submonoid.powers den)
          (Specs.SchemeFoundations.ProjAffineBaseChange.scalarToZero grade r)) = _
      let b : (I.ideal U ^ 0 : Ideal Γ(X, U)) := ⟨r, by simp⟩
      have hb : (M.affineTerm U 0 b : M.algebra.ring U.1) =
          algebraMap Γ(X, U) (M.algebra.ring U.1) r := by
        apply M.injective U.1
        rw [polynomial_affineTerm, AlgHom.commutes]
        exact monomial_zero_left (R := Γ(X, U)) (a := r)
      have he : chartFraction M U a 0 b =
          fromZeroRingHom grade (Submonoid.powers den)
            (Specs.SchemeFoundations.ProjAffineBaseChange.scalarToZero grade r) := by
        apply HomogeneousLocalization.val_injective
        rw [chartFraction, Away.val_mk, hb]
        change Localization.mk _ (Submonoid.pow den 0) = Localization.mk _ 1
        rw [show Submonoid.pow den 0 = 1 from Subtype.ext (pow_zero den)]
        rfl
      rw [← he, chartToLocalization_fraction]
      rw [show Submonoid.pow a.val 0 = 1 from Subtype.ext (pow_zero a.val)]
      exact IsLocalization.mk'_one L r }

set_option backward.isDefEq.respectTransparency false in
theorem chartRing : ChartRingStatement.{u} := by
  intro X I M U a
  letI := Specs.SchemeFoundations.ProjAffineBaseChange.chartAlgebra (M.algebra.grading U.1) (M.generator U a : M.algebra.ring U.1)
  let m := chartAlgebraMap M U a
  have hmem (x : Away (M.algebra.grading U.1) (M.generator U a : M.algebra.ring U.1)) : m x ∈ chartAlgebra (I.ideal U) a.val := by
    obtain ⟨n, b, rfl⟩ := chartFraction_surjective M U a x
    change chartToLocalization M U a _ ∈ _
    rw [chartToLocalization_fraction]
    exact fraction_mem_chart U a n b.val b.property
  have hle : chartAlgebra (I.ideal U) a.val ≤ m.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨b, rfl⟩
    refine ⟨chartFraction M U a 1 ⟨b.val, by simpa only [pow_one] using b.property⟩, ?_⟩
    change chartToLocalization M U a _ = _
    rw [chartToLocalization_fraction]
    congr 1
    exact Subtype.ext (pow_one _)
  let c := m.codRestrict _ hmem
  have hbij : Function.Bijective c :=
    ⟨fun x y h => chartToLocalization_injective M U a (congrArg Subtype.val h),
      fun x => by
        obtain ⟨y, hy⟩ := hle x.property
        exact ⟨y, Subtype.ext hy⟩⟩
  exact ⟨AlgEquiv.ofBijective c hbij, chartToLocalization_fraction M U a⟩

private theorem irrelevant_le_generatorSpan :
    (HomogeneousIdeal.irrelevant grade).toIdeal ≤ Ideal.span
      (Set.range (fun a : I.ideal U => (M.generator U a : M.algebra.ring U.1))) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd x hx
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨b, hb⟩ := (M.term U.1 (n + 1)).surjective ⟨x, hx⟩
    have hb' : b.val ∈ (I.ideal U ^ (n + 1) : Ideal Γ(X, U)) := by
      simpa only [powerSections_affine] using b.property
    have hx' : (M.affineTerm U (n + 1) ⟨b.val, hb'⟩ : M.algebra.ring U.1) = x :=
      congrArg Subtype.val hb
    rw [← hx']
    have hpow (r : Γ(X, U)) (hr : r ∈ I.ideal U * I.ideal U ^ n) :
        (M.affineTerm U (n + 1) ⟨r, by rwa [pow_succ']⟩ : M.algebra.ring U.1) ∈
          Ideal.span (Set.range (fun a : I.ideal U => (M.generator U a : M.algebra.ring U.1))) := by
      induction hr using Submodule.mul_induction_on' with
      | mem_mul_mem r hr s hs =>
        have hrs := Ideal.mul_mem_mul hr hs
        have he : (M.affineTerm U (n + 1) ⟨r * s, by rwa [pow_succ']⟩ : M.algebra.ring U.1) =
            (M.generator U ⟨r, hr⟩ : M.algebra.ring U.1) * M.affineTerm U n ⟨s, hs⟩ := by
          apply M.injective U.1
          rw [map_mul, polynomial_affineTerm, polynomial_affineTerm, polynomial_affineTerm,
            monomial_mul_monomial, add_comm 1 n]
        rw [he]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨r, hr⟩, rfl⟩)
      | add r hr s hs mr ms =>
        have hrs := add_mem hr hs
        have he : (M.affineTerm U (n + 1) ⟨r + s, by rwa [pow_succ']⟩ : M.algebra.ring U.1) =
            (M.affineTerm U (n + 1) ⟨r, by rwa [pow_succ']⟩ : M.algebra.ring U.1) +
            M.affineTerm U (n + 1) ⟨s, by rwa [pow_succ']⟩ := by
          apply M.injective U.1
          rw [map_add, polynomial_affineTerm, polynomial_affineTerm, polynomial_affineTerm,
            ← map_add]
        rw [he]
        exact add_mem mr ms
    exact hpow b.val (by rwa [← pow_succ'])

set_option backward.isDefEq.respectTransparency false in
private theorem chartImmersion_open (e : ChartRingEquiv M U a) :
    IsOpenImmersion (chartImmersion M U a e) := by
  let m : CommRingCat.of (Away grade den) ⟶ CommRingCat.of (chartAlgebra (I.ideal U) a.val) :=
    CommRingCat.ofHom e.toRingEquiv.toRingHom
  have hm : IsIso m := (ConcreteCategory.isIso_iff_bijective m).mpr e.bijective
  have hi : IsIso (Spec.map m) := inferInstance
  change IsOpenImmersion (Spec.map m ≫
    Proj.awayι grade den (M.generator U a).property Nat.zero_lt_one)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem chartImmersion_base (e : ChartRingEquiv M U a) :
    chartImmersion M U a e ≫ M.algebra.chartBase U =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (chartAlgebra (I.ideal U) a.val))) ≫
        U.2.isoSpec.inv := by
  let m : CommRingCat.of (Away grade den) ⟶ CommRingCat.of (chartAlgebra (I.ideal U) a.val) :=
    CommRingCat.ofHom e.toRingEquiv.toRingHom
  change Spec.map m ≫ Proj.awayι grade den (M.generator U a).property Nat.zero_lt_one ≫
    (Proj.toSpecZero grade ≫ Spec.map (CommRingCat.ofHom
      (Specs.SchemeFoundations.ProjAffineBaseChange.scalarToZero grade))) ≫ U.2.isoSpec.inv = _
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r => e.commutes r

set_option backward.isDefEq.respectTransparency false in
private theorem range_chartImmersion (e : ChartRingEquiv M U a) :
    Set.range (chartImmersion M U a e) = (Proj.basicOpen grade den : Set (M.algebra.chart U)) := by
  let m : CommRingCat.of (Away grade den) ⟶ CommRingCat.of (chartAlgebra (I.ideal U) a.val) :=
    CommRingCat.ofHom e.toRingEquiv.toRingHom
  have hm : IsIso m := (ConcreteCategory.isIso_iff_bijective m).mpr e.bijective
  have hi : IsIso (Spec.map m) := inferInstance
  change Set.range (Spec.map m ≫ Proj.awayι grade den (M.generator U a).property Nat.zero_lt_one) = _
  rw [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso,
    Proj.opensRange_awayι]

end AffineChart

open scoped nonZeroDivisors in
/-- On an affine blowup chart the image ideal is generated by the chart
denominator, and multiplication by that generator is injective. -/
theorem chart_imageIdeal {R : Type u} [CommRing R] (I : Ideal R) (a : I) :
    let A := chartAlgebra I a.val
    I.map (algebraMap R A) = Ideal.span {algebraMap R A a.val} ∧
      algebraMap R A a.val ∈ A⁰ := by
  let A := chartAlgebra I a.val
  let L := Localization.Away a.val
  let s : Submonoid.powers a.val := ⟨a.val, Submonoid.mem_powers a.val⟩
  change I.map (algebraMap R A) = Ideal.span {algebraMap R A a.val} ∧
    algebraMap R A a.val ∈ A⁰
  constructor
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      apply Ideal.mem_span_singleton'.mpr
      refine ⟨⟨IsLocalization.mk' L b s, Algebra.subset_adjoin ⟨⟨b, hb⟩, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      exact IsLocalization.mk'_spec L b s
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact Ideal.mem_map_of_mem _ a.property
  · rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    apply Subtype.ext
    have hL : algebraMap R L a.val * x.val = 0 :=
      congrArg Subtype.val hx
    exact (IsLocalization.map_units L s).mul_left_cancel (hL.trans (mul_zero _).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem charts : ChartStatement.{u} := by
  intro X I
  classical
  obtain ⟨M, hM⟩ := blowupModel X I
  obtain ⟨G⟩ := hM ▸ SchemeFoundations.RelativeProj.gluing X M.algebra
  choose e he using fun (U : X.affineOpens) (a : I.ideal U) =>
    chartRing M U a
  refine ⟨M, G, e, he, ?_, ?_⟩
  · intro U a
    have hU : IsOpenImmersion (G.ι.app U) :=
      MorphismProperty.of_isPullback (G.isPullback U) inferInstance
    have ha := chartImmersion_open M U a (e U a)
    refine ⟨IsOpenImmersion.comp _ _, ?_⟩
    rw [Category.assoc, ← (G.isPullback U).w, ← Category.assoc, chartImmersion_base]
    simp only [Category.assoc, chartAlgebra]
  · intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hu, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show (blowup X I).hom x ∈ (⊤ : X.Opens) from trivial) isOpen_univ
    let W : X.affineOpens := ⟨U, hU⟩
    have hp : x ∈ Set.range (pullback.snd W.1.ι (blowup X I).hom) := by
      rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
      exact hu
    obtain ⟨y, hy⟩ := hp
    let v := (G.isPullback W).isoPullback.inv y
    have hv : G.ι.app W v = x := by
      change ((G.isPullback W).isoPullback.inv ≫ G.ι.app W) y = x
      rw [(G.isPullback W).isoPullback_inv_snd]
      exact hy
    have hcov := Proj.iSup_basicOpen_eq_top (M.algebra.grading W.1)
      (fun a : I.ideal W => (M.generator W a : M.algebra.ring W.1))
      (irrelevant_le_generatorSpan M W)
    have hm : v ∈ (⨆ a : I.ideal W, Proj.basicOpen (M.algebra.grading W.1)
        (M.generator W a : M.algebra.ring W.1)) := by rw [hcov]; trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hm
    have hz' : v ∈ Set.range (chartImmersion M W a (e W a)) := by
      rw [range_chartImmersion]
      exact ha
    obtain ⟨z, hz⟩ := hz'
    refine ⟨W, a, z, ?_⟩
    rw [Scheme.Hom.comp_apply, hz]
    exact hv


end

end SchemeFoundations.BlowupOfIdeal
