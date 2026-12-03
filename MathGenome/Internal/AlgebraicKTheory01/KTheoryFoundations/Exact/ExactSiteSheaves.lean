import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ExactStructure
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExactSiteSheaves
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

universe u v

namespace KTheoryFoundations.ExactSite

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- Single admissible epimorphisms cover in the exact site. -/
abbrev coverage (A : ExactStructure E) := Specs.SC01Sheaves.coverageValue A

/-- A sieve covers if it contains an admissible epimorphism. -/
abbrev topology (A : ExactStructure E) := Specs.SC01Sheaves.topologyValue A

/-- Exactness on the first two terms of the section sequence of every conflation. -/
abbrev LeftExact (A : ExactStructure E) := Specs.SC01Sheaves.leftExactValue A

/-- The full subcategory of abelian-group-valued sheaves whose presheaves are additive. -/
abbrev AdditiveSheaves (A : ExactStructure E) := Specs.SC01Sheaves.additiveSheavesValue A

theorem mem_coverage_iff (A : ExactStructure E) {X : E} (R : Presieve X) :
    R ∈ coverage A X ↔ ∃ (Y : E) (p : Y ⟶ X),
      A.AdmissibleEpi p ∧ R = Presieve.singleton p :=
  Iff.rfl

theorem mem_topology_iff (A : ExactStructure E) {X : E} (R : Sieve X) :
    R ∈ topology A X ↔ ∃ (Y : E) (p : Y ⟶ X), A.AdmissibleEpi p ∧ R p :=
  Iff.rfl

theorem topology_of_coverage (A : ExactStructure E) :
    (coverage A).toGrothendieck = topology A := by
  apply le_antisymm
  · apply (Coverage.gi E).gc.le_iff_le.mpr
    rintro X R ⟨Y, p, hp, rfl⟩
    exact ⟨Y, p, hp, Sieve.le_generate _ _ _ (Presieve.singleton_self p)⟩
  · intro X R hR
    obtain ⟨Y, p, hp, hRp⟩ := (mem_topology_iff A R).mp hR
    apply (coverage A).mem_toGrothendieck_sieves_of_superset (R := Presieve.singleton p)
    · rintro Z g ⟨⟩
      exact hRp
    · exact ⟨Y, p, hp, rfl⟩

private theorem isSheaf_iff_singleton (A : ExactStructure E)
    (F : Eᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    Presheaf.IsSheaf (topology A) F ↔ ∀ {X Y : E} (p : Y ⟶ X), A.AdmissibleEpi p →
      (Presieve.singleton p).IsSheafFor (F ⋙ forget _) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _),
    isSheaf_iff_isSheaf_of_type, ← topology_of_coverage,
    Presieve.isSheaf_coverage]
  constructor
  · intro h X Y p hp
    exact h _ ⟨Y, p, hp, rfl⟩
  · rintro h X R ⟨Y, p, hp, rfl⟩
    exact h p hp

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- The kernel pair of a deflation in a conflation is the biproduct of its source
and its kernel, with projections given by the first projection and its sum
with the second projection followed by the kernel inclusion. -/
theorem conflation_isPullback (A : ExactStructure E) {S : ShortComplex E}
    (hS : A.IsConflation S) :
    IsPullback (biprod.fst : S.X₂ ⊞ S.X₁ ⟶ S.X₂) (biprod.fst + biprod.snd ≫ S.f) S.g S.g := by
  let hK := A.fIsKernel hS
  have : Mono S.f := mono_of_isLimit_fork hK
  have w : (biprod.fst : S.X₂ ⊞ S.X₁ ⟶ S.X₂) ≫ S.g =
      (biprod.fst + biprod.snd ≫ S.f) ≫ S.g := by
    simp [Preadditive.add_comp, Category.assoc, S.zero]
  let k (s : PullbackCone S.g S.g) : { k : s.pt ⟶ S.X₁ // k ≫ S.f = s.snd - s.fst } :=
    KernelFork.IsLimit.lift' hK _ (by rw [Preadditive.sub_comp, s.condition, sub_self])
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => biprod.lift s.fst (k s).1) ?_ ?_ ?_⟩⟩
  · intro s
    simp
  · intro s
    rw [Preadditive.comp_add, ← Category.assoc, biprod.lift_fst, biprod.lift_snd,
      (k s).2, add_sub_cancel]
  · intro s m h₁ h₂
    apply biprod.hom_ext
    · simpa using h₁
    · apply (cancel_mono S.f).mp
      rw [biprod.lift_snd, (k s).2]
      rw [Preadditive.comp_add, ← Category.assoc, h₁] at h₂
      exact eq_sub_of_add_eq (by simpa [add_comm] using h₂)

omit [Preadditive E] [HasFiniteBiproducts E] in
private theorem map_comp_apply (F : Eᵒᵖ ⥤ AddCommGrpCat.{max u v})
    {X Y Z : E} (a : X ⟶ Y) (b : Y ⟶ Z) (s : F.obj (op Z)) :
    F.map (a ≫ b).op s = F.map a.op (F.map b.op s) := by
  rw [op_comp, F.map_comp, ConcreteCategory.comp_apply]

omit [HasFiniteBiproducts E] in
private theorem map_add_apply (F : Eᵒᵖ ⥤ AddCommGrpCat.{max u v}) [F.Additive]
    {X Y : E} (a b : X ⟶ Y) (s : F.obj (op Y)) :
    F.map (a + b).op s = F.map a.op s + F.map b.op s := by
  rw [op_add, F.map_add]
  rfl

private theorem matching_iff (A : ExactStructure E) {S : ShortComplex E}
    (hS : A.IsConflation S) (F : Eᵒᵖ ⥤ AddCommGrpCat.{max u v}) [F.Additive]
    (x : F.obj (op S.X₂)) :
    (∀ {Z : E} (a b : Z ⟶ S.X₂), a ≫ S.g = b ≫ S.g → F.map a.op x = F.map b.op x) ↔
      F.map S.f.op x = 0 := by
  let sq := conflation_isPullback A hS
  constructor
  · intro h
    have hz := h S.f 0 (by simp [S.zero])
    simpa using hz
  · intro h Z a b hab
    let q := sq.lift a b hab
    have h₁ : q ≫ biprod.fst = a := sq.lift_fst a b hab
    have h₂ : q ≫ (biprod.fst + biprod.snd ≫ S.f) = b := sq.lift_snd a b hab
    rw [← h₁, ← h₂, map_comp_apply, map_comp_apply, map_add_apply, map_comp_apply, h]
    simp

theorem isSheaf_iff_leftExact (A : ExactStructure E)
    (F : Eᵒᵖ ⥤ AddCommGrpCat.{max u v}) [F.Additive] :
    Presheaf.IsSheaf (topology A) F ↔ LeftExact A F := by
  rw [isSheaf_iff_singleton]
  constructor
  · intro h S hS
    have hs := h S.g (A.admissibleEpi_g hS)
    refine ⟨Presieve.isSeparatedFor_singleton.mp hs.isSeparatedFor, fun x => ?_⟩
    constructor
    · intro hx
      exact (Presieve.isSheafFor_singleton.mp hs x ((matching_iff A hS F x).mpr hx)).exists
    · rintro ⟨y, rfl⟩
      rw [← map_comp_apply, S.zero]
      simp
  · intro h X Y p hp
    obtain ⟨K, i, w, hS⟩ := hp
    let S := ShortComplex.mk i p w
    obtain ⟨hinj, hex⟩ := h (S := S) hS
    apply Presieve.isSheafFor_singleton.mpr
    intro x hx
    obtain ⟨y, hy⟩ := (hex x).mp ((matching_iff A hS F x).mp hx)
    exact ⟨y, hy, fun z hz => hinj (hz.trans hy.symm)⟩


/-- Restriction along a deflation is injective on sections of any sheaf of abelian groups. -/
theorem injective_of_admissibleEpi (A : ExactStructure E)
    (F : Sheaf (topology A) AddCommGrpCat.{max u v}) {X Y : E} {p : Y ⟶ X}
    (hp : A.AdmissibleEpi p) : Function.Injective (F.obj.map p.op) :=
  Presieve.isSeparatedFor_singleton.mp (((isSheaf_iff_singleton A F.obj).mp F.property p hp)
    |>.isSeparatedFor)

/-- Local surjectivity for this topology is lifting after one admissible epimorphism. -/
theorem isLocallySurjective_iff_local_lifting (A : ExactStructure E)
    {F G : Eᵒᵖ ⥤ AddCommGrpCat.{max u v}} (f : F ⟶ G) :
    Presheaf.IsLocallySurjective (topology A) f ↔
      ∀ (X : E) (s : G.obj (op X)), ∃ (Y : E) (p : Y ⟶ X), A.AdmissibleEpi p ∧
        ∃ t : F.obj (op Y), f.app (op Y) t = G.map p.op s := by
  constructor
  · intro h X s
    exact (mem_topology_iff A (Presheaf.imageSieve f s)).mp (h.imageSieve_mem s)
  · intro h
    constructor
    intro X s
    exact (mem_topology_iff A (Presheaf.imageSieve f s)).mpr (h X s)

/-- Sheafifying an additive presheaf for the deflation topology preserves additivity
in the arrows of the base category. -/
theorem sheafify_additive (A : ExactStructure E)
    (F : Eᵒᵖ ⥤ AddCommGrpCat.{max u v}) [F.Additive] :
    (sheafify (topology A) F).Additive := by
  let H := (presheafToSheaf (topology A) AddCommGrpCat).obj F
  let η : F ⟶ H.obj := toSheafify (topology A) F
  have localRep := (isLocallySurjective_iff_local_lifting A η).mp
    (inferInstanceAs (Presheaf.IsLocallySurjective (topology A) (toSheafify (topology A) F)))
  have hadd {X Y : E} (f g : X ⟶ Y) :
      H.obj.map (f + g).op = H.obj.map f.op + H.obj.map g.op := by
    ext s
    change H.obj.map (f + g).op s = H.obj.map f.op s + H.obj.map g.op s
    obtain ⟨W, p, hp, t, ht⟩ := localRep Y s
    obtain ⟨P, a, r, sq, hr⟩ := A.admissibleEpi_pullback hp f
    obtain ⟨Q, b, q, sq', hq⟩ := A.admissibleEpi_pullback hp (r ≫ g)
    let k := q ≫ a
    let d := q ≫ r
    have hdf : k ≫ p = d ≫ f := by simp [k, d, Category.assoc, sq.w]
    have hdg : b ≫ p = d ≫ g := by simpa [d, Category.assoc] using sq'.w
    have hds : (k + b) ≫ p = d ≫ (f + g) := by
      rw [Preadditive.add_comp, Preadditive.comp_add, hdf, hdg]
    have evalLift (m : Q ⟶ W) (e : X ⟶ Y) (hm : m ≫ p = d ≫ e) :
        H.obj.map d.op (H.obj.map e.op s) = η.app (op Q) (F.map m.op t) := by
      rw [← map_comp_apply, ← hm, map_comp_apply, ← ht]
      exact (congrArg (fun a : F.obj (op W) ⟶ H.obj.obj (op Q) => a t)
        (η.naturality m.op)).symm
    apply injective_of_admissibleEpi A H (A.admissibleEpi_comp hq hr : A.AdmissibleEpi d)
    rw [map_add, evalLift (k + b) (f + g) hds, evalLift k f hdf, evalLift b g hdg,
      map_add_apply, map_add]
  constructor
  intro X Y f g
  exact hadd f.unop g.unop


section AdditiveDiagrams

variable {J : Type*} [Category* J]
variable {D : J ⥤ Eᵒᵖ ⥤ AddCommGrpCat.{max u v}}

omit [HasFiniteBiproducts E] in
private theorem additive_of_presheaf_limit [HasLimitsOfShape J AddCommGrpCat.{max u v}]
    {c : Cone D} (hc : IsLimit c) (hD : ∀ j, (D.obj j).Additive) : c.pt.Additive := by
  constructor
  intro X Y f g
  apply (isLimitOfPreserves ((evaluation _ _).obj Y) hc).hom_ext
  intro j
  change c.pt.map (f + g) ≫ (c.π.app j).app Y =
    (c.pt.map f + c.pt.map g) ≫ (c.π.app j).app Y
  have := hD j
  simp only [Preadditive.add_comp, NatTrans.naturality, Functor.map_add, Preadditive.comp_add]

omit [HasFiniteBiproducts E] in
private theorem additive_of_presheaf_colimit [HasColimitsOfShape J AddCommGrpCat.{max u v}]
    {c : Cocone D} (hc : IsColimit c) (hD : ∀ j, (D.obj j).Additive) : c.pt.Additive := by
  constructor
  intro X Y f g
  apply (isColimitOfPreserves ((evaluation _ _).obj X) hc).hom_ext
  intro j
  let α : D.obj j ⟶ c.pt := c.ι.app j
  change α.app X ≫ c.pt.map (f + g) = α.app X ≫ (c.pt.map f + c.pt.map g)
  have := hD j
  rw [Preadditive.comp_add, ← α.naturality (f + g), ← α.naturality f, ← α.naturality g,
    Functor.map_add, Preadditive.add_comp]

end AdditiveDiagrams

open Specs.SC01Sheaves (additiveSheafProperty)

private theorem additive_of_sheaf_limit (A : ExactStructure E)
    {J : Type*} [Category* J] [HasLimitsOfShape J AddCommGrpCat.{max u v}]
    {D : J ⥤ Sheaf (topology A) AddCommGrpCat.{max u v}} {c : Cone D}
    (hc : IsLimit c) (hD : ∀ j, (D.obj j).obj.Additive) : c.pt.obj.Additive :=
  additive_of_presheaf_limit (isLimitOfPreserves (sheafToPresheaf _ _) hc) hD

private theorem additive_of_sheaf_colimit (A : ExactStructure E)
    {J : Type*} [Category* J] [HasColimitsOfShape J AddCommGrpCat.{max u v}]
    {D : J ⥤ Sheaf (topology A) AddCommGrpCat.{max u v}} {c : Cocone D}
    (hc : IsColimit c) (hD : ∀ j, (D.obj j).obj.Additive) : c.pt.obj.Additive := by
  let U := sheafToPresheaf (topology A) AddCommGrpCat.{max u v}
  let L := presheafToSheaf (topology A) AddCommGrpCat.{max u v}
  let C := colimit.cocone (D ⋙ U)
  have : C.pt.Additive := additive_of_presheaf_colimit (colimit.isColimit _) hD
  let e : (D ⋙ U) ⋙ L ≅ D :=
    Functor.associator D U L ≪≫
      Functor.isoWhiskerLeft D (asIso (sheafificationAdjunction _ _).counit) ≪≫
      Functor.rightUnitor D
  let C' := L.mapCocone C
  have hC' := (IsColimit.precomposeHomEquiv e.symm C').symm
    (isColimitOfPreserves L (colimit.isColimit (D ⋙ U)))
  have : (L.obj C.pt).obj.Additive := sheafify_additive A C.pt
  let e₀ : L.obj C.pt ≅ c.pt := hC'.coconePointUniqueUpToIso hc
  let i : (L.obj C.pt).obj ≅ c.pt.obj := U.mapIso e₀
  exact Functor.additive_of_iso (F := (L.obj C.pt).obj) i

private instance (A : ExactStructure E) : (additiveSheafProperty A).ContainsZero where
  exists_zero := by
    let B := Sheaf (topology A) AddCommGrpCat.{max u v}
    let h : IsZero (0 : B) := isZero_zero B
    exact ⟨0, h, by
      change ((0 : B).obj).Additive
      exact Functor.Additive.of_isZero ((sheafToPresheaf _ _).map_isZero h)⟩

private instance (A : ExactStructure E) : (additiveSheafProperty A).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _J _ :=
    ⟨fun _ ⟨h⟩ => additive_of_sheaf_limit A h.isLimit h.prop_diag_obj⟩

private instance (A : ExactStructure E) : (additiveSheafProperty A).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hF, hG⟩
    exact additive_of_sheaf_limit A hk (by rintro (_ | _) <;> assumption)

private instance (A : ExactStructure E) : (additiveSheafProperty A).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hF, hG⟩
    exact additive_of_sheaf_colimit A hk (by rintro (_ | _) <;> assumption)

/-- The full category of additive sheaves for the exact site is abelian. -/
noncomputable instance (A : ExactStructure E) : Abelian (AdditiveSheaves A) :=
  inferInstanceAs (Abelian (additiveSheafProperty A).FullSubcategory)

theorem abelian_additiveSheaves (A : ExactStructure E) : Nonempty (Abelian (AdditiveSheaves A)) :=
  ⟨inferInstance⟩

/-- Epimorphisms of additive sheaves are the maps with local section lifts. -/
theorem epi_iff_local_lifting (A : ExactStructure E)
    {F G : AdditiveSheaves A} (f : F ⟶ G) :
    Epi f ↔ ∀ (X : E) (s : G.obj.obj.obj (op X)),
      ∃ (Y : E) (p : Y ⟶ X), A.AdmissibleEpi p ∧
        ∃ t : F.obj.obj.obj (op Y), f.hom.hom.app (op Y) t = G.obj.obj.map p.op s := by
  have := (additiveSheafProperty A).preservesEpimorphisms_ι_of_isNormalMonoCategory
  rw [← (additiveSheafProperty A).ι.epi_map_iff_epi]
  exact (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat f.hom).symm.trans
    (isLocallySurjective_iff_local_lifting A f.hom.hom)

end KTheoryFoundations.ExactSite
