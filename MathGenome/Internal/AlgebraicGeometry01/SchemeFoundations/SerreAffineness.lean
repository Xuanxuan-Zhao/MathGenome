import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SerreAffineness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineAcyclicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VanishingIdealAffineNeighborhoods
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option linter.style.haveILetI false

open scoped ZeroObject

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.SerreAffineness
open Specs.SchemeFoundations.VanishingIdealAffineNeighborhoods
open SchemeFoundations.DerivedSchemeSections
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors

universe u

namespace SchemeFoundations.SerreAffineness

open private chart_preservesFiniteLimits kernel_quasicoherent_onSpec
  unit_quasicoherent_onSpec sections_epi_of_kernel_vanishing
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VanishingIdealAffineNeighborhoods

private abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

private theorem unit_quasicoherent (X : Scheme.{u}) :
    (structureModule X).IsQuasicoherent := by
  refine ((QuasiCoherentAffineTest.module_affine_test X _).2).mpr fun V hV => ?_
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).mp
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, V)).ringCatSheaf).prop_of_iso
    (Scheme.Modules.restrictUnitIso hV.fromSpec).symm (unit_quasicoherent_onSpec _)

private theorem kernel_quasicoherent {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) :
    (kernel f).IsQuasicoherent := by
  refine ((QuasiCoherentAffineTest.module_affine_test X _).2).mpr fun V hV => ?_
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).mp
  let J := Scheme.Modules.restrictFunctor hV.fromSpec
  letI : PreservesFiniteLimits J := chart_preservesFiniteLimits hV
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts J
  letI : J.Additive := Functor.additive_of_preservesBinaryBiproducts J
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, V)).ringCatSheaf).prop_of_iso
    (PreservesKernel.iso J f).symm
    (kernel_quasicoherent_onSpec (J.map f)
      ((isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
        (((QuasiCoherentAffineTest.module_affine_test X M).2).mp hM V hV))
      ((isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
        (((QuasiCoherentAffineTest.module_affine_test X N).2).mp hN V hV)))

private theorem cokernel_quasicoherent {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) :
    (cokernel f).IsQuasicoherent := by
  refine ((QuasiCoherentAffineTest.module_affine_test X _).2).mpr fun V hV => ?_
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).mp
  let J := Scheme.Modules.restrictFunctor hV.fromSpec
  letI : PreservesFiniteLimits J := chart_preservesFiniteLimits hV
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts J
  letI : J.Additive := Functor.additive_of_preservesBinaryBiproducts J
  letI : PreservesFiniteColimits J := inferInstanceAs
    (PreservesFiniteColimits (Scheme.Modules.restrictFunctor hV.fromSpec))
  let P := SheafOfModules.isQuasicoherent (Spec Γ(X, V)).ringCatSheaf
  let I := Specs.SchemeFoundations.AffineModuleOperations.inclusion Γ(X, V)
  letI : PreservesFiniteColimits I := (AffineModuleOperations.affine_exact Γ(X, V)).2.2.2.2.2.2.2
  let A : P.FullSubcategory := ⟨J.obj M, (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
    (((QuasiCoherentAffineTest.module_affine_test X M).2).mp hM V hV)⟩
  let B : P.FullSubcategory := ⟨J.obj N, (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
    (((QuasiCoherentAffineTest.module_affine_test X N).2).mp hN V hV)⟩
  let g : A ⟶ B := ObjectProperty.homMk (J.map f)
  exact P.prop_of_iso (PreservesCokernel.iso I g ≪≫ (PreservesCokernel.iso J f).symm)
    (cokernel g).property

private theorem biprod_quasicoherent {X : Scheme.{u}} {M N : X.Modules}
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) : (M ⊞ N).IsQuasicoherent := by
  refine ((QuasiCoherentAffineTest.module_affine_test X _).2).mpr fun V hV => ?_
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).mp
  let J := Scheme.Modules.restrictFunctor hV.fromSpec
  letI : PreservesFiniteLimits J := chart_preservesFiniteLimits hV
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts J
  letI : J.Additive := Functor.additive_of_preservesBinaryBiproducts J
  let P := SheafOfModules.isQuasicoherent (Spec Γ(X, V)).ringCatSheaf
  let I := Specs.SchemeFoundations.AffineModuleOperations.inclusion Γ(X, V)
  letI : PreservesFiniteLimits I := (AffineModuleOperations.affine_exact Γ(X, V)).2.2.2.2.2.2.1
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts I
  let A : P.FullSubcategory := ⟨J.obj M, (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
    (((QuasiCoherentAffineTest.module_affine_test X M).2).mp hM V hV)⟩
  let B : P.FullSubcategory := ⟨J.obj N, (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
    (((QuasiCoherentAffineTest.module_affine_test X N).2).mp hN V hV)⟩
  exact P.prop_of_iso (I.mapBiprod A B ≪≫ (J.mapBiprod M N).symm) (A ⊞ B).property

private theorem zero_quasicoherent (X : Scheme.{u}) :
    (0 : X.Modules).IsQuasicoherent := by
  let O := structureModule X
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((isZero_kernel_of_mono (𝟙 O)).iso (isZero_zero X.Modules))
    (kernel_quasicoherent (𝟙 O) (unit_quasicoherent X) (unit_quasicoherent X))

/-- Adding one coordinate gives a kernel extension by the image of the last
coordinate projection, which is a quasi-coherent ideal of the structure sheaf. -/
private theorem kernel_biprod_desc_cohomology {X : Scheme.{u}}
    {M : X.Modules} (f : M ⟶ structureModule X)
    (g : structureModule X ⟶ structureModule X)
    (hM : M.IsQuasicoherent) (hX : IdealCohomologyVanishes X)
    (hf : IsZero ((cohomology (⊤ : X.Opens) 1).obj (kernel f))) :
    IsZero ((cohomology (⊤ : X.Opens) 1).obj (kernel (biprod.desc f g))) := by
  let r := biprod.desc f g
  let p : kernel r ⟶ structureModule X := kernel.ι r ≫ biprod.snd
  let i : kernel f ⟶ kernel r :=
    kernel.lift r (kernel.ι f ≫ biprod.inl) (by simp [r])
  let q := Abelian.factorThruImage p
  have hq : q ≫ Abelian.image.ι p = p := Abelian.image.fac p
  have hi : i ≫ kernel.ι r = kernel.ι f ≫ biprod.inl := kernel.lift_ι _ _ _
  haveI : Mono i := mono_of_mono_fac hi
  have hip : i ≫ q = 0 := by
    rw [← cancel_mono (Abelian.image.ι p), Category.assoc, hq, zero_comp]
    simp [p, reassoc_of% hi]
  let S := ShortComplex.mk i q hip
  have hker : IsLimit (KernelFork.ofι i hip) := by
    refine KernelFork.IsLimit.ofι' i hip fun z hz => ?_
    have hz' : z ≫ p = 0 := by rw [← hq, ← Category.assoc, hz, zero_comp]
    let t := z ≫ kernel.ι r
    have ht : t ≫ biprod.snd = 0 := by simpa only [t, Category.assoc] using hz'
    have he : t = (t ≫ biprod.fst) ≫ biprod.inl := by
      apply biprod.hom_ext
      · simp
      · simp [ht]
    have ht' : (t ≫ biprod.fst) ≫ f = 0 := calc
      _ = ((t ≫ biprod.fst) ≫ biprod.inl) ≫ r := by simp [r]
      _ = 0 := by rw [← he]; simp [t]
    refine ⟨kernel.lift f (t ≫ biprod.fst) ht', ?_⟩
    apply (cancel_mono (kernel.ι r)).1
    rw [Category.assoc, hi, kernel.lift_ι_assoc]
    exact he.symm
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hker) inferInstance inferInstance
  have hO := unit_quasicoherent X
  have hK := kernel_quasicoherent r (biprod_quasicoherent hM hO) hO
  have hI : (Abelian.image p).IsQuasicoherent :=
    kernel_quasicoherent (cokernel.π p) hO (cokernel_quasicoherent p hK hO)
  have hmono : Mono (kernel.ι (cokernel.π p)) := inferInstance
  have hzero := hX (Abelian.image p) (Abelian.image.ι p) hmono hI
  obtain ⟨_, h⟩ := cohomologyLongExact.1 (⊤ : X.Opens)
  exact (h.exact₂ hS 1).exact.isZero_of_both_isZero hf hzero

private def multiplyOn {X : Scheme.{u}} (U : X.Opens) (r : Γ(X, U)) :
    ModuleCat.of Γ(X, U) Γ(X, U) ⟶ ModuleCat.of Γ(X, U) Γ(X, U) :=
  ModuleCat.ofHom
    { toFun := fun a => r * a
      map_add' := mul_add r
      map_smul' := fun c a => by
        change r * (c * a) = c * (r * a)
        ac_rfl }

set_option backward.isDefEq.respectTransparency false in
private def multiply {X : Scheme.{u}} (f : Γ(X, ⊤)) :
    structureModule X ⟶ structureModule X where
  val :=
    { app := fun U => multiplyOn U.unop (X.presheaf.map
        (homOfLE (le_top : U.unop ≤ ⊤)).op f)
      naturality := fun {U V} j => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        let b : Γ(X, U.unop) := a
        change X.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op f *
            X.presheaf.map j b =
          X.presheaf.map j (X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op f * b)
        have h : (homOfLE (le_top : U.unop ≤ ⊤)).op ≫ j =
            (homOfLE (le_top : V.unop ≤ ⊤)).op := Subsingleton.elim _ _
        rw [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp, h] }

private theorem multiply_app {X : Scheme.{u}} (f : Γ(X, ⊤)) (U : X.Opens) (a : Γ(X, U)) :
    (multiply f).val.app (op U) a =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f * a := rfl

private theorem multiply_top {X : Scheme.{u}} (f a : Γ(X, ⊤)) :
    (sections (⊤ : X.Opens)).map (multiply f) a = f * a := by
  change (multiply f).val.app (op (⊤ : X.Opens)) a = f * a
  rw [multiply_app]
  have he : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ := Subsingleton.elim _ _
  have hr : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op f = f := by
    have hi : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op =
        𝟙 Γ(X, ⊤) := (congrArg X.presheaf.map he).trans (X.presheaf.map_id _)
    exact congrArg (fun k : Γ(X, ⊤) ⟶ Γ(X, ⊤) => k f) hi
  exact congrArg (· * a) hr

/-- The finite direct sum of copies of the structure module, built by adjoining
one summand at a time. -/
private def rowDomain (X : Scheme.{u}) : ℕ → X.Modules
  | 0 => 0
  | n + 1 => rowDomain X n ⊞ structureModule X

private def row {X : Scheme.{u}} :
    ∀ {n : ℕ}, (Fin n → Γ(X, ⊤)) → (rowDomain X n ⟶ structureModule X)
  | 0, _ => 0
  | n + 1, f => biprod.desc (row (f ∘ Fin.castSucc)) (multiply (f (Fin.last n)))

private theorem rowDomain_quasicoherent (X : Scheme.{u}) (n : ℕ) :
    (rowDomain X n).IsQuasicoherent := by
  induction n with
  | zero => exact zero_quasicoherent X
  | succ n ih => exact biprod_quasicoherent ih (unit_quasicoherent X)

private theorem rowKernel_cohomology {X : Scheme.{u}} (hX : IdealCohomologyVanishes X)
    {n : ℕ} (f : Fin n → Γ(X, ⊤)) :
    IsZero ((cohomology (⊤ : X.Opens) 1).obj (kernel (row f))) := by
  induction n with
  | zero =>
    change IsZero ((cohomology (⊤ : X.Opens) 1).obj
      (kernel (0 : (0 : X.Modules) ⟶ structureModule X)))
    obtain ⟨_, h⟩ := cohomologyLongExact.1 (⊤ : X.Opens)
    letI : (cohomology (⊤ : X.Opens) 1).Additive := h.additive 1
    exact (cohomology (⊤ : X.Opens) 1).map_isZero
      ((isZero_zero X.Modules).of_iso kernelZeroIsoSource)
  | succ n ih =>
    exact kernel_biprod_desc_cohomology _ _ (rowDomain_quasicoherent X n) hX
      (ih (f ∘ Fin.castSucc))

private theorem multiply_factors_row {X : Scheme.{u}} {n : ℕ} (f : Fin n → Γ(X, ⊤))
    (i : Fin n) : ∃ j : structureModule X ⟶ rowDomain X n, j ≫ row f = multiply (f i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact ⟨biprod.inr, biprod.inr_desc _ _⟩
    · obtain ⟨j, hj⟩ := ih (f ∘ Fin.castSucc) k
      refine ⟨j ≫ biprod.inl, ?_⟩
      change (j ≫ (biprod.inl : rowDomain X n ⟶ rowDomain X n ⊞ structureModule X)) ≫
        biprod.desc (row (f ∘ Fin.castSucc)) (multiply (f (Fin.last n))) = _
      rw [Category.assoc, biprod.inl_desc]
      exact hj

/-- On the part of an open where a coefficient is a unit, its summand provides
a local lift along the row. -/
private theorem row_epi {X : Scheme.{u}} {n : ℕ} (f : Fin n → Γ(X, ⊤))
    (hcover : (⨆ i, X.basicOpen (f i)) = ⊤) : Epi (row f) := by
  let F : X.Modules ⥤ TopCat.Sheaf Ab X := SheafOfModules.toSheaf X.ringCatSheaf
  haveI : F.Faithful := ⟨fun h => (Scheme.Modules.toPresheaf X).map_injective
    (congrArg (fun k => k.hom) h)⟩
  suffices hf : Epi (F.map (row f)) from F.epi_of_epi_map hf
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U s x hx
  have hx' : x ∈ ⨆ i, X.basicOpen (f i) := hcover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hx'
  obtain ⟨j, hj⟩ := multiply_factors_row f i
  let V := U ⊓ X.basicOpen (f i)
  let aV : V ≤ X.basicOpen (f i) := inf_le_right
  let r : Γ(X, V) := X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (f i)
  have hr : IsUnit r := by
    have h := (X.toRingedSpace.isUnit_res_basicOpen (f i)).map
      (X.presheaf.map (homOfLE aV).op).hom
    change IsUnit (X.presheaf.map (homOfLE aV).op
      (X.presheaf.map (homOfLE (X.basicOpen_le (f i))).op (f i))) at h
    rwa [← CommRingCat.comp_apply, ← Functor.map_comp] at h
  obtain ⟨u, hu⟩ := hr
  let sV : Γ(X, V) := X.presheaf.map (homOfLE (inf_le_left : V ≤ U)).op s
  let a : Γ(X, V) := ↑u⁻¹ * sV
  refine ⟨V, inf_le_left, ⟨j.val.app (op V) a, ?_⟩, ⟨hx, hxi⟩⟩
  change ((j ≫ row f).val.app (op V)) a = sV
  rw [hj, multiply_app]
  change r * a = sV
  rw [← hu]
  simp [a, ← mul_assoc]

private theorem row_sections_in_span {X : Scheme.{u}} {n : ℕ} (f : Fin n → Γ(X, ⊤))
    (a : (sections (⊤ : X.Opens)).obj (rowDomain X n)) :
    (sections (⊤ : X.Opens)).map (row f) a ∈ Ideal.span (Set.range f) := by
  induction n with
  | zero =>
    change (sections (⊤ : X.Opens)).map
      (0 : (0 : X.Modules) ⟶ structureModule X) a ∈ Ideal.span (Set.range f)
    rw [Functor.map_zero]
    change (0 : Γ(X, ⊤)) ∈ Ideal.span (Set.range f)
    exact (Ideal.span (Set.range f)).zero_mem
  | succ n ih =>
    let G := sections (⊤ : X.Opens)
    change G.map (biprod.desc (row (f ∘ Fin.castSucc)) (multiply (f (Fin.last n)))) a ∈
      Ideal.span (Set.range f)
    rw [biprod.desc_eq, Functor.map_add, Functor.map_comp, Functor.map_comp]
    change (G.map (row (f ∘ Fin.castSucc)) (G.map biprod.fst a) : Γ(X, ⊤)) +
      (G.map (multiply (f (Fin.last n))) (G.map biprod.snd a) : Γ(X, ⊤)) ∈
        Ideal.span (Set.range f)
    have hsub : Set.range (f ∘ Fin.castSucc) ⊆ Set.range f := by
      rintro _ ⟨k, rfl⟩
      exact ⟨Fin.castSucc k, rfl⟩
    have ha := Ideal.span_mono hsub (ih _ (G.map biprod.fst a))
    let b : Γ(X, ⊤) := G.map biprod.snd a
    have hb : f (Fin.last n) * b ∈ Ideal.span (Set.range f) :=
      (Ideal.span _).mul_mem_right b (Ideal.subset_span ⟨Fin.last n, rfl⟩)
    have he := multiply_top (f (Fin.last n)) b
    have hb' : (G.map (multiply (f (Fin.last n))) b : Γ(X, ⊤)) ∈ Ideal.span (Set.range f) :=
      he.symm ▸ hb
    exact (Ideal.span (Set.range f)).add_mem ha hb'

private theorem span_eq_top_of_principal_cover {X : Scheme.{u}}
    (hX : IdealCohomologyVanishes X) {n : ℕ} (f : Fin n → Γ(X, ⊤))
    (hf : (⨆ i, X.basicOpen (f i)) = ⊤) : Ideal.span (Set.range f) = ⊤ := by
  letI := row_epi f hf
  have h := sections_epi_of_kernel_vanishing (row f) (rowKernel_cohomology hX f)
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective _).mp h (1 : Γ(X, ⊤))
  exact (Ideal.eq_top_iff_one _).2 (ha ▸ row_sections_in_span f a)

/-- Mathlib identifies the canonical map to the spectrum of global sections
as an isomorphism using the affine principal opens of a spanning family. -/
private theorem isAffine_of_unit_ideal_cover {X : Scheme.{u}} {n : ℕ}
    (f : Fin n → Γ(X, ⊤)) (hspan : Ideal.span (Set.range f) = ⊤)
    (haff : ∀ i, IsAffineOpen (X.basicOpen (f i))) : IsAffine X :=
  isAffine_of_isAffineOpen_basicOpen (Set.range f) hspan (by
    rintro _ ⟨i, rfl⟩
    exact haff i)

private theorem isAffine_of_ideal_cohomology_vanishes (X : Scheme.{u}) [CompactSpace X]
    (hX : IdealCohomologyVanishes X) : IsAffine X := by
  obtain ⟨n, f, haff, hf⟩ := VanishingIdealAffineNeighborhoods.finite_principal_affine_cover X hX
  exact isAffine_of_unit_ideal_cover f (span_eq_top_of_principal_cover hX f hf) haff

/-- On a quasi-compact scheme, affineness, higher acyclicity of quasi-coherent
modules, and degree-one acyclicity of quasi-coherent ideals are equivalent. -/
theorem serreAffineness : serreAffinenessType.{u} := by
  intro X _
  let Vanishes := ∀ (F : X.Modules) [F.IsQuasicoherent] (q : ℕ), 0 < q →
    IsZero ((cohomology (⊤ : X.Opens) q).obj F)
  change (IsAffine X ↔ Vanishes) ∧ (Vanishes ↔ IdealCohomologyVanishes X)
  have h₁ : IsAffine X → Vanishes := fun h => @AffineAcyclicity.affineAcyclicity X h
  have h₂ : Vanishes → IdealCohomologyVanishes X := by
    intro h I _ _ hI
    exact @h I hI 1 Nat.zero_lt_one
  have h₃ := isAffine_of_ideal_cohomology_vanishes X
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩

end SchemeFoundations.SerreAffineness
