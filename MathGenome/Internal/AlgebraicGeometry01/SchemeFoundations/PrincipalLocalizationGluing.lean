import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PrincipalLocalizationGluing
import Mathlib.AlgebraicGeometry.StructureSheaf

open PrimeSpectrum TopologicalSpace CategoryTheory Opposite
open AlgebraicGeometry

namespace SchemeFoundations.PrincipalLocalizationGluing

universe u v w

variable {A : Type u} [CommRing A]
variable (M : Type v) [AddCommGroup M] [Module A M]

@[simp]
theorem ringRes_algebraMap {f g : A} (h : basicOpen g ≤ basicOpen f) (a : A) :
    ringRes h (algebraMap A (Localization.Away f) a) =
      algebraMap A (Localization.Away g) a :=
  (ringRes h).commutes a

@[simp]
theorem moduleRes_mkLinearMap {f g : A} (h : basicOpen g ≤ basicOpen f) (m : M) :
    moduleRes M h (LocalizedModule.mkLinearMap (.powers f) M m) =
      LocalizedModule.mkLinearMap (.powers g) M m :=
  IsLocalizedModule.lift_apply ..

theorem ring_restrictions :
    Specs.SchemeFoundations.PrincipalLocalizationGluing.ring_restrictions := by
  intro A _
  refine ⟨ringRes_algebraMap, ?_, ?_⟩
  · intro f
    apply IsLocalization.algHom_ext (.powers f)
    apply AlgHom.ext
    intro a
    exact (AlgHom.commutes _ a).trans (AlgHom.commutes _ a).symm
  · intro f g k h l
    apply IsLocalization.algHom_ext (.powers f)
    apply AlgHom.ext
    intro a
    exact (AlgHom.commutes _ a).trans (AlgHom.commutes _ a).symm

theorem module_restrictions :
    Specs.SchemeFoundations.PrincipalLocalizationGluing.module_restrictions.{u,v} := by
  intro A _ M _ _
  refine ⟨moduleRes_mkLinearMap M, ?_, ?_⟩
  · intro f
    apply IsLocalizedModule.ext (.powers f) (LocalizedModule.mkLinearMap (.powers f) M)
      (moduleRes_units M le_rfl)
    apply LinearMap.ext
    intro m
    simp only [LinearMap.comp_apply, moduleRes_mkLinearMap, LinearMap.id_apply]
  · intro f g k h l
    apply IsLocalizedModule.ext (.powers f) (LocalizedModule.mkLinearMap (.powers f) M)
      (moduleRes_units M (l.trans h))
    apply LinearMap.ext
    intro m
    simp only [LinearMap.comp_apply, moduleRes_mkLinearMap]

theorem ring_generator_independence :
    Specs.SchemeFoundations.PrincipalLocalizationGluing.ring_generator_independence := by
  intro A _ f g h
  let a := ringRes h.ge
  let b := ringRes h.le
  have hba : b.comp a = AlgHom.id A _ :=
    (ring_restrictions (A := A)).2.2 h.ge h.le |>.trans
      ((ring_restrictions (A := A)).2.1 f)
  have hab : a.comp b = AlgHom.id A _ :=
    (ring_restrictions (A := A)).2.2 h.le h.ge |>.trans
      ((ring_restrictions (A := A)).2.1 g)
  exact ⟨AlgEquiv.ofAlgHom a b hab hba, rfl, rfl⟩

theorem module_generator_independence :
    Specs.SchemeFoundations.PrincipalLocalizationGluing.module_generator_independence.{u,v} := by
  intro A _ M _ _ f g h
  let a := moduleRes M h.ge
  let b := moduleRes M h.le
  have hba : b.comp a = LinearMap.id :=
    (module_restrictions M).2.2 h.ge h.le |>.trans ((module_restrictions M).2.1 f)
  have hab : a.comp b = LinearMap.id :=
    (module_restrictions M).2.2 h.le h.ge |>.trans ((module_restrictions M).2.1 g)
  exact ⟨LinearEquiv.ofLinearMap a b hab hba, rfl, rfl⟩

/-- Transport the sheaf axiom through identifications that commute with restriction. -/
private theorem gluing_of_sheaf {X : TopCat.{u}} (F : X.Sheaf (Type u)) {B : Type*}
    (U : B → Opens X) (N : B → Type*) (e : ∀ b, N b ≃ F.obj.obj (op (U b)))
    (res : ∀ {b c}, U c ≤ U b → N b → N c)
    (comm : ∀ {b c} (h : U c ≤ U b) x,
      e c (res h x) = F.obj.map (homOfLE h).op (e b x))
    {b : B} {ι : Type w} (g : ι → B) (leU : ∀ i, U (g i) ≤ U b)
    (cover : U b ≤ ⨆ i, U (g i))
    (s : ∀ i, N (g i))
    (compatible : ∀ i j, ∃ (c : B) (hc : U c = U (g i) ⊓ U (g j)),
      res (hc.le.trans inf_le_left) (s i) = res (hc.le.trans inf_le_right) (s j)) :
    ∃! t : N b, ∀ i, res (leU i) t = s i := by
  have hc : TopCat.Presheaf.IsCompatible F.obj (U ∘ g) (fun i => e (g i) (s i)) := by
    intro i j
    obtain ⟨c, h, hij⟩ := compatible i j
    apply_fun e c at hij
    rw [comm, comm] at hij
    have hinj : Function.Injective (F.obj.map (eqToHom h).op) :=
      (ConcreteCategory.isIso_iff_bijective _).mp inferInstance |>.injective
    apply hinj
    simp only [← ConcreteCategory.comp_apply, ← F.obj.map_comp]
    have hl : (((U (g i)).infLELeft (U (g j))).op ≫ (eqToHom h).op) =
        (homOfLE (h.le.trans inf_le_left)).op := Subsingleton.elim _ _
    have hr : (((U (g i)).infLERight (U (g j))).op ≫ (eqToHom h).op) =
        (homOfLE (h.le.trans inf_le_right)).op := Subsingleton.elim _ _
    change F.obj.map (((U (g i)).infLELeft (U (g j))).op ≫ (eqToHom h).op)
        (e (g i) (s i)) =
      F.obj.map (((U (g i)).infLERight (U (g j))).op ≫ (eqToHom h).op) (e (g j) (s j))
    rw [hl, hr]
    exact hij
  obtain ⟨t, ht, uniq⟩ := F.existsUnique_gluing' (U ∘ g) (U b)
    (fun i => homOfLE (leU i)) cover (fun i => e (g i) (s i)) hc
  refine ⟨(e b).symm t, ?_, ?_⟩
  · intro i
    apply (e (g i)).injective
    rw [comm, Equiv.apply_symm_apply]
    exact ht i
  · intro t' ht'
    apply (e b).injective
    rw [Equiv.apply_symm_apply]
    apply uniq
    intro i
    rw [← comm, ht' i]


section ModuleComparison

-- Mathlib's sheaf of local fractions uses one universe for the ring and module.
-- Lift both to their common universe and pull the principal opens back along the ring isomorphism.
private abbrev liftedOpen (f : A) : Opens (PrimeSpectrum (ULift.{v} A)) :=
  basicOpen (algebraMap A (ULift.{v} A) f)

private abbrev sections (U : Opens (PrimeSpectrum (ULift.{v} A))) :=
  (structureSheafInType (ULift.{v} A) (ULift.{u} M)).obj.obj (op U)

local instance (U : (Opens (PrimeSpectrum.Top (ULift.{v} A)))ᵒᵖ) :
    Module A ((structureSheafInType (ULift.{v} A) (ULift.{u} M)).obj.obj U) :=
  Module.compHom _ (algebraMap A (ULift.{v} A))

local instance sectionsTower (U : (Opens (PrimeSpectrum.Top (ULift.{v} A)))ᵒᵖ) :
    IsScalarTower A (ULift.{v} A)
      ((structureSheafInType (ULift.{v} A) (ULift.{u} M)).obj.obj U) :=
  IsScalarTower.of_compHom A (ULift.{v} A) _

local instance liftedModuleTower : IsScalarTower A (ULift.{v} A) (ULift.{u} M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

private noncomputable def restrictLiftedToOpen (U : Opens (PrimeSpectrum (ULift.{v} A))) :
    ULift.{u} M →ₗ[A] sections M U := by
  letI := sectionsTower M (op U)
  letI := liftedModuleTower (A := A) M
  have h : LinearMap.CompatibleSMul (ULift.{u} M) (sections M U) A (ULift.{v} A) :=
    LinearMap.IsScalarTower.compatibleSMul
  exact @LinearMap.restrictScalars A (ULift.{v} A) (ULift.{u} M) (sections M U)
    _ _ _ _ _ _ _ _ h (StructureSheaf.toOpenₗ (ULift.{v} A) (ULift.{u} M) U)

private noncomputable def toLiftedOpen (U : Opens (PrimeSpectrum (ULift.{v} A))) :
    M →ₗ[A] sections M U :=
  (restrictLiftedToOpen M U).comp (ULift.moduleEquiv : (ULift.{u} M) ≃ₗ[A] M).symm.toLinearMap

private instance liftedLocalization (f : A) :
    IsLocalizedModule.Away f (toLiftedOpen M (liftedOpen f)) := by
  let U : Opens (PrimeSpectrum (ULift.{v} A)) := liftedOpen f
  let l := StructureSheaf.toOpenₗ (ULift.{v} A) (ULift.{u} M) U
  have hl : IsLocalizedModule.Away (algebraMap A (ULift.{v} A) f) l :=
    StructureSheaf.instAwayObjOppositeOpensCarrierTopObjFunctorTypeIsSheafGrothendieckTopologyStructureSheafInTypeOpBasicOpenToOpenₗ
      (algebraMap A (ULift.{v} A) f)
  have h : IsLocalizedModule.Away f (restrictLiftedToOpen M U) :=
    @IsLocalizedModule.restrictScalars_powers A _ (ULift.{u} M) _ (ULift.{v} A) _ _
      _ _ (sections M U) _ _ _ (liftedModuleTower M) (sectionsTower M (op U)) f l hl
  exact IsLocalizedModule.of_linearEquiv_right (.powers f) (restrictLiftedToOpen M U) _

private noncomputable def moduleComparison (f : A) :
    LocalizedModule.Away f M ≃ₗ[A] sections M (liftedOpen f) :=
  IsLocalizedModule.iso (.powers f) (toLiftedOpen M (liftedOpen f))

private abbrev liftedComap :
    FrameHom (Opens (PrimeSpectrum A)) (Opens (PrimeSpectrum (ULift.{v} A))) :=
  Opens.comap ⟨PrimeSpectrum.comap (algebraMap A (ULift.{v} A)), continuous_comap _⟩

private theorem liftedOpen_le {f g : A} (h : basicOpen g ≤ basicOpen f) :
    liftedOpen.{u,v} g ≤ liftedOpen f :=
  OrderHomClass.monotone (liftedComap.{u,v} (A := A)) h

private theorem le_of_liftedOpen_le {f g : A} (h : liftedOpen.{u,v} g ≤ liftedOpen f) :
    basicOpen g ≤ basicOpen f := by
  have hs : Function.Surjective (PrimeSpectrum.comap (algebraMap A (ULift.{v} A))) :=
    (homeomorphOfRingEquiv (ULift.ringEquiv : ULift.{v} A ≃+* A)).surjective
  intro p hp
  obtain ⟨q, rfl⟩ := hs p
  exact h hp

private theorem moduleComparison_res {f g : A} (h : basicOpen g ≤ basicOpen f)
    (x : LocalizedModule.Away f M) :
    moduleComparison M g (moduleRes M h x) =
      (structureSheafInType (ULift.{v} A) (ULift.{u} M)).obj.map
        (homOfLE (liftedOpen_le h)).op (moduleComparison M f x) := by
  let r : sections M (liftedOpen f) →ₗ[A] sections M (liftedOpen g) :=
    { toFun := (structureSheafInType (ULift.{v} A) (ULift.{u} M)).obj.map
        (homOfLE (liftedOpen_le.{u,v} h)).op
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e := moduleComparison M f
  let d := moduleComparison M g
  have he : moduleRes M h = d.symm.toLinearMap.comp (r.comp e.toLinearMap) := by
    apply IsLocalizedModule.ext (.powers f) (LocalizedModule.mkLinearMap (.powers f) M)
      (moduleRes_units M h)
    apply LinearMap.ext
    intro m
    simp only [LinearMap.comp_apply, moduleRes_mkLinearMap, LinearEquiv.coe_coe]
    apply d.injective
    rw [LinearEquiv.apply_symm_apply]
    change (IsLocalizedModule.iso (.powers g) (toLiftedOpen M (liftedOpen g)))
        (LocalizedModule.mk m 1) =
      r ((IsLocalizedModule.iso (.powers f) (toLiftedOpen M (liftedOpen f)))
        (LocalizedModule.mk m 1))
    simp only [IsLocalizedModule.iso_mk_one]
    apply Subtype.ext
    funext p
    rfl
  rw [he]
  exact d.apply_symm_apply (r (e x))

theorem module_gluing :
    Specs.SchemeFoundations.PrincipalLocalizationGluing.module_gluing.{u,v,w} := by
  intro A _ M _ _ f ι g leU cover s compatible
  have hcover : liftedOpen.{u,v} f ≤ ⨆ i, liftedOpen (g i) := by
    let c := liftedComap.{u,v} (A := A)
    change c (basicOpen f) ≤ ⨆ i, c (basicOpen (g i))
    rw [← map_iSup]
    exact OrderHomClass.monotone c cover
  have comm {a b : A} (h : liftedOpen.{u,v} b ≤ liftedOpen a) (x : LocalizedModule.Away a M) :=
    moduleComparison_res M (le_of_liftedOpen_le h) x
  refine gluing_of_sheaf (structureSheafInType (ULift.{v} A) (ULift.{u} M)) liftedOpen
    (fun a => LocalizedModule.Away a M) (fun a => (moduleComparison M a).toEquiv)
    (fun h => moduleRes M (le_of_liftedOpen_le h)) comm g
    (fun i => liftedOpen_le (leU i)) hcover s ?_
  intro i j
  refine ⟨g i * g j, ?_, compatible i j⟩
  change basicOpen (algebraMap A (ULift.{v} A) (g i * g j)) = _
  rw [map_mul, basicOpen_mul]

end ModuleComparison

private noncomputable def ringComparison (f : A) :
    LocalizedModule.Away f A ≃ₗ[A] Localization.Away f :=
  IsLocalizedModule.iso (.powers f) (Algebra.linearMap A (Localization.Away f))

private theorem ringComparison_res {f g : A} (h : basicOpen g ≤ basicOpen f)
    (x : LocalizedModule.Away f A) :
    ringComparison g (moduleRes A h x) = ringRes h (ringComparison f x) := by
  let e := ringComparison f
  let d := ringComparison g
  let r := (ringRes h).toLinearMap
  have he : moduleRes A h = d.symm.toLinearMap.comp (r.comp e.toLinearMap) := by
    apply IsLocalizedModule.ext (.powers f) (LocalizedModule.mkLinearMap (.powers f) A)
      (moduleRes_units A h)
    apply LinearMap.ext
    intro a
    simp only [LinearMap.comp_apply, moduleRes_mkLinearMap, LinearEquiv.coe_coe]
    apply d.injective
    rw [LinearEquiv.apply_symm_apply]
    change (IsLocalizedModule.iso (.powers g) (Algebra.linearMap A (Localization.Away g)))
        (LocalizedModule.mk a 1) =
      r ((IsLocalizedModule.iso (.powers f) (Algebra.linearMap A (Localization.Away f)))
        (LocalizedModule.mk a 1))
    simp only [IsLocalizedModule.iso_mk_one]
    exact (ringRes_algebraMap h a).symm
  rw [he]
  exact d.apply_symm_apply (r (e x))

theorem ring_gluing :
    Specs.SchemeFoundations.PrincipalLocalizationGluing.ring_gluing.{u,w} := by
  intro A _ f ι g leU cover s compatible
  let t := fun i => (ringComparison (g i)).symm (s i)
  have ht (i : ι) : ringComparison (g i) (t i) = s i :=
    (ringComparison (g i)).apply_symm_apply (s i)
  have hc (i j : ι) :
      moduleRes A (basicOpen_mul_le_left (g i) (g j)) (t i) =
        moduleRes A (basicOpen_mul_le_right (g i) (g j)) (t j) := by
    apply (ringComparison (g i * g j)).injective
    simpa only [ringComparison_res, ht] using (compatible i j)
  obtain ⟨m, hm, unique⟩ := module_gluing A f g leU cover t hc
  refine ⟨ringComparison f m, ?_, ?_⟩
  · intro i
    rw [← ringComparison_res, hm i, ht i]
  · intro a ha
    have ha' (i : ι) : moduleRes A (leU i) ((ringComparison f).symm a) = t i := by
      apply (ringComparison (g i)).injective
      rw [ringComparison_res, LinearEquiv.apply_symm_apply, ha i, ht i]
    rw [← unique _ ha', LinearEquiv.apply_symm_apply]

theorem finite_module_equalizer :
    Specs.SchemeFoundations.PrincipalLocalizationGluing.finite_module_equalizer.{u,v,w} := by
  intro A _ M _ _ ι _ f cover
  dsimp only
  constructor
  · intro m i j
    simp only [moduleRes_mkLinearMap]
  · intro s compatible
    let l := LocalizedModule.mkLinearMap (.powers (1 : A)) M
    have hl : Function.Bijective l := by
      constructor
      · intro x y h
        obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
          IsLocalizedModule.exists_of_eq (S := .powers (1 : A)) (f := l) h
        simpa [Submonoid.smul_def] using hn
      · intro x
        obtain ⟨⟨m, ⟨_, n, rfl⟩⟩, hm⟩ := IsLocalizedModule.surj (.powers (1 : A)) l x
        exact ⟨m, by simpa [Submonoid.smul_def] using hm.symm⟩
    have leU (i : ι) : basicOpen (f i) ≤ basicOpen 1 := by simp
    have hcover : basicOpen (1 : A) ≤ ⨆ i, basicOpen (f i) := by simp [cover]
    obtain ⟨t, ht, unique⟩ := module_gluing M 1 f leU hcover s compatible
    obtain ⟨m, hm⟩ := hl.surjective t
    refine ⟨m, funext fun i => ?_, ?_⟩
    · simpa only [← hm, l, moduleRes_mkLinearMap] using ht i
    · intro m' hm'
      apply hl.injective
      rw [hm]
      apply unique
      intro i
      change moduleRes M (leU i) (LocalizedModule.mkLinearMap (.powers 1) M m') = s i
      rw [moduleRes_mkLinearMap]
      exact congrFun hm' i

end SchemeFoundations.PrincipalLocalizationGluing
