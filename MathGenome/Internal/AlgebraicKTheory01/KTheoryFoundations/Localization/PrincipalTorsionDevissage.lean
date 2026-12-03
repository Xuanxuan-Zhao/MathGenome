import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.PrincipalTorsionDevissage
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.FiniteTorsionModules
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SmallModuleModels
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Devissage.QuillenDevissage
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-! The principal torsion term in the localization sequence. -/

open CategoryTheory CategoryTheory.Limits Opposite
open KTheoryFoundations.Devissage
open scoped Topology ZeroObject

namespace KTheoryFoundations.PrincipalTorsion

noncomputable section

universe u v

open Specs.D05Principal

variable {R : Type u} [CommRing R]

private theorem quotientMap_surjective (s : R) : Function.Surjective (quotientMap s) := by
  intro x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span ({s} : Set R)) x.unop
  exact ⟨MulOpposite.op r, congrArg MulOpposite.op hr⟩

private theorem quotientMap_generator (s : R) : quotientMap s (MulOpposite.op s) = 0 := by
  change MulOpposite.op (Ideal.Quotient.mk (Ideal.span ({s} : Set R)) s) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton s))]
  rfl

private def restrictionFullyFaithful (s : R) : (ambientRestriction.{u, v} s).FullyFaithful where
  preimage {X Y} f := ModuleCat.ofHom
    { toFun := f
      map_add' := f.hom.map_add
      map_smul' := by
        intro r x
        obtain ⟨a, rfl⟩ := quotientMap_surjective s r
        exact f.hom.map_smul a x }
  map_preimage f := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  preimage_map f := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

instance (s : R) : (ambientRestriction.{u, v} s).Full := (restrictionFullyFaithful s).full

private theorem restriction_killed (s : R) (N : ModuleCat.{v} (QuotientRing s)ᵐᵒᵖ)
    (x : (ambientRestriction s).obj N) : MulOpposite.op s • x = 0 := by
  rw [ModuleCat.restrictScalars.smul_def, quotientMap_generator]
  exact zero_smul ((QuotientRing s)ᵐᵒᵖ) (show N from x)

private theorem killed_of_iso (s : R) {X Y : ModuleCat.{v} Rᵐᵒᵖ} (e : X ≅ Y)
    (h : ∀ x : X, MulOpposite.op s • x = 0) (y : Y) : MulOpposite.op s • y = 0 := by
  have hy := ConcreteCategory.congr_hom e.inv_hom_id y
  change e.hom (e.inv y) = y at hy
  rw [← hy, ← e.hom.hom.map_smul, h, map_zero]

private theorem finite_restriction (s : R)
    (N : Specs.C02Modules.finiteModuleCategoryValue.{u, v} (QuotientRing s)) :
    Module.Finite Rᵐᵒᵖ ((ambientRestriction s).obj N.obj) := by
  let : RingHomSurjective (quotientMap s) := ⟨quotientMap_surjective s⟩
  let f : (ambientRestriction s).obj N.obj →ₛₗ[quotientMap s] N.obj :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (f.finite_iff_of_bijective Function.bijective_id).2 N.property

private theorem exists_quotient_module (s : R) (M : FiniteModuleCategory.{u, v} R)
    (hM : ∀ x : M.obj, MulOpposite.op s • x = 0) :
    ∃ N : FiniteModuleCategory.{u, v} (QuotientRing s),
      Nonempty ((ambientRestriction s).obj N.obj ≅ M.obj) := by
  let L := (ModuleCat.restrictScalars (RingEquiv.toOpposite R).toRingHom).obj M.obj
  have ht : Module.IsTorsionBy R L s := hM
  let : Module (QuotientRing s) L := ht.module
  let : Module (QuotientRing s)ᵐᵒᵖ L :=
    Module.compHom L (RingEquiv.toOpposite (QuotientRing s)).symm.toRingHom
  let N : ModuleCat.{v} (QuotientRing s)ᵐᵒᵖ := ModuleCat.of _ L
  have hs (r : Rᵐᵒᵖ) (x : M.obj) : (quotientMap s r) • (show N from x) = r • x := by
    rfl
  let f : M.obj →ₛₗ[quotientMap s] N :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (hs r x).symm }
  let : Module.Finite Rᵐᵒᵖ M.obj := M.property
  let e : (ambientRestriction s).obj N ≃ₗ[Rᵐᵒᵖ] M.obj :=
    { toEquiv := Equiv.refl _
      map_add' := fun _ _ => rfl
      map_smul' := hs }
  exact ⟨⟨N, Module.Finite.of_surjective f Function.surjective_id⟩, ⟨e.toModuleIso⟩⟩

theorem restrictionIdentifies : RestrictionIdentifies.{u, v} := by
  intro R _ s
  refine ⟨⟨restrictionFullyFaithful s⟩, fun M => ⟨?_, exists_quotient_module s M⟩⟩
  rintro ⟨N, ⟨e⟩⟩
  exact killed_of_iso s e (restriction_killed s N.obj)

theorem uniformPower : UniformPower.{u, v} := by
  classical
  intro R _ s M
  have ht (x : M.obj.obj) : ∃ n : ℕ, (MulOpposite.op s ^ n) • x = 0 := by
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := M.property x
    exact ⟨n, by simpa only [MulOpposite.op_pow] using hn⟩
  obtain ⟨g, hg⟩ := M.obj.property.fg_top
  choose n hn using ht
  let a := g.sup n
  refine ⟨a, fun m => ?_⟩
  rw [MulOpposite.op_pow]
  let d : M.obj.obj →ₗ[Rᵐᵒᵖ] M.obj.obj :=
    Module.toModuleEnd Rᵐᵒᵖ M.obj.obj (MulOpposite.op s ^ a)
  have hk : (⊤ : Submodule Rᵐᵒᵖ M.obj.obj) ≤ d.ker := by
    rw [← hg, Submodule.span_le]
    intro x hx
    change x ∈ g at hx
    change (MulOpposite.op s ^ a) • x = 0
    have hna : n x ≤ a := Finset.le_sup (f := n) hx
    rw [← Nat.sub_add_cancel hna, pow_add, mul_smul, hn x, smul_zero]
  exact hk (Submodule.mem_top (x := m))

private theorem torsion_of_iso (s : R) {M N : FiniteModuleCategory.{u, v} R} (e : M ≅ N)
    (hM : finiteTorsionProperty (Submonoid.powers s) M) :
    finiteTorsionProperty (Submonoid.powers s) N := by
  let E := (FiniteModuleCategory.inclusion R).mapIso e
  intro y
  obtain ⟨t, ht⟩ := hM (E.inv y)
  refine ⟨t, ?_⟩
  have hy := ConcreteCategory.congr_hom E.inv_hom_id y
  change E.hom (E.inv y) = y at hy
  change MulOpposite.op (t : R) • (y : N.obj) = 0
  rw [← hy, ← E.hom.hom.map_smul, ht, map_zero]

theorem torsionModel_isEquivalence : SmallTorsionModel.{u} := by
  intro R _ s
  let F := moduleModel R
  let : F.IsEquivalence := SmallFiniteModule.comparison_isEquivalence.{u, 0} R
  let P := finiteTorsionProperty.{u, u} (Submonoid.powers s)
  let h (M : SmallTorsion s) : P ((smallInclusion s ⋙ F).obj M) := M.property
  change (P.lift (smallInclusion s ⋙ F) h).IsEquivalence
  have : (smallInclusion s ⋙ F).Full := inferInstance
  have : (smallInclusion s ⋙ F).Faithful := inferInstance
  refine { essSurj := ⟨?_⟩ }
  intro M
  obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage F M.obj
  let X' : SmallTorsion s := ⟨X, torsion_of_iso s e.symm M.property⟩
  exact ⟨X', ⟨ObjectProperty.isoMk _ e⟩⟩

instance (s : R) : (torsionModel s).IsEquivalence := torsionModel_isEquivalence R s

private abbrev finiteRestriction (s : R) :
    FiniteModuleCategory.{u, v} (QuotientRing s) ⥤ FiniteModuleCategory.{u, v} R :=
  (finiteRightModuleProperty R).lift
    (FiniteModuleCategory.inclusion (QuotientRing s) ⋙ ambientRestriction s)
    (finite_restriction s)

private abbrev torsionRestriction (s : R) :
    FiniteModuleCategory.{u, v} (QuotientRing s) ⥤ FiniteTorsionModules.{u, v} (Submonoid.powers s) :=
  (finiteTorsionProperty (Submonoid.powers s)).lift (finiteRestriction s) (fun N x =>
    ⟨⟨s, ⟨1, pow_one s⟩⟩, restriction_killed s N.obj x⟩)

/-- Restriction to finite principal torsion modules, on the shared small presentations. -/
abbrev restriction (s : R) : SmallFiniteModule (QuotientRing s) ⥤ SmallTorsion s :=
  moduleModel (QuotientRing s) ⋙ torsionRestriction s ⋙ (torsionModel s).inv

private abbrev realizeTorsion (s : R) := smallInclusion s ⋙ realizeSmallModule R

/-- On realized modules, the small comparison uses the usual quotient map. -/
def restrictionRealization (s : R) :
    restriction s ⋙ realizeTorsion s ≅ realizeSmallModule (QuotientRing s) ⋙ ambientRestriction s := by
  let E := (torsionModel s).asEquivalence
  let I := FiniteTorsionModules.inclusion (Submonoid.powers s) ⋙ FiniteModuleCategory.inclusion R
  exact (Functor.isoWhiskerLeft (moduleModel (QuotientRing s) ⋙ torsionRestriction s)
    (Functor.isoWhiskerRight E.counitIso I))

private instance moduleModel_equivalence (A : Type u) [Ring A] :
    (moduleModel A).IsEquivalence := SmallFiniteModule.comparison_isEquivalence.{u, 0} A

private instance (s : R) : (finiteRestriction.{u, v} s).Full := by
  unfold finiteRestriction
  infer_instance

private instance (s : R) : (finiteRestriction.{u, v} s).Faithful := by
  unfold finiteRestriction
  infer_instance

private instance (s : R) : (torsionRestriction.{u, v} s).Full := by
  unfold torsionRestriction
  infer_instance

private instance (s : R) : (torsionRestriction.{u, v} s).Faithful := by
  unfold torsionRestriction
  infer_instance

instance (s : R) : (restriction s).Full := by
  unfold restriction
  infer_instance

instance (s : R) : (restriction s).Faithful := by
  unfold restriction
  infer_instance

private instance (s : R) : (realizeTorsion s).Full := by
  unfold realizeTorsion realizeSmallModule
  infer_instance

private instance (s : R) : (realizeTorsion s).Faithful := by
  unfold realizeTorsion realizeSmallModule
  infer_instance

/-- The full essential image in the torsion category is the subcategory killed by the generator. -/
theorem inImage_iff (s : R) (M : SmallTorsion s) :
    InImage (restriction s) M ↔
      ∀ x : (realizeTorsion s).obj M, MulOpposite.op s • x = 0 := by
  let J := realizeTorsion s
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact killed_of_iso s ((restrictionRealization s).symm.app X ≪≫ J.mapIso e)
      (restriction_killed s ((realizeSmallModule (QuotientRing s)).obj X))
  · intro hM
    obtain ⟨N, ⟨e⟩⟩ := exists_quotient_module s ((moduleModel R).obj M.obj) hM
    let F := moduleModel (QuotientRing s)
    obtain ⟨X, ⟨e'⟩⟩ := Functor.EssSurj.mem_essImage F N
    let iso := (restrictionRealization s).app X ≪≫
      (ambientRestriction s).mapIso ((FiniteModuleCategory.inclusion (QuotientRing s)).mapIso e') ≪≫ e
    exact ⟨X, ⟨J.preimageIso iso⟩⟩

private def scalar (s r : R) (M : SmallTorsion s) : M ⟶ M :=
  (realizeTorsion s).preimage
    (ModuleCat.ofHom (Module.toModuleEnd Rᵐᵒᵖ ((realizeTorsion s).obj M) (MulOpposite.op r)))

@[simp] private theorem scalar_apply (s r : R) (M : SmallTorsion s)
    (x : (realizeTorsion s).obj M) :
    (realizeTorsion s).map (scalar s r M) x = MulOpposite.op r • x := by
  let J := realizeTorsion s
  let g : J.obj M ⟶ J.obj M :=
    ModuleCat.ofHom (Module.toModuleEnd Rᵐᵒᵖ (J.obj M) (MulOpposite.op r))
  exact ConcreteCategory.congr_hom (J.map_preimage g) x

private theorem scalar_natural (s r : R) {X Y : SmallTorsion s} (f : X ⟶ Y) :
    f ≫ scalar s r Y = scalar s r X ≫ f := by
  apply (realizeTorsion s).map_injective
  ext x
  simp only [Functor.map_comp, ModuleCat.comp_apply, scalar_apply]
  exact (((realizeTorsion s).map f).hom.map_smul _ _).symm

private theorem scalar_one (s : R) (M : SmallTorsion s) : scalar s 1 M = 𝟙 M := by
  apply (realizeTorsion s).map_injective
  ext x
  change (realizeTorsion s).map (scalar s 1 M) x = x
  rw [scalar_apply, MulOpposite.op_one, one_smul]

private theorem scalar_mul (s a b : R) (M : SmallTorsion s) :
    scalar s (a * b) M = scalar s a M ≫ scalar s b M := by
  apply (realizeTorsion s).map_injective
  ext x
  simp only [Functor.map_comp, ModuleCat.comp_apply, scalar_apply, MulOpposite.op_mul, mul_smul]

private theorem scalar_eq_zero (s r : R) (M : SmallTorsion s) :
    scalar s r M = 0 ↔ ∀ x : (realizeTorsion s).obj M, MulOpposite.op r • x = 0 := by
  constructor
  · intro h x
    rw [← scalar_apply s r M, h]
    rfl
  · intro h
    apply (realizeTorsion s).map_injective
    ext x
    change (realizeTorsion s).map (scalar s r M) x = 0
    rw [scalar_apply]
    exact h x

theorem closedUnderSubquotients (s : R) : ClosedUnderSubquotients (restriction s) := by
  constructor
  · intro X Y i _ hi
    apply (inImage_iff s X).2
    apply (scalar_eq_zero s s X).1
    apply (cancel_mono i).1
    rw [← scalar_natural s s i, (scalar_eq_zero s s Y).2 ((inImage_iff s Y).1 hi)]
    simp
  · intro X Y p _ hp
    apply (inImage_iff s Y).2
    apply (scalar_eq_zero s s Y).1
    apply (cancel_epi p).1
    rw [scalar_natural s s p, (scalar_eq_zero s s X).2 ((inImage_iff s X).1 hp)]
    simp

variable [IsNoetherianRing R]

instance (s : R) : HasFiniteProducts (SmallTorsion s) where
  out _ := Adjunction.hasLimitsOfShape_of_equivalence (torsionModel s)

instance (s : R) : Abelian (SmallTorsion s) := abelianOfEquivalence (torsionModel s)

instance (s : R) : HasFiniteBiproducts (SmallTorsion s) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The usual exact structure on the small principal torsion model. -/
def exactStructure (s : R) : ExactStructure (SmallTorsion s) :=
  ExactStructure.abelianExactStructure _

/-- The decreasing images of multiplication by powers of the generator form a
finite filtration from zero with factors killed by the generator. -/
theorem filteredBy (s : R) (M : SmallTorsion s) : FilteredBy (restriction s) M ⊤ := by
  obtain ⟨a, ha⟩ := uniformPower R s ((torsionModel s).obj M)
  let d (n : ℕ) := scalar s (s ^ n) M
  let U (n : ℕ) := imageSubobject (d n)
  have hstep (n : ℕ) : d (n + 1) = d n ≫ scalar s s M := by
    dsimp [d]
    rw [pow_succ, scalar_mul]
  have hle (n : ℕ) : U (n + 1) ≤ U n := by
    simpa only [U, d, pow_succ', scalar_mul] using
      (imageSubobject_comp_le (scalar s s M) (d n))
  have hquot (n : ℕ) : InImage (restriction s) (layerQuotient (hle n)) := by
    let i := Subobject.ofLE (U (n + 1)) (U n) (hle n)
    let p := cokernel.π i
    let e := factorThruImageSubobject (d n)
    let e' := factorThruImageSubobject (d (n + 1))
    have hf : e ≫ scalar s s (U n) = e' ≫ i := by
      apply (cancel_mono (U n).arrow).1
      rw [Category.assoc, ← scalar_natural s s (U n).arrow, ← Category.assoc]
      rw [Category.assoc e', Subobject.ofLE_arrow]
      simpa only [e, e', U, imageSubobject_arrow_comp] using (hstep n).symm
    apply (inImage_iff s _).2
    apply (scalar_eq_zero s s _).1
    change scalar s s (cokernel i) = 0
    apply (cancel_epi (e ≫ p)).1
    rw [Category.assoc, scalar_natural s s p, ← Category.assoc, hf]
    simp [p]
  have hbot : U a = ⊥ := by
    have hz : d a = 0 := (scalar_eq_zero s _ M).2 ha
    simp [U, hz]
  have htop : U 0 = ⊤ := by
    simp only [U, d, pow_zero, scalar_one, imageSubobject_mono]
    exact Subobject.mk_eq_top_of_isIso (𝟙 M)
  have hf (n : ℕ) (hn : n ≤ a) : FilteredBy (restriction s) M (U (a - n)) := by
    induction n with
    | zero => simpa only [Nat.sub_zero, hbot] using
        (FilteredBy.zero : FilteredBy (restriction s) M ⊥)
    | succ n ih =>
        have he : a - n = (a - (n + 1)) + 1 := by omega
        have hprev := ih (Nat.le_of_succ_le hn)
        rw [he] at hprev
        exact FilteredBy.step (hle _) hprev (hquot _)
  simpa only [Nat.sub_self, htop] using hf a le_rfl

private instance (A : Type u) [Ring A] : (moduleModel A).Additive := inferInstance
private instance (s : R) : (torsionModel s).Additive where
  map_add := rfl
private instance (A : Type u) [Ring A] : (realizeSmallModule A).Additive := inferInstance
private instance (s : R) : (realizeTorsion s).Additive := inferInstance

instance (s : R) : (restriction s).Additive := by
  have : (restriction s ⋙ realizeTorsion s).Additive :=
    Functor.additive_of_iso (restrictionRealization s).symm
  exact Functor.additive_of_comp_faithful (restriction s) (realizeTorsion s)

private theorem shortExact_iff_realize (A : Type u) [Ring A] [IsNoetherianRing Aᵐᵒᵖ]
    (S : ShortComplex (SmallFiniteModule A)) :
    S.ShortExact ↔ (S.map (realizeSmallModule A)).ShortExact :=
  (CategoryTheory.ShortExact.shortExact_map_iff (moduleModel A)).symm.trans
    (FiniteModuleCategory.shortExact_iff_map A (S.map (moduleModel A)))

private theorem shortExact_iff_realizeTorsion (s : R) (S : ShortComplex (SmallTorsion s)) :
    S.ShortExact ↔ (S.map (realizeTorsion s)).ShortExact :=
  (CategoryTheory.ShortExact.shortExact_map_iff (torsionModel s)).symm.trans
    ((FiniteTorsionModules.shortExact_iff_map (Submonoid.powers s) _).trans
      (FiniteModuleCategory.shortExact_iff_map R _))

/-- The inclusion of the small torsion model retains its inherited exact structure. -/
theorem inclusion_isExact (s : R) :
    (exactStructure s).IsExactFunctor (SmallFiniteModule.exactStructure R) (smallInclusion s) := by
  refine ⟨inferInstance, fun {S} hS => ?_⟩
  exact (shortExact_iff_realize R (S.map (smallInclusion s))).2
    ((shortExact_iff_realizeTorsion s S).1 hS)

/-- Quotient restriction is exact for the standard structures on the small models. -/
theorem restriction_isExact (s : R) :
    (SmallFiniteModule.exactStructure (QuotientRing s)).IsExactFunctor
      (exactStructure s) (restriction s) := by
  refine ⟨inferInstance, fun {S} hS => ?_⟩
  apply (shortExact_iff_realizeTorsion s (S.map (restriction s))).2
  have hs := (shortExact_iff_realize (QuotientRing s) S).1 hS
  have h := hs.map_of_exact (ambientRestriction s)
  exact ShortComplex.shortExact_of_iso (S.mapNatIso (restrictionRealization s).symm) h

/-- The comparison with finite torsion modules is exact for the inherited structures. -/
theorem torsionModel_isExact (s : R) :
    (exactStructure s).IsExactFunctor (FiniteTorsionModules.exactStructure (Submonoid.powers s))
      (torsionModel s) :=
  ⟨inferInstance, fun _ hS => hS.map_of_exact (torsionModel s)⟩

/-- Restriction of scalars into all finite right (R)-modules. -/
theorem restrictionToModules_isExact (s : R) :
    (SmallFiniteModule.exactStructure (QuotientRing s)).IsExactFunctor
      (SmallFiniteModule.exactStructure R) (restriction s ⋙ smallInclusion s) :=
  ⟨inferInstance, fun _ hS => (inclusion_isExact s).map_conflation
    ((restriction_isExact s).map_conflation hS)⟩

/-- The quotient-to-torsion map is the dévissage equivalence. -/
theorem spaceMap_homotopyInverse (s : R) :
    P202Specs.Topology.HasHomotopyInverse
      (QuillenKSpace.spaceMap (restriction_isExact s)).map :=
  Devissage.spaceMap_homotopyInverse (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (closedUnderSubquotients s) (restriction_isExact s) (filteredBy s)

/-- The composite of the dévissage map and the torsion inclusion is the
transfer along (R → R/sR) in the based homotopy category. -/
theorem spaceMap_comp (s : R) :
    (QuillenKSpace.spaceMap (restrictionToModules_isExact s)).map.HomotopicRel
      ((QuillenKSpace.spaceMap (inclusion_isExact s)).map.comp
        (QuillenKSpace.spaceMap (restriction_isExact s)).map)
      {QuillenKSpace.KBasepoint (SmallFiniteModule.exactStructure (QuotientRing s))} :=
  QuillenKSpace.spaceMap_comp (restriction_isExact s) (inclusion_isExact s)
    (restrictionToModules_isExact s)

theorem principalComparison : PrincipalComparison.{u} := by
  intro R _ _ s
  refine ⟨SmallFiniteModule.abelian _, inferInstance, SmallFiniteModule.abelian _,
    SmallFiniteModule.exactStructure _, exactStructure s, SmallFiniteModule.exactStructure _,
    restriction s, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    ⟨restrictionRealization s⟩, ⟨Functor.FullyFaithful.ofFullyFaithful _⟩,
    inImage_iff s, closedUnderSubquotients s, filteredBy s, ?_⟩
  let hF := restriction_isExact s
  let hI := inclusion_isExact s
  let hFI := restrictionToModules_isExact s
  exact ⟨hF, hI, hFI, QuillenKSpace.exactMaps hF, QuillenKSpace.exactMaps hI,
    QuillenKSpace.exactMaps hFI, spaceMap_homotopyInverse s, spaceMap_comp s⟩

end
end KTheoryFoundations.PrincipalTorsion
