import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RegularChartQuotients
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ClosedDerivedPullback
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import Mathlib.RingTheory.Regular.Flat

/-!
# Regular quotients on an affine chart

The tower is constructed for arbitrary complexes with weakly regular stalks.
Its epimorphism factors every map to a complex killed by the generators.
For the terminal comparison we use the pullback unit. At points of the
closed image, maps into skyscrapers identify this unit on stalks by its
universal property against modules over the quotient local ring. Away from
the image both stalks vanish because a scalar acting by zero is a unit.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf (RegularChart chartScheme chartRestriction restrictComplex)
open LinearAlgebraicGroups.FlatCohomology RingTheory.Sequence
open private moduleStalk moduleStalkAdjunction moduleStalk_map_forget moduleStalk_representatives moduleStalk_germ_smul pullbackStalk pushSky skyscraperModuleFunctor from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
open scoped AlgebraicGeometry
universe u
noncomputable section
namespace GeoVolumeTwo.RegularChartQuotients
open ClosedDerivedPullback
open Specs.GeoVolumeTwo.RegularChartQuotients (step)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 60000
variable {Y : Scheme.{u}}
local instance (x : Y) : (stalk x).IsLeftAdjoint := (moduleStalkAdjunction x).isLeftAdjoint
local instance (x : Y) : (stalk x).Additive := by
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts (stalk x)
  exact Functor.additive_of_preservesBinaryBiproducts _
open Opposite
def scalar (r : Γ(Y, ⊤)) (M : Y.Modules) : M ⟶ M :=
  ⟨PresheafOfModules.homMk
    { app := fun U => (M.smul (Y.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r)).asHom
      naturality := by
        intro U V i
        have h := M.map_comp_smul i.unop (Y.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r)
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h
        exact h.symm }
    (by
      intro U a m
      exact smul_comm (Y.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r) (show Γ(Y,U.unop) from a)
        (show Γ(M,U.unop) from m))⟩

def mult (r : Γ(Y, ⊤)) (A : CochainComplex Y.Modules ℤ) : A ⟶ A where
  f n := scalar r (A.X n)
  comm' i j _ := by
    apply Scheme.Modules.hom_ext
    intro U
    ext m
    exact ((A.d i j).app_smul (Y.presheaf.map (homOfLE le_top : U ⟶ ⊤).op r) m)

abbrev atPt (x : Y) := (Y.presheaf.germ ⊤ x trivial).hom

lemma scalar_apply (x : Y) (r : Γ(Y, ⊤)) (M : Y.Modules) (m : (stalk x).obj M) :
    (stalk x).map (scalar r M) m = atPt x r • m := by
  obtain ⟨U,h,a,b,_,hb⟩ := moduleStalk_representatives x M 0 m
  subst m
  have e := TopCat.Presheaf.stalkFunctor_map_germ_apply U x h (scalar r M).mapPresheaf b
  refine e.trans ?_
  refine (moduleStalk_germ_smul x M U h (Y.presheaf.map (homOfLE le_top : U ⟶ ⊤).op r) b).trans ?_
  rw [TopCat.Presheaf.germ_res_apply]

lemma mult_mono (A : CochainComplex Y.Modules ℤ) (r : Γ(Y, ⊤))
    (h : ∀ n x, IsSMulRegular ((stalk x).obj (A.X n)) (atPt x r)) : Mono (mult r A) := by
  apply mono_of_mono_f
  intro n
  apply (SheafOfModules.toSheaf Y.ringCatSheaf).mono_of_mono_map
  rw [TopCat.Presheaf.mono_iff_stalk_mono]
  intro x
  change Mono ((TopCat.Presheaf.stalkFunctor Ab x).map (scalar r (A.X n)).mapPresheaf)
  rw [← moduleStalk_map_forget]
  have : Mono ((stalk x).map (scalar r (A.X n))) := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    apply h n x
    exact (scalar_apply x r _ a).symm.trans (hab.trans (scalar_apply x r _ b))
  exact (forget₂ _ Ab).map_mono ((stalk x).map (scalar r (A.X n)))


local instance (x : Y) : (stalk x).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

abbrev ev (x : Y) (n : ℤ) := eval Y.Modules (.up ℤ) n ⋙ stalk x
open scoped Pointwise

lemma regTail (A : CochainComplex Y.Modules ℤ) (r : Γ(Y, ⊤)) (rs : List Γ(Y, ⊤))
    (x : Y) (n : ℤ)
    (h : IsWeaklyRegular ((ev x n).obj A) ((r :: rs).map (atPt x))) :
    IsWeaklyRegular ((ev x n).obj (cokernel (mult r A))) (rs.map (atPt x)) := by
  let F := ev x n
  let p := F.map (cokernel.π (mult r A))
  have ep : Function.Surjective p.hom := (ModuleCat.epi_iff_surjective p).mp (by unfold p; infer_instance)
  have hk : atPt x r • (⊤ : Submodule _ (F.obj A)) = LinearMap.ker p.hom := by
    have e := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      (((ShortComplex.exact_cokernel (mult r A)).map (eval Y.Modules (.up ℤ) n)).map (stalk x))
    refine Eq.trans ?_ e
    ext m
    rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_range]
    change (∃ b ∈ (⊤ : Submodule _ (F.obj A)), atPt x r • b = m) ↔
      ∃ b, (stalk x).map (scalar r (A.X n)) b = m
    simp only [Submodule.mem_top, true_and, scalar_apply]
    rfl
  let e := (Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivOfSurjective p.hom ep)
  exact (e.isWeaklyRegular_congr _).mp ((isWeaklyRegular_cons_iff _ _ _).mp h).2

lemma natural_mult {A D : CochainComplex Y.Modules ℤ} (q : A ⟶ D) (r : Γ(Y, ⊤)) :
    mult r A ≫ q = q ≫ mult r D := by
  ext n : 1
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  exact (q.f n).app_smul (Y.presheaf.map (homOfLE le_top : U ⟶ ⊤).op r) m

lemma buildTower (rs : List Γ(Y, ⊤)) (A : CochainComplex Y.Modules ℤ)
    (h : ∀ n x, IsWeaklyRegular ((ev x n).obj A) (rs.map (atPt x))) :
    ∃ (D : CochainComplex Y.Modules ℤ) (q : A ⟶ D), Relation.ReflTransGen step A D ∧
      Epi q ∧ (∀ r ∈ rs, mult r D = 0) ∧
      ∀ (T : CochainComplex Y.Modules ℤ) (f : A ⟶ T), (∀ r ∈ rs, mult r T = 0) →
        ∃ g : D ⟶ T, q ≫ g = f := by
  induction rs generalizing A with
  | nil => exact ⟨A, 𝟙 _, .refl, inferInstance, by simp, fun _ f _ => ⟨f, Category.id_comp _⟩⟩
  | cons r rs ih =>
    have : Mono (mult r A) := mult_mono A r (fun n x =>
      ((isWeaklyRegular_cons_iff _ _ _).mp (h n x)).1)
    obtain ⟨D,q,path,ep,kill,lift⟩ := ih (cokernel (mult r A)) (fun n x =>
      regTail A r rs x n (h n x))
    let p := cokernel.π (mult r A)
    refine ⟨D, p ≫ q, .head ⟨mult r A, p, cokernel.condition _, { exact := ShortComplex.exact_cokernel (mult r A) }⟩ path, inferInstance, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rw [← cancel_epi (p ≫ q), ← natural_mult, ← Category.assoc, cokernel.condition,
          zero_comp, comp_zero]
      · exact kill s hs
    · intro T f hf
      have eq : mult r A ≫ f = 0 := by rw [natural_mult, hf r (by simp), comp_zero]
      obtain ⟨g,hg⟩ := lift T (cokernel.desc _ f eq) (fun s hs => hf s (List.mem_cons_of_mem _ hs))
      exact ⟨g, by rw [Category.assoc, hg]; exact cokernel.π_desc _ _ _⟩


lemma projectiveRestrict {X : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M : X.Modules) (x : Y) (h : Projective ((stalk (f x)).obj M)) :
    Projective ((stalk x).obj ((Scheme.Modules.restrictFunctor f).obj M)) := by
  let e := (stalk x).mapIso ((Scheme.Modules.restrictFunctorIsoPullback f).app M) ≪≫
    (pullbackStalk f x).app M
  exact Projective.of_iso e.symm
    ((ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom).map_projective _ h)

variable {R S : CommRingCat.{u}}
abbrev global (R : CommRingCat.{u}) := (Scheme.ΓSpecIso R).inv.hom
abbrev germR (x : Spec R) := (atPt x).comp (global R)
lemma regStalk (x : Spec R) (rs : List R) (h : IsWeaklyRegular R rs)
    (M : ModuleCat.{u} ((Spec R).presheaf.stalk x)) [Projective M] :
    IsWeaklyRegular M ((rs.map (global R)).map (atPt x)) := by
  let p : PrimeSpectrum R := x
  let E := (Spec.stalkIso R p).symm.commRingCatIsoToRingEquiv
  have hl := h.of_isLocalization (Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl
  have := RingHomInvPair.of_ringEquiv E
  have := RingHomInvPair.of_ringEquiv_symm E
  have hr := (E.toSemilinearEquiv.isWeaklyRegular_congr' _).mp hl
  have eq : (rs.map (algebraMap R (Localization.AtPrime p.asIdeal))).map E.toRingHom =
      (rs.map (global R)).map (atPt x) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro r _
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv (R := R) (x := p))) r
  erw [eq] at hr
  exact ((TensorProduct.lid _ M).isWeaklyRegular_congr _).mp hr.isWeaklyRegular_rTensor


open private stalkSkyscraperHomEquiv skyTo_stalk skyIso from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
variable {Z X : Scheme.{u}}

abbrev res (i : Z ⟶ X) (z : Z) := ModuleCat.restrictScalars.{u,u,u} (i.stalkMap z).hom
abbrev pushF (i : Z ⟶ X) := Scheme.Modules.pushforward i
abbrev adj (i : Z ⟶ X) := Scheme.Modules.pullbackPushforwardAdjunction i

def pushSt (i : Z ⟶ X) (z : Z) (N : Z.Modules) :
    (stalk (i z)).obj ((pushF i).obj N) ⟶ (res i z).obj ((stalk z).obj N) :=
  ((moduleStalkAdjunction (i z)).homEquiv _ _).symm
    ((pushF i).map ((moduleStalkAdjunction z).unit.app N) ≫
      (pushSky i z).hom.app ((stalk z).obj N))

lemma pushSt_forget (i : Z ⟶ X) (z : Z) (N : Z.Modules) :
    (forget₂ _ Ab).map (pushSt i z N) = N.presheaf.stalkPushforward Ab i.base z := by
  apply ((pushF i).obj N).presheaf.stalk_hom_ext
  intro U hx
  ext s
  have e := skyTo_stalk (i z) ((pushF i).obj N) _ (pushSt i z N) U hx s
  have he := ((moduleStalkAdjunction (i z)).homEquiv _ _).apply_symm_apply
    ((pushF i).map ((moduleStalkAdjunction z).unit.app N) ≫
      (pushSky i z).hom.app ((stalk z).obj N))
  change (moduleStalkAdjunction (i z)).homEquiv _ _ (pushSt i z N) = _ at he
  unfold moduleStalkAdjunction at he
  rw [Adjunction.mkOfHomEquiv_homEquiv] at he
  change stalkSkyscraperHomEquiv (i z) _ _ (pushSt i z N) = _ at he
  change (skyIso (i z) _ U hx).hom
    (((stalkSkyscraperHomEquiv (i z) _ _) (pushSt i z N)).app U s) = _ at e
  rw [he] at e
  refine e.symm.trans ?_
  refine (skyTo_stalk z N _ (𝟙 ((stalk z).obj N)) (i ⁻¹ᵁ U) hx s).trans ?_
  exact (TopCat.Presheaf.stalkPushforward_germ_apply Ab i.base N.presheaf U z hx s).symm

instance (i : Z ⟶ X) [IsClosedImmersion i] (z : Z) (N : Z.Modules) :
    IsIso (pushSt i z N) := by
  rw [← isIso_iff_of_reflects_iso _ (forget₂ _ Ab)]
  rw [pushSt_forget]
  exact TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Ab
    i.isClosedEmbedding.isInducing _ _

lemma resFull {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (M N : ModuleCat.{u} B)
    (g : (ModuleCat.restrictScalars f).obj M ⟶ (ModuleCat.restrictScalars f).obj N) :
    ∃ l : M ⟶ N, (ModuleCat.restrictScalars f).map l = g := by
  refine ⟨ModuleCat.ofHom { toFun := fun x => g x, map_add' := fun x y => map_add g.hom x y, map_smul' := ?_ }, ?_⟩
  · intro b m
    obtain ⟨a,rfl⟩ := hf b
    exact g.hom.map_smul a m
  · ext; rfl

/-- A map on the pushed stalk into a restricted module corresponds to a
map into a skyscraper upstairs. Surjectivity on local rings gives linearity. -/
lemma pushSt_full (i : Z ⟶ X) [IsClosedImmersion i] (z : Z) (N : Z.Modules)
    (W : ModuleCat.{u} (Z.presheaf.stalk z))
    (g : (stalk (i z)).obj ((pushF i).obj N) ⟶ (res i z).obj W) :
    ∃ l : N ⟶ (skyscraperModuleFunctor z).obj W,
      (moduleStalkAdjunction (i z)).homEquiv _ _ g =
        (pushF i).map l ≫ (pushSky i z).hom.app W := by
  obtain ⟨a,ha⟩ := resFull (i.stalkMap z).hom (i.stalkMap_surjective z) ((stalk z).obj N) W
    (inv (pushSt i z N) ≫ g)
  have eq : g = pushSt i z N ≫ (res i z).map a := by
    rw [show (res i z).map a = _ from ha, IsIso.hom_inv_id_assoc]
  refine ⟨(moduleStalkAdjunction z).homEquiv _ _ a, ?_⟩
  rw [eq, Adjunction.homEquiv_naturality_right, pushSt, Equiv.apply_symm_apply,
    Category.assoc, ← Functor.comp_map, ← NatTrans.naturality, Functor.comp_map,
    ← Category.assoc, ← Functor.map_comp, Adjunction.homEquiv_unit]


lemma resObjAux {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (M : ModuleCat.{u} A) [Module B M] (h : ∀ a : A, ∀ m : M, f a • m = a • m) :
    ∃ N : ModuleCat.{u} B, Nonempty (M ≅ (ModuleCat.restrictScalars f).obj N) := by
  let N := ModuleCat.of B M
  let e : M ≃ₗ[A] (ModuleCat.restrictScalars f).obj N :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a m => (h a m).symm }
  exact ⟨N, ⟨e.toModuleIso⟩⟩

lemma resObj {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (M : ModuleCat.{u} A)
    (hk : RingHom.ker f ≤ Module.annihilator A M) :
    ∃ N : ModuleCat.{u} B, Nonempty (M ≅ (ModuleCat.restrictScalars f).obj N) := by
  let g : {g : A →+* AddMonoid.End M // RingHom.ker f ≤ RingHom.ker g} :=
    ⟨Module.toAddMonoidEnd A M, hk⟩
  let : SMul B M := ⟨fun b m => f.liftOfSurjective hf g b m⟩
  have h (a : A) (m : M) : f a • m = a • m := by
    change f.liftOfSurjective hf g (f a) m = _
    rw [RingHom.liftOfSurjective_comp_apply]; rfl
  let : Module B M := Function.Surjective.moduleLeft f hf h
  exact resObjAux f M h


lemma universalAux {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : C ⥤ D} {P : D ⥤ C} {F : C ⥤ E} {G : E ⥤ C}
    (a : L ⊣ P) (b : F ⊣ G) (M : C) (N : D) (W : E) (e : P.obj N ≅ G.obj W)
    (full : ∀ g : F.obj (P.obj (L.obj M)) ⟶ W, ∃ l : L.obj M ⟶ N,
      b.homEquiv _ _ g = P.map l ≫ e.hom) :
    Function.Bijective (fun g : F.obj (P.obj (L.obj M)) ⟶ W => F.map (a.unit.app M) ≫ g) := by
  let u : M ⟶ P.obj (L.obj M) := a.unit.app M
  constructor
  · intro g h eq
    obtain ⟨l,hl⟩ := full g
    obtain ⟨k,hk⟩ := full h
    have he := (b.homEquiv_naturality_left u g).symm.trans
      ((congrArg (b.homEquiv M W) eq).trans (b.homEquiv_naturality_left u h))
    rw [hl,hk,← Category.assoc,← Category.assoc,cancel_mono] at he
    have hlk : l = k := (a.homEquiv _ _).injective (by rw [a.homEquiv_unit,a.homEquiv_unit]; exact he)
    subst k
    exact (b.homEquiv _ _).injective (hl.trans hk.symm)
  · intro f
    let l := (a.homEquiv M N).symm (b.homEquiv M W f ≫ e.inv)
    refine ⟨(b.homEquiv _ _).symm (P.map l ≫ e.hom), ?_⟩
    apply (b.homEquiv M W).injective
    refine (b.homEquiv_naturality_left u _).trans ?_
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    have hl := (a.homEquiv_unit M N l).symm.trans ((a.homEquiv M N).apply_symm_apply _)
    exact (congrArg (fun k => k ≫ e.hom) hl).trans (by simp)

lemma unitUniversal (i : Z ⟶ X) [IsClosedImmersion i] (z : Z) (M : X.Modules)
    (W : ModuleCat.{u} (Z.presheaf.stalk z)) :
    Function.Bijective (fun g : (stalk (i z)).obj ((pushF i).obj ((Scheme.Modules.pullback i).obj M)) ⟶
      (res i z).obj W => (stalk (i z)).map ((adj i).unit.app M) ≫ g) := by
  exact universalAux (adj i) (moduleStalkAdjunction (i z)) M _ _ ((pushSky i z).app W)
    (pushSt_full i z _ W)

lemma germR_eq (p : PrimeSpectrum R) (r : R) :
    germR (R := R) p r = (Spec.stalkIso R p).inv (algebraMap R (Localization.AtPrime p.asIdeal) r) :=
  (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv (R := R) p)) r).symm

lemma germUnit (p : PrimeSpectrum R) (s : p.asIdeal.primeCompl) :
    IsUnit (germR (R := R) p s) := by
  rw [germR_eq]
  exact (IsLocalization.map_units (Localization.AtPrime p.asIdeal) s).map (Spec.stalkIso R p).inv.hom

lemma germFrac (p : PrimeSpectrum R) (a : (Spec R).presheaf.stalk p) :
    ∃ r : R, ∃ s : p.asIdeal.primeCompl, germR (R := R) p s * a = germR (R := R) p r := by
  obtain ⟨⟨r,s⟩,h⟩ := IsLocalization.surj p.asIdeal.primeCompl
    (S := Localization.AtPrime p.asIdeal) ((Spec.stalkIso R p).hom a)
  refine ⟨r,s,?_⟩
  rw [germR_eq, germR_eq, mul_comm]
  have e := congrArg (Spec.stalkIso R p).inv h
  rw [map_mul, Iso.hom_inv_id_apply] at e
  exact e

lemma germZero (p : PrimeSpectrum R) (r : R) (h : germR (R := R) p r = 0) :
    ∃ s : p.asIdeal.primeCompl, (s : R) * r = 0 := by
  rw [germR_eq] at h
  apply (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal) r).mp
  exact (ConcreteCategory.bijective_of_isIso (Spec.stalkIso R p).inv).1 (h.trans (map_zero _).symm)

lemma globMap (f : R ⟶ S) (r : R) :
    (Spec.map f).app ⊤ (global R r) = global S (f r) := by
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality f)) r).symm

lemma germMap (f : R ⟶ S) (z : Spec S) (r : R) :
    (Spec.map f).stalkMap z (germR (Spec.map f z) r) = germR z (f r) := by
  change (Spec.map f).stalkMap z ((Spec R).presheaf.germ ⊤ _ trivial (global R r)) = _
  rw [Scheme.Hom.germ_stalkMap_apply, globMap]
  rfl

/-- Clear the two localization denominators, first on the ambient scheme
and then on the closed subscheme. -/
lemma stalkKer (f : R ⟶ S) (hf : Function.Surjective f) (z : Spec S)
    (M : ModuleCat.{u} ((Spec R).presheaf.stalk (Spec.map f z)))
    (h : ∀ r : R, f r = 0 → ∀ m : M, germR (Spec.map f z) r • m = 0) :
    RingHom.ker ((Spec.map f).stalkMap z).hom ≤
      Module.annihilator ((Spec R).presheaf.stalk (Spec.map f z)) M := by
  intro a ha
  change (Spec.map f).stalkMap z a = 0 at ha
  let p : PrimeSpectrum R := Spec.map f z
  obtain ⟨r,s,hs⟩ := germFrac p a
  have hz : germR z (f r) = 0 := by
    rw [← germMap, ← hs, map_mul, ha, mul_zero]
  obtain ⟨t,ht⟩ := germZero (R := S) z (f r) hz
  obtain ⟨b,hb⟩ := hf t
  have hb' : b ∈ p.asIdeal.primeCompl := by
    change f b ∉ (show PrimeSpectrum S from z).asIdeal
    rw [hb]; exact t.2
  rw [Module.mem_annihilator]
  intro m
  apply (germUnit p s).smul_eq_zero.mp
  rw [← mul_smul, hs]
  apply (germUnit p ⟨b,hb'⟩).smul_eq_zero.mp
  rw [← mul_smul, ← map_mul]
  exact h _ (by rw [map_mul,hb,ht]) m

/-- Test the comparison on the closed image. The source of the comparison
descends along the stalk ring map, so universality gives a left inverse.
Testing against the target then gives the right inverse. -/
lemma unitIsoAt (i : Z ⟶ X) [IsClosedImmersion i] (z : Z)
    {M D : X.Modules} (q : M ⟶ D) [Epi q]
    (g : D ⟶ (pushF i).obj ((Scheme.Modules.pullback i).obj M))
    (eq : q ≫ g = (adj i).unit.app M)
    (hk : RingHom.ker (i.stalkMap z).hom ≤
      Module.annihilator (X.presheaf.stalk (i z)) ((stalk (i z)).obj D)) :
    IsIso ((stalk (i z)).map g) := by
  let F := stalk (i z)
  obtain ⟨N,⟨e⟩⟩ := resObj _ (i.stalkMap_surjective z) (F.obj D) hk
  obtain ⟨l,hl⟩ := (unitUniversal i z M N).2 (F.map q ≫ e.hom)
  change F.map ((adj i).unit.app M) ≫ l = _ at hl
  rw [← eq, Functor.map_comp, Category.assoc, cancel_epi] at hl
  let k := l ≫ e.inv
  have hg : F.map g ≫ k = 𝟙 _ := by unfold k; rw [← Category.assoc,hl,e.hom_inv_id]
  refine ⟨⟨k,hg,?_⟩⟩
  let t := pushSt i z ((Scheme.Modules.pullback i).obj M)
  apply (cancel_mono t).mp
  apply (unitUniversal i z M _).1
  change F.map ((adj i).unit.app M) ≫ (k ≫ F.map g) ≫ t =
    F.map ((adj i).unit.app M) ≫ 𝟙 _ ≫ t
  rw [← eq, Functor.map_comp, Category.assoc, Category.assoc k, ← Category.assoc (F.map g) k,
    hg, Category.id_comp, Category.id_comp, Category.assoc]

lemma killPush (f : R ⟶ S) (N : (Spec S).Modules) (r : R) (hr : f r = 0) :
    scalar (global R r) ((pushF (Spec.map f)).obj N) = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  let i := Spec.map f
  let j : U ⟶ ⊤ := homOfLE le_top
  change i.app U ((Spec R).presheaf.map j.op (global R r)) • (show Γ(N, i ⁻¹ᵁ U) from m) = 0
  rw [← CommRingCat.comp_apply, i.naturality, CommRingCat.comp_apply,
    show i.app ⊤ (global R r) = 0 by rw [globMap,hr,map_zero], map_zero, zero_smul]

lemma killStalk (x : Spec R) (rs : List R) (D : (Spec R).Modules)
    (h : ∀ r ∈ rs, scalar (global R r) D = 0) :
    ∀ r ∈ Ideal.ofList rs, ∀ m : (stalk x).obj D, germR x r • m = 0 := by
  let I := (Module.annihilator ((Spec R).presheaf.stalk x) ((stalk x).obj D)).comap (germR x)
  have le : Ideal.ofList rs ≤ I := by
    apply Ideal.span_le.mpr
    intro r hr
    apply Module.mem_annihilator.mpr
    intro m
    change atPt x (global R r) • m = 0
    rw [← scalar_apply, h r hr, Functor.map_zero]
    rfl
  exact fun r hr => Module.mem_annihilator.mp (le hr)

lemma isoAway (f : R ⟶ S) (hf : Function.Surjective f) (rs : List R)
    (he : Ideal.ofList rs = RingHom.ker f.hom)
    (x : Spec R) (hx : x ∉ Set.range (Spec.map f))
    (D : (Spec R).Modules) (h : ∀ r ∈ rs, scalar (global R r) D = 0) :
    Subsingleton ((stalk x).obj D) := by
  let p : PrimeSpectrum R := x
  have hn : ¬ Ideal.ofList rs ≤ p.asIdeal := by
    rw [he]
    intro hp
    apply hx
    change p ∈ Set.range (PrimeSpectrum.comap f.hom)
    rw [range_comap_of_surjective S f.hom hf]
    exact hp
  obtain ⟨r,hr,hnr⟩ := Set.not_subset.mp hn
  have hz : ∀ m : (stalk x).obj D, m = 0 := fun m =>
    (germUnit p ⟨r,hnr⟩).smul_eq_zero.mp (killStalk x rs D h r hr m)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

lemma isoOfQuotient (f : R ⟶ S) (hf : Function.Surjective f) (rs : List R)
    (he : Ideal.ofList rs = RingHom.ker f.hom)
    {M D : (Spec R).Modules} (q : M ⟶ D) [Epi q]
    (g : D ⟶ (pushF (Spec.map f)).obj ((Scheme.Modules.pullback (Spec.map f)).obj M))
    (eq : q ≫ g = (adj (Spec.map f)).unit.app M)
    (h : ∀ r ∈ rs, scalar (global R r) D = 0) : IsIso g := by
  have : IsClosedImmersion (Spec.map f) := IsClosedImmersion.spec_of_surjective _ hf
  apply (isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf (Spec R).ringCatSheaf)).mp
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro x
  change IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map g.mapPresheaf)
  rw [← moduleStalk_map_forget]
  suffices IsIso ((stalk x).map g) from (forget₂ _ Ab).map_isIso ((stalk x).map g)
  by_cases hx : x ∈ Set.range (Spec.map f)
  · obtain ⟨z,rfl⟩ := hx
    apply unitIsoAt _ z q g eq
    apply stalkKer f hf
    exact fun r hr => killStalk _ rs D h r (by rw [he]; exact hr)
  · have hd := isoAway f hf rs he x hx D h
    have ht := isoAway f hf rs he x hx ((pushF (Spec.map f)).obj
      ((Scheme.Modules.pullback (Spec.map f)).obj M)) (fun r hr =>
        killPush f _ r (show r ∈ RingHom.ker f.hom by rw [← he]; exact Ideal.subset_span hr))
    exact ⟨⟨0, by ext; apply Subsingleton.elim, by ext; apply Subsingleton.elim⟩⟩

/-- Successive regular scalar quotients compute the closed immersion unit,
without any quasi-coherence hypothesis on the terms. -/
lemma affineTower (f : R ⟶ S) (hf : Function.Surjective f) (rs : List R)
    (he : Ideal.ofList rs = RingHom.ker f.hom) (hr : IsWeaklyRegular R rs)
    (A : CochainComplex (Spec R).Modules ℤ)
    (hp : ∀ n x, Projective ((stalk x).obj (A.X n))) :
    ∃ D : CochainComplex (Spec R).Modules ℤ, Relation.ReflTransGen step A D ∧
      Nonempty (D ≅ ((Scheme.Modules.pullback (Spec.map f) ⋙ pushF (Spec.map f)).mapHomologicalComplex
        (.up ℤ)).obj A) := by
  obtain ⟨D,q,path,epi,kill,lift⟩ := buildTower (rs.map (global R)) A (fun n x =>
    @regStalk R x rs hr _ (hp n x))
  let i := Spec.map f
  let T := ((Scheme.Modules.pullback i ⋙ pushF i).mapHomologicalComplex (.up ℤ)).obj A
  let u : A ⟶ T := ((adj i).unit.mapHomologicalComplex (.up ℤ)).app A
  have ht : ∀ r ∈ rs.map (global R), mult r T = 0 := by
    intro s hs
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hs
    ext n : 1
    exact killPush f ((Scheme.Modules.pullback i).obj (A.X n)) r
      (show r ∈ RingHom.ker f.hom by rw [← he]; exact Ideal.subset_span hr')
  obtain ⟨g,hg⟩ := lift T u ht
  have hi (n : ℤ) : IsIso (g.f n) := by
    have : Epi (q.f n) := (eval _ _ n).map_epi q
    apply isoOfQuotient f hf rs he (q.f n) (g.f n)
    · exact congrArg (fun v : A ⟶ T => v.f n) hg
    · intro r hr'
      exact congrArg (fun v : D ⟶ D => v.f n) (kill _ (List.mem_map_of_mem hr'))
  have : IsIso g := HomologicalComplex.Hom.isIso_of_components g
  exact ⟨D,path,⟨asIso g⟩⟩

theorem tower {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (c : ℕ)
    (L : CochainComplex X.Modules ℤ) (h : ∀ n x, Projective ((stalk x).obj (L.X n)))
    (B : RegularChart i c) :
    ∃ D : CochainComplex (chartScheme B).Modules ℤ,
      Relation.ReflTransGen step ((restrictComplex B).obj L) D ∧
      Nonempty (D ≅ ((Scheme.Modules.pushforward i ⋙ chartRestriction B).mapHomologicalComplex
        (.up ℤ)).obj ((pullComplex i).obj L)) := by
  obtain ⟨D,path,⟨e⟩⟩ := affineTower (i.app B.U.1) (i.app_surjective _ B.U.2) B.generators
    B.ideal_eq B.regular.toIsWeaklyRegular ((restrictComplex B).obj L)
    (fun n x => projectiveRestrict B.U.2.fromSpec (L.X n) x (h n _))
  obtain ⟨_,⟨a⟩,b,_⟩ := SchemeFoundations.AffineModuleOperations.affine_chart_comparison i B.U.2
  let d := ((pushF (Spec.map (i.app B.U.1))).mapHomologicalComplex (.up ℤ)).mapIso
    ((NatIso.mapHomologicalComplex a (.up ℤ)).app L)
  let t := (NatIso.mapHomologicalComplex b (.up ℤ)).app ((pullComplex i).obj L)
  exact ⟨D,path,⟨e ≪≫ d.symm ≪≫ t.symm⟩⟩

end GeoVolumeTwo.RegularChartQuotients
