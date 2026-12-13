import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SurfaceModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProjBundle
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalConormal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Puncture
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Normalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingProjectionResidualCycle
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProjBundle
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open SchemeFoundations.DerivedSchemeSections Specs.SchemeFoundations.DerivedSchemeSections
universe u
noncomputable section
namespace GeoVolumeTwo.Puncture
set_option backward.isDefEq.respectTransparency false

section
variable {R : Type u} [CommRing R]
  {K L : CochainComplex (ModuleCat.{u} R) ℕ}

lemma homologyMap_injective (φ : K ⟶ L)
    (h : ∀ a : K.X 1, K.d 1 2 a = 0 →
      (∃ b : L.X 0, L.d 0 1 b = φ.f 1 a) → ∃ c : K.X 0, K.d 0 1 c = a) :
    Mono (homologyMap φ 1) := by
  rw [ModuleCat.mono_iff_injective]
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 1)).mp inferInstance x
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply] at hx
  let S := ShortComplex.mk _ _ (L.toCycles_comp_homologyπ 0 1)
  have hs : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (L.homologyIsCokernel 0 1 ((ComplexShape.up ℕ).prev_eq' (by decide)))
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff S).mp hs _ hx
  change L.toCycles 0 1 b = cyclesMap φ 1 z at hb
  have ha : K.d 1 2 (K.iCycles 1 z) = 0 := by
    rw [← ConcreteCategory.comp_apply, iCycles_d]; rfl
  obtain ⟨c,hc⟩ := h _ ha ⟨b, by
    rw [← toCycles_i, ConcreteCategory.comp_apply, hb, ← ConcreteCategory.comp_apply,
      cyclesMap_i, ConcreteCategory.comp_apply]⟩
  have eq : K.toCycles 0 1 c = z := by
    apply (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
    rw [← ConcreteCategory.comp_apply, toCycles_i, hc]
  rw [← eq, ← ConcreteCategory.comp_apply, toCycles_comp_homologyπ]; rfl

end

variable {X : Scheme.{u}}
abbrev O (X : Scheme.{u}) := SheafOfModules.unit.{u} X.ringCatSheaf

lemma injective_of_lift (V : X.Opens) (I : InjectiveResolution (O X))
    (lift : ∀ a : Γ(I.cocomplex.X 1, ⊤), ((sections ⊤).map (I.cocomplex.d 1 2)) a = 0 →
      (∃ b : Γ(I.cocomplex.X 0, V), ((sections V).map (I.cocomplex.d 0 1)) b =
        (I.cocomplex.X 1).val.map (homOfLE (show V ≤ ⊤ from le_top)).op a) →
      ∃ c : Γ(I.cocomplex.X 0, ⊤), ((sections ⊤).map (I.cocomplex.d 0 1)) c = a) :
    Function.Injective (((restrictionValue (show V ≤ ⊤ from le_top) 1).app (O X)).hom) := by
  rw [← ModuleCat.mono_iff_injective]
  unfold restrictionValue
  rw [NatTrans.comp_app, InjectiveResolution.rightDerived_app_eq (sectionsRestriction (show V ≤ ⊤ from le_top)) I]
  have hm : Mono (homologyMap
      ((NatTrans.mapHomologicalComplex (sectionsRestriction (show V ≤ ⊤ from le_top))
        (.up ℕ)).app I.cocomplex) 1) := homologyMap_injective _ lift
  refine @mono_comp _ _ _ _ _ _ ?_ _ inferInstance
  refine @mono_comp _ _ _ _ _ _ inferInstance _ ?_
  exact @mono_comp _ _ _ _ _ _ hm _ inferInstance

lemma pullback_element {R : Type u} [CommRing R] {P A B C : ModuleCat.{u} R}
    {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (h : IsPullback p q f g) (a : A) (b : B) (w : f a = g b) :
    ∃ z : P, p z = a ∧ q z = b := by
  let i : ModuleCat.of R R ⟶ A := ModuleCat.ofHom (LinearMap.toSpanSingleton R A a)
  let j : ModuleCat.of R R ⟶ B := ModuleCat.ofHom (LinearMap.toSpanSingleton R B b)
  have e : i ≫ f = j ≫ g := by
    ext
    change f ((1 : R) • a) = g ((1 : R) • b)
    rw [one_smul, one_smul, w]
  obtain ⟨l, hl, hl'⟩ := h.exists_lift i j e
  refine ⟨l (1 : R), ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, hl]
    exact one_smul R a
  · rw [← ConcreteCategory.comp_apply, hl']
    exact one_smul R b

open Opposite
lemma global_hom {M : X.Modules} (a : Γ(M, ⊤)) :
    ∃ t : O X ⟶ M, ∀ U : X.Opens, (sections U).map t (1 : Γ(X,U)) =
      M.val.map (homOfLE (show U ≤ ⊤ from le_top)).op a := by
  let s : M.sections := PresheafOfModules.sectionsMk
    (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op a)
    (by
      intro U V f
      rw [← PresheafOfModules.map_comp_apply]
      rfl)
  refine ⟨M.unitHomEquiv.symm s, fun U => ?_⟩
  change (M.unitHomEquiv (M.unitHomEquiv.symm s)).val (op U) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- A section lifting one over V gives a global lift of one. -/
def SplittingExtends (V : X.Opens) : Prop :=
  ∀ (E : X.Modules) (p : E ⟶ O X) [Epi p], Nonempty (kernel p ≅ O X) →
    (∃ s : Γ(E,V), (sections V).map p s = (1 : Γ(X,V))) →
      ∃ s : Γ(E,⊤), (sections ⊤).map p s = (1 : Γ(X,⊤))

lemma lift_of_extension (V : X.Opens) (H : SplittingExtends V)
    {M N : X.Modules} (p : M ⟶ N) [Epi p] (hp : kernel p ≅ O X)
    (t : O X ⟶ N) (b : Γ(M,V))
    (hb : (sections V).map p b = (sections V).map t (1 : Γ(X,V))) :
    ∃ c : Γ(M,⊤), (sections ⊤).map p c = (sections ⊤).map t (1 : Γ(X,⊤)) := by
  have sq := IsPullback.of_hasPullback t p
  have := isIso_kernel_map_of_isPullback sq
  obtain ⟨s,hs,_⟩ := pullback_element (sq.map (sections V)) _ _ hb.symm
  obtain ⟨z,hz⟩ := H _ (pullback.fst t p)
    ⟨asIso (kernel.map _ _ _ _ sq.w) ≪≫ hp⟩ ⟨s,hs⟩
  refine ⟨(sections ⊤).map (pullback.snd t p) z, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← sq.w, Functor.map_comp,
    ConcreteCategory.comp_apply, hz]

lemma cycle_factor {M N : X.Modules} (d : M ⟶ N) (a : Γ(M,⊤))
    (ha : (sections ⊤).map d a = 0) :
    ∃ t : O X ⟶ kernel d, ∀ U : X.Opens,
      (sections U).map (t ≫ kernel.ι d) (1 : Γ(X,U)) =
        M.val.map (homOfLE (show U ≤ ⊤ from le_top)).op a := by
  obtain ⟨t,ht⟩ := global_hom a
  have ht0 : t ≫ d = 0 := by
    apply N.unitHomEquiv.injective
    apply PresheafOfModules.sections_ext
    intro U
    change (sections U.unop).map d ((sections U.unop).map t (1 : Γ(X,U.unop))) = 0
    rw [ht]
    change d.val.app U (M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op a) = 0
    rw [PresheafOfModules.naturality_apply]
    change N.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op ((sections ⊤).map d a) = 0
    rw [ha, map_zero]
  exact ⟨kernel.lift d t ht0, by rw [kernel.lift_ι]; exact ht⟩

set_option maxHeartbeats 800000 in
lemma injective_of_splitting (V : X.Opens) (H : SplittingExtends V) :
    Function.Injective (((restrictionValue (show V ≤ ⊤ from le_top) 1).app (O X)).hom) := by
  obtain ⟨I⟩ : Nonempty (InjectiveResolution (O X)) := ⟨injectiveResolution _⟩
  apply injective_of_lift V I
  intro a ha h
  obtain ⟨b,hb⟩ := h
  let d := I.cocomplex.d 1 2
  let p := kernel.lift d (I.cocomplex.d 0 1) (I.cocomplex.d_comp_d 0 1 2)
  have hp : p ≫ kernel.ι d = I.cocomplex.d 0 1 := kernel.lift_ι _ _ _
  have : Epi p := (ShortComplex.exact_iff_epi_kernel_lift _).mp (I.exact_succ 0)
  let e : kernel p ≅ O X :=
    (kernelCompMono p (kernel.ι d)).symm ≪≫ kernelIsoOfEq hp ≪≫
      (kernelIsKernel _).conePointUniqueUpToIso I.isLimitKernelFork
  obtain ⟨t,ht⟩ := cycle_factor d a ha
  have hv : (sections V).map p b = (sections V).map t (1 : Γ(X,V)) := by
    apply (ModuleCat.mono_iff_injective ((sections V).map (kernel.ι d))).mp inferInstance
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp, hp, ht, hb]
  obtain ⟨c,hc⟩ := lift_of_extension V H p e t b hv
  refine ⟨c, ?_⟩
  rw [← hp, Functor.map_comp, ConcreteCategory.comp_apply, hc, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ht]
  change (I.cocomplex.X 1).val.presheaf.map (𝟙 (op ⊤)) a = a
  rw [CategoryTheory.Functor.map_id]
  rfl

variable {Y : Scheme.{u}}

lemma descentUnit (f : Y ⟶ X) (hf : ∀ U : X.Opens, IsIso (f.app U)) :
    IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  rw [← isIso_iff_of_reflects_iso _ (Scheme.Modules.toPresheaf X)]
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  have := hf U.unop
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (ConcreteCategory.isIso_iff_bijective (f.app U.unop)).mp (hf U.unop)

lemma descent (f : Y ⟶ X) (hf : ∀ U : X.Opens, IsIso (f.app U))
    {E : X.Modules} (p : E ⟶ O X) [Epi p] (e : kernel p ≅ O X)
    {L : Y.Modules} (q : (Scheme.Modules.pullback f).obj E ⟶ L)
    (hq : IsIso ((Scheme.Modules.pullback f).map (kernel.ι p) ≫ q)) :
    ∃ s : Γ(E,⊤), (sections ⊤).map p s = (1 : Γ(X,⊤)) := by
  let F := Scheme.Modules.pullback f
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let u : O X ⟶ (Scheme.Modules.pushforward f).obj (O Y) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have hu : IsIso u := descentUnit f hf
  let v := (adj.homEquiv _ _).symm u
  let i := F.map (kernel.ι p) ≫ q
  have : IsIso i := hq
  let r := adj.homEquiv _ _ (q ≫ inv i ≫ F.map e.hom ≫ v)
  have hr : kernel.ι p ≫ r = e.hom ≫ u := by
    dsimp only [r]
    rw [← adj.homEquiv_naturality_left, ← Category.assoc]
    change adj.homEquiv _ _ (i ≫ inv i ≫ F.map e.hom ≫ v) = _
    rw [IsIso.hom_inv_id_assoc, adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
  let S := ShortComplex.mk _ _ (kernel.condition p)
  let s := ShortComplex.Splitting.ofExactOfRetraction S (ShortComplex.exact_kernel p)
    (r ≫ inv u ≫ e.inv) (by change kernel.ι p ≫ _ = _; rw [← Category.assoc, hr]; simp; rfl)
    (inferInstanceAs (Epi p))
  refine ⟨(sections ⊤).map s.s (1 : Γ(X,⊤)), ?_⟩
  have hs : s.s ≫ p = 𝟙 _ := s.s_g
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id]
  rfl

/-- It suffices to find a birational model with a quotient which is an
isomorphism on the pulled back kernel. No finiteness of the graph over X
is required for this descent step. -/
theorem injective_of_quotient [IsNoetherian X]
    (hn : Specs.SchemeFoundations.NormalSchemes.isNormal X) (V : X.Opens)
    (geom : ∀ (E : X.Modules) (p : E ⟶ O X) [Epi p], Nonempty (kernel p ≅ O X) →
      (∃ s : Γ(E,V), (sections V).map p s = (1 : Γ(X,V))) →
      ∃ (Z : Scheme.{u}) (g : Z ⟶ X), IsModification g ∧
        ∃ (L : Z.Modules) (q : (Scheme.Modules.pullback g).obj E ⟶ L),
          IsIso ((Scheme.Modules.pullback g).map (kernel.ι p) ≫ q)) :
    Function.Injective (((restrictionValue (show V ≤ ⊤ from le_top) 1).app (O X)).hom) := by
  apply injective_of_splitting
  intro E p hp e s
  obtain ⟨Z,g,hg,L,q,hq⟩ := geom E p e s
  obtain ⟨e⟩ := e
  exact descent g (ExceptionalSet.pushforward g hg hn) p e q hq


open SchemeFoundations.LineBundleSpecs (IsLineBundle sectionMap restrictSection)
open SchemeFoundations.LineBundles (sectionEquiv)
open private isIso_sectionMap_iff isIso_of_locally_app from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private epi_locallySurjective from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

lemma bijective_of_frame {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (f : R → M) (h : ∀ a b : R, f (a * b) = a • f b)
    (b : R) (hb : Function.Bijective (fun a : R => a • f b)) :
    Function.Bijective f := by
  obtain ⟨c,hc⟩ := hb.2 (f 1)
  change c • f b = f 1 at hc
  have eq (r : R) : f r = (r*c) • f b := by rw [mul_smul, hc, ← h, mul_one]
  have e : b*c = 1 := hb.1 ((eq b).symm.trans (one_smul R (f b)).symm)
  constructor
  · intro a d had
    have he : a*c = d*c := hb.1 ((eq a).symm.trans (had.trans (eq d)))
    simpa [mul_assoc, mul_comm c b, e] using congrArg (· * b) he
  · intro m
    obtain ⟨r,hr⟩ := hb.2 m
    exact ⟨r*b, (h r b).trans hr⟩

lemma epi_unit_line {L : X.Modules} (hL : IsLineBundle L)
    (p : O X ⟶ L) [Epi p] : IsIso p := by
  apply isIso_of_locally_app
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := hL x
  let t := (sectionEquiv L U).symm e.inv
  have ht : IsIso (sectionMap t) := by
    change IsIso ((sectionEquiv L U) t)
    rw [Equiv.apply_symm_apply]
    infer_instance
  obtain ⟨W,hWU,⟨b,hb⟩,hxW⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff _).mp (epi_locallySurjective p) U t x hx
  refine ⟨W,hxW, fun V hV => ?_⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let r : Γ(X,V) := X.presheaf.map (homOfLE hV).op b
  have hr : (sections V).map p r = restrictSection (homOfLE (hV.trans hWU)) t := by
    change p.val.app (op V) ((O X).val.map (homOfLE hV).op b) = _
    rw [PresheafOfModules.naturality_apply]
    change p.val.app (op W) b = L.val.map (homOfLE hWU).op t at hb
    rw [hb, ← PresheafOfModules.map_comp_apply]
    rfl
  refine bijective_of_frame (R := Γ(X,V)) (M := Γ(L,V)) ((sections V).map p)
    (fun a b => map_smul ((sections V).map p).hom a b) r ?_
  rw [hr]
  exact (isIso_sectionMap_iff t).mp ht V _

/-- On the vanishing scheme of the map from the kernel line to the
quotient line, the quotient comes from the original quotient O. -/
lemma quotient_trivial {E : X.Modules} (p : E ⟶ O X) [Epi p]
    (F : X.Modules ⥤ Y.Modules) [F.Additive] [PreservesFiniteColimits F]
    (u : F.obj (O X) ≅ O Y) {L : Y.Modules} (hL : IsLineBundle L)
    (q : F.obj E ⟶ L) [Epi q] (h : F.map (kernel.ι p) ≫ q = 0) :
    Nonempty (L ≅ O Y) := by
  let S := ShortComplex.mk _ _ (kernel.condition p)
  have hS : S.Exact := ShortComplex.exact_kernel p
  have hF : (S.map F).Exact :=
    hS.map_of_epi_of_preservesCokernel F (inferInstanceAs (Epi p)) (by infer_instance)
  have : Epi (S.map F).g := inferInstanceAs (Epi (F.map p))
  let a := hF.desc q h
  have ha : (S.map F).g ≫ a = q := hF.g_desc q h
  have : Epi a := by
    have : Epi ((S.map F).g ≫ a) := ha.symm ▸ (inferInstanceAs (Epi q))
    exact epi_of_epi (S.map F).g a
  let b := u.inv ≫ a
  have : Epi b := by unfold b; infer_instance
  have := epi_unit_line hL b
  exact ⟨(asIso b).symm⟩

open SchemeFoundations.LineBundles (internalHomIso homUnitIso pullbackUnitIso pullbackIsLineBundle)
open Specs.SchemeFoundations.ConormalDifferentialSequence (conormal)

set_option maxHeartbeats 800000 in
lemma no_exceptional_zero (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [IsAlgClosed (IsLocalRing.ResidueField A)]
    (hd : ringDimension A = 2) (f : Y ⟶ Spec A) (hf : IsNormalModification f)
    (g : Y ⟶ X) {E : X.Modules} (p : E ⟶ O X) [Epi p]
    {L : Y.Modules} (hL : IsLineBundle L)
    (q : (Scheme.Modules.pullback g).obj E ⟶ L) [Epi q]
    (D : EffectiveCartier Y) (hne : Nonempty D.val.subscheme)
    (hs : ∀ x ∈ D.val.support, f x = IsLocalRing.closedPoint A)
    (hz : (Scheme.Modules.pullback D.val.subschemeι).map
      ((Scheme.Modules.pullback g).map (kernel.ι p) ≫ q) = 0)
    (hc : conormal D.val.subschemeι ≅ dual
      ((Scheme.Modules.pullback D.val.subschemeι).obj L)) : False := by
  let i := D.val.subschemeι
  let F := Scheme.Modules.pullback g
  let G := Scheme.Modules.pullback i
  let u := G.mapIso (pullbackUnitIso g) ≪≫ pullbackUnitIso i
  have hz' : (F ⋙ G).map (kernel.ι p) ≫ G.map q = 0 := by
    change G.map (F.map (kernel.ι p)) ≫ G.map q = 0
    rw [← Functor.map_comp]
    exact hz
  obtain ⟨e⟩ := quotient_trivial p (F ⋙ G) u (pullbackIsLineBundle i L hL) (G.map q) hz'
  apply ExceptionalConormal.obstruction A hd f hf D hne hs
  exact ⟨hc ≪≫ internalHomIso e (Iso.refl _) ≪≫ homUnitIso _⟩

open private comparison canonical from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps
open private idealModuleIsoKernelSheaf from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
open Specs.GeoVolumeTwo.LineMaps (RegularSection Defines)

lemma conormal_of_section (L : LineBundle Y) (s : RegularSection Y)
    (e : s.M.val ≅ dual L.val) (D : EffectiveCartier Y) (h : Defines s D) :
    Nonempty (conormal D.val.subschemeι ≅ dual
      ((Scheme.Modules.pullback D.val.subschemeι).obj L.val)) := by
  obtain ⟨a,_⟩ := SchemeFoundations.SmoothCenterBlowupCharts.idealRestrictionIsoConormal D.val
  obtain ⟨b,_⟩ := comparison h
  obtain ⟨c⟩ := (LineMaps.powers D.val.subschemeι L 0).2
  exact ⟨a.symm ≪≫ (Scheme.Modules.pullback D.val.subschemeι).mapIso
    (idealModuleIsoKernelSheaf D.val ≪≫ b.symm ≪≫ e) ≪≫ c⟩

open SchemeFoundations.LineBundleSpecs (IsLineBundle tensorSection)
open SchemeFoundations.LineBundles (tensorMap tensorIso tensorMap_section tensor_hom_ext
  tensorUnitLeft tensorUnitRight pullbackTensorHom isIso_pullbackTensorHom
  pullbackIsLineBundle unitIsLineBundle dualIsLineBundle dualEvaluation)
open private tensorUnitLeft_section pullbackTensorHom_naturality
  isIso_app_of_restrictIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private line_map_stalk_injective from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
local notation "pb" => Scheme.Modules.pullback

section
variable {M N T : X.Modules} (a : M ⟶ N)

lemma pb_iso_iff (U : X.Opens) :
    IsIso ((pb U.ι).map a) ↔ ∀ V : X.Opens, V ≤ U → IsIso (a.app V) := by
  let α := (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom
  rw [← isIso_comp_left_iff (α.app _), ← α.naturality, isIso_comp_right_iff]
  constructor
  · exact fun h V hv => isIso_app_of_restrictIso a hv h
  · intro h
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    exact fun W => h _ (U.ι_image_le W)

def removeTrivial (e : T ≅ O X) (M : X.Modules) :
    tensor T M ≅ M := tensorIso e (Iso.refl M) ≪≫ tensorUnitLeft M

lemma removeTrivial_naturality (e : T ≅ O X) :
    tensorMap (𝟙 T) a ≫ (removeTrivial e N).hom = (removeTrivial e M).hom ≫ a := by
  apply tensor_hom_ext
  intro U t m
  change ((tensorMap (𝟙 T) a ≫ tensorMap e.hom (𝟙 N) ≫ (tensorUnitLeft N).hom).app U
    (tensorSection T M U t m)) = ((tensorMap e.hom (𝟙 M) ≫ (tensorUnitLeft M).hom ≫ a).app U
    (tensorSection T M U t m))
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, tensorMap_section,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  erw [tensorUnitLeft_section, tensorUnitLeft_section, Scheme.Modules.Hom.app_smul]

lemma tensor_iso_on (hT : IsLineBundle T) (hM : IsLineBundle M) (hN : IsLineBundle N)
    (f : Y ⟶ X) :
    IsIso ((pb f).map (tensorMap (𝟙 T) a)) ↔
      IsIso (tensorMap (𝟙 ((pb f).obj T)) ((pb f).map a)) := by
  have := isIso_pullbackTensorHom f hT hM
  have := isIso_pullbackTensorHom f hT hN
  rw [← isIso_comp_right_iff _ (pullbackTensorHom f T N), pullbackTensorHom_naturality,
    isIso_comp_left_iff, CategoryTheory.Functor.map_id]

lemma tensor_reflect_iso (hT : IsLineBundle T) (hM : IsLineBundle M) (hN : IsLineBundle N)
    (h : IsIso (tensorMap (𝟙 T) a)) : IsIso a := by
  apply isIso_of_locally_app
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := hT x
  let d := (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app T ≪≫ e
  have ht := (tensor_iso_on a hT hM hN U.ι).mp (by infer_instance)
  refine ⟨U, hx, (pb_iso_iff a U).mp ?_⟩
  rw [← isIso_comp_left_iff (removeTrivial d _).hom, ← removeTrivial_naturality]
  infer_instance

lemma tensor_zero_on (hT : IsLineBundle T) (hM : IsLineBundle M)
    (f : Y ⟶ X) (h : (pb f).map (tensorMap (𝟙 T) a) = 0) :
    tensorMap (𝟙 ((pb f).obj T)) ((pb f).map a) = 0 := by
  have := isIso_pullbackTensorHom f hT hM
  rw [← cancel_epi (pullbackTensorHom f T M), comp_zero, ← (pb f).map_id T,
    ← pullbackTensorHom_naturality, h, zero_comp]

lemma zero_of_local (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ (pb U.ι).map a = 0) : a = 0 := by
  apply Scheme.Modules.hom_ext
  intro V
  choose U hx hu using h
  let W (x : V) := U x.val ⊓ V
  let j (x : V) : W x ⟶ V := homOfLE inf_le_right
  have cov : V ≤ iSup W := fun x hV => (le_iSup W (⟨x,hV⟩ : V)) ⟨hx x,hV⟩
  ext s
  apply (show TopCat.Sheaf Ab X from ⟨N.presheaf, N.isSheaf⟩).eq_of_locally_eq' W V j cov
  intro x
  let i := (U x.val).ι
  let e := Scheme.Modules.restrictFunctorIsoPullback i
  have hr : (Scheme.Modules.restrictFunctor i).map a = 0 := by
    rw [← cancel_mono (e.hom.app N), e.hom.naturality, hu, comp_zero, zero_comp]
  have hw : a.app (i ''ᵁ (i ⁻¹ᵁ V)) = 0 :=
    congrArg (fun z => Scheme.Modules.Hom.app z (i ⁻¹ᵁ V)) hr
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, show i.opensRange = U x.val by simp [i]] at hw
  change N.presheaf.map (j x).op (a.app V s) = N.presheaf.map (j x).op 0
  have eq : a.app V ≫ N.presheaf.map (j x).op = M.presheaf.map (j x).op ≫ a.app (W x) :=
    (a.mapPresheaf.naturality (j x).op).symm
  rw [← ConcreteCategory.comp_apply, eq, map_zero]
  change (M.presheaf.map (j x).op ≫ a.app (W x)) s = 0
  rw [show a.app (W x) = 0 from hw, comp_zero]
  rfl

lemma tensor_reflect_zero (hT : IsLineBundle T) (hM : IsLineBundle M)
    (h : tensorMap (𝟙 T) a = 0) : a = 0 := by
  apply zero_of_local
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := hT x
  let d := (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app T ≪≫ e
  have ht := tensor_zero_on a hT hM U.ι (by rw [h, Functor.map_zero])
  refine ⟨U,hx,?_⟩
  rw [← cancel_epi (removeTrivial d _).hom, ← removeTrivial_naturality, ht, comp_zero, zero_comp]

lemma line_inj [IsIntegral X] (hM : IsLineBundle M) (hN : IsLineBundle N)
    (U : X.Opens) (hne : Nonempty U) (h : IsIso ((pb U.ι).map a)) (V : X.Opens) :
    Function.Injective (a.app V) := by
  have hx : genericPoint X ∈ U := (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr
    (by simpa using hne)
  let x : U.toScheme := ⟨genericPoint X, hx⟩
  let e := Scheme.Modules.restrictStalkNatIso U.ι x
  have hr : IsIso ((Scheme.Modules.restrictFunctor U.ι).map a) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    exact fun W => (pb_iso_iff a U).mp h _ (U.ι_image_le W)
  have hg : IsIso ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} (U.ι x)).map a) := by
    rw [← isIso_comp_left_iff (e.hom.app M), ← e.hom.naturality]
    have : IsIso ((Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.toPresheaf _ ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} x).map a) :=
      Functor.map_isIso (Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x)
        ((Scheme.Modules.restrictFunctor U.ι).map a)
    infer_instance
  have hi := line_map_stalk_injective a hM hN (ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (U.ι x)).map a)).1
  exact TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
    (F := (SheafOfModules.toSheaf X.ringCatSheaf).obj M) a.mapPresheaf V (fun x _ => hi x)
end

open Specs.GeoVolumeTwo.LineMaps (RegularSection Defines)

open private isIso_of_affineSections from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PolynomialTensorSheafCoproduct
open SchemeFoundations.LineBundles (pullbackUnitIso)

lemma eval_zero {s : RegularSection X} {D : EffectiveCartier X} (h : Defines s D) :
    (pb D.val.subschemeι).map s.eval = 0 := by
  let i := D.val.subschemeι
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  let u : O X ⟶ (Scheme.Modules.pushforward i).obj (O D.val.subscheme) :=
    SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
  have hu : adj.homEquiv _ _ (pullbackUnitIso i).hom = u :=
    (adj.homEquiv _ _).apply_symm_apply u
  rw [← cancel_mono (pullbackUnitIso i).hom, zero_comp]
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, hu, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  obtain ⟨e,he⟩ := comparison h
  rw [← he, Category.assoc]
  suffices (canonical D).eval ≫ u = 0 by rw [this, comp_zero]
  apply Scheme.Modules.hom_ext
  intro V
  ext m
  change (i.app V).hom m.val = 0
  have hm : m.val ∈ RingHom.ker (i.app V).hom ^ 1 := m.property
  rw [pow_one] at hm
  exact hm

lemma nonempty_of_not_iso {s : RegularSection X} {D : EffectiveCartier X} (h : Defines s D)
    (hn : ¬ IsIso s.eval) : Nonempty D.val.subscheme := by
  by_contra! he
  have ht : D.val = ⊤ := by
    rw [← D.val.ker_subschemeι, Scheme.Hom.ker_eq_top_iff_isEmpty]
    exact he
  apply hn
  apply isIso_of_affineSections
  intro V hV
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨s.inj _, fun y => (h ⟨V,hV⟩ y).mp ?_⟩
  rw [ht]
  trivial

lemma support_away {s : RegularSection X} {D : EffectiveCartier X} (h : Defines s D)
    (U : X.Opens) (hi : IsIso ((pb U.ι).map s.eval)) :
    ∀ z ∈ D.val.support, z ∉ U := by
  intro z hz hu
  obtain ⟨_,⟨V,hV,rfl⟩,hx,hvu⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hu U.isOpen
  let W : X.affineOpens := ⟨V,hV⟩
  have := (pb_iso_iff s.eval U).mp hi V hvu
  have h1 : (1 : Γ(X,V)) ∈ D.val.ideal W :=
    (h W _).mpr ((ConcreteCategory.bijective_of_isIso (s.eval.app V)).2 _)
  obtain ⟨p,hp⟩ := hV.range_fromSpec.ge (show z ∈ (V : Set X) from hx)
  have hle := (ExceptionalConormal.chartSupport D.val W p).mp (hp.symm ▸ hz)
  exact p.isPrime.ne_top (eq_top_iff.mpr (fun r _ => by simpa using p.asIdeal.mul_mem_left r (hle h1)))

open SchemeFoundations.LineBundles (tensorIsLineBundle)

/-- A generically invertible line map which fails to be an isomorphism
defines a nonempty effective Cartier divisor on its noninvertibility locus. -/
theorem zeros (Z : Scheme.{u}) [IsIntegral Z] (U : Z.Opens) (hne : Nonempty U)
    (M : Z.Modules) (hm : Nonempty (M ≅ O Z)) (L : LineBundle Z) (a : M ⟶ L.val)
    (hi : ∀ W : Z.Opens, W ≤ U → IsIso ((sections W).map a)) (hn : ¬ IsIso a) :
    ∃ (s : RegularSection Z) (D : EffectiveCartier Z), Nonempty (s.M.val ≅ dual L.val) ∧
      Defines s D ∧ Nonempty D.val.subscheme ∧ (∀ z ∈ D.val.support, z ∉ U) ∧
      (pb D.val.subschemeι).map a = 0 := by
  obtain ⟨e⟩ := hm
  have hM : IsLineBundle M := fun x =>
    ⟨⊤,trivial,⟨(Scheme.Modules.restrictFunctor _).mapIso e ≪≫
      Scheme.Modules.restrictUnitIso (⊤ : Z.Opens).ι⟩⟩
  have hT : IsLineBundle (dual L.val) := dualIsLineBundle _ _ L.property
  have hu : IsIso ((pb U.ι).map a) := by
    apply (pb_iso_iff a U).mpr
    intro W hw
    have := hi W hw
    exact (forget₂ (ModuleCat.{u} Γ(Z,W)) Ab).map_isIso
      ((sections W).map a)
  obtain ⟨v,_,hv⟩ := dualEvaluation _ _ L.property
  let b := tensorMap (𝟙 (dual L.val)) a
  have hb : IsIso ((pb U.ι).map b) := by
    apply (tensor_iso_on a hT hM L.property U.ι).mpr
    exact (tensorIso (Iso.refl _) (asIso ((pb U.ι).map a))).isIso_hom
  have hbv : IsIso ((pb U.ι).map (b ≫ v)) := by
    rw [Functor.map_comp]
    infer_instance
  let N : LineBundle Z := ⟨tensor (dual L.val) M, tensorIsLineBundle _ _ _ hT hM⟩
  let s : RegularSection Z := ⟨N,b ≫ v,line_inj _ N.property (unitIsLineBundle Z) U hne hbv⟩
  have hs : ¬ IsIso s.eval := by
    change ¬ IsIso (b ≫ v)
    rw [isIso_comp_right_iff]
    exact fun h => hn (tensor_reflect_iso a hT hM L.property h)
  obtain ⟨D,hD,_⟩ := (LineMaps.cartier Z).1 s
  refine ⟨s,D,⟨tensorIso (Iso.refl _) e ≪≫ tensorUnitRight _⟩,hD,
    nonempty_of_not_iso hD hs,support_away hD U hbv,?_⟩
  let i := D.val.subschemeι
  have hz : (pb i).map b = 0 := by
    rw [← cancel_mono ((pb i).map v), zero_comp, ← Functor.map_comp]
    exact eval_zero hD
  exact tensor_reflect_zero _ (pullbackIsLineBundle i _ hT) (pullbackIsLineBundle i M hM)
    (tensor_zero_on a hT hM i hz)

open IsLocalRing

set_option maxHeartbeats 800000 in
/-- It suffices to construct a graph model with a quotient agreeing with
the splitting over the puncture. -/
theorem injective_of_graph (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)]
    (hd : ringDimension A = 2) (f : X ⟶ Spec A) (hf : IsNormalModification f)
    (V : X.Opens) (hv : ∀ x : X, x ∉ V → f x = closedPoint A)
    (graph : ∀ (E : X.Modules) (p : E ⟶ O X) [Epi p], Nonempty (kernel p ≅ O X) →
      (∃ s : Γ(E,V), (sections V).map p s = (1 : Γ(X,V))) →
      ∃ (Z : Scheme.{u}) (g : Z ⟶ X), IsModification g ∧ IsNormalModification (g ≫ f) ∧
        ∃ (L : LineBundle Z) (q : (Scheme.Modules.pullback g).obj E ⟶ L.val),
          Epi q ∧ Nonempty (g ⁻¹ᵁ V) ∧
          ∀ U : Z.Opens, U ≤ g ⁻¹ᵁ V →
            IsIso ((sections U).map ((Scheme.Modules.pullback g).map (kernel.ι p) ≫ q))) :
    Function.Injective (((restrictionValue (show V ≤ ⊤ from le_top) 1).app (O X)).hom) := by
  have : IsProper f := hf.1.2.2.1
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  apply injective_of_quotient hf.2 V
  intro E p hp e hs
  obtain ⟨Z,g,hg,hn,L,q,hq,hne,hi⟩ := graph E p e hs
  refine ⟨Z,g,hg,L.val,q,?_⟩
  by_contra h
  have : IsIntegral Z := hg.2.1
  obtain ⟨e⟩ := e
  obtain ⟨s,D,⟨b⟩,hdD,hD,hsub,hz⟩ :=
    zeros Z _ hne _ ⟨(Scheme.Modules.pullback g).mapIso e ≪≫ pullbackUnitIso g⟩ L _ hi h
  obtain ⟨c⟩ := conormal_of_section L s b D hdD
  exact no_exceptional_zero A hd _ hn g p L.property q D hD
    (fun z hz' => hv (g z) (hsub z hz')) hz c

end GeoVolumeTwo.Puncture

open TopologicalSpace
open Opposite
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes
open SchemeFoundations.NormalizationAffineComparison
namespace GeoVolumeTwo.Puncture
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X Y Z P : Scheme.{u}}

lemma mod_comp (g : Y ⟶ X) (f : X ⟶ Z) (hg : IsModification g) (hf : IsModification f) :
    IsModification (g ≫ f) := by
  obtain ⟨_,hy,hgp,⟨b,hb⟩⟩ := hg
  obtain ⟨hz,_,hfp,hbf⟩ := hf
  refine ⟨hz,hy,inferInstance,Scheme.BirationalOver.trans ⟨b,?_⟩ hbf⟩
  unfold Scheme.PartialIso.IsOver at *
  rw [Category.comp_id] at hb
  rw [← Category.assoc,hb,Category.assoc]

/-- The graph closure still agrees with the section above its domain. -/
lemma graph_eq (p : P ⟶ X) [IsSeparated p] (U : X.Opens)
    (k : U.toScheme ⟶ P) [QuasiCompact k] [IsIntegral k.image] (hk : k ≫ p = U.ι)
    (l : Y ⟶ k.image) (t : Y ⟶ U.toScheme) (w : l ≫ k.imageι ≫ p = t ≫ U.ι) :
    l ≫ k.imageι = t ≫ k := by
  let r := k.imageι ≫ p
  have hr : k.toImage ≫ r = U.ι := by simp [r,hk]
  let V := r ⁻¹ᵁ U
  have hv : Set.range k.toImage ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨a,rfl⟩
    change (k.toImage ≫ r) a ∈ U
    rw [hr]
    exact a.prop
  let d := IsOpenImmersion.lift V.ι k.toImage hv
  have hd : d ≫ V.ι = k.toImage := IsOpenImmersion.lift_fac _ _ _
  have : IsDominant (d ≫ V.ι) := hd.symm ▸ inferInstanceAs (IsDominant k.toImage)
  have : IsDominant d := IsDominant.of_comp_of_isOpenImmersion d V.ι
  have he : d ≫ (r ∣_ U) = 𝟙 _ := by
    rw [← cancel_mono U.ι,Category.assoc,morphismRestrict_ι,Category.id_comp,
      ← Category.assoc,hd,hr]
  have hz : V.ι ≫ k.imageι = (r ∣_ U) ≫ k := by
    apply ext_of_isDominant_of_isSeparated p _ d
    · rw [← Category.assoc, hd, k.toImage_imageι, ← Category.assoc, he, Category.id_comp]
    · rw [Category.assoc, Category.assoc, hk, morphismRestrict_ι]
  have hl : Set.range l ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨y,rfl⟩
    change (l ≫ k.imageι ≫ p) y ∈ U
    rw [w]
    exact (t y).prop
  let m := IsOpenImmersion.lift V.ι l hl
  have hm : m ≫ V.ι = l := IsOpenImmersion.lift_fac _ _ _
  have ht : m ≫ (r ∣_ U) = t := by
    rw [← cancel_mono U.ι,Category.assoc,morphismRestrict_ι,← Category.assoc,hm]
    exact w
  rw [← hm,Category.assoc,hz,← Category.assoc,ht]

lemma normalization_mod [IsIntegral Y] (r : Y ⟶ X) (hn : isNormal X)
    (U : X.Opens) (k : U.toScheme ⟶ Y) [IsOpenImmersion k] [Nonempty U]
    (hk : k ≫ r = U.ι) [IsFinite (fromNormalization Y)] :
    IsNormalModification (fromNormalization Y) := by
  let ν := fromNormalization Y
  let V := k.opensRange
  have : IsIntegral (normalization Y) := integral_normalization Y
  have hV : (V : Set Y) ⊆ normalLocus Y := by
    rintro _ ⟨x,rfl⟩
    have hi : IsOpenImmersion (k ≫ r) := hk.symm ▸ inferInstanceAs (IsOpenImmersion U.ι)
    have : IsIso (r.stalkMap (k x)) := by
      have h : IsIso ((k ≫ r).stalkMap x) := inferInstance
      rw [Scheme.Hom.stalkMap_comp, isIso_comp_right_iff] at h
      exact h
    have := (hn (r (k x))).2
    exact ⟨inferInstance, IsIntegrallyClosed.of_equiv (asIso (r.stalkMap (k x))).commRingCatIsoToRingEquiv⟩
  have : IsIso (ν ∣_ V) := Normalization.normalOpen Y V hV
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  obtain ⟨y,hy⟩ := surjective_fromNormalization Y (k x)
  have hv : k x ∈ V := ⟨x,rfl⟩
  have hw : y ∈ ν ⁻¹ᵁ V := by change ν y ∈ V; rw [show ν y = k x from hy]; exact hv
  refine ⟨⟨inferInstance,inferInstance,inferInstance,
    ⟨⟨_, (ν ⁻¹ᵁ V).2.dense ⟨y,hw⟩, V,V.2.dense ⟨_,hv⟩,asIso (ν ∣_ V)⟩,?_⟩⟩,
      normal_normalization Y⟩
  change (ν ∣_ V) ≫ V.ι ≫ 𝟙 Y = _
  rw [Category.comp_id]
  exact morphismRestrict_ι ν V

/-- Normalize the schematic image of a section over a dense open. -/
lemma graph_model [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ Z) (hf : IsNormalModification f) (hZ : HasFiniteSurfaceModels Z)
    (p : P ⟶ X) [IsProper p] (U : X.Opens) [Nonempty U]
    (k : U.toScheme ⟶ P) (hk : k ≫ p = U.ι) :
    ∃ (T : Scheme.{u}) (l : T ⟶ P), IsModification (l ≫ p) ∧
      IsNormalModification ((l ≫ p) ≫ f) ∧ Nonempty ((l ≫ p) ⁻¹ᵁ U) ∧
      ∃ t : ((l ≫ p) ⁻¹ᵁ U).toScheme ⟶ U.toScheme,
        ((l ≫ p) ⁻¹ᵁ U).ι ≫ l = t ≫ k := by
  have : IsIntegral X := hf.1.2.1
  have : IsImmersion (k ≫ p) := hk.symm ▸ inferInstanceAs (IsImmersion U.ι)
  have : IsImmersion k := IsImmersion.of_comp k p
  have : NoetherianSpace U.toScheme := inferInstanceAs (NoetherianSpace (U : Set X))
  have : IsIntegral k.image := (SchemeFoundations.MovingProjectionResidualCycle.integralImage k).1
  let r := k.imageι ≫ p
  have hr : k.toImage ≫ r = U.ι := by simp [r,hk]
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  have hm : IsModification r := by
    refine ⟨inferInstance,inferInstance,by unfold r; infer_instance,?_⟩
    exact (k.toImage.birationalOver r U.ι hr).symm.trans
      (by simpa using Scheme.Opens.birationalOver_of_dense (U := U) (𝟙 X) (U.2.dense ⟨x.val,x.prop⟩))
  have : IsFinite (fromNormalization k.image) :=
    (hZ k.image (r ≫ f) (mod_comp _ _ hm hf.1)).2
  have hn := normalization_mod r hf.2 U k.toImage hr
  let ν := fromNormalization k.image
  let l := ν ≫ k.imageι
  let g := l ≫ p
  have hg : IsModification g := by
    change IsModification ((ν ≫ k.imageι) ≫ p)
    rw [Category.assoc]
    exact mod_comp _ _ hn.1 hm
  obtain ⟨y,hy⟩ := surjective_fromNormalization k.image (k.toImage x)
  have hy' : g y = U.ι x := by
    change r (ν y) = _
    rw [show ν y = _ from hy]
    exact congrArg (fun u : U.toScheme ⟶ X => u x) hr
  refine ⟨_,l,hg,⟨mod_comp _ _ hg hf.1,hn.2⟩,⟨⟨y,?_⟩⟩,g ∣_ U,?_⟩
  · change g y ∈ U
    rw [hy']
    exact x.prop
  · change (g ⁻¹ᵁ U).ι ≫ ν ≫ k.imageι = _
    rw [← Category.assoc]
    apply graph_eq p U k hk
    rw [Category.assoc, morphismRestrict_ι]
    simp [g,l]

open SchemeFoundations.LineBundleSpecs (sectionMap restrictSection)
open private restrictFiniteLimits from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private sectionMap_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private exists_local_lift freeProductIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DeterminantExactSequence

variable {E : X.Modules}
local notation "pb" => Scheme.Modules.pullback

def freeTwo (X : Scheme.{u}) : O X ⊞ O X ≅ Specs.GeoVolumeTwo.ProjBundle.Free X 2 := by
  let F := fun _ : ULift.{u} (Fin 2) => O X
  let a : O X ⊞ O X ≅ ∏ᶜ F :=
    { hom := Pi.lift (fun i => if i.down = 0 then biprod.fst else biprod.snd)
      inv := biprod.lift (Pi.π F ⟨0⟩) (Pi.π F ⟨1⟩)
      hom_inv_id := by apply biprod.hom_ext <;> simp only [Category.assoc,biprod.lift_fst,biprod.lift_snd, Category.id_comp] <;> simp
      inv_hom_id := by
        apply Pi.hom_ext
        rintro ⟨i⟩
        fin_cases i <;> simp <;> first | exact biprod.lift_fst .. | exact biprod.lift_snd .. }
  exact a ≪≫ (freeProductIso X 2).symm

lemma restrict_split (p : E ⟶ O X) (U : X.Opens) (s : Γ(E,U))
    (hs : (sections U).map p s = (1 : Γ(X,U))) :
    ∃ t : (pb U.ι).obj (O X) ⟶ (pb U.ι).obj E, t ≫ (pb U.ι).map p = 𝟙 _ := by
  let R := Scheme.Modules.restrictFunctor U.ι
  let e := Scheme.Modules.restrictFunctorIsoPullback U.ι
  let a := (Scheme.Modules.restrictUnitIso U.ι).hom ≫ sectionMap s
  have he : a ≫ R.map p = 𝟙 _ := by
    apply Scheme.Modules.hom_ext
    intro W
    ext r
    let i := homOfLE (U.ι_image_le W)
    let v : Γ(X,U.ι ''ᵁ W) := r
    change p.app _ ((E.restrictAppIso U.ι W).hom
      ((sectionMap s).app W ((U.ι.appIso W).hom v))) = v
    rw [sectionMap_app, Scheme.Modules.Hom.app_smul]
    have hr : p.app _ (restrictSection i s) = (1 : Γ(X,U.ι ''ᵁ W)) := by
      change p.val.app (op (U.ι ''ᵁ W)) (E.val.map i.op s) = _
      rw [PresheafOfModules.naturality_apply]
      change X.presheaf.map i.op ((sections U).map p s) = _
      rw [hs,map_one]
    rw [hr, ← ConcreteCategory.comp_apply, Iso.hom_inv_id]
    exact mul_one v
  refine ⟨e.inv.app _ ≫ a ≫ e.hom.app _, ?_⟩
  rw [Category.assoc, Category.assoc, ← e.hom.naturality, ← Category.assoc a, he,
    Category.id_comp, Iso.inv_hom_id_app]

lemma extension_split (p : E ⟶ O X) [Epi p] (U : X.Opens) (s : Γ(E,U))
    (hs : (sections U).map p s = (1 : Γ(X,U))) :
    Nonempty ((ShortComplex.mk _ _ (kernel.condition p)).map (pb U.ι)).Splitting := by
  let S := ShortComplex.mk _ _ (kernel.condition p)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel p, mono_f := inferInstance, epi_g := inferInstance }
  have := restrictFiniteLimits U.ι
  have : PreservesFiniteLimits (pb U.ι) :=
    preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback U.ι)
  have h := hS.map_of_exact (pb U.ι)
  obtain ⟨t,ht⟩ := restrict_split p U s hs
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ h.exact t ht h.mono_f⟩

lemma extension_frame (p : E ⟶ O X) [Epi p] (e : kernel p ≅ O X) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty ((pb U.ι).obj E ≅ Specs.GeoVolumeTwo.ProjBundle.Free U.toScheme 2) := by
  obtain ⟨U,i,hx,s,hs⟩ := exists_local_lift p ⊤ (1 : Γ(X,⊤)) x trivial
  have he : (sections U).map p s = (1 : Γ(X,U)) :=
    hs.trans (map_one (X.presheaf.map (homOfLE i).op).hom)
  obtain ⟨t⟩ := extension_split p U s he
  let u := SchemeFoundations.LineBundles.pullbackUnitIso U.ι
  exact ⟨U,hx,⟨t.isoBinaryBiproduct ≪≫ biprod.mapIso ((pb U.ι).mapIso e ≪≫ u) u ≪≫ freeTwo _⟩⟩

open Specs.GeoVolumeTwo.ProjBundle

lemma proper_model (p : E ⟶ O X) [Epi p] (e : kernel p ≅ O X) (M : Model E) :
    IsProper M.space.hom := by
  have hf : IsFiniteLocallyFree E := by
    intro x
    obtain ⟨U,hx,⟨b⟩⟩ := extension_frame p e x
    exact ⟨U,hx,2,⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app E ≪≫ b⟩⟩
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsProper)
  intro x
  obtain ⟨U,hx,⟨b⟩⟩ := extension_frame p e x
  refine ⟨U,hx,?_⟩
  obtain ⟨N,⟨g,hg,_⟩,_,h⟩ := ProjBundle.frameTransition M hf U.ι
  obtain ⟨C⟩ := LineMaps.projective.1 U.toScheme 1
  obtain ⟨a,_⟩ := h 1 b.symm b.symm C
  let d := (isPullback_morphismRestrict M.space.hom U).isoIsPullback _ _ hg.flip
  have hd : d.hom ≫ N.space.hom = M.space.hom ∣_ U :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have : IsProper (projectiveSpace U.toScheme 1).hom :=
    SchemeFoundations.ProperProjectiveSpace.isProper _ _
  have : IsIso a.hom.left := (Over.forget _).map_isIso a.hom
  rw [← hd, ← Over.w a.hom]
  infer_instance

lemma section_quotient (p : E ⟶ O X) [Epi p] (e : kernel p ≅ O X) (M : Model E)
    (V : X.Opens) (s : Γ(E,V)) (hs : (sections V).map p s = (1 : Γ(X,V))) :
    ∃ k : V.toScheme ⟶ M.space.left, k ≫ M.space.hom = V.ι ∧
      IsIso ((pb k).map ((pb M.space.hom).map (kernel.ι p) ≫ M.quotient.q)) := by
  obtain ⟨t⟩ := extension_split p V s hs
  let d := (pb V.ι).mapIso e ≪≫ SchemeFoundations.LineBundles.pullbackUnitIso V.ι
  let A : QuotLine ((pb V.ι).obj E) :=
    ⟨⟨O V.toScheme,SchemeFoundations.LineBundles.unitIsLineBundle _⟩,
      t.r ≫ d.hom,by have := epi_of_epi_fac t.f_r; infer_instance⟩
  obtain ⟨k,⟨b,hb⟩,_⟩ := M.universal (Over.mk V.ι) A
  refine ⟨k.left, Over.w k,?_⟩
  let α := Scheme.Modules.pullbackCongr (Over.w k).symm ≪≫ (Scheme.Modules.pullbackComp k.left M.space.hom).symm
  have h : IsIso ((pb V.ι).map (kernel.ι p) ≫ A.q) := by
    change IsIso ((pb V.ι).map (kernel.ι p) ≫ t.r ≫ d.hom)
    have he : (pb V.ι).map (kernel.ι p) ≫ t.r = 𝟙 _ := t.f_r
    rw [← Category.assoc, he, Category.id_comp]
    infer_instance
  rw [← hb] at h
  change IsIso (((pb (Over.mk V.ι).hom).map (kernel.ι p)) ≫ α.hom.app E ≫
    (pb k.left).map M.quotient.q ≫ b.hom) at h
  rw [← Category.assoc, α.hom.naturality, Category.assoc, isIso_comp_left_iff,
    ← Category.assoc, isIso_comp_right_iff] at h
  rw [Functor.map_comp]
  exact h

lemma pull_iso_composite (i : Z ⟶ Y) (l : Y ⟶ X)
    {M N : X.Modules} (a : M ⟶ N) :
    IsIso ((pb i).map ((pb l).map a)) ↔ IsIso ((pb (i ≫ l)).map a) := by
  let α := (Scheme.Modules.pullbackComp i l).hom
  change IsIso (((pb l) ⋙ (pb i)).map a) ↔ _
  rw [← isIso_comp_right_iff _ (α.app N), α.naturality, isIso_comp_left_iff]

lemma extension_graph [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ Z) (hf : IsNormalModification f) (hZ : HasFiniteSurfaceModels Z)
    (V : X.Opens) [Nonempty V] (E : X.Modules) (p : E ⟶ O X) [Epi p]
    (he : Nonempty (kernel p ≅ O X))
    (hs : ∃ s : Γ(E,V), (sections V).map p s = (1 : Γ(X,V))) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ X), IsModification g ∧ IsNormalModification (g ≫ f) ∧
      ∃ (L : LineBundle Y) (q : (pb g).obj E ⟶ L.val),
        Epi q ∧ Nonempty (g ⁻¹ᵁ V) ∧
        ∀ U : Y.Opens, U ≤ g ⁻¹ᵁ V →
          IsIso ((sections U).map ((pb g).map (kernel.ι p) ≫ q)) := by
  obtain ⟨e⟩ := he
  obtain ⟨s,hs⟩ := hs
  have hE : IsFiniteLocallyFree E := by
    intro x
    obtain ⟨U,hx,⟨b⟩⟩ := extension_frame p e x
    exact ⟨U,hx,2,⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app E ≪≫ b⟩⟩
  obtain ⟨M⟩ := ProjBundle.existence E hE
  have := proper_model p e M
  obtain ⟨k,hk,hi⟩ := section_quotient p e M V s hs
  obtain ⟨Y,l,hg,hn,hne,t,ht⟩ := graph_model f hf hZ M.space.hom V k hk
  let g := l ≫ M.space.hom
  let L : LineBundle Y := ⟨(pb l).obj M.quotient.L.val,
    SchemeFoundations.LineBundles.pullbackIsLineBundle l _ M.quotient.L.property⟩
  let α := (Scheme.Modules.pullbackComp l M.space.hom).inv
  let q : (pb g).obj E ⟶ L.val := α.app E ≫ (pb l).map M.quotient.q
  have : Epi M.quotient.q := M.quotient.epi
  refine ⟨Y,g,hg,hn,L,q,by unfold q; infer_instance,hne,?_⟩
  let a := (pb M.space.hom).map (kernel.ι p) ≫ M.quotient.q
  let W := g ⁻¹ᵁ V
  have ha : IsIso ((pb W.ι).map ((pb l).map a)) := by
    rw [pull_iso_composite, ht, ← pull_iso_composite]
    exact (pb t).map_isIso ((pb k).map a)
  have heq : (pb g).map (kernel.ι p) ≫ q = α.app _ ≫ (pb l).map a := by
    unfold q a
    rw [← Category.assoc, α.naturality, Category.assoc, Functor.map_comp]
    rfl
  have hw : IsIso ((pb W.ι).map ((pb g).map (kernel.ι p) ≫ q)) := by
    rw [heq, Functor.map_comp]
    infer_instance
  intro U hU
  have hu := (pb_iso_iff _ W).mp hw U hU
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (ConcreteCategory.isIso_iff_bijective (Scheme.Modules.Hom.app
    ((pb g).map (kernel.ι p) ≫ q) U)).mp hu

open IsLocalRing
open private orderDim from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet

/-- Restriction to the complement of the closed fibre detects first cohomology
classes of the structure sheaf on any normal modification in SUR-A06. -/
theorem injective : Specs.GeoVolumeTwo.Puncture.injective.{u} := by
  intro A _ _ _ _ _ _ hd hc X f hf U
  have : IsProper f := hf.1.2.2.1
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  have hU : Nonempty U := by
    by_contra! h
    have he (x : Spec A) : x = closedPoint A := by
      by_contra hx
      exact h.false ⟨x,hx⟩
    have : Subsingleton (Spec A) := ⟨fun x y => (he x).trans (he y).symm⟩
    have hh := orderDim (X := Spec A) ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans hd)
    have hz : Order.krullDim (Spec A) ≤ 0 := Order.krullDim_nonpos_of_subsingleton
    rw [hh] at hz
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 0) hz
  have : IsIso (f ∣_ U) := ((ExceptionalSet.punctured A hd f hf.1).2 U (fun h => h rfl)).1
  have : Nonempty (f ⁻¹ᵁ U) := by
    obtain ⟨x⟩ := hU
    exact ⟨inv (f ∣_ U) x⟩
  have hA : HasFiniteSurfaceModels (Spec A) := (SurfaceModels.complete A hd hc).2
  apply injective_of_graph A hd f hf (f ⁻¹ᵁ U) _ (extension_graph f hf hA _)
  intro x hx
  by_contra he
  exact hx he

end GeoVolumeTwo.Puncture
