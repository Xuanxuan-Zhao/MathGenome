import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineAcyclicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AcyclicPushforwardCohomology
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.LinePushforwardProjection
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.SerreVanishingFiniteness

open Specs.SchemeFoundations.SerreVanishingFiniteness
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.FiniteTwistPresentations (TwistSum)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue cohomologyValue)
open SchemeFoundations.DerivedSchemeSections (baseScalars inverseImageScalars longExact
  baseCohomologyModelIso)
open Specs.SchemeFoundations.CoherentModules (IsCoherent)
open private transportIsCohomological from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness (finite_exceptionalExponents isExceptionalExponent)

noncomputable section

set_option linter.style.haveILetI false

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {A : CommRingCat.{u}} {n : ℕ}

private abbrev cohom {Y : Scheme.{u}} (p : Y ⟶ Spec A) (q : ℕ) :=
  baseCohomologyValue p ⊤ q

private theorem finite_of_isZero {N : ModuleCat.{u} A} (h : IsZero N) :
    Module.Finite A N := by
  haveI := ModuleCat.isZero_iff_subsingleton.mp h
  infer_instance

private theorem finite_of_exact [IsNoetherianRing A] {S : ShortComplex (ModuleCat.{u} A)}
    (h : S.Exact) (h₁ : Module.Finite A S.X₁) (h₃ : Module.Finite A S.X₃) :
    Module.Finite A S.X₂ := by
  letI := h₁
  letI := h₃
  haveI : IsNoetherian A S.X₂ :=
    isNoetherian_of_range_eq_ker S.f.hom S.g.hom h.moduleCat_range_eq_ker
  infer_instance

private theorem finite_lower (n : ℕ) (d : ℤ) : Finite (Lower n d) := by
  by_cases hn : n = 0
  · subst n
    haveI : Subsingleton (Lower 0 d) := ⟨fun a b => by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have ha := a.val.property
      have hb := b.val.property
      fin_cases i
      simpa [Index, Fin.sum_univ_one] using ha.trans hb.symm⟩
    infer_instance
  · letI : Finite {e : Exponent n d // isExceptionalExponent e} :=
      finite_exceptionalExponents (I := Index n) d
    exact Finite.of_injective
      (fun a : Lower n d => (⟨a.val, Or.inl (a.property.resolve_left hn)⟩ :
        {e : Exponent n d // isExceptionalExponent e}))
      (fun a b h => Subtype.ext (congrArg (fun e => e.val) h))

private theorem finite_upper (n : ℕ) (d : ℤ) : Finite (Upper n d) := by
  by_cases hn : n = 0
  · subst n
    haveI := finite_lower 0 d
    exact Finite.of_injective (fun a : Upper 0 d => (⟨a.val, Or.inl rfl⟩ : Lower 0 d))
      (fun a b h => Subtype.ext (congrArg (fun e => e.val) h))
  · letI : Finite {e : Exponent n d // isExceptionalExponent e} :=
      finite_exceptionalExponents (I := Index n) d
    exact Finite.of_injective
      (fun a : Upper n d => (⟨a.val, Or.inr (a.property.resolve_left hn)⟩ :
        {e : Exponent n d // isExceptionalExponent e}))
      (fun a b h => Subtype.ext (congrArg (fun e => e.val) h))

private theorem finite_twist (M : ProjectiveComparison A n) (d : ℤ) (q : ℕ) :
    Module.Finite A (H M.p d q) := by
  by_cases hq : q = 0
  · subst q
    haveI := finite_lower n d
    exact Module.Finite.equiv (M.lower d).symm
  by_cases hn : q = n
  · subst q
    haveI := finite_upper n d
    exact Module.Finite.equiv (M.upper d).symm
  exact finite_of_isZero (M.vanishes q d hq hn)

private theorem isZero_above_dimension (M : ProjectiveComparison A n) (F : (P M.p).Modules)
    (hF : F.IsQuasicoherent) (q : ℕ) (hq : n < q) :
    IsZero ((cohom (Model M.p).hom q).obj F) := by
  let C := (Specs.SchemeFoundations.AffineCoverCohomology.orderedCechValue
    (Model M.p).hom (Cover M.G)).obj F
  have hcard : Fintype.card (J.{u} n) ≤ q := by simpa [J, Index] using hq
  have hzero : IsZero (C.X q) :=
    LinearAlgebraicGroups.OrderedCechComparison.isZero_sheafCech_X_of_card_le
      (X := Over.mk (Model M.p).hom) (Cover M.G) F q hcard
  exact ((C.sc q).isZero_homology_of_isZero_X₂ hzero).of_iso (M.descent F hF q)

private theorem cohomological {Y : Scheme.{u}} (p : Y ⟶ Spec A) :
    IsCohomological (SchemeFoundations.DerivedSchemeSections.baseCohomologySystem p ⊤) := by
  exact transportIsCohomological _ (longExact.2.2 p ⊤) _ _

private theorem finite_twist_sum (M : ProjectiveComparison A n) {m : ℕ} (a : Fin m → ℤ)
    (q : ℕ) : Module.Finite A ((cohom (Model M.p).hom q).obj (TwistSum M.p a)) := by
  let G := cohom (Model M.p).hom q
  haveI : G.Additive := (cohomological (Model M.p).hom).additive q
  haveI (j : Fin m) : Module.Finite A (G.obj (modelTwist M.p (a j))) := finite_twist M _ _
  let e := G.mapBiproduct (fun j => modelTwist M.p (a j)) ≪≫
    ModuleCat.biproductIsoPi (fun j => G.obj (modelTwist M.p (a j)))
  exact Module.Finite.equiv e.toLinearEquiv.symm

open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

private def HasTwistSurjections (M : ProjectiveComparison A n) : Prop :=
  ∀ F : (P M.p).Modules, IsCoherent F →
    ∃ (m : ℕ) (a : Fin m → ℤ) (f : TwistSum M.p a ⟶ F),
      Epi f ∧ IsCoherent (kernel f)

private theorem projectiveTwistSurjections (A : CommRingCat.{u}) [IsNoetherianRing A]
    (n : ℕ) : ∃ M : ProjectiveComparison A n, HasTwistSurjections M := by
  obtain ⟨M, hM⟩ := FiniteTwistPresentations.finiteTwistSurjection A n
  refine ⟨M, fun N hN => ?_⟩
  obtain ⟨m, a, f, he, hk, _⟩ := hM N hN
  exact ⟨m, a, f, he, hk⟩

private theorem finite_on_model [IsNoetherianRing A] (M : ProjectiveComparison A n)
    (present : HasTwistSurjections M) :
    ∀ F : (P M.p).Modules, IsCoherent F → ∀ q : ℕ,
      Module.Finite A ((cohom (Model M.p).hom q).obj F) := by
  letI := FiniteTwistPresentations.locallyNoetherian M
  -- Increasing the offset by one advances the induction to the next lower degree.
  suffices step : ∀ k q : ℕ, n < q + k → ∀ F : (P M.p).Modules, IsCoherent F →
      Module.Finite A ((cohom (Model M.p).hom q).obj F) from
    fun F hF q => step (n + 1) q (by omega) F hF
  intro k
  induction k with
  | zero =>
    intro q hq F hF
    exact finite_of_isZero (isZero_above_dimension M F (coherent_isQuasicoherent hF) q
      (by simpa using hq))
  | succ k ih =>
    intro q hq F hF
    obtain ⟨m, a, f, hf, hk⟩ := present F hF
    letI := hf
    let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f) }
    exact finite_of_exact ((cohomological (Model M.p).hom).exact₃ hS q).exact
      (finite_twist_sum M a q) (ih (q + 1) (by omega) _ hk)

private theorem appLE_top {X Y : Scheme.{u}} (i : X ⟶ Y) :
    i.appLE ⊤ ⊤ (by simp) = i.appTop :=
  i.appLE_eq_app (U := ⊤)

private def pushforwardCohomology {X Y : Scheme.{u}} (i : X ⟶ Y) [IsAffineHom i]
    (p : Y ⟶ Spec A) (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) :
    (cohom p q).obj ((Scheme.Modules.pushforward i).obj F) ≅
      (cohom (i ≫ p) q).obj F := by
  classical
  let h := AcyclicPushforwardCohomology.leray i ⊤
  let L := Classical.choose h
  have hL := Classical.choose_spec (Classical.choose_spec h)
  letI := hL.1 F (fun j hj => AffineAcyclicity.affinePushforwardAcyclicity i F j hj) q
  let e := asIso ((Specs.SchemeFoundations.AcyclicPushforwardCohomology.rowEdgeValue
    i ⊤ L q).app F)
  refine (baseScalars p ⊤).mapIso e ≪≫ ?_
  exact (ModuleCat.restrictScalarsComp'App
    ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ le_top).hom
    (i.app ⊤).hom ((Scheme.ΓSpecIso A).inv ≫ (i ≫ p).appLE ⊤ ⊤ le_top).hom
    (by
      change ((Scheme.ΓSpecIso A).inv ≫ (i ≫ p).appLE ⊤ ⊤ (by simp)).hom =
        (((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ (by simp)) ≫ i.appTop).hom
      exact congrArg CommRingCat.Hom.hom (by
        rw [appLE_top, appLE_top, Scheme.Hom.comp_appTop, Category.assoc]))
    ((cohomologyValue ⊤ q).obj F)).symm

/-- Projective cohomology of a coherent module is finite over the Noetherian base. -/
theorem finiteCohomology : FinitenessStatement.{u} := by
  intro A _ n X i hi F hF q
  obtain ⟨M, present⟩ := projectiveTwistSurjections A n
  have heq := model_eq A n M.p
  revert i
  rw [heq]
  intro i hi
  letI := FiniteTwistPresentations.locallyNoetherian M
  letI := hi
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian i
  letI := coherent_isQuasicoherent hF
  have hpush := CoherentModules.closed_pushforward_coherent i F hF
  haveI := finite_on_model M present _ hpush q
  exact Module.Finite.equiv (pushforwardCohomology i (Model M.p).hom F q).toLinearEquiv

section TensorLine

open SchemeFoundations.LineBundleSpecs (tensor tensorSection tensorPresheaf unit IsLineBundle
  GloballyGenerated intPower tensorPower)
open SchemeFoundations.LineBundles (tensorMap tensorMap_section tensor_hom_ext tensorAssociator
  tensorUnitRight tensorIso tensorRestrictIso)
open private pTensor associated sheafifyUnit extendPresheaf_ext
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private tensorSheafifyLeftIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private tensorSheafifyLeft_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
open private tensorUnitRight_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private coherent_restrict coherent_of_iso coherent_of_locally_coherent
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false

private def tensorRight (L : X.Modules) : X.Modules ⥤ X.Modules where
  obj F := tensor F L
  map f := tensorMap f (𝟙 L)
  map_id F := by
    apply tensor_hom_ext
    intro U s t
    simp only [tensorMap_section, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  map_comp f g := by
    apply tensor_hom_ext
    intro U s t
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, tensorMap_section,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

private theorem triple_tensor_hom_ext {F L N T : X.Modules} {f g : tensor (tensor F L) N ⟶ T}
    (h : ∀ (U : X.Opens) (r : Γ(F, U)) (s : Γ(L, U)) (t : Γ(N, U)),
      f.app U (tensorSection _ _ U (tensorSection F L U r s) t) =
        g.app U (tensorSection _ _ U (tensorSection F L U r s) t)) : f = g := by
  let E := tensorSheafifyLeftIso (tensorPresheaf F L) N
  apply (cancel_epi E.hom).mp
  apply extendPresheaf_ext (P := pTensor (tensorPresheaf F L) N.val)
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a t
  let b : (tensorPresheaf F L).obj U →ₗ[Γ(X, U.unop)] T.val.obj U :=
    ((sheafifyUnit _ ≫ (E.hom ≫ f).val).app U).hom.comp (TensorProduct.mk _ _ _ |>.flip t)
  let b' : (tensorPresheaf F L).obj U →ₗ[Γ(X, U.unop)] T.val.obj U :=
    ((sheafifyUnit _ ≫ (E.hom ≫ g).val).app U).hom.comp (TensorProduct.mk _ _ _ |>.flip t)
  change b a = b' a
  have hb : b = b' := by
    apply TensorProduct.ext'
    intro r s
    change (E.hom ≫ f).app U.unop
        ((sheafifyUnit (pTensor (tensorPresheaf F L) N.val)).app U ((r ⊗ₜ s) ⊗ₜ t)) =
      (E.hom ≫ g).app U.unop
        ((sheafifyUnit (pTensor (tensorPresheaf F L) N.val)).app U ((r ⊗ₜ s) ⊗ₜ t))
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [tensorSheafifyLeft_section]
    exact h U.unop r s t
  rw [hb]

private def tensorRightComp (L N : X.Modules) :
    tensorRight L ⋙ tensorRight N ≅ tensorRight (tensor L N) :=
  NatIso.ofComponents (fun F => tensorAssociator F L N) (by
    intro F G f
    dsimp [tensorRight]
    apply triple_tensor_hom_ext
    intro U r s t
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, tensorMap_section,
      FiniteTwistPresentations.tensorAssociator_section]
    rfl)

private def tensorRightCongr {L N : X.Modules} (e : L ≅ N) :
    tensorRight L ≅ tensorRight N :=
  NatIso.ofComponents (fun F => tensorIso (Iso.refl F) e) (by
    intro F G f
    change tensorMap f (𝟙 L) ≫ tensorMap (𝟙 G) e.hom =
      tensorMap (𝟙 F) e.hom ≫ tensorMap f (𝟙 N)
    apply tensor_hom_ext
    intro U r s
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, tensorMap_section]
    rfl)

private def tensorRightUnit (X : Scheme.{u}) : tensorRight (unit X) ≅ 𝟭 X.Modules :=
  NatIso.ofComponents tensorUnitRight (by
    intro F G f
    change tensorMap f (𝟙 (unit X)) ≫ (tensorUnitRight G).hom = (tensorUnitRight F).hom ≫ f
    apply tensor_hom_ext
    intro U r s
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, tensorMap_section,
      tensorUnitRight_section, Scheme.Modules.Hom.app_smul]
    rfl)

private def twistCompose (M : ProjectiveComparison A n) (a b : ℤ) :
    tensorRight (modelTwist M.p a) ⋙ tensorRight (modelTwist M.p b) ≅
      tensorRight (modelTwist M.p (a + b)) :=
  tensorRightComp _ _ ≪≫ tensorRightCongr (M.T.mulIso a b)

private def modelTwistZero (M : ProjectiveComparison A n) :
    tensorRight (modelTwist M.p 0) ≅ 𝟭 (P M.p).Modules := tensorRightUnit _

private def twistEquivalence (M : ProjectiveComparison A n) (d : ℤ) :
    (P M.p).Modules ≌ (P M.p).Modules :=
  CategoryTheory.Equivalence.mk (tensorRight (modelTwist M.p d)) (tensorRight (modelTwist M.p (-d)))
    ((twistCompose M d (-d)) ≪≫ eqToIso (congrArg (fun k => tensorRight (modelTwist M.p k)) (add_neg_cancel d)) ≪≫
      modelTwistZero M).symm
    (twistCompose M (-d) d ≪≫ eqToIso (congrArg (fun k => tensorRight (modelTwist M.p k)) (neg_add_cancel d)) ≪≫ modelTwistZero M)

private theorem coherent_tensor_line [IsLocallyNoetherian X] {F L : X.Modules}
    (hF : IsCoherent F) (hL : IsLineBundle L) :
    IsCoherent (tensor F L) := by
  apply coherent_of_locally_coherent
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hL x
  letI : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  let v := tensorRestrictIso U.ι F L ≪≫ tensorIso (Iso.refl _) e ≪≫ tensorUnitRight _
  exact ⟨U, hx, coherent_of_iso v.symm (coherent_restrict U.ι hF)⟩

open private modelTwist_isLineBundle from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations

private theorem nonnegative_twist_acyclic (M : ProjectiveComparison A n) (d : ℤ) (hd : 0 ≤ d)
    (q : ℕ) (hq : 0 < q) : IsZero (H M.p d q) := by
  by_cases hn : q = n
  · subst q
    haveI : IsEmpty (Upper n d) := ⟨fun a => by
      have ha := a.property.resolve_left (Nat.ne_of_gt hq)
      have ht : (∑ j, a.val.val j) < 0 := Finset.sum_neg (fun j _ => ha j) Finset.univ_nonempty
      rw [a.val.property] at ht
      omega⟩
    haveI : Subsingleton (Upper n d →₀ A) :=
      ⟨fun f g => Finsupp.ext (fun j => isEmptyElim j)⟩
    exact ModuleCat.isZero_iff_subsingleton.mpr (M.upper d).injective.subsingleton
  exact M.vanishes q d (Nat.ne_of_gt hq) hn

private theorem exists_shift_bound {m : ℕ} (a : Fin m → ℤ) :
    ∃ b : ℤ, ∀ d ≥ b, ∀ j, 0 ≤ a j + d := by
  classical
  let b := ∑ j : Fin m, |a j|
  refine ⟨b, fun d hd j => ?_⟩
  have hj : |a j| ≤ b := Finset.single_le_sum (fun k _ => abs_nonneg (a k)) (Finset.mem_univ j)
  have := neg_abs_le (a j)
  omega

private def twistedSumIso (M : ProjectiveComparison A n) {m : ℕ}
    (a : Fin m → ℤ) (d : ℤ) :
    tensor (TwistSum M.p a) (modelTwist M.p d) ≅ TwistSum M.p (fun j => a j + d) := by
  let e := twistEquivalence M d
  let F := e.functor
  letI : PreservesBiproduct (fun j => modelTwist M.p (a j)) F :=
    preservesBiproduct_of_preservesProduct F
  exact F.mapBiproduct _ ≪≫ biproduct.mapIso
    (fun j => M.T.mulIso (a j) d)

private theorem twistedSum_acyclic (M : ProjectiveComparison A n) {m : ℕ}
    (a : Fin m → ℤ) (d : ℤ) (hd : ∀ j, 0 ≤ a j + d)
    (q : ℕ) (hq : 0 < q) :
    IsZero ((cohom (Model M.p).hom q).obj (tensor (TwistSum M.p a) (modelTwist M.p d))) := by
  let G := cohom (Model M.p).hom q
  haveI : G.Additive := (cohomological (Model M.p).hom).additive q
  let B := fun j => G.obj (modelTwist M.p (a j + d))
  let e := G.mapIso (twistedSumIso M a d) ≪≫ G.mapBiproduct _ ≪≫ ModuleCat.biproductIsoPi B
  haveI (j : Fin m) : Subsingleton (B j) :=
    ModuleCat.isZero_iff_subsingleton.mp (nonnegative_twist_acyclic M _ (hd j) q hq)
  exact (ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton (∀ j, B j))).of_iso e

private theorem eventually_acyclic_on_model [IsNoetherianRing A] (M : ProjectiveComparison A n)
    (present : HasTwistSurjections M)
    (F : (P M.p).Modules) (hF : IsCoherent F) :
    ∃ b : ℤ, ∀ d ≥ b, ∀ q : ℕ, 0 < q →
      IsZero ((cohom (Model M.p).hom q).obj (tensor F (modelTwist M.p d))) := by
  letI := FiniteTwistPresentations.locallyNoetherian M
  suffices step : ∀ k (F : (P M.p).Modules), IsCoherent F →
      ∃ b : ℤ, ∀ d ≥ b, ∀ q : ℕ, 0 < q → n < q + k →
        IsZero ((cohom (Model M.p).hom q).obj (tensor F (modelTwist M.p d))) by
    obtain ⟨b, hb⟩ := step n F hF
    exact ⟨b, fun d hd q hq => hb d hd q hq (by omega)⟩
  intro k
  induction k with
  | zero =>
    intro F hF
    refine ⟨0, fun d _ q _ hq => ?_⟩
    exact isZero_above_dimension M _
      (coherent_isQuasicoherent (coherent_tensor_line hF (modelTwist_isLineBundle M d))) q
      (by simpa using hq)
  | succ k ih =>
    intro F hF
    obtain ⟨m, a, f, hf, hk⟩ := present F hF
    letI := hf
    obtain ⟨b₁, hb₁⟩ := ih _ hk
    obtain ⟨b₂, hb₂⟩ := exists_shift_bound a
    refine ⟨max b₁ b₂, fun d hd q hq hdim => ?_⟩
    let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f) }
    let T := (twistEquivalence M d).functor
    have hT := hS.map_of_exact T
    let h := (cohomological (Model M.p).hom).exact₃ hT q
    have hz₂ := twistedSum_acyclic M a d (hb₂ d ((le_max_right _ _).trans hd)) q hq
    have hz₁ := hb₁ d ((le_max_left _ _).trans hd) (q + 1) (by omega) (by omega)
    exact h.exact.isZero_X₂ (hz₂.eq_of_src _ _) (hz₁.eq_of_tgt _ _)

end TensorLine

section Generation

open SchemeFoundations.LineBundleSpecs
  (tensor unit Generates GloballyGenerated nonvanishing tensorPower restrictSection)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open SchemeFoundations.LineBundles (restrictSection_tensorSection restrictSection_self)
open private modelTwist_isLineBundle from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
open private freeInclusion_eval unitHom_ext_top unitSectionMap unitSectionMap_app
  nonvanishing_criterion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private coordinateSection coordinateSection_frame coordinateFrame twistingLine
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false

private theorem generates_iff {I : Type u} {F : X.Modules} (s : I → Γ(F, ⊤)) :
    Generates F s ↔ ∀ {G : X.Modules} (f g : F ⟶ G),
      (∀ j, f.app ⊤ (s j) = g.app ⊤ (s j)) → f = g := by
  let eval := LineBundleSpecs.sectionEvaluation F s
  constructor
  · intro he G f g h
    letI : Epi eval := he
    apply (cancel_epi eval).mp
    apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) I)
    intro j
    let inc : unit X ⟶ (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) :=
      SheafOfModules.ιFree j
    have hinc : inc ≫ eval = unitSectionMap F (s j) := freeInclusion_eval F s j
    change inc ≫ (eval ≫ f) = inc ≫ (eval ≫ g)
    rw [← Category.assoc inc eval f, ← Category.assoc inc eval g, hinc]
    apply unitHom_ext_top
    change f.app ⊤ ((unitSectionMap F (s j)).app ⊤ (1 : Γ(X, ⊤))) =
      g.app ⊤ ((unitSectionMap F (s j)).app ⊤ (1 : Γ(X, ⊤)))
    simpa only [unitSectionMap_app, restrictSection_self, one_smul] using h j
  · intro hh
    change Epi eval
    constructor
    intro G f g h
    apply hh f g
    intro j
    let inc : unit X ⟶ (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) :=
      SheafOfModules.ιFree j
    have hinc : inc ≫ eval = unitSectionMap F (s j) := freeInclusion_eval F s j
    have hj := congrArg (inc ≫ ·) h
    rw [← Category.assoc inc eval f, ← Category.assoc inc eval g, hinc] at hj
    have hv := congrArg (fun (a : unit X ⟶ G) => a.app ⊤ (1 : Γ(X, ⊤))) hj
    change f.app ⊤ ((unitSectionMap F (s j)).app ⊤ (1 : Γ(X, ⊤))) =
      g.app ⊤ ((unitSectionMap F (s j)).app ⊤ (1 : Γ(X, ⊤))) at hv
    simpa only [unitSectionMap_app, restrictSection_self, one_smul] using hv

private theorem globallyGenerated_of_generates {I : Type u} {F : X.Modules}
    {s : I → Γ(F, ⊤)} (h : Generates F s) : GloballyGenerated F := by
  apply (generates_iff (fun s : Γ(F, ⊤) => s)).mpr
  exact fun f g hh => (generates_iff s).mp h f g (fun j => hh (s j))

private theorem globallyGenerated_of_epi {F G : X.Modules} (f : F ⟶ G) [Epi f]
    (h : GloballyGenerated F) : GloballyGenerated G := by
  apply (generates_iff (fun s : Γ(G, ⊤) => s)).mpr
  intro Y u v huv
  apply (cancel_epi f).mp
  apply (generates_iff (fun s : Γ(F, ⊤) => s)).mp h
  intro s
  exact huv (f.app ⊤ s)

private theorem globallyGenerated_biproduct {m : ℕ} (B : Fin m → X.Modules)
    (h : ∀ j, GloballyGenerated (B j)) : GloballyGenerated (⨁ B) := by
  apply (generates_iff (fun s : Γ(⨁ B, ⊤) => s)).mpr
  intro Y f g hfg
  apply biproduct.hom_ext'
  intro j
  apply (generates_iff (fun s : Γ(B j, ⊤) => s)).mp (h j)
  intro s
  exact hfg ((biproduct.ι B j).app ⊤ s)

private theorem coordinatePower_restrict (M : ProjectiveComparison A n)
    (j : Index n) (k : ℕ) :
    restrictModule le_top (tensorFrame (coordinateSection M j) k) =
      coordinateFrame M j (k : ℤ) := by
  induction k with
  | zero =>
    change (P M.p).presheaf.map (homOfLE le_top).op 1 = 1
    exact map_one _
  | succ k ih =>
    exact (restrictSection_tensorSection
      (homOfLE (show chart M.G {j} ≤ ⊤ from le_top))
      (tensorFrame (coordinateSection M j) k) (coordinateSection M j)).trans
      (congrArg₂ (LineBundleSpecs.tensorSection _ _ (chart M.G {j})) ih
        (coordinateSection_frame M j))

private theorem nonnegative_twist_generated (M : ProjectiveComparison A n) (d : ℤ) (hd : 0 ≤ d) :
    GloballyGenerated (modelTwist M.p d) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd
  let L : LineBundleSpecs.LineBundle (P M.p) :=
    ⟨modelTwist M.p (k : ℤ), modelTwist_isLineBundle M _⟩
  let s (j : J.{u} n) : Γ(L.val, ⊤) := tensorFrame (coordinateSection M j.down) k
  apply globallyGenerated_of_generates (s := s)
  apply (LineBundles.generationCover _ L _ s).mpr
  apply top_unique
  intro x _
  have hx : x ∈ ⨆ j : Index n, chart M.G {j} := by rw [M.C.cover]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  apply Opens.mem_iSup.mpr
  refine ⟨⟨j⟩, ?_⟩
  rw [nonvanishing_criterion L.property (s ⟨j⟩) (coordinateFrame M j (k : ℤ))
    (M.T.isFrame j _) le_top le_rfl 1 (by
      rw [restrictSection_self, one_smul]
      exact coordinatePower_restrict M j k) x hj]
  simpa using hj

private theorem eventually_generated_on_model (M : ProjectiveComparison A n)
    {F : (P M.p).Modules} {m : ℕ} {a : Fin m → ℤ} (f : TwistSum M.p a ⟶ F) [Epi f] :
    ∃ b : ℤ, ∀ d ≥ b, GloballyGenerated (tensor F (modelTwist M.p d)) := by
  obtain ⟨b, hb⟩ := exists_shift_bound a
  refine ⟨b, fun d hd => ?_⟩
  have hsum := globallyGenerated_biproduct (fun j => modelTwist M.p (a j + d))
    (fun j => nonnegative_twist_generated M _ (hb d hd j))
  have h := globallyGenerated_of_epi (twistedSumIso M a d).inv hsum
  exact globallyGenerated_of_epi ((twistEquivalence M d).functor.map f) h

private theorem globallyGenerated_of_closed_pushforward {Y : Scheme.{u}}
    (i : X ⟶ Y) [IsClosedImmersion i] (F : X.Modules)
    (h : GloballyGenerated ((Scheme.Modules.pushforward i).obj F)) : GloballyGenerated F := by
  apply (generates_iff (fun s : Γ(F, ⊤) => s)).mpr
  intro G f g hfg
  let P := Scheme.Modules.pushforward i
  have hmap : P.map f = P.map g :=
    (generates_iff (fun s : Γ(P.obj F, ⊤) => s)).mp h (P.map f) (P.map g) hfg
  apply Scheme.Modules.hom_ext
  intro U
  obtain ⟨V, hV, hpre⟩ := i.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp U.isOpen
  let V' : Y.Opens := ⟨V, hV⟩
  have heq : i ⁻¹ᵁ V' = U := SetLike.coe_injective hpre
  have happ : f.app (i ⁻¹ᵁ V') = g.app (i ⁻¹ᵁ V') :=
    congrArg (fun (a : P.obj F ⟶ P.obj G) => a.app V') hmap
  rw [heq] at happ
  exact happ

end Generation

open SchemeFoundations.LineBundleSpecs (tensor GloballyGenerated)
open SchemeFoundations.LineBundles (pullbackIsLineBundle)
open private modelTwist_isLineBundle from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations

private def EmbeddedConclusion (A : CommRingCat.{u}) (T : Over (Spec A))
    (L : ℤ → T.left.Modules) : Prop :=
  ∀ {X : Scheme.{u}} (i : X ⟶ T.left) [IsClosedImmersion i] (F : X.Modules), IsCoherent F →
    ∃ b : ℤ, ∀ d ≥ b, let Fd := tensor F ((Scheme.Modules.pullback i).obj (L d))
      GloballyGenerated Fd ∧ ∀ q : ℕ, 0 < q → IsZero ((cohom (i ≫ T.hom) q).obj Fd)

private theorem embedded_on_model [IsNoetherianRing A] (M : ProjectiveComparison A n)
    (present : HasTwistSurjections M) :
    EmbeddedConclusion A (Model M.p) (modelTwist M.p) := by
  intro X i hi F hF
  letI := FiniteTwistPresentations.locallyNoetherian M
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian i
  let P := Scheme.Modules.pushforward i
  have hP : IsCoherent (P.obj F) := CoherentModules.closed_pushforward_coherent i F hF
  obtain ⟨m, a, f, hf, _⟩ := present _ hP
  letI := hf
  obtain ⟨b₁, hb₁⟩ := eventually_generated_on_model M f
  obtain ⟨b₂, hb₂⟩ := eventually_acyclic_on_model M present _ hP
  refine ⟨max b₁ b₂, fun d hd => ?_⟩
  let L := modelTwist M.p d
  let Fd := tensor F ((Scheme.Modules.pullback i).obj L)
  have hL := modelTwist_isLineBundle M d
  obtain ⟨e, _⟩ := LinearAlgebraicGroups.LinePushforwardProjection.projectionFormula i F L hL
  change tensor (P.obj F) L ≅ P.obj Fd at e
  haveI : Fd.IsQuasicoherent :=
    coherent_isQuasicoherent (coherent_tensor_line hF (pullbackIsLineBundle i L hL))
  refine ⟨globallyGenerated_of_closed_pushforward i Fd
    (globallyGenerated_of_epi e.hom (hb₁ d ((le_max_left _ _).trans hd))), fun q hq => ?_⟩
  exact (hb₂ d ((le_max_right _ _).trans hd) q hq).of_iso
    ((pushforwardCohomology i (Model M.p).hom Fd q).symm ≪≫ (cohom (Model M.p).hom q).mapIso e.symm)

private theorem transport_embedded {T U : Over (Spec A)} (e : T = U)
    (L : ℤ → T.left.Modules) (K : ℤ → U.left.Modules)
    (h : ∀ d, K d = cast (congrArg (fun V : Over (Spec A) => V.left.Modules) e) (L d))
    (hh : EmbeddedConclusion A T L) : EmbeddedConclusion A U K := by
  subst U
  obtain rfl : K = L := funext h
  exact hh

/-- Large twists are globally generated and acyclic in every positive degree. -/
theorem eventuallyGeneratedAndAcyclic : VanishingAndGenerationStatement.{u} := by
  intro A _ n X i hi F hF
  obtain ⟨M, present⟩ := projectiveTwistSurjections A n
  exact transport_embedded (model_eq A n M.p).symm (modelTwist M.p)
    (Specs.SchemeFoundations.ProjectiveTwistSheaves.twist A n) M.actual_twist
    (embedded_on_model M present) i F hF

end

end SchemeFoundations.SerreVanishingFiniteness
