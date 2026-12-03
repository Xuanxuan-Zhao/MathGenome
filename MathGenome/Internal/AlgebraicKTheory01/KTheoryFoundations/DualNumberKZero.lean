import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.DualNumbers
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiberRank
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteLengthKZero
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ModuleGZero
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DualNumberKZero
import Mathlib.Algebra.Category.ModuleCat.Simple

open CategoryTheory CategoryTheory.Limits MulOpposite

universe u v

namespace KTheoryFoundations.DualNumberKZero

noncomputable section

open Specs.A08 (reduction residueModule epsilonSequence)
open DualNumbers (Dual eps)

attribute [local instance] Specs.A08.residueAction Specs.A08.regularAction Specs.A08.dualNoetherian

variable (k : Type u) [Field k]

private theorem finiteOverField (M : FiniteModuleCategory.{u, v} (Dual k)) :
    Module.Finite k (RestrictScalars k (Dual k)ᵐᵒᵖ M.obj) := by
  let coordinates : Dual k →ₗ[k] k × k :=
    (TrivSqZeroExt.fstHom k k k).toLinearMap.prod (TrivSqZeroExt.sndHom k k)
  have hCoordinates : Function.Bijective coordinates := by
    constructor
    · intro x y h
      exact TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    · intro p
      exact ⟨⟨p.1, p.2⟩, rfl⟩
  let : Module.Finite k (Dual k) :=
    Module.Finite.equiv (LinearEquiv.ofBijective coordinates hCoordinates).symm
  let : Module.Finite k (Dual k)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  let : Module k M.obj := Module.restrictScalars k (Dual k)ᵐᵒᵖ M.obj
  have := IsScalarTower.restrictScalars k (Dual k)ᵐᵒᵖ M.obj
  let : Module.Finite (Dual k)ᵐᵒᵖ M.obj := M.property
  exact Module.Finite.trans (Dual k)ᵐᵒᵖ M.obj

theorem finiteDimensionAndLength : Specs.A08.FiniteDimensionAndLength.{u, v} := by
  intro k _ M
  refine ⟨finiteOverField k M, ?_⟩
  let : Module k M.obj := Module.restrictScalars k (Dual k)ᵐᵒᵖ M.obj
  have := IsScalarTower.restrictScalars k (Dual k)ᵐᵒᵖ M.obj
  let : Module.Finite k M.obj := finiteOverField k M
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩

private theorem simple_iff (M : FiniteModuleCategory.{u, v} (Dual k)) :
    Simple M ↔ IsSimpleModule (Dual k)ᵐᵒᵖ M.obj := by
  let F := FiniteModuleCategory.inclusion (Dual k)
  let : F.PreservesMonomorphisms :=
    (finiteRightModuleProperty (Dual k)).preservesMonomorphisms_ι_of_isNormalEpiCategory
  rw [← _root_.simple_iff_isSimpleModule' M.obj]
  constructor
  · intro h
    refine ⟨fun {N} f hf => ?_⟩
    let : Module.Finite (Dual k)ᵐᵒᵖ M.obj := M.property
    let N' : FiniteModuleCategory (Dual k) :=
      ⟨N, Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp hf)⟩
    let f' : N' ⟶ M := ObjectProperty.homMk f
    have : Mono (F.map f') := hf
    have : Mono f' := F.mono_of_mono_map inferInstance
    change IsIso (F.map f') ↔ F.map f' ≠ 0
    rw [isIso_iff_of_reflects_iso f' F, ne_eq, F.map_eq_zero_iff]
    exact h.mono_isIso_iff_nonzero f'
  · intro h
    have : Simple (F.obj M) := h
    exact F.simple_of_simple_obj M

private def residueQuotient :
    ((Dual k)ᵐᵒᵖ ⧸ IsLocalRing.maximalIdeal (Dual k)ᵐᵒᵖ) ≃ₗ[(Dual k)ᵐᵒᵖ] k := by
  let f := LinearMap.toSpanSingleton (Dual k)ᵐᵒᵖ k 1
  have hf (r : (Dual k)ᵐᵒᵖ) : f r = reduction k r := mul_one _
  have hker : f.ker = IsLocalRing.maximalIdeal (Dual k)ᵐᵒᵖ := by
    rw [← IsLocalRing.ker_eq_maximalIdeal (reduction k) (Specs.A08.reduction_surjective k)]
    ext r
    rw [LinearMap.mem_ker, hf, RingHom.mem_ker]
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨r, hr⟩ := Specs.A08.reduction_surjective k a
    exact ⟨r, (hf r).trans hr⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

theorem uniqueSimple : Specs.A08.UniqueSimple.{u} := by
  intro k _
  refine ⟨(simple_iff k _).mpr ?_, ?_, fun a => zero_mul a⟩
  · apply isSimpleModule_iff_quot_maximal.mpr
    exact ⟨_, IsLocalRing.maximalIdeal.isMaximal _, ⟨(residueQuotient k).symm⟩⟩
  · intro M hM
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ((simple_iff k M).mp hM)
    have hmax : I = IsLocalRing.maximalIdeal (Dual k)ᵐᵒᵖ := IsLocalRing.eq_maximalIdeal hI
    subst I
    exact ⟨ObjectProperty.isoMk _ (e.trans (residueQuotient k)).toModuleIso⟩

private theorem series_of_module_length {M : Type v} [AddCommGroup M] [Module (Dual k)ᵐᵒᵖ M]
    (h : IsFiniteLength (Dual k)ᵐᵒᵖ M) :
    ∀ hM : Module.Finite (Dual k)ᵐᵒᵖ M,
      FiniteLength.HasFiniteLength
        (⟨ModuleCat.of (Dual k)ᵐᵒᵖ M, hM⟩ : FiniteModuleCategory.{u, v} (Dual k)) := by
  induction h with
  | @of_subsingleton M _ _ _ =>
    intro hM
    exact ⟨.zero (IsZero.of_full_of_faithful_of_isZero (FiniteModuleCategory.inclusion (Dual k)) _
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of (Dual k)ᵐᵒᵖ M)))⟩
  | @of_simple_quotient M _ _ N hsimple _ ih =>
    intro hM
    let := hM
    let U : FiniteModuleCategory (Dual k) := ⟨ModuleCat.of (Dual k)ᵐᵒᵖ N, inferInstance⟩
    let V : FiniteModuleCategory (Dual k) := ⟨ModuleCat.of (Dual k)ᵐᵒᵖ M, hM⟩
    let Q : FiniteModuleCategory (Dual k) := ⟨ModuleCat.of (Dual k)ᵐᵒᵖ (M ⧸ N), inferInstance⟩
    have hExact : Function.Exact N.subtype N.mkQ := by
      rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
    let S : ShortComplex (FiniteModuleCategory (Dual k)) :=
      ShortComplex.mk (X₁ := U) (X₂ := V) (X₃ := Q)
        (ObjectProperty.homMk (ModuleCat.ofHom N.subtype))
        (ObjectProperty.homMk (ModuleCat.ofHom N.mkQ)) (by
          apply ObjectProperty.hom_ext
          exact congrArg ModuleCat.ofHom hExact.linearMap_comp_eq_zero)
    have hS : S.ShortExact := (FiniteModuleCategory.shortExact_iff_map (Dual k) S).mpr
      (ModuleCat.shortComplex_shortExact _ hExact N.injective_subtype N.mkQ_surjective)
    exact ⟨.snoc S hS ((simple_iff k Q).mpr hsimple) (ih U.property).some⟩

private theorem category_hasFiniteLength (M : FiniteModuleCategory.{u, v} (Dual k)) :
    FiniteLength.HasFiniteLength M :=
  series_of_module_length k (finiteDimensionAndLength k M).2 M.property

theorem epsilon_shortExact : Specs.A08.EpsilonSequence.{u} := by
  intro k _
  let f := Specs.A08.epsilonInclusion k
  let g := Specs.A08.residueProjection k
  have hExact : Function.Exact f g := by
    intro x
    change x.fst = 0 ↔ ∃ a : k, TrivSqZeroExt.inr a = x
    constructor
    · intro h
      exact ⟨x.snd, TrivSqZeroExt.ext h.symm rfl⟩
    · rintro ⟨a, rfl⟩
      rfl
  have hf : Function.Injective f := fun _ _ h => congrArg TrivSqZeroExt.snd h
  have hg : Function.Surjective g := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  refine ⟨(FiniteModuleCategory.shortExact_iff_map (Dual k) _).mpr
    (ModuleCat.shortComplex_shortExact _ hExact hf hg), ?_, ?_⟩
  · intro x
    change x ∈ f.range ↔ x ∈ (Ideal.span {eps k} : Ideal (Dual k))
    rw [← DualNumbers.maximalIdeal_eq_span_eps, DualNumbers.maximalIdeal_eq_ker_constantTerm,
      RingHom.mem_ker]
    exact (hExact x).symm
  · exact ⟨LinearEquiv.ofInjective f hf, fun _ => rfl⟩

private theorem exists_gZero_equiv :
    ∃ e : GZero.{u, u} (Dual k) ≃+ ℤ, e (GZero.of (residueModule k)) = 1 := by
  let A := FiniteModuleCategory.exactStructure.{u, u} (Dual k)
  obtain ⟨e, _, he⟩ := FiniteLength.exists_addEquiv_multiplicities A (fun _ => Iff.rfl)
    (category_hasFiniteLength k)
  obtain ⟨hSimple, hUnique, _⟩ := uniqueSimple k
  let c := FiniteLength.simpleClass.{u} (residueModule k) hSimple
  have eq_c (d : FiniteLength.SimpleClasses.{u} (FiniteModuleCategory.{u, u} (Dual k))) :
      d = c := by
    obtain ⟨M, hM, h⟩ := d.property
    obtain ⟨i⟩ := hUnique M hM
    exact Subtype.ext (h.symm.trans (ExactKZeroPresentation.objectClass_eq_iff.mpr ⟨i⟩))
  let : Subsingleton (FiniteLength.SimpleClasses.{u} (FiniteModuleCategory.{u, u} (Dual k))) :=
    ⟨fun d d' => (eq_c d).trans (eq_c d').symm⟩
  refine ⟨e.trans (Finsupp.uniqueAddEquiv c), ?_⟩
  change Finsupp.uniqueAddEquiv c (e (ExactKZero.ofObj A (residueModule k))) = 1
  rw [← he (residueModule k) hSimple, AddEquiv.apply_symm_apply]
  simp [c]

theorem calculation : Specs.A08.Calculation.{u} := by
  intro k _
  let eK := FiberRank.localRankEquiv (Dual k)
  obtain ⟨eG, hG⟩ := exists_gZero_equiv k
  have hK : eK (KZero.of (KZero.regularModule (Dual k))) = 1 := by
    rw [← KZero.freeClass_eq_regular]
    exact FiberRank.rankAt_freeClass _
  refine ⟨eK, eG, hK, hG, ?_⟩
  have hComparison : GZero.comparison.{u, u} (Dual k) =
      Specs.A07.comparisonValue.{u, u} (Dual k) := by
    apply Specs.A07.comparison_ext _ (GZero.comparison_of _)
    unfold Specs.A07.comparisonValue
    exact Exists.choose_spec _
  intro x
  rw [← hComparison]
  change eG (GZero.comparison.{u, u} (Dual k) x) = 2 * eK x
  let f := eG.toAddMonoidHom.comp (GZero.comparison.{u, u} (Dual k))
  let g := (AddMonoidHom.mulLeft (2 : ℤ)).comp eK.toAddMonoidHom
  suffices f.comp eK.symm.toAddMonoidHom = g.comp eK.symm.toAddMonoidHom by
    simpa [f, g] using DFunLike.congr_fun this (eK x)
  apply AddMonoidHom.ext_int
  have hPreimage : eK.symm 1 = KZero.of (KZero.regularModule (Dual k)) :=
    eK.symm_apply_eq.mpr hK.symm
  change eG (GZero.comparison (Dual k) (eK.symm 1)) = 2 * eK (eK.symm 1)
  rw [hPreimage, hK, GZero.comparison_of]
  have hS := ExactKZero.ofObj_conflation (FiniteModuleCategory.exactStructure (Dual k))
    (S := epsilonSequence k) (epsilon_shortExact k).1
  change GZero.of (Specs.A08.regularModule k) =
    GZero.of (residueModule k) + GZero.of (residueModule k) at hS
  change eG (GZero.of (Specs.A08.regularModule k)) = _
  rw [hS, map_add, hG]
  rfl

end

end KTheoryFoundations.DualNumberKZero
