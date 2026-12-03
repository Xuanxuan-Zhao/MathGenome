import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.FiniteModuleCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteProjective
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Resolution.AdmissibleResolutions
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Resolution.RegularNoetherianModules
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularFiniteProjectiveDimension
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! Finite projective resolutions over regular Noetherian rings. -/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.Resolution

noncomputable section

section Syzygies

variable {R : Type u} [CommRing R]

private abbrev FiniteModules (R : Type u) [CommRing R] :=
  ObjectProperty.FullSubcategory (fun M : ModuleCat.{u} R => Module.Finite R M)

private structure FiniteFreeCover (M : ModuleCat.{u} R) where
  rank : ℕ
  map : (Fin rank → R) →ₗ[R] M
  surjective : Function.Surjective map

private def finiteFreeCover (M : FiniteModules R) : FiniteFreeCover M.obj := by
  let : Module.Finite R M.obj := M.property
  exact Classical.choice (by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M.obj
    exact ⟨⟨n, f, hf⟩⟩)

private abbrev freeCoverSequence (M : FiniteModules R) : ShortComplex (ModuleCat.{u} R) :=
  (finiteFreeCover M).map.shortComplexKer

private theorem freeCoverSequence_shortExact (M : FiniteModules R) :
    (freeCoverSequence M).ShortExact :=
  LinearMap.shortExact_shortComplexKer (finiteFreeCover M).surjective

section

variable [IsNoetherianRing R]

private def coverKernel (M : FiniteModules R) : FiniteModules R :=
  ⟨(freeCoverSequence M).X₁, inferInstanceAs
    (Module.Finite R (LinearMap.ker (finiteFreeCover M).map))⟩

private abbrev syzygy (M : FiniteModules R) (n : ℕ) : FiniteModules R :=
  coverKernel^[n] M

-- Localization preserves the short exact cover sequence and the projectivity of its middle term.
private theorem localizedCoverKernel_dimension (M : FiniteModules R) (S : Submonoid R)
    (n : ℕ) (h : HasProjectiveDimensionLE (M.obj.localizedModule S) (n + 1)) :
    HasProjectiveDimensionLE ((coverKernel M).obj.localizedModule S) n := by
  let F := ModuleCat.localizedModuleFunctor.{u} S
  have hExact := (freeCoverSequence_shortExact M).map_of_exact F
  have hProjective : Projective (freeCoverSequence M).X₂ := by
    change Projective (ModuleCat.of R (Fin (finiteFreeCover M).rank → R))
    infer_instance
  exact (hExact.hasProjectiveDimensionLT_X₃_iff n
    (F.projective_obj_of_projective hProjective)).mp h

private theorem localizedSyzygy_projective (M : FiniteModules R) (S : Submonoid R)
    (n : ℕ) (h : HasProjectiveDimensionLE (M.obj.localizedModule S) n) :
    Projective ((syzygy M n).obj.localizedModule S) := by
  induction n generalizing M with
  | zero => exact (projective_iff_hasProjectiveDimensionLE_zero _).mpr h
  | succ n ih =>
    rw [syzygy, Function.iterate_succ_apply]
    exact ih (coverKernel M) (localizedCoverKernel_dimension M S n h)

end

private theorem mem_freeLocus_iff_localized_projective (p : PrimeSpectrum R) (M : FiniteModules R) :
    p ∈ Module.freeLocus R M.obj ↔
      Projective (M.obj.localizedModule p.asIdeal.primeCompl) := by
  let S := p.asIdeal.primeCompl
  let Mₚ := M.obj.localizedModule S
  let : Module.Finite R M.obj := M.property
  have : Module.Finite (Localization S) Mₚ :=
    Module.Finite.of_isLocalizedModule S (M.obj.localizedModuleMkLinearMap S)
  rw [Module.mem_freeLocus_of_isLocalization p (Localization S) Mₚ
    (M.obj.localizedModuleMkLinearMap S)]
  change Module.Free (Localization S) Mₚ ↔ Projective Mₚ
  constructor
  · intro h
    have : Module.Projective (Localization S) Mₚ := Module.Projective.of_free
    exact Mₚ.projective_of_categoryTheory_projective
  · intro h
    have : Module.Projective (Localization S) Mₚ := Mₚ.projective_of_module_projective
    exact Module.free_of_flat_of_isLocalRing

private theorem exists_projective_syzygy [IsRegularRing R] (M : FiniteModules R) :
    ∃ n, Module.Projective R (syzygy M n).obj := by
  let U (n : ℕ) : Set (PrimeSpectrum R) := Module.freeLocus R (syzygy M n).obj
  have hOpen (n : ℕ) : IsOpen (U n) := by
    let : Module.Finite R (syzygy M n).obj := (syzygy M n).property
    let := Module.finitePresentation_of_finite R (syzygy M n).obj
    exact Module.isOpen_freeLocus
  -- The dimension bound is chosen separately at each prime.
  have hCover : Set.univ ⊆ ⋃ n, U n := by
    intro p _
    let S := p.asIdeal.primeCompl
    let Rₚ := Localization.AtPrime p.asIdeal
    let Mₚ := M.obj.localizedModule S
    let : Module.Finite R M.obj := M.property
    have : Module.Finite Rₚ Mₚ :=
      Module.Finite.of_isLocalizedModule S (M.obj.localizedModuleMkLinearMap S)
    let d := (IsLocalRing.maximalIdeal Rₚ).spanFinrank
    have hd : ringKrullDim Rₚ = (d : WithBot ℕ∞) :=
      (IsRegularLocalRing.spanFinrank_maximalIdeal (R := Rₚ)).symm
    have hdim : HasProjectiveDimensionLE Mₚ d :=
      (projectiveDimension_le_iff Mₚ d).mp
        (AdvCommAlg.CohenMacaulay.regularLocal_projectiveDimension_le Rₚ Mₚ d hd)
    exact Set.mem_iUnion.mpr ⟨d, (mem_freeLocus_iff_localized_projective p _).mpr
      (localizedSyzygy_projective M S d hdim)⟩
  have hMono : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n p hp
    have hp' := (mem_freeLocus_iff_localized_projective p (syzygy M n)).mp hp
    let S := p.asIdeal.primeCompl
    have : HasProjectiveDimensionLE ((syzygy M n).obj.localizedModule S) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp hp'
    have hdim : HasProjectiveDimensionLE ((syzygy M n).obj.localizedModule S) 1 :=
      hasProjectiveDimensionLT_of_ge _ 1 2 (by decide)
    apply (mem_freeLocus_iff_localized_projective p _).mpr
    rw [syzygy, Function.iterate_succ_apply']
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mpr
      (localizedCoverKernel_dimension (syzygy M n) S 0 hdim)
  -- Quasi-compactness turns this increasing open cover into a single free locus.
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U hOpen hCover hMono.directed_le
  let : Module.Finite R (syzygy M n).obj := (syzygy M n).property
  let := Module.finitePresentation_of_finite R (syzygy M n).obj
  exact ⟨n, Module.freeLocus_eq_univ_iff.mp (Set.Subset.antisymm (Set.subset_univ _) hn)⟩

end Syzygies

section Resolution

variable {R : Type u} [CommRing R] [IsNoetherianRing Rᵐᵒᵖ]

private def truncateAtProjectiveSyzygy
    [HasFiniteBiproducts (FiniteModuleCategory.{u,u} R)]
    (A : ExactStructure (FiniteModuleCategory.{u,u} R))
    (hA : ∀ S : ShortComplex (FiniteModuleCategory.{u,u} R),
      A.IsConflation S ↔ (S.map (FiniteModuleCategory.inclusion R)).ShortExact)
    (M : FiniteModuleCategory.{u,u} R) (n : ℕ)
    (h : Module.Projective Rᵐᵒᵖ (syzygy M n).obj) :
    AdmissibleResolution A (fun X => IsFiniteProjective R X.obj) n M := by
  induction n generalizing M with
  | zero =>
    exact .nil ⟨M.property, h⟩
  | succ n ih =>
    let K : FiniteModuleCategory.{u,u} R := coverKernel M
    let F : FiniteModuleCategory.{u,u} R :=
      ⟨(freeCoverSequence M).X₂, inferInstanceAs (Module.Finite Rᵐᵒᵖ
        (Fin (finiteFreeCover M).rank → Rᵐᵒᵖ))⟩
    let i : K ⟶ F := ObjectProperty.homMk (freeCoverSequence M).f
    let p : F ⟶ M := ObjectProperty.homMk (freeCoverSequence M).g
    have w : i ≫ p = 0 := by
      apply ObjectProperty.hom_ext
      exact (freeCoverSequence M).zero
    have hConflation := (hA (ShortComplex.mk i p w)).mpr (freeCoverSequence_shortExact M)
    have hF : IsFiniteProjective R F.obj := ⟨F.property, inferInstanceAs
      (Module.Projective Rᵐᵒᵖ (Fin (finiteFreeCover M).rank → Rᵐᵒᵖ))⟩
    rw [syzygy, Function.iterate_succ_apply] at h
    exact .cons i p w hConflation hF (ih K h)

end Resolution

/-- Every finite right module over a regular Noetherian ring admits a finite admissible
resolution by finite projectives in the usual exact structure. -/
theorem finiteProjectiveResolution : Specs.D05.FiniteProjectiveResolution.{u} := by
  intro R _ _ _ A hA M
  let : IsRegularRing Rᵐᵒᵖ := IsRegularRing.of_ringEquiv (RingEquiv.toOpposite R)
  obtain ⟨n, hn⟩ := exists_projective_syzygy M
  exact ⟨n, ⟨truncateAtProjectiveSyzygy A hA M n hn⟩⟩

/-- The finite projective resolution for the canonical exact structure on finite right modules. -/
theorem finiteProjectiveResolution_usual (R : Type u) [CommRing R] [IsRegularRing R]
    (M : FiniteModuleCategory.{u,u} R) :
    letI : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.toOpposite R)
    HasFiniteAdmissibleResolution (FiniteModuleCategory.exactStructure R)
      (fun X => IsFiniteProjective R X.obj) M := by
  let : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_of_ringEquiv R (RingEquiv.toOpposite R)
  exact finiteProjectiveResolution R (FiniteModuleCategory.exactStructure R)
    (FiniteModuleCategory.isConflation_iff R) M

/-- Localizing a regular Noetherian ring at any submonoid preserves regularity. -/
theorem regularLocalization : Specs.D05.RegularLocalization.{u,v} := by
  intro R _ _ S T _ _ _
  have : IsNoetherianRing T := IsLocalization.isNoetherianRing S T inferInstance
  apply isRegularRing_iff.mpr
  intro p hp
  let q := p.comap (algebraMap R T)
  let Q := Localization.AtPrime p
  have : IsLocalization.AtPrime Q q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S Q p
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) Q).toRingEquiv

end

end KTheoryFoundations.Resolution
