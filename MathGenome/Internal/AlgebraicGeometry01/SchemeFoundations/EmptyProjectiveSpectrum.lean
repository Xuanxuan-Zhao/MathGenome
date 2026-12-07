import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.EmptyProjectiveSpectrum
import Mathlib.RingTheory.Noetherian.Nilpotent

/-! The empty projective spectrum criterion for homogeneous polynomial quotients. -/

noncomputable section

namespace SchemeFoundations.EmptyProjectiveSpectrum

open AlgebraicGeometry Specs.SchemeFoundations.EmptyProjectiveSpectrum

open scoped Pointwise

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {A : Type u} [CommRing A] {n : ℕ}

private abbrev QuotientRing (I : HomogeneousIdeal (PolynomialGrade A n)) :=
  MvPolynomial (Fin (n + 1)) A ⧸ I.toIdeal

variable (I : HomogeneousIdeal (PolynomialGrade A n))

private abbrev variableImage (i : Fin (n + 1)) : QuotientRing I :=
  Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)

private theorem variableImage_mem (i : Fin (n + 1)) :
    variableImage I i ∈ quotientGrade I 1 :=
  Submodule.mem_map.mpr ⟨_, MvPolynomial.isHomogeneous_X A i, rfl⟩

/-- Homogeneity of the ideal makes the images of distinct degrees independent. -/
theorem quotientGraded : QuotientGraded.{u} := by
  intro A _ n I
  let q := Ideal.Quotient.mkₐ A I.toIdeal
  let component (r : ℕ) : (PolynomialGrade A n r) →+ quotientGrade I r :=
    (q.toLinearMap.submoduleMap (PolynomialGrade A n r)).toAddMonoidHom
  let F := DirectSum.map component
  have hF : Function.Surjective F :=
    (DirectSum.map_surjective component).mpr fun r =>
      q.toLinearMap.submoduleMap_surjective (PolynomialGrade A n r)
  have commutes : (DirectSum.coeAddMonoidHom (quotientGrade I)).comp F =
      q.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom (PolynomialGrade A n)) := by
    apply DirectSum.addHom_ext
    intro r x
    simp only [AddMonoidHom.comp_apply, F, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
    rfl
  have hInternal : DirectSum.IsInternal (quotientGrade I) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨z, rfl⟩ := hF y
      let p := DirectSum.coeAddMonoidHom (PolynomialGrade A n) z
      have hp : q p = 0 := (DFunLike.congr_fun commutes z).symm.trans hy
      have hpI : p ∈ I.toIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hp
      have hdecompose : DirectSum.decompose (PolynomialGrade A n) p = z :=
        (DirectSum.decompose (PolynomialGrade A n)).apply_symm_apply z
      apply DirectSum.ext
      intro r
      apply Subtype.ext
      rw [DirectSum.zero_apply]
      change q (z r : MvPolynomial (Fin (n + 1)) A) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [← hdecompose]
      exact (I.isHomogeneous.mem_iff.mp hpI) r
    · intro c
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨F (DirectSum.decompose (PolynomialGrade A n) p), ?_⟩
      rw [← AddMonoidHom.comp_apply, commutes, AddMonoidHom.comp_apply]
      change q ((DirectSum.decompose (PolynomialGrade A n)).symm
        (DirectSum.decompose (PolynomialGrade A n) p)) = q p
      rw [Equiv.symm_apply_apply]
  refine ⟨{ toDecomposition := hInternal.chooseDecomposition, one_mem := ?_, mul_mem := ?_ }⟩
  · exact Submodule.mem_map.mpr ⟨1, MvPolynomial.isHomogeneous_one _ _, map_one q⟩
  · intro r s a b ha hb
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp ha
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hb
    exact Submodule.mem_map.mpr ⟨p * z, MvPolynomial.IsHomogeneous.mul hp hz, map_mul q p z⟩

private theorem quotientGrade_pow (r : ℕ) :
    quotientGrade I 1 ^ r = quotientGrade I r := by
  rw [quotientGrade, ← Submodule.map_pow, MvPolynomial.homogeneousSubmodule_one_pow]
  rfl

private theorem quotientGrade_eq_span (r : ℕ) :
    quotientGrade I r = Submodule.span A (Set.range (variableImage I) ^ r) := by
  rw [← quotientGrade_pow, ← Submodule.span_pow]
  congr 1
  unfold quotientGrade PolynomialGrade
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X,
    Submodule.map_span, ← Set.range_comp]
  rfl

private theorem quotientGrade_le_ideal_pow (r : ℕ) :
    quotientGrade I r ≤ ((Ideal.span (Set.range (variableImage I))) ^ r).restrictScalars A := by
  rw [quotientGrade_eq_span, Submodule.span_le]
  change Set.range (variableImage I) ^ r ⊆
    ((Submodule.span (QuotientRing I) (Set.range (variableImage I)) ^ r :
      Submodule (QuotientRing I) (QuotientRing I)) : Set (QuotientRing I))
  rw [Submodule.span_pow]
  exact Submodule.subset_span

theorem standardCharts : StandardCharts.{u} := by
  intro A _ n I _
  refine Proj.iSup_basicOpen_eq_top _ (variableImage I)
    ((HomogeneousIdeal.toIdeal_irrelevant_le _).mpr ?_)
  intro r hr x hx
  exact Ideal.pow_le_self hr.ne' (quotientGrade_le_ideal_pow I r hx)

theorem standardChartEmpty : StandardChartEmpty.{u} := by
  intro A _ n I _ i
  dsimp only
  let x := variableImage I i
  let e := (Scheme.homeoOfIso (Proj.basicOpenIsoSpec (quotientGrade I) x
    (variableImage_mem I i) (by decide))).toEquiv
  constructor
  · exact e.isEmpty_congr.trans PrimeSpectrum.isEmpty_iff_subsingleton
  · change Subsingleton (HomogeneousLocalization.Away (quotientGrade I) x) ↔ IsNilpotent x
    constructor
    · intro h
      have hz : (0 : HomogeneousLocalization.Away (quotientGrade I) x) = 1 := h.elim _ _
      have hloc : (0 : Localization.Away x) = 1 := by
        simpa only [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one]
          using congrArg HomogeneousLocalization.val hz
      exact isNilpotent_iff_zero_mem_powers.mpr
        ((IsLocalization.subsingleton_iff (M := Submonoid.powers x)).mp
          (subsingleton_of_zero_eq_one hloc))
    · intro h
      exact HomogeneousLocalization.subsingleton (quotientGrade I)
        (isNilpotent_iff_zero_mem_powers.mp h)

theorem emptyIffVanishing : EmptyIffVanishing.{u} := by
  intro A _ n I _
  have positive_of_eventual (h : ∃ N : ℕ, ∀ r ≥ N, quotientGrade I r = ⊥) :
      ∃ N > 0, quotientGrade I N = ⊥ := by
    obtain ⟨N, hN⟩ := h
    exact ⟨N + 1, Nat.succ_pos _, hN _ (Nat.le_succ _)⟩
  refine ⟨⟨fun h => positive_of_eventual ?_, ?_⟩, ⟨?_, positive_of_eventual⟩⟩
  · let J := Ideal.span (Set.range (variableImage I))
    have hfg : J.FG := Submodule.fg_span (Set.finite_range (variableImage I))
    have hnil : J ≤ nilradical (QuotientRing I) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have hChart : IsEmpty (Proj.basicOpen (quotientGrade I) (variableImage I i)) :=
        ⟨fun p => h.false p.1⟩
      exact (standardChartEmpty I i).2.mp ((standardChartEmpty I i).1.mp hChart)
    obtain ⟨N, hN⟩ := hfg.isNilpotent_iff_le_nilradical.mpr hnil
    refine ⟨N, fun r hr => eq_bot_iff.mpr fun x hx => ?_⟩
    have hxJ : x ∈ J ^ N := Ideal.pow_le_pow_right hr (quotientGrade_le_ideal_pow I r hx)
    simpa [hN] using hxJ
  · rintro ⟨N, _, hN⟩
    refine ⟨fun p => ?_⟩
    have hp : p ∈ (⨆ i, Proj.basicOpen (quotientGrade I) (variableImage I i)) :=
      (standardCharts I).symm ▸ Set.mem_univ p
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    have hpow : variableImage I i ^ N ∈ quotientGrade I N := by
      simpa using SetLike.pow_mem_graded N (variableImage_mem I i)
    have hzero : variableImage I i ^ N = 0 := by simpa [hN] using hpow
    have hChart := (standardChartEmpty I i).1.mpr
      ((standardChartEmpty I i).2.mpr ⟨N, hzero⟩)
    exact hChart.false ⟨p, hi⟩
  · rintro ⟨N, _, hN⟩
    refine ⟨N, fun r hr => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    cases k with
    | zero => simpa only [Nat.add_zero] using hN
    | succ k =>
      rw [← quotientGrade_pow, Submodule.pow_add _ (Nat.succ_ne_zero _),
        quotientGrade_pow, hN, Submodule.bot_mul]

end SchemeFoundations.EmptyProjectiveSpectrum
