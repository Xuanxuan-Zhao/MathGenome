import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_05_Count
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_05_Dimension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_02
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.C04_05

open Specs.JointGeometry.GEO02.ModuleDefs
open Specs.JointGeometry.GEO02.ResolutionDefs
open Specs.JointGeometry.GEO02.StandardTerms (generated)
open Specs.JointGeometry.GEO02.ModuleBuchberger (State)
open Specs.JointGeometry.GEO02.C04_05
open Specs.JointGeometry.GEO02.GradedPieces (rankOneSubmodule)
open Specs.JointGeometry.GEO02.HilbertCount (headSeries)

open private trace_correct lc_ne from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_02
open private freeDecomposition free_decompose_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GradedPieces

noncomputable section

theorem seriesOfBasis : seriesOfBasisType := by
  intro k _ n r s shifts N o G hG hN hGB
  obtain ⟨_, hgen, hinit⟩ := hGB
  exact HilbertCount.hilbertSeries_eq shifts N o G hG hN hgen hinit

private theorem finiteHomogeneousGenerators {k : Type*} [Field k] {n r : ℕ}
    (shifts : Fin r → ℤ) (N : Submodule (Polynomial k n) (FreeModule k n r))
    (hfg : N.FG) (hN : isHomogeneousSubmodule shifts N) :
    ∃ (s : ℕ) (G : Fin s → FreeModule k n r),
      generated G = N ∧ (∀ i, G i ≠ 0) ∧ ∀ i, ∃ d, isHomogeneous shifts d (G i) := by
  classical
  obtain ⟨s, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  let P (d : ℤ) := (freeDegreePiece (k := k) (n := n) shifts d).toAddSubgroup
  let _ : DirectSum.Decomposition P := freeDecomposition shifts
  let D (i : Fin s) := (DirectSum.decompose P (g i)).support
  let ι := Σ i : Fin s, {d : ℤ // d ∈ D i}
  let e := (Fintype.equivFin ι).symm
  let piece (i : Fin s) (d : ℤ) : FreeModule k n r := (DirectSum.decompose P (g i) d).val
  let G (a : Fin (Fintype.card ι)) := piece (e a).1 (e a).2.val
  have hpiece (i : Fin s) (d : ℤ) : piece i d = degreeProjection shifts d (g i) :=
    free_decompose_apply shifts (g i) d
  have hgmem (i : Fin s) : g i ∈ N := hg ▸ Submodule.subset_span (Set.mem_range_self i)
  refine ⟨_, G, le_antisymm ?_ ?_, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change piece (e a).1 (e a).2.val ∈ N
    rw [hpiece]
    exact hN _ _ (hgmem _)
  · rw [← hg]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← DirectSum.sum_support_decompose P (g i)]
    refine Submodule.sum_mem _ fun d hd => Submodule.subset_span ?_
    refine ⟨e.symm ⟨i, ⟨d, hd⟩⟩, ?_⟩
    change piece (e (e.symm ⟨i, ⟨d, hd⟩⟩)).1 (e (e.symm ⟨i, ⟨d, hd⟩⟩)).2.val = piece i d
    rw [e.apply_symm_apply]
  · intro a ha
    have hn := DFinsupp.mem_support_iff.mp (e a).2.property
    exact hn (Subtype.ext ha)
  · intro a
    exact ⟨(e a).2.val, (DirectSum.decompose P (g (e a).1) (e a).2.val).property⟩

theorem seriesOfSubmodule : seriesOfSubmoduleType := by
  intro k _ n r shifts N o hfg hN
  obtain ⟨s, F, hspan, hF, hhom⟩ := finiteHomogeneousGenerators shifts N hfg hN
  let G (i : Fin s) := State.normalized (o := o) (F i) (hF i)
  have hmonic (i : Fin s) : isMonic o (G i) := ModuleBuchberger.normalizeMonic o (F i) (hF i)
  have hG (i : Fin s) : G i ≠ 0 := (hmonic i).1
  have hm (i : Fin s) : leadingCoefficient o (G i) (hG i) = 1 := (hmonic i).2
  have hGhom (i : Fin s) : ∃ d, isHomogeneous shifts d (G i) := by
    obtain ⟨d, hd⟩ := hhom i
    exact ⟨d, (freeDegreePiece shifts d).smul_mem _ hd⟩
  have hgen : generated G = N := by
    rw [← hspan]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i, rfl⟩
      exact ((generated F).restrictScalars k).smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    · rintro _ ⟨i, rfl⟩
      have hback : leadingCoefficient o (F i) (hF i) • G i = F i := by
        change leadingCoefficient o (F i) (hF i) • ((leadingCoefficient o (F i) (hF i))⁻¹ • F i) = F i
        rw [smul_smul, mul_inv_cancel₀ (lc_ne o _ _), one_smul]
      rw [← hback]
      exact ((generated G).restrictScalars k).smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨B, _, _, hGB, _, _, _, _, hpreserves⟩ := ModuleBuchberger.completion o G hG hm
  rw [hgen] at hGB
  have hB : B.Homogeneous shifts := hpreserves shifts hGhom
  exact ⟨B.size, B.basis, B.nonzero, hB, hGB,
    seriesOfBasis shifts N o B.basis B.nonzero hN hGB⟩

theorem seriesOfCodedInput : seriesOfCodedInputType := by
  intro k _ n r s E storage o shifts G hG hm N hgen hN hhom
  obtain ⟨B, htrace, hpending, hGB⟩ := ModuleBuchberger.codedCompletion E storage o G hG hm
  rw [hgen] at hGB
  have hB : B.denote.Homogeneous shifts := (trace_correct htrace).2.2 shifts hhom
  exact ⟨B, htrace, hpending, hB, hGB,
    seriesOfBasis shifts N o B.denote.basis B.denote.nonzero hN hGB⟩

theorem quotientAlgebraSeries : quotientAlgebraSeriesType := by
  intro k _ n I hproper hI
  obtain ⟨d, p, q, hdim, hp, hred, hmin, hq, hzero, hpos⟩ :=
    C04_05_Dimension.hilbertSeriesDimension I hproper hI
  refine ⟨d, p, q, hdim, hp, hred, hmin, hq, hzero, hpos, ?_⟩
  intro s o G hG hGB
  exact (C04_05_Dimension.standardFieldHilbertFunction_eq_rankOne I).trans
    (seriesOfBasis _ _ o G hG (GradedPieces.rankOneSubmodule_homogeneous I hI) hGB)

end

end JointGeometry.GEO02.C04_05
