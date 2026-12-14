import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsSubgroup
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.HaarBox
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Grids

open GridsSpec

universe u v

theorem budget : budgetStatement :=
  GridsInducedCoordinates.budgetBounds

theorem ambientGrids : ambientGridsStatement.{u,v} :=
  GridsInducedCoordinates.ambientGridsFromChart

theorem adaptedBasisFromGrids : adaptedBasisFromGridsStatement.{u,v} :=
  GridsInducedCoordinates.adaptedBasisFromGridsFromChart

theorem subgroupGrids : subgroupGridsStatement.{u,v} := by
  intro s k
  obtain ⟨C, hsubgroup⟩ := GridsSubgroup.subgroupGrids.{u,v} s k
  refine ⟨C, ?_⟩
  intro N d M X B S e a hs hM hB ha
  obtain ⟨U, hU, _, hRational, hLayerLattice, P, Y, f, L, b, _, hf, hfs, hsP, _,
      hexp, hLattice, hLayers, hGivenGrids, _, _, _, hChange, hFlag, hb, hGrids,
      A, _, hAChange, hA, _⟩ := hsubgroup N d M X B S e a hs hM hB ha
  obtain ⟨inner, outer, hInnerBound, hOuterBound, hGrid⟩ := hGivenGrids
  obtain ⟨hInnerPos, hOuterPos, hInner, hOuter⟩ :=
    GridsSubgroup.gridsInSubalgebraCoordinates X.lattice Y.lattice a f L hexp hLattice hGrid
  refine ⟨U, hU, hRational, hLayerLattice,
    ⟨inner, outer, hInnerPos, hOuterPos, hInnerBound, hOuterBound, ?_, ?_⟩,
    P, Y, f, L, b, hf, hfs, hsP, hexp, hLattice, hLayers, hChange,
    ⟨hFlag, hb, hGrids, A, hAChange, hA⟩⟩
  · rintro _ ⟨z, rfl⟩
    exact hInner z
  · intro x hx i
    obtain ⟨z, hz⟩ := hOuter x hx
    exact ⟨z i, hz i⟩

theorem quotientGrids : quotientGridsStatement.{u,v} := by
  intro s k
  obtain ⟨C, hquotient⟩ := GridsQuotient.quotientGrids.{u,v} s k
  refine ⟨C, ?_⟩
  intro N d M X B I e a hs hM hB ha
  obtain ⟨U, hn, hU, hLattice, hLayerLattice, P, Y, f, L, J, r, b, hr, hf, hfs, hsP,
      hKer, hSection, hexp, _, hLayerSection, hLatticeMap, hLayerMap,
      hL, hJ, hFlag, hb, hGrids, A, hAChange, hA, _, _, _⟩ :=
    hquotient N d M X B I e a hs hM hB ha
  exact ⟨U, hn, hU, hLattice, hLayerLattice, P, Y, f, L, J, r, b, hr, hf, hfs, hsP,
    hKer, hSection, hexp, hLayerSection, hLatticeMap, hLayerMap, hL, hJ,
    ⟨hFlag, hb, hGrids, A, hAChange, hA⟩⟩

open private basis_respectsFiltration chainDistance_le_stepCost
  chainDistance_comm chainDistance_triangle quotientDistance_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

/-- The ordered unit box has chain radius at most one, and its representatives
give quotient diameter at most two. The chart estimate controls its log size. -/
theorem fundamentalBox : fundamentalBoxStatement.{u,v} := by
  intro s k
  obtain ⟨_, C, hChart⟩ := Chart.coordinateChanges.{u,v} s k
  refine ⟨C, ?_⟩
  intro N d M X B hs hM hB
  let E := orderedExponential (fun i => B.basis i)
  let H := (GridsSpec.budget d M C : ℝ)
  have hBase : 2 ≤ (d + 2) * M := by
    simpa using Nat.mul_le_mul (Nat.le_add_left 2 d) hM
  have hH : 2 ≤ H := by
    change (2 : ℝ) ≤ (GridsSpec.budget d M C : ℕ)
    have hPow : (d + 2) * M ≤ GridsSpec.budget d M C := by
      change (d + 2) * M ≤ ((d + 2) * M) ^ ((d + 2) ^ (3 * C))
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < (d + 2) * M)
        (Nat.one_le_pow (3 * C) (d + 2) (by omega))
    exact_mod_cast hBase.trans hPow
  obtain ⟨_, _, _, hLog, _, _, _⟩ :=
    hChart N d M X.toFilteredLieGroup B.basis hs hM hB (basis_respectsFiltration B)
  obtain ⟨_, _, _, _, _, hSize⟩ := hLog
  have hBox (g : N.G) (hg : g ∈ HaarBoxSpec.unitRegion E) :
      ‖ChartSpec.logCoords B.basis g‖ ≤ H ∧ B.chainDistance 1 g ≤ 1 := by
    obtain ⟨x, hx, rfl⟩ := hg
    have hxNorm : ‖x‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      have hi : x i ∈ Set.Ico (0 : ℝ) 1 := hx i (Set.mem_univ i)
      rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
      exact hi.2.le
    refine ⟨(hSize x (hxNorm.trans (by exact_mod_cast hM))).1, ?_⟩
    have hOrder : B.orderedChart (E x) = x := B.orderedChart.apply_symm_apply x
    refine (chainDistance_le_stepCost B 1 (E x)).trans ?_
    rw [AdaptedIntegralBasis.stepCost, inv_one, mul_one, hOrder]
    exact (min_le_right _ _).trans hxNorm
  have hHaar : HaarBoxSpec.HaarBoxLaws X.lattice (expCoords B.basis) E :=
    HaarBox.adaptedHaarBox B
  refine ⟨hHaar, fun g hg => ⟨(hBox g hg).1, (hBox g hg).2.trans (by linarith)⟩, ?_⟩
  intro x y
  have hRep : HaarBoxSpec.HasUniqueRepresentatives X.lattice (HaarBoxSpec.unitRegion E) :=
    HaarBox.uniqueRepresentatives B
  obtain ⟨g, ⟨hg, hgx⟩, _⟩ := hRep x
  obtain ⟨h, ⟨hh, hhy⟩, _⟩ := hRep y
  calc
    B.quotientDistance x y ≤ B.chainDistance g h := by
      rw [← hgx, ← hhy]
      exact quotientDistance_le B g h
    _ ≤ B.chainDistance 1 g + B.chainDistance 1 h := by
      rw [chainDistance_comm B 1 g]
      exact chainDistance_triangle B g 1 h
    _ ≤ 2 := by linarith [(hBox g hg).2, (hBox h hh).2]
    _ ≤ H := hH

end LocalUniformity.Grids
