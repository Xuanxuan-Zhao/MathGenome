import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Diagonal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.TopHomologyAndRegularElement

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open SchemeFoundations.ProperIntersectionTorCycle
  (stalkTorFiniteLength stalkTorVanishes diagonalTorComparison)
open AdvCommAlg.Koszul

universe u
namespace GeoVolumeTwo.Diagonal

theorem properDimension : Specs.GeoVolumeTwo.Diagonal.properDimension.{u} :=
  SchemeFoundations.ProperIntersectionTorCycle.properDimension

theorem charts : Specs.GeoVolumeTwo.Diagonal.charts.{u} :=
  SchemeFoundations.ProperIntersectionTorCycle.etaleCharts

theorem equations : Specs.GeoVolumeTwo.Diagonal.equations.{u} :=
  SchemeFoundations.ProperIntersectionTorCycle.etaleDiagonalEquations

theorem comparison : Specs.GeoVolumeTwo.Diagonal.comparison.{u} :=
  diagonalTorComparison

theorem coefficient : Specs.GeoVolumeTwo.Diagonal.coefficient.{u} := by
  classical
  intro k _ _ P U V _ _ _ _ p _ _ _ i _ j _ n a b hn ha hb d hp x hx
  have hi := SchemeFoundations.ChowCycleGroups.closedModuleCoherent i
  have hj := SchemeFoundations.ChowCycleGroups.closedModuleCoherent j
  have hs : x ∈ genericPointsIn (moduleSupport (closedModule i) ∩
      moduleSupport (closedModule j)) := by
    rw [SchemeFoundations.ChowCycleGroups.closedModuleSupport i,
      SchemeFoundations.ChowCycleGroups.closedModuleSupport j]
    exact hx
  refine ⟨stalkTorFiniteLength _ _ x hi hj hs, stalkTorVanishes p _ _ x hi, ?_⟩
  have hd := (properDimension p i j n a b hn ha hb hp).1 x hx
  let y : CyclePoint P d := ⟨x, hd⟩
  exact (toCycle_apply_of_dim (intersectionCycle d i j) y).trans
    (show intersectionCycle d i j y = torCoefficient (closedModule i) (closedModule j) x from
      ite_eq_left hx)

private lemma equalCuts (f : ℕ → ℤ) (m n : ℕ)
    (hm : ∀ q, m < q → f q = 0) (hn : ∀ q, n < q → f q = 0) :
    ∑ q ∈ Finset.range (m + 1), f q = ∑ q ∈ Finset.range (n + 1), f q := by
  have extend (a : ℕ) (ha : a ≤ max m n) (h : ∀ q, a < q → f q = 0) :
      ∑ q ∈ Finset.range (a + 1), f q = ∑ q ∈ Finset.range (max m n + 1), f q := by
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right ha 1)) ?_
    intro q _ hq
    exact h q (Nat.le_of_not_gt (mt Finset.mem_range.mpr hq))
  exact (extend m (le_max_left _ _) hm).trans (extend n (le_max_right _ _) hn).symm

theorem diagonalEuler : Specs.GeoVolumeTwo.Diagonal.diagonalEuler.{u} := by
  intro k _ P p _ _ _ F G hF hG x hx δ A E z hz hk
  let B := P.presheaf.stalk x
  let h := (IsLocalRing.maximalIdeal B).spanFinrank
  have lengths (q : ℕ) : Module.length A (homology E z q) =
      Module.length B (stalkTor F G x q) := by
    let _ : Module A (stalkTor F G x q) := Module.compHom _ (δ.stalkMap x).hom
    obtain ⟨⟨e⟩, he⟩ := diagonalTorComparison p F G hF hG x z hz hk q
    exact e.length_eq.trans he
  constructor
  · intro q
    rw [← Module.length_ne_top_iff, lengths, Module.length_ne_top_iff]
    exact stalkTorFiniteLength F G x hF hG hx q
  · let f (q : ℕ) := (-1 : ℤ)^q * (Module.length A (homology E z q)).toNat
    trans ∑ q ∈ Finset.range (h + 1), f q
    · change (∑ q ∈ Finset.range (h + 1), (-1 : ℤ)^q *
        (Module.length B (stalkTor F G x q)).toNat) = _
      exact Finset.sum_congr rfl fun q _ => by simp only [f, lengths]
    · apply equalCuts f h z.length
      · intro q hq
        have := stalkTorVanishes p F G x hF q hq
        simp [f, lengths, Module.length_eq_zero]
      · intro q hq
        have := TopHomology.homology_bounded E z q hq
        simp [f, Module.length_eq_zero]

/-- The coefficient on an expected-dimensional component, computed in
the ambient square on the external product of the two structure sheaves. -/
theorem closedDiagonalCoefficient {k : Type u} [Field k] {P U V : Scheme.{u}}
    [IsNoetherian P] (p : P ⟶ Spec (.of k)) [Smooth p] [IsSeparated p]
    (i : U ⟶ P) [IsClosedImmersion i] (j : V ⟶ P) [IsClosedImmersion j]
    (d : ℤ) (x : CyclePoint P d) (hx : x.1 ∈ genericPointsIn (IntersectionSupport i j))
    (z : List ((pullback p p).presheaf.stalk (pullback.diagonal p x.1)))
    (hz : RingTheory.Sequence.IsRegular ((pullback p p).presheaf.stalk (pullback.diagonal p x.1)) z)
    (hk : listIdeal z = RingHom.ker ((pullback.diagonal p).stalkMap x.1).hom) :
    let y := pullback.diagonal p x.1
    let E := ModuleStalk (externalProduct p (closedModule i) (closedModule j)) y
    intersectionCycle d i j x = ∑ q ∈ Finset.range (z.length + 1),
      (-1 : ℤ)^q * (Module.length ((pullback p p).presheaf.stalk y) (homology E z q)).toNat := by
  classical
  have hs : x.1 ∈ genericPointsIn (moduleSupport (closedModule i) ∩
      moduleSupport (closedModule j)) := by
    rw [SchemeFoundations.ChowCycleGroups.closedModuleSupport i,
      SchemeFoundations.ChowCycleGroups.closedModuleSupport j]
    exact hx
  intro y E
  trans torCoefficient (closedModule i) (closedModule j) x.1
  · exact ite_eq_left hx
  · exact (diagonalEuler p _ _ (SchemeFoundations.ChowCycleGroups.closedModuleCoherent i)
      (SchemeFoundations.ChowCycleGroups.closedModuleCoherent j) x.1 hs z hz hk).2

theorem lowerDimension : Specs.GeoVolumeTwo.Diagonal.lowerDimension.{u} := by
  intro R M _ _ _ _ _ _ z hfin hdim
  by_cases ht : listIdeal z = ⊤
  · apply Finset.sum_eq_zero
    intro q _
    have : Subsingleton (homology M z q) := by
      have hzero (v : homology M z q) : v = 0 := by
        simpa using annihilates_homology M z 1 (by rw [ht]; trivial) q v
      exact ⟨fun v w => (hzero v).trans (hzero w).symm⟩
    simp [Module.length_eq_zero]
  · have e := homologyZeroEquiv M z
    have hlen : IsFiniteLength R (M ⧸ listSubmodule M z) := by
      rw [← Module.length_ne_top_iff, ← e.length_eq, Module.length_ne_top_iff]
      exact hfin 0
    exact SchemeFoundations.ProperIntersectionTorCycle.koszulEuler_eq_zero_of_dimension_lt
      R M z (IsLocalRing.le_maximalIdeal ht) hlen hdim

end GeoVolumeTwo.Diagonal
