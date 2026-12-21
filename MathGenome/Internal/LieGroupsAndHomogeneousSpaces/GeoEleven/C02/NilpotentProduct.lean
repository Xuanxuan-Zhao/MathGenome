import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.NilpotentProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.BCHPolynomials
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

noncomputable section

namespace GeoEleven.C02.NilpotentProduct

open scoped BigOperators ContDiff
open LieAlgebrasAndRepresentations
open LieAlgebrasAndRepresentations.NilpotentBCH
  (Word inputMap vanishing_spec cutoff_spec group_spec)
open GeoEleven.C02.BCHPolynomials (B)

universe u v

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

/-- The global BCH multiplication summed through the given cutoff. -/
def product (c : ℕ) (X Y : L) : L :=
  Specs.GeoEleven.C02.NilpotentProduct.product c X Y

theorem product_eq_upstream (c : ℕ) (X Y : L) :
    product c X Y = NilpotentBCH.product (k := ℝ) c X Y := by
  induction c with
  | zero =>
    simp only [product, Specs.GeoEleven.C02.NilpotentProduct.product, Nat.zero_add, Finset.sum_range_one]
    change (NilpotentBCH.coefficientPolynomial ℝ 0).eval (inputMap X Y) = _
    simp [NilpotentBCH.product, NilpotentBCH.truncatedPolynomial]
  | succ c ih =>
    change (∑ n ∈ Finset.range (c + 2), B n X Y) = _
    rw [Finset.sum_range_succ, NilpotentBCH.product_succ]
    exact congrArg (· + B (c + 1) X Y) ih

private theorem upstream_bound (c : ℕ) (hc : LieModule.lowerCentralSeries ℝ L L c = ⊥) :
    Specs.LieAlgebrasAndRepresentations.DerivedLowerSeries.lowerCentralSeries_value ℝ L
      (c + 1) = ⊥ := by
  simpa [Specs.LieAlgebrasAndRepresentations.DerivedLowerSeries.lowerCentralSeries_value] using hc

theorem vanishing (c n : ℕ) (hc : LieModule.lowerCentralSeries ℝ L L c = ⊥)
    (hn : c < n) (X Y : L) : B n X Y = 0 := by
  change ((BCHPolynomials.polynomial n).eval (inputMap X Y)) = 0
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  have hlength : c < a.2.length := by rwa [BCHPolynomials.homogeneous n a ha]
  rw [vanishing_spec c (upstream_bound c hc) _ (inputMap X Y) a.2 hlength, smul_zero]

theorem cutoff (c d : ℕ) (hcd : c ≤ d) (hc : LieModule.lowerCentralSeries ℝ L L c = ⊥)
    (X Y : L) : product c X Y = product d X Y := by
  rw [product_eq_upstream, product_eq_upstream]
  exact cutoff_spec c d hcd (upstream_bound c hc) X Y

theorem group_laws (c : ℕ) (hc : LieModule.lowerCentralSeries ℝ L L c = ⊥) :
    (∀ X Y Z : L, product c (product c X Y) Z = product c X (product c Y Z)) ∧
    (∀ X : L, product c 0 X = X ∧ product c X 0 = X) ∧
    (∀ X : L, product c (-X) X = 0 ∧ product c X (-X) = 0) := by
  simp only [product_eq_upstream]
  exact group_spec c (upstream_bound c hc)

section Coordinates

variable {ι : Type v} [Fintype ι] (b : Module.Basis ι ℝ L)

open MvPolynomial (C X)

private abbrev Coordinates (ι : Type v) := MvPolynomial (ι ⊕ ι) ℝ

private def wordCoordinate : Word (FormalBCH.Two ℝ) → ι → Coordinates ι
  | .letter a, i => C (a 0) * X (.inl i) + C (a 1) * X (.inr i)
  | .bracket r s, i => ∑ j, ∑ k, C (b.coord i ⁅b j, b k⁆) *
      wordCoordinate r j * wordCoordinate s k

private theorem coord_lie (i : ι) (U V : L) :
    b.coord i ⁅U, V⁆ = ∑ j, ∑ k, b.coord i ⁅b j, b k⁆ * b.coord j U * b.coord k V := by
  calc
    b.coord i ⁅U, V⁆ =
        b.coord i ⁅∑ j, b.repr U j • b j, ∑ k, b.repr V k • b k⁆ := by
      rw [b.sum_repr, b.sum_repr]
    _ = _ := by
      simp only [sum_lie_sum, smul_lie, lie_smul, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      change b.repr V k * (b.repr U j * b.coord i ⁅b j, b k⁆) =
        b.coord i ⁅b j, b k⁆ * b.repr U j * b.repr V k
      ac_rfl

private theorem eval_wordCoordinate (U V : L) (w : Word (FormalBCH.Two ℝ)) (i : ι) :
    MvPolynomial.eval (Sum.elim (fun j => b.repr U j) (fun j => b.repr V j))
        (wordCoordinate b w i) =
      b.coord i (w.eval (k := ℝ) (inputMap U V)) := by
  induction w generalizing i with
  | letter a => simp [wordCoordinate, Word.eval, inputMap, smul_eq_mul, Module.Basis.coord]
  | bracket r s hr hs =>
    simp only [wordCoordinate, map_sum, map_mul, MvPolynomial.eval_C, hr, hs, Word.eval]
    exact (coord_lie b i _ _).symm

private def listCoordinate (P : NilpotentBCH.Polynomial ℝ (FormalBCH.Two ℝ)) (i : ι) : Coordinates ι :=
  (P.map fun a => C a.1 * wordCoordinate b a.2 i).sum

private theorem eval_listCoordinate (U V : L) (P : NilpotentBCH.Polynomial ℝ (FormalBCH.Two ℝ))
    (i : ι) :
    MvPolynomial.eval (Sum.elim (fun j => b.repr U j) (fun j => b.repr V j))
        (listCoordinate b P i) = b.coord i (P.eval (inputMap U V)) := by
  induction P with
  | nil => simp [listCoordinate, NilpotentBCH.Polynomial.eval]
  | cons a P ih =>
    simpa only [listCoordinate, NilpotentBCH.Polynomial.eval, List.map_cons, List.sum_cons,
      map_add, map_smul, smul_eq_mul, map_mul, MvPolynomial.eval_C, eval_wordCoordinate]
      using congrArg (a.1 * b.coord i (a.2.eval (k := ℝ) (inputMap U V)) + ·) ih

theorem polynomial (c : ℕ) (i : ι) :
    ∃ p : MvPolynomial (ι ⊕ ι) ℝ, ∀ U V : L,
      MvPolynomial.eval (Sum.elim (fun j => b.repr U j) (fun j => b.repr V j)) p =
        b.repr (product c U V) i := by
  refine ⟨∑ n ∈ Finset.range (c + 1), listCoordinate b (BCHPolynomials.polynomial n) i, ?_⟩
  intro U V
  change _ = b.coord i (∑ n ∈ Finset.range (c + 1), B n U V)
  simp only [map_sum, eval_listCoordinate]
  rfl

end Coordinates

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem smooth [FiniteDimensional ℝ L] [Norm L] (core : NormedSpace.Core ℝ L) (c : ℕ) :
    letI : NormedAddCommGroup L := NormedAddCommGroup.ofCore core
    letI : NormedSpace ℝ L := NormedSpace.ofCore core
    ContDiff ℝ ∞ (fun xy : L × L => product c xy.1 xy.2) := by
  let : NormedAddCommGroup L := NormedAddCommGroup.ofCore core
  let : NormedSpace ℝ L := NormedSpace.ofCore core
  let bracket : L →L[ℝ] L →L[ℝ] L :=
    (LieAlgebra.ad ℝ L).toLinearMap.toContinuousBilinearMap
  have wordSmooth (w : Word (FormalBCH.Two ℝ)) :
      ContDiff ℝ ∞ (fun xy : L × L => w.eval (k := ℝ) (inputMap xy.1 xy.2)) := by
    induction w with
    | letter a =>
      exact (contDiff_fst.const_smul (a 0)).add (contDiff_snd.const_smul (a 1))
    | bracket r s hr hs =>
      exact (bracket.contDiff.comp hr).clm_apply hs
  have listSmooth (P : NilpotentBCH.Polynomial ℝ (FormalBCH.Two ℝ)) :
      ContDiff ℝ ∞ (fun xy : L × L => P.eval (inputMap xy.1 xy.2)) := by
    induction P with
    | nil => exact contDiff_const
    | cons a P ih => exact ((wordSmooth a.2).const_smul a.1).add ih
  change ContDiff ℝ ∞ (fun xy : L × L => ∑ n ∈ Finset.range (c + 1), B n xy.1 xy.2)
  apply ContDiff.sum
  intro n _
  exact listSmooth (BCHPolynomials.polynomial n)

end GeoEleven.C02.NilpotentProduct
