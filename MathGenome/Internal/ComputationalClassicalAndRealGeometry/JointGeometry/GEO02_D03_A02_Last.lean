import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Choose
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Interpolation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Purity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Last
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace JointGeometry.GEO02.Last

open _root_.JointGeometry.Residual
open _root_.JointGeometry.GEO02.Interpolation
open _root_.Specs.JointGeometry.GEO02.Interpolation (ChartLocalization quotientMap)

universe u

variable {K : Type u} [Field K] {n d : ℕ} {H : Ideal (S K n)}

/-- A homogeneous nonzerodivisor remains regular as a degree-zero fraction.
In a finite-dimensional chart algebra its multiplication map is then surjective. -/
private theorem chartUnit {g : S K n} (hg : g.IsHomogeneous d)
    (hregular : IsSMulRegular (S K n ⧸ H) (quotientMap H g))
    [Module.Finite K (chart H (t K n))] :
    IsUnit ((chartMap H (t K n)).rangeRestrict g) := by
  let L := ChartLocalization H (t K n)
  have hnd : quotientMap H g ∈ nonZeroDivisors (S K n ⧸ H) :=
    mem_nonZeroDivisors_iff_left.mpr fun _ h => hregular.right_eq_zero_of_smul h
  have hloc : algebraMap (S K n ⧸ H) L (quotientMap H g) ∈ nonZeroDivisors L :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (quotientMap H (t K n))) L hnd
  let z : chart H (t K n) := (chartMap H (t K n)).rangeRestrict g
  have hz : (z : L) ∈ nonZeroDivisors L := by
    change chartMap H (t K n) g ∈ nonZeroDivisors L
    rw [chartMap_homogeneous hg]
    change algebraMap (S K n ⧸ H) L (quotientMap H g) *
      IsLocalization.Away.invSelf (quotientMap H (t K n)) ^ d ∈ nonZeroDivisors L
    have hinv : IsUnit (IsLocalization.Away.invSelf (S := L) (quotientMap H (t K n))) :=
      isUnit_iff_exists_inv'.mpr ⟨_, IsLocalization.Away.mul_invSelf _⟩
    exact mul_mem hloc ((hinv.pow d).mem_nonZeroDivisors)
  let μ := LinearMap.mulLeft K z
  have hμ : Function.Injective μ := by
    intro x y hxy
    apply Subtype.ext
    have hz' := (isRegular_iff_mem_nonZeroDivisors.mpr hz).left
    apply hz'
    exact congrArg Subtype.val hxy
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hμ 1
  exact isUnit_iff_exists_inv.mpr ⟨w, hw⟩

/-- Lift a chart inverse from degree (j), and use regularity of (t) to
read the resulting equality in the homogeneous quotient. -/
private theorem liftChartInverse {g : S K n} {j : ℕ} (hg : g.IsHomogeneous d)
    (ht : (t K n).IsHomogeneous 1)
    (hreg : Function.Injective (quotientMap H (t K n) * ·))
    (hfull : layer H (t K n) j = (chart H (t K n)).toSubmodule)
    (hunit : IsUnit ((chartMap H (t K n)).rangeRestrict g)) :
    t K n ^ (d + j) ∈ H ⊔ Ideal.span {g} := by
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hunit
  have hwmem : w.val ∈ layer H (t K n) j := by
    rw [hfull]
    exact w.property
  rw [layer_eq_map] at hwmem
  obtain ⟨q, hq, hqw⟩ := Submodule.mem_map.mp hwmem
  have heq : chartMap H (t K n) (g * q) = 1 := by
    rw [map_mul, show chartMap H (t K n) q = w.val from hqw]
    exact congrArg Subtype.val hw
  have htchart : chartMap H (t K n) (t K n) = 1 := by
    change MvPolynomial.aeval _ (MvPolynomial.X 0) = _
    rw [MvPolynomial.aeval_X]
    exact IsLocalization.Away.mul_invSelf (S := ChartLocalization H (t K n)) (quotientMap H (t K n))
  have htp : (t K n ^ (d + j)).IsHomogeneous (d + j) := by
    simpa using ht.pow (d + j)
  have hgp : (g * q).IsHomogeneous (d + j) := hg.mul hq
  have heq' : quotientMap H (t K n ^ (d + j)) = quotientMap H (g * q) := by
    apply fractionInjective H (t K n) hreg (d + j)
    rw [← chartMap_homogeneous htp, ← chartMap_homogeneous hgp, heq, map_pow, htchart, one_pow]
  have hsub : t K n ^ (d + j) - g * q ∈ H :=
    Ideal.Quotient.eq.mp heq'
  have hprod : g * q ∈ Ideal.span ({g} : Set (S K n)) := by
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton g))
  exact (sub_add_cancel (t K n ^ (d + j)) (g * q)) ▸
    Ideal.add_mem _ (Ideal.mem_sup_left hsub) (Ideal.mem_sup_right hprod)

theorem lastHypersurface : _root_.Specs.JointGeometry.GEO02.Last.lastHypersurfaceType.{u} := by
  intro K _ _ n d V G hadm hV hlength hproper
  let H := I G n
  let m := degree (quotientMap H)
  have hdim : ringKrullDim (S K n ⧸ H) = (1 : WithBot ℕ∞) := by
    have hd := Purity.residualDimension hadm hlength.ge (Nat.le_succ n) hproper
    rwa [Nat.add_sub_cancel_left] at hd
  have ht : (t K n).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  have hreg : Function.Injective (quotientMap H (t K n) * ·) :=
    saturation_t_regular (J G n)
  obtain ⟨hm, hfinite, _, hfull⟩ := interpolation H (t K n)
    (admissible_residual_isHomogeneous hadm n) hdim ht hreg
  let := hfinite
  change 0 < m at hm
  obtain ⟨g, hg, hregular⟩ := exists_regular_form hadm.1 hV G n hproper
  have hgh : g.IsHomogeneous d := hadm.1 hg
  have hunit := chartUnit hgh hregular
  have hpower := liftChartInverse hgh ht hreg (hfull (m - 1) le_rfl) hunit
  have he : d + (m - 1) = m + d - 1 := by omega
  exact ⟨hm, g, hg, hunit, he ▸ hpower⟩

end JointGeometry.GEO02.Last
