import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMinimaLower
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAttainMinima
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeIndex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Convex.Combination

open scoped Pointwise ENNReal
open MeasureTheory Module
namespace A056.Geometry
open GLattice
variable {n : ℕ}

private theorem volume_cross (n : ℕ) :
    euclideanVolume n {x : E n | ∑ i, |x i| < 1} =
      ENNReal.ofReal ((2 : ℝ)^n / n.factorial) := by
  let D := {x : Fin n → ℝ | ∑ i, |x i| < 1}
  have hD : MeasurableSet D := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  change volume (WithLp.ofLp ⁻¹' D : Set (E n)) = _
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hD.nullMeasurableSet]
  simpa only [Real.rpow_one, Fintype.card_fin, div_one, Real.Gamma_nat_eq_factorial,
    Real.Gamma_add_one (one_ne_zero : (1 : ℝ) ≠ 0), Real.Gamma_one, mul_one] using
    volume_sum_rpow_lt_one (Fin n) (p := 1) le_rfl

private theorem signed_sum_mem (K : ConvexBody (E n))
    (hs : -(K : Set (E n)) = (K : Set (E n)))
    (v : Fin n → E n) (hv : ∀ i, v i ∈ K)
    (x : E n) (hx : ∑ i, |x i| < 1) :
    ∑ i, x i • v i ∈ (K : Set (E n)) := by
  have hn (y : E n) (hy : y ∈ (K : Set (E n))) : -y ∈ (K : Set (E n)) := by
    rw [← hs]
    simpa using hy
  obtain ⟨y,hy⟩ := K.nonempty
  have hzero := K.convex.midpoint_mem hy (hn y hy)
  rw [midpoint_self_neg] at hzero
  let w : Option (Fin n) → ℝ := fun o => Option.elim o (1 - ∑ i, |x i|) (fun i => |x i|)
  let z : Option (Fin n) → E n := fun o => Option.elim o 0 (fun i => if 0 ≤ x i then v i else -v i)
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    rintro (_|i) _
    · exact sub_nonneg.mpr hx.le
    · exact abs_nonneg _
  have hz : ∀ i ∈ Finset.univ, z i ∈ (K : Set (E n)) := by
    rintro (_|i) _
    · exact hzero
    · change (if 0 ≤ x i then v i else -v i) ∈ (K : Set (E n))
      split
      · exact hv i
      · exact hn _ (hv i)
  have h := K.convex.sum_mem hw (by simp [Fintype.sum_option, w]) hz
  have he (i : Fin n) : w (some i) • z (some i) = x i • v i := by
    by_cases hi : 0 ≤ x i
    · simp [w,z,hi,abs_of_nonneg hi]
    · simp [w,z,hi,abs_of_neg (lt_of_not_ge hi)]
  rw [Fintype.sum_option] at h
  simp only [he, show z none = 0 from rfl, smul_zero, zero_add] at h
  exact h

theorem minimaLower (K : ConvexBody (E n)) (B : E n ≃ₗ[ℝ] E n)
    (hs : -(K : Set (E n)) = (K : Set (E n)))
    (hi : (interior (K : Set (E n))).Nonempty) :
    ENNReal.ofReal ((2 : ℝ)^n / n.factorial) * covolume B ≤
      euclideanVolume n (K : Set (E n)) *
        ENNReal.ofReal (∏ i, successiveMinimum K (lattice B) i) := by
  obtain ⟨hp, -, u, hu, hm⟩ := attainMinima K (lattice B) ⟨B,rfl⟩ hs hi
  let t := successiveMinimum K (lattice B)
  have ht : 0 ≤ ∏ i, t i := Finset.prod_nonneg fun i _ => (hp i).le
  have hrep (i : Fin n) : ∃ y ∈ (K : Set (E n)), t i • y = u i := (hm i).2
  choose v hv he using hrep
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let a := basisOfLinearIndependentOfCardEqFinrank' u hu (by simp)
  let C := b.equiv a (Equiv.refl _)
  have hC (i : Fin n) : C (b i) = u i := by
    simp [C,a]
  have hsub : lattice C ≤ lattice B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change C (b i) ∈ lattice B
    rw [hC]
    exact (hm i).1
  obtain ⟨hidx,hcov⟩ := covolume_index B C hsub
  have hle : covolume B ≤ covolume C := by
    rw [hcov]
    exact le_mul_of_one_le_left' (by exact_mod_cast (Nat.succ_le_of_lt hidx))
  let f : E n →ₗ[ℝ] E n := b.constr ℝ v
  have hf (i : Fin n) : f (b i) = v i := b.constr_basis ℝ v i
  have hd (g : E n →ₗ[ℝ] E n) : b.det (g ∘ b) = g.det := by
    rw [b.det_comp, b.det_self, mul_one]
  have hdet : C.toLinearMap.det = (∏ i, t i) * f.det := by
    rw [← hd, ← hd f, show C.toLinearMap ∘ b = fun i => t i • (f ∘ b) i by
      funext i
      exact (hC i).trans ((he i).symm.trans (congrArg (t i • ·) (hf i).symm)),
      AlternatingMap.map_smul_univ, smul_eq_mul]
  let D := {x : E n | ∑ i, |x i| < 1}
  have hinc : f '' D ⊆ (K : Set (E n)) := by
    rintro _ ⟨x,hx,rfl⟩
    have hex : ∑ i, x i • b i = x := by
      simpa only [b, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr] using b.sum_repr x
    rw [← hex, map_sum]
    simp only [map_smul, hf]
    exact signed_sum_mem K hs v hv x hx
  have hvol := measure_mono (μ := euclideanVolume n) hinc
  rw [Measure.addHaar_image_linearMap, show euclideanVolume n D = _ from volume_cross n] at hvol
  apply (mul_le_mul_right hle _).trans
  rw [covolume_eq_det, hdet, abs_mul, abs_of_nonneg ht, ENNReal.ofReal_mul ht]
  rw [mul_comm (ENNReal.ofReal (∏ i, t i)), ← mul_assoc, mul_comm _ (ENNReal.ofReal |f.det|)]
  exact mul_le_mul_left hvol _

end A056.Geometry
