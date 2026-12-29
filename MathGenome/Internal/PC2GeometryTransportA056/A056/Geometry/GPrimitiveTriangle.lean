import Mathlib.MeasureTheory.Measure.Haar.Unique
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPrimitiveTriangle
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeIndex
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace A056.GLattice

private abbrev e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private def T : Set (E 2) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

private lemma hull_T : convexHull ℝ ({0, e 0, e 1} : Set (E 2)) = T := by
  apply Subset.antisymm
  · apply convexHull_min
    · rintro _ (rfl | rfl | rfl) <;> simp [T, e, EuclideanSpace.basisFun_apply]
    rintro x ⟨hx,hy,hxy⟩ y ⟨hu,hv,huv⟩ a b ha hb hab
    simp only [T, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by positivity, by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hxy ha, mul_le_mul_of_nonneg_left huv hb]
  rintro x ⟨hx,hy,hxy⟩
  have h := (convex_convexHull ℝ ({0, e 0, e 1} : Set (E 2))).sum_mem
    (t := Finset.univ) (w := ![1 - (x 0 + x 1), x 0, x 1]) (z := ![0, e 0, e 1])
    (by intro i _; fin_cases i <;> simp [hx,hy,hxy])
    (by simp [Fin.sum_univ_succ])
    (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
  convert h using 1
  ext i
  fin_cases i <;> simp [Fin.sum_univ_succ, e, EuclideanSpace.basisFun_apply]

private lemma square_volume :
    euclideanVolume 2 {x : E 2 | ∀ i, x i ∈ Icc (0 : ℝ) 1} = 1 := by
  let D := Set.pi Set.univ fun _ : Fin 2 => Icc (0 : ℝ) 1
  have hD : MeasurableSet D := MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc
  have he : {x : E 2 | ∀ i, x i ∈ Icc (0 : ℝ) 1} = WithLp.ofLp ⁻¹' D := by
    ext x
    simp only [D, Set.mem_pi, mem_univ, forall_true_left, mem_preimage, mem_ofPred_eq]
  have hp := PiLp.volume_preserving_ofLp (Fin 2)
  rw [he, euclideanVolume, ← Measure.map_apply hp.measurable hD, hp.map_eq]
  unfold D
  rw [volume_pi, Measure.pi_pi]
  simp

private lemma volume_T : euclideanVolume 2 T = 1 / 2 := by
  let p : E 2 := WithLp.toLp 2 (fun _ => 1)
  let U := (fun x => p - x) ⁻¹' T
  have hu : euclideanVolume 2 U = euclideanVolume 2 T := by
    simp only [U, sub_eq_add_neg]
    change euclideanVolume 2 (Neg.neg ⁻¹' ((p + ·) ⁻¹' T)) = _
    rw [Measure.measure_preimage_neg, measure_preimage_add]
  have he : T ∪ U = {x : E 2 | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
    ext x
    simp only [T, U, p, mem_union, mem_preimage, mem_ofPred_eq, Fin.forall_fin_two,
      mem_Icc, PiLp.sub_apply]
    constructor
    · rintro (⟨h,k,l⟩ | ⟨h,k,l⟩) <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    rintro ⟨⟨h,k⟩,l,m⟩
    rcases le_total (x 0 + x 1) 1 with r | r
    · exact Or.inl ⟨h,l,r⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  have hd : AEDisjoint (euclideanVolume 2) T U := by
    let f : E 2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap + (EuclideanSpace.proj 1).toLinearMap
    let D := AffineSubspace.mk' (e 0) (LinearMap.ker f)
    have memD (x : E 2) : x ∈ D ↔ x 0 + x 1 = 1 := by
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]
      change x 0 + x 1 = e 0 0 + e 0 1 ↔ _
      simp [e, EuclideanSpace.basisFun_apply]
    have hn : D ≠ ⊤ := by
      intro h
      have := (memD 0).mp (by simp [h])
      simp at this
    refine measure_mono_null ?_ (Measure.addHaar_affineSubspace (euclideanVolume 2) D hn)
    rintro x ⟨⟨_,_,h⟩,_,_,k⟩
    change (1 - x 0) + (1 - x 1) ≤ 1 at k
    exact (memD x).mpr (by linarith)
  have hm : MeasurableSet T := by
    unfold T
    exact (isClosed_le continuous_const (PiLp.continuous_apply _ _ 0)).measurableSet.inter
      ((isClosed_le continuous_const (PiLp.continuous_apply _ _ 1)).measurableSet.inter
      (isClosed_le ((PiLp.continuous_apply _ _ 0).add (PiLp.continuous_apply _ _ 1))
        continuous_const).measurableSet)
  have h := square_volume
  rw [← he, measure_union₀' hm.nullMeasurableSet hd, hu, ← two_mul] at h
  exact (ENNReal.mul_div_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).symm.trans
    (by rw [div_eq_mul_inv, ← mul_assoc, h, div_eq_mul_inv])

private lemma triangle_image (a : E 2) (B : E 2 ≃ₗ[ℝ] E 2) :
    convexHull ℝ ({a, a + columns B 0, a + columns B 1} : Set (E 2)) =
    (a + ·) '' (B.toLinearMap '' T) := by
  rw [← hull_T, LinearMap.image_convexHull, image_insert_eq, image_insert_eq,
    image_singleton, map_zero B.toLinearMap]
  have h := convexHull_vadd (𝕜 := ℝ) a ({0, columns B 0, columns B 1} : Set (E 2))
  change convexHull ℝ ((a + ·) '' ({0, columns B 0, columns B 1} : Set (E 2))) =
    (a + ·) '' convexHull ℝ _ at h
  rw [image_insert_eq, image_insert_eq, image_singleton, add_zero] at h
  exact h

theorem triangle_volume (a : E 2) (B : E 2 ≃ₗ[ℝ] E 2) :
    euclideanVolume 2 (convexHull ℝ ({a, a + columns B 0, a + columns B 1} : Set (E 2))) =
      ENNReal.ofReal |B.toLinearMap.det| / 2 := by
  rw [triangle_image, ← measure_preimage_add (euclideanVolume 2) a,
    preimage_image_eq _ (add_right_injective a), Measure.addHaar_image_linearMap,
    volume_T, div_eq_mul_inv, one_mul, div_eq_mul_inv]

private lemma span_all (a : E 2) (B : E 2 ≃ₗ[ℝ] E 2)
    (L : E 2 ≃ₗ[ℝ] E 2) (ha : a ∈ lattice L) (hle : lattice B ≤ lattice L)
    (hempty : ∀ x ∈ lattice L,
      x ∈ convexHull ℝ ({a, a + columns B 0, a + columns B 1} : Set (E 2)) →
      x ∈ ({a, a + columns B 0, a + columns B 1} : Set (E 2))) :
    lattice B = lattice L := by
  have hc (i : Fin 2) : columns B i ∈ lattice B :=
    Submodule.subset_span (mem_range_self i)
  have inside (z : E 2) (hz : z ∈ T) (hint : B z ∈ lattice L) : B z ∈ lattice B := by
    have h := hempty (a + B z) ((lattice L).add_mem ha hint)
      (by rw [triangle_image]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    simp only [mem_insert_iff, mem_singleton_iff, add_right_inj] at h
    rcases h with h | h | h
    · rw [show B z = 0 from add_left_cancel (h.trans (add_zero a).symm)]; exact (lattice B).zero_mem
    · rw [h]; exact hc 0
    · rw [h]; exact hc 1
  refine le_antisymm hle ?_
  intro x hx
  obtain ⟨y, ⟨⟨⟨z,hz,rfl⟩,hy⟩,hxy⟩, _⟩ := (cell_transversal L B hle).2 x hx
  suffices h : B z ∈ lattice B by
    simpa using (lattice B).add_mem hxy h
  rcases le_or_gt (z 0 + z 1) 1 with h | h
  · exact inside z ⟨(hz 0).1, (hz 1).1, h⟩ hy
  have ht : e 0 + e 1 - z ∈ T := by
    have h₀ := (hz 0).2
    have h₁ := (hz 1).2
    simp [T, e, EuclideanSpace.basisFun_apply]
    all_goals constructor <;> first | linarith | constructor <;> linarith
  have hu := (lattice B).add_mem (hc 0) (hc 1)
  have he : B (e 0 + e 1 - z) = columns B 0 + columns B 1 - B z := by
    rw [map_sub, map_add]; rfl
  have hv := inside _ ht (by rw [he]; exact (lattice L).sub_mem (hle hu) hy)
  rw [he] at hv
  simpa using (lattice B).sub_mem hu hv

theorem primitive_triangle (a b c : E 2) (ha : a ∈ integerGrid) (hb : b ∈ integerGrid)
    (hc : c ∈ integerGrid) (hli : LinearIndependent ℝ ![b - a, c - a])
    (hempty : ∀ x ∈ integerGrid, x ∈ convexHull ℝ ({a,b,c} : Set (E 2)) →
      x ∈ ({a,b,c} : Set (E 2))) :
    euclideanVolume 2 (convexHull ℝ ({a,b,c} : Set (E 2))) = 1 / 2 := by
  let L := LinearEquiv.refl ℝ (E 2)
  have grid : integerGrid = (lattice L : Set (E 2)) := by
    rw [lattice_eq_image]
    exact (image_id _).symm
  rw [grid] at ha hb hc hempty
  let d := basisOfLinearIndependentOfCardEqFinrank hli (by simp [E])
  let B := e.equiv d (Equiv.refl _)
  have col (i : Fin 2) : columns B i = ![b - a, c - a] i := by
    change (e.equiv d (Equiv.refl _)) (e i) = _
    rw [Module.Basis.equiv_apply]
    simp only [d, coe_basisOfLinearIndependentOfCardEqFinrank, Equiv.refl_apply]
  have hle : lattice B ≤ lattice L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [col]
    fin_cases i
    · exact (lattice L).sub_mem hb ha
    · exact (lattice L).sub_mem hc ha
  have h₀ : a + columns B 0 = b := by rw [col]; exact add_sub_cancel _ _
  have h₁ : a + columns B 1 = c := by rw [col]; exact add_sub_cancel _ _
  have heq := span_all a B L ha hle (by rw [h₀,h₁]; exact hempty)
  have hvol := triangle_volume a B
  rw [h₀,h₁, ← covolume_eq_det, covolume_congr B L heq, covolume_eq_det] at hvol
  simpa [L] using hvol

end A056.GLattice
