import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D02_A02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarBound
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GReverseShear

noncomputable section
open Set MeasureTheory
open scoped Pointwise RealInnerProductSpace
namespace A056.Geometry
open PolarBound
variable {n : ℕ}


local notation "V(" K ")" => volume (K : Set (E n)) * volume (diamondPolar (K : Set (E n)))

/-- Induct on the axes still to be processed. At equality each new step
has zero translation, so its rigidity implication runs backwards. -/
private lemma reverseChain (hn : 2 ≤ n) (s : Finset (Fin n)) (K : ConvexBody (E n))
    (hi : (interior (K : Set (E n))).Nonempty) (hs : santaloPoint (K : Set (E n)) = 0)
    (eq : V(K) = κ n ^ 2)
    (sym : ∀ j ∉ s, (ℝ ∙ axis j)ᗮ.reflection '' (K : Set (E n)) = (K : Set (E n))) :
    IsCenteredEllipsoid (K : Set (E n)) := by
  induction s using Finset.induction_on generalizing K with
  | empty =>
    refine (unconditionalPolarVolume (by omega : 1 ≤ n) _ K.isCompact K.convex hi ?_).2 eq
    intro j x hx
    rw [← reflection_axis]
    exact (sym j (by simp)).subset ⟨x, hx, rfl⟩
  | @insert i s his ih =>
    obtain ⟨_, _, _, z, _, _, _, L, hL, lz, ls, reflL, keep, kl, rigid⟩ :=
      polarStep hn K hi hs (axis i) (axes.1 i)
    have li : (interior (L : Set (E n))).Nonempty := ⟨0, lz⟩
    have same := le_antisymm kl ((bound hn L li ls).trans eq.ge)
    have ell : IsCenteredEllipsoid (L : Set (E n)) := by
      apply ih L li ls (same.symm.trans eq)
      intro j hj
      by_cases h : j = i
      · subst j
        exact reflL
      exact (keep (axis j) (axes.inner_eq_zero h)
        (sym j (by simp [h, hj]))).2
    have neg := ((polarBound hn K hi hs).2 eq).2
    have hneg : -(K : Set (E n)) = (K : Set (E n)) := by
      ext x
      change -x ∈ K ↔ x ∈ K
      exact ⟨fun hx => by simpa using neg (-x) hx, neg x⟩
    have hz := (rigid same).1
    rw [hz] at hL
    simp only [sub_zero, image_id'] at hL
    apply reverseShear hn K hi hs hneg (axis i) (axes.1 i)
    · rw [← hL]
      exact same
    · rw [← hL]
      exact ell

lemma centeredEllipsoid_product {C : Set (E n)} (h : IsCenteredEllipsoid C) :
    volume C * volume (diamondPolar C) = κ n ^ 2 := by
  obtain ⟨T, rfl⟩ := h
  let B := (unitBody (E n) : Set (E n))
  have self : diamondPolar B = B := by
    obtain ⟨lo, hi⟩ := diamondPolar_bounds (K := B) zero_lt_one le_rfl
      (Subset.refl _) (Subset.refl _)
    rw [inv_one] at lo hi
    exact Subset.antisymm hi lo
  let v := stdOrthonormalBasis ℝ (E n)
  have hd : LinearMap.det (LinearMap.adjoint T.symm.toLinearMap) = T.det.val⁻¹ := by
    rw [← LinearMap.det_toMatrix v.toBasis, LinearMap.toMatrix_adjoint v v,
      Matrix.det_conjTranspose, LinearMap.det_toMatrix, star_trivial,
      ← LinearEquiv.coe_det, LinearEquiv.det_symm, map_inv, Units.val_inv_eq_inv_val]
  change volume (T '' B) * volume (diamondPolar (T '' B)) = volume B ^ 2
  rw [diamondPolar_image, self, Measure.addHaar_image_linearMap, hd, abs_inv]
  change volume (T.toLinearMap '' B) * _ = _
  rw [Measure.addHaar_image_linearMap, ← LinearEquiv.coe_det, mul_mul_mul_comm,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (abs_ne_zero.mpr T.det.ne_zero),
    ENNReal.ofReal_one, one_mul, sq]

/-- The affine reflection exchanging the two endpoints fixes the minimizer. -/
private lemma interval_neg (K : ConvexBody (E 1))
    (hi : (interior (K : Set (E 1))).Nonempty)
    (hs : santaloPoint (K : Set (E 1)) = 0) : ∀ x ∈ K, -x ∈ K := by
  let p : E 1 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap
  have hp : Continuous p := p.continuous_of_finiteDimensional
  obtain ⟨a, ha, hmin⟩ := K.isCompact.exists_isMinOn K.nonempty hp.continuousOn
  obtain ⟨b, hb, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty hp.continuousOn
  have sub : Icc (p a) (p b) ⊆ p '' (K : Set (E 1)) := by
    rw [← segment_eq_Icc (isMinOn_iff.mp hmin b hb)]
    exact (K.convex.linear_image p).segment_subset (mem_image_of_mem p ha) (mem_image_of_mem p hb)
  have flip (x : E 1) (hx : x ∈ K) : -x + (a + b) ∈ K := by
    have h : p (-x + (a + b)) ∈ Icc (p a) (p b) := by
      rw [map_add, map_neg, map_add]
      constructor <;> linarith [isMinOn_iff.mp hmin x hx, isMaxOn_iff.mp hmax x hx]
    obtain ⟨y, hy, he⟩ := sub h
    have e : y = -x + (a + b) := by
      ext i
      rw [Subsingleton.elim i 0]
      exact he
    exact e ▸ hy
  let T : E 1 ≃ₗ[ℝ] E 1 := LinearEquiv.neg ℝ
  have inv : (fun x => T x + (a + b)) '' (K : Set (E 1)) = (K : Set (E 1)) := by
    refine Subset.antisymm (image_subset_iff.mpr flip) ?_
    intro x hx
    refine ⟨_, flip x hx, ?_⟩
    change -(-x + (a + b)) + (a + b) = x
    abel
  have fix := santaloPoint_affine K hi T (a + b)
  rw [inv, hs, map_zero, zero_add] at fix
  intro x hx
  simpa only [← fix, add_zero] using flip x hx

theorem minimizingPolarProduct : minimizingPolarProductSpec := by
  intro n hn K C h0 hm
  haveI : NeZero n := ⟨by omega⟩
  have hi : (interior C).Nonempty := ⟨0, h0⟩
  have hs := (((santaloPoint_minimum K hi).2 0 h0).mp hm).symm
  suffices volume C * volume (diamondPolar C) ≤ κ n ^ 2 ∧
      (volume C * volume (diamondPolar C) = κ n ^ 2 → IsCenteredEllipsoid C) from
    ⟨this.1, this.2, centeredEllipsoid_product⟩
  by_cases h : 2 ≤ n
  · exact ⟨bound h K hi hs, fun eq => reverseChain h Finset.univ K hi hs eq (by simp)⟩
  have en : n = 1 := by omega
  subst n
  apply unconditionalPolarVolume hn _ K.isCompact K.convex hi
  intro i x hx
  have e : LogBody.flipSigns (fun j => decide (j = i)) x = -x := by
    ext j
    simp [LogBody.flipSigns, Subsingleton.elim j i]
  rw [e]
  exact interval_neg K hi hs x hx

end A056.Geometry
