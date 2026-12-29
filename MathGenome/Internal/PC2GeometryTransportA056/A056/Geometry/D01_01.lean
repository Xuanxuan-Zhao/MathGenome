import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D01_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBMInterior

noncomputable section
open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace
namespace A056.Geometry
open BMInterior
namespace BMBody
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

lemma zero_iff (hd : 1 ≤ Module.finrank ℝ V) (K : ConvexBody V) :
    R K = 0 ↔ ¬ (interior (K : Set V)).Nonempty := by
  have hn : 0 < (Module.finrank ℝ V : ℝ) := by exact_mod_cast hd
  constructor
  · exact fun e h => (Real.rpow_pos_of_pos (positive K h) _).ne' e
  intro h
  have hz := nonpos_iff_eq_zero.mp
    (not_lt.mp (mt (volume_pos_iff_interior_nonempty _ K.isCompact K.convex).mp h))
  unfold R Measure.real
  rw [hz, ENNReal.toReal_zero, Real.zero_rpow (by positivity)]

lemma mixed (hd : 1 ≤ Module.finrank ℝ V) (K L : ConvexBody V)
    (hi : (interior (K : Set V)).Nonempty) (hj : ¬ (interior (L : Set V)).Nonempty)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * R K + b * R L ≤ R (a • K + b • L) ∧
    (a * R K + b * R L = R (a • K + b • L) ↔ ∃ x : V, (L : Set V) = {x}) := by
  obtain ⟨x,hx⟩ := L.nonempty
  let A := a • K + pt (b • x)
  let B := a • K + b • L
  have sub : (A : Set V) ⊆ (B : Set V) := by
    apply Set.add_subset_add_left
    exact singleton_subset_iff.mpr (Set.smul_mem_smul_set hx)
  have e : a * R K + b * R L = R A := by
    rw [(zero_iff hd L).2 hj, mul_zero, add_zero]
    exact ((shift _ _).trans (scale hd K ha.le)).symm
  rw [e]
  have le : R A ≤ R B :=
    Real.rpow_le_rpow measureReal_nonneg (measureReal_mono sub B.isCompact.measure_lt_top.ne)
      (by positivity)
  refine ⟨le, ?_, ?_⟩
  · intro he
    have pos : 0 < R B := by
      have hp : 0 < R K := Real.rpow_pos_of_pos (positive K hi) _
      apply lt_of_lt_of_le _ le
      rw [← e, (zero_iff hd L).2 hj, mul_zero, add_zero]
      exact mul_pos ha hp
    have hB := of_not_not (mt (zero_iff hd B).mpr pos.ne')
    have eq : A = B := by
      by_contra h
      have lt := volume_lt_of_ssubset _ A.isCompact A.convex _ B.isCompact B.convex
        ⟨sub, fun rev => h (SetLike.ext' (Subset.antisymm sub rev))⟩ hB
      exact (ENNReal.toReal_strict_mono B.isCompact.measure_lt_top.ne lt).ne (inj hd A B he)
    suffices hh : L = pt x from ⟨x, by rw [hh]; rfl⟩
    apply eq_support
    intro u _
    have hu := congrArg (fun C => bodySupport C u) eq
    change bodySupport (a • K + pt (b • x)) u = bodySupport (a • K + b • L) u at hu
    rw [support_add, support_add, pt_support, real_inner_smul_left, support_smul L b hb.le] at hu
    rw [pt_support]
    exact (mul_left_cancel₀ hb.ne' (add_left_cancel hu)).symm
  · rintro ⟨y,hy⟩
    have hyx : x = y := by simpa [hy] using (show x ∈ (L : Set V) from hx)
    subst y
    have eq : b • L = pt (b • x) := SetLike.ext' (by
      rw [ConvexBody.coe_smul, hy, Set.smul_set_singleton]; rfl)
    rw [eq]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma scaled_span (S : Set V) {a : ℝ} (ha : a ≠ 0) :
    vectorSpan ℝ (a • S) = vectorSpan ℝ S := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨x,hx,rfl⟩, _, ⟨y,hy,rfl⟩, rfl⟩
    change a • x - a • y ∈ vectorSpan ℝ S
    rw [← smul_sub]
    exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hx hy)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have h : a • x - a • y ∈ vectorSpan ℝ (a • S) :=
      vsub_mem_vectorSpan ℝ (smul_mem_smul_set hx) (smul_mem_smul_set hy)
    rw [← smul_sub] at h
    change x - y ∈ vectorSpan ℝ (a • S)
    simpa only [inv_smul_smul₀ ha] using (vectorSpan ℝ (a • S)).smul_mem a⁻¹ h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma sum_span (S T : Set V) (hs : S.Nonempty) (ht : T.Nonempty) :
    vectorSpan ℝ (S + T) = vectorSpan ℝ S ⊔ vectorSpan ℝ T := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨x,hx,y,hy,rfl⟩, _, ⟨z,hz,w,hw,rfl⟩, rfl⟩
    change x + y - (z + w) ∈ vectorSpan ℝ S ⊔ vectorSpan ℝ T
    rw [add_sub_add_comm]
    exact Submodule.mem_sup.mpr ⟨_,vsub_mem_vectorSpan ℝ hx hz,_,vsub_mem_vectorSpan ℝ hy hw,rfl⟩
  · apply sup_le
    · obtain ⟨z,hz⟩ := ht
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      have h : x + z - (y + z) ∈ vectorSpan ℝ (S + T) :=
        vsub_mem_vectorSpan ℝ (add_mem_add hx hz) (add_mem_add hy hz)
      rw [add_sub_add_right_eq_sub] at h
      exact h
    · obtain ⟨z,hz⟩ := hs
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      have h : z + x - (z + y) ∈ vectorSpan ℝ (S + T) :=
        vsub_mem_vectorSpan ℝ (add_mem_add hz hx) (add_mem_add hz hy)
      rw [add_sub_add_left_eq_sub] at h
      exact h

lemma degenerate (hd : 1 ≤ Module.finrank ℝ V) (K L : ConvexBody V)
    (hi : ¬ (interior (K : Set V)).Nonempty) (hj : ¬ (interior (L : Set V)).Nonempty)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * R K + b * R L ≤ R (a • K + b • L) ∧
    (a * R K + b * R L = R (a • K + b • L) ↔
      vectorSpan ℝ (K : Set V) ⊔ vectorSpan ℝ (L : Set V) ≠ ⊤) := by
  let C := a • K + b • L
  have hv : vectorSpan ℝ (C : Set V) =
      vectorSpan ℝ (K : Set V) ⊔ vectorSpan ℝ (L : Set V) := by
    rw [show C = a • K + b • L from rfl, ConvexBody.coe_add,
      sum_span _ _ (a • K).nonempty (b • L).nonempty,
      ConvexBody.coe_smul, ConvexBody.coe_smul, scaled_span _ ha.ne', scaled_span _ hb.ne']
  rw [(zero_iff hd K).2 hi, (zero_iff hd L).2 hj, mul_zero, mul_zero, add_zero]
  refine ⟨Real.rpow_nonneg measureReal_nonneg _, ?_⟩
  rw [eq_comm, zero_iff hd C, C.convex.interior_nonempty_iff_affineSpan_eq_top,
    ← hv, ← direction_affineSpan,
    ne_eq, AffineSubspace.direction_eq_top_iff_of_nonempty (C.nonempty.mono (subset_affineSpan ℝ _))]

end BMBody

open BMBody in
theorem brunn_minkowski : D01_01Spec.brunn_minkowski := by
  intro V _ _ _ _ _ hd K L s hs
  dsimp only
  rcases hs.1.eq_or_lt with h | h
  · subst s
    simp [zero_scale]
  rcases hs.2.eq_or_lt with g | g
  · subst s
    simp [zero_scale]
  have ha := sub_pos.mpr g
  by_cases hi : (interior (K : Set V)).Nonempty
  · by_cases hj : (interior (L : Set V)).Nonempty
    · have H := bm_interior hd K L hi hj s hs
      exact ⟨H.1, fun ht => ⟨fun _ _ => H.2 ht, fun _ n => (n hj).elim,
        fun n => (n hi).elim, fun n => (n hi).elim⟩⟩
    · have H := mixed hd K L hi hj ha h
      exact ⟨H.1, fun _ => ⟨fun _ j => (hj j).elim, fun _ _ => H.2,
        fun n => (n hi).elim, fun n => (n hi).elim⟩⟩
  · by_cases hj : (interior (L : Set V)).Nonempty
    · have H := mixed hd L K hj hi h ha
      rw [add_comm (s * R L), add_comm (s • L)] at H
      exact ⟨H.1, fun _ => ⟨fun i => (hi i).elim, fun i => (hi i).elim,
        fun _ _ => H.2, fun _ n => (n hj).elim⟩⟩
    · have H := degenerate hd K L hi hj ha h
      exact ⟨H.1, fun _ => ⟨fun i => (hi i).elim, fun i => (hi i).elim,
        fun _ j => (hj j).elim, fun _ _ => H.2⟩⟩

end A056.Geometry
