import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FullColumnArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LipschitzImageMeasurable
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.GramVolumes
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AFFINE_PIECES

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
namespace A056
variable {m n : ℕ} {U S : Set (E m)} {f : E m → E n}

private theorem compare_images {g : E m → E n} {L : ℝ} (hp : 0 < L)
    (hg : InjOn g S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ L * ‖g x - g y‖) :
    H m (f '' S) ≤ ENNReal.ofReal (L ^ m) * H m (g '' S) := by
  let F := fun z => f (invFunOn g S z)
  have he : ∀ x ∈ S, F (g x) = f x := fun x hx =>
    congrArg f (hg.leftInvOn_invFunOn hx)
  have hi : F '' (g '' S) = f '' S := by
    rw [image_image]
    exact image_congr he
  have hl : LipschitzOnWith L.toNNReal F (g '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [he x hx, he y hy, dist_eq_norm, dist_eq_norm]
    rw [Real.coe_toNNReal _ hp.le]
    exact h x hx y hy
  have hb := H_image_le_lipschitz hl (Nat.cast_nonneg m)
  rw [hi, ENNReal.rpow_natCast] at hb
  rw [ENNReal.ofReal_pow hp.le]
  exact hb

private theorem compare_integrals (hS : NullMeasurableSet S (euclideanVolume m))
    {a b : E m → ℝ} {K : ℝ} (hk : 0 ≤ K) (h : ∀ x ∈ S, a x ≤ K * b x) :
    (∫⁻ x in S, ENNReal.ofReal (a x) ∂euclideanVolume m) ≤
    ENNReal.ofReal K * ∫⁻ x in S, ENNReal.ofReal (b x) ∂euclideanVolume m := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem₀ hS] with x hx
  rw [← ENNReal.ofReal_mul hk]
  exact ENNReal.ofReal_le_ofReal (h x hx)

private theorem piece_bounds {L : ℝ} (hL : 1 < L)
    (hS : NullMeasurableSet S (euclideanVolume m))
    (hd : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (A : E m →L[ℝ] E n) (ha : Injective A)
    (der : ∀ x ∈ S, ∀ v, L⁻¹ * ‖A v‖ ≤ ‖fderiv ℝ f x v‖ ∧ ‖fderiv ℝ f x v‖ ≤ L * ‖A v‖)
    (sec : ∀ x ∈ S, ∀ y ∈ S,
      L⁻¹ * ‖A (x-y)‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ L * ‖A (x-y)‖) :
    InjOn f S ∧
    (∫⁻ x in S, columnJacobianAtENNReal f x ∂euclideanVolume m) ≤
      ENNReal.ofReal (L ^ (m+m)) * H m (f '' S) ∧
    H m (f '' S) ≤ ENNReal.ofReal (L ^ (m+m)) *
      ∫⁻ x in S, columnJacobianAtENNReal f x ∂euclideanVolume m := by
  have hp : 0 < L := zero_lt_one.trans hL
  have low : ∀ x ∈ S, ∀ y ∈ S, ‖A x - A y‖ ≤ L * ‖f x - f y‖ := by
    intro x hx y hy
    rw [← map_sub]
    exact (inv_mul_le_iff₀ hp).mp (sec x hx y hy).1
  have inj : InjOn f S := by
    intro x hx y hy e
    have h := low x hx y hy
    rw [e, sub_self, norm_zero, mul_zero] at h
    exact ha (sub_eq_zero.mp (norm_le_zero_iff.mp h))
  have up := compare_images (f := f) hp (ha.injOn (s := S)) (by
    intro x hx y hy
    rw [← map_sub]
    exact (sec x hx y hy).2)
  have lo := compare_images hp inj low
  have jac (x) (hx : x ∈ S) := GramVolumes.comparison A (fderiv ℝ f x) L hL.le (der x hx)
  have jup := compare_integrals hS (a := columnJacobianAt f) (b := fun _ => columnJacobian A)
    (pow_nonneg hp.le m) (by
      intro x hx
      rw [columnJacobianAt, ite_eq_left (hd x hx)]
      exact (jac x hx).2)
  have jlo := compare_integrals hS (b := columnJacobianAt f) (a := fun _ => columnJacobian A)
    (pow_nonneg hp.le m) (by
      intro x hx
      rw [columnJacobianAt, ite_eq_left (hd x hx)]
      have h := (jac x hx).1
      rw [inv_pow] at h
      exact (inv_mul_le_iff₀ (pow_pos hp m)).mp h)
  rw [GramVolumes.image, lebesgueVolume_apply] at up lo
  rw [setLIntegral_const] at jup jlo
  rw [pow_add, ENNReal.ofReal_mul (pow_nonneg hp.le m), mul_assoc, mul_assoc]
  exact ⟨inj, jup.trans (mul_le_mul_right lo _), up.trans (mul_le_mul_right jlo _)⟩

theorem fiber_count_partition {T : ℕ → Set (E m)}
    (hu : (⋃ i, T i) = S) (hd : Pairwise (Disjoint on T))
    (hi : ∀ i, InjOn f (T i)) (y : E n) :
    ((fiber S f y).encard : ℝ≥0∞) =
      ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  let B := fun i => fiber (T i) f y
  have hb (i) : (B i).Subsingleton := by
    intro x hx z hz
    exact hi i hx.1 hz.1 (hx.2.trans hz.2.symm)
  have hm (i) := (hb i).measurableSet
  have hd' : Pairwise (Disjoint on B) := by
    intro i j hij
    exact (hd hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  have eq : fiber S f y = ⋃ i, B i := by
    rw [← hu]
    ext x
    simp [B, fiber, exists_and_right]
  rw [eq, ← Measure.count_apply (MeasurableSet.iUnion hm), measure_iUnion hd' hm]
  apply tsum_congr
  intro i
  by_cases hy : y ∈ f '' T i
  · rw [indicator_of_mem hy]
    obtain ⟨x,hx,hxy⟩ := hy
    have hx' : x ∈ B i := ⟨hx,hxy⟩
    rw [show B i = {x} from (hb i).eq_singleton_of_mem hx']
    simp
  · have hem : B i = ∅ := eq_empty_of_forall_notMem fun x hx => hy ⟨x,hx.1,hx.2⟩
    rw [indicator_of_notMem hy, hem, measure_empty]

private theorem squeeze_factor (k : ℕ) {a b : ℝ≥0∞}
    (h : ∀ L : ℝ, 1 < L → a ≤ ENNReal.ofReal (L ^ k) * b) : a ≤ b := by
  have ht : Tendsto (fun L : ℝ => ENNReal.ofReal (L ^ k)) (𝓝[>] 1) (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 1)).pow k)
  have ht' := ENNReal.Tendsto.mul_const (b := b) ht (Or.inl one_ne_zero)
  rw [one_mul] at ht'
  exact ge_of_tendsto ht' (eventually_mem_nhdsWithin.mono fun L hL => h L hL)

theorem fullColumnArea : FullColumnAreaSpec.fullColumnArea := by
  intro m n _ _ U S f hU hf hS hsub
  let C := fun y => ((fiber S f y).encard : ℝ≥0∞)
  let J := columnJacobianAtENNReal f
  have bounds (L : ℝ) (hL : 1 < L) :
      AEMeasurable C (H m) ∧
      (∫⁻ x in S, J x ∂euclideanVolume m) ≤ ENNReal.ofReal (L ^ (m+m)) * ∫⁻ y, C y ∂H m ∧
      (∫⁻ y, C y ∂H m) ≤ ENNReal.ofReal (L ^ (m+m)) * ∫⁻ x in S, J x ∂euclideanVolume m := by
    obtain ⟨P, hm, hd, hu, hc⟩ := full_rank_pieces hU hf hL
    let T := fun i => S ∩ P i
    have mt (i) : NullMeasurableSet (T i) (euclideanVolume m) :=
      hS.inter (hm i).nullMeasurableSet
    have dt : Pairwise (Disjoint on T) := fun _ _ hij =>
      (hd hij).mono inter_subset_right inter_subset_right
    have ut : (⋃ i, T i) = S := by
      unfold T
      rw [← inter_iUnion, hu, inter_eq_self_of_subset_left hsub]
    have pieces (i : ℕ) :
        InjOn f (T i) ∧
        (∫⁻ x in T i, J x ∂euclideanVolume m) ≤ ENNReal.ofReal (L ^ (m+m)) * H m (f '' T i) ∧
        H m (f '' T i) ≤ ENNReal.ofReal (L ^ (m+m)) * ∫⁻ x in T i, J x ∂euclideanVolume m := by
      rcases (T i).eq_empty_or_nonempty with e | he
      · simp [e]
      obtain ⟨A,ha,der,sec⟩ := hc i (he.mono inter_subset_right)
      exact piece_bounds hL (mt i) (fun _ hx => (hsub hx.1).1.2) A ha
        (fun x hx => der x hx.2) (fun x hx y hy => sec x hx.2 y hy.2)
    have mi (i) : NullMeasurableSet (f '' T i) (H m) :=
      nullMeasurableSet_image_of_locallyLipschitzOn hf (fun _ hx => (hsub hx.1).1.1) (mt i)
    let I := fun i => (f '' T i).indicator (fun _ => (1 : ℝ≥0∞))
    have ai (i) : AEMeasurable (I i) (H m) := aemeasurable_const.indicator₀ (mi i)
    have ce : C = fun y => ∑' i, I i y :=
      funext (fiber_count_partition ut dt (fun i => (pieces i).1))
    refine ⟨ce.symm ▸ AEMeasurable.ennreal_tsum ai, ?_⟩
    have ic : (∫⁻ y, C y ∂H m) = ∑' i, H m (f '' T i) := by
      rw [ce, lintegral_tsum ai]
      apply tsum_congr
      intro i
      unfold I
      rw [lintegral_indicator₀ (mi i), setLIntegral_const, one_mul]
    have ij := lintegral_iUnion₀ mt dt.aedisjoint J
    rw [ut] at ij
    rw [ic, ij, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact ⟨ENNReal.tsum_le_tsum fun i => (pieces i).2.1,
      ENNReal.tsum_le_tsum fun i => (pieces i).2.2⟩
  exact ⟨(bounds 2 one_lt_two).1, le_antisymm
    (squeeze_factor (m+m) fun L h => (bounds L h).2.1)
    (squeeze_factor (m+m) fun L h => (bounds L h).2.2)⟩

end A056
