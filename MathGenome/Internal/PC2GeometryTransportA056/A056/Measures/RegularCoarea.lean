import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RegularCoarea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RowCharts
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LinearSlices
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LipschitzImageMeasurable
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_FIBER_MEASURABILITY

noncomputable section
open Set Function MeasureTheory Filter Module
open scoped ENNReal NNReal Topology
namespace A056
namespace RegularCoarea
variable {n k : ℕ} {S U : Set (E n)} {f : E n → E k} {L : ℝ}

private def Close (c a b : ℝ≥0∞) := a ≤ c * b ∧ b ≤ c * a

private lemma Close.trans {c d a b e : ℝ≥0∞} (h : Close c a b) (g : Close d b e) :
    Close (c*d) a e := by
  constructor
  · rw [mul_assoc]
    exact h.1.trans (mul_le_mul_right g.1 _)
  · rw [mul_comm c d, mul_assoc]
    exact g.2.trans (mul_le_mul_right h.2 _)

private lemma Close.scale {c a b : ℝ≥0∞} (h : Close c a b) (t : ℝ≥0∞) :
    Close c (t*a) (t*b) := by
  unfold Close
  rw [mul_left_comm c t b, mul_left_comm c t a]
  exact ⟨mul_le_mul_right h.1 _, mul_le_mul_right h.2 _⟩

private lemma rowAdj (A : E n →L[ℝ] E k) :
    columnJacobian (ContinuousLinearMap.adjoint A) = rowJacobian A := by
  unfold columnJacobian rowJacobian
  rw [ContinuousLinearMap.adjoint_toLinearMap, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_toLinearMap]

private lemma adjBound (B : E n →L[ℝ] E n) (hp : 0 < L)
    (h : ∀ v, ‖B v‖ ≤ L * ‖v‖) (w : E n) :
    ‖ContinuousLinearMap.adjoint B w‖ ≤ L * ‖w‖ := by
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (B.opNorm_le_bound hp.le h) (norm_nonneg _)

private lemma jacBound (hL : 1 < L) (A : E n →L[ℝ] E k) (B : E n →L[ℝ] E n)
    (hb : Bijective B) (hv : ∀ v, L⁻¹ * ‖v‖ ≤ ‖B v‖ ∧ ‖B v‖ ≤ L * ‖v‖) :
    Close (ENNReal.ofReal L ^ k) (ENNReal.ofReal (rowJacobian (A.comp B)))
      (ENNReal.ofReal (rowJacobian A)) := by
  have hp : 0 < L := zero_lt_one.trans hL
  let e := (LinearEquiv.ofBijective B.toLinearMap hb).toContinuousLinearEquiv
  let C := e.symm.toContinuousLinearMap
  have hbc : B.comp C = ContinuousLinearMap.id ℝ (E n) :=
    ContinuousLinearMap.ext fun x => e.apply_symm_apply x
  have hc (v) : ‖C v‖ ≤ L * ‖v‖ := by
    have t := (inv_mul_le_iff₀ hp).mp (hv (C v)).1
    rwa [show B (C v) = v from e.apply_symm_apply v] at t
  have h := GramVolumes.comparison (ContinuousLinearMap.adjoint A)
    (ContinuousLinearMap.adjoint (A.comp B)) L hL.le (by
      intro x
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
      refine ⟨(inv_mul_le_iff₀ hp).mpr ?_, adjBound B hp (fun v => (hv v).2) _⟩
      have t := adjBound C hp hc (ContinuousLinearMap.adjoint B (ContinuousLinearMap.adjoint A x))
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hbc,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at t
      exact t)
  rw [rowAdj, rowAdj, inv_pow, inv_mul_le_iff₀ (pow_pos hp k)] at h
  unfold Close
  rw [← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (pow_nonneg hp.le k),
    ← ENNReal.ofReal_mul (pow_nonneg hp.le k)]
  exact ⟨ENNReal.ofReal_le_ofReal h.2, ENNReal.ofReal_le_ofReal h.1⟩

private lemma integrate {X : Type} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ᵐ x ∂μ, Close c (a x) (b x)) :
    Close c (∫⁻ x, a x ∂μ) (∫⁻ x, b x ∂μ) := by
  unfold Close
  rw [← lintegral_const_mul' c b hc, ← lintegral_const_mul' c a hc]
  exact ⟨lintegral_mono_ae (h.mono fun _ hx => hx.1),
    lintegral_mono_ae (h.mono fun _ hx => hx.2)⟩

private lemma massBound {h g : E n → E n} (hl : LipschitzOnWith L.toNNReal h S)
    (hg : LipschitzOnWith L.toNNReal g (h '' S)) (hi : LeftInvOn g h S)
    {D : Set (E n)} (hd : D ⊆ S) (m : ℕ) :
    Close (ENNReal.ofReal L ^ m) (H m D) (H m (h '' D)) := by
  have a := H_image_le_lipschitz (hl.mono hd) (Nat.cast_nonneg (α := ℝ) m)
  have b := H_image_le_lipschitz (hg.mono (image_mono hd)) (Nat.cast_nonneg (α := ℝ) m)
  rw [ENNReal.rpow_natCast] at a b
  rw [show g '' (h '' D) = D by
    rw [image_image]
    exact image_congr (show EqOn (fun x => g (h x)) id D from fun _ hx => hi (hd hx))
      |>.trans (image_id D)] at b
  exact ⟨b,a⟩

private lemma plane {A : E n →L[ℝ] E k} (ha : Surjective A)
    (y : E k) (D : Set (E n)) (hd : ∀ x ∈ D, A x = y) :
    ∃ u : E (n-k) → E n, Isometry u ∧ u '' (u ⁻¹' D) = D := by
  let K := A.toLinearMap.ker
  have dim : finrank ℝ K = n-k := by
    have hr : A.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr ha
    have t := A.toLinearMap.finrank_range_add_finrank_ker
    rw [hr, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at t
    unfold K
    omega
  obtain ⟨a, rfl⟩ := ha y
  rw [← dim]
  let b := (stdOrthonormalBasis ℝ K).repr.symm
  refine ⟨fun z => a + (b z : E n), (isometry_add_left a).comp
    (isometry_subtype_coe.comp b.isometry), image_preimage_eq_of_subset ?_⟩
  intro x hx
  have hm : x - a ∈ K := by
    change A (x-a) = 0
    rw [map_sub, hd x hx, sub_self]
  obtain ⟨z,hz⟩ := b.surjective ⟨x-a,hm⟩
  exact ⟨z, by dsimp only; rw [hz]; change a + (x-a) = x; abel⟩

private def Param (L : ℝ) (D : Set (E n)) (d : ℕ) : Prop :=
  ∃ (T : Set (E d)) (v : E d → E n), LipschitzOnWith L.toNNReal v T ∧ v '' T = D

private lemma piece (hkn : k ≤ n) (hL : 1 < L)
    (hs : NullMeasurableSet S (euclideanVolume n))
    (A : E n →L[ℝ] E k) (ha : Surjective A) (h : E n → E n)
    (he : ∀ x, f x = A (h x))
    (hd : ∀ x ∈ S, DifferentiableAt ℝ h x ∧ Bijective (fderiv ℝ h x) ∧
      ∀ v, L⁻¹ * ‖v‖ ≤ ‖fderiv ℝ h x v‖ ∧ ‖fderiv ℝ h x v‖ ≤ L * ‖v‖)
    (hb : ∀ x ∈ S, ∀ z ∈ S,
      L⁻¹ * ‖x-z‖ ≤ ‖h x - h z‖ ∧ ‖h x - h z‖ ≤ L * ‖x-z‖) :
    Close (ENNReal.ofReal L ^ (2*n))
      (∫⁻ x in S, rowJacobianAtENNReal f x ∂euclideanVolume n)
      (∫⁻ y, H (↑(n-k) : ℝ) (fiber S f y) ∂euclideanVolume k) ∧
    ∀ y, Param L (fiber S f y) (n-k) := by
  have hp := zero_lt_one.trans hL
  have low (x) (hx : x ∈ S) (z) (hz : z ∈ S) :=
    (inv_mul_le_iff₀ hp).mp (hb x hx z hz).1
  have inj : InjOn h S := by
    intro x hx z hz eq
    have t := low x hx z hz
    rw [eq, sub_self, norm_zero, mul_zero] at t
    exact sub_eq_zero.mp (norm_le_zero_iff.mp t)
  let g := invFunOn h S
  have hi : LeftInvOn g h S := inj.leftInvOn_invFunOn
  have hl : LipschitzOnWith L.toNNReal h S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hp.le]
    exact (hb x hx z hz).2
  have hg : LipschitzOnWith L.toNNReal g (h '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [hi hx, hi hz, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hp.le]
    exact low x hx z hz
  have sub (y) : fiber S f y ⊆ S := fun _ hx => hx.1
  have eq (y) : h '' fiber S f y = (h '' S) ∩ A ⁻¹' {y} := by
    ext z
    constructor
    · rintro ⟨x,⟨hx,hxy⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(he x).symm.trans hxy⟩
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,(he x).trans hy⟩,rfl⟩
  constructor
  · have j : Close (ENNReal.ofReal L ^ k)
        (∫⁻ x in S, rowJacobianAtENNReal f x ∂euclideanVolume n)
        (∫⁻ _x in S, ENNReal.ofReal (rowJacobian A) ∂euclideanVolume n) := by
      apply integrate (by finiteness)
      filter_upwards [ae_restrict_mem₀ hs] with x hx
      obtain ⟨dh,b,v⟩ := hd x hx
      have t : HasFDerivAt f (A.comp (fderiv ℝ h x)) x := by
        rw [show f = A ∘ h from funext he]
        exact A.hasFDerivAt.comp x dh.hasFDerivAt
      unfold rowJacobianAtENNReal rowJacobianAt
      rw [ite_eq_left t.differentiableAt, t.fderiv]
      exact jacBound hL A _ b v
    rw [setLIntegral_const] at j
    have vol := massBound hl hg hi (Subset.rfl : S ⊆ S) n
    rw [H_eq_lebesgueVolume (h '' S), H_eq_euclideanVolume] at vol
    have hm := nullMeasurableSet_image_of_lipschitzOnWith hl Subset.rfl hs
    rw [H_eq_euclideanVolume] at hm
    have lin := (LinearSlices.formula hkn A _ hm).2
    have sl : Close (ENNReal.ofReal L ^ (n-k))
        (∫⁻ y, H (↑(n-k) : ℝ) ((h '' S) ∩ A ⁻¹' {y}) ∂euclideanVolume k)
        (∫⁻ y, H (↑(n-k) : ℝ) (fiber S f y) ∂euclideanVolume k) := by
      apply integrate (by finiteness)
      apply Eventually.of_forall
      intro y
      have t := massBound hl hg hi (sub y) (n-k)
      rw [eq] at t
      exact ⟨t.2,t.1⟩
    rw [lin] at sl
    have res := (j.trans (vol.scale _)).trans sl
    rw [← pow_add, ← pow_add, show k+n+(n-k) = 2*n by omega] at res
    exact res
  intro y
  obtain ⟨u,hu,hu'⟩ := plane ha y (h '' fiber S f y) (by
    rw [eq]
    exact fun x hx => hx.2)
  refine ⟨u ⁻¹' (h '' fiber S f y), g ∘ u, ?_, ?_⟩
  · have ht : MapsTo u (u ⁻¹' (h '' fiber S f y)) (h '' S) :=
      fun _ hx => image_mono (sub y) hx
    simpa using hg.comp hu.lipschitzWith.lipschitzOnWith ht
  · rw [image_comp, hu', image_image]
    exact (image_congr (show EqOn (fun x => g (h x)) id (fiber S f y) from
      fun _ hx => hi hx.1)).trans (image_id _)

private lemma approx (hk : 1 ≤ k) (hkn : k ≤ n) (ho : IsOpen U)
    (hf : LocallyLipschitzOn U f)
    (hs : S ⊆ (U ∩ {x | DifferentiableAt ℝ f x}) ∩ {x | Surjective (fderiv ℝ f x)})
    (hm : NullMeasurableSet S (euclideanVolume n)) (hL : 1 < L) :
    Close (ENNReal.ofReal L ^ (2*n))
      (∫⁻ x in S, rowJacobianAtENNReal f x ∂euclideanVolume n)
      (∫⁻ y, H (↑(n-k) : ℝ) (fiber S f y) ∂euclideanVolume k) ∧
    ∀ y, ∃ (D : ℕ → Set (E (n-k))) (g : ℕ → E (n-k) → E n),
      (∀ i, LipschitzOnWith L.toNNReal (g i) (D i)) ∧ fiber S f y = ⋃ i, g i '' D i := by
  obtain ⟨P,pm,pd,pu,pc⟩ := row_charts hk hkn ho hf hL
  let Q (i : ℕ) := S ∩ P i
  have qm (i) : NullMeasurableSet (Q i) (euclideanVolume n) :=
    hm.inter (pm i).nullMeasurableSet
  have qd : Pairwise (Disjoint on Q) :=
    fun i j hij => (pd hij).mono inter_subset_right inter_subset_right
  have qu : (⋃ i, Q i) = S := by
    unfold Q
    rw [← inter_iUnion, pu, inter_eq_self_of_subset_left hs]
  have fu (y) : fiber S f y = ⋃ i, fiber (Q i) f y := by
    ext x
    simp only [fiber, mem_ofPred_eq, mem_iUnion]
    rw [exists_and_right, ← mem_iUnion, qu]
  let M (i : ℕ) (y : E k) := H (↑(n-k) : ℝ) (fiber (Q i) f y)
  have cmp (i) : Close (ENNReal.ofReal L ^ (2*n))
      (∫⁻ x in Q i, rowJacobianAtENNReal f x ∂euclideanVolume n)
      (∫⁻ y, M i y ∂euclideanVolume k) ∧ ∀ y, Param L (fiber (Q i) f y) (n-k) := by
    rcases (P i).eq_empty_or_nonempty with e|e
    · have emp : Q i = ∅ := by simp [Q,e]
      constructor
      · simp [Close, M, emp, fiber]
      · intro y
        exact ⟨∅, fun _ => 0, by simp, by simp [emp, fiber]⟩
    obtain ⟨_,_,_,A,h,_,_,ha,_,he,hd,hb⟩ := pc i e
    exact piece hkn hL (qm i) A ha h he (fun x hx => hd x hx.2)
      (fun x hx z hz => hb x hx.2 z hz.2)
  constructor
  · have fm (i) := fiber_measurability hk hkn hf
      (show Q i ⊆ U from fun x hx => (hs hx.1).1.1) (qm i)
    have eq : (∫⁻ y, H (↑(n-k) : ℝ) (fiber S f y) ∂euclideanVolume k) =
        ∑' i, ∫⁻ y, M i y ∂euclideanVolume k := by
      rw [← lintegral_tsum (f := M) (fun i => (fm i).2)]
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun i => (fm i).1)] with y hy
      rw [fu]
      exact measure_iUnion₀ (fun i j hij => ((qd hij).mono
        (show fiber (Q i) f y ⊆ Q i from fun _ h => h.1)
        (show fiber (Q j) f y ⊆ Q j from fun _ h => h.1)).aedisjoint) hy
    have js := lintegral_iUnion₀ qm (fun i j hij => (qd hij).aedisjoint)
      (rowJacobianAtENNReal f)
    rw [qu] at js
    rw [js, eq]
    unfold Close
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact ⟨ENNReal.tsum_le_tsum fun i => (cmp i).1.1,
      ENNReal.tsum_le_tsum fun i => (cmp i).1.2⟩
  intro y
  choose D g hg using fun i => (cmp i).2 y
  exact ⟨D,g,fun i => (hg i).1, (fu y).trans (iUnion_congr fun i => (hg i).2.symm)⟩

private lemma squeeze {a b : ℝ≥0∞} {m : ℕ}
    (h : ∀ L : ℝ, 1 < L → a ≤ ENNReal.ofReal L ^ m * b) : a ≤ b := by
  have t : Tendsto (fun L : ℝ => ENNReal.ofReal L ^ m) (𝓝[>] 1) (𝓝 1) := by
    simpa using (ENNReal.Tendsto.pow (n := m) (ENNReal.tendsto_ofReal
      (tendsto_nhdsWithin_of_tendsto_nhds (a := (1 : ℝ)) (s := Ioi (1 : ℝ)) tendsto_id)))
  have lim := ENNReal.Tendsto.mul_const (b := b) t (Or.inl one_ne_zero)
  rw [one_mul] at lim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds lim
    (eventually_mem_nhdsWithin.mono fun L hL => h L hL)

end RegularCoarea
open RegularCoarea

theorem regular_coarea : RegularCoareaSpec.statement := by
  intro n k hk hkn U S f ho hf hs hm
  have t := fun {L : ℝ} (hL : 1 < L) => approx hk hkn ho hf hs hm hL
  constructor
  · exact le_antisymm (RegularCoarea.squeeze (m := 2*n) fun _ h => (t h).1.1)
      (RegularCoarea.squeeze (m := 2*n) fun _ h => (t h).1.2)
  · simpa using (t (L := 2) (by norm_num)).2

end A056
