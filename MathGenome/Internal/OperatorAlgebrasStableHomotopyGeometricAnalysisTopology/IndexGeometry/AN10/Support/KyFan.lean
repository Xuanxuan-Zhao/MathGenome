import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.KyFan
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.LogIdeal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TraceClass
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_01

noncomputable section
namespace IndexGeometry.AN10.KyFan
open LogIdeal FourVolumeAnalysis.AN09 ContinuousLinearMap Filter Topology
open ExpandedFA.TraceIdeals.TraceClassDefinitions
open scoped ComplexConjugate
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H}

theorem continuity : Spec.continuity.{u} := by
  intro H _ _ _ S T hs ht N
  change |(∑ i ∈ Finset.range N, singularSeq S i) - ∑ i ∈ Finset.range N, singularSeq T i| ≤ _
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    singularSeq_lipschitz S T hs ht i).trans (by simp))

theorem ideal : Spec.ideal.{u} := by
  intro H _ _ _ T A B ht N
  change (∑ i ∈ Finset.range N, singularSeq (A * T * B) i) ≤
    ‖A‖ * ‖B‖ * ∑ i ∈ Finset.range N, singularSeq T i
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => singularSeq_ideal T A B ht i

private theorem unitary_le (ht : IsCompactOperator T) (N : ℕ)
    (U V : unitary (H →L[ℂ] H)) :
    partialSum (U.val * T * V.val) N ≤ partialSum T N := by
  rcases subsingleton_or_nontrivial (H →L[ℂ] H) with h|h
  · rw [Subsingleton.elim (U.val * T * V.val) T]
  simpa only [CStarRing.norm_coe_unitary, one_mul] using ideal H T U.val V.val ht N

theorem invariance : Spec.invariance.{u} := by
  intro H _ _ _ T ht N
  constructor
  · change (∑ i ∈ Finset.range N, FourVolumeAnalysis.AN09.Specs.singularSeqValue (adjoint T) i) = _
    rw [(singularSeq_adjoint T ht).2]
    rfl
  intro U V
  apply le_antisymm (unitary_le ht N U V)
  have hc : IsCompactOperator (U.val * T * V.val) := (ht.clm_comp U.val).comp_clm V.val
  have h := unitary_le hc N (star U) (star V)
  change partialSum (star U.val * (U.val * T * V.val) * star V.val) N ≤ _ at h
  rwa [← mul_assoc, ← mul_assoc, U.property.1, one_mul, mul_assoc, V.property.2, mul_one] at h

private lemma weightBound (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hm : Antitone a)
    {p : ℕ → Prop} (s : Finset (Subtype p)) (w : Subtype p → ℝ) (N : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, w i ≤ 1) (hs : ∑ i ∈ s, w i ≤ N) :
    ∑ i ∈ s, a i * w i ≤ ∑ i ∈ Finset.range N, a i := by
  classical
  let d (i : ℕ) := if i < N then a i - a N else 0
  have hd (i : ℕ) : 0 ≤ d i := by
    unfold d
    split
    · exact sub_nonneg.mpr (hm (by omega))
    · exact le_rfl
  have hsum : ∑ i ∈ s, d i ≤ ∑ i ∈ Finset.range N, (a i - a N) := by
    rw [← Finset.sum_image (f := d) (g := Subtype.val) Subtype.val_injective.injOn]
    apply le_trans (b := ∑ i ∈ (s.image Subtype.val ∪ Finset.range N), d i)
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun i _ _ => hd i)
    rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := s.image Subtype.val)
      (s₂ := Finset.range N)) (f := d) (by
        intro i _ hi
        simp [d, Finset.mem_range.mpr.mt hi])]
    exact le_of_eq (Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi))
  calc
    _ ≤ ∑ i ∈ s, (d i + a N * w i) := by
      apply Finset.sum_le_sum
      intro i _
      unfold d
      split
      · next h => nlinarith [mul_nonneg (sub_nonneg.mpr (hm h.le)) (sub_nonneg.mpr (hb i))]
      · next h => rw [zero_add]; exact mul_le_mul_of_nonneg_right (hm (le_of_not_gt h)) (hw i)
    _ ≤ (∑ i ∈ Finset.range N, (a i - a N)) + a N * N := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add hsum (mul_le_mul_of_nonneg_left hs (ha N))
    _ = _ := by simp [Finset.sum_sub_distrib, mul_comm]

omit [CompleteSpace H] in
private lemma row {ι : Type*} {e f : ι → H} (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f)
    (s : Finset ι) {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∑ i ∈ s, ‖inner ℂ (e i) x‖ * ‖inner ℂ (f i) y‖ ≤ 1 := by
  apply (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖inner ℂ (e i) x‖)
    (fun i => ‖inner ℂ (f i) y‖)).trans
  simpa [hx,hy] using mul_le_mul (Real.sqrt_le_sqrt (he.sum_inner_products_le (s := s) x))
    (Real.sqrt_le_sqrt (hf.sum_inner_products_le (s := s) y)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem upper (ht : IsCompactOperator T) {k N : ℕ} (hk : k ≤ N)
    {u v : Fin k → H} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    ‖∑ j, inner ℂ (v j) (T (u j))‖ ≤ partialSum T N := by
  obtain ⟨e,f,he,hf,_,_,exp⟩ := singularPairs T ht
  obtain ⟨hn,hm,_⟩ := singularSeq_properties T ht
  let a := FourVolumeAnalysis.AN09.Specs.singularSeqValue T
  let I := {n // 0 < a n}
  let z (j : Fin k) (i : I) := ((a i : ℂ) * inner ℂ (e i) (u j)) • f i
  have lim (j : Fin k) : Tendsto (fun s : Finset I => inner ℂ (v j) (∑ i ∈ s, z j i))
      atTop (𝓝 (inner ℂ (v j) (T (u j)))) :=
    tendsto_const_nhds.inner (𝕜 := ℂ) (show Tendsto _ _ _ from exp (u j))
  apply le_of_tendsto (tendsto_finsetSum Finset.univ (fun j _ => lim j)).norm
  filter_upwards with s
  let w (i : I) (j : Fin k) := ‖inner ℂ (u j) (e i)‖ * ‖inner ℂ (v j) (f i)‖
  have hw (i : I) : ∑ j, w i j ≤ 1 :=
    row hu hv _ (he.norm_eq_one i) (hf.norm_eq_one i)
  have hs : ∑ i ∈ s, ∑ j, w i j ≤ (N : ℝ) := by
    rw [Finset.sum_comm]
    apply le_trans (b := ∑ _j : Fin k, (1 : ℝ))
    · apply Finset.sum_le_sum
      intro j _
      simpa only [w, norm_inner_symm (u j), norm_inner_symm (v j)] using
        row he hf s (hu.norm_eq_one j) (hv.norm_eq_one j)
    · simpa using (Nat.cast_le (α := ℝ)).mpr hk
  simp only [inner_sum]
  rw [Finset.sum_comm]
  apply le_trans _ (weightBound a hn hm s (fun i => ∑ j, w i j) N
    (fun i => Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hw hs)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simp only [z,w,inner_smul_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ a i from hn i), norm_inner_symm (u j),mul_assoc]
  exact le_rfl

private theorem prefixLength (ht : IsCompactOperator T) (N : ℕ) :
    ∃ k ≤ N, (∀ i : Fin k, 0 < singularSeq T i) ∧ partialSum T k = partialSum T N := by
  obtain ⟨hn,hm,_⟩ := singularSeq_properties T ht
  induction N with
  | zero => exact ⟨0,le_rfl,fun i => Fin.elim0 i,rfl⟩
  | succ n ih =>
    rcases (hn n).eq_or_lt with h|h
    · obtain ⟨k,hk,hp,he⟩ := ih
      refine ⟨k,hk.trans (Nat.le_succ n),hp,he.trans ?_⟩
      change _ = ∑ i ∈ Finset.range (n+1), FourVolumeAnalysis.AN09.Specs.singularSeqValue T i
      rw [Finset.sum_range_succ, ← h, add_zero]
      rfl
    · exact ⟨n+1,le_rfl,fun i => h.trans_le (hm (Nat.le_of_lt_succ i.isLt)),rfl⟩

private lemma coincide (hp : T.IsPositive) {s : ℝ} (hs : 0 < s) {x y : H}
    (hx : T x = (s : ℂ) • y) (hy : adjoint T y = (s : ℂ) • x) : x = y := by
  rw [hp.isSelfAdjoint.adjoint_eq] at hy
  have e : T (x - y) = -(s : ℂ) • (x - y) := by
    rw [map_sub,hx,hy,neg_smul,smul_sub,neg_sub]
  have h := hp.re_inner_nonneg_right (x-y)
  rw [e, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  change 0 ≤ (-(s : ℂ) * (↑‖x-y‖ : ℂ) ^ 2).re at h
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  by_contra hn
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hs)
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))).not_ge h

private theorem attain (ht : IsCompactOperator T) (N : ℕ) :
    ∃ k ≤ N, ∃ u v : Fin k → H, Orthonormal ℂ u ∧ Orthonormal ℂ v ∧
      (T.IsPositive → u = v) ∧ ∑ j, inner ℂ (v j) (T (u j)) = (partialSum T N : ℂ) := by
  obtain ⟨k,hk,hpos,he⟩ := prefixLength ht N
  obtain ⟨u,v,hu,hv,ha,hb,_⟩ := singularPairs T ht
  let f : Fin k → {n // 0 < FourVolumeAnalysis.AN09.Specs.singularSeqValue T n} := fun i => ⟨i,hpos i⟩
  have inj : Function.Injective f := fun _ _ h => Fin.ext (congrArg Subtype.val h)
  refine ⟨k,hk,u ∘ f,v ∘ f,hu.comp f inj,hv.comp f inj,
    fun hp => funext fun i => coincide hp (hpos i) (ha (f i)) (hb (f i)),?_⟩
  rw [← he]
  change _ = ((∑ i ∈ Finset.range k, singularSeq T i : ℝ) : ℂ)
  rw [← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℂ (v (f i)) (T (u (f i))) = _
  rw [ha (f i), inner_smul_right, inner_self_eq_norm_sq_to_K, hv.norm_eq_one (f i), RCLike.ofReal_one, one_pow, mul_one]
  rfl

theorem tuples : Spec.tuples.{u} := by
  intro H _ _ _ T ht N
  constructor
  · obtain ⟨k,hk,u,v,hu,hv,_,he⟩ := attain ht N
    refine ⟨k,hk,u,v,hu,hv,?_⟩
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact Finset.sum_nonneg fun i _ => (singularSeq_properties T ht).1 i
  · rintro _ ⟨k,hk,u,v,hu,hv,rfl⟩
    exact upper ht hk hu hv

theorem triangle : Spec.triangle.{u} := by
  intro H _ _ _ S T hs ht N
  obtain ⟨k,hk,u,v,hu,hv,he⟩ := (tuples H (S+T) (hs.add ht) N).1
  rw [← he]
  simp only [add_apply,inner_add_right,Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add (upper hs hk hu hv) (upper ht hk hu hv))

open TraceClass in
theorem projectionTrace (T : H →L[ℂ] H) {E : Submodule ℂ H} [FiniteDimensional ℂ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) :
    trace (E.starProjection * T * E.starProjection) =
      ∑ i, inner ℂ (b i : H) (T (b i)) := by
  let F := fun i => theta (b i : H) (b i : H)
  have he : op (∑ i, F i) = E.starProjection := by
    change inclusion (∑ i, F i) = _
    rw [map_sum, b.starProjection_eq_sum_rankOne]
    rfl
  calc
    _ = pairing (E.starProjection * T) (∑ i, F i) := by
      change _ = trace (E.starProjection * T * op (∑ i, F i))
      rw [he]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      refine (rankFormula H (b i : H) (b i : H) (E.starProjection * T)).2.trans ?_
      have hz := Submodule.starProjection_inner_eq_zero (T (b i)) (b i : H) (b i).property
      rw [inner_sub_left, sub_eq_zero] at hz
      exact (inner_conj_symm (b i : H) (E.starProjection (T (b i)))).symm.trans
        ((congrArg (starRingEnd ℂ) hz.symm).trans (inner_conj_symm _ _))

/-- Every finite-dimensional compression of a positive operator has a real,
nonnegative trace, so all projections contribute to the real maximum. -/
theorem projectionTrace_nonneg (hp : T.IsPositive) (E : Submodule ℂ H)
    [FiniteDimensional ℂ E] :
    ∃ r : ℝ, 0 ≤ r ∧ trace (E.starProjection * T * E.starProjection) = (r : ℂ) := by
  let b := stdOrthonormalBasis ℂ E
  have h (i : Fin (Module.finrank ℂ E)) :=
    (ContinuousLinearMap.isPositive_iff_complex T).mp hp (b i)
  refine ⟨_, Finset.sum_nonneg (s := Finset.univ) (fun i _ => (h i).2), ?_⟩
  rw [projectionTrace T b, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_conj_symm, ← (h i).1, Complex.conj_ofReal]
  rfl

theorem projections : Spec.projections.{u} := by
  classical
  intro H _ _ _ T ht hp N
  constructor
  · obtain ⟨k,hk,u,v,hu,_,he,hs⟩ := attain ht N
    have := he hp
    subst v
    let s : Finset (Fin k) := Finset.univ
    let E := Submodule.span ℂ (↑(s.image u) : Set H)
    let b : OrthonormalBasis s ℂ E := OrthonormalBasis.span hu s
    refine ⟨E,inferInstance,?_,?_⟩
    · rw [Module.finrank_eq_card_basis b.toBasis]
      simpa [s] using hk
    · rw [projectionTrace T b]
      refine Eq.trans ?_ ((Finset.sum_attach s
        (fun i => inner ℂ (u i) (T (u i)))).trans hs)
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun x : H => inner ℂ x (T x)) (OrthonormalBasis.span_apply hu s i)
  · rintro r ⟨E,hE,hN,hr⟩
    let b := stdOrthonormalBasis ℂ E
    have hb := b.orthonormal.comp_linearIsometry E.subtypeₗᵢ
    have h := upper ht hN hb hb
    rw [projectionTrace T b] at hr
    change ‖∑ i, inner ℂ (b i : H) (T (b i))‖ ≤ _ at h
    rw [hr,Complex.norm_real,Real.norm_eq_abs] at h
    exact (le_abs_self r).trans h

end IndexGeometry.AN10.KyFan
