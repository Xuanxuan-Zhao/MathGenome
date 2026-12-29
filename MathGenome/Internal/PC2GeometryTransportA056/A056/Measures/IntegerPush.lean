import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.IntegerPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TangentialPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SurfaceArea

noncomputable section
open MeasureTheory Filter Set Function
open scoped NNReal ENNReal Topology
namespace A056.IntegerPush
open TangentialPush
variable {d N q : ℕ} {m : ℤ} {L : ℝ≥0} {f : E N → E q}
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

lemma rankLoss (F : E d → E q) (α : AmbientTest q d) (x : E d)
    (h : ¬ Injective (fderiv ℝ F x)) : pull α F x = 0 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  exact (α (F x)).toAlternatingMap.map_linearDependent
    ((fderiv ℝ F x) ∘ b) (fun hi => h (LinearMap.injective_of_linearIndependent
      (f := (fderiv ℝ F x).toLinearMap) b.span_eq hi))

lemma lowerBound {P : Set (E d)} {F : E d → E q}
    (h : P.Nonempty → ∃ A : E d →L[ℝ] E q, Injective A ∧
      ∀ x ∈ P, ∀ y ∈ P, (2:ℝ)⁻¹ * ‖A (x-y)‖ ≤ ‖F x - F y‖) :
    ∃ B : ℝ≥0, ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ B * dist (F x) (F y) := by
  rcases P.eq_empty_or_nonempty with rfl|hp
  · exact ⟨0,by simp⟩
  obtain ⟨A,ha,he⟩ := h hp
  obtain ⟨K,_,hk⟩ := A.toLinearMap.injective_iff_antilipschitz.mp ha
  refine ⟨K*2,fun x hx y hy => (hk.le_mul_dist x y).trans ?_⟩
  rw [NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  change dist (A x) (A y) ≤ _
  rw [dist_eq_norm_sub,← map_sub,dist_eq_norm_sub]
  linarith [he x hx y hy]

lemma compactCover {D : Set (E d)} (hd : MeasurableSet D) (hf : volume D ≠ ∞) :
    ∃ K : ℕ → Set (E d), (∀ j, K j ⊆ D ∧ IsCompact (K j)) ∧
      ∀ᵐ x ∂volume, x ∈ D → ∃ j, x ∈ K j := by
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  choose K hK hc herr using fun j => hd.exists_isCompact_sdiff_lt hf (hu j).1.ne'
  refine ⟨K,fun i => ⟨hK i,hc i⟩,?_⟩
  rw [ae_iff]
  apply le_zero_iff.mp
  apply ge_of_tendsto' hlim
  intro j
  apply le_trans _ (herr j).le
  exact measure_mono fun x hx => ⟨of_not_not (fun hn => hx (fun h => (hn h).elim)),
    fun h => hx (fun _ => ⟨j,h⟩)⟩

lemma splitPatch (c : Patch d N) (hf : LipschitzWith L f)
    (hd : 1 ≤ d) (hn : d ≤ N) (hq : d ≤ q) :
    ∃ b : ℕ → Patch d q,
      (∑' i, (b i).piece.cost) ≤ (L : ℝ≥0∞) ^ d * c.piece.cost ∧
      ∀ α : AmbientTest q d, HasSum (fun i => (b i).value α)
        (∫ x in c.K, c.piece.term f α x) := by
  let F := f ∘ c.g
  obtain ⟨C,hC⟩ := c.lip
  have hF : LipschitzWith (L*C) F := hf.comp hC
  obtain ⟨P,hm,_,hu,ha⟩ := full_rank_pieces isOpen_univ
    (show LocallyLipschitzOn univ F from fun _ _ =>
      ⟨_,univ,Filter.univ_mem,hF.lipschitzOnWith⟩) (show (1:ℝ) < 2 by norm_num)
  have hb (n) : ∃ B : ℝ≥0, ∀ x ∈ P n, ∀ y ∈ P n, dist x y ≤ B * dist (F x) (F y) := by
    apply lowerBound
    intro h
    obtain ⟨A,hi,_,he⟩ := ha n h
    exact ⟨A,hi,fun x hx y hy => (he x hx y hy).1⟩
  choose R hr he using fun n => compactCover ((hm n).inter c.compact.measurableSet)
    ((measure_mono inter_subset_right).trans_lt c.compact.measure_lt_top).ne
  let K := fun i => R (Nat.unpair i).1 (Nat.unpair i).2
  have hk (i) : K i ⊆ P (Nat.unpair i).1 ∩ c.K ∧ IsCompact (K i) := hr _ _
  let D := disjointed K
  have md : ∀ i, MeasurableSet (D i) :=
    MeasurableSet.disjointed (fun i => (hk i).2.measurableSet)
  have dk (i) : D i ⊆ K i := disjointed_subset K i
  have ks (i) : K i ⊆ c.K := (hk i).1.trans inter_subset_right
  have ds (i) : D i ⊆ c.K := (dk i).trans (ks i)
  have lo (i) : ∃ B : ℝ≥0, ∀ x ∈ K i, ∀ y ∈ K i, dist x y ≤ B * dist (F x) (F y) := by
    obtain ⟨B,hB⟩ := hb (Nat.unpair i).1
    exact ⟨B,fun x hx y hy => hB x ((hk i).1 hx).1 y ((hk i).1 hy).1⟩
  have der (i) (x) (hx : x ∈ K i) : DifferentiableAt ℝ F x ∧ Injective (fderiv ℝ F x) := by
    have h := mem_iUnion_of_mem (Nat.unpair i).1 ((hk i).1 hx).1
    rw [hu] at h
    exact ⟨h.1.2,h.2⟩
  let b : ℕ → Patch d q := fun i =>
    ⟨K i,(hk i).2,F,⟨_,hF⟩,lo i,der i,D i ∩ c.A,inter_subset_left.trans (dk i),
      (md i).nullMeasurableSet.inter c.meas,c.z⟩
  let a : ℕ → Patch d N := fun i =>
    { c with A := D i ∩ c.A, sub := inter_subset_right.trans c.sub,
             meas := (md i).nullMeasurableSet.inter c.meas }
  have dis : Pairwise (Disjoint on D) := disjoint_disjointed _
  have su : (⋃ i, D i) ⊆ c.K := iUnion_subset ds
  refine ⟨b,?_,?_⟩
  · have cost (i) : (b i).piece.cost ≤ (L : ℝ≥0∞) ^ d * (a i).piece.cost := by
      rw [(b i).cost hd hq,(a i).cost hd hn,mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      change H d ((f ∘ c.g) '' (D i ∩ c.A)) ≤ _
      rw [Set.image_comp]
      simpa only [ENNReal.rpow_natCast] using
        H_image_le_lipschitz (hf.lipschitzOnWith (s := c.g '' (D i ∩ c.A)))
          (Nat.cast_nonneg d)
    apply (ENNReal.tsum_le_tsum cost).trans
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    let w := fun x => ENNReal.ofReal |c.piece.weight x| * columnJacobianAtENNReal c.g x
    have eq (i) : (a i).piece.cost = ∫⁻ x in D i, w x := by
      rw [← Measure.restrict_restrict_of_subset (ds i),← lintegral_indicator (md i) w]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ D i <;> by_cases hy : x ∈ c.A <;> simp [a,w,Patch.piece,hx,hy]
    simp_rw [eq]
    rw [← lintegral_iUnion md dis]
    exact lintegral_mono_set su
  intro α
  let v := c.piece.term f α
  have eq (i) : (b i).value α = ∫ x in D i, v x := by
    rw [← Measure.restrict_restrict_of_subset (dk i),← integral_indicator (md i)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ D i <;> by_cases hy : x ∈ c.A <;> simp [b,v,F,Piece.term,Patch.piece,hx,hy]
  simp_rw [eq]
  have hs := hasSum_integral_iUnion md dis ((c.piece.estimate hf α).1.mono_set su)
  suffices (∫ x in ⋃ i, D i, v x) = ∫ x in c.K, v x by rw [this] at hs; exact hs
  rw [← Measure.restrict_restrict_of_subset su,← integral_indicator (MeasurableSet.iUnion md)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem c.compact.measurableSet,ae_restrict_of_ae hF.ae_differentiableAt,
    ae_restrict_of_ae (ae_all_iff.mpr he)] with x hx hdx hex
  by_cases hi : Injective (fderiv ℝ F x)
  · have h : x ∈ ⋃ i, P i := by rw [hu]; exact ⟨⟨mem_univ _,hdx⟩,hi⟩
    obtain ⟨n,hn'⟩ := mem_iUnion.mp h
    obtain ⟨j,hj⟩ := hex n ⟨hn',hx⟩
    apply indicator_of_mem
    rw [show D = disjointed K from rfl,iUnion_disjointed]
    exact mem_iUnion.mpr ⟨Nat.pair n j,by simpa [K] using hj⟩
  · have hz : v x = 0 := mul_eq_zero_of_right _ (rankLoss F α x hi)
    by_cases h : x ∈ ⋃ i, D i <;> simp [h,hz]

lemma positive {T : AmbientCurrent N d} {S : AmbientCurrent q d}
    (ht : CompactNormal T) (hr : IsIntegerRectifiable T) (hf : LipschitzWith L f)
    (hs : IsPushLimit T f S) (hd : 1 ≤ d) (hn : d ≤ N) (hq : d ≤ q) :
    IsIntegerRectifiable S := by
  obtain ⟨c,hc⟩ := patched ht hr
  choose b hb he using fun i => splitPatch (c i) hf hd hn hq
  let r := fun p : ℕ × ℕ => b p.1 p.2
  let e := Nat.pairEquiv
  choose M θ ξ ho hm hv using fun n => (r (e.symm n)).realize hd hq
  have bound : (∑' n, (r (e.symm n)).piece.cost) < ⊤ := by
    rw [e.symm.tsum_eq (fun p => (r p).piece.cost),ENNReal.tsum_prod']
    apply (ENNReal.tsum_le_tsum hb).trans_lt
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (hc.2.1.trans_lt ht.2.1)
  have fin (K : Set (E q)) : (∑' i, orientedMassMeasure d (M i) (θ i) K) < ⊤ :=
    lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i =>
      (measure_mono (subset_univ K)).trans (hm i).le) bound
  obtain ⟨A,w,η,hA,_,_,_,h⟩ := OrientedSuperposition.superposition
    (m := ↑d) M θ ξ ho (fun K _ _ => fin K)
  refine Or.inr (Or.inr ⟨A,w,η,hA,ContinuousLinearMap.ext fun α => ?_⟩)
  have hα := e.hasSum_iff.mpr (h α)
  simp only [comp_def,hv,Equiv.symm_apply_apply] at hα
  exact (hc.limit ht hf hs α).unique (hα.prod_fiberwise (fun i => he i α))

lemma pointPiece (p : Piece 0 N) (f : E N → E q) :
    ∃ z : ℤ, ENNReal.ofReal |(z : ℝ)| = p.cost ∧
      ∀ α : AmbientTest q 0, (∫ x in p.domain, p.term f α x) =
        (z : ℝ) * α (f (p.parametrization 0)) (fun _ => 0) := by
  have h : p.parametrization = fun _ => p.parametrization 0 :=
    funext fun x => congrArg _ (Subsingleton.elim x 0)
  have he : columnJacobianAt p.parametrization 0 = 1 := by
    rw [h,columnJacobianAt, ite_eq_left (differentiableAt_const _),columnJacobian,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis,
      Matrix.det_isEmpty,Real.sqrt_one]
  by_cases hx : 0 ∈ p.domain
  · have hu : p.domain = univ := eq_univ_of_forall fun x => (Subsingleton.elim 0 x) ▸ hx
    have hi := p.integer
    rw [volume_euclideanSpace_eq_dirac,hu,Measure.restrict_univ,ae_dirac_eq] at hi
    obtain ⟨z,hz⟩ := show ∃ z : ℤ, p.weight 0 = z from hi
    exact ⟨z,by simp [Piece.cost,volume_euclideanSpace_eq_dirac,hu,Measure.restrict_univ,
      columnJacobianAtENNReal,he,hz],fun α => by
        simp [Piece.term,volume_euclideanSpace_eq_dirac,hu,Measure.restrict_univ,pull,hz]
        exact Or.inl (congrArg _ (funext fun i => Fin.elim0 i))⟩
  · have hu : p.domain = ∅ := eq_empty_iff_forall_notMem.mpr fun x h' =>
      hx ((Subsingleton.elim x 0) ▸ h')
    exact ⟨0,by simp [Piece.cost,hu],fun α => by simp [hu]⟩

lemma points {T : AmbientCurrent N 0} {S : AmbientCurrent q 0}
    (ht : CompactNormal T) (hr : IsIntegerRectifiable T) (hf : LipschitzWith L f)
    (hs : IsPushLimit T f S) : IsIntegerRectifiable S := by
  classical
  obtain ⟨p,_,hc,he⟩ := pairing (d := 0) ht hr
  choose z hz hv using fun i => pointPiece (p i) f
  let y := fun i => f ((p i).parametrization 0)
  let w := fun i (x : E q) => if x = y i then (z i : ℝ) else 0
  have hw (i) : support (w i) ⊆ (⊤ : TopologicalSpace.Opens (E q)) ∧
      (support (w i)).Countable := by
    refine ⟨subset_univ _,(countable_singleton (y i)).mono ?_⟩
    intro x hx
    by_contra h
    exact hx (ite_eq_right h)
  have hi (i x) : ∃ k : ℤ, w i x = k := by
    by_cases h : x = y i
    · exact ⟨_,ite_eq_left h⟩
    · exact ⟨0,by simp [w,h]⟩
  have fin (K : Set (E q)) : (∑' i, ∑' x : K, ENNReal.ofReal |w i x|) < ⊤ := by
    apply lt_of_le_of_lt _ (hc.trans_lt ht.2.1)
    apply ENNReal.tsum_le_tsum
    intro i
    rw [← hz,tsum_subtype K (fun x => ENNReal.ofReal |w i x|)]
    apply le_trans (b := ∑' x, ENNReal.ofReal |w i x|)
    · apply ENNReal.tsum_le_tsum
      intro x
      by_cases h : x ∈ K <;> simp [h]
    · rw [tsum_eq_single (y i) (fun x hx => by simp [w,hx])]
      simp [w]
  obtain ⟨_,R,_,hp,ha,_⟩ := OrientedSuperposition.points (b := true) w hw
    (fun _ => hi) (fun K _ _ => fin K)
  have eq : S = R := by
    apply ContinuousLinearMap.ext
    intro α
    have h := (he hf hs α).2
    simp_rw [hv] at h
    have h' := (ha α).2
    have hh (i) : (∑' x, w i x * α x (fun _ => 0)) = z i * α (y i) (fun _ => 0) := by
      rw [tsum_eq_single (y i) (fun x hx => by simp [w,hx])]
      simp [w]
    simp_rw [hh] at h'
    exact h.unique h'
  exact Or.inr (Or.inl (eq.symm ▸ hp))

theorem push : IntegerPushSpec.push := by
  intro N q m T f L S ht hr hf hs
  by_cases h : m < 0 ∨ (q : ℤ) < m
  · let := testForm_outside (U := ⊤) h
    exact Or.inl (ContinuousLinearMap.ext fun α => by
      rw [Subsingleton.elim α 0,map_zero,map_zero])
  by_cases hz : m = 0
  · subst m
    exact points ht hr hf hs
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, m = (d : ℤ) := ⟨m.toNat,by omega⟩
  by_cases hn : d ≤ N
  · exact positive ht hr hf hs (by omega) hn (by omega)
  have ht0 : T = 0 := by
    let := testForm_outside (N := N) (m := ↑d) (U := ⊤) (Or.inr (by omega))
    exact ContinuousLinearMap.ext fun α => by rw [Subsingleton.elim α 0,map_zero,map_zero]
  subst T
  apply Or.inl
  apply ContinuousLinearMap.ext
  intro α
  obtain ⟨F,χ,hχ⟩ := (hs α).1
  exact tendsto_nhds_unique ((hs α).2 F χ hχ) (by simp [smoothPushPairing])

lemma localPush {T : AmbientCurrent N m} {S : AmbientCurrent q m}
    (ht : CompactNormal T) (hr : IsIntegerRectifiable T)
    {U : Set (E N)} (ho : IsOpen U) (hu : currentSupport T ⊆ U)
    (hf : LipschitzOnWith L f U) (hs : IsPushLimit T f S) : IsIntegerRectifiable S := by
  obtain ⟨g,hg,he⟩ := hf.extend_finite_dimension
  obtain ⟨F,R,a,_⟩ := NormalPush.approxNear ht ho hu hg he
  obtain ⟨A,⟨ha,_⟩,_⟩ := NormalPush.push ht hg
  have b : NormalPush.Approx T g F R (↑(lipschitzExtensionConstant (E q) * L)) :=
    ⟨a.conv.congr_right (he.mono hu),a.pos,a.bound,a.maps⟩
  have eq : S = A := ContinuousLinearMap.ext fun α =>
    tendsto_nhds_unique (NormalPush.converges ht hs a α) (NormalPush.converges ht ha b α)
  rw [eq]
  exact push ht hr hg ha

lemma scaled {a : E N → ℝ} {D : ℝ≥0} (ha : LipschitzWith D a)
    (hf : LipschitzWith L f) {V : Set (E N)} (hv : IsCompact V) :
    ∃ M, LipschitzOnWith M (fun x => a x • f x) V := by
  have hc : ∀ W, IsCompact W → TendstoUniformlyOn (fun _ : ℕ => f) f atTop W := by
    intro W _
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ x _ => by simpa using hε
  obtain ⟨_,M,hM⟩ := NormalPush.smulFamily ha (fun _ => hf) hc hv
  exact ⟨M,hM 0⟩

theorem homotopy : IntegerPushSpec.homotopy := by
  intro N q m T f g K L S ht hr hf hg hs
  obtain ⟨P,hp,h⟩ := hs
  obtain ⟨Q,hq,hn,_⟩ := SmoothPush.interval ht
  have eq : Q = P := ContinuousLinearMap.ext fun α => (hq α).trans (hp α).symm
  subst Q
  obtain ⟨V,hv,hi,_⟩ := exists_compact_between hn.1 isOpen_univ (subset_univ _)
  let t := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (N+1)) 0
  obtain ⟨A,hA⟩ := scaled ((LipschitzWith.const (1 : ℝ)).sub t.lipschitzWith)
    (hf.comp (spaceProjection N).lipschitzWith) hv
  obtain ⟨B,hB⟩ := scaled t.lipschitzWith (hg.comp (spaceProjection N).lipschitzWith) hv
  exact localPush hn (TangentialPush.product ht hr hp) isOpen_interior hi
    ((hA.add hB).mono interior_subset) h

theorem boundary : IntegerPushSpec.boundary := by
  intro N q m T f g K L ht hr hf hg
  exact ⟨fun _ => push (SmoothPush.bdNormal ht) hr hf,
    fun _ => homotopy (SmoothPush.bdNormal ht) hr hf hg⟩

end A056.IntegerPush
