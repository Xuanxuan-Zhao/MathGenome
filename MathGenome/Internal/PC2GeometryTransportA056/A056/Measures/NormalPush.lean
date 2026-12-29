import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.NormalPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothHomotopy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothConvolution

noncomputable section
open Filter TopologicalSpace Set
open scoped NNReal Topology ContDiff
namespace A056.NormalPush
open SmoothPush SmoothHomotopySpec

theorem mollify : NormalPushSpec.mollify := by
  intro N q f L hf
  obtain ⟨t,_,hp,ht⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  refine ⟨t,hp,tendsto_nhds_of_tendsto_nhdsWithin ht,fun j => ⟨?_,
    Smoothing.lipschitz f L hf _ (hp j)⟩,fun K hk =>
    (Smoothing.uniform univ f isOpen_univ hf.continuous.continuousOn K hk
      (subset_univ _)).seq_tendstoUniformlyOn t ht⟩
  have h := ((Smoothing.functionSmooth univ f isOpen_univ
    (hf.continuous.locallyIntegrable.locallyIntegrableOn _)).1 _ (hp j)).1
  simpa [Smoothing.inside,contDiffOn_univ] using h

theorem unique : NormalPushSpec.unique := by
  intro N q m T f S R hs hr
  apply ContinuousLinearMap.ext
  intro α
  obtain ⟨F,χ,h⟩ := (hs α).1
  exact tendsto_nhds_unique ((hs α).2 F χ h) ((hr α).2 F χ h)

variable {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f g : E N → E q}
  {F G : ℕ → E N → E q} {S R : ℕ → AmbientCurrent q m} {L J : ℝ}

structure Approx (T : AmbientCurrent N m) (f : E N → E q) (F : ℕ → E N → E q)
    (S : ℕ → AmbientCurrent q m) (L : ℝ) : Prop where
  conv : TendstoUniformlyOn F f atTop (currentSupport T)
  pos : 0 ≤ L
  bound : ∀ j, ∀ x ∈ currentSupport T, ‖fderiv ℝ (F j) x‖ ≤ L
  maps : ∀ j, ∃ χ, IsSmoothPush T (F j) χ (S j)

lemma Approx.bd (a : Approx T f F S L) (ht : CompactNormal T) :
    Approx (currentBoundary T) f F (fun j => currentBoundary (S j)) L := by
  refine ⟨a.conv.mono (CurrentMeasure.boundarySupport T),a.pos,
    fun j x hx => a.bound j x (CurrentMeasure.boundarySupport T hx),?_⟩
  intro j
  obtain ⟨χ,h⟩ := a.maps j
  exact ⟨χ,boundary ht h⟩

lemma disp_le {d : ℝ} (hd : 0 ≤ d) (h : ∀ x ∈ currentSupport T, dist (f x) (g x) ≤ d) :
    supportDisplacement T f g ≤ d := by
  refine Real.sSup_le ?_ hd
  rintro _ ⟨x,hx,rfl⟩
  simpa only [dist_eq_norm_sub] using h x hx

lemma compare (ht : CompactNormal T) (a : Approx T f F S L) (b : Approx T f G R J)
    (α : AmbientTest q m) {ι : Type} [Nonempty ι] [SemilatticeSup ι]
    {u v : ι → ℕ} (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) :
    Tendsto (fun i => dist (S (u i) α) (R (v i) α)) atTop (𝓝 0) := by
  let D := max L J
  let C := D ^ m.toNat * (currentMass T).toReal * testNorm (formD ⊤ m α) +
    if m = 0 then 0 else D ^ (m-1).toNat * (currentMass (currentBoundary T)).toReal *
      testNorm α
  have hz : Tendsto (fun i => supportDisplacement T (F (u i)) (G (v i))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hu.eventually (Metric.tendstoUniformlyOn_iff.mp a.conv (ε/3) (by positivity)),
      hv.eventually (Metric.tendstoUniformlyOn_iff.mp b.conv (ε/3) (by positivity))] with i hi hj
    obtain ⟨_,h⟩ := a.maps (u i)
    obtain ⟨_,k⟩ := b.maps (v i)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (SmoothHomotopy.displacement ht h.1 k.1).1]
    refine lt_of_le_of_lt (disp_le (d := ε/3 + ε/3) (by positivity) ?_) (by linarith)
    intro x hx
    exact (dist_triangle_left _ _ (f x)).trans (by linarith [hi x hx,hj x hx])
  refine squeeze_zero (fun i => dist_nonneg) ?_ (show Tendsto
    (fun i => supportDisplacement T (F (u i)) (G (v i)) * C) atTop (𝓝 0) from
      by simpa using hz.mul_const C)
  intro i
  obtain ⟨_,h⟩ := a.maps (u i)
  obtain ⟨_,k⟩ := b.maps (v i)
  obtain ⟨_,_,_,_,_,_,_,he⟩ := SmoothHomotopy.homotopy ht h k
    (a.pos.trans (le_max_left L J)) (fun x hx => (a.bound _ x hx).trans (le_max_left _ _))
    (fun x hx => (b.bound _ x hx).trans (le_max_right _ _))
  rw [dist_comm,dist_eq_norm_sub]
  exact he α

lemma weakLimit (ht : CompactNormal T) (a : Approx T f F S L) :
    ∃ A, currentWeaklyConverges atTop S A := by
  have ex (α : AmbientTest q m) : ∃ r, Tendsto (fun j => S j α) atTop (𝓝 r) := by
    apply cauchySeq_tendsto_of_complete
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    exact compare ht a a α
      (tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.1)
      (tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.2)
  choose r hr using ex
  let A : AmbientTest q m →ₗ[ℝ] ℝ :=
    { toFun := r
      map_add' := fun x y => tendsto_nhds_unique (hr (x+y))
        (by simpa only [map_add] using (hr x).add (hr y))
      map_smul' := fun c x => tendsto_nhds_unique (hr (c • x))
        (by simpa only [map_smul,RingHom.id_apply] using (hr x).const_smul c) }
  refine ⟨⟨A,continuousPair A (L ^ m.toNat * (currentMass T).toReal) ?_⟩,hr⟩
  intro α
  apply le_of_tendsto' (hr α).norm
  intro j
  obtain ⟨χ,h⟩ := a.maps j
  rw [h.2,mul_right_comm]
  exact pairBound ht.2.1 h.1 (a.bound j) α (fun x => (supMap q m α).norm_coe_le_norm x)

lemma transfer (ht : CompactNormal T) (a : Approx T f F S L) (b : Approx T f G R J)
    {A} (ha : currentWeaklyConverges atTop S A) : currentWeaklyConverges atTop R A := by
  intro α
  have h := compare ht b a α tendsto_id tendsto_id
  simp only [id_eq,dist_eq_norm_sub,← tendsto_zero_iff_norm_tendsto_zero] at h
  simpa only [sub_add_cancel,zero_add] using h.add (ha α)

lemma witness (ht : CompactNormal T) (h : IsSmoothApproximation (currentSupport T) f F) :
    ∃ χ, IsPushApproximation T f F χ := by
  obtain ⟨K,hk,hu,L,hL,hl⟩ := h
  have ex (j : ℕ) := cutoff (f := F j) ht ⟨_,isOpen_interior⟩ hk.2
    (fun x hx => (hl j x (interior_subset hx)).1.contDiffWithinAt)
  choose χ hc using ex
  exact ⟨χ,⟨K,hk,hu,L,hL,hl⟩,hc⟩

lemma realize (ht : CompactNormal T) {χ} (h : IsPushApproximation T f F χ) :
    ∃ S L, Approx T f F S L ∧ ∀ j, IsSmoothPush T (F j) (χ j) (S j) := by
  obtain ⟨⟨K,hk,hu,L,hL,hl⟩,hc⟩ := h
  choose S hs _ using fun j => SmoothPush.push ht (hc j)
  exact ⟨S,L,⟨hu.mono (hk.2.trans interior_subset),hL,
    fun j x hx => (hl j x (interior_subset (hk.2 hx))).2,fun j => ⟨_,hs j⟩⟩,hs⟩

lemma identify (ht : CompactNormal T) (a : Approx T f F S L)
    {A} (ha : currentWeaklyConverges atTop S A)
    (ex : ∃ G χ, IsPushApproximation T f G χ) : IsPushLimit T f A := by
  intro α
  refine ⟨ex,?_⟩
  intro G χ h
  obtain ⟨R,J,b,hr⟩ := realize ht h
  exact (transfer ht a b ha α).congr' (Eventually.of_forall fun j => (hr j).2 α)

lemma massLimit {A : AmbientCurrent q m} {C : ENNReal}
    (ha : currentWeaklyConverges atTop S A) (h : ∀ j, currentMass (S j) ≤ C) :
    currentMass A ≤ C := by
  refine iSup_le fun α => iSup_le fun hs => iSup_le fun hn =>
    le_of_tendsto' (ENNReal.tendsto_ofReal (ha α)) fun j => ?_
  refine le_trans ?_ (h j)
  exact le_iSup_of_le α (le_iSup_of_le hs (le_iSup_of_le hn le_rfl))

lemma massBound (ht : CompactNormal T) (a : Approx T f F S L)
    {A} (ha : currentWeaklyConverges atTop S A) :
    currentMass A ≤ ENNReal.ofReal L ^ m.toNat * currentMass T := by
  apply massLimit ha
  intro j
  obtain ⟨_,h⟩ := a.maps j
  exact mass ht h a.pos (a.bound j)

lemma image (ht : CompactNormal T) (a : Approx T f F S L)
    {A} (ha : currentWeaklyConverges atTop S A) :
    IsCompact (f '' currentSupport T) ∧ currentSupport A ⊆ f '' currentSupport T := by
  have hc : IsCompact (f '' currentSupport T) := by
    apply ht.1.image_of_continuousOn
    apply a.conv.continuousOn
    apply Eventually.frequently
    filter_upwards with j
    obtain ⟨_,h⟩ := a.maps j
    exact fun x hx => (smooth h.1 hx).continuousAt.continuousWithinAt
  refine ⟨hc,?_⟩
  intro y hy
  by_contra h
  apply hy.2 ⟨_,hc.isClosed.isOpen_compl⟩ h
  intro α hα
  obtain ⟨r,hr,hs⟩ := hc.exists_cthickening_subset_open (isClosed_tsupport α).isOpen_compl
    (fun z hz hz' => hα hz' hz)
  apply tendsto_nhds_unique (ha α)
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp a.conv r hr] with j hj
  obtain ⟨_,hp⟩ := a.maps j
  symm
  rw [hp.2,smoothPushPairing,← map_zero T]
  apply congr_on ht.2.1
  intro x hx
  have he : F j x ∉ tsupport α := hs (Metric.mem_cthickening_of_dist_le _ _ _ _
    (mem_image_of_mem f hx) (by rw [dist_comm]; exact (hj x hx).le))
  rw [(near hp.1 α hx).eq_of_nhds,formPullback,image_eq_zero_of_notMem_tsupport he,map_zero]
  rfl

lemma build (ht : CompactNormal T) (a : Approx T f F S L)
    (h : IsSmoothApproximation (currentSupport T) f F) :
    ∃ A, NormalPushSpec.properties T f A ∧
      currentMass A ≤ ENNReal.ofReal L ^ m.toNat * currentMass T := by
  obtain ⟨A,ha⟩ := weakLimit ht a
  have hb : currentWeaklyConverges atTop (fun j => currentBoundary (S j)) (currentBoundary A) :=
    fun α => ha (boundaryD ⊤ m α)
  have ht' := bdNormal ht
  have b := a.bd ht
  have hm := massBound ht a ha
  have hn := massBound ht' b hb
  obtain ⟨hc,hs⟩ := image ht a ha
  refine ⟨A,⟨identify ht a ha ⟨F,witness ht h⟩,
    ⟨hc.of_isClosed_subset (closedSupport A) hs,
    lt_of_le_of_lt hm (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ht.2.1),
    lt_of_le_of_lt hn (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ht'.2.1)⟩,
    hs,identify ht' b hb ⟨F,witness ht' ?_⟩⟩,hm⟩
  obtain ⟨K,hk,hu,hl⟩ := h
  exact ⟨K,⟨hk.1,(CurrentMeasure.boundarySupport T).trans hk.2⟩,hu,hl⟩

lemma fromApprox (ht : CompactNormal T) (h : IsSmoothApproximation (currentSupport T) f F) :
    ∃ A, NormalPushSpec.properties T f A := by
  obtain ⟨χ,hχ⟩ := witness ht h
  obtain ⟨S,L,a,_⟩ := realize ht hχ
  obtain ⟨A,hA,_⟩ := build ht a h
  exact ⟨A,hA⟩

lemma approxNear (ht : CompactNormal T) {U : Set (E N)} (ho : IsOpen U)
    (hu : currentSupport T ⊆ U) {K : ℝ≥0} (hg : LipschitzWith K g) (he : EqOn f g U) :
    ∃ F S, Approx T f F S K ∧ IsSmoothApproximation (currentSupport T) f F := by
  obtain ⟨V,hv,hi,hsub⟩ := exists_compact_between ht.1 ho hu
  obtain ⟨t,_,_,hs,hc⟩ := mollify hg
  let F := fun j => Smoothing.smooth (Smoothing.byFunction univ g) (t j)
  have hl (j : ℕ) (x : E N) : ‖fderiv ℝ (F j) x‖ ≤ K :=
    norm_fderiv_le_of_lipschitz ℝ (hs j).2
  have h : IsSmoothApproximation (currentSupport T) f F :=
    ⟨V,⟨hv,hi⟩,(hc V hv).congr_right (he.symm.mono hsub),K,K.coe_nonneg,
      fun j x _ => ⟨(hs j).1.contDiffAt,hl j x⟩⟩
  obtain ⟨χ,hχ⟩ := witness ht h
  obtain ⟨S,L,a,_⟩ := realize ht hχ
  exact ⟨F,S,⟨a.conv,K.coe_nonneg,fun j x _ => hl j x,a.maps⟩,h⟩

theorem localPush : NormalPushSpec.localPush := by
  intro N q m T f L U ht ho hu hf
  obtain ⟨g,hg,he⟩ := hf.extend_finite_dimension
  obtain ⟨F,S,a,h⟩ := approxNear ht ho hu hg he
  exact fromApprox ht h

theorem push : NormalPushSpec.push := by
  intro N q m T f L ht hf
  obtain ⟨F,S,a,h⟩ := approxNear ht isOpen_univ (subset_univ _) hf (f := f) (fun _ _ => rfl)
  exact build ht a h

lemma converges (ht : CompactNormal T) {A} (ha : IsPushLimit T f A)
    (a : Approx T f F S L) : currentWeaklyConverges atTop S A := by
  obtain ⟨G,χ,hg⟩ := (ha 0).1
  obtain ⟨R,J,b,hr⟩ := realize ht hg
  apply transfer ht b a
  intro α
  exact ((ha α).2 G χ hg).congr' (Eventually.of_forall fun j => ((hr j).2 α).symm)

theorem continuity : NormalPushSpec.continuity := by
  intro N q m T f F A R L U ht ho hu hl hc ha hr α
  obtain ⟨t,_,hp,hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let K := lipschitzExtensionConstant (E q) * L
  have ex (j : ℕ) : ∃ (g : E N → E q) (B : AmbientCurrent q m),
      (∀ x ∈ currentSupport T, dist (F j x) (g x) < t j) ∧
      dist (B α) (R j α) < t j ∧ (∀ x ∈ currentSupport T, ‖fderiv ℝ g x‖ ≤ K) ∧
      ∃ χ, IsSmoothPush T g χ B := by
    obtain ⟨g,hg,he⟩ := (hl j).extend_finite_dimension
    obtain ⟨G,S,a,_⟩ := approxNear ht ho hu hg he
    obtain ⟨i,hi,hi'⟩ := ((Metric.tendstoUniformlyOn_iff.mp a.conv _ (hp j)).and
      (Metric.tendsto_nhds.mp (converges ht (hr j) a α) _ (hp j))).exists
    exact ⟨_,_,hi,hi',a.bound i,a.maps i⟩
  choose G B hG hB hb hm using ex
  have a : Approx T f G B K := by
    refine ⟨Metric.tendstoUniformlyOn_iff.mpr ?_,K.coe_nonneg,hb,hm⟩
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc (ε/2) (half_pos hε),
      hz.eventually (gt_mem_nhds (half_pos hε))] with j hj hj'
    intro x hx
    exact lt_of_le_of_lt (dist_triangle _ (F j x) _)
      (by linarith [hj x hx,hG j x hx,show t j < ε/2 from hj'])
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (converges ht ha a α) (ε/2) (half_pos hε),
    hz.eventually (gt_mem_nhds (half_pos hε))] with j hj hj'
  exact lt_of_le_of_lt (dist_triangle_left _ _ (B j α))
    (by linarith [hB j,show t j < ε/2 from hj'])


lemma smulFamily {K D : ℝ≥0} {a : E N → ℝ} (ha : LipschitzWith D a)
    (hf : ∀ j, LipschitzWith K (F j))
    (hu : ∀ V, IsCompact V → TendstoUniformlyOn F f atTop V)
    {V : Set (E N)} (hv : IsCompact V) :
    TendstoUniformlyOn (fun j x => a x • F j x) (fun x => a x • f x) atTop V ∧
    ∃ M : ℝ≥0, ∀ j, LipschitzOnWith M (fun x => a x • F j x) V := by
  obtain ⟨A,hA,ha'⟩ := (hv.image ha.continuous).isBounded.exists_pos_norm_le
  have hx (x) (h : x ∈ V) : ‖a x‖ ≤ A := ha' _ (mem_image_of_mem _ h)
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu V hv) (ε/A) (div_pos hε hA)] with j hj
    intro x h
    rw [dist_eq_norm_sub,← smul_sub,norm_smul,← dist_eq_norm_sub]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hx x h) dist_nonneg)
      ((lt_div_iff₀' hA).mp (hj x h))
  obtain ⟨B,hB,hb⟩ := (Metric.isBounded_range_of_tendsto (fun j => F j 0)
    ((hu {0} isCompact_singleton).tendsto_at (mem_singleton _))).exists_pos_norm_le
  obtain ⟨R,hR,hr⟩ := hv.isBounded.exists_pos_norm_le
  let M := (K : ℝ) * R + B
  have hM (j) (y) (hy : y ∈ V) : ‖F j y‖ ≤ M := by
    refine (norm_le_norm_sub_add (F j y) (F j 0)).trans (add_le_add ?_ (hb _ (mem_range_self j)))
    rw [← dist_eq_norm_sub]
    exact ((hf j).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa using hr y hy) K.coe_nonneg)
  refine ⟨⟨A * K + D * M,by unfold M; positivity⟩,fun j =>
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x h y k
  refine (dist_triangle _ (a x • F j y) _).trans ?_
  rw [dist_eq_norm_sub,← smul_sub,norm_smul,← dist_eq_norm_sub,
    dist_eq_norm_sub (a x • F j y),← sub_smul,norm_smul,← dist_eq_norm_sub]
  refine (add_le_add (mul_le_mul (hx x h) ((hf j).dist_le_mul _ _) dist_nonneg hA.le)
    (mul_le_mul (ha.dist_le_mul _ _) (hM j y k) (norm_nonneg _) (by positivity))).trans_eq ?_
  change _ = (A * K + D * M) * dist x y
  ring

structure Regularization (f : E N → E q) (F : ℕ → E N → E q) (K : ℝ≥0) : Prop where
  smooth : ∀ j, ContDiff ℝ ∞ (F j)
  lip : ∀ j, LipschitzWith K (F j)
  conv : ∀ V, IsCompact V → TendstoUniformlyOn F f atTop V

variable {K D : ℝ≥0}

lemma regularize (hf : LipschitzWith K f) : ∃ F, Regularization f F K := by
  obtain ⟨t,_,_,hs,hc⟩ := mollify hf
  exact ⟨_,fun j => (hs j).1,fun j => (hs j).2,hc⟩

lemma projected (a : Regularization f F K) (V : Set (E (N+1))) (hv : IsCompact V) :
    TendstoUniformlyOn (fun j => F j ∘ spaceProjection N) (f ∘ spaceProjection N) atTop V :=
  ((a.conv _ (hv.image (spaceProjection N).continuous)).comp (spaceProjection N)).mono
    (fun _ hx => mem_image_of_mem _ hx)

lemma straightApprox (a : Regularization f F K) (b : Regularization g G D)
    {A : Set (E (N+1))} (ha : IsCompact A) :
    IsSmoothApproximation A (straightHomotopy f g) (fun j => straightHomotopy (F j) (G j)) := by
  obtain ⟨V,hv,hi,_⟩ := exists_compact_between ha isOpen_univ (subset_univ _)
  obtain ⟨U,hu,huv,_⟩ := exists_compact_between hv isOpen_univ (subset_univ _)
  let t := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (N+1)) 0
  obtain ⟨hc,M,hM⟩ := smulFamily ((LipschitzWith.const (1 : ℝ)).sub t.lipschitzWith)
    (fun j => (a.lip j).comp (spaceProjection N).lipschitzWith) (projected a) hu
  obtain ⟨hd,R,hR⟩ := smulFamily t.lipschitzWith
    (fun j => (b.lip j).comp (spaceProjection N).lipschitzWith) (projected b) hu
  exact ⟨V,⟨hv,hi⟩,(hc.add hd).mono (huv.trans interior_subset),↑(M+R),(M+R).coe_nonneg,
    fun j x hx => ⟨SmoothHomotopy.smoothAt (a.smooth j).contDiffAt (b.smooth j).contDiffAt,
      norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp (huv hx))
        ((hM j).add (hR j))⟩⟩

lemma sweepLimit (ht : CompactNormal T) (a : Regularization f F K) (b : Regularization g G D)
    {H : ℕ → AmbientCurrent q (m+1)} (h : ∀ j, sweep T (F j) (G j) (H j)) :
    ∃ A, IsHomotopyCurrent T f g A ∧ CompactNormal A ∧ currentWeaklyConverges atTop H A := by
  obtain ⟨P,hp,hn,_⟩ := interval ht
  have happrox := straightApprox a b hn.1
  obtain ⟨A,hA,hc,_⟩ := fromApprox hn happrox
  obtain ⟨V,hv,hu,L,hL,hl⟩ := happrox
  have sub := hv.2.trans interior_subset
  refine ⟨A,⟨P,hp,hA⟩,hc,converges hn hA (F := fun j => straightHomotopy (F j) (G j))
    (L := L) ⟨hu.mono sub,hL,fun j x hx => (hl j x (sub hx)).2,?_⟩⟩
  intro j
  obtain ⟨_,Q,χ,hq,_,hs⟩ := h j
  have eq : Q = P := ContinuousLinearMap.ext fun α => (hq α).trans (hp α).symm
  subst Q
  exact ⟨χ,hs⟩

lemma sweepMass (ht : CompactNormal T) (hf : LipschitzWith K f) (hg : LipschitzWith D g)
    (a : Regularization f F K) (b : Regularization g G D)
    {H : ℕ → AmbientCurrent q (m+1)} {A : AmbientCurrent q (m+1)}
    (hw : currentWeaklyConverges atTop H A) (hn : ∀ j, CompactNormal (H j))
    {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ j, (currentMass (H j)).toReal ≤ supportDisplacement T (F j) (G j) * C) :
    (currentMass A).toReal ≤ supportDisplacement T f g * C := by
  let d := supportDisplacement T f g
  have hd : 0 ≤ d := by
    apply Real.sSup_nonneg
    rintro _ ⟨x,_,rfl⟩
    exact norm_nonneg _
  have hx (x) (h : x ∈ currentSupport T) : dist (f x) (g x) ≤ d := by
    rw [dist_eq_norm_sub]
    exact le_csSup (ht.1.image (hf.continuous.sub hg.continuous).norm).bddAbove
      (mem_image_of_mem _ h)
  obtain ⟨t,_,hp,hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hz' : Tendsto (fun i => (t i + d + t i) * C) atTop (𝓝 (d * C)) := by
    simpa only [zero_add,add_zero] using ((hz.add_const d).add hz).mul_const C
  apply ge_of_tendsto' hz'
  intro i
  have hp' := hp i
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine iSup_le fun α => iSup_le fun hs => iSup_le fun hα =>
    le_of_tendsto (ENNReal.tendsto_ofReal (hw α)) ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (a.conv _ ht.1) _ hp',
    Metric.tendstoUniformlyOn_iff.mp (b.conv _ ht.1) _ hp'] with j h₁ h₂
  have he : ENNReal.ofReal (H j α) ≤ currentMass (H j) :=
    le_iSup_of_le α (le_iSup_of_le hs (le_iSup_of_le hα le_rfl))
  refine he.trans ?_
  rw [← ENNReal.ofReal_toReal (hn j).2.1.ne]
  refine ENNReal.ofReal_le_ofReal ((hm j).trans (mul_le_mul_of_nonneg_right
    (disp_le (by positivity) ?_) hc))
  intro x h
  exact (dist_triangle _ (g x) _).trans (add_le_add
    ((dist_triangle_left _ _ (f x)).trans (add_le_add (h₁ x h).le (hx x h))) (h₂ x h).le)

theorem homotopy : NormalPushSpec.homotopy := by
  intro N q m T f g K D A Z ht hf hg ha hz
  obtain ⟨F,a⟩ := regularize hf
  obtain ⟨G,b⟩ := regularize hg
  choose χ ψ S R hS hR hL hF hG using fun j =>
    SmoothHomotopy.endpointData ht (a.smooth j) (b.smooth j) (a.lip j) (b.lip j)
  have hs := converges ht ha (F := F) (S := S)
    ⟨a.conv _ ht.1,hL 0,hF,fun j => ⟨_,hS j⟩⟩
  have hr := converges ht hz (F := G) (S := R)
    ⟨b.conv _ ht.1,hL 0,hG,fun j => ⟨_,hR j⟩⟩
  choose H B hh hb he _ hm _ using fun j =>
    SmoothHomotopy.homotopy ht (hS j) (hR j) (hL j) (hF j) (hG j)
  obtain ⟨P,hp,cp,wp⟩ := sweepLimit ht a b hh
  obtain ⟨Q,hq,cq,wq⟩ := sweepLimit (bdNormal ht) a b hb
  refine ⟨P,Q,hp,hq,cp,cq,?_,?_⟩
  · intro α
    have h := (wp (formD ⊤ m α)).add
      (wq (Eq.mpr (congrArg (AmbientTest q) (sub_add_cancel m 1)) α))
    exact tendsto_nhds_unique ((hr α).sub (hs α))
      (h.congr' (Eventually.of_forall fun j => (he j α).symm))
  · rw [mul_assoc]
    apply sweepMass ht hf hg a b wp (fun j => (hh j).1)
      (mul_nonneg (pow_nonneg (hL 0) _) ENNReal.toReal_nonneg)
    intro j
    rw [← mul_assoc]
    exact hm j

end A056.NormalPush
