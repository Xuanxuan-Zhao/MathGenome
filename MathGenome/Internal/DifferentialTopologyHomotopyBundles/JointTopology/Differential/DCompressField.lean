import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCompressField
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DProperDouble
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
namespace JointTopology.DCompressField
open SmoothManifolds TangentData DifferentialData DoubleData CompressData
  Set Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace ContDiff ENNReal Manifold
variable {m n : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]

private lemma coneDim (S : Manifold m a M) (T : Manifold n .euclidean (ModelData.Euclidean n))
    (hd : EmbeddedData.euclideanChart n ∈ T.smoothStructure.val)
    (α : M → Space n) (ha : IsSmooth S T (fun x => WithLp.ofLp (α x))) :
    dimH (range fun p : M × ℝ => p.2 • α p.1) ≤ ↑(m+1 : ℕ) := by
  let := S.topologicalManifold.secondCountable
  let G := fun p : M × ℝ => p.2 • α p.1
  have localBound : ∀ p, ∃ V ∈ 𝓝 p, dimH (G '' V) ≤ ↑(m+1 : ℕ) := by
    rintro ⟨x,t⟩
    obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 x
    obtain ⟨U,hu,hxu,g,hg,heq⟩ := (ha x).2 e he _ hd hx (mem_univ _)
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
    let F := fun p : ModelData.Euclidean m × ℝ => p.2 • L (g p.1)
    have hF : DifferentiableOn ℝ F (U ×ˢ univ) := by
      intro p hp
      have h := (hg.contDiffAt (hu.mem_nhds hp.1)).differentiableAt (by simp)
      exact (differentiableAt_snd.smul (L.differentiableAt.comp p
        (h.comp p differentiableAt_fst))).differentiableWithinAt
    have ev : ∀ᶠ y in 𝓝 x, (e y).val ∈ U ∧ L (g (e y).val) = α y := by
      filter_upwards [(continuous_subtype_val.continuousAt.comp (e.continuousAt hx)).preimage_mem_nhds
        (hu.mem_nhds hxu), heq] with y hy hey
      exact ⟨hy,congrArg L hey⟩
    refine ⟨_, (continuous_fst.tendsto (x,t)).eventually ev, ?_⟩
    calc
      _ ≤ dimH (F '' (U ×ˢ univ)) := by
        apply dimH_mono
        rintro _ ⟨p,hp,rfl⟩
        exact ⟨((e p.1).val,p.2),⟨hp.1,trivial⟩,congrArg (p.2 • ·) hp.2⟩
      _ ≤ _ := hF.dimH_image_le
      _ ≤ dimH (univ : Set (ModelData.Euclidean m × ℝ)) := dimH_mono (subset_univ _)
      _ = _ := by simp [Real.dimH_univ_eq_finrank, finrank_prod, ModelData.Euclidean]
  choose V hv hb using localBound
  obtain ⟨s,hs,he⟩ := TopologicalSpace.countable_cover_nhds hv
  change dimH (range G) ≤ _
  rw [← image_univ, ← he, image_iUnion]
  simp only [image_iUnion, dimH_bUnion hs]
  exact iSup₂_le fun x _ => hb x

omit [TopologicalSpace M] in
private lemma direction (hm : 2 ≤ m) (α β : M → Space (m+m))
    (hb : ∀ x, β x = ‖α x‖⁻¹ • α x)
    (hd : dimH (range fun p : M × ℝ => p.2 • α p.1) ≤ ↑(m+1 : ℕ))
    (s : Set M) (hs : s.Finite) :
    ∃ v : Space (m+m), ‖v‖ = 1 ∧ (∀ x, v ≠ -β x) ∧
      ∀ x ∈ s, ∀ y ∈ s, v ∉ Submodule.span ℝ {β x, β y} := by
  let P := fun x y : M => (Submodule.span ℝ {β x, β y} : Set (Space (m+m)))
  have hp : ∀ x y, dimH (P x y) ≤ ↑(m+1 : ℕ) := by
    intro x y
    let F := fun p : ℝ × ℝ => p.1 • β x + p.2 • β y
    have hF : Differentiable ℝ F := by
      unfold F
      fun_prop
    refine (dimH_mono (show P x y ⊆ range F from ?_)).trans (hF.dimH_range_le.trans ?_)
    · intro z hz
      obtain ⟨a,b,h⟩ := Submodule.mem_span_pair.mp hz
      exact ⟨(a,b),h⟩
    · simp only [finrank_prod,finrank_self]
      exact Nat.cast_le.mpr (by omega)
  let A := ({0} : Set (Space (m+m))) ∪ (range fun p : M × ℝ => p.2 • α p.1) ∪
    ⋃ x ∈ s, ⋃ y ∈ s, P x y
  have hA : dimH A ≤ ↑(m+1 : ℕ) := by
    unfold A
    rw [dimH_union,dimH_union,dimH_singleton,dimH_bUnion hs.countable]
    refine max_le (max_le (by simp) hd) (iSup₂_le fun x _ => ?_)
    rw [dimH_bUnion hs.countable]
    exact iSup₂_le fun y _ => hp x y
  have hn : A ≠ univ := by
    intro h
    rw [h,Real.dimH_univ_eq_finrank] at hA
    simp only [Space,finrank_euclideanSpace_fin,Nat.cast_le] at hA
    omega
  obtain ⟨z,hz⟩ := Set.nonempty_compl.mpr hn
  have hz0 : z ≠ 0 := fun h => hz (.inl (.inl h))
  have he : ‖z‖ • (‖z‖⁻¹ • z) = z := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz0) _
  refine ⟨‖z‖⁻¹ • z,norm_smul_inv_norm (𝕜 := ℝ) hz0,?_,?_⟩
  · intro x hx
    rw [hx,hb,smul_neg,smul_smul,← neg_smul] at he
    exact hz (.inl (.inr ⟨(x,_),he⟩))
  · intro x hx y hy h
    exact hz (.inr (mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr
      ⟨y,hy,he ▸ (Submodule.span ℝ {β x,β y}).smul_mem ‖z‖ h⟩⟩))

private lemma sumPos {x y : Space n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hne : x ≠ -y) : 0 < ⟪x+y,x⟫ ∧ 0 < ⟪x+y,y⟫ := by
  have h := real_inner_self_pos.mpr (mt eq_neg_of_add_eq_zero_left hne)
  simp only [inner_add_left, inner_add_right,real_inner_self_eq_norm_sq,hx,hy,
    real_inner_comm x y] at h ⊢
  constructor <;> linarith

private lemma threePos {x y v : Space n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hne : x ≠ -y) (hv : v ∉ Submodule.span ℝ {x,y}) :
    ∃ w, 0 < ⟪w,v⟫ ∧ 0 < ⟪w,x⟫ ∧ 0 < ⟪w,y⟫ := by
  let P := Submodule.span ℝ {x,y}
  let u := v - P.starProjection v
  have hu : u ≠ 0 := fun h => hv ((sub_eq_zero.mp h).symm ▸ P.starProjection_apply_mem v)
  have ho : ∀ z ∈ P, ⟪u,z⟫ = 0 :=
    (P.mem_orthogonal' _).mp (P.sub_starProjection_mem_orthogonal v)
  have hp : 0 < ⟪u,v⟫ := by
    have h : 0 < ⟪u,v - P.starProjection v⟫ := real_inner_self_pos.mpr hu
    rwa [inner_sub_right,ho _ (P.starProjection_apply_mem v),sub_zero] at h
  let r := (1 - ⟪x+y,v⟫) / ⟪u,v⟫
  refine ⟨(x+y) + r • u, ?_, ?_, ?_⟩
  · rw [inner_add_left,real_inner_smul_left,show r * ⟪u,v⟫ = _ from div_mul_cancel₀ _ hp.ne']
    linarith
  · rw [inner_add_left,real_inner_smul_left,ho x (Submodule.subset_span (by simp)),mul_zero,add_zero]
    exact (sumPos hx hy hne).1
  · rw [inner_add_left,real_inner_smul_left,ho y (Submodule.subset_span (by simp)),mul_zero,add_zero]
    exact (sumPos hx hy hne).2

omit [TopologicalSpace M] in
private lemma fiberChoice {f : M → ModelData.Euclidean n} (ht : TripleFree f)
    {β : M → Space n} (hb : ∀ x, ‖β x‖ = 1)
    (hne : ∀ x y, DoublePair f x y → β x ≠ -β y)
    {v : Space n} (hv : ‖v‖ = 1) (ha : ∀ x, v ≠ -β x)
    (hp : ∀ x y, DoublePair f x y → v ∉ Submodule.span ℝ {β x,β y})
    (x : M) : ∃ w, 0 < ⟪w,v⟫ ∧ ∀ y, f y = f x → 0 < ⟪w,β y⟫ := by
  by_cases h : ∃ y, DoublePair f x y
  · obtain ⟨y,hy⟩ := h
    obtain ⟨w,hw,hx,hw'⟩ := threePos (hb x) (hb y) (hne x y hy) (hp x y hy)
    refine ⟨w,hw,?_⟩
    rcases ht (f x) with hs|⟨i,j,hij⟩
    · exact (hy.1 (hs rfl hy.2.symm)).elim
    intro z hz
    have H : z = x ∨ z = y := by
      have hi := hij x rfl
      have hj := hij y hy.2.symm
      have hk := hij z hz
      have := hy.1
      grind
    rcases H with rfl|rfl <;> assumption
  · obtain ⟨h1,h2⟩ := sumPos hv (hb x) (ha x)
    refine ⟨_,h1,fun y hy => ?_⟩
    have : x = y := by_contra fun hn => h ⟨y,hn,hy.symm⟩
    rwa [← this]

private lemma mix {x y z : Space n} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : r+s = 1) (hx : 0 < ⟪x,z⟫) (hy : 0 < ⟪y,z⟫) :
    0 < ⟪r • x + s • y,z⟫ := by
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rcases hr.eq_or_lt with h|h
  · rw [← h,zero_add] at he
    simpa [← h,he] using hy
  exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hs hy.le)

private lemma patch [CompactSpace M] (f β : M → Space n) (hf : Continuous f)
    (hb : Continuous β) (v : Space n) (hv : ‖v‖ = 1)
    (hl : ∀ x, ∃ w, 0 < ⟪w,v⟫ ∧ ∀ y, f y = f x → 0 < ⟪w,β y⟫) :
    ∃ (X : Space n → Space n) (K : Set (Space n)) (c B : ℝ),
      ContDiff ℝ ∞ X ∧ IsCompact K ∧ (∀ z, z ∉ K → X z = v) ∧
      0 < c ∧ (∀ z, c ≤ ⟪X z,v⟫) ∧ (∀ z, ‖X z‖ ≤ B) ∧ ∀ x, 0 < ⟪X (f x),β x⟫ := by
  have hpos : 0 < ⟪v,v⟫ := by rw [real_inner_self_eq_norm_sq,hv]; norm_num
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball 0).mp (isCompact_range hf).isBounded
  let U := Metric.ball (0 : Space n) (max R 1)
  let K := Metric.closedBall (0 : Space n) (max R 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hu : range f ⊆ U := hR.trans (Metric.ball_subset_ball (le_max_left _ _))
  let t := fun z : Space n => {w | 0 < ⟪w,v⟫ ∧ (∀ y, f y = z → 0 < ⟪w,β y⟫) ∧
    (z ∉ U → w = v)}
  have hc : ∀ z, Convex ℝ (t z) := by
    rintro z x ⟨hx,hx',hxv⟩ y ⟨hy,hy',hyv⟩ r s hr hs he
    refine ⟨mix hr hs he hx hy,fun p h => mix hr hs he (hx' p h) (hy' p h),fun h => ?_⟩
    rw [hxv h,hyv h,← add_smul,he,one_smul]
  have loc : ∀ z, ∃ w, ∀ᶠ u in 𝓝 z, w ∈ t u := by
    intro z
    by_cases h : z ∈ range f
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨w,hw,hw'⟩ := hl x
      have cl : IsClosed (f '' {y | ⟪w,β y⟫ ≤ 0}) :=
        ((isClosed_le (continuous_const.inner hb) continuous_const).isCompact.image hf).isClosed
      have hn : f x ∉ f '' {y | ⟪w,β y⟫ ≤ 0} := by
        rintro ⟨y,hy,he⟩
        exact (hw' y he).not_ge hy
      refine ⟨w,?_⟩
      filter_upwards [cl.isOpen_compl.mem_nhds hn,Metric.isOpen_ball.mem_nhds
        (hu (mem_range_self x))] with u h1 h2
      exact ⟨hw,fun y hy => lt_of_not_ge fun hh => h1 ⟨y,hh,hy⟩,fun h => (h h2).elim⟩
    · refine ⟨v,?_⟩
      filter_upwards [(isCompact_range hf).isClosed.isOpen_compl.mem_nhds h] with u hu'
      exact ⟨hpos,fun y hy => (hu' ⟨y,hy⟩).elim,fun _ => rfl⟩
  obtain ⟨X,hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := ⊤) 𝓘(ℝ, Space n) hc loc
  have he : ∀ z, z ∉ K → X z = v := fun z h => (hX z).2.2 (fun hz => h (Metric.ball_subset_closedBall hz))
  have hk : K.Nonempty := ⟨0,Metric.mem_closedBall_self (le_trans zero_le_one (le_max_right _ _))⟩
  obtain ⟨p,_,hp⟩ := hK.exists_isMinOn (f := fun z => ⟪X z,v⟫) hk (X.property.continuous.inner (continuous_const (y := v))).continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn X.property.continuous.continuousOn
  refine ⟨X,K,min ⟪X p,v⟫ ⟪v,v⟫,max B ‖v‖,contMDiff_iff_contDiff.mp X.property,hK,he,
    lt_min (hX p).1 hpos,?_,?_,fun x => (hX _).2.1 x rfl⟩
  · intro z
    by_cases hz : z ∈ K
    · exact (min_le_left _ _).trans (hp hz)
    rw [he z hz]
    exact min_le_right _ _
  · intro z
    by_cases hz : z ∈ K
    · exact (hB z hz).trans (le_max_left _ _)
    rw [he z hz]
    exact le_max_right _ _

theorem field : fieldType := by
  intro m hm a M _ _ S T hd f hf ht htr α ha hn ho
  let β := fun x => ‖α x‖⁻¹ • α x
  have hb : ∀ x, ‖β x‖ = 1 := fun x => norm_smul_inv_norm (𝕜 := ℝ) (hn x)
  refine ⟨hb,?_⟩
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+m) => ℝ)).symm
  have orth : ∀ x z (A : TangentData.TangentSpace S x →ₗ[ℝ] TangentData.TangentSpace T z),
      AtValue S T f x z A →
      ∀ D : TangentData.TangentSpace T z ≃ₗ[ℝ] ModelData.Euclidean (m+m),
      IsChartCoordinates T z (EmbeddedData.euclideanChart (m+m)) D →
      ∀ w, ⟪L (D (A w)), β x⟫ = 0 := by
    rintro x _ A ⟨rfl,hA⟩ D hD w
    unfold β
    rw [real_inner_smul_right,show ⟪L (D (A w)),α x⟫ = 0 from ho x A hA D hD w,mul_zero]
  have hne : ∀ x y, DoublePair f x y → β x ≠ -β y := by
    intro x y hxy he
    obtain ⟨_,A,B,hA,hB,hAB⟩ := htr x y hxy
    obtain ⟨D,hD⟩ := FiniteRegularity.exists_smooth_chart_coordinates T (f x) _ hd (mem_univ _)
    have H : D.symm (L.symm (β x)) ∈ LinearMap.range A ⊔ LinearMap.range B := by
      rw [hAB.sup_eq_top]; trivial
    obtain ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,hpq⟩ := Submodule.mem_sup.mp H
    have h : ⟪L (D (A p + B q)),β x⟫ = 0 := by
      rw [map_add,map_add,inner_add_left,orth x _ A hA D hD p,he,inner_neg_right,
        orth y _ B hB D hD q,neg_zero,add_zero]
    rw [hpq,D.apply_symm_apply,L.apply_symm_apply,real_inner_self_eq_norm_sq,hb] at h
    norm_num at h
  obtain ⟨v,hv,hav,hp⟩ := direction hm α β (fun _ => rfl) (coneDim S T hd α ha)
    _ (DProperDouble.finite S T f hf htr).2
  have hp' : ∀ x y, DoublePair f x y → v ∉ Submodule.span ℝ {β x,β y} :=
    fun x y h => hp x ⟨y,h⟩ y ⟨x,Ne.symm h.1,h.2.symm⟩
  have ca : Continuous α := L.continuous.comp
    (show Continuous (fun x => WithLp.ofLp (α x)) from continuous_iff_continuousAt.mpr fun x => (ha x).1)
  have cb : Continuous β := (ca.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul ca
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf.1 x).1
  have hl : ∀ x, ∃ w, 0 < ⟪w,v⟫ ∧ ∀ y, L (f y) = L (f x) → 0 < ⟪w,β y⟫ := by
    intro x
    obtain ⟨w,hw,hw'⟩ := fiberChoice ht hb hne hv hav hp' x
    exact ⟨w,hw,fun y h => hw' y (L.injective h)⟩
  obtain ⟨X,K,c,B,hX⟩ := patch (L ∘ f) β (L.continuous.comp cf) cb v hv hl
  exact ⟨v,X,K,c,B,hv,hav,hp',hX⟩

end JointTopology.DCompressField
