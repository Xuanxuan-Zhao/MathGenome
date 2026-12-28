import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DProperDouble
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.LocalEmbedding
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.ProperEmbedding

noncomputable section
namespace JointTopology.DProperDouble
open SmoothManifolds MapData FiniteRegularityData TangentData DifferentialData
  DoubleData ProperDoubleData Set Filter Topology
universe u v

variable {m n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]

private lemma inCharts (S : Manifold m a M) (T : Manifold (m+m) b N)
    (f : M → N) (hf : IsSmooth S T f) (p : M) (z : N)
    (L : TangentData.TangentSpace S p →ₗ[ℝ] TangentData.TangentSpace T z)
    (hL : AtValue S T f p z L) (d : ModelChart (m+m) b N)
    (hd : d ∈ T.smoothStructure.val) (hz : z ∈ d.source)
    (D : TangentData.TangentSpace T z ≃ₗ[ℝ] Euclidean (m+m)) (hD : IsChartCoordinates T z d D) :
    ∃ (c : M → Euclidean m) (g : Euclidean m → Euclidean (m+m))
      (J : Euclidean m →L[ℝ] Euclidean (m+m)),
      ContinuousAt c p ∧ (∀ᶠ q in 𝓝 p, (c q = c p → q = p) ∧ g (c q) = (d (f q)).val) ∧
      HasStrictFDerivAt g J (c p) ∧ ∀ v, ∃ w, J w = D (L v) := by
  obtain ⟨rfl,hL⟩ := hL
  obtain ⟨e,he,hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨E,hE⟩ := FiniteRegularity.exists_smooth_chart_coordinates S p e he hp
  obtain ⟨U,hU,hu,g,hg,heq⟩ := (hf p).2 e he d hd hp hz
  have hj := (hg.contDiffAt (hU.mem_nhds hu)).hasStrictFDerivAt (by simp)
  have hJ : chartDerivative e d f p = fderiv ℝ g (e p).val :=
    FiniteRegularity.coordinateDerivative_eq e _ p hp _ ⟨g,hj.hasFDerivAt,heq⟩
  refine ⟨fun q => (e q).val, g, _, continuous_subtype_val.continuousAt.comp
    (e.continuousAt hp), ?_, hj, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hp, heq] with q hq h
    exact ⟨fun H => e.injOn hq hp (Subtype.ext H), h⟩
  · intro v
    refine ⟨E v, ?_⟩
    rw [← hJ]
    exact (FiniteRegularity.smooth_jacobian_coordinateDerivative S T f hf p L hL
      e d he hd hp hz E D hE hD v).symm

private lemma isolatedDifference (g h : Euclidean m → Euclidean (m+m))
    (J K : Euclidean m →L[ℝ] Euclidean (m+m)) (p q : Euclidean m)
    (hg : HasStrictFDerivAt g J p) (hh : HasStrictFDerivAt h K q)
    (hs : ∀ z, ∃ v w, J v - K w = z) (he : g p = h q) :
    ∀ᶠ t : Euclidean m × Euclidean m in 𝓝 (p,q), g t.1 = h t.2 → t = (p,q) := by
  let L := J.comp (ContinuousLinearMap.fst ℝ (Euclidean m) (Euclidean m)) -
    K.comp (ContinuousLinearMap.snd ℝ (Euclidean m) (Euclidean m))
  have surj : Function.Surjective L.toLinearMap := by
    intro z
    obtain ⟨v,w,hvw⟩ := hs z
    exact ⟨(v,w),hvw⟩
  have dim : Module.finrank ℝ (Euclidean m × Euclidean m) =
      Module.finrank ℝ (Euclidean (m+m)) := by
    simp [Module.finrank_prod, Euclidean, ModelData.Euclidean]
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj,surj⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (fun t : Euclidean m × Euclidean m => g t.1 - h t.2)
      (A : _ →L[ℝ] _) (p,q) :=
    (hg.comp (p,q) hasStrictFDerivAt_fst).sub (hh.comp (p,q) hasStrictFDerivAt_snd)
  have hi := hd.eventually_left_inverse
  filter_upwards [hi] with t ht eq
  exact ht.symm.trans (by rw [show g t.1 - h t.2 = g p - h q by rw [eq,he,sub_self,sub_self]]
                          exact hi.self_of_nhds)

private lemma isolatedPair (S : Manifold m a M) (T : Manifold (m+m) b N)
    (f : M → N) (hf : IsSmooth S T f) (x y : M) (ht : TransverseDouble S T f x y) :
    ∀ᶠ t : M × M in 𝓝 (x,y), f t.1 = f t.2 → t = (x,y) := by
  obtain ⟨⟨_,he⟩,A,B,hA,hB,hAB⟩ := ht
  obtain ⟨d,hd,hz⟩ := T.smoothStructure.property.1.1 (f x)
  obtain ⟨D,hD⟩ := FiniteRegularity.exists_smooth_chart_coordinates T (f x) d hd hz
  obtain ⟨c,g,J,hc,hcg,hg,hJ⟩ := inCharts S T f hf x _ A hA d hd hz D hD
  obtain ⟨r,h,K,hr,hrh,hh,hK⟩ := inCharts S T f hf y _ B hB d hd hz D hD
  have hs : ∀ z, ∃ v w, J v - K w = z := by
    intro z
    have hz' : D.symm z ∈ LinearMap.range A ⊔ LinearMap.range B := by
      rw [hAB.sup_eq_top]; trivial
    obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,hab⟩ := Submodule.mem_sup.mp hz'
    obtain ⟨v,hv⟩ := hJ a
    obtain ⟨w,hw⟩ := hK b
    exact ⟨v,-w,by rw [map_neg,sub_neg_eq_add,hv,hw,← map_add,hab,D.apply_symm_apply]⟩
  have eq : g (c x) = h (r y) := by
    rw [hcg.self_of_nhds.2,hrh.self_of_nhds.2,he]
  have htend : Tendsto (fun t : M × M => (c t.1,r t.2)) (𝓝 (x,y)) (𝓝 (c x,r y)) :=
    (hc.tendsto.comp (continuous_fst.tendsto (x,y))).prodMk_nhds (hr.tendsto.comp (continuous_snd.tendsto (x,y)))
  filter_upwards [htend.eventually (isolatedDifference g h J K _ _ hg hh hs eq),
    (continuous_fst.tendsto (x,y)).eventually hcg,
    (continuous_snd.tendsto (x,y)).eventually hrh] with t hi h1 h2 ht
  have H : (c t.1, r t.2) = (c x,r y) := hi (by rw [h1.2,h2.2,ht])
  exact Prod.ext (h1.1 (congrArg Prod.fst H)) (h2.1 (congrArg Prod.snd H))

private lemma closedDiscrete {X : Type*} [TopologicalSpace X] [T1Space X]
    {s : Set X} (h : ∀ x, ∃ U ∈ 𝓝 x, (U ∩ s).Finite) : IsClosed s ∧ IsDiscrete s := by
  apply compl_mem_codiscrete_iff.mp
  apply codiscreteWithin_iff_locallyFiniteComplementWithin.mpr
  intro x _
  simpa using h x

private lemma ofCompactTest {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {s : Set X}
    (h : ∀ K : Set X, IsCompact K → (K ∩ s).Finite) : ClosedLocallyFinite s := by
  have hl : ∀ x, ∃ U ∈ 𝓝 x, (U ∩ s).Finite := by
    intro x
    obtain ⟨U,hU,hx⟩ := exists_compact_mem_nhds x
    exact ⟨U,hx,h U hU⟩
  exact ⟨(closedDiscrete hl).1,(closedDiscrete hl).2,hl,h⟩

private lemma pairs (S : Manifold m a M) (T : Manifold (m+m) b N)
    (f : M → N) (hf : IsSmoothImmersion S T f)
    (ht : ∀ x y, DoublePair f x y → TransverseDouble S T f x y)
    (K : Set M) (hk : IsCompact K) :
    ((K ×ˢ K) ∩ {t : M × M | DoublePair f t.1 t.2}).Finite := by
  let := S.topologicalManifold.hausdorff
  let := T.topologicalManifold.hausdorff
  suffices H : IsClosed {t : M × M | DoublePair f t.1 t.2} ∧
      IsDiscrete {t : M × M | DoublePair f t.1 t.2} from
    ((hk.prod hk).inter_right H.1).finite (H.2.mono inter_subset_right)
  apply closedDiscrete
  rintro ⟨x,y⟩
  suffices H : ∀ᶠ t : M × M in 𝓝 (x,y), DoublePair f t.1 t.2 → t = (x,y) from
    ⟨_, H, (finite_singleton (x,y)).subset (fun _ h => h.1 h.2)⟩
  by_cases hxy : x = y
  · subst y
    have h1 := manifoldContDiff_of_le ⊤ 1 _ _ f (by simp) hf.1
    obtain ⟨U,hu,hx,hE⟩ := LocalEmbedding.exists_isEmbedding_restriction S T f h1 x (hf.2 x)
    filter_upwards [(continuous_fst.tendsto (x,x)).eventually (hu.eventually_mem hx),
      (continuous_snd.tendsto (x,x)).eventually (hu.eventually_mem hx)] with t h k hd
    exact (hd.1 (congrArg Subtype.val (hE.injective
      (show f (⟨t.1,h⟩ : U).val = f (⟨t.2,k⟩ : U).val from hd.2)))).elim
  by_cases he : f x = f y
  · filter_upwards [isolatedPair S T f hf.1 x y (ht x y ⟨hxy,he⟩)] with t h hd
    exact h hd.2
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf.1 z).1
  have H := (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)).isOpen_compl
  filter_upwards [H.mem_nhds (show (x,y) ∈ _ from he)] with t h hd
  exact (h hd.2).elim

theorem locallyFinite : localType.{u} := by
  intro m a b M N _ _ S T f hf hp ht
  let := S.topologicalManifold.hausdorff
  let := T.topologicalManifold.hausdorff
  let := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let := TopologicalManifold.locallyCompactSpace T.topologicalManifold
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf.1 z).1
  have H : ∀ K : Set N, IsCompact K → (f ⁻¹' K ∩ preimages f).Finite := by
    intro K hk
    apply ((pairs S T f hf ht _ (hp K hk)).image Prod.fst).subset
    rintro x ⟨hx,y,hxy⟩
    exact ⟨(x,y),⟨⟨hx,show f y ∈ K by rw [← hxy.2]; exact hx⟩,hxy⟩,rfl⟩
  constructor
  · apply ofCompactTest
    intro K hk
    apply ((H K hk).image f).subset
    rintro _ ⟨hx,x,hx',rfl⟩
    exact ⟨x,⟨hx,hx'⟩,rfl⟩
  · apply ofCompactTest
    intro K hk
    exact (H _ (hk.image hc)).subset (fun x h => ⟨⟨x,h.1,rfl⟩,h.2⟩)

theorem finite : compactType.{u} := by
  intro m a b M N _ _ _ S T f hf ht
  have h := (locallyFinite S T f hf (ProperEmbedding.compact_isProper S T f hf.1) ht).2
  have k := h.1.isCompact.finite h.2.1
  exact ⟨k.image f,k⟩

theorem singleSheet : sheetType.{u,v} := by
  intro m n a b M N _ _ S T f hf hp x hx U hu
  have h1 := manifoldContDiff_of_le ⊤ 1 _ _ f (by simp) hf.1
  obtain ⟨W,hw,hxw,hE⟩ := LocalEmbedding.exists_isEmbedding_restriction S T f h1 x (hf.2 x)
  obtain ⟨O,ho,hop,hxo⟩ := mem_nhds_iff.mp (inter_mem hu (hw.mem_nhds hxw))
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf.1 z).1
  let V := (f '' Oᶜ)ᶜ
  have hs : f ⁻¹' V ⊆ O := fun y hy => by
    by_contra hn
    exact hy ⟨y,hn,rfl⟩
  refine ⟨V,(ProperEmbedding.proper_isClosedMap T f hc hp _ hop.isClosed_compl).isOpen_compl,
    ?_,fun _ h => (ho (hs h)).1,?_⟩
  · rintro ⟨y,hy,he⟩
    exact hy ((hx y he).symm ▸ hxo)
  · exact hE.comp (IsEmbedding.subtypeVal.codRestrict W
      (fun y : ↥(f ⁻¹' V) => (ho (hs y.property)).2))

end JointTopology.DProperDouble
