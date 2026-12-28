import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTrackCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace JointTopology.DTrackCharts
open SmoothManifolds SmoothManifolds.FiniteRegularityData
  Filter Topology Set
noncomputable section
universe u v

private theorem localRetraction {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [CompleteSpace X] {f : X → Y} {x : X}
    (hs : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f p)
    (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ R : Y → X, (∀ᶠ p in 𝓝 x, R (f p) = p) ∧
      ∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ (⊤ : ℕ∞) R y := by
  obtain ⟨A,hA⟩ := (fderiv ℝ f x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P := A.toContinuousLinearMap
  let g := P ∘ f
  have hg : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) g p :=
    hs.mono fun p hp => P.contDiff.contDiffAt.comp p hp
  have hd : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) x := by
    have eq : P.comp (fderiv ℝ f x) = (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) :=
      ContinuousLinearMap.coe_injective hA
    rw [← eq]
    exact P.hasFDerivAt.comp x (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have h := hg.self_of_nhds
  let e := h.toOpenPartialHomeomorph g hd hn
  have hx : x ∈ e.source := h.mem_toOpenPartialHomeomorph_source hd hn
  refine ⟨e.symm ∘ P, (e.open_source.eventually_mem hx).mono fun p hp => e.left_inv hp, ?_⟩
  have hu : (fderiv ℝ g x).IsInvertible := ⟨_,hd.fderiv.symm⟩
  have hv := (h.continuousAt_fderiv hn).eventually hu.eventually_nhds
  have ht : Tendsto (e.symm ∘ P) (𝓝 (f x)) (𝓝 x) := by
    have he : ContinuousAt e.symm (P (f x)) := e.symm.continuousAt (e.map_source hx)
    have hh := (he.comp P.continuous.continuousAt).tendsto
    rwa [Function.comp_apply, show e.symm (P (f x)) = x from e.left_inv hx] at hh
  filter_upwards [ht.eventually hg, ht.eventually hv,
    P.continuous.continuousAt.eventually (e.open_target.eventually_mem
      (show P (f x) ∈ e.target from e.map_source hx))] with y hy hiy hty
  obtain ⟨L,hL⟩ := hiy
  have hdy : HasFDerivAt g (L : X →L[ℝ] X) (e.symm (P y)) := by
    rw [hL]
    exact (hy.differentiableAt hn).hasFDerivAt
  exact (e.contDiffAt_symm hty hdy hy).comp y P.contDiff.contDiffAt

variable {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]

private theorem trackRank (S : Manifold m a M) (T : Manifold n b N)
    (H : unitInterval × M → N) (h : IsEmbeddingIsotopy S T H)
    (z : unitInterval × M) (c : ModelChart m a M) (hc : c ∈ S.smoothStructure.val)
    (d : ModelChart n b N) (hd : d ∈ T.smoothStructure.val)
    (hx : z.2 ∈ c.source) (hy : H z ∈ d.source)
    (B : ℝ × Euclidean m → Euclidean n)
    (hb : DifferentiableAt ℝ B (z.1.val,(c z.2).val))
    (he : (fun q : unitInterval × M => B (q.1.val,(c q.2).val)) =ᶠ[𝓝 z]
      (fun q => (d (H q)).val)) :
    Function.Injective (fderiv ℝ (fun p => (p.1,B p)) (z.1.val,(c z.2).val)) := by
  let f := fun x => H (z.1,x)
  let D := fderiv ℝ B (z.1.val,(c z.2).val)
  have eq : chartDerivative c d f z.2 =
      D.comp ((0 : Euclidean m →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) := by
    apply FiniteRegularity.coordinateDerivative_eq c _ _ hx
    refine ⟨fun v => B (z.1.val,v), ?_, ?_⟩
    · exact hb.hasFDerivAt.comp (c z.2).val
        ((hasFDerivAt_const z.1.val _).prodMk (hasFDerivAt_id _))
    · have ht : Continuous (fun x : M => (z.1,x)) := continuous_const.prodMk continuous_id
      exact he.comp_tendsto (ht.tendsto z.2)
  obtain ⟨_,F,G,L,hL,hi⟩ := (h.2 z.1).2.2.1 z.2
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  have inj : Function.Injective (chartDerivative c d f z.2) := by
    intro v w hv
    obtain ⟨r,rfl⟩ := (F.coordinates c hc hx).surjective v
    obtain ⟨s,rfl⟩ := (F.coordinates c hc hx).surjective w
    exact congrArg (F.coordinates c hc hx) (hi ((G.coordinates d hd hy).injective
      ((hL c d hc hd hx hy r).trans (hv.trans (hL c d hc hd hx hy s).symm))))
  rw [eq] at inj
  rw [(hasFDerivAt_fst.prodMk hb.hasFDerivAt).fderiv]
  rintro ⟨t,v⟩ ⟨s,w⟩ hh
  have hts : t = s := congrArg Prod.fst hh
  subst s
  have hD : D (t,v) = D (t,w) := congrArg Prod.snd hh
  have hsub := congrArg (fun y => y - D (t,0)) hD
  change D (t,v) - D (t,0) = D (t,w) - D (t,0) at hsub
  rw [← map_sub, ← map_sub] at hsub
  have hzero : D (0,v) = D (0,w) := by simpa using hsub
  exact Prod.ext rfl (inj hzero)

private theorem timeDerivative (B : ℝ × Euclidean m → Euclidean n)
    (g : unitInterval → Euclidean n) (t : unitInterval) (v : Euclidean m)
    (hb : DifferentiableAt ℝ B (t.val,v))
    (he : (fun s : unitInterval => B (s.val,v)) =ᶠ[𝓝 t] g) :
    HasDerivWithinAt (fun s : ℝ => g (projIcc 0 1 zero_le_one s))
      (fderiv ℝ B (t.val,v) (1,0)) (Icc 0 1) t.val := by
  have ht : Tendsto (projIcc 0 1 zero_le_one) (𝓝 t.val) (𝓝 t) := by
    simpa only [projIcc_of_mem zero_le_one t.property] using
      (continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).tendsto t.val
  have hd := hb.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s,v)) t.val
    ((hasDerivAt_id' t.val).prodMk (hasDerivAt_const t.val v))
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [nhdsWithin_le_nhds (he.comp_tendsto ht), self_mem_nhdsWithin] with s hs h
    change g (projIcc 0 1 zero_le_one s) = B (s,v)
    rw [← show B ((projIcc 0 1 zero_le_one s).val,v) = g _ from hs,
      projIcc_of_mem zero_le_one h]
  · rw [projIcc_of_mem zero_le_one t.property]
    exact he.eq_of_nhds.symm

theorem charts : TrackContracts.chartsType.{u,v} := by
  intro m n a b M N _ _ S T H hS _ h track
  let := hS.1
  let := T.topologicalManifold.hausdorff
  have ct : Continuous track :=
    (continuous_subtype_val.comp continuous_fst).prodMk h.1.1
  have emb : IsEmbedding track := by
    apply IsClosedEmbedding.isEmbedding
    apply ct.isClosedEmbedding
    rintro ⟨t,x⟩ ⟨s,y⟩ he
    have e : t = s := Subtype.ext (congrArg Prod.fst he)
    subst s
    exact Prod.ext rfl ((h.2 t).2.1 (congrArg Prod.snd he))
  refine ⟨emb,isCompact_range ct,?_⟩
  intro z c hc d hd hx hy src dst
  obtain ⟨U,ho,hz,B,hB,he⟩ := h.1.2 z c hc d hd hx hy
  have hs : ∀ᶠ p in 𝓝 (src z), ContDiffAt ℝ (⊤ : ℕ∞) B p :=
    (ho.eventually_mem hz).mono fun p hp => hB.contDiffAt (ho.mem_nhds hp)
  let f := fun p : ℝ × Euclidean m => (p.1,B p)
  have hf : ∀ᶠ p in 𝓝 (src z), ContDiffAt ℝ (⊤ : ℕ∞) f p :=
    hs.mono fun p hp => contDiffAt_fst.prodMk hp
  have hi := trackRank S T H h z c hc d hd hx hy B
    (hs.self_of_nhds.differentiableAt (by simp)) he
  obtain ⟨R,hR,hr⟩ := localRetraction hf hi
  have hfd : f (src z) = dst z := Prod.ext rfl he.eq_of_nhds
  rw [hfd] at hr
  have hrz : R (dst z) = src z := by rw [← hfd]; exact hR.self_of_nhds
  have hrt : Tendsto R (𝓝 (dst z)) (𝓝 (src z)) :=
    hrz ▸ hr.self_of_nhds.continuousAt.tendsto
  let V := fun p => (R p).2
  let E := fun p => fderiv ℝ B (R p) (1,0)
  refine ⟨B,V,E,?_,?_,?_⟩
  · filter_upwards [hs,hR] with p hp heq
    exact ⟨hp,congrArg Prod.snd heq⟩
  · filter_upwards [hr,hrt.eventually hs] with p hp hb
    refine ⟨hp.snd,?_⟩
    have hdf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ B) (R p) :=
      hb.fderiv_right (by simp)
    exact (hdf.comp p hp).clm_apply contDiffAt_const
  have cs : ContinuousAt src z :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
      (continuous_subtype_val.continuousAt.comp
        ((c.continuousAt hx).comp continuous_snd.continuousAt))
  have good : ∀ᶠ q in 𝓝 z, q.2 ∈ c.source ∧ B (src q) = (dst q).2 ∧
      V (dst q) = (src q).2 ∧
      HasDerivWithinAt (fun t : ℝ => (d (H (projIcc 0 1 zero_le_one t,q.2))).val)
        (E (dst q)) (Icc 0 1) q.1.val := by
    filter_upwards [continuous_snd.continuousAt.eventually (c.open_source.eventually_mem hx),
      he.eventuallyEq_nhds,cs.eventually hs,cs.eventually hR] with q hq heq hb hrq
    have er : R (dst q) = src q := by
      rw [← show f (src q) = dst q from Prod.ext rfl heq.eq_of_nhds]
      exact hrq
    refine ⟨hq,heq.eq_of_nhds,congrArg Prod.snd er,?_⟩
    unfold E
    rw [er]
    apply timeDerivative B (fun t => (d (H (t,q.2))).val) q.1 (c q.2).val
      (hb.differentiableAt (by simp))
    have ht : Continuous (fun t : unitInterval => (t,q.2)) := continuous_id.prodMk continuous_const
    exact heq.comp_tendsto (ht.tendsto q.1)
  obtain ⟨W,hw,hwO,hwz⟩ := mem_nhds_iff.mp good
  obtain ⟨O,hO,rfl⟩ := emb.isInducing.isOpen_iff.mp hwO
  exact ⟨O ∩ Prod.snd ⁻¹' d.source,hO.inter (d.open_source.preimage continuous_snd),
    ⟨hwz,hy⟩,fun _ hp => hp.2,fun _ hp => hw hp.1⟩

end
end JointTopology.DTrackCharts
