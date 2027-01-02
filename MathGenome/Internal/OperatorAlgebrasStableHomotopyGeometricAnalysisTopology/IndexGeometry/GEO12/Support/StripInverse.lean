import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.StripInverse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.StripExtension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace IndexGeometry.GEO12.StripInverse
open MeanFlow
set_option maxHeartbeats 800000

private lemma smooth_inverse_near {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    {g : E → F} {p : E} (hg : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ g q)
    (hi : (fderiv ℝ g p).IsInvertible) :
    ∃ r : F → E, (∀ᶠ y in 𝓝 (g p), ContDiffAt ℝ ∞ r y) ∧
      (∀ᶠ q in 𝓝 p, r (g q) = q) ∧ ∀ᶠ y in 𝓝 (g p), g (r y) = y := by
  have h := hg.self_of_nhds
  obtain ⟨e,he⟩ := hi
  have hd : HasFDerivAt g (e : E →L[ℝ] F) p := by
    rw [he]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  let L := h.toOpenPartialHomeomorph g hd (by simp)
  have ht : g p ∈ L.target := h.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hr : Tendsto L.symm (𝓝 (g p)) (𝓝 p) := by
    have heq : L.symm (g p) = p := h.localInverse_apply_image hd (by simp)
    simpa only [ContinuousAt,heq] using L.continuousAt_symm ht
  refine ⟨L.symm,?_,(h.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse,
    (h.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse⟩
  have hinv : (fderiv ℝ g p).IsInvertible := ⟨e,he⟩
  filter_upwards [hr.eventually hg,L.open_target.mem_nhds ht,hr.eventually
    ((h.continuousAt_fderiv (by simp)).eventually hinv.eventually_nhds)] with y hy hy' hiy
  obtain ⟨A,hA⟩ := hiy
  have ha : HasFDerivAt g (A : E →L[ℝ] F) (L.symm y) := by
    rw [hA]
    exact (hy.differentiableAt (by simp)).hasFDerivAt
  exact L.contDiffAt_symm hy' ha hy

private lemma parameter_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ × E → E} {a : ℝ} {x : E}
    (hg : ∀ᶠ q in 𝓝 (a,x), ContDiffAt ℝ ∞ g q)
    (hi : ∀ᶠ z in 𝓝 x, g (a,z) = z) :
    ∃ r : ℝ × E → E, (∀ᶠ q in 𝓝 (a,x), ContDiffAt ℝ ∞ r q) ∧
      (∀ᶠ q : ℝ × E in 𝓝 (a,x), r (q.1,g q) = q.2) ∧
      ∀ᶠ q : ℝ × E in 𝓝 (a,x), g (q.1,r q) = q.2 := by
  let T : ℝ × E → ℝ × E := fun q => (q.1,g q)
  have ht : ∀ᶠ q in 𝓝 (a,x), ContDiffAt ℝ ∞ T q :=
    hg.mono fun _ h => contDiffAt_fst.prodMk h
  have he : T (a,x) = (a,x) := Prod.ext rfl hi.self_of_nhds
  let D := fderiv ℝ T (a,x)
  have hd : HasFDerivAt T D (a,x) :=
    (ht.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt (fun z : E => (a,z)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const a x (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
  have hd' : HasFDerivAt (T ∘ fun z => (a,z)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    hs.congr_of_eventuallyEq (hi.mono fun z hz => Prod.ext rfl hz)
  have hv := (hd.comp x hs).unique hd'
  have hw := (hasFDerivAt_fst.comp (a,x) hd).unique hasFDerivAt_fst
  have inj : Function.Injective D.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨t,v⟩ h
    change D (t,v) = 0 at h
    have hz := DFunLike.congr_fun hw (t,v)
    change (D (t,v)).1 = t at hz
    rw [h] at hz
    have : t = 0 := hz.symm
    subst t
    have hz' := DFunLike.congr_fun hv v
    change D (0,v) = (0,v) at hz'
    exact hz'.symm.trans h
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩).toContinuousLinearEquiv
  obtain ⟨R,hr,hl,hu⟩ := smooth_inverse_near ht ⟨e,rfl⟩
  rw [he] at hr hu
  refine ⟨fun q => (R q).2, hr.mono fun q h => contDiffAt_snd.comp q h,
    hl.mono fun q h => congrArg Prod.snd h, ?_⟩
  filter_upwards [hu] with q h
  have h1 : (R q).1 = q.1 := by exact (congrArg Prod.fst h : (T (R q)).1 = q.1)
  rw [← h1]
  exact congrArg Prod.snd h

variable {N : Manifold} {a b : ℝ}
private abbrev Reg (H : ℝ × N → N) (p : ℝ × N) :=
  ContMDiffAt (𝓘(ℝ,ℝ).prod N.model) N.model ∞ H p

private lemma chart_inverse (hN : Closed N) (y : N) {H : ℝ × N → N}
    (hs : ∀ᶠ p in 𝓝 (a,y), Reg H p)
    (hi : ∀ᶠ z in 𝓝 y, H (a,z) = z) :
    ∃ R : ℝ × N → N, (∀ᶠ p in 𝓝 (a,y), Reg R p) ∧
      (∀ᶠ p : ℝ × N in 𝓝 (a,y), R (p.1,H p) = p.2) ∧
      ∀ᶠ p : ℝ × N in 𝓝 (a,y), H (p.1,R p) = p.2 := by
  let E := SmoothManifolds.ModelData.Euclidean N.dim
  let c := extChartAt N.model y
  have hy : N.model.IsInteriorPoint y := by
    rw [N.model.isInteriorPoint_iff_not_isBoundaryPoint]
    change y ∉ N.model.boundary N
    simp [hN.2]
  have ht : c.target ∈ 𝓝 (c y) :=
    mem_interior_iff_mem_nhds.mp (N.model.isInteriorPoint_iff.mp hy)
  have hu : c.source ∈ 𝓝 y := extChartAt_source_mem_nhds y
  have hc : ∀ᶠ z in 𝓝 y, ContMDiffAt N.model 𝓘(ℝ,E) ∞ c z :=
    (eventually_eventually_nhds.mpr ((chartAt (SmoothManifolds.ModelData.ModelSpace N.dim N.kind) y).open_source.mem_nhds (mem_chart_source _ y))).mono fun _ hz =>
      (contMDiffOn_extChartAt (I := N.model) (n := ∞) (x := y)).contMDiffAt hz
  have hd : ∀ᶠ z in 𝓝 (c y), ContMDiffAt 𝓘(ℝ,E) N.model ∞ c.symm z :=
    (eventually_eventually_nhds.mpr ht).mono fun _ hz =>
      (contMDiffOn_extChartAt_symm (I := N.model) (n := ∞) y).contMDiffAt hz
  have cl := c.left_inv (mem_of_mem_nhds hu)
  have td : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
    simpa only [ContinuousAt,cl] using hd.self_of_nhds.continuousAt
  let L : ℝ × E → ℝ × N := fun q => (q.1,c.symm q.2)
  let B : ℝ × N → ℝ × E := fun p => (p.1,c p.2)
  have tl : Tendsto L (𝓝 (a,c y)) (𝓝 (a,y)) :=
    continuousAt_fst.prodMk_nhds (td.comp continuousAt_snd)
  have tb : Tendsto B (𝓝 (a,y)) (𝓝 (a,c y)) :=
    continuousAt_fst.prodMk_nhds (hc.self_of_nhds.continuousAt.comp continuousAt_snd)
  have th : Tendsto H (𝓝 (a,y)) (𝓝 y) := by
    simpa only [ContinuousAt,hi.self_of_nhds] using hs.self_of_nhds.continuousAt
  let g := c ∘ H ∘ L
  have hg : ∀ᶠ q in 𝓝 (a,c y), ContDiffAt ℝ ∞ g q := by
    filter_upwards [tl.eventually hs, (th.comp tl).eventually hc,
      (continuous_snd.tendsto (a,c y)).eventually hd] with q h₁ h₂ h₃
    have hl : ContMDiffAt 𝓘(ℝ,ℝ × E) (𝓘(ℝ,ℝ).prod N.model) ∞ L q :=
      contDiffAt_fst.contMDiffAt.prodMk (h₃.comp q contDiffAt_snd.contMDiffAt)
    exact (h₂.comp q (h₁.comp q hl)).contDiffAt
  have gi : ∀ᶠ z in 𝓝 (c y), g (a,z) = z := by
    filter_upwards [td.eventually hi, ht] with z hz hz'
    exact (congrArg c hz).trans (c.right_inv hz')
  obtain ⟨r,hr,hleft,hright⟩ := parameter_inverse hg gi
  have r0 : r (a,c y) = c y := by
    simpa only [gi.self_of_nhds] using hleft.self_of_nhds
  have tr : Tendsto r (𝓝 (a,c y)) (𝓝 (c y)) := by
    simpa only [ContinuousAt,r0] using hr.self_of_nhds.continuousAt
  let R := c.symm ∘ r ∘ B
  have tR : Tendsto R (𝓝 (a,y)) (𝓝 y) := td.comp (tr.comp tb)
  refine ⟨R,?_,?_,?_⟩
  · filter_upwards [tb.eventually hr, (tr.comp tb).eventually hd,
      (continuous_snd.tendsto (a,y)).eventually hc] with p h₁ h₂ h₃
    have hb : ContMDiffAt (𝓘(ℝ,ℝ).prod N.model) 𝓘(ℝ,ℝ × E) ∞ B p :=
      contMDiffAt_fst.prodMk_space (h₃.comp p contMDiffAt_snd)
    exact h₂.comp p (h₁.contMDiffAt.comp p hb)
  · filter_upwards [tb.eventually hleft,(continuous_snd.tendsto (a,y)).eventually
      (eventually_mem_set.mpr hu)] with p hp h
    change r (p.1,c (H (p.1,c.symm (c p.2)))) = c p.2 at hp
    rw [c.left_inv h] at hp
    exact (congrArg c.symm hp).trans (c.left_inv h)
  · have tp : Tendsto (fun p : ℝ × N => (p.1,R p)) (𝓝 (a,y)) (𝓝 (a,y)) :=
      continuousAt_fst.prodMk_nhds tR
    filter_upwards [tb.eventually hright,(th.comp tp).eventually (eventually_mem_set.mpr hu),
      (continuous_snd.tendsto (a,y)).eventually (eventually_mem_set.mpr hu)] with p hp h h'
    exact c.injOn h h' hp

private def LocalData (I : Set ℝ) (a : ℝ) (F : ℝ × N → N) (y : N) : Prop :=
  ∃ H R : ℝ × N → N, H (a,y) = y ∧ (∀ᶠ p in 𝓝 (a,y), Reg H p) ∧
    (∀ᶠ p : ℝ × N in 𝓝 (a,y), p.1 ∈ I → H p = F p) ∧
    (∀ᶠ p in 𝓝 (a,y), Reg R p) ∧
    (∀ᶠ p : ℝ × N in 𝓝 (a,y), R (p.1,H p) = p.2) ∧
    (∀ᶠ p : ℝ × N in 𝓝 (a,y), H (p.1,R p) = p.2)

variable {I : Set ℝ} {F : ℝ × N → N}

private lemma uniform_inj [CompactSpace N] (h : ∀ y, LocalData I a F y) :
    ∀ᶠ t in 𝓝 a, t ∈ I → Function.Injective (fun y => F (t,y)) := by
  let A : ℝ × N × N → ℝ × N := fun p => (p.1,p.2.1)
  let B : ℝ × N × N → ℝ × N := fun p => (p.1,p.2.2)
  have hA : Continuous A := continuous_fst.prodMk continuous_snd.fst
  have hB : Continuous B := continuous_fst.prodMk continuous_snd.snd
  have hp : ∀ᶠ t in 𝓝 a, ∀ p ∈ (univ : Set (N × N)),
      t ∈ I → F (t,p.1) = F (t,p.2) → p.1 = p.2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨y,z⟩ _
    obtain ⟨H,R,hy,hs,he,_,hl,_⟩ := h y
    by_cases e : y = z
    · subst z
      filter_upwards [(hA.tendsto (a,y,y)).eventually (he.and hl),
        (hB.tendsto (a,y,y)).eventually (he.and hl)] with p h₁ h₂
      intro ht eq
      have E : H (A p) = H (B p) := (h₁.1 ht).trans (eq.trans (h₂.1 ht).symm)
      exact h₁.2.symm.trans ((congrArg (fun u => R (p.1,u)) E).trans h₂.2)
    · obtain ⟨K,_,hz,hk,hd,_⟩ := h z
      have hn : (H ∘ A) (a,y,z) ≠ (K ∘ B) (a,y,z) := by
        change H (a,y) ≠ K (a,z)
        rwa [hy,hz]
      have hn' := ((hs.self_of_nhds.continuousAt.comp (f := A) (hA.continuousAt (x := (a,y,z)))).ne_iff_eventually_ne
        (hk.self_of_nhds.continuousAt.comp (f := B) (x := (a,y,z)) hB.continuousAt)).mp hn
      filter_upwards [hn',(hA.tendsto (a,y,z)).eventually he,
        (hB.tendsto (a,y,z)).eventually hd] with p ne h₁ h₂
      intro ht eq
      exact (ne ((h₁ ht).trans (eq.trans (h₂ ht).symm))).elim
  filter_upwards [hp] with t ht
  exact fun hI y z => ht (y,z) trivial hI

private def Branch (I : Set ℝ) (F : ℝ × N → N) (p : ℝ × N) : Prop :=
  ∃ R : ℝ × N → N, Reg R p ∧
    ∀ᶠ q : ℝ × N in 𝓝 p, q.1 ∈ I → F (q.1,R q) = q.2

private lemma uniform_reg [CompactSpace N] (h : ∀ y, LocalData I a F y) :
    ∀ᶠ t in 𝓝 a, ∀ y ∈ (univ : Set N), Branch I F (t,y) ∧
      (t ∈ I → ContMDiffWithinAt (𝓘(ℝ,ℝ).prod N.model) N.model ∞ F (I ×ˢ univ) (t,y)) := by
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro y _
  obtain ⟨H,R,hy,hs,he,hr,hl,hu⟩ := h y
  have h0 : R (a,y) = y := by simpa only [hy] using hl.self_of_nhds
  have tr : Tendsto R (𝓝 (a,y)) (𝓝 y) := by
    simpa only [ContinuousAt,h0] using hr.self_of_nhds.continuousAt
  have tp : Tendsto (fun p : ℝ × N => (p.1,R p)) (𝓝 (a,y)) (𝓝 (a,y)) :=
    continuousAt_fst.prodMk_nhds tr
  have hright : ∀ᶠ q : ℝ × N in 𝓝 (a,y), q.1 ∈ I → F (q.1,R q) = q.2 := by
    filter_upwards [tp.eventually he,hu] with q hq h'
    exact fun ht => (hq ht).symm.trans h'
  filter_upwards [hr,hs,eventually_eventually_nhds.mpr he,
    eventually_eventually_nhds.mpr hright] with p h₁ h₂ h₃ h₄
  refine ⟨⟨R,h₁,h₄⟩, fun ht => h₂.contMDiffWithinAt.congr_of_eventuallyEq ?_
    (h₃.self_of_nhds ht).symm⟩
  exact eventually_nhdsWithin_iff.mpr (h₃.mono fun q hq hI => (hq hI.1).symm)

private lemma assemble [CompactSpace N] (hab : a < b) (h : ∀ y, LocalData (Icc a b) a F y) :
    ∃ c ∈ Ioc a b, ∃ ψ : ℝ → Diffeomorph N.model N.model N N ∞,
      (∀ t ∈ Icc a c, ∀ x : N, F (t,ψ t x) = x) ∧
      ContMDiffOn (𝓘(ℝ,ℝ).prod N.model) N.model ∞
        (fun p : ℝ × N => ψ p.1 p.2) (Icc a c ×ˢ univ) := by
  classical
  obtain ⟨l,u,ha,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((uniform_inj h).and (uniform_reg h))
  obtain ⟨c,hc,hd⟩ := exists_between (lt_min hab ha.2)
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right (hd.trans_le (min_le_left _ _)).le
  have ho : Icc a c ⊆ Ioo l u :=
    fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt (hd.trans_le (min_le_right _ _))⟩
  have bij (t) (ht : t ∈ Icc a c) : Function.Bijective (fun y => F (t,y)) := by
    refine ⟨(hu (ho ht)).1 (hsub ht), fun y => ?_⟩
    obtain ⟨R,_,hr⟩ := ((hu (ho ht)).2 y trivial).1
    exact ⟨R (t,y),hr.self_of_nhds (hsub ht)⟩
  let e : ℝ → N ≃ N := fun t =>
    if ht : t ∈ Icc a c then Equiv.ofBijective _ (bij t ht) else Equiv.refl _
  have he (t) (ht : t ∈ Icc a c) (y) : e t y = F (t,y) := by
    dsimp [e]
    rw [dif_pos ht]
    rfl
  have hf : ContMDiffOn (𝓘(ℝ,ℝ).prod N.model) N.model ∞ F (Icc a c ×ˢ univ) := by
    intro p hp
    exact (((hu (ho hp.1)).2 p.2 trivial).2 (hsub hp.1)).mono (prod_mono hsub Subset.rfl)
  have hi : ContMDiffOn (𝓘(ℝ,ℝ).prod N.model) N.model ∞
      (fun p : ℝ × N => (e p.1).symm p.2) (Icc a c ×ˢ univ) := by
    intro p hp
    obtain ⟨R,hs,hr⟩ := ((hu (ho hp.1)).2 p.2 trivial).1
    have eq : (fun q : ℝ × N => (e q.1).symm q.2) =ᶠ[𝓝[Icc a c ×ˢ univ] p] R := by
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [hr] with q hq hI
      exact (e q.1).injective (((e q.1).apply_symm_apply q.2).trans
        ((he _ hI.1 _).trans (hq (hsub hI.1))).symm)
    exact hs.contMDiffWithinAt.congr_of_eventuallyEq_of_mem eq hp
  have reg (t : ℝ) : ContMDiff N.model N.model ∞ (e t) ∧
      ContMDiff N.model N.model ∞ (e t).symm := by
    by_cases ht : t ∈ Icc a c
    · have hs : ContMDiff N.model (𝓘(ℝ,ℝ).prod N.model) ∞ (fun x : N => (t,x)) :=
        contMDiff_const.prodMk contMDiff_id
      refine ⟨?_, hi.comp_contMDiff hs (fun _ => ⟨ht,trivial⟩)⟩
      rw [show ⇑(e t) = fun x => F (t,x) from funext (he t ht)]
      exact hf.comp_contMDiff hs (fun _ => ⟨ht,trivial⟩)
    · simp only [e,dif_neg ht]
      exact ⟨contMDiff_id,contMDiff_id⟩
  refine ⟨c,⟨hc,(hd.trans_le (min_le_left _ _)).le⟩,
    fun t => ⟨(e t).symm,(reg t).2,(reg t).1⟩,?_,hi⟩
  intro t ht x
  exact (he t ht ((e t).symm x)).symm.trans ((e t).apply_symm_apply x)

theorem inverse_family : Specs.IndexGeometry.GEO12.StripInverse.inverse_familyType := by
  intro M N m a b G π _ hN hab hG hπ e he
  letI := hN.1
  let F : ℝ × N → N := fun p => e.symm (π (G p.1 p.2))
  have h (y : N) : LocalData (Icc a b) a F y := by
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    obtain ⟨K,hK,hKe⟩ := StripExtension.local_extension (z := (a,y)) hN hab
      hG.2.2.2.1 ⟨ha,trivial⟩
    let H := e.symm ∘ π ∘ K
    have hk : ∀ᶠ p : ℝ × N in 𝓝 (a,y), p.1 ∈ Icc a b → K p = G p.1 p.2 :=
      (eventually_nhdsWithin_iff.mp hKe).mono fun _ hq ht => hq ⟨ht,trivial⟩
    have h0 : K (a,y) = G a y := hk.self_of_nhds ha
    have hs : ∀ᶠ p in 𝓝 (a,y), Reg H p := by
      have ht : Tendsto K (𝓝 (a,y)) (𝓝 (G a y)) := by
        rw [← h0]
        exact hK.self_of_nhds.continuousAt
      filter_upwards [hK,ht.eventually (hπ y)] with p hp hq
      exact e.symm.contMDiffAt.comp p (hq.comp p hp)
    have hi : ∀ᶠ z in 𝓝 y, H (a,z) = z := by
      have ht : Continuous (fun z : N => (a,z)) := continuous_const.prodMk continuous_id
      filter_upwards [(ht.tendsto y).eventually hk] with z hz
      change e.symm (π (K (a,z))) = z
      rw [show K (a,z) = G a z from hz ha,he,e.symm_apply_apply]
    obtain ⟨R,hr,hl,hu⟩ := chart_inverse hN y hs hi
    exact ⟨H,R,hi.self_of_nhds,hs,hk.mono (fun p hp ht =>
      congrArg (fun w => e.symm (π w)) (hp ht)),hr,hl,hu⟩
  obtain ⟨c,hc,ψ,hψ,hs⟩ := assemble hab h
  refine ⟨c,hc,fun t => e.symm.trans (ψ t),?_,?_⟩
  · intro t ht x
    exact e.symm.injective (hψ t ht (e.symm x))
  · have ht : ContMDiff (𝓘(ℝ,ℝ).prod M.model) (𝓘(ℝ,ℝ).prod N.model) ∞
        (fun p : ℝ × M => (p.1,e.symm p.2)) :=
      contMDiff_fst.prodMk (e.symm.contMDiff.comp contMDiff_snd)
    exact hs.comp ht.contMDiffOn (fun _ hp => ⟨hp.1,trivial⟩)

end IndexGeometry.GEO12.StripInverse
