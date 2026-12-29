import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Nonextension
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Hull
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.HoloLimits
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Filter Topology Set Metric
namespace FourVolumes.AN05
variable {n : ℕ} {D : Set (Cn n)}

private def space (D : Set (Cn n)) : Set C(D, ℂ) :=
  {F | ∃ f : Cn n → ℂ, HolomorphicOn f D ∧ ∀ x : D, f x = F x}

private lemma closedSpace (ho : IsOpen D) : IsClosed (space D) := by
  classical
  apply isClosed_of_closure_subset
  intro F hF
  let p := 𝓝[space D] F
  have : p.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hF
  let f (G : C(D, ℂ)) (z : Cn n) := if h : z ∈ D then G ⟨z,h⟩ else 0
  let G (i : C(D, ℂ)) := if i ∈ space D then i else 0
  have ht : Tendsto G p (𝓝 F) := by
    apply (tendsto_id.mono_left (nhdsWithin_le_nhds (s := space D))).congr'
    filter_upwards [self_mem_nhdsWithin] with i hi
    exact (ite_eq_left hi).symm
  refine ⟨f F, (holomorphicLimit (F := fun i => f (G i)) (p := p) ho ?_ ?_).1,
    fun x => dite_eq_left x.property⟩
  · intro i
    have hi : G i ∈ space D := by
      unfold G
      split
      · assumption
      · exact ⟨fun _ => 0, (holomorphicIff ho).mpr (differentiableOn_const _), fun _ => rfl⟩
    obtain ⟨g,hg,he⟩ := hi
    apply (holomorphicIff ho).mpr
    apply (powerDifferentiable hg).congr
    intro z hz
    exact (dite_eq_left hz).trans (he ⟨z,hz⟩).symm
  · intro K hK
    simpa [f] using ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht K hK

private lemma spike (hD : IsHolomorphicallyConvex D) (K : Set D) (hk : IsCompact K)
    (W : Set (Cn n)) (hw : W ⊆ D) (hb : ∃ b ∈ closure W, b ∉ D)
    (ε : ℝ) (he : 0 < ε) (F : C(D, ℂ)) (hf : F ∈ space D) (m : ℕ) :
    ∃ G : C(D, ℂ), G ∈ space D ∧ (∀ x ∈ K, dist (G x) (F x) < ε) ∧
      ∃ x : D, x.val ∈ W ∧ (m : ℝ) < ‖G x‖ := by
  obtain ⟨d,hd⟩ := hD.1.2.nonempty
  let L := insert d (Subtype.val '' K)
  have hl : L ⊆ D := insert_subset hd (image_subset_iff.mpr fun x _ => x.property)
  have hc : IsCompact L := (hk.image continuous_subtype_val).insert d
  have hn : L.Nonempty := ⟨d, mem_insert _ _⟩
  obtain ⟨b,hb,hout⟩ := hb
  obtain ⟨a,ha,ha'⟩ : ∃ a ∈ W, a ∉ holomorphicHull D L := by
    by_contra! h
    exact hout ((hD.2 L hl hn hc).isClosed.closure_subset_iff.mpr h hb).1
  have had := hw ha
  simp only [holomorphicHull, mem_ofPred_eq, had, true_and] at ha'
  push Not at ha'
  obtain ⟨h,hh,hs⟩ := ha'
  obtain ⟨y,hy,hm⟩ := Hull.exists_norm_maximizer hl hn hc hh
  rw [hm] at hs
  have hp := (norm_nonneg _).trans_lt hs
  let A : ℝ := m + ‖F ⟨a,had⟩‖ + 1
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨k,hk'⟩ := exists_pow_lt_of_lt_one (div_pos he hA) ((div_lt_one hp).mpr hs)
  obtain ⟨f,hf',heq⟩ := hf
  let g (z : Cn n) := f z + (A : ℂ) * (h z * (h a)⁻¹)^k
  have hg : DifferentiableOn ℂ g D :=
    (powerDifferentiable hf').add (differentiableOn_const _ |>.mul
      (((powerDifferentiable hh).mul_const _).pow k))
  refine ⟨⟨fun x => g x, hg.continuousOn.domRestrict⟩,
    ⟨g, (holomorphicIff hD.1.1).mpr hg, fun _ => rfl⟩, ?_, ⟨a,had⟩, ha, ?_⟩
  · intro x hx
    have hx' : ‖h x‖ ≤ ‖h y‖ := by
      rw [← hm]
      exact (Hull.subset_hull hl hc (mem_insert_of_mem _ (mem_image_of_mem _ hx))).2 h hh
    change dist (g x) (F x) < ε
    rw [← heq, dist_eq_norm]
    unfold g
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA,
      norm_pow, ← div_eq_mul_inv, norm_div]
    exact (lt_div_iff₀' hA).mp ((pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hx' hp.le) k).trans_lt hk')
  · change (m : ℝ) < ‖g a‖
    unfold g
    rw [← div_eq_mul_inv, div_self (norm_pos_iff.mp hp), one_pow, mul_one]
    have H := norm_le_norm_add_norm_sub (f a + (A : ℂ)) (A : ℂ)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA] at H
    have E : f a = F ⟨a,had⟩ := heq ⟨a,had⟩
    unfold A at *
    rw [E] at H ⊢
    linarith

private lemma simultaneous (hD : IsHolomorphicallyConvex D)
    {ι : Type} [Countable ι] (W : ι → Set (Cn n)) (hw : ∀ i, W i ⊆ D)
    (hb : ∀ i, ∃ b ∈ closure (W i), b ∉ D) :
    ∃ f : Cn n → ℂ, HolomorphicOn f D ∧ ∀ i (m : ℕ), ∃ z ∈ W i, (m : ℝ) < ‖f z‖ := by
  have ho := hD.1.1
  let := ho.locallyCompactSpace
  have : IsClosed (space D) := closedSpace ho
  have : Nonempty (space D) :=
    ⟨⟨0, fun _ => 0, (holomorphicIff ho).mpr (differentiableOn_const _), fun _ => rfl⟩⟩
  let U (i : ι × ℕ) : Set (space D) :=
    {F | ∃ x : D, x.val ∈ W i.1 ∧ (i.2 : ℝ) < ‖F.val x‖}
  have op (i) : IsOpen (U i) := by
    simp only [U, ofPred_exists, ofPred_and]
    apply isOpen_iUnion
    intro x
    exact (isOpen_const).inter (isOpen_lt continuous_const
      ((continuous_eval_const (F := C(D, ℂ)) x).comp continuous_subtype_val).norm)
  have de (i) : Dense (U i) := by
    intro F
    rw [_root_.mem_closure_iff]
    intro V hv hF
    obtain ⟨T,ht,hT⟩ := isOpen_induced_iff.mp hv
    subst V
    have hbasis := nhds_basis_uniformity (x := F.val)
      (Metric.uniformity_basis_dist (α := ℂ)).compactConvergenceUniformity
    obtain ⟨⟨K,ε⟩,⟨hk,he⟩,hs⟩ := hbasis.mem_iff.mp (ht.mem_nhds hF)
    obtain ⟨G,hG,hd,hx⟩ := spike hD K hk _ (hw i.1) (hb i.1) ε he F F.property i.2
    exact ⟨⟨G,hG⟩, hs hd, hx⟩
  obtain ⟨F,hF⟩ := (dense_iInter_of_isOpen op de).nonempty
  obtain ⟨f,hf,he⟩ := F.property
  refine ⟨f,hf,fun i m => ?_⟩
  obtain ⟨x,hx,hl⟩ := mem_iInter.mp hF (i,m)
  exact ⟨x,hx,(he x).symm ▸ hl⟩

private lemma touches {B : Set (Cn n)} (ho : IsOpen D) (hB : IsOpen B)
    (hc : IsPreconnected B) (hb : ∃ b ∈ B, b ∉ D) {z : Cn n} (hz : z ∈ B ∩ D) :
    ∃ b ∈ B, b ∈ closure (connectedComponentIn (B ∩ D) z) ∧ b ∉ D := by
  let W := connectedComponentIn (B ∩ D) z
  have ow : IsOpen W := (hB.inter ho).connectedComponentIn
  have h : ∃ b ∈ B, b ∈ closure W ∧ b ∉ W := by
    by_contra! hn
    obtain ⟨a,ha,had⟩ := hb
    have hw : a ∉ W := fun h => had (connectedComponentIn_subset _ _ h).2
    obtain ⟨x,_,hx,hx'⟩ := hc W (closure W)ᶜ ow isClosed_closure.isOpen_compl
      (fun b h => or_iff_not_imp_right.mpr fun hh => hn b h (not_not.mp hh))
      ⟨z,hz.1,mem_connectedComponentIn hz⟩ ⟨a,ha,fun h => hw (hn a ha h)⟩
    exact hx' (subset_closure hx)
  obtain ⟨b,hb,hc',hn⟩ := h
  refine ⟨b,hb,hc',fun hd => hn ?_⟩
  obtain ⟨x,hx,hx'⟩ := _root_.mem_closure_iff.mp hc' _
    (hB.inter ho).connectedComponentIn (mem_connectedComponentIn ⟨hb,hd⟩)
  unfold W at *
  rw [connectedComponentIn_eq hx', ← connectedComponentIn_eq hx]
  exact mem_connectedComponentIn ⟨hb,hd⟩

private lemma ballFacts (a : Cn n) (r : ℝ) :
    IsOpen (euclideanBall a r) ∧ IsPreconnected (euclideanBall a r) := by
  let e := (WithLp.linearEquiv 2 ℝ (Cn n)).symm.toLinearMap
  have eq : euclideanBall a r = e ⁻¹' ball (e a) r := by
    ext z
    change euclideanLength (z - a) < r ↔ dist (e z) (e a) < r
    rw [dist_eq_norm, ← map_sub, EuclideanSpace.norm_eq]
    rfl
  rw [eq]
  exact ⟨isOpen_ball.preimage (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)),
    ((convex_ball (e a) r).linear_preimage e).isPreconnected⟩

open TopologicalSpace

private lemma escapes {f : Cn n → ℂ} {B : Set (Cn n)} (hB : IsOpen B)
    (hf : HolomorphicOn f B) {u : ℕ → Cn n} {b : Cn n}
    (hu : Tendsto u atTop (𝓝 b)) (ht : Tendsto (fun i => ‖f (u i)‖) atTop atTop) :
    b ∉ B := by
  intro hb
  exact not_tendsto_nhds_of_tendsto_atTop ht _ (((Hull.continuousOn_of_holomorphicOn hf
    ).continuousAt (hB.mem_nhds hb)).norm.tendsto.comp hu)

-- Index components by a basis element and a dense point inside the component.
private def piece (D : Set (Cn n)) (i : countableBasis (Cn n) × ℕ) :=
  connectedComponentIn (i.1.val ∩ D) (denseSeq (Cn n) i.2)

private lemma refinePiece (ho : IsOpen D) {B : Set (Cn n)} (hB : IsOpen B)
    (hc : IsPreconnected B) (hb : ∃ b ∈ B, b ∉ D) {z : Cn n} (hz : z ∈ B ∩ D) :
    ∃ i, (∃ b ∈ closure (piece D i), b ∉ D) ∧
      piece D i ⊆ connectedComponentIn (B ∩ D) z ∧
      ∃ K, IsCompact K ∧ K ⊆ B ∧ piece D i ⊆ K := by
  obtain ⟨b,hb',hcl,hout⟩ := touches ho hB hc hb hz
  obtain ⟨K,hk,hbk,hkb⟩ := exists_compact_subset hB hb'
  obtain ⟨V,hv,hbv,hvk⟩ := (isBasis_countableBasis (Cn n)).exists_subset_of_mem_open
    hbk isOpen_interior
  have ov := isOpen_of_mem_countableBasis hv
  let O := connectedComponentIn V b
  have oo : IsOpen O := ov.connectedComponentIn
  have bo : b ∈ O := mem_connectedComponentIn hbv
  obtain ⟨x,hxo,hx⟩ := _root_.mem_closure_iff.mp hcl O oo bo
  have xd := (connectedComponentIn_subset _ _ hx).2
  have xov : O ⊆ V := connectedComponentIn_subset _ _
  have xv : x ∈ V ∩ D := ⟨xov hxo,xd⟩
  obtain ⟨c,_,hc',hcd⟩ := touches ho oo isPreconnected_connectedComponentIn
    ⟨b,bo,hout⟩ (show x ∈ O ∩ D from ⟨hxo,xd⟩)
  obtain ⟨j,hj⟩ := (denseRange_denseSeq (Cn n)).exists_mem_open
    (ov.inter ho).connectedComponentIn ⟨x,mem_connectedComponentIn xv⟩
  refine ⟨(⟨V,hv⟩,j), ?_⟩
  change denseSeq (Cn n) j ∈ connectedComponentIn (V ∩ D) x at hj
  simp only [piece, ← connectedComponentIn_eq hj]
  have vk : V ⊆ K := hvk.trans interior_subset
  refine ⟨⟨c,closure_mono (connectedComponentIn_mono x
    (inter_subset_inter xov Subset.rfl)) hc',hcd⟩, ?_,
    K,hk,hkb,(connectedComponentIn_subset _ _).trans (inter_subset_left.trans vk)⟩
  rw [connectedComponentIn_eq hx]
  exact connectedComponentIn_mono x (inter_subset_inter (vk.trans hkb) Subset.rfl)

theorem nonextension :
  ∀ {n : ℕ} {D : Set (Cn n)}, IsHolomorphicallyConvex D → (frontier D).Nonempty →
    ∃ f : Cn n → ℂ, HolomorphicOn f D ∧
      ∀ (a : Cn n) (r : ℝ), 0 < r → (euclideanBall a r ∩ frontier D).Nonempty →
        ∀ z ∈ euclideanBall a r ∩ D,
          (∃ b ∈ euclideanBall a r ∩ frontier D, ∃ u : ℕ → Cn n,
            (∀ i, u i ∈ connectedComponentIn (euclideanBall a r ∩ D) z) ∧
            Tendsto u atTop (𝓝 b) ∧ Tendsto (fun i => ‖f (u i)‖) atTop atTop) ∧
          ∀ g : Cn n → ℂ, HolomorphicOn g (euclideanBall a r) →
            ¬ Set.EqOn f g (connectedComponentIn (euclideanBall a r ∩ D) z) := by
  intro n D hD _
  let I := {i // ∃ b ∈ closure (piece D i), b ∉ D}
  have sub (i : I) : piece D i.val ⊆ D :=
    (connectedComponentIn_subset _ _).trans inter_subset_right
  obtain ⟨f,hf,hun⟩ := simultaneous hD (fun i : I => piece D i.val) sub (fun i => i.property)
  refine ⟨f,hf,?_⟩
  rintro a r _ ⟨p,hp,hpd⟩ z hz
  obtain ⟨op,pc⟩ := ballFacts a r
  rw [hD.1.1.frontier_eq] at hpd
  obtain ⟨i,hi,hs,K,hk,hkb,hiK⟩ := refinePiece hD.1.1 op pc ⟨p,hp,hpd.2⟩ hz
  choose u hu hl using hun ⟨i,hi⟩
  obtain ⟨b,hb,φ,hφ,ht⟩ := hk.tendsto_subseq (fun j => hiK (hu j))
  have ht' : Tendsto (fun j => ‖f ((u ∘ φ) j)‖) atTop atTop :=
    (tendsto_atTop_mono (fun j => (hl j).le) tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  have hm (j) := hs (hu (φ j))
  have hfr : b ∈ frontier D := by
    rw [hD.1.1.frontier_eq]
    exact ⟨mem_closure_of_tendsto ht (Eventually.of_forall fun j => sub ⟨i,hi⟩ (hu (φ j))),
      escapes hD.1.1 hf ht ht'⟩
  refine ⟨⟨b,⟨hkb hb,hfr⟩,u ∘ φ,hm,ht,ht'⟩, fun g hg he => ?_⟩
  apply escapes op hg ht _ (hkb hb)
  exact ht'.congr' (Eventually.of_forall fun j => congrArg norm (he (hm j)))

theorem convexImpliesDomainOfHolomorphy (hD : IsHolomorphicallyConvex D) :
    IsDomainOfHolomorphy D := by
  refine ⟨hD.1,?_⟩
  by_cases h : (frontier D).Nonempty
  · obtain ⟨f,hf,H⟩ := nonextension hD h
    exact ⟨f,hf,fun a r hr hb z hz => (H a r hr hb z hz).2⟩
  · exact ⟨fun _ => 0,(holomorphicIff hD.1.1).mpr (differentiableOn_const _),
      fun _ _ _ hb => (h (hb.mono inter_subset_right)).elim⟩

end FourVolumes.AN05
