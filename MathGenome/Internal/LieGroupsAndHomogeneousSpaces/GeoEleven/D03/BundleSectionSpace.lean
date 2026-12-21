import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.BundleSectionSpace
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.HomogeneousHermitian
import Batteries.Tactic.OpenPrivate

open Set MeasureTheory Topology Function Filter
open scoped Manifold ContDiff

noncomputable section

namespace GeoEleven.D03.BundleSectionSpace

open Specs.GeoEleven.D03.BundleSectionSpace

variable {B W : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {F : B → Type*} [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
  {m : ∀ b, F b → F b → ℂ} {I : Type*}
  (A : Atlas W m I) (ν : Measure B)

/-- Compactness and disjointification give finitely many Borel coordinate pieces. -/
theorem finitePartition [CompactSpace B] : finitePartitionType A := by
  classical
  let U : I → Set B := fun i => (A.chart i).domain
  have hU : (⋃ i, U i) = univ := eq_univ_of_forall fun b =>
    mem_iUnion.mpr (A.cover b)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun i => (A.chart i).domain.isOpen) hU.ge
  let e := (Fintype.equivFin (↥t)).symm
  let u : Fin (Fintype.card ↥t) → Set B := fun i => U (e i)
  have hu : (⋃ i, u i) = univ := by
    refine eq_univ_of_forall fun b => ?_
    obtain ⟨i, hi, hb⟩ := mem_iUnion₂.mp (ht (mem_univ b))
    exact mem_iUnion.mpr ⟨e.symm ⟨i, hi⟩, by simpa [u] using hb⟩
  refine ⟨Fintype.card ↥t, ⟨⟨disjointed u, fun i => e i, disjointed_subset u, ?_,
    disjoint_disjointed _, iUnion_disjointed.trans hu⟩⟩⟩
  intro _ _ i
  rw [disjointed_eq_inter_compl]
  exact (A.chart (e i)).domain.isOpen.measurableSet.inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (A.chart (e j)).domain.isOpen.measurableSet.compl)

omit [MeasurableSpace B] [BorelSpace B] in
private theorem read_on (c : Chart (W := W) m) (s : ∀ b, F b)
    (b : B) (hb : b ∈ c.domain) : c.read s b = c.coord ⟨b, hb⟩ (s b) := by
  unfold Chart.read
  exact dite_eq_left hb

private theorem read_transfer [SecondCountableTopology W] (i j : I)
    {S : Set B} (hS : S ⊆ (A.chart i).domain ∩ (A.chart j).domain)
    (hs : MeasurableSet S) (s : ∀ b, F b)
    (h : AEStronglyMeasurable ((A.chart i).read s) (ν.restrict S)) :
    AEStronglyMeasurable ((A.chart j).read s) (ν.restrict S) := by
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let D := ((A.chart i).domain ∩ (A.chart j).domain : Set B)
  let f : D × W → W := fun p =>
    (A.chart j).coord ⟨p.1, p.1.property.2⟩
      (((A.chart i).coord ⟨p.1, p.1.property.1⟩).symm p.2)
  have hD : MeasurableSet D := ((A.chart i).domain.isOpen.inter
    (A.chart j).domain.isOpen).measurableSet
  have emb : MeasurableEmbedding (fun p : D × W => (p.1.val, p.2)) :=
    (MeasurableEmbedding.subtype_coe hD).prodMap MeasurableEmbedding.id
  obtain ⟨g, hg, he⟩ := emb.exists_measurable_extend
    (show Measurable f from (A.continuous_transition i j).measurable)
    (fun _ => ⟨0⟩)
  have hw : AEMeasurable (fun b => g (b, (A.chart i).read s b)) (ν.restrict S) :=
    hg.comp_aemeasurable (measurable_id.aemeasurable.prodMk h.aemeasurable)
  apply hw.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem hs] with b hb
  have hh := hS hb
  have he' := congrFun he (⟨b, hh⟩, (A.chart i).read s b)
  simpa [f, read_on _ s b hh.1, read_on _ s b hh.2] using he'

variable {ι : Type*} [Fintype ι] (P : Partition A ι)

/-- The finite pieces detect local almost-everywhere strong measurability. -/
theorem chartTest [SecondCountableTopology W] : chartTestType A ν P := by
  intro s
  constructor
  · intro h i
    exact (h (P.index i)).mono_measure (Measure.restrict_mono (P.subset i) le_rfl)
  · intro h j
    have hcover : (⋃ i, P.piece i ∩ (A.chart j).domain : Set B) = (A.chart j).domain := by
      rw [← iUnion_inter, P.cover, univ_inter]
    rw [← hcover]
    apply AEStronglyMeasurable.iUnion
    intro i
    exact read_transfer A ν (P.index i) j
      (inter_subset_inter_left _ (P.subset i))
      ((P.measurable i).inter (A.chart j).domain.isOpen.measurableSet) s
      ((h i).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))

private theorem sum_restrict_pieces :
    (∑ i, ν.restrict (P.piece i)) = ν := by
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion P.disjoint P.measurable,
    P.cover, Measure.restrict_univ]

omit [BorelSpace B] in
private theorem ae_pieces {p : B → Prop} :
    (∀ᵐ b ∂ν, p b) ↔ ∀ i, ∀ᵐ b ∂ν.restrict (P.piece i), p b := by
  have h := ae_restrict_iUnion_iff (μ := ν) (P.piece) p
  rwa [P.cover, Measure.restrict_univ] at h

omit [MeasurableSpace B] [BorelSpace B] in
private theorem fiberNorm_read (c : Chart (W := W) m) (s : ∀ b, F b) {b : B}
    (hb : b ∈ c.domain) : ‖c.read s b‖ = fiberNorm (m := m) s b := by
  have h := c.pairing ⟨b, hb⟩ (s b) (s b)
  rw [read_on _ _ _ hb, fiberNorm, ← h]
  change _ = Real.sqrt (RCLike.re (inner ℂ _ _))
  rw [inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem memLp_pieces [SecondCountableTopology W] (s : ∀ b, F b) :
    SquareIntegrable A ν s ↔
      ∀ i, MemLp ((A.chart (P.index i)).read s) 2 (ν.restrict (P.piece i)) := by
  have hs i : (fun b => ‖(A.chart (P.index i)).read s b‖ ^ 2) =ᵐ[ν.restrict (P.piece i)]
      (fun b => (fiberNorm (m := m) s b) ^ 2) :=
    (ae_restrict_mem (P.measurable i)).mono fun _ hb => by
      exact congrArg (fun q : ℝ => q ^ 2) (fiberNorm_read _ s (P.subset i hb))
  have hint : Integrable (fun b => (fiberNorm (m := m) s b) ^ 2) ν ↔
      ∀ i, Integrable (fun b => (fiberNorm (m := m) s b) ^ 2) (ν.restrict (P.piece i)) := by
    conv_lhs => rw [← sum_restrict_pieces A ν P]
    simp only [integrable_finsetSum_measure, Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨hm, hi⟩ i
    exact (memLp_two_iff_integrable_sq_norm ((chartTest A ν P s).mp hm i)).mpr
      (((hint.mp hi) i).congr (hs i).symm)
  · intro h
    exact ⟨(chartTest A ν P s).mpr fun i => (h i).aestronglyMeasurable,
      hint.mpr fun i => ((memLp_two_iff_integrable_sq_norm (h i).aestronglyMeasurable).mp
        (h i)).congr (hs i)⟩

omit [BorelSpace B] [Fintype ι] in
private theorem rep_iff_memLp (s : ∀ b, F b) :
    (∃ x : L2 A ν P, Represents x s) ↔
      ∀ i, MemLp ((A.chart (P.index i)).read s) 2 (ν.restrict (P.piece i)) := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact (Lp.memLp (x i)).ae_eq (hx i)
  · intro h
    exact ⟨WithLp.toLp 2 (fun i => (h i).toLp _), fun i => (h i).coeFn_toLp⟩

omit [Fintype ι] in
private theorem glue (x : L2 A ν P) : ∃ s, Represents x s := by
  classical
  have hc (b : B) : ∃ i, b ∈ P.piece i := by
    apply mem_iUnion.mp
    rw [P.cover]
    trivial
  let i (b : B) := (hc b).choose
  have hi (b : B) : b ∈ P.piece (i b) := (hc b).choose_spec
  let s (b : B) : F b :=
    ((A.chart (P.index (i b))).coord ⟨b, P.subset _ (hi b)⟩).symm (x (i b) b)
  refine ⟨s, fun j => (ae_restrict_mem (P.measurable j)).mono fun b hb => ?_⟩
  have he : i b = j := by
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint hn) (hi b) hb
  subst j
  rw [read_on _ s b (P.subset (i b) (hi b))]
  exact (LinearEquiv.apply_symm_apply _ _).symm

/-- Restriction and gluing identify the section quotient with a finite Hilbert sum. -/
theorem sectionSpace [SecondCountableTopology W] [CompleteSpace W] :
    sectionSpaceType A ν P := by
  refine ⟨inferInstance, fun s => (memLp_pieces A ν P s).trans
    (rep_iff_memLp A ν P s).symm, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨s, hs⟩ := glue A ν P x
    exact ⟨s, (memLp_pieces A ν P s).mpr ((rep_iff_memLp A ν P s).mp ⟨x, hs⟩), hs⟩
  · intro x y s t hx hy
    have hl (i : ι) : (fun b => inner ℂ (y i b) (x i b)) =ᵐ[ν.restrict (P.piece i)]
        (fun b => m b (s b) (t b)) := by
      filter_upwards [hx i, hy i, ae_restrict_mem (P.measurable i)] with b hb hc hd
      have hh := P.subset i hd
      simpa only [hb, hc, read_on _ s b hh, read_on _ t b hh] using
        (A.chart (P.index i)).pairing ⟨b, hh⟩ (s b) (t b)
    have hInt (i : ι) : Integrable (fun b => m b (s b) (t b)) (ν.restrict (P.piece i)) :=
      (L2.integrable_inner (y i) (x i)).congr (hl i)
    have hpair : inner ℂ y x = ∫ b, m b (s b) (t b) ∂ν := by
      rw [PiLp.inner_apply]
      conv_rhs => rw [← sum_restrict_pieces A ν P]
      rw [integral_finsetSum_measure (fun i _ => hInt i)]
      exact Finset.sum_congr rfl fun i _ => L2.inner_def (y i) (x i) |>.trans (integral_congr_ae (hl i))
    refine ⟨?_, ?_, hpair, ?_⟩
    · constructor
      · rintro rfl
        apply (ae_pieces A ν P).mpr
        intro i
        filter_upwards [hx i, hy i, ae_restrict_mem (P.measurable i)] with b hb hc hd
        have hh := P.subset i hd
        apply ((A.chart (P.index i)).coord ⟨b, hh⟩).injective
        simpa only [read_on _ s b hh, read_on _ t b hh] using hb.symm.trans hc
      · intro h
        apply PiLp.ext
        intro i
        apply Lp.ext
        filter_upwards [hx i, hy i, (ae_pieces A ν P).mp h i] with b hb hc hd
        rw [hb, hc]
        unfold Chart.read
        split
        · exact congrArg _ hd
        · rfl
    · rw [← sum_restrict_pieces A ν P]
      exact integrable_finsetSum_measure.mpr fun i _ => hInt i
    · have hd (i : ι) : (fun b => inner ℂ (x i b) (x i b)) =ᵐ[ν.restrict (P.piece i)]
          (fun b => (((fiberNorm (m := m) s b) ^ 2 : ℝ) : ℂ)) := by
        filter_upwards [hx i, ae_restrict_mem (P.measurable i)] with b hb hc
        rw [hb, inner_self_eq_norm_sq_to_K, fiberNorm_read _ s (P.subset i hc), Complex.ofReal_pow]
        rfl
      have hi (i : ι) : Integrable (fun b => (fiberNorm (m := m) s b) ^ 2)
          (ν.restrict (P.piece i)) :=
        ((memLp_pieces A ν P s).mpr ((rep_iff_memLp A ν P s).mp ⟨x, hx⟩)).2.mono_measure
          Measure.restrict_le_self
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), PiLp.inner_apply, map_sum]
      conv_rhs => rw [← sum_restrict_pieces A ν P]
      rw [integral_finsetSum_measure (fun i _ => hi i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [L2.inner_def, integral_congr_ae (hd i), integral_complex_ofReal]
      exact Complex.ofReal_re _
  · intro x y s t hx hy i
    filter_upwards [Lp.coeFn_add (x i) (y i), hx i, hy i, ae_restrict_mem (P.measurable i)]
      with b hab hb hc hmem
    have hh := P.subset i hmem
    rw [show (x + y) i = x i + y i from rfl, hab]
    simp only [Pi.add_apply, hb, hc, read_on _ s b hh, read_on _ t b hh,
      read_on _ (s + t) b hh, Pi.add_apply, map_add]
  · intro x s hx a i
    filter_upwards [Lp.coeFn_smul a (x i), hx i, ae_restrict_mem (P.measurable i)]
      with b hab hb hmem
    have hh := P.subset i hmem
    rw [show (a • x) i = a • x i from rfl, hab]
    simp only [Pi.smul_apply, hb, read_on _ s b hh, read_on _ (a • s) b hh,
      Pi.smul_apply, map_smul]

open _root_.AN06.Groups
open Specs.GeoEleven.AssociatedBundle Specs.GeoEleven.EquivariantBundles
open Specs.GeoEleven.D03.HomogeneousHermitian

open private mk_eq_iff base_unit smooth_unit from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedBundle
open private unitaryAction_smooth from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.HomogeneousHermitian

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem homogeneousSectionSpace : homogeneousSectionSpaceType := by
  classical
  intro D G W _ _ _ _ _ _ _ _ _ _ _ H hH _ _ _ σ
  let := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  let := unitaryAction σ
  let Q := Total H G W
  intro _ μ hμ
  let ν := μ.map (proj H)
  let : SecondCountableTopology W :=
    (stdOrthonormalBasis ℂ W).repr.toHomeomorph.secondCountableTopology
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, D) ∞
  obtain ⟨_, _, DH, B, CH, CB, hDH, hB, _, hp⟩ :=
    GeoEleven.EquivariantBundles.closedCosetData (E := D) H hH
  let := CH
  let := CB
  let := hDH
  have cover : ∀ b, ∃ i : LocalLift H, b ∈ i.domain := by
    intro b
    obtain ⟨c, hc⟩ := hp.2.2.2.2 b
    exact ⟨⟨c.baseSet, fun z => unitSection c z,
      (smooth_unit c).continuousOn.domRestrict, fun z => base_unit c z.property⟩, hc⟩
  have hσ : Continuous (fun p : H × W => σ p.1 p.2) := by
    let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
    let : ContMDiffSMul 𝓘(ℝ, DH) 𝓘(ℝ, W) ∞ H W := unitaryAction_smooth σ
    exact (ContMDiffSMul.contMDiff_smul (I := 𝓘(ℝ, DH)) (I' := 𝓘(ℝ, W)) (n := ∞)).continuous
  obtain ⟨_, _, _, _, _, hover, _, A, M, _, _, m, _, frames, _⟩ :=
    homogeneousHermitian (E := D) H hH σ
  let β : Q → G ⧸ H := base (proj H) hover
  let : ∀ b, AddCommGroup (Fiber β b) := A
  let : ∀ b, Module ℂ (Fiber β b) := M
  have frameData (i : LocalLift H) (b : i.domain) :
      ∃ L : W ≃ₗ[ℂ] Fiber β b.val,
        (∀ w, (L w).val = mk (H := H) (i.lift b) w) ∧
        ∀ v w, m b.val (L v) (L w) = inner ℂ w v := by
    have h (g : G) (x : G ⧸ H) (he : proj H g = x) :
        ∃ L : W ≃ₗ[ℂ] Fiber β x,
          (∀ w, (L w).val = mk (H := H) g w) ∧
          ∀ v w, m x (L v) (L w) = inner ℂ w v := by
      subst x
      exact frames g
    exact h (i.lift b) b.val (i.over b)
  let frame (i : LocalLift H) (b : i.domain) := (frameData i b).choose
  have frame_mk (i : LocalLift H) (b : i.domain) (w : W) :
      (frame i b w).val = mk (H := H) (i.lift b) w := (frameData i b).choose_spec.1 w
  let c (i : LocalLift H) : Chart (W := W) m :=
    { domain := i.domain
      coord := fun b => (frame i b).symm
      pairing := fun b v w => by
        have h := (frameData i b).choose_spec.2 ((frame i b).symm v) ((frame i b).symm w)
        simpa only [frame, LinearEquiv.apply_symm_apply] using h.symm }
  have continuous_transition (i j : LocalLift H) :
      Continuous (fun p : ((c i).domain ∩ (c j).domain : Set (G ⧸ H)) × W =>
        (c j).coord ⟨p.1, p.1.property.2⟩ (((c i).coord ⟨p.1, p.1.property.1⟩).symm p.2)) := by
    let K := ((c i).domain ∩ (c j).domain : Set (G ⧸ H))
    let gi (b : K) := i.lift ⟨b, b.property.1⟩
    let gj (b : K) := j.lift ⟨b, b.property.2⟩
    let δ (b : K) : H := ⟨(gj b)⁻¹ * gi b, QuotientGroup.eq.mp
      ((j.over ⟨b, b.property.2⟩).trans (i.over ⟨b, b.property.1⟩).symm)⟩
    have hd : Continuous δ :=
      (((j.continuous_lift.comp (continuous_subtype_val.subtype_mk _)).inv).mul
        (i.continuous_lift.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
    have hh := hσ.comp ((hd.comp continuous_fst).prodMk continuous_snd)
    apply hh.congr
    intro p
    change σ (δ p.1) p.2 =
      (frame j ⟨p.1, p.1.property.2⟩).symm
        (frame i ⟨p.1, p.1.property.1⟩ p.2)
    apply (frame j ⟨p.1, p.1.property.2⟩).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [frame_mk, frame_mk]
    exact mk_eq_iff.mpr ⟨δ p.1, mul_inv_cancel_left _ _,
      inv_smul_smul (δ p.1) p.2⟩
  let C : Atlas W m (LocalLift H) := ⟨c, cover, continuous_transition⟩
  refine ⟨hover, A, M, m, C, ?_, ?_, ?_⟩
  · intro i
    exact ⟨rfl, frame_mk i⟩
  · exact (Measure.isProbabilityMeasure_map_iff
      (QuotientGroup.continuous_mk (N := H)).measurable.aemeasurable).mpr hμ
  · obtain ⟨n, ⟨P⟩⟩ := finitePartition C
    exact ⟨n, P, chartTest C ν P, sectionSpace C ν P⟩

end GeoEleven.D03.BundleSectionSpace
