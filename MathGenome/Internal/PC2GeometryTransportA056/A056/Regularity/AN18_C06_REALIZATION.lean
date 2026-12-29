import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_REALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatChartEmbedding
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatInjectivity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_FLAT_PROPERTIES
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TangentialPush
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatChartEmbedding
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatInjectivity
noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology
namespace A056.Flat
open TangentialPush DyadicChartApprox
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {N d : ℕ} {m : ℤ}

private lemma enclosing {S : Set (E N)} (hs : IsCompact S) :
    ∃ a r, 0 < r ∧ S ⊆ interior (cube a r) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hs.isBounded
  let b := |R| + 1
  let a : E N := WithLp.toLp 2 fun _ => -b
  refine ⟨a,2*b,by unfold b; positivity,?_⟩
  let U : Set (E N) := {x | ∀ i, x i ∈ Ioo (-b) b}
  have hu : IsOpen U := by
    simp only [U,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have hub : U ⊆ cube a (2*b) := by
    intro x hx i
    have hi := hx i
    change -b ≤ x i ∧ x i ≤ -b + 2*b
    constructor <;> linarith [hi.1,hi.2]
  refine Subset.trans ?_ (interior_maximal hub hu)
  · intro x hx i
    have h := (PiLp.norm_apply_le x i).trans (hR x hx)
    rw [Real.norm_eq_abs,abs_le] at h
    unfold b
    constructor <;> linarith [le_abs_self R]

private lemma zero_mass : currentMass (0 : AmbientCurrent N m) = 0 := by
  simp [currentMass,currentMassOn]

private lemma point_chain {T : AmbientCurrent N 0} (hc : IsCompact (currentSupport T))
    (hf : currentMass T < ∞) (hp : IsPointSum true T)
    {K : Set (E N)} (hs : currentSupport T ⊆ K) :
    ∃ A ∈ inSet K 0, toCurrent N 0 A = T ∧ mass A = currentMass T := by
  classical
  obtain ⟨_,w,_,hw,hi,ha⟩ := hp
  simp only [ite_true] at hi
  choose z hz using hi.1
  have hn : CompactNormal T := ⟨hc,hf,by
    rw [currentBoundary_degreeZero,zero_mass]
    exact ENNReal.zero_lt_top⟩
  have hsub := (point_mass hn hw hi.1 (fun S h => hi.2 S h (subset_univ _)) ha).2
  have fin := hi.2 _ hc (subset_univ _)
  let s := fin.toFinset
  have he : T = ∑ x ∈ s, z x • pointCurrent x := by
    apply ContinuousLinearMap.ext
    intro α
    rw [← (ha α).tsum_eq,tsum_eq_sum (s := s),sum_apply]
    · apply Finset.sum_congr rfl
      intro x _
      simp only [hz,smul_apply,pointCurrent_apply x α,zsmul_eq_mul]
      exact congrArg (fun v : Fin 0 → E N => (z x : ℝ) * α x v)
        (Subsingleton.elim (fun _ => 0) Fin.elim0)
    · intro x hx
      have : w x = 0 := by
        by_contra h
        exact hx (fin.mem_toFinset.mpr ⟨hsub h,h⟩)
      rw [this,zero_mul]
  have hmem (J : Set (E N)) (hj : currentSupport T ⊆ J) : T ∈ polyhedralIn J 0 := by
    rw [he]
    apply AddSubgroup.sum_mem
    intro x hx
    apply AddSubgroup.zsmul_mem
    exact AddSubgroup.subset_closure (show pointCurrent x ∈ polyhedralGenerators J 0 from
      ⟨x,hj (fin.mem_toFinset.mp hx).1,Or.inl rfl⟩)
  let P : PolyhedralChain N 0 := ⟨T,hmem univ (subset_univ _)⟩
  exact ⟨embed P,AddSubgroup.le_topologicalClosure _
    (AddSubgroup.subset_closure ⟨P,hmem K hs,rfl⟩),toCurrent_embed P,mass_embed P⟩


private lemma sum_chains {K : Set (E N)} {T : AmbientCurrent N m} (ht : currentMass T < ∞)
    (c : ℕ → ℝ≥0∞) (hc : ∑' i, c i ≤ currentMass T)
    (A : ℕ → Chain N m) (ha : ∀ i, A i ∈ inSet K m)
    (hm : ∀ i, mass (A i) ≤ c i)
    (he : ∀ α : AmbientTest N m, HasSum (fun i => toCurrent N m (A i) α) (T α)) :
    ∃ B ∈ inSet K m, toCurrent N m B = T ∧ mass B = currentMass T := by
  have hs : Summable A := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    simpa only [norm,ofReal_norm] using ((ENNReal.tsum_le_tsum (g := c) (fun i =>
      (norm_le_mass (A i)).trans (hm i))).trans_lt (hc.trans_lt ht)).ne
  let B := ∑' i, A i
  have hl : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, A i) atTop (𝓝 B) := hs.hasSum
  have heq : toCurrent N m B = T := by
    apply ContinuousLinearMap.ext
    intro α
    exact (hs.hasSum.map (pairing α) (pairing_continuous α)).unique (he α)
  have hcl : IsClosed (inSet K m : Set (Chain N m)) := AddSubgroup.isClosed_topologicalClosure _
  refine ⟨B,hcl.mem_of_tendsto hl (Eventually.of_forall fun s =>
    (inSet K m).sum_mem fun i _ => ha i),heq,le_antisymm ?_ ?_⟩
  · have hclosed := lowerSemicontinuous_iff_isClosed_preimage.mp
      (mass_lsc (N := N) (m := m)) (currentMass T)
    apply hclosed.mem_of_tendsto hl
    apply Eventually.of_forall
    intro s
    change mass (∑ i ∈ s, A i) ≤ currentMass T
    refine le_trans ?_ ((ENNReal.sum_le_tsum s (f := c)).trans hc)
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      exact (mass_embed (0 : PolyhedralChain N m)).le.trans zero_mass.le
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (mass_add _ _).trans (add_le_add (hm i) ih)
  · rw [← heq]
    exact currentMass_le_mass B

-- Clamping is locally the identity on the chart image since the support
-- lies in the interior. Thus the Jacobian and pullback both agree there.
private lemma chart_chain (emb : FlatChartEmbedding.Spec.embedding) (hd : 1 ≤ d)
    (p : Piece d N) {K : Set (E N)} (hk : IsChainBox K)
    (hs : MapsTo p.parametrization p.domain (interior K)) :
    ∃ A ∈ inSet K d, mass A ≤ p.cost ∧ ∀ α : AmbientTest N d,
      toCurrent N d A α = ∫ x in p.domain, p.weight x * pull α p.parametrization x := by
  classical
  obtain ⟨_,hemb⟩ := emb
  obtain ⟨_,_,hb⟩ := boxes
  obtain ⟨a,b,_,_,hl,_,hr,he,_⟩ := hb hk
  obtain ⟨L,hL⟩ := p.lip
  let F := boxClamp a b ∘ p.parametrization
  have hF (x) (hx : x ∈ p.domain) : F =ᶠ[𝓝 x] p.parametrization := by
    filter_upwards [hL.continuous.continuousAt (mem_interior_iff_mem_nhds.mp (hs hx))]
      with y hy using he hy
  obtain ⟨o,r,hr',ho⟩ := enclosing p.compact
  have sub := ho.trans interior_subset
  let z := fun x => if h : ∃ n : ℤ, p.weight x = n then h.choose else 0
  let u := p.domain.indicator z
  have hu : (fun x => (u x : ℝ)) =ᵐ[volume] p.domain.indicator p.weight := by
    filter_upwards [(ae_restrict_iff' p.compact.measurableSet).mp p.integer] with x hx
    by_cases h : x ∈ p.domain
    · simp only [u,indicator_of_mem h,z,dite_eq_left (hx h)]
      exact (hx h).choose_spec.symm
    · simp [u,h]
  have hi : IntegrableOn (fun x => (u x : ℝ)) (cube o r) :=
    ((integrable_indicator_iff p.compact.measurableSet).mpr p.integrable).integrableOn.congr_fun_ae
      (ae_restrict_of_ae hu.symm)
  obtain ⟨_,_,_,A,_,_,_,_,ha,hm,ht⟩ := hemb hd o r hr' K hk _ F
    (hl.comp hL).lipschitzOnWith (fun x _ => hr ⟨p.parametrization x,rfl⟩) u hi
  refine ⟨A,ha,hm.trans ?_,?_⟩
  · have eq : (fun x => ENNReal.ofReal |(u x : ℝ)| * columnJacobianAtENNReal F x)
        =ᵐ[volume] p.domain.indicator
          (fun x => ENNReal.ofReal |p.weight x| * columnJacobianAtENNReal p.parametrization x) := by
      filter_upwards [hu] with x hx
      rw [hx]
      by_cases h : x ∈ p.domain
      · simp only [indicator_of_mem h,columnJacobianAtENNReal,columnJacobianAt,
          (hF x h).fderiv_eq,(hF x h).differentiableAt_iff]
      · simp [h]
    rw [lintegral_congr_ae (ae_restrict_of_ae eq),lintegral_indicator p.compact.measurableSet,
      Measure.restrict_restrict_of_subset sub]
    exact le_rfl
  · intro α
    have eq : (fun x => (u x : ℝ) * pull α F x) =ᵐ[volume]
        p.domain.indicator (fun x => p.weight x * pull α p.parametrization x) := by
      filter_upwards [hu] with x hx
      rw [hx]
      by_cases h : x ∈ p.domain
      · simp only [indicator_of_mem h,pull,(hF x h).eq_of_nhds,(hF x h).fderiv_eq]
      · simp [h]
    exact ((ht α).2 (pairing α) (pairing_continuous α) (pairing_embed α)).trans (by
      rw [integral_congr_ae (ae_restrict_of_ae eq),integral_indicator p.compact.measurableSet,
        Measure.restrict_restrict_of_subset sub])

section Positive
variable {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N d}

-- Finiteness and concentration follow from the current's own mass measure.
-- In particular no bound on the distributional boundary is needed.
private lemma finite_carrier (h : OrientedCarrier true ⊤ d M θ ξ)
    (hc : IsCompact (currentSupport (orientedCurrent ⊤ d M θ ξ)))
    (hf : currentMass (orientedCurrent ⊤ d M θ ξ) < ∞) :
    IsFiniteMeasure ((H d).restrict M) ∧ IntegrableOn θ M (H d) ∧
    (∀ᵐ y ∂(H d).restrict M, y ∈ currentSupport (orientedCurrent ⊤ d M θ ξ)) ∧
    (∫⁻ y in M, ENNReal.ofReal |θ y| ∂H d) =
      currentMass (orientedCurrent ⊤ d M θ ξ) := by
  let T := orientedCurrent ⊤ d M θ ξ
  obtain ⟨hl,he⟩ := OrientedSuperposition.mass h
  change (currentMeasure T hl).map Subtype.val = orientedMassMeasure d M θ at he
  have hm : orientedMassMeasure d M θ univ = currentMass T := by
    rw [← he,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      currentMass,(CurrentMeasure.representation T hl).2.2]
    rfl
  have hle : (H d).restrict M ≤ orientedMassMeasure d M θ := by
    rw [orientedMassMeasure]
    conv_lhs => rw [← withDensity_one (μ := (H d).restrict M)]
    apply withDensity_mono
    filter_upwards [h.2.2.2.2.2.2.2.1 rfl] with x hx
    obtain ⟨n,hn,eq⟩ := hx
    change 1 ≤ ENNReal.ofReal |θ x|
    rw [eq,abs_of_nonneg (Nat.cast_nonneg _),← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hn)
  have ha : ∀ᵐ y ∂(H d).restrict M, y ∈ currentSupport T := by
    apply ae_mono hle
    change ∀ᵐ y ∂orientedMassMeasure d M θ, y ∈ currentSupport T
    rw [← he,ae_map_iff (p := fun y => y ∈ currentSupport T) measurable_subtype_coe.aemeasurable hc.measurableSet]
    rw [CurrentMeasure.support T hl]
    filter_upwards [Measure.support_mem_ae (μ := currentMeasure T hl)] with x hx using mem_image_of_mem _ hx
  refine ⟨⟨(hle univ).trans_lt (hm.trans_lt hf)⟩,?_,ha,?_⟩
  · have hi := h.2.2.2.2.2.1.integrableOn_compact_subset (subset_univ _) hc
    change IntegrableOn θ (currentSupport T) ((H d).restrict M) at hi
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem ha] at hi
    exact hi
  · simpa only [orientedMassMeasure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using hm

open private A056.Chart.param from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ChartBlowup

-- Subdivide a supported chart into signed integer levels of its oriented blade.
private lemma signed_patches (h : OrientedCarrier true ⊤ d M θ ξ)
    [IsFiniteMeasure ((H d).restrict M)] (hi : IntegrableOn θ M (H d))
    {K : Set (E d)} {g : E d → E N} {L B : ℝ≥0}
    (hk : IsCompact K) (hl : LipschitzWith L g)
    (hg : ∀ x ∈ K, DifferentiableAt ℝ g x ∧ Injective (fderiv ℝ g x))
    (hb : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ B * dist (g x) (g y))
    (hs : MapsTo g K (currentSupport (orientedCurrent ⊤ d M θ ξ))) :
    ∃ c : ℤ → Patch d N, (∀ z, (c z).Valid M θ ξ) ∧
      ∀ᵐ y ∂(H d).restrict M, y ∈ g '' K → ∃ z, y ∈ (c z).image := by
  have hd : 1 ≤ d := by exact_mod_cast h.1
  have hn : d ≤ N := by exact_mod_cast h.2.1
  have hm : NullMeasurableSet M (H d) := h.2.2.2.1
  obtain ⟨hinv,hlip⟩ := ChartDifferential.invLip hb
  obtain ⟨r,hr,he,_⟩ := LipschitzExtension.extendVector hlip
  have inv : LeftInvOn r g K := fun _ hx => (he (mem_image_of_mem _ hx)).trans (hinv hx)
  let V := fun y => blade (fderiv ℝ g (r y))
  have hv : AEStronglyMeasurable V ((H d).restrict M) :=
    blade_cont.comp_aestronglyMeasurable
      ((measurable_fderiv ℝ g).comp hr.continuous.measurable).aestronglyMeasurable
  let S := fun z => (layer (θ := θ) ξ V z ∩ M) ∩ (g '' K)
  let A := fun z => g ⁻¹' S z ∩ K
  have im (z) : g '' A z = S z :=
    (image_preimage_inter g K _).trans (inter_eq_self_of_subset_left inter_subset_right)
  have meas (z) : NullMeasurableSet (S z) (H d) :=
    ((nullMeasurableSet_restrict hm).mp
      (layer_nm hi.aestronglyMeasurable h.2.2.2.2.2.2.1 hv z)).inter
        (hk.image hl.continuous).measurableSet.nullMeasurableSet
  let c (z : ℤ) : Patch d N := ⟨K,hk,g,⟨L,hl⟩,⟨B,hb⟩,hg,A z,inter_subset_right,
    (A056.Chart.param hk hl hb (show A z ⊆ K from inter_subset_right)
      (by rw [im]; exact meas z)).2,z⟩
  have eq (z) : (c z).image = S z := im z
  refine ⟨c,?_,?_⟩
  · intro z
    refine ⟨hs,fun _ hy => ((eq z).subset hy).1.2,by rw [eq]; exact meas z,
      fun _ hy => ((eq z).subset hy).1.1.1,?_⟩
    intro x hx
    change x ∈ A z at hx
    have hy : g x ∈ S z := hx.1
    have rel : ‖V (g x)‖ • (θ (g x) • ξ (g x)) = (z : ℝ) • V (g x) := hy.1.1.2
    dsimp only [V] at rel
    rw [inv hx.2,blade_norm _ (hg _ hx.2).2] at rel
    change columnJacobianAt g x • _ = (z : ℝ) • blade (fderiv ℝ g x)
    rwa [columnJacobianAt,ite_eq_left (hg _ hx.2).1]
  · obtain ⟨P,_,hp,_⟩ := flatBlowup hd hn hm h.2.2.2.2.1 inferInstance
    have plane := ChartDifferential.range_chart hd hn hm (T := P)
      (hp.mono fun _ hy => hy.1) hk hl hg hb inv
    obtain ⟨Q,hq,ho⟩ := h.2.2.2.2.2.2.2.2
    simp only [ite_true] at hq
    filter_upwards [plane,hp,hq,ho,h.2.2.2.2.2.2.2.1 rfl,ae_restrict_mem₀ hm]
      with y hy hpy hqy hoy hty hmy
    rintro ⟨x,hx,rfl⟩
    have e := (hy (mem_image_of_mem _ hx)).symm
    rw [inv hx,← hpy.2.2.2.2 _ hqy] at e
    have sign := signed_frame hd _ (hg x hx).2 e hoy
    obtain ⟨z,hz⟩ := layer_exists (B := V) (ξ := ξ) hty (by
      dsimp only [V]
      rw [inv hx,blade_norm _ (hg _ hx).2]
      exact sign)
    exact ⟨z,(eq z).symm.subset ⟨⟨hz,hmy⟩,mem_image_of_mem _ hx⟩⟩

private lemma partition (h : OrientedCarrier true ⊤ d M θ ξ)
    [IsFiniteMeasure ((H d).restrict M)] (hi : IntegrableOn θ M (H d))
    (hc : IsCompact (currentSupport (orientedCurrent ⊤ d M θ ξ)))
    (hs : ∀ᵐ y ∂(H d).restrict M, y ∈ currentSupport (orientedCurrent ⊤ d M θ ξ)) :
    ∃ p : ℕ → Patch d N, (∀ i, (p i).Valid M θ ξ) ∧
      Pairwise (Disjoint on fun i => (p i).image) ∧ (⋃ i, (p i).image) =ᵐ[H d] M := by
  classical
  have hd : 1 ≤ d := by exact_mod_cast h.1
  have hn : d ≤ N := by exact_mod_cast h.2.1
  obtain ⟨C,hcount,hnull,hatlas⟩ :=
    RectifiableStructure.parametrizations hd hn (S := M) h.2.2.2.2.1 1 one_pos
  let S := currentSupport (orientedCurrent ⊤ d M θ ξ)
  have cover (s : C) : ∃ c : ℤ → Patch d N, (∀ z, (c z).Valid M θ ξ) ∧
      ∀ᵐ y ∂(H d).restrict M, y ∈ s.val → ∃ z, y ∈ (c z).image := by
    obtain ⟨K,g,L,B,hk,hl,eq,hg,hb,_⟩ := hatlas _ s.property
    let D := K ∩ g ⁻¹' S
    have hD : IsCompact D := hk.inter_right (hc.isClosed.preimage hl.continuous)
    obtain ⟨c,hv,ha⟩ := signed_patches h hi hD hl (fun x hx => hg x hx.1)
      (B := B) (fun x hx y hy => hb x hx.1 y hy.1) (fun _ hx => hx.2)
    refine ⟨c,hv,?_⟩
    rw [eq]
    filter_upwards [ha,hs] with y hy hyS
    rintro ⟨x,hx,rfl⟩
    exact hy ⟨x,⟨hx,hyS⟩,rfl⟩
  choose c hv ha using cover
  have : Countable C := hcount
  obtain ⟨e,hinj⟩ := Countable.exists_injective_nat (C × ℤ)
  let a := fun t : C × ℤ => c t.1 t.2
  let q := Function.extend e a (fun _ => blank d N)
  have valid (i) : (q i).Valid M θ ξ := by
    by_cases hi' : i ∈ range e
    · obtain ⟨t,rfl⟩ := hi'
      rw [show q (e t) = a t from hinj.extend_apply _ _ _]
      exact hv _ _
    · rw [show q i = blank d N from Function.extend_apply' _ _ _ hi']
      constructor <;> simp [blank,Patch.image,MapsTo]
  let U := fun i => (q i).image
  have eqU : (⋃ i, U i) =ᵐ[H d] M := by
    have hall : ∀ᵐ y ∂(H d).restrict M, y ∈ ⋃ i, U i := by
      have hcov : ∀ᵐ y ∂(H d).restrict M, y ∈ ⋃₀ C := by
        rw [ae_iff,Measure.restrict_apply₀' (show NullMeasurableSet M (H d) from h.2.2.2.1)]
        apply measure_mono_null _ hnull
        exact fun _ hx => ⟨hx.2,hx.1⟩
      filter_upwards [hcov,ae_all_iff.mpr ha] with y hy hy'
      obtain ⟨s,hsc,hys⟩ := hy
      obtain ⟨z,hz⟩ := hy' ⟨s,hsc⟩ hys
      let t : C × ℤ := (⟨s,hsc⟩,z)
      apply mem_iUnion.mpr
      refine ⟨e t,?_⟩
      unfold U
      rw [show q (e t) = a t from hinj.extend_apply _ _ _]
      exact hz
    filter_upwards [(ae_restrict_iff'₀ h.2.2.2.1).mp hall] with y hy
    exact propext ⟨fun hmem => iUnion_subset (fun i => (valid i).subset) hmem,hy⟩
  have hnU : ∀ i, NullMeasurableSet (U i) (H d) := fun i => (valid i).nullMeas
  choose p hp he using fun i => Patch.trim (valid i) (disjointed_subset U i)
    (NullMeasurableSet.disjointed hnU i)
  refine ⟨p,hp,?_,?_⟩
  · simp_rw [he]
    exact disjoint_disjointed _
  · simp_rw [he,iUnion_disjointed]
    exact eqU

private lemma positive_chain (emb : FlatChartEmbedding.Spec.embedding)
    (h : OrientedCarrier true ⊤ d M θ ξ)
    (hc : IsCompact (currentSupport (orientedCurrent ⊤ d M θ ξ)))
    (hf : currentMass (orientedCurrent ⊤ d M θ ξ) < ∞)
    {K : Set (E N)} (hk : IsChainBox K)
    (hs : currentSupport (orientedCurrent ⊤ d M θ ξ) ⊆ interior K) :
    ∃ A ∈ inSet K d, toCurrent N d A = orientedCurrent ⊤ d M θ ξ ∧
      mass A = currentMass (orientedCurrent ⊤ d M θ ξ) := by
  obtain ⟨hfin,hi,ha,he⟩ := finite_carrier h hc hf
  obtain ⟨p,hp,hdis,hcover⟩ := partition h hi hc ha
  have hd : 1 ≤ d := by exact_mod_cast h.1
  have hn : d ≤ N := by exact_mod_cast h.2.1
  choose A hA hm hv using fun i => chart_chain emb hd (p i).piece hk
    (fun _ hx => hs ((hp i).support hx))
  have hmeas := fun i => (hp i).nullMeas
  have had : Pairwise (AEDisjoint (H d) on fun i => (p i).image) :=
    hdis.mono (fun _ _ h' => h'.aedisjoint)
  refine sum_chains hf (fun i => (p i).piece.cost) ?_ A hA hm ?_
  · rw [← he,← Measure.restrict_congr_set hcover,Measure.restrict_iUnion_ae had hmeas,
      lintegral_sum_measure]
    exact (tsum_congr (fun i => (hp i).mass hd hn)).le
  · intro α
    have hu := eval_integrable h hi α
    have hs' := hasSum_integral_iUnion_ae hmeas had
      (show IntegrableOn (fun y => θ y * ξ y (α y)) (⋃ i, (p i).image) (H d) by
        rw [IntegrableOn,Measure.restrict_congr_set hcover]
        exact hu)
    rw [Measure.restrict_congr_set hcover] at hs'
    rw [orientedCurrent_apply h]
    have eq (i) : toCurrent N d (A i) α =
        ∫ y in (p i).image, θ y * ξ y (α y) ∂H d :=
      (hv i α).trans ((p i).pairing hd hn (hp i).signed α (hu.mono_set (hp i).subset))
    simp_rw [eq]
    exact hs'

end Positive

private lemma realize_interior (emb : FlatChartEmbedding.Spec.embedding)
    {T : AmbientCurrent N m} (hc : IsCompact (currentSupport T))
    (ht : IsIntegerRectifiable T) (hf : currentMass T < ∞)
    {K : Set (E N)} (hk : IsChainBox K) (hs : currentSupport T ⊆ interior K) :
    ∃ A ∈ inSet K m, toCurrent N m A = T ∧ mass A = currentMass T := by
  rcases ht with rfl | hp | ⟨M,θ,ξ,h,rfl⟩
  · exact ⟨0,(inSet K m).zero_mem,map_zero _,mass_embed (0 : PolyhedralChain N m)⟩
  · have eq := hp.1
    subst m
    exact point_chain hc hf hp (hs.trans interior_subset)
  · have eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by have := h.1; omega)
    generalize m.toNat = d at eq
    subst m
    exact positive_chain emb h hc hf hk hs

private lemma support_closed (T : AmbientCurrent N m) : IsClosed (currentSupport T) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have h : ¬ ∀ V : TopologicalSpace.Opens (E N), x ∈ V → ¬ currentVanishesOn T V :=
    fun he => hx ⟨trivial,he⟩
  push Not at h
  obtain ⟨V,hv,hvan⟩ := h
  exact mem_of_superset (V.isOpen.mem_nhds hv) (fun y hy hmem => hmem.2 V hy hvan)

private lemma box_separation (inj : Spec.injectivity) (N : ℕ) (m : ℤ) :
    ∀ K J, IsChainBox K → IsChainBox J →
      ∀ A ∈ inSet K m, ∀ B ∈ inSet J m, toCurrent N m A = toCurrent N m B → A = B := by
  obtain ⟨_,_,h⟩ := inj
  obtain ⟨_,_,_,hg⟩ := h N
  obtain ⟨_,_,_,ht⟩ := hg m
  exact (ht (toCurrent N m) toCurrent_embed pairing_continuous).2

theorem rectifiableEmbedding_conditional (emb : FlatChartEmbedding.Spec.embedding)
    (inj : Spec.injectivity) : Spec.rectifiableEmbedding := by
  refine ⟨metricLaws,boundaryClosed,fun N => ⟨toCurrent N, fun m =>
    ⟨toCurrent_embed,pairing_continuous,box_separation inj N m,?_⟩⟩⟩
  intro T hc ht hf
  obtain ⟨a,r,hr,hs⟩ := enclosing hc
  let K := cube a r
  have hk : IsChainBox K := ⟨a,WithLp.toLp 2 (fun i => a i + r),
    fun i => le_add_of_nonneg_right hr.le,rfl⟩
  obtain ⟨A,ha,he,hm⟩ := realize_interior emb hc ht hf hk hs
  refine ⟨K,hk,hs.trans interior_subset,A,ha,he,hm,?_⟩
  intro hint
  have sub := CurrentMeasure.boundarySupport T
  have compact := hc.of_isClosed_subset (support_closed _) sub
  obtain ⟨B,hb,he',hm'⟩ := realize_interior emb compact hint.1.2.2 hint.2.2 hk (sub.trans hs)
  obtain ⟨_,_,hbox⟩ := boxes
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hfix⟩ := hbox hk
  have hab := ((hfix m).2.2 A ha).2.1
  have eq : toCurrent N (m-1) (boundary A) = currentBoundary T := by
    rw [toCurrent_boundary,he]
  have ident := box_separation inj N (m-1) K K hk hk _ hab _ hb (eq.trans he'.symm)
  exact ⟨hab,eq,ident.symm ▸ hm'⟩

end A056.Flat

theorem _root_.«A056».«Flat».«rectifiableEmbedding» : _root_.«A056».«Flat».«Spec».«rectifiableEmbedding» :=
  @_root_.«A056».«Flat».«rectifiableEmbedding_conditional» (@_root_.«A056».«FlatChartEmbedding».«embedding») (@_root_.«A056».«Flat».«injectivity»)
