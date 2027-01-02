import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SobolevScaleRegularity

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology Manifold
namespace IndexGeometry.GEO12.Sobolev.Scale
open JointExpansions.AN19 JointExpansions.AN19.ClosedDuality
open JointAnalysis.AN11 (localize localize_spec)
open P102.U4 (WholeTests)
variable {n : ℕ} {Ω : TopologicalSpace.Opens (E n)}

private lemma detect {f g : E n → ℂ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (he : ∀ φ : TestSpace Ω, (∀ x, (φ x).im = 0) →
      testPairing f φ = testPairing g φ) : EqOn f g Ω := by
  have hi (a : E n → ℂ) (ha : ContinuousOn a Ω) (φ : TestSpace Ω) :
      Integrable (fun x => a x * φ x) := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)
      (fun x hx => subset_tsupport _ (fun h => hx (by simp [h])))]
    exact ((ha.mono φ.tsupport_subset).mul φ.contDiff.continuous.continuousOn).integrableOn_compact
      φ.hasCompactSupport
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ Ω.isOpen hf hg
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
  suffices hz : ∀ᵐ x ∂volume, x ∈ Ω → (f - g) x = 0 by
    filter_upwards [hz] with x hx h using sub_eq_zero.mp (hx h)
  apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hf.sub hg).locallyIntegrableOn Ω.isOpen.measurableSet)
  intro b hb hc hs
  let φ : TestSpace Ω := TestFunction.postcompCLM Complex.ofRealCLM ⟨b,hb,hc,hs⟩
  have h := he φ (fun x => rfl)
  change (∫ x, f x * φ x) = ∫ x, g x * φ x at h
  rw [← sub_eq_zero, ← integral_sub (hi f hf φ) (hi g hg φ)] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with x
  change b x • (f x - g x) = f x * (b x : ℂ) - g x * (b x : ℂ)
  rw [Complex.real_smul,mul_sub,mul_comm _ (f x),mul_comm _ (g x)]

open private multiply cutoff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevEmbedding

private theorem localFinite (u : DistributionSpace Ω) (k : ℕ) (s : ℝ)
    (h : (k : ℝ) + n / 2 < s) (hu : memLocalSobolev s u) :
    ∃ f : E n → ℂ, ContDiffOn ℝ k f Ω ∧ ∀ φ : TestSpace Ω,
      Integrable (fun x => f x * φ x) ∧ u φ = testPairing f φ := by
  classical
  obtain ⟨_,_,hb⟩ := local_embedding n k s h
  choose p hp hr _ using fun χ : TestSpace Ω => hb Ω u χ (hu χ)
  have compat (χ ψ : TestSpace Ω) (x : E n) : p χ x * ψ x = p ψ x * χ x := by
    have hc (a b : TestSpace Ω) : Continuous (fun y => p a y * b y) :=
      (hp a).continuous.mul b.contDiff.continuous
    suffices he : (fun y => p χ y * ψ y) = (fun y => p ψ y * χ y) from
      congrFun he x
    apply (Continuous.ae_eq_iff_eq volume (hc χ ψ) (hc ψ χ)).mp
    apply ae_eq_of_integral_contDiff_smul_eq (hc χ ψ).locallyIntegrable (hc ψ χ).locallyIntegrable
    intro g hg _
    have eq (a b : TestSpace Ω) :
        (∫ y, g y • (p a y * b y)) = localize u a (multiply g hg b) := by
      rw [(hr a _).2]
      apply integral_congr_ae
      filter_upwards with y
      rw [Complex.real_smul]
      change _ = p a y * (↑(g y) * b y)
      ring
    rw [eq,eq]
    erw [(localize_spec u χ).2, (localize_spec u ψ).2]
    apply congrArg u
    ext y
    change (↑(g y) * ψ y) * χ y = (↑(g y) * χ y) * ψ y
    ring
  
  have existsCut (x : E n) : ∃ a : TestSpace Ω, x ∈ Ω → ∀ᶠ y in 𝓝 x, a y = 1 := by
    by_cases hx : x ∈ Ω
    · obtain ⟨a,ha⟩ := cutoff (K := {x}) isCompact_singleton (Set.singleton_subset_iff.mpr hx)
      exact ⟨a,fun _ => ha x rfl⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose a ha using existsCut
  let f := fun x => p (a x) x
  have eq (x : E n) (hx : x ∈ Ω) (b : TestSpace Ω) (hb : b x = 1) :
      f x = p b x := by
    simpa only [f,hb,(ha x hx).self_of_nhds,mul_one] using compat (a x) b x
  refine ⟨f,?_,?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply (hp (a x)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ω.isOpen.mem_nhds hx,ha x hx] with y hy h
    exact eq y hy _ h
  intro φ
  obtain ⟨b,hb⟩ := cutoff φ.hasCompactSupport φ.tsupport_subset
  let ψ : P102.U4.WholeTests n ℂ := ⟨φ,φ.contDiff,φ.hasCompactSupport,Set.subset_univ _⟩
  have hfun : (fun y => f y * φ y) = (fun y => p b y * ψ y) := by
    funext y
    change _ = p b y * φ y
    by_cases hy : y ∈ tsupport φ
    · rw [eq y (φ.tsupport_subset hy) b (hb y hy).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have he : localize u b ψ = u φ := by
    erw [(localize_spec u b).2]
    apply congrArg u
    apply TestFunction.ext
    intro y
    change φ y * b y = φ y
    by_cases hy : y ∈ tsupport φ
    · rw [(hb y hy).self_of_nhds,mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  unfold testPairing euclideanVolume
  rw [hfun, ← he]
  exact hr b ψ

private theorem overlap_values {r : ℕ} {A : SmoothAtlas n} {B : FrameBundle A r}
    (w : DistributionSection B) (f : A.Index → Fin r → E n → ℂ)
    (hc : ∀ i a, ContinuousOn (f i a) (JointExpansions.AN19.patch A i : Set _))
    (hr : ∀ i a (φ : TestSpace (JointExpansions.AN19.patch A i)),
      Integrable (fun x => f i a x * φ x) ∧ w.val i a φ = testPairing (f i a) φ)
    (i j : A.Index) (a : Fin r) :
    EqOn (f i a) (fun x => (B.S i j (transition A j i x)).mulVec
      (fun b => f j b (transition A j i x)) a) (overlap A j i) := by
  let g := fun x => (B.S i j (transition A j i x)).mulVec
      (fun b => f j b (transition A j i x)) a
  apply detect (Ω := ClosedDuality.domain A j i) ((hc i a).mono inter_subset_left)
  · simp only [Matrix.mulVec,dotProduct]
    apply continuousOn_finsetSum
    intro b _
    exact (((B.smooth i j a b).continuousOn.mul ((hc j b).mono inter_subset_left)).comp
      (A.smooth j i).continuousOn (fun _ => transition_mem j i))
  intro ψ _
  let φ : TestSpace (JointExpansions.AN19.patch A i) :=
    ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,ψ.tsupport_subset.trans inter_subset_left⟩
  have h : tsupport φ ⊆ overlap A j i := ψ.tsupport_subset
  change testPairing (f i a) φ = testPairing g φ
  rw [← (hr i a φ).2,glue_move w i j a φ h]
  simp_rw [(hr j _ _).2]
  let F := changeChart A j i
  have cov := integral_image_eq_integral_abs_det_fderiv_smul volume
    (ClosedDuality.domain A i j).isOpen.measurableSet
    (fun y hy => (F.inv_hasFDerivAt hy).hasFDerivWithinAt)
    F.symm.injOn (fun x => g x * φ x)
  rw [F.inv_image] at cov
  unfold testPairing euclideanVolume
  symm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (ClosedDuality.domain A j i : Set _)) (by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (h ht)),mul_zero]),cov]
  rw [← integral_finsetSum _ (fun b _ => (hr j b (moveTest B i j a b φ h)).1)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (ClosedDuality.domain A i j : Set _))
    (f := fun y => ∑ b, f j b y * moveTest B i j a b φ h y) (by
      intro y hy
      apply Finset.sum_eq_zero
      intro b _
      rw [moveTest_eq,indicator_of_notMem (show y ∉ overlap A i j from hy),mul_zero])]
  apply setIntegral_congr_fun (ClosedDuality.domain A i j).isOpen.measurableSet
  intro y hy
  change absJacobian (transition A i j) y • (g (transition A i j y) * φ (transition A i j y)) = _
  unfold g
  rw [transition_inv i j y hy,Complex.real_smul,Matrix.mulVec,dotProduct,
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [moveTest_eq,indicator_of_mem (show y ∈ overlap A i j from hy)]
  ring

variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : IndexGeometry.GEO12.PositiveDensity M} (hM : Closed M) (P : Partition E univ)

include P in
private theorem scalar_values (u : Distn E d) (a : M) (i : Fin E.rank)
    (f : Eucl M → ℂ) (hc : ContinuousOn f (coordOpen E hM a : Set _))
    (hr : ∀ φ : TestSpace (coordOpen E hM a),
      Integrable (fun x => f x * φ x) ∧ (localActions hM u).val a i φ = testPairing f φ)
    (x : Eucl M) (hx : x ∈ coordOpen E hM a) :
    complexify (scalarProjection K (f x)) = f x := by
  let T := (complexifyCLM K).comp (scalarProjection K)
  refine detect (Ω := coordOpen E hM a) (T.continuous.comp_continuousOn hc) hc ?_ hx
  intro φ hφ
  have eq : (fun y => T (f y) * φ y) = fun y => T (f y * φ y) := by
    funext y
    have ht : φ y = ((φ y).re : ℂ) := Complex.ext rfl (hφ y)
    rw [ht,mul_comm,mul_comm (f y),← Complex.real_smul,← Complex.real_smul,map_smul]
  change (∫ y, T (f y) * φ y) = testPairing f φ
  rw [eq,T.integral_comp_comm (hr φ).1]
  change T (testPairing f φ) = _
  rw [← (hr φ).2]
  obtain ⟨z,hz⟩ := localActions_range hM u P a i φ hφ
  change complexify z = (localActions hM u).val a i φ at hz
  rw [← hz]
  exact congrArg complexify (RCLike.re_add_im z)

private theorem extend_frames (v : Field E) {l : WithTop ℕ∞} (hl : l ≤ ∞)
    (hs : ∀ a i, ContMDiffOn M.model 𝓘(ℝ,K) l (fun x => E.coord a x (v x) i)
      (Sobolev.patch E a)) (a : M) (i : Fin E.rank) :
    ContMDiffOn M.model 𝓘(ℝ,K) l (fun x => E.coord a x (v x) i) (E.patch a) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro b _
  refine ⟨Sobolev.patch E b,(isOpen_extChartAt_source b).inter (E.opened b),
    ⟨mem_extChartAt_source b,E.covers b⟩,?_⟩
  let S := E.patch a ∩ Sobolev.patch E b
  have ht : ContMDiffOn M.model 𝓘(ℝ,K) l
      (fun x => ∑ j, E.coord a x ((E.coord b x).symm (Pi.single j 1)) i *
        E.coord b x (v x) j) S := by
    apply contMDiffOn_finsetSum
    intro j _
    exact (show ContDiff ℝ l (fun p : K × K => p.1 * p.2) from
      contDiff_fst.mul contDiff_snd).contMDiff.comp_contMDiffOn
        (ContMDiffOn.prodMk_space
          ((ContMDiffOn.of_le (E.transition a b (Pi.single j 1) i) hl).mono
            (fun _ hx => ⟨hx.1,hx.2.2⟩)) ((hs b j).mono inter_subset_right))
  apply ht.congr
  intro x _
  change _ = (LinearMap.toMatrix' (changeFrame E a b x)).mulVec (E.coord b x (v x)) i
  rw [LinearMap.toMatrix'_mulVec]
  simp [changeFrame]

include P in
private theorem global_field (ν : DensityMeasure d) (u : Distn E d)
    {l : WithTop ℕ∞} (hl : l ≤ ∞) (f : M → Fin E.rank → Eucl M → ℂ)
    (hf : ∀ a i, ContDiffOn ℝ l (f a i) (coordOpen E hM a : Set _))
    (hr : ∀ a i (φ : TestSpace (coordOpen E hM a)),
      Integrable (fun x => f a i x * φ x) ∧
      (localActions hM u).val a i φ = testPairing (f a i) φ) :
    ∃ v : Field E, Regular ν v u ∧
      (∀ a i, ContMDiffOn M.model 𝓘(ℝ,K) l (fun x => E.coord a x (v x) i) (E.patch a)) ∧
      ∀ a i x, x ∈ Sobolev.patch E a →
        complexify (E.coord a x (v x) i) = f a i (bundleChart E hM a x) := by
  let v : Field E := fun x => (E.coord x x).symm
    (fun i => scalarProjection K (f x i (bundleChart E hM x x)))
  have eq (a : M) (i : Fin E.rank) (x : M) (hx : x ∈ Sobolev.patch E a) :
      complexify (E.coord a x (v x) i) = f a i (bundleChart E hM a x) := by
    have hxx := (bundleSource E hM x x).mpr ⟨mem_extChartAt_source x,E.covers x⟩
    have he : (fun j => complexify (E.coord x x (v x) j)) =
        fun j => f x j (bundleChart E hM x x) := by
      funext j
      unfold v
      rw [LinearEquiv.apply_symm_apply]
      exact scalar_values hM P u x j _ (hf x j).continuousOn (hr x j) _
        ((bundleChart E hM x).map_source hxx)
    have ht := overlap_values (localActions hM u) f (fun b j => (hf b j).continuousOn)
      hr a x i ((overlap_at hM x a x hx).mpr ⟨mem_extChartAt_source x,E.covers x⟩)
    have hy : transition (bundleAtlas E hM) x a (bundleChart E hM a x) =
        bundleChart E hM x x := by
      exact congrArg (bundleChart E hM x)
        ((bundleChart E hM a).left_inv ((bundleSource E hM a x).mpr hx))
    dsimp only at ht
    rw [ht,hy,← he]
    change _ = (matrixAt E a x ((bundleChart E hM x).symm (bundleChart E hM x x))).mulVec _ i
    rw [(bundleChart E hM x).left_inv hxx,matrixAt_apply]
  refine ⟨v,represents_regular hM P ν v u ?_,extend_frames v hl ?_,eq⟩
  · intro a i φ
    refine ⟨f a i,?_,hr a i φ⟩
    intro y
    have h := eq a i _ ((bundleSource E hM a _).mp ((bundleChart E hM a).map_target y.property))
    rw [(bundleChart E hM a).right_inv y.property] at h
    exact h.symm
  · intro a i
    have hc := ((scalarProjection K).contDiff.comp_contDiffOn (hf a i)).contMDiffOn
    apply (hc.comp (((chartSmooth E hM a).of_le hl).mono
      (fun x hx => (bundleSource E hM a x).mpr hx))
      (fun x hx => (bundleChart E hM a).map_source ((bundleSource E hM a x).mpr hx))).congr
    intro x hx
    change _ = scalarProjection K (f a i (bundleChart E hM a x))
    rw [← eq a i x hx]
    exact (RCLike.re_add_im _).symm

private theorem localized_eq (u : DistributionSpace Ω) (χ : TestSpace Ω)
    (f g : JointExpansions.AN19.E n → ℂ) (hf : ContinuousOn f Ω) (hg : Continuous g)
    (hr : ∀ φ : TestSpace Ω, u φ = testPairing f φ)
    (hs : ∀ φ : WholeTests n ℂ, localize u χ φ = testPairing g φ) :
    EqOn g (fun x => f x * χ x) Ω := by
  apply detect (Ω := Ω) hg.continuousOn (hf.mul χ.contDiff.continuous.continuousOn)
  intro φ _
  let ψ : WholeTests n ℂ := ⟨φ,φ.contDiff,φ.hasCompactSupport,subset_univ _⟩
  change testPairing g ψ = _
  rw [← hs ψ]
  erw [(localize_spec u χ).2,hr]
  apply integral_congr_ae
  filter_upwards with x
  change f x * (φ x * χ x) = f x * χ x * φ x
  ring

private theorem component_eq (v : Field E) (j : Fin P.count) (i : Fin E.rank)
    (g : Eucl M → ℂ)
    (he : ∀ x, x ∈ Sobolev.patch E (P.center j) →
      g (bundleChart E hM (P.center j) x) =
        complexify (E.coord (P.center j) x (v x) i) * (P.cut j x : ℂ))
    (y : X M) (hy : y ∈ Sobolev.domain E (P.center j) univ) :
    component P v j i =ᶠ[𝓝 y] readPart (scalarProjection K) g := by
  let c := bundleChart E hM (P.center j)
  have ht : (piEquiv M).symm y ∈ c.target :=
    domain_to_coord hM (P.center j) (E := E) (mem_image_of_mem _ hy)
  filter_upwards [(piEquiv M).symm.continuous.continuousAt
    (c.open_target.mem_nhds ht)] with z hz
  let x := c.symm ((piEquiv M).symm z)
  have hx := (bundleSource E hM (P.center j) x).mp (c.map_target hz)
  have eq := he x hx
  rw [show bundleChart E hM (P.center j) x = (piEquiv M).symm z from c.right_inv hz] at eq
  change (P.cut j x : K) * E.coord (P.center j) x (v x) i =
    scalarProjection K (g ((piEquiv M).symm z))
  rw [eq,← scalar_real K,mul_comm (complexify _)]
  change _ = scalarProjection K (scalarHom K _ * scalarHom K _)
  rw [← map_mul]
  exact (RCLike.re_add_im _).symm

theorem provedRegularity : Specs.IndexGeometry.GEO12.SobolevScaleRegularity.regularity := by
  intro M hM K _ E d ν P
  refine ⟨smooth_regular hM P ν,?_,?_⟩
  · intro u
    constructor
    · intro hu
      choose f hf hr using all_orders_local hM u hu
      obtain ⟨v,hv,hs,_⟩ := global_field hM P ν u le_rfl f hf hr
      exact ⟨⟨v,fun a i => (hs a i).mono inter_subset_right⟩,hv⟩
    · rintro ⟨v,hv⟩ k
      obtain ⟨z,hz,hs⟩ := smooth_regular hM P ν v
      rw [regular_unique hv hz]
      exact hs k
  intro k s h
  obtain ⟨C,hC,hb⟩ := cutoff_embedding (P := P) (d := d) hM k s h
  let R := (max 1 ‖(piEquiv M).symm.toContinuousLinearMap‖)^k
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨1 + ‖scalarProjection K‖ * (C * R),by positivity,?_⟩
  intro u
  have hm := (match_mem hM (comparisonData hM P) u.val _ (matched hM u.val P) s).mp u.property
  choose f hf hr using fun (a : M) (i : Fin E.rank) => localFinite
    ((localActions hM u.val).val a i) k s h (hm a i)
  obtain ⟨v,hv,hs,he⟩ := global_field hM P ν u.val (by simp : (k : WithTop ℕ∞) ≤ ∞) f hf hr
  refine ⟨v,hv,hs,?_⟩
  intro j i m hm y hy
  obtain ⟨g,hg,ht,hd⟩ := hb u j i
  have eq := localized_eq ((localActions hM u.val).val (P.center j) i) (localCut hM P j)
    (f (P.center j) i) g (hf _ _).continuousOn hg.continuous
    (fun φ => (hr _ _ φ).2) (fun φ => (ht φ).2)
  have ec : component P v j i =ᶠ[𝓝 y] readPart (scalarProjection K) g := by
    apply component_eq hM P v j i g _ y hy
    intro x hx
    have e := eq ((bundleChart E hM (P.center j)).map_source
      ((bundleSource E hM _ _).mpr hx))
    rw [e,he _ _ _ hx]
    exact congrArg (_ * ·) (localCut_apply hM P j x hx)
  rw [(ec.iteratedFDeriv ℝ m).self_of_nhds]
  refine (projection_derivative (M := M) (K := K) k g hg _ (by positivity) hd m hm y).trans ?_
  change ‖scalarProjection K‖ * (C * (hNorm P s u.val).toReal * R) ≤ _
  linarith only [ENNReal.toReal_nonneg (a := hNorm P s u.val)]

end IndexGeometry.GEO12.Sobolev.Scale
