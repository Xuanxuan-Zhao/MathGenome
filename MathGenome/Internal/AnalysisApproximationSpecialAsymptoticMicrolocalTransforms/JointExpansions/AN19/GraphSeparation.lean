import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphSeparation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelPairing
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SingularProjection
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DiagonalWavefront
noncomputable section
open TopologicalSpace Filter MeasureTheory JointAnalysis.AN07
open scoped ContDiff Topology RealInnerProductSpace
open JointAnalysis.AN11.Expected (IsPullbackLimit ProductLimit wavefrontSetZeroValue)
open private probe probe_eq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_02
open private unitKernel from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SmoothApprox
namespace JointExpansions.AN19.GraphSeparation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {n m d : ℕ} {U : Opens (E n)} {V : Opens (E m)} {W : Opens (E d)}

private lemma splitInner (x y : E (n+m)) :
    ⟪x,y⟫ = ⟪(splitCoords n m x).1,(splitCoords n m y).1⟫ +
      ⟪(splitCoords n m x).2,(splitCoords n m y).2⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Fin.sum_univ_add]
  rfl

private lemma flatWF (A : Kernel U) (x ξ : E (n+n))
    (h : (x,ξ) ∈ smoothWavefrontSet (flat A)) :
    (splitCoords n n x,splitCoords n n ξ) ∈ Diagonal.kernelWavefront A := by
  let s := splitCoords n n
  refine ⟨h.1,fun e => h.2.1 (s.injective (e.trans (map_zero s).symm)),?_⟩
  rintro ⟨χ,hχ,G,ho,hi,hz,hg,hr⟩
  let f : TestSpace (productOpen U U) := KernelPairing.flatten χ
  apply h.2.2
  refine ⟨f,(s.continuous.continuousAt (x := x)).eventually hχ,s ⁻¹' G,
    ⟨ho.preimage s.continuous,by simpa using hz,?_⟩,hi,?_⟩
  · intro w hw t ht
    change s (t • w) ∈ G
    rw [map_smul]
    exact hg _ hw _ ht
  intro k
  obtain ⟨C,hC⟩ := hr k
  let a := 2 * Real.pi
  have ha : 0 < a := by unfold a; positivity
  let b := 1 + ‖s.symm.toContinuousLinearMap‖ * a⁻¹
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨C * b^k,fun w hw => ?_⟩
  have he : KernelPairing.expand (probe f w) = Diagonal.modulate χ (s (a • w)) := by
    apply TestFunction.ext
    intro z
    change probe f w (s.symm z) = _
    rw [probe_eq]
    change Complex.exp (-Complex.I * (⟪s.symm z,a • w⟫ : ℂ)) * χ (s (s.symm z)) = _
    rw [splitInner, show splitCoords n n = s from rfl, s.apply_symm_apply]
    rfl
  change ‖A (KernelPairing.expand (probe f w))‖ ≤ _
  rw [he, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hc := hC (s (a • w)) (by rw [map_smul]; exact hg _ hw a ha)
  have le : 1 + ‖w‖ ≤ (1 + ‖s (a • w)‖) * b := by
    have hl := s.symm.toContinuousLinearMap.le_opNorm (s (a • w))
    change ‖s.symm (s (a • w))‖ ≤ _ at hl
    rw [s.symm_apply_apply, norm_smul,Real.norm_eq_abs,abs_of_pos ha] at hl
    have ht := mul_le_mul_of_nonneg_left hl (inv_pos.mpr ha).le
    rw [inv_mul_cancel_left₀ ha.ne'] at ht
    unfold b
    nlinarith [norm_nonneg (s (a • w)),mul_nonneg (norm_nonneg s.symm.toContinuousLinearMap) (inv_pos.mpr ha).le]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le k) (norm_nonneg _)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hb k)


private lemma pullSupport {F : E d → E (n+n)} (hf : Continuous F)
    (hm : Set.MapsTo F W (productOpen U U)) {A : Kernel U} {a : DistributionSpace W}
    (h : IsPullbackLimit F (flat A) a) {x} (hx : x ∈ relativeSupport a) :
    splitCoords n n (F x) ∈ kernelSupport A := by
  let s := splitCoords n n
  refine ⟨hm hx.1,?_⟩
  rintro ⟨O,⟨ho,hu,hv⟩,hi⟩
  apply hx.2
  let B : Opens (E (n+n)) := ⟨s ⁻¹' O,ho.preimage s.continuous⟩
  refine ⟨(W : Set _) ∩ F ⁻¹' B,⟨W.isOpen.inter (B.isOpen.preimage hf),Set.inter_subset_left,?_⟩,
    hx.1,hi⟩
  intro φ hφ
  let v : DistributionSpace (JointAnalysis.AN11.Expected.Ambient (n+n)) := 0
  have hc : IsCompact (relativeSupport v) := by
    have he : relativeSupport v = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      exact hy.2 ⟨Set.univ,⟨isOpen_univ,Set.Subset.rfl,fun _ _ => rfl⟩,Set.mem_univ _⟩
    rw [he]; exact isCompact_empty
  have he : JointAnalysis.AN11.Expected.agreesNear (flat A) v (F '' tsupport φ) := by
    refine ⟨B,Set.image_subset_iff.mpr (fun z hz => (hφ hz).2),fun z hz => hu hz,?_⟩
    intro ψ hψ θ e
    change 0 = A (KernelPairing.expand θ)
    symm
    apply hv
    change tsupport (⇑θ ∘ s.symm.toHomeomorph) ⊆ O
    rw [tsupport_comp_eq_preimage,show ⇑θ = ⇑ψ from funext e]
    intro z hz
    have ht : s (s.symm z) ∈ O := hψ hz
    rwa [s.apply_symm_apply] at ht
  obtain ⟨ρ,_,hi,_⟩ := unitKernel (n+n)
  have hr : (∫ x, JointAnalysis.AN11.complexKernel ρ x) = 1 := by
    change (∫ x, (↑(ρ x) : ℂ)) = 1
    rw [integral_complex_ofReal,hi,Complex.ofReal_one]
  have ht := h φ v hc he _ hr
  have hz (r : P102.U4.TestSpace ℂ (⊤ : Opens (E (n+n)))) (z : E (n+n)) :
      P102.U4.localConvolution v r z = 0 := by
    unfold P102.U4.localConvolution
    split <;> rfl
  simp only [hz, zero_mul, integral_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private abbrev Four (U : Opens (E n)) (V : Opens (E m)) :=
  productOpen (productOpen U V) (productOpen U V)

private def pack (p : E n × E n) (q : E m × E m) :=
  (splitCoords (n+m) (n+m)).symm
    ((splitCoords n m).symm (p.1,q.2),(splitCoords n m).symm (p.2,q.1))

private lemma unpack (x : E ((n+m)+(n+m))) :
    pack (splitCoords n n (left n m x)) (splitCoords m m (right n m x)) = x := by
  simp only [pack,left,right,ContinuousLinearEquiv.apply_symm_apply,Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply]

private def L (n m : ℕ) : E ((n+m)+(n+m)) →L[ℝ] E (n+n) :=
  let t := (splitCoords (n+m) (n+m)).toContinuousLinearMap
  let f := (ContinuousLinearMap.fst ℝ (E n) (E m)).comp (splitCoords n m).toContinuousLinearMap
  (splitCoords n n).symm.toContinuousLinearMap.comp
    ((f.comp ((ContinuousLinearMap.fst ℝ _ _).comp t)).prod
      (f.comp ((ContinuousLinearMap.snd ℝ _ _).comp t)))

private def R (n m : ℕ) : E ((n+m)+(n+m)) →L[ℝ] E (m+m) :=
  let t := (splitCoords (n+m) (n+m)).toContinuousLinearMap
  let f := (ContinuousLinearMap.snd ℝ (E n) (E m)).comp (splitCoords n m).toContinuousLinearMap
  (splitCoords m m).symm.toContinuousLinearMap.comp
    ((f.comp ((ContinuousLinearMap.snd ℝ _ _).comp t)).prod
      (f.comp ((ContinuousLinearMap.fst ℝ _ _).comp t)))

private lemma packInner (p : E n × E n) (q : E m × E m) (x : E ((n+m)+(n+m))) :
    ⟪pack p q,x⟫ = ⟪p.1,(splitCoords n m (splitCoords (n+m) (n+m) x).1).1⟫ +
      ⟪q.2,(splitCoords n m (splitCoords (n+m) (n+m) x).1).2⟫ +
      (⟪p.2,(splitCoords n m (splitCoords (n+m) (n+m) x).2).1⟫ +
      ⟪q.1,(splitCoords n m (splitCoords (n+m) (n+m) x).2).2⟫) := by
  unfold pack
  rw [splitInner,ContinuousLinearEquiv.apply_symm_apply,splitInner (n:=n) (m:=m),
    splitInner (n:=n) (m:=m)]
  simp

private lemma adjL (v : E (n+n)) :
    (L n m).adjoint v = pack (splitCoords n n v) (0 : E m × E m) := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, packInner, splitInner]
  change ⟪_,(splitCoords n n (left n m x)).1⟫ + ⟪_,(splitCoords n n (left n m x)).2⟫ = _
  simp only [left,ContinuousLinearEquiv.apply_symm_apply,Prod.fst_zero,Prod.snd_zero,inner_zero_left,add_zero]

private lemma adjR (v : E (m+m)) :
    (R n m).adjoint v = pack (0 : E n × E n) (splitCoords m m v) := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, packInner, splitInner]
  change ⟪_,(splitCoords m m (right n m x)).1⟫ + ⟪_,(splitCoords m m (right n m x)).2⟫ = _
  simp only [right,ContinuousLinearEquiv.apply_symm_apply,Prod.fst_zero,Prod.snd_zero,inner_zero_left,zero_add]
  exact add_comm _ _

private lemma mapsL : Set.MapsTo (left n m) (Four U V) (productOpen U U) := by
  intro x hx
  change splitCoords n n (left n m x) ∈ (U : Set _) ×ˢ (U : Set _)
  unfold left
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hx.1.1,hx.2.1⟩

private lemma mapsR : Set.MapsTo (right n m) (Four U V) (productOpen V V) := by
  intro x hx
  change splitCoords m m (right n m x) ∈ (V : Set _) ×ˢ (V : Set _)
  unfold right
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hx.2.2,hx.1.2⟩

private lemma proper {A : Kernel U} {C : Kernel V} (ha : ProperlySupported A)
    (hc : ProperlySupported C) {a c k : DistributionSpace (Four U V)}
    (pa : IsPullbackLimit (left n m) (flat A) a)
    (pc : IsPullbackLimit (right n m) (flat C) c)
    (hs : relativeSupport k ⊆ relativeSupport a ∩ relativeSupport c) :
    ProperProjection.ProperOverFirst k := by
  intro K hK h
  let f := fun x => (splitCoords n m x).1
  let g := fun x => (splitCoords n m x).2
  have h₁ := (ha (f '' K) (by rintro _ ⟨x,hx,rfl⟩; exact (hK hx).1)
    (h.image (by unfold f; fun_prop))).1
  have h₂ := (hc (g '' K) (by rintro _ ⟨x,hx,rfl⟩; exact (hK hx).2)
    (h.image (by unfold g; fun_prop))).2
  let π := fun x => (splitCoords (n+m) (n+m) x).1
  let F := fun z : (E n × E n) × (E m × E m) => pack z.1 z.2
  have h₃ := (h₁.prod h₂).image (show Continuous F by unfold F pack; fun_prop)
  have ho : IsOpen (P102.U4.vanishingRegion k) := isOpen_sUnion fun _ he => he.1
  have h₄ := h₃.inter_right (ho.isClosed_compl.inter
    (h.isClosed.preimage (show Continuous π by unfold π; fun_prop)))
  convert h₄ using 1
  symm
  ext x
  constructor
  · rintro ⟨⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩,hx,hy⟩
    refine ⟨⟨?_,hx⟩,hy⟩
    change splitCoords (n+m) (n+m) (pack p q) ∈
      (productOpen U V : Set _) ×ˢ (productOpen U V : Set _)
    unfold pack
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change splitCoords n m ((splitCoords n m).symm (p.1,q.2)) ∈ (U : Set _) ×ˢ (V : Set _) ∧
      splitCoords n m ((splitCoords n m).symm (p.2,q.1)) ∈ (U : Set _) ×ˢ (V : Set _)
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨⟨hp.1.1.1,hq.1.1.2⟩,hp.1.1.2,hq.1.1.1⟩
  · rintro ⟨hx,hy⟩
    refine ⟨⟨(_, _),⟨⟨pullSupport (L n m).continuous mapsL pa (hs hx).1,π x,hy,?_⟩,
      ⟨pullSupport (R n m).continuous mapsR pc (hs hx).2,π x,hy,?_⟩⟩,unpack x⟩,hx.2,hy⟩
    · change f (π x) = (splitCoords n n (left n m x)).1
      simp only [f,π,left,ContinuousLinearEquiv.apply_symm_apply]
    · change g (π x) = (splitCoords m m (right n m x)).2
      simp only [g,π,right,ContinuousLinearEquiv.apply_symm_apply]

private lemma pack_add (p : E n × E n) (q : E m × E m) :
    pack p (0 : E m × E m) + pack (0 : E n × E n) q = pack p q := by
  unfold pack
  rw [← map_add,Prod.mk_add_mk,← map_add,← map_add,Prod.mk_add_mk,Prod.mk_add_mk]
  simp only [Prod.fst_zero,Prod.snd_zero,zero_add,add_zero]

private lemma unpack_eq {p : E n × E n} {q : E m × E m} {x y : E (n+m)}
    (h : pack p q = concat x y) :
    (p.1,q.2) = splitCoords n m x ∧ (p.2,q.1) = splitCoords n m y := by
  have e := congrArg (splitCoords (n+m) (n+m)) h
  rw [pack,ContinuousLinearEquiv.apply_symm_apply,KernelPairing.split_concat] at e
  exact ⟨(splitCoords n m).toEquiv.symm_apply_eq.mp (congrArg Prod.fst e),
    (splitCoords n m).toEquiv.symm_apply_eq.mp (congrArg Prod.snd e)⟩

private lemma pack_zero {p : E n × E n} {q : E m × E m} (h : pack p q = 0) :
    p = 0 ∧ q = 0 := by
  unfold pack at h
  simp only [map_eq_zero_iff _ (ContinuousLinearEquiv.injective _),Prod.mk_eq_zero] at h
  exact ⟨Prod.ext h.1.1 h.2.1,Prod.ext h.2.2 h.1.2⟩

private def EndLeg (A : Kernel U) (z p : E n × E n) :=
  p.2 = -p.1 ∧ (p.1 ≠ 0 → z.1 = z.2 ∧ (z.1,p.1) ∈ kernelMicrosupport A)

private lemma endLeg (diag : Diagonal.Expected.containment) {A : Kernel U}
    (ha : IsProperPsi 0 A) {z v : E (n+n)}
    (h : (z,v) ∈ smoothWavefrontSet (flat A)) :
    EndLeg A (splitCoords n n z) (splitCoords n n v) := by
  obtain ⟨hx,he,hm⟩ := diag ha _ (flatWF A z v h)
  exact ⟨he,fun _ => ⟨hx,hm⟩⟩

private lemma liftEnd (diag : Diagonal.Expected.containment) {A : Kernel U}
    (ha : IsProperPsi 0 A) (F : E d →L[ℝ] E (n+n))
    (hm : Set.MapsTo F W (productOpen U U))
    (J : E n × E n → E d)
    (he : ∀ v, F.adjoint v = J (splitCoords n n v)) (hj : J 0 = 0)
    (hn : ∀ p, J p = 0 → p = 0) :
    ∃ a : DistributionSpace W, IsPullbackLimit F (flat A) a ∧
      (∀ b, IsPullbackLimit F (flat A) b → b = a) ∧
      ∀ x ξ, (x,ξ) ∈ wavefrontSetZeroValue a →
        ∃ p, EndLeg A (splitCoords n n (F x)) p ∧ J p = ξ := by
  have hf (x : E d) : fderiv ℝ F x = F := F.hasFDerivAt.fderiv
  obtain ⟨a,pa,ua,_,_,wa⟩ := JointAnalysis.AN11.noncharacteristicPullback F (flat A)
    hm F.contDiff.contDiffOn (by
      intro x _ v hv h
      rw [hf,he] at h
      exact hv.2.1 ((splitCoords n n).injective ((hn _ h).trans (map_zero _).symm)))
  refine ⟨a,pa,ua,?_⟩
  intro x ξ h
  rcases h with h|h
  · obtain ⟨v,hv,e⟩ := wa x ξ h
    rw [hf,he] at e
    exact ⟨_,endLeg diag ha hv,e⟩
  · have e : ξ = 0 := h.2
    exact ⟨0,⟨neg_zero.symm,fun h => (h rfl).elim⟩,hj.trans e.symm⟩

private def Pattern (A : Kernel U) (C : Kernel V) (k : DistributionSpace (Four U V)) :=
  ∀ x y ξ η : E (n+m), (concat x y,concat ξ η) ∈ smoothWavefrontSet k →
    ∃ p : E n × E n, ∃ q : E m × E m,
      EndLeg A ((splitCoords n m x).1,(splitCoords n m y).1) p ∧
      EndLeg C ((splitCoords n m y).2,(splitCoords n m x).2) q ∧
      (p.1,q.2) = splitCoords n m ξ ∧ (p.2,q.1) = splitCoords n m η ∧
      pack p q ≠ 0

private lemma ends (diag : Diagonal.Expected.containment) {A : Kernel U} {C : Kernel V}
    (ha : IsProperPsi 0 A) (hc : IsProperPsi 0 C) :
    ∃ a c k : DistributionSpace (Four U V),
      IsPullbackLimit (left n m) (flat A) a ∧ IsPullbackLimit (right n m) (flat C) c ∧
      ProductLimit a c k ∧ ProperProjection.ProperOverFirst k ∧ Pattern A C k ∧
      ∀ a' c' k' : DistributionSpace (Four U V),
        IsPullbackLimit (left n m) (flat A) a' → IsPullbackLimit (right n m) (flat C) c' →
        ProductLimit a' c' k' → k' = k := by
  have hz : pack (0 : E n × E n) (0 : E m × E m) = 0 := by
    exact add_left_cancel ((pack_add (0 : E n × E n) (0 : E m × E m)).trans (add_zero _).symm)
  obtain ⟨a,pa,ua,wa⟩ := liftEnd diag ha (L n m) (W := Four U V) mapsL
    (fun p => pack p 0) adjL hz (fun _ h => (pack_zero h).1)
  obtain ⟨c,pc,uc,wc⟩ := liftEnd diag hc (R n m) (W := Four U V) mapsR
    (fun q => pack 0 q) adjR hz (fun _ h => (pack_zero h).2)
  have compat : ProductTransport.Compatible a c := by
    intro x ξ h g
    obtain ⟨p,_,ep⟩ := wa x ξ (.inl h)
    obtain ⟨q,_,eq⟩ := wc x (-ξ) (.inl g)
    have e : pack p q = 0 := (pack_add p q).symm.trans (by rw [ep,eq,add_neg_cancel])
    exact h.2.1 (ep.symm.trans (by rw [(pack_zero e).1,hz]))
  obtain ⟨k,pk,uk,sk,wk⟩ := JointAnalysis.AN11.hormanderProduct.1 a c compat
  refine ⟨a,c,k,pa,pc,pk,proper ha.2 hc.2 pa pc sk,?_,?_⟩
  · intro x y ξ η h
    obtain ⟨hn,u,v,hu,hv,e⟩ := wk _ _ h
    obtain ⟨p,hp,ep⟩ := wa _ _ hu
    obtain ⟨q,hq,eq⟩ := wc _ _ hv
    have he : pack p q = concat ξ η := (pack_add p q).symm.trans (by rw [ep,eq,e])
    refine ⟨p,q,?_,?_,(unpack_eq he).1,(unpack_eq he).2,he.symm ▸ hn⟩
    · change EndLeg A (splitCoords n n (left n m (concat x y))) p at hp
      simp only [left,KernelPairing.split_concat,ContinuousLinearEquiv.apply_symm_apply] at hp
      exact hp
    · change EndLeg C (splitCoords m m (right n m (concat x y))) q at hq
      simp only [right,KernelPairing.split_concat,ContinuousLinearEquiv.apply_symm_apply] at hq
      exact hq
  · intro a' c' k' pa' pc' pk'
    rw [ua _ pa',uc _ pc'] at pk'
    exact uk _ pk'

private lemma both {A : Kernel U} {C : Kernel V} {k : DistributionSpace (Four U V)}
    (hk : Pattern A C k) : KernelAction.NonzeroFactors k := by
  intro x y ξ η h
  obtain ⟨p,q,hp,hq,e,f,hn⟩ := hk x y ξ η h
  have no (a : p.1 = 0) (b : q.1 = 0) : False := by
    apply hn
    have e₁ : p = 0 := Prod.ext a (hp.1.trans (by rw [a,neg_zero];rfl))
    have e₂ : q = 0 := Prod.ext b (hq.1.trans (by rw [b,neg_zero];rfl))
    rw [e₁,e₂]
    exact add_left_cancel ((pack_add (0 : E n × E n) (0 : E m × E m)).trans (add_zero _).symm)
  constructor
  · intro hz
    rw [hz,map_zero] at e
    exact no (congrArg Prod.fst e) (neg_eq_zero.mp (hq.1.symm.trans (congrArg Prod.snd e)))
  · intro hz
    rw [hz,map_zero] at f
    exact no (neg_eq_zero.mp (hp.1.symm.trans (congrArg Prod.fst f))) (congrArg Prod.snd f)

private lemma impossible {A : Kernel U} {C : Kernel V} {k : DistributionSpace (Four U V)}
    {T : DistributionSpace (productOpen U V)} {G : Set ((E n × E n) × (E m × E m))}
    (hk : Pattern A C k) (hg : twist n m '' smoothWavefrontSet T ⊆ G)
    (hs : Separated A C G) {x ξ} (h : KernelAction.Transmitted k T x ξ) : False := by
  obtain ⟨y,η,⟨_,_,hw⟩,ht⟩ := h
  obtain ⟨p,q,hp,hq,_,e,_⟩ := hk x y ξ (-η) hw
  rw [map_neg] at e
  obtain ⟨ha,hc,hr⟩ := hs _ (hg ⟨(y,η),ht,rfl⟩)
  change (splitCoords n m η).1 ≠ 0 at ha
  change -(splitCoords n m η).2 ≠ 0 at hc
  have ep : p.1 = (splitCoords n m η).1 :=
    neg_injective (hp.1.symm.trans (congrArg Prod.fst e))
  have eq : q.1 = -(splitCoords n m η).2 := congrArg Prod.snd e
  obtain ⟨hx,hm⟩ := hp.2 (ep.symm ▸ ha)
  have hi := (hq.2 (eq.symm ▸ hc)).2
  change (splitCoords n m x).1 = (splitCoords n m y).1 at hx
  change ((splitCoords n m x).1,p.1) ∈ kernelMicrosupport A at hm
  rw [hx,ep] at hm
  rw [eq] at hi
  exact hi.2.2 (hr hm)

theorem separation_conditional (diag : Diagonal.Expected.containment)
    (action : KernelAction.Expected.kernelAction) : Expected.separation := by
  intro n m U V A T C G ha hc hg hs
  obtain ⟨a,c,k,pa,pc,pk,hk,pat,uk⟩ := ends diag ha hc
  obtain ⟨t,ht,ut,wt⟩ := (action k hk).2.1 (both pat) T
  have he : smoothWavefrontSet t = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨x,ξ⟩ hw
    exact impossible pat hg hs (wt x ξ hw)
  refine ⟨t,⟨a,c,k,pa,pc,pk,hk,ht⟩,?_,he,?_⟩
  · rintro s ⟨a',c',k',pa',pc',pk',_,ht'⟩
    rw [uk _ _ _ pa' pc' pk'] at ht'
    exact ut _ ht'
  · exact (JointAnalysis.AN11.singularProjection t).symm.trans
      ((congrArg (Set.image Prod.fst) he).trans (Set.image_empty _))

theorem phaseSeparation_conditional (diag : Diagonal.Expected.containment)
    (action : KernelAction.Expected.kernelAction) : Expected.phaseSeparation := by
  intro n m N U V A C G Ω φ r a ha hc hs ho hp hl hb hg T ht
  refine separation_conditional diag action A T C G ha hc ?_ hs
  obtain ⟨K,_,hu,hw⟩ := phaseWavefront.2 ho hp hl hb
  rw [hu T ht]
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨q,hq,e,hd⟩ := hw hp
  have h := hg q hq p.2 hd
  rw [e] at h
  exact h

end JointExpansions.AN19.GraphSeparation

theorem _root_.«JointExpansions».«AN19».«GraphSeparation».«phaseSeparation» : _root_.«JointExpansions».«AN19».«GraphSeparation».«Expected».«phaseSeparation» :=
  @_root_.«JointExpansions».«AN19».«GraphSeparation».«phaseSeparation_conditional» (@_root_.«JointExpansions».«AN19».«Diagonal».«containment») (@_root_.«JointExpansions».«AN19».«KernelAction».«kernelAction»)
theorem _root_.«JointExpansions».«AN19».«GraphSeparation».«separation» : _root_.«JointExpansions».«AN19».«GraphSeparation».«Expected».«separation» :=
  @_root_.«JointExpansions».«AN19».«GraphSeparation».«separation_conditional» (@_root_.«JointExpansions».«AN19».«Diagonal».«containment») (@_root_.«JointExpansions».«AN19».«KernelAction».«kernelAction»)
