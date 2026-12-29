import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphMatchRemainder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FioLimits
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingDecay
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase

noncomputable section
open Filter Topology MeasureTheory Set
open scoped ContDiff
namespace JointExpansions.AN19.GraphMatchRemainder
open GraphMatchData FioLimits

variable {n N M : ℕ} {P : Global n N} {Q : Global n M}
  {α : E N → ℂ} {β : E M → ℂ}

abbrev Test (n : ℕ) := TestSpace (n := n) ⊤
abbrev Operator (n : ℕ) := FioLimits.Op (n := n) (m := n) ⊤ ⊤

def eps (j : ℕ) := ((2 : ℝ)^j)⁻¹
lemma eps_pos (j : ℕ) : 0 < eps j := by unfold eps; positivity
lemma eps_limit : Tendsto eps atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall eps_pos⟩
  unfold eps
  simpa [eps, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)

def compose (a b : E n × E n → ℂ) (z : E n × E n) :=
  ∫ y, a (z.1,y) * b (y,z.2)

lemma compact_cut (P : Global n N) (α : E N → ℂ) (r : ℝ) :
    HasCompactSupport (cut P α r) := by
  obtain ⟨X,Y,hx,_,hy,_,hs⟩ := P.properSupport
  exact (hx.prod hy).of_isClosed_subset (isClosed_tsupport _) (cut_support P hx hy hs α r)

lemma compose_test {a b : E n × E n → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hc : HasCompactSupport b)
    (v u : Test n) :
    (∫ z, compose a b z * productTest v u z) =
    ∫ x, v x * ∫ y, a (x,y) * ∫ w, b (y,w) * u w := by
  let f := fun p : (E n × E n) × E n =>
    a (p.1.1,p.2) * b (p.2,p.1.2) * productTest v u p.1
  have hf : Continuous f := by
    have ht := (productTest v u).contDiff.continuous
    unfold f
    fun_prop
  have hs : HasCompactSupport f := by
    apply ((productTest v u).hasCompactSupport.isCompact.prod
      (hc.isCompact.image continuous_fst)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (((productTest v u).hasCompactSupport.isCompact.prod
      (hc.isCompact.image continuous_fst)).isClosed)
    intro p hp
    change a _ * b (p.2,p.1.2) * productTest v u p.1 ≠ 0 at hp
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul hp),
      (p.2,p.1.2), subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp)), rfl⟩
  have hi : Integrable (fun z => ∫ y, f (z,y)) (volume.prod volume) :=
    (hf.integrable_of_hasCompactSupport (μ := (volume.prod volume).prod volume) hs).integral_prod_left
  simp_rw [compose, ← integral_mul_const]
  change (∫ z, (∫ y, f (z,y)) ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  have hi' : Integrable (fun p : E n × E n => f ((x,p.2),p.1)) (volume.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    apply hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro p hp
    apply subset_tsupport
    change a _ * b p * productTest v u _ ≠ 0 at hp
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  rw [← integral_prod_symm _ hi', integral_prod _ hi', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  change a (x,y) * b (y,w) * (v x * u w) = _
  ring

def full (P : Global n N) (Q : Global n M) (α : E N → ℂ) (β : E M → ℂ) (j : ℕ) :=
  compose (cut P α (eps j)) (cut Q β (eps j))

theorem full_limit (ha : FrequencyCutoff α) (hb : FrequencyCutoff β)
    (T : Operator n) (ht : ∀ v u, pair v (T u) = phaseAction Q.K u v)
    (u v : Test n) :
    Tendsto (fun j => ∫ z, full P Q α β j z * productTest v u z)
      atTop (𝓝 (phaseAction P.K (T u) v)) := by
  obtain ⟨A,B,h⟩ := limits.1 P
  obtain ⟨C,D,k⟩ := limits.1 Q
  obtain ⟨S,R,hS⟩ := h α ha
  obtain ⟨F,G,hF⟩ := k β hb
  obtain ⟨K,hK,_⟩ := limits.2 hS hF
  have he : T u = C u := pair_ext fun w => (ht w u).trans (hF.action w u).symm
  rw [he, ← (hK v u).1]
  apply ((hK v u).2.comp (eps_limit.prodMk eps_limit)).congr'
  filter_upwards with j
  rw [full, compose_test (cut_smooth P ha (eps_pos j)).continuous
    (cut_smooth Q hb (eps_pos j)).continuous (compact_cut Q β _)]
  simp only [Function.comp_apply, pair, hS.eval _ (eps_pos j), hF.eval _ (eps_pos j)]

open MatchingDecay

def patch (P : Global n N) (Q : Global n M) : MatchingDecay.Patch n n n N M where
  U := rectangle (n := n) (m := n) ⊤ ⊤
  V := rectangle (n := n) (m := n) ⊤ ⊤
  Ω := P.Ω
  Λ := Q.Ω
  φ := P.φ
  ψ := Q.φ
  uOpen := (rectangle _ _).isOpen
  vOpen := (rectangle _ _).isOpen
  sub₁ := P.rep.1
  sub₂ := Q.rep.1
  phase₁ := P.rep.2.1
  phase₂ := Q.rep.2.1

abbrev Pt (n N M : ℕ) := MatchingDecay.Point n n n N M
def normalizedBlock (p : Pt n N M) : Matching.Block N M n :=
  (p.1 • p.2.2.2.1, (1-p.1) • p.2.2.2.2, p.2.2.1)
def direction (d : Data P Q) (p : Pt n N M) :=
  (p.2.1, d.L.symm (Matching.encode 0 (normalizedBlock p)))

lemma direction_continuous (d : Data P Q) : Continuous (direction d) := by
  unfold direction normalizedBlock Matching.encode Matching.radius
  fun_prop

lemma scale_active (P : Global n N) {q}
    (h : q ∈ criticalSet P.Ω P.φ ∩ phaseEssentialSupport P.a) {r : ℝ} (hr : 0 < r) :
    (q.1,r • q.2) ∈ criticalSet P.Ω P.φ ∩ phaseEssentialSupport P.a := by
  have H := P.rep.2.1.1
  have hv := (H.1.2 q h.1.1).2 r hr
  refine ⟨⟨hv,fun j => ?_⟩,smul_ne_zero hr.ne' h.2.1,?_⟩
  · let L := dil (E n × E n) N r
    have e : P.φ ∘ L =ᶠ[𝓝 q] r • P.φ := by
      filter_upwards [H.1.1.mem_nhds h.1.1] with p hp
      exact H.2.2 p hp r hr
    have diff (p) (hp : p ∈ P.Ω) := ((H.2.1.contDiffAt
      (H.1.1.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have eq := ((diff (L q) hv).comp q L.hasFDerivAt).unique
      (((diff q h.1.1).const_smul r).congr_of_eventuallyEq e)
    let v : (E n × E n) × E N := (0,EuclideanSpace.single j 1)
    have he : fderiv ℝ P.φ (L q) (L v) = r • fderiv ℝ P.φ q v :=
      DFunLike.congr_fun eq v
    rw [show L v = r • v by simp [v,L,dil,Prod.smul_mk], map_smul,
      show fderiv ℝ P.φ q v = 0 from h.1.2 j, smul_zero] at he
    exact (smul_eq_zero.mp he).resolve_left hr.ne'
  · rintro ⟨V,hV,hq,hb⟩
    apply h.2.2
    refine ⟨V,hV,?_,hb⟩
    simpa [inv_smul_smul₀ hr.ne'] using (hV.2 _ hq).2 r⁻¹ (inv_pos.mpr hr)

lemma scale_middle (P : Global n N) (f : E n → E n × E n) (hf : Continuous f)
    (y : E n) (θ : E N) (h : (f y,θ) ∈ P.Ω) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fun t => P.φ (f t,r • θ)) y =
    r • fderiv ℝ (fun t => P.φ (f t,θ)) y := by
  have H := P.rep.2.1.1
  have e : (fun t => P.φ (f t,r • θ)) =ᶠ[𝓝 y] r • fun t => P.φ (f t,θ) := by
    filter_upwards [((hf.prodMk continuous_const).tendsto y).eventually
      (H.1.1.mem_nhds h)] with t ht
    exact H.2.2 (f t,θ) ht r hr
  rw [e.fderiv_eq, fderiv_const_smul_field]
  rfl

lemma mask_one (d : Data P Q) {K : Set (Pt n N M)}
    (hk : localized (patch P Q) K) {p} (hp : p ∈ K)
    (hm : isMatch (patch P Q) p)
    (ha : left p ∈ phaseEssentialSupport P.a)
    (hb : right p ∈ phaseEssentialSupport Q.a) :
    ∀ᶠ t in 𝓝 p, d.ψ (direction d t) = 1 := by
  obtain ⟨a,b⟩ := interior_scale hk hp hm.2.2 (fun _ => hm.1) (fun _ => hm.2.1)
  have H : activeMatch P Q p.2.1 (normalizedBlock p) := by
    refine ⟨scale_active P ⟨hm.1,ha⟩ a,scale_active Q ⟨hm.2.1,hb⟩ b,?_⟩
    unfold normalizedBlock
    dsimp only
    rw [scale_middle P (fun t => (p.2.1.1,t)) (by fun_prop) _ _ hm.1.1 a,
        scale_middle Q (fun t => (t,p.2.1.2)) (by fun_prop) _ _ hm.2.1.1 b]
    exact eq_neg_of_add_eq_zero_left hm.2.2
  exact ((direction_continuous d).tendsto p).eventually (d.one _ _ H)

lemma slope_legs (P : Global n N) {q}
    (h : q ∈ criticalSet P.Ω P.φ) (hs : 0 < slope P q) :
    fderiv ℝ (fun x => P.φ ((x,q.1.2),q.2)) q.1.1 ≠ 0 ∧
    fderiv ℝ (fun y => P.φ ((q.1.1,y),q.2)) q.1.2 ≠ 0 := by
  have hd := ((P.rep.2.1.1.2.1.contDiffAt
    (P.rep.2.1.1.1.1.mem_nhds h.1)).differentiableAt (by simp)).hasFDerivAt
  have hz (t : E N) : fderiv ℝ P.φ q (0,t) = 0 := by
    let l := (fderiv ℝ P.φ q).comp (ContinuousLinearMap.inr ℝ _ _)
    have e : l = 0 := by
      ext z
      have hz : ∑ j, z j • (EuclideanSpace.single j (1 : ℝ) : E N) = z := by
        simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
          (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr z
      have he (j) : l (EuclideanSpace.single j 1) = 0 := h.2 j
      rw [← hz, map_sum]
      simp only [map_smul, he, smul_zero, Finset.sum_const_zero, zero_apply]
    exact DFunLike.congr_fun e t
  rw [FioLimits.slope,lt_min_iff,norm_pos_iff,norm_pos_iff] at hs
  constructor
  · intro e
    apply hs.1
    have H := hd.comp q.1.1 ((hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1.1 q.1.2).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1.1))
    apply ContinuousLinearMap.ext; rintro ⟨x,t⟩
    have hx : fderiv ℝ P.φ q ((x,0),0) = 0 := DFunLike.congr_fun (H.fderiv.symm.trans e) x
    change fderiv ℝ P.φ q ((x,0),t) = 0
    simpa using (map_add (fderiv ℝ P.φ q) ((x,0),0) (0,t)).trans (by rw [hx,hz,add_zero])
  · intro e
    apply hs.2
    have H := hd.comp q.1.2 ((hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1.1 q.1.2).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1.2))
    apply ContinuousLinearMap.ext; rintro ⟨y,t⟩
    have hy : fderiv ℝ P.φ q ((0,y),0) = 0 := DFunLike.congr_fun (H.fderiv.symm.trans e) y
    change fderiv ℝ P.φ q ((0,y),t) = 0
    simpa using (map_add (fderiv ℝ P.φ q) ((0,y),0) (0,t)).trans (by rw [hy,hz,add_zero])

def live (P : Global n N) (Q : Global n M) (p : Pt n N M) :=
  left p ∈ phaseEssentialSupport P.a ∧ right p ∈ phaseEssentialSupport Q.a

lemma essential_closed {q} (P : Global n N) (hq : q ∈ P.Ω)
    (h : q ∈ closure (phaseEssentialSupport P.a)) : q ∈ phaseEssentialSupport P.a := by
  refine ⟨(P.rep.2.1.1.1.2 _ hq).1,?_⟩
  rintro ⟨V,hV,hq,hb⟩
  obtain ⟨p,hp,hp'⟩ := mem_closure_iff.mp h V hV.1 hq
  exact hp'.2 ⟨V,hV,hp,hb⟩

lemma live_closed {p : Pt n N M} (hv : valid (patch P Q) p)
    (h : p ∈ closure {q | live P Q q}) : live P Q p := by
  have hl : Continuous (left : Pt n N M → _) := by unfold left; fun_prop
  have hr : Continuous (right : Pt n N M → _) := by unfold right; fun_prop
  exact ⟨essential_closed P hv.1 (closure_minimal (s := {q | live P Q q})
      (t := left ⁻¹' closure (phaseEssentialSupport P.a))
      (fun _ h => subset_closure h.1) (isClosed_closure.preimage hl) h),
    essential_closed Q hv.2 (closure_minimal (s := {q | live P Q q})
      (t := right ⁻¹' closure (phaseEssentialSupport Q.a))
      (fun _ h => subset_closure h.2) (isClosed_closure.preimage hr) h)⟩

lemma cutoff_around {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {A B : Set X} (ha : IsCompact A) (hb : B ∈ 𝓝ˢ A) :
    ∃ b : X → ℂ, ContDiff ℝ ∞ b ∧ tsupport b ⊆ B ∧
      ∀ x ∈ A, ∀ᶠ t in 𝓝 x, b t = 1 := by
  obtain ⟨W,hW,hsW,hw⟩ := ha.exists_isOpen_closure_subset hb
  obtain ⟨V,hV,hsV,hv⟩ := ha.exists_isOpen_closure_subset
    (mem_nhdsSet_iff_forall.mpr fun p hp => hW.mem_nhds (hsW hp))
  obtain ⟨b,hb,_,he,hb'⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW
    isClosed_closure hv
  refine ⟨Complex.ofRealCLM ∘ b,Complex.ofRealCLM.contDiff.comp hb,?_,?_⟩
  · apply Subset.trans _ hw
    rw [← he]
    exact closure_mono fun z hz e => hz (by simp [show b z = 0 from e])
  · intro x hx
    filter_upwards [hV.mem_nhds (hsV hx)] with t ht
    simp [(hb' t).mp (subset_closure ht)]

lemma localize_live {K : Set (Pt n N M)} (hk : IsCompact K)
    (hv : ∀ p ∈ K, p.1 ∈ Icc (0:ℝ) 1 ∧ valid (patch P Q) p) :
    ∃ b : Pt n N M → ℂ, ContDiff ℝ ∞ b ∧ localized (patch P Q) (K ∩ tsupport b) ∧
      ∀ p ∈ K, live P Q p → ∀ᶠ t in 𝓝 p, b t = 1 := by
  let A := K ∩ closure {p | live P Q p}
  let B := {p : Pt n N M | 0 < FioLimits.slope P (left p) ∧ 0 < FioLimits.slope Q (right p)}
  have hB : B ∈ 𝓝ˢ A := by
    apply mem_nhdsSet_iff_forall.mpr
    intro p hp
    have h := (hv p hp.1).2
    have hl := live_closed h hp.2
    have l := ((slopeContinuous P).continuousAt (P.rep.2.1.1.1.1.mem_nhds h.1)).comp
      (f := left) (x := p) (by unfold left; fun_prop)
    have r := ((slopeContinuous Q).continuousAt (Q.rep.2.1.1.1.1.mem_nhds h.2)).comp
      (f := right) (x := p) (by unfold right; fun_prop)
    exact inter_mem (l (lt_mem_nhds (slopePositive P ⟨h.1,hl.1⟩)))
      (r (lt_mem_nhds (slopePositive Q ⟨h.2,hl.2⟩)))
  obtain ⟨b,hb,hs,he⟩ := cutoff_around (hk.inter_right isClosed_closure) hB
  refine ⟨b,hb,⟨hk.inter_right (isClosed_tsupport _),?_⟩,
    fun p hp hl => he p ⟨hp,subset_closure hl⟩⟩
  intro p hp
  exact ⟨(hv p hp.1).1,(hv p hp.1).2,fun h => (slope_legs P h (hs hp.2).1).2,
    fun h => (slope_legs Q h (hs hp.2).2).1⟩

lemma separate_matches (P : Global n N) (Q : Global n M) (χ : Pt n N M → ℂ)
    (hk : IsCompact (region χ)) (hv : ∀ p ∈ region χ, valid (patch P Q) p)
    (hn : ∀ p ∈ region χ, live P Q p → ¬ isMatch (patch P Q) p) :
    ∃ b : Pt n N M → ℂ, ContDiff ℝ ∞ b ∧
      localized (patch P Q) (region (χ * b)) ∧
      (∀ p ∈ region (χ * b), ¬ isMatch (patch P Q) p) ∧
      ∀ p ∈ region (χ * (1-b)), ¬ live P Q p := by
  obtain ⟨b,hb,hl,he⟩ := localize_live hk (fun p hp => ⟨hp.2,hv p hp⟩)
  let A := region χ ∩ closure {p | live P Q p}
  let B := {p ∈ region χ ∩ tsupport b | isMatch (patch P Q) p}
  have hB : Bᶜ ∈ 𝓝ˢ A := by
    apply mem_nhdsSet_iff_forall.mpr
    intro p hp
    exact (compact_matches hl).isClosed.isOpen_compl.mem_nhds
      (show p ∉ B from fun h => hn p hp.1 (live_closed (hv p hp.1) hp.2) h.2)
  obtain ⟨c,hc,hs,hc1⟩ := cutoff_around (hk.inter_right isClosed_closure) hB
  have sub : region (χ * (b*c)) ⊆ (region χ ∩ tsupport b) ∩ tsupport c := by
    have H : tsupport (χ * (b*c)) ⊆ (tsupport χ ∩ tsupport b) ∩ tsupport c := by
      apply closure_minimal _ (((isClosed_tsupport _).inter (isClosed_tsupport _)).inter
        (isClosed_tsupport _))
      intro p hp
      change χ p * (b p * c p) ≠ 0 at hp
      exact ⟨⟨subset_tsupport _ (left_ne_zero_of_mul hp),
        subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hp))⟩,
        subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hp))⟩
    intro p hp
    exact ⟨⟨⟨(H hp.1).1.1,hp.2⟩,(H hp.1).1.2⟩,(H hp.1).2⟩
  refine ⟨b*c,hb.mul hc,⟨hl.1.of_isClosed_subset
    ((isClosed_tsupport _).inter (isClosed_Icc.preimage continuous_fst))
    (fun p h => (sub h).1),fun p h => hl.2 p (sub h).1⟩,
    fun p h m => hs (sub h).2 ⟨(sub h).1,m⟩,?_⟩
  intro p hp h
  have hχ : p ∈ region χ := ⟨closure_mono (s := Function.support (χ * (1-b*c)))
    (t := Function.support χ) (by intro x hx e; apply hx; simp [e]) hp.1,hp.2⟩
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hp.1
  filter_upwards [he p hχ h,hc1 p ⟨hχ,subset_closure h⟩] with t ht ht'
  simp [ht,ht']

def squares (k : ℕ) := Finset.range k ×ˢ Finset.range k

lemma squares_limit : Tendsto squares atTop atTop := by
  refine tendsto_finsetProd_atTop.comp (show Tendsto (fun k : ℕ => (Finset.range k, Finset.range k)) atTop atTop from ?_)
  rw [← prod_atTop_atTop_eq]
  exact tendsto_finset_range.prodMk tendsto_finset_range

def SmoothWeak (f : ℕ → E n × E n → ℂ) :=
  ∃ g : E n × E n → ℂ, ContDiff ℝ ∞ g ∧ ∀ u v : Test n,
    Tendsto (fun k => ∫ z, f k z * productTest v u z) atTop
      (𝓝 (∫ z, g z * productTest v u z))

lemma rectangular_limit (f : ℕ × ℕ → E n × E n → ℂ)
    (hc : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∃ B : ℕ × ℕ → ℝ, Summable B ∧ ∀ i z, ‖f i z‖ ≤ B i)
    (hg : ContDiff ℝ ∞ (fun z => ∑' i, f i z)) :
    SmoothWeak (fun k z => ∑ i ∈ squares k, f i z) := by
  obtain ⟨B,hB,h⟩ := hb
  refine ⟨_,hg,fun u v => ?_⟩
  have ht := (productTest v u).contDiff.continuous
  have hi := ht.integrable_of_hasCompactSupport (μ := volume) (productTest v u).hasCompactSupport
  apply tendsto_integral_of_dominated_convergence
    (fun z => (∑' i, B i) * ‖productTest v u z‖) _
    (hi.norm.const_mul _) 
  · intro k
    filter_upwards with z
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i z).trans
      (hB.sum_le_tsum _ (fun i _ => (norm_nonneg _).trans (h i z))))
  · filter_upwards with z
    exact (((Summable.of_norm_bounded hB (fun i => h i z)).hasSum.comp
      squares_limit).mul tendsto_const_nhds)
  · intro k
    exact ((continuous_finsetSum _ fun i _ => (hc i).continuous).mul ht).aestronglyMeasurable

lemma decay_limit (P : Global n N) (Q : Global n M) {χ : Pt n N M → ℂ}
    (hc : ContDiff ℝ ∞ χ) (hl : localized (patch P Q) (region χ))
    (hn : ∀ p ∈ region χ, ¬ isMatch (patch P Q) p) :
    SmoothWeak (fun k z => ∑ i ∈ squares k, shell (patch P Q) P.a Q.a χ i z) := by
  obtain ⟨hs,_,hB,hg⟩ := decay (patch P Q) _ _ P.a Q.a P.rep.2.2.2.1.1 Q.rep.2.2.2.1.1
    χ hc hl hn
  apply rectangular_limit _ hs _ hg
  obtain ⟨B,hb,h⟩ := hB 0
  exact ⟨B,hb,fun i z => by simpa using h i z⟩

lemma mask_smooth (d : Data P Q) {p : Pt n N M} (hv : valid (patch P Q) p) :
    ContDiffAt ℝ ∞ (fun t => d.ψ (direction d t)) p := by
  have hl : p.2.2.2.1 ≠ 0 := (P.rep.2.1.1.1.2 _ hv.1).1
  have hr : p.2.2.2.2 ≠ 0 := (Q.rep.2.1.1.1.2 _ hv.2).1
  have h : (normalizedBlock p).1 ≠ 0 ∨ (normalizedBlock p).2.1 ≠ 0 := by
    by_cases a : p.1 = 0
    · exact Or.inr (smul_ne_zero (by simp [a]) hr)
    · exact Or.inl (smul_ne_zero a hl)
  have hn : (direction d p).2 ≠ 0 := by
    intro e
    have H : Matching.encode 0 (normalizedBlock p) = 0 := d.L.symm.map_eq_zero_iff.mp e
    exact h.elim (fun l => l (congrArg Prod.fst H))
      (fun r => r (congrArg (fun q => q.2.1) H))
  have hs : ContDiffAt ℝ ∞ Matching.radius (normalizedBlock p) := by
    refine ((contDiffAt_fst.norm_sq ℝ).add (contDiffAt_snd.fst.norm_sq ℝ)).sqrt ?_
    dsimp
    rcases h with h|h <;> positivity
  have hb : ContDiff ℝ ∞ (normalizedBlock : Pt n N M → _) := by
    unfold normalizedBlock
    fun_prop
  have he : ContDiffAt ℝ ∞ (fun t => Matching.encode 0 (normalizedBlock t)) p :=
    hb.contDiffAt.fst.prodMk (hb.contDiffAt.snd.fst.prodMk
      ((hs.comp p hb.contDiffAt).smul (hb.contDiffAt.snd.snd.sub contDiffAt_const)))
  exact (d.smooth.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hn)).comp
    p (contDiffAt_snd.fst.prodMk (d.L.symm.contDiff.contDiffAt.comp p he))

def complement (d : Data P Q) (w : Pt n N M → ℂ) (p : Pt n N M) :=
  w p * (1 - d.ψ (direction d p))

lemma complement_split (d : Data P Q) {w : Pt n N M → ℂ} (hw : ContDiff ℝ ∞ w)
    (hk : HasCompactSupport w) (hv : ∀ p ∈ tsupport w, valid (patch P Q) p) :
    ∃ b : Pt n N M → ℂ, ContDiff ℝ ∞ b ∧
      SmoothWeak (fun k z => ∑ i ∈ squares k,
        shell (patch P Q) P.a Q.a (complement d w * b) i z) ∧
      (∀ p ∈ region (complement d w * (1-b)), ¬ live P Q p) ∧
      ContDiff ℝ ∞ (complement d w) := by
  have hs : tsupport (complement d w) ⊆ tsupport w := by
    apply closure_mono
    intro p hp e
    apply hp
    simp [complement,e]
  have hc : ContDiff ℝ ∞ (complement d w) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ tsupport w
    · exact hw.contDiffAt.mul (contDiffAt_const.sub (mask_smooth d (hv p hp)))
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hs h)))
  have hn (p) (hp : p ∈ region (complement d w)) (hl : live P Q p)
      (hm : isMatch (patch P Q) p) : False := by
    have h : localized (patch P Q) {p} := by
      refine ⟨isCompact_singleton,?_⟩
      rintro q rfl'
      obtain rfl := mem_singleton_iff.mp rfl'
      exact ⟨hp.2,hv _ (hs hp.1),fun h => (P.legs _ ⟨h,hl.1⟩).2,fun h => (Q.legs _ ⟨h,hl.2⟩).1⟩
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hp.1
    filter_upwards [mask_one d h (mem_singleton _) hm hl.1 hl.2] with t ht
    simp [complement,ht]
  obtain ⟨b,hb,hL,hN,hr⟩ := separate_matches P Q (complement d w)
    ((hk.isCompact.of_isClosed_subset (isClosed_tsupport _) hs).inter_right
      (isClosed_Icc.preimage continuous_fst)) (fun p h => hv p (hs h.1)) hn
  exact ⟨b,hb,decay_limit P Q (hc.mul hb) hL hN,hr,hc⟩

open Shells
open private delta delta_annular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

lemma annular_profile (P : Global n N) (Q : Global n M)
    (ha : annular α) (hb : annular β) :
    ∃ w : Pt n N M → ℂ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∀ p ∈ tsupport w, valid (patch P Q) p) ∧
      ∀ (p : Pt n N M), p.1 ∈ Icc (0:ℝ) 1 → ∀ r s : ℝ, 0 < r → 0 < s →
        w p * P.a ((left p).1,r • (left p).2) * Q.a ((right p).1,s • (right p).2) =
        shellWeight P α r (left p) * shellWeight Q β s (right p) := by
  obtain ⟨X,hX,hx,he⟩ := commonShell P ha
  obtain ⟨Y,hY,hy,hf⟩ := commonShell Q hb
  let F : ℝ × BaseFreq n n N × BaseFreq n n M → Pt n N M :=
    fun p => (p.1,(p.2.1.1.1,p.2.2.1.2),p.2.1.1.2,p.2.1.2,p.2.2.2)
  let A := (F '' (Icc (0:ℝ) 1 ×ˢ X ×ˢ Y)) ∩
    (left ⁻¹' X ∩ right ⁻¹' Y)
  have hk : IsCompact A := ((isCompact_Icc.prod (hx.prod hy)).image
    (show Continuous F by unfold F; fun_prop)).inter_right
      ((hx.isClosed.preimage (by unfold left; fun_prop)).inter
        (hy.isClosed.preimage (by unfold right; fun_prop)))
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  have hn : domain (patch P Q) ∩ Metric.closedBall 0 (D+1) ∈ 𝓝ˢ A := by
    apply mem_nhdsSet_iff_forall.mpr
    intro p hp
    apply inter_mem ((domain_open _).mem_nhds (show valid (patch P Q) p from
      ⟨hX hp.2.1,hY hp.2.2⟩))
    apply Metric.closedBall_mem_nhds_of_mem
    rw [Metric.mem_ball,dist_zero_right]
    exact (hD p hp).trans_lt (lt_add_one D)
  obtain ⟨b,hb',hs,h1⟩ := cutoff_around hk hn
  let w : Pt n N M → ℂ := fun p => b p * (α (left p).2 * β (right p).2)
  have sub : tsupport w ⊆ tsupport b := by
    apply closure_mono
    intro p h e
    apply h
    simp [w,e]
  refine ⟨w,hb'.mul ((ha.1.comp (by unfold left; fun_prop)).mul
    (hb.1.comp (by unfold right; fun_prop))),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (fun _ h => (hs (sub h)).2),fun _ h => (hs (sub h)).1,?_⟩
  intro p hp r s hr hS
  calc
    _ = b p * (shellWeight P α r (left p) * shellWeight Q β s (right p)) := by
      unfold w shellWeight
      ring
    _ = _ := by
      by_cases h : shellWeight P α r (left p) * shellWeight Q β s (right p) = 0
      · rw [h,mul_zero]
      have l := he r hr (subset_tsupport _ (left_ne_zero_of_mul h))
      have t := hf s hS (subset_tsupport _ (right_ne_zero_of_mul h))
      have hA : p ∈ A := ⟨⟨(p.1,left p,right p),⟨hp,l,t⟩,rfl⟩,l,t⟩
      rw [(h1 p hA).self_of_nhds,one_mul]

def blockAt (i : ℕ × ℕ) (h : Fiber n N M) : Matching.Block N M n :=
  (R i • h.2.1,S i • h.2.2,h.1)

lemma encode_ratio (d : Data P Q) (i : ℕ × ℕ) (z : Base n n) (h : Fiber n N M) :
    d.L.symm (Matching.encode 0 (blockAt i h)) =
      rate i • (direction d (ratio i,z,h)).2 := by
  have hr := zero_lt_one.trans_le (rate1 i)
  have e : rate i * ratio i = R i := by
    unfold ratio
    field_simp
  have e' : rate i * (1-ratio i) = S i := by rw [mul_sub,mul_one,e,rate]; ring
  have H (a : E N) (b : E M) :
      Matching.radius (rate i • a,rate i • b,h.1) = rate i * Matching.radius (a,b,h.1) := by
    simp only [Matching.radius,norm_smul,Real.norm_of_nonneg hr.le,mul_pow,← mul_add,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  unfold direction
  dsimp only
  rw [← map_smul]
  apply congrArg d.L.symm
  have l : R i • h.2.1 = rate i • (ratio i • h.2.1) := by rw [smul_smul,e]
  have r : S i • h.2.2 = rate i • ((1-ratio i) • h.2.2) := by rw [smul_smul,e']
  simp only [blockAt,l,r,normalizedBlock,Matching.encode,H,Prod.smul_mk,mul_smul]

lemma large_frequency_cutoff (N : ℕ) (D : ℝ) :
    ∃ α : E N → ℂ, FrequencyCutoff α ∧ ∀ θ, delta α θ ≠ 0 → D < ‖θ‖ := by
  let c : ContDiffBump (0 : E N) := ⟨|D|+1,|D|+2,by positivity,by linarith⟩
  refine ⟨Complex.ofRealCLM ∘ c,⟨Complex.ofRealCLM.contDiff.comp c.contDiff,
    c.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM),?_⟩,?_⟩
  · filter_upwards [c.eventuallyEq_one] with x hx
    simp [show c x = 1 from hx]
  intro θ h
  by_contra! e
  have ht (x : E N) (hx : ‖x‖ ≤ D) : c x = 1 := by
    apply c.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx.trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
  have hz : ‖(2:ℝ)⁻¹ • θ‖ ≤ D := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [norm_nonneg θ]
  apply h
  simp [delta, ht _ e, ht _ hz]

lemma cutoff_stable (d : Data P Q) :
    ∃ α : E N → ℂ, FrequencyCutoff α ∧
      ∀ (i : ℕ × ℕ) (z : Base n n) (h : Fiber n N M), delta α h.2.1 ≠ 0 →
        let t := d.L.symm (Matching.encode 0 (blockAt i h))
        d.χ t * d.ψ (z,t) = d.ψ (direction d (ratio i,z,h)) := by
  obtain ⟨D,hD⟩ := d.cutoff.2.2
  obtain ⟨α,ha,he⟩ := large_frequency_cutoff N (‖d.L.toContinuousLinearMap‖ * D)
  refine ⟨α,ha,fun i z h hn => ?_⟩
  let t := d.L.symm (Matching.encode 0 (blockAt i h))
  have ht : D < ‖t‖ := by
    by_contra! ht
    apply (he _ hn).not_ge
    calc
      ‖h.2.1‖ ≤ ‖R i • h.2.1‖ := by
        rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans (r1 i))]
        exact le_mul_of_one_le_left (norm_nonneg _) (r1 i)
      _ ≤ ‖Matching.encode 0 (blockAt i h)‖ := norm_fst_le (Matching.encode 0 (blockAt i h))
      _ = ‖d.L t‖ := by simp [t]
      _ ≤ ‖d.L.toContinuousLinearMap‖ * ‖t‖ := d.L.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  dsimp only
  rw [hD _ ht,one_mul,encode_ratio]
  exact d.hom (direction d (ratio i,z,h)) _ (zero_lt_one.trans_le (rate1 i))

def highIntegrand (d : Data P Q) (α : E N → ℂ) (β : E M → ℂ)
    (i : ℕ × ℕ) (z : Base n n) (h : Fiber n N M) :=
  let u := blockAt i h
  let t := d.L.symm (Matching.encode 0 u)
  let l := ((z.1,h.1),u.1)
  let r := ((h.1,z.2),u.2.1)
  Complex.exp (Complex.I * (↑(P.φ l) + ↑(Q.φ r))) *
    ((P.a l * delta α h.2.1) * (Q.a r * delta β h.2.2)) * (1 - d.χ t * d.ψ (z,t))

def highPiece (d : Data P Q) (α : E N → ℂ) (β : E M → ℂ)
    (i : ℕ × ℕ) (z : Base n n) :=
  (phaseFactor (n+n) N * phaseFactor (n+n) M * ↑(R i ^ N * S i ^ M)) *
    ∫ h, highIntegrand d α β i z h

def HighSplit (d : Data P Q) (α : E N → ℂ) (β : E M → ℂ)
    (w : Pt n N M → ℂ) :=
  ∀ i z h, highIntegrand d α β i z h =
    let p := (ratio i,z,h)
    Complex.exp (Complex.I * ↑(rate i) * ↑(combined (patch P Q) p)) *
      (w p * P.a ((z.1,h.1),R i • h.2.1) * Q.a ((h.1,z.2),S i • h.2.2))

set_option maxHeartbeats 800000 in
theorem high_decomposition (d : Data P Q) (β : E M → ℂ) (hb : FrequencyCutoff β) :
    ∃ (α : E N → ℂ) (w b : Pt n N M → ℂ),
      FrequencyCutoff α ∧ ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∀ p ∈ tsupport w, valid (patch P Q) p) ∧ HighSplit d α β w ∧
      ContDiff ℝ ∞ b ∧
      SmoothWeak (fun k z => ∑ i ∈ squares k, shell (patch P Q) P.a Q.a (w*b) i z) ∧
      ∀ p ∈ region (w*(1-b)), ¬ live P Q p := by
  obtain ⟨α,ha,ht⟩ := cutoff_stable d
  obtain ⟨w,hw,hk,hv,he⟩ := annular_profile P Q (delta_annular ha) (delta_annular hb)
  obtain ⟨b,hb',hs,hn,hc⟩ := complement_split d hw hk hv
  have sub : tsupport (complement d w) ⊆ tsupport w := by
    apply closure_mono
    intro p hp e
    apply hp
    simp [complement,e]
  refine ⟨α,complement d w,b,ha,hc,hk.isCompact.of_isClosed_subset
    (isClosed_tsupport _) sub,fun p h => hv _ (sub h),?_,hb',hs,hn⟩
  intro i z h
  let p : Pt n N M := (ratio i,z,h)
  have eq := he p (ratio_mem i) _ _ (zero_lt_one.trans_le (r1 i)) (zero_lt_one.trans_le (s1 i))
  let A := P.a ((z.1,h.1),R i • h.2.1)
  let B := Q.a ((h.1,z.2),S i • h.2.2)
  change w p * A * B = A * delta α h.2.1 * (B * delta β h.2.2) at eq
  let t := d.L.symm (Matching.encode 0 (blockAt i h))
  let x := P.φ ((z.1,h.1),R i • h.2.1)
  let y := Q.φ ((h.1,z.2),S i • h.2.2)
  change Complex.exp (Complex.I * (↑x + ↑y)) * (A * delta α h.2.1 * (B * delta β h.2.2)) *
    (1 - d.χ t * d.ψ (z,t)) = Complex.exp (Complex.I * ↑(rate i) * ↑(combined (patch P Q) p)) *
      (w p * (1-d.ψ (direction d p)) * A * B)
  rw [← eq,show w p * (1-d.ψ (direction d p)) * A * B =
    w p * A * B * (1-d.ψ (direction d p)) by ring]
  by_cases hw' : w p * A * B = 0
  · simp [hw']
  have hw'' : w p ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hw')
  have hd : delta α h.2.1 ≠ 0 := by
    intro e
    exact hw' (by rw [eq,e,mul_zero,zero_mul])
  have ep : rate i * combined (patch P Q) p = x+y :=
    phase_identity i z h (hv _ (subset_tsupport _ hw''))
  rw [show d.χ t * d.ψ (z,t) = d.ψ (direction d p) from ht i z h hd,
    mul_assoc Complex.I,← Complex.ofReal_mul,ep,Complex.ofReal_add,mul_assoc]

section Estimates
open private jets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

def regroup (n N M : ℕ) :=
  (LinearIsometryEquiv.prodAssoc ℝ ℝ (Base n n) (Fiber n N M)).toContinuousLinearEquiv

lemma renorm_smooth (P : Global n N) (s r : ℝ) :
    ContDiff ℝ ∞ (renorm P.a s r) := by
  have h : ContDiff ℝ ∞ P.a := contDiffOn_univ.mp (P.rep.2.2.2.1.1.1.mono
    (by intro p _; exact ⟨⟨trivial,trivial⟩,trivial⟩))
  exact (h.comp (dil _ _ r).contDiff).const_smul (r ^ (-s) : ℝ)

def orders (P : Global n N) (Q : Global n M) (K : Set (Pt n N M)) (s t : ℝ) :=
  phaseBounds (rays (left '' K)) s P.a ∧ phaseBounds (rays (right '' K)) t Q.a

lemma amp_jets {K : Set (Pt n N M)} (hk : IsCompact K) (hv : ∀ p ∈ K, valid (patch P Q) p)
    {s t : ℝ} (ho : orders P Q K s t) {w : Pt n N M → ℂ} (hw : ContDiff ℝ ∞ w)
    (j : ℕ) :
    (∀ i, ContDiff ℝ ∞ (amplitude w P.a Q.a s t i)) ∧
    jets K j (amplitude w P.a Q.a s t) := by
  let l := proj₁ n n n N M
  let r := proj₂ n n n N M
  have hl (i) := (renorm_smooth P s (R i)).comp l.contDiff
  have hr (i) := (renorm_smooth Q t (S i)).comp r.contDiff
  have H₁ := rescaledJets P.rep.2.2.2.1.1 (hk.image l.continuous)
    (by rintro _ ⟨p,hp,rfl⟩; exact ⟨⟨trivial,trivial⟩,(P.rep.2.1.1.1.2 _ (hv p hp).1).1⟩)
    ho.1 r1 j
  have H₂ := rescaledJets Q.rep.2.2.2.1.1 (hk.image r.continuous)
    (by rintro _ ⟨p,hp,rfl⟩; exact ⟨⟨trivial,trivial⟩,(Q.rep.2.1.1.1.2 _ (hv p hp).2).1⟩)
    ho.2 s1 j
  exact ⟨fun i => (hw.mul (hl i)).mul (hr i),
    mulJets (fun i => hw.mul (hl i)) hr
      (mulJets (fun _ => hw) hl (fixedJets hk hw)
        (pullJets (fun i => renorm_smooth P s (R i)) H₁ l (mapsTo_image _ _)))
      (pullJets (fun i => renorm_smooth Q t (S i)) H₂ r (mapsTo_image _ _))⟩

lemma extend_combined {K : Set (Pt n N M)} (hk : IsCompact K)
    (hv : ∀ p ∈ K, valid (patch P Q) p) :
    ∃ φ : Pt n N M → ℝ, ContDiff ℝ ∞ φ ∧ ∀ p ∈ K, φ =ᶠ[𝓝 p] combined (patch P Q) := by
  have hl : Continuous (left : Pt n N M → _) := (proj₁ n n n N M).continuous
  have hr : Continuous (right : Pt n N M → _) := (proj₂ n n n N M).continuous
  obtain ⟨f,hf,he⟩ := extendedPhase P (hk.image hl)
    (image_subset_iff.mpr fun p hp => (hv p hp).1)
  obtain ⟨g,hg,ht⟩ := extendedPhase Q (hk.image hr)
    (image_subset_iff.mpr fun p hp => (hv p hp).2)
  refine ⟨fun p => p.1 * f (left p) + (1-p.1) * g (right p),
    (contDiff_fst.mul (hf.comp (proj₁ n n n N M).contDiff)).add
      ((contDiff_const.sub contDiff_fst).mul (hg.comp (proj₂ n n n N M).contDiff)),?_⟩
  intro p hp
  filter_upwards [(hl.tendsto p).eventually (he _ (mem_image_of_mem _ hp)),
    (hr.tendsto p).eventually (ht _ (mem_image_of_mem _ hp))] with q hq hq'
  rw [show f (left q) = _ from hq,show g (right q) = _ from hq']
  rfl

def normalizedIntegral (φ : Pt n N M → ℝ) (w : Pt n N M → ℂ)
    (P : Global n N) (Q : Global n M) (s t : ℝ) (i : Idx) :=
  integrate (volume : Measure (Fiber n N M))
    (waveAmp (φ ∘ regroup n N M) (rate i)
      (amplitude w P.a Q.a s t i ∘ regroup n N M)) ∘ (fun z => (ratio i,z))

lemma lower_regroup {K : Set (Pt n N M)} (hk : IsCompact K)
    {φ : Pt n N M → ℝ} (hf : ContDiff ℝ ∞ φ)
    (he : ∀ p ∈ K, φ =ᶠ[𝓝 p] combined (patch P Q)) {k : ℕ}
    (h : k = 0 ∨ ∀ p ∈ K, gradient (patch P Q) p ≠ 0) :
    Lower (regroup n N M ⁻¹' K) (φ ∘ regroup n N M) k := by
  rcases h with hz|h
  · exact Or.inl hz
  right
  let e := regroup n N M
  let L := ContinuousLinearMap.inr ℝ (ℝ × Base n n) (Fiber n N M)
  have hd := hf.comp e.contDiff
  apply (e.toHomeomorph.isCompact_preimage.mpr hk).exists_forall_le'
    (f := fun p => ‖(fderiv ℝ (φ ∘ e) p).comp L‖)
    (((hd.fderiv_right (m := ∞) (by simp)).continuous.clm_comp continuous_const).norm.continuousOn)
  intro p hp
  apply norm_pos_iff.mpr
  intro hz
  apply h (e p) hp
  let l := fun u : Fiber n N M => (p.1,u)
  have ht : Tendsto (e ∘ l) (𝓝 p.2) (𝓝 (e p)) :=
    (e.continuous.comp (continuous_const.prodMk continuous_id)).tendsto p.2
  have eq := (he (e p) hp).comp_tendsto ht
  have H := ((hd.differentiable (by simp) p).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  exact eq.fderiv_eq.symm.trans (H.trans hz)

set_option maxHeartbeats 800000 in
lemma shell_bound {w : Pt n N M → ℂ} (hw : ContDiff ℝ ∞ w)
    (hk : HasCompactSupport w) (hv : ∀ p ∈ tsupport w, valid (patch P Q) p)
    {s t : ℝ} (ho : orders P Q (tsupport w) s t) {k : ℕ}
    (h : k = 0 ∨ ∀ p ∈ tsupport w, gradient (patch P Q) p ≠ 0) (j : ℕ) :
    (∀ i, ContDiff ℝ ∞ (shell (patch P Q) P.a Q.a w i)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z,
      ‖iteratedFDeriv ℝ j (shell (patch P Q) P.a Q.a w i) z‖ ≤
        ‖factor n n n N M s t i‖ * (C * rate i ^ j * (rate i ^ k)⁻¹) := by
  let e := regroup n N M
  obtain ⟨φ,hφ,he⟩ := extend_combined hk.isCompact hv
  obtain ⟨hf,hj⟩ := amp_jets hk.isCompact hv ho hw (k+j)
  let g := fun i => amplitude w P.a Q.a s t i ∘ e
  have hg (i) : ContDiff ℝ ∞ (g i) := (hf i).comp e.contDiff
  have hs (i) : tsupport (g i) ⊆ e ⁻¹' tsupport w := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage e.continuous)
    intro p hp
    apply subset_tsupport
    intro hz
    apply hp
    simp [g,amplitude,hz]
  have hc := e.toHomeomorph.isCompact_preimage.mpr hk.isCompact
  let : (volume : Measure (Fiber n N M)).IsAddHaarMeasure := fiberHaar
  obtain ⟨C,hC,hb⟩ := parametricDecay (volume : Measure (Fiber n N M))
    (hφ.comp e.contDiff) hc (lower_regroup hk.isCompact hφ he h) rate1 j hg hs
    (pullJets hf hj e.toContinuousLinearMap (fun _ h => h))
  have hi (i) : ContDiff ℝ ∞ (normalizedIntegral φ w P Q s t i) :=
    (integrateSmooth (volume : Measure (Fiber n N M)) (waveSmooth (hφ.comp e.contDiff) (rate i) (hg i))
      (waveCompact hc (hs i) _ _)).comp (contDiff_const.prodMk contDiff_id)
  have eq (i) : shell (patch P Q) P.a Q.a w i =
      factor n n n N M s t i • normalizedIntegral φ w P Q s t i := by
    funext z
    let p := fun h : Fiber n N M => (ratio i,z,h)
    have hcancel (u v : ℝ) (hu : 1 ≤ u) :
        (↑(u ^ v : ℝ) : ℂ) * ↑(u ^ (-v) : ℝ) = 1 := by
      rw [← Complex.ofReal_mul,← Real.rpow_add (zero_lt_one.trans_le hu),add_neg_cancel,
        Real.rpow_zero,Complex.ofReal_one]
    rw [Pi.smul_apply,smul_eq_mul]
    unfold normalizedIntegral integrate shell
    dsimp only [Function.comp_apply]
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    have H : (φ ∘ regroup n N M) ((ratio i,z),y) = φ (p y) := rfl
    unfold waveAmp
    rw [H]
    change _ = _ * (_ * amplitude w P.a Q.a s t i (p y))
    by_cases hz : w (p y) = 0
    · simp only [p,ratio,rate,R,S] at hz
      simp [amplitude,p,ratio,rate,R,S,hz]
    rw [(he _ (subset_tsupport _ hz)).eq_of_nhds]
    have hl := hcancel (R i) s (r1 i)
    have hr := hcancel (S i) t (s1 i)
    unfold factor amplitude
    simp only [Complex.real_smul,left,right,p,ratio,rate,R,S]
    unfold R at hl
    unfold S at hr
    conv_lhs => rw [← one_mul (_ * _),← hl,← one_mul (_ * _),← hr]
    ring
  refine ⟨fun i => by rw [eq]; exact (hi i).const_smul (factor n n n N M s t i),C,hC,fun i z => ?_⟩
  rw [eq,iteratedFDeriv_const_smul_apply ((hi i).of_le (by simp)).contDiffAt,norm_smul]
  exact mul_le_mul_of_nonneg_left (sliceJet (show ContDiff ℝ ∞
    (integrate (volume : Measure (Fiber n N M)) (waveAmp (φ ∘ e) (rate i) (g i))) from
    integrateSmooth volume (waveSmooth (hφ.comp e.contDiff) _ (hg i))
      (waveCompact hc (hs i) _ _)) (ratio i) j z |>.trans (hb i (ratio i,z))) (norm_nonneg _)

def ordinary (P : Global n N) := phaseOrder (Module.finrank ℝ (E n × E n)) N P.order

lemma ray_orders (P : Global n N) {K : Set (BaseFreq n n N)}
    (hk : IsCompact K) (hv : K ⊆ P.Ω) :
    phaseBounds (rays K) (ordinary P) P.a ∧
    ((∀ p ∈ K, p ∉ phaseEssentialSupport P.a) → ∀ s, phaseBounds (rays K) s P.a) := by
  exact ⟨symbolRays P.rep.2.2.2.1.1 hk (hv.trans P.rep.1),
    rapidRays P.rep.2.2.2.1.1 hk (fun p h =>
      ⟨(P.rep.1 (hv h)).1,(P.rep.2.1.1.1.2 p (hv h)).1⟩)⟩

def gain (P : Global n N) (Q : Global n M) (K : Set (Pt n N M)) :=
  (∀ p ∈ K, gradient (patch P Q) p ≠ 0) ∨
  (∀ p ∈ K, 0 < p.1 ∧ left p ∉ phaseEssentialSupport P.a) ∨
  (∀ p ∈ K, 0 < 1-p.1 ∧ right p ∉ phaseEssentialSupport Q.a)

lemma discount (u a c r : ℝ) (k : ℕ) (ha : 0 < a) (hc : 0 < c) (hr : 0 < r)
    (hle : c * r ≤ a) :
    ‖(↑(a ^ (u - k) : ℝ) : ℂ)‖ ≤
      ‖(↑(a ^ u : ℝ) : ℂ)‖ * ((c ^ k)⁻¹ * (r ^ k)⁻¹) := by
  rw [Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),Real.rpow_sub ha,Real.rpow_natCast,
    div_eq_mul_inv,← mul_inv,← mul_pow]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) hle _)) (by positivity)

lemma gain_orders {K : Set (Pt n N M)} (hk : IsCompact K) (hv : ∀ p ∈ K, valid (patch P Q) p)
    (hg : gain P Q K) (l : ℕ) :
    ∃ (s t : ℝ) (k : ℕ) (D : ℝ), 0 ≤ D ∧ orders P Q K s t ∧
      (k = 0 ∨ ∀ p ∈ K, gradient (patch P Q) p ≠ 0) ∧
      ∀ i : Idx, ∀ p ∈ K, p.1 = ratio i →
        ‖factor n n n N M s t i‖ * (rate i ^ k)⁻¹ ≤
          ‖factor n n n N M (ordinary P) (ordinary Q) i‖ * (D * (rate i ^ l)⁻¹) := by
  obtain ⟨h₁,g₁⟩ := ray_orders P (hk.image (proj₁ n n n N M).continuous)
    (image_subset_iff.mpr fun p hp => (hv p hp).1)
  obtain ⟨h₂,g₂⟩ := ray_orders Q (hk.image (proj₂ n n n N M).continuous)
    (image_subset_iff.mpr fun p hp => (hv p hp).2)
  rcases hg with h|h|h
  · exact ⟨_,_,l,1,zero_le_one,⟨h₁,h₂⟩,Or.inr h,by simp⟩
  · obtain ⟨c,hc,hc'⟩ := hk.exists_forall_le' continuous_fst.continuousOn
      (fun p hp => (h p hp).1)
    refine ⟨ordinary P - l,ordinary Q,0,(c^l)⁻¹,by positivity,
      ⟨g₁ (by rintro _ ⟨p,hp,rfl⟩; exact (h p hp).2) _,h₂⟩,Or.inl rfl,?_⟩
    intro i p hp e
    have hr := zero_lt_one.trans_le (rate1 i)
    have hri : c * rate i ≤ R i := (le_div_iff₀ hr).mp ((hc' p hp).trans_eq e)
    have hd := discount (ordinary P) _ _ _ l (zero_lt_one.trans_le (r1 i)) hc hr hri
    simp only [pow_zero,inv_one,mul_one,factor,norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (by positivity)) (by positivity))
    exact le_of_eq (by ring)
  · obtain ⟨c,hc,hc'⟩ := hk.exists_forall_le'
      (continuous_const.sub continuous_fst).continuousOn (fun p hp => (h p hp).1)
    refine ⟨ordinary P,ordinary Q - l,0,(c^l)⁻¹,by positivity,
      ⟨h₁,g₂ (by rintro _ ⟨p,hp,rfl⟩; exact (h p hp).2) _⟩,Or.inl rfl,?_⟩
    intro i p hp e
    have hr := zero_lt_one.trans_le (rate1 i)
    have hri : c * rate i ≤ S i := by
      apply (le_div_iff₀ hr).mp
      apply (hc' p hp).trans_eq
      dsimp
      rw [e,ratio,eq_div_iff hr.ne',sub_mul,one_mul,div_mul_cancel₀ _ hr.ne']
      simp [rate]
    have hd := discount (ordinary Q) _ _ _ l (zero_lt_one.trans_le (s1 i)) hc hr hri
    simp only [pow_zero,inv_one,mul_one,factor,norm_mul]
    rw [mul_assoc _ ‖(↑(S i ^ ordinary Q : ℝ) : ℂ)‖]
    exact mul_le_mul_of_nonneg_left hd (by positivity)

set_option maxHeartbeats 600000 in
lemma gain_decay {w : Pt n N M → ℂ} (hw : ContDiff ℝ ∞ w)
    (hk : HasCompactSupport w) (hv : ∀ p ∈ tsupport w, valid (patch P Q) p)
    (hg : gain P Q (tsupport w)) (j m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i z,
      ‖iteratedFDeriv ℝ j (shell (patch P Q) P.a Q.a w i) z‖ ≤ D * (rate i ^ m)⁻¹ := by
  obtain ⟨d,A,ha,hA⟩ := factor_poly n n n N M (ordinary P) (ordinary Q)
  obtain ⟨s,t,k,B,hb,ho,hl,hB⟩ := gain_orders hk.isCompact hv hg (d+j+m)
  obtain ⟨_,C,hc,hC⟩ := shell_bound hw hk hv ho hl j
  refine ⟨A*B*C,by positivity,fun i z => ?_⟩
  have hr := zero_lt_one.trans_le (rate1 i)
  by_cases he : ∃ p ∈ tsupport w, p.1 = ratio i
  · obtain ⟨p,hp,e⟩ := he
    apply (hC i z).trans
    have H := (hB i p hp e).trans (mul_le_mul_of_nonneg_right (hA i) (by positivity))
    rw [mul_comm (C * rate i ^ j),← mul_assoc]
    apply (mul_le_mul_of_nonneg_right H (show 0 ≤ C * rate i ^ j by positivity)).trans
    rw [pow_add,pow_add]
    exact le_of_eq (by field_simp)
  · have h0 (z : Base n n) (y : Fiber n N M) : w (ratio i,z,y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => he ⟨_,h,rfl⟩)
    have hz : shell (patch P Q) P.a Q.a w i = 0 := by
      funext x
      simp only [ratio,rate,R,S] at h0
      simp [shell,h0]
    rw [hz]
    simp
    positivity

def Summed (f : ℕ → E n × E n → ℂ) : Prop :=
  (∀ k, ContDiff ℝ ∞ (f k)) ∧ SmoothWeak f

lemma Summed.add {f g : ℕ → E n × E n → ℂ} (hf : Summed f) (hg : Summed g) :
    Summed (fun k z => f k z + g k z) := by
  obtain ⟨hc,x,hx,hf⟩ := hf
  obtain ⟨hd,y,hy,hg⟩ := hg
  refine ⟨fun k => (hc k).add (hd k),_,hx.add hy,fun u v => ?_⟩
  have hi {a : E n × E n → ℂ} (ha : ContDiff ℝ ∞ a) :
      Integrable (fun z => a z * productTest v u z) :=
    (ha.continuous.mul (productTest v u).contDiff.continuous).integrable_of_hasCompactSupport
      (productTest v u).hasCompactSupport.mul_left
  simp only [add_mul]
  rw [integral_add (hi hx) (hi hy)]
  exact ((hf u v).add (hg u v)).congr' (Eventually.of_forall fun k =>
    (integral_add (hi (hc k)) (hi (hd k))).symm)

def rectangular (P : Global n N) (Q : Global n M) (w : Pt n N M → ℂ) (k : ℕ) (z : Base n n) :=
  ∑ i ∈ squares k, shell (patch P Q) P.a Q.a w i z

lemma shell_regular {w : Pt n N M → ℂ} (hw : ContDiff ℝ ∞ w)
    (hk : HasCompactSupport w) (hv : ∀ p ∈ tsupport w, valid (patch P Q) p) :
    ∀ i, ContDiff ℝ ∞ (shell (patch P Q) P.a Q.a w i) := by
  have h₁ := (ray_orders P (hk.isCompact.image (proj₁ n n n N M).continuous)
    (image_subset_iff.mpr fun p hp => (hv p hp).1)).1
  have h₂ := (ray_orders Q (hk.isCompact.image (proj₂ n n n N M).continuous)
    (image_subset_iff.mpr fun p hp => (hv p hp).2)).1
  exact (shell_bound hw hk hv ⟨h₁,h₂⟩ (Or.inl rfl) 0).1

lemma gain_summed {w : Pt n N M → ℂ} (hw : ContDiff ℝ ∞ w)
    (hk : HasCompactSupport w) (hv : ∀ p ∈ tsupport w, valid (patch P Q) p)
    (hg : gain P Q (tsupport w)) : Summed (rectangular P Q w) := by
  have hs := shell_regular hw hk hv
  obtain ⟨h,h'⟩ := smooth_sum _ hs (gain_decay hw hk hv hg)
  refine ⟨fun k => ContDiff.sum (fun i _ => hs i),rectangular_limit _ hs ?_ h'⟩
  obtain ⟨B,hB,hb⟩ := h 0
  exact ⟨B,hB,fun i z => by simpa using hb i z⟩

def term (P : Global n N) (Q : Global n M) (w : Pt n N M → ℂ)
    (i : Idx) (z : Base n n) (y : Fiber n N M) :=
  Complex.exp (Complex.I * ↑(rate i) * ↑(combined (patch P Q) (ratio i,z,y))) *
    (w (ratio i,z,y) * P.a ((z.1,y.1),R i • y.2.1) * Q.a ((y.1,z.2),S i • y.2.2))

structure Profile (P : Global n N) (Q : Global n M) (w : Pt n N M → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ w
  compact : HasCompactSupport w
  validOn : ∀ p ∈ tsupport w, valid (patch P Q) p

variable {w : Pt n N M → ℂ}

lemma Profile.mul (h : Profile P Q w) {b : Pt n N M → ℂ} (hb : ContDiff ℝ ∞ b) :
    Profile P Q (w*b) :=
  ⟨h.smooth.mul hb,h.compact.mul_right,fun p hp => h.validOn p (tsupport_mul_subset_left hp)⟩

lemma Profile.integrable (h : Profile P Q w) (i : Idx) (z : Base n n) :
    Integrable (term P Q w i z) := by
  obtain ⟨φ,hφ,he⟩ := extend_combined h.compact.isCompact h.validOn
  have hc {N : ℕ} (P : Global n N) : Continuous P.a :=
    continuousOn_univ.mp (P.rep.2.2.2.1.1.1.continuousOn.mono
      (by intro p _; exact ⟨⟨trivial,trivial⟩,trivial⟩))
  let f := fun y : Fiber n N M =>
    Complex.exp (Complex.I * ↑(rate i) * ↑(φ (ratio i,z,y))) *
      (w (ratio i,z,y) * P.a ((z.1,y.1),R i • y.2.1) * Q.a ((y.1,z.2),S i • y.2.2))
  have hf : Continuous f := by
    have hw := h.smooth.continuous
    have ha := hc P
    have hb := hc Q
    have ht := hφ.continuous
    unfold f
    fun_prop
  have eq : term P Q w i z = f := by
    funext y
    by_cases e : w (ratio i,z,y) = 0
    · simp [term,f,e]
    unfold term f
    rw [(he _ (subset_tsupport _ e)).eq_of_nhds]
  rw [eq]
  apply hf.integrable_of_hasCompactSupport
  have hk := h.compact.isCompact.image continuous_snd.snd
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hk.isClosed
  intro y hy
  refine ⟨(ratio i,z,y),subset_tsupport _ ?_,rfl⟩
  intro e
  apply hy
  simp [f,e]

lemma rectangular_split (h : Profile P Q w) {b : Pt n N M → ℂ} (hb : ContDiff ℝ ∞ b) :
    rectangular P Q w = fun k z =>
      rectangular P Q (w*b) k z + rectangular P Q (w*(1-b)) k z := by
  funext k z
  unfold rectangular
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let D : ℂ := phaseFactor (n+n) N * phaseFactor (n+n) M * ↑(R i ^ N * S i ^ M)
  change D * (∫ y, term P Q w i z y) =
    D * (∫ y, term P Q (w*b) i z y) + D * (∫ y, term P Q (w*(1-b)) i z y)
  rw [← mul_add,← integral_add ((h.mul hb).integrable i z)
    ((h.mul (b := 1-b) (contDiff_const.sub hb)).integrable i z)]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [term,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
  ring

def Handles (P : Global n N) (Q : Global n M) (A : Set (Pt n N M)) :=
  ∀ w, Profile P Q w → tsupport w ⊆ A → Summed (rectangular P Q w)

lemma Handles.union {A B : Set (Pt n N M)} (ha : Handles P Q A) (hb : Handles P Q B)
    (oa : IsOpen A) (ob : IsOpen B) : Handles P Q (A ∪ B) := by
  intro w h hs
  have hk := h.compact.isCompact.inter_right ob.isClosed_compl
  obtain ⟨b,hb',hs',he⟩ := cutoff_around hk (mem_nhdsSet_iff_forall.mpr
    fun p hp => oa.mem_nhds ((hs hp.1).resolve_right hp.2))
  rw [rectangular_split h hb']
  refine (ha _ (h.mul hb') (tsupport_mul_subset_right.trans hs')).add
    (hb _ (h.mul (contDiff_const.sub hb')) ?_)
  intro p hp
  by_contra e
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hp
  filter_upwards [he p ⟨tsupport_mul_subset_left hp,e⟩] with t ht
  simp [ht]

lemma Handles.of_gain {A : Set (Pt n N M)} (h : gain P Q A) : Handles P Q A := by
  intro w hw hs
  apply gain_summed hw.smooth hw.compact hw.validOn
  rcases h with h|h|h
  · exact Or.inl fun p hp => h p (hs hp)
  · exact Or.inr (Or.inl fun p hp => h p (hs hp))
  · exact Or.inr (Or.inr fun p hp => h p (hs hp))

lemma outside_handles (P : Global n N) (Q : Global n M) :
    Handles P Q {p | p.1 ∉ Icc (0:ℝ) 1} := by
  intro w hw hs
  have eq : rectangular P Q w = fun _ _ => 0 := by
    funext k z
    apply Finset.sum_eq_zero
    intro i _
    have h0 (y : Fiber n N M) : w (ratio i,z,y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hs h (ratio_mem i))
    simp only [ratio,rate,R,S] at h0
    simp [shell,h0]
  rw [eq]
  exact ⟨fun _ => contDiff_const,_,contDiff_const (c := 0),fun _ _ => tendsto_const_nhds⟩

lemma endpoint {p : Pt n N M} (hv : valid (patch P Q) p)
    (hg : gradient (patch P Q) p = 0) :
    (p.1 = 1 → left p ∉ phaseEssentialSupport P.a) ∧
    (p.1 = 0 → right p ∉ phaseEssentialSupport Q.a) := by
  have H (y) := (gradient_apply hv y).symm.trans (DFunLike.congr_fun hg y)
  constructor
  · intro e h
    have hp := slopePositive P ⟨hv.1,h⟩
    rw [FioLimits.slope,lt_min_iff,norm_pos_iff,norm_pos_iff] at hp
    apply hp.2
    apply ContinuousLinearMap.ext
    intro y
    simpa only [e,one_mul,sub_self,zero_mul,add_zero] using! H (y.1,y.2,0)
  · intro e h
    have hp := slopePositive Q ⟨hv.2,h⟩
    rw [FioLimits.slope,lt_min_iff,norm_pos_iff,norm_pos_iff] at hp
    apply hp.1
    apply ContinuousLinearMap.ext
    intro y
    simpa only [e,zero_mul,sub_zero,one_mul,zero_add] using! H (y.1,0,y.2)

lemma tail_summed (h : Profile P Q w) (ht : ∀ p ∈ region w, ¬ live P Q p) :
    Summed (rectangular P Q w) := by
  let A := interior {p | gradient (patch P Q) p ≠ 0}
  let B := {p : Pt n N M | 0 < p.1 ∧ left p ∉ closure (phaseEssentialSupport P.a)}
  let C := {p : Pt n N M | 0 < 1-p.1 ∧ right p ∉ closure (phaseEssentialSupport Q.a)}
  let D := {p : Pt n N M | p.1 ∉ Icc (0:ℝ) 1}
  have ha : Handles P Q A := Handles.of_gain (Or.inl fun _ hp => interior_subset hp)
  have hb : Handles P Q B := Handles.of_gain (Or.inr (Or.inl fun _ hp =>
    ⟨hp.1,fun e => hp.2 (subset_closure e)⟩))
  have hc : Handles P Q C := Handles.of_gain (Or.inr (Or.inr fun _ hp =>
    ⟨hp.1,fun e => hp.2 (subset_closure e)⟩))
  have ob : IsOpen B := (isOpen_lt continuous_const continuous_fst).inter
    (isClosed_closure.isOpen_compl.preimage (proj₁ n n n N M).continuous)
  have oc : IsOpen C :=
    (isOpen_lt continuous_const (continuous_const.sub continuous_fst)).inter
    (isClosed_closure.isOpen_compl.preimage (proj₂ n n n N M).continuous)
  have od : IsOpen D := isClosed_Icc.isOpen_compl.preimage continuous_fst
  apply (ha.union ((hb.union hc ob oc).union (outside_handles P Q) (ob.union oc) od)
    isOpen_interior ((ob.union oc).union od)) w h
  intro p hp
  have hv := h.validOn _ hp
  by_cases hg : gradient (patch P Q) p = 0
  case neg =>
    exact Or.inl (mem_interior_iff_mem_nhds.mpr
      ((grad_smooth hv).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hg)))
  right
  by_cases hi : p.1 ∈ Icc (0:ℝ) 1
  case neg => exact Or.inr hi
  left
  have l (ha : 0 < p.1) (hn : left p ∉ phaseEssentialSupport P.a) : p ∈ B :=
    ⟨ha,fun e => hn (essential_closed P hv.1 e)⟩
  have r (ha : 0 < 1-p.1) (hn : right p ∉ phaseEssentialSupport Q.a) : p ∈ C :=
    ⟨ha,fun e => hn (essential_closed Q hv.2 e)⟩
  rcases hi.1.eq_or_lt with e|a
  · exact Or.inr (r (by rw [← e]; norm_num) ((endpoint hv hg).2 e.symm))
  rcases hi.2.eq_or_lt with e|b
  · exact Or.inl (l a ((endpoint hv hg).1 e))
  by_cases hl : left p ∈ phaseEssentialSupport P.a
  · exact Or.inr (r (sub_pos.mpr b) (fun e => ht _ ⟨hp,hi⟩ ⟨hl,e⟩))
  exact Or.inl (l a hl)

end Estimates

theorem high_limit (d : Data P Q) (β : E M → ℂ) (hb : FrequencyCutoff β) :
    ∃ α : E N → ℂ, FrequencyCutoff α ∧
      Summed (fun k z => ∑ i ∈ squares k, highPiece d α β i z) := by
  obtain ⟨α,w,b,ha,hw,hk,hv,he,hb',hs,ht⟩ := high_decomposition d β hb
  have h : Profile P Q w := ⟨hw,hk,hv⟩
  have eq : (fun k z => ∑ i ∈ squares k, highPiece d α β i z) = rectangular P Q w := by
    funext k z
    apply Finset.sum_congr rfl
    intro i _
    unfold highPiece
    simp_rw [he i z]
    rfl
  refine ⟨α,ha,?_⟩
  rw [eq,rectangular_split h hb']
  exact Summed.add ⟨fun k => ContDiff.sum fun i _ =>
    shell_regular (h.mul hb').smooth (h.mul hb').compact (h.mul hb').validOn i,hs⟩
    (tail_summed (h.mul (b := 1-b) (contDiff_const.sub hb')) ht)

section Low
open private arbitraryPartials mixedList asPartial partialSmooth boundedJets
  from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

abbrev Kernel (n : ℕ) := E n × E n → ℂ
structure Regular (a : Kernel n) : Prop where
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport a

variable {a b : Kernel n}

def crossTerm (a b : Kernel n) (p : (E n × E n) × E n) :=
  a (p.1.1,p.2) * b (p.1.2,p.2)
def cross (a b : Kernel n) := integrate volume (crossTerm a b)

lemma crossTerm_regular (ha : Regular a) (hb : Regular b) :
    ContDiff ℝ ∞ (crossTerm a b) ∧ HasCompactSupport (crossTerm a b) := by
  refine ⟨(ha.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)).mul
    (hb.smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)),?_⟩
  let F := fun p : (E n × E n) × (E n × E n) => ((p.1.1,p.2.1),p.1.2)
  apply HasCompactSupport.of_support_subset_isCompact
    ((ha.compact.isCompact.prod hb.compact.isCompact).image (show Continuous F by unfold F; fun_prop))
  intro p hp
  change a (p.1.1,p.2) * b (p.1.2,p.2) ≠ 0 at hp
  exact ⟨((p.1.1,p.2),(p.1.2,p.2)),⟨subset_tsupport _ (left_ne_zero_of_mul hp),
    subset_tsupport _ (right_ne_zero_of_mul hp)⟩,rfl⟩

lemma cross_smooth (ha : Regular a) (hb : Regular b) : ContDiff ℝ ∞ (cross a b) :=
  integrateSmooth volume (crossTerm_regular ha hb).1 (crossTerm_regular ha hb).2

def derivFirst (v : E n) (b : Kernel n) : Kernel n :=
  fun p => fderiv ℝ b p (v,0)

lemma Regular.derivFirst (hb : Regular b) (v : E n) : Regular (derivFirst v b) :=
  ⟨(hb.smooth.fderiv_right (by simp)).clm_apply contDiff_const,
    hb.compact.fderiv_apply _ _⟩

lemma cross_deriv (ha : Regular a) (hb : Regular b) (v : E n) :
    (fun z => fderiv ℝ (cross a b) z (0,v)) = cross a (derivFirst v b) := by
  obtain ⟨hs,hc⟩ := crossTerm_regular ha hb
  funext z
  rw [cross,(integrateDeriv volume hs hc z).fderiv,integrate,
    ContinuousLinearMap.integral_apply (sliceInt volume (dxSmooth hs).continuous
      (hc.of_isClosed_subset (isClosed_tsupport _) dxSupp) z)]
  apply integral_congr_ae
  filter_upwards with y
  let p := (z,y)
  have d := hasFDerivAt_id (𝕜 := ℝ) p
  have h₁ := ((ha.smooth.differentiable (by simp) _).hasFDerivAt.comp p
    (d.fst.fst.prodMk d.snd))
  have h₂ := ((hb.smooth.differentiable (by simp) _).hasFDerivAt.comp p
    (d.fst.snd.prodMk d.snd))
  change fderiv ℝ (crossTerm a b) p ((0,v),0) = _
  erw [(h₁.mul h₂).fderiv]
  change a (z.1,y) * fderiv ℝ b (z.2,y) (v,0) +
    b (z.2,y) * fderiv ℝ a (z.1,y) 0 = _
  rw [map_zero,mul_zero,add_zero]
  rfl

lemma second_partials (ha : Regular a) (hb : Regular b) (l : List (E n)) :
    partials (l.map fun v => (0,v)) (cross a b) =
      cross a (partials (l.map fun v => (v,0)) b) ∧
    Regular (partials (l.map fun v => (v,0)) b) := by
  induction l with
  | nil => exact ⟨rfl,hb⟩
  | cons v l ih =>
    simp only [List.map_cons,partials,List.foldr_cons] at *
    rw [ih.1]
    exact ⟨cross_deriv ha ih.2 v,ih.2.derivFirst v⟩

lemma first_partials (ha : ContDiff ℝ ∞ a) (l : List (E n)) (y : E n) :
    (fun x => partials (l.map fun v => (v,0)) a (x,y)) =
      partials l (fun x => a (x,y)) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    have hd := ((partialSmooth isOpen_univ ha.contDiffOn (l.map fun v => (v,0))).contDiffAt
      (univ_mem (α := E n × E n) : (Set.univ : Set (E n × E n)) ∈ 𝓝 (x,y))).differentiableAt
        (by simp)
    change _ = fderiv ℝ (partials l (fun x => a (x,y))) x v
    rw [← ih]
    exact (DFunLike.congr_fun (hd.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv v).symm

lemma mixed_cross (ha : Regular a) (hb : Regular b) (v w : List (E n)) (z : E n × E n) :
    partials (mixedList v w) (cross a b) z =
      partials v (fun x => cross a (partials (w.map fun t => (t,0)) b) (x,z.2)) z.1 := by
  obtain ⟨eq,h⟩ := second_partials ha hb w
  unfold mixedList
  rw [show ∀ l k, partials (l ++ k) (cross a b) = partials l (partials k (cross a b))
    from fun l k => by simp [partials,List.foldr_append],eq]
  exact congrFun (first_partials (cross_smooth ha h) v z.2) z.1

def row (hb : Regular b) (x : E n) : Test n :=
  ⟨fun y => b (x,y),hb.smooth.comp (contDiff_const.prodMk contDiff_id),
    sliceSupport hb.compact.isCompact Subset.rfl x,fun _ _ => trivial⟩

lemma row_jets (hb : Regular b) (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, Jets k A (row hb x) := by
  have H (j : ℕ) := (hb.smooth.continuous_iteratedFDeriv (m := j) (by simp)
    ).bounded_above_of_compact_support (hb.compact.iteratedFDeriv j)
  choose C hC using H
  have hn (j : ℕ) := (norm_nonneg _).trans (hC j 0)
  refine ⟨∑ j ∈ Finset.range (k+1), C j, Finset.sum_nonneg (fun i _ => hn i),
    fun x j hj y => (sliceJet hb.smooth x j y).trans ((hC j (x,y)).trans ?_)⟩
  exact Finset.single_le_sum (f := C) (fun l _ => hn l) (by simpa)

def RowBound (f : ℕ → Kernel n) :=
  ∀ j : ℕ, ∃ k : ℕ, ∃ C : ℝ, ∀ (u : Test n) A, 0 ≤ A → Jets k A u →
    ∀ i x, ‖iteratedFDeriv ℝ j (fun z => ∫ y, f i (z,y) * u y) x‖ ≤ C*A

lemma mixed_bound {f : ℕ → Kernel n} (hf : ∀ i, Regular (f i)) (h : RowBound f)
    (hb : Regular b) (v w : List (E n)) :
    ∃ C : ℝ, ∀ i z, ‖partials (mixedList v w) (cross (f i) b) z‖ ≤ C := by
  let g := partials (w.map fun t => (t,0)) b
  have hg : Regular g := (second_partials (hf 0) hb w).2
  obtain ⟨k,C,hC⟩ := h v.length
  obtain ⟨A,ha,hA⟩ := row_jets hg k
  refine ⟨C*A * ∏ j, ‖v.get j‖,fun i z => ?_⟩
  rw [mixed_cross (hf i) hb]
  let F := fun x => cross (f i) g (x,z.2)
  have hF : ContDiff ℝ ∞ F := (cross_smooth (hf i) hg).comp (contDiff_id.prodMk contDiff_const)
  have eq := asPartial isOpen_univ hF.contDiffOn v.get (mem_univ z.1)
  rw [List.ofFn_get] at eq
  change ‖partials v F z.1‖ ≤ _
  rw [← eq]
  exact ((iteratedFDeriv ℝ v.length F z.1).le_opNorm v.get).trans
    (mul_le_mul_of_nonneg_right (hC (row hg z.2) A ha (hA z.2) i z.1)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))

lemma cross_bound {f : ℕ → Kernel n} (hf : ∀ i, Regular (f i)) (h : RowBound f)
    (hb : Regular b) (j : ℕ) :
    ∃ C : ℝ, ∀ i z, ‖iteratedFDeriv ℝ j (cross (f i) b) z‖ ≤ C := by
  let I := ℕ × E n × E n
  let g := fun p : I => cross (f p.1) b
  have hg (p : I) := (cross_smooth (hf p.1) hb).contDiffOn (s := univ)
  obtain ⟨C,hC⟩ := boundedJets (fun p : I => iteratedFDeriv ℝ j (g p) p.2) (by
    intro v
    have hm (l k) : ∃ C, ∀ p : I, ‖partials (mixedList l k) (g p) p.2‖ ≤ C := by
      obtain ⟨C,hC⟩ := mixed_bound hf h hb l k
      exact ⟨C,fun p => hC p.1 p.2⟩
    obtain ⟨D,hD⟩ := arbitraryPartials isOpen_univ hg (fun p => mem_univ p.2) hm
      (List.ofFn v) [] []
    refine ⟨D,fun p => ?_⟩
    rw [show iteratedFDeriv ℝ j (g p) p.2 v = _ from
      asPartial isOpen_univ (hg p) v (mem_univ p.2)]
    simpa [mixedList] using hD p)
  exact ⟨C,fun i z => hC (i,z)⟩

lemma Regular.scale (ha : Regular a) (r : ℝ) : Regular (r • a) :=
  ⟨ha.smooth.const_smul r,ha.compact.comp_left (smul_zero r)⟩

lemma scaled_rows {k : ℝ → Kernel n} (h : BandBound (n := n) (m := n) ⊤ ⊤ k)
    (hk : ∀ i : ℕ, Regular (k (2^i))) :
    RowBound (fun i => ((2:ℝ)^i) • k (2^i)) := by
  intro j
  obtain ⟨l,C,_,hC⟩ := h j
  refine ⟨l,C,fun u A ha hu i x => ?_⟩
  let r := (2:ℝ)^i
  have hr : 0 < r := by unfold r; positivity
  let F := fun z => ∫ y, k r (z,y) * u y
  have eq : (fun z => ∫ y, (r • k r) (z,y) * u y) = r • F := by
    funext z
    simp only [Pi.smul_apply,smul_mul_assoc,integral_smul,F]
  have H : ContDiff ℝ ∞ F := integrateSmooth volume (g := fun p => k r p * u p.2)
    ((hk i).smooth.mul (u.contDiff.comp contDiff_snd)) (hk i).compact.mul_right
  rw [eq,iteratedFDeriv_const_smul_apply (H.of_le (by simp)).contDiffAt,
    norm_smul,Real.norm_of_nonneg hr.le]
  apply (mul_le_mul_of_nonneg_left (hC u A ha hu r (one_le_pow₀ (by norm_num)) j le_rfl x)
    hr.le).trans
  exact le_of_eq (by field_simp)

lemma Regular.sub (ha : Regular a) (hb : Regular b) : Regular (a-b) :=
  ⟨ha.smooth.sub hb.smooth,ha.compact.sub hb.compact⟩

lemma cross_sub (ha : Regular a) {c : Kernel n} (hc : Regular c) (hb : Regular b) :
    cross (a-c) b = cross a b - cross c b := by
  funext z
  have hi {a : Kernel n} (h : Regular a) := sliceInt volume
    (crossTerm_regular h hb).1.continuous (crossTerm_regular h hb).2 z
  simp only [cross,integrate,Pi.sub_apply]
  rw [← integral_sub (hi ha) (hi hc)]
  simp [crossTerm,sub_mul]

lemma cross_increment {f : ℕ → Kernel n} (hf : ∀ i, Regular (f i))
    (hb : Regular b) {k : ℝ → Kernel n} (hk : BandBound (n := n) (m := n) ⊤ ⊤ k)
    (he : ∀ i : ℕ, f (i+1) - f i = k (2^i)) (j : ℕ) :
    ∃ C : ℝ, ∀ i z, ‖iteratedFDeriv ℝ j (cross (f (i+1)) b - cross (f i) b) z‖ ≤
       C * (1/2:ℝ)^i := by
  have hr (i : ℕ) : Regular (k (2^i)) := he i ▸ (hf (i+1)).sub (hf i)
  obtain ⟨C,hC⟩ := cross_bound (fun i => (hr i).scale ((2:ℝ)^i)) (scaled_rows hk hr) hb j
  refine ⟨C,fun i z => ?_⟩
  have eq : cross (((2:ℝ)^i) • k (2^i)) b = ((2:ℝ)^i) • cross (k (2^i)) b := by
    funext x
    simp only [cross,integrate,crossTerm,Pi.smul_apply,smul_mul_assoc,integral_smul]
  have h := hC i z
  rw [eq,iteratedFDeriv_const_smul_apply ((cross_smooth (hr i) hb).of_le (by simp)).contDiffAt,
    norm_smul,Real.norm_of_nonneg (by positivity)] at h
  rw [← cross_sub (hf _) (hf _) hb,he,div_pow,one_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity),
    mul_comm]
  exact h

lemma summed_steps {f : ℕ → Kernel n} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ j : ℕ, ∃ C : ℝ, ∀ i z,
      ‖iteratedFDeriv ℝ j (f (i+1) - f i) z‖ ≤ C * (1/2:ℝ)^i) : Summed f := by
  choose C hC using h
  let g := fun i => f (i+1) - f i
  have hs (i) : ContDiff ℝ ∞ (g i) := (hf _).sub (hf _)
  have hu : ContDiff ℝ ∞ (fun z => ∑' i, g i z) :=
    contDiff_tsum (v := fun j i => C j * (1/2:ℝ)^i) hs
      (fun j _ => (geo _).summable) (fun j i z _ => hC j i z)
  have hb (i z) : ‖g i z‖ ≤ C 0 * (1/2:ℝ)^i := by simpa [g] using hC 0 i z
  have ht (i z) : f i z = f 0 z + ∑ l ∈ Finset.range i, g l z := by
    simp only [g, Pi.sub_apply, Finset.sum_range_sub (fun l => f l z)]
    abel
  refine ⟨hf,_,(hf 0).add hu,fun u v => ?_⟩
  have ht' := (productTest v u).contDiff.continuous
  have hi := ht'.integrable_of_hasCompactSupport (μ := volume) (productTest v u).hasCompactSupport
  apply tendsto_integral_of_dominated_convergence
    (fun z => ‖f 0 z * productTest v u z‖ + C 0 * 2 * ‖productTest v u z‖)
    (fun i => ((hf i).continuous.mul ht').aestronglyMeasurable)
    (((hf 0).continuous.mul ht').integrable_of_hasCompactSupport
      (productTest v u).hasCompactSupport.mul_left |>.norm.add (hi.norm.const_mul _))
  · intro i
    filter_upwards with z
    rw [Pi.mul_apply,ht i z,add_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hb l z).trans
      (((geo (C 0)).summable.sum_le_tsum _ (fun l _ => (norm_nonneg _).trans (hb l z))).trans_eq (geo _).tsum_eq))
  · filter_upwards with z
    have t := (Summable.of_norm_bounded (geo _).summable (fun i => hb i z)).hasSum.tendsto_sum_nat
    exact ((tendsto_const_nhds.add t).mul tendsto_const_nhds).congr'
      (Eventually.of_forall fun i => congrArg (· * productTest v u z) (ht i z).symm)

lemma cross_limit {f : ℕ → Kernel n} (hf : ∀ i, Regular (f i))
    (hb : Regular b) {k : ℝ → Kernel n} (hk : BandBound (n := n) (m := n) ⊤ ⊤ k)
    (he : ∀ i : ℕ, f (i+1) - f i = k (2^i)) :
    Summed (fun i => cross (f i) b) :=
  summed_steps (fun i => cross_smooth (hf i) hb) (cross_increment hf hb hk he)

lemma Regular.swap (h : Regular a) : Regular (fun z => a z.swap) :=
  ⟨h.smooth.comp (contDiff_snd.prodMk contDiff_fst),
    h.compact.comp_homeomorph (Homeomorph.prodComm _ _)⟩

lemma regular_cut (P : Global n N) (ha : FrequencyCutoff α) (i : ℕ) :
    Regular (cut P α (eps i)) := ⟨cut_smooth P ha (eps_pos i),compact_cut P _ _⟩

lemma diff_cut (P : Global n N) (hn : 0 < N) (ha : FrequencyCutoff α) (i : ℕ) :
    cut P α (eps (i+1)) - cut P α (eps i) = band P (delta α) (2^i) := by
  funext z
  rw [Pi.sub_apply,show eps (i+1) = eps i / 2 by unfold eps; rw [pow_succ]; field_simp,
    band_eq P hn.ne' ha (eps_pos i),eps,inv_inv]

lemma Summed.swap {f : ℕ → Kernel n} (h : Summed f) :
    Summed (fun k z => f k z.swap) := by
  obtain ⟨hf,g,hg,ht⟩ := h
  have eq (a : Kernel n) (u v : Test n) :
      (∫ z, a z.swap * productTest v u z) = ∫ z, a z * productTest u v z := by
    refine Eq.trans ?_ (integral_prod_swap (μ := volume) (ν := volume) (fun z => a z * productTest u v z))
    apply integral_congr_ae
    filter_upwards with z
    exact congrArg (a z.swap * ·) (mul_comm (v z.1) (u z.2))
  refine ⟨fun k => (hf k).comp (contDiff_snd.prodMk contDiff_fst),
    _,hg.comp (contDiff_snd.prodMk contDiff_fst),fun u v => ?_⟩
  change Tendsto (fun k => ∫ z, f k z.swap * productTest v u z) atTop (𝓝 (∫ z, g z.swap * productTest v u z))
  simp_rw [eq]
  exact ht v u

lemma low_left (P : Global n N) (hn : 0 < N) (ha : FrequencyCutoff α) (hb : Regular b) :
    Summed (fun i => compose (cut P α (eps i)) b) :=
  cross_limit (regular_cut P ha) hb.swap (bandEstimate P hn.ne' _ (delta_annular ha)).1
    (diff_cut P hn ha)

lemma low_right (Q : Global n M) (hm : 0 < M) (hb : FrequencyCutoff β) (ha : Regular a) :
    Summed (fun i => compose a (cut Q β (eps i))) := by
  have h := cross_limit (fun i => (regular_cut Q hb i).swap) ha
    (bandEstimate Q hm.ne' _ (delta_annular hb)).2 (fun i => funext fun z =>
      congrFun (diff_cut Q hm hb i) z.swap)
  convert h.swap using 1
  funext i z
  apply integral_congr_ae
  filter_upwards with y
  exact mul_comm _ _

end Low

section Masked
open Matching (Block encode radius)
open private radSmooth radpos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase

abbrev Space (n N M : ℕ) := (E n × E n) × Block N M n
def coord (d : Data P Q) (p : Space n N M) :=
  (p.1,d.L.symm (encode 0 p.2))
def mask (d : Data P Q) (p : Space n N M) :=
  d.χ (coord d p).2 * d.ψ (coord d p)
def wave (P : Global n N) (p : BaseFreq n n N) :=
  phaseFactor (n+n) N * (Complex.exp (Complex.I * P.φ p) * P.a p)
def masked (d : Data P Q) (p : Space n N M) :=
  wave P ((p.1.1,p.2.2.2),p.2.1) * wave Q ((p.2.2.2,p.1.2),p.2.2.1) * mask d p

lemma continuous_coord (d : Data P Q) : Continuous (coord d) := by
  unfold coord encode radius
  fun_prop

lemma coord_valid (d : Data P Q) {p : Space n N M} (hp : p ∈ tsupport (mask d)) :
    (coord d p).2 ≠ 0 ∧ ((p.1.1,p.2.2.2),p.2.1) ∈ P.Ω ∧
    ((p.2.2.2,p.1.2),p.2.2.1) ∈ Q.Ω := by
  have hn : (coord d p).2 ≠ 0 := by
    intro e
    have h := (continuous_coord d).snd.tendsto p
    rw [e] at h
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hp
    filter_upwards [h.eventually d.cutoff.2.1] with t ht
    simp [mask,show d.χ (coord d t).2 = 0 from ht]
  have hm : coord d p ∈ tsupport d.ψ := tsupport_comp_subset_preimage d.ψ (continuous_coord d)
    (tsupport_mul_subset_right (f := fun t => d.χ (coord d t).2) (g := d.ψ ∘ coord d) hp)
  obtain ⟨K,_,hs,hK⟩ := d.localized
  have hS : coord d p ∈ d.S := by
    have h := (d.cone.2 _ (hs (hK _ hm hn))).2 _ (norm_pos_iff.mpr hn)
    simpa [smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)] using h
  obtain ⟨l,r⟩ := d.legs _ hS
  have hθ := (P.rep.2.1.1.1.2 _ l).1
  simp only [Matching.left,coord,ContinuousLinearEquiv.apply_symm_apply] at hθ
  have hd := (Matching.change 0 p.2 (radpos hθ)).1
  simp only [Matching.left,Matching.right,coord,ContinuousLinearEquiv.apply_symm_apply,hd] at l r
  exact ⟨hn,l,r⟩

lemma smooth_masked (d : Data P Q) : ContDiff ℝ ∞ (masked d) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ tsupport (mask d)
  · obtain ⟨hn,l,r⟩ := coord_valid d hp
    have ht : p.2.1 ≠ 0 := (P.rep.2.1.1.1.2 _ l).1
    have h : ContDiffAt ℝ ∞ (coord d) p := by
      have he : ContDiffAt ℝ ∞ (encode (0 : E n)) p.2 :=
        contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
          ((radSmooth ht).smul (contDiffAt_snd.snd.sub contDiffAt_const)))
      exact contDiffAt_fst.prodMk (d.L.symm.contDiff.contDiffAt.comp p
        (he.comp p contDiffAt_snd))
    have hm : ContDiffAt ℝ ∞ (mask d) p :=
      (d.cutoff.1.contDiffAt.comp p h.snd).mul
        ((d.smooth.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hn)).comp p h)
    have hw {N : ℕ} (P : Global n N) {q} (hq : q ∈ P.Ω) : ContDiffAt ℝ ∞ (wave P) q := by
      have hs := P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds hq)
      have ha : ContDiff ℝ ∞ P.a := contDiffOn_univ.mp (P.rep.2.2.2.1.1.1.mono
        (by intro p _; exact ⟨⟨trivial,trivial⟩,trivial⟩))
      exact contDiffAt_const.mul ((contDiffAt_const.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp q hs)).cexp.mul ha.contDiffAt)
    exact (((hw P l).comp p ((contDiffAt_fst.fst.prodMk contDiffAt_snd.snd.snd).prodMk
      contDiffAt_snd.fst)).mul ((hw Q r).comp p
        ((contDiffAt_snd.snd.snd.prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd.snd.fst))).mul hm
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with t ht
  simp [masked,show mask d t = 0 from ht]

lemma angular_bound (d : Data P Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ tsupport (mask d),
      c * ‖(coord d p).2‖ ≤ min ‖p.2.1‖ ‖p.2.2.1‖ := by
  obtain ⟨K,hk,hs,hK⟩ := d.localized
  let f := fun q : Matching.Point n n N M n => min ‖(d.L q.2).1‖ ‖(d.L q.2).2.1‖
  obtain ⟨c,hc,h⟩ := hk.exists_forall_le' (show Continuous f by unfold f; fun_prop).continuousOn
    (a := 0) (by
      intro q hq
      obtain ⟨l,r⟩ := d.legs _ (hs hq)
      exact lt_min (norm_pos_iff.mpr (P.rep.2.1.1.1.2 _ l).1)
        (norm_pos_iff.mpr (Q.rep.2.1.1.1.2 _ r).1))
  refine ⟨c,hc,fun p hp => ?_⟩
  have hn := (coord_valid d hp).1
  have hm : coord d p ∈ tsupport d.ψ := tsupport_comp_subset_preimage d.ψ (continuous_coord d)
    (tsupport_mul_subset_right (f := fun t => d.χ (coord d t).2) (g := d.ψ ∘ coord d) hp)
  have H := h _ (hK _ hm hn)
  have eq : d.L (coord d p).2 = encode 0 p.2 := d.L.apply_symm_apply _
  simp only [f,map_smul,eq,Prod.smul_mk,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr
    (norm_nonneg _)),encode] at H
  rw [le_min_iff] at H ⊢
  exact ⟨(mul_comm _ _).trans_le ((le_inv_mul_iff₀ (norm_pos_iff.mpr hn)).mp H.1),
    (mul_comm _ _).trans_le ((le_inv_mul_iff₀ (norm_pos_iff.mpr hn)).mp H.2)⟩

def weight (d : Data P Q) (a : E N → ℂ) (b : E M → ℂ) (p : Space n N M) :=
  masked d p * a p.2.1 * b p.2.2.1

lemma weight_smooth (d : Data P Q) (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (weight d α β) :=
  ((smooth_masked d).mul (ha.comp contDiff_snd.fst)).mul (hb.comp contDiff_snd.snd.fst)

lemma weight_compact (d : Data P Q) (h : HasCompactSupport α ∨ HasCompactSupport β) :
    HasCompactSupport (weight d α β) := by
  obtain ⟨c,hc,he⟩ := angular_bound d
  obtain ⟨D,hD⟩ : ∃ D : ℝ, ∀ p : Space n N M, weight d α β p ≠ 0 →
      min ‖p.2.1‖ ‖p.2.2.1‖ ≤ D := by
    rcases h with h|h
    · obtain ⟨D,hD⟩ := h.isCompact.isBounded.exists_norm_le
      exact ⟨D,fun p hp => (min_le_left _ _).trans (hD _ (subset_tsupport α
        (right_ne_zero_of_mul (left_ne_zero_of_mul hp))))⟩
    · obtain ⟨D,hD⟩ := h.isCompact.isBounded.exists_norm_le
      exact ⟨D,fun p hp => (min_le_right _ _).trans (hD _ (subset_tsupport β
        (right_ne_zero_of_mul hp)))⟩
  obtain ⟨X,Y,hx,_,hy,_,hs⟩ := P.properSupport
  obtain ⟨_,Z,_,_,hz,_,ht⟩ := Q.properSupport
  let B := ‖d.L.toContinuousLinearMap‖ * (D/c)
  apply HasCompactSupport.of_support_subset_isCompact ((hx.prod hz).prod
    ((isCompact_closedBall (0 : E N) B).prod ((isCompact_closedBall (0 : E M) B).prod hy)))
  intro p hp
  have hm : masked d p ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul
    (show weight d α β p ≠ 0 from hp))
  have H := he p (subset_tsupport _ (right_ne_zero_of_mul hm))
  have hu : ‖encode 0 p.2‖ ≤ B := by
    rw [show encode 0 p.2 = d.L (coord d p).2 from (d.L.apply_symm_apply _).symm]
    exact (d.L.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le (H.trans (hD p hp)))) (norm_nonneg _))
  have hl : P.a ((p.1.1,p.2.2.2),p.2.1) ≠ 0 := by
    intro e
    apply hm
    simp [masked,wave,e]
  have hr : Q.a ((p.2.2.2,p.1.2),p.2.2.1) ≠ 0 := by
    intro e
    apply hm
    simp [masked,wave,e]
  have l := (hs (subset_tsupport _ hl)).1
  have r := (ht (subset_tsupport _ hr)).1
  refine ⟨⟨l.1,r.2⟩,?_,?_,l.2⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_fst_le (encode 0 p.2)).trans hu
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_fst_le (encode 0 p.2).2).trans ((norm_snd_le (encode 0 p.2)).trans hu)

def zoom (α : E N → ℂ) (j : ℕ) (θ : E N) := α (eps j • θ)
def ann (α : E N → ℂ) (j : ℕ) := zoom α (j+1) - zoom α j

lemma zoom_regular (ha : FrequencyCutoff α) (j : ℕ) :
    ContDiff ℝ ∞ (zoom α j) ∧ HasCompactSupport (zoom α j) :=
  ⟨ha.1.comp (show ContDiff ℝ ∞ (fun θ : E N => eps j • θ) by fun_prop),
    ha.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 _ (eps_pos j).ne'))⟩

lemma ann_regular (ha : FrequencyCutoff α) (j : ℕ) :
    ContDiff ℝ ∞ (ann α j) ∧ HasCompactSupport (ann α j) :=
  ⟨(zoom_regular ha _).1.sub (zoom_regular ha _).1,
    (zoom_regular ha _).2.sub (zoom_regular ha _).2⟩

lemma ann_scale (α : E N → ℂ) (j : ℕ) (θ : E N) :
    ann α j ((2:ℝ)^j • θ) = delta α θ := by
  simp only [ann,zoom,Pi.sub_apply,eps,delta,smul_smul,pow_succ]
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by positivity : (2:ℝ)^j ≠ 0),mul_one,one_smul]

lemma matched_eq (d : Data P Q) (α : E N → ℂ) (β : E M → ℂ) (j : ℕ) :
    d.matched α β j = integrate volume (weight d (zoom α j) (zoom β j)) := by
  funext z
  apply integral_congr_ae
  filter_upwards with u
  simp only [weight,masked,wave,mask,coord,zoom,eps]
  ring

lemma zoom_uniform {X : Type} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {f : X → E N} (hf : Continuous f) (ha : FrequencyCutoff α) :
    ∀ᶠ j in atTop, ∀ x ∈ K, zoom α j (f x) = 1 := by
  apply (tendsto_nhdsWithin_iff.mp eps_limit).1.eventually
    (hk.eventually_forall_of_forall_eventually (P := fun r x => α (r • f x) = 1) ?_)
  intro x _
  have ht : Continuous (fun p : ℝ × X => p.1 • f p.2) :=
    continuous_fst.smul (hf.comp continuous_snd)
  exact (show Tendsto (fun p : ℝ × X => p.1 • f p.2) (𝓝 (0,x)) (𝓝 0) by
    simpa using ht.tendsto (0,x)).eventually ha.2.2

def lowMask (d : Data P Q) (α : E N → ℂ) (β : E M → ℂ) :=
  weight d α 1 + weight d 1 β - weight d α β

lemma lowMask_regular (d : Data P Q) (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) :
    ContDiff ℝ ∞ (lowMask d α β) ∧ HasCompactSupport (lowMask d α β) :=
  ⟨((weight_smooth d ha.1 contDiff_const).add (weight_smooth d contDiff_const hb.1)).sub
      (weight_smooth d ha.1 hb.1),
    ((weight_compact d (Or.inl ha.2.1)).add (weight_compact d (Or.inr hb.2.1))).sub
      (weight_compact d (Or.inl ha.2.1))⟩

lemma mask_telescope (d : Data P Q) (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) :
    ∀ᶠ k in atTop, ∀ p : Space n N M, weight d (zoom α k) (zoom β k) p =
      lowMask d α β p + ∑ i ∈ squares k, weight d (ann α i.1) (ann β i.2) p := by
  have hl := weight_compact d (α := α) (β := 1) (Or.inl ha.2.1)
  have hr := weight_compact d (α := 1) (β := β) (Or.inr hb.2.1)
  filter_upwards [zoom_uniform hl.isCompact continuous_snd.snd.fst hb,
    zoom_uniform hr.isCompact continuous_snd.fst ha] with k hk ht
  intro p
  have l : masked d p * α p.2.1 * zoom β k p.2.2.1 = masked d p * α p.2.1 := by
    by_cases e : weight d α 1 p = 0
    · simp [weight] at e
      rcases e with e|e <;> simp [e]
    rw [hk p (subset_tsupport _ e),mul_one]
  have r : masked d p * β p.2.2.1 * zoom α k p.2.1 = masked d p * β p.2.2.1 := by
    by_cases e : weight d 1 β p = 0
    · simp [weight] at e
      rcases e with e|e <;> simp [e]
    rw [ht p (subset_tsupport _ e),mul_one]
  have sum {N : ℕ} (a : E N → ℂ) (x : E N) :
      ∑ i ∈ Finset.range k, ann a i x = zoom a k x - a x := by
    simp only [ann,Pi.sub_apply,Finset.sum_range_sub (fun i => zoom a i x)]
    simp [zoom,eps]
  simp only [lowMask,weight,Pi.add_apply,Pi.sub_apply,Pi.one_apply,squares,
    Finset.sum_product,← Finset.mul_sum,← Finset.sum_mul,sum]
  linear_combination l + r

lemma matched_sum (d : Data P Q) (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) :
    ∀ᶠ k in atTop, ∀ z, d.matched α β k z =
      integrate volume (lowMask d α β) z +
      ∑ i ∈ squares k, integrate volume (weight d (ann α i.1) (ann β i.2)) z := by
  filter_upwards [mask_telescope d ha hb] with k hk
  intro z
  have hi (i : Idx) := sliceInt volume (weight_smooth d (ann_regular ha i.1).1
    (ann_regular hb i.2).1).continuous (weight_compact d (Or.inl (ann_regular ha i.1).2)) z
  obtain ⟨hc,hs⟩ := lowMask_regular d ha hb
  rw [matched_eq]
  simp only [integrate,hk]
  rw [integral_add (sliceInt volume hc.continuous hs z)
    (integrable_finsetSum _ fun i _ => hi i), integral_finsetSum _ fun i _ => hi i]

end Masked

section Physical
open Matching (Block)

def perm (n N M : ℕ) : Fiber n N M ≃ₜ Block N M n :=
  (Homeomorph.prodComm _ _).trans (Homeomorph.prodAssoc _ _ _)

lemma block_integral (f : Block N M n → ℂ) :
    (∫ u, f u) = ∫ h, f (perm n N M h) := by
  let g := fun p : (E N × E M) × E n => f (p.1.1,p.1.2,p.2)
  have eq : (∫ p, g p) = ∫ u, f u :=
    volume_preserving_prodAssoc.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding f
  exact eq.symm.trans (integral_prod_swap (μ := volume) (ν := volume) g).symm

def scaling (n N M : ℕ) (i : Idx) : Fiber n N M ≃ₜ Fiber n N M :=
  (Homeomorph.refl _).prodCongr
    ((Homeomorph.smul (Units.mk0 (R i) (zero_lt_one.trans_le (r1 i)).ne')).prodCongr
      (Homeomorph.smul (Units.mk0 (S i) (zero_lt_one.trans_le (s1 i)).ne')))

lemma scale_integral (f : E N → ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ x, f x) = (↑(r^N) : ℂ) * ∫ x, f (r • x) := by
  simpa [smul_inv_smul₀ hr.ne',E,Complex.real_smul] using
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
      (fun x => f (r • x)) hr.le

lemma scale_pair (f : E N × E M → ℂ) (hf : Continuous f) (hk : HasCompactSupport f)
    (i : Idx) : (∫ p, f p) =
      (↑(R i ^ N * S i ^ M) : ℂ) * ∫ p : E N × E M, f (R i • p.1,S i • p.2) := by
  let g := fun p : E N × E M => f (R i • p.1,S i • p.2)
  have hr := zero_lt_one.trans_le (r1 i)
  have hs := zero_lt_one.trans_le (s1 i)
  have hg : HasCompactSupport g := hk.comp_homeomorph
    ((Homeomorph.smul (Units.mk0 _ hr.ne')).prodCongr (Homeomorph.smul (Units.mk0 _ hs.ne')))
  have hc : Continuous g := by unfold g; fun_prop
  change (∫ p, f p ∂volume.prod volume) = _ * ∫ p, g p ∂volume.prod volume
  rw [integral_prod _ (hf.integrable_of_hasCompactSupport hk),
    integral_prod _ (hc.integrable_of_hasCompactSupport hg),scale_integral _ hr,
    Complex.ofReal_mul,mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  exact scale_integral _ hs

lemma scale_block (f : Block N M n → ℂ) (hf : Continuous f) (hk : HasCompactSupport f)
    (i : Idx) :
    (∫ u, f u) = (↑(R i ^ N * S i ^ M) : ℂ) * ∫ h, f (blockAt i h) := by
  let g := f ∘ perm n N M
  have hg : Continuous g := hf.comp (perm n N M).continuous
  have hs := hk.comp_homeomorph (perm n N M)
  have hc := hg.comp (scaling n N M i).continuous
  have ht := hs.comp_homeomorph (scaling n N M i)
  rw [block_integral]
  change (∫ p, g p ∂volume.prod volume) =
    _ * ∫ p, (g ∘ scaling n N M i) p ∂volume.prod volume
  rw [integral_prod _ (hg.integrable_of_hasCompactSupport hs),
    integral_prod _ (hc.integrable_of_hasCompactSupport ht),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  exact scale_pair (fun p => g (y,p)) (hg.comp (continuous_const.prodMk continuous_id))
    (sliceSupport hs.isCompact Subset.rfl y) i

def leg (P : Global n N) (α : E N → ℂ) (j : ℕ) (q : BaseFreq n n N) :=
  wave P q * ann α j q.2

lemma ann_annular (ha : FrequencyCutoff α) (j : ℕ) : annular (ann α j) := by
  have he (i : ℕ) : ∀ᶠ θ in 𝓝 (0 : E N), zoom α i θ = 1 := by
    have h : Tendsto (fun θ : E N => eps i • θ) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun θ : E N => eps i • θ) by fun_prop).tendsto 0
    exact h.eventually ha.2.2
  refine ⟨(ann_regular ha j).1,(ann_regular ha j).2,?_⟩
  filter_upwards [he j,he (j+1)] with θ ht ht'
  simp [ann,ht,ht']

lemma leg_regular (P : Global n N) (ha : FrequencyCutoff α) (j : ℕ) :
    Continuous (leg P α j) ∧ HasCompactSupport (leg P α j) := by
  obtain ⟨K,hK,hk,hs⟩ := commonShell P (ann_annular ha j)
  obtain ⟨φ,hφ,he⟩ := extendedPhase P hk hK
  have hs' := hs 1 zero_lt_one
  have eq : leg P α j = fun q => phaseFactor (n+n) N * Complex.exp (Complex.I * φ q) *
      shellWeight P (ann α j) 1 q := by
    funext q
    by_cases h : q ∈ tsupport (shellWeight P (ann α j) 1)
    · rw [(he _ (hs' h)).eq_of_nhds]
      simp only [leg,wave,shellWeight,one_smul]
      ring
    have e := image_eq_zero_of_notMem_tsupport h
    simp only [shellWeight,one_smul] at e
    simp [leg,wave,shellWeight,mul_assoc,e]
  rw [eq]
  have ha' : Continuous P.a := continuousOn_univ.mp (P.rep.2.2.2.1.1.1.continuousOn.mono
    (by intro p _; exact ⟨⟨trivial,trivial⟩,trivial⟩))
  have hb := (ann_regular ha j).1.continuous
  have hc := hφ.continuous
  exact ⟨by unfold shellWeight; fun_prop,
    (show HasCompactSupport (shellWeight P (ann α j) 1) from
      hk.of_isClosed_subset (isClosed_tsupport _) hs').mul_left⟩

def rawPair (P : Global n N) (Q : Global n M) (α : E N → ℂ) (β : E M → ℂ)
    (i : Idx) (z : Base n n) (u : Block N M n) :=
  leg P α i.1 ((z.1,u.2.2),u.1) * leg Q β i.2 ((u.2.2,z.2),u.2.1)

lemma raw_regular (P : Global n N) (Q : Global n M) (ha : FrequencyCutoff α)
    (hb : FrequencyCutoff β) (i : Idx) (z : Base n n) :
    Continuous (rawPair P Q α β i z) ∧ HasCompactSupport (rawPair P Q α β i z) := by
  obtain ⟨hl,hs⟩ := leg_regular P ha i.1
  obtain ⟨hr,ht⟩ := leg_regular Q hb i.2
  refine ⟨by unfold rawPair; fun_prop,?_⟩
  let F := fun p : BaseFreq n n N × BaseFreq n n M => (p.1.2,p.2.2,p.1.1.2)
  apply HasCompactSupport.of_support_subset_isCompact
    ((hs.isCompact.prod ht.isCompact).image (show Continuous F by unfold F; fun_prop))
  intro p h
  change leg P α i.1 ((z.1,p.2.2),p.1) * leg Q β i.2 ((p.2.2,z.2),p.2.1) ≠ 0 at h
  exact ⟨(((z.1,p.2.2),p.1),((p.2.2,z.2),p.2.1)),
    ⟨subset_tsupport _ (left_ne_zero_of_mul h),subset_tsupport _ (right_ne_zero_of_mul h)⟩,rfl⟩

def inc (P : Global n N) (α : E N → ℂ) (j : ℕ) :=
  cut P α (eps (j+1)) - cut P α (eps j)

lemma leg_eq (P : Global n N) (hn : 0 < N) (ha : FrequencyCutoff α) (i : ℕ) (z : Base n n) :
    (∫ θ, leg P α i (z,θ)) = inc P α i z := by
  simp only [inc,Pi.sub_apply,cut,phaseCutoffKernel,ite_eq_right hn.ne',
    Module.finrank_prod,show Module.finrank ℝ (E n) = n by simp [E],euclideanVolume]
  rw [← mul_sub,← integral_sub (cutIntegrable P hn.ne' ha z (eps_pos _))
    (cutIntegrable P hn.ne' ha z (eps_pos _)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  simp only [leg,wave,ann,zoom,Pi.sub_apply]
  ring

lemma raw_eq (P : Global n N) (Q : Global n M) (hn : 0 < N) (hm : 0 < M)
    (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) (i : Idx) (z : Base n n) :
    (∫ u, rawPair P Q α β i z u) = compose (inc P α i.1) (inc Q β i.2) z := by
  obtain ⟨hc,hk⟩ := raw_regular P Q ha hb i z
  let g := rawPair P Q α β i z ∘ perm n N M
  have hi : Integrable g (volume.prod volume) :=
    (hc.comp (perm n N M).continuous).integrable_of_hasCompactSupport
      (hk.comp_homeomorph (perm n N M))
  rw [block_integral]
  change (∫ p, g p ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [← leg_eq P hn ha,← leg_eq Q hm hb]
  exact integral_prod_mul (μ := volume) (ν := volume)
    (fun θ => leg P α i.1 ((z.1,y),θ)) (fun η => leg Q β i.2 ((y,z.2),η))

set_option maxHeartbeats 700000 in
lemma high_eq (d : Data P Q) (hn : 0 < N) (hm : 0 < M)
    (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) (i : Idx) (z : Base n n) :
    highPiece d α β i z = compose (inc P α i.1) (inc Q β i.2) z -
      integrate volume (weight d (ann α i.1) (ann β i.2)) z := by
  obtain ⟨hc,hk⟩ := raw_regular P Q ha hb i z
  have hw := weight_smooth d (ann_regular ha i.1).1 (ann_regular hb i.2).1
  have hs := weight_compact d (α := ann α i.1) (β := ann β i.2) (Or.inl (ann_regular ha i.1).2)
  have ht := sliceSupport hs.isCompact Subset.rfl z
  have hf := hw.continuous.comp (continuous_const (y := z) |>.prodMk continuous_id)
  rw [← raw_eq P Q hn hm ha hb,integrate,← integral_sub (hc.integrable_of_hasCompactSupport hk)
    (sliceInt volume hw.continuous hs z),scale_block (fun u => rawPair P Q α β i z u - weight d (ann α i.1) (ann β i.2) (z,u)) (hc.sub hf) (hk.sub ht) i]
  unfold highPiece
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with h
  simp only [rawPair,leg,weight,masked,wave,mask,coord,highIntegrand,blockAt,R,S,
    ann_scale,mul_add Complex.I,Complex.exp_add]
  ring

end Physical

lemma compose_smooth {a b : Kernel n} (ha : Regular a) (hb : Regular b) :
    ContDiff ℝ ∞ (compose a b) := cross_smooth ha hb.swap

lemma compose_sub_left {a b c : Kernel n} (ha : Regular a) (hb : Regular b) (hc : Regular c) :
    compose (a-b) c = compose a c - compose b c := cross_sub ha hb hc.swap

lemma compose_sub_right {a b c : Kernel n} (ha : Regular a) (hb : Regular b) (hc : Regular c) :
    compose a (b-c) = compose a b - compose a c := by
  funext z
  have hi {k : Kernel n} (h : Regular k) := sliceInt volume
    (crossTerm_regular ha h.swap).1.continuous (crossTerm_regular ha h.swap).2 z
  change (∫ y, a (z.1,y) * (b (y,z.2) - c (y,z.2))) = _
  simp_rw [mul_sub]
  exact integral_sub (hi hb) (hi hc)

lemma full_telescope (P : Global n N) (Q : Global n M)
    (ha : FrequencyCutoff α) (hb : FrequencyCutoff β) (k : ℕ) (z : Base n n) :
    (∑ i ∈ squares k, compose (inc P α i.1) (inc Q β i.2) z) =
      full P Q α β k z - compose (cut P α (eps k)) (cut Q β (eps 0)) z -
      (compose (cut P α (eps 0)) (cut Q β (eps k)) z - full P Q α β 0 z) := by
  let F := fun i j => compose (cut P α (eps i)) (cut Q β (eps j)) z
  have hp := regular_cut P ha
  have hq := regular_cut Q hb
  have e (i j) : compose (inc P α i) (inc Q β j) z =
      (F (i+1) (j+1) - F (i+1) j) - (F i (j+1) - F i j) := by
    unfold inc
    rw [compose_sub_left (hp _) (hp _) ((hq _).sub (hq _)),
      compose_sub_right (hp _) (hq _) (hq _),compose_sub_right (hp _) (hq _) (hq _)]
    rfl
  rw [squares,Finset.sum_product]
  have row (i) : (∑ j ∈ Finset.range k, compose (inc P α i) (inc Q β j) z) =
      (F (i+1) k - F (i+1) 0) - (F i k - F i 0) := by
    simp only [e]
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub (F (i+1)),Finset.sum_range_sub (F i)]
  simp only [row]
  exact Finset.sum_range_sub (fun i => F i k - F i 0) k

lemma Summed.const {g : Kernel n} (hg : ContDiff ℝ ∞ g) : Summed (fun _ => g) :=
  ⟨fun _ => hg,g,hg,fun _ _ => tendsto_const_nhds⟩

lemma Summed.neg {f : ℕ → Kernel n} (h : Summed f) :
    Summed (fun k z => -f k z) := by
  obtain ⟨hf,g,hg,ht⟩ := h
  refine ⟨fun i => (hf i).neg,_,hg.neg,fun u v => ?_⟩
  simp only [neg_mul,integral_neg]
  exact (ht u v).neg

open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

set_option maxHeartbeats 900000 in
theorem remainder_conditional : Expected.remainder := by
  intro n N M hn hm P Q d T hT
  obtain ⟨β,hb⟩ := existsCut M
  obtain ⟨α,ha,h⟩ := high_limit d β hb
  have hp := regular_cut P ha
  have hq := regular_cut Q hb
  obtain ⟨hc,hk⟩ := lowMask_regular d ha hb
  let l := integrate volume (lowMask d α β)
  have hl : ContDiff ℝ ∞ l := integrateSmooth volume hc hk
  have hf : ContDiff ℝ ∞ (full P Q α β 0) := compose_smooth (hp 0) (hq 0)
  let rem := fun k z => (∑ i ∈ squares k, highPiece d α β i z) +
    compose (cut P α (eps k)) (cut Q β (eps 0)) z +
    compose (cut P α (eps 0)) (cut Q β (eps k)) z +
    -full P Q α β 0 z + -l z
  have hs : Summed rem :=
    ((((h.add (low_left P hn ha (hq 0))).add (low_right Q hm hb (hp 0))).add
      (Summed.const hf).neg).add (Summed.const hl).neg)
  have eq : ∀ᶠ k in atTop, ∀ z, rem k z = full P Q α β k z - d.matched α β k z := by
    filter_upwards [matched_sum d ha hb] with k he
    intro z
    unfold rem l
    simp only [high_eq d hn hm ha hb,Finset.sum_sub_distrib,full_telescope P Q ha hb,he]
    ring
  obtain ⟨hr,g,hg,ht⟩ := hs
  refine ⟨α,β,g,ha,hb,hg,fun u v => ?_⟩
  have hlim := full_limit (P := P) ha hb T hT u v
  have H := (tendsto_const_nhds (x := phaseAction P.K (T u) v) |>.sub hlim).add (ht u v)
  rw [sub_self,zero_add] at H
  apply H.congr'
  filter_upwards [eq] with k he
  have hi {a : Kernel n} (h : ContDiff ℝ ∞ a) :
      Integrable (fun z => a z * productTest v u z) :=
    (h.continuous.mul (productTest v u).contDiff.continuous).integrable_of_hasCompactSupport
      (productTest v u).hasCompactSupport.mul_left
  have hfull : ContDiff ℝ ∞ (full P Q α β k) := compose_smooth (hp k) (hq k)
  have hm' : d.matched α β k = fun z => full P Q α β k z - rem k z := by
    funext z
    rw [he]
    ring
  rw [hm']
  simp only [sub_mul,integral_sub (hi hfull) (hi (hr k))]
  ring

end JointExpansions.AN19.GraphMatchRemainder

theorem _root_.«JointExpansions».«AN19».«GraphMatchRemainder».«remainder» : _root_.«JointExpansions».«AN19».«GraphMatchRemainder».«Expected».«remainder» :=
  @_root_.«JointExpansions».«AN19».«GraphMatchRemainder».«remainder_conditional»
