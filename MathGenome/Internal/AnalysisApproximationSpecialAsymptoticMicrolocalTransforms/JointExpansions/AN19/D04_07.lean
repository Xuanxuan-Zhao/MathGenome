import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_07
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FredholmContinuation
import Mathlib.Analysis.Meromorphic.Order
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology
namespace JointExpansions.AN19
open private mult graph from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InitialResolvent
open private restriction extension from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FredholmContinuation
namespace Cut

variable {V ψ χ : E 3 → ℂ} {P W C S R : ResolventOp} {T U : ℂ → ResolventOp}

private lemma unique {z : ℂ} (h : isSchrodingerInverse V z S)
    (g : isSchrodingerInverse V z R) : S = R := by
  ext1 f
  exact (h f _).mp ((g f _).mpr rfl)

private lemma propagate (ht : MeromorphicOn T Set.univ) (hu : MeromorphicOn U Set.univ)
    (h : ∀ᶠ τ : ℝ in atTop, T =ᶠ[𝓝 ((τ : ℂ) * Complex.I)] U) (a : ℂ) :
    T =ᶠ[𝓝[≠] a] U := by
  obtain ⟨τ,hτ⟩ := h.exists
  have he : meromorphicOrderAt (T-U) ((τ : ℂ) * Complex.I) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hτ.filter_mono nhdsWithin_le_nhds] with z hz using sub_eq_zero.mpr hz
  have e := (ht.sub hu).meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ trivial (Set.mem_univ a) he
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp e] with z hz using sub_eq_zero.mp hz

private lemma initial (ht : cutContinuation V ψ T) (hp : actsBy ψ P) :
    ∀ᶠ τ : ℝ in atTop, ∀ᶠ z : ℂ in 𝓝 ((τ : ℂ) * Complex.I),
      ∃ S, isSchrodingerInverse V z S ∧ T z = P * S * P := by
  filter_upwards [ht.2] with τ hτ
  filter_upwards [hτ] with z hz
  obtain ⟨S,hS,e⟩ := hz
  refine ⟨S,hS,?_⟩
  ext1 f
  apply Lp.ext
  filter_upwards [e f (P f) (hp f),hp (S (P f))] with x hx hy using hx.trans hy.symm

private lemma absorb (hC : actsBy χ C) (hW : actsBy V W)
    (h : ∀ᵐ x ∂volume, χ x * V x = V x) : C * W = W ∧ W * C = W := by
  constructor
  · ext1 f
    apply Lp.ext
    filter_upwards [hC (W f),hW f,h] with x e d b
    change C (W f) x = _
    rw [e,d,← mul_assoc,b]
  · ext1 f
    apply Lp.ext
    filter_upwards [hW (C f),hC f,hW f,h] with x e d g b
    change W (C f) x = _
    rw [e,d,g,← mul_assoc,mul_comm (V x),b]

private lemma identity {z : ℂ} (hW : actsBy V W) (hs : isSchrodingerInverse V z S)
    (hr : isFreeInverse z R) :
    S = R - R * W * R + R * W * S * W * R := by
  have e : S = R - R * W * S := by
    ext1 f
    have h := (hs f _).mpr rfl
    rw [graph V W hW,hr.2,map_sub] at h
    exact h.symm
  have d : S = R - S * W * R := by
    ext1 f
    have h : S (f + W (R f)) = R f := by
      rw [← hs,graph V W hW,hr.2,add_sub_cancel_right]
    rw [map_add] at h
    exact eq_sub_of_add_eq h
  calc
    S = R - R * W * S := e
    _ = R - R * W * (R - S * W * R) := by rw [← d]
    _ = _ := by simp only [mul_sub,mul_assoc,sub_sub_eq_add_sub]; abel

private lemma localFree (B : Set (E 3)) (hb : MeasurableSet B) (hd : Bornology.IsBounded B) :
    ∃ (Q : ResolventOp) (H : ℂ → ResolventOp), actsBy (B.indicator (fun _ => 1)) Q ∧
      AnalyticOnNhd ℂ H Set.univ ∧ ∀ z R, isFreeInverse z R → H z = Q * R * Q := by
  obtain ⟨g,K,_,_,_,hk,_,ha⟩ := outgoingFreeGreen.2.1 B hb hd
  obtain ⟨D,hD⟩ := restriction B
  obtain ⟨L,hL⟩ := extension hb
  let Q := L.comp D
  have hQ (f : spaceL2) : ⇑(Q f) =ᵐ[volume] B.indicator (⇑f) := by
    filter_upwards [hL (D f),(ae_restrict_iff' hb).mp (hD f)] with x e d
    change L (D f) x = _
    by_cases b : x ∈ B <;> simp [e,b,d]
  refine ⟨Q,fun z => L.comp ((K (g z)).comp D),?_,?_,?_⟩
  · intro f
    filter_upwards [hQ f] with x e
    by_cases b : x ∈ B <;> simp [e,b]
  · exact ((differentiableOn_const L).clm_comp
      (ha.differentiableOn.clm_comp (differentiableOn_const D))).analyticOnNhd isOpen_univ
  intro z R hr
  ext1 f
  obtain ⟨F,hF,e⟩ := outgoingFreeGreen.2.2 B hb z R _ hr (hk z) (D f)
  have he : F = Q f := Lp.ext (hF.trans (hL (D f)).symm)
  subst F
  apply Lp.ext
  filter_upwards [hL (K (g z) (D f)),hQ (R (Q f)),(ae_restrict_iff' hb).mp e] with x u v w
  change L (K (g z) (D f)) x = Q (R (Q f)) x
  rw [u,v]
  by_cases b : x ∈ B <;> simp [b,w]

set_option maxHeartbeats 800000 in
private lemma compareCuts (hv : AEStronglyMeasurable V volume)
    (hC : ∃ c : ℝ, ∀ᵐ x ∂volume, ‖V x‖ ≤ c)
    {s : Set (E 3)} (hs : IsCompact s) (hsV : ∀ᵐ x ∂volume, x ∉ s → V x = 0)
    (hp : Continuous ψ) (hps : HasCompactSupport ψ)
    (hc : Continuous χ) (hcs : HasCompactSupport χ)
    (hcv : ∀ᵐ x ∂volume, χ x * V x = V x)
    (ht : cutContinuation V ψ T) (hu : cutContinuation V χ U) :
      (∃ (P W : ResolventOp) (A D F J : ℂ → ResolventOp),
        actsBy ψ P ∧ actsBy V W ∧
        AnalyticOnNhd ℂ A Set.univ ∧ AnalyticOnNhd ℂ D Set.univ ∧
        AnalyticOnNhd ℂ F Set.univ ∧ AnalyticOnNhd ℂ J Set.univ ∧
        (∀ z R, isFreeInverse z R → A z = P * R * P ∧
          D z = P * R * W ∧ F z = W * R * P ∧ J z = P * R * W * R * P) ∧
        ∀ a : ℂ, ∀ᶠ z in 𝓝[≠] a,
          T z = A z - J z + D z * U z * F z) ∧
      (∀ a, cutPole T a → cutPole U a) := by
  obtain ⟨c,hc'⟩ := hC
  obtain ⟨W,hW⟩ := mult volume V (memLp_top_of_bound hv c hc')
  obtain ⟨P,hP⟩ := mult volume ψ (hp.memLp_top_of_hasCompactSupport hps _)
  obtain ⟨C,hM⟩ := mult volume χ (hc.memLp_top_of_hasCompactSupport hcs _)
  obtain ⟨cw,wc⟩ := absorb hM hW hcv
  let B := s ∪ tsupport ψ
  have hb : IsCompact B := hs.union hps
  obtain ⟨Q,H,hQ,hH,eq⟩ := localFree B hb.measurableSet hb.isBounded
  obtain ⟨qw,wq⟩ := absorb hQ hW (by
    filter_upwards [hsV] with x hx
    by_cases b : x ∈ B
    · simp [b]
    · simp [hx (fun h => b (Or.inl h))])
  obtain ⟨qp,pq⟩ := absorb hQ hP (by
    filter_upwards with x
    by_cases b : x ∈ B
    · simp [b]
    · simp [image_eq_zero_of_notMem_tsupport (f := ψ) (show x ∉ tsupport ψ from
        fun h => b (Or.inr h))])
  let p : ℂ → ResolventOp := fun _ => P
  let w : ℂ → ResolventOp := fun _ => W
  let A := p * H * p
  let D := p * H * w
  let F := w * H * p
  let J := D * H * p
  have ap : AnalyticOnNhd ℂ p Set.univ := fun _ _ => analyticAt_const
  have aw : AnalyticOnNhd ℂ w Set.univ := fun _ _ => analyticAt_const
  have ha : AnalyticOnNhd ℂ A Set.univ := fun z b =>
    ((ap z b).mul (hH z b)).mul (ap z b)
  have hd : AnalyticOnNhd ℂ D Set.univ := fun z b =>
    ((ap z b).mul (hH z b)).mul (aw z b)
  have hf : AnalyticOnNhd ℂ F Set.univ := fun z b =>
    ((aw z b).mul (hH z b)).mul (ap z b)
  have hj : AnalyticOnNhd ℂ J Set.univ := fun z b =>
    ((hd z b).mul (hH z b)).mul (ap z b)
  have bridge (z : ℂ) (R : ResolventOp) (hr : isFreeInverse z R) :
      A z = P * R * P ∧ D z = P * R * W ∧ F z = W * R * P ∧
      J z = P * R * W * R * P := by
    simp only [A,D,F,J,p,w,Pi.mul_apply,eq z R hr]
    have e (X Y : ResolventOp) (x : X * Q = X) (y : Q * Y = Y) :
        X * (Q * R * Q) * Y = X * R * Y := by
      rw [← mul_assoc X,← mul_assoc X,x,mul_assoc _ Q,y]
    refine ⟨e P P pq qp,e P W pq qw,e W P wq qp,?_⟩
    rw [e P W pq qw]
    exact e _ _ (by rw [mul_assoc,wq]) qp
  have mg : MeromorphicOn (A - J + D * U * F) Set.univ := by
    intro a b
    exact ((ha a b).sub (hj a b)).meromorphicAt.add
      (((hd a b).meromorphicAt.smul (hu.1.1 a b)).smul (hf a b).meromorphicAt)
  have germ : ∀ a : ℂ, T =ᶠ[𝓝[≠] a] (A - J + D * U * F) := by
    apply propagate ht.1.1 mg
    filter_upwards [initial ht hP,initial hu hM,eventually_gt_atTop (0 : ℝ)] with τ t u pos
    have hpos : 0 < ((τ : ℂ) * Complex.I).im := by simpa
    filter_upwards [t,u,Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hpos)]
      with z tz uz hz
    obtain ⟨S,hS,te⟩ := tz
    obtain ⟨S',hS',ue⟩ := uz
    rw [unique hS' hS] at ue
    obtain ⟨R,hr,_⟩ := outgoingFreeGreen.1 z hz
    obtain ⟨a,d,f,j⟩ := bridge z R hr
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,a,d,f,j,te,ue]
    calc
      P * S * P = P * (R - R * W * R + R * W * S * W * R) * P := by
        rw [← identity hW hS hr]
      _ = _ := by
        simp only [mul_add,add_mul,mul_sub,sub_mul,mul_assoc]
        rw [← mul_assoc W C,wc,← mul_assoc C W,cw]
  refine ⟨⟨P,W,A,D,F,J,hP,hW,ha,hd,hf,hj,bridge,germ⟩,?_⟩
  intro a h pole
  obtain ⟨G,hG,g⟩ := pole
  apply h
  refine ⟨A - J + D * G * F,((ha a trivial).sub (hj a trivial)).add
    (((hd a trivial).mul hG).mul (hf a trivial)),?_⟩
  filter_upwards [germ a,g] with z e d
  simp only [e,Pi.add_apply,Pi.mul_apply,d]

end Cut
open Cut

theorem cutResolvent : Expected.cutResolvent := by
  intro V hv hc s hs hsV ψ hp hps
  have hmem := hp.memLp_top_of_hasCompactSupport hps volume
  have ball (B : Set (E 3)) (hb : MeasurableSet B) (hd : Bornology.IsBounded B)
      (bs : s ⊆ B) (bp : tsupport ψ ⊆ B) :
      ∃ (K : ℂ → restrictedL2 B →L[ℂ] restrictedL2 B)
        (M : restrictedL2 B →L[ℂ] restrictedL2 B)
        (R : spaceL2 →L[ℂ] restrictedL2 B) (L : restrictedL2 B →L[ℂ] spaceL2),
        (∀ z, isRestrictedGreen B z (K z)) ∧
        (∀ f, ∀ᵐ x ∂volume.restrict B, M f x = V x * f x) ∧
        (∀ f, ∀ᵐ x ∂volume.restrict B, R f x = ψ x * f x) ∧
        (∀ f, ∀ᵐ x ∂volume, L f x = ψ x * f x) ∧
        cutContinuation V ψ (fun z =>
          L.comp ((Ring.inverse (1 + K z * M)).comp ((K z).comp R))) := by
    have hV : ∀ᵐ x ∂volume, x ∉ B → V x = 0 :=
      hsV.mono fun _ h b => h (mt (@bs _) b)
    have hψ : ∀ᵐ x ∂volume, x ∉ B → ψ x = 0 :=
      Eventually.of_forall fun _ b => image_eq_zero_of_notMem_tsupport (mt (@bp _) b)
    obtain ⟨K,M,R,L,hk,_,hm,hr,hl,_,ht,hi⟩ :=
      fredholmContinuation B hb hd V hv hc hV ψ hmem hψ
    refine ⟨K,M,R,L,hk,hm,hr,hl,ht,?_⟩
    filter_upwards [hi] with τ hτ
    exact hτ.mono fun _ h => h.2
  refine ⟨?_,ball,?_,?_⟩
  · have h := hs.union hps
    obtain ⟨_,_,_,_,_,_,_,_,ht⟩ := ball _ h.measurableSet h.isBounded
      Set.subset_union_left Set.subset_union_right
    exact ⟨_,ht⟩
  · intro T U ht hu
    obtain ⟨P,hP⟩ := mult volume ψ hmem
    apply propagate ht.1.1 hu.1.1
    filter_upwards [initial ht hP,initial hu hP] with τ t u
    filter_upwards [t,u] with z tz uz
    obtain ⟨S,hS,e⟩ := tz
    obtain ⟨R,hR,d⟩ := uz
    rw [e,d,Cut.unique hS hR]
  intro χ hχ hχs hvχ T U ht hu
  obtain ⟨id,inc⟩ := compareCuts hv hc hs hsV hp hps hχ hχs hvχ ht hu
  exact ⟨id,inc,fun hvψ a => ⟨inc a,
    (compareCuts hv hc hs hsV hχ hχs hp hps hvψ hu ht).2 a⟩⟩

end JointExpansions.AN19
