import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatPushEvaluation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_FLAT_PROPERTIES
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalPush
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set UniformSpace TopologicalSpace
open scoped Topology NNReal ContDiff
namespace A056.Flat
open SmoothPush (supMap)
open IntegerFlatMetric (testBound)
open private smoothPull from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorCalculus
variable {N : ℕ} {m : ℤ} {L : ℝ≥0} {f g : E N → E N} {χ : E N → ℝ}

private def size (L : ℝ≥0) (α : AmbientTest N m) :=
  (L : ℝ)^m.toNat * ‖supMap N m α‖

private lemma pullSize (hl : LipschitzWith L g) (α : AmbientTest N m) (x : E N) :
    ‖formPullback m g α x‖ ≤ size L α := by
  rw [formPullback, ← comass_eq_norm]
  refine (pullback_bound _ _).trans ?_
  rw [comass_eq_norm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hl) _)
    ((supMap N m α).norm_coe_le_norm _) (norm_nonneg _) (by positivity)

private lemma prodBound {k : ℕ} {β : E N → Covector N k} {x : E N}
    (hc : DifferentiableAt ℝ χ x) (hb : DifferentiableAt ℝ β x) :
    ‖extDeriv (n := k) (fun y => χ y • β y) x‖ ≤
      ‖fderiv ℝ χ x‖ * ‖β x‖ + ‖χ x‖ * ‖extDeriv (n := k) β x‖ := by
  rw [extDeriv_product hc hb]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_smul_le _ _))
  let B : E N → Covector N (↑(k+1)-1) := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact β
  have hB : HEq B β := by
    unfold B
    have aux {A B : Type} (h : A = B) (b : B) : HEq (Eq.mpr h b) b := by cases h; rfl
    exact (aux _ _).trans ((aux _ _).trans (aux _ _))
  have he : ‖B x‖ = ‖β x‖ := by
    have aux {i j : ℤ} (e : i = j) {a : E N → Covector N i} {b : E N → Covector N j}
        (h : HEq a b) : ‖a x‖ = ‖b x‖ := by cases e; cases eq_of_heq h; rfl
    exact aux (by omega) hB
  have h := wedge_bound (↑(k+1)) (fderiv ℝ χ x) (B x)
  rw [comass_eq_norm, comass_eq_norm, he] at h
  exact h

private lemma uniformBound {T : AmbientCurrent N m}
    (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h1 : ∀ x ∈ currentSupport T, χ =ᶠ[𝓝 x] fun _ => 1)
    (L : ℝ≥0) (α : AmbientTest N m) :
    ∃ C : ℝ, ∀ g : E N → E N, ContDiff ℝ ∞ g → LipschitzWith L g →
      testBound (cutoffPullback g χ α) ≤ C := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨D,hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hs.continuous_fderiv (by simp))
  have b : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have d : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨max (B * size L α) (D * size L α + B * size L (formD ⊤ m α)), fun g hg hl => ?_⟩
  have h : IsPushCutoff T g χ := ⟨hs,hc,h1,fun _ _ => hg.contDiffAt⟩
  unfold testBound
  simp only [comass_eq_norm]
  apply max_le_max
  · apply ciSup_le
    intro x
    rw [cutoffPullback_apply h]
    exact (norm_smul_le _ _).trans (mul_le_mul (hB x) (pullSize hl α x) (norm_nonneg _) b)
  · apply ciSup_le
    intro x
    cases m with
    | negSucc k =>
      rw [formD_endpoint (Or.inl (by omega))]
      change ‖(0 : Covector N (Int.negSucc k + 1))‖ ≤ _
      rw [norm_zero]
      unfold size
      positivity
    | ofNat k =>
      have he : ⇑(cutoffPullback g χ α) = fun y => χ y • formPullback k g α y :=
        funext (cutoffPullback_apply h α)
      erw [formD_apply,he]
      refine (prodBound (k := k) (hs.differentiable (by simp) x)
        ((smoothPull (k := k) hg.contDiffAt α.contDiff.contDiffAt).differentiableAt
          (by simp))).trans (add_le_add
            (mul_le_mul (hD x) (pullSize hl α x) (norm_nonneg _) d)
            (mul_le_mul (hB x) ?_ (norm_nonneg _) b))
      rw [pullback_d (k := k) (α.contDiff.differentiable (by simp) _)
        (hg.contDiffAt.of_le (by simp))]
      have ha := pullSize hl (formD ⊤ (Int.ofNat k) α) x
      change ‖formPullback _ g (⇑(formD ⊤ (Int.ofNat k) α)) x‖ ≤ _ at ha
      rw [show ⇑(formD ⊤ (Int.ofNat k) α) = extDeriv (n := k) α from funext (formD_apply α)] at ha
      exact ha

private lemma compactBox {K : Set (E N)} (hk : IsChainBox K) : IsCompact K := by
  obtain ⟨a,b,_,rfl⟩ := hk
  exact (isCompact_Icc (a := ⇑a) (b := ⇑b)).image (PiLp.continuous_toLp 2 (fun _ => ℝ)) |>.of_isClosed_subset
    (by simp only [Set.ofPred_forall]; exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop))
    (fun x hx => ⟨⇑x, ⟨fun i => (hx i).1,fun i => (hx i).2⟩,rfl⟩)

private abbrev reg (f : E N → E N) := Smoothing.smooth (Smoothing.byFunction univ f)

private lemma regSmooth (hl : LipschitzWith L f) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (reg f t) := by
  have h := ((Smoothing.functionSmooth univ f isOpen_univ
    (hl.continuous.locallyIntegrable.locallyIntegrableOn _)).1 _ ht).1
  simpa [Smoothing.inside,contDiffOn_univ] using h

private lemma smoothLimit {T S : AmbientCurrent N m} (ht : IsCompact (currentSupport T))
    (hl : LipschitzWith L f) (hp : IsPushLimit T f S)
    (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h1 : ∀ x ∈ currentSupport T, χ =ᶠ[𝓝 x] fun _ => 1) (α : AmbientTest N m) :
    Tendsto (fun t => T (cutoffPullback (reg f t) χ α)) (𝓝[>] 0) (𝓝 (S α)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  let t := fun j => if 0 < u j then u j else 1
  have he : u =ᶠ[atTop] t := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp hu).2] with j hj
    exact (if_pos (show 0 < u j from hj)).symm
  have hpos (j) : 0 < t j := by unfold t; split <;> positivity
  obtain ⟨V,hv,hi,_⟩ := exists_compact_between ht isOpen_univ (subset_univ _)
  refine ((hp α).2 (fun j => reg f (t j)) (fun _ => χ)
    ⟨⟨V,⟨hv,hi⟩,(Smoothing.uniform univ f isOpen_univ hl.continuous.continuousOn V hv
      (subset_univ _)).seq_tendstoUniformlyOn t (hu.congr' he), L,L.coe_nonneg,
      fun j _ _ => ⟨(regSmooth hl (hpos j)).contDiffAt,
        norm_fderiv_le_of_lipschitz ℝ (Smoothing.lipschitz f L hl _ (hpos j))⟩⟩,
      fun j => ⟨hs,hc,h1,fun _ _ => (regSmooth hl (hpos j)).contDiffAt⟩⟩).congr' ?_
  filter_upwards [he] with j hj
  exact congrArg (fun r => T (cutoffPullback (reg f r) χ α)) hj.symm

private lemma approxInBox {K : Set (E N)} (hk : IsChainBox K)
    {A : Chain N m} (ha : A ∈ inSet K m) :
    ∃ D : ℕ → PolyhedralChain N m, (∀ i, (D i).val ∈ polyhedralIn K m) ∧
      Tendsto (fun i => embed (D i)) atTop (𝓝 A) := by
  obtain ⟨_,_,hb⟩ := boxes
  obtain ⟨_,_,_,_,_,_,_,_,P,F,hf,h⟩ := hb hk
  obtain ⟨x,hx,hd⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe A)
  choose D hD using hx
  rw [show x = fun i => embed (D i) from funext fun i => (hD i).symm] at hd
  have hu := ((hf m).1.continuous.tendsto A).comp hd
  rw [((h m).2.2 A ha).1] at hu
  refine ⟨fun i => P m (D i),fun _ => (h m).1 _,?_⟩
  change Tendsto (fun i => F m (embed (D i))) atTop (𝓝 A) at hu
  simpa only [fun T => ((hf m).2.1 T).2] using hu

private lemma evalLimit {K : Set (E N)} (hk : IsChainBox K)
    {P F} (hl : LipschitzWith L f) (hp : ExtendsPush f L P F)
    {A : Chain N m} (ha : A ∈ inSet K m)
    (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h1 : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) (α : AmbientTest N m) :
    Tendsto (fun t => pairing (cutoffPullback (reg f t) χ α) A)
      (𝓝[>] 0) (𝓝 (pairing α (F m A))) := by
  have hk' := (compactBox hk).isClosed
  obtain ⟨C,hC⟩ := uniformBound (T := toCurrent N m A) hs hc
    (fun x hx => h1 x (toCurrent_support hk' ha hx)) L α
  obtain ⟨D,hd,ht⟩ := approxInBox hk ha
  have ht1 := (ht.const_sub A).norm.mul_const C
  rw [sub_self,norm_zero,zero_mul] at ht1
  have ht2 := ((pairing_continuous α).comp (hp m).1.continuous).continuousAt.tendsto.comp ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨i,hi,hi'⟩ := ((ht1.eventually (gt_mem_nhds he)).and
    (Metric.tendsto_nhds.mp ht2 _ he)).exists
  change ‖A - embed (D i)‖ * C < ε / 3 at hi
  change dist (pairing α (F m (embed (D i)))) (pairing α (F m A)) < ε / 3 at hi'
  rw [((hp m).2.1 _).2,pairing_embed] at hi'
  obtain ⟨hsupp,_,hsub⟩ := PolyhedralOperations.support (D i)
  have ht3 := smoothLimit hsupp hl ((hp m).2.1 (D i)).1 hs hc
    (fun x hx => h1 x ((hsub K hk').mp (hd i) hx)) α
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp ht3 _ he] with t htpos hti
  let β := cutoffPullback (reg f t) χ α
  have hβ : testBound β ≤ C := hC _ (regSmooth hl htpos) (Smoothing.lipschitz f L hl _ htpos)
  have hdiff : dist (pairing β A) ((D i).val β) < ε / 3 := by
    rw [Real.dist_eq,← pairing_embed,← map_sub]
    exact ((pairing_bound β _).trans (mul_le_mul_of_nonneg_left hβ (norm_nonneg _))).trans_lt hi
  exact (dist_triangle _ ((D i).val β) _).trans_lt
    ((add_lt_add hdiff ((dist_triangle _ ((P m (D i)).val α) _).trans_lt
      (add_lt_add hti hi'))).trans_le (by linarith))

theorem pushEvaluation : Spec.pushEvaluation := by
  refine ⟨metricLaws,boundaryClosed,?_⟩
  intro N m K f L P F hk hl _ hp T he hc A ha
  have hT : T = toCurrent N m := by
    apply AddMonoidHom.ext
    intro B
    apply ContinuousLinearMap.ext
    intro α
    change T B α = pairing α B
    refine Completion.induction_on B (isClosed_eq (hc α) (pairing_continuous α)) ?_
    intro D
    change T (embed D) α = pairing α (embed D)
    rw [he,pairing_embed]
  subst T
  refine ⟨fun _ hs hs' h1 α => evalLimit hk hl hp ha hs hs' h1 α,?_⟩
  have hK := compactBox hk
  obtain ⟨χ,hs,hs',_,h1,_⟩ := pullback_cutoff (U := ⊤) (f := id) m
    (α := fun _ => 0) hK (subset_univ _) contDiff_id.contDiffOn
    (fun _ _ => contDiffAt_const)
  have lim (α : AmbientTest N m) :
      Tendsto (fun t => toCurrent N m A (cutoffPullback (reg f t) χ α))
        (𝓝[>] 0) (𝓝 (toCurrent N m (F m A) α)) :=
    evalLimit hk hl hp ha hs hs' h1 α
  constructor
  · intro hn
    have sub := toCurrent_support hK.isClosed ha
    have ht := hK.of_isClosed_subset (SmoothPush.closedSupport _) sub
    obtain ⟨S,hS,_⟩ := NormalPush.push ⟨ht,hn⟩ hl
    have eq : toCurrent N m (F m A) = S := by
      apply ContinuousLinearMap.ext
      intro α
      exact tendsto_nhds_unique (lim α) (smoothLimit ht hl hS.1 hs hs'
        (fun x hx => h1 x (sub hx)) α)
    rw [eq]
    exact hS.1
  · intro hz
    apply ContinuousLinearMap.ext
    intro α
    have h := lim α
    rw [hz] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

end A056.Flat
