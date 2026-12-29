import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.C01_03
open private ps padd raise neighborhood coord_len peq rpos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail
open private transfer smoothCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
variable {n : ℕ} {U : Set (E n)} {m : ℝ} {a b : Sym n}
local notation "V" => E n × E n

private lemma plus (ha : IsSymbol U m a) (hb : IsSymbol U m b) :
    IsSymbol U m (a+b) := by
  refine ⟨ha.1,ha.2.1.add hb.2.1,?_⟩
  intro K hk hc α β
  obtain ⟨C,hC,f⟩ := ha.2.2 K hk hc α β
  obtain ⟨D,hD,g⟩ := hb.2.2 K hk hc α β
  refine ⟨C+D,add_nonneg hC hD,fun x hx ξ => ?_⟩
  unfold mixed
  rw [padd (ha.1.prod isOpen_univ) ha.2.1 hb.2.1 _ (show (x,ξ) ∈ U ×ˢ Set.univ from ⟨hk hx,trivial⟩),
    Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (f x hx ξ) (g x hx ξ))

theorem asymptoticUniqueness : Expected.asymptoticUniqueness := by
  intro n U m a b c hb hc s
  obtain ⟨k,hk⟩ := exists_nat_gt (m-s)
  let N := k+1
  have hn : m - N ≤ s := by unfold N; push_cast; linarith
  specialize hb N (Nat.succ_pos _)
  specialize hc N (Nat.succ_pos _)
  rw [← sub_sub_sub_cancel_right b c (∑ j ∈ Finset.range N, a j)]
  have sm : ContDiffOn ℝ ∞ ((b - ∑ j ∈ Finset.range N, a j) - (c - ∑ j ∈ Finset.range N, a j)) (U ×ˢ Set.univ) := hb.2.1.sub hc.2.1
  refine ⟨hb.1,sm,?_⟩
  intro K hK hcomp α β
  obtain ⟨C,hC,f⟩ := hb.2.2 K hK hcomp α β
  obtain ⟨D,hD,g⟩ := hc.2.2 K hK hcomp α β
  refine ⟨C+D,add_nonneg hC hD,fun x hx ξ => ?_⟩
  apply le_trans _ (raise hn (add_nonneg hC hD) β ξ)
  rw [add_mul]
  unfold mixed
  have eq := padd (hb.1.prod isOpen_univ) sm hc.2.1
    ((coords α).map (fun v => (v, 0)) ++ (coords β).map (fun v => (0, v)))
    (show (x,ξ) ∈ U ×ˢ Set.univ from ⟨hK hx,trivial⟩)
  rw [sub_add_cancel, Pi.add_apply] at eq
  rw [← sub_eq_iff_eq_add.mpr eq]
  exact (norm_sub_le _ _).trans (add_le_add (f x hx ξ) (g x hx ξ))

private lemma cutoff (n : ℕ) : ∃ χ : E n → ℂ, SymbolCutoff χ ∧
    (∀ ξ, ‖ξ‖ ≤ 1 → χ ξ = 0) ∧ (∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 1) := by
  let f : ContDiffBump (0 : E n) := ⟨1,2,zero_lt_one,one_lt_two⟩
  let χ := fun x => 1 - (f x : ℂ)
  have hz : ∀ ξ, ‖ξ‖ ≤ 1 → χ ξ = 0 := by
    intro ξ h
    simp [χ, f.one_of_mem_closedBall (x := ξ) (by simpa [Metric.mem_closedBall,f] using h)]
  have ho : ∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 1 := by
    intro ξ h
    simp [χ, f.zero_of_le_dist (x := ξ) (by simpa [f] using h)]
  refine ⟨χ,⟨contDiff_const.sub (Complex.ofRealCLM.contDiff.comp f.contDiff),?_,
    2,fun ξ h => ho ξ h.le⟩,hz,ho⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E n) zero_lt_one] with ξ h
  exact hz ξ (by simpa [Metric.mem_ball] using (Metric.mem_ball.mp h).le)

theorem asymptoticSummation : Expected.asymptoticSummation := by
  intro n U m a ha
  obtain ⟨χ,hχ,hz,ho⟩ := cutoff n
  have hu := (ha 0).1
  haveI := hu.locallyCompactSpace
  let L := CompactExhaustion.choice U
  let K := fun j => Subtype.val '' L j
  have hk (j) : K j ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hc (j) : IsCompact (K j) := (L.isCompact j).image continuous_subtype_val
  have he : ∀ S ⊆ U, IsCompact S → ∀ᶠ j in atTop, S ⊆ K j := by
    intro S hs hS
    have eq : (Subtype.val : U → E n) '' (Subtype.val ⁻¹' S) = S :=
      Set.image_preimage_eq_of_subset (by simpa using hs)
    obtain ⟨i,hi⟩ := L.exists_superset_of_isCompact (s := Subtype.val ⁻¹' S)
      (Subtype.isCompact_iff.mpr (eq.symm ▸ hS))
    filter_upwards [eventually_ge_atTop i] with j hj
    exact eq ▸ Set.image_mono (hi.trans (L.subset hj))
  obtain ⟨R,hr,_,_,ht⟩ := SummationTail.summationTail (fun j _ => ha j) hk hc he hχ.1 hz ho
  let F := fun j => cutTerm χ (R j) (a j)
  let T : ℕ → Sym n := fun N z => ∑' j, if N < j then F j z else 0
  have step (N : ℕ) (z : E n × E n) (h : 2 * R (N+1) < ‖z.2‖) :
      T N z = a (N+1) z + T (N+1) z := by
    have hp : 0 < R (N+1) := lt_of_lt_of_le (by positivity) (hr _)
    have e : F (N+1) z = a (N+1) z := by
      have hh : 2 ≤ ‖(R (N+1))⁻¹ • z.2‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),inv_mul_eq_div,le_div_iff₀ hp]
        exact h.le
      simp [F,cutTerm,ho _ hh]
    obtain ⟨t,ht',J,hJ⟩ := neighborhood hz hr z.2
    have st : Summable (fun j => if N+1 < j then F j z else 0) := by
      apply summable_of_ne_finset_zero (s := Finset.range J)
      intro j hj
      simp [F,cutTerm,hJ j (le_of_not_gt (mt Finset.mem_range.mpr hj)) z.2 (mem_of_mem_nhds ht')]
    have si : Summable (fun j => if j = N+1 then F j z else 0) := by
      apply summable_of_ne_finset_zero (s := {N+1})
      intro j hj
      simp [show j ≠ N+1 by simpa using hj]
    unfold T
    rw [← e, ← tsum_ite_eq (N+1) (fun j => F j z), ← si.tsum_add st]
    apply tsum_congr
    intro j
    split_ifs <;> first | omega | simp only [add_zero,zero_add]
  let b := a 0 + T 0
  have hb : IsSymbol U m b := plus (by simpa using ha 0) (by simpa [T,F] using ht 0)
  refine ⟨b,hb,?_,?_⟩
  · have eq (k : ℕ) : ∃ r : ℝ, ∀ z : E n × E n, r < ‖z.2‖ →
        (b - ∑ j ∈ Finset.range (k+1), a j) z = T k z := by
      induction k with
      | zero => exact ⟨0,fun z _ => by simp [b]⟩
      | succ k ih =>
        obtain ⟨r,h⟩ := ih
        refine ⟨max r (2*R (k+1)),fun z hz' => ?_⟩
        obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hz'
        rw [Finset.sum_range_succ,← sub_sub,Pi.sub_apply,h z h₁,step k z h₂,add_sub_cancel_left]
    rintro (_|k) hN
    · omega
    obtain ⟨r,h⟩ := eq k
    refine transfer hu ?_ (plus (ha (k+1)) (ht (k+1))).2.2 (max r (2*R (k+1))) ?_
    · apply hb.2.1.sub
      simp only [show (∑ j ∈ Finset.range (k+1), a j) =
          (fun z => ∑ j ∈ Finset.range (k+1), a j z) by ext; simp]
      exact ContDiffOn.sum fun j _ => (ha j).2.1
    · intro z hz'
      obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hz'
      exact (h z h₁).trans (step k z h₂)
  · intro z h
    simp [b,T,F,cutTerm,h]

private lemma dh (hu : IsOpen U) (h : HomogeneousOn U m a)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ {ξ | ξ ≠ 0}))
    {x ξ : E n} (hx : x ∈ U) (hξ : ξ ≠ 0) {r : ℝ} (hr : 0 < r) (v : V) :
    fderiv ℝ a (x,r • ξ) (v.1,r • v.2) = (r ^ m : ℝ) • fderiv ℝ a (x,ξ) v := by
  let L : V →L[ℝ] V := (ContinuousLinearMap.id ℝ (E n)).prodMap
    (r • ContinuousLinearMap.id ℝ (E n))
  have op : IsOpen (U ×ˢ {ξ : E n | ξ ≠ 0}) := hu.prod isOpen_ne
  have he : a ∘ L =ᶠ[𝓝 (x,ξ)] fun z => (r ^ m : ℝ) • a z := by
    filter_upwards [op.mem_nhds (show (x,ξ) ∈ U ×ˢ {y | y ≠ 0} from ⟨hx,hξ⟩)] with z hz
    exact h _ hz.1 _ hz.2 r hr
  have hd : DifferentiableAt ℝ a (L (x,ξ)) :=
    (ha.contDiffAt (op.mem_nhds (x := L (x,ξ)) ⟨hx,smul_ne_zero hr.ne' hξ⟩)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ a (x,ξ) :=
    (ha.contDiffAt (op.mem_nhds (x := (x,ξ)) ⟨hx,hξ⟩)).differentiableAt (by simp)
  have eq := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hd L.differentiableAt,L.fderiv,fderiv_fun_const_smul hd'] at eq
  exact DFunLike.congr_fun eq v

private lemma mixedHom (hu : IsOpen U) (h : HomogeneousOn U m a)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ {ξ | ξ ≠ 0})) (α β : MI n) :
    HomogeneousOn U (m - (∑ i, β i : ℕ)) (mixed α β a) := by
  have op : IsOpen (U ×ˢ {ξ : E n | ξ ≠ 0}) := hu.prod isOpen_ne
  have hf (l : List (E n)) : HomogeneousOn U (m - l.length)
      (partials (l.map (fun v => (0,v))) a) := by
    induction l with
    | nil => simpa [partials] using h
    | cons v l ih =>
      intro x hx ξ hξ r hr
      have e := dh hu ih (ps op ha _) hx hξ hr (0,v)
      simp only at e
      rw [show ((0,r • v) : V) = r • ((0,v) : V) by simp, map_smul] at e
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,← sub_sub,Real.rpow_sub_one hr.ne',
        div_eq_inv_mul,mul_smul]
      have e' := congrArg (fun c : ℂ => r⁻¹ • c) e
      rw [inv_smul_smul₀ hr.ne'] at e'
      exact e'
  unfold mixed
  rw [← coord_len β]
  generalize coords α = l
  induction l with
  | nil => exact hf _
  | cons v l ih =>
    intro x hx ξ hξ r hr
    have e := dh hu ih (ps op ha _) hx hξ hr (v,0)
    simp only [smul_zero] at e
    exact e

private lemma cutoffSymbol {χ : E n → ℂ} (hu : IsOpen U) (h : HomogeneousOn U m a)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ {ξ | ξ ≠ 0})) (hc : SymbolCutoff χ) :
    IsSymbol U m (fun z => χ z.2 * a z) := by
  let f : Sym n := fun z => χ z.2 * a z
  have hf : ContDiffOn ℝ ∞ f (U ×ˢ Set.univ) :=
    fun z hz => (smoothCut hu ha hc hz.1).contDiffWithinAt
  refine ⟨hu,hf,?_⟩
  intro K hk hK α β
  let s := m - (∑ i, β i : ℕ)
  obtain ⟨R,hR⟩ := hc.2.2
  have w : Continuous (fun z : V => rho z.2 ^ s) := by
    have t : Continuous (fun z : V => rho z.2) := by unfold rho; fun_prop
    exact t.rpow_const (fun z => Or.inl (rpos z.2).ne')
  have cf : ContinuousOn (mixed α β f) (U ×ˢ Set.univ) := (ps (hu.prod isOpen_univ) hf _).continuousOn
  obtain ⟨D,hd⟩ := (hK.prod (isCompact_closedBall (0 : E n) (max R 1))).exists_bound_of_continuousOn
    ((cf.norm.div w.continuousOn (fun z _ => (Real.rpow_pos_of_pos (rpos z.2) s).ne')).mono
      (Set.prod_mono hk (Set.subset_univ _)))
  let A : Set (E n) := Metric.closedBall 0 1 ∩ {ξ | 1/2 ≤ ‖ξ‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hA' : A ⊆ {ξ | ξ ≠ 0} := by
    rintro ξ ⟨_,hξ⟩
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hξ)
  have ca : ContinuousOn (mixed α β a) (U ×ˢ {ξ | ξ ≠ 0}) :=
    (ps (hu.prod isOpen_ne) ha _).continuousOn
  obtain ⟨C,he⟩ := (hK.prod hA).exists_bound_of_continuousOn (ca.mono (Set.prod_mono hk hA'))
  refine ⟨max 0 (max C D),le_max_left _ _,?_⟩
  intro x hx ξ
  change ‖mixed α β f (x,ξ)‖ ≤ _ * rho ξ ^ s
  have hp := rpos ξ
  have hp' := Real.rpow_pos_of_pos hp s
  by_cases hr : max R 1 < ‖ξ‖
  · obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
    let η := (rho ξ)⁻¹ • ξ
    have hη : η ∈ A := by
      have e : ‖η‖ = ‖ξ‖ / rho ξ := by
        unfold η; rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]
      simp only [A,Set.mem_inter_iff,Metric.mem_closedBall,dist_zero_right,Set.mem_ofPred_eq,e,
        div_le_iff₀ hp,le_div_iff₀ hp,one_mul]
      constructor
      · exact Real.le_sqrt_of_sq_le (by linarith)
      · have hl : rho ξ ≤ 2 * ‖ξ‖ := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
        linarith
    have eq : f =ᶠ[𝓝 (x,ξ)] a := by
      filter_upwards [(continuousAt_snd (p := (x,ξ))).norm.eventually (lt_mem_nhds h₁)] with z hz
      simp [f,hR z.2 hz]
    have e : mixed α β f (x,ξ) = mixed α β a (x,ξ) := (peq eq _).eq_of_nhds
    have hm := mixedHom hu h ha α β x (hk hx) η (hA' hη) _ hp
    rw [show rho ξ • η = ξ from smul_inv_smul₀ hp.ne' ξ] at hm
    rw [e,hm,norm_smul,Real.norm_of_nonneg hp'.le,mul_comm]
    exact mul_le_mul_of_nonneg_right ((he (x,η) ⟨hx,hη⟩).trans
      (le_max_of_le_right (le_max_left _ _))) hp'.le
  · rw [← div_le_iff₀ hp']
    exact le_max_of_le_right (le_max_of_le_right ((le_abs_self _).trans
      (hd (x,ξ) ⟨hx, by simpa [Metric.mem_closedBall] using le_of_not_gt hr⟩)))

theorem homogeneousRealization : Expected.homogeneousRealization := by
  intro n U m a hu ha
  obtain ⟨χ,hχ,_,_⟩ := cutoff n
  let f : ℕ → Sym n := fun j z => χ z.2 * a j z
  have hf (j : ℕ) : IsSymbol U (m - j) (f j) :=
    cutoffSymbol hu (ha j).1 (ha j).2 hχ
  obtain ⟨b,hb,hr,hz⟩ := asymptoticSummation hf
  have h : ClassicalExpansion U m b χ a := by
    refine ⟨hb,hχ,ha,fun N hN => ?_⟩
    have eq : remainderSym b χ a N = b - ∑ j ∈ Finset.range N, f j := by
      funext z
      simp [remainderSym,f,Finset.sum_apply]
    rw [eq]
    exact hr N hN
  exact ⟨b,⟨χ,h⟩,fun _ hψ => C01_01.change_cutoff h hψ,
    fun z hzero => hz z (fun j => by simp [f,hzero])⟩

end JointExpansions.AN19.C01_03
