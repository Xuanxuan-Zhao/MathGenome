import Mathlib.Analysis.Normed.Module.Normalize
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DiagonalWavefront
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeightedMapping
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Diagonal
open KernelLimit CompactSymbolTransform AmplitudeReduction Bookkeeping
variable {n : ℕ} {U : Opens (E n)} {m : ℝ} {K : Kernel U}
  {X Y : Set (E n)} {p : Amplitude n}

def slice (a : Sym n) (w : Base n) :=
  fourier (fun x => a (x,-w.2)) (w.1 + w.2)

set_option maxHeartbeats 1200000 in
theorem identity (hp : IsAmplitude U m p) (hk : IsAmplitudeKernel p K)
    (χ : KernelTest U) (hX : IsCompact X) (hY : IsCompact Y)
    (hq : Supported X Y m (scaleBase χ p)) (w : Base n) :
    K (modulate χ w) = slice (symbol (scaleBase χ p)) w := by
  let q := scaleBase χ p
  let ξ := -w.2
  let e := fun x => Complex.exp (-Complex.I * (dot x (w.1 + w.2) : ℂ))
  let f := fun η x => e x * transform q η (x,ξ + η)
  have hf : Continuous (Function.uncurry f) := by
    have he : Continuous e := by unfold e dot; fun_prop
    exact (he.comp (continuous_snd : Continuous (fun t : Base n => t.2))).mul ((transform_cont hX hY hq).comp
      (show Continuous (fun t : Base n => (t.1,t.2,ξ + t.1)) by fun_prop))
  have hi : Integrable (Function.uncurry f) := by
    obtain ⟨B,hB,b⟩ := shifted_bound decay hX hY hq 0 0
    have hz : coords (0 : MI n) = [] := by simp [coords, List.flatMap_eq_nil_iff]
    have bd : ∀ x η, ‖transform q η (x,ξ + η)‖ ≤ B η * rho ξ ^ m := by
      intro x η
      simpa [mixed,hz,partials,degree,q] using b x ξ η
    have ix : Integrable (X.indicator (fun _ => (1 : ℝ))) (volume : Measure (E n)) :=
      (integrable_indicator_iff hX.measurableSet).mpr (integrableOn_const hX.measure_lt_top.ne)
    apply ((hB.mul_const (rho ξ ^ m)).mul_prod ix).mono' hf.aestronglyMeasurable
    filter_upwards with t
    change ‖e t.2 * transform q t.1 (t.2,ξ + t.1)‖ ≤
      B t.1 * rho ξ ^ m * X.indicator (fun _ => (1 : ℝ)) t.2
    by_cases ht : t.2 ∈ X
    · have he : ‖e t.2‖ = 1 := by
        unfold e
        rw [neg_mul,← mul_neg,mul_comm,← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I]
      rw [Set.indicator_of_mem ht, mul_one,norm_mul,he,one_mul]
      exact bd _ _
    · have eq (y ζ) : q (t.2,y,ζ) = 0 := by
        by_contra h
        exact ht (hq.2 _ _ _ h).1
      simp [Set.indicator_of_notMem ht, transform, fourier,eq]
  let g := fun ζ => ∫ z, tested p (modulate χ w) ζ z
  have eq (η) : g (ξ + η) = ∫ x, f η x := by
    unfold g
    refine (integral_prod _ (tested_int hp.2.1 (modulate χ w) (ξ + η))).trans ?_
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_add_left_eq_self (fun y => tested p (modulate χ w) (ξ + η) (x,y)) x]
    unfold f transform fourier euclideanVolume
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    change wave (x-(x+z)) (ξ + η) * (p (x,x+z,ξ + η) *
      (Complex.exp (-Complex.I * ((dot x w.1 + dot (x+z) w.2 : ℝ) : ℂ)) * χ (x,x+z))) =
      e x * (Complex.exp (-Complex.I * (dot z η : ℂ)) * (χ (x,x+z) * p (x,x+z,ξ + η)))
    have he : wave (x-(x+z)) (ξ + η) *
        Complex.exp (-Complex.I * ((dot x w.1 + dot (x+z) w.2 : ℝ) : ℂ)) =
        e x * Complex.exp (-Complex.I * (dot z η : ℂ)) := by
      unfold wave e ξ dot
      rw [← Complex.exp_add,← Complex.exp_add]
      simp only [inner_sub_left,inner_add_left,inner_add_right,inner_neg_right,
        Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_neg]
      congr 1
      ring
    linear_combination (p (x,x+z,ξ + η) * χ (x,x+z)) * he
  have ig : Integrable g := by
    apply ((measurePreserving_add_left volume ξ).integrable_comp_emb
      (MeasurableEquiv.addLeft ξ).measurableEmbedding (g := g)).mp
    exact hi.integral_prod_left.congr (.of_forall fun η => (eq η).symm)
  obtain ⟨c,hc⟩ := exists_cutoff n
  have E := tendsto_nhds_unique (hk c hc (modulate χ w))
    (convergence_of_tested hp _ hc ig)
  change K _ = coeff n * ∫ ζ, g ζ at E
  rw [E,← integral_add_left_eq_self g ξ]
  simp_rw [eq]
  rw [integral_integral_swap hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold f
  rw [integral_const_mul,mul_left_comm]
  rfl

lemma rho_ge (x : E n) : 1 ≤ rho x := Real.one_le_sqrt.mpr (by simp)
lemma rho_norm (x : E n) : ‖x‖ ≤ rho x := Real.le_sqrt_of_sq_le (by simp)
lemma rho_upper (x : E n) : rho x ≤ 1 + ‖x‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg x]⟩

open private decay from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeightedMapping in
theorem separated {a : Sym n} (ha : IsSymbol Set.univ m a)
    (hx : IsCompact X) (hs : ∀ x ∉ X, ∀ ξ, a (x,ξ) = 0)
    (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ w : Base n, ‖w‖ < c * ‖w.1 + w.2‖ →
      ‖slice a w‖ * (1 + ‖w‖)^N ≤ C := by
  obtain ⟨k,hk⟩ := exists_nat_gt m
  obtain ⟨B,hB,b⟩ := C01_02.finite_bounds (ha.2.2 X (Set.subset_univ _) hx) (N+k)
  let A := (1 + (n : ℝ))^(N+k) * (B * volume.real X)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * (1+c)^(N+k),?_⟩
  intro w hw
  let z := w.1 + w.2
  have hr := rho_ge z
  have hrp : 0 < rho z := by linarith
  have hw' : 1 + ‖w‖ ≤ (1+c) * rho z := by
    change ‖w‖ < c * ‖z‖ at hw
    nlinarith [rho_norm z]
  have hξ : rho (-w.2) ≤ (1+c) * rho z := by
    apply (rho_upper _).trans
    rw [norm_neg]
    exact (add_le_add_right (norm_snd_le w) 1).trans hw'
  have d := decay hx (-w.2) z (N+k) a
    (contDiffOn_univ.mp (by simpa using ha.2.1)) (fun x h => hs x h _) (fun x h => b x h _)
  have r : rho (-w.2) ^ m ≤ ((1+c) * rho z)^k := by
    apply (Real.rpow_le_rpow_of_exponent_le (rho_ge _) hk.le).trans
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hξ _
  apply le_of_mul_le_mul_left _ (pow_pos hrp (N+k))
  rw [← mul_assoc]
  calc
    _ ≤ A * rho (-w.2) ^ m * (1 + ‖w‖)^N := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact d.trans_eq (by unfold A; ring)
    _ ≤ A * ((1+c) * rho z)^k * ((1+c) * rho z)^N := by
      have := rho_ge (-w.2)
      gcongr
    _ = _ := by simp only [pow_add,mul_pow]; ring

theorem size {a : Sym n} (hx : IsCompact X) (hs : ∀ x ∉ X, ∀ ξ, a (x,ξ) = 0)
    (w : Base n) (N : ℕ) (C : ℝ)
    (hb : ∀ x ∈ X, ‖a (x,-w.2)‖ ≤ C * rho (-w.2) ^ (-(N : ℝ)))
    (hw : ‖w‖ < 2 * ‖w.2‖) :
    ‖slice a w‖ * (1 + ‖w‖)^N ≤ C * volume.real X * 3^N := by
  have r := rho_ge (-w.2)
  have rp : 0 < rho (-w.2) := by linarith
  have hw' : 1 + ‖w‖ ≤ 3 * rho (-w.2) := by
    have h := rho_norm (-w.2)
    rw [norm_neg] at h
    linarith
  have b : ‖slice a w‖ ≤ C * rho (-w.2) ^ (-(N : ℝ)) * volume.real X := by
    unfold slice fourier euclideanVolume
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X)
      (fun x h => by simp only [hs x h, mul_zero])]
    apply norm_setIntegral_le_of_norm_le_const hx.measure_lt_top
    intro x h
    rw [norm_mul,neg_mul,← mul_neg,mul_comm Complex.I,← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I,one_mul]
    exact hb x h
  calc
    _ ≤ ‖slice a w‖ * (3 * rho (-w.2))^N := by gcongr
    _ ≤ _ := (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (3 * rho (-w.2))^N)).trans_eq (by
      rw [Real.rpow_neg rp.le,Real.rpow_natCast,mul_pow]
      field_simp)

def project (n : ℕ) : Triple n →L[ℝ] Triple n :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem diagonal_sum (hp : Supported X Y m p) (x ξ : E n)
    (he : p =ᶠ[𝓝 (x,x,ξ)] p ∘ project n) (k : ℕ) (hk : 0 < k) :
    (∑ α ∈ indices n k, term α p) (x,ξ) = p (x,x,ξ) := by
  classical
  rw [Finset.sum_apply,Finset.sum_eq_single (0 : MI n)]
  · have hz : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
    simp [term,hz,degree,partials]
  · intro α _ hn
    have hd : coords α ≠ [] := by
      intro e
      have h := coords_len α
      rw [e,List.length_nil] at h
      apply hn
      funext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum
        (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h.ge)
    unfold term
    rw [partials_congr he, pull_partials isOpen_univ hp.compactBase.1.contDiffOn
      (project n) _ _ (Set.mem_univ _)]
    rw [partials_zero_dir _ _ (by
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ hd
      apply List.mem_map.mpr
      exact ⟨(0,v,0),List.mem_append.mpr (.inr (List.mem_map.mpr ⟨v,hv,rfl⟩)),rfl⟩)]
    simp
  · intro h
    exact (h (by simp only [indices,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_range]; simp [degree,hk])).elim

lemma val_bound {a : Sym n} (ha : IsSymbol Set.univ m a) (hx : IsCompact X)
    (N : ℕ) (hm : m ≤ -(N : ℝ)) :
    ∃ B : ℝ, ∀ x ∈ X, ∀ ξ, ‖a (x,ξ)‖ ≤ B * rho ξ ^ (-(N : ℝ)) := by
  obtain ⟨B,hB,b⟩ := ha.2.2 X (Set.subset_univ _) hx 0 0
  have hz : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
  refine ⟨B,fun x h ξ => ?_⟩
  have e : ‖a (x,ξ)‖ ≤ B * rho ξ ^ m := by simpa [mixed,hz,partials] using b x h ξ
  exact e.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (rho_ge _) hm) hB)

def Fast (Γ : Set (Base n)) (F : Base n → ℂ) :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ w ∈ Γ, ‖F w‖ * (1 + ‖w‖)^N ≤ C

theorem matched {Γ : Set (Base n)} (hg : ∀ w ∈ Γ, ‖w‖ < 2 * ‖w.2‖)
    (hx : IsCompact X) (hy : IsCompact Y) (hp : Supported X Y m p)
    (he : ∀ x ∈ X, ∀ ξ, p =ᶠ[𝓝 (x,x,ξ)] p ∘ project n)
    (hr : ∀ N : ℕ, ∃ C : ℝ, ∀ w ∈ Γ, ∀ x ∈ X,
      ‖p (x,x,-w.2)‖ ≤ C * rho (-w.2) ^ (-(N : ℝ))) :
    Fast Γ (slice (symbol p)) := by
  intro N
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (m + N))
  have hkp : 0 < k := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk)
  obtain ⟨B,b⟩ := val_bound (expansion hx hy hp k hkp) hx N
    (by linarith [lt_of_le_of_lt (le_max_right _ _) hk])
  obtain ⟨C,c⟩ := hr N
  refine ⟨(B+C) * volume.real X * 3^N, fun w hw =>
    size hx (fun x h ξ => by by_contra e; exact h (support_symbol hp _ _ e)) w N _ ?_ (hg w hw)⟩
  intro x h
  have d := b x h (-w.2)
  rw [remainder,Pi.sub_apply,diagonal_sum hp x _ (he x h _) k hkp] at d
  rw [add_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add d (c w hw x h))

open ProperAction

lemma scaled (hp : IsAmplitude U m p) (χ ψ : TestSpace U) :
    Supported (tsupport χ) (tsupport ψ) m (scaleBase (kernelTensor χ ψ) p) := by
  have hs := tensor_support ψ χ
  exact ⟨(scale_supported (kernelTensor χ ψ).contDiff
    (IsCompact.union χ.hasCompactSupport ψ.hasCompactSupport)
    (Set.union_subset χ.tsupport_subset ψ.tsupport_subset)
    ((subset_tsupport _).trans (hs.trans (Set.prod_mono Set.subset_union_left
      Set.subset_union_right))) hp).1, fun x y ξ h =>
    hs (subset_tsupport _ (show kernelTensor χ ψ (x,y) ≠ 0 from left_ne_zero_of_mul h))⟩

def F (K : Kernel U) (χ ψ : TestSpace U) (w : Base n) :=
  K (modulate (kernelTensor χ ψ) w)

lemma represent (hk : IsPsi m K) (χ ψ : TestSpace U) :
    ∃ p : Amplitude n, Supported (tsupport χ) (tsupport ψ) m p ∧
      F K χ ψ = slice (symbol p) := by
  obtain ⟨q,L,hq,hL,e⟩ := compact_representation hk
    (IsCompact.prod χ.hasCompactSupport ψ.hasCompactSupport)
    (Set.prod_mono χ.tsupport_subset ψ.tsupport_subset)
  refine ⟨_,scaled hq χ ψ,?_⟩
  funext w
  unfold F
  rw [e _ (tsupport_mul_subset_right.trans (tensor_support ψ χ))]
  exact identity hq hL _ χ.hasCompactSupport ψ.hasCompactSupport (scaled hq χ ψ) w

lemma smooth_fast {Γ : Set (Base n)} (hg : ∀ w ∈ Γ, ‖w‖ < 2 * ‖w.2‖)
    (hk : IsSmoothingKernel K) (χ ψ : TestSpace U) : Fast Γ (F K χ ψ) := by
  intro N
  obtain ⟨p,hp,e⟩ := represent (ProperCalculus.psi_of_smooth hk (-(N : ℝ))) χ ψ
  obtain ⟨_,_,ha,hs,_⟩ := reduction χ.hasCompactSupport ψ.hasCompactSupport hp
  obtain ⟨B,b⟩ := val_bound ha χ.hasCompactSupport N le_rfl
  rw [e]
  exact ⟨_,fun w hw => size χ.hasCompactSupport
    (fun x h ξ => by by_contra ne; exact h (hs _ _ ne)) w N B (fun x h => b x h _) (hg w hw)⟩

lemma bump {x : E n} {S : Set (E n)} (h : S ∈ 𝓝 x) (hu : x ∈ U) :
    ∃ χ : TestSpace U, (∀ᶠ y in 𝓝 x, χ y = 1) ∧ tsupport χ ⊆ S := by
  let V : Opens (E n) := ⟨interior S ∩ U,isOpen_interior.inter U.isOpen⟩
  have hv : x ∈ V := ⟨mem_interior_iff_mem_nhds.mpr h,hu⟩
  obtain ⟨χ,hχ⟩ := compact_cutoff (U := V) isCompact_singleton (Set.singleton_subset_iff.mpr hv)
  exact ⟨⟨χ,χ.contDiff,χ.hasCompactSupport,fun _ e => (χ.tsupport_subset e).2⟩,
    hχ _ rfl, fun _ e => interior_subset (χ.tsupport_subset e).1⟩

lemma exclude {V : Opens (E n)} {L : Kernel V} {z w : Base n} (hw : (z,w) ∈ kernelWavefront K)
    (h : KernelRestriction K L) {χ ψ : TestSpace V}
    (hx : ∀ᶠ x in 𝓝 z.1, χ x = 1) (hy : ∀ᶠ y in 𝓝 z.2, ψ y = 1)
    {Γ : Set (Base n)} (ho : IsOpen Γ) (hm : w ∈ Γ) (hn : 0 ∉ Γ)
    (hc : ∀ v ∈ Γ, ∀ t : ℝ, 0 < t → t • v ∈ Γ)
    (hf : Fast Γ (F L χ ψ)) : False := by
  obtain ⟨i,hi⟩ := h
  refine hw.2.2 ⟨extendKernelTest i (kernelTensor χ ψ),?_,Γ,ho,hm,hn,hc,?_⟩
  · filter_upwards [(continuous_fst.tendsto z) hx,(continuous_snd.tendsto z) hy] with p hp hq
    change χ p.1 * ψ p.2 = 1
    rw [hp,hq,one_mul]
  intro N
  obtain ⟨C,b⟩ := hf N
  refine ⟨C,fun v hv => ?_⟩
  have e := hi (modulate (kernelTensor χ ψ) v)
  exact (congrArg (fun a : ℂ => ‖a‖ * (1 + ‖v‖)^N) e).trans_le (b v hv)

theorem opposite {z w : Base n} (hk : IsPsi m K) (hw : (z,w) ∈ kernelWavefront K) :
    w.2 = -w.1 := by
  by_contra hn
  have hne : w.1 + w.2 ≠ 0 := fun h => hn (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h))
  obtain ⟨χ,hχ,_⟩ := bump (U := U) (x := z.1) univ_mem hw.1.1
  obtain ⟨ψ,hψ,_⟩ := bump (U := U) (x := z.2) univ_mem hw.1.2
  obtain ⟨p,hp,e⟩ := represent hk χ ψ
  obtain ⟨_,_,ha,hs,_⟩ := reduction χ.hasCompactSupport ψ.hasCompactSupport hp
  let c := ‖w‖ / ‖w.1 + w.2‖ + 1
  have hc : 0 < c := by unfold c; positivity
  let Γ := {v : Base n | ‖v‖ < c * ‖v.1 + v.2‖}
  refine exclude hw (L := K) ⟨le_rfl,fun _ => rfl⟩ hχ hψ (Γ := Γ)
    (isOpen_lt continuous_norm (by fun_prop)) ?_ (by simp [Γ]) ?_ ?_
  · exact (div_lt_iff₀ (norm_pos_iff.mpr hne)).mp (by unfold c; linarith)
  · intro v hv t ht
    change ‖t • v‖ < c * ‖t • v.1 + t • v.2‖
    rw [← smul_add,norm_smul,norm_smul,mul_left_comm c]
    exact mul_lt_mul_of_pos_left hv (norm_pos_iff.mpr ht.ne')
  · rw [e]
    intro N
    exact separated ha χ.hasCompactSupport
      (fun x h ξ => by by_contra ne; exact h (hs _ _ ne)) N hc

def near (n : ℕ) := {v : Base n | ‖v‖ < 2 * ‖v.2‖}

lemma near_open : IsOpen (near n) := isOpen_lt continuous_norm (by fun_prop)
lemma near_zero : (0 : Base n) ∉ near n := by simp [near]
lemma near_smul (v : Base n) (hv : v ∈ near n) (t : ℝ) (ht : 0 < t) : t • v ∈ near n := by
  change ‖t • v‖ < 2 * ‖t • v.2‖
  rw [norm_smul,norm_smul,mul_left_comm (2 : ℝ)]
  exact mul_lt_mul_of_pos_left hv (norm_pos_iff.mpr ht.ne')
lemma near_mem {ξ : E n} (h : ξ ≠ 0) : (ξ,-ξ) ∈ near n := by
  simp only [near,Set.mem_ofPred_eq,Prod.norm_def,norm_neg,max_self]
  linarith [norm_pos_iff.mpr h]

theorem same {x y ξ : E n} (hk : IsPsi m K)
    (hw : ((x,y),(ξ,-ξ)) ∈ kernelWavefront K) (hn : ξ ≠ 0) : x = y := by
  by_contra h
  obtain ⟨S,T,ho,ht,hs,hy,hd⟩ := t2_separation h
  obtain ⟨χ,hχ,sχ⟩ := bump (U := U) (ho.mem_nhds hs) hw.1.1
  obtain ⟨ψ,hψ,sψ⟩ := bump (U := U) (ht.mem_nhds hy) hw.1.2
  obtain ⟨p,hp,e⟩ := represent hk χ ψ
  have zero (a b ζ) (hb : b ∈ S) : p (a,b,ζ) = 0 := by
    by_contra ne
    exact Set.disjoint_left.mp hd hb (sψ (hp.2 _ _ _ ne).2)
  refine exclude hw (L := K) ⟨le_rfl,fun _ => rfl⟩ hχ hψ near_open
    (near_mem hn) near_zero near_smul ?_
  rw [e]
  refine matched (fun _ h => h) χ.hasCompactSupport ψ.hasCompactSupport hp ?_ ?_
  · intro a ha ζ
    have H := ho.mem_nhds (sχ ha)
    filter_upwards [(continuous_fst.tendsto (a,a,ζ)) H,
      ((continuous_fst.comp continuous_snd).tendsto (a,a,ζ)) H] with u hu hv
    exact (zero _ _ _ hv).trans (zero _ _ _ hu).symm
  · intro N
    exact ⟨0,fun w _ a ha => by simp [zero _ _ _ (sχ ha)]⟩

open NormedSpace Metric

def sector (ξ : E n) (r : ℝ) := {v : Base n | v ∈ near n ∧
  NormedSpace.normalize (-v.2) ∈ ball (NormedSpace.normalize ξ) r}

lemma leg {v : Base n} (h : v ∈ near n) : -v.2 ≠ 0 := by
  change ‖v‖ < 2 * ‖v.2‖ at h
  intro he
  rw [neg_eq_zero.mp he,norm_zero,mul_zero] at h
  exact (norm_nonneg _).not_gt h

lemma sector_open (ξ : E n) (r : ℝ) : IsOpen (sector ξ r) := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have c : ContinuousAt (fun w : Base n => NormedSpace.normalize (-w.2)) v :=
    ((continuous_snd.neg.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr (leg hv.1))).smul
      continuous_snd.neg.continuousAt)
  exact inter_mem (near_open.mem_nhds hv.1) (c (isOpen_ball.mem_nhds hv.2))

lemma sector_smul (ξ : E n) (r : ℝ) (v : Base n) (hv : v ∈ sector ξ r)
    (t : ℝ) (ht : 0 < t) : t • v ∈ sector ξ r := by
  refine ⟨near_smul _ hv.1 _ ht,?_⟩
  change NormedSpace.normalize (-(t • v.2)) ∈ _
  rw [← smul_neg,normalize_smul_of_pos ht]
  exact hv.2

theorem rapid_left {a : Sym n} {G : Set (Base n)} (ha : IsSymbol U m a)
    (hk : IsAmplitudeKernel (left a) K) (hr : RapidOnCone U G a)
    (χ ψ : TestSpace U) (hψ : ∀ x ∈ tsupport χ, ∀ᶠ y in 𝓝 x, ψ y = 1)
    {ξ : E n} {r : ℝ} (hs : tsupport χ ×ˢ closedBall (NormedSpace.normalize ξ) r ⊆ G) :
    Fast (sector ξ r) (F K χ ψ) := by
  have hp := scaled (leftAmplitude ha) χ ψ
  have e : F K χ ψ = slice (symbol (scaleBase (kernelTensor χ ψ) (left a))) :=
    funext (identity (leftAmplitude ha) hk _ χ.hasCompactSupport ψ.hasCompactSupport hp)
  rw [e]
  refine matched (fun _ h => h.1) χ.hasCompactSupport ψ.hasCompactSupport hp ?_ ?_
  · intro x hx ζ
    filter_upwards [(continuous_fst.tendsto (x,x,ζ)) (hψ x hx),
      ((continuous_fst.comp continuous_snd).tendsto (x,x,ζ)) (hψ x hx)] with z hz hy
    change χ z.1 * ψ z.2.1 * a (z.1,z.2.2) = χ z.1 * ψ z.1 * a (z.1,z.2.2)
    change ψ z.2.1 = 1 at hy
    rw [hz,hy]
  intro N
  let D := closedBall (NormedSpace.normalize ξ) r ∩ {u : E n | ‖u‖ = 1}
  obtain ⟨B,hB,b⟩ := hr.2.2 (-(N : ℝ)-1) (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
    (tsupport χ) D χ.hasCompactSupport (isClosed_closedBall.inter
      (isClosed_eq continuous_norm continuous_const)) (fun _ h => h.2)
    (fun _ h => hs ⟨h.1,h.2.1⟩) 0 0
  obtain ⟨C,c⟩ := IsCompact.exists_bound_of_continuousOn χ.hasCompactSupport
    χ.contDiff.continuous.continuousOn
  refine ⟨max C 0 * B,?_⟩
  intro w hw x hx
  have hn := leg hw.1
  have hd : NormedSpace.normalize (-w.2) ∈ D := ⟨ball_subset_closedBall hw.2,norm_normalize hn⟩
  have d := b x hx _ hd ‖-w.2‖ (norm_pos_iff.mpr hn)
  have hz : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
  have da : ‖a (x,-w.2)‖ ≤ B * rho (-w.2) ^ (-(N : ℝ)-1) := by
    simpa [mixed,hz,partials,norm_smul_normalize] using d
  change ‖χ x * ψ x * a (x,-w.2)‖ ≤ _
  rw [(hψ x hx).self_of_nhds,mul_one,norm_mul,mul_assoc]
  exact mul_le_mul ((c x hx).trans (le_max_left _ _))
    (da.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (rho_ge _) (by linarith)) hB)) (norm_nonneg _) (le_max_right _ _)

theorem essential {x ξ : E n} (hw : ((x,x),(ξ,-ξ)) ∈ kernelWavefront K) (hn : ξ ≠ 0) :
    ¬ KernelRapidAt K (x,ξ) := by
  rintro ⟨V,m,a,G,⟨L,i,ha,A,hA,hL⟩,hg,hr⟩
  have hx : x ∈ V := (hr.2.1.2 _ hg).1
  have hg' : (x,NormedSpace.normalize ξ) ∈ G :=
    (hr.2.1.2 _ hg).2.2 _ (inv_pos.mpr (norm_pos_iff.mpr hn))
  obtain ⟨r,hrp,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hr.2.1.1.mem_nhds hg')
  obtain ⟨χ,hχ,sχ⟩ := bump (closedBall_mem_nhds x hrp) hx
  obtain ⟨ψ,hψ⟩ := compact_cutoff χ.hasCompactSupport χ.tsupport_subset
  have hxχ : x ∈ tsupport χ := subset_tsupport _ (show χ x ≠ 0 by rw [hχ.self_of_nhds]; simp)
  refine exclude hw i hχ (hψ _ hxχ) (sector_open ξ r)
    ⟨near_mem hn,by simp [hrp]⟩ (fun h => near_zero h.1) (sector_smul _ _) ?_
  have hsub : tsupport χ ×ˢ closedBall (NormedSpace.normalize ξ) r ⊆ G := by
    intro z hz
    apply hb
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp (sχ hz.1)) (mem_closedBall.mp hz.2)
  intro N
  obtain ⟨B,b⟩ := rapid_left ha hA hr χ ψ hψ hsub N
  obtain ⟨C,c⟩ := smooth_fast (Γ := sector ξ r) (fun _ h => h.1) hL χ ψ N
  refine ⟨C+B,fun v hv => ?_⟩
  have e : F L χ ψ v = F (L-A) χ ψ v + F A χ ψ v := (sub_add_cancel _ _).symm
  rw [e]
  exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ (1 + ‖v‖)^N)).trans
    (by rw [add_mul]; exact add_le_add (c v hv) (b v hv))

theorem containment_conditional : Expected.containment := by
  rintro n U m K hk ⟨⟨x,y⟩,ξ,η⟩ hw
  have e : η = -ξ := opposite hk.1 hw
  subst η
  have hn : ξ ≠ 0 := by
    intro h
    exact hw.2.1 (by simp [h])
  have d := same hk.1 hw hn
  subst y
  exact ⟨rfl,rfl,hw.1.1,hn,essential hw hn⟩

end JointExpansions.AN19.Diagonal

theorem _root_.«JointExpansions».«AN19».«Diagonal».«containment» : _root_.«JointExpansions».«AN19».«Diagonal».«Expected».«containment» :=
  @_root_.«JointExpansions».«AN19».«Diagonal».«containment_conditional»
