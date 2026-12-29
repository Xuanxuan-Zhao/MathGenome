import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.LinearIVP
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.RegularJets
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace JointExpansions.AN15
open Set ODE
namespace Jets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ℕ → ℝ → E} {m j N : ℕ} {T : ℝ} {F : ℝ → E × ℝ → E}
  {v₀ : ℝ → E} {x : ℕ → E}

lemma path_add (v : ℕ → ℝ → E) (m : ℕ) (t : ℝ) :
    jetPath v (m+1) t = fun e => jetPath v m t e + e^m • (v m t, (0:ℝ)) := by
  funext e
  simp [jetPath, jetSum, Finset.sum_range_succ, Prod.smul_mk, Prod.mk_add_mk]

lemma path_zero (hm : 0 < m) (v : ℕ → ℝ → E) (t : ℝ) :
    jetPath v m t 0 = (v 0 t, 0) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp [jetPath, jetSum, Finset.sum_range_succ']

lemma smooth (v : ℕ → ℝ → E) (m : ℕ) (t : ℝ) (n : ℕ) :
    ContDiff ℝ n (jetPath v m t) := by
  unfold jetPath jetSum
  fun_prop

lemma path_deriv (v : ℕ → ℝ → E) (m j : ℕ) (t e : ℝ) :
    iteratedDeriv j (jetPath v (m+1) t) e =
    iteratedDeriv j (jetPath v m t) e + iteratedDeriv j (· ^ m) e • (v m t, (0:ℝ)) := by
  rw [path_add, iteratedDeriv_fun_add (smooth v m t j).contDiffAt (by fun_prop),
    iteratedDeriv_smul_const (by fun_prop)]

lemma path_cont (hv : ∀ i < m, ContinuousOn (v i) (Icc 0 T)) (j : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv j (jetPath v m p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
  induction m with
  | zero =>
    have h : ∀ t, jetPath v 0 t = fun e => ((0:E), e) := by
      intro t; funext e; simp [jetPath, jetSum]
    simp_rw [h]
    have hc := (smooth v 0 0 j).continuous_iteratedDeriv j le_rfl
    rw [h] at hc
    exact (hc.comp continuous_snd).continuousOn
  | succ m ih =>
    simp_rw [path_deriv, iteratedDeriv_pow]
    exact (ih (fun i hi => hv i (by omega))).add
      ((by fun_prop : ContinuousOn (fun p : ℝ × ℝ =>
        (m.descFactorial j : ℝ) * p.2 ^ (m-j)) (Icc 0 T ×ˢ univ)).smul
        (((hv m (by omega)).comp continuousOn_fst (fun _ hp => hp.1)).prodMk continuousOn_const))

lemma pathMap_cont (hv : ∀ i < m, ContinuousOn (v i) (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ => (p.1, jetPath v m p.1 p.2)) (Icc 0 T ×ˢ univ) :=
  continuousOn_fst.prodMk (by simpa using path_cont hv 0)

variable {U : Set (ℝ × E × ℝ)}
lemma comp_cont (hv : ∀ i < m, ContinuousOn (v i) (Icc 0 T))
    (hs : ∀ t ∈ Icc 0 T, ∀ z, (t,z) ∈ U → ContDiffAt ℝ (↑(N+1 : ℕ)) (F t) z)
    (hc : ∀ i ≤ N+1, ContinuousOn (fun p => iteratedFDeriv ℝ i (F p.1) p.2)
      (U ∩ (Icc 0 T ×ˢ univ))) {S : Set (ℝ × ℝ)}
    (ht : S ⊆ Icc 0 T ×ˢ univ)
    (hu : ∀ p ∈ S, (p.1, jetPath v m p.1 p.2) ∈ U) (hj : j ≤ N+1) :
    ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv j (F p.1 ∘ jetPath v m p.1) p.2) S := by
  let term := fun (c : OrderedFinpartition j) (p : ℝ × ℝ) =>
    iteratedFDeriv ℝ c.length (F p.1) (jetPath v m p.1 p.2)
      (fun i => iteratedDeriv (c.partSize i) (jetPath v m p.1) p.2)
  have hterm (c : OrderedFinpartition j) : ContinuousOn (term c) S := by
    let L := ContinuousLinearMap.id ℝ ((E × ℝ) [×c.length]→L[ℝ] E)
    exact L.continuous_uncurry_of_multilinear.comp_continuousOn
      (((hc _ (c.length_le.trans hj)).comp ((pathMap_cont hv).mono ht)
        (fun p hp => ⟨hu p hp, (ht hp).1, trivial⟩)).prodMk
          (continuousOn_pi.mpr fun i => (path_cont hv (c.partSize i)).mono ht))
  apply (continuousOn_finsetSum Finset.univ (fun c _ => hterm c)).congr
  intro p hp
  exact iteratedDeriv_vcomp_eq_sum_orderedFinpartition
    (hs _ (ht hp).1 _ (hu _ hp)) (smooth v m p.1 (N+1)).contDiffAt (by exact_mod_cast hj)

lemma small_part (c : OrderedFinpartition j) (h : c.length ≠ 1) (i : Fin c.length) :
    c.partSize i < j := by
  have hsum : ∑ k, c.partSize k = j := by
    simpa [Fintype.card_sigma] using Fintype.card_congr c.equivSigma
  have h2 : 1 < c.length := by have := i.isLt; omega
  have : Nontrivial (Fin c.length) := Fin.nontrivial_iff_two_le.mpr h2
  obtain ⟨k,hk⟩ := exists_ne i
  exact (Finset.single_lt_sum (f := c.partSize) hk (Finset.mem_univ i) (Finset.mem_univ k)
    (c.partSize_pos k) (by intros; omega)).trans_eq hsum

set_option maxHeartbeats 800000 in
/-- Compare the differences for g and its linearization. In every partition with
more than one block all inner derivatives have order strictly less than j. -/
lemma isolate (hj : 0 < j) (hm : j ≤ m) (v : ℕ → ℝ → E) (t : ℝ)
    (g : E × ℝ → E) (hg : ContDiffAt ℝ j g (v 0 t,0)) :
    iteratedDeriv j (g ∘ jetPath v (m+1) t) 0 - iteratedDeriv j (g ∘ jetPath v m t) 0 =
    (if j = m then (m.factorial : ℝ) else 0) • fderiv ℝ g (v 0 t,0) (v m t,0) := by
  let L := fderiv ℝ g (v 0 t,0)
  have aux (f : E × ℝ → E) (hf : ContDiffAt ℝ j f (v 0 t,0)) (k : ℕ) (hk : 0 < k) :
      iteratedDeriv j (f ∘ jetPath v k t) 0 =
      ∑ c : OrderedFinpartition j, iteratedFDeriv ℝ c.length f (v 0 t,0)
        (fun i => iteratedDeriv (c.partSize i) (jetPath v k t) 0) := by
    rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition
      (by rwa [path_zero hk] : ContDiffAt ℝ j f (jetPath v k t 0))
      (smooth v k t j).contDiffAt le_rfl, path_zero hk]
  trans iteratedDeriv j (L ∘ jetPath v (m+1) t) 0 - iteratedDeriv j (L ∘ jetPath v m t) 0
  · rw [aux g hg _ (by omega), aux g hg _ (by omega), aux L L.contDiff.contDiffAt _ (by omega),
        aux L L.contDiff.contDiffAt _ (by omega), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : c.length = 1
    · have eq : iteratedFDeriv ℝ c.length g (v 0 t,0) = iteratedFDeriv ℝ c.length L (v 0 t,0) := by
        rw [h]
        ext a
        simp only [iteratedFDeriv_one_apply, L.fderiv]
        rfl
      rw [eq]
    · have eq (i : Fin c.length) :
          iteratedDeriv (c.partSize i) (jetPath v (m+1) t) 0 =
          iteratedDeriv (c.partSize i) (jetPath v m t) 0 := by
        rw [path_deriv, iteratedDeriv_fun_pow_zero, ite_eq_right ((small_part c h i).trans_le hm).ne]
        simp
      simp only [eq, sub_self]
  · have eq : L ∘ jetPath v (m+1) t = fun e =>
        (L ∘ jetPath v m t) e + e^m • L (v m t,0) := by
      funext e
      simp only [Function.comp_apply, path_add, map_add, map_smul]
    rw [eq, iteratedDeriv_fun_add (L.contDiff.comp (smooth v m t j)).contDiffAt (by fun_prop),
      iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_fun_pow_zero, add_sub_cancel_left]
    simp [L, Nat.cast_ite]

lemma tube (hv : ∀ i < m, ContinuousOn (v i) (Icc 0 T)) (hm : 0 < m)
    (ho : IsOpen U) (hg : ∀ t ∈ Icc 0 T, (t,v 0 t,0) ∈ U) :
    ∃ δ > (0:ℝ), ∀ p ∈ Icc 0 T ×ˢ Icc 0 δ, (p.1, jetPath v m p.1 p.2) ∈ U := by
  let S := {p : ℝ × ℝ | p.1 ∈ Icc 0 T → (p.1, jetPath v m p.1 p.2) ∈ U}
  have hsub : Icc 0 T ×ˢ ({0} : Set ℝ) ⊆ interior S := by
    rintro ⟨t,e⟩ ⟨ht, he⟩
    change e = 0 at he
    subst e
    obtain ⟨W,hW,hw,hsub⟩ := continuousOn_iff.mp (pathMap_cont hv) (t,0) ⟨ht,trivial⟩ U ho
      (by simpa only [path_zero hm] using hg t ht)
    exact interior_maximal (fun p hp ht' => hsub ⟨hp, ht', trivial⟩) hW hw
  obtain ⟨_,V,_,hV,h1,h2,h3⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior hsub
  obtain ⟨δ,hd,hdV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h2 (mem_singleton 0)))
  refine ⟨δ,hd,fun p hp => interior_subset (h3 ⟨h1 hp.1, hdV ?_⟩) hp.1⟩
  simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg hp.2.1] using hp.2.2

/-- Restrict to a compact rectangle in time and parameter and bound the
last derivative there before applying the one-variable Taylor estimate. -/
lemma uniform (hf : RegularField N T F (v 0))
    (hv : ∀ i < N+1, ContinuousOn (v i) (Icc 0 T)) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ e ∈ Ioc 0 δ, ∀ t ∈ Icc 0 T,
      ‖jetSum (jetCoeff F v (N+1)) (N+1) e t - F t (jetPath v (N+1) t e)‖ ≤ C * e^(N+1) := by
  obtain ⟨U,ho,hg,hs,hc⟩ := hf
  obtain ⟨δ,hd,hu⟩ := tube hv (by omega) ho hg
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (comp_cont hv hs hc (fun _ hp => ⟨hp.1,trivial⟩) hu le_rfl)
  let K := |B| + 1
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K / (N.factorial:ℝ), by positivity, δ,hd, ?_⟩
  intro e he t ht
  let f := F t ∘ jetPath v (N+1) t
  have hsm (y) (hy : y ∈ Icc 0 δ) : ContDiffAt ℝ (↑(N+1:ℕ)) f y :=
    (hs t ht _ (hu (t,y) ⟨ht,hy⟩)).comp y (smooth v _ t _).contDiffAt
  have hdif : ContDiffOn ℝ (↑N+1) f (Icc 0 δ) := by
    simpa using (show ContDiffOn ℝ (↑(N+1:ℕ)) f (Icc 0 δ) from
      fun y hy => (hsm y hy).contDiffWithinAt)
  have hb (y) (hy : y ∈ Icc 0 δ) : ‖iteratedDerivWithin (N+1) f (Icc 0 δ) y‖ ≤ K := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hd) (hsm y hy) hy]
    exact (hB (t,y) ⟨ht,hy⟩).trans (by unfold K; linarith [le_abs_self B])
  have eq : jetSum (jetCoeff F v (N+1)) (N+1) e t = taylorWithinEval f N (Icc 0 δ) 0 e := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hz := left_mem_Icc.mpr hd.le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hd)
      ((hsm 0 hz).of_le (by exact_mod_cast (Finset.mem_range.mp hi).le)) hz]
    simp only [jetCoeff, f, sub_zero, smul_smul, mul_comm]
  rw [eq, norm_sub_rev, div_mul_eq_mul_div]
  simpa only [sub_zero, f, Function.comp_apply] using taylor_mean_remainder_bound hd.le hdif
    (show e ∈ Icc 0 δ from ⟨he.1.le,he.2⟩) hb

lemma linear_cont (hf : RegularField N T F v₀) (hv : ContinuousOn v₀ (Icc 0 T)) :
    ContinuousOn (jetLinear F v₀) (Icc 0 T) := by
  obtain ⟨U,_,hg,_,hc⟩ := hf
  have h := (continuousMultilinearCurryFin1 ℝ (E × ℝ) E).continuous.comp_continuousOn
    ((hc 1 (by omega)).comp (continuousOn_id.prodMk (hv.prodMk (continuousOn_const (c := (0:ℝ)))))
      (fun t ht => ⟨hg t ht,ht,trivial⟩))
  apply (h.clm_comp (continuousOn_const (c := ContinuousLinearMap.inl ℝ E ℝ))).congr
  intro t ht
  ext z
  simp [jetLinear, iteratedFDeriv_one_apply]

lemma coeff_cont (hf : RegularField N T F (v 0)) (hj : 0 < j) (hn : j ≤ N)
    (hv : ∀ i < j, ContinuousOn (v i) (Icc 0 T)) :
    ContinuousOn (jetCoeff F v j j) (Icc 0 T) := by
  obtain ⟨U,ho,hg,hs,hc⟩ := hf
  obtain ⟨δ,hd,hu⟩ := tube hv hj ho hg
  exact continuousOn_const.smul ((comp_cont hv hs hc (fun _ hp => ⟨hp.1,trivial⟩) hu
    (hn.trans (Nat.le_succ N))).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ht, left_mem_Icc.mpr hd.le⟩))

lemma coeff_eq {w : ℕ → ℝ → E} (F : ℝ → E × ℝ → E) (t : ℝ)
    (h : ∀ i < j, w i t = v i t) : jetCoeff F w j j t = jetCoeff F v j j t := by
  have eq : jetPath w j t = jetPath v j t := by
    funext e
    unfold jetPath jetSum
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]
  unfold jetCoeff
  rw [eq]

variable [FiniteDimensional ℝ E]

lemma transfer {w : ℕ → ℝ → E}
    (h : ∀ i < j, EqOn (w i) (v i) (Icc 0 T))
    (hw : SolvesIVP 0 T 0 (fun t z => jetLinear F v₀ t z + jetCoeff F w j j t) (x j) (w j)) :
    SolvesIVP 0 T 0 (fun t z => jetLinear F v₀ t z + jetCoeff F v j j t) (x j) (w j) := by
  have he (t) (ht : t ∈ Icc 0 T) := coeff_eq F t (fun i hi => h i hi ht)
  refine ⟨hw.1,hw.2.1,hw.2.2.1.congr (fun t ht => by simp only [he t ht]),fun t ht => ?_⟩
  simp only [← he t ht]
  exact hw.2.2.2 t ht

/-- Extend a unique prefix by one inhomogeneous linear IVP. -/
lemma construct (hT : 0 < T)
    (h₀ : SolvesIVP 0 T 0 (fun t z => F t (z,0)) (x 0) v₀)
    (hf : RegularField N T F v₀) (hm : m ≤ N) :
    ∃ v, JetSystem m T F x v₀ v ∧
      (∀ w, JetSystem m T F x v₀ w → ∀ j ≤ m, EqOn (w j) (v j) (Icc 0 T)) ∧
      ∀ i ≤ m, ContinuousOn (v i) (Icc 0 T) := by
  have cv := C1OnInterval.continuousOn h₀.2.2
  induction m with
  | zero =>
    refine ⟨fun _ => v₀, ⟨rfl,fun j hj hn => by omega⟩, ?_, fun _ _ => cv⟩
    intro w hw j hj
    rw [Nat.eq_zero_of_le_zero hj,hw.1]
    exact fun _ _ => rfl
  | succ m ih =>
    obtain ⟨v,hv,huniq,hc⟩ := ih (by omega)
    have cb := coeff_cont (v := v) (by rwa [hv.1]) (Nat.succ_pos m) hm
      (fun i hi => hc i (by omega))
    obtain ⟨y,hy,hu⟩ := linearIVP hT h₀.1 (jetLinear F v₀) (jetCoeff F v (m+1) (m+1))
      (x (m+1)) (linear_cont hf cv) cb
    let w := fun i => if i = m+1 then y else v i
    have low (i) (hi : i ≤ m) : w i = v i := by simp [w, show i ≠ m+1 by omega]
    have top : w (m+1) = y := by simp [w]
    refine ⟨w, ⟨(low 0 (by omega)).trans hv.1, ?_⟩, ?_, ?_⟩
    · intro j hj hn
      have eq : jetCoeff F w j j = jetCoeff F v j j := by
        funext t
        exact coeff_eq F t (fun i hi => by rw [low i (by omega)])
      rw [eq]
      rcases hn.eq_or_lt with rfl | h
      · rw [top]
        exact hy
      · rw [low j (by omega)]
        exact hv.2 j hj (by omega)
    · intro z hz j hj
      have ez := huniq z ⟨hz.1,fun i hi hn => hz.2 i hi (by omega)⟩
      rcases hj.eq_or_lt with rfl | h
      · rw [top]
        exact hu _ (transfer (x := x) (fun i hi => ez i (by omega))
          (hz.2 _ (Nat.succ_pos m) le_rfl))
      · rw [low j (by omega)]
        exact ez j (by omega)
    · intro i hi
      rcases hi.eq_or_lt with rfl | h
      · rw [top]
        exact C1OnInterval.continuousOn hy.2.2
      · rw [low i (by omega)]
        exact hc i (by omega)

omit [FiniteDimensional ℝ E] in
lemma coeff_full (hf : RegularField N T F (v 0)) (hj : 0 < j) (hn : j ≤ N)
    (t : ℝ) (ht : t ∈ Icc 0 T) (hm : j ≤ m) :
    jetCoeff F v (m+1) j t = jetLinear F (v 0) t (v j t) + jetCoeff F v j j t := by
  obtain ⟨_,_,hg,hs,_⟩ := hf
  have hg' : ContDiffAt ℝ j (F t) (v 0 t,0) :=
    (hs t ht _ (hg t ht)).of_le (by exact_mod_cast hn.trans (Nat.le_succ N))
  induction m, hm using Nat.le_induction with
  | base =>
    have eq := sub_eq_iff_eq_add.mp (isolate hj le_rfl v t (F t) hg')
    unfold jetCoeff
    rw [eq, smul_add]
    simp [jetLinear, inv_smul_smul₀, Nat.factorial_ne_zero]
  | succ m hm ih =>
    have eq := isolate hj (Nat.le_succ_of_le hm) v t (F t) hg'
    rw [ite_eq_right (by omega : j ≠ m+1), zero_smul, sub_eq_zero] at eq
    rw [← ih]
    unfold jetCoeff
    rw [eq]

lemma coeff_c1 (h₀ : SolvesIVP 0 T 0 (fun t z => F t (z,0)) (x 0) v₀)
    (hf : RegularField N T F v₀) (hv : JetSystem N T F x v₀ v) (hj : j ≤ N) :
    C1OnInterval 0 T (v j) (jetCoeff F v (N+1) j) := by
  obtain ⟨rfl,hv⟩ := hv
  rcases j.eq_zero_or_pos with rfl | h
  · have eq : jetCoeff F v (N+1) 0 = fun t => F t (v 0 t,0) := by
      funext t
      simp [jetCoeff, path_zero (Nat.succ_pos N)]
    rw [eq]
    exact h₀.2.2
  · have hd := (hv j h hj).2.2
    have eq := fun t ht => coeff_full hf h hj t ht hj
    refine ⟨hd.1.congr eq, fun t ht => ?_⟩
    rw [eq t ht]
    exact hd.2 t ht

end Jets

theorem regularJets : ODE.RegularJets := by
  intro E _ _ _ N T hT F x v₀ h₀ hf
  obtain ⟨v,hv,hu,hc⟩ := Jets.construct hT h₀ hf le_rfl
  obtain ⟨C,hC,δ,hδ,hr⟩ := Jets.uniform (v := v) (N := N) (F := F) (T := T)
    (by rwa [hv.1]) (fun i hi => hc i (by omega))
  refine ⟨v,hv,hu,C,hC,δ,hδ,fun e he => ⟨jetSum (jetCoeff F v (N+1)) (N+1) e,
    ⟨?_,?_⟩,hr e he⟩⟩
  · exact continuousOn_finsetSum _ fun i hi => continuousOn_const.smul
      (Jets.coeff_c1 h₀ hf hv (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  · intro t ht
    exact HasDerivWithinAt.fun_sum (A := fun i s => e^i • v i s)
      fun i hi => ((Jets.coeff_c1 h₀ hf hv (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2 t ht).const_smul _
end JointExpansions.AN15
