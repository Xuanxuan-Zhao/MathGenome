import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AmplitudeTaylor
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactSymbolTransform
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped ContDiff
namespace JointExpansions.AN19.AmplitudeTaylor
open AmplitudeReduction Bookkeeping CompactSymbolTransform KernelLimit
open private cat from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
variable {n : ℕ}

lemma deg_inc (α : MI n) (i : Fin n) : degree (inc α i) = degree α + 1 := by
  simpa [coords_len] using (coords_inc α i).length_eq.symm

lemma mem_idx {α : MI n} {N : ℕ} : α ∈ indices n N ↔ degree α < N := by
  simp only [indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact and_iff_right_of_imp fun h i =>
    lt_of_le_of_lt (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h

def coeff (η : E n) (α : MI n) : ℂ :=
  (∏ i, (Nat.factorial (α i) : ℂ))⁻¹ * (∏ i, (η i : ℂ) ^ α i)

lemma coeff_inc (η : E n) (α : MI n) (i : Fin n) :
    ((inc α i i : ℕ) : ℂ) * coeff η (inc α i) = η i * coeff η α := by
  unfold coeff
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => (η j : ℂ) ^ inc α i j) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => (Nat.factorial (α j) : ℂ)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => (η j : ℂ) ^ α j) (Finset.mem_univ i)]
  have e (f : Fin n → ℕ → ℂ) :
      (∏ j ∈ Finset.univ.erase i, f j (inc α i j)) = ∏ j ∈ Finset.univ.erase i, f j (α j) :=
    Finset.prod_congr rfl fun j hj => by rw [inc, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [e (fun _ k => (Nat.factorial k : ℂ)), e (fun j k => (η j : ℂ)^k)]
  simp only [inc, Function.update_self, Nat.factorial_succ, Nat.cast_mul, pow_succ, mul_inv_rev]
  have h : ((α i + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (α i)
  field_simp


lemma reindex (N : ℕ) (i : Fin n) (F : MI n → ℂ) :
    (∑ α ∈ indices n (N+1), (α i : ℂ) * F α) =
      ∑ β ∈ indices n N, (inc β i i : ℂ) * F (inc β i) := by
  rw [← Finset.sum_filter_of_ne (p := fun α : MI n => α i ≠ 0)
    (by intro α _ h e; simp [e] at h)]
  symm
  apply Finset.sum_bij (fun β _ => inc β i)
  · intro β h
    simp only [Finset.mem_filter, mem_idx, deg_inc, Nat.add_lt_add_iff_right]
    exact ⟨mem_idx.mp h, by simp [inc]⟩
  · intro a _ b _ e
    funext j
    have h := congrFun e j
    by_cases hj : j = i
    · subst j; simpa [inc] using h
    simpa [inc,hj] using h
  · intro α h
    rw [Finset.mem_filter, mem_idx] at h
    let β := Function.update α i (α i - 1)
    have eq : inc β i = α := by
      simp [inc,β,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h.2)]
    refine ⟨β,mem_idx.mpr ?_,eq⟩
    have he := deg_inc β i
    rw [eq] at he
    omega
  · intros; rfl

def poly (f : Sym n) (μ ν : MI n) (x ξ η : E n) (N : ℕ) (t : ℝ) :=
  ∑ α ∈ indices n N, (t : ℂ) ^ degree α * coeff η α * mixed μ (α + ν) f (x,ξ)

lemma inc_add (α ν : MI n) (i : Fin n) : inc α i + ν = α + inc ν i := by
  funext j
  by_cases h : j = i
  · subst j; simp [inc]; omega
  simp [inc,h]

lemma poly_deriv (f : Sym n) (μ ν : MI n) (x ξ η : E n) (N : ℕ) (t : ℝ) :
    HasDerivAt (poly f μ ν x ξ η (N+1))
      (∑ i, (η i : ℂ) * poly f μ (inc ν i) x ξ η N t) t := by
  let F := fun α : MI n => (t : ℂ) ^ (degree α - 1) * coeff η α * mixed μ (α+ν) f (x,ξ)
  have eq : (∑ α ∈ indices n (N+1), (degree α : ℂ) * F α) =
      ∑ i, (η i : ℂ) * poly f μ (inc ν i) x ξ η N t := by
    simp only [show ∀ α : MI n, (degree α : ℂ) = ∑ i, (α i : ℂ) by
      intro α; simp [degree], Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [reindex, poly, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    unfold F
    rw [deg_inc, Nat.add_sub_cancel, inc_add, ← mul_assoc, mul_left_comm, coeff_inc]
    ring
  rw [← eq]
  unfold poly
  apply HasDerivAt.fun_sum
  intro α _
  convert ((((hasDerivAt_id' t).pow (degree α)).ofReal_comp).mul_const
    (coeff η α)).mul_const (mixed μ (α+ν) f (x,ξ)) using 1
  · ext; simp
  · simp [F]; ring

lemma path_deriv {f : Sym n} (hf : ContDiff ℝ ∞ f) (μ ν : MI n) (x ξ η : E n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mixed μ ν f (x,ξ + s • η))
      (∑ i, (η i : ℂ) * mixed μ (inc ν i) f (x,ξ + t • η)) t := by
  have hd : ContDiff ℝ ∞ (mixed μ ν f) :=
    contDiffOn_univ.mp (smooth_partials isOpen_univ hf.contDiffOn _)
  have h : HasDerivAt (fun s : ℝ => (x,ξ + s • η)) (0,η) t := by
    simpa using (hasDerivAt_const t x).prodMk (((hasDerivAt_id' t).smul_const η).const_add ξ)
  have e : (0,η) = ∑ i : Fin n, η i • ((0 : E n),axis i) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum,axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr η).symm
  have hh := ((hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h)
  rw [e,map_sum] at hh
  convert hh using 1
  · rfl
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Complex.real_smul]
  congr 1
  let a := (coords μ).map (fun v => (v,(0 : E n)))
  have perm : ((0,axis i) :: (a ++ xidir ν)).Perm (a ++ xidir (inc ν i)) :=
    List.perm_middle.symm.trans (((coords_inc ν i).map (fun v => (0,v))).append_left a)
  exact (partials_perm isOpen_univ hf.contDiffOn perm (Set.mem_univ _)).symm

def err (f : Sym n) (μ ν : MI n) (x ξ η : E n) (N : ℕ) (t : ℝ) :=
  mixed μ ν f (x,ξ + t • η) - poly f μ ν x ξ η N t

lemma err_zero (f : Sym n) (μ ν : MI n) (x ξ η : E n) (N : ℕ) :
    err f μ ν x ξ η (N+1) 0 = 0 := by
  unfold err poly
  rw [Finset.sum_eq_single (0 : MI n)]
  · simp [degree,coeff]
  · intro α _ ha
    have ne : degree α ≠ 0 := by
      intro he
      apply ha
      funext i
      exact Nat.eq_zero_of_le_zero (he ▸ (show α i ≤ degree α from
        Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    simp [zero_pow ne]
  · simp [mem_idx,degree]

lemma err_deriv {f : Sym n} (hf : ContDiff ℝ ∞ f) (μ ν : MI n) (x ξ η : E n) (N : ℕ) (t : ℝ) :
    HasDerivAt (err f μ ν x ξ η (N+1))
      (∑ i, (η i : ℂ) * err f μ (inc ν i) x ξ η N t) t := by
  simpa only [err,mul_sub,Finset.sum_sub_distrib] using!
    (path_deriv hf μ ν x ξ η t).sub (poly_deriv f μ ν x ξ η N t)

lemma at_one {p : Amplitude n} (μ ν : MI n) (x ξ η : E n) (N : ℕ)
    (hf : ContDiff ℝ ∞ (transform p η)) :
    errorIntegrand p N μ ν x ξ η = err (transform p η) μ ν x ξ η N 1 := by
  simp only [errorIntegrand,err,poly,one_smul,Complex.ofReal_one,one_pow,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  unfold taylorTerm coeff
  rw [mul_assoc]
  let a := (coords μ).map (fun v => (v,(0 : E n)))
  have hc : (xidir (α+ν)).Perm (xidir α ++ xidir ν) := by
    simpa only [xidir,List.map_append] using ((cat α ν).map (fun v => ((0 : E n),v)))
  have perm : (xidir α ++ directions μ ν).Perm (a ++ xidir (α+ν)) := by
    change (xidir α ++ (a ++ xidir ν)).Perm _
    rw [← List.append_assoc]
    apply (List.perm_append_comm.append_right _).trans
    rw [List.append_assoc]
    exact hc.symm.append_left _
  rw [partials_perm isOpen_univ hf.contDiffOn perm (Set.mem_univ _)]
  rfl

variable {X Y : Set (E n)} {m : ℝ}

lemma smooth_fixed (hx : IsCompact X) (hy : IsCompact Y) {p : Amplitude n}
    (hp : Supported X Y m p) (η : E n) : ContDiff ℝ ∞ (transform p η) := by
  exact (transform_smooth hx hy hp.compactBase).comp
    (f := fun z : Base n => (η,z)) (by fun_prop)

lemma segment_weight (ξ η : E n) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    rho (ξ + t • η) ^ s ≤ (2 : ℝ) ^ (|s| / 2) * rho ξ ^ s * rho η ^ |s| := by
  have h : rho (t • η) ≤ rho η := by
    unfold rho
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (mul_nonneg ht.1 (norm_nonneg η))
      (mul_le_of_le_one_left (norm_nonneg η) ht.2) 2) 1)
  have hξ := rho_pos ξ
  exact (C01_02.weight_add s ξ (t • η)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (rho_pos _).le h (abs_nonneg _)) (by positivity))

lemma segment_bound (hx : IsCompact X) (hy : IsCompact Y) (μ ν : MI n) (L N : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {p : Amplitude n} {M : ℝ}, Supported X Y m p → 0 ≤ M → Controlled d M m p →
    ∀ x ξ η, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖err (transform p η) μ ν x ξ η N t‖ ≤
      C * M * rho ξ ^ (m - N - degree ν) * rho η ^ ((N : ℝ) + |m - N - degree ν| - L) := by
  induction N generalizing ν with
  | zero =>
    obtain ⟨d,C,hC,h⟩ := decay (m := m) hx hy μ ν L
    refine ⟨d,C * 2 ^ (|m - degree ν| / 2),by positivity,?_⟩
    intro p M hp hM hc x ξ η t ht
    have hz : indices n 0 = ∅ := Finset.eq_empty_of_forall_notMem fun α => by simp [mem_idx]
    simp only [err,poly,hz,Finset.sum_empty,sub_zero,Nat.cast_zero,zero_add]
    apply (h hp hM hc x η (ξ + t • η)).trans
    have he := rho_pos η
    apply (mul_le_mul_of_nonneg_left (segment_weight ξ η (m - degree ν) ht)
      (show 0 ≤ C * M * rho η ^ (-(L : ℝ)) by positivity)).trans_eq
    rw [sub_eq_add_neg |m - degree ν|, Real.rpow_add he]
    ring
  | succ N ih =>
    choose d C hC h using fun i : Fin n => ih (inc ν i)
    refine ⟨Finset.univ.sup d,∑ i, C i,Finset.sum_nonneg fun i _ => hC i,?_⟩
    intro p M hp hM hc x ξ η t ht
    have hξ := rho_pos ξ
    have he := rho_pos η
    let s := m - ((N+1 : ℕ) : ℝ) - degree ν
    let B := (∑ i, C i) * M * rho ξ ^ s * rho η ^ (((N+1 : ℕ) : ℝ) + |s| - L)
    have hB : 0 ≤ B := by
      have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
      unfold B
      positivity
    let g := fun u : ℝ => ∑ i, (η i : ℂ) * err (transform p η) μ (inc ν i) x ξ η N u
    have hg (u : ℝ) (hu : u ∈ Set.Ico (0:ℝ) 1) : ‖g u‖ ≤ B := by
      unfold B g
      rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      have hc' : Controlled (d i) M m p :=
        fun a b c hab => hc a b c (hab.trans (Finset.le_sup (f := d) (Finset.mem_univ i)))
      have hi := h i hp hM hc' x ξ η u ⟨hu.1,hu.2.le⟩
      have hs : m - (N : ℝ) - degree (inc ν i) = s := by
        unfold s
        rw [deg_inc]
        push_cast
        ring
      rw [hs] at hi
      have hn : ‖η i‖ ≤ rho η := by
        apply (PiLp.norm_apply_le η i).trans
        unfold rho
        exact Real.le_sqrt_of_sq_le (by linarith)
      rw [norm_mul,Complex.norm_real]
      apply (mul_le_mul hn hi (norm_nonneg _) he.le).trans_eq
      rw [show ((N+1 : ℕ) : ℝ) + |s| - L = ((N : ℝ) + |s| - L) + 1 by push_cast; ring,
        Real.rpow_add he, Real.rpow_one]
      ring
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := err (transform p η) μ ν x ξ η (N+1)) (f' := g)
      (fun u _ => (err_deriv (smooth_fixed hx hy hp η) μ ν x ξ η N u).hasDerivWithinAt)
      hg t ht
    rw [err_zero,sub_zero,sub_zero] at hmv
    exact hmv.trans (mul_le_of_le_one_right hB ht.2)

theorem bound : TaylorBound := by
  intro n X Y m hx hy N _ μ ν L
  obtain ⟨d,C,hC,h⟩ := segment_bound (m := m) hx hy μ ν L N
  refine ⟨d,C,hC,?_⟩
  intro p M hp hM hc x ξ η
  rw [at_one μ ν x ξ η N (smooth_fixed hx hy hp η)]
  exact h hp hM hc x ξ η 1 ⟨zero_le_one,le_rfl⟩

end JointExpansions.AN19.AmplitudeTaylor
