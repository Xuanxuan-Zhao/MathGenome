import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AmplitudeClassical
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactSymbolTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.AmplitudeClassical
open Bookkeeping KernelLimit CompactSymbolTransform AmplitudeReduction
open private cat degAdd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
open private transfer smoothCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01

variable {n : ℕ} {m : ℝ} {p : Amplitude n}
private def freq (α : MI n) := (coords α).map (fun v => ((0 : E n),(0 : E n),v))
private def dirs (α : MI n) := freq α ++ (coords α).map (fun v => ((0 : E n),v,(0 : E n)))
private def coeff (α : MI n) := (-Complex.I) ^ degree α / ∏ i, (Nat.factorial (α i) : ℂ)
def diagMap (n : ℕ) : Base n →L[ℝ] Triple n :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.id ℝ _)

theorem const_partials (c : ℂ) (f : Sym n) (hf : ContDiff ℝ ∞ f) (ds : List (Base n)) :
    partials ds (fun z => c * f z) = fun z => c * partials ds f z := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    funext z
    change fderiv ℝ (partials ds _) z v = _
    have h : ContDiff ℝ ∞ (partials ds f) :=
      contDiffOn_univ.mp (smooth_partials isOpen_univ hf.contDiffOn ds)
    rw [ih,fderiv_const_mul (h.differentiable (by simp) z)]
    rfl

private theorem local_diag (hp : IsAmplitude Set.univ m p) {K : Set (E n)} (hk : IsCompact K)
    (ν : MI n) (l : List (Fin n)) (b : List (Side n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ,
      ‖partials (l.map paired ++ b.map liftDir ++ freq ν) p (x,x,ξ)‖ ≤
        C * rho ξ ^ (m - degree ν) := by
  have hs : ContDiff ℝ ∞ p := by apply contDiffOn_univ.mp; simpa using hp.2.1
  induction l generalizing b with
  | nil =>
    obtain ⟨α,γ,h⟩ := base_perm b
    obtain ⟨C,hC,bd⟩ := hp.2.2 K (Set.subset_univ _) hk K (Set.subset_univ _) hk α γ ν
    refine ⟨C,hC,fun x hx ξ => ?_⟩
    simp only [List.map_nil,List.nil_append]
    rw [partials_perm isOpen_univ hs.contDiffOn (h.append_right _) (Set.mem_univ _)]
    exact bd x hx x hx ξ
  | cons i l ih =>
    obtain ⟨A,ha,ba⟩ := ih (.inl i :: b)
    obtain ⟨B,hb,bb⟩ := ih (.inr i :: b)
    refine ⟨A+B,add_nonneg ha hb,fun x hx ξ => ?_⟩
    let t := l.map paired ++ b.map liftDir ++ freq ν
    have e (j : Side n) : fderiv ℝ (partials t p) (x,x,ξ) (liftDir j) =
        partials (l.map paired ++ (j :: b).map liftDir ++ freq ν) p (x,x,ξ) := by
      have perm : (liftDir j :: t).Perm
          (l.map paired ++ (j :: b).map liftDir ++ freq ν) :=
        List.perm_middle.symm.append_right _
      exact partials_perm isOpen_univ hs.contDiffOn perm (Set.mem_univ _)
    change ‖fderiv ℝ (partials t p) (x,x,ξ) (paired i)‖ ≤ _
    rw [show paired i = liftDir (.inl i) + liftDir (.inr i) by
      simp [paired,liftDir,unitDir],map_add,e,e,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ba x hx ξ) (bb x hx ξ))

private theorem term_symbol (hp : IsAmplitude Set.univ m p) (α : MI n) :
    IsSymbol Set.univ (m - degree α) (term α p) := by
  have hs : ContDiff ℝ ∞ p := by apply contDiffOn_univ.mp; simpa using hp.2.1
  have hd := smooth_partials isOpen_univ hs.contDiffOn (dirs α)
  have h := (contDiffOn_univ.mp hd).comp (diagMap n).contDiff
  change IsSymbol _ _ (fun z => coeff α * (partials (dirs α) p ∘ diagMap n) z)
  refine ⟨isOpen_univ,(contDiff_const.mul h).contDiffOn,?_⟩
  intro K _ hk μ ν
  let l := blocks (List.finRange n) μ
  let b := (blocks (List.finRange n) α).map (Sum.inr (α := Fin n))
  obtain ⟨C,hC,bd⟩ := local_diag hp hk (ν+α) l b
  refine ⟨‖coeff α‖ * C,mul_nonneg (norm_nonneg _) hC,fun x hx ξ => ?_⟩
  let ds := (coords μ).map (fun v => (v,(0 : E n))) ++ (coords ν).map (fun v => (0,v))
  have e : ds.map (diagMap n) = l.map paired ++ freq ν := by
    have em : coords μ = l.map axis := by simp [coords,l,blocks,List.map_flatMap,axis]
    simp only [ds,em,List.map_append,List.map_map]
    rfl
  have eb : dirs α = freq α ++ b.map liftDir := by
    unfold dirs
    congr 1
    have ea : coords α = (blocks (List.finRange n) α).map axis := by
      simp [coords,blocks,List.map_flatMap,axis]
    rw [ea,List.map_map]
    unfold b
    rw [List.map_map]
    rfl
  have ef : (freq ν ++ freq α).Perm (freq (ν+α)) := by
    simpa [freq] using (cat ν α).symm.map (fun v => ((0 : E n),(0 : E n),v))
  have perm : (ds.map (diagMap n) ++ dirs α).Perm
      (l.map paired ++ b.map liftDir ++ freq (ν+α)) := by
    rw [e,eb,List.append_assoc,List.append_assoc,← List.append_assoc (freq ν)]
    exact (List.perm_append_comm.trans (ef.append_left _)).append_left _
  unfold mixed
  simp only [const_partials _ _ h]
  change ‖coeff α * partials ds (partials (dirs α) p ∘ diagMap n) (x,ξ)‖ ≤ _
  rw [pull_partials isOpen_univ hd (diagMap n) ds (x,ξ) (Set.mem_univ _)]
  have split : partials (ds.map (diagMap n)) (partials (dirs α) p) =
      partials (ds.map (diagMap n) ++ dirs α) p := by simp [partials,List.foldr_append]
  change ‖coeff α * partials (ds.map (diagMap n)) (partials (dirs α) p) (x,x,ξ)‖ ≤ _
  rw [split,partials_perm isOpen_univ hs.contDiffOn perm (Set.mem_univ _),norm_mul,mul_assoc]
  have t := bd x hx ξ
  rw [degAdd,Nat.cast_add,add_comm (degree ν : ℝ),sub_add_eq_sub_sub] at t
  exact mul_le_mul_of_nonneg_left t (norm_nonneg _)

private def cone (n : ℕ) : Set (Triple n) :=
  Set.univ ×ˢ Set.univ ×ˢ {ξ | ξ ≠ 0}

private theorem op (n : ℕ) : IsOpen (cone n) :=
  isOpen_univ.prod (isOpen_univ.prod isOpen_ne)

private def dil (n : ℕ) (r : ℝ) : Triple n →L[ℝ] Triple n :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (((ContinuousLinearMap.fst ℝ _ _).prod (r • ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.snd ℝ _ _))

private def scales (m : ℝ) (p : Amplitude n) : Prop :=
  ContDiffOn ℝ ∞ p (cone n) ∧ ∀ z ∈ cone n, ∀ r : ℝ, 0 < r →
    p (dil n r z) = (r ^ m) • p z

private theorem step (hp : scales m p) (v : Triple n) (k : ℝ)
    (hv : ∀ r : ℝ, 0 < r → dil n r v = (r ^ k) • v) :
    scales (m-k) (fun z => fderiv ℝ p z v) := by
  refine ⟨smooth_partials (op n) hp.1 [v],?_⟩
  intro z hz r hr
  have hd : dil n r z ∈ cone n :=
    ⟨trivial,trivial,smul_ne_zero hr.ne' hz.2.2⟩
  have eq : p ∘ dil n r =ᶠ[𝓝 z] (r ^ m) • p :=
    ((op n).eventually_mem hz).mono fun w hw => hp.2 w hw r hr
  have diff (w) (hw : w ∈ cone n) :=
    (hp.1.contDiffAt ((op n).mem_nhds hw)).differentiableAt (by simp)
  have de := eq.fderiv_eq (𝕜 := ℝ)
  rw [((diff _ hd).hasFDerivAt.comp z (dil n r).hasFDerivAt).fderiv,
    fderiv_const_smul (diff _ hz)] at de
  have e := DFunLike.congr_fun de v
  change fderiv ℝ p (dil n r z) (dil n r v) = (r ^ m) • fderiv ℝ p z v at e
  rw [hv r hr,map_smul] at e
  rw [Real.rpow_sub hr,div_eq_inv_mul,mul_smul,← e,inv_smul_smul₀ (Real.rpow_pos_of_pos hr k).ne']

private theorem term_hom (hp : scales m p) (α : MI n) :
    HomogeneousOn Set.univ (m - degree α) (term α p) ∧
      ContDiffOn ℝ ∞ (term α p) (Set.univ ×ˢ {ξ | ξ ≠ 0}) := by
  have hy (l : List (E n)) : scales m (partials (l.map (fun v => (0,v,0))) p) := by
    induction l with
    | nil => exact hp
    | cons v l ih =>
      have h := step ih (0,v,0) 0 (fun r _ => by
        change ((0 : E n),v,r • (0 : E n)) = _
        rw [smul_zero,Real.rpow_zero,one_smul])
      rw [sub_zero] at h
      exact h
  let q := partials ((coords α).map (fun v => ((0 : E n),v,(0 : E n)))) p
  have hf (l : List (E n)) : scales (m-l.length) (partials (l.map (fun v => (0,0,v))) q) := by
    induction l with
    | nil => simp only [List.length_nil,Nat.cast_zero,sub_zero]; exact hy _
    | cons v l ih =>
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,← sub_sub]
      exact step ih (0,0,v) 1 (fun r _ => by
        change ((0 : E n),(0 : E n),r • v) = _
        simp)
  have h : scales (m-degree α) (partials (dirs α) p) := by
    rw [← coords_len]
    unfold dirs partials
    rw [List.foldr_append]
    exact hf _
  change HomogeneousOn _ _ (fun z => coeff α * partials (dirs α) p (diagMap n z)) ∧
    ContDiffOn ℝ ∞ (fun z => coeff α * partials (dirs α) p (diagMap n z)) _
  refine ⟨?_,contDiffOn_const.mul (h.1.comp (diagMap n).contDiff.contDiffOn
    (fun z hz => ⟨trivial,trivial,hz.2⟩))⟩
  intro x _ ξ hξ r hr
  change coeff α * partials (dirs α) p (dil n r (x,x,ξ)) = _
  rw [h.2 (x,x,ξ) ⟨trivial,trivial,hξ⟩ r hr,mul_smul_comm]
  rfl

section linear
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set V} {f g : V → ℂ}

private lemma padd (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (l : List V) : Set.EqOn (partials l (f + g)) (partials l f + partials l g) S := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons v l ih =>
    intro z hz
    have hn := ho.mem_nhds hz
    change fderiv ℝ (partials l _) z v = _
    rw [(ih.eventuallyEq_of_mem hn).fderiv_eq, fderiv_add
      (((smooth_partials ho hf l).contDiffAt hn).differentiableAt (by simp))
      (((smooth_partials ho hg l).contDiffAt hn).differentiableAt (by simp))]
    rfl

private lemma psub (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (l : List V) : Set.EqOn (partials l (f - g)) (partials l f - partials l g) S := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons v l ih =>
    intro z hz
    have hn := ho.mem_nhds hz
    change fderiv ℝ (partials l _) z v = _
    rw [(ih.eventuallyEq_of_mem hn).fderiv_eq, fderiv_sub
      (((smooth_partials ho hf l).contDiffAt hn).differentiableAt (by simp))
      (((smooth_partials ho hg l).contDiffAt hn).differentiableAt (by simp))]
    rfl

private lemma psum (ho : IsOpen S) (b : ℕ → V → ℂ)
    (hb : ∀ j, ContDiffOn ℝ ∞ (b j) S) (l : List V) {z : V} (hz : z ∈ S) (N : ℕ) :
    partials l (fun w => ∑ j ∈ Finset.range N, b j w) z =
      ∑ j ∈ Finset.range N, partials l (b j) z := by
  induction N with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    cases l with
    | nil => rfl
    | cons v l =>
      have h (t : List V) : partials t (fun _ => 0) = (0 : V → ℂ) := by
        induction t with
        | nil => rfl
        | cons u t ih =>
          funext x
          change fderiv ℝ (partials t _) x u = 0
          rw [ih]
          simp
      exact congrFun (h (v :: l)) z
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    rw [← ih]
    exact padd ho (ContDiffOn.sum (s := Finset.range N) (f := b) (fun j _ => hb j))
      (hb N) l hz

private lemma pcongr {z : V} (h : f =ᶠ[𝓝 z] g) (l : List V) :
    partials l f z = partials l g z := by
  induction l generalizing z with
  | nil => exact h.eq_of_nhds
  | cons v l ih =>
    have he : partials l f =ᶠ[𝓝 z] partials l g :=
      h.eventually_nhds.mono fun _ e => ih e
    change fderiv ℝ (partials l f) z v = _
    rw [he.fderiv_eq]
    rfl
end linear

private lemma add_symbol {a b : Sym n} (ha : IsSymbol Set.univ m a)
    (hb : IsSymbol Set.univ m b) : IsSymbol Set.univ m (a+b) := by
  refine ⟨ha.1,ha.2.1.add hb.2.1,?_⟩
  intro K hK hk α β
  obtain ⟨A,hA,ba⟩ := ha.2.2 K hK hk α β
  obtain ⟨B,hB,bb⟩ := hb.2.2 K hK hk α β
  refine ⟨A+B,add_nonneg hA hB,fun x hx ξ => ?_⟩
  unfold mixed
  rw [padd (isOpen_univ.prod isOpen_univ) ha.2.1 hb.2.1 _ (show (x,ξ) ∈ _ from
    ⟨trivial,trivial⟩),Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ba x hx ξ) (bb x hx ξ))

private lemma add_terms (a : Sym n) (ha : IsSymbol Set.univ m a)
    (s : Finset (MI n)) (b : MI n → Sym n) (hb : ∀ α ∈ s, IsSymbol Set.univ m (b α)) :
    IsSymbol Set.univ m (a + ∑ α ∈ s, b α) := by
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm (b i),← add_assoc]
    exact add_symbol (ih (fun j hj => hb j (Finset.mem_insert_of_mem hj)))
      (hb i (Finset.mem_insert_self _ _))

private theorem mem_indices (α : MI n) (N : ℕ) : α ∈ indices n N ↔ degree α < N := by
  rw [indices,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr ?_),h⟩⟩
  exact lt_of_le_of_lt (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)) h

private def collected (b : ℕ → Amplitude n) (k : ℕ) : Sym n := fun z =>
  ∑ α ∈ indices n (k+1), term α (b (k-degree α)) z

private theorem collected_data {b : ℕ → Amplitude n} (hb : ∀ j : ℕ, scales (m-j) (b j))
    (k : ℕ) : HomogeneousOn Set.univ (m-k) (collected b k) ∧
      ContDiffOn ℝ ∞ (collected b k) (Set.univ ×ˢ {ξ | ξ ≠ 0}) := by
  constructor
  · intro x hx ξ hξ r hr
    unfold collected
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hl := Nat.le_of_lt_succ ((mem_indices α _).mp hα)
    have h := (term_hom (hb (k-degree α)) α).1 x hx ξ hξ r hr
    rw [Nat.cast_sub hl,show m - ((k : ℝ) - degree α) - degree α = m-k by ring] at h
    exact h
  · exact ContDiffOn.sum fun α _ => (term_hom (hb _) α).2

private theorem regroup (b : ℕ → Amplitude n) (N : ℕ) (z : Base n) :
    ∑ k ∈ Finset.range N, collected b k z =
      ∑ α ∈ indices n N, ∑ j ∈ Finset.range (N-degree α), term α (b j) z := by
  let f (k : ℕ) (α : MI n) := if degree α ≤ k then term α (b (k-degree α)) z else 0
  have e (k) (hk : k ∈ Finset.range N) :
      collected b k z = ∑ α ∈ indices n N, f k α := by
    unfold f
    rw [← Finset.sum_filter]
    have eq : (indices n N).filter (fun α => degree α ≤ k) = indices n (k+1) := by
      ext α
      rw [Finset.mem_filter,mem_indices,mem_indices]
      have := Finset.mem_range.mp hk
      omega
    rw [eq]
    rfl
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hl := (mem_indices α _).mp hα
  have hr := Finset.sum_range_add (fun k => f k α) (degree α) (N-degree α)
  rw [Nat.add_sub_of_le hl.le] at hr
  rw [hr,Finset.sum_eq_zero (s := Finset.range (degree α)) (fun k hk =>
    show f k α = 0 by simp [f,not_le.mpr (Finset.mem_range.mp hk)]),zero_add]
  exact Finset.sum_congr rfl fun j _ => by simp [f]

private def residual (p : Amplitude n) (χ : E n → ℂ) (b : ℕ → Amplitude n) (N : ℕ) :
    Amplitude n := fun w => p w - ∑ j ∈ Finset.range N, χ w.2.2 * b j w

private theorem term_residual {b : ℕ → Amplitude n} (hp : ContDiff ℝ ∞ p)
    (hb : ∀ j : ℕ, scales (m-j) (b j)) {χ : E n → ℂ} {R : ℝ}
    (hc : ∀ ξ, R < ‖ξ‖ → χ ξ = 1) (z : Base n) (hz : R < ‖z.2‖) (hne : z.2 ≠ 0)
    (α : MI n) (N : ℕ) :
    term α (residual p χ b N) z = term α p z -
      ∑ j ∈ Finset.range N, term α (b j) z := by
  let w : Triple n := (z.1,z.1,z.2)
  have hw : w ∈ cone n := ⟨trivial,trivial,hne⟩
  let g : Amplitude n := fun t => ∑ j ∈ Finset.range N, b j t
  have hg : ContDiffOn ℝ ∞ g (cone n) := ContDiffOn.sum fun j _ => (hb j).1
  have e : residual p χ b N =ᶠ[𝓝 w] p - g := by
    have h : Continuous (fun t : Triple n => ‖t.2.2‖) := by fun_prop
    filter_upwards [h.continuousAt (x := w) (lt_mem_nhds hz)] with t ht
    simp [residual,g,hc t.2.2 ht]
  change coeff α * partials (dirs α) (residual p χ b N) w = _
  rw [pcongr e,psub (op n) hp.contDiffOn hg _ hw,Pi.sub_apply]
  unfold g
  rw [psum (op n) b (fun j => (hb j).1) _ hw,mul_sub,Finset.mul_sum]
  rfl

theorem of_expansion : AmplitudeReduction.Expected.expansion →
    AmplitudeReduction.Expected.classical := by
  intro expansion n X Y m p hx hy hs hc
  obtain ⟨hp,χ,b,hχ,hb,hr⟩ := hc
  have h : ∀ j : ℕ, scales (m-j) (b j) := by
    intro j
    exact ⟨(hb j).1, fun z hz r hpos =>
      (hb j).2 z.1 hz.1 z.2.1 hz.2.1 z.2.2 hz.2.2 r hpos⟩
  have ha := (reduction hx hy hs).2.2.1
  refine ⟨χ,collected b,ha,hχ,collected_data h,?_⟩
  intro N hN
  let t (α : MI n) := term α (residual p χ b (N-degree α))
  have ht (α) (hα : α ∈ indices n N) : IsSymbol Set.univ (m-N) (t α) := by
    have hl := (mem_indices α _).mp hα
    have ht := term_symbol (hr (N-degree α) (Nat.sub_pos_of_lt hl)) α
    rw [Nat.cast_sub hl.le,show m - ((N : ℝ) - degree α) - degree α = m-N by ring] at ht
    exact ht
  have bound := add_terms _ (expansion hx hy hs N hN) _ t ht
  obtain ⟨R,hR⟩ := hχ.2.2
  refine transfer isOpen_univ ?_ bound.2.2 (max R 0) ?_
  · unfold remainderSym
    refine ha.2.1.sub (ContDiffOn.sum fun j _ => ?_)
    intro z hz
    exact (smoothCut isOpen_univ (collected_data h j).2 hχ hz.1).contDiffWithinAt
  · intro z hz
    have hRz := (le_max_left R 0).trans_lt hz
    have hne := norm_pos_iff.mp ((le_max_right R 0).trans_lt hz)
    have sm : ContDiff ℝ ∞ p := by apply contDiffOn_univ.mp; simpa using hp.2.1
    simp only [remainderSym,hR _ hRz,one_mul,regroup,remainder,Pi.add_apply,
      Pi.sub_apply,Finset.sum_apply,t,term_residual sm h hR z hRz hne,Finset.sum_sub_distrib]
    exact (sub_add_sub_cancel _ _ _).symm

end JointExpansions.AN19.AmplitudeClassical
