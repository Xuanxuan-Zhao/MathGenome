import Mathlib.Tactic.FieldSimp
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_02
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.C01_02
open Bookkeeping
variable {n : ℕ} {a b : Sym n} {S : Set (E n × E n)} {z : E n × E n}
  {N : ℕ} {A B m l : ℝ}

private lemma pos (ξ : E n) : 0 < rho ξ := by unfold rho; positivity

private lemma peetre (ξ η : E n) : rho (ξ + η) ≤ Real.sqrt 2 * rho ξ * rho η := by
  unfold rho
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ξ η) 2
  nlinarith [sq_nonneg (‖ξ‖ - ‖η‖), sq_nonneg (‖ξ‖ * ‖η‖)]

theorem weight_add : Expected.weight_add := by
  intro n s ξ η
  have aux (t : ℝ) (ht : 0 ≤ t) (x y : E n) :
      rho (x+y) ^ t ≤ (2 : ℝ) ^ (t/2) * rho x ^ t * rho y ^ t := by
    have h := Real.rpow_le_rpow (pos _).le (peetre x y) ht
    rw [Real.mul_rpow (mul_nonneg (by positivity) (pos _).le) (pos _).le,
      Real.mul_rpow (by positivity) (pos _).le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num), show 1 / 2 * t = t/2 by ring] at h
    exact h
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
    exact aux _ hs _ _
  · have h := aux (-s) (neg_nonneg.mpr hs) (ξ+η) (-η)
    rw [add_neg_cancel_right, show rho (-η) = rho η by simp [rho]] at h
    rw [abs_of_nonpos hs]
    have e (x : E n) : rho x ^ s = (rho x ^ (-s))⁻¹ := by
      rw [Real.rpow_neg (pos _).le, inv_inv]
    rw [e (ξ+η), e ξ, inv_eq_one_div, inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos (pos _) _)]
    field_simp [Real.rpow_pos_of_pos (pos ξ) (-s)]
    rw [neg_div] at h
    linarith

theorem finite_bounds : Expected.finite_bounds := by
  intro n K m a h N
  choose C _ hc using h
  let f (u : Fin n → Fin (N+1)) : MI n := fun i => u i
  obtain ⟨M,hM⟩ := Finite.bddAbove_range (fun p : (Fin n → Fin (N+1)) × (Fin n → Fin (N+1)) => C (f p.1) (f p.2))
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro x hx ξ α β hab
  apply (hc α β x hx ξ).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (pos _).le _)
  have t (γ : MI n) (i : Fin n) : γ i ≤ degree γ :=
    Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact le_max_of_le_left (hM (Set.mem_range.mpr ⟨(fun i => ⟨α i, Nat.lt_succ_of_le ((t α i).trans (by omega))⟩,
    fun i => ⟨β i, Nat.lt_succ_of_le ((t β i).trans (by omega))⟩), rfl⟩))

private def word (α β : MI n) :=
  (coords α).map (fun v => (v, (0 : E n))) ++ (coords β).map (fun v => ((0 : E n), v))

private lemma len (α β : MI n) : (word α β).length = degree α + degree β := by
  simp [word, coords, List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n), degree]

private lemma shuffle {T : Type} (u v w t : List T) :
    (u ++ v ++ (w ++ t)).Perm (u ++ w ++ (v ++ t)) := by
  rw [List.append_assoc, List.append_assoc, ← List.append_assoc v, ← List.append_assoc w]
  exact (List.perm_append_comm.append_right t).append_left u

private lemma cat (α β : MI n) : (coords (α+β)).Perm (coords α ++ coords β) := by
  unfold coords
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons, Pi.add_apply, List.replicate_add] at ih ⊢
    exact ((List.Perm.refl _).append ih).trans (shuffle _ _ _ _)

private lemma words (α β γ δ : MI n) :
    (word (α+γ) (β+δ)).Perm (word α β ++ word γ δ) := by
  unfold word
  have h := ((cat α γ).map (fun v => (v, (0 : E n)))).append
    ((cat β δ).map (fun v => ((0 : E n),v)))
  simp only [List.map_append] at h
  exact h.trans (shuffle _ _ _ _)

private lemma sm (hs : IsOpen S) (ha : ContDiffOn ℝ ∞ a S) (ds : List (E n × E n)) :
    ContDiffOn ℝ ∞ (partials ds a) S := by
  induction ds with
  | nil => exact ha
  | cons v ds ih =>
    exact (ih.fderiv_of_isOpen (m := ∞) hs (by simp)).clm_apply (contDiffOn_const (c := v))

private lemma perm (hs : IsOpen S) (ha : ContDiffOn ℝ ∞ a S)
    {u v : List (E n × E n)} (hp : u.Perm v) : Set.EqOn (partials u a) (partials v a) S := by
  induction hp with
  | nil => exact Set.eqOn_refl _ _
  | trans _ _ h k => exact h.trans k
  | cons i _ h =>
    intro z hz
    exact DFunLike.congr_fun ((h.eventuallyEq_of_mem (hs.mem_nhds hz)).fderiv (𝕜 := ℝ)).eq_of_nhds i
  | swap i j ds =>
    intro z hz
    have d := (sm hs ha ds).contDiffAt (hs.mem_nhds hz)
    have e := ((sm hs ha ds).fderiv_of_isOpen (m := ∞) hs (by simp)).contDiffAt (hs.mem_nhds hz)
    change fderiv ℝ (fun w => fderiv ℝ (partials ds a) w i) z j =
      fderiv ℝ (fun w => fderiv ℝ (partials ds a) w j) z i
    rw [fderiv_clm_apply (e.differentiableAt (by simp)) (differentiableAt_const i),
      fderiv_clm_apply (e.differentiableAt (by simp)) (differentiableAt_const j)]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add]
    exact d.isSymmSndFDerivAt (by simp) j i

private lemma degAdd (α β : MI n) : degree (α+β) = degree α + degree β := by
  simp [degree, Finset.sum_add_distrib]

private lemma compose (hs : IsOpen S) (hz : z ∈ S) (ha : ContDiffOn ℝ ∞ a S)
    (α β γ δ : MI n) :
    mixed γ δ (mixed α β a) z = mixed (γ+α) (δ+β) a z := by
  have h := perm hs ha (words γ δ α β) hz
  simpa only [mixed, word, partials, List.foldr_append] using h.symm

private lemma diffBd (hs : IsOpen S) (hz : z ∈ S) (ha : ContDiffOn ℝ ∞ a S)
    (α β : MI n) (h : Bound (N + degree α + degree β) A m a z) :
    Bound N A (m - degree β) (mixed α β a) z := by
  intro γ δ hd
  rw [compose hs hz ha]
  have t := h (γ+α) (δ+β) (by rw [degAdd, degAdd]; omega)
  rw [degAdd, Nat.cast_add, show m - ((degree δ : ℝ) + degree β) =
    m - degree β - degree δ by ring] at t
  exact t

theorem derivative_bounds : Expected.derivative_bounds := by
  intro n U m M a z ho hz ha α β N h
  exact diffBd (ho.prod isOpen_univ) ⟨hz,trivial⟩ ha α β h

private lemma splitMI (α : MI n) (h : 0 < degree α) :
    ∃ u v : MI n, α = u+v ∧ degree v = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra! hh
    simp [degree,hh] at h
  let v : MI n := Pi.single i 1
  refine ⟨α-v,v,?_,by simp [v,degree,Pi.single_apply]⟩
  funext j
  simp only [Pi.add_apply, Pi.sub_apply, v, Pi.single_apply]
  split
  · subst j; omega
  · simp

private lemma zeroWord (α β : MI n) (h : degree α + degree β = 0) :
    mixed α β a = a := by
  change partials (word α β) a = a
  rw [List.length_eq_zero_iff.mp ((len α β).trans h)]
  rfl

private lemma oneWord (α β : MI n) (h : degree α + degree β = 1) :
    ∃ v : E n × E n, ∀ f : Sym n, mixed α β f = fun w => fderiv ℝ f w v := by
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp ((len α β).trans h)
  refine ⟨v,fun f => ?_⟩
  change partials (word α β) f = _
  rw [hv]
  rfl

private lemma build (hs : IsOpen S) (hz : z ∈ S) (ha : ContDiffOn ℝ ∞ a S)
    (h : ‖a z‖ ≤ A * rho z.2 ^ m)
    (step : ∀ α β : MI n, degree α + degree β = 1 →
      Bound N A (m - degree β) (mixed α β a) z) :
    Bound (N+1) A m a z := by
  intro α β hd
  by_cases e : degree α + degree β = 0
  · rw [zeroWord α β e, show degree β = 0 by omega, Nat.cast_zero, sub_zero]
    exact h
  obtain ⟨u,v,r,s,rfl,rfl,he⟩ : ∃ u v r s : MI n, α = u+r ∧ β = v+s ∧ degree r + degree s = 1 := by
    by_cases hα : 0 < degree α
    · obtain ⟨u,r,hu,hr⟩ := splitMI α hα
      exact ⟨u,β,r,0,hu,by simp,by simp [hr,show degree (0 : MI n) = 0 by simp [degree]]⟩
    · obtain ⟨v,s,hv,hs'⟩ := splitMI β (by omega)
      exact ⟨α,v,0,s,by simp,hv,by simp [hs',show degree (0 : MI n) = 0 by simp [degree]]⟩
  rw [degAdd,degAdd] at hd
  rw [← compose hs hz ha, degAdd, Nat.cast_add,
    show m - ((degree v : ℝ) + degree s) = m - degree s - degree v by ring]
  exact step r s he u v (by omega)

private lemma dAt (hs : IsOpen S) (ha : ContDiffOn ℝ ∞ a S) (hz : z ∈ S) :
    DifferentiableAt ℝ a z := (ha.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)

private lemma congrBd (h : Bound N A m a z) (e : a =ᶠ[𝓝 z] b) : Bound N A m b z := by
  have he (ds : List (E n × E n)) : partials ds a =ᶠ[𝓝 z] partials ds b := by
    induction ds with
    | nil => exact e
    | cons v ds ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun w hw => DFunLike.congr_fun hw v
  intro α β hd
  rw [show mixed α β b z = mixed α β a z from (he (word α β)).eq_of_nhds.symm]
  exact h α β hd

private lemma addBd (hs : IsOpen S) (hz : z ∈ S) (ha : ContDiffOn ℝ ∞ a S)
    (hb : ContDiffOn ℝ ∞ b S) (h : Bound N A m a z) (k : Bound N B m b z) :
    Bound N (A+B) m (a+b) z := by
  have he (ds : List (E n × E n)) :
      Set.EqOn (partials ds (a+b)) (partials ds a + partials ds b) S := by
    induction ds with
    | nil => exact Set.eqOn_refl _ _
    | cons v ds ih =>
      intro w hw
      change fderiv ℝ (partials ds (a+b)) w v = _
      rw [(ih.eventuallyEq_of_mem (hs.mem_nhds hw)).fderiv.eq_of_nhds,
        fderiv_add (dAt hs (sm hs ha ds) hw) (dAt hs (sm hs hb ds) hw)]
      rfl
  intro α β hd
  rw [show mixed α β (a+b) z = mixed α β a z + mixed α β b z from he (word α β) hz, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h α β hd) (k α β hd))

private lemma negBd (h : Bound N A m a z) : Bound N A m (-a) z := by
  have he (ds : List (E n × E n)) : partials ds (-a) = -partials ds a := by
    induction ds with
    | nil => rfl
    | cons v ds ih =>
      funext w
      change fderiv ℝ (partials ds (-a)) w v = _
      rw [ih, fderiv_neg]
      rfl
  intro α β hd
  rw [show mixed α β (-a) = -mixed α β a from he (word α β), Pi.neg_apply, norm_neg]
  exact h α β hd

private lemma monoBd {k : ℕ} (h : Bound N A m a z) (hk : k ≤ N) (hA : A ≤ B) :
    Bound k B m a z := fun α β hd => (h α β (hd.trans hk)).trans
      (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (pos _).le _))

private lemma valBd (h : Bound N A m a z) : ‖a z‖ ≤ A * rho z.2 ^ m := by
  have e : degree (0 : MI n) = 0 := by simp [degree]
  simpa [zeroWord (a := a) 0 0 (by simp [e]),e] using h 0 0 (by simp [e])

private lemma baseBd (h : ‖a z‖ ≤ A * rho z.2 ^ m) : Bound 0 A m a z := by
  intro α β hd
  rw [zeroWord α β (by omega), show degree β = 0 by omega, Nat.cast_zero, sub_zero]
  exact h

private lemma smMix (hs : IsOpen S) (ha : ContDiffOn ℝ ∞ a S) (α β : MI n) :
    ContDiffOn ℝ ∞ (mixed α β a) S := sm hs ha (word α β)

private lemma firstBd (hs : IsOpen S) (hz : z ∈ S) (ha : ContDiffOn ℝ ∞ a S)
    (h : Bound (N+1) A m a z) {α β : MI n} (e : degree α + degree β = 1) :
    Bound N A (m-degree β) (mixed α β a) z :=
  diffBd hs hz ha α β (monoBd h (by omega) le_rfl)

private lemma mulVal (hA : 0 ≤ A) (h : Bound N A m a z) (k : Bound N B l b z) :
    ‖(a*b) z‖ ≤ A*B * rho z.2 ^ (m+l) := by
  rw [Pi.mul_apply, norm_mul, Real.rpow_add (pos _), mul_mul_mul_comm A]
  exact mul_le_mul (valBd h) (valBd k) (norm_nonneg _)
    (mul_nonneg hA (Real.rpow_nonneg (pos _).le _))

private lemma prodBd (N : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {S : Set (E n × E n)} {z : E n × E n}
      {m l : ℝ} {a b : Sym n}, IsOpen S → z ∈ S → ContDiffOn ℝ ∞ a S →
      ContDiffOn ℝ ∞ b S → Bound N A m a z → Bound N B l b z → Bound N C (m+l) (a*b) z := by
  induction N with
  | zero =>
    refine ⟨A*B,mul_nonneg hA hB,?_⟩
    intro n S z m l a b hs hz ha hb h k
    exact baseBd (mulVal hA h k)
  | succ N ih =>
    obtain ⟨C,hC,hp⟩ := ih
    refine ⟨max (A*B) (C+C),le_max_of_le_left (mul_nonneg hA hB),?_⟩
    intro n S z m l a b hs hz ha hb h k
    apply build hs hz (ha.mul hb)
    · exact (mulVal hA h k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (pos _).le _))
    intro α β e
    have x := hp hs hz ha (smMix hs hb α β) (monoBd h (Nat.le_succ N) le_rfl)
      (firstBd hs hz hb k e)
    have y := hp hs hz (smMix hs ha α β) hb (firstBd hs hz ha h e)
      (monoBd k (Nat.le_succ N) le_rfl)
    rw [← add_sub_assoc] at x
    rw [show m - (degree β : ℝ) + l = m+l-degree β by ring] at y
    apply congrBd (monoBd (addBd hs hz (ha.mul (smMix hs hb α β))
      ((smMix hs ha α β).mul hb) x y) le_rfl (le_max_right _ _))
    obtain ⟨v,hv⟩ := oneWord α β e
    filter_upwards [hs.mem_nhds hz] with w hw
    rw [hv,hv,hv]
    dsimp only
    rw [fderiv_fun_mul (dAt hs ha hw) (dAt hs hb hw)]
    simp [mul_comm]

theorem product_bounds : Expected.product_bounds := by
  intro N A B hA hB
  obtain ⟨C,hC,h⟩ := prodBd N A B hA hB
  refine ⟨C,hC,?_⟩
  intro n U m l a b z ho hz ha hb x y
  exact h (ho.prod isOpen_univ) ⟨hz,trivial⟩ ha hb x y

private lemma invVal {c : ℝ} (hc : 0 < c) (h : c * rho z.2 ^ m ≤ ‖a z‖) :
    ‖a⁻¹ z‖ ≤ c⁻¹ * rho z.2 ^ (-m) := by
  rw [Pi.inv_apply, norm_inv, Real.rpow_neg (pos _).le, ← mul_inv]
  exact inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos (pos _) _)) h

private lemma invDiff (hs : IsOpen S) (hz : z ∈ S) (ha : ContDiffOn ℝ ∞ a S)
    (hne : a z ≠ 0) (v : E n × E n) :
    fderiv ℝ a⁻¹ z v = -(fderiv ℝ a z v * (a z)⁻¹ * (a z)⁻¹) := by
  have d := ((hasFDerivAt_inv hne).restrictScalars ℝ).comp z (dAt hs ha hz).hasFDerivAt
  change fderiv ℝ ((fun x : ℂ => x⁻¹) ∘ a) z v = _
  rw [d.fderiv]
  change fderiv ℝ a z v * (-(a z ^ 2)⁻¹) = _
  rw [← inv_pow]
  ring

private lemma invBd (N : ℕ) (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {S : Set (E n × E n)} {z : E n × E n}
      {m : ℝ} {a : Sym n}, IsOpen S → z ∈ S → ContDiffOn ℝ ∞ a S →
      (∀ w ∈ S, a w ≠ 0) → Bound N A m a z → c * rho z.2 ^ m ≤ ‖a z‖ →
      Bound N C (-m) a⁻¹ z := by
  induction N with
  | zero =>
    refine ⟨c⁻¹,by positivity,?_⟩
    intro n S z m a hs hz ha hn h hl
    exact baseBd (invVal hc hl)
  | succ N ih =>
    obtain ⟨B,hB,hi⟩ := ih
    obtain ⟨C,hC,hp⟩ := prodBd N A B hA hB
    obtain ⟨D,hD,hq⟩ := prodBd N C B hC hB
    refine ⟨max c⁻¹ D,le_max_of_le_right hD,?_⟩
    intro n S z m a hs hz ha hn h hl
    have si := ha.inv hn
    have k := hi hs hz ha hn (monoBd h (Nat.le_succ N) le_rfl) hl
    apply build hs hz si
    · exact (invVal hc hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (pos _).le _))
    intro α β e
    have sd := smMix hs ha α β
    have t := hq hs hz (sd.mul si) si (hp hs hz sd si (firstBd hs hz ha h e) k) k
    rw [show m - (degree β : ℝ) + -m + -m = -m - degree β by ring] at t
    apply congrBd (monoBd (negBd t) le_rfl (le_max_right _ _))
    obtain ⟨v,hv⟩ := oneWord α β e
    filter_upwards [hs.mem_nhds hz] with w hw
    rw [hv,hv]
    exact (invDiff hs hw ha (hn w hw) v).symm

theorem inverse_bounds : Expected.inverse_bounds := by
  intro N A c hA hc
  obtain ⟨C,hC,hi⟩ := invBd N A c hA hc
  refine ⟨C,hC,?_⟩
  intro n U m a z ho hz ha h hl
  let S := (U ×ˢ (Set.univ : Set (E n))) ∩ a ⁻¹' {x | x ≠ 0}
  have hs : IsOpen S := ha.continuousOn.isOpen_inter_preimage (ho.prod isOpen_univ) isOpen_ne
  have hsz : z ∈ S := ⟨⟨hz,trivial⟩,norm_pos_iff.mp
    ((mul_pos hc (Real.rpow_pos_of_pos (pos _) _)).trans_le hl)⟩
  have hn : ∀ w ∈ S, a w ≠ 0 := fun _ hw => hw.2
  have sa : ContDiffOn ℝ ∞ a S := ha.mono Set.inter_subset_left
  exact ⟨(sa.inv hn).contDiffAt (hs.mem_nhds hsz),hi hs hsz sa hn h hl⟩

private lemma zeroBd : Bound N 0 m (0 : Sym n) z := by
  have h (ds : List (E n × E n)) : partials ds (0 : Sym n) = 0 := by
    induction ds with
    | nil => rfl
    | cons v ds ih =>
      funext w
      change fderiv ℝ (partials ds (0 : Sym n)) w v = 0
      rw [ih]
      exact congrArg (fun f : (E n × E n) →L[ℝ] ℂ => f v)
        (congrFun (fderiv_fun_const (𝕜 := ℝ) (E := E n × E n) (0 : ℂ)) w)
  intro α β _
  rw [show mixed α β (0 : Sym n) = 0 from h (word α β)]
  simp

private lemma sumBd {q : ℕ} (hs : IsOpen S) (hz : z ∈ S) (f : Fin q → Sym n)
    (h : ∀ i, ContDiffOn ℝ ∞ (f i) S ∧ Bound N A m (f i) z) (s : Finset (Fin q)) :
    ContDiffOn ℝ ∞ (∑ i ∈ s, f i) S ∧ Bound N (s.card * A) m (∑ i ∈ s, f i) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨contDiffOn_const,zeroBd⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm (_ * A) A]
    exact ⟨(h i).1.add ih.1,addBd hs hz (h i).1 ih.1 (h i).2 ih.2⟩

theorem matrix_bounds : Expected.matrix_bounds := by
  intro N q A B hA hB
  obtain ⟨C,hC,h⟩ := prodBd N A B hA hB
  refine ⟨q*C,by positivity,?_⟩
  intro n p r U m l a b z ho hz ha hb i j
  have hs := ho.prod (isOpen_univ (X := E n))
  have hw : z ∈ U ×ˢ (Set.univ : Set (E n)) := ⟨hz,trivial⟩
  let f : Fin q → Sym n := fun k w => a w i k * b w k j
  have hf (k : Fin q) : ContDiffOn ℝ ∞ (f k) (U ×ˢ Set.univ) ∧ Bound N C (m+l) (f k) z :=
    ⟨(ha i k).1.mul (hb k j).1,h hs hw (ha i k).1 (hb k j).1 (ha i k).2 (hb k j).2⟩
  have eq : (fun w => (a w * b w) i j) = ∑ k, f k := by
    funext w
    simp [Matrix.mul_apply, Finset.sum_apply, f]
  change ContDiffOn ℝ ∞ (fun w => (a w * b w) i j) _ ∧ Bound _ _ _ (fun w => (a w * b w) i j) _
  rw [eq]
  simpa only [Finset.card_univ, Fintype.card_fin] using sumBd hs hw f hf Finset.univ

theorem symbol_rules : Expected.symbol_rules := by
  intro n U m a ha
  obtain ⟨ho,sa,ba⟩ := ha
  refine ⟨?_,?_,?_⟩
  · intro α β
    refine ⟨ho,smMix (ho.prod isOpen_univ) sa α β,?_⟩
    intro K hk hc γ δ
    obtain ⟨A,hA,h⟩ := finite_bounds (ba K hk hc) (degree γ + degree δ + degree α + degree β)
    refine ⟨A,hA,?_⟩
    intro x hx ξ
    exact derivative_bounds ho (z := (x,ξ)) (hk hx) sa α β _ (h x hx ξ) γ δ le_rfl
  · intro l b hb
    refine ⟨ho,sa.mul hb.2.1,?_⟩
    intro K hk hc α β
    let N := degree α + degree β
    obtain ⟨A,hA,h⟩ := finite_bounds (ba K hk hc) N
    obtain ⟨B,hB,k⟩ := finite_bounds (hb.2.2 K hk hc) N
    obtain ⟨C,hC,t⟩ := product_bounds N A B hA hB
    refine ⟨C,hC,?_⟩
    intro x hx ξ
    exact t ho (z := (x,ξ)) (hk hx) sa hb.2.1 (h x hx ξ) (k x hx ξ) α β le_rfl
  · intro K hk hc c hpos α β
    let N := degree α + degree β
    obtain ⟨A,hA,h⟩ := finite_bounds (ba K hk hc) N
    obtain ⟨C,hC,t⟩ := inverse_bounds N A c hA hpos
    refine ⟨C,hC,?_⟩
    intro x hx ξ hl
    exact (t ho (z := (x,ξ)) (hk hx) sa (h x hx ξ) hl).2 α β le_rfl

end JointExpansions.AN19.C01_02
