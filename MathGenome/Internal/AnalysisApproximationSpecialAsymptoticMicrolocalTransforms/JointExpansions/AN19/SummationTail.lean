import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.FDeriv.Mul
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SummationTail
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

noncomputable section
open Filter Topology List
open scoped ContDiff
namespace JointExpansions.AN19.SummationTail
variable {n : ℕ} {U K : Set (E n)} {m : ℝ} {a : Sym n} {χ : E n → ℂ}
local notation "V" => E n × E n
private lemma coord_sub {l : List (E n)} {α : MI n} (h : l <+ coords α) :
    ∃ γ : MI n, l = coords γ := by
  let F (b : MI n) (i : Fin n) := replicate (b i) (EuclideanSpace.single i (1 : ℝ))
  suffices ∀ s : List (Fin n), s.Nodup → ∀ t, t <+ s.flatMap (F α) →
      ∃ b, t = s.flatMap (F b) from this _ (nodup_finRange n) l h
  intro s
  induction s with
  | nil => simp
  | cons i s ih =>
    intro hs t ht
    obtain ⟨hi,hs⟩ := nodup_cons.mp hs
    rw [flatMap_cons] at ht
    obtain ⟨u,v,rfl,hu,hv⟩ := sublist_append_iff.mp ht
    obtain ⟨k,_,rfl⟩ := sublist_replicate_iff.mp hu
    obtain ⟨b,rfl⟩ := ih hs v hv
    refine ⟨Function.update b i k, ?_⟩
    rw [flatMap_cons]
    congr 1
    · simp [F]
    · apply flatMap_congr
      intro j hj
      simp [F, Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

private lemma coord_len (α : MI n) : (coords α).length = ∑ i, α i := by
  simpa [coords, length_flatMap] using (sum_toFinset α (nodup_finRange n)).symm

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
private lemma ps {s : Set W} (ho : IsOpen s) {f : W → ℂ}
    (hf : ContDiffOn ℝ ∞ f s) (d : List W) : ContDiffOn ℝ ∞ (partials d f) s := by
  induction d with
  | nil => exact hf
  | cons v d ih =>
    exact (ih.fderiv_of_isOpen (m := ∞) ho (by simp)).clm_apply (contDiffOn_const (c := v))

private lemma peq {f g : W → ℂ} {z : W} (h : f =ᶠ[𝓝 z] g) (d : List W) :
    partials d f =ᶠ[𝓝 z] partials d g := by
  induction d with
  | nil => exact h
  | cons v d ih =>
    exact (ih.fderiv (𝕜 := ℝ)).mono fun y hy =>
      congrArg (fun L : W →L[ℝ] ℂ => L v) hy

private lemma padd {s : Set W} (ho : IsOpen s) {f g : W → ℂ}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (d : List W) :
    Set.EqOn (partials d (f + g)) (partials d f + partials d g) s := by
  induction d with
  | nil => exact Set.eqOn_refl _ _
  | cons v d ih =>
    intro z hz
    have h := ho.mem_nhds hz
    change fderiv ℝ (partials d (f + g)) z v = _
    rw [(ih.eventuallyEq_of_mem h).fderiv_eq,
      fderiv_add (((ps ho hf d).contDiffAt h).differentiableAt (by simp))
        (((ps ho hg d).contDiffAt h).differentiableAt (by simp))]
    rfl

private lemma prod_bound {s : Set W} (ho : IsOpen s) {z : W} (hz : z ∈ s)
    {f g : W → ℂ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (d : List W) (B : ℝ)
    (hb : ∀ u v : List W, u <+ d → v <+ d → u.length + v.length = d.length →
      ‖partials u f z * partials v g z‖ ≤ B) :
    ‖partials d (f * g) z‖ ≤ 2 ^ d.length * B := by
  induction d using reverseRecOn generalizing f g with
  | nil => simpa [partials] using hb [] [] (by simp) (by simp) rfl
  | append_singleton d w ih =>
    let D (a : W → ℂ) := partials [w] a
    have eq : D (f * g) =ᶠ[𝓝 z] D f * g + f * D g := by
      filter_upwards [ho.mem_nhds hz] with y hy
      change fderiv ℝ (f * g) y w = _
      rw [fderiv_mul ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
        ((hg.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))]
      simp [D, partials, mul_comm, add_comm]
    have l := ps ho hf [w]
    have r := ps ho hg [w]
    have ap (t : List W) (a : W → ℂ) : partials (t ++ [w]) a = partials t (D a) := by
      simp [D, partials]
    rw [ap, (peq eq d).eq_of_nhds, padd (f := D f * g) (g := f * D g) ho (l.mul hg) (hf.mul r) d hz,
      Pi.add_apply, length_append, length_singleton, pow_succ, mul_assoc, two_mul, mul_add]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply ih (f := D f) l hg
      intro u v hu hv he
      rw [← ap]
      exact hb _ _ (hu.append_right _) (sublist_append_of_sublist_left hv) (by simp; omega)
    · apply ih (g := D g) hf r
      intro u v hu hv he
      rw [← ap]
      exact hb _ _ (sublist_append_of_sublist_left hu) (hv.append_right _) (by simp; omega)


private def cut (χ : E n → ℂ) (R : ℝ) : Sym n := fun z => χ (R⁻¹ • z.2)

private lemma pc (d : List W) (c : ℂ) (z : W) :
    partials d (fun _ => c) z = if d = [] then c else 0 := by
  induction d generalizing z with
  | nil => simp [partials]
  | cons v d ih =>
    change fderiv ℝ (partials d (fun _ => c)) z v = _
    rw [funext ih]
    simp

private lemma scaled (h : ContDiff ℝ ∞ χ) (d : List (V)) (R : ℝ) :
    partials d (cut χ R) = fun z =>
      (R⁻¹ ^ d.length) • partials (d.map Prod.snd) χ (R⁻¹ • z.2) := by
  induction d with
  | nil => simp [partials]; rfl
  | cons w d ih =>
    let g := partials (d.map Prod.snd) χ
    have hg : ContDiff ℝ ∞ g := contDiffOn_univ.mp (ps isOpen_univ h.contDiffOn _)
    let f : E n → ℂ := fun y => g (R⁻¹ • y)
    have hf : Differentiable ℝ f :=
      (hg.differentiable (by simp)).comp (f := fun y : E n => R⁻¹ • y) (by fun_prop)
    funext z
    change fderiv ℝ (partials d (cut χ R)) z w = _
    rw [ih]
    change fderiv ℝ (fun y : V => (R⁻¹ ^ d.length) • (f ∘ Prod.snd) y) z w =
      (R⁻¹ ^ (d.length + 1)) • fderiv ℝ g (R⁻¹ • z.2) w.2
    rw [fderiv_fun_const_smul ((hf _).comp z differentiableAt_snd),
      fderiv_comp z (hf _) differentiableAt_snd, fderiv_snd, pow_succ, mul_smul]
    unfold f
    rw [fderiv_comp_smul]
    rfl

private lemma rone (ξ : E n) : 1 ≤ rho ξ :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

private lemma rpos (ξ : E n) : 0 < rho ξ := zero_lt_one.trans_le (rone ξ)

private lemma cb (h : ContDiff ℝ ∞ χ) (ho : ∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 1)
    (d : List (V)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : V,
      ‖partials d (cut χ R) z‖ * rho z.2 ^ d.length ≤ C := by
  have hg : ContDiff ℝ ∞ (partials (d.map Prod.snd) χ) :=
    contDiffOn_univ.mp (ps isOpen_univ h.contDiffOn _)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E n) 2).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine ⟨max 1 (C * 3 ^ d.length), le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro R hr z
  have rp : 0 < R := by linarith
  by_cases ht : 2 < ‖R⁻¹ • z.2‖
  · have eq : cut χ R =ᶠ[𝓝 z] fun _ => 1 := by
      have co : Continuous (fun y : V => ‖R⁻¹ • y.2‖) := by fun_prop
      filter_upwards [co.continuousAt.eventually (lt_mem_nhds ht)] with y hy
      exact ho _ (le_of_lt hy)
    rw [(peq eq d).eq_of_nhds, pc]
    cases d <;> simp
  · have bd := hC (R⁻¹ • z.2) (by simpa [Metric.mem_closedBall] using le_of_not_gt ht)
    have t : ‖z.2‖ ≤ 2 * R := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div] at ht
      exact (div_le_iff₀ rp).mp (le_of_not_gt ht)
    have b : R⁻¹ * rho z.2 ≤ 3 := by
      rw [inv_mul_eq_div, div_le_iff₀ rp]
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [norm_nonneg z.2]
    rw [scaled h, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm _ ‖_‖,
      mul_assoc, ← mul_pow]
    exact le_max_of_le_right (mul_le_mul bd (pow_le_pow_left₀
      (mul_nonneg (by positivity) (rpos _).le) b _) (by have := rpos z.2; positivity)
        ((norm_nonneg _).trans bd))


private def word (α β : MI n) : List (V) :=
  (coords α).map (fun v => (v, 0)) ++ (coords β).map (fun v => (0, v))

private lemma subword {α β : MI n} {u v : List (V)} (hv : v <+ word α β)
    (he : u.length + v.length = (word α β).length) :
    ∃ γ δ, v = word γ δ ∧ (∑ i, β i) ≤ u.length + ∑ i, δ i := by
  obtain ⟨p,q,rfl,hp,hq⟩ := sublist_append_iff.mp hv
  obtain ⟨l,hl,rfl⟩ := sublist_map_iff.mp hp
  obtain ⟨t,ht,rfl⟩ := sublist_map_iff.mp hq
  obtain ⟨γ,rfl⟩ := coord_sub hl
  obtain ⟨δ,rfl⟩ := coord_sub ht
  refine ⟨γ,δ,rfl,?_⟩
  have ha := hl.length_le
  simp only [word, length_append, length_map, coord_len] at he ha
  omega

private lemma pair_small (h : ContDiff ℝ ∞ χ) (ho : ∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 1)
    (ha : symbolBounds K m a) (α β : MI n) (u v : List (V)) (hv : v <+ word α β)
    (he : u.length + v.length = (word α β).length) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ x ∈ K, ∀ ξ, R ≤ ‖ξ‖ →
      ‖partials u (cut χ R) (x,ξ) * partials v a (x,ξ)‖ ≤
        ε * rho ξ ^ (m + 1 - (∑ i, β i : ℕ)) := by
  obtain ⟨γ,δ,rfl,hδ⟩ := subword hv he
  obtain ⟨A,hA,ba⟩ := ha γ δ
  obtain ⟨C,hC,bc⟩ := cb h ho u
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (C*A/ε)] with R hr ht
  intro x hx ξ hξ
  have hp := rpos ξ
  have le : C*A ≤ ε * rho ξ := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp (ht.trans (hξ.trans (Real.le_sqrt_of_sq_le (by linarith))))
  rw [norm_mul]
  apply le_of_mul_le_mul_right _ (pow_pos hp u.length)
  rw [mul_right_comm]
  calc
    _ ≤ C * (A * rho ξ ^ (m - (∑ i, δ i : ℕ))) :=
      mul_le_mul (bc R hr (x,ξ)) (ba x hx ξ) (norm_nonneg _) hC
    _ = C * A * rho ξ ^ (m - (∑ i, δ i : ℕ)) := by ring
    _ ≤ ε * rho ξ * rho ξ ^ (m - (∑ i, δ i : ℕ)) :=
      mul_le_mul_of_nonneg_right le (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc ε (rho ξ ^ _), mul_comm (rho ξ) (_ ^ _),
        ← Real.rpow_add_one hp.ne', ← Real.rpow_natCast (rho ξ) u.length,
        ← Real.rpow_add hp]
      apply mul_le_mul_of_nonneg_left _ hε.le
      apply Real.rpow_le_rpow_of_exponent_le (rone ξ)
      have hd : (↑(∑ i, β i : ℕ) : ℝ) ≤ u.length + (∑ i, δ i : ℕ) := by exact_mod_cast hδ
      linarith

private lemma cut_zero (hz : ∀ ξ, ‖ξ‖ ≤ 1 → χ ξ = 0) {R : ℝ} (hr : 0 < R)
    {ξ : E n} (ht : ‖ξ‖ ≤ R) : χ (R⁻¹ • ξ) = 0 := by
  apply hz
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_le_iff₀ hr, one_mul]
  exact ht

private lemma cut_smooth (h : ContDiff ℝ ∞ χ) (R : ℝ) :
    ContDiff ℝ ∞ (cut χ R) := by
  unfold cut
  fun_prop

private lemma small (h : ContDiff ℝ ∞ χ) (hz : ∀ ξ, ‖ξ‖ ≤ 1 → χ ξ = 0)
    (ho : ∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 1) (ha : IsSymbol U m a) (hk : K ⊆ U)
    (hc : IsCompact K) (α β : MI n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ x ∈ K, ∀ ξ, ‖mixed α β (cutTerm χ R a) (x,ξ)‖ ≤
        ε * rho ξ ^ (m + 1 - (∑ i, β i : ℕ)) := by
  let d := word α β
  let b := ε / 2 ^ d.length
  have fin : {u | u <+ d}.Finite := by simpa only [mem_sublists] using d.sublists.finite_toSet
  have ev : ∀ᶠ R : ℝ in atTop, ∀ u ∈ {u | u <+ d}, ∀ v ∈ {v | v <+ d},
      u.length + v.length = d.length → ∀ x ∈ K, ∀ ξ, R ≤ ‖ξ‖ →
      ‖partials u (cut χ R) (x,ξ) * partials v a (x,ξ)‖ ≤
        b * rho ξ ^ (m + 1 - (∑ i, β i : ℕ)) := by
    apply (eventually_all_finite fin).mpr
    intro u hu
    apply (eventually_all_finite fin).mpr
    intro v hv
    by_cases he : u.length + v.length = d.length
    · exact (pair_small h ho (ha.2.2 K hk hc) α β u v hv he (ε := b)
        (by unfold b; positivity)).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ he' => (he he').elim
  filter_upwards [ev,eventually_gt_atTop (0:ℝ)] with R hh hr
  intro x hx ξ
  by_cases ht : ‖ξ‖ < R
  · have eq : cutTerm χ R a =ᶠ[𝓝 (x,ξ)] fun _ => 0 := by
      filter_upwards [(continuousAt_snd (p := (x,ξ))).norm.eventually (gt_mem_nhds ht)] with z h'
      simp [cutTerm, cut_zero hz hr (le_of_lt h')]
    change ‖partials d _ _‖ ≤ _
    rw [(peq eq d).eq_of_nhds, pc]; simp only [ite_self, norm_zero]
    have := rpos ξ
    positivity
  · have bd := prod_bound (ha.1.prod isOpen_univ) (z := (x,ξ)) (Set.mk_mem_prod (hk hx) (Set.mem_univ ξ))
      (cut_smooth h R).contDiffOn ha.2.1 d (b * rho ξ ^ (m + 1 - (∑ i, β i : ℕ)))
      (fun u v hu hv he => hh u hu v hv he x hx ξ (le_of_not_gt ht))
    rw [← mul_assoc, show (2:ℝ) ^ d.length * b = ε by unfold b; field_simp] at bd
    exact bd

private lemma finite_mi (n j : ℕ) : {α : MI n | (∑ i, α i) ≤ j}.Finite := by
  apply (Set.finite_range (fun b : Fin n → Fin (j+1) => fun i => (b i).val)).subset
  intro α h
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le ?_⟩, rfl⟩
  exact (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h

private lemma chooseR (h : ContDiff ℝ ∞ χ) (hz : ∀ ξ, ‖ξ‖ ≤ 1 → χ ξ = 0)
    (ho : ∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 1) (j : ℕ) (ha : 0 < j → IsSymbol U m a)
    (hk : K ⊆ U) (hc : IsCompact K) :
    ∃ R : ℝ, 2 ^ j ≤ R ∧ (0 < j → ∀ α β : MI n, (∑ i, α i) + (∑ i, β i) ≤ j →
        ∀ x ∈ K, ∀ ξ, ‖mixed α β (cutTerm χ R a) (x,ξ)‖ ≤
          (2 ^ j : ℝ)⁻¹ * rho ξ ^ (m + 1 - (∑ i, β i : ℕ))) := by
  by_cases hj : 0 < j
  · have ev : ∀ᶠ R : ℝ in atTop, ∀ α ∈ {α : MI n | (∑ i, α i) ≤ j},
        ∀ β ∈ {β : MI n | (∑ i, β i) ≤ j}, ∀ x ∈ K, ∀ ξ,
        ‖mixed α β (cutTerm χ R a) (x,ξ)‖ ≤
          (2 ^ j : ℝ)⁻¹ * rho ξ ^ (m + 1 - (∑ i, β i : ℕ)) :=
      (eventually_all_finite (finite_mi n j)).mpr fun α _ =>
        (eventually_all_finite (finite_mi n j)).mpr fun β _ =>
          small h hz ho (ha hj) hk hc α β (by positivity)
    obtain ⟨R,hr,bd⟩ := ((eventually_ge_atTop ((2:ℝ)^j)).and ev).exists
    exact ⟨R,hr,fun _ α β he => bd α ((Nat.le_add_right _ _).trans he) β
      ((Nat.le_add_left _ _).trans he)⟩
  · exact ⟨_,le_rfl,fun hj' => (hj hj').elim⟩

open private transfer from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01

private lemma cut_symbol (h : ContDiff ℝ ∞ χ) (ho : ∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 1)
    (ha : IsSymbol U m a) {R : ℝ} (hr : 0 < R) : IsSymbol U m (cutTerm χ R a) := by
  refine transfer ha.1 ((cut_smooth h R).contDiffOn.mul ha.2.1) ha.2.2 (2*R) ?_
  intro z ht
  have he : 2 ≤ ‖R⁻¹ • z.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hr]
    exact ht.le
  change cut χ R z * a z = a z
  simp [cut, ho _ he]

private lemma psum {s : Set W} (ho : IsOpen s) {z : W} (hz : z ∈ s)
    {f : ℕ → W → ℂ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s) (d : List W)
    (t : Finset ℕ) :
    partials d (fun y => ∑ i ∈ t, f i y) z = ∑ i ∈ t, partials d (f i) z := by
  induction t using Finset.induction_on with
  | empty => simp [pc]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    exact padd (f := f i) (g := fun y => ∑ j ∈ t, f j y) ho (hf i)
      (ContDiffOn.sum fun j _ => hf j) d hz


private lemma neighborhood (hz : ∀ ξ, ‖ξ‖ ≤ 1 → χ ξ = 0)
    {R : ℕ → ℝ} (hr : ∀ j, 2 ^ j ≤ R j) (ξ : E n) :
    ∃ t ∈ 𝓝 ξ, ∃ J : ℕ, ∀ j ≥ J, ∀ η ∈ t, χ ((R j)⁻¹ • η) = 0 := by
  have lim := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (lim.eventually (eventually_ge_atTop (‖ξ‖+1)))
  refine ⟨{η | ‖η‖ < ‖ξ‖ + 1}, continuous_norm.continuousAt
    (gt_mem_nhds (by linarith : ‖ξ‖ < ‖ξ‖ + 1)), J, ?_⟩
  intro j hj η hη
  exact cut_zero hz (lt_of_lt_of_le (by positivity) (hr j))
    ((le_of_lt hη).trans ((hJ j hj).trans (hr j)))

private lemma tail_bound {f : ℕ → Sym n} (hu : IsOpen U)
    (sm : ∀ j, ContDiffOn ℝ ∞ (f j) (U ×ˢ Set.univ))
    (loc : ∀ z : V, ∃ t : Finset ℕ,
      (fun y => ∑' j, f j y) =ᶠ[𝓝 z] (fun y => ∑ j ∈ t, f j y))
    (bd : ∀ K ⊆ U, IsCompact K → ∀ α β : MI n, ∃ c : ℕ → ℝ,
      Summable c ∧ (∀ j, 0 ≤ c j) ∧ ∀ j, ∀ x ∈ K, ∀ ξ,
        ‖mixed α β (f j) (x,ξ)‖ ≤ c j * rho ξ ^ (m - (∑ i, β i : ℕ))) :
    IsSymbol U m (fun y => ∑' j, f j y) := by
  have op := hu.prod (isOpen_univ (X := E n))
  refine ⟨hu, ?_, ?_⟩
  · intro z hz
    obtain ⟨t,ht⟩ := loc z
    have h : ContDiffOn ℝ ∞ (fun y => ∑ j ∈ t, f j y) (U ×ˢ Set.univ) :=
      ContDiffOn.sum fun j _ => sm j
    exact ((h.contDiffAt (op.mem_nhds hz)).congr_of_eventuallyEq ht).contDiffWithinAt
  intro K hk hc α β
  obtain ⟨c,hs,hc',hb⟩ := bd K hk hc α β
  refine ⟨∑' j, c j, tsum_nonneg hc', ?_⟩
  intro x hx ξ
  obtain ⟨t,ht⟩ := loc (x,ξ)
  unfold mixed
  rw [(peq ht _).eq_of_nhds, psum op (Set.mk_mem_prod (hk hx) (Set.mem_univ ξ)) sm]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun j _ => hb j x hx ξ)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum t (fun j _ => hc' j))
    (Real.rpow_nonneg (rpos ξ).le _)


private lemma raise {b : ℝ} (h : m ≤ b) {C : ℝ} (hc : 0 ≤ C) (β : MI n) (ξ : E n) :
    C * rho ξ ^ (m - (∑ i, β i : ℕ)) ≤ C * rho ξ ^ (b - (∑ i, β i : ℕ)) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (rone ξ)
    (sub_le_sub_right h _)) hc

theorem summationTail : Expected.summationTail := by
  intro n U m a K χ ha hk hc hex h hz ho
  choose R hr hs using fun j => chooseR h hz ho j (ha j) (hk j) (hc j)
  have rp (j : ℕ) : 0 < R j := lt_of_lt_of_le (by positivity) (hr j)
  refine ⟨R,hr,hs,?_,?_⟩
  · intro ξ
    obtain ⟨t,ht,J,hJ⟩ := neighborhood hz hr ξ
    refine ⟨t,ht,(Set.finite_Iio J).subset ?_⟩
    rintro j ⟨η,hη,hm⟩
    exact lt_of_not_ge fun hj => hη (hJ j hj η hm)
  intro N
  let f : ℕ → Sym n := fun j z => if N < j then cutTerm χ (R j) (a j) z else 0
  have hu := (ha 1 (by decide)).1
  have sym (j : ℕ) (hj : N < j) : IsSymbol U (m - j) (cutTerm χ (R j) (a j)) :=
    cut_symbol h ho (ha j (by omega)) (rp j)
  apply tail_bound (f := f) hu
  · intro j
    by_cases hj : N < j
    · simpa only [f, ite_eq_left hj] using (sym j hj).2.1
    · simp only [f, ite_eq_right hj]
      exact contDiffOn_const
  · intro z
    obtain ⟨t,ht,J,hJ⟩ := neighborhood hz hr z.2
    refine ⟨Finset.range J, ?_⟩
    filter_upwards [(continuousAt_snd (p := z)) ht] with y hy
    apply tsum_eq_sum
    intro j hj
    simp [f,cutTerm,hJ j (le_of_not_gt (mt Finset.mem_range.mpr hj)) y.2 hy]
  intro L hl hL α β
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hex L hl hL)
  let T := J + N + 1 + (∑ i, α i) + (∑ i, β i)
  have fin (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ L, ∀ ξ,
      ‖mixed α β (f j) (x,ξ)‖ ≤ C * rho ξ ^ (m - N - (∑ i, β i : ℕ)) := by
    by_cases hj : N < j
    · obtain ⟨C,hC,hb⟩ := (sym j hj).2.2 L hl hL α β
      refine ⟨C,hC,?_⟩
      intro x hx ξ
      simp only [f, ite_eq_left hj]
      exact (hb x hx ξ).trans (raise (sub_le_sub_left (Nat.cast_le.mpr hj.le) m) hC β ξ)
    · refine ⟨0,le_rfl,?_⟩
      intro x hx ξ
      simp [f,hj,mixed,pc]
  choose c cp cb' using fin
  let b : ℕ → ℝ := fun j => if T ≤ j then (2^j : ℝ)⁻¹ else c j
  have bp (j : ℕ) : 0 ≤ b j := by
    unfold b
    split
    · positivity
    · exact cp j
  refine ⟨b, ?_, bp, ?_⟩
  · apply (summable_congr_atTop (g₁ := fun j : ℕ => ((1:ℝ)/2)^j) ?_).mpr summable_geometric_two
    filter_upwards [eventually_ge_atTop T] with j hj
    simp [b,hj,one_div]
  intro j x hx ξ
  by_cases hj : T ≤ j
  · have ht := hj
    dsimp [T] at ht
    have hn : N < j := by omega
    have le : (N:ℝ) + 1 ≤ j := by exact_mod_cast hn
    simp only [b, ite_eq_left hj, f, ite_eq_left hn]
    exact (hs j (by omega) α β (by omega) x (hJ j (by omega) hx) ξ).trans
      (raise (by linarith) (by positivity) β ξ)
  · simpa only [b, ite_eq_right hj] using cb' j x hx ξ

end JointExpansions.AN19.SummationTail


