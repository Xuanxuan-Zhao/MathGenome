import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.EulerPaths
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.EulerLimit
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Filter Topology
namespace FourVolumeAnalysis.AN09
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Set (X × X)} {x y a : X} {p q : ℕ → ℝ} {n m : ℕ} {r t b d : ℝ}

theorem exists_fine_partition (ht : 0 ≤ t) (hd : 0 < d) :
    ∃ p n, EulerPartition p n t ∧ eulerMesh p n < d := by
  rcases ht.eq_or_lt with h|h
  · subst t
    exact ⟨fun _ => 0, 0, ⟨⟨rfl, by simp⟩, rfl⟩, hd⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (t/d)
  have hn' := (div_pos h hd).trans hn
  let p := fun i : ℕ => (i:ℝ) * (t/n)
  have gap (i : ℕ) : p (i+1) - p i = t/n := by simp [p, add_mul]
  refine ⟨p,n,⟨⟨by simp [p],fun i _ => (gap i).symm ▸ div_pos h hn'⟩,
    mul_div_cancel₀ _ hn'.ne'⟩, ?_⟩
  have aux (j : ℕ) : eulerMesh p j < d := by
    induction j with
    | zero => exact hd
    | succ i ih =>
      rw [eulerMesh_succ, gap]
      exact max_lt ih ((div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hd).mp hn]))
  exact aux n

namespace EulerLimit
private structure Grid (t : ℝ) where
  p : ℕ → ℝ
  n : ℕ
  part : EulerPartition p n t

private def fine (ht : 0 ≤ t) (k : ℕ) : Grid t :=
  let h := exists_fine_partition ht (show 0 < 1/((k:ℝ)+1) by positivity)
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1⟩

private def mesh (ht : 0 ≤ t) (k : ℕ) := eulerMesh (fine ht k).p (fine ht k).n

private theorem small (ht : 0 ≤ t) : Tendsto (mesh ht) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => eulerMesh_nonneg _ _) (fun k => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact (exists_fine_partition ht (show 0 < 1/((k:ℝ)+1) by positivity)).choose_spec.choose_spec.2.le

private def val (B : Set (X × X)) (x : X) (ht : 0 ≤ t) (k : ℕ) :=
  eulerValue B x (fine ht k).p (fine ht k).n

private theorem compare (hb : MAccretive B) (ha : (x,a) ∈ B)
    (hp : EulerPartition p n r) (hq : EulerPartition q m t) :
    dist (eulerValue B x p n) (eulerValue B x q m) ≤
    ‖a‖ * Real.sqrt ((r-t)^2 + r * eulerMesh p n + t * eulerMesh q m) := by
  rw [dist_eq_norm]
  refine (euler_comparison hb ha hp.1 hq.1 n le_rfl m le_rfl).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
  have h := add_le_add (add_le_add (le_refl ((p n-q m)^2)) (euler_sum_sq hp le_rfl))
    (euler_sum_sq hq le_rfl)
  rw [hp.2,hq.2] at h ⊢
  exact h

private theorem contract (hb : MAccretive B) (ht : 0 ≤ t) (k : ℕ) (x y : X) :
    dist (val B x ht k) (val B y ht k) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact eulerValue_contraction hb (fine ht k).part.1 le_rfl x y

private theorem domainCauchy (hb : MAccretive B) (ha : (x,a) ∈ B) (ht : 0 ≤ t) :
    CauchySeq (val B x ht) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  rw [← prod_atTop_atTop_eq]
  have h₁ := (small ht).comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have h₂ := (small ht).comp (tendsto_snd (f := (atTop : Filter ℕ)))
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun k => compare hb ha (fine ht k.1).part (fine ht k.2).part) ?_
  have h : ‖a‖ * Real.sqrt ((t-t)^2 + t*0 + t*0) = 0 := by simp
  rw [← h]
  exact
    (((tendsto_const_nhds (x := (t-t)^2)).add (h₁.const_mul t)).add
      (h₂.const_mul t)).sqrt.const_mul ‖a‖

omit [NormedSpace ℝ X] in
private theorem approx {u v z w : X} {ε : ℝ} (h : dist u v < ε/3)
    (i : dist v z < ε/3) (j : dist w z < ε/3) : dist u w < ε := by
  linarith [dist_triangle4 u v z w, dist_comm w z]

private theorem cauchy (hb : MAccretive B) (hx : x ∈ closure (graphDomain B)) (ht : 0 ≤ t) :
    CauchySeq (val B x ht) := by
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨z,⟨a,ha⟩,hz⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (domainCauchy hb (a := a) (x := z) ha ht)
    (ε/3) (by positivity)
  exact ⟨N,fun i hi j hj => approx ((contract hb ht i x z).trans_lt hz)
    (hN i hi j hj) ((contract hb ht j x z).trans_lt hz)⟩

variable [CompleteSpace X]

private def S (B : Set (X × X)) (t : ℝ) (x : X) :=
  if ht : 0 ≤ t then limUnder atTop (val B x ht) else x

private theorem conv (hb : MAccretive B) (hx : x ∈ closure (graphDomain B)) (ht : 0 ≤ t) :
    Tendsto (val B x ht) atTop (𝓝 (S B t x)) := by
  rw [S, dite_eq_left ht]
  exact (cauchy hb hx ht).tendsto_limUnder

private theorem maps (hb : MAccretive B) (ht : 0 ≤ t) (hx : x ∈ closure (graphDomain B)) :
    S B t x ∈ closure (graphDomain B) := by
  apply isClosed_closure.mem_of_tendsto (conv hb hx ht)
  refine Eventually.of_forall fun k => ?_
  unfold val
  generalize hg : fine ht k = g
  obtain ⟨p,_|n,hp⟩ := g
  · exact hx
  · apply subset_closure
    obtain ⟨a,ha,_⟩ := (resolvent_iff hb (hp.1.2 n (Nat.lt_succ_self n)) _ _).mp
      (eulerValue_succ (B := B) (x := x) (t := p) n).symm
    exact ⟨a,ha⟩

private theorem nonexp (hb : MAccretive B) (ht : 0 ≤ t) (hx : x ∈ closure (graphDomain B))
    (hy : y ∈ closure (graphDomain B)) : dist (S B t x) (S B t y) ≤ dist x y :=
  le_of_tendsto ((conv hb hx ht).dist (conv hb hy ht))
    (Eventually.of_forall fun k => contract hb ht k x y)

private theorem lip (hb : MAccretive B) (ha : (x,a) ∈ B) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    dist (S B r x) (S B t x) ≤ ‖a‖ * |r-t| := by
  have hx : x ∈ closure (graphDomain B) := subset_closure ⟨a,ha⟩
  have h := le_of_tendsto_of_tendsto ((conv hb hx hr).dist (conv hb hx ht))
    ((((tendsto_const_nhds (x := (r-t)^2)).add ((small hr).const_mul r)).add
      ((small ht).const_mul t)).sqrt.const_mul ‖a‖)
    (Eventually.of_forall fun k => compare hb ha (fine hr k).part (fine ht k).part)
  simpa only [mul_zero,add_zero,Real.sqrt_sq_eq_abs] using h

private theorem cont (hb : MAccretive B) (hx : x ∈ closure (graphDomain B)) :
    ContinuousOn (fun t => S B t x) (Set.Ici 0) := by
  refine Metric.continuousOn_iff.mpr fun t ht ε he => ?_
  obtain ⟨z,⟨a,ha⟩,hz⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  have hz' : z ∈ closure (graphDomain B) := subset_closure ⟨a,ha⟩
  refine ⟨ε/3/(‖a‖+1), by positivity, fun r hr h => approx
    ((nonexp hb hr hx hz').trans_lt hz) ?_ ((nonexp hb ht hx hz').trans_lt hz)⟩
  apply (lip hb (x := z) (a := a) ha hr ht).trans_lt
  rw [Real.dist_eq] at h
  nlinarith [(lt_div_iff₀ (by positivity : 0 < ‖a‖+1)).mp h, abs_nonneg (r-t)]

private theorem stepBound (hb : MAccretive B) (ha : (x,a) ∈ B)
    (hp : EulerPartition p n b) (hr : r ∈ Set.Icc 0 b) :
    dist (eulerStep B x p n r) (S B r x) ≤
      ‖a‖ * Real.sqrt ((eulerMesh p n)^2 + b * eulerMesh p n) := by
  have hx : x ∈ closure (graphDomain B) := subset_closure ⟨a,ha⟩
  let c := (eulerMesh p n)^2 + b * eulerMesh p n
  have h : dist (eulerStep B x p n r) (S B r x) ≤ ‖a‖ * Real.sqrt (c + r * 0) := by
    refine le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := eulerStep B x p n r)).dist (conv hb hx hr.1))
      (((tendsto_const_nhds (x := c)).add ((small hr.1).const_mul r)).sqrt.const_mul ‖a‖)
      (Eventually.of_forall fun k => ?_)
    let g := fine hr.1 k
    have hi := eulerIndex_le p n r
    have hi' := eulerIndex_time hp.1 hr.1
    have gap : (p (eulerIndex p n r) - r)^2 ≤ (eulerMesh p n)^2 := by
      rw [sq_le_sq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hi')]
      exact (eulerIndex_gap hp hr).trans (le_abs_self _)
    have hg := euler_sum_sq g.part le_rfl
    rw [g.part.2] at hg
    change dist _ (val B x hr.1 k) ≤ _
    rw [dist_eq_norm]
    refine (euler_comparison hb ha hp.1 g.part.1 _ hi _ le_rfl).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
    rw [g.part.2]
    exact add_le_add (add_le_add gap ((euler_sum_sq hp hi).trans
      (mul_le_mul_of_nonneg_right (hi'.trans hr.2) (eulerMesh_nonneg p n)))) hg
  simpa only [mul_zero,add_zero] using h

private theorem domainUniform (hb : MAccretive B) (ha : (x,a) ∈ B)
    (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p n, EulerPartition p n b → eulerMesh p n < δ →
      ∀ r ∈ Set.Icc (0:ℝ) b, dist (eulerStep B x p n r) (S B r x) < ε ∧
        dist (eulerLinear B x p n r) (S B r x) < ε := by
  let f := fun d : ℝ => ‖a‖ * d + ‖a‖ * Real.sqrt (d^2 + b*d)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  obtain ⟨δ,hd,H⟩ := Metric.continuousAt_iff.mp hf ε he
  refine ⟨δ,hd,fun p n hp hm r hr => ?_⟩
  have hn := eulerMesh_nonneg p n
  have h := H (x := eulerMesh p n) (by simpa [Real.dist_eq,abs_of_nonneg hn] using hm)
  rw [show f 0 = 0 by simp [f],Real.dist_eq,sub_zero] at h
  have h' := (le_abs_self _).trans_lt h
  have hs := stepBound hb ha hp hr
  have hl : dist (eulerLinear B x p n r) (eulerStep B x p n r) ≤ ‖a‖ * eulerMesh p n := by
    rw [dist_eq_norm]
    exact euler_linear_error hb ha hp r hr
  exact ⟨hs.trans_lt ((le_add_of_nonneg_left (mul_nonneg (norm_nonneg a) hn)).trans_lt h'),
    (dist_triangle _ _ _).trans_lt ((add_le_add hl hs).trans_lt h')⟩

private theorem uniform (hb : MAccretive B) (hx : x ∈ closure (graphDomain B))
    (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p n, EulerPartition p n b → eulerMesh p n < δ →
      ∀ r ∈ Set.Icc (0:ℝ) b, dist (eulerStep B x p n r) (S B r x) < ε ∧
        dist (eulerLinear B x p n r) (S B r x) < ε := by
  obtain ⟨z,⟨a,ha⟩,hz⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  have hz' : z ∈ closure (graphDomain B) := subset_closure ⟨a,ha⟩
  obtain ⟨δ,hd,H⟩ := domainUniform hb (x := z) (a := a) ha b
    (show 0 < ε/3 by positivity)
  refine ⟨δ,hd,fun p n hp hm r hr => ?_⟩
  obtain ⟨hs,hl⟩ := H p n hp hm r hr
  have h := (nonexp hb hr.1 hx hz').trans_lt hz
  rw [dist_eq_norm] at hz
  refine ⟨approx ?_ hs h, approx ?_ hl h⟩ <;> rw [dist_eq_norm]
  · exact (euler_step_contraction hb hp r hr x z).trans_lt hz
  · exact (euler_linear_contraction hb hp r hr x z).trans_lt hz

private theorem endpoint (hb : MAccretive B) (hx : x ∈ closure (graphDomain B))
    (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p n, EulerPartition p n t → eulerMesh p n < δ →
      dist (eulerValue B x p n) (S B t x) < ε := by
  obtain ⟨δ,hd,H⟩ := uniform hb hx t he
  refine ⟨δ,hd,fun p n hp hm => ?_⟩
  rw [← eulerStep_end hp]
  exact (H p n hp hm t ⟨ht,le_rfl⟩).1

omit [CompleteSpace X] in
private theorem join (hp : EulerPartition p n r) (hq : EulerPartition q m t)
    (hd : 0 < d) (h₁ : eulerMesh p n < d) (h₂ : eulerMesh q m < d)
    (B : Set (X × X)) (x : X) :
    ∃ u, EulerPartition u (n+m) (r+t) ∧ eulerMesh u (n+m) < d ∧
      eulerValue B x u (n+m) = eulerValue B (eulerValue B x p n) q m := by
  let u := fun i : ℕ => if i ≤ n then p i else r + q (i-n)
  have left (i : ℕ) (hi : i ≤ n) : u i = p i := ite_eq_left hi
  have right (j : ℕ) : u (n+j) = r + q j := by
    cases j with
    | zero => simp [u,hp.2,hq.1.1]
    | succ j => simp [u]
  have gap (j : ℕ) : u (n+j+1) - u (n+j) = q (j+1) - q j := by
    rw [Nat.add_assoc,right,right,add_sub_add_left_eq_sub]
  have bound (i : ℕ) (hi : i < n+m) : 0 < u (i+1) - u i ∧ u (i+1) - u i < d := by
    by_cases h : i < n
    · rw [left _ h,left _ h.le]
      exact ⟨hp.1.2 i h,(eulerMesh_bound p h).trans_lt h₁⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have hj : j < m := by omega
    rw [gap]
    exact ⟨hq.1.2 j hj,(eulerMesh_bound q hj).trans_lt h₂⟩
  have meshLt (i : ℕ) (hi : i ≤ n+m) : eulerMesh u i < d := by
    induction i with
    | zero => exact hd
    | succ i ih => exact max_lt (ih (Nat.le_of_succ_le hi)) (bound i hi).2
  have first (i : ℕ) (hi : i ≤ n) : eulerValue B x u i = eulerValue B x p i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [eulerValue_succ,eulerValue_succ,left _ hi,left _ (Nat.le_of_succ_le hi),
        ih (Nat.le_of_succ_le hi)]
  have second (j : ℕ) : eulerValue B x u (n+j) = eulerValue B (eulerValue B x p n) q j := by
    induction j with
    | zero => exact first n le_rfl
    | succ j ih =>
      rw [← Nat.add_assoc,eulerValue_succ,gap,ih,eulerValue_succ]
  exact ⟨u,⟨⟨(left 0 (Nat.zero_le _)).trans hp.1.1, fun i hi => (bound i hi).1⟩,
    by rw [right,hq.2]⟩,meshLt _ le_rfl,second m⟩

private theorem law (hb : MAccretive B) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hx : x ∈ closure (graphDomain B)) : S B (r+t) x = S B t (S B r x) := by
  apply dist_le_zero.mp
  apply le_of_forall_pos_lt_add
  intro ε he
  rw [zero_add]
  have hε : 0 < ε/3 := by positivity
  obtain ⟨d,hd,H⟩ := endpoint hb hx (add_nonneg hr ht) hε
  obtain ⟨e,he',E⟩ := endpoint hb hx hr hε
  obtain ⟨f,hf,F⟩ := endpoint hb (maps hb hr hx) ht hε
  obtain ⟨p,n,hp,h₁⟩ := exists_fine_partition hr (lt_min hd he')
  obtain ⟨q,m,hq,h₂⟩ := exists_fine_partition ht (lt_min hd hf)
  obtain ⟨u,hu,hm,hu'⟩ := join hp hq hd (lt_min_iff.mp h₁).1 (lt_min_iff.mp h₂).1 B x
  have h := H u _ hu hm
  rw [hu',dist_comm] at h
  have k := F q _ hq (lt_min_iff.mp h₂).2
  rw [dist_comm] at k
  refine approx h ?_ k
  have l := E p _ hp (lt_min_iff.mp h₁).2
  rw [dist_eq_norm] at l ⊢
  exact (eulerValue_contraction hb hq.1 le_rfl _ _).trans_lt l

private theorem initial (hb : MAccretive B) (hx : x ∈ closure (graphDomain B)) :
    S B 0 x = x := by
  apply dist_le_zero.mp
  apply le_of_forall_pos_lt_add
  intro ε he
  obtain ⟨d,hd,H⟩ := endpoint hb hx (le_refl 0) he
  rw [zero_add,dist_comm]
  exact H (fun _ => 0) 0 ⟨⟨rfl,by simp⟩,rfl⟩ hd

end EulerLimit

open EulerLimit

theorem exists_euler_limit :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Set (X × X)}, MAccretive B →
  ∃ S : ℝ → X → X,
    (∀ x ∈ closure (graphDomain B), S 0 x = x) ∧
    (∀ t ≥ 0, ∀ x ∈ closure (graphDomain B), S t x ∈ closure (graphDomain B)) ∧
    (∀ t ≥ 0, ∀ x ∈ closure (graphDomain B), ∀ y ∈ closure (graphDomain B),
      ‖S t x - S t y‖ ≤ ‖x-y‖) ∧
    (∀ r ≥ 0, ∀ t ≥ 0, ∀ x ∈ closure (graphDomain B), S (r+t) x = S t (S r x)) ∧
    (∀ x ∈ closure (graphDomain B), ContinuousOn (fun t => S t x) (Set.Ici 0)) ∧
    (∀ x a, (x,a) ∈ B → ∀ r ≥ 0, ∀ t ≥ 0, ‖S r x - S t x‖ ≤ ‖a‖ * |r-t|) ∧
    (∀ x ∈ closure (graphDomain B), ∀ b ≥ 0, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (p : ℕ → ℝ) (n : ℕ), EulerPartition p n b →
        eulerMesh p n < δ → ∀ r ∈ Set.Icc (0:ℝ) b,
          ‖eulerStep B x p n r - S r x‖ < ε ∧ ‖eulerLinear B x p n r - S r x‖ < ε) := by
  intro X _ _ _ B hb
  refine ⟨S B, fun _ hx => initial hb hx, fun _ ht _ hx => maps hb ht hx,
    ?_, fun _ hr _ ht _ hx => law hb hr ht hx, fun _ hx => cont hb hx, ?_, ?_⟩
  · intro t ht x hx y hy
    simpa only [dist_eq_norm] using nonexp hb ht hx hy
  · intro x a ha r hr t ht
    simpa only [dist_eq_norm] using lip hb ha hr ht
  · intro x hx b _ ε he
    simpa only [dist_eq_norm] using uniform hb hx b he

end FourVolumeAnalysis.AN09
