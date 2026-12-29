import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GaussianUniqueness
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.HeatMax

noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace FourVolumes.EQ01.GaussianUniqueness
open FourVolumes.EQ01.Spatial.Spec
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

private abbrev e (i : Fin n) := EuclideanSpace.basisFun (Fin n) ℝ i
private def D (i : Fin n) (f : Space n → 𝕜) (x : Space n) := fderiv ℝ f x (e i)
private def Reg (f : Space n → 𝕜) : Prop :=
  Differentiable ℝ f ∧ ∀ i, Differentiable ℝ (D i f)

private theorem first (i : Fin n) (f : Space n → 𝕜) :
    multiPartial f {i} = D i f := by
  change P102.U4.multiPartial f {i} = _
  rw [P102.U4.multiPartial, Multiset.sort_singleton]
  rfl

private theorem lap (f : Space n → 𝕜) (x : Space n) :
    laplacian f x = ∑ i, D i (D i f) x := by
  apply Finset.sum_congr rfl
  intro i _
  have he : Multiset.sort ({i,i} : MultiIndex n) (· ≤ ·) = [i,i] := by
    change Multiset.sort (i ::ₘ ({i} : Multiset (Fin n))) (· ≤ ·) = _
    rw [Multiset.sort_cons, Multiset.sort_singleton]
    simp
  change P102.U4.multiPartial f {i,i} x = _
  rw [P102.U4.multiPartial, he]
  rfl

private theorem Dsub (i : Fin n) {f g : Space n → 𝕜}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    D i (f - g) = D i f - D i g := by
  ext x
  unfold D
  rw [fderiv_sub (hf x) (hg x)]
  rfl

private theorem subReg {f g : Space n → 𝕜} (hf : Reg f) (hg : Reg g) :
    Reg (f - g) ∧ ∀ x, laplacian (f - g) x = laplacian f x - laplacian g x := by
  refine ⟨⟨hf.1.sub hg.1, fun i => ?_⟩, fun x => ?_⟩
  · rw [Dsub i hf.1 hg.1]
    exact (hf.2 i).sub (hg.2 i)
  · rw [lap, lap, lap, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Dsub i hf.1 hg.1, Dsub i (hf.2 i) (hg.2 i)]
    rfl

private theorem Dmap (L : 𝕜 →L[ℝ] ℝ) (i : Fin n) {f : Space n → 𝕜}
    (hf : Differentiable ℝ f) : D i (L ∘ f) = L ∘ D i f := by
  funext x
  unfold D
  rw [(L.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv]
  rfl

private theorem mapReg (L : 𝕜 →L[ℝ] ℝ) {f : Space n → 𝕜} (hf : Reg f) :
    Reg (L ∘ f) ∧ ∀ x, laplacian (L ∘ f) x = L (laplacian f x) := by
  refine ⟨⟨L.differentiable.comp hf.1, fun i => ?_⟩, fun x => ?_⟩
  · rw [Dmap L i hf.1]
    exact L.differentiable.comp (hf.2 i)
  · rw [lap, lap, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Dmap L i hf.1, Dmap L i (hf.2 i)]
    rfl

private def Q (ε b : ℝ) (x : Space n) := ε * exp (b * (n + ‖x‖ ^ 2))

private theorem gaussian (ε b : ℝ) :
    Reg (Q (n := n) ε b) ∧ ∀ x : Space n,
      laplacian (Q ε b) x = Q ε b x * (2*b*n + 4*b^2*‖x‖^2) := by
  have hd (x : Space n) :=
    ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (n : ℝ)).const_mul b).exp.const_mul ε)
  let p (i : Fin n) : Space n →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
  have h1 (i : Fin n) : D i (Q ε b) = Q ε b * (fun x => (2*b) * p i x) := by
    funext x
    unfold D Q
    rw [(hd x).fderiv]
    simp [e, p, innerSL_apply_apply, EuclideanSpace.inner_basisFun_real, -EuclideanSpace.basisFun_apply]
    ring
  have hh (i : Fin n) (x : Space n) := (hd x).mul
    (((p i).hasFDerivAt (x := x)).const_mul (2*b))
  refine ⟨⟨fun x => (hd x).differentiableAt, fun i => ?_⟩, fun x => ?_⟩
  · rw [h1]
    exact fun x => (hh i x).differentiableAt
  have h2 (i : Fin n) : D i (D i (Q ε b)) x =
      Q ε b x * (2*b + 4*b^2*(x i)^2) := by
    rw [h1]
    unfold D Q
    rw [(hh i x).fderiv]
    simp [e, p, innerSL_apply_apply, EuclideanSpace.inner_basisFun_real, -EuclideanSpace.basisFun_apply]
    simp
    ring
  rw [lap]
  simp_rw [h2]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum _ _ (4*b^2),
    ← EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private def speed (a : ℝ) := 2*(a+2) + 4*(a+2)^2

private theorem superSol {a ε t : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (ht : t ∈ Icc 0 (1 / speed a)) (x : Space n) :
    let q := fun s => Q (n := n) ε (a+1+speed a*s)
    DifferentiableAt ℝ (fun s => q s x) t ∧
    laplacian (q t) x ≤ deriv (fun s => q s x) t := by
  let b := a+1+speed a*t
  have hc : 0 < speed a := by unfold speed; positivity
  have hb : 0 ≤ b := by have := ht.1; unfold b; positivity
  have hu : b ≤ a+2 := by
    have := (le_div_iff₀ hc).mp ht.2
    unfold b
    nlinarith
  have h₁ : 2*b ≤ speed a := by unfold speed; nlinarith [sq_nonneg (a+2)]
  have h₂ : 4*b^2 ≤ speed a := by unfold speed; nlinarith [pow_le_pow_left₀ hb hu 2]
  have hd := (((((hasDerivAt_id' t).const_mul (speed a)).const_add (a+1)).mul_const
    ((n : ℝ) + ‖x‖^2)).exp.const_mul ε)
  refine ⟨hd.differentiableAt, ?_⟩
  change laplacian (Q ε b) x ≤ deriv (fun s => ε * exp ((a+1+speed a*s)*(n+‖x‖^2))) t
  rw [hd.deriv, (gaussian ε b).2]
  calc
    _ ≤ Q ε b x * (speed a*n + speed a*‖x‖^2) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold Q; positivity)
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = _ := by unfold Q b; ring

private theorem lateral {M a ε b : ℝ} (ha : 0 ≤ a) (he : 0 < ε) (hb : a+1 ≤ b)
    (x : Space n) (hx : M / ε ≤ ‖x‖^2) :
    M * exp (a * ‖x‖^2) ≤ Q ε b x := by
  have hm : M ≤ ε * exp (‖x‖^2) := by
    rw [mul_comm, ← div_le_iff₀ he]
    exact hx.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_
  unfold Q
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ he.le
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖x‖)
  have h' := mul_nonneg (show 0 ≤ b by linarith) (Nat.cast_nonneg (α := ℝ) n)
  linarith

private theorem strip {T a M r d : ℝ} {u : ℝ → Space n → ℝ}
    (hc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hp : ∀ t ∈ Ioo 0 T, Reg (u t) ∧
      ∀ x, HasDerivAt (fun s => u s x) (laplacian (u t) x) t)
    (ha : 0 ≤ a) (hg : ∀ t ∈ Ioo 0 T, ∀ x, u t x ≤ M * exp (a*‖x‖^2))
    (hr : 0 ≤ r) (hi : ∀ x, u r x ≤ 0)
    (hd : d ∈ Icc 0 (1 / speed a)) (ht : d+r < T) (x : Space n) :
    u (d+r) x ≤ 0 := by
  have bound (ε : ℝ) (he : 0 < ε) :
      u (d+r) x ≤ Q ε (a+1+speed a*d) x := by
    let R := ‖x‖ + 1 + |M / ε|
    let Ω : Domain n := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let q := fun s => Q (n := n) ε (a+1+speed a*s)
    let v := fun s => u (s+r) - q s
    have hx : x ∈ closure (Ω : Set (Space n)) := by
      apply subset_closure
      change x ∈ Metric.ball 0 R
      rw [Metric.mem_ball, dist_zero_right]
      unfold R
      linarith [abs_nonneg (M / ε)]
    have init (y : Space n) : v 0 y ≤ 0 := by
      simp only [v, Pi.sub_apply, zero_add, sub_nonpos]
      exact (hi y).trans (by unfold q Q; positivity)
    apply sub_nonpos.mp
    refine HeatMax.maximumPrinciple Ω d 1 0 v Metric.isBounded_ball one_pos ?_ ?_
      (fun y _ => init y) ?_ d ⟨hd.1,le_rfl⟩ x hx
    · have cc : ContinuousOn (fun p : ℝ × Space n => (p.1+r,p.2))
          (Icc 0 d ×ˢ closure (Ω : Set (Space n))) := by fun_prop
      have cu := hc.comp cc (by
        intro p h
        exact ⟨⟨add_nonneg h.1.1 hr, (add_le_add_left h.1.2 r).trans ht.le⟩, trivial⟩)
      exact cu.sub (show ContinuousOn (Function.uncurry q) _ by
        unfold Function.uncurry q Q; fun_prop)
    · intro s hs y _
      have st : s+r ∈ Ioo 0 T := ⟨by linarith [hs.1],by linarith [hs.2]⟩
      obtain ⟨hu,du⟩ := hp _ st
      obtain ⟨hv,lv⟩ := subReg hu (gaussian ε (a+1+speed a*s)).1
      obtain ⟨dq,lq⟩ := superSol ha he (show s ∈ Icc 0 (1 / speed a) from
        ⟨hs.1.le,hs.2.le.trans hd.2⟩) y
      have dv := ((du y).comp_add_const s r).sub dq.hasDerivAt
      refine ⟨dv.differentiableAt,hv.1 y,fun i => ?_,?_⟩
      · rw [first]; exact hv.2 i y
      · rw [one_mul, show laplacian (v s) y = _ from lv y]
        exact dv.deriv.le.trans (sub_le_sub_left lq _)
    · intro s hs y hy
      rcases hs.1.eq_or_lt with h|h
      · subst s; exact init y
      have st : s+r ∈ Ioo 0 T := ⟨by linarith,by linarith [hs.2]⟩
      have hy' : ‖y‖ = R := by
        simpa [Metric.mem_sphere] using
          (Metric.frontier_ball_subset_sphere (x := (0 : Space n)) (ε := R) hy)
      apply sub_nonpos.mpr
      refine (hg _ st y).trans (lateral ha he (by
        exact le_add_of_nonneg_right (mul_nonneg (by unfold speed; positivity) h.le)) y ?_)
      rw [hy']
      have hR : 1 ≤ R := by unfold R; linarith [norm_nonneg x, abs_nonneg (M / ε)]
      have hM : M / ε ≤ R := by unfold R; linarith [norm_nonneg x, le_abs_self (M / ε)]
      nlinarith
  have lim : Tendsto (fun ε => Q ε (a+1+speed a*d) x) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun ε => Q ε (a+1+speed a*d) x) := by unfold Q; fun_prop
    simpa [Q] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono bound)

private theorem propagate {T a M : ℝ} {u : ℝ → Space n → ℝ}
    (hT : 0 < T)
    (hc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hp : ∀ t ∈ Ioo 0 T, Reg (u t) ∧
      ∀ x, HasDerivAt (fun s => u s x) (laplacian (u t) x) t)
    (ha : 0 ≤ a) (hg : ∀ t ∈ Ioo 0 T, ∀ x, u t x ≤ M * exp (a*‖x‖^2))
    (hi : ∀ x, u 0 x ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ 0 := by
  let δ := 1 / speed a
  have hδ : 0 < δ := by unfold δ speed; positivity
  have step (k : ℕ) : ∀ t ∈ Ico 0 T, t ≤ k*δ → ∀ x, u t x ≤ 0 := by
    induction k with
    | zero =>
      intro t ht h
      simp only [Nat.cast_zero, zero_mul] at h
      exact (le_antisymm h ht.1).symm ▸ hi
    | succ k ih =>
      intro t ht h
      by_cases hle : t ≤ k*δ
      · exact ih t ht hle
      have hkt := lt_of_not_ge hle
      have hk : 0 ≤ (k : ℝ)*δ := by positivity
      have h0 := ih _ ⟨hk,hkt.trans ht.2⟩ le_rfl
      rw [Nat.cast_succ, add_mul, one_mul] at h
      have hd : t-k*δ ∈ Icc 0 δ := ⟨by linarith,by linarith⟩
      intro x
      simpa only [sub_add_cancel] using
        strip hc hp ha hg hk h0 hd (by simpa using ht.2) x
  have before (p : ℝ × Space n) (hp' : p ∈ Ico 0 T ×ˢ univ) :
      Function.uncurry u p ≤ 0 := by
    obtain ⟨k,hk⟩ := exists_nat_gt (p.1 / δ)
    exact step k _ hp'.1 ((div_lt_iff₀ hδ).mp hk).le _
  have cl : closure (Ico 0 T ×ˢ (univ : Set (Space n))) = Icc 0 T ×ˢ univ := by
    rw [closure_prod_eq, closure_Ico hT.ne, closure_univ]
  intro t ht x
  exact le_on_closure (f := Function.uncurry u) (g := fun _ => 0) before
    (cl.symm ▸ hc) continuousOn_const (x := (t,x)) (by rw [cl]; exact ⟨ht,trivial⟩)

private theorem regular {T : ℝ} {u : ℝ → Space n → 𝕜}
    (hu : Spec.solution T u) (t : ℝ) (ht : t ∈ Ioo 0 T) : Reg (u t) := by
  refine ⟨fun x => (hu.2.1 t ht x).2.1, fun i x => ?_⟩
  rw [← first]
  exact (hu.2.1 t ht x).2.2 i

private theorem comparison {T : ℝ} (hT : 0 < T) {u v : ℝ → Space n → 𝕜}
    (hu : Spec.solution T u) (hv : Spec.solution T v)
    (hi : ∀ x, u 0 x = v 0 x) (L : 𝕜 →L[ℝ] ℝ) :
    ∀ t ∈ Icc 0 T, ∀ x, L (u t x) ≤ L (v t x) := by
  obtain ⟨M,a,hM,ha,gu⟩ := hu.2.2
  obtain ⟨N,b,hN,hb,gv⟩ := hv.2.2
  let w := fun t => L ∘ (u t - v t)
  have hw : ∀ t ∈ Icc 0 T, ∀ x, w t x ≤ 0 := by
    refine propagate (a := a+b) (M := ‖L‖*(M+N)) hT ?_ ?_ (add_nonneg ha hb) ?_ ?_
    · exact L.continuous.comp_continuousOn (hu.1.sub hv.1)
    · intro t ht
      obtain ⟨hs,ls⟩ := subReg (regular hu t ht) (regular hv t ht)
      obtain ⟨hm,lm⟩ := mapReg L hs
      refine ⟨hm,fun x => ?_⟩
      unfold w
      rw [lm x, ls x]
      exact L.hasFDerivAt.comp_hasDerivAt t
        (((hu.2.1 t ht x).1).sub (hv.2.1 t ht x).1)
    · intro t ht x
      change L (u t x - v t x) ≤ _
      refine (le_abs_self _).trans ((L.le_opNorm _).trans ?_)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [add_mul M N]
      refine (norm_sub_le _ _).trans (add_le_add ((gu t ht x).trans ?_) ((gv t ht x).trans ?_))
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (sq_nonneg _))) hM
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (sq_nonneg _))) hN
    · intro x
      simp [w,hi]
  intro t ht x
  exact sub_nonpos.mp (by rw [← map_sub]; exact hw t ht x)

theorem uniqueness : Spec.uniqueness := by
  intro n _ 𝕜 _ T hT u v hu hv hi t ht x
  have eq (L : 𝕜 →L[ℝ] ℝ) : L (u t x) = L (v t x) :=
    le_antisymm (comparison hT hu hv hi L t ht x)
      (comparison hT hv hu (fun y => (hi y).symm) L t ht x)
  exact RCLike.ext (eq RCLike.reCLM) (eq RCLike.imCLM)

end FourVolumes.EQ01.GaussianUniqueness
