import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ParamCircle
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RootCount
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.NewtonCluster
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Data.Multiset.Fintype
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.LogarithmicDerivative
open Polynomial Complex Real Metric Filter Topology
noncomputable section
namespace FourVolumes.AN05.NewtonCluster

private def powers (m : Multiset ℂ) (k : ℕ) := (m.map (fun z => z ^ k)).sum
private def poly (m : Multiset ℂ) := (m.map (fun z => X - C z)).prod

private lemma newton (m : Multiset ℂ) (k : ℕ) :
    (k : ℂ) * m.esymm k = (-1 : ℂ) ^ (k+1) *
      ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
        (-1 : ℂ) ^ a.1 * m.esymm a.1 * powers m a.2 := by
  let v : m → ℂ := fun i => i.1
  have hv : Finset.univ.val.map v = m := Multiset.map_univ_coe m
  have hp (j : ℕ) : MvPolynomial.aeval v (MvPolynomial.psum m ℂ j) = powers m j := by
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    unfold powers
    conv_rhs => rw [← hv, Multiset.map_map]
    rfl
  have h := congrArg (MvPolynomial.aeval v) (MvPolynomial.mul_esymm_eq_sum m ℂ k)
  simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, hv, hp] using h

variable {n : ℕ} {V : Set (Cn n)}

private lemma symmetric (m : Cn n → Multiset ℂ)
    (h : ∀ k, DifferentiableOn ℂ (fun x => powers (m x) k) V) (k : ℕ) :
    DifferentiableOn ℂ (fun x => (m x).esymm k) V := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · simp [hk, Multiset.esymm_zero, differentiableOn_const]
    have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have eq (x : Cn n) := (eq_div_iff hn).mpr ((mul_comm _ _).trans (newton (m x) k))
    simp_rw [eq]
    simp_rw [div_eq_mul_inv]
    apply DifferentiableOn.mul_const
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.fun_sum
    intro a ha
    exact ((ih _ (Finset.mem_filter.mp ha).2).const_mul _).mul (h _)

private lemma polyCoeff (m : Cn n → Multiset ℂ) {d : ℕ}
    (hd : ∀ x ∈ V, (m x).card = d)
    (h : ∀ k, DifferentiableOn ℂ (fun x => powers (m x) k) V) (j : ℕ) :
    DifferentiableOn ℂ (fun x => (poly (m x)).coeff j) V := by
  by_cases hj : j ≤ d
  · apply ((symmetric m h (d-j)).const_mul ((-1 : ℂ)^(d-j))).congr
    intro x hx
    rw [poly, Multiset.prod_X_sub_C_coeff _ (hj.trans_eq (hd x hx).symm), hd x hx]
  · apply (differentiableOn_const (c := (0 : ℂ))).congr
    intro x hx
    exact coeff_eq_zero_of_natDegree_lt (by
      rw [poly, natDegree_multiset_prod_X_sub_C_eq_card, hd x hx]
      exact lt_of_not_ge hj)

private lemma fill {g h : ℂ → ℂ} {a : ℂ} (hh : AnalyticAt ℂ h a)
    (he : g =ᶠ[𝓝[≠] a] h) :
    AnalyticAt ℂ (fun z => limUnder (𝓝[≠] z) g) a := by
  apply hh.congr
  filter_upwards [hh.eventually_analyticAt,
    (eventually_nhdsWithin_iff.mp he).eventually_nhds] with z hz hez
  apply Eq.symm
  apply Tendsto.limUnder_eq
  apply (hz.continuousAt.continuousWithinAt (s := {z}ᶜ)).congr'
  by_cases e : z = a
  · subst z
    exact he.symm
  filter_upwards [hez.filter_mono nhdsWithin_le_nhds,
    (eventually_ne_nhds e).filter_mono nhdsWithin_le_nhds] with y hy hya
  exact (hy hya).symm

private lemma weighted {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hn : ∀ w ∈ sphere c r, f w ≠ 0)
    (ho : ∀ w ∈ ball c r, analyticOrderAt f w ≠ ⊤)
    (s : Finset ℂ) (hs : ∀ w, w ∈ s ↔ w ∈ ball c r ∧ f w = 0) (k : ℕ) :
    (∑ a ∈ s, (analyticOrderNatAt f a : ℂ) * a ^ k) =
    (2 * π * I : ℂ)⁻¹ * (∮ z in C(c,r), z ^ k * (deriv f z / f z)) := by
  let m := analyticOrderNatAt f
  let A (a z : ℂ) := (z-a)⁻¹ * ((m a : ℂ) * z ^ k)
  let B (z : ℂ) := z ^ k * (deriv f z / f z)
  let G (z : ℂ) := B z - ∑ a ∈ s, A a z
  let H (z : ℂ) := limUnder (𝓝[≠] z) G
  have ha (a z : ℂ) (h : z ≠ a) : AnalyticAt ℂ (A a) z := by
    unfold A
    exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h)).mul
      (analyticAt_const.mul (analyticAt_id.pow _))
  have reg (z) (hz : z ∈ closedBall c r) (h : f z ≠ 0) : AnalyticAt ℂ G z :=
    ((analyticAt_id.pow k).mul ((hf z hz).deriv.div (hf z hz) h)).sub
      (s.analyticAt_fun_sum fun a h' => ha a z (by rintro rfl; exact h ((hs _).mp h').2))
  have hh : AnalyticOnNhd ℂ H (closedBall c r) := by
    intro z hz
    by_cases h : f z ≠ 0
    · exact fill (reg z hz h) EventuallyEq.rfl
    push Not at h
    have hi : z ∈ ball c r := lt_of_le_of_ne (mem_closedBall.mp hz) (fun e => hn z e h)
    have hz' := (hs z).mpr ⟨hi,h⟩
    have hm : meromorphicOrderAt f z = ((m z : ℤ) : WithTop ℤ) := by
      rw [(hf z hz).meromorphicOrderAt_eq, ← ENat.natCast_toNat (ho z hi)]
      rfl
    obtain ⟨u, hu, he⟩ := D12Complex.LogarithmicDerivative.expansion_germ
      (hf z hz).meromorphicAt hm
    refine fill (((analyticAt_id.pow k).mul hu).sub
      ((s.erase z).analyticAt_fun_sum (f := A) fun a h' =>
        ha a z (Finset.mem_erase.mp h').1.symm)) ?_
    filter_upwards [he] with y hy
    change deriv f y / f y = _ at hy
    simp only [G, B, ← Finset.add_sum_erase s (fun a => A a y) hz', hy, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      Int.cast_natCast, A, id_eq]
    simp only [div_eq_mul_inv]
    ring
  have hc (a) (ha' : a ∈ s) : ContinuousOn (A a) (sphere c r) := by
    intro z hz
    exact (ha a z (by rintro rfl; exact hn _ hz ((hs _).mp ha').2)).continuousAt.continuousWithinAt
  have hB : ContinuousOn B (sphere c r) := by
    intro z hz
    have hu := hf z (sphere_subset_closedBall hz)
    exact ((continuousAt_id.pow k).mul
      (hu.deriv.continuousAt.div hu.continuousAt (hn z hz))).continuousWithinAt
  have iz := circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
    Set.countable_empty hh.continuousOn
    (fun z hz => (hh z (ball_subset_closedBall hz.1)).differentiableAt)
  have eq : Set.EqOn H G (sphere c r) := fun z hz =>
    ((reg z (sphere_subset_closedBall hz) (hn z hz)).continuousAt.continuousWithinAt
      (s := {z}ᶜ)).limUnder_eq
  rw [circleIntegral.integral_congr hr.le eq] at iz
  unfold G at iz
  rw [circleIntegral.integral_sub (hB.circleIntegrable hr.le)
    ((continuousOn_finsetSum s hc).circleIntegrable hr.le),
    circleIntegral.integral_fun_sum (fun a h => (hc a h).circleIntegrable hr.le)] at iz
  change _ = _ * (∮ z in C(c,r), B z)
  rw [sub_eq_zero.mp iz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a h
  have hd : DifferentiableOn ℂ (fun z : ℂ => (m a : ℂ) * z ^ k) (closedBall c r) := by fun_prop
  have hi := hd.circleIntegral_sub_inv_smul ((hs a).mp h).1
  simp only [smul_eq_mul] at hi
  unfold A
  rw [hi, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero])]

private lemma vertical {Ω : Set ℂ} {F : Cn n → ℂ → ℂ}
    (hv : IsOpen V) (ho : IsOpen Ω)
    (hf : DifferentiableOn ℂ (Function.uncurry F) (V ×ˢ Ω)) :
    DifferentiableOn ℂ (fun p : Cn n × ℂ => deriv (F p.1) p.2) (V ×ˢ Ω) := by
  rintro ⟨x,w⟩ ⟨hx,hw⟩
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hw)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  let T := V ×ˢ ball w r
  let L (q : (Cn n × ℂ) × ℂ) := (q.1.1, q.1.2 + q.2)
  let W := L ⁻¹' (V ×ˢ Ω) ∩ {q | q.2 ≠ 0}
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have hW : IsOpen W := ((hv.prod ho).preimage hL.continuous).inter
    (isOpen_ne_fun continuous_snd continuous_const)
  have sub (p : Cn n × ℂ) (hp : p ∈ T) (z) (hz : z ∈ closedBall (0 : ℂ) r) :
      L (p,z) ∈ V ×ˢ Ω := by
    refine ⟨hp.1, hb ?_⟩
    change dist (p.2 + z) w ≤ R
    have h := dist_triangle (p.2 + z) p.2 w
    rw [dist_eq_norm (p.2 + z) p.2, add_sub_cancel_left] at h
    have h1 := mem_ball.mp hp.2
    have h2 := mem_closedBall.mp hz
    rw [dist_zero_right] at h2
    unfold r at *
    linarith
  let A (q : (Cn n × ℂ) × ℂ) := (1 / q.2 ^ 2) * Function.uncurry F (L q)
  have da : DifferentiableOn ℂ A W :=
    by
      simp only [A, one_div]
      exact ((differentiable_snd.differentiableOn.pow 2).inv (fun _ h => pow_ne_zero _ h.2)).mul
        (hf.comp hL.differentiableOn (fun _ h => h.1))
  have ht := hv.prod (isOpen_ball (x := w) (ε := r))
  have d := (paramCircle ht hW hr (c := 0) (by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    refine ⟨sub p hp z (sphere_subset_closedBall hz), ?_⟩
    change z ≠ 0
    rintro rfl
    simp [hr.ne] at hz) da).1
  have de : DifferentiableOn ℂ (fun p : Cn n × ℂ => deriv (F p.1) p.2) T := by
    apply (d.const_mul (2 * π * I : ℂ)⁻¹).congr
    intro p hp
    let g (z : ℂ) := F p.1 (p.2 + z)
    have dg : DifferentiableOn ℂ g (closedBall 0 r) :=
      hf.comp (show DifferentiableOn ℂ (fun z : ℂ => (p.1,p.2 + z)) _ by fun_prop)
        (sub p hp)
    have e := dg.deriv_eq_smul_circleIntegral hr
    simp only [sub_zero, smul_eq_mul] at e
    change deriv (F p.1) p.2 = _ * (∮ z in C(0,r), (1/z^2) * g z)
    rw [e, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero])]
    simp [g, deriv_comp_const_add]
  exact (de.differentiableAt (ht.mem_nhds ⟨hx, mem_ball_self hr⟩)).differentiableWithinAt

private def repeatRoots (s : Finset ℂ) (m : ℂ → ℕ) :=
  ∑ a ∈ s, Multiset.replicate (m a) a

private lemma repeat_count (s : Finset ℂ) (m : ℂ → ℕ) (a : ℂ) :
    (repeatRoots s m).count a = if a ∈ s then m a else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [repeatRoots]
  | @insert b s hb ih =>
    rw [repeatRoots, Finset.sum_insert hb, Multiset.count_add, ← repeatRoots, ih]
    by_cases e : a = b
    · subst b; simp [hb]
    simp [Multiset.count_replicate, e, Ne.symm e]

private lemma repeat_powers (s : Finset ℂ) (m : ℂ → ℕ) (k : ℕ) :
    powers (repeatRoots s m) k = ∑ a ∈ s, (m a : ℂ) * a ^ k := by
  induction s using Finset.induction_on with
  | empty => simp [powers, repeatRoots]
  | @insert b s hb ih =>
    simp only [powers, repeatRoots, Finset.sum_insert hb, Multiset.map_add,
      Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul] at *
    rw [ih]

theorem enclosedRoots : Expected.enclosedRoots := by
  classical
  intro n U Ω b F c r hb hu ho hr sub hf hn
  have slice (x) (hx : x ∈ U) : DifferentiableOn ℂ (F x) Ω :=
    hf.comp (show DifferentiableOn ℂ (fun z : ℂ => (x,z)) Ω by fun_prop)
      (fun _ hz => ⟨hx,hz⟩)
  have st := RootCount.stableRootCount b F c r Ω hr ho sub
    (Filter.eventually_of_mem (hu.mem_nhds hb) slice)
    (fun w hw => hf.continuousOn.continuousAt
      ((hu.prod ho).mem_nhds ⟨hb,sub (sphere_subset_closedBall hw)⟩)) hn
  obtain ⟨V,hv,hvo,hb'⟩ := _root_.mem_nhds_iff.mp (st.and (hu.eventually_mem hb))
  have vu : V ⊆ U := fun _ hx => (hv hx).2
  have an (x) (hx : x ∈ V) : AnalyticOnNhd ℂ (F x) (closedBall c r) :=
    ((slice x (vu hx)).analyticOnNhd ho).mono sub
  have nz (x) (hx : x ∈ V) (w) (hw : w ∈ sphere c r) := ((hv hx).1.1 w hw).2
  have ord (x) (hx : x ∈ V) (w) (hw : w ∈ ball c r) := ((hv hx).1.2.1 w hw).2
  obtain ⟨s,_,hs,_,_⟩ := (hv hb').1.2.2
  let d := ∑ w ∈ s, analyticOrderNatAt (F b) w
  have sets (x) (hx : x ∈ V) : ∃ t : Finset ℂ,
      (∀ w, w ∈ t ↔ w ∈ ball c r ∧ F x w = 0) ∧
      (∑ w ∈ t, analyticOrderNatAt (F x) w) = d := by
    obtain ⟨u,t,hu',ht,he⟩ := (hv hx).1.2.2
    have e : u = s := Finset.ext fun w => (hu' w).trans (hs w).symm
    subst u
    exact ⟨t,ht,he.symm⟩
  choose! t ht hd using sets
  let M (x) := repeatRoots (t x) (analyticOrderNatAt (F x))
  have card (x) (hx : x ∈ V) : (M x).card = d := by
    simp only [M, repeatRoots, Multiset.card_sum, Multiset.card_replicate, hd x hx]
  have eq (k : ℕ) (x) (hx : x ∈ V) : powers (M x) k =
      (2 * π * I : ℂ)⁻¹ * (∮ z in C(c,r), z ^ k * (deriv (F x) z / F x z)) :=
    (repeat_powers _ _ _).trans (weighted hr (an x hx) (nz x hx) (ord x hx) _ (ht x hx) k)
  have dp (k : ℕ) : DifferentiableOn ℂ (fun x => powers (M x) k) V := by
    let W := (U ×ˢ Ω) ∩ {p | Function.uncurry F p ≠ 0}
    have hw : IsOpen W := by
      refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
      have e := (hu.prod ho).mem_nhds hp.1
      exact inter_mem e ((hf.continuousOn.continuousAt e).eventually_ne hp.2)
    have sw : V ×ˢ sphere c r ⊆ W :=
      fun p hp => ⟨⟨vu hp.1, sub (sphere_subset_closedBall hp.2)⟩, nz _ hp.1 _ hp.2⟩
    let A (p : Cn n × ℂ) := p.2 ^ k * (deriv (F p.1) p.2 / F p.1 p.2)
    have da : DifferentiableOn ℂ A W := by
      simp only [A, div_eq_mul_inv]
      have h : W ⊆ U ×ˢ Ω := Set.inter_subset_left
      exact (differentiable_snd.differentiableOn.pow k).mul
        (((vertical hu ho hf).mono h).mul ((hf.mono h).inv fun _ hp => hp.2))
    exact (((paramCircle hvo hw hr sw da).1).const_mul (2 * π * I : ℂ)⁻¹).congr (eq k)
  refine ⟨V,hvo,hb',vu,fun x => poly (M x),
    fun j => (holomorphicIff hvo).mpr (polyCoeff M card dp j), ?_⟩
  intro x hx
  refine ⟨monic_multisetProd_X_sub_C _, ?_, nz x hx, ord x hx, ?_, ?_⟩
  · simp only [poly, natDegree_multiset_prod_X_sub_C_eq_card, card x hx, card b hb']
  · intro w
    dsimp only
    rw [← count_roots, poly, roots_multiset_prod_X_sub_C ]
    simp only [M, repeat_count]
    by_cases hw : w ∈ ball c r
    · by_cases he : F x w = 0
      · simp [ht x hx w, hw, he]
      simp [ht x hx w, hw, he, analyticOrderNatAt,
        ((an x hx w (ball_subset_closedBall hw)).analyticOrderAt_eq_zero.mpr he)]
    simp [ht x hx w, hw]
  · intro k
    dsimp only
    rw [poly, roots_multiset_prod_X_sub_C]
    exact eq k x hx

private lemma order_eval (p : ℂ[X]) (hp : p ≠ 0) (a : ℂ) :
    analyticOrderNatAt (fun z => p.eval z) a = p.rootMultiplicity a := by
  obtain ⟨q,e,hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have h : analyticOrderAt (fun z => p.eval z) a = (p.rootMultiplicity a : ℕ∞) := by
    apply (p.differentiable.analyticAt a).analyticOrderAt_eq_natCast.mpr
    refine ⟨fun z => q.eval z, q.differentiable.analyticAt a,
      fun h => hq (dvd_iff_isRoot.mpr h), Eventually.of_forall fun z => ?_⟩
    conv_lhs => rw [e]
    simp
  simp [analyticOrderNatAt,h]

private lemma separate (s : Finset ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r+r < dist a b := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r+r < dist a b := by
    apply (s.eventually_all).mpr
    intro a _
    apply (s.eventually_all).mpr
    intro b _
    by_cases e : a = b
    · simp [e]
    have h : ∀ᶠ r : ℝ in 𝓝 0, r+r < dist a b :=
      (continuousAt_id.add continuousAt_id).eventually
        (gt_mem_nhds (by simpa using dist_pos.mpr e))
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
  exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and h).exists

open scoped Classical
private lemma clusterProduct (s : Finset ℂ) (r : ℝ)
    (hd : (s : Set ℂ).PairwiseDisjoint (fun a => ball a r))
    (q : ℂ[X]) (hq : q.Monic) (p : ℂ → ℂ[X])
    (hp : ∀ a ∈ s, (p a).Monic)
    (hc : ∀ a ∈ s, ∀ z, (p a).roots.count z =
      if z ∈ ball a r then q.roots.count z else 0)
    (he : ∑ a ∈ s, (p a).natDegree = q.natDegree) :
    q = ∏ a ∈ s, p a := by
  have hm := monic_prod_of_monic s p hp
  have hle : (s.prod p).roots ≤ q.roots := by
    apply Multiset.le_iff_count.mpr
    intro z
    rw [roots_prod _ _ hm.ne_zero, Multiset.count_bind]
    change (∑ a ∈ s, (p a).roots.count z) ≤ _
    by_cases h : ∃ a ∈ s, z ∈ ball a r
    · obtain ⟨a,ha,hz⟩ := h
      rw [Finset.sum_eq_single_of_mem a ha, hc a ha, ite_eq_left hz]
      intro b hb hba
      rw [hc b hb, ite_eq_right (Set.disjoint_left.mp (hd hb ha hba) · hz)]
    push Not at h
    exact le_of_eq (Finset.sum_eq_zero fun a ha => by rw [hc a ha, ite_eq_right (h a ha)]) |>.trans
      (Nat.zero_le _)
  have e := Multiset.eq_of_le_of_card_le hle (by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_prod_of_monic s p hp, he])
  exact ((IsAlgClosed.splits q).eq_prod_roots_of_monic hq).trans
    ((congrArg poly e.symm).trans ((IsAlgClosed.splits _).eq_prod_roots_of_monic hm).symm)

private lemma baseCluster (p q : ℂ[X]) (hp : p.Monic) (a : ℂ) {r : ℝ} (hr : 0 < r)
    (hc : ∀ z, p.roots.count z = if z ∈ ball a r then q.roots.count z else 0)
    (hs : ∀ z ∈ q.roots, z ≠ a → r+r < dist z a) :
    p = (X - C a) ^ q.rootMultiplicity a ∧ p.natDegree = q.rootMultiplicity a := by
  have e : p.roots = Multiset.replicate (q.rootMultiplicity a) a := by
    apply Multiset.ext.mpr
    intro z
    rw [hc, Multiset.count_replicate]
    by_cases h : z = a
    · subst z
      simp [mem_ball_self hr, count_roots]
    rw [ite_eq_right (Ne.symm h)]
    by_cases hz : z ∈ q.roots
    · exact ite_eq_right (fun e => (hs z hz h).not_ge ((mem_ball.mp e).le.trans
        (le_add_of_nonneg_right hr.le)))
    simp [Multiset.count_eq_zero_of_notMem hz]
  constructor
  · exact ((IsAlgClosed.splits p).eq_prod_roots_of_monic hp).trans (by
      rw [e, Multiset.map_replicate, Multiset.prod_replicate])
  rw [(IsAlgClosed.splits p).natDegree_eq_card_roots, e, Multiset.card_replicate]

theorem clusterFactors : Expected.clusterFactors := by
  intro n U b Q hb hu hq hcoeff
  let S := (Q b).roots.toFinset
  obtain ⟨r,hr,sep⟩ := separate S
  have dis : (S : Set ℂ).PairwiseDisjoint (fun a => ball a r) := by
    intro a ha z hz h
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact (sep a ha z hz h).not_ge ((dist_triangle a w z).trans
      (add_le_add (by rw [dist_comm]; exact (mem_ball.mp hw).le) (mem_ball.mp hw').le))
  let F (x : Cn n) (z : ℂ) := (Q x).eval z
  have df : DifferentiableOn ℂ (Function.uncurry F) (U ×ˢ Set.univ) := by
    let A (i : ℕ) (p : Cn n × ℂ) := (Q p.1).coeff i * p.2 ^ i
    have d (i) : DifferentiableOn ℂ (A i) (U ×ˢ Set.univ) :=
      (((holomorphicIff hu).mp (hcoeff i)).comp differentiable_fst.differentiableOn
        (fun _ h => h.1)).mul (differentiable_snd.differentiableOn.pow i)
    apply (DifferentiableOn.fun_sum (u := Finset.range ((Q b).natDegree+1))
      (A := A) (fun i _ => d i)).congr
    intro p hp
    exact eval_eq_sum_range' (p := Q p.1) (by rw [(hq p.1 hp.1).2]; omega) p.2
  have nz (a) (ha : a ∈ S) (z) (hz : z ∈ sphere a r) : F b z ≠ 0 := by
    intro h
    have hz' : z ∈ S := Multiset.mem_toFinset.mpr ((mem_roots (hq b hb).1.ne_zero).mpr h)
    have e := mem_sphere.mp hz
    have ne : z ≠ a := dist_pos.mp (e.symm ▸ hr)
    linarith [sep z hz' a ha ne]
  have localP (a) (ha : a ∈ S) := enclosedRoots b F a r hb hu isOpen_univ hr
    (Set.subset_univ _) df (nz a ha)
  choose! W hw hb' sub P hc hp using localP
  have ev : ∀ᶠ x in 𝓝 b, ∀ a ∈ S, x ∈ W a :=
    S.eventually_all.mpr fun a ha => (hw a ha).eventually_mem (hb' a ha)
  obtain ⟨V,hv,hvo,bv⟩ := _root_.mem_nhds_iff.mp (ev.and (hu.eventually_mem hb))
  have vu : V ⊆ U := fun _ hx => (hv hx).2
  have vw (a) (ha : a ∈ S) : V ⊆ W a := fun _ hx => (hv hx).1 a ha
  have count (x) (hx : x ∈ V) (a) (ha : a ∈ S) (z : ℂ) :
      (P a x).roots.count z = if z ∈ ball a r then (Q x).roots.count z else 0 := by
    rw [count_roots, count_roots, (hp a ha x (vw a ha hx)).2.2.2.2.1 z,
      order_eval (Q x) (hq x (vu hx)).1.ne_zero]
  have base (a) (ha : a ∈ S) := baseCluster _ _ (hp a ha b (hb' a ha)).1 a hr
    (count b bv a ha) (fun z hz => sep z (Multiset.mem_toFinset.mpr hz) a ha)
  have deg (x) (hx : x ∈ V) (a) (ha : a ∈ S) :=
    (hp a ha x (vw a ha hx)).2.1.trans (base a ha).2
  refine ⟨V,hvo,bv,vu,r,hr,dis,P,?_,?_⟩
  · intro a ha
    refine ⟨fun j => (holomorphicIff hvo).mpr
      (((holomorphicIff (hw a ha)).mp (hc a ha j)).mono (vw a ha)), (base a ha).1, ?_⟩
    intro x hx
    refine ⟨(hp a ha x (vw a ha hx)).1, deg x hx a ha, ?_⟩
    intro z hz
    by_contra h
    have hpos := Multiset.count_pos.mpr hz
    rw [count x hx a ha z, ite_eq_right h] at hpos
    exact lt_irrefl _ hpos
  · intro x hx
    apply clusterProduct S r dis _ (hq x (vu hx)).1 (fun a => P a x)
      (fun a ha => (hp a ha x (vw a ha hx)).1) (count x hx)
    rw [Finset.sum_congr rfl (deg x hx), (hq x (vu hx)).2,
      (IsAlgClosed.splits (Q b)).natDegree_eq_card_roots]
    simpa only [S, count_roots] using (Q b).roots.toFinset_sum_count_eq

end FourVolumes.AN05.NewtonCluster
