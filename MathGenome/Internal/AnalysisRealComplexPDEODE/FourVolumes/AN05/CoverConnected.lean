import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CoverConnected
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GermAlgebra
import Batteries.Tactic.OpenPrivate

noncomputable section
open Polynomial Filter Topology Set
namespace FourVolumes.AN05.Sheets
open GermSeries
open private BoundedExtension.dense BoundedExtension.openDiff from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION
variable {d n : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d}

private lemma discConnected (s : Polyradius d) : IsConnected (polydisc 0 s) := by
  have h : Convex ℝ (polydisc 0 s) := by
    intro x hx y hy a b ha hb e j
    rw [← dist_eq_norm]
    exact convex_ball (0 : ℂ) (s.val j)
      (show x j ∈ Metric.ball 0 (s.val j) by rw [Metric.mem_ball,dist_eq_norm]; exact hx j)
      (show y j ∈ Metric.ball 0 (s.val j) by rw [Metric.mem_ball,dist_eq_norm]; exact hy j)
      ha hb e
  exact h.isConnected ⟨0,discZero s⟩

/-- Bounded removal and the identity theorem rule out a separation of the base. -/
private lemma complement {D Z : Set (Cn d)} (hc : IsConnected D)
    (ha : IsAnalyticSubset D Z) (hn : ∀ x ∈ D, ¬ connectedComponentIn D x ⊆ Z) :
    IsConnected (D \ Z) := by
  classical
  have ho := BoundedExtension.openDiff ha
  refine ⟨?_, ?_⟩
  · obtain ⟨x,hx⟩ := hc.nonempty
    exact mem_closure_iff.mp (BoundedExtension.dense ha hn hx) _ isOpen_univ trivial |>.mono fun _ h => h.2
  intro U V hu hv sub u v
  by_contra bad
  let f : Cn d → ℂ := fun x => if x ∈ U then 0 else 1
  have fu : ∀ x ∈ U, f x = 0 := fun _ h => ite_eq_left h
  have fv : ∀ x ∈ D \ Z, x ∈ V → f x = 1 :=
    fun x h k => ite_eq_right fun l => bad ⟨x,h,l,k⟩
  have hf : HolomorphicOn f (D \ Z) := by
    apply (holomorphicIff ho).2
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    rcases sub hx with h|h
    · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
        ((hu.eventually_mem h).mono fu)
    · exact (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq
        (((ho.eventually_mem hx).and (hv.eventually_mem h)).mono fun y hy => fv y hy.1 hy.2)
  obtain ⟨F,hF,eq,_⟩ := boundedExtension ha hn hf (fun _ _ =>
    ⟨1,Eventually.of_forall fun y => by unfold f; split <;> simp⟩)
  have H := identityOnDomain ha.1 hc hF
    ((holomorphicIff ha.1).2 (differentiableOn_const (0 : ℂ))) (ho.inter hu) u
    (fun _ h => h.1.1) (fun _ h => (eq h.1).trans (fu _ h.2))
  obtain ⟨y,hy,k⟩ := v
  exact zero_ne_one ((H hy.1).symm.trans ((eq hy).trans (fv y hy k)))

private lemma prodDegree {α : Type} (u : Finset α) (f : α → ℂ) :
    (∏ i ∈ u, (X - C (f i))).natDegree = u.card := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

private lemma prodBound {α : Type} (u : Finset α) (f : α → ℂ) {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ i ∈ u, ‖f i‖ ≤ M) (j : ℕ) :
    ‖(∏ i ∈ u, (X - C (f i))).coeff j‖ ≤ (1+M)^u.card := by
  classical
  induction u using Finset.induction_on generalizing j with
  | empty => simp [coeff_one]; split <;> simp
  | @insert i u hi ih =>
    have H := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    rw [Finset.prod_insert hi, mul_comm, mul_sub, coeff_sub, coeff_mul_C,
      Finset.card_insert_of_notMem hi, pow_succ, mul_add, mul_one]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · cases j with
      | zero => rw [coeff_mul_X_zero,norm_zero]; positivity
      | succ j => rw [coeff_mul_X]; exact H j
    · rw [norm_mul]
      exact mul_le_mul (H j) (hf i (Finset.mem_insert_self _ _)) (norm_nonneg _) (by positivity)

private lemma prodDiff {α : Type} (u : Finset α) (f : α → Cn d → ℂ) {z : Cn d}
    (hf : ∀ i, DifferentiableAt ℂ (f i) z) (j : ℕ) :
    DifferentiableAt ℂ (fun y => (∏ i ∈ u, (X - C (f i y))).coeff j) z := by
  classical
  induction u using Finset.induction_on generalizing j with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi, mul_comm (X - C _), mul_sub, coeff_sub, coeff_mul_C]
    apply DifferentiableAt.sub _ ((ih j).mul (hf i))
    cases j with
    | zero => simp only [coeff_mul_X_zero]; exact differentiableAt_const _
    | succ j => simp only [coeff_mul_X]; exact ih j

/-- Extend each bounded coefficient. Density preserves the monic leading term
and the vanishing of all higher coefficients. -/
private lemma liftFactor {D Z : Set (Cn d)} (h0 : 0 ∈ D)
    (ha : IsAnalyticSubset D Z) (hn : ∀ x ∈ D, ¬ connectedComponentIn D x ⊆ Z)
    (p : Cn d → ℂ[X]) {m : ℕ}
    (hp : ∀ z ∈ D \ Z, (p z).Monic ∧ (p z).natDegree = m)
    (hd : ∀ j, HolomorphicOn (fun z => (p z).coeff j) (D \ Z))
    (hb : ∀ j, ∃ M, ∀ z ∈ D \ Z, ‖(p z).coeff j‖ ≤ M) :
    ∃ (A : (Rn d)[X]) (F : ℕ → Cn d → ℂ), A.Monic ∧ A.natDegree = m ∧
      (∀ j, HolomorphicOn (F j) D) ∧ (∀ j, EqOn (F j) (fun z => (p z).coeff j) (D \ Z)) ∧
      ∀ j, (F j : Germ (𝓝 (0 : Cn d)) ℂ) = (A.coeff j).val := by
  choose F hF e _ using fun j => boundedExtension ha hn (hd j) (by
    intro x _
    obtain ⟨M,hM⟩ := hb j
    exact ⟨M, eventually_mem_nhdsWithin.mono hM⟩)
  let a (j : ℕ) : Rn d := ⟨_,F j,⟨D,ha.1,h0,hF j⟩,rfl⟩
  have aux (j : ℕ) (v : ℂ) (h : ∀ z ∈ D \ Z, (p z).coeff j = v) :
      (a j).val = ((fun _ : Cn d => v) : Germ (𝓝 (0 : Cn d)) ℂ) := by
    have H : EqOn (F j) (fun _ => v) (D \ Z) := fun z hz => (e j hz).trans (h z hz)
    exact Germ.coe_eq.mpr ((ha.1.eventually_mem h0).mono fun _ hz =>
      H.of_subset_closure (powerDifferentiable (hF j)).continuousOn continuousOn_const
        sdiff_subset (BoundedExtension.dense ha hn) hz)
  have top : a m = 1 := Subtype.ext (aux m 1 (fun z hz => by
    rw [← (hp z hz).2]; exact (hp z hz).1.coeff_natDegree))
  have high (j) (hj : m < j) : a j = 0 := Subtype.ext (aux j 0 fun z hz =>
    coeff_eq_zero_of_natDegree_lt ((hp z hz).2.trans_lt hj))
  let A := ∑ j ∈ Finset.range (m+1), C (a j) * X^j
  have coeff (j) : A.coeff j = a j := by
    by_cases h : j < m+1
    · simp [A,finsetSum_coeff,h]
    · simp [A,finsetSum_coeff,h,high j (by omega)]
  have le : A.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
    (coeff j).trans (high j hj)
  have t := (coeff m).trans top
  refine ⟨A,F,monic_of_natDegree_le_of_coeff_eq_one m le t,
    natDegree_eq_of_le_of_coeff_ne_zero le (t ▸ one_ne_zero),hF,e,fun j => ?_⟩
  rw [coeff]

private lemma familyGerm (Q : (Rn d)[X]) (j : ℕ) :
    ((fun z => (family Q z).coeff j) : Germ (𝓝 (0 : Cn d)) ℂ) = (Q.coeff j).val := by
  by_cases h : j < Q.natDegree + 1
  · simpa [family,finsetSum_coeff,h,rep] using
      (Q.coeff j).property.choose_spec.2
  · simp [family,finsetSum_coeff,h,
      coeff_eq_zero_of_natDegree_lt (show Q.natDegree < j by omega)]
    rfl

/-- An identity on the ordinary locus gives an identity in the germ ring
by continuity of each finite coefficient convolution. -/
private lemma multiply {D O : Set (Cn d)} (h0 : D ∈ 𝓝 0) (sub : O ⊆ D)
    (dense : D ⊆ closure O) (Q A B : (Rn d)[X])
    (hq : ∀ j, HolomorphicOn (fun z => (family Q z).coeff j) D)
    (F G : ℕ → Cn d → ℂ) (hf : ∀ j, HolomorphicOn (F j) D)
    (hg : ∀ j, HolomorphicOn (G j) D)
    (ef : ∀ j, (F j : Germ (𝓝 (0 : Cn d)) ℂ) = (A.coeff j).val)
    (eg : ∀ j, (G j : Germ (𝓝 (0 : Cn d)) ℂ) = (B.coeff j).val)
    (eq : ∀ z ∈ O, ∀ j, (family Q z).coeff j =
      ∑ k ∈ Finset.antidiagonal j, F k.1 z * G k.2 z) : Q = A * B := by
  ext j
  let H := ∑ k ∈ Finset.antidiagonal j, F k.1 * G k.2
  have he : EqOn (fun z => (family Q z).coeff j) H O := by
    intro z hz
    simpa [H,Finset.sum_apply] using eq z hz j
  have hc : ContinuousOn H D := by
    simp only [H, show (∑ k ∈ Finset.antidiagonal j, F k.1 * G k.2) = (fun z => ∑ k ∈ Finset.antidiagonal j, F k.1 z * G k.2 z) by ext; simp [Finset.sum_apply]]
    exact continuousOn_finsetSum (Finset.antidiagonal j) fun k _ =>
      (powerDifferentiable (hf k.1)).continuousOn.mul (powerDifferentiable (hg k.2)).continuousOn
  rw [← familyGerm]
  trans (H : Germ (𝓝 (0 : Cn d)) ℂ)
  · exact Germ.coe_eq.mpr (Eventually.mono h0 fun z hz =>
      he.of_subset_closure (powerDifferentiable (hq j)).continuousOn hc sub dense hz)
  rw [Polynomial.coeff_mul]
  change _ = (germRing (0 : Cn d)).subtype _
  simp only [H,Germ.coe_sum,Germ.coe_mul,ef,eg,map_sum,map_mul]
  rfl

open scoped Classical
private def part (L : Cn d → Finset (Cn n)) (t : Cn n → ℂ) (U : Set (Cn n)) (z : Cn d) :=
  ∏ x ∈ (L z).filter (· ∈ U), (X - C (t x))

/-- A relatively clopen selection of sheets is locally a fixed set of indices.
Its product is independent of the enumeration, with locally constant degree. -/
private lemma partLift {D Z : Set (Cn d)} (h0 : 0 ∈ D)
    (ha : IsAnalyticSubset D Z) (hn : ∀ x ∈ D, ¬ connectedComponentIn D x ⊆ Z)
    (hc : IsConnected (D \ Z)) {q : ℕ}
    (L : Cn d → Finset (Cn n)) (t : Cn n → ℂ) (ht : Differentiable ℂ t)
    (loc : ∀ z ∈ D \ Z, ∃ f : Fin q → Cn d → Cn n,
      (∀ i, DifferentiableAt ℂ (f i) z) ∧
      ∀ᶠ y in 𝓝 z, Function.Injective (fun i => f i y) ∧
        L y = Finset.univ.image (fun i => f i y))
    {M : ℝ} (hm : 0 ≤ M) (bound : ∀ z ∈ D \ Z, ∀ x ∈ L z, ‖t x‖ ≤ M)
    (U : Set (Cn n))
    (cl : ∀ z ∈ D \ Z, ∀ x ∈ L z, ∀ᶠ w in 𝓝 x, ∀ y ∈ D \ Z, w ∈ L y → (w ∈ U ↔ x ∈ U))
    (hit : ∃ z ∈ D \ Z, ∃ x ∈ L z, x ∈ U) :
    ∃ (A : (Rn d)[X]) (F : ℕ → Cn d → ℂ), A.Monic ∧ 0 < A.natDegree ∧
      (∀ j, HolomorphicOn (F j) D) ∧
      (∀ j, EqOn (F j) (fun z => (part L t U z).coeff j) (D \ Z)) ∧
      ∀ j, (F j : Germ (𝓝 (0 : Cn d)) ℂ) = (A.coeff j).val := by
  let p := part L t U
  have ho := BoundedExtension.openDiff ha
  have localData (z) (hz : z ∈ D \ Z) :
      ContinuousAt (fun y => (p y).natDegree) z ∧
      ∀ j, DifferentiableAt ℂ (fun y => (p y).coeff j) z := by
    obtain ⟨f,hf,e⟩ := loc z hz
    let S := Finset.univ.filter (fun i => f i z ∈ U)
    have mem (i : Fin q) : f i z ∈ L z := by
      rw [e.self_of_nhds.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have E : ∀ᶠ y in 𝓝 z, ∀ i, f i y ∈ U ↔ f i z ∈ U := by
      apply eventually_all.mpr
      intro i
      filter_upwards [(hf i).continuousAt.eventually (cl z hz _ (mem i)),e,
        ho.mem_nhds hz] with y hy he h
      apply hy y h
      rw [he.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have ep : ∀ᶠ y in 𝓝 z, p y = ∏ i ∈ S, (X - C (t (f i y))) := by
      filter_upwards [E,e] with y hy he
      have hs : (L y).filter (· ∈ U) = S.image (fun i => f i y) := by
        rw [he.2, Finset.filter_image]
        simp only [S,hy]
      unfold p part
      rw [hs,Finset.prod_image he.1.injOn]
    constructor
    · have K : (fun y => (p y).natDegree) =ᶠ[𝓝 z] fun _ => S.card :=
        ep.mono fun y h => by dsimp only; rw [h]; exact prodDegree S (fun i => t (f i y))
      exact continuousAt_const.congr K.symm
    · intro j
      exact (prodDiff S (fun i => t ∘ f i) (fun i => (ht _).comp z (hf i)) j).congr_of_eventuallyEq
        (ep.mono fun y h => congrArg (fun a : ℂ[X] => a.coeff j) h)
  obtain ⟨z,hz,x,hx,hU⟩ := hit
  let m := (p z).natDegree
  have deg (y) (hy : y ∈ D \ Z) : (p y).natDegree = m :=
    hc.isPreconnected.constant (f := fun w => (p w).natDegree)
      (fun w hw => (localData w hw).1.continuousWithinAt) hy hz
  have card (y) (hy : y ∈ D \ Z) : ((L y).filter (· ∈ U)).card = m :=
    (prodDegree _ t).symm.trans (deg y hy)
  have pos : 0 < m := (card z hz) ▸ Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hU⟩⟩
  obtain ⟨A,F,hA,dA,H⟩ := liftFactor h0 ha hn p
    (fun y hy => ⟨monic_prod_X_sub_C _ _,deg y hy⟩)
    (fun j => (holomorphicIff ho).2 fun y hy =>
      ((localData y hy).2 j).differentiableWithinAt)
    (fun j => ⟨(1+M)^m,fun y hy => by
      rw [← card y hy]
      exact prodBound _ t hm (fun i hi => bound y hy i (Finset.mem_filter.mp hi).1) j⟩)
  exact ⟨A,F,hA,dA.symm ▸ pos,H⟩

/-- Evaluation in the fraction field kills one factor, contradicting minimality. -/
private lemma noFactor (a : ProjectionData b) (A B : (Rn d)[X])
    (hm : A.Monic) (hn : B.Monic) (ha : 0 < A.natDegree) (hb : 0 < B.natDegree)
    (eq : a.Q = A * B) : False := by
  have := b.prime
  let j := algebraMap (ProjectionA d) (ProjectionK d)
  let y := algebraMap (ProjectionR P) (ProjectionL P) a.theta
  have h := a.minimal.2.1
  change (a.Q.map j).eval₂ a.inclusion y = 0 at h
  rw [eq,Polynomial.map_mul,eval₂_mul] at h
  have bad (H : (Rn d)[X]) (hH : H.Monic) (e : (H.map j).eval₂ a.inclusion y = 0) :
      A.natDegree + B.natDegree ≤ H.natDegree := by
    have k := natDegree_le_of_dvd (a.minimal.2.2 _ e) (hH.map j).ne_zero
    rw [a.minimal.1.natDegree_map,hH.natDegree_map,eq,natDegree_mul hm.ne_zero hn.ne_zero] at k
    exact k
  rcases mul_eq_zero.mp h with h|h
  · have := bad A hm h; omega
  · have := bad B hn h; omega

private lemma fullProduct (L : Finset (Cn n)) (t : Cn n → ℂ) (Q : ℂ[X])
    (hm : Q.Monic) (hd : Q.natDegree = L.card)
    (hi : InjOn t ↑L) (hr : ∀ x ∈ L, Q.eval (t x) = 0) :
    Q = ∏ x ∈ L, (X - C (t x)) := by
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C t L) hm
  · rw [← Finset.prod_image (f := fun w : ℂ => X - C w) hi]
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hm.ne_zero (L.image t).val).2
    apply (Multiset.le_iff_subset (L.image t).nodup).2
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (show w ∈ L.image t from hw)
    exact (mem_roots hm.ne_zero).2 (hr x hx)
  · rw [prodDegree,hd]

private lemma formData (b : ProjectionBase P d) (c : Fin n → ℂ) (r : Trans n d → ℝ) :
    Differentiable ℂ (form b c) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ tube b r, ‖form b c x‖ ≤ M := by
  constructor
  · intro x
    apply DifferentiableAt.fun_sum
    intro i _
    by_cases h : d ≤ i.val
    · simp only [h,↓reduceIte]
      exact (differentiableAt_const _).mul
        ((differentiableAt_pi.mp (b.coords.toContinuousLinearEquiv.differentiable x)) i)
    · simp only [h,↓reduceIte]; exact differentiableAt_const _
  let m (i : Fin n) := if h : d ≤ i.val then ‖c i‖ * |r ⟨i,h⟩| else 0
  refine ⟨∑ i, m i,Finset.sum_nonneg (fun i _ => by unfold m; split <;> positivity),?_⟩
  intro x hx
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases h : d ≤ i.val
  · simp only [m,h,↓reduceDIte,↓reduceIte,norm_mul]
    exact mul_le_mul_of_nonneg_left ((hx ⟨i,h⟩).le.trans (le_abs_self _)) (norm_nonneg _)
  · simp [m,h]

set_option maxHeartbeats 1200000 in
/-- The adapted product already supplies the local graphs and fiber bijections. -/
theorem coverConnected_conditional : Expected.coverConnected := by
  intro n d P b a c k g r s H
  let D := polydisc 0 s
  let δ := rep (projectionDelta a.Q)
  let Z := {z | z ∈ D ∧ δ z = 0}
  let O := D \ Z
  let Y := (base b ⁻¹' D ∩ tube b r) ∩ locus g
  let T := (base b ⁻¹' O ∩ tube b r) ∩ locus g
  let fiber (z : Cn d) := Y ∩ base b ⁻¹' {z}
  have eo : {z | z ∈ D ∧ δ z ≠ 0} = O := by ext z; simp [O,Z]
  change IsConnected {z | z ∈ D ∧ δ z ≠ 0} ∧
    IsConnected ((base b ⁻¹' {z | z ∈ D ∧ δ z ≠ 0} ∩ tube b r) ∩ locus g)
  rw [eo]
  change IsConnected O ∧ IsConnected T
  obtain ⟨_,hδ,hq,hm,_,_,fin,_,sheets⟩ := H
  have hd := discConnected s
  have h0 : 0 ∈ D := discZero s
  have op : IsOpen D := discOpen s
  have ha : IsAnalyticSubset D Z := by
    refine ⟨op,fun _ h => h.1,fun z hz => ⟨D,op,hz,Subset.rfl,1,fun _ => δ,fun _ => hδ,?_⟩⟩
    exact fun y hy => ⟨fun h _ => h.2, fun h => ⟨hy,h 0⟩⟩
  have hn : ∀ x ∈ D, ¬ connectedComponentIn D x ⊆ Z := by
    intro x hx HZ
    have e := (hd.isPreconnected.subset_connectedComponentIn hx (Subset.rfl : D ⊆ D)).trans HZ
    apply a.nonzero
    apply Subtype.ext
    rw [← (projectionDelta a.Q).property.choose_spec.2]
    exact Germ.coe_eq.mpr (show δ =ᶠ[𝓝 0] (fun _ => 0) from
      (op.eventually_mem h0).mono fun z hz => (e hz).2)
  have hc := complement hd ha hn
  refine ⟨hc,?_⟩
  have nz (z) (hz : z ∈ O) : δ z ≠ 0 := fun h => hz.2 ⟨hz.1,h⟩
  let L (z : Cn d) := if h : z ∈ D then (fin z h).toFinset else ∅
  have mem {y} (hy : y ∈ O) {x} : x ∈ L y ↔ x ∈ fiber y := by
    simp only [L,dite_eq_left hy.1,Finite.mem_toFinset]; rfl
  have inside {y} (hy : y ∈ O) {x} (hx : x ∈ L y) : x ∈ T := by
    obtain ⟨h,e⟩ := (mem hy).mp hx
    change base b x = y at e
    exact ⟨⟨show base b x ∈ O from e.symm ▸ hy,h.1.2⟩,h.2⟩
  have back {x} (hx : x ∈ T) : x ∈ L (base b x) :=
    (mem hx.1.1).mpr ⟨⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩,rfl⟩
  let i₀ : Fin a.q := ⟨0,a.positive⟩
  have loc (z) (hz : z ∈ O) : ∃ f : Fin a.q → Cn d → Cn n,
      (∀ i, DifferentiableAt ℂ (f i) z) ∧
      ∀ᶠ y in 𝓝 z, Function.Injective (fun i => f i y) ∧
        L y = Finset.univ.image (fun i => f i y) := by
    obtain ⟨V,hzV,sub,f,hf,he⟩ := (sheets z hz.1 (nz z hz)).2
    have hv := (hf i₀).1.mem_nhds hzV
    refine ⟨f,fun i => differentiableAt_pi.mpr fun j =>
      (powerDifferentiable ((hf i).2 j)).differentiableAt hv,?_⟩
    filter_upwards [hv] with y hy
    refine ⟨(he y hy).1,?_⟩
    have oy : y ∈ O := eo ▸ sub hy
    ext x
    rw [mem oy,show fiber y = _ from (he y hy).2.symm]
    simp [Set.mem_range]
  have card (z) (hz : z ∈ O) : (L z).card = a.q := by
    obtain ⟨f,_,h⟩ := loc z hz
    rw [h.self_of_nhds.2,Finset.card_image_of_injective _ h.self_of_nhds.1]
    simp
  constructor
  · obtain ⟨z,hz⟩ := hc.nonempty
    obtain ⟨x,hx⟩ := Finset.card_pos.mp ((card z hz).symm ▸ a.positive : 0 < (L z).card)
    exact ⟨x,inside hz hx⟩
  intro U V hu hv sub u v
  by_contra bad
  have cl (z) (hz : z ∈ O) (x) (hx : x ∈ L z) :
      ∀ᶠ w in 𝓝 x, ∀ y ∈ O, w ∈ L y → (w ∈ U ↔ x ∈ U) := by
    rcases sub (inside hz hx) with h|h
    · exact (hu.eventually_mem h).mono fun w hw _ _ _ => iff_of_true hw h
    · filter_upwards [hv.mem_nhds h] with w hw y hy hwy
      exact iff_of_false (fun k => bad ⟨w,inside hy hwy,k,hw⟩)
        (fun k => bad ⟨x,inside hz hx,k,h⟩)
  obtain ⟨x,hx,xu⟩ := u
  obtain ⟨y,hy,yv⟩ := v
  obtain ⟨ht,M,hM,bound⟩ := formData b c r
  have lift := partLift h0 ha hn hc L (form b c) ht loc hM
    (fun _ hz w hw => bound w (inside hz hw).1.2)
  obtain ⟨A,F,hA,da,hf,fa,ef⟩ := lift U cl ⟨_,hx.1.1,x,back hx,xu⟩
  obtain ⟨B,G,hB,db,hg,gb,eg⟩ := lift Uᶜ
    (fun z hz w hw => (cl z hz w hw).mono fun _ h i hi hi' => not_congr (h i hi hi'))
    ⟨_,hy.1.1,y,back hy,fun k => bad ⟨y,hy,k,yv⟩⟩
  apply noFactor a A B hA hB da db
  apply multiply (op.mem_nhds h0) sdiff_subset (BoundedExtension.dense ha hn) _ _ _ hq F G hf hg ef eg
  intro z hz j
  have bij := (sheets z hz.1 (nz z hz)).1
  have e : family a.Q z = part L (form b c) U z * part L (form b c) Uᶜ z := by
    trans ∏ w ∈ L z, (X - C (form b c w))
    · apply fullProduct _ _ _ (hm z hz.1).1 ((hm z hz.1).2.1.trans (card z hz).symm)
      · exact bij.injOn.mono fun _ h => (mem hz).mp h
      · exact fun w hw => bij.mapsTo ((mem hz).mp hw)
    · simp only [part,Set.mem_compl_iff]
      exact (Finset.prod_filter_mul_prod_filter_not (L z) (· ∈ U)
        (fun w => X - C (form b c w))).symm
  rw [e,Polynomial.coeff_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (fa i.1 hz).symm (gb i.2 hz).symm

end FourVolumes.AN05.Sheets

theorem _root_.«FourVolumes».«AN05».«Sheets».«coverConnected» : _root_.«FourVolumes».«AN05».«Expected».«coverConnected» :=
  @_root_.«FourVolumes».«AN05».«Sheets».«coverConnected_conditional»
