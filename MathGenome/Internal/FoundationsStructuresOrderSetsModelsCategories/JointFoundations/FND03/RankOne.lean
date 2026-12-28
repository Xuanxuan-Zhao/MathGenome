import Mathlib.FieldTheory.Separable
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RankOne
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C05_05
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open JointFoundations.FND03.Valued JointFoundations.FND07.HolderSup
open Filter Topology Polynomial
namespace JointFoundations.FND03.RankOne
universe u v w
noncomputable section

variable {G : Type u} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

lemma bounded (h : IsRankOne G) (a : G) (ha : 0 < a) (x : G) :
    ∃ n : ℕ, |x| ≤ n • a := by
  let H : AddSubgroup G := {
    carrier := {y | ∃ n : ℕ, |y| ≤ n • a}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := by
      rintro y z ⟨m,hm⟩ ⟨n,hn⟩
      exact ⟨m+n, by rw [add_smul]; exact (abs_add_le _ _).trans (add_le_add hm hn)⟩
    neg_mem' := by
      rintro y ⟨m,hm⟩
      exact ⟨m, by rwa [abs_neg]⟩ }
  have hc : Set.OrdConnected (H : Set G) := by
    constructor
    rintro y ⟨m,hm⟩ z ⟨n,hn⟩ t ⟨hy,hz⟩
    refine ⟨m+n, ?_⟩
    rw [add_smul, abs_le]
    exact ⟨(neg_le_neg (le_add_of_nonneg_right (nsmul_nonneg ha.le n))).trans
      ((abs_le.mp hm).1.trans hy), hz.trans ((abs_le.mp hn).2.trans
        (le_add_of_nonneg_left (nsmul_nonneg ha.le m)))⟩
  have hn : H ≠ ⊥ := by
    have ha' : a ∈ H := ⟨1, by simp [abs_of_pos ha]⟩
    intro e
    rw [e, AddSubgroup.mem_bot] at ha'
    exact ha.ne' ha'
  change x ∈ H
  rw [h.2 H hc hn]
  trivial

theorem coordinates : Laws.coordinates.{u} := by
  intro G _ _ _ h a ha
  have := h.1
  have arch : ∀ x y : G, 0 < x → 0 < y → ∃ n : ℤ, 1 ≤ n ∧ y ≤ n • x := by
    intro x y hx hy
    obtain ⟨n,hn⟩ := bounded h x hx y
    refine ⟨↑(n+1 : ℕ), by omega, ?_⟩
    rw [natCast_zsmul, add_smul, one_smul]
    exact (le_abs_self y).trans (hn.trans (le_add_of_nonneg_right hx.le))
  obtain ⟨r,hi,ho,hr,hs,_⟩ := FND07.C05_05.holder arch a ha
  exact ⟨bounded h a ha, r, hi, ho, hr, fun x => (hs x).2⟩

variable {K : Type u} [Field K] {L : Type v} [Field L]
  {Γ : Type w} [LinearOrderedCommGroupWithZero Γ] [V : _root_.Valued L Γ]

private lemma small_iff (x : V.v.valuationSubring) :
    IsLocalRing.residue _ x = 0 ↔ V.v x < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff L V.v)

private lemma newton (p : Polynomial V.v.valuationSubring)
    (x : V.v.valuationSubring) (hd : IsUnit (p.derivative.eval x)) :
    ∃ y : V.v.valuationSubring, V.v ((y : L) - x) = V.v ↑(p.eval x) ∧
      V.v ↑(p.eval y) ≤ V.v ↑(p.eval x) ^ 2 := by
  let t := -(↑hd.unit⁻¹ : V.v.valuationSubring) * p.eval x
  have he : p.derivative.eval x * t = -p.eval x := by
    dsimp [t]
    rw [← mul_assoc, mul_neg, hd.mul_val_inv, neg_one_mul]
  have hu : V.v (↑(↑hd.unit⁻¹ : V.v.valuationSubring) : L) = 1 :=
    le_antisymm (↑hd.unit⁻¹ : V.v.valuationSubring).property (le_of_not_gt fun h =>
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hd.unit⁻¹.isUnit ((small_iff _).mpr h))
  have ht : V.v (t : L) = V.v ↑(p.eval x) := by
    change V.v (-(↑(↑hd.unit⁻¹ : V.v.valuationSubring) : L) * _) = _
    rw [map_mul, Valuation.map_neg, hu, one_mul]
  refine ⟨x+t, ?_, ?_⟩
  · change V.v ((x : L) + t - x) = _
    rwa [add_sub_cancel_left]
  obtain ⟨c,hc⟩ := p.exists_mul_sq_add_linear_part_eq_eval_add x t
  rw [← hc, he, neg_add_cancel_right]
  change V.v ((c : L) * (t : L)^2) ≤ _
  rw [map_mul, map_pow, ht]
  exact mul_le_of_le_one_left' (show V.v c ≤ 1 from c.property)

private lemma cauchy_of_steps (x : ℕ → L)
    (h : Tendsto (fun n => x (n+1) - x n) atTop (𝓝 0)) : CauchySeq x := by
  apply (Valued.hasBasis_uniformity L Γ).cauchySeq_iff.mpr
  intro r _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually
    ((Valued.hasBasis_nhds_zero L Γ).eventually_iff.mpr ⟨r,trivial,fun _ hx => hx⟩))
  have aux (n : ℕ) (hn : N ≤ n) : V.v.restrict (x n - x N) < r.val := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [← sub_add_sub_cancel (x (n+1)) (x n) (x N)]
      exact V.v.restrict.map_add_lt (hN n hn) ih
  refine ⟨N, fun m hm n hn => ?_⟩
  change V.v.restrict (x n - x m) < r.val
  rw [← sub_sub_sub_cancel_right (x n) (x m) (x N)]
  exact V.v.restrict.map_sub_lt (aux n hn) (aux m hm)

private lemma vanishes (q : Γ) (hq : q < 1)
    (arch : ∀ a b : Γ, a < 1 → b ≠ 0 → ∃ n : ℕ, a^n < b)
    (x : ℕ → L) (hx : ∀ n, V.v (x n) ≤ q^(n+1)) :
    Tendsto x atTop (𝓝 0) := by
  apply (Valued.hasBasis_nhds_zero L Γ).tendsto_right_iff.mpr
  intro r _
  obtain ⟨n,hn⟩ := arch q (MonoidWithZeroHom.ValueGroup₀.embedding r.val) hq (by simp)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact V.v.restrict_lt_iff_lt_embedding.mpr
    (((hx m).trans (pow_le_pow_of_le_one zero_le hq.le (by omega : n ≤ m+1))).trans_lt hn)

theorem hensel [CompleteSpace L]
    (arch : ∀ a b : Γ, a < 1 → b ≠ 0 → ∃ n : ℕ, a^n < b) :
    Henselian V.v.valuationSubring := by
  intro p a hp hd
  let B := V.v.valuationSubring
  let R := IsLocalRing.residue B
  obtain ⟨z,hz⟩ := IsLocalRing.residue_surjective (R := B) a
  let S := {x : B // R x = a}
  have step (x : S) : ∃ y : S, V.v ((y.val : L) - x.val) = V.v ↑(p.eval x.val) ∧
      V.v ↑(p.eval y.val) ≤ V.v ↑(p.eval x.val)^2 := by
    have h1 := hp
    have h2 := hd
    rw [← x.property, eval_map_apply] at h1
    rw [← x.property, derivative_map, eval_map_apply] at h2
    obtain ⟨y,hy,he⟩ := newton p x.val ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h2)
    have hy' : R y = a := by
      rw [← x.property, ← sub_eq_zero, ← map_sub]
      exact (small_iff _).mpr (hy.trans_lt ((small_iff _).mp h1))
    exact ⟨⟨y,hy'⟩,hy,he⟩
  let c : ℕ → S := fun n => Nat.rec ⟨z,hz⟩ (fun _ x => (step x).choose) n
  let x : ℕ → L := fun n => (c n).val
  let y : ℕ → L := fun n => ↑(p.eval (c n).val)
  let q := V.v (y 0)
  have hq : q < 1 := by
    rw [← hz, eval_map_apply] at hp
    exact (small_iff _).mp hp
  have est (n : ℕ) : V.v (y n) ≤ q^(n+1) := by
    induction n with
    | zero => exact (pow_one q).ge
    | succ n ih =>
      refine (step (c n)).choose_spec.2.trans ?_
      rw [sq, pow_succ q (n.succ)]
      exact mul_le_mul ih (ih.trans (by
        simpa using pow_le_pow_of_le_one zero_le hq.le (Nat.succ_pos n))) zero_le zero_le
  have hc := cauchy_of_steps x (vanishes q hq arch _ (fun n =>
    (step (c n)).choose_spec.1.le.trans (est n)))
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  let u : B := ⟨b,(Valued.isClosed_valuationSubring L).mem_of_tendsto hb
    (Eventually.of_forall fun n => (c n).val.property)⟩
  refine ⟨u, ?_, ?_⟩
  · rw [← hz, ← sub_eq_zero, ← map_sub, small_iff, ← Valuation.restrict_lt_one_iff]
    apply (Valued.isClosed_ball L 1).mem_of_tendsto (hb.sub (tendsto_const_nhds (x := (z : L))))
    apply Eventually.of_forall
    intro n
    apply V.v.restrict_lt_one_iff.mpr
    apply (small_iff ((c n).val - z)).mp
    rw [map_sub, hz, (c n).property, sub_self]
  · have ht := ((p.map B.subtype).continuous.tendsto b).comp hb
    have he : Tendsto y atTop (𝓝 ((p.map B.subtype).eval (B.subtype u))) := by
      refine ht.congr (fun n => ?_)
      exact eval_map_apply B.subtype (c n).val
    have e := tendsto_nhds_unique he (vanishes q hq arch y est)
    rw [eval_map_apply] at e
    exact Subtype.ext e

private lemma pow_small (A : ValuationSubring K) (h : IsRankOne (Gamma A))
    (a b : A.ValueGroup) (ha : a < 1) (hb : b ≠ 0) : ∃ n : ℕ, a^n < b := by
  by_cases hz : a = 0
  · exact ⟨1, by rw [pow_one,hz]; exact pos_of_ne_zero hb⟩
  let x : Gamma A := OrderDual.toDual (Additive.ofMul (Units.mk0 a hz))
  let y : Gamma A := OrderDual.toDual (Additive.ofMul (Units.mk0 b hb))
  have hx : 0 < x := ha
  obtain ⟨n,hn⟩ := bounded h x hx y
  have he : y < (n+1) • x := by
    rw [add_smul, one_smul]
    exact ((le_abs_self y).trans hn).trans_lt (lt_add_of_pos_right _ hx)
  refine ⟨n+1, ?_⟩
  change ((Units.mk0 a hz)^(n+1) : A.ValueGroupˣ) < Units.mk0 b hb at he
  simpa using (show (((Units.mk0 a hz)^(n+1) : A.ValueGroupˣ) : A.ValueGroup) < b from he)

private lemma dense_near {f : K →+* L} (hd : DenseRange f) {b : L} {P : L → Prop}
    (hp : ∀ᶠ x in 𝓝 b, P x) : ∃ a, P (f a) := by
  obtain ⟨s,hs,ho,hb⟩ := mem_nhds_iff.mp hp
  obtain ⟨a,ha⟩ := hd.exists_mem_open ho ⟨b,hb⟩
  exact ⟨a,hs ha⟩

private lemma immediate_of_dense (A : ValuationSubring K) (f : K →+* L)
    (h : IsValuedEmbedding A V.v.valuationSubring f) (hd : DenseRange f) : Immediate h := by
  let B := V.v.valuationSubring
  constructor
  · intro g
    obtain ⟨x,rfl⟩ := finiteValue_surjective B g
    obtain ⟨a,ha⟩ := dense_near hd (b := x)
      (P := fun y => V.v y = V.v x) (Valued.locally_const (by simp))
    have hn : a ≠ 0 := by
      intro e
      simp [e] at ha
      exact (show V.v (x : L) ≠ 0 by simp) ha.symm
    refine ⟨finiteValue A (Units.mk0 a hn), ?_⟩
    rw [valueMap_finiteValue]
    have eq := V.v.isEquiv_valuation_valuationSubring
    change Units.map B.valuation.toMonoidHom _ = Units.map B.valuation.toMonoidHom _
    exact Units.ext (le_antisymm ((eq _ _).mp ha.le) ((eq _ _).mp ha.ge))
  · intro g
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective (R := B) g
    have near : ∀ᶠ y : L in 𝓝 (x : L), V.v (y - x) < 1 := by
      apply Valued.mem_nhds.mpr
      exact ⟨1, fun _ hy => V.v.restrict_lt_one_iff.mp hy⟩
    obtain ⟨a,ha⟩ := dense_near hd near
    have hm : f a ∈ B := by
      change V.v (f a) ≤ 1
      simpa using V.v.map_add_le ha.le (show V.v x ≤ 1 from x.property)
    refine ⟨residue A a, ?_⟩
    rw [(side_embeddings h).2.2.2.2.2.2.2 a, residue_integral B ⟨f a,hm⟩]
    rw [← sub_eq_zero, ← map_sub]
    exact (small_iff _).mpr ha

open UniformSpace in
theorem completion : Laws.completion.{u} := by
  intro K _ A h
  let : _root_.Valued K A.ValueGroup := Valued.mk' A.valuation
  let f : K →+* Completion K := Completion.coeRingHom
  have hd : DenseRange f := Completion.denseRange_coe
  have he (x : K) : Valued.v (f x) = A.valuation x := Valued.valuedCompletion_apply x
  refine ⟨Completion K, inferInstance, inferInstance, f, inferInstance, hd, he,
    hensel (pow_small A h), ?_⟩
  have hv : IsValuedEmbedding A (Valued.v (R := Completion K)).valuationSubring f := by
    intro x y
    unfold Valued.Divides
    rw [← he, ← he]
    exact Valuation.isEquiv_valuation_valuationSubring _ _ _
  exact ⟨hv, immediate_of_dense A f hv hd⟩

/-- Lift the scaled Taylor polynomial, written as constant plus X plus a multiple of X². -/
private lemma scaled_lift (A : ValuationSubring K) (h : Henselian A)
    (p : K[X]) (a d : K) (hd : d ≠ 0) (he : p.derivative.eval a ≠ 0)
    (h0 : ∃ c : A, (c : K) = p.eval a / (d * p.derivative.eval a) ∧
      IsLocalRing.residue A c = 0)
    (hi : ∀ i ∈ Finset.range p.natDegree,
      (hasseDeriv (i+2) p).eval a * d^(i+1) / p.derivative.eval a ∈ A) :
    ∃ z : A, p.eval (a + d * (z : K)) = 0 := by
  obtain ⟨c,hc,hc0⟩ := h0
  let r (i : ℕ) : A := if e : i ∈ Finset.range p.natDegree then ⟨_,hi i e⟩ else 0
  let s : A[X] := ∑ i ∈ Finset.range p.natDegree, C (r i) * X ^ i
  let q : A[X] := s * X^2 + X + C c
  obtain ⟨z,_,hz⟩ := h q 0 (by simp [q,hc0]) (by simp [q,derivative_mul])
  refine ⟨z,?_⟩
  have hz' : (∑ i ∈ Finset.range p.natDegree, (r i : K) * (z : K)^i) * (z : K)^2 +
      (z : K) + (c : K) = 0 := by
    have e := congrArg A.subtype hz
    simp only [q,s,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_finsetSum,
      _root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_sum,_root_.map_zero] at e
    exact e
  rw [add_comm, ← p.taylor_eval a, eval_eq_sum_range' (n := p.natDegree+2)
    (by rw [natDegree_taylor]; omega), Finset.sum_range_succ', Finset.sum_range_succ',
    taylor_coeff_zero,taylor_coeff_one,pow_one,pow_zero,mul_one]
  trans (d * p.derivative.eval a) *
    ((∑ i ∈ Finset.range p.natDegree, (r i : K) * (z : K)^i) * (z : K)^2 +
    (z : K) + (c : K))
  · rw [mul_add,mul_add,Finset.sum_mul,Finset.mul_sum]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl
        intro i ei
        rw [taylor_coeff,show r i = ⟨_,hi i ei⟩ by exact dite_eq_left ei]
        simp only [mul_pow,pow_add,pow_one]
        field_simp
      · ring
    · rw [hc, mul_div_cancel₀ _ (mul_ne_zero hd he)]
  · rw [hz',mul_zero]

/-- Unless the dense embedding is surjective it contains arbitrarily small nonzero elements. -/
private lemma small_scalar {f : K →+* L} (hd : DenseRange f)
    {b : L} (hb : ¬ ∃ a, f a = b) {P : L → Prop} (hp : ∀ᶠ x in 𝓝 0, P x) :
    ∃ d, d ≠ 0 ∧ P (f d) := by
  obtain ⟨r,hr⟩ := Valued.mem_nhds_zero.mp hp
  obtain ⟨a,ha⟩ := dense_near hd (b := b) (P := fun x => V.v.restrict (x-b) < r.val)
    (Valued.mem_nhds.mpr ⟨r,Set.Subset.rfl⟩)
  have hn : b ≠ f a := fun e => hb ⟨a,e.symm⟩
  obtain ⟨c,hc,hca⟩ := dense_near hd (b := b)
    (P := fun x => V.v.restrict (x-b) < r.val ∧ x ≠ f a)
    ((show ∀ᶠ x in 𝓝 b, V.v.restrict (x-b) < r.val from
      Valued.mem_nhds.mpr ⟨r,Set.Subset.rfl⟩).and (isOpen_ne.mem_nhds hn))
  refine ⟨c-a,sub_ne_zero.mpr (fun e => hca (congrArg f e)),hr ?_⟩
  rw [map_sub]
  change V.v.restrict (f c - f a) < r.val
  rw [← sub_sub_sub_cancel_right (f c) (f a) b]
  exact V.v.restrict.map_sub_lt hc ha

private lemma pull_small {A : ValuationSubring K} {f : K →+* L}
    (h : IsValuedEmbedding A V.v.valuationSubring f) (x : K) (hx : V.v (f x) < 1) :
    ∃ c : A, (c : K) = x ∧ IsLocalRing.residue A c = 0 := by
  let c : A := ⟨x,(h.mem_iff x).mpr hx.le⟩
  refine ⟨c,rfl,(IsLocalRing.residue_eq_zero_iff _).mpr ((A.valuation_lt_one_iff c).mpr ?_)⟩
  have hv := V.v.isEquiv_valuation_valuationSubring
  rw [← map_one A.valuation, lt_iff_not_ge]
  intro he
  have ht := (hv _ _).mpr ((h x 1).mp he)
  rw [map_one,map_one] at ht
  exact hx.not_ge ht

theorem descent : Laws.descent.{u,v,w} := by
  intro K _ A h L _ Γ _ V f hf hd b p hp he
  by_contra hb
  have hn : p.map f ≠ 0 := by
    intro e
    rw [← derivative_map,e,derivative_zero,eval_zero] at he
    contradiction
  have iso : ∀ᶠ x in 𝓝 b, (p.map f).eval x = 0 → x = b := by
    have cl : IsClosed ({x | (p.map f).IsRoot x} \ {b}) := (finite_setOfPred_isRoot hn).sdiff.isClosed
    filter_upwards [cl.isOpen_compl.mem_nhds (x := b) (by simp)] with x hx hx0
    exact Classical.byContradiction fun e => hx ⟨hx0,e⟩
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp iso
  let D := p.derivative.map f
  let T (i : ℕ) := (hasseDeriv (i+2) p).map f
  have small : ∀ᶠ y in 𝓝 (0 : L), V.v.restrict y < γ.val ∧
      ∀ i ∈ Finset.range p.natDegree,
        (T i).eval b * y^(i+1) / D.eval b ∈ V.v.valuationSubring := by
    apply Eventually.and
    · exact Valued.mem_nhds_zero.mpr ⟨γ,Set.Subset.rfl⟩
    apply (eventually_all_finite (Finset.range p.natDegree).finite_toSet).mpr
    intro i _
    have ct : Continuous (fun y : L => (T i).eval b * y^(i+1) / D.eval b) :=
      (continuous_const.mul (continuous_id.pow _)).div_const _
    exact (ct.tendsto 0).eventually ((Valued.isOpen_valuationSubring L).mem_nhds
      (by simp))
  obtain ⟨d,hd0,hγd,hdi⟩ := small_scalar hd hb small
  have nd : f d ≠ 0 := fun e => hd0 (f.injective (e.trans (map_zero f).symm))
  have near : ∀ᶠ x in 𝓝 b, V.v.restrict (x-b) < γ.val ∧ D.eval x ≠ 0 ∧
      V.v ((p.map f).eval x / (f d * D.eval x)) < 1 ∧
      ∀ i ∈ Finset.range p.natDegree,
        (T i).eval x * (f d)^(i+1) / D.eval x ∈ V.v.valuationSubring := by
    refine Eventually.and (Valued.mem_nhds.mpr ⟨γ,Set.Subset.rfl⟩) ?_
    refine Eventually.and (D.continuous.continuousAt.eventually (isOpen_ne.mem_nhds he)) ?_
    apply Eventually.and
    · have ct : ContinuousAt (fun x => (p.map f).eval x / (f d * D.eval x)) b :=
        (p.map f).continuousAt.div (continuousAt_const.mul D.continuousAt) (mul_ne_zero nd he)
      have e : ∀ᶠ y in 𝓝 (0 : L), V.v y < 1 :=
        Valued.mem_nhds_zero.mpr ⟨1,fun _ hy => V.v.restrict_lt_one_iff.mp hy⟩
      exact ct.eventually (show ∀ᶠ y in 𝓝 ((p.map f).eval b / (f d * D.eval b)), V.v y < 1 by simpa [hp] using e)
    apply (eventually_all_finite (Finset.range p.natDegree).finite_toSet).mpr
    intro i hi
    have ct : ContinuousAt (fun x => (T i).eval x * (f d)^(i+1) / D.eval x) b :=
      ((T i).continuousAt.mul continuousAt_const).div D.continuousAt he
    exact ct.eventually ((Valued.isOpen_valuationSubring L).mem_nhds (hdi i hi))
  obtain ⟨a,hγa,ha,hc,hi⟩ := dense_near hd near
  simp only [T,D,eval_map_apply] at ha hc hi
  have ha' : p.derivative.eval a ≠ 0 := fun e => ha (by rw [e,map_zero])
  obtain ⟨z,hz⟩ := scaled_lift A h p a d hd0 ha'
    (pull_small hf _ (by simpa only [map_div₀,map_mul] using hc))
    (fun i ei => (hf.mem_iff _).mpr (by simpa only [map_div₀,map_mul,map_pow] using hi i ei))
  apply hb
  refine ⟨a + d * (z : K), hγ ?_ ?_⟩
  · change V.v.restrict (f _ - b) < γ.val
    rw [map_add,map_mul,add_sub_right_comm]
    apply V.v.restrict.map_add_lt hγa
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (V.v.restrict_le_one_iff.mpr
      ((hf.mem_iff _).mp z.property))) hγd
  · rw [eval_map_apply,hz,map_zero]

/-- Specialization to the minimal polynomial of a separably algebraic element. -/
theorem separable_mem_range [Algebra K L] (A : ValuationSubring K) (h : Henselian A)
    (hf : IsValuedEmbedding A V.v.valuationSubring (algebraMap K L))
    (hd : DenseRange (algebraMap K L)) (b : L) (hb : IsSeparable K b) :
    b ∈ Set.range (algebraMap K L) := by
  apply descent A h (algebraMap K L) hf hd b (minpoly K b)
  · rw [eval_map_algebraMap, minpoly.aeval]
  · rw [eval_map_algebraMap]
    exact Polynomial.Separable.aeval_derivative_ne_zero hb (minpoly.aeval K b)

end
end JointFoundations.FND03.RankOne
