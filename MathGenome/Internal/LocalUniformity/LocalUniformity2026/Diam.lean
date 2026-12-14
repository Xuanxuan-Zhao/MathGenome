import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Diam
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

namespace LocalUniformity.Diam

open SpRelationSpec
open scoped BigOperators

universe u v w

noncomputable section

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {F : FilteredLieGroup N k}
  {V : Type w} {b : Module.Basis (Fin d) ℝ N.Algebra}

def comparisonWindow.{a,b,c} : DiamSpec.comparisonWindowType.{a,b,c} :=
  @DiamSpec.comparisonWindow.{a,b,c}

private theorem exp_zero : N.exp 0 = 1 := by
  simpa [NilpotentLieGroup.realPower] using Bch.integerPower N (1 : N.G) 0

private theorem log_one : N.log (1 : N.G) = 0 := by
  exact exp_zero ▸ (Bch.diffeomorphism N).1 0

private theorem exp_neg (x : N.Algebra) : N.exp (-x) = (N.exp x)⁻¹ := by
  have h := Bch.integerPower N (N.exp x) (-1)
  unfold NilpotentLieGroup.realPower at h
  rw [(Bch.diffeomorphism N).1 x] at h
  simpa using h

private theorem log_inv (g : N.G) : N.log (g⁻¹) = - N.log g := by
  rw [← (Bch.diffeomorphism N).1 (- N.log g), exp_neg, (Bch.diffeomorphism N).2.1]

private theorem adapted_one : F.IsAdapted (fun _ => (1 : N.G)) := by
  refine ⟨⟨fun _ => 0, fun i => ?_⟩, ?_⟩
  · change N.exp 0 ∈ F.layer i
    rw [exp_zero]
    exact (F.layer i).one_mem
  · funext t
    simp [FilteredLieGroup.AdaptedPolynomial.eval, exp_zero]

private theorem adapted_inv {E : ℝ → N.G} (he : F.IsAdapted E) :
    F.IsAdapted (fun t => (E t)⁻¹) := by
  obtain ⟨P, rfl⟩ := he
  refine ⟨⟨fun i => -P.coefficient i, fun i => ?_⟩, ?_⟩
  · change N.exp (-P.coefficient i) ∈ F.layer i
    rw [exp_neg]
    exact (F.layer i).inv_mem (P.mem_layer i)
  · funext t
    simp only [FilteredLieGroup.AdaptedPolynomial.eval, smul_neg, Finset.sum_neg_distrib, exp_neg]

theorem diameterInv : DiamSpec.diameterInvStatement := by
  intro N k d F b I D E he
  obtain ⟨hb, hI, hD, ha, c, hc, hbound⟩ := he
  refine ⟨hb, hI, hD, adapted_inv ha, fun m => -c m, ?_, ?_⟩
  · intro t
    simp only [log_inv, hc, smul_neg, Finset.sum_neg_distrib]
  · intro i j hi m
    simpa using hbound i j hi m

theorem reverseComparison : DiamSpec.reverseComparisonStatement := by
  intro N k d F V W b Λ T D a c E γ h
  obtain ⟨hp, hq, hpos, heq, hγ, hE, hEi⟩ := h
  refine ⟨hq, hp, by rwa [abs_sub_comm], ?_, ?_, hEi, ?_⟩
  · intro t
    rw [heq t]
    group
  · exact ⟨adapted_inv hγ.1, fun n => Λ.inv_mem (hγ.2 n)⟩
  · simpa only [inv_inv] using hE

theorem related_symm {W : WindowFamily F V} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {Λ : Subgroup N.G} {T D : ℝ} {a c : V × ℕ}
    (h : Related W b Λ T D a c) : Related W b Λ T D c a :=
  let ⟨E, γ, hc⟩ := h
  ⟨_, _, reverseComparison W b Λ T D a c E γ hc⟩

private theorem diameter_one {I : ShortInterval} {D : ℝ}
    (hb : ChartSpec.RespectsFiltration b F) (hI : 0 < I.length) (hD : 2 ≤ D) :
    HasDiameter F b I D (fun _ => (1 : N.G)) := by
  refine ⟨hb, hI, hD, adapted_one, fun _ => 0, ?_, ?_⟩
  · simp [log_one]
  · intro i j hi m
    simp only [map_zero, Finsupp.zero_apply, abs_zero, implies_true, and_true]
    exact fun _ => pow_nonneg (by linarith) _

theorem relatedRefl : DiamSpec.relatedReflStatement := by
  intro N k d F V W b Λ T D a hb hD hp
  have hp0 : 0 < (a.2 : ℝ) := by exact_mod_cast hp.1.pos
  have hT : 0 < T := by linarith [hp.2.2]
  have hI : 0 < ((window W a.1).divide (a.2 : ℝ)).length :=
    div_pos W.length_pos hp0
  refine ⟨fun _ => 1, fun _ => 1, hp, hp, ?_, ?_, ?_, diameter_one hb hI hD, ?_⟩
  · simpa using mul_nonneg (by linarith : 0 ≤ D) hT.le
  · simp
  · exact ⟨adapted_one, fun _ => Λ.one_mem⟩
  · simpa using diameter_one hb hI hD

private theorem diameter_mono {I : ShortInterval} {D D' : ℝ} {E : ℝ → N.G}
    (hDD : D ≤ D') (he : HasDiameter F b I D E) : HasDiameter F b I D' E := by
  obtain ⟨hb, hI, hD, hA, c, hc, hbound⟩ := he
  exact ⟨hb, hI, hD.trans hDD, hA, c, hc, fun i j hi m =>
    ⟨fun hm => (hbound i j hi m).1 hm |>.trans
      (pow_le_pow_left₀ (by linarith) hDD _), (hbound i j hi m).2⟩⟩

theorem relatedMono : DiamSpec.relatedMonoStatement := by
  intro N k d F V W b Λ T D D' a c hDD h
  obtain ⟨E, γ, hp, hq, hpos, heq, hγ, hE, hEi⟩ := h
  have hT : 0 < T := by
    have hp0 : 0 < (a.2 : ℝ) := by exact_mod_cast hp.1.pos
    linarith [hp.2.2]
  exact ⟨E, γ, hp, hq, hpos.trans (mul_le_mul_of_nonneg_right hDD hT.le),
    heq, hγ, diameter_mono hDD hE, diameter_mono hDD hEi⟩

theorem clusterPositions : DiamSpec.clusterPositionsStatement := by
  classical
  intro N k d F V W b Λ T D C hT hC
  let f : V × ℕ → ℝ := fun a => (a.2 : ℝ) * position W a.1
  rcases hC with ⟨hD, hC⟩
  by_cases hC' : C.Nonempty
  · obtain ⟨a, ha, hmin⟩ := C.exists_min_image f hC'
    refine ⟨f a, fun c hc => ⟨hmin c hc, ?_⟩⟩
    obtain ⟨E, γ, _, _, h, _⟩ := hC c hc a ha
    have hh := (abs_le.mp h).2
    change f c - f a ≤ D * T at hh
    linarith
  · exact ⟨0, fun a ha => (hC' ⟨a, ha⟩).elim⟩

theorem clusterMultiplicity : DiamSpec.clusterMultiplicityStatement := by
  classical
  intro N k d F V W b Λ T D C hT hC p
  obtain ⟨x, hx⟩ := clusterPositions W b Λ T D C hT hC
  obtain ⟨hD, hC⟩ := hC
  let S := C.filter (fun a => a.2 = p)
  change (S.card : ℝ) ≤ D + 2
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := hS
    have hb := (Finset.mem_filter.mp ha)
    obtain ⟨E, γ, hp, _⟩ := hC a hb.1 a hb.1
    rw [hb.2] at hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.1.pos
    let l := x / (p : ℝ)
    let r := (x + D * T) / (p : ℝ)
    let f : V × ℕ → ℤ := fun c => ⌊position W c.1⌋
    have hmem : ∀ c ∈ S, f c ∈ Finset.Icc ⌊l⌋ ⌊r⌋ := by
      intro c hc
      obtain ⟨hC', hp'⟩ := Finset.mem_filter.mp hc
      have ⟨hlo, hhi⟩ := hx c hC'
      rw [hp', mul_comm] at hlo hhi
      exact Finset.mem_Icc.mpr
        ⟨Int.floor_mono ((div_le_iff₀ hp0).2 hlo), Int.floor_mono ((le_div_iff₀ hp0).2 hhi)⟩
    have hinj : Set.InjOn f S := by
      intro c hc e he h
      have hc' := (Finset.mem_filter.mp (show c ∈ S from hc)).2
      have he' := (Finset.mem_filter.mp (show e ∈ S from he)).2
      suffices hh : c.1 = e.1 from Prod.ext hh (hc'.trans he'.symm)
      by_contra hne
      have hs := W.separated c.1 e.1 hne
      change 1 ≤ |position W c.1 - position W e.1| at hs
      have hcl := Int.floor_le (position W c.1)
      have hcu := Int.lt_floor_add_one (position W c.1)
      have hel := Int.floor_le (position W e.1)
      have heu := Int.lt_floor_add_one (position W e.1)
      change ⌊position W c.1⌋ = ⌊position W e.1⌋ at h
      rw [h] at hcl hcu
      exact (not_lt_of_ge hs) (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
    have hcard := Finset.card_le_card_of_injOn f hmem hinj
    have hlr : l ≤ r := by
      apply div_le_div_of_nonneg_right _ hp0.le
      nlinarith [hD, hT.le]
    have hz : 0 ≤ ⌊r⌋ + 1 - ⌊l⌋ := by
      have := Int.floor_mono hlr
      omega
    rw [Int.card_Icc] at hcard
    have hcard' := (show (S.card : ℝ) ≤ ((⌊r⌋ + 1 - ⌊l⌋ : ℤ) : ℝ) by exact_mod_cast
      ((Int.le_toNat hz).mp hcard : (S.card : ℤ) ≤ ⌊r⌋ + 1 - ⌊l⌋))
    have hdiff : r - l ≤ D := by
      change (x + D * T) / (p : ℝ) - x / (p : ℝ) ≤ D
      rw [← sub_div]
      ring_nf
      have ht : T * D ≤ (p : ℝ) * D := mul_le_mul_of_nonneg_right hp.2.1 (by linarith [hD])
      exact (div_le_iff₀ hp0).2 (by linarith)
    push_cast at hcard'
    linarith [Int.floor_le r, Int.lt_floor_add_one l]
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    linarith [hD]

private theorem weight_le {i : Fin d} {j : ℕ} (h : HasWeight F b i j) : j ≤ k := by
  by_contra! hj
  have hh := h.1
  change N.exp (b i) ∈ F.layer j at hh
  rw [F.trivial j hj, Subgroup.mem_bot] at hh
  apply b.ne_zero i
  exact (Bch.diffeomorphism N).1.injective (hh.trans exp_zero.symm)

private theorem weight_pos {i : Fin d} {j : ℕ} (h : HasWeight F b i j) : 0 < j := by
  by_contra! hh
  have hj : j = 0 := by omega
  subst j
  apply h.2
  change N.exp (b i) ∈ F.layer 1
  rw [F.layer_one]
  trivial

private theorem weight_exists (i : Fin d) : ∃ j, HasWeight F b i j := by
  classical
  let P := fun j => b i ∈ F.lieLayer j
  let j := Nat.findGreatest P k
  have h0 : P 0 := by
    change N.exp (b i) ∈ F.layer 0
    rw [F.layer_zero]
    trivial
  refine ⟨j, Nat.findGreatest_spec (P := P) (Nat.zero_le k) h0, fun hj => ?_⟩
  by_cases h : j + 1 ≤ k
  · have := Nat.le_findGreatest (P := P) h hj
    omega
  · change N.exp (b i) ∈ F.layer (j + 1) at hj
    rw [F.trivial _ (by omega), Subgroup.mem_bot] at hj
    exact b.ne_zero i ((Bch.diffeomorphism N).1.injective (hj.trans exp_zero.symm))

theorem smoothness : DiamSpec.smoothnessStatement := by
  intro N k d F b I D E he i
  obtain ⟨hb, hI, hD, ha, c, hc, hbound⟩ := he
  obtain ⟨j, hj⟩ := weight_exists (F := F) (b := b) i
  refine ⟨fun m => if hm : m < k + 1 then b.repr (c ⟨m, hm⟩) i else 0, ?_, ?_⟩
  · intro t
    have hn : (I.v + I.length * t - I.v) / I.length = t := by
      field_simp [ne_of_gt hI]; ring
    dsimp only
    rw [hc, hn]
    simp [NewtonGridSpec.evalCoefficients, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro m _
    rw [ite_eq_left (show (m : ℕ) ≤ k from Nat.le_of_lt_succ m.isLt)]
  · intro m hm
    simp only [show m < k + 1 by omega, ↓reduceDIte]
    by_cases h : m ≤ j
    · exact ((hbound i j hj ⟨m, by omega⟩).1 h).trans
        (pow_le_pow_right₀ (by linarith) ((Nat.sub_le ..).trans (Nat.mul_le_mul_left _ (weight_le hj))))
    · rw [(hbound i j hj ⟨m, by omega⟩).2 (lt_of_not_ge h), abs_zero]
      positivity

private theorem path_dist {n : ℕ} (f : Fin (n + 1) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin n, |f i.castSucc - f i.succ| ≤ B) :
    ∀ i j, |f i - f j| ≤ (n : ℝ) * B := by
  induction n with
  | zero =>
      intro i j
      simp [show i = j from Fin.eq_of_val_eq (by have := i.isLt; have := j.isLt; omega)]
  | succ n ih =>
      have hsmall : ∀ i j : Fin (n + 1),
          |f i.castSucc - f j.castSucc| ≤ (n : ℝ) * B := by
        apply ih (f ∘ Fin.castSucc)
        intro i
        simpa only [Function.comp_apply, Fin.succ_castSucc] using h i.castSucc
      have hlast : |f (Fin.last n).castSucc - f (Fin.last (n + 1))| ≤ B := by
        simpa using h (Fin.last n)
      have hsplit (i : Fin (n + 1)) :
          |f i.castSucc - f (Fin.last (n + 1))| ≤ ((n + 1 : ℕ) : ℝ) * B := by
        calc
          _ ≤ |f i.castSucc - f (Fin.last n).castSucc| +
                |f (Fin.last n).castSucc - f (Fin.last (n + 1))| := abs_sub_le .. 
          _ ≤ (n : ℝ) * B + B := add_le_add (hsmall i _) hlast
          _ = _ := by push_cast; ring
      intro i j
      refine Fin.lastCases (fun j => ?_) (fun i j => ?_) i j
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [sub_self, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg _) hB
        · rw [abs_sub_comm]
          exact hsplit j
      · refine Fin.lastCases (hsplit i) (fun j => ?_) j
        exact (hsmall i j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hB)

theorem pathCoordinates : DiamSpec.pathCoordinatesStatement := by
  intro N k d F V W b Λ T D s n a hT hs ha hrel
  let J := DiamSpec.comparisonWindow W s ∘ a
  change ∀ i j, 0 < (J i).length ∧
    |(J j).length / (J i).length| ≤ 2 ∧
    |((J j).v - (J i).v) / (J i).length| ≤ (n : ℝ) * D
  let p : Fin (n + 1) → ℝ := fun i => (a i).2
  let f : Fin (n + 1) → ℝ := fun i => p i * position W (a i).1
  have hp (i) : 0 < p i := hT.trans_le (ha i).2.1
  have hl (i) : (J i).length = (W.length * p i) / s := by
    change W.length / (s / p i) = _
    rw [div_div_eq_mul_div]
  have hv (i) : (J i).v = (W.length * f i) / s := by
    change W.left (a i).1 / (s / p i) = _
    rw [div_div_eq_mul_div]
    congr 1
    dsimp [f, position]
    field_simp [W.length_pos.ne']
  have hd : ∀ i j, |f j - f i| ≤ (n : ℝ) * (D * T) := by
    cases n with
    | zero =>
        intro i j
        simp [show i = j from Fin.eq_of_val_eq (by have := i.isLt; have := j.isLt; omega)]
    | succ n =>
        have hadd (i : Fin (n + 1)) : |f i.castSucc - f i.succ| ≤ D * T := by
          obtain ⟨_, _, _, _, hh, _⟩ := hrel i
          exact hh
        exact fun i j => path_dist f ((abs_nonneg _).trans (hadd 0)) hadd j i
  intro i j
  refine ⟨by rw [hl]; exact div_pos (mul_pos W.length_pos (hp i)) hs, ?_, ?_⟩
  · rw [hl, hl, show (W.length * p j / s) / (W.length * p i / s) = p j / p i by
      field_simp [hs.ne', W.length_pos.ne', (hp i).ne']]
    rw [abs_of_pos (div_pos (hp j) (hp i)), div_le_iff₀ (hp i)]
    exact (ha j).2.2.le.trans (mul_le_mul_of_nonneg_left (ha i).2.1 (by norm_num))
  · rw [hv, hv, hl, show (W.length * f j / s - W.length * f i / s) /
      (W.length * p i / s) = (f j - f i) / p i by
      field_simp [hs.ne', W.length_pos.ne', (hp i).ne']]
    rw [abs_div, abs_of_pos (hp i), div_le_iff₀ (hp i)]
    have hnonneg : 0 ≤ (n : ℝ) * D := by
      have hh := (abs_nonneg _).trans (hd i j)
      rw [← mul_assoc] at hh
      exact nonneg_of_mul_nonneg_left hh hT
    exact (hd i j).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (ha i).2.1 hnonneg)

theorem rescaledSide : DiamSpec.rescaledSideStatement := by
  intro N k F V W s a c hs ha hc
  have ha' : 0 < (a.2 : ℝ) := by exact_mod_cast ha
  have hc' : 0 < (c.2 : ℝ) := by exact_mod_cast hc
  dsimp [DiamSpec.comparisonWindow, window, ShortInterval.divide]
  repeat' apply And.intro
  all_goals rw [div_div_eq_mul_div]; field_simp [hs.ne', ha'.ne', hc'.ne']

open Polynomial

private def weight (F : FilteredLieGroup N k) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (i : Fin d) : ℕ := (weight_exists (F := F) (b := b) i).choose

private theorem weight_spec (i : Fin d) : HasWeight F b i (weight F b i) :=
  (weight_exists (F := F) (b := b) i).choose_spec

private theorem mem_basis_layer (i : Fin d) (m : ℕ) :
    b i ∈ F.lieLayer m ↔ m ≤ weight F b i := by
  have hw := weight_spec (F := F) (b := b) i
  constructor
  · intro hm
    by_contra! hn
    exact hw.2 (F.decreasing hn hm)
  · exact fun hm => F.decreasing hm hw.1

private theorem repr_zero_of_layer {x : N.Algebra} {m : ℕ} {i : Fin d}
    (hb : ChartSpec.RespectsFiltration b F) (hx : x ∈ F.lieLayer m)
    (hi : weight F b i < m) : b.repr x i = 0 := by
  obtain ⟨s, hs⟩ := hb m
  by_contra h
  have hsub := (b.mem_span_image).1 (show x ∈ Submodule.span ℝ (b '' s) from by rw [hs] at hx; exact hx)
  have hsi := hsub (show i ∈ (b.repr x).support from Finsupp.mem_support_iff.mpr h)
  have hm : b i ∈ F.lieLayer m := by
    rw [hs]
    exact Submodule.subset_span ⟨i, hsi, rfl⟩
  exact (not_le_of_gt hi) ((mem_basis_layer i m).1 hm)

private theorem fromCoords_mem_layer {m : ℕ} {a : Fin d → ℝ}
    (hb : ChartSpec.RespectsFiltration b F)
    (h : ∀ i, weight F b i < m → a i = 0) :
    b.equivFun.symm a ∈ F.lieLayer m := by
  obtain ⟨s, hs⟩ := hb m
  rw [hs]
  apply b.mem_span_image.2
  intro i hi
  have hir : b.repr (b.equivFun.symm a) i = a i := by
    change b.equivFun (b.equivFun.symm a) i = a i
    rw [LinearEquiv.apply_symm_apply]
  have ham : m ≤ weight F b i := by
    by_contra! hh
    exact (Finsupp.mem_support_iff.mp hi) (hir.trans (h i hh))
  have hbi : b i ∈ Submodule.span ℝ (b '' s) := by
    rw [← SetLike.mem_coe, ← hs]
    exact (mem_basis_layer i m).2 ham
  apply (b.mem_span_image.1 hbi)
  simp

private def AffinePoly (p : Polynomial ℝ) (a β : ℝ) : Polynomial ℝ :=
  (p.taylor β).comp (C a * X)

private theorem eval_affinePoly (p : Polynomial ℝ) (a β t : ℝ) :
    (AffinePoly p a β).eval t = p.eval (a * t + β) := by
  simp [AffinePoly, eval_comp, taylor_eval]

private theorem natDegree_affinePoly (p : Polynomial ℝ) (a β : ℝ) :
    (AffinePoly p a β).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.2
  intro m hm
  have hm' : (p.taylor β).natDegree < m := by simpa using hm
  simp [AffinePoly, coeff_eq_zero_of_natDegree_lt hm']

private theorem eval_ofFn (c : Fin (k + 1) → ℝ) (t : ℝ) :
    (ofFn (k + 1) c).eval t = ∑ m : Fin (k + 1), t ^ (m : ℕ) * c m := by
  simp [ofFn_eq_sum_monomial, eval_finsetSum, mul_comm]

private theorem eval_eq_sum {p : Polynomial ℝ} (hp : p.natDegree ≤ k) (t : ℝ) :
    p.eval t = ∑ m : Fin (k + 1), t ^ (m : ℕ) * p.coeff m := by
  have h := ofFn_comp_toFn_eq_id_of_natDegree_lt (p := p) (n := k + 1) (by omega)
  conv_lhs => rw [← h]
  exact eval_ofFn (fun m : Fin (k + 1) => p.coeff m) t

private theorem diameter_polys {I : ShortInterval} {D : ℝ} {E : ℝ → N.G}
    (he : HasDiameter F b I D E) :
    ∃ p : Fin d → Polynomial ℝ,
      (∀ i t, b.repr (N.log (E t)) i = (p i).eval ((t - I.v) / I.length)) ∧
      (∀ i, (p i).natDegree ≤ weight F b i) ∧
      (∀ i m, m ≤ weight F b i →
        |(p i).coeff m| ≤ D ^ ((k + 1) * weight F b i - m)) := by
  obtain ⟨hb, hI, hD, ha, c, hc, hbound⟩ := he
  refine ⟨fun i => ofFn (k + 1) (fun m => b.repr (c m) i), ?_, ?_, ?_⟩
  · intro i t
    simp only [eval_ofFn, hc, map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul]
  · intro i
    apply natDegree_le_iff_coeff_eq_zero.2
    intro m hm
    by_cases hn : m < k + 1
    · rw [ofFn_coeff_eq_val_of_lt _ hn]
      exact (hbound i _ (weight_spec i) ⟨m, hn⟩).2 hm
    · exact ofFn_coeff_eq_zero_of_ge _ (by omega)
  · intro i m hm
    have hj := weight_le (weight_spec (F := F) (b := b) i)
    have hn : m < k + 1 := by omega
    rw [ofFn_coeff_eq_val_of_lt _ hn]
    exact (hbound i _ (weight_spec i) ⟨m, hn⟩).1 hm

private theorem diameter_of_polys {I : ShortInterval} {D : ℝ} {E : ℝ → N.G}
    (hb : ChartSpec.RespectsFiltration b F) (hI : 0 < I.length) (hD : 2 ≤ D)
    (p : Fin d → Polynomial ℝ)
    (heval : ∀ i t, b.repr (N.log (E t)) i = (p i).eval ((t - I.v) / I.length))
    (hdeg : ∀ i, (p i).natDegree ≤ weight F b i)
    (hbound : ∀ i m, m ≤ weight F b i →
        |(p i).coeff m| ≤ D ^ ((k + 1) * weight F b i - m)) :
    HasDiameter F b I D E := by
  let q := fun i => AffinePoly (p i) (I.length)⁻¹ (-I.v / I.length)
  have hq i : (q i).natDegree ≤ weight F b i := (natDegree_affinePoly ..).trans (hdeg i)
  have hw (i : Fin d) : weight F b i ≤ k := weight_le (weight_spec i)
  have hrepr (a : Fin d → ℝ) (i : Fin d) : b.repr (b.equivFun.symm a) i = a i := by
    change b.equivFun (b.equivFun.symm a) i = a i
    rw [LinearEquiv.apply_symm_apply]
  have had : F.IsAdapted E := by
    refine ⟨⟨fun m => b.equivFun.symm (fun i => (q i).coeff m), fun m => ?_⟩, ?_⟩
    · exact fromCoords_mem_layer hb fun i hm => coeff_eq_zero_of_natDegree_lt ((hq i).trans_lt hm)
    · funext t
      rw [FilteredLieGroup.AdaptedPolynomial.eval, ← (Bch.diffeomorphism N).2.1 (E t)]
      congr 1
      apply b.ext_elem
      intro i
      simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
        smul_eq_mul, hrepr]
      rw [heval, ← eval_eq_sum ((hq i).trans (hw i)), eval_affinePoly]
      congr 1
      rw [inv_mul_eq_div, neg_div, ← sub_eq_add_neg, sub_div]
  refine ⟨hb, hI, hD, had, fun m => b.equivFun.symm (fun i => (p i).coeff m), ?_, ?_⟩
  · intro t
    apply b.ext_elem
    intro i
    simp only [heval, map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul, hrepr]
    exact eval_eq_sum ((hdeg i).trans (hw i)) _
  · intro i j hj m
    have hj' : j = weight F b i := by
      apply le_antisymm ((mem_basis_layer i j).1 hj.1)
      by_contra! h
      exact hj.2 ((mem_basis_layer i (j + 1)).2 h)
    subst j
    rw [hrepr]
    exact ⟨hbound i m, fun hm => coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_lt hm)⟩

private theorem amplify {D A C : ℝ} {e : ℕ} (hD : 0 ≤ D) (hA : 1 ≤ A)
    (hC : C ≤ A) (he : 0 < e) : C * D ^ e ≤ (A * D) ^ e := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hD _)
  exact hC.trans (by simpa using pow_le_pow_right₀ hA (show 1 ≤ e by omega))

private theorem exponent_pos (i : Fin d) (hm : m ≤ weight F b i) :
    0 < (k + 1) * weight F b i - m := by
  have hp := weight_pos (weight_spec (F := F) (b := b) i)
  have hk := weight_le (weight_spec (F := F) (b := b) i)
  have := Nat.mul_pos (show 0 < k by omega) hp
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem affine_coeff_formula {p : Polynomial ℝ} {j : ℕ} (hp : p.natDegree ≤ j)
    (a β : ℝ) (m : ℕ) :
    (AffinePoly p a β).coeff m =
      ∑ n ∈ Finset.range (j + 1), p.coeff n * β ^ (n - m) * (n.choose m : ℝ) * a ^ m := by
  rw [AffinePoly, comp_C_mul_X_coeff]
  conv_lhs =>
    rw [p.as_sum_range' (j + 1) (by omega)]
  simp only [map_sum, finsetSum_coeff, taylor_monomial, coeff_C_mul, coeff_X_add_C_pow,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem affine_coeff_bound {p : Polynomial ℝ} {j k : ℕ}
    (hdeg : p.natDegree ≤ j) (hj : j ≤ k) {A D a β : ℝ} (hA : 2 ≤ A) (hD : 2 ≤ D)
    (ha : |a| ≤ A) (hβ : |β| ≤ A * D)
    (hp : ∀ n ≤ j, |p.coeff n| ≤ D ^ ((k + 1) * j - n)) (m : ℕ) (hm : m ≤ j) :
    |(AffinePoly p a β).coeff m| ≤ A ^ (3 * k + 1) * D ^ ((k + 1) * j - m) := by
  let e := (k + 1) * j - m
  have hA0 : 0 ≤ A := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hterm (n : ℕ) (hn : n ∈ Finset.range (j + 1)) :
      |p.coeff n * β ^ (n - m) * (n.choose m : ℝ) * a ^ m| ≤ A ^ (2 * k) * D ^ e := by
    have hn' : n ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    by_cases hmn : m ≤ n
    · have hchoose : (n.choose m : ℝ) ≤ A ^ n :=
        (by exact_mod_cast Nat.choose_le_two_pow n m : (n.choose m : ℝ) ≤ (2 : ℝ) ^ n).trans
          (pow_le_pow_left₀ (by norm_num) hA _)
      simp only [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (n.choose m) : 0 ≤ (n.choose m : ℝ))]
      calc
        _ ≤ D ^ ((k + 1) * j - n) * (A * D) ^ (n - m) * A ^ n * A ^ m := by
          exact mul_le_mul (mul_le_mul (mul_le_mul (hp n hn')
            (pow_le_pow_left₀ (abs_nonneg _) hβ _) (pow_nonneg (abs_nonneg _) _) (by positivity))
              hchoose (Nat.cast_nonneg _) (by positivity))
            (pow_le_pow_left₀ (abs_nonneg _) ha _) (pow_nonneg (abs_nonneg _) _) (by positivity)
        _ = A ^ (2 * n) * D ^ e := by
          have hjk : j ≤ (k + 1) * j := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [mul_pow, show 2 * n = (n - m) + n + m by omega, pow_add, pow_add,
            show e = ((k + 1) * j - n) + (n - m) by dsimp [e]; omega, pow_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith) (by omega)) (pow_nonneg hD0 _)
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul, abs_zero]
      positivity
  rw [affine_coeff_formula hdeg]
  calc
    _ ≤ ∑ n ∈ Finset.range (j + 1), |p.coeff n * β ^ (n - m) * (n.choose m : ℝ) * a ^ m| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ (j + 1 : ℕ) • (A ^ (2 * k) * D ^ e) := by
      simpa only [Finset.card_range] using Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ _ := by
      rw [nsmul_eq_mul, show 3 * k + 1 = k + 1 + 2 * k by omega, pow_add, mul_assoc]
      gcongr
      exact (by exact_mod_cast
        (show j + 1 ≤ 2 ^ (k + 1) from (Nat.succ_le_succ hj).trans (Nat.lt_two_pow_self).le) :
        ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1)).trans
        (pow_le_pow_left₀ (by norm_num) hA _)

theorem diameterAffine : DiamSpec.diameterAffineStatement.{u,v} := by
  intro k d
  refine ⟨3 * k + 1, ?_⟩
  intro N F b A hA I J D a β E hE hJ ha hβ
  obtain ⟨p, hp, hdeg, hbound⟩ := diameter_polys hE
  let a' := a * J.length / I.length
  let β' := (a * J.v + β - I.v) / I.length
  have hA' : 1 ≤ A ^ (3 * k + 1) := one_le_pow₀ (by linarith)
  apply diameter_of_polys hE.1 hJ
    (hE.2.2.1.trans (le_mul_of_one_le_left (by linarith [hE.2.2.1]) hA'))
    (fun i => AffinePoly (p i) a' β')
  · intro i t
    rw [hp, eval_affinePoly]
    congr 1
    dsimp [a', β']
    field_simp [ne_of_gt hJ, ne_of_gt hE.2.1]; ring
  · intro i
    exact (natDegree_affinePoly ..).trans (hdeg i)
  · intro i m hm
    exact (affine_coeff_bound (hdeg i) (weight_le (weight_spec i)) hA hE.2.2.1
      ha hβ (hbound i) m hm).trans
      (amplify (by linarith [hE.2.2.1]) hA' le_rfl (exponent_pos i hm))

private theorem cutoff (F : FilteredLieGroup N k) : N.lowerCentral (k + 1) = ⊥ := by
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  have hl (n : ℕ) : ∀ x ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra n,
      x ∈ L.layer (n + 1) := by
    induction n with
    | zero =>
        intro x _
        rw [L.layer_one]
        trivial
    | succ n ih =>
        have hsub : (↑(LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra (n + 1)) :
            Submodule ℝ N.Algebra) ≤ (L.layer (n + 1 + 1)).toSubmodule := by
          rw [LieModule.lowerCentralSeries_succ]
          change (⁅(⊤ : LieIdeal ℝ N.Algebra), LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra n⁆ :
            LieSubmodule ℝ N.Algebra N.Algebra).toSubmodule ≤ (L.layer (n + 1 + 1)).toSubmodule
          rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
          apply Submodule.span_le.mpr
          rintro z ⟨x, _, y, hy, rfl⟩
          rw [Nat.add_comm (n + 1) 1]
          exact L.bracket_mem 1 (n + 1) (by rw [L.layer_one]; trivial) (ih y hy)
        exact fun x hx => hsub hx
  apply le_antisymm _ bot_le
  intro x hx
  change x ∈ LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra k at hx
  have h := hl k x hx
  rw [L.trivial _ (Nat.lt_succ_self k)] at h
  exact h

private theorem bracket_coord_zero (hb : ChartSpec.RespectsFiltration b F) (i j l : Fin d)
    (hl : weight F b l < weight F b i + weight F b j) : b.repr ⁅b i, b j⁆ l = 0 := by
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  apply repr_zero_of_layer hb _ hl
  rw [← (hL _).1]
  exact L.bracket_mem _ _ (by rw [← SetLike.mem_coe, (hL _).1]; exact (weight_spec i).1)
    (by rw [← SetLike.mem_coe, (hL _).1]; exact (weight_spec j).1)

private theorem coeff_product_bound {p q : Polynomial ℝ} {i j l k m : ℕ}
    {D U W : ℝ} (hD : 1 ≤ D) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hi : p.natDegree ≤ i) (hj : q.natDegree ≤ j)
    (hij : i + j ≤ l) (hl : l ≤ k) (hm : m ≤ l)
    (hp : ∀ n ≤ i, |p.coeff n| ≤ U * D ^ ((k + 1) * i - n))
    (hq : ∀ n ≤ j, |q.coeff n| ≤ W * D ^ ((k + 1) * j - n)) :
    |(p * q).coeff m| ≤ ((k + 1 : ℕ) : ℝ) * (U * W * D ^ ((k + 1) * l - m)) := by
  let B := U * W * D ^ ((k + 1) * l - m)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht (ab : ℕ × ℕ) (hab : ab ∈ Finset.antidiagonal m) :
      |p.coeff ab.1 * q.coeff ab.2| ≤ B := by
    have heq := Finset.mem_antidiagonal.mp hab
    by_cases ha : ab.1 ≤ i
    · by_cases hb : ab.2 ≤ j
      · have hii : i ≤ (k + 1) * i := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hjj : j ≤ (k + 1) * j := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hle : (k + 1) * (i + j) ≤ (k + 1) * l := Nat.mul_le_mul_left _ hij
        rw [Nat.mul_add] at hle
        rw [abs_mul]
        calc
          _ ≤ (U * D ^ ((k + 1) * i - ab.1)) * (W * D ^ ((k + 1) * j - ab.2)) :=
            mul_le_mul (hp _ ha) (hq _ hb) (abs_nonneg _) (by positivity)
          _ = U * W * D ^ (((k + 1) * i - ab.1) + ((k + 1) * j - ab.2)) := by rw [pow_add]; ring
          _ ≤ B := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by omega)) (by positivity)
      · rw [coeff_eq_zero_of_natDegree_lt (hj.trans_lt (lt_of_not_ge hb)), mul_zero, abs_zero]
        exact hB
    · rw [coeff_eq_zero_of_natDegree_lt (hi.trans_lt (lt_of_not_ge ha)), zero_mul, abs_zero]
      exact hB
  rw [coeff_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have h := Finset.sum_le_card_nsmul _ _ _ ht
  rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (hm.trans hl)) hB)

private abbrev Coeffs (d : ℕ) := Fin d → Polynomial ℝ

private def Weighted (F : FilteredLieGroup N k) (b : Module.Basis (Fin d) ℝ N.Algebra)
    (H D : ℝ) (c : ℕ) (p : Coeffs d) : Prop :=
  (∀ i, (p i).natDegree ≤ weight F b i) ∧
  ∀ i m, m ≤ weight F b i → |(p i).coeff m| ≤ H ^ c * D ^ ((k + 1) * weight F b i - m)

private theorem weighted_zero {H D : ℝ} (_hH : 0 ≤ H) (hD : 0 ≤ D) :
    Weighted F b H D 0 (fun _ => 0) := by
  constructor
  · simp
  · intro i m hm
    simp [pow_nonneg hD]

private theorem weighted_add {H D : ℝ} {c e : ℕ} {p q : Coeffs d}
    (hH : 2 ≤ H) (hD : 1 ≤ D)
    (hp : Weighted F b H D c p) (hq : Weighted F b H D e q) :
    Weighted F b H D (max c e + 1) (fun i => p i + q i) := by
  refine ⟨fun i => (natDegree_add_le ..).trans (max_le (hp.1 i) (hq.1 i)), ?_⟩
  intro i m hm
  rw [coeff_add]
  let V := D ^ ((k + 1) * weight F b i - m)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  calc
    _ ≤ |(p i).coeff m| + |(q i).coeff m| := abs_add_le ..
    _ ≤ H ^ (max c e) * V + H ^ (max c e) * V :=
      add_le_add ((hp.2 i m hm).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (le_max_left ..)) hV))
        ((hq.2 i m hm).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (le_max_right ..)) hV))
    _ = 2 * (H ^ (max c e) * V) := by ring
    _ ≤ _ := by rw [pow_succ, mul_comm (H ^ max c e) H, mul_assoc]; gcongr

private theorem weighted_scale {H D : ℝ} {c e : ℕ} {p : Coeffs d} {a : ℝ}
    (hH : 2 ≤ H) (_hD : 1 ≤ D) (ha : |a| ≤ H ^ e) (hp : Weighted F b H D c p) :
    Weighted F b H D (e + c) (fun i => C a * p i) := by
  refine ⟨fun i => (natDegree_C_mul_le ..).trans (hp.1 i), ?_⟩
  intro i m hm
  rw [coeff_C_mul, abs_mul, pow_add, mul_assoc]
  exact mul_le_mul ha (hp.2 i m hm) (abs_nonneg _) (by positivity)

private def bracketCoeffs (b : Module.Basis (Fin d) ℝ N.Algebra) (p q : Coeffs d) : Coeffs d :=
  fun l => ∑ i, ∑ j, C (b.repr ⁅b i, b j⁆ l) * (p i * q j)

private theorem weighted_bracket {H D : ℝ} {c e : ℕ} {p q : Coeffs d}
    (hb : ChartSpec.RespectsFiltration b F) (hH : 2 ≤ H) (hD : 1 ≤ D)
    (hstruct : ∀ i j l, |b.repr ⁅b i, b j⁆ l| ≤ H)
    (hp : Weighted F b H D c p) (hq : Weighted F b H D e q) :
    Weighted F b H D (c + e + 1 + d * d * (k + 1)) (bracketCoeffs b p q) := by
  have hsum (i j l : Fin d) : weight F b i + weight F b j ≤ weight F b l ∨
      b.repr ⁅b i, b j⁆ l = 0 := by
    by_cases h : weight F b i + weight F b j ≤ weight F b l
    · exact Or.inl h
    · exact Or.inr (bracket_coord_zero hb i j l (lt_of_not_ge h))
  have hzero (l : Fin d) (m : ℕ) (hm : weight F b l < m) :
      (bracketCoeffs b p q l).coeff m = 0 := by
    simp only [bracketCoeffs, finsetSum_coeff, coeff_C_mul]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rcases hsum i j l with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (((natDegree_mul_le ..).trans
        ((add_le_add (hp.1 i) (hq.1 j)).trans h)).trans_lt hm), mul_zero]
    · rw [h, zero_mul]
  refine ⟨fun i => natDegree_le_iff_coeff_eq_zero.2 (hzero i), ?_⟩
  intro l m hm
  let V := D ^ ((k + 1) * weight F b l - m)
  let U : ℝ := H ^ (c + e + 1) * V
  have hU : 0 ≤ U := by dsimp [U, V]; positivity
  have ht (i j : Fin d) :
      |b.repr ⁅b i, b j⁆ l * (p i * q j).coeff m| ≤ ((k + 1 : ℕ) : ℝ) * U := by
    rcases hsum i j l with h | h
    · rw [abs_mul]
      have hc := coeff_product_bound (k := k) hD (pow_nonneg (by linarith : 0 ≤ H) c)
        (pow_nonneg (by linarith : 0 ≤ H) e) (hp.1 i) (hq.1 j) h
        (weight_le (weight_spec l)) hm (hp.2 i) (hq.2 j)
      calc
        _ ≤ H * (((k + 1 : ℕ) : ℝ) * (H ^ c * H ^ e * V)) :=
          mul_le_mul (hstruct i j l) hc (abs_nonneg _) (by linarith)
        _ = _ := by dsimp [U]; rw [pow_succ, pow_add]; ring
    · rw [h, zero_mul, abs_zero]; positivity
  have hinner (i : Fin d) :
      |∑ j, b.repr ⁅b i, b j⁆ l * (p i * q j).coeff m| ≤ (d : ℝ) * (((k + 1 : ℕ) : ℝ) * U) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => ht i j)
  simp only [bracketCoeffs, finsetSum_coeff, coeff_C_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have houter := Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => hinner i)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at houter
  refine houter.trans ?_
  let L := d * d * (k + 1)
  have hl : (L : ℝ) ≤ H ^ L := by
    exact (by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le : (L : ℝ) ≤ (2 : ℝ) ^ L).trans
      (pow_le_pow_left₀ (by norm_num) hH _)
  calc
    _ = (L : ℝ) * U := by dsimp [L]; push_cast; ring
    _ ≤ H ^ L * U := mul_le_mul_of_nonneg_right hl hU
    _ = _ := by dsimp [U, L, V]; rw [pow_add]; ring

private theorem eval_bracketCoeffs (b : Module.Basis (Fin d) ℝ N.Algebra)
    (p q : Coeffs d) (x y : N.Algebra) (t : ℝ)
    (hp : ∀ i, (p i).eval t = b.repr x i) (hq : ∀ i, (q i).eval t = b.repr y i) (l : Fin d) :
    (bracketCoeffs b p q l).eval t = b.repr ⁅x, y⁆ l := by
  have hsum : ⁅x, y⁆ = ∑ i, ∑ j, (b.repr x i * b.repr y j) • ⁅b i, b j⁆ := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [sum_lie_sum, smul_lie, lie_smul, smul_smul, mul_comm]
  simp only [bracketCoeffs, eval_finsetSum, eval_mul, eval_C, hp, hq, hsum, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def BoundedOperation (k d : ℕ)
    (f : ∀ N : NilpotentLieGroup.{u,v}, N.Algebra → N.Algebra → N.Algebra) : Prop :=
  ∃ c : ℕ, ∀ (N : NilpotentLieGroup.{u,v}) (F : FilteredLieGroup N k)
    (b : Module.Basis (Fin d) ℝ N.Algebra) (H D : ℝ),
    ChartSpec.RespectsFiltration b F → 2 ≤ H → 1 ≤ D →
    (∀ i j l, |b.repr ⁅b i, b j⁆ l| ≤ H) →
    ∀ p q : Coeffs d, Weighted F b H D 0 p → Weighted F b H D 0 q →
    ∃ r : Coeffs d, Weighted F b H D c r ∧
      ∀ (x y : N.Algebra) (t : ℝ),
        (∀ i, (p i).eval t = b.repr x i) → (∀ i, (q i).eval t = b.repr y i) →
        ∀ i, (r i).eval t = b.repr (f N x y) i

private theorem BoundedOperation.zero : BoundedOperation.{u,v} k d (fun _ _ _ => 0) := by
  refine ⟨0, ?_⟩
  intro N F b H D hb hH hD hstruct p q hp hq
  exact ⟨fun _ => 0, weighted_zero (by linarith) (by linarith), by simp⟩

private theorem BoundedOperation.left : BoundedOperation.{u,v} k d (fun _ x _ => x) := by
  refine ⟨0, ?_⟩
  intro N F b H D hb hH hD hstruct p q hp hq
  exact ⟨p, hp, fun _ _ _ hp _ => hp⟩

private theorem BoundedOperation.right : BoundedOperation.{u,v} k d (fun _ _ y => y) := by
  refine ⟨0, ?_⟩
  intro N F b H D hb hH hD hstruct p q hp hq
  exact ⟨q, hq, fun _ _ _ _ hq => hq⟩

private theorem BoundedOperation.add
    {f g : ∀ N : NilpotentLieGroup.{u,v}, N.Algebra → N.Algebra → N.Algebra}
    (hf : BoundedOperation k d f) (hg : BoundedOperation k d g) :
    BoundedOperation k d (fun N x y => f N x y + g N x y) := by
  obtain ⟨c, hf⟩ := hf
  obtain ⟨e, hg⟩ := hg
  refine ⟨max c e + 1, ?_⟩
  intro N F b H D hb hH hD hstruct p q hp hq
  obtain ⟨r, hr, hr'⟩ := hf N F b H D hb hH hD hstruct p q hp hq
  obtain ⟨s, hs, hs'⟩ := hg N F b H D hb hH hD hstruct p q hp hq
  refine ⟨fun i => r i + s i, weighted_add hH hD hr hs, ?_⟩
  intro x y t hx hy i
  simp [hr' x y t hx hy, hs' x y t hx hy]

private theorem BoundedOperation.scale
    {f : ∀ N : NilpotentLieGroup.{u,v}, N.Algebra → N.Algebra → N.Algebra}
    (hf : BoundedOperation k d f) (a : ℝ) :
    BoundedOperation k d (fun N x y => a • f N x y) := by
  obtain ⟨c, hf⟩ := hf
  obtain ⟨m, hm⟩ := exists_nat_gt |a|
  refine ⟨m + c, ?_⟩
  intro N F b H D hb hH hD hstruct p q hp hq
  obtain ⟨r, hr, hr'⟩ := hf N F b H D hb hH hD hstruct p q hp hq
  have hpow : |a| ≤ H ^ m :=
    hm.le.trans ((show (m : ℝ) ≤ (2 : ℝ) ^ m by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le).trans (pow_le_pow_left₀ (by norm_num) hH _))
  refine ⟨fun i => C a * r i, weighted_scale hH hD hpow hr, ?_⟩
  intro x y t hx hy i
  simp [hr' x y t hx hy]

private theorem BoundedOperation.bracket
    {f g : ∀ N : NilpotentLieGroup.{u,v}, N.Algebra → N.Algebra → N.Algebra}
    (hf : BoundedOperation k d f) (hg : BoundedOperation k d g) :
    BoundedOperation k d (fun N x y => ⁅f N x y, g N x y⁆) := by
  obtain ⟨c, hf⟩ := hf
  obtain ⟨e, hg⟩ := hg
  refine ⟨c + e + 1 + d * d * (k + 1), ?_⟩
  intro N F b H D hb hH hD hstruct p q hp hq
  obtain ⟨r, hr, hr'⟩ := hf N F b H D hb hH hD hstruct p q hp hq
  obtain ⟨s, hs, hs'⟩ := hg N F b H D hb hH hD hstruct p q hp hq
  exact ⟨bracketCoeffs b r s, weighted_bracket hb hH hD hstruct hr hs,
    fun x y t hx hy => eval_bracketCoeffs b r s _ _ t (hr' x y t hx hy) (hs' x y t hx hy)⟩

open LieAlgebrasAndRepresentations LieAlgebrasAndRepresentations.NilpotentBCH
open scoped LocalUniformity.BchPolynomialSpec

private theorem bounded_word (a : Word (FormalBCH.Two ℚ)) :
    BoundedOperation.{u,v} k d (fun _ x y => a.eval (k := ℚ) (inputMap x y)) := by
  induction a with
  | letter p =>
      change BoundedOperation k d (fun N x y => (p 0 : ℝ) • x + (p 1 : ℝ) • y)
      exact (BoundedOperation.left.scale _).add (BoundedOperation.right.scale _)
  | bracket a b ha hb =>
      exact ha.bracket hb

private theorem bounded_bch_poly (P : NilpotentBCH.Polynomial ℚ (FormalBCH.Two ℚ)) :
    BoundedOperation.{u,v} k d (fun _ x y => P.eval (inputMap x y)) := by
  induction P with
  | nil => exact BoundedOperation.zero
  | cons a P ih =>
      exact ((bounded_word a.2).scale (a.1 : ℝ)).add ih

theorem diameterMul : DiamSpec.diameterMulStatement.{u,v} := by
  intro k d
  obtain ⟨c, h⟩ := bounded_bch_poly (k := k) (d := d) (BchPolynomialSpec.polynomialValue k)
  refine ⟨c, ?_⟩
  intro N F b H hH hstruct I D E E' hE hE'
  obtain ⟨p, hp, hpdeg, hpbound⟩ := diameter_polys hE
  obtain ⟨q, hq, hqdeg, hqbound⟩ := diameter_polys hE'
  have hD := hE.2.2.1
  have hD' : 1 ≤ D := by linarith
  have hH' : 1 ≤ H ^ c := one_le_pow₀ (by linarith)
  obtain ⟨r, hr, heval⟩ := h N F b H D hE.1 hH hD' hstruct p q
    ⟨hpdeg, by simpa using hpbound⟩ ⟨hqdeg, by simpa using hqbound⟩
  refine diameter_of_polys hE.1 hE.2.1
    (hD.trans (le_mul_of_one_le_left (by linarith) hH')) r ?_ hr.1 ?_
  · intro i t
    rw [Bch.coordinateLaw N k (cutoff F)]
    exact (heval _ _ _ (fun i => (hp i t).symm) (fun i => (hq i t).symm) i).symm
  · intro i m hm
    exact (hr.2 i m hm).trans (amplify (by linarith) hH' le_rfl (exponent_pos i hm))

theorem fixedOperations : DiamSpec.fixedOperationsStatement.{u,v} := by
  intro k d
  obtain ⟨cMul, hMul⟩ := diameterMul (k := k) (d := d)
  obtain ⟨cAffine, hAffine⟩ := diameterAffine (k := k) (d := d)
  let c := max cMul cAffine
  refine ⟨c, ?_⟩
  intro N F b H D hH hstruct n I E hE
  have hH' : 1 ≤ H := by linarith
  have enlarge {i j : ℕ} {I : ShortInterval} {E : ℝ → N.G} (hij : i ≤ j)
      (h : HasDiameter F b I (H ^ i * D) E) : HasDiameter F b I (H ^ j * D) E := by
    have hD : 0 ≤ D := by
      have hp : 0 < H ^ i := pow_pos (by linarith) _
      exact nonneg_of_mul_nonneg_left (by linarith [h.2.2.1]) hp
    exact diameter_mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH' hij) hD) h
  induction hE with
  | input h =>
      simpa using h
  | @inv n I E h ih =>
      exact enlarge (Nat.mul_le_mul_left c (Nat.le_succ n)) (diameterInv I _ _ ih)
  | @mul n m I E E' hl hr il ir =>
      have il' := enlarge (Nat.mul_le_mul_left c (Nat.le_add_right n m)) il
      have ir' := enlarge (Nat.mul_le_mul_left c (Nat.le_add_left m n)) ir
      have h := hMul N F b H hH hstruct I _ E E' il' ir'
      rw [← mul_assoc, ← pow_add] at h
      apply enlarge _ h
      have hc : cMul ≤ c := le_max_left ..
      simp only [Nat.mul_add, Nat.mul_one]
      omega
  | @affine n I J E a β h hJ ha hβ ih =>
      have hD : 0 ≤ D := by
        have hp : 0 < H ^ (c * n) := pow_pos (by linarith) _
        exact nonneg_of_mul_nonneg_left (by linarith [ih.2.2.1]) hp
      have hD' : D ≤ H ^ (c * n) * D := le_mul_of_one_le_left hD (one_le_pow₀ hH')
      have hβ' := hβ.trans (mul_le_mul_of_nonneg_left hD' (by linarith : 0 ≤ H))
      have hh := hAffine N F b H hH I J (H ^ (c * n) * D) a β E ih hJ ha hβ'
      rw [← mul_assoc, ← pow_add] at hh
      apply enlarge _ hh
      have hc : cAffine ≤ c := le_max_right ..
      simp only [Nat.mul_add, Nat.mul_one]
      omega

theorem dividedGap : DiamSpec.dividedGapStatement.{u,v,w} := by
  intro N k d F V W b Λ T D a c hT h
  obtain ⟨E, γ, hp, hq, hpos, _⟩ := h
  let p : ℝ := a.2
  let q : ℝ := c.2
  have hp' : T ≤ p := hp.2.1
  have hq' : T ≤ q := hq.2.1
  have hp0 : 0 < p := hT.trans_le hp'
  have hq0 : 0 < q := hT.trans_le hq'
  change |p * (W.left a.1 / W.length) - q * (W.left c.1 / W.length)| ≤ D * T at hpos
  change |W.left a.1 / q - W.left c.1 / p| ≤ D * W.length / T
  have hident : W.left a.1 / q - W.left c.1 / p =
      (p * (W.left a.1 / W.length) - q * (W.left c.1 / W.length)) * (W.length / (p * q)) := by
    field_simp [hp0.ne', hq0.ne', W.length_pos.ne']
  rw [hident, abs_mul, abs_of_pos (div_pos W.length_pos (mul_pos hp0 hq0))]
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hpos) hT
  calc
    _ ≤ D * T * (W.length / (p * q)) :=
      mul_le_mul_of_nonneg_right hpos (div_nonneg W.length_pos.le (mul_nonneg hp0.le hq0.le))
    _ = D * W.length * (T / (p * q)) := by ring
    _ ≤ _ := by
      rw [div_eq_mul_inv (D * W.length)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hD W.length_pos.le)
      rw [div_le_iff₀ (mul_pos hp0 hq0), inv_mul_eq_div, le_div_iff₀ hT]
      exact mul_le_mul hp' hq' hT.le hp0.le

theorem abs_le_of_rationalEntryHeightAtMost {x H : ℝ} (h : RationalEntryHeightAtMost x H) :
    |x| ≤ H := by
  obtain ⟨r, rfl, hr⟩ := h
  have hden : 1 ≤ (r.den : ℝ) := by exact_mod_cast r.den_pos
  rw [Rat.cast_def, abs_div, abs_of_nonneg (show 0 ≤ (r.den : ℝ) from Nat.cast_nonneg _), ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (div_le_self (Nat.cast_nonneg _) hden).trans
    ((by exact_mod_cast le_max_left r.num.natAbs r.den : (r.num.natAbs : ℝ) ≤
      (rationalHeight r : ℝ)).trans hr)

theorem fixedOperations_controlledModel (k d : ℕ) :
    ∃ c : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      (Λ : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra) (H D : ℝ),
      GridDSpec.ControlledModel X Λ b H →
      ∀ n I E, DiamSpec.ErrorConstruction X.toFilteredLieGroup b H D n I E →
        HasDiameter X.toFilteredLieGroup b I (H ^ (c * n) * D) E := by
  obtain ⟨c, hc⟩ := fixedOperations (k := k) (d := d)
  refine ⟨c, ?_⟩
  intro N X Λ b H D h n I E hE
  exact hc N X.toFilteredLieGroup b H D h.1
    (fun i j l => abs_le_of_rationalEntryHeightAtMost (h.2.2.2.2.1 i j l)) n I E hE

/-- A side error can be evaluated on any member window of the path in the common
argument. The structural loss is independent of the common dilation. -/
theorem diameter_on_comparison_path (k d : ℕ) :
    ∃ c : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} {F : FilteredLieGroup N k} {V : Type w}
      (W : WindowFamily F V) (b : Module.Basis (Fin d) ℝ N.Algebra)
      (Λ : Subgroup N.G) (T D s : ℝ) (n : ℕ) (a : Fin (n + 1) → V × ℕ),
      0 < T → 0 < s → (∀ i, GridDSpec.PrimeInBand T (a i).2) →
      (∀ i : Fin n, Related W b Λ T D (a i.castSucc) (a i.succ)) →
      ∀ i i' j E,
        HasDiameter F b ((window W (a i).1).divide ((a i').2 : ℝ)) D E →
        HasDiameter F b (DiamSpec.comparisonWindow W s (a j)) ((max 2 (n : ℝ)) ^ c * D)
          (fun t => E (s / (((a i).2 : ℝ) * ((a i').2 : ℝ)) * t)) := by
  obtain ⟨c, hc⟩ := diameterAffine (k := k) (d := d)
  refine ⟨c, ?_⟩
  intro N F V W b Λ T D s n a hT hs ha hpath i i' j E hE
  let A := max 2 (n : ℝ)
  let J := DiamSpec.comparisonWindow W s ∘ a
  let I := (window W (a i).1).divide ((a i').2 : ℝ)
  let r := s / (((a i).2 : ℝ) * ((a i').2 : ℝ))
  have hr : r ≠ 0 := (div_pos hs (mul_pos (by exact_mod_cast (ha i).1.pos)
    (by exact_mod_cast (ha i').1.pos))).ne'
  obtain ⟨hiv, hil, _, _⟩ := rescaledSide W s (a i) (a i') hs (ha i).1.pos (ha i').1.pos
  change (J i).v * r = I.v at hiv
  change (J i).length * r = I.length at hil
  have hp := pathCoordinates W b Λ T D s n a hT hs ha hpath
  have hi := (hp i j).1
  have hj := (hp j j).1
  change 0 < (J i).length at hi
  change 0 < (J j).length at hj
  have hSlope : r * (J j).length / I.length = (J j).length / (J i).length := by
    rw [← hil]
    field_simp [hr, hi.ne']
  have hShift : (r * (J j).v + 0 - I.v) / I.length = ((J j).v - (J i).v) / (J i).length := by
    rw [← hiv, ← hil]
    field_simp [hr, hi.ne']
    ring
  have h := hc N F b A (le_max_left ..) I (J j) D r 0 E hE hj
    (by rw [hSlope]; exact (hp i j).2.1.trans (le_max_left ..))
    (by
      rw [hShift]
      exact (hp i j).2.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
        (by linarith [hE.2.2.1])))
  change HasDiameter F b (J j) (A ^ c * D) (fun t => E (r * t))
  simpa only [add_zero] using h

end
end LocalUniformity.Diam
