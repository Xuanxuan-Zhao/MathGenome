import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeForms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Box
import Mathlib.Algebra.Order.BigOperators.Expect

open scoped BigOperators

namespace LocalUniformity.Box

noncomputable section

abbrev cyclicExtend := BoxSpec.cyclicExtend

private theorem eq_of_cast_eq {m : ℕ} {a b : ℤ}
    (h : (a : ZMod m) = (b : ZMod m)) (hb : |b - a| < (m : ℤ)) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b m).mp h
  by_contra hn
  have hle := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr (Ne.symm hn))
  rw [Int.natAbs_natCast] at hle
  have hle' : (m : ℤ) ≤ |b - a| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  omega

private theorem interval_diameter (I : ShortInterval) {a b : ℤ}
    (ha : a ∈ I.integers) (hb : b ∈ I.integers) :
    |b - a| ≤ (I.integers.card : ℤ) := by
  have ha' := Finset.mem_Ioc.mp ha
  have hb' := Finset.mem_Ioc.mp hb
  have hends : ⌊I.v⌋ ≤ ⌊I.v + I.length⌋ := le_trans ha'.1.le ha'.2
  change |b - a| ≤ ((Finset.Ioc ⌊I.v⌋ ⌊I.v + I.length⌋).card : ℤ)
  rw [Int.card_Ioc_of_le _ _ hends, abs_le]
  omega

private theorem interval_cast_inj {m : ℕ} (I : ShortInterval)
    (hm : 2 * I.integers.card < m) :
    Set.InjOn (fun n : ℤ => (n : ZMod m)) I.integers := by
  intro a ha b hb hab
  apply eq_of_cast_eq hab
  have hd := interval_diameter I ha hb
  omega

private theorem cast_position {j m : ℕ} (x : ℤ) (h : Fin j → ℤ) (ω : CubeVertex j) :
    ((Cube.position x h ω : ℤ) : ZMod m) =
      Cube.position (x : ZMod m) (fun i => (h i : ZMod m)) ω := by
  simp [CubeSpec.position, Int.cast_sum]

theorem intervalCube_lift : BoxSpec.intervalCubeLiftStatement := by
  classical
  intro j m _ I hm x h hv
  choose v hmem hcast using hv
  let d (i : Fin j) := v {i} - v ∅
  have hbase : (v ∅ : ZMod m) = x := by simpa using hcast ∅
  have hshift (i : Fin j) : (d i : ZMod m) = h i := by
    have hs : (v {i} : ZMod m) = x + h i := by simpa using hcast {i}
    simp [d, hs, hbase]
  have hedge {i : Fin j} {ω : CubeVertex j} (hi : i ∉ ω) :
      v (insert i ω) - v ω = d i := by
    have hcast' : ((v (insert i ω) - v ω : ℤ) : ZMod m) = (d i : ZMod m) := by
      rw [Int.cast_sub, hcast, hcast, hshift]
      simp [CubeSpec.position, Finset.sum_insert hi]
    apply eq_of_cast_eq hcast'
    apply (abs_sub _ _).trans_lt
    have ha := interval_diameter I (hmem ω) (hmem (insert i ω))
    have hb := interval_diameter I (hmem ∅) (hmem {i})
    dsimp [d]
    omega
  have hpos (ω : CubeVertex j) : Cube.position (v ∅) d ω = v ω := by
    induction ω using Finset.induction_on with
    | empty => simp
    | insert i ω hi ih =>
      have he := hedge hi
      simp only [CubeSpec.position, Finset.sum_insert hi] at ih ⊢
      omega
  refine ⟨(v ∅, d), ⟨Cube.mem_intervalCubes.mpr fun ω => ?_, hbase, hshift⟩, ?_⟩
  · change Cube.position (v ∅) d ω ∈ I.integers
    rw [hpos]
    exact hmem ω
  · rintro ⟨y, k⟩ ⟨hc, hy, hk⟩
    have hv' := Cube.mem_intervalCubes.mp hc
    have hbase' : y = v ∅ := interval_cast_inj I hm (by simpa using hv' ∅) (hmem ∅)
      (hy.trans hbase.symm)
    refine Prod.ext hbase' (funext fun i => ?_)
    have he : y + k i = v {i} := by
      apply interval_cast_inj I hm (by simpa using hv' {i}) (hmem {i})
      have hs : (v {i} : ZMod m) = x + h i := by simpa using hcast {i}
      change ((y + k i : ℤ) : ZMod m) = (v {i} : ZMod m)
      change (y : ZMod m) = x at hy
      change ∀ i, (k i : ZMod m) = h i at hk
      rw [Int.cast_add, hy, hk, hs]
    dsimp [d]
    omega

private theorem cyclicExtend_apply {m : ℕ} {S : Finset ℤ} {f : ℤ → ℂ} {n : ℤ}
    (hinj : Set.InjOn (fun a : ℤ => (a : ZMod m)) S) (hn : n ∈ S) :
    cyclicExtend m S f (n : ZMod m) = f n := by
  classical
  change (∑ a ∈ S, if (a : ZMod m) = (n : ZMod m) then f a else 0) = f n
  rw [Finset.sum_eq_single_of_mem n hn]
  · simp
  · intro a ha hne
    have hne' : (a : ZMod m) ≠ (n : ZMod m) := fun h => hne (hinj ha hn h)
    simp [hne']

private theorem cyclicExtend_eq_zero {m : ℕ} {S : Finset ℤ} {y : ZMod m} (f : ℤ → ℂ)
    (hy : ¬ ∃ n ∈ S, (n : ZMod m) = y) :
    cyclicExtend m S f y = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro n hn
  have hne : (n : ZMod m) ≠ y := fun h => hy ⟨n, hn, h⟩
  simp [hne]

theorem intervalCube_transfer : BoxSpec.intervalCubeTransferStatement := by
  classical
  intro j m _ I f hm
  let T := (Finset.univ : Finset (ZMod m × (Fin j → ZMod m))).filter
    (fun c => ∀ ω : CubeVertex j, ∃ n ∈ I.integers, (n : ZMod m) = Cube.position c.1 c.2 ω)
  let g := fun ω => cyclicExtend m I.integers (f ω)
  let lift := fun c : ℤ × (Fin j → ℤ) => ((c.1 : ZMod m), fun i => (c.2 i : ZMod m))
  have hsum : (∑ c ∈ Cube.intervalCubes j I, Cube.cornerProduct f c.1 c.2) =
      ∑ c ∈ T, Cube.cornerProduct g c.1 c.2 := by
    apply Finset.sum_nbij lift
    · intro c hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ω => ?_⟩
      exact ⟨Cube.position c.1 c.2 ω, Cube.mem_intervalCubes.mp hc ω, cast_position _ _ _⟩
    · intro c hc d hd hcd
      have hh := (Finset.mem_filter.mp (show lift c ∈ T from by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ω => ?_⟩
        exact ⟨Cube.position c.1 c.2 ω, Cube.mem_intervalCubes.mp hc ω, cast_position _ _ _⟩)).2
      obtain ⟨e, _, he⟩ := intervalCube_lift I hm (lift c).1 (lift c).2 hh
      exact (he c ⟨hc, rfl, fun _ => rfl⟩).trans (he d
        ⟨hd, congrArg Prod.fst hcd.symm, fun i => congrFun (congrArg Prod.snd hcd.symm) i⟩).symm
    · intro c hc
      obtain ⟨d, ⟨hd, hx, hh⟩, _⟩ :=
        intervalCube_lift I hm c.1 c.2 (Finset.mem_filter.mp hc).2
      exact ⟨d, hd, Prod.ext hx (funext hh)⟩
    · intro c hc
      apply Finset.prod_congr rfl
      intro ω _
      congr 1
      change f ω (Cube.position c.1 c.2 ω) = g ω (Cube.position (lift c).1 (lift c).2 ω)
      change f ω (Cube.position c.1 c.2 ω) =
        g ω (Cube.position (c.1 : ZMod m) (fun i => (c.2 i : ZMod m)) ω)
      rw [← cast_position]
      exact (cyclicExtend_apply (interval_cast_inj I hm) (Cube.mem_intervalCubes.mp hc ω)).symm
  have hfilter : (∑ c : ZMod m × (Fin j → ZMod m), Cube.cornerProduct g c.1 c.2) =
      ∑ c ∈ T, Cube.cornerProduct g c.1 c.2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs with h
    · rfl
    · push Not at h
      obtain ⟨ω, hω⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ ω)
      simp [g, CubeSpec.conjugateAt, conjugate, cyclicExtend_eq_zero (f ω) (by simpa using hω)]
  change CubeSpec.groupCubeMean g =
    ((Cube.intervalCubes j I).card : ℂ) / (m : ℂ) ^ (j + 1) * Cube.intervalCubeMean I f
  simp only [CubeSpec.groupCubeMean, CubeSpec.intervalCubeMean, finiteAverage,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, ← pow_succ', hfilter, ← hsum]
  by_cases hcard : (Cube.intervalCubes j I).card = 0
  · simp [Finset.card_eq_zero.mp hcard]
  · have hc : ((Cube.intervalCubes j I).card : ℂ) ≠ 0 := by exact_mod_cast hcard
    push_cast
    rw [div_mul_div_comm, mul_comm ((m : ℂ) ^ (j + 1)), mul_div_mul_left _ _ hc]

section Rectangular

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

private def parityConj (s : Finset ι) (z : ℂ) : ℂ :=
  if Even s.card then z else star z

omit [Fintype ι] in
private theorem parityConj_insert {i : ι} {s : Finset ι} (hi : i ∉ s) (z : ℂ) :
    parityConj (insert i s) z = star (parityConj s z) := by
  by_cases he : Even s.card <;>
    simp [parityConj, Finset.card_insert_of_notMem hi, Nat.even_add_one, ← Nat.not_even_iff_odd, he]

private def select (s : Finset ι) (a b : ∀ i, A i) (i : ι) : A i :=
  if i ∈ s then a i else b i

private def rectangle (F : Finset ι → X → (∀ i, A i) → ℂ) : ℂ :=
  𝔼 c : X × ((∀ i, A i) × (∀ i, A i)),
    ∏ s : Finset ι, parityConj s (F s c.1 (select s c.2.1 c.2.2))

private def faceCopy (i : ι) (top : Bool) (F : Finset ι → X → (∀ i, A i) → ℂ) :=
  fun s => F (if top then insert i s else s.erase i)

private def drawSplit (i : ι) :
    X × ((∀ k, A k) × (∀ k, A k)) ≃
      (X × ((∀ k : {k // k ≠ i}, A k) × (∀ k : {k // k ≠ i}, A k))) × (A i × A i) where
  toFun c := ((c.1, (fun k => c.2.1 k, fun k => c.2.2 k)), (c.2.1 i, c.2.2 i))
  invFun c := (c.1.1, ((Equiv.piSplitAt i A).symm (c.2.1, c.1.2.1),
    (Equiv.piSplitAt i A).symm (c.2.2, c.1.2.2)))
  left_inv c := by
    change (c.1, ((Equiv.piSplitAt i A).symm ((Equiv.piSplitAt i A) c.2.1),
      (Equiv.piSplitAt i A).symm ((Equiv.piSplitAt i A) c.2.2))) = c
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv c := by
    have ha := (Equiv.piSplitAt i A).apply_symm_apply (c.2.1, c.1.2.1)
    have hb := (Equiv.piSplitAt i A).apply_symm_apply (c.2.2, c.1.2.2)
    refine Prod.ext ?_ ?_
    · refine Prod.ext rfl (Prod.ext ?_ ?_)
      · exact congrArg (fun p : A i × (∀ k : {k // k ≠ i}, A k) => p.2) ha
      · exact congrArg (fun p : A i × (∀ k : {k // k ≠ i}, A k) => p.2) hb
    · refine Prod.ext ?_ ?_
      · exact congrArg (fun p : A i × (∀ k : {k // k ≠ i}, A k) => p.1) ha
      · exact congrArg (fun p : A i × (∀ k : {k // k ≠ i}, A k) => p.1) hb

private def faceAverage (F : Finset ι → X → (∀ k, A k) → ℂ)
    (i : ι) (top : Bool)
    (c : X × ((∀ k : {k // k ≠ i}, A k) × (∀ k : {k // k ≠ i}, A k))) : ℂ :=
  𝔼 u : A i, ∏ s ∈ (Finset.univ : Finset (Finset ι)).filter (fun s => i ∉ s),
    parityConj s ((faceCopy i top F) s c.1
      ((Equiv.piSplitAt i A).symm
        (u, fun k => if (k : ι) ∈ s then c.2.1 k else c.2.2 k)))

omit [Fintype ι] [∀ i, Fintype (A i)] in
private theorem split_select (i : ι) (s : Finset ι) (a b : ∀ k, A k) :
    select s a b = (Equiv.piSplitAt i A).symm
      ((if i ∈ s then a i else b i), fun k => if (k : ι) ∈ s then a k else b k) := by
  apply (Equiv.piSplitAt i A).injective
  rw [Equiv.apply_symm_apply]
  rfl

private theorem rectangle_split (F : Finset ι → X → (∀ k, A k) → ℂ) (i : ι) :
    rectangle F = 𝔼 c, faceAverage F i false c * star (faceAverage F i true c) := by
  classical
  unfold rectangle
  calc
    _ = 𝔼 c, 𝔼 ab : A i × A i,
      ∏ s : Finset ι, parityConj s
        (F s ((drawSplit (X := X) (A := A) i).symm (c, ab)).1
          (select s ((drawSplit (X := X) (A := A) i).symm (c, ab)).2.1
            ((drawSplit (X := X) (A := A) i).symm (c, ab)).2.2)) := by
      rw [← Finset.expect_product' Finset.univ Finset.univ, Finset.univ_product_univ]
      apply Fintype.expect_equiv (drawSplit i)
      intro c
      rw [Equiv.symm_apply_apply]
    _ = _ := by
      apply Finset.expect_congr rfl
      intro c _
      let P := fun top (u : A i) =>
        ∏ s ∈ (Finset.univ : Finset (Finset ι)).filter (fun s => i ∉ s),
          parityConj s ((faceCopy i top F) s c.1
            ((Equiv.piSplitAt i A).symm
              (u, fun k => if (k : ι) ∈ s then c.2.1 k else c.2.2 k)))
      change _ = (𝔼 u, P false u) * star (𝔼 u, P true u)
      rw [show star (𝔼 u, P true u) = 𝔼 u, star (P true u) by
        exact map_expect (starRingEnd ℂ) _ _, Fintype.expect_mul_expect]
      rw [Finset.expect_comm]
      rw [← Finset.expect_product' Finset.univ Finset.univ, Finset.univ_product_univ]
      apply Finset.expect_congr rfl
      intro ab _
      let a := (Equiv.piSplitAt i A).symm (ab.1, c.2.1)
      let b := (Equiv.piSplitAt i A).symm (ab.2, c.2.2)
      change (∏ s : Finset ι, parityConj s (F s c.1 (select s a b))) =
        P false ab.2 * star (P true ab.1)
      rw [← Finset.prod_filter_not_mul_prod_filter Finset.univ
        (fun s : Finset ι => i ∈ s)]
      have ha := (Equiv.piSplitAt i A).apply_symm_apply (ab.1, c.2.1)
      have hb := (Equiv.piSplitAt i A).apply_symm_apply (ab.2, c.2.2)
      have hsplit (s : Finset ι) :
          select s a b = (Equiv.piSplitAt i A).symm
            ((if i ∈ s then ab.1 else ab.2), fun k =>
              if (k : ι) ∈ s then c.2.1 k else c.2.2 k) := by
        rw [split_select i]
        congr 1
        exact Prod.ext (by
          dsimp only
          rw [show a i = ab.1 from congrArg Prod.fst ha,
            show b i = ab.2 from congrArg Prod.fst hb])
          (by
            funext k
            dsimp only
            rw [show a k = c.2.1 k from congrFun (congrArg Prod.snd ha) k,
              show b k = c.2.2 k from congrFun (congrArg Prod.snd hb) k])
      congr 1
      · apply Finset.prod_congr rfl
        intro s hs
        have hi := (Finset.mem_filter.mp hs).2
        simp [faceCopy, hsplit, hi]
      · change _ = (starRingEnd ℂ) (P true ab.1)
        rw [show P true ab.1 = _ from rfl, map_prod]
        symm
        apply Finset.prod_nbij' (insert i) (fun s : Finset ι => s.erase i)
        · intro s _
          simp
        · intro s _
          simp
        · intro s hs
          exact Finset.erase_insert (Finset.mem_filter.mp hs).2
        · intro s hs
          exact Finset.insert_erase (Finset.mem_filter.mp hs).2
        · intro s hs
          have hi := (Finset.mem_filter.mp hs).2
          rw [hsplit, ite_eq_left (Finset.mem_insert_self _ _), parityConj_insert hi]
          have he : (fun k : {k // k ≠ i} => if (k : ι) ∈ insert i s then c.2.1 k else c.2.2 k) =
              (fun k : {k // k ≠ i} => if (k : ι) ∈ s then c.2.1 k else c.2.2 k) := by
            funext k
            simp [k.property]
          rw [he]
          rfl

omit [Fintype X] in
private theorem faceAverage_copy (F : Finset ι → X → (∀ k, A k) → ℂ)
    (i : ι) (top other : Bool) :
    faceAverage (faceCopy i top F) i other = faceAverage F i top := by
  classical
  funext c
  apply Finset.expect_congr rfl
  intro u _
  apply Finset.prod_congr rfl
  intro s hs
  have hi := (Finset.mem_filter.mp hs).2
  cases top <;> cases other <;> simp [faceCopy, Finset.erase_insert hi, Finset.erase_eq_of_notMem hi]

private theorem expect_sq_norm_cast {Y : Type*} [Fintype Y] (f : Y → ℂ) :
    (𝔼 y, f y * star (f y)) = ((𝔼 y, ‖f y‖ ^ 2 : ℝ) : ℂ) := by
  change _ = Complex.ofRealHom (𝔼 y, ‖f y‖ ^ 2)
  rw [map_expect Complex.ofRealHom]
  apply Finset.expect_congr rfl
  intro y _
  change f y * (starRingEnd ℂ) (f y) = ((‖f y‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_pow, Complex.mul_conj']

private theorem norm_eq_re_of_real_nonneg {z : ℂ} (hi : z.im = 0) (hr : 0 ≤ z.re) :
    ‖z‖ = z.re := by
  have hz : z = (z.re : ℂ) := Complex.ext rfl hi
  conv_lhs => rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

private theorem norm_expect_mul_star_sq_le {Y : Type*} [Fintype Y] (f g : Y → ℂ) :
    ‖𝔼 y, f y * star (g y)‖ ^ 2 ≤ (𝔼 y, ‖f y‖ ^ 2) * (𝔼 y, ‖g y‖ ^ 2) := by
  have hnorm : ‖𝔼 y, f y * star (g y)‖ ≤ 𝔼 y, ‖f y‖ * ‖g y‖ := by
    simp only [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
    have h := norm_sum_le Finset.univ (fun y => f y * star (g y))
    simpa only [norm_mul, norm_star] using div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (Finset.expect_mul_sq_le_sq_mul_sq _ _ _)

private theorem rectangle_sq_le (F : Finset ι → X → (∀ k, A k) → ℂ) (i : ι) :
    ‖rectangle F‖ ^ 2 ≤ ‖rectangle (faceCopy i false F)‖ * ‖rectangle (faceCopy i true F)‖ := by
  rw [rectangle_split F i, rectangle_split (faceCopy i false F) i,
    rectangle_split (faceCopy i true F) i]
  simp only [faceAverage_copy, expect_sq_norm_cast, Complex.norm_real, Real.norm_eq_abs]
  have hp (top : Bool) : 0 ≤ 𝔼 c, ‖faceAverage F i top c‖ ^ 2 :=
    Finset.expect_nonneg fun c _ => sq_nonneg _
  rw [abs_of_nonneg (hp false), abs_of_nonneg (hp true)]
  exact norm_expect_mul_star_sq_le _ _

private theorem rectangle_diagonal_nonneg (i : ι) (f : X → (∀ k, A k) → ℂ) :
    (rectangle (fun _ => f)).im = 0 ∧ 0 ≤ (rectangle (fun _ => f)).re := by
  have he : faceAverage (fun _ => f) i true = faceAverage (fun _ => f) i false := rfl
  rw [rectangle_split _ i, he, expect_sq_norm_cast]
  refine ⟨rfl, ?_⟩
  exact Finset.expect_nonneg fun c _ => sq_nonneg _

private theorem rectangle_pow_le (s : Finset ι) (F : Finset ι → X → (∀ k, A k) → ℂ) :
    ‖rectangle F‖ ^ (2 ^ s.card : ℕ) ≤
      ∏ t ∈ s.powerset, ‖rectangle (fun ω => F (t ∪ (ω \ s)))‖ := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ', pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (rectangle_sq_le F i) _).trans ?_
    rw [mul_pow]
    have h := mul_le_mul (ih (faceCopy i false F)) (ih (faceCopy i true F))
      (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    refine h.trans_eq ?_
    rw [Finset.powerset_insert, Finset.prod_union]
    · rw [Finset.prod_image]
      · congr 1
        · apply Finset.prod_congr rfl
          intro t ht
          have hit : i ∉ t := fun hmem => hi ((Finset.mem_powerset.mp ht) hmem)
          apply congrArg (fun v => ‖rectangle v‖)
          funext ω
          apply congrArg F
          ext k
          by_cases hk : k = i <;> simp [Finset.mem_sdiff, hk, hi, hit]
        · apply Finset.prod_congr rfl
          intro t _
          apply congrArg (fun v => ‖rectangle v‖)
          funext ω
          apply congrArg F
          ext k
          by_cases hk : k = i <;> simp [Finset.mem_sdiff, hk]
      · intro t ht u hu he
        have hit : i ∉ t := fun hmem => hi ((Finset.mem_powerset.mp ht) hmem)
        have hiu : i ∉ u := fun hmem => hi ((Finset.mem_powerset.mp hu) hmem)
        simpa [Finset.erase_insert hit, Finset.erase_insert hiu] using
          congrArg (fun v : Finset ι => v.erase i) he
    · apply Finset.disjoint_left.mpr
      intro t ht ht'
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht'
      exact hi ((Finset.mem_powerset.mp ht) (Finset.mem_insert_self _ _))

private theorem prod_rpow_nonneg {Y : Type*} (s : Finset Y) (a : Y → ℝ) (r : ℝ)
    (ha : ∀ y ∈ s, 0 ≤ a y) :
    (∏ y ∈ s, a y) ^ r = ∏ y ∈ s, a y ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
    have hrest : ∀ z ∈ s, 0 ≤ a z := fun z hz => ha z (Finset.mem_insert_of_mem hz)
    rw [Finset.prod_insert hy, Finset.prod_insert hy, Real.mul_rpow
      (ha y (Finset.mem_insert_self _ _)) (Finset.prod_nonneg hrest), ih hrest]

private theorem rectangle_mixed_le (i : ι) (F : Finset ι → X → (∀ k, A k) → ℂ) :
    ‖rectangle F‖ ≤
      ∏ t : Finset ι, (rectangle (fun _ => F t)).re ^ ((2 ^ Fintype.card ι : ℝ)⁻¹) := by
  have h := rectangle_pow_le Finset.univ F
  have hempty (ω : Finset ι) : ω \ Finset.univ = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
  simp only [Finset.card_univ, Finset.powerset_univ, hempty, Finset.union_empty] at h
  have hnonneg (t : Finset ι) := rectangle_diagonal_nonneg i (F t)
  simp_rw [norm_eq_re_of_real_nonneg (hnonneg _).1 (hnonneg _).2] at h
  let r := (2 ^ Fintype.card ι : ℝ)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have h' := Real.rpow_le_rpow (by positivity) h hr
  rw [prod_rpow_nonneg _ _ _ (fun t _ => (hnonneg t).2),
    ← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_pow, Nat.cast_ofNat,
    show (2 ^ Fintype.card ι : ℝ) * r = 1 by dsimp [r]; exact mul_inv_cancel₀ (by positivity),
    Real.rpow_one] at h'
  exact h'

end Rectangular

section Group

variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {j : ℕ} {A : Fin j → Type*} [∀ i, Fintype (A i)]

private def sampleBox (p : ∀ i, A i → G) (f : CubeVertex j → G → ℂ) : ℂ :=
  𝔼 c : G × ((∀ i, A i) × (∀ i, A i)),
    Cube.cornerProduct f c.1 (fun i => p i (c.2.1 i) - p i (c.2.2 i))

private theorem sampleBox_eq_rectangle (p : ∀ i, A i → G)
    (f : CubeVertex j → G → ℂ) :
    sampleBox p f = rectangle (fun ω x u => f ω (x + ∑ i, p i (u i))) := by
  classical
  let e : G × ((∀ i, A i) × (∀ i, A i)) ≃ G × ((∀ i, A i) × (∀ i, A i)) :=
    { toFun := fun c => (c.1 - ∑ i, p i (c.2.2 i), c.2)
      invFun := fun c => (c.1 + ∑ i, p i (c.2.2 i), c.2)
      left_inv := by intro c; simp
      right_inv := by intro c; simp }
  unfold sampleBox rectangle
  apply Fintype.expect_equiv e
  intro c
  apply Finset.prod_congr rfl
  intro ω _
  change parityConj ω (f ω (c.1 + ∑ i ∈ ω, (p i (c.2.1 i) - p i (c.2.2 i)))) =
    parityConj ω (f ω ((c.1 - ∑ i, p i (c.2.2 i)) + ∑ i, p i (select ω c.2.1 c.2.2 i)))
  congr 2
  have he (i : Fin j) : p i (select ω c.2.1 c.2.2 i) = p i (c.2.2 i) +
      (if i ∈ ω then p i (c.2.1 i) - p i (c.2.2 i) else 0) := by
    by_cases hi : i ∈ ω <;> simp [select, hi]
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  abel

private theorem sampleBox_nonneg (p : ∀ i, A i → G) (f : G → ℂ) (hj : 0 < j) :
    (sampleBox p (fun _ => f)).im = 0 ∧ 0 ≤ (sampleBox p (fun _ => f)).re := by
  rw [sampleBox_eq_rectangle]
  exact rectangle_diagonal_nonneg (⟨0, hj⟩ : Fin j) _

private theorem sampleBox_mixed_le (p : ∀ i, A i → G) (f : CubeVertex j → G → ℂ) (hj : 0 < j) :
    ‖sampleBox p f‖ ≤ ∏ ω, (sampleBox p (fun _ => f ω)).re ^ ((2 ^ j : ℝ)⁻¹) := by
  simp only [sampleBox_eq_rectangle]
  simpa only [Fintype.card_fin] using
    rectangle_mixed_le (⟨0, hj⟩ : Fin j) (fun ω x u => f ω (x + ∑ i, p i (u i)))

theorem groupBox_nonneg : BoxSpec.groupBoxNonnegStatement := by
  intro G _ _ j H f hj _
  exact sampleBox_nonneg (fun i k => (H i).toList.get k) f hj

theorem norm_groupBoxMixed_le : BoxSpec.groupBoxMixedLeStatement := by
  intro G _ _ j H f hj _
  exact sampleBox_mixed_le (fun i k => (H i).toList.get k) f hj

private theorem sampleBox_full (f : CubeVertex j → G → ℂ) :
    sampleBox (A := fun _ => G) (fun _ u => u) f = Cube.groupCubeMean f := by
  let e : G × ((Fin j → G) × (Fin j → G)) ≃ (G × (Fin j → G)) × (Fin j → G) :=
    { toFun := fun c => ((c.1, fun i => c.2.1 i - c.2.2 i), c.2.2)
      invFun := fun c => (c.1.1, (fun i => c.1.2 i + c.2 i), c.2)
      left_inv := by intro c; simp
      right_inv := by intro c; simp }
  unfold sampleBox
  calc
    _ = 𝔼 c : (G × (Fin j → G)) × (Fin j → G), Cube.cornerProduct f c.1.1 c.1.2 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      let q (a : G × (Fin j → G)) := Cube.cornerProduct f a.1 a.2
      change (𝔼 c : (G × (Fin j → G)) × (Fin j → G), q c.1) = 𝔼 a, q a
      rw [← Finset.univ_product_univ, Finset.expect_product' _ _ (fun a _ => q a)]
      simp only [Fintype.expect_const]

theorem groupCube_nonneg : BoxSpec.groupCubeNonnegStatement := by
  intro G _ _ j f hj
  have h := sampleBox_nonneg (A := fun _ : Fin j => G) (fun _ u => u) f hj
  rw [sampleBox_full] at h
  exact h

theorem norm_groupCubeMean_le : BoxSpec.groupCubeMixedLeStatement := by
  intro G _ _ j f hj
  have h := sampleBox_mixed_le (A := fun _ : Fin j => G) (fun _ u => u) f hj
  simp only [sampleBox_full] at h
  exact h

end Group

private theorem nonneg_of_scaled_nonneg {c : ℝ} {z : ℂ} (hc : 0 < c)
    (h : ((c : ℂ) * z).im = 0 ∧ 0 ≤ ((c : ℂ) * z).re) :
    z.im = 0 ∧ 0 ≤ z.re := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero] at h
  exact ⟨(mul_eq_zero.mp h.1).resolve_left hc.ne', nonneg_of_mul_nonneg_right h.2 hc⟩

private theorem mixed_le_of_scaled {j : ℕ} {c : ℝ} {z : ℂ}
    {d : CubeVertex j → ℂ} (hc : 0 < c) (hd : ∀ ω, 0 ≤ (d ω).re)
    (h : ‖(c : ℂ) * z‖ ≤
      ∏ ω, ((c : ℂ) * d ω).re ^ ((2 ^ j : ℝ)⁻¹)) :
    ‖z‖ ≤ ∏ ω, (d ω).re ^ ((2 ^ j : ℝ)⁻¹) := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  simp_rw [Real.mul_rpow hc.le (hd _)] at h
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, ← Real.rpow_mul_natCast hc.le, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ (by positivity : (2 ^ j : ℝ) ≠ 0), Real.rpow_one] at h
  exact le_of_mul_le_mul_left h hc

private theorem intervalCubes_nonempty {j : ℕ} {I : ShortInterval}
    (hI : I.integers.Nonempty) : (Cube.intervalCubes j I).Nonempty := by
  obtain ⟨x, hx⟩ := hI
  exact ⟨(x, fun _ => 0), Cube.mem_intervalCubes.mpr fun ω => by
    simpa [CubeSpec.position] using hx⟩

theorem intervalCube_nonneg : BoxSpec.intervalCubeNonnegStatement := by
  intro j I f hj
  by_cases hI : I.integers.Nonempty
  · let m := 2 * I.integers.card + 1
    let : NeZero m := ⟨by dsimp [m]; omega⟩
    let c : ℝ := ((Cube.intervalCubes j I).card : ℝ) / (m : ℝ) ^ (j + 1)
    have hc' := Finset.card_pos.mpr (intervalCubes_nonempty (j := j) hI)
    have hm : 2 * I.integers.card < m := by dsimp [m]; omega
    have hc : 0 < c := by dsimp [c, m]; positivity
    have ht := intervalCube_transfer (m := m) I (fun _ : CubeVertex j => f) hm
    have hg := groupCube_nonneg (j := j) (cyclicExtend m I.integers f) hj
    rw [ht] at hg
    exact nonneg_of_scaled_nonneg hc (by simpa [c] using hg)
  · have he : Cube.intervalCubes j I = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hI ⟨x.1, by simpa using Cube.mem_intervalCubes.mp hx (∅ : CubeVertex j)⟩
    change (Cube.intervalCubeMean I (fun _ : CubeVertex j => f)).im = 0 ∧
      0 ≤ (Cube.intervalCubeMean I (fun _ : CubeVertex j => f)).re
    simp [CubeSpec.intervalCubeMean, finiteAverage, he]

theorem norm_intervalCubeMean_le : BoxSpec.intervalCubeMixedLeStatement := by
  intro j I f hj
  by_cases hI : I.integers.Nonempty
  · let m := 2 * I.integers.card + 1
    let : NeZero m := ⟨by dsimp [m]; omega⟩
    let c : ℝ := ((Cube.intervalCubes j I).card : ℝ) / (m : ℝ) ^ (j + 1)
    have hc' := Finset.card_pos.mpr (intervalCubes_nonempty (j := j) hI)
    have hm : 2 * I.integers.card < m := by dsimp [m]; omega
    have hc : 0 < c := by dsimp [c, m]; positivity
    let g (ω : CubeVertex j) := cyclicExtend m I.integers (f ω)
    have hg := norm_groupCubeMean_le g hj
    change ‖CubeSpec.groupCubeMean g‖ ≤
      ∏ ω, (CubeSpec.groupCubeMean (j := j) (fun _ => g ω)).re ^ ((2 ^ j : ℝ)⁻¹) at hg
    have hdiag (ω : CubeVertex j) :
        CubeSpec.groupCubeMean (j := j) (fun _ => g ω) =
          (c : ℂ) * CubeSpec.intervalCubeMean (j := j) I (fun _ => f ω) := by
      simpa [c, g] using intervalCube_transfer (m := m) I (fun _ : CubeVertex j => f ω) hm
    rw [show CubeSpec.groupCubeMean g = (c : ℂ) * CubeSpec.intervalCubeMean I f by
      simpa [c, g] using intervalCube_transfer (m := m) I f hm] at hg
    simp_rw [hdiag] at hg
    exact mixed_le_of_scaled hc (fun ω => (intervalCube_nonneg (j := j) I (f ω) hj).2) hg
  · have he : Cube.intervalCubes j I = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hI ⟨x.1, by simpa using Cube.mem_intervalCubes.mp hx (∅ : CubeVertex j)⟩
    change ‖Cube.intervalCubeMean I f‖ ≤ ∏ ω, Cube.intervalGowers j I (f ω)
    rw [show Cube.intervalCubeMean I f = 0 by simp [CubeSpec.intervalCubeMean, finiteAverage, he],
      norm_zero]
    exact Finset.prod_nonneg fun ω _ => Real.rpow_nonneg
      (intervalCube_nonneg (j := j) I (f ω) hj).2 _

private theorem list_perm_draws {T : Type*} {l k : List T} (h : l.Perm k) :
    ∃ e : Fin l.length ≃ Fin k.length, ∀ i, l.get i = k.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l k _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(finSuccEquiv l.length).trans ((Equiv.optionCongr e).trans (finSuccEquiv k.length).symm), ?_⟩
    intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simp
    · simpa [List.get_cons_succ'] using he a
  | swap x y l =>
    let zero : Fin (l.length + 2) := 0
    let one : Fin (l.length + 2) := Fin.succ 0
    refine ⟨Equiv.swap zero one, ?_⟩
    intro i
    refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun v => ?_) t) i
    · change (y :: x :: l).get zero = (x :: y :: l).get (Equiv.swap zero one zero)
      rw [Equiv.swap_apply_left]
      rfl
    · change (y :: x :: l).get one = (x :: y :: l).get (Equiv.swap zero one one)
      rw [Equiv.swap_apply_right]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne]
      · rfl
      · intro h
        have hv := congrArg Fin.val h
        dsimp [zero] at hv
        omega
      · intro h
        have hv := congrArg Fin.val h
        change v.val + 1 + 1 = 1 at hv
        omega
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, h₁⟩ := ih₁
    obtain ⟨e₂, h₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (h₁ i).trans (h₂ (e₁ i))⟩

private theorem multiset_map_draws {T U : Type*} (q : T → U) (S : Multiset T) :
    ∃ e : Fin S.toList.length ≃ Fin (S.map q).toList.length,
      ∀ i, (S.map q).toList.get (e i) = q (S.toList.get i) := by
  have hp : (S.toList.map q).Perm (S.map q).toList :=
    Multiset.coe_eq_coe.mp (by rw [Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList])
  obtain ⟨e, he⟩ := list_perm_draws hp
  refine ⟨(finCongr (List.length_map q).symm).trans e, fun i => ?_⟩
  rw [Equiv.trans_apply, ← he]
  simp [List.get_eq_getElem]

private theorem cyclicExtend_eq_at_lift {m : ℕ} {T : ℤ →₀ ℂ} (y : ℤ)
    (hy : ∀ n ∈ T.support, (n : ZMod m) = (y : ZMod m) → n = y) :
    cyclicExtend m T.support T (y : ZMod m) = T y := by
  classical
  by_cases h : y ∈ T.support
  · change (∑ n ∈ T.support, if (n : ZMod m) = (y : ZMod m) then T n else 0) = T y
    rw [Finset.sum_eq_single_of_mem y h]
    · simp
    · intro n hn hne
      simp [show (n : ZMod m) ≠ (y : ZMod m) from fun hn' => hne (hy n hn hn')]
  · rw [Finsupp.notMem_support_iff.mp h]
    exact cyclicExtend_eq_zero _ (fun ⟨n, hn, hn'⟩ => h (hy n hn hn' ▸ hn))

private theorem cornerProduct_eq_zero_of_corner {j : ℕ} {G : Type*} [AddCommMonoid G]
    (f : CubeVertex j → G → ℂ) (x : G) (k : Fin j → G) (ω : CubeVertex j)
    (h : f ω (Cube.position x k ω) = 0) : Cube.cornerProduct f x k = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ ω)
  simp [CubeSpec.conjugateAt, h, conjugate]

private theorem integerBox_base_sum {j m B : ℕ} [NeZero m] (f : CubeVertex j → (ℤ →₀ ℂ))
    (hf : ∀ ω n, n ∈ (f ω).support → |n| ≤ (B : ℤ))
    (hm : (2 * j + 2) * B < m) (k : Fin j → ℤ) (hk : ∀ i, |k i| ≤ 2 * (B : ℤ)) :
    (∑ x : ZMod m, Cube.cornerProduct (fun ω => cyclicExtend m (f ω).support (f ω)) x
      (fun i => (k i : ZMod m))) =
      ∑ x ∈ (f ∅).support, Cube.cornerProduct (fun ω => ⇑(f ω)) x k := by
  classical
  let S := (f ∅).support
  let q := fun n : ℤ => (n : ZMod m)
  let g (x : ZMod m) := Cube.cornerProduct (fun ω => cyclicExtend m (f ω).support (f ω)) x
    (fun i => (k i : ZMod m))
  have hm' : (2 * (j : ℤ) + 2) * B < (m : ℤ) := by exact_mod_cast hm
  have htwo : (2 : ℤ) * B ≤ (2 * (j : ℤ) + 2) * B := by gcongr; omega
  have hinj : Set.InjOn q S := by
    intro a ha b hb hab
    apply eq_of_cast_eq hab
    exact (abs_sub _ _).trans_lt (by have := hf ∅ a ha; have := hf ∅ b hb; omega)
  calc
    _ = ∑ x ∈ S.image q, g x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      apply cornerProduct_eq_zero_of_corner _ _ _ (∅ : CubeVertex j)
      rw [Cube.position_empty]
      exact cyclicExtend_eq_zero _ (fun ⟨n, hn, he⟩ => hx (Finset.mem_image.mpr ⟨n, hn, he⟩))
    _ = ∑ x ∈ S, g (q x) := Finset.sum_image hinj
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.prod_congr rfl
      intro ω _
      congr 1
      change cyclicExtend m (f ω).support (f ω)
        (Cube.position (x : ZMod m) (fun i => (k i : ZMod m)) ω) =
          f ω (Cube.position x k ω)
      rw [← cast_position]
      apply cyclicExtend_eq_at_lift
      intro n hn hcast
      apply eq_of_cast_eq hcast
      have hsum : |∑ i ∈ ω, k i| ≤ (j : ℤ) * (2 * B) := by
        calc
          _ ≤ ∑ i ∈ ω, |k i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ ω, 2 * (B : ℤ) := Finset.sum_le_sum fun i _ => hk i
          _ = (ω.card : ℤ) * (2 * B) := by simp
          _ ≤ (j : ℤ) * (2 * B) := by
            have hcard : ω.card ≤ j := by simpa using ω.card_le_univ
            gcongr
      have hpos : |Cube.position x k ω| ≤ (B : ℤ) + (j : ℤ) * (2 * B) := by
        change |x + ∑ i ∈ ω, k i| ≤ _
        exact (abs_add_le _ _).trans (add_le_add (hf ∅ x hx) hsum)
      refine (abs_sub _ _).trans_lt ?_
      have hn' := hf ω n hn
      linarith only [hpos, hn', hm']

theorem integerBox_transfer : BoxSpec.integerBoxTransferStatement := by
  classical
  intro j m _ H f B hf hH hm
  let q := fun n : ℤ => (n : ZMod m)
  let H' (i : Fin j) := (H i).map q
  let g (ω : CubeVertex j) := cyclicExtend m (f ω).support (f ω)
  have he (i : Fin j) := multiset_map_draws q (H i)
  choose e he using he
  let E : CubeSpec.DirectionDraw H ≃ CubeSpec.DirectionDraw H' := Equiv.piCongrRight e
  let D := CubeSpec.DirectionDraw H × CubeSpec.DirectionDraw H
  let P (x : ℤ) (ab : D) :=
    Cube.cornerProduct (fun ω => ⇑(f ω)) x (Cube.boxShifts H ab.1 ab.2)
  let Q (x : ZMod m) (ab : D) :=
    Cube.cornerProduct g x (fun i => ((Cube.boxShifts H ab.1 ab.2 i : ℤ) : ZMod m))
  have hsum (ab : D) : (∑ x : ZMod m, Q x ab) = ∑ x ∈ (f ∅).support, P x ab := by
    apply integerBox_base_sum f hf hm
    intro i
    have ha := hH i _ (Multiset.mem_toList.mp (List.get_mem (H i).toList (ab.1 i)))
    have hb := hH i _ (Multiset.mem_toList.mp (List.get_mem (H i).toList (ab.2 i)))
    exact (abs_sub _ _).trans (by omega)
  change Cube.groupBoxMixed H' g = (m : ℂ)⁻¹ * Cube.integerBoxMixed H f
  calc
    _ = 𝔼 c : ZMod m × D, Q c.1 c.2 := by
      symm
      change (𝔼 c : ZMod m × D, Q c.1 c.2) = 𝔼 c : ZMod m ×
        (CubeSpec.DirectionDraw H' × CubeSpec.DirectionDraw H'),
          Cube.cornerProduct g c.1 (Cube.boxShifts H' c.2.1 c.2.2)
      apply Fintype.expect_equiv ((Equiv.refl (ZMod m)).prodCongr (E.prodCongr E))
      intro c
      change Cube.cornerProduct g c.1 (fun i => ((Cube.boxShifts H c.2.1 c.2.2 i : ℤ) : ZMod m)) =
        Cube.cornerProduct g c.1 (Cube.boxShifts H' (E c.2.1) (E c.2.2))
      congr 1
      funext i
      change (( (H i).toList.get (c.2.1 i) - (H i).toList.get (c.2.2 i) : ℤ) : ZMod m) =
        (H' i).toList.get (e i (c.2.1 i)) - (H' i).toList.get (e i (c.2.2 i))
      rw [he, he, Int.cast_sub]
    _ = 𝔼 ab : D, 𝔼 x : ZMod m, Q x ab := by
      rw [← Finset.univ_product_univ, Finset.expect_product' _ _ Q, Finset.expect_comm]
    _ = 𝔼 ab : D, (m : ℂ)⁻¹ * ∑ x ∈ (f ∅).support, P x ab := by
      apply Finset.expect_congr rfl
      intro ab _
      rw [Fintype.expect_eq_sum_div_card, ZMod.card, hsum, div_eq_inv_mul]
    _ = _ := by
      rw [← Finset.mul_expect, Finset.expect_sum_comm]
      congr 1
      exact (Cube.integerBox_eq_sum H f).symm

private theorem integerBox_bounded {j : ℕ} (H : Fin j → Multiset ℤ)
    (f : CubeVertex j → (ℤ →₀ ℂ)) :
    ∃ B : ℕ, (∀ ω n, n ∈ (f ω).support → |n| ≤ (B : ℤ)) ∧
      (∀ i n, n ∈ H i → |n| ≤ (B : ℤ)) := by
  classical
  let S := (Finset.univ.biUnion (fun ω => (f ω).support)) ∪
    (Finset.univ.biUnion (fun i => (H i).toFinset))
  refine ⟨S.sup Int.natAbs, ?_, ?_⟩
  · intro ω n hn
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.le_sup (s := S) (f := Int.natAbs) (b := n)
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ω, Finset.mem_univ _, hn⟩)))
  · intro i n hn
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.le_sup (s := S) (f := Int.natAbs) (b := n)
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr hn⟩)))

theorem integerBox_nonneg : BoxSpec.integerBoxNonnegStatement := by
  intro j H f hj hH
  obtain ⟨B, hf, hb⟩ := integerBox_bounded H (fun _ => f)
  let m := (2 * j + 2) * B + 1
  let : NeZero m := ⟨by dsimp [m]; omega⟩
  let H' (i : Fin j) := (H i).map (fun n : ℤ => (n : ZMod m))
  have hm : (2 * j + 2) * B < m := by dsimp [m]; omega
  have hn (i : Fin j) : H' i ≠ 0 := by simpa [H'] using hH i
  have hg := groupBox_nonneg H' (cyclicExtend m f.support f) hj hn
  change (CubeSpec.groupBoxMixed H' (fun _ => cyclicExtend m f.support f)).im = 0 ∧
    0 ≤ (CubeSpec.groupBoxMixed H' (fun _ => cyclicExtend m f.support f)).re at hg
  rw [integerBox_transfer H (fun _ => f) B hf hb hm] at hg
  have hc : 0 < (m : ℝ)⁻¹ := by positivity
  exact nonneg_of_scaled_nonneg (z := CubeSpec.integerBoxMixed H (fun _ => f)) hc
    (by simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using hg)

theorem norm_integerBoxMixed_le : BoxSpec.integerBoxMixedLeStatement := by
  intro j H f hj hH
  obtain ⟨B, hf, hb⟩ := integerBox_bounded H f
  let m := (2 * j + 2) * B + 1
  let : NeZero m := ⟨by dsimp [m]; omega⟩
  let H' (i : Fin j) := (H i).map (fun n : ℤ => (n : ZMod m))
  let g (ω : CubeVertex j) := cyclicExtend m (f ω).support (f ω)
  have hm : (2 * j + 2) * B < m := by dsimp [m]; omega
  have hn (i : Fin j) : H' i ≠ 0 := by simpa [H'] using hH i
  have hg := norm_groupBoxMixed_le H' g hj hn
  change ‖Cube.groupBoxMixed H' g‖ ≤
    ∏ ω, (Cube.groupBoxMixed H' (fun _ => g ω)).re ^ ((2 ^ j : ℝ)⁻¹) at hg
  have hdiag (ω : CubeVertex j) :
      Cube.groupBoxMixed H' (fun _ => g ω) = (m : ℂ)⁻¹ * Cube.integerBox H (f ω) :=
    integerBox_transfer H (fun _ => f ω) B (fun _ => hf ω) hb hm
  rw [show Cube.groupBoxMixed H' g = _ from integerBox_transfer H f B hf hb hm] at hg
  simp_rw [hdiag] at hg
  have hc : 0 < (m : ℝ)⁻¹ := by positivity
  exact mixed_le_of_scaled hc (fun ω => (integerBox_nonneg H (f ω) hj hH).2) (by simpa using hg)

theorem intervalGowers_cyclicExtend : BoxSpec.intervalGowersExtensionStatement := by
  intro j m _ I f hj hI hm
  let c : ℝ := ((Cube.intervalCubes j I).card : ℝ) / (m : ℝ) ^ (j + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have transfer (u : ℤ → ℂ) :
      CubeSpec.groupCubeMean (j := j) (fun _ => cyclicExtend m I.integers u) =
        (c : ℂ) * CubeSpec.intervalCubeMean (j := j) I (fun _ => u) := by
    simpa [c] using intervalCube_transfer I (fun _ : CubeVertex j => u) hm
  have hone : CubeSpec.intervalCubeMean (j := j) I (fun _ _ => 1) = 1 := by
    simp [CubeSpec.intervalCubeMean, CubeSpec.cornerProduct, CubeSpec.conjugateAt,
      conjugate, finiteAverage, intervalCubes_nonempty (j := j) hI]
  change (CubeSpec.groupCubeMean (j := j) (fun _ => cyclicExtend m I.integers f)).re ^
      ((2 ^ j : ℝ)⁻¹) =
    (CubeSpec.groupCubeMean (j := j) (fun _ => cyclicExtend m I.integers (fun _ => 1))).re ^
      ((2 ^ j : ℝ)⁻¹) * (CubeSpec.intervalCubeMean (j := j) I (fun _ => f)).re ^
      ((2 ^ j : ℝ)⁻¹)
  rw [transfer f, transfer (fun _ => 1), hone, mul_one]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact Real.mul_rpow hc (intervalCube_nonneg (j := j) I f hj).2

end
end LocalUniformity.Box
