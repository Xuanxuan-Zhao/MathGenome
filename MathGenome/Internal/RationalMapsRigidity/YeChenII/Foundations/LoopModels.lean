import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.LoopModels
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.Thickening

open Set
open scoped unitInterval

noncomputable section

namespace YeChenII

open LoopModelsSpec

private theorem loop_margin {U : Set ℂ} (hU : IsOpen U) {u : U} (p : Path u u) :
    ∃ ε > 0, ∀ t : I, Metric.ball (p t : ℂ) ε ⊆ U := by
  let f : I → ℂ := fun t => p t
  have hf : Continuous f := continuous_subtype_val.comp p.continuous
  obtain ⟨ε, hε, hm⟩ := (isCompact_range hf).exists_thickening_subset_open hU
    (fun _ ⟨t, ht⟩ => ht ▸ (p t).property)
  exact ⟨ε, hε, fun t z hz => hm (Metric.mem_thickening_iff.mpr ⟨f t, ⟨t, rfl⟩, hz⟩)⟩

private theorem homotopic_of_close {U : Set ℂ} {u : U} (p q : Path u u) {ε : ℝ}
    (hm : ∀ t : I, Metric.ball (p t : ℂ) ε ⊆ U)
    (hpq : ∀ t : I, (q t : ℂ) ∈ Metric.ball (p t : ℂ) ε) :
    p.Homotopic q := by
  let f : I × I → ℂ := fun st => AffineMap.lineMap (p st.2 : ℂ) (q st.2 : ℂ) st.1.val
  have hf : Continuous f := by
    have hp : Continuous (fun st : I × I => (p st.2 : ℂ)) :=
      continuous_subtype_val.comp (p.continuous.comp continuous_snd)
    have hq : Continuous (fun st : I × I => (q st.2 : ℂ)) :=
      continuous_subtype_val.comp (q.continuous.comp continuous_snd)
    dsimp [f, AffineMap.lineMap_apply_module]
    fun_prop
  have hmem (st : I × I) : f st ∈ U := by
    have hp : (p st.2 : ℂ) ∈ Metric.ball (p st.2 : ℂ) ε := by
      exact Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (hpq st.2))
    exact hm st.2 ((convex_ball _ _).segment_subset hp (hpq st.2)
      (lineMap_mem_segment ℝ _ _ st.1.property))
  refine ⟨{ toFun := fun st => ⟨f st, hmem st⟩
            continuous_toFun := hf.subtype_mk hmem
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    apply Subtype.ext
    simp [f]
  · intro t
    apply Subtype.ext
    simp [f]
  · rintro s t (rfl | ht)
    · apply Subtype.ext
      simp [f]
    · have ht' : t = (1 : I) := by simpa using ht
      subst t
      apply Subtype.ext
      simp [f]

private def gridCell (n : ℕ) (i : Fin n) : Set I :=
  {t | (i.val : ℝ) ≤ (n : ℝ) * t.val ∧ (n : ℝ) * t.val ≤ (i.val : ℝ) + 1}

private theorem exists_gridCell {n : ℕ} (hn : 0 < n) (t : I) :
    ∃ i : Fin n, t ∈ gridCell n i := by
  let x : ℝ := (n : ℝ) * t.val
  have h₀ : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : x ≤ n := by
    simpa [x] using mul_le_mul_of_nonneg_left t.property.2 hn'.le
  by_cases h : x = n
  · refine ⟨⟨n - 1, by omega⟩, ?_⟩
    have he : (n - 1 : ℕ) + 1 = n := by omega
    have he' : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast he
    change ((n - 1 : ℕ) : ℝ) ≤ x ∧ x ≤ ((n - 1 : ℕ) : ℝ) + 1
    rw [h]
    constructor <;> linarith
  · have hlt : ⌊x⌋₊ < n := by
      exact_mod_cast (Nat.floor_le h₀).trans_lt (lt_of_le_of_ne h₁ h)
    exact ⟨⟨⌊x⌋₊, hlt⟩, Nat.floor_le h₀, (Nat.lt_floor_add_one x).le⟩

private def cellFormula {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n) (t : I) : ℂ :=
  AffineMap.lineMap (v i.castSucc) (v i.succ) ((n : ℝ) * t.val - (i.val : ℝ))

private theorem cellFormula_overlap {n : ℕ} (v : Fin (n + 1) → ℂ) (i j : Fin n)
    {t : I} (hi : t ∈ gridCell n i) (hj : t ∈ gridCell n j) :
    cellFormula v i t = cellFormula v j t := by
  suffices h : ∀ a b : Fin n, a.val < b.val → t ∈ gridCell n a → t ∈ gridCell n b →
      cellFormula v a t = cellFormula v b t by
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact h i j hij hi hj
    · rw [Fin.ext hij]
    · exact (h j i hij hj hi).symm
  intro a b hab ha hb
  have hle : ((a.val + 1 : ℕ) : ℝ) ≤ b.val := by exact_mod_cast hab
  simp only [Nat.cast_add, Nat.cast_one] at hle
  have h₁ : (n : ℝ) * t.val - (a.val : ℝ) = 1 := by linarith [ha.2, hb.1]
  have h₀ : (n : ℝ) * t.val - (b.val : ℝ) = 0 := by linarith [ha.2, hb.1]
  have hab' : a.succ = b.castSucc := by
    apply Fin.ext
    change a.val + 1 = b.val
    exact_mod_cast (show (a.val : ℝ) + 1 = b.val by linarith [ha.2, hb.1])
  simp [cellFormula, h₁, h₀, hab']

private def gridIndex {n : ℕ} (hn : 0 < n) (t : I) : Fin n :=
  (exists_gridCell hn t).choose

private theorem gridIndex_mem {n : ℕ} (hn : 0 < n) (t : I) :
    t ∈ gridCell n (gridIndex hn t) :=
  (exists_gridCell hn t).choose_spec

private def interpolate {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℂ) (t : I) : ℂ :=
  cellFormula v (gridIndex hn t) t

private theorem interpolate_eq {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℂ)
    {i : Fin n} {t : I} (hi : t ∈ gridCell n i) :
    interpolate hn v t = cellFormula v i t :=
  cellFormula_overlap v _ _ (gridIndex_mem hn t) hi

private theorem continuous_interpolate {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℂ) :
    Continuous (interpolate hn v) := by
  apply (locallyFinite_of_finite (gridCell n)).continuous
  · exact eq_univ_of_forall fun t => mem_iUnion.mpr ⟨gridIndex hn t, gridIndex_mem hn t⟩
  · intro i
    exact (isClosed_le continuous_const (continuous_const.mul continuous_subtype_val)).inter
      (isClosed_le (continuous_const.mul continuous_subtype_val) continuous_const)
  · intro i
    have hc : Continuous (cellFormula v i) := by
      change Continuous (fun t : I => cellFormula v i t)
      simp only [cellFormula, AffineMap.lineMap_apply_module]
      fun_prop
    exact hc.continuousOn.congr (fun _ ht => interpolate_eq hn v ht)

private theorem interpolate_zero {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℂ) :
    interpolate hn v 0 = v 0 := by
  let i : Fin n := ⟨0, hn⟩
  have hi : (0 : I) ∈ gridCell n i := by simp [gridCell, i]
  simp [interpolate_eq hn v hi, cellFormula, i, Fin.castSucc]

private theorem interpolate_one {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → ℂ) :
    interpolate hn v 1 = v (Fin.last n) := by
  let i : Fin n := ⟨n - 1, by omega⟩
  have he : (n - 1 : ℕ) + 1 = n := by omega
  have he' : (i.val : ℝ) + 1 = n := by exact_mod_cast he
  have hi : (1 : I) ∈ gridCell n i := by
    change (i.val : ℝ) ≤ (n : ℝ) * 1 ∧ (n : ℝ) * 1 ≤ (i.val : ℝ) + 1
    constructor <;> linarith
  have harg : (n : ℝ) * (1 : I).val - (i.val : ℝ) = 1 := by
    change (n : ℝ) * 1 - (i.val : ℝ) = 1
    linarith
  rw [interpolate_eq hn v hi, cellFormula, harg, AffineMap.lineMap_apply_one]
  congr 1
  exact Fin.ext he

private def knot {n : ℕ} (i : Fin (n + 1)) : I :=
  ⟨(i.val : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hi : i.val ≤ n := by omega
      exact (div_le_one hn').2 (by exact_mod_cast hi)⟩

private theorem knot_zero (n : ℕ) : knot (0 : Fin (n + 1)) = 0 := by
  apply Subtype.ext
  simp [knot]

private theorem knot_last {n : ℕ} (hn : 0 < n) : knot (Fin.last n) = 1 := by
  apply Subtype.ext
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (n : ℝ) / n = 1
  exact div_self hn'

private theorem dist_knot_le {n : ℕ} (hn : 0 < n) {t : I} {i : Fin n}
    (hi : t ∈ gridCell n i) :
    dist (knot i.castSucc) t ≤ 1 / (n : ℝ) ∧
    dist (knot i.succ) t ≤ 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : (i.val : ℝ) ≤ (n : ℝ) * t.val := hi.1
  have h₂ : (n : ℝ) * t.val ≤ (i.val : ℝ) + 1 := hi.2
  change |(i.val : ℝ) / n - t.val| ≤ 1 / (n : ℝ) ∧
    |((i.val + 1 : ℕ) : ℝ) / n - t.val| ≤ 1 / (n : ℝ)
  rw [Nat.cast_add, Nat.cast_one]
  have hl : (i.val : ℝ) / n ≤ t.val := (div_le_iff₀ hn').2 (by linarith)
  have hr : t.val ≤ ((i.val : ℝ) + 1) / n := (le_div_iff₀ hn').2 (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonneg (sub_nonneg.mpr hr)]
  constructor
  · rw [neg_sub, sub_le_iff_le_add, ← add_div]
    simpa [add_comm] using hr
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← sub_div]
    convert hl using 1; ring

/-- Every polygon with sufficiently close sampled vertices stays inside the margin
and admits the straight-line based homotopy. -/
private theorem exists_polygon_approximation {U : Set ℂ} (hU : IsOpen U)
    {u : U} (p : Path u u) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ ε > 0, ∀ v : Fin (n + 1) → ℂ,
      v 0 = (u : ℂ) → v (Fin.last n) = (u : ℂ) →
      (∀ i, dist (v i) (p (knot i) : ℂ) < ε) →
      ∃ q : Path u u, p.Homotopic q ∧ Polygonal q v := by
  obtain ⟨ε, hε, hm⟩ := loop_margin hU p
  have hp : Continuous (fun t : I => (p t : ℂ)) :=
    continuous_subtype_val.comp p.continuous
  obtain ⟨δ, hδ, hpδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hp) (ε / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (3 + 1 / δ)
  have hn₀ : 3 ≤ n := by
    have h : (3 : ℝ) ≤ n := by linarith [div_pos (show (0 : ℝ) < 1 by norm_num) hδ]
    exact_mod_cast h
  have hn₁ : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₁
  have hmesh : 1 / (n : ℝ) < δ := by
    apply (div_lt_iff₀ hn').2
    have h : 1 / δ < (n : ℝ) := by linarith
    linarith [(div_lt_iff₀ hδ).1 h]
  refine ⟨n, hn₀, ε / 2, by positivity, fun v hv₀ hv₁ hv => ?_⟩
  have hclose (t : I) : interpolate hn₁ v t ∈ Metric.ball (p t : ℂ) ε := by
    let i := gridIndex hn₁ t
    have hi := gridIndex_mem hn₁ t
    have hstep (j : Fin (n + 1)) (hj : dist (knot j) t ≤ 1 / (n : ℝ)) :
        v j ∈ Metric.ball (p t : ℂ) ε := by
      have h := hpδ (hj.trans_lt hmesh)
      exact Metric.mem_ball.mpr ((dist_triangle (v j) (p (knot j) : ℂ) (p t : ℂ)).trans_lt
        (by linarith [hv j]))
    have hk := dist_knot_le hn₁ hi
    rw [interpolate_eq hn₁ v hi, cellFormula]
    apply (convex_ball _ _).segment_subset (hstep i.castSucc hk.1) (hstep i.succ hk.2)
    apply lineMap_mem_segment ℝ
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hmem (t : I) : interpolate hn₁ v t ∈ U := hm t (hclose t)
  let q : Path u u :=
    { toFun := fun t => ⟨interpolate hn₁ v t, hmem t⟩
      continuous_toFun := (continuous_interpolate hn₁ v).subtype_mk hmem
      source' := Subtype.ext ((interpolate_zero hn₁ v).trans hv₀)
      target' := Subtype.ext ((interpolate_one hn₁ v).trans hv₁) }
  exact ⟨q, homotopic_of_close p q hm hclose, hn₁, hv₀, hv₁,
    fun i t hleft hright => interpolate_eq hn₁ v (i := i) (t := t) ⟨hleft, hright⟩⟩

private def rationalComplex (ab : ℚ × ℚ) : ℂ :=
  Complex.equivRealProdCLM.symm (ab.1, ab.2)

private theorem denseRange_rationalComplex : DenseRange rationalComplex :=
  Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
    Complex.equivRealProdCLM.symm.continuous

private def decodedVertices {U : Set ℂ} (u : U) {n : ℕ}
    (code : Fin (n + 1) → ℚ × ℚ) (i : Fin (n + 1)) : ℂ :=
  if i = 0 ∨ i = Fin.last n then u.val else rationalComplex (code i)

private theorem polygonal_unique {U : Set ℂ} {u : U} {p q : Path u u} {n : ℕ}
    {v : Fin (n + 1) → ℂ} (hp : Polygonal p v) (hq : Polygonal q v) : p = q := by
  ext t
  obtain ⟨i, hi⟩ := exists_gridCell hp.1 t
  exact (hp.2.2.2 i t hi.1 hi.2).trans (hq.2.2.2 i t hi.1 hi.2).symm

private theorem finite_coincidences {U : Set ℂ} {u : U} {q : Path u u} {n : ℕ}
    {v : Fin (n + 1) → ℂ} (hp : Polygonal q v)
    (hne : ∀ i : Fin n, v i.castSucc ≠ v i.succ)
    (hi : ∀ i j : Fin n, i ≠ j → (edge v i ∩ edge v j).Subsingleton) :
    {st : I × I | st.1 < st.2 ∧ q st.1 = q st.2}.Finite := by
  have he (i : Fin n) {t : I} (ht : t ∈ gridCell n i) : (q t : ℂ) ∈ edge v i := by
    rw [hp.2.2.2 i t ht.1 ht.2]
    exact lineMap_mem_segment ℝ _ _ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add.mpr (by simpa [add_comm] using ht.2)⟩
  have hinj (i : Fin n) : Set.InjOn (fun t : I => (q t : ℂ)) (gridCell n i) := by
    intro s hs t ht hst
    change (q s : ℂ) = (q t : ℂ) at hst
    rw [hp.2.2.2 i s hs.1 hs.2, hp.2.2.2 i t ht.1 ht.2] at hst
    have h := AffineMap.lineMap_injective ℝ (hne i) hst
    have hn : (0 : ℝ) < n := by exact_mod_cast hp.1
    exact Subtype.ext (by nlinarith)
  let A (i j : Fin n) : Set (I × I) :=
    {st | st.1 ∈ gridCell n i ∧ st.2 ∈ gridCell n j ∧ st.1 < st.2 ∧ q st.1 = q st.2}
  have hA (i j : Fin n) : (A i j).Finite := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    change a.1 ∈ gridCell n i ∧ a.2 ∈ gridCell n j ∧ a.1 < a.2 ∧ q a.1 = q a.2 at ha
    change b.1 ∈ gridCell n i ∧ b.2 ∈ gridCell n j ∧ b.1 < b.2 ∧ q b.1 = q b.2 at hb
    by_cases hij : i = j
    · subst j
      exact False.elim (ha.2.2.1.ne (hinj i ha.1 ha.2.1 (congrArg Subtype.val ha.2.2.2)))
    have ha' : (q a.1 : ℂ) ∈ edge v i ∩ edge v j :=
      ⟨he i ha.1, ha.2.2.2 ▸ he j ha.2.1⟩
    have hb' : (q b.1 : ℂ) ∈ edge v i ∩ edge v j :=
      ⟨he i hb.1, hb.2.2.2 ▸ he j hb.2.1⟩
    have hab := hi i j hij ha' hb'
    refine Prod.ext (hinj i ha.1 hb.1 hab) (hinj j ha.2.1 hb.2.1 ?_)
    change (q a.2 : ℂ) = (q b.2 : ℂ)
    rw [← ha.2.2.2, ← hb.2.2.2]
    exact hab
  apply (Set.finite_iUnion (fun i => Set.finite_iUnion (hA i))).subset
  intro st hst
  exact mem_iUnion.mpr ⟨gridIndex hp.1 st.1, mem_iUnion.mpr ⟨gridIndex hp.1 st.2,
    gridIndex_mem hp.1 st.1, gridIndex_mem hp.1 st.2, hst⟩⟩

private def coordinate (z : ℂ) (b : Bool) : ℝ := if b then z.im else z.re

private def pin {α : Type*} [DecidableEq α] (b : α) (z : ℂ) (x : α → ℂ) (i : α) : ℂ :=
  if i = b then z else x i

private def testValue {α : Type*} {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ)
    (e : Fin k ↪ α) (x : α → ℂ) : ℝ :=
  P.eval (fun ib => coordinate (x (e ib.1)) ib.2)

private theorem open_pinned_test {α : Type*} [DecidableEq α] {k : ℕ}
    (P : MvPolynomial (Fin k × Bool) ℝ) (e : Fin k ↪ α) (b : α) (z : ℂ) :
    IsOpen {x | testValue P e (pin b z x) ≠ 0} := by
  apply isOpen_ne.preimage
  refine P.continuous_eval.comp (continuous_pi fun ib => ?_)
  have hc : Continuous (fun x : α → ℂ => pin b z x (e ib.1)) := by
    by_cases h : e ib.1 = b
    · simpa [pin, h] using (continuous_const : Continuous (fun _ : α → ℂ => z))
    · simpa [pin, h] using (continuous_apply (e ib.1))
  cases ib.2
  · exact Complex.continuous_re.comp hc
  · exact Complex.continuous_im.comp hc

/-- Along the affine path to a witness, a test becomes a nonzero univariate
polynomial. Points arbitrarily near the start avoid its finite root set. -/
private theorem dense_pinned_test {α : Type*} [DecidableEq α] {k : ℕ}
    (P : MvPolynomial (Fin k × Bool) ℝ) (e : Fin k ↪ α) (b : α) (z : ℂ)
    (hw : ∃ y : α → ℂ, y b = z ∧ testValue P e y ≠ 0) :
    Dense {x | testValue P e (pin b z x) ≠ 0} := by
  obtain ⟨y, hy, hPy⟩ := hw
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  let a : ℝ → α → ℂ := fun t i => x i + t • (y i - x i)
  have ha : Continuous a := continuous_pi fun i => by dsimp [a]; fun_prop
  have ha₀ : a 0 = x := by ext i; simp [a]
  let g (ib : Fin k × Bool) : ℝ := coordinate (pin b z x (e ib.1)) ib.2
  let d (ib : Fin k × Bool) : ℝ := coordinate (y (e ib.1)) ib.2 - g ib
  let Q : Polynomial ℝ :=
    P.eval₂ Polynomial.C (fun ib => Polynomial.C (g ib) + Polynomial.X * Polynomial.C (d ib))
  have hQ (t : ℝ) : Q.eval t = testValue P e (pin b z (a t)) := by
    change (Polynomial.evalRingHom t) Q = _
    unfold Q testValue
    rw [MvPolynomial.eval₂_comp_left]
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext r; simp
    rw [hC, MvPolynomial.eval₂_id]
    congr 2
    funext ib
    change (Polynomial.C (g ib) + Polynomial.X * Polynomial.C (d ib)).eval t = _
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    by_cases h : e ib.1 = b
    · simp [g, d, pin, h, hy]
    · obtain ⟨i, c⟩ := ib
      cases c <;> simp [g, d, pin, a, coordinate, h, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.real_smul]
  have hpiny : pin b z (a 1) = y := by
    funext i
    by_cases h : i = b
    · simp [pin, h, hy]
    · simp [pin, h, a]
  have hneQ : Q ≠ 0 := by
    intro h
    exact hPy (by simpa [hpiny, h] using (hQ 1).symm)
  have hopen : IsOpen (a ⁻¹' U) := hU.preimage ha
  have hzero : (0 : ℝ) ∈ a ⁻¹' U := by simpa [ha₀] using (show a 0 ∈ U by rwa [ha₀])
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  have hInf : (Ioo (0 : ℝ) δ).Infinite := Ioo_infinite hδ
  obtain ⟨t, ht, htQ⟩ := hInf.exists_notMem_finite (Polynomial.finite_setOfPred_isRoot hneQ)
  have htu : a t ∈ U := hball (by
    simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2)
  exact ⟨a t, htu, fun ht' => htQ (by simpa [Polynomial.IsRoot, hQ t] using ht')⟩

private def pairDet {R : Type*} [CommRing R] (a b : Bool → R) : R :=
  a false * b true - a true * b false

private def concurrency {R : Type*} [CommRing R] (a b c d e f : Bool → R) : R :=
  pairDet (d - c) (c - a) * pairDet (f - e) (b - a) -
    pairDet (f - e) (e - a) * pairDet (d - c) (b - a)

private def vertexVar {k : ℕ} (i : Fin k) (b : Bool) :
    MvPolynomial (Fin k × Bool) ℝ := MvPolynomial.X (i, b)

private def distinctTest : MvPolynomial (Fin 2 × Bool) ℝ :=
  vertexVar 1 false - vertexVar 0 false

private def collinearTest : MvPolynomial (Fin 3 × Bool) ℝ :=
  pairDet (vertexVar 1 - vertexVar 0) (vertexVar 2 - vertexVar 0)

private def parallelTest : MvPolynomial (Fin 4 × Bool) ℝ :=
  pairDet (vertexVar 1 - vertexVar 0) (vertexVar 3 - vertexVar 2)

private def concurrentTest : MvPolynomial (Fin 6 × Bool) ℝ :=
  concurrency (vertexVar 0) (vertexVar 1) (vertexVar 2)
    (vertexVar 3) (vertexVar 4) (vertexVar 5)

private theorem distinct_eval {α : Type*} (e : Fin 2 ↪ α) (x : α → ℂ) :
    testValue distinctTest e x = (x (e 1)).re - (x (e 0)).re := by
  simp [testValue, distinctTest, vertexVar, coordinate]

private theorem collinear_eval {α : Type*} (e : Fin 3 ↪ α) (x : α → ℂ) :
    testValue collinearTest e x =
      determinant (x (e 1) - x (e 0)) (x (e 2) - x (e 0)) := by
  simp [testValue, collinearTest, pairDet, vertexVar, coordinate, determinant, Pi.sub_apply]

private theorem parallel_eval {α : Type*} (e : Fin 4 ↪ α) (x : α → ℂ) :
    testValue parallelTest e x =
      determinant (x (e 1) - x (e 0)) (x (e 3) - x (e 2)) := by
  simp [testValue, parallelTest, pairDet, vertexVar, coordinate, determinant, Pi.sub_apply]

/-- Eliminating the parameter on the first line gives this necessary condition
for the three supporting lines to meet. -/
private def lineConcurrency (a b c d e f : ℂ) : ℝ :=
  determinant (d - c) (c - a) * determinant (f - e) (b - a) -
    determinant (f - e) (e - a) * determinant (d - c) (b - a)

private theorem concurrent_eval {α : Type*} (e : Fin 6 ↪ α) (x : α → ℂ) :
    testValue concurrentTest e x =
      lineConcurrency (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) (x (e 4)) (x (e 5)) := by
  simp [testValue, concurrentTest, concurrency, pairDet, vertexVar, coordinate,
    lineConcurrency, determinant, Pi.sub_apply]

private theorem test_witness {α : Type*} {k : ℕ}
    (P : MvPolynomial (Fin k × Bool) ℝ) (e : Fin k ↪ α) (b : α) (z : ℂ)
    (w : Fin k → ℂ) (hw : testValue P (Function.Embedding.refl _) w ≠ 0)
    (hshift : ∀ (x : α → ℂ) (s : ℂ), testValue P e (fun i => x i + s) = testValue P e x) :
    ∃ x : α → ℂ, x b = z ∧ testValue P e x ≠ 0 := by
  let x := Function.extend e w (fun _ => 0)
  refine ⟨fun i => x i + (z - x b), by abel_nf, ?_⟩
  rw [hshift]
  simpa [testValue, x, e.injective.extend_apply] using hw

private theorem open_dense_tests {α : Type*} [Finite α] [DecidableEq α] {k : ℕ}
    (P : MvPolynomial (Fin k × Bool) ℝ) (b : α) (z : ℂ)
    (hw : ∀ e : Fin k ↪ α, ∃ x : α → ℂ, x b = z ∧ testValue P e x ≠ 0) :
    IsOpen {x | ∀ e, testValue P e (pin b z x) ≠ 0} ∧
      Dense {x | ∀ e, testValue P e (pin b z x) ≠ 0} := by
  let S (e : Fin k ↪ α) : Set (α → ℂ) := {x | testValue P e (pin b z x) ≠ 0}
  have hS : {x | ∀ e, testValue P e (pin b z x) ≠ 0} = ⋂ e, S e := by
    ext x
    simp [S]
  have ho (e : Fin k ↪ α) : IsOpen (S e) := open_pinned_test P e b z
  have hd (e : Fin k ↪ α) : Dense (S e) := dense_pinned_test P e b z (hw e)
  rw [hS]
  refine ⟨isOpen_iInter_of_finite ho, ?_⟩
  rw [← sInter_range]
  exact (Set.finite_range S).dense_sInter (by simpa) (by simpa)

private def Configuration {α : Type*} (x : α → ℂ) : Prop :=
  (∀ e, testValue distinctTest e x ≠ 0) ∧
  (∀ e, testValue collinearTest e x ≠ 0) ∧
  (∀ e, testValue parallelTest e x ≠ 0) ∧
  (∀ e, testValue concurrentTest e x ≠ 0)

private theorem open_dense_configurations {α : Type*} [Finite α] [DecidableEq α]
    (b : α) (z : ℂ) :
    IsOpen {x | Configuration (pin b z x)} ∧ Dense {x | Configuration (pin b z x)} := by
  have h₁ := open_dense_tests distinctTest b z fun e => by
    apply test_witness _ e b z ![0, 1]
    · norm_num [distinct_eval]
    · intro x s
      simp [distinct_eval]
  have h₂ := open_dense_tests collinearTest b z fun e => by
    apply test_witness _ e b z ![0, 1, Complex.I]
    · norm_num [collinear_eval, determinant]
    · intro x s
      simp [collinear_eval, add_sub_add_right_eq_sub]
  have h₃ := open_dense_tests parallelTest b z fun e => by
    apply test_witness _ e b z ![0, 1, 0, Complex.I]
    · norm_num [parallel_eval, determinant]
    · intro x s
      simp [parallel_eval, add_sub_add_right_eq_sub]
  have h₄ := open_dense_tests concurrentTest b z fun e => by
    apply test_witness _ e b z ![0, 1, 0, Complex.I, 1, 1 + Complex.I]
    · norm_num [concurrent_eval, lineConcurrency, determinant]
    · intro x s
      simp [concurrent_eval, lineConcurrency, add_sub_add_right_eq_sub]
  refine ⟨h₁.1.inter (h₂.1.inter (h₃.1.inter h₄.1)), ?_⟩
  exact h₁.2.inter_of_isOpen_left (h₂.2.inter_of_isOpen_left
    (h₃.2.inter_of_isOpen_left h₄.2 h₃.1) h₂.1) h₁.1

private def listEmbedding {α : Type*} (l : List α) (h : l.Nodup) : Fin l.length ↪ α :=
  ⟨l.get, h.injective_get⟩

private theorem config_injective {α : Type*} {x : α → ℂ} (hx : Configuration x) :
    Function.Injective x := by
  intro a b hab
  by_contra hne
  let e : Fin 2 ↪ α := listEmbedding [a, b] (by simp [hne])
  have h := hx.1 e
  rw [distinct_eval] at h
  exact h (by change (x b).re - (x a).re = 0; rw [hab, sub_self])

private theorem config_noncollinear {α : Type*} {x : α → ℂ} (hx : Configuration x)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    determinant (x b - x a) (x c - x a) ≠ 0 := by
  let e : Fin 3 ↪ α := listEmbedding [a, b, c] (by simp [hab, hac, hbc])
  exact (collinear_eval e x) ▸ hx.2.1 e

private theorem config_nonparallel {α : Type*} {x : α → ℂ} (hx : Configuration x)
    {a b c d : α} (hn : [a, b, c, d].Nodup) :
    determinant (x b - x a) (x d - x c) ≠ 0 := by
  let e : Fin 4 ↪ α := listEmbedding [a, b, c, d] hn
  exact (parallel_eval e x) ▸ hx.2.2.1 e

private theorem config_nonconcurrent {α : Type*} {x : α → ℂ} (hx : Configuration x)
    {a b c d e f : α} (hn : [a, b, c, d, e, f].Nodup) :
    lineConcurrency (x a) (x b) (x c) (x d) (x e) (x f) ≠ 0 := by
  let emb : Fin 6 ↪ α := listEmbedding [a, b, c, d, e, f] hn
  exact (concurrent_eval emb x) ▸ hx.2.2.2 emb

private theorem determinant_line_self (a b c : ℂ) (s : ℝ) :
    determinant (b - a) (AffineMap.lineMap a b s - c) = determinant (b - a) (a - c) := by
  simp [AffineMap.lineMap_apply_module', determinant, Complex.real_smul]
  ring

private theorem lineConcurrency_eq_zero {a b c d e f z : ℂ} {s t r : ℝ}
    (hs : AffineMap.lineMap a b s = z) (ht : AffineMap.lineMap c d t = z)
    (hr : AffineMap.lineMap e f r = z) :
    lineConcurrency a b c d e f = 0 := by
  have h₁ := determinant_line_self c d a t
  have h₂ := determinant_line_self e f a r
  rw [ht, ← hs] at h₁
  rw [hr, ← hs] at h₂
  have hline (x y : ℂ) :
      determinant (y - x) (AffineMap.lineMap a b s - a) =
        s * determinant (y - x) (b - a) := by
    simp [AffineMap.lineMap_apply_module', determinant, Complex.real_smul]
    ring
  rw [hline] at h₁ h₂
  rw [lineConcurrency, ← h₁, ← h₂]
  ring

private theorem segments_subsingleton_of_det {a b c d : ℂ}
    (hdet : determinant (b - a) (d - c) ≠ 0) :
    (segment ℝ a b ∩ segment ℝ c d).Subsingleton := by
  intro x hx y hy
  obtain ⟨s, _, hs⟩ := (segment_eq_image_lineMap ℝ a b ▸ hx.1)
  obtain ⟨t, _, ht⟩ := (segment_eq_image_lineMap ℝ a b ▸ hy.1)
  obtain ⟨r, _, hr⟩ := (segment_eq_image_lineMap ℝ c d ▸ hx.2)
  obtain ⟨w, _, hw⟩ := (segment_eq_image_lineMap ℝ c d ▸ hy.2)
  have hr' := determinant_line_self c d a r
  have hw' := determinant_line_self c d a w
  rw [hr, ← hs] at hr'
  rw [hw, ← ht] at hw'
  have hl (u : ℝ) : determinant (d - c) (AffineMap.lineMap a b u - a) =
      -u * determinant (b - a) (d - c) := by
    simp [AffineMap.lineMap_apply_module', determinant, Complex.real_smul]
    ring
  rw [hl] at hr' hw'
  have h : s = t := neg_injective (mul_right_cancel₀ hdet (hr'.trans hw'.symm))
  rw [← hs, ← ht, h]

private theorem vertex_not_openSegment {α : Type*} {x : α → ℂ}
    (hx : Configuration x) {a b : α} (hab : a ≠ b) (c : α) :
    x c ∉ openSegment ℝ (x a) (x b) := by
  rw [openSegment_eq_image_lineMap]
  rintro ⟨t, ht, he⟩
  have hi := AffineMap.lineMap_injective ℝ (fun h => hab (config_injective hx h))
  by_cases hca : c = a
  · subst c
    have h := hi (he.trans (AffineMap.lineMap_apply_zero _ _).symm)
    exact ht.1.ne h.symm
  by_cases hcb : c = b
  · subst c
    have h := hi (he.trans (AffineMap.lineMap_apply_one _ _).symm)
    exact ht.2.ne h
  apply config_noncollinear hx hab (Ne.symm hca) (Ne.symm hcb)
  rw [← he, determinant_line_self]
  simp [determinant]

private def cyclicNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, hn⟩

private theorem cyclicNext_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cyclicNext (by omega : 0 < n) i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  unfold cyclicNext at h'
  split at h'
  · simp at h'
  · simp at h'
    omega

private theorem cyclicNext_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (cyclicNext hn) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  unfold cyclicNext at h'
  split at h' <;> split at h' <;> simp at h' <;> omega

private theorem cyclicNext_twice_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cyclicNext (by omega : 0 < n) (cyclicNext (by omega : 0 < n) i) ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  unfold cyclicNext at h'
  split at h' <;> split at * <;> simp_all <;> omega

private def closeVertices {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) (i : Fin (n + 1)) : ℂ :=
  if h : i.val < n then x ⟨i.val, h⟩ else x ⟨0, hn⟩

@[simp] private theorem closeVertices_castSucc {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ)
    (i : Fin n) : closeVertices hn x i.castSucc = x i := by
  simp [closeVertices, i.isLt]

@[simp] private theorem closeVertices_succ {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ)
    (i : Fin n) : closeVertices hn x i.succ = x (cyclicNext hn i) := by
  by_cases h : i.val + 1 < n <;> simp [closeVertices, cyclicNext, h]

@[simp] private theorem closeVertices_last {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) :
    closeVertices hn x (Fin.last n) = x ⟨0, hn⟩ := by
  simp [closeVertices]

@[simp] private theorem closeVertices_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) :
    closeVertices hn x 0 = x ⟨0, hn⟩ := by
  simp [closeVertices, hn]

private theorem cyclic_direction_det {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℂ}
    (hx : Configuration x) {i j : Fin n} (hij : i ≠ j) :
    determinant (x (cyclicNext (by omega : 0 < n) i) - x i)
      (x (cyclicNext (by omega : 0 < n) j) - x j) ≠ 0 := by
  let N := cyclicNext (by omega : 0 < n)
  change determinant (x (N i) - x i) (x (N j) - x j) ≠ 0
  have hi : i ≠ N i := Ne.symm (cyclicNext_ne hn i)
  have hj : j ≠ N j := Ne.symm (cyclicNext_ne hn j)
  have hnext : N i ≠ N j := fun h => hij (cyclicNext_injective _ h)
  by_cases h₁ : N i = j
  · have h₂ : i ≠ N j := by
      rw [← h₁]
      exact Ne.symm (cyclicNext_twice_ne hn i)
    rw [h₁]
    have hdet := config_noncollinear hx hij h₂ hj
    convert hdet using 1
    simp [determinant]
    ring
  by_cases h₂ : i = N j
  · rw [← h₂]
    have hdet := config_noncollinear hx (Ne.symm hij) (Ne.symm h₁) hi
    have he : determinant (x (N i) - x i) (x i - x j) =
        -determinant (x i - x j) (x (N i) - x j) := by
      simp [determinant]
      ring
    simpa [he] using hdet
  exact config_nonparallel hx (by simp [hi, hj, hij, h₁, h₂, hnext])

private theorem configuration_generalPosition {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℂ}
    (hx : Configuration x) : GeneralPosition (closeVertices (by omega : 0 < n) x) := by
  have hn' : 0 < n := by omega
  let N := cyclicNext hn'
  let v := closeVertices hn' x
  change GeneralPosition v
  have hvertex (i : Fin n) (j : Fin (n + 1)) : v j ∉ edgeInterior v i := by
    simp only [edgeInterior, v, closeVertices_castSucc, closeVertices_succ]
    unfold closeVertices
    split <;> apply vertex_not_openSegment hx (Ne.symm (cyclicNext_ne hn i))
  have hdet (i j : Fin n) (hij : i ≠ j) :
      determinant (v i.succ - v i.castSucc) (v j.succ - v j.castSucc) ≠ 0 := by
    simpa [v] using cyclic_direction_det hn hx hij
  have hs (i j : Fin n) (hij : i ≠ j) : (edge v i ∩ edge v j).Subsingleton :=
    segments_subsingleton_of_det (hdet i j hij)
  refine ⟨by simpa [v] using config_injective hx, hs, hvertex,
    fun i j _ hij _ _ => hdet i j hij, ?_⟩
  intro i j k z hij hik hjk hzi hzj hzk
  have hadj (a b : Fin n) (hab : a ≠ b) (ha : z ∈ edgeInterior v a)
      (hb : z ∈ edgeInterior v b) : N a ≠ b := by
    intro h
    have he : v a.succ = v b.castSucc := by simp [v, ← h, N]
    have hv : v a.succ ∈ edge v a ∩ edge v b :=
      ⟨right_mem_segment ℝ _ _, he ▸ left_mem_segment ℝ _ _⟩
    have hzc : z ∈ edge v a ∩ edge v b :=
      ⟨openSegment_subset_segment ℝ _ _ ha, openSegment_subset_segment ℝ _ _ hb⟩
    exact hvertex a a.succ ((hs a b hab hv hzc).symm ▸ ha)
  have hh (a b : Fin n) (hab : a ≠ b) : N a ≠ N b :=
    fun h => hab (cyclicNext_injective _ h)
  have hn₆ : [i, N i, j, N j, k, N k].Nodup := by
    simp [hij, hik, hjk, hh i j hij, hh i k hik, hh j k hjk,
      Ne.symm (cyclicNext_ne hn i), Ne.symm (cyclicNext_ne hn j),
      Ne.symm (cyclicNext_ne hn k),
      hadj i j hij hzi hzj, Ne.symm (hadj j i (Ne.symm hij) hzj hzi),
      hadj i k hik hzi hzk, Ne.symm (hadj k i (Ne.symm hik) hzk hzi),
      hadj j k hjk hzj hzk, Ne.symm (hadj k j (Ne.symm hjk) hzk hzj), N]
  have hzi' := hzi
  rw [edgeInterior, openSegment_eq_image_lineMap] at hzi'
  obtain ⟨s, _, hsz⟩ := hzi'
  have hzj' := hzj
  rw [edgeInterior, openSegment_eq_image_lineMap] at hzj'
  obtain ⟨t, _, htz⟩ := hzj'
  have hzk' := hzk
  rw [edgeInterior, openSegment_eq_image_lineMap] at hzk'
  obtain ⟨r, _, hrz⟩ := hzk'
  exact config_nonconcurrent hx hn₆
    (by simpa [v, N] using lineConcurrency_eq_zero hsz htz hrz)

private theorem exists_general_perturbation {U : Set ℂ} {u : U} (p : Path u u)
    {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin n → ℂ, x ⟨0, by omega⟩ = (u : ℂ) ∧ Configuration x ∧
      (∀ i : Fin (n + 1), dist (closeVertices (by omega : 0 < n) x i) (p (knot i) : ℂ) < ε) ∧
      ∀ i : Fin (n + 1), 0 < i.val → i.val < n →
        ∃ a b : ℚ, (closeVertices (by omega : 0 < n) x i).re = (a : ℝ) ∧
          (closeVertices (by omega : 0 < n) x i).im = (b : ℝ) := by
  have hn' : 0 < n := by omega
  let b : Fin n := ⟨0, hn'⟩
  let S : Set (Fin n → ℂ) := {x | ∀ i : Fin n,
    pin b u.val x i ∈ Metric.ball (p (knot i.castSucc) : ℂ) ε}
  have hS : IsOpen S := by
    change IsOpen {x | ∀ i : Fin n, pin b u.val x i ∈ Metric.ball (p (knot i.castSucc) : ℂ) ε}
    rw [show {x : Fin n → ℂ | ∀ i : Fin n,
      pin b u.val x i ∈ Metric.ball (p (knot i.castSucc) : ℂ) ε} =
        ⋂ i : Fin n, (fun x : Fin n → ℂ => pin b u.val x i) ⁻¹'
          Metric.ball (p (knot i.castSucc) : ℂ) ε by ext; simp]
    apply isOpen_iInter_of_finite
    intro i
    apply Metric.isOpen_ball.preimage
    by_cases h : i = b
    · simpa [pin, h] using
        (continuous_const : Continuous (fun _ : Fin n → ℂ => (u : ℂ)))
    · simpa [pin, h] using continuous_apply i
  have hS_ne : S.Nonempty := by
    refine ⟨fun i => p (knot i.castSucc), ?_⟩
    intro i
    by_cases h : i = b
    · subst i
      have hb : b.castSucc = 0 := Fin.ext rfl
      simpa [pin, hb, knot_zero] using hε
    · simpa [pin, h] using hε
  obtain ⟨hO, hD⟩ := open_dense_configurations b u.val
  have hDR : DenseRange (fun a : Fin n → ℚ × ℚ => rationalComplex ∘ a) :=
    DenseRange.piMap (fun _ => denseRange_rationalComplex)
  obtain ⟨c, hc⟩ := hDR.exists_mem_open (hS.inter hO) (hD.inter_open_nonempty S hS hS_ne)
  let x := pin b u.val (rationalComplex ∘ c)
  refine ⟨x, by change x b = _; simp [x, pin], hc.2, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val, hi⟩
      have hj : j.castSucc = i := Fin.ext rfl
      have hh := hc.1 j
      rw [hj] at hh
      simpa [closeVertices, hi, j, x] using hh
    · have hi' : i = Fin.last n := Fin.ext (by change i.val = n; have := i.isLt; omega)
      subst i
      simpa [knot_last hn', x, pin, b] using hε
  · intro i hi₀ hi₁
    let j : Fin n := ⟨i.val, hi₁⟩
    have hj : j ≠ b := by intro h; have := congrArg Fin.val h; exact hi₀.ne' this
    refine ⟨(c j).1, (c j).2, ?_, ?_⟩ <;>
      simp [closeVertices, hi₁, x, pin, show (⟨i.val, hi₁⟩ : Fin n) ≠ b from hj,
        rationalComplex, Complex.equivRealProdCLM_symm_apply, j]

theorem polygonalRepresentative_conditional : LoopModelsSpec.polygonalRepresentative_type := by
  intro U hU u p
  obtain ⟨n, hn, ε, hε, hap⟩ := exists_polygon_approximation hU.2.1 p
  have hn' : 0 < n := by omega
  obtain ⟨x, hx₀, hx, hclose, hrat⟩ := exists_general_perturbation p hn hε
  let v := closeVertices hn' x
  obtain ⟨q, hpq, hpoly⟩ := hap v (by simpa [v] using hx₀) (by simpa [v] using hx₀) hclose
  have hgen : GeneralPosition v := configuration_generalPosition hn hx
  refine ⟨q, n, v, hpq, hpoly, hgen, hrat, finite_coincidences hpoly ?_ hgen.2.1⟩
  intro i
  simpa [v] using fun h : x i = x (cyclicNext hn' i) =>
    (cyclicNext_ne hn i) ((config_injective hx h).symm)

theorem countableBasedLoops_conditional : LoopModelsSpec.countableBasedLoops_type := by
  intro U hU u
  classical
  let Code := Σ n : ℕ, Fin (n + 1) → ℚ × ℚ
  let Valid := {c : Code // ∃ q : Path u u, Polygonal q (decodedVertices u c.2)}
  let representative (c : Valid) : Path.Homotopic.Quotient u u :=
    Path.Homotopic.Quotient.mk c.property.choose
  apply Function.Surjective.countable (f := representative)
  intro a
  induction a using Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨q, n, v, hpq, hpoly, _, hrat, _⟩ :=
      polygonalRepresentative_conditional U hU u p
    have h (i : Fin (n + 1)) : ∃ ab : ℚ × ℚ,
        decodedVertices u (fun _ : Fin (n + 1) => ab) i = v i := by
      by_cases hi : i = 0 ∨ i = Fin.last n
      · refine ⟨(0, 0), ?_⟩
        rw [decodedVertices, ite_eq_left hi]
        rcases hi with rfl | rfl
        · exact hpoly.2.1.symm
        · exact hpoly.2.2.1.symm
      · have hi₀ : 0 < i.val := by
          by_contra! h
          exact hi (Or.inl (Fin.ext (by simpa using h)))
        have hi₁ : i.val < n := by
          by_contra! h
          have hn : i.val ≤ n := Nat.le_of_lt_succ i.isLt
          exact hi (Or.inr (Fin.ext (Nat.le_antisymm hn h)))
        obtain ⟨r, s, hr, hs⟩ := hrat i hi₀ hi₁
        refine ⟨(r, s), ?_⟩
        rw [decodedVertices, ite_eq_right hi]
        apply Complex.ext <;> simp [rationalComplex, Complex.equivRealProdCLM_symm_apply, hr, hs]
    choose code hc using h
    have hv : decodedVertices u code = v := by
      funext i
      exact hc i
    have hq : Polygonal q (decodedVertices u code) := hv.symm ▸ hpoly
    let c : Valid := ⟨⟨n, code⟩, ⟨q, hq⟩⟩
    refine ⟨c, ?_⟩
    change Path.Homotopic.Quotient.mk c.property.choose = Path.Homotopic.Quotient.mk p
    rw [polygonal_unique c.property.choose_spec hq]
    exact Path.Homotopic.Quotient.eq.mpr hpq.symm

end YeChenII

theorem _root_.«YeChenII».«countableBasedLoops» : _root_.«YeChenII».«LoopModelsSpec».«countableBasedLoops_type» :=
  @_root_.«YeChenII».«countableBasedLoops_conditional»
theorem _root_.«YeChenII».«polygonalRepresentative» : _root_.«YeChenII».«LoopModelsSpec».«polygonalRepresentative_type» :=
  @_root_.«YeChenII».«polygonalRepresentative_conditional»
