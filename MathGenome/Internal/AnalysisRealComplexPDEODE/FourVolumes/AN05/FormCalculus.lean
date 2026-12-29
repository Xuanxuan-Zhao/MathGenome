import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FormCalculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

noncomputable section
open TopologicalSpace Finset
open scoped ComplexConjugate ContDiff
namespace FourVolumes.AN05.FormCalculus

theorem decomposition : Expected.decomposition := by
  intro n a
  funext I J
  simp [Finset.sum_apply, basisForm, ite_and]

variable {n : ℕ}

private lemma doubleSign (m : ℕ) : (-1 : ℂ) ^ (m + m) = 1 := by
  rw [← two_mul, pow_mul]
  norm_num

lemma bar_bar (a : CoordForm n ℂ) : barForm (barForm a) = a := by
  funext I J
  simp only [barForm, map_mul, map_pow, map_neg, map_one, starRingEnd_self_apply]
  rw [← mul_assoc, ← pow_add, Nat.mul_comm J.card, doubleSign, one_mul]

private lemma signSwap (i j k l r s : ℕ) :
    (-1 : ℂ)^((i+k)*(j+l)) * (-1 : ℂ)^(s+i*l+r) =
      (-1 : ℂ)^(r+j*k+s) * ((-1 : ℂ)^(i*j) * (-1 : ℂ)^(k*l)) := by
  simp only [← pow_add]
  rw [show (i+k)*(j+l)+(s+i*l+r) = r+j*k+s+(i*j+k*l)+(i*l+i*l) by ring,
    pow_add, doubleSign, mul_one]

lemma bar_wedge (a b : CoordForm n ℂ) :
    barForm (formWedge a b) = formWedge (barForm a) (barForm b) := by
  funext S T
  simp only [barForm, formWedge, wedgeWith, smul_eq_mul, map_sum, map_mul, map_pow,
    map_neg, map_one, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun I hI => sum_congr rfl fun J hJ => ?_
  have h : S.card = I.card + (S \ I).card := by
    rw [card_sdiff_of_subset (mem_powerset.mp hI), Nat.add_sub_of_le (card_le_card (mem_powerset.mp hI))]
  have g : T.card = J.card + (T \ J).card := by
    rw [card_sdiff_of_subset (mem_powerset.mp hJ), Nat.add_sub_of_le (card_le_card (mem_powerset.mp hJ))]
  rw [h, g, ← mul_assoc, signSwap]
  ring

theorem conjugation : Expected.conjugation := by
  intro n a b
  refine ⟨bar_bar a, bar_wedge a b, fun j => ?_⟩
  have h : barForm (dz j) = dzBar j := by
    funext I J
    by_cases hi : I = ∅
    · simp [barForm, dz, dzBar, basisForm, hi]
    · simp [barForm, dz, dzBar, basisForm, hi]
  exact ⟨h, h ▸ bar_bar (dz j)⟩

variable {E : Type} [AddCommGroup E] [Module ℂ E]

def rankSign (j : Fin n) (J : Finset (Fin n)) :=
  (-1 : ℂ) ^ (J.filter (· < j)).card

lemma rankSign_erase (j : Fin n) (J : Finset (Fin n)) :
    rankSign j (J.erase j) = rankSign j J := by
  simp [rankSign, filter_erase, erase_eq_of_notMem]

lemma rankSign_insert (i j : Fin n) (J : Finset (Fin n)) (hi : i ∉ J) :
    rankSign j (insert i J) = if i < j then -rankSign j J else rankSign j J := by
  by_cases h : i < j <;> simp [rankSign, filter_insert, h, hi, pow_succ]

lemma rankSign_mul (j : Fin n) (J : Finset (Fin n)) :
    rankSign j J * rankSign j J = 1 := by
  unfold rankSign
  rw [← pow_add, doubleSign]

lemma createBar (j : Fin n) (a : CoordForm n E) (I J : Finset (Fin n)) :
    leftWedge (dzBar j) a I J =
    if j ∈ J then ((-1 : ℂ)^I.card * rankSign j J) • a I (J.erase j) else 0 := by
  simp [leftWedge, wedgeWith, dzBar, basisForm, ite_and, formInversions,
    sdiff_singleton_eq_erase, pow_add, rankSign, filter_erase,
    erase_eq_of_notMem]

lemma destroyBar (j : Fin n) (a : CoordForm n E) (I J : Finset (Fin n)) :
    signedZBar j a I J =
    if j ∈ J then 0 else ((-1 : ℂ)^I.card * rankSign j J) • a I (insert j J) := by
  simp [signedZBar, pow_add, rankSign]

lemma rankSign_cross {i j : Fin n} {J : Finset (Fin n)} (hi : i ∉ J) (hj : j ∈ J) :
    rankSign i J * rankSign j (insert i J) =
      -(rankSign j J * rankSign i (J.erase j)) := by
  rw [rankSign_insert i j J hi]
  have e := rankSign_insert j i (J.erase j) (notMem_erase _ _)
  rw [insert_erase hj] at e
  rw [e]
  rcases lt_or_gt_of_ne (show i ≠ j from by rintro rfl; contradiction) with h|h
  · simp [h, not_lt.mpr h.le, mul_comm]
  · simp [h, not_lt.mpr h.le, mul_comm]

lemma squareSign (m : ℕ) (j : Fin n) (J : Finset (Fin n)) :
    ((-1 : ℂ)^m * rankSign j J) * ((-1 : ℂ)^m * rankSign j J) = 1 := by
  rw [mul_mul_mul_comm, rankSign_mul, mul_one, ← pow_add, doubleSign]

lemma coordinateCAR (i j : Fin n) (a : CoordForm n E) :
    signedZBar i (leftWedge (dzBar j) a) + leftWedge (dzBar j) (signedZBar i a) =
      if i = j then a else 0 := by
  funext I J
  by_cases h : i = j
  · subst i
    by_cases hj : j ∈ J
    · simp [destroyBar, createBar, hj, rankSign_erase, smul_smul, squareSign]
    · simp [destroyBar, createBar, hj, rankSign_insert j j J hj, erase_insert hj,
        smul_smul, squareSign]
  · by_cases hi : i ∈ J
    · simp [destroyBar, createBar, hi, h]
    by_cases hj : j ∈ J
    · simp only [Pi.add_apply, destroyBar, createBar, ite_eq_right h, Pi.zero_apply,
        ite_eq_right hi, ite_eq_left hj, ite_eq_left (mem_insert_of_mem hj), erase_insert_of_ne h,
        ite_eq_right (show i ∉ J.erase j by simp [hi]), smul_smul]
      rw [mul_mul_mul_comm, rankSign_cross hi hj, mul_neg, neg_smul,
        mul_mul_mul_comm ((-1 : ℂ)^I.card) (rankSign j J), neg_add_cancel]
    · simp [destroyBar, createBar, hi, hj, h, Ne.symm h]

def wedgeLinear : CoordForm n ℂ →ₗ[ℂ] CoordForm n E →ₗ[ℂ] CoordForm n E where
  toFun a := {
    toFun := leftWedge a
    map_add' := by
      intro b c
      funext I J
      simp [leftWedge, wedgeWith, smul_add, sum_add_distrib]
    map_smul' := by
      intro c b
      funext I J
      simp [leftWedge, wedgeWith, smul_sum, smul_comm c] }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    funext I J
    simp [leftWedge, wedgeWith, add_smul, smul_add, sum_add_distrib]
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro b
    funext I J
    simp [leftWedge, wedgeWith, smul_sum, mul_smul, smul_comm c]

def interiorLinear (i : Fin n) : CoordForm n E →ₗ[ℂ] CoordForm n E where
  toFun := signedZBar i
  map_add' := by
    intro a b
    funext I J
    by_cases h : i ∈ J <;> simp [destroyBar, h, smul_add]
  map_smul' := by
    intro c a
    funext I J
    by_cases h : i ∈ J <;> simp [destroyBar, h, smul_comm c]

theorem anticommutator : Expected.anticommutator := by
  intro n E _ _ u a
  change (∑ i, conj (u i) • interiorLinear i (wedgeLinear (barCovector u) a)) +
    wedgeLinear (barCovector u) (∑ i, conj (u i) • interiorLinear i a) = _
  simp only [barCovector, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_sum, sum_smul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, sum_eq_single i]
  · rw [← smul_add, ← smul_add, ← mul_smul]
    exact congrArg ((conj (u i) * u i) • ·) (by simpa using! coordinateCAR i i a)
  · intro j _ h
    rw [← smul_add, ← smul_add]
    have hh := coordinateCAR i j a
    rw [ite_eq_right (Ne.symm h)] at hh
    exact (congrArg (fun x => conj (u i) • u j • x) hh).trans (by simp)
  · simp

lemma splitTerm (i : Fin n) (x y : CoordForm n E) :
    leftWedge (dx i) x + leftWedge (dy i) y =
      leftWedge (dz i) ((2 : ℂ)⁻¹ • (x - Complex.I • y)) +
      leftWedge (dzBar i) ((2 : ℂ)⁻¹ • (x + Complex.I • y)) := by
  change wedgeLinear (dx i) x + wedgeLinear (dy i) y =
    wedgeLinear (dz i) _ + wedgeLinear (dzBar i) _
  have h : (2 * Complex.I)⁻¹ = -(2 : ℂ)⁻¹ * Complex.I := by
    rw [mul_inv, Complex.inv_I]
    ring
  simp only [dx, dy, h, map_smul, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply]
  module

lemma formD_split (a : FunctionForm n) : formD a = formDel a + formDelBar a := by
  unfold formD formDel formDelBar formDerivative
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [splitTerm]
  congr 1 <;> congr 1 <;> funext I J z <;>
    simp [partialZ, partialZBar, div_eq_mul_inv, mul_comm]

lemma distD_split {U : Opens (Cn n)} (a : DistributionForm U) :
    distD a = distDel a + distDelBar a := by
  unfold distD distDel distDelBar formDerivative
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => splitTerm i _ _

lemma createZ (j : Fin n) (a : CoordForm n E) (I J : Finset (Fin n)) :
    leftWedge (dz j) a I J =
    if j ∈ I then rankSign j I • a (I.erase j) J else 0 := by
  simp [leftWedge, wedgeWith, dz, basisForm, ite_and, formInversions,
    sdiff_singleton_eq_erase, rankSign, filter_erase, erase_eq_of_notMem]

lemma eraseSign {i j : Fin n} {J : Finset (Fin n)} (hi : i ∈ J) (hj : j ∈ J)
    (h : i ≠ j) :
    rankSign i J * rankSign j (J.erase i) =
      -(rankSign j J * rankSign i (J.erase j)) := by
  have t := rankSign_insert i j (J.erase i) (notMem_erase _ _)
  have u := rankSign_insert j i (J.erase j) (notMem_erase _ _)
  rw [insert_erase hi] at t
  rw [insert_erase hj] at u
  rw [t, u]
  rcases lt_or_gt_of_ne h with l|l
  · simp [l, not_lt.mpr l.le, mul_comm]
  · simp [l, not_lt.mpr l.le, mul_comm]

lemma zz (i j : Fin n) (a : CoordForm n E) :
    leftWedge (dz i) (leftWedge (dz j) a) =
    -leftWedge (dz j) (leftWedge (dz i) a) := by
  funext I J
  by_cases h : i = j
  · subst j; simp [createZ]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
    simp [createZ, hi, hj, h, Ne.symm h, smul_smul]
  rw [eraseSign hi hj h, erase_right_comm, neg_smul]

lemma bb (i j : Fin n) (a : CoordForm n E) :
    leftWedge (dzBar i) (leftWedge (dzBar j) a) =
    -leftWedge (dzBar j) (leftWedge (dzBar i) a) := by
  funext I J
  by_cases h : i = j
  · subst j; simp [createBar]
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;>
    simp [createBar, hi, hj, h, Ne.symm h, smul_smul]
  rw [mul_mul_mul_comm, eraseSign hi hj h, erase_right_comm, mul_neg, neg_smul,
    mul_mul_mul_comm ((-1 : ℂ)^I.card) (rankSign j J)]

lemma zb (i j : Fin n) (a : CoordForm n E) :
    leftWedge (dz i) (leftWedge (dzBar j) a) =
    -leftWedge (dzBar j) (leftWedge (dz i) a) := by
  funext I J
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;>
    simp [createZ, createBar, hi, hj, smul_smul]
  rw [← card_erase_add_one hi, pow_succ, mul_neg_one, neg_mul, neg_mul, neg_smul,
    neg_neg, mul_comm]
  simp

def liftCoeff (D : E →ₗ[ℂ] E) : CoordForm n E →ₗ[ℂ] CoordForm n E where
  toFun a I J := D (a I J)
  map_add' a b := by funext I J; simp
  map_smul' c a := by funext I J; simp

lemma lift_wedge (D : E →ₗ[ℂ] E) (θ : CoordForm n ℂ) (a : CoordForm n E) :
    liftCoeff D (wedgeLinear θ a) = wedgeLinear θ (liftCoeff D a) := by
  funext I J
  change D (leftWedge θ a I J) = leftWedge θ (fun I J => D (a I J)) I J
  simp [leftWedge, wedgeWith, map_sum]

def exterior (θ : Fin n → CoordForm n ℂ) (D : Fin n → E →ₗ[ℂ] E) :
    CoordForm n E →ₗ[ℂ] CoordForm n E :=
  ∑ i, (wedgeLinear (θ i)).comp (liftCoeff (D i))

lemma exterior_apply (θ : Fin n → CoordForm n ℂ) (D : Fin n → E →ₗ[ℂ] E) (a : CoordForm n E) :
    exterior θ D a = ∑ i, wedgeLinear (θ i) (liftCoeff (D i) a) := by
  simp [exterior]

lemma exterior_anti (θ η : Fin n → CoordForm n ℂ) (D F : Fin n → E →ₗ[ℂ] E)
    (ha : ∀ i j (b : CoordForm n E), leftWedge (θ i) (leftWedge (η j) b) =
      -leftWedge (η j) (leftWedge (θ i) b))
    (hc : ∀ i j x, D i (F j x) = F j (D i x)) (a : CoordForm n E) :
    exterior θ D (exterior η F a) = -exterior η F (exterior θ D a) := by
  simp only [exterior_apply, map_sum, lift_wedge, ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : liftCoeff (D i) (liftCoeff (F j) a) = liftCoeff (F j) (liftCoeff (D i) a) :=
    funext fun I => funext fun J => hc i j _
  rw [h]
  exact ha i j _


variable {U : Opens (Cn n)}

lemma smoothLine_comm (f : Cn n → ℂ) (hf : ContDiff ℝ ∞ f) (v w x : Cn n) :
    lineDeriv ℝ (fun y => lineDeriv ℝ f y v) x w =
    lineDeriv ℝ (fun y => lineDeriv ℝ f y w) x v := by
  have e (a b : Cn n) : lineDeriv ℝ (fun y => lineDeriv ℝ f y a) x b =
      fderiv ℝ (fderiv ℝ f) x b a := by
    rw [show (fun y => lineDeriv ℝ f y a) = (fun y => fderiv ℝ f y a) from
      funext fun y => ((hf.differentiable (by simp)) y).lineDeriv_eq_fderiv]
    have d := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
    have h := d.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) a x)
    rw [h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv]
    simp
  rw [e, e]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) w v

lemma test_comm (v w : Cn n) (φ : SmoothTest U ℂ) :
    TestFunction.lineDerivCLM ℂ w (TestFunction.lineDerivCLM ℂ v φ : SmoothTest U ℂ) =
    (TestFunction.lineDerivCLM ℂ v (TestFunction.lineDerivCLM ℂ w φ : SmoothTest U ℂ) :
      SmoothTest U ℂ) := by
  ext x
  have h (a : Cn n) : ⇑(TestFunction.lineDerivCLM ℂ a φ : SmoothTest U ℂ) =
      fun y => lineDeriv ℝ φ y a := by
    funext y
    simp
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    TestFunction.lineDerivCLM_apply_of_le (by simp), h, h]
  exact smoothLine_comm _ φ.contDiff _ _ _

def weakLine (v : Cn n) : ScalarDistribution U ℂ →ₗ[ℂ] ScalarDistribution U ℂ where
  toFun := distDeriv v
  map_add' a b := by ext; simp [distDeriv, add_comm]
  map_smul' c a := by ext; simp [distDeriv]

lemma weakLine_comm (v w : Cn n) (T : ScalarDistribution U ℂ) :
    weakLine v (weakLine w T) = weakLine w (weakLine v T) := by
  ext φ
  change -(-T (TestFunction.lineDerivCLM ℂ w (TestFunction.lineDerivCLM ℂ v φ : SmoothTest U ℂ))) =
    -(-T (TestFunction.lineDerivCLM ℂ v (TestFunction.lineDerivCLM ℂ w φ : SmoothTest U ℂ)))
  rw [test_comm]

def wirtinger (L : Cn n → E →ₗ[ℂ] E) (c : ℂ) (i : Fin n) :=
  (2 : ℂ)⁻¹ • (L (Pi.single i 1) + c • L (Pi.single i Complex.I))

lemma wirtinger_comm (L : Cn n → E →ₗ[ℂ] E)
    (hc : ∀ v w x, L v (L w x) = L w (L v x)) (c d : ℂ) (i j : Fin n) (x : E) :
    wirtinger L c i (wirtinger L d j x) = wirtinger L d j (wirtinger L c i x) := by
  simp only [wirtinger, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add]
  simp only [hc]
  module

lemma nil_of_anti (x : E) (h : x = -x) : x = 0 := by
  have t : (2 : ℂ) • x = 0 := by rw [two_smul, ← sub_neg_eq_add, ← h, sub_self]
  exact (smul_eq_zero.mp t).resolve_left (by norm_num)

/- The exterior calculus of a commuting family of real directional derivatives. -/
lemma complexIdentities (L : Cn n → E →ₗ[ℂ] E)
    (hc : ∀ v w x, L v (L w x) = L w (L v x)) (a : CoordForm n E) :
    let P := exterior dz (wirtinger L (-Complex.I))
    let B := exterior dzBar (wirtinger L Complex.I)
    let D := P + B
    let C := (Complex.I / 2) • (B - P)
    D (D a) = 0 ∧ P (P a) = 0 ∧ B (B a) = 0 ∧ C (C a) = 0 ∧
      D (C a) = Complex.I • P (B a) ∧ C (D a) = -(D (C a)) := by
  intro P B D C
  have hp : P (P a) = 0 := nil_of_anti _ (exterior_anti dz dz _ _ zz
    (wirtinger_comm L hc (-Complex.I) (-Complex.I)) a)
  have hb : B (B a) = 0 := nil_of_anti _ (exterior_anti dzBar dzBar _ _ bb
    (wirtinger_comm L hc Complex.I Complex.I) a)
  have hm : P (B a) = -B (P a) := exterior_anti dz dzBar _ _ zb
    (wirtinger_comm L hc (-Complex.I) Complex.I) a
  refine ⟨?_, hp, hb, ?_, ?_, ?_⟩ <;>
    simp only [D, C, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      map_add, map_sub, map_smul, hp, hb, hm] <;> module

lemma distDel_eq_exterior : distDel (Ω := U) =
    ⇑(exterior dz (wirtinger (weakLine (U := U)) (-Complex.I))) := by
    funext b
    rw [exterior_apply]
    unfold distDel formDerivative
    refine sum_congr rfl fun i _ => ?_
    change leftWedge (dz i) (fun I J => distZ i (b I J)) =
      leftWedge (dz i) (fun I J => wirtinger weakLine (-Complex.I) i (b I J))
    simp only [wirtinger, LinearMap.smul_apply, LinearMap.add_apply, neg_smul, ← sub_eq_add_neg]
    rfl

lemma distDelBar_eq_exterior : distDelBar (Ω := U) =
    ⇑(exterior dzBar (wirtinger (weakLine (U := U)) Complex.I)) := by
    funext b
    rw [exterior_apply]
    rfl

theorem distributionIdentities : Expected.distributionIdentities := by
  intro n U a
  refine ⟨distD_split a, ?_⟩
  simp only [distD_split, distDc, distDel_eq_exterior, distDelBar_eq_exterior]
  exact complexIdentities weakLine weakLine_comm a

open Filter Metric
open scoped Topology

/- A single cutoff realizes all coefficients as test functions near the given point. -/
lemma localTests (a : FunctionForm n) (ha : SmoothFormOn U a) (x : Cn n) (hx : x ∈ U) :
    ∃ (V : Opens (Cn n)) (b : TestForm U), x ∈ V ∧
      ∀ I J, Set.EqOn (a I J) (b I J) V := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx)
  let g : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have hg : tsupport g ⊆ (U : Set (Cn n)) := g.tsupport_eq ▸ h
  let f := fun I J => ⇑g • a I J
  have hf (I J : Finset (Fin n)) : ContDiff ℝ ∞ (f I J) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact g.contDiffAt.smul ((ha I J y hy).contDiffAt (U.isOpen.mem_nhds hy))
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@hg y) hy)
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hz] with z hz'
      simp [f, show g z = 0 from hz']
  let b : TestForm U := fun I J => {
    toFun := f I J
    contDiff' := hf I J
    hasCompactSupport' := g.hasCompactSupport.smul_right
    tsupport_subset' := (tsupport_smul_subset_left _ _).trans hg }
  refine ⟨⟨ball x g.rIn, isOpen_ball⟩, b, mem_ball_self g.rIn_pos, ?_⟩
  intro I J y hy
  change a I J y = g y • a I J y
  rw [g.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]

def testLine (v : Cn n) : SmoothTest U ℂ →ₗ[ℂ] SmoothTest U ℂ :=
  (TestFunction.lineDerivCLM ℂ v).toLinearMap

def realize : TestForm U →ₗ[ℂ] FunctionForm n where
  toFun b I J := ⇑(b I J)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma realize_wedge (θ : CoordForm n ℂ) (b : TestForm U) :
    realize (wedgeLinear θ b) = leftWedge θ (realize b) := by
  funext I J x
  let L : SmoothTest U ℂ →ₗ[ℂ] ℂ := {
    toFun := fun f => f x
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  change L (leftWedge θ b I J) = leftWedge θ (fun I J x => b I J x) I J x
  simp only [leftWedge, wedgeWith, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  rfl

def localRep (V : Opens (Cn n)) (a : FunctionForm n) (b : TestForm U) :=
  agreesOn V a (realize b)

lemma localRep.extDeriv {V : Opens (Cn n)} {a : FunctionForm n} {b : TestForm U}
    (_h : localRep V a b) (θ : Fin n → CoordForm n ℂ)
    (F : Fin n → (Cn n → ℂ) → Cn n → ℂ) (G : Fin n → SmoothTest U ℂ →ₗ[ℂ] SmoothTest U ℂ)
    (e : ∀ i I J, Set.EqOn (F i (a I J)) (G i (b I J)) V) :
    localRep V (formDerivative θ F a) (exterior θ G b) := by
  intro I J x hx
  simp only [formDerivative, exterior_apply, map_sum, realize_wedge, Finset.sum_apply,
    leftWedge, wedgeWith, Pi.smul_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun K _ => sum_congr rfl fun L _ =>
    congrArg (fun z => _ • ((θ i K L) • z)) (e i _ _ hx)

namespace localRep
variable {V : Opens (Cn n)} {a : FunctionForm n} {b : TestForm U}

lemma line (h : localRep V a b) (v : Cn n) (I J : Finset (Fin n)) (x : Cn n) (hx : x ∈ V) :
    lineDeriv ℝ (a I J) x v = testLine v (b I J) x := by
  have e : a I J =ᶠ[𝓝 x] ⇑(b I J) := by
    filter_upwards [V.isOpen.mem_nhds hx] with y hy using h I J hy
  rw [e.lineDeriv_eq]
  exact (TestFunction.lineDerivCLM_apply_of_le (by simp)).symm

abbrev P (U : Opens (Cn n)) := exterior dz (wirtinger (testLine (U := U)) (-Complex.I))
abbrev B (U : Opens (Cn n)) := exterior dzBar (wirtinger (testLine (U := U)) Complex.I)
abbrev D (U : Opens (Cn n)) := P U + B U
abbrev C (U : Opens (Cn n)) := (Complex.I / 2) • (B U - P U)

lemma del (h : localRep V a b) : localRep V (formDel a) (P U b) := by
  apply h.extDeriv
  intro i I J x hx
  simp only [partialZ, partialX, partialY, h.line _ I J x hx, wirtinger,
    LinearMap.smul_apply, LinearMap.add_apply, neg_smul]
  change _ = (2 : ℂ)⁻¹ * (_ + - (Complex.I * _))
  ring

lemma bar (h : localRep V a b) : localRep V (formDelBar a) (B U b) := by
  apply h.extDeriv
  intro i I J x hx
  simp only [partialZBar, partialX, partialY, h.line _ I J x hx, wirtinger,
    LinearMap.smul_apply, LinearMap.add_apply]
  change _ = (2 : ℂ)⁻¹ * (_ + Complex.I * _)
  ring

lemma d (h : localRep V a b) : localRep V (formD a) (D U b) := by
  rw [formD_split]
  intro I J x hx
  exact congrArg₂ (· + ·) (h.del I J hx) (h.bar I J hx)

lemma dc (h : localRep V a b) : localRep V (formDc a) (C U b) := by
  intro I J x hx
  exact congrArg ((Complex.I / 2) • ·) (congrArg₂ (· - ·) (h.bar I J hx) (h.del I J hx))

lemma vanish (h : localRep V a b) (hb : b = 0) : agreesOn V a 0 := by
  subst b
  unfold localRep at h
  rwa [map_zero] at h

end localRep

open localRep in
theorem smoothIdentities : Expected.smoothIdentities := by
  intro n U a ha
  refine ⟨formD_split a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro I J x hx
    obtain ⟨V, b, hxV, h⟩ := localTests a ha x hx
    change localRep V a b at h
    obtain ⟨hd, hp, hb, hc, hm, hn⟩ :=
      complexIdentities testLine (fun v w φ => test_comm w v φ) b
  · exact h.d.d.vanish hd I J hxV
  · exact h.del.del.vanish hp I J hxV
  · exact h.bar.bar.vanish hb I J hxV
  · exact h.dc.dc.vanish hc I J hxV
  · have e := h.dc.d I J hxV
    change (formD (formDc a)) I J x = realize (D U (C U b)) I J x at e
    change D U (C U b) = Complex.I • P U (B U b) at hm
    rw [hm, map_smul] at e
    exact e.trans (congrArg (Complex.I • ·) (h.bar.del I J hxV).symm)
  · have e := h.d.dc I J hxV
    change formDc (formD a) I J x = realize (C U (D U b)) I J x at e
    change C U (D U b) = -(D U (C U b)) at hn
    rw [hn, map_neg] at e
    exact e.trans (congrArg Neg.neg (h.dc.d I J hxV).symm)

/- Insertion into either block of either factor in the ordered wedge basis. -/
section Shuffle
variable {S T I J K L : Finset (Fin n)} {i : Fin n}

omit [Module ℂ E] in
lemma splitSubsets (h : i ∉ S) (f : Finset (Fin n) → E) :
    ∑ I ∈ (insert i S).powerset, f I =
    (∑ I ∈ S.powerset, f I) + ∑ I ∈ S.powerset, f (insert i I) := by
  have aux : ∀ A ∈ S.powerset, i ∉ A := fun _ ha hi => h (mem_powerset.mp ha hi)
  rw [powerset_insert, sum_union, sum_image]
  · intro A hA B hB he
    simpa [erase_insert (aux A hA), erase_insert (aux B hB)] using
      congrArg (fun s : Finset (Fin n) => s.erase i) he
  · rw [disjoint_left]
    intro A hA hB
    obtain ⟨B, _, rfl⟩ := mem_image.mp hB
    exact aux _ hA (mem_insert_self _ _)

def shuffle (I J K L : Finset (Fin n)) :=
  (-1 : ℂ) ^ (formInversions I K + J.card * K.card + formInversions J L)

lemma rankSplit (i : Fin n) (h : I ⊆ S) :
    rankSign i S = rankSign i I * rankSign i (S \ I) := by
  have e : S = I ∪ (S \ I) := (union_sdiff_of_subset h).symm
  unfold rankSign
  conv_lhs => rw [e, filter_union, card_union_of_disjoint (by simp [disjoint_left]; grind), pow_add]

lemma invInsert (hi : i ∉ I) (K : Finset (Fin n)) :
    (-1 : ℂ) ^ formInversions (insert i I) K =
      rankSign i K * (-1 : ℂ) ^ formInversions I K := by
  simp [formInversions, sum_insert hi, pow_add, rankSign]

lemma invRight (hi : i ∉ I) (hk : i ∉ K) :
    (-1 : ℂ) ^ formInversions I (insert i K) =
      ((-1 : ℂ)^I.card * rankSign i I) * (-1 : ℂ)^formInversions I K := by
  have e : formInversions I (insert i K) = formInversions I K + (I.filter (i < ·)).card := by
    unfold formInversions
    rw [show (I.filter (i < ·)).card = ∑ j ∈ I, if i < j then 1 else 0 by simp, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [filter_insert, h, hk]
  have t : I.card = (I.filter (i < ·)).card + (I.filter (· < i)).card := by
    have h : I.filter (fun j => ¬ i < j) = I.filter (· < i) := by
      ext j; simp; grind
    rw [← h, card_filter_add_card_filter_not]
  unfold rankSign
  rw [e, t, pow_add, pow_add, mul_assoc _ _ ((-1 : ℂ) ^ (I.filter (· < i)).card), ← pow_add _ (I.filter (· < i)).card, doubleSign, mul_one, mul_comm]

lemma shuffle_z1 (hi : i ∉ I) (J K L : Finset (Fin n)) :
    shuffle (insert i I) J K L * rankSign i I =
    (rankSign i I * rankSign i K) * shuffle I J K L := by
  simp only [shuffle, pow_add, invInsert hi]; ring

lemma shuffle_b1 (hj : i ∉ J) (I K L : Finset (Fin n)) :
    shuffle I (insert i J) K L * ((-1 : ℂ)^I.card * rankSign i J) =
    ((-1 : ℂ)^(I.card + K.card) * (rankSign i J * rankSign i L)) * shuffle I J K L := by
  simp only [shuffle, card_insert_of_notMem hj, Nat.add_mul, one_mul, pow_add, invInsert hj]; ring

lemma shuffle_z2 (hi : i ∉ I) (hk : i ∉ K) (J L : Finset (Fin n)) :
    (-1 : ℂ)^(I.card + J.card) * (shuffle I J (insert i K) L * rankSign i K) =
    (rankSign i I * rankSign i K) * shuffle I J K L := by
  simp only [shuffle, card_insert_of_notMem hk, Nat.mul_add, mul_one, pow_add, invRight hi hk]
  have h (m : ℕ) : (-1 : ℂ)^m * (-1 : ℂ)^m = 1 := by rw [← pow_add, doubleSign]
  generalize ea : (-1 : ℂ)^I.card = a
  generalize eb : (-1 : ℂ)^J.card = b at *
  have ha : a * a = 1 := by subst a; apply h
  have hb : b * b = 1 := by subst b; apply h
  conv_rhs => arg 1; rw [← mul_one (rankSign i I * rankSign i K), ← ha, ← mul_one (a*a), ← hb]
  ring

lemma shuffle_b2 (hj : i ∉ J) (hl : i ∉ L) (I K : Finset (Fin n)) :
    (-1 : ℂ)^(I.card + J.card) * (shuffle I J K (insert i L) * ((-1 : ℂ)^K.card * rankSign i L)) =
    ((-1 : ℂ)^(I.card + K.card) * (rankSign i J * rankSign i L)) * shuffle I J K L := by
  simp only [shuffle, pow_add, invRight hj hl]
  have h : (-1 : ℂ)^J.card * (-1 : ℂ)^J.card = 1 := by rw [← pow_add, doubleSign]
  generalize eb : (-1 : ℂ)^J.card = b at *
  conv_rhs => arg 1; arg 2; rw [← mul_one (rankSign i J * rankSign i L), ← h]
  ring
end Shuffle

section Bilinear
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable (μ : A →ₗ[ℂ] E →ₗ[ℂ] E) (a : CoordForm n A) (b : CoordForm n E)

def W := wedgeWith (fun x y => μ x y) a b

lemma W_apply (S T : Finset (Fin n)) :
    W μ a b S T = ∑ I ∈ S.powerset, ∑ J ∈ T.powerset,
      shuffle I J (S \ I) (T \ J) • μ (a I J) (b (S \ I) (T \ J)) := rfl

lemma W_z1 (i : Fin n) :
    W μ (leftWedge (dz i) a) b = leftWedge (dz i) (W μ a b) := by
  funext S T
  by_cases h : i ∈ S
  · obtain ⟨R, hi, he⟩ : ∃ R, i ∉ R ∧ S = insert i R :=
      ⟨S.erase i, notMem_erase _ _, (insert_erase h).symm⟩
    subst S
    simp only [createZ, mem_insert_self, ↓reduceIte, erase_insert hi,
      rankSign_insert i i R hi, lt_self_iff_false, W_apply, smul_sum]
    rw [splitSubsets hi]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun I hI => ?_
    have hn : i ∉ I := fun e => hi (mem_powerset.mp hI e)
    have hk : i ∉ R \ I := by simp [hi]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun J hJ => ?_
    simp only [insert_sdiff_insert, sdiff_insert_of_notMem hi, insert_sdiff_of_notMem R hn,
      hn, mem_insert_self, ↓reduceIte, erase_insert hn,
      rankSign_insert i i I hn, lt_self_iff_false,
      map_zero, LinearMap.zero_apply, smul_zero, zero_add, map_smul,
      LinearMap.smul_apply, smul_smul]
    rw [rankSplit i (mem_powerset.mp hI), shuffle_z1 hn]
  · simp only [createZ, h, ↓reduceIte, W_apply]

    refine sum_eq_zero fun I hI => ?_
    refine sum_eq_zero fun J hJ => ?_
    have hn : i ∉ I := fun e => h (mem_powerset.mp hI e)
    simp [hn]

lemma W_z2 (i : Fin n) {p q : ℕ} (ha : HasBidegree p q a) :
    (-1 : ℂ)^(p+q) • W μ a (leftWedge (dz i) b) = leftWedge (dz i) (W μ a b) := by
  funext S T
  by_cases h : i ∈ S
  · obtain ⟨R, hi, he⟩ : ∃ R, i ∉ R ∧ S = insert i R :=
      ⟨S.erase i, notMem_erase _ _, (insert_erase h).symm⟩
    subst S
    simp only [Pi.smul_apply, createZ, mem_insert_self, ↓reduceIte, erase_insert hi,
      rankSign_insert i i R hi, lt_self_iff_false, W_apply, smul_sum]
    rw [splitSubsets hi]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun I hI => ?_
    have hn : i ∉ I := fun e => hi (mem_powerset.mp hI e)
    have hk : i ∉ R \ I := by simp [hi]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun J hJ => ?_
    by_cases hz : a I J = 0
    · simp [hz]
    obtain ⟨rfl, rfl⟩ := ha I J hz
    simp only [insert_sdiff_insert, sdiff_insert_of_notMem hi, insert_sdiff_of_notMem R hn,
      hk, mem_insert_self, ↓reduceIte, erase_insert hk,
      rankSign_insert i i (R \ I) hk, lt_self_iff_false,
      map_zero, smul_zero, add_zero, map_smul,
      smul_smul]
    rw [rankSplit i (mem_powerset.mp hI), shuffle_z2 hn hk]
  · simp only [Pi.smul_apply, createZ, h, ↓reduceIte, W_apply]
    rw [smul_sum]
    refine sum_eq_zero fun I hI => ?_
    rw [smul_sum]
    refine sum_eq_zero fun J hJ => ?_
    have hn : i ∉ I := fun e => h (mem_powerset.mp hI e)
    simp [hn, h]

lemma W_b1 (i : Fin n) :
    W μ (leftWedge (dzBar i) a) b = leftWedge (dzBar i) (W μ a b) := by
  funext S T
  by_cases h : i ∈ T
  · obtain ⟨R, hi, he⟩ : ∃ R, i ∉ R ∧ T = insert i R :=
      ⟨T.erase i, notMem_erase _ _, (insert_erase h).symm⟩
    subst T
    simp only [createBar, mem_insert_self, ↓reduceIte, erase_insert hi,
      rankSign_insert i i R hi, lt_self_iff_false, W_apply, smul_sum]
    refine sum_congr rfl fun I hI => ?_
    rw [splitSubsets hi]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun J hJ => ?_
    have hn : i ∉ J := fun e => hi (mem_powerset.mp hJ e)
    have hk : i ∉ R \ J := by simp [hi]
    simp only [insert_sdiff_insert, sdiff_insert_of_notMem hi, insert_sdiff_of_notMem R hn,
      hn, mem_insert_self, ↓reduceIte, erase_insert hn,
      rankSign_insert i i J hn, lt_self_iff_false,
      map_zero, LinearMap.zero_apply, smul_zero, zero_add, map_smul,
      LinearMap.smul_apply, smul_smul]
    rw [rankSplit i (mem_powerset.mp hJ), shuffle_b1 hn, ← card_sdiff_add_card_eq_card (mem_powerset.mp hI), Nat.add_comm (S \ I).card]
  · simp only [createBar, h, ↓reduceIte, W_apply]

    refine sum_eq_zero fun I hI => ?_
    refine sum_eq_zero fun J hJ => ?_
    have hn : i ∉ J := fun e => h (mem_powerset.mp hJ e)
    simp [hn]

lemma W_b2 (i : Fin n) {p q : ℕ} (ha : HasBidegree p q a) :
    (-1 : ℂ)^(p+q) • W μ a (leftWedge (dzBar i) b) = leftWedge (dzBar i) (W μ a b) := by
  funext S T
  by_cases h : i ∈ T
  · obtain ⟨R, hi, he⟩ : ∃ R, i ∉ R ∧ T = insert i R :=
      ⟨T.erase i, notMem_erase _ _, (insert_erase h).symm⟩
    subst T
    simp only [Pi.smul_apply, createBar, mem_insert_self, ↓reduceIte, erase_insert hi,
      rankSign_insert i i R hi, lt_self_iff_false, W_apply, smul_sum]
    refine sum_congr rfl fun I hI => ?_
    rw [splitSubsets hi]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun J hJ => ?_
    have hn : i ∉ J := fun e => hi (mem_powerset.mp hJ e)
    have hk : i ∉ R \ J := by simp [hi]
    by_cases hz : a I J = 0
    · simp [hz]
    obtain ⟨rfl, rfl⟩ := ha I J hz
    simp only [insert_sdiff_insert, sdiff_insert_of_notMem hi, insert_sdiff_of_notMem R hn,
      hk, mem_insert_self, ↓reduceIte, erase_insert hk,
      rankSign_insert i i (R \ J) hk, lt_self_iff_false,
      map_zero, smul_zero, add_zero, map_smul,
      smul_smul]
    rw [rankSplit i (mem_powerset.mp hJ), shuffle_b2 hn hk, ← card_sdiff_add_card_eq_card (mem_powerset.mp hI), Nat.add_comm (S \ I).card]
  · simp only [Pi.smul_apply, createBar, h, ↓reduceIte, W_apply]
    rw [smul_sum]
    refine sum_eq_zero fun I hI => ?_
    rw [smul_sum]
    refine sum_eq_zero fun J hJ => ?_
    have hn : i ∉ J := fun e => h (mem_powerset.mp hJ e)
    simp [hn, h]


def wedgeBilin (n : ℕ) : CoordForm n A →ₗ[ℂ] CoordForm n E →ₗ[ℂ] CoordForm n E where
  toFun u := {
    toFun := W μ u
    map_add' := by
      intro v w
      funext I J
      simp [W_apply, smul_add, sum_add_distrib]
    map_smul' := by
      intro c v
      funext I J
      simp [W_apply, smul_sum, smul_comm c] }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    funext I J
    simp [W_apply, smul_add, sum_add_distrib]
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro v
    funext I J
    simp [W_apply, smul_sum, smul_comm c]

def Rule (p q : ℕ) (F : CoordForm n A → CoordForm n A)
    (D : CoordForm n E → CoordForm n E) :=
  D (W μ a b) = W μ (F a) b + (-1 : ℂ)^(p+q) • W μ a (D b)

lemma Rule.total {p q : ℕ} {F G : CoordForm n A → CoordForm n A}
    {D H : CoordForm n E → CoordForm n E} (h : Rule μ a b p q F D)
    (k : Rule μ a b p q G H) :
    Rule μ a b p q (F + G) (D + H) ∧
    Rule μ a b p q ((Complex.I / 2) • (G - F)) ((Complex.I / 2) • (H - D)) := by
  unfold Rule at *
  change D (W μ a b) = wedgeBilin μ n (F a) b + _ at h
  have e : ∀ u v, W μ u v = wedgeBilin μ n u v := fun _ _ => rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, h, k]
  simp only [e, map_add, map_sub,
    map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  constructor <;> module

lemma ruleExterior (p q : ℕ) (_ha : HasBidegree p q a)
    (θ : Fin n → CoordForm n ℂ) (F : Fin n → A → A) (D : Fin n → E →ₗ[ℂ] E)
    (h : ∀ i I J y, D i (μ (a I J) y) = μ (F i (a I J)) y + μ (a I J) (D i y))
    (h₁ : ∀ u i, W μ (leftWedge (θ i) u) b = leftWedge (θ i) (W μ u b))
    (h₂ : ∀ v i, (-1 : ℂ)^(p+q) • W μ a (leftWedge (θ i) v) =
      leftWedge (θ i) (W μ a v)) :
    Rule μ a b p q (formDerivative θ F) (exterior θ D) := by
  let A' := fun i I J => F i (a I J)
  have e (i : Fin n) : liftCoeff (D i) (W μ a b) =
      W μ (A' i) b + W μ a (liftCoeff (D i) b) := by
    funext S T
    change D i (W μ a b S T) = W μ (A' i) b S T + W μ a (fun I J => D i (b I J)) S T
    simp only [W_apply, map_sum, map_smul, h, smul_add, sum_add_distrib, A']
  unfold Rule formDerivative
  rw [exterior_apply, exterior_apply]
  change _ = wedgeBilin μ n (∑ i, leftWedge (θ i) (A' i)) b +
    (-1 : ℂ)^(p+q) • wedgeBilin μ n a _
  rw [map_sum, LinearMap.sum_apply, map_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [e, map_add]
  exact congrArg₂ (· + ·) (h₁ (A' i) i).symm (h₂ (liftCoeff (D i) b) i).symm

end Bilinear

section Multipliers
variable {f : Cn n → ℂ}

lemma smoothMultiply (hf : ContDiffOn ℝ ∞ f U) {g : Cn n → ℂ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ (U : Set (Cn n))) : ContDiff ℝ ∞ (f * g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact ((hf x hx).contDiffAt (U.isOpen.mem_nhds hx)).mul hg.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)] with y hy
    simp [show g y = 0 from hy]

lemma extendCompact (hf : ContDiffOn ℝ ∞ f U) (K : Compacts (Cn n)) (hK : ↑K ⊆ (U : Set (Cn n))) :
    ∃ g : Cn n → ℂ, ContDiff ℝ ∞ g ∧ Set.EqOn g f K := by
  obtain ⟨V, hv, hk, hs⟩ := K.isCompact.exists_isOpen_closure_subset (U.isOpen.mem_nhdsSet.mpr hK)
  obtain ⟨ρ, hρ, -, hsup, ho⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv K.isCompact.isClosed hk
  let g : Cn n → ℂ := fun x => (ρ x : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hρ
  have ht : tsupport g ⊆ (U : Set (Cn n)) := by
    apply Set.Subset.trans _ hs
    apply closure_mono
    rw [← hsup]
    simp [g, Function.support]
  refine ⟨f * g, smoothMultiply hf hg ht, ?_⟩
  intro x hx
  simp [g, (ho x).mp hx]

def testMulRaw (hf : ContDiffOn ℝ ∞ f U) (φ : SmoothTest U ℂ) : SmoothTest U ℂ where
  toFun := f * ⇑φ
  contDiff' := smoothMultiply hf φ.contDiff φ.tsupport_subset
  hasCompactSupport' := φ.hasCompactSupport.mono (Function.support_mul_subset_right _ _)
  tsupport_subset' := tsupport_mul_subset_right.trans φ.tsupport_subset

/- Continuity on each fixed compact support follows by extending the multiplier there. -/
def testMulCLM (hf : ContDiffOn ℝ ∞ f U) : SmoothTest U ℂ →L[ℂ] SmoothTest U ℂ :=
  TestFunction.limitCLM ℂ (testMulRaw hf)
    (fun K hK => TestFunction.ofSupportedInCLM ℂ hK ∘L
      ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
        (extendCompact hf K hK).choose_spec.1)
    (by
      intro K hK φ
      ext x
      change f x * φ x = φ x * (extendCompact hf K hK).choose x
      by_cases hx : x ∈ K
      · rw [(extendCompact hf K hK).choose_spec.2 hx, mul_comm]
      · simp [φ.zero_on_compl hx])

def smoothSpace (U : Opens (Cn n)) : Submodule ℂ (Cn n → ℂ) where
  carrier := {f | ContDiffOn ℝ ∞ f U}
  zero_mem' := contDiffOn_const
  add_mem' := fun {_ _} hf hg => ContDiffOn.add hf hg
  smul_mem' := fun _c f hf => contDiffOn_const.smul (show ContDiffOn ℝ ∞ f U from hf)

/- A linear extension makes the action total and bilinear. On smooth coefficients the projection is the identity. -/
def projectSmooth (U : Opens (Cn n)) :=
  (LinearMap.id (R := ℂ) (M := smoothSpace U)).exists_extend.choose

def mult (U : Opens (Cn n)) (f : Cn n → ℂ) : SmoothTest U ℂ →L[ℂ] SmoothTest U ℂ :=
  testMulCLM (f := (projectSmooth U f).val) (projectSmooth U f).property

lemma mult_raw (f : Cn n → ℂ) (φ : SmoothTest U ℂ) (x : Cn n) :
    mult U f φ x = (projectSmooth U f).val x * φ x := rfl

lemma mult_apply (hf : ContDiffOn ℝ ∞ f U) (φ : SmoothTest U ℂ) (x : Cn n) :
    mult U f φ x = f x * φ x := by
  let g : smoothSpace U := ⟨f, hf⟩
  have h : projectSmooth U f = g :=
    DFunLike.congr_fun (LinearMap.id (R := ℂ) (M := smoothSpace U)).exists_extend.choose_spec g
  rw [mult_raw, h]

def testAction (U : Opens (Cn n)) :
    (Cn n → ℂ) →ₗ[ℂ] SmoothTest U ℂ →ₗ[ℂ] SmoothTest U ℂ where
  toFun f := (mult U f).toLinearMap
  map_add' f g := by
    apply LinearMap.ext
    intro φ
    ext x
    change mult U (f + g) φ x = mult U f φ x + mult U g φ x
    simp only [mult_raw, map_add, Submodule.coe_add, Pi.add_apply, add_mul]
  map_smul' c f := by
    apply LinearMap.ext
    intro φ
    ext x
    change mult U (c • f) φ x = c * mult U f φ x
    simp [mult_raw, mul_assoc]

def dualAction (U : Opens (Cn n)) :
    (Cn n → ℂ) →ₗ[ℂ] ScalarDistribution U ℂ →ₗ[ℂ] ScalarDistribution U ℂ where
  toFun f := {
    toFun T := T.comp (mult U f)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_add' f g := by
    apply LinearMap.ext
    intro T
    ext φ
    change T (testAction U (f + g) φ) = T (testAction U f φ) + T (testAction U g φ)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' c f := by
    apply LinearMap.ext
    intro T
    ext φ
    change T (testAction U (c • f) φ) = c • T (testAction U f φ)
    rw [map_smul, LinearMap.smul_apply, map_smul]

def lineF (v : Cn n) (f : Cn n → ℂ) := fun x => lineDeriv ℝ f x v

lemma line_smooth (hf : ContDiffOn ℝ ∞ f U) (v : Cn n) :
    ContDiffOn ℝ ∞ (lineF v f) U := by
  apply ((hf.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := v))).congr
  intro x hx
  exact ((hf x hx).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
    |>.lineDeriv_eq_fderiv

lemma test_line_rule (hf : ContDiffOn ℝ ∞ f U) (v : Cn n) (φ : SmoothTest U ℂ) :
    testLine v (testAction U f φ) =
      testAction U (lineF v f) φ + testAction U f (testLine v φ) := by
  ext x
  by_cases hx : x ∈ U
  · have e (ψ : SmoothTest U ℂ) : testLine v ψ x = lineDeriv ℝ ψ x v :=
      TestFunction.lineDerivCLM_apply_of_le (by simp)
    have t : ⇑(testAction U f φ) = f * ⇑φ := funext (mult_apply hf φ)
    rw [e, t]
    change _ = mult U (lineF v f) φ x + mult U f (testLine v φ) x
    rw [mult_apply (line_smooth hf v), mult_apply hf, e]
    have d := ((hf x hx).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have l := (d.lineDifferentiableAt (v := v)).hasLineDerivAt
    have r := (((φ.contDiff.differentiable (by simp)) x).lineDifferentiableAt (v := v)).hasLineDerivAt
    unfold HasLineDerivAt at l r
    simpa only [zero_smul, add_zero] using! (l.mul r).deriv
  · exact (TestFunction.zero_on_compl _ hx).trans (TestFunction.zero_on_compl _ hx).symm

/- Transposing the test product rule introduces the sign in the distributional derivative. -/
lemma weak_line_rule (hf : ContDiffOn ℝ ∞ f U) (v : Cn n) (T : ScalarDistribution U ℂ) :
    weakLine v (dualAction U f T) =
      dualAction U (lineF v f) T + dualAction U f (weakLine v T) := by
  ext φ
  change -T (testAction U f (testLine v φ)) =
    T (testAction U (lineF v f) φ) + -T (testLine v (testAction U f φ))
  rw [test_line_rule hf, map_add]
  abel
end Multipliers

section Rules

variable (μ : (Cn n → ℂ) →ₗ[ℂ] E →ₗ[ℂ] E) (L : Cn n → E →ₗ[ℂ] E)
  (h : ∀ {f}, ContDiffOn ℝ ∞ f U → ∀ v y, L v (μ f y) = μ (lineF v f) y + μ f (L v y))

include h in
lemma wirtinger_rule {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (c : ℂ) (i : Fin n) (y : E) :
    wirtinger L c i (μ f y) =
      μ ((2 : ℂ)⁻¹ • (partialX i f + c • partialY i f)) y + μ f (wirtinger L c i y) := by
  simp only [wirtinger, LinearMap.smul_apply, LinearMap.add_apply, h hf, map_add, map_smul]
  unfold lineF partialX partialY
  module

include h in
lemma allRules (a : FunctionForm n) (b : CoordForm n E) (p q : ℕ) (ha : SmoothFormOn U a)
    (hd : HasBidegree p q a) :
    let P := exterior dz (wirtinger L (-Complex.I))
    let B := exterior dzBar (wirtinger L Complex.I)
    Rule μ a b p q formD (P + B) ∧ Rule μ a b p q formDel P ∧
      Rule μ a b p q formDelBar B ∧ Rule μ a b p q formDc ((Complex.I / 2) • (B - P)) := by
  intro P B
  have hp : Rule μ a b p q formDel P := by
    refine ruleExterior μ a b p q hd dz partialZ _ ?_ (fun u i => W_z1 μ u b i)
      (fun v i => W_z2 μ a v i hd)
    intro i I J y
    have e : partialZ i (a I J) =
        (2 : ℂ)⁻¹ • (partialX i (a I J) + (-Complex.I) • partialY i (a I J)) := by
      funext x
      simp [partialZ]; ring
    rw [e]
    exact wirtinger_rule μ L h (ha I J) _ _ _
  have hb : Rule μ a b p q formDelBar B := by
    refine ruleExterior μ a b p q hd dzBar partialZBar _ ?_ (fun u i => W_b1 μ u b i)
      (fun v i => W_b2 μ a v i hd)
    intro i I J y
    have e : partialZBar i (a I J) =
        (2 : ℂ)⁻¹ • (partialX i (a I J) + Complex.I • partialY i (a I J)) := by
      funext x
      simp [partialZBar]; ring
    rw [e]
    exact wirtinger_rule μ L h (ha I J) _ _ _
  have he : (formD (n := n)) = formDel + formDelBar := funext formD_split
  rw [he]
  exact ⟨(Rule.total μ a b hp hb).1, hp, hb, (Rule.total μ a b hp hb).2⟩

end Rules

theorem distributionProducts : Expected.distributionProducts := by
  intro n U
  refine ⟨mult U, fun _ hf => mult_apply hf, ?_⟩
  let P := exterior dz (wirtinger (weakLine (U := U)) (-Complex.I))
  let B := exterior dzBar (wirtinger (weakLine (U := U)) Complex.I)
  have hp : distDel (Ω := U) = ⇑P := distDel_eq_exterior
  have hb : distDelBar (Ω := U) = ⇑B := distDelBar_eq_exterior
  have hd : distD (Ω := U) = ⇑(P + B) := by
    funext a
    rw [distD_split, hp, hb]; rfl
  have hc : distDc (Ω := U) = ⇑((Complex.I / 2) • (B - P)) := by
    funext a
    rw [distDc, hp, hb]; rfl
  rw [hd, hp, hb, hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro a b p q ha hab
    have r := allRules (dualAction U) weakLine weak_line_rule a b p q ha hab
  · exact r.1
  · exact r.2.1
  · exact r.2.2.1
  · exact r.2.2.2

lemma localRep.wedge {V : Opens (Cn n)} {a b : FunctionForm n} {t : TestForm U}
    (h : localRep V b t) (ha : SmoothFormOn U a) :
    localRep V (formWedge a b) (W (testAction U) a t) := by
  intro I J x hx
  let L : SmoothTest U ℂ →ₗ[ℂ] ℂ := {
    toFun := fun f => f x
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  change formWedge a b I J x = L (W (testAction U) a t I J)
  simp only [formWedge, wedgeWith, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
    W_apply, map_sum, map_smul]
  refine sum_congr rfl fun K _ => sum_congr rfl fun M _ => ?_
  change _ = shuffle K M (I \ K) (J \ M) • mult U (a K M) (t (I \ K) (J \ M)) x
  rw [mult_apply (ha K M), h _ _ hx]
  rfl

/- Transfer the graded rule locally, using the same test representative for both sides. -/
lemma smoothRuleOfTests (D : FunctionForm n → FunctionForm n) (D' : TestForm U → TestForm U)
    (loc : ∀ {V : Opens (Cn n)} {a : FunctionForm n} {t : TestForm U},
      localRep V a t → localRep V (D a) (D' t))
    (rule : ∀ a b p q, SmoothFormOn U a → HasBidegree p q a →
      Rule (testAction U) a b p q D D') : gradedRule U D := by
  intro a b p q ha hb hab
  have hs : SmoothFormOn U (D a) := by
    intro I J x hx
    obtain ⟨V, t, hv, ht⟩ := localTests a ha x hx
    have e := loc (show localRep V a t from ht)
    apply ContDiffAt.contDiffWithinAt
    apply (D' t I J).contDiff.contDiffAt.congr_of_eventuallyEq
    filter_upwards [V.isOpen.mem_nhds hv] with y hy using e I J hy
  intro I J x hx
  obtain ⟨V, t, hv, ht⟩ := localTests b hb x hx
  change localRep V b t at ht
  have e := loc (ht.wedge ha) I J hv
  have r := rule a t p q ha hab
  unfold Rule at r
  rw [r, map_add, map_smul] at e
  exact e.trans (congrArg₂ (· + ·) (ht.wedge hs I J hv).symm
    (congrArg ((-1 : ℂ)^(p+q) • ·) ((loc ht).wedge ha I J hv).symm))

open localRep in
theorem products : Expected.products := by
  intro n U
  have r := allRules (testAction U) testLine (U := U) test_line_rule
  refine ⟨smoothRuleOfTests formD (D U) (fun h => h.d) ?_,
    smoothRuleOfTests formDel (P U) (fun h => h.del) ?_,
    smoothRuleOfTests formDelBar (B U) (fun h => h.bar) ?_,
    smoothRuleOfTests formDc (C U) (fun h => h.dc) ?_⟩
  · exact fun a b p q ha hd => (r a b p q ha hd).1
  · exact fun a b p q ha hd => (r a b p q ha hd).2.1
  · exact fun a b p q ha hd => (r a b p q ha hd).2.2.1
  · exact fun a b p q ha hd => (r a b p q ha hd).2.2.2

end FourVolumes.AN05.FormCalculus
