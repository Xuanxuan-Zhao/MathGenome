import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatExtension
import MathGenome.Internal.FourierSobolev.P102.Sobolev.LipschitzExtension
import MathGenome.Internal.FourierSobolev.P102.U4.ZeroExtension
import Mathlib.LinearAlgebra.Vandermonde

noncomputable section
open Set TopologicalSpace MeasureTheory Filter P102.U4 P102.Trace P102.Sobolev.Extension
open scoped ENNReal NNReal Topology
namespace JointAnalysis.AN11.Flat
variable {n m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem moments (m : ℕ) : ∃ c : Fin m → ℝ, FlatMoments c := by
  classical
  have hi : Function.Injective (@flatNode m) := by
    intro i j h
    apply Fin.ext
    simpa [flatNode] using h
  have hu : IsUnit (Matrix.vandermonde (@flatNode m)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr hi))
  obtain ⟨c,hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu (fun _ => 1)
  refine ⟨c, fun k hk => ?_⟩
  simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] using congrFun hc ⟨k,hk⟩

local notation "X" => Space (n+1)
local notation "z" => Fin.last n
local notation "W" => (⊤ : Opens (Space (n+1)))

def bend (a : ℝ) (x : X) : X :=
  x + min (x z) 0 • ((a-1) • coordinateVector (n+1) z)

theorem vec (i j : Fin (n+1)) : coordinateVector (n+1) j i = if i = j then 1 else 0 := by
  simp [coordinateVector]

theorem bend_pos (a : ℝ) {x : X} (h : 0 ≤ x z) : bend a x = x := by
  simp [bend, min_eq_right h]

theorem bend_neg (a : ℝ) {x : X} (h : x z ≤ 0) : bend a x = flatScale a x := by
  ext i
  simp only [bend, min_eq_left h, PiLp.add_apply, PiLp.smul_apply, vec, flatScale,
    WithLp.ofLp_toLp, smul_eq_mul]
  split <;> try subst i
  all_goals ring

theorem inverse {a : ℝ} (ha : 0 < a) (x : X) : bend a⁻¹ (bend a x) = x := by
  rcases le_total 0 (x z) with h|h
  · rw [bend_pos a h, bend_pos _ h]
  rw [bend_neg a h, bend_neg _ (show flatScale a x z ≤ 0 by
    simpa [flatScale] using mul_nonpos_of_nonneg_of_nonpos ha.le h)]
  ext i
  by_cases hi : i = z <;> simp [flatScale, hi, ha.ne']

def proj (n : ℕ) : Space (n+1) →L[ℝ] ℝ := PiLp.proj 2 _ (Fin.last n)
def slope (n : ℕ) (a : ℝ) : Space (n+1) →L[ℝ] Space (n+1) :=
  ContinuousLinearMap.id ℝ _ + (proj n).smulRight ((a-1) • coordinateVector _ (Fin.last n))

theorem lip (n : ℕ) (a : ℝ) : ∃ L, LipschitzWith L (@bend n a) := by
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight ((a-1) • coordinateVector _ (Fin.last n))
  exact ⟨_, (LipschitzWith.id.add (A.lipschitzWith.comp ((proj n).lipschitzWith.min_const 0)))⟩

def chart (n : ℕ) (a : ℝ) (ha : 0 < a) :
    BiLipschitzChart (⊤ : Opens (Space (n+1))) ⊤ (lip n a).choose (lip n a⁻¹).choose where
  toFun := bend a
  invFun := bend a⁻¹
  mapsTo := fun _ _ => trivial
  inv_mapsTo := fun _ _ => trivial
  left_inv := fun x _ => inverse ha x
  right_inv := fun x _ => by simpa using inverse (inv_pos.mpr ha) x
  lipschitz := (lip n a).choose_spec.lipschitzOnWith
  inv_lipschitz := (lip n a⁻¹).choose_spec.lipschitzOnWith


theorem offPlane : ∀ᵐ x : X ∂volume, x z ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  apply Measure.addHaar_submodule volume (LinearMap.ker (proj n).toLinearMap)
  intro he
  have h : coordinateVector (n+1) z ∈ LinearMap.ker (proj n).toLinearMap := by
    rw [he]; trivial
  change coordinateVector (n+1) z z = 0 at h
  simp [vec] at h

theorem jac {a : ℝ} (ha : 0 < a) (x : X) (hx : x z ≠ 0) (j : Fin (n+1)) :
    chartDerivative (chart n a ha) x (coordinateVector _ j) =
      (if x z < 0 ∧ j = z then a else 1) • coordinateVector _ j := by
  unfold chartDerivative
  rcases lt_or_gt_of_ne hx with h|h
  · have he : (chart n a ha).toFun =ᶠ[𝓝 x] ⇑(slope n a) := by
      filter_upwards [(proj n).continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
      change bend a y = y + y z • ((a-1) • coordinateVector _ z)
      change y z < 0 at hy
      rw [bend, min_eq_left (le_of_lt hy)]
    rw [he.fderiv_eq, (slope n a).hasFDerivAt.fderiv]
    change coordinateVector _ j + coordinateVector _ j z • ((a-1) • coordinateVector _ z) = _
    by_cases hj : j = z
    · subst j
      simp [vec,h,sub_smul]
    · simp [vec,h,hj, Ne.symm hj]
  · have he : (chart n a ha).toFun =ᶠ[𝓝 x] ⇑(ContinuousLinearMap.id ℝ X) := by
      filter_upwards [(proj n).continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact bend_pos a (le_of_lt hy)
    rw [he.fderiv_eq, (ContinuousLinearMap.id ℝ X).hasFDerivAt.fderiv]
    simp [not_lt.mpr h.le]

local notation "H" => coordinateUpper (Fin.last n)

def Sides (w : DomainLp 𝕜 W p) (u v : X → 𝕜) : Prop :=
  ∀ᵐ x ∂volume, (0 < x z → w x = u x) ∧ (x z < 0 → w x = v x)

omit [Fact (1 ≤ p)] in
theorem sides_ext {w w' : DomainLp 𝕜 W p} {u v : X → 𝕜}
    (h : Sides w u v) (h' : Sides w' u v) : w = w' := by
  apply Lp.ext
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [h,h',offPlane (n := n)] with x hx hx' hn
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact (hx.2 hl).trans (hx'.2 hl).symm
  · exact (hx.1 hl).trans (hx'.1 hl).symm

omit [Fact (1 ≤ p)] in
theorem sides_sum (b : Fin m → ℝ) (w : Fin m → DomainLp 𝕜 W p)
    (u v : Fin m → X → 𝕜) (h : ∀ i, Sides (w i) (u i) (v i)) :
    Sides (∑ i, b i • w i) (fun x => ∑ i, b i • u i x) (fun x => ∑ i, b i • v i x) := by
  have hs := Lp.coeFn_finsetSum Finset.univ (fun i => b i • w i)
  have ht := ae_all_iff.mpr (fun i => Lp.coeFn_smul (b i) (w i))
  simp only [Opens.coe_top, Measure.restrict_univ] at hs ht
  filter_upwards [hs,ht,ae_all_iff.mpr h] with x hx hy hz
  rw [hx, Finset.sum_apply]
  constructor
  · intro hp
    exact Finset.sum_congr rfl fun i _ => (hy i).trans (congrArg (b i • ·) ((hz i).1 hp))
  · intro hp
    exact Finset.sum_congr rfl fun i _ => (hy i).trans (congrArg (b i • ·) ((hz i).2 hp))


theorem reflected {a : ℝ} {x : X} (h : x z < 0) :
    coordinateReflect z (bend a x) = flatScale (-a) x := by
  rw [bend_neg _ h.le]
  ext i
  change (if i = z then -(flatScale a x i) else flatScale a x i) = _
  by_cases hi : i = z <;> simp [hi,flatScale]

theorem pulled {a : ℝ} (ha : 0 < a) (odd : Bool) (u : DomainLp 𝕜 H p) :
    ∀ᵐ x ∂volume,
      (0 < x z → upperReflectionLp z p odd u (bend a x) = u x) ∧
      (x z < 0 → upperReflectionLp z p odd u (bend a x) =
        if odd then -u (flatScale (-a) x) else u (flatScale (-a) x)) := by
  have hh := (chart n a ha).ae_comp (ae_restrict_of_ae (upperReflectionLp_ae z p odd u))
  simp only [Opens.coe_top, Measure.restrict_univ] at hh
  filter_upwards [hh] with x hx
  change upperReflectionLp z p odd u (bend a x) = coordinateReflectionValue z odd u (bend a x) at hx
  rw [hx]
  constructor
  · intro h
    rw [bend_pos _ h.le, coordinateReflectionValue_pos _ _ _ h]
  · intro h
    have hn : bend a x z < 0 := by
      rw [bend_neg _ h.le]
      simpa [flatScale] using mul_neg_of_pos_of_neg ha h
    rw [coordinateReflectionValue_neg _ _ _ hn, reflected h]

theorem node_neg (i : Fin m) : flatNode i < 0 := by
  unfold flatNode
  exact neg_neg_of_pos (by positivity)

def copyBelow (i : Fin m) : DomainLp 𝕜 H p →L[𝕜] DomainLp 𝕜 W p :=
  ((chart n (-flatNode i) (neg_pos.mpr (node_neg i))).lpPullback 𝕜 p).comp
    (upperReflectionLp z p false) - (lpZeroExtensionLI H p).toContinuousLinearMap

theorem below (i : Fin m) (u : DomainLp 𝕜 H p) :
    Sides (copyBelow i u) (fun _ => 0) (fun x => u (flatScale (flatNode i) x)) := by
  let g := chart n (-flatNode i) (neg_pos.mpr (node_neg i))
  let w := upperReflectionLp z p false u
  have hs := Lp.coeFn_sub (g.lpPullback 𝕜 p w) (lpZeroExtension H p u)
  have ht := g.lpPullback_ae 𝕜 p w
  simp only [Opens.coe_top, Measure.restrict_univ] at hs ht
  filter_upwards [hs, ht, lpZeroExtension_ae H p u,
    pulled (neg_pos.mpr (node_neg i)) false u] with x hx hy hz hr
  change (g.lpPullback 𝕜 p w - lpZeroExtension H p u) x = _ at hx
  change g.lpPullback 𝕜 p w x = upperReflectionLp z p false u (bend (-flatNode i) x) at hy
  change (0 < x z → (g.lpPullback 𝕜 p w - lpZeroExtension H p u) x = 0) ∧
    (x z < 0 → (g.lpPullback 𝕜 p w - lpZeroExtension H p u) x = _)
  rw [hx, Pi.sub_apply, hy, hz]
  constructor
  · intro h
    rw [hr.1 h, indicator_of_mem (show x ∈ H from h), sub_self]
  · intro h
    rw [hr.2 h, indicator_of_notMem (show x ∉ H from not_lt.mpr h.le)]
    simp

def combine (b : Fin m → ℝ) : DomainLp 𝕜 H p →L[𝕜] DomainLp 𝕜 W p :=
  (lpZeroExtensionLI H p).toContinuousLinearMap + ∑ i, b i • copyBelow i

theorem combined (b : Fin m → ℝ) (u : DomainLp 𝕜 H p) :
    Sides (combine b u) u (fun x => ∑ i, b i • u (flatScale (flatNode i) x)) := by
  have h := sides_sum b (fun i => copyBelow i u) _ _ (fun i => below i u)
  have ha := Lp.coeFn_add (lpZeroExtension H p u) (∑ i, b i • copyBelow i u)
  simp only [Opens.coe_top, Measure.restrict_univ] at ha
  simp only [combine, add_apply, sum_apply,
    smul_apply]
  filter_upwards [ha,h,lpZeroExtension_ae H p u] with x hx hy hz
  change (lpZeroExtension H p u + ∑ i, b i • copyBelow i u) x = _ at hx
  change (0 < x z → (lpZeroExtension H p u + ∑ i, b i • copyBelow i u) x = _) ∧
    (x z < 0 → (lpZeroExtension H p u + ∑ i, b i • copyBelow i u) x = _)
  rw [hx, Pi.add_apply, hz]
  constructor
  · intro hp
    rw [indicator_of_mem (show x ∈ H from hp),hy.1 hp]
    simp
  · intro hp
    rw [indicator_of_notMem (show x ∉ H from not_lt.mpr hp.le),hy.2 hp,zero_add]


/-- First order reflection followed by an ambient change of variables.
This avoids any density assumption at the infinite exponent. -/
theorem oneCopy (i : Fin m) (u : Sobolev 𝕜 H 1 p) :
    ∃ w : Sobolev 𝕜 W 1 p,
      Sides (sobolevUnderlying w) (sobolevUnderlying u)
        (fun x => sobolevUnderlying u (flatScale (flatNode i) x)) ∧
      ∀ j, Sides (firstWeakDerivative w j) (firstWeakDerivative u j)
        (fun x => (if j = z then flatNode i else 1) •
          firstWeakDerivative u j (flatScale (flatNode i) x)) := by
  let a := -flatNode i
  have ha : 0 < a := neg_pos.mpr (node_neg i)
  let g := chart n a ha
  let v := upperReflectionSobolev z p u
  obtain ⟨T,hT,hD,_⟩ := bilipschitz_sobolevPullback (n+1) (by omega) 𝕜 W W _ _ g p
  refine ⟨T v, ?_, fun j => ?_⟩
  · have ht := hT v
    simp only [Opens.coe_top, Measure.restrict_univ, v, upperReflectionSobolev_underlying] at ht
    filter_upwards [ht,pulled ha false (sobolevUnderlying u)] with x hx hy
    rw [hx]
    simpa [g,chart,a] using hy
  · have hd := hD v j
    simp only [Opens.coe_top, Measure.restrict_univ] at hd
    filter_upwards [hd,offPlane (n := n),
      pulled ha (decide (j = z)) (firstWeakDerivative u j)] with x hx hn hy
    have he : firstWeakDerivative (T v) j x =
        (if x z < 0 ∧ j = z then a else 1) •
          upperReflectionLp z p (decide (j = z)) (firstWeakDerivative u j) (bend a x) := by
      rw [hx]
      simp only [g,jac ha x hn, PiLp.smul_apply, vec, smul_eq_mul, v,
        upperReflectionSobolev_derivative]
      rw [Finset.sum_eq_single j]
      · simp [chart]
      · intro k _ hk
        simp [hk]
      · simp
    rw [he]
    constructor
    · intro hp
      simp [not_lt.mpr hp.le, hy.1 hp]
    · intro hp
      rw [hy.2 hp]
      by_cases hj : j = z <;> simp [hj,hp,a]

theorem sides_weighted (b : Fin m → ℝ) (hb : ∑ i, b i = 1)
    (r : Fin m → ℝ) (u : DomainLp 𝕜 H p) (w : Fin m → DomainLp 𝕜 W p)
    (h : ∀ i, Sides (w i) u (fun x => r i • u (flatScale (flatNode i) x))) :
    ∑ i, b i • w i = combine (fun i => b i * r i) u := by
  have hh := sides_sum b w (fun _ => u) _ h
  simp only [← Finset.sum_smul, hb, one_smul, ← mul_smul] at hh
  exact sides_ext hh (combined _ _)

def nextWeight (b : Fin m → ℝ) (j : Fin (n+1)) (i : Fin m) : ℝ :=
  b i * (if j = z then flatNode i else 1)

theorem first (b : Fin m → ℝ) (hb : ∑ i, b i = 1)
    (u : Sobolev 𝕜 H 1 p) (j : Fin (n+1)) :
    distributionPartial {j} (regularDistribution W (combine b (sobolevUnderlying u))) =
      regularDistribution W (combine (nextWeight b j) (firstWeakDerivative u j)) := by
  choose w hw hd using fun i : Fin m => oneCopy i u
  have h0 := sides_weighted b hb (fun _ => 1) (sobolevUnderlying u)
    (fun i => sobolevUnderlying (w i)) (by simpa only [one_smul] using hw)
  simp only [mul_one] at h0
  have h1 := sides_weighted b hb (fun i => if j = z then flatNode i else 1)
    (firstWeakDerivative u j) (fun i => firstWeakDerivative (w i) j) (fun i => hd i j)
  let v := ∑ i, b i • w i
  have hv (α : SobolevIndex (n+1) 1) :
      sobolevDerivative v α = ∑ i, b i • sobolevDerivative (w i) α := by
    let D : Sobolev 𝕜 W 1 p →L[𝕜] DomainLp 𝕜 W p :=
      (PiLp.proj 1 _ α).comp (sobolevSubmodule 𝕜 W 1 p).subtypeL
    change D v = ∑ i, b i • D (w i)
    change (D.restrictScalars ℝ) v = ∑ i, b i • (D.restrictScalars ℝ) (w i)
    simp only [v,map_sum,map_smul]
  have hv0 : sobolevUnderlying v = combine b (sobolevUnderlying u) :=
    (hv (zeroSobolevIndex _ _)).trans h0
  have hv1 : sobolevDerivative v (firstSobolevIndex j) =
      combine (nextWeight b j) (firstWeakDerivative u j) :=
    (hv (firstSobolevIndex j)).trans h1
  rw [← hv0, ← hv1]
  exact sobolev_derivative_distribution W 1 p v (firstSobolevIndex j)


def weights (c : Fin m → ℝ) (α : MultiIndex (n+1)) (i : Fin m) :=
  c i * flatNode i ^ α.count z

theorem weights_cons (c : Fin m → ℝ) (j : Fin (n+1)) (α : MultiIndex (n+1)) :
    weights c (j ::ₘ α) = nextWeight (weights c α) j := by
  funext i
  by_cases hj : j = z
  · subst j
    simp [weights,nextWeight,pow_succ,mul_assoc]
  · simp [weights,nextWeight,hj,Multiset.count_cons_of_ne (Ne.symm hj)]

def stepIndex (α : MultiIndex (n+1)) (h : α.card < m) (j : Fin (n+1)) :
    SobolevIndex (n+1) m := ⟨j ::ₘ α, by simpa using h⟩

theorem lower (u : Sobolev 𝕜 H m p) (α : MultiIndex (n+1)) (h : α.card < m) :
    ∃ v : Sobolev 𝕜 H 1 p, sobolevUnderlying v = sobolevDerivative u ⟨α,h.le⟩ ∧
      ∀ j, firstWeakDerivative v j = sobolevDerivative u (stepIndex α h j) := by
  apply firstOrder_graph
  intro j
  rw [← sobolev_derivative_distribution H m p u ⟨α,h.le⟩,
    ← derivative_add (n+1) 𝕜 H, Multiset.singleton_add]
  exact sobolev_derivative_distribution H m p u (stepIndex α h j)

def coord (c : Fin m → ℝ) (u : Sobolev 𝕜 H m p) (α : SobolevIndex (n+1) m) :=
  combine (weights c α.val) (sobolevDerivative u α)

theorem weak {c : Fin m → ℝ} (hc : FlatMoments c) (u : Sobolev 𝕜 H m p)
    (α : MultiIndex (n+1)) (h : α.card ≤ m) :
    distributionPartial α (regularDistribution W (coord c u (zeroSobolevIndex _ _))) =
      regularDistribution W (coord c u ⟨α,h⟩) := by
  induction α using Multiset.induction_on with
  | empty => exact derivative_zero (n+1) 𝕜 W _
  | @cons j α ih =>
    have ha : α.card < m := by simpa using h
    have hb : ∑ i, weights c α i = 1 :=
      hc _ (lt_of_le_of_lt (Multiset.count_le_card _ _) ha)
    obtain ⟨v,hv,hd⟩ := lower u α ha
    have hs := first _ hb v j
    rw [hv,hd] at hs
    have hh := derivative_add (n+1) 𝕜 W {j} α
      (regularDistribution W (coord c u (zeroSobolevIndex _ _)))
    rw [Multiset.singleton_add, ih ha.le] at hh
    rw [hh]
    change _ = regularDistribution W
      (combine (weights c (j ::ₘ α)) (sobolevDerivative u (stepIndex α ha j)))
    rw [weights_cons]
    exact hs


/-- Assemble the finitely many bounded coordinate maps before restricting
the range to the closed weak derivative graph. -/
def tupleMap (c : Fin m → ℝ) :
    Sobolev 𝕜 H m p →L[𝕜] SobolevTuple 𝕜 W m p :=
  (PiLp.continuousLinearEquiv 1 𝕜
    (fun _ : SobolevIndex (n+1) m => DomainLp 𝕜 W p)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun α =>
      (combine (weights c α.val)).comp
        ((PiLp.proj 1 _ α).comp (sobolevSubmodule 𝕜 H m p).subtypeL))

def extension {c : Fin m → ℝ} (hc : FlatMoments c) :
    Sobolev 𝕜 H m p →L[𝕜] Sobolev 𝕜 W m p :=
  (tupleMap c).codRestrict (sobolevSubmodule 𝕜 W m p) fun u => by
    apply (mem_sobolevSubmodule_iff W m p _).mpr
    intro α
    exact (distributionPartial_eq_regularLp_iff W p α.val
      (coord c u (zeroSobolevIndex _ _)) (coord c u α)).mp (weak hc u α.val α.property)

end JointAnalysis.AN11.Flat

namespace JointAnalysis.AN11

theorem flatExtension : Expected.flatExtension := by
  intro m _
  obtain ⟨c,hc⟩ := Flat.moments m
  refine ⟨c,hc,?_⟩
  intro n 𝕜 _ p _
  refine ⟨Flat.extension (n := n) (𝕜 := 𝕜) (p := p) hc, ?_⟩
  intro u α
  exact Flat.combined (n := n) (Flat.weights c α.val) (sobolevDerivative u α)

end JointAnalysis.AN11
