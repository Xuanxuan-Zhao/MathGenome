import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Mobius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.TriplesCrossRatio
import Mathlib.Analysis.Analytic.Constructions

noncomputable section

open Set Filter
open scoped Topology Matrix
open D12Complex (SphereCoordinate sphereCoordinate PlaneSphereHolomorphicAt
  HolomorphicGermAt finiteCoordinate infinityCoordinate infinityParametrization
  continuous_sphereFinite continuous_infinityParametrization continuousOn_finiteCoordinate
  continuousOn_infinityCoordinate)
open D12Complex.Mobius
open D12Complex.Chordal

namespace YeChenII

abbrev MobiusTriple := MobiusSpec.MobiusTriple
abbrev mobiusNormalization := MobiusSpec.mobiusNormalization

private abbrev normalMatrix (t : MobiusTriple) : Coefficients :=
  normalizedCoefficients t.val.1 t.val.2.1 t.val.2.2

private theorem regular_normalMatrix (t : MobiusTriple) : Regular (normalMatrix t) :=
  normalizedCoefficients_regular _ _ _ t.property.1 t.property.2.1 t.property.2.2

private theorem normalMatrix_values (t : MobiusTriple) :
    mobiusMap (normalMatrix t) t.val.1 = sphereFinite 0 ∧
    mobiusMap (normalMatrix t) t.val.2.1 = sphereFinite 1 ∧
    mobiusMap (normalMatrix t) t.val.2.2 = sphereInfty :=
  crossRatio_normalizes _ _ _ t.property.1 t.property.2.1 t.property.2.2

private theorem normalization_apply (t u : MobiusTriple) (z : S) :
    mobiusNormalization t u z =
      mobiusMap (inverseCoefficients (normalMatrix u)) (mobiusMap (normalMatrix t) z) :=
  congrFun (mobiusMap_mul _ _ (regular_inverseCoefficients _ (regular_normalMatrix u))
    (regular_normalMatrix t)) z

private theorem normalization_regular (t u : MobiusTriple) :
    Regular (inverseCoefficients (normalMatrix u) * normalMatrix t) :=
  regular_mul _ _ (regular_inverseCoefficients _ (regular_normalMatrix u))
    (regular_normalMatrix t)

theorem mobiusNormalization_unique : MobiusSpec.mobiusNormalization_unique_type := by
  intro t u
  have h (x y : S) (hxy : mobiusMap (normalMatrix t) x = mobiusMap (normalMatrix u) y) :
      mobiusNormalization t u x = y := by
    rw [normalization_apply, hxy]
    exact (mobiusMap_inverse _ (regular_normalMatrix u)).1 y
  obtain ⟨ht₀, ht₁, hti⟩ := normalMatrix_values t
  obtain ⟨hu₀, hu₁, hui⟩ := normalMatrix_values u
  have h₀ := h _ _ (ht₀.trans hu₀.symm)
  have h₁ := h _ _ (ht₁.trans hu₁.symm)
  have hi := h _ _ (hti.trans hui.symm)
  refine ⟨⟨_, normalization_regular t u, rfl⟩, h₀, h₁, hi, ?_⟩
  obtain ⟨F, _, hF⟩ := mobius_triples_existsUnique _ _ _ _ _ _
    t.property.1 t.property.2.1 t.property.2.2 u.property.1 u.property.2.1 u.property.2.2
  intro G hG hG₀ hG₁ hGi
  exact (hF G ⟨hG, hG₀, hG₁, hGi⟩).trans
    (hF _ ⟨⟨_, normalization_regular t u, rfl⟩, h₀, h₁, hi⟩).symm

theorem mobiusNormalization_inverse : MobiusSpec.mobiusNormalization_inverse_type := by
  intro t u
  have h (p q : MobiusTriple) (x : S) :
      mobiusNormalization q p (mobiusNormalization p q x) = x := by
    rw [normalization_apply q p, normalization_apply p q]
    rw [(mobiusMap_inverse _ (regular_normalMatrix q)).2]
    exact (mobiusMap_inverse _ (regular_normalMatrix p)).1 x
  exact ⟨mobiusMap_holomorphic _ (normalization_regular t u),
    mobiusMap_holomorphic _ (normalization_regular u t), h t u, h u t⟩

theorem mobiusMap_fixInfinity : MobiusSpec.mobiusMap_fixInfinity_type := by
  intro M hM
  constructor
  · intro h
    have hc := (spherePair_eq_infty_iff _ _).mp h
    have had : M 0 0 * M 1 1 ≠ 0 := by simpa [Regular, Matrix.det_fin_two, hc] using hM
    refine ⟨M 0 0 / M 1 1, M 0 1 / M 1 1,
      div_ne_zero (left_ne_zero_of_mul had) (right_ne_zero_of_mul had), fun z => ?_⟩
    have hd : M 1 0 * z + M 1 1 ≠ 0 := by simpa [hc] using right_ne_zero_of_mul had
    rw [mobiusMap_finite M z hd]
    congr 1
    rw [hc, zero_mul, zero_add, add_div]
    ring
  · rintro ⟨a, b, ha, h⟩
    by_cases hc : M 1 0 = 0
    · exact (mobiusMap_infty M).2 hc
    · have hp := mobiusMap_pole M hM hc
      rw [h] at hp
      exact (OnePoint.coe_ne_infty _ hp).elim

private def chartPair : SphereCoordinate → ℂ → ℂ × ℂ
  | .finite, z => (z, 1)
  | .reciprocal, z => (1, z)

private theorem chartPair_rep (c : SphereCoordinate) (z : ℂ) :
    spherePair (chartPair c z).1 (chartPair c z).2 = (sphereCoordinate c).symm z := by
  cases c
  · exact spherePair_self z
  · change spherePair 1 z = infinityParametrization z
    simpa using spherePair_eq_infinityParametrization 1 z one_ne_zero

private theorem chartPair_nonzero (c : SphereCoordinate) (z : ℂ) :
    (chartPair c z).1 ≠ 0 ∨ (chartPair c z).2 ≠ 0 := by
  cases c
  · exact Or.inr one_ne_zero
  · exact Or.inl one_ne_zero

private theorem spherePair_chart (d : SphereCoordinate) (x y : ℂ)
    (h : x ≠ 0 ∨ y ≠ 0) :
    spherePair x y ∈ (sphereCoordinate d).source ↔
      (if d = .finite then y else x) ≠ 0 ∧
      sphereCoordinate d (spherePair x y) =
        if d = .finite then x / y else y / x := by
  cases d with
  | finite =>
    by_cases hy : y = 0
    · simp [spherePair, hy, sphereCoordinate, D12Complex.finiteChart, D12Complex.sphereInfty]
    · simp [spherePair, hy, sphereCoordinate, D12Complex.finiteChart,
        D12Complex.sphereFinite, D12Complex.sphereInfty, finiteCoordinate]
  | reciprocal =>
    by_cases hx : x = 0
    · have hy := h.resolve_left (not_not_intro hx)
      simp [spherePair, hy, hx, sphereCoordinate, D12Complex.infinityChart,
        D12Complex.sphereFinite]
    · rw [spherePair_eq_infinityParametrization x y hx]
      have ht : y / x ∈ D12Complex.infinityChart.target := Set.mem_univ _
      exact iff_of_true (D12Complex.infinityChart.map_target ht)
        ⟨hx, D12Complex.infinityChart.right_inv ht⟩

theorem mobiusMap_chartFormula : MobiusSpec.mobiusMap_chartFormula_type := by
  intro M hM c d z
  dsimp
  rw [← chartPair_rep c, mobiusMap_pair _ _ _ (chartPair_nonzero c z)]
  have h := spherePair_chart d
    (M 0 0 * (chartPair c z).1 + M 0 1 * (chartPair c z).2)
    (M 1 0 * (chartPair c z).1 + M 1 1 * (chartPair c z).2)
    (image_pair_nonzero M hM _ _ (chartPair_nonzero c z))
  cases c <;> cases d <;>
    simpa [chartPair, MobiusSpec.chartOrder, Equiv.swap_apply_left, Equiv.swap_apply_right,
      add_comm, mul_comm] using h

private def pairPoint (v : ℂ × ℂ) : S := spherePair v.1 v.2

private def pairDet (v w : ℂ × ℂ) : ℂ := v.1 * w.2 - w.1 * v.2

private theorem pairDet_ne {v w : ℂ × ℂ} (h : pairPoint v ≠ pairPoint w)
    (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) (hw : w.1 ≠ 0 ∨ w.2 ≠ 0) : pairDet v w ≠ 0 := by
  intro hd
  have hsq := chordal_pair_sq v.1 v.2 w.1 w.2 hv hw
  change chordal (pairPoint v) (pairPoint w) ^ 2 = Complex.normSq (pairDet v w) / _ at hsq
  rw [hd] at hsq
  simp only [Complex.normSq_zero, zero_div, pow_eq_zero_iff (by decide : 2 ≠ 0)] at hsq
  exact h ((chordal_eq_zero_iff _ _).mp hsq)

/-- The rows are the brackets with the first and third labels, scaled to agree at the second. -/
private def frameMatrix (p q r : ℂ × ℂ) : Coefficients :=
  !![p.2 * pairDet q r, -p.1 * pairDet q r;
    r.2 * pairDet q p, -r.1 * pairDet q p]

private theorem frameMatrix_regular {t : MobiusTriple} {p q r : ℂ × ℂ}
    (hp : pairPoint p = t.val.1) (hq : pairPoint q = t.val.2.1) (hr : pairPoint r = t.val.2.2)
    (hp' : p.1 ≠ 0 ∨ p.2 ≠ 0) (hq' : q.1 ≠ 0 ∨ q.2 ≠ 0) (hr' : r.1 ≠ 0 ∨ r.2 ≠ 0) :
    Regular (frameMatrix p q r) := by
  have hqp := pairDet_ne (by rw [hq, hp]; exact t.property.1.symm) hq' hp'
  have hqr := pairDet_ne (by rw [hq, hr]; exact t.property.2.2) hq' hr'
  have hpr := pairDet_ne (by rw [hp, hr]; exact t.property.2.1) hp' hr'
  have hdet : (frameMatrix p q r).det = pairDet p r * pairDet q p * pairDet q r := by
    simp [frameMatrix, Matrix.det_fin_two, pairDet]
    ring
  rw [Regular, hdet]
  exact mul_ne_zero (mul_ne_zero hpr hqp) hqr

private theorem frameMatrix_map_pair (p q r v : ℂ × ℂ) (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    mobiusMap (frameMatrix p q r) (pairPoint v) =
      spherePair (pairDet v p * pairDet q r) (pairDet v r * pairDet q p) := by
  rw [pairPoint, mobiusMap_pair _ _ _ hv]
  simp only [frameMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, Matrix.cons_val_fin_one]
  congr 1 <;> simp [pairDet] <;> ring

private theorem frameMatrix_eq {t : MobiusTriple} {p q r : ℂ × ℂ}
    (hp : pairPoint p = t.val.1) (hq : pairPoint q = t.val.2.1) (hr : pairPoint r = t.val.2.2)
    (hp' : p.1 ≠ 0 ∨ p.2 ≠ 0) (hq' : q.1 ≠ 0 ∨ q.2 ≠ 0) (hr' : r.1 ≠ 0 ∨ r.2 ≠ 0) :
    mobiusMap (frameMatrix p q r) = mobiusMap (normalMatrix t) := by
  have hqp := pairDet_ne (by rw [hq, hp]; exact t.property.1.symm) hq' hp'
  have hqr := pairDet_ne (by rw [hq, hr]; exact t.property.2.2) hq' hr'
  have hpr := pairDet_ne (by rw [hp, hr]; exact t.property.2.1) hp' hr'
  have hpp (v : ℂ × ℂ) : pairDet v v = 0 := sub_self _
  obtain ⟨ht₀, ht₁, hti⟩ := normalMatrix_values t
  apply mobiusMap_eq_of_triple _ _ (frameMatrix_regular hp hq hr hp' hq' hr')
    (regular_normalMatrix t) _ _ _ t.property.1 t.property.2.1 t.property.2.2
  · rw [ht₀, ← hp, frameMatrix_map_pair _ _ _ _ hp', hpp]
    simp [spherePair, mul_ne_zero hpr hqp]
  · rw [ht₁, ← hq, frameMatrix_map_pair _ _ _ _ hq', mul_comm (pairDet q r) (pairDet q p)]
    simp [spherePair, mul_ne_zero hqp hqr]
  · rw [hti, ← hr, frameMatrix_map_pair _ _ _ _ hr', hpp]
    simp [spherePair]

private theorem sphereChart_exists (x : S) : ∃ c, x ∈ (sphereCoordinate c).source := by
  by_cases h : x = sphereInfty
  · refine ⟨.reciprocal, ?_⟩
    simp [h, sphereCoordinate, D12Complex.infinityChart,
      D12Complex.sphereInfty, D12Complex.sphereFinite]
  · exact ⟨.finite, h⟩

private theorem sphereChart_open (c : SphereCoordinate) : IsOpen (sphereCoordinate c).source := by
  cases c
  · exact D12Complex.finiteChart_homeomorph.1
  · exact D12Complex.infinityChart_homeomorph.1

private theorem sphereChart_continuous (c : SphereCoordinate) :
    ContinuousOn (sphereCoordinate c) (sphereCoordinate c).source := by
  cases c
  · exact continuousOn_finiteCoordinate
  · exact continuousOn_infinityCoordinate

private abbrev liftPair (c : SphereCoordinate) (x : S) : ℂ × ℂ :=
  chartPair c (sphereCoordinate c x)

private theorem liftPair_rep {c : SphereCoordinate} {x : S} (hx : x ∈ (sphereCoordinate c).source) :
    pairPoint (liftPair c x) = x :=
  (chartPair_rep c _).trans ((sphereCoordinate c).left_inv hx)

private theorem liftPair_nonzero (c : SphereCoordinate) (x : S) :
    (liftPair c x).1 ≠ 0 ∨ (liftPair c x).2 ≠ 0 :=
  chartPair_nonzero c _

private abbrev frameAt (t : MobiusTriple) (c d e : SphereCoordinate) : Coefficients :=
  frameMatrix (liftPair c t.val.1) (liftPair d t.val.2.1) (liftPair e t.val.2.2)

private def ChartsAt (t : MobiusTriple) (c d e : SphereCoordinate) : Prop :=
  t.val.1 ∈ (sphereCoordinate c).source ∧
    t.val.2.1 ∈ (sphereCoordinate d).source ∧ t.val.2.2 ∈ (sphereCoordinate e).source

private theorem frameAt_regular {t : MobiusTriple} {c d e : SphereCoordinate}
    (h : ChartsAt t c d e) : Regular (frameAt t c d e) :=
  frameMatrix_regular (liftPair_rep h.1) (liftPair_rep h.2.1) (liftPair_rep h.2.2)
    (liftPair_nonzero _ _) (liftPair_nonzero _ _) (liftPair_nonzero _ _)

private theorem frameAt_map {t : MobiusTriple} {c d e : SphereCoordinate}
    (h : ChartsAt t c d e) : mobiusMap (frameAt t c d e) = mobiusMap (normalMatrix t) :=
  frameMatrix_eq (liftPair_rep h.1) (liftPair_rep h.2.1) (liftPair_rep h.2.2)
    (liftPair_nonzero _ _) (liftPair_nonzero _ _) (liftPair_nonzero _ _)

private theorem chartsAt_exists (t : MobiusTriple) : ∃ c d e, ChartsAt t c d e := by
  obtain ⟨c, hc⟩ := sphereChart_exists t.val.1
  obtain ⟨d, hd⟩ := sphereChart_exists t.val.2.1
  obtain ⟨e, he⟩ := sphereChart_exists t.val.2.2
  exact ⟨c, d, e, hc, hd, he⟩

private theorem localNormalization {t u : MobiusTriple} {c d e C D E : SphereCoordinate}
    (ht : ChartsAt t c d e) (hu : ChartsAt u C D E) :
    mobiusMap (inverseCoefficients (frameAt u C D E) * frameAt t c d e) =
      mobiusNormalization t u := by
  have ht' := frameAt_regular ht
  have hu' := frameAt_regular hu
  have hinv :
      mobiusMap (inverseCoefficients (frameAt u C D E)) =
        mobiusMap (inverseCoefficients (normalMatrix u)) := by
    funext z
    let x := mobiusMap (inverseCoefficients (normalMatrix u)) z
    have hx : mobiusMap (normalMatrix u) x = z := (mobiusMap_inverse _ (regular_normalMatrix u)).2 z
    have hx' : mobiusMap (frameAt u C D E) x = z := by rw [frameAt_map hu, hx]
    exact (show mobiusMap (inverseCoefficients (frameAt u C D E)) z = x from
      hx' ▸ (mobiusMap_inverse _ hu').1 x)
  funext z
  rw [mobiusMap_mul _ _ (regular_inverseCoefficients _ hu') ht',
    Function.comp_apply, hinv, frameAt_map ht, normalization_apply]

private def matPair (M : Coefficients) (v : ℂ × ℂ) : ℂ × ℂ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

private theorem matPair_rep (M : Coefficients) (v : ℂ × ℂ) (h : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    pairPoint (matPair M v) = mobiusMap M (pairPoint v) :=
  (mobiusMap_pair _ _ _ h).symm

private theorem contAt_pairPoint {X : Type*} [TopologicalSpace X] {f : X → ℂ × ℂ} {a : X}
    (hf : ContinuousAt f a) (hn : (f a).1 ≠ 0 ∨ (f a).2 ≠ 0) :
    ContinuousAt (fun x => pairPoint (f x)) a := by
  rcases hn with hn | hn
  · apply (continuous_infinityParametrization.continuousAt.comp (hf.snd.div hf.fst hn)).congr
    filter_upwards [hf.fst.eventually_ne hn] with x hx
    exact (spherePair_eq_infinityParametrization _ _ hx).symm
  · apply (continuous_sphereFinite.continuousAt.comp (hf.fst.div hf.snd hn)).congr
    filter_upwards [hf.snd.eventually_ne hn] with x hx
    exact (ite_eq_right hx).symm

private theorem contAt_liftPair {X : Type*} [TopologicalSpace X] {f : X → S} {a : X}
    (hf : ContinuousAt f a) {c : SphereCoordinate} (hc : f a ∈ (sphereCoordinate c).source) :
    ContinuousAt (fun x => liftPair c (f x)) a := by
  have h := ((sphereChart_continuous c) _ hc).continuousAt ((sphereChart_open _).mem_nhds hc)
  have hcomp := h.comp hf
  cases c
  · exact hcomp.prodMk continuousAt_const
  · exact continuousAt_const.prodMk hcomp

private theorem contAt_frame {X : Type*} [TopologicalSpace X] {p q r : X → ℂ × ℂ} {a : X}
    (hp : ContinuousAt p a) (hq : ContinuousAt q a) (hr : ContinuousAt r a) :
    ContinuousAt (fun x => frameMatrix (p x) (q x) (r x)) a := by
  apply continuousAt_pi.2
  intro i
  apply continuousAt_pi.2
  intro j
  fin_cases i <;> fin_cases j <;> simp [frameMatrix, pairDet] <;> fun_prop

private theorem contAt_invMatrix {X : Type*} [TopologicalSpace X] {M : X → Coefficients} {a : X}
    (h : ContinuousAt M a) : ContinuousAt (fun x => inverseCoefficients (M x)) a := by
  have hentry (i j : Fin 2) : ContinuousAt (fun x => M x i j) a :=
    continuousAt_pi.mp (continuousAt_pi.mp h i) j
  apply continuousAt_pi.2
  intro i
  apply continuousAt_pi.2
  intro j
  fin_cases i <;> fin_cases j <;> simp [inverseCoefficients] <;> fun_prop

private theorem contAt_matPair {X : Type*} [TopologicalSpace X]
    {M : X → Coefficients} {v : X → ℂ × ℂ} {a : X}
    (hM : ContinuousAt M a) (hv : ContinuousAt v a) :
    ContinuousAt (fun x => matPair (M x) (v x)) a := by
  have hentry (i j : Fin 2) : ContinuousAt (fun x => M x i j) a :=
    continuousAt_pi.mp (continuousAt_pi.mp hM i) j
  unfold matPair
  fun_prop

private theorem chartAt_eventual {X : Type*} [TopologicalSpace X] {f : X → S} {a : X}
    (hf : ContinuousAt f a) {c : SphereCoordinate} (hc : f a ∈ (sphereCoordinate c).source) :
    ∀ᶠ x in 𝓝 a, f x ∈ (sphereCoordinate c).source :=
  hf.preimage_mem_nhds ((sphereChart_open _).mem_nhds hc)

private theorem chartsAt_eventual {X : Type*} [TopologicalSpace X] {t : X → MobiusTriple} {a : X}
    (hp : ContinuousAt (fun x => (t x).val.1) a)
    (hq : ContinuousAt (fun x => (t x).val.2.1) a)
    (hr : ContinuousAt (fun x => (t x).val.2.2) a)
    {c d e : SphereCoordinate} (h : ChartsAt (t a) c d e) :
    ∀ᶠ x in 𝓝 a, ChartsAt (t x) c d e :=
  (chartAt_eventual hp h.1).and ((chartAt_eventual hq h.2.1).and (chartAt_eventual hr h.2.2))

private theorem continuous_evaluation :
    Continuous (fun v : (MobiusTriple × MobiusTriple) × S =>
      mobiusNormalization v.1.1 v.1.2 v.2) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let p : (MobiusTriple × MobiusTriple) × S → MobiusTriple := fun x => x.1.1
  let q : (MobiusTriple × MobiusTriple) × S → MobiusTriple := fun x => x.1.2
  let z : (MobiusTriple × MobiusTriple) × S → S := Prod.snd
  obtain ⟨c, d, e, ht⟩ := chartsAt_exists (p a)
  obtain ⟨C, D, E, hu⟩ := chartsAt_exists (q a)
  obtain ⟨f, hf⟩ := sphereChart_exists (z a)
  have hp : Continuous fun x => (p x).val := continuous_subtype_val.comp continuous_fst.fst
  have hq : Continuous fun x => (q x).val := continuous_subtype_val.comp continuous_fst.snd
  have hz : Continuous z := continuous_snd
  let M x := frameAt (p x) c d e
  let N x := frameAt (q x) C D E
  have hM : ContinuousAt M a :=
    contAt_frame (contAt_liftPair hp.fst.continuousAt ht.1)
      (contAt_liftPair hp.snd.fst.continuousAt ht.2.1) (contAt_liftPair hp.snd.snd.continuousAt ht.2.2)
  have hN : ContinuousAt N a :=
    contAt_frame (contAt_liftPair hq.fst.continuousAt hu.1)
      (contAt_liftPair hq.snd.fst.continuousAt hu.2.1) (contAt_liftPair hq.snd.snd.continuousAt hu.2.2)
  let T x := inverseCoefficients (N x) * M x
  have hT : ContinuousAt T a := (contAt_invMatrix hN).mul hM
  have hreg : Regular (T a) := regular_mul _ _
    (regular_inverseCoefficients _ (frameAt_regular hu)) (frameAt_regular ht)
  have hne := image_pair_nonzero _ hreg _ _ (liftPair_nonzero f (z a))
  apply (contAt_pairPoint (contAt_matPair hT (contAt_liftPair hz.continuousAt hf)) hne).congr
  filter_upwards [chartsAt_eventual hp.fst.continuousAt hp.snd.fst.continuousAt hp.snd.snd.continuousAt ht,
    chartsAt_eventual hq.fst.continuousAt hq.snd.fst.continuousAt hq.snd.snd.continuousAt hu,
    chartAt_eventual hz.continuousAt hf] with x ht' hu' hx
  change pairPoint (matPair (T x) (liftPair f (z x))) = mobiusNormalization (p x) (q x) (z x)
  rw [matPair_rep _ _ (liftPair_nonzero _ _), liftPair_rep hx]
  exact congrFun (localNormalization ht' hu') _

theorem mobiusNormalization_continuous : MobiusSpec.mobiusNormalization_continuous_type := by
  let swap : (MobiusTriple × MobiusTriple) × S → (MobiusTriple × MobiusTriple) × S :=
    fun x => ((x.1.2, x.1.1), x.2)
  have hswap : Continuous swap := (continuous_fst.snd.prodMk continuous_fst.fst).prodMk continuous_snd
  have hs := continuous_evaluation.comp hswap
  dsimp only [Function.comp_def, swap] at hs
  unfold MobiusSpec.mobiusNormalization_continuous_type
  apply Continuous.prodMk
  · exact continuous_evaluation
  · exact hs

private theorem continuous_sphericalDist :
    Continuous (fun v : S × S => sphericalDist v.1 v.2) := by
  change Continuous (fun v : S × S => Real.arcsin (chordal v.1 v.2))
  simp only [chordal_half_chord]
  have hst : Continuous (stereographic : S → Euclidean3) := continuous_stereographic
  exact Real.continuous_arcsin.comp ((hst.comp continuous_fst).dist (hst.comp continuous_snd) |>.div_const 2)

private theorem isCompact_separated (ε : ℝ) (hε : 0 < ε) :
    IsCompact {t : MobiusTriple | MobiusSpec.tripleSeparation ε t} := by
  let K : Set (S × S × S) := {t |
    ε ≤ sphericalDist t.1 t.2.1 ∧ ε ≤ sphericalDist t.1 t.2.2 ∧ ε ≤ sphericalDist t.2.1 t.2.2}
  have hc : IsClosed K := by
    have h₁ : Continuous (fun t : S × S × S => sphericalDist t.1 t.2.1) :=
      continuous_sphericalDist.comp (continuous_fst.prodMk continuous_snd.fst)
    have h₂ : Continuous (fun t : S × S × S => sphericalDist t.1 t.2.2) :=
      continuous_sphericalDist.comp (continuous_fst.prodMk continuous_snd.snd)
    have h₃ : Continuous (fun t : S × S × S => sphericalDist t.2.1 t.2.2) :=
      continuous_sphericalDist.comp (continuous_snd.fst.prodMk continuous_snd.snd)
    exact (isClosed_le continuous_const h₁).inter
      ((isClosed_le continuous_const h₂).inter (isClosed_le continuous_const h₃))
  apply Subtype.isCompact_iff.mpr
  suffices Subtype.val '' {t : MobiusTriple | MobiusSpec.tripleSeparation ε t} = K by
    rw [this]
    exact hc.isCompact
  ext t
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro ht
    have hne (x y : S) (h : ε ≤ sphericalDist x y) : x ≠ y := by
      rintro rfl
      have h0 : sphericalDist x x = 0 := by simp [DiskSpec.sphericalDist, chordal_self]
      linarith
    exact ⟨⟨t, hne _ _ ht.1, hne _ _ ht.2.1, hne _ _ ht.2.2⟩, ht, rfl⟩

private def normalizationMap (t u : MobiusTriple) : C(S, S) :=
  ⟨mobiusNormalization t u,
    continuousOn_univ.mp (D12Complex.sphereHolomorphicOn_continuousOn _ _
      (mobiusNormalization_inverse t u).1)⟩

private theorem continuous_normalizationMap :
    Continuous (fun v : MobiusTriple × MobiusTriple => normalizationMap v.1 v.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_evaluation

theorem mobiusNormalization_compact : MobiusSpec.mobiusNormalization_compact_type := by
  intro ε hε
  let K : Set MobiusTriple := {t | MobiusSpec.tripleSeparation ε t}
  let f : MobiusTriple × MobiusTriple → C(S, S) × C(S, S) :=
    fun v => (normalizationMap v.1 v.2, normalizationMap v.2 v.1)
  have hswap : Continuous (fun v : MobiusTriple × MobiusTriple => (v.2, v.1)) :=
    continuous_snd.prodMk continuous_fst
  have hs := continuous_normalizationMap.comp hswap
  dsimp only [Function.comp_def] at hs
  have hf : Continuous f := by
    unfold f
    exact continuous_normalizationMap.prodMk hs
  have hK : IsCompact (K ×ˢ K) := (isCompact_separated ε hε).prod (isCompact_separated ε hε)
  convert hK.image hf using 1
  ext fg
  constructor
  · rintro ⟨t, u, ht, hu, h₁, h₂⟩
    exact ⟨(t, u), ⟨ht, hu⟩, Prod.ext (ContinuousMap.coe_injective h₁.symm)
      (ContinuousMap.coe_injective h₂.symm)⟩
  · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    exact ⟨t, u, ht, hu, rfl, rfl⟩

private theorem germ_iff_analytic {f : ℂ → ℂ} {a : ℂ} :
    HolomorphicGermAt f a ↔ AnalyticAt ℂ f a :=
  (D12Complex.holomorphicGermAt_iff_eventually f a).trans
    Complex.analyticAt_iff_eventually_differentiableAt.symm

private theorem analytic_liftPair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : X → S} {a : X} {c : SphereCoordinate}
    (h : AnalyticAt ℂ (fun x => sphereCoordinate c (f x)) a) :
    AnalyticAt ℂ (fun x => (liftPair c (f x)).1) a ∧
      AnalyticAt ℂ (fun x => (liftPair c (f x)).2) a := by
  cases c
  · exact ⟨h, analyticAt_const⟩
  · exact ⟨analyticAt_const, h⟩

private theorem analytic_frame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p q r : X → ℂ × ℂ) (a : X)
    (hp : AnalyticAt ℂ (fun x => (p x).1) a ∧ AnalyticAt ℂ (fun x => (p x).2) a)
    (hq : AnalyticAt ℂ (fun x => (q x).1) a ∧ AnalyticAt ℂ (fun x => (q x).2) a)
    (hr : AnalyticAt ℂ (fun x => (r x).1) a ∧ AnalyticAt ℂ (fun x => (r x).2) a)
    (i j : Fin 2) : AnalyticAt ℂ (fun x => frameMatrix (p x) (q x) (r x) i j) a := by
  obtain ⟨hp₀, hp₁⟩ := hp
  obtain ⟨hq₀, hq₁⟩ := hq
  obtain ⟨hr₀, hr₁⟩ := hr
  fin_cases i <;> fin_cases j <;> simp [frameMatrix, pairDet] <;> fun_prop

private theorem analytic_normalizationEntry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M N : X → Coefficients} {a : X}
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) a)
    (hN : ∀ i j, AnalyticAt ℂ (fun x => N x i j) a) (i j : Fin 2) :
    AnalyticAt ℂ (fun x => (inverseCoefficients (N x) * M x) i j) a := by
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, inverseCoefficients] <;> fun_prop

private theorem analytic_pairPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {v : X → ℂ × ℂ} {a : X}
    (h₁ : AnalyticAt ℂ (fun x => (v x).1) a) (h₂ : AnalyticAt ℂ (fun x => (v x).2) a)
    (hn : (v a).1 ≠ 0 ∨ (v a).2 ≠ 0) :
    MobiusSpec.sphereAnalyticAt (fun x => pairPoint (v x)) a := by
  refine ⟨contAt_pairPoint (h₁.continuousAt.prodMk h₂.continuousAt) hn, ?_⟩
  obtain ⟨d, hd⟩ := sphereChart_exists (pairPoint (v a))
  refine ⟨d, hd, ?_⟩
  have ha := (spherePair_chart d _ _ hn).1 hd
  cases d with
  | finite =>
    have hd' : (v a).2 ≠ 0 := ha.1
    refine (h₁.div h₂ hd').congr ?_
    filter_upwards [h₂.continuousAt.eventually_ne hd'] with x hx
    change (v x).1 / (v x).2 = finiteCoordinate (spherePair (v x).1 (v x).2)
    simp [spherePair, hx, finiteCoordinate, D12Complex.sphereFinite]
  | reciprocal =>
    have hd' : (v a).1 ≠ 0 := ha.1
    refine (h₂.div h₁ hd').congr ?_
    filter_upwards [h₁.continuousAt.eventually_ne hd'] with x hx
    have ht : (v x).2 / (v x).1 ∈ D12Complex.infinityChart.target := mem_univ _
    change (v x).2 / (v x).1 = D12Complex.infinityChart (spherePair (v x).1 (v x).2)
    rw [spherePair_eq_infinityParametrization _ _ hx]
    exact (D12Complex.infinityChart.right_inv ht).symm

private theorem normalization_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {t u : X → MobiusTriple} {z : X → S} {a : X}
    (hp : MobiusSpec.sphereAnalyticAt (fun x => (t x).val.1) a)
    (hq : MobiusSpec.sphereAnalyticAt (fun x => (t x).val.2.1) a)
    (hr : MobiusSpec.sphereAnalyticAt (fun x => (t x).val.2.2) a)
    (hP : MobiusSpec.sphereAnalyticAt (fun x => (u x).val.1) a)
    (hQ : MobiusSpec.sphereAnalyticAt (fun x => (u x).val.2.1) a)
    (hR : MobiusSpec.sphereAnalyticAt (fun x => (u x).val.2.2) a)
    (hz : MobiusSpec.sphereAnalyticAt z a) :
    MobiusSpec.sphereAnalyticAt (fun x => mobiusNormalization (t x) (u x) (z x)) a := by
  obtain ⟨c, hc, hc'⟩ := hp.2
  obtain ⟨d, hd, hd'⟩ := hq.2
  obtain ⟨e, he, he'⟩ := hr.2
  obtain ⟨C, hC, hC'⟩ := hP.2
  obtain ⟨D, hD, hD'⟩ := hQ.2
  obtain ⟨E, hE, hE'⟩ := hR.2
  obtain ⟨f, hf, hf'⟩ := hz.2
  let M x := frameAt (t x) c d e
  let N x := frameAt (u x) C D E
  let T x := inverseCoefficients (N x) * M x
  let v x := matPair (T x) (liftPair f (z x))
  have hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) a := analytic_frame _ _ _ _
    (analytic_liftPair hc') (analytic_liftPair hd') (analytic_liftPair he')
  have hN : ∀ i j, AnalyticAt ℂ (fun x => N x i j) a := analytic_frame _ _ _ _
    (analytic_liftPair hC') (analytic_liftPair hD') (analytic_liftPair hE')
  have hT : ∀ i j, AnalyticAt ℂ (fun x => T x i j) a := analytic_normalizationEntry hM hN
  obtain ⟨hz₀, hz₁⟩ := analytic_liftPair hf'
  have hv₀ : AnalyticAt ℂ (fun x => (v x).1) a := by dsimp only [v, matPair]; fun_prop
  have hv₁ : AnalyticAt ℂ (fun x => (v x).2) a := by dsimp only [v, matPair]; fun_prop
  have hreg : Regular (T a) := regular_mul _ _
    (regular_inverseCoefficients _ (frameAt_regular ⟨hC, hD, hE⟩)) (frameAt_regular ⟨hc, hd, he⟩)
  have hv := analytic_pairPoint hv₀ hv₁ (image_pair_nonzero _ hreg _ _ (liftPair_nonzero _ _))
  have heq : (fun x => pairPoint (v x)) =ᶠ[𝓝 a] (fun x => mobiusNormalization (t x) (u x) (z x)) := by
    filter_upwards [chartsAt_eventual hp.1 hq.1 hr.1 ⟨hc, hd, he⟩,
      chartsAt_eventual hP.1 hQ.1 hR.1 ⟨hC, hD, hE⟩, chartAt_eventual hz.1 hf] with x ht hu hzx
    change pairPoint (matPair (T x) (liftPair f (z x))) = mobiusNormalization (t x) (u x) (z x)
    rw [matPair_rep _ _ (liftPair_nonzero _ _), liftPair_rep hzx]
    exact congrFun (localNormalization ht hu) _
  obtain ⟨k, hk, hk'⟩ := hv.2
  refine ⟨hv.1.congr heq, k, ?_, ?_⟩
  · simpa only [← heq.eq_of_nhds] using hk
  · exact hk'.congr (heq.fun_comp _)

theorem mobiusNormalization_analytic : MobiusSpec.mobiusNormalization_analytic_type := by
  intro n t u z a hp hq hr hP hQ hR hz
  exact normalization_analytic hp hq hr hP hQ hR hz

private theorem sphereAnalyticAt_iff {f : ℂ → S} {a : ℂ} :
    MobiusSpec.sphereAnalyticAt f a ↔ PlaneSphereHolomorphicAt f a := by
  exact and_congr_right' (exists_congr fun _ => and_congr_right' germ_iff_analytic.symm)

theorem mobiusNormalization_holomorphic : MobiusSpec.mobiusNormalization_holomorphic_type := by
  intro t u z a hp hq hr hP hQ hR hz
  exact sphereAnalyticAt_iff.mp (normalization_analytic
    (sphereAnalyticAt_iff.mpr hp) (sphereAnalyticAt_iff.mpr hq) (sphereAnalyticAt_iff.mpr hr)
    (sphereAnalyticAt_iff.mpr hP) (sphereAnalyticAt_iff.mpr hQ) (sphereAnalyticAt_iff.mpr hR)
    (sphereAnalyticAt_iff.mpr hz))

private def pairNormSq (v : ℂ × ℂ) : ℝ := Complex.normSq v.1 + Complex.normSq v.2

private theorem pairNormSq_pos {v : ℂ × ℂ} (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) : 0 < pairNormSq v := by
  rcases hv with h | h
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)

private theorem pairDet_matPair (M : Coefficients) (v w : ℂ × ℂ) :
    pairDet (matPair M v) (matPair M w) = M.det * pairDet v w := by
  simp only [pairDet, matPair, Matrix.det_fin_two]
  ring

/-- The factor in the squared chordal distance formula extends across the diagonal. -/
private def distortionSq (M : Coefficients) (v w : ℂ × ℂ) : ℝ :=
  Complex.normSq M.det * (pairNormSq v * pairNormSq w) /
    (pairNormSq (matPair M v) * pairNormSq (matPair M w))

private theorem chordal_distortionSq (M : Coefficients) (hM : Regular M) (v w : ℂ × ℂ)
    (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) (hw : w.1 ≠ 0 ∨ w.2 ≠ 0) :
    chordal (mobiusMap M (pairPoint v)) (mobiusMap M (pairPoint w)) ^ 2 =
      distortionSq M v w * chordal (pairPoint v) (pairPoint w) ^ 2 := by
  have hMv := image_pair_nonzero M hM _ _ hv
  have hMw := image_pair_nonzero M hM _ _ hw
  have h₁ : chordal (pairPoint v) (pairPoint w) ^ 2 =
      Complex.normSq (pairDet v w) / (pairNormSq v * pairNormSq w) :=
    chordal_pair_sq _ _ _ _ hv hw
  have h₂ : chordal (pairPoint (matPair M v)) (pairPoint (matPair M w)) ^ 2 =
      Complex.normSq (pairDet (matPair M v) (matPair M w)) /
        (pairNormSq (matPair M v) * pairNormSq (matPair M w)) :=
    chordal_pair_sq _ _ _ _ hMv hMw
  rw [← matPair_rep _ _ hv, ← matPair_rep _ _ hw, h₁, h₂, pairDet_matPair, Complex.normSq_mul]
  unfold distortionSq
  field_simp [(pairNormSq_pos hv).ne', (pairNormSq_pos hw).ne',
    (pairNormSq_pos (v := matPair M v) hMv).ne', (pairNormSq_pos (v := matPair M w) hMw).ne']

private theorem contAt_distortionSq {X : Type*} [TopologicalSpace X] {M : X → Coefficients}
    {v w : X → ℂ × ℂ} {a : X} (hM : ContinuousAt M a) (hv : ContinuousAt v a)
    (hw : ContinuousAt w a) (hr : Regular (M a))
    (hv' : (v a).1 ≠ 0 ∨ (v a).2 ≠ 0) (hw' : (w a).1 ≠ 0 ∨ (w a).2 ≠ 0) :
    ContinuousAt (fun x => distortionSq (M x) (v x) (w x)) a := by
  have hentry (i j : Fin 2) : ContinuousAt (fun x => M x i j) a :=
    continuousAt_pi.mp (continuousAt_pi.mp hM i) j
  have hd : ContinuousAt (fun x => (M x).det) a := by simp only [Matrix.det_fin_two]; fun_prop
  have hpair {f : X → ℂ × ℂ} (hf : ContinuousAt f a) :
      ContinuousAt (fun x => pairNormSq (f x)) a :=
    (Complex.continuous_normSq.continuousAt.comp hf.fst).add
      (Complex.continuous_normSq.continuousAt.comp hf.snd)
  exact ((Complex.continuous_normSq.continuousAt.comp hd).mul ((hpair hv).mul (hpair hw))).div
    ((hpair (contAt_matPair hM hv)).mul (hpair (contAt_matPair hM hw)))
    (mul_ne_zero (pairNormSq_pos (image_pair_nonzero _ hr _ _ hv')).ne'
      (pairNormSq_pos (image_pair_nonzero _ hr _ _ hw')).ne')

private abbrev NormalizationSample := (MobiusTriple × MobiusTriple) × S × S

private def squaredDistortionBound (L : ℝ) (v : NormalizationSample) : Prop :=
  chordal (mobiusNormalization v.1.1 v.1.2 v.2.1) (mobiusNormalization v.1.1 v.1.2 v.2.2) ^ 2 ≤
    L * chordal v.2.1 v.2.2 ^ 2

private theorem local_squaredDistortionBound (a : NormalizationSample) :
    ∃ L : ℝ, ∀ᶠ x in 𝓝 a, squaredDistortionBound L x := by
  let p : NormalizationSample → MobiusTriple := fun x => x.1.1
  let q : NormalizationSample → MobiusTriple := fun x => x.1.2
  let x₁ : NormalizationSample → S := fun x => x.2.1
  let x₂ : NormalizationSample → S := fun x => x.2.2
  obtain ⟨c, d, e, ht⟩ := chartsAt_exists (p a)
  obtain ⟨C, D, E, hu⟩ := chartsAt_exists (q a)
  obtain ⟨f, hf⟩ := sphereChart_exists (x₁ a)
  obtain ⟨g, hg⟩ := sphereChart_exists (x₂ a)
  have hp : Continuous fun x => (p x).val := continuous_subtype_val.comp continuous_fst.fst
  have hq : Continuous fun x => (q x).val := continuous_subtype_val.comp continuous_fst.snd
  have hx₁ : Continuous x₁ := continuous_snd.fst
  have hx₂ : Continuous x₂ := continuous_snd.snd
  let M x := frameAt (p x) c d e
  let N x := frameAt (q x) C D E
  have hM : ContinuousAt M a :=
    contAt_frame (contAt_liftPair hp.fst.continuousAt ht.1)
      (contAt_liftPair hp.snd.fst.continuousAt ht.2.1) (contAt_liftPair hp.snd.snd.continuousAt ht.2.2)
  have hN : ContinuousAt N a :=
    contAt_frame (contAt_liftPair hq.fst.continuousAt hu.1)
      (contAt_liftPair hq.snd.fst.continuousAt hu.2.1) (contAt_liftPair hq.snd.snd.continuousAt hu.2.2)
  let T x := inverseCoefficients (N x) * M x
  have hT : ContinuousAt T a := (contAt_invMatrix hN).mul hM
  have hreg : Regular (T a) := regular_mul _ _
    (regular_inverseCoefficients _ (frameAt_regular hu)) (frameAt_regular ht)
  let v x := liftPair f (x₁ x)
  let w x := liftPair g (x₂ x)
  have hdist := contAt_distortionSq hT (contAt_liftPair hx₁.continuousAt hf)
    (contAt_liftPair hx₂.continuousAt hg) hreg (liftPair_nonzero f (x₁ a)) (liftPair_nonzero g (x₂ a))
  let L := distortionSq (T a) (v a) (w a) + 1
  have hL : ∀ᶠ x in 𝓝 a, distortionSq (T x) (v x) (w x) < L :=
    hdist.eventually_lt continuousAt_const (lt_add_one _)
  refine ⟨L, ?_⟩
  filter_upwards [hL,
    chartsAt_eventual hp.fst.continuousAt hp.snd.fst.continuousAt hp.snd.snd.continuousAt ht,
    chartsAt_eventual hq.fst.continuousAt hq.snd.fst.continuousAt hq.snd.snd.continuousAt hu,
    chartAt_eventual hx₁.continuousAt hf, chartAt_eventual hx₂.continuousAt hg]
    with x hx ht' hu' hf' hg'
  have hreg' : Regular (T x) := regular_mul _ _
    (regular_inverseCoefficients _ (frameAt_regular hu')) (frameAt_regular ht')
  have heq : mobiusMap (T x) = mobiusNormalization (p x) (q x) := localNormalization ht' hu'
  have h := chordal_distortionSq (T x) hreg' (v x) (w x)
    (liftPair_nonzero _ _) (liftPair_nonzero _ _)
  have hvx : pairPoint (v x) = x₁ x := liftPair_rep hf'
  have hwx : pairPoint (w x) = x₂ x := liftPair_rep hg'
  rw [hvx, hwx, heq] at h
  exact h.le.trans (mul_le_mul_of_nonneg_right hx.le (sq_nonneg _))

private theorem uniform_squaredDistortionBound (ε : ℝ) (hε : 0 < ε) :
    ∃ L ≥ (1 : ℝ), ∀ t u : MobiusTriple,
      MobiusSpec.tripleSeparation ε t → MobiusSpec.tripleSeparation ε u →
      ∀ x y : S, squaredDistortionBound L ((t,u),x,y) := by
  let K : Set MobiusTriple := {t | MobiusSpec.tripleSeparation ε t}
  let W : Set NormalizationSample := (K ×ˢ K) ×ˢ univ
  have hW : IsCompact W :=
    ((isCompact_separated ε hε).prod (isCompact_separated ε hε)).prod isCompact_univ
  choose L hL using local_squaredDistortionBound
  obtain ⟨s, hs, hcover⟩ := hW.elim_nhds_subcover (fun a => {x | squaredDistortionBound (L a) x})
    (fun a _ => hL a)
  have hb : BddAbove (L '' (s : Set NormalizationSample)) := (s.finite_toSet.image L).bddAbove
  obtain ⟨B, hB⟩ := hb
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro t u ht hu x y
  have hz : ((t,u),x,y) ∈ W := ⟨⟨ht, hu⟩, trivial⟩
  obtain ⟨a, ha, ha'⟩ := mem_iUnion₂.mp (hcover hz)
  exact ha'.trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (hB ⟨a, ha, rfl⟩)) (sq_nonneg _))

theorem mobiusNormalization_biLipschitz : MobiusSpec.mobiusNormalization_biLipschitz_type := by
  intro ε hε
  obtain ⟨L, hL, hbound⟩ := uniform_squaredDistortionBound ε hε
  let K := (Real.pi / 2) * L
  have hK : 1 ≤ K := by
    have hpi : 1 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    exact one_le_mul_of_one_le_of_one_le hpi hL
  have upper (t u : MobiusTriple) (ht : MobiusSpec.tripleSeparation ε t)
      (hu : MobiusSpec.tripleSeparation ε u) (x y : S) :
      sphericalDist (mobiusNormalization t u x) (mobiusNormalization t u y) ≤
        K * sphericalDist x y := by
    let X := mobiusNormalization t u x
    let Y := mobiusNormalization t u y
    have hs : chordal X Y ^ 2 ≤ L * chordal x y ^ 2 := hbound t u ht hu x y
    have hl : L ≤ L ^ 2 := by nlinarith
    have hc : chordal X Y ≤ L * chordal x y := by
      apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (chordal_nonneg _ _))
      rw [mul_pow]
      exact hs.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    have h₁ := (sphericalChordalBounds X Y).2.1
    have h₂ := (sphericalChordalBounds x y).2.2
    have hpi : 0 < Real.pi / 2 := by positivity
    have h := mul_le_mul_of_nonneg_left
      (h₁.trans (hc.trans (mul_le_mul_of_nonneg_left h₂ (by linarith)))) hpi.le
    rw [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero],
      one_mul, ← mul_assoc] at h
    exact h
  refine ⟨K, hK, fun t u ht hu x y => ⟨?_, upper t u ht hu x y⟩⟩
  have hh := upper u t hu ht (mobiusNormalization t u x) (mobiusNormalization t u y)
  have hinv (z : S) : mobiusNormalization u t (mobiusNormalization t u z) = z :=
    (mobiusNormalization_inverse t u).2.2.1 z
  rw [hinv, hinv] at hh
  exact (div_le_iff₀ (by linarith)).mpr (by simpa [mul_comm] using hh)

private theorem chartSpeed (c : SphereCoordinate) (z : ℝ → ℂ) (a : ℝ) (v : ℂ)
    (hz : HasDerivAt z v a) :
    Tendsto (fun t => sphericalDist ((sphereCoordinate c).symm (z t))
      ((sphereCoordinate c).symm (z a)) / |t - a|)
      (𝓝[≠] a) (𝓝 (‖v‖ / (1 + ‖z a‖ ^ 2))) := by
  have hc : ((sphereCoordinate c).symm : ℂ → S) ∈
      ({sphereFinite, infinityParametrization} : Set (ℂ → S)) := by
    cases c
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_singleton _)
  exact sphericalChartSpeed _ hc z a v hz

private theorem continuous_chartInverse (c : SphereCoordinate) :
    Continuous ((sphereCoordinate c).symm : ℂ → S) := by
  cases c
  · exact continuous_sphereFinite
  · exact continuous_infinityParametrization

/-- Test the spherical Lipschitz inequalities on a real line in the source chart. -/
private theorem coordinate_derivative_ratio {F : S → S} {K : ℝ}
    (hF : D12Complex.SphereHolomorphicOn univ F)
    (hLip : ∀ x y, sphericalDist x y / K ≤ sphericalDist (F x) (F y) ∧
      sphericalDist (F x) (F y) ≤ K * sphericalDist x y)
    (c d : SphereCoordinate) (x : S) (hc : x ∈ (sphereCoordinate c).source)
    (hd : F x ∈ (sphereCoordinate d).source) :
    let f := fun z => sphereCoordinate d (F ((sphereCoordinate c).symm z))
    let z := sphereCoordinate c x
    DifferentiableAt ℂ f z ∧
      (1 / (1 + ‖z‖ ^ 2)) / K ≤ ‖deriv f z‖ / (1 + ‖sphereCoordinate d (F x)‖ ^ 2) ∧
      ‖deriv f z‖ / (1 + ‖sphereCoordinate d (F x)‖ ^ 2) ≤ K * (1 / (1 + ‖z‖ ^ 2)) := by
  let f := fun z => sphereCoordinate d (F ((sphereCoordinate c).symm z))
  let z := sphereCoordinate c x
  change DifferentiableAt ℂ f z ∧ _
  have hza : (sphereCoordinate c).symm z = x := (sphereCoordinate c).left_inv hc
  have hdiff : DifferentiableAt ℂ f z :=
    (((D12Complex.sphereHolomorphicAt_iff_charts F x c d hc hd).mp (hF.2 x (mem_univ _))).2).differentiableAt
  refine ⟨hdiff, ?_⟩
  let p (t : ℝ) := z + (t : ℂ)
  let q (t : ℝ) := f (p t)
  have hp0 : p 0 = z := by simp [p]
  have hq0 : q 0 = sphereCoordinate d (F x) := by simp only [q, hp0, f, hza]
  have hp : HasDerivAt p 1 0 := Complex.ofRealCLM.hasDerivAt.const_add z
  have hq : HasDerivAt q (deriv f z) 0 := by
    have hshift : HasDerivAt (fun w : ℂ => z + w) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add z
    have hf := hdiff.hasDerivAt
    have hf' : HasDerivAt f (deriv f z) (z + (0 : ℂ)) := by simpa only [add_zero] using hf
    have h := hf'.comp (0 : ℂ) hshift
    have h' : HasDerivAt (fun w : ℂ => f (z + w)) (deriv f z) ((0 : ℝ) : ℂ) := by
      simpa only [Function.comp_apply, mul_one, Complex.ofReal_zero] using! h
    exact h'.comp_ofReal
  have h₁ := chartSpeed c p 0 1 hp
  have h₂ := chartSpeed d q 0 (deriv f z) hq
  rw [hp0, hza] at h₁
  rw [hq0, (sphereCoordinate d).left_inv hd] at h₂
  simp only [sub_zero, norm_one] at h₁
  simp only [sub_zero] at h₂
  have hcurve : ContinuousAt (fun t => F ((sphereCoordinate c).symm (p t))) (0 : ℝ) :=
    (D12Complex.sphereHolomorphicOn_continuousOn _ _ hF).continuousAt (by simp) |>.comp
      ((continuous_chartInverse c).continuousAt.comp hp.continuousAt)
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (sphereCoordinate d).symm (q t) =
      F ((sphereCoordinate c).symm (p t)) := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hmem : F ((sphereCoordinate c).symm (p 0)) ∈ (sphereCoordinate d).source := by
      rwa [hp0, hza]
    filter_upwards [chartAt_eventual hcurve hmem] with t ht
    exact (sphereCoordinate d).left_inv ht
  have h₂' : Tendsto
      (fun t => sphericalDist (F ((sphereCoordinate c).symm (p t))) (F x) / |t|)
      (𝓝[≠] 0) (𝓝 (‖deriv f z‖ / (1 + ‖sphereCoordinate d (F x)‖ ^ 2))) :=
    h₂.congr' (by filter_upwards [he] with t ht using congrArg (fun y => sphericalDist y (F x) / |t|) ht)
  constructor
  · apply le_of_tendsto_of_tendsto (h₁.div_const K) h₂'
    filter_upwards with t
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (hLip _ _).1 (abs_nonneg _)
  · apply le_of_tendsto_of_tendsto h₂' (h₁.const_mul K)
    filter_upwards with t
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hLip _ _).2 (abs_nonneg _)

theorem mobiusNormalization_derivativeBounds : MobiusSpec.mobiusNormalization_derivativeBounds_type := by
  intro ε hε R hR
  obtain ⟨K, hK, h⟩ := mobiusNormalization_biLipschitz ε hε
  refine ⟨K * (1 + R ^ 2), one_le_mul_of_one_le_of_one_le hK (le_add_of_nonneg_right (sq_nonneg _)), ?_⟩
  intro t u ht hu c d x hx hy hs ht'
  obtain ⟨hD, hlo, hhi⟩ := coordinate_derivative_ratio (mobiusNormalization_inverse t u).1
    (h t u ht hu) c d x hx hy
  let A := 1 + ‖sphereCoordinate c x‖ ^ 2
  let B := 1 + ‖sphereCoordinate d (mobiusNormalization t u x)‖ ^ 2
  let D := ‖deriv (fun z => sphereCoordinate d (mobiusNormalization t u ((sphereCoordinate c).symm z)))
    (sphereCoordinate c x)‖
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hA₁ : 1 ≤ A := le_add_of_nonneg_right (sq_nonneg _)
  have hB₁ : 1 ≤ B := le_add_of_nonneg_right (sq_nonneg _)
  have hA₂ : A ≤ 1 + R ^ 2 := by dsimp [A]; nlinarith [norm_nonneg (sphereCoordinate c x)]
  have hB₂ : B ≤ 1 + R ^ 2 := by dsimp [B]; nlinarith [norm_nonneg (sphereCoordinate d (mobiusNormalization t u x))]
  change 1 / A / K ≤ D / B at hlo
  change D / B ≤ K * (1 / A) at hhi
  have hK' : 0 < K := by linarith
  have hD₀ : 0 ≤ D := norm_nonneg _
  refine ⟨hD, ?_, ?_⟩
  · change 1 / (K * (1 + R ^ 2)) ≤ D
    rw [div_div, mul_comm A K] at hlo
    have hL := (div_le_div_iff₀ (mul_pos hK' hA) hB).mp hlo
    rw [one_mul] at hL
    apply (div_le_iff₀ (mul_pos hK' (by positivity))).mpr
    calc
      1 ≤ B := hB₁
      _ ≤ D * (K * A) := hL
      _ ≤ D * (K * (1 + R ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA₂ hK'.le) hD₀
  · change D ≤ K * (1 + R ^ 2)
    rw [mul_one_div] at hhi
    have hU := (div_le_div_iff₀ hB hA).mp hhi
    calc
      D = D * 1 := (mul_one _).symm
      _ ≤ D * A := mul_le_mul_of_nonneg_left hA₁ hD₀
      _ ≤ K * B := hU
      _ ≤ K * (1 + R ^ 2) := mul_le_mul_of_nonneg_left hB₂ hK'.le

end YeChenII
