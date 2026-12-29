import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.CancelZeros
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C02_RATIONAL_DEFINITION
import Mathlib.Topology.Order.DenselyOrdered

namespace JointExpansions.AN13
open Polynomial Filter Topology

private theorem extendBound {a b : ℝ} (hab : a < b) {g : ℝ[X]} (hg : g ≠ 0)
    {u v : Set.Icc a b → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x : Set.Icc a b, g.eval x.val ≠ 0 → u x ≤ v x) (x : Set.Icc a b) :
    u x ≤ v x := by
  let _ : Nontrivial (Set.Icc a b) :=
    ⟨⟨⟨a, le_rfl, hab.le⟩, ⟨b, hab.le, le_rfl⟩, fun e => hab.ne (congrArg Subtype.val e)⟩⟩
  have ht : Tendsto (Subtype.val : Set.Icc a b → ℝ) (𝓝[≠] x) cofinite :=
    Subtype.val_injective.tendsto_cofinite.mono_left (nhdsNE_le_cofinite x)
  exact le_of_tendsto_of_tendsto
    (hu.continuousWithinAt (s := {x}ᶜ) (x := x))
    (hv.continuousWithinAt (s := {x}ᶜ) (x := x))
    ((ht.eventually (eventually_eval_ne_zero_cofinite hg)).mono h)

theorem cancelZeros {a b : ℝ} (hab : a < b) {m n : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) (hne : q ≠ 0)
    (hn : ∀ x : Set.Icc a b, 0 ≤ q.eval x.val)
    (f : C(Set.Icc a b, ℝ)) {d : ℝ} (_hd : 0 ≤ d)
    (herr : ∀ x : Set.Icc a b, |f x * q.eval x.val - p.eval x.val| ≤ d * q.eval x.val) :
    ∃ r ∈ rationalClass a b m n,
      (∀ x : Set.Icc a b, 0 < q.eval x.val → r x = p.eval x.val / q.eval x.val) ∧
      ∀ x : Set.Icc a b, |f x - r x| ≤ d := by
  classical
  let _ := EuclideanDomain.gcdMonoid ℝ[X]
  let g := gcd p q
  let u := p / g
  let v := q / g
  have hg : g ≠ 0 := gcd_ne_zero_of_right hne
  have ep : g * u = p := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left p q)
  have eq : g * v = q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right p q)
  have hc : IsCoprime u v := isCoprime_div_gcd_div_gcd hne
  have cu : Continuous (fun x : Set.Icc a b => u.eval x.val) :=
    u.continuous.comp continuous_subtype_val
  have cv : Continuous (fun x : Set.Icc a b => v.eval x.val) :=
    v.continuous.comp continuous_subtype_val
  have bound : ∀ x : Set.Icc a b, |f x * v.eval x.val - u.eval x.val| ≤ d * |v.eval x.val| := by
    apply extendBound hab hg ((f.continuous.mul cv).sub cu).abs (continuous_const.mul cv.abs)
    intro x hx
    change |f x * v.eval x.val - u.eval x.val| ≤ d * |v.eval x.val|
    apply le_of_mul_le_mul_left _ (abs_pos.mpr hx)
    calc
      _ = |f x * q.eval x.val - p.eval x.val| := by
        rw [← abs_mul, mul_sub, mul_left_comm (g.eval x.val) (f x),
          ← eval_mul, ← eval_mul, ep, eq]
      _ ≤ d * q.eval x.val := herr x
      _ = _ := by
        rw [mul_left_comm _ d, ← abs_mul, ← eval_mul, eq, abs_of_nonneg (hn x)]
  have nz : ∀ x : Set.Icc a b, v.eval x.val ≠ 0 := by
    intro x he
    have hu : u.eval x.val = 0 := by
      simpa [he] using bound x
    obtain ⟨s, t, hst⟩ := hc
    have impossible := congrArg (Polynomial.eval x.val) hst
    simp [eval_add, eval_mul, hu, he] at impossible
  let r : C(Set.Icc a b, ℝ) := ⟨_, cu.div cv nz⟩
  have du : u.natDegree ≤ m := by
    by_cases h : p = 0
    · simp [u, h]
    exact (natDegree_le_of_dvd (show u ∣ p from ⟨g, by rw [mul_comm, ep]⟩) h).trans hp
  have dv : v.natDegree ≤ n :=
    (natDegree_le_of_dvd (show v ∣ q from ⟨g, by rw [mul_comm, eq]⟩) hne).trans hq
  refine ⟨r, (ratioNormalization hab m n r).mpr ⟨u, v, du, dv, fun x => ⟨nz x, rfl⟩⟩, ?_, ?_⟩
  · intro x hx
    have h := hx.ne'
    rw [← eq, eval_mul] at h
    rw [← ep, ← eq, eval_mul, eval_mul, mul_div_mul_left _ _ (mul_ne_zero_iff.mp h).1]
    rfl
  · intro x
    change |f x - u.eval x.val / v.eval x.val| ≤ d
    rw [← mul_div_cancel_right₀ (f x) (nz x), ← sub_div, abs_div, div_le_iff₀ (abs_pos.mpr (nz x))]
    exact bound x

end JointExpansions.AN13
