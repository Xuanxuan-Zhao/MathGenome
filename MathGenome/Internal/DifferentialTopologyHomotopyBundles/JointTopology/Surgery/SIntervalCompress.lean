import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped ContDiff
open Real Filter Topology
namespace JointTopology.Surgery

private theorem smoothFiberInverse (g j : ℝ × ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g)
    (hd : ∀ t x, 0 < deriv (fun y => g (t,y)) x)
    (hl : ∀ t x, j (t,g (t,x)) = x) (hr : ∀ t x, g (t,j (t,x)) = x) :
    ContDiff ℝ ∞ j := by
  let F := fun p : ℝ × ℝ => (p.1, g p)
  let J := fun p : ℝ × ℝ => (p.1, j p)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hg
  suffices ContDiff ℝ ∞ J from contDiff_snd.comp this
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,y⟩
  obtain ⟨x, rfl⟩ : ∃ x, y = g (t,x) := ⟨_, (hr t y).symm⟩
  let D := fderiv ℝ g (t,x)
  have d : HasFDerivAt g D (t,x) := (hg.differentiable (by simp) _).hasFDerivAt
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D
  have dF : HasFDerivAt F L (t,x) := hasFDerivAt_fst.prodMk d
  have dv : 0 < D (0,1) := by
    have e := d.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
    rw [← e.deriv]
    exact hd t x
  have inj : Function.Injective L.toLinearMap := by
    intro u v huv
    change L u = L v at huv
    have h : u.1 = v.1 := by exact (congrArg Prod.fst huv : (L u).1 = (L v).1)
    have k : D (u - v) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Prod.snd huv
    have e : u - v = (u.2 - v.2) • ((0,1) : ℝ × ℝ) := by ext <;> simp [h]
    rw [e, map_smul, smul_eq_mul] at k
    exact Prod.ext h (sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right dv.ne'))
  let E := (LinearEquiv.ofBijective L.toLinearMap
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have de : HasFDerivAt F (E : _ →L[ℝ] _) (t,x) := dF
  have nn : (∞ : ℕ∞ω) ≠ 0 := by simp
  apply (hF.contDiffAt.to_localInverse de nn).congr_of_eventuallyEq
  apply (hF.contDiffAt.hasStrictFDerivAt' de nn).localInverse_unique
  exact Eventually.of_forall fun p => Prod.ext rfl (hl p.1 p.2)

private theorem window (l c r h : ℝ) (lc : l < c) (cr : c ≤ r) (rh : r < h) :
    ∃ B : ℝ → ℝ, ContDiff ℝ ∞ B ∧ (∀ x, 0 ≤ B x ∧ B x ≤ 1) ∧
      (∀ x, x ≤ l ∨ h ≤ x → B x = 0) ∧ (∀ x, c ≤ x → x ≤ r → B x = 1) ∧
      Monotone (fun x => (x-c) * (1-B x)) := by
  let U := fun x => smoothTransition ((x-l)/(c-l))
  let V := fun x => smoothTransition ((h-x)/(h-r))
  have p := sub_pos.mpr lc
  have q := sub_pos.mpr rh
  have u : ∀ x, c ≤ x → U x = 1 := fun x hx =>
    smoothTransition.one_of_one_le ((one_le_div p).mpr (by linarith))
  have v : ∀ x, x ≤ r → V x = 1 := fun x hx =>
    smoothTransition.one_of_one_le ((one_le_div q).mpr (by linarith))
  have hu : ContDiff ℝ ∞ U := smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun x => (x-l)/(c-l)) by fun_prop)
  have hv : ContDiff ℝ ∞ V := smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun x => (h-x)/(h-r)) by fun_prop)
  have bound : ∀ x, 0 ≤ U x * V x ∧ U x * V x ≤ 1 := fun x =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
     (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans (smoothTransition.le_one _)⟩
  refine ⟨fun x => U x * V x, hu.mul hv, bound, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only
    rcases hx with hx|hx
    · have z : U x = 0 := smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) p.le)
      rw [z, zero_mul]
    · have z : V x = 0 := smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) q.le)
      rw [z, mul_zero]
  · intro x hx hy
    dsimp only
    rw [u x hx, v x hy, one_mul]
  · intro x y xy
    dsimp only
    rcases le_total y c with yc|cy
    · rw [v x (xy.trans (yc.trans cr)), v y (yc.trans cr), mul_one, mul_one]
      have m : U x ≤ U y := smoothTransition.monotone
        (div_le_div_of_nonneg_right (sub_le_sub_right xy l) p.le)
      nlinarith [mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr
        (show U x ≤ 1 from smoothTransition.le_one _)), mul_nonneg (sub_nonneg.mpr yc) (sub_nonneg.mpr m)]
    rcases le_total x c with xc|cx
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr xc)
        (sub_nonneg.mpr (bound x).2)).trans
        (mul_nonneg (sub_nonneg.mpr cy) (sub_nonneg.mpr (bound y).2))
    rw [u x cx, u y cy, one_mul, one_mul]
    exact mul_le_mul (sub_le_sub_right xy c)
      (sub_le_sub_left (smoothTransition.monotone
        (div_le_div_of_nonneg_right (sub_le_sub_left xy h) q.le)) 1)
      (sub_nonneg.mpr (smoothTransition.le_one _)) (sub_nonneg.mpr cy)

theorem intervalCompress (l c r h a b ε : ℝ) (lc : l < c) (cr : c ≤ r) (rh : r < h)
    (ha : 0 < a) (ab : a < b) (he : 0 < ε) :
    ∃ g j : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ContDiff ℝ (⊤ : ℕ∞) j ∧
      ∀ t : ℝ, StrictMono (fun x => g (t,x)) ∧ StrictMono (fun x => j (t,x)) ∧
        g (t,c) = c ∧ j (t,c) = c ∧
        (∀ x, j (t,g (t,x)) = x) ∧ (∀ x, g (t,j (t,x)) = x) ∧
        (∀ x, b ≤ |t| ∨ x ≤ l ∨ h ≤ x → g (t,x) = x ∧ j (t,x) = x) ∧
        (∀ x, |t| ≤ a → c ≤ x → x ≤ r → g (t,x) < c + ε) := by
  obtain ⟨B,hB,_,B0,B1,m⟩ := window l c r h lc cr rh
  obtain ⟨A,hA,bd,A0,A1,_⟩ := window (-b) (-a) a b (neg_lt_neg ab) (by linarith) ab
  let M := fun x => c + (x-c)*(1-B x)
  have hM : ContDiff ℝ ∞ M := by unfold M; fun_prop
  have mon : Monotone M := fun _ _ xy => add_le_add_right (m xy) _
  let k := (r-c)/(r-c+ε)
  have den : 0 < r-c+ε := by linarith
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr cr) den.le
  have kl : k < 1 := (div_lt_one den).mpr (by linarith)
  let w := fun t => k * A t
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul hA
  have wp : ∀ t, 0 ≤ w t := fun t => mul_nonneg hk (bd t).1
  have wl : ∀ t, w t < 1 := fun t => (mul_le_of_le_one_right hk (bd t).2).trans_lt kl
  let g := fun p : ℝ × ℝ => (1-w p.1)*p.2 + w p.1*M p.2
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hd : ∀ t x, 0 < deriv (fun y => g (t,y)) x := by
    intro t x
    have d := ((hasDerivAt_id' x).const_mul (1-w t)).add
      (((hM.differentiable (by simp) x).hasDerivAt).const_mul (w t))
    have eq : deriv (fun y => g (t,y)) x = (1-w t)*1 + w t * deriv M x := d.deriv
    rw [eq]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (wl t)) one_pos)
      (mul_nonneg (wp t) mon.deriv_nonneg)
  have sm : ∀ t, StrictMono (fun x => g (t,x)) := fun t => strictMono_of_deriv_pos (hd t)
  have fixed : ∀ t x, b ≤ |t| ∨ x ≤ l ∨ h ≤ x → g (t,x) = x := by
    intro t x hx
    rcases hx with ht|hx
    · have z : A t = 0 := A0 t (by
        rcases le_abs.mp ht with h|h
        · exact Or.inr h
        · exact Or.inl (by linarith))
      simp [g,w,z]
    · simp only [g,M,B0 x hx]
      ring
  have gc : ∀ t, g (t,c) = c := by
    intro t
    simp only [g,M]
    ring
  have sur : ∀ t, Function.Surjective (fun x => g (t,x)) := by
    intro t y
    by_cases hy : y ≤ l ∨ h ≤ y
    · exact ⟨y, fixed t y (.inr hy)⟩
    push Not at hy
    have con : Continuous (fun x => g (t,x)) := hg.continuous.comp
      (continuous_const.prodMk continuous_id)
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (lc.le.trans (cr.trans rh.le))
      con.continuousOn (show y ∈ Set.Icc (g (t,l)) (g (t,h)) by
        rw [fixed t l (.inr (.inl le_rfl)), fixed t h (.inr (.inr le_rfl))]
        exact ⟨hy.1.le, hy.2.le⟩)
    exact ⟨x,hx⟩
  let j := fun p : ℝ × ℝ => (sur p.1 p.2).choose
  have right : ∀ t x, g (t,j (t,x)) = x := fun t x => (sur t x).choose_spec
  have left : ∀ t x, j (t,g (t,x)) = x := fun t x => (sm t).injective (right t _)
  refine ⟨g,j,hg,smoothFiberInverse g j hg hd left right,fun t =>
    ⟨sm t,?_,gc t,?_,left t,right t,?_,?_⟩⟩
  · intro x y xy
    apply (sm t).lt_iff_lt.mp
    change g (t,j (t,x)) < g (t,j (t,y))
    rwa [right,right]
  · exact (sm t).injective ((right t c).trans (gc t).symm)
  · intro x hx
    exact ⟨fixed t x hx, (sm t).injective ((right t x).trans (fixed t x hx).symm)⟩
  · intro x ht cx xr
    apply lt_of_le_of_lt ((sm t).monotone xr)
    have z := A1 t (abs_le.mp ht).1 (abs_le.mp ht).2
    simp only [g,w,k,z,M,B1 r cr le_rfl]
    field_simp
    nlinarith [sq_pos_of_pos he]
end JointTopology.Surgery
