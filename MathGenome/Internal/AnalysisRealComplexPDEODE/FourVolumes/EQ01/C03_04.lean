import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C03_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Spatial
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Abel

noncomputable section
open Metric P201 InnerProductSpace
namespace FourVolumes.EQ01.C03_04
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {a : Space n} {r : ℝ}
  {g : C(sphere a r, 𝕜)} {u v : Space n → 𝕜}

theorem Solves.unique (hu : Solves a r g u) (hv : Solves a r g v)
    (hn : 1 ≤ n) (hr : 0 < r) : Set.EqOn u v (closedBall a r) :=
  BallPoisson.harmonic_eqOn_closedBall hn a r hr u v hu.2.1 hv.2.1 hu.1 hv.1
    fun y hy => (hu.2.2 ⟨y,hy⟩).trans (hv.2.2 ⟨y,hy⟩).symm

theorem Solves.bound (hu : Solves a r g u) (hn : 1 ≤ n) (hr : 0 < r)
    (x : Space n) (hx : x ∈ closedBall a r) : ‖u x‖ ≤ ‖g‖ := by
  obtain ⟨l, hl, he⟩ := exists_dual_vector'' ℝ (u x)
  have h := ((MeanValues.harmonic_bridge _ _).mp hu.2.1).comp_CLM l
  have hb : ∀ y ∈ sphere a r, l (u y) - ‖g‖ ≤ 0 := by
    intro y hy
    apply sub_nonpos.mpr
    calc
      _ ≤ ‖l (u y)‖ := le_abs_self _
      _ ≤ ‖l‖ * ‖u y‖ := l.le_opNorm _
      _ ≤ 1 * ‖u y‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
      _ ≤ ‖g‖ := by
        rw [one_mul, show u y = g ⟨y,hy⟩ from hu.2.2 ⟨y,hy⟩]
        exact g.norm_coe_le_norm _
  have hle := BallPoisson.harmonic_nonpos_closedBall hn a r hr
    (fun y => l (u y) - ‖g‖)
    ((MeanValues.harmonic_bridge _ _).mpr (h.sub (harmonicOnNhd_const _)))
    ((l.continuous.comp_continuousOn hu.1).sub continuousOn_const) hb x hx
  simpa [he] using sub_nonpos.mp hle

private theorem linearHarmonic (L : Space n →L[ℝ] 𝕜) (s : Set (Space n)) :
    HarmonicOnNhd L s := by
  intro x _
  refine ⟨L.contDiff.contDiffAt, Filter.Eventually.of_forall fun y => ?_⟩
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hd : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
  simp [iteratedFDeriv_two_apply, hd]

private theorem interval (a : Space 1) (hr : 0 < r) (g : C(sphere a r, 𝕜)) :
    ∃ (L : Space 1 →L[ℝ] 𝕜) (b : 𝕜), Solves a r g (fun x => L x + b) := by
  have hs (y : Space 1) : y ∈ sphere a r ↔ |y 0 - a 0| = r := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  let p : sphere a r := ⟨WithLp.toLp 2 (fun _ => a 0 + r), (hs _).mpr (by
    change |a 0 + r - a 0| = r
    rw [add_sub_cancel_left, abs_of_pos hr])⟩
  let q : sphere a r := ⟨WithLp.toLp 2 (fun _ => a 0 - r), (hs _).mpr (by
    change |a 0 - r - a 0| = r
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hr])⟩
  let m := (2 * r)⁻¹ • (g p - g q)
  let L : Space 1 →L[ℝ] 𝕜 := (EuclideanSpace.proj (0 : Fin 1)).smulRight m
  let b := g q - L q
  refine ⟨L, b, (L.continuous.add continuous_const).continuousOn,
    (MeanValues.harmonic_bridge _ _).mpr
      ((linearHarmonic L _).add (harmonicOnNhd_const b)), ?_⟩
  intro y
  rcases (abs_eq hr.le).mp ((hs y).mp y.property) with h | h
  · have hy : y = p := by
      apply Subtype.ext
      ext i
      fin_cases i
      change y.val 0 = a 0 + r
      linarith
    subst y
    have hd : L p - L q = g p - g q := by
      change (a 0 + r) • m - (a 0 - r) • m = _
      rw [← sub_smul, show a 0 + r - (a 0 - r) = 2 * r by ring]
      exact smul_inv_smul₀ (by positivity : 2 * r ≠ 0) _
    change L p + (g q - L q) = g p
    rw [← sub_add_cancel (g p) (g q), ← hd]
    abel
  · have hy : y = q := by
      apply Subtype.ext
      ext i
      fin_cases i
      change y.val 0 = a 0 - r
      linarith
    subst y
    exact add_sub_cancel _ _

private theorem solution (hn : 1 ≤ n) (hr : 0 < r) (g : C(sphere a r, 𝕜)) :
    ∃ u, Solves a r g u ∧
      (n = 1 → ∃ (L : Space n →L[ℝ] 𝕜) (b : 𝕜), ∀ x, u x = L x + b) ∧
      (2 ≤ n → ∀ x ∈ ball a r, u x = BallPoisson.poissonIntegral a r g x) := by
  by_cases h : n = 1
  · subst n
    obtain ⟨L,b,hb⟩ := interval a hr g
    exact ⟨_, hb, fun _ => ⟨L,b,fun _ => rfl⟩, fun h => by omega⟩
  have hn' : 2 ≤ n := by omega
  obtain ⟨hc,ht⟩ := BallPoisson.continuous_extension hn' a r hr g
  exact ⟨_, ⟨hc, BallPoisson.poissonExtension_harmonic hn' a hr g, ht⟩,
    fun he => (h he).elim, fun _ _ hx => BallPoisson.poissonExtension_interior a r g hx⟩

theorem Solves.add {f : C(sphere a r, 𝕜)} (hu : Solves a r g u) (hv : Solves a r f v) :
    Solves a r (g + f) (u + v) := by
  refine ⟨hu.1.add hv.1, (MeanValues.harmonic_bridge _ _).mpr
    (((MeanValues.harmonic_bridge _ _).mp hu.2.1).add
      ((MeanValues.harmonic_bridge _ _).mp hv.2.1)), ?_⟩
  intro y
  exact congrArg₂ (· + ·) (hu.2.2 y) (hv.2.2 y)

theorem Solves.smul (hu : Solves a r g u) (c : 𝕜) :
    Solves a r (c • g) (c • u) := by
  let l : 𝕜 →L[ℝ] 𝕜 := ContinuousLinearMap.lsmul ℝ 𝕜 c
  refine ⟨l.continuous.comp_continuousOn hu.1, (MeanValues.harmonic_bridge _ _).mpr
    (((MeanValues.harmonic_bridge _ _).mp hu.2.1).comp_CLM l), ?_⟩
  intro y
  exact congrArg l (hu.2.2 y)

theorem dirichlet : Statement := by
  intro n hn 𝕜 inst a r hr
  choose U hU hA hP using solution (a := a) (𝕜 := 𝕜) hn hr
  let T₀ : C(sphere a r, 𝕜) →ₗ[𝕜] C(closedBall a r, 𝕜) :=
    { toFun := fun g => ⟨_, continuousOn_iff_continuous_domRestrict.mp (hU g).1⟩
      map_add' := by
        intro g f
        apply ContinuousMap.ext
        intro x
        exact ((hU (g + f)).unique ((hU g).add (hU f)) hn hr) x.property
      map_smul' := by
        intro c g
        apply ContinuousMap.ext
        intro x
        exact ((hU (c • g)).unique ((hU g).smul c) hn hr) x.property }
  have hb (g) : ‖T₀ g‖ ≤ 1 * ‖g‖ := by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
      (hU g).bound hn hr x x.property
  let T := T₀.mkContinuous 1 hb
  refine ⟨T, le_antisymm (T.opNorm_le_bound zero_le_one hb) ?_, fun g =>
    ⟨U g, hU g, fun _ => rfl, fun _ hv => hv.unique (hU g) hn hr, hA g, hP g⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨y,hy⟩ := (NormedSpace.sphere_nonempty (x := a)).mpr hr.le
  let f : C(sphere a r, 𝕜) := ContinuousMap.const _ 1
  have hf : ‖f‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => (norm_one).le
  let z : closedBall a r := ⟨y, sphere_subset_closedBall hy⟩
  have he : T f z = 1 := (hU f).2.2 ⟨y,hy⟩
  calc
    1 = ‖T f z‖ := by rw [he, norm_one]
    _ ≤ ‖T f‖ := (T f).norm_coe_le_norm z
    _ ≤ ‖T‖ * ‖f‖ := T.le_opNorm f
    _ ≤ ‖T‖ := mul_le_of_le_one_right (norm_nonneg T) hf

end FourVolumes.EQ01.C03_04
