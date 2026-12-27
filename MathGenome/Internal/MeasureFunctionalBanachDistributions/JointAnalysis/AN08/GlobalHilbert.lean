import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.GlobalHilbert
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
open Filter Topology
namespace JointAnalysis.AN08

private theorem transfer {Y X : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup X]
    [CompleteSpace X] (f : Y ≃+ X) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ y, ‖f y‖ ≤ ‖y‖ ∧ ‖y‖ ≤ D * ‖f y‖) : CompleteSpace Y := by
  have hl : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_norm] using (h (x-y)).1
  have ha : AntilipschitzWith ⟨D,hD⟩ f := AntilipschitzWith.of_le_mul_dist fun x y => by
    change dist x y ≤ D * dist (f x) (f y)
    simpa [dist_eq_norm] using (h (x-y)).2
  apply (ha.isUniformInducing hl.uniformContinuous).completeSpace
  rw [f.surjective.range_eq]
  exact isComplete_univ

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem cross {D : ℝ} (b : InnerProductSpace.Core ℝ X)
    (hb : HilbertBounds D b) (x y : X) :
    |b.inner x y| ≤ D * ‖x‖ * (D * ‖y‖) := by
  have hc : ‖b.inner x y‖ ≤ Real.sqrt (b.inner x x) * Real.sqrt (b.inner y y) :=
    @norm_inner_le_norm ℝ X _ (@InnerProductSpace.Core.toSeminormedAddCommGroup ℝ X _ _ _ b.toCore)
      (InnerProductSpace.ofCore b.toCore) x y
  rw [Real.norm_eq_abs] at hc
  exact hc.trans (mul_le_mul (hb x).2 (hb y).2 (Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans (hb x).2))

private theorem glue (D : ℝ)
    (hf : ∀ E : Submodule ℝ X, FiniteDimensional ℝ E →
      ∃ b : InnerProductSpace.Core ℝ E, HilbertBounds D b) :
    ∃ b : InnerProductSpace.Core ℝ X, HilbertBounds D b := by
  classical
  let E (s : Finset X) := Submodule.span ℝ (s : Set X)
  choose B hB using fun s : Finset X => hf (E s)
    (FiniteDimensional.span_of_finite ℝ s.finite_toSet)
  -- Extend by zero outside each span. Only eventual agreement on each vector matters.
  let P (s : Finset X) (x : X) : E s := if h : x ∈ E s then ⟨x,h⟩ else 0
  let F (x y : X) (s : Finset X) := (B s).inner (P s x) (P s y)
  -- A common ultrafilter gives simultaneous coordinate limits in the compact intervals.
  let u := Ultrafilter.of (atTop : Filter (Finset X))
  let l : Filter (Finset X) := u
  have hm (x : X) : ∀ᶠ s in l, (P s x : X) = x := by
    apply Eventually.filter_mono (Ultrafilter.of_le atTop)
    filter_upwards [eventually_ge_atTop ({x} : Finset X)] with s hs
    have hx : x ∈ E s := Submodule.subset_span (hs (Finset.mem_singleton_self x))
    simp [P, hx]
  have lim (x y : X) : ∃ a, Tendsto (F x y) l (𝓝 a) := by
    let M := D * ‖x‖ * (D * ‖y‖)
    have h : ∀ᶠ s in l, F x y s ∈ Set.Icc (-M) M := by
      filter_upwards [hm x, hm y] with s hx hy
      apply abs_le.mp
      have hc := cross (B s) (hB s) (P s x) (P s y)
      change |F x y s| ≤ D * ‖(P s x : X)‖ * (D * ‖(P s y : X)‖) at hc
      rwa [hx, hy] at hc
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds
      (u.map (F x y)) (le_principal_iff.mpr h)
    exact ⟨a, ha⟩
  choose b hb using lim
  have hd (x : X) : ‖x‖ ≤ Real.sqrt (b x x) ∧ Real.sqrt (b x x) ≤ D * ‖x‖ := by
    have h : ∀ᶠ s in l, ‖x‖ ≤ Real.sqrt (F x x s) ∧ Real.sqrt (F x x s) ≤ D * ‖x‖ := by
      filter_upwards [hm x] with s hx
      have hh := hB s (P s x)
      change ‖(P s x : X)‖ ≤ Real.sqrt (F x x s) ∧
        Real.sqrt (F x x s) ≤ D * ‖(P s x : X)‖ at hh
      rwa [hx] at hh
    have ht := (hb x x).sqrt
    exact ⟨ge_of_tendsto ht (h.mono fun _ h => h.1), le_of_tendsto ht (h.mono fun _ h => h.2)⟩
  refine ⟨{ inner := b
            conj_inner_symm := ?_
            re_inner_nonneg := ?_
            add_left := ?_
            smul_left := ?_
            definite := ?_ }, hd⟩
  · intro x y
    change b y x = b x y
    exact tendsto_nhds_unique_of_eventuallyEq (hb y x) (hb x y)
      (Eventually.of_forall fun s => (B s).conj_inner_symm (P s x) (P s y))
  · intro x
    exact ge_of_tendsto (hb x x) (Eventually.of_forall fun s => (B s).re_inner_nonneg (P s x))
  · intro x y z
    apply tendsto_nhds_unique_of_eventuallyEq (hb _ _) ((hb x z).add (hb y z))
    filter_upwards [hm x, hm y, hm (x+y)] with s hx hy hxy
    have he : P s (x+y) = P s x + P s y := Subtype.ext (by
      rw [Submodule.coe_add, hx, hy, hxy])
    simp only [F, he, (B s).add_left]
  · intro x y r
    change b (r • x) y = r * b x y
    apply tendsto_nhds_unique_of_eventuallyEq (hb _ _) ((hb x y).const_mul r)
    filter_upwards [hm x, hm (r • x)] with s hx hr
    have he : P s (r • x) = r • P s x := Subtype.ext (by
      rw [Submodule.coe_smul_of_tower, hx, hr])
    unfold F
    rw [he]
    exact (B s).smul_left _ _ _
  · intro x hx
    change b x x = 0 at hx
    have h := (hd x).1
    rw [hx, Real.sqrt_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- Uniform Hilbert norm bounds on finite-dimensional subspaces extend to a complete
inner product on the original real vector space. -/
theorem globalHilbert (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (D : ℝ) (hD : 1 ≤ D)
    (hf : ∀ E : Submodule ℝ X, FiniteDimensional ℝ E →
      ∃ b : InnerProductSpace.Core ℝ E, HilbertBounds D b) :
    ∃ b : InnerProductSpace.Core ℝ X, HilbertBounds D b ∧
      @CompleteSpace X b.toNormedAddCommGroup.toMetricSpace.toUniformSpace := by
  obtain ⟨b, hb⟩ := glue D hf
  exact ⟨b, hb, @transfer X X b.toNormedAddCommGroup _ _ (AddEquiv.refl X)
    D (zero_le_one.trans hD) hb⟩

end JointAnalysis.AN08
