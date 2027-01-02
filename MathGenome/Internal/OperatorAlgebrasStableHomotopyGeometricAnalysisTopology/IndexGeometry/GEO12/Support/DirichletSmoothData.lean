import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletSmoothData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletDataEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletDataComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletDataInterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletDataBarriers

open MeasureTheory Set
namespace IndexGeometry.GEO12.DirichletKernels
open RicciFlow Geometry Galerkin SmoothData
attribute [local instance] smoothDataSpecMeasurableSpace

/-- Comparison with constants works for arbitrary pivot data, in particular
for the indicator functions used to test the mass of the backward solution. -/
lemma SmoothData.forward_unit_interval {M : Manifold} {g : ℝ → RiemannianMetric M}
    {a b s : ℝ} (hab : a < b) (hg : IsFlow g (Icc a b)) (V : ∀ t, Volume (g t))
    {D : Set M} {q : M} (dom : Domain D q) (A : EnergySpace (V b) D)
    (hA : Dirichlet.Expansion A.J 1) {B} (hB : GoodForm V a b A B)
    (hs : s ∈ Ico a b) {w W} (hw : Trajectory A.J s b w (fun t => B t (w t)) W)
    (hi : ∀ᵐ x ∂((V b).measure.μ.restrict D), W s x ∈ Icc (0 : ℝ) 1) :
    ∀ t ∈ Icc s b, ∀ᵐ x ∂((V b).measure.μ.restrict D), W t x ∈ Icc (0 : ℝ) 1 := by
  intro t ht
  have bound (σ c : ℝ) (hσ : σ = 1 ∨ σ = -1) (hc : 0 ≤ c)
      (h : ∀ᵐ x ∂((V b).measure.μ.restrict D), σ * W s x ≤ c) :
      ∀ᵐ x ∂((V b).measure.μ.restrict D), σ * W t x ≤ c := by
    refine forward_barrier g a b hab hg V D q dom A hA B hB s hs w W hw σ hσ
      (fun _ _ => c) contMDiffOn_const (fun _ _ _ _ => hc) h ?_ t ht
    intro r _ x _
    have eq := Boundary.lap_affine (g r) (f := fun _ => (0 : ℝ)) contMDiffOn_const 0 c x
    simpa only [zero_mul, zero_add, derivWithin_fun_const, Pi.zero_apply] using eq.le
  have lo := bound (-1) 0 (.inr rfl) le_rfl (hi.mono fun x hx => by
    simpa only [neg_one_mul, neg_nonpos] using hx.1)
  have up := bound 1 1 (.inl rfl) zero_le_one (hi.mono fun x hx => by
    simpa only [one_mul] using hx.2)
  filter_upwards [lo, up] with x hl hu
  exact ⟨by simpa only [neg_one_mul, neg_nonpos] using hl, by simpa only [one_mul] using hu⟩

/-- Smooth terminal data for the Dirichlet conjugate heat equation, with
the homogeneous forward adjoint and the pairing in the evolving volume. -/
theorem smooth_data : smoothDataType := by
  intro P M g a b hab hg V D q dom f hf hp hm
  let : BorelSpace M := ⟨rfl⟩
  let F : core D := ⟨f, hf⟩
  obtain ⟨A, hA, B, hB, z, U, tr, final, dual⟩ := weak_data_exists P g a b hab hg V D q dom F
  obtain ⟨v, sv, ev, rv⟩ :=
    backward_interior g a b hab hg V D q dom A hA B hB z U tr F final
  obtain ⟨u, bd, ub, uv, su, eu⟩ :=
    backward_boundary g a b hab hg V D q dom A hA B hB z U tr F final v sv rv
  -- The continuous extension still represents the weighted trace at every t < b.
  have repr (t : ℝ) (ht : t ∈ Ico a b) :
      ⇑(U t) =ᵐ[(V b).measure.μ.restrict D] fun x => KernelDuality.ratio (g t) (g b) x * u t x := by
    filter_upwards [rv t ht, ae_restrict_mem dom.opened.measurableSet] with x hx hd
    rw [uv t ht hd]
    exact hx
  have bounds (t : ℝ) (ht : t ∈ Ico a b) :
      (∀ x ∈ D, 0 ≤ u t x) ∧ Integrable (u t) ((V t).measure.μ.restrict D) ∧
        (∫ x in D, u t x ∂(V t).measure.μ) ≤ 1 := by
    have cu : ContinuousOn (u t) (closure D) :=
      bd.1.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hx => ⟨Ico_subset_Icc_self ht, hx⟩)
    refine bounds_from_forward (V t) (V b) dom (KernelDuality.cont (ratio_smooth (V t) (V b)))
      hf hp hm cu (repr t ht) ?_
    intro y hy
    obtain ⟨w, W, hw, initial, pair⟩ := dual t (Ico_subset_Icc_self ht) y
    refine ⟨W b, forward_unit_interval hab hg V dom A hA hB ht hw
      (by rw [initial]; exact hy) b (right_mem_Icc.mpr ht.2.le), ?_⟩
    rw [A.incl] at pair
    exact pair
  refine ⟨u, bd, ub, su, eu ev, fun t ht => (bounds t ht).1, fun t ht => (bounds t ht).2.1,
    fun t ht => (bounds t ht).2.2, ?_⟩
  intro s hs φ hφ
  let ψ : core D := ⟨φ, hφ⟩
  obtain ⟨w, W, hw, initial, pair⟩ := dual s (Ico_subset_Icc_self hs) (A.J (A.lift ψ))
  obtain ⟨k, sk, ek, rk⟩ :=
    forward_interior g a b hab hg V D q dom A hA B hB s hs w W hw ψ initial
  obtain ⟨h, bh, hi, hk, sh, eh⟩ :=
    forward_boundary g a b hab hg V D q dom A hA B hB s hs w W hw ψ initial k sk rk
  have hb : b ∈ Ioc s b := ⟨hs.2, le_rfl⟩
  have rh : ⇑(W b) =ᵐ[(V b).measure.μ.restrict D] h b := by
    filter_upwards [rk b hb, ae_restrict_mem dom.opened.measurableSet] with x hx hd
    exact hx.trans (hk b hb hd).symm
  exact ⟨h, ⟨bh, hi, sh, eh ek⟩, transfer_pairing hg hs V dom.opened.measurableSet
    (A.incl_ae ψ) (repr s hs) rh (A.incl_ae F) pair⟩

end IndexGeometry.GEO12.DirichletKernels
