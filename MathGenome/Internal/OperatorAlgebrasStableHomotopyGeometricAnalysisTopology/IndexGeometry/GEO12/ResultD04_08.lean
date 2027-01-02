import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_08
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeIdentities
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeSlice
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_05

noncomputable section
open Set
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Yamabe
open Geometry SliceData Parabolic Parabolic.Systems
set_option maxHeartbeats 800000
variable {M : Manifold} {P : ChartPartition M} {g₀ g : RiemannianMetric M} {u : M → ℝ}

private lemma rescale (g₀ : RiemannianMetric M) (hu : ScalarOn M univ u)
    (hp : ∀ x, 0 < u x) : ∃ g, conformal g₀ g u := by
  let k := (4 / ((M.dim : ℝ) - 2) : ℝ)
  refine ⟨{ g := fun x => (u x ^ k) • g₀.g x
            symm := ?_
            positive := ?_
            smooth := ?_ }, fun x => ⟨hp x, fun _ _ => rfl⟩⟩
  · intro x v w
    exact congrArg (fun z => u x ^ k * z) (g₀.symm x v w)
  · intro x v hv
    exact mul_pos (Real.rpow_pos_of_pos (hp x) k) (g₀.positive x v hv)
  · intro U ho X Y hX hY x hx
    have h : ContDiffAt ℝ ∞ (fun z : ℝ => z ^ k) (u x) :=
      contDiffAt_id.rpow_const_of_ne (hp x).ne'
    exact (h.comp_contMDiffWithinAt (f := u) (x := x)
      (hu.mono (subset_univ U) x hx)).mul (g₀.smooth U ho X Y hX hY x hx)

private lemma rate_eq (hn : 3 ≤ M.dim) (hu : ScalarOn M univ u)
    (hg : conformal g₀ g u) (ha : average P g₀ u = r P g) (x : M) :
    rhs P g₀ u x = -c M.dim * (scalar g x - r P g) * u x := by
  have h := Conformal.curvature M hn g₀ g u hu (fun y => (hg y).1) (fun y => (hg y).2) x
  rw [critical hn, q, add_sub_cancel_right] at h
  change scalar g x * u x ^ p M.dim =
    -a M.dim * laplacian g₀ u x + scalar g₀ x * u x at h
  have hc : c M.dim * a M.dim = (M.dim : ℝ) - 1 := by
    have hd := (dimPos hn).ne'
    unfold c a
    field_simp
  have hp := (hg x).1
  have hnz := (Real.rpow_pos_of_pos hp (p M.dim)).ne'
  unfold rhs
  rw [ha, Real.rpow_sub hp, Real.rpow_sub hp, Real.rpow_one, Real.rpow_two, ← hc]
  field_simp
  linear_combination c M.dim * h

private lemma metric_eq {h : RiemannianMetric M} (hg : conformal g₀ g u)
    (hh : conformal g₀ h u) : g = h := by
  have e : g.g = h.g := by
    funext x
    ext v w
    exact ((hg x).2 v w).trans ((hh x).2 v w).symm
  cases g
  cases h
  cases e
  rfl

private theorem solve (hc : Closed M) (hn : 3 ≤ M.dim) (P : ChartPartition M)
    (g₀ : RiemannianMetric M) :
    (∃ T : ℝ, 0 < T ∧ ∃ g, flow P (Icc 0 T) g₀ g) ∧
    ∀ (I J : Set ℝ) (g h : ℝ → RiemannianMetric M),
      flow P I g₀ g → flow P J g₀ h → EqOn g h (I ∩ J) := by
  obtain ⟨sec,path,dt,_,avg,G,_,_,sys,adm,ev,scales⟩ := realize hc hn P g₀
  have cond : C06_05.SliceCondition G (data g₀) (forcing P g₀) :=
    Or.inr ⟨1/2, (scales _ (by norm_num) (by norm_num)).1⟩
  have rate (v : ℝ → M → ℝ) (t : ℝ) (g : RiemannianMetric M)
      (hs : ScalarOn M univ (v t)) (hg : conformal g₀ g (v t)) (x : M) :
      Systems.evolution G (data g₀) (forcing P g₀) v t x =
        -c M.dim * (scalar g x - r P g) * v t x :=
    (ev v t hs x).trans (rate_eq hn hs hg ((avg _ hs (fun y => (hg y).1)).1 g hg) x)
  constructor
  · obtain ⟨T,hT,v,h0,hv⟩ := C06_05.smooth_short_time G _ _ sys cond 0 (fun _ => 1)
      ((sec _).mpr contMDiffOn_const) ((adm _ _).mpr fun _ => one_pos)
    have hs := (path _ v).mp hv.1
    have hex (t : ℝ) : ∃ g, t ∈ Icc 0 T → conformal g₀ g (v t) := by
      by_cases ht : t ∈ Icc 0 T
      · have hu : ScalarOn M univ (v t) :=
          hs.comp (f := fun x : M => (t,x)) (contMDiffOn_const.prodMk contMDiffOn_id)
            (fun x hx => ⟨ht,hx⟩)
        obtain ⟨g,hg⟩ := rescale g₀ hu ((adm _ _).mp (hv.2 t ht).1)
        exact ⟨g, fun _ => hg⟩
      exact ⟨g₀,fun h => (ht h).elim⟩
    choose g hg using hex
    have hf : factor (Icc 0 T) g₀ g v := ⟨hs,fun x => congrFun h0 x,hg⟩
    refine ⟨T,hT,g,recovery M P _ g₀ g v hc hn (left_mem_Icc.mpr hT.le)
      ordConnected_Icc Icc_subset_Ici_self ⟨T,right_mem_Icc.mpr hT.le,hT⟩ hf (Or.inl ?_)⟩
    intro t ht x
    rw [← rate v t (g t) (slice hf ht) (hg t ht) x]
    exact hasDerivWithinAt_pi.mp (C06_05.sol_deriv hv x t ht) 0
  · intro I J g h hg hh T ht
    have hT : 0 ≤ T := hg.2.2.2.2.1 ht.1
    rcases hT.eq_or_lt with e|hT
    · subst T
      exact hg.2.2.2.2.2.2.2.1.trans hh.2.2.2.2.2.2.2.1.symm
    have convertFlow (L : Set ℝ) (f : ℝ → RiemannianMetric M)
        (hf : flow P L g₀ f) (ht' : T ∈ L) :
        ∃ v : ℝ → M → ℝ, factor L g₀ f v ∧
          C06_05.SmoothSolution G (data g₀) (forcing P g₀) (Icc 0 T) v := by
      obtain ⟨v,hv,hd,_⟩ := reduction M P L g₀ f hf
      have sub := hf.2.2.2.1.out hf.2.2.1 ht'
      refine ⟨v,hv,(path _ v).mpr (hv.1.mono (Set.prod_mono sub (Subset.refl _))),?_⟩
      intro t h
      have htL := sub h
      have cf := hv.2.2 t htL
      refine ⟨(adm _ _).mpr (fun x => (cf x).1),?_⟩
      funext x
      rw [dt, rate v t (f t) (slice hv htL) cf x]
      exact ((hd t htL x).mono sub).derivWithin (uniqueDiffOn_Icc hT t h)
    obtain ⟨v,hv,sv⟩ := convertFlow I g hg ht.1
    obtain ⟨w,hw,sw⟩ := convertFlow J h hh ht.2
    have e : v T = w T := C06_05.smooth_uniqueness G _ _ sys cond (Icc 0 T) 0
      ordConnected_Icc ⟨left_mem_Icc.mpr hT.le, fun _ h => h.1⟩ v w sv sw
      (funext fun x => (hv.2.1 x).trans (hw.2.1 x).symm) (right_mem_Icc.mpr hT.le)
    exact metric_eq (hv.2.2 T ht.1) (e.symm ▸ hw.2.2 T ht.2 : conformal g₀ (h T) (v T))

theorem normalized_flow : Specs.IndexGeometry.GEO12.D04_08.result := by
  refine ⟨fun _ hc hn P g₀ => (solve hc hn P g₀).1, ?_, reduction, conservation, Yamabe.evolution⟩
  intro M P g₀ I J g h hg hh
  exact (solve hg.1 hg.2.1 P g₀).2 I J g h hg hh

end IndexGeometry.GEO12.Yamabe
