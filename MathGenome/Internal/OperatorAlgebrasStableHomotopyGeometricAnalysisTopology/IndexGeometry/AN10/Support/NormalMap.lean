import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.NormalMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Normality
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C05
open IndexGeometry.AN10.Star Filter Topology
open scoped ComplexOrder InnerProductSpace
open private amplify closedNorm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositiveLift
open private weak strong from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
open private coeff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Domination
universe u v w
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : StarSubalgebra ℂ (Operator H)} {N : StarSubalgebra ℂ (Operator K)}
    {f : M →L[ℂ] N}

set_option maxHeartbeats 1000000

private lemma imageNet (hp : ∀ x : M, 0 ≤ x.val → 0 ≤ (f x).val)
    {ι : Type w} [Preorder ι] {A : ι → M} (ha : ∀ i, 0 ≤ (A i).val)
    (hm : Monotone fun i => (A i).val) (hb : ∃ C : ℝ, ∀ i, ‖A i‖ ≤ C) :
    (∀ i, 0 ≤ (f (A i)).val) ∧ Monotone (fun i => (f (A i)).val) ∧
      ∃ D : ℝ, ∀ i, ‖f (A i)‖ ≤ D := by
  refine ⟨fun i => hp _ (ha i), ?_, ?_⟩
  · intro i j hij
    have h := hp (A j - A i) (sub_nonneg.mpr (hm hij))
    rw [map_sub] at h
    exact sub_nonneg.mp h
  · obtain ⟨C,hC⟩ := hb
    exact ⟨‖f‖ * C, fun i => (f.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))⟩

private lemma forwardMap (hM : isVonNeumann H M) (hN : isVonNeumann K N)
    (hp : ∀ x : M, 0 ≤ x.val → 0 ≤ (f x).val)
    (hn : isNormal H K M N f.toLinearMap) : Spec.mapPreservesSuprema.{u,v,w} f := by
  intro ι _ _ _ A ha hm hb a hl
  obtain ⟨hx,hy,D,hD⟩ := imageNet hp ha hm hb
  let B := fun i => (A i).val
  let G := fun i => (f (A i)).val
  obtain ⟨L, -, -, lub, lim⟩ := MonotoneNets.vonNeumannSupremum H M hM ι B
    (fun i => (A i).property) ha hm hb
  rw [lub.unique hl] at lim
  obtain ⟨C,hC⟩ := hb
  have hw : Tendsto B atTop (@nhds _ (wot H) a.val) :=
    weak.mpr fun x y => tendsto_const_nhds.inner (strong.mp lim x)
  have hu := (boundedConvergence H ι atTop B a.val C (Eventually.of_forall hC)).1.mp hw
  have hg : Tendsto G atTop (@nhds _ (ultraweak K) (f a).val) := by
    let : TopologicalSpace (Operator H) := ultraweak H
    let : TopologicalSpace (Operator K) := ultraweak K
    let : TopologicalSpace M := .induced Subtype.val (ultraweak H)
    let : TopologicalSpace N := .induced Subtype.val (ultraweak K)
    have ht : Tendsto A atTop (𝓝 a) := by
      rw [nhds_induced, tendsto_comap_iff]
      exact hu
    have h : Tendsto (fun i => f (A i)) atTop (𝓝 (f a)) := (hn.tendsto a).comp ht
    rw [nhds_induced, tendsto_comap_iff] at h
    exact h
  have hgw := (boundedConvergence K ι atTop G (f a).val D (Eventually.of_forall hD)).1.mpr hg
  obtain ⟨T, -, -, ht, hs⟩ := MonotoneNets.vonNeumannSupremum K N hN ι G
    (fun i => (f (A i)).property) hx hy ⟨D,hD⟩
  have he : (f a).val = T := by
    apply ContinuousLinearMap.ext
    intro x
    exact ext_inner_left ℂ fun y => tendsto_nhds_unique (weak.mp hgw x y)
      (tendsto_const_nhds.inner (strong.mp hs x))
  rw [he]
  exact ht

private lemma pullNormal (hM : isVonNeumann H M) (hN : isVonNeumann K N)
    (hp : ∀ x : M, 0 ≤ x.val → 0 ≤ (f x).val)
    (hs : Spec.mapPreservesSuprema.{u,v,u} f)
    (φ : N →L[ℂ] ℂ) (hφ : ∀ y : N, 0 ≤ y.val → 0 ≤ φ y)
    (hn : isNormalFunctional K N φ.toLinearMap) :
    isNormalFunctional H M (φ.comp f).toLinearMap := by
  have hy := ((normality.{v,u} K N hN φ
    (fun y => hφ _ (star_mul_self_nonneg y.val))).2.1.mp hn).2
  have hx : Spec.preservesSuprema.{u,u} (φ.comp f) := by
    intro ι _ _ _ A ha hm hb a hl
    obtain ⟨h₁,h₂,h₃⟩ := imageNet hp ha hm hb
    exact hy ι (fun i => f (A i)) h₁ h₂ h₃ (f a) (hs ι A ha hm hb a hl)
  exact (normality.{u,u} H M hM (φ.comp f)
    (fun x => hφ _ (hp _ (star_mul_self_nonneg x.val)))).2.1.mpr ⟨hx,hx⟩

private lemma diagonalNormal (hM : isVonNeumann H M) (hN : isVonNeumann K N)
    (hp : ∀ x : M, 0 ≤ x.val → 0 ≤ (f x).val)
    (hs : Spec.mapPreservesSuprema.{u,v,u} f) (z : Vectors K) :
    @Continuous M ℂ (.induced Subtype.val (ultraweak H)) inferInstance
      (fun x => ⟪z, amplify N (f x) z⟫_ℂ) := by
  let : IsClosed (N : Set (Operator K)) := closedNorm N hN
  let : CStarAlgebra N := {}
  let φ := coeff (amplify N) z 1
  have hφ (y : N) (hy : 0 ≤ y.val) : 0 ≤ φ y := by
    obtain ⟨b,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (show 0 ≤ y from hy)
    change 0 ≤ ⟪z, amplify N y z⟫_ℂ
    rw [hb, map_mul, map_star]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (star_mul_self_nonneg (amplify N b))).inner_nonneg_right _
  have hn : isNormalFunctional K N φ.toLinearMap := by
    let : TopologicalSpace N := .induced Subtype.val (ultraweak K)
    have hc : Continuous (fun y : N => fun p : Vectors K × Vectors K =>
        ∑' j, ⟪p.2 j, y.val (p.1 j)⟫_ℂ) := by
      let : TopologicalSpace (Operator K) := ultraweak K
      have hv : @Continuous N (Operator K) _ (ultraweak K) Subtype.val := continuous_induced_dom
      exact (continuous_induced_dom (f := fun T : Operator K => fun p : Vectors K × Vectors K =>
        ∑' j, ⟪p.2 j, T (p.1 j)⟫_ℂ) (t := Pi.topologicalSpace)).comp hv
    change Continuous (fun y : N => ⟪z, amplify N y z⟫_ℂ)
    simp_rw [lp.inner_eq_tsum]
    exact (continuous_apply (z,z)).comp hc
  exact pullNormal hM hN hp hs φ hφ hn

private lemma polar {X : Type u} [TopologicalSpace X] (T : X → Operator K)
    (h : ∀ z : K, Continuous fun a => ⟪z, T a z⟫_ℂ) (x y : K) :
    Continuous fun a => ⟪y, T a x⟫_ℂ := by
  have e (a : X) := inner_map_polarization (ContinuousLinearMap.adjoint (T a)).toLinearMap x y
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left] at e
  simp_rw [e]
  exact ((((h _).sub (h _)).add (continuous_const.mul (h _))).sub
    (continuous_const.mul (h _))).div_const _

theorem normalMap : Spec.normalMap.{u,v,w} := by
  intro H _ _ _ K _ _ _ M N hM hN f hp
  constructor
  · exact fun hn => ⟨forwardMap hM hN hp hn, forwardMap hM hN hp hn⟩
  rintro ⟨hs, -⟩
  let : TopologicalSpace M := .induced Subtype.val (ultraweak H)
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro p
  have hc := polar (fun x : M => amplify N (f x)) (diagonalNormal hM hN hp hs) p.1 p.2
  simp_rw [lp.inner_eq_tsum] at hc
  exact hc

end IndexGeometry.AN10.C05
