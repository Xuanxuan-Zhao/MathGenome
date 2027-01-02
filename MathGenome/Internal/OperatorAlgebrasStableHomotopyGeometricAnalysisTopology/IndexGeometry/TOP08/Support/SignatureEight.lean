import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SignatureEight
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatCoordinateConnection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_09
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SmoothMetrics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section
namespace IndexGeometry.TOP08.SignatureEight
open GEO12 GEO12.Geometry GEO12.Forms GEO12.DeRhamCompare GEO12.SignatureTrace
open GEO12.Characteristic TOP05 TOP05.ProductSpec JointTopology.ProjectiveFormula
open scoped Manifold ContDiff
open Equiv Finset
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {M : Manifold} {r : ℕ}

/- Alternating two already alternating blocks repeats each summand by the
product of their factorials. This cancels the normalization in Wedge. -/
private def alt {n : ℕ} {V : Type} (f : (Fin n → V) → ℂ) (a : Fin n → V) :=
  ∑ σ : Perm (Fin n), ((σ.sign : ℤ) : ℂ) * f (a ∘ σ)

private theorem doubleAlt {V : Type} (f : (Fin 4 → V) → ℂ) (a : Fin (4+4) → V) :
    ((Nat.factorial 4 : ℂ) * (Nat.factorial 4 : ℂ))⁻¹ *
      (∑ σ : Perm (Fin (4+4)), ((σ.sign : ℤ) : ℂ) *
        alt f (fun i => a (σ (Fin.castAdd 4 i))) * alt f (fun i => a (σ (Fin.natAdd 4 i)))) =
    alt (fun b => f (fun i => b (Fin.castAdd 4 i)) * f (fun i => b (Fin.natAdd 4 i))) a := by
  let b := fun τ ρ : Perm (Fin 4) => finSumFinEquiv.permCongr (τ.sumCongr ρ)
  let g := fun σ : Perm (Fin (4+4)) => ((σ.sign : ℤ) : ℂ) *
    (f (fun i => a (σ (Fin.castAdd 4 i))) * f (fun i => a (σ (Fin.natAdd 4 i))))
  trans ((Nat.factorial 4 : ℂ) * (Nat.factorial 4 : ℂ))⁻¹ *
      ∑ σ : Perm (Fin (4+4)), ∑ τ, ∑ ρ, g (σ * b τ ρ)
  · congr 1
    refine sum_congr rfl fun σ _ => ?_
    unfold alt
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun ρ _ => ?_
    have hs : (b τ ρ).sign = τ.sign * ρ.sign := by
      unfold b; rw [Perm.sign_permCongr, Perm.sign_sumCongr]
    unfold g
    rw [Perm.sign_mul, hs]
    have l (i : Fin 4) : b τ ρ (Fin.castAdd 4 i) = Fin.castAdd 4 (τ i) := by
      unfold b; rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]; rfl
    have h (i : Fin 4) : b τ ρ (Fin.natAdd 4 i) = Fin.natAdd 4 (ρ i) := by
      unfold b; rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]; rfl
    simp only [Perm.mul_apply, l, h, Function.comp_def, Units.val_mul, Int.cast_mul]
    ring
  · rw [Finset.sum_comm]
    have e (τ : Perm (Fin 4)) :
        (∑ σ, ∑ ρ, g (σ * b τ ρ)) = ∑ _ : Perm (Fin 4), ∑ σ, g σ := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun ρ _ => Equiv.sum_comp (Equiv.mulRight (b τ ρ)) g
    simp_rw [e]
    simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc (Nat.factorial 4 : ℂ), inv_mul_cancel_left₀ (by norm_num [Nat.factorial])]
    rfl

private abbrev T (r k : ℕ) := MultilinearMap ℝ (fun _ : Fin k => Mat r) ℂ

private def squareTensor (t : T r 2) : T r 4 :=
  (TensorProduct.lift (LinearMap.mul ℝ ℂ)).compMultilinearMap
    ((t.domCoprod t).domDomCongr finSumFinEquiv)

private lemma square_apply (t : T r 2) (a : Fin 4 → Mat r) :
    squareTensor t a = t (fun i => a (Fin.castAdd 2 i)) * t (fun i => a (Fin.natAdd 2 i)) := by
  simp only [squareTensor, LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, TensorProduct.lift.tmul]
  rfl

/- A permutation of pairs acts twice with the same sign. Thus symmetrizing
the four matrix arguments does not change the alternating eight-form. -/
private def pairPerm (τ : Perm (Fin 4)) : Perm (Fin 8) :=
  finProdFinEquiv.permCongr (Equiv.prodCongrLeft (fun _ : Fin 2 => τ))

private lemma pairSign (τ : Perm (Fin 4)) : (pairPerm τ).sign = 1 := by
  rw [pairPerm, Perm.sign_permCongr, Perm.sign_prodCongrLeft]
  rw [Fin.prod_univ_two, Int.units_mul_self]

private def pairAt {n : ℕ} (i : Fin n) (j : Fin 2) : Fin (2*n) :=
  ⟨2*i.val + j.val, by omega⟩

private lemma pair_action (τ : Perm (Fin 4)) (i : Fin 4) (j : Fin 2) :
    pairPerm τ (pairAt i j) = pairAt (τ i) j := by
  have e (u : Fin 4) : pairAt u j = finProdFinEquiv (u,j) := by
    apply Fin.ext
    exact Nat.add_comm _ _
  rw [e, e, pairPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private def inputs {V : Type} {k : ℕ} (B : V → V → Mat r) (a : Fin (2*k) → V) :=
  fun i : Fin k => B (a (pairAt i 0)) (a (pairAt i 1))

private def tensorAlt {V : Type} {k : ℕ} (B : V → V → Mat r) (t : T r k) :=
  alt (fun a => t (inputs B a) / 2^k)

private theorem tensorSquare {V : Type} (B : V → V → Mat r) (t : T r 2) (a : Fin 8 → V) :
    ((Nat.factorial 4 : ℂ) * (Nat.factorial 4 : ℂ))⁻¹ *
      (∑ σ : Perm (Fin 8), ((σ.sign : ℤ) : ℂ) *
        tensorAlt B t (fun i => a (σ (Fin.castAdd 4 i))) *
        tensorAlt B t (fun i => a (σ (Fin.natAdd 4 i)))) =
      tensorAlt B (squareTensor t) a := by
  unfold tensorAlt
  rw [doubleAlt]
  unfold alt
  refine sum_congr rfl fun σ _ => ?_
  simp only [square_apply]
  have l (i : Fin 2) (j : Fin 2) : Fin.castAdd 4 (pairAt i j) = pairAt (Fin.castAdd 2 i) j := rfl
  have h (i : Fin 2) (j : Fin 2) : Fin.natAdd 4 (pairAt i j) = pairAt (Fin.natAdd 2 i) j := by
    apply Fin.ext
    simp only [Fin.val_natAdd, pairAt]
    omega
  unfold inputs
  simp +instances only [Function.comp_apply, l, h]
  ring

private lemma permTensor {V : Type} (B : V → V → Mat r) (t : T r 4) (a : Fin 8 → V)
    (τ : Perm (Fin 4)) :
    alt (fun b => t (inputs B b ∘ τ) / 2^4) a = tensorAlt B t a := by
  unfold tensorAlt alt
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight (pairPerm τ))]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulRight, Perm.sign_mul]
  rw [pairSign, mul_one]
  congr 3
  funext i
  simp only [Function.comp_apply, inputs, Perm.mul_apply]
  rw [pair_action, pair_action]

private lemma averageTensor {V : Type} (B : V → V → Mat r) (t : T r 4) (a : Fin 8 → V)
    (P : Mat r → ℂ)
    (hp : ∀ v, polarize 4 P v =
      (((4 : ℕ).factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin 4), t (v ∘ τ))) :
    alt (fun b => polarize 4 P (inputs B b) / 2^4) a = tensorAlt B t a := by
  trans ((Nat.factorial 4 : ℂ)⁻¹ * ∑ τ : Perm (Fin 4),
    alt (fun b => t (inputs B b ∘ τ) / 2^4) a)
  · unfold alt
    rw [Finset.sum_comm (f := fun τ : Perm (Fin 4) => fun σ : Perm (Fin 8) =>
      ((σ.sign : ℤ) : ℂ) * (t (inputs B (a ∘ σ) ∘ τ) / 2^4)), Finset.mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [hp, Finset.mul_sum, Finset.sum_div]
    exact sum_congr rfl fun τ _ => by ring
  · simp_rw [permTensor]
    simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (by norm_num [Nat.factorial])]

/- Use the tangent trivializations on the extended chart domains. -/
private def chartComponents (a : M) (X : TangentField M) (x : M) :=
  (chartBasis a x).equivFun (X x)

private lemma chartComponents_eq (a : M) (X : TangentField M) (x : M)
    (hx : x ∈ (extChartAt M.model a).source) :
    chartComponents a X x =
      (trivializationAt (Geometry.Model M) (Tangent M) a ⟨x, X x⟩).2 := by
  let e := trivializationAt (Geometry.Model M) (Tangent M) a
  have ht : x ∈ e.baseSet := by
    rw [extChartAt_source] at hx
    exact hx
  unfold chartComponents chartBasis
  rw [dite_eq_left ht]
  funext i
  rw [Module.Basis.equivFun_apply, Module.Basis.map_repr]
  simp only [LinearEquiv.trans_apply, Pi.basisFun_repr]
  rfl

private lemma coordSmooth {X : TangentField M} {U : Set M} (ho : IsOpen U)
    (h : VectorFieldOn M U X) (a : M) (i : Fin M.dim) :
    ScalarOn M (U ∩ (extChartAt M.model a).source) (fun x => chartComponents a X x i) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  refine contMDiffAt_pi_module_iff.mp (show ContMDiffAt M.model 𝓘(ℝ, Geometry.Model M) ∞ (chartComponents a X) x from ?_) i
  have he : x ∈ (trivializationAt (Geometry.Model M) (Tangent M) a).baseSet := by
    have hh := hx.2
    rw [extChartAt_source] at hh
    exact hh
  apply ((Bundle.Trivialization.contMDiffAt_section_iff (s := X) _ he).mp
    (h.contMDiffAt (ho.mem_nhds hx.1))).congr_of_eventuallyEq
  exact Filter.eventuallyEq_of_mem ((isOpen_extChartAt_source a).mem_nhds hx.2)
    (chartComponents_eq a X)

theorem transitions (M : Manifold) : Transitions M := by
  intro a b v i
  rw [Set.inter_comm]
  apply coordSmooth (X := fun x => (chartBasis b x).equivFun.symm v) (isOpen_extChartAt_source b)
  let e := trivializationAt (Geometry.Model M) (Tangent M) b
  have hb (y : M) (hy : y ∈ (extChartAt M.model b).source) : y ∈ e.baseSet := by
    rw [extChartAt_source] at hy
    exact hy
  unfold VectorFieldOn
  refine (e.contMDiffOn_symm.comp (f := fun y : M => (y, v))
    (contMDiffOn_id.prodMk contMDiffOn_const) ?_).congr ?_
  · intro y hy
    rw [Bundle.Trivialization.target_eq]
    exact ⟨hb y hy, Set.mem_univ _⟩
  · intro y hy
    dsimp only [Function.comp_apply]
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) y (hb y hy)]
    have h := chartComponents_eq b (fun x => (chartBasis b x).equivFun.symm v) y hy
    unfold chartComponents at h
    rw [LinearEquiv.apply_symm_apply] at h
    have e1 : (chartBasis b y).equivFun.symm v = (e.continuousLinearEquivAt ℝ y (hb y hy)).symm v := by
      apply (e.continuousLinearEquivAt ℝ y (hb y hy)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact h.symm
    rw [e1]

private lemma sectionIff {h : Transitions M} {U : Set M} (ho : IsOpen U)
    (X : TangentField M) :
    (tangent M h).SectionOn U X ↔ VectorFieldOn M U X := by
  refine ⟨fun hs x hx => ?_, fun hs => coordSmooth ho hs⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply (Bundle.contMDiffAt_section (s := X) x).mpr
  have op := ho.inter (isOpen_extChartAt_source (I := M.model) x)
  have hh : ContMDiffAt M.model 𝓘(ℝ, Geometry.Model M) ∞ (chartComponents x X) x :=
    contMDiffAt_pi_module_iff.mpr fun i =>
      (hs x i).contMDiffAt (op.mem_nhds ⟨hx, mem_extChartAt_source x⟩)
  apply hh.congr_of_eventuallyEq
  exact (Filter.eventuallyEq_of_mem ((isOpen_extChartAt_source x).mem_nhds
    (mem_extChartAt_source x)) (chartComponents_eq x X)).symm

open GEO12.Atlas GEO12.Support.AtlasComparison GEO12.Transport
open SmoothManifolds (scalarContDiffAt_iff)
private theorem metricExists (M : Manifold) : Nonempty (RiemannianMetric M) := by
  obtain ⟨G⟩ := P202.Geometry.SmoothMetrics.exists_metric M.presentation
  refine ⟨{ g := fun x => (G.form x).compl₁₂ (tangentEquiv M x).toLinearMap
                              (tangentEquiv M x).toLinearMap
            symm := fun x _ _ => G.symmetric x _ _
            positive := fun x _ h => G.positive x _ ((map_ne_zero_iff _
              (tangentEquiv M x).injective).mpr h)
            smooth := ?_ }⟩
  intro U ho X Y hx hy
  apply (scalars M U ho _).mpr
  intro x h
  apply (scalarContDiffAt_iff _ _ _ _).mpr
  exact P202.Geometry.SmoothMetrics.metric_pairing_smoothAt M.presentation (TB M) G
    id (field X) (field Y) x ((maps M M id).mp contMDiff_id x)
    ((smooth_genome ho X).mp hx x h) ((smooth_genome ho Y).mp hy x h)

private def tangentMetric (h : Transitions M) (g : RiemannianMetric M) :
    (tangent M h).Metric where
  h x v w := g.g x v w
  add x u v w := by rw [map_add, LinearMap.add_apply]
  linear x c v w := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  hermitian x v w := g.symm x w v
  positive x v hv := g.positive x v hv
  smooth U ho s t hs ht :=
    g.smooth _ ho _ _ ((sectionIff ho _).mp hs) ((sectionIff ho _).mp ht)

open GEO12.Transport.Native GEO12.TensorCalculus
open scoped Topology
/- The connection is constrained on locally smooth fields. We extend its
value by zero at points where the field is not differentiable. -/
private def lc (g : RiemannianMetric M) (Y : TangentField M) (x : M) :
    Tangent M x →ₗ[ℝ] Tangent M x := by
  classical
  exact if hy : DiffField x Y then leviLinear g hy else 0

private lemma lc_apply (g : RiemannianMetric M) {Y : TangentField M} {x : M}
    (hy : DiffField x Y) (v : Tangent M x) :
    lc g Y x v = leviCivita g Y x v := by
  unfold lc
  rw [dite_eq_left hy]
  rfl

private def tangentConnection (h : Transitions M) (g : RiemannianMetric M) :
    (tangent M h).Connection where
  D := lc g
  smooth U ho s X hs hx := by
    have hy := (sectionIff ho _).mp hs
    apply (sectionIff ho _).mpr
    apply (nabla_smooth g ho hx hy).congr
    intro y hY
    exact congrArg (fun v : Tangent M y => (⟨y, v⟩ : TangentBundle M.model M))
      (lc_apply g (diff_of_smooth ho hY hy) (X y))
  locality U ho s t hs ht he x hx := by
    have hy := (sectionIff ho _).mp hs
    have hz := (sectionIff ho _).mp ht
    apply LinearMap.ext
    intro v
    have eq := nabla_congr g (Geometry.extend x v) (Filter.eventuallyEq_of_mem (ho.mem_nhds hx) he)
    rw [lc_apply g (diff_of_smooth ho hx hy), lc_apply g (diff_of_smooth ho hx hz)]
    simpa only [nabla, extend_self] using eq
  add U ho s t hs ht x hx := by
    have hy := diff_of_smooth ho hx ((sectionIff ho _).mp hs)
    have hz := diff_of_smooth ho hx ((sectionIff ho _).mp ht)
    apply LinearMap.ext
    intro v
    have eq := nabla_add_right g (diff_extend v) hy hz
    change TangentField M at s t
    change lc g (s + t) x v = lc g s x v + lc g t x v
    rw [lc_apply g (mdifferentiableAt_add_section hy hz), lc_apply g hy, lc_apply g hz]
    simpa only [nabla, extend_self, Pi.add_apply] using eq
  leibniz U ho f s hf hs x hx v := by
    have hy := diff_of_smooth ho hx ((sectionIff ho _).mp hs)
    have hd := diff_scalar_on ho hx hf
    have eq := nabla_leibniz g hd (diff_extend v) hy
    change TangentField M at s
    change lc g (f • s) x v = Geometry.d f x v • s x + f x • lc g s x v
    rw [lc_apply g (hd.smul_section hy), lc_apply g hy]
    simpa only [nabla, act, extend_self] using eq

private theorem tangentCompatible (h : Transitions M) (g : RiemannianMetric M) :
    Integration.Compatible (tangentConnection h g) (tangentMetric h g) := by
  intro s t L x v
  have hs := (sectionIff isOpen_univ _).mp s.property
  have ht := (sectionIff isOpen_univ _).mp t.property
  let f := fun y : M => g.g y (s.val y) (t.val y)
  have hf : ScalarOn M Set.univ f := g.smooth _ isOpen_univ _ _ hs ht
  have hd := diff_scalar_on isOpen_univ (Set.mem_univ x) hf
  have hl : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ L (f x) := L.contMDiff _
  have eq : Geometry.d (L ∘ f) x v = L (Geometry.d f x v) := by
    unfold Geometry.d
    rw [mfderiv_comp x (hl.mdifferentiableAt (by simp)) hd,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  have he := compatible M g _ (isOpen_extChartAt_source x) _ _ _ (extend_smooth x v)
    (hs.mono (Set.subset_univ _)) (ht.mono (Set.subset_univ _)) x (mem_extChartAt_source x)
  simp only [nabla, extend_self] at he
  change Geometry.d (L ∘ f) x v =
    L (g.g x (lc g s.val x v) (t.val x)) + L (g.g x (s.val x) (lc g t.val x v))
  rw [eq, lc_apply g (diff_of_smooth isOpen_univ (Set.mem_univ x) hs),
    lc_apply g (diff_of_smooth isOpen_univ (Set.mem_univ x) ht), ← map_add]
  exact congrArg L he

/- The coordinate frame and the constant coordinate extension agree locally,
which suffices for both derivatives in the curvature. -/
private lemma lc_frame (g : RiemannianMetric M) (x : M) (j : Fin M.dim)
    (y : M) (hy : y ∈ chartDomain x) (v : Tangent M y) :
    lc g (fun z => chartBasis x z j) y v = leviCivita g (coordField x j) y v := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  rw [lc_apply g (diff_of_smooth ho hy (SymbolRules.chartFrame x j))]
  have h : (fun z => chartBasis x z j) =ᶠ[𝓝 y] coordField x j :=
    Filter.eventuallyEq_of_mem (ho.mem_nhds hy)
      (fun z hz => (HeatCoordinateConnection.coord_eq x j z hz).symm)
  simpa only [nabla, extend_self] using nabla_congr g (Geometry.extend y v) h

private lemma twiceFrame (g : RiemannianMetric M) (x : M) (j : Fin M.dim)
    (X : TangentField M) (v : Tangent M x) :
    lc g (fun y => lc g (fun z => chartBasis x z j) y (Geometry.extend x v y)) x (X x) =
      nabla g X (nabla g (Geometry.extend x v) (coordField x j)) x := by
  let Y := fun y => lc g (fun z => chartBasis x z j) y (Geometry.extend x v y)
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have h : Y =ᶠ[𝓝 x] nabla g (Geometry.extend x v) (coordField x j) :=
    Filter.eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy => lc_frame g x j y hy _
  have hs : DiffField x Y := by
    apply diff_of_smooth ho hx
    apply (nabla_smooth g ho (extend_smooth x v) (extend_smooth x (basis x j))).congr
    intro y hy
    exact congrArg (fun w : Tangent M y => (⟨y,w⟩ : TangentBundle M.model M))
      (lc_frame g x j y hy (Geometry.extend x v y))
  exact (lc_apply g hs (X x)).trans (nabla_congr g X h)

private lemma curvatureFrame (h : Transitions M) (g : RiemannianMetric M)
    (x : M) (u v : Tangent M x) (j : Fin M.dim) :
    bundleCurvature (tangentConnection h g) (Geometry.extend x u) (Geometry.extend x v)
      (fun y => (chartBasis x y).equivFun.symm (Pi.single j 1)) x =
      curvature g (Geometry.extend x u) (Geometry.extend x v) (coordField x j) x := by
  have hs : (fun y => (chartBasis x y).equivFun.symm (Pi.single j 1)) =
      fun y => chartBasis x y j := by
    funext y
    apply (chartBasis x y).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    simp [Pi.single_apply, eq_comm]
  rw [hs]
  exact congrArg₂ (fun a b : Tangent M x => a - b)
    (congrArg₂ (fun a b : Tangent M x => a - b)
      (twiceFrame g x j (Geometry.extend x u) v) (twiceFrame g x j (Geometry.extend x v) u))
    (lc_frame g x j x (mem_extChartAt_source x)
      (bracket (Geometry.extend x u) (Geometry.extend x v) x))

private lemma matrixEq (h : Transitions M) (g : RiemannianMetric M) :
    bundleMatrix (tangentConnection h g) = tangentMatrix g := by
  funext x u v
  ext i j : 1
  have hb : chartBasis x x = basis x := DFunLike.ext _ _ (HeatCoordinateConnection.center x)
  let w : Tangent M x := bundleCurvature (tangentConnection h g)
    (Geometry.extend x u) (Geometry.extend x v)
    (fun y => (chartBasis x y).equivFun.symm (Pi.single j 1)) x
  change (RCLike.re ((chartBasis x x).equivFun w i) : ℂ) +
      Complex.I * (RCLike.im ((chartBasis x x).equivFun w i) : ℂ) = _
  have he : w = _ := curvatureFrame h g x u v j
  rw [hb, he]
  simp [tangentMatrix, Module.Basis.equivFun_apply]

/- Change coefficients directly on integral singular cochains. -/
private def liftZ {q : ℕ} (a : Co (TopCat.of M) q ℤ) : SC M ℂ q :=
  ((Int.castRingHom ℂ).toAddMonoidHom.toIntLinearMap).comp a

private lemma liftZ_apply {q : ℕ} (a : Co (TopCat.of M) q ℤ) (c : IC M q) :
    liftZ a c = (a c : ℂ) := rfl

private lemma liftCup (a : Co (TopCat.of M) 4 ℤ) (c : IC M 8) :
    cup (LinearMap.mul ℤ ℂ) rfl (liftZ a) (liftZ a) c =
      (cup (LinearMap.mul ℤ ℤ) rfl a a c : ℂ) := by
  suffices ∀ t : TensorProduct ℤ (IC M 4) (IC M 4),
      TensorProduct.lift (LinearMap.mul ℤ ℂ) (TensorProduct.map (liftZ a) (liftZ a) t) =
        (TensorProduct.lift (LinearMap.mul ℤ ℤ) (TensorProduct.map a a t) : ℂ) from
    this (P202Specs.CupProduct.chainDiagonal ℤ (TopCat.of M) 8 c ⟨(4,4),rfl⟩)
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul]
    exact (Int.cast_mul (a x) (a y)).symm
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, Int.cast_add, hx, hy]

private lemma readDegree {q n : ℕ} (e : q = n) (a : ScalarForm M ℂ q)
    (z : IC M n) (F : Family ℂ) (hc : Closed M) :
    F M hc n (e ▸ a) z = F M hc q a (e.symm ▸ z) := by
  subst n
  rfl

private lemma castCycle {q n : ℕ} (e : n = q) (z : IC M n) (hz : Cycle n z) :
    Cycle q (M := M) (e ▸ z) := by
  subst q
  exact hz

private lemma linearEval (F : Family ℂ) (hf : Comparison F) (hc : Closed M)
    (z : IC M 8) (hz : Cycle 8 z) (a b : ScalarForm M ℂ 8)
    (ha : DeRham a 0) (hb : DeRham b 0) (k : ℂ) :
    F M hc 8 (k • a + b) z = k * F M hc 8 a z + F M hc 8 b z := by
  obtain ⟨t, ht⟩ := (hf.linear M hc 8 a b k ha hb).2
  have he := DFunLike.congr_fun ht z
  change t (P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of M) 7 z) = F M hc 8 (k • a + b) z - (k * F M hc 8 a z + F M hc 8 b z) at he
  rw [show P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of M) 7 z = 0 from hz,
    map_zero] at he
  exact sub_eq_zero.mp he.symm

open GEO12.ChernTransgression

private lemma polarTensor {k : ℕ} (t : T r k) (P : Mat r → ℂ)
    (ht : ∀ A, t (fun _ => A) = P A) (a : Fin k → Mat r) :
    polarize k P a = symmetricAverage t a := by
  simp only [symmetricAverage_apply, ht, polarize]

private def coeffs (G : Curv M r) (x : M) (i j : Fin M.dim) :=
  G x (basis x i) (basis x j)

private lemma readEval {k : ℕ} (G : Curv M r) (P : Mat r → ℂ) (hk : 2*k ≤ M.dim)
    (x : M) (a : Fin (2*k) → Fin M.dim) :
    evaluate G k (fun _ => P) x (fun i => basis x (a i)) =
      alt (fun b => polarize k P (inputs (coeffs G x) b) / 2^k) a := by
  rw [ChernForms.evaluate_basis G _ x a hk]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

/- Multiplicativity for the square of a quadratic invariant polynomial,
checked on basis tuples before extending by multilinearity. -/
private lemma evalSquare (G : Curv M r) (hd : M.dim = 8) (P : Mat r → ℂ)
    (hp : Diagonal 2 P) (w : ScalarForm M ℂ 8)
    (hw : Wedge (evaluate G 2 (fun _ => P)) (evaluate G 2 (fun _ => P)) w) :
    w = evaluate G 4 (fun _ A => (P A)^2) := by
  obtain ⟨s,hs⟩ := hp
  let t := symmetricAverage s
  have ht (A) : t (fun _ => A) = P A := by
    simp only [t, symmetricAverage, smul_apply, _root_.sum_apply,
      MultilinearMap.domDomCongr_apply, hs, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (by norm_num [Nat.factorial])]
  have hq (A) : squareTensor t (fun _ => A) = (P A)^2 := by
    rw [square_apply, ht, sq]
  funext x
  apply (basis x).ext_alternating
  intro a _
  have h2 (b : Fin 4 → Fin M.dim) :
      evaluate G 2 (fun _ => P) x (fun i => basis x (b i)) =
        tensorAlt (coeffs G x) t b := by
    rw [readEval G P (by omega)]
    simp only [polarTensor s P hs, tensorAlt, t]
  rw [hw, readEval G (fun A => (P A)^2) (by omega)]
  refine Eq.trans ?_ ((tensorSquare (coeffs G x) t a).trans
    (averageTensor _ _ _ _ ?_).symm)
  · congr 1
    refine sum_congr rfl fun σ _ => ?_
    rw [← h2, ← h2]
  · intro v
    rw [polarTensor _ _ hq]
    simp only [symmetricAverage, smul_apply, _root_.sum_apply,
      MultilinearMap.domDomCongr_apply, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Function.comp_def]

private lemma normalizedEight (G : Curv M r) (hd : M.dim = 8) (P Q : Mat r → ℂ)
    (hp : Diagonal 2 P) (w : ScalarForm M ℂ 8)
    (hw : Wedge (evaluate G 2 (fun _ => P)) (evaluate G 2 (fun _ => P)) w) :
    (45 : ℂ) • evaluate G 4 (fun _ A => (7 * Q A - (P A)^2)/45) + w =
      (6 : ℂ) • evaluate G 4 (fun _ => Q) + evaluate G 4 (fun _ => Q) := by
  rw [evalSquare G hd P hp w hw]
  funext x
  apply (basis x).ext_alternating
  intro a _
  have hk : 2*4 ≤ M.dim := by omega
  simp only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply,
    smul_eq_mul, readEval G _ hk, alt, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have h (b : Fin 4 → Mat r) :
      polarize 4 (fun A => (7 * Q A - (P A)^2)/45) b =
        (7 * polarize 4 Q b - polarize 4 (fun A => (P A)^2) b)/45 := by
    unfold polarize
    simp only [mul_div_assoc', ← sub_div, div_div]
    field_simp
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h]
  ring

open private rep_iff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernForms
open GEO12.ChernForms

private lemma compareEval {F : Family ℂ} {hc : Closed M} {α : ScalarForm M ℂ 8}
    {x : Cl M ℂ 8} (ha : Realizes F hc α x) (z : IC M 8) (hz : Cycle 8 z)
    (a : SC M ℂ 8) (h : Rep x (fun s => a (Finsupp.single s 1))) :
    F M hc 8 α z = a z := by
  obtain ⟨u,hu,eu⟩ := (rep_iff x _).mp ha.2
  obtain ⟨v,hv,ev⟩ := (rep_iff x a).mp h
  have he := (classOf_eq u v).mp (hu.trans hv.symm)
  rw [eu,ev] at he
  exact sub_eq_zero.mp (coboundary_eval he hz)

/- Use the same comparison for the wedge representative and the cup of
the specified integral representatives after extension of scalars. -/
private lemma readSquare {F : Family ℂ} (hf : Comparison F) {hc : Closed M}
    {α : ScalarForm M ℂ 4} {x : Cl M ℂ 4} (ha : Realizes F hc α x)
    (z : IC M 8) (hz : Cycle 8 z) (a : SC M ℂ 4)
    (h : Rep x (fun s => a (Finsupp.single s 1))) :
    ∃ w, Wedge α α w ∧ DeRham w 0 ∧
      F M hc 8 w z = cup (LinearMap.mul ℤ ℂ) rfl a a z := by
  obtain ⟨μ⟩ := P202.CupProduct.cohomologyRing.{0,0} ℂ
  let R := μ.ring (TopCat.of M)
  obtain ⟨u,hu,eu⟩ := (rep_iff x a).mp h
  obtain ⟨v,hv,ev⟩ := product_representative R u u
  obtain ⟨w,hw,hr⟩ := (evaluate_numbers F hf M hc).1 4 4 α α x x ha ha R
  refine ⟨w,hw,hr.1, compareEval hr z hz _ ((rep_iff _ _).mpr ⟨v,?_,?_⟩)⟩
  · rwa [hu] at hv
  · rwa [eu] at ev

private lemma eightForms (hc : Closed M) (hd : M.dim = 8) (g : RiemannianMetric M)
    (o : Orientation M) (w : ScalarForm M ℂ 8)
    (hw : Wedge (tangentPontryagin g 1) (tangentPontryagin g 1) w) :
    (45 : ℂ) • lForm g 4 + w =
      (6 : ℂ) • tangentPontryagin g 2 + tangentPontryagin g 2 := by
  rw [← D01_09.degreeEightForm hc hd g o]
  refine normalizedEight (tangentMatrix g) hd
    (fun A => (-1 : ℂ)^1 * chernPoly 2 A) (fun A => (-1 : ℂ)^2 * chernPoly 4 A) ?_ w hw
  obtain ⟨t,ht⟩ := detDiagonal (r := M.dim) (k := 2)
  exact ⟨-t, fun A => by simp [ht]⟩

private lemma readNumbers (hc : Closed M) (hd : M.dim = 8) (g : RiemannianMetric M)
    (o : Orientation M) {F : Family ℂ} (hf : Comparison F) (z : IC M 8) (hz : Cycle 8 z)
    (σ : ℤ) (hL : DeRham (lForm g 4) 0) (hs : (σ : ℂ) = F M hc 8 (lForm g 4) z)
    (p : Cl M ℤ 4) (q : Cl M ℤ 8) (ha : IntegralImage F hc (tangentPontryagin g 1) p)
    (hb : IntegralImage F hc (tangentPontryagin g 2) q)
    (a : Co (TopCat.of M) 4 ℤ) (b : Co (TopCat.of M) 8 ℤ)
    (ra : Rep p (fun s => a (Finsupp.single s 1)))
    (rb : Rep q (fun s => b (Finsupp.single s 1))) :
    45 * σ = 7 * b z - cup (LinearMap.mul ℤ ℤ) rfl a a z := by
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,hy,ey⟩ := hb
  obtain ⟨w,hw,dw,ew⟩ := readSquare hf hx z hz (liftZ a) (ex _ ra)
  have eb := compareEval hy z hz (liftZ b) (ey _ rb)
  have eq := congrArg (fun u => F M hc 8 u z) (eightForms hc hd g o w hw)
  rw [linearEval F hf hc z hz _ _ hL dw, linearEval F hf hc z hz _ _ hy.1 hy.1,
    ← hs, ew, eb, liftCup, liftZ_apply] at eq
  have h : (45 : ℂ) * σ = 7 * b z - cup (LinearMap.mul ℤ ℤ) rfl a a z := by
    rw [eq_sub_iff_add_eq, eq]
    ring
  exact_mod_cast h

private lemma closedDegree {n q : ℕ} (e : q = n) (a : ScalarForm M ℂ q)
    (ha : DeRham (show ScalarForm M ℂ n from e ▸ a) 0) : DeRham a 0 := by
  subst n
  exact ha

/- The degree-eight signature formula on the real middle cup pairing. -/
theorem formula : result := by
  intro M hc hd o z hz
  obtain ⟨g⟩ := metricExists M
  let h := transitions M
  let D := tangentConnection h g
  let m := tangentMetric h g
  have hm : Integration.Compatible D m := tangentCompatible h g
  have he (i) : pontryagin D i = tangentPontryagin g i := by
    unfold pontryagin tangentPontryagin D
    rw [matrixEq]
    rfl
  obtain ⟨F,hf,cl,H⟩ := D01_09.signatureGenus
  obtain ⟨V,B,hv,cup,hL,hs,_⟩ := H hc 2 hd g o z hz
  refine ⟨h,V,B,hv,cup,?_⟩
  intro μ W u A a b ra rb
  have ha := (cl M hc μ).2 _ W u A D m hm 1
  have hb := (cl M hc μ).2 _ W u A D m hm 2
  rw [he] at ha hb
  have e := readDegree hd.symm (lForm g 4) z F hc
  exact readNumbers hc hd g o hf _ (castCycle hd z hz.1) (signature B)
    (closedDegree hd.symm (lForm g 4) hL) (hs.trans e)
    _ _ ha hb a b ra rb

end IndexGeometry.TOP08.SignatureEight
