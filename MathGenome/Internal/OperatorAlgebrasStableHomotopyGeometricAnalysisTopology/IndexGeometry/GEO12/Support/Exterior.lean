import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HodgeSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParallelFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HodgeAdjoint
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Support
open Geometry Forms Exterior Transport.Native

set_option maxHeartbeats 1000000

section Operations

variable {M : Manifold} {x : M} {q : ℕ} {K : Type} [RCLike K]
  {V : Type} [AddCommGroup V] [Module K V]

/-- The two graphs in the anticommutator determine operations on all forms. -/
theorem exteriorMultiply_existsUnique (ξ : Tangent M x →ₗ[ℝ] K) (α : Alt K V x q) :
    ∃! β, ExteriorMultiply ξ α β := by
  let := Module.restrictScalars ℝ K V
  let : SMulCommClass ℝ K V := ⟨fun r k v => smul_comm (algebraMap ℝ K r) k v⟩
  let L : Tangent M x →ₗ[ℝ] FormAt x V q :=
    { toFun := fun v => ξ v • α
      map_add' := by intros; rw [map_add, add_smul]
      map_smul' := by
        intro r v
        rw [map_smul]
        apply AlternatingMap.ext
        intro w
        rw [Algebra.smul_def r (ξ v)]
        exact mul_smul (algebraMap ℝ K r) (ξ v) (α w) }
  have h : ExteriorMultiply ξ α (AlternatingMap.alternatizeUncurryFin L) := by
    intro v
    rw [id, AlternatingMap.alternatizeUncurryFin_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_smul_eq_zsmul K, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_smul]
    rfl
  refine ⟨_, h, fun β hβ => ?_⟩
  exact AlternatingMap.ext fun v => (hβ v).trans (h v).symm

theorem adjointContraction_existsUnique (g : RiemannianMetric M)
    (ξ : Tangent M x →ₗ[ℝ] K) (β : Alt K V x (q+1)) :
    ∃! α, AdjointContraction g ξ β α := by
  let := Module.restrictScalars ℝ K V
  let : SMulCommClass ℝ K V := ⟨fun r k v => smul_comm (algebraMap ℝ K r) k v⟩
  let α : FormAt x V q := ∑ i, ∑ j,
    (RCLike.ofReal ((gram g x (basis x))⁻¹ i j) * star (ξ (basis x j))) •
      β.curryLeft (basis x i)
  have ha : AdjointContraction g ξ β α := by
    intro v
    let ev : FormAt x V q →+ V :=
      { toFun := fun t => t v
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev α = _
    simp only [α, map_sum]
    rfl
  refine ⟨α, ha, fun γ hγ => ?_⟩
  exact AlternatingMap.ext fun v => (hγ v).trans (ha v).symm

end Operations

theorem anticommutation : Specs.IndexGeometry.GEO12.Exterior.anticommutation := by
  intro M x K _ V _ _ g ξ
  constructor
  · intro α β γ hβ hγ v
    change @id V (γ v) = _
    rw [hγ]
    unfold ExteriorMultiply at hβ
    have h0 (w : Tangent M x) : @id V (β (Fin.cons w v)) = ξ w • (@id V (α v)) := by
      rw [hβ, Fin.sum_univ_succ]
      simp [Fin.zero_succAbove]
    simp only [h0, normSq, Finset.sum_smul, mul_smul]
  intro q α β γ δ η hβ hγ hδ hη v
  have ins (w : Tangent M x) :
      @id V (β (Fin.cons w v)) = ξ w • (@id V (α v)) -
        ∑ k : Fin (q+1), ((-1 : K)^k.val * ξ (v k)) •
          (@id V (α (Fin.cons w (k.removeNth v)))) := by
    rw [hβ, Fin.sum_univ_succ]
    simp only [id, Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.zero_succAbove,
      Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_smul, Finset.sum_neg_distrib,
      sub_eq_add_neg]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun t => ((-1 : K)^k.val * ξ (v k)) • (@id V (α t))) (Fin.cons_comp_succ_succAbove w v k)
  change @id V (γ v) + @id V (η v) = _
  rw [hγ, hη]
  simp only [ins, smul_sub, Finset.sum_sub_distrib, normSq, Finset.sum_smul, mul_smul]
  refine (show ∀ a b d : V, b = d → a - b + d = a from fun a b d h => by rw [h, sub_add_cancel]) _ _ _ ?_
  unfold AdjointContraction at hδ
  simp only [hδ, Finset.smul_sum, ← mul_smul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ac_rfl

section TestForms
variable {M : Manifold} {E : SmoothBundle M ℂ} {p q : ℕ} {A : ComplexAtlas M}
  {f : M → ℂ}

private theorem smoothProductOn {U : Set M} {s : M → ℂ} (hf : ScalarOn M Set.univ f)
    (hs : ScalarOn M U s) : ScalarOn M U (fun y => f y * s y) :=
  ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn
    (hf.mono (Set.subset_univ U))).clm_apply hs

private theorem smoothSectionProductOn {U : Set M} {s : Sec E} (hf : ScalarOn M Set.univ f)
    (hs : E.SectionOn U s) : E.SectionOn U (fun y => f y • s y) := by
  intro a i
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  exact smoothProductOn hf (hs a i)

/-- Smooth test multiples belong to the domains used by the symbol formulas. -/
theorem smoothScalarProduct (hf : ScalarOn M Set.univ f) {α : ScalarForm M ℂ q}
    (hα : SmoothScalar α) : SmoothScalar (fun y => f y • α y) := by
  intro U ho X hX
  exact smoothProductOn hf (hα U ho X hX)

theorem smoothFormProduct (hf : ScalarOn M Set.univ f) {α : BundleForm E q}
    (hα : SmoothForm α) : SmoothForm (fun y => f y • α y) := by
  intro U ho X hX
  exact smoothSectionProductOn hf (hα U ho X hX)

theorem smoothBiFormProduct (hf : ScalarOn M Set.univ f) {α : BiForm E p q}
    (hα : SmoothBiForm A α) : SmoothBiForm A (fun y => f y • α y) := by
  constructor
  · intro U ho X Y hX hY
    exact smoothSectionProductOn hf (hα.1 U ho X Y hX hY)
  intro x v u
  constructor
  · intro i
    change f x • (@id (E.fiber x) (α x _ u)) = (-Complex.I) • f x • (@id (E.fiber x) (α x v u))
    rw [(hα.2 x v u).1 i, smul_comm]
    rfl
  · intro j
    change f x • (@id (E.fiber x) (α x v _)) = Complex.I • f x • (@id (E.fiber x) (α x v u))
    rw [(hα.2 x v u).2 j, smul_comm]
    rfl

end TestForms

theorem flatSymbol : Specs.IndexGeometry.GEO12.Exterior.flatSymbol := by
  intro M x ξ f hf E D q α β hβ hα v
  rw [hβ.2.2]
  apply Finset.sum_congr rfl
  intro i _
  let U := (extChartAt M.model x).source
  let X := fun j => extend x (v (i.succAbove j))
  have ho : IsOpen U := by
    unfold U
    rw [extChartAt_source]
    exact (chartAt _ x).open_source
  have hs := hα U ho X (fun j => extend_smooth x _)
  have eq := D.leibniz U ho f _ (hf.1.mono (Set.subset_univ _)) hs x
    (mem_extChartAt_source x) (v i)
  change (-1:ℂ)^i.val • (@id (E.fiber x)
    (D.D (fun y => f y • (α y (fun j => X j y))) x (v i))) =
    ((-1:ℂ)^i.val * (Complex.I * ξ (v i))) • (@id (E.fiber x) (α x _))
  have eq2 := congrArg (@id (E.fiber x)) eq
  rw [eq2, hf.2.2, hf.2.1, zero_smul, add_zero]
  simp only [X, extend_self, id, mul_smul]

theorem scalarSymbol : Specs.IndexGeometry.GEO12.Exterior.scalarSymbol := by
  intro M x ξ f hf q α β hβ hα v
  change β x v = _
  rw [hβ.2.2]
  apply Finset.sum_congr rfl
  intro i _
  let U := (extChartAt M.model x).source
  let X := fun j => extend x (v (i.succAbove j))
  let a : M → ℂ := fun y => α y (fun j => X j y)
  have ho : IsOpen U := by
    unfold U
    rw [extChartAt_source]
    exact (chartAt _ x).open_source
  have ha : MDifferentiableAt M.model 𝓘(ℝ, ℂ) a x :=
    ((hα U ho X (fun j => extend_smooth x _)).contMDiffAt
      (ho.mem_nhds (mem_extChartAt_source x))).mdifferentiableAt (by simp)
  have hd := (hf.1.contMDiffAt (x := x) (by simp)).mdifferentiableAt (by simp)
  have eq := (hd.hasMFDerivAt.mul' ha.hasMFDerivAt).mfderiv
  change (-1:ℂ)^i.val * (@id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (f*a) x (v i))) =
    ((-1:ℂ)^i.val * (Complex.I * ξ (v i))) * α x _
  rw [eq]
  change (-1:ℂ)^i.val * (f x * _ + (@id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) f x (v i))) * a x) = _
  rw [hf.2.2, hf.2.1, zero_mul, zero_add, mul_assoc]
  simp only [a, X, extend_self, mul_assoc]

open Filter Set Topology
theorem phases : Specs.IndexGeometry.GEO12.Exterior.phases := by
  intro M h x ξ
  let : CompactSpace M := h.1
  let c := extChartAt M.model x
  have ho : IsOpen c.source := by
    unfold c
    rw [extChartAt_source]
    exact (chartAt _ x).open_source
  have hx : x ∈ c.source := mem_extChartAt_source x
  obtain ⟨b,hb,hz,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (n := ⊤) ho.isClosed_compl (isClosed_singleton (x := x))
    (Set.disjoint_singleton_right.mpr (not_not.mpr hx))
  let L := mfderiv M.model 𝓘(ℝ, Model M) c x
  let A : Model M →L[ℝ] ℂ :=
    Complex.I • (Complex.ofRealCLM.comp (ξ.toContinuousLinearMap.comp L.inverse))
  let a : M → ℂ := fun y => A (c y) - A (c x)
  refine ⟨fun y => b y • a y, ?_, by simp [a], ?_⟩
  · intro y _
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hy : y ∈ c.source
    · have hc : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ c y :=
        contMDiffAt_extChartAt' (by simpa [c] using hy)
      exact (b.contMDiff y).smul ((A.contMDiff.contMDiffAt.comp y hc).sub contMDiffAt_const)
    · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hb.filter_mono (nhds_le_nhdsSet (show y ∈ c.sourceᶜ from hy))] with z hz'
      simp [hz']
  · intro v
    have he : (fun y => b y • a y) =ᶠ[𝓝 x] a := by
      rw [nhdsSet_singleton] at hz
      filter_upwards [hz] with y hy
      simp [hy]
    rw [he.mfderiv_eq]
    have hc : MDifferentiableAt M.model 𝓘(ℝ, Model M) c x :=
      mdifferentiableAt_extChartAt (mem_chart_source _ _)
    have hd := (A.differentiableAt.mdifferentiableAt.comp x hc).hasMFDerivAt
    have heq := (hd.sub (hasMFDerivAt_const (A (c x)) x)).mfderiv
    change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) ((A ∘ c) - fun _ => A (c x)) x v) = _
    rw [heq]
    change @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (A ∘ c) x v) - 0 = _
    rw [sub_zero, mfderiv_comp x A.differentiableAt.mdifferentiableAt hc,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    change Complex.I * ↑(ξ (L.inverse (L v))) = _
    have hi : L.IsInvertible := isInvertible_mfderiv_extChartAt hx
    rw [hi.inverse_apply_eq.mpr rfl]

section ComplexCharts
variable {M : Manifold} {A : ComplexAtlas M} {E : SmoothBundle M ℂ} {p q : ℕ}

open private chartInv coeffDiff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DolbeaultSquare

private theorem antiProduct {x : M} {ξ : Cotangent M x} {f : M → ℂ} (hf : Phase f ξ)
    (g : Space A.n → ℂ) (hg : DifferentiableAt ℝ g (A.chart x x)) (w : Tangent M x) :
    antiDerivative ((f ∘ (A.chart x).symm) * g) (A.chart x x)
      (mfderiv M.model 𝓘(ℝ, Space A.n) (A.chart x) x w) =
      Complex.I * antiPart A ξ w * g (A.chart x x) := by
  let c := A.chart x
  let L : Tangent M x →L[ℝ] Space A.n := mfderiv M.model 𝓘(ℝ, Space A.n) c x
  let F := f ∘ c.symm
  have hc := ((A.smooth x).contMDiffAt (c.open_source.mem_nhds (A.cover x))).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt 𝓘(ℝ, Space A.n) 𝓘(ℝ, ℂ) F (c x) :=
    ((hf.1.contMDiffAt (by simp)).comp _ ((A.inverseSmooth x).contMDiffAt
      (c.open_target.mem_nhds (c.map_source (A.cover x))))).mdifferentiableAt (by simp)
  have he : F ∘ c =ᶠ[𝓝 x] f := by
    filter_upwards [c.open_source.mem_nhds (A.cover x)] with y hy
    exact congrArg f (c.left_inv hy)
  have df (v : Tangent M x) : fderiv ℝ F (c x) (L v) = Complex.I * ξ v := by
    have eq := he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ, ℂ))
    rw [mfderiv_comp _ hd hc, mfderiv_eq_fderiv] at eq
    exact (congrArg (fun T => @id ℂ (T v)) eq).trans (hf.2.2 v)
  have hJ : Complex.I • L w = L (complexStructure A x w) :=
    (chartInv x x (A.cover x)).inverse_apply_eq.mp rfl
  have hz : F (c x) = 0 := by simp [F, c.left_inv (A.cover x), hf.2.1]
  change (fderiv ℝ (F*g) (c x) (L w) + Complex.I *
    fderiv ℝ (F*g) (c x) (Complex.I • L w)) / 2 = _
  rw [fderiv_mul (mdifferentiableAt_iff_differentiableAt.mp hd) hg, hz, hJ]
  simp only [add_apply, zero_mul, zero_add, smul_apply, smul_eq_mul, df, antiPart, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.coe_coe, c]
  ring

theorem dolbeaultSymbol : Specs.IndexGeometry.GEO12.Exterior.dolbeaultSymbol := by
  intro M x ξ f hf A E H p q α β hβ hα v u
  let c := A.chart x
  let L : Tangent M x →L[ℝ] Space A.n := mfderiv M.model 𝓘(ℝ, Space A.n) c x
  have eval {k : ℕ} (a : BiForm E p k) (w : Fin k → Tangent M x) (r : Fin E.rank) :
      coefficient H a x x r (L ∘ w) (L ∘ u) (c x) = H.coord x x (a x w u) r := by
    have inv (z : Tangent M x) : chartVector A x x (L z) = z :=
      (chartInv x x (A.cover x)).inverse_apply_eq.mpr rfl
    have e := congrArg (fun y => H.coord x y (a y (chartVector A x y ∘ (L ∘ w)) (chartVector A x y ∘ (L ∘ u))) r) (c.left_inv (A.cover x))
    refine e.trans ?_
    rw [show chartVector A x x ∘ (L ∘ w) = w from funext fun i => inv _,
      show chartVector A x x ∘ (L ∘ u) = u from funext fun i => inv _]
  apply (H.coord x x).injective
  funext r
  rw [← eval β v r, hβ.2.2 x x x ⟨A.cover x,H.cover x⟩, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let w := i.removeNth v
  let g := coefficient H α x x r (L ∘ w) (L ∘ u)
  have he : coefficient H (fun y => f y • α y) x x r (L ∘ w) (L ∘ u) =
      (f ∘ c.symm) * g := by
    funext z
    simp only [coefficient, smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  change (-1:ℂ)^i.val * antiDerivative
    (coefficient H (fun y => f y • α y) x x r (L ∘ w) (L ∘ u)) (c x) (L (v i)) = _
  erw [he, antiProduct hf g ((coeffDiff H α hα x x x (A.cover x) (H.cover x) r
    (L ∘ w) (L ∘ u)).differentiableAt (by simp)) (v i)]
  unfold g
  rw [eval α w r, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  rfl

end ComplexCharts

theorem scalarSquare : Specs.IndexGeometry.GEO12.Exterior.scalarSquare :=
  DeRhamSquare.scalarSquare

theorem flatSquare : Specs.IndexGeometry.GEO12.Exterior.flatSquare :=
  DeRhamSquare.flatSquare

theorem dolbeaultSquare : Specs.IndexGeometry.GEO12.Exterior.dolbeaultSquare :=
  DolbeaultSquare.square

theorem starSquare : Specs.IndexGeometry.GEO12.Exterior.starSquare :=
  HodgeSquare.starSquare

theorem parallelFrames : Specs.IndexGeometry.GEO12.Exterior.parallelFrames :=
  ParallelFrames.parallelFrames

theorem starAdjoint : Specs.IndexGeometry.GEO12.Exterior.starAdjoint :=
  HodgeAdjoint.starAdjoint

end IndexGeometry.GEO12.Support
