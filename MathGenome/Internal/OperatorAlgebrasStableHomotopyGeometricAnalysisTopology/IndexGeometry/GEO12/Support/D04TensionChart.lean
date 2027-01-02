import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.D04TensionChart
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeturckOrdinaryJet

noncomputable section
open scoped Manifold ContDiff Topology Matrix
open Set Filter
namespace IndexGeometry.GEO12.D04TensionChart
open Geometry TensorCalculus Transport.Native Deturck
variable {M : Manifold} {u : M → M} {U : Set M} {a c x : M}
abbrev patchOf (b : M) := (extChartAt M.model b).source

def pulledForm (u : M → M) (c : M) (l : Ix M) : OneForm M :=
  fun y => (coframe c l (u y)).comp (MapEnergy.differential u y).toLinearMap

theorem pulled_smooth (ho : IsOpen U) (hu : ContMDiffOn M.model M.model ∞ u U)
    (hc : MapsTo u U (patchOf c)) (l : Ix M) :
    CovectorFieldOn M U (pulledForm u c l) := by
  intro V hv hs X hX
  have he (y : M) (hy : y ∈ V) : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞
      (extChartAt M.model c) (u y) :=
    contMDiffAt_extChartAt' (by simpa [patchOf] using hc (hs hy))
  let π : Model M →L[ℝ] ℝ := ContinuousLinearMap.proj l
  have ht : ScalarOn M V (chartComp u c l) := by
    intro y hy
    exact (π.contMDiff.contMDiffAt.comp y ((he y hy).comp y
      (hu.contMDiffAt (ho.mem_nhds (hs hy))))).contMDiffWithinAt
  apply (directional_smooth hv ht hX).congr
  intro y hy
  have hp : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) π (extChartAt M.model c (u y)) :=
    π.differentiable.differentiableAt.mdifferentiableAt
  have hd := (hu.contMDiffAt (ho.mem_nhds (hs hy))).mdifferentiableAt (by simp)
  have hf := (he y hy).mdifferentiableAt (by simp)
  change _ = mfderiv M.model 𝓘(ℝ, ℝ) (π ∘ extChartAt M.model c ∘ u) y (X y)
  rw [mfderiv_comp_apply y hp (hf.comp y hd), mfderiv_comp_apply y hf hd,
    mfderiv_eq_fderiv, π.fderiv]
  rfl

theorem local_patch (ho : IsOpen U) (hu : ContMDiffOn M.model M.model ∞ u U)
    (hx : x ∈ U) (hc : u x ∈ patchOf c) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ MapsTo u V (patchOf c) := by
  have hh := (hu.contMDiffAt (ho.mem_nhds hx)).continuousAt
  obtain ⟨V,hs,hv,hx'⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx)
    (hh ((isOpen_extChartAt_source c).mem_nhds hc)))
  exact ⟨V,hv,hx',hs.trans inter_subset_left,fun _ hy => (hs hy).2⟩

theorem P_diff (ho : IsOpen U) (hu : ContMDiffOn M.model M.model ∞ u U)
    (hx : x ∈ U) (ha : x ∈ patchOf a) (hc : u x ∈ patchOf c) (j : Ix M) :
    MDifferentiableAt M.model 𝓘(ℝ, Model M) (P u a c j) x := by
  obtain ⟨V,hv,hm,hs,ht⟩ := local_patch ho hu hx hc
  apply mdifferentiableAt_pi_space.mpr
  intro i
  exact diff_scalar_on (hv.inter (isOpen_extChartAt_source a)) ⟨hm,ha⟩
    (pulled_smooth hv (hu.mono hs) ht i _ (hv.inter (isOpen_extChartAt_source a))
      inter_subset_left _ ((extend_smooth a (basis a j)).mono inter_subset_right))

theorem proj_d {F : M → Model M} (hf : MDifferentiableAt M.model 𝓘(ℝ, Model M) F x)
    (v : Tangent M x) (i : Ix M) :
    d (fun y => F y i) x v = (show Model M from mfderiv M.model 𝓘(ℝ, Model M) F x v) i := by
  let π : Model M →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hp : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, ℝ) π (F x) :=
    π.differentiable.differentiableAt.mdifferentiableAt
  change mfderiv M.model _ (π ∘ F) x v = _
  rw [mfderiv_comp_apply x hp hf,mfderiv_eq_fderiv,π.fderiv]
  rfl

def formD (g : RiemannianMetric M) (α : OneForm M) (y : M) :
    Tangent M y →ₗ[ℝ] Cotangent M y := by
  classical
  exact if h : DiffField y (raised g α) then
    (g.g y).comp (leviLinear g h) else 0

theorem formD_eval (g : RiemannianMetric M) {α : OneForm M} (ho : IsOpen U)
    (hx : x ∈ U) (ha : CovectorFieldOn M U α) {Z : TangentField M}
    (hz : VectorFieldOn M U Z) (v : Tangent M x) :
    formD g α x v (Z x) = d (fun y => α y (Z y)) x v - α x (leviCivita g Z x v) := by
  have hv := ho.inter (isOpen_extChartAt_source (I := M.model) x)
  have e := covectorD_eval g hv ⟨hx,mem_extChartAt_source x⟩
    (α := α) (fun B hb hs => ha B hb (hs.trans inter_subset_left))
    ((extend_smooth x v).mono inter_subset_right) (hz.mono inter_subset_left)
  simp only [dualD,covectorD,nabla,extend_self] at e
  rw [formD,dite_eq_left (diff_of_smooth ho hx (raised_smooth g ho ha))]
  exact e

def Hess (g h : RiemannianMetric M) (u : M → M) (c : M) (l : Ix M) :
    BilinearField M := fun y =>
  let L := (MapEnergy.differential u y).toLinearMap
  formD g (pulledForm u c l) y -
    (LinearMap.lcomp ℝ _ L).comp ((formD h (coframe c l) (u y)).comp L)

theorem Hess_apply (g h : RiemannianMetric M) (u : M → M) (c : M) (l : Ix M)
    (v w : Tangent M x) :
    Hess g h u c l x v w = formD g (pulledForm u c l) x v w -
      formD h (coframe c l) (u x) (MapEnergy.differential u x v)
        (MapEnergy.differential u x w) := rfl

/-- Subtract the field with frozen centred components. Its difference from S
vanishes at x, so no derivatives of the transition coefficients survive. -/
theorem frozen {S : MapEnergy.Along u}
    (hu : MDifferentiableAt M.model M.model u x)
    (hc : u x ∈ patchOf c) (l : Ix M)
    (hs : MDifferentiableAt M.model 𝓘(ℝ, Model M)
      (fun y => components (u x) (u y) (S y)) x)
    (hd : DiffScalar x (fun y => coframe c l (u y) (S y))) (v : Tangent M x) :
    let Z := extend (u x) (S x)
    let C := fun y => components (u x) (u y) (S y)
    let D := mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model (u x)) (u x)
    d (fun y => coframe c l (u y) (S y)) x v -
      d (fun z => coframe c l z (Z z)) (u x) (MapEnergy.differential u x v) =
      coframe c l (u x) (D.inverse (mfderiv M.model 𝓘(ℝ, Model M) C x v)) := by
  intro Z C D
  let A := coframe c l
  let B := fun i y => A (u y) (coordField (u x) i (u y))
  let R := fun i y => C y i - C x i
  have ho := (isOpen_extChartAt_source (I := M.model) c).inter
    (isOpen_extChartAt_source (I := M.model) (u x))
  have hm : u x ∈ patchOf c ∩ patchOf (u x) := ⟨hc,mem_extChartAt_source _⟩
  have hz (w : Tangent M (u x)) : DiffScalar (u x)
      (fun z => A z (extend (u x) w z)) :=
    diff_scalar_on ho hm (coframe_smooth l _ ho inter_subset_left _
      ((extend_smooth _ w).mono inter_subset_right))
  have hb (i) : DiffScalar x (B i) := (hz (basis (u x) i)).comp x hu
  have hf (i) : DiffScalar x (fun y => C y i) := mdifferentiableAt_pi_space.mp hs i
  have h0 (i) : DiffScalar x (fun _ => C x i) := mdifferentiableAt_const
  have hr (i) : DiffScalar x (R i) := (hf i).sub (h0 i)
  have he : (fun y => A (u y) (S y) - A (u y) (Z (u y))) =ᶠ[𝓝 x]
      (fun y => ∑ i, R i y * B i y) := by
    filter_upwards [hu.continuousAt ((isOpen_extChartAt_source (I := M.model) (u x)).mem_nhds
      (mem_extChartAt_source _))] with y hy
    have ec (i) : coframe (u x) i (u y) (Z (u y)) = C x i := by
      have eq : components (u x) (u y) (Z (u y)) = C x :=
        ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm
      exact congrFun eq i
    rw [← map_sub]
    conv_lhs => rw [← coframe_span hy (S y - Z (u y))]
    simp only [map_sum,map_smul,map_sub,ec,smul_eq_mul]
    rfl
  have chain : d (fun y => A (u y) (Z (u y))) x v =
      d (fun z => A z (Z z)) (u x) (MapEnergy.differential u x v) :=
    mfderiv_comp_apply x (hz (S x)) hu v
  have hZ : DiffScalar x (fun y => A (u y) (Z (u y))) := (hz (S x)).comp x hu
  rw [← chain, ← d_sub hd hZ, d_congr he,
    d_sum _ (fun i y => R i y * B i y) (fun i => (hr i).mul (hb i))]
  let w := D.inverse (mfderiv M.model 𝓘(ℝ, Model M) C x v)
  have hw : components (u x) (u x) w =
      (show Model M from mfderiv M.model 𝓘(ℝ, Model M) C x v) :=
    ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := M.model) (u x))).inverse_apply_eq.mp rfl).symm
  change _ = coframe c l (u x) w
  conv_rhs => rw [← coframe_span (mem_extChartAt_source (u x)) w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ew : coframe (u x) i (u x) w = d (fun y => C y i) x v :=
    (congrFun hw i).trans (proj_d hs v i).symm
  have dz : d (fun _ : M => C x i) x v = 0 := by
    rw [d,mfderiv_const]; rfl
  rw [d_mul (hr i) (hb i),map_smul,ew]
  unfold R
  rw [d_sub (hf i) (h0 i),dz,sub_zero,sub_self,zero_mul,zero_add,smul_eq_mul,mul_comm]

theorem Hess_center (g h : RiemannianMetric M)
    (ho : IsOpen U) (hu : ContMDiffOn M.model M.model ∞ u U)
    (hx : x ∈ U) (hc : u x ∈ patchOf c) (l j : Ix M) (v : Tangent M x) :
    coframe c l (u x) (MapEnergy.mapHessian g h u x v (basis x j)) =
      Hess g h u c l x v (basis x j) := by
  let S : MapEnergy.Along u := fun y => MapEnergy.differential u y (coordField x j y)
  have hm := mem_extChartAt_source (I := M.model) x
  have hn := mem_extChartAt_source (I := M.model) (u x)
  obtain ⟨V,hv,hy,hs,ht⟩ := local_patch ho hu hx hc
  have hw := hv.inter (isOpen_extChartAt_source (I := M.model) x)
  have hW : x ∈ V ∩ patchOf x := ⟨hy,hm⟩
  have ha : CovectorFieldOn M (V ∩ patchOf x) (pulledForm u c l) :=
    fun B hb hsub => pulled_smooth hv (hu.mono hs) ht l B hb (hsub.trans inter_subset_left)
  have hj : VectorFieldOn M (V ∩ patchOf x) (coordField x j) :=
    (extend_smooth _ _).mono inter_subset_right
  have hd : DiffScalar x (fun y => coframe c l (u y) (S y)) :=
    diff_scalar_on hw hW (ha _ hw Subset.rfl _ hj)
  have hf := frozen (S := S) ((hu.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
    hc l (P_diff ho hu hx hm hn j) hd v
  have e := formD_eval g hw hW ha hj v
  have e' := formD_eval h
    ((isOpen_extChartAt_source (I := M.model) c).inter (isOpen_extChartAt_source (u x)))
    ⟨hc,hn⟩ (α := coframe c l) (fun B hb hs => coframe_smooth l B hb (hs.trans inter_subset_left))
    ((extend_smooth (u x) (S x)).mono inter_subset_right) (MapEnergy.differential u x v)
  rw [extend_self] at e'
  have es : S x = MapEnergy.differential u x (basis x j) := by
    unfold S coordField
    rw [extend_self]
  unfold coordField at e
  rw [extend_self] at e
  rw [Hess_apply,e,← es,e']
  change coframe c l (u x) (MapEnergy.pullbackDerivative h u S x v -
    MapEnergy.differential u x (leviCivita g (extend x (basis x j)) x v)) = _
  unfold MapEnergy.pullbackDerivative
  dsimp only at hf ⊢
  rw [map_sub,map_add,← hf]
  unfold pulledForm S coordField
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe]
  ring

theorem formD_frame (h : RiemannianMetric M) (hc : x ∈ patchOf c) (l r s : Ix M) :
    formD h (coframe c l) x (coordField c r x) (coordField c s x) =
      -gamma h c x r s l := by
  have ho := isOpen_extChartAt_source (I := M.model) c
  have he : (fun y => coframe c l y (coordField c s y)) =ᶠ[𝓝 x]
      (fun _ => if s = l then (1 : ℝ) else 0) :=
    eventuallyEq_of_mem (ho.mem_nhds hc) (fun _ hy => coframe_basis hy l s)
  rw [formD_eval h ho hc (coframe_smooth l) (Z := coordField c s)
    (extend_smooth c (basis c s)),d_congr he]
  have hz (t : ℝ) : d (fun _ : M => t) x (coordField c r x) = 0 := by
    rw [d,mfderiv_const]; rfl
  rw [hz,zero_sub]
  rfl

theorem formD_expand (h : RiemannianMetric M) (hc : x ∈ patchOf c) (l : Ix M)
    (v w : Tangent M x) :
    formD h (coframe c l) x v w =
      -(∑ r, ∑ s, (coframe c r x v * coframe c s x w) * gamma h c x r s l) := by
  conv_lhs => rw [← coframe_span hc v,← coframe_span hc w]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    formD_frame h hc,mul_neg,Finset.sum_neg_distrib,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem Hess_chart (g h : RiemannianMetric M)
    (ho : IsOpen U) (hu : ContMDiffOn M.model M.model ∞ u U)
    (hx : x ∈ U) (ha : x ∈ patchOf a) (hc : u x ∈ patchOf c) (l i j : Ix M) :
    Hess g h u c l x (coordField a i x) (coordField a j x) =
      partialP u a c x i j l +
        (∑ r, ∑ s, (P u a c i x r * P u a c j x s) * gamma h c (u x) r s l) -
        ∑ k, gamma g a x i j k * P u a c k x l := by
  obtain ⟨V,hv,hy,hs,ht⟩ := local_patch ho hu hx hc
  have hw := hv.inter (isOpen_extChartAt_source (I := M.model) a)
  have hW : x ∈ V ∩ patchOf a := ⟨hy,ha⟩
  have hα : CovectorFieldOn M (V ∩ patchOf a) (pulledForm u c l) :=
    fun B hb hsub => pulled_smooth hv (hu.mono hs) ht l B hb (hsub.trans inter_subset_left)
  have hj : VectorFieldOn M (V ∩ patchOf a) (coordField a j) :=
    (extend_smooth _ _).mono inter_subset_right
  have e : d (fun y => pulledForm u c l y (coordField a j y)) x (coordField a i x) =
      partialP u a c x i j l := proj_d (P_diff ho hu hx ha hc j) _ l
  have f : pulledForm u c l x (leviCivita g (coordField a j) x (coordField a i x)) =
      ∑ k, gamma g a x i j k * P u a c k x l := by
    conv_lhs => rw [← coframe_span ha (leviCivita g (coordField a j) x (coordField a i x))]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [Hess_apply,formD_eval g hw hW hα hj,e,f,formD_expand h hc,sub_neg_eq_add,
    sub_add_eq_add_sub]
  rfl

theorem trace_in_chart (g : RiemannianMetric M) (B : BilinearField M)
    (ha : x ∈ patchOf a) :
    contraction g B x = ∑ i, ∑ j, OrdinaryJet.inv g a i j x *
      B x (coordField a i x) (coordField a j x) := by
  rw [contraction_chart g B ha]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [OrdinaryJet.chart_dual g a x ha]
  simp only [raise_pair, OrdinaryJet.inv]

theorem tension_chart : Statement := by
  intro M _ g h u U ho hu a c x hx ha hc
  funext l
  change coframe c l (u x) (MapEnergy.tension g h u x) = _
  calc
    _ = contraction g (Hess g h u c l) x := by
      unfold MapEnergy.tension contraction traceMetric
      simp only [map_sum,map_smul,smul_eq_mul,Hess_center g h ho hu hx hc]
    _ = _ := by
      rw [trace_in_chart g _ ha]
      simp only [Hess_chart g h ho hu hx ha hc, Finset.sum_apply, Pi.smul_apply,
        Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      rfl

end IndexGeometry.GEO12.D04TensionChart
