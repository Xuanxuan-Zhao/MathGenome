import MathGenome.Internal.LinearPDE.P201.Heat.DistributionRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSectionSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDCoordinateResidual
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open scoped Manifold ContDiff
open P201Specs P201Specs.Elliptic.LocalW2p
namespace IndexGeometry.GEO12.ASD.Obstruction.Bootstrap.Interior
open Geometry Gauge
set_option maxHeartbeats 1200000

variable {Ω : Domain 4} {s : ℕ}

/-- Pointwise positivity suffices for all the smaller domains used by the bootstrap. -/
theorem ellipticOfPositive (L : InteriorLp.System Ω s)
    (h : ∀ x ∈ Ω, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 →
      0 < ∑ i, ∑ j, (L.a i j).val x * ξ i * ξ j)
    (U : Domain 4) (hu : RelativelyCompactIn U Ω) :
    ∃ lam, 0 < lam ∧ L.EllipticOn U lam := by
  let K := closure (U : Set (Space 4)) ×ˢ Metric.sphere (0 : Fin 4 → ℝ) 1
  have hc : IsCompact K := hu.1.prod (isCompact_sphere _ _)
  let q := fun (x : Space 4) (v : Fin 4 → ℝ) =>
    ∑ i, ∑ j, (L.a i j).val x * v i * v j
  let n := fun (v : Fin 4 → ℝ) => ∑ i, v i ^ 2
  have ne (p) (hp : p ∈ K) : p.2 ≠ 0 := by
    have h1 := Metric.mem_sphere.mp hp.2
    intro e
    simp [e] at h1
  have pos (p) (hp : p ∈ K) : 0 < n p.2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (ne p hp)
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have cont : ContinuousOn (fun p => q p.1 p.2 / n p.2) K := by
    apply ContinuousOn.div _ _ (fun p hp => (pos p hp).ne')
    · apply continuousOn_finsetSum
      intro i _
      apply continuousOn_finsetSum
      intro j _
      exact (((L.a i j).property.continuousOn.comp continuousOn_fst
        (fun _ hp => hu.2 hp.1)).mul ((continuous_apply i).comp continuous_snd).continuousOn).mul
          ((continuous_apply j).comp continuous_snd).continuousOn
    · unfold n
      fun_prop
  by_cases hn : K.Nonempty
  · obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn hn cont
    refine ⟨_,div_pos (h p.1 (hu.2 hp.1) p.2 (ne p hp)) (pos p hp),?_⟩
    intro x hx v
    by_cases hv : v = 0
    · simp [hv]
    let t := ‖v‖⁻¹
    have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hv)
    have hk : (x,t • v) ∈ K := ⟨subset_closure hx, by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩
    have b := (le_div_iff₀ (pos _ hk)).mp (hm hk)
    have nq : n (t • v) = t^2 * n v := by simp [n,Finset.mul_sum,mul_pow]
    have qq : q x (t • v) = t^2 * q x v := by
      simp only [q,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    change q p.1 p.2 / n p.2 * n (t • v) ≤ q x (t • v) at b
    rw [nq,qq,mul_left_comm] at b
    exact le_of_mul_le_mul_left b (by positivity)
  · refine ⟨1,one_pos,fun x hx _ => (hn ⟨(x,1),subset_closure hx,?_⟩).elim⟩
    simp

variable {M : Manifold} {r : ℕ} {G : StructureGroup r}

abbrev Slots (M : Manifold) (r : ℕ) := Fin M.dim × Fin r × Fin r

/-- The image of the moving-frame component map consists of tuples of Lie matrices. -/
def lieTuples (M : Manifold) (G : StructureGroup r) : Submodule ℝ (Slots M r → ℂ) where
  carrier := {u | ∀ i : Fin M.dim, Matrix.of (fun l m => u (i,l,m)) ∈ G.lie}
  add_mem' := fun hu hv i => G.lie.add_mem (hu i) (hv i)
  zero_mem' := fun _ => G.lie.zero_mem
  smul_mem' := fun t _ hu i => G.lie.smul_mem t (hu i)

theorem component_mem {B : Principal M G} {V : Submodule ℝ (Loc M r 1)}
    (hV : Sections B V) (b : V) {a x : M} (hx : x ∈ B.patch a) (e : Frame M x) :
    (fun j : Slots M r => part (b.val a) x (e j.1) j.2.1 j.2.2) ∈ lieTuples M G :=
  fun i => (((hV _).mp b.property).1.1 a).2 x hx (fun _ => e i)

/-- Both coordinate identities, including for a zero-dimensional Lie algebra. -/
theorem realCoordinates (M : Manifold) (G : StructureGroup r) :
    ∃ (s : ℕ) (enc : (Slots M r → ℂ) →L[ℝ] (Fin s → ℝ))
      (dec : (Fin s → ℝ) →L[ℝ] (Slots M r → ℂ)),
      (∀ u ∈ lieTuples M G, dec (enc u) = u) ∧
      (∀ v, dec v ∈ lieTuples M G) ∧ (∀ v, enc (dec v) = v) := by
  let W := lieTuples M G
  obtain ⟨Y,hY⟩ := W.exists_isCompl
  let f := (Module.finBasis ℝ W).equivFun
  refine ⟨_, (f.toLinearMap.comp (W.projectionOnto Y hY)).toContinuousLinearMap,
    (W.subtype.comp f.symm.toLinearMap).toContinuousLinearMap, ?_, ?_, ?_⟩
  · intro u hu
    change (f.symm (f (W.projectionOnto Y hY u))).val = u
    rw [f.symm_apply_apply,show W.projectionOnto Y hY u = ⟨u,hu⟩ from
      Submodule.projectionOnto_apply_left hY ⟨u,hu⟩]
  · exact fun v => (f.symm v).property
  · intro v
    change f (W.projectionOnto Y hY (f.symm v).val) = v
    rw [Submodule.projectionOnto_apply_left, f.apply_symm_apply]


open P102.U4 (coefficientPartial)
local notation "C₀" => SmoothCoefficient ℝ Ω
local notation "D₀" => Distribution ℝ Ω

/-- Combine multipliers without using any smoothness outside the patch. -/
private def plusCoeff (a b : C₀) : C₀ := ⟨a.val + b.val,a.property.add b.property⟩
private def negCoeff (a : C₀) : C₀ := ⟨-a.val,a.property.neg⟩
private def zeroCoeff (Ω : Domain 4) : SmoothCoefficient ℝ Ω := ⟨0,contDiffOn_const⟩

private lemma mult_add (a b : C₀) (T : D₀) :
    distributionMultiply (plusCoeff a b) T =
      distributionMultiply a T + distributionMultiply b T := by
  ext φ
  change T (P102.U4.testMultiplier (plusCoeff a b) φ) =
    T (P102.U4.testMultiplier a φ) + T (P102.U4.testMultiplier b φ)
  rw [← map_add]
  congr 1
  ext x
  simp [plusCoeff,add_mul]

private lemma mult_neg (a : C₀) (T : D₀) :
    distributionMultiply (negCoeff a) T = -distributionMultiply a T := by
  ext φ
  change T (P102.U4.testMultiplier (negCoeff a) φ) = -T (P102.U4.testMultiplier a φ)
  rw [← map_neg]
  congr 1
  ext x
  simp [negCoeff]

private lemma mult_zero (T : D₀) : distributionMultiply (zeroCoeff Ω) T = 0 := by
  ext φ
  change T (P102.U4.testMultiplier (zeroCoeff Ω) φ) = 0
  have hz : P102.U4.testMultiplier (zeroCoeff Ω) φ = 0 := by
    ext x
    simp [zeroCoeff]
  rw [hz,map_zero]

/-- Lower order operators with one scalar output, on a tuple of distributions. -/
def lower (Ω : Domain 4) (I : Type) [Fintype I] :
    AddSubgroup ((I → Distribution ℝ Ω) → Distribution ℝ Ω) where
  carrier := {f | ∃ (b : I → Fin 4 → SmoothCoefficient ℝ Ω) (c : I → SmoothCoefficient ℝ Ω), ∀ u,
    f u = ∑ l, ((∑ i, distributionMultiply (b l i) (distributionDerivative {i} (u l))) +
      distributionMultiply (c l) (u l))}
  zero_mem' := by
    refine ⟨fun _ _ => zeroCoeff Ω,fun _ => zeroCoeff Ω,fun u => ?_⟩
    simp [mult_zero]
  add_mem' := by
    rintro f g ⟨b,c,h⟩ ⟨d,e,k⟩
    refine ⟨fun l i => plusCoeff (b l i) (d l i),fun l => plusCoeff (c l) (e l),fun u => ?_⟩
    rw [Pi.add_apply,h,k,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [mult_add,Finset.sum_add_distrib]
    abel
  neg_mem' := by
    rintro f ⟨b,c,h⟩
    refine ⟨fun l i => negCoeff (b l i),fun l => negCoeff (c l),fun u => ?_⟩
    simp only [Pi.neg_apply,h,mult_neg,Finset.sum_neg_distrib,← neg_add]


variable {I : Type} [Fintype I]

lemma lower_value (l : I) (a : C₀) :
    (fun u => distributionMultiply a (u l)) ∈ lower Ω I := by
  classical
  refine ⟨fun _ _ => zeroCoeff Ω,fun k => if k = l then a else zeroCoeff Ω,fun u => ?_⟩
  rw [Finset.sum_eq_single l]
  · simp [mult_zero]
  · intro k _ h
    simp [h,mult_zero]
  · simp

lemma lower_deriv (l : I) (a : C₀) (i : Fin 4) :
    (fun u => distributionMultiply a (distributionDerivative {i} (u l))) ∈ lower Ω I := by
  classical
  refine ⟨fun k j => if k = l ∧ j = i then a else zeroCoeff Ω,fun _ => zeroCoeff Ω,
    fun u => ?_⟩
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single i]
    · simp [mult_zero]
    · intro j _ h
      simp [h,mult_zero]
    · simp
  · intro k _ h
    simp [h,mult_zero]
  · simp

lemma lower_div (l : I) (a : C₀) (i : Fin 4) :
    (fun u => distributionDerivative {i} (distributionMultiply a (u l))) ∈ lower Ω I := by
  simp only [distributionDerivative,distributionMultiply,P102.U4.distributionMultiplier_productRule]
  exact (lower Ω I).add_mem (lower_value l _) (lower_deriv l _ i)

lemma lower_commutator (l : I) (a : C₀) (i j : Fin 4) :
    (fun u => distributionDerivative {i,j} (distributionMultiply a (u l)) -
      distributionMultiply a (distributionDerivative {i,j} (u l))) ∈ lower Ω I := by
  have hm : ({i,j} : P201Specs.MultiIndex 4) = {i} + {j} := rfl
  simp only [hm,distributionDerivative,distributionMultiply,P102.U4.derivative_add 4 ℝ Ω,
    P102.U4.distributionMultiplier_productRule,P102.U4.distributionPartial_add,add_sub_cancel_right,
    ← add_assoc]
  exact (lower Ω I).add_mem ((lower Ω I).add_mem (lower_value l _) (lower_deriv l _ i))
    (lower_deriv l _ j)


lemma lower_sum {J : Type} [Fintype J] (f : J → (I → D₀) → D₀)
    (hf : ∀ j, f j ∈ lower Ω I) :
    (fun u => ∑ j, f j u) ∈ lower Ω I := by
  simpa only [← Finset.sum_apply] using
    (show (∑ j, f j) ∈ lower Ω I from (lower Ω I).sum_mem fun j _ => hf j)

lemma lower_flux (b : I → Fin 4 → C₀) (c : I → C₀) :
    (fun u => ∑ l, ((∑ i, distributionDerivative {i} (distributionMultiply (b l i) (u l))) +
      distributionMultiply (c l) (u l))) ∈ lower Ω I := by
  apply lower_sum (fun l u => (∑ i, distributionDerivative {i} (distributionMultiply (b l i)
    (u l))) + distributionMultiply (c l) (u l))
  intro l
  exact (lower Ω I).add_mem
    (lower_sum (fun i u => distributionDerivative {i} (distributionMultiply (b l i) (u l)))
      (fun i => lower_div l _ i)) (lower_value l _)

/-- Scalar principal part in the form obtained by testing against second derivatives.
The linear and quadratic fluxes can mix all components. -/
def weakOperator (a : Fin 4 → Fin 4 → C₀)
    (B : Fin s → lower Ω (Fin s)) (F : Fin s → lower Ω (Fin s × Fin s))
    (u : InteriorLp.Data 4 s) (k : Fin s) : D₀ :=
  -(∑ i, ∑ j, distributionDerivative {i,j}
    (distributionMultiply (a i j) (regularDistribution Ω (u k)))) +
    (B k).val (fun l => regularDistribution Ω (u l)) -
    (F k).val (fun p => regularDistribution Ω (fun z => u p.1 z * u p.2 z))

/-- Put the weak operator in the precise nondivergence convention used by
the interior estimates. The coefficients are independent of the input. -/
theorem realizeWeak (a : Fin 4 → Fin 4 → C₀)
    (ha : ∀ x ∈ Ω, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 →
      0 < ∑ i, ∑ j, (a i j).val x * ξ i * ξ j)
    (B : Fin s → lower Ω (Fin s)) (F : Fin s → lower Ω (Fin s × Fin s)) :
    ∃ (L : InteriorLp.System Ω s) (Q : QuadraticSource Ω s),
      (∀ N : Domain 4, RelativelyCompactIn N Ω → ∃ lam, 0 < lam ∧ L.EllipticOn N lam) ∧
      ∀ u k, residual L Q u k = weakOperator a B F u k := by
  let comm := fun (k : Fin s) (i j : Fin 4) (u : Fin s → D₀) =>
    distributionDerivative {i,j} (distributionMultiply (a i j) (u k)) -
      distributionMultiply (a i j) (distributionDerivative {i,j} (u k))
  have lin (k : Fin s) :
      (fun u => (B k).val u - ∑ i, ∑ j, comm k i j u) ∈ lower Ω (Fin s) :=
    (lower Ω (Fin s)).sub_mem (B k).property
      (lower_sum (fun i u => ∑ j, comm k i j u) fun i =>
        lower_sum (comm k i) fun j => lower_commutator k _ i j)
  unfold lower at lin
  simp only [AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq] at lin
  choose b c hl using lin
  have quad := fun k => (F k).property
  unfold lower at quad
  simp only [AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq] at quad
  choose d e hq using quad
  refine ⟨⟨a,b,c⟩,⟨fun k l m => e k (l,m),fun k l m => d k (l,m)⟩,
    ellipticOfPositive _ ha,fun u k => ?_⟩
  simp only [residual, InteriorLp.System.apply, weakOperator, ← hl, hq,
    Fintype.sum_prod_type,comm,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel


open MeasureTheory
open P102.U4 (testPartialWord)

/-- A weak first-order term with the sign convention of distributional divergence. -/
def flux (b : I → Fin 4 → C₀) (c : I → C₀) : lower Ω I :=
  ⟨_,lower_flux b c⟩

lemma weighted_pair (a : C₀) {u : Space 4 → ℝ} (hu : ContinuousOn u Ω)
    (φ : P201Specs.Test ℝ Ω) :
    distributionMultiply a (regularDistribution Ω u) φ =
      ∫ x in Ω, u x * (a.val x * φ x) := by
  change regularDistribution Ω u (P102.U4.testMultiplier a φ) = _
  exact P102.U4.regular_pairing 4 ℝ Ω u
    (hu.locallyIntegrableOn Ω.isOpen.measurableSet) _

lemma partial_pair (i : Fin 4) (T : D₀) (φ : P201Specs.Test ℝ Ω) :
    distributionDerivative {i} T φ = - T (testPartialWord Ω [i] φ) := by
  simp [distributionDerivative,P102.U4.distributionPartial]

lemma second_pair (i j : Fin 4) (T : D₀) (φ : P201Specs.Test ℝ Ω) :
    distributionDerivative {i,j} T φ = T (testPartialWord Ω [j,i] φ) := by
  have hm : ({i,j} : P201Specs.MultiIndex 4) = {i} + {j} := rfl
  have h : distributionDerivative {i,j} T = distributionDerivative {i} (distributionDerivative {j} T) := by
    rw [hm]
    exact P102.U4.derivative_add 4 ℝ Ω _ _ _
  rw [h,partial_pair,partial_pair,neg_neg]
  rfl

def fluxIntegral (b : I → Fin 4 → C₀) (c : I → C₀)
    (u : I → Space 4 → ℝ) (φ : P201Specs.Test ℝ Ω) :=
  ∑ l, ((∑ i, -(∫ x in Ω, u l x * ((b l i).val x * testPartialWord Ω [i] φ x))) +
    ∫ x in Ω, u l x * ((c l).val x * φ x))

lemma flux_pair (b : I → Fin 4 → C₀) (c : I → C₀)
    (u : I → Space 4 → ℝ) (hu : ∀ l, ContinuousOn (u l) Ω) (φ : P201Specs.Test ℝ Ω) :
    (flux b c).val (fun l => regularDistribution Ω (u l)) φ = fluxIntegral b c u φ := by
  simp only [flux,fluxIntegral,sum_apply,add_apply,
    partial_pair,weighted_pair _ (hu _)]

theorem weak_pair (a : Fin 4 → Fin 4 → C₀)
    (b : Fin s → Fin s → Fin 4 → C₀) (c : Fin s → Fin s → C₀)
    (d : Fin s → Fin s × Fin s → Fin 4 → C₀) (e : Fin s → Fin s × Fin s → C₀)
    (u : InteriorLp.Data 4 s) (hu : ∀ l, ContinuousOn (u l) Ω)
    (k : Fin s) (φ : P201Specs.Test ℝ Ω) :
    weakOperator a (fun l => flux (b l) (c l)) (fun l => flux (d l) (e l)) u k φ =
      -(∑ i, ∑ j, ∫ x in Ω, u k x * ((a i j).val x * testPartialWord Ω [j,i] φ x)) +
      fluxIntegral (b k) (c k) u φ -
      fluxIntegral (d k) (e k) (fun p z => u p.1 z * u p.2 z) φ := by
  simp only [weakOperator,sum_apply,neg_apply,
    add_apply,sub_apply,second_pair,
    weighted_pair _ (hu k),flux_pair _ _ u hu,
    flux_pair (d k) (e k) (fun p z => u p.1 z * u p.2 z) (fun p => (hu p.1).mul (hu p.2))]


/-- Assemble a residual directly from an integral identity on smooth inputs. -/
theorem ofTestIntegral {V : Type} (u : V → InteriorLp.Data 4 s)
    (hu : ∀ v l, ContinuousOn (u v l) Ω) (pairing : V → V → ℝ)
    (a : Fin 4 → Fin 4 → C₀)
    (ha : ∀ x ∈ Ω, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 →
      0 < ∑ i, ∑ j, (a i j).val x * ξ i * ξ j)
    (b : Fin s → Fin s → Fin 4 → C₀) (c : Fin s → Fin s → C₀)
    (d : Fin s → Fin s × Fin s → Fin 4 → C₀) (e : Fin s → Fin s × Fin s → C₀)
    (ht : ∀ k (φ : P201Specs.Test ℝ Ω), ∃ v : V, ∀ w : V,
      -(∑ i, ∑ j, ∫ x in Ω, u w k x * ((a i j).val x * testPartialWord Ω [j,i] φ x)) +
      fluxIntegral (b k) (c k) (u w) φ -
      fluxIntegral (d k) (e k) (fun p z => u w p.1 z * u w p.2 z) φ = pairing w v) :
    ∃ (L : InteriorLp.System Ω s) (Q : QuadraticSource Ω s),
      (∀ N : Domain 4, RelativelyCompactIn N Ω → ∃ lam, 0 < lam ∧ L.EllipticOn N lam) ∧
      ∀ k (φ : P201Specs.Test ℝ Ω), ∃ v : V, ∀ w : V, residual L Q (u w) k φ = pairing w v := by
  obtain ⟨L,Q,hell,he⟩ := realizeWeak a ha (fun l => flux (b l) (c l))
    (fun l => flux (d l) (e l))
  refine ⟨L,Q,hell,fun k φ => ?_⟩
  obtain ⟨v,hv⟩ := ht k φ
  exact ⟨v,fun w => by rw [he,weak_pair a b c d e _ (hu w),hv]⟩


/-- Encode the components in a fixed real basis on the whole coordinate domain. -/
theorem patchCoordinates {B : Principal M G} {V : Submodule ℝ (Loc M r 1)}
    (hV : Sections B V) (a : M) {H : Set M} (ho : IsOpen H) (hs : H ⊆ B.patch a)
    (e : ∀ x : M, Frame M x) (he : FrameOn M H e)
    (J : Space 4 ≃L[ℝ] (Fin M.dim → ℝ))
    (hin : ∀ z ∈ Ω, J z ∈ (extChartAt M.model a).target ∩
      (extChartAt M.model a).symm ⁻¹' H) :
    let C := fun (b : V) (z : Space 4) (j : Slots M r) =>
      let x := (extChartAt M.model a).symm (J z)
      part (b.val a) x (e x j.1) j.2.1 j.2.2
    ∃ (s : ℕ) (enc : (Slots M r → ℂ) →L[ℝ] (Fin s → ℝ))
      (dec : (Fin s → ℝ) →L[ℝ] (Slots M r → ℂ)),
      (∀ b z, z ∈ Ω → dec (enc (C b z)) = C b z) ∧
      (∀ v, dec v ∈ lieTuples M G) ∧ (∀ v, enc (dec v) = v) ∧
      ∀ b l, ContDiffOn ℝ ∞ (fun z => enc (C b z) l) Ω := by
  intro C
  obtain ⟨n,enc,dec,h1,h2,h3⟩ := realCoordinates M G
  refine ⟨n,enc,dec,fun b z hz => h1 _ (component_mem hV b (hs (hin z hz).2) (e _)),
    h2,h3,fun b l => ?_⟩
  have hc : ContDiffOn ℝ ∞ (C b) Ω := by
    apply contDiffOn_pi.mpr
    intro j
    have hj := (((hV _).mp b.property).1.1 a).1 H ho hs
      (fun _ x => e x j.1) (fun _ => he j.1) j.2.1 j.2.2
    have hsym : ContMDiffOn 𝓘(ℝ, Fin M.dim → ℝ) M.model ∞ (extChartAt M.model a).symm
        (extChartAt M.model a).target := contMDiffOn_extChartAt_symm a
    have hparam := hsym.comp
      J.contDiff.contDiffOn.contMDiffOn
      (show Set.MapsTo J (Ω : Set (Space 4)) (extChartAt M.model a).target
        from fun z hz => (hin z hz).1)
    exact (hj.comp hparam (fun z hz => (hin z hz).2)).contDiffOn
  exact contDiffOn_pi.mp (enc.contDiff.comp_contDiffOn hc) l


open scoped Topology
open Filter Set

/-- A compact test in the linear coordinates extends by zero across the chart
boundary. Apply also to tests multiplied by the reciprocal volume density. -/
theorem extendScalarTest (a : M) (J : Space 4 ≃L[ℝ] (Fin M.dim → ℝ))
    (hin : ∀ z ∈ Ω, J z ∈ (extChartAt M.model a).target)
    (φ : P201Specs.Test ℝ Ω) :
    let c := extChartAt M.model a
    let p := fun z => c.symm (J z)
    ∃ f : M → ℝ, ContMDiff M.model 𝓘(ℝ, ℝ) ∞ f ∧
      tsupport f ⊆ p '' tsupport φ ∧ ∀ z ∈ Ω, f (p z) = φ z := by
  classical
  intro c p
  let f : M → ℝ := fun x => if x ∈ c.source then φ (J.symm (c x)) else 0
  have hc : ContinuousOn p (tsupport φ) :=
    (continuousOn_extChartAt_symm a).comp J.continuous.continuousOn
      (fun z hz => hin z (φ.tsupport_subset hz))
  have hk : IsClosed (p '' tsupport φ) := (φ.hasCompactSupport.image_of_continuousOn hc).isClosed
  have hs : tsupport f ⊆ p '' tsupport φ := by
    apply closure_minimal _ hk
    intro x hx
    have hx' : f x ≠ 0 := hx
    by_cases h : x ∈ c.source
    · refine ⟨J.symm (c x),subset_tsupport _ ?_,?_⟩
      · change φ (J.symm (c x)) ≠ 0
        simpa [f,h] using hx'
      · simp [p,c.left_inv h]
    · simp [f,h] at hx'
  refine ⟨f,?_,hs,fun z hz => ?_⟩
  · intro x
    by_cases h : x ∈ c.source
    · have hchart : ContMDiffAt M.model 𝓘(ℝ, Fin M.dim → ℝ) ∞ c x :=
        (contMDiffOn_extChartAt (I := M.model) (x := a) (n := ∞)).contMDiffAt
          (by rw [← extChartAt_source M.model]; exact (isOpen_extChartAt_source a).mem_nhds h)
      have hg : ContDiff ℝ ∞ (fun y => φ (J.symm y)) := φ.contDiff.comp J.symm.contDiff
      apply (hg.contMDiff.contMDiffAt.comp x hchart).congr_of_eventuallyEq
      filter_upwards [(isOpen_extChartAt_source a).mem_nhds h] with y hy
      exact ite_eq_left hy
    · have hx : x ∉ tsupport f := by
        intro hx
        obtain ⟨z,hz,rfl⟩ := hs hx
        exact h (c.map_target (hin z (φ.tsupport_subset hz)))
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
  · simp [f,p,c.map_target (hin z hz),c.right_inv (hin z hz)]

open BundleConstruction C601
open scoped Matrix Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

/-- Extend a compactly cut off local form by the given gauge transitions. -/
theorem extendLocal {B : Principal M G} {a : M} {H : Set M}
    (ho : IsOpen H) (hs : H ⊆ B.patch a) {k : ℕ} (w : Form M r k)
    (hw : SmoothOnForm H w) (hl : ∀ x ∈ H, ∀ v, w x v ∈ G.lie)
    {f : M → ℝ} (hf : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ f) (hk : tsupport f ⊆ H) :
    ∃ v : forms B k, (∀ x ∈ H, v.val a x = f x • w x) ∧
      ∀ i x, x ∉ tsupport f → v.val i x = 0 := by
  classical
  let u : Loc M r k := fun i x => if x ∈ B.patch i then
    (conjMap (B.t a i x)).compAlternatingMap (f x • w x) else 0
  have hz (i x) (h : x ∉ tsupport f) : u i x = 0 := by
    apply AlternatingMap.ext
    intro t
    simp [u,image_eq_zero_of_notMem_tsupport h]
  have eq (i x) (h : x ∈ B.patch i) (v) :
      u i x v = (B.t a i x)ᴴ * (f x • w x v) * B.t a i x := by
    unfold u
    rw [ite_eq_left h]
    rfl
  have had : AdjointForm B u := by
    refine ⟨fun i => ⟨?_,?_⟩,?_⟩
    · intro U hu sub X hX l m x hx
      apply ContMDiffAt.contMDiffWithinAt
      by_cases ht : x ∈ tsupport f
      · have hN := (hu.inter ho).mem_nhds (show x ∈ U ∩ H from ⟨hx,hk ht⟩)
        have st : S x (B.t a i) := fun p q =>
          (B.smooth a i p q).contMDiffAt (mem_of_superset hN (fun y hy => ⟨hs hy.2,sub hy.1⟩))
        have sw : S x (fun y => f y • w y (fun j => X j y)) := fun p q =>
          (hf x).smul ((hw _ (hu.inter ho) inter_subset_right X
            (fun j => (hX j).mono inter_subset_left) p q).contMDiffAt hN)
        apply ((st.star.times sw).times st l m).congr_of_eventuallyEq
        filter_upwards [hu.mem_nhds hx] with y hy
        rw [eq i y (sub hy)]
        rfl
      · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds ht] with y hy
        rw [hz i y hy]
        rfl
    · intro x hx t
      by_cases ht : x ∈ tsupport f
      · rw [eq i x hx]
        exact conjugate_mem (G.lie.smul_mem _ (hl x (hk ht) t))
          (B.group a i x ⟨hs (hk ht),hx⟩)
      · rw [hz i x ht]
        exact G.lie.zero_mem
    · intro i j x hx t
      by_cases ht : x ∈ tsupport f
      · rw [eq j x hx.2,eq i x hx.1,
          ← B.cocycle a i j x ⟨⟨hs (hk ht),hx.1⟩,hx.2⟩,Matrix.conjTranspose_mul]
        simp only [mul_assoc]
      · simp [hz i x ht,hz j x ht]
  refine ⟨⟨u,had,fun i x hx => by simp [u,hx]⟩,?_,hz⟩
  intro x hx
  apply AlternatingMap.ext
  intro t
  change u a x t = _
  rw [eq a x (hs hx),B.diagonal a x (hs hx)]
  simp

/-- Scalar symbol of the weighted ASD square, without the Fourier factor i. -/
lemma squareSymbol {x : M} (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) {ξ : Cotangent M x} (hξ : ξ ≠ 0)
    (b : FormAt x (Mat r) 1) (w : Tangent M x) :
    ξ w • (-b ![sharp g x ξ]) -
      (2 : ℝ) • project g o dim x r (exteriorOne ξ b) ![sharp g x ξ,w] =
    -(ξ (sharp g x ξ) • b ![w]) := by
  have h := congrArg (fun t : FormAt x (Mat r) 1 => t ![w])
    (star_wedge_horizontal g o dim hξ b)
  change starTwo g o dim x r (exteriorOne ξ b) ![sharp g x ξ,w] = 0 at h
  change _ - (2 : ℝ) • ((2 : ℝ)⁻¹ • (exteriorOne ξ b ![sharp g x ξ,w] +
    starTwo g o dim x r (exteriorOne ξ b) ![sharp g x ξ,w])) = _
  rw [h,add_zero,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),exteriorOne_apply,smul_neg]
  change -(ξ w • b ![sharp g x ξ]) - (ξ (sharp g x ξ) • b ![w] -
    ξ w • b ![sharp g x ξ]) = _
  abel


def slot (i : Fin M.dim) : lieTuples M G →ₗ[ℝ] Mat r where
  toFun u := Matrix.of fun l m => u.val (i,l,m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma slot_mem (u : lieTuples M G) (i : Fin M.dim) : slot i u ∈ G.lie := u.property i

/-- The order of arguments makes the first slot the test. -/
def tuplePair (M : Manifold) (G : StructureGroup r) :
    LinearMap.BilinForm ℝ (lieTuples M G) :=
  LinearMap.mk₂ ℝ (fun v u => ∑ i, G.inner (slot i u) (slot i v))
    (by intros; simp [Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])
    (by intros; simp [Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])

theorem tupleDual (M : Manifold) (G : StructureGroup r)
    (l : Module.Dual ℝ (lieTuples M G)) :
    ∃ t : lieTuples M G, ∀ u : lieTuples M G,
      (∑ i, G.inner (slot i u) (slot i t)) = l u := by
  have h : Function.Injective (tuplePair M G) := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro t ht
    have hz : (∑ i, G.inner (slot i t) (slot i t)) = 0 :=
      DFunLike.congr_fun ht t
    have he (i : Fin M.dim) : slot i t = 0 := by
      by_contra hn
      have hp : 0 < ∑ j, G.inner (slot j t) (slot j t) := by
        apply Finset.sum_pos' _ ⟨i,Finset.mem_univ _,G.positive _ (slot_mem t i) hn⟩
        intro j _
        by_cases hj : slot j t = 0
        · simp [hj]
        · exact (G.positive _ (slot_mem t j) hj).le
      exact hp.ne' hz
    apply Subtype.ext
    funext ⟨i,j,k⟩
    exact congrArg (fun m : Mat r => m j k) (he i)
  obtain ⟨t,ht⟩ := ((tuplePair M G).linearEquivOfInjective h
    Subspace.dual_finrank_eq.symm).surjective l
  exact ⟨t,fun u => DFunLike.congr_fun ht u⟩

/-- Local Lie-valued one-form with prescribed entries in an orthonormal frame. -/
def frameForm (g : RiemannianMetric M) (e : ∀ x : M, Frame M x)
    (t : lieTuples M G) : Form M r 1 :=
  fun x => AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
    (∑ i, (g.g x (e x i)).smulRight (slot i t))

lemma frameForm_apply (g : RiemannianMetric M) (e : ∀ x : M, Frame M x)
    (t : lieTuples M G) (x : M) (v : Fin 1 → Tangent M x) :
    frameForm g e t x v = ∑ i, g.g x (e x i) (v 0) • slot i t := by
  change (∑ i, (g.g x (e x i)).smulRight (slot i t)) (v 0) = _
  simp only [LinearMap.sum_apply,LinearMap.smulRight_apply]

lemma frameForm_on {g : RiemannianMetric M} {e : ∀ x : M, Frame M x}
    (t : lieTuples M G) {x : M} (he : orthonormal g x (e x)) (j : Fin M.dim) :
    part (frameForm g e t) x (e x j) = slot j t := by
  simp [part,frameForm_apply,Support.HodgeSquare.on_iff.mp he,ite_smul]

lemma frameForm_smooth (g : RiemannianMetric M) {e : ∀ x : M, Frame M x}
    (t : lieTuples M G) {H : Set M} (he : FrameOn M H e) :
    SmoothOnForm H (frameForm g e t) := by
  intro U ho sub X hX p q x hx
  have h : ContMDiffAt M.model 𝓘(ℝ,Mat r) ∞
      (fun y => ∑ i, g.g y (e y i) (X 0 y) • slot i t) x :=
    ContMDiffAt.sum fun i _ =>
      ((g.smooth U ho _ _ ((he i).mono sub) (hX 0)).contMDiffAt
        (ho.mem_nhds hx)).smul contMDiffAt_const
  simp only [frameForm_apply]
  exact (matrixEntries h p q).contMDiffWithinAt


open IndexGeometry.GEO12.ASD.Obstruction.Localization

section Patch
variable {B : Principal M G} {g : RiemannianMetric M} {a : M} (d : Patch B g a)

lemma framePair (b v : forms B 1) {x : M} (hx : x ∈ d.U) :
    formPair g (fun u w => G.inner u w) (b.val x) (v.val x) x =
      ∑ i, G.inner (part (b.val a) x (d.frame x i)) (part (v.val a) x (d.frame x i)) := by
  rw [pair1_eq]
  refine (trace_pair_on G (d.onb x hx) (L (b.val x) x) (L (v.val x) x)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (w : forms B 1) : L (w.val x) x (d.frame x i) =
      (B.t a x x)ᴴ * part (w.val a) x (d.frame x i) * B.t a x x :=
    w.property.1.2 a x x ⟨d.sub hx,B.covers x⟩ _
  rw [h b,h v]
  exact G.invariant _ (B.group a x x ⟨d.sub hx,B.covers x⟩)
    _ ((b.property.1.1 a).2 x (d.sub hx) _) _ ((v.property.1.1 a).2 x (d.sub hx) _)

/-- Dual test for the encoded coordinate. The multiplier can be chosen as the
inverse chart density. The local one-form is fixed before the test is chosen. -/
theorem testSection (enc : (Entry M r → ℂ) →L[ℝ] (Fin s → ℝ)) (k : Fin s) :
    ∃ t : lieTuples M G, ∀ (χ : SmoothCoefficient ℝ d.ball.domain)
      (φ : P201Specs.Test ℝ d.ball.domain), ∃ (v : forms B 1) (f : M → ℝ),
      ContMDiff M.model 𝓘(ℝ,ℝ) ∞ f ∧ tsupport f ⊆ d.param '' tsupport φ ∧
      (∀ i x, x ∉ tsupport f → v.val i x = 0) ∧
      (∀ x ∈ d.U, v.val a x = f x • frameForm g d.frame t x) ∧
      (∀ z ∈ d.ball.domain, f (d.param z) = χ.val z * φ z) ∧
      ∀ (b : forms B 1) z, z ∈ d.ball.domain →
        formPair g (fun u w => G.inner u w) (b.val (d.param z)) (v.val (d.param z)) (d.param z) =
          enc (fun j => d.component j b z) k * (χ.val z * φ z) := by
  let l : Module.Dual ℝ (lieTuples M G) :=
    (LinearMap.proj k).comp (enc.toLinearMap.comp (lieTuples M G).subtype)
  obtain ⟨t,ht⟩ := tupleDual M G l
  refine ⟨t,fun χ φ => ?_⟩
  obtain ⟨f,hf,hk,he⟩ := extendScalarTest a d.L (fun _ hz => d.mapsTarget hz)
    (P102.U4.testMultiplier χ φ)
  have hk' : tsupport f ⊆ d.param '' tsupport φ :=
    hk.trans (Set.image_mono (show tsupport (fun z => χ.val z * φ z) ⊆ tsupport φ from
      tsupport_mul_subset_right))
  have hsub : tsupport f ⊆ d.U := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hk' hx
    exact d.inU (φ.tsupport_subset hz)
  have hm (x : M) (_ : x ∈ d.U) (u) : frameForm g d.frame t x u ∈ G.lie := by
    rw [frameForm_apply]
    exact G.lie.sum_mem fun i _ => G.lie.smul_mem _ (slot_mem t i)
  obtain ⟨v,hv,hz⟩ := extendLocal d.op d.sub _ (frameForm_smooth g t d.smooth) hm hf hsub
  refine ⟨v,f,hf,hk',hz,hv,he,?_⟩
  intro b z h
  let x := d.param z
  have hx : x ∈ d.U := d.inU h
  let u : lieTuples M G := ⟨fun j => d.component j b z,
    component_mem (sections_forms B 1) b (d.sub hx) (d.frame x)⟩
  rw [framePair d b v hx]
  have hw (i) : part (v.val a) x (d.frame x i) = f x • slot i t := by
    unfold part
    rw [hv x hx,smul_apply]
    exact congrArg (f x • ·) (frameForm_on t (d.onb x hx) i)
  change (∑ i, G.inner (slot i u) (part (v.val a) x (d.frame x i))) = l u * (χ.val z * φ z)
  simp only [hw,map_smul,smul_eq_mul,← Finset.mul_sum,ht]
  rw [mul_comm]
  exact congrArg (l u * ·) (he z h)


/-- Cotangent coordinate covectors in the chosen linear reparametrization. -/
def axis (x : M) (i : Fin 4) : Cotangent M x :=
  ((EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ).comp
    (d.L.symm.toContinuousLinearMap.comp
      (mfderiv M.model 𝓘(ℝ,Model M) (extChartAt M.model a) x))).toLinearMap

lemma axis_direction (x : M) (hx : x ∈ (extChartAt M.model a).source)
    (i : Fin 4) (u : Space 4) : axis d x i (d.direction u x) = u i := by
  have h0 : components a a ((tangentSpaceCastModel M.model a).symm (d.L u)) = d.L u := by
    unfold components
    erw [mfderiv_extChartAt_self]
    rfl
  have he : components a x (d.direction u x) = d.L u :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm.trans h0
  change d.L.symm (components a x (d.direction u x)) i = u i
  rw [he,d.L.symm_apply_apply]

lemma axis_smooth (i : Fin 4) (l : Fin M.dim) :
    ContDiffOn ℝ ∞ (fun z => axis d (d.param z) i (d.field l (d.param z))) d.ball.domain := by
  let c := extChartAt M.model a
  let f := fun x => axis d x i (d.field l x)
  have smooth : ScalarOn M d.work f := by
    intro x hx
    have hv := (d.fieldSmooth l).contMDiffAt (d.workOpen.mem_nhds hx)
    have hc : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ c x :=
      contMDiffAt_extChartAt' (by simpa only [c,extChartAt_source] using hx.2)
    have he := (contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M)
      (n := ∞)).contMDiffAt.comp x
      ((hc.contMDiffAt_tangentMap (X := (⟨x,d.field l x⟩ : TangentBundle M.model M))
        (m := ∞) (by simp)).comp x hv)
    exact (((EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ).comp
      d.L.symm.toContinuousLinearMap).contDiff.contDiffAt.comp_contMDiffAt he).contMDiffWithinAt
  have hsym : ContMDiffOn 𝓘(ℝ,Model M) M.model ∞ c.symm c.target :=
    contMDiffOn_extChartAt_symm a
  exact (smooth.comp (hsym.comp d.L.contDiff.contDiffOn.contMDiffOn
    (show MapsTo d.L (d.ball.domain : Set (Space 4)) c.target from fun _ h => d.mapsTarget h))
    (fun _ h => ⟨d.inU h,c.map_target (d.mapsTarget h)⟩)).contDiffOn

def cometric (i j : Fin 4) : SmoothCoefficient ℝ d.ball.domain :=
  ⟨fun z => ∑ l, axis d (d.param z) i (d.field l (d.param z)) *
    axis d (d.param z) j (d.field l (d.param z)),
    ContDiffOn.sum fun l _ => (axis_smooth d i l).mul (axis_smooth d j l)⟩

lemma cometric_eq (i j : Fin 4) {z : Space 4} (hz : z ∈ d.ball.domain) :
    (cometric d i j).val z =
      axis d (d.param z) i (sharp g (d.param z) (axis d (d.param z) j)) := by
  let x := d.param z
  let v := sharp g x (axis d x j)
  have he := congrArg (axis d x i) ((d.frame x).sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul,Support.HodgeSquare.coord (d.onb x (d.inU hz))] at he
  refine Eq.trans ?_ he
  change (∑ l, axis d x i (d.frame x l) * axis d x j (d.frame x l)) = _
  apply Finset.sum_congr rfl
  intro l _
  rw [g.symm x _ v,show g.g x v = axis d x j from sharp_eq g _,mul_comm]

lemma cometric_pos (z : Space 4) (hz : z ∈ d.ball.domain)
    (ξ : Fin 4 → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, (cometric d i j).val z * ξ i * ξ j := by
  let x := d.param z
  let η : Cotangent M x := ∑ i, ξ i • axis d x i
  have hn : η ≠ 0 := by
    intro he
    apply hξ
    funext i
    have hx : x ∈ (extChartAt M.model a).source :=
      (extChartAt M.model a).map_target (d.mapsTarget hz)
    have hh := DFunLike.congr_fun he (d.direction (EuclideanSpace.single i 1) x)
    simpa [η,LinearMap.sum_apply,axis_direction d x hx] using hh
  have hv : sharp g x η = ∑ i, ξ i • sharp g x (axis d x i) := by
    apply (d.frame x).ext_elem_iff.mpr
    intro i
    rw [Support.HodgeSquare.coord (d.onb x (d.inU hz)),
      Support.HodgeSquare.coord (d.onb x (d.inU hz))]
    rw [g.symm,sharp_eq,g.symm]
    simp [η,LinearMap.sum_apply,sharp_eq]
  have hp := sharp_positive g hn
  rw [hv] at hp
  simp only [η,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_sum,map_smul,
    Finset.mul_sum] at hp
  rw [Finset.sum_comm] at hp
  simp only [cometric_eq d _ _ hz]
  convert hp using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp [x]
  ring


open private density from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDVolume
open scoped NNReal ENNReal
local instance manifoldMeas (M : Manifold) : MeasurableSpace M := borel M
local instance manifoldBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

/-- Riemannian volume in the Euclidean variables of the patch. The Haar
factor accounts for the choice of the continuous linear equivalence. -/
theorem volumeCoordinates (hc : Closed M) :
    ∃ ρ : SmoothCoefficient ℝ d.ball.domain, (∀ z ∈ d.ball.domain, 0 < ρ.val z) ∧
      ∀ (P : ChartPartition M) (f : M → ℝ), Continuous f →
        (∀ x, x ∉ d.region → f x = 0) →
        Gauge.integral g P f = ∫ z in d.ball.domain, ρ.val z * f (d.param z) := by
  obtain ⟨v⟩ := volumeExists hc g
  let E := extChartAt M.model a
  let S := d.L.symm ⁻¹' (d.ball.domain : Set (Space 4))
  let m := (volume : Measure (Model M)).restrict S
  let μ := (volume : Measure (Space 4)).map d.L
  let c := μ.addHaarScalarFactor volume
  have cpos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  have cp : 0 < (c : ℝ) := by exact_mod_cast cpos
  have hs : MeasurableSet S := (d.ball.domain.isOpen.preimage d.L.symm.continuous).measurableSet
  have st : S ⊆ E.target := by
    intro y hy
    have h := d.mapsTarget (show d.L.symm y ∈ d.ball.domain from hy)
    rwa [d.L.apply_symm_apply] at h
  have haar : d.ν.map d.L = c • m := by
    have eq := congrArg (fun ν => Measure.restrict ν S)
      (Measure.isAddLeftInvariant_eq_smul μ volume)
    dsimp only [μ] at eq
    rw [Measure.restrict_map d.L.continuous.measurable hs,
      show d.L ⁻¹' S = (d.ball.domain : Set (Space 4)) by ext; simp [S],
      Measure.restrict_smul] at eq
    exact eq
  let w := fun y => Sobolev.rho (density g) a (E.symm y)
  have pw : ∀ y ∈ S, 0 < w y :=
    fun _ h => Sobolev.Scale.rho_pos (density g) a (E.map_target (st h))
  have hw : ContDiffOn ℝ ∞ w S := by
    have hsym : ContMDiffOn 𝓘(ℝ,Model M) M.model ∞ E.symm E.target :=
      contMDiffOn_extChartAt_symm a
    exact ((Sobolev.Scale.rho_smooth (density g) a).comp (hsym.mono st)
      (fun _ h => E.map_target (st h))).contDiffOn
  have sub : MapsTo d.L (d.ball.domain : Set (Space 4)) S := by
    intro z hz
    simpa [S] using hz
  refine ⟨⟨fun z => (c : ℝ)⁻¹ * w (d.L z),
    contDiffOn_const.mul (hw.comp d.L.contDiff.contDiffOn sub)⟩,
    fun z hz => mul_pos (inv_pos.mpr cp) (pw _ (sub hz)),?_⟩
  intro P f hf hz
  have he : AEMeasurable E (v.μ.restrict E.source) :=
    (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
  have hr : AEMeasurable E (v.μ.restrict d.region) :=
    he.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hn : (v.μ.restrict d.region).map E = m.withDensity (fun y => ENNReal.ofReal (w y)) := by
    have eq := congrArg (fun ν => Measure.restrict ν S) (v.chart a)
    change ((v.μ.restrict E.source).map E).restrict S =
      ((volume.restrict E.target).withDensity (fun z => ENNReal.ofReal (w z))).restrict S at eq
    rw [Measure.restrict_map_of_aemeasurable he hs,
      Measure.restrict_restrict' (isOpen_extChartAt_source a).measurableSet,
      inter_comm,restrict_withDensity hs,Measure.restrict_restrict_of_subset st] at eq
    exact eq
  have hw' : AEMeasurable w m := hw.continuousOn.aemeasurable hs
  have hf' : AEMeasurable (fun y => f (E.symm y)) m :=
    (hf.comp_continuousOn ((continuousOn_extChartAt_symm a).mono st)).aemeasurable hs
  have hfm : AEStronglyMeasurable (fun y => f (E.symm y)) ((v.μ.restrict d.region).map E) := by
    rw [hn]
    exact hf'.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  let h := fun y => (c : ℝ)⁻¹ * w y * f (E.symm y)
  have hhm : AEStronglyMeasurable h (d.ν.map d.L) := by
    rw [haar]
    exact ((aemeasurable_const.mul hw').mul hf').aestronglyMeasurable.smul_measure c
  rw [v.integrate P f hf,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ = ∫ y, f (E.symm y) ∂(v.μ.restrict d.region).map E := by
      rw [integral_map hr hfm]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem d.regionOpen.measurableSet] with x hx
      simp only [E.left_inv hx.1]
    _ = ∫ y, h y ∂d.ν.map d.L := by
      rw [hn,integral_withDensity_eq_integral_toReal_smul₀ hw'.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),haar,integral_smul_nnreal_measure,
        NNReal.smul_def,← integral_smul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hs] with y hy
      simp only [h,smul_eq_mul,ENNReal.toReal_ofReal (pw y hy).le]
      field_simp
    _ = _ := integral_map d.L.continuous.aemeasurable hhm


lemma image_region {z : Space 4} (hz : z ∈ d.ball.domain) : d.param z ∈ d.region := by
  let E := extChartAt M.model a
  refine ⟨E.map_target (d.mapsTarget hz),?_⟩
  change d.L.symm (E (E.symm (d.L z))) ∈ d.ball.domain
  rw [E.right_inv (d.mapsTarget hz),d.L.symm_apply_apply]
  exact hz

theorem normalizedTests (hc : Closed M)
    (enc : (Entry M r → ℂ) →L[ℝ] (Fin s → ℝ)) :
    ∃ χ : SmoothCoefficient ℝ d.ball.domain, (∀ z ∈ d.ball.domain, 0 < χ.val z) ∧
      ∀ k, ∃ t : lieTuples M G, ∀ φ : P201Specs.Test ℝ d.ball.domain,
      ∃ (v : forms B 1) (f : M → ℝ),
      ContMDiff M.model 𝓘(ℝ,ℝ) ∞ f ∧ tsupport f ⊆ d.param '' tsupport φ ∧
      (∀ i x, x ∉ tsupport f → v.val i x = 0) ∧
      (∀ x ∈ d.U, v.val a x = f x • frameForm g d.frame t x) ∧
      (∀ z ∈ d.ball.domain, f (d.param z) = χ.val z * φ z) ∧
      ∀ (P : ChartPartition M) (b : forms B 1),
        pair g G P b.val v.val =
          ∫ z in d.ball.domain, enc (fun j => d.component j b z) k * φ z := by
  obtain ⟨ρ,hp,hρ⟩ := volumeCoordinates d hc
  let χ : SmoothCoefficient ℝ d.ball.domain :=
    ⟨fun z => (ρ.val z)⁻¹,ρ.property.inv fun z hz => (hp z hz).ne'⟩
  refine ⟨χ,fun z hz => inv_pos.mpr (hp z hz),fun k => ?_⟩
  obtain ⟨t,ht⟩ := testSection d enc k
  refine ⟨t,fun φ => ?_⟩
  obtain ⟨v,f,hf,hs,hz,hv,he,hw⟩ := ht χ φ
  refine ⟨v,f,hf,hs,hz,hv,he,fun P b => ?_⟩
  unfold pair
  rw [hρ P _ (contMDiffOn_univ.mp (pair1_smooth g b v)).continuous]
  · apply setIntegral_congr_fun d.ball.domain.isOpen.measurableSet
    intro z h
    dsimp only
    rw [hw b z h]
    have hn := (hp z h).ne'
    dsimp [χ]
    field_simp
  · intro x hx
    have h : x ∉ tsupport f := by
      intro hh
      obtain ⟨z,hz',rfl⟩ := hs hh
      exact hx (image_region d (φ.tsupport_subset hz'))
    simp [formPair,hz x x h]

end Patch

section Pairing
attribute [local instance] manifoldMeas manifoldBorel
variable {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M}
  {dim : M.dim = 4} {A : Loc M r 1}

lemma pairFlip (g : RiemannianMetric M) (P : ChartPartition M) {k : ℕ}
    (u w : forms B k) : pair g G P u.val w.val = pair g G P w.val u.val := by
  unfold pair
  apply congrArg (Gauge.integral g P)
  funext x
  have ht : (gram g x (basis x))⁻¹ᵀ = (gram g x (basis x))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    exact g.symm x _ _
  unfold formPair
  dsimp only
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun l _ =>
    congrArg (fun H : Matrix (Fin M.dim) (Fin M.dim) ℝ => H (i l) (j l)) ht)
    (G.symm _ ((u.property.1.1 x).2 x (B.covers x) _) _
      ((w.property.1.1 x).2 x (B.covers x) _))

lemma pairLinear (hc : Closed M) (g : RiemannianMetric M) (P : ChartPartition M)
    (b u w : forms B 1) (c : ℝ) :
    pair g G P b.val (u + c • w).val =
      pair g G P b.val u.val + c * pair g G P b.val w.val := by
  let := hc.1
  obtain ⟨μ⟩ := volumeExists hc g
  let F := fun (v : forms B 1) x => formPair g (fun p q => G.inner p q) (b.val x) (v.val x) x
  have ct (v) : Continuous (F v) := (contMDiffOn_univ.mp (pair1_smooth g b v)).continuous
  have hi (v) : Integrable (F v) μ.μ := (ct v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have he (v) : pair g G P b.val v.val = ∫ x, F v x ∂μ.μ := μ.integrate P _ (ct v)
  rw [he,he,he,← integral_const_mul,← integral_add (hi u) ((hi w).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F,formPair,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
    add_apply,smul_apply,map_add,map_smul,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Equality of the tested squares only needs the adjoint identities.
The adjoints need not be identified as linear maps. -/
lemma canonicalPairing (hc : Closed M) (h : AntiSelfDual B g o dim A)
    (P : ChartPartition M) (S : forms B 1 →ₗ[ℝ] forms B 0)
    (Q : plusForms B g o dim →ₗ[ℝ] forms B 1)
    (hS : ∀ u b, pair g G P (grad h.1 u).val b.val = pair g G P u.val (S b).val)
    (hQ : ∀ b z, pair g G P (dPlus g o dim h.1 b).val z.val = pair g G P b.val (Q z).val)
    (b v : forms B 1) :
    pair g G P b.val (grad h.1 (S v) + (2 : ℝ) • Q (dPlus g o dim h.1 v)).val =
    pair g G P b.val (grad h.1 (codiff g h.1 v) +
      (2 : ℝ) • plusAdjoint g o dim h.1 (dPlus g o dim h.1 v)).val := by
  have eq (u : forms B 0) : pair g G P u.val (S v).val =
      pair g G P u.val (codiff g h.1 v).val :=
    (hS u v).symm.trans (grad_adjoint hc g h.1 P u v)
  rw [pairLinear hc,pairLinear hc,← hQ,dPlus_adjoint g hc o dim h.1 P,
    pairFlip g P b (grad h.1 (S v)),grad_adjoint hc g h.1 P,
    pairFlip g P (S v),eq,pairFlip g P (codiff g h.1 b),← grad_adjoint hc g h.1 P,
    pairFlip g P (grad h.1 (codiff g h.1 v))]


def asdSectionResidual (h : AntiSelfDual B g o dim A) (Z : forms B 1 → plusForms B g o dim)
    (b : forms B 1) : forms B 1 :=
  grad h.1 (codiff g h.1 b) + (2 : ℝ) • plusAdjoint g o dim h.1 (dPlus g o dim h.1 b) +
    (2 : ℝ) • plusAdjoint g o dim h.1 (Z b)

lemma moveSquare (hc : Closed M) (h : AntiSelfDual B g o dim A)
    (P : ChartPartition M) (Z : forms B 1 → plusForms B g o dim)
    (b v : forms B 1) :
    pair g G P (asdSectionResidual h Z b).val v.val =
    pair g G P b.val (grad h.1 (codiff g h.1 v) +
      (2 : ℝ) • plusAdjoint g o dim h.1 (dPlus g o dim h.1 v)).val +
      2 * pair g G P (Z b).val (dPlus g o dim h.1 v).val := by
  have sym (w z : plusForms B g o dim) : pair g G P w.val z.val = pair g G P z.val w.val :=
    pairFlip g P (⟨w.val,w.property.1⟩ : forms B 2) ⟨z.val,z.property.1⟩
  rw [pairFlip g P (asdSectionResidual h Z b),asdSectionResidual,pairLinear hc,pairLinear hc,pairLinear hc,
    ← dPlus_adjoint g hc o dim h.1 P,← dPlus_adjoint g hc o dim h.1 P,
    ← dPlus_adjoint g hc o dim h.1 P,sym (dPlus g o dim h.1 v) (Z b),
    sym (dPlus g o dim h.1 v) (dPlus g o dim h.1 b),
    pairFlip g P v (grad h.1 _),pairFlip g P b (grad h.1 _),
    grad_adjoint hc g h.1 P,grad_adjoint hc g h.1 P,pairFlip g P (codiff g h.1 b)]

lemma uniqueD (h : AntiSelfDual B g o dim A) (D : forms B 0 →ₗ[ℝ] forms B 1)
    (hd : ∀ u a x, x ∈ B.patch a → ∀ v, (D u).val a x v = dA (A a) (u.val a) x v) :
    D = grad h.1 := by
  apply LinearMap.ext
  intro u
  exact sections_ext fun a x hx v => (hd u a x hx v).trans (grad_formula h.1 u a x hx v).symm

lemma uniqueT (h : AntiSelfDual B g o dim A) (T : forms B 1 →ₗ[ℝ] plusForms B g o dim)
    (ht : ∀ b a x, x ∈ B.patch a → ∃ z m, Split g o dim x z ((T b).val a x) m ∧
      ∀ v, z v = dA (A a) (b.val a) x v) : T = dPlus g o dim h.1 := by
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ B.patch i
  · obtain ⟨z,m,⟨s,hs,ea,_⟩,e⟩ := ht b i x hx
    obtain ⟨w,n,⟨t,ht',eb,_⟩,e'⟩ := dPlus_formula g o dim h.1 b i x hx
    have eq : w = z := AlternatingMap.ext fun v => (e' v).trans (e v).symm
    subst w
    rw [Support.HodgeSquare.uniqueStar o _ z hs ht'] at ea
    exact ea.trans eb.symm
  · exact ((T b).property.1.2 i x hx).trans ((dPlus g o dim h.1 b).property.1.2 i x hx).symm

end Pairing

section ClassicalResidual

/-- A distribution with a smooth ambient representative on the open ball. -/
structure SmoothRep (T : P201Specs.Distribution ℝ Ω) (f : Space 4 → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f Ω
  eq : T = regularDistribution Ω f

namespace SmoothRep
variable {T R : P201Specs.Distribution ℝ Ω} {f g : Space 4 → ℝ}

lemma localInt (h : SmoothRep T f) : LocallyIntegrableOn f Ω volume :=
  h.smooth.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet

lemma sub (h : SmoothRep T f) (k : SmoothRep R g) : SmoothRep (T - R) (f - g) :=
  ⟨h.smooth.sub k.smooth,by
    rw [h.eq,k.eq]
    exact (P201.Heat.regularDistribution_sub h.localInt k.localInt).symm⟩

lemma neg (h : SmoothRep T f) : SmoothRep (-T) (-f) := by
  have z : SmoothRep (0 : P201Specs.Distribution ℝ Ω) 0 := by
    refine ⟨contDiffOn_const,?_⟩
    ext φ
    change (0 : ℝ) = P102.U4.regularDistribution Ω (fun _ => (0 : ℝ)) φ
    rw [P102.U4.regular_pairing 4 ℝ Ω _ locallyIntegrableOn_zero]
    simp
  simpa using z.sub h

lemma add (h : SmoothRep T f) (k : SmoothRep R g) : SmoothRep (T + R) (f + g) := by
  simpa only [sub_neg_eq_add] using h.sub k.neg

lemma sum {I : Type} [Fintype I] {T : I → P201Specs.Distribution ℝ Ω} {f : I → Space 4 → ℝ}
    (h : ∀ i, SmoothRep (T i) (f i)) : SmoothRep (∑ i, T i) (∑ i, f i) := by
  refine ⟨?_,?_⟩
  · simpa only [← Finset.sum_apply] using
      (ContDiffOn.sum (s := Finset.univ) fun i _ => (h i).smooth)
  · exact (Finset.sum_congr rfl fun i _ => (h i).eq).trans
      (P201.Heat.regularDistribution_sum Finset.univ f (fun i _ => (h i).localInt)).symm

lemma mult (a : SmoothCoefficient ℝ Ω) (h : SmoothRep T f) :
    SmoothRep (distributionMultiply a T) (a.val * f) := by
  have hs := a.property.mul h.smooth
  refine ⟨hs,?_⟩
  rw [h.eq]
  ext φ
  rw [weighted_pair a h.smooth.continuousOn]
  refine Eq.trans ?_ (P102.U4.regular_pairing 4 ℝ Ω (fun x => a.val x * f x)
    (hs.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) φ).symm
  simp only [mul_assoc,mul_left_comm]

lemma diff (α : P201Specs.MultiIndex 4) (h : SmoothRep T f) :
    SmoothRep (distributionDerivative α T) (P102.U4.multiPartial f α) := by
  refine ⟨P201.Heat.smooth_multiPartial h.smooth α,?_⟩
  rw [h.eq]
  exact P102.U4.derivative_classicalCompatibility 4 ℝ Ω α f (h.smooth.of_le (by simp))

end SmoothRep

def classicalResidual (L : InteriorLp.System Ω s) (F : QuadraticSource Ω s)
    (u : InteriorLp.Data 4 s) (k : Fin s) : Space 4 → ℝ :=
  -(∑ i, ∑ j, (L.a i j).val * P102.U4.multiPartial (u k) {i,j}) +
    (∑ l, ((∑ i, (L.b k l i).val * P102.U4.multiPartial (u l) {i}) + (L.c k l).val * u l)) -
    (∑ l, ∑ m, (F.c k l m).val * (u l * u m)) -
    ∑ l, ∑ m, ∑ i, (F.d k l m i).val * P102.U4.multiPartial (u l * u m) {i}

theorem residual_smooth (L : InteriorLp.System Ω s) (F : QuadraticSource Ω s)
    (u : InteriorLp.Data 4 s) (hu : ∀ l, ContDiffOn ℝ ∞ (u l) Ω) (k : Fin s) :
    SmoothRep (residual L F u k) (classicalResidual L F u k) := by
  have h (l) : SmoothRep (regularDistribution Ω (u l)) (u l) := ⟨hu l,rfl⟩
  have p (l m) : SmoothRep (regularDistribution Ω (fun z => u l z * u m z)) (u l * u m) :=
    ⟨(hu l).mul (hu m),rfl⟩
  unfold residual InteriorLp.System.apply classicalResidual
  refine SmoothRep.sub (SmoothRep.sub (SmoothRep.add (SmoothRep.neg ?_) ?_) ?_) ?_
  · exact SmoothRep.sum fun i => SmoothRep.sum fun j =>
      SmoothRep.mult (L.a i j) ((h k).diff {i,j})
  · exact SmoothRep.sum fun l => (SmoothRep.sum fun i =>
      SmoothRep.mult (L.b k l i) ((h l).diff {i})).add (SmoothRep.mult (L.c k l) (h l))
  · exact SmoothRep.sum fun l => SmoothRep.sum fun m =>
      SmoothRep.mult (F.c k l m) (p l m)
  · exact SmoothRep.sum fun l => SmoothRep.sum fun m => SmoothRep.sum fun i =>
      SmoothRep.mult (F.d k l m i) ((p l m).diff {i})

end ClassicalResidual

section Reduction

variable {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M}
  {dim : M.dim = 4} {A : Loc M r 1} {a : M}

def dataOn (d : Patch B g a) (enc : (Entry M r → ℂ) →L[ℝ] (Fin s → ℝ))
    (b : forms B 1) : InteriorLp.Data 4 s :=
  fun l z => enc (fun j => d.component j b z) l

def LocalExpansion : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M}
    {dim : M.dim = 4} {A : Loc M r 1} (h : AntiSelfDual B g o dim A)
    {a : M} (d : Patch B g a) (Z : forms B 1 → plusForms B g o dim),
    (∀ b i x, x ∈ B.patch i → ∃ f m, Split g o dim x f ((Z b).val i x) m ∧
      ∀ v, f v = wedge (b.val i) (b.val i) x v) →
    ∀ {s : ℕ} (enc : (Entry M r → ℂ) →L[ℝ] (Fin s → ℝ))
      (dec : (Fin s → ℝ) →L[ℝ] (Entry M r → ℂ)),
    (∀ b z, z ∈ d.ball.domain →
      dec (enc (fun j => d.component j b z)) = (fun j => d.component j b z)) →
    (∀ v, dec v ∈ lieTuples M G) → (∀ v, enc (dec v) = v) →
    ∃ (L : InteriorLp.System d.ball.domain s) (F : QuadraticSource d.ball.domain s),
      L.a = cometric d ∧ ∀ b k, EqOn (classicalResidual L F (dataOn d enc b) k)
        (dataOn d enc (asdSectionResidual h Z b) k) d.ball.domain

/-- Only a pointwise calculation with smooth forms remains. -/
theorem ofLocalExpansion (hex : LocalExpansion) : Spec.coordinateResidual := by
  intro M hc r G B g o dim A h U V W D T S Q hU hV hW hd ht had P a H ho hs e he hon J R hR c y hin Ω hΩ Z hZ
  have eu : U = forms B 0 :=
    SetLike.ext fun u => (hU u).trans (sections_forms B 0 u).symm
  have ev : V = forms B 1 :=
    SetLike.ext fun v => (hV v).trans (sections_forms B 1 v).symm
  have ew : W = plusForms B g o dim :=
    SetLike.ext fun w => (hW w).trans (sections_plus B g o dim w).symm
  subst U V W
  have ed := uniqueD h D hd
  have et := uniqueT h T ht
  subst D T
  let d : Patch B g a := ⟨H,ho,hs,e,he,hon,J,R,hR,hin⟩
  have eΩ : Ω = d.ball.domain := SetLike.coe_injective hΩ
  subst Ω
  obtain ⟨s,enc,dec,hdec,hmem,henc,hsmooth⟩ :=
    patchCoordinates (Ω := d.ball.domain) (sections_forms B 1) a ho hs e he J
      (fun _ hz => ⟨d.mapsTarget hz,d.inU hz⟩)
  obtain ⟨L,F,ha,hL⟩ := hex hc h d Z hZ enc dec hdec hmem henc
  refine ⟨s,enc,dec,L,F,ellipticOfPositive L (by rw [ha]; exact cometric_pos d),hdec,?_⟩
  intro k φ
  obtain ⟨χ,_,hχ⟩ := normalizedTests d hc enc
  obtain ⟨t,htest⟩ := hχ k
  obtain ⟨v,_,_,_,_,_,_,hv⟩ := htest φ
  refine ⟨v,fun b => ?_⟩
  change residual L F (dataOn d enc b) k φ = _
  rw [canonicalPairing hc h P S Q (had P).1 (had P).2 b v,← moveSquare hc h P Z b v,
    hv P (asdSectionResidual h Z b)]
  have rep := residual_smooth L F (dataOn d enc b) (hsmooth b) k
  rw [rep.eq,P102.U4.regular_pairing 4 ℝ d.ball.domain _ rep.localInt]
  exact setIntegral_congr_fun d.ball.domain.isOpen.measurableSet
    fun z hz => congrArg (· * φ z) (hL b k hz)

end Reduction

section Generators
variable {B : Principal M G} {g : RiemannianMetric M} {a : M} (d : Patch B g a)

/-- A single cutoff works simultaneously for the moving frame and all local
scalar coefficients, even as test supports approach the boundary of the ball. -/
lemma patchCutoff (hc : Closed M) :
    ∃ f : M → ℝ, ContMDiff M.model 𝓘(ℝ,ℝ) ∞ f ∧ tsupport f ⊆ d.work ∧
      ∀ z ∈ d.ball.domain, f (d.param z) = 1 := by
  let := hc.1
  obtain ⟨U,ho,hs,hu⟩ := normal_exists_closure_subset d.baseCompact.isClosed d.workOpen d.baseSub
  obtain ⟨f,hf,_,hk,he⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := M.model) (n := ⊤) ho d.baseCompact.isClosed hs
  exact ⟨f,hf,by rwa [tsupport,hk],fun z hz =>
    (he _).mp ⟨z,Metric.ball_subset_closedBall hz,rfl⟩⟩

lemma patchExtend (hc : Closed M) {f : M → ℝ} (hf : ScalarOn M d.work f) :
    ∃ u : M → ℝ, ScalarOn M univ u ∧ ∀ z ∈ d.ball.domain, u (d.param z) = f (d.param z) := by
  obtain ⟨χ,hχ,hk,h1⟩ := patchCutoff d hc
  refine ⟨fun x => χ x * f x,?_,fun z hz => by dsimp only; rw [h1 z hz,one_mul]⟩
  intro x _
  apply ContMDiffAt.contMDiffWithinAt
  by_cases h : x ∈ tsupport χ
  · exact (hχ x).mul (hf.contMDiffAt (d.workOpen.mem_nhds (hk h)))
  apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with y hy
  rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]

lemma patchFrame (hc : Closed M) (t : lieTuples M G) :
    ∃ w : forms B 1, ∀ z ∈ d.ball.domain, ∀ j, d.component j w z = t.val j := by
  obtain ⟨χ,hχ,hk,h1⟩ := patchCutoff d hc
  have hm (x : M) (_ : x ∈ d.U) (u) : frameForm g d.frame t x u ∈ G.lie := by
    rw [frameForm_apply]
    exact G.lie.sum_mem fun i _ => G.lie.smul_mem _ (slot_mem t i)
  obtain ⟨w,hw,_⟩ := extendLocal d.op d.sub _ (frameForm_smooth g t d.smooth)
    hm hχ (hk.trans inter_subset_left)
  refine ⟨w,fun z hz j => ?_⟩
  have h := hw _ (d.inU hz)
  rw [h1 z hz,one_smul] at h
  change w.val a (d.param z) (fun _ => d.frame (d.param z) j.1) j.2.1 j.2.2 = _
  rw [h]
  exact congrArg (fun A : Mat r => A j.2.1 j.2.2) (frameForm_on t (d.onb _ (d.inU hz)) j.1)

lemma patchScalar (hc : Closed M) (enc : (Entry M r → ℂ) →L[ℝ] (Fin s → ℝ))
    (b : forms B 1) (l : Fin s) :
    ∃ f : M → ℝ, ScalarOn M univ f ∧ ∀ z ∈ d.ball.domain, f (d.param z) = dataOn d enc b l z := by
  let C := fun (x : M) (j : Entry M r) => part (b.val a) x (d.frame x j.1) j.2.1 j.2.2
  have h : ScalarOn M d.work (fun x => enc (C x) l) := by
    intro x hx
    have he : ContMDiffAt M.model 𝓘(ℝ,Entry M r → ℂ) ∞ C x :=
      contMDiffAt_pi_module_iff.mpr fun j =>
        ((b.property.1.1 a).1 d.U d.op d.sub (fun _ y => d.frame y j.1)
          (fun _ => d.smooth j.1) j.2.1 j.2.2).contMDiffAt (d.op.mem_nhds hx.1)
    exact (((ContinuousLinearMap.proj l : (Fin s → ℝ) →L[ℝ] ℝ).comp enc).contDiff.contDiffAt.comp_contMDiffAt he).contMDiffWithinAt
  exact patchExtend d hc h

def timesForm {k : ℕ} (f : M → ℝ) (hf : ScalarOn M univ f) (w : forms B k) :
    forms B k := ⟨_,stable (sections_forms B k) f hf w⟩

lemma generators (hc : Closed M) (enc : (Entry M r → ℂ) →L[ℝ] (Fin s → ℝ))
    (dec : (Fin s → ℝ) →L[ℝ] (Entry M r → ℂ))
    (hd : ∀ b z, z ∈ d.ball.domain →
      dec (enc (fun j => d.component j b z)) = (fun j => d.component j b z))
    (hm : ∀ v, dec v ∈ lieTuples M G) (he : ∀ v, enc (dec v) = v) :
    ∃ w : Fin s → forms B 1,
      (∀ i z, z ∈ d.ball.domain → ∀ k, dataOn d enc (w i) k z = (Pi.single i 1 : Fin s → ℝ) k) ∧
      ∀ b, ∃ (f : Fin s → M → ℝ) (hf : ∀ i, ScalarOn M univ (f i)),
        (∀ i z, z ∈ d.ball.domain → f i (d.param z) = dataOn d enc b i z) ∧
        ∀ z ∈ d.ball.domain, b.val a (d.param z) =
          (∑ i, timesForm (f i) (hf i) (w i)).val a (d.param z) := by
  choose w hw using fun i : Fin s => patchFrame d hc ⟨_,hm (Pi.single i 1)⟩
  have ew (i z) (hz : z ∈ d.ball.domain) :
      (fun j => d.component j (w i) z) = dec (Pi.single i 1) := funext (hw i z hz)
  refine ⟨w,fun i z hz k => ?_,fun b => ?_⟩
  · unfold dataOn
    rw [ew i z hz,he]
  choose f hf hval using fun i => patchScalar d hc enc b i
  refine ⟨f,hf,hval,fun z hz => ?_⟩
  let u := fun i => dataOn d enc b i z
  have eu : ∑ i, u i • Pi.single i (1 : ℝ) = u := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have es : (fun j => d.component j b z) =
      ∑ i, f i (d.param z) • (fun j => d.component j (w i) z) := by
    calc
      _ = dec u := (hd b z hz).symm
      _ = dec (∑ i, u i • Pi.single i (1 : ℝ)) := congrArg dec eu.symm
      _ = _ := by simp only [map_sum,map_smul,ew _ _ hz,hval _ z hz,u]
  apply (d.frame (d.param z)).ext_alternating
  intro t _
  have heq : (fun i => d.frame (d.param z) (t i)) = (fun _ : Fin 1 => d.frame (d.param z) (t 0)) := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [heq]
  ext l m
  have hh := congrFun es (t 0,l,m)
  rw [Finset.sum_apply] at hh
  simp only [Submodule.coe_sum,Finset.sum_apply,sum_apply,Matrix.sum_apply,
    timesForm,smul_apply,Matrix.smul_apply]
  exact hh

end Generators

section Symbols

variable {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M}
  {dim : M.dim = 4} {A : Loc M r 1} {x : M} {ξ : Cotangent M x} {φ : M → ℝ}

lemma adjointTwo_test {U : Set M} (op : IsOpen U) (hx : x ∈ U)
    (g : RiemannianMetric M) (A : Form M r 1) (b : Form M r 2) (s : SmoothOnForm U b)
    (h : ASD.Test ξ φ) (w : Tangent M x) :
    adjointTwo g A (fun y => φ y • b y) x w = -b x ![sharp g x ξ,w] := by
  have aux (u v : Tangent M x) :
      covTwo g A (fun y => φ y • b y) x (Geometry.extend x u) (Geometry.extend x w)
        (Geometry.extend x v) = ξ v • evalFirst (b x) w u := by
    have ht := dir_test h (evTwoS op s hx (extVF u) (extVF w)) (Geometry.extend x v)
    rw [covTwo_eval,covMat]
    simp only [smul_apply]
    change dir (Geometry.extend x v) (φ • (fun y => b y ![Geometry.extend x u y,
      Geometry.extend x w y])) x + _ - _ - _ = _
    rw [ht]
    simp only [h.2.1,ext_self,zero_smul,mul_zero,zero_mul,sub_zero,add_zero]
    rfl
  rw [← twoTrace_adjointTwo]
  change _ = -(evalFirst (b x) w (sharp g x ξ))
  simp only [twoTrace,negativeTrace,aux,sharp,map_sum,map_smul,smul_smul]

def timesPlus (f : M → ℝ) (hf : ScalarOn M univ f) (w : plusForms B g o dim) :
    plusForms B g o dim := ⟨_,stablePlus (sections_plus B g o dim) f hf w⟩

lemma dPlus_test (h : AntiSelfDual B g o dim A) {a : M} (hx : x ∈ B.patch a)
    (b : forms B 1) (ht : ASD.Test ξ φ) :
    (dPlus g o dim h.1 (timesForm φ ht.1 b)).val a x =
      project g o dim x r (exteriorOne ξ (b.val a x)) := by
  obtain ⟨z,m,⟨t,hs,he,_⟩,hz⟩ := dPlus_formula g o dim h.1 (timesForm φ ht.1 b) a x hx
  have eq : z = exteriorOne ξ (b.val a x) :=
    AlternatingMap.ext fun v => (hz v).trans
      (second_test (B.opened a) hx (b.property.1.1 a).1 ht (A a) v)
  subst z
  rw [Support.HodgeSquare.uniqueStar o _ _ hs (star_spec g o dim _)] at he
  exact he

lemma plusAdjoint_test (h : AntiSelfDual B g o dim A) {a : M} (hx : x ∈ B.patch a)
    (b : plusForms B g o dim) (ht : ASD.Test ξ φ) (w : Tangent M x) :
    part ((plusAdjoint g o dim h.1 (timesPlus φ ht.1 b)).val a) x w =
      -b.val a x ![sharp g x ξ,w] := by
  rw [plusAdjoint_formula g o dim h.1 _ a x hx]
  exact adjointTwo_test (B.opened a) hx g (A a) _ (b.property.1.1.1 a).1 ht w

end Symbols

section Coordinates
variable {B : Principal M G} {g : RiemannianMetric M} {a : M} (d : Patch B g a)

/-- Chain rule for a smoothly extended scalar coefficient. -/
lemma chartDifferential {f : M → ℝ} {u : Space 4 → ℝ}
    (hu : ContDiffOn ℝ ∞ u d.ball.domain)
    (hf : ∀ z ∈ d.ball.domain, f (d.param z) = u z)
    {z : Space 4} (hz : z ∈ d.ball.domain) (w : Tangent M (d.param z)) :
    Geometry.d f (d.param z) w =
      ∑ i : Fin 4, P102.U4.multiPartial u {i} z * axis d (d.param z) i w := by
  let E := extChartAt M.model a
  let x := d.param z
  have hx : x ∈ E.source := E.map_target (d.mapsTarget hz)
  have hE : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ E x :=
    contMDiffAt_extChartAt' (by simpa only [E,extChartAt_source] using hx)
  have he : d.L.symm (E x) = z := by
    change d.L.symm (E (E.symm (d.L z))) = z
    rw [E.right_inv (d.mapsTarget hz),d.L.symm_apply_apply]
  have eq : f =ᶠ[𝓝 x] (u ∘ d.L.symm) ∘ E := by
    filter_upwards [d.regionOpen.mem_nhds (image_region d hz)] with y hy
    have e : d.param (d.L.symm (E y)) = y := by
      change E.symm (d.L (d.L.symm (E y))) = y
      rw [d.L.apply_symm_apply,E.left_inv hy.1]
    exact (congrArg f e.symm).trans (hf _ hy.2)
  have hd : DifferentiableAt ℝ u (d.L.symm (E x)) := by
    rw [he]
    exact (hu.contDiffAt (d.ball.domain.isOpen.mem_nhds hz)).differentiableAt (by simp)
  let v := d.L.symm (components a x w)
  change mfderiv M.model 𝓘(ℝ,ℝ) f x w = _
  rw [eq.mfderiv_eq,mfderiv_comp x (hd.comp (E x) d.L.symm.differentiableAt).mdifferentiableAt
    (hE.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    fderiv_comp (E x) hd d.L.symm.differentiableAt,d.L.symm.fderiv]
  change fderiv ℝ u (d.L.symm (E x)) v = _
  rw [he]
  have e : ∑ i, v i • P102.U4.coordinateVector 4 i = v := by
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  calc
    _ = fderiv ℝ u z (∑ i, v i • P102.U4.coordinateVector 4 i) :=
      congrArg (fderiv ℝ u z) e.symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,smul_eq_mul,mul_comm]
      change _ = P102.U4.partialWord u (({i} : Multiset (Fin 4)).sort (· ≤ ·)) z * v i
      rw [Multiset.sort_singleton]
      rfl

lemma coordinateFunctions (hc : Closed M) :
    ∃ q : Fin 4 → M → ℝ, (∀ i, ScalarOn M univ (q i)) ∧
      (∀ i z, z ∈ d.ball.domain → q i (d.param z) = z i) ∧
      ∀ i z, z ∈ d.ball.domain → ∀ v, Geometry.d (q i) (d.param z) v = axis d (d.param z) i v := by
  let E := extChartAt M.model a
  let p := fun i : Fin 4 => (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ).comp
    d.L.symm.toContinuousLinearMap
  have hp (i) : ScalarOn M d.work (fun x => p i (E x)) := by
    intro x hx
    have he : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ E x :=
      contMDiffAt_extChartAt' (by simpa only [E,extChartAt_source] using hx.2)
    exact ((p i).contDiff.contDiffAt.comp_contMDiffAt he).contMDiffWithinAt
  choose q hq eq using fun i => patchExtend d hc (hp i)
  refine ⟨q,hq,?_,?_⟩
  · intro i z hz
    rw [eq i z hz]
    change d.L.symm (E (E.symm (d.L z))) i = _
    rw [E.right_inv (d.mapsTarget hz),d.L.symm_apply_apply]
  · intro i z hz v
    have he : q i =ᶠ[𝓝 (d.param z)] (p i) ∘ E := by
      filter_upwards [d.regionOpen.mem_nhds (image_region d hz)] with y hy
      have e : d.param (d.L.symm (E y)) = y := by
        change E.symm (d.L (d.L.symm (E y))) = y
        rw [d.L.apply_symm_apply,E.left_inv hy.1]
      have t := eq i (d.L.symm (E y)) hy.2
      rw [e] at t
      exact t
    have hE : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ E (d.param z) :=
      contMDiffAt_extChartAt' (by simpa only [E,Patch.param,extChartAt_source] using E.map_target (d.mapsTarget hz))
    unfold Geometry.d
    rw [he.mfderiv_eq,mfderiv_comp _ (p i).differentiableAt.mdifferentiableAt
      (hE.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
    rfl

end Coordinates

section Leibniz
variable {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M}
  {dim : M.dim = 4} {A : Loc M r 1} {x a : M} {f : M → ℝ}

def differential (f : M → ℝ) (x : M) : Cotangent M x :=
  (mfderiv M.model 𝓘(ℝ,ℝ) f x).toLinearMap

lemma centered (hf : ScalarOn M univ f) (x : M) :
    ASD.Test (differential f x) (fun y => f y - f x) := by
  refine ⟨hf.sub contMDiffOn_const,sub_self _,fun w => ?_⟩
  unfold Geometry.d differential
  change mfderiv M.model 𝓘(ℝ,ℝ) (f - fun _ => f x) x w = _
  rw [mfderiv_sub ((hf.contMDiffAt (x := x) univ_mem).mdifferentiableAt (by simp))
    (mdifferentiableAt_const (c := f x)),mfderiv_const,sub_zero]
  rfl

lemma splitTimes {k : ℕ} (hf : ScalarOn M univ f) (x : M) (b : forms B k) :
    timesForm f hf b = f x • b + timesForm _ (centered hf x).1 b := by
  apply Subtype.ext
  funext i y
  change f y • b.val i y = f x • b.val i y + (f y - f x) • b.val i y
  exact (congrArg (fun t : ℝ => t • b.val i y)
    (show f y = f x + (f y - f x) by abel)).trans (add_smul _ _ _)

lemma grad_mul (h : AntiSelfDual B g o dim A) (hx : x ∈ B.patch a)
    (hf : ScalarOn M univ f) (b : forms B 0) (w : Tangent M x) :
    part ((grad h.1 (timesForm f hf b)).val a) x w =
      f x • part ((grad h.1 b).val a) x w + differential f x w • val0 (b.val a) x := by
  rw [splitTimes hf x,map_add,map_smul]
  refine congrArg (f x • part ((grad h.1 b).val a) x w + ·) ?_
  exact (grad_formula h.1 (timesForm _ (centered hf x).1 b) a x hx (fun _ => w)).trans
    (first_test (B.opened a) hx (b.property.1.1 a).1 (centered hf x) (A a) _)

lemma codiff_mul (h : AntiSelfDual B g o dim A) (hx : x ∈ B.patch a)
    (hf : ScalarOn M univ f) (b : forms B 1) :
    val0 ((codiff g h.1 (timesForm f hf b)).val a) x =
      f x • val0 ((codiff g h.1 b).val a) x +
        -part (b.val a) x (sharp g x (differential f x)) := by
  rw [splitTimes hf x,map_add,map_smul]
  refine congrArg (f x • val0 ((codiff g h.1 b).val a) x + ·) ?_
  exact (codiff_formula g h.1 (timesForm _ (centered hf x).1 b) a x hx Fin.elim0).trans
    (adjoint_test (B.opened a) hx g (A a) _ (b.property.1.1 a).1 (centered hf x))

lemma dPlus_mul (h : AntiSelfDual B g o dim A) (hx : x ∈ B.patch a)
    (hf : ScalarOn M univ f) (b : forms B 1) :
    (dPlus g o dim h.1 (timesForm f hf b)).val a x =
      f x • (dPlus g o dim h.1 b).val a x +
        project g o dim x r (exteriorOne (differential f x) (b.val a x)) := by
  rw [splitTimes hf x,map_add,map_smul]
  exact congrArg (f x • (dPlus g o dim h.1 b).val a x + ·) (dPlus_test h hx b (centered hf x))

lemma plusAdjoint_mul (h : AntiSelfDual B g o dim A) (hx : x ∈ B.patch a)
    (hf : ScalarOn M univ f) (b : plusForms B g o dim) (w : Tangent M x) :
    part ((plusAdjoint g o dim h.1 (timesPlus f hf b)).val a) x w =
      f x • part ((plusAdjoint g o dim h.1 b).val a) x w +
        -b.val a x ![sharp g x (differential f x),w] := by
  have hs : timesPlus f hf b = f x • b + timesPlus _ (centered hf x).1 b := by
    apply Subtype.ext
    funext i y
    change f y • b.val i y = f x • b.val i y + (f y - f x) • b.val i y
    exact (congrArg (fun t : ℝ => t • b.val i y)
      (show f y = f x + (f y - f x) by abel)).trans (add_smul _ _ _)
  rw [hs,map_add,map_smul]
  exact congrArg (f x • part ((plusAdjoint g o dim h.1 b).val a) x w + ·)
    (plusAdjoint_test h hx b (centered hf x) w)

end Leibniz

section SecondDerivatives
open P102.U4 (coordinateVector partialWord)

lemma mixedPartial {u : Space 4 → ℝ} {z : Space 4} (hu : ContDiffAt ℝ ∞ u z) (i j : Fin 4) :
    P102.U4.multiPartial (P102.U4.multiPartial u {i}) {j} z =
      P102.U4.multiPartial u {i,j} z := by
  have hs : partialWord u [j,i] z = partialWord u [i,j] z := by
    have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    simp only [partialWord]
    rw [fderiv_clm_apply hd (differentiableAt_const (coordinateVector 4 i)),
      fderiv_clm_apply hd (differentiableAt_const (coordinateVector 4 j))]
    simpa only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,
      ContinuousLinearMap.flip_apply] using
      (hu.isSymmSndFDerivAt (by simp) (coordinateVector 4 j) (coordinateVector 4 i))
  simp only [P102.U4.multiPartial,Multiset.sort_singleton]
  change partialWord u [j,i] z = partialWord u ((i ::ₘ {j}).sort (· ≤ ·)) z
  rcases le_total i j with h|h
  · rw [Multiset.sort_cons i {j} (· ≤ ·) (by simpa),Multiset.sort_singleton]
    exact hs
  · rw [show (i ::ₘ {j} : Multiset (Fin 4)) = j ::ₘ {i} from Multiset.cons_swap _ _ _,
      Multiset.sort_cons j {i} (· ≤ ·) (by simpa),Multiset.sort_singleton]

variable {B : Principal M G} {g : RiemannianMetric M} {a : M} (d : Patch B g a)

lemma scalarJet (hc : Closed M) {f : M → ℝ} (hf : ScalarOn M univ f)
    {u : Space 4 → ℝ} (hu : ContDiffOn ℝ ∞ u d.ball.domain)
    (he : ∀ z ∈ d.ball.domain, f (d.param z) = u z) :
    ∃ p : Fin 4 → M → ℝ, (∀ i, ScalarOn M univ (p i)) ∧
      (∀ i z, z ∈ d.ball.domain → p i (d.param z) = P102.U4.multiPartial u {i} z) ∧
      (∀ z ∈ d.ball.domain, differential f (d.param z) =
        ∑ i, p i (d.param z) • axis d (d.param z) i) ∧
      ∀ i z, z ∈ d.ball.domain → differential (p i) (d.param z) =
        ∑ j, P102.U4.multiPartial u {i,j} z • axis d (d.param z) j := by
  let X := fun i => d.direction (coordinateVector 4 i)
  have ht (i) : ScalarOn M d.work (fun x => Geometry.d f x (X i x)) := by
    intro x hx
    have hv := (d.directionSmooth (coordinateVector 4 i)).contMDiffAt (d.workOpen.mem_nhds hx)
    exact ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)).contMDiffAt.comp x
      (((hf.contMDiffAt univ_mem).contMDiffAt_tangentMap
        (X := (⟨x,X i x⟩ : TangentBundle M.model M)) (m := ∞) (by simp)).comp x hv)).contMDiffWithinAt
  choose p hp ep using fun i => patchExtend d hc (ht i)
  have h1 (i z) (hz : z ∈ d.ball.domain) : p i (d.param z) = P102.U4.multiPartial u {i} z := by
    rw [ep i z hz,chartDifferential d hu he hz]
    have hx := (extChartAt M.model a).map_target (d.mapsTarget hz)
    change d.param z ∈ (extChartAt M.model a).source at hx
    simp [X,axis_direction d _ hx,coordinateVector,EuclideanSpace.basisFun_apply]
  refine ⟨p,hp,h1,?_,?_⟩
  · intro z hz
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,h1 _ _ hz]
    exact chartDifferential d hu he hz v
  · intro i z hz
    apply LinearMap.ext
    intro v
    have h2 := chartDifferential d (P201.Heat.smooth_multiPartial hu {i}) (h1 i) hz v
    simp only [mixedPartial (hu.contDiffAt (d.ball.domain.isOpen.mem_nhds hz))] at h2
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact h2

end SecondDerivatives

section SymbolAlgebra
variable {x : M}

def sharpLin (g : RiemannianMetric M) (x : M) : Cotangent M x →ₗ[ℝ] Tangent M x where
  toFun ξ := sharp g x ξ
  map_add' ξ η := by
    simp only [sharp,LinearMap.add_apply,mul_add,add_smul,Finset.sum_add_distrib]
  map_smul' c ξ := by
    simp only [sharp,LinearMap.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply,mul_left_comm c]

def wedgeLin (b : FormAt x (Mat r) 1) :
    Cotangent M x →ₗ[ℝ] FormAt x (Mat r) 2 where
  toFun ξ := exteriorOne ξ b
  map_add' ξ η := by
    apply AlternatingMap.ext
    intro v
    simp only [exteriorOne_apply,LinearMap.add_apply,add_smul,add_apply]
    abel
  map_smul' c ξ := by
    apply AlternatingMap.ext
    intro v
    simp only [exteriorOne_apply,LinearMap.smul_apply,smul_eq_mul,smul_apply,
      smul_sub,smul_smul,RingHom.id_apply]

def symbolTerm (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (b : FormAt x (Mat r) 1) (w : Tangent M x) (ξ η : Cotangent M x) :=
  η w • (-((AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm b) (sharpLin g x ξ)) -
    (2 : ℝ) • evalFirst (project g o dim x r (wedgeLin b ξ)) w (sharpLin g x η)

lemma symbolDiag (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (b : FormAt x (Mat r) 1) (w : Tangent M x) (ξ : Cotangent M x) :
    symbolTerm g o dim b w ξ ξ = -(ξ (sharpLin g x ξ) • b ![w]) := by
  by_cases hn : ξ = 0
  · simp [hn,symbolTerm]
  have e : (![sharp g x ξ] : Fin 1 → Tangent M x) = fun _ => sharp g x ξ := by
    funext i
    fin_cases i
    rfl
  have h := squareSymbol g o dim hn b w
  rw [e] at h
  exact h

lemma symbolCross (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (b : FormAt x (Mat r) 1) (w : Tangent M x) (ξ η : Cotangent M x) :
    symbolTerm g o dim b w ξ η + symbolTerm g o dim b w η ξ =
      -(ξ (sharpLin g x η) • b ![w]) + -(η (sharpLin g x ξ) • b ![w]) := by
  have he (u v : FormAt x (Mat r) 2) (y : Tangent M x) :
      evalFirst (u+v) w y = evalFirst u w y + evalFirst v w y := rfl
  have H : symbolTerm g o dim b w (ξ+η) (ξ+η) =
      symbolTerm g o dim b w ξ ξ + symbolTerm g o dim b w η η +
      (symbolTerm g o dim b w ξ η + symbolTerm g o dim b w η ξ) := by
    simp only [symbolTerm,map_add,LinearMap.add_apply,neg_add,add_smul,smul_add,he]
    abel
  rw [symbolDiag,symbolDiag,symbolDiag] at H
  simp only [map_add,LinearMap.add_apply,add_smul,neg_add] at H
  exact add_left_cancel (H.symm.trans (by abel))

lemma symbolSum (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (b : FormAt x (Mat r) 1) (w : Tangent M x) (ξ : Fin 4 → Cotangent M x)
    (c : Fin 4 → Fin 4 → ℝ) (hc : ∀ i j, c i j = c j i) :
    (∑ i, ∑ j, c i j • symbolTerm g o dim b w (ξ i) (ξ j)) =
      -(∑ i, ∑ j, ξ i (sharp g x (ξ j)) * c i j) • b ![w] := by
  let F := fun i j => c i j • symbolTerm g o dim b w (ξ i) (ξ j)
  let K := fun i j => c i j • -(ξ i (sharpLin g x (ξ j)) • b ![w])
  have swap (i j) : F i j + F j i = K i j + K j i := by
    unfold F K
    rw [hc j i,← smul_add,← smul_add,symbolCross]
  have eq := congrArg (fun f : Fin 4 → Fin 4 → Mat r => ∑ i, ∑ j, f i j)
    (funext fun i => funext fun j => swap i j)
  simp only [Finset.sum_add_distrib] at eq
  rw [Finset.sum_comm (f := fun i j => F j i),Finset.sum_comm (f := fun i j => K j i)] at eq
  have h : (∑ i, ∑ j, F i j) = (∑ i, ∑ j, K i j) := by
    apply smul_right_injective (Mat r) (by norm_num : (2 : ℝ) ≠ 0)
    simpa only [two_smul] using eq
  refine h.trans ?_
  simp only [K,smul_neg,smul_smul,neg_smul,Finset.sum_smul,Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  rfl

end SymbolAlgebra

section Expansion
variable {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M}
  {dim : M.dim = 4} {A : Loc M r 1} {x a : M}
  (h : AntiSelfDual B g o dim A) (d : Patch B g a)

abbrev Middle (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) := forms B 0 × plusForms B g o dim

def inward : forms B 1 →ₗ[ℝ] Middle B g o dim :=
  (codiff g h.1).prod (dPlus g o dim h.1)

def outward : Middle B g o dim →ₗ[ℝ] forms B 1 :=
  (grad h.1).coprod ((2 : ℝ) • plusAdjoint g o dim h.1)

def lap : forms B 1 →ₗ[ℝ] forms B 1 := (outward h).comp (inward h)

def timesMid (f : M → ℝ) (hf : ScalarOn M univ f) (b : Middle B g o dim) :
    Middle B g o dim := (timesForm f hf b.1,timesPlus f hf b.2)

def oneAt (B : Principal M G) (a x : M) (w : Tangent M x) : forms B 1 →ₗ[ℝ] Mat r where
  toFun b := part (b.val a) x w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def midAt (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (a x : M) :
    Middle B g o dim →ₗ[ℝ] Mat r × FormAt x (Mat r) 2 where
  toFun b := (val0 (b.1.val a) x,b.2.val a x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inSymbol (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (b : FormAt x (Mat r) 1) : Cotangent M x →ₗ[ℝ] Mat r × FormAt x (Mat r) 2 :=
  (-(((AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm b).comp (sharpLin g x))).prod
    ((project g o dim x r).comp (wedgeLin b))

def outSymbol (g : RiemannianMetric M) (w : Tangent M x)
    (u : Mat r × FormAt x (Mat r) 2) : Cotangent M x →ₗ[ℝ] Mat r :=
  (LinearMap.applyₗ (R := ℝ) (M := Tangent M x) (M₂ := ℝ) w).smulRight u.1 -
    (2 : ℝ) • ((evalFirst u.2 w).comp (sharpLin g x))

local notation "Y" => midAt B g o dim a
local notation "V" => oneAt B a

lemma inward_mul (hx : x ∈ B.patch a) {f : M → ℝ} (hf : ScalarOn M univ f)
    (b : forms B 1) :
    Y x (inward h (timesForm f hf b)) =
      f x • Y x (inward h b) + inSymbol g o dim (b.val a x) (differential f x) :=
  Prod.ext (codiff_mul h hx hf b) (dPlus_mul h hx hf b)

lemma outward_mul (hx : x ∈ B.patch a) {f : M → ℝ} (hf : ScalarOn M univ f)
    (u : Middle B g o dim) (w : Tangent M x) :
    V x w (outward h (timesMid f hf u)) =
      f x • V x w (outward h u) + outSymbol g w (Y x u) (differential f x) := by
  change part ((grad h.1 (timesForm f hf u.1)).val a) x w +
    (2:ℝ) • part ((plusAdjoint g o dim h.1 (timesPlus f hf u.2)).val a) x w =
    f x • (part ((grad h.1 u.1).val a) x w +
    (2:ℝ) • part ((plusAdjoint g o dim h.1 u.2).val a) x w) +
    (differential f x w • val0 (u.1.val a) x -
    (2:ℝ) • u.2.val a x ![sharp g x (differential f x),w])
  rw [grad_mul h hx,plusAdjoint_mul h hx,smul_add,smul_add,smul_comm (f x) (2:ℝ),smul_neg]
  abel

lemma pointCutoff (hc : Closed M) {z : Space 4} (hz : z ∈ d.ball.domain) :
    ∃ f : M → ℝ, ScalarOn M univ f ∧ f (d.param z) = 1 ∧ Function.support f ⊆ d.region := by
  let := hc.1
  obtain ⟨f,hf,_,he,h1⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := M.model) (n := ⊤) d.regionOpen (isClosed_singleton (x := d.param z))
    (singleton_subset_iff.mpr (image_region d hz))
  exact ⟨f,hf.contMDiffOn,(h1 _).mp rfl,he.subset⟩

lemma mul_local {n : ℕ} {b c : forms B n}
    (eq : ∀ z ∈ d.ball.domain, b.val a (d.param z) = c.val a (d.param z))
    {f : M → ℝ} (hf : ScalarOn M univ f) (hs : Function.support f ⊆ d.region) :
    timesForm f hf b = timesForm f hf c := by
  apply sections_ext
  intro i y hy t
  change f y • b.val i y t = f y • c.val i y t
  by_cases hz : f y = 0
  · rw [hz,zero_smul,zero_smul]
  have hr := hs (show y ∈ Function.support f from hz)
  let e := extChartAt M.model a
  have he : d.param (d.L.symm (e y)) = y := by
    change e.symm (d.L (d.L.symm (e y))) = y
    rw [d.L.apply_symm_apply,e.left_inv hr.1]
  have hu := d.inU (show d.L.symm (e y) ∈ d.ball.domain from hr.2)
  have ebc := eq (d.L.symm (e y)) hr.2
  rw [he] at hu ebc
  have hh : y ∈ B.patch a ∩ B.patch i := ⟨d.sub hu,hy⟩
  rw [b.property.1.2 a i y hh,c.property.1.2 a i y hh,ebc]

lemma inward_local (hc : Closed M) {b c : forms B 1}
    (eq : ∀ z ∈ d.ball.domain, b.val a (d.param z) = c.val a (d.param z))
    (z : Space 4) (hz : z ∈ d.ball.domain) :
    Y (d.param z) (inward h b) = Y (d.param z) (inward h c) := by
  obtain ⟨f,hf,h1,hs⟩ := pointCutoff d hc hz
  have he := congrArg (fun v => Y (d.param z) (inward h v)) (mul_local d eq hf hs)
  rw [inward_mul h (d.sub (d.inU hz)),inward_mul h (d.sub (d.inU hz)),eq z hz,
    h1,one_smul,one_smul] at he
  exact add_right_cancel he

lemma outward_local (hc : Closed M) {b c : Middle B g o dim}
    (eq : ∀ z ∈ d.ball.domain, Y (d.param z) b = Y (d.param z) c)
    (z : Space 4) (hz : z ∈ d.ball.domain) (w : Tangent M (d.param z)) :
    V (d.param z) w (outward h b) = V (d.param z) w (outward h c) := by
  obtain ⟨f,hf,h1,hs⟩ := pointCutoff d hc hz
  have e0 (y) (hy : y ∈ d.ball.domain) : b.1.val a (d.param y) = c.1.val a (d.param y) := by
    apply AlternatingMap.ext
    intro v
    rw [zero_eval,zero_eval]
    exact congrArg Prod.fst (eq y hy)
  have e2 := mul_local d (b := (⟨b.2.val,b.2.property.1⟩ : forms B 2))
    (c := (⟨c.2.val,c.2.property.1⟩ : forms B 2)) (fun y hy => congrArg Prod.snd (eq y hy)) hf hs
  have ee : timesMid f hf b = timesMid f hf c :=
    Prod.ext (mul_local d e0 hf hs) (Subtype.ext (congrArg (fun v : forms B 2 => v.val) e2))
  have he := congrArg (fun v => V (d.param z) w (outward h v)) ee
  rw [outward_mul h (d.sub (d.inU hz)),outward_mul h (d.sub (d.inU hz)),eq z hz,
    h1,one_smul,one_smul] at he
  exact add_right_cancel he

structure Axes (d : Patch B g a) where
  q : Fin 4 → M → ℝ
  smooth : ∀ i, ScalarOn M univ (q i)
  der : ∀ i z, z ∈ d.ball.domain → differential (q i) (d.param z) = axis d (d.param z) i

variable (t : Axes d)
def ci (i : Fin 4) (b : forms B 1) :=
  inward h (timesForm _ (t.smooth i) b) - timesMid _ (t.smooth i) (inward h b)
def co (i : Fin 4) (u : Middle B g o dim) :=
  outward h (timesMid _ (t.smooth i) u) - timesForm _ (t.smooth i) (outward h u)
def cl (i : Fin 4) (b : forms B 1) :=
  co h d t i (inward h b) + outward h (ci h d t i b)

lemma midAt_times {f : M → ℝ} (hf : ScalarOn M univ f) (u : Middle B g o dim) :
    Y x (timesMid f hf u) = f x • Y x u := rfl

variable {z : Space 4}
lemma ci_val (hz : z ∈ d.ball.domain) (i) (b : forms B 1) :
    Y (d.param z) (ci h d t i b) =
    inSymbol g o dim (b.val a (d.param z)) (axis d (d.param z) i) := by
  unfold ci
  rw [map_sub,inward_mul h (d.sub (d.inU hz)),midAt_times,t.der i z hz,add_sub_cancel_left]

lemma co_val (hz : z ∈ d.ball.domain) (i) (u : Middle B g o dim) (w : Tangent M (d.param z)) :
    V (d.param z) w (co h d t i u) =
    outSymbol g w (Y (d.param z) u) (axis d (d.param z) i) := by
  unfold co
  rw [map_sub,outward_mul h (d.sub (d.inU hz)),t.der i z hz]
  exact add_sub_cancel_left _ _

lemma outward_exp (hz : z ∈ d.ball.domain) {f : M → ℝ} (hf : ScalarOn M univ f)
    (u : Middle B g o dim) (w : Tangent M (d.param z)) (p : Fin 4 → ℝ)
    (df : differential f (d.param z) = ∑ i, p i • axis d (d.param z) i) :
    V (d.param z) w (outward h (timesMid f hf u)) =
      f (d.param z) • V (d.param z) w (outward h u) +
      ∑ i, p i • V (d.param z) w (co h d t i u) := by
  rw [outward_mul h (d.sub (d.inU hz)),df,map_sum]
  simp only [map_smul,co_val h d t hz]


def principalPart (u : Space 4 → ℝ) (z : Space 4) :=
  -(∑ i, ∑ j, (cometric d i j).val z * P102.U4.multiPartial u {i,j} z)

lemma second_exp (hz : z ∈ d.ball.domain) (b : forms B 1) (w : Tangent M (d.param z))
    (u : Space 4 → ℝ) :
    (∑ i, ∑ j, P102.U4.multiPartial u {i,j} z • V (d.param z) w (co h d t j (ci h d t i b))) =
    principalPart d u z • V (d.param z) w b := by
  simp only [co_val h d t hz,ci_val h d t hz,principalPart,cometric_eq d _ _ hz]
  have e : (![w] : Fin 1 → Tangent M (d.param z)) = fun _ => w := by
    funext i
    fin_cases i
    rfl
  have hs := symbolSum g o dim (b.val a (d.param z)) w (axis d (d.param z))
    (fun i j => P102.U4.multiPartial u {i,j} z) (by
      intro i j
      rw [show ({i,j} : Multiset (Fin 4)) = {j,i} from Multiset.cons_swap _ _ _])
  rw [e] at hs
  exact hs

lemma lap_exp (hc : Closed M) (hz : z ∈ d.ball.domain) {f : M → ℝ}
    (hf : ScalarOn M univ f) {u : Space 4 → ℝ} (hu : ContDiffOn ℝ ∞ u d.ball.domain)
    (he : ∀ y ∈ d.ball.domain, f (d.param y) = u y)
    (b : forms B 1) (w : Tangent M (d.param z)) :
    V (d.param z) w (lap h (timesForm f hf b)) =
    V (d.param z) w (principalPart d u z • b +
      ((∑ i, P102.U4.multiPartial u {i} z • cl h d t i b) + u z • lap h b)) := by
  obtain ⟨p,hp,ep,df,dp⟩ := scalarJet d hc hf hu he
  have eq (y) (hy : y ∈ d.ball.domain) :
      Y (d.param y) (inward h (timesForm f hf b)) =
      Y (d.param y) (timesMid f hf (inward h b) + ∑ i, timesMid _ (hp i) (ci h d t i b)) := by
    rw [inward_mul h (d.sub (d.inU hy)),df y hy]
    simp only [map_add,map_sum,map_smul,midAt_times,ci_val h d t hy]
  unfold lap
  simp only [LinearMap.comp_apply,outward_local h d hc eq z hz w,map_add,map_sum,map_smul,
    outward_exp h d t hz hf _ w _ (df z hz),fun i => outward_exp h d t hz (hp i)
      (ci h d t i b) w _ (dp i z hz),he z hz,fun i => ep i z hz,cl,smul_add,Finset.sum_add_distrib,
    second_exp h d t hz b w u]
  abel


variable (enc : (Entry M r → ℂ) →L[ℝ] (Fin s → ℝ))
def readAt (k : Fin s) (z : Space 4) : forms B 1 →ₗ[ℝ] ℝ :=
  ((LinearMap.proj k).comp enc.toLinearMap).comp
    (LinearMap.pi fun j => (LinearMap.proj z).comp (d.component j))

lemma readAt_congr (k : Fin s) {b c : forms B 1}
    (e : ∀ w, V (d.param z) w b = V (d.param z) w c) :
    readAt d enc k z b = readAt d enc k z c := by
  apply congrArg (fun t => enc t k)
  funext j
  exact congrArg (fun H : Mat r => H j.2.1 j.2.2) (e (d.frame (d.param z) j.1))

def coeff (b : forms B 1) (k : Fin s) : SmoothCoefficient ℝ d.ball.domain :=
  ⟨dataOn d enc b k, by
    have hc : ContDiffOn ℝ ∞ (fun z j => d.component j b z) d.ball.domain :=
      contDiffOn_pi.mpr fun j => d.coeffSmooth j.1 j.2.1 j.2.2 b
    exact contDiffOn_pi.mp (enc.contDiff.comp_contDiffOn hc) k⟩

lemma product_sum (p : Fin s → ℝ) (u v : Fin s → Mat r) :
    (∑ i, p i • u i) * (∑ i, p i • v i) =
    ∑ i, ∑ j, (p i * p j) • (u i * v j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

lemma polarization_sum (p : Fin s → ℝ) (W : Fin s → Fin s → Mat r) :
    (∑ i, ∑ j, (p i * p j) • W i j) =
    ∑ i, ∑ j, (p i * p j) • ((2:ℝ)⁻¹ • (W i j + W j i)) := by
  have he : (∑ i, ∑ j, (p i * p j) • W j i) = ∑ i, ∑ j, (p i * p j) • W i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  simp only [smul_comm (_ * _ : ℝ) (2:ℝ)⁻¹,← Finset.smul_sum,smul_add,Finset.sum_add_distrib,he]
  rw [← two_smul ℝ,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma wedge_sum (p : Fin s → ℝ) (w : Fin s → forms B 1) (b : forms B 1)
    (e : ∀ v, b.val a x v = ∑ i, p i • (w i).val a x v)
    (v : Fin 2 → Tangent M x) :
    wedge (b.val a) (b.val a) x v =
      ∑ i, ∑ j, (p i * p j) • ((2:ℝ)⁻¹ •
        (wedge ((w i + w j).val a) ((w i + w j).val a) x v -
          wedge ((w i).val a) ((w i).val a) x v - wedge ((w j).val a) ((w j).val a) x v)) := by
  let W := fun i j => wedge ((w i).val a) ((w j).val a) x v
  have h1 : wedge (b.val a) (b.val a) x v = ∑ i, ∑ j, (p i * p j) • W i j := by
    unfold W wedge
    rw [perms2]
    conv_rhs => enter [2,i,2,j,2,2]; rw [perms2]
    simp only [perms2,Nat.factorial_one,Nat.cast_one,one_mul,inv_one,one_smul,e,product_sum,
      smul_sub,Finset.sum_sub_distrib]
  rw [h1,polarization_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold W wedge
  repeat rw [perms2]
  simp only [perms2,Nat.factorial_one,Nat.cast_one,one_mul,inv_one,one_smul,Submodule.coe_add,
    Pi.add_apply,AlternatingMap.add_apply,add_mul,mul_add]
  congr 2
  abel


variable (Z : forms B 1 → plusForms B g o dim)
def quad (b : forms B 1) : Middle B g o dim := (0,Z b)
def polar (b c : forms B 1) :=
  (2:ℝ)⁻¹ • (quad Z (b+c) - quad Z b - quad Z c)

lemma quad_exp (hx : x ∈ B.patch a)
    (hZ : ∀ b i y, y ∈ B.patch i → ∃ f m, Split g o dim y f ((Z b).val i y) m ∧
      ∀ v, f v = wedge (b.val i) (b.val i) y v)
    (w : Fin s → forms B 1) {f : Fin s → M → ℝ} (hf : ∀ i, ScalarOn M univ (f i))
    (b : forms B 1) (e : b.val a x = (∑ i, timesForm _ (hf i) (w i)).val a x) :
    Y x (quad Z b) = Y x (∑ i, ∑ j, timesMid _ ((hf i).mul (hf j)) (polar Z (w i) (w j))) := by
  let P : FormAt x (Mat r) 2 →ₗ[ℝ] Mat r × FormAt x (Mat r) 2 :=
    (0 : FormAt x (Mat r) 2 →ₗ[ℝ] Mat r).prod (project g o dim x r)
  have E (u : forms B 1) : ∃ l, Y x (quad Z u) = P l ∧
      ∀ v, l v = wedge (u.val a) (u.val a) x v := by
    obtain ⟨l,m,⟨t',hs,he,_⟩,hl⟩ := hZ u a x hx
    rw [Support.HodgeSquare.uniqueStar o _ _ hs (star_spec g o dim _)] at he
    exact ⟨l,Prod.ext rfl he,hl⟩
  choose l el hl using E
  have ee (v) : b.val a x v = ∑ i, f i x • (w i).val a x v := by
    rw [e]
    simp only [Submodule.coe_sum,Finset.sum_apply,sum_apply,timesForm,
      AlternatingMap.smul_apply]
  have he : l b = ∑ i, ∑ j, (f i x * f j x) • ((2:ℝ)⁻¹ •
      (l (w i + w j) - l (w i) - l (w j))) := by
    apply AlternatingMap.ext
    intro v
    simp only [sum_apply,AlternatingMap.smul_apply,AlternatingMap.sub_apply,hl]
    exact wedge_sum (fun i => f i x) w b ee v
  simp only [map_sum,midAt_times,polar,map_smul,map_sub,el,he,Pi.mul_apply]


lemma lap_read (hc : Closed M) (hz : z ∈ d.ball.domain)
    (w : Fin s → forms B 1) (hw : ∀ i k, readAt d enc k z (w i) = (Pi.single i 1 : Fin s → ℝ) k)
    {f : Fin s → M → ℝ} (hf : ∀ i, ScalarOn M univ (f i))
    (b : forms B 1) (ef : ∀ i y, y ∈ d.ball.domain → f i (d.param y) = dataOn d enc b i y)
    (e : ∀ y ∈ d.ball.domain, b.val a (d.param y) =
          (∑ i, timesForm (f i) (hf i) (w i)).val a (d.param y)) (k : Fin s) :
    readAt d enc k z (lap h b) =
    principalPart d (dataOn d enc b k) z +
      ∑ l, ((∑ i, readAt d enc k z (cl h d t i (w l)) * P102.U4.multiPartial (dataOn d enc b l) {i} z)
      + readAt d enc k z (lap h (w l)) * dataOn d enc b l z) := by
  have eq : readAt d enc k z (lap h b) =
      readAt d enc k z (lap h (∑ i, timesForm _ (hf i) (w i))) :=
    readAt_congr d enc k (outward_local h d hc (inward_local h d hc e) z hz)
  have ex (l) := readAt_congr d enc k (lap_exp h d t hc hz (hf l)
    (coeff d enc b l).property (ef l) (w l))
  rw [eq,map_sum,map_sum]
  simp only [ex,map_add,map_sum,map_smul,smul_eq_mul,hw,Finset.sum_add_distrib]
  simp [Pi.single_apply,coeff,mul_comm]


lemma outward_read (hz : z ∈ d.ball.domain) {f : M → ℝ} (hf : ScalarOn M univ f)
    {u : Space 4 → ℝ} (hu : ContDiffOn ℝ ∞ u d.ball.domain)
    (he : ∀ y ∈ d.ball.domain, f (d.param y) = u y) (v : Middle B g o dim) (k : Fin s) :
    readAt d enc k z (outward h (timesMid f hf v)) =
      readAt d enc k z (outward h v) * u z +
      ∑ i, readAt d enc k z (co h d t i v) * P102.U4.multiPartial u {i} z := by
  have df : differential f (d.param z) = ∑ i, P102.U4.multiPartial u {i} z • axis d (d.param z) i := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact chartDifferential d hu he hz w
  have e : readAt d enc k z (outward h (timesMid f hf v)) =
      readAt d enc k z (u z • outward h v + ∑ i, P102.U4.multiPartial u {i} z • co h d t i v) := by
    apply readAt_congr
    intro w
    rw [outward_exp h d t hz hf v w _ df,he z hz]
    simp only [map_add,map_smul,map_sum]
  rw [e]
  simp only [map_add,map_smul,map_sum,smul_eq_mul,mul_comm]


theorem localExpansion : LocalExpansion := by
  intro M hc r G B g o dim A h a d Z hZ s enc dec hd hm he
  obtain ⟨q,hq,_,hder⟩ := coordinateFunctions d hc
  let t : Axes d := ⟨q,hq,fun i y hy => LinearMap.ext (hder i y hy)⟩
  obtain ⟨w,hw,gen⟩ := generators d hc enc dec hd hm he
  let R := fun l m => polar Z (w l) (w m)
  let L : InteriorLp.System d.ball.domain s :=
    ⟨cometric d,fun k l i => coeff d enc (cl h d t i (w l)) k,
      fun k l => coeff d enc (lap h (w l)) k⟩
  let F : QuadraticSource d.ball.domain s :=
    ⟨fun k l m => coeff d enc (-outward h (R l m)) k,
      fun k l m i => coeff d enc (-co h d t i (R l m)) k⟩
  refine ⟨L,F,rfl,?_⟩
  intro b k z hz
  obtain ⟨f,hf,ef,e⟩ := gen b
  let u := dataOn d enc b
  have hu (l) : ContDiffOn ℝ ∞ (u l) d.ball.domain := (coeff d enc b l).property
  have el := lap_read h d t enc hc hz w (fun i => hw i z hz) hf b ef e k
  have eq := readAt_congr d enc k (outward_local h d hc
    (fun y hy => quad_exp Z (d.sub (d.inU hy)) hZ w hf b (e y hy)) z hz)
  have ex (l m) := outward_read h d t enc hz ((hf l).mul (hf m))
    (show ContDiffOn ℝ ∞ (u l * u m) d.ball.domain from (hu l).mul (hu m))
    (fun y hy => congrArg₂ (· * ·) (ef l y hy) (ef m y hy)) (R l m) k
  have ea : asdSectionResidual h Z b = lap h b + outward h (quad Z b) := by
    change lap h b + (2:ℝ) • plusAdjoint g o dim h.1 (Z b) =
      lap h b + (grad h.1 0 + (2:ℝ) • plusAdjoint g o dim h.1 (Z b))
    rw [map_zero,zero_add]
  change _ = readAt d enc k z (asdSectionResidual h Z b)
  rw [ea,map_add,el,eq]
  have read (c : forms B 1) (j : Fin s) (y : Space 4) : dataOn d enc c j y = readAt d enc j y c := rfl
  unfold R u at ex
  simp only [R,classicalResidual,L,F,coeff,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Finset.sum_apply,
    Pi.mul_apply,principalPart,map_sum,ex,Finset.sum_add_distrib,read,map_neg,neg_mul,Finset.sum_neg_distrib]
  abel

theorem coordinateResidual : Spec.coordinateResidual := ofLocalExpansion localExpansion
end Expansion
end IndexGeometry.GEO12.ASD.Obstruction.Bootstrap.Interior
