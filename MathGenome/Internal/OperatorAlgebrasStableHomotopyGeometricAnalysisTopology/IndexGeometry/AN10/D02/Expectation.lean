import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Expectation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Reduced
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MatrixNorm
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.CStarAlgebra.Hom

noncomputable section
namespace IndexGeometry.AN10.D02.Expectation
open MeasureTheory Covariance.Spec RegularComparison.Spec MatrixNorm.Spec
open IndexGeometry.AN10.Expectation.Spec IndexGeometry.AN10.Star.Spec
open scoped InnerProductSpace CStarAlgebra
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
set_option maxHeartbeats 1000000

variable {A : Type u} [NonUnitalCStarAlgebra A]
    {C : Type z} [NonUnitalCStarAlgebra C]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [DiscreteTopology G]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma positiveMap (i : A →⋆ₙₐ[ℂ] C) {x : A} (hx : Positive A x) :
    Positive C (i x) := by
  obtain ⟨y,rfl⟩ := (ExpandedFA.CStar.OrderNormMonotonicity.star_square_characterization A x).mp hx
  rw [map_mul,map_star]
  exact (ExpandedFA.CStar.OrderNormMonotonicity.star_square_characterization C _).mpr ⟨_,rfl⟩

private lemma reflectPositive (i : A →⋆ₙₐ[ℂ] C) (hi : Function.Injective i)
    {x : A} (hx : Positive C (i x)) : Positive A x := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder C
  let := CStarAlgebra.spectralOrderedRing C
  apply (ExpandedFA.CStar.OrderNormMonotonicity.star_square_characterization A _).mpr
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
  rw [← NonUnitalStarAlgHom.map_le_map_iff i hi, map_zero]
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ((ExpandedFA.CStar.OrderNormMonotonicity.star_square_characterization C _).mp hx)

private lemma cp (π : Representation A H) (hi : Function.Injective π)
    (R : Representation C K) (hr : Function.Injective R)
    (E : C →ₗ[ℂ] A) (W : H →ₗᵢ[ℂ] K)
    (h : ∀ x y, W.toContinuousLinearMap.adjoint (R x (W y)) = π (E x) y) :
    CompletelyPositive C A E := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder C
  let := CStarAlgebra.spectralOrderedRing C
  intro n X hX
  obtain ⟨p,hp,ap,_⟩ := MatrixNorm.action A H π hi n
  obtain ⟨r,_,ar,_⟩ := MatrixNorm.action C K R hr n
  apply reflectPositive p hp
  apply (ExpandedFA.CStar.OrderNormMonotonicity.operator_quadratic_characterization _ _).mpr
  intro x
  let y : Power n K := WithLp.toLp 2 fun i => W (x i)
  have he : ⟪x, p (X.map E) x⟫_ℂ = ⟪y, r X y⟫_ℂ := by
    simp only [PiLp.inner_apply, ap, ar, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ⟪x i, π (E (X i j)) (x j)⟫_ℂ = _
    rw [← h, ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [he]
  exact (ExpandedFA.CStar.OrderNormMonotonicity.operator_quadratic_characterization _ _).mp (positiveMap r hX) y

local notation "L" => Lp H 2 (Measure.count : Measure G)
private lemma singleIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (f : G → V) (s : G) (hf : ∀ t, t ≠ s → f t = 0) :
    ∫ t, f t ∂Measure.count = f s := by
  have he : ({s} : Set G).indicator f = f := by
    ext t
    by_cases h : t = s <;> simp [h, hf]
  calc
    _ = ∫ t, ({s} : Set G).indicator f t ∂Measure.count := by rw [he]
    _ = _ := by rw [integral_indicator (measurableSet_singleton _), integral_singleton]; simp

private def coord (s : G) : H →ₗᵢ[ℂ] L where
  toFun x := indicatorConstLp 2 (measurableSet_singleton s) (by simp) x
  map_add' _ _ := indicatorConstLp_add.symm
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (c := c • x) (p := 2)
      (hs := measurableSet_singleton s) (μ := Measure.count) (hμs := by simp),
      Lp.coeFn_smul c (indicatorConstLp (μ := Measure.count) 2 (measurableSet_singleton s)
        (by simp) x), indicatorConstLp_coeFn (c := x) (p := 2)
      (hs := measurableSet_singleton s) (μ := Measure.count) (hμs := by simp)] with t ht hu hv
    refine ht.trans (Eq.trans ?_ hu.symm)
    simp only [Pi.smul_apply,hv]
    by_cases h : t = s <;> simp [h]
  norm_map' x := by
    change ‖indicatorConstLp (μ := Measure.count) 2 (measurableSet_singleton s) (by simp) x‖ = _
    rw [norm_indicatorConstLp (by norm_num) (by simp)]; simp

private lemma coord_apply (s : G) (x : H) :
    coord s x s = x ∧ ∀ t, t ≠ s → coord s x t = 0 := by
  have h := Measure.ae_count_iff.mp (indicatorConstLp_coeFn (c := x) (p := 2)
      (hs := measurableSet_singleton s) (μ := Measure.count) (hμs := by simp))
  exact ⟨(h s).trans (Set.indicator_of_mem (Set.mem_singleton _) _),
    fun t ht => (h t).trans (Set.indicator_of_notMem (show t ∉ ({s} : Set G) from ht) _)⟩

private lemma eval_adj (s : G) (x : L) :
    (coord s).toContinuousLinearMap.adjoint x = x s := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  change (∫ t, ⟪coord s y t, x t⟫_ℂ ∂Measure.count) = _
  rw [singleIntegral _ s (by intro t ht; rw [(coord_apply s y).2 t ht, inner_zero_left]),
    (coord_apply s y).1]

open private extendFunction from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Completion
private lemma extendLinear {V : Type*} [AddCommGroup V] [Module ℂ V]
    (k : V →ₗ[ℂ] C) (hd : DenseRange k)
    (T : V →ₗ[ℂ] A) (hn : ∀ f, ‖T f‖ ≤ ‖k f‖) :
    ∃ E : C →ₗ[ℂ] A, Continuous E ∧ ∀ f, E (k f) = T f := by
  obtain ⟨g,hg,he⟩ := extendFunction hd T (by
    intro x y
    simpa only [dist_eq_norm,map_sub] using hn (x-y))
  refine ⟨{ toFun := g
            map_add' := ?_
            map_smul' := ?_ },hg,he⟩
  · intro x y
    induction x,y using hd.induction_on₂
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [← map_add,he,he,he,map_add]
  · intro c x
    induction x using hd.induction_on
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [← map_smul,he,he,map_smul]; rfl


local notation "D" => CompactlySupportedContinuousMap G A
private lemma realize (α : System A G) (hμ : Haar.Spec.LeftHaar (Measure.count : Measure G))
    (π : Representation A H) (hp : Nondegenerate A H π)
    (k : D →ₗ[ℂ] C) (hd : DenseRange k)
    (hm : ∀ f g l : D, ⇑l = Twist.Spec.convolution α Measure.count f g → k l = k f * k g)
    (hs : ∀ f l : D, ⇑l = Twist.Spec.involution α Measure.count f → k l = star (k f))
    (hn : ∀ f T, Regular α Measure.count hμ π f T → ‖k f‖ = ‖T‖) :
    ∃ (R : Representation C L) (p : CovariantPair α L),
      Function.Injective R ∧ (∀ f, Regular α Measure.count hμ π f (R (k f))) ∧
      (∀ a ξ s, p.val.1 a ξ s = π (α.val s⁻¹ a) (ξ s)) ∧
      ∀ f ξ, R (k f) ξ = integrated Measure.count hμ p f ξ := by
  obtain ⟨p,ha,hu,_⟩ := RegularPair.regular α Measure.count hμ π hp
  obtain ⟨T,ht,tm,ts,_⟩ := Twist.integratedRep Measure.count hμ p
  have hnorm (f : D) := hn f (T f) ⟨p,ha,hu,ht f⟩
  obtain ⟨g,hg,he⟩ := extendLinear k hd T fun f => (hnorm f).ge
  have ng (x : C) : ‖x‖ = ‖g x‖ := by
    induction x using hd.induction_on
    · exact isClosed_eq continuous_norm hg.norm
    · rw [he,hnorm]
  let R : Representation C L :=
    { toFun := g
      map_add' := map_add g
      map_zero' := map_zero g
      map_smul' := map_smul g
      map_mul' := by
        intro x y
        induction x,y using hd.induction_on₂
        · exact isClosed_eq (by fun_prop) (by fun_prop)
        · rename_i f l
          obtain ⟨b,hb⟩ := (Twist.closed α Measure.count hμ f l).1
          rw [← hm f l b hb,he,he,he,tm f l b hb]
      map_star' := by
        intro x
        induction x using hd.induction_on
        · exact isClosed_eq (by fun_prop) (by fun_prop)
        · rename_i f
          obtain ⟨b,hb⟩ := (Twist.closed α Measure.count hμ f f).2
          rw [← hs f b hb,he,he,ts f b hb] }
  have ev (f : D) (ξ : L) : R (k f) ξ = integrated Measure.count hμ p f ξ :=
    (congrArg (fun b : L →L[ℂ] L => b ξ) (he f)).trans (ht f ξ)
  refine ⟨R,p,?_,fun f => ⟨p,ha,hu,ev f⟩,fun a ξ => Measure.ae_count_iff.mp (ha a ξ),ev⟩
  intro x y h
  change g x = g y at h
  apply sub_eq_zero.mp
  rw [← norm_eq_zero, ng, map_sub,h,sub_self,norm_zero]

private lemma diagonal (α : System A G) (hμ : Haar.Spec.LeftHaar (Measure.count : Measure G))
    (π : Representation A H) (f : D) (T : L →L[ℂ] L)
    (ht : Regular α Measure.count hμ π f T) (s : G) (x : H) :
    (coord s).toContinuousLinearMap.adjoint (T (coord s x)) =
      π (α.val s⁻¹ (f 1)) x := by
  obtain ⟨p,ha,hu,he⟩ := ht
  rw [he]
  unfold integrated
  refine (ContinuousLinearMap.integral_comp_comm (coord s (H := H)).toContinuousLinearMap.adjoint
    (Covariance.integrable Measure.count hμ p f (coord s x))).symm.trans ?_
  have hv (t : G) :
      (coord s).toContinuousLinearMap.adjoint (p.val.1 (f t) (p.val.2.val t (coord s x))) =
      π (α.val s⁻¹ (f t)) (coord s x (t⁻¹ * s)) := by
    rw [eval_adj, Measure.ae_count_iff.mp (ha _ _) s]
    exact congrArg (π (α.val s⁻¹ (f t))) (Measure.ae_count_iff.mp (hu t (coord s x)) s)
  simp_rw [hv]
  rw [singleIntegral _ 1]
  · simp [(coord_apply s x).1]
  · intro t ht
    rw [(coord_apply s x).2 _ (by simpa using ht),map_zero]

private lemma compressedBound (W : H →ₗᵢ[ℂ] K) (T : K →L[ℂ] K) (S : H →L[ℂ] H)
    (he : ∀ y, W.toContinuousLinearMap.adjoint (T (W y)) = S y) : ‖S‖ ≤ ‖T‖ := by
  apply S.opNorm_le_bound (norm_nonneg _)
  intro y
  rw [← he]
  have hw : ‖W.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact W.norm_toContinuousLinearMap_le
  refine (ContinuousLinearMap.le_of_opNorm_le _ hw _).trans ?_
  · rw [one_mul]
    simpa using T.le_opNorm (W y)

private lemma embed (α : System A G) (hμ : Haar.Spec.LeftHaar (Measure.count : Measure G))
    (k : D →ₗ[ℂ] C) (R : Representation C L) (hr : Function.Injective R)
    (p : CovariantPair α L)
    (he : ∀ f ξ, R (k f) ξ = integrated Measure.count hμ p f ξ) :
    ∃ i : A →⋆ₙₐ[ℂ] C, (∀ a, R (i a) = p.val.1 a) ∧
      ∀ a, ∃ f : D, f 1 = a ∧ (∀ s, s ≠ 1 → f s = 0) ∧ i a = k f := by
  classical
  let d (a : A) : D :=
    ⟨⟨fun t => if t = 1 then a else 0, continuous_of_discreteTopology⟩,
      HasCompactSupport.of_support_subset_isCompact (isCompact_singleton (x := (1:G)))
        (by intro t ht; by_contra h; exact ht (ite_eq_right h))⟩
  have hd (a : A) : R (k (d a)) = p.val.1 a := by
    apply ContinuousLinearMap.ext
    intro ξ
    rw [he]
    unfold integrated
    rw [singleIntegral _ 1]
    · rw [show d a 1 = a from ite_eq_left rfl,map_one]; rfl
    · intro t ht
      rw [show d a t = 0 from ite_eq_right ht,map_zero]; rfl
  let i : A →⋆ₙₐ[ℂ] C :=
    { toFun := fun a => k (d a)
      map_zero' := hr (by rw [hd,map_zero,map_zero])
      map_add' := fun a b => hr (by rw [hd,map_add,map_add,hd,hd])
      map_smul' := fun c a => hr (by rw [hd,map_smul,map_smul,hd]; rfl)
      map_mul' := fun a b => hr (by rw [hd,map_mul,map_mul,hd,hd])
      map_star' := fun a => hr (by rw [hd,map_star,map_star,hd]) }
  exact ⟨i,hd,fun a => ⟨d a,ite_eq_left rfl,fun t ht => ite_eq_right ht,rfl⟩⟩

private lemma faithfulDiag (R : Representation C L) (hr : Function.Injective R)
    (x : C) (hx : Positive C x)
    (hz : ∀ s : G, ∀ y : H, (coord s).toContinuousLinearMap.adjoint (R x (coord s y)) = 0) :
    x = 0 := by
  obtain ⟨b,rfl⟩ := (ExpandedFA.CStar.OrderNormMonotonicity.star_square_characterization C x).mp hx
  have hb (s : G) (y : H) : R b (coord s y) = 0 := by
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    have h := congrArg (fun z => ⟪y,z⟫_ℂ) (hz s y)
    simp only [map_mul,map_star,mul_apply_eq_comp,inner_zero_right,
      ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap] at h
    change ⟪coord s y, (R b).adjoint (R b (coord s y))⟫_ℂ = 0 at h
    rwa [ContinuousLinearMap.adjoint_inner_right] at h
  have ha : (R b).adjoint = 0 := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro s
    rw [zero_apply,Measure.ae_count_iff.mp (Lp.coeFn_zero H 2 (Measure.count : Measure G)) s,← eval_adj]
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
    change ⟪R b (coord s y),ξ⟫_ℂ = _
    rw [hb,inner_zero_left,Pi.zero_apply,inner_zero_right]
  apply hr
  rw [map_mul,map_star,map_zero]
  change (R b).adjoint * R b = 0
  rw [ha,zero_mul]

private lemma modules (π : Representation A H) (hi : Function.Injective π)
    (R : Representation C L) (i : A →⋆ₙₐ[ℂ] C) (E : C →ₗ[ℂ] A)
    (ha : ∀ a ξ, R (i a) ξ 1 = π a (ξ 1))
    (hb : ∀ a y, R (i a) (coord 1 y) = coord (1 : G) (π a y))
    (hc : ∀ x y, R x (coord 1 y) 1 = π (E x) y) (a : A) (x : C) :
    E (i a * x) = a * E x ∧ E (x * i a) = E x * a := by
  constructor
  · apply hi
    apply ContinuousLinearMap.ext
    intro y
    rw [← hc,map_mul,map_mul,mul_apply_eq_comp,ha,hc]
    rfl
  · apply hi
    apply ContinuousLinearMap.ext
    intro y
    rw [← hc,map_mul,map_mul,mul_apply_eq_comp,hb,hc]
    rfl

theorem discrete : Spec.discrete.{u,v,w,z} := by
  intro A _ G _ _ _ _ _ _ α hμ H _ _ _ π hp hi C _ k hd hm hs hn
  obtain ⟨R,p,hr,reg,ha,he⟩ := realize α hμ π hp k hd hm hs hn
  obtain ⟨i,hip,hsupp⟩ := embed α hμ k R hr p he
  have normπ := (C02.Homomorphisms.quotientAndControl.2.2.1 _ _ π hi).norm_map_of_map_zero
    (map_zero π)
  let ev : CompactlySupportedContinuousMap G A →ₗ[ℂ] A :=
    { toFun := fun f => f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have bound (f : CompactlySupportedContinuousMap G A) : ‖ev f‖ ≤ ‖k f‖ := by
    change ‖f 1‖ ≤ _
    rw [← normπ,hn f _ (reg f)]
    apply compressedBound (coord (1 : G))
    intro y
    simpa using diagonal α hμ π f _ (reg f) 1 y
  obtain ⟨E,hcont,hE⟩ := extendLinear k hd ev bound
  have fixE (a : A) : E (i a) = a := by
    obtain ⟨f,hf,_,heq⟩ := hsupp a
    rw [heq,hE]; exact hf
  have ii : Function.Injective i := Function.LeftInverse.injective (g := E) fixE
  have diag (s : G) (x : C) (y : H) :
      (coord s).toContinuousLinearMap.adjoint (R x (coord s y)) = π (α.val s⁻¹ (E x)) y := by
    induction x using hd.induction_on
    · have cr := map_continuous R
      have ca := map_continuous (α.val s⁻¹)
      have cπ := map_continuous π
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · rename_i f
      rw [hE]
      exact diagonal α hμ π f _ (reg f) s y
  have compE (x : C) (y : H) :
      (coord (1:G)).toContinuousLinearMap.adjoint (R x (coord 1 y)) = π (E x) y := by
    simpa using diag 1 x y
  have ac (a : A) (ξ : Lp H 2 (Measure.count : Measure G)) : R (i a) ξ 1 = π a (ξ 1) := by
    rw [hip,ha]; simp
  have bc (a : A) (y : H) : R (i a) (coord 1 y) = coord (1:G) (π a y) := by
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro s
    by_cases h : s = 1
    · subst s
      rw [ac,(coord_apply _ _).1,(coord_apply _ _).1]
    · rw [hip,ha,(coord_apply _ _).2 _ h,(coord_apply _ _).2 _ h,map_zero]
  have bim := modules π hi R i E ac bc (by
    intro x y
    rw [← eval_adj]
    exact compE x y)
  let P : C →ₗ[ℂ] C :=
    { toFun := fun x => i (E x)
      map_add' := by intro x y; rw [map_add,map_add]
      map_smul' := by intro r x; rw [map_smul,map_smul]; rfl }
  have cpE := cp π hi R hr E (coord (1:G)) compE
  have iso := C02.Homomorphisms.quotientAndControl.2.2.1 _ _ i ii
  refine ⟨i,E,P,iso,C02.Homomorphisms.quotientAndControl.2.2.2 _ _ i,hsupp,hE,
    fun _ => rfl,⟨⟨fun x => ⟨E x,rfl⟩,?_,?_⟩,?_,?_⟩,?_,cpE,?_,R,coord,hr,reg,coord_apply,diag⟩
  · rintro _ ⟨a,rfl⟩
    exact congrArg i (fixE a)
  · rintro _ ⟨a,rfl⟩ x
    change i (E (i a * x)) = i a * i (E x) ∧ i (E (x * i a)) = i (E x) * i a
    rw [(bim a x).1,(bim a x).2,map_mul,map_mul]
    exact ⟨rfl,rfl⟩
  · intro x hx
    apply positiveMap i
    apply reflectPositive π hi
    apply (ExpandedFA.CStar.OrderNormMonotonicity.operator_quadratic_characterization _ _).mpr
    intro y
    rw [← compE,ContinuousLinearMap.adjoint_inner_right]
    exact (ExpandedFA.CStar.OrderNormMonotonicity.operator_quadratic_characterization _ _).mp
      (positiveMap R hx) (coord (1:G) y)
  · intro x
    change ‖i (E x)‖ ≤ _
    rw [iso.norm_map_of_map_zero (map_zero i),← normπ]
    exact (compressedBound _ _ _ (compE x)).trans
      (C02.Homomorphisms.quotientAndControl.2.1 _ _ R x)
  · intro x hx hz
    have h0 : E x = 0 := ii (hz.trans (map_zero i).symm)
    apply faithfulDiag R hr x hx
    intro s y
    rw [diag,h0,map_zero,map_zero,zero_apply]
  · let := CStarAlgebra.spectralOrder A
    let := CStarAlgebra.spectralOrderedRing A
    let := CStarAlgebra.spectralOrder C
    let := CStarAlgebra.spectralOrderedRing C
    intro n X hX
    exact positiveMap (CStarMatrix.mapₙₐ i) (cpE n X hX)


/-- The Haar witness in the regular representation interface exists for every
discrete group, including uncountable groups. -/
theorem countingHaar (G : Type v) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [DiscreteTopology G] :
    Haar.Spec.LeftHaar (Measure.count : Measure G) := by
  refine ⟨?_,⟨?_,?_,?_⟩,fun a E _ => Measure.count_injective_image (mul_right_injective a) E⟩
  · intro h
    have h1 := Measure.count_singleton (1:G)
    rw [h] at h1
    simp at h1
  · intro K hK
    exact Measure.count_apply_lt_top.mpr (isCompact_iff_finite.mp hK)
  · intro E _
    exact le_antisymm (le_iInf fun U => le_iInf fun h => le_iInf fun _ => measure_mono h)
      (iInf_le_of_le E (iInf_le_of_le subset_rfl (iInf_le _ (isOpen_discrete E))))
  · intro E _
    apply le_antisymm _ (iSup_le fun K => iSup_le fun h => iSup_le fun _ => measure_mono h)
    rcases E.finite_or_infinite with h|h
    · exact le_iSup_of_le E (le_iSup_of_le subset_rfl (le_iSup_of_le h.isCompact le_rfl))
    · rw [Measure.count_apply_infinite h,← ENNReal.iSup_natCast]
      apply iSup_le
      intro n
      obtain ⟨t,ht,hn⟩ := h.exists_subset_card_eq n
      refine le_iSup_of_le (t : Set G) (le_iSup_of_le ht (le_iSup_of_le t.finite_toSet.isCompact ?_))
      rw [Measure.count_apply_finset,hn]
end IndexGeometry.AN10.D02.Expectation
