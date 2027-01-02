import MathGenome.Internal.LinearPDE.P201.Elliptic.NewtonHessian
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSemilinearInterior
import MathGenome.Internal.FourierSobolev.P102.Sobolev.LipschitzExtension
import MathGenome.Internal.FourierSobolev.P102.Sobolev.MorreyWhole
import MathGenome.Internal.FourierSobolev.P102.U4.ChainProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
open scoped ContDiff Topology
namespace IndexGeometry.GEO12.ASD.Obstruction.Bootstrap
set_option maxHeartbeats 1000000
section Parameters
open Filter Asymptotics
variable {J E H I K : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Linear equations on the data, and linear tests identifying the output. -/
structure TestLift (c : K → E →L[ℝ] ℝ) (u : I → E →L[ℝ] ℝ) (v : I → H →L[ℝ] ℝ)
    (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  solve : ∀ x, (∀ k, c k x = 0) → ∃ y, ∀ i, v i y = u i x
  bound : ∀ x y, (∀ k, c k x = 0) → (∀ i, v i y = u i x) → ‖y‖ ≤ C * ‖x‖

variable {c : K → E →L[ℝ] ℝ} {u : I → E →L[ℝ] ℝ} {v : I → H →L[ℝ] ℝ} {C : ℝ}

def evalTests (J : Type) [NormedAddCommGroup J] [NormedSpace ℝ J]
    (u : I → E →L[ℝ] ℝ) (i : I × J) : (J →L[ℝ] E) →L[ℝ] ℝ :=
  (u i.1).comp (ContinuousLinearMap.apply ℝ E i.2)

lemma TestLift.derivative (h : TestLift c u v C) (J : Type)
    [NormedAddCommGroup J] [NormedSpace ℝ J] :
    TestLift (evalTests J c) (evalTests J u) (evalTests J v) C := by
  have sep {a b : H} (e : ∀ i, v i a = v i b) : a = b := by
    have h0 := h.bound 0 (a-b) (fun k => map_zero _) (fun i => by rw [map_sub,e,sub_self,map_zero])
    simpa [sub_eq_zero] using h0
  refine ⟨h.nonneg,?_,?_⟩
  · intro L hl
    choose f hf using fun t : J => h.solve (L t) (fun k => hl (k,t))
    let g : J →ₗ[ℝ] H :=
      { toFun := f
        map_add' := fun a b => sep (fun i => by rw [hf,map_add,map_add,map_add,hf,hf])
        map_smul' := fun a b => sep (fun i => by
          simp only [hf,map_smul,RingHom.id_apply]) }
    have hg (t : J) : ‖g t‖ ≤ C * ‖L‖ * ‖t‖ := by
      rw [mul_assoc]
      exact (h.bound (L t) (f t) (fun k => hl (k,t)) (hf t)).trans
        (mul_le_mul_of_nonneg_left (L.le_opNorm t) h.nonneg)
    exact ⟨g.mkContinuous _ hg,fun i => hf i.2 i.1⟩
  · intro L R hl hr
    apply R.opNorm_le_bound (mul_nonneg h.nonneg (norm_nonneg _))
    intro t
    rw [mul_assoc]
    exact (h.bound (L t) (R t) (fun k => hl (k,t)) (fun i => hr (i,t))).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm t) h.nonneg)

variable {O : Set J} {f : J → E} {a : J → H}

theorem TestLift.smooth (h : TestLift c u v C) (ho : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hc : ∀ x ∈ O, ∀ k, c k (f x) = 0)
    (ha : ∀ x ∈ O, ∀ i, v i (a x) = u i (f x)) : ContDiffOn ℝ ∞ a O := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing E H I K with
  | _ =>
    have hd := h.derivative J
    have hf' := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf
    have df (x) (hx : x ∈ O) := (hf'.1.differentiableAt (ho.mem_nhds hx)).hasFDerivAt
    have dc (x) (hx : x ∈ O) (k : K × J) : evalTests J c k (fderiv ℝ f x) = 0 := by
      have hz : HasFDerivAt (fun _ : J => (0:ℝ))
          ((c k.1).comp (fderiv ℝ f x)) x :=
        ((c k.1).hasFDerivAt.comp x (df x hx)).congr_of_eventuallyEq
          ((ho.eventually_mem hx).mono fun y hy => (hc y hy k.1).symm)
      exact DFunLike.congr_fun (hz.unique (hasFDerivAt_const _ _)) k.2
    have da (x) (hx : x ∈ O) :
        HasFDerivAt a (fderiv ℝ a x) x ∧
        ∀ i, evalTests J v i (fderiv ℝ a x) = evalTests J u i (fderiv ℝ f x) := by
      obtain ⟨L,hL⟩ := hd.solve _ (dc x hx)
      have hl : HasFDerivAt a L x := by
        apply HasFDerivAt.of_isLittleO
        refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨C,?_⟩) (df x hx).isLittleO
        filter_upwards [ho.mem_nhds hx] with y hy
        apply h.bound
        · intro k
          have eq : c k (fderiv ℝ f x (y-x)) = 0 := dc x hx (k,y-x)
          rw [map_sub,map_sub,hc y hy,hc x hx,eq,sub_zero,sub_zero]
        · intro i
          have eq : v i (L (y-x)) = u i (fderiv ℝ f x (y-x)) := hL (i,y-x)
          rw [map_sub,map_sub,ha y hy,ha x hx,eq,map_sub (u i),map_sub (u i)]
      rw [hl.fderiv]
      exact ⟨hl,hL⟩
    have diff : DifferentiableOn ℝ a O := fun x hx =>
      (da x hx).1.differentiableAt.differentiableWithinAt
    first
    | exact contDiffOn_zero.mpr diff.continuousOn
    | rename_i m ih _ _ _ _
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
      exact ⟨diff,by simp,ih hd hf'.2 dc (fun x hx => (da x hx).2)⟩

end Parameters
/-- An interior estimate on a linear space of compatible data transports
smooth dependence. The compatible data need not form a closed subspace.
No derivatives of the differential equation in the parameters are needed. -/
theorem smoothByEstimate {D E H J : Type} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    (input : D →ₗ[ℝ] E) (out : D →ₗ[ℝ] H)
    (bd : ∃ C : ℝ, ∀ x, ‖out x‖ ≤ C * ‖input x‖)
    {O : Set J} (ho : IsOpen O) (d : J → D)
    (sm : ContDiffOn ℝ ∞ (fun x => input (d x)) O) :
    ContDiffOn ℝ ∞ (fun x => out (d x)) O := by
  let W := (LinearMap.range input).topologicalClosure
  haveI : IsClosed (W : Set E) := (LinearMap.range input).isClosed_topologicalClosure
  let e : D →ₗ[ℝ] W := input.codRestrict W (fun x =>
    (LinearMap.range input).le_topologicalClosure (LinearMap.mem_range_self input x))
  have dense : DenseRange e := by
    intro x
    apply closure_subtype.mpr
    rw [← Set.range_comp]
    exact x.property
  let c := fun f : (E ⧸ W) →L[ℝ] ℝ => f.comp W.mkQL
  let u := fun f : E →L[ℝ] ℝ => f
  let v := fun f : E →L[ℝ] ℝ => f.comp W.subtypeL
  have lift : TestLift c u v 1 := by
    refine ⟨zero_le_one,?_,?_⟩
    · intro x hx
      have mem : x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp
        (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
          (x := W.mkQL x) hx)
      exact ⟨⟨x,mem⟩,fun _ => rfl⟩
    · intro x y _ hy
      have eq : (y : E) = x := (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr hy
      rw [one_mul,← eq]
      exact le_rfl
  have s : ContDiffOn ℝ ∞ (fun x => e (d x)) O := by
    refine lift.smooth ho sm ?_ (fun _ _ _ => rfl)
    intro x _ f
    change f (Submodule.Quotient.mk (p := W) (input (d x))) = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr (show input (d x) ∈ W from (e (d x)).property),map_zero]
  exact ((out.extendOfNorm e).contDiff.comp_contDiffOn s).congr fun x _ =>
    (LinearMap.extendOfNorm_eq (f := out) dense bd (d x)).symm

namespace Interior
open Set MeasureTheory P201Specs P201Specs.Elliptic.LocalW2p InteriorLp
open scoped ENNReal NNReal

variable {Ω U V : Domain 4} {s : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
abbrev Field (Ω : Domain 4) (p : ℝ≥0∞) := P201Specs.Lp ℝ Ω p
abbrev Inputs (Ω : Domain 4) (p : ℝ≥0∞) (s : ℕ) :=
  (Fin s → Field Ω p) × (Fin s → Field Ω p)

def reg (Ω : Domain 4) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Field Ω p →ₗ[ℝ] Distribution ℝ Ω where
  toFun x := regularDistribution Ω x
  map_add' x y := by
    ext φ
    simp only [ContinuousLinearMap.add_apply, regularDistribution, P102.U4.regularLp_pairing,
      map_add]
  map_smul' a x := by
    ext φ
    simp only [ContinuousLinearMap.smul_apply, regularDistribution, P102.U4.regularLp_pairing,
      map_smul, RingHom.id_apply]

def mulDist (a : SmoothCoefficient ℝ Ω) :
    Distribution ℝ Ω →ₗ[ℝ] Distribution ℝ Ω where
  toFun := distributionMultiply a
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def operator (L : System Ω s) (k : Fin s) :
    (Fin s → Distribution ℝ Ω) →ₗ[ℝ] Distribution ℝ Ω :=
  -(∑ i, ∑ j, (mulDist (L.a i j)).comp ((diffLinear Ω {i,j}).comp (LinearMap.proj k))) +
    ∑ l, ((∑ i, (mulDist (L.b k l i)).comp ((diffLinear Ω {i}).comp (LinearMap.proj l))) +
      (mulDist (L.c k l)).comp (LinearMap.proj l))

theorem operator_apply (L : System Ω s) (k : Fin s) (u : Fin s → Distribution ℝ Ω) :
    operator L k u = L.apply u k := by
  simp only [operator, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  rfl

def equation (L : System Ω s) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Inputs Ω p s →ₗ[ℝ] (Fin s → Distribution ℝ Ω) :=
  LinearMap.pi fun k =>
    (operator L k).comp (LinearMap.pi fun j =>
      (reg Ω p).comp ((LinearMap.proj j).comp (LinearMap.fst ℝ _ _))) -
    (reg Ω p).comp ((LinearMap.proj k).comp (LinearMap.snd ℝ _ _))

theorem compatible (L : System Ω s) (x : Inputs Ω p s) :
    x ∈ LinearMap.ker (equation L p) ↔
      ∀ k, L.apply (fun l => regularDistribution Ω (x.1 l)) k =
        regularDistribution Ω (x.2 k) := by
  rw [LinearMap.mem_ker, funext_iff]
  simp only [equation, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    operator_apply, LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    Pi.zero_apply, sub_eq_zero]
  rfl

theorem lpBound (h : U ≤ Ω) (u : Field Ω p) :
    (eLpNorm u p (domainMeasure U)).toReal ≤ ‖u‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl))

theorem estimateInput {C : ℝ} (hc : 0 ≤ C) (h : U ≤ Ω)
    (x : Inputs Ω p s)
    (he : Estimate V U p C (fun k => x.1 k) (fun k => x.2 k)) :
    ∃ w : Fin s → W ℝ V 2 p, (∀ k, RepresentsOn (x.1 k) (w k)) ∧
      ‖w‖ ≤ (C * (s * 2)) * ‖x‖ := by
  obtain ⟨w,hw,hb⟩ := he
  refine ⟨w,hw,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro k
  refine (Finset.single_le_sum (f := fun l => ‖w l‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans (hb.trans ?_)
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    _ ≤ ∑ _ : Fin s, (‖x‖ + ‖x‖) := by
      apply Finset.sum_le_sum
      intro l _
      exact add_le_add ((lpBound h (x.2 l)).trans
        ((norm_le_pi_norm x.2 l).trans (norm_snd_le x)))
        ((lpBound h (x.1 l)).trans ((norm_le_pi_norm x.1 l).trans (norm_fst_le x)))
    _ = _ := by simp [nsmul_eq_mul]; ring


open P102.U4 (sobolevUnderlying sobolevUnderlying_injective)

theorem linearOutput (L : System Ω s) (h : V ≤ Ω) {C : ℝ}
    (solve : ∀ x : LinearMap.ker (equation L p),
      ∃ w : Fin s → W ℝ V 2 p, (∀ k, RepresentsOn (x.val.1 k) (w k)) ∧
        ‖w‖ ≤ C * ‖x.val‖) :
    ∃ T : LinearMap.ker (equation L p) →ₗ[ℝ] (Fin s → W ℝ V 2 p),
      (∀ x k, RepresentsOn (x.val.1 k) (T x k)) ∧ ∀ x, ‖T x‖ ≤ C * ‖x.val‖ := by
  choose f hf hb using solve
  have le : domainMeasure V ≤ domainMeasure Ω := Measure.restrict_mono h le_rfl
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ },hf,hb⟩
  · intro x y
    funext k
    apply sobolevUnderlying_injective V 2 p
    apply Lp.ext
    refine (hf (x+y) k).1.trans ?_
    change (⇑(x.val.1 k + y.val.1 k)) =ᵐ[domainMeasure V]
      ⇑(sobolevUnderlying (f x k) + sobolevUnderlying (f y k))
    refine Filter.EventuallyEq.trans (ae_mono le (Lp.coeFn_add (x.val.1 k) (y.val.1 k))) (Filter.EventuallyEq.trans ?_
      (Lp.coeFn_add (sobolevUnderlying (f x k)) (sobolevUnderlying (f y k))).symm)
    exact (hf x k).1.symm.add (hf y k).1.symm
  · intro a x
    funext k
    apply sobolevUnderlying_injective V 2 p
    apply Lp.ext
    refine (hf (a • x) k).1.trans ?_
    change (⇑(a • x.val.1 k)) =ᵐ[domainMeasure V] ⇑(a • sobolevUnderlying (f x k))
    refine Filter.EventuallyEq.trans (ae_mono le (Lp.coeFn_smul a (x.val.1 k))) (Filter.EventuallyEq.trans ?_
      (Lp.coeFn_smul a (sobolevUnderlying (f x k))).symm)
    filter_upwards [(hf x k).1] with z hz
    exact congrArg (a • ·) hz.symm

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] {O : Set J}

theorem smoothOnSubspace {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (D : Submodule ℝ E) (T : D → H) {C : ℝ} (hT : ∀ x, ‖T x‖ ≤ C * ‖x.val‖)
    (ha : ∀ x y, T (x+y) = T x + T y) (hs : ∀ (c : ℝ) x, T (c • x) = c • T x)
    (ho : IsOpen O) (d : J → D) (sm : ContDiffOn ℝ ∞ (fun h => (d h).val) O) :
    ContDiffOn ℝ ∞ (fun h => T (d h)) O :=
  smoothByEstimate D.subtype (H := H) { toFun := T, map_add' := ha, map_smul' := hs } ⟨C,hT⟩ ho d sm

theorem smoothLinearSystem (L : System Ω s)
    (hVU : RelativelyCompactIn V U) (hUΩ : RelativelyCompactIn U Ω)
    {lam B : ℝ} (hl : 0 < lam) (hb : 0 ≤ B)
    (ell : L.EllipticOn U lam) (bd : L.BoundedOn U B)
    (hp : 1 < p.toReal) (ho : IsOpen O)
    (x : J → Inputs Ω p s) (sm : ContDiffOn ℝ ∞ x O)
    (eq : ∀ h ∈ O, ∀ k, L.apply (fun l => regularDistribution Ω ((x h).1 l)) k =
      regularDistribution Ω ((x h).2 k)) :
    ∃ w : J → Fin s → W ℝ V 2 p, ContDiffOn ℝ ∞ w O ∧
      ∀ h ∈ O, ∀ k, RepresentsOn ((x h).1 k) (w h k) := by
  classical
  have sub : U ≤ Ω := fun _ hz => hUΩ.2 (subset_closure hz)
  have sub' : V ≤ Ω := fun _ hz => sub (hVU.2 (subset_closure hz))
  have localLp (u : Field Ω p) : LocallyMemLp Ω p u :=
    fun _ hd => (Lp.memLp u).mono_measure
      (Measure.restrict_mono (fun _ hz => hd.2 (subset_closure hz)) le_rfl)
  have est : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : LinearMap.ker (equation L p),
      Estimate V U p C (fun k => y.val.1 k) (fun k => y.val.2 k) := by
    obtain ⟨a,ha,he⟩ : ∃ a : ℝ, 1 < a ∧ ENNReal.ofReal a = p :=
      ⟨_,hp,ENNReal.ofReal_toReal (fun e => by norm_num [e] at hp)⟩
    subst p
    have aux := uniformInterior 4 s (by decide) a ha Ω V U hVU hUΩ lam B hl hb
    obtain ⟨C,hC,H⟩ := aux
    exact ⟨C,hC,fun y => H L ell bd _ _ (fun _ => localLp _) (fun _ => localLp _)
      ((compatible L y.val).mp y.property)⟩
  obtain ⟨C,hC,H⟩ := est
  obtain ⟨T,hT,bT⟩ := linearOutput L sub' (p := p) (C := C * (s * 2))
    (fun y => estimateInput hC sub y.val (H y))
  let d : J → LinearMap.ker (equation L p) := fun h =>
    if e : h ∈ O then ⟨x h,(compatible L _).mpr (eq h e)⟩ else 0
  have hd (h) (e : h ∈ O) : (d h).val = x h := by simp [d,e]
  refine ⟨fun h => T (d h),?_,?_⟩
  · exact smoothOnSubspace (E := Inputs Ω p s) (H := Fin s → W ℝ V 2 p)
      (LinearMap.ker (equation L p)) (fun y => T y) (C := C * (s * 2))
      (fun y => bT y) (fun y z => map_add T y z) (fun a y => map_smul T a y) ho d (sm.congr hd)
  intro h e k
  have ht := hT (d h) k
  rw [hd h e] at ht
  exact ht


open P102.U4 (coefficientPartial)

def partialSystem (L : System Ω s) (i : Fin 4) : System Ω s where
  a j k := coefficientPartial i (L.a j k)
  b k l j := coefficientPartial i (L.b k l j)
  c k l := coefficientPartial i (L.c k l)

theorem partialTerm (a : SmoothCoefficient ℝ Ω) (i : Fin 4) (α : MultiIndex 4)
    (T : Distribution ℝ Ω) :
    diffLinear Ω {i} (distributionMultiply a (distributionDerivative α T)) =
      distributionMultiply (coefficientPartial i a) (distributionDerivative α T) +
      distributionMultiply a (distributionDerivative α (diffLinear Ω {i} T)) := by
  have comm := (P102.U4.derivative_add 4 ℝ Ω {i} α T).symm.trans
    ((congrArg (fun β => distributionDerivative β T) (add_comm _ _)).trans
      (P102.U4.derivative_add 4 ℝ Ω α {i} T))
  exact (P102.U4.distributionMultiplier_productRule a (distributionDerivative α T) i).trans
    (congrArg (fun S => distributionMultiply (coefficientPartial i a)
      (distributionDerivative α T) + distributionMultiply a S) comm)

theorem partialApply (L : System Ω s) (u : Fin s → Distribution ℝ Ω) (k : Fin s)
    (i : Fin 4) :
    diffLinear Ω {i} (L.apply u k) = (partialSystem L i).apply u k +
      L.apply (fun l => diffLinear Ω {i} (u l)) k := by
  have zeroTerm (a : SmoothCoefficient ℝ Ω) (T : Distribution ℝ Ω) :
      diffLinear Ω {i} (distributionMultiply a T) =
        distributionMultiply (coefficientPartial i a) T +
          distributionMultiply a (diffLinear Ω {i} T) :=
    P102.U4.distributionMultiplier_productRule a T i
  simp only [System.apply, partialSystem, map_add, map_neg, map_sum, partialTerm]
  simp only [zeroTerm,
    Finset.sum_add_distrib]
  abel

theorem boundSystem (L : System Ω s) (hc : RelativelyCompactIn U Ω) :
    ∃ B, 0 ≤ B ∧ L.BoundedOn U B := by
  let I := (Fin 4 × Fin 4) ⊕ (Fin s × Fin s × Fin 4) ⊕ (Fin s × Fin s)
  let g : I → SmoothCoefficient ℝ Ω :=
    Sum.elim (fun t => L.a t.1 t.2)
      (Sum.elim (fun t => L.b t.1 t.2.1 t.2.2) (fun t => L.c t.1 t.2))
  have bounds (i : I × Fin 3) : ∃ C : ℝ, ∀ x ∈ closure (U : Set (Space 4)),
      ‖iteratedFDeriv ℝ i.2.val (g i.1).val x‖ ≤ C :=
    hc.1.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv (g i.1).property Ω.isOpen
        (k := i.2.val) (by simp)).mono hc.2)
  choose C hC using bounds
  let B := ∑ i, |C i|
  have all (i : I) : JetBound U B (g i) := by
    intro x hx m hm
    let j : I × Fin 3 := (i,⟨m,by omega⟩)
    exact (hC j x (subset_closure hx)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
  exact ⟨B,Finset.sum_nonneg fun _ _ => abs_nonneg _,fun i j => all (.inl (i,j)),
    fun k l i => all (.inr (.inl (k,l,i))),fun k l => all (.inr (.inr (k,l)))⟩

theorem restrictApply (L : System Ω s) (sub : U ≤ Ω)
    (u : Fin s → Distribution ℝ Ω) (k : Fin s) :
    P102.U4.distributionRestriction sub (L.apply u k) =
      (L.onDomain sub).apply (fun l => P102.U4.distributionRestriction sub (u l)) k := by
  have mul (a : SmoothCoefficient ℝ Ω) (T : Distribution ℝ Ω) :
      P102.U4.distributionRestriction sub (distributionMultiply a T) =
        distributionMultiply (cutCoeff sub a) (P102.U4.distributionRestriction sub T) :=
    restrictProduct sub a T
  have der (α : MultiIndex 4) (T : Distribution ℝ Ω) :
      P102.U4.distributionRestriction sub (distributionDerivative α T) =
        distributionDerivative α (P102.U4.distributionRestriction sub T) :=
    P201.Elliptic.LocalW2p.restrict_derivative sub T α
  simp only [System.apply, System.onDomain, map_add, map_neg, map_sum, mul, der]


abbrev Family (J : Type) (Ω : Domain 4) := J → Distribution ℝ Ω

def LocalLp (O : Set J) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Family J Ω) : Prop :=
  ∀ V : Domain 4, ∀ hv : RelativelyCompactIn V Ω,
    ∃ v : J → Field V p, ContDiffOn ℝ ∞ v O ∧
      ∀ h ∈ O, P102.U4.distributionRestriction (show V ≤ Ω from
        fun _ hx => by exact hv.2 (subset_closure hx))
          (u h) = reg V p (v h)

def Regular (O : Set J) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Family J Ω) (n : ℕ) : Prop :=
  ∀ α : MultiIndex 4, α.card ≤ n → LocalLp O p (fun h => distributionDerivative α (u h))

def LocalElliptic (L : System Ω s) : Prop :=
  ∀ U : Domain 4, RelativelyCompactIn U Ω → ∃ lam, 0 < lam ∧ L.EllipticOn U lam

def applied (L : System Ω s) (u : Fin s → Family J Ω) (k : Fin s) : Family J Ω :=
  fun h => L.apply (fun l => u l h) k

theorem smoothProjection {w : J → Fin s → W ℝ V 2 p} (hw : ContDiffOn ℝ ∞ w O)
    (k : Fin s) (α : P102.U4.SobolevIndex 4 2) :
    ContDiffOn ℝ ∞ (fun h => P102.U4.sobolevDerivative (w h k) α) O := by
  let l : W ℝ V 2 p →L[ℝ] Field V p :=
    (PiLp.proj 1 (fun _ : P102.U4.SobolevIndex 4 2 => Field V p) α).comp
      (P102.U4.sobolevSubmodule ℝ V 2 p).subtypeL
  exact l.contDiff.comp_contDiffOn (contDiffOn_pi.mp hw k)

theorem localGain (L : System Ω s) (ell : LocalElliptic L)
    (hp : 1 < p.toReal) (ho : IsOpen O) (u : Fin s → Family J Ω)
    (hu : ∀ k, LocalLp O p (u k)) (hf : ∀ k, LocalLp O p (applied L u k)) :
    ∀ k, Regular O p (u k) 2 := by
  intro k α hα V hV
  obtain ⟨U,hU,hVU⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open hV.1 hV.2
  obtain ⟨D,hD,hUD⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open hU.1 hU.2
  have sd : D ≤ Ω := fun _ hx => hD.2 (subset_closure hx)
  have sv : V ≤ D := fun _ hx => hUD (subset_closure (hVU (subset_closure hx)))
  choose a sa ea using fun l => hu l D hD
  choose b sb eb using fun l => hf l D hD
  let x : J → Inputs D p s := fun h => (fun l => a l h,fun l => b l h)
  have sx : ContDiffOn ℝ ∞ x O :=
    (contDiffOn_pi.mpr sa).prodMk (contDiffOn_pi.mpr sb)
  obtain ⟨lam,hl,he⟩ := ell U hU
  obtain ⟨B,hB,hb⟩ := boundSystem L hU
  have eq (h) (hh : h ∈ O) (j : Fin s) :
      (L.onDomain sd).apply (fun l => regularDistribution D ((x h).1 l)) j =
        regularDistribution D ((x h).2 j) := by
    change (L.onDomain sd).apply (fun l => reg D p (a l h)) j = reg D p (b j h)
    simp only [← ea _ h hh, ← eb j h hh, applied]
    exact (restrictApply L sd (fun l => u l h) j).symm
  obtain ⟨w,sw,ew⟩ := smoothLinearSystem (L.onDomain sd) (V := V) (U := U)
    ⟨hV.1,hVU⟩ ⟨hU.1,hUD⟩ hl hB he hb hp ho x sx eq
  let β : P102.U4.SobolevIndex 4 2 := ⟨α,hα⟩
  refine ⟨_,smoothProjection sw k β,?_⟩
  intro h hh
  have comp : P102.U4.distributionRestriction (sv.trans sd) (u k h) =
      P102.U4.distributionRestriction sv (P102.U4.distributionRestriction sd (u k h)) := by
    ext φ
    change u k h (P102.U4.zeroExtension ℝ (sv.trans sd) φ) =
      u k h (P102.U4.zeroExtension ℝ sd (P102.U4.zeroExtension ℝ sv φ))
    congr 1
    ext z
    rw [(P102.U4.zeroExtensionProperties 4 ℝ V Ω _ _).1,
      (P102.U4.zeroExtensionProperties 4 ℝ D Ω _ _).1,
      (P102.U4.zeroExtensionProperties 4 ℝ V D _ _).1]
  refine (P201.Elliptic.LocalW2p.restrict_derivative (sv.trans sd) _ α).trans ?_
  change distributionDerivative α (P102.U4.distributionRestriction (sv.trans sd) (u k h)) = _
  rw [comp,ea k h hh]
  have rr : P102.U4.distributionRestriction sv (reg D p (a k h)) =
      regularDistribution V (a k h) :=
    P201.Weyl.regular_restriction sv _ (P102.U4.domainLp_locallyIntegrable D p _)
  rw [rr]
  exact (ew h hh k).2.2 β


variable {u v : Family J Ω} {n : ℕ}

theorem LocalLp.add (hu : LocalLp O p u) (hv : LocalLp O p v) :
    LocalLp O p (u + v) := by
  intro V hV
  obtain ⟨a,sa,ea⟩ := hu V hV
  obtain ⟨b,sb,eb⟩ := hv V hV
  refine ⟨a+b,sa.add sb,fun h hh => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,map_add,ea h hh,eb h hh,map_add]

theorem LocalLp.sub (hu : LocalLp O p u) (hv : LocalLp O p v) :
    LocalLp O p (u - v) := by
  intro V hV
  obtain ⟨a,sa,ea⟩ := hu V hV
  obtain ⟨b,sb,eb⟩ := hv V hV
  refine ⟨a-b,sa.sub sb,fun h hh => ?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,map_sub,ea h hh,eb h hh,map_sub]

theorem coefficientMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : SmoothCoefficient ℝ Ω)
    (hc : RelativelyCompactIn V Ω) :
    ∃ l : Field V p →L[ℝ] Field V p, ∀ x,
      reg V p (l x) = mulDist (cutCoeff (show V ≤ Ω from
        fun _ hx => hc.2 (subset_closure hx)) g) (reg V p x) := by
  have sub : V ≤ Ω := fun _ hx => hc.2 (subset_closure hx)
  obtain ⟨B,hB⟩ := hc.1.exists_bound_of_continuousOn (g.property.continuousOn.mono hc.2)
  have m (x : Field V p) := coefficientLp g (Lp.memLp x) sub
    (le_max_left 0 B) (fun z hz => (hB z (subset_closure hz)).trans (le_max_right _ _))
  let f : Field V p → Field V p := fun x => (m x).1.toLp _
  have eq (x : Field V p) : reg V p (f x) = mulDist (cutCoeff sub g) (reg V p x) := by
    have h : LocallyMemLp V p x := fun _ h =>
      (Lp.memLp x).mono_measure (Measure.restrict_mono (fun _ hz => h.2 (subset_closure hz)) le_rfl)
    have hh : LocallyMemLp V p (g.val * ⇑x) := fun _ h =>
      (m x).1.mono_measure (Measure.restrict_mono (fun _ hz => h.2 (subset_closure hz)) le_rfl)
    exact ((P102.U4.regular_injectivity 4 ℝ V _ _
      (P102.U4.domainLp_locallyIntegrable V p (f x)) (hh.locallyIntegrableOn Fact.out)).mpr
        (m x).1.coeFn_toLp).trans (localProduct Fact.out (cutCoeff sub g) h).2
  have inj : Function.Injective (reg V p) := P102.U4.regularLp_injective V p
  let l : Field V p →ₗ[ℝ] Field V p :=
    { toFun := f
      map_add' := fun a b => inj (by rw [eq,map_add,map_add,map_add,eq,eq])
      map_smul' := fun c a => inj (by rw [eq,map_smul,map_smul,map_smul,eq,RingHom.id_apply]) }
  refine ⟨l.mkContinuous (max 0 B) ?_,eq⟩
  intro x
  change ‖(m x).1.toLp _‖ ≤ _
  rw [Lp.norm_toLp,Lp.norm_def]
  exact (m x).2

theorem LocalLp.mul (hu : LocalLp O p u) (g : SmoothCoefficient ℝ Ω) :
    LocalLp O p (fun h => distributionMultiply g (u h)) := by
  intro V hV
  obtain ⟨a,sa,ea⟩ := hu V hV
  obtain ⟨l,hl⟩ := coefficientMap p g hV
  refine ⟨_,l.contDiff.comp_contDiffOn sa,fun h hh => ?_⟩
  rw [Function.comp_apply,hl,← ea h hh]
  exact restrictProduct _ _ _


def deriv (α : MultiIndex 4) (u : Family J Ω) : Family J Ω :=
  fun h => distributionDerivative α (u h)

theorem deriv_zero (u : Family J Ω) : deriv 0 u = u :=
  funext fun h => P102.U4.derivative_zero 4 ℝ Ω (u h)

theorem deriv_add (α β : MultiIndex 4) (u : Family J Ω) :
    deriv (α+β) u = deriv α (deriv β u) :=
  funext fun h => P102.U4.derivative_add 4 ℝ Ω α β (u h)

theorem Regular.base (hu : Regular O p u n) : LocalLp O p u := by
  rw [← deriv_zero u]
  exact hu 0 (by simp)

theorem Regular.lower (hu : Regular O p u (n+1)) : Regular O p u n :=
  fun α hα => hu α (Nat.le_succ_of_le hα)

theorem Regular.diff (hu : Regular O p u (n+1)) (i : Fin 4) :
    Regular O p (deriv {i} u) n := by
  intro α hα
  change LocalLp O p (deriv α (deriv {i} u))
  rw [← deriv_add]
  exact hu _ (by simp [hα])

theorem ofDiff (hu : LocalLp O p u) (hd : ∀ i : Fin 4, Regular O p (deriv {i} u) n) :
    Regular O p u (n+1) := by
  intro α hα
  change LocalLp O p (deriv α u)
  induction α using Multiset.induction_on with
  | empty => rwa [deriv_zero]
  | cons i α _ =>
    rw [show i ::ₘ α = α + {i} from (Multiset.singleton_add i α).symm.trans (add_comm _ _),deriv_add]
    exact hd i _ (by simpa using hα)

theorem Regular.add (hu : Regular O p u n) (hv : Regular O p v n) :
    Regular O p (u+v) n := by
  intro α hα
  have e : deriv α (u+v) = deriv α u + deriv α v :=
    funext fun h => map_add (diffLinear Ω α) (u h) (v h)
  change LocalLp O p (deriv α (u+v))
  rw [e]
  exact (hu α hα).add (hv α hα)

theorem Regular.sub (hu : Regular O p u n) (hv : Regular O p v n) :
    Regular O p (u-v) n := by
  intro α hα
  have e : deriv α (u-v) = deriv α u - deriv α v :=
    funext fun h => map_sub (diffLinear Ω α) (u h) (v h)
  change LocalLp O p (deriv α (u-v))
  rw [e]
  exact (hu α hα).sub (hv α hα)

theorem Regular.mul (hu : Regular O p u n) (g : SmoothCoefficient ℝ Ω) :
    Regular O p (fun h => distributionMultiply g (u h)) n := by
  induction n generalizing u g with
  | zero =>
    intro α hα
    have e : α = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hα)
    subst α
    change LocalLp O p (deriv 0 _)
    rw [deriv_zero]
    exact hu.base.mul g
  | succ n ih =>
    refine ofDiff (hu.base.mul g) (fun i => ?_)
    have e : deriv {i} (fun h => distributionMultiply g (u h)) =
        (fun h => distributionMultiply (coefficientPartial i g) (u h)) +
        (fun h => distributionMultiply g (deriv {i} u h)) :=
      funext fun h => P102.U4.distributionMultiplier_productRule g (u h) i
    rw [e]
    exact (ih hu.lower _).add (ih (hu.diff i) _)

theorem regularZero : Regular O p (0 : Family J Ω) n := by
  intro α _ V _
  refine ⟨fun _ => 0,contDiffOn_const,fun h _ => ?_⟩
  change P102.U4.distributionRestriction _ (diffLinear Ω α 0) = reg V p 0
  rw [map_zero,map_zero,map_zero]

theorem regularSum {I : Type} [Fintype I] (v : I → Family J Ω)
    (hv : ∀ i, Regular O p (v i) n) :
    Regular O p (fun h => ∑ i, v i h) n := by
  classical
  suffices ∀ t : Finset I, Regular O p (fun h => ∑ i ∈ t, v i h) n from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact regularZero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv i).add ih

theorem regularApplied (L : System Ω s) (u : Fin s → Family J Ω)
    (hu : ∀ l, Regular O p (u l) (n+2)) (k : Fin s) :
    Regular O p (applied L u k) n := by
  have dd (i j : Fin 4) : Regular O p (deriv {i,j} (u k)) n := by
    rw [show ({i,j} : MultiIndex 4) = {i}+{j} from rfl,deriv_add]
    exact ((hu k).diff j).diff i
  have ha := regularSum (fun i : Fin 4 => fun h => ∑ j,
      distributionMultiply (L.a i j) (deriv {i,j} (u k) h))
    (fun i => regularSum _ (fun j => (dd i j).mul (L.a i j)))
  have hb (l : Fin s) := regularSum (fun i : Fin 4 => fun h =>
      distributionMultiply (L.b k l i) (deriv {i} (u l) h))
    (fun i => ((hu l).lower.diff i).mul (L.b k l i))
  have hc := regularSum _ (fun l => (hb l).add ((hu l).lower.lower.mul (L.c k l)))
  have hn := (regularZero.sub ha).add hc
  rw [zero_sub] at hn
  exact hn

theorem higherGain (L : System Ω s) (ell : LocalElliptic L)
    (hp : 1 < p.toReal) (ho : IsOpen O) (u : Fin s → Family J Ω)
    (hu : ∀ k, LocalLp O p (u k)) (hf : ∀ k, Regular O p (applied L u k) n) :
    ∀ k, Regular O p (u k) (n+2) := by
  induction n generalizing u with
  | zero => exact localGain L ell hp ho u hu (fun k => (hf k).base)
  | succ n ih =>
    have prev := ih u hu (fun k => (hf k).lower)
    intro k
    refine ofDiff (hu k) (fun i => ?_)
    let v := fun j => deriv {i} (u j)
    have e (j) : applied L v j = deriv {i} (applied L u j) - applied (partialSystem L i) u j := by
      funext h
      change L.apply (fun l => diffLinear Ω {i} (u l h)) j =
        diffLinear Ω {i} (L.apply (fun l => u l h) j) - _
      rw [partialApply,applied,add_sub_cancel_left]
    refine ih v (fun l => ((prev l).diff i).base) (fun j => ?_) k
    rw [e]
    exact ((hf j).diff i).sub (regularApplied _ u prev j)

theorem Regular.congr (hu : Regular O p u n) (e : ∀ h ∈ O, u h = v h) :
    Regular O p v n := by
  intro α hα D hD
  obtain ⟨f,sf,hf⟩ := hu α hα D hD
  refine ⟨f,sf,fun h hh => ?_⟩
  simp only [← e h hh]
  exact hf h hh

theorem ofLp (a : J → Field Ω p) (sa : ContDiffOn ℝ ∞ a O) :
    LocalLp O p (fun h => reg Ω p (a h)) := by
  intro D hD
  have sub : D ≤ Ω := fun _ hx => hD.2 (subset_closure hx)
  have le : domainMeasure D ≤ domainMeasure Ω := Measure.restrict_mono sub le_rfl
  have le' : domainMeasure D ≤ (1 : ℝ≥0∞) • domainMeasure Ω := by simpa using le
  let l : Field Ω p →L[ℝ] Field D p := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top le'
  refine ⟨_,l.contDiff.comp_contDiffOn sa,fun h hh => ?_⟩
  refine (P201.Weyl.regular_restriction sub _ (P102.U4.domainLp_locallyIntegrable Ω p
    (a h))).trans ?_
  have hd := (Lp.memLp (a h)).mono_measure le
  have loc : LocallyMemLp D p (a h) := fun _ hc => hd.mono_measure
    (Measure.restrict_mono (fun _ hz => hc.2 (subset_closure hz)) le_rfl)
  exact (P102.U4.regular_injectivity 4 ℝ D _ _ (loc.locallyIntegrableOn Fact.out)
    (P102.U4.domainLp_locallyIntegrable D p (l (a h)))).mpr
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top le' (a h)).symm

def induced (u : J → Space 4 → ℝ) (Ω : Domain 4) : Family J Ω :=
  fun h => regularDistribution Ω (u h)

theorem initial (u : J → Space 4 → ℝ) (w : J → W ℝ Ω 1 p)
    (sw : ContDiffOn ℝ ∞ w O)
    (rep : ∀ h ∈ O, (sobolevUnderlying (w h) : Space 4 → ℝ) =ᵐ[domainMeasure Ω] u h) :
    Regular O p (induced u Ω) 1 := by
  have hw : Regular O p (fun h => regularDistribution Ω (sobolevUnderlying (w h))) 1 := by
    intro α hα
    let β : P102.U4.SobolevIndex 4 1 := ⟨α,hα⟩
    let l : W ℝ Ω 1 p →L[ℝ] Field Ω p :=
      (PiLp.proj 1 (fun _ : P102.U4.SobolevIndex 4 1 => Field Ω p) β).comp
        (P102.U4.sobolevSubmodule ℝ Ω 1 p).subtypeL
    have e : (fun h => distributionDerivative α
        (regularDistribution Ω (sobolevUnderlying (w h)))) = (fun h => reg Ω p (l (w h))) :=
      funext fun h => P102.U4.sobolev_derivative_distribution Ω 1 p (w h) β
    rw [e]
    exact ofLp _ (l.contDiff.comp_contDiffOn sw)
  apply hw.congr
  intro h hh
  have hu := (Lp.memLp (sobolevUnderlying (w h))).ae_eq (rep h hh)
  have loc : LocallyMemLp Ω p (u h) := fun _ hc => hu.mono_measure
    (Measure.restrict_mono (fun _ hz => hc.2 (subset_closure hz)) le_rfl)
  exact (P102.U4.regular_injectivity 4 ℝ Ω _ _ (P102.U4.domainLp_locallyIntegrable Ω p _)
    (loc.locallyIntegrableOn Fact.out)).mpr (rep h hh)

theorem quadraticGain (L : System Ω s) (F : QuadraticSource Ω s) (ell : LocalElliptic L)
    (hp : 1 < p.toReal) (ho : IsOpen O) (u : J → Data 4 s)
    (eq : ∀ h ∈ O, ∀ k, residual L F (u h) k = 0)
    (hu : ∀ k, LocalLp O p (induced (fun h => u h k) Ω))
    (hprod : ∀ l m, Regular O p (induced (fun h z => u h l z * u h m z) Ω) (n+1)) :
    ∀ k, Regular O p (induced (fun h => u h k) Ω) (n+2) := by
  let v := fun k => induced (fun h => u h k) Ω
  refine higherGain L ell hp ho v hu (fun k => ?_)
  have a := regularSum _ (fun l => regularSum _ (fun m =>
    (hprod l m).lower.mul (F.c k l m)))
  have b := regularSum _ (fun l => regularSum _ (fun m => regularSum _ (fun i =>
    ((hprod l m).diff i).mul (F.d k l m i))))
  apply (a.add b).congr
  intro h hh
  have he := sub_eq_zero.mp (eq h hh k)
  exact (sub_eq_iff_eq_add'.mp he).symm


theorem smoothSubmodule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Submodule ℝ E) [CompleteSpace D] (ho : IsOpen O)
    (w : J → D) (hw : ContDiffOn ℝ ∞ (fun h => (w h).val) O) :
    ContDiffOn ℝ ∞ w O :=
  smoothOnSubspace D (fun y => y) (C := 1) (fun _ => by rw [one_mul]; exact le_rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) ho w hw

theorem Regular.sobolev (hu : Regular O p u n) (ho : IsOpen O)
    (hc : RelativelyCompactIn V Ω) :
    ∃ w : J → W ℝ V n p, ContDiffOn ℝ ∞ w O ∧
      ∀ h ∈ O, P102.U4.distributionRestriction
        (show V ≤ Ω from fun _ hx => hc.2 (subset_closure hx)) (u h) =
          reg V p (sobolevUnderlying (w h)) := by
  classical
  have sub : V ≤ Ω := fun _ hx => hc.2 (subset_closure hx)
  obtain ⟨a,sa,ea⟩ := hu.base V hc
  choose b sb eb using fun i : P102.U4.SobolevIndex 4 n => hu i.val i.property V hc
  have hw (h) (hh : h ∈ O) : ∃ w : W ℝ V n p, sobolevUnderlying w = a h := by
    apply (Set.ext_iff.mp (P102.U4.sobolev_range (𝕜 := ℝ) V n p) (a h)).mpr
    intro α hα
    refine ⟨b ⟨α,hα⟩ h,?_⟩
    change distributionDerivative α (reg V p (a h)) = reg V p (b ⟨α,hα⟩ h)
    rw [← ea h hh,← eb ⟨α,hα⟩ h hh]
    exact (P201.Elliptic.LocalW2p.restrict_derivative sub (u h) α).symm
  choose! w ew using hw
  have rep (h) (hh : h ∈ O) : P102.U4.distributionRestriction sub (u h) =
      reg V p (sobolevUnderlying (w h)) := by rw [ew h hh,ea h hh]
  refine ⟨w,?_,rep⟩
  apply smoothSubmodule (P102.U4.sobolevSubmodule ℝ V n p) ho
  apply (contDiffOn_piLp 1).mpr
  intro i
  apply (sb i).congr
  intro h hh
  symm
  apply P102.U4.sobolev_derivative_unique V n p (w h) i
  change distributionDerivative i.val (reg V p (sobolevUnderlying (w h))) = reg V p (b i h)
  rw [← rep h hh,← eb i h hh]
  exact (P201.Elliptic.LocalW2p.restrict_derivative sub (u h) i.val).symm


theorem morreyLocal (hc : RelativelyCompactIn V Ω) (hp : 4 < p.toReal)
    (w : W ℝ Ω 1 p) :
    ∃ f : Space 4 → ℝ, Continuous f ∧
      (sobolevUnderlying w : Space 4 → ℝ) =ᵐ[domainMeasure V] f := by
  obtain ⟨a,_,D,hD,_,ha⟩ := P102.U4.cutoff 4 Ω ⟨_,hc.1⟩ hc.2
  let b : Test ℝ (⊤ : Domain 4) := P102.U4.zeroExtension ℝ le_top a
  have eb : (b : Space 4 → ℝ) = a := funext (P102.U4.zeroExtensionProperties 4 ℝ Ω ⊤ le_top a).1
  have sub : tsupport b ∩ ((⊤ : Domain 4) : Set (Space 4)) ⊆ Ω := by
    rw [eb]
    exact inter_subset_left.trans a.tsupport_subset
  let l := P102.Sobolev.Extension.relativeCutoffSobolev Ω ⊤ p b sub
  have h : (↑(4:ℕ) : ℝ≥0∞) < p := by
    by_contra! he
    have ht := ENNReal.toReal_mono (by simp) he
    norm_num at ht
    exact hp.not_ge ht
  have ht : p ≠ ⊤ := fun e => by norm_num [e] at hp
  obtain ⟨_,_,H⟩ := P102.Sobolev.MorreyWhole.finite ℝ 4 (by decide) p h ht
  obtain ⟨f,cf,ef,_⟩ := H (l w)
  have e := P102.Sobolev.Extension.relativeCutoffSobolev_underlying_ae Ω ⊤ p b sub w
  have le : domainMeasure V ≤ domainMeasure (⊤ : Domain 4) := Measure.restrict_mono (show V ≤ ⊤ from le_top) le_rfl
  refine ⟨f,cf,?_⟩
  filter_upwards [ae_mono le e, ae_restrict_of_ae ef,
    ae_restrict_mem V.isOpen.measurableSet] with z ez hz hV
  have ez' : sobolevUnderlying (l w) z = b z * sobolevUnderlying w z := ez
  change sobolevUnderlying (l w) z = f z at hz
  rw [← hz,ez',eb,ha z (hD (subset_closure hV)),one_mul]

theorem raiseToInfinity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : E →L[ℝ] Field V p) (ha : ∀ x, MemLp (a x) ⊤ (domainMeasure V)) :
    ∃ b : E →L[ℝ] Field V ⊤, ∀ x, (b x : Space 4 → ℝ) =ᵐ[domainMeasure V] a x := by
  let f := fun x => (ha x).toLp _
  have eq (x) : (f x : Space 4 → ℝ) =ᵐ[domainMeasure V] a x := (ha x).coeFn_toLp
  let b : E →ₗ[ℝ] Field V ⊤ :=
    { toFun := f
      map_add' := by
        intro x y
        apply Lp.ext
        refine (eq (x+y)).trans ?_
        rw [map_add]
        exact (Lp.coeFn_add _ _).trans (((eq x).symm.add (eq y).symm).trans
          (Lp.coeFn_add _ _).symm)
      map_smul' := by
        intro t x
        apply Lp.ext
        refine (eq (t • x)).trans ?_
        rw [map_smul,RingHom.id_apply]
        refine (Lp.coeFn_smul _ _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
        filter_upwards [eq x] with z hz
        exact congrArg (t • ·) hz.symm }
  refine ⟨⟨b,b.continuous_of_seq_closed_graph ?_⟩,eq⟩
  intro u x y hu hy
  apply Lp.ext
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hy)
    ((tendstoInMeasure_of_tendsto_Lp ((a.continuous.tendsto x).comp hu)).congr
      (fun n => (eq (u n)).symm) (eq x).symm)


theorem boundedRestriction (hc : RelativelyCompactIn V Ω) (hp : 4 < p.toReal) :
    ∃ b : W ℝ Ω 1 p →L[ℝ] Field V ⊤, ∀ w,
      (b w : Space 4 → ℝ) =ᵐ[domainMeasure V] sobolevUnderlying w := by
  have sub : V ≤ Ω := fun _ hx => hc.2 (subset_closure hx)
  have le : domainMeasure V ≤ domainMeasure Ω := Measure.restrict_mono sub le_rfl
  have le' : domainMeasure V ≤ (1 : ℝ≥0∞) • domainMeasure Ω := by simpa using le
  let a : W ℝ Ω 1 p →L[ℝ] Field V p :=
    (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top le').comp
      (P102.U4.sobolevUnderlyingCLM Ω 1 p)
  have ea (w) : (a w : Space 4 → ℝ) =ᵐ[domainMeasure V] sobolevUnderlying w :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top le' _
  have ha (w) : MemLp (a w) ⊤ (domainMeasure V) := by
    obtain ⟨f,cf,ef⟩ := morreyLocal hc hp w
    obtain ⟨C,hC⟩ := hc.1.exists_bound_of_continuousOn cf.continuousOn
    apply memLp_top_of_bound (Lp.aestronglyMeasurable _) C
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet,(ea w).trans ef] with z hz ez
    rw [ez]
    exact hC z (subset_closure hz)
  obtain ⟨b,eb⟩ := raiseToInfinity a ha
  exact ⟨b,fun w => (eb w).trans (ea w)⟩

theorem Regular.infinity (hu : Regular O p u 1) (ho : IsOpen O) (hp : 4 < p.toReal) :
    LocalLp O ⊤ u := by
  intro V hc
  obtain ⟨D,hD,hVD⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open hc.1 hc.2
  have sd : D ≤ Ω := fun _ hx => hD.2 (subset_closure hx)
  have sv : V ≤ D := fun _ hx => hVD (subset_closure hx)
  obtain ⟨w,sw,ew⟩ := hu.sobolev ho hD
  obtain ⟨b,eb⟩ := boundedRestriction (show RelativelyCompactIn V D from ⟨hc.1,hVD⟩) hp
  refine ⟨_,b.contDiff.comp_contDiffOn sw,fun h hh => ?_⟩
  have comp : P102.U4.distributionRestriction (sv.trans sd) (u h) =
      P102.U4.distributionRestriction sv (P102.U4.distributionRestriction sd (u h)) := by
    ext φ
    change u h (P102.U4.zeroExtension ℝ (sv.trans sd) φ) =
      u h (P102.U4.zeroExtension ℝ sd (P102.U4.zeroExtension ℝ sv φ))
    congr 1
    ext z
    rw [(P102.U4.zeroExtensionProperties 4 ℝ V Ω _ _).1,
      (P102.U4.zeroExtensionProperties 4 ℝ D Ω _ _).1,
      (P102.U4.zeroExtensionProperties 4 ℝ V D _ _).1]
  rw [comp,ew h hh]
  have loc := P102.U4.domainLp_locallyIntegrable D p (sobolevUnderlying (w h))
  refine (P201.Weyl.regular_restriction sv _ loc).trans ?_
  exact (P102.U4.regular_injectivity 4 ℝ V _ _ (loc.mono_set sv)
    (P102.U4.domainLp_locallyIntegrable V ⊤ (b (w h)))).mpr (eb _).symm


def restrictFamily (sub : V ≤ Ω) (u : Family J Ω) : Family J V :=
  fun h => P102.U4.distributionRestriction sub (u h)

theorem restrictTwice (a : V ≤ U) (b : U ≤ Ω) (T : Distribution ℝ Ω) :
    P102.U4.distributionRestriction a (P102.U4.distributionRestriction b T) =
      P102.U4.distributionRestriction (a.trans b) T := by
  ext φ
  change T (P102.U4.zeroExtension ℝ b (P102.U4.zeroExtension ℝ a φ)) =
    T (P102.U4.zeroExtension ℝ (a.trans b) φ)
  congr 1
  ext z
  rw [(P102.U4.zeroExtensionProperties 4 ℝ U Ω _ _).1,
    (P102.U4.zeroExtensionProperties 4 ℝ V U _ _).1,
    (P102.U4.zeroExtensionProperties 4 ℝ V Ω _ _).1]

theorem restrictDeriv (sub : V ≤ Ω) (u : Family J Ω) (α : MultiIndex 4) :
    deriv α (restrictFamily sub u) = restrictFamily sub (deriv α u) :=
  funext fun h => (P201.Elliptic.LocalW2p.restrict_derivative sub (u h) α).symm

theorem Regular.restrict (hu : Regular O p u n) (sub : V ≤ Ω) :
    Regular O p (restrictFamily sub u) n := by
  intro α hα
  change LocalLp O p (deriv α (restrictFamily sub u))
  rw [restrictDeriv]
  intro D hD
  obtain ⟨a,sa,ea⟩ := hu α hα D ⟨hD.1,hD.2.trans sub⟩
  exact ⟨a,sa,fun h hh => (restrictTwice _ sub _).trans (ea h hh)⟩

theorem regularLocal (hl : ∀ D : Domain 4, ∀ hc : RelativelyCompactIn D Ω,
    Regular O p (restrictFamily (show D ≤ Ω from fun _ hx => hc.2 (subset_closure hx)) u) n) :
    Regular O p u n := by
  intro α hα V hc
  obtain ⟨D,hD,hVD⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open hc.1 hc.2
  have sd : D ≤ Ω := fun _ hx => hD.2 (subset_closure hx)
  have sv : V ≤ D := fun _ hx => hVD (subset_closure hx)
  have h : LocalLp O p (deriv α (restrictFamily sd u)) := hl D hD α hα
  rw [restrictDeriv] at h
  obtain ⟨a,sa,ea⟩ := h V ⟨hc.1,hVD⟩
  exact ⟨a,sa,fun z hz => (restrictTwice sv sd _).symm.trans (ea z hz)⟩

variable {f g : J → Space 4 → ℝ}

def IntegrableFamily (O : Set J) (Ω : Domain 4) (f : J → Space 4 → ℝ) : Prop :=
  ∀ h ∈ O, LocallyIntegrableOn (f h) Ω volume

theorem represented (hf : IntegrableFamily O Ω f) (hl : LocalLp O p (induced f Ω))
    (hc : RelativelyCompactIn V Ω) :
    ∃ a : J → Field V p, ContDiffOn ℝ ∞ a O ∧
      ∀ h ∈ O, (a h : Space 4 → ℝ) =ᵐ[domainMeasure V] f h := by
  obtain ⟨a,sa,ea⟩ := hl V hc
  have sub : V ≤ Ω := fun _ hx => hc.2 (subset_closure hx)
  refine ⟨a,sa,fun h hh => ?_⟩
  exact (P102.U4.regular_injectivity 4 ℝ V _ _ (P102.U4.domainLp_locallyIntegrable V p _)
    ((hf h hh).mono_set sub)).mp ((ea h hh).symm.trans
      (P201.Weyl.regular_restriction sub _ (hf h hh)))

theorem productBase (hf : IntegrableFamily O Ω f) (hg : IntegrableFamily O Ω g)
    (bf : LocalLp O ⊤ (induced f Ω)) (bg : LocalLp O p (induced g Ω)) :
    IntegrableFamily O Ω (f*g) ∧ LocalLp O p (induced (f*g) Ω) := by
  have prod (V : Domain 4) (hc : RelativelyCompactIn V Ω) :
      ∃ a : J → Field V p, ContDiffOn ℝ ∞ a O ∧
        ∀ h ∈ O, (a h : Space 4 → ℝ) =ᵐ[domainMeasure V] (f*g) h := by
    obtain ⟨a,sa,ea⟩ := represented hf bf hc
    obtain ⟨b,sb,eb⟩ := represented hg bg hc
    let l := (ContinuousLinearMap.mul ℝ ℝ).holderL (domainMeasure V) ⊤ p p
    refine ⟨_,(l.contDiff.comp_contDiffOn sa).clm_apply sb,fun h hh => ?_⟩
    exact ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := p) (a h) (b h)).trans
      ((ea h hh).mul (eb h hh))
  have hi : IntegrableFamily O Ω (f*g) := by
    intro h hh
    have m : LocallyMemLp Ω p ((f*g) h) := by
      intro V hc
      obtain ⟨a,_,ea⟩ := prod V hc
      exact (Lp.memLp (a h)).ae_eq (ea h hh)
    exact m.locallyIntegrableOn Fact.out
  refine ⟨hi,fun V hc => ?_⟩
  have sub : V ≤ Ω := fun _ hx => hc.2 (subset_closure hx)
  obtain ⟨a,sa,ea⟩ := prod V hc
  refine ⟨a,sa,fun h hh => ?_⟩
  exact (P201.Weyl.regular_restriction sub _ (hi h hh)).trans
    ((P102.U4.regular_injectivity 4 ℝ V _ _ ((hi h hh).mono_set sub)
      (P102.U4.domainLp_locallyIntegrable V p _)).mpr (ea h hh).symm)


open P102.U4 (firstWeakDerivative firstSobolevIndex)
open private regAdd from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp

theorem sameDistribution {a b : Space 4 → ℝ}
    (ha : MemLp a p (domainMeasure V)) (e : a =ᵐ[domainMeasure V] b) :
    regularDistribution V a = regularDistribution V b := by
  have loc {c : Space 4 → ℝ} (h : MemLp c p (domainMeasure V)) :
      LocallyMemLp V p c := fun _ hc => h.mono_measure
    (Measure.restrict_mono (fun _ hz => hc.2 (subset_closure hz)) le_rfl)
  exact (P102.U4.regular_injectivity 4 ℝ V a b ((loc ha).locallyIntegrableOn Fact.out)
    ((loc (ha.ae_eq e)).locallyIntegrableOn Fact.out)).mpr e

theorem productDeriv (a b : W ℝ V 1 p)
    (ha : MemLp (sobolevUnderlying a) ⊤ (domainMeasure V))
    (hb : MemLp (sobolevUnderlying b) ⊤ (domainMeasure V)) (i : Fin 4) :
    distributionDerivative {i} (regularDistribution V
      (fun z => sobolevUnderlying a z * sobolevUnderlying b z)) =
        regularDistribution V (fun z => sobolevUnderlying b z * firstWeakDerivative a i z) +
        regularDistribution V (fun z => sobolevUnderlying a z * firstWeakDerivative b i z) := by
  obtain ⟨w,ew,dw⟩ := P102.U4.product_rule ℝ V p a b ha hb
  have e := P102.U4.sobolev_derivative_distribution V 1 p w (firstSobolevIndex i)
  rw [← sameDistribution (Lp.memLp (sobolevUnderlying w)) ew]
  exact e.trans ((sameDistribution (Lp.memLp (firstWeakDerivative w i)) (dw i)).trans
    (regAdd (q := p) (hb.mul (Lp.memLp (firstWeakDerivative a i)))
      (ha.mul (Lp.memLp (firstWeakDerivative b i)))))

def values (a : J → W ℝ V 1 p) (h : J) : Space 4 → ℝ := sobolevUnderlying (a h)
def first (a : J → W ℝ V 1 p) (i : Fin 4) (h : J) : Space 4 → ℝ := firstWeakDerivative (a h) i

theorem Regular.mono (hu : Regular O p u n) {m : ℕ} (h : m ≤ n) : Regular O p u m :=
  fun α hα => hu α (hα.trans h)

theorem localFactors (ho : IsOpen O) (hp : 4 < p.toReal)
    (hf : IntegrableFamily O Ω f) (rf : Regular O p (induced f Ω) (n+1))
    (hc : RelativelyCompactIn V Ω) :
    ∃ a : J → W ℝ V 1 p,
      (∀ h ∈ O, values a h =ᵐ[domainMeasure V] f h) ∧
      (∀ h ∈ O, MemLp (values a h) ⊤ (domainMeasure V)) ∧
      LocalLp O ⊤ (induced (values a) V) ∧
      Regular O p (induced (values a) V) n ∧
      ∀ i, Regular O p (induced (first a i) V) n := by
  have sub : V ≤ Ω := fun _ hx => hc.2 (subset_closure hx)
  have r1 := rf.mono (show 1 ≤ n+1 by omega)
  obtain ⟨a,_,ea⟩ := r1.sobolev ho hc
  have hi := r1.infinity ho hp
  obtain ⟨b,_,eb⟩ := represented hf hi hc
  have e (h) (hh : h ∈ O) : values a h =ᵐ[domainMeasure V] f h :=
    (P102.U4.regular_injectivity 4 ℝ V _ _ (P102.U4.domainLp_locallyIntegrable V p _)
      ((hf h hh).mono_set sub)).mp ((ea h hh).symm.trans
        (P201.Weyl.regular_restriction sub _ (hf h hh)))
  have r : Regular O p (induced (values a) V) (n+1) :=
    (rf.restrict sub).congr ea
  refine ⟨a,e,fun h hh => (Lp.memLp (b h)).ae_eq ((eb h hh).trans (e h hh).symm),?_,
    r.lower,fun i => (r.diff i).congr (fun h _ => ?_)⟩
  · intro D hD
    obtain ⟨c,sc,ec⟩ := hi D ⟨hD.1,hD.2.trans sub⟩
    refine ⟨c,sc,fun h hh => ?_⟩
    change P102.U4.distributionRestriction _ (reg V p (sobolevUnderlying (a h))) = _
    rw [← ea h hh,restrictTwice]
    exact ec h hh
  · exact P102.U4.sobolev_derivative_distribution V 1 p (a h) (firstSobolevIndex i)


theorem regularProduct (ho : IsOpen O) (hp : 4 < p.toReal)
    (hf : IntegrableFamily O Ω f) (hg : IntegrableFamily O Ω g)
    (bf : LocalLp O ⊤ (induced f Ω))
    (rf : Regular O p (induced f Ω) n) (rg : Regular O p (induced g Ω) n) :
    Regular O p (induced (f*g) Ω) n := by
  induction n generalizing Ω f g with
  | zero =>
    intro α hα
    have e : α = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hα)
    subst α
    change LocalLp O p (deriv 0 _)
    rw [deriv_zero]
    exact (productBase hf hg bf rg.base).2
  | succ n ih =>
    obtain ⟨hi,hl⟩ := productBase hf hg bf rg.base
    refine ofDiff hl (fun i => regularLocal (fun V hc => ?_))
    have sub : V ≤ Ω := fun _ hx => hc.2 (subset_closure hx)
    obtain ⟨a,ea,ha,ba,ra,da⟩ := localFactors ho hp hf rf hc
    obtain ⟨b,eb,hb,bb,rb,db⟩ := localFactors ho hp hg rg hc
    have val (c : J → W ℝ V 1 p) : IntegrableFamily O V (values c) :=
      fun h _ => P102.U4.domainLp_locallyIntegrable V p (sobolevUnderlying (c h))
    have fst (c : J → W ℝ V 1 p) : IntegrableFamily O V (first c i) :=
      fun h _ => P102.U4.domainLp_locallyIntegrable V p (firstWeakDerivative (c h) i)
    apply ((ih (val b) (fst a) bb rb (da i)).add
      (ih (val a) (fst b) ba ra (db i))).congr
    intro h hh
    have e : regularDistribution V (values a h * values b h) =
        regularDistribution V ((f*g) h) :=
      sameDistribution (p := p) ((ha h hh).mul (Lp.memLp (sobolevUnderlying (b h))))
        ((ea h hh).mul (eb h hh))
    symm
    refine (P201.Elliptic.LocalW2p.restrict_derivative sub (induced (f*g) Ω h) {i}).trans ?_
    have eq : P102.U4.restrictDistribution sub (induced (f*g) Ω h) =
        regularDistribution V (values a h * values b h) :=
      (P201.Weyl.regular_restriction sub _ (hi h hh)).trans e.symm
    rw [eq]
    exact productDeriv (a h) (b h) (ha h hh) (hb h hh) i

theorem allOrders (L : System Ω s) (F : QuadraticSource Ω s) (ell : LocalElliptic L)
    (hp : 4 < p.toReal) (ho : IsOpen O) (u : J → Data 4 s) (w : J → Fin s → W ℝ Ω 1 p)
    (sw : ∀ k, ContDiffOn ℝ ∞ (fun h => w h k) O)
    (cu : ∀ h ∈ O, ∀ k, ContinuousOn (u h k) Ω)
    (rep : ∀ h ∈ O, ∀ k, (sobolevUnderlying (w h k) : Space 4 → ℝ) =ᵐ[domainMeasure Ω] u h k)
    (eq : ∀ h ∈ O, ∀ k, residual L F (u h) k = 0) :
    ∀ m : ℕ, ∀ k, Regular O p (induced (fun h => u h k) Ω) (m+1) := by
  have base (k) := initial (fun h => u h k) (fun h => w h k) (sw k) (fun h hh => rep h hh k)
  have loc (k) : IntegrableFamily O Ω (fun h => u h k) :=
    fun h hh => (cu h hh k).locallyIntegrableOn Ω.isOpen.measurableSet
  intro m
  induction m with
  | zero => exact base
  | succ m ih =>
    exact quadraticGain L F ell (by linarith) ho u eq (fun k => (base k).base)
      (fun l k => regularProduct ho hp (loc l) (loc k) ((base l).infinity ho hp) (ih l) (ih k))

section Classical
local notation "X" => Space 4
local notation "whole" => (⊤ : Domain 4)

theorem cutWeak (b : SmoothCoefficient ℝ whole)
    (supp : tsupport b.val ⊆ (V : Set X)) (i : Fin 4)
    (f g : X → ℝ) (cf : Continuous f) (cg : Continuous g)
    (e : distributionDerivative {i} (regularDistribution V f) = regularDistribution V g) :
    distributionMultiply b (distributionDerivative {i} (regularDistribution whole f)) =
      distributionMultiply b (regularDistribution whole g) := by
  have sub : V ≤ whole := le_top
  let T := distributionDerivative {i} (regularDistribution whole f) - regularDistribution whole g
  have ev : P102.U4.distributionRestriction sub T = 0 := by
    unfold T
    rw [map_sub]
    apply sub_eq_zero.mpr
    refine (P201.Elliptic.LocalW2p.restrict_derivative sub _ {i}).trans ?_
    rw [P201.Weyl.regular_restriction sub f (cf.locallyIntegrable.locallyIntegrableOn _)]
    exact e.trans (P201.Weyl.regular_restriction sub g
      (cg.locallyIntegrable.locallyIntegrableOn _)).symm
  have hz : P102.U4.VanishesOn T V := by
    apply P102.U4.vanishesOn_of_restriction sub T (subset_refl _)
    change P102.U4.VanishesOn (P102.U4.distributionRestriction sub T) _
    rw [ev]
    exact fun _ _ => rfl
  ext φ
  exact sub_eq_zero.mp (hz (P102.U4.testMultiplier b φ)
    ((tsupport_mul_subset_left (f := b.val) (g := (φ : X → ℝ))).trans supp))

theorem localClassical (f : X → ℝ) (g : Fin 4 → X → ℝ)
    (cf : Continuous f) (cg : ∀ i, Continuous (g i))
    (e : ∀ i, distributionDerivative {i} (regularDistribution V f) =
      regularDistribution V (g i)) {x : X} (hx : x ∈ V) :
    HasFDerivAt f (∑ i, g i x • (EuclideanSpace.proj i : X →L[ℝ] ℝ)) x := by
  obtain ⟨a,_,D,hD,_,ha⟩ := P102.U4.cutoff 4 V ⟨{x},isCompact_singleton⟩
    (singleton_subset_iff.mpr hx)
  let b : SmoothCoefficient ℝ whole := ⟨a,a.contDiff.contDiffOn⟩
  let db := fun i => (coefficientPartial i b).val
  have cb : Continuous b.val := a.continuous
  have cd (i) : Continuous (db i) := continuousOn_univ.mp
    (coefficientPartial i b).property.continuousOn
  let G := fun i => db i * f + b.val * g i
  have loc (v : X → ℝ) (cv : Continuous v) : LocallyMemLp whole 1 v := by
    intro U hU
    exact memLp_one_iff_integrable.mpr
      ((cv.continuousOn.integrableOn_compact hU.1).mono_set subset_closure)
  have weak (i) : distributionDerivative {i} (regularDistribution whole (b.val * f)) =
      regularDistribution whole (G i) := by
    have hd : HasCompactSupport (db i) := a.hasCompactSupport.fderiv_apply ℝ _
    have m₁ : MemLp (db i * f) 1 (domainMeasure whole) :=
      ((cd i).mul cf).memLp_of_hasCompactSupport (hd.mul_right)
    have m₂ : MemLp (b.val * g i) 1 (domainMeasure whole) :=
      (cb.mul (cg i)).memLp_of_hasCompactSupport (a.hasCompactSupport.mul_right)
    unfold G
    rw [regAdd m₁ m₂,(localProduct le_rfl b (loc f cf)).2,
      (localProduct le_rfl (coefficientPartial i b) (loc f cf)).2,
      (localProduct le_rfl b (loc (g i) (cg i))).2]
    exact (P102.U4.distributionMultiplier_productRule b _ i).trans
      (congrArg (_ + ·) (cutWeak b a.tsupport_subset i f (g i) cf (cg i) (e i)))
  have one : b.val =ᶠ[𝓝 x] fun _ => 1 :=
    (D.isOpen.eventually_mem (hD (mem_singleton x))).mono ha
  have h := P201.Elliptic.NewtonHessian.continuous_weak_hasFDerivAt
    (cb.mul cf) (fun i => ((cd i).mul cf).add (cb.mul (cg i))) weak x
  have eg (i) : G i x = g i x := by
    have hd : fderiv ℝ b.val x = 0 := by rw [one.fderiv_eq]; simp
    simp [G,db,coefficientPartial,hd,one.eq_of_nhds]
  change HasFDerivAt (b.val * f) (∑ i, G i x • (EuclideanSpace.proj i : X →L[ℝ] ℝ)) x at h
  simp only [eg] at h
  exact h.congr_of_eventuallyEq (one.mono fun y hy => by simp [hy])
end Classical


section Dual
set_option backward.isDefEq.respectTransparency false
local notation "X" => Space 4
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (a : X → E →L[ℝ] ℝ) (b : X → E →L[ℝ] X →L[ℝ] ℝ)
  (da : ∀ z ∈ V, ∀ t : E, HasFDerivAt (fun x => a x t) (b z t) z)
include da

theorem dualDerivative {x : X} (hx : x ∈ V) (cb : ContinuousAt b x) :
    HasFDerivAt a (b x).flip x := by
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (V.isOpen.mem_nhds hx) (cb (Metric.ball_mem_nhds (b x) hε)))
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro t
  rw [mul_right_comm]
  have bd (z) (hz : z ∈ Metric.ball x r) : ‖b z t - b x t‖ ≤ ε * ‖t‖ := by
    have he : dist (b z) (b x) < ε := (h hz).2
    have he := (dist_eq_norm (b z) (b x)).symm.trans_lt he
    exact ((b z - b x).le_opNorm t).trans
      (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))
  exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (da z (h hz).1 t).hasFDerivWithinAt) bd (Metric.mem_ball_self hr) hy

theorem dualContinuous {C : ℝ} (bd : ∀ z ∈ V, ‖b z‖ ≤ C) :
    ContinuousOn a V := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (V.isOpen.mem_nhds hx)
  have hc : 0 ≤ C := (norm_nonneg (b x)).trans (bd x hx)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht : Filter.Tendsto (fun y => C * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have hc' : Continuous (fun y : X => C * ‖y - x‖) := by fun_prop
    simpa using hc'.tendsto x
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro t
  rw [mul_right_comm]
  exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (da z (h hz) t).hasFDerivWithinAt)
    (fun z hz => ((b z).le_opNorm t).trans
      (mul_le_mul_of_nonneg_right (bd z (h hz)) (norm_nonneg _))) (Metric.mem_ball_self hr) hy
theorem dualSmooth {k : ℕ} (sb : ContDiffOn ℝ k b V)
    : ContDiffOn ℝ (↑k + 1) a V := by
  have hd (z) (hz : z ∈ V) :=
    dualDerivative a b da hz (sb.continuousOn.continuousAt (V.isOpen.mem_nhds hz))
  rw [contDiffOn_succ_iff_fderiv_of_isOpen V.isOpen]
  refine ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have hf : ContDiff ℝ k (fun T : E →L[ℝ] X →L[ℝ] ℝ => T.flip) := by
    apply IsBoundedLinearMap.contDiff
    refine ⟨⟨fun a b => rfl,fun c a => rfl⟩,1,zero_lt_one,fun t => ?_⟩
    rw [one_mul]
    exact (ContinuousLinearMap.opNorm_flip t).le
  exact (hf.comp_contDiffOn sb).congr (fun z hz => (hd z hz).fderiv)
end Dual


section Evaluation
set_option backward.isDefEq.respectTransparency false
local notation "X" => Space 4
open P102.U4 (sobolevDerivative SobolevIndex)

theorem evalOfRep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hc : RelativelyCompactIn V Ω) (a : E →L[ℝ] Field Ω p)
    (f : E → X → ℝ) (cf : ∀ t, Continuous (f t))
    (ef : ∀ t, (a t : X → ℝ) =ᵐ[domainMeasure V] f t) :
    ∃ (e : X → E →L[ℝ] ℝ) (C : ℝ), (∀ z ∈ V, ‖e z‖ ≤ C) ∧
      ∀ z ∈ V, ∀ t, e z t = f t z := by
  classical
  have sub : V ≤ Ω := fun _ hx => hc.2 (subset_closure hx)
  have le : domainMeasure V ≤ domainMeasure Ω := Measure.restrict_mono sub le_rfl
  have le' : domainMeasure V ≤ (1 : ℝ≥0∞) • domainMeasure Ω := by simpa using le
  let l : E →L[ℝ] Field V p := (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top le').comp a
  have el (t) : (l t : X → ℝ) =ᵐ[domainMeasure V] f t :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top le' (a t)).trans (ef t)
  have hl (t) : MemLp (l t) ⊤ (domainMeasure V) := by
    obtain ⟨C,hC⟩ := hc.1.exists_bound_of_continuousOn (cf t).continuousOn
    apply memLp_top_of_bound (Lp.aestronglyMeasurable _) C
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet,el t] with z hz ez
    rw [ez]
    exact hC z (subset_closure hz)
  obtain ⟨b,eb⟩ := raiseToInfinity l hl
  have rep (t) := (eb t).trans (el t)
  have ev (z : X) (hz : z ∈ V) : ∃ e : E →L[ℝ] ℝ, ‖e‖ ≤ ‖b‖ ∧ ∀ t, e t = f t z := by
    let m : E →ₗ[ℝ] ℝ :=
      { toFun t := f t z
        map_add' := by
          intro t r
          apply Measure.eqOn_open_of_ae_eq (μ := volume) (f := f (t+r)) (g := f t + f r)
            _ V.isOpen (cf _).continuousOn ((cf t).add (cf r)).continuousOn hz
          refine (rep (t+r)).symm.trans ?_
          rw [map_add]
          exact (Lp.coeFn_add _ _).trans ((rep t).add (rep r))
        map_smul' := by
          intro c t
          apply Measure.eqOn_open_of_ae_eq (μ := volume) (f := f (c • t)) (g := c • f t)
            _ V.isOpen (cf _).continuousOn (continuous_const.smul (cf t)).continuousOn hz
          refine (rep (c • t)).symm.trans ?_
          rw [map_smul]
          refine (Lp.coeFn_smul _ _).trans ?_
          filter_upwards [rep t] with z hz
          exact congrArg (c • ·) hz }
    have bound (t) : ‖m t‖ ≤ ‖b‖ * ‖t‖ := by
      apply le_trans _ (b.le_opNorm t)
      change ‖f t z‖ ≤ ‖b t‖
      apply min_eq_left_iff.mp
      apply Measure.eqOn_open_of_ae_eq (μ := volume)
        (f := fun x => min ‖f t x‖ ‖b t‖) (g := fun x => ‖f t x‖) _ V.isOpen
        ((cf t).norm.min continuous_const).continuousOn (cf t).norm.continuousOn hz
      filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp (b t)),rep t] with y hy ey
      apply min_eq_left
      rwa [← ey,Lp.norm_def,toReal_eLpNorm]
    exact ⟨m.mkContinuous _ bound,m.mkContinuous_norm_le (norm_nonneg _) bound,fun _ => rfl⟩
  choose! e he he' using ev
  exact ⟨e,‖b‖,he,he'⟩

variable {m : ℕ}

theorem jetWeak (t : W ℝ Ω m p) (α : SobolevIndex 4 m) (i : Fin 4)
    (h : ({i} + α.val : MultiIndex 4).card ≤ m) :
    distributionDerivative {i} (regularDistribution Ω (sobolevDerivative t α)) =
      regularDistribution Ω (sobolevDerivative t ⟨{i}+α.val,h⟩) := by
  have eq := P102.U4.sobolev_derivative_distribution Ω m p t α
  change P102.U4.distributionPartial {i} (P102.U4.regularDistribution Ω
    (sobolevDerivative t α)) = _
  rw [← eq,← P102.U4.derivative_add 4 ℝ Ω]
  exact P102.U4.sobolev_derivative_distribution Ω m p t ⟨{i}+α.val,h⟩

theorem jetEval (hc : RelativelyCompactIn V Ω) (hp : 4 < p.toReal)
    (α : SobolevIndex 4 m) (ha : α.val.card < m) :
    ∃ (e : X → W ℝ Ω m p →L[ℝ] ℝ) (C : ℝ) (f : W ℝ Ω m p → X → ℝ),
      (∀ z ∈ V, ‖e z‖ ≤ C) ∧ (∀ z ∈ V, ∀ t, e z t = f t z) ∧
      (∀ t, Continuous (f t)) ∧
      ∀ t, (sobolevDerivative t α : X → ℝ) =ᵐ[domainMeasure V] f t := by
  let a : W ℝ Ω m p →L[ℝ] Field Ω p :=
    (PiLp.proj 1 (fun _ : SobolevIndex 4 m => Field Ω p) α).comp
      (P102.U4.sobolevSubmodule ℝ Ω m p).subtypeL
  have h (i : Fin 4) : ({i} + α.val : MultiIndex 4).card ≤ m := by
    simp only [Multiset.card_add,Multiset.card_singleton]
    omega
  have reps (t : W ℝ Ω m p) : ∃ f : X → ℝ, Continuous f ∧
      (sobolevDerivative t α : X → ℝ) =ᵐ[domainMeasure V] f := by
    let β : Fin 4 → SobolevIndex 4 m := fun i => ⟨({i} : MultiIndex 4) + α.val,h i⟩
    obtain ⟨w,ew,_⟩ := P102.U4.firstOrder_graph Ω p (sobolevDerivative t α)
      (fun i => sobolevDerivative t (β i)) (fun i => jetWeak t α i (h i))
    obtain ⟨f,cf,ef⟩ := morreyLocal hc hp w
    rw [ew] at ef
    exact ⟨f,cf,ef⟩
  choose f cf ef using reps
  obtain ⟨e,C,b,d⟩ := evalOfRep hc a f cf ef
  exact ⟨e,C,f,b,d,cf,ef⟩

theorem smoothEval (hc : RelativelyCompactIn V Ω) (hp : 4 < p.toReal)
    (r : ℕ) (α : SobolevIndex 4 m) (ha : α.val.card + r < m) :
    ∃ (e : X → W ℝ Ω m p →L[ℝ] ℝ) (C : ℝ) (f : W ℝ Ω m p → X → ℝ),
      (∀ z ∈ V, ‖e z‖ ≤ C) ∧ (∀ z ∈ V, ∀ t, e z t = f t z) ∧
      (∀ t, Continuous (f t)) ∧
      (∀ t, (sobolevDerivative t α : X → ℝ) =ᵐ[domainMeasure V] f t) ∧
      ∀ k : ℕ, k < r → ContDiffOn ℝ k e V := by
  induction r generalizing α with
  | zero =>
    obtain ⟨e,C,f,b,d,c,a⟩ := jetEval hc hp α (by omega)
    exact ⟨e,C,f,b,d,c,a,fun k hk => by omega⟩
  | succ r ih =>
    obtain ⟨e,C,f,b,d,c,a⟩ := jetEval hc hp α (by omega)
    have h (i : Fin 4) : ({i} + α.val : MultiIndex 4).card + r < m := by
      simp only [Multiset.card_add,Multiset.card_singleton]
      omega
    let β := fun i : Fin 4 => (⟨{i}+α.val,by have := h i; omega⟩ : SobolevIndex 4 m)
    choose l B g bl dl cg ag sl using fun i => ih (β i) (h i)
    let π := fun i : Fin 4 => (EuclideanSpace.proj i : X →L[ℝ] ℝ)
    let A : X → W ℝ Ω m p →L[ℝ] X →L[ℝ] ℝ := fun z =>
      ∑ i, (l i z).smulRight (π i)
    have sub : V ≤ Ω := fun _ hx => hc.2 (subset_closure hx)
    have le : domainMeasure V ≤ domainMeasure Ω := Measure.restrict_mono sub le_rfl
    have weak (t : W ℝ Ω m p) (i : Fin 4) :
        distributionDerivative {i} (regularDistribution V (f t)) =
          regularDistribution V (g i t) := by
      rw [← sameDistribution ((Lp.memLp _).mono_measure le) (a t),
        ← sameDistribution ((Lp.memLp _).mono_measure le) (ag i t)]
      exact restrictWeakDerivative sub (P102.U4.domainLp_locallyIntegrable Ω p _)
        (P102.U4.domainLp_locallyIntegrable Ω p _) (jetWeak t α i (β i).property)
    have de (z) (hz : z ∈ V) (t : W ℝ Ω m p) :
        HasFDerivAt (fun y => e y t) (A z t) z := by
      have hd := localClassical (f t) (fun i => g i t) (c t) (fun i => cg i t) (weak t) hz
      have eq : A z t = ∑ i, g i t z • π i := by
        simp only [A,sum_apply,ContinuousLinearMap.smulRight_apply,
          dl _ z hz]
      rw [eq]
      exact hd.congr_of_eventuallyEq ((V.isOpen.eventually_mem hz).mono fun y hy => d y hy t)
    refine ⟨e,C,f,b,d,c,a,?_⟩
    intro k hk
    cases k with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      apply dualContinuous e A de (C := ∑ i, B i * ‖π i‖)
      intro z hz
      refine (norm_sum_le Finset.univ (fun i => (l i z).smulRight (π i))).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (bl i z hz) (norm_nonneg _)
    | succ k =>
      have sA : ContDiffOn ℝ k A V := by
        unfold A
        exact ContDiffOn.sum (fun i _ => (sl i k (by omega)).smulRight contDiffOn_const)
      rw [Nat.cast_succ]
      exact dualSmooth e A de sA

theorem joint (hp : 4 < p.toReal) (ho : IsOpen O) (cu : ∀ h ∈ O, ContinuousOn (f h) Ω)
    (all : ∀ n : ℕ, Regular O p (induced f Ω) (n+1)) :
    ContDiffOn ℝ ∞ (fun y : J × X => f y.1 y.2) (O ×ˢ (Ω : Set X)) := by
  rw [contDiffOn_infty]
  intro n
  apply contDiffOn_of_locally_contDiffOn
  intro y hy
  obtain ⟨V,hV,hz⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open
    (Ω := Ω) (isCompact_singleton (x := y.2)) (singleton_subset_iff.mpr hy.2)
  obtain ⟨D,hD,hVD⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open hV.1 hV.2
  have sd : D ≤ Ω := fun _ hx => hD.2 (subset_closure hx)
  have sv : V ≤ D := fun _ hx => hVD (subset_closure hx)
  obtain ⟨w,sw,ew⟩ := (all (n+1)).sobolev ho hD
  obtain ⟨e,_,a,_,ea,ca,ra,se⟩ := smoothEval (show RelativelyCompactIn V D from ⟨hV.1,hVD⟩)
    hp (n+1) (P102.U4.zeroSobolevIndex 4 (n+2)) (by simp [P102.U4.zeroSobolevIndex])
  have E (h) (hh : h ∈ O) : EqOn (f h) (a (w h)) V := by
    have hf : LocallyIntegrableOn (f h) Ω volume := (cu h hh).locallyIntegrableOn Ω.isOpen.measurableSet
    have ae : (sobolevUnderlying (w h) : X → ℝ) =ᵐ[domainMeasure D] f h :=
      (P102.U4.regular_injectivity 4 ℝ D _ _ (P102.U4.domainLp_locallyIntegrable D p _)
        (hf.mono_set sd)).mp ((ew h hh).symm.trans (P201.Weyl.regular_restriction sd _ hf))
    have le : domainMeasure V ≤ domainMeasure D := Measure.restrict_mono sv le_rfl
    exact Measure.eqOn_open_of_ae_eq (μ := volume)
      (Filter.EventuallyEq.trans (ae_mono le ae.symm) (ra (w h))) V.isOpen
      ((cu h hh).mono (sv.trans sd)) (ca _).continuousOn
  have s : ContDiffOn ℝ n (fun z : J × X => e z.2 (w z.1)) (O ×ˢ (V : Set X)) :=
    ((se n (Nat.lt_succ_self n)).comp contDiffOn_snd (fun _ h => h.2)).clm_apply
      (((contDiffOn_infty.mp sw) n).comp contDiffOn_fst (fun _ h => h.1))
  refine ⟨O ×ˢ (V : Set X),ho.prod V.isOpen,⟨hy.1,hz (mem_singleton _)⟩,?_⟩
  exact (s.congr (fun z h => (E z.1 h.1 h.2).trans (ea z.2 h.2 (w z.1)).symm)).mono
    inter_subset_right
end Evaluation

theorem smoothInterior : Spec.smoothInterior := by
  intro Ω s L F _ ell q _ hq J _ _ _ O ho u w sw cu rep eq k
  have hp : 4 < (q : ℝ≥0∞).toReal := by
    rw [ENNReal.coe_toReal]
    exact_mod_cast hq
  exact joint (Ω := Ω) (f := fun h => u h k) hp ho (fun h hh => cu h hh k)
    (fun n => allOrders L F ell hp ho u w sw cu rep eq n k)
end Interior
end IndexGeometry.GEO12.ASD.Obstruction.Bootstrap
