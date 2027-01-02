import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Takai
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TakaiSpan
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TakaiKernels
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.D02.Takai
open MeasureTheory Covariance.Spec FullNorm.Spec Haar.Spec Specs.FourierAN06.LCA
open scoped CStarAlgebra ZeroAtInfty
universe u v w z d
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
open private liftStrong shiftMP from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DoubleRegular

variable {A : Type u} [NonUnitalCStarAlgebra A]
  {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] {α : System A G}
  (μ : Measure G) (hμ : LeftHaar μ)
  {B : Type z} [NonUnitalCStarAlgebra B]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B) (hj : IsFull α μ hμ j)
local notation "E" => Lp H 2 μ
local notation "X" => PontryaginDual G

include hj in
private lemma intertwine (p : CovariantPair α H) (R : Star.Spec.Representation B H)
    (hr : ∀ f y, R (j f) y = integrated μ hμ p f y)
    (U : H ≃ₗᵢ[ℂ] H) (θ : B → B) (hc : Continuous θ)
    (h : ∀ f, ∃ g, θ (j f) = j g ∧ ∀ t y,
      U (p.val.1 (f t) (p.val.2.val t y)) = p.val.1 (g t) (p.val.2.val t (U y))) :
    ∀ b y, U (R b y) = R (θ b) (U y) := by
  intro b y
  refine closure_minimal (s := Set.range j) ?_
    (isClosed_eq (U.continuous.comp ((map_continuous R).clm_apply (continuous_const (y := y))))
      (((map_continuous R).comp hc).clm_apply (continuous_const (y := U y)))) (hj.2.1 b)
  rintro _ ⟨f,rfl⟩
  obtain ⟨g,hg,he⟩ := h f
  change U (R (j f) y) = R (θ (j f)) (U y)
  rw [hg,hr,hr,integrated,integrated]
  change U.toLinearIsometry.toContinuousLinearMap _ = _
  rw [← U.toLinearIsometry.toContinuousLinearMap.integral_comp_comm
    (Covariance.integrable μ hμ p f y)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => he t y)

private lemma spatialRange (p : CovariantPair α H) (hp : Function.Injective p.val.1)
    (q : CovariantPair α E) (L : Cc G → E →L[ℂ] E)
    (N : C₀(G, ℂ) →L[ℂ] E →L[ℂ] E)
    (ha : ∀ a y, ⇑(q.val.1 a y) =ᵐ[μ] fun s => p.val.1 (α.val s⁻¹ a) (y s))
    (hu : ∀ t y, ⇑(q.val.2.val t y) =ᵐ[μ] fun s => y (t⁻¹*s))
    (hl : ∀ f y, L f y = ∫ t, f t • q.val.2.val t y ∂μ)
    (hn : ∀ h y, ⇑(N h y) =ᵐ[μ] fun s => h s • y s) (hμ : LeftHaar μ) :
    (↑(Submodule.span ℂ {T : E →L[ℂ] E |
      ∃ (a : A) (f : Cc G) (h : C₀(G, ℂ)), T = q.val.1 a * L f * N h}).topologicalClosure :
      Set (E →L[ℂ] E)) = Kernels.spatial μ p.val.1 := by
  obtain ⟨q',L',M,hq,ht,hl',hm,_,hs⟩ :=
    TakaiKernels.takaiKernels μ hμ α p.val.1 hp p.property.1
  have eq : q'.val.1 = q.val.1 := by
    ext a y : 2
    exact Lp.ext ((hq a y).trans (ha a y).symm)
  have el : L' = L := by
    funext f
    ext y : 1
    rw [hl',hl]
    apply integral_congr_ae
    filter_upwards with t
    rw [show q'.val.2.val t y = q.val.2.val t y from Lp.ext ((ht t y).trans (hu t y).symm)]
  have em : M = ⇑N := by
    funext h
    ext y : 1
    exact Lp.ext ((hm h y).trans (hn h y).symm)
  rw [eq,el,em] at hs
  exact hs

theorem takai : Spec.takai.{u,v,z,d} := by
  intro A _ G _ _ _ _ _ α μ hμ B _ j hj
  obtain ⟨β,hβ,_⟩ := DualAction.dualAction.{u,v,0,z} α μ hμ j hj
  obtain ⟨iμ,rμ,m,hm,hc⟩ := DoubleRegular.normalized μ hμ
  refine ⟨β,iμ,rμ,m,hm,hc,hβ,?_⟩
  intro D _ k hk
  obtain ⟨γ,hγ,_⟩ := DualAction.dualAction.{z,v,0,d} β m hm k hk
  obtain ⟨F,n,i,c,_,p,_,_,hp,_⟩ := DoubleRegular.faithful α μ hμ
  obtain ⟨q,r,S,L,N,ha,hu,hr,hM,hs,hS,hl,hn,_,he⟩ :=
    TakaiSpan.identify α μ hμ m hm hc j hj β hβ k hk p hp
  refine ⟨γ,Lp F 2 μ,_,_,_,p,S,hγ,hp,hS,he.trans
    (spatialRange μ p hp q L N ha hu hl hn hμ),?_⟩
  intro x
  obtain ⟨W,hw,_⟩ := liftStrong μ hμ p.val.2.val p.val.2.property
  let U := (q.val.2.val x⁻¹).trans (W x)
  have hU (y) : ⇑(U y) =ᵐ[μ] fun s => p.val.2.val x (y (s*x)) := by
    refine (hw x (q.val.2.val x⁻¹ y)).trans ?_
    filter_upwards [hu x⁻¹ y] with s h
    rw [h,inv_inv,mul_comm x]
  refine ⟨U,hU,?_⟩
  have mp : MeasurePreserving (fun s => s*x) μ μ := measurePreserving_mul_right μ x
  have coeff (a : A) (y) : U (q.val.1 a y) = q.val.1 a (U y) := by
    apply Lp.ext
    filter_upwards [hU (q.val.1 a y),mp.quasiMeasurePreserving.ae_eq_comp (ha a y),
      ha a (U y),hU y] with s e f g h
    simp only [Function.comp_apply] at f
    rw [e,f,g,h]
    have hc' := p.property.2 x (α.val (s*x)⁻¹ a) (p.val.2.val x (y (s*x)))
    rw [LinearIsometryEquiv.symm_apply_apply,← StarAlgEquiv.mul_apply,← map_mul,
      mul_inv_rev,mul_inv_cancel_left] at hc'
    simpa only [mul_inv_rev] using hc'
  have shift (t : G) (y) : U (q.val.2.val t y) = q.val.2.val t (U y) := by
    apply Lp.ext
    filter_upwards [hU (q.val.2.val t y),mp.quasiMeasurePreserving.ae_eq_comp (hu t y),
      hu t (U y),(shiftMP μ t hμ).quasiMeasurePreserving.ae_eq_comp (hU y)]
      with s e f g h
    simp only [Function.comp_apply] at f h
    rw [e,f,g,h,mul_assoc]
  have first : ∀ b y, U (r.val.1 b y) = r.val.1 b (U y) := by
    apply intertwine μ hμ j hj q r.val.1 hr U id continuous_id
    intro f
    refine ⟨f,rfl,?_⟩
    intro t y
    rw [coeff,shift]
  have phase (η : PontryaginDual G) (y) :
      U (r.val.2.val η y) = (η x : ℂ) • r.val.2.val η (U y) := by
    apply Lp.ext
    filter_upwards [hU (r.val.2.val η y),mp.quasiMeasurePreserving.ae_eq_comp (hM η y),
      Lp.coeFn_smul (η x : ℂ) (r.val.2.val η (U y)),hM η (U y),hU y]
      with s e f g h l
    simp only [Function.comp_apply] at f
    rw [e,f,g,Pi.smul_apply,h,l,map_smul,map_mul,Circle.coe_mul,mul_comm, mul_smul]
  apply intertwine m hm k hk r S hs U _ (map_continuous (γ.val (bidualEvalValue x)))
  intro f
  obtain ⟨g,hg,hk'⟩ := hγ (bidualEvalValue x) f
  refine ⟨g,hk',?_⟩
  intro η y
  rw [first,phase,map_smul,hg,map_smul,smul_apply]
  rfl

end IndexGeometry.AN10.D02.Takai
