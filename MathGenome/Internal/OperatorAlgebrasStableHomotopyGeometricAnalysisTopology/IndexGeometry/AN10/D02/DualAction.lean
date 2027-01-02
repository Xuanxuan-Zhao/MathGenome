import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.DualAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Amenable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Reiter

noncomputable section
namespace IndexGeometry.AN10.D02.DualAction
open MeasureTheory Covariance.Spec FullNorm.Spec RegularComparison.Spec Filter Topology
open scoped CStarAlgebra
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {μ : Measure G} {hμ : Haar.Spec.LeftHaar μ}
    {B : Type z} [NonUnitalCStarAlgebra B]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "D" => CompactlySupportedContinuousMap G A
local notation "X" => PontryaginDual G

private def twist (χ : X) (f : D) : D :=
  ⟨⟨fun s => (χ s : ℂ) • f s, (map_continuous χ).subtype_val.smul f.continuous⟩, by
    apply HasCompactSupport.intro f.hasCompactSupport
    intro s hs
    change (χ s : ℂ) • f s = 0
    rw [image_eq_zero_of_notMem_tsupport hs, smul_zero]⟩

omit [T2Space G] [LocallyCompactSpace G] in
private lemma twist_one (f : D) : twist 1 f = f := by
  ext s
  change ((1 : X) s : ℂ) • f s = _
  simp

omit [T2Space G] [LocallyCompactSpace G] in
private lemma twist_mul (χ ψ : X) (f : D) :
    twist (χ * ψ) f = twist χ (twist ψ f) := by
  ext s
  change ((χ s * ψ s : Circle) : ℂ) • f s = (χ s : ℂ) • (ψ s : ℂ) • f s
  rw [Circle.coe_mul, mul_smul]

variable {j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B} (hj : IsFull α μ hμ j)
include hj in
private lemma continuous_test (f : D) : Continuous fun χ : X => j (twist χ f) := by
  let : IsFiniteMeasureOnCompacts μ := ⟨fun {K} => hμ.2.1.1 K⟩
  apply continuous_iff_continuousAt.mpr
  intro ψ
  let F := fun (χ : X) (s : G) => ‖(χ s : ℂ) • f s - (ψ s : ℂ) • f s‖
  have hc : Continuous (fun p : X × G => p.1 p.2) := by
    change Continuous (fun p : (G →ₜ* Circle) × G => p.1 p.2)
    exact continuous_eval
  have hi : Continuous (fun χ => ∫ s, F χ s ∂μ) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (f := F) f.hasCompactSupport
    · exact ((hc.subtype_val.smul (f.continuous.comp continuous_snd)).sub
        (((map_continuous ψ).comp continuous_snd).subtype_val.smul
          (f.continuous.comp continuous_snd))).norm.continuousOn
    · intro χ s _ hs
      simp [F,image_eq_zero_of_notMem_tsupport hs]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hi.continuousAt.eventually (gt_mem_nhds
    (show (∫ s, F ψ s ∂μ) < ε by simpa [F] using he))] with χ h
  rw [dist_eq_norm_sub, ← map_sub]
  exact (hj.2.2.2.2.2 _).trans_lt h

include hj in
private lemma assemble {K : Type*} [NonUnitalCStarAlgebra K]
    (R : B →⋆ₙₐ[ℂ] K) (hi : Isometry R)
    (U : X → K ≃⋆ₐ[ℂ] K) (hu : ∀ χ f, U χ (R (j f)) = R (j (twist χ f))) :
    ∃ β : System B X, ∀ χ f, β.val χ (j f) = j (twist χ f) := by
  have hr (χ : X) (b : B) : U χ (R b) ∈ Set.range R := by
    refine hj.2.1.induction_on b (hi.isClosedEmbedding.isClosed_range.preimage
      ((StarAlgEquiv.isometry (U χ)).continuous.comp hi.continuous)) ?_
    exact fun f => ⟨_, (hu χ f).symm⟩
  choose T ht using hr
  have iso (χ : X) : Isometry (T χ) := by
    apply Isometry.of_dist_eq
    intro a b
    rw [← hi.dist_eq, ht, ht, (StarAlgEquiv.isometry (U χ)).dist_eq, hi.dist_eq]
  have test (χ : X) (f : D) : T χ (j f) = j (twist χ f) :=
    hi.injective ((ht χ _).trans (hu χ f))
  have one (b : B) : T 1 b = b := by
    refine hj.2.1.induction_on b (isClosed_eq (iso 1).continuous continuous_id) ?_
    intro f
    rw [test, twist_one]
  have mul (χ ψ : X) (b : B) : T (χ * ψ) b = T χ (T ψ b) := by
    refine hj.2.1.induction_on b (isClosed_eq (iso _).continuous
      ((iso χ).continuous.comp (iso ψ).continuous)) ?_
    intro f
    rw [test, test, test, twist_mul]
  let E : X → B ≃⋆ₐ[ℂ] B := fun χ =>
    { toFun := T χ
      invFun := T χ⁻¹
      left_inv := fun b => by rw [← mul,inv_mul_cancel,one]
      right_inv := fun b => by rw [← mul,mul_inv_cancel,one]
      map_add' := fun a b => hi.injective (by simp only [ht,map_add])
      map_mul' := fun a b => hi.injective (by simp only [ht,map_mul])
      map_star' := fun a => hi.injective (by simp only [ht,map_star])
      map_smul' := fun c a => hi.injective (by simp only [ht,map_smul]) }
  let β : X →* (B ≃⋆ₐ[ℂ] B) :=
    { toFun := E
      map_one' := DFunLike.ext _ _ one
      map_mul' := fun χ ψ => DFunLike.ext _ _ (mul χ ψ) }
  refine ⟨⟨β, ?_⟩,test⟩
  intro b
  change Continuous fun χ => T χ b
  apply continuous_iff_continuousAt.mpr
  intro ψ
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨f,hf⟩ := hj.2.1.exists_dist_lt b (show 0 < ε/3 by positivity)
  have hc : Continuous fun χ => T χ (j f) := by
    simp_rw [test]
    exact continuous_test hj f
  filter_upwards [Metric.tendsto_nhds.mp (hc.tendsto ψ) (ε/3) (by positivity)] with χ h
  refine lt_of_le_of_lt (dist_triangle4 (T χ b) (T χ (j f)) (T ψ (j f)) (T ψ b)) ?_
  rw [(iso χ).dist_eq, (iso ψ).dist_eq, dist_comm (j f)]
  linarith

local notation "L" => Lp H 2 μ

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [CompleteSpace H] in
private lemma multiplier (χ : X) :
    ∃ M : L ≃ₗᵢ[ℂ] L, ∀ x, ⇑(M x) =ᵐ[μ] fun s => (χ s : ℂ) • x s := by
  let F := fun (ψ : X) (x : L) (s : G) => (ψ s : ℂ) • x s
  have hm (ψ : X) (x : L) : MemLp (F ψ x) 2 μ := by
    apply (Lp.memLp x).of_le
    · exact (map_continuous ψ).subtype_val.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable x)
    · filter_upwards with s
      simp [F,norm_smul]
  let J := fun ψ x => (hm ψ x).toLp (F ψ x)
  have he (ψ : X) (x : L) : ⇑(J ψ x) =ᵐ[μ] F ψ x := (hm ψ x).coeFn_toLp
  let T : L →ₗᵢ[ℂ] L :=
    { toFun := J χ
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [he χ (x+y), Lp.coeFn_add (J χ x) (J χ y), he χ x, he χ y,
          Lp.coeFn_add x y] with s a b c d e
        simp only [a,b,Pi.add_apply,c,d,F,e,smul_add]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [he χ (c • x), Lp.coeFn_smul c (J χ x), he χ x,
          Lp.coeFn_smul c x] with s a b d e
        simp only [RingHom.id_apply,a,b,Pi.smul_apply,d,F,e,smul_comm c]
      norm_map' := by
        intro x
        have e : ∀ᵐ s ∂μ, ‖J χ x s‖ = ‖x s‖ := by
          filter_upwards [he χ x] with s a
          simp [a,F,norm_smul]
        exact le_antisymm (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.le))
          (Lp.norm_le_norm_of_ae_le (e.mono fun _ h => h.ge)) }
  have hs : Function.Surjective T := by
    intro x
    refine ⟨J χ⁻¹ x, Lp.ext ?_⟩
    filter_upwards [he χ (J χ⁻¹ x),he χ⁻¹ x] with s a b
    change J χ (J χ⁻¹ x) s = x s
    rw [a]
    change (χ s : ℂ) • J χ⁻¹ x s = _
    rw [b]
    change (χ s : ℂ) • (((χ s)⁻¹ : Circle) : ℂ) • x s = _
    rw [← mul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
  exact ⟨LinearIsometryEquiv.ofSurjective T hs,he χ⟩

private lemma conjugate (π : Star.Spec.Representation A H)
    (R : Star.Spec.Representation B (Lp H 2 μ))
    (hr : ∀ f, Regular α μ hμ π f (R (j f))) (χ : X)
    (M : L ≃ₗᵢ[ℂ] L) (hm : ∀ x, ⇑(M x) =ᵐ[μ] fun s => (χ s : ℂ) • x s)
    (f : D) : M.conjStarAlgEquiv (R (j f)) = R (j (twist χ f)) := by
  obtain ⟨p,ha,hu,he⟩ := hr f
  obtain ⟨q,hb,hv,hd⟩ := hr (twist χ f)
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := M.surjective y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, M.symm_apply_apply, he, hd]
  change M.toLinearIsometry.toContinuousLinearMap (∫ t, p.val.1 (f t) (p.val.2.val t x) ∂μ) =
    ∫ t, q.val.1 (twist χ f t) (q.val.2.val t (M x)) ∂μ
  rw [← M.toLinearIsometry.toContinuousLinearMap.integral_comp_comm (Covariance.integrable μ hμ p f x)]
  apply integral_congr_ae
  filter_upwards with t
  have hp : MeasurePreserving (fun s => t⁻¹*s) μ μ :=
    ⟨(continuous_const_mul _).measurable,
      D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩
  apply Lp.ext
  filter_upwards [hm (p.val.1 (f t) (p.val.2.val t x)),ha (f t) (p.val.2.val t x),
    hu t x, hb (twist χ f t) (q.val.2.val t (M x)), hv t (M x),
    hp.quasiMeasurePreserving.ae_eq_comp (hm x)] with s a b c d e g
  simp only [Function.comp_apply] at g
  change M (p.val.1 (f t) (p.val.2.val t x)) s = q.val.1 (twist χ f t) (q.val.2.val t (M x)) s
  rw [a,b,c,d,e,g]
  have ht : twist χ f t = (χ t : ℂ) • f t := rfl
  rw [ht, map_smul (α.val s⁻¹), map_smul π, smul_apply, map_smul,
    ← mul_smul, ← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]

include hj in
private lemma actionFromRegular (π : Star.Spec.Representation A H)
    (R : Star.Spec.Representation B (Lp H 2 μ)) (hi : Isometry R)
    (hr : ∀ f, Regular α μ hμ π f (R (j f))) :
    ∃ β : System B X, ∀ χ f, β.val χ (j f) = j (twist χ f) := by
  choose M hm using (multiplier (μ := μ) (H := H) (G := G))
  exact assemble hj R hi (fun χ => (M χ).conjStarAlgEquiv)
    (fun χ => conjugate π R hr χ (M χ) (hm χ))

include hj in
private lemma implemented (π : Star.Spec.Representation A H)
    (R : Star.Spec.Representation B (Lp H 2 μ))
    (hr : ∀ f, Regular α μ hμ π f (R (j f)))
    (β : System B X) (hb : ∀ χ f, β.val χ (j f) = j (twist χ f)) (χ : X) :
    ∃ M : L ≃ₗᵢ[ℂ] L, (∀ ξ, ⇑(M ξ) =ᵐ[μ] fun s => (χ s : ℂ) • ξ s) ∧
      ∀ b ξ, R (β.val χ b) (M ξ) = M (R b ξ) := by
  obtain ⟨M,hm⟩ := multiplier (μ := μ) (H := H) χ
  refine ⟨M,hm,?_⟩
  intro b ξ
  have e : M.conjStarAlgEquiv (R b) = R (β.val χ b) := by
    refine hj.2.1.induction_on b (isClosed_eq
      ((StarAlgEquiv.isometry M.conjStarAlgEquiv).continuous.comp (map_continuous R))
      ((map_continuous R).comp (StarAlgEquiv.isometry (β.val χ)).continuous)) ?_
    intro f
    rw [hb]
    exact conjugate π R hr χ M hm f
  rw [← e, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, M.symm_apply_apply]

include hj in
private lemma faithfulRegular (π : Star.Spec.Representation A H)
    (hp : Star.Spec.Nondegenerate A H π) (hi : Function.Injective π) :
    ∃ R : Star.Spec.Representation B (Lp H 2 μ),
      Star.Spec.Nondegenerate B (Lp H 2 μ) R ∧ Isometry R ∧
      ∀ f, Regular α μ hμ π f (R (j f)) := by
  obtain ⟨p,ha,hu,_⟩ := RegularPair.regular α μ hμ π hp
  obtain ⟨R,⟨hn,he,_⟩,_⟩ := FullNorm.extension μ hμ j hj p
  have hr : ∀ f, Regular α μ hμ π f (R (j f)) := fun f => ⟨p,ha,hu,he f⟩
  refine ⟨R,hn,Amenable.isometric α μ hμ (reiter.2 G) π hp hi j hj R ?_,hr⟩
  intro f T ht
  exact (Reduced.comparison α μ hμ π hp π hp hi f _ (hr f) T ht).2 hi

theorem dualAction : Spec.dualAction.{u,v,w,z} := by
  intro A _ G _ _ _ _ _ α μ hμ B _ j hj
  obtain ⟨K,n,i,c,_,_,ρ,_,_,hi,hp⟩ := C03.Faithful.faithfulSum A
  obtain ⟨S,_,hs,hr⟩ := faithfulRegular hj ρ hp hi.injective
  obtain ⟨β,hb⟩ := actionFromRegular hj ρ S hs hr
  refine ⟨β,fun χ f => ⟨twist χ f,fun _ => rfl,hb χ f⟩,?_⟩
  intro H _ _ _ π hn hf
  obtain ⟨R,hR,hiso,hreg⟩ := faithfulRegular hj π hn hf
  exact ⟨R,hR,hiso,hreg,implemented hj π R hreg β hb⟩

end IndexGeometry.AN10.D02.DualAction
