import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Full
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RecoverPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Faithful

noncomputable section
namespace IndexGeometry.AN10.D02.Full
open MeasureTheory Covariance.Spec FullNorm.Spec Spec
open scoped CStarAlgebra
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
set_option maxHeartbeats 500000
variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : Type z} [NonUnitalCStarAlgebra B]
local notation "D" => CompactlySupportedContinuousMap G A
variable {μ : Measure G} {hμ : Haar.Spec.LeftHaar μ}
    {j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B}
    (hj : IsFull α μ hμ j)
local notation "Op" => H →L[ℂ] H

private theorem multiplierOfLeft (hd : DenseRange j) (R : Star.Spec.Representation B H)
    (L : Op) (hl : ∀ f, L * R (j f) ∈ Set.range R)
    (hs : ∀ f, star L * R (j f) ∈ Set.range R) : Multiplier R L := by
  have hc : IsClosed (Set.range R) := C02.Homomorphisms.quotientAndControl.2.2.2 B (Op) R
  have extend (M : Op) (hm : ∀ f, M * R (j f) ∈ Set.range R) (b : B) :
      M * R b ∈ Set.range R :=
    hd.induction_on b (hc.preimage (continuous_const.mul (map_continuous R))) hm
  have adj (T : Op) (ht : T ∈ Set.range R) : star T ∈ Set.range R := by
    obtain ⟨c,rfl⟩ := ht
    exact ⟨star c, map_star R c⟩
  intro b
  refine ⟨extend L hl b, ?_, extend _ hs b, ?_⟩
  · simpa only [star_mul, ← map_star, star_star] using adj _ (extend _ hs (star b))
  · simpa only [star_mul, ← map_star, star_star] using adj _ (extend _ hl (star b))

include hj in
private theorem correspondence (p : CovariantPair α H) :
    ∃ R : Star.Spec.Representation B H, Star.Spec.Nondegenerate B H R ∧
      Realizes μ hμ j p R := by
  obtain ⟨R,⟨hr,he,hp,hv⟩,_⟩ := FullNorm.extension μ hμ j hj p
  have coeff (a : A) (f : D) : ∃ k : D, (∀ s, k s = a * f s) ∧
      p.val.1 a * R (j f) = R (j k) := by
    obtain ⟨k,hk,h⟩ := hp a f
    exact ⟨k,hk,ContinuousLinearMap.ext h⟩
  have group (t : G) (f : D) : ∃ k : D, (∀ s, k s = α.val t (f (t⁻¹ * s))) ∧
      (p.val.2.val t : Op) * R (j f) = R (j k) := by
    obtain ⟨k,hk,h⟩ := hv t f
    exact ⟨k,hk,ContinuousLinearMap.ext h⟩
  refine ⟨R,hr,he,coeff,group,?_,?_,?_⟩
  · have left (a : A) (f : D) : p.val.1 a * R (j f) ∈ Set.range R := by
      obtain ⟨k,_,h⟩ := coeff a f
      exact ⟨j k,h.symm⟩
    intro a
    apply multiplierOfLeft hj.2.1 R _ (left a)
    rw [← map_star]
    exact left _
  · have left (t : G) (f : D) : (p.val.2.val t : Op) * R (j f) ∈ Set.range R := by
      obtain ⟨k,_,h⟩ := group t f
      exact ⟨j k,h.symm⟩
    intro t
    apply multiplierOfLeft hj.2.1 R _ (left t)
    rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
    have h := left t⁻¹
    rw [map_inv,LinearIsometryEquiv.inv_def] at h
    exact h
  · intro hin a b hab
    obtain ⟨g,hg,hk,_,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := (1 : G))) isOpen_univ (Set.subset_univ _)
    let c := star (a - b)
    let f : D := ⟨⟨fun t => g t • c, g.continuous.smul continuous_const⟩,
      (show HasCompactSupport g from hk).smul_right (f' := fun _ => c)⟩
    have hf : f 1 = c := by
      change g 1 • c = c
      rw [show g 1 = 1 from hg (Set.mem_singleton _), one_smul]
    obtain ⟨k,hk,ek⟩ := coeff a f
    obtain ⟨l,hl,el⟩ := coeff b f
    rw [hab] at ek
    have hkl := hj.1 (hin (ek.symm.trans el))
    have eq := (hk 1).symm.trans ((congrArg (fun d : D => d 1) hkl).trans (hl 1))
    rw [hf] at eq
    apply sub_eq_zero.mp
    apply mul_star_self_eq_zero.mp
    rw [sub_mul]
    exact sub_eq_zero.mpr eq

include hj in
private theorem integratedEquiv (H : Type w) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    ∃ E : CovariantPair α H ≃ {R : Star.Spec.Representation B H //
        Star.Spec.Nondegenerate B H R}, ∀ p, Realizes μ hμ j p (E p).val := by
  choose Q hn hq using fun p : CovariantPair α H => correspondence hj p
  let F := fun p => (⟨Q p, hn p⟩ : {R : Star.Spec.Representation B H //
    Star.Spec.Nondegenerate B H R})
  have bij : Function.Bijective F := by
    constructor
    · intro p q he
      have eq : Q p = Q q := congrArg Subtype.val he
      apply (RecoverPair.recovery μ hμ j hj (Q p) (hn p)).unique (hq p).1
      rw [eq]
      exact (hq q).1
    · rintro ⟨R,hr⟩
      obtain ⟨p,hp,_⟩ := RecoverPair.recovery μ hμ j hj R hr
      refine ⟨p, Subtype.ext ?_⟩
      change Q p = R
      apply DFunLike.ext
      intro b
      refine hj.2.1.induction_on b (isClosed_eq (map_continuous (Q p)) (map_continuous R)) ?_
      intro f
      exact ContinuousLinearMap.ext fun x => ((hq p).1 f x).trans (hp f x).symm
  exact ⟨Equiv.ofBijective F bij,hq⟩

theorem universal : Spec.universal.{u,v,w,z} := by
  refine ⟨FullNorm.construction,FullNorm.reduction,?_⟩
  intro A _ G _ _ _ _ _ α μ hμ B _ j hj
  refine ⟨fun {H} _ _ _ => integratedEquiv hj H, ?_⟩
  obtain ⟨K,n,i,c,π,ξ,R,_,_,hi,hr⟩ := C03.Faithful.faithfulSum B
  obtain ⟨E,hE⟩ := integratedEquiv hj (lp K 2)
  obtain ⟨p,hp⟩ := E.surjective ⟨R,hr⟩
  have h := hE p
  rw [hp] at h
  exact ⟨lp K 2, inferInstance, inferInstance, inferInstance, R, p, hi, hr, h,
    h.2.2.2.2.2 hi.injective⟩

end IndexGeometry.AN10.D02.Full
