import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Compacts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Stability
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.ScalarK

noncomputable section
namespace IndexGeometry.AN10.D01.Compacts
open StableData.Spec Star.Spec StableOperations ProjectionNormal Groups Basics
open Algebra GrothendieckAddGroup InnerProductSpace
open IndexGeometry.AN10.Compacts.Spec (SequenceSpace K e11 basisVector corner)
open scoped ComplexOrder
set_option maxHeartbeats 2500000

section
variable {A D : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (f : A →⋆ₙₐ[ℂ] D) (g : D →⋆ₙₐ[ℂ] A)

private lemma cancelAmp (h : Function.LeftInverse g f) {n} (x : AugMat A n) :
    amp (unitMap g) (amp (unitMap f) x) = x := by
  have e : g.comp f = NonUnitalStarAlgHom.id ℂ A := DFunLike.ext _ _ h
  rw [← ampComp, e, ampIdentity]

private lemma cancelZero (h : Function.LeftInverse g f) :
    Function.LeftInverse (kZero g) (kZero f) := by
  intro z
  apply Subtype.ext
  refine gv_ext ((gvMap (unitMap g)).comp (gvMap (unitMap f))) (AddMonoidHom.id _) ?_ z.val
  intro n x hx
  rw [AddMonoidHom.comp_apply,gv_of,gv_of]
  exact congrArg of (vcongr _ hx (cancelAmp f g h x))

private lemma cancelOne (h : Function.LeftInverse g f) :
    Function.LeftInverse (kOne g) (kOne f) := by
  intro z
  obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep z
  exact ucCongr (ampU g (ampU f hx)) hx (cancelAmp f g h x)
end

private abbrev singletonMat (q : K) : AugMat K 1 :=
  CStarMatrix.ofMatrix (fun _ _ : Fin 1 => inclusion K q)

private lemma singletonStar (q : K) : star (singletonMat q) = singletonMat (star q) := by
  apply CStarMatrix.ext
  intro i j
  exact (map_star (inclusion K) q).symm

private lemma singletonMul (q t : K) :
    singletonMat q * singletonMat t = singletonMat (q*t) := by
  apply CStarMatrix.ext
  intro i j
  change (∑ _ : Fin 1, inclusion K q * inclusion K t) = inclusion K (q*t)
  simp

private abbrev delta : SequenceSpace := basisVector 0

private lemma delta_norm : ‖delta‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ => ℂ) 2 0 1‖ = 1
  rw [lp.norm_single (by norm_num), norm_one]

private lemma delta_proj : rankOne ℂ delta delta = e11 := by
  apply ContinuousLinearMap.ext
  intro x
  change inner ℂ (lp.single 2 0 1 : SequenceSpace) x •
    (lp.single 2 0 1 : SequenceSpace) = lp.single 2 0 (x 0)
  rw [lp.inner_single_left, ← lp.single_smul]
  simp

private def theta (x y : SequenceSpace) : K :=
  ⟨rankOne ℂ x y, (IndexGeometry.AN10.Compacts.compact_iff _).mpr (by
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ x))⟩

private lemma theta_star (x y : SequenceSpace) : star (theta x y) = theta y x :=
  Subtype.ext (adjoint_rankOne (𝕜 := ℂ) x y)

private lemma theta_mul (x y z : SequenceSpace) (hy : ‖y‖ = 1) :
    theta x y * theta y z = theta x z := by
  apply Subtype.ext
  change rankOne ℂ x y ∘L rankOne ℂ y z = rankOne ℂ x z
  rw [rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, hy]
  simp

private lemma theta_proj (x : SequenceSpace) (hx : ‖x‖ = 1) :
    Projection (U K) (singletonMat (theta x x)) :=
  ⟨by rw [singletonStar,theta_star], by rw [singletonMul,theta_mul _ _ _ hx]⟩

private lemma all_lines (z : K0 K) (h : Spec.represents projectionMonoid scalarRank z e11)
    (x : SequenceSpace) (hx : ‖x‖ = 1) :
    Spec.represents projectionMonoid scalarRank z (rankOne ℂ x x) := by
  obtain ⟨q,hq,hp,hz⟩ := h
  have eq : q = theta delta delta := Subtype.ext (hq.trans delta_proj.symm)
  subst q
  refine ⟨theta x x,rfl,theta_proj x hx,hz.trans (congrArg of (veq hp (theta_proj x hx) ?_))⟩
  apply eqOf (v := singletonMat (theta x delta)) hp (theta_proj x hx)
  · rw [singletonStar,theta_star,singletonMul,theta_mul _ _ _ hx]
  · rw [singletonStar,theta_star,singletonMul,theta_mul _ _ _ delta_norm]

private lemma sendSingleton {A D : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (f : A →⋆ₙₐ[ℂ] D) (a : A) :
    amp (unitMap f) (CStarMatrix.ofMatrix (fun _ _ : Fin 1 => inclusion A a)) =
      CStarMatrix.ofMatrix (fun _ _ : Fin 1 => inclusion D (f a)) := by
  apply CStarMatrix.ext
  intro i j
  exact Unitization.starMap_inr f a

theorem calculation : Spec.calculation := by
  obtain ⟨f,hf,hs,he⟩ := FiniteCorners.scalars
  let g := (StarAlgEquiv.ofBijective f ⟨hf.injective,hs⟩).symm.toNonUnitalStarAlgHom
  have l : Function.LeftInverse g f :=
    (StarAlgEquiv.ofBijective f ⟨hf.injective,hs⟩).symm_apply_apply
  have r : Function.LeftInverse f g :=
    (StarAlgEquiv.ofBijective f ⟨hf.injective,hs⟩).apply_symm_apply
  let i := Stability.inclusion ℂ
  refine ⟨ScalarK.rankIso,ScalarK.trivialK1,?_,projectionMonoid,scalarRank,?_⟩
  · have surj : Function.Surjective ((kOne f) ∘ (kOne i)) :=
      (cancelOne g f r).surjective.comp Stability.ontoOne
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    rw [ScalarK.k1_zero a, ScalarK.k1_zero b]
  · obtain ⟨p,s,e,hr⟩ := ScalarK.rankIso
    let c := AddEquiv.ofBijective (kZero i) ⟨Stability.injectiveZero,Stability.ontoZero⟩
    let d := AddEquiv.ofBijective (kZero f)
      ⟨(cancelZero f g l).injective,(cancelZero g f r).surjective⟩
    let E := d.symm.trans (c.symm.trans e)
    suffices h : Spec.represents projectionMonoid scalarRank (E.symm 1) e11 from
      ⟨E,h,all_lines _ h⟩
    obtain ⟨h,hz⟩ := hr 1 1 po
    have rk : ((CStarMatrix.ofMatrix.symm (1 : M ℂ 1)).rank : ℤ) = 1 := by
      change ((1 : Matrix (Fin 1) (Fin 1) ℂ).rank : ℤ) = 1
      simp [Matrix.rank_one]
    rw [rk] at hz
    have a : amp (inclusion ℂ) (1 : M ℂ 1) =
        CStarMatrix.ofMatrix (fun _ _ : Fin 1 => inclusion ℂ 1) := by
      apply CStarMatrix.ext
      intro j k
      rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
      rfl
    have b : amp (unitMap f) (amp (unitMap i) (amp (inclusion ℂ) (1 : M ℂ 1))) =
        singletonMat (f (i 1)) := by
      rw [a,sendSingleton,sendSingleton]
    have u := ampP (unitMap f) (ampP (unitMap i) (ampP (inclusion ℂ) (po (n:=1))))
    have t : Projection (U K) (singletonMat (f (i 1))) := b ▸ u
    refine ⟨f (i 1),(he 1).trans (one_smul ℂ _),t,?_⟩
    change gvMap (unitMap f) (gvMap (unitMap i) (e.symm 1).val) = of (v t)
    change (e.symm 1).val = of (v h) at hz
    rw [hz,gv_of,gv_of]
    exact congrArg of (vcongr _ t b)

end IndexGeometry.AN10.D01.Compacts
