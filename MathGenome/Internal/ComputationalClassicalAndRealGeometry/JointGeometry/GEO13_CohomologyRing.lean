import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Homology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CohomologyRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Comparison.DeRhamRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LefschetzAbsoluteCohomology

noncomputable section

open CategoryTheory HomologicalComplex Opposite
open scoped TensorProduct

universe w

namespace JointGeometry.CohomologyRing

open JointGeometry.CohomologyRing.Specs (F₂)
open P202Specs.CohomologyPairs (cochainSequence)
open P202Specs.RelativeSingularChains (sequence)
open P202Specs.SingularChains (ordinaryFunctor)
open P202Specs.ChainLES (connecting)
open P202Specs.RelativeCupProduct (TwoSubspaces sumCochains)
open P202Specs.CupProduct (castCochain)

abbrev naturalRing := Specs.naturalRing
abbrev naturalRelativeProduct := Specs.naturalRelativeProduct
abbrev relativeCochainCup := Specs.relativeCochainCup

theorem ringProduct : Specs.ringProduct_type.{w} := by
  intro X p q
  rfl

theorem relativeProduct : Specs.relativeProduct_type.{w} := by
  intro P h p q
  rfl

private theorem modTwo_sign {V : Type*} [AddCommGroup V] [Module F₂ V] (n : ℕ) (a : V) :
    (-1 : ℤ)^n • a = a := by
  have h : (-1 : F₂) = 1 := ZMod.neg_eq_self_mod_two 1
  rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg, Int.cast_one, h, one_pow, one_smul]

theorem cupComm : Specs.cupComm_type.{w} := by
  intro X p q a b
  have h := (naturalRing.ring X).graded_commutative p q a b
  rw [modTwo_sign] at h
  exact h

theorem crossEvaluation : Specs.crossEvaluation_type.{w} := by
  intro X Y p q a b z t
  exact P202.DeRhamRing.externalCup_evaluation F₂ p q
    (P202.EilenbergZilber.externalProductData F₂)
    (naturalRing.ring (P202Specs.AlexanderWhitney.productSpace X Y)) a b z t

theorem evaluationDuality : Specs.evaluationDuality_type.{u,w} := by
  intro K _
  exact ⟨fun X n => P202.UniversalCoefficients.evaluation_bijective K
      ((Homology.chains K).obj X) n,
    fun P n => P202.UniversalCoefficients.evaluation_bijective K (Homology.relativeChains K P) n⟩

theorem evaluationNaturality : Specs.evaluationNaturality_type.{w} := by
  constructor
  · intro X Y f n a z
    have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
      ((Homology.chains F₂).map f) LinearMap.id n a z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
    exact h
  · intro P Q f n a z
    have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
      ((Homology.relativeChainFunctor F₂).map f) LinearMap.id n a z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
    exact h

private theorem sumValue_cast (P : TwoSubspaces.{w}) {m n : ℕ} (h : m = n)
    (a : (sumCochains F₂ P).X (m : ℤ)) :
    P202.RelativeCupProduct.sumValueLinear F₂ P n (h ▸ a) =
      castCochain F₂ h (P202.RelativeCupProduct.sumValueLinear F₂ P m a) := by
  subst n
  rfl

open P202.RelativeCupProduct (sumValueLinear_injective sumValueLinear_d cochainCup_value
  relativeValueLinear_d relativeValueLinear) in
theorem relativeLeibniz : Specs.relativeLeibniz_type.{w} := by
  intro P p q a b
  apply sumValueLinear_injective F₂ P (p+q+1)
  rw [sumValueLinear_d, map_add, sumValue_cast]
  unfold Specs.relativeCochainCup
  erw [cochainCup_value F₂ P p q, cochainCup_value F₂ P (p+1) q,
    cochainCup_value F₂ P p (q+1), relativeValueLinear_d F₂ P.leftPair p,
    relativeValueLinear_d F₂ P.rightPair q]
  simpa only [castCochain, modTwo_sign] using P202.CupProduct.cup_leibniz F₂ P.space p q
    (relativeValueLinear F₂ P.leftPair p a) (relativeValueLinear F₂ P.rightPair q b)

theorem connectingEvaluation : Specs.connectingEvaluation_type.{w} := by
  intro P n a z
  let S := sequence (ordinaryFunctor F₂ F₂) P
  let T := cochainSequence F₂ F₂ P
  have hS := P202.RelativeSingularChains.ordinary_short_exact F₂ F₂ P
  have hT := P202.CohomologyPairs.short_exact F₂ F₂ P
  change P202Specs.UniversalCoefficients.evaluation F₂ F₂ S.X₃ (n+1)
    (connecting hT n (n+1) (by simp) a) z =
      P202Specs.UniversalCoefficients.evaluation F₂ F₂ S.X₁ n a
        (connecting hS (n+1) n (by simp) z)
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (T.X₃.homologyπ n)).mp inferInstance a
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (S.X₃.homologyπ (n+1))).mp inferInstance z
  have ha : T.X₃.d n (n+1) (T.X₃.iCycles n a) = 0 :=
    congrArg (fun f => f a) (T.X₃.iCycles_d n (n+1))
  have hz : S.X₃.d (n+1) n (S.X₃.iCycles (n+1) z) = 0 :=
    congrArg (fun f => f z) (S.X₃.iCycles_d (n+1) n)
  obtain ⟨c, hc, b, ⟨hb, hbc⟩, _⟩ :=
    P202.ChainLES.lifts_exist T hT n (n+1) (by simp) _ ha
  obtain ⟨v, hv, x, ⟨hx, hxc⟩, _⟩ :=
    P202.ChainLES.lifts_exist S hS (n+1) n (by simp) _ hz
  let b' := T.X₁.cyclesMk b _ rfl (hbc _)
  let x' := S.X₁.cyclesMk x _ rfl (hxc _)
  have hbi : T.X₁.iCycles (n+1) b' = b := T.X₁.i_cyclesMk _ _ _ _
  have hxi : S.X₁.iCycles n x' = x := S.X₁.i_cyclesMk _ _ _ _
  rw [P202.LefschetzAbsoluteCohomology.connecting_rep F₂ T hT n (n+1) (by simp)
        a c hc b' (by rw [hbi]; exact hb),
      P202.LefschetzAbsoluteCohomology.connecting_rep F₂ S hS (n+1) n (by simp)
        z v hv x' (by rw [hxi]; exact hx)]
  erw [P202.DeRhamRing.evaluation_cycles F₂ F₂ S.X₃ (n+1) b' z,
    P202.DeRhamRing.evaluation_cycles F₂ F₂ S.X₁ n a x']
  change (show S.X₃.X (n+1) →ₗ[F₂] F₂ from T.X₁.iCycles (n+1) b') (S.X₃.iCycles (n+1) z) =
    (show S.X₁.X n →ₗ[F₂] F₂ from T.X₃.iCycles n a) (S.X₁.iCycles n x')
  change T.g.f n c = T.X₃.iCycles n a at hc
  change T.f.f (n+1) b = T.X₂.d n (n+1) c at hb
  change S.g.f (n+1) v = S.X₃.iCycles (n+1) z at hv
  change S.f.f n x = S.X₂.d (n+1) n v at hx
  rw [hbi, hxi, ← hv, ← hc]
  have h₁ := congrArg (fun f : S.X₂.X (n+1) →ₗ[F₂] F₂ => f v) hb
  have h₂ := congrArg (fun y => (show S.X₂.X n →ₗ[F₂] F₂ from c) y) hx
  exact h₁.trans h₂.symm

theorem restrictedClassOnBoundary : Specs.restrictedClassOnBoundary_type.{w} := by
  intro P n a z
  let S := sequence (ordinaryFunctor F₂ F₂) P
  let h := P202.RelativeSingularChains.ordinary_short_exact F₂ F₂ P
  have hzero : connecting h (n+1) n (by simp) ≫ homologyMap S.f n = 0 :=
    (shortExact_of_degreewise_shortExact S h).δ_comp (n+1) n (by simp)
  have hz := congrArg (fun m : S.X₃.homology (n+1) ⟶ S.X₂.homology n => m z) hzero
  have he := evaluationNaturality.1 P.inclusion n a (connecting h (n+1) n (by simp) z)
  refine he.trans ?_
  change Homology.Specs.kronecker F₂ P.space n a
    ((connecting h (n+1) n (by simp) ≫ homologyMap S.f n) z) = 0
  rw [hz]
  exact map_zero _

end JointGeometry.CohomologyRing
