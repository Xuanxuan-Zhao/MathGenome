import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Dixmier
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DixmierAdd
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DoublingLimit
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.Dixmier
open LogIdeal.Spec DixmierAdd ContinuousLinearMap Filter Topology
open ExpandedFA.TraceIdeals TraceClassDefinitions TraceNormIdeal
open scoped ComplexOrder
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H}

open private den bd sn pp np from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DixmierAdd

lemma sandwichMem (ha : MemLogIdeal A) (X Y : H →L[ℂ] H) :
    MemLogIdeal (X*A*Y) := by
  refine ⟨(ha.1.clm_comp X).comp_clm Y, ‖X‖ * ‖Y‖ * logNorm A, ?_⟩
  rintro _ ⟨n,rfl⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (bd ha n)
    (mul_nonneg (norm_nonneg X) (norm_nonneg Y)))
  change partialSum _ n.val / _ ≤ _ * (partialSum A n.val / _)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (KyFan.ideal H A X Y ha.1 _) (den n).le

lemma mulMem (ha : MemLogIdeal A) (B : H →L[ℂ] H) :
    MemLogIdeal (A*B) ∧ MemLogIdeal (B*A) :=
  ⟨by simpa only [one_mul] using sandwichMem ha 1 B,
   by simpa only [mul_one] using sandwichMem ha B 1⟩

lemma starMem (ha : MemLogIdeal A) : MemLogIdeal (star A) := by
  refine ⟨(FourVolumeAnalysis.AN09.singularSeq_adjoint A ha.1).1, ?_⟩
  have e : normalizedSum (star A) = normalizedSum A := by
    funext n
    exact congrArg (fun x => x / Real.log (1 + (n.val : ℝ))) (KyFan.invariance H A ha.1 n.val).1
  rw [e]
  exact ha.2

open Complex (I)

-- Projection onto the kernel of the complementary part works in either ideal.
private lemma extractPart {J : (H →L[ℂ] H) → Prop}
    (left : ∀ X Y, J X → J (Y*X)) {D : H →L[ℂ] H}
    (h : J (A-D)) (hd : IsSelfAdjoint D) (hz : D*A = 0) : J A := by
  let K := D.ker
  have : CompleteSpace K := D.isClosed_ker.completeSpace_coe
  have e : K.starProjection * A = A := by
    ext x
    apply Submodule.starProjection_eq_self_iff.mpr
    exact DFunLike.congr_fun hz x
  have z : D * K.starProjection = 0 := by
    ext x
    exact K.starProjection_apply_mem x
  have t := congrArg star z
  rw [star_mul,(isSelfAdjoint_starProjection K).star_eq,hd.star_eq,star_zero] at t
  simpa only [mul_sub,e,t,sub_zero] using left _ K.starProjection h

lemma positiveInduction (J P : (H →L[ℂ] H) → Prop)
    (add : ∀ X Y, J X → J Y → J (X+Y))
    (smul : ∀ (z : ℂ) X, J X → J (z • X))
    (adj : ∀ X, J X → J (star X))
    (left : ∀ X Y, J X → J (Y*X))
    (pos : ∀ X, J X → X.IsPositive → P X)
    (plus : ∀ X Y, J X → J Y → P X → P Y → P (X+Y))
    (scale : ∀ (z : ℂ) X, J X → P X → P (z • X))
    (h : J A) : P A := by
  have sa (X : H →L[ℂ] H) (hx : J X) (hs : IsSelfAdjoint X) : P X := by
    have a : J X⁺ := extractPart left (D := X⁻)
      (by rwa [CFC.posPart_sub_negPart X hs]) (CFC.negPart_nonneg X).isSelfAdjoint
      (CFC.negPart_mul_posPart X)
    have b : J X⁻ := extractPart left (D := X⁺)
      (by rw [← neg_sub,CFC.posPart_sub_negPart X hs]; simpa using smul (-1) X hx)
      (CFC.posPart_nonneg X).isSelfAdjoint (CFC.posPart_mul_negPart X)
    have t := plus _ _ a (smul (-1) _ b) (pos _ a (pp X)) (scale (-1) _ b (pos _ b (np X)))
    rwa [neg_one_smul,← sub_eq_add_neg,CFC.posPart_sub_negPart X hs] at t
  have sym (X : H →L[ℂ] H) (hx : J X) : J (X + star X) ∧ P (X + star X) := by
    have m := add _ _ hx (adj _ hx)
    exact ⟨m,sa _ m (by show star (X + star X) = _; rw [star_add,star_star,add_comm])⟩
  obtain ⟨m,p⟩ := sym A h
  obtain ⟨n,q⟩ := sym (I • A) (smul I _ h)
  have t := scale (2⁻¹ : ℂ) _ (add _ _ m (smul (-I) _ n))
    (plus _ _ m (smul (-I) _ n) p (scale (-I) _ n q))
  rw [star_smul,Complex.star_def,Complex.conj_I,smul_add (-I),smul_smul,smul_smul,
    neg_mul,Complex.I_mul_I,neg_neg,neg_mul_neg,Complex.I_mul_I,one_smul,neg_one_smul,
    add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at t
  exact t

lemma traceStar (h : IsTraceClass A) : IsTraceClass (star A) := by
  obtain ⟨ι,c,X,Y,x,y,rfl⟩ := (TraceClassFactorization.factorization ℂ H H A).mp h
  apply (TraceClassFactorization.factorization ℂ H H _).mpr
  exact ⟨ι,c,adjoint Y,adjoint X,(HilbertSchmidtBasis.adjoint_finiteness Y).mpr y,
    (HilbertSchmidtBasis.adjoint_finiteness X).mpr x,(adjoint_comp X Y).symm⟩

lemma traceLimit (h : IsTraceClass A) : Tendsto (normalizedSum A) atTop (𝓝 0) := by
  have hc := (compact_iff_native A).mp h.1
  have ht : Tendsto (fun n : ℕ+ => traceNorm A / Real.log (1 + (n.val : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ (1:ℝ)
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop))).const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => div_nonneg (sn hc _) (den n).le) ?_
  intro n
  apply div_le_div_of_nonneg_right _ (den n).le
  obtain ⟨k,_,u,v,hu,hv,e⟩ := (KyFan.tuples H A hc n.val).1
  rw [← e]
  exact (norm_sum_le _ _).trans (finite_family_bound A h v u hv hu)

lemma ofLimit (hc : IsCompactOperator A) {r : ℝ}
    (h : Tendsto (normalizedSum A) atTop (𝓝 r)) : MemLogIdeal A := by
  refine ⟨hc, (h.mono_left ?_).bddAbove_range_of_cofinite⟩
  refine atTop_basis.ge_iff.2 fun n _ => ?_
  have inj : Function.Injective PNat.val := Subtype.val_injective
  have ht := inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at ht
  exact ht.eventually (eventually_ge_atTop n.val)

variable {F : (H →L[ℂ] H) → ℂ}
  (add : ∀ X Y, MemLogIdeal X → MemLogIdeal Y → F (X+Y) = F X + F Y)
  (scale : ∀ (z : ℂ) X, MemLogIdeal X → F (z • X) = z * F X)

include add scale in
lemma cyclic
    (inv : ∀ X, MemLogIdeal X → X.IsPositive → ∀ U : unitary (H →L[ℂ] H),
      F (U.val * X * star U.val) = F X)
    (ha : MemLogIdeal A) (B : H →L[ℂ] H) : F (A*B) = F (B*A) := by
  have hb : B ∈ Submodule.span ℂ (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H)) := by
    rw [CStarAlgebra.span_unitary]; trivial
  induction hb using Submodule.span_induction with
  | zero => rw [mul_zero,zero_mul]
  | add X Y _ _ hx hy =>
    rw [mul_add,add_mul,add _ _ (mulMem ha X).1 (mulMem ha Y).1,
      add _ _ (mulMem ha X).2 (mulMem ha Y).2,hx,hy]
  | smul z X _ hx =>
    rw [mul_smul_comm,smul_mul_assoc,scale _ _ (mulMem ha X).1,scale _ _ (mulMem ha X).2,hx]
  | mem U hu =>
    have allInv (X) (hx : MemLogIdeal X) : F (U*X*star U) = F X := by
      refine positiveInduction MemLogIdeal (fun Y => F (U*Y*star U) = F Y)
        (fun _ _ => memAdd) (fun z _ h => memSmul h z) (fun _ => starMem)
        (fun _ Y h => (mulMem h Y).2) (fun Y h p => inv Y h p ⟨U,hu⟩) ?_ ?_ hx
      · intro Y Z hy hz ey ez
        rw [mul_add,add_mul,add _ _ (sandwichMem hy _ _) (sandwichMem hz _ _),
          add _ _ hy hz,ey,ez]
      · intro z Y hy ey
        rw [mul_smul_comm,smul_mul_assoc,scale _ _ (sandwichMem hy _ _),scale _ _ hy,ey]
    have e := allInv _ (mulMem ha U).1
    have u : U * star U = 1 := (show U ∈ unitary _ from hu).2
    rw [mul_assoc,mul_assoc,u,mul_one] at e
    exact e.symm

include add scale in
lemma vanish (pos : ∀ X, IsTraceClass X → X.IsPositive → MemLogIdeal X ∧ F X = 0)
    (h : IsTraceClass A) : MemLogIdeal A ∧ F A = 0 := by
  refine positiveInduction IsTraceClass (fun X => MemLogIdeal X ∧ F X = 0)
    (fun X Y x y => (traceClass_add X Y x y).1)
    (fun z X x => (traceClass_smul z X x).1) (fun _ => traceStar)
    (fun X Y x => (TraceClass.estimates H ⟨X,x⟩ Y 1).2.2.1) pos ?_ ?_ h
  · rintro X Y _ _ ⟨x,e⟩ ⟨y,f⟩
    exact ⟨memAdd x y, by rw [add X Y x y,e,f,add_zero]⟩
  · rintro z X _ ⟨x,e⟩
    exact ⟨memSmul x z, by rw [scale z X x,e,mul_zero]⟩

theorem dixmier : Spec.dixmier.{u} := by
  refine ⟨LogIdeal.exists_doublingLimit, ?_⟩
  intro H _ _ _
  refine ⟨ofLimit isCompactOperator_zero (traceLimit traceClass_zero),
    fun _ _ => memAdd,fun z _ h => memSmul h z,fun _ B h => mulMem h B,?_⟩
  intro ω w
  obtain ⟨F,a,s,p,b⟩ := DixmierAdd.extension H ω w
  have add' := fun X Y x y => (a X Y x y).2
  have scale' := fun z X x => (s z X x).2
  have eval (X : H →L[ℂ] H) (hc : IsCompactOperator X) (hp : X.IsPositive)
      (r : ℝ) (ht : Tendsto (normalizedSum X) atTop (𝓝 r)) :
      MemLogIdeal X ∧ F X = (r : ℂ) := by
    have hx := ofLimit hc ht
    obtain ⟨d,hd,e⟩ := (p X hx hp).2.2
    refine ⟨hx,e.trans (w.2.1 d _ ?_)⟩
    simp_rw [hd]
    exact (Complex.continuous_ofReal.tendsto _).comp ht
  refine ⟨F,add',scale',p,b,?_,?_,eval⟩
  · intro X Y h
    refine cyclic add' scale' ?_ h Y
    intro T ht pt U
    obtain ⟨d,hd,e⟩ := (p T ht pt).2.2
    obtain ⟨c,hc,f⟩ := (p _ (sandwichMem ht U.val (star U.val)) (pt.conj_adjoint U.val)).2.2
    have eq : c = d := by
      apply Subtype.ext
      funext n
      change c n = d n
      rw [hc,hd]
      exact congrArg (fun x : ℝ => (↑(x / Real.log (1 + (n.val : ℝ))) : ℂ))
        ((KyFan.invariance H T ht.1 n.val).2 U (star U))
    rw [f,e,eq]
  · intro t
    refine vanish add' scale' ?_ (TraceClass.mem t)
    intro X hx hp
    simpa using eval X ((compact_iff_native X).mp hx.1) hp 0 (traceLimit hx)

end IndexGeometry.AN10.Dixmier
