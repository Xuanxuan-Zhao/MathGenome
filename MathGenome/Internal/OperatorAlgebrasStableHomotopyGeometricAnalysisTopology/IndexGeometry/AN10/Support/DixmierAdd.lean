import Mathlib.Analysis.Complex.Order
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DixmierAdd
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.KyFan
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace IndexGeometry.AN10.DixmierAdd
open LogIdeal.Spec ContinuousLinearMap Filter Topology
open ExpandedFA.TraceIdeals.TraceClassDefinitions
open scoped ENNReal InnerProductSpace
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : (H →L[ℂ] H)}

private def compRe (A : (H →L[ℂ] H)) (E : Submodule ℂ H) [FiniteDimensional ℂ E] :=
  (trace (E.starProjection * A * E.starProjection)).re

theorem compMono (p : A.IsPositive) {E F : Submodule ℂ H}
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (h : E ≤ F) :
    compRe A E ≤ compRe A F := by
  classical
  let b := stdOrthonormalBasis ℂ E
  let j : E →ₗᵢ[ℂ] F := ⟨Submodule.inclusion h, fun _ => rfl⟩
  have hv := b.orthonormal.comp_linearIsometry j
  have hi := hv.linearIndependent.injective
  obtain ⟨s,c,hs,hc⟩ := (orthonormal_subtype_range hi).mpr hv |>.exists_orthonormalBasis_extension
  let f : Fin (Module.finrank ℂ E) → s := fun i => ⟨j (b i), hs ⟨i,rfl⟩⟩
  have hf : Function.Injective f := fun _ _ e => hi (congrArg Subtype.val e)
  unfold compRe
  rw [KyFan.projectionTrace A b, KyFan.projectionTrace A c, Complex.re_sum, Complex.re_sum]
  refine le_trans (b := ∑ i ∈ Finset.univ.image f, (inner ℂ (c i : H) (A (c i))).re) ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      p.re_inner_nonneg_right _)
  rw [Finset.sum_image hf.injOn, hc]
  exact le_rfl

theorem sandwich : Spec.sandwich.{u} := by
  intro H _ _ _ A B ha hb p q n
  refine ⟨KyFan.triangle H A B ha hb n, ?_⟩
  obtain ⟨E,hE,e,he⟩ := (KyFan.projections H A ha p n).1
  obtain ⟨F,hF,f,hf⟩ := (KyFan.projections H B hb q n).1
  let G := E ⊔ F
  have hg : Module.finrank ℂ G ≤ 2*n := by
    have := Submodule.finrank_sup_add_finrank_inf_eq E F
    unfold G
    omega
  obtain ⟨r,_,hr⟩ := KyFan.projectionTrace_nonneg (p.add q) G
  refine le_trans ?_ ((KyFan.projections H (A+B) (ha.add hb) (p.add q) (2*n)).2
    (show r ∈ _ from ⟨G,inferInstance,hg,hr⟩))
  have h := add_le_add (compMono p (show E ≤ G from le_sup_left)) (compMono q (show F ≤ G from le_sup_right))
  unfold compRe at h
  rw [he,hf,Complex.ofReal_re,Complex.ofReal_re] at h
  refine h.trans (le_of_eq ?_)
  rw [KyFan.projectionTrace A (stdOrthonormalBasis ℂ G),
      KyFan.projectionTrace B (stdOrthonormalBasis ℂ G), ← Complex.add_re]
  rw [KyFan.projectionTrace _ (stdOrthonormalBasis ℂ G)] at hr
  simp only [add_apply, inner_add_right, Finset.sum_add_distrib] at hr
  rw [hr,Complex.ofReal_re]

private lemma den (n : ℕ+) : 0 < Real.log (1 + (n.val : ℝ)) :=
  Real.log_pos (lt_add_of_pos_right _ (Nat.cast_pos.mpr n.pos))

private lemma sn (ha : IsCompactOperator A) (n : ℕ) : 0 ≤ partialSum A n := by
  obtain ⟨_,_,_,_,_,_,e⟩ := (KyFan.tuples H A ha n).1
  exact (norm_nonneg _).trans_eq e

private lemma nn (ha : MemLogIdeal A) (n : ℕ+) : 0 ≤ normalizedSum A n :=
  div_nonneg (sn ha.1 _) (den n).le

private lemma bd (ha : MemLogIdeal A) (n : ℕ+) : normalizedSum A n ≤ logNorm A :=
  le_ciSup ha.2 n

private lemma nadd (ha : MemLogIdeal A) (hb : MemLogIdeal B) (n : ℕ+) :
    normalizedSum (A+B) n ≤ normalizedSum A n + normalizedSum B n := by
  unfold normalizedSum
  rw [← add_div]
  exact div_le_div_of_nonneg_right (KyFan.triangle H A B ha.1 hb.1 _) (den n).le

theorem memAdd (ha : MemLogIdeal A) (hb : MemLogIdeal B) : MemLogIdeal (A+B) := by
  refine ⟨ha.1.add hb.1, logNorm A + logNorm B, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (nadd ha hb n).trans (add_le_add (bd ha n) (bd hb n))

private lemma nsmul (ha : MemLogIdeal A) (z : ℂ) (n : ℕ+) :
    normalizedSum (z • A) n = ‖z‖ * normalizedSum A n := by
  have hc : IsCompactOperator (z • A) := ha.1.smul z
  change partialSum (z • A) n.val / _ = _ * (partialSum A n.val / _)
  rw [← mul_div_assoc]
  congr 1
  apply le_antisymm
  · obtain ⟨k,hk,u,v,hu,hv,e⟩ := (KyFan.tuples H _ hc n.val).1
    rw [← e]
    simp only [smul_apply,inner_smul_right,← Finset.mul_sum,norm_mul]
    exact mul_le_mul_of_nonneg_left ((KyFan.tuples H A ha.1 n.val).2
      ⟨k,hk,u,v,hu,hv,rfl⟩) (norm_nonneg _)
  · obtain ⟨k,hk,u,v,hu,hv,e⟩ := (KyFan.tuples H A ha.1 n.val).1
    apply (KyFan.tuples H _ hc n.val).2
    refine ⟨k,hk,u,v,hu,hv,?_⟩
    simp only [smul_apply,inner_smul_right,← Finset.mul_sum,norm_mul,e]

theorem memSmul (ha : MemLogIdeal A) (z : ℂ) : MemLogIdeal (z • A) := by
  refine ⟨ha.1.smul z, ‖z‖ * logNorm A, ?_⟩
  rintro _ ⟨n,rfl⟩
  rw [nsmul ha]
  exact mul_le_mul_of_nonneg_left (bd ha n) (norm_nonneg _)

private def seq (ha : MemLogIdeal A) : BoundedSequence :=
  ⟨fun n => (normalizedSum A n : ℂ), memℓp_infty (by
    refine ⟨logNorm A, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (Complex.norm_of_nonneg (nn ha n)).le.trans (bd ha n))⟩

variable {ω : BoundedSequence →ₗ[ℂ] ℂ}

private lemma compareRe (w : IsGeneralizedLimit ω) (a b : BoundedSequence)
    (h : ∀ n, (a n).im = (b n).im ∧ (a n).re ≤ (b n).re) :
    (ω a).re ≤ (ω b).re := by
  have t := w.1 (b-a) (fun n => by
    change (b n - a n).im = 0 ∧ 0 ≤ (b n - a n).re
    exact ⟨sub_eq_zero.mpr (h n).1.symm, sub_nonneg.mpr (h n).2⟩)
  rw [map_sub,Complex.sub_re] at t
  exact sub_nonneg.mp t.2

private lemma pos (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) :
    (ω (seq ha)).im = 0 ∧ 0 ≤ (ω (seq ha)).re :=
  w.1 _ fun n => ⟨rfl,nn ha n⟩

private lemma valBound (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) :
    ‖ω (seq ha)‖ ≤ logNorm A := by
  let c : BoundedSequence := ⟨fun _ => (logNorm A : ℂ), memℓp_infty (by
    exact ⟨‖(logNorm A : ℂ)‖, by rintro _ ⟨n,rfl⟩; exact le_rfl⟩)⟩
  have h := compareRe w (seq ha) c (fun n => ⟨rfl,bd ha n⟩)
  rw [w.2.1 c (logNorm A) tendsto_const_nhds, Complex.ofReal_re] at h
  have e := Complex.re_add_im (ω (seq ha))
  rw [(pos w ha).1,Complex.ofReal_zero,zero_mul,add_zero] at e
  exact (congrArg norm e.symm).le.trans ((Complex.norm_of_nonneg (pos w ha).2).le.trans h)

-- The excess over the doubled sequence is bounded by a constant divided by log(1+n).
private lemma upper (ha : MemLogIdeal A) (hb : MemLogIdeal B)
    (p : A.IsPositive) (q : B.IsPositive) (n : ℕ+) :
    normalizedSum A n + normalizedSum B n ≤ normalizedSum (A+B) (2*n) +
      logNorm (A+B) * Real.log 2 / Real.log (1 + (n.val : ℝ)) := by
  let x := normalizedSum (A+B) (2*n)
  have hlog : Real.log (1 + ((2*n : ℕ+).val : ℝ)) ≤
      Real.log 2 + Real.log (1 + (n.val : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    simp only [PNat.mul_coe, PNat.val_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  change partialSum A n.val / _ + partialSum B n.val / _ ≤ x + _
  rw [← add_div, add_div' _ _ _ (den n).ne']
  apply div_le_div_of_nonneg_right _ (den n).le
  apply ((sandwich H A B ha.1 hb.1 p q n.val).2).trans
  have ex : partialSum (A+B) (2*n.val) = x * Real.log (1 + ((2*n : ℕ+).val : ℝ)) :=
    (div_mul_cancel₀ _ (den (2*n)).ne').symm
  rw [ex]
  have hx : 0 ≤ x := nn (memAdd ha hb) _
  have hy : x ≤ logNorm (A+B) := bd (memAdd ha hb) _
  nlinarith [mul_le_mul_of_nonneg_left hlog hx,
    mul_le_mul_of_nonneg_right hy (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

private lemma valAdd (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) (hb : MemLogIdeal B)
    (p : A.IsPositive) (q : B.IsPositive) :
    ω (seq (memAdd ha hb)) = ω (seq ha) + ω (seq hb) := by
  let C := logNorm (A+B) * Real.log 2
  have ht : Tendsto (fun n : ℕ+ => C / Real.log (1 + (n.val : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ (1:ℝ)
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop))).const_div_atTop C
  have ht' : Tendsto (fun n : ℕ+ => (↑(C / Real.log (1 + (n.val : ℝ))) : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp ht
  let d : BoundedSequence := ⟨fun n => (↑(C / Real.log (1 + (n.val : ℝ))) : ℂ), memℓp_infty (by
    refine ⟨|C| / Real.log 2, ?_⟩
    rintro _ ⟨n,rfl⟩
    change ‖(↑(C / Real.log (1 + (n.val : ℝ))) : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (den n)]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (Real.log_pos (by norm_num))
    apply Real.log_le_log (by norm_num)
    have : (1:ℝ) ≤ n.val := by exact_mod_cast (show 1 ≤ n.val from n.pos)
    linarith)⟩
  have hd : ω d = 0 := w.2.1 d 0 ht'
  have hl := compareRe w (seq (memAdd ha hb)) (seq ha + seq hb) (fun n => by
    change (↑(normalizedSum (A+B) n) : ℂ).im = ((normalizedSum A n : ℂ) + ↑(normalizedSum B n)).im ∧
      normalizedSum (A+B) n ≤ ((normalizedSum A n : ℂ) + ↑(normalizedSum B n)).re
    simpa using nadd ha hb n)
  have hu := compareRe w (seq ha + seq hb) (double (seq (memAdd ha hb)) + d) (fun n => by
    change ((normalizedSum A n : ℂ) + ↑(normalizedSum B n)).im =
      ((normalizedSum (A+B) (2*n) : ℂ) + ↑(C / Real.log (1 + (n.val : ℝ)))).im ∧
      ((normalizedSum A n : ℂ) + ↑(normalizedSum B n)).re ≤
      ((normalizedSum (A+B) (2*n) : ℂ) + ↑(C / Real.log (1 + (n.val : ℝ)))).re
    simp only [Complex.add_im,Complex.ofReal_im,Complex.add_re,Complex.ofReal_re]
    exact ⟨trivial,upper ha hb p q n⟩)
  rw [map_add] at hl
  rw [map_add,map_add,hd,add_zero,w.2.2] at hu
  exact Complex.ext (le_antisymm hl hu) (by rw [Complex.add_im,(pos w ha).1,
    (pos w hb).1,(pos w (memAdd ha hb)).1,add_zero])

open scoped ComplexOrder
private lemma valSmul (ha : MemLogIdeal A)
    {r : ℝ} (hr : 0 ≤ r) :
    ω (seq (memSmul ha (r : ℂ))) = (r : ℂ) * ω (seq ha) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  apply lp.ext
  funext n
  change (normalizedSum ((r : ℂ) • A) n : ℂ) = (r : ℂ) * ↑(normalizedSum A n)
  rw [nsmul ha,Complex.norm_of_nonneg hr,Complex.ofReal_mul]

private lemma dom (ha : MemLogIdeal A) (hc : IsCompactOperator B)
    (h : ∀ n, normalizedSum B n ≤ normalizedSum A n) :
    MemLogIdeal B ∧ logNorm B ≤ logNorm A := by
  have t (n) := (h n).trans (bd ha n)
  exact ⟨⟨hc,logNorm A,by rintro _ ⟨n,rfl⟩; exact t n⟩,ciSup_le t⟩

-- For orthogonal self-adjoint parts, projection onto ker D recovers B from B - D.
private lemma part {D : H →L[ℂ] H} (ha : MemLogIdeal A)
    (hd : IsSelfAdjoint D) (h : D * B = 0) (e : A = B - D) :
    MemLogIdeal B ∧ logNorm B ≤ logNorm A := by
  let K := D.ker
  have : CompleteSpace K := D.isClosed_ker.completeSpace_coe
  have he : K.starProjection * B = B := by
    ext x
    apply Submodule.starProjection_eq_self_iff.mpr
    exact DFunLike.congr_fun h x
  have hz : D * K.starProjection = 0 := by
    ext x
    exact K.starProjection_apply_mem x
  have hz' := congrArg star hz
  rw [star_mul,(isSelfAdjoint_starProjection K).star_eq,hd.star_eq,star_zero] at hz'
  have eq : K.starProjection * A = B := by rw [e,mul_sub,he,hz',sub_zero]
  apply dom ha (eq ▸ (show IsCompactOperator (K.starProjection * A) from ha.1.clm_comp K.starProjection))
  intro n
  apply div_le_div_of_nonneg_right _ (den n).le
  have hh := KyFan.ideal H A K.starProjection 1 ha.1 n.val
  rw [mul_one,eq] at hh
  apply hh.trans
  exact mul_le_of_le_one_left (sn ha.1 _) ((mul_le_of_le_one_left (norm_nonneg _)
    K.starProjection_norm_le).trans ContinuousLinearMap.norm_id_le)

private lemma negDom (ha : MemLogIdeal A) :
    MemLogIdeal (-A) ∧ logNorm (-A) ≤ logNorm A := by
  have h := memSmul ha (-1)
  rw [neg_one_smul] at h
  apply dom ha h.1
  intro n
  simpa using (nsmul ha (-1) n).le

private lemma parts (ha : MemLogIdeal A) (hs : IsSelfAdjoint A) :
    MemLogIdeal A⁺ ∧ logNorm A⁺ ≤ logNorm A ∧ MemLogIdeal A⁻ ∧ logNorm A⁻ ≤ logNorm A := by
  have u := part ha (CFC.negPart_nonneg A).isSelfAdjoint (CFC.negPart_mul_posPart A)
    (CFC.posPart_sub_negPart A hs).symm
  have v := part (negDom ha).1 (CFC.posPart_nonneg A).isSelfAdjoint (CFC.posPart_mul_negPart A)
    (by rw [← neg_sub, CFC.posPart_sub_negPart A hs])
  exact ⟨u.1,u.2,v.1,v.2.trans (negDom ha).2⟩

open Classical in
private def v (ω : BoundedSequence →ₗ[ℂ] ℂ) (A : H →L[ℂ] H) : ℂ :=
  if h : MemLogIdeal A then ω (seq h) else 0

private lemma ve (ha : MemLogIdeal A) : v ω A = ω (seq ha) := dite_eq_left ha

private lemma va (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) (hb : MemLogIdeal B)
    (p : A.IsPositive) (q : B.IsPositive) : v ω (A+B) = v ω A + v ω B := by
  rw [ve (memAdd ha hb),ve ha,ve hb,valAdd w ha hb p q]

private def diff (ω : BoundedSequence →ₗ[ℂ] ℂ) (A : H →L[ℂ] H) :=
  v ω A⁺ - v ω A⁻

private lemma pp (A : H →L[ℂ] H) : (A⁺).IsPositive :=
  nonneg_iff_isPositive.mp (CFC.posPart_nonneg A)
private lemma np (A : H →L[ℂ] H) : (A⁻).IsPositive :=
  nonneg_iff_isPositive.mp (CFC.negPart_nonneg A)

-- Any positive difference gives the same value as the canonical CFC decomposition.
private lemma diffEq (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) (hb : MemLogIdeal B)
    (p : A.IsPositive) (q : B.IsPositive) :
    diff ω (A-B) = v ω A - v ω B := by
  have hc : MemLogIdeal (A-B) := sub_eq_add_neg A B ▸ memAdd ha (negDom hb).1
  have hs := p.isSelfAdjoint.sub q.isSelfAdjoint
  obtain ⟨hp,_,hn,_⟩ := parts hc hs
  have eq := sub_eq_sub_iff_add_eq_add.mp (CFC.posPart_sub_negPart (A-B) hs)
  have h := congrArg (v ω) eq
  rw [va w hp hb (pp _) q,va w ha hn p (np _)] at h
  exact sub_eq_sub_iff_add_eq_add.mpr h

private lemma diffAdd (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) (hb : MemLogIdeal B)
    (p : IsSelfAdjoint A) (q : IsSelfAdjoint B) :
    diff ω (A+B) = diff ω A + diff ω B := by
  obtain ⟨ha₁,_,ha₂,_⟩ := parts ha p
  obtain ⟨hb₁,_,hb₂,_⟩ := parts hb q
  have h := diffEq w (memAdd ha₁ hb₁) (memAdd ha₂ hb₂) ((pp A).add (pp B)) ((np A).add (np B))
  rw [add_sub_add_comm,CFC.posPart_sub_negPart A p,CFC.posPart_sub_negPart B q,
    va w ha₁ hb₁ (pp _) (pp _),va w ha₂ hb₂ (np _) (np _),add_sub_add_comm] at h
  exact h

private lemma diffSmul (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A)
    (p : IsSelfAdjoint A) (r : ℝ) : diff ω ((r : ℂ) • A) = (r : ℂ) * diff ω A := by
  have aux (s : ℝ) (hs : 0 ≤ s) : diff ω ((s : ℂ) • A) = (s : ℂ) * diff ω A := by
    obtain ⟨h,_,k,_⟩ := parts ha p
    have t := diffEq w (memSmul h (s:ℂ)) (memSmul k (s:ℂ))
      ((pp A).smul_of_nonneg (Complex.zero_le_real.mpr hs))
      ((np A).smul_of_nonneg (Complex.zero_le_real.mpr hs))
    rw [← smul_sub,CFC.posPart_sub_negPart A p,ve (memSmul h _),ve (memSmul k _),
      valSmul h hs,valSmul k hs,← mul_sub,← ve h,← ve k] at t
    exact t
  rcases le_total 0 r with hr|hr
  · exact aux r hr
  have t := aux (-r) (neg_nonneg.mpr hr)
  rw [Complex.ofReal_neg,neg_smul,neg_mul] at t
  have neg (T : H →L[ℂ] H) : diff ω (-T) = -diff ω T := by
    simp [diff,CFC.posPart_neg,CFC.negPart_neg]
  rw [neg] at t
  exact neg_injective t

open Complex (I)

private def symmOp (A : H →L[ℂ] H) := A + star A

private lemma symmSA (A : H →L[ℂ] H) : IsSelfAdjoint (symmOp A) := by
  show star (A + star A) = _
  rw [star_add,star_star,add_comm]
  rfl

private lemma symmMem (ha : MemLogIdeal A) :
    MemLogIdeal (symmOp A) ∧ logNorm (symmOp A) ≤ 2 * logNorm A := by
  have he (n : ℕ+) : normalizedSum (star A) n = normalizedSum A n :=
    congrArg (fun x => x / Real.log (1 + (n.val : ℝ))) (KyFan.invariance H A ha.1 n.val).1
  have ht := (dom ha (B := star A) (FourVolumeAnalysis.AN09.singularSeq_adjoint A ha.1).1
    (fun n => (he n).le)).1
  refine ⟨memAdd ha ht, ciSup_le fun n => (nadd ha ht n).trans ?_⟩
  rw [he,two_mul]
  exact add_le_add (bd ha n) (bd ha n)

-- Evaluate twice the real part, postponing the factor of one half until complexification.
private def R (ω : BoundedSequence →ₗ[ℂ] ℂ) (A : H →L[ℂ] H) :=
  diff ω (symmOp A)

private lemma rAdd (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) (hb : MemLogIdeal B) :
    R ω (A+B) = R ω A + R ω B := by
  have h : symmOp (A+B) = symmOp A + symmOp B := by
    unfold symmOp
    rw [star_add,add_add_add_comm]
  unfold R
  rw [h,diffAdd w (symmMem ha).1 (symmMem hb).1 (symmSA A) (symmSA B)]

private lemma rSmul (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) (r : ℝ) :
    R ω ((r:ℂ) • A) = (r:ℂ) * R ω A := by
  have h : symmOp ((r:ℂ) • A) = (r:ℂ) • symmOp A := by
    simp [symmOp,star_smul,smul_add]
  unfold R
  rw [h,diffSmul w (symmMem ha).1 (symmSA A)]

private lemma rBound (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) :
    ‖R ω A‖ ≤ 4 * logNorm A := by
  obtain ⟨hc,hle⟩ := symmMem ha
  obtain ⟨hp,hp',hn,hn'⟩ := parts hc (symmSA A)
  unfold R diff
  rw [ve hp,ve hn]
  apply (norm_sub_le _ _).trans
  have h := add_le_add ((valBound w hp).trans (hp'.trans hle))
    ((valBound w hn).trans (hn'.trans hle))
  exact h.trans_eq (by ring)

private def F (ω : BoundedSequence →ₗ[ℂ] ℂ) (A : H →L[ℂ] H) :=
  (R ω A - I * R ω (I • A)) / 2

private lemma fAdd (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) (hb : MemLogIdeal B) :
    F ω (A+B) = F ω A + F ω B := by
  unfold F
  rw [smul_add,rAdd w ha hb,rAdd w (memSmul ha I) (memSmul hb I)]
  ring

private lemma fI : F ω (I • A) = I * F ω A := by
  have h : R ω (-A) = -R ω A := by
    have ht : symmOp (-A) = -symmOp A := by simp [symmOp,add_comm]
    simp [R,ht,diff,CFC.posPart_neg,CFC.negPart_neg]
  unfold F
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,h]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma fReal (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) (r : ℝ) :
    F ω ((r:ℂ) • A) = (r:ℂ) * F ω A := by
  unfold F
  rw [smul_comm I (r:ℂ),rSmul w ha,rSmul w (memSmul ha I)]
  ring

private lemma fSmul (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) (z : ℂ) :
    F ω (z • A) = z * F ω A := by
  calc
    _ = F ω (((z.re : ℂ) + z.im * I) • A) := by rw [Complex.re_add_im]
    _ = _ := by
      rw [add_smul,mul_smul,fAdd w (memSmul ha _) (memSmul (memSmul ha I) _),
        fReal w ha,fReal w (memSmul ha I),fI,← mul_assoc,← add_mul,Complex.re_add_im]

private lemma fPos (w : IsGeneralizedLimit ω) (ha : MemLogIdeal A) (p : A.IsPositive) :
    F ω A = ω (seq ha) := by
  have h : symmOp A = A+A := by rw [symmOp,p.isSelfAdjoint.star_eq]
  have hi : symmOp (I • A) = 0 := by
    simp [symmOp,star_smul,p.isSelfAdjoint.star_eq]
  have vz : v ω (0 : H →L[ℂ] H) = 0 := by
    have hz := memSmul ha 0
    rw [zero_smul] at hz
    have t := va w hz hz (nonneg_iff_isPositive.mp le_rfl) (nonneg_iff_isPositive.mp le_rfl)
    rw [zero_add] at t
    exact (add_left_cancel (show v ω (0 : H →L[ℂ] H) + v ω 0 = v ω 0 + 0 by
      rw [← t,add_zero]))
  have t := diffEq w (memAdd ha ha) (B := 0) (by simpa using memSmul ha 0)
    (p.add p) (nonneg_iff_isPositive.mp le_rfl)
  rw [sub_zero,vz,sub_zero,va w ha ha p p,ve ha] at t
  have h0 : diff ω (0 : H →L[ℂ] H) = 0 := by simp [diff]
  unfold F R
  rw [hi,h,h0,t]
  ring

theorem extension : Spec.extension.{u} := by
  intro H _ _ _ ω w
  refine ⟨F ω, fun A B ha hb => ⟨memAdd ha hb, fAdd w ha hb⟩,
    fun z A ha => ⟨memSmul ha z, fSmul w ha z⟩, ?_, ?_⟩
  · intro A ha p
    rw [fPos w ha p]
    exact ⟨(pos w ha).1,(pos w ha).2,seq ha,fun _ => rfl,rfl⟩
  · intro A ha
    have hi : logNorm (I • A) ≤ logNorm A := by
      apply ciSup_le
      intro n
      rw [nsmul ha,Complex.norm_I,one_mul]
      exact bd ha n
    unfold F
    rw [norm_div,Complex.norm_ofNat]
    have h := norm_sub_le (R ω A) (I * R ω (I • A))
    rw [norm_mul,Complex.norm_I,one_mul] at h
    linarith [rBound w ha,rBound w (memSmul ha I)]

end IndexGeometry.AN10.DixmierAdd
