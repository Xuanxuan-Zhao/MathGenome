import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.Comparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CentralSupport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.OrthogonalSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.Polar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.ProjectionDefinition
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Zorn

noncomputable section
namespace IndexGeometry.AN10.C06
open IndexGeometry.AN10.Star Projections
open private under under' mkUnder from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.ProjectionDefinition
universe u

theorem supportLeast : Spec.supportLeast.{u} := centralSupport_least
theorem supportCut : Spec.supportCut.{u} := centralSupport_cut

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {p q r s v z : Operator H}

set_option backward.isDefEq.respectTransparency false

private lemma projStar (hp : isProjection H M p) : IsStarProjection p :=
  ⟨hp.2.2, hp.2.1⟩

private lemma diffUnder (h : subprojection H M r p) : subprojection H M (p - r) p := by
  apply mkUnder h.2.1
  · refine ⟨M.sub_mem h.2.1.1 h.1.1, by rw [star_sub,h.2.1.2.1,h.1.2.1], ?_⟩
    rw [sub_mul,mul_sub,mul_sub,h.2.1.2.2,under h,under' h,h.1.2.2,sub_self,sub_zero]
  · rw [mul_sub,h.2.1.2.2,under h]

private lemma residualOrth (h : subprojection H M r p)
    (a : subprojection H M s r) (b : subprojection H M q (p - r)) :
    s * q = 0 ∧ q * s = 0 := by
  have e : r * q = 0 := by
    rw [← under b, ← mul_assoc,mul_sub,under' h,h.1.2.2,sub_self,zero_mul]
  have f : s * q = 0 := by rw [← under' a,mul_assoc,e,mul_zero]
  exact ⟨f, by simpa only [star_mul,a.1.2.1,b.1.2.1,star_zero] using congrArg star f⟩

private def admissible (M : StarSubalgebra ℂ (Operator H)) (p q : Operator H)
    (S : Set (Operator H)) : Prop :=
  (∀ v ∈ S, v ∈ M ∧ subprojection H M (star v * v) p ∧ subprojection H M (v * star v) q) ∧
  S.Pairwise fun v w => (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0

private lemma maximalFamily (M : StarSubalgebra ℂ (Operator H)) (p q : Operator H) :
    ∃ S, Maximal (admissible M p q) S := by
  apply zorn_subset {S | admissible M p q S}
  intro c hc chain
  refine ⟨⋃₀ c, ⟨?_,?_⟩, fun _ => Set.subset_sUnion_of_mem⟩
  · rintro v ⟨s,hs,hv⟩
    exact (hc hs).1 v hv
  · rintro v ⟨s,hs,hv⟩ w ⟨t,ht,hw⟩ ne
    obtain rfl | h := eq_or_ne s t
    · exact (hc hs).2 hv hw ne
    rcases chain hs ht h with a | a
    · exact (hc ht).2 (a hv) hw ne
    · exact (hc hs).2 hv (a hw) ne

private lemma polarUnder (hm : C05.Spec.isVonNeumann H M)
    (hp : isProjection H M p) (hq : isProjection H M q)
    {x : Operator H} (hx : x ∈ M) (he : x = q * x * p) (hn : x ≠ 0) :
    ∃ v ∈ M, subprojection H M (star v * v) p ∧ subprojection H M (v * star v) q ∧ v ≠ 0 := by
  obtain ⟨_,_,_,v,hv,eq,_,hi,_,hf,_,bound⟩ := polarDecomposition H M hm x hx
  obtain ⟨a,b⟩ := bound p q (projStar hp) (projStar hq) he
  refine ⟨v,hv,mkUnder hp ⟨M.mul_mem (M.star_mem' hv) hv,hi.1.isSelfAdjoint.star_eq,
    hi.1.isIdempotentElem.eq⟩ ((hi.1.le_iff_mul_eq_right (projStar hp)).mp a),
    mkUnder hq ⟨M.mul_mem hv (M.star_mem' hv),hf.1.isSelfAdjoint.star_eq,
    hf.1.isIdempotentElem.eq⟩ ((hf.1.le_iff_mul_eq_right (projStar hq)).mp b),?_⟩
  intro h
  exact hn (by rw [eq,h,zero_mul])

private lemma maximalSum (hm : C05.Spec.isVonNeumann H M)
    (hp : isProjection H M p) (hq : isProjection H M q) :
    ∃ v ∈ M, subprojection H M (star v * v) p ∧ subprojection H M (v * star v) q ∧
      ∀ a ∈ M, (q - v * star v) * (a * (p - star v * v)) = 0 := by
  obtain ⟨S,hS,hmax⟩ := maximalFamily M p q
  have mem := fun i : S => hS.1 i.val i.property
  obtain ⟨v,hv,_,hi,hf⟩ := OrthogonalSum.partialIsometrySum H M hm S
    (fun i => i.val) (fun i => (mem i).1)
    (fun i => projStar (mem i).2.1.1) (fun i => projStar (mem i).2.2.1)
    (fun i j h => (hS.2 i.property j.property (Subtype.val_injective.ne h)).1)
    (fun i j h => (hS.2 i.property j.property (Subtype.val_injective.ne h)).2)
  have ip := hi.2.2.2 p hp (fun i => (mem i).2.1)
  have fq := hf.2.2.2 q hq (fun i => (mem i).2.2)
  refine ⟨v,hv,ip,fq,?_⟩
  intro a ha
  have A := diffUnder ip
  have B := diffUnder fq
  by_contra ne
  obtain ⟨w,hw,wi,wf,wn⟩ := polarUnder hm A.1 B.1
    (M.mul_mem B.1.1 (M.mul_mem ha A.1.1)) (by
      rw [← mul_assoc _ _ (a * _), B.1.2.2,mul_assoc,mul_assoc,A.1.2.2]) ne
  have orth (i : S) := residualOrth ip (hi.2.2.1 i) wi
  have orth' (i : S) := residualOrth fq (hf.2.2.1 i) wf
  have ins : admissible M p q (insert w S) := by
    refine ⟨?_,hS.2.insert ?_⟩
    · rintro t (rfl | ht)
      · exact ⟨hw,⟨wi.1,hp,wi.2.2.trans A.2.2⟩,⟨wf.1,hq,wf.2.2.trans B.2.2⟩⟩
      · exact hS.1 t ht
    · intro t ht _
      exact ⟨⟨(orth ⟨t,ht⟩).2,(orth' ⟨t,ht⟩).2⟩, (orth ⟨t,ht⟩).1,(orth' ⟨t,ht⟩).1⟩
  have ws : w ∈ S := hmax ins (Set.subset_insert w S) (Set.mem_insert w S)
  exact wn (star_mul_self_eq_zero.mp (wi.1.2.2.symm.trans (orth ⟨w,ws⟩).1))

private lemma cutMul (hz : isProjection H M z) (hc : z ∈ commutant H M)
    {a : Operator H} (ha : a ∈ M) (b : Operator H) :
    z * a * (z * b) = z * (a * b) := by
  rw [mul_assoc, ← mul_assoc a, ← hc a ha, mul_assoc z a, ← mul_assoc, hz.2.2]

private lemma cutProj (hz : isProjection H M z) (hc : z ∈ commutant H M)
    (hp : isProjection H M p) : isProjection H M (z * p) :=
  ⟨M.mul_mem hz.1 hp.1, by rw [star_mul,hz.2.1,hp.2.1,hc p hp.1],
    by rw [cutMul hz hc hp.1,hp.2.2]⟩

private lemma cutComparison (hz : isProjection H M z) (hc : z ∈ commutant H M)
    (hv : v ∈ M) (hi : subprojection H M (star v * v) p)
    (hf : subprojection H M (v * star v) q) (he : z * (p - star v * v) = 0) :
    subequivalent H M (z * p) (z * q) := by
  have dst := cutProj hz hc hf.1
  have e : star (z * v) = z * star v := by rw [star_mul,hz.2.1,hc _ (M.star_mem' hv)]
  refine ⟨_,mkUnder (cutProj hz hc hf.2.1) dst ?_,cutProj hz hc hi.2.1,dst,
    z * v,M.mul_mem hz.1 hv,?_,?_⟩
  · rw [cutMul hz hc hf.2.1.1,under hf]
  · rw [e,cutMul hz hc (M.star_mem' hv)]
    rw [mul_sub] at he
    exact (sub_eq_zero.mp he).symm
  · rw [e,cutMul hz hc hv]

theorem comparison : Spec.comparison.{u} := by
  intro H _ _ _ M hm p q hp hq
  obtain ⟨v,hv,hi,hf,hzero⟩ := maximalSum hm hp hq
  let c := centralSupport H M (p - star v * v)
  obtain ⟨hpc,hc,_⟩ := centralSupport_least H M hm _ (diffUnder hi).1
  have cp : isProjection H M c := hpc.2.1
  have hq0 : (q - v * star v) * c = 0 * c := by
    apply eq_on_centralSupport
    intro a ha
    rw [hzero a ha,zero_mul]
  rw [zero_mul] at hq0
  have one : isProjection H M 1 := ⟨M.one_mem,star_one _,one_mul _⟩
  have hz := (diffUnder (mkUnder one cp (one_mul _))).1
  have comm : 1 - c ∈ commutant H M := by
    intro a ha
    rw [sub_mul,mul_sub,one_mul,mul_one,hc a ha]
  refine ⟨1 - c,hz,comm,cutComparison hz comm hv hi hf ?_,?_⟩
  · rw [sub_mul,one_mul,show c * (p - star v * v) = _ from under hpc,sub_self]
  · rw [sub_sub_cancel]
    apply cutComparison cp hc (M.star_mem' hv)
    · rwa [star_star]
    · rwa [star_star]
    · rw [star_star,hc _ (diffUnder hf).1.1]
      exact hq0

theorem factorComparison : Spec.factorComparison.{u} := by
  intro H _ _ _ M hm p q hp hq
  obtain ⟨z,hz,hc,h₁,h₂⟩ := comparison H M hm.1 p q hp hq
  have mem : z ∈ (M : Set (Operator H)) ∩ commutant H M := ⟨hz.1,hc⟩
  rw [hm.2.2] at mem
  obtain ⟨a,rfl⟩ := mem
  have e := hz.2.2
  rw [smul_mul_assoc,one_mul,smul_smul] at e
  have ha : a * a = a := smul_left_injective ℂ hm.2.1 e
  rcases (mul_eq_zero.mp (show a * (a - 1) = 0 by rw [mul_sub,ha,mul_one,sub_self])) with h | h
  · right
    simpa only [h,zero_smul,sub_zero,one_mul] using h₂
  · left
    simpa only [sub_eq_zero.mp h,one_smul,one_mul] using h₁

end IndexGeometry.AN10.C06
