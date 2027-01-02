import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.NormalSupport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Support
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C05
open Star.Spec TraceClass ExpandedFA.TraceIdeals.TraceClassDefinitions Filter
open scoped ComplexOrder InnerProductSpace
open private normClosed sumLUB from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Normality
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {φ : M →L[ℂ] ℂ}
set_option maxHeartbeats 1000000

private lemma countableFamily (hM : isVonNeumann H M)
    (hp : ∀ x : M, 0 ≤ φ (star x * x)) (hn : isNormalFunctional H M φ.toLinearMap)
    (hf : ∀ x : M, φ (star x * x) = 0 → x = 0) :
    Spec.countablyDecomposable.{u,v} M := by
  intro ι P hP hz ho
  obtain ⟨a,-,hl⟩ := sumLUB hM P hP ho
  have ht := ((normality.{u,v} H M hM φ hp).2.2.mp hn).2 ι P hP ho a hl
  apply Set.countable_univ_iff.mp
  apply ht.summable.countable_support.mono
  intro i _
  change φ (P i) ≠ 0
  intro h
  exact hz i (hf _ (by rw [(hP i).isSelfAdjoint.star_eq, (hP i).isIdempotentElem.eq,h]))

private lemma normalSpace (hM : isVonNeumann H M) :
    ∃ E : Submodule ℂ (M →L[ℂ] ℂ), IsClosed (E : Set (M →L[ℂ] ℂ)) ∧
      ∀ f : M →L[ℂ] ℂ, f ∈ E ↔ isNormalFunctional H M f.toLinearMap := by
  obtain ⟨N,-,-,-,-,⟨D,J,hD,hJ,hcl,-⟩,hr⟩ := concretePredual H M hM
  refine ⟨LinearMap.range J.toLinearMap,hcl,fun f => ?_⟩
  exact Iff.trans (b := ∃ s : S₁ H, ∀ x : M, f.toLinearMap x = trace (x.val * op s)) (by
    constructor
    · rintro ⟨q,rfl⟩
      obtain ⟨s,rfl⟩ := N.mkQ_surjective q
      exact ⟨s,fun x => (hJ _ x).trans (hD x s)⟩
    · rintro ⟨s,hs⟩
      exact ⟨N.mkQ s,ContinuousLinearMap.ext fun x =>
        (hJ _ x).trans ((hD x s).trans (hs x).symm)⟩) (hr _).symm

private lemma normalize (hM : isVonNeumann H M)
    (hp : ∀ x : M, 0 ≤ φ (star x * x)) (hn : isNormalFunctional H M φ.toLinearMap)
    (hz : φ ≠ 0) :
    ∃ ψ : M →L[ℂ] ℂ, (∀ x : M, 0 ≤ ψ (star x * x)) ∧ ‖ψ‖ = 1 ∧
      isNormalFunctional H M ψ.toLinearMap ∧ ∀ x : M, ψ x = 0 ↔ φ x = 0 := by
  obtain ⟨E,-,he⟩ := normalSpace hM
  have h : 0 < ‖φ‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  refine ⟨‖φ‖⁻¹ • φ, fun x => smul_nonneg h.le (hp x), ?_, ?_, fun x => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg h.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  · rw [← he]
    exact E.smul_of_tower_mem ‖φ‖⁻¹ ((he φ).mpr hn)
  · change ‖φ‖⁻¹ • φ x = 0 ↔ φ x = 0
    rw [smul_eq_zero, or_iff_right h.ne']

private def GoodSupport (M : StarSubalgebra ℂ (Operator H)) (p : M) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧ ∃ f : M →L[ℂ] ℂ,
    (∀ x : M, 0 ≤ f (star x * x)) ∧ ‖f‖ = 1 ∧ isNormalFunctional H M f.toLinearMap ∧
    f (1-p) = 0 ∧ ∀ q : M, IsStarProjection q → f (1-q) = 0 → p.val ≤ q.val

private lemma findSupport (hM : isVonNeumann H M) (p : M) (hp : IsStarProjection p)
    (hz : p ≠ 0) : ∃ q, GoodSupport M q ∧ q.val ≤ p.val := by
  obtain ⟨x,hx⟩ : ∃ x, p.val x ≠ 0 := by
    by_contra! h
    exact hz (Subtype.ext (ContinuousLinearMap.ext h))
  let y := p.val x
  obtain ⟨N,-,-,-,-,⟨D,J,hD,hJ,-,-⟩,hr⟩ := concretePredual H M hM
  let f := J (N.mkQ (theta y y))
  have hv (a : M) : f a = ⟪y, a.val y⟫_ℂ :=
    (hJ _ a).trans ((hD a _).trans (rankFormula H y y a.val).2)
  have hn : isNormalFunctional H M f.toLinearMap :=
    (hr _).mpr ⟨theta y y,fun a => (hJ _ a).trans (hD a _)⟩
  have hpos (a : M) : 0 ≤ f (star a * a) := by
    rw [hv]
    change 0 ≤ ⟪y, a.val.adjoint (a.val y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact Complex.nonneg_iff.mpr ⟨inner_self_nonneg (𝕜 := ℂ) (x := a.val y), (inner_self_im (𝕜 := ℂ) (a.val y)).symm⟩
  have h1 : f 1 ≠ 0 := by
    rw [hv]
    change ⟪y,y⟫_ℂ ≠ 0
    exact mt inner_self_eq_zero.mp hx
  obtain ⟨g,hg,hg1,hgn,hgz⟩ := normalize hM hpos hn (fun e => h1 (by rw [e];rfl))
  obtain ⟨q,hq,h0,hmin,-⟩ := Support.support H M hM g hg hgn
  refine ⟨q,⟨hq,?_,g,hg,hg1,hgn,h0,hmin⟩,hmin p hp ((hgz _).mpr ?_)⟩
  · intro e
    rw [e,sub_zero] at h0
    exact h1 ((hgz _).mp h0)
  · rw [hv]
    have he : (1-p : M).val y = 0 := by
      change ((1-p)*p : M).val x = 0
      rw [hp.one_sub_mul_self]
      rfl
    rw [he,inner_zero_right]

private lemma maximalFamily (hM : isVonNeumann H M) :
    ∃ s : Set M, (∀ p ∈ s, GoodSupport M p) ∧ s.Pairwise (fun x y => x * y = 0) ∧
      ∀ a : M, IsStarProjection a → (∀ p ∈ s, p.val ≤ a.val) → a = 1 := by
  let S : Set (Set M) := {s | (∀ p ∈ s, GoodSupport M p) ∧ s.Pairwise (fun x y => x * y = 0)}
  obtain ⟨s,hs,hmax⟩ : ∃ s, Maximal (· ∈ S) s := by
    apply zorn_subset
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, (Set.pairwise_sUnion hchain.directedOn).mpr
      (fun t ht => (hc ht).2)⟩, fun t ht => Set.subset_sUnion_of_mem ht⟩
    intro q hq
    obtain ⟨t,ht,hqt⟩ := Set.mem_sUnion.mp hq
    exact (hc ht).1 q hqt
  refine ⟨s,hs.1,hs.2,?_⟩
  intro a ha hub
  by_contra hne
  obtain ⟨q,hq,hqa⟩ := findSupport hM (1-a) ha.one_sub (sub_ne_zero.mpr (Ne.symm hne))
  let hc := normClosed hM
  let : CStarAlgebra M := {}
  have orth (b : M) (hb : b ∈ s) : q * b = 0 ∧ b * q = 0 := by
    have pb := (hs.1 b hb).1
    have eq₁ := (hq.1.le_iff_mul_eq_left ha.one_sub).mp hqa
    have eq₂ := (hq.1.le_iff_mul_eq_right ha.one_sub).mp hqa
    constructor
    · rw [← eq₁, mul_assoc, sub_mul, one_mul, (pb.le_iff_mul_eq_right ha).mp (hub b hb),
        sub_self, mul_zero]
    · rw [← eq₂, ← mul_assoc, mul_sub, mul_one, (pb.le_iff_mul_eq_left ha).mp (hub b hb),
        sub_self, zero_mul]
  have hi : insert q s ∈ S := by
    refine ⟨?_, Set.pairwise_insert.mpr ⟨hs.2, fun b hb _ => orth b hb⟩⟩
    rintro b (rfl | hb)
    · exact hq
    · exact hs.1 b hb
  have hqs := hmax hi (Set.subset_insert _ _) (Set.mem_insert q s)
  exact hq.2.1 (hq.1.isIdempotentElem.eq.symm.trans (orth q hqs).1)

/-- Strictly positive weights preserve the common null space. Normalize afterwards. -/
private lemma mix (hM : isVonNeumann H M) {ι : Type u} [Countable ι]
    (f : ι → M →L[ℂ] ℂ) (hp : ∀ i x, 0 ≤ f i (star x * x))
    (hb : ∀ i, ‖f i‖ = 1) (hn : ∀ i, isNormalFunctional H M (f i).toLinearMap) :
    ∃ g : M →L[ℂ] ℂ, (∀ x : M, 0 ≤ g (star x * x)) ∧ isNormalFunctional H M g.toLinearMap ∧
      ∀ x : M, g (star x * x) = 0 → ∀ i, f i (star x * x) = 0 := by
  cases nonempty_encodable ι
  obtain ⟨w,hw,c,hs,-⟩ := posSumOfEncodable (show (0 : ℝ) < 1 from zero_lt_one) ι
  let F := fun i => w i • f i
  have ht : Summable F := by
    apply Summable.of_norm
    simpa only [F, norm_smul, hb, mul_one] using hs.summable.norm
  have hpos (x : M) (i : ι) : 0 ≤ F i (star x * x) := smul_nonneg (hw i).le (hp i x)
  refine ⟨∑' i, F i, fun x => (hasSum_apply ht.hasSum _).nonneg (hpos x), ?_, ?_⟩
  · obtain ⟨E,hcl,he⟩ := normalSpace hM
    rw [← he]
    apply hcl.mem_of_tendsto ht.hasSum
    apply Eventually.of_forall
    intro t
    apply E.sum_mem
    intro i _
    unfold F
    exact E.smul_of_tower_mem (w i) ((he _).mpr (hn i))
  · intro x hx i
    have hl := le_hasSum (hasSum_apply ht.hasSum (star x * x)) i (fun j _ => hpos x j)
    rw [hx] at hl
    have hz : w i • f i (star x * x) = 0 := le_antisymm hl (hpos x i)
    exact (smul_eq_zero.mp hz).resolve_left (hw i).ne'

theorem normalSupport : Spec.normalSupport.{u,v} := by
  refine ⟨Support.support, ?_⟩
  intro H _ _ _ M hM hnt
  constructor
  · rintro ⟨φ,hp,-,hn,hf⟩
    exact ⟨countableFamily hM hp hn hf, countableFamily hM hp hn hf⟩
  rintro ⟨hc,-⟩
  obtain ⟨s,hs,ho,hmax⟩ := maximalFamily hM
  have : Countable s := hc s Subtype.val (fun i => (hs i i.property).1)
    (fun i => (hs i i.property).2.1)
    (fun i j h => ho i.property j.property (fun e => h (Subtype.ext e)))
  choose f hp hb hn _hzero hmin using fun i : s => (hs i i.property).2.2
  obtain ⟨g,hg,hgn,hnull⟩ := mix hM f hp hb hn
  obtain ⟨a,ha,hz,-,-,hfaith⟩ := Support.support H M hM g hg hgn
  -- Each summand vanishes on the complement of the support of the sum.
  have he : a = 1 := by
    apply hmax a ha
    intro p h
    let i : s := ⟨p,h⟩
    apply hmin i a ha
    have hid : star (1-a) * (1-a) = 1-a := by
      rw [ha.one_sub.isSelfAdjoint.star_eq,ha.one_sub.isIdempotentElem.eq]
    simpa only [hid] using hnull (1-a) (by rw [hid,hz]) i
  subst a
  have hf (x : M) (h : g (star x * x) = 0) : x = 0 :=
    star_mul_self_eq_zero.mp (hfaith _ (star_mul_self_nonneg x.val) (by simp) h)
  have hne : g ≠ 0 := fun e => one_ne_zero (hf 1 (by rw [e];rfl))
  obtain ⟨ψ,hψ,h1,hN,h0⟩ := normalize hM hg hgn hne
  exact ⟨ψ,hψ,h1,hN,fun x h => hf x ((h0 _).mp h)⟩

end IndexGeometry.AN10.C05
