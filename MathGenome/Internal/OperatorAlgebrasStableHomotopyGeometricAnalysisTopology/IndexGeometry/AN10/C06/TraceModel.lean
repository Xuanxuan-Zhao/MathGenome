import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.TraceModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CanonicalTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FiniteTraceProjection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Monotone
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

noncomputable section
namespace IndexGeometry.AN10.C06
open Star.Spec TraceData.Spec Projections.Spec
open scoped ENNReal NNReal ComplexOrder CStarAlgebra
universe u v w
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma cut {M : StarSubalgebra ℂ (Operator H)} (hm : C05.Spec.isVonNeumann H M)
    {y : Operator H} (hy : y ∈ M) (h : 0 ≤ y) (hn : y ≠ 0) :
    ∃ (r : ℝ≥0) (p : Operator H), r ≠ 0 ∧ isProjection H M p ∧ p ≠ 0 ∧
      0 ≤ p ∧ (r.val : ℂ) • p ≤ y := by
  let r := ‖y‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hn)
  let a := y - r • (1 : Operator H)
  have hs := IsSelfAdjoint.of_nonneg h
  have ha : IsSelfAdjoint a := hs.sub (IsSelfAdjoint.smul (IsSelfAdjoint.all r) (IsSelfAdjoint.one _))
  have hn' : a⁺ ≠ 0 := by
    intro e
    have he := sub_nonpos.mp ((CFC.posPart_eq_zero_iff a ha).mp e)
    have hl := (CStarAlgebra.norm_le_iff_le_algebraMap y hr.le h).mpr
      (by rw [Algebra.algebraMap_eq_smul_one]; exact he)
    exact (half_lt_self (norm_pos_iff.mpr hn)).not_ge hl
  let K := LinearMap.ker (a⁻).toLinearMap
  let : CompleteSpace K := (a⁻).isClosed_ker.completeSpace_coe
  let p := K.starProjection
  have hp : IsStarProjection p := isStarProjection_starProjection
  have inv (T : Operator H) (ht : Commute y T) (x : H) (hx : x ∈ K) : T x ∈ K := by
    have hc : Commute a T := ht.sub_left ((Commute.one_left T).smul_left r)
    have hb : Commute a⁻ T := hc.cfcₙ_real _
    change a⁻ x = 0 at hx
    change (a⁻ * T) x = 0
    rw [hb.eq]
    change T (a⁻ x) = 0
    rw [hx, map_zero]
  have comm (T : Operator H) (ht : Commute y T) : p * T = T * p := by
    apply ExpandedFA.OperatorTopology.DoubleCommutantProof.starProjection_commutes_of_invariant
    · exact inv T ht
    · apply inv
      change y * star T = star T * y
      simpa only [star_mul, hs.star_eq] using congrArg star ht.eq.symm
  have pm : p ∈ M := by
    change p ∈ (M : Set (Operator H))
    rw [(C05.isVonNeumann_iff_bicommutant H M).mp hm, Set.mem_centralizer_iff]
    intro T ht
    exact (comm T (Set.mem_centralizer_iff.mp ht y hy)).symm
  have ep : p * a⁺ = a⁺ := by
    apply ContinuousLinearMap.ext
    intro x
    apply K.starProjection_eq_self_iff.mpr
    exact DFunLike.congr_fun (CFC.negPart_mul_posPart a) x
  have pn : p ≠ 0 := fun e => hn' (by rw [← ep, e, zero_mul])
  refine ⟨⟨r,hr.le⟩, p, fun e => hr.ne (congrArg Subtype.val e.symm),
    ⟨pm,hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq⟩, pn, hp.nonneg, ?_⟩
  have eb : a⁻ * p = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    exact K.starProjection_apply_mem x
  have ea : a⁺ * p = a⁺ := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq,
      (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg a)).star_eq] using congrArg star ep
  have e : y * p - r • p = a⁺ := by
    calc
      _ = a * p := by simp only [a, sub_mul, smul_mul_assoc, one_mul]
      _ = a⁺ := by conv_lhs => lhs; rw [← CFC.posPart_sub_negPart a ha]
                   rw [sub_mul, ea, eb, sub_zero]
  change ((r : ℂ) • p) ≤ y
  rw [Complex.coe_smul, ← sub_nonneg]
  have hc : Commute y p := (comm y (Commute.refl y)).symm
  have hh := Commute.mul_nonneg h (sub_nonneg.mpr hp.le_one) ((Commute.one_right y).sub_right hc)
  rw [mul_sub, mul_one] at hh
  exact (show y - r • p = (y - y * p) + a⁺ by rw [← e, sub_add_sub_cancel]).symm ▸
    add_nonneg hh (CFC.posPart_nonneg a)

theorem noTraceIII : Spec.noTraceIII.{u,v} := by
  intro H _ _ _ M hm
  rintro ⟨τ, hn, ht, hf, _, hs⟩
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  change τ x ≠ 0 at hx
  have ex : ∃ y : Cone M, τ y < ⊤ ∧ τ y ≠ 0 := by
    by_contra! bad
    apply hx
    rw [hs x]
    exact le_antisymm (iSup_le fun y => iSup_le fun _ => iSup_le fun h => (bad y h).le)
      bot_le
  obtain ⟨y,hy,hz⟩ := ex
  have yn : y.val.val ≠ 0 := by
    intro e
    apply hz
    have e' : y = (⟨0, le_rfl⟩ : Cone M) := Subtype.ext (Subtype.ext e)
    rw [e']
    exact ht.1
  obtain ⟨r,p,hr,hp,pn,pp,hl⟩ := cut hm.1 y.val.property y.property yn
  let q : Cone M := ⟨⟨p,hp.1⟩,pp⟩
  let z : Cone M := ⟨(r.val : ℂ) • q.val,
    smul_nonneg (Complex.zero_le_real.mpr r.property) pp⟩
  let d : Cone M := ⟨y.val - z.val, sub_nonneg.mpr hl⟩
  have he : τ y = (r : ℝ≥0∞) * τ q + τ d := by
    have e : (⟨z.val + d.val, add_nonneg z.property d.property⟩ : Cone M) = y :=
      Subtype.ext (add_sub_cancel _ _)
    exact (congrArg τ e.symm).trans ((ht.2.1 z d).trans (congrArg (· + τ d) (ht.2.2.1 r q)))
  have hfin : τ q < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    rw [he, e, ENNReal.mul_top (by exact_mod_cast hr), top_add] at hy
    exact lt_irrefl _ hy
  have subp : subprojection H M p 1 :=
    ⟨hp, hm.2.1, fun x _ => ⟨x, rfl⟩⟩
  exact hm.2.2 p subp pn
    (FiniteTraceProjection.finite_of_trace_lt_top H M τ ht hf q hp hfin)

theorem traceModel : Spec.traceModel.{u,v,w} :=
  ⟨FiniteTraceProjection.finite_of_trace_lt_top, noTraceIII, CanonicalTrace.properties,
    CanonicalTrace.formula, CanonicalTrace.compatibility⟩

end IndexGeometry.AN10.C06
