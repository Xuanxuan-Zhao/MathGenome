import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.Dimension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TraceInterval
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.TypeSplitting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.Comparison
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C06
open Star.Spec Projections.Spec ExpandedFA.SpectralMeasure
open scoped ComplexOrder
open private normClosed increasing from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Normality
open private below proj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TraceInterval
open private abelianMinimal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.TypeSplitting
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {τ σ : M →L[ℂ] ℂ} {p q : M}

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private lemma atOne (hm : isFactor H M) (ht : Spec.tracial τ) : τ 1 = 1 := by
  let hc := normClosed hm.1
  let : CStarAlgebra M := {}
  rw [← C03.PositiveExtension.normOneValue M τ ht.1, ht.2.1, Complex.ofReal_one]

private lemma traceEq (ht : Spec.tracial τ) (e : equivalent H M p.val q.val) :
    τ p = τ q := by
  obtain ⟨_,_,v,hv,a,b⟩ := e
  let w : M := ⟨v,hv⟩
  rw [← (show star w * w = p from Subtype.ext a),
      ← (show w * star w = q from Subtype.ext b), ht.2.2]

private lemma onto (hm : isFactor H M) (ht : Spec.tracial τ)
    (hf : ∀ x : M, τ (star x * x) = 0 → x = 0)
    (s : subequivalent H M p.val q.val) (h : τ q ≤ τ p) :
    equivalent H M p.val q.val ∧ τ p = τ q := by
  obtain ⟨r,hr,e⟩ := s
  let z : M := ⟨r,hr.1.1⟩
  have a : τ p = τ z := traceEq ht e
  have b : τ z = τ q := le_antisymm (increasing hm.1 ht.1 (below hr)) (a ▸ h)
  have d : IsStarProjection (q-z).val := ((proj hr.1).le_iff_sub (proj hr.2.1)).mp (below hr)
  have c : star (q-z) * (q-z) = q-z := Subtype.ext
    ((congrArg (· * (q-z).val) d.isSelfAdjoint.star_eq).trans d.isIdempotentElem)
  have k := sub_eq_zero.mp (hf (q-z) (by rw [c,map_sub,b,sub_self]))
  exact ⟨by rw [k]; exact e, a.trans b⟩

private lemma tests (hm : isFactor H M) (ht : Spec.tracial τ)
    (hf : ∀ x : M, τ (star x * x) = 0 → x = 0)
    (hp : isProjection H M p.val) (hq : isProjection H M q.val) :
    (subequivalent H M p.val q.val ↔ τ p ≤ τ q) ∧
    (equivalent H M p.val q.val ↔ τ p = τ q) := by
  have cmp := factorComparison H M hm _ _ hp hq
  have rev (s : subequivalent H M q.val p.val) (h : τ p ≤ τ q) :=
    (projectionLaws H M).2.1 _ _ (onto hm ht hf s h).1
  refine ⟨⟨?_,?_⟩,traceEq ht,?_⟩
  · rintro ⟨r,hr,e⟩
    let z : M := ⟨r,hr.1.1⟩
    exact (traceEq (q := z) ht e).le.trans (increasing hm.1 ht.1 (below hr))
  · intro h
    exact cmp.elim id fun s => ⟨_,⟨hq,hq,Set.Subset.rfl⟩,rev s h⟩
  · intro h
    exact cmp.elim (fun s => (onto hm ht hf s h.ge).1) (fun s => rev s h.le)

private lemma spectralZero (hm : isFactor H M) (D : M →L[ℂ] ℂ)
    (h : ∀ p : M, isProjection H M p.val → D p = 0)
    (x : M) (hs : IsSelfAdjoint x.val) : D x = 0 := by
  classical
  let L := (LinearMap.ker D.toLinearMap).map M.toSubalgebra.val.toLinearMap
  have hc : IsClosed (L : Set (Operator H)) :=
    (normClosed hm.1).isClosedEmbedding_subtypeVal.isClosedMap _ D.isClosed_ker
  obtain ⟨⟨E,hE⟩,hmE⟩ := C05.orderLimitsAndSpectralProjections.{u,0}.2.1 H M hm.1 x.val x.property hs
  have cut (B) (hB : MeasurableSet B) : E B ∈ L := by
    have hb := hmE E hE B hB
    exact ⟨⟨_,hb⟩, h ⟨_,hb⟩ ⟨hb,(E.selfAdjoint B hB).star_eq,E.idempotent B hB⟩,rfl⟩
  let f := (ContinuousMap.id ℂ).restrict (spectrum ℂ x.val)
  have hf := NormalPVM.continuous_bounded f
  obtain ⟨a,ha⟩ := exists_uniform_simple_approx f hf
  have ht := E.spectralIntegral_tendsto f hf a ha
  have he : E.spectralIntegral f = x.val := NormalPVM.continuousIntegral_coordinate E hE
  rw [he] at ht
  have hx : x.val ∈ L := by
    apply hc.mem_of_tendsto ht
    apply Filter.Eventually.of_forall
    intro n
    change (∑ c ∈ (a n).range, c • E (a n ⁻¹' {c})) ∈ L
    exact L.sum_mem fun c _ => L.smul_mem c (cut _ ((a n).measurableSet_fiber c))
  obtain ⟨y,hy,ey⟩ := hx
  exact (congrArg D (show x = y from Subtype.ext ey.symm)).trans hy

private lemma allZero (hm : isFactor H M) (D : M →L[ℂ] ℂ)
    (h : ∀ p : M, isProjection H M p.val → D p = 0) : D = 0 := by
  ext x
  have a := spectralZero hm D h (x + star x)
    (by change star (x.val + star x.val) = _; rw [star_add,star_star,add_comm]; rfl)
  have b := spectralZero hm D h (Complex.I • (x - star x))
    (by change star (Complex.I • (x.val - star x.val)) = _
        rw [star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
        rfl)
  rw [map_add] at a
  rw [map_smul,smul_eq_mul,map_sub] at b
  have e := sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left Complex.I_ne_zero)
  rw [← e,← two_mul] at a
  exact (mul_eq_zero.mp a).resolve_left two_ne_zero

private lemma asProj (p : M) (hp : IsStarProjection p.val) : isProjection H M p.val :=
  ⟨p.property,hp.isSelfAdjoint,hp.isIdempotentElem⟩

private lemma positiveReal (hm : isFactor H M) (ht : Spec.tracial τ)
    (hp : isProjection H M p.val) : 0 ≤ (τ p).re ∧ ((τ p).re : ℂ) = τ p := by
  have a : τ 0 ≤ τ p := increasing hm.1 ht.1 (proj hp).nonneg
  rw [map_zero,Complex.le_def] at a
  exact ⟨a.1,Complex.ext rfl a.2⟩

private lemma boundedDouble (D : M →L[ℂ] ℂ)
    (dbl : ∀ p : M, isProjection H M p.val →
      ∃ q : M, isProjection H M q.val ∧ ‖D q‖ = 2 * ‖D p‖)
    (p : M) (hp : isProjection H M p.val) : D p = 0 := by
  have aux (n : ℕ) : ∃ q : M, isProjection H M q.val ∧ ‖D q‖ = 2 ^ n * ‖D p‖ := by
    induction n with
    | zero => exact ⟨p,hp,by simp⟩
    | succ n ih =>
      obtain ⟨q,hq,e⟩ := ih
      obtain ⟨r,hr,a⟩ := dbl q hq
      exact ⟨r,hr,by rw [a,e,pow_succ']; ring⟩
  by_contra hn
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (‖D‖ / ‖D p‖) (by norm_num : (1:ℝ) < 2)
  obtain ⟨q,hq,e⟩ := aux n
  have b : ‖q.val‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (proj hq).nonneg).mpr (proj hq).le_one
  apply (not_lt_of_ge ((D.le_opNorm q).trans (mul_le_of_le_one_right (norm_nonneg _) b)))
  rw [e]
  exact (div_lt_iff₀ (norm_pos_iff.mpr hn)).mp h

theorem dimension : Spec.dimension.{u} := by
  intro H _ _ _ M hm hd τ ht hf hn
  have interval := TraceInterval.traceInterval H M hm.1 hd τ ht.1 hn
  have one : isProjection H M (1 : M).val := asProj 1 (IsStarProjection.one (Operator H))
  have finite (p : M) (hp : isProjection H M p.val) : isFinite H M p.val := by
    refine ⟨hp,?_⟩
    intro r hr e
    let q : M := ⟨r,hr.1.1⟩
    have a : τ p = τ q := traceEq ht e
    have d : IsStarProjection (p-q).val := ((proj hr.1).le_iff_sub (proj hp)).mp (below hr)
    have c : star (p-q) * (p-q) = p-q := Subtype.ext
      ((congrArg (· * (p-q).val) d.isSelfAdjoint.star_eq).trans d.isIdempotentElem)
    exact congrArg Subtype.val (sub_eq_zero.mp (hf (p-q) (by rw [c,map_sub,a,sub_self]))).symm
  refine ⟨fun _ _ => tests hm ht hf,interval,?_,hm,⟨hm.1,one,?_⟩,finite 1 one⟩
  · intro σ hs
    let D := σ - τ
    have zero : D 1 = 0 := by
      simp [D,atOne hm hs,atOne hm ht]
    have comp (p : M) : D (1-p) = -D p := by rw [map_sub,zero,zero_sub]
    -- Duplicate the smaller of a projection and its complement inside the identity.
    have small (p : M) (hp : isProjection H M p.val) (hle : (τ p).re ≤ (τ (1-p)).re) :
        ∃ q : M, isProjection H M q.val ∧ ‖D q‖ = 2 * ‖D p‖ := by
      have hc := asProj (1-p) (proj hp).one_sub
      obtain ⟨a,b⟩ := positiveReal hm ht hp
      obtain ⟨q,hq,e⟩ := interval (1-p) hc _ a hle
      have eq := e.trans b
      have s := traceEq hs ((tests hm ht hf hq.1 hp).2.mpr eq)
      have f : D q = D p := by change σ q - τ q = σ p - τ p; rw [s,eq]
      refine ⟨1-p-q,asProj _ (((proj hq.1).le_iff_sub (proj hc)).mp (below hq)),?_⟩
      rw [map_sub,comp,f,show -D p - D p = -(D p + D p) by ring,norm_neg,← two_mul,norm_mul]
      simp
    apply sub_eq_zero.mp
    apply allZero hm D
    apply boundedDouble
    intro p hp
    rcases le_total (τ p).re (τ (1-p)).re with h|h
    · exact small p hp h
    · obtain ⟨q,hq,e⟩ := small (1-p) (asProj _ (proj hp).one_sub) (by rwa [sub_sub_cancel])
      exact ⟨q,hq,by rw [e,comp,norm_neg]⟩
  · intro p hp hne
    exact ⟨fun ha => hd p (abelianMinimal hm ha hne),
      p,⟨hp.1,hp.1,Set.Subset.rfl⟩,hne,finite ⟨p,hp.1.1⟩ hp.1⟩

end IndexGeometry.AN10.C06
