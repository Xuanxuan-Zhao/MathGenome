import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.DistantTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set MeasureTheory Specs.JointAnalysis.AN08
namespace JointAnalysis.AN08

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Set X} {D E : Set ℝ}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem inside (p : IntervalLevel D S) {A} (h : A ∈ p.cells) : A ⊆ D :=
  (subset_sUnion_of_mem h).trans p.cover.subset

private def single {a b : ℝ} (h : a < b) {x : X} (hx : x ∈ S) :
    IntervalLevel (Ico a b) S where
  cells := {Ico a b}
  finite := finite_singleton _
  cover := sUnion_singleton _
  disjoint := pairwiseDisjoint_singleton _ _
  interval := fun _ hA => ⟨a, b, h, hA⟩
  val := fun _ => x
  range_mem := fun _ _ => hx
  constant := fun _ _ _ _ _ _ => rfl

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem joinLevels (p : IntervalLevel D S) (q : IntervalLevel E S)
    (hd : Disjoint D E) :
    ∃ r : IntervalLevel (D ∪ E) S, EqOn r.val p.val D ∧ EqOn r.val q.val E := by
  classical
  let f := D.piecewise p.val q.val
  have hp : EqOn f p.val D := piecewise_eqOn _ _ _
  have hq : EqOn f q.val E := (piecewise_eqOn_compl _ _ _).mono
    (fun _ he h => disjoint_left.mp hd h he)
  refine ⟨⟨p.cells ∪ q.cells, p.finite.union q.finite, ?_, ?_, ?_, f, ?_, ?_⟩, hp, hq⟩
  · rw [sUnion_union, p.cover, q.cover]
  · exact pairwiseDisjoint_union.mpr ⟨p.disjoint, q.disjoint,
      fun _ hi _ hj _ => hd.mono (inside p hi) (inside q hj)⟩
  · rintro A (h|h)
    · exact p.interval A h
    · exact q.interval A h
  · rintro t (h|h)
    · rw [hp h]; exact p.range_mem t h
    · rw [hq h]; exact q.range_mem t h
  · rintro A (h|h) s hs t ht
    · rw [hp (inside p h hs), hp (inside p h ht), p.constant A h s hs t ht]
    · rw [hq (inside q h hs), hq (inside q h ht), q.constant A h s hs t ht]

variable [CompleteSpace X]

/-- Realize a convex combination by splitting at the prescribed proportion. -/
private theorem realize {y : X} (hy : y ∈ convexHull ℝ S) :
    ∀ a b : ℝ, a < b → ∃ p : IntervalLevel (Ico a b) S,
      IntegrableOn p.val (Ico a b) ∧ (∫ t in Ico a b, p.val t) = (b-a) • y := by
  let T : Set X := {z | ∀ a b : ℝ, a < b → ∃ p : IntervalLevel (Ico a b) S,
      IntegrableOn p.val (Ico a b) ∧ (∫ t in Ico a b, p.val t) = (b-a) • z}
  suffices convexHull ℝ S ⊆ T from this hy
  apply convexHull_min
  · intro x hx a b hab
    refine ⟨single hab hx, ?_, ?_⟩
    · exact integrableOn_const (by rw [Real.volume_Ico]; finiteness)
    · change (∫ _t in Ico a b, x) = _
      rw [setIntegral_const, Real.volume_real_Ico_of_le hab.le]
  intro x hx z hz u v hu hv huv
  rcases hu.eq_or_lt with h|h
  · have : v = 1 := by linarith
    simpa [← h, this] using hz
  rcases hv.eq_or_lt with k|k
  · have : u = 1 := by linarith
    simpa [← k, this] using hx
  intro a b hab
  let c := a + (b-a)*u
  have e₁ : c-a = (b-a)*u := by unfold c; ring
  have e₂ : b-c = (b-a)*v := by unfold c; rw [show v = 1-u by linarith]; ring
  have hac : a < c := sub_pos.mp (e₁.symm ▸ mul_pos (sub_pos.mpr hab) h)
  have hcb : c < b := sub_pos.mp (e₂.symm ▸ mul_pos (sub_pos.mpr hab) k)
  obtain ⟨p, ip, ep⟩ := hx a c hac
  obtain ⟨q, iq, eq⟩ := hz c b hcb
  have hd : Disjoint (Ico a c) (Ico c b) :=
    disjoint_left.mpr fun _ hs ht => hs.2.not_ge ht.1
  rw [← Ico_union_Ico_eq_Ico hac.le hcb.le]
  obtain ⟨r, rp, rq⟩ := joinLevels p q hd
  have i₁ := (integrableOn_congr_fun rp measurableSet_Ico).mpr ip
  have i₂ := (integrableOn_congr_fun rq measurableSet_Ico).mpr iq
  refine ⟨r, i₁.union i₂, ?_⟩
  rw [setIntegral_union hd measurableSet_Ico i₁ i₂,
    setIntegral_congr_fun measurableSet_Ico rp, setIntegral_congr_fun measurableSet_Ico rq,
    ep, eq, e₁, e₂, smul_add, mul_smul, mul_smul]

omit [CompleteSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem glue (p : IntervalLevel D S)
    (q : ∀ A : p.cells, IntervalLevel A.val S) :
    ∃ r : IntervalLevel D S, (∀ B ∈ r.cells, ∃ A ∈ p.cells, B ⊆ A) ∧
      ∀ A : p.cells, EqOn r.val (q A).val A.val := by
  classical
  let := p.finite.fintype
  have unique {A B : p.cells} {t : ℝ} (ha : t ∈ A.val) (hb : t ∈ B.val) : A = B :=
    Subtype.ext (pairwiseDisjoint_iff.mp p.disjoint A.property B.property ⟨t, ha, hb⟩)
  have pick (t : ℝ) : ∃ x : X, ∀ A : p.cells, t ∈ A.val → x = (q A).val t := by
    by_cases h : ∃ A : p.cells, t ∈ A.val
    · obtain ⟨B, hb⟩ := h
      refine ⟨(q B).val t, fun A ha => ?_⟩
      rw [unique hb ha]
    · exact ⟨p.val t, fun A ha => (h ⟨A, ha⟩).elim⟩
  choose f hf using pick
  have parent {t} (ht : t ∈ D) : ∃ A : p.cells, t ∈ A.val := by
    obtain ⟨A, ha, ht'⟩ := mem_sUnion.mp (p.cover.symm.subset ht)
    exact ⟨⟨A, ha⟩, ht'⟩
  refine ⟨⟨⋃ A : p.cells, (q A).cells, finite_iUnion (fun A => (q A).finite),
    ?_, ?_, ?_, f, ?_, ?_⟩, ?_, fun A t ht => hf t A ht⟩
  · ext t
    constructor
    · intro ht
      obtain ⟨B, hb, ht'⟩ := mem_sUnion.mp ht
      obtain ⟨A, ha⟩ := mem_iUnion.mp hb
      exact inside p A.property (inside (q A) ha ht')
    · intro ht
      obtain ⟨A, ha⟩ := parent ht
      obtain ⟨B, hb, ht'⟩ := mem_sUnion.mp ((q A).cover.symm.subset ha)
      exact mem_sUnion.mpr ⟨B, mem_iUnion.mpr ⟨A, hb⟩, ht'⟩
  · apply pairwiseDisjoint_iff.mpr
    rintro B hb C hc ⟨t, ht, ht'⟩
    obtain ⟨A, ha⟩ := mem_iUnion.mp hb
    obtain ⟨A', ha'⟩ := mem_iUnion.mp hc
    obtain rfl := unique (A := A) (B := A') (inside (q A) ha ht) (inside (q A') ha' ht')
    exact pairwiseDisjoint_iff.mp (q A).disjoint ha ha' ⟨t, ht, ht'⟩
  · intro B hb
    obtain ⟨A, ha⟩ := mem_iUnion.mp hb
    exact (q A).interval B ha
  · intro t ht
    obtain ⟨A, ha⟩ := parent ht
    rw [hf t A ha]
    exact (q A).range_mem t ha
  · intro B hb s hs t ht
    obtain ⟨A, ha⟩ := mem_iUnion.mp hb
    rw [hf s A (inside (q A) ha hs), hf t A (inside (q A) ha ht)]
    exact (q A).constant B ha s hs t ht
  · intro B hb
    obtain ⟨A, ha⟩ := mem_iUnion.mp hb
    exact ⟨A.val, A.property, inside (q A) ha⟩

private theorem nextLevel {ε η : ℝ} (hη : 0 < η)
    (hull : ∀ x ∈ S, x ∈ closedConvexHull ℝ (S \ Metric.ball x ε))
    (p : IntervalLevel D S) : ∃ r : IntervalLevel D S, DistantStep ε η p r := by
  classical
  have localStep (A : Set ℝ) (ha : A ∈ p.cells) :
      ∃ q : IntervalLevel A S, ∀ t ∈ A,
        ε ≤ dist (q.val t) (p.val t) ∧
        dist ((volume.real A)⁻¹ • ∫ s in A, q.val s) (p.val t) < η := by
    obtain ⟨a, b, hab, rfl⟩ := p.interval A ha
    have hmem : a ∈ Ico a b := ⟨le_rfl, hab⟩
    have hx := hull (p.val a) (p.range_mem a (inside p ha hmem))
    rw [closedConvexHull_eq_closure_convexHull] at hx
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx η hη
    obtain ⟨q, _, eq⟩ := realize hy a b hab
    refine ⟨⟨q.cells, q.finite, q.cover, q.disjoint, q.interval, q.val,
      fun t ht => (q.range_mem t ht).1, q.constant⟩, ?_⟩
    intro t ht
    rw [p.constant _ ha t ht a hmem]
    constructor
    · exact le_of_not_gt (fun h => (q.range_mem t ht).2 (Metric.mem_ball.mpr h))
    · change dist ((volume.real (Ico a b))⁻¹ • ∫ s in Ico a b, q.val s) (p.val a) < η
      rw [eq, Real.volume_real_Ico_of_le hab.le, inv_smul_smul₀ (sub_pos.mpr hab).ne', dist_comm]
      exact hd
  choose q hq using fun A : p.cells => localStep A.val A.property
  obtain ⟨r, hr, he⟩ := glue p q
  refine ⟨r, hr, ?_, ?_⟩
  · intro t ht
    obtain ⟨A, ha, ht'⟩ := mem_sUnion.mp (p.cover.symm.subset ht)
    rw [he ⟨A, ha⟩ ht']
    exact (hq ⟨A, ha⟩ t ht').1
  · intro A ha t ht
    have hm : MeasurableSet A := by
      obtain ⟨a, b, _, rfl⟩ := p.interval A ha
      exact measurableSet_Ico
    rw [setIntegral_congr_fun hm (he ⟨A, ha⟩)]
    exact (hq ⟨A, ha⟩ t ht).2

/-- Interval tree of distant values with prescribed cell mean errors
(AN08-D02-06, second implication). -/
theorem distantTree : distantTreeType.{u} := by
  intro X _ _ _ S hS _ ε _ hull η hη
  classical
  obtain ⟨x, hx⟩ := hS
  let L := IntervalLevel (Ico 0 1) S
  let step (n : ℕ) (p : L) := (nextLevel (hη n) hull p).choose
  let p : ℕ → L := Nat.rec (motive := fun _ => L) (single zero_lt_one hx) step
  exact ⟨p, rfl, fun n => (nextLevel (hη n) hull (p n)).choose_spec⟩

end JointAnalysis.AN08
