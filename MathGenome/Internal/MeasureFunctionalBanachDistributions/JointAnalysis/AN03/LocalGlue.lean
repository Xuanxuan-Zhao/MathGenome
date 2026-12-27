import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D02_01

open Set MeasureTheory Filter
open scoped ENNReal
universe u

namespace JointAnalysis.AN03.LocalGlue

theorem glue {X : Type u} [MeasurableSpace X] (μ : Measure X) (hl : D02_01.localizable μ)
    (M : ℝ) (hM : 0 ≤ M)
    (f : (E : {s : Set X // MeasurableSet s ∧ μ s < ∞}) → E.val → ℝ)
    (hm : ∀ E, Measurable (f E))
    (hb : ∀ E x, |f E x| ≤ M)
    (hc : ∀ E F, ∀ᵐ x ∂μ, ∀ (he : x ∈ E.val) (hf : x ∈ F.val),
      f E ⟨x, he⟩ = f F ⟨x, hf⟩) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, |g x| ≤ M) ∧
      ∀ F, ∀ᵐ x ∂μ, ∀ hf : x ∈ F.val, g x = f F ⟨x, hf⟩ := by
  classical
  let I := {s : Set X // MeasurableSet s ∧ μ s < ∞}
  let Q := {q : ℚ // -M ≤ (q : ℝ) ∧ (q : ℝ) ≤ M}
  let z : Q := ⟨0, by simp [hM]⟩
  have : Nonempty Q := ⟨z⟩
  let B (q : Q) (E : I) : Set X := Subtype.val '' {y : E.val | (q.val : ℝ) < f E y}
  have mB (q : Q) (E : I) : MeasurableSet (B q E) :=
    MeasurableSet.subtype_image E.property.1 (measurableSet_lt measurable_const (hm E))
  have memB (q : Q) (E : I) (x : X) :
      x ∈ B q E ↔ ∃ hx : x ∈ E.val, (q.val : ℝ) < f E ⟨x, hx⟩ := by
    constructor
    · rintro ⟨⟨y, hy⟩, h, rfl⟩
      exact ⟨hy, h⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, h, rfl⟩
  choose A hA using fun q : Q => hl.2 (range (B q)) (by
    rintro _ ⟨E, rfl⟩
    exact mB q E)
  have levels (F : I) (q : Q) : ∀ᵐ x ∂μ, ∀ hf : x ∈ F.val,
      x ∈ A q ↔ (q.val : ℝ) < f F ⟨x, hf⟩ := by
    let H := (F.val \ B q F)ᶜ
    have upper : ∀ S ∈ range (B q), D02_01.essentialLE μ S H := by
      rintro _ ⟨E, rfl⟩
      apply ae_le_set.mp
      filter_upwards [hc E F] with x heq
      intro hx hbad
      obtain ⟨he, ht⟩ := (memB q E x).mp hx
      exact hbad.2 ((memB q F x).mpr ⟨hbad.1, (heq he hbad.1) ▸ ht⟩)
    have h₁ : A q ≤ᵐ[μ] H := ae_le_set.mpr
      ((hA q).2.2 H (F.property.1.diff (mB q F)).compl upper)
    have h₂ : B q F ≤ᵐ[μ] A q := ae_le_set.mpr ((hA q).2.1 _ (mem_range_self F))
    filter_upwards [h₁, h₂] with x ha hsub
    intro hf
    constructor
    · intro hx
      have hxB : x ∈ B q F := by
        by_contra hn
        exact ha hx ⟨hf, hn⟩
      exact ((memB q F x).mp hxB).choose_spec
    · exact fun ht => hsub ((memB q F x).mpr ⟨hf, ht⟩)
  let v (q : Q) (x : X) : ℝ := if x ∈ A q then ↑q.val else -M
  let g (x : X) := ⨆ q : Q, v q x
  have bounds (q : Q) (x : X) : -M ≤ v q x ∧ v q x ≤ M := by
    unfold v
    split
    · exact q.property
    · exact ⟨le_rfl, neg_le_self hM⟩
  have below (x : X) (q : Q) : v q x ≤ g x :=
    le_ciSup (f := fun i => v i x) ⟨M, by
      rintro _ ⟨i, rfl⟩
      exact (bounds i x).2⟩ q
  have lower (x : X) : -M ≤ g x := (bounds z x).1.trans (below x z)
  refine ⟨g, Measurable.iSup (f := v) (fun q =>
    Measurable.ite (hA q).1 measurable_const measurable_const), ?_, ?_⟩
  · exact fun x => abs_le.mpr ⟨lower x, ciSup_le fun q => (bounds q x).2⟩
  intro F
  filter_upwards [ae_all_iff.mpr (levels F)] with x hx
  intro hf
  obtain ⟨hlow, hhigh⟩ := abs_le.mp (hb F ⟨x, hf⟩)
  apply le_antisymm
  · apply ciSup_le
    intro q
    unfold v
    split
    · exact ((hx q hf).mp ‹_›).le
    · exact hlow
  · by_contra! hlt
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hlt
    let q : Q := ⟨r, (lower x).trans hr.le, hr'.le.trans hhigh⟩
    have hmem := (hx q hf).mpr hr'
    have h := below x q
    rw [show v q x = (r : ℝ) from ite_eq_left hmem] at h
    exact hr.not_ge h

end JointAnalysis.AN03.LocalGlue
