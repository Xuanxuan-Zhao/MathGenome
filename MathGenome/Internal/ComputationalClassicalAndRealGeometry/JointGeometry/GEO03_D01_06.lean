import Mathlib.SetTheory.Cardinal.NatCard
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SpreadAffine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_02_Complete
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PlaneOrder

namespace JointGeometry.AffinePlane

universe u v

variable (A : AffinePlane.{u, v})

/-- The points on the line at infinity are the affine directions. -/
private noncomputable def infinityPointsEquiv :
    {p : A.completion.Point // A.completion.Incident p none} ≃ A.Direction :=
  (Equiv.ofBijective (fun d : A.Direction =>
    (⟨Sum.inr d, trivial⟩ :
      {p : A.completion.Point // A.completion.Incident p none})) (by
    constructor
    · intro d e h
      exact Sum.inr.inj (congrArg Subtype.val h)
    · rintro ⟨p | d, hp⟩
      · exact hp.elim
      · exact ⟨d, rfl⟩)).symm

/-- The points on an extended line are its old points and one ideal point. -/
private noncomputable def extendedLinePointsEquiv (l : A.Line) :
    {p : A.completion.Point // A.completion.Incident p (some l)} ≃
      Option {p : A.Point // A.Incident p l} := by
  let extend : Option {p : A.Point // A.Incident p l} →
      {p : A.completion.Point // A.completion.Incident p (some l)}
    | none => ⟨Sum.inr (A.direction l), rfl⟩
    | some p => ⟨Sum.inl p.val, p.property⟩
  refine (Equiv.ofBijective extend ⟨?_, ?_⟩).symm
  · intro p q h
    have he := congrArg Subtype.val h
    cases p <;> cases q
    · rfl
    · cases he
    · cases he
    · exact congrArg some (Subtype.ext (Sum.inl.inj he))
  · rintro ⟨p | d, hp⟩
    · exact ⟨some ⟨p, hp⟩, rfl⟩
    · change A.direction l = d at hp
      subst d
      exact ⟨none, rfl⟩

end JointGeometry.AffinePlane

namespace JointGeometry.GraphSpread

universe u v

variable {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]

/-- The graph spread is an affine plane whose projective completion has order `q`. -/
theorem exists_completion_of_order (M : Set (W →ₗ[K] W)) [Finite W] (q : ℕ)
    (hq : 2 ≤ q) (hW : Nat.card W = q) (hM : Nat.card M = q)
    (hDiff : InvertibleDifferences M) :
    ∃ A : AffinePlane.{v, v}, A.toIncidenceStructure = incidence K W M ∧
      ∃ P : ProjectivePlane.{v, v}, P.toIncidenceStructure = A.completionIncidence ∧
        ∃ hP : Finite P.Point, Finite P.Line ∧ @ProjectivePlane.HasOrder P hP q := by
  let A := affinePlane M q hq hW hM hDiff
  have : Finite M := Nat.finite_of_card_ne_zero (hM.trans_ne (by omega))
  let := Fintype.ofFinite W
  let := Fintype.ofFinite M
  have : Finite A.Line := show Finite (W ⊕ (M × W)) from inferInstance
  have : Finite A.Direction := Quot.finite A.toIncidenceStructure.Parallel
  let := Fintype.ofFinite A.Direction
  have : Finite A.completion.Point := show Finite ((W × W) ⊕ A.Direction) from inferInstance
  have finiteLines : Finite A.completion.Line := show Finite (Option A.Line) from inferInstance
  refine ⟨A, rfl, A.completion, rfl, inferInstance, finiteLines, ?_⟩
  intro l
  cases l with
  | none =>
    let label : A.Direction → Option M := Quot.lift (direction M)
      (fun l m h => (parallel_iff_direction M hDiff l m).1 h)
    have labelBijective : Function.Bijective label := by
      constructor
      · intro x y
        refine Quot.inductionOn x (fun l => Quot.inductionOn y (fun m h => ?_))
        exact Quot.sound ((parallel_iff_direction M hDiff l m).2 h)
      · intro d
        cases d with
        | none => exact ⟨A.direction (.inl 0), rfl⟩
        | some m => exact ⟨A.direction (.inr (m, 0)), rfl⟩
    calc
      _ = Nat.card A.Direction := Nat.card_congr (A.infinityPointsEquiv)
      _ = Nat.card (Option M) := Nat.card_congr (Equiv.ofBijective label labelBijective)
      _ = q + 1 := by rw [Finite.card_option, hM]
  | some l =>
    have : Finite A.Point := show Finite (W × W) from inferInstance
    calc
      _ = Nat.card (Option {p : A.Point // A.Incident p l}) :=
        Nat.card_congr (A.extendedLinePointsEquiv l)
      _ = q + 1 := by
        rw [Finite.card_option]
        exact congrArg (· + 1) (line_card M q hW l)

end JointGeometry.GraphSpread
