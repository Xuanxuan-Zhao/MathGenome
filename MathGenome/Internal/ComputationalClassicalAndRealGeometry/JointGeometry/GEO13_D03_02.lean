import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_02_Existence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.BoundedCertificate

open OrderedRing
open Specs.JointGeometry.GEO02
open Specs.JointGeometry.GEO13_D03_02
open private signSystem_map_id from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Formula

universe u

def uniformCertificateSentence : UniformSentenceType := uniformSentence

private theorem closeAll_realize {R : Type*} [CommRing R] [LT R] (c : ℚ →+* R)
    (p : ℕ) (f : Formula ℚ p) :
    (closeAll p f).realize c Fin.elim0 ↔ ∀ x : Fin p → R, f.realize c x := by
  induction p with
  | zero =>
    exact ⟨fun h x => (Subsingleton.elim Fin.elim0 x) ▸ h, fun h => h Fin.elim0⟩
  | succ p ih =>
    rw [closeAll, ih]
    change (∀ (x : Fin p → R) (t : R), f.realize c (Fin.snoc x t)) ↔ _
    refine ⟨fun h x => ?_, fun h x t => h (Fin.snoc x t)⟩
    rw [← Fin.snoc_init_self x]
    exact h (Fin.init x) (x (Fin.last p))

theorem uniformCertificateSentenceCorrect : UniformSentenceCorrect.{u} := by
  classical
  intro R _ _ _ _ n ng nh nu nf d B
  let L := fullLayout n ng nh nu nf d
  change (closeAll _ (.disj (.neg (infeasibleTest L)) (test L B))).realize _ _ ↔ _
  rw [closeAll_realize]
  change (∀ x, ¬ (infeasibleTest L).realize (Rat.castHom R) x ∨
      (test L B).realize (Rat.castHom R) x) ↔ _
  constructor
  · intro h x hx
    have hi := (infeasibleTestCorrect L x).2 hx
    exact (test_correct L x).1 ((h x).resolve_left (fun hni => hni hi))
  · intro h x
    by_cases hi : (infeasibleTest L).realize (Rat.castHom R) x
    · exact Or.inr ((test_correct L x).2 (h x ((infeasibleTestCorrect L x).1 hi)))
    · exact Or.inl hi

private theorem boundTest_accepts {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (n ng nh nu nf d B : ℕ) :
    boundTest GEO13.finiteSignTestSyntax n ng nh nu nf d B = true ↔
      ∀ x : Fin (parameterCount n ng nh nu nf d) → R,
        ¬ ((fullLayout n ng nh nu nf d).system x).Feasible (RingHom.id R) →
          Specs.JointGeometry.GEO13_D03_Templates.HasBoundedCertificate
            ((fullLayout n ng nh nu nf d).system x) (RingHom.id R) B :=
  (GEO13_QE.decideSentence_correct (R := R) (uniformSentence n ng nh nu nf d B)).trans
    (uniformCertificateSentenceCorrect.{u} n ng nh nu nf d B)

theorem uniformBoundSearchTerminates : SearchTerminates GEO13.finiteSignTestSyntax := by
  intro n ng nh nu nf d
  let L := fullLayout n ng nh nu nf d
  obtain ⟨B, hB⟩ := uniformLayoutBound.{0} L
  exact ⟨B, (boundTest_accepts (R := ℝ) n ng nh nu nf d B).2 fun x hx =>
    (test_correct L x).1 (hB x hx)⟩

/-- Compute the certificate size bound and the displayed degree bound. -/
def uniformCertificateBounds (n ng nh nu nf d : ℕ) : ℕ × ℕ :=
  searchBounds GEO13.finiteSignTestSyntax uniformBoundSearchTerminates n ng nh nu nf d

theorem uniformCertificateBounds_correct :
    SearchCorrect.{u} GEO13.finiteSignTestSyntax uniformBoundSearchTerminates := by
  intro n ng nh nu nf d
  let h := uniformBoundSearchTerminates n ng nh nu nf d
  let B := Nat.find h
  let D := displayedDegreeBound ng nh nu d B
  change boundTest GEO13.finiteSignTestSyntax n ng nh nu nf d B = true ∧
    (∀ b < B, boundTest GEO13.finiteSignTestSyntax n ng nh nu nf d b = false) ∧ _
  have hB : boundTest GEO13.finiteSignTestSyntax n ng nh nu nf d B = true := Nat.find_spec h
  refine ⟨hB, fun b hb => Bool.eq_false_iff.mpr (Nat.find_min h hb), ?_⟩
  intro R _ _ _ _ S hd hS
  obtain ⟨x, rfl⟩ := fullLayoutRepresents S hd
  obtain ⟨c, hc, hsize⟩ := (boundTest_accepts (R := R) n ng nh nu nf d B).1 hB x hS
  obtain ⟨hm, hgroup, hs, he⟩ := displayedDegreeBounds _ c hd hsize
  have hmD : 2 * B * d * (nh + nu) ≤ D := le_max_left _ _
  have hsD : 2 * B + (ng + nh) * d ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have heD : B + d ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c, hc, hsize, ?_, fun s => (hgroup s).trans hsD⟩
  unfold SignCertificateData.TermDegreesLE
  rw [signSystem_map_id]
  exact ⟨hm.trans hmD, fun s t => (hs s t).trans hsD, fun l => (he l).trans heD⟩

theorem effectiveUniformBound : EffectiveUniformBound.{u} :=
  ⟨GEO13.finiteSignTestSyntax, GEO13.finiteSignTestSyntax_correct, uniformBoundSearchTerminates,
    uniformCertificateBounds_correct⟩

end JointGeometry.BoundedCertificate
