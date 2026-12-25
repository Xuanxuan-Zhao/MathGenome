import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C01_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RootTransport
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fin.VecNotation

namespace JointGeometry.GEO13_C01_05

open JointGeometry.OrderedRing
open Specs.JointGeometry.GEO13_RCF (IsRealClosure)
open Specs.JointGeometry.GEO13_RootTransport (IsRootAt lowerRoots orderedRootFormula)
open Specs.JointGeometry.GEO13_C01_05
open JointGeometry.GEO13_RootTransport (orderedRoot_unique orderedRootFormula_correct transportRoot)
open Polynomial

universe u v w

open Specs.JointGeometry.GEO13_QE

abbrev eliminateExistsUsing := @GEO13_QE.eliminateExistsUsing
abbrev eliminateUsing := @GEO13_QE.eliminateUsing
abbrev decideUsing := GEO13_QE.decideUsing

theorem eliminateExistsCorrect : EliminateExistsCorrect.{v,u} := GEO13_QE.eliminateExistsCorrect
theorem eliminateCorrect : EliminateCorrect.{v,u} := GEO13_QE.eliminateCorrect
theorem uniformElimination : UniformElimination.{v,u} := GEO13_QE.uniformElimination
theorem parameterElimination : ParameterElimination.{v,u} := GEO13_QE.parameterElimination
theorem projection : Projection.{u,v} := GEO13_QE.projection
theorem elementary : Elementary.{u,v,w} := GEO13_QE.elementary
theorem sharedParameterTransfer : SharedParameterTransfer.{u,v,w} :=
  GEO13_QE.sharedParameterTransfer
theorem decideCorrect : DecideCorrect.{v} := GEO13_QE.decideCorrect
theorem effectiveDecision : EffectiveDecision.{v} := GEO13_QE.effectiveDecision

theorem semialgebraic_iff_definable : SemialgebraicIffDefinable.{u,v} := by
  intro A R _ _ _ _ _ n i S
  constructor
  · rintro ⟨φ, _, hφ⟩
    exact ⟨φ, hφ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨GEO13_QE.eliminate φ, GEO13_QE.eliminate_isQF φ,
      fun x => (hφ x).trans (GEO13_QE.eliminate_realize φ i x).symm⟩

section RealClosures

variable {F : Type u} {R : Type v} {S : Type w}
  [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra F R]
  [Field S] [LinearOrder S] [IsStrictOrderedRing S] [Algebra F S]

private noncomputable def rootIndex (a : R) : ℕ :=
  (lowerRoots (algebraMap F R) (minpoly F a) a).card

omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedRing R] in
private theorem isRootAt_minpoly (a : R) :
    IsRootAt (algebraMap F R) (minpoly F a) (rootIndex (F := F) a) a :=
  ⟨minpoly.aeval F a, rfl⟩

private theorem minpoly_ne_zero_of_realClosure (hR : IsRealClosure F R) (a : R) :
    minpoly F a ≠ 0 :=
  minpoly.ne_zero (hR.2.2.1 a).isIntegral

variable (hR : IsRealClosure F R) (hS : IsRealClosure F S)

include hR hS in
private theorem exists_matchingRoot (a : R) :
    ∃ b : S, IsRootAt (algebraMap F S) (minpoly F a) (rootIndex (F := F) a) b := by
  let : IsRealClosed R := hR.1
  let : IsRealClosed S := hS.1
  obtain ⟨b, hb, _, _⟩ := transportRoot (algebraMap F R) (algebraMap F S)
    hR.2.1 hS.2.1 _ (minpoly_ne_zero_of_realClosure hR a) _ a (isRootAt_minpoly a)
  exact ⟨b, hb⟩

private noncomputable def matchRoot (a : R) : S :=
  (exists_matchingRoot hR hS a).choose

open private quantifyBlock realize_quantifyBlock conjoin realize_conjoin
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE

private def rootConditions {n : ℕ} (p : Fin n → F[X]) (k : Fin n → ℕ) : Formula F n :=
  conjoin ((List.finRange n).map fun i => (orderedRootFormula (p i) (k i)).rename (fun _ => i))

omit [LinearOrder F] [IsStrictOrderedRing F] [Algebra F R] in
private theorem realize_rootConditions {n : ℕ} (p : Fin n → F[X]) (k : Fin n → ℕ)
    (hp : ∀ i, p i ≠ 0) (j : F →+* R) (y : Fin n → R) :
    (rootConditions p k).realize j y ↔ ∀ i, IsRootAt j (p i) (k i) (y i) := by
  simp only [rootConditions, realize_conjoin, List.forall_mem_map, List.mem_finRange,
    forall_true_left]
  exact forall_congr' fun i =>
    (Formula.realize_rename _ (fun _ => i) j y).trans
      (orderedRootFormula_correct j (p i) (hp i) (k i) (y i))

private def closeFormula {n : ℕ} (φ : Formula F n) : Formula F 0 :=
  quantifyBlock n (φ.rename (Fin.natAdd 0))

omit [LinearOrder F] [IsStrictOrderedRing F] [Algebra F R] in
private theorem realize_quantifyRootConditions {n : ℕ}
    (φ : Formula F n) (p : Fin n → F[X]) (k : Fin n → ℕ)
    (hp : ∀ i, p i ≠ 0) (j : F →+* R) (y : Fin n → R)
    (hy : ∀ i, IsRootAt j (p i) (k i) (y i)) :
    (closeFormula (.conj (rootConditions p k) φ)).realize j Fin.elim0 ↔
      φ.realize j y := by
  rw [closeFormula, realize_quantifyBlock]
  have rename_append (z : Fin n → R) :
      (((rootConditions p k).conj φ).rename (Fin.natAdd 0)).realize j
          (Fin.append Fin.elim0 z) ↔ ((rootConditions p k).conj φ).realize j z := by
    simpa only [Function.comp_def, Fin.append_right] using
      Formula.realize_rename ((rootConditions p k).conj φ) (Fin.natAdd 0) j
        (Fin.append Fin.elim0 z)
  simp only [rename_append]
  change (∃ z, (rootConditions p k).realize j z ∧ φ.realize j z) ↔ _
  simp only [realize_rootConditions p k hp]
  constructor
  · rintro ⟨z, hz, hφ⟩
    have : z = y := funext fun i => orderedRoot_unique j (p i) (hp i) (k i) (hz i) (hy i)
    exact this ▸ hφ
  · exact fun hφ => ⟨y, hy, hφ⟩

include hR hS in
/-- A finite tuple and its matching ordered roots satisfy the same formulas.
The conjunction of the individual root descriptions pins down every coordinate. -/
private theorem realize_matchRoot {n : ℕ} (φ : Formula F n) (x : Fin n → R) :
    φ.realize (algebraMap F R) x ↔ φ.realize (algebraMap F S) (matchRoot hR hS ∘ x) := by
  let : IsRealClosed R := hR.1
  let : IsRealClosed S := hS.1
  let p (i : Fin n) := minpoly F (x i)
  let k (i : Fin n) := rootIndex (F := F) (x i)
  have hp (i : Fin n) : p i ≠ 0 := minpoly_ne_zero_of_realClosure hR (x i)
  let sentence := closeFormula (.conj (rootConditions p k) φ)
  have transfer : sentence.realize (algebraMap F R) Fin.elim0 ↔
      sentence.realize (algebraMap F S) Fin.elim0 := by
    have h := sharedParameterTransfer (algebraMap F R) (algebraMap F S)
      hR.2.1 hS.2.1 sentence Fin.elim0
    convert h using 2
  exact (realize_quantifyRootConditions φ p k hp (algebraMap F R) x
    (fun i => isRootAt_minpoly (x i))).symm.trans
    (transfer.trans (realize_quantifyRootConditions φ p k hp (algebraMap F S)
      (matchRoot hR hS ∘ x) (fun i => (exists_matchingRoot hR hS (x i)).choose_spec)))

private noncomputable def matchingAlgHom : R →ₐ[F] S where
  toFun := matchRoot hR hS
  map_one' := by
    let φ : Formula F 1 := .atom .zero (.add (.var 0) (.neg (.const 1)))
    have h := (realize_matchRoot hR hS φ ![(1 : R)]).1 (by
      simp [φ, Formula.realize, Formula.interpret, Term.eval, Sign.holds])
    change matchRoot hR hS 1 + -(algebraMap F S 1) = 0 at h
    rwa [← sub_eq_add_neg, sub_eq_zero, map_one] at h
  map_zero' := by
    have h := (realize_matchRoot hR hS (.atom .zero (.var 0)) ![(0 : R)]).1 (by
      simp [Formula.realize, Formula.interpret, Term.eval, Sign.holds])
    exact h
  map_mul' a b := by
    let φ : Formula F 3 := .atom .zero (.add (.var 2) (.neg (.mul (.var 0) (.var 1))))
    have h := (realize_matchRoot hR hS φ ![a, b, a * b]).1 (by
      simp [φ, Formula.realize, Formula.interpret, Term.eval, Sign.holds])
    change matchRoot hR hS (a * b) + -(matchRoot hR hS a * matchRoot hR hS b) = 0 at h
    rwa [← sub_eq_add_neg, sub_eq_zero] at h
  map_add' a b := by
    let φ : Formula F 3 := .atom .zero (.add (.var 2) (.neg (.add (.var 0) (.var 1))))
    have h := (realize_matchRoot hR hS φ ![a, b, a + b]).1 (by
      simp [φ, Formula.realize, Formula.interpret, Term.eval, Sign.holds])
    change matchRoot hR hS (a + b) + -(matchRoot hR hS a + matchRoot hR hS b) = 0 at h
    rwa [← sub_eq_add_neg, sub_eq_zero] at h
  commutes' c := by
    let φ : Formula F 1 := .atom .zero (.add (.var 0) (.neg (.const c)))
    have h := (realize_matchRoot hR hS φ ![algebraMap F R c]).1 (by
      simp [φ, Formula.realize, Formula.interpret, Term.eval, Sign.holds])
    change matchRoot hR hS (algebraMap F R c) + -(algebraMap F S c) = 0 at h
    rwa [← sub_eq_add_neg, sub_eq_zero] at h

include hR hS in
private theorem matchingAlgHom_strictMono : StrictMono (matchingAlgHom hR hS) := by
  intro a b hab
  let φ : Formula F 2 := .atom .negative (.add (.var 0) (.neg (.var 1)))
  have h := (realize_matchRoot hR hS φ ![a, b]).1 (by
    simpa [φ, Formula.realize, Formula.interpret, Term.eval, Sign.holds, ← sub_eq_add_neg] using hab)
  change matchRoot hR hS a < matchRoot hR hS b
  simpa [φ, Formula.realize, Formula.interpret, Term.eval, Sign.holds, Function.comp_def,
    ← sub_eq_add_neg] using h

include hR hS in
private theorem orderedAlgHom_unique (e f : R →ₐ[F] S) (he : StrictMono e) (hf : StrictMono f) :
    e = f := by
  let : IsRealClosed R := hR.1
  let : IsRealClosed S := hS.1
  ext a
  let p := minpoly F a
  let k := rootIndex (F := F) a
  have hp : p ≠ 0 := minpoly_ne_zero_of_realClosure hR a
  have carriesRoot (g : R →ₐ[F] S) (hg : StrictMono g) :
      IsRootAt (algebraMap F S) p k (g a) := by
    have h := (elementary g.toRingHom hg (algebraMap F R) (orderedRootFormula p k)
      (fun _ => a)).1 ((orderedRootFormula_correct _ p hp k a).2 (isRootAt_minpoly a))
    have hcomp : g.toRingHom.comp (algebraMap F R) = algebraMap F S :=
      RingHom.ext g.commutes
    rw [hcomp] at h
    exact (orderedRootFormula_correct _ p hp k (g a)).1 h
  exact orderedRoot_unique _ p hp k (carriesRoot e he) (carriesRoot f hf)

end RealClosures

theorem realClosure_unique : RealClosureUnique.{u,v,w} := by
  intro F R S _ _ _ _ _ _ _ _ _ _ _ hR hS
  let e := matchingAlgHom hR hS
  let f := matchingAlgHom hS hR
  have he : StrictMono e := matchingAlgHom_strictMono hR hS
  have hf : StrictMono f := matchingAlgHom_strictMono hS hR
  have hright : e.comp f = AlgHom.id F S :=
    orderedAlgHom_unique hS hS _ _ (he.comp hf) strictMono_id
  have hsurj : Function.Surjective e := fun b => ⟨f b, DFunLike.congr_fun hright b⟩
  let iso := AlgEquiv.ofBijective e ⟨he.injective, hsurj⟩
  refine ⟨iso, he, ?_⟩
  intro other hother
  ext a
  exact DFunLike.congr_fun (orderedAlgHom_unique hR hS other.toAlgHom e hother he) a

end JointGeometry.GEO13_C01_05
