import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Parallelogram

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped WeierstrassCurve.Affine

universe u

namespace JointGeometry.ShortWeierstrass.DegreeForm

open Specs.JointGeometry.ShortWeierstrass
open Specs.JointGeometry.ShortWeierstrass.CurveDegree (idEndomorphism)
open Specs.JointGeometry.ShortWeierstrass.DegreeForm (DegreeLaws)
open Specs.SchemeFoundations.IntegralSchemeNormalization (genericPointMorphism)
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)
open private genericPointOnCubic specPoint_genericPointOnCubic from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Translation
open private genericPointMorphism_dominant from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationDominantFactorization
open private addEndomorphism zeroEndomorphism negateEndomorphism from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Regular

attribute [local instance] Classical.decEq

variable {k : Type u} [Field k] (E : Data k)

private theorem eq_of_hom_eq {a b : Endomorphism E} (h : a.hom = b.hom) : a = b := by
  have hp : a.mapPoint = b.mapPoint := by
    funext L hL hA
    apply AddMonoidHom.ext
    intro P
    apply (Cubic.fieldPoints E L).1
    rw [← a.realizes, ← b.realizes, h]
  cases a
  cases b
  cases h
  cases hp
  rfl

private theorem endomorphism_ext {a b : Endomorphism E}
    (h : ∀ (L : Type u) [Field L] [Algebra k L] (P : Point E L),
      a.mapPoint L P = b.mapPoint L P) : a = b := by
  let := JointGeometry.ShortWeierstrass.scheme_integral E
  let : Algebra k (scheme E).functionField := functionFieldAlgebra (structureMap E)
  let : IsProper (structureMap E) := JointGeometry.PlaneCurveCharts.proper (planeCurve E)
  let := genericPointMorphism_dominant (scheme E)
  apply eq_of_hom_eq E
  apply ext_of_isDominant_of_isSeparated (structureMap E)
    (a.over_base.trans b.over_base.symm) (genericPointMorphism (scheme E))
  rw [← specPoint_genericPointOnCubic E, a.realizes, b.realizes, h]

section Operations

open Specs.JointGeometry.ShortWeierstrass.Regular (Square Realizes)

variable (f g : Square E ⟶ scheme E)
  (hf : Realizes E (fun L [Field L] [Algebra k L] P Q => P + Q) f)
  (hg : Realizes E (fun L [Field L] [Algebra k L] P Q => P - Q) g)

@[instance_reducible]
private def endomorphismAddCommGroup : AddCommGroup (Endomorphism E) where
  zero := zeroEndomorphism E
  add a b := addEndomorphism a b f hf
  neg a := negateEndomorphism a g hg
  nsmul := @nsmulRec _ ⟨zeroEndomorphism E⟩ ⟨fun a b => addEndomorphism a b f hf⟩
  zsmul :=
    letI : Zero (Endomorphism E) := ⟨zeroEndomorphism E⟩
    letI : Add (Endomorphism E) := ⟨fun a b => addEndomorphism a b f hf⟩
    letI : Neg (Endomorphism E) := ⟨fun a => negateEndomorphism a g hg⟩
    zsmulRec
  add_assoc a b c := endomorphism_ext E (fun L _ _ P =>
    add_assoc (a.mapPoint L P) (b.mapPoint L P) (c.mapPoint L P))
  zero_add a := endomorphism_ext E (fun L _ _ P => zero_add (a.mapPoint L P))
  add_zero a := endomorphism_ext E (fun L _ _ P => add_zero (a.mapPoint L P))
  neg_add_cancel a := endomorphism_ext E (fun L _ _ P => neg_add_cancel (a.mapPoint L P))
  add_comm a b := endomorphism_ext E (fun L _ _ P => add_comm (a.mapPoint L P) (b.mapPoint L P))

private def evaluateEndomorphism (L : Type u) [Field L] [Algebra k L] (P : Point E L) :
    letI := endomorphismAddCommGroup E f g hf hg
    Endomorphism E →+ Point E L := by
  letI := endomorphismAddCommGroup E f g hf hg
  exact
    { toFun a := a.mapPoint L P
      map_zero' := rfl
      map_add' _ _ := rfl }

end Operations

section Quadratic

variable {M : Type*} [AddCommGroup M] (q : M → ℤ)
  (h0 : q 0 = 0)
  (hp : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)

include h0 hp in
private theorem quadratic_neg (a : M) : q (-a) = q a := by
  have h := hp 0 a
  rw [zero_add, zero_sub, h0] at h
  omega

include h0 hp in
private theorem quadratic_nsmul (a : M) (n : ℕ) : q (n • a) = (n : ℤ) ^ 2 * q a := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp
  | more n hn hn1 =>
    have h := hp ((n + 1) • a) a
    have hadd : (n + 1) • a + a = (n + 2) • a := (succ_nsmul a (n + 1)).symm
    have hsub : (n + 1) • a - a = n • a := by rw [succ_nsmul, add_sub_cancel_right]
    rw [hadd, hsub, hn, hn1] at h
    push_cast at h ⊢
    nlinarith only [h]

include h0 hp in
private theorem quadratic_zsmul (a : M) (n : ℤ) : q (n • a) = n ^ 2 * q a := by
  cases n with
  | ofNat n =>
    change q ((n : ℤ) • a) = (n : ℤ) ^ 2 * q a
    rw [natCast_zsmul]
    exact quadratic_nsmul q h0 hp a n
  | negSucc n =>
    rw [negSucc_zsmul, quadratic_neg q h0 hp, quadratic_nsmul q h0 hp]
    simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
    ring

private def polar (a b : M) : ℤ := q (a + b) - q a - q b

private theorem polar_symm (a b : M) : polar q a b = polar q b a := by
  unfold polar
  rw [add_comm b a]
  ring

include h0 in
private theorem polar_zero (b : M) : polar q 0 b = 0 := by simp [polar, h0]

include hp in
private theorem polar_midpoint (a b c : M) :
    polar q (a + c) b + polar q (a - c) b = 2 * polar q a b := by
  have h := hp (a + b) c
  have h₁ : a + c + b = a + b + c := by abel
  have h₂ : a - c + b = a + b - c := by abel
  simp only [polar, h₁, h₂]
  linarith [hp a c]

include h0 hp in
private theorem polar_double (a b : M) : polar q (a + a) b = 2 * polar q a b := by
  simpa [polar_zero q h0] using (polar_midpoint q hp a b a)

include h0 hp in
private theorem polar_add (a c b : M) :
    polar q (a + c) b = polar q a b + polar q c b := by
  have h := polar_midpoint q hp (a + c) b (a - c)
  have ha : a + c + (a - c) = a + a := by abel
  have hc : a + c - (a - c) = c + c := by abel
  rw [ha, hc, polar_double q h0 hp, polar_double q h0 hp] at h
  omega

private def polarHom : M →+ M →+ ℤ where
  toFun a :=
    { toFun := polar q a
      map_zero' := (polar_symm q a 0).trans (polar_zero q h0 a)
      map_add' b c := by
        rw [polar_symm q a (b + c), polar_add q h0 hp, polar_symm q b a, polar_symm q c a] }
  map_zero' := AddMonoidHom.ext (polar_zero q h0)
  map_add' a c := AddMonoidHom.ext (polar_add q h0 hp a c)

end Quadratic

theorem degreeForm : DegreeLaws.{u} := by
  intro k _ _ hk E
  let hI := JointGeometry.ShortWeierstrass.scheme_integral E
  obtain ⟨f, hf⟩ := Regular.addition hk E
  obtain ⟨g, hg⟩ := Regular.subtraction hk E
  let G := endomorphismAddCommGroup E f g hf hg
  have h0 : degree (0 : Endomorphism E) = 0 := by
    change Specs.JointGeometry.ShortWeierstrass.degree (0 : Endomorphism E) = 0
    unfold Specs.JointGeometry.ShortWeierstrass.degree
    rw [ite_eq_left (show (0 : Endomorphism E).hom = zeroMorphism E from rfl)]
  have hp (a b : Endomorphism E) :
      degree (a + b) + degree (a - b) = 2 * degree a + 2 * degree b := by
    apply Parallelogram.degreeParallelogram hk E a b
    · intros; rfl
    · intro L _ _ P
      exact (evaluateEndomorphism E f g hf hg L P).map_sub a b
  let q (a : Endomorphism E) : ℤ := degree a
  have hq0 : q 0 = 0 := by
    change (degree (0 : Endomorphism E) : ℤ) = 0
    exact_mod_cast h0
  have hqp (a b : Endomorphism E) : q (a + b) + q (a - b) = 2 * q a + 2 * q b := by
    simpa only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun d : ℕ => (d : ℤ)) (hp a b)
  refine ⟨hI, G, rfl, fun _ _ _ _ _ _ => rfl, ?_, h0, ?_,
    CurveDegree.endomorphismDegreeComp E, hp, ?_, ?_⟩
  · intro n a L _ _ P
    exact (evaluateEndomorphism E f g hf hg L P).map_zsmul n a
  · intro a ha
    apply CurveDegree.endomorphismPositive E a
    intro he
    exact ha (eq_of_hom_eq E (b := 0) he)
  · exact ⟨polarHom q hq0 hqp, fun _ _ => rfl, polar_symm q⟩
  · intro n
    change q (n • idEndomorphism E) = n ^ 2
    rw [quadratic_zsmul q hq0 hqp]
    have h1 : q (idEndomorphism E) = 1 := by
      change (degree (idEndomorphism E) : ℤ) = 1
      exact_mod_cast CurveDegree.endomorphismDegreeId E
    rw [h1, mul_one]

end JointGeometry.ShortWeierstrass.DegreeForm
