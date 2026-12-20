import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SplitObstruction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DiagonalSigns
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SignBundles
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SplitClasses
import Mathlib.Topology.Instances.ZMod
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace Geo0702.Spin.SplitObstruction

open scoped BigOperators InnerProductSpace
open CliffordSpec DiagonalSignsSpec SpinCoverSpec
open TopologicalSpace
open DoubleObstruction.Spec
open CoverComplex.Spec
open P202Specs.SmallChainHomology (OpenCover)
open Specs.Geo0702.Core.PrincipalGluing (Cocycle)
open Specs.Geo0702.Core.Principal (PrincipalBundle)
open Specs.Geo0702.Spin.SplitObstruction (liftedSpinCover)

universe u

private theorem spinVal_injective {r : ℕ} : Function.Injective (@spinVal r) :=
  Units.val_injective.comp Subtype.val_injective

/-- The ordered Clifford lift of an even-weight vector of diagonal signs. -/
def diagonalLift {r : ℕ} (hr : 2 ≤ r) (a : SignVector r) (ha : EvenWeight a) : SpinGroup r :=
  (Spin.diagonalSignMonomial_mem_spin r hr a ha).choose

theorem diagonalLift_value {r : ℕ} (hr : 2 ≤ r) (a : SignVector r) (ha : EvenWeight a) :
    spinVal (diagonalLift hr a ha) = monomial a :=
  (Spin.diagonalSignMonomial_mem_spin r hr a ha).choose_spec

private theorem evenWeight_add {r : ℕ} {a b : SignVector r}
    (ha : EvenWeight a) (hb : EvenWeight b) : EvenWeight (a + b) := by
  change (∑ i, (a i + b i)) = 0
  rw [Finset.sum_add_distrib, ha, hb, add_zero]

theorem diagonalLift_matrix {r : ℕ} (hr : 2 ≤ r)
    {e : SpinActionSpec.SO r ≃* MatrixGroup.SO r} (he : IsFrameEquiv e)
    (a : SignVector r) (ha : EvenWeight a) :
    (frameCover hr e (diagonalLift hr a ha)).val =
      Matrix.diagonal (fun i => (-1 : ℝ) ^ (a i).val) := by
  classical
  change (e (SpinActionSpec.q r hr (diagonalLift hr a ha))).val = _
  rw [he]
  ext i j
  change ⟪axis r i, (SpinActionSpec.q r hr (diagonalLift hr a ha)).val (axis r j)⟫_ℝ = _
  have h := Spin.diagonalSignMonomial_action r hr a ha (diagonalLift hr a ha)
    (diagonalLift_value hr a ha) j
  simp only [EuclideanSpace.basisFun_apply] at h
  rw [show axis r j = EuclideanSpace.single j 1 from rfl, h, real_inner_smul_right]
  by_cases h : i = j
  · subst j
    simp [axis]
  · simp [axis, EuclideanSpace.inner_single_left, h]

open private frameCover_ker from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover

/-- The central kernel bit acts by the corresponding scalar sign in the Clifford model. -/
theorem centralSign_value {r : ℕ} (hr : 2 ≤ r)
    {e : SpinActionSpec.SO r ≃* MatrixGroup.SO r}
    (q : CentralDoubleCover (liftedSpinCover.{u} hr e)) (b : ZMod 2) :
    spinVal (q.sign (Multiplicative.ofAdd b)).down = ((-1 : ℝ) ^ b.val) • (1 : Cl r) := by
  have hker : liftedSpinCover hr e (q.sign (Multiplicative.ofAdd b)) = 1 := by
    have hmem : q.sign (Multiplicative.ofAdd b) ∈ q.sign.range := ⟨_, rfl⟩
    rw [q.range_sign] at hmem
    exact hmem
  have hb : b = 0 ∨ b = 1 := by
    fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hb with rfl | rfl
  · change spinVal (q.sign 1).down = _
    rw [map_one]
    norm_num
    rfl
  · have hdown := congrArg ULift.down hker
    change frameCover hr e (q.sign (Multiplicative.ofAdd 1)).down = 1 at hdown
    rcases (frameCover_ker hr e _).mp hdown with h | h
    · exfalso
      have heq : q.sign (Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
        ULift.down_injective (spinVal_injective h)
      rw [← q.sign.map_one] at heq
      have hbits := congrArg Multiplicative.toAdd (q.injective_sign heq)
      exact one_ne_zero hbits
    · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_smul, one_smul]
      exact h

theorem diagonalLift_mul {r : ℕ} (hr : 2 ≤ r)
    {e : SpinActionSpec.SO r ≃* MatrixGroup.SO r}
    (q : CentralDoubleCover (liftedSpinCover.{u} hr e))
    (a b : SignVector r) (ha : EvenWeight a) (hb : EvenWeight b) :
    (ULift.up (diagonalLift hr a ha) : ULift.{u} (SpinGroup r)) *
      ULift.up (diagonalLift hr b hb) =
      q.sign (Multiplicative.ofAdd (∑ i, ∑ j, if i < j then a i * b j else 0)) *
        ULift.up (diagonalLift hr (a + b) (evenWeight_add ha hb)) := by
  apply ULift.down_injective
  apply spinVal_injective
  change spinVal (diagonalLift hr a ha) * spinVal (diagonalLift hr b hb) =
    spinVal (q.sign _).down * spinVal (diagonalLift hr (a + b) (evenWeight_add ha hb))
  rw [diagonalLift_value, diagonalLift_value, diagonalLift_value,
    centralSign_value hr q, smul_mul_assoc, one_mul]
  exact Spin.diagonalSignMonomial_mul r hr a b ha hb

/-- A spanning family of mutually orthogonal unit vectors is a basis for
the original metric fiber. -/
def basisOfOrthonormalSpanning {r : ℕ} {V : Type u}
    [AddCommGroup V] [Module ℝ V] (g : LinearMap.BilinForm ℝ V) (b : Fin r → V)
    (ortho : ∀ i j, g (b i) (b j) = if i = j then 1 else 0)
    (spans : Submodule.span ℝ (Set.range b) = ⊤) :
    { e : Module.Basis (Fin r) ℝ V // ∀ i, e i = b i } := by
  have independent : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrArg (g (b i)) hc
    rw [map_sum, map_zero] at hi
    have hterm (j : Fin r) : g (b i) (c j • b j) = if i = j then c j else 0 := by
      rw [map_smul, ortho]
      split <;> simp_all
    simp only [hterm] at hi
    rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right hj.symm) (by simp)] at hi
    simpa using hi
  exact ⟨Module.Basis.mk independent spans.ge, Module.Basis.mk_apply _ _⟩

/-- Reversing only the first line frame suffices to give an ordered basis
the prescribed orientation. The multiplication uses units of the coefficient field. -/
theorem exists_oriented_line_basis {r : ℕ} (hr : 0 < r)
    {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin r) ℝ V) (o : Orientation ℝ V (Fin r)) :
    ∃ signs : Fin r → ℝˣ,
      (b.unitsSMul signs).orientation = o ∧
      (∀ i, signs i = 1 ∨ signs i = -1) ∧
      ∀ i, i ≠ ⟨0, hr⟩ → signs i = 1 := by
  classical
  rcases b.orientation_eq_or_eq_neg o with h | h
  · refine ⟨1, ?_, fun i => Or.inl rfl, fun i _ => rfl⟩
    simpa [b.orientation_unitsSMul] using h.symm
  · refine ⟨Function.update 1 ⟨0, hr⟩ (-1), ?_, ?_, ?_⟩
    · rw [b.orientation_neg_single, h]
    · intro i
      by_cases hi : i = (⟨0, hr⟩ : Fin r)
      · subst i
        exact Or.inr (Function.update_self ..)
      · exact Or.inl (Function.update_of_ne hi ..)
    · exact fun i hi => Function.update_of_ne hi ..

open private bitSign bitSign_add bit_cases from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DiagonalSigns

/-- A diagonal sign matrix in the special orthogonal group has even weight. -/
theorem evenWeight_of_diagonalSO {r : ℕ} (A : MatrixGroup.SO r) (a : SignVector r)
    (hA : A.val = Matrix.diagonal (fun i => (-1 : ℝ) ^ (a i).val)) :
    EvenWeight a := by
  have hprod (t : Finset (Fin r)) : bitSign (∑ i ∈ t, a i) = ∏ i ∈ t, bitSign (a i) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp [bitSign]
    | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, bitSign_add, ih]
  have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2
  rw [hA, Matrix.det_diagonal] at hdet
  have hsign : bitSign (∑ i, a i) = 1 := (hprod Finset.univ).trans hdet
  change (∑ i, a i) = 0
  rcases bit_cases (∑ i, a i) with h | h
  · exact h
  · rw [h] at hsign
    norm_num [bitSign, ZMod.val_one] at hsign

/-- Constant diagonal transitions on each double intersection lift to
ordered Clifford products, using inverse lifts on reversed indices. -/
def liftDiagonalTransitions {Y I : Type u} [TopologicalSpace Y]
    [LinearOrder I] {U : OpenCover (TopCat.of Y) I} {r : ℕ} (hr : 2 ≤ r)
    {e : SpinActionSpec.SO r ≃* MatrixGroup.SO r} (he : IsFrameEquiv e)
    (C : Cocycle (gluingCover U) (ULift.{u} (MatrixGroup.SO r)))
    (a : I → I → SignVector r) (even : ∀ i j, EvenWeight (a i j))
    (entry : ∀ i j, i < j → ∀ x, (C.g i j x).down.val =
      Matrix.diagonal (fun k => (-1 : ℝ) ^ (a i j k).val)) :
    LiftedTransitions C (liftedSpinCover.{u} hr e) := by
  let word (i j : I) : ULift.{u} (SpinGroup r) := ULift.up (diagonalLift hr (a i j) (even i j))
  let s (i j : I) := if i < j then word i j else if j < i then (word j i)⁻¹ else 1
  have forward (i j : I) (h : i < j) (x : ↥(U.sets i ∩ U.sets j)) :
      liftedSpinCover hr e (word i j) = C.g i j x := by
    apply ULift.down_injective
    apply Subtype.ext
    exact (diagonalLift_matrix hr he (a i j) (even i j)).trans (entry i j h x).symm
  refine ⟨fun i j => ⟨fun _ => s i j, continuous_const⟩, ?_, ?_, ?_⟩
  · intro i j x
    change liftedSpinCover hr e (s i j) = C.g i j x
    rcases lt_trichotomy i j with h | rfl | h
    · simpa only [s, ite_eq_left h] using forward i j h x
    · rcases x with ⟨x, hx⟩
      have hc := C.one i x hx.1
      have hx' : (⟨x, hx⟩ : ↥((gluingCover U).U i ∩ (gluingCover U).U i)) =
          ⟨x, hx.1, hx.1⟩ := Subtype.ext rfl
      change liftedSpinCover hr e (s i i) =
        C.g i i (⟨x, hx⟩ : ↥((gluingCover U).U i ∩ (gluingCover U).U i))
      rw [hx', hc]
      simp [s]
    · rw [show s i j = (word j i)⁻¹ by simp [s, h, h.not_gt], map_inv,
        forward j i h ⟨x.val, x.property.2, x.property.1⟩]
      have hc := C.mul j i j x.val x.property.2 x.property.1 x.property.2
      rw [C.one j x.val x.property.2] at hc
      exact (eq_inv_of_mul_eq_one_right hc).symm
  · intro i x hi
    change s i i = 1
    simp [s]
  · intro i j x hi hj
    change s j i = (s i j)⁻¹
    rcases lt_trichotomy i j with h | rfl | h <;> simp_all [s, lt_asymm]

theorem liftDiagonalTransitions_forward {Y I : Type u} [TopologicalSpace Y]
    [LinearOrder I] {U : OpenCover (TopCat.of Y) I} {r : ℕ} (hr : 2 ≤ r)
    {e : SpinActionSpec.SO r ≃* MatrixGroup.SO r} (he : IsFrameEquiv e)
    (C : Cocycle (gluingCover U) (ULift.{u} (MatrixGroup.SO r)))
    (a : I → I → SignVector r) (even : ∀ i j, EvenWeight (a i j))
    (entry : ∀ i j, i < j → ∀ x, (C.g i j x).down.val =
      Matrix.diagonal (fun k => (-1 : ℝ) ^ (a i j k).val))
    {i j : I} (h : i < j) (x : ↥(U.sets i ∩ U.sets j)) :
    (liftDiagonalTransitions hr he C a even entry).s i j x =
      ULift.up (diagonalLift hr (a i j) (even i j)) := by
  simp [liftDiagonalTransitions, h]

theorem diagonalSigns_add_on_triple {Y I : Type u} [TopologicalSpace Y]
    [LinearOrder I] {U : OpenCover (TopCat.of Y) I} {r : ℕ}
    (C : Cocycle (gluingCover U) (ULift.{u} (MatrixGroup.SO r)))
    (a : I → I → SignVector r)
    (entry : ∀ i j, i < j → ∀ x, (C.g i j x).down.val =
      Matrix.diagonal (fun k => (-1 : ℝ) ^ (a i j k).val))
    (t : Tuple I 2) (ht : (intersection (P := AbsolutePair (TopCat.of Y)) U t).Nonempty) :
    a (t 0) (t 1) + a (t 1) (t 2) = a (t 0) (t 2) := by
  obtain ⟨x, hx⟩ := ht
  have hm := Set.mem_iInter.mp hx
  have h := congrArg (fun g : ULift.{u} (MatrixGroup.SO r) => g.down.val)
    (C.mul (t 0) (t 1) (t 2) x (hm 0) (hm 1) (hm 2))
  change (C.g (t 0) (t 1) _).down.val * (C.g (t 1) (t 2) _).down.val =
    (C.g (t 0) (t 2) _).down.val at h
  rw [entry _ _ (t.strictMono (by decide : (0 : Fin 3) < 1)),
      entry _ _ (t.strictMono (by decide : (1 : Fin 3) < 2)),
      entry _ _ (t.strictMono (by decide : (0 : Fin 3) < 2)),
      Matrix.diagonal_mul_diagonal] at h
  funext i
  have hi := congrFun (congrFun h i) i
  simp only [Matrix.diagonal_apply_eq] at hi
  change bitSign (a (t 0) (t 1) i) * bitSign (a (t 1) (t 2) i) =
    bitSign (a (t 0) (t 2) i) at hi
  rw [← bitSign_add] at hi
  change a (t 0) (t 1) i + a (t 1) (t 2) i = a (t 0) (t 2) i
  have injective : Function.Injective bitSign := by
    intro a b hab
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
      norm_num [bitSign, ZMod.val_one] at *
  exact injective hi

/-- On every increasing overlap triple the spin defect is the sum of the
front and back products of the corresponding ordered line signs. -/
theorem defect_of_diagonalLifts {Y I : Type u} [TopologicalSpace Y]
    [LinearOrder I] {U : OpenCover (TopCat.of Y) I} {r : ℕ} (hr : 2 ≤ r)
    {e : SpinActionSpec.SO r ≃* MatrixGroup.SO r}
    (q : CentralDoubleCover (liftedSpinCover.{u} hr e))
    {C : Cocycle (gluingCover U) (ULift.{u} (MatrixGroup.SO r))}
    (L : LiftedTransitions C (liftedSpinCover.{u} hr e))
    (a : I → I → SignVector r) (even : ∀ i j, EvenWeight (a i j))
    (lifts : ∀ i j, i < j → ∀ x, L.s i j x = ULift.up (diagonalLift hr (a i j) (even i j)))
    (cocycle : ∀ (t : Tuple I 2), (intersection (P := AbsolutePair (TopCat.of Y)) U t).Nonempty →
      a (t 0) (t 1) + a (t 1) (t 2) = a (t 0) (t 2))
    {z : Cochain U 2} (hz : IsDefect q L z)
    (t : Tuple I 2) (ht : (intersection (P := AbsolutePair (TopCat.of Y)) U t).Nonempty) :
    z.val t = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      a (t 0) (t 1) i * a (t 1) (t 2) j := by
  classical
  obtain ⟨x, hx⟩ := ht
  have h := hz t ⟨x, hx⟩
  dsimp only at h
  rw [lifts _ _ (t.strictMono (by decide : (0 : Fin 3) < 1)),
      lifts _ _ (t.strictMono (by decide : (1 : Fin 3) < 2)),
      lifts _ _ (t.strictMono (by decide : (0 : Fin 3) < 2)),
      diagonalLift_mul hr q] at h
  have hsum : diagonalLift hr (a (t 0) (t 1) + a (t 1) (t 2))
      (evenWeight_add (even _ _) (even _ _)) =
      diagonalLift hr (a (t 0) (t 2)) (even _ _) := by
    apply spinVal_injective
    rw [diagonalLift_value, diagonalLift_value, cocycle t ⟨x, hx⟩]
  rw [hsum] at h
  have hs := congrArg (Multiplicative.toAdd : Multiplicative (ZMod 2) → ZMod 2)
    (q.injective_sign (mul_right_cancel h.symm))
  simp only [Finset.sum_filter]
  exact hs

/-- For a diagonal presentation, the singular obstruction is represented by
the nerve cochain evaluated by the ordered sum on nonempty triples. -/
theorem obstruction_represents_diagonal_defect {Y I P : Type u}
    [TopologicalSpace Y] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    [TopologicalSpace P] [LinearOrder I] {U : OpenCover (TopCat.of Y) I}
    {r : ℕ} (hr : 2 ≤ r) {e : SpinActionSpec.SO r ≃* MatrixGroup.SO r}
    (he : IsFrameEquiv e) (q : CentralDoubleCover (liftedSpinCover.{u} hr e))
    {B : PrincipalBundle (ULift.{u} (MatrixGroup.SO r)) Y P}
    (A : Presentation B U) (a : I → I → SignVector r) (even : ∀ i j, EvenWeight (a i j))
    (entry : ∀ i j, i < j → ∀ x, (A.transitions.g i j x).down.val =
      Matrix.diagonal (fun k => (-1 : ℝ) ^ (a i j k).val))
    {c : SingularClass Y} (hc : IsObstruction q B U c) :
    ∃ z : Cochain U 2, Represents z c ∧
      ∀ (t : Tuple I 2), (intersection (P := AbsolutePair (TopCat.of Y)) U t).Nonempty →
        z.val t = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          a (t 0) (t 1) i * a (t 1) (t 2) j := by
  classical
  let L := liftDiagonalTransitions hr he A.transitions a even entry
  obtain ⟨z, hz, _, hrep⟩ := (hc.2 A).2 L
  refine ⟨z, hrep, ?_⟩
  exact defect_of_diagonalLifts hr q L a even
    (fun _ _ h x => liftDiagonalTransitions_forward hr he A.transitions a even entry h x)
    (diagonalSigns_add_on_triple A.transitions a entry) hz

section CupComparison

open CategoryTheory HomologicalComplex ComplexShape
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.CupProduct (NaturalCohomologyRing)
open Augmentation.Spec CoverComparison.Spec
open private ordinaryClassIso from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison

local notation "R₂" => ZMod 2

variable {Y I : Type u} [TopologicalSpace Y] [LinearOrder I]
  {U : OpenCover (TopCat.of Y) I}
  {K : CoverGrid (P := AbsolutePair (TopCat.of Y)) U R₂}
  (B : Relative K) (N : NerveModel K)

private theorem represented_total_cycle [IsIso (emptyToAbsolute R₂ (TopCat.of Y))]
    {z : Cochain U 2} {c : SingularClass Y} (hc : Represents z c) :
    ∃ b : (Tot K).cycles 2,
      (Tot K).iCycles 2 b = N.comparison.f 2 ((N.coords 2).symm z) ∧
      (Tot K).homologyπ 2 b =
        (ordinaryClassIso K B (asIso (emptyToAbsolute R₂ (TopCat.of Y))) 2).hom (ULift.up c) := by
  obtain ⟨a, ha, hclass⟩ := hc K B N
  let n := (N.complex.extendCyclesIso embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).hom a
  refine ⟨cyclesMap N.comparison 2 n, ?_, ?_⟩
  · have hn : N.complex.iCycles 2 n = (N.coords 2).symm z := by
      rw [← ha, LinearEquiv.symm_apply_apply]
      exact congrArg (fun f => f a)
        (N.complex.extendCyclesIso_hom_iCycles embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl)
    exact (congrArg (fun f => f n) (cyclesMap_i N.comparison 2)).trans
      (congrArg (N.comparison.f 2) hn)
  · let e := embeddingUpNat
    let j := (2 : ℤ)
    let f := (e.extendFunctor _).map N.comparison
    letI : QuasiIso N.comparison := N.quasiIso
    letI : QuasiIso f := (quasiIso_extendMap_iff N.comparison e).2 N.quasiIso
    letI : IsIso (homologyMap f j) := (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
    let hK := ((Tot K).extendHomologyIso e (j := 2) (j' := j) rfl).hom
    let hN := (N.complex.extendHomologyIso e (j := 2) (j' := j) rfl).hom
    have hn := congrArg (fun g => g a)
      (N.complex.homologyπ_extendHomologyIso_hom e (j := 2) (j' := j) rfl)
    change hN ((Extend N.complex).homologyπ j a) = N.complex.homologyπ 2 n at hn
    have hnat := congrArg (fun g => g ((Extend N.complex).homologyπ j a))
      (extendHomologyIso_hom_naturality N.comparison e (j := 2) (j' := j) rfl)
    change hK (homologyMap f j ((Extend N.complex).homologyπ j a)) =
      homologyMap N.comparison 2 (hN ((Extend N.complex).homologyπ j a)) at hnat
    have hh := congrArg (homologyMap f j) hclass
    have hh' : homologyMap f j ((ordinaryToNerve B N j).hom (ULift.up c)) =
        (singularIso B j).hom ((lift.{0,u,u} R₂).map
          (homologyMap (asIso (emptyToAbsolute R₂ (TopCat.of Y))).inv j) (ULift.up c)) := by
      have h : (ordinaryToNerve B N j).hom ≫ homologyMap f j =
          (lift.{0,u,u} R₂).map
            (homologyMap (asIso (emptyToAbsolute R₂ (TopCat.of Y))).inv j) ≫
            (singularIso B j).hom := by
        let g := homologyMap (emptyToAbsolute R₂ (TopCat.of Y)) j
        let i := inv (homologyMap f j)
        have hi : i ≫ homologyMap f j = 𝟙 _ := IsIso.inv_hom_id _
        change ((lift.{0,u,u} R₂).map (inv g) ≫
          ((singularIso B j).hom ≫ i)) ≫ homologyMap f j = _
        have hi' : ((singularIso B j).hom ≫ i) ≫ homologyMap f j =
            (singularIso B j).hom :=
          (Category.assoc _ _ _).trans
            ((congrArg (fun k => (singularIso B j).hom ≫ k) hi).trans (Category.comp_id _))
        have h : inv g = homologyMap (asIso (emptyToAbsolute R₂ (TopCat.of Y))).inv j := by
          apply (cancel_mono g).mp
          simp [g]
        rw [h]
        exact (Category.assoc _ _ _).trans (congrArg (fun k =>
          (lift.{0,u,u} R₂).map (homologyMap (asIso (emptyToAbsolute R₂ (TopCat.of Y))).inv j) ≫ k) hi')
      exact congrArg (fun g => g (ULift.up c)) h
    rw [hh'] at hh
    rw [hn] at hnat
    exact (congrArg (fun g => g n) (homologyπ_naturality N.comparison (i := 2))).symm.trans
      (hnat.symm.trans (congrArg hK hh.symm))

open private d_on_coordinates
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison

/-- A local zero-cochain identifies the transition representative with the
singular one if its horizontal and vertical coboundaries are the two columns. -/
private theorem nerve_cycle_of_local_potential
    (v : N.complex.X 1) (b : (Tot K).cycles 1)
    (p : C R₂ (AbsolutePair (TopCat.of Y)) U 0 0)
    (hh : horizontal (P := AbsolutePair (TopCat.of Y)) R₂ U 0 0 p = nerveAugmentation R₂ U 1 (N.coords 1 v))
    (hv : summand K 0 1 (vertical (P := AbsolutePair (TopCat.of Y)) R₂ U 0 0 p) = (Tot K).iCycles 1 b) :
    ∃ d : (Tot K).cycles 1, (Tot K).iCycles 1 d = N.comparison.f 1 v ∧
      (Tot K).homologyπ 1 d = (Tot K).homologyπ 1 b := by
  let a := summand K 0 0 p
  let d := (Tot K).toCycles 0 1 a - b
  have hda : (Tot K).d 0 1 a = N.comparison.f 1 v + (Tot K).iCycles 1 b := by
    have h := d_on_coordinates K 0 0 0 rfl p
    change (Tot K).d 0 1 a =
      summand K 1 0 (horizontal (P := AbsolutePair (TopCat.of Y)) R₂ U 0 0 p) +
        (-1 : ℤ)^0 • summand K 0 1 (vertical (P := AbsolutePair (TopCat.of Y)) R₂ U 0 0 p) at h
    rw [h, hh, hv, pow_zero, one_zsmul, N.values]
  refine ⟨d, ?_, ?_⟩
  · have hi := congrArg (fun f => f a) ((Tot K).toCycles_i (i := 0) (j := 1))
    change (Tot K).iCycles 1 ((Tot K).toCycles 0 1 a) = _ at hi
    simp only [d, map_sub, hi, hda, add_sub_cancel_right]
  · have hzero := congrArg (fun f => f a) ((Tot K).toCycles_comp_homologyπ (i := 0) (j := 1))
    change (Tot K).homologyπ 1 ((Tot K).toCycles 0 1 a) = 0 at hzero
    simp only [d, map_sub, hzero, zero_sub]
    have hneg : ∀ x : (Tot K).homology 1, -x = x := by
      intro x
      rw [← neg_one_smul R₂, ZMod.neg_eq_self_mod_two, one_smul]
    exact hneg _

open private models_exist from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction

/-- Once the line classes are represented by their overlap cochains, the
ordered sum of their singular cups represents the diagonal defect. -/
private theorem sum_cups_of_defect {J : Type*} [Fintype J] [LinearOrder J]
    (hU : GoodCover U) (μ : NaturalCohomologyRing.{0,u} R₂)
    (x : J → Geo0702.Cohomology.Spec.Absolute R₂ (TopCat.of Y) 1)
    (a : I → I → J → R₂) {z : Cochain U 2} {c : SingularClass Y}
    (hc : Represents z c)
    (hdef : ∀ (t : Tuple I 2), (intersection (P := AbsolutePair (TopCat.of Y)) U t).Nonempty →
      z.val t = ∑ i : J, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        a (t 0) (t 1) i * a (t 1) (t 2) j)
    (hline : ∀ (K : CoverGrid (P := AbsolutePair (TopCat.of Y)) U R₂)
      (B : Relative K) (N : NerveModel K) [IsIso (emptyToAbsolute R₂ (TopCat.of Y))] (i : J),
      ∃ (v : N.complex.X 1) (b : (Tot K).cycles 1),
        (∀ t : Tuple I 1, (intersection (P := AbsolutePair (TopCat.of Y)) U t).Nonempty →
          (N.coords 1 v).val t = a (t 0) (t 1) i) ∧
        (Tot K).iCycles 1 b = N.comparison.f 1 v ∧
        (Tot K).homologyπ 1 b =
          (ordinaryClassIso K B (asIso (emptyToAbsolute R₂ (TopCat.of Y))) 1).hom
            (ULift.up (x i))) :
    c = ∑ i : J, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (μ.ring (TopCat.of Y)).product 1 1 (x i) (x j) := by
  classical
  obtain ⟨K, ⟨B⟩, ⟨N⟩⟩ := models_exist hU
  letI := CoverComparison.absoluteBridge R₂ (TopCat.of Y)
  let e := asIso (emptyToAbsolute R₂ (TopCat.of Y))
  let cmp := ordinaryClassIso K B e
  obtain ⟨T⟩ := CoverComparison.totalCup R₂ K K K (Or.inl (Set.Subset.rfl))
  obtain ⟨b, hb, hbc⟩ := represented_total_cycle B N hc
  choose v l hv hl hlc using hline K B N
  have h (i j : J) :
      ∃ (w : N.complex.X 2) (d : (Tot K).cycles 2),
        (∀ t : Tuple I 2, (intersection (P := AbsolutePair (TopCat.of Y)) U t).Nonempty →
          (N.coords 2 w).val t = a (t 0) (t 1) i * a (t 1) (t 2) j) ∧
        (Tot K).iCycles 2 d = N.comparison.f 2 w ∧
        (Tot K).homologyπ 2 d =
          (cmp 2).hom (ULift.up ((μ.ring (TopCat.of Y)).product 1 1 (x i) (x j))) := by
    obtain ⟨w, hw, hwt⟩ := CoverComparison.nerveProduct R₂ K N T 1 1 (v i) (v j)
    obtain ⟨d, hd, hdt⟩ := T.represents 1 1 (l i) (l j)
    refine ⟨w, d, ?_, ?_, ?_⟩
    · intro t ht
      have hf : (intersection (P := AbsolutePair (TopCat.of Y)) U (front (p := 1) (r := 1) t)).Nonempty := by
        obtain ⟨y, hy⟩ := ht
        exact ⟨y, Set.mem_iInter.mpr (fun k => Set.mem_iInter.mp hy
          ((Fin.castLEOrderEmb (by decide : 2 ≤ 3)) k))⟩
      have hg : (intersection (P := AbsolutePair (TopCat.of Y)) U (back (p := 1) (r := 1) t)).Nonempty := by
        obtain ⟨y, hy⟩ := ht
        exact ⟨y, Set.mem_iInter.mpr (fun k => Set.mem_iInter.mp hy ((Fin.natAddOrderEmb 1) k))⟩
      rw [hw, ite_eq_left ht, hv i _ hf, hv j _ hg]
      rfl
    · rw [hd, hl, hl, hwt]
    · rw [← hdt, hlc, hlc]
      exact (CoverComparison.ordinaryCup R₂ K B T μ e rfl 1 1 (x i) (x j)).symm
  choose w d hw hd hdc using h
  have hz : (N.coords 2).symm z =
      ∑ i : J, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j := by
    apply (N.coords 2).injective
    rw [LinearEquiv.apply_symm_apply, map_sum]
    simp only [map_sum]
    apply Subtype.ext
    funext t
    let ev : Cochain U 2 →ₗ[R₂] R₂ :=
      { toFun := fun v => v.val t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change z.val t = ev (∑ i : J, ∑ j ∈ Finset.univ.filter (fun j => i < j), N.coords 2 (w i j))
    simp only [map_sum]
    by_cases ht : (intersection (P := AbsolutePair (TopCat.of Y)) U t).Nonempty
    · simpa only [ev, LinearMap.coe_mk, AddHom.coe_mk, hw _ _ _ ht] using hdef t ht
    · rw [z.property t ht]
      have hzero (i j : J) := (N.coords 2 (w i j)).property t ht
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, hzero, Finset.sum_const_zero]
  have heqb : b = ∑ i : J, ∑ j ∈ Finset.univ.filter (fun j => i < j), d i j := by
    apply (ModuleCat.mono_iff_injective ((Tot K).iCycles 2)).mp inferInstance
    simp only [map_sum, hb, hd, hz]
  apply_fun (fun y : SingularClass Y => (ULift.up y : (lift.{0,u,u} R₂).obj _)) using ULift.up_injective
  apply (cmp 2).toLinearEquiv.injective
  change (cmp 2).hom (ULift.up c) = _
  rw [← hbc, heqb]
  simp only [map_sum, hdc]
  let F : SingularClass Y →+ (Tot K).homology 2 :=
    (cmp 2).toLinearEquiv.toLinearMap.toAddMonoidHom.comp
      { toFun := ULift.up, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change (∑ i : J, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    F ((μ.ring (TopCat.of Y)).product 1 1 (x i) (x j))) = F _
  simp only [map_sum]

end CupComparison

section LineComparison

open CategoryTheory HomologicalComplex ComplexShape
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open Augmentation.Spec CoverComparison.Spec
open Specs.Geo0702.Core.PrincipalGluing (Charts)
open Specs.Geo0702.Spin.Lines (Sign signBit chooseUnitVectors edgePath)
open Specs.Geo0702.Spin.OrientationClass (SignBundle w1 discrepancy)
open Specs.Geo0702.Spin.SignBundles (principalCover)
open private ordinaryClassIso compareCycles compareCycles_value compareCycles_class
  absoluteCycle_value from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison
open private horizontal_apply vertical_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex
open private cochain_value class_eq cocycleOf edge_face_vertex
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass

local notation "R₂" => ZMod 2

variable {Y I P : Type u} [TopologicalSpace Y] [TopologicalSpace P] [LinearOrder I]
  {U : OpenCover (TopCat.of Y) I}
  {K : CoverGrid (P := AbsolutePair (TopCat.of Y)) U R₂}
  (B : Relative K) (N : NerveModel K)

set_option maxHeartbeats 800000 in
/-- The comparison of transition signs with the endpoint discrepancy of the
same sign principal bundle. -/
private theorem sign_class_in_total [IsIso (emptyToAbsolute R₂ (TopCat.of Y))]
    {D : SignBundle Y P} (A : Charts (principalCover U) D)
    (g : Cocycle (principalCover U) (ULift.{u} Sign)) (hg : A.Realizes g)
    (a : I → I → R₂) (gauge : I → R₂)
    (ha : ∀ i j (x : ↥(U.sets i ∩ U.sets j)),
      a i j = signBit (g.g i j x).down + (gauge i - gauge j)) :
    ∃ (v : N.complex.X 1) (d : (Tot K).cycles 1),
      (∀ t : Tuple I 1, (intersection (P := AbsolutePair (TopCat.of Y)) U t).Nonempty →
        (N.coords 1 v).val t = a (t 0) (t 1)) ∧
      (Tot K).iCycles 1 d = N.comparison.f 1 v ∧
      (Tot K).homologyπ 1 d =
        (ordinaryClassIso K B (asIso (emptyToAbsolute R₂ (TopCat.of Y))) 1).hom
          (ULift.up (w1 D)) := by
  classical
  let X := TopCat.of Y
  let s := chooseUnitVectors D
  obtain ⟨p₀, ph₀, pv₀⟩ := Spin.SignBundles.transitionComparison A g hg s
  let p (i : I) (x : U.sets i) := p₀ i x + gauge i
  have ph (i j : I) (x : ↥(U.sets i ∩ U.sets j)) :
      a i j = p i ⟨x.val, x.property.1⟩ - p j ⟨x.val, x.property.2⟩ := by
    refine (ha i j x).trans ((congrArg (fun b => b + (gauge i - gauge j))
      (ph₀ i j ⟨x.val, x.property.1, x.property.2⟩)).trans ?_)
    simp only [p, sub_eq_add_neg, neg_add_rev, add_assoc, add_left_comm, add_comm]
    rfl
  have pv (i : I) (σ : Simplex X 1) (hσ : ∀ t, edgePath σ t ∈ U.sets i) :
      discrepancy D s σ = p i ⟨edgePath σ 1, hσ 1⟩ - p i ⟨edgePath σ 0, hσ 0⟩ := by
    rw [pv₀ i σ hσ]
    simp only [p, sub_eq_add_neg, neg_add_rev, add_assoc, add_left_comm, add_comm]
    abel
  let z : Cochain U 1 := ⟨fun t => if (intersection (P := AbsolutePair X) U t).Nonempty
      then a (t 0) (t 1) else 0, fun t ht => ite_eq_right ht⟩
  let v := (N.coords 1).symm z
  let e := asIso (emptyToAbsolute R₂ X)
  let O := ordinaryCochains R₂ R₂ X
  let x : O.cycles 1 := (O.sc 1).moduleCatCyclesIso.inv (cocycleOf D s)
  let x' := cyclesMap e.inv (1 : ℤ) x
  let b := compareCycles K B 1 (ULift.up x')
  have hx : O.homologyπ 1 x = w1 D := by
    rw [show w1 D = _ from class_eq D s, P202.UniversalCoefficientsCohomology.cycleClass_eq]
  have hxb : ∀ σ, relativeValue.{0,u,u} (P := AbsolutePair X) (n := 1)
      (ULift.up ((relativeCochains R₂ R₂ (AbsolutePair X)).iCycles 1 x')) σ =
      discrepancy D s σ := by
    intro σ
    refine (absoluteCycle_value.{0,u,u} e rfl 1 x σ).trans ?_
    have hi := congrArg (fun f => f (cocycleOf D s)) (O.sc 1).moduleCatCyclesIso_inv_iCycles
    change O.iCycles 1 x = Specs.Geo0702.Spin.OrientationClass.cochain D s at hi
    change Geo0702.Cohomology.Spec.simplexValue X 1 (O.iCycles 1 x) σ = _
    rw [hi]
    exact cochain_value D s σ
  let vertex (σ : Simplex X 0) : Y := simplexEquiv X 0 σ (Convexity.StdSimplex.single 0)
  let vertexMem {k : ℕ} (t : Tuple I k)
      (σ : LocalSimplex (AbsolutePair X) (intersection (P := AbsolutePair X) U t) 0)
      (j : Fin (k+1)) : vertex σ.val ∈ U.sets (t j) :=
    Set.mem_iInter.mp (σ.property ⟨_, rfl⟩) j
  let q : C R₂ (AbsolutePair X) U 0 0 := fun t =>
    ⟨fun σ => p (t 0) ⟨vertex σ.val, vertexMem t σ 0⟩, fun σ h =>
      False.elim (h ⟨Convexity.StdSimplex.single 0, rfl⟩)⟩
  have hq : horizontal (P := AbsolutePair X) R₂ U 0 0 q = nerveAugmentation R₂ U 1 (N.coords 1 v) := by
    funext t
    apply Subtype.ext
    funext σ
    rw [horizontal_apply, Fin.sum_univ_two]
    change (1 : R₂) * p (t 1) ⟨vertex σ.val, _⟩ +
      (-1 : R₂) * p (t 0) ⟨vertex σ.val, _⟩ = (N.coords 1 v).val t
    have ht : (intersection (P := AbsolutePair X) U t).Nonempty :=
      ⟨vertex σ.val, σ.property ⟨Convexity.StdSimplex.single 0, rfl⟩⟩
    rw [show N.coords 1 v = z from (N.coords 1).apply_symm_apply z]
    change _ = (if _ then _ else _)
    rw [ite_eq_left ht, ph _ _ ⟨vertex σ.val, vertexMem t σ 0, vertexMem t σ 1⟩]
    simp only [one_mul, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    exact add_comm _ _
  have hvq : summand K 0 1 (vertical (P := AbsolutePair X) R₂ U 0 0 q) = (Tot K).iCycles 1 b := by
    apply Eq.trans _ (compareCycles_value K B 1 x').symm
    obtain ⟨r, hr, hr'⟩ := B.values 1
      (ULift.up ((relativeCochains R₂ R₂ (AbsolutePair X)).iCycles 1 x'))
    apply Eq.trans _ hr'.symm
    suffices vertical (P := AbsolutePair X) R₂ U 0 0 q = r by rw [this]; rfl
    funext t
    apply Subtype.ext
    funext σ
    have hrσ : (r t).val σ = discrepancy D s σ := (hr t σ).trans (hxb σ.val)
    rw [vertical_apply, hrσ, Fin.sum_univ_two]
    have hs (s : unitInterval) : edgePath σ.val s ∈ U.sets (t 0) :=
      Set.mem_iInter.mp (σ.property ⟨_, rfl⟩) 0
    change (1 : R₂) * p (t 0) ⟨vertex (face 0 σ.val), _⟩ +
      (-1 : R₂) * p (t 0) ⟨vertex (face 1 σ.val), _⟩ = _
    have h0 : vertex (face 0 σ.val) = edgePath σ.val 1 := by
      simpa [vertex] using edge_face_vertex σ.val 0
    have h1 : vertex (face 1 σ.val) = edgePath σ.val 0 := by
      simpa [vertex] using edge_face_vertex σ.val 1
    rw [show (⟨vertex (face 0 σ.val), _⟩ : U.sets (t 0)) =
        ⟨edgePath σ.val 1, hs 1⟩ from Subtype.ext h0,
      show (⟨vertex (face 1 σ.val), _⟩ : U.sets (t 0)) =
        ⟨edgePath σ.val 0, hs 0⟩ from Subtype.ext h1, pv _ _ hs]
    simp only [one_mul, neg_one_mul, sub_eq_add_neg]
  obtain ⟨d, hd, hdc⟩ := nerve_cycle_of_local_potential N v b q hq hvq
  refine ⟨v, d, fun t ht => ?_, hd, ?_⟩
  · rw [show N.coords 1 v = z from (N.coords 1).apply_symm_apply z]
    exact ite_eq_left ht
  · rw [hdc, compareCycles_class]
    have h := congrArg (fun f => f x) (homologyπ_naturality e.inv (i := (1 : ℤ)))
    change homologyMap e.inv 1 (O.homologyπ 1 x) =
      (relativeCochains R₂ R₂ (AbsolutePair X)).homologyπ 1 x' at h
    calc
      _ = ((singularIso B (1 : ℤ)).hom ≫
          ((Tot K).extendHomologyIso embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).hom)
          (ULift.up (homologyMap e.inv 1 (O.homologyπ 1 x))) :=
        congrArg (fun z => ((singularIso B (1 : ℤ)).hom ≫
          ((Tot K).extendHomologyIso embeddingUpNat (j := 1) (j' := (1 : ℤ)) rfl).hom)
          (ULift.up z)) h.symm
      _ = _ := by rw [hx]; rfl

end LineComparison

section LineEvaluation

open Bundle Set
open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.SplitClasses (LineSplitting)
open Specs.Geo0702.Spin.Lines
  (Sign frameCore liftTransitions FramePrincipalType FramePrincipalFormula)
open private continuous_antipodal from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization
open private frameCoord frameCoord_change from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass
open private liftedSignDiscrete sign_cases from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines

universe v s

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m+1)) E)]
  {B : MetricBundle m ι E} {κ : Type s} (S : LineSplitting B κ)
  (a : Fin (m+1))

private abbrev SplitLineFrames :=
  (frameCore (liftTransitions (S.line a))).TotalSpace

/-- Evaluation of a point in the sign principal bundle as a unit vector
in the corresponding summand of the original bundle. -/
private def evalLineFrame (p : SplitLineFrames S a) : E p.proj :=
  let W := frameCore (liftTransitions (S.line a))
  let j := W.indexAt p.proj
  ((frameCoord (S.line a) j p).down : ℝ) •
    S.frame a j ⟨p.proj, W.mem_baseSet_at p.proj⟩

private theorem evalLineFrame_in_chart (p : SplitLineFrames S a)
    (i : κ) (hi : p.proj ∈ (S.line a).baseSet i) :
    evalLineFrame S a p =
      ((frameCoord (S.line a) i p).down : ℝ) • S.frame a i ⟨p.proj, hi⟩ := by
  let W := frameCore (liftTransitions (S.line a))
  let j := W.indexAt p.proj
  have hj : p.proj ∈ (S.line a).baseSet j := W.mem_baseSet_at p.proj
  have hc := congrArg (fun h : ULift.{u} Sign => (h.down : ℝ))
    (frameCoord_change (S.line a) i j p hi hj)
  change ((S.line a).g i j p.proj : ℝ) * ((frameCoord (S.line a) j p).down : ℝ) =
    ((frameCoord (S.line a) i p).down : ℝ) at hc
  change ((frameCoord (S.line a) j p).down : ℝ) • S.frame a j ⟨p.proj, hj⟩ = _
  rw [S.change_frame a i j _ hi hj, smul_smul, mul_comm, hc]

private theorem continuous_evalLineFrame :
    letI := (frameCore (liftTransitions (S.line a))).toTopologicalSpace
    Continuous (fun p : SplitLineFrames S a =>
      (TotalSpace.mk p.proj (evalLineFrame S a p) : TotalSpace (Euclidean (m+1)) E)) := by
  let W := frameCore (liftTransitions (S.line a))
  letI := W.toTopologicalSpace
  letI : DiscreteTopology (ULift.{u} Sign) := liftedSignDiscrete
  let f (p : SplitLineFrames S a) : TotalSpace (Euclidean (m+1)) E :=
    ⟨p.proj, evalLineFrame S a p⟩
  change Continuous f
  rw [continuous_iff_continuousAt]
  intro p
  let i := W.indexAt p.proj
  let V := (W.localTriv i).source
  have hp : p ∈ V := (W.localTriv i).mem_source.mpr (W.mem_baseSet_at p.proj)
  have hV := (W.localTriv i).open_source
  apply ContinuousOn.continuousAt (s := V) _ (hV.mem_nhds hp)
  rw [continuousOn_iff_continuous_domRestrict]
  let z (q : V) : ULift.{u} Sign := frameCoord (S.line a) i q.val
  have hz : Continuous z := ((W.localTriv i).continuousOn.comp_continuous
    continuous_subtype_val (fun q : V => q.property)).snd
  rw [continuous_iff_continuousAt]
  intro q
  have hzq : ∀ᶠ r in nhds q, z r = z q := by
    change z ⁻¹' {z q} ∈ nhds q
    exact hz.continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds
        (Set.mem_singleton (z q)))
  let j (r : V) : (S.line a).baseSet i :=
    ⟨r.val.proj, (W.localTriv i).mem_source.mp r.property⟩
  have hj : Continuous j := (W.continuous_proj.comp continuous_subtype_val).subtype_mk _
  rcases sign_cases (z q).down with h | h
  · apply ((S.continuous_frame a i).comp hj).continuousAt.congr_of_eventuallyEq
    filter_upwards [hzq] with r hr
    symm
    change (TotalSpace.mk r.val.proj (S.frame a i (j r)) :
      TotalSpace (Euclidean (m+1)) E) = f r.val
    unfold f
    rw [evalLineFrame_in_chart S a r.val i (j r).property,
      ← show z r = frameCoord (S.line a) i r.val from rfl, hr, h]
    simp [j]
  · have hcont : Continuous (fun r : V => (TotalSpace.mk r.val.proj
          (-S.frame a i (j r)) : TotalSpace (Euclidean (m+1)) E)) := by
      let unit (r : V) : B.UnitVectors :=
        ⟨⟨r.val.proj, S.frame a i (j r)⟩, S.unit a i (j r)⟩
      have hu : Continuous unit := ((S.continuous_frame a i).comp hj).subtype_mk _
      exact continuous_subtype_val.comp ((continuous_antipodal B).comp hu)
    apply hcont.continuousAt.congr_of_eventuallyEq
    filter_upwards [hzq] with r hr
    symm
    change (TotalSpace.mk r.val.proj (-S.frame a i (j r)) :
      TotalSpace (Euclidean (m+1)) E) = f r.val
    unfold f
    rw [evalLineFrame_in_chart S a r.val i (j r).property,
      ← show z r = frameCoord (S.line a) i r.val from rfl, hr, h]
    simp [j]

end LineEvaluation

section SplitFrameBasis

universe v s

open Bundle Set
open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.SplitClasses (LineSplitting)
open Specs.Geo0702.Spin.Lines
  (Sign frameCore liftTransitions FramePrincipalType FramePrincipalFormula)
open private frameCoord frameCoord_change from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass
open private sign_cases from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m+1)) E)]
  {B : MetricBundle m ι E} {κ : Type s} (S : LineSplitting B κ)

private theorem evalLineFrame_mul (a : Fin (m+1)) (p : SplitLineFrames S a)
    (h : ULift.{u} Sign) :
    evalLineFrame S a (⟨p.proj, (show ULift.{u} Sign from p.2) * h⟩ : SplitLineFrames S a) =
      (h.down : ℝ) • evalLineFrame S a p := by
  let W := frameCore (liftTransitions (S.line a))
  let j := W.indexAt p.proj
  have hj : p.proj ∈ (S.line a).baseSet j := W.mem_baseSet_at p.proj
  let p' : SplitLineFrames S a := ⟨p.proj, (show ULift.{u} Sign from p.2) * h⟩
  change evalLineFrame S a p' = _
  rw [evalLineFrame_in_chart S a p' j hj, evalLineFrame_in_chart S a p j hj]
  change (((S.line a).g j j p.proj : ℝ) * (((show ULift.{u} Sign from p.2).down : ℝ) * (h.down : ℝ))) •
      S.frame a j ⟨p.proj, hj⟩ = _
  rw [smul_smul]
  change _ = ((h.down : ℝ) * (((S.line a).g j j p.proj : ℝ) * ((show ULift.{u} Sign from p.2).down : ℝ))) • _
  congr 1
  ring

/-- Unit frame choices from the line covers give an orthonormal basis
of the original fiber. -/
private def evaluatedSplitBasis (y : Y) (p : ∀ a, SplitLineFrames S a)
    (hp : ∀ a, (p a).proj = y) :
    {b : Module.Basis (Fin (m+1)) ℝ (E y) //
      (∀ a, b a = cast (congrArg E (hp a)) (evalLineFrame S a (p a))) ∧
      (∀ i j, B.metric y (b i) (b j) = if i = j then 1 else 0)} := by
  classical
  let W (a : Fin (m+1)) := frameCore (liftTransitions (S.line a))
  let j (a : Fin (m+1)) := (W a).indexAt y
  have hj (a : Fin (m+1)) : y ∈ (S.line a).baseSet (j a) := (W a).mem_baseSet_at y
  let b (a : Fin (m+1)) := cast (congrArg E (hp a)) (evalLineFrame S a (p a))
  let f (a : Fin (m+1)) := S.frame a (j a) ⟨y, hj a⟩
  let c (a : Fin (m+1)) := ((frameCoord (S.line a) (j a) (p a)).down : ℝ)
  have hb (a : Fin (m+1)) : b a = c a • f a := by
    have htransport (p : SplitLineFrames S a) (y : Y) (e : p.proj = y)
        (k : κ) (hk : y ∈ (S.line a).baseSet k) :
        cast (congrArg E e) (evalLineFrame S a p) =
          ((frameCoord (S.line a) k p).down : ℝ) • S.frame a k ⟨y, hk⟩ := by
      subst y
      exact evalLineFrame_in_chart S a p k hk
    exact htransport (p a) y (hp a) (j a) (hj a)
  have hc (a : Fin (m+1)) : c a = 1 ∨ c a = -1 := by
    rcases sign_cases (frameCoord (S.line a) (j a) (p a)).down with h | h
    · left
      rw [show c a = ((frameCoord (S.line a) (j a) (p a)).down : ℝ) from rfl, h]
      rfl
    · right
      rw [show c a = ((frameCoord (S.line a) (j a) (p a)).down : ℝ) from rfl, h]
      rfl
  have ho (i j' : Fin (m+1)) : B.metric y (b i) (b j') = if i = j' then 1 else 0 := by
    classical
    rw [hb, hb, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    by_cases hij : i = j'
    · subst j'
      rw [ite_eq_left rfl, show B.metric y (f i) (f i) = 1 from S.unit i (j i) ⟨y, hj i⟩]
      rcases hc i with h | h <;> rw [h] <;> norm_num
    · rw [ite_eq_right hij, show B.metric y (f i) (f j') = 0 from
        S.orthogonal i j' hij (j i) (j j') y (hj i) (hj j')]
      simp
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
    rw [← S.spans y j hj]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro w ⟨a, rfl⟩
      rw [hb]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro w ⟨a, rfl⟩
      change f a ∈ Submodule.span ℝ (Set.range b)
      have hm : b a ∈ Submodule.span ℝ (Set.range b) := Submodule.subset_span ⟨a, rfl⟩
      rcases hc a with h | h
      · simpa only [hb, h, one_smul] using hm
      · rw [hb, h, neg_one_smul] at hm
        simpa only [neg_neg] using Submodule.neg_mem _ hm
  obtain ⟨b', hb'⟩ := basisOfOrthonormalSpanning (B.metric y) b ho hspan
  exact ⟨b', hb', fun i j => by rw [hb', hb', ho]⟩

end SplitFrameBasis

section OrientFrames

universe v

open Bundle Set
open scoped Matrix
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.LieBracketData
open Geo0702.FrameData
open Specs.Geo0702.Core.Frames (FramePrincipal)
open Specs.Geo0702.Core.Principal (PrincipalChart)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open private frameHomeomorph frameOfBasis frameOfBasis_basis sectionFrame sectionFrame_eval
  transitionMatrix transitionMatrix_entry transitionMatrix_eval transitionMatrix_mem_special
  sameBaseFrame sameBaseFrame_apply frame_ext from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private continuous_sameFibrePairing from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre

variable {Y : Type u} [TopologicalSpace Y] {n m : ℕ} {a : ModelKind}
  {M : SmoothManifold n a Y} {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [TopologicalSpace (TotalSpace (Euclidean (m+1)) E)]
  {V : SmoothVectorBundle M (m+1) ι E} {g : SmoothFiberMetric V}

private theorem orientation_bit_continuous
    (o : BundleOrientation V) {A : Type*} [TopologicalSpace A] (f : A → Y)
    (hf : Continuous f) (b : ∀ x, Module.Basis (Fin (m+1)) ℝ (E (f x)))
    (hb : ∀ j, Continuous (fun x => (TotalSpace.mk (f x) (b x j) :
      TotalSpace (Euclidean (m+1)) E))) :
    Continuous (fun x => @ite (ZMod 2) ((b x).orientation = o.fiber (f x))
      (Classical.propDecidable _) 0 1) := by
  classical
  let ε (x : A) : ZMod 2 := if (b x).orientation = o.fiber (f x) then 0 else 1
  change Continuous ε
  apply continuous_of_cover_nhds
    (s := fun u : {U : Set Y // ∃ hU : IsOpen U, ∃ l : LocalFrame V U hU,
        ∀ y : U, (l.basis y).orientation = o.fiber y.val} => f ⁻¹' u.val)
  · intro x
    obtain ⟨U, hU, hUx, l, hl⟩ := o.local_positive (f x)
    exact ⟨⟨U, hU, l, hl⟩, (hU.preimage hf).mem_nhds hUx⟩
  · rintro ⟨U, hU, l, hl⟩
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    let T := f ⁻¹' U
    let D (x : T) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
      fun i j => (l.basis ⟨f x.val, x.property⟩).repr (b x.val j) i
    have hD : Continuous D := by
      apply continuous_matrix
      intro i j
      let y (x : T) : {z : TotalSpace (Euclidean (m+1)) E // z.proj ∈ U} :=
        ⟨⟨f x.val, b x.val j⟩, x.property⟩
      have hy : Continuous y := ((hb j).comp continuous_subtype_val).subtype_mk _
      exact (continuous_apply i).comp ((frameHomeomorph l).symm.continuous.snd.comp hy)
    have hd : Continuous (fun x : T => (D x).det) := continuous_id.matrix_det.comp hD
    have ho (x : T) : (b x.val).orientation = o.fiber (f x.val) ↔ 0 < (D x).det := by
      rw [← hl ⟨f x.val, x.property⟩, eq_comm, Module.Basis.orientation_eq_iff_det_pos]
      rfl
    intro x
    by_cases hx : 0 < (D x).det
    · apply (continuousAt_const (x := x) (y := (0 : ZMod 2))).congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.tendsto.eventually (lt_mem_nhds hx)] with y hy
      exact ite_eq_left ((ho y).2 hy)
    · have hn : (D x).det ≠ 0 := by
        change (l.basis ⟨f x.val, x.property⟩).det (b x.val) ≠ 0
        exact ((l.basis ⟨f x.val, x.property⟩).isUnit_det (b x.val)).ne_zero
      have hx' : (D x).det < 0 := lt_of_le_of_ne (le_of_not_gt hx) hn
      apply (continuousAt_const (x := x) (y := (1 : ZMod 2))).congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.tendsto.eventually (gt_mem_nhds hx')] with y hy
      exact ite_eq_right (fun h => hy.not_gt ((ho y).1 h))

private theorem continuous_positive_frame
    (o : BundleOrientation V)
    {L : SmoothManifold (MatrixGroup.dim (m+1)) .euclidean (ULift.{u} (MatrixGroup.SO (m+1)))}
    {H : LieGroupStructure L}
    (F : FramePrincipal (fun h : (ULift.{u} (MatrixGroup.SO (m+1))) => (h.down : MatrixGroup.Mat (m+1)))
      g (IsPositiveFrame o) L H)
    (B : MetricBundle.UnderlyingMetricBundle V g)
    {A : Type*} [TopologicalSpace A] (f : A → Y) (hf : Continuous f)
    (e : ∀ x, MetricFrame (r := m+1) (g.form (f x)))
    (he : ∀ j, Continuous (fun x => (TotalSpace.mk (f x) ((e x).val (Pi.single j 1)) :
      TotalSpace (Euclidean (m+1)) E)))
    (hp : ∀ x, IsPositiveFrame o ⟨f x, e x⟩) :
    letI := F.topology
    Continuous (fun x : A => (⟨⟨f x, e x⟩, hp x⟩ : {q // IsPositiveFrame o q})) := by
  letI := F.topology
  let p (x : A) : {q // IsPositiveFrame o q} := ⟨⟨f x, e x⟩, hp x⟩
  change Continuous p
  apply continuous_of_cover_nhds
    (s := fun c : ↥F.bundle.charts => f ⁻¹' c.val.baseSet)
  · intro x
    obtain ⟨c, hc, hx⟩ := F.bundle.covers (f x)
    exact ⟨⟨c, hc⟩, (c.isOpen_baseSet.preimage hf).mem_nhds hx⟩
  · rintro ⟨c, hc⟩
    rw [continuousOn_iff_continuous_domRestrict]
    obtain ⟨l, hl⟩ := F.local_frames c hc
    let T := f ⁻¹' c.baseSet
    let y (x : T) : c.baseSet := ⟨f x.val, x.property⟩
    let k (x : T) := sectionFrame F c (y x)
    have ky : Continuous y := (hf.comp continuous_subtype_val).subtype_mk _
    have hk (i : Fin (m+1)) : Continuous (fun x : T =>
        (TotalSpace.mk (f x.val) ((k x).val (Pi.single i 1)) :
          TotalSpace (Euclidean (m+1)) E)) := by
      have h := continuous_subtype_val.comp
        ((frameHomeomorph l).continuous.comp (ky.prodMk
          (continuous_const : Continuous (fun _ : T => (Pi.single i 1 : Euclidean (m+1))))))
      apply h.congr
      intro x
      change (TotalSpace.mk (f x.val) ((l.basis (y x)).equivFun.symm (Pi.single i 1)) :
        TotalSpace (Euclidean (m+1)) E) = _
      rw [sectionFrame_eval F c l hl]
    have hko (x : T) : (frameBasis (k x).val).orientation = o.fiber (f x.val) := by
      have hp' (p : FrameTotal g) (y : Y) (h : p.1 = y) (hp : IsPositiveFrame o p) :
          (frameBasis (sameBaseFrame p y h).val).orientation = o.fiber y := by
        subst y
        exact hp
      exact hp' _ _ _ (c.section (y x)).property
    let mat (x : T) := transitionMatrix (k x) (e x.val)
    have hm : Continuous mat := by
      apply continuous_matrix
      intro i j
      have hx := continuous_sameFibrePairing B.val
        (fun x : T => (TotalSpace.mk (f x.val) ((e x.val).val (Pi.single j 1)) :
          TotalSpace (Euclidean (m+1)) E))
        (fun x => (k x).val (Pi.single i 1)) ((he j).comp continuous_subtype_val) (hk i)
      apply hx.congr
      intro x
      rw [show B.val.metric = g.form from B.property.2]
      exact (transitionMatrix_entry (k x) (e x.val) i j).symm
    let h (x : T) : (ULift.{u} (MatrixGroup.SO (m+1))) := ULift.up ⟨mat x, transitionMatrix_mem_special _ _
      ((hko x).trans (hp x.val).symm)⟩
    have hh : Continuous h := Homeomorph.ulift.symm.continuous.comp (hm.subtype_mk _)
    have hsec : Continuous (fun x : T => c.section (y x)) :=
      (Geo0702.continuous_chartSection c).comp ky
    have hact := F.bundle.continuous_action.comp (hsec.prodMk hh)
    refine hact.congr fun x => ?_
    apply Subtype.ext
    have hb : (F.bundle.action.act (c.section (y x)) (h x)).val.1 = f x.val :=
      (F.projection _).symm.trans ((F.bundle.proj_act _ _).trans (c.section_proj _))
    apply frame_ext hb
    intro z
    have ha := F.action (c.section (y x)) (h x) z
    have hcast : HEq ((F.bundle.action.act (c.section (y x)) (h x)).val.2.val z)
        ((c.section (y x)).val.2.val (mat x *ᵥ z)) :=
      (cast_heq _ _).symm.trans (heq_of_eq ha)
    refine hcast.trans ?_
    have hx := (F.projection (c.section (y x))).symm.trans (c.section_proj (y x))
    exact ((sameBaseFrame_apply _ _ hx _).symm.trans
      (heq_of_eq (transitionMatrix_eval (k x) (e x.val) z)))

end OrientFrames

section Assembly

open Bundle Set CategoryTheory
open scoped Matrix
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.LieBracketData
open Geo0702.FrameData
open Specs.Geo0702.Core.Frames (FramePrincipal)
open Specs.Geo0702.Core.Principal (PrincipalChart)
open Specs.Geo0702.Core.PrincipalGluing (Charts withCharts prescribedCharts)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.SplitClasses (LineSplitting)
open Specs.Geo0702.Spin.Lines
  (Sign signBit frameCore liftTransitions FramePrincipalType FramePrincipalFormula chooseUnitVectors UnitVectorChoice)
open Specs.Geo0702.Spin.OrientationClass (w1)
open Specs.Geo0702.Spin.SignBundles (principalCover)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open P202Specs.CupProduct (NaturalCohomologyRing)
open Augmentation.Spec (GoodCover)
open private ordinaryClassIso from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison

universe v s

variable {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
  {n m : ℕ} {a : ModelKind} {M : SmoothManifold n a Y} {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [TopologicalSpace (TotalSpace (Euclidean (m+1)) E)]
  {V : SmoothVectorBundle M (m+1) ι E} (g : SmoothFiberMetric V)
  (B : MetricBundle.UnderlyingMetricBundle V g) {κ : Type s} (S : LineSplitting B.val κ)
  (D : ∀ k, FramePrincipalType (liftTransitions (S.line k))) (o : BundleOrientation V)
  {L : SmoothManifold (MatrixGroup.dim (m+1)) .euclidean (ULift.{u} (MatrixGroup.SO (m+1)))}
  {H : LieGroupStructure L}
  (F : FramePrincipal (fun h : ULift.{u} (MatrixGroup.SO (m+1)) =>
    (h.down : MatrixGroup.Mat (m+1))) g (IsPositiveFrame o) L H)
  {I : Type u} [LinearOrder I] (U : OpenCover (TopCat.of Y) I)

private theorem w1_withCharts {P : Type u} [TopologicalSpace P]
    (D : PrincipalBundle (ULift.{u} Sign) Y P)
    (c : I → PrincipalChart D.proj D.action) (hc : ∀ i, (c i).baseSet = U.sets i) :
    w1 (withCharts D (principalCover U) c hc) = w1 D := by
  let D' := withCharts D (principalCover U) c hc
  let s' := chooseUnitVectors D'
  let s : UnitVectorChoice D := ⟨s'.vector, s'.over⟩
  exact Spin.OrientationClass.choiceIndependent D s

/-- The line charts describe the given sign bundles. The diagonal presentation
uses their sections with a constant choice of sign on each cover member. -/
private structure SplitFramePresentation : Type u where
  frame : letI := F.topology; Presentation F.bundle.toPrincipalBundle U
  lineChart : ∀ k, I → PrincipalChart (D k).proj (D k).action
  lineChart_base : ∀ k i, (lineChart k i).baseSet = U.sets i
  lineTransitions : Fin (m+1) → Cocycle (principalCover U) (ULift.{u} Sign)
  realizes : ∀ k, (prescribedCharts (D k) (principalCover U)
    (lineChart k) (lineChart_base k)).Realizes (lineTransitions k)
  signs : I → I → SignVector (m+1)
  gauges : I → SignVector (m+1)
  sign_eq : ∀ k i j (x : ↥(U.sets i ∩ U.sets j)),
    signs i j k = signBit ((lineTransitions k).g i j x).down + (gauges i k - gauges j k)
  entry : letI := F.topology; ∀ i j, i < j → ∀ x, (frame.transitions.g i j x).down.val =
    Matrix.diagonal (fun k => (-1 : ℝ) ^ (signs i j k).val)
  even : ∀ i j, EvenWeight (signs i j)

/-- The comparison argument for sections of the oriented frame bundle
whose transitions are computed from the actual summand sign bundles. -/
private theorem obstruction_of_splitFramePresentation
    (hD : ∀ k, FramePrincipalFormula (liftTransitions (S.line k)) (D k))
    (hr : 2 ≤ m+1) {e : SpinActionSpec.SO (m+1) ≃* MatrixGroup.SO (m+1)}
    (he : IsFrameEquiv e) (q : CentralDoubleCover (liftedSpinCover.{u} hr e)) (hU : GoodCover U)
    (μ : NaturalCohomologyRing.{0,u} (ZMod 2)) (c : SingularClass Y)
    (P : SplitFramePresentation g B S D o F U) :
    letI := F.topology
    IsObstruction q F.bundle.toPrincipalBundle U c →
      c = (∑ i : Fin (m+1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (μ.ring (TopCat.of Y)).product 1 1 (w1 (D i)) (w1 (D j))) ∧
      c = w B.val 2 (by decide) hr := by
  letI := F.topology
  intro hc
  obtain ⟨z, hz, hdef⟩ := obstruction_represents_diagonal_defect hr he q P.frame
    P.signs P.even P.entry hc
  have heq := sum_cups_of_defect hU μ (fun i => w1 (D i)) P.signs hz hdef
    (fun K R N _ i => by
      have h := sign_class_in_total R N
        (prescribedCharts (D i) (principalCover U) (P.lineChart i) (P.lineChart_base i))
        (P.lineTransitions i) (P.realizes i) (fun j k => P.signs j k i)
        (fun j => P.gauges j i) (P.sign_eq i)
      obtain ⟨v, d, hcoords, hcycle, hclass⟩ := h
      refine ⟨v, d, hcoords, hcycle, hclass.trans ?_⟩
      exact congrArg (fun c : Geo0702.Cohomology.Spec.Absolute (ZMod 2) (TopCat.of Y) 1 =>
        (ordinaryClassIso K R (CategoryTheory.asIso
          (CoverComparison.Spec.emptyToAbsolute (ZMod 2) (TopCat.of Y))) 1).hom (ULift.up c))
        (w1_withCharts U (D i) (P.lineChart i) (P.lineChart_base i)))
  have hw := Spin.SplitClasses.splitSecondClass.{u,v,s,u} B.val S D hD U hU μ hr
  exact ⟨heq, heq.trans hw.symm⟩

open private point_act point_transition continuous_point from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private contractible_member from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SignBundles
open private presentation_of_sections from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction
open private frameOfBasis frameOfBasis_basis from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

private def realSign (b : ZMod 2) : Sign := if b = 0 then 1 else -1

private theorem realSign_value (b : ZMod 2) : (realSign b : ℝ) = (-1 : ℝ)^b.val := by
  rcases bit_cases b with rfl | rfl <;> norm_num [realSign, ZMod.val_one]

private theorem realSign_bit (b : ZMod 2) : signBit (realSign b) = b := by
  rcases bit_cases b with rfl | rfl <;> norm_num [realSign, signBit]

private theorem signBit_mul (a b : Sign) :
    signBit (a * b) = signBit a + signBit b := Geo0702.Spin.Lines.signBitEquiv.2 a b

private theorem cast_evalLineFrame_mul (k : Fin (m+1)) (p : SplitLineFrames S k)
    (h : ULift.{u} Sign) (y : Y) (hp : p.proj = y) :
    cast (congrArg E hp) (evalLineFrame S k
      (⟨p.proj, (show ULift.{u} Sign from p.2) * h⟩ : SplitLineFrames S k)) =
      (h.down : ℝ) • cast (congrArg E hp) (evalLineFrame S k p) := by
  subst y
  exact evalLineFrame_mul S k p h

set_option maxHeartbeats 1300000 in
private theorem splitFramePresentation_exists
    (hD : ∀ k, FramePrincipalFormula (liftTransitions (S.line k)) (D k))
    (hU : GoodCover U) : Nonempty (SplitFramePresentation g B S D o F U) := by
  classical
  letI := F.topology
  let W := principalCover U
  have hcharts (k : Fin (m+1)) : ∃ (c : I → PrincipalChart (D k).proj (D k).action)
      (hc : ∀ i, (c i).baseSet = U.sets i) (C : Cocycle W (ULift.{u} Sign)),
      (prescribedCharts (D k) W c hc).Realizes C :=
    (Spin.SignBundles.coverClassification U hU).1 (D k)
  choose c hc G hG using hcharts
  let Q (k : Fin (m+1)) := prescribedCharts (D k) W (c k) (hc k)
  let point (i : I) (x : U.sets i) (k : Fin (m+1)) (h : ULift.{u} Sign) :
      SplitLineFrames S k := (Q k).point i x h
  have hpoint (i : I) (x : U.sets i) (k : Fin (m+1)) (h : ULift.{u} Sign) :
      (point i x k h).proj = x.val :=
    ((hD k).1 _).symm.trans ((Q k).proj_point i x h)
  let v (i : I) (k : Fin (m+1)) (h : ULift.{u} Sign) (x : U.sets i) : E x.val :=
    cast (congrArg E (hpoint i x k h)) (evalLineFrame S k (point i x k h))
  have hv (i : I) (k : Fin (m+1)) (h : ULift.{u} Sign) :
      Continuous (fun x : U.sets i => (TotalSpace.mk x.val (v i k h x) :
        TotalSpace (Euclidean (m+1)) E)) := by
    have hpt := (continuous_point (Q k) i).comp (continuous_id.prodMk
      (continuous_const : Continuous (fun _ : U.sets i => h)))
    apply ((continuous_evalLineFrame S k).comp hpt).congr
    intro x
    exact Bundle.TotalSpace.ext (hpoint i x k h) (cast_heq _ _).symm
  have hchange (i : I) (k : Fin (m+1)) (h z : ULift.{u} Sign) (x : U.sets i) :
      v i k (h * z) x = (z.down : ℝ) • v i k h x := by
    have hpt : point i x k (h * z) =
        (⟨(point i x k h).proj, (show ULift.{u} Sign from (point i x k h).2) * z⟩ :
          SplitLineFrames S k) :=
      (point_act (Q k) i x h z).symm.trans ((hD k).2.1 _ _)
    have hcast (p q : SplitLineFrames S k) (hp : p = q)
        (h₁ : p.proj = x.val) (h₂ : q.proj = x.val) :
        cast (congrArg E h₁) (evalLineFrame S k p) =
          cast (congrArg E h₂) (evalLineFrame S k q) := by subst q; rfl
    exact (hcast _ _ hpt (hpoint i x k (h * z)) (hpoint i x k h)).trans
      (cast_evalLineFrame_mul g B S k (point i x k h) z x.val (hpoint i x k h))
  let b (i : I) (x : U.sets i) (h : Fin (m+1) → ULift.{u} Sign) :=
    evaluatedSplitBasis S x.val (fun k => point i x k (h k)) (fun k => hpoint i x k (h k))
  let b₀ (i : I) (x : U.sets i) := (b i x (fun _ => 1)).val
  let δ (i : I) (x : U.sets i) : ZMod 2 :=
    if (b₀ i x).orientation = o.fiber x.val then 0 else 1
  have hδ (i : I) : Continuous (δ i) :=
    orientation_bit_continuous o Subtype.val continuous_subtype_val (b₀ i) fun k =>
      (hv i k 1).congr (fun x => by rw [(b i x (fun _ => 1)).property.1 k])
  let r (i : I) : ZMod 2 := if h : Nonempty (U.sets i) then δ i (Classical.choice h) else 0
  have hr (i : I) (x : U.sets i) : r i = δ i x := by
    letI := contractible_member hU i ⟨x.val, x.property⟩
    dsimp only [r]
    rw [dite_eq_left ⟨x⟩]
    exact PreconnectedSpace.constant inferInstance (hδ i)
  let η (i : I) (k : Fin (m+1)) := if k = 0 then r i else 0
  let h (i : I) (k : Fin (m+1)) : ULift.{u} Sign := ULift.up (realSign (η i k))
  let b' (i : I) (x : U.sets i) := (b i x (h i)).val
  have hb' (i : I) (x : U.sets i) (k : Fin (m+1)) :
      b' i x k = (realSign (η i k) : ℝ) • b₀ i x k := by
    change (b i x (h i)).val k = _ • (b i x (fun _ => 1)).val k
    rw [(b i x (h i)).property.1 k, (b i x (fun _ => 1)).property.1 k]
    exact (congrArg (fun z => v i k z x) (one_mul (h i k)).symm).trans (hchange i k 1 (h i k) x)
  have hpos (i : I) (x : U.sets i) : (b' i x).orientation = o.fiber x.val := by
    by_cases hx : (b₀ i x).orientation = o.fiber x.val
    · have hr0 : r i = 0 := (hr i x).trans (ite_eq_left hx)
      have hh : b' i x = b₀ i x := by
        ext k
        rw [hb']
        simp [η, hr0, realSign, ite_self]
      exact congrArg Module.Basis.orientation hh |>.trans hx
    · have hr1 : r i = 1 := (hr i x).trans (ite_eq_right hx)
      let u : Fin (m+1) → ℝˣ := Function.update 1 0 (-1)
      have hh : b' i x = (b₀ i x).unitsSMul u := by
        ext k
        rw [hb', Module.Basis.unitsSMul_apply, Units.smul_def]
        by_cases hk : k = 0
        · subst k
          simp [η, hr1, realSign, u]
        · simp [η, hk, realSign, u, Function.update_of_ne]
      rw [hh, Module.Basis.orientation_neg_single]
      exact ((Module.Basis.orientation_ne_iff_eq_neg _ _).mp (Ne.symm hx)).symm
  let e (i : I) (x : U.sets i) : MetricFrame (r := m+1) (g.form x.val) :=
    frameOfBasis (g.form x.val) (b' i x)
      (fun v w => B.property.2 ▸ B.val.symmetric x.val v w)
      (fun v hv => B.property.2 ▸ B.val.positive x.val v hv)
      (fun j k => B.property.2 ▸ (b i x (h i)).property.2 j k)
  have he (i : I) (x : U.sets i) (k : Fin (m+1)) :
      (e i x).val (Pi.single k 1) = v i k (h i k) x := by
    rw [← Pi.basisFun_apply]
    change (frameBasis (e i x).val) k = _
    rw [show frameBasis (e i x).val = b' i x from frameOfBasis_basis _ _ _ _ _]
    exact (b i x (h i)).property.1 k
  have hep (i : I) (x : U.sets i) : IsPositiveFrame o ⟨x.val, e i x⟩ := by
    change (frameBasis (e i x).val).orientation = _
    rw [show frameBasis (e i x).val = b' i x from frameOfBasis_basis _ _ _ _ _]
    exact hpos i x
  let f (i : I) : C(U.sets i, {q // IsPositiveFrame o q}) :=
    ⟨fun x => ⟨⟨x.val, e i x⟩, hep i x⟩, continuous_positive_frame o F B Subtype.val
      continuous_subtype_val (e i) (fun k => (hv i k (h i k)).congr (fun x => by rw [he])) (hep i)⟩
  obtain ⟨A, hA⟩ := presentation_of_sections F.bundle.toPrincipalBundle f
    (fun i x => F.projection (f i x))
  have constG (k : Fin (m+1)) (i j : I) (x y : ↥(U.sets i ∩ U.sets j)) :
      (G k).g i j x = (G k).g i j y :=
    ((Spin.SignBundles.coverClassification U hU).2.1 (G k)).1 i j x y
  let α (i j : I) : SignVector (m+1) :=
    if hin : Nonempty ↥(U.sets i ∩ U.sets j) then
      fun k => signBit ((G k).g i j (Classical.choice hin)).down + (η i k - η j k)
    else 0
  have hα (k : Fin (m+1)) (i j : I) (x : ↥(U.sets i ∩ U.sets j)) :
      α i j k = signBit ((G k).g i j x).down + (η i k - η j k) := by
    dsimp only [α]
    rw [dite_eq_left ⟨x⟩]
    exact congrArg (fun t : ULift.{u} Sign => signBit t.down + (η i k - η j k))
      (constG k i j _ x)
  have hdiag (i j : I) (x : ↥(U.sets i ∩ U.sets j)) :
      (A.transitions.g i j x).down.val = Matrix.diagonal (fun k => (-1 : ℝ) ^ (α i j k).val) := by
    let xi : U.sets i := ⟨x.val, x.property.1⟩
    let xj : U.sets j := ⟨x.val, x.property.2⟩
    let mat := (A.transitions.g i j x).down.val
    have hmat (z : Euclidean (m+1)) : (e i xi).val (mat *ᵥ z) = (e j xj).val z := by
      have hsec := A.section_transition i j x.val x.property.1 x.property.2
      rw [hA] at hsec
      have hact := F.action (f i xi) (A.transitions.g i j x) z
      have hact' : HEq
          ((F.bundle.action.act (f i xi) (A.transitions.g i j x)).val.2.val z)
          ((e i xi).val (mat *ᵥ z)) :=
        (cast_heq _ _).symm.trans (heq_of_eq hact)
      have hcongr (p q : {q : FrameTotal g // IsPositiveFrame o q}) (h : p = q) :
          HEq (p.val.2.val z) (q.val.2.val z) := by cases h; rfl
      exact eq_of_heq (hact'.symm.trans (hcongr _ _ hsec.symm))
    have hsplit (k : Fin (m+1)) :
        v j k (h j k) xj = (-1 : ℝ) ^ (α i j k).val • v i k (h i k) xi := by
      let t : ULift.{u} Sign := ULift.up (realSign (α i j k))
      have hmul : h i k * t = (G k).g i j x * h j k := by
        apply ULift.down_injective
        apply Geo0702.Spin.Lines.signBitEquiv.1.1
        change signBit (realSign (η i k) * realSign (α i j k)) =
          signBit (((G k).g i j x).down * realSign (η j k))
        rw [signBit_mul, signBit_mul, realSign_bit, realSign_bit, realSign_bit, hα k i j x]
        simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
        rw [add_left_comm, ← add_assoc (η i k), ZModModule.add_self, zero_add]
      have hc : point j xj k (h j k) = point i xi k (h i k * t) :=
        (point_transition (Q k) (G k) (hG k) i j x.val x.property.1 x.property.2
          (h j k)).trans (congrArg (point i xi k) hmul.symm)
      have hval : v j k (h j k) xj = v i k (h i k * t) xi :=
        eq_of_heq (((cast_heq _ _).trans (by rw [hc])).trans (cast_heq _ _).symm)
      exact hval.trans ((hchange i k (h i k) t xi).trans (by rw [realSign_value]))
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro z
    simp only [Matrix.toLin'_apply]
    apply (e i xi).val.injective
    rw [hmat]
    have heq : (e j xj).val.toLinearMap =
        (e i xi).val.toLinearMap.comp (Matrix.toLin'
          (Matrix.diagonal (fun k => (-1 : ℝ) ^ (α i j k).val))) := by
      apply (Pi.basisFun ℝ (Fin (m+1))).ext
      intro k
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, Matrix.toLin'_apply]
      change (e j xj).val (Pi.single k 1) =
        (e i xi).val (Matrix.diagonal (fun k => (-1 : ℝ) ^ (α i j k).val) *ᵥ Pi.single k 1)
      rw [Matrix.diagonal_mulVec_single, mul_one]
      let β : ℝ := (-1 : ℝ) ^ (α i j k).val
      have hs : Pi.single k β = β • (Pi.single k 1 : Euclidean (m+1)) := by
        simpa only [smul_eq_mul, mul_one] using (Pi.single_smul' k β (1 : ℝ))
      rw [show (-1 : ℝ) ^ (α i j k).val = β from rfl, hs, map_smul, he, he]
      exact hsplit k
    exact congrArg (fun (l : Euclidean (m+1) →ₗ[ℝ] E x.val) => l z) heq
  refine ⟨⟨A, c, hc, G, hG, α, η, hα, fun i j _ => hdiag i j, ?_⟩⟩
  intro i j
  by_cases hin : Nonempty ↥(U.sets i ∩ U.sets j)
  · let x := Classical.choice hin
    exact evenWeight_of_diagonalSO (A.transitions.g i j x).down (α i j) (hdiag i j x)
  · change (∑ k, (if hin : Nonempty ↥(U.sets i ∩ U.sets j) then _ else 0 :
      SignVector (m+1)) k) = 0
    simp [hin]

end Assembly

universe v s

/-- The spin obstruction for an oriented orthogonal sum of metric lines. -/
theorem splitSpinObstruction :
    Specs.Geo0702.Spin.SplitObstruction.SplitSpinObstruction.{u,v,s} := by
  intro Y _ _ _ n m a M ι E _ _ _ V g B κ S D hD o L H F hr e he q I _ U hU μ c
  obtain ⟨P⟩ := splitFramePresentation_exists g B S D o F U hD hU
  exact obstruction_of_splitFramePresentation g B S D o F U hD hr he q hU μ c P

end Geo0702.Spin.SplitObstruction
