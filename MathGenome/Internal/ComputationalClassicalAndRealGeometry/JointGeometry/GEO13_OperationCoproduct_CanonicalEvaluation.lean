import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OperationCoproduct_CanonicalEvaluation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Additivity
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Finiteness.Cardinality

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_A06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMRing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableBasis
noncomputable section

open CategoryTheory
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs (HC reducedHC)
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.Spectra.Specs (BasedCW BasedMap ConvenientSpectrum stableCategory
  stableLocalization convenientSuspensionSpectrum)
open JointGeometry.EM.Specs (Family ShiftModel ShiftedClass spectrum operationAction
  Comparison IsOrdinaryComparison IsAdditiveComparison shiftedClassEquiv)
open JointGeometry.StableBasis.Specs
open JointGeometry.Transgression.Specs (ordinaryToReduced)

namespace JointGeometry.OperationCoproduct.CanonicalEvaluation

open CanonicalEvaluation.Specs

private abbrev Grade (S : ShiftModel.{0}) (D : Family.{0}) (n : ℕ) := HClass S D n

private def linearMapOfAdditiveF2 {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module F₂ M] [Module F₂ N]
    (f : M → N) (hf : ∀ x y, f (x + y) = f x + f y) : M →ₗ[F₂] N :=
  (AddMonoidHom.mk' f hf).toZModLinearMap 2

/-- Reindex a degree-dependent family of coefficient modules along equality. -/
private def degreeTransport {K : Type*} [Semiring K] {F : ℤ → Type*}
    (G : ∀ q, AddCommGroup (F q))
    (V : ∀ q, letI := G q; Module K (F q)) {p q : ℤ} (h : p = q) :
    letI := G p; letI := G q; letI := V p; letI := V q
    F p →ₗ[K] F q := by
  subst q
  exact LinearMap.id

private theorem degreeTransport_apply {K : Type*} [Semiring K] {F : ℤ → Type*}
    (G : ∀ q, AddCommGroup (F q))
    (V : ∀ q, letI := G q; Module K (F q)) {p q : ℤ} (h : p = q) (x : F p) :
    degreeTransport G V h x = cast (congrArg F h) x := by
  subst q
  rfl

/-- Normalization fixes the comparison in nonnegative degrees because strict
representing maps account for every ordinary cohomology class. -/
theorem normalizedComparison_unique_nat
    {S : ShiftModel.{0}} {D : Family.{0}} {c c' : ShiftedComparison S D}
    (hc : Normalized c) (hc' : Normalized c')
    (X : JointGeometry.Spectra.Specs.BasedCW.{0}) (n : ℕ) :
    c X n = c' X n := by
  apply Equiv.ext
  intro x
  obtain ⟨e, he⟩ := D.represents n X
  obtain ⟨f, hf⟩ := Quotient.mk_surjective (e.symm (c X n x))
  have hr := congrArg e hf
  rw [Equiv.apply_symm_apply, he] at hr
  have hrep : EM.Specs.shiftedClassEquiv S D _ n (EM.Specs.classOfMap D X n f) = x :=
    (c X n).injective ((hc X n f).trans hr)
  rw [← hrep, hc X n f, hc' X n f]

private theorem evaluate_cast {S : ShiftModel.{0}} {D : Family.{0}}
    (c : ShiftedComparison S D) (n : ℕ) {p q : ℤ} (h : p = q)
    (a : HClass S D p) :
    HEq (evaluate c n q (cast (congrArg (HClass S D) h) a)) (evaluate c n p a) := by
  subst q
  rfl

private theorem compare_heq {S : ShiftModel.{0}} {D : Family.{0}}
    (c : ShiftedComparison S D) (X : BasedCW.{0}) {p q : ℤ} (h : p = q)
    {a : ShiftedClass S D (convenientSuspensionSpectrum X) p}
    {b : ShiftedClass S D (convenientSuspensionSpectrum X) q} (hab : HEq a b) :
    HEq (c X p a) (c X q b) := by
  subst q
  cases hab
  rfl

/-- The comparison supplied by the degree-series premise sends the stable
admissible words to the corresponding stage classes. -/
theorem evaluate_admissible_word {S : ShiftModel.{0}} {D : Family.{0}}
    (c : ShiftedComparison S D) (hc : Normalized c)
    (sq : ∀ j, Grade S D j) (U : ReducedFamily.{0})
    (hmon : ∀ (X : BasedCW.{0}) (n : ℕ) (I : List ℕ)
      (x : ShiftedClass S D (convenientSuspensionSpectrum X) n),
      c X ((n + I.sum : ℕ) : ℤ)
        (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X))
          (by simp [Nat.cast_add, add_comm]))
            (operationAction S D (stableMonomial sq I) x)) =
        iterate U X.space n (c X n x) I)
    (n q : ℕ) (I : Index q) :
    evaluate c n q (cast (congrArg (HClass S D) (congrArg Nat.cast I.property))
      (stableMonomial sq I.val.val)) = stageMonomial D U n q I := by
  have hu : c (D.K n) n (universalStable S D n) = D.universal n := by
    rw [universalStable, hc]
    have hid : TopCat.ofHom (BasedMap.id (D.K n).toBasedSpace).hom = 𝟙 (D.K n).space := rfl
    unfold JointGeometry.SpaceCofibers.Specs.pullback
    rw [hid]
    change ((JointGeometry.Homology.Specs.reducedCohomologyFunctor F₂ (n : ℤ)).map
      (𝟙 (Opposite.op (D.K n).space))) (D.universal n) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  have hs := hmon (D.K n) n I.val.val (universalStable S D n)
  rw [hu] at hs
  apply eq_of_heq
  refine (evaluate_cast c n (congrArg Nat.cast I.property) _).trans ?_
  let w := I.val.val.sum
  let x := operationAction S D (stableMonomial sq I.val.val) (universalStable S D n)
  have hcast : HEq
      (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum (D.K n)))
        (add_comm (w : ℤ) n)) x)
      (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum (D.K n)))
        (show (w : ℤ) + n = ((n + w : ℕ) : ℤ) by push_cast; omega)) x) :=
    (cast_heq _ x).trans (cast_heq _ x).symm
  have hstep := compare_heq c (D.K n) (Nat.cast_add n w).symm hcast
  refine hstep.trans ((heq_of_eq hs).trans ?_)
  unfold stageMonomial
  exact (cast_heq _ _).symm

/-- Given additivity of the normalized comparison for the same stable sums,
evaluation on the universal class is linear. The comparison is only used in
the target degree. -/
def linearStageEvaluation
    {S : ShiftModel.{0}} {D : Family.{0}} (c : ShiftedComparison S D) (n q : ℕ)
    [AddCommGroup (Grade S D q)] [Module F₂ (Grade S D q)]
    (G : ∀ k : ℤ, AddCommGroup (ShiftedClass S D (convenientSuspensionSpectrum (D.K n)) k))
    (V : ∀ k : ℤ, letI := G k
      Module F₂ (ShiftedClass S D (convenientSuspensionSpectrum (D.K n)) k))
    (m : letI := G n; letI := G ((q : ℤ)+n); letI := V n; letI := V ((q : ℤ)+n)
      Grade S D q →ₗ[F₂] ShiftedClass S D (convenientSuspensionSpectrum (D.K n)) n →ₗ[F₂]
        ShiftedClass S D (convenientSuspensionSpectrum (D.K n)) ((q : ℤ)+n))
    (_hm : ∀ a x, m a x = operationAction S D a x)
    (hc : letI := G ((n : ℤ)+q); ∀ x y, c (D.K n) ((n : ℤ)+q) (x+y) =
      c (D.K n) ((n : ℤ)+q) x + c (D.K n) ((n : ℤ)+q) y) :
    Grade S D q →ₗ[F₂] Stage D n q :=
  letI := G ((n : ℤ)+q)
  letI := V ((n : ℤ)+q)
  letI := G ((q : ℤ)+n)
  letI := V ((q : ℤ)+n)
  letI := G n
  letI := V n
  let φ := linearMapOfAdditiveF2 (c (D.K n) ((n : ℤ)+q)) hc
  φ.comp ((degreeTransport G V (add_comm (q : ℤ) n)).comp (m.flip (universalStable S D n)))

theorem linearStageEvaluation_apply
    {S : ShiftModel.{0}} {D : Family.{0}} (c : ShiftedComparison S D) (n q : ℕ)
    [AddCommGroup (Grade S D q)] [Module F₂ (Grade S D q)]
    (G : ∀ k : ℤ, AddCommGroup (ShiftedClass S D (convenientSuspensionSpectrum (D.K n)) k))
    (V : ∀ k : ℤ, letI := G k
      Module F₂ (ShiftedClass S D (convenientSuspensionSpectrum (D.K n)) k))
    (m : letI := G n; letI := G ((q : ℤ)+n); letI := V n; letI := V ((q : ℤ)+n)
      Grade S D q →ₗ[F₂] ShiftedClass S D (convenientSuspensionSpectrum (D.K n)) n →ₗ[F₂]
        ShiftedClass S D (convenientSuspensionSpectrum (D.K n)) ((q : ℤ)+n))
    (hm : ∀ a x, m a x = operationAction S D a x)
    (hc : letI := G ((n : ℤ)+q); ∀ x y, c (D.K n) ((n : ℤ)+q) (x+y) =
      c (D.K n) ((n : ℤ)+q) x + c (D.K n) ((n : ℤ)+q) y)
    (a : Grade S D q) : linearStageEvaluation c n q G V m hm hc a = evaluate c n q a := by
  unfold linearStageEvaluation evaluate
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, degreeTransport_apply, hm]
  rfl

set_option linter.style.haveILetI false in
/-- For a specified preadditive structure, an additive ordinary comparison
in the strict-shift model is also additive in the coherent-shift model. -/
theorem normalizedComparison_additive_of_ordinary
    {S : ShiftModel.{0}} {D : Family.{0}} {c : ShiftedComparison S D}
    (hc : Normalized c) (e : Comparison D)
    (he : IsOrdinaryComparison D e) (ha : IsAdditiveComparison D e)
    (P : Preadditive stableCategory.{0}) (X : BasedCW.{0}) (n : ℕ) :
    letI := S.shift
    letI := P
    ∀ x y : ShiftedClass S D (convenientSuspensionSpectrum X) n,
      c X n (x+y) = c X n x + c X n y := by
  let c' : ShiftedComparison S D := fun X q =>
    (shiftedClassEquiv S D (convenientSuspensionSpectrum X) q).symm.trans (e X q)
  have hc' : Normalized c' := by
    intro X n f
    change e X n ((shiftedClassEquiv S D _ n).symm (shiftedClassEquiv S D _ n _)) = _
    rw [Equiv.symm_apply_apply]
    exact he.1 X n f
  letI := S.shift
  letI := P
  intro x y
  rw [normalizedComparison_unique_nat hc hc' X n]
  change e X n ((x+y) ≫ (S.comparison n (EM.Specs.spectrum D)).inv) =
    e X n (x ≫ (S.comparison n (EM.Specs.spectrum D)).inv) +
      e X n (y ≫ (S.comparison n (EM.Specs.spectrum D)).inv)
  erw [Preadditive.add_comp _ _ _ x y (S.comparison n (EM.Specs.spectrum D)).inv]
  exact ha P X n _ _

set_option linter.style.haveILetI false in
/-- The cardinality of the set of unshifted endomorphisms of the representing
spectrum follows from the degree-zero part of the frozen basis theorem. -/
theorem stableEnd_card_fromDegreeSeries
    (h : JointGeometry.GEO13.Specs.Expected.stableOperationDegreeSeries)
    (D : Family.{0}) (T : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
    (R : RelativeFamily.{0}) (U : ReducedFamily.{0})
    (ht : Coherent T) (haw : IsAlexanderWhitney (T 0)) (hl : Laws T A R U) :
    Nat.card (stableLocalization.obj (spectrum D) ⟶ stableLocalization.obj (spectrum D)) = 2 := by
  obtain ⟨S, c, G, V, sq, b, _, _, _, _, _, _, _, hzero, _, _⟩ :=
    h D T A R U ht haw hl
  obtain ⟨i, _, hi, _⟩ := hzero
  letI : Subsingleton (Index 0) := ⟨fun x y => (hi x).trans (hi y).symm⟩
  letI := S.shift
  let e : (stableLocalization.obj (spectrum D) ⟶ stableLocalization.obj (spectrum D)) ≃
      HClass S D 0 := ShiftedHom.homEquiv 0 rfl
  calc
    _ = Nat.card (HClass S D 0) := Nat.card_congr e
    _ = Nat.card F₂ := Nat.card_congr
      ((b 0).repr.trans (Finsupp.uniqueLinearEquiv F₂ F₂ i)).toEquiv
    _ = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2

/-- The canonical stable Hom addition supports coefficients in F₂ because the
endomorphism group of the shifted representing spectrum has two elements. -/
@[instance_reducible]
def canonicalStableModule (S : ShiftModel.{0}) (D : Family.{0})
    (hcard : Nat.card (stableLocalization.obj (spectrum D) ⟶
      stableLocalization.obj (spectrum D)) = 2)
    [Preadditive stableCategory.{0}] (E : ConvenientSpectrum.{0}) (q : ℤ) :
    Module F₂ (ShiftedClass S D E q) := by
  letI := S.shift
  let H := stableLocalization.obj (spectrum D)
  let Q := (shiftFunctor stableCategory q).obj H
  let e : (H ⟶ H) ≃ (Q ⟶ Q) :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor stableCategory q)).homEquiv
  have hqCard : Nat.card (Q ⟶ Q) = 2 := (Nat.card_congr e).symm.trans hcard
  have hq : (2 : ℕ) • (𝟙 Q : Q ⟶ Q) = 0 := by
    rw [← hqCard]
    exact card_nsmul_eq_zero'
  apply AddCommGroup.zmodModule
  intro a
  change (2 : ℕ) • (a : stableLocalization.obj E ⟶ Q) = 0
  calc
    (2 : ℕ) • a = a ≫ ((2 : ℕ) • (𝟙 Q : Q ⟶ Q)) := by
      rw [two_nsmul, two_nsmul, Preadditive.comp_add]
      exact congrArg₂ (· + ·) (Category.comp_id _).symm (Category.comp_id _).symm
    _ = 0 := by rw [hq, Limits.comp_zero]

set_option linter.style.haveILetI false in
/-- Coherent shifted composition is bilinear for the canonical stable modules
when the shift is additive. -/
theorem canonicalStableAction_bilinear (S : ShiftModel.{0}) (D : Family.{0})
    (hcard : Nat.card (stableLocalization.obj (spectrum D) ⟶
      stableLocalization.obj (spectrum D)) = 2)
    [Preadditive stableCategory.{0}]
    (hadd : letI := S.shift; ∀ (q : ℤ), (shiftFunctor stableCategory q).Additive)
    (E : ConvenientSpectrum.{0}) (p q : ℤ) :
    letI := canonicalStableModule S D hcard (spectrum D) p
    letI := canonicalStableModule S D hcard E q
    letI := canonicalStableModule S D hcard E (p+q)
    ∃ m : HClass S D p →ₗ[F₂] ShiftedClass S D E q →ₗ[F₂] ShiftedClass S D E (p+q),
      ∀ a b, m a b = operationAction S D a b := by
  letI := S.shift
  letI (k : ℤ) : (shiftFunctor stableCategory k).Additive := hadd k
  letI := canonicalStableModule S D hcard (spectrum D) p
  letI := canonicalStableModule S D hcard E q
  letI := canonicalStableModule S D hcard E (p+q)
  let f (a : HClass S D p) : ShiftedClass S D E q →ₗ[F₂] ShiftedClass S D E (p+q) :=
    linearMapOfAdditiveF2 (operationAction S D a) (fun x y => ShiftedHom.add_comp x y a rfl)
  have hf (a b : HClass S D p) : f (a+b) = f a + f b := by
    apply LinearMap.ext
    intro x
    exact ShiftedHom.comp_add x a b rfl
  exact ⟨linearMapOfAdditiveF2 f hf, fun _ _ => rfl⟩

/-- A linear map that hits a basis is bijective if the domain is finite and
has the same underlying cardinality as the codomain. -/
private theorem bijective_of_basis_images
    {I M N : Type*} [Finite M]
    [AddCommGroup M] [Module F₂ M] [AddCommGroup N] [Module F₂ N]
    (f : M →ₗ[F₂] N) (e : M ≃ N)
    (b : Module.Basis I F₂ N) (v : I → M) (hv : ∀ i, f (v i) = b i) :
    Function.Bijective f := by
  have hr : f.range = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, hv i⟩
  have hs := LinearMap.range_eq_top.mp hr
  have hi : Function.Injective (e.symm ∘ f) :=
    Finite.injective_iff_surjective.mpr (e.symm.surjective.comp hs)
  exact ⟨fun _ _ h => hi (congrArg e.symm h), hs⟩

private def positiveReduction (X : TopCat.{0}) (k : ℤ) (hk : 0 < k) :
    HC F₂ X k ≃ₗ[F₂] reducedHC F₂ X k := by
  cases k with
  | ofNat n =>
    exact (P202.AlexanderDuality.positiveReducedCohomologyIso F₂ X n (Int.natCast_pos.mp hk)).toLinearEquiv
  | negSucc n => omega

private theorem positiveReduction_apply (X : TopCat.{0}) (k : ℤ) (hk : 0 < k)
    (x : HC F₂ X k) :
    positiveReduction X k hk x = ordinaryToReduced X k x := by
  cases k with
  | ofNat n => rfl
  | negSucc n => omega

set_option linter.style.haveILetI false in
set_option maxHeartbeats 650000 in
theorem canonicalEvaluation_conditional
    (degreeSeries : JointGeometry.GEO13.Specs.Expected.stableOperationDegreeSeries)
    (stageBasis : JointGeometry.StableBasis.Specs.Expected.stageBasis)
    (polynomialPresentation : JointGeometry.EMRing.Specs.Expected.polynomialPresentation) :
    Specs.Expected.canonicalEvaluation := by
  classical
  intro D T A R U ht haw hl
  have hcard := stableEnd_card_fromDegreeSeries degreeSeries D T A R U ht haw hl
  obtain ⟨S, c, G₀, V₀, sq, b₀, hc, _, _, _, hword, _, _, _, hdim, _⟩ :=
    degreeSeries D T A R U ht haw hl
  let degreeSeriesCoordinates (q : ℕ) : HClass S D q ≃ (Index q →₀ F₂) :=
    letI := G₀ (spectrum D) q
    letI := V₀ (spectrum D) q
    (b₀ q).repr.toEquiv
  obtain ⟨P, hEquiv⟩ := JointGeometry.StableExact.Additivity.stablePreadditive.{0}
  obtain ⟨e, he, ha⟩ := JointGeometry.EM.ordinaryComparisonAdditive.{0} D
  letI := P
  letI := S.shift
  have hshift (q : ℤ) : (shiftFunctor stableCategory q).Additive :=
    hEquiv (shiftEquiv stableCategory q)
  let G := homGroup P S D
  let V := canonicalStableModule S D hcard
  have hbilinear := canonicalStableAction_bilinear S D hcard hshift
  have hAdd := normalizedComparison_additive_of_ordinary hc e he ha P
  let cLinear (X : BasedCW.{0}) (n : ℕ) :
      letI := V (convenientSuspensionSpectrum X) n
      ShiftedClass S D (convenientSuspensionSpectrum X) n ≃ₗ[F₂] reducedHC F₂ X.space n :=
    letI := V (convenientSuspensionSpectrum X) n
    LinearEquiv.ofBijective (linearMapOfAdditiveF2 (c X n) (hAdd X n)) (c X n).bijective
  have stage (n q : ℕ) (hn : q < n) := stageBasis D T A R U ht haw hl n q hn
  have finiteGrade (q : ℕ) : Finite (HClass S D q) := by
    letI := G₀ (spectrum D) q
    letI := V₀ (spectrum D) q
    letI := hdim q
    exact Module.finite_of_finite F₂
  have hAddStage (n q : ℕ) :
      letI := G (convenientSuspensionSpectrum (D.K n)) ((n : ℤ) + q)
      ∀ x y, c (D.K n) ((n : ℤ) + q) (x + y) = c (D.K n) ((n : ℤ) + q) x +
        c (D.K n) ((n : ℤ) + q) y := by
    rw [← Nat.cast_add]
    exact hAdd (D.K n) (n + q)
  let eval (n q : ℕ) :
      letI := V (spectrum D) q
      HClass S D q →ₗ[F₂] Stage D n q :=
    letI := V (spectrum D) q
    let E := convenientSuspensionSpectrum (D.K n)
    let h := hbilinear E q n
    linearStageEvaluation c n q (G E) (V E) h.choose h.choose_spec
      (hAddStage n q)
  have eval_apply (n q : ℕ) (a : HClass S D q) : eval n q a = evaluate c n q a := by
    unfold eval
    exact linearStageEvaluation_apply _ _ _ _ _ _ _ _ _
  let ev (n q : ℕ) (hn : q < n) :
      letI := V (spectrum D) q
      HClass S D q ≃ₗ[F₂] Stage D n q := by
    letI := V (spectrum D) q
    letI := finiteGrade q
    let b := (stage n q hn).choose
    let equiv : HClass S D q ≃ Stage D n q :=
      (degreeSeriesCoordinates q).trans b.repr.toEquiv.symm
    refine LinearEquiv.ofBijective (eval n q) (bijective_of_basis_images (eval n q) equiv b
      (fun I : Index q => cast (congrArg (HClass S D) (congrArg Nat.cast I.property))
        (stableMonomial sq I.val.val)) ?_)
    intro I
    rw [eval_apply, evaluate_admissible_word c hc sq U hword]
    exact ((stage n q hn).choose_spec I).symm
  let basis (q : ℕ) :
      letI := V (spectrum D) q
      Module.Basis (Index q) F₂ (HClass S D q) :=
    letI := V (spectrum D) q
    (stage (q + 1) q (Nat.lt_succ_self q)).choose.map (ev (q + 1) q (Nat.lt_succ_self q)).symm
  have hbasis (q : ℕ) (I : Index q) :
      basis q I = cast (congrArg (HClass S D) (congrArg Nat.cast I.property))
        (stableMonomial sq I.val.val) := by
    let l := ev (q + 1) q (Nat.lt_succ_self q)
    apply l.injective
    change l (l.symm ((stage (q + 1) q (Nat.lt_succ_self q)).choose I)) = l _
    rw [l.apply_symm_apply]
    change _ = eval (q + 1) q _
    rw [eval_apply, evaluate_admissible_word c hc sq U hword]
    exact (stage (q + 1) q (Nat.lt_succ_self q)).choose_spec I
  have hpoly (n : ℕ) (hn : 0 < n) :=
    polynomialPresentation D.K D.universal D.sigma D.suspensionIso D.homotopyGroups
      D.represents D.normalized (fun j => ⟨D.loopEquiv j, D.universalSuspension j⟩)
      T A R U ht haw hl n hn
  refine ⟨{
    S := S
    c := c
    preadditive := P
    V := V
    sq := sq
    normalized := hc
    word := hword
    bilinear := hbilinear
    comparison := cLinear
    comparison_apply := fun _ _ _ => rfl
    basis := basis
    basis_apply := hbasis
    reducedEvaluation := ev
    reducedEvaluation_apply := fun n q _ a => eval_apply n q a
    ordinaryEvaluation := fun n q h =>
      (ev n q h).trans (positiveReduction (D.K n).space ((n : ℤ) + q) (by omega)).symm
    ordinaryEvaluation_reduce := ?_
    finiteCohomology := fun n hn => (hpoly n hn).2.1
    fundamental := fun n hn => (hpoly n hn).2.2.choose
    fundamental_reduce := fun n hn => (hpoly n hn).2.2.choose_spec.choose_spec.1
  }⟩
  intro n q hn a
  let r := positiveReduction (D.K n).space ((n : ℤ) + q) (show 0 < (n : ℤ) + q by omega)
  change ordinaryToReduced (D.K n).space ((n : ℤ) + q) (r.symm (ev n q hn a)) = ev n q hn a
  rw [← positiveReduction_apply (D.K n).space _ (show 0 < (n : ℤ) + q by omega)]
  exact r.apply_symm_apply _

end JointGeometry.OperationCoproduct.CanonicalEvaluation

theorem _root_.«JointGeometry».«OperationCoproduct».«CanonicalEvaluation».«canonicalEvaluation» : _root_.«JointGeometry».«OperationCoproduct».«CanonicalEvaluation».«Specs».«Expected».«canonicalEvaluation» :=
  @_root_.«JointGeometry».«OperationCoproduct».«CanonicalEvaluation».«canonicalEvaluation_conditional» (@_root_.«JointGeometry».«GEO13».«stableOperationDegreeSeries») (@_root_.«JointGeometry».«StableBasis».«stageBasis») (@_root_.«JointGeometry».«EMRing».«polynomialPresentation»)
