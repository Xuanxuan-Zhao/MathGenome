import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.FiniteBetti
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.GoodCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Flat.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0702.FiniteBetti

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open P202Specs.SingularChains P202Specs.SmallChainHomology
open P202Specs.EulerPoincare
open SmoothManifolds.AtlasData P202.MetricData Module
open Set
open scoped Topology
open CoverComplex.Spec (Tuple intersection Nerve AbsolutePair nerveD nerveFace delete)
open CoverComparison.Spec (NerveModel Relative ordinaryToNerve)
open Augmentation.Spec (GoodCover CoverGrid)
open Cohomology.Spec (Absolute)

universe u v w

private theorem finiteGoodCover {d : ℕ} {M : Type u} [TopologicalSpace M]
    [CompactSpace M] (S : SmoothManifold d .euclidean M) (g : RiemannianMetric S) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : LinearOrder ι) (U : OpenCover (TopCat.of M) ι),
      GoodCover U := by
  classical
  obtain ⟨C, ι, p, V, σ, ρ, _, _, hcov, hlf, hnormal, _, _, _, _, hconn, _, _⟩ :=
    Geo0702.exists_goodCover S g (fun _ : Unit => (univ : Set M)) (fun _ => isOpen_univ)
      (iUnion_eq_univ_iff.mpr (fun x => ⟨(), mem_univ x⟩))
  have hv (i : ι) : (V i).Nonempty := ⟨p i, (hnormal i).2.1⟩
  letI : Fintype ι := hlf.fintypeOfCompact hv
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let U : OpenCover (TopCat.of M) ι :=
    ⟨V, fun i => (hnormal i).1, iUnion_eq_univ_iff.mp hcov⟩
  refine ⟨ι, inferInstance, inferInstance, U, ?_⟩
  intro n t ht
  let s : Finset ι := Finset.univ.image t
  have hst : intersection (P := AbsolutePair (TopCat.of M)) U t = ⋂ j ∈ s, V j := by
    ext x
    simp [intersection, U, s]
  rcases ht with ⟨q, hq⟩
  let W := intersection (P := AbsolutePair (TopCat.of M)) U t
  have hc := hconn s (t 0) (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  rw [← hst] at hc
  let q' : W := ⟨q, hq⟩
  apply (contractible_iff_id_nullhomotopic W).mpr
  refine ⟨q', ⟨?_⟩⟩
  apply ContinuousMap.Homotopy.symm
  refine ⟨⟨fun tx => ⟨σ (t 0) q tx.2 tx.1,
    ((hc.1 q hq tx.2 tx.2.property).2.2.2.2 _ tx.1.property).1⟩, ?_⟩, ?_, ?_⟩
  · apply Continuous.subtype_mk
    exact ((hc.2 q hq).2.comp_continuous
      (continuous_subtype_val.comp continuous_fst |>.prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun tx => ⟨tx.1.property, tx.2.property⟩))
  · intro x
    exact Subtype.ext (hc.1 q hq x x.property).1
  · intro x
    exact Subtype.ext (hc.1 q hq x x.property).2.1

section Nerve

variable {X : TopCat.{w}} {ι : Type v} [LinearOrder ι] [Fintype ι]
variable (U : OpenCover X ι)

private abbrev NerveSimplex (n : ℕ) :=
  {t : Tuple ι n // (intersection (P := AbsolutePair X) U t).Nonempty}

private def nerveCoords (F : Type*) [Field F] (n : ℕ) :
    Nerve F (AbsolutePair X) U n ≃ₗ[F] (NerveSimplex U n → F) := by
  classical
  refine
    { toFun := fun a t => a.1 t
      invFun := fun b => ⟨fun t => if h : (intersection (P := AbsolutePair X) U t).Nonempty
        then b ⟨t, h⟩ else 0, by intro t ht; simp [ht]⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · intro a
    ext t : 2
    by_cases h : (intersection (P := AbsolutePair X) U t).Nonempty
    · simp [h]
    · simp [h, a.property t h]
  · intro b
    funext t
    simp [t.property]

private instance (n : ℕ) : Finite (NerveSimplex U n) :=
  Finite.of_injective (fun t : NerveSimplex U n => (t.1 : Fin (n+1) → ι))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))

variable {U}
private def chosenModel (F : Type u) [Field F] (hU : GoodCover U) :
    Σ K : CoverGrid (P := AbsolutePair X) U F, Relative K × NerveModel K := by
  let K : CoverGrid (P := AbsolutePair X) U F := (Augmentation.nerveComparison F U hU).choose
  let B : Nonempty (Relative K) :=
    CoverComparison.relativeComparison F (P := AbsolutePair X) U K
  let A : Nonempty (NerveModel K) := CoverComparison.nerveComparison F U K hU
  exact ⟨K, B.some, A.some⟩

private def nerveCohomologyEquiv (F : Type*) [Field F] {K : CoverGrid (P := AbsolutePair X) U F}
    (B : Relative K) (A : NerveModel K) (n : ℕ) :
    Absolute F X (n : ℤ) ≃ₗ[F] A.complex.homology n := by
  letI := CoverComparison.absoluteBridge F X
  exact ULift.moduleEquiv.symm.trans
    ((ordinaryToNerve B A (n : ℤ) ≪≫ A.complex.extendHomologyIso embeddingUpNat
      (show embeddingUpNat.f n = (n : ℤ) from rfl)).toLinearEquiv)

private def nerveBasis (F : Type*) [Field F] {K : CoverGrid (P := AbsolutePair X) U F}
    (A : NerveModel K) (n : ℕ) : Basis (NerveSimplex U n) F (A.complex.X n) := by
  classical
  letI := Fintype.ofFinite (NerveSimplex U n)
  exact (Pi.basisFun F (NerveSimplex U n)).map ((A.coords n).trans (nerveCoords U F n)).symm

private lemma nerveFinite (F : Type*) [Field F] {K : CoverGrid (P := AbsolutePair X) U F}
    (A : NerveModel K) (n : ℕ) : FiniteDimensional F (A.complex.X n) :=
  Module.Finite.of_basis (nerveBasis F A n)

private lemma nerveZero (F : Type*) [Field F] {K : CoverGrid (P := AbsolutePair X) U F}
    (A : NerveModel K) (n : ℕ) (hn : Fintype.card ι ≤ n) : IsZero (A.complex.X n) := by
  haveI : IsEmpty (Tuple ι n) := ⟨fun t => by
    have h := Fintype.card_le_of_injective t t.injective
    simp only [Fintype.card_fin] at h
    omega⟩
  haveI : Subsingleton (Nerve F (AbsolutePair X) U n) := inferInstance
  exact ModuleCat.isZero_iff_subsingleton.mpr (A.coords n).injective.subsingleton

private lemma nerveBasis_apply (F : Type*) [Field F] {K : CoverGrid (P := AbsolutePair X) U F}
    (A : NerveModel K) (n : ℕ) (s : NerveSimplex U n) (t : Tuple ι n) :
    (A.coords n (nerveBasis F A n s)).1 t = if s.1 = t then 1 else 0 := by
  classical
  by_cases ht : (intersection (P := AbsolutePair X) U t).Nonempty
  · let t' : NerveSimplex U n := ⟨t, ht⟩
    letI := Fintype.ofFinite (NerveSimplex U n)
    have h := congrFun
      (((A.coords n).trans (nerveCoords U F n)).apply_symm_apply
        (Pi.basisFun F (NerveSimplex U n) s)) t'
    change (A.coords n (nerveBasis F A n s)).1 t =
      Pi.basisFun F (NerveSimplex U n) s t' at h
    rw [h, Pi.basisFun_apply]
    simp [Pi.single_apply, t', Subtype.ext_iff, eq_comm]
  · have hst : s.1 ≠ t := fun h => ht (h ▸ s.property)
    simp [hst, (A.coords n (nerveBasis F A n s)).property t ht]

private def nerveIntegerMatrix (U : OpenCover X ι) (n : ℕ) :
    Matrix (NerveSimplex U (n+1)) (NerveSimplex U n) ℤ := by
  classical
  exact fun t s => ∑ j : Fin (n+2), (-1 : ℤ)^j.val *
    if s.1 = delete t.1 j then 1 else 0

set_option maxHeartbeats 1000000 in
private lemma nerveMatrix (F : Type*) [Field F] {K : CoverGrid (P := AbsolutePair X) U F}
    (A : NerveModel K) (n : ℕ) [Fintype (NerveSimplex U n)]
    [DecidableEq (NerveSimplex U n)] :
    LinearMap.toMatrix (nerveBasis F A n) (nerveBasis F A (n+1)) (A.complex.d n (n+1)).hom =
      (nerveIntegerMatrix U n).map (Int.castRingHom F) := by
  classical
  apply Matrix.ext
  intro t s
  rw [LinearMap.toMatrix_apply]
  change (nerveBasis F A (n+1)).repr (A.complex.d n (n+1) (nerveBasis F A n s)) t = _
  have repr_apply (x : A.complex.X (n+1)) :
      (nerveBasis F A (n+1)).repr x t = (A.coords (n+1) x).1 t := by
    simp [nerveBasis, nerveCoords, Module.Basis.map_repr, Pi.basisFun_repr]
  rw [repr_apply, A.differential]
  simp only [nerveD, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.map_apply, nerveIntegerMatrix, map_sum, map_mul, map_pow, map_neg, map_one]
  rw [Submodule.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change (-1 : F)^j.val * (nerveFace (P := AbsolutePair X) F U j
    (A.coords n (nerveBasis F A n s))).1 t.1 = _
  have hf : (nerveFace (P := AbsolutePair X) F U j
      (A.coords n (nerveBasis F A n s))).1 t.1 =
      (A.coords n (nerveBasis F A n s)).1 (delete t.1 j) := by
    change (if (intersection (P := AbsolutePair X) U t.1).Nonempty then _ else 0) = _
    rw [if_pos t.property]
  rw [hf, nerveBasis_apply]
  split <;> simp_all

end Nerve

private lemma rank_map_algebraMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n F) :
    (A.map (algebraMap F E)).rank = A.rank := by
  let b := Pi.basisFun F n
  let c := Pi.basisFun F m
  let f := Matrix.toLin b c A
  have hr : LinearMap.range (f.baseChange E) = (LinearMap.range f).baseChange E := by
    have he : f = (LinearMap.range f).subtype.comp f.rangeRestrict :=
      f.subtype_comp_rangeRestrict.symm
    have hs : Function.Surjective (f.rangeRestrict.baseChange E) :=
      LinearMap.lTensor_surjective E (LinearMap.surjective_rangeRestrict f)
    conv_lhs => rw [he, LinearMap.baseChange_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs)]
    rfl
  have hm : A.map (algebraMap F E) =
      LinearMap.toMatrix (Algebra.TensorProduct.basis E b) (Algebra.TensorProduct.basis E c) (f.baseChange E) := by
    rw [LinearMap.toMatrix_baseChange, LinearMap.toMatrix_toLin]
  rw [hm, Matrix.rank_eq_finrank_range_toLin _ (Algebra.TensorProduct.basis E c) (Algebra.TensorProduct.basis E b),
    Matrix.toLin_toMatrix, hr, ← (Submodule.toBaseChange.toLinearEquiv E (LinearMap.range f)).finrank_eq,
    Module.finrank_baseChange, A.rank_eq_finrank_range_toLin c b]

private lemma integerMatrixRank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) :
    (A.map (Int.castRingHom ℚ)).rank = (A.map (Int.castRingHom ℝ)).rank := by
  rw [← rank_map_algebraMap (E := ℝ)]
  congr 1

section Dimension

variable {X : TopCat.{w}} {ι : Type v} [LinearOrder ι] [Fintype ι]
variable {U : OpenCover X ι}

private lemma nerveDifferentialRank {K : CoverGrid (P := AbsolutePair X) U ℚ}
    {L : CoverGrid (P := AbsolutePair X) U ℝ} (A : NerveModel K) (B : NerveModel L) (n : ℕ) :
    Module.finrank ℚ (LinearMap.range (A.complex.d n (n+1)).hom) =
      Module.finrank ℝ (LinearMap.range (B.complex.d n (n+1)).hom) := by
  classical
  letI := Fintype.ofFinite (NerveSimplex U n)
  letI := Fintype.ofFinite (NerveSimplex U (n+1))
  letI := Classical.decEq (NerveSimplex U n)
  have rank_eq (F : Type) [Field F] {J : CoverGrid (P := AbsolutePair X) U F}
      (C : NerveModel J) :
      Module.finrank F (LinearMap.range (C.complex.d n (n+1)).hom) =
        ((nerveIntegerMatrix U n).map (Int.castRingHom F)).rank := by
    rw [← nerveMatrix F C n,
      Matrix.rank_eq_finrank_range_toLin _ (nerveBasis F C (n+1)) (nerveBasis F C n),
      Matrix.toLin_toMatrix]
  rw [rank_eq ℚ A, rank_eq ℝ B, integerMatrixRank]

private def incomingRank {F : Type*} [Field F] (C : CochainComplex (ModuleCat F) ℕ) :
    ℕ → ℕ
  | 0 => 0
  | n+1 => Module.finrank F (LinearMap.range (C.d n (n+1)).hom)

private lemma cochainDimension {F : Type*} [Field F] (C : CochainComplex (ModuleCat F) ℕ)
    (n : ℕ) [FiniteDimensional F (C.X n)] :
    Module.finrank F (C.X n) = Module.finrank F (C.homology n) +
      incomingRank C n + Module.finrank F (LinearMap.range (C.d n (n+1)).hom) := by
  have hn := ComplexShape.next_eq' (up ℕ) (show (up ℕ).Rel n (n+1) from rfl)
  haveI : FiniteDimensional F (C.sc n).X₂ := by
    change FiniteDimensional F (C.X n)
    infer_instance
  have h := P202.Homology.EulerPoincare.shortComplexDimension (C.sc n)
  change Module.finrank F (C.X n) = Module.finrank F (C.homology n) + Module.finrank F (LinearMap.range (C.d ((up ℕ).prev n) n).hom) +
    Module.finrank F (LinearMap.range (C.d n ((up ℕ).next n)).hom) at h
  rw [hn] at h
  cases n with
  | zero =>
    have hp : (up ℕ).prev 0 = 0 := ComplexShape.prev_eq_self' _ 0 fun i hi => by
      change i + 1 = 0 at hi
      omega
    rw [hp, C.shape 0 0 (by decide), ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot] at h
    simpa [incomingRank] using h
  | succ n =>
    have hp := ComplexShape.prev_eq' (up ℕ) (show (up ℕ).Rel n (n+1) from rfl)
    rw [hp] at h
    simpa [incomingRank] using h

private lemma nerveHomologyRank {K : CoverGrid (P := AbsolutePair X) U ℚ}
    {L : CoverGrid (P := AbsolutePair X) U ℝ} (A : NerveModel K) (B : NerveModel L) (n : ℕ) :
    Module.finrank ℚ (A.complex.homology n) = Module.finrank ℝ (B.complex.homology n) := by
  letI := nerveFinite ℚ A n
  letI := nerveFinite ℝ B n
  have hQ := cochainDimension A.complex n
  have hR := cochainDimension B.complex n
  have hX : Module.finrank ℚ (A.complex.X n) = Module.finrank ℝ (B.complex.X n) :=
    ((Module.finrank_eq_nat_card_basis (nerveBasis ℚ A n))).trans
      (Module.finrank_eq_nat_card_basis (nerveBasis ℝ B n)).symm
  have hIn : incomingRank A.complex n = incomingRank B.complex n := by
    cases n with
    | zero => rfl
    | succ n => exact nerveDifferentialRank A B n
  have hOut := nerveDifferentialRank A B n
  omega

private lemma cohomologyOfFiniteGoodCover (hU : GoodCover U) :
    (∀ (F : Type) [Field F] (n : ℕ), FiniteDimensional F (Absolute F X (n : ℤ))) ∧
    (∀ (F : Type) [Field F] (n : ℕ), Fintype.card ι ≤ n → IsZero (Absolute F X (n : ℤ))) ∧
    (∀ n : ℕ, Module.finrank ℚ (Absolute ℚ X (n : ℤ)) =
      Module.finrank ℝ (Absolute ℝ X (n : ℤ))) := by
  constructor
  · intro F _ n
    let A := chosenModel F hU
    letI := nerveFinite F A.2.2 n
    letI : FiniteDimensional F (A.2.2.complex.sc n).X₂ := by
      change FiniteDimensional F (A.2.2.complex.X n)
      infer_instance
    letI : FiniteDimensional F (A.2.2.complex.homology n) :=
      P202.Homology.EulerPoincare.shortComplexHomologyFinite (A.2.2.complex.sc n)
    exact (nerveCohomologyEquiv F A.2.1 A.2.2 n).symm.finiteDimensional
  constructor
  · intro F _ n hn
    let A := chosenModel F hU
    have h := ShortComplex.isZero_homology_of_isZero_X₂ (A.2.2.complex.sc n)
      (nerveZero F A.2.2 n hn)
    letI : Subsingleton (A.2.2.complex.homology n) := ModuleCat.isZero_iff_subsingleton.mp h
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (nerveCohomologyEquiv F A.2.1 A.2.2 n).injective.subsingleton
  · intro n
    let A := chosenModel ℚ hU
    let B := chosenModel ℝ hU
    rw [(nerveCohomologyEquiv ℚ A.2.1 A.2.2 n).finrank_eq,
      (nerveCohomologyEquiv ℝ B.2.1 B.2.2 n).finrank_eq]
    exact nerveHomologyRank A.2.2 B.2.2 n

end Dimension

private def cohomologyHomologyDual (F : Type) [Field F] (X : TopCat.{w}) (n : ℤ) :
    Absolute F X n ≃ₗ[F] Module.Dual F (homology F F X n) :=
  LinearEquiv.ofBijective (Cohomology.Spec.eval F X n)
    (P202.UniversalCoefficients.evaluation_bijective F (ordinaryComplex F F X) n)

private lemma homologyFiniteOfCohomology (F : Type) [Field F] (X : TopCat.{w}) (n : ℤ)
    [FiniteDimensional F (Absolute F X n)] :
    FiniteDimensional F (homology F F X n) ∧
      Module.finrank F (homology F F X n) = Module.finrank F (Absolute F X n) := by
  let e := cohomologyHomologyDual F X n
  letI := e.finiteDimensional
  exact ⟨(Module.finite_dual_iff F).mp inferInstance, (Subspace.dual_finrank_eq).symm.trans
    e.finrank_eq.symm⟩

theorem finiteBetti : Spec.finiteBetti_type.{u} := by
  classical
  intro d M _ _ S g
  obtain ⟨ι, hι, horder, U, hU⟩ := finiteGoodCover S g
  letI := hι
  letI := horder
  obtain ⟨hfinite, hzero, hrank⟩ := cohomologyOfFiniteGoodCover hU
  have hcoh (F : Type) [Field F] (n : ℤ) : FiniteDimensional F (Absolute F (TopCat.of M) n) := by
    cases n with
    | ofNat n => exact hfinite F n
    | negSucc n =>
      letI := ModuleCat.isZero_iff_subsingleton.mp
        ((Geo0702.Cohomology.negativeDegrees F).1 (TopCat.of M) (Int.negSucc n) (by omega)).2
      infer_instance
  have hhom (F : Type) [Field F] (n : ℤ) :
      FiniteDimensional F (homology F F (TopCat.of M) n) ∧
      Module.finrank F (homology F F (TopCat.of M) n) =
        Module.finrank F (Absolute F (TopCat.of M) n) := by
    letI := hcoh F n
    exact homologyFiniteOfCohomology F _ n
  have hvanish (F : Type) [Field F] (n : ℕ) (hn : Fintype.card ι ≤ n) :
      IsZero (homology F F (TopCat.of M) (n : ℤ)) := by
    letI := ModuleCat.isZero_iff_subsingleton.mp (hzero F n hn)
    let e := cohomologyHomologyDual F (TopCat.of M) (n : ℤ)
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ((Module.subsingleton_dual_iff F).mp e.symm.injective.subsingleton)
  have hQ : HomologyFiniteType ℚ M :=
    ⟨fun n => (hhom ℚ n).1, Fintype.card ι, hvanish ℚ⟩
  refine ⟨hQ, fun n => ⟨(hhom ℚ n).1, (hhom ℝ n).1, hcoh ℚ n, hcoh ℝ n⟩,
    ⟨Fintype.card ι, fun n hn => ⟨hvanish ℚ n hn, hvanish ℝ n hn, hzero ℚ n hn, hzero ℝ n hn⟩⟩,
    ?_, ?_⟩
  · intro n
    refine ⟨(hhom ℚ n).2, ?_, (hhom ℝ n).2.symm⟩
    cases n with
    | ofNat n => exact hrank n
    | negSucc n =>
      have hneg : (Int.negSucc n) < 0 := by omega
      letI := ModuleCat.isZero_iff_subsingleton.mp
        ((Geo0702.Cohomology.negativeDegrees ℚ).1 (TopCat.of M) (Int.negSucc n) hneg).2
      letI := ModuleCat.isZero_iff_subsingleton.mp
        ((Geo0702.Cohomology.negativeDegrees ℝ).1 (TopCat.of M) (Int.negSucc n) hneg).2
      rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  · unfold topologicalEuler homologicalEuler
    congr 1
    funext n
    rw [← hrank n, (hhom ℚ (n : ℤ)).2]

end Geo0702.FiniteBetti
