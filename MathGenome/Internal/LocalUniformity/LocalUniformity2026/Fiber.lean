import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Fiber
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.State
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.NormalSublattice
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped BigOperators

namespace LocalUniformity.Fiber

open FiberSpec StateSpec
open FilteredLieGroup (AdaptedPolynomial)

universe u v
noncomputable section
set_option linter.checkUnivs false
set_option linter.style.haveILetI false

def extension := @FiberSpec.extension

theorem cover : coverStatement.{u,v} := by
  intro s k
  obtain ⟨C, hC⟩ := NormalSublattice.cover.{u,v} s k
  refine ⟨C, ?_⟩
  intro G d M Q X T B F a hnil hM hB A
  classical
  have he (i j : Fin d) : RationalEntryHeightAtMost (B.basis.repr (B.basis i) j) M := by
    classical
    by_cases hij : i = j
    · subst j
      refine ⟨1, by simp, ?_⟩
      simpa [rationalHeight] using (show (1 : ℝ) ≤ M by exact_mod_cast hM)
    · refine ⟨0, by simp [Ne.symm hij], ?_⟩
      simpa [rationalHeight] using (show (1 : ℝ) ≤ M by exact_mod_cast hM)
  obtain ⟨Ystar, Yplus, Bs, Bp, heS, heP, hstar, hplus, hnorm, hfin, hgrid, hBs, hBp, _, _,
    hrBs, hrBp, hindex, hper, hperiodic, E, m, hm, hmb, hE, decode, hdecode⟩ := hC G d M X B B.basis hnil hM hB he A.denominator A.denominator_pos
  let D := k.factorial * (Ystar.lattice.subgroupOf Yplus.lattice).index
  letI := hfin
  have hcoeff (p : ↑T.labels) (m : ℤ) :
      ChartSpec.logCoords B.basis (FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) (m : ℝ)) ∈
        GridsSpec.DenominatorGrid d A.denominator := by
    intro i
    choose z hz using fun j => A.rationalγ p j i
    refine ⟨∑ j : Fin (k + 1), m ^ (j : ℕ) * z j, ?_⟩
    unfold ChartSpec.logCoords FilteredLieGroup.AdaptedPolynomial.eval
    rw [(Bch.diffeomorphism G).1 _]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hz,
      Int.cast_sum, Int.cast_mul, Int.cast_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    field_simp [show (A.denominator : ℝ) ≠ 0 by exact_mod_cast A.denominator_pos.ne']
  have hsamples (p : ↑T.labels) (m : ℤ) : FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) (m : ℝ) ∈ Yplus.lattice := by
    have h := (hgrid _ (hcoeff p m)).1
    change G.exp (B.basis.equivFun.symm (B.basis.equivFun (G.log _))) ∈ Yplus.lattice at h
    rw [LinearEquiv.symm_apply_apply] at h
    rw [show G.exp (G.log (FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) (m : ℝ))) =
      FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) (m : ℝ) from (Bch.diffeomorphism G).2.1 _] at h
    exact h
  have htab (p : ↑T.labels) : _ := hdecode (A.γ p) (Or.inl (A.rationalγ p))
  choose z hz hcode using htab
  refine ⟨{
    star := Ystar.lattice
    plus := Yplus.lattice
    starLattice := Ystar.isLattice
    star_le := hstar
    le_plus := hplus
    normal := hnorm
    period := D
    period_pos := Nat.mul_pos (Nat.factorial_pos _) (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite))
    samples := hsamples
    periodic := fun p => hperiodic _ ⟨⟨A.γ p, rfl⟩, fun m => by simpa only [one_mul] using hsamples p m⟩
    modulus := m
    modulus_pos := hm
    code := fun p j i => (z p j i : ZMod m)
    decode := decode
    decode_code := fun p m => congrFun (hcode p) m
  }, hper, hmb⟩

variable {G : NilpotentLieGroup.{u,v}} {k d Q : ℕ} {X : FilteredNilmanifold G k}
  {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
  {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
  {A : Family T B F a Q} (L : Cover A)

private theorem period_modEq {U : Type*} [Group U] {Δ : Subgroup U} {D : ℕ}
    {g : ℤ → U} (h : NormalSublatticeSpec.HasPeriod Δ D g) {x y : ℤ}
    (he : x ≡ y [ZMOD (D : ℤ)]) :
    QuotientGroup.mk (s := Δ) (g x) = QuotientGroup.mk (s := Δ) (g y) := by
  obtain ⟨j, hj⟩ := he.dvd
  let f : ℤ → U ⧸ Δ := fun n => QuotientGroup.mk (g n)
  have hp : Function.Periodic f (D : ℤ) := h
  have hh := hp.int_mul j x
  have hy : x + j * (D : ℤ) = y := by linarith [mul_comm j (D : ℤ)]
  exact (hy ▸ hh).symm

private theorem rightCoset {u y z : G.G}
    (h : QuotientGroup.mk (s := L.star) y = QuotientGroup.mk (s := L.star) z) :
    QuotientGroup.mk (s := X.lattice) (u * y) = QuotientGroup.mk (s := X.lattice) (u * z) := by
  rw [QuotientGroup.eq] at h ⊢
  simpa [mul_assoc] using L.star_le h

private theorem inclAdapted (h : A.model.Y.AdaptedPolynomial) :
    ∃ g : X.AdaptedPolynomial, ∀ n : ℤ, (AdaptedPolynomial.eval g) (n : ℝ) = A.model.incl ((AdaptedPolynomial.eval h) (n : ℝ)) := by
  let g : ℤ → G.G := fun n => A.model.incl ((AdaptedPolynomial.eval h) (n : ℝ))
  have he : ∀ l (hs : List ℤ) n,
      WordSpec.differences hs (fun m : ℤ => A.model.incl (l m)) n =
        A.model.incl (WordSpec.differences hs l n) := by
    intro l hs
    induction hs with
    | nil => intro n; rfl
    | cons x hs ih =>
      intro n
      simp [WordSpec.differences, WordSpec.difference, ih]
  have hg : ∀ j n, WordSpec.differences (List.replicate j (1 : ℤ)) g n ∈ X.layer j := by
    intro j n
    rw [show g = (fun m : ℤ => A.model.incl ((AdaptedPolynomial.eval h) (m : ℝ))) from rfl, he]
    apply A.model.layer_le j
    refine ⟨_, ?_, rfl⟩
    change _ ∈ A.model.Y.toFilteredLieGroup.layer j
    simpa only [List.length_replicate] using Word.integerDifferences _ _ _ _ ⟨h, rfl⟩ (List.replicate j (1 : ℤ)) n
  obtain ⟨f, ⟨had, hp⟩, _⟩ := (Word.integerExtension G k X.toFilteredLieGroup g).mp hg
  obtain ⟨poly, rfl⟩ := had
  exact ⟨poly, hp⟩

private theorem adapted_const (z : G.G) : X.IsAdapted (fun _ => z) := by
  let h : X.AdaptedPolynomial :=
    ⟨fun i => if i = 0 then G.log z else 0, fun i => by
      split
      · subst i
        change G.exp (G.log z) ∈ X.layer 0
        simp [X.layer_zero]
      · change G.exp 0 ∈ X.layer _
        rw [(ExpDerivative.exponential G).1.1]
        exact Subgroup.one_mem _⟩
  refine ⟨h, funext fun t => ?_⟩
  simpa [h, AdaptedPolynomial.eval] using (Bch.diffeomorphism G).2.1 z

private theorem hullIntegral {U : Type*} [TopologicalSpace U]
    [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (I : ShortInterval) (f : U → IntervalSample I) (hf : Continuous f)
    (hmem : ∀ z, f z ∈ AtomSpec.atomSet F I) (hF : ∀ x, ‖F x‖ ≤ 1) :
    (fun n => ∫ z, f z n ∂μ) ∈ AtomSpec.closedAtomHull F I := by
  have hfi : Integrable f μ := by
    apply Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable 1
    filter_upwards with z
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    obtain hz | ⟨c, g, hc, he⟩ := hmem z
    · simp [Set.mem_singleton_iff.mp hz]
    · intro n
      rw [he]
      change ‖c * F _‖ ≤ 1
      rw [norm_mul]
      simpa using mul_le_mul hc (hF _) (norm_nonneg _) zero_le_one
  have h := (Convex.closure (convex_convexHull ℝ (AtomSpec.atomSet F I))).integral_mem
    isClosed_closure (Filter.Eventually.of_forall fun z => subset_closure (subset_convexHull ℝ _ (hmem z))) hfi
  have he : (∫ z, f z ∂μ) = (fun n => ∫ z, f z n ∂μ) := by
    funext n
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↑I.integers => ℂ) n).integral_comp_comm hfi).symm
  simpa only [he, AtomSpec.closedAtomHull, AtomSpec.atomConvexHull] using h

private theorem shiftedContinuous (hF : Continuous F) (u : G.G) (y : L.plus) :
    Continuous (ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F u y) := by
  apply (QuotientGroup.isQuotientMap_mk (Intersection L)).continuous_iff.mpr
  rw [show (ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F u y) ∘
      QuotientGroup.mk = fun x => F (QuotientGroup.mk (u * A.model.incl x * (y : G.G))) from
    funext (ShiftedTest.representative _ _ _ _ L.star_le L.le_plus L.normal _ le_rfl F u y)]
  exact hF.comp (QuotientGroup.continuous_mk.comp
      ((continuous_mul_const (y : G.G)).comp
        ((continuous_const_mul u).comp A.model.embedding.continuous)))

private theorem fibreIntegrand (u : G.G) (y : L.plus) (x : A.model.H.G) (z : Fibre L) :
    ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F u y
      (StateSpec.fibrePoint (Intersection L) A.K x z) =
        F (QuotientGroup.mk (u * A.model.incl (x * (z.out : A.model.H.G)) * (y : G.G))) :=
  ShiftedTest.representative _ _ _ _ L.star_le L.le_plus L.normal _ le_rfl F u y _

private theorem decoratedHull (hFc : Continuous F) (hF : ∀ x, ‖F x‖ ≤ 1)
    (ν : @Measure (Fibre L) (borel _)) (hν : FibreProbability (Intersection L) A.K ν)
    (I : ShortInterval) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (e γ : ℝ → G.G) (he : X.IsAdapted e) (hγ : X.IsAdapted γ)
    (hs : ∀ n : ℤ, γ n ∈ L.plus) (h : A.model.Y.AdaptedPolynomial) :
    (fun n : ↑I.integers => c * ∫ z, F (QuotientGroup.mk
      (e (n.val : ℝ) * A.model.incl ((AdaptedPolynomial.eval h) (n.val : ℝ) * (z.out : A.model.H.G)) *
        γ (n.val : ℝ))) ∂ν) ∈ AtomSpec.closedAtomHull F I := by
  letI : MeasurableSpace (Fibre L) := borel _
  letI : BorelSpace (Fibre L) := ⟨rfl⟩
  letI : IsProbabilityMeasure ν := hν.1.1
  let f (z : Fibre L) (n : ↑I.integers) := c * F (QuotientGroup.mk
    (e (n.val : ℝ) * A.model.incl ((AdaptedPolynomial.eval h) (n.val : ℝ) * (z.out : A.model.H.G)) *
      γ (n.val : ℝ)))
  have hf : Continuous f := by
    apply continuous_pi
    intro n
    let y : L.plus := ⟨γ (n.val : ℝ), hs n.val⟩
    have eq : (fun z => f z n) = fun z => c *
        ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F (e (n.val : ℝ)) y
          (fibrePoint (Intersection L) A.K ((AdaptedPolynomial.eval h) (n.val : ℝ)) z) := by
      funext z
      rw [fibreIntegrand L (e (n.val : ℝ)) y]
    rw [eq]
    exact continuous_const.mul ((shiftedContinuous L hFc _ y).comp
        (State.fibreContinuous (Intersection L) A.K _))
  have hmem (z : Fibre L) : f z ∈ AtomSpec.atomSet F I := by
    apply Set.mem_union_right
    let mulAdapt := (Word.adaptedGroup G k X.toFilteredLieGroup).2.1
    obtain ⟨poly, hpoly⟩ := inclAdapted h
    obtain ⟨g, hg⟩ := mulAdapt _ _ (mulAdapt _ _ (mulAdapt _ _ he (show X.IsAdapted (AdaptedPolynomial.eval poly) from ⟨poly, rfl⟩))
      (adapted_const (A.model.incl (z.out : A.model.H.G)))) hγ
    refine ⟨c, g, hc, ?_⟩
    funext n
    simp [f, sampleOn, AtomSpec.nilsequence, hg, hpoly, map_mul, mul_assoc]
  convert hullIntegral ν I f hf hmem hF using 1
  funext n
  exact (integral_const_mul c _).symm

theorem extend : extensionStatement.{u,v} := by
  intro G k d Q X T B F a hFc hF A L hP
  obtain ⟨ν, hν⟩ := State.intersectionFibreProbability X A.model.Y A.model.incl A.model.lattice_eq
    A.K A.rationalK L.star L.star_le L.starLattice
  obtain ⟨lift, hlift⟩ := A.adaptedβ
  let b (p : ↑T.labels) := Nat.gcdA p.val L.period
  have hb (p : ↑T.labels) : (p.val : ℤ) * b p ≡ 1 [ZMOD (L.period : ℤ)] := by
    have hlt : L.period < p.val := by exact_mod_cast hP.trans_le (T.band p).1
    have hcop : p.val.Coprime L.period :=
      (T.prime p).coprime_iff_not_dvd.mpr (fun hd =>
        (not_le_of_gt hlt) (Nat.le_of_dvd L.period_pos hd))
    simpa [b, hcop.gcd_eq_one] using Int.gcd_a_modEq p.val L.period
  haveI : A.K.Normal := A.normal
  refine ⟨ν, lift, b, hν, hlift, hb, ?_, ?_, ?_⟩
  · intro p
    convert decoratedHull L hFc hF ν hν (localWindow T p) (A.c p) (A.scalarBound p)
      (AdaptedPolynomial.eval (A.E p)) (AdaptedPolynomial.eval (A.γ p)) ⟨A.E p, rfl⟩ ⟨A.γ p, rfl⟩ (L.samples p) (A.h p) using 1
    funext n
    let e := (AdaptedPolynomial.eval (A.E p)) (n.val : ℝ)
    let y : L.plus := ⟨(AdaptedPolynomial.eval (A.γ p)) (n.val : ℝ), L.samples p n.val⟩
    let Test := ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F e y
    change A.c p * fibreAverage _ _ ν Test (QuotientGroup.mk ((AdaptedPolynomial.eval (A.h p)) (n.val : ℝ))) = _
    rw [(State.quotientRepresentative _ _ ν hν Test (shiftedContinuous L hFc e y) _).1]
    unfold fibreIntegral
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fibreIntegrand L e y ((AdaptedPolynomial.eval (A.h p)) (n.val : ℝ)))
  · intro p
    have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast (T.prime p).ne_zero
    have he := Word.affine G k X.toFilteredLieGroup (1 / (p.val : ℝ))
      (-(T.r p : ℝ) / p.val) _ ⟨A.E p, rfl⟩
    have hγ := Word.affine G k X.toFilteredLieGroup (b p : ℝ)
      (-(b p : ℝ) * T.r p) _ ⟨A.γ p, rfl⟩
    have he' : X.IsAdapted (fun t => (AdaptedPolynomial.eval (A.E p)) ((t - (T.r p : ℝ)) / p.val)) := by
      have hEq : (fun t : ℝ => AdaptedPolynomial.eval (A.E p) (1 / (p.val : ℝ) * t + -(T.r p : ℝ) / p.val)) =
          (fun t : ℝ => AdaptedPolynomial.eval (A.E p) ((t - (T.r p : ℝ)) / p.val)) := by
        funext t
        congr 1
        ring
      exact hEq ▸ he
    have hγ' : X.IsAdapted (fun t => (AdaptedPolynomial.eval (A.γ p)) ((b p : ℝ) * (t - (T.r p : ℝ)))) := by
      have hEq : (fun t : ℝ => AdaptedPolynomial.eval (A.γ p) ((b p : ℝ) * t + -(b p : ℝ) * T.r p)) =
          (fun t : ℝ => AdaptedPolynomial.eval (A.γ p) ((b p : ℝ) * (t - (T.r p : ℝ)))) := by
        funext t
        congr 1
        ring
      exact hEq ▸ hγ
    have hs (n : ℤ) : (AdaptedPolynomial.eval (A.γ p)) ((b p : ℝ) * ((n : ℝ) - (T.r p : ℝ))) ∈ L.plus := by
      exact_mod_cast L.samples p (b p * (n - (T.r p : ℤ)))
    convert decoratedHull L hFc hF ν hν (fullWindow T) (A.c p) (A.scalarBound p)
      _ _ he' hγ' hs lift using 1
    funext n
    simp only [sampleOn, FiberSpec.extension, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  · intro p m
    rw [State.averagedAtomQuotient A _ _ L.samples L.star_le L.le_plus L.normal hFc ν hν]
    let n : ℤ := (T.r p : ℤ) + (p.val : ℤ) * m
    have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast (T.prime p).ne_zero
    have hn : (n : ℝ) = gridSubstitution T p (m : ℝ) := by push_cast [n, gridSubstitution]; rfl
    have he : ((n : ℝ) - (T.r p : ℝ)) / p.val = (m : ℝ) := by
      rw [hn, gridSubstitution]
      field_simp
      ring
    have hm : b p * (n - (T.r p : ℤ)) ≡ m [ZMOD (L.period : ℤ)] := by
      simpa [n, mul_assoc, mul_comm (b p) (p.val : ℤ), ← mul_assoc] using (hb p).mul_right m
    have hcos := period_modEq (L.periodic p) hm
    let e := (AdaptedPolynomial.eval (A.E p)) (m : ℝ)
    let y : L.plus := ⟨(AdaptedPolynomial.eval (A.γ p)) (m : ℝ), L.samples p m⟩
    let Test := ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F e y
    change FiberSpec.extension A L ν lift b p n =
      A.c p * quotientAverage _ _ ν Test (QuotientGroup.mk (A.β (gridSubstitution T p (m : ℝ))))
    rw [← hn, ← hlift, (State.quotientRepresentative _ _ ν hν Test
      (shiftedContinuous L hFc e y) ((AdaptedPolynomial.eval lift) (n : ℝ))).2]
    unfold FiberSpec.extension fibreIntegral
    rw [he]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    exact (congrArg F (rightCoset L hcos)).trans
      (fibreIntegrand L e y ((AdaptedPolynomial.eval lift) (n : ℝ)) z).symm

theorem liftIndependent : liftIndependentStatement.{u,v} := by
  intro G k d Q X T B F a hF A L ν hν l₁ l₂ hl b p n
  letI : A.K.Normal := A.normal
  let e := AdaptedPolynomial.eval (A.E p) (((n : ℝ) - (T.r p : ℝ)) / (p.val : ℝ))
  let j := b p * (n - (T.r p : ℤ))
  let y : L.plus := ⟨AdaptedPolynomial.eval (A.γ p) (j : ℝ), L.samples p j⟩
  let Test := ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F e y
  have he (l : A.model.Y.AdaptedPolynomial) :
      FiberSpec.extension A L ν l b p n =
        A.c p * fibreIntegral (Intersection L) A.K ν Test (AdaptedPolynomial.eval l (n : ℝ)) := by
    unfold FiberSpec.extension fibreIntegral
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall
      (fun z => (fibreIntegrand L e y (AdaptedPolynomial.eval l (n : ℝ)) z).symm)
  have hr := fun (l : A.model.Y.AdaptedPolynomial) => (State.quotientRepresentative (Intersection L) A.K ν hν Test
    (shiftedContinuous L hF e y) (AdaptedPolynomial.eval l (n : ℝ))).2
  rw [he, he, ← hr l₁, ← hr l₂, hl (n : ℝ)]

open private chainDistance_le_stepCost quotientDistance_le stepCost_mul_right
  stepCost_comm budget_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private continuous_of_quotientDistance_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.State

private theorem boundedLogChange {M W C₁ C₂ : ℕ}
    (hM : 1 ≤ M)
    (hchart : ∃ D, ChartSpec.BoundedMap d M D C₁
      (fun x : Fin 2 × Fin d → ℝ => ChartSpec.logCoords B.basis
        (G.exp (ChartSpec.fromCoords B.basis (fun i => x (0,i))) *
          G.exp (ChartSpec.fromCoords B.basis (fun i => x (1,i))))))
    (hstep : ∀ g : G.G, ‖ChartSpec.logCoords B.basis g‖ ≤ 1 →
      B.stepCost 1 g ≤ ChainMetricSpec.budget d W C₂ * ‖ChartSpec.logCoords B.basis g‖)
    {x y : G.G} (hx : ‖ChartSpec.logCoords B.basis x‖ ≤ (M : ℝ))
    (hy : ‖ChartSpec.logCoords B.basis y‖ ≤ (M : ℝ))
    {δ : ℝ} (hxy : ‖ChartSpec.logCoords B.basis x - ChartSpec.logCoords B.basis y‖ ≤ δ)
    (hδ : ChainMetricSpec.budget d M C₁ * δ ≤ 1) :
    B.chainDistance x y ≤ ChainMetricSpec.budget d W C₂ * (ChainMetricSpec.budget d M C₁ * δ) := by
  obtain ⟨D, polys, _, _, _, _, hd⟩ := hchart
  let pair (a b : Fin d → ℝ) (i : Fin 2 × Fin d) := if i.1 = 0 then a i.2 else b i.2
  let a := ChartSpec.logCoords B.basis x
  let b := ChartSpec.logCoords B.basis y
  let f (z : Fin 2 × Fin d → ℝ) := ChartSpec.logCoords B.basis
    (G.exp (ChartSpec.fromCoords B.basis (fun i => z (0,i))) *
     G.exp (ChartSpec.fromCoords B.basis (fun i => z (1,i))))
  have hn : (0 : ℝ) ≤ M := by positivity
  have hb (c : Fin d → ℝ) (hc : ‖c‖ ≤ (M : ℝ)) :
      pair c (-b) ∈ Metric.closedBall 0 (M : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hn).2
    intro i
    by_cases hi : i.1 = 0
    · simpa [pair, hi] using (norm_le_pi_norm c i.2).trans hc
    · simpa [pair, hi, b] using (norm_le_pi_norm (ChartSpec.logCoords B.basis y) i.2).trans hy
  have hd' (z : Fin 2 × Fin d → ℝ) (hz : z ∈ Metric.closedBall 0 (M : ℝ)) :
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ ChainMetricSpec.budget d M C₁ := by
    obtain ⟨_, L, hL, hL'⟩ := hd z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    exact ⟨hL.differentiableAt, hL.fderiv.symm ▸ hL'⟩
  have hdist : ‖pair a (-b) - pair b (-b)‖ ≤ δ := by
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hxy)).2
    intro i
    by_cases hi : i.1 = 0
    · simpa [pair, hi] using (norm_le_pi_norm (a - b) i.2).trans hxy
    · simp [pair, hi, (norm_nonneg _).trans hxy]
  have hm := (convex_closedBall (0 : Fin 2 × Fin d → ℝ) (M : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd' z hz).1) (fun z hz => (hd' z hz).2) (hb b hy) (hb a hx)
  have hfrom (g : G.G) : ChartSpec.fromCoords B.basis (ChartSpec.logCoords B.basis g) = G.log g :=
    B.basis.sum_repr _
  have hex (z : G.Algebra) : G.exp (-z) = (G.exp z)⁻¹ := by
    have h := Bch.integerPower G (G.exp z) (-1 : ℤ)
    simpa [NilpotentLieGroup.realPower, (Bch.diffeomorphism G).1 z] using h
  have hf (g : G.G) :
      f (pair (ChartSpec.logCoords B.basis g) (-b)) = ChartSpec.logCoords B.basis (g * y⁻¹) := by
    simp only [f, pair, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Pi.neg_apply]
    rw [hfrom, (Bch.diffeomorphism G).2.1]
    have hneg : ChartSpec.fromCoords B.basis (fun i => -b i) = -G.log y := by
      calc
        _ = -ChartSpec.fromCoords B.basis b := by simp [ChartSpec.fromCoords, neg_smul, Finset.sum_neg_distrib]
        _ = _ := congrArg Neg.neg (hfrom y)
    rw [hneg, hex, (Bch.diffeomorphism G).2.1]
  have hz : ChartSpec.logCoords B.basis (1 : G.G) = 0 := by
    have he := (Bch.diffeomorphism G).1 (0 : G.Algebra)
    rw [(ExpDerivative.exponential G).1.1] at he
    ext i
    simp [ChartSpec.logCoords, he]
  change ‖f (pair (ChartSpec.logCoords B.basis x) (-b)) -
    f (pair (ChartSpec.logCoords B.basis y) (-b))‖ ≤ _ at hm
  rw [hf x, hf y, mul_inv_cancel, hz, sub_zero] at hm
  have hfine := hm.trans (mul_le_mul_of_nonneg_left hdist (budget_nonneg d M C₁))
  calc
    B.chainDistance x y ≤ B.stepCost x y := chainDistance_le_stepCost B x y
    _ = B.stepCost 1 (x * y⁻¹) := by
      rw [← stepCost_mul_right B x y y⁻¹, mul_inv_cancel, stepCost_comm]
    _ ≤ ChainMetricSpec.budget d W C₂ * ‖ChartSpec.logCoords B.basis (x * y⁻¹)‖ :=
      hstep _ (hfine.trans hδ)
    _ ≤ _ := mul_le_mul_of_nonneg_left hfine (budget_nonneg d W C₂)

private def meshCode (M S : ℕ) (x : ℝ) (hx : |x| ≤ (M : ℝ)) : Fin (2 * M * S + 1) :=
  ⟨⌊(S : ℝ) * (x + M)⌋₊, by
    have hx' : (S : ℝ) * (x + M) ≤ ((2 * M * S : ℕ) : ℝ) := by
      push_cast
      nlinarith [(abs_le.mp hx).2, mul_nonneg (show (0 : ℝ) ≤ S by positivity)
        (sub_nonneg.mpr (abs_le.mp hx).2)]
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le hx')⟩

private theorem meshCode_error {M S : ℕ} (hS : 0 < S) {x y : ℝ}
    (hx : |x| ≤ (M : ℝ)) (hy : |y| ≤ (M : ℝ))
    (he : meshCode M S x hx = meshCode M S y hy) : |x - y| ≤ 1 / (S : ℝ) := by
  have h := congrArg Fin.val he
  change ⌊(S : ℝ) * (x + M)⌋₊ = ⌊(S : ℝ) * (y + M)⌋₊ at h
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 := Nat.floor_le (a := (S : ℝ) * (x + M)) (mul_nonneg hS'.le (by linarith [(abs_le.mp hx).1]))
  have h2 := Nat.floor_le (a := (S : ℝ) * (y + M)) (mul_nonneg hS'.le (by linarith [(abs_le.mp hy).1]))
  have h3 := Nat.lt_floor_add_one ((S : ℝ) * (x + M))
  have h4 := Nat.lt_floor_add_one ((S : ℝ) * (y + M))
  rw [← h] at h2 h4
  rw [abs_le]
  constructor
  · have hh : y - x ≤ 1 / (S : ℝ) := (le_div_iff₀ hS').2 (by nlinarith)
    linarith
  · exact (le_div_iff₀ hS').2 (by nlinarith)

private theorem powerChange {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (i : ℕ) :
    |x ^ i - y ^ i| ≤ (i : ℝ) * 2 ^ i * |x - y| := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ, show x ^ i * x - y ^ i * y =
      x ^ i * (x - y) + (x ^ i - y ^ i) * y by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    have ha := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hx i) (abs_nonneg (x - y))
    have hb := mul_le_mul ih hy (abs_nonneg y) (by positivity)
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 ^ i by positivity) (abs_nonneg (x-y))]

private theorem representativeSet {α β : Type*} [Fintype α] [Fintype β] (f : α → β) :
    ∃ R : Finset α, R.card ≤ Fintype.card β ∧ ∀ p, ∃ q ∈ R, f p = f q := by
  classical
  let S := (Finset.univ : Finset α).image f
  have hp (z : ↑S) : ∃ a : α, f a = z.val := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp z.property
    exact ⟨a, ha⟩
  choose pick hpick using hp
  refine ⟨(Finset.univ : Finset ↑S).image pick, Finset.card_image_le.trans ?_, ?_⟩
  · simpa using Finset.card_le_univ S
  · intro p
    let z : ↑S := ⟨f p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
    exact ⟨pick z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, (hpick z).symm⟩

private theorem extension_close (ν : @Measure (Fibre L) (borel _))
    (hν : FibreProbability (Intersection L) A.K ν) (hFc : Continuous F)
    (hF : ∀ x, ‖F x‖ ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ M * B.quotientDistance x y)
    (lift : A.model.Y.AdaptedPolynomial) (b : ↑T.labels → ℤ) (p q : ↑T.labels) (n : ℤ)
    (hright : QuotientGroup.mk (s := L.star) ((AdaptedPolynomial.eval (A.γ p)) (b p * (n - (T.r p : ℤ)) : ℤ)) =
      QuotientGroup.mk ((AdaptedPolynomial.eval (A.γ q)) (b q * (n - (T.r q : ℤ)) : ℤ))) :
    ‖FiberSpec.extension A L ν lift b p n - FiberSpec.extension A L ν lift b q n‖ ≤
      ‖A.c p - A.c q‖ + M * B.chainDistance
        ((AdaptedPolynomial.eval (A.E p)) (((n : ℝ) - T.r p) / p.val)) ((AdaptedPolynomial.eval (A.E q)) (((n : ℝ) - T.r q) / q.val)) := by
  letI : MeasurableSpace (Fibre L) := borel _
  letI : BorelSpace (Fibre L) := ⟨rfl⟩
  letI : IsProbabilityMeasure ν := hν.1.1
  let u (p : ↑T.labels) := (AdaptedPolynomial.eval (A.E p)) (((n : ℝ) - T.r p) / p.val)
  let y (p : ↑T.labels) : L.plus := ⟨_, L.samples p (b p * (n - (T.r p : ℤ)))⟩
  let w (z : Fibre L) := A.model.incl ((AdaptedPolynomial.eval lift) (n : ℝ) * (z.out : A.model.H.G))
  let f (p : ↑T.labels) (z : Fibre L) := F (QuotientGroup.mk (u p * w z * (y p : G.G)))
  have hi (p : ↑T.labels) : Integrable (f p) ν := by
    have hc : Continuous (f p) := by
      rw [show f p = _ from (funext (fibreIntegrand L (u p) (y p)
        ((AdaptedPolynomial.eval lift) (n : ℝ)))).symm]
      exact (shiftedContinuous L hFc (u p) (y p)).comp
        (State.fibreContinuous (Intersection L) A.K ((AdaptedPolynomial.eval lift) (n : ℝ)))
    exact .of_bound hc.stronglyMeasurable.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => hF _)
  have hnorm (p : ↑T.labels) : ‖∫ z, f p z ∂ν‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall fun z => hF
      (QuotientGroup.mk (u p * w z * (y p : G.G))))
  have hdiff : ‖(∫ z, f p z ∂ν) - ∫ z, f q z ∂ν‖ ≤ M * B.chainDistance (u p) (u q) := by
    rw [← integral_sub (hi p) (hi q)]
    have hpoint (z : Fibre L) : ‖f p z - f q z‖ ≤ M * B.chainDistance (u p) (u q) := by
      unfold f
      rw [rightCoset L hright]
      refine ((hLip _ _).trans (mul_le_mul_of_nonneg_left (quotientDistance_le B _ _) hM)).trans ?_
      change M * B.chainDistance (u p * w z * (y q : G.G)) (u q * w z * (y q : G.G)) ≤ _
      rw [mul_assoc, mul_assoc, ChainMetric.chainDistance_mul_right]
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall hpoint)
  change ‖A.c p * (∫ z, f p z ∂ν) - A.c q * (∫ z, f q z ∂ν)‖ ≤ _
  rw [show A.c p * (∫ z, f p z ∂ν) - A.c q * (∫ z, f q z ∂ν) =
      (A.c p - A.c q) * (∫ z, f p z ∂ν) + A.c q * ((∫ z, f p z ∂ν) - ∫ z, f q z ∂ν) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul]
  have hnon : 0 ≤ M * B.chainDistance (u p) (u q) := (norm_nonneg _).trans hdiff
  simpa using add_le_add (mul_le_mul_of_nonneg_left (hnorm p) (norm_nonneg _))
    (mul_le_mul (A.scalarBound q) hdiff (norm_nonneg _) zero_le_one)

set_option maxHeartbeats 1600000 in
theorem net : netStatement.{u,v} := by
  intro s k
  obtain ⟨D, C₁, chart⟩ := Chart.multiplication.{u,v} s
  obtain ⟨C₂, step⟩ := ChainMetric.singleStep.{u,v} s k
  refine ⟨C₁, C₂, ?_⟩
  intro G d M Q J X T B F a hnil hM hQM hJ hNV hV hPV hB hF hLip A L ν hν lift b H S
  classical
  let U := (k + 2) * 2 ^ (k + 1) * M
  let K₁ := ChainMetricSpec.budget d U C₁
  let K₂ := ChainMetricSpec.budget d M C₂
  let E : ℝ := (M : ℝ) * (k + 2) ^ 2 * 2 ^ (k + 3)
  have hH : H = (M : ℝ) * K₁ * K₂ := rfl
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hU : M ≤ U := by
    dsimp [U]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hK₁ : 1 ≤ K₁ := by
    unfold K₁ ChainMetricSpec.budget RationalOpsSpec.iteratedBudget
    exact_mod_cast Nat.one_le_pow _ _ (by positivity)
  have hK₂ : 1 ≤ K₂ := by
    unfold K₂ ChainMetricSpec.budget RationalOpsSpec.iteratedBudget
    exact_mod_cast Nat.one_le_pow _ _ (by positivity)
  have hH' : 0 ≤ H := by rw [hH]; positivity
  have hE : 1 ≤ E := by
    dsimp [E]
    have hp : (1 : ℝ) ≤ 2 ^ (k + 3) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm
      (one_le_pow₀ (by linarith [show (0 : ℝ) ≤ k by positivity]))) hp
  have hS : 4 * (1 + H) * (J : ℝ) * E ≤ (S : ℝ) := by
    convert Nat.le_ceil ((1 + H) * (J : ℝ) * (M : ℝ) * (k + 2) ^ 2 * 2 ^ (k + 5)) using 1
    dsimp [E]
    ring
  have hSp : (0 : ℝ) < S := lt_of_lt_of_le (by positivity) hS
  have hSp' : 0 < S := by exact_mod_cast hSp
  have hFc := continuous_of_quotientDistance_bound B F M (by positivity) hLip
  have hp (p : ↑T.labels) : 0 < (p.val : ℝ) := T.positiveP.trans_le (T.band p).1
  let α (p : ↑T.labels) := T.P / (p.val : ℝ)
  let β (p : ↑T.labels) := (T.r p : ℝ) / T.V
  have hα (p : ↑T.labels) : 0 ≤ α p ∧ α p ≤ 1 :=
    ⟨div_nonneg T.positiveP.le (hp p).le, (div_le_one (hp p)).2 (T.band p).1⟩
  have hβ (p : ↑T.labels) : 0 ≤ β p ∧ β p ≤ 2 := by
    constructor
    · exact div_nonneg (by positivity) T.positiveV.le
    · apply (div_le_iff₀ T.positiveV).2
      have h : (T.r p : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast (T.residue p).2
      linarith [(T.band p).2]
  -- Mesh the intercept using r/(2V) so that the input box remains [-M,M].
  let halfShift (p : ↑T.labels) := β p / 2
  choose v hv hlog using fun p => (A.smooth p).2.2
  let x (p : ↑T.labels) (j : Fin (k + 1)) (i : Fin d) := B.basis.repr (v p j) i
  have hx (p : ↑T.labels) (j : Fin (k + 1)) (i : Fin d) : |x p j i| ≤ (M : ℝ) :=
    (norm_le_pi_norm _ i).trans ((hv p j).trans (by exact_mod_cast hQM))
  letI : NeZero L.modulus := ⟨L.modulus_pos.ne'⟩
  letI : NeZero L.period := ⟨L.period_pos.ne'⟩
  have hRe (p : ↑T.labels) : |(A.c p).re| ≤ (M : ℝ) :=
    (Complex.abs_re_le_norm _).trans ((A.scalarBound p).trans hm)
  have hIm (p : ↑T.labels) : |(A.c p).im| ≤ (M : ℝ) :=
    (Complex.abs_im_le_norm _).trans ((A.scalarBound p).trans hm)
  have hScale (p : ↑T.labels) : |α p| ≤ (M : ℝ) := by
    rw [abs_of_nonneg (hα p).1]
    exact (hα p).2.trans hm
  have hShift (p : ↑T.labels) : |halfShift p| ≤ (M : ℝ) := by
    dsimp [halfShift]
    rw [abs_of_nonneg (by linarith [(hβ p).1])]
    linarith [(hβ p).2]
  let g (p : ↑T.labels) :=
    ((fun j i => meshCode M S (x p j i) (hx p j i)),
      (meshCode M S (A.c p).re ((Complex.abs_re_le_norm _).trans ((A.scalarBound p).trans hm)),
       meshCode M S (A.c p).im ((Complex.abs_im_le_norm _).trans ((A.scalarBound p).trans hm)),
       meshCode M S (α p) (by rw [abs_of_nonneg (hα p).1]; exact (hα p).2.trans hm),
       meshCode M S (halfShift p) (by dsimp [halfShift]; rw [abs_of_nonneg (by linarith [(hβ p).1])]; linarith [(hβ p).2])),
      L.code p, ((b p : ZMod L.period), (T.r p : ZMod L.period)))
  obtain ⟨R, hR, hrep⟩ := representativeSet g
  refine ⟨R, hR.trans ?_, ?_⟩
  · simp [← pow_mul]
    ring_nf
    exact le_rfl
  intro p
  obtain ⟨q, hq, hg⟩ := hrep p
  refine ⟨q, hq, ?_⟩
  intro n
  let t : ℝ := (n.val : ℝ) / T.V
  have hn : 0 < (n.val : ℝ) ∧ (n.val : ℝ) ≤ T.N := by
    simpa [fullWindow, ShortInterval.points] using (show (n.val : ℝ) ∈ (fullWindow T).points from by
      simpa only [ShortInterval.integers, ShortInterval.points, Finset.mem_Ioc, Set.mem_Ioc,
        Int.floor_lt, Int.le_floor] using n.property)
  have ht : 0 ≤ t ∧ t ≤ 2 := ⟨div_nonneg hn.1.le T.positiveV.le,
    (div_le_iff₀ T.positiveV).2 (by linarith [hn.2])⟩
  let z (p : ↑T.labels) := α p * (t - β p)
  have hz (p : ↑T.labels) : |z p| ≤ 2 := by
    rw [show |z p| = α p * |t - β p| by simp [z, abs_mul, abs_of_nonneg (hα p).1]]
    have hb : |t - β p| ≤ 2 := abs_le.mpr ⟨by linarith [(hβ p).2, ht.1], by linarith [(hβ p).1, ht.2]⟩
    simpa using mul_le_mul (hα p).2 hb (abs_nonneg _) zero_le_one
  have ha : |α p - α q| ≤ 1 / (S : ℝ) :=
    meshCode_error hSp' (hScale p) (hScale q) (congrArg (fun v => v.2.1.2.2.1) hg)
  have hb : |halfShift p - halfShift q| ≤ 1 / (S : ℝ) :=
    meshCode_error hSp' (hShift p) (hShift q) (congrArg (fun v => v.2.1.2.2.2) hg)
  have hdz : |z p - z q| ≤ 4 / (S : ℝ) := by
    rw [show z p - z q = (α p - α q) * (t - β p) + α q * (β q - β p) by dsimp [z]; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hα q).1, abs_sub_comm (β q) (β p),
      show β p - β q = 2 * (halfShift p - halfShift q) by dsimp [halfShift]; ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hb' : |t - β p| ≤ 2 := abs_le.mpr ⟨by linarith [(hβ p).2, ht.1], by linarith [(hβ p).1, ht.2]⟩
    calc
      _ ≤ 1 / (S : ℝ) * 2 + 1 * (2 * (1 / (S : ℝ))) :=
        add_le_add (mul_le_mul ha hb' (abs_nonneg _) (by positivity))
          (mul_le_mul (hα q).2 (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
            (by positivity) zero_le_one)
      _ = _ := by ring
  let e (p : ↑T.labels) := (AdaptedPolynomial.eval (A.E p)) (((n.val : ℝ) - (T.r p : ℝ)) / (p.val : ℝ))
  have hcoord (p : ↑T.labels) (i : Fin d) :
      ChartSpec.logCoords B.basis (e p) i = ∑ j : Fin (k + 1), z p ^ (j : ℕ) * x p j i := by
    have heval : ((((n.val : ℝ) - (T.r p : ℝ)) / (p.val : ℝ)) - 0) / (T.V / T.P) = z p := by
      dsimp [z, α, β, t]
      field_simp [ne_of_gt (hp p), ne_of_gt T.positiveV, ne_of_gt T.positiveP]
      ; ring
    have hl := hlog p (((n.val : ℝ) - (T.r p : ℝ)) / (p.val : ℝ))
    change G.log (e p) = ∑ j : Fin (k + 1), (((((n.val : ℝ) - (T.r p : ℝ)) / (p.val : ℝ)) - 0) / (T.V / T.P)) ^ (j : ℕ) • v p j at hl
    simp only [ChartSpec.logCoords, hl, heval, map_sum, map_smul,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, x]
  have hbox (p : ↑T.labels) : ‖ChartSpec.logCoords B.basis (e p)‖ ≤ (U : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [hcoord, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hjk (j : Fin (k+1)) : |z p| ^ (j : ℕ) ≤ (2 : ℝ) ^ (k + 1) :=
      (pow_le_pow_left₀ (abs_nonneg _) (hz p) _).trans (pow_le_pow_right₀ (by norm_num) j.isLt.le)
    calc
      ∑ j : Fin (k + 1), |z p ^ (j : ℕ) * x p j i|
          ≤ ∑ _j : Fin (k + 1), (2 : ℝ) ^ (k + 1) * M := by
        exact Finset.sum_le_sum fun j _ => by rw [abs_mul, abs_pow]; exact mul_le_mul (hjk j) (hx p j i) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        simp [U]
        rw [← mul_assoc]
        gcongr
        linarith
  have hδ : ‖ChartSpec.logCoords B.basis (e p) - ChartSpec.logCoords B.basis (e q)‖ ≤ E / (S : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    simp only [Pi.sub_apply, Real.norm_eq_abs, hcoord, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hR (j : Fin (k+1)) : (2 : ℝ) ^ (j : ℕ) ≤ 2 ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) j.isLt.le
    let D₀ : ℝ := 2 ^ (k + 1)
    have hd0 : 0 ≤ D₀ := by positivity
    have hjk (j : Fin (k+1)) : (j : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hterm (j : Fin (k+1)) :
        |z p ^ (j : ℕ) * x p j i - z q ^ (j : ℕ) * x q j i| ≤
          (D₀ + ((k : ℝ) * D₀) * 4 * M) / (S : ℝ) := by
      have hc : |x p j i - x q j i| ≤ 1 / (S : ℝ) :=
        meshCode_error hSp' (hx p j i) (hx q j i) (congrArg (fun v => v.1 j i) hg)
      rw [show z p ^ (j : ℕ) * x p j i - z q ^ (j : ℕ) * x q j i =
        z p ^ (j : ℕ) * (x p j i - x q j i) + (z p ^ (j : ℕ) - z q ^ (j : ℕ)) * x q j i by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul (z p ^ (j : ℕ)), abs_pow, abs_mul (z p ^ (j : ℕ) - z q ^ (j : ℕ))]
      have hp' := (pow_le_pow_left₀ (abs_nonneg _) (hz p) (j : ℕ)).trans (hR j)
      have hterm1 := mul_le_mul hp' hc (abs_nonneg _) hd0
      have hz' := (powerChange (hz p) (hz q) (j : ℕ)).trans
        (mul_le_mul (mul_le_mul (hjk j) (hR j) (by positivity) (by positivity)) hdz
          (abs_nonneg _) (by positivity))
      have hterm2 := mul_le_mul hz' (hx q j i) (abs_nonneg _) (by positivity)
      calc
        _ ≤ (2 : ℝ) ^ (k + 1) * (1 / (S : ℝ)) + k * 2 ^ (k + 1) * (4 / (S : ℝ)) * M :=
          add_le_add hterm1 hterm2
        _ = (D₀ + ((k : ℝ) * D₀) * 4 * M) / (S : ℝ) := by dsimp [D₀] ; ring
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hSp).mpr
    calc
      ((k : ℝ) + 1) * (D₀ + (k * D₀) * 4 * M) ≤ ((k : ℝ) + 2) ^ 2 * (D₀ * 4 * M) := by
        have hh : ((k : ℝ) + 1) * (1 + k * 4 * M) ≤ ((k : ℝ) + 2) ^ 2 * (4 * M) := by
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hm)]
        nlinarith [mul_le_mul_of_nonneg_left hh hd0]
      _ = E := by dsimp [E, D₀]; ring
  have hHK : K₁ ≤ H := by
    rw [hH]
    calc
      K₁ = 1 * K₁ * 1 := by ring
      _ ≤ _ := by gcongr
  have hsmall : K₁ * (E / (S : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hSp]
    refine (mul_le_mul_of_nonneg_right hHK (by positivity)).trans ?_
    have hbase : H ≤ 4 * (1 + H) * (J : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hj) hH']
    exact (mul_le_mul_of_nonneg_right hbase (by positivity)).trans hS
  have hchain := boundedLogChange (B := B) (M := U) (W := M) (C₁ := C₁) (C₂ := C₂)
    (hM.trans hU) ⟨D, (chart G d U B.basis hnil (hM.trans hU)
      (fun i j l => by
        obtain ⟨r, hr, hs⟩ := hB i j l
        exact ⟨r, hr, hs.trans (by exact_mod_cast hU)⟩)).1⟩
    (fun g hg => step G d M X B hnil hM hB g hg) (hbox p) (hbox q) hδ hsmall
  have hright : QuotientGroup.mk (s := L.star) ((AdaptedPolynomial.eval (A.γ p)) (b p * (n.val - (T.r p : ℤ)) : ℤ)) =
      QuotientGroup.mk ((AdaptedPolynomial.eval (A.γ q)) (b q * (n.val - (T.r q : ℤ)) : ℤ)) := by
    have hc : L.code p = L.code q := congrArg (fun v => v.2.2.1) hg
    have hb' : (b p : ZMod L.period) = (b q : ZMod L.period) :=
      congrArg (fun v => v.2.2.2.1) hg
    have hr : (T.r p : ZMod L.period) = (T.r q : ZMod L.period) :=
      congrArg (fun v => v.2.2.2.2) hg
    have hmod : b p * (n.val - (T.r p : ℤ)) ≡ (b q * (n.val - (T.r q : ℤ))) [ZMOD (L.period : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      push_cast
      rw [hb', hr]
    rw [period_modEq (L.periodic p) hmod, ← L.decode_code p, ← L.decode_code q, hc]
  have hscalar : ‖A.c p - A.c q‖ ≤ 2 / (S : ℝ) := by
    have h₁ : |(A.c p).re - (A.c q).re| ≤ 1 / (S : ℝ) :=
      meshCode_error hSp' (hRe p) (hRe q) (congrArg (fun v => v.2.1.1) hg)
    have h₂ : |(A.c p).im - (A.c q).im| ≤ 1 / (S : ℝ) :=
      meshCode_error hSp' (hIm p) (hIm q) (congrArg (fun v => v.2.1.2.1) hg)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im]
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  refine (extension_close L ν hν hFc hF (by positivity) hLip lift b p q n.val hright).trans ?_
  have hchain' : M * B.chainDistance (e p) (e q) ≤ H * (E / (S : ℝ)) := by
    rw [hH]
    convert mul_le_mul_of_nonneg_left hchain (show (0 : ℝ) ≤ M by positivity) using 1 ; ring
  have htiny : 2 / (S : ℝ) + H * (E / (S : ℝ)) ≤ 1 / (J : ℝ) := by
    rw [← mul_div_assoc, ← add_div, div_le_div_iff₀ hSp (by positivity)]
    simp only [one_mul]
    refine le_trans ?_ hS
    have hJE : 1 ≤ (J : ℝ) * E := one_le_mul_of_one_le_of_one_le hj hE
    have hh : H * E * (J : ℝ) ≤ 4 * H * ((J : ℝ) * E) := by
      convert mul_le_mul_of_nonneg_right (show H ≤ 4 * H by linarith) (show 0 ≤ (J : ℝ) * E by positivity) using 1 ; ring
    nlinarith
  exact (add_le_add hscalar hchain').trans htiny

end

end LocalUniformity.Fiber
