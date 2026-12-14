import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quad
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CentralFactorization
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CentralFactorization
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRectangle
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Sort
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace LocalUniformity.Quad

noncomputable section

universe u v

open InvSizeSpec InvRankDataSpec InvRectangleSpec QuadSpec
open Classical

private theorem shift_mem {H : Finset ℤ} {q : ShiftQuadruple}
    (hq : q ∈ additiveQuadruples H) (j : Fin 4) : shift q j ∈ H := by
  simp only [additiveQuadruples, Finset.mem_filter, Finset.mem_product] at hq
  fin_cases j
  · exact hq.1.1
  · exact hq.1.2.1
  · exact hq.1.2.2.1
  · exact hq.1.2.2.2

private theorem overlap_eq_interval (N : ℕ) (x : ℤ) :
    (interval N).filter (fun n => n + x ∈ interval N) =
      Finset.Icc (max 1 (1 - x)) (min (N : ℤ) ((N : ℤ) - x)) := by
  ext n
  simp only [interval, Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff]
  omega

private theorem overlap_eq_translate {N : ℕ} {x : ℤ}
    (hx : |x| ≤ (N : ℤ)) :
    let b := max 0 (-x)
    let m := ((N : ℤ) - |x|).toNat
    (interval N).filter (fun n => n + x ∈ interval N) =
      (interval m).map (Equiv.addRight b).toEmbedding := by
  intro b m
  rw [overlap_eq_interval]
  ext n
  have hm : (m : ℤ) = (N : ℤ) - |x| := Int.toNat_of_nonneg (sub_nonneg.mpr hx)
  simp only [Finset.mem_Icc, Finset.mem_map, interval, Equiv.toEmbedding_apply,
    hm]
  change (_ ∧ _) ↔ ∃ z : ℤ, (1 ≤ z ∧ z ≤ (N : ℤ) - |x|) ∧ z + b = n
  dsimp [b]
  rcases le_total 0 x with hx₀ | hx₀
  · rw [abs_of_nonneg hx₀, max_eq_left (by omega : -x ≤ 0),
      max_eq_left (by omega : 1 - x ≤ 1),
      min_eq_right (by omega : (N : ℤ) - x ≤ N)]
    simp
  · rw [abs_of_nonpos hx₀, max_eq_right (by omega : 0 ≤ -x),
      max_eq_right (by omega : 1 ≤ 1 - x),
      min_eq_left (by omega : (N : ℤ) ≤ N - x)]
    constructor
    · intro hn
      exact ⟨n + x, by omega, by omega⟩
    · rintro ⟨z, hz, rfl⟩
      omega

private theorem sum_on_overlap
    {N : ℕ} {x : ℤ} (hx : |x| ≤ (N : ℤ)) (K : ℤ → ℂ) :
    let b := max 0 (-x)
    let m := ((N : ℤ) - |x|).toNat
    ∑ n ∈ (interval N).filter (fun n => n + x ∈ interval N), K n =
      ∑ n ∈ interval m, K (n + b) := by
  dsimp only
  rw [overlap_eq_translate hx, Finset.sum_map]
  rfl

/-- The rectangle bound controls both the length of the overlap and the
average after translating it to a positive interval. -/
private theorem overlap_mean {N : ℕ} {x : ℤ} (hx : |x| ≤ (N : ℤ)) (hN : 0 < N)
    (K : ℤ → ℂ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hK : ∀ n, n ∈ interval N → n + x ∈ interval N → ‖K n‖ ≤ U)
    (hlarge : (N : ℝ) / V ≤
      ‖∑ n ∈ (interval N).filter (fun n => n + x ∈ interval N), K n‖) :
    let b := max 0 (-x)
    let m := ((N : ℤ) - |x|).toNat
    0 < m ∧ m ≤ N ∧ (N : ℝ) / (U * V) ≤ (m : ℝ) ∧
      1 / V ≤ ‖(∑ n ∈ interval m, K (n + b)) / (m : ℂ)‖ := by
  intro b m
  let I := (interval N).filter (fun n => n + x ∈ interval N)
  have hcard : I.card = m := by
    dsimp [I]
    rw [overlap_eq_translate hx, Finset.card_map]
    simp [interval, Int.card_Icc, m, max_eq_left (sub_nonneg.mpr hx)]
  have hsum : ‖∑ n ∈ I, K n‖ ≤ (m : ℝ) * U := by
    calc
      _ ≤ ∑ n ∈ I, ‖K n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ I, U := Finset.sum_le_sum fun n hn =>
        hK n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
      _ = _ := by simp [hcard]
  have hNV : (0 : ℝ) < (N : ℝ) / V := by positivity
  have hm₀ : 0 < m := by
    by_contra! hm
    have hm' : m = 0 := by omega
    rw [hm', Nat.cast_zero, zero_mul] at hsum
    exact (not_lt_of_ge (hlarge.trans hsum)) hNV
  have hmN : m ≤ N := by
    have hc := Finset.card_le_card (Finset.filter_subset (fun n => n + x ∈ interval N)
      (interval N))
    rw [← hcard]
    simpa [I, interval, Int.card_Icc] using hc
  refine ⟨hm₀, hmN, ?_, ?_⟩
  · apply (div_le_iff₀ (mul_pos hU hV)).mpr
    have h := (div_le_iff₀ hV).mp (hlarge.trans hsum)
    simpa [mul_assoc] using h
  · rw [norm_div, Complex.norm_natCast, ← sum_on_overlap hx K]
    apply (le_div_iff₀ (Nat.cast_pos.mpr hm₀)).mpr
    calc
      1 / V * (m : ℝ) ≤ (N : ℝ) / V := by
        rw [one_div, mul_comm, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmN) hV.le
      _ ≤ _ := hlarge

private theorem rectangle_shift_le {N : ℕ} {H : Finset ℤ} (hH : H ⊆ interval N)
    {q : ShiftQuadruple} (hq : q ∈ additiveQuadruples H) :
    |q.1 - q.2.2.2| ≤ (N : ℤ) := by
  have h₁ := Finset.mem_Icc.mp (hH (shift_mem hq 0))
  have h₄ := Finset.mem_Icc.mp (hH (shift_mem hq 3))
  change 1 ≤ q.1 ∧ q.1 ≤ (N : ℤ) at h₁
  change 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ (N : ℤ) at h₄
  rw [abs_le]
  omega

private theorem rectangle_factor_product {t : ℕ} (φ : ShiftTest.{u,v} t)
    (Y : ℤ → IntegerSequence) (q : ShiftQuadruple) (n x : ℤ) :
    let A : ℤ → IntegerSequence := fun h k => φ.eval h k * Y h k
    A q.1 n * A q.2.1 (n + x) * conjugate (A q.2.2.1 n * A q.2.2.2 (n + x)) =
      (φ.eval (shift q 0) n * φ.eval (shift q 1) (n + x) *
        conjugate (φ.eval (shift q 2) n * φ.eval (shift q 3) (n + x))) *
      (Y q.1 n * Y q.2.1 (n + x) * conjugate (Y q.2.2.1 n * Y q.2.2.2 (n + x))) := by
  change φ.eval q.1 n * Y q.1 n * (φ.eval q.2.1 (n + x) * Y q.2.1 (n + x)) *
      star (φ.eval q.2.2.1 n * Y q.2.2.1 n *
        (φ.eval q.2.2.2 (n + x) * Y q.2.2.2 (n + x))) = _
  simp only [show shift q 0 = q.1 from rfl, show shift q 1 = q.2.1 from rfl,
    show shift q 2 = q.2.2.1 from rfl, show shift q 3 = q.2.2.2 from rfl,
    conjugate, star_mul]
  ring

open private leftBracket_map layer_bracket from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

private theorem bracket_mem_lastSpace {G : NilpotentLieGroup.{u,v}}
    {t l : ℕ} (M : FilteredNilmanifold G t) (hl : 0 < l) (w : Fin l → ℕ)
    (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = t)
    (X : ∀ j, lieLayerSpace M (w j)) :
    (InvPolySpec.leftNestedBracket G l (fun j => (X j : G.Algebra)) : G.Algebra) ∈
      lastBracketSpace M l :=
  Submodule.subset_span ⟨hl, w, fun j => X j, fun j => ⟨hw j, (X j).property⟩, hs, rfl⟩

private theorem bracket_mem_layer {G : NilpotentLieGroup.{u,v}}
    {k l : ℕ} (M : FilteredNilmanifold G k) (w : Fin l → ℕ)
    (X : Fin l → G.Algebra) (hX : ∀ j, X j ∈ lieLayerSpace M (w j)) :
    (InvPolySpec.leftNestedBracket G l X : G.Algebra) ∈ lieLayerSpace M (∑ j, w j) := by
  induction l with
  | zero => simpa [InvPolySpec.leftNestedBracket] using (lieLayerSpace M 0).zero_mem
  | succ l ih =>
    cases l with
    | zero => simpa [InvPolySpec.leftNestedBracket] using hX 0
    | succ l =>
      rw [Fin.sum_univ_castSucc]
      exact layer_bracket
        (ih (fun j => w j.castSucc) (fun j => X j.castSucc) (fun j => hX j.castSucc))
        (hX (Fin.last (l + 1)))

private theorem bracket_mem_subalgebra {G : NilpotentLieGroup.{u,v}} {l : ℕ}
    (V : LieSubalgebra ℝ G.Algebra) (X : Fin l → G.Algebra) (hX : ∀ j, X j ∈ V) :
    (InvPolySpec.leftNestedBracket G l X : G.Algebra) ∈ V := by
  induction l with
  | zero => exact V.zero_mem
  | succ l ih =>
    cases l with
    | zero => exact hX 0
    | succ l =>
      exact V.lie_mem (ih (fun j => X j.castSucc) fun j => hX j.castSucc)
        (hX (Fin.last (l + 1)))

private def quotientProjection {G P : NilpotentLieGroup.{u,v}} {t : ℕ}
    (M : FilteredNilmanifold G t) (M' : FilteredNilmanifold P t)
    (p : Fin 4 → (P.Algebra →ₗ⁅ℝ⁆ G.Algebra))
    (hp : ∀ i b, ∀ Y ∈ lieLayerSpace M' i, p b Y ∈ lieLayerSpace M i) (i : ℕ) :
    lieLayerSpace M' i →ₗ[ℝ] (Fin 4 → CoefficientSpace M i) :=
  LinearMap.pi fun b => (coefficientProjection M i).comp
    (((p b).toLinearMap.comp (lieLayerSpace M' i).subtype).codRestrict
      (lieLayerSpace M i) (fun Y => hp i b Y Y.property))

/-- On the projected layer of the middle group, the signed bracket vanishes
whenever the product bracket lies in the central space tested by factorization. -/
private theorem signed_bracket_of_projected_middle
    {G P : NilpotentLieGroup.{u,v}} {t l : ℕ} (hl : 0 < l)
    (M : FilteredNilmanifold G t) (M' : FilteredNilmanifold P t)
    (hr : RankAtMost M l) (V : LieSubalgebra ℝ P.Algebra)
    (p : Fin 4 → (P.Algebra →ₗ⁅ℝ⁆ G.Algebra))
    (hp : ∀ i b, ∀ Y ∈ lieLayerSpace M' i, p b Y ∈ lieLayerSpace M i)
    (η : lastBracketSpace M l →ₗ[ℝ] ℝ)
    (w : Fin l → ℕ) (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = t)
    (hann : ∀ Y ∈ V, ∀ (Z : Fin 4 → lastBracketSpace M l),
      Y ∈ lieLayerSpace M' t → (∀ b, (Z b : G.Algebra) = p b Y) →
      signedFrequency η Z = 0)
    (X : ∀ j, Fin 4 → lieLayerSpace M (w j)) (Z : Fin 4 → lastBracketSpace M l)
    (hX : ∀ j, (fun b => coefficientProjection M (w j) (X j b)) ∈
      ((V.toSubmodule.comap (lieLayerSpace M' (w j)).subtype).map
        (quotientProjection M M' p hp (w j))))
    (hZ : ∀ b, (Z b : G.Algebra) =
      (InvPolySpec.leftNestedBracket G l (fun j => (X j b : G.Algebra)) : G.Algebra)) :
    signedFrequency η Z = 0 := by
  choose Y hY heq using fun j => Submodule.mem_map.mp (hX j)
  let W : P.Algebra := InvPolySpec.leftNestedBracket P l (fun j => (Y j : P.Algebra))
  apply hann W (bracket_mem_subalgebra V _ hY) Z
  · have hW := bracket_mem_layer M' w (fun j => (Y j : P.Algebra)) fun j => (Y j).property
    exact (congrArg (fun i => W ∈ lieLayerSpace M' i) hs).mp hW
  · intro b
    obtain ⟨br, hbr⟩ := InvRankAlgebra.bracketDescent G t M.toFilteredLieGroup l hl hr w hw hs
    let Yb (j : Fin l) : lieLayerSpace M (w j) :=
      ⟨p b (Y j), hp (w j) b (Y j) (Y j).property⟩
    have hq (j) : coefficientProjection M (w j) (Yb j) =
        coefficientProjection M (w j) (X j b) := congrFun (heq j) b
    have hEval := congrArg br (funext hq)
    rw [hZ, show p b W = _ from leftBracket_map (p b) l _]
    exact (hbr (fun j => X j b)).symm.trans (hEval.symm.trans (hbr Yb))

/-- A real vector-valued polynomial that takes values in a subspace has all
its coefficients in that subspace. -/
private theorem coeff_mem_of_eval_mem {E : Type u} [AddCommGroup E] [Module ℝ E]
    {t : ℕ} (V : Submodule ℝ E) (c : Fin (t + 1) → E)
    (hc : ∀ x : ℝ, (∑ i : Fin (t + 1), x ^ (i : ℕ) • c i) ∈ V) (i : Fin (t + 1)) :
    c i ∈ V := by
  apply (Submodule.Quotient.mk_eq_zero V).mp
  let b := Module.Basis.ofVectorSpace ℝ (E ⧸ V)
  apply b.repr.injective
  ext j
  let p : Polynomial ℝ :=
    ∑ k : Fin (t + 1), Polynomial.monomial (k : ℕ) (b.coord j (V.mkQ (c k)))
  have hp : p = 0 := by
    apply Polynomial.funext
    intro x
    have h := congrArg (b.coord j) ((Submodule.Quotient.mk_eq_zero V).mpr (hc x))
    simp only [← Submodule.mkQ_apply, map_zero, map_sum, map_smul, smul_eq_mul] at h
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_zero]
    simpa only [mul_comm] using h
  have hi : p.coeff i = b.coord j (V.mkQ (c i)) := by
    rw [show p = _ from rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · exact Polynomial.coeff_monomial_same ..
    · intro k _ hk
      exact Polynomial.coeff_monomial_of_ne _ (fun he => hk (Fin.ext he.symm))
    · simp
  change b.coord j (V.mkQ (c i)) = _
  rw [← hi, hp]
  simp

open private realizeBchGroup exp_neg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

/-- Realize a binary product with its component exponential maps. -/
private theorem realize_product (G P : NilpotentLieGroup.{u,v}) (s : ℕ)
    (hG : G.lowerCentral (s + 1) = ⊥) (hP : P.lowerCentral (s + 1) = ⊥) :
    ∃ (R : NilpotentLieGroup.{u,v}) (e : R.G ≃* (G.G × P.G))
      (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra)),
      Continuous e ∧ Continuous e.symm ∧ R.lowerCentral (s + 1) = ⊥ ∧
      ∀ x, e (R.exp x) = (G.exp (L x).1, P.exp (L x).2) := by
  let : NormedAddCommGroup G.Algebra := inferInstanceAs (NormedAddCommGroup G.Model)
  let : NormedSpace ℝ G.Algebra := inferInstanceAs (NormedSpace ℝ G.Model)
  let : FiniteDimensional ℝ G.Algebra := G.finiteDimensional
  let : NormedAddCommGroup P.Algebra := inferInstanceAs (NormedAddCommGroup P.Model)
  let : NormedSpace ℝ P.Algebra := inferInstanceAs (NormedSpace ℝ P.Model)
  let : FiniteDimensional ℝ P.Algebra := P.finiteDimensional
  obtain ⟨hGleft, hGright, hGexp, hGlog⟩ := Bch.diffeomorphism G
  obtain ⟨hPleft, hPright, hPexp, hPlog⟩ := Bch.diffeomorphism P
  let eG : G.Algebra ≃ₜ G.G :=
    ⟨⟨G.exp, G.log, hGleft, hGright⟩, hGexp.continuous, hGlog.continuous⟩
  let eP : P.Algebra ≃ₜ P.G :=
    ⟨⟨P.exp, P.log, hPleft, hPright⟩, hPexp.continuous, hPlog.continuous⟩
  let e := eG.prodCongr eP
  let pG := LieHom.fst ℝ G.Algebra P.Algebra
  let pP := LieHom.snd ℝ G.Algebra P.Algebra
  have hG' : LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hG
  have hP' : LieModule.lowerCentralSeries ℝ P.Algebra P.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hP
  have hs : LieModule.lowerCentralSeries ℝ (G.Algebra × P.Algebra) (G.Algebra × P.Algebra) s = ⊥ := by
    apply bot_unique
    intro z hz
    have hGz : pG z ∈ LieModule.lowerCentralSeries ℝ G.Algebra G.Algebra s :=
      LieIdeal.map_lowerCentralSeries_le (f := pG) s (LieIdeal.mem_map (f := pG) hz)
    have hPz : pP z ∈ LieModule.lowerCentralSeries ℝ P.Algebra P.Algebra s :=
      LieIdeal.map_lowerCentralSeries_le (f := pP) s (LieIdeal.mem_map (f := pP) hz)
    rw [hG', LieSubmodule.mem_bot] at hGz
    rw [hP', LieSubmodule.mem_bot] at hPz
    exact (LieSubmodule.mem_bot z).mpr (Prod.ext hGz hPz)
  have hm (x y : G.Algebra × P.Algebra) :
      e (BchPolynomialSpec.lawValue s x y) = e x * e y := by
    apply Prod.ext
    · change G.exp (pG (BchPolynomialSpec.lawValue s x y)) = G.exp x.1 * G.exp y.1
      rw [BchPolynomial.naturality s s hs hG' pG x y]
      exact BchPolynomial.exponential G s hG _ _
    · change P.exp (pP (BchPolynomialSpec.lawValue s x y)) = P.exp x.2 * P.exp y.2
      rw [BchPolynomial.naturality s s hs hP' pP x y]
      exact BchPolynomial.exponential P s hP _ _
  have hi (x : G.Algebra × P.Algebra) : e (-x) = (e x)⁻¹ :=
    Prod.ext (exp_neg G _) (exp_neg P _)
  have h₀ : e 0 = 1 :=
    Prod.ext (ExpDerivative.exponential G).1.1 (ExpDerivative.exponential P).1.1
  have hr (x : G.Algebra × P.Algebra) (t r : ℝ) :
      e ((t + r) • x) = e (t • x) * e (r • x) :=
    Prod.ext ((ExpDerivative.oneParameter G x.1).2 t r) ((ExpDerivative.oneParameter P x.2).2 t r)
  exact realizeBchGroup (LinearEquiv.refl ℝ (G.Algebra × P.Algebra)) e s hs hm hi h₀ hr

private theorem lattice_prod {G P : Type v} [Group G] [Group P]
    [TopologicalSpace G] [TopologicalSpace P] [IsTopologicalGroup G] [IsTopologicalGroup P]
    {Γ : Subgroup G} {Λ : Subgroup P} (hΓ : IsLattice Γ) (hΛ : IsLattice Λ) :
    IsLattice (Γ.prod Λ) := by
  letI := hΓ.1
  letI := hΛ.1
  letI := hΓ.2
  letI := hΛ.2
  constructor
  · exact (Homeomorph.Set.prod (Γ : Set G) (Λ : Set P)).isEmbedding.discreteTopology
  · let e := QuotientGroup.prodEquiv Γ Λ
    have hc : Continuous e.symm := by
      apply ((QuotientGroup.isOpenQuotientMap_mk (N := Γ)).prodMap
        (QuotientGroup.isOpenQuotientMap_mk (N := Λ))).continuous_comp_iff.mp
      exact QuotientGroup.continuous_mk
    exact e.symm.surjective.compactSpace hc

private theorem lattice_comap_equiv {G P : Type v} [Group G] [Group P]
    [TopologicalSpace G] [TopologicalSpace P] [IsTopologicalGroup G] [IsTopologicalGroup P]
    (e : G ≃* P) (he : Continuous e) (hes : Continuous e.symm)
    (Λ : Subgroup P) (hΛ : IsLattice Λ) : IsLattice (Λ.comap e.toMonoidHom) := by
  letI := hΛ.1
  letI := hΛ.2
  let E : G ≃ₜ P := ⟨e.toEquiv, he, hes⟩
  constructor
  · exact (E.subtype (p := fun x => x ∈ Λ.comap e.toMonoidHom) (q := fun x => x ∈ Λ) (fun _ => Iff.rfl)).isEmbedding.discreteTopology
  · let f : P ⧸ Λ → G ⧸ Λ.comap e.toMonoidHom :=
      fun q => Quotient.liftOn' q (fun x : P => QuotientGroup.mk (e.symm x)) (by
        intro x y hxy
        rw [QuotientGroup.leftRel_apply] at hxy
        apply QuotientGroup.eq.mpr
        change e ((e.symm x)⁻¹ * e.symm y) ∈ Λ
        simpa using hxy)
    have hc : Continuous f := by
      apply (QuotientGroup.isOpenQuotientMap_mk (N := Λ)).continuous_comp_iff.mp
      exact QuotientGroup.continuous_mk.comp hes
    refine Function.Surjective.compactSpace hc ?_
    intro q
    induction q using Quotient.inductionOn' with
    | _ x =>
      refine ⟨QuotientGroup.mk (e x), ?_⟩
      change QuotientGroup.mk (e.symm (e x)) = QuotientGroup.mk x
      rw [e.symm_apply_apply]

private def restrict_product_equiv {G P R : Type v} [Group G] [Group P] [Group R]
    (e : R ≃* (G × P)) (A : Subgroup G) (B : Subgroup P) :
    ((A.prod B).comap e.toMonoidHom) ≃* (A × B) where
  toFun z := ⟨⟨(e z).1, z.property.1⟩, ⟨(e z).2, z.property.2⟩⟩
  invFun z := ⟨e.symm (z.1, z.2), by
    change e (e.symm (z.1, z.2)) ∈ A.prod B
    rw [e.apply_symm_apply]
    exact ⟨z.1.property, z.2.property⟩⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z)
  right_inv z := by apply Prod.ext <;> apply Subtype.ext <;> simp
  map_mul' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (e.map_mul (x : R) (y : R))
    · exact congrArg Prod.snd (e.map_mul (x : R) (y : R))

private theorem product_filtration {G P R : NilpotentLieGroup.{u,v}} {t : ℕ}
    (M : FilteredNilmanifold G t) (N : FilteredNilmanifold P t)
    (e : R.G ≃* (G.G × P.G)) (he : Continuous e) (hes : Continuous e.symm) :
    ∃ W : FilteredNilmanifold R t,
      W.lattice = (M.lattice.prod N.lattice).comap e.toMonoidHom ∧
      ∀ i, W.layer i = ((M.layer i).prod (N.layer i)).comap e.toMonoidHom := by
  let Γ := (M.lattice.prod N.lattice).comap e.toMonoidHom
  let A (i : ℕ) := ((M.layer i).prod (N.layer i)).comap e.toMonoidHom
  have hA (i : ℕ) : (A i : Set R.G) = e ⁻¹' ((M.layer i : Set G.G) ×ˢ (N.layer i : Set P.G)) := rfl
  let E : R.G ≃ₜ G.G × P.G := ⟨e.toEquiv, he, hes⟩
  refine ⟨{
    lattice := Γ
    isLattice := lattice_comap_equiv e he hes _ (lattice_prod M.isLattice N.isLattice)
    layer := A
    layer_zero := by simp [A, M.layer_zero, N.layer_zero]
    layer_one := by simp [A, M.layer_one, N.layer_one]
    decreasing := ?_
    trivial := ?_
    commutator_le := ?_
    closed := fun i => (hA i).symm ▸ ((M.closed i).prod (N.closed i)).preimage he
    connected := ?_
    rational := ?_
  }, rfl, fun _ => rfl⟩
  · intro i j hij z hz
    exact ⟨M.decreasing hij hz.1, N.decreasing hij hz.2⟩
  · intro i hi
    change ((M.layer i).prod (N.layer i)).comap e.toMonoidHom = ⊥
    rw [M.trivial i hi, N.trivial i hi, Subgroup.bot_prod_bot]
    exact e.toMonoidHom.ker_eq_bot e.injective
  · intro i j
    rw [show A (i+j) = _ from rfl, ← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator]
    simp only [A, Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective,
      Subgroup.commutator_prod_prod]
    intro z hz
    exact ⟨M.commutator_le i j hz.1, N.commutator_le i j hz.2⟩
  · intro i
    rw [hA]
    exact E.isConnected_preimage.mpr ((M.connected i).prod (N.connected i))
  · intro i
    let f := restrict_product_equiv e (M.layer i) (N.layer i)
    have hf : Continuous f := by
      exact ((he.comp continuous_subtype_val).fst.subtype_mk _).prodMk
        ((he.comp continuous_subtype_val).snd.subtype_mk _)
    have hfs : Continuous f.symm := by
      exact (hes.comp (continuous_subtype_val.fst'.prodMk continuous_subtype_val.snd')).subtype_mk _
    have hEq : Γ.subgroupOf (A i) =
        ((M.lattice.subgroupOf (M.layer i)).prod
          (N.lattice.subgroupOf (N.layer i))).comap f.toMonoidHom := rfl
    rw [hEq]
    exact lattice_comap_equiv f hf hfs _ (lattice_prod (M.rational i) (N.rational i))

private def oneVariableIndex (t : ℕ) : Fin (t + 1) ≃ InvPolySpec.MultiIndex 1 t where
  toFun i := ⟨fun _ => i.val, by simpa [InvPolySpec.totalDegree] using Nat.le_of_lt_succ i.isLt⟩
  invFun a := ⟨a.val 0, Nat.lt_succ_of_le (by
    simpa [InvPolySpec.totalDegree] using a.property)⟩
  left_inv _ := rfl
  right_inv a := Subtype.ext (funext fun j => by fin_cases j; rfl)

private def oneVariablePolynomial {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    {M : FilteredLieGroup G t} (p : M.AdaptedPolynomial) : InvPolySpec.AdaptedPolynomial M 1 where
  coefficient a := p.coefficient ((oneVariableIndex t).symm a)
  mem_layer a := by
    have ha : InvPolySpec.totalDegree a.val = a.val 0 := Fin.sum_univ_one _
    rw [ha]
    exact p.mem_layer ((oneVariableIndex t).symm a)

@[simp] private theorem oneVariablePolynomial_eval {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    {M : FilteredLieGroup G t} (p : M.AdaptedPolynomial) (x : Fin 1 → ℝ) :
    (oneVariablePolynomial p).eval x = p.eval (x 0) := by
  unfold InvPolySpec.AdaptedPolynomial.eval FilteredLieGroup.AdaptedPolynomial.eval
  congr 1
  unfold InvPolySpec.AdaptedPolynomial.logPolynomial
  rw [← (oneVariableIndex t).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [InvPolySpec.monomial, Fin.prod_univ_one, oneVariablePolynomial, Equiv.symm_apply_apply]
  rfl

private def fromOneVariablePolynomial {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    {M : FilteredLieGroup G t} (p : InvPolySpec.AdaptedPolynomial M 1) : M.AdaptedPolynomial where
  coefficient i := p.coefficient (oneVariableIndex t i)
  mem_layer i := by
    have hi : InvPolySpec.totalDegree (oneVariableIndex t i).val = i.val :=
      (Fin.sum_univ_one _).trans rfl
    exact (congrArg (fun j => p.coefficient (oneVariableIndex t i) ∈ M.lieLayer j) hi).mp
      (p.mem_layer (oneVariableIndex t i))

@[simp] private theorem fromOneVariablePolynomial_eval {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    {M : FilteredLieGroup G t} (p : InvPolySpec.AdaptedPolynomial M 1) (x : ℝ) :
    (fromOneVariablePolynomial p).eval x = p.eval (fun _ => x) := by
  unfold InvPolySpec.AdaptedPolynomial.eval FilteredLieGroup.AdaptedPolynomial.eval
  congr 1
  unfold InvPolySpec.AdaptedPolynomial.logPolynomial
  rw [← (oneVariableIndex t).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [InvPolySpec.monomial, Fin.prod_univ_one, fromOneVariablePolynomial]
  rfl

private theorem cube_one_mean (m : ℕ) (f : ℤ → ℂ) :
    InvPairSpec.mean (InvPairSpec.cube (r := 1) 0 m) (fun x => f (x 0)) =
      (∑ x ∈ interval m, f x) / (m : ℂ) := by
  let e : ℤ ↪ (Fin 1 → ℤ) :=
    ⟨fun z _ => z, fun x y h => congrFun h 0⟩
  have hc : InvPairSpec.cube (r := 1) 0 m = (interval m).map e := by
    ext x
    simp only [InvPairSpec.cube, InvPairSpec.box, Fintype.mem_piFinset,
      Pi.zero_apply, zero_add, Finset.mem_map, interval, Finset.mem_Icc]
    constructor
    · intro hx
      exact ⟨x 0, hx 0, funext fun j => by fin_cases j; rfl⟩
    · rintro ⟨p, hp, rfl⟩ j
      exact hp
  rw [InvPairSpec.mean, hc, Finset.card_map, Finset.sum_map]
  change (∑ x ∈ interval m, f x) / ((interval m).card : ℂ) = _
  simp [interval, Int.card_Icc]

/-- The box mean in the central factorization premise agrees with the
one-variable interval mean. -/
private theorem factor_on_interval (factor :
    CentralFactorizationSpec.factorizationStatement.{u,v}) {t C : ℕ} :
    ∃ D L : ℕ, ∀ (A : ℝ) (N : ℕ) (G : NilpotentLieGroup.{u,v}) (d e : ℕ)
      (M : FilteredNilmanifold G t) (B : AdaptedIntegralBasis M d)
      (T : Submodule ℝ G.Algebra) (a : Module.Basis (Fin e) ℝ T)
      (ξ : T →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ) (g : M.AdaptedPolynomial),
      2 ≤ A → LongEnough A L N →
      InvPolySpec.IsRationalCentralSpace M T → InvVerticalSpec.CentralBasisBounds B a A C →
      InvVerticalSpec.FrequencyHeight a (Q A C) ξ →
      InvPolySpec.HasVerticalFrequency M ξ F → InvPairSpec.ControlledObservable B A C F →
      LargeMean A C ((∑ x ∈ interval N, F (QuotientGroup.mk (g.eval M (x : ℝ)))) / (N : ℂ)) →
      InvPolySpec.CentralFactorization B A D N
        (fun x : Fin 1 → ℝ => g.eval M (x 0)) ξ := by
  obtain ⟨D, L, h⟩ := factor t 1 C
  refine ⟨D, L, ?_⟩
  intro A N G d e M B T a ξ F g hA hN hT ha hξ hvert hF hmean
  have hg (x : Fin 1 → ℝ) : (oneVariablePolynomial g).eval x = g.eval M (x 0) :=
    oneVariablePolynomial_eval g x
  have hmean' : LargeMean A C (InvPairSpec.mean (InvPairSpec.cube (r := 1) 0 N)
      (fun x => F (QuotientGroup.mk ((oneVariablePolynomial g).eval (InvPairSpec.realPoint x))))) := by
    simp_rw [hg]
    exact (cube_one_mean N (fun x => F (QuotientGroup.mk (g.eval M (x : ℝ))))).symm ▸ hmean
  rw [← funext hg]
  exact h A N G d e M B T a ξ F (oneVariablePolynomial g)
    hA hN hT ha hξ hvert hF hmean'

private theorem precision_mono {A : ℝ} (hA : 2 ≤ A) {C D : ℕ} (hCD : C ≤ D) :
    precision A D ≤ precision A C := by
  have hq : Q A C ≤ Q A D := (InvSize.boundsMonotone A C D hA hCD).2
  exact one_div_le_one_div_of_le (Real.exp_pos _) hq

private theorem Q_mul_le {A : ℝ} (hA : 2 ≤ A) (C D : ℕ) :
    Q A C * Q A D ≤ Q A (max C D + 1) := by
  have hc := (InvSize.boundsMonotone A C (max C D) hA (le_max_left ..)).1
  have hd := (InvSize.boundsMonotone A D (max C D) hA (le_max_right ..)).1
  rw [Q, Q, Q, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold power at *
  rw [pow_succ]
  nlinarith only [hc, hd, mul_nonneg (sub_nonneg.mpr hA)
    (pow_nonneg (by positivity : 0 ≤ A) (max C D))]

private theorem length_of_overlap_bound {A : ℝ} (hA : 2 ≤ A) {C L N m : ℕ}
    (hN : LongEnough A (max C L + 1) N) (h : (N : ℝ) / Q A C ≤ (m : ℝ)) :
    LongEnough A L m := by
  have hm : 0 < m := by
    have hh : (0 : ℝ) < (N : ℝ) / Q A C := div_pos (Nat.cast_pos.mpr hN.1) (Real.exp_pos _)
    exact Nat.cast_pos.mp (hh.trans_le h)
  have hQ : Q A (max C L + 1) ≤ (N : ℝ) :=
    (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hN.1)).mp hN.2
  have hmQ : Q A L ≤ (m : ℝ) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr ?_ |>.trans h
    rw [mul_comm]
    exact (Q_mul_le hA C L).trans hQ
  exact ⟨hm, (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hm)).mpr hmQ⟩

private theorem selected_overlap_means (C : ℕ) :
    ∃ D : ℕ, ∀ L₀ : ℕ, ∃ L : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A L N →
      ∀ (f : IntegerSequence) (H : Finset ℤ) (K : ℤ → IntegerSequence),
        OneBoundedOnIntegers f → (∀ n, n ∉ interval N → f n = 0) →
        H ⊆ interval N → Dense A C H.card N →
        (∀ h ∈ H, ∀ n ∈ interval N, ‖K h n‖ ≤ Q A C) →
        (∀ h ∈ H, LargeMean A C (correlation N f K h)) →
        ∃ S : Finset ShiftQuadruple,
          S ⊆ additiveQuadruples H ∧ (N : ℝ)^3 / Q A D ≤ (S.card : ℝ) ∧
          ∀ q ∈ S,
            let x := q.1 - q.2.2.2
            let b := max 0 (-x)
            let m := ((N : ℤ) - |x|).toNat
            LongEnough A L₀ m ∧ m ≤ N ∧ b ≤ N ∧ b + x ≤ N ∧
              (N : ℝ) / Q A D ≤ (m : ℝ) ∧
              LargeMean A D ((∑ n ∈ interval m,
                K q.1 (n + b) * K q.2.1 (n + b + x) *
                  conjugate (K q.2.2.1 (n + b) * K q.2.2.2 (n + b + x))) / (m : ℂ)) := by
  obtain ⟨D₀, L₁, hFour⟩ := InvRectangle.fourShift C
  let D := max (C + 2) D₀ + 1
  refine ⟨D, fun L₀ => ?_⟩
  let L := max L₁ (max D L₀ + 1)
  refine ⟨L, ?_⟩
  intro A N hA hN f H K hf hzero hH hDense hK hCorr
  have hN₁ : LongEnough A L₁ N :=
    ⟨hN.1, ((InvSize.boundsMonotone A L₁ L hA (le_max_left ..)).1).trans hN.2⟩
  let S := (additiveQuadruples H).filter fun q => (N : ℝ) / Q A D₀ ≤ ‖rectangleSum N K q‖
  have hD₀ : D₀ ≤ D := (le_max_right ..).trans (Nat.le_succ _)
  have hmono : Q A D₀ ≤ Q A D := (InvSize.boundsMonotone A D₀ D hA hD₀).2
  refine ⟨S, Finset.filter_subset _ _,
    (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hmono).trans ?_, ?_⟩
  · exact hFour A N hA hN₁ f H K hf hzero hH hDense hK hCorr
  · intro q hq
    have hqH := (Finset.mem_filter.mp hq).1
    intro x b m
    let W : IntegerSequence := fun n => K q.1 n * K q.2.1 (n + x) *
      conjugate (K q.2.2.1 n * K q.2.2.2 (n + x))
    have hqpos : 0 < Q A C := Real.exp_pos _
    have hW n (hn : n ∈ interval N) (hn' : n + x ∈ interval N) :
        ‖W n‖ ≤ (Q A C)^4 := by
      simp only [W, conjugate, norm_star, norm_mul]
      have h₁ := hK _ (shift_mem hqH 0) _ hn
      have h₂ := hK _ (shift_mem hqH 1) _ hn'
      have h₃ := hK _ (shift_mem hqH 2) _ hn
      have h₄ := hK _ (shift_mem hqH 3) _ hn'
      calc
        _ ≤ (Q A C * Q A C) * (Q A C * Q A C) :=
          mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) (Real.exp_pos _).le)
            (mul_le_mul h₃ h₄ (norm_nonneg _) (Real.exp_pos _).le)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hqpos.le hqpos.le)
        _ = _ := by ring
    have hqLarge := (Finset.mem_filter.mp hq).2
    change (N : ℝ) / Q A D₀ ≤
      ‖∑ n ∈ (interval N).filter (fun n => n + x ∈ interval N), W n‖ at hqLarge
    obtain ⟨hm, hmN, hmLarge, hMean⟩ := overlap_mean (rectangle_shift_le hH hqH)
      hN.1 W (pow_pos (Real.exp_pos _) _) (Real.exp_pos _) hW hqLarge
    have hqPow : (Q A C)^4 ≤ Q A (C + 2) := by
      have hs (c : ℕ) : Q A c * Q A c ≤ Q A (c + 1) := by
        simpa only [max_self] using Q_mul_le hA c c
      calc
        _ = (Q A C * Q A C) * (Q A C * Q A C) := by ring
        _ ≤ Q A (C + 1) * Q A (C + 1) :=
          mul_le_mul (hs C) (hs C) (mul_nonneg hqpos.le hqpos.le) (Real.exp_pos _).le
        _ ≤ _ := hs (C + 1)
    have hqAll : (Q A C)^4 * Q A D₀ ≤ Q A D :=
      (mul_le_mul_of_nonneg_right hqPow (Real.exp_pos _).le).trans (Q_mul_le hA (C+2) D₀)
    have hm' : (N : ℝ) / Q A D ≤ (m : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos hqpos _) (Real.exp_pos _)) hqAll).trans hmLarge
    have hN' : LongEnough A (max D L₀ + 1) N :=
      ⟨hN.1, ((InvSize.boundsMonotone A _ L hA (le_max_right ..)).1).trans hN.2⟩
    have hx : |x| ≤ (N : ℤ) := rectangle_shift_le hH hqH
    rw [abs_le] at hx
    have hb : b ≤ (N : ℤ) := by dsimp [b]; omega
    have hbx : b + x ≤ (N : ℤ) := by dsimp [b]; omega
    exact ⟨length_of_overlap_bound hA hN' hm', hmN, hb, hbx, hm',
      (precision_mono hA hD₀).trans hMean⟩

private abbrev raise_degree {G : NilpotentLieGroup.{u,v}} {s t : ℕ}
    (M : FilteredNilmanifold G s) (hst : s ≤ t) : FilteredNilmanifold G t :=
  { M with trivial := fun i hi => M.trivial i (hst.trans_lt hi) }

private abbrev raise_basis {G : NilpotentLieGroup.{u,v}} {s t d : ℕ}
    {M : FilteredNilmanifold G s} (B : AdaptedIntegralBasis M d) (hst : s ≤ t) :
    AdaptedIntegralBasis (raise_degree M hst) d :=
  { B with adapted_tail := B.adapted_tail }

private def raise_polynomial {G : NilpotentLieGroup.{u,v}} {s t : ℕ}
    {M : FilteredNilmanifold G s} (p : M.AdaptedPolynomial) (hst : s ≤ t) :
    (raise_degree M hst).AdaptedPolynomial where
  coefficient i := if h : i.val < s + 1 then p.coefficient ⟨i.val, h⟩ else 0
  mem_layer i := by
    split
    · rename_i hi
      exact p.mem_layer ⟨i.val, hi⟩
    · change G.exp 0 ∈ M.layer i
      rw [(ExpDerivative.exponential G).1.1]
      exact Subgroup.one_mem _

private theorem raise_polynomial_eval {G : NilpotentLieGroup.{u,v}} {s t : ℕ}
    {M : FilteredNilmanifold G s} (p : M.AdaptedPolynomial) (hst : s ≤ t) (x : ℝ) :
    (raise_polynomial p hst).eval (raise_degree M hst) x = p.eval M x := by
  unfold FilteredNilmanifold.AdaptedPolynomial.eval FilteredLieGroup.AdaptedPolynomial.eval
  congr 1
  classical
  symm
  let S := (Finset.univ : Finset (Fin (t + 1))).filter fun j => j.val < s + 1
  have hsum :
      ∑ j ∈ S, x ^ (j : ℕ) • (raise_polynomial p hst).coefficient j =
        ∑ j : Fin (t + 1), x ^ (j : ℕ) • (raise_polynomial p hst).coefficient j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hj' : ¬ j.val < s + 1 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [raise_polynomial, dif_neg hj', smul_zero]
  rw [← hsum]
  refine Finset.sum_bij (fun i _ => Fin.castLE (Nat.succ_le_succ hst) i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  · intro i _ j _ hij
    exact Fin.ext (congrArg (fun h : Fin (t + 1) => h.val) hij)
  · intro j hj
    exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    change x ^ i.val • p.coefficient i =
      x ^ i.val • (if h : i.val < s + 1 then p.coefficient ⟨i.val, h⟩ else 0)
    rw [dif_pos i.isLt]

private theorem product_polynomial {G P R : NilpotentLieGroup.{u,v}} {t : ℕ}
    (M : FilteredNilmanifold G t) (N : FilteredNilmanifold P t) (W : FilteredNilmanifold R t)
    (e : R.G ≃* (G.G × P.G)) (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (hexp : ∀ z, e (R.exp z) = (G.exp (L z).1, P.exp (L z).2))
    (hW : ∀ i, W.layer i = ((M.layer i).prod (N.layer i)).comap e.toMonoidHom)
    (p : M.AdaptedPolynomial) (q : N.AdaptedPolynomial) :
    ∃ r : W.AdaptedPolynomial,
      (∀ i, L (r.coefficient i) = (p.coefficient i, q.coefficient i)) ∧
      ∀ x : ℝ, e (r.eval W x) = (p.eval M x, q.eval N x) := by
  let r : W.AdaptedPolynomial :=
    { coefficient := fun i => L.symm (p.coefficient i, q.coefficient i)
      mem_layer := by
        intro i
        change R.exp (L.symm (p.coefficient i, q.coefficient i)) ∈ W.layer i
        rw [hW]
        change e (R.exp (L.symm (p.coefficient i, q.coefficient i))) ∈ (M.layer i).prod (N.layer i)
        rw [hexp, L.apply_symm_apply]
        exact ⟨p.mem_layer i, q.mem_layer i⟩ }
  have hr i : L (r.coefficient i) = (p.coefficient i, q.coefficient i) := L.apply_symm_apply _
  refine ⟨r, hr, fun x => ?_⟩
  unfold FilteredNilmanifold.AdaptedPolynomial.eval FilteredLieGroup.AdaptedPolynomial.eval
  rw [hexp, map_sum]
  simp only [map_smul, hr, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]

private theorem middle_LieSubalgebra {G : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {M : FilteredNilmanifold G t} (B : AdaptedIntegralBasis M d) {H : Subgroup G.G} {Q₀ : ℝ}
    (hH : B.subgroupHeightAtMost H Q₀) :
    ∃ V : LieSubalgebra ℝ G.Algebra, (V : Set G.Algebra) = G.exp ⁻¹' (H : Set G.G) := by
  obtain ⟨hRat, W, _, _, hW, _⟩ := hH
  let : NormedAddCommGroup G.Algebra := inferInstanceAs (NormedAddCommGroup G.Model)
  let : NormedSpace ℝ G.Algebra := inferInstanceAs (NormedSpace ℝ G.Model)
  let : FiniteDimensional ℝ G.Algebra := G.finiteDimensional
  obtain ⟨hl, hr, he, hs⟩ := Bch.diffeomorphism G
  let e : G.Algebra ≃ₜ G.G := ⟨⟨G.exp, G.log, hl, hr⟩, he.continuous, hs.continuous⟩
  have hclosed : IsClosed (H : Set G.G) := by
    have hIm : (H : Set G.G) = e '' (W : Set G.Algebra) := by
      change (W : Set G.Algebra) = e ⁻¹' (H : Set G.G) at hW
      rw [hW, e.image_preimage]
    rw [hIm]
    exact e.isClosedMap _ W.closed_of_finiteDimensional
  obtain ⟨V, hV, _⟩ := Bch.subgroup G H hclosed hRat.1
  exact ⟨V, hV⟩

private theorem coeff_mem_middle {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    {M : FilteredNilmanifold G t} (H : Subgroup G.G) (V : LieSubalgebra ℝ G.Algebra)
    (hV : (V : Set G.Algebra) = G.exp ⁻¹' (H : Set G.G))
    (p : M.AdaptedPolynomial) (hp : ∀ x, p.eval M x ∈ H) (i : Fin (t + 1)) :
    p.coefficient i ∈ V := by
  apply coeff_mem_of_eval_mem V.toSubmodule p.coefficient _ i
  intro x
  change (∑ j : Fin (t + 1), x ^ (j : ℕ) • p.coefficient j) ∈ (V : Set G.Algebra)
  rw [hV]
  exact hp x

private def map_polynomial {G P : NilpotentLieGroup.{u,v}} {t : ℕ}
    (M : FilteredNilmanifold G t) (M' : FilteredNilmanifold P t)
    (p : P.Algebra →ₗ⁅ℝ⁆ G.Algebra)
    (hp : ∀ i, ∀ Y ∈ lieLayerSpace M' i, p Y ∈ lieLayerSpace M i)
    (g : M'.AdaptedPolynomial) : M.AdaptedPolynomial where
  coefficient i := p (g.coefficient i)
  mem_layer i := by
    have hY := hp i (g.coefficient i) (Submodule.subset_span (g.mem_layer i))
    change p (g.coefficient i) ∈ (InvRankDataSpec.Filtration.lieLayerSpace M.toFilteredLieGroup i : Set G.Algebra) at hY
    rw [InvRankAlgebra.layer G t M.toFilteredLieGroup i] at hY
    exact hY

private theorem map_polynomial_eval {G P : NilpotentLieGroup.{u,v}} {t : ℕ}
    (M : FilteredNilmanifold G t) (M' : FilteredNilmanifold P t)
    (p : P.Algebra →ₗ⁅ℝ⁆ G.Algebra)
    (hp : ∀ i, ∀ Y ∈ lieLayerSpace M' i, p Y ∈ lieLayerSpace M i)
    (f : P.G →* G.G) (hf : ∀ Y, f (P.exp Y) = G.exp (p Y))
    (g : M'.AdaptedPolynomial) (x : ℝ) :
    (map_polynomial M M' p hp g).eval M x = f (g.eval M' x) := by
  unfold FilteredNilmanifold.AdaptedPolynomial.eval FilteredLieGroup.AdaptedPolynomial.eval
  rw [hf, map_sum]
  simp only [map_polynomial, map_smul]

private theorem coeff_projection_of_factorization
    {G P : NilpotentLieGroup.{u,v}} {t d l D m : ℕ} (hl : 0 < l)
    (M : FilteredNilmanifold G t) (M' : FilteredNilmanifold P t)
    (B : AdaptedIntegralBasis M' d) (A : ℝ) (hr : RankAtMost M l)
    (f : Fin 4 → (P.G →* G.G)) (p : Fin 4 → (P.Algebra →ₗ⁅ℝ⁆ G.Algebra))
    (hf : ∀ b Y, f b (P.exp Y) = G.exp (p b Y))
    (hp : ∀ i b, ∀ Y ∈ lieLayerSpace M' i, p b Y ∈ lieLayerSpace M i)
    (g : M'.AdaptedPolynomial) (g₀ : Fin 4 → M.AdaptedPolynomial) (a : Fin 4 → ℝ)
    (hg : ∀ b x, f b (g.eval M' x) = (g₀ b).eval M (x + a b))
    (η : lastBracketSpace M l →ₗ[ℝ] ℝ) (T : Submodule ℝ P.Algebra) (ξ : T →ₗ[ℝ] ℝ)
    (hT : ∀ W ∈ lieLayerSpace M' t, ∀ Z : Fin 4 → lastBracketSpace M l,
      (∀ b, (Z b : G.Algebra) = p b W) → ∃ hW : W ∈ T, ξ ⟨W, hW⟩ = signedFrequency η Z)
    (hfac : InvPolySpec.CentralFactorization B A D m (fun x : Fin 1 → ℝ => g.eval M' (x 0)) ξ) :
    ∃ (H : Subgroup P.G) (V : LieSubalgebra ℝ P.Algebra)
      (ε u γ : InvPolySpec.AdaptedPolynomial M'.toFilteredLieGroup 1),
      B.subgroupHeightAtMost H (Q A D) ∧ (V : Set P.Algebra) = P.exp ⁻¹' (H : Set P.G) ∧
      InvPolySpec.SmoothAtScale B A D m ε ∧ InvPolySpec.RationalPolynomial B A D γ ∧
      (∀ i : Fin (t + 1),
        (fun b => projectedCoefficient (g₀ b) i) =
          (fun b => projectedCoefficient (map_polynomial M M' (p b) (fun j => hp j b)
            (fromOneVariablePolynomial ε)) i) +
          (fun b => projectedCoefficient (map_polynomial M M' (p b) (fun j => hp j b)
            (fromOneVariablePolynomial u)) i) +
          (fun b => projectedCoefficient (map_polynomial M M' (p b) (fun j => hp j b)
            (fromOneVariablePolynomial γ)) i)) ∧
      (∀ i : Fin (t + 1), (fromOneVariablePolynomial u).coefficient i ∈ V) ∧
      ∀ (w : Fin l → ℕ), (∀ j, 0 < w j) → (∑ j, w j) = t →
        ∀ (X : ∀ j, Fin 4 → lieLayerSpace M (w j)) (Z : Fin 4 → lastBracketSpace M l),
          (∀ j, (fun b => coefficientProjection M (w j) (X j b)) ∈
            ((V.toSubmodule.comap (lieLayerSpace M' (w j)).subtype).map
              (quotientProjection M M' p hp (w j)))) →
          (∀ b, (Z b : G.Algebra) =
            (InvPolySpec.leftNestedBracket G l (fun j => (X j b : G.Algebra)) : G.Algebra)) →
          signedFrequency η Z = 0 := by
  obtain ⟨H, ε, u, γ, hH, hε, hγ, heq, hu, hann, _⟩ := hfac
  obtain ⟨V, hV⟩ := middle_LieSubalgebra B hH
  refine ⟨H, V, ε, u, γ, hH, hV, hε, hγ, ?_, ?_, ?_⟩
  · intro i
    funext b
    let F := M.toFilteredLieGroup
    let proj (s : InvPolySpec.AdaptedPolynomial M'.toFilteredLieGroup 1) : F.AdaptedPolynomial :=
      map_polynomial M M' (p b) (fun j => hp j b) (fromOneVariablePolynomial s)
    obtain ⟨gh, hgh, hcf⟩ := InvRankAlgebra.coefficientShift G t F (g₀ b) (a b)
    obtain ⟨v, hv, hcv⟩ := InvRankAlgebra.coefficientProduct G t F (proj ε) (proj u)
    have hprod x : gh.eval x = v.eval x * (proj γ).eval x := by
      rw [hv, hgh]
      change (g₀ b).eval M (x + a b) =
        (proj ε).eval x * (proj u).eval x * (proj γ).eval x
      rw [← hg]
      have hx := heq (fun _ => x)
      change g.eval M' x = _ at hx
      have hproj (s : InvPolySpec.AdaptedPolynomial M'.toFilteredLieGroup 1) :
          (proj s).eval x = f b (s.eval (fun _ => x)) :=
        (map_polynomial_eval M M' (p b) (fun j => hp j b) (f b) (hf b)
          (fromOneVariablePolynomial s) x).trans
          (congrArg (f b) (fromOneVariablePolynomial_eval s x))
      rw [hx, hproj, hproj, hproj, map_mul, map_mul]
    have hadd := InvRankAlgebra.projectedCoefficient_mul_of_eval_eq F v (proj γ) gh hprod i
    change InvRankDataSpec.Filtration.projectedCoefficient (g₀ b) i =
      InvRankDataSpec.Filtration.projectedCoefficient (proj ε) i +
      InvRankDataSpec.Filtration.projectedCoefficient (proj u) i +
      InvRankDataSpec.Filtration.projectedCoefficient (proj γ) i
    exact (hcf i).symm.trans (hadd.trans (congrArg (· + _) (hcv i)))
  · intro i
    apply coeff_mem_middle H V hV (fromOneVariablePolynomial u) _ i
    intro x
    change (fromOneVariablePolynomial u).eval x ∈ H
    rw [fromOneVariablePolynomial_eval]
    exact hu _
  · intro w hw hs X Z hX hZ
    apply signed_bracket_of_projected_middle hl M M' hr V p hp η w hw hs _ X Z hX hZ
    intro W hW Z' hWLayer hProj
    obtain ⟨hWT, hEq⟩ := hT W hWLayer Z' hProj
    apply hEq.symm.trans
    apply hann ⟨W, hWT⟩
    change W ∈ P.exp ⁻¹' (H : Set P.G)
    rw [← hV]
    exact hW

private theorem select_common_rational_data (C : ℕ) :
    ∃ D : ℕ, ∀ (A : ℝ) (N : ℕ) (ι : Type) [Fintype ι],
      2 ≤ A → 0 < N → ControlledCount A C (Fintype.card ι) →
      ∀ (S : Finset ShiftQuadruple)
        (data : ShiftQuadruple → {f : ι → ℚ // ∀ j, (rationalHeight (f j) : ℝ) ≤ Q A C}),
        (N : ℝ)^3 / Q A C ≤ (S.card : ℝ) →
        ∃ (S' : Finset ShiftQuadruple) (fixed : ι → ℚ), S' ⊆ S ∧
          (N : ℝ)^3 / Q A D ≤ (S'.card : ℝ) ∧
          ∀ q ∈ S', (data q).val = fixed := by
  obtain ⟨D₀, hCount⟩ := RatN.count C
  let D := max C D₀ + 1
  refine ⟨D, ?_⟩
  intro A N ι _ hA hN hι S data hS
  obtain ⟨n, hn, ⟨code⟩⟩ := hCount A ι hA hι
  have hnum : 0 < (N : ℝ)^3 := pow_pos (Nat.cast_pos.mpr hN) _
  have hSpos : 0 < (S.card : ℝ) := (div_pos hnum (Real.exp_pos _)).trans_le hS
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hSpos)
  let f := code ∘ data
  let r := (N : ℝ)^3 / Q A D
  have hQ : Q A C * Q A D₀ ≤ Q A D := Q_mul_le hA C D₀
  have hmul : (n : ℝ) * r ≤ (S.card : ℝ) := by
    calc
      _ ≤ Q A D₀ * r := mul_le_mul_of_nonneg_right hn (div_pos hnum (Real.exp_pos _)).le
      _ ≤ (N : ℝ)^3 / Q A C := by
        dsimp only [r]
        rw [← mul_div_assoc]
        have hDC : 0 < Q A D := Real.exp_pos _
        have hCC : 0 < Q A C := Real.exp_pos _
        apply (div_le_div_iff₀ hDC hCC).mpr
        calc
          _ = (N : ℝ)^3 * (Q A C * Q A D₀) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hQ hnum.le
      _ ≤ _ := hS
  have hbound : (Finset.univ : Finset (Fin n)).card • r ≤ (S.card : ℝ) := by
    simpa [nsmul_eq_mul] using hmul
  obtain ⟨j, _, hj⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (M := ℝ) (f := f) (fun _ _ => Finset.mem_univ _)
    (⟨f q₀, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty) hbound
  let S' := S.filter fun q => f q = j
  have hS' : S'.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp ((div_pos hnum (Real.exp_pos _)).trans_le hj))
  obtain ⟨q₁, hq₁⟩ := hS'
  refine ⟨S', (data q₁).val, Finset.filter_subset _ _, hj, ?_⟩
  intro q hq
  have hEq := (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hq₁).2.symm
  exact congrArg Subtype.val (code.injective hEq)

private theorem Q_power_le {A : ℝ} (hA : 2 ≤ A) (C j : ℕ) :
    (Q A C) ^ (j + 1) ≤ Q A (C + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : C ≤ C + j := Nat.le_add_right _ _
    calc
      _ = Q A C ^ (j + 1) * Q A C := pow_succ _ _
      _ ≤ Q A (C + j) * Q A C := mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ ≤ _ := by simpa only [max_eq_left h, Nat.add_assoc] using Q_mul_le hA (C + j) C

private theorem correction_at_scale {A : ℝ} (hA : 2 ≤ A) {C t m N i d : ℕ}
    (hN : 0 < N) (hm : 0 < m) (hi : 0 < i) (hit : i ≤ t)
    (hsize : (N : ℝ) / Q A C ≤ (m : ℝ))
    (ε γ : Fin d → ℝ)
    (hε : ∀ j, |ε j| ≤ Q A C / (m : ℝ)^i)
    (hγ : ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A C ∧ ∀ j, ∃ z : ℤ, (q : ℝ) * γ j = z) :
    RatNSpec.Small true A (C + t) N i (ε + γ) := by
  have hQ : 0 < Q A C := Real.exp_pos _
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hscale : (N : ℝ)^i ≤ (m : ℝ)^i * (Q A C)^i := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hN'.le ((div_le_iff₀ hQ).mp hsize) _
  have hsmall : Q A C / (m : ℝ)^i ≤ Q A (C + t) / (N : ℝ)^i := by
    apply (div_le_div_iff₀ (pow_pos hm' _) (pow_pos hN' _)).mpr
    calc
      _ ≤ Q A C * ((m : ℝ)^i * (Q A C)^i) := mul_le_mul_of_nonneg_left hscale hQ.le
      _ = Q A C^(i+1) * (m : ℝ)^i := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hm'.le _)
        exact (Q_power_le hA C i).trans ((InvSize.boundsMonotone A _ _ hA
          (Nat.add_le_add_left hit C)).2)
  obtain ⟨q, hqpos, hq, hz⟩ := hγ
  choose z hz using hz
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hqpos
  refine ⟨hN, hi, q, z, ε, hqpos,
    hq.trans ((InvSize.boundsMonotone A _ _ hA (Nat.le_add_right C t)).2), by simp, ?_⟩
  intro j
  refine ⟨?_, (hε j).trans hsmall⟩
  have hj : γ j = (z j : ℝ) / (q : ℝ) := (eq_div_iff hq'.ne').mpr ((mul_comm _ _).trans (hz j))
  change ε j + γ j = _
  rw [← hj, add_comm]

private theorem project_correction (C t : ℕ) :
    ∃ D : ℕ, ∀ (A : ℝ) (N m i d e : ℕ), 2 ≤ A → 0 < N → 0 < m →
      0 < i → i ≤ t → (N : ℝ) / Q A C ≤ (m : ℝ) →
      ControlledCount A C d → ControlledCount A C e →
      ∀ (T : Matrix (Fin e) (Fin d) ℚ),
        (∀ j k, (rationalHeight (T j k) : ℝ) ≤ Q A C) →
        ∀ (J : Submodule ℝ (Fin e → ℝ)), ControlledSubspace A C J →
        ∀ (z y : Fin e → ℝ) (ε γ : Fin d → ℝ),
          y ∈ J → z = y + RatNSpec.realMap T (ε + γ) →
          (∀ j, |ε j| ≤ Q A C / (m : ℝ)^i) →
          (∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A C ∧
            ∀ j, ∃ z : ℤ, (q : ℝ) * γ j = z) →
          RjInQuotient A D N i J z := by
  obtain ⟨D₀, hmap⟩ := RatN.matrix (C+t)
  let D₁ := max C D₀
  obtain ⟨D₂, hquot⟩ := RatN.quotientMembership D₁
  refine ⟨D₂, ?_⟩
  intro A N m i d e hA hN hm hi hit hsize hd he T hT J hJ z y ε γ hy hz hε hγ
  have hC := InvSize.boundsMonotone A C (C+t) hA (Nat.le_add_right _ _)
  have hmap' := hmap A N i (Fin e) (Fin d) hA
    (by simpa [ControlledCount] using he.trans hC.1)
    (by simpa [ControlledCount] using hd.trans hC.1)
    T (ε + γ) true (fun j k => (hT j k).trans hC.2)
    (correction_at_scale hA hN hm hi hit hsize ε γ hε hγ)
  have hR : Rj A D₀ N i (RatNSpec.realMap T (ε + γ)) := (RatN.smallRj ..).mp hmap'
  have hmax := InvSize.boundsMonotone A D₀ D₁ hA (le_max_right ..)
  have hJM := InvSize.boundsMonotone A C D₁ hA (le_max_left ..)
  apply (hquot A N i e hA J z).2
  · obtain ⟨k, R, he', hk, hR, hInd, hspan⟩ := hJ
    exact ⟨k, R, he'.trans hJM.1, hk.trans hJM.1, fun j k => (hR j k).trans hJM.2, hInd, hspan⟩
  · refine ⟨y, hy, ?_⟩
    rw [hz, add_sub_cancel_left]
    obtain ⟨hN', hi', q, a, E, hq, hqB, hE⟩ := hR
    refine ⟨hN', hi', q, a, E, hq, hqB.trans hmax.2, fun j => ⟨(hE j).1, ?_⟩⟩
    exact (hE j).2.trans (div_le_div_of_nonneg_right hmax.2 (by positivity))

private def quadrupleCentralSpace {G P R : NilpotentLieGroup.{u,v}}
    (J : Submodule ℝ G.Algebra)
    (L : R.Algebra ≃ₗ[ℝ] ((Fin 4 → G.Algebra) × P.Algebra)) : Submodule ℝ R.Algebra :=
  ((Submodule.pi Set.univ (fun _ : Fin 4 => J)).prod ⊥).comap L.toLinearMap

private def quadrupleCentralFrequency {G P R : NilpotentLieGroup.{u,v}}
    {J : Submodule ℝ G.Algebra} (η : J →ₗ[ℝ] ℝ)
    (L : R.Algebra ≃ₗ[ℝ] ((Fin 4 → G.Algebra) × P.Algebra)) :
    quadrupleCentralSpace J L →ₗ[ℝ] ℝ := by
  let pr (b : Fin 4) : quadrupleCentralSpace J L →ₗ[ℝ] J :=
    { toFun := fun x => ⟨(L x).1 b, x.property.1 b (Set.mem_univ _)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change (L ((x : R.Algebra) + (y : R.Algebra))).1 b = (L x).1 b + (L y).1 b
        rw [map_add]
        rfl
      map_smul' := by
        intro a x
        apply Subtype.ext
        change (L (a • (x : R.Algebra))).1 b = a • (L x).1 b
        rw [map_smul]
        rfl }
  exact η.comp (pr 0) + η.comp (pr 1) - η.comp (pr 2) - η.comp (pr 3)

private theorem restriction_to_quadruple_centre
    {G P R : NilpotentLieGroup.{u,v}} {t l : ℕ}
    (M : FilteredNilmanifold G t) (W : FilteredNilmanifold R t)
    (L : R.Algebra ≃ₗ[ℝ] ((Fin 4 → G.Algebra) × P.Algebra))
    (haux : ∀ Y ∈ lieLayerSpace W t, (L Y).2 = 0)
    (η : lastBracketSpace M l →ₗ[ℝ] ℝ)
    (Y : R.Algebra) (hY : Y ∈ lieLayerSpace W t)
    (Z : Fin 4 → lastBracketSpace M l)
    (hZ : ∀ b, (Z b : G.Algebra) = (L Y).1 b) :
    ∃ hy : Y ∈ quadrupleCentralSpace (lastBracketSpace M l) L,
      quadrupleCentralFrequency η L ⟨Y, hy⟩ = signedFrequency η Z := by
  have h : ∀ b, (L Y).1 b ∈ lastBracketSpace M l := fun b => hZ b ▸ (Z b).property
  have hh : Y ∈ quadrupleCentralSpace (lastBracketSpace M l) L :=
    ⟨fun b _ => h b, by
      change (L Y).2 ∈ (⊥ : Submodule ℝ P.Algebra)
      rw [haux Y hY]
      exact Submodule.zero_mem _⟩
  refine ⟨hh, ?_⟩
  have he b : (⟨(L Y).1 b, h b⟩ : lastBracketSpace M l) = Z b := Subtype.ext (hZ b).symm
  change η ⟨(L Y).1 0, h 0⟩ + η ⟨(L Y).1 1, h 1⟩ -
    η ⟨(L Y).1 2, h 2⟩ - η ⟨(L Y).1 3, h 3⟩ = _
  rw [he, he, he, he]
  rfl

private def quotient_projection {G P : Type v} [Group G] [Group P] {Γ : Subgroup G}
    {Λ : Subgroup P} (f : G →* P) (hf : Γ ≤ Λ.comap f) : (G ⧸ Γ) → (P ⧸ Λ) :=
  fun x => Quotient.liftOn' x (fun g : G => QuotientGroup.mk (f g)) (by
    intro x y hxy
    have hxy' := QuotientGroup.leftRel_apply.mp hxy
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    exact hf hxy')

open private chainDistance_hom_of_ordered quotientDistance_le_of_lift
  chainDistance_le_stepCost from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

/-- A coordinate projection estimate on ordered charts passes to the
quotient chain distances when the homomorphism preserves the lattices. -/
private theorem quotient_projection_lipschitz
    {G P : NilpotentLieGroup.{u,v}} {s t d e : ℕ}
    {M : FilteredNilmanifold G s} {N : FilteredNilmanifold P t}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis N e)
    (f : G.G →* P.G) (hf : M.lattice ≤ N.lattice.comap f) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ g, ‖E.orderedChart (f g)‖ ≤ K * ‖B.orderedChart g‖)
    (x y : M.Quotient) :
    E.quotientDistance (quotient_projection f hf x) (quotient_projection f hf y) ≤
      K * B.quotientDistance x y := by
  induction x using Quotient.inductionOn' with
  | _ x =>
    induction y using Quotient.inductionOn' with
    | _ y =>
      change E.quotientDistance (QuotientGroup.mk (f x)) (QuotientGroup.mk (f y)) ≤
        K * B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y)
      refine quotientDistance_le_of_lift B E f K hK (fun x z => ?_) ?_ x y
      · rw [map_mul]
        apply QuotientGroup.eq.mpr
        simpa using hf z.property
      · apply chainDistance_hom_of_ordered B E f K hK
        intro z
        exact (chainDistance_le_stepCost E 1 (f z)).trans (by
          simpa [AdaptedIntegralBasis.stepCost] using
            (min_le_right ‖E.orderedChart ((f z)⁻¹)‖ ‖E.orderedChart (f z)‖).trans (hc z))

private theorem observable_product {G P R : NilpotentLieGroup.{u,v}}
    {s t r d e j C : ℕ} {M : FilteredNilmanifold G s} {N : FilteredNilmanifold P t}
    {W : FilteredNilmanifold R r}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis N e)
    (H : AdaptedIntegralBasis W j) {A : ℝ} (hA : 2 ≤ A)
    (f : W.Quotient → M.Quotient) (g : W.Quotient → N.Quotient)
    (hf : ∀ x y, B.quotientDistance (f x) (f y) ≤ Q A C * H.quotientDistance x y)
    (hg : ∀ x y, E.quotientDistance (g x) (g y) ≤ Q A C * H.quotientDistance x y)
    {F : M.Quotient → ℂ} {U : N.Quotient → ℂ}
    (hF : InvPairSpec.ControlledObservable B A C F)
    (hU : InvPairSpec.ControlledObservable E A C U) :
    InvPairSpec.ControlledObservable H A (C+3) (fun x => F (f x) * U (g x)) := by
  have hQ : 0 < Q A C := Real.exp_pos _
  have hD : (Q A C)^2 ≤ Q A (C + 3) :=
    (Q_power_le hA C 1).trans ((InvSize.boundsMonotone A (C+1) (C+3) hA (by omega)).2)
  constructor
  · intro x
    rw [pow_two] at hD
    rw [norm_mul]
    exact (mul_le_mul (hF.1 _) (hU.1 _) (norm_nonneg _) hQ.le).trans hD
  · intro x y
    let D := H.quotientDistance x y
    have hD₀ : 0 ≤ D := by
      have hz := (hF.2 (f x) (f y)).trans (mul_le_mul_of_nonneg_left (hf x y) hQ.le)
      exact nonneg_of_mul_nonneg_right (by simpa only [mul_assoc, D] using (norm_nonneg _).trans hz) (mul_pos hQ hQ)
    have hF' : ‖F (f x) - F (f y)‖ ≤ Q A C * (Q A C * D) :=
      (hF.2 _ _).trans (mul_le_mul_of_nonneg_left (hf x y) hQ.le)
    have hU' : ‖U (g x) - U (g y)‖ ≤ Q A C * (Q A C * D) :=
      (hU.2 _ _).trans (mul_le_mul_of_nonneg_left (hg x y) hQ.le)
    change ‖F (f x) * U (g x) - F (f y) * U (g y)‖ ≤ Q A (C+3) * D
    calc
      _ = ‖(F (f x) - F (f y)) * U (g x) + F (f y) * (U (g x) - U (g y))‖ := by ring_nf
      _ ≤ ‖F (f x) - F (f y)‖ * ‖U (g x)‖ +
          ‖F (f y)‖ * ‖U (g x) - U (g y)‖ := by
        simpa only [norm_mul] using norm_add_le ((F (f x) - F (f y)) * U (g x))
          (F (f y) * (U (g x) - U (g y)))
      _ ≤ (Q A C * (Q A C * D)) * Q A C +
          Q A C * (Q A C * (Q A C * D)) :=
        add_le_add (mul_le_mul hF' (hU.1 _) (norm_nonneg _)
          (mul_nonneg hQ.le (mul_nonneg hQ.le hD₀)))
          (mul_le_mul (hF.1 _) hU' (norm_nonneg _) hQ.le)
      _ = (2 * (Q A C)^3) * D := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hD₀
        have hQtwo : 2 ≤ Q A C := by
          have hh : 1 ≤ power A C := one_le_pow₀ (by linarith)
          have he := Real.add_one_le_exp (power A C)
          change 2 ≤ Real.exp (power A C)
          linarith
        calc
          _ ≤ (Q A C)^4 := by nlinarith only [mul_le_mul_of_nonneg_right hQtwo (pow_nonneg hQ.le 3)]
          _ ≤ _ := Q_power_le hA C 3

open private matrix_height_mul realMap_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem controlled_image {A : ℝ} {C d e : ℕ} (hA : 2 ≤ A)
    (he : ControlledCount A C e)
    (T : Matrix (Fin e) (Fin d) ℚ)
    (hT : ∀ i j, (rationalHeight (T i j) : ℝ) ≤ Q A C)
    (V : Submodule ℝ (Fin d → ℝ)) (hV : ControlledSubspace A C V) :
    ControlledSubspace A ((C + 3) * 4) (V.map (RatNSpec.realMap T)) := by
  obtain ⟨m, M, hd, hm, hM, _, hspan⟩ := hV
  let W := T * M
  have hW : ∀ i j, (rationalHeight (W i j) : ℝ) ≤ Q A ((C + 3) * 4) :=
    matrix_height_mul hA (by simpa using hd) T M hT hM
  have hsp : Submodule.span ℝ (Set.range (fun j i => (W i j : ℝ))) =
      V.map (RatNSpec.realMap T) := by
    have hA₁ : Submodule.span ℝ (Set.range (fun j i => (W i j : ℝ))) =
        LinearMap.range (RatNSpec.realMap W) :=
      (Matrix.range_mulVecLin _).symm
    have hA₂ : LinearMap.range (RatNSpec.realMap M) = V :=
      (Matrix.range_mulVecLin _).trans hspan
    have hcomp : RatNSpec.realMap (T * M) = (RatNSpec.realMap T).comp (RatNSpec.realMap M) :=
      LinearMap.ext fun x => realMap_mul T M x
    rw [hA₁, show W = T * M from rfl, hcomp, LinearMap.range_comp, hA₂]
  obtain ⟨f, hf, hspan', hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (Set.range (fun j i => (W i j : ℝ)))
  choose k hk using hf
  let L : Matrix (Fin e) (Fin _) ℚ := fun i j => W i (k j)
  have hL : (fun j i => (L i j : ℝ)) = f := funext hk
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j i => (W i j : ℝ)))) ≤ e := by
    simpa using (Submodule.finrank_le (Submodule.span ℝ (Set.range (fun j i => (W i j : ℝ)))))
  have hE := (InvSize.boundsMonotone A C ((C + 3) * 4) hA (by omega)).1
  exact ⟨_, L, he.trans hE, (Nat.cast_le.mpr hfin).trans (he.trans hE),
    fun i j => hW i (k j), hL ▸ hli, hL ▸ (hspan'.trans hsp)⟩

private theorem quotient_coordinates_of_layer {G : NilpotentLieGroup.{u,v}} {t d m : ℕ}
    (M : FilteredNilmanifold G t) (B : AdaptedIntegralBasis M d)
    (i : ℕ) (T : Matrix (Fin m) (Fin d) ℚ)
    (hT : Function.Surjective (RatNSpec.realMap T))
    (hcover : ∀ z : Fin d → ℝ, ∃ x : lieLayerSpace M i,
      z - B.basis.equivFun (x : G.Algebra) ∈ LinearMap.ker (RatNSpec.realMap T))
    (hker : LinearMap.ker (((RatNSpec.realMap T).comp B.basis.equivFun.toLinearMap).comp
      (lieLayerSpace M i).subtype) = coefficientKernel M i) :
    ∃ c : CoefficientSpace M i ≃ₗ[ℝ] (Fin m → ℝ),
      ∀ x : lieLayerSpace M i,
        c (coefficientProjection M i x) = RatNSpec.realMap T (B.basis.equivFun (x : G.Algebra)) := by
  let p := ((RatNSpec.realMap T).comp B.basis.equivFun.toLinearMap).comp
    (lieLayerSpace M i).subtype
  let K := coefficientKernel M i
  let f := K.liftQ p hker.ge
  have hf₁ : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (K.ker_liftQ_eq_bot' p hker.symm)
  have hp₂ : Function.Surjective p := by
    intro y
    obtain ⟨z, rfl⟩ := hT y
    obtain ⟨x, hx⟩ := hcover z
    refine ⟨x, ?_⟩
    change RatNSpec.realMap T (B.basis.equivFun (x : G.Algebra)) = RatNSpec.realMap T z
    have hx' := LinearMap.mem_ker.mp hx
    rw [map_sub, sub_eq_zero] at hx'
    exact hx'.symm
  have hf₂ : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Submodule.range_liftQ]
    exact LinearMap.range_eq_top.mpr hp₂
  exact ⟨LinearEquiv.ofBijective f ⟨hf₁, hf₂⟩, fun _ => rfl⟩

private theorem rational_central_prod {G P R : NilpotentLieGroup.{u,v}} {s t r : ℕ}
    (M : FilteredNilmanifold G s) (N : FilteredNilmanifold P t) (W : FilteredNilmanifold R r)
    (e : R.G ≃* (G.G × P.G)) (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (he : Continuous e) (hes : Continuous e.symm)
    (hexp : ∀ z, e (R.exp z) = (G.exp (L z).1, P.exp (L z).2))
    (hΓ : W.lattice = (M.lattice.prod N.lattice).comap e.toMonoidHom)
    (S : Submodule ℝ G.Algebra) (U : Submodule ℝ P.Algebra)
    (hS : InvPolySpec.IsRationalCentralSpace M S) (hU : InvPolySpec.IsRationalCentralSpace N U) :
    InvPolySpec.IsRationalCentralSpace W ((S.prod U).comap L.toLinearEquiv.toLinearMap) := by
  obtain ⟨hs, HS, hhS, hHS⟩ := hS
  obtain ⟨hu, HU, hhU, hHU⟩ := hU
  let H := (HS.prod HU).comap e.toMonoidHom
  refine ⟨?_, H, ⟨?_, ?_⟩, ?_⟩
  · intro Z X
    apply L.injective
    change L ⁅(Z : R.Algebra), X⁆ = L 0
    rw [LieEquiv.map_lie, map_zero]
    exact Prod.ext (hs ⟨(L Z).1, Z.property.1⟩ (L X).1)
      (hu ⟨(L Z).2, Z.property.2⟩ (L X).2)
  · let E : R.G ≃ₜ G.G × P.G := ⟨e.toEquiv, he, hes⟩
    change IsConnected (E ⁻¹' ((HS : Set G.G) ×ˢ (HU : Set P.G)))
    exact E.isConnected_preimage.mpr (hhS.1.prod hhU.1)
  · let f := restrict_product_equiv e HS HU
    have hf : Continuous f := by
      exact ((he.comp continuous_subtype_val).fst.subtype_mk _).prodMk
        ((he.comp continuous_subtype_val).snd.subtype_mk _)
    have hfs : Continuous f.symm := by
      exact (hes.comp (continuous_subtype_val.fst'.prodMk continuous_subtype_val.snd')).subtype_mk _
    rw [hΓ]
    exact lattice_comap_equiv f hf hfs _ (lattice_prod hhS.2 hhU.2)
  · ext z
    change (L z).1 ∈ (S : Set G.Algebra) ∧ (L z).2 ∈ (U : Set P.Algebra) ↔
      e (R.exp z) ∈ HS.prod HU
    rw [hHS, hHU, hexp]
    rfl

private theorem phase_add (x y : ℝ) : additivePhase (x + y) = additivePhase x * additivePhase y := by
  unfold additivePhase
  rw [← Complex.exp_add]
  push_cast
  ring

private def product_frequency {G P R : NilpotentLieGroup.{u,v}}
    {S : Submodule ℝ G.Algebra} {U : Submodule ℝ P.Algebra}
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra)) (η : S →ₗ[ℝ] ℝ) (ζ : U →ₗ[ℝ] ℝ) :
    (S.prod U).comap L.toLinearEquiv.toLinearMap →ₗ[ℝ] ℝ where
  toFun z := η ⟨(L z).1, z.property.1⟩ + ζ ⟨(L z).2, z.property.2⟩
  map_add' x y := by
    change η ⟨(L ((x : R.Algebra) + (y : R.Algebra))).1, _⟩ +
      ζ ⟨(L ((x : R.Algebra) + (y : R.Algebra))).2, _⟩ = _
    have h₁ : (⟨(L ((x : R.Algebra) + (y : R.Algebra))).1, (x + y).property.1⟩ : S) =
        ⟨(L x).1, x.property.1⟩ + ⟨(L y).1, y.property.1⟩ :=
      Subtype.ext (congrArg Prod.fst (map_add L _ _))
    have h₂ : (⟨(L ((x : R.Algebra) + (y : R.Algebra))).2, (x + y).property.2⟩ : U) =
        ⟨(L x).2, x.property.2⟩ + ⟨(L y).2, y.property.2⟩ :=
      Subtype.ext (congrArg Prod.snd (map_add L _ _))
    rw [h₁, h₂, map_add, map_add]
    abel
  map_smul' a x := by
    have h₁ : (⟨(L (a • (x : R.Algebra))).1, (a • x).property.1⟩ : S) =
        a • ⟨(L x).1, x.property.1⟩ := Subtype.ext (congrArg Prod.fst (map_smul L _ _))
    have h₂ : (⟨(L (a • (x : R.Algebra))).2, (a • x).property.2⟩ : U) =
        a • ⟨(L x).2, x.property.2⟩ := Subtype.ext (congrArg Prod.snd (map_smul L _ _))
    change η ⟨(L (a • (x : R.Algebra))).1, _⟩ + ζ ⟨(L (a • (x : R.Algebra))).2, _⟩ = _
    rw [h₁, h₂, map_smul, map_smul, smul_add]
    rfl

private theorem product_has_vertical_frequency
    {G P R : NilpotentLieGroup.{u,v}} {s t r : ℕ}
    (M : FilteredNilmanifold G s) (N : FilteredNilmanifold P t) (W : FilteredNilmanifold R r)
    {S : Submodule ℝ G.Algebra} {U : Submodule ℝ P.Algebra}
    (η : S →ₗ[ℝ] ℝ) (ζ : U →ₗ[ℝ] ℝ)
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (f : R.G →* G.G) (g : R.G →* P.G)
    (hf : W.lattice ≤ M.lattice.comap f) (hg : W.lattice ≤ N.lattice.comap g)
    (hfexp : ∀ z, f (R.exp z) = G.exp (L z).1)
    (hgexp : ∀ z, g (R.exp z) = P.exp (L z).2)
    {F : M.Quotient → ℂ} {U₀ : N.Quotient → ℂ}
    (hF : InvPolySpec.HasVerticalFrequency M η F)
    (hU : InvPolySpec.HasVerticalFrequency N ζ U₀) :
    InvPolySpec.HasVerticalFrequency W (product_frequency L η ζ) (fun x =>
      F (quotient_projection f hf x) * U₀ (quotient_projection g hg x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Z X
    apply L.injective
    change L ⁅(Z : R.Algebra), X⁆ = L 0
    rw [LieEquiv.map_lie, map_zero]
    exact Prod.ext (hF.1 ⟨(L Z).1, Z.property.1⟩ (L X).1)
      (hU.1 ⟨(L Z).2, Z.property.2⟩ (L X).2)
  · intro Z hZ
    have h₁ := hf hZ
    have h₂ := hg hZ
    change f (R.exp (Z : R.Algebra)) ∈ M.lattice at h₁
    change g (R.exp (Z : R.Algebra)) ∈ N.lattice at h₂
    rw [hfexp] at h₁
    rw [hgexp] at h₂
    obtain ⟨a, ha⟩ := hF.2.1 ⟨(L Z).1, Z.property.1⟩ h₁
    obtain ⟨b, hb⟩ := hU.2.1 ⟨(L Z).2, Z.property.2⟩ h₂
    refine ⟨a + b, ?_⟩
    change η ⟨(L Z).1, Z.property.1⟩ + ζ ⟨(L Z).2, Z.property.2⟩ = _
    rw [ha, hb, Int.cast_add]
  · intro Z x
    induction x using Quotient.inductionOn' with
    | _ x =>
      let Z₁ : S := ⟨(L Z).1, Z.property.1⟩
      let Z₂ : U := ⟨(L Z).2, Z.property.2⟩
      change F (QuotientGroup.mk (f (R.exp (Z : R.Algebra) * x))) *
          U₀ (QuotientGroup.mk (g (R.exp (Z : R.Algebra) * x))) =
        additivePhase (η Z₁ + ζ Z₂) *
          (F (QuotientGroup.mk (f x)) * U₀ (QuotientGroup.mk (g x)))
      rw [map_mul, map_mul, hfexp, hgexp]
      change F (G.exp (Z₁ : G.Algebra) • QuotientGroup.mk (f x)) *
          U₀ (P.exp (Z₂ : P.Algebra) • QuotientGroup.mk (g x)) = _
      rw [hF.2.2, hU.2.2, phase_add]
      ring

/-- Interleave two ordered bases by their layer weights, preserving the
relative order of the vectors from each factor. -/
private theorem interleave_by_weight {d e : ℕ} (w : Fin d → ℕ) (v : Fin e → ℕ)
    (hw : Monotone w) (hv : Monotone v) :
    ∃ b : Fin (d+e) ≃ Fin d ⊕ Fin e, Monotone (Sum.elim w v ∘ b) ∧
      StrictMono (b.symm ∘ Sum.inl) ∧ StrictMono (b.symm ∘ Sum.inr) := by
  let c : Fin d ⊕ Fin e ≃ Fin (d+e) := finSumFinEquiv
  let f : Fin (d+e) → ℕ := Sum.elim w v ∘ c.symm
  let s := Tuple.sort f
  let b := s.trans c.symm
  have hsort := Tuple.eq_sort_iff.mp (show s = Tuple.sort f from rfl)
  have ht {i j : Fin (d + e)} (hij : i < j) (hij' : f i ≤ f j) : s.symm i < s.symm j := by
    by_contra! h
    have hne : s.symm j ≠ s.symm i := fun he => hij.ne (s.symm.injective he).symm
    have hs : s.symm j < s.symm i := lt_of_le_of_ne h hne
    have hs' := hsort.1 hs.le
    have hf : f j ≤ f i := by simpa [Function.comp_def] using hs'
    have hj : j < i := by
      simpa using hsort.2 _ _ hs (by simpa using hf.antisymm hij')
    exact hij.not_gt hj
  refine ⟨b, hsort.1, ?_, ?_⟩
  · intro i j hij
    change s.symm (c (Sum.inl i)) < s.symm (c (Sum.inl j))
    apply ht
    · change i.val < j.val
      exact hij
    · simpa [f] using hw hij.le
  · intro i j hij
    change s.symm (c (Sum.inr i)) < s.symm (c (Sum.inr j))
    apply ht
    · change d + i.val < d + j.val
      exact Nat.add_lt_add_left hij d
    · simpa [f] using hv hij.le

private theorem prod_ofFn_embedding {G : Type*} [Monoid G] {d n : ℕ}
    (e : Fin d → Fin n) (he : StrictMono e) (p : Fin n → Option (Fin d))
    (hp : ∀ j i, p j = some i ↔ e i = j) (f : Fin d → G) :
    (List.ofFn (fun j => (p j).elim 1 f)).prod = (List.ofFn f).prod := by
  let L := List.ofFn (id : Fin n → Fin n)
  have h₁ : (L.filterMap p).Pairwise (· < ·) := by
    rw [List.pairwise_filterMap]
    apply List.pairwise_ofFn.mpr
    intro x y hxy a ha b hb
    rw [← (hp x a).mp ha, ← (hp y b).mp hb] at hxy
    exact he.lt_iff_lt.mp hxy
  have h₂ : (List.ofFn (id : Fin d → Fin d)).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun _ _ h => h
  have hmem (j : Fin d) : j ∈ L.filterMap p := by
    exact List.mem_filterMap.mpr ⟨e j, List.mem_ofFn.mpr ⟨e j, rfl⟩, (hp _ _).mpr rfl⟩
  have hperm : List.Perm (L.filterMap p) (List.ofFn (id : Fin d → Fin d)) :=
    (List.subperm_of_subset (h₁.imp fun h => ne_of_lt h)
      (fun j _ => List.mem_ofFn.mpr ⟨j, rfl⟩)).antisymm
      (List.subperm_of_subset (h₂.imp fun h => ne_of_lt h) fun j _ => hmem j)
  have hL := List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => (hab.not_gt hba).elim) h₁ h₂ hperm
  have hprod (l : List (Fin n)) :
      (l.map fun j => (p j).elim 1 f).prod = ((l.filterMap p).map f).prod := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      cases h : p j <;> simp [h, ih]
  simpa [L, List.map_ofFn, Function.comp_def] using
    (hprod L).trans (congrArg (fun l : List (Fin d) => (l.map f).prod) hL)

private def productBasis {G P R : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (B : Module.Basis (Fin d) ℝ G.Algebra) (E : Module.Basis (Fin e) ℝ P.Algebra)
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (b : Fin (d+e) ≃ Fin d ⊕ Fin e) : Module.Basis (Fin (d+e)) ℝ R.Algebra :=
  ((B.prod E).reindex b.symm).map L.toLinearEquiv.symm

private theorem orderedExponential_product {G P R : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (B : Module.Basis (Fin d) ℝ G.Algebra) (E : Module.Basis (Fin e) ℝ P.Algebra)
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (f : R.G ≃* (G.G × P.G)) (hf : ∀ Z, f (R.exp Z) = (G.exp (L Z).1, P.exp (L Z).2))
    (b : Fin (d+e) ≃ Fin d ⊕ Fin e)
    (hb₁ : StrictMono (b.symm ∘ Sum.inl)) (hb₂ : StrictMono (b.symm ∘ Sum.inr))
    (x : Fin (d+e) → ℝ) :
    f (orderedExponential (productBasis B E L b) x) =
      (orderedExponential B (x ∘ b.symm ∘ Sum.inl),
       orderedExponential E (x ∘ b.symm ∘ Sum.inr)) := by
  classical
  have hexp (j : Fin (d + e)) :
      f (R.exp (x j • productBasis B E L b j)) =
        Sum.elim (fun i : Fin d => (G.exp (x (b.symm (.inl i)) • B i), 1))
          (fun i : Fin e => (1, P.exp (x (b.symm (.inr i)) • E i))) (b j) := by
    rw [hf, map_smul]
    simp only [productBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
      Equiv.symm_symm]
    change (G.exp (x j • (L (L.symm ((B.prod E) (b j)))).1),
      P.exp (x j • (L (L.symm ((B.prod E) (b j)))).2)) = _
    rw [LieEquiv.apply_symm_apply, Module.Basis.prod_apply]
    cases h : b j with
    | inl i =>
      have hj := b.symm_apply_apply j
      rw [h] at hj
      simp [hj, (ExpDerivative.exponential P).1.1]
    | inr i =>
      have hj := b.symm_apply_apply j
      rw [h] at hj
      simp [hj, (ExpDerivative.exponential G).1.1]
  have hleft (j : Fin (d + e)) (i : Fin d) :
      (b j).getLeft? = some i ↔ b.symm (.inl i) = j := by
    rw [Equiv.symm_apply_eq]
    cases b j <;> simp [eq_comm]
  have hright (j : Fin (d + e)) (i : Fin e) :
      (b j).getRight? = some i ↔ b.symm (.inr i) = j := by
    rw [Equiv.symm_apply_eq]
    cases b j <;> simp [eq_comm]
  unfold orderedExponential
  rw [map_list_prod, List.map_ofFn]
  apply Prod.ext
  · change (MonoidHom.fst G.G P.G) (_ : G.G × P.G) = _
    rw [map_list_prod, List.map_ofFn]
    convert prod_ofFn_embedding _ hb₁ (fun j => (b j).getLeft?) hleft
      (fun i => G.exp (x (b.symm (.inl i)) • B i)) using 2 <;> try rfl
    congr 1
    funext j
    change (f (R.exp (x j • productBasis B E L b j))).1 = _
    rw [hexp]
    cases b j <;> rfl
  · change (MonoidHom.snd G.G P.G) (_ : G.G × P.G) = _
    rw [map_list_prod, List.map_ofFn]
    convert prod_ofFn_embedding _ hb₂ (fun j => (b j).getRight?) hright
      (fun i => P.exp (x (b.symm (.inr i)) • E i)) using 2 <;> try rfl
    congr 1
    funext j
    change (f (R.exp (x j • productBasis B E L b j))).2 = _
    rw [hexp]
    cases b j <;> rfl

private theorem productBasis_repr {G P R : NilpotentLieGroup.{u,v}} {d e : ℕ}
    (B : Module.Basis (Fin d) ℝ G.Algebra) (E : Module.Basis (Fin e) ℝ P.Algebra)
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (b : Fin (d+e) ≃ Fin d ⊕ Fin e) (x : R.Algebra) (j : Fin (d+e)) :
    (productBasis B E L b).repr x j =
      Sum.elim (fun i => B.repr (L x).1 i) (fun i => E.repr (L x).2 i) (b j) := by
  rw [productBasis, Module.Basis.map_repr]
  change (((B.prod E).reindex b.symm).repr (L x)) j = _
  rw [Module.Basis.repr_reindex]
  change ((B.prod E).repr (L x)) (b j) = _
  cases h : b j with
  | inl i => exact Module.Basis.prod_repr_inl _ _ _ _
  | inr i => exact Module.Basis.prod_repr_inr _ _ _ _

open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem productBasis_ideal {G P R : NilpotentLieGroup.{u,v}} {s t d e : ℕ}
    {M : FilteredNilmanifold G s} {N : FilteredNilmanifold P t}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis N e)
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (b : Fin (d+e) ≃ Fin d ⊕ Fin e)
    (hb₁ : StrictMono (b.symm ∘ Sum.inl)) (hb₂ : StrictMono (b.symm ∘ Sum.inr))
    (n : ℕ) (X Z : R.Algebra) (hZ : Z ∈ basisTail (productBasis B.basis E.basis L b) n) :
    ⁅X, Z⁆ ∈ basisTail (productBasis B.basis E.basis L b) n := by
  rw [mem_tail_iff_coords] at hZ ⊢
  intro j hj
  rw [productBasis_repr, LieEquiv.map_lie]
  cases h : b j with
  | inl i =>
    change B.basis.repr ⁅(L X).1, (L Z).1⁆ i = 0
    have hz : (L Z).1 ∈ basisTail (fun k => B.basis k) (i.val + 1) := by
      rw [mem_tail_iff_coords]
      intro k hk
      have hk' : (b.symm (.inl k)).val < n := by
        have hle := hb₁.monotone (show k ≤ i by exact Nat.le_of_lt_succ hk)
        change b.symm (.inl k) ≤ b.symm (.inl i) at hle
        rw [← h, b.symm_apply_apply] at hle
        exact lt_of_le_of_lt hle hj
      simpa only [productBasis_repr, b.apply_symm_apply, Sum.elim_inl] using hZ _ hk'
    exact (mem_tail_iff_coords B.basis _ _).mp (B.ideal_tail _ _ _ hz) i (by omega)
  | inr i =>
    change E.basis.repr ⁅(L X).2, (L Z).2⁆ i = 0
    have hz : (L Z).2 ∈ basisTail (fun k => E.basis k) (i.val + 1) := by
      rw [mem_tail_iff_coords]
      intro k hk
      have hk' : (b.symm (.inr k)).val < n := by
        have hle := hb₂.monotone (show k ≤ i by exact Nat.le_of_lt_succ hk)
        change b.symm (.inr k) ≤ b.symm (.inr i) at hle
        rw [← h, b.symm_apply_apply] at hle
        exact lt_of_le_of_lt hle hj
      simpa only [productBasis_repr, b.apply_symm_apply, Sum.elim_inr] using hZ _ hk'
    exact (mem_tail_iff_coords E.basis _ _).mp (E.ideal_tail _ _ _ hz) i (by omega)


private def basisWeight {G : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {M : FilteredNilmanifold G t} (B : AdaptedIntegralBasis M d) (j : Fin d) : ℕ := by
  classical
  exact ((Finset.range (t+1)).filter (fun i => B.basis j ∈ M.lieLayer i)).sup id

private theorem le_basisWeight_iff {G : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {M : FilteredNilmanifold G t} (B : AdaptedIntegralBasis M d) (i : ℕ) (j : Fin d) :
    i ≤ basisWeight B j ↔ B.basis j ∈ M.lieLayer i := by
  classical
  constructor
  · intro h
    by_cases hi : i = 0
    · simp [hi, FilteredLieGroup.lieLayer, FilteredNilmanifold.toFilteredLieGroup, M.layer_zero]
    · by_contra hn
      have hh : basisWeight B j ≤ i - 1 := by
        unfold basisWeight
        apply Finset.sup_le
        intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        have hl : k < i := lt_of_not_ge (fun hki => hn (M.decreasing hki hk'))
        change k ≤ i - 1
        omega
      omega
  · intro h
    have hi : i ≤ t := by
      by_contra! hi
      have he : G.exp (B.basis j) = 1 := by
        change G.exp (B.basis j) ∈ M.layer i at h
        simpa [M.trivial i hi] using h
      apply B.basis.ne_zero j
      exact (Bch.diffeomorphism G).1.injective (he.trans (ExpDerivative.exponential G).1.1.symm)
    unfold basisWeight
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)

private theorem monotone_basisWeight {G : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {M : FilteredNilmanifold G t} (B : AdaptedIntegralBasis M d) :
    Monotone (basisWeight B) := by
  intro j k hjk
  rw [le_basisWeight_iff]
  have hj := (le_basisWeight_iff B (basisWeight B j) j).mp le_rfl
  obtain ⟨cut, _, hc⟩ := B.adapted_tail (basisWeight B j)
  rw [hc] at hj ⊢
  apply Submodule.subset_span
  refine ⟨k, ?_, rfl⟩
  change cut ≤ k.val
  apply le_trans ?_ (show j.val ≤ k.val from hjk)
  by_contra! h
  have hj' := (mem_tail_iff_coords B.basis cut _).mp hj j h
  simpa using hj'

private theorem monotone_threshold {d : ℕ} (w : Fin d → ℕ) (hw : Monotone w) (k : ℕ) :
    ∃ n ≤ d, ∀ j : Fin d, j.val < n ↔ w j < k := by
  classical
  let p (n : ℕ) := ∀ j : Fin d, j.val = n → k ≤ w j
  have hex : ∃ n, p n := ⟨d, fun j hj => (j.isLt.ne hj).elim⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (fun j hj => (j.isLt.ne hj).elim), ?_⟩
  intro j
  constructor
  · intro hj
    by_contra! hwj
    apply (Nat.find_min hex hj)
    intro q hq
    have he : q = j := Fin.ext hq
    simpa [he] using hwj
  · intro hj
    by_contra! hn
    let a : Fin d := ⟨Nat.find hex, lt_of_le_of_lt hn j.isLt⟩
    exact hj.not_ge ((Nat.find_spec hex a rfl).trans (hw hn))


private theorem mem_layer_iff_weight_coords {G : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {M : FilteredNilmanifold G t} (B : AdaptedIntegralBasis M d) (k : ℕ) (x : G.Algebra) :
    x ∈ M.lieLayer k ↔ ∀ j, basisWeight B j < k → B.basis.repr x j = 0 := by
  obtain ⟨n, _, hn⟩ := B.adapted_tail k
  have hcut (j : Fin d) : basisWeight B j < k ↔ j.val < n := by
    rw [lt_iff_not_ge, le_basisWeight_iff, hn, SetLike.mem_coe, mem_tail_iff_coords]
    constructor
    · intro h
      by_contra! hj
      apply h
      apply (mem_tail_iff_coords B.basis _ _).mp
      exact Submodule.subset_span ⟨j, hj, rfl⟩
    · intro hj h
      have hzero := h j hj
      simpa using hzero
  simp only [hcut, hn, SetLike.mem_coe, mem_tail_iff_coords]

private theorem adapted_product_basis {G P R : NilpotentLieGroup.{u,v}} {s t r d e : ℕ}
    {M : FilteredNilmanifold G s} {N : FilteredNilmanifold P t}
    {W : FilteredNilmanifold R r}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis N e)
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (f : R.G ≃* (G.G × P.G)) (hf : ∀ Z, f (R.exp Z) = (G.exp (L Z).1, P.exp (L Z).2))
    (hΓ : W.lattice = (M.lattice.prod N.lattice).comap f.toMonoidHom)
    (hLayer : ∀ i, W.layer i = ((M.layer i).prod (N.layer i)).comap f.toMonoidHom)
    (b : Fin (d+e) ≃ Fin d ⊕ Fin e)
    (hb : Monotone (Sum.elim (basisWeight B) (basisWeight E) ∘ b))
    (hb₁ : StrictMono (b.symm ∘ Sum.inl)) (hb₂ : StrictMono (b.symm ∘ Sum.inr)) :
    ∃ H : AdaptedIntegralBasis W (d+e), H.basis = productBasis B.basis E.basis L b := by
  let D := productBasis B.basis E.basis L b
  have hprod := orderedExponential_product B.basis E.basis L f hf b hb₁ hb₂
  refine ⟨{
    basis := D
    ideal_tail := productBasis_ideal B E L b hb₁ hb₂
    adapted_tail := ?_
    bijective := ⟨?_, ?_⟩
    integral := ?_
  }, rfl⟩
  · intro k
    obtain ⟨n, hn, hcut⟩ := monotone_threshold _ hb k
    refine ⟨n, hn, ?_⟩
    ext x
    have hl : x ∈ W.lieLayer k ↔ (L x).1 ∈ M.lieLayer k ∧ (L x).2 ∈ N.lieLayer k := by
      change R.exp x ∈ W.layer k ↔ G.exp (L x).1 ∈ M.layer k ∧ P.exp (L x).2 ∈ N.layer k
      rw [hLayer]
      change (f (R.exp x)).1 ∈ M.layer k ∧ (f (R.exp x)).2 ∈ N.layer k ↔ _
      rw [hf]
    rw [hl, SetLike.mem_coe, mem_tail_iff_coords, mem_layer_iff_weight_coords B,
      mem_layer_iff_weight_coords E]
    simp only [hcut, Function.comp_apply, D, productBasis_repr]
    constructor
    · rintro ⟨h₁, h₂⟩ j hj
      cases h : b j with
      | inl i => exact h₁ i (by simpa [h] using hj)
      | inr i => exact h₂ i (by simpa [h] using hj)
    · intro h
      constructor
      · intro j hj
        simpa using h (b.symm (.inl j)) (by simpa using hj)
      · intro j hj
        simpa using h (b.symm (.inr j)) (by simpa using hj)
  · intro x y hxy
    have he := congrArg f hxy
    rw [hprod, hprod] at he
    have h₁ := B.bijective.1 (congrArg Prod.fst he)
    have h₂ := E.bijective.1 (congrArg Prod.snd he)
    funext j
    cases h : b j with
    | inl i => simpa only [Function.comp_apply, ← h, b.symm_apply_apply] using congrFun h₁ i
    | inr i => simpa only [Function.comp_apply, ← h, b.symm_apply_apply] using congrFun h₂ i
  · intro y
    obtain ⟨x₁, h₁⟩ := B.bijective.2 (f y).1
    obtain ⟨x₂, h₂⟩ := E.bijective.2 (f y).2
    refine ⟨Sum.elim x₁ x₂ ∘ b, f.injective ?_⟩
    rw [hprod]
    exact Prod.ext (by simpa [Function.comp_def] using h₁)
      (by simpa [Function.comp_def] using h₂)
  · ext y
    change (∃ z : Fin (d+e) → ℤ, orderedExponential D (fun j => (z j : ℝ)) = y) ↔ y ∈ W.lattice
    rw [hΓ]
    change _ ↔ (f y).1 ∈ (M.lattice : Set G.G) ∧ (f y).2 ∈ (N.lattice : Set P.G)
    rw [← B.integral, ← E.integral]
    constructor
    · rintro ⟨z, rfl⟩
      rw [hprod]
      exact ⟨⟨z ∘ b.symm ∘ Sum.inl, rfl⟩, ⟨z ∘ b.symm ∘ Sum.inr, rfl⟩⟩
    · rintro ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
      refine ⟨Sum.elim z₁ z₂ ∘ b, f.injective ?_⟩
      rw [hprod]
      exact Prod.ext (by simpa [Function.comp_def] using hz₁)
        (by simpa [Function.comp_def] using hz₂)


private theorem productBasis_structure_height {G P R : NilpotentLieGroup.{u,v}} {s t r d e : ℕ}
    {M : FilteredNilmanifold G s} {N : FilteredNilmanifold P t}
    {W : FilteredNilmanifold R r}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis N e)
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (b : Fin (d+e) ≃ Fin d ⊕ Fin e) (H : AdaptedIntegralBasis W (d+e))
    (hH : H.basis = productBasis B.basis E.basis L b) (K : ℝ) (hK : 1 ≤ K)
    (hB : B.structureConstantsHeightAtMost K) (hE : E.structureConstantsHeightAtMost K) :
    H.structureConstantsHeightAtMost K := by
  have hprod (i : Fin (d+e)) :
      L (H.basis i) = Sum.elim (fun j => (B.basis j, 0)) (fun j => (0, E.basis j)) (b i) := by
    rw [hH, productBasis, Module.Basis.map_apply, Module.Basis.reindex_apply]
    change L (L.symm ((B.basis.prod E.basis) (b i))) = _
    rw [LieEquiv.apply_symm_apply, Module.Basis.prod_apply]
    cases b i <;> rfl
  have hzero : RationalEntryHeightAtMost 0 K := ⟨0, by simp, by simpa [rationalHeight]⟩
  intro i j k
  rw [hH, productBasis_repr, ← hH, LieEquiv.map_lie, hprod, hprod]
  rcases b i with i | i <;> rcases b j with j | j <;> rcases b k with k | k
  · exact hB i j k
  · simpa [LieAlgebra.Prod.bracket_apply] using hzero
  · simpa [LieAlgebra.Prod.bracket_apply] using hzero
  · simpa [LieAlgebra.Prod.bracket_apply] using hzero
  · simpa [LieAlgebra.Prod.bracket_apply] using hzero
  · simpa [LieAlgebra.Prod.bracket_apply] using hzero
  · simpa [LieAlgebra.Prod.bracket_apply] using hzero
  · exact hE i j k

private theorem orderedChart_product {G P R : NilpotentLieGroup.{u,v}} {s t r d e : ℕ}
    {M : FilteredNilmanifold G s} {N : FilteredNilmanifold P t}
    {W : FilteredNilmanifold R r}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis N e)
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (f : R.G ≃* (G.G × P.G)) (hf : ∀ Z, f (R.exp Z) = (G.exp (L Z).1, P.exp (L Z).2))
    (b : Fin (d+e) ≃ Fin d ⊕ Fin e) (H : AdaptedIntegralBasis W (d+e))
    (hH : H.basis = productBasis B.basis E.basis L b)
    (hb₁ : StrictMono (b.symm ∘ Sum.inl)) (hb₂ : StrictMono (b.symm ∘ Sum.inr))
    (x : R.G) :
    B.orderedChart (f x).1 = H.orderedChart x ∘ b.symm ∘ Sum.inl ∧
    E.orderedChart (f x).2 = H.orderedChart x ∘ b.symm ∘ Sum.inr := by
  have hprod := orderedExponential_product B.basis E.basis L f hf b hb₁ hb₂ (H.orderedChart x)
  rw [← hH] at hprod
  have h : orderedExponential H.basis (H.orderedChart x) = x := H.orderedChart.symm_apply_apply x
  rw [h] at hprod
  exact ⟨B.bijective.1 ((B.orderedChart.symm_apply_apply _).trans (congrArg Prod.fst hprod)),
    E.bijective.1 ((E.orderedChart.symm_apply_apply _).trans (congrArg Prod.snd hprod))⟩

private theorem controlled_span {ι : Type*} {A : ℝ} {C d : ℕ}
    (hd : ControlledCount A C d) (B : ι → Fin d → ℚ)
    (hB : ∀ i j, (rationalHeight (B i j) : ℝ) ≤ Q A C) :
    ControlledSubspace A C (Submodule.span ℝ (Set.range fun i j => (B i j : ℝ))) := by
  let S : Set (Fin d → ℝ) := Set.range fun i j => (B i j : ℝ)
  obtain ⟨f, hf, hs, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  choose k hk using hf
  let M : Matrix (Fin d) (Fin (Module.finrank ℝ (Submodule.span ℝ S))) ℚ := fun j i => B (k i) j
  have hM : (fun i j => (M j i : ℝ)) = f := funext hk
  have hr : Module.finrank ℝ (Submodule.span ℝ S) ≤ d := by
    simpa using Submodule.finrank_le (Submodule.span ℝ S)
  exact ⟨_, M, hd, (Nat.cast_le.mpr hr).trans hd, fun j i => hB (k i) j, hM ▸ hli, hM ▸ hs⟩

private theorem controlled_sup {A : ℝ} {C d : ℕ}
    {V W : Submodule ℝ (Fin d → ℝ)}
    (hV : ControlledSubspace A C V) (hW : ControlledSubspace A C W) :
    ControlledSubspace A C (V ⊔ W) := by
  obtain ⟨m, B, hd, _, hB, _, hV⟩ := hV
  obtain ⟨n, E, _, _, hE, _, hW⟩ := hW
  let F : Fin m ⊕ Fin n → Fin d → ℚ := Sum.elim (fun i j => B j i) (fun i j => E j i)
  have hr : Set.range (fun i j => (F i j : ℝ)) =
      Set.range (fun i j => (B j i : ℝ)) ∪ Set.range (fun i j => (E j i : ℝ)) := by
    ext x
    constructor
    · rintro ⟨i | i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr i, rfl⟩
  rw [← hV, ← hW, ← Submodule.span_union, ← hr]
  exact controlled_span hd F (fun i j => by cases i with | inl i => exact hB j i | inr i => exact hE j i)

private theorem controlled_map_basis {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : ℝ} {C d : ℕ} (hd : ControlledCount A C d)
    (b : E ≃ₗ[ℝ] (Fin d → ℝ)) (S : Submodule ℝ E) (a : Module.Basis ι ℝ S)
    (ha : ∀ i j, ∃ q : ℚ, (q : ℝ) = b (a i : E) j ∧ (rationalHeight q : ℝ) ≤ Q A C) :
    ControlledSubspace A C (S.map b.toLinearMap) := by
  choose q hq hH using ha
  have hcol : (fun i j => (q i j : ℝ)) = fun i => b (a i : E) :=
    funext fun i => funext (hq i)
  have hspan : Submodule.span ℝ (Set.range fun i => b (a i : E)) = S.map b.toLinearMap := by
    have he : (fun i => b (a i : E)) = (b.toLinearMap.comp S.subtype) ∘ a := rfl
    rw [he, Set.range_comp, Submodule.span_image, a.span_eq, Submodule.map_top,
      LinearMap.range_comp, Submodule.range_subtype]
  simpa only [hcol, hspan] using controlled_span hd q hH

private def supportedSpace {d : ℕ} (p : Fin d → Prop) : Submodule ℝ (Fin d → ℝ) where
  carrier := {z | ∀ i, ¬p i → z i = 0}
  add_mem' h₁ h₂ i hi := by simp [h₁ i hi, h₂ i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ h i hi := by simp [h i hi]

private theorem controlled_supported {A : ℝ} {C d : ℕ} (hA : 2 ≤ A)
    (hd : ControlledCount A C d) (p : Fin d → Prop) :
    ControlledSubspace A C (supportedSpace p) := by
  classical
  let B (i j : Fin d) : ℚ := if p i ∧ j = i then 1 else 0
  have hheight (i j : Fin d) : (rationalHeight (B i j) : ℝ) ≤ Q A C := by
    have hQ : 1 ≤ Q A C := Real.one_le_exp (by unfold power; positivity)
    by_cases h : p i ∧ j = i <;> simpa [B, h, rationalHeight] using hQ
  have hspan : Submodule.span ℝ (Set.range fun i j => (B i j : ℝ)) = supportedSpace p := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩ j hj
      have h : ¬ (p i ∧ j = i) := fun ⟨hp, he⟩ => hj (he ▸ hp)
      simp [B, h]
    · intro z hz
      have he : z = ∑ i : Fin d, z i • fun j => (B i j : ℝ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · by_cases h : p j
          · simp [B, h]
          · have hj : z j = 0 := hz j h
            simp [hj]
        · intro i _ hij
          simp [B, Ne.symm hij]
        · simp
      rw [he]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← hspan]
  exact controlled_span hd B hheight


private theorem supported_complement {d : ℕ} (p : Fin d → Prop) :
    Disjoint (supportedSpace p) (supportedSpace fun i => ¬p i) ∧
      supportedSpace p ⊔ (supportedSpace fun i => ¬p i) = ⊤ := by
  classical
  constructor
  · rw [disjoint_iff_inf_le]
    intro z hz
    change z = 0
    funext i
    by_cases h : p i
    · exact hz.2 i (not_not_intro h)
    · exact hz.1 i h
  · apply eq_top_iff.mpr
    intro z _
    refine Submodule.mem_sup.mpr ⟨fun i => if p i then z i else 0, ?_,
      fun i => if p i then 0 else z i, ?_, ?_⟩
    · intro i hi
      simp [hi]
    · intro i hi
      simp [not_not.mp hi]
    · ext i
      by_cases hi : p i <;> simp [hi]

private theorem quotient_of_supported_layer (C : ℕ) :
    ∃ D : ℕ, ∀ {d : ℕ} {A : ℝ}, 2 ≤ A → ControlledCount A C d →
      ∀ (p : Fin d → Prop) (K : Submodule ℝ (Fin d → ℝ)),
      ControlledSubspace A C K → K ≤ supportedSpace p →
      ∃ (m : ℕ) (T : Matrix (Fin m) (Fin d) ℚ),
        IsQuotientCoordinateMap A D (K ⊔ supportedSpace (fun i => ¬p i)) T ∧
        (∀ z : Fin d → ℝ, ∃ x ∈ supportedSpace p, z - x ∈ LinearMap.ker (RatNSpec.realMap T)) ∧
        (supportedSpace p ⊓ LinearMap.ker (RatNSpec.realMap T)) = K := by
  obtain ⟨D, hquot⟩ := RatN.quotient C
  refine ⟨D, ?_⟩
  intro d A hA hd p K hK hKS
  let W := supportedSpace (fun i => ¬p i)
  have hc := supported_complement p
  have hW := controlled_supported hA hd (fun i => ¬p i)
  obtain ⟨m, T, hT⟩ := (hquot A d (K ⊔ W) hA (controlled_sup hK hW)).1
  have hk : LinearMap.ker (RatNSpec.realMap T) = K ⊔ W := hT.2.2.2.2
  refine ⟨m, T, hT, ?_, ?_⟩
  · intro z
    have hz : z ∈ supportedSpace p ⊔ W := by rw [hc.2]; exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨x, hx, ?_⟩
    rw [hk, add_sub_cancel_left]
    exact (le_sup_right : W ≤ K ⊔ W) hy
  · rw [hk]
    apply le_antisymm ?_ (le_inf hKS le_sup_left)
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz.2
    have hxy : x + y ∈ supportedSpace p := hz.1
    have hy' : y ∈ supportedSpace p := by
      simpa using (supportedSpace p).sub_mem hxy (hKS hx)
    have hy0 : y = 0 := by
      have hbot : y ∈ (⊥ : Submodule ℝ (Fin d → ℝ)) :=
        (disjoint_iff_inf_le.mp hc.1) ⟨hy', hy⟩
      simpa using hbot
    simpa [hy0] using hx

open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem coordinate_layer_support {G : NilpotentLieGroup.{u,v}} {t d : ℕ}
    (M : FilteredNilmanifold G t) (B : AdaptedIntegralBasis M d) (i : ℕ)
    (hLayer : (lieLayerSpace M i : Set G.Algebra) = M.lieLayer i) :
    ∃ n ≤ d, (lieLayerSpace M i).map B.basis.equivFun.toLinearMap =
      supportedSpace (fun j => n ≤ j.val) := by
  obtain ⟨n, hn, hn'⟩ := B.adapted_tail i
  refine ⟨n, hn, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ j hj
    have hx' : x ∈ basisTail (fun k => B.basis k) n := by
      change x ∈ (lieLayerSpace M i : Set G.Algebra) at hx
      rwa [hLayer, hn'] at hx
    exact (mem_tail_iff_coords B.basis n x).mp hx' j (lt_of_not_ge hj)
  · intro hz
    refine ⟨B.basis.equivFun.symm z, ?_, B.basis.equivFun.apply_symm_apply z⟩
    change B.basis.equivFun.symm z ∈ (lieLayerSpace M i : Set G.Algebra)
    rw [hLayer, hn', SetLike.mem_coe, mem_tail_iff_coords]
    intro j hj
    have h : B.basis.equivFun (B.basis.equivFun.symm z) j = z j :=
      congrFun (B.basis.equivFun.apply_symm_apply z) j
    exact h.trans (hz j hj.not_ge)

open private heightCap cap_pos cap_le budget_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private twoBracketSpace bracketSpace_le_layer layer_antitone from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

private theorem controlled_coefficient_coordinates (C : ℕ) :
    ∃ D : ℕ, ∀ {G : NilpotentLieGroup.{u,v}} {t d : ℕ}
      (M : FilteredNilmanifold G t) (B : AdaptedIntegralBasis M d) (i : ℕ)
      (A : ℝ), 2 ≤ A → ControlledCount A C d →
      (∀ j, (lieLayerSpace M j : Set G.Algebra) = M.lieLayer j) →
      lieLayerSpace M (i+1) ⊔ weightBracketSpace M i ≤ lieLayerSpace M i →
      ControlledSubspace A C ((weightBracketSpace M i).map B.basis.equivFun.toLinearMap) →
      ∃ (m : ℕ) (c : CoefficientSpace M i ≃ₗ[ℝ] (Fin m → ℝ))
        (T : Matrix (Fin m) (Fin d) ℚ),
        ControlledCount A D m ∧ (∀ j k, (rationalHeight (T j k) : ℝ) ≤ Q A D) ∧
        ∀ X : lieLayerSpace M i,
          c (coefficientProjection M i X) = RatNSpec.realMap T (B.basis.equivFun (X : G.Algebra)) := by
  obtain ⟨D, hquot⟩ := quotient_of_supported_layer C
  refine ⟨D, ?_⟩
  intro G t d M B i A hA hd hLayer hle hBracket
  let L := B.basis.equivFun.toLinearMap
  let U := lieLayerSpace M (i+1) ⊔ weightBracketSpace M i
  obtain ⟨n, _, hn⟩ := coordinate_layer_support M B i (hLayer i)
  obtain ⟨k, _, hk⟩ := coordinate_layer_support M B (i+1) (hLayer (i+1))
  have hU : ControlledSubspace A C (U.map L) := by
    change ControlledSubspace A C ((lieLayerSpace M (i+1) ⊔ weightBracketSpace M i).map L)
    rw [Submodule.map_sup, show (lieLayerSpace M (i+1)).map L = _ from hk]
    exact controlled_sup (controlled_supported hA hd _) hBracket
  have hUL : U.map L ≤ supportedSpace (fun j => n ≤ j.val) :=
    hn ▸ Submodule.map_mono hle
  obtain ⟨m, T, hT, hCover, hKer⟩ := hquot hA hd (fun j => n ≤ j.val) (U.map L) hU hUL
  have hcov : ∀ z : Fin d → ℝ, ∃ x : lieLayerSpace M i,
      z - B.basis.equivFun (x : G.Algebra) ∈ LinearMap.ker (RatNSpec.realMap T) := by
    intro z
    obtain ⟨x, hx, hxz⟩ := hCover z
    have hx' : x ∈ (lieLayerSpace M i).map L := hn.symm ▸ hx
    obtain ⟨y, hy, rfl⟩ := hx'
    exact ⟨⟨y, hy⟩, hxz⟩
  have hkernel : LinearMap.ker (((RatNSpec.realMap T).comp L).comp
      (lieLayerSpace M i).subtype) = coefficientKernel M i := by
    ext y
    change L y.val ∈ LinearMap.ker (RatNSpec.realMap T) ↔ y.val ∈ U
    have hy : L y.val ∈ supportedSpace (fun j => n ≤ j.val) := hn ▸ ⟨y.val, y.property, rfl⟩
    constructor
    · intro hyT
      have hk : L y.val ∈ U.map L := hKer ▸ ⟨hy, hyT⟩
      obtain ⟨x, hx, he⟩ := hk
      exact (B.basis.equivFun.injective he) ▸ hx
    · intro hyU
      have hmap : L y.val ∈ U.map L := ⟨y.val, hyU, rfl⟩
      have him : L y.val ∈ supportedSpace (fun j => n ≤ j.val) ⊓
          LinearMap.ker (RatNSpec.realMap T) := hKer.symm ▸ hmap
      exact him.2

  obtain ⟨c, hc⟩ := quotient_coordinates_of_layer M B i T hT.2.2.2.1 hcov hkernel
  exact ⟨m, c, T, hT.2.1, hT.2.2.1, hc⟩

open private heightCap cap_pos cap_le budget_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN
open private twoBracketSpace bracketSpace_le_layer layer_antitone from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

private theorem coefficient_coordinates (t C : ℕ) :
    ∃ D : ℕ, ∀ {G : NilpotentLieGroup.{u,v}} {d : ℕ}
      (M : FilteredNilmanifold G t) (B : AdaptedIntegralBasis M d)
      (A : ℝ), 2 ≤ A → ControlledCount A C d → B.structureConstantsHeightAtMost (Q A C) →
      ∀ i : ℕ, ∃ (m : ℕ) (c : CoefficientSpace M i ≃ₗ[ℝ] (Fin m → ℝ))
        (T : Matrix (Fin m) (Fin d) ℚ),
        ControlledCount A D m ∧ (∀ j k, (rationalHeight (T j k) : ℝ) ≤ Q A D) ∧
        ∀ X : lieLayerSpace M i,
          c (coefficientProjection M i X) = RatNSpec.realMap T (B.basis.equivFun (X : G.Algebra)) := by
  obtain ⟨E, hbr⟩ := InvRankAlgebra.rationalBracketSpaces.{u,v} t
  let C' := max C ((C+3) * (3*E+1))
  obtain ⟨D, hcoord⟩ := controlled_coefficient_coordinates.{u,v} C'
  refine ⟨D, ?_⟩
  intro G d M B A hA hd hB i
  have hM := cap_pos hA C
  have hB' : B.structureConstantsHeightAtMost (heightCap A C : ℝ) := by
    intro i j k
    obtain ⟨q, hq, hh⟩ := hB i j k
    exact ⟨q, hq, Nat.cast_le.mpr (Nat.le_floor hh)⟩
  obtain ⟨e, a, ha⟩ := (hbr G d (heightCap A C) M B hM hB').2 i
  have hBd : (GridsSpec.budget d (heightCap A C) E : ℝ) ≤ Q A C' :=
    (budget_le hA hd hM (cap_le A C) E).trans
      (InvSize.boundsMonotone A _ _ hA (le_max_right ..)).2
  have hd' := hd.trans (InvSize.boundsMonotone A C C' hA (le_max_left ..)).1
  apply hcoord M B i A hA hd' (InvRankAlgebra.layer G t M.toFilteredLieGroup)
  · exact sup_le (layer_antitone M.toFilteredLieGroup (Nat.le_succ i))
      ((twoBracketSpace M.toFilteredLieGroup i).trans (bracketSpace_le_layer M.toFilteredLieGroup 2 i))
  · apply controlled_map_basis hd' B.basis.equivFun _ a
    intro j k
    obtain ⟨q, hq, hh⟩ := ha j k
    exact ⟨q, hq, hh.trans hBd⟩

private theorem controlled_middle_intersection (C : ℕ) :
    ∃ D : ℕ, ∀ {G : NilpotentLieGroup.{u,v}} {t d : ℕ}
      (M : FilteredNilmanifold G t) (B : AdaptedIntegralBasis M d)
      (A : ℝ), 2 ≤ A → ControlledCount A C d →
      ∀ (H : Subgroup G.G) (V : Submodule ℝ G.Algebra),
        B.subgroupHeightAtMost H (Q A C) →
        (V : Set G.Algebra) = G.exp ⁻¹' (H : Set G.G) →
        ∀ i : ℕ, ControlledSubspace A D ((V ⊓ lieLayerSpace M i).map B.basis.equivFun.toLinearMap) := by
  let C' := max C 1
  obtain ⟨D, hInter⟩ := RatN.intersection C'
  refine ⟨D, ?_⟩
  intro G t d M B A hA hd H V hH hV i
  have hUp := InvSize.boundsMonotone A C C' hA (le_max_left ..)
  have hd' := hd.trans hUp.1
  obtain ⟨_, U, e, a, hU, ha⟩ := hH
  have heq : U = V := SetLike.coe_injective (hU.trans hV.symm)
  subst U
  let L := B.basis.equivFun.toLinearMap
  have hV' : ControlledSubspace A C' (V.map L) := by
    apply controlled_map_basis hd' B.basis.equivFun V a
    intro j k
    obtain ⟨q, hq, hh⟩ := ha j k
    exact ⟨q, hq, hh.trans hUp.2⟩
  obtain ⟨n, _, hn⟩ := coordinate_layer_support M B i
    (InvRankAlgebra.layer G t M.toFilteredLieGroup i)
  have hLayer : ControlledSubspace A C' ((lieLayerSpace M i).map L) :=
    hn.symm ▸ controlled_supported hA hd' _
  let family : Fin 2 → Submodule ℝ (Fin d → ℝ) := ![V.map L, (lieLayerSpace M i).map L]
  have hf : ∀ j, ControlledSubspace A C' (family j) := by
    intro j
    fin_cases j
    · exact hV'
    · exact hLayer
  have hCount : ControlledCount A C' 2 :=
    hA.trans (by simpa [power] using (InvSize.boundsMonotone A 1 C' hA (le_max_right ..)).1)
  have h0 : RatNSpec.Small false A C' 1 1 (0 : Fin d → ℝ) :=
    (RatN.smallError A C' 1 1 _ hA).mpr ⟨by decide, by decide, fun j => by
      simp [Q, Real.exp_nonneg]⟩
  have hfamily : ∀ j, ∃ w ∈ family j, RatNSpec.Small false A C' 1 1 ((0 : Fin d → ℝ) - w) :=
    fun j => ⟨0, (family j).zero_mem, by simpa using h0⟩
  have h := (hInter A 1 1 d 2 hA (by decide) (by decide) hd' hCount family 0 false hf hfamily).1
  rw [Submodule.map_inf _ B.basis.equivFun.injective]
  have heq : (⨅ j, family j) = V.map L ⊓ (lieLayerSpace M i).map L := by
    ext z
    rw [Submodule.mem_iInf]
    exact ⟨fun h => ⟨h 0, h 1⟩, fun h j => by fin_cases j; exact h.1; exact h.2⟩
  rw [heq] at h
  exact h

open private cutoff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRestore
open private q_one_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RatN

private theorem controlled_binary_product {G P : NilpotentLieGroup.{u,v}} {t d e C : ℕ}
    {M : FilteredNilmanifold G t} {N : FilteredNilmanifold P t}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis N e) {A : ℝ} (hA : 2 ≤ A)
    (hd : ControlledCount A C d) (he : ControlledCount A C e)
    (hB : B.structureConstantsHeightAtMost (Q A C))
    (hE : E.structureConstantsHeightAtMost (Q A C)) :
    ∃ (R : NilpotentLieGroup.{u,v}) (W : FilteredNilmanifold R t)
      (H : AdaptedIntegralBasis W (d+e))
      (f : R.G ≃* (G.G × P.G)) (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
      (b : Fin (d+e) ≃ Fin d ⊕ Fin e),
      (∀ z, f (R.exp z) = (G.exp (L z).1, P.exp (L z).2)) ∧
      W.lattice = (M.lattice.prod N.lattice).comap f.toMonoidHom ∧
      (∀ i, W.layer i = ((M.layer i).prod (N.layer i)).comap f.toMonoidHom) ∧
      H.basis = productBasis B.basis E.basis L b ∧
      ControlledCount A (C+1) (d+e) ∧ H.structureConstantsHeightAtMost (Q A C) ∧
      (∀ x, ‖B.orderedChart (f x).1‖ ≤ ‖H.orderedChart x‖) ∧
      (∀ x, ‖E.orderedChart (f x).2‖ ≤ ‖H.orderedChart x‖) := by
  obtain ⟨R, f, L, hf, hfs, _, hExp⟩ := realize_product G P t (cutoff G M) (cutoff P N)
  obtain ⟨W, hΓ, hLayer⟩ := product_filtration M N f hf hfs
  obtain ⟨b, hsort, h₁, h₂⟩ := interleave_by_weight _ _ (monotone_basisWeight B) (monotone_basisWeight E)
  obtain ⟨H, hH⟩ := adapted_product_basis B E L f hExp hΓ hLayer b hsort h₁ h₂
  have hCount : ControlledCount A (C+1) (d+e) := by
    change (↑(d+e) : ℝ) ≤ A^(C+1)
    rw [Nat.cast_add, pow_succ]
    change (d : ℝ) + e ≤ A^C * A
    change (d : ℝ) ≤ A^C at hd
    change (e : ℝ) ≤ A^C at he
    exact (add_le_add hd he).trans (by nlinarith only [mul_le_mul_of_nonneg_left hA (pow_nonneg
      (show 0 ≤ A by linarith) C)])
  refine ⟨R, W, H, f, L, b, hExp, hΓ, hLayer, hH, hCount,
    productBasis_structure_height B E L b H hH _ (q_one_le hA C) hB hE, ?_, ?_⟩
  · intro x
    rw [(orderedChart_product B E L f hExp b H hH h₁ h₂ x).1]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => norm_le_pi_norm (H.orderedChart x) (b.symm (.inl j)))
  · intro x
    rw [(orderedChart_product B E L f hExp b H hH h₁ h₂ x).2]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => norm_le_pi_norm (H.orderedChart x) (b.symm (.inr j)))


open InvVerticalSpec

private theorem product_central_bounds {G P R : NilpotentLieGroup.{u,v}} {s t r d e j k C : ℕ}
    {M : FilteredNilmanifold G s} {N : FilteredNilmanifold P t}
    {W : FilteredNilmanifold R r}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis N e)
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra)) (b : Fin (d+e) ≃ Fin d ⊕ Fin e)
    (H : AdaptedIntegralBasis W (d+e)) (hH : H.basis = productBasis B.basis E.basis L b)
    {S : Submodule ℝ G.Algebra} {U : Submodule ℝ P.Algebra}
    (a : Module.Basis (Fin j) ℝ S) (c : Module.Basis (Fin k) ℝ U)
    (η : S →ₗ[ℝ] ℝ) (ξ : U →ₗ[ℝ] ℝ) {A : ℝ} (hA : 2 ≤ A)
    (hd : ControlledCount A C (d+e)) (hstr : H.structureConstantsHeightAtMost (Q A C))
    (hB : CentralBasisBounds B a A C) (hE : CentralBasisBounds E c A C)
    (hη : FrequencyHeight a (Q A C) η) (hξ : FrequencyHeight c (Q A C) ξ) :
    ∃ ac : Module.Basis (Fin (j+k)) ℝ ((S.prod U).comap L.toLinearEquiv.toLinearMap),
      CentralBasisBounds H ac A C ∧ FrequencyHeight ac (Q A C) (product_frequency L η ξ) := by
  let T := (S.prod U).comap L.toLinearEquiv.toLinearMap
  let p := L.toLinearEquiv.ofSubmodules T (S.prod U)
    (Submodule.map_comap_eq_of_surjective L.toLinearEquiv.surjective _)
  let e := (p.trans (S.prodEquiv U)).symm
  let b₀ : Fin j ⊕ Fin k ≃ Fin (j+k) := finSumFinEquiv
  let ac := ((a.prod c).reindex b₀).map e
  have hleft (i : Fin j) : (p.trans (S.prodEquiv U)) (ac (b₀ (.inl i))) = (a i, 0) := by
    simp [ac, e, Module.Basis.prod_apply]
  have hright (i : Fin k) : (p.trans (S.prodEquiv U)) (ac (b₀ (.inr i))) = (0, c i) := by
    simp [ac, e, Module.Basis.prod_apply]
  have hzero : RationalEntryHeightAtMost 0 (Q A C) := ⟨0, by simp,
    by simpa [rationalHeight] using q_one_le hA C⟩
  refine ⟨ac, ⟨hd, hstr, ?_⟩, ?_⟩
  · intro i m
    rw [hH, productBasis_repr]
    obtain ⟨i | i, rfl⟩ := b₀.surjective i
    · have hh : L (ac (b₀ (Sum.inl i)) : R.Algebra) = ((a i : G.Algebra), 0) :=
        congrArg (fun x : S × U => ((x.1 : G.Algebra), (x.2 : P.Algebra))) (hleft i)
      rw [hh]
      cases b m with
      | inl m => exact hB.2.2 i m
      | inr m => simpa using hzero
    · have hh : L (ac (b₀ (Sum.inr i)) : R.Algebra) = (0, (c i : P.Algebra)) :=
        congrArg (fun x : S × U => ((x.1 : G.Algebra), (x.2 : P.Algebra))) (hright i)
      rw [hh]
      cases b m with
      | inl m => simpa using hzero
      | inr m => exact hE.2.2 i m
  · intro i
    have hfreq (x : T) : product_frequency L η ξ x =
        η ((p.trans (S.prodEquiv U)) x).1 + ξ ((p.trans (S.prodEquiv U)) x).2 := rfl
    rw [hfreq]
    obtain ⟨i | i, rfl⟩ := b₀.surjective i
    · simpa only [hleft, map_zero, add_zero] using hη i
    · simpa only [hright, map_zero, zero_add] using hξ i

private theorem quadrupleCoordinates_injective {V : Type u} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (c : V ≃ₗ[ℝ] (Fin m → ℝ)) : Function.Injective (quadrupleCoordinates c) := by
  intro x y h
  funext b
  apply c.injective
  funext j
  have h' := congrFun h (finProdFinEquiv (b, j))
  change c (x (finProdFinEquiv.symm (finProdFinEquiv (b,j))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (b,j))).2 = _ at h'
  simpa only [quadrupleCoordinates, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply] using h' 

private theorem pad_controlled_basis {A : ℝ} {C d : ℕ} (hA : 2 ≤ A)
    (W : Submodule ℝ (Fin d → ℝ)) (hW : ControlledSubspace A C W) :
    ∃ (B : Matrix (Fin d) (Fin d) ℚ),
      (∀ i j, (InvSizeSpec.rationalHeight (B i j) : ℝ) ≤ Q A C) ∧
      Submodule.span ℝ (Set.range (fun j i => (B i j : ℝ))) = W := by
  classical
  obtain ⟨m, M, _, _, hM, hl, hW⟩ := hW
  have hm : m ≤ d := by
    simpa using hl.fintype_card_le_finrank
  let B : Matrix (Fin d) (Fin d) ℚ := fun i j =>
    if hj : j.val < m then M i ⟨j.val, hj⟩ else 0
  have hQ := q_one_le hA C
  refine ⟨B, fun i j => ?_, ?_⟩
  · by_cases h : j.val < m
    · simpa [B, h] using hM i ⟨j.val, h⟩
    · simpa [B, h, InvSizeSpec.rationalHeight] using hQ
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      by_cases h : j.val < m
      · rw [← hW]
        change (fun i => ((if hj : j.val < m then M i ⟨j.val, hj⟩ else 0 : ℚ) : ℝ)) ∈ _
        simp only [dite_eq_left h]
        exact Submodule.subset_span ⟨⟨j.val, h⟩, rfl⟩
      · simpa [B, h, Pi.zero_def] using W.zero_mem
    · rw [← hW]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply Submodule.subset_span
      refine ⟨Fin.castLE hm j, ?_⟩
      ext i
      simp [B, j.isLt]

private theorem rational_data_count (t C : ℕ) {A : ℝ} (hA : 2 ≤ A)
    (m : Fin (t + 1) → ℕ) (hm : ∀ i, ControlledCount A C (m i)) :
    ControlledCount A (C+C+t+4) (Fintype.card (Σ i, Fin (4*m i) × Fin (4*m i))) := by
  have ha : 0 ≤ A := by linarith
  have hb : ∀ i, ((4*m i : ℕ) : ℝ) ≤ A^(C+2) := by
    intro i
    have h4 : (4 : ℝ) ≤ A^2 := by nlinarith
    have hi : (m i : ℝ) ≤ A^C := hm i
    push_cast
    rw [pow_add, mul_comm (A^C)]
    exact mul_le_mul h4 hi (Nat.cast_nonneg _) (by positivity)
  have ht : ((t+1 : ℕ) : ℝ) ≤ A^t := by
    clear hb hm m
    induction t with
    | zero => norm_num
    | succ t ih =>
      have hh : (((t+1 : ℕ) : ℝ) + 1) ≤ ((t+1 : ℕ) : ℝ) * 2 := by push_cast; linarith
      rw [pow_succ]
      push_cast at ih hh ⊢
      exact hh.trans (mul_le_mul ih hA (by norm_num) (pow_nonneg ha _))
  rw [ControlledCount, Fintype.card_sigma, Nat.cast_sum]
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast only [Nat.cast_mul]
  calc
    _ ≤ ∑ _ : Fin (t+1), (A^(C+2)) * (A^(C+2)) :=
      Finset.sum_le_sum fun i _ => by
        exact mul_le_mul (by exact_mod_cast hb i) (by exact_mod_cast hb i) (by positivity) (by positivity)
    _ = ((t+1 : ℕ) : ℝ) * (A^(C+2) * A^(C+2)) := by simp [nsmul_eq_mul]
    _ ≤ A^t * (A^(C+2) * A^(C+2)) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = power A (C+C+t+4) := by
      rw [← pow_add, ← pow_add, power]
      congr 1
      omega

private theorem select_common_spaces (t C : ℕ) :
    ∃ D : ℕ, ∀ {G : NilpotentLieGroup.{u,v}} (M : FilteredNilmanifold G t)
      (A : ℝ) (N : ℕ) (m : Fin (t+1) → ℕ)
      (c : ∀ i : Fin (t+1), CoefficientSpace M i ≃ₗ[ℝ] (Fin (m i) → ℝ)),
      2 ≤ A → 0 < N → (∀ i : Fin (t+1), ControlledCount A C (m i)) →
      ∀ (S : Finset ShiftQuadruple)
        (J : ShiftQuadruple → ∀ i : Fin (t+1), Submodule ℝ (Fin 4 → CoefficientSpace M i)),
        (N : ℝ)^3 / Q A C ≤ (S.card : ℝ) →
        (∀ q ∈ S, ∀ i, ControlledSubspace A C ((J q i).map (quadrupleCoordinates (c i)))) →
        ∃ (S' : Finset ShiftQuadruple) (q₀ : ShiftQuadruple),
          S' ⊆ S ∧ q₀ ∈ S' ∧ (N : ℝ)^3 / Q A D ≤ (S'.card : ℝ) ∧
          ∀ q ∈ S', J q = J q₀ := by
  classical
  let E := C+C+t+4
  obtain ⟨D, hSelect⟩ := select_common_rational_data E
  refine ⟨D, ?_⟩
  intro G M A N m c hA hN hm S J hS hJ
  have hQ := (InvSize.boundsMonotone A C E hA (by dsimp [E]; omega)).2
  have hPad : ∀ q ∈ S, ∀ i,
      ∃ B : Matrix (Fin (4*m i)) (Fin (4*m i)) ℚ,
        (∀ a b, (InvSizeSpec.rationalHeight (B a b) : ℝ) ≤ Q A C) ∧
        Submodule.span ℝ (Set.range (fun j i => (B i j : ℝ))) =
          (J q i).map (quadrupleCoordinates (c i)) := fun q hq i =>
    pad_controlled_basis hA _ (hJ q hq i)
  choose mat hM hSpan using hPad
  let ι := Σ i, Fin (4*m i) × Fin (4*m i)
  let vals (q : ShiftQuadruple) (j : ι) : ℚ :=
    if hq : q ∈ S then mat q hq j.1 j.2.1 j.2.2 else 0
  have hv (q : ShiftQuadruple) (j : ι) : (InvSizeSpec.rationalHeight (vals q j) : ℝ) ≤ Q A E := by
    by_cases hq : q ∈ S
    · simpa [vals, hq] using (hM q hq j.1 j.2.1 j.2.2).trans hQ
    · simpa [vals, hq, InvSizeSpec.rationalHeight] using q_one_le hA E
  let data (q : ShiftQuadruple) : {f : ι → ℚ // ∀ j, (InvSizeSpec.rationalHeight (f j) : ℝ) ≤ Q A E} :=
    ⟨vals q, hv q⟩
  have hS' : (N : ℝ)^3 / Q A E ≤ (S.card : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hQ).trans hS
  obtain ⟨S', fixed, hsub, hcard, hfixed⟩ :=
    hSelect A N ι hA hN (rational_data_count t C hA m hm) S data hS'
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp
    ((div_pos (by positivity : 0 < (N : ℝ)^3) (Real.exp_pos _)).trans_le hcard))
  refine ⟨S', q₀, hsub, hq₀, hcard, fun q hq => ?_⟩
  funext i
  apply Submodule.map_injective_of_injective (quadrupleCoordinates_injective (c i))
  rw [← hSpan q (hsub hq) i, ← hSpan q₀ (hsub hq₀) i]
  have heq := (hfixed q hq).trans (hfixed q₀ hq₀).symm
  have hmEq : mat q (hsub hq) i = mat q₀ (hsub hq₀) i := by
    ext a b
    simpa [data, vals, hsub hq, hsub hq₀] using congrFun heq ⟨i, (a,b)⟩
  rw [hmEq]

private theorem coefficient_projection_matrix
    {G P : NilpotentLieGroup.{u,v}} {t d e m : ℕ}
    (M : FilteredNilmanifold G t) (W : FilteredNilmanifold P t)
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis W e)
    (p : Fin 4 → (P.Algebra →ₗ⁅ℝ⁆ G.Algebra))
    (hp : ∀ i b, ∀ Y ∈ lieLayerSpace W i, p b Y ∈ lieLayerSpace M i)
    (β : Fin 4 → Fin d ↪ Fin e)
    (hβ : ∀ b z j, B.basis.equivFun (p b z) j = E.basis.equivFun z (β b j))
    (i : ℕ) (c : CoefficientSpace M i ≃ₗ[ℝ] (Fin m → ℝ))
    (T : Matrix (Fin m) (Fin d) ℚ)
    (hc : ∀ x : lieLayerSpace M i,
      c (coefficientProjection M i x) = RatNSpec.realMap T (B.basis.equivFun (x : G.Algebra)))
    {A : ℝ} {C : ℕ} (hA : 2 ≤ A)
    (hT : ∀ j k, (InvSizeSpec.rationalHeight (T j k) : ℝ) ≤ Q A C) :
    ∃ K : Matrix (Fin (4*m)) (Fin e) ℚ,
      (∀ j k, (InvSizeSpec.rationalHeight (K j k) : ℝ) ≤ Q A C) ∧
      ∀ x : lieLayerSpace W i,
        RatNSpec.realMap K (E.basis.equivFun (x : P.Algebra)) =
          quadrupleCoordinates c (quotientProjection M W p hp i x) := by
  classical
  let s (b : Fin 4) := Finset.univ.map (β b)
  have hs (b : Fin 4) (j : Fin e) : j ∈ s b ↔ ∃ k, β b k = j := by simp [s]
  let K (j : Fin (4*m)) (k : Fin e) : ℚ :=
    if h : ∃ a, β (finProdFinEquiv.symm j).1 a = k then T (finProdFinEquiv.symm j).2 h.choose else 0
  refine ⟨K, ?_, ?_⟩
  · intro j k
    by_cases h : ∃ a, β (finProdFinEquiv.symm j).1 a = k
    · dsimp only [K]
      rw [dite_eq_left h]
      exact hT _ _
    · dsimp only [K]
      rw [dite_eq_right h]
      simpa [InvSizeSpec.rationalHeight] using q_one_le hA C
  · intro x
    ext j
    let b := (finProdFinEquiv.symm j).1
    let a := (finProdFinEquiv.symm j).2
    let X : lieLayerSpace M i := ⟨p b x, hp i b _ x.property⟩
    change (RatNSpec.realMap K (E.basis.equivFun x)) j = c (coefficientProjection M i X) a
    rw [hc]
    change ∑ k : Fin e, (K j k : ℝ) * E.basis.equivFun x k =
      ∑ k : Fin d, (T a k : ℝ) * B.basis.equivFun (p b x) k
    rw [← Finset.sum_subset (Finset.subset_univ (s b))]
    · rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro k _
      have hk : ∃ l, β b l = β b k := ⟨k, rfl⟩
      have hkk : hk.choose = k := (β b).injective hk.choose_spec
      change (K j (β b k) : ℝ) * E.basis.equivFun x (β b k) = _
      simp [K, b, a, hk, hkk, hβ]
    · intro k _ hk
      have h : ¬ ∃ a, β b a = k := mt (hs b k).mpr hk
      have hK : K j k = 0 := by
        dsimp only [K]
        rw [dite_eq_right h]
      simp [hK]

open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem conjugate_controlled {G : NilpotentLieGroup.{u,v}} {t d C : ℕ}
    {M : FilteredNilmanifold G t} {B : AdaptedIntegralBasis M d} {A : ℝ}
    {F : M.Quotient → ℂ} (h : InvPairSpec.ControlledObservable B A C F) :
    InvPairSpec.ControlledObservable B A C (conjugate ∘ F) := by
  refine ⟨fun x => by simpa [conjugate] using h.1 x, fun x y => ?_⟩
  change ‖(starRingEnd ℂ) (F x) - (starRingEnd ℂ) (F y)‖ ≤ _
  rw [← map_sub, Complex.norm_conj]
  exact h.2 x y

private theorem phase_neg (a : ℝ) : additivePhase (-a) = conjugate (additivePhase a) := by
  rw [additivePhase, additivePhase, conjugate]
  change _ = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [map_ofNat]
  ring

private theorem conjugate_vertical {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    {M : FilteredNilmanifold G t} {T : Submodule ℝ G.Algebra}
    {η : T →ₗ[ℝ] ℝ} {F : M.Quotient → ℂ}
    (h : InvPolySpec.HasVerticalFrequency M η F) :
    InvPolySpec.HasVerticalFrequency M (-η) (conjugate ∘ F) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro z hz
    obtain ⟨m, hm⟩ := h.2.1 z hz
    exact ⟨-m, by simp [hm]⟩
  · intro z x
    change (starRingEnd ℂ) (F (G.exp z • x)) = additivePhase (-η z) * (starRingEnd ℂ) (F x)
    rw [h.2.2, phase_neg, map_mul]
    rfl

private theorem bottom_vertical {G : NilpotentLieGroup.{u,v}} {t : ℕ}
    {M : FilteredNilmanifold G t} (F : M.Quotient → ℂ) :
    InvPolySpec.HasVerticalFrequency M (0 : (⊥ : Submodule ℝ G.Algebra) →ₗ[ℝ] ℝ) F := by
  refine ⟨?_, fun z hz => ⟨0, by simp⟩, ?_⟩
  · intro z x
    simp [show (z : G.Algebra) = 0 from z.property]
  · intro z x
    simp [show (z : G.Algebra) = 0 from z.property, (ExpDerivative.exponential G).1.1,
      additivePhase]

private theorem frequencyHeight_neg_entry {x K : ℝ} (h : RationalEntryHeightAtMost x K) :
    RationalEntryHeightAtMost (-x) K := by
  obtain ⟨q, hq, hh⟩ := h
  exact ⟨-q, by simp [hq], by simpa [rationalHeight, Rat.neg_num, Rat.neg_den] using hh⟩

private theorem product_test {G P R : NilpotentLieGroup.{u,v}} {t d e j k C : ℕ}
    {M : FilteredNilmanifold G t} {N : FilteredNilmanifold P t} {W : FilteredNilmanifold R t}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis N e)
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (f : R.G ≃* (G.G × P.G)) (hf : ∀ Z, f (R.exp Z) = (G.exp (L Z).1, P.exp (L Z).2))
    (hΓ : W.lattice = (M.lattice.prod N.lattice).comap f.toMonoidHom)
    (hLayer : ∀ i, W.layer i = ((M.layer i).prod (N.layer i)).comap f.toMonoidHom)
    (b : Fin (d+e) ≃ Fin d ⊕ Fin e) (H : AdaptedIntegralBasis W (d+e))
    (hH : H.basis = productBasis B.basis E.basis L b)
    (hchart₁ : ∀ x, ‖B.orderedChart (f x).1‖ ≤ ‖H.orderedChart x‖)
    (hchart₂ : ∀ x, ‖E.orderedChart (f x).2‖ ≤ ‖H.orderedChart x‖)
    {S : Submodule ℝ G.Algebra} {U : Submodule ℝ P.Algebra}
    (a : Module.Basis (Fin j) ℝ S) (c : Module.Basis (Fin k) ℝ U)
    (η : S →ₗ[ℝ] ℝ) (ξ : U →ₗ[ℝ] ℝ)
    (p : M.AdaptedPolynomial) (q : N.AdaptedPolynomial)
    (F : M.Quotient → ℂ) (F' : N.Quotient → ℂ) {A : ℝ} (hA : 2 ≤ A)
    (hd : ControlledCount A C (d+e)) (hstr : H.structureConstantsHeightAtMost (Q A C))
    (hB : CentralBasisBounds B a A C) (hE : CentralBasisBounds E c A C)
    (hη : FrequencyHeight a (Q A C) η) (hξ : FrequencyHeight c (Q A C) ξ)
    (hF : InvPairSpec.ControlledObservable B A C F)
    (hF' : InvPairSpec.ControlledObservable E A C F')
    (hvert : InvPolySpec.HasVerticalFrequency M η F)
    (hvert' : InvPolySpec.HasVerticalFrequency N ξ F') :
    ∃ (ac : Module.Basis (Fin (j+k)) ℝ ((S.prod U).comap L.toLinearEquiv.toLinearMap))
      (O : W.Quotient → ℂ) (g : W.AdaptedPolynomial),
      CentralBasisBounds H ac A C ∧ FrequencyHeight ac (Q A C) (product_frequency L η ξ) ∧
      InvPolySpec.HasVerticalFrequency W (product_frequency L η ξ) O ∧
      InvPairSpec.ControlledObservable H A (C+3) O ∧
      (∀ x, f (g.eval W x) = (p.eval M x, q.eval N x)) ∧
      ∀ x : R.G, O (QuotientGroup.mk x) =
        F (QuotientGroup.mk (f x).1) * F' (QuotientGroup.mk (f x).2) := by
  let f₁ := (MonoidHom.fst G.G P.G).comp f.toMonoidHom
  let f₂ := (MonoidHom.snd G.G P.G).comp f.toMonoidHom
  have h₁ : W.lattice ≤ M.lattice.comap f₁ := fun z hz => (hΓ ▸ hz).1
  have h₂ : W.lattice ≤ N.lattice.comap f₂ := fun z hz => (hΓ ▸ hz).2
  let O : W.Quotient → ℂ := fun x => F (quotient_projection f₁ h₁ x) * F' (quotient_projection f₂ h₂ x)
  obtain ⟨ac, hac, hc⟩ := product_central_bounds B E L b H hH a c η ξ hA hd hstr hB hE hη hξ
  obtain ⟨g, _, hg⟩ := product_polynomial M N W f L hf hLayer p q
  refine ⟨ac, O, g, hac, hc, ?_, ?_, hg, fun _ => rfl⟩
  · exact product_has_vertical_frequency M N W η ξ L f₁ f₂ h₁ h₂
      (fun z => congrArg Prod.fst (hf z)) (fun z => congrArg Prod.snd (hf z)) hvert hvert'
  · apply observable_product B E H hA (quotient_projection f₁ h₁) (quotient_projection f₂ h₂) _ _ hF hF'
    · intro x y
      have h := quotient_projection_lipschitz H B f₁ h₁ 1 zero_le_one
        (fun z => by rw [one_mul]; exact hchart₁ z) x y
      exact h.trans (mul_le_mul_of_nonneg_right (q_one_le hA C) (quotientDistance_nonneg H x y))
    · intro x y
      have h := quotient_projection_lipschitz H E f₂ h₂ 1 zero_le_one
        (fun z => by rw [one_mul]; exact hchart₂ z) x y
      exact h.trans (mul_le_mul_of_nonneg_right (q_one_le hA C) (quotientDistance_nonneg H x y))

private theorem product_layer {G P R : NilpotentLieGroup.{u,v}} {t : ℕ}
    {M : FilteredNilmanifold G t} {N : FilteredNilmanifold P t} {W : FilteredNilmanifold R t}
    (L : R.Algebra ≃ₗ⁅ℝ⁆ (G.Algebra × P.Algebra))
    (f : R.G ≃* (G.G × P.G)) (hf : ∀ Z, f (R.exp Z) = (G.exp (L Z).1, P.exp (L Z).2))
    (hW : ∀ i, W.layer i = ((M.layer i).prod (N.layer i)).comap f.toMonoidHom)
    (i : ℕ) (z : R.Algebra) :
    z ∈ lieLayerSpace W i ↔ (L z).1 ∈ lieLayerSpace M i ∧ (L z).2 ∈ lieLayerSpace N i := by
  simp only [← SetLike.mem_coe, lieLayerSpace]
  rw [InvRankAlgebra.layer R t W.toFilteredLieGroup, InvRankAlgebra.layer G t M.toFilteredLieGroup,
    InvRankAlgebra.layer P t N.toFilteredLieGroup]
  change R.exp z ∈ W.layer i ↔ G.exp (L z).1 ∈ M.layer i ∧ P.exp (L z).2 ∈ N.layer i
  rw [hW]
  change (f (R.exp z)).1 ∈ M.layer i ∧ (f (R.exp z)).2 ∈ N.layer i ↔ _
  rw [hf]

private theorem projected_middle_map
    {G P : NilpotentLieGroup.{u,v}} {t d m : ℕ}
    (M : FilteredNilmanifold G t) (W : FilteredNilmanifold P t)
    (B : AdaptedIntegralBasis W d)
    (p : Fin 4 → (P.Algebra →ₗ⁅ℝ⁆ G.Algebra))
    (hp : ∀ i b, ∀ Y ∈ lieLayerSpace W i, p b Y ∈ lieLayerSpace M i)
    (i : ℕ) (c : CoefficientSpace M i ≃ₗ[ℝ] (Fin m → ℝ)) (T : Matrix (Fin (4*m)) (Fin d) ℚ)
    (hT : ∀ x : lieLayerSpace W i,
      RatNSpec.realMap T (B.basis.equivFun (x : P.Algebra)) =
        quadrupleCoordinates c (quotientProjection M W p hp i x))
    (V : Submodule ℝ P.Algebra) :
    ((V.comap (lieLayerSpace W i).subtype).map (quotientProjection M W p hp i)).map
      (quadrupleCoordinates c) =
    ((V ⊓ lieLayerSpace W i).map B.basis.equivFun.toLinearMap).map (RatNSpec.realMap T) := by
  ext z
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x.val, ⟨hx, x.property⟩, rfl⟩, hT x⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨x, hx.2⟩, hx.1, rfl⟩, (hT ⟨x, hx.2⟩).symm⟩

private theorem projected_factorization_at_scale (C t : ℕ) :
    ∃ D : ℕ, ∀ {G P : NilpotentLieGroup.{u,v}} {d l n m : ℕ} (hl : 0 < l)
      (M : FilteredNilmanifold G t) (W : FilteredNilmanifold P t)
      (B : AdaptedIntegralBasis W d) (A : ℝ) (hr : RankAtMost M l)
      (p : Fin 4 → (P.Algebra →ₗ⁅ℝ⁆ G.Algebra)) (f : Fin 4 → (P.G →* G.G))
      (hf : ∀ b Y, f b (P.exp Y) = G.exp (p b Y))
      (hp : ∀ i b, ∀ Y ∈ lieLayerSpace W i, p b Y ∈ lieLayerSpace M i)
      (g : W.AdaptedPolynomial) (g₀ : Fin 4 → M.AdaptedPolynomial) (a : Fin 4 → ℝ)
      (hg : ∀ b x, f b (g.eval W x) = (g₀ b).eval M (x + a b))
      (η : lastBracketSpace M l →ₗ[ℝ] ℝ) (T : Submodule ℝ P.Algebra) (ξ : T →ₗ[ℝ] ℝ)
      (hT : ∀ Y ∈ lieLayerSpace W t, ∀ Z : Fin 4 → lastBracketSpace M l,
        (∀ b, (Z b : G.Algebra) = p b Y) → ∃ hY : Y ∈ T, ξ ⟨Y, hY⟩ = signedFrequency η Z)
      (k : Fin (t+1) → ℕ) (c : ∀ i : Fin (t+1), CoefficientSpace M i ≃ₗ[ℝ] (Fin (k i) → ℝ))
      (K : ∀ i : Fin (t+1), Matrix (Fin (4*k i)) (Fin d) ℚ),
      (∀ i x, RatNSpec.realMap (K i) (B.basis.equivFun (x : lieLayerSpace W i).val) =
        quadrupleCoordinates (c i) (quotientProjection M W p hp i x)) →
      2 ≤ A → 0 < n → (n : ℝ) / Q A C ≤ (m : ℝ) →
      ControlledCount A C d → (∀ i : Fin (t+1), ControlledCount A C (4*k i)) →
      (∀ i j a, (InvSizeSpec.rationalHeight (K i j a) : ℝ) ≤ Q A C) →
      InvPolySpec.CentralFactorization B A C m (fun x : Fin 1 → ℝ => g.eval W (x 0)) ξ →
      ∃ J : ∀ i : Fin (t+1), Submodule ℝ (Fin 4 → CoefficientSpace M i),
        (∀ i, ControlledSubspace A D ((J i).map (quadrupleCoordinates (c i))) ∧
          (0 < i.val → RjInQuotient A D n i ((J i).map (quadrupleCoordinates (c i)))
            (quadrupleCoordinates (c i) (fun b => projectedCoefficient (g₀ b) i)))) ∧
        ∀ (w : Fin l → Fin (t+1)), (∀ j, 0 < (w j).val) → (∑ j, (w j).val) = t →
          ∀ (X : ∀ j, Fin 4 → lieLayerSpace M (w j)) (Z : Fin 4 → lastBracketSpace M l),
            (∀ j, (fun b => coefficientProjection M (w j) (X j b)) ∈ J (w j)) →
            (∀ b, (Z b : G.Algebra) =
              (InvPolySpec.leftNestedBracket G l (fun j => (X j b : G.Algebra)) : G.Algebra)) →
            signedFrequency η Z = 0 := by
  obtain ⟨I, hInter⟩ := controlled_middle_intersection.{u,v} C
  let C₀ := max C I
  let C₁ := (C₀+3)*4
  obtain ⟨D, hCorr⟩ := project_correction C₁ t
  refine ⟨max C₁ D, ?_⟩
  intro G P d l n m hl M W B A hr p f hf hp g g₀ a hg η T ξ hT k c K hK hA hn hm hd hk hKH hfac
  obtain ⟨H, V, ε, u₀, γ, hH, hV, hε, hγ, heq, hu, hann⟩ :=
    coeff_projection_of_factorization hl M W B A hr f p hf hp g g₀ a hg η T ξ hT hfac
  let J (i : Fin (t+1)) := (V.toSubmodule.comap (lieLayerSpace W i).subtype).map
    (quotientProjection M W p hp i)
  refine ⟨J, ?_, ?_⟩
  · intro i
    have up {x y : ℕ} (h : x ≤ y) := InvSize.boundsMonotone A x y hA h
    have h₀ : C ≤ C₀ := le_max_left .. 
    have h₁ : C₀ ≤ C₁ := by dsimp [C₁]; omega
    have h₀₁ := up (h₀.trans h₁)
    have hW := hInter W B A hA hd H V.toSubmodule hH hV i
    have hW' : ControlledSubspace A C₀ ((V.toSubmodule ⊓ lieLayerSpace W i).map
        B.basis.equivFun.toLinearMap) := by
      obtain ⟨r, U, hU₁, hU₂, hU₃, hU₄, hU₅⟩ := hW
      have h := up (show I ≤ C₀ from le_max_right ..)
      exact ⟨r, U, hU₁.trans h.1, hU₂.trans h.1, fun j a => (hU₃ j a).trans h.2, hU₄, hU₅⟩
    have hJ : ControlledSubspace A C₁ ((J i).map (quadrupleCoordinates (c i))) := by
      dsimp only [J]
      rw [projected_middle_map M W B p hp i (c i) (K i) (hK i)]
      exact controlled_image hA ((hk i).trans (up h₀).1) (K i)
        (fun j a => (hKH i j a).trans (up h₀).2) _ hW'
    have hJcopy := hJ
    obtain ⟨r, U, hU₁, hU₂, hU₃, hU₄, hU₅⟩ := hJcopy
    have hUp := up (le_max_left C₁ D)
    refine ⟨⟨r, U, hU₁.trans hUp.1, hU₂.trans hUp.1,
      fun j a => (hU₃ j a).trans hUp.2, hU₄, hU₅⟩, fun hi => ?_⟩
    let layerCoeff (q : InvPolySpec.AdaptedPolynomial W.toFilteredLieGroup 1) : lieLayerSpace W i :=
      ⟨(fromOneVariablePolynomial q).coefficient i, Submodule.subset_span ((fromOneVariablePolynomial q).mem_layer i)⟩
    let y := quadrupleCoordinates (c i) (quotientProjection M W p hp i (layerCoeff u₀))
    have hy : y ∈ (J i).map (quadrupleCoordinates (c i)) :=
      ⟨_, ⟨layerCoeff u₀, hu i, rfl⟩, rfl⟩
    let z := quadrupleCoordinates (c i) (fun b => projectedCoefficient (g₀ b) i)
    have hz : z = y + RatNSpec.realMap (K i)
        (B.basis.equivFun (layerCoeff ε : P.Algebra) + B.basis.equivFun (layerCoeff γ : P.Algebra)) := by
      rw [map_add, hK, hK]
      change quadrupleCoordinates (c i) _ = _
      rw [heq i, map_add, map_add]
      let zε := quadrupleCoordinates (c i) (quotientProjection M W p hp i (layerCoeff ε))
      let zγ := quadrupleCoordinates (c i) (quotientProjection M W p hp i (layerCoeff γ))
      change zε + y + zγ = y + (zε + zγ)
      abel
    have hs j : |B.basis.equivFun (layerCoeff ε : P.Algebra) j| ≤ Q A C₁ / (m : ℝ)^i.val := by
      have he := hε.2 (oneVariableIndex t i) j
      have ht : InvPolySpec.totalDegree (oneVariableIndex t i).val = i.val := (Fin.sum_univ_one _).trans rfl
      rw [ht] at he
      exact he.trans (div_le_div_of_nonneg_right h₀₁.2 (by positivity))
    obtain ⟨q, hq, hqC, hqEq⟩ := hγ
    have hq' : ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A C₁ ∧
        ∀ j, ∃ z : ℤ, (q : ℝ) * B.basis.equivFun (layerCoeff γ : P.Algebra) j = z :=
      ⟨q, hq, hqC.trans h₀₁.2, hqEq (oneVariableIndex t i)⟩
    have hsiz := (div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ))
      (Real.exp_pos _) h₀₁.2).trans hm
    have hr := hCorr A n m i d (4*k i) hA hn hε.1 hi (Nat.le_of_lt_succ i.isLt)
      hsiz (hd.trans h₀₁.1) ((hk i).trans h₀₁.1) (K i)
      (fun j a => (hKH i j a).trans h₀₁.2) _ hJ z y _ _ hy hz hs hq'
    obtain ⟨s, R, hR, hRj⟩ := hr
    obtain ⟨hd₁, hd₂, hR₁, hR₂, hR₃⟩ := hR
    have hD := up (le_max_right C₁ D)
    refine ⟨s, R, ⟨hd₁.trans hD.1, hd₂.trans hD.1, fun i j => (hR₁ i j).trans hD.2,
      hR₂, hR₃⟩, ?_⟩
    obtain ⟨hn', hi', q', z', e', hq', hqD, he'⟩ := hRj
    exact ⟨hn', hi', q', z', e', hq', hqD.trans hD.2, fun j =>
      ⟨(he' j).1, (he' j).2.trans (div_le_div_of_nonneg_right hD.2 (by positivity))⟩⟩
  · exact fun w => hann (fun j => (w j).val)

open InvPolySpec
open private centralBounds_mono controlledObservable_mono height_mono_cf from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CentralFactorization

private theorem five_factor_test {G P : NilpotentLieGroup.{u,v}} {t d e j C : ℕ}
    {M : FilteredNilmanifold G t} {N : FilteredNilmanifold P t}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis N e)
    {S : Submodule ℝ G.Algebra} (a : Module.Basis (Fin j) ℝ S) (η : S →ₗ[ℝ] ℝ)
    (p₀ : Fin 4 → M.AdaptedPolynomial) (F₀ : Fin 4 → M.Quotient → ℂ)
    (q : N.AdaptedPolynomial) (F' : N.Quotient → ℂ) {A : ℝ} (hA : 2 ≤ A)
    (hB : CentralBasisBounds B a A C)
    (hη : FrequencyHeight a (Q A C) η)
    (he : ControlledCount A C e) (hE : E.structureConstantsHeightAtMost (Q A C))
    (hF : ∀ b, InvPairSpec.ControlledObservable B A C (F₀ b))
    (hF' : InvPairSpec.ControlledObservable E A C F')
    (hvert : ∀ b, HasVerticalFrequency M η (F₀ b))
    (hAux : lieLayerSpace N t = ⊥) :
    ∃ (R : NilpotentLieGroup.{u,v}) (W : FilteredNilmanifold R t)
      (H : AdaptedIntegralBasis W (((d+d)+(d+d))+e))
      (T : Submodule ℝ R.Algebra) (aT : Module.Basis (Fin (((j+j)+(j+j))+0)) ℝ T)
      (ξ : T →ₗ[ℝ] ℝ) (F : W.Quotient → ℂ) (g : W.AdaptedPolynomial)
      (f : Fin 4 → (R.G →* G.G)) (p : Fin 4 → (R.Algebra →ₗ⁅ℝ⁆ G.Algebra))
      (β : Fin 4 → Fin d ↪ Fin (((d+d)+(d+d))+e)),
      CentralBasisBounds H aT A (C+12) ∧ FrequencyHeight aT (Q A (C+12)) ξ ∧
      IsRationalCentralSpace W T ∧ HasVerticalFrequency W ξ F ∧
      InvPairSpec.ControlledObservable H A (C+12) F ∧
      (∀ b Y, f b (R.exp Y) = G.exp (p b Y)) ∧
      (∀ i b, ∀ Y ∈ lieLayerSpace W i, p b Y ∈ lieLayerSpace M i) ∧
      (∀ b z k, B.basis.equivFun (p b z) k = H.basis.equivFun z (β b k)) ∧
      (∀ b x, f b (g.eval W x) = (p₀ b).eval M x) ∧
      (∀ x : ℝ, F (QuotientGroup.mk (g.eval W x)) =
        (F₀ 0 (QuotientGroup.mk ((p₀ 0).eval M x)) * F₀ 1 (QuotientGroup.mk ((p₀ 1).eval M x))) *
          conjugate (F₀ 2 (QuotientGroup.mk ((p₀ 2).eval M x)) * F₀ 3 (QuotientGroup.mk ((p₀ 3).eval M x))) *
          F' (QuotientGroup.mk (q.eval N x))) ∧
      ∀ Y ∈ lieLayerSpace W t, ∀ Z : Fin 4 → S,
        (∀ b, (Z b : G.Algebra) = p b Y) → ∃ hY : Y ∈ T, ξ ⟨Y, hY⟩ = signedFrequency η Z := by
  have up {x y : ℕ} (h : x ≤ y) := InvSize.boundsMonotone A x y hA h
  have qle {x y : ℕ} (h : x ≤ y) : Q A x ≤ Q A y := (up h).2
  have grow {n x y : ℕ} (h : x ≤ y) (hc : ControlledCount A x n) : ControlledCount A y n :=
    hc.trans (up h).1
  have str {QG : NilpotentLieGroup.{u,v}} {m x y : ℕ} {QM : FilteredNilmanifold QG t}
      {D : AdaptedIntegralBasis QM m} (h : x ≤ y) (hD : D.structureConstantsHeightAtMost (Q A x)) :
      D.structureConstantsHeightAtMost (Q A y) := fun i j k => height_mono_cf (qle h) (hD i j k)
  have freq {QG : NilpotentLieGroup.{u,v}} {m x y : ℕ} {S : Submodule ℝ QG.Algebra}
      {a : Module.Basis (Fin m) ℝ S} {freqMap : S →ₗ[ℝ] ℝ} (h : x ≤ y)
      (hξ : FrequencyHeight a (Q A x) freqMap) : FrequencyHeight a (Q A y) freqMap :=
    fun i => height_mono_cf (qle h) (hξ i)
  obtain ⟨G₂, M₂, B₂, f₂, L₂, b₂, hExp₂, hΓ₂, hLayer₂, hBasis₂, hd₂, hstr₂, hchart₂₁, hchart₂₂⟩ :=
    controlled_binary_product B B hA hB.1 hB.1 hB.2.1 hB.2.1
  have hB₁ := centralBounds_mono hA (Nat.le_succ C) hB
  have hη₁ := freq (Nat.le_succ C) hη
  have hstr₂' := str (Nat.le_succ C) hstr₂
  let S₂ := (S.prod S).comap L₂.toLinearEquiv.toLinearMap
  let η₂ := product_frequency L₂ η η
  obtain ⟨a₂, O₁, g₁, ha₂, hη₂, hVert₁, hO₁, hg₁, hEval₁⟩ :=
    product_test B B L₂ f₂ hExp₂ hΓ₂ hLayer₂ b₂ B₂ hBasis₂ hchart₂₁ hchart₂₂ a a η η
      (p₀ 0) (p₀ 1) (F₀ 0) (F₀ 1) hA hd₂ hstr₂' hB₁ hB₁ hη₁ hη₁
      (controlledObservable_mono hA (Nat.le_succ C) (hF 0))
      (controlledObservable_mono hA (Nat.le_succ C) (hF 1)) (hvert 0) (hvert 1)
  obtain ⟨_, O₂, g₂, _, _, hVert₂, hO₂, hg₂, hEval₂⟩ :=
    product_test B B L₂ f₂ hExp₂ hΓ₂ hLayer₂ b₂ B₂ hBasis₂ hchart₂₁ hchart₂₂ a a η η
      (p₀ 2) (p₀ 3) (F₀ 2) (F₀ 3) hA hd₂ hstr₂' hB₁ hB₁ hη₁ hη₁
      (controlledObservable_mono hA (Nat.le_succ C) (hF 2))
      (controlledObservable_mono hA (Nat.le_succ C) (hF 3)) (hvert 2) (hvert 3)
  obtain ⟨G₄, M₄, B₄, f₄, L₄, b₄, hExp₄, hΓ₄, hLayer₄, hBasis₄, hd₄, hstr₄, hchart₄₁, hchart₄₂⟩ :=
    controlled_binary_product B₂ B₂ hA (grow (show C+1 ≤ C+4 by omega) hd₂)
      (grow (show C+1 ≤ C+4 by omega) hd₂) (str (Nat.le_add_right C 4) hstr₂)
      (str (Nat.le_add_right C 4) hstr₂)
  have ha₂' := centralBounds_mono hA (show C+1 ≤ C+5 by omega) ha₂
  have hη₂' := freq (show C+1 ≤ C+5 by omega) hη₂
  have hneg : FrequencyHeight a₂ (Q A (C+5)) (-η₂) :=
    fun i => frequencyHeight_neg_entry (hη₂' i)
  obtain ⟨a₄, O₄, g₄, ha₄, hη₄, hVert₄, hO₄, hg₄, hEval₄⟩ :=
    product_test B₂ B₂ L₄ f₄ hExp₄ hΓ₄ hLayer₄ b₄ B₄ hBasis₄ hchart₄₁ hchart₄₂ a₂ a₂ η₂ (-η₂)
      g₁ g₂ O₁ (conjugate ∘ O₂) hA hd₄ (str (show C+4 ≤ C+5 by omega) hstr₄)
      ha₂' ha₂' hη₂' hneg
      (controlledObservable_mono hA (show C+1+3 ≤ C+5 by omega) hO₁)
      (controlledObservable_mono hA (show C+1+3 ≤ C+5 by omega) (conjugate_controlled hO₂))
      hVert₁ (conjugate_vertical hVert₂)
  obtain ⟨R, W, H, f₅, L₅, b₅, hExp₅, hΓ₅, hLayer₅, hBasis₅, hd₅, hstr₅, hchart₅₁, hchart₅₂⟩ :=
    controlled_binary_product B₄ E hA (grow (show C+4+1 ≤ C+8 by omega) hd₄)
      (grow (Nat.le_add_right C 8) he) (str (show C+4 ≤ C+8 by omega) hstr₄)
      (str (Nat.le_add_right C 8) hE)
  let U : Submodule ℝ P.Algebra := ⊥
  let a' : Module.Basis (Fin 0) ℝ U := Module.Basis.empty U
  have ha' : CentralBasisBounds E a' A (C+9) :=
    ⟨grow (Nat.le_add_right C 9) he, str (Nat.le_add_right C 9) hE, fun i => Fin.elim0 i⟩
  let η₄ := product_frequency L₄ η₂ (-η₂)
  obtain ⟨aT, F, g, hAT, hξ, hVert, hObs, hg, hEval⟩ :=
    product_test B₄ E L₅ f₅ hExp₅ hΓ₅ hLayer₅ b₅ H hBasis₅ hchart₅₁ hchart₅₂ a₄ a' η₄ 0
      g₄ q O₄ F' hA hd₅ (str (show C+8 ≤ C+9 by omega) hstr₅)
      (centralBounds_mono hA (show C+5 ≤ C+9 by omega) ha₄) ha'
      (freq (show C+5 ≤ C+9 by omega) hη₄) (fun i => Fin.elim0 i)
      (controlledObservable_mono hA (show C+5+3 ≤ C+9 by omega) hO₄)
      (controlledObservable_mono hA (Nat.le_add_right C 9) hF')
      hVert₄ (bottom_vertical F')
  let p5 := (LieHom.fst ℝ G₄.Algebra P.Algebra).comp L₅.toLieHom
  let f5 := (MonoidHom.fst G₄.G P.G).comp f₅.toMonoidHom
  let p41 := (LieHom.fst ℝ G₂.Algebra G₂.Algebra).comp L₄.toLieHom
  let p42 := (LieHom.snd ℝ G₂.Algebra G₂.Algebra).comp L₄.toLieHom
  let f41 := (MonoidHom.fst G₂.G G₂.G).comp f₄.toMonoidHom
  let f42 := (MonoidHom.snd G₂.G G₂.G).comp f₄.toMonoidHom
  let p21 := (LieHom.fst ℝ G.Algebra G.Algebra).comp L₂.toLieHom
  let p22 := (LieHom.snd ℝ G.Algebra G.Algebra).comp L₂.toLieHom
  let f21 := (MonoidHom.fst G.G G.G).comp f₂.toMonoidHom
  let f22 := (MonoidHom.snd G.G G.G).comp f₂.toMonoidHom
  let p : Fin 4 → (R.Algebra →ₗ⁅ℝ⁆ G.Algebra) :=
    ![p21.comp (p41.comp p5), p22.comp (p41.comp p5), p21.comp (p42.comp p5), p22.comp (p42.comp p5)]
  let f : Fin 4 → (R.G →* G.G) :=
    ![f21.comp (f41.comp f5), f22.comp (f41.comp f5), f21.comp (f42.comp f5), f22.comp (f42.comp f5)]
  let e₁ {n m : ℕ} (b : Fin (n+m) ≃ Fin n ⊕ Fin m) : Fin n ↪ Fin (n+m) :=
    ⟨fun i => b.symm (.inl i), fun _ _ h => Sum.inl.inj (b.symm.injective h)⟩
  let e₂ {n m : ℕ} (b : Fin (n+m) ≃ Fin n ⊕ Fin m) : Fin m ↪ Fin (n+m) :=
    ⟨fun i => b.symm (.inr i), fun _ _ h => Sum.inr.inj (b.symm.injective h)⟩
  let β : Fin 4 → Fin d ↪ Fin (((d+d)+(d+d))+e) :=
    ![(e₁ b₂).trans ((e₁ b₄).trans (e₁ b₅)), (e₂ b₂).trans ((e₁ b₄).trans (e₁ b₅)),
      (e₁ b₂).trans ((e₂ b₄).trans (e₁ b₅)), (e₂ b₂).trans ((e₂ b₄).trans (e₁ b₅))]
  let ξ := product_frequency L₅ η₄ (0 : U →ₗ[ℝ] ℝ)
  have hAT' := centralBounds_mono hA (show C+8+1 ≤ C+12 by omega) hAT
  refine ⟨R, W, H, _, aT, ξ, F, g, f, p, β, hAT',
    freq (show C+8+1 ≤ C+12 by omega) hξ,
    CentralFactorization.rationalCentralSpace_of_basis H aT hA hAT' hVert.1, hVert,
    hObs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i Y
    fin_cases i <;> simp [f, p, f5, f41, f42, f21, f22, p5, p41, p42, p21, p22,
      hExp₅, hExp₄, hExp₂]
  · intro i b Y hY
    have h₅ := (product_layer L₅ f₅ hExp₅ hLayer₅ i Y).mp hY
    have h₄ := (product_layer L₄ f₄ hExp₄ hLayer₄ i _).mp h₅.1
    have h₂₁ := (product_layer L₂ f₂ hExp₂ hLayer₂ i _).mp h₄.1
    have h₂₂ := (product_layer L₂ f₂ hExp₂ hLayer₂ i _).mp h₄.2
    fin_cases b
    · exact h₂₁.1
    · exact h₂₁.2
    · exact h₂₂.1
    · exact h₂₂.2
  · intro i z k
    have hc₅ (x) := productBasis_repr B₄.basis E.basis L₅ b₅ z (b₅.symm (.inl x))
    have hc₄ (x) := productBasis_repr B₂.basis B₂.basis L₄ b₄ (L₅ z).1 (b₄.symm x)
    have hc₂ (y x) := productBasis_repr B.basis B.basis L₂ b₂ y (b₂.symm x)
    simp only [← hBasis₅, b₅.apply_symm_apply, Sum.elim_inl] at hc₅
    simp only [← hBasis₄, b₄.apply_symm_apply] at hc₄
    simp only [← hBasis₂, b₂.apply_symm_apply] at hc₂
    fin_cases i
    · change B.basis.repr (L₂ (L₄ (L₅ z).1).1).1 k =
        H.basis.repr z (b₅.symm (.inl (b₄.symm (.inl (b₂.symm (.inl k))))))
      rw [hc₅, hc₄, Sum.elim_inl, hc₂, Sum.elim_inl]
    · change B.basis.repr (L₂ (L₄ (L₅ z).1).1).2 k =
        H.basis.repr z (b₅.symm (.inl (b₄.symm (.inl (b₂.symm (.inr k))))))
      rw [hc₅, hc₄, Sum.elim_inl, hc₂, Sum.elim_inr]
    · change B.basis.repr (L₂ (L₄ (L₅ z).1).2).1 k =
        H.basis.repr z (b₅.symm (.inl (b₄.symm (.inr (b₂.symm (.inl k))))))
      rw [hc₅, hc₄, Sum.elim_inr, hc₂, Sum.elim_inl]
    · change B.basis.repr (L₂ (L₄ (L₅ z).1).2).2 k =
        H.basis.repr z (b₅.symm (.inl (b₄.symm (.inr (b₂.symm (.inr k))))))
      rw [hc₅, hc₄, Sum.elim_inr, hc₂, Sum.elim_inr]
  · intro i x
    fin_cases i <;> simp [f, f5, f41, f42, f21, f22, hg, hg₄, hg₁, hg₂]
  · intro x
    rw [hEval, hg, hEval₄, hg₄]
    simp only [Function.comp_apply, hEval₁, hEval₂, hg₁, hg₂]
  · intro Y hY Z hZ
    have h₅ := (product_layer L₅ f₅ hExp₅ hLayer₅ t Y).mp hY
    have hlast : (L₅ Y).2 ∈ U := by
      change (L₅ Y).2 ∈ (⊥ : Submodule ℝ P.Algebra)
      rw [← hAux]
      exact h₅.2
    have h₀ : (L₂ (L₄ (L₅ Y).1).1).1 ∈ S := by
      change p 0 Y ∈ S
      rw [← hZ 0]
      exact (Z 0).property
    have h₁ : (L₂ (L₄ (L₅ Y).1).1).2 ∈ S := by
      change p 1 Y ∈ S
      rw [← hZ 1]
      exact (Z 1).property
    have h₂ : (L₂ (L₄ (L₅ Y).1).2).1 ∈ S := by
      change p 2 Y ∈ S
      rw [← hZ 2]
      exact (Z 2).property
    have h₃ : (L₂ (L₄ (L₅ Y).1).2).2 ∈ S := by
      change p 3 Y ∈ S
      rw [← hZ 3]
      exact (Z 3).property
    refine ⟨⟨⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩, hlast⟩, ?_⟩
    have e0 : (⟨_, h₀⟩ : S) = Z 0 := Subtype.ext (hZ 0).symm
    have e1 : (⟨_, h₁⟩ : S) = Z 1 := Subtype.ext (hZ 1).symm
    have e2 : (⟨_, h₂⟩ : S) = Z 2 := Subtype.ext (hZ 2).symm
    have e3 : (⟨_, h₃⟩ : S) = Z 3 := Subtype.ext (hZ 3).symm
    simp only [ξ, η₄, η₂, product_frequency, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
      LinearMap.zero_apply, add_zero, e0, e1, e2, e3, signedFrequency]
    ring

open private largeMean_mono conclusion_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CentralFactorization
open private layer_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
open private controlledSubspace_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvOutside

private theorem quotient_error_mono {d C D N i : ℕ} {A : ℝ}
    {W : Submodule ℝ (Fin d → ℝ)} {z : Fin d → ℝ}
    (hA : 2 ≤ A) (hCD : C ≤ D) (h : RjInQuotient A C N i W z) :
    RjInQuotient A D N i W z := by
  obtain ⟨m, T, ⟨hd, hm, hT, hsurj, hker⟩, ⟨hN, hi, q, a, e, hq, hqC, he⟩⟩ := h
  have h' := InvSize.boundsMonotone A C D hA hCD
  exact ⟨m, T, ⟨hd.trans h'.1, hm.trans h'.1, fun j k => (hT j k).trans h'.2, hsurj, hker⟩,
    hN, hi, q, a, e, hq, hqC.trans h'.2,
    fun j => ⟨(he j).1, (he j).2.trans (div_le_div_of_nonneg_right h'.2 (by positivity))⟩⟩

/-- A common family of rational coefficient spaces on a controlled proportion
of the additive quadruples, with signed rank bracket annihilation. -/
theorem quadruple : QuadSpec.quadrupleStatement.{u,v} := by
  classical
  intro t l C
  obtain ⟨Drect, hrect⟩ := selected_overlap_means (C+1)
  let Cfac := max Drect (C+12)
  obtain ⟨Dfac, Lfac, hfac⟩ :=
    factor_on_interval (t := t) (C := Cfac) CentralFactorization.factorization.{u,v}
  obtain ⟨L, hFour⟩ := hrect Lfac
  obtain ⟨Dco, hcoordinates⟩ := coefficient_coordinates.{u,v} t C
  let Cproj := max Cfac (max Dfac (Dco+2))
  obtain ⟨Dproj, hproject⟩ := projected_factorization_at_scale.{u,v} Cproj t
  let Csel := max Cproj Dproj
  obtain ⟨Dsel, hselect⟩ := select_common_spaces.{u,v} t Csel
  let D := max Csel Dsel
  refine ⟨D, L, ?_⟩
  intro A N hA hN ht hl G M d e B a η f H φ g F hr hB hη hηnz hf hzero hH hDense hφ hφfour hData hCorr
  have up {x y : ℕ} (h : x ≤ y) := InvSize.boundsMonotone A x y hA h
  have hfac' : C+12 ≤ Cfac := le_max_right ..
  have hrect' : Drect ≤ Cfac := le_max_left ..
  have hproj' : Cfac ≤ Cproj := le_max_left ..
  have hco' : Dco+2 ≤ Cproj := (le_max_right Dfac (Dco+2)).trans (le_max_right ..)
  have hfac'' : Dfac ≤ Cproj := (le_max_left Dfac (Dco+2)).trans (le_max_right ..)
  have hsel' : Cproj ≤ Csel := le_max_left ..
  have hsel'' : Dproj ≤ Csel := le_max_right ..
  have hD : Csel ≤ D := le_max_left ..
  choose m c T hm hT hc using hcoordinates M B A hA hB.1 hB.2.1
  let m₀ (i : Fin (t+1)) := m i.val
  let c₀ (i : Fin (t+1)) := c i.val
  have hM₀ (i : Fin (t+1)) : ControlledCount A Cproj (4*m₀ i) := by
    have ha2 : (4 : ℝ) ≤ A ^ 2 := by nlinarith
    have he : (m₀ i : ℝ) ≤ A^Dco := hm i
    have hl : ControlledCount A (Dco+2) (4*m₀ i) := by
      change (↑(4*m₀ i) : ℝ) ≤ A^(Dco+2)
      push_cast
      rw [pow_add, mul_comm (A^Dco)]
      exact mul_le_mul ha2 he (by positivity) (by positivity)
    exact hl.trans (up hco').1
  let Y (h n : ℤ) := F h (QuotientGroup.mk ((g h).eval M (n : ℝ)))
  let K₀ (h n : ℤ) := φ.eval h n * Y h n
  have hK (h : ℤ) (hh : h ∈ H) (n : ℤ) (_ : n ∈ interval N) : ‖K₀ h n‖ ≤ Q A (C+1) := by
    obtain ⟨s, L₀, hs, hL₀, hsum, hsup, _⟩ := hφ.1.2
    have hφsup : ‖φ.eval h n‖ ≤ Q A C :=
      (hsup _).trans (by linarith)
    have hFsup : ‖Y h n‖ ≤ Q A C := (hData h hh).2.2.2.1 _
    have hmul : Q A C * Q A C ≤ Q A (C+1) := by simpa using Q_mul_le hA C C
    dsimp only [K₀]
    rw [norm_mul]
    exact (mul_le_mul hφsup hFsup (norm_nonneg _) (Real.exp_pos _).le).trans hmul
  obtain ⟨S, hS, hSsize, hSq⟩ := hFour A N hA hN f H K₀ hf hzero hH
    ⟨hDense.1, hDense.2.1, (div_le_div_of_nonneg_left (by positivity)
      (Real.exp_pos _) (up (Nat.le_succ C)).2).trans hDense.2.2⟩
    hK (fun h hh => largeMean_mono hA (Nat.le_succ C) (hCorr h hh))
  have hlocal : ∀ q ∈ S, ∃ J : ∀ i : Fin (t+1), Submodule ℝ (Fin 4 → CoefficientSpace M i),
      (∀ i, ControlledSubspace A Dproj ((J i).map (quadrupleCoordinates (c₀ i))) ∧
        (0 < i.val → RjInQuotient A Dproj N i ((J i).map (quadrupleCoordinates (c₀ i)))
          (quadrupleCoordinates (c₀ i) (fun j => projectedCoefficient (g (shift q j)) i)))) ∧
      ∀ (w : Fin l → Fin (t+1)), (∀ j, 0 < (w j).val) → (∑ j, (w j).val) = t →
        ∀ (X : ∀ j, Fin 4 → lieLayerSpace M (w j)) (Z : Fin 4 → lastBracketSpace M l),
          (∀ j, (fun b => coefficientProjection M (w j) (X j b)) ∈ J (w j)) →
          (∀ b, (Z b : G.Algebra) =
            (InvPolySpec.leftNestedBracket G l (fun j => (X j b : G.Algebra)) : G.Algebra)) →
          signedFrequency η Z = 0 := by
    intro q hq
    let x := q.1 - q.2.2.2
    let b := max 0 (-x)
    let len := ((N : ℤ) - |x|).toNat
    obtain ⟨hLen, _, _, _, hLenSize, hMean⟩ := hSq q hq
    let off : Fin 4 → ℝ := ![(b : ℝ), ((b+x : ℤ) : ℝ), (b : ℝ), ((b+x : ℤ) : ℝ)]
    have hshift (j : Fin 4) : ∃ p : M.AdaptedPolynomial,
        ∀ r : ℝ, p.eval M r = (g (shift q j)).eval M (r + off j) := by
      obtain ⟨p, hp, _⟩ := InvRankAlgebra.coefficientShift G t M.toFilteredLieGroup (g (shift q j)) (off j)
      exact ⟨p, hp⟩
    choose p₀ hp₀ using hshift
    obtain ⟨aux, hAux, hAuxEval⟩ := hφfour q (hS hq) x
    let P := aux.group
    let M' := raise_degree aux.manifold (Nat.sub_le t 1)
    let B' := raise_basis aux.basis (Nat.sub_le t 1)
    let v₀ := raise_polynomial aux.trajectory (Nat.sub_le t 1)
    obtain ⟨v, hv, _⟩ := InvRankAlgebra.coefficientShift P t M'.toFilteredLieGroup v₀ (b : ℝ)
    have hTop : lieLayerSpace M' t = ⊥ :=
      layer_trivial aux.manifold.toFilteredLieGroup (by omega : t-1 < t)
    let v' : M'.AdaptedPolynomial := v
    have hAuxObs : InvPairSpec.ControlledObservable B' A C aux.observable := by
      obtain ⟨s, l₀, hs, hl₀, hsl, hS, hL⟩ := hAux.2.2
      refine ⟨fun x => (hS x).trans (by linarith), fun x y => ?_⟩
      have hcost (x y : P.G) (v : List P.G) :
          B'.chainCost x v y = aux.basis.chainCost x v y := by
        induction v generalizing x with
        | nil => rfl
        | cons z rest ih =>
          change B'.stepCost x z + B'.chainCost z rest y =
            aux.basis.stepCost x z + aux.basis.chainCost z rest y
          rw [ih]
          rfl
      have hdist (x y : P.G) : B'.chainDistance x y = aux.basis.chainDistance x y := by
        unfold AdaptedIntegralBasis.chainDistance
        simp only [hcost]
      rw [AdaptedIntegralBasis.quotientDistance]
      simp only [hdist]
      change ‖aux.observable x - aux.observable y‖ ≤ Q A C * aux.basis.quotientDistance x y
      exact (hL x y).trans (mul_le_mul_of_nonneg_right (by linarith)
        (quotientDistance_nonneg aux.basis x y))
    obtain ⟨R, W, BW, S₀, a₀, ξ, O, pol, f₀, p, β, ha₀, hξ, hRat, hVert, hO, hexp,
      hp, hβ, hPol, hEval, hCent⟩ :=
      five_factor_test B B' a η p₀ (fun j => F (shift q j)) v' aux.observable hA hB hη
        hAux.1 hAux.2.1 (fun j => (hData _ (shift_mem (hS hq) j)).2.2.2)
        hAuxObs (fun j => (hData _ (shift_mem (hS hq) j)).2.2.1) hTop
    have hSub : ∀ n : ℤ, O (QuotientGroup.mk (pol.eval W (n : ℝ))) =
        K₀ q.1 (n+b) * K₀ q.2.1 (n+b+x) *
          conjugate (K₀ q.2.2.1 (n+b) * K₀ q.2.2.2 (n+b+x)) := by
      intro n
      have hv' : aux.observable (QuotientGroup.mk (v'.eval M' (n : ℝ))) = aux.eval (n+b) := by
        rw [show v'.eval M' (n : ℝ) = v₀.eval M' ((n : ℝ)+(b : ℝ)) from hv _]
        rw [raise_polynomial_eval]
        simp only [Nilsequence.eval, Int.cast_add]
      calc
        _ = (Y q.1 (n+b) * Y q.2.1 (n+b+x) *
            conjugate (Y q.2.2.1 (n+b) * Y q.2.2.2 (n+b+x))) * aux.eval (n+b) := by
          rw [hEval, hp₀, hp₀, hp₀, hp₀, hv']
          simp [off, shift, Y, Int.cast_add, add_assoc]
        _ = _ := by
          rw [congrFun hAuxEval (n+b), mul_comm]
          exact (rectangle_factor_product φ Y q (n+b) x).symm
    have hMean' : LargeMean A Cfac ((∑ n ∈ interval len,
        O (QuotientGroup.mk (pol.eval W (n : ℝ)))) / (len : ℂ)) := by
      simp only [hSub]
      exact largeMean_mono hA hrect' hMean
    have hFct := hfac A len R _ _ W BW S₀ a₀ ξ O pol hA hLen hRat
      (centralBounds_mono hA hfac' ha₀) (fun i => height_mono_cf (up hfac').2 (hξ i))
      hVert (controlledObservable_mono hA hfac' hO) hMean'
    have hCco : Dco ≤ Cproj := (Nat.le_add_right Dco 2).trans hco'
    have hMat : ∀ i : Fin (t+1), ∃ U : Matrix (Fin (4*m₀ i)) _ ℚ,
        (∀ j k, (InvSizeSpec.rationalHeight (U j k) : ℝ) ≤ Q A Cproj) ∧
        ∀ z : lieLayerSpace W i, RatNSpec.realMap U (BW.basis.equivFun (z : R.Algebra)) =
          quadrupleCoordinates (c₀ i) (quotientProjection M W p hp i z) := by
      intro i
      exact coefficient_projection_matrix M W B BW p hp β hβ i (c₀ i) (T i)
        (hc i) hA (fun j k => (hT i j k).trans (up hCco).2)
    choose mat hMatC hMatEq using hMat
    exact hproject hl M W BW A hr p f₀ hexp hp pol (fun j => g (shift q j)) off
      (fun j r => (hPol j r).trans (hp₀ j r)) η S₀ ξ hCent m₀ c₀ mat hMatEq hA hN.1
      ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
        (up (hrect'.trans hproj')).2).trans hLenSize)
      (ha₀.1.trans (up (hfac'.trans hproj')).1) hM₀ hMatC (conclusion_mono hA hfac'' hFct)
  choose J hJ hnull using hlocal
  let Js (q : ShiftQuadruple) (i : Fin (t+1)) := if hq : q ∈ S then J q hq i else ⊥
  have hJ' (q : ShiftQuadruple) (hq : q ∈ S) (i : Fin (t+1)) :
      ControlledSubspace A Csel ((Js q i).map (quadrupleCoordinates (c₀ i))) := by
    simpa only [Js, dite_eq_left hq] using controlledSubspace_mono hA hsel'' (hJ q hq i).1
  obtain ⟨S', q₀, hS', hq₀, hSsize', hCommon⟩ :=
    hselect M A N m₀ c₀ hA hN.1
      (fun i => (hm i).trans (up ((Nat.le_add_right Dco 2).trans (hco'.trans hsel'))).1)
      S Js ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
        (up (hrect'.trans (hproj'.trans hsel'))).2).trans hSsize) hJ'
  have hq₀' := hS' hq₀
  refine ⟨m₀, c₀, Js q₀, S', hS'.trans hS,
    (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (up (le_max_right Csel Dsel)).2).trans hSsize',
    ?_, ?_⟩
  · intro i hi
    have hcoD := (Nat.le_add_right Dco 2).trans (hco'.trans (hsel'.trans hD))
    refine ⟨(hm i).trans (up hcoD).1, ⟨T i, fun j k => (hT i j k).trans (up hcoD).2, hc i⟩,
      controlledSubspace_mono hA hD (hJ' q₀ hq₀' i), ?_⟩
    intro q hq
    rw [← hCommon q hq]
    simpa only [Js, dite_eq_left (hS' hq)] using
      quotient_error_mono hA (hsel''.trans hD) ((hJ q (hS' hq) i).2 hi)
  · intro w hw ht' X Z hX hZ
    apply hnull q₀ hq₀' w hw ht' X Z ?_ hZ
    simpa only [Js, dite_eq_left hq₀'] using hX

end

end LocalUniformity.Quad
