import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LabeledUnion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts

open Set MvPolynomial Filter
open JointGeometry.Nash JointGeometry.RealAffine
open Specs.JointGeometry.LabeledUnion

namespace JointGeometry.LabeledUnion

noncomputable section

open private gradient from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCotangent
open private eq_zero_near_of_local_generators polynomialDerivative polynomialDerivative_surjective
  polynomialMap_hasFDerivAt polynomialMap_eq_zero exists_normal_split algebraic_semialgebraic
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts
open private analyticMap_of_localExtension coordinates_split_left coordinates_split_right
  coordinates_unsplit from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01

private abbrev split (n m : ℕ) :
    Euclidean (n + m) ≃L[ℝ] (Euclidean n × Euclidean m) := EuclideanSpace.finAddEquivProd

private theorem nashLocus {n : ℕ} {X : Set (Point n)} (hX : isAlgebraic X)
    (hreg : isNonsingular X) : IsAffineNashManifold (euclidean X) := by
  refine ⟨?_, algebraic_semialgebraic hX⟩
  intro z
  let x : X := ⟨coordinates n z.val, z.property⟩
  obtain ⟨d, k, _, c, hz⟩ := regularGraphChart x hX (hreg x)
  exact ⟨d, k, c, by simpa [x] using hz⟩

private theorem localSystem {n : ℕ} {X : Set (Point n)} (hX : isAlgebraic X) (x : X)
    (hx : isNonsingularAt x) :
    ∃ (k : ℕ) (p : Fin k → Poly n) (U : Set (Euclidean n)),
      (∀ i, p i ∈ vanishingIdeal X) ∧ IsOpen U ∧ (coordinates n).symm x.val ∈ U ∧
      (∀ z ∈ U, z ∈ euclidean X ↔ polynomialMap p z = 0) ∧
      Function.Surjective (polynomialDerivative p ((coordinates n).symm x.val)) := by
  obtain ⟨f, hf, hli⟩ := AffineCotangent.independentLocalEquations
    (vanishingIdeal X) x.val (subset_zariskiClosure x.property)
    ((AffineCotangent.regularRealLocusCriterion x).mpr hx)
  obtain ⟨U, hU, hxU, he⟩ := eq_zero_near_of_local_generators hX x f hf
  refine ⟨_, fun i => (f i).val, U, fun i => (f i).property, hU, hxU, he, ?_⟩
  apply polynomialDerivative_surjective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hli

private theorem regularOfSystem {n k : ℕ} {X : Set (Point n)} (hX : isAlgebraic X)
    (x : X) (p : Fin k → Poly n) (q : Poly n) (hq : eval x.val q ≠ 0)
    (hp : ∀ i, q * p i ∈ vanishingIdeal X) {U : Set (Euclidean n)} (hU : IsOpen U)
    (hx : (coordinates n).symm x.val ∈ U)
    (he : ∀ z ∈ U, z ∈ euclidean X ↔ polynomialMap p z = 0)
    {D : Euclidean n →L[ℝ] Euclidean k}
    (hD : HasFDerivAt (polynomialMap p) D ((coordinates n).symm x.val))
    (hsurj : Function.Surjective D) : isNonsingularAt x := by
  let z := (coordinates n).symm x.val
  obtain ⟨s, hs⟩ := exists_normal_split D hsurj
  have h₁ := s.symm.toContinuousLinearMap.hasFDerivAt.comp (s z).2
    (hasFDerivAt_prodMk_right (s z).1 (s z).2)
  have h₂ : HasFDerivAt (polynomialMap p) D (s.symm ((s z).1, (s z).2)) := by
    simpa only [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] using hD
  have hB : HasFDerivAt (fun b => polynomialMap p (s.symm ((s z).1, b)))
      (ContinuousLinearMap.id ℝ _) (s z).2 := by
    have h := h₂.comp (s z).2 h₁
    change HasFDerivAt (polynomialMap p ∘ s.symm ∘ fun b => ((s z).1, b)) _ _
    convert h using 1 <;> first | rfl | (apply ContinuousLinearMap.ext; intro b; exact (hs 0 b).symm)
  exact (fullRankLocalEquations x s p q U (ContinuousLinearEquiv.refl ℝ _)
    hX hq hp hU hx he hB).2

private def graphEquation {n m : ℕ} (p q : Fin m → Poly n) (i : Fin m) :
    Poly (n + m) :=
  X (Fin.natAdd n i) * rename (Fin.castAdd m) (q i) - rename (Fin.castAdd m) (p i)

@[simp] private theorem eval_graphEquation {n m : ℕ} (p q : Fin m → Poly n)
    (z : Point (n + m)) (i : Fin m) :
    eval z (graphEquation p q i) =
      right (n := n) z i * eval (left (m := m) z) (q i) - eval (left (m := m) z) (p i) := by
  simp [graphEquation, eval_rename]

private theorem algebraicGraph {n m : ℕ} {X : Set (Point n)} (hX : isAlgebraic X)
    (p q : Fin m → Poly n) (hq : ∀ x ∈ X, ∀ i, eval x (q i) ≠ 0) :
    isAlgebraic (graph X p q) := by
  obtain ⟨S, hS⟩ := hX
  refine ⟨rename (Fin.castAdd m) '' S ∪ range (graphEquation p q), ?_⟩
  ext z
  change (left (m := m) z ∈ X ∧ (∀ i, _ = _)) ↔
    ∀ r ∈ rename (Fin.castAdd m) '' S ∪ range (graphEquation p q), eval z r = 0
  simp only [forall_mem_union, forall_mem_image, forall_mem_range,
    eval_rename, eval_graphEquation, sub_eq_zero]
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨?_, fun i => (eq_div_iff (hq _ hz i)).mp (h i)⟩
    rwa [hS] at hz
  · rintro ⟨hz, h⟩
    have hz' : left (m := m) z ∈ X := by rwa [hS]
    exact ⟨hz', fun i => (eq_div_iff (hq _ hz' i)).mpr (h i)⟩

private theorem polynomialMap_append {n k l : ℕ} (p : Fin k → Poly n) (q : Fin l → Poly n)
    (z : Euclidean n) :
    polynomialMap (Fin.append p q) z =
      (split k l).symm (polynomialMap p z, polynomialMap q z) := by
  apply (coordinates (k + l)).injective
  rw [coordinates_unsplit]
  simp only [polynomialMap, ContinuousLinearEquiv.apply_symm_apply]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

private theorem polynomialMap_rename_left {n m k : ℕ} (p : Fin k → Poly n)
    (z : Euclidean (n + m)) :
    polynomialMap (fun i => rename (Fin.castAdd m) (p i)) z =
      polynomialMap p (split n m z).1 := by
  simp [polynomialMap, eval_rename]
  rfl

private theorem polynomialMap_rename_right {n m k : ℕ} (p : Fin k → Poly m)
    (z : Euclidean (n + m)) :
    polynomialMap (fun i => rename (Fin.natAdd n) (p i)) z =
      polynomialMap p (split n m z).2 := by
  simp [polynomialMap, eval_rename]
  rfl

private theorem algebraicProduct {n m : ℕ} {X : Set (Point n)} {Y : Set (Point m)}
    (hX : isAlgebraic X) (hY : isAlgebraic Y) : isAlgebraic (product X Y) := by
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨T, rfl⟩ := hY
  refine ⟨rename (Fin.castAdd m) '' S ∪ rename (Fin.natAdd n) '' T, ?_⟩
  ext z
  change ((∀ p ∈ S, eval (left (m := m) z) p = 0) ∧
      (∀ p ∈ T, eval (right (n := n) z) p = 0)) ↔
    ∀ p ∈ rename (Fin.castAdd m) '' S ∪ rename (Fin.natAdd n) '' T, eval z p = 0
  simp only [forall_mem_union, forall_mem_image, eval_rename]

private theorem euclidean_product {n m : ℕ} (X : Set (Point n)) (Y : Set (Point m)) :
    euclidean (product X Y) = cartesian (euclidean X) (euclidean Y) := rfl

theorem cartesianProduct : CartesianProduct := by
  intro n m X Y hX hY hregX hregY
  have hAlg := algebraicProduct hX hY
  have hReg : isNonsingular (product X Y) := by
    intro x
    let x₁ : X := ⟨left (m := m) x.val, x.property.1⟩
    let x₂ : Y := ⟨right (n := n) x.val, x.property.2⟩
    let z := (coordinates (n + m)).symm x.val
    have hx₁ : (coordinates n).symm x₁.val = (split n m z).1 := by
      apply (coordinates n).injective
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      ext i
      rw [coordinates_split_left]
      exact congrFun ((coordinates (n + m)).apply_symm_apply x.val).symm _
    have hx₂ : (coordinates m).symm x₂.val = (split n m z).2 := by
      apply (coordinates m).injective
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      ext i
      rw [coordinates_split_right]
      exact congrFun ((coordinates (n + m)).apply_symm_apply x.val).symm _
    obtain ⟨k, p, U, hp, hU, hUx, hEq, hD⟩ := localSystem hX x₁ (hregX x₁)
    obtain ⟨l, q, V, hq, hV, hVx, hEq', hD'⟩ := localSystem hY x₂ (hregY x₂)
    rw [hx₁] at hUx hD
    rw [hx₂] at hVx hD'
    let r := Fin.append (fun i => rename (Fin.castAdd m) (p i))
      (fun i => rename (Fin.natAdd n) (q i))
    have hr (w : Euclidean (n + m)) : polynomialMap r w =
        (split k l).symm (polynomialMap p (split n m w).1, polynomialMap q (split n m w).2) := by
      simp [r, polynomialMap_append, polynomialMap_rename_left, polynomialMap_rename_right]
    have hd := HasFDerivAt.prodMap (split n m z)
      (polynomialMap_hasFDerivAt p (split n m z).1)
      (polynomialMap_hasFDerivAt q (split n m z).2)
    have h := (split k l).symm.toContinuousLinearMap.hasFDerivAt.comp z
      (hd.comp z (split n m).toContinuousLinearMap.hasFDerivAt)
    refine regularOfSystem hAlg x r 1 (by simp) (fun i => ?_)
      ((hU.prod hV).preimage (split n m).continuous) ⟨hUx, hVx⟩ (fun w hw => ?_)
      (h.congr_of_eventuallyEq (Eventually.of_forall fun w => hr w))
      ((split k l).symm.surjective.comp ((hD.prodMap hD').comp (split n m).surjective))
    · rw [one_mul]
      apply mem_vanishingIdeal.mpr
      intro w hw
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [r, eval_rename] using mem_vanishingIdeal.mp (hp j) (left (m := m) w) hw.1
      · simpa [r, eval_rename] using mem_vanishingIdeal.mp (hq j) (right (n := n) w) hw.2
    · rw [euclidean_product, hr, ← (split k l).symm.map_zero, EmbeddingLike.apply_eq_iff_eq, Prod.mk_eq_zero]
      exact and_congr (hEq _ hw.1) (hEq' _ hw.2)
  exact ⟨hAlg, hReg, euclidean_product X Y, nashLocus hAlg hReg⟩

private theorem graphRegular {n m : ℕ} {X : Set (Point n)} (hX : isAlgebraic X)
    (hreg : isNonsingular X) (p q : Fin m → Poly n)
    (hq : ∀ x ∈ X, ∀ i, eval x (q i) ≠ 0) : isNonsingular (graph X p q) := by
  intro x
  let x₀ : X := ⟨left (m := m) x.val, x.property.1⟩
  let z := (coordinates (n + m)).symm x.val
  let a := (split n m z).1
  let b := (split n m z).2
  have ha : coordinates n a = x₀.val := by
    funext i
    rw [coordinates_split_left]
    exact congrFun ((coordinates (n + m)).apply_symm_apply x.val) _
  obtain ⟨k, f, U, hf, hU, hUx, hEq, hD⟩ := localSystem hX x₀ (hreg x₀)
  rw [← ha, ContinuousLinearEquiv.symm_apply_apply] at hUx hD
  let r := Fin.append (fun i => rename (Fin.castAdd m) (f i)) (graphEquation p q)
  let F := polynomialMap r
  let D := polynomialDerivative r z
  let Df := polynomialDerivative f a
  let L := (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean m)).comp
    (split n m).toContinuousLinearMap
  let L' := (ContinuousLinearMap.fst ℝ (Euclidean k) (Euclidean m)).comp
    (split k m).toContinuousLinearMap
  have hF (w : Euclidean (n + m)) :
      split k m (F w) = (polynomialMap f (L w), polynomialMap (graphEquation p q) w) := by
    simp [F, r, polynomialMap_append, polynomialMap_rename_left, L]
  have hleft (w : Euclidean (n + m)) : L' (D w) = Df (L w) := by
    have h₁ := L'.hasFDerivAt.comp z (polynomialMap_hasFDerivAt r z)
    have h₂ := (polynomialMap_hasFDerivAt f a).comp z L.hasFDerivAt
    have he : L' ∘ F = polynomialMap f ∘ L := funext fun v => congrArg Prod.fst (hF v)
    change HasFDerivAt (L' ∘ F) (L'.comp D) z at h₁
    rw [he] at h₁
    exact DFunLike.congr_fun (h₁.unique h₂) w
  let diag : Euclidean m →L[ℝ] Euclidean m := (coordinates m).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i => eval x₀.val (q i) • ContinuousLinearMap.proj i).comp
      (coordinates m).toContinuousLinearMap)
  let J := (split n m).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Euclidean n) (Euclidean m))
  have hdiag (v : Euclidean m) (i : Fin m) :
      coordinates m (diag v) i = eval x₀.val (q i) * coordinates m v i := by
    simp [diag, smul_eq_mul]
  have hdiagSurj : Function.Surjective diag := by
    intro v
    refine ⟨(coordinates m).symm (fun i => coordinates m v i / eval x₀.val (q i)), ?_⟩
    apply (coordinates m).injective
    funext i
    rw [hdiag, ContinuousLinearEquiv.apply_symm_apply, mul_comm, div_mul_cancel₀ _ (hq _ x₀.property i)]
  have hvertical (v : Euclidean m) : split k m (D (J v)) = (0, diag v) := by
    let T := fun u : Euclidean m => (split n m).symm (a, u)
    have hTb : T b = z := (split n m).symm_apply_apply z
    have hT : HasFDerivAt T J b :=
      (split n m).symm.toContinuousLinearMap.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)
    have h₁ := (split k m).toContinuousLinearMap.hasFDerivAt.comp b
      (((hTb.symm ▸ polynomialMap_hasFDerivAt r z : HasFDerivAt F D (T b))).comp b hT)
    let c : Euclidean m := (coordinates m).symm (fun i => eval x₀.val (p i))
    have he (u : Euclidean m) : split k m (F (T u)) = (polynomialMap f a, diag u - c) := by
      rw [hF]
      congr 1
      · simp [L, T]
      · apply (coordinates m).injective
        funext i
        simp only [polynomialMap, ContinuousLinearEquiv.apply_symm_apply, map_sub,
          Pi.sub_apply, hdiag, c, eval_graphEquation]
        rw [show coordinates (n + m) (T u) =
          Fin.append (coordinates n a) (coordinates m u) from coordinates_unsplit a u]
        simp [left, right, Function.comp_def, ha, mul_comm]
    have h₂ := (hasFDerivAt_const (x := b) (polynomialMap f a)).prodMk
      (diag.hasFDerivAt.sub_const c)
    have h₁' : HasFDerivAt (fun u => (polynomialMap f a, diag u - c))
        ((split k m).toContinuousLinearMap.comp (D.comp J)) b :=
      h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => (he u).symm)
    exact DFunLike.congr_fun (h₁'.unique h₂) v
  have hsurj : Function.Surjective D := by
    intro w
    obtain ⟨u, hu⟩ := hD (split k m w).1
    let v := (split n m).symm (u, 0)
    have hv : (split k m (D v)).1 = (split k m w).1 := by
      change L' (D v) = _
      rw [hleft]
      simpa [L, v] using hu
    obtain ⟨t, ht⟩ := hdiagSurj ((split k m w).2 - (split k m (D v)).2)
    refine ⟨v + J t, (split k m).injective ?_⟩
    rw [map_add, map_add, hvertical, ht]
    exact Prod.ext (by simpa using hv) (by simp)
  refine regularOfSystem (algebraicGraph hX p q hq) x r 1 (by simp) (fun i => ?_)
    (hU.preimage L.continuous) hUx (fun w hw => ?_) (polynomialMap_hasFDerivAt r z) hsurj
  · rw [one_mul]
    apply mem_vanishingIdeal.mpr
    intro y hy
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [r, eval_rename] using mem_vanishingIdeal.mp (hf j) (left (m := m) y) hy.1
    · have hj := (eq_div_iff (hq _ hy.1 j)).mp (hy.2 j)
      simpa [r, sub_eq_zero] using hj
  · have hh : polynomialMap r w = 0 ↔
        polynomialMap f (L w) = 0 ∧ ∀ i, eval (coordinates (n + m) w) (graphEquation p q i) = 0 := by
      rw [← (split k m).injective.eq_iff, hF, map_zero, Prod.mk_eq_zero,
        polynomialMap_eq_zero (graphEquation p q)]
    rw [hh, ← hEq _ hw]
    change (_ ∧ _) ↔ (_ ∧ _)
    have hz : coordinates n (L w) = left (m := m) (coordinates (n + m) w) := rfl
    rw [euclidean, mem_preimage, hz]
    apply and_congr_right
    intro h
    simp only [eval_graphEquation, sub_eq_zero]
    exact forall_congr' fun i => eq_div_iff (hq _ h i)

private theorem graphNash {n m : ℕ} {X : Set (Point n)} {p q : Fin m → Poly n}
    (hX : isAlgebraic X) (hrX : isNonsingular X)
    (hq : ∀ x ∈ X, ∀ i, eval x (q i) ≠ 0) :
    IsNashDiffeomorphism (graphEquiv X p q) := by
  let e := graphEquiv X p q
  have hM := nashLocus hX hrX
  have hN := nashLocus (algebraicGraph hX p q hq) (graphRegular hX hrX p q hq)
  let proj : Fin n → Poly (n + m) := fun i => MvPolynomial.X (Fin.castAdd m i)
  have hproj (w : Euclidean (n + m)) :
      polynomialMap proj w = (coordinates n).symm (left (m := m) (coordinates (n + m) w)) := by
    simp [polynomialMap, proj]
    rfl
  have hmaps : MapsTo (polynomialMap proj) (euclidean (graph X p q)) (euclidean X) := by
    intro w hw
    rw [hproj]
    exact (e.symm ⟨w, hw⟩).property
  have he : IsNashMap e.symm := by
    convert nashPolynomialRestrictions proj hmaps hN hM using 1
    funext z
    exact Subtype.ext (hproj z.val).symm
  refine ⟨?_, he⟩
  apply nashInverses e.symm he
  apply analyticMap_of_localExtension hM.1 hN.1
  intro x
  let P (i : Fin m) (y : Euclidean n) := eval (coordinates n y) (p i)
  let Q (i : Fin m) (y : Euclidean n) := eval (coordinates n y) (q i)
  let V : Set (Euclidean n) := ⋂ i, {y | Q i y ≠ 0}
  let F (y : Euclidean n) := (split n m).symm
    (y, (coordinates m).symm (fun i => P i y / Q i y))
  have han (r : Poly n) (y : Euclidean n) :
      AnalyticAt ℝ (fun z => eval (coordinates n z) r) y :=
    AnalyticAt.aeval_mvPolynomial
      (fun j => ((ContinuousLinearMap.proj j).comp (coordinates n).toContinuousLinearMap).analyticAt y) r
  refine ⟨V, F, isOpen_iInter_of_finite (fun i => isOpen_ne.preimage
    (continuous_iff_continuousAt.mpr fun y => (han (q i) y).continuousAt)),
    mem_iInter.mpr (hq _ x.property), ?_, ?_⟩
  · intro y hy
    exact ((split n m).symm.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_id.prod (((coordinates m).symm.toContinuousLinearMap.analyticAt _).comp
        (analyticAt_pi_iff.mpr fun i => (han (p i) y).div (han (q i) y) (mem_iInter.mp hy i))))
  · intro y _
    apply (coordinates (n + m)).injective
    rw [show coordinates (n + m) (F y.val) = _ from coordinates_unsplit _ _]
    simp [e, graphEquiv, P, Q]

theorem quotientGraph : QuotientGraph := by
  intro n m X p q hX hreg hq
  exact ⟨algebraicGraph hX p q hq, graphRegular hX hreg p q hq, graphNash hX hreg hq⟩

theorem zeroPadding : ZeroPadding := by
  intro n X k hX hreg
  exact quotientGraph X (fun _ => 0) (fun _ => 1) hX hreg (by simp)

private theorem algebraic_union {n : ℕ} {X Y : Set (Point n)}
    (hX : isAlgebraic X) (hY : isAlgebraic Y) : isAlgebraic (X ∪ Y) := by
  classical
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨T, rfl⟩ := hY
  refine ⟨{p | ∃ s ∈ S, ∃ t ∈ T, s * t = p}, ?_⟩
  ext x
  constructor
  · intro hx p hp
    obtain ⟨s, hs, t, ht, rfl⟩ := hp
    rw [map_mul]
    rcases hx with h | h
    · rw [h s hs, zero_mul]
    · rw [h t ht, mul_zero]
  · intro hx
    by_cases hs : x ∈ zeroLocus S
    · exact Or.inl hs
    · right
      change ¬ ∀ s ∈ S, eval x s = 0 at hs
      push Not at hs
      obtain ⟨s, hs, hxs⟩ := hs
      intro t ht
      have h := hx (s * t) ⟨s, hs, t, ht, rfl⟩
      rw [map_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hxs

private theorem algebraic_iUnion {n : ℕ} {ι : Type} [Fintype ι]
    (X : ι → Set (Point n)) (hX : ∀ i, isAlgebraic (X i)) : isAlgebraic (⋃ i, X i) := by
  classical
  have h (s : Finset ι) : isAlgebraic (⋃ i ∈ s, X i) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨{1}, ?_⟩
      ext x
      simp [Specs.JointGeometry.RealAffine.zeroLocus]
    | insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact algebraic_union (hX i) ih
  simpa using h Finset.univ

private def label {n : ℕ} (z : Point (n + 1)) : ℝ := right (n := n) z 0

private theorem slice_label {n : ℕ} {X : Set (Point n)} {a : ℝ} {z : Point (n + 1)}
    (hz : z ∈ slice X a) : label z = a := by
  simpa [label] using hz.2 0

private def separator {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (i : ι) : Poly (n + 1) :=
  ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X (Fin.natAdd n (0 : Fin 1)) - C (a j))

private theorem eval_separator {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (i : ι) (z : Point (n + 1)) :
    eval z (separator a i) = ∏ j ∈ Finset.univ.erase i, (label z - a j) := by
  simp [separator, label, map_prod]

private theorem separator_ne {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : Function.Injective a) {i : ι} {z : Point (n + 1)} (hz : label z = a i) :
    eval z (separator a i) ≠ 0 := by
  rw [eval_separator, hz]
  exact Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (ha h).symm

private theorem separator_zero {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} {i j : ι} (hji : j ≠ i) {z : Point (n + 1)} (hz : label z = a j) :
    eval z (separator a i) = 0 := by
  rw [eval_separator, hz]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩) (sub_self _)

private theorem selected_slice {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ι → Set (Point n)} {a : ι → ℝ} {i : ι} {z : Point (n + 1)}
    (hz : z ∈ labeledUnion X a) (h : eval z (separator a i) ≠ 0) : z ∈ slice (X i) (a i) := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz
  by_cases hji : j = i
  · simpa [hji] using hj
  · exact (h (separator_zero hji (slice_label hj))).elim

theorem labeledSlices : LabeledSlices := by
  classical
  intro n ι _ X a ha hX hr
  let S i := slice (X i) (a i)
  let Y := labeledUnion X a
  have hs i : isAlgebraic (S i) ∧ isNonsingular (S i) ∧
      IsNashDiffeomorphism (graphEquiv (X i) (fun _ : Fin 1 => C (a i)) (fun _ => 1)) :=
    quotientGraph (X i) _ _ (hX i) (hr i) (by simp)
  have hY : isAlgebraic Y := algebraic_iUnion S fun i => (hs i).1
  refine ⟨hY, ?_, fun i => ⟨(hs i).2.2, ?_⟩⟩
  · intro z
    obtain ⟨i, hi⟩ := mem_iUnion.mp z.property
    let y : S i := ⟨z.val, hi⟩
    obtain ⟨k, p, U, hp, hU, hy, he, hD⟩ := localSystem (hs i).1 y ((hs i).2.1 y)
    let Q : Poly (n + 1) := separator a i
    let W : Set (Euclidean (n + 1)) := {w | eval (coordinates (n + 1) w) Q ≠ 0}
    have hW : IsOpen W := isOpen_ne.preimage
      (continuousOn_univ.mp (AnalyticOnNhd.eval_continuousLinearMap
        (coordinates (n + 1)).toContinuousLinearMap Q).continuousOn)
    have hzQ : eval z.val Q ≠ 0 := separator_ne ha (slice_label hi)
    refine regularOfSystem hY z p Q hzQ (fun j => ?_) (hU.inter hW)
      ⟨hy, by simpa [W] using hzQ⟩ (fun w hw => ?_) (polynomialMap_hasFDerivAt _ _) hD
    · apply mem_vanishingIdeal.mpr
      intro w hw
      rw [map_mul]
      by_cases hQ : eval w Q = 0
      · rw [hQ, zero_mul]
      · rw [mem_vanishingIdeal.mp (hp j) _ (selected_slice hw hQ), mul_zero]
    · rw [← he w hw.1]
      exact ⟨fun h => selected_slice h hw.2, fun h => mem_iUnion_of_mem i h⟩
  · let L : euclidean Y → ℝ := fun w => label (coordinates (n + 1) w.val)
    have hL : Continuous L :=
      (continuous_apply (Fin.natAdd n (0 : Fin 1))).comp
        ((coordinates (n + 1)).continuous.comp continuous_subtype_val)
    have he : (Subtype.val ⁻¹' euclidean (S i) : Set (euclidean Y)) = L ⁻¹' {a i} := by
      ext w
      constructor
      · exact fun h => slice_label h
      · intro h
        exact selected_slice w.property (separator_ne ha h)
    refine ⟨?_, ?_⟩
    · rw [he]
      exact isClosed_singleton.preimage hL
    · let Q : Poly (n + 1) := separator a i
      have hQ : Continuous (fun w : euclidean Y => eval (coordinates (n + 1) w.val) Q) :=
        (continuousOn_univ.mp (AnalyticOnNhd.eval_continuousLinearMap
          (coordinates (n + 1)).toContinuousLinearMap Q).continuousOn).comp continuous_subtype_val
      have he' : (Subtype.val ⁻¹' euclidean (S i) : Set (euclidean Y)) =
          {w | eval (coordinates (n + 1) w.val) Q ≠ 0} := by
        ext w
        exact ⟨fun h => separator_ne ha (slice_label h), selected_slice w.property⟩
      rw [he']
      exact isOpen_ne.preimage hQ

theorem finiteProducts : FiniteProduct := by
  intro xs
  induction xs with
  | nil =>
    intro _
    have hAlg : isAlgebraic (univ : Set (Point 0)) :=
      ⟨∅, by ext; simp [Specs.JointGeometry.RealAffine.zeroLocus]⟩
    have hReg : isNonsingular (univ : Set (Point 0)) := by
      intro x
      let p : Fin 0 → Poly 0 := Fin.elim0
      refine regularOfSystem hAlg x p 1 (by simp) (fun i => Fin.elim0 i) isOpen_univ (mem_univ _)
        (fun z _ => ?_) (polynomialMap_hasFDerivAt _ _) (fun v => ⟨0, Subsingleton.elim _ _⟩)
      exact iff_of_true (mem_univ _) (Subsingleton.elim _ _)
    exact ⟨hAlg, hReg, nashLocus hAlg hReg⟩
  | cons X xs ih =>
    intro h
    obtain ⟨hX, hrX⟩ := h X (List.mem_cons_self)
    obtain ⟨hY, hrY, _⟩ := ih (fun Y hy => h Y (List.mem_cons_of_mem _ hy))
    obtain ⟨hAlg, hReg, _, hN⟩ := cartesianProduct X.2 (finiteProduct xs) hX hY hrX hrY
    exact ⟨hAlg, hReg, hN⟩

private theorem paddedPieceNash {n k N : ℕ} {X : Set (Point n)} (h : n + k = N)
    (hX : isAlgebraic X) (hr : isNonsingular X) :
    isAlgebraic (paddedPiece X h) ∧ isNonsingular (paddedPiece X h) ∧
      ∃ e : euclidean X ≃ euclidean (paddedPiece X h), IsNashDiffeomorphism e := by
  cases h
  obtain ⟨ha, hn, he⟩ := zeroPadding X k hX hr
  exact ⟨ha, hn, _, he⟩

theorem paddedLabeledSlices : PaddedLabeledSlices := by
  intro N ι _ n k h X a ha hX hr
  dsimp only
  let P (i : ι) := paddedPiece (X i) (h i)
  have hP i := paddedPieceNash (h i) (hX i) (hr i)
  obtain ⟨hAlg, hReg, hS⟩ := labeledSlices P a ha (fun i => (hP i).1) (fun i => (hP i).2.1)
  refine ⟨hAlg, hReg, nashLocus hAlg hReg, fun i => ⟨?_, (hS i).2⟩⟩
  obtain ⟨e, he⟩ := (hP i).2.2
  let g := graphEquiv (P i) (fun _ : Fin 1 => C (a i)) (fun _ => 1)
  have hg : IsNashDiffeomorphism g := (hS i).1
  exact ⟨e.trans g, nashCompositions e g he.1 hg.1, nashCompositions g.symm e.symm hg.2 he.2⟩

end

end JointGeometry.LabeledUnion
