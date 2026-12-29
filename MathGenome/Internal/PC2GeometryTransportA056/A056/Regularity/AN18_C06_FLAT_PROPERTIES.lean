import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_FLAT_PROPERTIES
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatRelaxation
import Mathlib.Order.Filter.ENNReal

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralPush
noncomputable section
open UniformSpace Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace
namespace A056.Flat

theorem properties_conditional : Spec.properties := ⟨realization, testAction, relaxation⟩

variable {N : ℕ} {m : ℤ} {L : ℝ≥0}
abbrev PolyMap (N : ℕ) := ∀ m : ℤ, PolyhedralChain N m →+ PolyhedralChain N m

def PushBounds (P : PolyMap N) (L : ℝ≥0) : Prop :=
  ∀ (m : ℤ) (T : PolyhedralChain N m),
    polyhedralMass (P m T) ≤ (L : ℝ≥0∞) ^ m.toNat * polyhedralMass T ∧
      ∀ B : PolyhedralChain N (m-1), B.val = currentBoundary T.val →
        (P (m-1) B).val = currentBoundary (P m T).val

variable {P : PolyMap N}

private lemma filling_map (h : PushBounds P L) (C : PolyhedralChain N (m+1))
    (B : PolyhedralChain N m) (e : B.val = fillingBoundary (m := m) C) :
    (P m B).val = fillingBoundary (m := m) (P (m+1) C) := by
  have aux (i j : ℤ) (g : i-1 = j) (T : PolyhedralChain N i) (D : PolyhedralChain N j)
      (he : D.val = g ▸ currentBoundary T.val) :
      (P j D).val = g ▸ currentBoundary (P i T).val := by
    subst j
    exact (h i T).2 D he
  exact aux _ _ (add_sub_cancel_right m 1) C B e

private lemma flat_bound (h : PushBounds P L) (A : PolyhedralChain N m) :
    polyhedralFlat (P m A) ≤ (flatFactor L m : ℝ≥0∞) * polyhedralFlat A := by
  have h₁ : (L : ℝ≥0∞) ^ m.toNat ≤ (flatFactor L m : ℝ≥0∞) := by
    rw [← ENNReal.coe_pow]; exact ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have h₂ : (L : ℝ≥0∞) ^ (m+1).toNat ≤ (flatFactor L m : ℝ≥0∞) := by
    rw [← ENNReal.coe_pow]; exact ENNReal.coe_le_coe.mpr (le_max_right _ _)
  by_cases hz : (flatFactor L m : ℝ≥0∞) = 0
  · refine (IntegerFlatMetric.flat_le_mass _).trans ((h m A).1.trans ?_)
    exact (mul_le_mul_left h₁ _).trans (by rw [hz, zero_mul, zero_mul])
  conv_rhs => unfold polyhedralFlat
  simp only [ENNReal.mul_iInf_of_ne hz ENNReal.coe_ne_top]
  refine le_iInf fun B => le_iInf fun C => le_iInf fun e => ?_
  have he : (A-B).val = fillingBoundary (m := m) C := by
    change A.val - B.val = _
    rw [e, add_sub_cancel_left]
  have he' := filling_map h C (A-B) he
  rw [map_sub] at he'
  rw [mul_add]
  refine (IntegerFlatMetric.flat_le _ (P m B) (P (m+1) C) ?_).trans
    (add_le_add ((h m B).1.trans (mul_le_mul_left h₁ _))
      ((h _ C).1.trans (mul_le_mul_left h₂ _)))
  intro α
  rw [← IntegerFlatMetric.fill_apply, ← he']
  change _ = _ + ((P m A).val α - (P m B).val α)
  rw [add_sub_cancel]

private lemma poly_lip (h : PushBounds P L) (m : ℤ) :
    LipschitzWith (flatFactor L m) (P m) := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  have t := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (IntegerFlatMetric.finite (A-B)).ne)
    (flat_bound h (A-B))
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at t
  exact t

private lemma relaxed_bound (h : PushBounds P L) (F : Chain N m →+ Chain N m)
    (hc : Continuous F) (he : ∀ T, F (embed T) = embed (P m T)) (A : Chain N m) :
    mass (F A) ≤ (L : ℝ≥0∞) ^ m.toNat * mass A := by
  let c := (L : ℝ≥0∞) ^ m.toNat
  have cfin : c ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have seq (T : ℕ → PolyhedralChain N m) (ht : Tendsto (fun i => embed (T i)) atTop (𝓝 A)) :
      mass (F A) ≤ c * liminf (fun i => polyhedralMass (T i)) atTop := by
    have hf := (hc.tendsto A).comp ht
    simp only [Function.comp_def, he] at hf
    rw [← ENNReal.liminf_const_mul_of_ne_top cfin]
    exact iInf_le_of_le (fun i => P m (T i)) (iInf_le_of_le hf
      (liminf_le_liminf (Eventually.of_forall fun i => (h m (T i)).1)))
  by_cases hz : c = 0
  · obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe A)
    choose T heq using hx
    have ht : Tendsto (fun i => embed (T i)) atTop (𝓝 A) := by simpa only [embed, heq] using ht
    change mass (F A) ≤ c * mass A
    simpa only [hz, zero_mul] using seq T ht
  change mass (F A) ≤ c * mass A
  unfold mass
  simp only [ENNReal.mul_iInf_of_ne hz cfin]
  exact le_iInf fun T => le_iInf fun ht => seq T ht

private lemma extend_push {f : E N → E N} (h : PushBounds P L)
    (hp : ∀ m (T : PolyhedralChain N m), IsPushLimit T.val f (P m T).val) :
    ∃ F, ExtendsPush f L P F := by
  let F := fun m => (P m).completion (poly_lip h m).continuous
  have lip (m) : LipschitzWith (flatFactor L m) (F m) := (poly_lip h m).completion_map
  have he (m) (T) : F m (embed T) = embed (P m T) :=
    (P m).completion_coe (poly_lip h m).continuous T
  refine ⟨F, fun m => ⟨lip m, fun T => ⟨hp m T, he m T⟩, fun A =>
    ⟨?_, relaxed_bound h _ (lip m).continuous (he m) A, ?_⟩⟩⟩
  · refine Completion.induction_on A (isClosed_eq
      (boundary_lipschitz.continuous.comp (lip m).continuous)
      ((lip (m-1)).continuous.comp boundary_lipschitz.continuous)) ?_
    intro T
    change boundary (F m (embed T)) = F (m-1) (boundary (embed T))
    rw [he, boundary_embed, boundary_embed, he]
    exact congrArg embed (Subtype.ext ((h m T).2 _ rfl).symm)
  · have t := (lip m).dist_le_mul A 0
    rw [map_zero, dist_zero_right, dist_zero_right] at t
    unfold norm
    simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      using ENNReal.ofReal_le_ofReal t

theorem pushforward_conditional (push : PolyhedralPush.Spec.push) : Spec.pushforward := by
  refine ⟨metricLaws, boundaryClosed, ?_⟩
  intro N f L hl ha
  obtain ⟨P,hp,_⟩ := push hl ha
  refine ⟨P, extend_push (P := P) (L := L) ?_ (fun m T => (hp m T).1)⟩
  intro m T
  exact ⟨by simpa using (hp m T).2.1, (hp m T).2.2.2⟩

theorem clamp_lip (a b : E N) : LipschitzWith 1 (boxClamp a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ dist_nonneg
  have h : LipschitzWith 1 (fun t : ℝ => max (a i) (min (b i) t)) :=
    (LipschitzWith.id.const_min (b i)).const_max (a i)
  simpa only [NNReal.coe_one, one_mul] using! h.dist_le_mul (x i) (y i)

private def coordMask (s : Fin N → Prop) [DecidablePred s] : E N →ₗ[ℝ] E N where
  toFun y := WithLp.toLp 2 (fun i => if s i then y i else 0)
  map_add' u v := by
    ext i
    by_cases h : s i <;> simp [h]
  map_smul' c u := by
    ext i
    by_cases h : s i <;> simp [h]

theorem clamp_piecewise (a b : E N) (hab : ∀ i, a i ≤ b i) :
    PolyhedralPush.PiecewiseAffine (boxClamp a b) := by
  intro K _
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  let H : Set (E N × ℝ) := (range (fun i => (e i, a i)) ∪ range (fun i => (-e i, -a i))) ∪
    (range (fun i => (e i, b i)) ∪ range (fun i => (-e i, -b i)))
  refine ⟨H, ((finite_range _).union (finite_range _)).union
    ((finite_range _).union (finite_range _)), ?_⟩
  intro x _
  let s := fun i => a i < x i ∧ x i < b i
  let c : E N := WithLp.toLp 2 (fun i => if x i ≤ a i then a i else if b i ≤ x i then b i else 0)
  refine ⟨{h ∈ H | ⟪h.1,x⟫ ≤ h.2}, fun _ h => h.1, fun _ h => h.2,
    (coordMask s).toContinuousLinearMap, c, ?_⟩
  intro y hy
  ext i
  have pos (t : ℝ) (ht : (e i,t) ∈ H) (hx : x i ≤ t) : y i ≤ t := by
    simpa only [e, EuclideanSpace.basisFun_inner] using
      hy.2 (e i,t) ⟨ht, by simpa only [e, EuclideanSpace.basisFun_inner] using hx⟩
  have neg (t : ℝ) (ht : (-e i,-t) ∈ H) (hx : t ≤ x i) : t ≤ y i := by
    simpa only [e, inner_neg_left, EuclideanSpace.basisFun_inner, neg_le_neg_iff] using
      hy.2 (-e i,-t) ⟨ht, by
        simpa only [e, inner_neg_left, EuclideanSpace.basisFun_inner, neg_le_neg_iff] using hx⟩
  change max (a i) (min (b i) (y i)) =
    (if x i ≤ a i then a i else if b i ≤ x i then b i else 0) +
    (if s i then y i else 0)
  by_cases ha : x i ≤ a i
  · have t := pos _ (.inl (.inl ⟨i,rfl⟩)) ha
    simp [ha, s, not_lt.mpr ha, max_eq_left ((min_le_right _ _).trans t)]
  by_cases hb : b i ≤ x i
  · have t := neg _ (.inr (.inr ⟨i,rfl⟩)) hb
    simp [ha, hb, s, not_lt.mpr hb, min_eq_left t, max_eq_right (hab i)]
  have u := neg _ (.inl (.inr ⟨i,rfl⟩)) (lt_of_not_ge ha).le
  have v := pos _ (.inr (.inl ⟨i,rfl⟩)) (lt_of_not_ge hb).le
  simp [ha, hb, s, lt_of_not_ge ha, lt_of_not_ge hb, min_eq_right v, max_eq_right u]

variable {K : Set (E N)} {f : E N → E N}

private lemma fixes_poly (cut : PolyhedralPush.Spec.cut)
    (ha : PolyhedralPush.PiecewiseAffine f) (hf : EqOn f id K)
    (hp : ∀ (k : ℕ) (v : Fin (k+1) → E N), PolyhedralPush.Adapted f v →
      ∀ T : PolyhedralChain N k, T.val = orderedSimplex v →
        (P k T).val = orderedSimplex (f ∘ v))
    (T : PolyhedralChain N m) (ht : T.val ∈ polyhedralIn K m) : P m T = T := by
  cases m with
  | negSucc k => exact (polyhedral_outside (Or.inl (Int.negSucc_lt_zero k))).elim _ _
  | ofNat k =>
    have hc := cut (k := k) ha ht
    suffices ∃ S : PolyhedralChain N k, S.val = T.val ∧ P k S = S by
      obtain ⟨S, he, h⟩ := this
      exact (Subtype.ext he : S = T) ▸ h
    generalize T.val = X at hc ⊢
    induction hc using AddSubgroup.closure_induction with
    | mem X h =>
      obtain ⟨v, hv, had, rfl⟩ := h
      let S : PolyhedralChain N k :=
        ⟨orderedSimplex v, PolyhedralOperations.simplex_mem v (subset_univ _)⟩
      have he : f ∘ v = v := funext fun i => hf (hv (subset_convexHull ℝ _ (mem_range_self i)))
      exact ⟨S,rfl,Subtype.ext ((hp k v had S rfl).trans (congrArg orderedSimplex he))⟩
    | zero => exact ⟨0,rfl,map_zero _⟩
    | neg X _ ih =>
      obtain ⟨S,rfl,hs⟩ := ih
      exact ⟨-S,rfl,by rw [map_neg,hs]⟩
    | add X Y _ _ ih ig =>
      obtain ⟨S,rfl,hs⟩ := ih
      obtain ⟨D,rfl,hd⟩ := ig
      exact ⟨S+D,rfl,by rw [map_add,hs,hd]⟩

variable {F : ∀ m : ℤ, Chain N m →+ Chain N m}

private lemma clamp_range (he : ExtendsPush f 1 P F)
    (hp : ∀ T, (P m T).val ∈ polyhedralIn K m) (A : Chain N m) :
    F m A ∈ inSet K m := by
  have hclosed : IsClosed (inSet K m : Set (Chain N m)) := isClosed_closure
  refine Completion.induction_on A (hclosed.preimage (he m).1.continuous) ?_
  intro T
  change F m (embed T) ∈ inSet K m
  rw [((he m).2.1 T).2]
  exact subset_closure (AddSubgroup.subset_closure ⟨P m T, hp T, rfl⟩)

private lemma clamp_fixes (he : ExtendsPush f 1 P F)
    (hp : ∀ T : PolyhedralChain N m, T.val ∈ polyhedralIn K m → P m T = T)
    (A : Chain N m) (hA : A ∈ inSet K m) : F m A = A := by
  have hc : Continuous (F m - AddMonoidHom.id (Chain N m)) :=
    (he m).1.continuous.sub continuous_id
  apply sub_eq_zero.mp
  change A ∈ (F m - AddMonoidHom.id (Chain N m)).ker
  refine AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le _).mpr ?_)
    (isClosed_eq hc continuous_const) hA
  rintro _ ⟨T,ht,rfl⟩
  change F m (embed T) - embed T = 0
  rw [((he m).2.1 T).2, hp T ht, sub_self]

private lemma approx_fixed (he : ExtendsPush f 1 P F)
    (hp : ∀ T, (P m T).val ∈ polyhedralIn K m) (A : Chain N m) (hA : F m A = A) :
    BoxApprox K A := by
  intro ha ε hε
  have h := ENNReal.lt_add_right ha.ne hε.ne'
  obtain ⟨T,ht⟩ := iInf_lt_iff.mp h
  obtain ⟨hu,hl⟩ := iInf_lt_iff.mp ht
  have hv := ((he m).1.continuous.tendsto A).comp hu
  rw [hA] at hv
  have hv' : Tendsto (fun i => embed (P m (T i))) atTop (𝓝 A) := by
    simpa only [Function.comp_def, fun T => ((he m).2.1 T).2] using hv
  have hn : ∀ᶠ i in atTop, norm (embed (P m (T i)) - A) < ε := by
    have t := (ENNReal.continuous_ofReal.tendsto _).comp (hv'.sub_const A).norm
    rw [sub_self, norm_zero, ENNReal.ofReal_zero] at t
    exact t.eventually (gt_mem_nhds hε)
  have lsc : LowerSemicontinuous (fun B : Chain N m => mass B + ε) :=
    mass_lsc.add continuous_const.lowerSemicontinuous
  obtain ⟨i,hi,hn',hm⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) hl).and_eventually
    (hn.and (hv'.eventually (lsc A _ h)))).exists
  have hb := ((he m).2.2 (embed (T i))).2.1
  rw [((he m).2.1 _).2, mass_embed, mass_embed, ENNReal.coe_one, one_pow, one_mul] at hb
  exact ⟨_,hp _,hn',hb.trans_lt hi,by simpa only [mass_embed] using hm⟩

theorem boxes_conditional (cut : PolyhedralPush.Spec.cut) (push : PolyhedralPush.Spec.push) :
    Spec.boxes := by
  refine ⟨metricLaws, boundaryClosed, ?_⟩
  rintro N _ ⟨a,b,hab,rfl⟩
  let K : Set (E N) := {x | ∀ i, x i ∈ Icc (a i) (b i)}
  have hk : IsClosed K := by
    simp only [K, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)
  have hr : range (boxClamp a b) ⊆ K := by
    rintro _ ⟨x,rfl⟩ i
    exact ⟨le_max_left _ _, max_le (hab i) (min_le_left _ _)⟩
  have hf : EqOn (boxClamp a b) id K := by
    intro x hx
    ext i
    exact (congrArg (max (a i)) (min_eq_right (hx i).2)).trans (max_eq_right (hx i).1)
  have ha := clamp_piecewise a b hab
  obtain ⟨P,hp,hs,_⟩ := push (clamp_lip a b) ha
  have hb : PushBounds P 1 := fun m T =>
    ⟨by simpa using (hp m T).2.1, (hp m T).2.2.2⟩
  obtain ⟨F,he⟩ := extend_push hb (f := boxClamp a b) (fun m T => (hp m T).1)
  have hmem (m) (T) : (P m T).val ∈ polyhedralIn K m :=
    ((PolyhedralOperations.support _).2.2 K hk).mpr
      ((hp m T).2.2.1.trans (image_subset_range _ _ |>.trans hr))
  refine ⟨a,b,hab,rfl,clamp_lip a b,ha,hr,hf,P,F,he,fun m =>
    ⟨hmem m,clamp_range he (hmem m),?_⟩⟩
  intro A hA
  have fixA := clamp_fixes he (fixes_poly cut ha hf hs) A hA
  have fixB := ((he m).2.2 A).1.symm.trans (congrArg boundary fixA)
  exact ⟨fixA, fixB ▸ clamp_range he (hmem (m-1)) (boundary A),
    approx_fixed he (hmem m) A fixA, approx_fixed he (hmem (m-1)) _ fixB⟩

end A056.Flat

theorem _root_.«A056».«Flat».«boxes» : _root_.«A056».«Flat».«Spec».«boxes» :=
  @_root_.«A056».«Flat».«boxes_conditional» (@_root_.«A056».«PolyhedralPush».«cut») (@_root_.«A056».«PolyhedralPush».«push»)
theorem _root_.«A056».«Flat».«properties» : _root_.«A056».«Flat».«Spec».«properties» :=
  @_root_.«A056».«Flat».«properties_conditional»
theorem _root_.«A056».«Flat».«pushforward» : _root_.«A056».«Flat».«Spec».«pushforward» :=
  @_root_.«A056».«Flat».«pushforward_conditional» (@_root_.«A056».«PolyhedralPush».«push»)
