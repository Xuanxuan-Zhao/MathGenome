import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ConnectionDifference
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Bundle FiberBundle Module Filter Function
open scoped ContDiff Manifold Topology Bundle BigOperators

namespace GeoEleven.ConnectionDifference

open Specs.GeoEleven.ConnectionDifference Specs.GeoEleven.AffineDefs Specs.GeoEleven.TensorFields

noncomputable section

set_option linter.unusedSectionVars false

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem arguments_eta (q : ∀ i : Fin 1 ⊕ Fin 2, TensorSlotValue 1 2 V i) :
    arguments (q (.inl 0)) (q (.inr 0)) (q (.inr 1)) = q := by
  funext i
  rcases i with i | i <;> fin_cases i <;> rfl

private theorem update_covector (l l' : Module.Dual ℝ V) (u v : V) :
    Function.update (arguments l u v) (.inl 0) l' = arguments l' u v := by
  funext i
  rcases i with i | i
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Function.update_self _ _ _
  · exact Function.update_of_ne (Sum.inr_ne_inl) l' (arguments l u v)

private theorem apply_contract [FiniteDimensional ℝ V]
    (T : TensorValue 1 2 V) (l : Module.Dual ℝ V) (u v : V) :
    l (contractValue T u v) = T (arguments l u v) := by
  rw [contractValue, Module.apply_evalEquiv_symm_apply]
  change T (Function.update (arguments 0 u v) (.inl 0) l) = _
  rw [update_covector]

theorem contract_apply : contract_applyType := @apply_contract

private def tensorOfBilinear (B : V →ₗ[ℝ] V →ₗ[ℝ] V) : TensorValue 1 2 V where
  toFun q := (show Module.Dual ℝ V from q (.inl 0)) (B (q (.inr 0)) (q (.inr 1)))
  map_update_add' q i a b := by
    rcases i with i | i
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [Function.update_self, Function.update_of_ne (Sum.inr_ne_inl)]
      exact LinearMap.add_apply (M := V) (M₂ := ℝ) a b _
    · have hi : i = 0 ∨ i = 1 := by omega
      let l : Module.Dual ℝ V := q (.inl 0)
      rcases hi with rfl | rfl <;> simp only [Function.update_self, Function.update_of_ne (Sum.inl_ne_inr),
        Function.update_of_ne (show (Sum.inr (0 : Fin 2) : Fin 1 ⊕ Fin 2) ≠ .inr 1 by simp),
        Function.update_of_ne (show (Sum.inr (1 : Fin 2) : Fin 1 ⊕ Fin 2) ≠ .inr 0 by simp)]
      · change l (B ((a : V) + (b : V)) _) = l (B (a : V) _) + l (B (b : V) _)
        erw [map_add B, LinearMap.add_apply, map_add l]
      · change l (B _ ((a : V) + (b : V))) = l (B _ (a : V)) + l (B _ (b : V))
        erw [map_add (B _), map_add l]
  map_update_smul' q i c a := by
    rcases i with i | i
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [Function.update_self, Function.update_of_ne (Sum.inr_ne_inl)]
      exact LinearMap.smul_apply c (show Module.Dual ℝ V from a) _
    · have hi : i = 0 ∨ i = 1 := by omega
      let l : Module.Dual ℝ V := q (.inl 0)
      rcases hi with rfl | rfl <;> simp only [Function.update_self, Function.update_of_ne (Sum.inl_ne_inr),
        Function.update_of_ne (show (Sum.inr (0 : Fin 2) : Fin 1 ⊕ Fin 2) ≠ .inr 1 by simp),
        Function.update_of_ne (show (Sum.inr (1 : Fin 2) : Fin 1 ⊕ Fin 2) ≠ .inr 0 by simp)]
      · change l (B (c • (a : V)) _) = c • l (B (a : V) _)
        erw [map_smul B, LinearMap.smul_apply, map_smul l]
      · change l (B _ (c • (a : V))) = c • l (B _ (a : V))
        erw [map_smul (B _), map_smul l]

@[simp] private theorem tensorOfBilinear_apply (B : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (l : Module.Dual ℝ V) (u v : V) : tensorOfBilinear B (arguments l u v) = l (B u v) :=
  rfl

private theorem update_first (l : Module.Dual ℝ V) (u v w : V) :
    Function.update (arguments l u v) (.inr 0) w = arguments l w v := by
  funext i
  rcases i with i | i
  · exact Function.update_of_ne Sum.inl_ne_inr w (arguments l u v)
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (by simp : (Sum.inr (1 : Fin 2) : Fin 1 ⊕ Fin 2) ≠ .inr 0) w (arguments l u v)

private theorem update_second (l : Module.Dual ℝ V) (u v w : V) :
    Function.update (arguments l u v) (.inr 1) w = arguments l u w := by
  funext i
  rcases i with i | i
  · exact Function.update_of_ne Sum.inl_ne_inr w (arguments l u v)
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact Function.update_of_ne (by simp : (Sum.inr (0 : Fin 2) : Fin 1 ⊕ Fin 2) ≠ .inr 1) w (arguments l u v)
    · exact Function.update_self _ _ _

private theorem eq_of_dual_eq [FiniteDimensional ℝ V] {u v : V}
    (h : ∀ l : Module.Dual ℝ V, l u = l v) : u = v :=
  (Module.evalEquiv ℝ V).injective (LinearMap.ext h)

private def contractLinear [FiniteDimensional ℝ V] (T : TensorValue 1 2 V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (contractValue T)
    (fun u u' v ↦ eq_of_dual_eq fun l ↦ by
      have h := T.map_update_add (arguments l u v) (.inr 0) u u'
      change T (Function.update (arguments l u v) (.inr 0) (u + u')) = _ at h
      rw [update_first, update_first, update_first] at h
      simpa only [map_add, apply_contract] using h)
    (fun c u v ↦ eq_of_dual_eq fun l ↦ by
      have h := T.map_update_smul (arguments l u v) (.inr 0) c u
      change T (Function.update (arguments l u v) (.inr 0) (c • u)) = _ at h
      rw [update_first, update_first] at h
      simpa only [map_smul, apply_contract] using h)
    (fun u v v' ↦ eq_of_dual_eq fun l ↦ by
      have h := T.map_update_add (arguments l u v) (.inr 1) v v'
      change T (Function.update (arguments l u v) (.inr 1) (v + v')) = _ at h
      rw [update_second, update_second, update_second] at h
      simpa only [map_add, apply_contract] using h)
    (fun c u v ↦ eq_of_dual_eq fun l ↦ by
      have h := T.map_update_smul (arguments l u v) (.inr 1) c v
      change T (Function.update (arguments l u v) (.inr 1) (c • v)) = _ at h
      rw [update_second, update_second] at h
      simpa only [map_smul, apply_contract] using h)

end Algebra

section Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "𝓘E" => 𝓘(ℝ, E)
local notation "W" => SmoothVectorFieldValue (M := M) 𝓘E
local notation "V" => TangentSpace (M := M) 𝓘E
local notation "C" => AffineConnectionValue (M := M) 𝓘E

private abbrev tangentChart (a : M) := trivializationAt E V a

private theorem baseSet_tangentChart (a : M) :
    (tangentChart (E := E) a).baseSet = (chartAt E a).source := rfl

private def evalField (x : M) : W →ₗ[ℝ] V x where
  toFun X := X x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem chartSection_smooth (a : M) (v : E) :
    CMDiff[(tangentChart (E := E) a).baseSet] ∞
      (T% (fun x ↦ (tangentChart (E := E) a).symmₗ ℝ x v)) := by
  let e := tangentChart (E := E) a
  apply (e.contMDiffOn_section_baseSet_iff).2
  refine (contMDiffOn_const (c := v)).congr fun x hx ↦ ?_
  change (e ⟨x, e.symmₗ ℝ x v⟩).2 = v
  exact (congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hx) _).symm.trans (e.linearMapAt_symmₗ hx v)

variable [T2Space M]

/-- A chart-constant field cut off by the bump centered at the point of evaluation. -/
private def chartField {x : M} (ρ : SmoothBumpFunction 𝓘E x) (a : M)
    (hρ : tsupport ρ ⊆ (tangentChart (E := E) a).baseSet) : E →ₗ[ℝ] W where
  toFun v := ⟨fun y ↦ ρ y • (tangentChart (E := E) a).symmₗ ℝ y v,
    (ρ.contMDiff.contMDiffOn).smul_section_of_tsupport (tangentChart (E := E) a).open_baseSet hρ
      (chartSection_smooth a v)⟩
  map_add' u v := by
    ext y
    let k := (tangentChart (E := E) a).symmₗ ℝ y
    change ρ y • k (u + v) = ρ y • k u + ρ y • k v
    rw [map_add, smul_add]
  map_smul' c v := by
    ext y
    let k := (tangentChart (E := E) a).symmₗ ℝ y
    change ρ y • k (c • v) = c • (ρ y • k v)
    rw [map_smul, smul_comm]

private def extendField (x : M) : V x →ₗ[ℝ] W :=
  (chartField (Classical.choice inferInstance : SmoothBumpFunction 𝓘E x) x
    (by rw [baseSet_tangentChart]; exact SmoothBumpFunction.tsupport_subset_chartAt_source _)).comp
    ((tangentChart (E := E) x).linearMapAt ℝ x)

@[simp] private theorem extendField_apply (x : M) (v : V x) : extendField x v x = v := by
  change (Classical.choice inferInstance : SmoothBumpFunction 𝓘E x) x •
    (tangentChart (E := E) x).symmₗ ℝ x ((tangentChart (E := E) x).linearMapAt ℝ x v) = v
  rw [SmoothBumpFunction.eq_one, one_smul,
    (tangentChart (E := E) x).symmₗ_linearMapAt (mem_baseSet_trivializationAt E V x)]

private theorem local_eval {x : M} (L : W →ₗ[ℝ] W)
    (hL : ∀ f X, L (scaleFieldValue f X) = scaleFieldValue f (L X))
    {X Y : W} (h : ∀ᶠ y in 𝓝 x, X y = Y y) : L X x = L Y x := by
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp h
  let f : C^∞⟮𝓘E, M; ℝ⟯ := ⟨ρ, ρ.contMDiff⟩
  have heq : scaleFieldValue f X = scaleFieldValue f Y := by
    ext y
    change ρ y • X y = ρ y • Y y
    by_cases hy : y ∈ tsupport ρ
    · rw [hρ hy]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
  have he := congrArg (fun Z : W ↦ Z x) (congrArg L heq)
  rw [hL, hL] at he
  change ρ x • L X x = ρ x • L Y x at he
  simpa only [ρ.eq_one, one_smul] using he

private theorem pointwise_eval {x : M} (L : W →ₗ[ℝ] W)
    (hL : ∀ f X, L (scaleFieldValue f X) = scaleFieldValue f (L X))
    {X Y : W} (h : X x = Y x) : L X x = L Y x := by
  let e := tangentChart (E := E) x
  let b := Module.finBasis ℝ E
  let ρ : SmoothBumpFunction 𝓘E x := Classical.choice inferInstance
  have hρ : tsupport ρ ⊆ e.baseSet := ρ.tsupport_subset_chartAt_source
  let S (i : Fin (finrank ℝ E)) := chartField ρ x hρ (b i)
  let coord (Z : W) (y : M) := e.linearMapAt ℝ y (Z y)
  let coeff (Z : W) (i : Fin (finrank ℝ E)) : C^∞⟮𝓘E, M; ℝ⟯ := by
    have hcoord : ContMDiffOn 𝓘E 𝓘E ∞ (coord Z) e.baseSet :=
      ((e.contMDiffOn_section_baseSet_iff).mp Z.contMDiff.contMDiffOn).congr fun y hy ↦
        congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hy) (Z y)
    have h : ContMDiff 𝓘E 𝓘(ℝ) ∞ (b.coord i).toContinuousLinearMap :=
      (b.coord i).toContinuousLinearMap.contDiff.contMDiff
    exact ⟨fun y ↦ ρ y • b.coord i (coord Z y),
      ρ.contMDiff_smul (h.comp_contMDiffOn hcoord)⟩
  have expand (Z : W) : ∀ᶠ y in 𝓝 x, Z y = (∑ i, scaleFieldValue (coeff Z i) (S i)) y := by
    filter_upwards [ρ.eventuallyEq_one,
      e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E V x)] with y hy hy'
    change ρ y = (1 : ℝ) at hy
    change Z y = evalField y (∑ i, scaleFieldValue (coeff Z i) (S i))
    rw [map_sum]
    simp only [evalField, LinearMap.coe_mk, AddHom.coe_mk]
    change Z y = ∑ i, (ρ y • b.coord i (coord Z y)) • (ρ y • e.symmₗ ℝ y (b i))
    simp only [hy, one_smul]
    simp_rw [← map_smul, ← map_sum]
    change Z y = e.symmₗ ℝ y (∑ i, (b.repr (coord Z y) i) • b i)
    rw [b.sum_repr, e.symmₗ_linearMapAt hy']
  rw [local_eval L hL (expand X), local_eval L hL (expand Y)]
  change evalField x (L (∑ i, scaleFieldValue (coeff X i) (S i))) =
    evalField x (L (∑ i, scaleFieldValue (coeff Y i) (S i)))
  simp only [map_sum, hL]
  apply Finset.sum_congr rfl
  intro i _
  change (ρ x • b.coord i (coord X x)) • L (S i) x =
    (ρ x • b.coord i (coord Y x)) • L (S i) x
  dsimp only [coord]
  rw [h]

private def diffCov (A B : C) : W →ₗ[ℝ] W →ₗ[ℝ] W := A.cov - B.cov

private theorem diffCov_scale_left (A B : C) (f : C^∞⟮𝓘E, M; ℝ⟯) (X Y : W) :
    diffCov A B (scaleFieldValue f X) Y = scaleFieldValue f (diffCov A B X Y) := by
  change A.cov (scaleFieldValue f X) Y - B.cov (scaleFieldValue f X) Y = _
  rw [A.scale_left, B.scale_left]
  ext x
  exact (smul_sub (f x) (A.cov X Y x) (B.cov X Y x)).symm

private theorem diffCov_scale_right (A B : C) (f : C^∞⟮𝓘E, M; ℝ⟯) (X Y : W) :
    diffCov A B X (scaleFieldValue f Y) = scaleFieldValue f (diffCov A B X Y) := by
  change A.cov X (scaleFieldValue f Y) - B.cov X (scaleFieldValue f Y) = _
  rw [A.leibniz, B.leibniz, add_sub_add_left_eq_sub]
  ext x
  exact (smul_sub (f x) (A.cov X Y x) (B.cov X Y x)).symm

private def diffAt (A B : C) (x : M) : V x →ₗ[ℝ] V x →ₗ[ℝ] V x :=
  LinearMap.mk₂ ℝ (fun u v ↦ diffCov A B (extendField x u) (extendField x v) x)
    (fun u u' v ↦ by simp [map_add, LinearMap.add_apply])
    (fun c u v ↦ by simp [map_smul, LinearMap.smul_apply])
    (fun u v v' ↦ by simp [map_add])
    (fun c u v ↦ by simp [map_smul])

private theorem diffAt_apply (A B : C) (X Y : W) (x : M) :
    diffAt A B x (X x) (Y x) = diffCov A B X Y x := by
  change diffCov A B (extendField x (X x)) (extendField x (Y x)) x = _
  calc
    _ = diffCov A B X (extendField x (Y x)) x :=
      pointwise_eval ((diffCov A B).flip (extendField x (Y x)))
        (fun f U ↦ diffCov_scale_left A B f U _) (extendField_apply x (X x))
    _ = _ := pointwise_eval (diffCov A B X) (diffCov_scale_right A B · X ·)
      (extendField_apply x (Y x))

private theorem chart_tensor_apply (T : TensorFieldValue 1 2 E M) (a x : M)
    (l : Module.Dual ℝ E) (u v : E) :
    tensorInTangentChartValue T a x (arguments l u v) =
      T x (arguments ((tangentChart (E := E) a).linearMapAt ℝ x |>.dualMap l)
        ((tangentChart (E := E) a).symmₗ ℝ x u) ((tangentChart (E := E) a).symmₗ ℝ x v)) := by
  unfold tensorInTangentChartValue
  rw [MultilinearMap.compLinearMap_apply]
  congr 1
  funext i
  rcases i with i | i <;> fin_cases i <;> rfl

private theorem tensor_diff_smooth (A B : C) :
    TensorFieldSmoothValue (fun x ↦ tensorOfBilinear (diffAt A B x)) := by
  intro a q x hx
  have hx' : x ∈ (tangentChart (E := E) a).baseSet := hx
  let e := tangentChart (E := E) a
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp
    (e.open_baseSet.mem_nhds hx')
  let l : Module.Dual ℝ E := q (.inl 0)
  let u : E := q (.inr 0)
  let v : E := q (.inr 1)
  let X := chartField ρ a hρ u
  let Y := chartField ρ a hρ v
  let Z := diffCov A B X Y
  have hcoord : ContMDiffAt 𝓘E 𝓘E ∞ (fun y ↦ e.linearMapAt ℝ y (Z y)) x := by
    apply ((e.contMDiffAt_section_iff hx').mp (Z.contMDiff x)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx'] with y hy
    exact congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hy) (Z y)
  have hl : ContMDiff 𝓘E 𝓘(ℝ) ∞ l.toContinuousLinearMap :=
    l.toContinuousLinearMap.contDiff.contMDiff
  apply ContMDiffAt.contMDiffWithinAt
  refine (hl.contMDiffAt.comp x hcoord).congr_of_eventuallyEq ?_
  filter_upwards [ρ.eventuallyEq_one] with y hy
  change ρ y = (1 : ℝ) at hy
  have hX : X y = e.symmₗ ℝ y u := by
    change ρ y • e.symmₗ ℝ y u = _
    rw [hy, one_smul]
  have hY : Y y = e.symmₗ ℝ y v := by
    change ρ y • e.symmₗ ℝ y v = _
    rw [hy, one_smul]
  have hq : arguments l u v = q := arguments_eta q
  rw [← hq, chart_tensor_apply, tensorOfBilinear_apply, ← hX, ← hY, diffAt_apply]
  rfl

private theorem represented_tensor_unique {A B : C} {T S : TensorFieldValue 1 2 E M}
    (hT : RepresentsDifferenceValue A B T) (hS : RepresentsDifferenceValue A B S) : T = S := by
  funext x
  apply MultilinearMap.ext
  intro q
  let l : Module.Dual ℝ (V x) := q (.inl 0)
  let u : V x := q (.inr 0)
  let v : V x := q (.inr 1)
  let X : W := extendField x u
  let Y : W := extendField x v
  have hq : arguments l (X x) (Y x) = q :=
    (congrArg₂ (arguments l) (extendField_apply x u) (extendField_apply x v)).trans (arguments_eta q)
  rw [← hq, hT X Y, hS X Y]

theorem difference : differenceType := by
  intro E M _ _ _ _ _ _ _ _ A B
  let T : SmoothTensorFieldValue 1 2 E M :=
    ⟨fun x ↦ tensorOfBilinear (diffAt A B x), tensor_diff_smooth A B⟩
  have hT : RepresentsDifferenceValue A B T.val := by
    intro X Y x l
    change tensorOfBilinear (diffAt A B x) (arguments l (X x) (Y x)) = _
    rw [tensorOfBilinear_apply, diffAt_apply]
    rfl
  exact ⟨T, hT, fun S hS ↦ Subtype.ext (represented_tensor_unique hS hT)⟩

private theorem contract_smooth (T : SmoothTensorFieldValue 1 2 E M) (X Y : W) :
    CMDiff ∞ (T% (fun x ↦ contractLinear (T.val x) (X x) (Y x))) := by
  intro a
  let e := tangentChart (E := E) a
  have ha : a ∈ e.baseSet := mem_baseSet_trivializationAt E V a
  apply (e.contMDiffAt_section_iff ha).2
  let coord (Z : W) (x : M) := e.linearMapAt ℝ x (Z x)
  have hc (Z : W) : ContMDiffOn 𝓘E 𝓘E ∞ (coord Z) e.baseSet :=
    ((e.contMDiffOn_section_baseSet_iff).1 Z.contMDiff.contMDiffOn).congr
      (fun y hy ↦ congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hy) (Z y))
  let b := Module.finBasis ℝ E
  let B (x : M) := LinearMap.mk₂ ℝ
    (fun u v ↦ e.linearMapAt ℝ x (contractLinear (T.val x) (e.symmₗ ℝ x u) (e.symmₗ ℝ x v)))
    (fun u u' v ↦ by simp [map_add, LinearMap.add_apply])
    (fun c u v ↦ by simp [map_smul, LinearMap.smul_apply])
    (fun u v v' ↦ by simp [map_add])
    (fun c u v ↦ by simp [map_smul])
  have hexpand (x : M) :
      B x (coord X x) (coord Y x) =
        ∑ i, ∑ j, (b.coord i (coord X x) * b.coord j (coord Y x)) • B x (b i) (b j) := by
    have hr (z : E) : (∑ i, b.coord i z • b i) = z := b.sum_repr z
    calc
      _ = B x (∑ i, b.coord i (coord X x) • b i) (∑ j, b.coord j (coord Y x) • b j) := by
        rw [hr, hr]
      _ = _ := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
  have hb (i j : Fin (finrank ℝ E)) :
      ContMDiffOn 𝓘E 𝓘E ∞ (fun x ↦ B x (b i) (b j)) e.baseSet := by
    have hreconstruct (x : M) : B x (b i) (b j) =
        ∑ k, tensorInTangentChartValue T.val a x (arguments (b.coord k) (b i) (b j)) • b k := by
      refine (b.sum_repr _).symm.trans ?_
      apply Finset.sum_congr rfl
      intro k _
      rw [chart_tensor_apply]
      change b.coord k (e.linearMapAt ℝ x (contractValue (T.val x) _ _)) • b k = _
      rw [← apply_contract]
      rfl
    simp_rw [hreconstruct]
    apply contMDiffOn_finsetSum
    intro k _
    exact (T.property a (arguments (b.coord k) (b i) (b j))).smul contMDiffOn_const
  have hsum : ContMDiffOn 𝓘E 𝓘E ∞ (fun x ↦ B x (coord X x) (coord Y x)) e.baseSet := by
    simp_rw [hexpand]
    apply contMDiffOn_finsetSum
    intro i _
    apply contMDiffOn_finsetSum
    intro j _
    have hl (k : Fin (finrank ℝ E)) :
        ContMDiff 𝓘E 𝓘(ℝ) ∞ (b.coord k).toContinuousLinearMap :=
      (b.coord k).toContinuousLinearMap.contDiff.contMDiff
    exact ((hl i |>.comp_contMDiffOn (hc X)).smul
      (hl j |>.comp_contMDiffOn (hc Y))).smul (hb i j)
  apply (hsum a ha).contMDiffAt (e.open_baseSet.mem_nhds ha) |>.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds ha] with x hx
  change (e ⟨x, contractLinear (T.val x) (X x) (Y x)⟩).2 =
    e.linearMapAt ℝ x (contractLinear (T.val x)
      (e.symmₗ ℝ x (e.linearMapAt ℝ x (X x))) (e.symmₗ ℝ x (e.linearMapAt ℝ x (Y x))))
  rw [e.symmₗ_linearMapAt hx, e.symmₗ_linearMapAt hx]
  exact (congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hx) _).symm

private def contractFields (T : SmoothTensorFieldValue 1 2 E M) : W →ₗ[ℝ] W →ₗ[ℝ] W :=
  LinearMap.mk₂ ℝ
    (fun X Y ↦ ⟨fun x ↦ contractLinear (T.val x) (X x) (Y x), contract_smooth T X Y⟩)
    (fun X X' Y ↦ by
      ext x
      exact LinearMap.congr_fun (map_add (contractLinear (T.val x)) (X x) (X' x)) (Y x))
    (fun c X Y ↦ by
      ext x
      exact LinearMap.congr_fun (map_smul (contractLinear (T.val x)) c (X x)) (Y x))
    (fun X Y Y' ↦ by ext x; exact map_add (contractLinear (T.val x) (X x)) _ _)
    (fun c X Y ↦ by ext x; exact map_smul (contractLinear (T.val x) (X x)) c (Y x))

private def addConnection (B : C) (T : SmoothTensorFieldValue 1 2 E M) : C :=
    { cov := B.cov + contractFields T
      scale_left := by
        intro f X Y
        ext x
        have h := congrArg (fun Z : W ↦ Z x) (B.scale_left f X Y)
        change B.cov (scaleFieldValue f X) Y x +
          contractLinear (T.val x) (f x • X x) (Y x) =
          f x • (B.cov X Y x + contractLinear (T.val x) (X x) (Y x))
        change B.cov (scaleFieldValue f X) Y x = f x • B.cov X Y x at h
        rw [h, map_smul, LinearMap.smul_apply, smul_add]
      leibniz := by
        intro f X Y
        ext x
        have h := congrArg (fun Z : W ↦ Z x) (B.leibniz f X Y)
        change B.cov X (scaleFieldValue f Y) x +
          contractLinear (T.val x) (X x) (f x • Y x) =
          fieldDerivativeValue X f x • Y x +
          f x • (B.cov X Y x + contractLinear (T.val x) (X x) (Y x))
        change B.cov X (scaleFieldValue f Y) x =
          fieldDerivativeValue X f x • Y x + f x • B.cov X Y x at h
        rw [h, map_smul, smul_add, add_assoc] }
theorem add : addType := by
  intro E M _ _ _ _ _ _ _ _ B T
  let A := addConnection B T
  refine ⟨A, fun _ _ _ ↦ rfl, fun A' h ↦ ?_⟩
  have hc : A'.cov = A.cov := by
    apply LinearMap.ext₂
    intro X Y
    ext x
    exact h X Y x
  have extCov (A₁ A₂ : AffineConnectionValue (M := M) 𝓘(ℝ, E))
      (hcov : A₁.cov = A₂.cov) : A₁ = A₂ := by
    cases A₁
    cases A₂
    cases hcov
    rfl
  exact extCov A' A hc

end Manifold

section Naturality

variable {E M F N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

variable (φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)

private abbrev differential (x : M) : TangentSpace (M := M) 𝓘(ℝ, E) x ≃ₗ[ℝ] TangentSpace (M := N) 𝓘(ℝ, F) (φ x) :=
  (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv

private theorem push_at (X : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) (x : M) :
    pushforwardFieldValue φ X (φ x) = differential φ x (X x) := by
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ (φ.symm (φ x)) (X (φ.symm (φ x))) = _
  rw [φ.symm_apply_apply x]
  rfl

private theorem pullback_apply (T : TensorFieldValue 1 2 F N) (x : M)
    (l : Module.Dual ℝ (TangentSpace (M := M) 𝓘(ℝ, E) x)) (u v : TangentSpace (M := M) 𝓘(ℝ, E) x) :
    tensorPullbackValue φ T x (arguments l u v) =
      T (φ x) (arguments ((differential φ x).symm.dualMap l)
        (differential φ x u) (differential φ x v)) := by
  unfold tensorPullbackValue tensorTransportValue
  rw [LinearEquiv.multilinearMapCongrLeft_apply, MultilinearMap.compLinearMap_apply]
  congr 1
  funext i
  rcases i with i | i <;> fin_cases i <;> rfl

private theorem preserves_at
    {A : AffineConnectionValue (M := M) 𝓘(ℝ, E)} {A' : AffineConnectionValue (M := N) 𝓘(ℝ, F)}
    (h : PreservesAffineConnectionValue φ A A')
    (X Y : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) (x : M) :
    differential φ x (A.cov X Y x) =
      A'.cov (pushforwardFieldValue φ X) (pushforwardFieldValue φ Y) (φ x) :=
  (push_at φ (A.cov X Y) x).symm.trans
    (congrArg (fun Z : SmoothVectorFieldValue (M := N) 𝓘(ℝ, F) ↦ Z (φ x)) (h X Y))

theorem difference_natural : difference_naturalType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ A B A' B' T T' hA hB hT hT'
  apply represented_tensor_unique (A := A) (B := B) _ hT
  intro X Y x l
  rw [pullback_apply, ← push_at φ X x, ← push_at φ Y x, hT',
    ← preserves_at φ hA, ← preserves_at φ hB, ← map_sub]
  change l ((differential φ x).symm (differential φ x (_ - _))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem add_natural : add_naturalType := by
  intro E M F N _ _ _ _ _ _ _ _ _ _ _ _ φ A B A' B' T T' hB hT hT' hφ X Y
  apply ContMDiffSection.ext
  intro y
  obtain ⟨x, rfl⟩ := φ.surjective y
  change pushforwardFieldValue φ (A.cov X Y) (φ x) = _
  rw [push_at φ (A.cov X Y) x]
  have h (l : Module.Dual ℝ (TangentSpace (M := N) 𝓘(ℝ, F) (φ x))) :=
    congrArg (fun S : TensorFieldValue 1 2 E M ↦ S x
      (arguments ((differential φ x).dualMap l) (X x) (Y x))) hφ
  have heq :
      A'.cov (pushforwardFieldValue φ X) (pushforwardFieldValue φ Y) (φ x) -
        B'.cov (pushforwardFieldValue φ X) (pushforwardFieldValue φ Y) (φ x) =
      differential φ x (A.cov X Y x - B.cov X Y x) := by
    apply eq_of_dual_eq
    intro l
    have hl := h l
    change tensorPullbackValue φ T' x (arguments ((differential φ x).dualMap l) (X x) (Y x)) =
      T x (arguments ((differential φ x).dualMap l) (X x) (Y x)) at hl
    rw [pullback_apply, ← push_at φ X x, ← push_at φ Y x, hT', hT] at hl
    change l (differential φ x ((differential φ x).symm (_ - _))) =
      l (differential φ x (_ - _)) at hl
    simpa only [LinearEquiv.apply_symm_apply] using hl
  rw [map_sub, preserves_at φ hB] at heq
  exact (sub_left_injective heq).symm

end Naturality

end
end GeoEleven.ConnectionDifference
