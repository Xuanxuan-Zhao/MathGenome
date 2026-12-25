import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Projective
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_02_RightChart
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open MulOpposite
open Module

namespace JointGeometry.RightChart

open Projective

abbrev infinity := @RightChartSpec.infinity
abbrev finitePoint := @RightChartSpec.finitePoint
abbrev idealPoint := @RightChartSpec.idealPoint
abbrev lineClosure := @RightChartSpec.lineClosure
abbrev affineLine := @RightChartSpec.affineLine
abbrev trace := @RightChartSpec.trace
abbrev rightCoordinates := @RightChartSpec.rightCoordinates
abbrev fieldCoordinates := RightChartSpec.fieldCoordinates

private theorem mk_mem {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (L : Submodule K V) (z : V) (hz : z ≠ 0) :
    Projectivization.mk K z hz ∈ pointSet L ↔ z ∈ L := by
  change (Projectivization.mk K z hz).submodule ≤ L ↔ _
  rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

section Chart

variable {K T : Type*} [DivisionRing K] [AddCommGroup T] [Module K T]

private theorem mem_infinity (z : K × T) : z ∈ infinity ↔ z.1 = 0 := Iff.rfl

private theorem mem_trace (L : Submodule K (K × T)) (x : T) :
    x ∈ trace L ↔ (1, x) ∈ L := mk_mem L _ _

theorem infinity_isHyperplane (K T : Type*) [DivisionRing K] [AddCommGroup T]
    [Module K T] : IsHyperplane (infinity : Submodule K (K × T)) := by
  let f := LinearMap.fst K K T
  have hf : Function.Surjective f := fun c => ⟨(c, 0), rfl⟩
  exact (f.quotKerEquivOfSurjective hf).finrank_eq.trans (finrank_self K)

theorem normalize (c : K) (x : T) (hc : c ≠ 0) :
    Projectivization.mk K (c, x) (fun h => hc (congrArg Prod.fst h)) =
      finitePoint (c⁻¹ • x) := by
  change Projectivization.mk K (c, x) _ = Projectivization.mk K ((1 : K), c⁻¹ • x) _
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨c, Prod.ext (mul_one _) ?_⟩
  change c • (c⁻¹ • x) = x
  rw [← mul_smul, mul_inv_cancel₀ hc, one_smul]

theorem finite_chart (K T : Type*) [DivisionRing K] [AddCommGroup T] [Module K T] :
    Function.Injective (finitePoint (K := K) (T := T)) ∧
    Set.range (finitePoint (K := K) (T := T)) = (pointSet (infinity (K := K) (T := T)))ᶜ := by
  constructor
  · intro x y h
    change Projectivization.mk K ((1 : K), x) _ = Projectivization.mk K ((1 : K), y) _ at h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
    have ha₁ : a = 1 := (mul_one a).symm.trans (congrArg Prod.fst ha)
    simpa [ha₁] using (congrArg Prod.snd ha).symm
  · ext p
    constructor
    · rintro ⟨x, rfl⟩
      change ¬ finitePoint x ∈ pointSet (infinity (K := K))
      rw [show finitePoint (K := K) x ∈ pointSet infinity ↔ (1 : K) = 0 from
        (mk_mem _ _ _).trans (mem_infinity _)]
      exact one_ne_zero
    · induction p using Projectivization.ind with
      | h z hz =>
        intro hp
        have h : z.1 ≠ 0 := fun h => hp ((mk_mem _ _ _).mpr ((mem_infinity _).mpr h))
        exact ⟨z.1⁻¹ • z.2, (normalize z.1 z.2 h).symm⟩

private theorem finite_vector_mem (x v : T) : (1, x) ∈ lineClosure (K := K) x v :=
  Submodule.subset_span (by simp)

private theorem ideal_vector_mem (x v : T) : (0, v) ∈ lineClosure (K := K) x v :=
  Submodule.subset_span (by simp)

theorem lineClosure_isLine (x v : T) (hv : v ≠ 0) : IsLine (lineClosure (K := K) x v) := by
  let a : K × T := (1, x)
  let b : K × T := (0, v)
  have ha : a ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have hb : b ≠ 0 := fun h => hv (congrArg Prod.snd h)
  have hd : Disjoint (Submodule.span K {a}) (Submodule.span K {b}) := by
    rw [Submodule.disjoint_def]
    intro z hz₁ hz₂
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hz₂
    have hc : c = 0 := by simpa [a, b] using (congrArg Prod.fst hd).symm
    simp [hc]
  change finrank K (Submodule.span K {a, b}) = 2
  rw [Submodule.span_insert]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {a}) (Submodule.span K {b})
  rw [disjoint_iff.mp hd, finrank_bot, add_zero,
    finrank_span_singleton ha, finrank_span_singleton hb] at h
  exact h

theorem trace_lineClosure (x v : T) :
    trace (lineClosure (K := K) x v) = affineLine (K := K) x v := by
  ext y
  rw [mem_trace]
  change (1, y) ∈ Submodule.span K {((1 : K), x), (0, v)} ↔ _
  rw [Submodule.mem_span_pair]
  change (∃ a b : K, a • ((1 : K), x) + b • ((0 : K), v) = (1, y)) ↔
    ∃ b : K, y = x + b • v
  constructor
  · rintro ⟨a, b, h⟩
    have ha : a = 1 := by simpa using congrArg Prod.fst h
    refine ⟨b, ?_⟩
    simpa [ha] using (congrArg Prod.snd h).symm
  · rintro ⟨b, rfl⟩
    exact ⟨1, b, Prod.ext (by simp) (by simp)⟩

theorem lineClosure_ideal (x v : T) (hv : v ≠ 0) :
    pointSet (lineClosure (K := K) x v) ∩ pointSet infinity = {idealPoint v hv} := by
  ext p
  induction p using Projectivization.ind with
  | h z hz =>
    rw [Set.mem_inter_iff, mk_mem, mk_mem, mem_infinity, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm, hz₁⟩
      obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.mp hm
      have ha : a = 0 := by simpa [hz₁] using congrArg Prod.fst h
      change Projectivization.mk K z hz = Projectivization.mk K ((0 : K), v) _
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨b, by simpa [ha] using h⟩
    · intro h
      have h' : idealPoint (K := K) v hv ∈ pointSet (lineClosure x v) ∩ pointSet infinity :=
        ⟨(mk_mem _ _ _).mpr (ideal_vector_mem x v), (mk_mem _ _ _).mpr rfl⟩
      rw [← h, Set.mem_inter_iff, mk_mem, mk_mem, mem_infinity] at h'
      exact h'

theorem trace_empty (L : Submodule K (K × T)) : trace L = ∅ ↔ L ≤ infinity := by
  constructor
  · intro h z hz
    by_contra hzi
    have hc : z.1 ≠ 0 := fun h => hzi ((mem_infinity _).mpr h)
    have hm := L.smul_mem z.1⁻¹ hz
    have he : z.1⁻¹ • z = ((1 : K), z.1⁻¹ • z.2) :=
      Prod.ext (inv_mul_cancel₀ hc) rfl
    rw [he] at hm
    have : z.1⁻¹ • z.2 ∈ trace L := (mem_trace _ _).mpr hm
    simp [h] at this
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact one_ne_zero ((mem_infinity _).mp (h ((mem_trace _ _).mp hx)))

theorem line_meeting_chart (L : Submodule K (K × T)) (hL : IsLine L) :
    ¬ L ≤ infinity ↔ ∃ x v : T, v ≠ 0 ∧ L = lineClosure x v := by
  constructor
  · intro h
    have hne : trace L ≠ ∅ := fun he => h ((trace_empty L).mp he)
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hx' := (mem_trace L x).mp hx
    let U := Submodule.span K {((1 : K), x)}
    have hU : U ≤ L := by
      simpa [U, Submodule.span_singleton_le_iff_mem] using hx'
    have hrank : finrank K U = 1 :=
      finrank_span_singleton (fun hz => one_ne_zero (congrArg Prod.fst hz))
    have hLU : ¬ L ≤ U := by
      intro h'
      have he := le_antisymm hU h'
      change finrank K L = 2 at hL
      rw [he, hL] at hrank
      contradiction
    change ¬ ∀ ⦃z⦄, z ∈ L → z ∈ U at hLU
    push Not at hLU
    obtain ⟨z, hz, hzU⟩ := hLU
    let v := z.2 - z.1 • x
    have he : (0, v) = z - z.1 • ((1 : K), x) := Prod.ext (by simp) rfl
    have hvL : (0, v) ∈ L := he.symm ▸ L.sub_mem hz (L.smul_mem _ hx')
    have hv : v ≠ 0 := by
      intro hv₀
      apply hzU
      apply Submodule.mem_span_singleton.mpr
      exact ⟨z.1, (sub_eq_zero.mp (he.symm.trans (by simp [hv₀]))).symm⟩
    have hle : lineClosure (K := K) x v ≤ L := by
      apply Submodule.span_le.mpr
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hx', hvL⟩
    change finrank K L = 2 at hL
    let _ : FiniteDimensional K L := Module.finite_of_finrank_eq_succ hL
    exact ⟨x, v, hv, (Submodule.eq_of_le_of_finrank_le hle
      (le_of_eq (hL.trans (lineClosure_isLine (K := K) x v hv).symm))).symm⟩
  · rintro ⟨x, v, _, rfl⟩ h
    exact one_ne_zero ((mem_infinity _).mp (h (finite_vector_mem x v)))

theorem ideal_direction (v w : T) (hv : v ≠ 0) (hw : w ≠ 0) :
    idealPoint (K := K) v hv = idealPoint w hw ↔ Submodule.span K {v} = Submodule.span K {w} := by
  change Projectivization.mk K ((0 : K), v) _ = Projectivization.mk K ((0 : K), w) _ ↔ _
  rw [Projectivization.mk_eq_mk_iff, eq_comm (a := Submodule.span K {v}),
    Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨a, h⟩
    exact ⟨a, congrArg Prod.snd h⟩
  · rintro ⟨a, h⟩
    exact ⟨a, Prod.ext (by simp) h⟩

theorem ideal_exhaustion (p : Projectivization K (K × T)) :
    p ∈ pointSet infinity ↔ ∃ (v : T) (hv : v ≠ 0), p = idealPoint v hv := by
  induction p using Projectivization.ind with
  | h z hz =>
    rcases z with ⟨c, v⟩
    rw [mk_mem, mem_infinity]
    constructor
    · intro h
      change c = 0 at h
      subst c
      exact ⟨v, fun h => hz (by simp [h]), rfl⟩
    · rintro ⟨w, hw, h⟩
      exact (mem_infinity _).mp ((mk_mem _ _ _).mp
        (h ▸ (show idealPoint (K := K) w hw ∈ pointSet infinity from (mk_mem _ _ _).mpr rfl)))

theorem closure_unique (x v : T) (hv : v ≠ 0) :
    ∃! L : Submodule K (K × T), IsLine L ∧ trace L = affineLine (K := K) x v := by
  refine ⟨lineClosure x v, ⟨lineClosure_isLine x v hv, trace_lineClosure x v⟩, ?_⟩
  rintro L ⟨hL, htrace⟩
  have hx : (1, x) ∈ L := (mem_trace _ _).mp (htrace ▸ (show x ∈ affineLine (K := K) x v from
    ⟨0, by simp⟩))
  have hxv : (1, x + v) ∈ L := (mem_trace _ _).mp (htrace ▸
    (show x + v ∈ affineLine (K := K) x v from ⟨1, by simp⟩))
  have hvL : (0, v) ∈ L := by
    convert L.sub_mem hxv hx using 1
    exact Prod.ext (by simp) (by simp)
  have hle : lineClosure x v ≤ L := by
    apply Submodule.span_le.mpr
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hx, hvL⟩
  change finrank K L = 2 at hL
  let _ : FiniteDimensional K L := Module.finite_of_finrank_eq_succ hL
  exact (Submodule.eq_of_le_of_finrank_le hle
    (le_of_eq (hL.trans (lineClosure_isLine (K := K) x v hv).symm))).symm

end Chart

private theorem map_mem_pointSet {K R V W : Type*} [DivisionRing K] [DivisionRing R]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module R W]
    {σ : K →+* R} [RingHomSurjective σ] (e : V →ₛₗ[σ] W) (he : Function.Injective e)
    (L : Submodule K V) (p : Projectivization K V) :
    Projectivization.map e he p ∈ pointSet (L.map e) ↔ p ∈ pointSet L := by
  induction p using Projectivization.ind with
  | h z hz =>
    rw [Projectivization.map_mk, mk_mem, mk_mem, Submodule.mem_map]
    exact ⟨fun ⟨w, hw, h⟩ => he h ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem coordinate_incidence {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (L : Submodule K V) :
    (IsLine (L.map e.toLinearMap) ↔ IsLine L) ∧
    ∀ p, projectivity e p ∈ pointSet (L.map e.toLinearMap) ↔ p ∈ pointSet L := by
  refine ⟨?_, map_mem_pointSet e.toLinearMap e.injective L⟩
  change finrank K (L.map e.toLinearMap) = 2 ↔ finrank K L = 2
  rw [LinearEquiv.finrank_map_eq]

theorem hyperplane_coordinates (F : Type*) [Field F] (n : ℕ)
    (H : Submodule F (Fin (n + 1) → F)) (hH : IsHyperplane H) :
    ∃ e : (Fin (n + 1) → F) ≃ₗ[F] (F × (Fin n → F)), H.map e.toLinearMap = infinity := by
  obtain ⟨U, hU⟩ := H.exists_isCompl
  change finrank F ((Fin (n + 1) → F) ⧸ H) = 1 at hH
  have hUrank : finrank F U = finrank F F :=
    ((H.quotientEquivOfIsCompl U hU).finrank_eq.symm.trans hH).trans (finrank_self F).symm
  have hHrank : finrank F H = finrank F (Fin n → F) := by
    have hrank := H.finrank_quotient_add_finrank
    rw [hH, finrank_fin_fun] at hrank
    rw [finrank_fin_fun]
    omega
  let a := LinearEquiv.ofFinrankEq _ _ hUrank
  let b := LinearEquiv.ofFinrankEq _ _ hHrank
  let e := (U.prodEquivOfIsCompl H hU.symm).symm.trans (a.prodCongr b)
  have he (z : Fin (n + 1) → F) : (e z).1 = 0 ↔ z ∈ H := by
    change a (((U.prodEquivOfIsCompl H hU.symm).symm z).1) = 0 ↔ _
    rw [map_eq_zero_iff a a.injective, Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero]
  refine ⟨e, ?_⟩
  ext z
  rw [Submodule.mem_map, mem_infinity]
  constructor
  · rintro ⟨w, hw, heq⟩
    change e w = z at heq
    exact heq ▸ (he w).mpr hw
  · intro hz
    exact ⟨e.symm z, (he _).mp (by simpa using hz), e.apply_symm_apply z⟩

theorem right_normalize {D T : Type*} [DivisionRing D] [AddCommGroup T]
    [Module Dᵐᵒᵖ T] (c : D) (x : T) (hc : c ≠ 0) :
    Projectivization.mk Dᵐᵒᵖ (c, x) (fun h => hc (congrArg Prod.fst h)) =
      Projectivization.mk Dᵐᵒᵖ (1, rightSMul x c⁻¹)
        (fun h => one_ne_zero (congrArg Prod.fst h)) := by
  rw [right_mk_eq_mk_iff]
  refine ⟨c, hc, Prod.ext (one_mul c) ?_⟩
  change op c • (op c⁻¹ • x) = x
  rw [← mul_smul, ← op_mul, inv_mul_cancel₀ hc, op_one, one_smul]

theorem right_trace {D T : Type*} [DivisionRing D] [AddCommGroup T]
    [Module Dᵐᵒᵖ T] (x v : T) :
    trace (lineClosure (K := Dᵐᵒᵖ) x v) = {y | ∃ a : D, y = x + rightSMul v a} := by
  rw [trace_lineClosure]
  ext y
  exact ⟨fun ⟨a, h⟩ => ⟨unop a, h⟩, fun ⟨a, h⟩ => ⟨op a, h⟩⟩

theorem right_compatibility : RightChartSpec.rightCompatibility := by
  intro D T _ _ _
  let e := rightCoordinates (D := D) (T := T)
  refine ⟨projectivity_bijective e, ?_, ?_, fun _ => rfl, fun _ _ => rfl⟩
  · ext z
    rw [Submodule.mem_map, mem_infinity]
    constructor
    · rintro ⟨w, hw, h⟩
      have hw₁ : w.1 = 0 := hw
      change e w = z at h
      exact h ▸ congrArg op hw₁
    · intro hz
      exact ⟨(unop z.1, z.2), congrArg unop hz, rfl⟩
  · intro x v
    change (Submodule.span Dᵐᵒᵖ {((1 : D), x), (0, v)}).map e.toLinearMap =
      Submodule.span Dᵐᵒᵖ {((1 : Dᵐᵒᵖ), x), (0, v)}
    rw [Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
    rfl

section Field

local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).toRingHom
      (RingEquiv.toOpposite F).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite F)

local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).symm.toRingHom
      (RingEquiv.toOpposite F).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite F)

theorem field_compatibility : RightChartSpec.fieldCompatibility := by
  intro F ι _
  dsimp only
  let e := fieldCoordinates F ι
  let f := Projectivization.map e.toLinearMap e.injective
  have hbij : Function.Bijective f := by
    refine ⟨Projectivization.map_injective _ e.injective, ?_⟩
    intro p
    induction p using Projectivization.ind with
    | h z hz =>
      obtain ⟨w, rfl⟩ := e.surjective z
      refine ⟨Projectivization.mk F w (fun h => hz (h.symm ▸ e.map_zero)), rfl⟩
  refine ⟨hbij, ?_, ?_, fun _ => rfl, fun _ _ => rfl,
    fun L => map_mem_pointSet e.toLinearMap e.injective L⟩
  · ext z
    rw [Submodule.mem_map, mem_infinity]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change op w.1 = 0
      exact congrArg op ((mem_infinity _).mp hw)
    · intro hz
      refine ⟨(unop z.1, z.2), ?_, rfl⟩
      exact (mem_infinity _).mpr (congrArg unop hz)
  · intro x v
    change (Submodule.span F {((1 : F), x), (0, v)}).map e.toLinearMap =
      Submodule.span Fᵐᵒᵖ {((1 : Fᵐᵒᵖ), x), (0, v)}
    rw [Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
    rfl

end Field
end JointGeometry.RightChart
