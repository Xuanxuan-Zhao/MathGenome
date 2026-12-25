import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C03_05
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace JointGeometry.ConicProjection

open ConicProjectionSpec Projective Quadrics
open scoped LinearAlgebra.Projectivization
open Module

section

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "V" => ι → K
local notation "⟪" x "⟫" => Submodule.span K {x}
local notation "pt" => Projectivization.mk K

omit [DecidableEq ι] in
private theorem join_isLine {p w : V} (hp : p ≠ 0) (hw : w ∉ ⟪p⟫) :
    IsLine (⟪p⟫ ⊔ ⟪w⟫) := by
  have hw0 : w ≠ 0 := fun e => hw (e ▸ (⟪p⟫).zero_mem)
  have hne : pt p hp ≠ pt w hw0 := by
    intro e
    have h := congrArg Projectivization.submodule e
    rw [Projectivization.submodule_mk, Projectivization.submodule_mk] at h
    exact hw (h.symm ▸ Submodule.mem_span_singleton_self w)
  simpa only [Projectivization.submodule_mk] using (line_through_points _ _ hne).1

omit [DecidableEq ι] in
private theorem eq_join_of_mem {P : Projectivization K V} (L : Pencil P)
    {w : V} (hwL : w ∈ L.val) (hw : w ∉ P.submodule) :
    P.submodule ⊔ ⟪w⟫ = L.val := by
  have he : ⟪P.rep⟫ = P.submodule := by rw [← Projectivization.submodule_mk P.rep P.rep_nonzero, P.mk_rep]
  have h := join_isLine P.rep_nonzero (show w ∉ ⟪P.rep⟫ by rwa [he])
  rw [he] at h
  exact Submodule.eq_of_le_of_finrank_eq
    (sup_le L.property.2 ((Submodule.span_singleton_le_iff_mem _ _).mpr hwL))
    (h.trans L.property.1.symm)

private theorem line_tangent (h2 : (2 : K) ≠ 0) (hd : Fintype.card ι = 3)
    (H : HomogeneousQuadric K ι) (hH : IsNonsingular H) {p : V} (hp : p ≠ 0) :
    IsLine (tangentSpace H p) := by
  have hn := (polar_differential h2 hd.ge H hH p hp).1
  have h := (linearTerm H p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hn),
    finrank_top, finrank_self, Module.finrank_fintype_fun_eq_card, hd] at h
  change finrank K (LinearMap.ker (linearTerm H p)) = 2
  omega

private theorem join_eq_tangent_iff (h2 : (2 : K) ≠ 0) (hd : Fintype.card ι = 3)
    (H : HomogeneousQuadric K ι) (hH : IsNonsingular H) {p w : V}
    (hp : p ≠ 0) (hq : homogeneousEval H p = 0) (hw : w ∉ ⟪p⟫) :
    ⟪p⟫ ⊔ ⟪w⟫ = tangentSpace H p ↔ linearTerm H p w = 0 := by
  constructor
  · intro h
    have : w ∈ tangentSpace H p := h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    exact this
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq _ ((join_isLine hp hw).trans
      (line_tangent h2 hd H hH hp).symm)
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
    change linearTerm H p p = 0
    rw [linearTerm_apply]
    change 2 * homogeneousEval H p = 0
    rw [hq, mul_zero]

private theorem residualCoefficients (h2 : (2 : K) ≠ 0) (hd : Fintype.card ι = 3)
    (H : HomogeneousQuadric K ι) (hH : IsNonsingular H) {p w : V}
    (hp : p ≠ 0) (hq : homogeneousEval H p = 0) (hw : w ∉ ⟪p⟫) :
    linearTerm H p w ≠ 0 ∨ homogeneousEval H w ≠ 0 := by
  by_contra! hz
  have hw0 : w ≠ 0 := fun e => hw (e ▸ (⟪p⟫).zero_mem)
  have hne : pt p hp ≠ pt w hw0 := by
    intro e
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp e.symm
    exact hw (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)
  have hp' : p ∉ ⟪w⟫ := by
    intro hm
    exact hne ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      (Submodule.mem_span_singleton.mp hm))
  have hs : linearTerm H w p = 0 := by
    rw [linearTerm_apply, pairing_comm, ← linearTerm_apply]
    exact hz.1
  have h₁ := (join_eq_tangent_iff h2 hd H hH hp hq hw).mpr hz.1
  have h₂ := (join_eq_tangent_iff h2 hd H hH hw0 hz.2 hp').mpr hs
  have e₁ := (polar_tangent h2 hd.ge H hH p hp hq).1
  have e₂ := (polar_tangent h2 hd.ge H hH w hw0 hz.2).1
  apply hne ((polar_bijection h2 hd.ge H hH).1 _)
  rw [e₁, e₂, ← h₁, ← h₂, sup_comm]

omit [DecidableEq ι] in
private theorem restrict_eval (H : HomogeneousQuadric K ι) {p w : V}
    (hq : homogeneousEval H p = 0) (s t : K) :
    homogeneousEval H (s • p + t • w) =
      t * (s * linearTerm H p w + t * homogeneousEval H w) := by
  have hlin : linearTerm H (s • p) w = s * linearTerm H p w := by
    simp only [linearTerm_apply, QuadricsSpec.pairing, smul_dotProduct, smul_eq_mul]
    ring
  rw [linearTerm_expansion, homogeneousEval_smul, hq, hlin]
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem smul_coefficient_zero {p w : V} (hw : w ∉ ⟪p⟫)
    {a b : K} (h : b • p + a • w ∈ ⟪p⟫) : a = 0 := by
  by_contra hn
  apply hw ((Submodule.smul_mem_iff _ hn).mp _)
  simpa using (⟪p⟫).sub_mem h ((⟪p⟫).smul_mem b (Submodule.mem_span_singleton_self p))

private theorem line_residual (h2 : (2 : K) ≠ 0) (hd : Fintype.card ι = 3)
    (H : HomogeneousQuadric K ι) (hH : IsNonsingular H) {p w : V} (hp : p ≠ 0)
    (hq : homogeneousEval H p = 0) (hw : w ∉ ⟪p⟫) :
    let r := linearTerm H p w • w - homogeneousEval H w • p
    ∃ hr : r ≠ 0,
      pointSet (⟪p⟫ ⊔ ⟪w⟫) ∩ zeroLocus H = {pt p hp, pt r hr} ∧
      (pt r hr = pt p hp ↔ ⟪p⟫ ⊔ ⟪w⟫ = tangentSpace H p) := by
  let a := linearTerm H p w
  let b := homogeneousEval H w
  let r := a • w - b • p
  change ∃ hr : r ≠ 0, _
  have hform : r = (-b) • p + a • w := by simp [r, sub_eq_add_neg, add_comm]
  have hcoeff : a ≠ 0 ∨ b ≠ 0 := residualCoefficients h2 hd H hH hp hq hw
  have hr : r ≠ 0 := by
    intro hz
    have ha : a = 0 := smul_coefficient_zero hw
      (show (-b) • p + a • w ∈ ⟪p⟫ by rw [← hform, hz]; exact (⟪p⟫).zero_mem)
    have hb := hcoeff.resolve_left (not_not_intro ha)
    exact (smul_ne_zero (neg_ne_zero.mpr hb) hp) (by simpa [hform, ha] using hz)
  refine ⟨hr, ?_, ?_⟩
  · ext X
    induction X using Projectivization.ind with
    | h x hx =>
      rw [Set.mem_inter_iff, mem_pointSet_mk, mem_zeroLocus_mk, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hm, hqx⟩
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hm
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [restrict_eval H hq] at hqx
        rcases mul_eq_zero.mp hqx with ht | he
        · left
          exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨s, by simp [ht]⟩
        · by_cases ha : a = 0
          · have hb := hcoeff.resolve_left (not_not_intro ha)
            have ht : t = 0 := by
              change s * a + t * b = 0 at he
              simpa [ha, hb] using he
            left
            exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨s, by simp [ht]⟩
          · right
            change s * a + t * b = 0 at he
            apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
            refine ⟨t / a, ?_⟩
            change (t / a) • r = _
            have hs : t / a * (-b) = s := by
              rw [div_mul_eq_mul_div, div_eq_iff ha]
              linear_combination -he
            rw [hform, smul_add, smul_smul, smul_smul, hs, div_mul_cancel₀ _ ha]
      · rintro (e | e)
        · rw [← mem_pointSet_mk _ _ hx, ← mem_zeroLocus_mk H _ hx, e,
            mem_pointSet_mk, mem_zeroLocus_mk]
          exact ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self p), hq⟩
        · rw [← mem_pointSet_mk _ _ hx, ← mem_zeroLocus_mk H _ hx, e,
            mem_pointSet_mk, mem_zeroLocus_mk]
          change r ∈ _ ∧ homogeneousEval H r = 0
          rw [hform]
          refine ⟨Submodule.mem_sup.mpr ⟨_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p),
            _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w), rfl⟩, ?_⟩
          rw [restrict_eval H hq]
          change a * ((-b) * a + a * b) = 0
          ring
  · rw [join_eq_tangent_iff h2 hd H hH hp hq hw]
    change pt r hr = pt p hp ↔ a = 0
    rw [Projectivization.mk_eq_mk_iff', ← Submodule.mem_span_singleton]
    constructor
    · exact fun h => smul_coefficient_zero hw (hform ▸ h)
    · intro ha
      exact Submodule.mem_span_singleton.mpr ⟨-b, by simp [hform, ha]⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem coe_not_mem_base {P : Projectivization K V} {W : Submodule K V}
    (hW : IsCompl P.submodule W) {w : W} (hw : w ≠ 0) :
    (w : V) ∉ P.submodule := by
  intro hm
  exact hw (Subtype.ext (Submodule.disjoint_def.mp hW.disjoint _ hm w.property))

omit [DecidableEq ι] in
private def pencilJoin {P : Projectivization K V} {W : Submodule K V}
    (hW : IsCompl P.submodule W) (q : Projectivization K W) : Pencil P :=
  ⟨P.submodule ⊔ q.submodule.map W.subtype, by
    constructor
    · induction q using Projectivization.ind with
      | h w hw =>
        rw [Projectivization.submodule_mk, Submodule.map_span, Set.image_singleton]
        have hP : ⟪P.rep⟫ = P.submodule := by
          rw [← Projectivization.submodule_mk P.rep P.rep_nonzero, P.mk_rep]
        rw [← hP]
        exact join_isLine P.rep_nonzero (hP ▸ coe_not_mem_base hW hw)
    · change P.submodule ≤ P.submodule ⊔ q.submodule.map W.subtype
      exact le_sup_left⟩

omit [DecidableEq ι] in
private theorem pencilJoin_mk {P : Projectivization K V} {W : Submodule K V}
    (hW : IsCompl P.submodule W) (w : W) (hw : w ≠ 0) :
    (pencilJoin hW (pt w hw)).val = P.submodule ⊔ ⟪(w : V)⟫ := by
  change P.submodule ⊔ (pt w hw).submodule.map W.subtype = _
  rw [Projectivization.submodule_mk, Submodule.map_span, Set.image_singleton]
  rfl

omit [DecidableEq ι] in
private theorem pencilJoin_bijective {P : Projectivization K V} {W : Submodule K V}
    (hW : IsCompl P.submodule W) : Function.Bijective (pencilJoin hW) := by
  constructor
  · intro q q'
    induction q using Projectivization.ind with
    | h w hw =>
      induction q' using Projectivization.ind with
      | h w' hw' =>
        intro he
        have he' := congrArg Subtype.val he
        rw [pencilJoin_mk, pencilJoin_mk] at he'
        have hm : (w : V) ∈ P.submodule ⊔ ⟪(w' : V)⟫ :=
          he' ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self (w : V))
        obtain ⟨y, hy, z, hz, hsum⟩ := Submodule.mem_sup.mp hm
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have hyW : y ∈ W := by
          rw [eq_sub_of_add_eq hsum]
          exact W.sub_mem w.property (W.smul_mem t w'.property)
        have hy0 := Submodule.disjoint_def.mp hW.disjoint _ hy hyW
        rw [hy0, zero_add] at hsum
        exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨t, Subtype.ext hsum⟩
  · intro L
    have hn : ¬ L.val ≤ P.submodule := by
      intro h
      have hb := Submodule.finrank_mono h
      rw [Projectivization.finrank_submodule] at hb
      have hL : finrank K L.val = 2 := L.property.1
      omega
    obtain ⟨x, hxL, hxP⟩ : ∃ x ∈ L.val, x ∉ P.submodule := by
      by_contra! hh
      exact hn hh
    have hx : x ∈ P.submodule ⊔ W := by rw [hW.codisjoint.eq_top]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    let w : W := ⟨z, hz⟩
    have hw : w ≠ 0 := by
      intro e
      have hz0 : z = 0 := congrArg Subtype.val e
      exact hxP (by simpa [hz0] using hy)
    have hwL : (w : V) ∈ L.val := by
      have hm := L.val.sub_mem hxL (L.property.2 hy)
      simpa [w, add_comm y z] using hm
    refine ⟨pt w hw, Subtype.ext ?_⟩
    rw [pencilJoin_mk]
    exact eq_join_of_mem L hwL (coe_not_mem_base hW hw)

private theorem insert_singleton_injective {α : Type*} {p x y : α}
    (h : ({p, x} : Set α) = {p, y}) : x = y := by
  have hx : x ∈ ({p, y} : Set α) := h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton x)
  have hy : y ∈ ({p, x} : Set α) := h.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton y)
  rcases Set.mem_insert_iff.mp hx with hxp | hxy
  · rcases Set.mem_insert_iff.mp hy with hyp | hyx
    · exact hxp.trans hyp.symm
    · exact (Set.mem_singleton_iff.mp hyx).symm
  · exact Set.mem_singleton_iff.mp hxy

end

theorem projection : ConicProjectionSpec.projection := by
  intro K ι _ _ _ h2 hd H hH p hp hq
  let P := Projectivization.mk K p hp
  change ∃ R : Pencil P ≃ ↥(zeroLocus H), _
  have hspan : P.submodule = Submodule.span K {p} := Projectivization.submodule_mk p hp
  have hres (L : Pencil P) : ∃ S : zeroLocus H,
      pointSet L.val ∩ zeroLocus H = {P, S.val} ∧
        (S.val = P ↔ L.val = tangentSpace H p) := by
    obtain ⟨W, hW⟩ := P.submodule.exists_isCompl
    obtain ⟨q, hqL⟩ := (pencilJoin_bijective hW).2 L
    induction q using Projectivization.ind with
    | h w hw =>
      have hw' : (w : ι → K) ∉ Submodule.span K {p} := hspan ▸ coe_not_mem_base hW hw
      obtain ⟨hr, hset, htangent⟩ := line_residual h2 hd H hH hp hq hw'
      have he := congrArg Subtype.val hqL
      rw [pencilJoin_mk, hspan] at he
      have hm : Projectivization.mk K _ hr ∈ pointSet L.val ∩ zeroLocus H := by
        rw [← he, hset]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      refine ⟨⟨Projectivization.mk K _ hr, hm.2⟩, ?_, ?_⟩
      · change pointSet L.val ∩ zeroLocus H = {P, Projectivization.mk K _ hr}
        simpa only [he] using hset
      · change Projectivization.mk K _ hr = P ↔ L.val = tangentSpace H p
        simpa only [he] using htangent
  classical
  let f : Pencil P → zeroLocus H := fun L => (hres L).choose
  have hf (L : Pencil P) : pointSet L.val ∩ zeroLocus H = {P, (f L).val} ∧
      ((f L).val = P ↔ L.val = tangentSpace H p) :=
    (hres L).choose_spec
  have hfL (L : Pencil P) : (f L).val ∈ pointSet L.val := by
    have hm : (f L).val ∈ pointSet L.val ∩ zeroLocus H := by
      rw [(hf L).1]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact hm.1
  have hinj : Function.Injective f := by
    intro L M e
    have e' := congrArg Subtype.val e
    apply Subtype.ext
    by_cases he : (f L).val = P
    · exact ((hf L).2.mp he).trans ((hf M).2.mp (e'.symm.trans he)).symm
    · obtain ⟨_, _, huniq⟩ := (line_through_points P (f L).val (Ne.symm he)).2
      exact (huniq L.val ⟨L.property.1, L.property.2, hfL L⟩).trans
        (huniq M.val ⟨M.property.1, M.property.2, e'.symm ▸ hfL M⟩).symm
  have hsurj : Function.Surjective f := by
    intro S
    by_cases he : S.val = P
    · let L : Pencil P := ⟨tangentSpace H p, line_tangent h2 hd H hH hp,
          (polar_tangent h2 hd.ge H hH p hp hq).2⟩
      exact ⟨L, Subtype.ext (((hf L).2.mpr rfl).trans he.symm)⟩
    · let L : Pencil P := ⟨P.submodule ⊔ S.val.submodule,
          (line_through_points P S.val (Ne.symm he)).1,
          (show P.submodule ≤ P.submodule ⊔ S.val.submodule from le_sup_left)⟩
      have hm : S.val ∈ pointSet L.val ∩ zeroLocus H :=
        ⟨(show S.val.submodule ≤ P.submodule ⊔ S.val.submodule from le_sup_right), S.property⟩
      rw [(hf L).1] at hm
      exact ⟨L, Subtype.ext (Set.mem_singleton_iff.mp
        ((Set.mem_insert_iff.mp hm).resolve_left he)).symm⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf, ?_⟩
  intro W hW
  have hdim := Submodule.finrank_add_eq_of_isCompl hW
  rw [Projectivization.finrank_submodule, Module.finrank_fintype_fun_eq_card, hd] at hdim
  refine ⟨by omega, Equiv.ofBijective (pencilJoin hW) (pencilJoin_bijective hW), ?_⟩
  intro w hw
  let L := pencilJoin hW (Projectivization.mk K w hw)
  change L.val = _ ∧ ∃ hr : _ ≠ 0, (f L).val = Projectivization.mk K _ hr
  have he := pencilJoin_mk hW w hw
  refine ⟨he, ?_⟩
  have hw' : (w : ι → K) ∉ Submodule.span K {p} := hspan ▸ coe_not_mem_base hW hw
  obtain ⟨hr, hset, _⟩ := line_residual h2 hd H hH hp hq hw'
  refine ⟨hr, insert_singleton_injective ((hf L).1.symm.trans ?_)⟩
  rw [he, hspan]
  exact hset

end JointGeometry.ConicProjection
