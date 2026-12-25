import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Curve
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C04_02
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Connected.Clopen
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Tactic.Linarith

namespace GeometryFix

open Cardinal Set
universe u

/-- Select distinct points in a family of sets as large as the index type. -/
private theorem distinctChoices {ι F : Type u} (S : ι → Set F)
    (hS : ∀ i, #ι ≤ #(S i)) : ∃ f : ι → F, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  obtain ⟨ord, hw, he⟩ := exists_ord_eq_type_lt ι
  have step (i : ι) (g : ∀ j : ι, j < i → F) :
      ∃ x ∈ S i, x ∉ range (fun j : Iio i => g j j.property) := by
    apply Set.not_subset.mp
    intro h
    exact (mk_Iio_lt i he).not_ge
      ((hS i).trans ((mk_le_mk_of_subset h).trans mk_range_le))
  let next (i : ι) (g : ∀ j : ι, j < i → F) := (step i g).choose
  let f : ι → F := wellFounded_lt.fix (C := fun _ : ι => F) next
  have hf (i : ι) : f i ∈ S i ∧ f i ∉ range (fun j : Iio i => f j) := by
    have hfix : f i = next i (fun j _ => f j) := WellFounded.fix_eq _ _ _
    rw [hfix]
    exact (step i (fun j _ => f j)).choose_spec
  refine ⟨f, ?_, fun i => (hf i).1⟩
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact ((hf j).2 ⟨⟨i, h⟩, hij⟩).elim
  · exact h
  · exact ((hf i).2 ⟨⟨j, h⟩, hij.symm⟩).elim

/-- Every nonempty open interval contains a copy of the entire ordered field. -/
private theorem field_le_interval {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {a b : F} (hab : a < b) : #F ≤ #(Ioo a b) := by
  let e := orderIsoIooNegOneOne F
  let r := (b - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let f : F → Ioo a b := fun x => ⟨(a + b) / 2 + r * (e x).val, by
    have hl := mul_lt_mul_of_pos_left (e x).property.1 hr
    have hu := mul_lt_mul_of_pos_left (e x).property.2 hr
    have he : 2 * r = b - a := by dsimp [r]; linarith
    constructor <;> linarith⟩
  apply mk_le_of_injective (f := f)
  intro x y h
  apply e.injective
  apply Subtype.ext
  exact mul_left_cancel₀ hr.ne' (add_left_cancel (congrArg Subtype.val h))

/-- Two complementary sets both meet every open interval, also over
non-Archimedean ordered fields. -/
theorem splitIntervals (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∃ T : Set F, ∀ a b : F, a < b →
      (∃ x ∈ Set.Ioo a b, x ∈ T) ∧ (∃ x ∈ Set.Ioo a b, x ∉ T) := by
  classical
  let S : F × F × F → Set F := fun p =>
    if p.1 < p.2.1 then Ioo p.1 p.2.1 else univ
  let : Infinite F := Infinite.of_injective (fun n : ℕ => (n : F)) Nat.cast_injective
  have hc : #(F × F × F) = #F := by
    simp only [mk_prod, lift_id, mul_eq_self (aleph0_le_mk F)]
  have hs (p : F × F × F) : #(F × F × F) ≤ #(S p) := by
    rw [hc]
    unfold S
    split
    · exact field_le_interval ‹_›
    · rw [mk_univ]
  obtain ⟨f, hinj, hm⟩ := distinctChoices S hs
  refine ⟨range (fun p : F × F => f (p.1, p.2, 0)), fun a b hab => ?_⟩
  have mem (c : F) : f (a, b, c) ∈ Ioo a b := by simpa [S, hab] using hm (a, b, c)
  refine ⟨⟨_, mem 0, ⟨(a, b), rfl⟩⟩, _, mem 1, ?_⟩
  rintro ⟨p, h⟩
  exact zero_ne_one (congrArg (fun x : F × F × F => x.2.2) (hinj h))

end GeometryFix

namespace JointGeometry.GEO13

open Set FirstOrder Topology Filter
open Specs.JointGeometry.GEO13_OMin
universe u v w

/-- Restrict a dense two-coloring to an arbitrary nonempty open set.
No definable set can cut out a nonempty open part of one color without
also containing a point of the other color in the ambient open set. -/
theorem color_line {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [IsRealClosed F] {E : Expansion.{u,v,w} F} (ho : IsOMinimal E) :
    letI := Preorder.topology F
    ∀ U : Set F, IsOpen U → U.Nonempty → ∃ T : Set F, T ⊆ U ∧ T.Nonempty ∧
      ∀ B : Set F, Definable₁ E B → U ∩ B ⊆ T →
        IsOpen ((Subtype.val : T → F) ⁻¹' B) → Disjoint T B := by
  let := Preorder.topology F
  let : OrderTopology F := ⟨rfl⟩
  intro U hU hne
  obtain ⟨A, hA⟩ := GeometryFix.splitIntervals F
  let T := U ∩ A
  obtain ⟨a, b, hab, hsub⟩ := hU.exists_Ioo_subset hne
  obtain ⟨x₀, hx₀, hxA⟩ := (hA a b hab).1
  refine ⟨T, inter_subset_left, ⟨x₀, hsub hx₀, hxA⟩, ?_⟩
  intro B hB hBT hoB
  obtain ⟨P, L, he⟩ := ho B hB
  obtain ⟨V, hV, hVT⟩ := isOpen_induced_iff.mp hoB
  rw [Set.disjoint_left]
  intro x hx hxB
  have hxV : x ∈ V := by
    change (⟨x, hx⟩ : T) ∈ (Subtype.val : T → F) ⁻¹' V
    rw [hVT]
    exact hxB
  let W := (U ∩ V) ∩ ((P : Set F) \ {x})ᶜ
  have hW : IsOpen W :=
    (hU.inter hV).inter (P.finite_toSet.sdiff).isClosed.isOpen_compl
  have hxW : x ∈ W := ⟨⟨hx.1, hxV⟩, fun h => h.2 rfl⟩
  obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hW.mem_nhds hxW)
  obtain ⟨y, hy, hyA⟩ := (hA x r hr).1
  have hyW : y ∈ W := hlr ⟨hl.trans hy.1, hy.2⟩
  have hyT : y ∈ T := ⟨hyW.1.1, hyA⟩
  have hyB : y ∈ B := by
    change (⟨y, hyT⟩ : T) ∈ (Subtype.val : T → F) ⁻¹' B
    rw [← hVT]
    exact hyW.1.2
  have hyP : y ∉ (P : Set F) := fun h => hyW.2 ⟨h, hy.1.ne'⟩
  rw [he] at hyB
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (hyB.resolve_left hyP)
  have hopen (s : WithBot F) (t : WithTop F) :
      IsOpen (Specs.JointGeometry.GEO13_OMin.openInterval s t) := by
    cases s using WithBot.recBotCoe <;> cases t using WithTop.recTopCoe <;>
      simp [Specs.JointGeometry.GEO13_OMin.openInterval]
    · exact isOpen_Iio
    · exact isOpen_Ioi
    · exact isOpen_Ioo
  obtain ⟨c, d, hcd, hcdU⟩ := (hU.inter (hopen p.1 p.2)).exists_Ioo_subset
    ⟨y, hyW.1.1, hyp⟩
  obtain ⟨z, hz, hzA⟩ := (hA c d hcd).2
  refine hzA (hBT ⟨(hcdU hz).1, ?_⟩).2
  rw [he]
  exact Or.inr (mem_iUnion₂.mpr ⟨p, hp, (hcdU hz).2⟩)

end JointGeometry.GEO13

namespace JointGeometry.GEO13

open Set FirstOrder Topology
open Specs.JointGeometry.GEO13_C04_02 Specs.JointGeometry.GEO13_CellGeometry

open private dCongr dPull dAnd dEx dIcc no_definable_cut from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private scalar_const scalar_coord scalar_mul scalar_sub scalar_add definable_slice
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private definable_cell_carrier from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep
open private compatible_cell_subset compatible_of_cell_subset from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellStep

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F} {n : ℕ}

section OrderedTopology

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩
private local instance : E.language.Structure F := E.interpretation

private def ConstructedComponent (E : Expansion.{u,v,w} F)
    (X C : Set (Fin n → F)) : Prop :=
  Definable E C ∧ IsDefinablyConnectedComponent E X C

private abbrev UnitInterval (F : Type u) [Zero F] [One F] [Preorder F] :=
  Icc (0 : F) 1

private abbrev start : UnitInterval F := ⟨0, le_rfl, zero_le_one⟩
private abbrev finish : UnitInterval F := ⟨1, zero_le_one, le_rfl⟩

private def scalarGraph {s : Set F} (f : s → Fin n → F) :
    Set ((Fin 1 ⊕ Fin n) → F) :=
  {z | ∃ t : s, z (Sum.inl 0) = t.val ∧ z ∘ Sum.inr = f t}

private theorem affine_graph {s r : Set F} {f : s → Fin n → F}
    (hf : Definable E (scalarGraph f)) (hr : Definable₁ E r) (a b : F)
    (h : ∀ t ∈ r, a * t - b ∈ s) :
    Definable E (scalarGraph fun t : r => f ⟨a * t.val - b, h _ t.property⟩) := by
  let ι := Fin 1 ⊕ Fin n
  have hF := dPull hf (Sum.elim (fun _ => Sum.inr (0 : Fin 1)) (Sum.inl ∘ Sum.inr) :
    ι → ι ⊕ Fin 1)
  have hEq := (scalar_sub (scalar_mul (scalar_const (E := E) a)
    (scalar_coord (Sum.inl (Sum.inl 0) : ι ⊕ Fin 1))) (scalar_const b)).ofPred_eq
      (scalar_coord (Sum.inr 0))
  apply dCongr (dAnd (dPull hr (Sum.inl : Fin 1 → ι)) (dEx (dAnd hF hEq)))
  intro z
  change (∃ t : r, z (Sum.inl 0) = t.val ∧ z ∘ Sum.inr = f ⟨_, _⟩) ↔
    z (Sum.inl 0) ∈ r ∧ ∃ y : Fin 1 → F,
      (∃ t : s, y 0 = t.val ∧ z ∘ Sum.inr = f t) ∧ a * z (Sum.inl 0) - b = y 0
  constructor
  · rintro ⟨t, ht, hz⟩
    refine ⟨ht ▸ t.property, fun _ => a * t.val - b, ⟨⟨_, h _ t.property⟩, rfl, hz⟩, ?_⟩
    rw [ht]
  · rintro ⟨ht, y, ⟨t, hyt, hz⟩, he⟩
    have ht' : (⟨a * z (Sum.inl 0) - b, h _ ht⟩ : s) = t := Subtype.ext (he.trans hyt)
    exact ⟨⟨_, ht⟩, rfl, ht' ▸ hz⟩

private def Reaches (E : Expansion.{u,v,w} F) (X : Set (Fin n → F)) (x y : Fin n → F) : Prop :=
  ∃ γ : UnitInterval F → (Fin n → F),
    IsDefinablePath E γ ∧ (∀ t, γ t ∈ X) ∧ γ start = x ∧ γ finish = y

private theorem Reaches.mono {X Y : Set (Fin n → F)} {x y : Fin n → F}
    (h : Reaches E X x y) (hXY : X ⊆ Y) : Reaches E Y x y := by
  obtain ⟨γ, hd, hm, h0, h1⟩ := h
  exact ⟨γ, hd, fun t => hXY (hm t), h0, h1⟩

private theorem Reaches.symm {X : Set (Fin n → F)} {x y : Fin n → F}
    (h : Reaches E X x y) : Reaches E X y x := by
  obtain ⟨γ, ⟨hc, hd⟩, hm, h0, h1⟩ := h
  let reverse (t : UnitInterval F) : UnitInterval F := ⟨(-1) * t.val - (-1), by
    constructor <;> linarith [t.property.1, t.property.2]⟩
  have hr : Continuous reverse :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _
  refine ⟨γ ∘ reverse, ⟨hc.comp hr, affine_graph hd (dIcc E 0 1) (-1) (-1) (fun t ht => (reverse ⟨t, ht⟩).property)⟩,
    fun t => hm _, ?_, ?_⟩
  · have h' : reverse start = finish := Subtype.ext (by simp [reverse])
    exact (congrArg γ h').trans h1
  · have h' : reverse finish = start := Subtype.ext (by simp [reverse])
    exact (congrArg γ h').trans h0

private theorem Reaches.trans {X : Set (Fin n → F)} {x y z : Fin n → F}
    (hxy : Reaches E X x y) (hyz : Reaches E X y z) : Reaches E X x z := by
  classical
  obtain ⟨γ, ⟨hcγ, hdγ⟩, hmγ, hγ0, hγ1⟩ := hxy
  obtain ⟨δ, ⟨hcδ, hdδ⟩, hmδ, hδ0, hδ1⟩ := hyz
  let l (t : UnitInterval F) : UnitInterval F := ⟨min 1 (2 * t.val), by
    exact ⟨le_min zero_le_one (by linarith [t.property.1]), min_le_left _ _⟩⟩
  let r (t : UnitInterval F) : UnitInterval F := ⟨max 0 (2 * t.val - 1), by
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [t.property.2])⟩⟩
  let f (t : UnitInterval F) := if t.val ≤ 1 / 2 then γ (l t) else δ (r t)
  have hl : Continuous l :=
    (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hr : Continuous r :=
    (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _
  have hl' (t : UnitInterval F) (ht : t.val ≤ 1 / 2) : (l t).val = 2 * t.val :=
    min_eq_right (by linarith)
  have hr' (t : UnitInterval F) (ht : 1 / 2 ≤ t.val) : (r t).val = 2 * t.val - 1 :=
    max_eq_right (by linarith)
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply (hcγ.comp hl).if _ (hcδ.comp hr)
    intro t ht
    have hclosed : IsClosed {t : UnitInterval F | t.val ≤ 1 / 2} :=
      isClosed_le continuous_subtype_val continuous_const
    have hright : IsClosed {t : UnitInterval F | 1 / 2 ≤ t.val} :=
      isClosed_le continuous_const continuous_subtype_val
    have ht₁ : t.val ≤ 1 / 2 := by
      have h := frontier_subset_closure ht
      rw [hclosed.closure_eq] at h
      exact h
    have ht₂ : 1 / 2 ≤ t.val := by
      have hcomp : {t : UnitInterval F | t.val ≤ 1 / 2}ᶜ ⊆
          {t : UnitInterval F | 1 / 2 ≤ t.val} := fun _ ha => (lt_of_not_ge ha).le
      have h := closure_mono hcomp (frontier_subset_closure
        (show t ∈ frontier {t : UnitInterval F | t.val ≤ 1 / 2}ᶜ by rwa [frontier_compl]))
      rw [hright.closure_eq] at h
      exact h
    have he := le_antisymm ht₁ ht₂
    have e₁ : l t = finish := Subtype.ext (by rw [hl' t ht₁]; change 2 * t.val = 1; linarith)
    have e₂ : r t = start := Subtype.ext (by rw [hr' t ht₂]; change 2 * t.val - 1 = 0; linarith)
    change γ (l t) = δ (r t)
    rw [e₁, e₂, hγ1, hδ0]
  · let L : Set F := Icc 0 (1 / 2)
    let R : Set F := Icc (1 / 2) 1
    have hL (t : F) (ht : t ∈ L) : 2 * t - 0 ∈ UnitInterval F := by
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hR (t : F) (ht : t ∈ R) : 2 * t - 1 ∈ UnitInterval F := by
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let fL (t : L) := γ ⟨_, hL _ t.property⟩
    let fR (t : R) := δ ⟨_, hR _ t.property⟩
    have hdL : Definable E (scalarGraph fL) := affine_graph hdγ (dIcc E ..) 2 0 hL
    have hdR : Definable E (scalarGraph fR) := affine_graph hdδ (dIcc E ..) 2 1 hR
    apply dCongr (Set.Definable.union hdL hdR)
    intro w
    change w ∈ scalarGraph f ↔ w ∈ scalarGraph fL ∨ w ∈ scalarGraph fR
    constructor
    · rintro ⟨t, ht, hw⟩
      by_cases hc : t.val ≤ 1 / 2
      · left
        refine ⟨⟨_, t.property.1, hc⟩, ht, ?_⟩
        have he : l t = ⟨_, hL _ ⟨t.property.1, hc⟩⟩ :=
          Subtype.ext ((hl' t hc).trans (sub_zero _).symm)
        simpa only [f, ite_eq_left hc, he, fL] using hw
      · right
        refine ⟨⟨_, (lt_of_not_ge hc).le, t.property.2⟩, ht, ?_⟩
        have he : r t = ⟨_, hR _ ⟨(lt_of_not_ge hc).le, t.property.2⟩⟩ :=
          Subtype.ext (hr' t (lt_of_not_ge hc).le)
        simpa only [f, ite_eq_right hc, he, fR] using hw
    · rintro (⟨t, ht, hw⟩ | ⟨t, ht, hw⟩)
      · let T : UnitInterval F := ⟨t.val, t.property.1, by linarith [t.property.2]⟩
        refine ⟨T, ht, ?_⟩
        have hb : T.val ≤ 1 / 2 := t.property.2
        have he : l T = ⟨_, hL _ t.property⟩ := Subtype.ext ((hl' T hb).trans (sub_zero _).symm)
        simpa only [f, ite_eq_left hb, he, fL] using hw
      · let T : UnitInterval F := ⟨t.val, by linarith [t.property.1], t.property.2⟩
        refine ⟨T, ht, ?_⟩
        by_cases hb : T.val ≤ 1 / 2
        · have he := le_antisymm hb (show 1 / 2 ≤ T.val from t.property.1)
          have e₁ : l T = finish := Subtype.ext (by rw [hl' T hb]; change 2 * T.val = 1; linarith)
          have e₂ : (⟨_, hR _ t.property⟩ : UnitInterval F) = start :=
            Subtype.ext (by change 2 * T.val - 1 = 0; linarith)
          simpa only [f, ite_eq_left hb, e₁, e₂, fR, hγ1, hδ0] using hw
        · have he : r T = ⟨_, hR _ t.property⟩ := Subtype.ext (hr' T t.property.1)
          simpa only [f, ite_eq_right hb, he, fR] using hw
  · intro t
    dsimp [f]
    split
    · exact hmγ _
    · exact hmδ _
  · have hb : (start : UnitInterval F).val ≤ 1 / 2 := by norm_num [start]
    have he : l start = start := Subtype.ext (by norm_num [l, start])
    simpa only [f, ite_eq_left hb, he] using hγ0
  · have hb : ¬ (finish : UnitInterval F).val ≤ 1 / 2 := by norm_num [finish]
    have he : r finish = finish := Subtype.ext (by norm_num [r, finish])
    simpa only [f, ite_eq_right hb, he] using hδ1


private theorem reaches_from_closure (ho : IsOMinimal E)
    {X S : Set (Fin n → F)} {x : Fin n → F} (hx : x ∈ X)
    (hSX : S ⊆ X) (hd : Definable E S) (hcl : x ∈ closure S) :
    ∃ y ∈ S, Reaches E X x y := by
  obtain ⟨γ, hc, hg, h0, hm⟩ := definable_curve_selection E ho hd hcl
  let half (t : UnitInterval F) : Ico (0 : F) 1 :=
    ⟨(1 / 2) * t.val - 0, by
      constructor <;> linarith [t.property.1, t.property.2]⟩
  have hh : Continuous half :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _
  have hz : half start = ⟨0, le_rfl, zero_lt_one⟩ := Subtype.ext (by simp [half])
  have hy : γ (half finish) ∈ S := hm _ (by norm_num [half, finish])
  refine ⟨_, hy, γ ∘ half, ⟨hc.comp hh, affine_graph hg (dIcc E 0 1) (1 / 2) 0 (fun t ht => (half ⟨t, ht⟩).property)⟩, ?_,
    (congrArg γ hz).trans h0, rfl⟩
  intro t
  by_cases ht : t.val = 0
  · have he : t = start := Subtype.ext ht
    simpa only [Function.comp_apply, he, hz, h0] using hx
  · exact hSX (hm _ (by
      have hp := lt_of_le_of_ne t.property.1 (Ne.symm ht)
      change 0 < (1 / 2) * t.val - 0
      linarith))

private theorem path_connected_is_definably_connected (ho : IsOMinimal E)
    {X : Set (Fin n → F)} (hp : DefinablyPathConnected E X) : DefinablyConnected E X := by
  refine ⟨hp.1, ?_⟩
  intro T hTX hT hd hcl
  apply subset_antisymm hTX
  intro y hy
  obtain ⟨x, hx⟩ := hT
  by_contra hyT
  obtain ⟨γ, ⟨hc, hg⟩, hm, h0, h1⟩ := hp.2 x (hTX hx) y hy
  let cut : Set F := {t | ∃ ht : t ∈ UnitInterval F, γ ⟨t, ht⟩ ∈ T}
  have hdCut : Definable₁ E cut := by
    apply dCongr (dEx (dAnd hg (dPull hd (Sum.inr : Fin n → Fin 1 ⊕ Fin n))))
    intro z
    change (∃ ht : z 0 ∈ UnitInterval F, γ ⟨z 0, ht⟩ ∈ T) ↔
      ∃ w : Fin n → F, (∃ t : UnitInterval F, z 0 = t.val ∧ w = γ t) ∧ w ∈ T
    constructor
    · rintro ⟨ht, hc⟩
      exact ⟨_, ⟨⟨_, ht⟩, rfl, rfl⟩, hc⟩
    · rintro ⟨w, ⟨t, ht, rfl⟩, hw⟩
      exact ⟨ht ▸ t.property, by cases t; simp_all⟩
  let g : UnitInterval F → X := fun t => ⟨γ t, hm t⟩
  have hpre := (show IsClopen ((Subtype.val : X → _) ⁻¹' T) from hcl).preimage
    (show Continuous g from hc.subtype_mk _)
  have hcut : IsClopen ((Subtype.val : UnitInterval F → F) ⁻¹' cut) := by
    convert hpre using 1
    ext t
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨t.property, h⟩⟩
  exact no_definable_cut ho ordConnected_Icc hdCut hcut start.property finish.property
    ⟨start.property, h0 ▸ hx⟩ (fun ⟨_, h⟩ => hyT (h1 ▸ h))

private def pathClass (E : Expansion.{u,v,w} F) (X : Set (Fin n → F)) (x : Fin n → F) :
    Set (Fin n → F) :=
  {y | Reaches E X x y}

private theorem class_eq_of_reaches {X : Set (Fin n → F)} {x y : Fin n → F}
    (h : Reaches E X x y) : pathClass E X x = pathClass E X y :=
  Set.ext fun _ => ⟨fun hr => h.symm.trans hr, fun hr => h.trans hr⟩

/-- A finite definable path-connected cover controls the components and their cardinality. -/
private theorem components_of_cover {ι : Type*} [Finite ι] (ho : IsOMinimal E)
    {X : Set (Fin n → F)} (cells : ι → Set (Fin n → F)) (hcover : X = ⋃ i, cells i)
    (hd : ∀ i, Definable E (cells i)) (hp : ∀ i, DefinablyPathConnected E (cells i)) :
    (∀ x ∈ X, ConstructedComponent E X (pathClass E X x) ∧
      Definable E (pathClass E X x) ∧ DefinablyPathConnected E (pathClass E X x) ∧
      IsRelClopen X (pathClass E X x) ∧ x ∈ pathClass E X x) ∧
    (∀ C, ConstructedComponent E X C → ∃ x ∈ X, C = pathClass E X x) ∧
    {C | ConstructedComponent E X C}.encard ≤ ENat.card ι := by
  classical
  have hsub (i : ι) : cells i ⊆ X := hcover ▸ subset_iUnion cells i
  have hcell {a b : Fin n → F} {i : ι} (ha : a ∈ cells i) (hb : b ∈ cells i) :
      Reaches E X a b := (show Reaches E (cells i) a b from (hp i).2 a ha b hb).mono (hsub i)
  have hsaturated {S : Set (Fin n → F)} (hSX : S ⊆ X)
      (hs : ∀ ⦃a b⦄, a ∈ S → Reaches E X a b → b ∈ S) :
      Definable E S ∧ IsClosed ((Subtype.val : X → _) ⁻¹' S) := by
    let I := {i | (S ∩ cells i).Nonempty}
    have hu : S = ⋃ i : I, cells i.val := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ hSX hz)
        exact mem_iUnion.mpr ⟨⟨i, ⟨z, hz, hi⟩⟩, hi⟩
      · intro hz
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        obtain ⟨a, ha, hai⟩ := i.property
        exact hs ha (hcell hai hi)
    refine ⟨hu ▸ Set.definable_iUnion_of_finite (fun i : I => hd i.val), ?_⟩
    have he : (Subtype.val : X → _) ⁻¹' S = Subtype.val ⁻¹' closure S := by
      apply subset_antisymm (preimage_mono subset_closure)
      intro z hz
      change z.val ∈ closure S at hz
      rw [hu, closure_iUnion_of_finite] at hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      obtain ⟨a, ha, hza⟩ := reaches_from_closure ho z.property (hsub i.val) (hd i.val) hi
      have has : a ∈ S := hu ▸ mem_iUnion.mpr ⟨i, ha⟩
      exact hs has hza.symm
    rw [he]
    exact isClosed_closure.preimage continuous_subtype_val
  have key (x : Fin n → F) (hx : x ∈ X) :
      pathClass E X x ⊆ X ∧ Definable E (pathClass E X x) ∧
      DefinablyPathConnected E (pathClass E X x) ∧ IsRelClopen X (pathClass E X x) ∧
      x ∈ pathClass E X x := by
    let C := pathClass E X x
    have hCX : C ⊆ X := by
      rintro y ⟨γ, _, hm, _, h1⟩
      exact h1 ▸ hm finish
    have hC : ∀ ⦃a b⦄, a ∈ C → Reaches E X a b → b ∈ C := fun {_ _} ha h => Reaches.trans ha h
    obtain ⟨hdC, hclosed⟩ := hsaturated hCX hC
    have hcompl : IsClosed ((Subtype.val : X → _) ⁻¹' (X \ C)) := by
      apply (hsaturated sdiff_subset ?_).2
      intro a b ha hab
      have hba := Reaches.symm hab
      obtain ⟨γ, _, hm, _, h1⟩ := hab
      exact ⟨h1 ▸ hm finish, fun hb => ha.2 (hC hb hba)⟩
    have hcl : IsRelClopen X C := by
      change IsClopen ((Subtype.val : X → _) ⁻¹' C)
      refine ⟨hclosed, ?_⟩
      convert hcompl.isOpen_compl using 1
      ext z
      simp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ hx)
    have hxx : x ∈ C := hcell hi hi
    refine ⟨hCX, hdC, ⟨⟨x, hxx⟩, ?_⟩, hcl, hxx⟩
    intro a ha b hb
    obtain ⟨γ, hγ, hm, h0, h1⟩ := (show Reaches E X a b from ha.symm.trans hb)
    refine ⟨γ, hγ, ?_, h0, h1⟩
    intro t
    have hseg (v : UnitInterval F) : t.val * v.val - 0 ∈ UnitInterval F := by
      exact ⟨by simpa using mul_nonneg t.property.1 v.property.1,
        by simpa using ((mul_le_mul_of_nonneg_right t.property.2 v.property.1).trans (by simpa using v.property.2))⟩
    let seg (v : UnitInterval F) : UnitInterval F := ⟨_, hseg v⟩
    have hc : Continuous seg :=
      ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _
    have hstart : seg start = start := Subtype.ext (by simp [seg])
    have hfinish : seg finish = t := Subtype.ext (by simp [seg])
    exact hC ha ⟨γ ∘ seg, ⟨hγ.1.comp hc,
      affine_graph hγ.2 (dIcc E 0 1) t.val 0 (fun v hv => hseg ⟨v, hv⟩)⟩,
      fun v => hm _, (congrArg γ hstart).trans h0, congrArg γ hfinish⟩
  have cut {T C : Set (Fin n → F)} (hTX : T ⊆ X) (hc : IsRelClopen X C) :
      IsRelClopen T (T ∩ C) := by
    change IsClopen ((Subtype.val : T → _) ⁻¹' (T ∩ C))
    have h := (show IsClopen ((Subtype.val : X → _) ⁻¹' C) from hc).preimage
      (continuous_inclusion hTX)
    convert h using 1
    ext z
    exact ⟨And.right, fun hz => ⟨z.property, hz⟩⟩
  have exists_class (x : Fin n → F) (hx : x ∈ X) :
      ConstructedComponent E X (pathClass E X x) ∧
      Definable E (pathClass E X x) ∧ DefinablyPathConnected E (pathClass E X x) ∧
      IsRelClopen X (pathClass E X x) ∧ x ∈ pathClass E X x := by
    obtain ⟨hsub, hdC, hpC, hcC, hxC⟩ := key x hx
    refine ⟨⟨hdC, hsub, path_connected_is_definably_connected ho hpC, ?_⟩, hdC, hpC, hcC, hxC⟩
    intro T hCT hTX ht
    have hre : IsRelClopen T (pathClass E X x) := by
      exact (show IsClopen ((Subtype.val : X → _) ⁻¹' pathClass E X x) from hcC).preimage
        (continuous_inclusion hTX)
    exact (ht.2 _ hCT ⟨x, hxC⟩ hdC hre).symm
  have repr (C : Set (Fin n → F)) (hC : ConstructedComponent E X C) :
      ∃ x ∈ X, C = pathClass E X x := by
    obtain ⟨x, hx⟩ := hC.2.2.1.1
    have hxX := hC.2.1 hx
    obtain ⟨hc, hdP, _, hcl, hxP⟩ := exists_class x hxX
    have hi := hC.2.2.1.2 _ inter_subset_left ⟨x, hx, hxP⟩
      (Set.Definable.inter hC.1 hdP) (cut hC.2.1 hcl)
    have hCP : C ⊆ pathClass E X x := hi ▸ inter_subset_right
    exact ⟨x, hxX, (hC.2.2.2 _ hCP hc.2.1 hc.2.2.1).symm⟩
  choose point hpoint using fun i => (hp i).1
  let toClass (i : ι) := pathClass E X (point i)
  have hsubset : {C | ConstructedComponent E X C} ⊆ range toClass := by
    intro C hC
    obtain ⟨x, hx, rfl⟩ := repr C hC
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ hx)
    exact ⟨i, class_eq_of_reaches (hcell (hpoint i) hi)⟩
  exact ⟨exists_class, repr, (encard_le_encard hsubset).trans (by
    rw [← image_univ, ← encard_univ]
    exact encard_image_le _ _)⟩

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem cover_of_decomposition {X : Set (Fin n → F)}
    {d : CylindricalDecomposition F n} (hc : Compatible d {X}) :
    X = ⋃ c : {c : d.1 | c.val.carrier ⊆ X}, c.val.val.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hxc, _⟩ := decompositionPartition d x
    exact mem_iUnion.mpr ⟨⟨c, compatible_cell_subset hc rfl c hxc hx⟩, hxc⟩
  · intro hx
    obtain ⟨c, hxc⟩ := mem_iUnion.mp hx
    exact c.property hxc

private theorem components_of_decomposition (ho : IsOMinimal E) {X : Set (Fin n → F)}
    {d : CylindricalDecomposition F n} (hd : IsDefinableDecomposition E d)
    (hc : Compatible d {X}) :
    (∀ x ∈ X, ConstructedComponent E X (pathClass E X x) ∧
      Definable E (pathClass E X x) ∧ DefinablyPathConnected E (pathClass E X x) ∧
      IsRelClopen X (pathClass E X x) ∧ x ∈ pathClass E X x) ∧
    (∀ C, ConstructedComponent E X C → ∃ x ∈ X, C = pathClass E X x) ∧
    {C | ConstructedComponent E X C}.encard ≤ ENat.card d.1 := by
  let := (decompositionFinite d).to_subtype
  obtain ⟨hclasses, hrepr, hcount⟩ := components_of_cover ho
    (fun c : {c : d.1 | c.val.carrier ⊆ X} => c.val.val.carrier) (cover_of_decomposition hc)
    (fun c => definable_cell_carrier hd c.val) (fun c => cell_paths E d hd c.val)
  exact ⟨hclasses, hrepr, hcount.trans (ENat.card_le_card_of_injective Subtype.val_injective)⟩

private theorem decomposition_for_set (ho : IsOMinimal E) {X : Set (Fin n → F)}
    (hX : Definable E X) :
    ∃ d : CylindricalDecomposition F n, IsDefinableDecomposition E d ∧ Compatible d {X} :=
  cell_decomposition E ho n {X} (finite_singleton X) (by rintro _ rfl; exact hX)

/-- Adding one point tests relative closedness even when the component has
not yet been shown definable. Removing that point preserves definability. -/
private theorem outside_neighborhood {X C : Set (Fin n → F)}
    (hC : IsDefinablyConnectedComponent E X C) (hnd : ¬Definable E C)
    {y : Fin n → F} (hy : y ∈ X) (hn : y ∉ C) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ Disjoint V C := by
  by_contra h
  have hcon : DefinablyConnected E (insert y C) := by
    refine ⟨⟨y, mem_insert _ _⟩, ?_⟩
    intro D hsub hne hdef hcl
    have hc : IsClopen ((Subtype.val : ↥(insert y C) → Fin n → F) ⁻¹' D) := hcl
    have hm : D ⊆ {y} := by
      intro z hz
      by_contra hzy
      have hs : Definable E ({y} : Set (Fin n → F)) := by
        rw [show ({y} : Set (Fin n → F)) = ⋂ i, {a | a i = y i} by
          ext a
          simp [funext_iff] ]
        exact (definable_finite_boolean E (fun i => {a : Fin n → F | a i = y i})
          (fun i => (scalar_coord (E := E) i).ofPred_eq (scalar_const (y i)))).1
      apply hnd
      have he : D \ {y} = C := by
        apply hC.2.1.2 (D \ {y}) (fun a ha => (mem_insert_iff.mp (hsub ha.1)).resolve_left ha.2)
          ⟨z, hz, hzy⟩ (definable_boolean E hdef hs).2.2.2
        have hi := hc.preimage (continuous_inclusion (subset_insert y C))
        change IsClopen ((Subtype.val : C → Fin n → F) ⁻¹' (D \ {y}))
        convert hi using 1
        ext a
        have ha : a.val ≠ y := fun e => hn (e ▸ a.property)
        exact and_iff_left ha
      rw [← he]
      exact (definable_boolean E hdef hs).2.2.2
    obtain ⟨a, ha⟩ := hne
    have hyD : y ∈ D := (show a = y from hm ha) ▸ ha
    obtain ⟨V,hV,hVD⟩ := isOpen_induced_iff.mp hc.isOpen
    apply False.elim
    apply h
    refine ⟨V, hV, ?_, disjoint_left.mpr ?_⟩
    · change (⟨y,mem_insert _ _⟩ : ↥(insert y C)) ∈ Subtype.val ⁻¹' V
      rw [hVD]
      exact hyD
    · intro z hz hzC
      have hzD : z ∈ D := by
        change (⟨z, mem_insert_of_mem _ hzC⟩ : ↥(insert y C)) ∈ Subtype.val ⁻¹' D
        rw [← hVD]
        exact hz
      exact hn ((show z = y from hm hzD) ▸ hzC)
  have he := hC.2.2 _ (subset_insert y C) (insert_subset hy hC.1) hcon
  exact hn (he ▸ mem_insert y C)


/-- A positive-dimensional cell contains a parametrized line through each
point. The pullback of every definable subset along it is definable. -/
private theorem line_in_cell {A : Set (Fin n → F)} {k : ℕ}
    (e : A ≃ₜ (univ : Set (Fin k → F)))
    (he : DefinableMap E (fun u => (e.symm u).val))
    (i : Fin k) (y : A) :
    ∃ γ : F → Fin n → F, Continuous γ ∧ Function.Injective γ ∧ γ 0 = y.val ∧
      (∀ t, γ t ∈ A) ∧ ∀ D, Definable E D → Definable₁ E (γ ⁻¹' D) := by
  let b := (e y).val
  let L : F → ↥(univ : Set (Fin k → F)) := fun t => ⟨fun j => b j + t, mem_univ _⟩
  let γ := fun t => (e.symm (L t)).val
  have hL : Continuous L := (continuous_pi (fun j =>
    (continuous_const (y := b j)).add continuous_id)).subtype_mk _
  refine ⟨γ, continuous_subtype_val.comp (e.symm.continuous.comp hL), ?_, ?_,
    fun t => (e.symm (L t)).property, ?_⟩
  · intro s t h
    have hh := e.symm.injective (show e.symm (L s) = e.symm (L t) from Subtype.ext h)
    exact add_left_cancel (show b i + s = b i + t from congrFun (congrArg Subtype.val hh) i)
  · have hz : L 0 = e y := by
      apply Subtype.ext
      funext j
      simp [L,b]
    simp [γ, hz]
  intro D hD
  let f : ((Fin 1 ⊕ Fin n) → F) → (Fin k ⊕ Fin n) → F := fun z =>
    Sum.elim (fun j => b j + z (Sum.inl 0)) (z ∘ Sum.inr)
  have hf : Set.DefinableMap E.language (univ : Set F) f := by
    intro j
    cases j with
    | inl j => exact scalar_add (scalar_const (E := E) (b j)) (scalar_coord (Sum.inl 0))
    | inr j => exact scalar_coord (E := E) (Sum.inr j)
  have hg := Set.Definable.preimage_map hf (show (univ : Set F).Definable E.language
    {z : Fin k ⊕ Fin n → F | ∃ x : ↥(univ : Set (Fin k → F)),
      z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = (e.symm x).val} from he)
  apply dCongr (dEx (dAnd hg (dPull hD (Sum.inr : Fin n → Fin 1 ⊕ Fin n))))
  intro z
  change γ (z 0) ∈ D ↔ ∃ a : Fin n → F, (∃ x : ↥(univ : Set (Fin k → F)),
    (L (z 0)).val = x.val ∧ a = (e.symm x).val) ∧ a ∈ D
  constructor
  · intro h
    exact ⟨γ (z 0), ⟨L (z 0), rfl, rfl⟩, h⟩
  · rintro ⟨a, ⟨x, hx, rfl⟩, ha⟩
    have h : L (z 0) = x := Subtype.ext hx
    unfold γ
    rw [h]
    exact ha


/-- The maximality test quantifies over arbitrary supersets. A nondefinable
candidate missing part of a cell can be strictly enlarged inside that cell,
without creating a nonempty definable relatively clopen test set. -/
theorem component_definable (ho : IsOMinimal E) {X C : Set (Fin n → F)}
    (hX : Definable E X) (hC : IsDefinablyConnectedComponent E X C) :
    Definable E C := by
  classical
  by_contra hnd
  obtain ⟨d,hd,hcompat⟩ := decomposition_for_set ho hX
  let : Finite d.1 := (decompositionFinite d).to_subtype
  let J := {c : d.1 // (c.val.carrier ∩ C).Nonempty}
  have hpartial : ∃ c : J, ¬ c.val.val.carrier ⊆ C := by
    by_contra! h
    apply hnd
    have he : C = ⋃ c : J, c.val.val.carrier := by
      apply subset_antisymm
      · intro z hz
        obtain ⟨c,hzc,_⟩ := decompositionPartition d z
        exact mem_iUnion.mpr ⟨⟨c,z,hzc,hz⟩,hzc⟩
      · exact iUnion_subset h
    rw [he]
    exact (definable_finite_boolean E (fun c : J => c.val.val.carrier)
      (fun c => definable_cell_carrier hd c.val)).2
  obtain ⟨c,hc⟩ := hpartial
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp hc
  obtain ⟨x,hx,hxC⟩ := c.property
  have hAX := compatible_cell_subset hcompat (show X ∈ ({X} : Set _) from rfl)
    c.val hx (hC.1 hxC)
  obtain ⟨e,_,he⟩ := cell_power E d hd c.val
  have hi : Nonempty (Fin c.val.val.dimension) := by
    by_contra h
    let : IsEmpty (Fin c.val.val.dimension) := not_nonempty_iff.mp h
    have eq : (⟨y,hy⟩ : c.val.val.carrier) = ⟨x,hx⟩ := e.injective (Subsingleton.elim _ _)
    have eq' : y = x := congrArg Subtype.val eq
    exact hn (eq'.symm ▸ hxC)
  obtain ⟨γ,hcont,hinj,hzero,hA,hdef⟩ := line_in_cell e he hi.some ⟨y,hy⟩
  obtain ⟨V,hV,hyV,hdis⟩ := outside_neighborhood hC hnd (hAX hy) hn
  let U := γ ⁻¹' V
  have h0 : (0 : F) ∈ U := by
    change γ 0 ∈ V
    rw [hzero]
    exact hyV
  obtain ⟨T,hTU,⟨t,ht⟩,hcolor⟩ := color_line ho U (hV.preimage hcont) ⟨0,h0⟩
  let S := C ∪ γ '' T
  have hCS : C ⊆ S := subset_union_left
  have hSX : S ⊆ X := union_subset hC.1 (image_subset_iff.mpr fun a _ => hAX (hA a))
  have hcon : DefinablyConnected E S := by
    refine ⟨hC.2.1.1.mono hCS, ?_⟩
    intro D hDS hne hD hcl
    have hopen : IsClopen ((Subtype.val : S → Fin n → F) ⁻¹' D) := hcl
    have hsub : U ∩ γ ⁻¹' D ⊆ T := by
      intro a ha
      obtain haC | ⟨b,hb,hba⟩ := hDS ha.2
      · exact (disjoint_left.mp hdis ha.1 haC).elim
      · exact hinj hba ▸ hb
    let f : T → S := fun u => ⟨γ u.val, Or.inr ⟨_,u.property,rfl⟩⟩
    have hf : Continuous f := (hcont.comp continuous_subtype_val).subtype_mk _
    have hsep := hcolor (γ ⁻¹' D) (hdef D hD) hsub (hopen.isOpen.preimage hf)
    have hDC : D ⊆ C := by
      intro a ha
      obtain haC | ⟨b,hb,rfl⟩ := hDS ha
      · exact haC
      · exact (disjoint_left.mp hsep hb ha).elim
    have eq := hC.2.1.2 D hDC hne hD (hopen.preimage (continuous_inclusion hCS))
    exact (hnd (eq ▸ hD)).elim
  have hSC := hC.2.2 S hCS hSX hcon
  have htS : γ t ∈ S := Or.inr ⟨t,ht,rfl⟩
  exact disjoint_left.mp hdis (hTU ht) (hSC ▸ htS)


private theorem component_pred_eq (ho : IsOMinimal E) {X : Set (Fin n → F)}
    (hX : Definable E X) :
    IsDefinableComponent E X = ConstructedComponent E X := by
  funext C
  exact propext ⟨fun h => ⟨component_definable ho hX h,h⟩, And.right⟩

/-- In a definable ambient set, unrestricted maximality is equivalent
to maximality among definable connected subsets for definable C. -/
theorem isDefinableComponent_iff_maximal (ho : IsOMinimal E) {X C : Set (Fin n → F)}
    (hX : Definable E X) :
    IsDefinableComponent E X C ↔
      Definable E C ∧ C ⊆ X ∧ DefinablyConnected E C ∧
      ∀ T : Set (Fin n → F), Definable E T → C ⊆ T → T ⊆ X →
        DefinablyConnected E T → T = C := by
  rw [component_pred_eq ho hX]
  constructor
  · rintro ⟨hd, hsub, hconn, hmax⟩
    exact ⟨hd, hsub, hconn, fun T _ => hmax T⟩
  · rintro ⟨hC, hsub, hconn, hmax⟩
    obtain ⟨x, hx⟩ := hconn.1
    obtain ⟨d, hd, hc⟩ := decomposition_for_set ho hX
    obtain ⟨hP, hdP, _, hcl, hxP⟩ := (components_of_decomposition ho hd hc).1 x (hsub hx)
    have hh : IsClopen ((Subtype.val : C → Fin n → F) ⁻¹' pathClass E X x) :=
      (show IsClopen ((Subtype.val : X → Fin n → F) ⁻¹' pathClass E X x) from hcl).preimage
        (continuous_inclusion hsub)
    have hcP : IsRelClopen C (C ∩ pathClass E X x) := by
      change IsClopen ((Subtype.val : C → Fin n → F) ⁻¹' (C ∩ pathClass E X x))
      convert hh using 1
      ext z
      exact ⟨And.right, fun hz => ⟨z.property, hz⟩⟩
    have he := hconn.2 _ inter_subset_left ⟨x, hx, hxP⟩ (Set.Definable.inter hC hdP) hcP
    have hCP : C ⊆ pathClass E X x := he ▸ inter_subset_right
    have hPC := hmax _ hdP hCP hP.2.1 hP.2.2.1
    exact hPC ▸ hP

/-- Definable components are finite, definable, and joined internally by definable paths. -/
theorem definable_components : componentsStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n X hX
  rw [component_pred_eq ho hX]
  obtain ⟨d, hd, hc⟩ := decomposition_for_set ho hX
  have h := components_of_decomposition ho hd hc
  let := (decompositionFinite d).fintype
  rw [ENat.card_eq_coe_fintype_card] at h
  refine ⟨finite_of_encard_le_coe h.2.2, ?_, ?_⟩
  · intro C hC
    obtain ⟨x, hx, rfl⟩ := h.2.1 C hC
    exact ⟨(h.1 x hx).2.1, (h.1 x hx).2.2.1⟩
  · intro x hx
    obtain ⟨hcomp, _, _, _, hxP⟩ := h.1 x hx
    refine ⟨pathClass E X x, ⟨hcomp, hxP⟩, ?_⟩
    rintro C ⟨hC, hxC⟩
    obtain ⟨y, _, rfl⟩ := h.2.1 C hC
    exact class_eq_of_reaches (show Reaches E X y x from hxC)

/-- The cell count of one parameter-first decomposition bounds every fiber. -/
theorem uniform_definable_components : uniformComponentsStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho m n A hA
  obtain ⟨total, ht, hc⟩ := decomposition_for_set ho hA
  obtain ⟨base, hb⟩ := exists_base_level (m := m) (k := n) total
  let := (decompositionFinite total).fintype
  refine ⟨Fintype.card total.1, fun p => ?_⟩
  rw [component_pred_eq ho (definable_slice p hA)]
  obtain ⟨b, hp, _⟩ := decompositionPartition base p
  obtain ⟨d, hd, e, hslice, _⟩ := fiber_cells E base total hb ht b ⟨p, hp⟩
  have hcompat : Compatible d {slice p A} := by
    apply compatible_of_cell_subset
    rintro _ rfl c y hy hyA
    have hcarrier := (hslice (e.symm c)).1
    rw [e.apply_symm_apply] at hcarrier
    have hy' : Fin.append p y ∈ (e.symm c).val.val.carrier := by
      simpa only [hcarrier, slice, mem_ofPred_eq] using hy
    have hs := compatible_cell_subset hc (show A ∈ ({A} : Set _) from rfl)
      (e.symm c).val hy' (show Fin.append p y ∈ A from hyA)
    intro z hz
    apply hs
    simpa only [hcarrier, slice, mem_ofPred_eq] using hz
  rw [← ENat.card_eq_coe_fintype_card]
  exact (components_of_decomposition ho hd hcompat).2.2.trans
    (ENat.card_le_card_of_injective (Subtype.val_injective.comp e.symm.injective))

end OrderedTopology

/-- Over the reals, the definable components are the topological connected components. -/
theorem real_definable_components : realComponentsStatement.{v,w} := by
  intro E ho n X hX C
  let := realIsRealClosed
  rw [component_pred_eq ho hX]
  have htop : (inferInstance : TopologicalSpace ℝ) = Preorder.topology ℝ :=
    OrderTopology.topology_eq_generate_intervals
  have hcoord : (inferInstance : TopologicalSpace (Fin n → ℝ)) =
      Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n := by
    unfold Specs.JointGeometry.GEO13_RCF.coordinateTopology
    rw [← htop]
  obtain ⟨d, hd, hc⟩ := decomposition_for_set ho hX
  obtain ⟨hclasses, hrepr, _⟩ := components_of_decomposition ho hd hc
  have eqClass (x : X) : pathClass E X x.val = Subtype.val '' connectedComponent x := by
    obtain ⟨_, _, _, hcl, hx⟩ := hclasses x.val x.property
    have hcl' : IsClopen ((Subtype.val : X → Fin n → ℝ) ⁻¹' pathClass E X x.val) := by
      have hh := hcl
      change @IsClopen X
        (TopologicalSpace.induced Subtype.val (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n))
        (Subtype.val ⁻¹' pathClass E X x.val) at hh
      rw [← hcoord] at hh
      exact hh
    apply subset_antisymm
    · intro y hy
      obtain ⟨γ, ⟨hcont, _⟩, hm, h0, h1⟩ := (show Reaches E X x.val y from hy)
      rw [← hcoord, ← htop] at hcont
      let g : UnitInterval ℝ → X := fun t => ⟨γ t, hm t⟩
      have hg : Continuous g := hcont.subtype_mk _
      let : PreconnectedSpace (UnitInterval ℝ) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      have hxg : g start = x := Subtype.ext h0
      have hyg : (g finish).val = y := h1
      exact ⟨g finish, (isPreconnected_range hg).subset_connectedComponent
        ⟨start, hxg⟩ ⟨finish, rfl⟩, hyg⟩
    · rintro y ⟨z, hz, rfl⟩
      exact hcl'.connectedComponent_subset (show x ∈ _ from hx) hz
  constructor
  · intro hC
    obtain ⟨x, hx, rfl⟩ := hrepr C hC
    exact ⟨⟨x, hx⟩, eqClass ⟨x, hx⟩⟩
  · rintro ⟨x, rfl⟩
    rw [← eqClass x]
    exact (hclasses x.val x.property).1

end JointGeometry.GEO13
