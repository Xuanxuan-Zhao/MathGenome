import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Curve
import Mathlib.Topology.Algebra.Order.Field

namespace JointGeometry.GEO13

open Set FirstOrder Filter Topology
open Specs.JointGeometry.GEO13_Curve

set_option linter.style.haveILetI false

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

open private D dCongr dPull dAnd dNot dEx dFiniteAll dScalarSection dSingleton nhds_openBox
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dRingEq dExistsScalar dOr from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice
open private dIoi' dIoo' dMember from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MonotoneInterval

private local instance : E.language.Structure F := E.interpretation
private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩
private local instance : Ring.CompatibleRing F := Ring.compatibleRingOfRing F

private theorem dTermLt {ι : Type*} (t s : Language.ring.Term ι) :
    D E (fun z => t.realize z < s.realize z) := by
  apply dCongr (dNot (P := fun z => s.realize z ≤ t.realize z) ?_)
    (fun _ => not_le.symm)
  letI := orderedRingStructure F
  let incl : Language.ring →ᴸ orderedRingLanguage := Language.LHom.sumInl
  have h : (∅ : Set F).Definable orderedRingLanguage {z | s.realize z ≤ t.realize z} := by
    apply Set.empty_definable_iff.mpr
    refine ⟨(Language.leSymb : orderedRingLanguage.Relations 2).formula₂
      (incl.onTerm s) (incl.onTerm t), ?_⟩
    ext z
    rw [mem_ofPred_eq, mem_ofPred, Language.Formula.realize_rel₂]
    change (s.realize z ≤ t.realize z) ↔
      ((incl.onTerm s).realize z ≤ (incl.onTerm t).realize z)
    rw [Language.LHom.realize_onTerm, Language.LHom.realize_onTerm]
  letI : E.inclusion.IsExpansionOn F := E.preserves
  exact (h.map_expansion E.inclusion).mono (empty_subset _)

private theorem dNear {ι : Type*} (y t : ι) (a : F) :
    D E (fun z => a - z t < z y ∧ z y < a + z t) := by
  let p : Language.ring.Term (ι ⊕ Fin 1) := .var (.inr 0)
  let q : Language.ring.Term (ι ⊕ Fin 1) := .var (.inl y)
  let r : Language.ring.Term (ι ⊕ Fin 1) := .var (.inl t)
  apply dCongr (dScalarSection (dAnd (dTermLt (E := E) p (q + r)) (dTermLt q (p + r))) a)
  intro z
  simp [p, q, r, Ring.realize_add, sub_lt_iff_lt_add]

private theorem dScaled {ι : Type*} (r t : ι) (η : F) :
    D E (fun z => z r = η * z t) := by
  let p : Language.ring.Term (ι ⊕ Fin 1) := .var (.inl r)
  let q : Language.ring.Term (ι ⊕ Fin 1) := .var (.inr 0)
  let s : Language.ring.Term (ι ⊕ Fin 1) := .var (.inl t)
  simpa [p, q, s, Ring.realize_mul] using
    (dScalarSection (dRingEq (E := E) p (q * s)) η)

omit [IsRealClosed F] in
private theorem nearPoint {n : ℕ} {X : Set (Fin n → F)} {a : Fin n → F}
    (ha : a ∈ closure X) {t : F} (ht : 0 < t) :
    ∃ y ∈ X, y ∈ boxAround a t := by
  have hm : boxAround a t ∈ 𝓝 a := by
    apply (nhds_openBox a).mem_iff.mpr
    refine ⟨Sum.elim (fun k => a k - t) (fun k => a k + t), ?_, ?_⟩
    · exact fun k => ⟨sub_lt_self _ ht, lt_add_of_pos_right _ ht⟩
    · exact Subset.rfl
  obtain ⟨y, hyBox, hyX⟩ := mem_closure_iff_nhds.mp ha _ hm
  exact ⟨y, hyX, hyBox⟩

private theorem nearSelection {n : ℕ} {X : Set (Fin n → F)} {a : Fin n → F}
    (ho : IsOMinimal E) (hX : Definable E X) (ha : a ∈ closure X) :
    ∃ δ : F → (Fin n → F),
      D E (fun z : Fin 1 ⊕ Fin n → F =>
        0 < z (.inl 0) ∧ z ∘ Sum.inr = δ (z (.inl 0))) ∧
      ∀ t > 0, δ t ∈ X ∧ δ t ∈ boxAround a t := by
  classical
  let s : Set (Fin 1 → F) := {x | 0 < x 0}
  let R : Set (Fin 1 ⊕ Fin n → F) :=
    {z | z ∘ Sum.inr ∈ X ∧ z ∘ Sum.inr ∈ boxAround a (z (.inl 0))}
  have hR : Definable E R :=
    dAnd (dPull hX Sum.inr) (dFiniteAll fun k : Fin n => dNear (Sum.inr k : Fin 1 ⊕ Fin n) (.inl 0) (a k))
  obtain ⟨f, hf, hmem⟩ := definable_choice E ho (s := s) (r := R) (dIoi' E 0) hR (by
    intro x hx
    exact nearPoint ha hx)
  let δ (t : F) : Fin n → F := if ht : 0 < t then f ⟨fun _ => t, ht⟩ else a
  have δ_pos (t : F) (ht : 0 < t) : δ t = f ⟨fun _ => t, ht⟩ := dite_eq_left ht
  refine ⟨δ, dCongr hf ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨hz, he⟩
      refine ⟨⟨fun _ => z (.inl 0), hz⟩, funext (fun j => Fin.eq_zero j ▸ rfl), ?_⟩
      simpa only [δ_pos _ hz] using he
    · rintro ⟨x, hx, hy⟩
      have hz : 0 < z (.inl 0) := by
        rw [show z (.inl 0) = x.val 0 from congrFun hx 0]
        exact x.property
      have he : (⟨fun _ => z (.inl 0), hz⟩ : s) = x := Subtype.ext (by
        funext j
        exact Fin.eq_zero j ▸ congrFun hx 0)
      exact ⟨hz, (δ_pos _ hz).symm ▸ he.symm ▸ hy⟩
  · intro t ht
    rw [δ_pos t ht]
    exact hmem ⟨fun _ => t, ht⟩

private theorem dCoordinateGraph {n : ℕ} {δ : F → (Fin n → F)}
    (hδ : D E (fun z : Fin 1 ⊕ Fin n → F =>
      0 < z (.inl 0) ∧ z ∘ Sum.inr = δ (z (.inl 0)))) (k : Fin n) :
    D E (fun z : Fin 2 → F => z 0 ∈ Ioi 0 ∧ δ (z 0) k = z 1) := by
  let shift : Fin 1 ⊕ Fin n → Fin 2 ⊕ Fin n := Sum.elim (fun _ => .inl 0) Sum.inr
  have he : D E (fun z : Fin 2 ⊕ Fin n → F => z (.inr k) = z (.inl 1)) :=
    dRingEq (.var _) (.var _)
  apply dCongr (dEx (dAnd (dPull hδ shift) he))
  intro z
  change (0 < z 0 ∧ δ (z 0) k = z 1) ↔
    ∃ y : Fin n → F, (0 < z 0 ∧ y = δ (z 0)) ∧ y k = z 1
  constructor
  · rintro ⟨hz, heq⟩
    exact ⟨_, ⟨hz, rfl⟩, heq⟩
  · rintro ⟨_, ⟨hz, rfl⟩, heq⟩
    exact ⟨hz, heq⟩

private theorem continuousOn_initial_interval {n : ℕ} {δ : F → (Fin n → F)}
    (ho : IsOMinimal E)
    (hδ : D E (fun z : Fin 1 ⊕ Fin n → F =>
      0 < z (.inl 0) ∧ z ∘ Sum.inr = δ (z (.inl 0)))) :
    ∃ η : F, 0 < η ∧ ∀ k : Fin n, ContinuousOn (fun t => δ t k) (Ioo 0 η) := by
  classical
  have hcut (k : Fin n) := (monotonicity_and_one_sided_limits E ho
    (s := Ioi 0) (f := fun t => δ t k) inferInstance (dCoordinateGraph hδ k)).1
  choose cuts hpos hcont using hcut
  -- A single initial interval must avoid the cuts for every coordinate.
  let allCuts : Finset F := insert 1 (Finset.univ.biUnion cuts)
  have hne : allCuts.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let η := allCuts.min' hne
  have hη : 0 < η := by
    have hm := allCuts.min'_mem hne
    rw [Finset.mem_insert, Finset.mem_biUnion] at hm
    rcases hm with h | ⟨k, _, hk⟩
    · rw [show η = 1 from h]
      exact zero_lt_one
    · exact hpos k hk
  refine ⟨η, hη, fun k => (hcont k _ (nonempty_Ioo.mpr hη) inferInstance ?_).1⟩
  intro t ht
  refine ⟨ht.1, fun hc => ht.2.not_ge (Finset.min'_le _ _ ?_)⟩
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hc⟩)

private theorem dRescaledGraph {n : ℕ} {a : Fin n → F} {δ : F → (Fin n → F)}
    (hδ : D E (fun z : Fin 1 ⊕ Fin n → F =>
      0 < z (.inl 0) ∧ z ∘ Sum.inr = δ (z (.inl 0)))) {η : F} (hη : 0 < η) :
    Definable E {z : Fin 1 ⊕ Fin n → F | ∃ t : Ico (0 : F) 1,
      z (.inl 0) = t.val ∧ z ∘ Sum.inr = if t.val = 0 then a else δ (η * t.val)} := by
  classical
  let shift : Fin 1 ⊕ Fin n → (Fin 1 ⊕ Fin n) ⊕ Fin 1 :=
    Sum.elim (fun _ => .inr 0) (fun k => .inl (.inr k))
  have hscaled : D E (fun z : Fin 1 ⊕ Fin n → F =>
      ∃ r : F, (0 < r ∧ z ∘ Sum.inr = δ r) ∧ r = η * z (.inl 0)) :=
    dExistsScalar (dAnd (dPull hδ shift) (dScaled (Sum.inr 0 : (Fin 1 ⊕ Fin n) ⊕ Fin 1) (.inl (.inl 0)) η))
  have hzero : D E (fun z : Fin 1 ⊕ Fin n → F => z (.inl 0) = 0 ∧ z ∘ Sum.inr = a) :=
    dAnd (dPull (dSingleton E 0) (fun _ => (Sum.inl 0 : Fin 1 ⊕ Fin n)))
      (dCongr (dFiniteAll (fun k : Fin n => dPull (dSingleton E (a k)) (fun _ => (Sum.inr k : Fin 1 ⊕ Fin n))))
        (fun _ => funext_iff))
  apply dCongr (dOr hzero (dAnd (dMember (dIoo' E 0 1) (.inl 0)) hscaled))
  intro z
  constructor
  · rintro ⟨t, ht, hz⟩
    by_cases h : t.val = 0
    · exact Or.inl ⟨ht.trans h, by simpa [h] using hz⟩
    · have hp : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm h)
      have hdom : z (.inl 0) ∈ Ioo (0 : F) 1 := ht.symm ▸ ⟨hp, t.property.2⟩
      exact Or.inr ⟨hdom, η * t.val, ⟨mul_pos hη hp, by simpa [h] using hz⟩, by rw [ht]⟩
  · rintro (⟨h0, hz⟩ | ⟨ht, r, ⟨_, hz⟩, rfl⟩)
    · exact ⟨⟨0, le_rfl, zero_lt_one⟩, h0, by simpa using hz⟩
    · exact ⟨⟨z (.inl 0), ht.1.le, ht.2⟩, rfl, by simpa [ht.1.ne'] using hz⟩

/-- Select points in shrinking coordinate boxes, then restrict and rescale the selection. -/
theorem definable_curve_selection : curveSelectionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n X a hX ha
  classical
  obtain ⟨δ, hδ, hnear⟩ := nearSelection ho hX ha
  obtain ⟨η, hη, hcont⟩ := continuousOn_initial_interval ho hδ
  let γ (t : Ico (0 : F) 1) : Fin n → F := if t.val = 0 then a else δ (η * t.val)
  have γ_zero : γ ⟨0, le_rfl, zero_lt_one⟩ = a := ite_eq_left rfl
  have γ_pos (t : Ico (0 : F) 1) (ht : 0 < t.val) : γ t = δ (η * t.val) := ite_eq_right ht.ne'
  have hc : Continuous (fun t : Ico (0 : F) 1 => η * t.val) :=
    continuous_const.mul continuous_subtype_val
  refine ⟨γ, ?_, dRescaledGraph (a := a) hδ hη, γ_zero,
    fun t ht => γ_pos t ht ▸ (hnear _ (mul_pos hη ht)).1⟩
  apply continuous_pi
  intro k
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t.val = 0
  · -- The box estimate bounds each coordinate as the parameter tends to zero.
    have he : t = ⟨0, le_rfl, zero_lt_one⟩ := Subtype.ext ht
    subst t
    rw [ContinuousAt, γ_zero]
    refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
    · have hsmall : ∀ᶠ x in 𝓝 (⟨0, le_rfl, zero_lt_one⟩ : Ico (0 : F) 1),
          η * x.val < a k - b :=
        hc.continuousAt.eventually_lt continuousAt_const (by simpa using sub_pos.mpr hb)
      filter_upwards [hsmall] with x hx
      by_cases hx0 : x.val = 0
      · simpa [γ, hx0] using hb
      · have hp := lt_of_le_of_ne x.property.1 (Ne.symm hx0)
        rw [γ_pos x hp]
        have hbound := ((hnear _ (mul_pos hη hp)).2 k).1
        linarith
    · have hsmall : ∀ᶠ x in 𝓝 (⟨0, le_rfl, zero_lt_one⟩ : Ico (0 : F) 1),
          η * x.val < b - a k :=
        hc.continuousAt.eventually_lt continuousAt_const (by simpa using sub_pos.mpr hb)
      filter_upwards [hsmall] with x hx
      by_cases hx0 : x.val = 0
      · simpa [γ, hx0] using hb
      · have hp := lt_of_le_of_ne x.property.1 (Ne.symm hx0)
        rw [γ_pos x hp]
        have hbound := ((hnear _ (mul_pos hη hp)).2 k).2
        linarith
  · have hp := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have hm : η * t.val ∈ Ioo 0 η :=
      ⟨mul_pos hη hp, by simpa only [mul_one] using mul_lt_mul_of_pos_left t.property.2 hη⟩
    have hf : ContinuousAt (fun x : Ico (0 : F) 1 => δ (η * x.val) k) t :=
      ContinuousAt.comp_of_eq ((hcont k).continuousAt (isOpen_Ioo.mem_nhds hm))
        hc.continuousAt rfl
    apply hf.congr
    filter_upwards [continuousAt_const.eventually_lt continuous_subtype_val.continuousAt hp] with x hx
    exact congrFun (γ_pos x hx) k |>.symm

end JointGeometry.GEO13
