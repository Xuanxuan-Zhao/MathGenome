import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.DoubleObstruction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.HomotopyTransport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.EMetricSpace.Paracompact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Geo0702.DoubleObstruction

open Set CategoryTheory HomologicalComplex TopologicalSpace
open P202Specs.SmallChainHomology
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Spin.Lifts
open CoverComplex.Spec Augmentation.Spec CoverComparison.Spec Spec
open scoped BigOperators

universe u

/-- A two-sheeted homomorphism with central kernel determines the sign
representation used in the obstruction calculation. -/
def centralDoubleCoverOfEvenlyCovered {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (κ : G →* H) (hc : Continuous κ)
    (he : ∀ h, IsEvenlyCovered κ h (Fin 2))
    (hk : ∀ g ∈ κ.ker, ∀ x, Commute g x) : CentralDoubleCover κ := by
  classical
  let e : Fin 2 ≃ κ.ker := (he 1).fiberHomeomorph.toEquiv
  let a := e.symm 1
  let b := e (1 - a)
  have hb : b ≠ 1 := by
    intro h
    have h' : 1 - a = a := e.injective (h.trans (e.apply_symm_apply 1).symm)
    exact (by decide : ∀ j : Fin 2, 1 - j ≠ j) a h'
  have exhaust (x : κ.ker) : x = 1 ∨ x = b := by
    suffices h : e.symm x = a ∨ e.symm x = 1 - a by
      rcases h with h | h
      · exact Or.inl (e.symm.injective h)
      · exact Or.inr (e.symm.injective (h.trans (e.symm_apply_apply _).symm))
    exact (by decide : ∀ j p : Fin 2, p = j ∨ p = 1 - j) a (e.symm x)
  have hb₂ : b * b = 1 := by
    rcases exhaust (b * b) with h | h
    · exact h
    · have h' : b * b = 1 * b := h.trans (one_mul b).symm
      exact (hb (mul_right_cancel h')).elim
  let s (n : ZMod 2) := if n = 0 then (1 : κ.ker) else b
  have s0 : s 0 = 1 := ite_eq_left rfl
  have s1 : s 1 = b := ite_eq_right (by decide)
  have hsum (x y : ZMod 2) : s (x + y) = s x * s y := by
    fin_cases x <;> fin_cases y
    · change s (0+0) = s 0 * s 0
      simp [s0]
    · change s (0+1) = s 0 * s 1
      simp [s0]
    · change s (1+0) = s 1 * s 0
      simp [s0]
    · change s (1+1) = s 1 * s 1
      rw [show (1+1 : ZMod 2) = 0 by decide, s0, s1, hb₂]
  have hinj : Function.Injective s := by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · exact (hb (s1.symm.trans (h.symm.trans s0))).elim
    · exact (hb (s1.symm.trans (h.trans s0))).elim
    · rfl
  let m : Multiplicative (ZMod 2) →* G :=
    { toFun := fun n => (s (Multiplicative.toAdd n)).val
      map_one' := congrArg Subtype.val s0
      map_mul' := fun x y => congrArg Subtype.val (hsum x.toAdd y.toAdd) }
  refine ⟨hc, he, m, ?_, ?_, ?_⟩
  · intro x y h
    exact hinj (Subtype.ext h)
  · ext g
    constructor
    · rintro ⟨n, rfl⟩
      exact (s (Multiplicative.toAdd n)).property
    · intro hg
      rcases exhaust ⟨g, hg⟩ with h | h
      · exact ⟨1, congrArg Subtype.val (s0.trans h.symm)⟩
      · exact ⟨Multiplicative.ofAdd 1, congrArg Subtype.val (s1.trans h.symm)⟩
  · intro x g
    exact hk _ (s x.toAdd).property g

section Signs

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {κ : G →* H} (D : CentralDoubleCover κ)

include D in
private theorem covering : IsCoveringMap κ :=
  fun h => (D.evenlyCovered h).of_fiber_homeomorph (D.evenlyCovered h).fiberHomeomorph

local notation "ε" => fun (a : ZMod 2) => D.sign (Multiplicative.ofAdd a)

private theorem sign_injective : Function.Injective ε :=
  D.injective_sign

private theorem sign_add (a b : ZMod 2) : ε (a + b) = ε a * ε b :=
  D.sign.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)

private theorem sign_comm (a : ZMod 2) (g : G) : ε a * g = g * ε a :=
  (D.central_sign _ g).eq

private theorem sign_projects (a : ZMod 2) : κ (ε a) = 1 := by
  apply MonoidHom.mem_ker.mp
  rw [← D.range_sign]
  exact ⟨_, rfl⟩

private theorem sign_ratio {a b : G} (h : κ a = κ b) :
    ∃ c : ZMod 2, a = ε c * b := by
  have hker : a * b⁻¹ ∈ κ.ker := by
    simp [MonoidHom.mem_ker, h]
  rw [← D.range_sign] at hker
  obtain ⟨c, hc⟩ := hker
  refine ⟨Multiplicative.toAdd c, ?_⟩
  change a = D.sign c * b
  rw [hc, inv_mul_cancel_right]

private theorem constant_ratio [IsTopologicalGroup G] {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (f g : C(X, G)) (h : ∀ x, κ (f x) = κ (g x)) (x₀ : X) :
    ∃ a : ZMod 2, ∀ x, f x = ε a * g x := by
  obtain ⟨a, ha⟩ := sign_ratio D (h x₀)
  have e := (covering D).eq_of_comp_eq (g₂ := fun x => ε a * g x) f.continuous
    (continuous_const.mul g.continuous) (by funext x; simp [Function.comp, h x, sign_projects D]) x₀ ha
  exact ⟨a, congrFun e⟩

private theorem associate_signs {a b c d e f : G} {p q r s : ZMod 2}
    (h₁ : a*b = ε p*c) (h₂ : c*d = ε q*e)
    (h₃ : b*d = ε r*f) (h₄ : a*f = ε s*e) :
    r + s = q + p := by
  have hleft : (a*b)*d = ε (p+q)*e := by
    rw [h₁, mul_assoc, h₂, sign_add, mul_assoc]
  have hright : a*(b*d) = ε (r+s)*e := by
    rw [h₃, ← mul_assoc, ← sign_comm D r a, mul_assoc, h₄, sign_add, mul_assoc]
  rw [mul_assoc, hright] at hleft
  exact (sign_injective D (mul_right_cancel hleft)).trans (add_comm p q)

end Signs

section Nerve

variable {Y I : Type u} [TopologicalSpace Y] [LinearOrder I]
  {U : OpenCover (TopCat.of Y) I}

local notation "A" => AbsolutePair (TopCat.of Y)
local notation "δ" => nerveD (P := A) (ZMod 2) U

private theorem nerveD_value {p : ℕ} (a : Cochain U p) (t : Tuple I (p+1))
    (ht : (intersection (P := A) U t).Nonempty) :
    (δ p a).val t = ∑ i : Fin (p+2), a.val (delete t i) := by
  let ev : Cochain U (p+1) →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj t).comp (Nerve (ZMod 2) A U (p+1)).subtype
  change ev (δ p a) = _
  simp only [nerveD, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, map_smul]
  have hneg : (-1 : ZMod 2) = 1 := ZMod.neg_eq_self_mod_two 1
  rw [hneg, one_pow, one_smul]
  exact ite_eq_left ht

private theorem facePoint {p : ℕ} (t : Tuple I (p+1))
    (x : intersection (P := A) U t) (j : Fin (p+2)) :
    x.val ∈ intersection (P := A) U (delete t j) :=
  Set.mem_iInter.mpr fun k => Set.mem_iInter.mp x.property (j.succAbove k)

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] {κ : G →* H} (D : CentralDoubleCover κ)
  {C : Cocycle (gluingCover U) H} (L : LiftedTransitions C κ)

private theorem exists_defect (hU : GoodCover U) (t : Tuple I 2)
    (ht : (intersection (P := A) U t).Nonempty) :
    ∃ a : ZMod 2, ∀ x : intersection (P := A) U t,
      let h := Set.mem_iInter.mp x.property
      L.s (t 0) (t 1) ⟨x.val, h 0, h 1⟩ * L.s (t 1) (t 2) ⟨x.val, h 1, h 2⟩ =
        D.sign (Multiplicative.ofAdd a) * L.s (t 0) (t 2) ⟨x.val, h 0, h 2⟩ := by
  letI := hU 2 t ht
  let incl (i j : Fin 3) : C(intersection (P := A) U t, ↥(U.sets (t i) ∩ U.sets (t j))) :=
    ⟨fun x => ⟨x.val, Set.mem_iInter.mp x.property i, Set.mem_iInter.mp x.property j⟩,
      continuous_subtype_val.subtype_mk _⟩
  let f := ((L.s (t 0) (t 1)).comp (incl 0 1)) * ((L.s (t 1) (t 2)).comp (incl 1 2))
  let g := (L.s (t 0) (t 2)).comp (incl 0 2)
  apply constant_ratio D f g _ ⟨ht.choose, ht.choose_spec⟩
  intro x
  change κ (L.s _ _ _ * L.s _ _ _) = κ (L.s _ _ _)
  rw [map_mul, L.projects, L.projects, L.projects]
  exact C.mul _ _ _ x.val (Set.mem_iInter.mp x.property 0)
    (Set.mem_iInter.mp x.property 1) (Set.mem_iInter.mp x.property 2)

omit [IsTopologicalGroup G] in
private theorem defect_unique {z w : Cochain U 2}
    (hz : IsDefect D L z) (hw : IsDefect D L w) : z = w := by
  apply Subtype.ext
  funext t
  by_cases h : (intersection (P := A) U t).Nonempty
  · obtain ⟨x, hx⟩ := h
    exact sign_injective D (mul_right_cancel ((hz t ⟨x, hx⟩).symm.trans (hw t ⟨x, hx⟩)))
  · exact (z.property t h).trans (w.property t h).symm

omit [IsTopologicalGroup G] in
private theorem defect_closed {z : Cochain U 2} (hz : IsDefect D L z) :
    δ 2 z = 0 := by
  apply Subtype.ext
  funext t
  by_cases ht : (intersection (P := A) U t).Nonempty
  · rw [nerveD_value z t ht]
    obtain ⟨x, hx⟩ := ht
    let y : intersection (P := A) U t := ⟨x, hx⟩
    let h := Set.mem_iInter.mp hx
    let s (i j : Fin 4) := L.s (t i) (t j) ⟨x, h i, h j⟩
    let v (i : Fin 4) := z.val (delete t i)
    have h₁ : s 0 1 * s 1 2 = D.sign (Multiplicative.ofAdd (v 3)) * s 0 2 :=
      hz (delete t 3) ⟨x, facePoint t y 3⟩
    have h₂ : s 0 2 * s 2 3 = D.sign (Multiplicative.ofAdd (v 1)) * s 0 3 :=
      hz (delete t 1) ⟨x, facePoint t y 1⟩
    have h₃ : s 1 2 * s 2 3 = D.sign (Multiplicative.ofAdd (v 0)) * s 1 3 :=
      hz (delete t 0) ⟨x, facePoint t y 0⟩
    have h₄ : s 0 1 * s 1 3 = D.sign (Multiplicative.ofAdd (v 2)) * s 0 3 :=
      hz (delete t 2) ⟨x, facePoint t y 2⟩
    have hv := associate_signs D h₁ h₂ h₃ h₄
    change (∑ i : Fin 4, v i) = 0
    rw [Fin.sum_univ_four]
    calc
      _ = (v 0 + v 2) + (v 1 + v 3) := by abel
      _ = (v 1 + v 3) + (v 1 + v 3) := by rw [hv]
      _ = 0 := by nth_rw 1 [← ZMod.neg_eq_self_mod_two (v 1 + v 3)]; exact neg_add_cancel _
  · exact (δ 2 z).property t ht

theorem defect : defectType.{u} := by
  intro G H Y I _ _ _ _ _ _ _ κ D U hU C L
  classical
  let z : Cochain U 2 := ⟨fun t => if h : (intersection (P := AbsolutePair (TopCat.of Y)) U t).Nonempty then
    (exists_defect D L hU t h).choose else 0, fun t ht => dite_eq_right ht⟩
  have hz : IsDefect D L z := by
    intro t x
    have h : (intersection (P := AbsolutePair (TopCat.of Y)) U t).Nonempty := ⟨x.val, x.property⟩
    have e : z.val t = (exists_defect D L hU t h).choose := dite_eq_left h
    rw [e]
    exact (exists_defect D L hU t h).choose_spec x
  exact ⟨z, ⟨hz, defect_closed D L hz⟩, fun w hw => defect_unique D L hw.1 hz⟩

end Nerve

section LocalLifts

variable {Y I : Type u} [TopologicalSpace Y] [LinearOrder I]
  {U : OpenCover (TopCat.of Y) I}

private def singletonTuple (i : I) : Tuple I 0 :=
  OrderEmbedding.ofStrictMono (fun _ : Fin 1 => i) (fun a b h => (h.ne (Fin.ext (by omega))).elim)

private def pairTuple {i j : I} (h : i < j) : Tuple I 1 :=
  OrderEmbedding.ofStrictMono ![i, j] (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro a
    fin_cases a
    exact h)

private theorem singletonIntersection (i : I) :
    intersection (P := AbsolutePair (TopCat.of Y)) U (singletonTuple i) = U.sets i := by
  ext x
  rw [intersection, Set.mem_iInter]
  exact ⟨fun h => h 0, fun h a => by fin_cases a; exact h⟩

private theorem pairIntersection {i j : I} (h : i < j) :
    intersection (P := AbsolutePair (TopCat.of Y)) U (pairTuple h) = U.sets i ∩ U.sets j := by
  ext x
  constructor
  · intro hx
    exact ⟨Set.mem_iInter.mp hx 0, Set.mem_iInter.mp hx 1⟩
  · intro hx
    apply Set.mem_iInter.mpr
    intro k
    fin_cases k
    · exact hx.1
    · exact hx.2

private theorem contractibleMember (hU : GoodCover U) (i : I) (h : (U.sets i).Nonempty) :
    ContractibleSpace (U.sets i) := by
  have he := singletonIntersection (U := U) i
  exact he ▸ hU 0 (singletonTuple i) (he.symm ▸ h)

private theorem contractibleOverlap (hU : GoodCover U) {i j : I}
    (h : (U.sets i ∩ U.sets j).Nonempty) : ContractibleSpace ↥(U.sets i ∩ U.sets j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have he := pairIntersection (U := U) hij
    exact he ▸ hU 1 (pairTuple hij) (he.symm ▸ h)
  · exact (inter_self (U.sets i)).symm ▸
      contractibleMember hU i (by simpa only [inter_self] using h)
  · have he := (pairIntersection (U := U) hji).trans (inter_comm _ _)
    exact he ▸ hU 1 (pairTuple hji) (he.symm ▸ h)

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] {κ : G →* H} (D : CentralDoubleCover κ)

include D in
omit [IsTopologicalGroup G] in
private theorem continuousMapLift {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (hX : Nonempty X → ContractibleSpace X) (f : C(X, H)) :
    ∃ g : C(X, G), ∀ x, κ (g x) = f x := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨ContinuousMap.const X 1, fun x => (h.false x).elim⟩
  | inr h =>
    letI := hX h
    let x := h.some
    let g := (D.evenlyCovered (f x)).fiberHomeomorph 0
    obtain ⟨g', ⟨_, hg⟩, _⟩ :=
      (covering D).existsUnique_continuousMap_lifts f x g.val g.property
    exact ⟨g', congrFun hg⟩

private theorem cocycle_reverse {I Y K : Type u} [TopologicalSpace Y] [TopologicalSpace K]
    [Group K] {U : Cover I Y} (C : Cocycle U K) (i j : I) (x : Y)
    (hi : x ∈ U.U i) (hj : x ∈ U.U j) :
    C.g j i ⟨x, hj, hi⟩ = (C.g i j ⟨x, hi, hj⟩)⁻¹ := by
  have h := C.mul i j i x hi hj hi
  rw [C.one i x hi] at h
  exact eq_inv_of_mul_eq_one_right h

include D in
private theorem liftedTransitions_exist [LocallyPathConnectedSpace Y]
    (hU : GoodCover U) (C : Cocycle (gluingCover U) H) :
    Nonempty (LiftedTransitions C κ) := by
  classical
  have h (i j : I) : ∃ g : C(↥(U.sets i ∩ U.sets j), G), ∀ x, κ (g x) = C.g i j x := by
    letI : LocallyPathConnectedSpace ↥((gluingCover U).U i ∩ (gluingCover U).U j) :=
      ((U.isOpen i).inter (U.isOpen j)).locallyPathConnectedSpace
    exact continuousMapLift D (fun ⟨x⟩ => contractibleOverlap hU ⟨x.val, x.property⟩)
      ⟨C.g i j, C.continuous_g i j⟩
  let flip (i j : I) : C(↥(U.sets i ∩ U.sets j), ↥(U.sets j ∩ U.sets i)) :=
    ⟨fun x => ⟨x.val, x.property.2, x.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let s (i j : I) : C(↥(U.sets i ∩ U.sets j), G) :=
    if i < j then (h i j).choose
    else if j < i then ((h j i).choose.comp (flip i j))⁻¹
    else ContinuousMap.const _ 1
  refine ⟨⟨s, ?_, ?_, ?_⟩⟩
  · intro i j x
    rcases lt_trichotomy i j with hij | rfl | hji
    · simpa [s, hij] using (h i j).choose_spec x
    · obtain ⟨x, hx, _⟩ := x
      simpa [s] using (C.one i x hx).symm
    · have hh := (h j i).choose_spec (flip i j x)
      simp only [s, not_lt_of_gt hji, hji, ↓reduceIte, ContinuousMap.inv_apply,
        ContinuousMap.comp_apply, map_inv, hh]
      exact (cocycle_reverse C j i x.val x.property.2 x.property.1).symm
  · intro i x hi
    simp [s]
  · intro i j x hi hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [s, hij, not_lt_of_gt hij, flip]
    · simp [s]
    · simp [s, hji, not_lt_of_gt hji, flip]

end LocalLifts

section ChangeOfLifts

variable {Y I G H : Type u} [TopologicalSpace Y] [LinearOrder I] [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
  {κ : G →* H} (D : CentralDoubleCover κ) {U : OpenCover (TopCat.of Y) I}
  {C : Cocycle (gluingCover U) H}

local notation "A" => AbsolutePair (TopCat.of Y)
local notation "δ" => nerveD (P := A) (ZMod 2) U
local notation "ε" => fun (a : ZMod 2) => D.sign (Multiplicative.ofAdd a)

omit [IsTopologicalGroup G] in
private theorem change_sign {a b c : G} {p q r z : ZMod 2} (h : a*b = ε z*c) :
    (ε p * a) * (ε q * b) = ε (z + (r+q+p)) * (ε r * c) := by
  have hh : r + r = 0 := by
    nth_rw 1 [← ZMod.neg_eq_self_mod_two r]
    exact neg_add_cancel r
  calc
    _ = ε p * (a * ε q) * b := by simp only [mul_assoc]
    _ = ε (p + q) * (a * b) := by rw [← sign_comm D q a, sign_add]; simp only [mul_assoc]
    _ = ε ((p+q)+z) * c := by simp only [h, sign_add, mul_assoc]
    _ = _ := by
      rw [← mul_assoc, ← sign_add]
      congr 2
      calc
        (p+q)+z = (p+q)+z + (r+r) := by rw [hh, add_zero]
        _ = z + (r+q+p) + r := by abel

/-- Changing the lifts of fixed transitions adds the differential of a
one-cochain of signs. -/
theorem changeOfLifts (hU : GoodCover U) (L L' : LiftedTransitions C κ)
    {z z' : Cochain U 2} (hz : IsDefect D L z) (hz' : IsDefect D L' z') :
    ∃ a : Cochain U 1, z' = z + δ 1 a := by
  classical
  have h (t : Tuple I 1) (ht : (intersection (P := A) U t).Nonempty) :
      ∃ b : ZMod 2, ∀ x : intersection (P := A) U t,
        L'.s (t 0) (t 1) ⟨x.val, Set.mem_iInter.mp x.property 0, Set.mem_iInter.mp x.property 1⟩ =
        ε b * L.s (t 0) (t 1)
          ⟨x.val, Set.mem_iInter.mp x.property 0, Set.mem_iInter.mp x.property 1⟩ := by
    letI := hU 1 t ht
    let e : C(intersection (P := A) U t, ↥(U.sets (t 0) ∩ U.sets (t 1))) :=
      ⟨fun x => ⟨x.val, Set.mem_iInter.mp x.property 0, Set.mem_iInter.mp x.property 1⟩,
        continuous_subtype_val.subtype_mk _⟩
    exact constant_ratio D ((L'.s (t 0) (t 1)).comp e) ((L.s (t 0) (t 1)).comp e)
      (fun x => (L'.projects _ _ (e x)).trans (L.projects _ _ (e x)).symm)
      ⟨ht.choose, ht.choose_spec⟩
  let a : Cochain U 1 := ⟨fun t => if ht : (intersection (P := A) U t).Nonempty then
      (h t ht).choose else 0, fun t ht => dite_eq_right ht⟩
  have ha (t : Tuple I 1) (x : intersection (P := A) U t) :
      L'.s (t 0) (t 1) ⟨x.val, Set.mem_iInter.mp x.property 0, Set.mem_iInter.mp x.property 1⟩ =
      ε (a.val t) * L.s (t 0) (t 1)
        ⟨x.val, Set.mem_iInter.mp x.property 0, Set.mem_iInter.mp x.property 1⟩ := by
    have ht : (intersection (P := A) U t).Nonempty := ⟨x.val, x.property⟩
    rw [show a.val t = (h t ht).choose from dite_eq_left ht]
    exact (h t ht).choose_spec x
  refine ⟨a, Subtype.ext (funext fun t => ?_)⟩
  by_cases ht : (intersection (P := A) U t).Nonempty
  · obtain ⟨x, hx⟩ := ht
    let y : intersection (P := A) U t := ⟨x, hx⟩
    let v (i : Fin 3) := a.val (delete t i)
    let s (M : LiftedTransitions C κ) (i j : Fin 3) :=
      M.s (t i) (t j) ⟨x, Set.mem_iInter.mp hx i, Set.mem_iInter.mp hx j⟩
    have e₀ : s L' 1 2 = ε (v 0) * s L 1 2 := ha (delete t 0) ⟨x, facePoint t y 0⟩
    have e₁ : s L' 0 2 = ε (v 1) * s L 0 2 := ha (delete t 1) ⟨x, facePoint t y 1⟩
    have e₂ : s L' 0 1 = ε (v 2) * s L 0 1 := ha (delete t 2) ⟨x, facePoint t y 2⟩
    have hp : s L' 0 1 * s L' 1 2 = ε (z'.val t) * s L' 0 2 := hz' t y
    have hq : s L 0 1 * s L 1 2 = ε (z.val t) * s L 0 2 := hz t y
    have he := change_sign D (p := v 2) (q := v 0) (r := v 1) hq
    rw [← e₂, ← e₀, ← e₁, hp] at he
    change z'.val t = z.val t + (δ 1 a).val t
    rw [nerveD_value a t ⟨x, hx⟩, Fin.sum_univ_three]
    exact (sign_injective D (mul_right_cancel he)).trans (by change _ = z.val t + (v 0 + v 1 + v 2); abel)
  · exact (z'.property t ht).trans ((z + δ 1 a).property t ht).symm

end ChangeOfLifts


section Sections

variable {K Y E : Type u} [Group K] [TopologicalSpace K] [TopologicalSpace Y]
  [TopologicalSpace E] (B : PrincipalBundle K Y E)

private theorem same_fiber (p q : E) (h : B.proj p = B.proj q) :
    ∃! a : K, B.action.act p a = q := by
  obtain ⟨c, _, hc⟩ := B.covers (B.proj p)
  let p' : B.proj ⁻¹' c.baseSet := ⟨p, hc⟩
  let q' : B.proj ⁻¹' c.baseSet := ⟨q, by rw [mem_preimage, ← h]; exact hc⟩
  let a := (c.trivialization p').2⁻¹ * (c.trivialization q').2
  refine ⟨a, ?_, ?_⟩
  · let r : B.proj ⁻¹' c.baseSet :=
      ⟨B.action.act p a, by rw [mem_preimage, B.proj_act]; exact hc⟩
    have e : c.trivialization r = c.trivialization q' := by
      apply Prod.ext
      · apply Subtype.ext
        exact (c.over_base r).trans ((B.proj_act p a).trans (h.trans (c.over_base q').symm))
      · rw [c.equivariant p' a r.property]
        simp [a]
    exact congrArg Subtype.val (c.trivialization.injective e)
  · intro b hb
    have e := c.equivariant p' b (by rw [B.proj_act]; exact hc)
    have ex : (⟨B.action.act p b, by rw [mem_preimage, B.proj_act]; exact hc⟩ : B.proj ⁻¹' c.baseSet) = q' :=
      Subtype.ext hb
    rw [ex] at e
    exact (eq_inv_mul_iff_mul_eq).mpr e.symm

private theorem action_cancel (p : E) {a b : K}
    (h : B.action.act p a = B.action.act p b) : a = b := by
  let q := B.action.act p b
  obtain ⟨c, _, hc⟩ := same_fiber B p q (B.proj_act p b).symm
  exact (hc a h).trans (hc b rfl).symm

/-- The group coordinate carrying one continuous point in a fiber to another. -/
private theorem continuous_difference {X : Type*} [TopologicalSpace X]
    (p q : C(X, E)) (h : ∀ x, B.proj (p x) = B.proj (q x)) :
    ∃ a : C(X, K), ∀ x, B.action.act (p x) (a x) = q x := by
  letI := B.group_topology
  let a (x : X) := (same_fiber B (p x) (q x) (h x)).choose
  have ha (x : X) : B.action.act (p x) (a x) = q x :=
    (same_fiber B (p x) (q x) (h x)).choose_spec.1
  refine ⟨⟨a, ?_⟩, ha⟩
  apply continuous_of_cover_nhds
    (s := fun c : PrincipalChart B.proj B.action => (B.proj ∘ p) ⁻¹' c.baseSet)
  · intro x
    obtain ⟨c, _, hc⟩ := B.covers (B.proj (p x))
    exact ⟨c, (c.isOpen_baseSet.preimage (B.continuous_proj.comp p.continuous)).mem_nhds hc⟩
  · intro c
    rw [continuousOn_iff_continuous_domRestrict]
    let V := (B.proj ∘ p) ⁻¹' c.baseSet
    let b (x : V) : K := (c.trivialization ⟨p x.val, x.property⟩).2
    let d (x : V) : K := (c.trivialization ⟨q x.val, by rw [mem_preimage, ← h x.val]; exact x.property⟩).2
    have hb : Continuous b := continuous_snd.comp
      (c.trivialization.continuous.comp ((p.continuous.comp continuous_subtype_val).subtype_mk _))
    have hd : Continuous d := continuous_snd.comp
      (c.trivialization.continuous.comp ((q.continuous.comp continuous_subtype_val).subtype_mk _))
    refine (hb.inv.mul hd).congr fun x => ?_
    change (b x)⁻¹ * d x = a x.val
    apply inv_mul_eq_of_eq_mul
    have e := c.equivariant ⟨p x.val, x.property⟩ (a x.val)
      (by rw [B.proj_act]; exact x.property)
    have hq : (⟨B.action.act (p x.val) (a x.val), by rw [mem_preimage, B.proj_act]; exact x.property⟩ :
        B.proj ⁻¹' c.baseSet) = ⟨q x.val, by rw [mem_preimage, ← h x.val]; exact x.property⟩ := Subtype.ext (ha x.val)
    rw [hq] at e
    exact e

variable {I : Type u} [LinearOrder I] {U : OpenCover (TopCat.of Y) I}

omit [LinearOrder I] in
private theorem presentation_of_sections
    (s : (i : I) → C(U.sets i, E)) (hs : ∀ i x, B.proj (s i x) = x.val) :
    ∃ A : Presentation B U, A.sectionMap = s := by
  have h (i j : I) : ∃ a : C(↥(U.sets i ∩ U.sets j), K),
      ∀ x : ↥(U.sets i ∩ U.sets j), B.action.act (s i ⟨x.val, x.property.1⟩) (a x) =
        s j ⟨x.val, x.property.2⟩ :=
    continuous_difference B
      ((s i).comp ⟨fun x : ↥(U.sets i ∩ U.sets j) => ⟨x.val, x.property.1⟩,
        continuous_subtype_val.subtype_mk _⟩)
      ((s j).comp ⟨fun x : ↥(U.sets i ∩ U.sets j) => ⟨x.val, x.property.2⟩,
        continuous_subtype_val.subtype_mk _⟩)
      fun x => (hs i ⟨x.val, x.property.1⟩).trans (hs j ⟨x.val, x.property.2⟩).symm
  choose a ha using h
  refine ⟨⟨s, hs, ⟨fun i j => a i j, ?_, ?_, fun i j => (a i j).continuous⟩, ?_⟩, rfl⟩
  · intro i x hi
    exact action_cancel B (s i ⟨x, hi⟩) ((ha i i ⟨x, hi, hi⟩).trans
      (B.action.act_one _).symm)
  · intro i j k x hi hj hk
    apply action_cancel B (s i ⟨x, hi⟩)
    rw [← B.action.act_mul, ha i j ⟨x, hi, hj⟩, ha j k ⟨x, hj, hk⟩, ha i k ⟨x, hi, hk⟩]
  · intro i j x hi hj
    exact (ha i j ⟨x, hi, hj⟩).symm

private theorem presentation_exists [MetrizableSpace Y] (hU : GoodCover U) :
    Nonempty (Presentation B U) := by
  classical
  have h (i : I) : ∃ t : C(U.sets i, E), ∀ x, B.proj (t x) = x.val := by
    cases isEmpty_or_nonempty (U.sets i) with
    | inl _ =>
      let e : U.sets i → E := isEmptyElim
      exact ⟨⟨e, continuous_of_discreteTopology⟩, isEmptyElim⟩
    | inr hi =>
      letI := contractibleMember hU i ⟨hi.some.val, hi.some.property⟩
      letI : MetricSpace (U.sets i) := metrizableSpaceMetric _
      let f : C(U.sets i, Y) := ⟨Subtype.val, continuous_subtype_val⟩
      obtain ⟨e, he, _⟩ := Spin.HomotopyTransport.contractibleTrivialization B f
      let t (x : U.sets i) := e.symm (x, 1)
      refine ⟨⟨fun x => (t x).val.2, continuous_snd.comp (continuous_subtype_val.comp
        (e.symm.continuous.comp (continuous_id.prodMk continuous_const)))⟩, fun x => ?_⟩
      have ht := he (t x)
      rw [show e (t x) = (x, 1) from e.apply_symm_apply _] at ht
      exact (t x).property.symm.trans (congrArg Subtype.val ht.symm)
  choose t ht using h
  exact ⟨(presentation_of_sections B t ht).choose⟩

end Sections


section ChangeOfSections

variable {Y I G H P : Type u} [TopologicalSpace Y] [LinearOrder I] [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace P] [IsTopologicalGroup G]
  {κ : G →* H} (D : CentralDoubleCover κ) {U : OpenCover (TopCat.of Y) I}
  {B : PrincipalBundle H Y P}

local notation "A₀" => AbsolutePair (TopCat.of Y)

/-- The lift of a change of local frame gives a lift of the new transition
system with the same central discrepancies. -/
theorem changeOfSections [LocallyPathConnectedSpace Y] (hU : GoodCover U)
    (A E : Presentation B U) (L : LiftedTransitions A.transitions κ)
    {z : Cochain U 2} (hz : IsDefect D L z) :
    ∃ L' : LiftedTransitions E.transitions κ, IsDefect D L' z := by
  have ha (i : I) := continuous_difference B (A.sectionMap i) (E.sectionMap i)
    (fun x => (A.over_base i x).trans (E.over_base i x).symm)
  choose a ha using ha
  have ha' (i j : I) (x : Y) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) :
      a i ⟨x, hi⟩ * E.transitions.g i j ⟨x, hi, hj⟩ =
        A.transitions.g i j ⟨x, hi, hj⟩ * a j ⟨x, hj⟩ := by
    apply action_cancel B (A.sectionMap i ⟨x, hi⟩)
    rw [← B.action.act_mul, ← B.action.act_mul, ha i ⟨x, hi⟩,
      ← E.section_transition i j x hi hj, ← A.section_transition i j x hi hj,
      ha j ⟨x, hj⟩]
  have hb (i : I) : ∃ b : C(U.sets i, G), ∀ x, κ (b x) = a i x := by
    letI := (U.isOpen i).locallyPathConnectedSpace
    exact continuousMapLift D (fun ⟨x⟩ => contractibleMember hU i ⟨x.val, x.property⟩) (a i)
  choose b hb using hb
  let l (i j : I) : C(↥(U.sets i ∩ U.sets j), U.sets i) :=
    ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let r (i j : I) : C(↥(U.sets i ∩ U.sets j), U.sets j) :=
    ⟨fun x => ⟨x.val, x.property.2⟩, continuous_subtype_val.subtype_mk _⟩
  let s (i j : I) := ((b i).comp (l i j))⁻¹ * L.s i j * (b j).comp (r i j)
  have hs (i j : I) (x : ↥(U.sets i ∩ U.sets j)) :
      s i j x = (b i ⟨x.val, x.property.1⟩)⁻¹ * L.s i j x * b j ⟨x.val, x.property.2⟩ := rfl
  have Hproj i j x : κ (s i j x) = E.transitions.g i j x := by
    rw [hs, map_mul, map_mul, map_inv, hb, hb, L.projects]
    have e := ha' i j x.val x.property.1 x.property.2
    change a i ⟨x.val, x.property.1⟩ * E.transitions.g i j x =
      A.transitions.g i j x * a j ⟨x.val, x.property.2⟩ at e
    rw [mul_assoc, ← e, inv_mul_cancel_left]
  have Hone (i : I) (x : Y) (hi : x ∈ U.sets i) : s i i ⟨x, hi, hi⟩ = 1 := by
    rw [hs, L.one i x hi, mul_one, inv_mul_cancel]
  have Hrev (i j : I) (x : Y) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) :
      s j i ⟨x, hj, hi⟩ = (s i j ⟨x, hi, hj⟩)⁻¹ := by
    rw [hs, hs, L.reverse i j x hi hj]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨⟨s, Hproj, Hone, Hrev⟩, ?_⟩
  intro t x
  let h := Set.mem_iInter.mp x.property
  let v (i : Fin 3) := b (t i) ⟨x.val, h i⟩
  let m (i j : Fin 3) := L.s (t i) (t j) ⟨x.val, h i, h j⟩
  let e := D.sign (Multiplicative.ofAdd (z.val t))
  change (v 0)⁻¹ * m 0 1 * v 1 * ((v 1)⁻¹ * m 1 2 * v 2) =
    e * ((v 0)⁻¹ * m 0 2 * v 2)
  have hd : m 0 1 * m 1 2 = e * m 0 2 := hz t x
  calc
    _ = (v 0)⁻¹ * (m 0 1 * m 1 2) * v 2 := by group
    _ = _ := by rw [hd, ← mul_assoc, ← sign_comm D]; simp only [mul_assoc, e]

/-- Defects from any two local frames on the cover differ by a coboundary. -/
theorem changeOfPresentation [LocallyPathConnectedSpace Y] (hU : GoodCover U)
    (A E : Presentation B U) (L : LiftedTransitions A.transitions κ)
    (M : LiftedTransitions E.transitions κ) {z w : Cochain U 2}
    (hz : IsDefect D L z) (hw : IsDefect D M w) :
    ∃ a : Cochain U 1, w = z + nerveD (P := A₀) (ZMod 2) U 1 a := by
  obtain ⟨L', hL'⟩ := changeOfSections D hU A E L hz
  exact changeOfLifts D hU L' M hL' hw

end ChangeOfSections


section MarkedLifts

variable {G H Y I P : Type u} [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace Y] [TopologicalSpace P] [LinearOrder I]
  [IsTopologicalGroup G] {κ : G →* H} (D : CentralDoubleCover κ)
  {U : OpenCover (TopCat.of Y) I} {B : PrincipalBundle H Y P}

open private point_coord coord_congr coord_act continuous_coord
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

include D in
private theorem glueMarkedLift (A : Presentation B U) (C : Cocycle (gluingCover U) G)
    (hC : ∀ i j x, κ (C.g i j x) = A.transitions.g i j x) :
    Nonempty (LiftObject κ B) := by
  classical
  obtain ⟨Q, tQ, E, F, hF, _, _⟩ := PrincipalGluing.topologicalGluing C
  let base (p : Q) := E.proj p
  let i (p : Q) := (U.covers (base p)).choose
  let h (p : Q) : base p ∈ U.sets (i p) := (U.covers (base p)).choose_spec
  let formula (j : I) (p : Q) (hj : base p ∈ U.sets j) :=
    B.action.act (A.sectionMap j ⟨base p, hj⟩) (κ (F.coord j p hj))
  let mark (p : Q) := formula (i p) p (h p)
  have localFormula (j : I) (p : Q) (hj : base p ∈ U.sets j) : mark p = formula j p hj := by
    let k := i p
    have hp : F.point k ⟨base p, h p⟩ (F.coord k p (h p)) = p :=
      point_coord F k p (h p)
    have he : F.coord j p hj =
        C.g j k ⟨base p, hj, h p⟩ * F.coord k p (h p) := by
      exact (coord_congr F j hp _ hj).symm.trans
        (hF j k (base p) hj (h p) (F.coord k p (h p)))
    change B.action.act (A.sectionMap k ⟨base p, h p⟩) (κ (F.coord k p (h p))) =
      B.action.act (A.sectionMap j ⟨base p, hj⟩) (κ (F.coord j p hj))
    rw [he, map_mul, hC, ← B.action.act_mul, ← A.section_transition j k (base p) hj (h p)]
  have hcont : Continuous mark := by
    apply continuous_of_cover_nhds (s := fun j => E.proj ⁻¹' U.sets j)
    · intro p
      exact ⟨i p, ((U.isOpen _).preimage E.continuous_proj).mem_nhds (h p)⟩
    · intro j
      rw [continuousOn_iff_continuous_domRestrict]
      have hp : Continuous (fun p : E.proj ⁻¹' U.sets j =>
          A.sectionMap j ⟨E.proj p.val, p.property⟩) :=
        (A.sectionMap j).continuous.comp
          ((E.continuous_proj.comp continuous_subtype_val).subtype_mk _)
      have ha : Continuous (fun p : E.proj ⁻¹' U.sets j => κ (F.coord j p.val p.property)) :=
        D.continuous_hom.comp (continuous_coord F j)
      exact (B.continuous_action.comp (hp.prodMk ha)).congr
        fun p => (localFormula j p.val p.property).symm
  refine ⟨⟨Q, tQ, ⟨E, D.continuous_hom, mark, hcont, ?_, ?_⟩⟩⟩
  · intro p
    exact (B.proj_act _ _).trans (A.over_base _ _)
  · intro p g
    have hm : base (E.action.act p g) ∈ U.sets (i p) := by
      change E.proj (E.action.act p g) ∈ U.sets (i p)
      rw [E.proj_act]
      exact h p
    rw [localFormula (i p) _ hm]
    have hc : F.coord (i p) (E.action.act p g) hm = F.coord (i p) p (h p) * g :=
      coord_act F (i p) p (h p) g
    have he : (⟨base (E.action.act p g), hm⟩ : U.sets (i p)) = ⟨base p, h p⟩ :=
      Subtype.ext (E.proj_act p g)
    change B.action.act (A.sectionMap (i p) ⟨base (E.action.act p g), hm⟩)
        (κ (F.coord (i p) (E.action.act p g) hm)) =
      B.action.act (B.action.act (A.sectionMap (i p) ⟨base p, h p⟩)
        (κ (F.coord (i p) p (h p)))) (κ g)
    rw [he, hc, map_mul, B.action.act_mul]

omit [IsTopologicalGroup G] in
private theorem defect_of_markedLift [LocallyPathConnectedSpace Y] (hU : GoodCover U)
    (A : Presentation B U) (Q' : LiftObject κ B) :
    ∃ L : LiftedTransitions A.transitions κ, IsDefect D L 0 := by
  classical
  letI := Q'.topology
  let M := Q'.lift
  have h (i : I) : ∃ t : C(U.sets i, Q'.Total),
      ∀ x, M.mark (t x) = A.sectionMap i x ∧ M.bundle.proj (t x) = x.val := by
    cases isEmpty_or_nonempty (U.sets i) with
    | inl _ =>
      exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, isEmptyElim⟩
    | inr hi =>
      letI := contractibleMember hU i ⟨hi.some.val, hi.some.property⟩
      letI := (U.isOpen i).locallyPathConnectedSpace
      obtain ⟨q, hq⟩ := (Spin.CoverLift.doubleCover M D.evenlyCovered).1 (A.sectionMap i hi.some)
      obtain ⟨t, ht, _⟩ := Spin.CoverLift.contractibleSectionLift M D.evenlyCovered
        (U.sets i) (U.isOpen i) (A.sectionMap i) (A.over_base i) hi.some q hq
      exact ⟨t, ht.2⟩
  choose t ht using h
  obtain ⟨E, hE⟩ := presentation_of_sections M.bundle t (fun i x => (ht i x).2)
  let C := E.transitions
  have hp i j (x : ↥(U.sets i ∩ U.sets j)) : κ (C.g i j x) = A.transitions.g i j x := by
    have hq := E.section_transition i j x.val x.property.1 x.property.2
    rw [hE] at hq
    have hmark := congrArg M.mark hq
    rw [M.equivariant, (ht j _).1, (ht i _).1,
      A.section_transition i j x.val x.property.1 x.property.2] at hmark
    exact (action_cancel B (A.sectionMap i ⟨x.val, x.property.1⟩) hmark).symm
  let L : LiftedTransitions A.transitions κ :=
    ⟨fun i j => ⟨C.g i j, C.continuous_g i j⟩, hp, C.one, cocycle_reverse C⟩
  refine ⟨L, ?_⟩
  intro t' x
  dsimp [IsDefect, L]
  rw [D.sign.map_one, one_mul]
  exact C.mul (t' 0) (t' 1) (t' 2) x.val
    (Set.mem_iInter.mp x.property 0) (Set.mem_iInter.mp x.property 1)
    (Set.mem_iInter.mp x.property 2)

end MarkedLifts


section CorrectedTransitions

private theorem all_triangle_relations {I K : Type*} [LinearOrder I] [Group K]
    (s : I → I → K) (h₁ : ∀ i, s i i = 1) (h₂ : ∀ i j, s j i = (s i j)⁻¹)
    (h₃ : ∀ i j k, i < j → j < k → s i j * s j k = s i k) :
    ∀ i j k, s i j * s j k = s i k := by
  have swap₁ i j k (h : s i j * s j k = s i k) : s j i * s i k = s j k := by
    rw [h₂ i j, ← h, inv_mul_cancel_left]
  have swap₂ i j k (h : s i j * s j k = s i k) : s i k * s k j = s i j := by
    rw [h₂ j k, ← h, mul_inv_cancel_right]
  intro i j k
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact h₃ _ _ _ hij hjk
    · rw [h₁, mul_one]
    · rcases lt_trichotomy i k with hik | rfl | hki
      · exact swap₂ i k j (h₃ _ _ _ hik hkj)
      · rw [h₂ i j, mul_inv_cancel, h₁]
      · exact swap₂ i k j (swap₁ k i j (h₃ _ _ _ hki hij))
  · rw [h₁, one_mul]
  · rcases lt_trichotomy i k with hik | rfl | hki
    · exact swap₁ j i k (h₃ _ _ _ hji hik)
    · rw [h₂ i j, mul_inv_cancel, h₁]
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · exact swap₁ j i k (swap₂ j k i (h₃ _ _ _ hjk hki))
      · rw [h₁, mul_one]
      · exact swap₁ j i k (swap₂ j k i (swap₁ k j i (h₃ _ _ _ hkj hji)))

variable {G H Y I P : Type u} [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace Y] [TopologicalSpace P] [LinearOrder I]
  [IsTopologicalGroup G] {κ : G →* H} (D : CentralDoubleCover κ)
  {U : OpenCover (TopCat.of Y) I} {B : PrincipalBundle H Y P}

local notation "Y₀" => AbsolutePair (TopCat.of Y)
local notation "ε" => fun (a : ZMod 2) => D.sign (Multiplicative.ofAdd a)

private def tripleTuple {i j k : I} (hij : i < j) (hjk : j < k) : Tuple I 2 :=
  OrderEmbedding.ofStrictMono ![i,j,k] (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro a
    fin_cases a
    · exact hij
    · exact hjk)

omit [IsTopologicalGroup G] in
private theorem sign_inverse (a : ZMod 2) : (ε a)⁻¹ = ε a := by
  rw [← D.sign.map_inv]
  exact congrArg (D.sign ∘ Multiplicative.ofAdd) (ZMod.neg_eq_self_mod_two a)

private theorem correctTransitions (A : Presentation B U) (L : LiftedTransitions A.transitions κ)
    (a : Cochain U 1)
    (hz : IsDefect D L (nerveD (P := Y₀) (ZMod 2) U 1 a)) :
    Nonempty (LiftObject κ B) := by
  classical
  let b (i j : I) : ZMod 2 :=
    if h : i < j then a.val (pairTuple h)
    else if h : j < i then a.val (pairTuple h) else 0
  have bdiag i : b i i = 0 := by simp [b]
  have bsymm i j : b j i = b i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [b, h, not_lt_of_gt h]
    · rfl
    · simp [b, h, not_lt_of_gt h]
  let s (i j : I) (x : ↥(U.sets i ∩ U.sets j)) := ε (b i j) * L.s i j x
  have hs₁ i x hi : s i i ⟨x, hi, hi⟩ = 1 := by
    change D.sign (Multiplicative.ofAdd (b i i)) * L.s i i ⟨x, hi, hi⟩ = 1
    rw [bdiag, L.one i x hi]
    exact mul_one (D.sign 1) |>.trans (D.sign.map_one)
  have hs₂ i j x hi hj : s j i ⟨x, hj, hi⟩ = (s i j ⟨x, hi, hj⟩)⁻¹ := by
    dsimp only [s]
    rw [bsymm i j, L.reverse i j x hi hj, mul_inv_rev, sign_inverse D, sign_comm D]
  have hs₃ i j k (x : Y) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) (hk : x ∈ U.sets k)
      (hij : i < j) (hjk : j < k) :
      s i j ⟨x, hi, hj⟩ * s j k ⟨x, hj, hk⟩ = s i k ⟨x, hi, hk⟩ := by
    let t := tripleTuple hij hjk
    have ht : x ∈ intersection (P := Y₀) U t := by
      apply Set.mem_iInter.mpr
      intro l
      fin_cases l
      · exact hi
      · exact hj
      · exact hk
    have e₀ : delete t 0 = pairTuple hjk := by
      apply RelEmbedding.ext
      intro l
      fin_cases l <;> rfl
    have e₁ : delete t 1 = pairTuple (hij.trans hjk) := by
      apply RelEmbedding.ext
      intro l
      fin_cases l <;> rfl
    have e₂ : delete t 2 = pairTuple hij := by
      apply RelEmbedding.ext
      intro l
      fin_cases l <;> rfl
    let z : ZMod 2 := (nerveD (P := Y₀) (ZMod 2) U 1 a).val t
    have hz₀ : z = b j k + b i k + b i j := by
      change (nerveD (P := Y₀) (ZMod 2) U 1 a).val t = _
      rw [nerveD_value a t ⟨x, ht⟩, Fin.sum_univ_three, e₀, e₁, e₂]
      simp [b, hij, hjk, hij.trans hjk]
    have hd : L.s i j ⟨x, hi, hj⟩ * L.s j k ⟨x, hj, hk⟩ =
        ε z * L.s i k ⟨x, hi, hk⟩ := hz t ⟨x, ht⟩
    have h := change_sign D (p := b i j) (q := b j k) (r := b i k) hd
    have hzero : z + (b i k + b j k + b i j) = 0 := by
      rw [show b i k + b j k + b i j = z from by rw [hz₀, add_comm (b i k)]]
      nth_rw 1 [← ZMod.neg_eq_self_mod_two z]
      exact neg_add_cancel z
    simpa only [s, hzero, show ε 0 = 1 from D.sign.map_one, one_mul] using h
  let E : Cocycle (gluingCover U) G :=
    ⟨s, hs₁, fun i j k x hi hj hk => by
      let J := {i : I // x ∈ U.sets i}
      let f (i j : J) := s i.val j.val ⟨x, i.property, j.property⟩
      exact all_triangle_relations f (fun i => hs₁ i.val x i.property)
        (fun i j => hs₂ i.val j.val x i.property j.property)
        (fun i j k h h' => hs₃ i.val j.val k.val x i.property j.property k.property h h')
        ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩,
      fun i j => continuous_const.mul (L.s i j).continuous⟩
  apply glueMarkedLift D A E
  intro i j x
  change κ (ε (b i j) * L.s i j x) = _
  rw [map_mul, sign_projects D, one_mul, L.projects]

end CorrectedTransitions


section Classes

open ComplexShape Opposite P202Specs.RelativeSingularChains P202Specs.CohomologyPairs

local notation "R₂" => ZMod 2
local notation "Abs" => AbsolutePair
local notation "TO" => TopCat.of

variable {X Y I J : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [LinearOrder I] [LinearOrder J] {U : OpenCover (TO X) I} {V : OpenCover (TO Y) J}

private abbrev ModelGrid (U : OpenCover (TO X) I) := CoverGrid (P := Abs (TO X)) U R₂

private abbrev ModelRep {K : ModelGrid U} (B : Relative K) (N : NerveModel K)
    [IsIso (emptyToAbsolute R₂ (TO X))] (z : Cochain U 2) (o : SingularClass X) :=
  ∃ a : (Extend N.complex).cycles (2 : ℤ),
    N.coords 2 ((extendComponent N.complex 2).hom ((Extend N.complex).iCycles (2 : ℤ) a)) = z ∧
    (ordinaryToNerve B N (2 : ℤ)).hom (ULift.up o) = (Extend N.complex).homologyπ (2 : ℤ) a

private theorem models_exist (hU : GoodCover U) :
    ∃ K : ModelGrid U, Nonempty (Relative K) ∧ Nonempty (NerveModel K) := by
  obtain ⟨K, _, _, _, _, _, _, _, _⟩ := Augmentation.relativeComparison R₂
    (P := Abs (TO X)) U
  exact ⟨K, CoverComparison.relativeComparison R₂ (P := Abs (TO X)) U K, CoverComparison.nerveComparison R₂ U K hU⟩

private def cochainCoord {K : ModelGrid U} (N : NerveModel K) (n : ℕ) :
    (Extend N.complex).X (n : ℤ) ≃ₗ[R₂] Cochain U n :=
  (extendComponent N.complex n).toLinearEquiv.trans (N.coords n)

private theorem cochainCoord_d {K : ModelGrid U} (N : NerveModel K) (n : ℕ)
    (x : (Extend N.complex).X (n : ℤ)) :
    cochainCoord N (n+1) ((Extend N.complex).d (n : ℤ) ((n+1 : ℕ) : ℤ) x) =
    nerveD (P := Abs (TO X)) R₂ U n (cochainCoord N n x) := by
  rw [N.complex.extend_d_eq embeddingUpNat
    (i := n) (j := n+1) (i' := (n : ℤ)) (j' := ((n+1 : ℕ) : ℤ)) rfl rfl]
  change N.coords (n+1) ((extendComponent N.complex (n+1)).hom
    ((extendComponent N.complex (n+1)).inv
      (N.complex.d n (n+1) ((extendComponent N.complex n).hom x)))) = _
  rw [Iso.inv_hom_id_apply, N.differential]
  rfl

private theorem cycles_exist {W : CochainComplex (ModuleCat.{u} R₂) ℤ}
    (x : W.X 2) (hx : W.d 2 3 x = 0) : ∃ a : W.cycles 2, W.iCycles 2 a = x := by
  let S := W.sc 2
  let e := S.moduleCatCyclesIso
  let y : S.moduleCatLeftHomologyData.K := ⟨x, by
    change W.d 2 ((up ℤ).next 2) x = 0
    rwa [(up ℤ).next_eq' (show (up ℤ).Rel 2 3 from rfl)]⟩
  exact ⟨e.inv y, congrArg (fun f => f y) S.moduleCatCyclesIso_inv_iCycles⟩

private theorem class_zero_iff {W : CochainComplex (ModuleCat.{u} R₂) ℤ}
    (a : W.cycles 2) :
    W.homologyπ 2 a = 0 ↔ ∃ b : W.X 1, W.d 1 2 b = W.iCycles 2 a := by
  let S := W.sc 2
  let e := S.moduleCatHomologyIso
  let y := S.moduleCatCyclesIso.hom a
  have hy : y.val = W.iCycles 2 a :=
    congrArg (fun f => f a) S.moduleCatCyclesIso_hom_i
  have hπ : e.hom (W.homologyπ 2 a) = (Submodule.Quotient.mk y :
      S.moduleCatLeftHomologyData.H) :=
    congrArg (fun f => f a) S.π_moduleCatCyclesIso_hom
  have core : W.homologyπ 2 a = 0 ↔
      ∃ b : W.X ((up ℤ).prev 2), W.d ((up ℤ).prev 2) 2 b = W.iCycles 2 a := by
    constructor
    · intro h
      have h' : (Submodule.Quotient.mk y : S.moduleCatLeftHomologyData.H) = 0 := by
        rw [← hπ, h, map_zero]
      obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp h'
      exact ⟨b, (congrArg Subtype.val hb).trans hy⟩
    · rintro ⟨b, hb⟩
      apply e.toLinearEquiv.injective
      change e.hom (W.homologyπ 2 a) = e.hom 0
      rw [map_zero, hπ]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, Subtype.ext (hb.trans hy.symm)⟩
  rwa [(up ℤ).prev_eq' (show (up ℤ).Rel 1 2 from rfl)] at core

private theorem modelRep_exists {K : ModelGrid U} (B : Relative K) (N : NerveModel K)
    [IsIso (emptyToAbsolute R₂ (TO X))] (z : Cochain U 2)
    (hz : nerveD (P := Abs (TO X)) R₂ U 2 z = 0) : ∃ o, ModelRep B N z o := by
  let x := (cochainCoord N 2).symm z
  have hx : cochainCoord N 2 x = z := (cochainCoord N 2).apply_symm_apply _
  have hd : (Extend N.complex).d 2 3 x = 0 := by
    apply (cochainCoord N 3).injective
    rw [map_zero]
    change cochainCoord N (2+1) ((Extend N.complex).d (2 : ℤ) ((2+1 : ℕ) : ℤ) x) = _
    exact (cochainCoord_d N 2 x).trans ((congrArg _ hx).trans hz)
  obtain ⟨a, ha⟩ := cycles_exist x hd
  let e := ordinaryToNerve B N 2
  let o := e.inv ((Extend N.complex).homologyπ 2 a)
  exact ⟨o.down, a, by change cochainCoord N 2 _ = _; rw [ha, hx], e.inv_hom_id_apply _⟩

private theorem modelRep_unique {K : ModelGrid U} (B : Relative K) (N : NerveModel K)
    [IsIso (emptyToAbsolute R₂ (TO X))] {z : Cochain U 2} {o o' : SingularClass X}
    (h : ModelRep B N z o) (h' : ModelRep B N z o') : o = o' := by
  obtain ⟨a, ha, ho⟩ := h
  obtain ⟨b, hb, ho'⟩ := h'
  have e : a = b := by
    apply (ModuleCat.mono_iff_injective ((Extend N.complex).iCycles 2)).mp inferInstance
    apply (cochainCoord N 2).injective
    exact ha.trans hb.symm
  rw [e] at ho
  exact congrArg ULift.down ((ordinaryToNerve B N 2).toLinearEquiv.injective (ho.trans ho'.symm))

private theorem modelRep_add_boundary {K : ModelGrid U} (B : Relative K) (N : NerveModel K)
    [IsIso (emptyToAbsolute R₂ (TO X))] {z : Cochain U 2} {o : SingularClass X}
    (h : ModelRep B N z o) (b : Cochain U 1) :
    ModelRep B N (z + nerveD (P := Abs (TO X)) R₂ U 1 b) o := by
  obtain ⟨a, ha, ho⟩ := h
  let W := Extend N.complex
  let y := (cochainCoord N 1).symm b
  let a' := W.toCycles 1 2 y
  have ha' : W.iCycles 2 a' = W.d 1 2 y :=
    congrArg (fun f => f y) (W.toCycles_i 1 2)
  have hzero : W.homologyπ 2 a' = 0 := (class_zero_iff a').mpr ⟨y, ha'.symm⟩
  refine ⟨a + a', ?_, ?_⟩
  · change cochainCoord N 2 (W.iCycles 2 (a + a')) = _
    rw [map_add, map_add, ha']
    exact congrArg₂ (· + ·) ha ((cochainCoord_d N 1 y).trans
      (congrArg _ ((cochainCoord N 1).apply_symm_apply b)))
  · change _ = W.homologyπ 2 (a + a')
    rw [map_add, hzero, add_zero]
    exact ho

private theorem modelRep_zero_iff {K : ModelGrid U} (B : Relative K) (N : NerveModel K)
    [IsIso (emptyToAbsolute R₂ (TO X))] {z : Cochain U 2} {o : SingularClass X}
    (h : ModelRep B N z o) :
    o = 0 ↔ ∃ b : Cochain U 1, nerveD (P := Abs (TO X)) R₂ U 1 b = z := by
  obtain ⟨a, ha, ho⟩ := h
  have he : o = 0 ↔ (Extend N.complex).homologyπ 2 a = 0 := by
    rw [← ho]
    exact ⟨fun h => by rw [h]; exact map_zero _, fun h => congrArg ULift.down
      ((ordinaryToNerve B N 2).toLinearEquiv.injective (h.trans (map_zero _).symm))⟩
  rw [he, class_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨cochainCoord N 1 b, (cochainCoord_d N 1 b).symm.trans
      ((congrArg (cochainCoord N 2) hb).trans ha)⟩
  · rintro ⟨b, hb⟩
    let y := (cochainCoord N 1).symm b
    refine ⟨y, (cochainCoord N 2).injective ?_⟩
    exact (cochainCoord_d N 1 y).trans ((congrArg _
      ((cochainCoord N 1).apply_symm_apply b)).trans (hb.trans ha.symm))

end Classes


section ComparisonNaturality

open private pullbackSquare from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison

open ComplexShape Opposite HomologicalComplex₂
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs

local notation "R₂" => ZMod 2
local notation "Abs" => AbsolutePair
local notation "TO" => TopCat.of

variable {X Y I J : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [LinearOrder I] [LinearOrder J] {U : OpenCover (TO X) I} {V : OpenCover (TO Y) J}

private theorem absoluteTotal_natural (K : ModelGrid U) (L : ModelGrid V)
    (B : Relative K) (E : Relative L)
    [IsIso (emptyToAbsolute R₂ (TO X))] [IsIso (emptyToAbsolute R₂ (TO Y))]
    (f : Subordinate (P := Abs (TO X)) (Q := Abs (TO Y)) U V)
    (F : L.grid ⟶ K.grid) (hF : pullbackModel f F) (n : ℤ) :
    let aX := lift.{0,u,u} R₂ |>.mapIso (asIso (homologyMap (emptyToAbsolute R₂ (TO X)) n)).symm
    let aY := lift.{0,u,u} R₂ |>.mapIso (asIso (homologyMap (emptyToAbsolute R₂ (TO Y)) n)).symm
    let φ := (embeddingUpNat.extendFunctor _).map (HomologicalComplex₂.total.map F (up ℕ))
    aY.hom ≫ (singularIso E n).hom ≫ homologyMap φ n =
      (lift.{0,u,u} R₂).map (homologyMap ((ordinaryCochainFunctor R₂ R₂).map f.map.map.op) n) ≫
        aX.hom ≫ (singularIso B n).hom := by
  dsimp only
  let C := (relativeCochainFunctor R₂ R₂).map f.map.op
  let D := (ordinaryCochainFunctor R₂ R₂).map f.map.map.op
  let eX := asIso (emptyToAbsolute R₂ (TO X))
  let eY := asIso (emptyToAbsolute R₂ (TO Y))
  have hs : C ≫ eX.hom = eY.hom ≫ D := (cochainSequenceMap R₂ R₂ f.map).comm₁₂
  have he : eY.inv ≫ C = D ≫ eX.inv := by
    apply (cancel_mono eX.hom).mp
    simp only [Category.assoc, hs, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hp := congrArg (fun g => homologyMap g n) (pullbackSquare K L B E f F hF)
  simp only [homologyMap_comp] at hp
  have hm := (ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ n).map C) (lift.{0,u,u} R₂)).symm
  unfold singularIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  rw [← hp]
  have hm' :
      (((relativeCochains R₂ R₂ (Abs (TO Y))).sc n).mapHomologyIso (lift.{0,u,u} R₂)).inv ≫
        homologyMap ((liftCochain.{0,u,u} R₂).map C) n =
      (lift.{0,u,u} R₂).map (homologyMap C n) ≫
        (((relativeCochains R₂ R₂ (Abs (TO X))).sc n).mapHomologyIso (lift.{0,u,u} R₂)).inv :=
    hm
  erw [reassoc_of% hm']
  rw [← (lift.{0,u,u} R₂).map_comp_assoc, ← (lift.{0,u,u} R₂).map_comp_assoc]
  have h (Z : TopCat.{u}) [IsIso (emptyToAbsolute R₂ Z)] :
      (asIso (homologyMap (emptyToAbsolute R₂ Z) n)).inv =
        homologyMap (asIso (emptyToAbsolute R₂ Z)).inv n := by
    apply (cancel_mono (homologyMap (emptyToAbsolute R₂ Z) n)).mp
    rw [← homologyMap_comp]
    simp
  have hmap : (asIso (homologyMap (emptyToAbsolute R₂ (TO Y)) n)).inv ≫ homologyMap C n =
      homologyMap D n ≫ (asIso (homologyMap (emptyToAbsolute R₂ (TO X)) n)).inv := by
    rw [h (TO Y), h (TO X)]
    calc
      _ = homologyMap (eY.inv ≫ C) n := (homologyMap_comp _ _ _).symm
      _ = homologyMap (D ≫ eX.inv) n := congrArg (fun f => homologyMap f n) he
      _ = _ := homologyMap_comp _ _ _
  rw [hmap]
  rfl

private theorem modelRep_pullback (K : ModelGrid U) (L : ModelGrid V)
    (B : Relative K) (E : Relative L) (N : NerveModel K) (M : NerveModel L)
    [IsIso (emptyToAbsolute R₂ (TO X))] [IsIso (emptyToAbsolute R₂ (TO Y))]
    (f : Subordinate (P := Abs (TO X)) (Q := Abs (TO Y)) U V)
    {z : Cochain V 2} {o : SingularClass Y} (h : ModelRep E M z o) :
    ModelRep B N (nervePullback R₂ f 2 z) (Geo0702.Cohomology.Spec.pullback R₂ f.map.map 2 o) := by
  obtain ⟨F, hF, _⟩ := CoverComparison.pullbackComparison R₂ K L B E f
  obtain ⟨g, hg, hcomp⟩ := CoverComparison.nerveNaturality R₂ K L N M f F hF
  let extF := embeddingUpNat.extendFunctor (ModuleCat.{u} R₂)
  let φ := extF.map g
  let ψ := extF.map (HomologicalComplex₂.total.map F (up ℕ))
  have hs : φ ≫ extF.map N.comparison = extF.map M.comparison ≫ ψ := by
    exact ((extF.map_comp _ _).symm.trans (congrArg extF.map hcomp)).trans (extF.map_comp _ _)
  have hh := congrArg (fun f => homologyMap f (2 : ℤ)) hs
  simp only [homologyMap_comp] at hh
  letI : QuasiIso N.comparison := N.quasiIso
  letI : QuasiIso M.comparison := M.quasiIso
  letI : QuasiIso (extF.map N.comparison) :=
    (quasiIso_extendMap_iff N.comparison embeddingUpNat).2 N.quasiIso
  letI : QuasiIso (extF.map M.comparison) :=
    (quasiIso_extendMap_iff M.comparison embeddingUpNat).2 M.quasiIso
  have hnat : (ordinaryToNerve E M 2).hom ≫ homologyMap φ 2 =
      (lift.{0,u,u} R₂).map
        (homologyMap ((ordinaryCochainFunctor R₂ R₂).map f.map.map.op) 2) ≫
        (ordinaryToNerve B N 2).hom := by
    apply (cancel_mono (homologyMap (extF.map N.comparison) (2 : ℤ))).mp
    simp only [Category.assoc, hh]
    unfold ordinaryToNerve
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, asIso_inv]
    dsimp only [extF, ψ]
    simp only [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
    exact absoluteTotal_natural K L B E f F hF 2
  obtain ⟨a, ha, ho⟩ := h
  refine ⟨cyclesMap φ 2 a, ?_, ?_⟩
  · have hcyc := congrArg (fun f => f a) (cyclesMap_i φ (2 : ℤ))
    change (Extend N.complex).iCycles 2 (cyclesMap φ 2 a) =
      φ.f 2 ((Extend M.complex).iCycles 2 a) at hcyc
    rw [hcyc]
    have hf : φ.f (2 : ℤ) = (extendComponent M.complex 2).hom ≫ g.f 2 ≫
        (extendComponent N.complex 2).inv :=
      extendMap_f g embeddingUpNat (i := 2) (i' := (2 : ℤ)) rfl
    rw [hf]
    simp only [ModuleCat.comp_apply]
    erw [Iso.inv_hom_id_apply, hg, ha]
  · have ht := congrArg (fun f => f (ULift.up o)) hnat
    have hπ := congrArg (fun f => f a) (homologyπ_naturality φ (i := (2 : ℤ)))
    change homologyMap φ 2 ((ordinaryToNerve E M 2).hom (ULift.up o)) =
      (ordinaryToNerve B N 2).hom (ULift.up (Geo0702.Cohomology.Spec.pullback R₂ f.map.map 2 o)) at ht
    rw [ho] at ht
    exact ht.symm.trans hπ

private theorem sorted_eq_tuple {p : ℕ} (t : Tuple I p) :
    sorted t t.injective = t :=
  (Finset.orderEmbOfFin_unique' _ (f := t)
    (fun x => Finset.mem_image_of_mem t (Finset.mem_univ x))).symm

private theorem modTwo_zsmul (a : ℤˣ) (b : R₂) : (a : ℤ) • b = b := by
  rcases Int.units_eq_one_or a with rfl | rfl
  · exact one_zsmul _
  · rw [Units.val_neg, Units.val_one, neg_one_zsmul, ZMod.neg_eq_self_mod_two]

private theorem nervePullback_identity (z : Cochain U 2) :
    nervePullback R₂
      (show Subordinate (P := Abs (TO X)) (Q := Abs (TO X)) U U from
        ⟨𝟙 _, id, fun _ _ h => h⟩) 2 z = z := by
  classical
  apply Subtype.ext
  funext t
  by_cases ht : (intersection (P := Abs (TO X)) U t).Nonempty
  · change (if _ : (intersection (P := Abs (TO X)) U t).Nonempty then
          if h : Function.Injective (fun i => t i) then
            ((sortingPerm t h).sign.val : ℤ) • z.val (sorted t h)
          else 0 else 0) = z.val t
    simp only [dite_eq_left ht, dite_eq_left t.injective, modTwo_zsmul, sorted_eq_tuple]
  · exact ((nervePullback R₂
      (show Subordinate (P := Abs (TO X)) (Q := Abs (TO X)) U U from
        ⟨𝟙 _, id, fun _ _ h => h⟩) 2 z).property t ht).trans (z.property t ht).symm

private theorem pullback_identity (o : SingularClass X) :
    Geo0702.Cohomology.Spec.pullback R₂ (𝟙 (TO X)) 2 o = o := by
  unfold Geo0702.Cohomology.Spec.pullback
  have h := congrArg (fun f : Geo0702.Cohomology.Spec.Absolute R₂ (TO X) 2 ⟶
      Geo0702.Cohomology.Spec.Absolute R₂ (TO X) 2 => f o)
    ((ordinaryCohomologyFunctor R₂ R₂ 2).map_id (op (TO X)))
  rw [op_id]
  exact h

private theorem represents_of_modelRep {K : ModelGrid U} (B : Relative K) (N : NerveModel K)
    [IsIso (emptyToAbsolute R₂ (TO X))] {z : Cochain U 2} {o : SingularClass X}
    (h : ModelRep B N z o) : Represents z o := by
  intro K' B' N' _
  let f : Subordinate (P := Abs (TO X)) (Q := Abs (TO X)) U U :=
    ⟨𝟙 _, id, fun _ _ h => h⟩
  have hp := modelRep_pullback K' K B' B N' N f h
  change ModelRep B' N' (nervePullback R₂ f 2 z) (Geo0702.Cohomology.Spec.pullback R₂ (𝟙 (TO X)) 2 o) at hp
  rw [show nervePullback R₂ f 2 z = z from nervePullback_identity z, pullback_identity] at hp
  exact hp

end ComparisonNaturality


section Obstruction

variable {Y I G H P Q : Type u} [TopologicalSpace Y] [LinearOrder I]
  [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace Q] {κ : G →* H}
  {U : OpenCover (TopCat.of Y) I}
  {B : PrincipalBundle H Y P} {B' : PrincipalBundle H Y Q}

private def isoPresentation (φ : PrincipalIso B B') (A : Presentation B U) : Presentation B' U :=
  ⟨fun i => ⟨fun x => φ.toHomeomorph (A.sectionMap i x),
      φ.toHomeomorph.continuous.comp (A.sectionMap i).continuous⟩,
    fun i x => (φ.over_base _).trans (A.over_base i x),
    A.transitions, fun i j x hi hj =>
      (congrArg φ.toHomeomorph (A.section_transition i j x hi hj)).trans (φ.equivariant _ _)⟩

theorem obstruction : obstructionType.{u} := by
  intro G H Y P I _ _ _ _ _ _ _ _ _ _ κ D B U hU
  let := CoverComparison.absoluteBridge (ZMod 2) (TopCat.of Y)
  obtain ⟨K, ⟨E⟩, ⟨N⟩⟩ := models_exist hU
  obtain ⟨A⟩ := presentation_exists B hU
  obtain ⟨L⟩ := liftedTransitions_exist D hU A.transitions
  obtain ⟨z, ⟨hz, hclosed⟩, _⟩ := defect D hU L
  obtain ⟨o, ho⟩ := modelRep_exists E N z hclosed
  refine ⟨o, ⟨⟨A⟩, ?_⟩, ?_⟩
  · intro A'
    refine ⟨liftedTransitions_exist D hU A'.transitions, fun L' => ?_⟩
    obtain ⟨w, ⟨hw, hwclosed⟩, _⟩ := defect D hU L'
    obtain ⟨b, hb⟩ := changeOfPresentation D hU A A' L L' hz hw
    exact ⟨w, hw, hwclosed, represents_of_modelRep E N (hb ▸ modelRep_add_boundary E N ho b)⟩
  · intro w hw
    obtain ⟨z', hz', _, hrep⟩ := (hw.2 A).2 L
    have e := defect_unique D L hz' hz
    subst z'
    exact modelRep_unique E N (hrep K E N) ho

theorem vanishes : vanishesType.{u} := by
  intro G H Y P I _ _ _ _ _ _ _ _ _ _ κ D B U hU o ho
  let := CoverComparison.absoluteBridge (ZMod 2) (TopCat.of Y)
  obtain ⟨K, ⟨E⟩, ⟨N⟩⟩ := models_exist hU
  obtain ⟨A⟩ := ho.1
  constructor
  · intro h
    obtain ⟨L⟩ := (ho.2 A).1
    obtain ⟨z, hz, _, hrep⟩ := (ho.2 A).2 L
    obtain ⟨a, ha⟩ := (modelRep_zero_iff E N (hrep K E N)).mp h
    exact correctTransitions D A L a (ha.symm ▸ hz)
  · rintro ⟨L⟩
    obtain ⟨s, hs⟩ := defect_of_markedLift D hU A L
    obtain ⟨z, hz, _, hrep⟩ := (ho.2 A).2 s
    have he := defect_unique D s hz hs
    exact (modelRep_zero_iff E N (hrep K E N)).mpr ⟨0, (map_zero _).trans he.symm⟩

theorem isoInvariant : isoInvariantType.{u} := by
  intro G H Y P Q I _ _ _ _ _ _ _ _ _ _ _ κ D B B' φ U hU o o' h h'
  let := CoverComparison.absoluteBridge (ZMod 2) (TopCat.of Y)
  obtain ⟨K, ⟨E⟩, ⟨N⟩⟩ := models_exist hU
  obtain ⟨A⟩ := h.1
  obtain ⟨L⟩ := (h.2 A).1
  obtain ⟨z, hz, _, hrep⟩ := (h.2 A).2 L
  let A' := isoPresentation φ A
  let hL : LiftedTransitions A'.transitions κ := L
  obtain ⟨z', hz', _, hrep'⟩ := (h'.2 A').2 hL
  have e := defect_unique (C := A'.transitions) D hL (by exact hz) hz'
  subst z'
  exact modelRep_unique E N (hrep K E N) (hrep' K E N)

end Obstruction


section Pullback

open P202Specs.RelativeSingularChains

variable {G H X Y I J P : Type u} [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [LinearOrder I] [LinearOrder J] {κ : G →* H} (D : CentralDoubleCover κ)
  {U : OpenCover (TopCat.of X) I} {V : OpenCover (TopCat.of Y) J}
  {B : PrincipalBundle H Y P}

local notation "X₀" => AbsolutePair (TopCat.of X)
local notation "Y₀" => AbsolutePair (TopCat.of Y)
local notation "ε" => fun (a : ZMod 2) => D.sign (Multiplicative.ofAdd a)

private theorem swap_first (a b c : G) (z : ZMod 2) (h : a*b = ε z*c) :
    a⁻¹ * c = ε z * b := by
  have hz : ε z * ε z = 1 := by
    nth_rw 1 [← sign_inverse D z]
    exact inv_mul_cancel _
  have hc : c = ε z * (a*b) := by rw [h, ← mul_assoc, hz, one_mul]
  rw [hc, ← mul_assoc, ← sign_comm D z a⁻¹, mul_assoc, inv_mul_cancel_left]

private theorem swap_last (a b c : G) (z : ZMod 2) (h : a*b = ε z*c) :
    c * b⁻¹ = ε z * a := by
  have hz : ε z * ε z = 1 := by
    nth_rw 1 [← sign_inverse D z]
    exact inv_mul_cancel _
  have hc : c = ε z * (a*b) := by rw [h, ← mul_assoc, hz, one_mul]
  rw [hc, mul_assoc, mul_inv_cancel_right]

private theorem permute_triangle (s : Fin 3 → Fin 3 → G)
    (hr : ∀ i j, s j i = (s i j)⁻¹) (z : ZMod 2)
    (h : s 0 1 * s 1 2 = ε z * s 0 2)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    s i j * s j k = ε z * s i k := by
  have swap₁ (i j k : Fin 3) (h₀ : s i j * s j k = ε z * s i k) :
      s j i * s i k = ε z * s j k := by
    rw [hr i j]
    exact swap_first D _ _ _ z h₀
  have swap₂ (i j k : Fin 3) (h₀ : s i j * s j k = ε z * s i k) :
      s i k * s k j = ε z * s i j := by
    rw [hr j k]
    exact swap_last D _ _ _ z h₀
  have h₀ := swap₁ 0 1 2 h
  have h₁ := swap₂ 0 1 2 h
  have h₂ := swap₂ 1 0 2 h₀
  have h₃ := swap₁ 0 2 1 h₁
  have h₄ := swap₁ 1 2 0 h₂
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | exact h | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄

private def overlapMap (f : Subordinate (P := X₀) (Q := Y₀) U V) (i j : I) :
    C(↥(U.sets i ∩ U.sets j), ↥(V.sets (f.index i) ∩ V.sets (f.index j))) :=
  ⟨fun x => ⟨f.map.map x.val, f.mapsTo i x.property.1, f.mapsTo j x.property.2⟩,
    (f.map.map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def pullPresentation (f : Subordinate (P := X₀) (Q := Y₀) U V)
    (A : Presentation B V) :
    Presentation (pullback B f.map.map f.map.map.hom.continuous) U := by
  let k (i : I) : C(U.sets i, V.sets (f.index i)) :=
    ⟨fun x => ⟨f.map.map x.val, f.mapsTo i x.property⟩,
      (f.map.map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let s (i : I) (x : U.sets i) : PullbackTotal B f.map.map :=
    ⟨(x.val, A.sectionMap (f.index i) (k i x)), (A.over_base (f.index i) (k i x)).symm⟩
  let C : Cocycle (gluingCover U) H :=
    ⟨fun i j x => A.transitions.g (f.index i) (f.index j) (overlapMap f i j x),
      fun i x hi => A.transitions.one (f.index i) (f.map.map x) (f.mapsTo i hi),
      fun i j l x hi hj hl => A.transitions.mul _ _ _ (f.map.map x)
        (f.mapsTo i hi) (f.mapsTo j hj) (f.mapsTo l hl),
      fun i j => (A.transitions.continuous_g _ _).comp (overlapMap f i j).continuous⟩
  have hs (i : I) : Continuous (s i) :=
    (continuous_subtype_val.prodMk ((A.sectionMap (f.index i)).continuous.comp
      (k i).continuous)).subtype_mk _
  refine ⟨fun i => ⟨s i, hs i⟩, fun _ _ => rfl, C, ?_⟩
  intro i j x hi hj
  apply Subtype.ext
  exact Prod.ext rfl (A.section_transition (f.index i) (f.index j)
    (f.map.map x) (f.mapsTo i hi) (f.mapsTo j hj))

private def pullTransitions (f : Subordinate (P := X₀) (Q := Y₀) U V)
    {A : Presentation B V} (L : LiftedTransitions A.transitions κ) :
    LiftedTransitions (pullPresentation f A).transitions κ where
  s i j := (L.s (f.index i) (f.index j)).comp (overlapMap f i j)
  projects i j x := by
    change κ (L.s (f.index i) (f.index j) (overlapMap f i j x)) =
      A.transitions.g (f.index i) (f.index j) (overlapMap f i j x)
    exact L.projects (f.index i) (f.index j) (overlapMap f i j x)
  one i x hi := L.one (f.index i) (f.map.map x) (f.mapsTo i hi)
  reverse i j x hi hj := L.reverse (f.index i) (f.index j)
    (f.map.map x) (f.mapsTo i hi) (f.mapsTo j hj)

private theorem pullDefect (f : Subordinate (P := X₀) (Q := Y₀) U V)
    {A : Presentation B V} (L : LiftedTransitions A.transitions κ) {z : Cochain V 2}
    (hz : IsDefect D L z) : IsDefect D (pullTransitions f L) (nervePullback (ZMod 2) f 2 z) := by
  classical
  intro t x
  let a : Fin 3 → J := f.index ∘ t
  let y : Y := f.map.map x.val
  have ha (i : Fin 3) : y ∈ V.sets (a i) := f.mapsTo (t i) (Set.mem_iInter.mp x.property i)
  let eval (i j : {k : J // y ∈ V.sets k}) := L.s i.val j.val ⟨y, i.property, j.property⟩
  let s (i j : Fin 3) := eval ⟨a i, ha i⟩ ⟨a j, ha j⟩
  have e : (intersection (P := X₀) U t).Nonempty := ⟨x.val, x.property⟩
  change s 0 1 * s 1 2 = ε ((nervePullback (ZMod 2) f 2 z).val t) * s 0 2
  change s 0 1 * s 1 2 = ε (if _ : (intersection (P := X₀) U t).Nonempty then
    if h : Function.Injective a then
      ((sortingPerm a h).sign.val : ℤ) • z.val (sorted a h) else 0 else 0) * s 0 2
  rw [dite_eq_left e]
  by_cases h : Function.Injective a
  · rw [dite_eq_left h, modTwo_zsmul]
    let b := sorted a h
    have hb (i : Fin 3) : y ∈ V.sets (b i) := by
      have h' : b i ∈ Set.range b := ⟨i, rfl⟩
      rw [show Set.range b = Set.range a from range_sorted a h] at h'
      obtain ⟨k, hk⟩ := h'
      rw [← hk]
      exact ha k
    let r (i j : Fin 3) := eval ⟨b i, hb i⟩ ⟨b j, hb j⟩
    let π := sortingPerm a h
    have hπ (i : Fin 3) : b (π i) = a i := by
      change b ((Equiv.ofInjective b b.injective).symm
        (Set.equivOfEq (range_sorted a h).symm ((Equiv.ofInjective a h) i))) = a i
      exact congrArg Subtype.val ((Equiv.ofInjective b b.injective).apply_symm_apply _)
    have hr (i j : Fin 3) : r (π i) (π j) = s i j := by
      exact congrArg₂ eval (Subtype.ext (hπ i)) (Subtype.ext (hπ j))
    have he : r 0 1 * r 1 2 = ε (z.val b) * r 0 2 :=
      hz b ⟨y, Set.mem_iInter.mpr hb⟩
    have hh := permute_triangle D r (fun i j => L.reverse _ _ y (hb i) (hb j))
      (z.val b) he (π 0) (π 1) (π 2)
      (fun e => (by decide : (0 : Fin 3) ≠ 1) (π.injective e))
      (fun e => (by decide : (0 : Fin 3) ≠ 2) (π.injective e))
      (fun e => (by decide : (1 : Fin 3) ≠ 2) (π.injective e))
    simpa only [hr] using hh
  · rw [dite_eq_right h, show ε 0 = 1 from D.sign.map_one, one_mul]
    obtain ⟨i, j, hij, hij'⟩ := Function.not_injective_iff.mp h
    have h12 : ∀ (i j k : Fin 3), a i = a j → s i k = s j k := by
      intro i j k e
      exact congrArg (fun v => eval v ⟨a k, ha k⟩) (Subtype.ext e)
    have h21 : ∀ (i j k : Fin 3), a i = a j → s k i = s k j := by
      intro i j k e
      exact congrArg (eval ⟨a k, ha k⟩) (Subtype.ext e)
    have hz₁ (i : Fin 3) : s i i = 1 := L.one _ _ (ha i)
    have hz₂ (i j : Fin 3) : s j i = (s i j)⁻¹ := L.reverse _ _ _ (ha i) (ha j)
    have eq₀ (e : a 0 = a 1) : s 0 1 * s 1 2 = s 0 2 := by
      rw [h21 1 0 0 e.symm, hz₁, one_mul, h12 1 0 2 e.symm]
    have eq₁ (e : a 0 = a 2) : s 0 1 * s 1 2 = s 0 2 := by
      rw [h21 2 0 1 e.symm, hz₂ 0 1, mul_inv_cancel, h21 2 0 0 e.symm, hz₁]
    have eq₂ (e : a 1 = a 2) : s 0 1 * s 1 2 = s 0 2 := by
      rw [h21 2 1 1 e.symm, hz₁, mul_one, h21 1 2 0 e]
    fin_cases i <;> fin_cases j <;> first
      | exact (hij' rfl).elim
      | exact eq₀ hij
      | exact eq₁ hij
      | exact eq₂ hij
      | exact eq₀ hij.symm
      | exact eq₁ hij.symm
      | exact eq₂ hij.symm

end Pullback


theorem naturality : naturalityType.{u} := by
  intro G H X Y P I J _ _ _ _ _ _ _ _ _ _ _ _ _ _ κ D B U V hU hV f o o' h h'
  let := CoverComparison.absoluteBridge (ZMod 2) (TopCat.of X)
  let := CoverComparison.absoluteBridge (ZMod 2) (TopCat.of Y)
  obtain ⟨K, ⟨E⟩, ⟨N⟩⟩ := models_exist hU
  obtain ⟨L, ⟨F⟩, ⟨M⟩⟩ := models_exist hV
  obtain ⟨A⟩ := h.1
  obtain ⟨s⟩ := (h.2 A).1
  obtain ⟨z, hz, _, hrep⟩ := (h.2 A).2 s
  let A' := pullPresentation f A
  let s' := pullTransitions f s
  obtain ⟨w, hw, _, hrep'⟩ := (h'.2 A').2 s'
  have he := defect_unique D s' hw (pullDefect D f s hz)
  subst w
  exact modelRep_unique E N (modelRep_pullback K L E F N M f (hrep L F M)) (hrep' K E N)

section Refinements

variable {G H Y P I J : Type u} [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace Y] [TopologicalSpace P]
  [IsTopologicalGroup G] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
  [LinearOrder I] [LinearOrder J] {κ : G →* H}

private def pullbackIdIso (B : PrincipalBundle H Y P) :
    PrincipalIso B (pullback B (id : Y → Y) continuous_id) where
  toHomeomorph :=
    ⟨⟨fun p => ⟨(B.proj p, p), rfl⟩, fun q => q.val.2, fun _ => rfl,
      fun q => Subtype.ext (Prod.ext q.property.symm rfl)⟩,
      (B.continuous_proj.prodMk continuous_id).subtype_mk _,
      continuous_snd.comp continuous_subtype_val⟩
  over_base _ := rfl
  equivariant p g := Subtype.ext (Prod.ext (B.proj_act p g) rfl)

/-- Ordinary refinement is the subordinate pullback along the identity. -/
theorem refinement (D : CentralDoubleCover κ) (B : PrincipalBundle H Y P)
    {U : OpenCover (TopCat.of Y) I} {V : OpenCover (TopCat.of Y) J}
    (hU : GoodCover U) (hV : GoodCover V) (i : I → J)
    (hi : ∀ k, U.sets k ⊆ V.sets (i k)) {o o' : SingularClass Y}
    (ho : IsObstruction D B V o) (ho' : IsObstruction D B U o') : o = o' := by
  let B' := pullback B (id : Y → Y) continuous_id
  obtain ⟨q, hq, _⟩ := obstruction D B' U hU
  let f : Subordinate (P := AbsolutePair (TopCat.of Y)) (Q := AbsolutePair (TopCat.of Y)) U V :=
    ⟨𝟙 _, i, hi⟩
  have e := naturality D B hU hV f o q ho hq
  change Geo0702.Cohomology.Spec.pullback (ZMod 2) (𝟙 (TopCat.of Y)) 2 o = q at e
  rw [pullback_identity] at e
  exact e.trans (isoInvariant D (pullbackIdIso B) U hU o' q ho' hq).symm

theorem commonRefinement : commonRefinementType.{u} := by
  intro G H Y P I J K _ _ _ _ _ _ _ _ _ _ _ _ κ D B U V W hU hV hW i j hi hj o o' ho ho'
  obtain ⟨q, hq, _⟩ := obstruction D B W hW
  exact (refinement D B hW hU i hi ho hq).trans (refinement D B hW hV j hj ho' hq).symm

end Refinements

end Geo0702.DoubleObstruction
