import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothFiberBundleTransitions
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.Ehresmann
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Batteries.Tactic.OpenPrivate

namespace Geo06.SmoothFiberBundleTransitions

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
  SmoothManifolds.MapData SmoothManifolds.MapClassData
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.SmoothFiberBundleTransitions
open Set

universe u

open private smooth_comp smooth_into_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport
open private open_subset_inclusion smooth_const smooth_id from MathGenome.Internal.SmoothManifoldCalculus.Geo06.Ehresmann

private theorem exists_product {m r : ℕ} {k j : ModelKind} {B F : Type u}
    [TopologicalSpace B] [TopologicalSpace F]
    (R : SmoothManifold m k B) (A : SmoothManifold r j F)
    (hA : intrinsicBoundary A = ∅) :
    ∃ (l : ModelKind) (Q : SmoothManifold (m + r) l (B × F)),
      ProductMapProperty.{u,u,u} R A Q := by
  obtain ⟨_, _, _, _, Q, _, _, _, _, hQ⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_rightBoundaryless.{u,u,u} R A hA
  exact ⟨_, Q, hQ⟩

private theorem smooth_open_inclusion {m : ℕ} {k : ModelKind} {B : Type u}
    [TopologicalSpace B] {T : SmoothManifold m k B} {U V : Set B}
    {hU : IsOpen U} {hV : IsOpen V}
    {R : SmoothManifold m k U} {Q : SmoothManifold m k V}
    (hR : RestrictedStructure T hU R) (hQ : RestrictedStructure T hV Q)
    (h : U ⊆ V) : IsSmoothMap R Q (fun x => ⟨x.val, h x.property⟩) :=
  smooth_into_open hQ _ (open_subset_inclusion hR)

private theorem restrict_trivialization
    {n m r : ℕ} {a k j j' : ModelKind} {E B F F' : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace F']
    {S : SmoothManifold n a E} {T : SmoothManifold m k B} {p : E → B}
    {A : SmoothManifold r j F} {A' : SmoothManifold r j' F'}
    (hp : IsSmoothMap S T p) (hA : intrinsicBoundary A = ∅)
    (L : ProductTrivialization S T p A')
    (d : Diffeomorph A.smoothStructure.val A'.smoothStructure.val)
    (V : Set B) (hV : IsOpen V) (hsub : V ⊆ L.baseSet) :
    ∃ C : ProductTrivialization S T p A, C.baseSet = V := by
  have hPre : IsOpen (p ⁻¹' V) :=
    hV.preimage (continuous_iff_continuousAt.mpr fun x => (hp x).1)
  obtain ⟨R, _, hR, _, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold T V hV
  obtain ⟨W, _, hW, hWinc, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold S (p ⁻¹' V) hPre
  obtain ⟨l, Q, hQ⟩ := exists_product R A hA
  let toOld : V × F → L.baseSet × F' :=
    fun z => (⟨z.1.val, hsub z.1.property⟩, d.toEquiv z.2)
  have hToOld : IsSmoothMap Q L.product toOld := by
    apply (L.isProduct.2.2 Q toOld).mpr
    exact ⟨smooth_comp (f := Prod.fst) hQ.1 (smooth_open_inclusion hR L.restricted_base hsub),
      smooth_comp (f := Prod.snd) (g := d.toEquiv) hQ.2.1 d.contDiff_toFun⟩
  let forward : V × F → p ⁻¹' V := fun z =>
    ⟨(L.chart.toEquiv (toOld z)).val, by
      change p (L.chart.toEquiv (toOld z)).val ∈ V
      rw [L.over_base]
      exact z.1.property⟩
  have hbase (z : V × F) : p (forward z).val = z.1.val := L.over_base (toOld z)
  have hForward : IsSmoothMap Q W forward :=
    smooth_into_open hW forward
      (smooth_comp (f := L.chart.toEquiv ∘ toOld) (g := Subtype.val)
        (smooth_comp (f := toOld) (g := L.chart.toEquiv) hToOld L.chart.contDiff_toFun)
        (open_subset_inclusion L.restricted_total))
  let incl : (p ⁻¹' V) → (p ⁻¹' L.baseSet) :=
    fun w => ⟨w.val, hsub w.property⟩
  let oldCoords : (p ⁻¹' V) → L.baseSet × F' := L.chart.toEquiv.symm ∘ incl
  have hOldCoords : IsSmoothMap W L.product oldCoords :=
    smooth_comp (f := incl) (g := L.chart.toEquiv.symm)
      (smooth_open_inclusion hW L.restricted_total (fun _ hx => hsub hx)) L.chart.contDiff_invFun
  let backward : (p ⁻¹' V) → V × F :=
    fun w => (⟨p w.val, w.property⟩, d.toEquiv.symm (oldCoords w).2)
  have hBackward : IsSmoothMap W Q backward := by
    apply (hQ.2.2 W backward).mpr
    exact ⟨smooth_into_open hR _ (smooth_comp (f := Subtype.val) hWinc hp),
      smooth_comp (f := Prod.snd ∘ oldCoords) (g := d.toEquiv.symm)
        (smooth_comp hOldCoords L.isProduct.2.1) d.contDiff_invFun⟩
  have hLeft : Function.LeftInverse backward forward := by
    intro z
    have hOld : oldCoords (forward z) = toOld z :=
      L.chart.toEquiv.symm_apply_apply (toOld z)
    refine Prod.ext (Subtype.ext (hbase z)) ?_
    change d.toEquiv.symm (oldCoords (forward z)).2 = z.2
    rw [hOld]
    exact d.toEquiv.symm_apply_apply z.2
  have hRight : Function.RightInverse backward forward := by
    intro w
    have h : toOld (backward w) = oldCoords w := by
      refine Prod.ext (Subtype.ext ?_) (d.toEquiv.apply_symm_apply (oldCoords w).2)
      change p w.val = (L.chart.toEquiv.symm (incl w)).1.val
      simpa only [Equiv.apply_symm_apply] using L.over_base (L.chart.toEquiv.symm (incl w))
    apply Subtype.ext
    change (L.chart.toEquiv (toOld (backward w))).val = w.val
    rw [h]
    exact congrArg Subtype.val (L.chart.toEquiv.apply_symm_apply (incl w))
  exact ⟨⟨V, hV, hPre, R, W, hR, hW, l, Q, hQ,
    ⟨⟨forward, backward, hLeft, hRight⟩, hForward, hBackward⟩, hbase⟩, rfl⟩

section Transitions

variable {n m r : ℕ} {a k j : ModelKind} {E B F : Type u}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  {S : SmoothManifold n a E} {T : SmoothManifold m k B} {p : E → B}
  {A : SmoothManifold r j F}

/-- Interpret the point of the source chart as a point in the inverse
image of the destination chart's domain. -/
private def overlapPoint (C D : ProductTrivialization S T p A) {b : B}
    (hC : b ∈ C.baseSet) (hD : b ∈ D.baseSet) (z : F) : p ⁻¹' D.baseSet :=
  ⟨(C.chart.toEquiv (⟨b, hC⟩, z)).val, by
    change p (C.chart.toEquiv (⟨b, hC⟩, z)).val ∈ D.baseSet
    rw [C.over_base]
    exact hD⟩

private def transition (C D : ProductTrivialization S T p A) {b : B}
    (hC : b ∈ C.baseSet) (hD : b ∈ D.baseSet) (z : F) : F :=
  (D.chart.toEquiv.symm (overlapPoint C D hC hD z)).2

private theorem transition_chart (C D : ProductTrivialization S T p A) {b : B}
    (hC : b ∈ C.baseSet) (hD : b ∈ D.baseSet) (z : F) :
    (D.chart.toEquiv (⟨b, hD⟩, transition C D hC hD z)).val =
    (C.chart.toEquiv (⟨b, hC⟩, z)).val := by
  let w := overlapPoint C D hC hD z
  have hb : b = (D.chart.toEquiv.symm w).1.val := by
    have h := D.over_base (D.chart.toEquiv.symm w)
    rw [Equiv.apply_symm_apply] at h
    exact (C.over_base (⟨b, hC⟩, z)).symm.trans h
  have h : (⟨b, hD⟩, transition C D hC hD z) = D.chart.toEquiv.symm w :=
    Prod.ext (Subtype.ext hb) rfl
  rw [h]
  exact congrArg Subtype.val (D.chart.toEquiv.apply_symm_apply w)

private theorem chart_fiber_injective (C : ProductTrivialization S T p A)
    (b : C.baseSet) :
    Function.Injective (fun z : F => (C.chart.toEquiv (b, z)).val) := by
  intro z w h
  exact congrArg Prod.snd (C.chart.toEquiv.injective (Subtype.ext h))

private theorem transition_smooth (C D : ProductTrivialization S T p A)
    {q : ℕ} {l : ModelKind} {X : Type u} [TopologicalSpace X]
    (Q : SmoothManifold q l X) (b : X → B) (z : X → F)
    (hb : IsSmoothMap Q T b) (hz : IsSmoothMap Q A z)
    (hC : ∀ x, b x ∈ C.baseSet) (hD : ∀ x, b x ∈ D.baseSet) :
    IsSmoothMap Q A (fun x => transition C D (hC x) (hD x) (z x)) := by
  let v : X → C.baseSet × F := fun x => (⟨b x, hC x⟩, z x)
  have hv : IsSmoothMap Q C.product v :=
    (C.isProduct.2.2 Q v).mpr ⟨smooth_into_open C.restricted_base _ hb, hz⟩
  let w : X → p ⁻¹' D.baseSet := fun x => overlapPoint C D (hC x) (hD x) (z x)
  have hw : IsSmoothMap Q D.total w :=
    smooth_into_open D.restricted_total w
      (smooth_comp (f := C.chart.toEquiv ∘ v) (g := Subtype.val)
        (smooth_comp (f := v) (g := C.chart.toEquiv) hv C.chart.contDiff_toFun)
        (open_subset_inclusion C.restricted_total))
  exact smooth_comp (f := D.chart.toEquiv.symm ∘ w) (g := Prod.snd)
    (smooth_comp (f := w) (g := D.chart.toEquiv.symm) hw D.chart.contDiff_invFun) D.isProduct.2.1

end Transitions

theorem exists_component_bundle_charts :
    Specs.Geo06.SmoothFiberBundleTransitions.exists_component_bundle_chartsType.{u} := by
  classical
  intro n m a k E B _ _ S T p hS hT hp hsub hproper hsur b₀
  obtain ⟨A, hA, hloc, hdiff⟩ :=
    Geo06.Ehresmann.proper_submersion S T p hS hT hp hsub hproper hsur
  refine ⟨A, (fun b hb => ⟨(hA b).1, (hA b).2.1, (hA b).2.2, hdiff b₀ b hb⟩), ?_⟩
  have hcomponent := SmoothManifolds.TopologicalManifold.isOpen_connectedComponent
    T.topologicalManifold b₀
  have hlocal (i : connectedComponent b₀) :
      ∃ C : ProductTrivialization S T p (A b₀),
        i.val ∈ C.baseSet ∧ C.baseSet ⊆ connectedComponent b₀ := by
    obtain ⟨U, hU, hi, hPre, R, W, l, P, hR, hW, hP, Φ, hΦ, _⟩ := hloc i.val
    let L : ProductTrivialization S T p (A i.val) :=
      ⟨U, hU, hPre, R, W, hR, hW, l, P, hP, Φ, hΦ⟩
    obtain ⟨d⟩ := hdiff b₀ i.val i.property
    obtain ⟨C, hC⟩ := restrict_trivialization hp (hA b₀).2.1 L d
      (U ∩ connectedComponent b₀) (hU.inter hcomponent) inter_subset_left
    refine ⟨C, ?_⟩
    rw [hC]
    exact ⟨⟨hi, i.property⟩, inter_subset_right⟩
  choose C hC using hlocal
  let g := fun i j (x : ↥((C i).baseSet ∩ (C j).baseSet : Set B)) z =>
    transition (C i) (C j) x.property.1 x.property.2 z
  have hchart (i j : connectedComponent b₀) (x : ↥((C i).baseSet ∩ (C j).baseSet : Set B)) (z : fiber p b₀) :
      ((C j).chart.toEquiv (⟨x.val, x.property.2⟩, g i j x z)).val =
      ((C i).chart.toEquiv (⟨x.val, x.property.1⟩, z)).val :=
    transition_chart (C i) (C j) x.property.1 x.property.2 z
  refine ⟨C, hC, g, hchart, ?_, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨R, _, hR, hinc, _⟩ := Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold
      T _ ((C i).isOpen_baseSet.inter (C j).isOpen_baseSet)
    obtain ⟨l, Q, hQ⟩ := exists_product R (A b₀) (hA b₀).2.1
    have hb := smooth_comp (f := Prod.fst) (g := Subtype.val) hQ.1 hinc
    exact ⟨R, l, Q, hR, hQ,
      transition_smooth (C i) (C j) Q _ Prod.snd hb hQ.2.1
        (fun z => z.1.property.1) (fun z => z.1.property.2),
      transition_smooth (C j) (C i) Q _ Prod.snd hb hQ.2.1
        (fun z => z.1.property.2) (fun z => z.1.property.1)⟩
  · intro i j x
    let y : ↥((C j).baseSet ∩ (C i).baseSet : Set B) := ⟨x.val, x.property.2, x.property.1⟩
    have hleft : Function.LeftInverse (g j i y) (g i j x) := by
      intro z
      apply chart_fiber_injective (C i) ⟨x.val, x.property.1⟩
      exact (hchart j i y (g i j x z)).trans (hchart i j x z)
    have hright : Function.RightInverse (g j i y) (g i j x) := by
      intro z
      apply chart_fiber_injective (C j) ⟨x.val, x.property.2⟩
      exact (hchart i j x (g j i y z)).trans (hchart j i y z)
    refine ⟨⟨⟨g i j x, g j i y, hleft, hright⟩, ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    · exact transition_smooth (C i) (C j) (A b₀) _ id
        (smooth_const (A b₀) T x.val) (smooth_id (A b₀))
        (fun _ => x.property.1) (fun _ => x.property.2)
    · exact transition_smooth (C j) (C i) (A b₀) _ id
        (smooth_const (A b₀) T x.val) (smooth_id (A b₀))
        (fun _ => x.property.2) (fun _ => x.property.1)
  · intro i b z
    apply chart_fiber_injective (C i) b
    exact hchart i i ⟨b.val, b.property, b.property⟩ z
  · intro i j l b hi hj hl z
    apply chart_fiber_injective (C l) ⟨b, hl⟩
    exact (hchart i l ⟨b, hi, hl⟩ z).trans
      ((hchart j l ⟨b, hj, hl⟩ (g i j ⟨b, hi, hj⟩ z)).trans
        (hchart i j ⟨b, hi, hj⟩ z)).symm

end Geo06.SmoothFiberBundleTransitions
