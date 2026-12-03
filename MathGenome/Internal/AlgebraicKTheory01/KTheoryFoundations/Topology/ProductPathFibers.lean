import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ProductPathFibers
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import Mathlib.Topology.Subpath
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead

/-! Point-set comparisons for the actual compact-open path fibers. -/

open Topology
open scoped unitInterval

universe u v w
namespace KTheoryFoundations.Topology.ProductPathFibers

abbrev productFst := ProductPathFibersSpec.productFst
abbrev productSnd := ProductPathFibersSpec.productSnd

section PathFamilies

variable {D : Type*} {E : Type*} {B : Type*}
  [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace B]

private theorem fiber_ext {f : C(E, B)} {b : B} {p q : HomotopyFiber f b}
    (hx : p.val.1 = q.val.1) (hγ : ∀ t : I, p.val.2 t = q.val.2 t) : p = q :=
  Subtype.ext (Prod.ext hx (ContinuousMap.ext hγ))

private theorem continuous_fiberPath_eval {f : C(E, B)} {b : B} :
    Continuous (fun p : HomotopyFiber f b × I ↦ fiberPath p.1 p.2) :=
  continuous_eval.comp (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
    continuous_snd)

private theorem continuous_fiberTrack {f : C(E, B)} {b : B} :
    Continuous (fun p : HomotopyFiber f b ↦ p.val.2) :=
  continuous_snd.comp continuous_subtype_val

private theorem continuous_toFiber {f : C(E, B)} {b : B}
    (p : D → HomotopyFiber f b)
    (hx : Continuous (fun d ↦ (p d).val.1)) (hγ : Continuous (fun d ↦ (p d).val.2)) :
    Continuous p :=
  (hx.prodMk hγ).subtype_mk _

private def pathFamilyToFiber {f : C(E, B)} {b : B} (x : C(D, E))
    (γ : ∀ p, Path (f (x p)) b) (hγ : Continuous fun p : D × I ↦ γ p.1 p.2) :
    C(D, HomotopyFiber f b) :=
  ⟨fun p ↦ ⟨(x p, (γ p).toContinuousMap), (γ p).source, (γ p).target⟩,
    (x.continuous.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ hγ)).subtype_mk _⟩

private theorem continuous_subpath_family {a b : D → B} {γ : ∀ x, Path (a x) (b x)}
    (hγ : Continuous fun p : D × I ↦ γ p.1 p.2)
    {l r : D → I} (hl : Continuous l) (hr : Continuous r) :
    Continuous (fun p : D × I ↦ ((γ p.1).subpath (l p.1) (r p.1)) p.2) :=
  hγ.comp (continuous_fst.prodMk (Set.Icc.continuous_convexComb_prod.comp
    ((hl.comp continuous_fst).prodMk ((hr.comp continuous_fst).prodMk continuous_snd))))

end PathFamilies

section TrackHomotopies

variable {D : Type*} {E : Type*} {B : Type*}
  [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace B]
  {f : C(E, B)} {b : B}

private theorem continuous_track {x y : C(D, E)} (H : x.Homotopy y) :
    Continuous (fun p : D × I ↦ (H.evalAt p.1) p.2) :=
  H.continuous.comp (continuous_snd.prodMk continuous_fst)

private theorem continuous_repeat_family {m n : D → B} {γ : ∀ d, Path (m d) (n d)}
    (hγ : Continuous fun p : D × I ↦ γ p.1 p.2) :
    Continuous (fun p : (I × D) × I ↦ γ p.1.2 p.2) :=
  hγ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

private theorem continuous_pause_family {m n : D → B}
    (γ : ∀ d, Path (m d) (n d)) (hγ : Continuous fun p : D × I ↦ γ p.1 p.2) :
    Continuous (fun p : D × I ↦ ((Path.refl (m p.1)).trans (γ p.1)) p.2) := by
  have hm : Continuous (fun p : D × I ↦ m p.1) := by
    simpa only [Path.source] using
      (show Continuous (fun p : D × I ↦ γ p.1 0) from
        hγ.comp (continuous_fst.prodMk continuous_const))
  exact Path.trans_continuous_family (fun d ↦ Path.refl (m d)) hm γ hγ

/-- Remove the constant first half of a continuous family of paths. -/
private theorem remove_pause (x : C(D, E)) (γ : ∀ d, Path (f (x d)) b)
    (hγ : Continuous fun p : D × I ↦ γ p.1 p.2) :
    (pathFamilyToFiber x (fun d ↦ (Path.refl _).trans (γ d)) (continuous_pause_family γ hγ)).Homotopic
      (pathFamilyToFiber x γ hγ) := by
  let K := Path.Homotopy.reflTrans (⟨ContinuousMap.id I, rfl, rfl⟩ : Path (0 : I) 1)
  let δ (p : I × D) := (Path.Homotopy.reflTrans (γ p.2)).eval p.1
  have hδ : Continuous (fun p : (I × D) × I ↦ δ p.1 p.2) := by
    change Continuous (fun p : (I × D) × I ↦ γ p.1.2 (K (p.1.1, p.2)))
    exact hγ.comp ((continuous_snd.comp continuous_fst).prodMk
      (K.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  refine ⟨⟨pathFamilyToFiber (x.comp ContinuousMap.snd) δ hδ, ?_, ?_⟩⟩
  · intro d
    apply fiber_ext
    · rfl
    intro t
    exact congrArg (fun q : Path (f (x d)) b ↦ q t) (Path.Homotopy.eval_zero _)
  · intro d
    apply fiber_ext
    · rfl
    intro t
    exact congrArg (fun q : Path (f (x d)) b ↦ q t) (Path.Homotopy.eval_one _)

/-- Moving the point along a homotopy consumes the corresponding initial track. -/
private theorem slide_along {x y : C(D, E)} (H : x.Homotopy y)
    (γ : ∀ d, Path (f (y d)) b) (hγ : Continuous fun p : D × I ↦ γ p.1 p.2) :
    (pathFamilyToFiber x (fun d ↦ ((H.evalAt d).map f.continuous).trans (γ d))
      (Path.trans_continuous_family (fun d ↦ (H.evalAt d).map f.continuous)
        (f.continuous.comp (continuous_track H)) γ hγ)).Homotopic
    (pathFamilyToFiber y γ hγ) := by
  let α (d : D) := (H.evalAt d).map f.continuous
  have hα : Continuous (fun p : D × I ↦ α p.1 p.2) :=
    f.continuous.comp (continuous_track H)
  let δ (p : I × D) : Path (f (H p)) (f (y p.2)) :=
    ((α p.2).subpath p.1 1).cast rfl (α p.2).target.symm
  have hδ : Continuous (fun p : (I × D) × I ↦ δ p.1 p.2) :=
    continuous_subpath_family (γ := fun p : I × D ↦ α p.2) (r := fun _ ↦ 1)
      (continuous_repeat_family hα) continuous_fst continuous_const
  refine ContinuousMap.Homotopic.trans ?_ (remove_pause y γ hγ)
  refine ⟨⟨pathFamilyToFiber H.toContinuousMap (fun p ↦ (δ p).trans (γ p.2))
    (Path.trans_continuous_family δ hδ (fun p : I × D ↦ γ p.2)
      (continuous_repeat_family hγ)), ?_, ?_⟩⟩
  · intro d
    apply fiber_ext
    · exact H.apply_zero d
    intro t
    change ((δ (0, d)).trans (γ d)) t = ((α d).trans (γ d)) t
    have h : δ (0, d) = (α d).cast (congrArg f (H.apply_zero d)) rfl := by
      ext s
      change ((α d).subpath 0 1) s = α d s
      rw [Path.subpath_zero_one]
      rfl
    simp only [h, Path.trans_apply, Path.cast_coe]
  · intro d
    apply fiber_ext
    · exact H.apply_one d
    intro t
    change ((δ (1, d)).trans (γ d)) t = ((Path.refl _).trans (γ d)) t
    have h : δ (1, d) = (Path.refl (f (y d))).cast (congrArg f (H.apply_one d)) rfl := by
      ext s
      change ((α d).subpath 1 1) s = f (y d)
      simp [Path.subpath_self]
    simp only [h, Path.trans_apply, Path.cast_coe]

/-- Shorten a track and its reverse together, then remove the two pauses. -/
private theorem cancel_backtrack (x : C(D, E)) {m : D → B}
    (α : ∀ d, Path (f (x d)) (m d)) (hα : Continuous fun p : D × I ↦ α p.1 p.2)
    (γ : ∀ d, Path (f (x d)) b) (hγ : Continuous fun p : D × I ↦ γ p.1 p.2) :
    (pathFamilyToFiber x (fun d ↦ (α d).trans ((α d).symm.trans (γ d)))
      (Path.trans_continuous_family α hα (fun d ↦ (α d).symm.trans (γ d))
        (Path.trans_continuous_family (fun d ↦ (α d).symm)
          (hα.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))
          γ hγ))).Homotopic (pathFamilyToFiber x γ hγ) := by
  let α₁ (p : I × D) : Path (f (x p.2)) (α p.2 p.1) :=
    ((α p.2).subpath 0 p.1).cast (α p.2).source.symm rfl
  let α₂ (p : I × D) : Path (α p.2 p.1) (f (x p.2)) := (α₁ p).symm
  have h₁ : Continuous (fun p : (I × D) × I ↦ α₁ p.1 p.2) :=
    continuous_subpath_family (γ := fun p : I × D ↦ α p.2) (l := fun _ ↦ 0)
      (continuous_repeat_family hα) continuous_const continuous_fst
  have h₂ : Continuous (fun p : (I × D) × I ↦ α₂ p.1 p.2) :=
    h₁.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  let γ₀ (d : D) := (Path.refl _).trans (γ d)
  have h₀ : Continuous (fun p : D × I ↦ γ₀ p.1 p.2) := continuous_pause_family γ hγ
  refine ContinuousMap.Homotopic.trans
    (ContinuousMap.Homotopic.symm (f := pathFamilyToFiber x
      (fun d ↦ (Path.refl _).trans (γ₀ d)) (continuous_pause_family γ₀ h₀)) ?_)
    ((remove_pause x γ₀ h₀).trans (remove_pause x γ hγ))
  refine ⟨⟨pathFamilyToFiber (x.comp ContinuousMap.snd)
    (fun p ↦ (α₁ p).trans ((α₂ p).trans (γ p.2)))
    (Path.trans_continuous_family α₁ h₁ (fun p ↦ (α₂ p).trans (γ p.2))
      (Path.trans_continuous_family α₂ h₂ (fun p : I × D ↦ γ p.2)
        (continuous_repeat_family hγ))), ?_, ?_⟩⟩
  · intro d
    apply fiber_ext
    · rfl
    intro t
    change ((α₁ (0, d)).trans ((α₂ (0, d)).trans (γ d))) t =
      ((Path.refl _).trans ((Path.refl _).trans (γ d))) t
    have h : ∀ s : I, α₁ (0, d) s = f (x d) := by
      intro s
      change ((α d).subpath 0 0) s = f (x d)
      simp [Path.subpath_self]
    simp only [Path.trans_apply, α₂, Path.symm_apply, Function.comp_apply, Path.refl_apply, h]
  · intro d
    apply fiber_ext
    · rfl
    intro t
    change ((α₁ (1, d)).trans ((α₂ (1, d)).trans (γ d))) t =
      ((α d).trans ((α d).symm.trans (γ d))) t
    have h : ∀ s : I, α₁ (1, d) s = α d s := by
      intro s
      change ((α d).subpath 0 1) s = α d s
      rw [Path.subpath_zero_one]
      rfl
    simp only [Path.trans_apply, α₂, Path.symm_apply, Function.comp_apply, h]

end TrackHomotopies

section FixedBase

open P202Specs.Topology

private theorem weak_of_homotopy_inverse {E P : Type u}
    [TopologicalSpace E] [TopologicalSpace P] (a : C(E, P)) (d : C(P, E))
    (U : (d.comp a).Homotopic (ContinuousMap.id E))
    (V : (a.comp d).Homotopic (ContinuousMap.id P)) : IsWeakEquivalence a := by
  have hU := P202.Topology.weakHomotopyEquivalence_of_homotopic U.symm
    (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl E))
  have hV := P202.Topology.weakHomotopyEquivalence_of_homotopic V.symm
    (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl P))
  apply (whiteheadCompatibility a).2
  constructor
  · have hu : Function.Bijective (componentMap d ∘ componentMap a) := by
      simpa only [← P202.Topology.componentMap_comp] using hU.1
    have hv : Function.Injective (componentMap a ∘ componentMap d) := by
      simpa only [← P202.Topology.componentMap_comp] using hV.1.1
    exact hu.of_comp_left hv.of_comp
  · intro n e
    let A : PointedMap E P e (a e) := ⟨a, rfl⟩
    let D : PointedMap P E (a e) (d (a e)) := ⟨d, rfl⟩
    let A' : PointedMap E P (d (a e)) (a (d (a e))) := ⟨a, rfl⟩
    have hu : Function.Bijective (higherInduced n D ∘ higherInduced n A) := by
      rw [← MonoidHom.coe_comp, ← P202.Topology.higherInduced_comp]
      exact hU.2 n e
    have hv : Function.Injective (higherInduced n A' ∘ higherInduced n D) := by
      rw [← MonoidHom.coe_comp, ← P202.Topology.higherInduced_comp]
      exact (hV.2 n (a e)).1
    exact hu.of_comp_left hv.of_comp

set_option maxHeartbeats 600000 in
theorem fiberMap_weak : ProductPathFibersSpec.fiberMap_weak.{u} := by
  intro E P B a ha f g h b
  obtain ⟨d, ⟨U⟩, ⟨V⟩⟩ := ha
  have comm (e : E) : f e = g (a e) := DFunLike.congr_fun h e
  let F := HomotopyFiber f b
  let G := HomotopyFiber g b
  let A : C(F, G) := fiberMap a (ContinuousMap.id B) h b
  let pf := fiberProjection f b
  let pg := fiberProjection g b
  let v := V.compContinuousMap pg
  let u := U.compContinuousMap pf
  let α (q : G) : Path (f (d (pg q))) (g (pg q)) :=
    ((v.evalAt q).map g.continuous).cast (comm _) rfl
  have hα : Continuous (fun p : G × I ↦ α p.1 p.2) :=
    g.continuous.comp (continuous_track v)
  let R : C(G, F) := pathFamilyToFiber (d.comp pg) (fun q ↦ (α q).trans (fiberPath q))
    (Path.trans_continuous_family α hα fiberPath continuous_fiberPath_eval)
  have right : (A.comp R).Homotopic (ContinuousMap.id G) := by
    have H := slide_along (f := g) v fiberPath continuous_fiberPath_eval
    convert H using 1
    · ext q : 1
      apply fiber_ext
      · rfl
      · intro t
        rfl
    · ext q : 1
      apply fiber_ext
      · rfl
      · intro t
        rfl
  let β (p : F) : Path (f (d (a (pf p)))) b :=
    ((u.evalAt p).map f.continuous).trans (fiberPath p)
  have hβ : Continuous (fun p : F × I ↦ β p.1 p.2) :=
    Path.trans_continuous_family (fun p ↦ (u.evalAt p).map f.continuous)
      (f.continuous.comp (continuous_track u)) fiberPath continuous_fiberPath_eval
  let αA (p : F) : Path (f (d (a (pf p)))) (g (a (pf p))) := α (A p)
  have hαA : Continuous (fun p : F × I ↦ αA p.1 p.2) :=
    hα.comp ((A.continuous.comp continuous_fst).prodMk continuous_snd)
  let A' : C(F, G) := pathFamilyToFiber (a.comp pf) (fun p ↦ (αA p).symm.trans (β p))
    (Path.trans_continuous_family (fun p ↦ (αA p).symm)
      (hαA.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))) β hβ)
  have hcancel : (R.comp A').Homotopic (pathFamilyToFiber (d.comp (a.comp pf)) β hβ) := by
    have H := cancel_backtrack (f := f) (d.comp (a.comp pf)) αA hαA β hβ
    convert H using 1
    ext p : 1
    apply fiber_ext
    · rfl
    · intro t
      rfl
  have hslide : (pathFamilyToFiber (d.comp (a.comp pf)) β hβ).Homotopic (ContinuousMap.id F) := by
    have H := slide_along (f := f) u fiberPath continuous_fiberPath_eval
    convert H using 1 <;>
      exact ContinuousMap.ext (fun _ ↦ fiber_ext rfl (fun _ ↦ rfl))
  have left' := hcancel.trans hslide
  have hA : A.Homotopic A' := by
    have H := ((ContinuousMap.Homotopic.refl A).comp left').symm.trans
      (right.comp (ContinuousMap.Homotopic.refl A'))
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id, ContinuousMap.id_comp] using H
  exact weak_of_homotopy_inverse A R
    (((ContinuousMap.Homotopic.refl R).comp hA).trans left') right

end FixedBase

section CompactLifting

open P202Specs.Topology

variable {A : Type u} {D : Type u} [TopologicalSpace A] [TopologicalSpace D]

/-- A continuous bijection whose inverse lifts maps from compact Hausdorff spaces
induces bijections on components and homotopy groups. -/
private theorem weak_of_compact_lift (e : A ≃ D) (he : Continuous e)
    (lift : ∀ (S : CompHaus.{u}) (p : C(S, D)), Continuous (e.symm ∘ p)) :
    IsWeakEquivalence (⟨e, he⟩ : C(A, D)) := by
  let r : C(A, D) := ⟨e, he⟩
  have hl {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] (p : C(T, D)) :
      Continuous (e.symm ∘ p) := by
    let S : CompHaus.{u} := CompHaus.of (ULift.{u} T)
    exact (lift S ⟨fun x : S ↦ p x.down, p.continuous.comp continuous_uliftDown⟩).comp
      continuous_uliftUp
  constructor
  · change Function.Bijective (componentMap r)
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b (fun x y h ↦ ?_)
      obtain ⟨p⟩ : Joined (e x) (e y) := Quotient.exact h
      exact Quotient.sound (show Joined x y from
        ⟨⟨⟨e.symm ∘ p.toContinuousMap, hl p.toContinuousMap⟩,
          by simp, by simp⟩⟩)
    · intro d
      refine Quotient.inductionOn d (fun y ↦ ?_)
      exact ⟨ZerothHomotopy.mk (e.symm y), congrArg ZerothHomotopy.mk (e.apply_symm_apply y)⟩
  · intro n x
    let f : PointedMap A D x (r x) := ⟨r, rfl⟩
    change Function.Bijective (rawHigherMap n f)
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b (fun p q h ↦ ?_)
      have hh : GenLoop.Homotopic (cubeMap f p) (cubeMap f q) := Quotient.exact h
      obtain ⟨H⟩ := hh
      apply Quotient.sound
      refine ⟨⟨⟨⟨e.symm ∘ H.toHomotopy.toContinuousMap,
        hl H.toHomotopy.toContinuousMap⟩, ?_, ?_⟩, ?_⟩⟩
      · intro t
        change e.symm (H (0, t)) = p.val t
        rw [H.apply_zero]
        exact e.symm_apply_apply _
      · intro t
        change e.symm (H (1, t)) = q.val t
        rw [H.apply_one]
        exact e.symm_apply_apply _
      · intro s t ht
        change e.symm (H (s, t)) = p.val t
        rw [H.eq_fst s ht]
        exact e.symm_apply_apply _
    · intro a
      refine Quotient.inductionOn a (fun p ↦ ?_)
      let q : CubeMap (n + 1) x :=
        ⟨⟨e.symm ∘ p.val, hl p.val⟩, fun t ht ↦ by
          change e.symm (p.val t) = x
          exact (congrArg e.symm (GenLoop.boundary p t ht)).trans (e.symm_apply_apply x)⟩
      refine ⟨Quotient.mk _ q, congrArg (Quotient.mk _) ?_⟩
      exact GenLoop.ext _ _ (fun t ↦ e.apply_symm_apply (p t))

end CompactLifting

section Product

private def ordinarySnd (X B : TopCat.{u}) : C(X × B, B) := ContinuousMap.snd

private def productFiberEquiv (X B : TopCat.{u}) (b : B) :
    HomotopyFiber (productSnd X B) b ≃ HomotopyFiber (ordinarySnd X B) b where
  toFun p := ⟨p.val, p.property⟩
  invFun p := ⟨p.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem continuous_productFiberEquiv (X B : TopCat.{u}) (b : B) :
    Continuous (productFiberEquiv X B b) := by
  change Continuous (fun p : HomotopyFiber (productSnd X B) b ↦
    (⟨p.val, p.property⟩ : HomotopyFiber (ordinarySnd X B) b))
  apply continuous_toFiber
  · exact ((productFst X B).continuous.prodMk (productSnd X B).continuous).comp
      (fiberProjection (productSnd X B) b).continuous
  · exact continuous_fiberTrack (f := productSnd X B) (b := b)

private theorem productFiberEquiv_weak (X B : TopCat.{u}) (b : B) :
    IsWeakEquivalence (⟨productFiberEquiv X B b, continuous_productFiberEquiv X B b⟩ :
      C(HomotopyFiber (productSnd X B) b, HomotopyFiber (ordinarySnd X B) b)) := by
  apply weak_of_compact_lift
  intro S p
  let : CompactlyGeneratedSpace S.toTop := uCompactlyGeneratedSpace_of_continuous_maps
    (fun _ h ↦ h S (ContinuousMap.id S))
  change Continuous (fun s : S ↦ (⟨(p s).val, (p s).property⟩ :
    HomotopyFiber (productSnd X B) b))
  have hc := (fiberProjection (ordinarySnd X B) b).continuous.comp p.continuous
  apply continuous_toFiber
  · exact (compactlyGeneratedProductContinuity S.toTop X B (fun s ↦ (p s).val.1)).2
      ⟨continuous_fst.comp hc, continuous_snd.comp hc⟩
  · exact (continuous_fiberTrack (f := ordinarySnd X B) (b := b)).comp p.continuous

private theorem ordinaryProductFiber_weak (X B : TopCat.{u}) (b : B) :
    IsWeakEquivalence ((ContinuousMap.fst : C(X × B, X)).comp
      (fiberProjection (ordinarySnd X B) b)) := by
  let f := ordinarySnd X B
  let F := HomotopyFiber f b
  let r : C(F, X) := ContinuousMap.fst.comp (fiberProjection f b)
  let j : C(X, F) := ⟨fun x ↦ ⟨((x, b), ContinuousMap.const I b), rfl, rfl⟩,
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _⟩
  apply (whiteheadCompatibility r).2
  refine P202.Topology.weakHomotopyEquivalence_of_deformation r j (fun _ ↦ rfl) ?_
  let z : C(I × F, X × B) :=
    ⟨fun p ↦ (r p.2, fiberPath p.2 p.1),
      (r.continuous.comp continuous_snd).prodMk
        (continuous_fiberPath_eval.comp (continuous_snd.prodMk continuous_fst))⟩
  let γ (p : I × F) : Path (f (z p)) b :=
    ((fiberPath p.2).subpath p.1 1).cast rfl (fiberPath p.2).target.symm
  have hc : Continuous fun p : (I × F) × I ↦ γ p.1 p.2 := by
    apply continuous_subpath_family (γ := fun p : I × F ↦ fiberPath p.2) _ continuous_fst
      continuous_const
    exact continuous_fiberPath_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      continuous_snd)
  refine ⟨pathFamilyToFiber z γ hc, ?_, ?_⟩
  · intro p
    apply fiber_ext
    · exact Prod.ext rfl p.property.1
    · intro t
      change ((fiberPath p).subpath 0 1) t = p.val.2 t
      simp [Path.subpath_zero_one]
      rfl
  · intro p
    apply fiber_ext
    · exact Prod.ext rfl p.property.2
    · intro t
      change ((fiberPath p).subpath 1 1) t = b
      simp [Path.subpath_self]

theorem productFiberProjection_weak : ProductPathFibersSpec.productFiberProjection_weak.{u} := by
  intro X B b
  let e : C(HomotopyFiber (productSnd X B) b, HomotopyFiber (ordinarySnd X B) b) :=
    ⟨productFiberEquiv X B b, continuous_productFiberEquiv X B b⟩
  let r : C(HomotopyFiber (ordinarySnd X B) b, X) :=
    ContinuousMap.fst.comp (fiberProjection (ordinarySnd X B) b)
  change IsWeakEquivalence (r.comp e)
  exact (whiteheadCompatibility _).2
    (P202.Topology.weakHomotopyEquivalence_comp e r
      ((whiteheadCompatibility _).1 (productFiberEquiv_weak X B b))
      ((whiteheadCompatibility _).1 (ordinaryProductFiber_weak X B b)))

end Product
end KTheoryFoundations.Topology.ProductPathFibers
