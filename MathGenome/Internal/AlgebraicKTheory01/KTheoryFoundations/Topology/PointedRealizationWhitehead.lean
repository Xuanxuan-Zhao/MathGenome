import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PointedRealizationWhitehead
import Batteries.Tactic.OpenPrivate

/-! Based Whitehead for a simplicial map with marked vertices. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory Opposite
open scoped Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.Topology

open private cylinder cylinderBody cylinderSource cylinderTarget cylinderProjection
  cylinderBody_projection cylinderSource_projection cylinderTarget_projection
  exists_realizationCylinderIso realizationCylinder_isPushout topMappingCylinder_isPushout
  realizationMono_deformation weak_cancel_right
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

open private realizationMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def markedLine {X : SSet.{u}} (x : X _⦋0⦌) : Δ[1] ⟶ X ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _)

private abbrev markedEdge {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    Δ[1] ⟶ cylinder f :=
  markedLine x ≫ cylinderBody f

private abbrev markedBottom {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (cylinder f) _⦋0⦌ :=
  (cylinderSource f).app _ x

private abbrev reducedCylinder {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :=
  coequalizer (markedEdge f x) (SSet.const (markedBottom f x))

private abbrev collapse {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    cylinder f ⟶ reducedCylinder f x :=
  coequalizer.π _ _

private abbrev reducedSource {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    X ⟶ reducedCylinder f x :=
  cylinderSource f ≫ collapse f x

private abbrev reducedTarget {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    Y ⟶ reducedCylinder f x :=
  cylinderTarget f ≫ collapse f x

private def reducedProjection {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    reducedCylinder f x ⟶ Y :=
  coequalizer.desc (cylinderProjection f) (by
    rw [Category.assoc, cylinderBody_projection, ← Category.assoc, markedLine, lift_fst,
      SSet.const_comp, SSet.const_comp, ← NatTrans.comp_app_apply, cylinderSource_projection])

private lemma collapse_projection {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    collapse f x ≫ reducedProjection f x = cylinderProjection f :=
  coequalizer.π_desc _ _

private lemma reducedSource_projection {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    reducedSource f x ≫ reducedProjection f x = f := by
  rw [Category.assoc, collapse_projection, cylinderSource_projection]

private lemma reducedTarget_projection {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    reducedTarget f x ≫ reducedProjection f x = 𝟙 Y := by
  rw [Category.assoc, collapse_projection, cylinderTarget_projection]

/-- The collapsed edge identifies just one bottom simplex in each degree with
the target, leaving the entire bottom embedded. -/
private lemma reducedSource_mono {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    Mono (reducedSource f x) := by
  classical
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  obtain ⟨⟨k⟩, rfl⟩ := Opposite.op_surjective n
  let n := op ⦋k⦌
  let xn : X.obj n := X.map (n.unop.const _ 0).op x
  let a : (X ⊗ Δ[1]).obj n ⟶ Option (X.obj n) :=
    ↾fun z ↦ if z.2 (0 : Fin (k + 1)) = 0 ∧ z.1 ≠ xn then some z.1 else none
  let b : Y.obj n ⟶ Option (X.obj n) := ↾fun _ ↦ none
  let Q := (SSet.evaluation.{u}.obj n).map_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) f)
  have h : (SSet.ι₁ : X ⟶ X ⊗ Δ[1]).app n ≫ a = f.app n ≫ b := by
    apply ConcreteCategory.hom_ext
    intro z
    change (if (1 : Fin 2) = 0 ∧ z ≠ xn then some z else none) = none
    simp
  let d := Q.desc a b h
  have hbody (z : (X ⊗ Δ[1]).obj n) :
      d ((cylinderBody f).app n z) = a z :=
    CategoryTheory.congr_fun (Q.inl_desc a b h) z
  have hbottom (z : X.obj n) :
      d ((cylinderSource f).app n z) = if z ≠ xn then some z else none := by
    change d ((cylinderBody f).app n (SSet.ι₀.app n z)) = _
    rw [hbody]
    change (if (0 : Fin 2) = 0 ∧ z ≠ xn then some z else none) = _
    simp
  have w : (markedEdge f x).app n ≫ d =
      (SSet.const (X := Δ[1]) (markedBottom f x)).app n ≫ d := by
    apply ConcreteCategory.hom_ext
    intro z
    change d ((cylinderBody f).app n ((markedLine x).app n z)) =
      d ((SSet.const (X := Δ[1]) (markedBottom f x)).app n z)
    rw [hbody]
    have he : SSet.const (X := Δ[1]) (markedBottom f x) =
        SSet.const x ≫ cylinderSource f := (SSet.const_comp x _).symm
    rw [he]
    change (if z (0 : Fin (k + 1)) = 0 ∧ xn ≠ xn then some xn else none) =
      d ((cylinderSource f).app n xn)
    rw [hbottom]
    simp
  let R := isColimitCoforkMapOfIsColimit (SSet.evaluation.{u}.obj n)
    (coequalizer.condition _ _)
    (coequalizerIsCoequalizer (markedEdge f x) (SSet.const (markedBottom f x)))
  let d' := Cofork.IsColimit.desc R d w
  have hd' (z : (cylinder f).obj n) : d' ((collapse f x).app n z) = d z :=
    CategoryTheory.congr_fun (Cofork.IsColimit.π_desc' R d w) z
  have hd (z : X.obj n) :
      d' ((reducedSource f x).app n z) = if z ≠ xn then some z else none := by
    change d' ((collapse f x).app n ((cylinderSource f).app n z)) = _
    rw [hd', hbottom]
  intro z z' hzz
  have hh := (hd z).symm.trans ((congrArg d' hzz).trans (hd z'))
  by_cases hz : z = xn <;> by_cases hz' : z' = xn
  · exact hz.trans hz'.symm
  · simp [hz, hz'] at hh
  · simp [hz, hz'] at hh
  · simpa [hz, hz'] using hh

/-- The reduced cylinder retracts to its target by sliding up the ordinary
cylinder. The slide descends because it preserves the marked vertical line. -/
private theorem reducedCylinder_deformation {X Y : SSet.{u}} (f : X ⟶ Y)
    (x : X _⦋0⦌) :
    ∃ H : (ContinuousMap.id (realization.obj (reducedCylinder f x))).Homotopy
        ((realization.map (reducedTarget f x)).hom.comp
          (realization.map (reducedProjection f x)).hom),
      (∀ t y, H (t, realization.map (reducedTarget f x) y) =
        realization.map (reducedTarget f x) y) ∧
      realization.map (reducedSource f x) (vertex x) =
        realization.map (reducedTarget f x) (realization.map f (vertex x)) := by
  obtain ⟨e, he₀, he₁, hef⟩ := exists_realizationCylinderIso X
  let F := (realization.map f).hom
  let B := realization.obj (reducedCylinder f x)
  let q := realization.map (collapse f x)
  let j := realization.map (reducedTarget f x)
  let p := realization.map (reducedProjection f x)
  have hj (y : realization.obj Y) : j y = q (realization.map (cylinderTarget f) y) :=
    CategoryTheory.congr_fun (realization.map_comp (cylinderTarget f) (collapse f x)) y
  let Q := realizationCylinder_isPushout f he₁
  let Q' := topMappingCylinder_isPushout (realization.map f)
  let E := Q.isoIsPushout _ _ Q'
  let c := P202.Topology.MappingCylinder.cylinder F
  let top := P202.Topology.MappingCylinder.top F
  let r := P202.Topology.MappingCylinder.retract F
  have hbody (z : realization.obj (X ⊗ Δ[1])) :
      E.inv (c (e.hom z)) = realization.map (cylinderBody f) z := by
    apply (TopCat.homeoOfIso E).injective
    change E.hom (E.inv (c (e.hom z))) = _
    rw [E.inv_hom_id_apply]
    have h := CategoryTheory.congr_fun (Q.inl_isoIsPushout_hom _ _ Q') (e.hom z)
    change E.hom (realization.map (cylinderBody f) (e.inv (e.hom z))) = _ at h
    rw [e.hom_inv_id_apply] at h
    exact h.symm
  have htop (y : realization.obj Y) :
      E.inv (top y) = realization.map (cylinderTarget f) y := by
    apply (TopCat.homeoOfIso E).injective
    change E.hom (E.inv (top y)) = _
    rw [E.inv_hom_id_apply]
    exact (CategoryTheory.congr_fun (Q.inr_isoIsPushout_hom _ _ Q') y).symm
  have hproj : q ≫ p = E.hom ≫ TopCat.ofHom r := by
    rw [← realization.map_comp, collapse_projection]
    apply Q.hom_ext
    · rw [Q.inl_isoIsPushout_hom_assoc]
      have he : e.inv ≫ realization.map (fst X Δ[1]) = TopCat.ofHom ContinuousMap.fst := by
        rw [← hef, Iso.inv_hom_id_assoc]
      rw [Category.assoc, ← realization.map_comp (cylinderBody f) (cylinderProjection f),
        cylinderBody_projection, realization.map_comp, ← Category.assoc, he]
      ext z : 1
      rfl
    · rw [Q.inr_isoIsPushout_hom_assoc, ← realization.map_comp, cylinderTarget_projection,
        realization.map_id]
      ext y : 1
      rfl
  let a := realization.map (markedEdge f x)
  let b := realization.map (SSet.const (X := Δ[1]) (markedBottom f x))
  let z₀ := vertex (markedBottom f x)
  have hb (z : realization.obj (Δ[1] : SSet.{u})) : b z = z₀ := realizationMap_const _ _
  let R := isColimitCoforkMapOfIsColimit realization
    (coequalizer.condition _ _)
    (coequalizerIsCoequalizer (markedEdge f x) (SSet.const (markedBottom f x)))
  have hmark (z : realization.obj (Δ[1] : SSet.{u})) : q (a z) = q z₀ := by
    rw [← hb z]
    have hc : a ≫ q = b ≫ q := by
      change realization.map (markedEdge f x) ≫ q =
        realization.map (SSet.const (markedBottom f x)) ≫ q
      dsimp only [q]
      rw [← realization.map_comp, ← realization.map_comp]
      exact congrArg realization.map (coequalizer.condition (markedEdge f x) _)
    exact CategoryTheory.congr_fun hc z
  let ℓ := realization.map (markedLine x)
  have hfst (z : realization.obj (Δ[1] : SSet.{u})) : (e.hom (ℓ z)).1 = vertex x := by
    change (ℓ ≫ e.hom ≫ TopCat.ofHom ContinuousMap.fst) z = _
    rw [hef, ← realization.map_comp, markedLine, lift_fst]
    exact realizationMap_const _ _
  have hsnd (z : realization.obj (Δ[1] : SSet.{u})) :
      realization.map (snd X Δ[1]) (ℓ z) = z := by
    change (ℓ ≫ realization.map (snd X Δ[1])) z = z
    rw [← realization.map_comp, markedLine, lift_snd, realization.map_id]
    rfl
  have hrange (t : I) : ∃ z, e.hom (ℓ z) = (vertex x, t) := by
    let w := e.inv (vertex x, t)
    refine ⟨realization.map (snd X Δ[1]) w, ?_⟩
    obtain ⟨pair, hpair⟩ := realizationProduct X Δ[1]
    have hw : e.hom w = (vertex x, t) := e.inv_hom_id_apply _
    suffices ℓ (realization.map (snd X Δ[1]) w) = w by rw [this, hw]
    apply (TopCat.homeoOfIso pair).injective
    change pair.hom _ = pair.hom w
    rw [hpair, hpair, hsnd]
    apply Prod.ext
    · have hfst' (v : realization.obj (X ⊗ Δ[1])) :
          realization.map (fst X Δ[1]) v = (e.hom v).1 :=
        (CategoryTheory.congr_fun hef v).symm
      rw [hfst', hfst', hfst, hw]
    · rfl
  have ha_body (z : realization.obj (Δ[1] : SSet.{u})) :
      a z = realization.map (cylinderBody f) (ℓ z) :=
    CategoryTheory.congr_fun (realization.map_comp (markedLine x) (cylinderBody f)) z
  have hline (t : I) : q (E.inv (c (vertex x, t))) = q z₀ := by
    obtain ⟨z, hz⟩ := hrange t
    rw [← hz, hbody, ← ha_body]
    exact hmark z
  have ha (z : realization.obj (Δ[1] : SSet.{u})) :
      E.hom (a z) = c (vertex x, (e.hom (ℓ z)).2) := by
    rw [ha_body, ← hbody, E.inv_hom_id_apply]
    exact congrArg c (Prod.ext (hfst z) rfl)
  have ha₀ : E.hom z₀ = c (vertex x, 0) := by
    have hz : z₀ = realization.map (cylinderSource f) (vertex x) :=
      ((vertexNaturality (cylinderSource f) x)).symm
    have hz' : realization.map (cylinderSource f) (vertex x) =
        realization.map (cylinderBody f) (realization.map SSet.ι₀ (vertex x)) :=
      CategoryTheory.congr_fun (realization.map_comp SSet.ι₀ (cylinderBody f)) _
    have hzero : e.hom (realization.map SSet.ι₀ (vertex x)) = (vertex x, 0) :=
      CategoryTheory.congr_fun he₀ (vertex x)
    rw [hz, hz', ← hbody, E.inv_hom_id_apply, hzero]
  let L : C(realization.obj (cylinder f) × I, B) :=
    q.hom.comp (E.inv.hom.comp ((P202.Topology.MappingCylinder.slide F).toContinuousMap.comp
      ((ContinuousMap.snd : C(realization.obj (cylinder f) × I, I)).prodMk
        (E.hom.hom.comp ContinuousMap.fst))))
  have hL (z : realization.obj (cylinder f)) (t : I) :
      L (z, t) = q (E.inv (P202.Topology.MappingCylinder.slide F (t, E.hom z))) := rfl
  let L' : realization.obj (cylinder f) ⟶ TopCat.of C(I, B) := TopCat.ofHom L.curry
  have w : a ≫ L' = b ≫ L' := by
    ext z : 1
    apply ContinuousMap.ext
    intro t
    change L (a z, t) = L (b z, t)
    rw [hb, hL, hL, ha, ha₀]
    change q (E.inv (P202.Topology.MappingCylinder.slideAt F t (c (vertex x, _)))) =
      q (E.inv (P202.Topology.MappingCylinder.slideAt F t (c (vertex x, 0))))
    rw [P202.Topology.MappingCylinder.slideAt_cylinder, P202.Topology.MappingCylinder.slideAt_cylinder, hline, hline]
  let J := Cofork.IsColimit.desc R L' w
  let K : C(B × I, B) :=
    ⟨fun z ↦ J z.1 z.2, ContinuousMap.continuous_uncurry_of_continuous J.hom⟩
  have hK (z : realization.obj (cylinder f)) (t : I) : K (q z, t) = L (z, t) :=
    DFunLike.congr_fun (CategoryTheory.congr_fun (Cofork.IsColimit.π_desc' R L' w) z) t
  let kt (t : I) : B ⟶ B :=
    TopCat.ofHom (K.comp ((ContinuousMap.id B).prodMk (ContinuousMap.const B t)))
  have h₀ : kt 0 = 𝟙 B := by
    apply Cofork.IsColimit.hom_ext R
    ext z : 1
    change K (q z, 0) = q z
    rw [hK, hL, (P202.Topology.MappingCylinder.slide F).apply_zero,
      ContinuousMap.id_apply, E.hom_inv_id_apply]
  have h₁ : kt 1 = p ≫ j := by
    apply Cofork.IsColimit.hom_ext R
    ext z : 1
    change K (q z, 1) = j (p (q z))
    rw [hK, hL, (P202.Topology.MappingCylinder.slide F).apply_one]
    change q (E.inv (top (r (E.hom z)))) = j (p (q z))
    rw [htop, ← hj]
    exact congrArg j (CategoryTheory.congr_fun hproj z).symm
  refine ⟨⟨K.comp ⟨Prod.swap, continuous_swap⟩, CategoryTheory.congr_fun h₀,
    CategoryTheory.congr_fun h₁⟩, ?_, ?_⟩
  · intro t y
    change K (j y, t) = j y
    rw [hj, hK, hL, ← htop, E.inv_hom_id_apply]
    exact congrArg (fun z ↦ q (E.inv z)) (P202.Topology.MappingCylinder.slideAt_top F t y)
  · have h := hline 1
    rw [P202.Topology.MappingCylinder.cylinder_one, htop, ← hj] at h
    rw [realization.map_comp (cylinderSource f) (collapse f x)]
    change q (realization.map (cylinderSource f) (vertex x)) = j (F (vertex x))
    rw [vertexNaturality (cylinderSource f)]
    exact h.symm

/-- Compose a homotopy on both sides and retain a point at which it is fixed. -/
private def compHomotopyRel {U V W Z : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace Z]
    {a b : C(V, W)} (H : a.Homotopy b) (l : C(U, V)) (r : C(W, Z)) (z : U)
    (h : ∀ t, H (t, l z) = a (l z)) :
    (r.comp (a.comp l)).HomotopyRel (r.comp (b.comp l)) {z} where
  toHomotopy := (ContinuousMap.Homotopy.refl r).comp (H.compContinuousMap l)
  prop' t z' hz' := by
    have hz : z' = z := Set.mem_singleton_iff.mp hz'
    subst z'
    exact congrArg r (h t)

theorem realizedPointedWhitehead :
    PointedRealizationWhiteheadSpec.realizedPointedWhitehead.{u} := by
  intro X Y f x y hxy hf
  let F := (realization.map f).hom
  let i := (realization.map (reducedSource f x)).hom
  let j := (realization.map (reducedTarget f x)).hom
  let p := (realization.map (reducedProjection f x)).hom
  have hF : p.comp i = F := by
    change (realization.map (reducedSource f x) ≫
      realization.map (reducedProjection f x)).hom = _
    rw [← realization.map_comp, reducedSource_projection]
  have hj : Function.LeftInverse p j := by
    intro b
    change (realization.map (reducedTarget f x) ≫ realization.map (reducedProjection f x)) b = b
    rw [← realization.map_comp, reducedTarget_projection, realization.map_id]
    rfl
  have hxy' : F (vertex x) = vertex y := by
    change realization.map f (vertex x) = _
    rw [vertexNaturality f x, hxy]
  obtain ⟨H, Hfix, Hpoint⟩ := reducedCylinder_deformation f x
  change i (vertex x) = j (F (vertex x)) at Hpoint
  rw [hxy'] at Hpoint
  have hp : IsWeakEquivalence p := (whiteheadCompatibility p).mpr
    (P202.Topology.weakHomotopyEquivalence_of_deformation p j hj H)
  have hi : IsWeakEquivalence i := weak_cancel_right (f := reducedSource f x)
    (g := reducedProjection f x) hp (by rwa [reducedSource_projection])
  let := reducedSource_mono f x
  obtain ⟨r, D, hri, D₀, D₁, Dfix⟩ := realizationMono_deformation (reducedSource f x) hi
  let H' : (ContinuousMap.id _).HomotopyRel (j.comp p) {j (vertex y)} :=
    ⟨H, fun t _ hz ↦ Set.mem_singleton_iff.mp hz ▸ Hfix t (vertex y)⟩
  let D' : (ContinuousMap.id _).HomotopyRel (i.comp r) {i (vertex x)} :=
    ⟨⟨⟨fun z ↦ D (z.2, z.1), D.continuous.comp continuous_swap⟩, D₀, D₁⟩,
      fun t _ hz ↦ Set.mem_singleton_iff.mp hz ▸ Dfix (vertex x) t⟩
  let g := r.comp j
  have hg : g (vertex y) = vertex x := by
    change r (j (vertex y)) = _
    rw [← Hpoint]
    exact hri (vertex x)
  let hl := compHomotopyRel H'.symm.toHomotopy i r (vertex x)
    (fun t ↦ H'.symm.eq_fst t (Set.mem_singleton_iff.mpr Hpoint))
  let hr := compHomotopyRel D'.symm.toHomotopy j p (vertex y)
    (fun t ↦ D'.symm.eq_fst t (Set.mem_singleton_iff.mpr Hpoint.symm))
  refine ⟨⟨⟨F, hxy'⟩, ⟨g, hg⟩, ?_, ?_⟩, rfl⟩
  · change (g.comp F).HomotopyRel (ContinuousMap.id _) {vertex x}
    exact hl.cast (by rw [← hF]; rfl) (ContinuousMap.ext hri)
  · change (F.comp g).HomotopyRel (ContinuousMap.id _) {vertex y}
    exact hr.cast (by rw [← hF]; rfl) (ContinuousMap.ext hj)

theorem realizedBasedRightInverse :
    PointedRealizationWhiteheadSpec.realizedBasedRightInverse.{u} := by
  intro X Y f x y hxy hf s hs
  obtain ⟨e, he⟩ := realizedPointedWhitehead f x y hxy hf
  rw [← he] at hs ⊢
  obtain ⟨Hs⟩ := hs
  let F := e.forward.map
  let g := e.backward.map
  have hs' : s.map.HomotopicRel g {vertex y} := by
    let H := compHomotopyRel e.left.symm.toHomotopy s.map (ContinuousMap.id _) (vertex y)
      (fun t ↦ e.left.symm.eq_fst t (Set.mem_singleton_iff.mpr s.point))
    let K := Hs.compContinuousMap g
    exact ⟨(H.cast rfl rfl).trans
      (K.cast rfl (ContinuousMap.comp_id _))⟩
  obtain ⟨H⟩ := hs'
  let J := compHomotopyRel H.toHomotopy F (ContinuousMap.id _) (vertex x)
    (fun t ↦ H.eq_fst t (Set.mem_singleton_iff.mpr e.forward.point))
  exact ⟨(J.cast (ContinuousMap.id_comp _) (ContinuousMap.id_comp _)).trans e.left⟩

end KTheoryFoundations.Topology
