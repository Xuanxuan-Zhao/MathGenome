import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.TwistedLocalGenerator
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.CompactLocalDetection
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientationSignSystem

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientedCoverManifold
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open P202Specs.SingularChains (ordinaryFunctor)
open Top03Specs.TwistedLocalGenerator Top03Specs.OrientationSheetExactSequences
open Top03Specs.OrientationSignSystem (projection negGenerator sheetSwap)
open Top03Specs.OrientedCoverManifold (IsSignedSheet sheetProjection sheetProjectionPair)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Top03.TwistedLocalGenerator

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}

private abbrev homologyOf (n : ℕ) :=
  relativeHomologyFunctor.{0,0,u} ℤ ℤ (n : ℤ)

private theorem map_comp_apply {P Q T : Pair.{u}} (f : P ⟶ Q) (g : Q ⟶ T)
    (v : relativeHomology ℤ ℤ P (n : ℤ)) :
    ((homologyOf n).map (f ≫ g)).hom v =
      ((homologyOf n).map g).hom (((homologyOf n).map f).hom v) := by
  rw [Functor.map_comp]
  rfl

private theorem signedSheetAt
    (sheets : Top03Specs.OrientedCoverManifold.signedSheets.{u})
    (x : M) (g : IntegralFiber A x) :
    ∃ (B : CoordinateBall A) (b : SupportedGroup ℤ M B.closed n)
      (e : OpenPartialHomeomorph (IntegralCover A) M),
      IsGenerator ℤ b ∧ IsSignedSheet B b e ∧ lift (A := A) x g ∈ e.source := by
  open P202.LocalOrientation in
  obtain ⟨B, hx, _⟩ := coordinateBall_basis A x isOpen_univ (Set.mem_univ x)
  let E := P202.LocalOrientation.ballPointEquiv P202.LocalOrientation.ballRestriction ℤ B hx
  let b := E.symm g.val
  have hb := (P202.LocalOrientation.generator_map_iff ℤ E.symm g.val).mpr g.property
  obtain ⟨e, he⟩ := sheets A B b hb
  refine ⟨B, b, e, hb, he, ?_⟩
  rw [he.1]
  exact ⟨hx, (E.apply_symm_apply g.val).symm⟩

private theorem signedSheet_inj {B : CoordinateBall A} {b : SupportedGroup ℤ M B.closed n}
    {e : OpenPartialHomeomorph (IntegralCover A) M} (he : IsSignedSheet B b e) :
    Set.InjOn (projection A) e.source :=
  fun _ hz _ hw h => e.injOn hz hw ((he.2.2 _ hz).trans (h.trans (he.2.2 _ hw).symm))

private def sheetInclusion (x : M) (g : IntegralFiber A x) (U : Set (IntegralCover A))
    (hi : Set.InjOn (projection A) U) (hz : lift (A := A) x g ∈ U) :
    localPair U ⟨lift (A := A) x g, hz⟩ ⟶ coverPair A (deleted x) where
  map := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  mapsTo := by
    intro w hw he
    exact hw (Subtype.ext (hi w.property hz he))

private theorem sheetInclusion_restrict (x : M) (g : IntegralFiber A x)
    (U : Set (IntegralCover A)) (hi : Set.InjOn (projection A) U)
    (hz : lift (A := A) x g ∈ U) (v : LocalGroup ℤ U ⟨lift (A := A) x g, hz⟩ n) :
    restrict (A := A) x g (((homologyOf n).map (sheetInclusion x g U hi hz)).hom v) =
      ((homologyOf n).map (openLocalInclusion U ⟨lift (A := A) x g, hz⟩)).hom v := by
  have h : sheetInclusion x g U hi hz ≫ restrictionPair x g =
      openLocalInclusion U ⟨lift (A := A) x g, hz⟩ := PairMap.ext _ _ rfl
  exact (map_comp_apply (sheetInclusion x g U hi hz) (restrictionPair x g) v).symm.trans
    (congrArg (fun f => ((homologyOf n).map f).hom v) h)

private theorem sheetInclusion_projects (hp : Continuous (projection A))
    (x : M) (g : IntegralFiber A x) (U : Set (IntegralCover A))
    (hi : Set.InjOn (projection A) U) (hz : lift (A := A) x g ∈ U)
    (v : LocalGroup ℤ U ⟨lift (A := A) x g, hz⟩ n) :
    project hp x (((homologyOf n).map (sheetInclusion x g U hi hz)).hom v) =
      sheetProjection A U hp hi ⟨lift (A := A) x g, hz⟩ v := by
  have h : sheetInclusion x g U hi hz ≫ projectionPair hp x =
      sheetProjectionPair A U hp hi ⟨lift (A := A) x g, hz⟩ := PairMap.ext _ _ rfl
  exact (map_comp_apply (sheetInclusion x g U hi hz) (projectionPair hp x) v).symm.trans
    (congrArg (fun f => ((homologyOf n).map f).hom v) h)

private theorem sheetInclusion_other (x : M) (g k : IntegralFiber A x)
    (hne : lift (A := A) x k ≠ lift (A := A) x g)
    (U : Set (IntegralCover A)) (hi : Set.InjOn (projection A) U)
    (hz : lift (A := A) x g ∈ U) (v : LocalGroup ℤ U ⟨lift (A := A) x g, hz⟩ n) :
    restrict (A := A) x k (((homologyOf n).map (sheetInclusion x g U hi hz)).hom v) = 0 := by
  refine (map_comp_apply (sheetInclusion x g U hi hz) (restrictionPair x k) v).symm.trans ?_
  let f := sheetInclusion x g U hi hz ≫ restrictionPair x k
  have h_range : ∀ w : U, (w.val : IntegralCover A) ≠ lift (A := A) x k := by
    intro w he
    have hk : lift (A := A) x k ∈ U := he ▸ w.property
    exact hne (hi hk hz rfl)
  let P := localPair U ⟨lift (A := A) x g, hz⟩
  let Q := localPair (IntegralCover A) (lift (A := A) x k)
  let K := ordinaryFunctor.{0,0,u} ℤ ℤ
  let toSub : P.space ⟶ Q.sub :=
    TopCat.ofHom ⟨fun w => ⟨w.val, h_range w⟩, continuous_subtype_val.subtype_mk _⟩
  have hmap : relativeMap K f = 0 := by
    have hfac : f.map = toSub ≫ Q.inclusion := rfl
    apply (cancel_epi (P202Specs.RelativeSingularChains.projection K P)).mp
    rw [projection_map, comp_zero, hfac, K.map_comp, Category.assoc]
    change K.map toSub ≫ inclusion K Q ≫ cokernel.π (inclusion K Q) = 0
    rw [cokernel.condition, comp_zero]
  change (homologyMap (relativeMap K f) (n : ℤ)).hom v = 0
  rw [hmap, homologyMap_zero]
  rfl

/-- Excision in one signed sheet supplies a section of its point restriction.
The section contributes zero at every other lift and projects by the sheet map. -/
private theorem pointSection
    (sheets : Top03Specs.OrientedCoverManifold.signedSheets.{u})
    (comparison : Top03Specs.OrientedCoverManifold.localComparison.{u})
    (hp : Continuous (projection A)) (x : M) (g : IntegralFiber A x) :
    ∃ (s : LiftLocal (A := A) x g →ₗ[ℤ] CoverLocal A x)
      (c : LiftLocal (A := A) x g ≃ₗ[ℤ] LocalGroup ℤ M x n),
      (∀ a, restrict (A := A) x g (s a) = a) ∧
      (∀ k : IntegralFiber A x, lift (A := A) x k ≠ lift (A := A) x g →
        ∀ a, restrict (A := A) x k (s a) = 0) ∧
      ∀ a, project hp x (s a) = c a := by
  obtain ⟨B, b, e, _, he, hz⟩ := signedSheetAt sheets x g
  have hi := signedSheet_inj he
  let z : e.source := ⟨lift (A := A) x g, hz⟩
  have h := comparison A hp B b e he hi z
  have := h.1
  have := h.2
  let E := (asIso ((homologyOf n).map (openLocalInclusion e.source z))).toLinearEquiv
  let F := (asIso ((homologyOf n).map (sheetProjectionPair A e.source hp hi z))).toLinearEquiv
  let i := ((homologyOf n).map (sheetInclusion x g e.source hi hz)).hom
  refine ⟨i.comp E.symm.toLinearMap, E.symm.trans F, ?_, ?_, ?_⟩
  · intro a
    exact (sheetInclusion_restrict x g e.source hi hz (E.symm a)).trans
      (E.apply_symm_apply a)
  · intro k hk a
    exact sheetInclusion_other x g k hk e.source hi hz (E.symm a)
  · intro a
    exact sheetInclusion_projects hp x g e.source hi hz (E.symm a)

private theorem fiber_cases (x : M) (g : IntegralFiber A x) :
    lift (A := A) x (negGenerator g) ≠ lift (A := A) x g ∧
      ∀ w : IntegralCover A, projection A w = x →
        w = lift (A := A) x g ∨ w = lift (A := A) x (negGenerator g) :=
  (Top03.OrientationSignSystem.swapsSheets A).2.2 (lift (A := A) x g) |>.2

private theorem restrictions_injective (A' : Manifold n (IntegralCover A))
    (x : M) (g : IntegralFiber A x) :
    Function.Injective (fun v : CoverLocal A x =>
      (restrict (A := A) x g v, restrict (A := A) x (negGenerator g) v)) := by
  let K := projection A ⁻¹' ({x} : Set M)
  have hK : K = {lift (A := A) x g, lift (A := A) x (negGenerator g)} := by
    ext w
    constructor
    · intro hw
      exact (Set.mem_insert_iff.mpr ((fiber_cases (A := A) x g).2 w hw))
    · intro hw
      rcases Set.mem_insert_iff.mp hw with h | h
      · subst w
        rfl
      · have he : w = lift (A := A) x (negGenerator g) := h
        subst w
        rfl
  have hc : IsCompact K := hK ▸ (isCompact_singleton.insert _)
  have hi := Top03.CompactLocalDetection.localDetection n (IntegralCover A) A' K hc
  intro a b he
  apply hi
  funext ⟨w, hw⟩
  rcases (fiber_cases (A := A) x g).2 w hw with h | h
  · subst w
    exact congrArg Prod.fst he
  · subst w
    exact congrArg Prod.snd he

/-- The two ordinary deleted-point restrictions give the local coordinates. -/
theorem coordinates_conditional
    (sheets : Top03Specs.OrientedCoverManifold.signedSheets.{u})
    (comparison : Top03Specs.OrientedCoverManifold.localComparison.{u})
    (manifold : Top03Specs.OrientedCoverManifold.manifold.{u}) :
    Expected.coordinates.{u} := by
  intro n M _ _ _ A hp x g
  obtain ⟨A', _, _⟩ := manifold A
  obtain ⟨s, c, hs, hsOther, hsProject⟩ := pointSection sheets comparison hp x g
  obtain ⟨t, d, ht, htOther, htProject⟩ := pointSection sheets comparison hp x (negGenerator g)
  have hne := (fiber_cases (A := A) x g).1
  let r : CoverLocal A x →ₗ[ℤ]
      (LiftLocal (A := A) x g × LiftLocal (A := A) x (negGenerator g)) := {
    toFun v := (restrict (A := A) x g v, restrict (A := A) x (negGenerator g) v)
    map_add' a b := Prod.ext (map_add _ _ _) (map_add _ _ _)
    map_smul' a b := by
      simp only [RingHom.id_apply]
      apply Prod.ext
      · exact (congrArg (restrict (A := A) x g)
          (int_smul_eq_zsmul (CoverLocal A x).isModule a b)).trans (map_zsmul _ _ _)
      · exact (congrArg (restrict (A := A) x (negGenerator g))
          (int_smul_eq_zsmul (CoverLocal A x).isModule a b)).trans (map_zsmul _ _ _) }
  have hr := restrictions_injective A' x g
  have hst (a : LiftLocal (A := A) x g) (b : LiftLocal (A := A) x (negGenerator g)) :
      r (s a + t b) = (a, b) := by
    apply Prod.ext
    · change restrict (A := A) x g (s a + t b) = a
      rw [map_add, hs, htOther _ (Ne.symm hne), add_zero]
    · change restrict (A := A) x (negGenerator g) (s a + t b) = b
      rw [map_add, hsOther _ hne, ht, zero_add]
  let E := LinearEquiv.ofBijective r ⟨hr, fun ⟨a, b⟩ => ⟨s a + t b, hst a b⟩⟩
  have projects (v : CoverLocal A x) :
      project hp x v = c (E v).1 + d (E v).2 := by
    have hv : s (E v).1 + t (E v).2 = v := hr (hst (E v).1 (E v).2)
    rw [← hv, map_add, hsProject, htProject, hv]
  refine ⟨⟨E, c, d, fun _ => rfl, ?_, ?_, projects⟩⟩
  · intro B b _ e _ hi hz z a
    let v : CoverLocal A x := ((homologyOf n).map (sheetInclusion x g e.source hi hz)).hom a
    have h₁ := sheetInclusion_restrict x g e.source hi hz a
    have h₂ : restrict (A := A) x (negGenerator g) v = 0 :=
      sheetInclusion_other x g _ hne e.source hi hz a
    have h := projects v
    change project hp x v = c (restrict (A := A) x g v) +
      d (restrict (A := A) x (negGenerator g) v) at h
    rw [h₂, map_zero, add_zero] at h
    exact (congrArg c h₁.symm).trans
      (h.symm.trans (sheetInclusion_projects hp x g e.source hi hz a))
  · intro B b _ e _ hi hz z a
    let v : CoverLocal A x :=
      ((homologyOf n).map (sheetInclusion x (negGenerator g) e.source hi hz)).hom a
    have h₁ : restrict (A := A) x g v = 0 :=
      sheetInclusion_other x (negGenerator g) _ (Ne.symm hne) e.source hi hz a
    have h₂ := sheetInclusion_restrict x (negGenerator g) e.source hi hz a
    have h := projects v
    change project hp x v = c (restrict (A := A) x g v) +
      d (restrict (A := A) x (negGenerator g) v) at h
    rw [h₁, map_zero, zero_add] at h
    exact (congrArg d h₂.symm).trans
      (h.symm.trans (sheetInclusion_projects hp x (negGenerator g) e.source hi hz a))

/-- The split sequence uses the map of pairs induced by the cover projection. -/
theorem relativeProjection_conditional : Expected.relativeProjection.{u} := by
  intro n M _ A D x R
  apply (cancel_epi (P202Specs.RelativeSingularChains.projection
    (ordinaryFunctor ℤ ℤ) (coverPair A (deleted x)))).mp
  exact R.quotient.2.1.symm.trans
    ((congrArg (fun f => f ≫ P202Specs.RelativeSingularChains.projection
      (ordinaryFunctor ℤ ℤ) (localPair M x)) D.projection_eq).trans
        (projection_map (ordinaryFunctor ℤ ℤ) (projectionPair D.projectionContinuous x)).symm)

/-- The homology long exact sequence identifies twisted local homology with
the kernel of the sum. Vanishing in degree n+1 supplies injectivity. -/
theorem kernel_conditional : Expected.kernel.{u} := by
  intro n M _ A D x R g C
  let S := R.maps.first
  have hS : S.ShortExact := shortExact_of_degreewise_shortExact S
    (fun j => (R.split j).1.some.shortExact)
  have hrel : (ComplexShape.down ℤ).Rel ((n : ℤ) + 1) (n : ℤ) := by simp
  have hz : IsZero (S.X₃.homology ((n : ℤ) + 1)) :=
    Top03.CompactLocalDetection.aboveDimension n M A {x} isCompact_singleton _ (by omega)
  have hδ : hS.δ ((n : ℤ) + 1) (n : ℤ) hrel = 0 := hz.eq_of_src _ _
  have hi : Function.Injective (inject R) :=
    (ModuleCat.mono_iff_injective _).mp
      ((ShortComplex.exact_iff_mono _ hδ).mp (hS.homology_exact₁ _ _ hrel))
  have hrange :
      LinearMap.range (inject R) = LinearMap.ker (homologyMap R.maps.p (n : ℤ)).hom :=
    (hS.homology_exact₂ (n : ℤ)).moduleCat_range_eq_ker
  have hp : (homologyMap R.maps.p (n : ℤ)).hom = project D.projectionContinuous x :=
    congrArg (fun f : ordinary ℤ ℤ (coverPair A (deleted x)) ⟶ ordinary ℤ ℤ (localPair M x) =>
      (homologyMap f (n : ℤ)).hom) (relativeProjection_conditional D x R)
  have hsum (v : CoverLocal A x) :
      C.sum (C.split v) = project D.projectionContinuous x v := (C.projects v).symm
  have hf (v : TwistedLocal A x) : C.split (inject R v) ∈ LinearMap.ker C.sum := by
    have hv : inject R v ∈ LinearMap.range (inject R) := ⟨v, rfl⟩
    rw [hrange, hp] at hv
    exact (hsum _).trans hv
  let f := (C.split.toLinearMap.comp (inject R)).codRestrict (LinearMap.ker C.sum) hf
  have hbij : Function.Bijective f := by
    constructor
    · intro a b h
      exact hi (C.split.injective (congrArg Subtype.val h))
    · intro b
      have hv : C.split.symm b.val ∈ LinearMap.ker (project D.projectionContinuous x) := by
        rw [LinearMap.mem_ker, ← hsum, C.split.apply_symm_apply]
        exact b.property
      rw [← hp, ← hrange] at hv
      obtain ⟨a, ha⟩ := hv
      exact ⟨a, Subtype.ext ((congrArg C.split ha).trans (C.split.apply_symm_apply _))⟩
  exact ⟨⟨LinearEquiv.ofBijective f hbij, fun _ => rfl⟩⟩

private theorem projects_orientation
    (sheets : Top03Specs.OrientedCoverManifold.signedSheets.{u})
    (hp : Continuous (projection A)) (o : LocalChoice ℤ n (IntegralCover A))
    (ho : Top03Specs.OrientedCoverManifold.LiftsGenerator A hp o)
    (x : M) (g : IntegralFiber A x)
    (c : LiftLocal (A := A) x g ≃ₗ[ℤ] LocalGroup ℤ M x n)
    (hc : IsLocalComparison hp x g c) :
    c (o (lift (A := A) x g)) = g.val := by
  obtain ⟨B, b, e, hb, he, hz⟩ := signedSheetAt sheets x g
  have hi := signedSheet_inj he
  obtain ⟨a, ha, hp'⟩ := ho B b hb e he hi ⟨lift (A := A) x g, hz⟩
  exact (congrArg c ha.symm).trans ((hc B b hb e he hi hz a).trans hp')

private theorem kernel_first_injective {hp : Continuous (projection A)}
    {x : M} {g : IntegralFiber A x} (C : Coordinates hp x g) :
    Function.Injective (fun a : LinearMap.ker C.sum => C.positive a.val.1) := by
  intro a b h₁
  have ha : C.positive a.val.1 + C.negative a.val.2 = 0 := a.property
  have hb : C.positive b.val.1 + C.negative b.val.2 = 0 := b.property
  change C.positive a.val.1 = C.positive b.val.1 at h₁
  rw [← h₁] at hb
  exact Subtype.ext (Prod.ext (C.positive.injective h₁)
    (C.negative.injective (add_left_cancel (ha.trans hb.symm))))

/-- The unique preimage has the prescribed orientation at each lift, so its
normalization does not depend on the choice of ordering. -/
theorem generator_conditional
    (sheets : Top03Specs.OrientedCoverManifold.signedSheets.{u}) :
    Expected.generator.{u} := by
  intro n M _ A D x R A' o ho g C K
  let p := lift (A := A) x g
  let q := lift (A := A) x (negGenerator g)
  have hp := projects_orientation sheets D.projectionContinuous o.val ho x g
    C.positive C.positiveComparison
  have hq := projects_orientation sheets D.projectionContinuous o.val ho x (negGenerator g)
    C.negative C.negativeComparison
  let a : LinearMap.ker C.sum := ⟨(o.val p, o.val q), by
    change C.positive (o.val p) + C.negative (o.val q) = 0
    rw [hp, hq]
    exact add_neg_cancel _⟩
  let w := K.equiv.symm a
  have hcoords (v : TwistedLocal A x) :
      (K.equiv v).val = (restrict (A := A) x g (inject R v),
        restrict (A := A) x (negGenerator g) (inject R v)) :=
    (K.injects v).trans (C.restricts _)
  have hw : K.equiv w = a := K.equiv.apply_symm_apply a
  have hwcanonical : IsCanonical R o.val w := by
    have h := (hcoords w).symm.trans (congrArg Subtype.val hw)
    intro k
    rcases (fiber_cases (A := A) x g).2 (lift (A := A) x k) rfl with he | he
    · have hk : k = g := eq_of_heq (Sigma.mk.inj he).2
      subst k
      exact congrArg Prod.fst h
    · have hk : k = negGenerator g := eq_of_heq (Sigma.mk.inj he).2
      subst k
      exact congrArg Prod.snd h
  have hcanon (v : TwistedLocal A x) (hv : IsCanonical R o.val v) : K.equiv v = a := by
    apply Subtype.ext
    exact (hcoords v).trans (Prod.ext (hv g) (hv (negGenerator g)))
  refine ⟨⟨w, hwcanonical, fun v hv => K.equiv.injective ((hcanon v hv).trans hw.symm)⟩, ?_⟩
  intro v hv
  have hnorm : C.positive (K.equiv v).val.1 = g.val :=
    (congrArg (fun k : LinearMap.ker C.sum => C.positive k.val.1) (hcanon v hv)).trans hp
  have hscale (r : ℤ) :
      C.positive (r • K.equiv v).val.1 = (LocalGroup ℤ M x n).isModule.smul r g.val := by
    have hr : (r • K.equiv v).val.1 = r • (K.equiv v).val.1 := rfl
    calc
      _ = r • C.positive (K.equiv v).val.1 := (congrArg C.positive hr).trans (map_zsmul _ _ _)
      _ = r • g.val := congrArg (fun t : LocalGroup ℤ M x n => r • t) hnorm
      _ = _ := (int_smul_eq_zsmul (LocalGroup ℤ M x n).isModule r g.val).symm
  have hgen : IsGenerator ℤ (K.equiv v) := by
    constructor
    · intro r t h
      apply g.property.1
      exact (hscale r).symm.trans
        ((congrArg (fun k : LinearMap.ker C.sum => C.positive k.val.1) h).trans (hscale t))
    · intro k
      obtain ⟨r, hr⟩ := g.property.2 (C.positive k.val.1)
      exact ⟨r, kernel_first_injective C ((hscale r).trans hr)⟩
  exact ⟨(P202.LocalOrientation.generator_map_iff ℤ K.equiv v).mp hgen, hgen,
    Prod.ext hnorm ((congrArg (fun k : LinearMap.ker C.sum => C.negative k.val.2)
      (hcanon v hv)).trans hq)⟩

end Top03.TwistedLocalGenerator

universe v8_closure_fb2f881f4ca89b13_u0
theorem _root_.«Top03».«TwistedLocalGenerator».«coordinates» : _root_.«Top03Specs».«TwistedLocalGenerator».«Expected».«coordinates».{v8_closure_fb2f881f4ca89b13_u0} :=
  @_root_.«Top03».«TwistedLocalGenerator».«coordinates_conditional».{v8_closure_fb2f881f4ca89b13_u0} (@_root_.«Top03».«OrientedCoverManifold».«signedSheets».{v8_closure_fb2f881f4ca89b13_u0}) (@_root_.«Top03».«OrientedCoverManifold».«localComparison».{v8_closure_fb2f881f4ca89b13_u0}) (@_root_.«Top03».«OrientedCoverManifold».«manifold».{v8_closure_fb2f881f4ca89b13_u0})
theorem _root_.«Top03».«TwistedLocalGenerator».«generator» : _root_.«Top03Specs».«TwistedLocalGenerator».«Expected».«generator».{v8_closure_fb2f881f4ca89b13_u0} :=
  @_root_.«Top03».«TwistedLocalGenerator».«generator_conditional».{v8_closure_fb2f881f4ca89b13_u0} (@_root_.«Top03».«OrientedCoverManifold».«signedSheets».{v8_closure_fb2f881f4ca89b13_u0})
theorem _root_.«Top03».«TwistedLocalGenerator».«kernel» : _root_.«Top03Specs».«TwistedLocalGenerator».«Expected».«kernel».{v8_closure_fb2f881f4ca89b13_u0} :=
  @_root_.«Top03».«TwistedLocalGenerator».«kernel_conditional».{v8_closure_fb2f881f4ca89b13_u0}
theorem _root_.«Top03».«TwistedLocalGenerator».«relativeProjection» : _root_.«Top03Specs».«TwistedLocalGenerator».«Expected».«relativeProjection».{v8_closure_fb2f881f4ca89b13_u0} :=
  @_root_.«Top03».«TwistedLocalGenerator».«relativeProjection_conditional».{v8_closure_fb2f881f4ca89b13_u0}
