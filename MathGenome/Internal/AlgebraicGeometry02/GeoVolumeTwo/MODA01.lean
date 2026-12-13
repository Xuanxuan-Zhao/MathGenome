import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MODA01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GroupBoundary
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GroupLinePullback
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProjectiveFieldDescent
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open SchemeFoundations SchemeFoundations.LineBundleSpecs
open Specs.GeoVolumeTwo.GroupBoundary Specs.GeoVolumeTwo.FiniteNorm
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open private nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullSection_nonvanishing powerIsLineBundle
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
open private coheight_eq_zero_iff_generic
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

universe u
noncomputable section
namespace GeoVolumeTwo.MODA01
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

lemma ampleOfSections {X : Scheme.{u}} [CompactSpace X] (L : LineBundle X)
    (h : ∀ x : X, ∃ s : Γ(L.val,⊤), IsAffineOpen (nonvanishing s) ∧ x ∈ nonvanishing s) :
    IsAmple L := by
  apply SectionDenominators.ampleBasis
  intro x
  obtain ⟨s,a,hx⟩ := h x
  let e := (LineBundles.tensorUnitLeft L.val).symm
  exact ⟨_,⟨a,1,Nat.one_pos,e.hom.app ⊤ s,
    nonvanishing_iso L.property (powerIsLineBundle L 1) e s⟩,hx⟩

/-- A section on a product whose line comes from the first factor restricts to that line. -/
lemma sectionOnSlice {X Y : Scheme.{u}} (p : Y ⟶ X) (i : X ⟶ Y) (hi : i ≫ p = 𝟙 X)
    (M : LineBundle Y) (L : LineBundle X)
    (e : (Scheme.Modules.pullback p).obj L.val ≅ M.val) (s : Γ(M.val,⊤)) :
    ∃ t : Γ(L.val,⊤), nonvanishing t = i ⁻¹ᵁ nonvanishing s := by
  let b := (Scheme.Modules.pullback i).mapIso e.symm ≪≫
    (Scheme.Modules.pullbackComp i p).app L.val ≪≫
    eqToIso (congrArg (fun g => (Scheme.Modules.pullback g).obj L.val) hi) ≪≫
    (Scheme.Modules.pullbackId X).app L.val
  exact ⟨b.hom.app ⊤ (pullSection i s),
    (nonvanishing_iso (LineBundles.pullbackIsLineBundle i _ M.property) L.property b _).trans
      (pullSection_nonvanishing i M.property s)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] (G : SchemeOverRing k)
    [GrpObj G] [Smooth G.hom] [IsProper G.hom] [ConnectedSpace G.left]

omit [IsAlgClosed k] [GrpObj G] [Smooth G.hom] [IsProper G.hom] [ConnectedSpace G.left] in
lemma chartPresentation {r : ℕ} (C : Chart G r) :
    ∃ f : MvPolynomial (Fin r) k, f ≠ 0 ∧
      ∃ e : C.V.left ≅ Spec (.of (Localization.Away f)),
        e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f))) = C.V.hom := by
  let R := MvPolynomial (Fin r) k
  let f := (Scheme.ΓSpecIso (.of R)).hom C.a
  have ha : (Scheme.ΓSpecIso (.of R)).inv f = C.a := by simp [f]
  have h : f ≠ 0 := by
    intro hz
    obtain ⟨w⟩ := C.inhabited
    have hw : ∃ x : (space k r).left, x ∈ (space k r).left.basicOpen C.a := ⟨_,(C.q.left w).property⟩
    rw [← ha,hz,map_zero,Scheme.basicOpen_zero] at hw
    exact hw.elim fun _ hx => hx
  have H := GroupBoundary.principalIso (A := .of R) f
  rw [ha] at H
  obtain ⟨e,he⟩ := H
  refine ⟨f,h,e,?_⟩
  change _ = ((Spec (.of R)).basicOpen C.a).ι ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* R))
  rw [← he,Category.assoc,← Spec.map_comp]
  rfl

/-- Transport surjectivity of pullback on line bundles across an isomorphism over X. -/
lemma transfer {X Y Z : Scheme.{u}} (p : Y ⟶ X) (q : Z ⟶ X) (a : Y ⟶ Z) [IsIso a]
    (ha : a ≫ q = p)
    (h : ∀ M : LineBundle Z, ∃ L : LineBundle X,
      Nonempty ((Scheme.Modules.pullback q).obj L.val ≅ M.val)) (M : LineBundle Y) :
    ∃ L : LineBundle X, Nonempty ((Scheme.Modules.pullback p).obj L.val ≅ M.val) := by
  obtain ⟨L,⟨b⟩⟩ := h (LineBundles.pullbackLineBundle (inv a) M)
  exact ⟨L,⟨eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj L.val) ha.symm) ≪≫
    ((Scheme.Modules.pullbackComp a q).app L.val).symm ≪≫
    (Scheme.Modules.pullback a).mapIso b ≪≫
    (Scheme.Modules.pullbackComp a (inv a)).app M.val ≪≫
    eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj M.val) (IsIso.hom_inv_id a)) ≪≫
    (Scheme.Modules.pullbackId Y).app M.val⟩⟩

/-- Identify the principal open with the affine localization over k before applying descent. -/
lemma chartDescent {r : ℕ} (hr : 0 < r) (hd : schemeDimension G.left = r)
    (C : Chart G r) (M : LineBundle (G ⊗ C.V).left) :
    ∃ L : LineBundle G.left,
      Nonempty ((Scheme.Modules.pullback (fst G C.V).left).obj L.val ≅ M.val) := by
  obtain ⟨f,hf,e,he⟩ := chartPresentation G C
  let v := Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f)))
  let a := pullback.map G.hom C.V.hom G.hom v (𝟙 _) e.hom (𝟙 _)
    (by simp) (by rw [Category.comp_id]; exact he.symm)
  exact transfer (pullback.fst G.hom C.V.hom) (pullback.fst G.hom v) a
    (by simp [a,pullback.map]) (GroupLinePullback.fromBase G r hr hd f hf) M

lemma ampleClosed [CompactSpace G.left] : ∃ L : LineBundle G.left, IsAmple L := by
  let := GroupBoundary.integral G
  obtain ⟨r,hd,_⟩ := IntegralSchemeDimension.dimension k G.left G.hom
  by_cases hr : r = 0
  · subst r
    have unique (x : G.left) : x = genericPoint G.left := by
      apply (coheight_eq_zero_iff_generic G.left x).mp
      have h := Order.coheight_le_krullDim x
      rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := G.left))] at h
      change (Order.coheight x : WithBot ℕ∞) ≤ topologicalKrullDim G.left at h
      rw [hd] at h
      exact le_antisymm (WithBot.coe_le_coe.mp h) bot_le
    obtain ⟨B,hB⟩ := GroupBoundary.boundary G
    refine ⟨⟨_,B.line⟩,ampleOfSections _ ?_⟩
    intro x
    obtain ⟨y⟩ := B.inhabited
    refine ⟨B.sectionOne,?_⟩
    rw [hB,show x = y.val from (unique x).trans (unique y.val).symm]
    exact ⟨B.affine,y.property⟩
  obtain ⟨_,B,C,_,h,N,hv,hc⟩ := GroupBoundary.family G r (Nat.pos_of_ne_zero hr) hd
  obtain ⟨L,⟨e⟩⟩ := chartDescent G (Nat.pos_of_ne_zero hr) hd C N.line
  refine ⟨L,ampleOfSections L ?_⟩
  intro x
  have hx : x ∈ (⨆ v : Point C.V, locus C B h N v) := hc.symm ▸ trivial
  obtain ⟨v,hx⟩ := Opens.mem_iSup.mp hx
  have hi : sliceMap G v ≫ (fst G C.V).left = 𝟙 G.left := by
    exact congrArg (fun f : G ⟶ G => f.left) (lift_fst (𝟙 G) (toUnit G ≫ v))
  obtain ⟨t,ht⟩ := sectionOnSlice _ _ hi N.line L e (N.normSection (movedSection C B))
  refine ⟨t,?_⟩
  rw [ht]
  exact ⟨(hv v).1,hx⟩

theorem projective : Specs.GeoVolumeTwo.MODA01.projective.{u} := by
  intro k _ G _ _ _ _
  let K := AlgebraicClosure k
  let b := scalars k K
  let H : SchemeOverRing K := (baseChange b).obj G
  let : GrpObj H := changeGroup G b
  let : Smooth H.hom := inferInstanceAs (Smooth (pullback.snd G.hom b))
  let : IsProper H.hom := inferInstanceAs (IsProper (pullback.snd G.hom b))
  let : ConnectedSpace H.left := inferInstanceAs (ConnectedSpace ↥(pullback G.hom b))
  let := QuasiCompact.compactSpace_of_compactSpace H.hom
  obtain ⟨L,hL⟩ := ampleClosed H
  exact ProjectiveFieldDescent.descent k K (.inr inferInstance) G.hom L hL

end GeoVolumeTwo.MODA01
