import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CompletedResolution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CanonicalImprovement
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MaximalModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SURA12
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open scoped AlgebraicGeometry
open Specs.GeoVolumeTwo.CanonicalImprovement (singular)
open Specs.SchemeFoundations.IntegralSchemeNormalization
open SchemeFoundations.NormalizationDominantFactorization
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)
open private fromSpecStalk_flat isIso_stalkMap_of_flat_preimmersion
  isIso_stalkMap_of_restrict pointIdeal_support
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private off from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GlobalSteps

universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace GeoVolumeTwo.CompletedResolution
open CanonicalImprovement SURA12 ExceptionalDual ContractedInjection
variable {X Y : Scheme.{u}}

/-- Each closed singularity has a flat local model satisfying the double point hypotheses. -/
def Charts (Y : Scheme.{u}) : Prop :=
  ∀ p : Y, IsClosed ({p} : Set Y) → Bad Y p →
    ∃ (R : CommRingCat.{u}) (_ : IsLocalRing R) (_ : IsNoetherianRing R),
      DoubleEquation.Hyp R ∧ Model R Y p

/-- Use SUR-A11 on the local model. On the exceptional fibre the pullback identifies stalks, and off that fibre the blowup is an isomorphism. -/
lemma advanceCharts [IsIntegral Y] [IsNoetherian Y] (hn : Y.IsNormal) (ch : Charts Y)
    (p : Y) (hc : IsClosed ({p} : Set Y)) (hs : Bad Y p) :
    IsNormalModification (pointBlowup Y p).hom ∧ Charts (pointBlowup Y p).left := by
  have hm := blow p hc (by
    rintro rfl
    exact hs (inferInstanceAs (IsRegularLocalRing Y.functionField)))
  obtain ⟨R,hl,hno,h,j,hj,hj',rfl⟩ := ch p hc hs
  let g := (pointBlowup Y (j (closedPoint R))).hom
  have : IsIntegral (pointBlowup Y (j (closedPoint R))).left := hm.2.1
  have : IsProper g := hm.2.2.1
  have sq : ∃ i, IsPullback i (B R).hom g j := by
    have H := GlobalSteps.blow j (closedPoint R) hc
    unfold pointBlowup at H
    rw [center_eq] at H
    exact H
  obtain ⟨i,hi⟩ := sq
  have : Flat i := MorphismProperty.of_isPullback hi.flip hj
  have : IsPreimmersion i := MorphismProperty.of_isPullback hi.flip hj'
  have := h.1
  have := h.2.1
  have := h.2.2.1
  have succ := (DoubleEquation.result R h).1
  obtain ⟨_,_,_,d,s,ps,v,_⟩ := h
  have nr := (SURA11.result R d s ps v).1.2
  refine ⟨⟨hm,?_⟩,?_⟩
  · intro x
    by_cases hx : g x = j (closedPoint R)
    · obtain ⟨q,rfl,_⟩ := Scheme.exists_preimage_of_isPullback hi x (closedPoint R) hx
      have := isIso_stalkMap_of_flat_preimmersion i q
      obtain ⟨dom,ic⟩ := nr q
      exact ⟨inferInstance,IsIntegrallyClosed.of_equiv
        (asIso (i.stalkMap q)).symm.commRingCatIsoToRingEquiv⟩
    · let U := (pointIdeal Y (j (closedPoint R))).support.compl
      have : IsIso (g ∣_ U) := Blowup.universal.2.1 _ _
      have hu : g x ∈ U := by
        change g x ∉ ((pointIdeal Y _).support : Set Y)
        rw [pointIdeal_support hc]
        exact hx
      have := isIso_stalkMap_of_restrict g U x hu
      have := (hn (g x)).2
      exact ⟨inferInstance,IsIntegrallyClosed.of_equiv (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv⟩
  · intro x hcx hx
    by_cases he : g x = j (closedPoint R)
    · obtain ⟨q,rfl,hq⟩ := Scheme.exists_preimage_of_isPullback hi x (closedPoint R) he
      have := isIso_stalkMap_of_flat_preimmersion i q
      have cl : IsClosed ({q} : Set (B R).left) := by
        have e : i ⁻¹' {i q} = {q} := Set.ext fun r => i.isEmbedding.injective.eq_iff
        rw [← e]
        exact hcx.preimage i.continuous
      obtain ⟨no,hh⟩ := succ q hq cl (fun r => hx (IsRegularLocalRing.of_ringEquiv
        (asIso (i.stalkMap q)).symm.commRingCatIsoToRingEquiv))
      have := fromSpecStalk_flat (B R).left q
      refine ⟨_,_,no,hh,(B R).left.fromSpecStalk q ≫ i,inferInstance,inferInstance,?_⟩
      change i ((B R).left.fromSpecStalk q (closedPoint _)) = i q
      rw [Scheme.fromSpecStalk_closedPoint]
    · obtain ⟨bad,_,lift⟩ := away _ hc x he
      obtain ⟨T,l,n,a,m⟩ := ch (g x) (by simpa using g.isClosedMap _ hcx) (bad hx)
      exact ⟨T,l,n,a,lift T m⟩

/-- Transport each normalized step back along the inverse of its normalization map. -/
lemma convertChain [IsIntegral X] [IsNoetherian X] (hn : X.IsNormal) (ch : Charts X)
    {z : X} {f : Y ⟶ X} {n} (c : SingularChain X z Y f n) :
    IsIntegral Y ∧ IsNoetherian Y ∧ Y.IsNormal ∧ Charts Y ∧ PointSequence X {z} true Y f n := by
  induction c with
  | nil => exact ⟨inferInstance,inferInstance,hn,ch,_,.nil _⟩
  | @step T b m prev p hc he hs ih =>
    obtain ⟨it,nt,ht,ct,C,d⟩ := ih
    obtain ⟨hm,charts⟩ := advanceCharts ht ct p hc hs
    have := hm.1.2.1
    have := hm.1.2.2.1
    have := isIso_fromNormalization_of_isNormal hm.2
    refine ⟨hm.1.2.1,noeth (pointBlowup T p).hom,hm.2,charts,insert (b p) C,?_⟩
    have a := (d.normalized p hc he).transport
      (asIso (fromNormalization (pointBlowup T p).left)).symm
    simpa only [Iso.symm_hom,asIso_inv,IsIso.inv_hom_id_assoc] using a

def ResolvedAt (f : Y ⟶ X) (x : X) : Prop :=
  ∀ y, f y = x → IsRegularLocalRing (Y.presheaf.stalk y)

/-- Regularity along a fibre can be checked after localization at the base point. -/
lemma pullRegular {x : X}
    {T : Scheme.{u}} {b : T ⟶ Spec (X.presheaf.stalk x)} {j : T ⟶ Y} {f : Y ⟶ X}
    (sq : IsPullback j b f (X.fromSpecStalk x)) :
    ResolvedAt f x ↔ ∀ t : T, b t = closedPoint _ → IsRegularLocalRing (T.presheaf.stalk t) := by
  have : Flat j := MorphismProperty.of_isPullback sq.flip (fromSpecStalk_flat X x)
  have : IsPreimmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  constructor
  · intro h t ht
    have := isIso_stalkMap_of_flat_preimmersion j t
    have := h (j t) (by rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,ht,
      Scheme.fromSpecStalk_closedPoint])
    exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap t)).commRingCatIsoToRingEquiv
  · intro h y hy
    obtain ⟨t,rfl,ht⟩ := Scheme.exists_preimage_of_isPullback sq y (closedPoint _)
      (hy.trans Scheme.fromSpecStalk_closedPoint.symm)
    have := isIso_stalkMap_of_flat_preimmersion j t
    have := h t ht
    exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap t)).symm.commRingCatIsoToRingEquiv

/-- Resolve the points in D, keeping all centers above D and preserving earlier resolved fibres. -/
lemma resolveFinite [IsIntegral X] (hn : X.IsNormal) (S : Set X)
    (hc : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hl : ∀ x ∈ S, ∃ _ : IsNoetherianRing (X.presheaf.stalk x),
      DoubleEquation.Hyp (X.presheaf.stalk x))
    {D : Set X} (hd : D.Finite) (sub : D ⊆ S) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (n : ℕ) (C : Set X),
      PointChain X S true Y f n C ∧ C ⊆ D ∧ IsClosed C ∧ ∀ x ∈ D, ResolvedAt f x := by
  induction D,hd using Set.Finite.induction_on with
  | empty => exact ⟨X,𝟙 _,0,∅,.nil _,Set.Subset.rfl,isClosed_empty,fun _ h => h.elim⟩
  | @insert z D hz hd ih =>
    obtain ⟨Y,f,m,C,c,hcD,hC,old⟩ := ih ((Set.subset_insert _ _).trans sub)
    have hzS := sub (Set.mem_insert z D)
    let A := X.presheaf.stalk z
    obtain ⟨no,h⟩ := hl z hzS
    have := h.1
    have := h.2.1
    have ch : Charts (Spec A) := by
      intro p hp _
      have e : p = closedPoint A := ((specializes_closedPoint p).mem_closed hp rfl).symm
      exact ⟨A,_,no,h,𝟙 _,inferInstance,inferInstance,e.symm⟩
    obtain ⟨T,b,n,chain,good⟩ := SURA12.result A h
    have seq := (convertChain (normalSpec A) ch chain).2.2.2.2
    obtain ⟨W,g,E,d,_,he,cl,⟨j,hj⟩,rest⟩ :=
      GlobalSteps.concatenate hn z (hc z hzS) hzS c hC (fun h => hz (hcD h)) seq
    refine ⟨W,g,m+n,E,d,he.trans (Set.insert_subset_insert hcD),cl,?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact (pullRegular hj).mpr fun t _ => good t
    have pb := IsPullback.of_hasPullback f (X.fromSpecStalk w)
    obtain ⟨k,hk⟩ := rest w (by rintro rfl; contradiction) _ _ pb
    exact (pullRegular hk).mpr ((pullRegular pb).mp (old w hw))

lemma closedImage {A : CommRingCat.{u}} [IsLocalRing A] (f : Y ⟶ Spec A) [IsProper f]
    {x : Y} (h : IsClosed ({x} : Set Y)) : f x = closedPoint A := by
  have hc : IsClosed ({f x} : Set (Spec A)) := by simpa using f.isClosedMap _ h
  exact ((specializes_closedPoint (f x)).mem_closed hc rfl).symm

theorem existence : Specs.GeoVolumeTwo.CompletedResolution.existence.{u} := by
  intro k _ _ R A _ _ _ _ _ _ _ _ hinj hd K L _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨_,_,_,_,Z,p,n,seq,_,hp,_,_,_,persist⟩ := MaximalModel.existence k A hinj hd K L
  have d : schemeDimension (Spec A) = 2 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans hd
  have pres := (SurfaceModels.affine (surfaceSeriesBase k) (.series k) A hd.le).1
  have := hp.1.2.1
  have := hp.1.2.2.1
  have := noeth p
  have ps := (SurfaceModels.modification p hp.1 pres).1
  have dz := MaximalModel.dimModel p hp.1 d ps.1
  obtain ⟨_,_,hc,W,g,m,sg,hg,_,rat,gor⟩ :=
    CanonicalImprovement.improvement Z hp.2 dz ps (closedField p) persist
  have := hg.1.2.1
  have := hg.1.2.2.1
  have := noeth g
  have pw := (SurfaceModels.modification g hg.1 ps).1
  have dw := MaximalModel.dimModel g hg.1 dz pw.1
  have sw := SURA10.extendSequence seq (fun z hz => closedImage p (hc z hz)) sg
  obtain ⟨fin,cl,cw⟩ := singularFinite hg.2 dw pw
  have loc (w : W) (hw : w ∈ singular W) :
      ∃ _ : IsNoetherianRing (W.presheaf.stalk w), DoubleEquation.Hyp (W.presheaf.stalk w) := by
    have dim : ringDimension (W.presheaf.stalk w) = 2 := by
      rw [ringDimension,ringKrullDim_stalk_eq_coheight,singularDim hg.2 dw w hw]
      rfl
    obtain ⟨no,hG⟩ := gor w
    obtain ⟨dom,ic⟩ := hg.2 w
    refine ⟨no,dom,ic,closedField (g ≫ p) w (cw w hw),dim,hw,
      (SurfaceModels.localRing W pw w).1,(rat.2 w (cw w hw) dim).2.2.2.2,hG,?_⟩
    exact Regrings.normalCompletion _
      (Regrings.excellentConsequences _ (DoubleEquation.excellent_stalk pw w)).2.2
      ((RegDepth.normal_iff_integrallyClosed _).mpr ic)
  obtain ⟨Y,f,r,C,c,sub,_,resolved⟩ := resolveFinite hg.2 _ cw loc fin Set.Subset.rfl
  refine ⟨Y,f ≫ g ≫ p,n+m+r,SURA10.extendSequence sw
    (D := singular W) (fun w hw => closedImage (g ≫ p) (cw w hw)) ⟨C,c⟩,?_⟩
  intro y
  by_cases h : f y ∈ singular W
  · exact resolved _ h y rfl
  let U : W.Opens := ⟨_,cl.isOpen_compl⟩
  have := off hg.2 c U (disjoint_compl_left.mono_right sub)
  have := isIso_stalkMap_of_restrict f U y h
  have : IsRegularLocalRing (W.presheaf.stalk (f y)) := not_not.mp h
  exact IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv

end GeoVolumeTwo.CompletedResolution
