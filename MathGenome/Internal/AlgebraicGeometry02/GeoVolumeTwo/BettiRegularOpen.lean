import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiSupports
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiRegularOpen
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GeometricIntegrality
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.SmoothDimensionStrata
open private dimensionAtIntegral smoothOfConstantRank from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata
open private integral_baseChange_over_algClosed from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GeometricIntegrality
open private affineProduct from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.AffineJointProduct
noncomputable section
namespace GeoVolumeTwo.Betti.RegularOpen
open Analytification

private lemma dim_rank {X : Variety} (h : good X) [IsIntegral X.left] [Smooth X.hom]
    (x : X.left) : topologicalKrullDim X.left = (dimensionRank X.hom x : WithBot ℕ∞) := by
  obtain ⟨_,_,_⟩ := h
  exact (dimensionAtIntegral X.hom x).symm.trans (neighbourhoodDimension X.hom x)

theorem smoothOpen : Specs.GeoVolumeTwo.Betti.RegularOpen.smoothOpen := by
  intro X d hx hint hd
  obtain ⟨ht,hq,hsep⟩ := hx
  have : LocallyOfFinitePresentation X.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ht
  let O := X.hom.smoothLocus
  let U : Variety := Over.mk (O.ι ≫ X.hom)
  let j : U ⟶ X := Over.homMk O.ι rfl
  have hne : Nonempty O := ⟨⟨genericPoint X.left,
    X.hom.genericPoint_mem_smoothLocus_of_perfectField⟩⟩
  have hsm : Smooth (O.ι ≫ X.hom) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_le_iff.mp fun x _ => x.property
  have hn : IsNoetherian X.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian X.hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace X.hom }
  have hu : good U := by
    change LocallyOfFiniteType (O.ι ≫ X.hom) ∧ QuasiCompact (O.ι ≫ X.hom) ∧
      IsSeparated (O.ι ≫ X.hom)
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have : Smooth U.hom := hsm
  have : Nonempty U.left := hne
  have : IsIntegral U.left := isIntegral_of_isOpenImmersion O.ι
  refine ⟨U,j,hu,show IsOpenImmersion O.ι by infer_instance,hne,?_,?_⟩
  · apply smoothOfConstantRank
    intro x
    have he := (dim_rank hu x).symm.trans
      ((SchemeFoundations.IntegralSchemeDimension.open_dimension ℂ X.left X.hom O).trans hd)
    exact_mod_cast he
  · intro V i f hi hf
    have hA : Smooth (A d).hom := inferInstanceAs (Smooth (AffineSpace (Fin d) base ↘ base))
    have hv : Smooth (i.left ≫ X.hom) := by
      rw [Over.w i, ← Over.w f]
      infer_instance
    have hr : Set.range i.left.base ⊆ Set.range O.ι.base := by
      rw [O.range_ι]
      rintro _ ⟨x,rfl⟩
      change x ∈ i.left ⁻¹ᵁ X.hom.smoothLocus
      rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
      trivial
    let l := IsOpenImmersion.lift O.ι i.left hr
    have hl : l ≫ O.ι = i.left := IsOpenImmersion.lift_fac _ _ _
    have hw : l ≫ O.ι ≫ X.hom = V.hom := by rw [← Category.assoc, hl, Over.w]
    exact ⟨Over.homMk l hw,
      show IsOpenImmersion l by unfold l; infer_instance, Over.OverMorphism.ext hl⟩

private lemma makeProduct (X Y : Variety) :
    ∃ (W : Variety) (p : W ⟶ X) (q : W ⟶ Y), IsPullback p.left q.left X.hom Y.hom := by
  exact ⟨Over.mk (pullback.fst X.hom Y.hom ≫ X.hom),
    Over.homMk (pullback.fst _ _) rfl, Over.homMk (pullback.snd _ _) pullback.condition.symm,
    IsPullback.of_hasPullback _ _⟩

private lemma mapOne (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    {B X Y W Z : Variety} (p : W ⟶ B) (q : W ⟶ X) (r : Z ⟶ B) (s : Z ⟶ Y)
    (hp : IsPullback p.left q.left B.hom X.hom)
    (hr : IsPullback r.left s.left B.hom Y.hom)
    (j : X ⟶ Y) (hj : P j.left) :
    ∃ v : W ⟶ Z, P v.left ∧ v ≫ r = p ∧ v ≫ s = q ≫ j := by
  let l := hr.lift p.left (q.left ≫ j.left) (by rw [Category.assoc, Over.w j, hp.w])
  have hl : l ≫ r.left = p.left := hr.lift_fst _ _ _
  have hs : l ≫ s.left = q.left ≫ j.left := hr.lift_snd _ _ _
  have hv : IsPullback l q.left s.left j.left := by
    apply IsPullback.of_right _ hs hr
    rw [hl, Over.w]
    exact hp
  exact ⟨Over.homMk l (by rw [← Over.w r, ← Category.assoc, hl, Over.w]),
    P.of_isPullback hv.flip hj, Over.OverMorphism.ext hl, Over.OverMorphism.ext hs⟩

private lemma mapBoth (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    [P.IsMultiplicative] {U V W X Y Z : Variety}
    (r : W ⟶ U) (s : W ⟶ V) (p : Z ⟶ X) (q : Z ⟶ Y)
    (hr : IsPullback r.left s.left U.hom V.hom)
    (hp : IsPullback p.left q.left X.hom Y.hom)
    (i : U ⟶ X) (j : V ⟶ Y) (hi : P i.left) (hj : P j.left) :
    ∃ k : W ⟶ Z, P k.left ∧ k ≫ p = r ≫ i ∧ k ≫ q = s ≫ j := by
  obtain ⟨M,a,b,hab⟩ := makeProduct U Y
  obtain ⟨l,hl,la,lb⟩ := mapOne P r s a b hr hab j hj
  obtain ⟨m,hm,mq,mp⟩ := mapOne P b a q p hab.flip hp.flip i hi
  refine ⟨l ≫ m,P.comp_mem _ _ hl hm,?_,?_⟩
  · rw [Category.assoc, mp, ← Category.assoc, la]
  · rw [Category.assoc, mq, lb]

private lemma integralProd {X Y Z : Variety} (p : Z ⟶ X) (q : Z ⟶ Y)
    (hx : good X) (hy : good Y) [IsIntegral X.left] [IsIntegral Y.left]
    (hp : IsPullback p.left q.left X.hom Y.hom) : IsIntegral Z.left := by
  obtain ⟨ht,hq,_⟩ := hx
  obtain ⟨ht',_,_⟩ := hy
  have : GeometricallyIntegral X.hom :=
    (SchemeFoundations.GeometricIntegrality.geometricallyIntegral_iff_isIntegral_algebraicClosure
      ℂ X.left X.hom).mpr (integral_baseChange_over_algClosed X.hom)
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  exact IsIntegral.of_isIso hp.isoPullback.inv

private lemma smoothProd {U V W : Variety} (r : W ⟶ U) (s : W ⟶ V) (d e : ℕ)
    (hr : IsPullback r.left s.left U.hom V.hom)
    (hu : SmoothOfRelativeDimension d U.hom) (hv : SmoothOfRelativeDimension e V.hom)
    [Nonempty U.left] [Nonempty V.left] :
    Nonempty W.left ∧ SmoothOfRelativeDimension (d+e) W.hom := by
  have : SmoothOfRelativeDimension d s.left := MorphismProperty.of_isPullback hr hu
  refine ⟨Nonempty.map hr.isoPullback.inv inferInstance, ?_⟩
  rw [← Over.w s]
  infer_instance

private lemma dimOpen {Z W : Variety} (k : W ⟶ Z) (hz : good Z) [IsIntegral Z.left]
    [IsOpenImmersion k.left] [Nonempty W.left] :
    topologicalKrullDim W.left = topologicalKrullDim Z.left := by
  obtain ⟨_,_,_⟩ := hz
  let E := k.left.isOpenEmbedding.isEmbedding.toHomeomorph
  have : Nonempty k.left.opensRange := Nonempty.map E inferInstance
  exact (IsHomeomorph.topologicalKrullDim_eq _ E.isHomeomorph).trans
    (SchemeFoundations.IntegralSchemeDimension.open_dimension ℂ Z.left Z.hom k.left.opensRange)

open ComplexPoints

private lemma productCoordinates {L R T : Variety} (u : T ⟶ L) (v : T ⟶ R)
    (ht : IsPullback u.left v.left L.hom R.hom) {d e : ℕ}
    (f : L ⟶ A d) (g : R ⟶ A e) (hf : Etale f.left) (hg : Etale g.left) :
    ∃ h : T ⟶ A (d+e), Etale h.left ∧ ∀ t : Points T,
      coords (d+e) (Analytification.push h t) =
        Fin.append (coords d (Analytification.push f (Analytification.push u t))) (coords e (Analytification.push g (Analytification.push v t))) := by
  let a : A (d+e) ⟶ A d := Over.homMk (AffineSpace.reindex (Fin.castAdd e) base)
    (AffineSpace.reindex_over _ _)
  let b : A (d+e) ⟶ A e := Over.homMk (AffineSpace.reindex (Fin.natAdd d) base)
    (AffineSpace.reindex_over _ _)
  obtain ⟨h,hh,ha,hb⟩ := mapBoth @Etale u v a b ht (affineProduct d e) f g hf hg
  refine ⟨h,hh,fun t => ?_⟩
  rw [← push_comp u f, ← push_comp v g, ← ha, ← hb, push_comp h a, push_comp h b]
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left, coords, coords]
    exact congrArg (fun z => value (X := A (d+e)) z (Analytification.push h t))
      (AffineSpace.reindex_appTop_coord (Fin.castAdd e : Fin d → Fin (d+e)) base j).symm
  · intro j
    rw [Fin.append_right, coords, coords]
    exact congrArg (fun z => value (X := A (d+e)) z (Analytification.push h t))
      (AffineSpace.reindex_appTop_coord (Fin.natAdd d : Fin e → Fin (d+e)) base j).symm

theorem productOpen : Specs.GeoVolumeTwo.Betti.RegularOpen.productOpen := by
  intro X Y Z U V p q i j d e hp hu hi nu su hv hj nv sv
  obtain ⟨W,r,s,hr⟩ := makeProduct U V
  obtain ⟨k,hk,kp,kq⟩ := mapBoth @IsOpenImmersion r s p q hr hp i j hi hj
  obtain ⟨nw,sw⟩ := smoothProd r s d e hr su sv
  refine ⟨W,k,r,s,hr,kp,kq,AffineJointProduct.productGood r s hu hv hr,hk,nw,sw,?_⟩
  intro w
  obtain ⟨L,a,f,hl,ha,⟨x,hx⟩,hf⟩ := (smoothCharts U d hu su).2.2 (Analytification.push r w)
  obtain ⟨R,b,g,ho,hb,⟨y,hy⟩,hg⟩ := (smoothCharts V e hv sv).2.2 (Analytification.push s w)
  obtain ⟨T,u,v,ht⟩ := makeProduct L R
  obtain ⟨c,hc,cr,cs⟩ := mapBoth @IsOpenImmersion u v r s ht hr a b ha hb
  obtain ⟨h,hh,hcoords⟩ := productCoordinates u v ht f g hf hg
  refine ⟨L,R,T,a,b,c,u,v,f,g,h,hl,ho,AffineJointProduct.productGood u v hl ho ht,
    ha,hb,hc,ht,cr,cs,?_,hf,hg,hh,hcoords⟩
  obtain ⟨t,he⟩ := (product_bijective u v ht).surjective (x,y)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  refine ⟨t,(product_bijective r s hr).injective ?_⟩
  apply Prod.ext
  · change Analytification.push r (Analytification.push c t) = Analytification.push r w
    rw [← push_comp, cr, push_comp, hx]
  · change Analytification.push s (Analytification.push c t) = Analytification.push s w
    rw [← push_comp, cs, push_comp, hy]

theorem productIntegral : Specs.GeoVolumeTwo.Betti.RegularOpen.productIntegral := by
  intro X Y Z p q d e hx ix dx hy iy dy hp
  have hz : good Z := AffineJointProduct.productGood p q hx hy hp
  have iz := integralProd p q hx hy hp
  obtain ⟨U,i,hu,hi,nu,su,_⟩ := smoothOpen X d hx ix dx
  obtain ⟨V,j,hv,hj,nv,sv,_⟩ := smoothOpen Y e hy iy dy
  obtain ⟨W,k,r,s,_,_,_,hw,hk,nw,sw,_⟩ := productOpen p q i j d e hp hu hi nu su hv hj nv sv
  have : IsIntegral W.left := isIntegral_of_isOpenImmersion k.left
  have : Smooth W.hom := sw.smooth
  let x := Classical.choice nw
  refine ⟨hz,iz,(dimOpen k hz).symm.trans ((dim_rank hw x).trans ?_)⟩
  exact congrArg (fun n : ℕ => (n : WithBot ℕ∞)) (rankOfRelativeDimension W.hom (d+e) x)

end GeoVolumeTwo.Betti.RegularOpen
