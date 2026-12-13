import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ValuationDrop
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ContractedInjection
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (isomorphismLocusValue)
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)
open Specs.SchemeFoundations.ClosedSubschemes (idealStalk)
open Specs.SchemeFoundations.BlowupOfIdeal
open SchemeFoundations.PrincipalizingRegularSurfaceIdeals
open private genericIso orderDim from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private map_genericPoint functionFieldIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open private residueFieldMap_finite_of_closedPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
open private pointIdeal_affine_prime isIso_stalkMap_of_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private closed_of_closed_image_of_mem_isomorphismLocus from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps
universe u
noncomputable section
namespace GeoVolumeTwo.ValuationDrop
open ContractedInjection
set_option backward.isDefEq.respectTransparency false
variable {X Y Z T : Scheme.{u}}

lemma pointStalk (x : X) (hc : IsClosed ({x} : Set X)) :
    idealStalk (pointIdeal X x) x = maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hp, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  let A : X.affineOpens := ⟨U,hU⟩
  let P := (hU.primeIdealOf ⟨x,hp⟩).asIdeal
  let R := X.presheaf.stalk x
  let : Algebra Γ(X,U) R := (X.presheaf.germ U x hp).hom.toAlgebra
  have : P.IsPrime := (hU.primeIdealOf ⟨x,hp⟩).isPrime
  have : IsLocalization.AtPrime R P := hU.isLocalization_stalk ⟨x,hp⟩
  rw [idealStalk_eq_map _ A hp, pointIdeal_affine_prime hc A hp]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal P R

lemma exceptionalGen (x : X) [IsIntegral (pointBlowup X x).left]
    (z : normalization (pointBlowup X x).left) :
    let B := pointBlowup X x
    let b := fromNormalization B.left ≫ B.hom
    ((idealStalk (pointIdeal X x) (b z)).map (b.stalkMap z).hom).IsPrincipal := by
  intro B b
  let w := fromNormalization B.left z
  obtain ⟨U, hw, a, _, ha⟩ := SchemeFoundations.BlowupUniversalProperty.exceptionalCartier X
    (pointIdeal X x) w
  have he := idealStalk_image (pointIdeal X x) B.hom w
  rw [idealStalk_eq_map _ U hw, ha, Ideal.map_span, Set.image_singleton] at he
  unfold b
  rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp, ← Ideal.map_map]
  change (((idealStalk (pointIdeal X x) (B.hom w)).map (B.hom.stalkMap w).hom).map (fromNormalization B.left |>.stalkMap z).hom).IsPrincipal
  rw [← he, Ideal.map_span, Set.image_singleton]
  infer_instance

lemma transcend (f : Y ⟶ X) [IsProper f] (y : Y) (hy : y ∈ contractedCurves f) :
    ∃ t : Y.residueField y, ¬ (f.residueFieldMap y).hom.IsIntegralElem t := by
  by_contra! h
  have : IsIntegralHom (Spec.map (f.residueFieldMap y)) := IsIntegralHom.SpecMap_iff.mpr h
  have : IsClosedImmersion (X.fromSpecResidueField (f y)) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy.2
  have : UniversallyClosed (Y.fromSpecResidueField y ≫ f) := by
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    infer_instance
  have := UniversallyClosed.of_comp_of_isSeparated (Y.fromSpecResidueField y) f
  have hc := (Y.fromSpecResidueField y).isClosedMap.isClosed_range
  rw [Scheme.range_fromSpecResidueField] at hc
  exact one_ne_zero (hy.1.symm.trans (Scheme.height_of_isClosed hc))


section
variable {R S V : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [CommRing V] [IsLocalRing V] [IsDomain V]

def Ratio (φ : R →+* V) [IsLocalHom φ] (w : V) (I : Ideal V) : Prop :=
  ¬ (ResidueField.map φ).IsIntegralElem (residue V w) ∧
  ∃ a b : R, φ b ≠ 0 ∧ φ a = w * φ b ∧ I = Ideal.span {φ b}

omit [IsDomain V] in
lemma ratioCongr {i j : R →+* V} [IsLocalHom i] [IsLocalHom j] {w : V} {I : Ideal V}
    (e : i = j) (h : Ratio i w I) : Ratio j w I := by subst j; exact h

/-- In a DVR the common nonzero proper principal ideal records the
equal positive orders of the two elements. -/
lemma Ratio.commonIdeal {φ : R →+* V} [IsLocalHom φ] {w : V} {I : Ideal V}
    (h : Ratio φ w I) :
    ∃ a b : R, a ∈ maximalIdeal R ∧ b ∈ maximalIdeal R ∧
      φ b ≠ 0 ∧ φ a = w * φ b ∧ I = Ideal.span {φ b} ∧ I = Ideal.span {φ a} := by
  obtain ⟨ht,a,b,hb,e,rfl⟩ := h
  have hu : IsUnit w := (residue_ne_zero_iff_isUnit _).mp fun hz =>
    ht (hz.symm ▸ (ResidueField.map φ).isIntegralElem_zero)
  have mb : b ∈ maximalIdeal R := by
    intro ub
    obtain ⟨c,hc⟩ := (ub.dvd : b ∣ a)
    rw [hc, map_mul, mul_comm] at e
    have eq := mul_right_cancel₀ hb e
    apply ht
    rw [← eq, ← ResidueField.map_residue]
    exact RingHom.isIntegralElem_map _
  have ma : a ∈ maximalIdeal R := by
    intro ua
    exact map_nonunit φ b mb (isUnit_of_mul_isUnit_right
      (e ▸ ua.map φ : IsUnit (w * φ b)))
  exact ⟨a,b,ma,mb,hb,e,rfl,Ideal.span_singleton_eq_span_singleton.mpr
    (by rw [e]; exact associated_unit_mul_right _ _ hu)⟩

lemma ratioDrop (i : R →+* S) (j : S →+* V) [IsLocalHom i] [IsLocalHom j]
    (hf : (ResidueField.map i).Finite) (hp : ((maximalIdeal R).map i).IsPrincipal)
    {w : V} {I : Ideal V} (h : Ratio (j.comp i) w I) :
    ∃ J > I, Ratio j w J := by
  obtain ⟨a,b,ma,mb,hb,e,rfl,_⟩ := h.commonIdeal
  have ht := h.1
  rw [ResidueField.map_comp] at ht
  have ht' : ¬ (ResidueField.map j).IsIntegralElem (residue V w) := by
    intro hw
    apply ht
    let := (ResidueField.map i).toAlgebra
    let := (ResidueField.map j).toAlgebra
    let := ((ResidueField.map j).comp (ResidueField.map i)).toAlgebra
    have : IsScalarTower (ResidueField R) (ResidueField S) (ResidueField V) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : Module.Finite (ResidueField R) (ResidueField S) := hf
    exact isIntegral_trans (A := ResidueField S) (residue V w) hw
  obtain ⟨d,hd⟩ := hp.principal
  change (maximalIdeal R).map i = Ideal.span {d} at hd
  have hd' : d ∈ maximalIdeal S := map_maximalIdeal_le i (by
    rw [hd]; exact Ideal.subset_span (Set.mem_singleton d))
  have dv (r : R) (hr : r ∈ maximalIdeal R) : d ∣ i r := by
    apply Ideal.mem_span_singleton.mp
    rw [← hd]
    exact Ideal.mem_map_of_mem i hr
  obtain ⟨a',ha'⟩ := dv a ma
  obtain ⟨b',hb'⟩ := dv b mb
  simp only [RingHom.comp_apply, ha', hb', map_mul] at hb e ⊢
  have ⟨nd,nb⟩ := mul_ne_zero_iff.mp hb
  refine ⟨Ideal.span {j b'}, Ideal.span_singleton_lt_span_singleton.mpr
    ⟨nb,j d,map_nonunit j d hd',mul_comm _ _⟩,ht',a',b',nb,?_,rfl⟩
  apply mul_left_cancel₀ nd
  rw [e, mul_left_comm]
end

lemma initial [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsProper f]
    [IsDominant f] [IsIso (f.stalkMap (genericPoint Y))]
    (y : Y) (hy : y ∈ contractedCurves f) :
    ∃ w I, Ratio (f.stalkMap y).hom w I := by
  obtain ⟨t,ht⟩ := transcend f y hy
  obtain ⟨w,rfl⟩ := Y.residue_surjective y t
  let e := functionFieldIso f
  let R := X.presheaf.stalk (f y)
  let V := Y.presheaf.stalk y
  let g := algebraMap V Y.functionField
  have comm (r : R) : e.hom (algebraMap R X.functionField r) = g (f.stalkMap y r) := by
    have he : X.presheaf.stalkSpecializes (genericPoint_specializes (f y)) ≫ e.hom =
        f.stalkMap y ≫ Y.presheaf.stalkSpecializes (genericPoint_specializes y) := by
      simp only [e, functionFieldIso, Iso.trans_hom, TopCat.Presheaf.stalkCongr_hom, asIso_hom]
      rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp,
        Scheme.Hom.stalkSpecializes_stalkMap]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) r
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective R (e.inv (g w))
  have nb := (map_ne_zero_iff _ (IsFractionRing.injective R X.functionField)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have eq := congrArg e.hom ((div_eq_iff nb).mp h)
  rw [map_mul, comm, comm, ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply] at eq
  refine ⟨w, _, ht, a, b, ?_, ?_, rfl⟩
  · intro h0
    apply nb
    apply e.commRingCatIsoToRingEquiv.injective
    change e.hom _ = e.hom _
    rw [comm, map_zero, show f.stalkMap y b = 0 from h0, map_zero]
  · apply IsFractionRing.injective V Y.functionField
    rw [map_mul]
    exact eq


lemma dimModel [IsIntegral Z] (b : Z ⟶ X) (hb : IsModification b)
    (models : HasFiniteSurfaceModels X) (x : X) (hx : Order.coheight x = 2) :
    schemeDimension Z = 2 := by
  have : IsIntegral X := hb.1
  have : IsProper b := hb.2.2.1
  have := (genericIso b hb.2.2.2).1
  obtain ⟨t,lt,ht⟩ := ((Order.coheight_eq_coe_add_one_iff (n := 1)).mp
    (by simpa [one_add_one_eq_two] using hx : Order.coheight x = (1 : ℕ) + (1 : ℕ∞))).2.1
  obtain ⟨z,rfl⟩ := b.surjective t
  apply dimension (models _ b hb).1 z
  · intro e
    rw [e, map_genericPoint b] at ht
    have hz : Order.coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.mpr (fun a _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes a))
    simp [hz] at ht
  · intro hc
    have hc' : IsClosed ({b z} : Set X) := by
      simpa only [Set.image_singleton] using b.isClosedMap _ hc
    exact lt.ne ((Scheme.le_iff_specializes.mp lt.le).mem_closed hc' (Set.mem_singleton _))

lemma stepMap (x : X) (hc : IsClosed ({x} : Set X)) (b : Z ⟶ X) [IsProper b]
    (z : Z) (hz : IsClosed ({z} : Set Z)) (e : x = b z)
    (hp : ((idealStalk (pointIdeal X x) (b z)).map (b.stalkMap z).hom).IsPrincipal) :
    let i := ((X.presheaf.stalkCongr (.of_eq e)).hom ≫ b.stalkMap z).hom
    ∃ _ : IsLocalHom i, (ResidueField.map i).Finite ∧ ((maximalIdeal _).map i).IsPrincipal := by
  subst x
  rw [pointStalk _ hc] at hp
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  exact ⟨inferInstance, residueFieldMap_finite_of_closedPoint b z hz, hp⟩

variable {V : Type u} [CommRing V] [IsLocalRing V] [IsDomain V]

lemma advance (f : Y ⟶ X) (p : T ⟶ Y) (q : T ⟶ Z) (b : Z ⟶ X) [IsProper b]
    (sq : p ≫ f = q ≫ b) (t : T) [IsIso (p.stalkMap t)]
    (hc : IsClosed ({f (p t)} : Set X)) (hz : IsClosed ({q t} : Set Z))
    (hp : ((idealStalk (pointIdeal X (f (p t))) (b (q t))).map (b.stalkMap (q t)).hom).IsPrincipal)
    (j : Y.presheaf.stalk (p t) →+* V) [IsLocalHom j] {w : V} {I : Ideal V}
    (h : Ratio (j.comp (f.stalkMap (p t)).hom) w I) :
    ∃ J > I, ∃ (k : T.presheaf.stalk t →+* V) (_ : IsLocalHom k),
      Ratio (k.comp (q.stalkMap t).hom) w J := by
  have e : f (p t) = b (q t) := congrArg (fun g : T ⟶ X => g t) sq
  let i := ((X.presheaf.stalkCongr (.of_eq e)).hom ≫ b.stalkMap (q t)).hom
  obtain ⟨hi,hf,hp'⟩ := stepMap _ hc b _ hz e hp
  let k := j.comp (inv (p.stalkMap t)).hom
  have : IsLocalHom (inv (p.stalkMap t)).hom :=
    IsLocalHom.of_surjective _ (asIso (p.stalkMap t)).commRingCatIsoToRingEquiv.symm.surjective
  have : IsLocalHom k := by unfold k; infer_instance
  have he : j.comp (f.stalkMap (p t)).hom = (k.comp (q.stalkMap t).hom).comp i := by
    have eq := Scheme.Hom.stalkMap_congr_hom _ _ sq t
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at eq
    have eq' := congrArg (fun m => m ≫ inv (p.stalkMap t)) eq
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at eq'
    exact congrArg (fun m => j.comp (CommRingCat.Hom.hom m)) eq'
  obtain ⟨J,hJ,h'⟩ := ratioDrop i (k.comp (q.stalkMap t).hom) hf hp' (w := w) (I := I)
    (ratioCongr he h)
  exact ⟨J,hJ,k,inferInstance,h'⟩


lemma append [IsIntegral X] [IsIntegral Z] {x : X} {z : Z} {b : Z ⟶ X} {n : ℕ}
    (hb : PointSequence X {x} true Z b n) (he : b z = x)
    {r : T ⟶ Z} {m : ℕ} (hr : PointSequence Z {z} true T r m) :
    ∃ l, PointSequence X {x} true T (r ≫ b) l := by
  obtain ⟨C,h⟩ := hr
  generalize ht : true = flag at h
  induction h with
  | nil =>
    rw [Category.id_comp]
    rw [← ht]; exact ⟨n,hb⟩
  | ordinary => contradiction
  | normalized prev p hc ha ih =>
    obtain ⟨l,D,hD⟩ := ih rfl
    have hpx : _ := congrArg b (Set.mem_singleton_iff.mp ha)
    exact ⟨l+1,_, by
      simp only [Category.assoc]
      exact PointChain.normalized hD p hc (hpx.trans he)⟩
  | transport prev e ih =>
    obtain ⟨l,D,hD⟩ := ih ht
    rw [Category.assoc]
    exact ⟨l,D,hD.transport e⟩

structure Move [IsIntegral X] (f : Y ⟶ X) (y : Y) (b : Z ⟶ X) (p : T ⟶ Y)
    (q : T ⟶ Z) : Prop where
  seq : ∃ n, PointSequence X {f y} true Z b n
  base : IsNormalModification b
  left : IsNormalModification p
  right : IsNormalModification q
  square : p ≫ f = q ≫ b
  maps : Set.MapsTo p (contractedCurves q) (contractedCurves f)
  inj : Set.InjOn p (contractedCurves q)

lemma Move.join [IsIntegral X] [IsIntegral Z] {f : Y ⟶ X} {y : Y} {b : Z ⟶ X}
    {p : T ⟶ Y} {q : T ⟶ Z} (h : Move f y b p q) {t : T} (he : p t = y)
    {Z' T' : Scheme.{u}} {r : Z' ⟶ Z} {s : T' ⟶ T} {g : T' ⟶ Z'}
    (h' : Move q t r s g) : Move f y (r ≫ b) (s ≫ p) g := by
  have eq : b (q t) = f y := by
    rw [← Scheme.Hom.comp_apply, ← h.square, Scheme.Hom.comp_apply, he]
  exact ⟨append h.seq.choose_spec eq h'.seq.choose_spec,
    ⟨comp h'.base.1 h.base.1,h'.base.2⟩,⟨comp h'.left.1 h.left.1,h'.left.2⟩,
    h'.right,by rw [Category.assoc,h.square,← Category.assoc,h'.square,Category.assoc],
    h.maps.comp h'.maps,h.inj.comp h'.inj h'.maps⟩

lemma moveOnce [IsIntegral X] [IsNoetherian X] (f : Y ⟶ X) (hf : IsNormalModification f)
    (hn : isNormal X) (hd : schemeDimension X = 2) (models : HasFiniteSurfaceModels X)
    (y : Y) (hy : y ∈ contractedCurves f) :
    ∃ (Z T : Scheme.{u}) (b : Z ⟶ X) (p : T ⟶ Y) (q : T ⟶ Z),
      Move f y b p q ∧ (∀ z : Z,
        ((idealStalk (pointIdeal X (f y)) (b z)).map (b.stalkMap z).hom).IsPrincipal) := by
  have hx : f y ∉ isomorphismLocusValue f := fun h =>
    one_ne_zero (hy.1.symm.trans (Scheme.height_of_isClosed
      (closed_of_closed_image_of_mem_isomorphismLocus f hy.2 h)))
  obtain ⟨hI, -, hb, G, hG, i, -, -, -, -, -, hp, hq, hm, hi⟩ :=
    ContractedInjection.step f hf hn hd models (f y) hx
  let B := pointBlowup X (f y)
  let b := fromNormalization B.left ≫ B.hom
  have hs : PointSequence X {f y} true _ b 1 := by
    have h := PointChain.normalized (PointChain.nil (X := X) (S := {f y}) true)
      (f y) hy.2 (by simp)
    rw [Category.comp_id] at h
    exact ⟨_,h⟩
  exact ⟨_,_,b,_,_,⟨⟨1,hs⟩,hb,hp,hq,by simp only [b,B,Category.assoc,pullback.condition],hm,hi⟩,
    exceptionalGen (f y)⟩


lemma centerHeight [IsNoetherian X] (f : Y ⟶ X) (hf : IsNormalModification f)
    (hn : isNormal X) (hd : schemeDimension X = 2)
    (y : Y) (hy : y ∈ contractedCurves f) : Order.coheight (f y) = 2 := by
  have hx : f y ∉ isomorphismLocusValue f := fun h =>
    one_ne_zero (hy.1.symm.trans (Scheme.height_of_isClosed
      (closed_of_closed_image_of_mem_isomorphismLocus f hy.2 h)))
  exact ((ExceptionalSet.exceptional f hf.1 hn hd).2.1 _ hx).2

lemma curveIso [IsNoetherian Y] (p : T ⟶ Y) (hp : IsModification p) (hn : isNormal Y)
    (hd : schemeDimension Y = 2) (t : T) (ht : Order.height (p t) = 1) :
    IsIso (p.stalkMap t) := by
  have hu : p t ∈ isomorphismLocusValue p := by
    by_contra h
    have hc := ((ExceptionalSet.exceptional p hp hn hd).2.1 _ h).1
    exact one_ne_zero (ht.symm.trans (Scheme.height_of_isClosed hc))
  obtain ⟨U,hu,_⟩ := hu
  exact isIso_stalkMap_of_restrict p U t hu

set_option maxHeartbeats 800000 in
lemma eliminate [IsNoetherianRing V] (w : V) (I : Ideal V) :
    ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] (f : Y ⟶ X),
      IsNormalModification f → isNormal X → schemeDimension X = 2 →
      HasFiniteSurfaceModels X → ∀ y ∈ contractedCurves f,
      ∀ (j : Y.presheaf.stalk y →+* V) [IsLocalHom j],
      Ratio (j.comp (f.stalkMap y).hom) w I →
      ∃ (Z T : Scheme.{u}) (b : Z ⟶ X) (p : T ⟶ Y) (q : T ⟶ Z),
        Move f y b p q ∧ y ∉ p '' contractedCurves q := by
  have wf : WellFoundedGT (Ideal V) := IsNoetherian.wf inferInstance
  induction I using wf.induction with
  | ind I ih =>
    intro X Y _ _ f hf hn hd models y hy j hj h
    obtain ⟨Z,T,b,p,q,m,hp⟩ := moveOnce f hf hn hd models y hy
    by_cases hs : y ∈ p '' contractedCurves q
    · obtain ⟨t,ht,rfl⟩ := hs
      have : IsIntegral Y := hf.1.2.1
      have : IsProper f := hf.1.2.2.1
      have : IsIntegral Z := m.base.1.2.1
      have : IsProper b := m.base.1.2.2.1
      have := noeth f
      have := noeth b
      have ch := centerHeight f hf hn hd _ hy
      have dy := dimModel f hf.1 models _ ch
      have dz := dimModel b m.base.1 models _ ch
      have := curveIso p m.left.1 hf.2 dy t hy.1
      obtain ⟨J,hJ,k,hk,h'⟩ := advance f p q b m.square t hy.2 ht.2 (hp _) j h
      have models' : HasFiniteSurfaceModels Z := fun W _ g hg =>
        models W _ (comp hg m.base.1)
      obtain ⟨Z',T',r,s,g,m',hn'⟩ := ih J hJ q m.right m.base.2 dz models' t ht k h'
      refine ⟨Z',T',r ≫ b,s ≫ p,g,m.join rfl m',?_⟩
      rintro ⟨t',ht',eq⟩
      exact hn' ⟨t',ht',m.inj (m'.maps ht') ht eq⟩
    · exact ⟨Z,T,b,p,q,m,hs⟩

theorem reduction : Specs.GeoVolumeTwo.ValuationDrop.reduction.{u} := by
  intro X Y _ _ f hf hn hd models y hy
  have : IsIntegral Y := hf.1.2.1
  have : IsProper f := hf.1.2.2.1
  have := noeth f
  obtain ⟨_,_⟩ := genericIso f hf.1.2.2.2
  have dy := dimModel f hf.1 models _ (centerHeight f hf hn hd y hy)
  have fin : (contractedCurves f).Finite := (ExceptionalSet.contracted f hf.1 hn hd dy).1
  obtain ⟨w,I,h⟩ := initial f y hy
  obtain ⟨Z,T,b,p,q,m,hmiss⟩ := eliminate w I f hf hn hd models y hy (RingHom.id _) h
  obtain ⟨n,seq⟩ := m.seq
  refine ⟨Z,T,b,p,q,n,seq,m.base,m.left,m.right,m.square,m.maps,m.inj,hmiss,?_⟩
  rw [← m.inj.ncard_image]
  exact Set.ncard_lt_ncard ⟨m.maps.image_subset,fun hsub => hmiss (hsub hy)⟩ fin

end GeoVolumeTwo.ValuationDrop

