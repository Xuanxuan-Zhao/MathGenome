import Mathlib.Analysis.Complex.Polynomial.Basic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaleAmbientChart
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
import Mathlib.Algebra.MvPolynomial.Derivation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open private jet chartTangent dualThickening tangentRange from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
noncomputable section
namespace GeoVolumeTwo.EtaleAmbientChart
set_option backward.isDefEq.respectTransparency false

open CommRingCat in
private lemma ringSquare {R B D : Type} [CommRing R] [CommRing B] [CommRing D]
    [Algebra B D] {n : ℕ} (P : Algebra.Presentation B D (Fin n) (Fin n))
    (q : R →+* B) (hq : Function.Surjective q)
    (F : Fin n → MvPolynomial (Fin n) R) (hF : ∀ j, map q (F j) = P.relation j) :
    IsPushout (ofHom (eval₂Hom C F)) (ofHom (eval₂Hom q (fun _ : Fin n => 0)))
      (ofHom ((aeval P.val : MvPolynomial (Fin n) B →ₐ[B] D).toRingHom.comp (map q)))
      (ofHom (algebraMap B D)) := by
  let b := (aeval P.val : MvPolynomial (Fin n) B →ₐ[B] D).toRingHom
  let a := b.comp (map q)
  have ha : Function.Surjective a :=
    P.toGenerators.aeval_val_surjective.comp (map_surjective q hq)
  have w : ofHom (eval₂Hom C F) ≫ ofHom a =
      ofHom (eval₂Hom q (fun _ : Fin n => 0)) ≫ ofHom (algebraMap B D) := by
    apply CommRingCat.hom_ext
    change a.comp (eval₂Hom C F) = (algebraMap B D).comp (eval₂Hom q (fun _ : Fin n => 0))
    apply ringHom_ext
    · intro r
      simp only [a,b,RingHom.comp_apply,eval₂Hom_C,map_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
    · intro j
      simp only [a,b,RingHom.comp_apply,eval₂Hom_X',hF,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,P.aeval_val_relation,map_zero]
  refine ⟨⟨w⟩, ?_⟩
  have lift (s : PushoutCocone (ofHom (eval₂Hom C F))
      (ofHom (eval₂Hom q (fun _ : Fin n => 0)))) :
      ∃ m : of D ⟶ s.pt, ofHom a ≫ m = s.inl ∧ ofHom (algebraMap B D) ≫ m = s.inr := by
    let t := eval₂Hom s.inr.hom (fun j : Fin n => s.inl (X j))
    have ht : t.comp (map q) = s.inl.hom := by
      apply ringHom_ext
      · intro r
        have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (C r)
        change s.inl (eval₂Hom C F (C r)) = s.inr (eval₂Hom q _ (C r)) at e
        simpa [t] using e.symm
      · intro j
        simp [t]
    have hk : RingHom.ker b ≤ RingHom.ker t := by
      rw [show RingHom.ker b = P.ker from P.toGenerators.ker_eq_ker_aeval_val.symm]
      rw [← P.span_range_relation_eq_ker, Ideal.span_le]
      rintro _ ⟨j,rfl⟩
      change t (P.relation j) = 0
      rw [← hF, ← RingHom.comp_apply,ht]
      have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (X j)
      change s.inl (eval₂Hom C F (X j)) = s.inr (eval₂Hom q _ (X j)) at e
      simpa using e
    let m := RingHom.liftOfSurjective b P.toGenerators.aeval_val_surjective ⟨t,hk⟩
    have hm : m.comp b = t := RingHom.liftOfSurjective_comp b _ ⟨t,hk⟩
    refine ⟨ofHom m,CommRingCat.hom_ext ?_,CommRingCat.hom_ext ?_⟩
    · change m.comp (b.comp _) = _
      rw [← RingHom.comp_assoc,hm,ht]
    · apply RingHom.ext
      intro r
      simpa [b,t] using DFunLike.congr_fun hm (C r)
  choose m hm hn using lift
  refine ⟨PushoutCocone.IsColimit.mk w m hm hn ?_⟩
  intro s u hu _
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  obtain ⟨p,rfl⟩ := ha r
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hu.trans (hm s).symm)) p


open CommRingCat
abbrev poly (n : ℕ) := MvPolynomial (Fin n) ℂ
private lemma flatten (n m : ℕ) :
    ∃ e : Spec (of (MvPolynomial (Fin n) (poly m))) ≅ (space (n+m)).left,
      e.hom ≫ (space (n+m)).hom = Spec.map (ofHom (C.comp C)) := by
  let r : poly (n+m) ≃ₐ[ℂ] MvPolynomial (Fin n) (poly m) :=
    (renameEquiv ℂ finSumFinEquiv.symm).trans (sumAlgEquiv ℂ (Fin n) (Fin m))
  let e := Scheme.Spec.mapIso r.toRingEquiv.toCommRingCatIso.op
  refine ⟨e ≪≫ (AffineSpace.SpecIso (Fin (n+m)) (of ℂ)).symm, ?_⟩
  change (Spec.map (ofHom r.toRingHom) ≫ (AffineSpace.SpecIso (Fin (n+m)) (of ℂ)).inv) ≫
    (AffineSpace (Fin (n+m)) base ↘ base) = _
  rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => r.commutes x

private lemma ambient {B D : Type} [CommRing B] [CommRing D] [Algebra B D]
    (b : ℂ →+* B) (hb : b.FiniteType)
    {n : ℕ} (P : Algebra.Presentation B D (Fin n) (Fin n)) :
    ∃ (d : ℕ) (i : Spec (of B) ⟶ (space d).left) (H : space d ⟶ space d)
      (a : Spec (of D) ⟶ (space d).left), IsClosedImmersion i ∧
      i ≫ (space d).hom = Spec.map (ofHom b) ∧
      IsPullback a (Spec.map (ofHom (algebraMap B D))) H.left i := by
  let := b.toAlgebra
  obtain ⟨m,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (show Algebra.FiniteType ℂ B from hb)
  choose F hF using fun j => map_surjective q.toRingHom hq (P.relation j)
  obtain ⟨e,he⟩ := flatten n m
  let h := Spec.map (ofHom (eval₂Hom C F))
  let i := Spec.map (ofHom (eval₂Hom q.toRingHom (fun _ : Fin n => 0)))
  have hi : IsClosedImmersion i := by
    apply IsClosedImmersion.spec_of_surjective
    intro x
    obtain ⟨p,rfl⟩ := hq x
    exact ⟨C p, eval₂Hom_C _ _ _⟩
  have hh : h ≫ e.hom ≫ (space (n+m)).hom = e.hom ≫ (space (n+m)).hom := by
    rw [he]
    unfold h
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => eval₂Hom_C _ _ _
  let H : space (n+m) ⟶ space (n+m) :=
    Over.homMk (e.inv ≫ h ≫ e.hom) (by rw [Category.assoc,Category.assoc,hh,e.inv_hom_id_assoc])
  let a := Spec.map (ofHom ((aeval P.val : MvPolynomial (Fin n) B →ₐ[B] D).toRingHom.comp
    (map q.toRingHom)))
  have sq : IsPullback a (Spec.map (ofHom (algebraMap B D))) h i :=
    (ringSquare P q.toRingHom hq F hF).op.flip.map Scheme.Spec
  refine ⟨n+m,i ≫ e.hom,H,a ≫ e.hom,inferInstance,?_,?_⟩
  · rw [Category.assoc,he]
    unfold i
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => (eval₂Hom_C _ _ _).trans (q.commutes x)
  · exact sq.of_iso (Iso.refl _) e (Iso.refl _) e (by simp) (by simp)
      (by change h ≫ e.hom = e.hom ≫ e.inv ≫ h ≫ e.hom; simp) (by simp)


open Specs.SchemeFoundations.FibreTangentVectors
private abbrev pt := IsLocalRing.closedPoint ℂ
private abbrev proj := Spec.map (constant (K := of ℂ))
private abbrev red := Spec.map (reduction (K := of ℂ))
private abbrev affineIso (d : ℕ) := AffineSpace.SpecIso (Fin d) (of ℂ)

private lemma coordinates {d : ℕ} (p : FieldPoint (space d) ℂ) :
    ∃ (e : (Fin d → ℂ) ≃ Tangent p)
      (r : (Fin d → ℂ) → (poly d →+* DualNumbers ℂ))
      (L : poly d → ((Fin d → ℂ) →ₗ[ℂ] ℂ)),
      (∀ v, (e v).val ≫ (affineIso d).hom = Spec.map (ofHom (r v))) ∧
      (∀ v i, (r v (X i)).snd = v i) ∧ (∀ v z, (r v z).snd = L z v) ∧
      (e 0).val = proj ≫ p.left := by
  let j := (affineIso d).inv
  obtain ⟨b,hb⟩ := Spec.map_surjective (p.left ≫ (affineIso d).hom)
  have hp : Spec.map b ≫ j = p.left := by rw [hb,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hj : j ≫ (space d).hom = Spec.map (ofHom (algebraMap ℂ (poly d))) :=
    AffineSpace.SpecIso_inv_over _
  let := b.hom.toAlgebra
  have : IsScalarTower ℂ (poly d) ℂ := by
    apply IsScalarTower.of_algebraMap_eq'
    have h : ofHom (algebraMap ℂ ℂ) = ofHom (algebraMap ℂ (poly d)) ≫ b := by
      apply Spec.map_injective
      rw [Spec.map_comp,← hj,← Category.assoc,hp]
      exact (Over.w p).symm
    exact congrArg CommRingCat.Hom.hom h
  obtain ⟨e,he⟩ := chartTangent (A := poly d) j p hj hp
  let l : (Fin d → ℂ) ≃ₗ[ℂ] Derivation ℂ (poly d) ℂ := mkDerivationEquiv ℂ
  let L (z : poly d) : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => l v z
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  refine ⟨l.toEquiv.trans e, fun v => jet (l v), L, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro v
    change (e (l v)).val ≫ _ = _
    rw [he,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · exact fun v i => mkDerivation_X ℂ v i
  · change (e (l 0)).val = _
    rw [he,map_zero,← hp,← Category.assoc]
    apply congrArg (· ≫ j)
    unfold proj
    rw [← Spec.map_comp]
    rfl

private lemma tangent_bijective {d : ℕ} (H : space d ⟶ space d)
    (p : FieldPoint (space d) ℂ)
    (h : ∀ t : Tangent p, t.val ≫ H.left = proj ≫ p.left ≫ H.left →
      t.val = proj ≫ p.left) :
    Function.Bijective (tangentMap H p) := by
  obtain ⟨e,r,L,he,_,hl,h0⟩ := coordinates p
  obtain ⟨e',r',_,he',hx,_,_⟩ := coordinates (p ≫ H)
  obtain ⟨b,hb⟩ := Spec.map_surjective ((affineIso d).inv ≫ H.left ≫ (affineIso d).hom)
  let M : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := LinearMap.pi fun i => L (b (X i))
  have nat (v) : tangentMap H p (e v) = e' (M v) := by
    obtain ⟨w,hw⟩ := e'.surjective (tangentMap H p (e v))
    have eq : ofHom (r' w) = b ≫ ofHom (r v) := by
      apply Spec.map_injective
      rw [Spec.map_comp,← he',← he,hb,hw,Category.assoc,Iso.hom_inv_id_assoc]
      exact Category.assoc _ _ _
    rw [← hw]
    apply congrArg e'
    funext i
    rw [← hx w i,← show (r v (b (X i))).snd = M v i from hl v _]
    exact congrArg TrivSqZeroExt.snd (congr($(eq) (X i)))
  have inj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply e.injective
    apply Subtype.ext
    rw [h0]
    apply h
    have hn := nat v
    rw [hv,← map_zero M,← nat] at hn
    change (e v).val ≫ H.left = _
    rw [← Category.assoc,← h0]
    exact congrArg Subtype.val hn
  have surj := LinearMap.injective_iff_surjective.mp inj
  constructor
  · intro s t
    obtain ⟨v,rfl⟩ := e.surjective s
    obtain ⟨w,rfl⟩ := e.surjective t
    rw [nat,nat]
    exact fun heq => congrArg e (inj (e'.injective heq))
  · intro t
    obtain ⟨w,rfl⟩ := e'.surjective t
    obtain ⟨v,rfl⟩ := surj w
    exact ⟨e v,nat v⟩


open SchemeFoundations.SmoothEtaleLoci
private lemma etale_near {U V : Variety} {d : ℕ} (g : U ⟶ V)
    [FormallyUnramified g.left] (i : V.left ⟶ (space d).left)
    (H : space d ⟶ space d) (a : U ⟶ space d)
    (sq : IsPullback a.left g.left H.left i) (u : FieldPoint U ℂ) :
    ∃ W : (space d).left.Opens, IsAffineOpen W ∧
      a.left (u.left pt) ∈ W ∧ Etale (W.ι ≫ H.left) := by
  let p := u ≫ a
  have hb : Function.Bijective (tangentMap H p) := by
    apply tangent_bijective
    intro t ht
    have hw : t.val ≫ H.left = (proj ≫ u.left ≫ g.left) ≫ i := by
      rw [ht,Category.assoc,Category.assoc,← sq.w]
      exact congrArg (proj ≫ ·) (Category.assoc _ _ _)
    let s := sq.lift _ _ hw
    have hs : s ≫ a.left = t.val := sq.lift_fst ..
    have hg : s ≫ g.left = proj ≫ u.left ≫ g.left := sq.lift_snd ..
    have hr : red ≫ proj = 𝟙 _ := by
      unfold red proj
      rw [← Spec.map_comp]
      exact Spec.map_id _
    have : IsClosedImmersion red := (dualThickening ℂ).1
    have eq : s = proj ≫ u.left := by
      apply FormallyUnramified.hom_ext red ⟨2,(dualThickening ℂ).2⟩ g.left
      · apply sq.hom_ext
        · rw [Category.assoc,hs,← Category.assoc red proj,hr,Category.id_comp]
          exact t.property.1
        · rw [Category.assoc,hg,Category.assoc,Category.assoc]
      · rw [hg,Category.assoc]
    rw [← hs,eq,Category.assoc]
    rfl
  have : Smooth (space d).hom := inferInstanceAs (Smooth (AffineSpace (Fin d) base ↘ base))
  obtain ⟨O,ho,hO⟩ := (memEtaleLocus _ _).mp ((Local.tangentCriteria H p).2.mpr hb)
  obtain ⟨W,hW,hw,hwo⟩ := exists_isAffineOpen_mem_and_subset ho
  refine ⟨W,hW,hw,?_⟩
  rw [← Scheme.homOfLE_ι _ (show W ≤ O from hwo),Category.assoc]
  infer_instance

private lemma goodOpen {X Y : Variety} (f : X ⟶ Y) [IsOpenImmersion f.left]
    [IsAffine X.left] (h : good Y) : good X := by
  have := h.1
  have := h.2.2
  unfold good
  refine ⟨?_,inferInstance,?_⟩ <;> rw [← Over.w f] <;> infer_instance

private lemma shrink {U V : Variety} {d : ℕ} (g : U ⟶ V)
    [FormallyUnramified g.left] (i : V ⟶ space d) [IsClosedImmersion i.left]
    (H : space d ⟶ space d) (a : U ⟶ space d)
    (sq : IsPullback a.left g.left H.left i.left) (u : FieldPoint U ℂ) :
    ∃ (T W : Variety) (j : T ⟶ U) (v : FieldPoint T ℂ)
      (l : W ⟶ space d) (c : T ⟶ W),
      IsAffine T.left ∧ good W ∧ IsOpenImmersion j.left ∧ v ≫ j = u ∧
      IsOpenImmersion l.left ∧ Etale (l.left ≫ H.left) ∧
      IsPullback c.left (j.left ≫ g.left) (l.left ≫ H.left) i.left := by
  obtain ⟨O,hO,ho,he⟩ := etale_near g i.left H a sq u
  let W : Variety := Over.mk (O.ι ≫ (space d).hom)
  let l : W ⟶ space d := Over.homMk O.ι rfl
  let T : Variety := Over.mk (pullback.fst a.left O.ι ≫ U.hom)
  let j : T ⟶ U := Over.homMk (pullback.fst a.left O.ι) rfl
  let c : T ⟶ W := Over.homMk (pullback.snd a.left O.ι) (by
    change _ ≫ O.ι ≫ (space d).hom = _ ≫ U.hom
    rw [← Category.assoc,← pullback.condition,Category.assoc,Over.w])
  have sq' : IsPullback c.left (j.left ≫ g.left) (l.left ≫ H.left) i.left :=
    (IsPullback.of_hasPullback a.left O.ι).flip.paste_vert sq
  have : IsAffine W.left := hO
  have : IsClosedImmersion c.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq'.flip inferInstance
  have ht : IsAffine T.left := isAffine_of_isAffineHom c.left
  have hj : IsOpenImmersion j.left :=
    MorphismProperty.pullback_fst (P := @IsOpenImmersion) a.left O.ι inferInstance
  have hl : IsOpenImmersion l.left := inferInstanceAs (IsOpenImmersion O.ι)
  have hw : good W := by
    apply goodOpen l
    change LocallyOfFiniteType (AffineSpace (Fin d) base ↘ base) ∧
      QuasiCompact (AffineSpace (Fin d) base ↘ base) ∧ IsSeparated (AffineSpace (Fin d) base ↘ base)
    exact ⟨inferInstance,inferInstance,inferInstance⟩
  let w := IsOpenImmersion.lift O.ι (u.left ≫ a.left) (tangentRange (u ≫ a) O ho)
  have ew : w ≫ O.ι = u.left ≫ a.left := IsOpenImmersion.lift_fac ..
  let v := pullback.lift u.left w ew.symm
  have hv : v ≫ j.left = u.left := pullback.lift_fst ..
  let v' : FieldPoint T ℂ := Over.homMk v (by rw [← Over.w j,← Category.assoc,hv,Over.w])
  exact ⟨T,W,j,v',l,c,ht,hw,hj,Over.OverMorphism.ext hv,hl,he,sq'⟩


theorem existsChart : Specs.GeoVolumeTwo.EtaleAmbientChart.existsChart := by
  intro X Y f hX hY hf x
  obtain ⟨B,hB,D,hD,hx,e,hp⟩ := ((Local.etaleCharts f.left).mp hf).2 (x.left pt)
  let r := f.left.appLE B D e
  have hr : Spec.map r ≫ hB.fromSpec = hD.fromSpec ≫ f.left :=
    IsAffineOpen.SpecMap_appLE_fromSpec _ hB hD e
  let V : Variety := Over.mk (hB.fromSpec ≫ Y.hom)
  let U : Variety := Over.mk (hD.fromSpec ≫ X.hom)
  let k : V ⟶ Y := Over.homMk hB.fromSpec rfl
  let j : U ⟶ X := Over.homMk hD.fromSpec rfl
  let g : U ⟶ V := Over.homMk (Spec.map r) (by
    change Spec.map r ≫ hB.fromSpec ≫ Y.hom = hD.fromSpec ≫ X.hom
    rw [← Category.assoc,hr,Category.assoc,Over.w])
  have eq : j ≫ f = g ≫ k := Over.OverMorphism.ext hr.symm
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion hD.fromSpec)
  have hk : IsOpenImmersion k.left := inferInstanceAs (IsOpenImmersion hB.fromSpec)
  have : FormallyUnramified g.left := by
    have : FormallyUnramified (g.left ≫ k.left) := by
      change FormallyUnramified (Spec.map r ≫ hB.fromSpec)
      rw [hr]
      infer_instance
    exact FormallyUnramified.of_comp _ k.left
  have hx' : Set.range x.left ⊆ Set.range j.left := by
    change _ ⊆ Set.range hD.fromSpec
    rw [hD.range_fromSpec]
    rintro _ ⟨y,rfl⟩
    have hy : y = pt := Subsingleton.elim (α := ↥(Spec (of ℂ))) _ _
    rw [hy]
    exact hx
  let u : FieldPoint U ℂ := Over.homMk (IsOpenImmersion.lift j.left x.left hx') (by
    rw [← Over.w j,← Category.assoc,IsOpenImmersion.lift_fac,Over.w])
  have hu : u ≫ j = x := Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)
  have : IsAffine V.left := inferInstanceAs (IsAffine (Spec Γ(Y.left,B)))
  have hv := goodOpen k hY
  obtain ⟨b,hb⟩ := Spec.map_surjective (show Spec Γ(Y.left,B) ⟶ base from V.hom)
  have ht : b.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    (by rw [hb]; exact hv.1)
  let := r.hom.toAlgebra
  obtain ⟨n,P,_⟩ := hp
  obtain ⟨d,i₀,H,a₀,hi,hi₀,sq⟩ := ambient b.hom ht P
  let i : V ⟶ space d := Over.homMk i₀ (hi₀.trans hb)
  have : IsClosedImmersion i.left := hi
  have sq' : IsPullback a₀ g.left H.left i.left := sq
  let a : U ⟶ space d := Over.homMk a₀ (by
    calc
      a₀ ≫ (space d).hom = a₀ ≫ H.left ≫ (space d).hom := by rw [Over.w]
      _ = U.hom := by rw [← Category.assoc,sq'.w,Category.assoc,Over.w,Over.w])
  obtain ⟨T,W,t,v,l,c,hT,hW,ht',hvt,hl,he,hpb⟩ := shrink g i H a sq' u
  have hcomp : IsOpenImmersion (t ≫ j).left :=
    inferInstanceAs (IsOpenImmersion (t.left ≫ j.left))
  refine ⟨T,V,t ≫ j,k,v,t ≫ g,d,W,i,l,H,c,goodOpen (t ≫ j) hX,hv,hW,
    hcomp,hk,?_,?_,hi,hl,he,hpb⟩
  · rw [← Category.assoc,hvt,hu]
  · rw [Category.assoc,eq,Category.assoc]

end GeoVolumeTwo.EtaleAmbientChart
