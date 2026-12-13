import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatComparison
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsorParam
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatCharts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatRecovery
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatPresentation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatReadBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! # Presented torsor algebras on the projective line

We transport operations through the quotient frames on affine probes.
In the reverse direction, the corresponding affine schemes glue over the
base change of Z. The same chart evaluations identify the frames with
ordered sections of the twisted pushforward and commute with base change. -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open Specs.GeoVolumeTwo.EtaTorsorParam
open GeoVolumeTwo.EtaTorsor
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFlatLift
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section Encoding
open scoped TensorProduct
variable {K : CommRingCat.{u}} {C : Charts K} {Z : Over (P K).left}
  {M : Type u} [Group M] {r s : ℕ} {D : Probe C} {a : Coeff r s D.V}

/-- An affine torsor algebra with a chosen additive presentation. -/
structure FramedRing (Z : Over (P K).left) (M : Type u) [Group M] (D : Probe C)
    (a : Coeff r s D.V) where
  B : CommRingCat.{u}
  alg : Algebra (D.alg Z) B
  b : D.E a ≃+ B
  scalar : ∀ (t : D.ring) x, b (t • x) =
    algebraMap (D.alg Z) B ((pullback.snd Z.hom D.p).appTop t) * b x
  act : M → B →ₐ[D.alg Z] B
  id : ∀ x, act 1 x = x
  comp : ∀ m n x, act (m*n) x = act m (act n x)
  fin : Module.Finite (D.alg Z) B
  flat : Module.FaithfullyFlat (D.alg Z) B
  et : Algebra.Etale (D.alg Z) B
  shear : ∃ e : (B ⊗[D.alg Z] B) ≃ₐ[D.alg Z] (M → B),
    ∀ x y m, e (x ⊗ₜ[D.alg Z] y) m = x * act m y

namespace FramedRing
variable (L : FramedRing Z M D a)

def data : Data Z M r s D :=
  letI := L.alg
  { a := a
    mul := LinearMap.mk₂ D.ring (fun x y => L.b.symm (L.b x * L.b y))
      (by intros; simp [add_mul])
      (by intros; apply L.b.injective; simp only [L.scalar,AddEquiv.apply_symm_apply,mul_assoc])
      (by intros; simp [mul_add])
      (by intros; apply L.b.injective; simp only [L.scalar,AddEquiv.apply_symm_apply]; exact mul_left_comm .. )
    one := L.b.symm 1
    str := L.b.symm.toAddMonoidHom.comp (algebraMap (D.alg Z) L.B).toAddMonoidHom
    linear := by intros; apply L.b.injective; simp [L.scalar]
    act := fun m =>
      { toFun := fun x => L.b.symm (L.act m (L.b x))
        map_add' := by intros; simp
        map_smul' := by intros; apply L.b.injective; simp [L.scalar] } }

lemma laws : L.data.Laws := by
  let := L.alg
  have mul (x y : D.E a) : L.b (L.data.mul x y) = L.b x * L.b y :=
    L.b.apply_symm_apply _
  have one : L.b L.data.one = 1 := L.b.apply_symm_apply _
  have str (x : D.alg Z) : L.b (L.data.str x) = algebraMap _ L.B x := L.b.apply_symm_apply _
  have act (m : M) (x : D.E a) : L.b (L.data.act m x) = L.act m (L.b x) :=
    L.b.apply_symm_apply _
  unfold Data.Laws
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> apply L.b.injective <;>
    simp only [mul,one,str,act]
  · exact mul_comm ..
  · exact mul_assoc ..
  · exact one_mul _
  · exact map_one _
  · exact map_mul ..
  · exact AlgHom.commutes ..
  · exact map_mul ..
  · exact L.id _
  · exact L.comp ..

lemma torsor : L.data.Torsor := by
  let := L.alg
  refine ⟨L.B,L.alg,L.b,L.act,?_,?_,?_,?_,L.fin,L.flat,L.et,L.shear⟩ <;> intros <;>
    simp [data]

lemma compatible {F : Probe C} {a' : Coeff r s F.V}
    (N : FramedRing Z M F a') (e : ℤ) (f : F.V ⟶ D.V) (h : f ≫ D.p = F.p)
    (u : F.ringˣ) (hu : (u : F.ring) = F.coord D.i) (g : L.B →+* N.B)
    (gen : ∀ v : Fin r → D.ring, g (L.b (Submodule.Quotient.mk v)) =
      N.b (Submodule.Quotient.mk (fun j => (↑(u ^ e) : F.ring) * f.appTop (v j))))
    (sc : letI := L.alg
          letI := N.alg
          let p := pullback.lift (pullback.fst Z.hom F.p) (pullback.snd Z.hom F.p ≫ f)
            (show pullback.fst Z.hom F.p ≫ Z.hom = _ by rw [Category.assoc,h,pullback.condition])
          ∀ c, g (algebraMap (D.alg Z) L.B c) = algebraMap (F.alg Z) N.B (p.appTop c))
    (eqv : ∀ m x, g (L.act m x) = N.act m (g x)) :
    L.data.Compatible e N.data f h := by
  let := L.alg
  let := N.alg
  let t := N.b.symm.toAddMonoidHom.comp (g.toAddMonoidHom.comp L.b.toAddMonoidHom)
  refine ⟨u,t,hu,?_,?_,?_,?_,?_⟩
  · intro v
    exact (congrArg N.b.symm (gen v)).trans (N.b.symm_apply_apply _)
  · change N.b.symm (g (L.b (L.b.symm 1))) = N.b.symm 1
    rw [L.b.apply_symm_apply,map_one]
  · intro x y
    change N.b.symm (g (L.b (L.b.symm (L.b x * L.b y)))) =
      N.b.symm (N.b (N.b.symm (g (L.b x))) * N.b (N.b.symm (g (L.b y))))
    rw [L.b.apply_symm_apply,map_mul,N.b.apply_symm_apply,N.b.apply_symm_apply]
  · intro c
    exact congrArg N.b.symm ((congrArg g (L.b.apply_symm_apply _)).trans (sc c))
  · intro m x
    change N.b.symm (g (L.b (L.b.symm (L.act m (L.b x))))) =
      N.b.symm (N.act m (N.b (N.b.symm (g (L.b x)))))
    rw [L.b.apply_symm_apply,N.b.apply_symm_apply,eqv]

end FramedRing
end Encoding

variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
  {T U : SchemeOverRing R} {M : Type u} {r s : ℕ} {e : ℤ}
  {D F : Probe C} {Y : (total Z T).Etale} {a : Coeff r s T.left}

lemma carries_unique (t : D.overBase ⟶ T) (ρ : M → (Y ⟶ Y)) {c : Coeff r s D.V}
    (b : D.E c ≃+ sections Y t) {d d' : Data Z M r s D}
    (h : Carries t ρ b d) (h' : Carries t ρ b d') : d = d' := by
  cases d
  cases d'
  obtain ⟨h,hd⟩ := h
  obtain ⟨h',hd'⟩ := h'
  dsimp at h h'
  subst_vars
  obtain ⟨m,o,s,g⟩ := hd
  obtain ⟨m',o',s',g'⟩ := hd'
  congr 1
  · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    exact b.injective ((m x y).trans (m' x y).symm)
  · exact b.injective (o.trans o'.symm)
  · ext x
    exact b.injective ((s x).trans (s' x).symm)
  · funext i
    apply LinearMap.ext; intro x
    exact b.injective ((g i x).trans (g' i x).symm)

lemma matches_unique {ρ : M → (Y ⟶ Y)} {Q : Quotients Y e a C}
    {d d' : Values C Z M r s T} (h : Matches ρ Q d) (h' : Matches ρ Q d') : d = d' :=
  funext fun D => funext fun t => carries_unique t ρ (Q.b D t) (h D t) (h' D t)

/-- A quotient frame is determined by the images of its ordered generators.
This also applies when the same frame is obtained by restriction. -/
lemma Quotients.ext {Q Q' : Quotients Y e a C}
    (h : ∀ D t j, Q.b D t (Submodule.Quotient.mk (Pi.single j 1)) =
      Q'.b D t (Submodule.Quotient.mk (Pi.single j 1))) : Q = Q' := by
  have hb : Q.b = Q'.b := by
    funext D t
    apply AddEquiv.ext
    intro x
    obtain ⟨w,rfl⟩ := (D.rel (coeffPull t.left a)).range.mkQ_surjective x
    have hw : w = ∑ j, w j • (Pi.single j 1 : Fin r → D.ring) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [hw,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,Q.scalar,Q'.scalar,Submodule.mkQ_apply,h]
  cases Q
  cases Q'
  cases hb
  rfl

/-- In an ordered matrix presentation even the quotient identifications are
unique, so encoding with those identifications fixes all the operations. -/
lemma Reading.presents_unique {A : Type u} [CommRing A] [Algebra R A] {G : Geometry C A}
    {W : (total Z (test R A)).Etale} (I : Reading G W e)
    (a : Coeff r s (test R A).left) (v : Fin r → Γ(twisted G W e,⊤)) :
    EtaBundleMatrix.Presents (P (.of A)).hom G.q v (pencil (R := R) a) ↔
      ∃! Q : Quotients W e a C, ∀ D t j,
        Q.b D t (Submodule.Quotient.mk (Pi.single j 1)) = I.read D t (v j) := by
  rw [I.presents]
  refine ⟨?_, fun h => h.exists⟩
  rintro ⟨Q,hQ⟩
  exact ⟨Q,hQ,fun _ hk => Quotients.ext fun D t j => (hk D t j).trans (hQ D t j).symm⟩

section Restriction
variable (f : U ⟶ T) (Y : (total Z T).Etale)
abbrev changed := (Etale.change (changeTotal Z f)).obj Y

lemma probe_comp (t : D.overBase ⟶ U) :
    onProbe Z t ≫ changeTotal Z f = onProbe Z (t ≫ f) := by
  apply pullback.hom_ext <;> simp [onProbe,changeTotal]

lemma probePB (t : D.overBase ⟶ U) :
    IsPullback (pullback.fst (changed f Y).hom (onProbe Z t) ≫ pullback.fst Y.hom (changeTotal Z f))
      (pullback.snd (changed f Y).hom (onProbe Z t)) Y.hom (onProbe Z (t ≫ f)) := by
  rw [← probe_comp]
  exact (IsPullback.of_hasPullback (changed f Y).hom (onProbe Z t)).paste_horiz
    (IsPullback.of_hasPullback Y.hom (changeTotal Z f))

abbrev probeIso (t : D.overBase ⟶ U) : localSpace (changed f Y) t ≅ localSpace Y (t ≫ f) :=
  (probePB f Y t).isoPullback

def sectionIso (t : D.overBase ⟶ U) : sections Y (t ≫ f) ≃+* sections (changed f Y) t :=
  (Scheme.Γ.mapIso (probeIso f Y t).op).commRingCatIsoToRingEquiv

lemma sectionIso_incl (t : D.overBase ⟶ U) (z : D.alg Z) :
    sectionIso f Y t (inclusion Y (t ≫ f) z) = inclusion (changed f Y) t z := by
  change ((probeIso f Y t).hom ≫ pullback.snd _ _).appTop z = _
  rw [IsPullback.isoPullback_hom_snd]

lemma sectionIso_act (t : D.overBase ⟶ U) (g : Y ⟶ Y) (x : sections Y (t ≫ f)) :
    sectionIso f Y t (translate (t ≫ f) g x) =
      translate t ((Etale.change (changeTotal Z f)).map g) (sectionIso f Y t x) := by
  have eq : (probeIso f Y t).hom ≫ ((Etale.change (onProbe Z (t ≫ f))).map g).left =
      ((Etale.change (onProbe Z t)).map ((Etale.change (changeTotal Z f)).map g)).left ≫
        (probeIso f Y t).hom := by
    apply pullback.hom_ext <;> simp [probeIso,Etale.change]
  exact congrArg (fun l => Scheme.Hom.appTop l x) eq

lemma sectionIso_tr (t : D.overBase ⟶ U) (v : F.overBase ⟶ U)
    (g : F.V ⟶ D.V) (h : g ≫ D.p = F.p) (k : g ≫ t.left = v.left)
    (w : g ≫ (t ≫ f).left = (v ≫ f).left) (x : sections Y (t ≫ f)) :
    (transition (changed f Y) t v g h k).appTop (sectionIso f Y t x) =
      sectionIso f Y v ((transition Y (t ≫ f) (v ≫ f) g h w).appTop x) := by
  have eq : transition (changed f Y) t v g h k ≫ (probeIso f Y t).hom =
      (probeIso f Y v).hom ≫ transition Y (t ≫ f) (v ≫ f) g h w := by
    apply pullback.hom_ext <;> simp [probeIso,transition]
  exact congrArg (fun l => Scheme.Hom.appTop l x) eq

variable {Y}
def reindex {c c' : Coeff r s D.V} (h : c = c') : D.E c ≃ₗ[D.ring] D.E c' :=
  h ▸ LinearEquiv.refl D.ring (D.E c)

lemma reindex_mk {c c' : Coeff r s D.V} (h : c = c') (w : Fin r → D.ring) :
    reindex h (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := by
  subst c'; rfl

def pullB (t : D.overBase ⟶ U) {c c' : Coeff r s D.V} (h : c = c')
    (b : D.E c' ≃+ sections Y (t ≫ f)) : D.E c ≃+ sections (changed f Y) t :=
  ((reindex h).toAddEquiv.trans b).trans (sectionIso f Y t).toAddEquiv

lemma pullB_mk (t : D.overBase ⟶ U) {c c' : Coeff r s D.V} (h : c = c')
    (b : D.E c' ≃+ sections Y (t ≫ f)) (w : Fin r → D.ring) :
    pullB f t h b (Submodule.Quotient.mk w) =
      sectionIso f Y t (b (Submodule.Quotient.mk w)) := by
  subst c'; rfl

lemma carries_pull (t : D.overBase ⟶ U) {c c' : Coeff r s D.V} (h : c = c')
    (b : D.E c' ≃+ sections Y (t ≫ f)) (ρ : M → (Y ⟶ Y)) (d : Data Z M r s D)
    (hd : Carries (t ≫ f) ρ b d) :
    Carries t (fun m => (Etale.change (changeTotal Z f)).map (ρ m)) (pullB f t h b) d := by
  subst c'
  obtain ⟨hc,hd⟩ := hd
  subst c
  obtain ⟨mul,one,str,act⟩ := hd
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro x y
    exact (congrArg (sectionIso f Y t) (mul x y)).trans (map_mul _ _ _)
  · exact (congrArg (sectionIso f Y t) one).trans (map_one _)
  · intro z
    exact (congrArg (sectionIso f Y t) (str z)).trans (sectionIso_incl f Y t z)
  · intro m x
    exact (congrArg (sectionIso f Y t) (act m x)).trans (sectionIso_act f Y t (ρ m) _)

lemma matches_pull {ρ : M → (Y ⟶ Y)} (Q : Quotients Y e a C) {d : Values C Z M r s T}
    (hd : Matches ρ Q d) (rank : Rank C U (coeffPull f.left a)) :
    ∃ Q' : Quotients (changed f Y) e (coeffPull f.left a) C,
      Matches (fun m => (Etale.change (changeTotal Z f)).map (ρ m)) Q' (restrict d f) := by
  have hc (D : Probe C) (t : D.overBase ⟶ U) :
      coeffPull t.left (coeffPull f.left a) = coeffPull (t ≫ f).left a := by
    funext i j k; rfl
  refine ⟨⟨rank,fun D t => pullB f t (hc D t) (Q.b D (t ≫ f)),?_,?_⟩,
    fun D t => carries_pull f t _ _ ρ _ (hd D (t ≫ f))⟩
  · intro D t c x
    change sectionIso f Y t (Q.b D (t ≫ f) (reindex (hc D t) (c • x))) =
      _ * sectionIso f Y t (Q.b D (t ≫ f) (reindex (hc D t) x))
    rw [map_smul,Q.scalar,map_mul,sectionIso_incl]
  · intro D F t v g h k
    have w : g ≫ (t ≫ f).left = (v ≫ f).left := by
      change g ≫ t.left ≫ f.left = v.left ≫ f.left
      rw [← Category.assoc,k]
    obtain ⟨u,hu,gen⟩ := Q.natural D F (t ≫ f) (v ≫ f) g h w
    refine ⟨u,hu,fun x => ?_⟩
    rw [pullB_mk,pullB_mk,sectionIso_tr f Y t v g h k w,gen]
end Restriction

section LocalEncoding
open scoped TensorProduct
variable [Group M]

def localAct (t : D.overBase ⟶ T) (g : Y ⟶ Y) :
    letI := (inclusion Y t).hom.toAlgebra
    sections Y t →ₐ[D.alg Z] sections Y t :=
  letI := (inclusion Y t).hom.toAlgebra
  { (translate t g).hom with
    commutes' := by
      intro z
      change (((Etale.change (onProbe Z t)).map g).left ≫
        ((Etale.change (onProbe Z t)).obj Y).hom).appTop z = _
      rw [MorphismProperty.Over.w]
      rfl }

def LocalShear (t : D.overBase ⟶ T) (ρ : M → (Y ⟶ Y)) : Prop :=
  letI := (inclusion Y t).hom.toAlgebra
  ∃ i : (sections Y t ⊗[D.alg Z] sections Y t) ≃ₐ[D.alg Z] (M → sections Y t),
    ∀ x y m, i (x ⊗ₜ[D.alg Z] y) m = x * localAct t (ρ m) y

def framed [IsFinite Z.hom] (ρ : M → (Y ⟶ Y)) (h : SchemeTorsor Y ρ)
    (Q : Quotients Y e a C) (t : D.overBase ⟶ T) (hs : LocalShear t ρ) :
    FramedRing Z M D (coeffPull t.left a) := by
  have := D.affine
  have := h.1
  have := h.2.1
  have := Y.prop
  let p := pullback.snd Y.hom (onProbe Z t)
  letI := p.appTop.hom.toAlgebra
  refine ⟨sections Y t,p.appTop.hom.toAlgebra,Q.b D t,Q.scalar D t,fun m => localAct t (ρ m),
    ?_,?_,p.finite_appTop,?_,?_,hs⟩
  · intro x
    change translate t (ρ 1) x = x
    simp [h.2.2.1.1,translate]
    rfl
  · intro m n x
    change translate t (ρ (m*n)) x = translate t (ρ m) (translate t (ρ n) x)
    simp [h.2.2.1.2,translate]
    rfl
  · exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine p).mp
      ⟨inferInstance,inferInstance⟩
  · exact HasRingHomProperty.appTop (P := @AlgebraicGeometry.Etale) p inferInstance

lemma transition_act (t : D.overBase ⟶ T) (v : F.overBase ⟶ T)
    (f : F.V ⟶ D.V) (h : f ≫ D.p = F.p) (k : f ≫ t.left = v.left)
    (g : Y ⟶ Y) (x : sections Y t) :
    (transition Y t v f h k).appTop (translate t g x) =
      translate v g ((transition Y t v f h k).appTop x) := by
  have w : transition Y t v f h k ≫ ((Etale.change (onProbe Z t)).map g).left =
      ((Etale.change (onProbe Z v)).map g).left ≫ transition Y t v f h k := by
    apply pullback.hom_ext <;> simp [transition,Etale.change]
  exact congrArg (fun l => Scheme.Hom.appTop l x) w

theorem encodeOfShear [IsFinite Z.hom] (ρ : M → (Y ⟶ Y)) (h : SchemeTorsor Y ρ)
    (Q : Quotients Y e a C) (hs : ∀ (D : Probe C) (t : D.overBase ⟶ T), LocalShear t ρ) :
    ∃! d : Values C Z M r s T, Valid e a d ∧ Matches ρ Q d := by
  let L := fun (D : Probe C) (t : D.overBase ⟶ T) => framed ρ h Q t (hs D t)
  let d : Values C Z M r s T := fun D t => (L D t).data
  have hm : Matches ρ Q d := by
    intro D t
    refine ⟨rfl,?_,?_,?_,?_⟩
    · intro x y
      exact (L D t).b.apply_symm_apply _
    · exact (L D t).b.apply_symm_apply _
    · intro z
      exact (L D t).b.apply_symm_apply _
    · intro m x
      exact (L D t).b.apply_symm_apply _
  refine ⟨d,⟨⟨Q.rank,⟨fun _ _ => rfl,?_⟩,fun D t => (L D t).laws,
    fun D t => (L D t).torsor⟩,hm⟩,fun _ h' => matches_unique h'.2 hm⟩
  intro D F t v f p k
  obtain ⟨u,hu,gen⟩ := Q.natural D F t v f p k
  exact (L D t).compatible (L F v) e f p u hu (transition Y t v f p k).appTop.hom gen
    (by
      intro induced c
      change (transition Y t v f p k ≫ pullback.snd Y.hom (onProbe Z t)).appTop c = _
      rw [transition,pullback.lift_snd]
      rfl)
    (fun m x => transition_act t v f p k (ρ m) x)

end LocalEncoding

theorem restriction : Specs.GeoVolumeTwo.EtaFlatComparison.restriction.{u} := by
  intro R _ _ _ C Z _ _ _ M _ _ T U _ _ f e r s a d hd
  have rank : Rank C U (coeffPull f.left a) := fun D t => hd.1 D (t ≫ f)
  have raw : Raw e U (coeffPull f.left a) (restrict d f) := by
    refine ⟨fun D t => hd.2.1.1 D (t ≫ f),?_⟩
    intro D F t v g p k
    apply hd.2.1.2 D F (t ≫ f) (v ≫ f) g p
    change g ≫ t.left ≫ f.left = v.left ≫ f.left
    rw [← Category.assoc,k]
  refine ⟨⟨rank,raw,fun D t => hd.2.2.1 D (t ≫ f),fun D t => hd.2.2.2 D (t ≫ f)⟩,?_⟩
  rintro Y ρ ⟨h,Q,hm⟩
  have := EtaLocSys.subcanonical (total Z T)
  have := EtaLocSys.subcanonical (total Z U)
  exact ⟨(EtaTorsor.baseChange (changeTotal Z f) M Y ρ h).1,matches_pull f Q hm rank⟩

section Shear
open AffineSpace
open scoped TensorProduct
variable {X S : Scheme.{u}} {M : Type u}

lemma disjoint_sections (j : M → (X ⟶ S)) [∀ m, IsOpenImmersion (j m)]
    (cover : ∀ s : S, ∃ m x, j m x = s)
    (disj : ∀ m n x y, j m x = j n y → m = n) :
    Function.Bijective (fun x : Γ(S, ⊤) => fun m => (j m).appTop x) := by
  let U : S.OpenCover := {
    I₀ := M
    X := fun _ => X
    f := j
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨cover,inferInstance⟩ }
  let E := @toSpecMvPolyIntEquiv.{u} PUnit.{u+1}
  constructor
  · intro x y h
    have he : (E (X := S)).symm (fun _ => x) = (E (X := S)).symm (fun _ => y) := by
      apply U.hom_ext
      intro m
      apply (E (X := X)).injective
      funext i
      simp only [toSpecMvPolyIntEquiv_comp, E, Equiv.apply_symm_apply]
      exact congrFun h m
    exact congrFun ((E (X := S)).symm.injective he) PUnit.unit
  · intro x
    let g := fun m => (E (X := X)).symm (fun _ => x m)
    have hg : ∀ m n, pullback.fst (j m) (j n) ≫ g m = pullback.snd (j m) (j n) ≫ g n := by
      intro m n
      by_cases h : m = n
      · subst n
        rw [(cancel_mono (j m)).mp (pullback.condition (f := j m) (g := j m))]
      · have : IsEmpty ↥(pullback (j m) (j n)) :=
          ⟨fun z => h (disj m n _ _ congr($(pullback.condition (f := j m) (g := j n)) z))⟩
        exact isInitialOfIsEmpty.hom_ext _ _
    refine ⟨E (X := S) (U.glueMorphisms g hg) PUnit.unit,?_⟩
    funext m
    change E (X := X) (U.f m ≫ U.glueMorphisms g hg) PUnit.unit = x m
    rw [U.ι_glueMorphisms]
    simp [g]

lemma etale_prod_pb (Y W : X.Etale) :
    IsPullback (prod.fst : Y ⨯ W ⟶ Y).left (prod.snd : Y ⨯ W ⟶ W).left Y.hom W.hom := by
  let F := Scheme.Etale.forget X
  exact Over.isPullback_of_binaryFan_isLimit _ (isLimitMapConeBinaryFanEquiv F _ _
    (isLimitOfPreserves F (prodIsProd Y W)))

lemma open_section (j : X ⟶ S) (p : S ⟶ X) [Etale p] (h : j ≫ p = 𝟙 X) :
    IsOpenImmersion j := by
  have : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @Etale :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
      fun _ _ _ _ => inferInstanceAs (IsOpenImmersion _)
  have : IsOpenImmersion (j ≫ p) := by rw [h]; infer_instance
  exact MorphismProperty.of_postcomp @IsOpenImmersion j p ‹Etale p› ‹_›

lemma fst_etale (Y W : X.Etale) : Etale (prod.fst : Y ⨯ W ⟶ Y).left :=
  MorphismProperty.of_isPullback (P := @Etale) (etale_prod_pb Y W).flip W.prop

lemma graph_cover (Y : X.Etale) (D : Sheets X M) :
    ∀ z : (Y ⨯ D.G).left, ∃ m y, (prod.lift (𝟙 Y) (D.label Y m)).left y = z := by
  let j := fun m => prod.lift (𝟙 Y) (D.label Y m)
  have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff D.i).2 D.cover
  have hj : Sieve.ofArrows _ j ∈ X.smallEtaleTopology _ := by
    refine X.smallEtaleTopology.superset_covering ?_
      (X.smallEtaleTopology.pullback_stable (prod.snd : Y ⨯ D.G ⟶ D.G) hc)
    rintro W g ⟨Z,l,r,⟨m⟩,e⟩
    refine ⟨_,g ≫ prod.fst,j m,⟨m⟩,?_⟩
    apply prod.hom_ext
    · simp [j]
    · rw [Category.assoc,show j m ≫ prod.snd = _ from prod.lift_snd ..]
      unfold Sheets.label
      rw [← Category.assoc,D.t.hom_ext ((g ≫ prod.fst) ≫ D.t.from _) l,e]
  intro z
  have hz : z ∈ ⋃ m, Set.range (j m).left := by
    rw [(Scheme.ofArrows_mem_smallEtaleTopology_iff j).1 hj]
    trivial
  exact Set.mem_iUnion.mp hz

lemma graphs_sections (Y : X.Etale) (ρ : M → (Y ⟶ Y)) [Group M] (h : SchemeTorsor Y ρ) :
    Function.Bijective (fun x : Γ((Y ⨯ Y).left, ⊤) =>
      fun m => (prod.lift (𝟙 Y) (ρ m)).left.appTop x) := by
  obtain ⟨_,_,_,D,E,hf,hs⟩ := h
  let j := fun m => prod.lift (𝟙 Y) (D.label Y m)
  have he (m) : j m ≫ E.hom = prod.lift (𝟙 Y) (ρ m) := by
    apply prod.hom_ext
    · simp [j,hf]
    · simpa using hs m
  have := fst_etale Y Y
  have : ∀ m, IsOpenImmersion (prod.lift (𝟙 Y) (ρ m)).left := fun m =>
    open_section _ (prod.fst : Y ⨯ Y ⟶ Y).left
      (congrArg (fun l : Y ⟶ Y => l.left) (prod.lift_fst (𝟙 Y) (ρ m)))
  apply disjoint_sections (fun m => (prod.lift (𝟙 Y) (ρ m)).left)
  · intro s
    obtain ⟨z,rfl⟩ := E.hom.left.surjective s
    obtain ⟨m,y,hy⟩ := graph_cover Y D z
    exact ⟨m,y,by rw [← he,← hy]; rfl⟩
  · intro m n x y eq
    rw [← he,← he] at eq
    have eq' : (j m).left x = (j n).left y := E.hom.left.isClosedEmbedding.injective eq
    have w : (j m ≫ prod.snd).left x = (j n ≫ prod.snd).left y :=
      congrArg (prod.snd : Y ⨯ D.G ⟶ D.G).left eq'
    simp only [j,prod.lift_snd] at w
    exact D.disjoint m n ((D.t.from Y).left x) ((D.t.from Y).left y) w

lemma tensor_sections {A B L : CommRingCat.{u}} (f : A ⟶ B) (p q : B ⟶ L)
    (h : IsPushout f f p q) :
    let := f.hom.toAlgebra
    ∃ E : (B ⊗[A] B) ≃+* L, ∀ x y, E (x ⊗ₜ[A] y) = p x * q y := by
  let := f.hom.toAlgebra
  let H := CommRingCat.isPushout_tensorProduct A B B
  let E := (H.isoIsPushout B B h).commRingCatIsoToRingEquiv
  refine ⟨E,fun x y => ?_⟩
  have l : E (x ⊗ₜ[A] 1) = p x := congr($(H.inl_isoIsPushout_hom B B h).hom x)
  have r : E (1 ⊗ₜ[A] y) = q y := congr($(H.inr_isoIsPushout_hom B B h).hom y)
  rw [← l,← r,← map_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

lemma affine_shear [IsAffine X] (Y : X.Etale) (ρ : M → (Y ⟶ Y)) [Group M]
    (h : SchemeTorsor Y ρ) :
    let := (show Y.left ⟶ X from Y.hom).appTop.hom.toAlgebra
    ∃ E : (Γ(Y.left, ⊤) ⊗[Γ(X, ⊤)] Γ(Y.left, ⊤)) ≃ₐ[Γ(X, ⊤)] (M → Γ(Y.left, ⊤)),
      ∀ x y m, E (x ⊗ₜ[Γ(X, ⊤)] y) m = x * (ρ m).left.appTop y := by
  let := (show Y.left ⟶ X from Y.hom).appTop.hom.toAlgebra
  have := h.1
  have : IsAffine Y.left := isAffine_of_isAffineHom (Y := X) Y.hom
  obtain ⟨E,hE⟩ := tensor_sections _ _ _ (isPushout_appTop_of_isPullback (Z := X) (etale_prod_pb Y Y))
  let j := fun m => prod.lift (𝟙 Y) (ρ m)
  let F : Γ((Y ⨯ Y).left, ⊤) →+* (M → Γ(Y.left, ⊤)) := RingHom.pi fun m => (j m).left.appTop.hom
  let G := E.trans (RingEquiv.ofBijective F (graphs_sections Y ρ h))
  have hg (x y : Γ(Y.left, ⊤)) (m : M) :
      G (x ⊗ₜ[Γ(X, ⊤)] y) m = x * (ρ m).left.appTop y := by
    change (j m).left.appTop (E _) = _
    rw [hE,map_mul]
    change (j m ≫ prod.fst).left.appTop x * (j m ≫ prod.snd).left.appTop y = _
    rw [show j m ≫ prod.fst = 𝟙 Y from prod.lift_fst ..,
      show j m ≫ prod.snd = ρ m from prod.lift_snd ..]
    rfl
  refine ⟨{ G with commutes' := ?_ },hg⟩
  intro c
  funext m
  change G ((algebraMap Γ(X, ⊤) Γ(Y.left, ⊤) c) ⊗ₜ[Γ(X, ⊤)] 1) m = _
  rw [hg,map_one,mul_one]
  rfl
end Shear

theorem encode : Specs.GeoVolumeTwo.EtaFlatComparison.encode.{u} := by
  intro R _ _ _ C Z hZ _ _ M _ _ T _ e r s a Y ρ h Q
  apply encodeOfShear ρ h Q
  intro D t
  have := D.affine
  have := EtaLocSys.subcanonical (total Z T)
  have := EtaLocSys.subcanonical (pullback Z.hom D.p)
  exact affine_shear _ _ (EtaTorsor.baseChange (onProbe Z t) M Y ρ h).1

section Uniqueness
variable {W : (total Z T).Etale} {ρ : M → (Y ⟶ Y)} {σ : M → (W ⟶ W)}
  {Q : Quotients Y e a C} {N : Quotients W e a C} {d : Values C Z M r s T}

def transportB (Q : Quotients Y e a C) (N : Quotients W e a C) (t : D.overBase ⟶ T) :=
  (N.b D t).symm.trans (Q.b D t)

lemma carries_transport (t : D.overBase ⟶ T) {c : Coeff r s D.V}
    (b : D.E c ≃+ sections Y t) (b' : D.E c ≃+ sections W t)
    (l : Data Z M r s D) (h : Carries t ρ b l) (h' : Carries t σ b' l) :
    let u := b'.symm.trans b
    (∀ x y, u (x*y) = u x * u y) ∧ u 1 = 1 ∧
      (∀ z, u (inclusion W t z) = inclusion Y t z) ∧
      ∀ m x, u (translate t (σ m) x) = translate t (ρ m) (u x) := by
  obtain ⟨hc,h⟩ := h
  subst c
  obtain ⟨_,h'⟩ := h'
  obtain ⟨mul,one,str,act⟩ := h
  obtain ⟨mul',one',str',act'⟩ := h'
  dsimp only [AddEquiv.trans_apply] at *
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := b'.surjective x
    obtain ⟨y,rfl⟩ := b'.surjective y
    rw [← mul',b'.symm_apply_apply,b'.symm_apply_apply,b'.symm_apply_apply,mul]
  · rw [← one',b'.symm_apply_apply,one]
  · intro z
    rw [← str',b'.symm_apply_apply,str]
  · intro m x
    obtain ⟨x,rfl⟩ := b'.surjective x
    rw [← act',b'.symm_apply_apply,b'.symm_apply_apply,act]

lemma transport_nat (Q : Quotients Y e a C) (N : Quotients W e a C)
    (t : D.overBase ⟶ T) (v : F.overBase ⟶ T) (f : F.V ⟶ D.V)
    (h : f ≫ D.p = F.p) (k : f ≫ t.left = v.left) (x : sections W t) :
    (transition Y t v f h k).appTop (transportB Q N t x) =
      transportB Q N v ((transition W t v f h k).appTop x) := by
  obtain ⟨u,hu,g⟩ := Q.natural D F t v f h k
  obtain ⟨u',hu',g'⟩ := N.natural D F t v f h k
  have : u' = u := Units.ext (hu'.trans hu.symm)
  subst u'
  obtain ⟨x,rfl⟩ := (N.b D t).surjective x
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [transportB,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,g,g']

variable (h : Matches ρ Q d) (h' : Matches σ N d)

def transportRing (h : Matches ρ Q d) (h' : Matches σ N d) (t : D.overBase ⟶ T) :
    sections W t ⟶ sections Y t := CommRingCat.ofHom {
  (transportB Q N t).toAddMonoidHom with
  map_mul' := (carries_transport t _ _ _ (h D t) (h' D t)).1
  map_one' := (carries_transport t _ _ _ (h D t) (h' D t)).2.1 }

variable [IsFinite Z.hom] [IsFinite Y.hom] [IsFinite W.hom]
local instance affineSpaceLocal (t : D.overBase ⟶ T) : IsAffine (localSpace Y t) := by
  have := D.affine
  unfold localSpace
  infer_instance

def affineTransport (h : Matches ρ Q d) (h' : Matches σ N d) (t : D.overBase ⟶ T) :
    localSpace Y t ⟶ localSpace W t :=
  (localSpace Y t).isoSpec.hom ≫ Spec.map (transportRing h h' t) ≫ (localSpace W t).isoSpec.inv

lemma affineTransport_nat (t : D.overBase ⟶ T) (v : F.overBase ⟶ T) (f : F.V ⟶ D.V)
    (p : f ≫ D.p = F.p) (k : f ≫ t.left = v.left) :
    transition Y t v f p k ≫ affineTransport h h' t =
      affineTransport h h' v ≫ transition W t v f p k := by
  have eq : transportRing h h' t ≫ (transition Y t v f p k).appTop =
      (transition W t v f p k).appTop ≫ transportRing h h' v :=
    CommRingCat.hom_ext (RingHom.ext (transport_nat Q N t v f p k))
  unfold affineTransport
  rw [← Scheme.isoSpec_hom_naturality_assoc,Category.assoc,Category.assoc,
    ← Scheme.isoSpec_inv_naturality,← Spec.map_comp_assoc,← Spec.map_comp_assoc,eq]

lemma affineTransport_base (t : D.overBase ⟶ T) :
    affineTransport h h' t ≫ pullback.snd W.hom (onProbe Z t) =
      pullback.snd Y.hom (onProbe Z t) := by
  have := D.affine
  have eq : inclusion W t ≫ transportRing h h' t = inclusion Y t :=
    CommRingCat.hom_ext (RingHom.ext (carries_transport t _ _ _ (h D t) (h' D t)).2.2.1)
  unfold inclusion at eq
  unfold affineTransport
  rw [Category.assoc,Category.assoc,← Scheme.isoSpec_inv_naturality,
    ← Spec.map_comp_assoc,eq,Scheme.isoSpec_inv_naturality, Iso.hom_inv_id_assoc]

lemma affineTransport_inv (t : D.overBase ⟶ T) :
    affineTransport h h' t ≫ affineTransport h' h t = 𝟙 _ := by
  have eq : transportRing h' h t ≫ transportRing h h' t = 𝟙 _ := by
    ext x
    change transportB Q N t (transportB N Q t x) = x
    simp [transportB]
  unfold affineTransport
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,← Spec.map_comp_assoc,eq]
  simp

lemma affineTransport_act (t : D.overBase ⟶ T) (m : M) :
    ((Etale.change (onProbe Z t)).map (ρ m)).left ≫ affineTransport h h' t =
      affineTransport h h' t ≫ ((Etale.change (onProbe Z t)).map (σ m)).left := by
  have eq : translate t (σ m) ≫ transportRing h h' t =
      transportRing h h' t ≫ translate t (ρ m) :=
    CommRingCat.hom_ext (RingHom.ext ((carries_transport t _ _ _ (h D t) (h' D t)).2.2.2 m))
  suffices ∀ (f : localSpace Y t ⟶ localSpace Y t) (g : localSpace W t ⟶ localSpace W t),
      g.appTop ≫ transportRing h h' t = transportRing h h' t ≫ f.appTop →
      f ≫ affineTransport h h' t = affineTransport h h' t ≫ g from this _ _ eq
  clear eq
  intro f g eq
  unfold affineTransport
  rw [← Scheme.isoSpec_hom_naturality_assoc,Category.assoc,Category.assoc,
    ← Scheme.isoSpec_inv_naturality,← Spec.map_comp_assoc,← Spec.map_comp_assoc,eq]

section Gluing
variable {V : Scheme.{u}}
abbrev toZ (Z : Over (P (.of R)).left) (T : SchemeOverRing R) :=
  pullback.fst (Z.hom ≫ (P (.of R)).hom) T.hom
abbrev toT (Z : Over (P (.of R)).left) (T : SchemeOverRing R) :=
  pullback.snd (Z.hom ≫ (P (.of R)).hom) T.hom
abbrev pointP (Y : (total Z T).Etale) (l : V ⟶ Y.left) :=
  l ≫ Y.hom ≫ toZ Z T ≫ Z.hom

structure Small (C : Charts (.of R)) (Y : (total Z T).Etale) {V : Scheme.{u}} (l : V ⟶ Y.left) where
  affine : IsAffine V
  i : Fin 2
  inside : ⊤ ≤ pointP Y l ⁻¹ᵁ C.opens i

variable {l : V ⟶ Y.left}
def Small.probe (b : Small C Y l) : Probe C := ⟨V,b.affine,pointP Y l,b.i,b.inside⟩
def Small.param (b : Small C Y l) : b.probe.overBase ⟶ T :=
  Over.homMk (l ≫ Y.hom ≫ toT Z T) (by
    change _ = pointP Y l ≫ _
    simp only [pointP,toZ,toT,Category.assoc,← pullback.condition])

def Small.lift (b : Small C Y l) : V ⟶ localSpace Y b.param :=
  pullback.lift l (pullback.lift (l ≫ Y.hom ≫ toZ Z T) (𝟙 V) (by simp [probe,pointP])) (by
    apply pullback.hom_ext <;> simp [onProbe,param,toZ,toT])

omit [IsFinite Z.hom] [IsFinite Y.hom] in
lemma Small.fac (b : Small C Y l) (t : D.overBase ⟶ T) (g : V ⟶ localSpace Y t)
    (hg : g ≫ pullback.fst Y.hom (onProbe Z t) = l) :
    ∃ (f : b.probe.V ⟶ D.V) (p : f ≫ D.p = b.probe.p) (k : f ≫ t.left = b.param.left),
      b.lift ≫ transition Y t b.param f p k = g := by
  let z := g ≫ pullback.snd Y.hom (onProbe Z t)
  have w : l ≫ Y.hom = z ≫ onProbe Z t := by rw [← hg,Category.assoc,pullback.condition]; rfl
  refine ⟨z ≫ pullback.snd _ _,?_,?_,?_⟩
  · change _ = pointP Y l
    rw [pointP,← Category.assoc,w,Category.assoc]
    simp [onProbe,toZ,pullback.condition]
  · change _ = l ≫ Y.hom ≫ toT Z T
    rw [← Category.assoc l,w]
    simp [onProbe,toT]
  · apply pullback.hom_ext
    · simp [lift,transition,hg]
    · apply pullback.hom_ext
      · simp [lift,transition,← Category.assoc l,w,onProbe,toZ,z]
      · simp [lift,transition,z]

omit [IsFinite Z.hom] in
lemma smallCover (C : Charts (.of R)) (Y : (total Z T).Etale) (l : V ⟶ Y.left) :
    ∃ U : Scheme.OpenCover.{u,u} V, ∀ i, Nonempty (Small C Y (U.f i ≫ l)) := by
  have aux (x : V) : ∃ W : V.affineOpens, x ∈ W.val ∧
      Nonempty (Small C Y (W.val.ι ≫ l)) := by
    have hi : pointP Y l x ∈ ⨆ i, C.opens i := by rw [C.cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hi
    obtain ⟨W,hw,hxw,le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens
      (show x ∈ pointP Y l ⁻¹ᵁ C.opens i from hi)
    exact ⟨⟨W,hw⟩,hxw,⟨⟨hw,i,fun z _ => le z.property⟩⟩⟩
  choose W hx hw using aux
  let U : V.OpenCover := {
    I₀ := V
    X := fun x => (W x).val
    f := fun x => (W x).val.ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun x => ⟨x,⟨x,hx x⟩,rfl⟩,inferInstance⟩ }
  exact ⟨U,hw⟩

abbrev localFst (Y : (total Z T).Etale) (t : D.overBase ⟶ T) :=
  pullback.fst Y.hom (onProbe Z t)

def localMap (h : Matches ρ Q d) (h' : Matches σ N d) (t : D.overBase ⟶ T) :=
  affineTransport h h' t ≫ localFst W t

lemma localMap_fac (b : Small C Y l) (t : D.overBase ⟶ T)
    (g : V ⟶ localSpace Y t) (hg : g ≫ localFst Y t = l) :
    g ≫ localMap h h' t = b.lift ≫ localMap h h' b.param := by
  obtain ⟨f,p,k,rfl⟩ := b.fac t g hg
  unfold localMap
  rw [Category.assoc,← Category.assoc (transition ..),affineTransport_nat,Category.assoc]
  simp [transition,localFst]

lemma localMap_eq (t : D.overBase ⟶ T) (v : F.overBase ⟶ T)
    (g : V ⟶ localSpace Y t) (g' : V ⟶ localSpace Y v)
    (hg : g ≫ localFst Y t = g' ≫ localFst Y v) :
    g ≫ localMap h h' t = g' ≫ localMap h h' v := by
  obtain ⟨U,hu⟩ := smallCover C Y (g' ≫ localFst Y v)
  apply U.hom_ext
  intro i
  rw [← Category.assoc,← Category.assoc]
  exact (localMap_fac h h' (hu i).some t _ (by rw [Category.assoc,hg])).trans
    (localMap_fac h h' (hu i).some v _ (Category.assoc ..)).symm

lemma descend (h : Matches ρ Q d) (h' : Matches σ N d) :
    ∃ g : Y.left ⟶ W.left, ∀ (D : Probe C) (t : D.overBase ⟶ T),
      localFst Y t ≫ g = localMap h h' t := by
  obtain ⟨U,hu⟩ := smallCover C Y (𝟙 Y.left)
  simp only [Category.comp_id] at hu
  let b (i) := (hu i).some
  let m (i) := (b i).lift ≫ localMap h h' (b i).param
  have hf (i) : (b i).lift ≫ localFst Y (b i).param = U.f i := pullback.lift_fst ..
  have hm (i j) : pullback.fst (U.f i) (U.f j) ≫ m i = pullback.snd (U.f i) (U.f j) ≫ m j := by
    unfold m
    rw [← Category.assoc,← Category.assoc]
    apply localMap_eq
    rw [Category.assoc,Category.assoc,hf,hf,pullback.condition]
  refine ⟨U.glueMorphisms m hm,?_⟩
  intro D t
  apply Scheme.Cover.hom_ext (U.pullback₁ (localFst Y t))
  intro i
  change pullback.fst (localFst Y t) (U.f i) ≫ _ = pullback.fst _ _ ≫ _
  rw [← Category.assoc,pullback.condition,Category.assoc,U.ι_glueMorphisms]
  unfold m
  rw [← Category.assoc]
  apply localMap_eq
  rw [Category.assoc,hf,pullback.condition]

omit [IsFinite Z.hom] in
lemma probes_ext (C : Charts (.of R)) (Y : (total Z T).Etale) {S : Scheme.{u}}
    {f g : Y.left ⟶ S}
    (he : ∀ (D : Probe C) (t : D.overBase ⟶ T), localFst Y t ≫ f = localFst Y t ≫ g) : f = g := by
  obtain ⟨U,hu⟩ := smallCover C Y (𝟙 Y.left)
  simp only [Category.comp_id] at hu
  apply U.hom_ext
  intro i
  let b := (hu i).some
  have hf : b.lift ≫ localFst Y b.param = U.f i := pullback.lift_fst ..
  rw [← hf,Category.assoc,Category.assoc,he]

lemma descend_base {g : Y.left ⟶ W.left}
    (hg : ∀ (D : Probe C) (t : D.overBase ⟶ T), localFst Y t ≫ g = localMap h h' t) :
    g ≫ W.hom = Y.hom := by
  apply probes_ext C Y
  intro D t
  rw [← Category.assoc,hg,localMap,Category.assoc,localFst,localFst,pullback.condition,
    pullback.condition,← Category.assoc,affineTransport_base]

lemma descend_inv {g : Y.left ⟶ W.left} {f : W.left ⟶ Y.left}
    (hg : ∀ (D : Probe C) (t : D.overBase ⟶ T), localFst Y t ≫ g = localMap h h' t)
    (hf : ∀ (D : Probe C) (t : D.overBase ⟶ T), localFst W t ≫ f = localMap h' h t) :
    g ≫ f = 𝟙 _ := by
  apply probes_ext C Y
  intro D t
  rw [← Category.assoc,hg,localMap,Category.assoc,hf,localMap,← Category.assoc,
    affineTransport_inv,Category.id_comp]
  exact (Category.comp_id _).symm

lemma descend_act {g : Y.left ⟶ W.left}
    (hg : ∀ (D : Probe C) (t : D.overBase ⟶ T), localFst Y t ≫ g = localMap h h' t) (m : M) :
    (ρ m).left ≫ g = g ≫ (σ m).left := by
  apply probes_ext C Y
  intro D t
  have fac {A : (total Z T).Etale} (r : A ⟶ A) :
      localFst A t ≫ r.left = ((Etale.change (onProbe Z t)).map r).left ≫ localFst A t := by
    simp [localFst,Etale.change]
  rw [← Category.assoc,fac,Category.assoc,hg,← Category.assoc (localFst Y t),hg,
    localMap,← Category.assoc,affineTransport_act,Category.assoc,Category.assoc,fac (σ m)]
end Gluing

theorem uniqueness : Specs.GeoVolumeTwo.EtaFlatComparison.uniqueness.{u} := by
  intro R _ _ _ C Z hZ _ _ M _ _ T _ e r s a d _ Y W ρ σ hy hw
  obtain ⟨ty,Q,h⟩ := hy
  obtain ⟨tw,N,h'⟩ := hw
  have := ty.1
  have := tw.1
  obtain ⟨g,hg⟩ := descend h h'
  obtain ⟨f,hf⟩ := descend h' h
  exact ⟨MorphismProperty.Over.isoMk ⟨g,f,descend_inv h h' hg hf,descend_inv h' h hf hg⟩
    (descend_base h h' hg),fun m => MorphismProperty.Over.Hom.ext (descend_act h h' hg m)⟩
end Uniqueness

end GeoVolumeTwo.EtaFlatLift

namespace GeoVolumeTwo.EtaFlatLift.Decoding
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
  {T : SchemeOverRing R} {M : Type u} [Group M] {r s : ℕ} {e : ℤ}

abbrev L (T : SchemeOverRing R) := pullback (P (.of R)).hom T.hom
abbrev p (T : SchemeOverRing R) := pullback.fst (P (.of R)).hom T.hom
abbrev q (T : SchemeOverRing R) := pullback.snd (P (.of R)).hom T.hom
def lineProj (Z : Over (P (.of R)).left) (T : SchemeOverRing R) : total Z T ⟶ L T :=
  pullback.lift (pullback.fst _ _ ≫ Z.hom) (pullback.snd _ _) (by rw [Category.assoc,pullback.condition])

structure Test (C : Charts (.of R)) (T : SchemeOverRing R) where
  D : Probe C
  t : D.overBase ⟶ T

namespace Test
variable {A B E : Test C T}
def pt (A : Test C T) : A.D.V ⟶ L T :=
  pullback.lift A.D.p A.t.left (Over.w A.t).symm

structure Map (B A : Test C T) where
  f : B.D.V ⟶ A.D.V
  w : f ≫ A.pt = B.pt

def id (A : Test C T) : Map A A := ⟨𝟙 _,Category.id_comp _⟩
def Map.comp (g : Map E B) (f : Map B A) : Map E A :=
  ⟨g.f ≫ f.f, by rw [Category.assoc,f.w,g.w]⟩
@[ext] lemma Map.ext {f g : Map B A} (h : f.f = g.f) : f = g := by cases f; cases g; congr
lemma Map.p (f : Map B A) : f.f ≫ A.D.p = B.D.p := by
  simpa [pt] using congrArg (· ≫ Decoding.p T) f.w
lemma Map.t (f : Map B A) : f.f ≫ A.t.left = B.t.left := by
  simpa [pt] using congrArg (· ≫ q T) f.w

abbrev base (Z : Over (P (.of R)).left) (A : Test C T) := pullback Z.hom A.D.p
abbrev proj (Z : Over (P (.of R)).left) (A : Test C T) := pullback.snd Z.hom A.D.p
def mapBase (Z : Over (P (.of R)).left) (f : Map B A) : base Z B ⟶ base Z A :=
  pullback.lift (pullback.fst _ _) (proj Z B ≫ f.f)
    (by rw [Category.assoc,f.p,pullback.condition])
@[reassoc (attr := simp)] lemma mapBase_on (f : Map B A) :
    mapBase Z f ≫ onProbe Z A.t = onProbe Z B.t := by
  apply pullback.hom_ext <;> simp [mapBase,proj,onProbe,f.t]

lemma mapBase_pb (f : Map B A) : IsPullback (mapBase Z f) (proj Z B) (proj Z A) f.f := by
  apply IsPullback.of_right _ (by simp [mapBase,proj]) (IsPullback.of_hasPullback Z.hom A.D.p)
  simp only [mapBase,pullback.lift_fst,f.p]
  exact .of_hasPullback _ _

lemma on_pb (Z : Over (P (.of R)).left) (A : Test C T) :
    IsPullback (onProbe Z A.t) (proj Z A) (lineProj Z T) A.pt := by
  have hp : IsPullback (pullback.fst (Z.hom ≫ (P (.of R)).hom) T.hom)
      (lineProj Z T) Z.hom (p T) := by
    apply IsPullback.of_bot _ (by simp [lineProj]) (IsPullback.of_hasPullback (P (.of R)).hom T.hom)
    simp only [lineProj,pullback.lift_snd]
    exact .of_hasPullback _ _
  apply IsPullback.of_right _ _ hp
  · simp only [onProbe,pullback.lift_fst,pt,p,pullback.lift_fst]
    exact .of_hasPullback _ _
  · apply pullback.hom_ext <;> simp [onProbe,proj,lineProj,pt,pullback.condition]

end Test

abbrev Patch (C : Charts (.of R)) (T : SchemeOverRing R) :=
  {U : (L T).Opens // IsAffineOpen U ∧ ∃ i, U ≤ p T ⁻¹ᵁ C.opens i}

def patch (U : Patch C T) : Test C T where
  D := ⟨_,U.property.1,U.val.ι ≫ p T,U.property.2.choose,fun x _ => U.property.2.choose_spec x.property⟩
  t := Over.homMk (U.val.ι ≫ q T) (by
    change _ = (U.val.ι ≫ p T) ≫ _
    rw [Category.assoc,Category.assoc,pullback.condition])

@[simp] lemma patch_pt (U : Patch C T) : (patch U).pt = U.val.ι := by
  apply pullback.hom_ext <;> simp [Test.pt,patch,p,q]

def inc {U V : Patch C T} (h : U ≤ V) : Test.Map (patch U) (patch V) :=
  ⟨(L T).homOfLE h,by simp⟩

instance patch_open (U : Patch C T) : IsOpenImmersion (onProbe Z (patch U).t) := by
  have h := Test.on_pb Z (patch U)
  rw [patch_pt] at h
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip inferInstance

lemma patch_range (U : Patch C T) (z : total Z T) :
    z ∈ Set.range (onProbe Z (patch U).t) ↔ lineProj Z T z ∈ U.val := by
  have h := Test.on_pb Z (patch U)
  rw [patch_pt] at h
  constructor
  · rintro ⟨x,rfl⟩
    rw [← Scheme.Hom.comp_apply,h.w]
    exact (Test.proj Z (patch U) x).property
  · intro hz
    obtain ⟨y,hy,-⟩ := Scheme.exists_preimage_of_isPullback h z ⟨_,hz⟩ rfl
    exact ⟨y,hy⟩

variable [IsAffine T.left]
lemma separated_line : (L T).IsSeparated := by
  have : IsProper (P (.of R)).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ _
  constructor
  rw [← terminal.comp_from (q T)]
  infer_instance

def main (C : Charts (.of R)) (T : SchemeOverRing R) [IsAffine T.left] (i : Fin 2) : Patch C T :=
  ⟨p T ⁻¹ᵁ C.opens i,by
    obtain ⟨e,-⟩ := C.affineCoordinates i
    have ha : IsAffineOpen (C.opens i) := IsAffine.of_isIso (C.affineIso i ≪≫ e).hom
    have : IsAffineHom (p T) := MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ (inferInstanceAs (IsAffineHom (show T.left ⟶ Spec (.of R) from T.hom)))
    exact ha.preimage _,i,le_rfl⟩

def meet (U V : Patch C T) : Patch C T :=
  ⟨U.val ⊓ V.val,by
    have := separated_line (T := T)
    exact U.property.1.inf V.property.1,U.property.2.choose,inf_le_left.trans U.property.2.choose_spec⟩

def patches (C : Charts (.of R)) (Z : Over (P (.of R)).left) (T : SchemeOverRing R) [IsAffine T.left] :
    (total Z T).OpenCover where
  I₀ := Patch C T
  X U := Test.base Z (patch U)
  f U := onProbe Z (patch U).t
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z => ?_,fun U => patch_open U⟩
    have hz : p T (lineProj Z T z) ∈ ⨆ i, C.opens i := by rw [C.cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    exact ⟨main C T i,(patch_range (main C T i) z).mpr hi⟩

instance patchOrder : PartialOrder (patches C Z T).I₀ := inferInstanceAs (PartialOrder (Patch C T))

instance patchDirected : Scheme.Cover.LocallyDirected (patches C Z T) where
  trans {U V} h := Test.mapBase Z (inc (leOfHom h))
  trans_id U := by
    apply (cancel_mono (onProbe Z (patch U).t)).mp
    rw [Test.mapBase_on]; exact (Category.id_comp _).symm
  trans_comp {U V W} h k := by
    apply (cancel_mono (onProbe Z (patch W).t)).mp
    simp only [Category.assoc,Test.mapBase_on]
  w h := Test.mapBase_on _
  directed {U V} x := by
    let g := (patches C Z T).f
    let z := (pullback.fst (g U) (g V) ≫ g U) x
    have hu : z ∈ Set.range (g U) := ⟨_,rfl⟩
    have hv : z ∈ Set.range (g V) :=
      ⟨pullback.snd (g U) (g V) x, (congr($(pullback.condition (f := g U) (g := g V)) x)).symm⟩
    let W := meet U V
    have hz : lineProj Z T z ∈ W.val := ⟨(patch_range U z).mp hu,(patch_range V z).mp hv⟩
    obtain ⟨w,hw⟩ := (patch_range W z).mpr hz
    refine ⟨W,homOfLE (show W ≤ U from inf_le_left (a := U.val) (b := V.val)),
      homOfLE (show W ≤ V from inf_le_right (a := U.val) (b := V.val)),w,?_⟩
    apply (pullback.fst (g U) (g V) ≫ g U).injective
    rw [← Scheme.Hom.comp_apply,pullback.lift_fst_assoc]
    exact (congr($(Test.mapBase_on (Z := Z) (inc (show W ≤ U from inf_le_left
      (a := U.val) (b := V.val)))) w)).trans hw
  property_trans {U V} h := by
    have := patch_open (Z := Z) U
    have := patch_open (Z := Z) V
    have : IsOpenImmersion (Test.mapBase Z (inc (leOfHom h)) ≫ onProbe Z (patch V).t) := by
      rw [Test.mapBase_on]; infer_instance
    exact IsOpenImmersion.of_comp _ (onProbe Z (patch V).t)

structure Family (C : Charts (.of R)) (Z : Over (P (.of R)).left) (T : SchemeOverRing R) where
  X : Test C T → Scheme.{u}
  π (A) : X A ⟶ Test.base Z A
  tr {B A} (f : Test.Map B A) : X B ⟶ X A
  pb {B A} (f : Test.Map B A) : IsPullback (tr f) (π B) (π A) (Test.mapBase Z f)
  id (A) : tr (Test.id A) = 𝟙 _
  comp {E B A} (g : Test.Map E B) (f : Test.Map B A) :
    tr (g.comp f) = tr g ≫ tr f

namespace Family
variable (F : Family C Z T)
def glue : Scheme.Cover.RelativeGluingData (patches C Z T) where
  functor := {
    obj U := F.X (patch U)
    map h := F.tr (inc (leOfHom h))
    map_id U := by
      rw [← F.id]
      congr 1
      ext
      simp [inc,Test.id]
      rfl
    map_comp h k := by
      rw [← F.comp]
      congr 1
      ext
      simp [inc,Test.Map.comp] }
  natTrans := { app U := F.π (patch U)
                naturality _ _ h := (F.pb (inc (leOfHom h))).w }
  equifibered := fun _ _ h => F.pb (inc (leOfHom h))

abbrev Y := F.glue.glued
abbrev hom : F.Y ⟶ total Z T := F.glue.toBase
abbrev incl (U : Patch C T) : F.X (patch U) ⟶ F.Y := colimit.ι F.glue.functor U
lemma incl_pb (U : Patch C T) :
    IsPullback (F.incl U) (F.π (patch U)) F.hom (onProbe Z (patch U).t) :=
  (F.glue.isPullback_natTrans_ι_toBase U).flip

variable {A B : Test C T} {U V : Patch C T}

lemma incl_nat (h : U ≤ V) : F.tr (inc h) ≫ F.incl V = F.incl U :=
  colimit.w F.glue.functor (homOfLE h)

omit [IsAffine T.left] in
lemma factor (A : Test C T) (U : Patch C T) :
    Nonempty (Test.Map A (patch U)) ↔ Set.range A.pt ⊆ (U.val : Set (L T)) := by
  rw [← Scheme.Opens.range_ι]
  constructor
  · rintro ⟨f⟩
    rw [← f.w,patch_pt]
    exact fun _ ⟨x,h⟩ => ⟨f.f x,h⟩
  · intro h
    exact ⟨⟨IsOpenImmersion.lift U.val.ι A.pt h,by rw [patch_pt,IsOpenImmersion.lift_fac]⟩⟩

lemma factor_main (A : Test C T) : Nonempty (Test.Map A (patch (main C T A.D.i))) := by
  apply (factor ..).mpr
  rintro _ ⟨x,rfl⟩
  change p T (A.pt x) ∈ C.opens A.D.i
  rw [← Scheme.Hom.comp_apply,Test.pt,p,pullback.lift_fst]
  exact A.D.inside (show x ∈ (⊤ : A.D.V.Opens) from trivial)

omit [IsAffine T.left] in
lemma factor_unique (f g : Test.Map A (patch U)) : f = g := by
  apply Test.Map.ext
  have : Mono (patch U).pt := by rw [patch_pt]; infer_instance
  rw [← cancel_mono (patch U).pt,f.w,g.w]

lemma independent (f : Test.Map A (patch U)) (g : Test.Map A (patch V)) :
    F.tr f ≫ F.incl U = F.tr g ≫ F.incl V := by
  let W := meet U V
  have hu : W ≤ U := inf_le_left (a := U.val) (b := V.val)
  have hv : W ≤ V := inf_le_right (a := U.val) (b := V.val)
  obtain ⟨k⟩ := (factor A W).mpr (fun x hx =>
    ⟨(factor A U).mp ⟨f⟩ hx,(factor A V).mp ⟨g⟩ hx⟩)
  rw [factor_unique f (k.comp (inc hu)),factor_unique g (k.comp (inc hv)),
    F.comp,F.comp,Category.assoc,Category.assoc,F.incl_nat,F.incl_nat]

def ι (A : Test C T) : F.X A ⟶ F.Y :=
  F.tr (factor_main A).some ≫ F.incl _

lemma ι_nat (f : Test.Map B A) : F.tr f ≫ F.ι A = F.ι B := by
  unfold ι
  rw [← Category.assoc,← F.comp]
  exact F.independent _ _

lemma ι_pb (A : Test C T) :
    IsPullback (F.ι A) (F.π A) F.hom (onProbe Z A.t) := by
  have h := (F.pb (factor_main A).some).paste_horiz (F.incl_pb _)
  rw [Test.mapBase_on] at h
  exact h

lemma local_property (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : ∀ A, P (F.π A)) : P F.hom := by
  apply IsZariskiLocalAtTarget.of_openCover (patches C Z T)
  intro i
  let E := (F.incl_pb i).isoPullback
  rw [← P.cancel_left_of_respectsIso E.hom]
  change P (E.hom ≫ pullback.snd F.hom (onProbe Z (patch i).t))
  rw [IsPullback.isoPullback_hom_snd]
  exact h _

structure Action (M : Type u) [Group M] where
  act (A : Test C T) (m : M) : F.X A ⟶ F.X A
  overBaseMap (A : Test C T) (m) : act A m ≫ F.π A = F.π A
  natural {B A : Test C T} (f : Test.Map B A) (m) : F.tr f ≫ act A m = act B m ≫ F.tr f
  laws (A : Test C T) : RightLaws (act A)

namespace Action
variable {F} (a : F.Action M)
def global (m : M) : F.Y ⟶ F.Y :=
  colimit.desc F.glue.functor {
    pt := F.Y
    ι := { app U := a.act (patch U) m ≫ F.incl U
           naturality := by
             intro U V h
             change F.tr (inc (leOfHom h)) ≫ a.act (patch V) m ≫ F.incl V =
               (a.act (patch U) m ≫ F.incl U) ≫ 𝟙 _
             rw [← Category.assoc,a.natural,Category.assoc,F.incl_nat,Category.comp_id] } }

lemma incl_global (m : M) (U : Patch C T) :
    F.incl U ≫ a.global m = a.act (patch U) m ≫ F.incl U := colimit.ι_desc ..

lemma ι_global (m : M) (A : Test C T) :
    F.ι A ≫ a.global m = a.act A m ≫ F.ι A := by
  unfold ι
  rw [Category.assoc,a.incl_global,← Category.assoc,a.natural,Category.assoc]

lemma global_over (m : M) : a.global m ≫ F.hom = F.hom := by
  apply colimit.hom_ext
  intro U
  change F.incl U ≫ _ = F.incl U ≫ _
  rw [← Category.assoc,a.incl_global,Category.assoc,(F.incl_pb U).w,← Category.assoc,a.overBaseMap]

lemma global_laws : RightLaws a.global := by
  constructor
  · apply colimit.hom_ext
    intro U
    change F.incl U ≫ _ = F.incl U ≫ _
    rw [a.incl_global,(a.laws _).1,Category.id_comp,Category.comp_id]
  · intro m n
    apply colimit.hom_ext
    intro U
    change F.incl U ≫ _ = F.incl U ≫ _
    rw [a.incl_global,(a.laws _).2,← Category.assoc (F.incl U),a.incl_global,
      Category.assoc,Category.assoc,a.incl_global]
end Action
end Family
end GeoVolumeTwo.EtaFlatLift.Decoding
open scoped TensorProduct
namespace GeoVolumeTwo.EtaFlatLift.Decoding
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {X Y S U V W : Scheme.{u}} {M : Type u}

def Partition (j : M → (X ⟶ Y)) : Prop :=
  (∀ z : Y, ∃ m x, j m x = z) ∧ ∀ m n x y, j m x = j n y → m = n

def Split (p : X ⟶ S) (a : M → (X ⟶ X)) : Prop :=
  ∃ (P : Scheme.{u}) (l r : P ⟶ X), IsPullback l r p p ∧
    ∃ j : M → (X ⟶ P), Partition j ∧ (∀ m, j m ≫ l = 𝟙 X) ∧ ∀ m, j m ≫ r = a m

lemma split_spec [Finite M] {A B : CommRingCat.{u}} [Algebra A B] (a : M → B →ₐ[A] B)
    (e : B ⊗[A] B ≃ₐ[A] (M → B)) (he : ∀ x y m, e (x ⊗ₜ[A] y) m = x * a m y) :
    Split (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (fun m => Spec.map (CommRingCat.ofHom (a m).toRingHom)) := by
  have h := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B B)
  let i := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  let j : M → (Spec B ⟶ Spec (.of (M → B))) :=
    fun m => Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : M => B) m))
  have hj : Partition j := by
    have ht := PrimeSpectrum.sigmaToPi_bijective (fun _ : M => B)
    constructor
    · intro z
      obtain ⟨⟨m,x⟩,hz⟩ := ht.2 z
      exact ⟨m,x,hz⟩
    · intro m n x y eq
      exact congrArg Sigma.fst (ht.1 (a₁ := ⟨m,x⟩) (a₂ := ⟨n,y⟩) eq)
  refine ⟨_,_,_,h,fun m => j m ≫ i.hom,⟨?_,?_⟩,?_,?_⟩
  · intro z
    obtain ⟨w,rfl⟩ := i.hom.surjective z
    obtain ⟨m,x,rfl⟩ := hj.1 w
    exact ⟨m,x,rfl⟩
  · intro m n x y eq
    exact hj.2 m n x y (i.hom.isClosedEmbedding.injective eq)
  · intro m
    let l : B ⟶ CommRingCat.of (B ⊗[A] B) :=
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
    let g : CommRingCat.of (M → B) ⟶ B := CommRingCat.ofHom (Pi.evalRingHom (fun _ : M => B) m)
    change (Spec.map g ≫ Spec.map e.toRingEquiv.toCommRingCatIso.hom) ≫ Spec.map l = _
    rw [← Spec.map_comp,← Spec.map_comp,← Spec.map_id]
    congr 1
    ext x
    change e (x ⊗ₜ[A] 1) m = x
    rw [he,map_one,mul_one]
  · intro m
    let r : B ⟶ CommRingCat.of (B ⊗[A] B) :=
      CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
    let g : CommRingCat.of (M → B) ⟶ B := CommRingCat.ofHom (Pi.evalRingHom (fun _ : M => B) m)
    change (Spec.map g ≫ Spec.map e.toRingEquiv.toCommRingCatIso.hom) ≫ Spec.map r = _
    rw [← Spec.map_comp,← Spec.map_comp]
    congr 1
    ext x
    change e (1 ⊗ₜ[A] x) m = a m x
    rw [he,one_mul]

lemma split_iso {p : X ⟶ S} {a : M → (X ⟶ X)} (h : Split p a)
    (i : S ≅ U) : Split (p ≫ i.hom) a := by
  obtain ⟨P,l,r,hp,hj⟩ := h
  refine ⟨P,l,r,?_,hj⟩
  exact hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) i (by simp) (by simp)
    (by simp) (by simp)

lemma partition_of_local {p : X ⟶ S} {a : M → (X ⟶ X)}
    {l r : Y ⟶ X} (hy : IsPullback l r p p)
    (j : M → (X ⟶ Y)) (jl : ∀ m, j m ≫ l = 𝟙 X) (jr : ∀ m, j m ≫ r = a m)
    (localData : ∀ x : X, ∃ (U V : Scheme.{u}) (u : U ⟶ S) (v : V ⟶ X) (q : V ⟶ U),
      IsOpenImmersion v ∧ x ∈ Set.range v ∧ IsPullback v q p u ∧
      ∃ b : M → (V ⟶ V), Split q b ∧ ∀ m, b m ≫ v = v ≫ a m) :
    Partition j := by
  have aux (x : X) : ∃ (V W : Scheme.{u}) (v : V ⟶ X) (k : W ⟶ Y) (s : W ⟶ V)
      (J : M → (V ⟶ W)), IsPullback k s l v ∧ Function.Injective k ∧ x ∈ Set.range v ∧
      Partition J ∧ ∀ m, J m ≫ k = v ≫ j m := by
    obtain ⟨U,V,u,v,q,hv,hx,h,b,⟨W,s,t,hw,J,hJ,hs,ht⟩,hb⟩ := localData x
    let k := hy.lift (s ≫ v) (t ≫ v) (by rw [Category.assoc,Category.assoc,h.w,
      ← Category.assoc,← Category.assoc,hw.w])
    have hk : IsPullback k s l v := by
      apply IsPullback.of_right _ (hy.lift_fst ..) hy.flip
      rw [show k ≫ r = t ≫ v from hy.lift_snd ..,h.w]
      exact hw.flip.paste_horiz h
    have : IsOpenImmersion k := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hk.flip hv
    refine ⟨V,W,v,k,s,J,hk,k.injective,hx,hJ,fun m => ?_⟩
    apply hy.hom_ext
    · rw [Category.assoc,Category.assoc,hk.w,← Category.assoc,hs,jl,Category.id_comp,Category.comp_id]
    · rw [Category.assoc,Category.assoc,show k ≫ r = t ≫ v from hy.lift_snd ..,
        ← Category.assoc,ht,jr,hb]
  constructor
  · intro y
    obtain ⟨V,W,v,k,s,J,hk,_,⟨x,hx⟩,hJ,hj⟩ := aux (l y)
    obtain ⟨w,rfl,-⟩ := Scheme.exists_preimage_of_isPullback hk y x hx.symm
    obtain ⟨m,z,rfl⟩ := hJ.1 w
    exact ⟨m,v z,(congr($(hj m) z)).symm⟩
  · intro m n x y h
    have ex : x = y := by
      have w := congrArg l h
      rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,jl,jl] at w
      exact w
    subst y
    obtain ⟨V,W,v,k,s,J,_,hinj,⟨z,rfl⟩,hJ,hj⟩ := aux x
    exact hJ.2 m n z z (hinj ((congr($(hj m) z)).trans (h.trans (congr($(hj n) z)).symm)))

lemma partition_glue (j : M → (X ⟶ Y)) [∀ m, IsOpenImmersion (j m)]
    (hj : Partition j) (f : M → (X ⟶ S)) :
    ∃! g : Y ⟶ S, ∀ m, j m ≫ g = f m := by
  let U : Y.OpenCover := {
    I₀ := M
    X := fun _ => X
    f := j
    mem₀ := by rw [Scheme.presieve₀_mem_precoverage_iff]; exact ⟨hj.1,inferInstance⟩ }
  have hf : ∀ m n, pullback.fst (j m) (j n) ≫ f m = pullback.snd (j m) (j n) ≫ f n := by
    intro m n
    by_cases h : m = n
    · subst n
      rw [(cancel_mono (j m)).mp (pullback.condition (f := j m) (g := j m))]
    · have : IsEmpty ↥(pullback (j m) (j n)) :=
        ⟨fun z => h (hj.2 m n _ _ congr($(pullback.condition (f := j m) (g := j n)) z))⟩
      exact isInitialOfIsEmpty.hom_ext _ _
  refine ⟨U.glueMorphisms f hf,U.ι_glueMorphisms f hf,fun g hg => U.hom_ext _ _ fun m => ?_⟩
  exact (hg m).trans (U.ι_glueMorphisms f hf m).symm

lemma partition_iso (j : M → (X ⟶ Y)) (k : M → (X ⟶ S)) [∀ m, IsOpenImmersion (j m)]
    [∀ m, IsOpenImmersion (k m)] (hj : Partition j) (hk : Partition k) :
    ∃ e : Y ≅ S, ∀ m, j m ≫ e.hom = k m := by
  obtain ⟨f,hf,_⟩ := partition_glue j hj k
  obtain ⟨g,hg,_⟩ := partition_glue k hk j
  exact ⟨⟨f,g,(partition_glue j hj j).unique (fun m => by rw [← Category.assoc,hf,hg])
    (fun _ => Category.comp_id _),(partition_glue k hk k).unique
    (fun m => by rw [← Category.assoc,hg,hf]) (fun _ => Category.comp_id _)⟩,hf⟩

lemma shear_of_partition [Group M] (Y : X.Etale) (a : M → (Y ⟶ Y))
    (D : Sheets X M) (ha : Partition (fun m => (prod.lift (𝟙 Y) (a m)).left)) :
    ∃ e : Y ⨯ D.G ≅ Y ⨯ Y, e.hom ≫ prod.fst = prod.fst ∧
      ∀ m, prod.lift (𝟙 Y) (D.label Y m) ≫ e.hom ≫ prod.snd = a m := by
  let j := fun m => (prod.lift (𝟙 Y) (D.label Y m)).left
  let k := fun m => (prod.lift (𝟙 Y) (a m)).left
  have hj : Partition j := by
    refine ⟨graph_cover Y D,?_⟩
    intro m n x y h
    have w : (prod.lift (𝟙 Y) (D.label Y m) ≫ prod.snd).left x =
        (prod.lift (𝟙 Y) (D.label Y n) ≫ prod.snd).left y :=
      congrArg (prod.snd : Y ⨯ D.G ⟶ D.G).left h
    simp only [prod.lift_snd] at w
    exact D.disjoint m n ((D.t.from Y).left x) ((D.t.from Y).left y) w
  have opn {G : X.Etale} (b : Y ⟶ G) : IsOpenImmersion (prod.lift (𝟙 Y) b).left := by
    have := fst_etale Y G
    exact open_section _ (prod.fst : Y ⨯ G ⟶ Y).left
      (congrArg (fun f : Y ⟶ Y => f.left) (prod.lift_fst (𝟙 Y) b))
  have : ∀ m, IsOpenImmersion (j m) := fun _ => opn _
  have : ∀ m, IsOpenImmersion (k m) := fun _ => opn _
  obtain ⟨E,hE⟩ := partition_iso j k hj ha
  have fst : E.hom ≫ (prod.fst : Y ⨯ Y ⟶ Y).left = (prod.fst : Y ⨯ D.G ⟶ Y).left := by
    apply (partition_glue j hj (fun _ => 𝟙 Y.left)).unique
    · intro m
      rw [← Category.assoc,hE]
      exact congrArg (fun f : Y ⟶ Y => f.left) (prod.lift_fst (𝟙 Y) (a m))
    · intro m
      exact congrArg (fun f : Y ⟶ Y => f.left) (prod.lift_fst (𝟙 Y) (D.label Y m))
  have overBaseMap : E.hom ≫ (Y ⨯ Y).hom = (Y ⨯ D.G).hom := by
    rw [← MorphismProperty.Over.w (prod.fst : Y ⨯ Y ⟶ Y),← Category.assoc,fst,
      MorphismProperty.Over.w]
  let e : Y ⨯ D.G ≅ Y ⨯ Y := MorphismProperty.Over.isoMk E overBaseMap
  refine ⟨e,MorphismProperty.Over.Hom.ext fst,?_⟩
  intro m
  have he : prod.lift (𝟙 Y) (D.label Y m) ≫ e.hom = prod.lift (𝟙 Y) (a m) :=
    MorphismProperty.Over.Hom.ext (hE m)
  rw [← Category.assoc,he,prod.lift_snd]

variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
  {T : SchemeOverRing R} [IsAffine T.left] [Group M]

namespace Family
structure Good (F : Family C Z T) (a : F.Action M) : Prop where
  finite (A) : IsFinite (F.π A)
  etale (A) : Etale (F.π A)
  surj (A) : Surjective (F.π A)
  split (A) : Split (F.π A) (a.act A)

namespace Good
variable {F : Family C Z T} {a : F.Action M} (h : Good F a)

def obj : (total Z T).Etale :=
  MorphismProperty.Over.mk ⊤ F.hom (F.local_property (@AlgebraicGeometry.Etale) h.etale)

def act (m : M) : h.obj ⟶ h.obj :=
  MorphismProperty.Over.homMk (a.global m) (a.global_over m)

lemma torsor (D : Sheets (total Z T) M) : SchemeTorsor h.obj h.act := by
  refine ⟨F.local_property (@IsFinite) h.finite,F.local_property (@Surjective) h.surj,
    ⟨MorphismProperty.Over.Hom.ext a.global_laws.1,
     fun m n => MorphismProperty.Over.Hom.ext (a.global_laws.2 m n)⟩,D,?_⟩
  apply shear_of_partition
  apply partition_of_local (a := a.global) (etale_prod_pb h.obj h.obj)
    _ (fun m => congrArg (fun g : h.obj ⟶ h.obj => g.left) (prod.lift_fst (𝟙 h.obj) (h.act m)))
    (fun m => congrArg (fun g : h.obj ⟶ h.obj => g.left) (prod.lift_snd (𝟙 h.obj) (h.act m)))
  intro x
  obtain ⟨U,y,hy⟩ := F.glue.cover.exists_eq x
  exact ⟨_,_,_,F.incl U,_,F.glue.cover.map_prop U,⟨y,hy⟩,F.incl_pb U,_,h.split _,
    fun m => (a.incl_global m U).symm⟩
end Good
end Family
end GeoVolumeTwo.EtaFlatLift.Decoding
namespace GeoVolumeTwo.EtaFlatLift
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace Decoding
variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
  {T : SchemeOverRing R} {M : Type u} [Group M] {r s : ℕ} {e : ℤ}
  {A B E : Test C T} {a : Coeff r s T.left} {d : Values C Z M r s T}

abbrev Test.Q (A : Test C T) (a : Coeff r s T.left) := A.D.E (coeffPull A.t.left a)

structure Transport (C : Charts (.of R)) (e : ℤ) (a : Coeff r s T.left) where
  tr {B A : Test C T} (f : Test.Map B A) :
    letI := f.f.appTop.hom.toAlgebra
    letI : Module A.D.ring (B.Q a) := Module.compHom _ f.f.appTop.hom
    A.Q a →ₗ[A.D.ring] B.Q a
  bc {B A : Test C T} (f : Test.Map B A) :
    letI := f.f.appTop.hom.toAlgebra
    letI : Module A.D.ring (B.Q a) := Module.compHom _ f.f.appTop.hom
    letI : IsScalarTower A.D.ring B.D.ring (B.Q a) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange B.D.ring (tr f)
  gen {B A : Test C T} (f : Test.Map B A) :
    ∃ u : B.D.ringˣ, (u : B.D.ring) = B.D.coord A.D.i ∧ ∀ v : Fin r → A.D.ring,
      tr f (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk (fun j => (↑(u ^ e) : B.D.ring) * f.f.appTop (v j))
  id (A : Test C T) (x : A.Q a) : tr (Test.id A) x = x
  comp {E B A : Test C T} (g : Test.Map E B) (f : Test.Map B A) (x : A.Q a) :
    tr (g.comp f) x = tr g (tr f x)

lemma frame_exists {D : Probe C} (l : Data Z M r s D) (hl : l.Laws) (ht : l.Torsor)
    {c : Coeff r s D.V} (hc : l.a = c) :
    ∃ L : FramedRing Z M D c, L.data = l := by
  subst c
  obtain ⟨S,alg,b,ρ,mul,one,str,act,fin,flat,et,sh⟩ := ht
  have sc (t : D.ring) (x : D.E l.a) :
      b (t • x) = algebraMap (D.alg Z) S ((pullback.snd Z.hom D.p).appTop t) * b x := by
    rw [← str,← mul]
    have he := l.linear t 1
    rw [mul_one,hl.2.2.2.1] at he
    rw [he,map_smul l.mul]
    change _ = b (t • l.mul l.one x)
    rw [hl.2.2.1]
  have hi (x : S) : ρ 1 x = x := by
    obtain ⟨x,rfl⟩ := b.surjective x
    rw [← act,hl.2.2.2.2.2.2.2.1]
  have hm (m n : M) (x : S) : ρ (m*n) x = ρ m (ρ n x) := by
    obtain ⟨x,rfl⟩ := b.surjective x
    rw [← act,← act,← act,hl.2.2.2.2.2.2.2.2]
  refine ⟨⟨S,alg,b,sc,ρ,hi,hm,fin,flat,et,sh⟩,?_⟩
  cases l
  unfold FramedRing.data
  congr 1
  · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    exact b.symm_apply_eq.mpr (mul x y).symm
  · exact b.symm_apply_eq.mpr one.symm
  · ext z
    exact b.symm_apply_eq.mpr (str z).symm
  · funext m
    apply LinearMap.ext; intro x
    exact b.symm_apply_eq.mpr (act m x).symm

structure Rings (C : Charts (.of R)) (Z : Over (P (.of R)).left) (M : Type u) [Group M]
    (e : ℤ) (a : Coeff r s T.left) extends Transport C e a where
  L (A : Test C T) : FramedRing Z M A.D (coeffPull A.t.left a)
  compat {B A : Test C T} (f : Test.Map B A) :
    (L A).data.Compatible e (L B).data f.f f.p

lemma rings_exists (h : Valid e a d) (tr : Transport C e a) :
    ∃ K : Rings C Z M e a, ∀ A, (K.L A).data = d A.D A.t := by
  choose L hl using fun A : Test C T =>
    frame_exists _ (h.2.2.1 A.D A.t) (h.2.2.2 A.D A.t) (h.2.1.1 A.D A.t)
  refine ⟨⟨tr,L,?_⟩,hl⟩
  intro B A f
  rw [hl,hl]
  exact h.2.1.2 _ _ _ _ _ _ f.t

namespace Rings
variable (K : Rings C Z M e a)

abbrev S (A : Test C T) := (K.L A).B
def str (A : Test C T) : A.D.alg Z ⟶ K.S A :=
  letI := (K.L A).alg
  CommRingCat.ofHom (algebraMap (A.D.alg Z) (K.S A))

def aut (A : Test C T) (m : M) : K.S A ⟶ K.S A :=
  letI := (K.L A).alg
  CommRingCat.ofHom ((K.L A).act m).toRingHom

def mapAdd (f : Test.Map B A) : K.S A →+ K.S B :=
  (K.L B).b.toAddMonoidHom.comp
    ((K.tr f).toAddMonoidHom.comp (K.L A).b.symm.toAddMonoidHom)

lemma mapAdd_b (f : Test.Map B A) (x : A.Q a) :
    K.mapAdd f ((K.L A).b x) = (K.L B).b (K.tr f x) := by simp [mapAdd]

lemma map_props (f : Test.Map B A) :
    K.mapAdd f 1 = 1 ∧ (∀ x y, K.mapAdd f (x*y) = K.mapAdd f x * K.mapAdd f y) ∧
    (∀ c, K.mapAdd f (K.str A c) = K.str B ((Test.mapBase Z f).appTop c)) ∧
    ∀ m x, K.mapAdd f (K.aut A m x) = K.aut B m (K.mapAdd f x) := by
  obtain ⟨u,t,hu,ht,h1,hm,hs,ha⟩ := K.compat f
  obtain ⟨w,hw,hg⟩ := K.gen f
  have eq : u = w := Units.ext (hu.trans hw.symm)
  subst w
  have he (x : A.Q a) : K.tr f x = t x := by
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (hg v).trans (ht v).symm
  have tr (x : K.S A) : K.mapAdd f x = (K.L B).b (t ((K.L A).b.symm x)) :=
    congrArg (K.L B).b (he _)
  refine ⟨?_,?_,?_,?_⟩
  · rw [tr]
    exact (congrArg (K.L B).b h1).trans ((K.L B).b.apply_symm_apply _)
  · intro x y
    rw [tr,tr,tr]
    have hh := hm ((K.L A).b.symm x) ((K.L A).b.symm y)
    simp only [FramedRing.data,LinearMap.mk₂_apply,AddEquiv.apply_symm_apply] at hh
    exact (congrArg (K.L B).b hh).trans ((K.L B).b.apply_symm_apply _)
  · intro c
    rw [tr]
    exact (congrArg (K.L B).b (hs c)).trans ((K.L B).b.apply_symm_apply _)
  · intro m x
    rw [tr,tr]
    have hh := ha m ((K.L A).b.symm x)
    simp only [FramedRing.data,LinearMap.coe_mk,AddHom.coe_mk,AddEquiv.apply_symm_apply] at hh
    exact (congrArg (K.L B).b hh).trans ((K.L B).b.apply_symm_apply _)

def map (f : Test.Map B A) : K.S A ⟶ K.S B := CommRingCat.ofHom {
  K.mapAdd f with map_one' := (K.map_props f).1
                  map_mul' := (K.map_props f).2.1 }

lemma map_b (f : Test.Map B A) (x : A.Q a) :
    K.map f ((K.L A).b x) = (K.L B).b (K.tr f x) := K.mapAdd_b f x

lemma map_id (A : Test C T) : K.map (Test.id A) = 𝟙 _ := by
  ext x
  obtain ⟨x,rfl⟩ := (K.L A).b.surjective x
  rw [map_b,K.id]; rfl

lemma map_comp (g : Test.Map E B) (f : Test.Map B A) :
    K.map (g.comp f) = K.map f ≫ K.map g := by
  ext x
  obtain ⟨x,rfl⟩ := (K.L A).b.surjective x
  rw [CommRingCat.comp_apply,map_b,map_b,map_b,K.comp]

lemma str_map (f : Test.Map B A) :
    K.str A ≫ K.map f = (Test.mapBase Z f).appTop ≫ K.str B :=
  CommRingCat.hom_ext (RingHom.ext (K.map_props f).2.2.1)

lemma aut_map (f : Test.Map B A) (m : M) : K.aut A m ≫ K.map f = K.map f ≫ K.aut B m :=
  CommRingCat.hom_ext (RingHom.ext ((K.map_props f).2.2.2 m))

abbrev unitMap (A : Test C T) : A.D.ring ⟶ K.S A := (Test.proj Z A).appTop ≫ K.str A

def lin (A : Test C T) :
    letI := (K.unitMap A).hom.toAlgebra
    A.Q a ≃ₗ[A.D.ring] K.S A :=
  letI := (K.unitMap A).hom.toAlgebra
  { (K.L A).b with map_smul' := (K.L A).scalar }

lemma unit_map (f : Test.Map B A) :
    f.f.appTop ≫ K.unitMap B = K.unitMap A ≫ K.map f := by
  unfold unitMap
  rw [Category.assoc,K.str_map,← Category.assoc,← Category.assoc,← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop,(Test.mapBase_pb f).w]

lemma push (f : Test.Map B A) :
    IsPushout f.f.appTop (K.unitMap A) (K.unitMap B) (K.map f) := by
  letI := f.f.appTop.hom.toAlgebra
  letI := (K.unitMap A).hom.toAlgebra
  letI := (K.unitMap B).hom.toAlgebra
  letI := (K.map f).hom.toAlgebra
  letI := ((K.unitMap B).hom.comp f.f.appTop.hom).toAlgebra
  letI : IsScalarTower A.D.ring B.D.ring (K.S B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A.D.ring (K.S A) (K.S B) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (K.unit_map f))
  letI : Module A.D.ring (B.Q a) := Module.compHom _ f.f.appTop.hom
  letI : IsScalarTower A.D.ring B.D.ring (B.Q a) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have h : Algebra.IsPushout A.D.ring B.D.ring (K.S A) (K.S B) := by
    constructor
    exact (IsBaseChange.iff_of_equiv_comm (K.lin A) (K.lin B)
      (LinearMap.ext (fun x => K.map_b f x))).mp (K.bc f)
  exact CommRingCat.isPushout_of_isPushout A.D.ring B.D.ring (K.S A) (K.S B)

lemma push_base [IsFinite Z.hom] (f : Test.Map B A) :
    IsPushout (Test.mapBase Z f).appTop (K.str A) (K.str B) (K.map f) := by
  have := A.D.affine
  have := B.D.affine
  have h := isPushout_appTop_of_isPullback (Test.mapBase_pb (Z := Z) f).flip
  exact IsPushout.of_top (K.push f) (K.str_map f).symm h

variable [IsFinite Z.hom]

local instance affineBase (A : Test C T) : IsAffine (Test.base Z A) := by
  have := A.D.affine
  unfold Test.base
  infer_instance

def family : Family C Z T where
  X A := Spec (K.S A)
  π A := Spec.map (K.str A) ≫ (Test.base Z A).isoSpec.inv
  tr f := Spec.map (K.map f)
  pb {B A} f := by
    have h := isPullback_SpecMap_of_isPushout _ _ _ _ (K.push_base f)
    exact h.flip.of_iso (Iso.refl _) (Iso.refl _) (Test.base Z B).isoSpec.symm
      (Test.base Z A).isoSpec.symm (by simp) (by simp) (by simp)
      (Scheme.isoSpec_inv_naturality (Test.mapBase Z f))
  id A := by rw [map_id,Spec.map_id]
  comp g f := by rw [map_comp,Spec.map_comp]

def action : K.family.Action M where
  act A m := Spec.map (K.aut A m)
  overBaseMap A m := by
    have h : K.str A ≫ K.aut A m = K.str A := by
      letI := (K.L A).alg
      ext x
      exact (K.L A).act m |>.commutes x
    change Spec.map _ ≫ Spec.map _ ≫ _ = _
    rw [← Category.assoc,← Spec.map_comp,h]
    rfl
  natural f m := by
    change Spec.map (K.map f) ≫ Spec.map _ = Spec.map _ ≫ Spec.map (K.map f)
    rw [← Spec.map_comp,← Spec.map_comp,K.aut_map]
  laws A := by
    constructor
    · change Spec.map (K.aut A 1) = 𝟙 (Spec (K.S A))
      rw [← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (K.L A).id))
    · intro m n
      change Spec.map (K.aut A (m*n)) = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ((K.L A).comp m n)))

variable [Finite M]
lemma good : K.family.Good K.action := by
  constructor
  · intro A
    letI := (K.L A).alg
    have h : IsFinite (Spec.map (K.str A)) :=
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (K.L A).fin)
    change IsFinite (Spec.map (K.str A) ≫ (Test.base Z A).isoSpec.inv)
    infer_instance
  · intro A
    letI := (K.L A).alg
    have h : Etale (Spec.map (K.str A)) :=
      (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mpr (RingHom.etale_algebraMap.mpr (K.L A).et)
    change Etale (Spec.map (K.str A) ≫ (Test.base Z A).isoSpec.inv)
    infer_instance
  · intro A
    letI := (K.L A).alg
    have h := ((flat_and_surjective_SpecMap_iff (K.str A)).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr (K.L A).flat)).2
    change Surjective (Spec.map (K.str A) ≫ (Test.base Z A).isoSpec.inv)
    infer_instance
  · intro A
    letI := (K.L A).alg
    obtain ⟨i,hi⟩ := (K.L A).shear
    exact split_iso (split_spec (K.L A).act i hi) (Test.base Z A).isoSpec.symm

variable [IsAffine T.left]

abbrev Y := K.good.obj
abbrev ρ := K.good.act
abbrev iso (A : Test C T) : Spec (K.S A) ≅ localSpace K.Y A.t :=
  (K.family.ι_pb A).isoPullback
def read (A : Test C T) : ↑(sections K.Y A.t) ≃+* K.S A :=
  (Scheme.Γ.mapIso (K.iso A).op ≪≫ Scheme.ΓSpecIso (K.S A)).commRingCatIsoToRingEquiv

lemma read_incl (A : Test C T) (z : A.D.alg Z) :
    K.read A (inclusion K.Y A.t z) = K.str A z := by
  change (Scheme.ΓSpecIso _).hom (((K.iso A).hom ≫ pullback.snd K.Y.hom (onProbe Z A.t)).appTop z) = _
  have eq : (K.iso A).hom ≫ pullback.snd K.Y.hom (onProbe Z A.t) =
      Spec.map (K.str A) ≫ (Test.base Z A).isoSpec.inv := (K.family.ι_pb A).isoPullback_hom_snd
  rw [eq,← CommRingCat.comp_apply,Scheme.Hom.comp_appTop,Category.assoc,Scheme.ΓSpecIso_naturality]
  have w : (Test.base Z A).isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso (A.D.alg Z)).hom = 𝟙 _ := by
    change _ ≫ (Scheme.ΓSpecIso Γ(Test.base Z A, ⊤)).hom = _
    rw [← Scheme.toSpecΓ_appTop,← Scheme.Hom.comp_appTop,Scheme.toSpecΓ_isoSpec_inv,Scheme.Hom.id_appTop]
  rw [← Category.assoc,w,Category.id_comp]

lemma iso_nat (f : Test.Map B A) :
    (K.iso B).hom ≫ transition K.Y A.t B.t f.f f.p f.t =
      Spec.map (K.map f) ≫ (K.iso A).hom := by
  have h : K.family.tr f = Spec.map (K.map f) := rfl
  rw [← h]
  apply pullback.hom_ext
  · simp only [transition,Category.assoc,pullback.lift_fst]
    change (K.iso B).hom ≫ pullback.fst K.family.hom (onProbe Z B.t) =
      K.family.tr f ≫ (K.iso A).hom ≫ pullback.fst K.family.hom (onProbe Z A.t)
    rw [IsPullback.isoPullback_hom_fst,IsPullback.isoPullback_hom_fst,K.family.ι_nat]
  · simp only [transition,Category.assoc,pullback.lift_snd]
    change (K.iso B).hom ≫ pullback.snd K.family.hom (onProbe Z B.t) ≫ Test.mapBase Z f =
      K.family.tr f ≫ (K.iso A).hom ≫ pullback.snd K.family.hom (onProbe Z A.t)
    rw [IsPullback.isoPullback_hom_snd_assoc,IsPullback.isoPullback_hom_snd,(K.family.pb f).w]

lemma iso_act (A : Test C T) (m : M) :
    (K.iso A).hom ≫ ((Etale.change (onProbe Z A.t)).map (K.ρ m)).left =
      Spec.map (K.aut A m) ≫ (K.iso A).hom := by
  have h : K.action.act A m = Spec.map (K.aut A m) := rfl
  rw [← h]
  apply pullback.hom_ext
  · simp only [Etale.change,Category.assoc]
    have ht : ((Etale.change (onProbe Z A.t)).map (K.ρ m)).left ≫ pullback.fst K.Y.hom (onProbe Z A.t) =
        pullback.fst K.Y.hom (onProbe Z A.t) ≫ (K.ρ m).left := by simp [Etale.change]
    rw [ht]
    change (K.iso A).hom ≫ pullback.fst K.family.hom (onProbe Z A.t) ≫ K.action.global m =
      K.action.act A m ≫ (K.iso A).hom ≫ pullback.fst K.family.hom (onProbe Z A.t)
    rw [IsPullback.isoPullback_hom_fst_assoc,IsPullback.isoPullback_hom_fst,K.action.ι_global]
  · have ht : ((Etale.change (onProbe Z A.t)).map (K.ρ m)).left ≫ pullback.snd K.Y.hom (onProbe Z A.t) =
        pullback.snd K.Y.hom (onProbe Z A.t) := MorphismProperty.Over.w _
    rw [Category.assoc,Category.assoc,ht]
    change (K.iso A).hom ≫ pullback.snd K.family.hom (onProbe Z A.t) =
      K.action.act A m ≫ (K.iso A).hom ≫ pullback.snd K.family.hom (onProbe Z A.t)
    rw [IsPullback.isoPullback_hom_snd,K.action.overBaseMap]

lemma read_nat (f : Test.Map B A) (x : sections K.Y A.t) :
    K.read B ((transition K.Y A.t B.t f.f f.p f.t).appTop x) =
      K.map f (K.read A x) := by
  change (Scheme.ΓSpecIso (K.S B)).hom (((K.iso B).hom ≫ transition K.Y A.t B.t f.f f.p f.t).appTop x) = _
  rw [K.iso_nat,← CommRingCat.comp_apply,Scheme.Hom.comp_appTop,Category.assoc,Scheme.ΓSpecIso_naturality]
  rfl

lemma read_act (A : Test C T) (m : M) (x : sections K.Y A.t) :
    K.read A (translate A.t (K.ρ m) x) = K.aut A m (K.read A x) := by
  change (Scheme.ΓSpecIso (K.S A)).hom (((K.iso A).hom ≫
    ((Etale.change (onProbe Z A.t)).map (K.ρ m)).left).appTop x) = _
  rw [K.iso_act,← CommRingCat.comp_apply,Scheme.Hom.comp_appTop,Category.assoc,Scheme.ΓSpecIso_naturality]
  rfl

def frame (A : Test C T) : A.Q a ≃+ sections K.Y A.t :=
  (K.L A).b.trans (K.read A).symm.toAddEquiv

lemma read_frame (A : Test C T) (x : A.Q a) : K.read A (K.frame A x) = (K.L A).b x :=
  (K.read A).apply_symm_apply _

lemma frame_sc (A : Test C T) (c : A.D.ring) (x : A.Q a) :
    K.frame A (c • x) = inclusion K.Y A.t ((Test.proj Z A).appTop c) * K.frame A x := by
  apply (K.read A).injective
  rw [K.read_frame,map_mul,K.read_incl,K.read_frame]
  exact (K.L A).scalar c x

def quotients (rank : Rank C T a) : Quotients K.Y e a C where
  rank := rank
  b D t := K.frame ⟨D,t⟩
  scalar D t := K.frame_sc ⟨D,t⟩
  natural D F t v f h k := by
    let i : Test.Map (C := C) (T := T) ⟨F,v⟩ ⟨D,t⟩ :=
      ⟨f, by apply pullback.hom_ext <;> simp [Test.pt,h,k]⟩
    obtain ⟨u,hu,hg⟩ := K.gen i
    refine ⟨u,hu,fun w => ?_⟩
    apply (K.read ⟨F,v⟩).injective
    exact (K.read_nat i _).trans ((congrArg (K.map i) (K.read_frame _ _)).trans
      ((K.map_b i _).trans ((congrArg (K.L _).b (hg w)).trans (K.read_frame _ _).symm)))

lemma carries (A : Test C T) : Carries A.t K.ρ (K.frame A) (K.L A).data := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro x y
    apply (K.read A).injective
    change K.read A (K.frame A ((K.L A).data.mul x y)) = K.read A (K.frame A x * K.frame A y)
    rw [K.read_frame,map_mul,K.read_frame,K.read_frame]
    exact (K.L A).b.apply_symm_apply _
  · apply (K.read A).injective
    change K.read A (K.frame A (K.L A).data.one) = _
    rw [K.read_frame,map_one]
    exact (K.L A).b.apply_symm_apply _
  · intro z
    apply (K.read A).injective
    change K.read A (K.frame A ((K.L A).data.str z)) = _
    rw [K.read_frame,K.read_incl]
    exact (K.L A).b.apply_symm_apply _
  · intro m x
    apply (K.read A).injective
    change K.read A (K.frame A ((K.L A).data.act m x)) = K.read A (translate A.t (K.ρ m) (K.frame A x))
    rw [K.read_frame,K.read_act,K.read_frame]
    exact (K.L A).b.apply_symm_apply _

lemma realizes (rank : Rank C T a) (D : Sheets (total Z T) M)
    (hk : ∀ A, (K.L A).data = d A.D A.t) : Realizes K.ρ e a d := by
  refine ⟨K.good.torsor D,K.quotients rank,?_⟩
  intro F t
  exact hk ⟨F,t⟩ ▸ K.carries ⟨F,t⟩

end Rings

def Test.asTest (A : Test C T) : EtaParamChartMaps.Test C T :=
  ⟨A.D.V,A.D.affine,A.D.p,A.D.i,A.D.inside,A.t.left,(Over.w A.t).symm⟩

def Test.Map.asArrow (f : Test.Map B A) : EtaParamChartMaps.Arrow B.asTest A.asTest :=
  ⟨f.f,f.p,f.t⟩

def transport (hr : Rank C T a) (e : ℤ) : Transport C e a where
  tr f := (EtaTorsorParam.bundleSystem hr e).tr f.asArrow
  bc f := (EtaTorsorParam.bundleSystem hr e).bc f.asArrow
  gen f := EtaTorsorParam.bundle_tr hr e f.asArrow
  id A x := (EtaTorsorParam.bundleSystem hr e).identity A.asTest x
  comp g f x := (EtaTorsorParam.bundleSystem hr e).compose g.asArrow f.asArrow x

end Decoding

theorem decode : Specs.GeoVolumeTwo.EtaFlatComparison.decode.{u} := by
  intro R _ _ _ C Z hf _ _ M _ _ T _ e r s a d h
  obtain ⟨K,hk⟩ := Decoding.rings_exists h (Decoding.transport h.1 e)
  obtain ⟨Y,p,hp,he,i,w,c,dis⟩ := EtaLocSys.sheets (total Z T) M
  let V : (total Z T).Etale := MorphismProperty.Over.mk ⊤ p he
  let D : Sheets (total Z T) M :=
    ⟨_,MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale (total Z T), V,
      fun m => MorphismProperty.Over.homMk (i m) (w m),
      Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (c y),dis⟩
  exact ⟨K.Y,K.ρ,K.realizes h.1 D hk⟩

/-- Read the quotient generators by dividing a section of the twist by
the coordinate frame of power `-e` and pulling back along the probe.
Recovery and the presentation criterion use this very same map. -/
def reading {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]
    {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
    (W : (total Z (test R A)).Etale) [IsFinite W.hom] (e : ℤ) : Reading G W e where
  read := fun _ t => Chart.read G W t e
  presents := fun a v => chart_presents G W e a v
  complete := fun _ Q => Chart.complete G Q

/-- Choose the line and its coordinates once per algebra. The comparison
for a cartesian square works for these choices at both ends, so the same
readings can be used for every algebra map. -/
theorem comparison : Specs.GeoVolumeTwo.EtaFlatComparison.comparison.{u} := by
  intro R _ _ _ C Z hf hflat hfp
  let G (A : Type u) [CommRing A] [Algebra R A] := Classical.choice (geometry_exists C A)
  refine ⟨{
    geom := G
    finite := @fun A _ _ W _ => finitePushed (G A) W
    bundle := @fun A _ _ W _ => finiteTwisted (G A) W
    view := @fun A _ _ W _ => reading (G A) W
    compare := ?_
  }⟩
  intro A B _ _ _ _ q W _ V _ g h
  exact BC.compare (G A) (G B) q W V h

end GeoVolumeTwo.EtaFlatLift
