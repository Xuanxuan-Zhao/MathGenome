import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatPresentation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatCharts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsorParam
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaBundleMatrix

open AlgebraicGeometry CategoryTheory Limits
open Specs.GeoVolumeTwo.EtaTorsorParam Specs.GeoVolumeTwo.EtaFlatCharts
open GeoVolumeTwo.EtaBundleMatrix
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open SchemeFoundations.LineBundleSpecs (restrictSection)
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFlatLift
namespace Presentation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {r s : ℕ}
open private changeOfRings from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaParamFiniteScalars
section Algebra
open GeoVolumeTwo.EtaTorsorParam
variable {A B : Type u} [CommRing A] [CommRing B]
  {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]

def Split (X : Matrix (Fin r) (Fin s) A) : Prop :=
  ∃ d : (Fin r → A) →ₗ[A] (Fin s → A), ∀ b, d (X.mulVecLin b) = b

lemma split_map (X : Matrix (Fin r) (Fin s) A) (f : A →+* B) (h : Split X) :
    Split (X.map f) := by
  unfold Split at *
  rw [split_iff_top, split_iff_minors, minors_map,
    (split_iff_minors X).mp ((split_iff_top X).mp h), Ideal.map_top]

def Exact (X : Matrix (Fin r) (Fin s) A) (v : Fin r → M) : Prop :=
  Split X ∧ Function.Surjective (fun a : Fin r → A => ∑ j, a j • v j) ∧
    ∀ a : Fin r → A, (∑ j, a j • v j) = 0 ↔ ∃ b, X.mulVecLin b = a

lemma exact_map (X : Matrix (Fin r) (Fin s) A) (v : Fin r → M)
    (Y : Matrix (Fin r) (Fin s) B) (w : Fin r → N)
    (f : A ≃+* B) (g : M ≃+ N) (hg : ∀ c x, g (c • x) = f c • g x)
    (h : Y = X.map f.toRingHom) (k : ∀ j, g (v j) = w j) (p : Exact X v) :
    Exact Y w := by
  have ev (a : Fin r → A) : g (∑ j, a j • v j) = ∑ j, f (a j) • w j := by
    simp only [map_sum,hg,k]
  have mv (b : Fin s → A) : Y.mulVecLin (f ∘ b) = f ∘ X.mulVecLin b := by
    rw [h]
    exact (funext (f.toRingHom.map_mulVec X b)).symm
  refine ⟨h.symm ▸ split_map X f.toRingHom p.1, ?_, ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := g.surjective y
    obtain ⟨a,rfl⟩ := p.2.1 x
    exact ⟨f ∘ a,(ev a).symm⟩
  · intro a
    obtain ⟨a,rfl⟩ : ∃ b, f ∘ b = a :=
      ⟨f.symm ∘ a,funext fun j => f.apply_symm_apply _⟩
    change (∑ j, f (a j) • w j) = 0 ↔ _
    rw [← ev, map_eq_zero_iff _ g.injective, p.2.2]
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨_,mv b⟩
    · rintro ⟨b,hb⟩
      obtain ⟨b,rfl⟩ : ∃ c, f ∘ c = b :=
        ⟨f.symm ∘ b,funext fun j => f.apply_symm_apply _⟩
      rw [mv] at hb
      exact ⟨b,funext fun j => f.injective (congrFun hb j)⟩

lemma exact_iso (X : Matrix (Fin r) (Fin s) A) (v : Fin r → M)
    (Y : Matrix (Fin r) (Fin s) B) (w : Fin r → N)
    (f : A ≃+* B) (g : M ≃+ N) (hg : ∀ c x, g (c • x) = f c • g x)
    (h : Y = X.map f.toRingHom) (k : ∀ j, g (v j) = w j) :
    Exact X v ↔ Exact Y w := by
  refine ⟨exact_map X v Y w f g hg h k, exact_map Y w X v f.symm g.symm ?_ ?_ ?_⟩
  · intro c x
    apply g.injective
    rw [g.apply_symm_apply,hg,f.apply_symm_apply,g.apply_symm_apply]
  · subst Y
    ext i j
    exact (f.symm_apply_apply _).symm
  · intro j
    rw [← k,g.symm_apply_apply]

lemma quotient_iff (X : Matrix (Fin r) (Fin s) A) (v : Fin r → M) :
    Exact X v ↔ Split X ∧ ∃ b : Coker X ≃ₗ[A] M,
      ∀ j, b (Submodule.Quotient.mk (Pi.single j 1)) = v j := by
  let L : (Fin r → A) →ₗ[A] M :=
    { toFun := fun a => ∑ j, a j • v j
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  constructor
  · rintro ⟨hs,hu,hk⟩
    have H : X.mulVecLin.range = L.ker := by
      ext a
      exact (hk a).symm
    refine ⟨hs,(Submodule.quotEquivOfEq _ _ H).trans (L.quotKerEquivOfSurjective hu),fun j => ?_⟩
    change (∑ i, (Pi.single j (1 : A) : Fin r → A) i • v i) = _
    simp [Pi.single_apply,ite_smul]
  · rintro ⟨hs,b,hb⟩
    have eq (a : Fin r → A) : (∑ j, a j • v j) = b (Submodule.Quotient.mk a) := by
      have e : a = ∑ j, a j • (Pi.single j 1 : Fin r → A) := by
        ext i
        simp [Finset.sum_apply,Pi.single_apply]
      conv => rhs; rw [e]
      change _ = b (X.mulVecLin.range.mkQ _)
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,map_smul]
      exact congrArg (a j • ·) (hb j).symm
    refine ⟨hs,?_,fun a => ?_⟩
    · intro y
      obtain ⟨x,rfl⟩ := b.surjective y
      obtain ⟨a,rfl⟩ := X.mulVecLin.range.mkQ_surjective x
      exact ⟨a,eq a⟩
    · rw [eq,map_eq_zero_iff _ b.injective,Submodule.Quotient.mk_eq_zero]
      rfl
end Algebra
open GeoVolumeTwo.EtaTorsorParam (Coker twisted_baseChange)

/-- Both cokernels and the sections of the affine fibre product are obtained
by scalar extension. This requires no flatness of the scalar map. -/
lemma extend {A B S T : CommRingCat.{u}} (f : A ⟶ B) (p : A ⟶ S)
    (q : B ⟶ T) (g : S ⟶ T) (H : IsPushout f p q g)
    (X : Matrix (Fin r) (Fin s) A) (v : Fin r → S) :
    letI := p.hom.toAlgebra
    letI := q.hom.toAlgebra
    Exact X v → Exact (X.map f.hom) (fun j => g (v j)) := by
  let := f.hom.toAlgebra
  let := p.hom.toAlgebra
  let := q.hom.toAlgebra
  let := (q.hom.comp f.hom).toAlgebra
  let : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro h
  obtain ⟨hs,b,hb⟩ := (quotient_iff X v).mp h
  obtain ⟨L,hL,hc⟩ := changeOfRings f p q g H
  obtain ⟨J,hJ,hj⟩ := twisted_baseChange X (X.map f.hom) 1
    (by rw [Units.val_one,one_smul]; rfl) 0
  refine (quotient_iff _ _).mpr ⟨split_map _ f.hom hs,
    hJ.equiv.symm.trans ((b.baseChange A B _ _).trans hc.equiv),fun j => ?_⟩
  have he : J (Submodule.Quotient.mk (Pi.single j 1)) =
      Submodule.Quotient.mk (Pi.single j 1) := by
    rw [hj]
    apply congrArg Submodule.Quotient.mk
    funext i
    simp [Pi.single_apply]
  rw [← he,LinearEquiv.trans_apply,IsBaseChange.equiv_symm_apply,LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul,hb,IsBaseChange.equiv_tmul,one_smul,hL]
variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
  {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
  (W : (total Z (test R A)).Etale) {e : ℤ} (E : Evaluation G W e)
  (a : Coeff r s (test R A).left) (v : Fin r → Γ(twisted G W e,⊤))
  {D F : Probe C} (t : D.overBase ⟶ test R A)

def Local (t : D.overBase ⟶ test R A) : Prop :=
  letI := (snd W t).appTop.hom.toAlgebra
  Exact (EtaTorsorParam.pencil D (coeffPull t.left a)) (fun j => E.read D t (v j))

abbrev std (i : Fin 2) := param G (E.affine i) (le_refl (chart G i))

def coord (i k : Fin 2) := G.p.appLE _ _ (chart_eq G i).le (C.coord i k)

def mat (i : Fin 2) : Matrix (Fin r) (Fin s) Γ((P (.of A)).left, chart G i) :=
  Matrix.of fun j l => ∑ k, scalar (P (.of A)).hom (chart G i)
    (pencil (R := R) a j l k) * coord G i k

/-- The standard probe uses global sections of the open subscheme. -/
lemma mat_eq (i : Fin 2) :
    EtaTorsorParam.pencil (probe G (E.affine i) (le_refl (chart G i))) (coeffPull (std G W E i).left a) =
      (mat G a i).map (chart G i).topIso.inv.hom := by
  let U := chart G i
  have hi : ⊤ ≤ U.ι ⁻¹ᵁ U := by simp
  have hc : U.ι.appLE U ⊤ hi = U.topIso.inv := by rw [Scheme.Opens.ι_appLE]; rfl
  have hz (k) : (probe G (E.affine i) (le_refl U)).coord k = U.topIso.inv (coord G i k) := by
    have h := Scheme.Hom.appLE_comp_appLE U.ι G.p (C.opens i) U ⊤ (chart_eq G i).le hi
    rw [hc] at h
    exact (ConcreteCategory.congr_hom h (C.coord i k)).symm
  have hs (x : Γ((test R A).left,⊤)) :
      (std G W E i).left.appTop x =
        U.topIso.inv (scalar (P (.of A)).hom U ((Scheme.ΓSpecIso (.of A)).hom x)) := by
    have h := Scheme.Hom.appLE_comp_appLE U.ι (P (.of A)).hom ⊤ U ⊤ le_top hi
    rw [hc] at h
    change (U.ι ≫ (P (.of A)).hom).appTop x =
      U.topIso.inv ((P (.of A)).hom.appLE ⊤ U le_top
        ((Scheme.ΓSpecIso (.of A)).inv ((Scheme.ΓSpecIso (.of A)).hom x)))
    rw [Iso.hom_inv_id_apply,Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE]
    exact (ConcreteCategory.congr_hom h x).symm
  ext j l
  simp only [EtaTorsorParam.pencil,Matrix.of_apply,coeffPull,mat,Matrix.map_apply,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg₂ (· * ·) (hs _) (hz k)

lemma standard (i : Fin 2) :
    Exact (mat G a i) (fun j => restrictModule (V := chart G i) le_top (v j)) ↔
      Local G W E a v (std G W E i) := by
  let := (snd W (std G W E i)).appTop.hom.toAlgebra
  refine exact_iso _ _ _ _ (chart G i).topIso.symm.commRingCatIsoToRingEquiv
    (E.eval (E.affine i) le_rfl) ?_ (mat_eq G W E a i) (fun j => E.globalValue _ _ _)
  intro c x
  rw [E.factor,E.factor,map_smul,E.scalar]
  rfl

lemma standard_iff :
    Presents (P (.of A)).hom G.q v (pencil (R := R) a) ↔
      ∀ i, Local G W E a v (std G W E i) := by
  constructor
  · intro h i
    obtain ⟨_,hb,z,hz,he⟩ := h i
    have eq : z = coord G i := by
      funext k
      exact hb.injective ((hz k).trans ((G.charts i).choose_spec k))
    subst z
    exact (standard G W E a v i).mp he
  · intro h i
    exact ⟨E.affine i,EtaLineFrameLift.chartFrame _ i,coord G i,
      fun k => ((G.charts i).choose_spec k).symm,(standard G W E a v i).mpr (h i)⟩

lemma tr_snd (u : F.overBase ⟶ test R A) (f : F.V ⟶ D.V)
    (h : f ≫ D.p = F.p) (k : f ≫ t.left = u.left) :
    transition W t u f h k ≫ snd W t = snd W u ≫ f := by
  simp [transition,snd]

include E in
lemma tr_pb (u : F.overBase ⟶ test R A) (f : F.V ⟶ D.V)
    (h : f ≫ D.p = F.p) (k : f ≫ t.left = u.left) :
    IsPullback (transition W t u f h k) (snd W u) (snd W t) f := by
  apply IsPullback.of_right _ (tr_snd W t u f h k) (E.square D t)
  have hp : f ≫ point G t = point G u := by
    apply G.pb.hom_ext <;> simp [point,h,k]
  rw [hp,show transition W t u f h k ≫ fst W t = fst W u by simp [transition,fst]]
  exact E.square F u

lemma factor_std :
    ∃ f : D.V ⟶ (probe G (E.affine D.i) (le_refl (chart G D.i))).V,
      f ≫ (probe G (E.affine D.i) (le_refl (chart G D.i))).p = D.p ∧
      f ≫ (std G W E D.i).left = t.left := by
  let U := chart G D.i
  have sub : Set.range (point G t) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact Chart.inside_point G t (show x ∈ (⊤ : D.V.Opens) from trivial)
  let f := IsOpenImmersion.lift U.ι (point G t) sub
  have he : f ≫ U.ι = point G t := IsOpenImmersion.lift_fac _ _ _
  refine ⟨f,?_,?_⟩
  · change f ≫ U.ι ≫ G.p = _
    rw [← Category.assoc,he]
    exact G.pb.lift_fst ..
  · change f ≫ U.ι ≫ (P (.of A)).hom = _
    rw [← Category.assoc,he]
    exact G.pb.lift_snd ..

lemma self (D : Probe C) : D.coord D.i = 1 := by
  simp [Probe.coord,C.self]

lemma same_read (u : F.overBase ⟶ test R A) (f : F.V ⟶ D.V)
    (h : f ≫ D.p = F.p) (k : f ≫ t.left = u.left) (hi : D.i = F.i)
    (x : Γ(twisted G W e,⊤)) :
    (transition W t u f h k).appTop (E.read D t x) = E.read F u x := by
  obtain ⟨w,hw,he⟩ := E.change D F t u f h k
  have hw' : w = 1 := Units.ext (hw.trans (by rw [hi,self,Units.val_one]))
  simpa [hw'] using he x

section Finite
variable [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom] [IsFinite W.hom]

lemma on_probe (hstd : ∀ i, Local G W E a v (std G W E i)) :
    Local G W E a v t := by
  obtain ⟨f,h,k⟩ := factor_std G W E t
  let S := probe G (E.affine D.i) (le_refl (chart G D.i))
  let u : S.overBase ⟶ test R A := std G W E D.i
  have : IsAffine D.V := D.affine
  have : IsAffine S.V := S.affine
  have : IsFinite (toLine G W) := (toLine_properties G W).1
  have : IsAffine (localSpace W u) := IsAffine.of_isPullback (E.square S u).flip
  have H := isPushout_appTop_of_isPullback (tr_pb G W E u t f h k).flip
  have hab : coeffPull f (coeffPull u.left a) = coeffPull t.left a := by
    unfold coeffPull
    rw [← k,Scheme.Hom.comp_appTop]
    rfl
  have hm := EtaTorsorParam.pencil_pull (D := S) (F := D) f h hab
  change EtaTorsorParam.pencil D _ = D.coord D.i • _ at hm
  rw [self,one_smul] at hm
  have he := extend _ _ _ _ H (EtaTorsorParam.pencil S (coeffPull u.left a))
    (fun j => E.read S u (v j)) (hstd D.i)
  have hv : (fun j => (transition W u t f h k).appTop (E.read S u (v j))) =
      (fun j => E.read D t (v j)) :=
    funext fun j => same_read G W E u t f h k rfl (v j)
  unfold Local
  rw [hm,← hv]
  exact he

end Finite

def HasQuotient (t : D.overBase ⟶ test R A) : Prop :=
  ∃ b : D.E (coeffPull t.left a) ≃+ sections W t,
    (∀ (c : D.ring) x, b (c • x) = (snd W t).appTop c * b x) ∧
    ∀ j, b (Submodule.Quotient.mk (Pi.single j 1)) = E.read D t (v j)

lemma local_iff : Local G W E a v t ↔ D.Full (coeffPull t.left a) ∧ HasQuotient G W E a v t := by
  let := (snd W t).appTop.hom.toAlgebra
  unfold Local
  rw [quotient_iff]
  constructor
  · rintro ⟨h,b,k⟩
    exact ⟨h,b.toAddEquiv,fun c x => b.map_smul c x,k⟩
  · rintro ⟨h,b,hb,k⟩
    exact ⟨h,{ b with map_smul' := hb },k⟩

lemma expansion (b : D.E (coeffPull t.left a) ≃+ sections W t)
    (hs : ∀ (c : D.ring) x, b (c • x) = (snd W t).appTop c * b x)
    (hb : ∀ j, b (Submodule.Quotient.mk (Pi.single j 1)) = E.read D t (v j))
    (w : Fin r → D.ring) :
    b (Submodule.Quotient.mk w) =
      ∑ j, (snd W t).appTop (w j) * E.read D t (v j) := by
  have he : w = ∑ j, w j • (Pi.single j 1 : Fin r → D.ring) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [he]
  change b ((D.rel (coeffPull t.left a)).range.mkQ _) = _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,hs]
  exact congrArg (_ * ·) (hb j)

/-- On overlaps the frame factor acts on each generator, hence on the whole quotient. -/
lemma assemble (h : ∀ (D : Probe C) (t : D.overBase ⟶ test R A), Local G W E a v t) :
    ∃ Q : Quotients W e a C, ∀ D t j,
      Q.b D t (Submodule.Quotient.mk (Pi.single j 1)) = E.read D t (v j) := by
  have hh (D : Probe C) (t : D.overBase ⟶ test R A) := (local_iff G W E a v t).mp (h D t)
  choose b hs hb using fun D t => (hh D t).2
  refine ⟨⟨fun D t => (hh D t).1,b,hs,?_⟩,hb⟩
  intro D F t u f h k
  obtain ⟨w,hw,he⟩ := E.change D F t u f h k
  refine ⟨w,hw,fun z => ?_⟩
  rw [expansion G W E a v t _ (hs D t) (hb D t),expansion G W E a v u _ (hs F u) (hb F u),
    map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hc : (snd W t).appTop ≫ (transition W t u f h k).appTop = f.appTop ≫ (snd W u).appTop :=
    congrArg Scheme.Hom.appTop (tr_snd W t u f h k)
  rw [map_mul,he,← CommRingCat.comp_apply,hc,CommRingCat.comp_apply,map_mul]
  ring

/-- The frame condition determines every evaluation uniquely. -/
lemma read_eq (x : Γ(twisted G W e,⊤)) : E.read D t x = Chart.read G W t e x := by
  have h := le_refl (chart G D.i)
  have l := Chart.inside_point G t
  have hu (y : Γ(twisted G W e,chart G D.i)) :
      E.untwist h y = Chart.localUntwist G W h e y := by
    apply (Chart.localUntwist G W h e).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact E.frame h y
  rw [E.formula D t x h l,hu,Chart.localUntwist_global]
  exact (Chart.read_eq G W t e x h l).symm

end Presentation

open Presentation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem presentation : Specs.GeoVolumeTwo.EtaFlatPresentation.presents.{u} := by
  intro R _ C Z _ _ _ A _ _ G W _ e E r s a v
  constructor
  · intro h
    exact assemble G W E a v fun _ t =>
      on_probe G W E a v t ((standard_iff G W E a v).mp h)
  · rintro ⟨Q,hQ⟩
    apply (standard_iff G W E a v).mpr
    intro i
    exact (local_iff G W E a v _).mpr ⟨Q.rank _ _,Q.b _ _,Q.scalar _ _,hQ _ _⟩

theorem chart_presents {R : Type u} [CommRing R] {C : Charts (.of R)}
    {Z : Over (P (.of R)).left} [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]
    {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
    (W : (total Z (test R A)).Etale) [IsFinite W.hom] (e : ℤ)
    {r s : ℕ} (a : Coeff r s (test R A).left) (v : Fin r → Γ(twisted G W e,⊤)) :
    Presents (P (.of A)).hom G.q v (pencil (R := R) a) ↔
      ∃ Q : Quotients W e a C, ∀ D t j,
        Q.b D t (Submodule.Quotient.mk (Pi.single j 1)) = Chart.read G W t e (v j) := by
  obtain ⟨E⟩ := evaluations G W e
  simpa only [Presentation.read_eq G W E] using presentation G W e E a v

end GeoVolumeTwo.EtaFlatLift
