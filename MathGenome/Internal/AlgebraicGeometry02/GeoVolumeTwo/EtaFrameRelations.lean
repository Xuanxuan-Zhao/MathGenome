import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFrameRelations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Mathlib.RingTheory.Nakayama
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.GeoVolumeTwo.EtaLineSections
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts CoordinateIndices)
open SchemeFoundations.LineBundleSpecs (restrictSection nonvanishing)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFrameRelations
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {A B : CommRingCat.{u}} {X : Scheme.{u}}

lemma pushReduction {R S : CommRingCat.{u}} {a : A ⟶ R} {b : B ⟶ S}
    {φ : A ⟶ B} {f : R ⟶ S} (H : IsPushout a φ f b)
    (hs : Function.Surjective φ.hom) :
    Function.Surjective f.hom ∧ RingHom.ker f.hom ≤ (RingHom.ker φ.hom).map a.hom := by
  let I := (RingHom.ker φ.hom).map a.hom
  let D := CommRingCat.of (R ⧸ I)
  let m : R ⟶ D := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have h : RingHom.ker φ.hom ≤ RingHom.ker (a ≫ m).hom := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let d : B ⟶ D := CommRingCat.ofHom (φ.hom.liftOfSurjective hs ⟨_, h⟩)
  have hd : a ≫ m = φ ≫ d := CommRingCat.hom_ext
    (RingHom.liftOfSurjective_comp φ.hom hs ⟨_, h⟩).symm
  let g := H.desc m d hd
  have hg : f ≫ g = m := H.inl_desc _ _ _
  have hI : I ≤ RingHom.ker f.hom := by
    rw [show I = _ from rfl, Ideal.map_le_iff_le_comap]
    intro x hx
    change (a ≫ f).hom x = 0
    rw [H.w]
    change b.hom (φ.hom x) = 0
    rw [RingHom.mem_ker.mp hx, map_zero]
  let j : D ⟶ S := CommRingCat.ofHom (Ideal.Quotient.lift I f.hom hI)
  have hj : m ≫ j = f := rfl
  have hgj : g ≫ j = 𝟙 S := by
    apply H.hom_ext
    · rw [← Category.assoc, hg, hj, Category.comp_id]
    · haveI : Epi φ := ConcreteCategory.epi_of_surjective φ hs
      rw [← cancel_epi φ, ← Category.assoc, ← H.w, Category.assoc, ← Category.assoc f,
        hg, hj, Category.comp_id, H.w]
  constructor
  · intro y
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (g.hom y : R ⧸ I)
    change m.hom x = _ at hx
    exact ⟨x, by change j.hom (m.hom x) = y; rw [hx]; exact ConcreteCategory.congr_hom hgj y⟩
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m.hom x = 0
    rw [← hg]
    exact (congrArg g.hom (RingHom.mem_ker.mp hx)).trans (map_zero _)

lemma tensorKernel {R S P : Type*} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]
    (f : R →+* S) (hf : Function.Surjective f) (x : P) :
    letI := f.toAlgebra
    (1 : S) ⊗ₜ[R] x = 0 → x ∈ RingHom.ker f • (⊤ : Submodule R P) := by
  letI := f.toAlgebra
  intro hx
  let e := RingHom.quotientKerEquivOfSurjective hf
  let l : S →ₗ[R] R ⧸ RingHom.ker f :=
    { __ := e.symm.toAddEquiv.toAddMonoidHom
      map_smul' := by
        intro r y
        apply e.injective
        change e (e.symm (f r * y)) = e (Ideal.Quotient.mk _ r * e.symm y)
        rw [e.apply_symm_apply, map_mul, e.apply_symm_apply]
        rfl }
  have h := congrArg (l.rTensor P) hx
  rw [LinearMap.rTensor_tmul, map_zero, show l 1 = 1 from map_one e.symm] at h
  have k := congrArg (TensorProduct.quotTensorEquivQuotSMul P (RingHom.ker f)) h
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero] at k
  exact Submodule.Quotient.mk_eq_zero _ |>.mp k

section Algebra
variable {R S P Q : Type*} [CommRing R] [CommRing S] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module S Q] {r : ℕ}

lemma nilSpans (I : Ideal R) (hn : IsNilpotent I) (N : Submodule R P)
    (h : ⊤ ≤ N ⊔ I • (⊤ : Submodule R P)) : ⊤ ≤ N := by
  have aux (n : ℕ) : ⊤ ≤ N ⊔ I^n • (⊤ : Submodule R P) := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply le_trans h
      refine sup_le le_sup_left ((Submodule.smul_mono (le_refl I) ih).trans ?_)
      rw [Submodule.smul_sup, pow_succ', mul_smul]
      exact sup_le_sup Submodule.smul_le_right le_rfl
  obtain ⟨n,hn⟩ := hn
  simpa [hn] using aux n

lemma splitScalar (a : A →+* R) (I : Ideal A) (z : R)
    (hz : ∀ x, ∃ c y, x = a c + z * y) (x : R) (hx : x ∈ I.map a) :
    ∃ c ∈ I, ∃ y ∈ I.map a, x = a c + z * y := by
  letI := a.toAlgebra
  have h : x ∈ I • (⊤ : Submodule A R) := by
    rw [Ideal.smul_top_eq_map]; exact hx
  clear hx
  refine Submodule.smul_induction_on h ?_ ?_
  · intro b hb t _
    obtain ⟨c,y,rfl⟩ := hz t
    refine ⟨b*c, I.mul_mem_right _ hb, a b*y, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem a hb), ?_⟩
    change a b * _ = _
    rw [map_mul, mul_add, mul_left_comm (a b) z]
  · intro x y hx hy
    obtain ⟨c,hc,t,ht,rfl⟩ := hx
    obtain ⟨d,hd,u,hu,rfl⟩ := hy
    exact ⟨c+d,I.add_mem hc hd,t+u,(I.map a).add_mem ht hu,by rw [map_add,mul_add,add_add_add_comm]⟩

lemma splitError {φ : A ⟶ B} (hn : IsNilpotent (RingHom.ker φ.hom))
    (a : A →+* R) (z : R) (hz : ∀ x, ∃ c y, x = a c + z * y)
    (f : R →+* S) (hf : Function.Surjective f)
    (hk : RingHom.ker f = (RingHom.ker φ.hom).map a)
    (g : P →+ Q) (hg : ∀ x, g x = 0 → x ∈ RingHom.ker f • (⊤ : Submodule R P))
    (hg' : ∀ b x, g (b • x) = f b • g x)
    (w : Fin r → P) (hs : Function.Surjective (fun b : Fin r → S => ∑ j, b j • g (w j)))
    (x : P) (hx : g x = 0) :
    ∃ (c : Fin r → A) (y : P), (∀ j, φ.hom (c j) = 0) ∧ g y = 0 ∧
      x = (∑ j, a (c j) • w j) + z • y := by
  let e : (Fin r → R) →ₗ[R] P :=
    { toFun := fun b => ∑ j, b j • w j
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  have hn' : IsNilpotent (RingHom.ker f) := by
    obtain ⟨n,h⟩ := hn
    exact ⟨n,by rw [hk, ← Ideal.map_pow, h]; simp⟩
  have he : ⊤ ≤ LinearMap.range e := by
    apply nilSpans _ hn'
    intro y _
    obtain ⟨b,hb⟩ := hs (g y)
    choose d hd using fun j => hf (b j)
    refine Submodule.mem_sup.mpr ⟨e d, ⟨_,rfl⟩, y - e d, hg _ ?_, add_sub_cancel _ _⟩
    rw [map_sub, sub_eq_zero]
    change _ = g (∑ j, d j • w j)
    simp_rw [map_sum, hg', hd]
    exact hb.symm
  have h := hg x hx
  clear hx
  refine Submodule.smul_induction_on h ?_ ?_
  · intro b hb t _
    obtain ⟨d,rfl⟩ := he (Submodule.mem_top (x := t))
    rw [hk] at hb
    choose c hc y hy hby using fun j =>
      splitScalar a _ z hz _ (Ideal.mul_mem_right (d j) _ hb)
    refine ⟨c, e y, hc, ?_, ?_⟩
    · change g (∑ j, y j • w j) = 0
      have hfy (j) : f (y j) = 0 := RingHom.mem_ker.mp (hk.symm ▸ hy j)
      simp [map_sum, hg', hfy]
    · change b • (∑ j, d j • w j) = _ + z • (∑ j, y j • w j)
      simp_rw [Finset.smul_sum, smul_smul, hby, add_smul, Finset.sum_add_distrib]
  · intro x y hx hy
    obtain ⟨c,t,hc,ht,rfl⟩ := hx
    obtain ⟨d,u,hd,hu,rfl⟩ := hy
    refine ⟨c+d,t+u,by simp [hc,hd],by simp [ht,hu],?_⟩
    simp only [Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib,smul_add]
    rw [add_add_add_comm]
end Algebra



abbrev scal (p : X ⟶ Spec A) (U : X.Opens) :=
  (Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top

lemma chartPush {p : X ⟶ Spec A} {φ : A ⟶ B} (T : BaseExtension p φ)
    {U : X.Opens} {V : T.scheme.Opens} (h : V = T.projection ⁻¹ᵁ U) (hu : IsAffineOpen U) :
    IsPushout (scal p U) φ (T.projection.appLE U V h.le) (scal T.structureMap V) := by
  have hv : V = T.projection ⁻¹ᵁ U ⊓ T.structureMap ⁻¹ᵁ ⊤ := by simp [h]
  have H := (isIso_pushoutSection_iff ..).mp (isIso_pushoutSection_of_isAffineOpen
    T.cartesian (US := ⊤) (UT := ⊤) le_top le_top hv (isAffineOpen_top _) (isAffineOpen_top _) hu)
  refine H.of_iso (Scheme.ΓSpecIso A) (Iso.refl _) (Scheme.ΓSpecIso B) (Iso.refl _)
    (by simp [scal]) ?_ (by simp) (by simp [scal])
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]

lemma chartDivide (C : StandardCharts (Spec A) 1) :
    ∀ x : Γ((line A).left, C.opens 0), ∃ c y,
      x = (scal (line A).hom (C.opens 0)).hom c + C.coord 0 1 * y := by
  let U := C.opens 0
  let J := ULift.{u} (CoordinateIndices (0 : Fin 2))
  obtain ⟨e,he,hc⟩ := C.affineCoordinates 0
  let d := C.affineIso 0 ≪≫ e
  let p : AffineSpace J (Spec A) ⟶ Spec A := AffineSpace J (Spec A) ↘ Spec A
  have hd : d.hom ≫ p = U.ι ≫ (line A).hom := by
    dsimp [d,p]; rw [Category.assoc, he, C.over]
  let L := d.hom.appTop ≫ U.topIso.hom
  have hall : Function.Surjective
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso A).inv ≫ p.appTop).hom
        (AffineSpace.coord (Spec A) (n := J))) := by
    have h := ConcreteCategory.bijective_of_isIso
      ((Scheme.ΓSpecIso _).inv ≫ (AffineSpace.SpecIso J A).hom.appTop)
    rw [AffineSpace.SpecIso_hom_appTop, Iso.inv_hom_id_assoc] at h
    exact h.surjective
  have hs : (Scheme.ΓSpecIso A).inv ≫ p.appTop ≫ L = scal (line A).hom U := by
    unfold L scal
    rw [← Category.assoc p.appTop, ← Scheme.Hom.comp_appTop, hd, Scheme.Hom.comp_appTop,
      Category.assoc, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
    unfold Scheme.Hom.appTop Scheme.Hom.appLE
    rfl
  intro x
  obtain ⟨t,rfl⟩ := (ConcreteCategory.bijective_of_isIso L).surjective x
  obtain ⟨m,rfl⟩ := hall t
  induction m using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a,0,?_⟩
    rw [MvPolynomial.eval₂Hom_C, mul_zero, add_zero, ← hs]
    rfl
  | add p q hp hq =>
    obtain ⟨a,y,hy⟩ := hp
    obtain ⟨b,t,ht⟩ := hq
    exact ⟨a+b,y+t,by rw [map_add,map_add,hy,ht,map_add,mul_add,add_add_add_comm]⟩
  | mul_X p i _ =>
    have hi : i = (⟨⟨1,by decide⟩⟩ : J) := by
      rcases i with ⟨⟨i,h⟩⟩
      fin_cases i
      · contradiction
      · rfl
    subst i
    rw [map_mul,map_mul,MvPolynomial.eval₂Hom_X']
    refine ⟨0,L (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso A).inv ≫ (AffineSpace J (Spec A) ↘ Spec A).appTop).hom (AffineSpace.coord (Spec A)) p),?_⟩
    rw [map_zero,zero_add,mul_comm]
    exact congrArg (fun v => v * _) (hc ⟨1,by decide⟩)


open SchemeFoundations.RelativeDifferentialRamification
open SchemeFoundations.RepresentableProjectivePoints
open SchemeFoundations.ProjTwistingLine
open private affine_pullback_sections from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
open private restrictModule_comp moduleHom_naturality restrictModule_refl restrictModule_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private pullSection_restrict chartCoordinates_pullback chartCoordinates_of_iso
  nonvanishing_frame cover_of_generates
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

lemma chartMap {p : X ⟶ Spec A} {φ : A ⟶ B} (T : BaseExtension p φ)
    {U : X.Opens} {V : T.scheme.Opens} (h : V = T.projection ⁻¹ᵁ U)
    (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    {G : X.Modules} (hg : IsFiniteLocallyFree G) {F : T.scheme.Modules}
    (e : T.coefficient G ≅ F) (hs : Function.Surjective φ.hom) :
    let f := (T.projection.appLE U V h.le).hom
    ∃ g : Γ(G,U) →+ Γ(F,V),
      (∀ x, g x = 0 → x ∈ RingHom.ker f • (⊤ : Submodule Γ(X,U) Γ(G,U))) ∧
      (∀ (a : Γ(X,U)) x, g (a • x) = f a • g x) ∧
      ∀ x : Γ(G,⊤), g (restrictModule le_top x) =
        restrictModule le_top (e.hom.app ⊤ (pullSection T.projection x)) := by
  let f := (T.projection.appLE U V h.le).hom
  have hf := (pushReduction (chartPush T h hu) hs).1
  letI := f.toAlgebra
  obtain ⟨d,hd⟩ := affine_pullback_sections T.projection G
    (SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent G hg)
    hv hu h.le
  let g : Γ(G,U) →+ Γ(F,V) :=
    { toFun := fun x => e.hom.app V (d ((1 : Γ(T.scheme,V)) ⊗ₜ[Γ(X,U)] x))
      map_zero' := by rw [TensorProduct.tmul_zero,map_zero,map_zero]
      map_add' := by intros; rw [TensorProduct.tmul_add,map_add,map_add] }
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    apply tensorKernel f hf
    apply d.injective
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app V)).injective
    rw [map_zero,map_zero]
    exact hx
  · intro a x
    change e.hom.app V (d ((1 : Γ(T.scheme,V)) ⊗ₜ[Γ(X,U)] (a • x))) = _
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    have eq : f a ⊗ₜ[Γ(X,U)] x = f a • ((1 : Γ(T.scheme,V)) ⊗ₜ[Γ(X,U)] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul,mul_one]
    rw [show algebraMap Γ(X,U) Γ(T.scheme,V) a = f a from rfl, eq, map_smul,
      Scheme.Modules.Hom.app_smul]
    rfl
  · intro x
    change e.hom.app V (d ((1 : Γ(T.scheme,V)) ⊗ₜ[Γ(X,U)] restrictModule le_top x)) = _
    rw [hd,moduleHom_naturality]
    change e.hom.app V (restrictModule h.le (pullSection T.projection
      (restrictModule le_top x))) = _
    rw [pullSection_restrict,restrictModule_comp]


abbrev loc {G : X.Modules} (U : X.Opens) (x : Γ(G,⊤)) : Γ(G,U) :=
  restrictModule le_top x

lemma glueTwo {G : X.Modules} (U : Fin 2 → X.Opens) (hu : iSup U = ⊤)
    (x : Γ(G,U 0)) (y : Γ(G,U 1))
    (h : restrictModule (V := U 0 ⊓ U 1) inf_le_left x = restrictModule inf_le_right y) :
    ∃ t : Γ(G,⊤), loc (U 0) t = x ∧ loc (U 1) t = y := by
  let Q : TopCat.Sheaf Ab (X : TopCat.{u}) := ⟨G.presheaf, G.isSheaf⟩
  let s : ∀ i, Γ(G,U i) := Fin.cases x (Fin.cases y (fun i => Fin.elim0 i))
  have hh : TopCat.Presheaf.IsCompatible Q.obj U s := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact h
    · change restrictModule (V := U 1 ⊓ U 0) inf_le_left y = restrictModule inf_le_right x
      have eq (W : X.Opens) (a : W ≤ U 1) (b : W ≤ U 0) :
          restrictModule a y = restrictModule b x := by
        have e := congrArg (restrictModule (M := G) (le_inf b a)) h
        rw [restrictModule_comp,restrictModule_comp] at e
        exact e.symm
      exact eq _ _ _
    · rfl
  obtain ⟨t,ht,_⟩ := Q.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hu.ge s hh
  exact ⟨t,ht 0,ht 1⟩

lemma glueCorrection (C : StandardCharts (Spec A) 1) {G : (line A).left.Modules}
    (x y : Γ(G,⊤)) (t : Γ(G,C.opens 0))
    (h : loc (C.opens 0) x + C.coord 0 1 • loc (C.opens 0) y = C.coord 0 1 • t) :
    ∃ d : Γ(G,⊤), loc (C.opens 0) d = t ∧
      loc (C.opens 1) d = C.coord 1 0 • loc (C.opens 1) x + loc (C.opens 1) y := by
  apply glueTwo _ C.cover
  let W := C.opens 0 ⊓ C.opens 1
  let a : W ≤ C.opens 0 := inf_le_left
  let b : W ≤ C.opens 1 := inf_le_right
  have e := congrArg (restrictModule (M := G) a) h
  have ra {U V : (line A).left.Opens} (l : U ≤ V) (s t : Γ(G,V)) :
      restrictModule l (s+t) = restrictModule l s + restrictModule l t :=
    map_add _ _ _
  unfold loc at *
  rw [ra,restrictModule_smul,restrictModule_smul,restrictModule_comp,restrictModule_comp] at e
  rw [ra,restrictModule_smul,restrictModule_comp,restrictModule_comp]
  have inv : Specs.SchemeFoundations.ProjTwistingLine.restrictRing b (C.coord 1 0) *
      Specs.SchemeFoundations.ProjTwistingLine.restrictRing a (C.coord 0 1) = 1 := by
    have hi := C.overlap 0 1 0
    rw [C.self,map_one] at hi
    exact hi
  have k := congrArg (fun v : Γ(G,W) =>
    Specs.SchemeFoundations.ProjTwistingLine.restrictRing b (C.coord 1 0) • v) e
  rw [smul_add,smul_smul,inv,one_smul,smul_smul,inv,one_smul] at k
  exact k.symm


variable {r s : ℕ}
def lin (p : X ⟶ Spec A) {G : X.Modules} (w : Fin r → Γ(G,⊤))
    (a : Fin r → A) : Γ(G,⊤) := ∑ j, (scal p ⊤).hom (a j) • w j

lemma locLin (p : X ⟶ Spec A) {G : X.Modules} (w : Fin r → Γ(G,⊤))
    (U : X.Opens) (a : Fin r → A) :
    loc U (lin p w a) = ∑ j, (scal p U).hom (a j) • loc U (w j) := by
  unfold loc lin restrictModule
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [G.map_smul]
  congr 1
  exact ConcreteCategory.congr_hom (show scal p ⊤ ≫ X.presheaf.map (homOfLE
    (le_top : U ≤ ⊤)).op = scal p U by unfold scal; rw [Category.assoc,Scheme.Hom.appLE_map]) (a j)

lemma locSub {G : X.Modules} (U : X.Opens) (x y : Γ(G,⊤)) :
    loc U (x-y) = loc U x - loc U y := map_sub _ _ _

lemma linSub (p : X ⟶ Spec A) {G : X.Modules} (w : Fin r → Γ(G,⊤))
    (a b : Fin r → A) : lin p w (a-b) = lin p w a - lin p w b := by
  simp [lin,sub_smul,Finset.sum_sub_distrib]

lemma expandForm (p : X ⟶ Spec A) {G : X.Modules} (w : Fin r → Γ(G,⊤))
    (U : X.Opens) (z : Fin 2 → Γ(X,U)) (a : Fin r → Fin 2 → A) :
    (∑ j, (∑ k, (scal p U).hom (a j k) * z k) • loc U (w j)) =
    z 0 • loc U (lin p w (fun j => a j 0)) + z 1 • loc U (lin p w (fun j => a j 1)) := by
  rw [locLin,locLin,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two,add_smul,mul_comm _ (z 0),mul_comm _ (z 1),smul_smul,smul_smul]

lemma mapLin {p : X ⟶ Spec A} {φ : A ⟶ B} (T : BaseExtension p φ)
    {U : X.Opens} {V : T.scheme.Opens} (h : V = T.projection ⁻¹ᵁ U)
    (hu : IsAffineOpen U) {G : X.Modules} {F : T.scheme.Modules}
    (w : Fin r → Γ(G,⊤)) (v : Fin r → Γ(F,⊤))
    (g : Γ(G,U) →+ Γ(F,V))
    (hsm : ∀ (a : Γ(X,U)) x, g (a • x) = (T.projection.appLE U V h.le).hom a • g x)
    (hw : ∀ j, g (loc U (w j)) = loc V (v j))
    (a : Fin r → A) :
    g (loc U (lin p w a)) = loc V (lin T.structureMap v (fun j => φ.hom (a j))) := by
  rw [locLin,locLin,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hsm,hw]
  exact congrArg (fun b : Γ(T.scheme,V) => b • loc V (v j))
    (ConcreteCategory.congr_hom (chartPush T h hu).w (a j))


lemma detectZero {p : X ⟶ Spec A} {G : X.Modules} {v : Fin r → Γ(G,⊤)}
    (hv : basis p v) (V : Fin 2 → X.Opens) (hc : iSup V = ⊤)
    (a : Fin r → A) (h : ∀ i, loc (V i) (lin p v a) = 0) : ∀ j, a j = 0 := by
  have e : lin p v a = 0 := by
    apply G.isSheaf.section_ext
    intro x hx
    have hh : x ∈ iSup V := by rw [hc]; exact hx
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hh
    refine ⟨V i,le_top,hi,?_⟩
    rw [map_zero]
    exact h i
  have h0 : lin p v 0 = 0 := by simp [lin]
  have eq : a = 0 := hv.1 (e.trans h0.symm)
  exact fun j => congrFun eq j

/-- Split the error on the first affine chart, then glue the quotient by its
coordinate to the error on the second chart. The resulting global correction
has zero reduction on both opens, so its basis coefficients reduce to zero. -/
lemma liftColumn {φ : A ⟶ B} (hs : Function.Surjective φ.hom)
    (hn : IsNilpotent (RingHom.ker φ.hom)) (C : StandardCharts (Spec A) 1)
    (T : BaseExtension (line A).hom φ)
    {G : (line A).left.Modules} {F : T.scheme.Modules}
    (w : Fin r → Γ(G,⊤)) (v : Fin r → Γ(F,⊤))
    (hw : basis (line A).hom w) (hv : basis T.structureMap v)
    (V : Fin 2 → T.scheme.Opens) (hc : iSup V = ⊤)
    (h : ∀ i, V i = T.projection ⁻¹ᵁ C.opens i)
    (hu : ∀ i, IsAffineOpen (C.opens i))
    (g : ∀ i, Γ(G,C.opens i) →+ Γ(F,V i))
    (hk : ∀ i x, g i x = 0 → x ∈ RingHom.ker (T.projection.appLE _ _ (h i).le).hom •
      (⊤ : Submodule Γ((line A).left,C.opens i) Γ(G,C.opens i)))
    (hm : ∀ i (a : Γ((line A).left,C.opens i)) x, g i (a • x) =
      (T.projection.appLE _ _ (h i).le).hom a • g i x)
    (hr : ∀ i j, g i (loc (C.opens i) (w j)) = loc (V i) (v j))
    (hev : Function.Surjective (fun b : Fin r → Γ(T.scheme,V 0) =>
      ∑ j, b j • loc (V 0) (v j)))
    (a b : Fin r → A)
    (he : ∀ i, g i (C.coord i 0 • loc (C.opens i) (lin (line A).hom w a) +
      C.coord i 1 • loc (C.opens i) (lin (line A).hom w b)) = 0) :
    ∃ a' b' : Fin r → A, (∀ j, φ.hom (a' j) = φ.hom (a j)) ∧
      (∀ j, φ.hom (b' j) = φ.hom (b j)) ∧
      ∀ i, C.coord i 0 • loc (C.opens i) (lin (line A).hom w a') +
        C.coord i 1 • loc (C.opens i) (lin (line A).hom w b') = 0 := by
  let f := T.projection.appLE _ _ (h 0).le
  have H := chartPush T (h 0) (hu 0)
  obtain ⟨hf,hk'⟩ := pushReduction H hs
  have ke : RingHom.ker f.hom = (RingHom.ker φ.hom).map (scal (line A).hom (C.opens 0)).hom := by
    refine le_antisymm hk' (Ideal.map_le_iff_le_comap.mpr ?_)
    intro x hx
    exact (ConcreteCategory.congr_hom H.w x).trans (by
      change (scal T.structureMap (V 0)).hom (φ.hom x) = 0
      rw [RingHom.mem_ker.mp hx,map_zero])
  have h0 := he 0
  rw [C.self, one_smul] at h0
  obtain ⟨c,t,hrc,ht,ht'⟩ := splitError hn _ _ (chartDivide C) f.hom hf ke
    (g 0) (hk 0) (hm 0) (fun j => loc (C.opens 0) (w j)) (by simp_rw [hr]; exact hev) _ h0
  rw [← locLin] at ht'
  have eq : loc (C.opens 0) (lin (line A).hom w (a-c)) +
      C.coord 0 1 • loc (C.opens 0) (lin (line A).hom w b) = C.coord 0 1 • t := by
    rw [linSub,locSub,sub_add_eq_add_sub,ht',add_sub_cancel_left]
  obtain ⟨d,hd0,hd1⟩ := glueCorrection C _ _ _ eq
  obtain ⟨u,hu'⟩ := hw.2 d
  change lin (line A).hom w u = d at hu'
  have red := fun i => mapLin T (h i) (hu i) w v (g i) (hm i) (hr i)
  have hru : ∀ j, φ.hom (u j) = 0 := by
    apply detectZero hv V hc (fun j => φ.hom (u j))
    intro i
    rw [← red,hu']
    fin_cases i
    · exact (congrArg (g 0) hd0).trans ht
    · change g 1 (loc (C.opens 1) d) = 0
      have h1 := he 1
      rw [C.self,one_smul,map_add,hm] at h1
      rw [hd1,linSub,locSub,map_add,hm,map_sub,red 1 c]
      have hz : lin T.structureMap v (fun j => φ.hom (c j)) = 0 := by simp [lin,hrc]
      rw [hz, show loc (V 1) (0 : Γ(F,⊤)) = 0 from map_zero _,sub_zero]
      exact h1
  refine ⟨a-c,b-u,by simp [hrc],by simp [hru],?_⟩
  intro i
  rw [linSub _ _ b u,hu',locSub,smul_sub,← add_sub_assoc,sub_eq_zero]
  fin_cases i
  · simpa [C.self, hd0] using eq
  · simpa [C.self] using hd1.symm


open private coefficient_injective from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

lemma upperRelation (C : StandardCharts (Spec A) 1) (q : Tuple (line A).left 1)
    (hq : HasChartCoordinates C q (𝟙 (line A))) {G : (line A).left.Modules}
    (w : Fin r → Γ(G,⊤)) (a : Fin r → Fin 2 → A) (i : Fin 2)
    (ha : C.coord i 0 • loc (C.opens i) (lin (line A).hom w (fun j => a j 0)) +
      C.coord i 1 • loc (C.opens i) (lin (line A).hom w (fun j => a j 1)) = 0) :
    let U := nonvanishing (q.sectionAt i)
    ∀ z : Fin 2 → Γ((line A).left,U),
      (∀ k, z k • loc U (q.sectionAt i) = loc U (q.sectionAt k)) →
      (∑ j, (∑ k, (scal (line A).hom U).hom (a j k) * z k) • loc U (w j)) = 0 := by
  let U := nonvanishing (q.sectionAt i)
  intro _ z hz
  have h : U = C.opens i := (hq i).choose
  let z' := fun k => Scheme.Hom.appLE (𝟙 (line A).left) (C.opens i) U h.le (C.coord i k)
  have he : z = z' := by
    funext k
    exact coefficient_injective q i le_rfl ((hz k).trans ((hq i).choose_spec k))
  rw [he]
  suffices aux : ∀ (W : (line A).left.Opens) (e : W = C.opens i),
      (∑ j, (∑ k, (scal (line A).hom W).hom (a j k) *
        Scheme.Hom.appLE (𝟙 (line A).left) (C.opens i) W e.le (C.coord i k)) • loc W (w j)) = 0 from aux U h
  intro W e
  subst W
  rw [expandForm]
  have hi : Scheme.Hom.appLE (𝟙 (line A).left) (C.opens i) (C.opens i) le_rfl = 𝟙 _ := by
    simp [Scheme.Hom.appLE]
    exact (line A).left.presheaf.map_id _
  simp only [hi,ConcreteCategory.id_apply]
  exact ha

lemma columnZero {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (w : Fin r → P) (m : Fin r → Fin s → R)
    (h : ∀ a : Fin r → R, (∑ j, a j • w j) = 0 ↔
      ∃ b : Fin s → R, (fun j => ∑ l, m j l * b l) = a) (l : Fin s) :
    ∑ j, m j l • w j = 0 := by
  apply (h (fun j => m j l)).mpr
  refine ⟨Pi.single l 1,?_⟩
  funext j
  simp [Pi.single_apply]

theorem liftRelations : Specs.GeoVolumeTwo.EtaFrameRelations.liftRelations.{u} := by
  intro A B _ _ _ _ φ hs hn q hq T t ht G hg F e r s v M hm hv _ w hw hred
  obtain ⟨C,_,hc⟩ := hq
  let V := fun i : Fin 2 => nonvanishing (t.sectionAt i)
  have ht' : HasChartCoordinates C (T := Over.mk (T.projection ≫ (line A).hom)) t
      (Over.homMk T.projection rfl) := by
    let p : Over.mk (T.projection ≫ (line A).hom) ⟶ line A := Over.homMk T.projection rfl
    have h := chartCoordinates_pullback q _ hc p
    rw [Category.comp_id] at h
    apply chartCoordinates_of_iso _ h
    exact ht
  have h (i) : V i = T.projection ⁻¹ᵁ C.opens i := (ht' i).choose
  have hu (i) : IsAffineOpen (C.opens i) := by
    obtain ⟨d,_,_⟩ := C.affineCoordinates i
    exact IsAffine.of_isIso (C.affineIso i ≪≫ d).hom
  choose g hk hsm hr using fun i => chartMap T (h i) (hu i) (hm i).1 hg e hs
  have hr' (i j) : g i (loc (C.opens i) (w j)) = loc (V i) (v j) := by
    rw [← hred]
    exact hr i (w j)
  have hev : Function.Surjective (fun b : Fin r → Γ(T.scheme,V 0) =>
      ∑ j, b j • loc (V 0) (v j)) := by
    obtain ⟨_,_,_,_,_,hs,_⟩ := hm 0
    exact hs
  choose L hL using fun j l k => hs (M j l k)
  have he (l : Fin s) (i : Fin 2) :
      g i (C.coord i 0 • loc (C.opens i) (lin (line A).hom w (fun j => L j l 0)) +
        C.coord i 1 • loc (C.opens i) (lin (line A).hom w (fun j => L j l 1))) = 0 := by
    obtain ⟨_,hin,z,hz,_,_,hex⟩ := hm i
    have hz' (k) : (T.projection.appLE _ _ (h i).le).hom (C.coord i k) = z k :=
      hin.1 (((ht' i).choose_spec k).symm.trans (hz k).symm)
    have H := columnZero (fun j => loc (V i) (v j))
      (fun j l => ∑ k, (scal T.structureMap (V i)).hom (M j l k) * z k) hex l
    rw [expandForm T.structureMap v (V i) z (fun j => M j l)] at H
    rw [map_add,hsm,hsm,hz',hz',
      mapLin T (h i) (hu i) w v _ (hsm i) (hr' i),
      mapLin T (h i) (hu i) w v _ (hsm i) (hr' i)]
    simp_rw [hL]
    exact H
  choose a b ha hb hab using fun l => liftColumn hs hn C T w v hw.1 hv V
    (cover_of_generates t) h hu g hk hsm hr' hev _ _ (he l)
  let N := fun j l => ![a l j, b l j]
  refine ⟨N, ?_, ?_⟩
  · intro j l k
    fin_cases k
    · exact (ha l j).trans (hL j l 0)
    · exact (hb l j).trans (hL j l 1)
  · intro i _ _ z hz l
    exact upperRelation C q hc w (fun j => N j l) i (hab l i) z hz

end GeoVolumeTwo.EtaFrameRelations

