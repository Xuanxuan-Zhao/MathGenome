import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLineFrameLift
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLineSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFrameAffine
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFrameCohomology
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFrameRelations
import Mathlib.RingTheory.Nakayama

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.GeoVolumeTwo.EtaLineSections
universe u
noncomputable section
namespace GeoVolumeTwo.EtaLineFrameLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {A B : CommRingCat.{u}} {X : Scheme.{u}}

lemma transportBasis (p : X ⟶ Spec A) {F H : X.Modules} (e : F ≅ H)
    {r : ℕ} {v : Fin r → Γ(F, ⊤)} (hv : basis p v) :
    basis p (G := H) (fun i => e.hom.app ⊤ (v i)) := by
  have h := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).comp hv
  unfold basis at *
  simpa only [Function.comp_def, map_sum, Scheme.Modules.Hom.app_smul] using h

/-- Lift exactly the ordered quotient frame through the specified identification. -/
theorem liftQuotient [IsArtinianRing A] [IsLocalRing A]
    [IsArtinianRing B] [IsLocalRing B] {φ : A ⟶ B}
    (hs : Function.Surjective φ.hom) (hn : IsNilpotent (RingHom.ker φ.hom))
    (T : BaseExtension (line A).hom φ) (G : (line A).left.Modules)
    (hg : IsFiniteLocallyFree G) (hz : special G)
    {F : T.scheme.Modules} (e : T.coefficient G ≅ F)
    {r : ℕ} (v : Fin r → Γ(F, ⊤)) (hv : basis T.structureMap v) :
    ∃ w : Fin r → Γ(G, ⊤),
      (basis (line A).hom w ∧ ∀ {D : CommRingCat.{u}} {ψ : A ⟶ D}
        (S : BaseExtension (line A).hom ψ), basis S.structureMap (G := S.coefficient G)
          (fun i => pullSection S.projection (w i))) ∧
      ∀ i, e.hom.app ⊤ (pullSection T.projection (w i)) = v i := by
  obtain ⟨w, hw, hred⟩ := EtaLineSections.lift φ hs hn T G hg hz _
    (transportBasis _ e.symm hv)
  refine ⟨w, ⟨hw, fun S => ((EtaLineSections.sections A G hg hz).2 S).2 w hw⟩, ?_⟩
  intro i
  rw [hred, Iso.symm_hom, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    e.inv_hom_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

section Algebra
variable {R P Q L : Type*} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup L] [Module R L] {I : Ideal R}

lemma spans [Module.Finite R P] (hn : IsNilpotent I) (N : Submodule R P)
    (h : ∀ x : P, ∃ y ∈ N, x - y ∈ I • (⊤ : Submodule R P)) : ∀ x, x ∈ N := by
  have hj : I ≤ Ideal.jacobson ⊥ := by
    apply le_trans _ Ideal.radical_le_jacobson
    obtain ⟨n, hI⟩ := hn
    exact fun x hx => ⟨n, by simpa only [hI, Ideal.zero_eq_bot] using Ideal.pow_mem_pow hx n⟩
  have ht : ⊤ ≤ N ⊔ I • (⊤ : Submodule R P) := by
    intro x _
    obtain ⟨y, hy, hx⟩ := h x
    exact Submodule.mem_sup.mpr ⟨y, hy, x-y, hx, add_sub_cancel _ _⟩
  exact fun x => Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hj ht
    (Submodule.mem_top)

/-- A complex of projectives lifting a short exact sequence is split exact.
The three approximation hypotheses express exactness modulo I. -/
theorem liftExact [Module.Finite R P] [Module.Finite R Q] [Module.Finite R L]
    [Module.Projective R Q] [Module.Projective R P]
    (hn : IsNilpotent I) (m : L →ₗ[R] P) (ev : P →ₗ[R] Q)
    (hcomp : ∀ b, ev (m b) = 0)
    (hi : ∀ b, m b = 0 → b ∈ I • (⊤ : Submodule R L))
    (hs : ∀ y, ∃ a, y - ev a ∈ I • (⊤ : Submodule R Q))
    (he : ∀ a, ev a = 0 → ∃ b, a - m b ∈ I • (⊤ : Submodule R P)) :
    (∃ d : P →ₗ[R] L, ∀ b, d (m b) = b) ∧ Function.Surjective ev ∧
    ∀ a, ev a = 0 ↔ ∃ b, m b = a := by
  have sur : Function.Surjective ev := by
    apply spans hn (LinearMap.range ev)
    intro y
    obtain ⟨a, ha⟩ := hs y
    exact ⟨_, ⟨a, rfl⟩, ha⟩
  obtain ⟨s, hs'⟩ := Module.projective_lifting_property ev LinearMap.id sur
  have sec : ∀ y, ev (s y) = y := fun y => LinearMap.congr_fun hs' y
  let p := LinearMap.id (R := R) (M := P) - s.comp ev
  have hp (a : P) : ev (p a) = 0 := by simp [p, sec]
  have gen : ∀ a, a ∈ LinearMap.range m ⊔ LinearMap.range s := by
    apply spans hn
    intro a
    obtain ⟨b, hb⟩ := he _ (hp a)
    refine ⟨m b + s (ev a), Submodule.mem_sup.mpr
      ⟨_, ⟨b, rfl⟩, _, ⟨ev a, rfl⟩, rfl⟩, ?_⟩
    rw [add_comm, ← sub_sub]
    exact hb
  have ex (a : P) (ha : ev a = 0) : ∃ b, m b = a := by
    obtain ⟨_, ⟨b, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (gen a)
    rw [map_add, hcomp, sec, zero_add] at ha
    exact ⟨b, by rw [ha, map_zero, add_zero]⟩
  refine ⟨?_, sur, fun a => ⟨ex a, by rintro ⟨b, rfl⟩; exact hcomp b⟩⟩
  let t := p.codRestrict (LinearMap.range m) fun a => ex _ (hp a)
  obtain ⟨d, hd⟩ := Module.projective_lifting_property m.rangeRestrict t
    (by rintro ⟨_, b, rfl⟩; exact ⟨b, rfl⟩)
  have hdm (b : L) : m (d (m b)) = m b := by
    have h : m (d (m b)) = p (m b) := congrArg Subtype.val (LinearMap.congr_fun hd (m b))
    simpa [p, hcomp] using h
  have hsur : Function.Surjective (d.comp m) := by
    apply spans hn (LinearMap.range (d.comp m))
    intro b
    exact ⟨d (m b), ⟨b, rfl⟩, hi _ (by rw [map_sub, hdm, sub_self])⟩
  refine ⟨d, fun b => ?_⟩
  obtain ⟨c, rfl⟩ := hsur b
  exact congrArg d (hdm c)

variable {S : Type*} [CommRing S] {r s : ℕ}

lemma coordKernel (f : R →+* S) (a : Fin r → R) (h : ∀ i, f (a i) = 0) :
    a ∈ RingHom.ker f • (⊤ : Submodule R (Fin r → R)) := by
  have ha : ∑ i, a i • (Pi.single i (1 : R) : Fin r → R) = a := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← ha]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (show a i ∈ RingHom.ker f from h i) Submodule.mem_top

/-- Transfer exactness for the two frames on one affine chart. -/
lemma chartExact {D : Type*} [AddCommGroup D] [Module S D]
    [Module.Finite R Q] [Module.Projective R Q]
    (f : R →+* S) (hf : Function.Surjective f) (hn : IsNilpotent (RingHom.ker f))
    (g : Q →+ D) (hg : ∀ x, g x = 0 → x ∈ RingHom.ker f • (⊤ : Submodule R Q))
    (hsmul : ∀ (a : R) x, g (a • x) = f a • g x)
    (C : Fin r → Fin s → R) (B : Fin r → Fin s → S)
    (hc : ∀ i j, f (C i j) = B i j)
    (w : Fin r → Q) (v : Fin r → D) (hw : ∀ i, g (w i) = v i)
    (rel : ∀ l, ∑ j, C j l • w j = 0)
    (exactB :
      let m := fun (b : Fin s → S) (j : Fin r) => ∑ l, B j l * b l
      let ev := fun a : Fin r → S => ∑ j, a j • v j
      (∃ d : (Fin r → S) →ₗ[S] (Fin s → S), ∀ b, d (m b) = b) ∧
        Function.Surjective ev ∧ ∀ a, ev a = 0 ↔ ∃ b, m b = a) :
    let m := fun (b : Fin s → R) (j : Fin r) => ∑ l, C j l * b l
    let ev := fun a : Fin r → R => ∑ j, a j • w j
    (∃ d : (Fin r → R) →ₗ[R] (Fin s → R), ∀ b, d (m b) = b) ∧
      Function.Surjective ev ∧ ∀ a, ev a = 0 ↔ ∃ b, m b = a := by
  let m : (Fin s → R) →ₗ[R] (Fin r → R) :=
    { toFun := fun b j => ∑ l, C j l * b l
      map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm] }
  let ev : (Fin r → R) →ₗ[R] Q :=
    { toFun := fun a => ∑ j, a j • w j
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  obtain ⟨⟨d, hd⟩, hs, he⟩ := exactB
  have red (a : Fin r → R) : g (ev a) = ∑ j, f (a j) • v j := by
    simp [ev, map_sum, hsmul, hw]
  apply liftExact hn m ev
  · intro b
    change (∑ j, (∑ l, C j l * b l) • w j) = 0
    simp_rw [Finset.sum_smul, mul_comm (C _ _) _, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, rel, smul_zero, Finset.sum_const_zero]
  · intro b hb
    apply coordKernel
    have h : (fun j => ∑ l, B j l * f (b l)) = 0 := by
      funext j
      simpa [m, hc] using congrArg f (congrFun hb j)
    have H := hd (fun i => f (b i))
    dsimp only at H
    rw [h, map_zero] at H
    exact fun i => congrFun H.symm i
  · intro y
    obtain ⟨a, ha⟩ := hs (g y)
    choose b hb using fun i => hf (a i)
    exact ⟨b, hg _ (by rw [map_sub, red]; simp_rw [hb]; exact sub_eq_zero.mpr ha.symm)⟩
  · intro a ha
    obtain ⟨b, hb⟩ := (he (fun j => f (a j))).mp (by dsimp only; rw [← red, ha, map_zero])
    choose c hc' using fun i => hf (b i)
    refine ⟨c, coordKernel f _ fun j => ?_⟩
    simp only [Pi.sub_apply, map_sub, sub_eq_zero]
    simpa [m, hc, hc'] using (congrFun hb j).symm

end Algebra

open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open SchemeFoundations.LineBundleSpecs (restrictSection nonvanishing)
open SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private nonvanishing_frame chartCoordinates_pullback chartCoordinates_of_iso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private restrictModule_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

lemma chartFrame {X : Scheme.{u}} (q : Tuple X 1) (i : Fin 2) :
    let U := nonvanishing (q.sectionAt i)
    Function.Bijective (fun a : Γ(X,U) =>
      a • restrictSection (homOfLE (le_top : U ≤ ⊤)) (q.sectionAt i)) := by
  have h := (isIso_sectionMap_iff _).mp (nonvanishing_frame (q.sectionAt i)) _ le_rfl
  change Function.Bijective (fun a => a • restrictModule le_rfl
    (restrictModule (V := nonvanishing (q.sectionAt i)) le_top (q.sectionAt i))) at h
  rw [show (fun a : Γ(X, nonvanishing (q.sectionAt i)) => a • restrictModule le_rfl
    (restrictModule (V := nonvanishing (q.sectionAt i)) le_top (q.sectionAt i))) =
    (fun a => a • restrictModule le_top (q.sectionAt i)) from by
      funext a; rw [restrictModule_comp]] at h
  exact h

lemma chartAffine {q : Tuple (line A).left 1} {C : StandardCharts (Spec A) 1}
    (hq : HasChartCoordinates C q (𝟙 (line A))) (i : Fin 2) :
    IsAffineOpen (nonvanishing (q.sectionAt i)) := by
  obtain ⟨e, _, _⟩ := C.affineCoordinates i
  rw [show nonvanishing (q.sectionAt i) = C.opens i from (hq i).choose]
  exact IsAffine.of_isIso (C.affineIso i ≪≫ e).hom

lemma pulledCoordinates {q : Tuple (line A).left 1} {C : StandardCharts (Spec A) 1}
    (hq : HasChartCoordinates C q (𝟙 (line A))) {φ : A ⟶ B}
    (T : BaseExtension (line A).hom φ) (t : Tuple T.scheme 1)
    (ht : IsPulledBack T.projection q t) :
    HasChartCoordinates C (T := Over.mk (T.projection ≫ (line A).hom)) t
      (Over.homMk T.projection rfl) := by
  let g : Over.mk (T.projection ≫ (line A).hom) ⟶ line A := Over.homMk T.projection rfl
  have h := chartCoordinates_pullback q _ hq g
  rw [Category.comp_id] at h
  apply chartCoordinates_of_iso _ h
  exact ht

lemma scalarReduction {p : X ⟶ Spec A} {φ : A ⟶ B} (T : BaseExtension p φ)
    (U : X.Opens) (V : T.scheme.Opens) (h : V ≤ T.projection ⁻¹ᵁ U) :
    ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top) ≫ T.projection.appLE U V h =
      φ ≫ (Scheme.ΓSpecIso B).inv ≫ T.structureMap.appLE ⊤ V le_top := by
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE, ← Category.assoc φ,
    Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  unfold Scheme.Hom.appTop
  erw [Scheme.Hom.app_eq_appLE (Spec.map φ), Scheme.Hom.appLE_comp_appLE]
  congr 1
  generalize_proofs h₁ h₂
  exact (show ∀ (a b : T.scheme ⟶ Spec A) (_ : a = b) (ha : V ≤ a ⁻¹ᵁ ⊤)
      (hb : V ≤ b ⁻¹ᵁ ⊤), a.appLE ⊤ V ha = b.appLE ⊤ V hb from
    by rintro a _ rfl _ _; rfl) _ _ T.cartesian.w _ _

lemma coordReduction {q : Tuple (line A).left 1} {C : StandardCharts (Spec A) 1}
    (hq : HasChartCoordinates C q (𝟙 (line A))) {φ : A ⟶ B}
    (T : BaseExtension (line A).hom φ) (t : Tuple T.scheme 1)
    (ht : IsPulledBack T.projection q t) (i : Fin 2) :
    let U := nonvanishing (q.sectionAt i)
    let V := nonvanishing (t.sectionAt i)
    ∃ h : V = T.projection ⁻¹ᵁ U, ∃ z : Fin 2 → Γ((line A).left, U),
      (∀ k, z k • restrictModule (V := U) le_top (q.sectionAt i) =
        restrictModule (V := U) le_top (q.sectionAt k)) ∧
      ∀ k, T.projection.appLE U V h.le (z k) • restrictModule (V := V) le_top (t.sectionAt i) =
        restrictModule (V := V) le_top (t.sectionAt k) := by
  obtain ⟨hu, hcu⟩ := hq i
  obtain ⟨hv, hcv⟩ := pulledCoordinates hq T t ht i
  let U := nonvanishing (q.sectionAt i)
  let V := nonvanishing (t.sectionAt i)
  have h : V = T.projection ⁻¹ᵁ U := hv.trans
    (congrArg (fun W => T.projection ⁻¹ᵁ W) hu.symm)
  refine ⟨h, fun k => Scheme.Hom.appLE (𝟙 (line A).left) (C.opens i) U hu.le (C.coord i k),
    fun k => (hcu k).symm, fun k => ?_⟩
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  simp only [Category.comp_id]
  exact (hcv k).symm

/-- Passing from lifted relations to the full presentation requires only the
affine description of the reduction of the coefficient sheaf. -/
theorem presentationOfRelations {φ : A ⟶ B}
    {q : Tuple (line A).left 1} {C : StandardCharts (Spec A) 1}
    (hq : HasChartCoordinates C q (𝟙 (line A)))
    (T : BaseExtension (line A).hom φ) (t : Tuple T.scheme 1)
    (ht : IsPulledBack T.projection q t)
    {G : (line A).left.Modules} {F : T.scheme.Modules}
    {r s : ℕ} (v : Fin r → Γ(F, ⊤)) (M : Fin r → Fin s → Fin 2 → B)
    (w : Fin r → Γ(G, ⊤)) (N : Fin r → Fin s → Fin 2 → A)
    (hN : ∀ i j k, φ.hom (N i j k) = M i j k)
    (hAffine : ∀ (U : (line A).left.Opens) (V : T.scheme.Opens)
      (h : V = T.projection ⁻¹ᵁ U), IsAffineOpen U →
      let f := (T.projection.appLE U V h.le).hom
      Module.Finite Γ((line A).left,U) Γ(G,U) ∧ Module.Projective Γ((line A).left,U) Γ(G,U) ∧
      Function.Surjective f ∧ IsNilpotent (RingHom.ker f) ∧
      ∃ g : Γ(G,U) →+ Γ(F,V),
        (∀ x, g x = 0 → x ∈ RingHom.ker f • (⊤ : Submodule Γ((line A).left,U) Γ(G,U))) ∧
        (∀ (a : Γ((line A).left,U)) x, g (a • x) = f a • g x) ∧
        ∀ j, g (restrictModule le_top (w j)) = restrictModule le_top (v j))
    (hrel : ∀ i : Fin 2,
      let U := nonvanishing (q.sectionAt i)
      let x := fun k : Fin 2 => restrictModule (V := U) le_top (q.sectionAt k)
      ∀ z : Fin 2 → Γ((line A).left, U), (∀ k, z k • x i = x k) →
        ∀ l, ∑ j, (∑ k, ((Scheme.ΓSpecIso _).inv ≫ (line A).hom.appLE ⊤ U le_top).hom
          (N j l k) * z k) • restrictModule (V := U) le_top (w j) = 0)
    (hM : (∀ i : Fin 2,
          let U := nonvanishing (t.sectionAt i)
          let x := fun k : Fin 2 => restrictSection (homOfLE (le_top : U ≤ ⊤)) (t.sectionAt k)
          IsAffineOpen U ∧ Function.Bijective (fun a : Γ(T.scheme, U) => a • x i) ∧
          ∃ z : Fin 2 → Γ(T.scheme, U), (∀ k, z k • x i = x k) ∧
            let m := fun (b : Fin s → Γ(T.scheme, U)) (j : Fin r) =>
              ∑ l, (∑ k, ((Scheme.ΓSpecIso _).inv ≫ T.structureMap.appLE ⊤ U le_top).hom (M j l k) * z k) * b l
            let ev := fun a : Fin r → Γ(T.scheme, U) =>
              ∑ j, a j • restrictSection (homOfLE (le_top : U ≤ ⊤)) (v j)
            (∃ d : (Fin r → Γ(T.scheme, U)) →ₗ[Γ(T.scheme, U)] (Fin s → Γ(T.scheme, U)),
              ∀ b, d (m b) = b) ∧ Function.Surjective ev ∧
              ∀ a, ev a = 0 ↔ ∃ b, m b = a)) :
    (∀ i : Fin 2,
          let U := nonvanishing (q.sectionAt i)
          let x := fun k : Fin 2 => restrictSection (homOfLE (le_top : U ≤ ⊤)) (q.sectionAt k)
          IsAffineOpen U ∧ Function.Bijective (fun a : Γ((line A).left, U) => a • x i) ∧
          ∃ z : Fin 2 → Γ((line A).left, U), (∀ k, z k • x i = x k) ∧
            let m := fun (b : Fin s → Γ((line A).left, U)) (j : Fin r) =>
              ∑ l, (∑ k, ((Scheme.ΓSpecIso _).inv ≫ (line A).hom.appLE ⊤ U le_top).hom (N j l k) * z k) * b l
            let ev := fun a : Fin r → Γ((line A).left, U) =>
              ∑ j, a j • restrictSection (homOfLE (le_top : U ≤ ⊤)) (w j)
            (∃ d : (Fin r → Γ((line A).left, U)) →ₗ[Γ((line A).left, U)] (Fin s → Γ((line A).left, U)),
              ∀ b, d (m b) = b) ∧ Function.Surjective ev ∧
              ∀ a, ev a = 0 ↔ ∃ b, m b = a) := by
  intro i
  let U := nonvanishing (q.sectionAt i)
  let V := nonvanishing (t.sectionAt i)
  obtain ⟨h,z,hz,hz'⟩ := coordReduction hq T t ht i
  have hu := chartAffine hq i
  refine ⟨hu, chartFrame q i, z, hz, ?_⟩
  obtain ⟨_, hb, y, hy, hB⟩ := hM i
  obtain ⟨hfin, hproj, hs, hn, g, hg, hsmul, hw⟩ := hAffine U V h hu
  let f := (T.projection.appLE U V h.le).hom
  have hzy : ∀ k, f (z k) = y k := fun k => hb.1 ((hz' k).trans (hy k).symm)
  let a := ((Scheme.ΓSpecIso A).inv ≫ (line A).hom.appLE ⊤ U le_top).hom
  let b := ((Scheme.ΓSpecIso B).inv ≫ T.structureMap.appLE ⊤ V le_top).hom
  have hab (x : A) : f (a x) = b (φ.hom x) :=
    congrArg (fun l : A ⟶ Γ(T.scheme,V) => l.hom x) (scalarReduction T U V h.le)
  exact chartExact f hs hn g hg hsmul (fun j l => ∑ k, a (N j l k) * z k)
    (fun j l => ∑ k, b (M j l k) * y k)
    (by intros; simp only [map_sum, map_mul, hab, hzy, hN])
    (fun j => restrictModule (V := U) le_top (w j))
    (fun j => restrictModule (V := V) le_top (v j)) hw (hrel i z hz) hB

/-- Lift the quotient frame and its ordered linear relations together.
The chart presentation itself gives the special-fibre vanishing. -/
theorem liftPresentation : Specs.GeoVolumeTwo.EtaLineFrameLift.liftPresentation.{u} := by
  intro A B _ _ _ _ φ hs hn q hq T t ht G hg F e r s v M hm
  obtain ⟨hv, hz⟩ := EtaFrameCohomology.frame φ hs hn q hq T t ht G hg F e v M hm
  obtain ⟨w, hw, hred⟩ := liftQuotient hs hn T G hg hz e v hv
  obtain ⟨N, hN, hrel⟩ := EtaFrameRelations.liftRelations φ hs hn q hq T t ht G hg F e
    v M hm hv hz w hw hred
  have ha := EtaFrameAffine.reduction φ hs hn T G hg e v w hred
  obtain ⟨C, _, hc⟩ := hq
  exact ⟨hv, w, N, hw, presentationOfRelations hc T t ht v M w N hN ha hrel hm, hred, hN⟩

end GeoVolumeTwo.EtaLineFrameLift
