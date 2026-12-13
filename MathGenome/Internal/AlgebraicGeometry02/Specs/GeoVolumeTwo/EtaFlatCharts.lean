import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatAlgebra
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Limits
open Specs.GeoVolumeTwo.EtaTorsorParam
open GeoVolumeTwo GeoVolumeTwo.EtaFlatLift
open Specs.SchemeFoundations.RepresentableProjectivePoints (IsPulledBack)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open SchemeFoundations.LineBundleSpecs (nonvanishing tensorSection)
open private Frame Frame.power Frame.sec Frame.mk from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaFlatCharts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def geometry : Prop :=
  ∀ {R : Type u} [CommRing R] (C : Charts (.of R)) (A : Type u) [CommRing A] [Algebra R A],
    Nonempty (Geometry C A)

def baseChange : Prop :=
  ∀ {R : Type u} [CommRing R] {C : Charts (.of R)}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (G : Geometry C A) (H : Geometry C B) (q : A →ₐ[R] B),
    ∃ p : (P (.of B)).left ⟶ (P (.of A)).left,
      IsPullback p (P (.of B)).hom (P (.of A)).hom (along q).left ∧
      p ≫ G.p = H.p ∧ IsPulledBack p G.q H.q ∧
      ∀ {Z : Over (P (.of R)).left} (W : (total Z (test R A)).Etale)
        (V : (total Z (test R B)).Etale) (g : V.left ⟶ W.left),
        IsPullback g V.hom W.hom (changeTotal Z (along q)) →
        IsPullback g (toLine H V) (toLine G W) p

def bundles : Prop :=
  ∀ {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    {A : Type u} [CommRing A] [Algebra R A] [IsFinite Z.hom] [Flat Z.hom]
    [LocallyOfFinitePresentation Z.hom] (G : Geometry C A)
    (W : (total Z (test R A)).Etale) [IsFinite W.hom],
    IsFiniteLocallyFree (pushed G W) ∧ ∀ e : ℤ, IsFiniteLocallyFree (twisted G W e)

variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
  {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
  (W : (total Z (test R A)).Etale) {D F : Probe C} (t : D.overBase ⟶ test R A)
abbrev chart (i : Fin 2) := nonvanishing (G.q.sectionAt i)
lemma chart_eq (i : Fin 2) : chart G i = G.p ⁻¹ᵁ C.opens i := (G.charts i).choose
abbrev fst : localSpace W t ⟶ W.left := pullback.fst _ _
def point : D.V ⟶ (P (.of A)).left := G.pb.lift D.p t.left (Over.w t).symm
abbrev snd := pullback.snd W.hom (onProbe Z t) ≫ pullback.snd Z.hom D.p
variable {i : Fin 2} {U V : (P (.of A)).left.Opens} (a : IsAffineOpen U) (h : U ≤ chart G i)
def probe : Probe C where
  V := U.toScheme
  affine := a
  p := U.ι ≫ G.p
  i := i
  inside := by
    rw [Scheme.Hom.comp_preimage]
    exact (show ⊤ ≤ U.ι ⁻¹ᵁ U by simp).trans (U.ι.preimage_mono (h.trans (chart_eq G i).le))

def param : (probe G a h).overBase ⟶ test R A :=
  Over.homMk (U.ι ≫ (P (.of A)).hom) (by
    change _ = (U.ι ≫ G.p) ≫ (P (.of R)).hom
    rw [Category.assoc,Category.assoc,G.pb.w])

lemma probe_inc (b : IsAffineOpen V) (k : V ≤ U) : (P (.of A)).left.homOfLE k ≫ (probe G a h).p =
    (probe G b (k.trans h)).p := by
  change _ ≫ U.ι ≫ G.p = V.ι ≫ G.p
  simp

lemma param_inc (b : IsAffineOpen V) (k : V ≤ U) : (P (.of A)).left.homOfLE k ≫ (param G a h).left =
    (param G b (k.trans h)).left := by
  change _ ≫ U.ι ≫ (P (.of A)).hom = V.ι ≫ (P (.of A)).hom
  simp


/-- The coordinate frame raised to the power used in the presented sheaf. -/
def powerSection (i : Fin 2) (e : ℤ) :=
  Frame.sec (Frame.power (Frame.mk _
    (SchemeFoundations.LineBundles.nonvanishingTrivializes _ _ _ (G.q.sectionAt i) le_top)) (-e))

/-- One simultaneous evaluation on all probes and all affine subopens.
The frame equation fixes the normalization even for negative exponents. -/
structure Evaluation (G : Geometry C A) (W : (total Z (test R A)).Etale) (e : ℤ) where
  affine (i : Fin 2) : IsAffineOpen (chart G i)
  square (D : Probe C) (t : D.overBase ⟶ test R A) :
    IsPullback (fst W t) (snd W t) (toLine G W) (point G t)
  read (D : Probe C) (t : D.overBase ⟶ test R A) : Γ(twisted G W e,⊤) →+ sections W t
  change (D F : Probe C) (t : D.overBase ⟶ test R A) (v : F.overBase ⟶ test R A)
    (f : F.V ⟶ D.V) (h : f ≫ D.p = F.p) (k : f ≫ t.left = v.left) :
    ∃ u : F.ringˣ, (u : F.ring) = F.coord D.i ∧ ∀ x : Γ(twisted G W e,⊤),
      (transition W t v f h k).appTop (read D t x) =
        (snd W v).appTop (↑(u ^ e) : F.ring) * read F v x
  untwist {i : Fin 2} {U : (P (.of A)).left.Opens} (h : U ≤ chart G i) :
    Γ(twisted G W e,U) ≃ₗ[Γ((P (.of A)).left,U)] Γ(pushed G W,U)
  frame {i : Fin 2} {U : (P (.of A)).left.Opens} (h : U ≤ chart G i) (x : Γ(twisted G W e,U)) :
    tensorSection (pushed G W) _ U (untwist h x) (restrictModule h (powerSection G i e)) = x
  formula (D : Probe C) (t : D.overBase ⟶ test R A) (x : Γ(twisted G W e,⊤))
    {U : (P (.of A)).left.Opens} (h : U ≤ chart G D.i) (l : ⊤ ≤ point G t ⁻¹ᵁ U) :
    read D t x = (fst W t).appLE (toLine G W ⁻¹ᵁ U) ⊤
      (by rw [← Scheme.Hom.comp_preimage,(square D t).w,Scheme.Hom.comp_preimage]
          exact (show ⊤ ≤ snd W t ⁻¹ᵁ ⊤ from le_rfl).trans ((snd W t).preimage_mono l))
      (untwist h (restrictModule le_top x))
  push {i : Fin 2} {U : (P (.of A)).left.Opens} (a : IsAffineOpen U) (h : U ≤ chart G i) :
    Γ(pushed G W,U) ≃+ sections W (param G a h)
  pull {i : Fin 2} {U : (P (.of A)).left.Opens} (a : IsAffineOpen U) (h : U ≤ chart G i) (x : Γ(pushed G W,U)) :
    ∃ l : ⊤ ≤ fst W (param G a h) ⁻¹ᵁ (toLine G W ⁻¹ᵁ U),
      push a h x = (fst W (param G a h)).appLE _ ⊤ l x
  scalar {i : Fin 2} {U : (P (.of A)).left.Opens} (a : IsAffineOpen U) (h : U ≤ chart G i) (c : Γ((P (.of A)).left,U)) (x : Γ(pushed G W,U)) :
    push a h (c • x) =
      (snd W (param G a h)).appTop (U.topIso.inv c) * push a h x
  eval {i : Fin 2} {U : (P (.of A)).left.Opens} (a : IsAffineOpen U) (h : U ≤ chart G i) :
    Γ(twisted G W e,U) ≃+ sections W (param G a h)
  factor {i : Fin 2} {U : (P (.of A)).left.Opens} (a : IsAffineOpen U) (h : U ≤ chart G i) (x : Γ(twisted G W e,U)) :
    eval a h x = push a h (untwist h x)
  globalValue {i : Fin 2} {U : (P (.of A)).left.Opens} (a : IsAffineOpen U) (h : U ≤ chart G i) (x : Γ(twisted G W e,⊤)) :
    eval a h (restrictModule le_top x) = read _ (param G a h) x
  res {i : Fin 2} {U : (P (.of A)).left.Opens} (a : IsAffineOpen U) (h : U ≤ chart G i)
    {V : (P (.of A)).left.Opens} (b : IsAffineOpen V) (k : V ≤ U) (x : Γ(twisted G W e,U)) :
    (transition W (param G a h) (param G b (k.trans h)) ((P (.of A)).left.homOfLE k)
      (probe_inc G a h b k) (param_inc G a h b k)).appTop (eval a h x) =
      eval b (k.trans h) (restrictModule k x)

def evaluations : Prop :=
  ∀ {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
    (W : (total Z (test R A)).Etale) (e : ℤ), Nonempty (Evaluation G W e)

end Specs.GeoVolumeTwo.EtaFlatCharts
