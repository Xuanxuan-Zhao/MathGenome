import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RankStratumDeterminant
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical
import Batteries.Tactic.OpenPrivate

/-! The section formula for the determinant assembled over the smooth rank strata. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Specs.SchemeFoundations.SmoothDimensionStrata (dimensionRank dimensionStratum)
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (exteriorProduct)
open Specs.SchemeFoundations.RelativeDifferentialSheaf renaming
  relativeDifferentialForms → differentialForms, relativeDifferentials → differentials,
  relativeDifferential → differential
open Specs.SchemeFoundations.SmoothCenterBlowupCanonical (IsDeterminantPullback)
open Specs.SchemeFoundations.RankStratumDeterminant (RankStratumDeterminantType)

namespace SchemeFoundations.RankStratumDeterminant

universe u

variable {X Y S T R : Scheme.{u}}

open private adjoint_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalDifferentialSequence
open private restrict_wedge from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical

/-- The image of the upper rank stratum lies in the corresponding lower one. -/
private lemma stratumRange (s : X ⟶ S) (f : Y ⟶ X) [Smooth s] [Smooth (f ≫ s)]
    (rank_eq : ∀ y, dimensionRank (f ≫ s) y = dimensionRank s (f y)) (d : ℕ) :
    Set.range ((dimensionStratum (f ≫ s) d).ι ≫ f) ⊆
      Set.range (dimensionStratum s d).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨y, rfl⟩
  have hy : y.val ∈ (dimensionStratum (f ≫ s) d : Set Y) := y.property
  rw [(SmoothDimensionStrata.strata (f ≫ s) d).1] at hy
  change f y.val ∈ (dimensionStratum s d : Set X)
  rw [(SmoothDimensionStrata.strata s d).1]
  exact (rank_eq y.val).symm.trans hy

/-- Form the adjoint to the composite along the two sides of the square. -/
private def squarePullbackMap (f : Y ⟶ X) (l : T ⟶ X) (j : R ⟶ Y)
    (g : R ⟶ T) (h : g ≫ l = j ≫ f) {M : X.Modules} {P : T.Modules} {Q : R.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward l).obj P)
    (b : (Scheme.Modules.pullback g).obj P ⟶ Q) :
    (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pushforward j).obj Q :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (a ≫ (Scheme.Modules.pushforward l).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ b) ≫
      (Scheme.Modules.pushforwardComp g l).hom.app Q ≫
      (Scheme.Modules.pushforwardCongr h).hom.app Q ≫
      (Scheme.Modules.pushforwardComp j f).inv.app Q)

private lemma squarePreimage (f : Y ⟶ X) (l : T ⟶ X) (j : R ⟶ Y)
    (g : R ⟶ T) (h : g ≫ l = j ≫ f) (U : X.Opens) :
    j ⁻¹ᵁ (f ⁻¹ᵁ U) = g ⁻¹ᵁ (l ⁻¹ᵁ U) :=
  congrArg (fun k : R ⟶ X ↦ k ⁻¹ᵁ U) h.symm

set_option backward.isDefEq.respectTransparency false in
private lemma squarePullbackMap_app (f : Y ⟶ X) (l : T ⟶ X) (j : R ⟶ Y)
    (g : R ⟶ T) (h : g ≫ l = j ≫ f) {M : X.Modules} {P : T.Modules} {Q : R.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward l).obj P)
    (b : (Scheme.Modules.pullback g).obj P ⟶ Q) (U : X.Opens) (m : Γ(M, U)) :
    (squarePullbackMap f l j g h a b).app (f ⁻¹ᵁ U) (pullSection f M U m) =
    Q.presheaf.map (eqToHom (squarePreimage f l j g h U)).op
      (b.app (g ⁻¹ᵁ (l ⁻¹ᵁ U)) (pullSection g P (l ⁻¹ᵁ U) (a.app U m))) := by
  rw [← adjoint_app, squarePullbackMap, Equiv.apply_symm_apply]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app, Scheme.Modules.pushforwardCongr_hom_app_app]
  change Q.presheaf.map (eqToHom (squarePreimage f l j g h U)).op
    (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ b).app
      (l ⁻¹ᵁ U) (a.app U m)) = _
  rw [adjoint_app]

private def differentialWedge (s : X ⟶ S) (d : ℕ) (U : X.Opens)
    (x : Fin d → Γ(X, U)) : Γ(differentialForms s d, U) :=
  exteriorProduct (differentials s) d U (fun i ↦ (differential s).d (x i))

set_option backward.isDefEq.respectTransparency false in
private lemma differentialWedge_restrict (s : X ⟶ S) (d : ℕ)
    {U V : X.Opens} (h : V ≤ U) (x : Fin d → Γ(X, U)) :
    (differentialForms s d).presheaf.map (homOfLE h).op (differentialWedge s d U x) =
      differentialWedge s d V (fun i ↦ X.presheaf.map (homOfLE h).op (x i)) := by
  unfold differentialWedge
  refine (restrict_wedge (M := differentials s) h d _).trans ?_
  apply congrArg (exteriorProduct (differentials s) d V)
  funext i
  exact ((differential s).d_map (homOfLE h).op (x i)).symm

private def changeDeterminantBase {s : T ⟶ S} {t : R ⟶ S} (g : R ⟶ T)
    (h : g ≫ s = t) (d : ℕ)
    (b : (Scheme.Modules.pullback g).obj (differentialForms s d) ⟶
      differentialForms (g ≫ s) d) :
    (Scheme.Modules.pullback g).obj (differentialForms s d) ⟶
      differentialForms t d :=
  b ≫ eqToHom (congrArg (fun p ↦ differentialForms p d) h)

set_option backward.isDefEq.respectTransparency false in
private lemma changeDeterminantBase_app {s : T ⟶ S} {t : R ⟶ S} (g : R ⟶ T)
    (h : g ≫ s = t) (d : ℕ)
    (b : (Scheme.Modules.pullback g).obj (differentialForms s d) ⟶
      differentialForms (g ≫ s) d) (hb : IsDeterminantPullback s g d b)
    (U : T.Opens) (x : Fin d → Γ(T, U)) :
    (changeDeterminantBase g h d b).app (g ⁻¹ᵁ U)
        (pullSection g (differentialForms s d) U (differentialWedge s d U x)) =
      differentialWedge t d (g ⁻¹ᵁ U) (fun i ↦ g.app U (x i)) := by
  subst t
  simpa only [changeDeterminantBase, eqToHom_refl, Category.comp_id, differentialWedge]
    using hb U x

set_option backward.isDefEq.respectTransparency false in
private lemma differentialWedge_square (t : R ⟶ S) (f : Y ⟶ X) (l : T ⟶ X)
    (j : R ⟶ Y) (g : R ⟶ T) (h : g ≫ l = j ≫ f) (d : ℕ)
    (U : X.Opens) (x : Fin d → Γ(X, U)) :
    (differentialForms t d).presheaf.map (eqToHom (squarePreimage f l j g h U)).op
      (differentialWedge t d (g ⁻¹ᵁ (l ⁻¹ᵁ U)) (fun i ↦ g.app _ (l.app U (x i)))) =
    differentialWedge t d (j ⁻¹ᵁ (f ⁻¹ᵁ U)) (fun i ↦ j.app _ (f.app U (x i))) := by
  let e := squarePreimage f l j g h U
  refine (differentialWedge_restrict t d e.le _).trans ?_
  apply congrArg (differentialWedge t d (j ⁻¹ᵁ (f ⁻¹ᵁ U)))
  funext i
  have ha : (j ≫ f).app U = (g ≫ l).app U ≫ R.presheaf.map (eqToHom e).op :=
    Scheme.Hom.congr_app h.symm U
  exact (congrArg (fun k : Γ(X, U) ⟶ Γ(R, j ⁻¹ᵁ (f ⁻¹ᵁ U)) ↦ k (x i)) ha).symm

set_option backward.isDefEq.respectTransparency false in
/-- Pull the local determinant back through the commuting square and evaluate its
adjoint on a source section whose projection is the specified wedge. -/
private lemma squarePullbackMap_wedge (s : T ⟶ S) (t : R ⟶ S)
    (f : Y ⟶ X) (l : T ⟶ X) (j : R ⟶ Y) (g : R ⟶ T) (h : g ≫ l = j ≫ f)
    (ht : g ≫ s = t) (d : ℕ) {M : X.Modules}
    (a : M ⟶ (Scheme.Modules.pushforward l).obj (differentialForms s d))
    (b : (Scheme.Modules.pullback g).obj (differentialForms s d) ⟶
      differentialForms (g ≫ s) d) (hb : IsDeterminantPullback s g d b)
    (U : X.Opens) (x : Fin d → Γ(X, U)) (m : Γ(M, U))
    (hm : a.app U m = differentialWedge s d (l ⁻¹ᵁ U) (fun i ↦ l.app U (x i))) :
    (squarePullbackMap f l j g h a (changeDeterminantBase g ht d b)).app
      (f ⁻¹ᵁ U) (pullSection f M U m) =
      differentialWedge t d (j ⁻¹ᵁ (f ⁻¹ᵁ U)) (fun i ↦ j.app _ (f.app U (x i))) := by
  rw [squarePullbackMap_app, hm, changeDeterminantBase_app g ht d b hb]
  exact differentialWedge_square t f l j g h d U x

set_option backward.isDefEq.respectTransparency false in
/-- Assemble the determinants of the maps of strata into one morphism, with
the intrinsic wedge formula on each stratum. -/
theorem exists_rankStratumDeterminant : RankStratumDeterminantType.{u} := by
  intro X Y S s f _ _ rank_eq M a P
  let l (d : ℕ) := (dimensionStratum s d).ι
  let j (d : ℕ) := (dimensionStratum (f ≫ s) d).ι
  let g (d : ℕ) := IsOpenImmersion.lift (l d) (j d ≫ f) (stratumRange s f rank_eq d)
  have h (d : ℕ) : g d ≫ l d = j d ≫ f := IsOpenImmersion.lift_fac _ _ _
  have ht (d : ℕ) : g d ≫ (l d ≫ s) = j d ≫ f ≫ s := by
    rw [← Category.assoc, h, Category.assoc]
  choose b hb using fun d ↦
    SmoothCenterBlowupCanonical.exists_determinantPullback (l d ≫ s) (g d) d
  let c (d : ℕ) : (Scheme.Modules.pullback f).obj M ⟶ P d :=
    squarePullbackMap f (l d) (j d) (g d) (h d) (a d)
      (changeDeterminantBase (g d) (ht d) d (b d))
  refine ⟨Pi.lift c, ?_⟩
  intro d U _ x m
  dsimp only
  intro hm
  change (Pi.lift c ≫ Pi.π P d).app (f ⁻¹ᵁ U) (pullSection f M U m) =
    differentialWedge (j d ≫ f ≫ s) d (j d ⁻¹ᵁ (f ⁻¹ᵁ U))
      (fun i ↦ (j d).app _ (f.app U (x i)))
  rw [Pi.lift_comp_π]
  exact squarePullbackMap_wedge (l d ≫ s) (j d ≫ f ≫ s)
    f (l d) (j d) (g d) (h d) (ht d) d (a d) (b d) (hb d) U x m hm

end SchemeFoundations.RankStratumDeterminant
