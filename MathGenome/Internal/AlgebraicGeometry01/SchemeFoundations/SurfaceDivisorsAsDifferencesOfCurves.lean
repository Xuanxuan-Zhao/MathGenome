import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceDivisorsAsDifferencesOfCurves
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SegreClosedImmersion
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.MvPolynomial.Funext

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.SurfaceDivisorsAsDifferencesOfCurves

open Specs.SchemeFoundations.SurfaceDivisorsAsDifferencesOfCurves
open Specs.SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces (IntegralHyperplaneSections)
open Specs.SchemeFoundations.SmoothHyperplaneSectionsOfSurfaces
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace grading StandardCharts)
open Specs.SchemeFoundations.ProjTwistingLine (twisting)
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open DivisorSpecs LineBundleSpecs
open MvPolynomial (eval X)

noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false

private theorem coefficient_in_open {k : Type u} [Field k] [IsAlgClosed k]
    {n : ℕ} (O : (Proj (grading k n)).Opens) [Nonempty O] :
    ∃ (a : Fin (n + 1) → k) (ha : a ≠ 0), coefficientPoint a ha ∈ O := by
  classical
  obtain ⟨x, hx⟩ := Classical.choice (inferInstance : Nonempty O)
  obtain ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, hp, hpO⟩ :=
    (Proj.isBasis_basicOpen (grading k n)).exists_subset_of_mem_open hx O.2
  have hp₀ : p ≠ 0 := by
    intro e
    rw [e, Proj.basicOpen_zero] at hp
    exact hp
  have hprod : p * X (0 : Fin (n + 1)) ≠ 0 := mul_ne_zero hp₀ (MvPolynomial.X_ne_zero _)
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1) → k, eval a (p * X 0) ≠ 0 := by
    by_contra! e
    exact hprod (MvPolynomial.funext (fun a ↦ (e a).trans (map_zero (eval a)).symm))
  rw [map_mul, MvPolynomial.eval_X] at ha
  have hne : a ≠ 0 := fun e ↦ ha (by simp [e])
  refine ⟨a, hne, hpO ?_⟩
  change ¬coefficientEvaluation a p ∈ (⊥ : Ideal (MvPolynomial Unit k))
  rw [Ideal.mem_bot]
  have heval : (eval (fun _ : Unit ↦ (1 : k))).comp (coefficientEvaluation a).toRingHom =
      eval a := by
    apply MvPolynomial.ringHom_ext <;> simp [coefficientEvaluation]
  intro hz
  have hv := DFunLike.congr_fun heval p
  change eval (fun _ : Unit ↦ (1 : k)) (coefficientEvaluation a p) = eval a p at hv
  rw [hz, map_zero] at hv
  exact left_ne_zero_of_mul ha hv.symm

private theorem curve_of_hyperplane {k : Type u} [Field k] {n : ℕ}
    {P : Specs.SchemeFoundations.RelativeProjectiveSpace.PolynomialPieces (Base k) n}
    (G : Specs.SchemeFoundations.RelativeProj.Gluing P.algebra (projectiveOver P))
    (hcover : (⨆ j, ambientChart G j) = ⊤)
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ (projectiveOver P).left)
    (a : Fin (n + 1) → k) (I : Y.IdealSheafData) (C : CartierDiv Y)
    (h : IsHyperplaneSection G i a I C) (he : IsEffectiveCartier I)
    (hi : IsIntegral I.subscheme)
    (hs : Smooth (I.subschemeι ≫ i ≫ (projectiveOver P).hom))
    (hd : topologicalKrullDim I.subscheme = (1 : WithBot ℕ∞)) :
    IsSmoothIntegralCartierCurve (i ≫ (projectiveOver P).hom) I C := by
  refine ⟨he, hi, hs, hd, fun x ↦ ?_⟩
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp ((i.iSup_preimage_eq_top hcover).symm ▸
    (show x ∈ (⊤ : Y.Opens) from trivial))
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, hsub⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hj (i ⁻¹ᵁ ambientChart G j).2
  let V : Y.affineOpens := ⟨U, hU⟩
  let : Nonempty V.1 := ⟨⟨x, hx⟩⟩
  exact ⟨V, hx, hyperplaneEquation G i a j V hsub, h j V hsub⟩

private theorem principal_of_curve_lines {Y : Scheme.{u}} [IsIntegral Y]
    (D C₁ C₂ : CartierDiv Y)
    (e : associatedModule C₁ ≅ tensor (associatedModule D) (associatedModule C₂)) :
    ∃ g : Y.functionFieldˣ, principalCartierHom Y (Additive.ofMul g) = D - C₁ + C₂ := by
  obtain ⟨m, -⟩ := CartierAndWeilDivisors.associatedTensor Y D C₂
  let iso := e ≪≫ m
  have hPic : CartierPicard.toPic Y C₁ = CartierPicard.toPic Y (D + C₂) :=
    congrArg Additive.ofMul (Quotient.sound (s := lineBundleIso Y) ⟨iso⟩)
  have hker : D - C₁ + C₂ ∈ (CartierPicard.toPic Y).ker := by
    rw [AddMonoidHom.mem_ker, map_add, map_sub, hPic, map_add]
    abel
  rw [CartierPicard.toPic_ker, AddMonoidHom.mem_range] at hker
  obtain ⟨g, hg⟩ := hker
  exact ⟨Additive.toMul g, hg⟩

private theorem exists_generating_tuple {Y : Scheme.{u}} [CompactSpace Y] [Nonempty Y]
    (L : LineBundle Y) (h : GloballyGenerated L.val) :
    ∃ (n : ℕ) (q : Specs.SchemeFoundations.RepresentableProjectivePoints.Tuple Y n), q.line = L := by
  classical
  have hcover := (LineBundles.generationCover Y L _ _).mp h
  have hsets : Set.univ ⊆ ⋃ s : Γ(L.val, ⊤), (nonvanishing s : Set Y) := by
    rw [← Opens.coe_iSup, hcover, Opens.coe_top]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun s : Γ(L.val, ⊤) ↦ (nonvanishing s : Set Y)) (fun _ ↦ (nonvanishing _).2) hsets
  let J := {s // s ∈ t}
  have hc : (⨆ s : J, nonvanishing s.1) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
    exact Opens.mem_iSup.mpr ⟨⟨s, hs⟩, hy⟩
  have hJ : Nonempty J := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    obtain ⟨j, _⟩ := Opens.mem_iSup.mp (hc.symm ▸ (show y ∈ (⊤ : Y.Opens) from trivial))
    exact ⟨j⟩
  let e := Fintype.equivFin J
  let n := Fintype.card J - 1
  have hn : n + 1 = Fintype.card J := Nat.sub_add_cancel (Fintype.card_pos_iff.mpr hJ)
  let b : Fin (n + 1) ≃ J := (finCongr hn).trans e.symm
  let s (i : Fin (n + 1)) : Γ(L.val, ⊤) := (b i).1
  refine ⟨n, ⟨L, s, ?_⟩, rfl⟩
  apply (LineBundles.generationCover Y L _ _).mpr
  apply top_unique
  intro y _
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hc.symm ▸ (show y ∈ (⊤ : Y.Opens) from trivial))
  exact Opens.mem_iSup.mpr ⟨ULift.up (b.symm j), by simpa [s] using hj⟩


open Specs.SchemeFoundations.RepresentableProjectivePoints
  (Tuple HasChartCoordinates IsUniversal)
open Specs.SchemeFoundations.SegreClosedImmersion (dimension product pr₁ pr₂)
open private pullTuple chartCoordinates_pullback tuple_iso_of_chartCoordinates
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

private theorem closed_pair {Y A B S : Scheme.{u}} (i : Y ⟶ A) [IsClosedImmersion i]
    (j : Y ⟶ B) (p : A ⟶ S) (q : B ⟶ S) [IsSeparated q]
    (h : i ≫ p = j ≫ q) :
    IsClosedImmersion (pullback.lift i j h) := by
  let g := pullback.lift (𝟙 Y) j (Category.id_comp (j ≫ q))
  have : IsClosedImmersion g := inferInstanceAs
    (IsClosedImmersion (pullback.lift (𝟙 Y) j (Category.id_comp (j ≫ q))))
  let b : pullback (j ≫ q) q ⟶ pullback p q :=
    pullback.lift (pullback.fst (j ≫ q) q ≫ i) (pullback.snd _ _)
      (by rw [Category.assoc, h, pullback.condition])
  have hb : IsPullback b (pullback.fst (j ≫ q) q) (pullback.fst p q) i := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback p q).flip
    simpa only [b, pullback.lift_snd, h] using (IsPullback.of_hasPullback (j ≫ q) q).flip
  have : IsClosedImmersion b := MorphismProperty.of_isPullback hb.flip inferInstance
  have hcomp : g ≫ b = pullback.lift i j h := by
    apply pullback.hom_ext <;> simp [g, b]
  exact hcomp ▸ (inferInstance : IsClosedImmersion (g ≫ b))

private theorem universal_model_line {A : CommRingCat.{u}} {n : ℕ}
    (p : Pieces A n) (C : StandardCharts (Spec A) n)
    (a : Tuple (projectiveSpace (Spec A) n).left n) (h : IsUniversal C a) :
    ∃ e : Model p ≅ projectiveSpace (Spec A) n,
      Nonempty ((Scheme.Modules.pullback e.hom.left).obj a.line.val ≅
        twisting (Spec A) (polynomialAlgebra p)) := by
  obtain ⟨G, hG, d, e, he, a, ha⟩ := h
  exact ⟨e, ⟨a⟩⟩

private def pullbackCompositionIso {A B C : Scheme.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {h : A ⟶ C} (eq : f ≫ g = h) (M : C.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅
      (Scheme.Modules.pullback h).obj M :=
  (Scheme.Modules.pullbackComp f g).app M ≪≫ (Scheme.Modules.pullbackCongr eq).app M

private theorem universal_lines_iso {A : CommRingCat.{u}} {n : ℕ}
    (C : StandardCharts (Spec A) n) (a b : Tuple (projectiveSpace (Spec A) n).left n)
    (ha : IsUniversal C a) (hb : IsUniversal C b) : Nonempty (a.line.val ≅ b.line.val) := by
  obtain ⟨G, hG, da, e, he, ea, _⟩ := ha
  obtain ⟨G', hG', db, e', he', eb, _⟩ := hb
  have hg : G = G' := Option.some.inj (hG.symm.trans hG')
  subst G'
  let U := topAffine A
  have : IsIso U.1.ι := inferInstanceAs (IsIso (Scheme.topIso (Spec A)).hom)
  have : IsIso (G.ι.app U) := (G.isPullback U).isIso_snd_of_isIso
  have heq : e = e' := by
    apply Iso.ext
    ext : 1
    exact (cancel_epi (G.ι.app U)).mp ((he U).trans (he' U).symm)
  subst e'
  let isoTo (M : (projectiveSpace (Spec A) n).left.Modules) :=
    pullbackCompositionIso (by simp [← Over.comp_left] :
      e.inv.left ≫ e.hom.left = 𝟙 _) M ≪≫ (Scheme.Modules.pullbackId _).app M
  exact ⟨(isoTo _).symm ≪≫ (Scheme.Modules.pullback e.inv.left).mapIso (ea ≪≫ eb.symm) ≪≫
    isoTo _⟩

private theorem segre_embedding {k : Type u} [Field k] {m : ℕ}
    {Y : Scheme.{u}} [CompactSpace Y] [Nonempty Y]
    (p : Pieces (CommRingCat.of k) m) (i : Y ⟶ (Model p).left) [IsClosedImmersion i]
    (L : LineBundle Y) (hL : GloballyGenerated L.val) :
    ∃ (r : ℕ) (p' : Pieces (CommRingCat.of k) r) (j : Y ⟶ (Model p').left),
      IsClosedImmersion j ∧ j ≫ (Model p').hom = i ≫ (Model p).hom ∧
      Nonempty ((Scheme.Modules.pullback j).obj (twisting (Base k) (polynomialAlgebra p')) ≅
        tensor L.val ((Scheme.Modules.pullback i).obj (twisting (Base k) (polynomialAlgebra p)))) := by
  classical
  let A := CommRingCat.of k
  let S := Spec A
  obtain ⟨n, τ, rfl⟩ := exists_generating_tuple L hL
  let r := dimension n m
  let p' : Pieces A r := RelativeProjectiveSpace.polynomialPieces S r
  obtain ⟨Cn⟩ := RelativeProjectiveSpace.standardCharts S n
  obtain ⟨Cm⟩ := RelativeProjectiveSpace.standardCharts S m
  obtain ⟨Cr⟩ := RelativeProjectiveSpace.standardCharts S r
  obtain ⟨a, b, c, s, ha, hb, ⟨eProd, -⟩, hc, hs⟩ :=
    SegreClosedImmersion.construction Cn Cm Cr
  have : IsClosedImmersion s.left := SegreClosedImmersion.closedImmersion Cn Cm Cr s hs
  obtain ⟨eB, ⟨eLineB⟩⟩ := universal_model_line p Cm b hb
  obtain ⟨t, ht, -⟩ := RepresentableProjectivePoints.chartMap Cn (Over.mk (i ≫ (Model p).hom)) τ
  obtain ⟨a₀, ha₀, hCoordA₀⟩ := RepresentableProjectivePoints.universalTuple S n Cn
  obtain ⟨c₀, hc₀, hCoordC₀⟩ := RepresentableProjectivePoints.universalTuple S r Cr
  let v₀ : Over.mk (i ≫ (Model p).hom) ⟶ projectiveSpace S m :=
    Over.homMk (i ≫ eB.hom.left) (by
      rw [Category.assoc, Over.w]
      rfl)
  let well : t.left ≫ (projectiveSpace S n).hom =
      v₀.left ≫ (projectiveSpace S m).hom := (Over.w t).trans (Over.w v₀).symm
  let v : Over.mk (i ≫ (Model p).hom) ⟶ product S n m :=
    Over.homMk (pullback.lift t.left v₀.left well) (by
      change (pullback.lift t.left v₀.left well ≫ pr₁ S n m) ≫ _ = _
      rw [pullback.lift_fst]
      exact Over.w t)
  have : IsClosedImmersion v₀.left := by
    change IsClosedImmersion (i ≫ eB.hom.left)
    infer_instance
  have : IsSeparated (projectiveSpace S n).hom := by
    have : IsProper (projectiveSpace S n).hom := ProperProjectiveSpace.isProper S n
    infer_instance
  have : IsClosedImmersion v.left := by
    let sw := pullbackSymmetry (projectiveSpace S m).hom (projectiveSpace S n).hom
    let l := pullback.lift v₀.left t.left well.symm
    have : IsClosedImmersion l :=
      closed_pair v₀.left t.left (projectiveSpace S m).hom (projectiveSpace S n).hom well.symm
    have eq : l ≫ sw.hom = v.left := by
      apply pullback.hom_ext
      · change (l ≫ sw.hom) ≫ pullback.fst _ _ = pullback.lift _ _ well ≫ _
        simp [l, sw]
      · change (l ≫ sw.hom) ≫ pullback.snd _ _ = pullback.lift _ _ well ≫ _
        simp [l, sw]
    exact eq ▸ (inferInstance : IsClosedImmersion (l ≫ sw.hom))
  obtain ⟨eC, ⟨eLineC⟩⟩ := universal_model_line p' Cr c₀ hc₀
  let j := (v ≫ s).left ≫ eC.inv.left
  have hj : j ≫ eC.hom.left = (v ≫ s).left := by
    simp [j, ← Over.comp_left]
  have hjClosed : IsClosedImmersion j := by
    change IsClosedImmersion ((v.left ≫ s.left) ≫ eC.inv.left)
    infer_instance
  refine ⟨r, p', j, hjClosed, ?_, ?_⟩
  · dsimp only [j]
    rw [Category.assoc, Over.w, Over.w]
    rfl
  · have hCoordPullC : HasChartCoordinates Cr (pullTuple s.left c₀) s := by
      simpa only [Category.comp_id] using chartCoordinates_pullback c₀ (𝟙 _) hCoordC₀ s
    obtain ⟨eCoordC, -⟩ := tuple_iso_of_chartCoordinates hCoordPullC hc
    have hCoordPullA : HasChartCoordinates Cn (pullTuple t.left a₀) t := by
      simpa only [Category.comp_id] using chartCoordinates_pullback a₀ (𝟙 _) hCoordA₀ t
    obtain ⟨eCoordA, -⟩ := tuple_iso_of_chartCoordinates hCoordPullA ht
    have h₁ : v.left ≫ pr₁ S n m = t.left := pullback.lift_fst _ _ _
    have h₂ : v.left ≫ pr₂ S n m = v₀.left := pullback.lift_snd _ _ _
    obtain ⟨eA₀⟩ := universal_lines_iso Cn a a₀ ha ha₀
    let eA := (Scheme.Modules.pullback t.left).mapIso eA₀ ≪≫ eCoordA
    let eB' := (pullbackCompositionIso (rfl : i ≫ eB.hom.left = v₀.left) b.line.val).symm ≪≫
      (Scheme.Modules.pullback i).mapIso eLineB
    obtain ⟨h₁line⟩ := LineBundles.linePullbackTensor v.left _ _
      (LineBundles.pullbackIsLineBundle (pr₁ S n m) _ a.line.property)
      (LineBundles.pullbackIsLineBundle (pr₂ S n m) _ b.line.property)
    exact ⟨(Scheme.Modules.pullback j).mapIso eLineC.symm ≪≫
      pullbackCompositionIso hj c₀.line.val ≪≫
      (Scheme.Modules.pullbackComp v.left s.left).symm.app c₀.line.val ≪≫
      (Scheme.Modules.pullback v.left).mapIso eCoordC ≪≫
      (Scheme.Modules.pullback v.left).mapIso eProd.symm ≪≫
      h₁line ≪≫ LineBundles.tensorIso
        (pullbackCompositionIso h₁ a.line.val ≪≫ eA)
        (pullbackCompositionIso h₂ b.line.val ≪≫ eB')⟩

private theorem exists_curve {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    (bertini : IntegralHyperplaneSections.{u}) (p : Pieces (CommRingCat.of k) n)
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ (Model p).left) [IsClosedImmersion i]
    [Smooth (i ≫ (Model p).hom)] (hd : topologicalKrullDim Y = (2 : WithBot ℕ∞)) :
    ∃ (I : Y.IdealSheafData) (C : CartierDiv Y),
      IsSmoothIntegralCartierCurve (i ≫ (Model p).hom) I C ∧
      Nonempty (associatedModule C ≅
        (Scheme.Modules.pullback i).obj (twisting (Base k) (polynomialAlgebra p))) := by
  obtain ⟨p', G, _, _, hcover, hB⟩ := bertini k n
  obtain ⟨O, hO, hsections⟩ := hB Y i hd
  have : Nonempty O := hO
  obtain ⟨a, ha, haO⟩ := coefficient_in_open O
  obtain ⟨I, C, hC, he, hi, hs, hdim, e⟩ := hsections a ha haO
  exact ⟨I, C, curve_of_hyperplane G hcover i a I C hC he hi hs hdim, e⟩

private def pullbackTransportIso {S : Scheme.{u}} {P Q : Over S} (h : P = Q)
    {Y : Scheme.{u}} (i : Y ⟶ P.left) (M : Q.left.Modules) :
    (Scheme.Modules.pullback i).obj
      (cast (congrArg (fun T : Over S ↦ T.left.Modules) h.symm) M) ≅
      (Scheme.Modules.pullback (i ≫ (eqToHom h).left)).obj M := by
  subst Q
  exact (Scheme.Modules.pullbackCongr (by simp)).app M

open private globallyGenerated_of_epi from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness

private theorem model_generated {A : CommRingCat.{u}} [IsNoetherianRing A] {n : ℕ}
    (p : Pieces A n) {Y : Scheme.{u}}
    (i : Y ⟶ (projectiveSpace (Spec A) n).left) [IsClosedImmersion i]
    (F : Y.Modules) (hF : Specs.SchemeFoundations.CoherentModules.IsCoherent F) :
    ∃ d₀ : ℤ, ∀ d ≥ d₀, GloballyGenerated (tensor F
      ((Scheme.Modules.pullback (i ≫ (eqToHom (model_eq A n p)).left)).obj (modelTwist p d))) := by
  obtain ⟨d₀, hd⟩ := SerreVanishingFiniteness.eventuallyGeneratedAndAcyclic A n i F hF
  refine ⟨d₀, fun d h ↦ ?_⟩
  have hgen := (hd d h).1
  change GloballyGenerated (tensor F ((Scheme.Modules.pullback i).obj (twist A n d))) at hgen
  have et : twist A n d = cast (congrArg (fun T : Over (Spec A) ↦ T.left.Modules)
      (model_eq A n p).symm) (modelTwist p d) := by
    unfold twist
    rw [dite_eq_left p]
  rw [et] at hgen
  let e := LineBundles.tensorIso (Iso.refl F) (pullbackTransportIso (model_eq A n p) i (modelTwist p d))
  have : Epi e.hom := inferInstance
  exact globallyGenerated_of_epi e.hom hgen

/-- The conditional SUR03 argument, using the integral Bertini statement. -/
theorem surfaceDivisorsAsDifferences_conditional (bertini : IntegralHyperplaneSections.{u}) :
    SurfaceDivisorsAsDifferences.{u} := by
  classical
  intro k _ _ Y _ f _ hproj hd D
  let A := CommRingCat.of k
  obtain ⟨m, i₀, hi₀, h₀⟩ := hproj
  have : IsClosedImmersion i₀ := hi₀
  let p : Pieces A m := RelativeProjectiveSpace.polynomialPieces (Base k) m
  let i := i₀ ≫ (eqToHom (model_eq A m p)).left
  have : IsClosedImmersion i := by
    dsimp [i]
    infer_instance
  have hi : i ≫ (Model p).hom = f := by
    dsimp only [i]
    rw [Category.assoc, Over.w, h₀]
  have : Smooth (i ≫ (Model p).hom) := hi.symm ▸ ‹Smooth f›
  have : IsProper (projectiveSpace (Base k) m).hom := ProperProjectiveSpace.isProper (Base k) m
  have : QuasiCompact f := h₀ ▸ (inferInstance :
    QuasiCompact (i₀ ≫ (projectiveSpace (Base k) m).hom))
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨_, H, _, ⟨eH⟩⟩ := exists_curve bertini p i hd
  let T := (Scheme.Modules.pullback i).obj (twisting (Base k) (polynomialAlgebra p))
  have hD := CartierAndWeilDivisors.associatedLine Y D
  have hU := LineBundles.unitIsLineBundle Y
  obtain ⟨d₁, hd₁⟩ := model_generated p i₀ (associatedModule D)
    (FiniteTwistPresentations.lineBundle_coherent _ hD)
  obtain ⟨d₂, hd₂⟩ := model_generated p i₀ (unit Y)
    (FiniteTwistPresentations.lineBundle_coherent _ hU)
  let d : ℤ := max (max d₁ d₂) 0
  have gen₁ := hd₁ d (le_trans (le_max_left _ _) (le_max_left _ _))
  have gen₂ := hd₂ d (le_trans (le_max_right _ _) (le_max_left _ _))
  let M := (Scheme.Modules.pullback i).obj (modelTwist p d)
  have hM : IsLineBundle M := LineBundles.pullbackIsLineBundle i _ ((ProjectiveTwistSheaves.twistCoordinates A m p).1 d)
  let L₁ : LineBundle Y :=
    ⟨tensor (associatedModule D) M, LineBundles.tensorIsLineBundle _ _ _ hD hM⟩
  let L₂ : LineBundle Y :=
    ⟨tensor (unit Y) M, LineBundles.tensorIsLineBundle _ _ _ hU hM⟩
  obtain ⟨n₁, p₁, j₁, hj₁, hbase₁, ⟨e₁⟩⟩ := segre_embedding p i L₁ gen₁
  obtain ⟨n₂, p₂, j₂, hj₂, hbase₂, ⟨e₂⟩⟩ := segre_embedding p i L₂ gen₂
  have : IsClosedImmersion j₁ := hj₁
  have : IsClosedImmersion j₂ := hj₂
  have hf₁ := hbase₁.trans hi
  have hf₂ := hbase₂.trans hi
  have : Smooth (j₁ ≫ (Model p₁).hom) := hf₁.symm ▸ ‹Smooth f›
  have : Smooth (j₂ ≫ (Model p₂).hom) := hf₂.symm ▸ ‹Smooth f›
  obtain ⟨I₁, C₁, hC₁, ⟨g₁⟩⟩ := exists_curve bertini p₁ j₁ hd
  obtain ⟨I₂, C₂, hC₂, ⟨g₂⟩⟩ := exists_curve bertini p₂ j₂ hd
  refine ⟨I₁, I₂, C₁, C₂, hf₁ ▸ hC₁, hf₂ ▸ hC₂,
    principal_of_curve_lines D C₁ C₂ ?_⟩
  let eC₂ := g₂ ≪≫ e₂ ≪≫ LineBundles.tensorIso (LineBundles.tensorUnitLeft M) eH.symm
  let eTail := LineBundles.tensorIso (Iso.refl M) eH.symm ≪≫ eC₂.symm
  exact g₁ ≪≫ e₁ ≪≫ LineBundles.tensorAssociator (associatedModule D) M T ≪≫
    LineBundles.tensorIso (Iso.refl _) eTail

end

end SchemeFoundations.SurfaceDivisorsAsDifferencesOfCurves

universe v8_closure_51bbb88c68a20cc7_u0
theorem _root_.«SchemeFoundations».«SurfaceDivisorsAsDifferencesOfCurves».«surfaceDivisorsAsDifferences» : _root_.«Specs».«SchemeFoundations».«SurfaceDivisorsAsDifferencesOfCurves».«SurfaceDivisorsAsDifferences».{v8_closure_51bbb88c68a20cc7_u0} :=
  @_root_.«SchemeFoundations».«SurfaceDivisorsAsDifferencesOfCurves».«surfaceDivisorsAsDifferences_conditional».{v8_closure_51bbb88c68a20cc7_u0} (@_root_.«SchemeFoundations».«IntegralHyperplaneSectionsOfSurfaces».«integralHyperplaneSections».{v8_closure_51bbb88c68a20cc7_u0})
