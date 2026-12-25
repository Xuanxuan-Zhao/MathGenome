import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Transgression_BaseEdge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Transgression_FiberEdge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConnectingComparison
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.MultiplicativePages
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LefschetzAbsoluteCohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Transgression_BaseEdge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Transgression_FiberEdge
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages
open P202Specs.ChainLES (DegreewiseShortExact connecting)

universe u

namespace JointGeometry.Transgression

open JointGeometry.Transgression.Specs
open EMSpaces.Specs (F₂)
open Homology.Specs
open Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open HigherDiagonals.Specs (Operation)
open Spectra.Specs (BasedCW)
open PathSerre.Specs (pathCochains)
open FilteredPages.Specs (classOf)
open P202Specs.CohomologyPairs (cochainSequence)

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

/-- Correct a lift by an element of the relative complex when the desired
relative cocycle represents its connecting class. -/
theorem exists_correctedLift
    (S : ShortComplex (CochainComplex (ModuleCat.{u} F₂) ℤ))
    (h : DegreewiseShortExact S) (k : ℤ) (z : S.X₃.cycles k)
    (b : S.X₁.cycles (k+1))
    (hb : connecting h k (k+1) (by simp) (S.X₃.homologyπ k z) =
      S.X₁.homologyπ (k+1) b) :
    ∃ a : S.X₂.X k, S.g.f k a = S.X₃.iCycles k z ∧
      S.X₂.d k (k+1) a = S.f.f (k+1) (S.X₁.iCycles (k+1) b) := by
  have hz : S.X₃.d k (k+1) (S.X₃.iCycles k z) = 0 :=
    ConcreteCategory.congr_hom (S.X₃.iCycles_d k (k+1)) z
  have hl := P202.ChainLES.lifts_exist S h
  obtain ⟨a, ha, x, ⟨hx, hdx⟩, _⟩ := hl k (k+1) (by simp) (S.X₃.iCycles k z) hz
  change S.g.f k a = S.X₃.iCycles k z at ha
  change S.f.f (k+1) x = S.X₂.d k (k+1) a at hx
  let v : S.X₁.cycles (k+1) :=
    S.X₁.cyclesMk x (k+1+1) (by simp) (hdx (k+1+1))
  have hv : S.X₁.iCycles (k+1) v = x := S.X₁.i_cyclesMk _ _ _ _
  have hvb : S.X₁.homologyπ (k+1) v = S.X₁.homologyπ (k+1) b :=
    (P202.LefschetzAbsoluteCohomology.connecting_rep F₂ S h k (k+1) (by simp)
      z a ha v (by rw [hv, hx])).symm.trans hb
  have hzero : (S.X₁.sc (k+1)).homologyπ (v-b) = 0 := by
    change S.X₁.homologyπ (k+1) (v-b) = 0
    rw [map_sub, hvb, sub_self]
  obtain ⟨c, hc⟩ := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff
    F₂ (S.X₁.sc (k+1)) (v-b)).mp hzero
  change S.X₁.dTo (k+1) c = S.X₁.iCycles (k+1) (v-b) at hc
  let hp : (ComplexShape.up ℤ).Rel k (k+1) := by simp
  rw [S.X₁.dTo_eq hp, map_sub, hv] at hc
  let c' : S.X₁.X k := (S.X₁.xPrevIso hp).hom c
  change S.X₁.d k (k+1) c' = x - S.X₁.iCycles (k+1) b at hc
  refine ⟨a - S.f.f k c', ?_, ?_⟩
  · have hgf : S.g.f k (S.f.f k c') = 0 := by
      have hf := congrArg (fun f : S.X₁ ⟶ S.X₃ => f.f k) S.zero
      exact ConcreteCategory.congr_hom hf c'
    rw [map_sub, ha, hgf, sub_zero]
  · have hcomm := ConcreteCategory.congr_hom (S.f.comm k (k+1)) c'
    change S.X₂.d k (k+1) (S.f.f k c') =
      S.f.f (k+1) (S.X₁.d k (k+1) c') at hcomm
    rw [map_sub, hcomm, hc, map_sub, ← hx]
    abel

open private relativeToAbsolute_square from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan

private theorem cast_map {X Y : ℤ → Type u} (f : ∀ k, X k → Y k)
    {k l : ℤ} (h : k = l) (x : X k) :
    f l (cast (congrArg X h) x) = cast (congrArg Y h) (f k x) := by
  subst l
  rfl

/-- Naturality and compatibility with the positive connecting homomorphism
preserve the relative identity under any finite composition of squares. -/
theorem pairIdentity_of_squarePair {B : BasedCW.{u}} {n : ℕ}
    {x : HC F₂ (PathLayers.Specs.fiber B) n} {y : HC F₂ B.space ((n : ℤ)+1)}
    {T : ∀ i, Operation.{u} i} {A : AbsoluteFamily.{u}} {R : RelativeFamily.{u}}
    {U : ReducedFamily.{u}} (laws : Laws T A R U)
    (hcomm : Cartan.Specs.Connecting A R) (hxy : PairIdentity B n x y)
    {I d x' y'} (h : SquarePair A B x y I d x' y') :
    PairIdentity B d x' y' := by
  induction h with
  | start => exact hxy
  | @sq I d a b _ j ih =>
    obtain ⟨v, w, hv, hw, hδ⟩ := ih
    let k : ℤ := (((d+1)+j : ℕ) : ℤ)
    let l : ℤ := ((d+j : ℕ) : ℤ)+1
    let e : k = l := by dsimp [k, l]; omega
    let w' : HCR F₂ (basePair B) l :=
      cast (congrArg (fun i : ℤ => (HCR F₂ (basePair B) i : Type u)) e)
        (R (basePair B) (d+1) j w)
    refine ⟨A (pathPair B).sub d j v, w', ?_, ?_, ?_⟩
    · rw [← laws.absolute_natural, hv]
    · change pairToAbsolute (basePair B) l w' = _
      unfold w'
      rw [cast_map (fun i x => pairToAbsolute (basePair B) i x) e]
      have hs : pairToAbsolute (basePair B) k (R (basePair B) (d+1) j w) =
          A B.space (d+1) j (pairToAbsolute (basePair B) (d+1) w) :=
        (relativeToAbsolute_square laws (basePair B) (d+1) j w).symm
      exact congrArg
        (cast (congrArg (fun i : ℤ => (HC F₂ B.space i : Type u)) e))
        (hs.trans (congrArg (A B.space (d+1) j) hw))
    · change (relativeCohomologyFunctor F₂ l).map (endpointPair B).op w' = _
      unfold w'
      rw [cast_map (fun i x => (relativeCohomologyFunctor F₂ i).map (endpointPair B).op x) e]
      rw [← laws.relative_natural]
      have hs := congrArg (R (pathPair B) (d+1) j) hδ
      have hh := hcomm (pathPair B)
        (P202.CohomologyPairs.short_exact F₂ F₂ (pathPair B)) d j v
      exact (congrArg
        (cast (congrArg (fun i : ℤ => (HCR F₂ (pathPair B) i : Type u)) e)) (hs.trans hh)).trans (by
          simp only [Cartan.Specs.regrade]
          rw [cast_cast]
          rfl)


section Cone

open scoped unitInterval
open Spectra.Specs (BasedSpace BasedMap suspension suspMk suspMk_eq_point continuous_suspMk)
open EMSpaces.Specs (loopAdjoint)
open PathLayers.Specs (pathSpace endpoint)
open SpaceCofibers.Specs.ConeGeometry (reducedCone conePair toSuspension)

private def initialPath (B : BasedCW.{u}) {X : BasedSpace.{u}}
    (f : BasedMap (suspension X) B.toBasedSpace) (p : unitInterval × X) :
    pathSpace B :=
  ⟨⟨fun t => f (suspMk X (p.1 * t) p.2),
      f.hom.continuous.comp ((continuous_suspMk X).comp
        ((continuous_const.mul continuous_id).prodMk continuous_const))⟩,
    by
      change f (suspMk X (p.1 * 0) p.2) = B.point
      rw [mul_zero, suspMk_eq_point (Or.inl rfl), f.point_eq]⟩

private theorem continuous_initialPath (B : BasedCW.{u}) {X : BasedSpace.{u}}
    (f : BasedMap (suspension X) B.toBasedSpace) : Continuous (initialPath B f) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.hom.continuous.comp ((continuous_suspMk X).comp
    ((continuous_fst.fst.mul continuous_snd).prodMk continuous_fst.snd))

private theorem initialPath_constant (B : BasedCW.{u}) {X : BasedSpace.{u}}
    (f : BasedMap (suspension X) B.toBasedSpace) (p : unitInterval × X)
    (hp : p.1 = 0 ∨ p.2 = X.point) :
    initialPath B f p = initialPath B f (0, X.point) := by
  apply Subtype.ext
  ext t
  change f (suspMk X (p.1 * t) p.2) = f (suspMk X ((0 : unitInterval) * t) X.point)
  rw [zero_mul, suspMk_eq_point (Or.inl rfl)]
  congr 1
  apply suspMk_eq_point
  rcases hp with hp | hp
  · exact Or.inl (by rw [hp, zero_mul])
  · exact Or.inr (Or.inr hp)

/-- Evaluating the initial path of the loop adjoint extends it over the
reduced cone, with endpoint the given suspension map. -/
def coneToPath (B : BasedCW.{u}) {X : BasedSpace.{u}}
    (f : BasedMap (suspension X) B.toBasedSpace) :
    (reducedCone X).space ⟶ pathSpace B :=
  TopCat.ofHom
    ⟨Quotient.lift (initialPath B f) (by
      intro p q h
      rcases h with rfl | ⟨hp, hq⟩
      · rfl
      · exact (initialPath_constant B f p hp).trans (initialPath_constant B f q hq).symm),
      continuous_quot_lift _ (continuous_initialPath B f)⟩

theorem coneToPath_endpoint (B : BasedCW.{u}) {X : BasedSpace.{u}}
    (f : BasedMap (suspension X) B.toBasedSpace) :
    coneToPath B f ≫ endpoint B =
      TopCat.ofHom ((f.hom).comp (toSuspension X).hom) := by
  apply TopCat.ext
  intro a
  induction a using Quotient.inductionOn with
  | _ p =>
    change f (suspMk X (p.1 * 1) p.2) = f (suspMk X p.1 p.2)
    rw [mul_one]

def coneToPathPair (B : BasedCW.{u}) {X : BasedSpace.{u}}
    (f : BasedMap (suspension X) B.toBasedSpace) : conePair X ⟶ pathPair B :=
  ⟨coneToPath B f, by
    rintro _ ⟨x, rfl⟩
    change f (suspMk X ((1 : unitInterval) * 1) x) = B.point
    rw [one_mul, suspMk_eq_point (Or.inr (Or.inl rfl)), f.point_eq]⟩

theorem coneToPath_subspace (B : BasedCW.{u}) {X : BasedSpace.{u}}
    (f : BasedMap (suspension X) B.toBasedSpace) :
    Cartan.Specs.coneBaseMap X ≫ (coneToPathPair B f).restrict =
      TopCat.ofHom (loopAdjoint f).hom ≫ loopToSubspace B := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  ext t
  change f (suspMk X ((1 : unitInterval) * t) x) = f (suspMk X t x)
  rw [one_mul]


/-- The based path space contracts by shortening each path. -/
theorem pathSpace_contractible (B : BasedCW.{u}) : ContractibleSpace (pathSpace B) := by
  apply (contractible_iff_id_nullhomotopic _).2
  let c : pathSpace B := ⟨ContinuousMap.const _ B.point, rfl⟩
  refine ⟨c, ⟨?_⟩⟩
  refine ContinuousMap.Homotopy.symm ?_
  let g (p : unitInterval × pathSpace B) : pathSpace B :=
    ⟨⟨fun t => p.2.1 (p.1 * t), p.2.1.continuous.comp (continuous_const.mul continuous_id)⟩,
      by change p.2.1 (p.1 * 0) = B.point; rw [mul_zero]; exact p.2.2⟩
  refine ⟨⟨g, ?_⟩, ?_, ?_⟩
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_subtype_val.comp continuous_fst.snd).eval
      (continuous_fst.fst.mul continuous_snd)
  · intro p
    apply Subtype.ext
    ext t
    change p.1 (0 * t) = B.point
    rw [zero_mul]
    exact p.2
  · intro p
    apply Subtype.ext
    ext t
    change p.1 (1 * t) = p.1 t
    rw [one_mul]

/-- The literal endpoint fiber as a subspace of paths is the compact-open
space of based loops. -/
def loopSubspaceHomeomorph (B : BasedCW.{u}) : Path B.point B.point ≃ₜ (pathPair B).sub where
  toFun := loopToSubspace B
  invFun γ := ⟨γ.1.1, γ.1.2, γ.2⟩
  left_inv p := by ext t; rfl
  right_inv p := by apply Subtype.ext; rfl
  continuous_toFun := (loopToSubspace B).hom.continuous
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_subtype_val.comp continuous_subtype_val)

end Cone


private theorem carrier_mono_mem {M : ModuleCat.{u} F₂} {S T : Subobject M}
    (h : S ≤ T) {x : M} (hx : x ∈ carrier S) : x ∈ carrier T := by
  obtain ⟨y, hy⟩ := (mem_carrier_iff _ _).mp hx
  exact ⟨Subobject.ofLE S T h y,
    (ConcreteCategory.congr_hom (Subobject.ofLE_arrow h) y).trans hy⟩

private theorem represents_of_mem_almost {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    (D : F03Specs.PageData F) (r p k : ℤ) (x : (pathCochains B).X k)
    (h : x ∈ carrier (FilteredPage.almost F r p k)) :
    ∃ y, RepresentsOnPage D r p k x y := by
  obtain ⟨z, hz⟩ := (mem_carrier_iff _ _).mp h
  exact ⟨classOf D r p k z, z, hz, rfl⟩

private theorem represents_unique {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} {r p k : ℤ} {x : (pathCochains B).X k}
    {y y' : FilteredPages.Specs.object D r p k}
    (hy : RepresentsOnPage D r p k x y) (hy' : RepresentsOnPage D r p k x y') : y = y' := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨z', hz', rfl⟩ := hy'
  congr 1
  exact (ModuleCat.mono_iff_injective (FilteredPage.almost F r p k).arrow).mp
    inferInstance (hz.trans hz'.symm)

/-- The filtration of a coboundary determines the first page on which it can
contribute to the page differential. The source and target remain represented by
the given cochains, so the result is compatible with specified page-two classes. -/
theorem transgression_of_filtered_cochains {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} (D : F03Specs.PageData F)
    (k m : ℤ) (a : (pathCochains B).X k)
    (ha : a ∈ carrier (F.piece 0 k))
    (hb : (pathCochains B).d k (k+1) a ∈ carrier (F.piece m (k+1))) :
    ∃ (ξ : ∀ r : ℤ, FilteredPages.Specs.object D r 0 k)
        (η : ∀ r : ℤ, FilteredPages.Specs.object D r m (k+1)),
      (∀ r, r ≤ m → RepresentsOnPage D r 0 k a (ξ r)) ∧
      (∀ r, RepresentsOnPage D r m (k+1) ((pathCochains B).d k (k+1) a) (η r)) ∧
      (∀ r (hr : 0 ≤ r), r < m → D.differential r hr 0 k (ξ r) = 0) ∧
      ∀ (hm : 0 ≤ m), reindex (FilteredPages.Specs.object D m) (zero_add _) rfl
        (D.differential m hm 0 k (ξ m)) = η m := by
  classical
  let K := pathCochains B
  let b := K.d k (k+1) a
  have hmono (i : ℤ) : Antitone (fun p => F.piece p i) :=
    antitone_int_of_succ_le (fun p => F.decreasing p i)
  have hclosed : K.d (k+1) (k+1+1) b = 0 :=
    ConcreteCategory.congr_hom (K.d_comp_d k (k+1) (k+1+1)) a
  have hξ (r : ℤ) (hr : r ≤ m) : ∃ y, RepresentsOnPage D r 0 k a y :=
    represents_of_mem_almost D r 0 k a ((mem_almost_iff F r 0 k a).mpr
      ⟨ha, carrier_mono_mem (hmono (k+1) (by omega : 0+r ≤ m)) hb⟩)
  have hη (r : ℤ) : ∃ y, RepresentsOnPage D r m (k+1) b y :=
    represents_of_mem_almost D r m (k+1) b ((mem_almost_iff F r m (k+1) b).mpr
      ⟨hb, by rw [hclosed]; exact Submodule.zero_mem _⟩)
  let ξ (r : ℤ) : FilteredPages.Specs.object D r 0 k :=
    if hr : r ≤ m then (hξ r hr).choose else 0
  let η (r : ℤ) : FilteredPages.Specs.object D r m (k+1) := (hη r).choose
  have hξ' (r : ℤ) (hr : r ≤ m) : RepresentsOnPage D r 0 k a (ξ r) := by
    simpa only [ξ, dite_eq_left hr] using (hξ r hr).choose_spec
  refine ⟨ξ, η, hξ', fun r => (hη r).choose_spec, ?_, ?_⟩
  · intro r hr hrm
    obtain ⟨z, hz, he⟩ := hξ' r hrm.le
    rw [← he]
    have hd := ConcreteCategory.congr_hom (D.representative_formula r hr 0 k) z
    change D.differential r hr 0 k (classOf D r 0 k z) =
      classOf D r (0+r) (k+1) (D.restriction r hr 0 k z) at hd
    rw [hd]
    apply (toPage_eq_zero_iff F r (0+r) (k+1) _ _).2
    have hv := ConcreteCategory.congr_hom (D.restriction_arrow r hr 0 k) z
    change (FilteredPage.almost F r (0+r) (k+1)).arrow (D.restriction r hr 0 k z) =
      K.d k (k+1) ((FilteredPage.almost F r 0 k).arrow z) at hv
    rw [hv, hz]
    apply carrier_mono_mem (S := FilteredPage.almost F (r-1) (0+r+1) (k+1)) le_sup_left
    exact (mem_almost_iff F (r-1) (0+r+1) (k+1) b).mpr
      ⟨carrier_mono_mem (hmono (k+1) (by omega : 0+r+1 ≤ m)) hb,
        by rw [hclosed]; exact Submodule.zero_mem _⟩
  · intro hm
    apply represents_unique (x := b) ?_ (hη m).choose_spec
    have hstep : RepresentsOnPage D m (0+m) (k+1) b
        (D.differential m hm 0 k (ξ m)) := by
      obtain ⟨z, hz, he⟩ := hξ' m le_rfl
      have hd := ConcreteCategory.congr_hom (D.representative_formula m hm 0 k) z
      have hv := ConcreteCategory.congr_hom (D.restriction_arrow m hm 0 k) z
      refine ⟨D.restriction m hm 0 k z, ?_, ?_⟩
      · exact hv.trans (congrArg (K.d k (k+1)) hz)
      · exact hd.symm.trans (congrArg (D.differential m hm 0 k) he)
    have htransport {p q : ℤ} (e : p = q) {v : FilteredPages.Specs.object D m p (k+1)}
        (hv : RepresentsOnPage D m p (k+1) b v) :
        RepresentsOnPage D m q (k+1) b
          (reindex (FilteredPages.Specs.object D m) e rfl v) := by
      subst q
      simpa [reindex] using hv
    exact htransport (zero_add m) hstep


section Fundamental

open Spectra.Specs (BasedSpace BasedMap suspension)
open EMSpaces.Specs (loopAdjoint IsSuspensionComparison)
open SpaceCofibers.Specs (HasBasedInverse PairConnecting pullback reducedPairSequence)
open SpaceCofibers.Specs.Foundations (reducedPairProjection reducedPairCohomologyMap)
open SpaceCofibers.Specs.ConeGeometry (conePair reducedCone toSuspension)
open P202Specs.CohomologyPairs (dualComplexFunctor)
open private relComparison comparison_natural comparison_projection comparison_boundary
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan
open private reducedPairProjection_natural from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private abbrev pairExact (P : Pair.{u}) := P202.CohomologyPairs.short_exact F₂ F₂ P

private abbrev reducedPairExact (P : Pair.{u}) :=
  (shortExact_iff_degreewise_shortExact _).mp
    (SpaceCofibers.reducedCochainSequence_shortExact F₂ P)

private theorem contractible_positive (X : TopCat.{u}) [ContractibleSpace X]
    (n : ℕ) (hn : 0 < n) : IsZero (HC F₂ X n) :=
  (P202.AlexanderDuality.positiveReducedCohomologyIso F₂ X n hn).isZero_iff.mpr
    (SpaceCofibers.reducedCohomologyZeroOfContractible F₂ X n)

private theorem pointPair_proj_isIso (B : BasedCW.{u}) (n : ℕ) (hn : 0 < n) :
    IsIso (pairToAbsolute (basePair B) ((n : ℤ)+1)) := by
  let P := basePair B
  letI : ContractibleSpace P.sub := by
    letI : Unique P.sub :=
      ⟨⟨⟨B.point, rfl⟩⟩, fun p => Subtype.ext p.property⟩
    apply (contractible_iff_id_nullhomotopic _).mpr
    refine ⟨default, ?_⟩
    have he : ContinuousMap.id P.sub = ContinuousMap.const P.sub default :=
      ContinuousMap.ext (fun _ => Subsingleton.elim _ _)
    rw [he]
  let hS := shortExact_of_degreewise_shortExact _ (pairExact P)
  have h₁ := hS.homology_exact₁ (n : ℤ) ((n : ℤ)+1) (by simp)
  have h₂ := hS.homology_exact₂ ((n : ℤ)+1)
  haveI : Mono (pairToAbsolute P ((n : ℤ)+1)) :=
    h₁.mono_g ((contractible_positive P.sub n hn).eq_of_src _ _)
  haveI : Epi (pairToAbsolute P ((n : ℤ)+1)) :=
    h₂.epi_f ((contractible_positive P.sub (n+1) (by omega)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private theorem pathBoundary_isIso (B : BasedCW.{u}) (n : ℕ) (hn : 0 < n) :
    IsIso (PairConnecting F₂ (pathPair B) (pairExact (pathPair B)) n) := by
  letI : ContractibleSpace (pathPair B).space := pathSpace_contractible B
  let h := shortExact_of_degreewise_shortExact _ (pairExact (pathPair B))
  exact h.isIso_δ n ((n : ℤ)+1) (by simp)
    (contractible_positive (pathPair B).space n hn)
    (contractible_positive (pathPair B).space (n+1) (by omega))

private theorem coneBoundary_isIso (X : BasedSpace.{u}) (n : ℕ) (hn : 0 < n) :
    IsIso (PairConnecting F₂ (conePair X) (pairExact (conePair X)) n) := by
  letI : ContractibleSpace (conePair X).space :=
    SpaceCofibers.ConeGeometry.coneContractible X
  let h := shortExact_of_degreewise_shortExact _ (pairExact (conePair X))
  exact h.isIso_δ n ((n : ℤ)+1) (by simp)
    (contractible_positive (conePair X).space n hn)
    (contractible_positive (conePair X).space (n+1) (by omega))

private theorem ordinaryPullback_basedEquiv {X Y : BasedSpace.{u}} (f : BasedMap X Y)
    (hf : HasBasedInverse f) (k : ℤ) :
    IsIso ((cohomologyFunctor F₂ k).map (TopCat.ofHom f.hom).op) := by
  obtain ⟨g, hg, hf⟩ := hf
  obtain ⟨hg⟩ := hg.homotopic
  obtain ⟨hf⟩ := hf.homotopic
  let C := cohomologyFunctor F₂ k
  let F := TopCat.ofHom f.hom
  let G := TopCat.ofHom g.hom
  refine ⟨⟨C.map G.op, ?_, ?_⟩⟩
  · rw [← C.map_comp, ← op_comp]
    exact ((P202.CohomologyPairs.homotopy_invariant F₂ F₂).1
      (show TopCat.Homotopy (G ≫ F) (𝟙 Y.space) from hf) k).trans (C.map_id _)
  · rw [← C.map_comp, ← op_comp]
    exact ((P202.CohomologyPairs.homotopy_invariant F₂ F₂).1
      (show TopCat.Homotopy (F ≫ G) (𝟙 X.space) from hg) k).trans (C.map_id _)

private theorem ordinaryToReduced_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (k : ℤ) :
    (cohomologyFunctor F₂ k).map f.op ≫ ordinaryToReduced X k =
      ordinaryToReduced Y k ≫ (reducedCohomologyFunctor F₂ k).map f.op := by
  let D := dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)
  have h := congrArg (fun g => homologyMap (D.map g.op) k)
    (P202.AlexanderDuality.forgetAugmentation_naturality F₂ f)
  rw [op_comp, op_comp, D.map_comp, D.map_comp, homologyMap_comp, homologyMap_comp] at h
  exact h.symm

private theorem coneToPath_pullback_injective (K B : BasedCW.{u})
    (f : BasedMap (suspension K.toBasedSpace) B.toBasedSpace) (hf : HasBasedInverse (loopAdjoint f))
    (n : ℕ) (hn : 0 < n) :
    Function.Injective ((relativeCohomologyFunctor F₂ ((n : ℤ)+1)).map (coneToPathPair B f).op) := by
  let X := K.toBasedSpace
  letI : T2Space X := K.hausdorff
  let C := cohomologyFunctor F₂ n
  let R := relativeCohomologyFunctor F₂ ((n : ℤ)+1)
  let t := coneToPathPair B f
  let b := Cartan.Specs.coneBaseMap X
  haveI : IsIso b := by
    let e : X.space ≅ (conePair X).sub :=
      TopCat.isoOfHomeo (SpaceCofibers.ConeGeometry.coneBaseHomeomorph X)
    have he : e.hom = b := by ext; rfl
    rw [← he]
    infer_instance
  haveI : IsIso (loopToSubspace B) := by
    change IsIso (TopCat.isoOfHomeo (X := PathLayers.Specs.fiber B)
      (Y := (pathPair B).sub) (loopSubspaceHomeomorph B)).hom
    infer_instance
  haveI := ordinaryPullback_basedEquiv (loopAdjoint f) hf n
  have ht : C.map t.restrict.op ≫ C.map b.op =
      C.map (loopToSubspace B).op ≫ C.map (TopCat.ofHom (loopAdjoint f).hom).op := by
    rw [← C.map_comp, ← C.map_comp, ← op_comp, ← op_comp, coneToPath_subspace]
  haveI : IsIso (C.map t.restrict.op ≫ C.map b.op) := by rw [ht]; infer_instance
  haveI : IsIso (C.map t.restrict.op) := IsIso.of_isIso_comp_right _ (C.map b.op)
  let δ₁ := PairConnecting F₂ (pathPair B) (pairExact (pathPair B)) n
  let δ₂ := PairConnecting F₂ (conePair X) (pairExact (conePair X)) n
  haveI : IsIso δ₁ := pathBoundary_isIso B n hn
  haveI : IsIso δ₂ := coneBoundary_isIso X n hn
  have hs : C.map t.restrict.op ≫ δ₂ = δ₁ ≫ R.map t.op :=
    SpaceCofibers.connectingNatural F₂ t (pairExact _) (pairExact _) n
  haveI : IsIso (δ₁ ≫ R.map t.op) := by rw [← hs]; infer_instance
  haveI : IsIso (R.map t.op) := IsIso.of_isIso_comp_left δ₁ _
  exact (ModuleCat.mono_iff_injective _).mp inferInstance


private theorem fundamental_relative_identity (n : ℕ) (hn : 0 < n) (K B : BasedCW.{u})
    (s : reducedHC F₂ K.space n ≅ reducedHC F₂ (suspension K.toBasedSpace).space ((n : ℤ)+1))
    (f : BasedMap (suspension K.toBasedSpace) B.toBasedSpace)
    (a : HC F₂ K.space n) (x : HC F₂ (PathLayers.Specs.fiber B) n) (y : HC F₂ B.space ((n : ℤ)+1))
    (hs : IsSuspensionComparison K n s) (hf : HasBasedInverse (loopAdjoint f))
    (hx : (cohomologyFunctor F₂ n).map (TopCat.ofHom (loopAdjoint f).hom).op x = a)
    (hy : pullback F₂ ((n : ℤ)+1) f (ordinaryToReduced B.space ((n : ℤ)+1) y) =
      s.hom (ordinaryToReduced K.space n a)) : PairIdentity B n x y := by
  let X := K.toBasedSpace
  let S := suspension X
  let t := coneToPathPair B f
  let P := conePair X
  let Q := Cartan.Specs.pointPair S
  let p := Cartan.Specs.coneToSuspensionPair X
  let b := Cartan.Specs.coneBaseMap X
  let g : Q ⟶ basePair B := ⟨TopCat.ofHom f.hom, by
    intro z hz
    change z = S.point at hz
    change f z = B.point
    rw [hz, f.point_eq]⟩
  let k : ℤ := (n : ℤ)+1
  let C := cohomologyFunctor F₂ n
  let R := relativeCohomologyFunctor F₂ k
  let U := reducedCohomologyFunctor F₂ n
  let V := reducedCohomologyFunctor F₂ k
  haveI : IsIso (loopToSubspace B) := by
    change IsIso (TopCat.isoOfHomeo (X := PathLayers.Specs.fiber B)
      (Y := (pathPair B).sub) (loopSubspaceHomeomorph B)).hom
    infer_instance
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective (C.map (loopToSubspace B).op)).mp inferInstance x
  haveI := pointPair_proj_isIso B n hn
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (pairToAbsolute (basePair B) k)).mp inferInstance y
  refine ⟨v, w, hv, hw, ?_⟩
  have ht : t ≫ endpointPair B = p ≫ g := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    exact coneToPath_endpoint B f
  obtain ⟨p', b', hp', hb', hq⟩ := hs
  have hpp : p' = p := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    apply TopCat.ext
    exact hp'
  have hbb : b' = b := by
    apply TopCat.ext
    intro z
    exact Subtype.ext (hb' z)
  rw [hpp, hbb] at hq
  obtain ⟨q, hqinv, hqs⟩ := hq (reducedPairExact P)
  have hslice : C.map b.op (C.map t.restrict.op v) = a := by
    rw [← ConcreteCategory.comp_apply, ← C.map_comp, ← op_comp, coneToPath_subspace,
      op_comp, C.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg (C.map (TopCat.ofHom (loopAdjoint f).hom).op) hv).trans hx
  have hδ := SpaceCofibers.connectingNatural F₂ t (pairExact P) (pairExact (pathPair B)) n
  apply coneToPath_pullback_injective K B f hf n hn
  apply (ModuleCat.mono_iff_injective (relComparison P k).hom).mp inferInstance
  have hleft : R.map t.op (R.map (endpointPair B).op w) = R.map p.op (R.map g.op w) := by
    simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using
      congrArg (fun j : P ⟶ basePair B => R.map j.op w) ht
  have hright : R.map t.op (PairConnecting F₂ (pathPair B) (pairExact (pathPair B)) n v) =
      PairConnecting F₂ P (pairExact P) n (C.map t.restrict.op v) :=
    (ConcreteCategory.congr_hom hδ v).symm
  rw [hleft, hright]
  let w' := (relComparison (basePair B) k).hom w
  have hw' : reducedPairProjection F₂ (basePair B) k w' = ordinaryToReduced B.space k y := by
    rw [← hw]
    exact ConcreteCategory.congr_hom (comparison_projection (basePair B) (reducedPairExact _) k) w
  have hmap {P Q : Pair.{u}} (i : P ⟶ Q) (z : HCR F₂ Q k) :
      (relComparison P k).hom (R.map i.op z) =
        reducedPairCohomologyMap F₂ i k ((relComparison Q k).hom z) :=
    (ConcreteCategory.congr_hom (comparison_natural i k) z).symm
  have hred : reducedPairProjection F₂ Q k (reducedPairCohomologyMap F₂ g k w') =
      s.hom (ordinaryToReduced K.space n a) := calc
    _ = V.map g.map.op (reducedPairProjection F₂ (basePair B) k w') :=
      (ConcreteCategory.congr_hom (reducedPairProjection_natural F₂ g k) w').symm
    _ = _ := by rw [hw']; exact hy
  change reducedPairProjection F₂ Q k = q.inv at hqinv
  have hq' : reducedPairCohomologyMap F₂ g k w' = q.hom (s.hom (ordinaryToReduced K.space n a)) := by
    rw [← hred, hqinv]
    exact (ConcreteCategory.congr_hom q.inv_hom_id _).symm
  have hsa : U.map b.op (ordinaryToReduced P.sub n (C.map t.restrict.op v)) =
      ordinaryToReduced K.space n a := by
    rw [← hslice]
    exact (ConcreteCategory.congr_hom (ordinaryToReduced_natural b n) (C.map t.restrict.op v)).symm
  rw [hmap, hmap]
  change reducedPairCohomologyMap F₂ p k (reducedPairCohomologyMap F₂ g k w') = _
  rw [hq']
  have hboundary := ConcreteCategory.congr_hom
    (comparison_boundary P (reducedPairExact P) n) (C.map t.restrict.op v)
  change _ = (relComparison P k).hom
    (PairConnecting F₂ P (pairExact P) n (C.map t.restrict.op v))
  have hcal := ConcreteCategory.congr_hom hqs
    (ordinaryToReduced P.sub n (C.map t.restrict.op v))
  simp only [ConcreteCategory.comp_apply] at hboundary hcal
  exact ((congrArg (fun a => reducedPairCohomologyMap F₂ p k (q.hom (s.hom a)))
    hsa).symm.trans hcal).trans hboundary.symm

/-- The loop suspension identity extends to the iterated Steenrod squares. -/
theorem pairIdentity_conditional : Expected.pairIdentity.{u} := by
  intro n hn K B s f a x y _ _ hs hf hx hy T A R U hT hAW laws I d x' y' h
  exact pairIdentity_of_squarePair laws
    (Cartan.connectingCompatibility T A R U hT hAW laws)
    (fundamental_relative_identity n (by omega) K B s f a x y hs hf hx hy) h

end Fundamental


section Skeletal

open PathSerre.Specs (Cochains IsSkeletal cochainRestriction)
open PathLayers.Specs (stageSet endpoint fiber)
open P202Specs.CohomologyPairs (cochainSequenceMap)
open SpaceCofibers.Specs (PairConnecting)
open private skeletonLT_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private abbrev skeletalPair (B : BasedCW.{u}) (p : ℕ) : Pair.{u} :=
  ⟨B.space, stageSet (𝟙 B.space) p⟩

private theorem point_mem_skeleton (B : BasedCW.{u}) (p : ℕ) (hp : 0 < p) :
    B.point ∈ (skeletalPair B p).subspace := by
  letI := B.hausdorff
  letI := B.cells
  rcases B.pointCell with ⟨j, hj⟩
  change B.point ∈ Topology.CWComplex.skeletonLT (Set.univ : Set B.toBasedSpace) p
  exact Topology.CWComplex.mem_skeletonLT_iff.mpr ⟨0, by exact_mod_cast hp, j, hj⟩

private theorem skeletal_cohomology_vanishes (B : BasedCW.{u}) (m n : ℕ) (h : m ≤ n) :
    IsZero (HC F₂ (skeletalPair B m).sub n) := by
  letI := SpaceCofibers.cwStructure B
  let X := B.toBasedSpace
  let Y := P202Specs.CellularChains.skeletalSpace X m
  have he : P202.Cellular.skeletonLT X m = (skeletalPair B m).subspace :=
    skeletonLT_eq B m
  let e : Y ≅ (skeletalPair B m).sub := TopCat.isoOfHomeo (Homeomorph.setCongr he)
  have hY := P202.Homology.CellularComparison.skeletalVanishing X F₂ F₂ m n h
  have hZ : IsZero (H F₂ (skeletalPair B m).sub n) :=
    ((homologyFunctor F₂ n).mapIso e).isZero_iff.mp hY
  have hinj := (P202.UniversalCoefficients.field_duality F₂).1 (skeletalPair B m).sub n
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun a b => hinj.1 (LinearMap.ext fun z => ?_)⟩
  have hz : z = (0 : H F₂ (skeletalPair B m).sub n) :=
    ConcreteCategory.congr_hom (hZ.eq_of_src (𝟙 _) 0) z
  rw [hz, map_zero, map_zero]

private theorem homologyMap_apply_cycle
    {K L : CochainComplex (ModuleCat.{u} F₂) ℤ} (f : K ⟶ L) (k : ℤ) (x : K.cycles k) :
    homologyMap f k (K.homologyπ k x) = L.homologyπ k (cyclesMap f k x) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f k) x

private theorem iCycles_apply_cycle
    {K L : CochainComplex (ModuleCat.{u} F₂) ℤ} (f : K ⟶ L) (k : ℤ) (x : K.cycles k) :
    L.iCycles k (cyclesMap f k x) = f.f k (K.iCycles k x) :=
  ConcreteCategory.congr_hom (cyclesMap_i f k) x

/-- A representative of the relative identity can be corrected using a base
cocycle vanishing on the entire d-skeleton, while keeping its restriction
class on the loop fiber. -/
theorem exists_skeletal_transgression_cochains (B : BasedCW.{u}) (d : ℕ) (hd : 0 < d)
    (x : HC F₂ (fiber B) d) (y : HC F₂ B.space ((d : ℤ)+1))
    (hxy : PairIdentity B d x y) :
    ∃ (a : (pathCochains B).X (d : ℤ)) (b : (Cochains B.space).cycles ((d : ℤ)+1))
      (z : (Cochains (pathPair B).sub).cycles (d : ℤ)),
      let k := (d : ℤ)+1
      let b₀ := (Cochains B.space).iCycles k b
      (Cochains B.space).homologyπ k b = y ∧
      (cochainRestriction (𝟙 B.space) k).f k b₀ = 0 ∧
      (pathCochains B).d d k a = ((cochains F₂).map (endpoint B).op).f k b₀ ∧
      ((cochains F₂).map (pathPair B).inclusion.op).f d a = (Cochains (pathPair B).sub).iCycles d z ∧
      (cohomologyFunctor F₂ d).map (loopToSubspace B).op
        ((Cochains (pathPair B).sub).homologyπ d z) = x := by
  let k : ℤ := (d : ℤ)+1
  let P := skeletalPair B (d+1)
  let Q := basePair B
  let T := pathPair B
  let i : Q ⟶ P := ⟨𝟙 B.space, fun z hz => by
    change z = B.point at hz
    change z ∈ P.subspace
    rw [hz]
    exact point_mem_skeleton B (d+1) (by omega)⟩
  let S := cochainSequence F₂ F₂ P
  let hS := shortExact_of_degreewise_shortExact _ (pairExact P)
  obtain ⟨v, w, hv, hw, hδ⟩ := hxy
  have hz := skeletal_cohomology_vanishes B (d+1) (d+1) le_rfl
  have hg : homologyMap S.g k y = 0 :=
    ConcreteCategory.congr_hom (hz.eq_of_tgt (homologyMap S.g k) 0) y
  obtain ⟨w₁, hw₁⟩ := ((ShortComplex.exact_iff_of_hasForget _).mp (hS.homology_exact₂ k)) y hg
  change (HCR F₂ P k : Type u) at w₁
  change pairToAbsolute P k w₁ = y at hw₁
  let ρ := (relativeCochains F₂).map i.op
  have hcomm : ρ ≫ P202Specs.CohomologyPairs.relativeToAbsolute F₂ F₂ Q = S.f := by
    have h := (cochainSequenceMap F₂ F₂ i).comm₁₂
    change ρ ≫ P202Specs.CohomologyPairs.relativeToAbsolute F₂ F₂ Q =
      S.f ≫ (cochains F₂).map (𝟙 B.space).op at h
    rw [op_id, (cochains F₂).map_id] at h
    exact h.trans (Category.comp_id S.f)
  haveI := pointPair_proj_isIso B d hd
  have hwρ : homologyMap ρ k w₁ = w := by
    apply (ModuleCat.mono_iff_injective (pairToAbsolute Q k)).mp inferInstance
    change (homologyMap ρ k ≫ homologyMap _ k) w₁ = _
    rw [← homologyMap_comp, hcomm]
    exact hw₁.trans hw.symm
  obtain ⟨e, he⟩ := (ModuleCat.epi_iff_surjective (S.X₁.homologyπ k)).mp inferInstance w₁
  obtain ⟨z, hz'⟩ := (ModuleCat.epi_iff_surjective ((Cochains T.sub).homologyπ d)).mp inferInstance v
  let p := (relativeCochains F₂).map (endpointPair B).op
  let b := cyclesMap S.f k e
  let b' := cyclesMap (ρ ≫ p) k e
  have hb' : (cochainSequence F₂ F₂ T).X₁.homologyπ k b' =
      PairConnecting F₂ T (pairExact T) d v := by
    change ((relativeCochains F₂).obj (op T)).homologyπ k (cyclesMap (ρ ≫ p) k e) = _
    calc
      _ = homologyMap (ρ ≫ p) k (S.X₁.homologyπ k e) :=
        (homologyMap_apply_cycle (ρ ≫ p) k e).symm
      _ = homologyMap p k (homologyMap ρ k w₁) := by
        rw [homologyMap_comp, ConcreteCategory.comp_apply, he]
      _ = _ := (congrArg (homologyMap p k) hwρ).trans hδ
  obtain ⟨a, ha, hda⟩ := exists_correctedLift (cochainSequence F₂ F₂ T) (pairExact T) d z b'
    (by
      change PairConnecting F₂ T (pairExact T) d ((Cochains T.sub).homologyπ d z) = _
      exact (congrArg (PairConnecting F₂ T (pairExact T) d) hz').trans hb'.symm)
  refine ⟨a, b, z, ?_, ?_, ?_, ha, ?_⟩
  · change S.X₂.homologyπ k (cyclesMap S.f k e) = y
    rw [← homologyMap_apply_cycle, he]
    exact hw₁
  · have hzero := ConcreteCategory.congr_hom
      (congrArg (fun h : S.X₁ ⟶ S.X₃ => h.f k) S.zero) (S.X₁.iCycles k e)
    change S.g.f k (S.X₂.iCycles k (cyclesMap S.f k e)) = 0
    rw [iCycles_apply_cycle]
    exact hzero
  · change (pathCochains B).d d k a = ((cochains F₂).map (endpoint B).op).f k
      (S.X₂.iCycles k (cyclesMap S.f k e))
    change (pathCochains B).d d k a = _ at hda
    rw [hda]
    change (cochainSequence F₂ F₂ T).f.f k
      (((relativeCochains F₂).obj (op T)).iCycles k (cyclesMap (ρ ≫ p) k e)) = _
    rw [iCycles_apply_cycle, iCycles_apply_cycle]
    have ht := (cochainSequenceMap F₂ F₂ (endpointPair B)).comm₁₂
    change p ≫ (cochainSequence F₂ F₂ T).f =
      P202Specs.CohomologyPairs.relativeToAbsolute F₂ F₂ Q ≫ (cochains F₂).map (endpoint B).op at ht
    have hs : (ρ ≫ p) ≫ (cochainSequence F₂ F₂ T).f =
        S.f ≫ (cochains F₂).map (endpoint B).op := by
      rw [Category.assoc, ht, ← Category.assoc, hcomm]
    exact ConcreteCategory.congr_hom (congrArg (fun h => h.f k) hs) (S.X₁.iCycles k e)
  · rw [hz']
    exact hv

end Skeletal


section Assembly

open PathSerre.Specs (Cochains IsSkeletal cochainRestriction SecondPage)
open PathLayers.Specs (stage stageToTotal endpoint fiber)
open scoped TensorProduct

private theorem cochain_mem_step_zero (B : BasedCW.{u}) {F : Filtration (pathCochains B)}
    (hF : IsSkeletal (endpoint B) F) (k : ℤ) (a : (pathCochains B).X k) :
    a ∈ carrier (F.piece 0 k) := by
  let Y := stage (endpoint B) 0
  letI : IsEmpty Y := ⟨fun y => by
    letI := B.hausdorff
    letI := B.cells
    have hy : PathLayers.Specs.endpoint B y.1 ∈
        Topology.CWComplex.skeletonLT (Set.univ : Set B.toBasedSpace) 0 := y.2
    obtain ⟨m, hm, _, _⟩ := Topology.CWComplex.mem_skeletonLT_iff.mp hy
    exact not_lt_zero hm⟩
  have hY := P202.SingularDegreeZero.emptyOrdinaryX F₂ F₂ Y k
  let D := P202Specs.CohomologyPairs.dualFunctor F₂ F₂
  have hz : IsZero ((Cochains Y).X k) := D.map_isZero (IsZero.op hY)
  rw [hF, mem_carrier_kernel]
  exact ConcreteCategory.congr_hom (hz.eq_of_tgt
    ((cochainRestriction (endpoint B) 0).f k) 0) a

private theorem endpoint_pullback_mem {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    (hF : IsSkeletal (endpoint B) F) (m : ℕ) (k : ℤ) (b : (Cochains B.space).X k)
    (hb : (cochainRestriction (𝟙 B.space) m).f k b = 0) :
    ((cochains F₂).map (endpoint B).op).f k b ∈ carrier (F.piece m k) := by
  let p : stage (endpoint B) m ⟶ stage (𝟙 B.space) m :=
    TopCat.ofHom ⟨fun γ => ⟨endpoint B γ.1, γ.2⟩,
      ((endpoint B).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hp : stageToTotal (endpoint B) m ≫ endpoint B =
      p ≫ stageToTotal (𝟙 B.space) m := rfl
  let C := cochains F₂
  have hc : C.map (endpoint B).op ≫ cochainRestriction (endpoint B) m =
      cochainRestriction (𝟙 B.space) m ≫ C.map p.op := by
    change C.map (endpoint B).op ≫ C.map (stageToTotal (endpoint B) m).op =
      C.map (stageToTotal (𝟙 B.space) m).op ≫ C.map p.op
    rw [← C.map_comp, ← C.map_comp, ← op_comp, ← op_comp, hp]
  rw [hF, mem_carrier_kernel]
  have he := ConcreteCategory.congr_hom (congrArg (fun h => h.f k) hc) b
  change (cochainRestriction (endpoint B) m).f k (((cochains F₂).map (endpoint B).op).f k b) =
    (C.map p.op).f k ((cochainRestriction (𝟙 B.space) m).f k b) at he
  exact he.trans (by rw [hb, map_zero])

set_option maxHeartbeats 700000 in
/-- After identifying the two normalized edge classes, the corrected
cochains realize all of the asserted page representatives and differentials. -/
theorem realizes_of_edge_representatives {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} {P : FilteredPages.Specs.FilteredPairing F F F}
    {M : FilteredPages.Specs.PagePairing P D D D}
    (hF : IsSkeletal (endpoint B) F) (E : SecondPage D P M) (d : ℕ) (hd : 1 ≤ d)
    (x : HC F₂ (fiber B) d) (y : HC F₂ B.space ((d : ℤ)+1))
    (a : (pathCochains B).X (d : ℤ)) (b : (Cochains B.space).cycles ((d : ℤ)+1))
    (hy : (Cochains B.space).homologyπ ((d : ℤ)+1) b = y)
    (hb : (cochainRestriction (𝟙 B.space) ((d : ℤ)+1)).f ((d : ℤ)+1)
      ((Cochains B.space).iCycles ((d : ℤ)+1) b) = 0)
    (hda : (pathCochains B).d d ((d : ℤ)+1) a =
      ((cochains F₂).map (endpoint B).op).f ((d : ℤ)+1) ((Cochains B.space).iCycles ((d : ℤ)+1) b))
    (ha₂ : RepresentsOnPage D 2 0 d a
      (reindex (FilteredPages.Specs.object D 2) rfl (by push_cast; omega)
        (E.iso 0 d (cohomologyUnit B.space ⊗ₜ[F₂] x))))
    (hb₂ : RepresentsOnPage D 2 ((d : ℤ)+1) ((d : ℤ)+1) ((pathCochains B).d d ((d : ℤ)+1) a)
      (reindex (FilteredPages.Specs.object D 2) (by push_cast; omega) (by push_cast; omega)
        (E.iso (d+1) 0 (cast (by push_cast; rfl) y ⊗ₜ[F₂] cohomologyUnit (fiber B))))) :
    Realizes E d x y := by
  have hmem : (pathCochains B).d d ((d : ℤ)+1) a ∈ carrier (F.piece ((d : ℤ)+1) ((d : ℤ)+1)) := by
    rw [hda]
    exact endpoint_pullback_mem hF (d+1) ((d : ℤ)+1) _ hb
  obtain ⟨ξ, η, hξ, hη, hvan, hdiff⟩ :=
    transgression_of_filtered_cochains D d ((d : ℤ)+1) a (cochain_mem_step_zero _ hF d a) hmem
  refine ⟨a, b, ξ, η, ?_⟩
  dsimp only
  refine ⟨hy, hb, hda, ?_, ?_, ?_, ?_, ?_, hdiff (by omega)⟩
  · exact represents_unique (D := D) (hξ 2 (by omega)) ha₂
  · apply represents_unique (D := D) (hη 2)
    with_reducible exact hb₂
  · exact fun r _ hr => hξ r hr
  · intro r _
    rw [← hda]
    exact hη r
  · exact fun _ hr => hvan _ (by omega)


set_option maxHeartbeats 700000 in
/-- The normalized path spectral sequence realizes the relative criterion
once its base and fiber edge identifications are available. -/
theorem transgression_conditional
    (spectralSequence : PathSerre.Specs.Expected.spectralSequence.{u})
    (baseEdge : BaseEdge.Specs.Expected.baseEdge.{u})
    (fiberEdge : FiberEdge.Specs.fiberEdge.{u}) :
    Expected.transgression.{u} := by
  intro n hn B hB hfinite
  obtain ⟨F, D, C, L, _, P, M, hF, _, hquadrant, ⟨E, hnormalized⟩, _⟩ :=
    spectralSequence n hn B hB hfinite
  refine ⟨F, D, C, L, P, M, E, hF, hquadrant, hnormalized, ?_⟩
  intro d hd x y hxy
  obtain ⟨a, b, z, hy, hb, hda, haz, hzx⟩ :=
    exists_skeletal_transgression_cochains B d (by omega) x y hxy
  have hmem :
      (pathCochains B).d d ((d : ℤ)+1) a ∈
        carrier (F.piece ((d : ℤ)+1) ((d : ℤ)+1)) := by
    rw [hda]
    exact endpoint_pullback_mem hF (d+1) ((d : ℤ)+1) _ hb
  have hsource :=
    fiberEdge n hn B hB F D C L P M E hF hquadrant hnormalized d hd a hmem x z haz hzx
  have htarget :=
    baseEdge n hn B hB hfinite F D C L P M E hF hquadrant hnormalized (d+1)
      (by omega) b hb
  refine realizes_of_edge_representatives hF E d hd x y a b hy hb hda ?_ ?_
  · with_reducible exact hsource
  · rw [hda, ← hy]
    -- In the base row the filtration and total degree both equal d + 1.
    simp only [reindex, eqToHom_refl, ModuleCat.hom_id]
    exact htarget

end Assembly
end JointGeometry.Transgression

universe v8_closure_1beb02a997d2a522_u0
theorem _root_.«JointGeometry».«Transgression».«pairIdentity» : _root_.«JointGeometry».«Transgression».«Specs».«Expected».«pairIdentity».{v8_closure_1beb02a997d2a522_u0} :=
  @_root_.«JointGeometry».«Transgression».«pairIdentity_conditional».{v8_closure_1beb02a997d2a522_u0}
theorem _root_.«JointGeometry».«Transgression».«transgression» : _root_.«JointGeometry».«Transgression».«Specs».«Expected».«transgression».{v8_closure_1beb02a997d2a522_u0} :=
  @_root_.«JointGeometry».«Transgression».«transgression_conditional».{v8_closure_1beb02a997d2a522_u0} (@_root_.«JointGeometry».«PathSerre».«spectralSequence».{v8_closure_1beb02a997d2a522_u0}) (@_root_.«JointGeometry».«Transgression».«BaseEdge».«baseEdge».{v8_closure_1beb02a997d2a522_u0}) (@_root_.«JointGeometry».«Transgression».«FiberEdge».«fiberEdge».{v8_closure_1beb02a997d2a522_u0})
