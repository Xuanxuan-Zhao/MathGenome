import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveCanonicalForms
import Mathlib.Topology.Semicontinuity.Basic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SUR07
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SurfaceEffective
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SurfaceGeneration
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Dimension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZMT
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Ample
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open SchemeFoundations SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.SurfaceDivisorIntersection
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints
open SchemeFoundations.ChowCycleSpecs
open private associatedNatMulIso divisorClassHom exists_surface_curve_point from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceHodgeIndex
open private pointDim_lt_of_ne_generic pointDim_add_coheight from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private pointDim_eq_height from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierCycleLocality
open private euler_congr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch

universe u
noncomputable section
namespace GeoVolumeTwo.SUR07
open AmpleLemmas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
open private pointDim_closedImmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private pointDim_generic from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private genericPoint_iff_no_strict_generalization from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

set_option linter.style.haveILetI false
variable [IsIntegral X] [IsNoetherian X]

/-- At a generic point of a component the prime is minimal over a nonzero
principal ideal. This applies even when the divisor has multiplicities. -/
lemma componentDim (p : X ⟶ Spec (.of k)) [IsProper p] (hd : topologicalKrullDim X = 2)
    (I : EffectiveCartier X) {C : Scheme.{u}} [IsIntegral C]
    (i : C ⟶ I.val.subscheme) [IsClosedImmersion i]
    (hi : Set.range i ∈ irreducibleComponents I.val.subscheme) :
    topologicalKrullDim C = 1 := by
  let j := I.val.subschemeι
  let z := i (genericPoint C)
  let x := j z
  have hz : z ∈ genericPoints I.val.subscheme := by
    change closure ({i (genericPoint C)} : Set I.val.subscheme) ∈ irreducibleComponents I.val.subscheme
    rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq,
      genericPoint_closure, Set.image_univ]
    exact hi
  obtain ⟨U,hx,a,ha,he⟩ := I.property x
  letI : Nonempty U.1 := ⟨⟨x,hx⟩⟩
  letI : IsNoetherianRing Γ(X,U.1) := IsLocallyNoetherian.component_noetherian U
  letI : IsDomain Γ(X,U.1) := IsIntegral.component_integral U.1
  let y := U.2.primeIdealOf ⟨x,hx⟩
  have hy : U.2.fromSpec y = x := U.2.fromSpec_primeIdealOf _
  have supp (q : Spec Γ(X,U.1)) : U.2.fromSpec q ∈ Set.range j ↔ a ∈ q.asIdeal := by
    have hu : U.2.fromSpec q ∈ U.1 := by
      change U.2.fromSpec q ∈ (U.1 : Set X)
      rw [← U.2.range_fromSpec]
      exact Set.mem_range_self _
    change U.2.fromSpec q ∈ Set.range I.val.subschemeι ↔ _
    rw [I.val.range_subschemeι]
    change U.2.fromSpec q ∈ I.val.support ↔ _
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hu,
      he, X.zeroLocus_span, X.mem_zeroLocus_iff]
    have hb : U.2.fromSpec q ∈ X.basicOpen a ↔ a ∉ q.asIdeal := by
      change q ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
      rw [U.2.fromSpec_preimage_basicOpen]
      rfl
    simp [hb]
  have hay := (supp y).mp (hy.symm ▸ show x ∈ Set.range j from ⟨z,rfl⟩)
  have hm : y.asIdeal ∈ (Ideal.span ({a} : Set Γ(X,U.1))).minimalPrimes := by
    refine ⟨⟨y.isPrime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hay)⟩, ?_⟩
    intro J hJ hle
    let q : Spec Γ(X,U.1) := ⟨J,hJ.1⟩
    obtain ⟨w,hw⟩ := (supp q).mpr (hJ.2 (Ideal.subset_span (Set.mem_singleton a)))
    have hs := (show q ⤳ y from (PrimeSpectrum.le_iff_specializes _ _).mp hle).map U.2.fromSpec.continuous
    rw [← hw, hy] at hs
    have ew := (genericPoint_iff_no_strict_generalization z).mp hz w
      (j.isEmbedding.isInducing.specializes_iff.mp hs)
    have eq : y = q := U.2.fromSpec.isEmbedding.injective (hy.trans ((congrArg j ew.symm).trans hw))
    exact (congrArg PrimeSpectrum.asIdeal eq).le
  have hh : Order.coheight x = 1 := by
    rw [← hy, coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight]
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hm)
      (Order.one_le_iff_ne_zero.mpr fun h => ?_)
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) (by simpa [Ideal.height_eq_zero_iff_eq_bot.mp h] using hay)
  obtain ⟨d,c,heq,hc,hs⟩ := pointDim_add_coheight p 2 hd x
  have hc' : c = 1 := by exact_mod_cast hc.symm.trans hh
  have hd' : d = 1 := by omega
  have hdim : pointDim x = topologicalKrullDim C :=
    (pointDim_closedImmersion j z).trans ((pointDim_closedImmersion i _).trans (pointDim_generic C))
  exact hdim.symm.trans (heq.trans (by rw [hd']; rfl))

omit [AlgebraicGeometry.IsNoetherian X] in
attribute [local instance] specializationOrder in
lemma contractedCurve (p : X ⟶ Spec (.of k)) [IsProper p] (hd : topologicalKrullDim X = 2)
    (f : X ⟶ Y) (y : Y) (hy : IsClosed ({y} : Set Y))
    (h : 1 ≤ topologicalKrullDim (f.fiber y)) :
    ∃ x : X, pointDim x = 1 ∧ f x = y := by
  have hs (x z : X) (hx : f x = y) (hxz : x ⤳ z) : f z = y :=
    (hxz.map f.continuous).mem_closed hy hx
  by_cases hg : f (genericPoint X) = y
  · obtain ⟨x⟩ := exists_surface_curve_point p hd
    exact ⟨x.1,x.2.2,hs _ _ hg (genericPoint_specializes _)⟩
  have hk : 1 ≤ Order.krullDim (f.fiber y) := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := f.fiber y))]
    exact h
  obtain ⟨l,hl⟩ := (Order.le_krullDim_iff (n := 1)).mp hk
  let a : Fin (l.length+1) := ⟨0,by omega⟩
  let b : Fin (l.length+1) := ⟨1,by omega⟩
  have hab : l a < l b := l.strictMono (show a.val < b.val from Nat.zero_lt_one)
  let x := f.fiberι y (l b)
  have hx : f x = y := (f.fiberHomeo y (l b)).property
  have hlt : f.fiberι y (l a) < x :=
    lt_of_le_of_ne ((show l b ⤳ l a from hab.le).map (f.fiberι y).continuous)
      (fun e => hab.ne ((f.fiberι y).isEmbedding.injective e))
  have hpos : 0 < Order.height x := Order.height_pos.mpr fun hm => hlt.not_ge (hm hlt.le)
  obtain ⟨d,c,he,hc,hadd⟩ := pointDim_add_coheight p 2 hd x
  have hu := pointDim_lt_of_ne_generic p 2 hd x (fun e => hg (e ▸ hx))
  rw [he] at hu
  have hu' : d < 2 := by exact_mod_cast (WithBot.coe_lt_coe.mp hu : (d : ℕ∞) < (↑(2 : ℕ) : ℕ∞))
  have hl' : d ≠ 0 := by
    rintro rfl
    rw [pointDim_eq_height] at he
    exact hpos.ne' (WithBot.coe_injective he)
  exact ⟨x,he.trans (by rw [show d = 1 by omega]; rfl),hx⟩

/-- Upper semicontinuity reduces the dimension bound to closed fibres. -/
lemma finiteOfNoContraction (p : X ⟶ Spec (.of k)) [IsProper p] (hd : topologicalKrullDim X = 2)
    (f : X ⟶ Y) [IsProper f] [IsNoetherian Y]
    (h : ∀ {C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C],
      topologicalKrullDim C = 1 → ∀ y : Y, (∀ z : C, f (i z) = y) → False) : IsFinite f := by
  have small (y : Y) : topologicalKrullDim (f.fiber y) ≤ 0 := by
    by_contra hn
    have hc := (Dimension.properFiberSemicontinuous f).isClosed_preimage 1
    obtain ⟨w,hw,hcl⟩ := hc.exists_closed_singleton ⟨y,le_of_not_gt fun ht =>
      hn (SurfaceGeneration.lowDim _ ht)⟩
    obtain ⟨x,hx,hfx⟩ := contractedCurve p hd f w hcl hw
    letI := ChowCycleGroups.reducedClosureIntegral x
    apply h (reducedClosureι x) ((ChowCycleGroups.reducedClosureDimension x).trans hx) w
    intro z
    have hz : reducedClosureι x z ∈ Set.range (reducedClosureι x) := Set.mem_range_self _
    rw [Scheme.IdealSheafData.range_subschemeι, reducedClosureIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal] at hz
    exact ((specializes_iff_mem_closure.mpr (show reducedClosureι x z ∈ closure {x} from hz)).map
      f.continuous).mem_closed hcl hfx
  refine @ZMT.properQuasiFiniteIsFinite _ _ f _ ?_
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  let q := f.fiberToSpecResidueField y
  haveI : IsProper q := inferInstanceAs (IsProper (Limits.pullback.snd f (Y.fromSpecResidueField y)))
  letI := LocallyOfFiniteType.isLocallyNoetherian q
  letI := QuasiCompact.compactSpace_of_compactSpace q
  letI : IsLocallyArtinian (f.fiber y) :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero (small y)
  letI : IsArtinianScheme (f.fiber y) := ⟨⟩
  rw [← Scheme.Hom.range_fiberι]
  exact Set.finite_range _

open private padSections pullback_of_chartCoordinates from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmpleProjectiveImmersion
open private trivialize_globalFrame from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveCanonicalForms
open private pullSection_nonvanishing from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple

omit [IsIntegral X] in
lemma tupleOfGenerated (L : LineBundle X) (hg : GloballyGenerated L.val) :
    ∃ n, ∃ t : Tuple X n, t.line = L := by
  classical
  have hc : IsOpenCover (fun s : Section L.val ⊤ => nonvanishing s) :=
    IsOpenCover.mk ((LineBundles.generationCover X L _ _).mp hg)
  obtain ⟨I,hI⟩ := hc.exists_finite_of_compactSpace
  let e := Fintype.equivFin I
  let s (j : ULift.{u} (Fin (Fintype.card I))) : Section L.val ⊤ := (e.symm j.down).val
  refine ⟨_,padSections L _ s ((LineBundles.generationCover X L _ s).mpr ?_)⟩
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := hI.exists_mem x
  exact Opens.mem_iSup.mpr ⟨ULift.up (e i), by simpa [s] using hi⟩

lemma trivialOnFiber {C : Scheme.{u}} (f : C ⟶ Y) (y : Y) (h : ∀ z, f z = y)
    (L : LineBundle Y) (s : Section L.val ⊤) (hs : y ∈ nonvanishing s) :
    Nonempty (unit C ≅ (modulePullback f).obj L.val) := by
  let t : Section ((modulePullback f).obj L.val) ⊤ := pullSection f s
  have ht : nonvanishing t = ⊤ := by
    rw [show nonvanishing t = f ⁻¹ᵁ nonvanishing s from pullSection_nonvanishing f L.property s]
    exact top_unique fun z _ => show f z ∈ nonvanishing s from (h z).symm ▸ hs
  obtain ⟨e,_⟩ := trivialize_globalFrame ht _
    (LineBundles.nonvanishingTrivializes C _ ⊤ t le_top)
  exact ⟨e⟩

/-- A generating tuple defines a proper map. A coordinate nonzero at the
image of a contracted curve would trivialize the line on that curve. -/
lemma ampleGenerated (p : X ⟶ Spec (.of k)) [IsProper p] (hd : topologicalKrullDim X = 2)
    (L : LineBundle X) (hg : GloballyGenerated L.val)
    (hpos : ∀ {C : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C],
      topologicalKrullDim C = 1 → 0 < lineBundleDegree (i ≫ p) (LineBundles.pullbackLineBundle i L)) :
    IsAmple L := by
  obtain ⟨n,t,ht⟩ := tupleOfGenerated L hg
  let S := Spec (.of k)
  obtain ⟨A⟩ := RelativeProjectiveSpace.standardCharts S n
  obtain ⟨j,hj,_⟩ := RepresentableProjectivePoints.chartMap A (Over.mk p) t
  obtain ⟨q,hq,ha⟩ := RepresentableProjectivePoints.universalTuple S n A
  obtain ⟨e,_⟩ := pullback_of_chartCoordinates ha hj
  let f := j.left
  let b : (modulePullback f).obj q.line.val ≅ L.val := e ≪≫ eqToIso (congrArg Subtype.val ht)
  let g := (projectiveSpace S n).hom
  haveI : IsProper g := ProperProjectiveSpace.isProper S n
  haveI : IsProper (f ≫ g) := (show f ≫ g = p from Over.w j).symm ▸ ‹IsProper p›
  haveI : IsProper f := IsProper.of_comp f g
  letI := LocallyOfFiniteType.isLocallyNoetherian g
  letI := QuasiCompact.compactSpace_of_compactSpace g
  letI : IsNoetherian (projectiveSpace S n).left := ⟨⟩
  haveI : IsFinite f := by
    apply finiteOfNoContraction p hd f
    intro C i _ _ hc y hy
    obtain ⟨r,hr⟩ := Opens.mem_iSup.mp (show y ∈ ⨆ r, A.opens r from A.cover.symm ▸ trivial)
    obtain ⟨a⟩ := trivialOnFiber (i ≫ f) y hy q.line (q.sectionAt r) (by rw [universalOpens hq]; exact hr)
    let d := a ≪≫ ((Scheme.Modules.pullbackComp i f).app q.line.val).symm ≪≫
      (modulePullback i).mapIso b
    exact (hpos i hc).ne (sub_eq_zero.mpr (euler_congr (i ≫ p) d.symm)).symm
  obtain ⟨_,h⟩ := (finiteProjectiveSpace A q hq f).2.1
  exact (ampleIso (M := LineBundles.pullbackLineBundle f q.line) (L := L) b).mp h

open Specs.SchemeFoundations.IntegralSchemeNormalization (fromNormalization)

def divLine (D : CartierDiv X) : LineBundle X :=
  ⟨associatedModule D, CartierAndWeilDivisors.associatedLine X D⟩

omit [AlgebraicGeometry.IsNoetherian X] in
lemma linearIso (D E : CartierDiv X) (h : divisorClass D = divisorClass E) :
    Nonempty (associatedModule D ≅ associatedModule E) := by
  have ht := congrArg (CartierPicard.classGroupIso X) h
  unfold divisorClass at ht
  rw [CartierPicard.classGroupIso_mk, CartierPicard.classGroupIso_mk] at ht
  exact Quotient.exact (s := lineBundleIso X) (a := divLine D) (b := divLine E)
    (congrArg Additive.toMul ht)

lemma mulPositive {p : X ⟶ Spec (.of k)} {hd : topologicalKrullDim X = 2}
    (A : SurfaceChow p hd) (D F : CartierDiv X) (n : ℕ) (hn : 0 < n)
    (h : 0 < intersectionPairingValue A (divisorClass D) (divisorClass F)) :
    0 < intersectionPairingValue A (divisorClass (n • D)) (divisorClass F) := by
  obtain ⟨_,b,hb⟩ := SurfacePairing.bilinear A
  let c := divisorClassHom (X := X)
  change 0 < intersectionPairingValue A (c (n • D)) (c F)
  rw [← hb,map_nsmul,map_nsmul,AddMonoidHom.nsmul_apply,nsmul_eq_mul,hb]
  exact mul_pos (by omega) h

/-- Nakai–Moishezon for smooth projective integral surfaces (SUR07). -/
theorem criterion : Specs.GeoVolumeTwo.SUR07.criterion.{u} := by
  intro k _ _ X _ _ p _ hp hd A D
  refine ⟨fun h => SurfacePairing.positive p hp A D (.inl h), ?_⟩
  rintro ⟨hs,hc⟩
  letI := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  obtain ⟨n,hn,I,E,hne,he,heq⟩ := SurfaceEffective.effectiveMultiple p hp A D hs hc
  have pos (F : CartierDiv X) (hf : 0 < intersectionPairingValue A (divisorClass D) (divisorClass F)) :
      0 < intersectionPairingValue A (divisorClass E) (divisorClass F) := by
    rw [heq]
    exact mulPositive A D F n hn hf
  let j := I.val.subschemeι
  let M := LineBundles.pullbackLineBundle j (divLine E)
  have hm : PositiveOnNormalizedComponents (j ≫ p) M := by
    intro C _ i _ hi
    have hdC := componentDim p hd I i hi
    obtain ⟨h,F,hF,_⟩ := SurfacePairing.restriction p hp A (i ≫ j) hdC
    obtain ⟨_,hN,_,hdeg⟩ := SurfacePairing.degrees p hp A (i ≫ j) hdC h F hF E
    let ν := fromNormalization C
    let e := ((Scheme.Modules.pullbackComp ν i).app M.val).symm ≪≫
      (modulePullback ν).mapIso ((Scheme.Modules.pullbackComp i j).app (associatedModule E))
    refine ⟨isLineOfIso e hN,?_⟩
    have ht := pos F (hc (i ≫ j) hdC h F hF)
    rw [hdeg, Category.assoc] at ht
    rw [Category.assoc]
    exact lt_of_lt_of_eq ht (congrArg (fun v : ℤ => v - _) (euler_congr (ν ≫ i ≫ j ≫ p) e.symm))
  have hj : IsEffectiveCartier j.ker := by rw [show j.ker = I.val from I.val.ker_subschemeι]; exact I.property
  have hr : RepresentsEffective ⟨j.ker,hj⟩ E := by
    rw [show (⟨j.ker,hj⟩ : EffectiveCartier X) = I from Subtype.ext I.val.ker_subschemeι]
    exact he
  obtain ⟨_,_,m,hm'⟩ := SurfaceGeneration.generation p hp hd j hj E hr M.property hm
  have hg := (hm' m le_rfl).2.2.2
  let L := linePower (divLine E) (m+1)
  have ha : IsAmple L := by
    apply ampleGenerated p hd L hg
    intro C i _ _ hdim
    obtain ⟨h,F,hF,_⟩ := SurfacePairing.restriction p hp A i hdim
    obtain ⟨_,_,hdeg,_⟩ := SurfacePairing.degrees p hp A i hdim h F hF ((m+1) • E)
    have ht := mulPositive A E F (m+1) (Nat.succ_pos _) (pos F (hc i hdim h F hF))
    rw [hdeg] at ht
    let e := (modulePullback i).mapIso (associatedNatMulIso E (m+1))
    exact lt_of_lt_of_eq ht (congrArg (fun v : ℤ => v - _) (euler_congr (i ≫ p) e.symm))
  have heA := (Ample.powers (divLine E) L (m+1) (Nat.succ_pos _) ⟨Iso.refl _⟩).mp ha
  obtain ⟨e⟩ := linearIso E (n • D) heq
  exact ⟨(divLine D).property,(Ample.powers (divLine D) (divLine E) n hn
    ⟨e ≪≫ (associatedNatMulIso D n).symm⟩).mp heA⟩

end GeoVolumeTwo.SUR07
