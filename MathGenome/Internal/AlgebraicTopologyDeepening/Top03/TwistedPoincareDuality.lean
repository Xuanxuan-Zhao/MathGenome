import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.TwistedPoincareDuality
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.CapCochain
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.CompactLocalDetection
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrdinaryCapDuality
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.TwistedFundamentalClass
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.TwoSequenceDescent
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.CapTransfer
/-! Descent of ordinary cap duality along the two orientation sheet sequences. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.LocalOrientation (Manifold IntegralCover Orientation supportedPair)
open Top03Specs.OrientationSheetExactSequences
open Top03Specs.CapTransfer (baseChains twistedChains twistedCochains CycleMaps)
open Top03Specs.CapCochain (regraded regrading regradedHomologyIso)
open Top03Specs.TwistedFundamentalClass (ordinaryClass)
open Top03Specs.TwistedFundamentalClass.Expected (fundamentalClassValue)
open Top03Specs.TwistedPoincareDuality (complementaryHomologyMap)
open Specs.Top03.TwoSequenceDescent (CohomologicallyBoundedBelow)

namespace Top03.TwistedPoincareDuality

universe u

-- The comparison lemma is stated in abelian groups. Forgetting the
-- ℤ-module structure is an equivalence and preserves short exactness.
private abbrev forgetModule := forget₂ (ModuleCat.{u} ℤ) Ab.{u}
private abbrev forgetCochain := (forgetModule.{u}).mapHomologicalComplex (ComplexShape.up ℤ)

private theorem boundedBelow_of_vanishing (C : Cochains.{u})
    (h : ∀ p < 0, IsZero (C.homology p)) :
    CohomologicallyBoundedBelow (forgetCochain.obj C) := by
  refine ⟨0, fun p hp => ?_⟩
  exact (forgetModule.map_isZero (h p hp)).of_iso ((C.sc p).mapHomologyIso forgetModule)

private theorem ordinaryAboveDimension {n : ℕ} {M : Type u} [TopologicalSpace M]
    [CompactSpace M] (A : Manifold n M) (j : ℤ) (hj : (n : ℤ) < j) :
    IsZero ((baseChains M).homology j) := by
  let P := supportedPair M (Set.univ : Set M)
  let : IsEmpty P.sub := ⟨fun x => x.property (Set.mem_univ _)⟩
  exact (Top03.CompactLocalDetection.aboveDimension n M A Set.univ isCompact_univ j hj).of_iso
    (P202.LocalOrientation.emptySubspaceHomologyIso ℤ P j)

private theorem ordinaryNegative {M : Type u} [TopologicalSpace M] (p : ℤ) (hp : p < 0) :
    IsZero ((dual (baseChains M)).homology p) :=
  ((P202.CohomologyPairs.negative ℤ ℤ).1 (TopCat.of M) p hp).2

private theorem twistedNegative {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
    (p : ℤ) (hp : p < 0) : IsZero ((twistedCochains A).homology p) := by
  open Top03Specs.LocalSingular in
  apply (extend_exactAt (cochainsNat (orientation A)) cochainEmbedding p ?_).isZero_homology
  intro k
  change (k : ℤ) ≠ p
  omega

private theorem mappedShortExact (S : ShortComplex Cochains.{u})
    (h : ∀ p : ℤ, (S.map (eval (ModuleCat.{u} ℤ) (ComplexShape.up ℤ) p)).ShortExact) :
    (S.map forgetCochain).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro p
  exact (h p).map_of_exact forgetModule

private theorem capMaps_quasiIso
    {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    {A : Manifold n M} {D : AbsoluteData A} {J : AbsoluteDuality D}
    {z : (twistedChains A).cycles (n : ℤ)} (K : CycleMaps D J (n : ℤ) z)
    (hhat : QuasiIso K.Fhat) : QuasiIso K.F ∧ QuasiIso K.G := by
  let R := regrading.{u} (n : ℤ)
  let firstSource := dualFirst D.maps J.pairingIso
  let firstTarget := D.maps.first.map R
  let secondSource := dualSecond D.maps J.pairingIso
  let secondTarget := D.maps.second.map R
  have h₁ := mappedShortExact firstSource J.firstExact
  have h₂ := mappedShortExact firstTarget
    (Top03.CapCochain.regrading_shortExact n D.maps.first (fun p =>
      (D.split p).1.some.shortExact))
  have h₃ := mappedShortExact secondSource J.secondExact
  have h₄ := mappedShortExact secondTarget
    (Top03.CapCochain.regrading_shortExact n D.maps.second (fun p =>
      (D.split p).2.some.shortExact))
  let U := forgetCochain.{u}
  have mapComm {B C E : Cochains.{u}} {f : B ⟶ C} {g : C ⟶ E}
      {C' : Cochains.{u}} {f' : B ⟶ C'} {g' : C' ⟶ E} (h : f ≫ g = f' ≫ g') :
      U.map f ≫ U.map g = U.map f' ≫ U.map g' := by
    rw [← U.map_comp, ← U.map_comp, h]
  obtain ⟨hF, hG⟩ := Top03.TwoSequenceDescent.twoSequenceDescent
    (U.map K.F) (U.map K.G) (U.map K.Fhat)
    (U.map firstSource.f) (U.map firstSource.g) (U.map firstTarget.f) (U.map firstTarget.g)
    (U.map secondSource.f) (U.map secondSource.g) (U.map secondTarget.f) (U.map secondTarget.g)
    (firstSource.map U).zero (firstTarget.map U).zero
    (secondSource.map U).zero (secondTarget.map U).zero
    h₁ h₂ h₃ h₄
    (mapComm K.first_left) (mapComm K.first_right.symm)
    (mapComm K.second_left) (mapComm K.second_right.symm)
    ((quasiIso_map_iff_of_preservesHomology K.Fhat forgetModule).2 hhat)
    (boundedBelow_of_vanishing _ ordinaryNegative)
    (boundedBelow_of_vanishing _ (twistedNegative A))
    (boundedBelow_of_vanishing _ (fun p hp =>
      (Top03.TwistedFundamentalClass.aboveDimension A (n-p) (by omega)).of_iso
        (regradedHomologyIso n (twistedChains A) p)))
    (boundedBelow_of_vanishing _ (fun p hp =>
      (ordinaryAboveDimension A (n-p) (by omega)).of_iso (regradedHomologyIso n (baseChains M) p)))
  exact ⟨(quasiIso_map_iff_of_preservesHomology K.F forgetModule).1 hF,
    (quasiIso_map_iff_of_preservesHomology K.G forgetModule).1 hG⟩

private theorem realizesCap {C : Cochains.{u}} {D E : Chains.{u}}
    {q : ℤ} {z : D.cycles q} (f : C ⟶ regraded q E)
    (S : P202.CapProducts.CapSystem C D E) (p : ℕ)
    (hf : ∀ a, f.f (p : ℤ) a = S.op p q (q-p) rfl a (D.iCycles q z))
    (a : C.cycles (p : ℤ)) :
    complementaryHomologyMap f (p : ℤ) (C.homologyπ (p : ℤ) a) =
      S.homologyOp p q (C.homologyπ (p : ℤ) a) (D.homologyπ q z) := by
  let v := cyclesMap f (p : ℤ) a
  obtain ⟨b, hb, hclass⟩ := Top03.CapCochain.regradedHomologyIso_represents q E (p : ℤ) v
  have hchain : (regraded q E).iCycles (p : ℤ) v =
      f.f (p : ℤ) (C.iCycles (p : ℤ) a) :=
    congrArg (fun g => g a) (cyclesMap_i f (p : ℤ))
  have hb' : b = S.cycleOp p q a z := by
    apply P202.CapProducts.cycles_injective
    rw [S.cycleOp_i, hb, hchain, hf]
  have hπ : homologyMap f (p : ℤ) (C.homologyπ (p : ℤ) a) =
      (regraded q E).homologyπ (p : ℤ) v :=
    congrArg (fun g => g a) (homologyπ_naturality f (p : ℤ))
  rw [complementaryHomologyMap, ModuleCat.comp_apply, hπ, hclass, hb', S.homologyOp_rep]

private theorem capMap_independent {C : Cochains.{u}} {D E : Chains.{u}}
    {q : ℤ} {z z' : D.cycles q} (hz : D.homologyπ q z = D.homologyπ q z')
    (f f' : C ⟶ regraded q E) (S : P202.CapProducts.CapSystem C D E)
    (hf : ∀ (p : ℕ) a, f.f (p : ℤ) a = S.op p q (q-p) rfl a (D.iCycles q z))
    (hf' : ∀ (p : ℕ) a, f'.f (p : ℤ) a = S.op p q (q-p) rfl a (D.iCycles q z'))
    (hC : ∀ p < 0, IsZero (C.homology p)) (p : ℤ) :
    complementaryHomologyMap f p = complementaryHomologyMap f' p := by
  cases p with
  | negSucc k => exact (hC _ (Int.negSucc_lt_zero k)).eq_of_src _ _
  | ofNat k =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ :=
      (ModuleCat.epi_iff_surjective (C.homologyπ (k : ℤ))).1 inferInstance x
    change complementaryHomologyMap f (k : ℤ) (C.homologyπ (k : ℤ) a) =
      complementaryHomologyMap f' (k : ℤ) (C.homologyπ (k : ℤ) a)
    rw [realizesCap f S k (hf k), realizesCap f' S k (hf' k), hz]

private theorem coverCap_quasiIso
    {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    {A : Manifold n M} {D : AbsoluteData A} {J : AbsoluteDuality D}
    {A' : Manifold n (IntegralCover A)} (o : Orientation ℤ A')
    (hA' : A'.atlas = Top03Specs.OrientedCoverManifold.liftedAtlas A)
    (ho : Top03Specs.OrientedCoverManifold.LiftsGenerator A D.projectionContinuous o.val)
    {z : (twistedChains A).cycles (n : ℤ)}
    (hz : (twistedChains A).homologyπ (n : ℤ) z = fundamentalClassValue D o)
    (K : CycleMaps D J (n : ℤ) z) : QuasiIso K.Fhat := by
  obtain ⟨hvalues, _, hcover, _⟩ := Top03.TwistedFundamentalClass.fundamental D o hA' ho
  let : CompactSpace (IntegralCover A) := Top03.OrientedCoverManifold.compact A
  rw [K.Fhat_eq]
  apply Top03.OrdinaryCapDuality.capCochainMap_quasiIso n _ A' o isCompact_univ
  intro x hx
  have hπ : (Top03Specs.CapTransfer.coverChains A).homologyπ (n : ℤ)
      (cyclesMap D.maps.i (n : ℤ) z) = ordinaryClass (A := A) o := by
    calc
      _ = homologyMap D.maps.i (n : ℤ) ((twistedChains A).homologyπ (n : ℤ) z) :=
        congrArg (fun g => g z) (homologyπ_naturality D.maps.i (n : ℤ)).symm
      _ = ordinaryClass (A := A) o := by
        rw [hz]
        exact hcover
  rw [hπ]
  exact hvalues ⟨x, hx⟩

theorem capDuality_conditional
    (cycleMaps : Top03Specs.CapTransfer.Expected.cycleMaps.{u})
    (descends : Top03Specs.CapTransfer.Expected.descends.{u}) :
    Top03Specs.TwistedPoincareDuality.Expected.capDuality.{u} := by
  intro n M _ _ _ A D J A' o hA' ho
  obtain ⟨z, hz⟩ :=
    (ModuleCat.epi_iff_surjective ((twistedChains A).homologyπ (n : ℤ))).1
      inferInstance (fundamentalClassValue D o)
  obtain ⟨K⟩ := cycleMaps D J (n : ℤ) z
  obtain ⟨hF, hG⟩ := capMaps_quasiIso K (coverCap_quasiIso o hA' ho hz K)
  refine ⟨complementaryHomologyMap K.F, complementaryHomologyMap K.G,
    fun p => ⟨?_, ?_⟩, ⟨z, hz⟩, ?_⟩
  · unfold complementaryHomologyMap
    infer_instance
  · unfold complementaryHomologyMap
    infer_instance
  · intro z' hz'
    refine ⟨cycleMaps D J (n : ℤ) z', fun K' p => ?_⟩
    obtain ⟨_, _, ⟨S, hS⟩, ⟨T, hT⟩⟩ := descends D J
    have ordinaryComponent_eq {w : (twistedChains A).cycles (n : ℤ)}
        (L : CycleMaps D J (n : ℤ) w) (k : ℕ) (a : (dual (baseChains M)).X (k : ℤ)) :
        L.F.f (k : ℤ) a = S.op k (n : ℤ) (n-(k : ℤ)) rfl a ((twistedChains A).iCycles (n : ℤ) w) := by
      rw [L.F_components, hS]
      rfl
    have twistedComponent_eq {w : (twistedChains A).cycles (n : ℤ)}
        (L : CycleMaps D J (n : ℤ) w) (k : ℕ) (a : (twistedCochains A).X (k : ℤ)) :
        L.G.f (k : ℤ) a = T.op k (n : ℤ) (n-(k : ℤ)) rfl a ((twistedChains A).iCycles (n : ℤ) w) := by
      rw [L.G_components, hT]
      rfl
    exact ⟨capMap_independent (hz'.trans hz.symm) K'.F K.F S
        (ordinaryComponent_eq K') (ordinaryComponent_eq K) ordinaryNegative p,
      capMap_independent (hz'.trans hz.symm) K'.G K.G T
        (twistedComponent_eq K') (twistedComponent_eq K) (twistedNegative A) p⟩

theorem existsCapDuality_conditional
    (cycleMaps : Top03Specs.CapTransfer.Expected.cycleMaps.{u})
    (descends : Top03Specs.CapTransfer.Expected.descends.{u}) :
    Top03Specs.TwistedPoincareDuality.Expected.existsCapDuality.{u} := by
  intro n M _ _ _ A
  obtain ⟨D, A', hA', o, ho⟩ := Top03.TwistedFundamentalClass.dataExist A
  obtain ⟨J⟩ := Top03.OrientationSheetExactSequences.absoluteDuality D
  exact ⟨D, J, A', o, hA', ho,
    capDuality_conditional cycleMaps descends D J o hA' ho⟩

end Top03.TwistedPoincareDuality

universe v8_closure_f2af950e33e9f3a8_u0
theorem _root_.«Top03».«TwistedPoincareDuality».«capDuality» : _root_.«Top03Specs».«TwistedPoincareDuality».«Expected».«capDuality».{v8_closure_f2af950e33e9f3a8_u0} :=
  @_root_.«Top03».«TwistedPoincareDuality».«capDuality_conditional».{v8_closure_f2af950e33e9f3a8_u0} (@_root_.«Top03».«CapTransfer».«cycleMaps».{v8_closure_f2af950e33e9f3a8_u0}) (@_root_.«Top03».«CapTransfer».«descends».{v8_closure_f2af950e33e9f3a8_u0})
theorem _root_.«Top03».«TwistedPoincareDuality».«existsCapDuality» : _root_.«Top03Specs».«TwistedPoincareDuality».«Expected».«existsCapDuality».{v8_closure_f2af950e33e9f3a8_u0} :=
  @_root_.«Top03».«TwistedPoincareDuality».«existsCapDuality_conditional».{v8_closure_f2af950e33e9f3a8_u0} (@_root_.«Top03».«CapTransfer».«cycleMaps».{v8_closure_f2af950e33e9f3a8_u0}) (@_root_.«Top03».«CapTransfer».«descends».{v8_closure_f2af950e33e9f3a8_u0})
