import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.D03CWSpin
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.D03TopologicalSpin
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.FrameTransport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CWEquiv
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ModelObstruction
set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Geo0702.Spin.CWSpin

open CategoryTheory Opposite Set TopologicalSpace
open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData
open P202Specs.SmallChainHomology (OpenCover)
open P202Specs.CohomologyPairs (ordinaryCohomologyFunctor)
open Geo0702.Augmentation.Spec (GoodCover)
open Geo0702.CoverComplex.Spec (AbsolutePair intersection Subordinate)
open Geo0702.DoubleObstruction.Spec
open Geo0702.Spin.Nerve (nerve)
open Geo0702.SpinStructureData (SpinCover)
open Specs.Geo0702.Spin.CWSpin
open Specs.Geo0702.Spin.TopologicalSpin
open Specs.Geo0702.Spin.SignBundles (H1)
open Specs.Geo0702.Spin.Twisting (liftClass)
open Specs.Geo0702.Spin.StiefelWhitney (w)

local notation "pb" => Geo0702.Cohomology.Spec.pullback (ZMod 2)
local notation "coverHom" => Geo0702.SpinStructureData.SpinCover.hom

open private spinTopologicalGroup from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover
open private flattenPullback isoTrans from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.FrameTransport
open private intersectionContractible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CWEquiv

universe u v v'

private theorem cohomology_leftInverse {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
    (f : C(M, X)) (h : C(X, M)) (hh : (h.comp f).Homotopic (ContinuousMap.id M))
    (k : ℤ) :
    Function.LeftInverse (pb (TopCat.ofHom f) k) (pb (TopCat.ofHom h) k) := by
  let T := ordinaryCohomologyFunctor (ZMod 2) (ZMod 2) k
  let F := TopCat.ofHom f
  let H := TopCat.ofHom h
  have e := (P202.CohomologyPairs.homotopy_invariant (ZMod 2) (ZMod 2)).1
    (show TopCat.Homotopy (F ≫ H) (𝟙 (TopCat.of M)) from Classical.choice hh) k
  change T.map (F ≫ H).op = T.map (𝟙 (TopCat.of M)).op at e
  rw [op_comp, T.map_comp, op_id, T.map_id] at e
  intro x
  exact congrArg (fun k : T.obj (op (TopCat.of M)) ⟶ T.obj (op (TopCat.of M)) => k x) e

private theorem goodRefinement {n : ℕ} {M X : Type u} [TopologicalSpace M]
    [TopologicalSpace X] (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    {ι : Type u} [LinearOrder ι] (V : OpenCover (TopCat.of X) ι) (f : C(M, X)) :
    ∃ (α : Type u) (ord : LinearOrder α) (W : OpenCover (TopCat.of M) α),
      letI := ord
      GoodCover W ∧ ∃ r : α → ι, ∀ i, MapsTo f (W.sets i) (V.sets (r i)) := by
  classical
  let O (i : ι) := f ⁻¹' V.sets i
  have hO : (⋃ i, O i) = univ := iUnion_eq_univ_iff.mpr (fun x => V.covers (f x))
  obtain ⟨C, α, p, U, σ, _, _, hcount, hcov, _, hconv, _, href, _, _, hconn, _, _⟩ :=
    Geo0702.exists_goodCover S g O (fun i => (V.isOpen i).preimage f.continuous) hO
  letI := hcount
  obtain ⟨e⟩ := nonempty_embedding_nat α
  let ord := LinearOrder.lift' e e.injective
  letI := ord
  let W : OpenCover (TopCat.of M) α :=
    ⟨U, fun i => (hconv i).1, iUnion_eq_univ_iff.mp hcov⟩
  choose r hr using href
  refine ⟨α, ord, W, ?_, r, hr⟩
  intro k t hnonempty
  let s : Finset α := Finset.univ.image t
  have hs : t 0 ∈ s := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have he : intersection (P := AbsolutePair (TopCat.of M)) W t = ⋂ j ∈ s, U j := by
    ext x
    change (x ∈ ⋂ j, U (t j)) ↔ _
    simp only [mem_iInter, s, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h j ⟨l, hl⟩ => hl ▸ h l, fun h l => h (t l) ⟨l, rfl⟩⟩
  rw [he] at hnonempty ⊢
  exact intersectionContractible (hconn s (t 0) hs) hnonempty

section Equivariance

variable {n : ℕ} {M X P W I : Type u}
  [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace W]
  [MetrizableSpace M] [LocallyPathConnectedSpace M] [LinearOrder I]
  {C : SpinCover n} {D : CentralDoubleCover (coverHom C : Spin.{u} n →* Specs.Geo0702.Spin.TopologicalSpin.SO.{u} n)}
  {i : Signs.{u} →* Spin.{u} n}
  {B : PrincipalBundle (Specs.Geo0702.Spin.TopologicalSpin.SO.{u} n) M P}

private theorem pullbackEquivariant (hi : IsSignInclusion D i)
    (U : OpenCover (TopCat.of M) I) (hU : GoodCover U) (f : C(X, M))
    (a : MulAction (Multiplicative (H1 M)) (MarkedIsoClass (coverHom C) B))
    (b : MulAction (Multiplicative (H1 X))
      (MarkedIsoClass (coverHom C) (pullback B f f.continuous)))
    (ha : ActsByTwisting i a) (hb : ActsByTwisting i b) (k : H1 M) (x : MarkedIsoClass (coverHom C) B) :
    let F := MarkedIsoClass.pullback (κ := (coverHom C)) (P₀ := B) f f.continuous
    F (a.smul (Multiplicative.ofAdd k) x) =
      b.smul (Multiplicative.ofAdd (pb (TopCat.ofHom f) 1 k)) (F x) := by
  let F := MarkedIsoClass.pullback (κ := (coverHom C)) (P₀ := B) f f.continuous
  change F (a.smul (Multiplicative.ofAdd k) x) = _
  have hn (x y : MarkedIsoClass (coverHom C) B) (e : a.smul (Multiplicative.ofAdd k) x = y) :
      b.smul (Multiplicative.ofAdd (pb (TopCat.ofHom f) 1 k)) (F x) = F y := by
    induction x using Quot.ind with
    | _ A =>
      induction y using Quot.ind with
      | _ A' =>
        letI := A.topology
        letI := A'.topology
        exact TopologicalSpin.pullbackNaturality D i hi U hU f a b ha hb k A.lift A'.lift e
  exact (hn x _ rfl).symm

private theorem markingEquivariant (hi : IsSignInclusion D i)
    (U : OpenCover (TopCat.of M) I) (hU : GoodCover U)
    {B' : PrincipalBundle (Specs.Geo0702.Spin.TopologicalSpin.SO.{u} n) M W} (j : PrincipalIso B B')
    (a : MulAction (Multiplicative (H1 M)) (MarkedIsoClass (coverHom C) B))
    (b : MulAction (Multiplicative (H1 M)) (MarkedIsoClass (coverHom C) B'))
    (ha : ActsByTwisting i a) (hb : ActsByTwisting i b)
    (k : Multiplicative (H1 M)) (x : MarkedIsoClass (coverHom C) B) :
    let F := MarkedIsoClass.changeMarking (κ := (coverHom C)) j
    F (a.smul k x) = b.smul k (F x) := by
  let F := MarkedIsoClass.changeMarking (κ := (coverHom C)) j
  change F (a.smul k x) = _
  have hn (x y : MarkedIsoClass (coverHom C) B) (e : a.smul k x = y) :
      b.smul k (F x) = F y := by
    induction x using Quot.ind with
    | _ A =>
      induction y using Quot.ind with
      | _ A' =>
        letI := A.topology
        letI := A'.topology
        exact TopologicalSpin.markingNaturality D i hi U hU j a b ha hb k A.lift A'.lift e
  exact (hn x _ rfl).symm

end Equivariance

private theorem equivariant_bijective {G H : Type v} {A B : Type v'} [Group G] [Group H]
    (a : MulAction G A) (b : MulAction H B) (e : G → H) (F : A → B) (back : B → A)
    (he : Function.Bijective e) (he1 : e 1 = 1)
    (ha : ∀ x y, ∃! k, a.smul k x = y) (hb : ∀ x y, ∃! k, b.smul k x = y)
    (hF : ∀ k x, F (a.smul k x) = b.smul (e k) (F x)) :
    Function.Bijective F := by
  letI := a
  letI := b
  constructor
  · intro x y hxy
    obtain ⟨k, hk, _⟩ := ha x y
    have h₁ : b.smul (e k) (F x) = F x := (hF k x).symm.trans ((congrArg F hk).trans hxy.symm)
    have h₂ : b.smul (e 1) (F x) = F x := by rw [he1]; exact one_smul H (F x)
    have hk₁ : k = 1 := he.1 ((hb (F x) (F x)).unique h₁ h₂)
    rw [hk₁] at hk
    exact (one_smul G x).symm.trans hk
  · intro y
    obtain ⟨l, hl, _⟩ := hb (F (back y)) y
    obtain ⟨k, rfl⟩ := he.2 l
    exact ⟨a.smul k (back y), (hF k (back y)).trans hl⟩

/-- The marked spin classification of the manifold and its nerve, conditional
on the obstruction calculation for the CW model. -/
theorem classification_conditional
    (modelObstruction : Specs.Geo0702.Spin.ModelObstruction.ModelObstruction.{u}) :
    Classification.{u} := by
  classical
  intro m M _ S g
  dsimp only
  letI := (tangentRealization S).space.topology
  letI := S.topologicalManifold.hausdorff
  letI := S.topologicalManifold.secondCountable
  letI := SmoothManifolds.TopologicalManifold.regularSpace S.topologicalManifold
  letI : MetrizableSpace M := inferInstance
  letI := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  intro o B L J F C ι _ U
  let X := (nerve U.sets).Realization
  intro f h hf hh
  letI := F.topology
  let P := F.bundle.toPrincipalBundle
  let P' := pullback P h h.continuous
  let P'' := pullback P' f f.continuous
  let cM := w B.val 2 (by decide) C.rank
  let cX := pb (TopCat.ofHom h) 2 cM
  obtain ⟨D, i, hi, _, _⟩ := TopologicalSpin.spinDoubleCover.{u} C
  letI := spinTopologicalGroup C.rank
  letI : IsTopologicalGroup (Spin.{u} (m + 1)) :=
    inferInstanceAs (IsTopologicalGroup (ULift (Geo0702.CliffordSpec.SpinGroup (m + 1))))
  obtain ⟨V, hmet, hpath, A, hstar, hV, _, _, hw, hobsX, _⟩ :=
    modelObstruction S g o B F C.rank C.identification C.standardFrame D U f h hf hh
  letI := hmet
  letI := hpath
  have hobsX' : IsObstruction D P' V cX := by
    change IsObstruction D P' V (pb (TopCat.ofHom h) 2 (w B.val 2 (by decide) C.rank))
    rw [← hw]
    exact hobsX
  obtain ⟨α, ord, W, hW, r, hr⟩ := goodRefinement S g V f
  letI := ord
  obtain ⟨j₀, _, _⟩ := FrameTransport.frameAndTangentTransport g o F f h hf
  let j : PrincipalIso P'' P := isoTrans (flattenPullback P f h) j₀
  let φ : Subordinate (P := AbsolutePair (TopCat.of M)) (Q := AbsolutePair (TopCat.of X)) W V :=
    ⟨⟨TopCat.ofHom f, fun _ hx => hx⟩, r, hr⟩
  obtain ⟨c, hc, _⟩ := DoubleObstruction.obstruction D P'' W hW
  obtain ⟨c', hc', _⟩ := TopologicalSpin.existence C D P W hW
  have hcc : c = c' := DoubleObstruction.isoInvariant D j W hW c c' hc hc'.1
  have hmc : cM = c := by
    have hn := DoubleObstruction.naturality D P' hW hV φ cX c hobsX' hc
    exact (cohomology_leftInverse f h hf 2 cM).symm.trans hn
  have hmc' : cM = c' := hmc.trans hcc
  obtain ⟨d, hd, _⟩ := TopologicalSpin.existence C D P' V hV
  have hxd : cX = d := by
    obtain ⟨d', hd', hu⟩ := DoubleObstruction.obstruction D P' V hV
    exact (hu cX hobsX').trans (hu d hd.1).symm
  have hzero : cM = 0 ↔ cX = 0 := by
    exact ⟨fun e => by simp [cX, e], fun e => by
      have htwo := cohomology_leftInverse f h hf 2 cM
      change pb (TopCat.ofHom f) 2 cX = cM at htwo
      simpa [e] using htwo.symm⟩
  have hfh := cohomology_leftInverse h f hh 1
  have hhf := cohomology_leftInverse f h hf 1
  obtain ⟨a, ha, hau⟩ := TopologicalSpin.torsor C D i hi P W hW
  obtain ⟨b, hb, hbu⟩ := TopologicalSpin.torsor C D i hi P' V hV
  obtain ⟨a', ha', _⟩ := TopologicalSpin.torsor C D i hi P'' W hW
  let H := MarkedIsoClass.pullback (κ := (coverHom C)) (P₀ := P) h h.continuous
  let F' := MarkedIsoClass.pullback (κ := (coverHom C)) (P₀ := P') f f.continuous
  let G (j : PrincipalIso P'' P) := MarkedIsoClass.changeMarking (κ := (coverHom C)) j ∘ F'
  have hH := pullbackEquivariant hi W hW h a b ha hb
  have hG (j : PrincipalIso P'' P) (k : H1 X) (x : MarkedIsoClass (coverHom C) P') :
      G j (b.smul (Multiplicative.ofAdd k) x) =
        a.smul (Multiplicative.ofAdd (pb (TopCat.ofHom f) 1 k)) (G j x) := by
    change MarkedIsoClass.changeMarking j (F' (b.smul (Multiplicative.ofAdd k) x)) = _
    have eq := pullbackEquivariant hi V hV f b a' hb ha' k x
    exact (congrArg (MarkedIsoClass.changeMarking (κ := (coverHom C)) j) eq).trans
      (markingEquivariant hi W hW j a' a ha' ha _ (F' x))
  let eH (k : Multiplicative (H1 M)) : Multiplicative (H1 X) :=
    Multiplicative.ofAdd (pb (TopCat.ofHom h) 1 (Multiplicative.toAdd k))
  let eG (k : Multiplicative (H1 X)) : Multiplicative (H1 M) :=
    Multiplicative.ofAdd (pb (TopCat.ofHom f) 1 (Multiplicative.toAdd k))
  have eHG : Function.LeftInverse eG eH := fun k => congrArg Multiplicative.ofAdd (hhf k.toAdd)
  have eGH : Function.LeftInverse eH eG := fun k => congrArg Multiplicative.ofAdd (hfh k.toAdd)
  have hhBij : Function.Bijective H :=
    equivariant_bijective a b eH H (G j) ⟨eHG.injective, eGH.surjective⟩
      (map_zero (pb (TopCat.ofHom h) 1)) hau hbu (fun k x => hH k.toAdd x)
  have hfBij (j : PrincipalIso P'' P) : Function.Bijective (G j) :=
    equivariant_bijective b a eG (G j) H ⟨eGH.injective, eHG.surjective⟩
      (map_zero (pb (TopCat.ofHom f) 1)) hbu hau (fun k x => hG j k.toAdd x)
  have hobsM : IsObstruction D P W cM := hmc'.symm ▸ hc'.1
  refine ⟨D, i, V, hmet, hpath, α, ord, W, hi, hstar, hV, hW, hobsM, hobsX',
    ?_, ?_, hzero, hfh, hhf, ⟨j⟩, a, b, H, ha, hb, hau, hbu, hhBij, ?_, hH, ?_⟩
  · exact hc'.2.symm.trans ⟨hmc'.trans, hmc'.symm.trans⟩
  · exact hd.2.symm.trans ⟨hxd.trans, hxd.symm.trans⟩
  · intros
    rfl
  · intro j
    exact ⟨G j, hfBij j, fun _ => rfl, hG j⟩

end Geo0702.Spin.CWSpin

universe v8_closure_06464af3fd062b5d_u0
theorem _root_.«Geo0702».«Spin».«CWSpin».«classification» : _root_.«Specs».«Geo0702».«Spin».«CWSpin».«Classification».{v8_closure_06464af3fd062b5d_u0} :=
  @_root_.«Geo0702».«Spin».«CWSpin».«classification_conditional».{v8_closure_06464af3fd062b5d_u0} (@_root_.«Geo0702».«Spin».«ModelObstruction».«modelObstruction».{v8_closure_06464af3fd062b5d_u0})
