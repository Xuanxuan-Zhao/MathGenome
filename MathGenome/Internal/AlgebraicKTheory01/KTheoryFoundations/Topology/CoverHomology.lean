import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.CoverHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Covers
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.FilteredChainComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.IntegralSkeletalLayers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.SingularChains P202Specs.Topology
open P103.BalancedTensor
open scoped MonoidAlgebra Simplicial
open Opposite

namespace KTheoryFoundations.CoverHomology

open CoverHomologySpec
universe u v w t

abbrev liftedPair := @CoverHomologySpec.liftedPair
abbrev IsRegular := @CoverHomologySpec.IsRegular
abbrev singularChains := @CoverHomologySpec.singularChains
abbrev stageChains := @CoverHomologySpec.stageChains
abbrev stageMap := @CoverHomologySpec.stageMap
abbrev stageToTotalMap := @CoverHomologySpec.stageToTotalMap
abbrev cellularSequence := @CoverHomologySpec.cellularSequence
abbrev cellularChains := @CoverHomologySpec.cellularChains
abbrev cellularBoundary := @CoverHomologySpec.cellularBoundary
abbrev regularTensor (R : Type w) [Ring R] : ModuleCat.{v} R ⥤ ModuleCat.{max v w} R :=
  CoverHomologySpec.regularTensor R
abbrev trivialRight := @CoverHomologySpec.trivialRight
abbrev rightTensor (R : Type w) [Ring R] (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    ModuleCat.{v} R ⥤ ModuleCat.{max u v} ℤ :=
  CoverHomologySpec.rightTensor R M
abbrev localSingularChains := @CoverHomologySpec.localSingularChains
abbrev localSingularHomology := @CoverHomologySpec.localSingularHomology
abbrev localCellularChains := @CoverHomologySpec.localCellularChains
abbrev localCellularChainsInt := @CoverHomologySpec.localCellularChainsInt

private def integralScalarsIso {Q : Type w} [Group Q] {V : ModuleCat.{v} ℤ}
    (a : Q →* End V) :
    (ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])).obj (representedModule a) ≅ V := by
  let e : (ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])).obj
      (representedModule a) ≃+ V :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact e.toIntLinearEquiv.toModuleIso

@[simp] private lemma integralScalarsIso_apply {Q : Type w} [Group Q] {V : ModuleCat.{v} ℤ}
    (a : Q →* End V) (x : representedModule a) : (integralScalarsIso a).hom x = x := rfl

theorem integralCoverComparison : IntegralCoverComparison.{u,v,w} := by
  intro Y E p Q _ a A
  let ρ := (Functor.mapEnd (liftedPair p A) integralRelativeFunctor).comp (liftedPairAction p a A)
  let e : ((ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])).mapHomologicalComplex
      (ComplexShape.down ℤ)).obj (singularChains p a A) ≅ ordinary ℤ ℤ (liftedPair p A) :=
    Hom.isoOfComponents (fun i => integralScalarsIso (degreeAction ρ i)) (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)
  refine ⟨e, ?_⟩
  intro i q x
  change (integralScalarsIso (degreeAction ρ i)).hom _ =
    (integralRelativeFunctor.map ((liftedPairAction p a A q).asHom)).f i
      ((integralScalarsIso (degreeAction ρ i)).hom x)
  change (MonoidAlgebra.of ℤ Q q • x : representedModule (degreeAction ρ i)) =
    ((degreeAction ρ i) q).asHom x
  exact represented_smul_group (degreeAction ρ i) q x

private def regularUnit {R : Type w} [Ring R] (N : ModuleCat.{v} R) :
    regularTensorObj R N ≅ (ModuleCat.uliftFunctor.{w,v} R).obj N := by
  letI : Module R (Tensor R R N) := P103.BalancedTensor.leftModule
  let e : Tensor R R N ≃ₗ[R] N :=
    { P103.BalancedTensor.leftUnit with
      map_smul' := fun r x => leftUnit_leftScale r x }
  exact (e.trans ULift.moduleEquiv.symm).toModuleIso

theorem regularComparison : RegularComparison.{v,w} := by
  intro Q _ ι c K
  let e : ((regularTensor ℤ[Q]).mapHomologicalComplex c).obj K ≅
      ((ModuleCat.uliftFunctor.{w,v} ℤ[Q]).mapHomologicalComplex c).obj K :=
    Hom.isoOfComponents (fun i => regularUnit (K.X i)) (by
      intro i j _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact ULift.ext (leftUnit_natural (K.d i j).hom z).symm)
  exact ⟨e, fun _ _ _ => rfl⟩

open Convexity in
private def simplexHomeomorph (n : ℕ) :
    StdSimplex ℝ (Fin (n+1)) ≃ₜ (stdSimplex ℝ (Fin (n+1))) :=
  ((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).toHomeomorph).trans
    (Homeomorph.setCongr (by
      rw [StdSimplex.range_toFun_comp_weights]
      ext a
      simp [stdSimplex]))

open Convexity in
private lemma simplexLocallyPathConnected (n : ℕ) :
    LocallyPathConnectedSpace (StdSimplex ℝ (Fin (n+1))) := by
  letI : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n+1))) :=
    (convex_stdSimplex ℝ _).locallyPathConnectedSpace
  exact (simplexHomeomorph n).symm.isQuotientMap.locallyPathConnectedSpace

open Convexity in
private lemma simplexSimplyConnected (n : ℕ) :
    SimplyConnectedSpace (StdSimplex ℝ (Fin (n+1))) := by
  letI : ContractibleSpace (StdSimplex ℝ (Fin (n+1))) :=
    (simplexHomeomorph n).contractibleSpace_iff.mpr
      ((convex_stdSimplex ℝ _).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩)
  infer_instance

open Convexity in
theorem simplexLifts : SimplexLifts.{u,v,w} := by
  intro Y E p Q _ a h n
  letI := simplexLocallyPathConnected n
  letI := simplexSimplyConnected n
  have hp := P202.Topology.covering_to_library h.1
  let z : StdSimplex ℝ (Fin (n + 1)) := StdSimplex.single 0
  constructor
  · intro s
    let f := simplexEquiv Y n s
    obtain ⟨x, hx⟩ := h.1.1 (f z)
    obtain ⟨L, hL, _⟩ := hp.existsUnique_continuousMap_lifts f z x hx
    refine ⟨(simplexEquiv E n).symm L, (simplexEquiv Y n).injective ?_⟩
    change (simplexEquiv Y n) ((simplexEquiv Y n).symm
      (p.comp ((simplexEquiv E n) ((simplexEquiv E n).symm L)))) = f
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact DFunLike.coe_injective hL.2
  · intro s t hst
    let S := simplexEquiv E n s
    let T := simplexEquiv E n t
    have heq : p.comp S = p.comp T := (simplexEquiv Y n).symm.injective hst
    let x : Fiber p (p (S z)) := ⟨S z, rfl⟩
    let y : Fiber p (p (S z)) :=
      ⟨T z, (congrArg (fun k : C(_, Y) => k z) heq).symm⟩
    obtain ⟨q, hq, huniq⟩ := h.2 _ x y
    refine ⟨q, ?_, ?_⟩
    · let qmap : C(E, E) := ⟨(a q).val, (a q).val.continuous⟩
      have hqz : qmap (S z) = T z := congrArg Subtype.val hq
      have hproj : p ∘ qmap.comp S = p.comp T := by
        funext b
        exact (deck_projection p (a q) (S b)).trans
          (congrArg (fun k : C(_, Y) => k b) heq)
      obtain ⟨L, _, hL⟩ := hp.existsUnique_continuousMap_lifts (p.comp T) z (T z) rfl
      exact (hL T ⟨rfl, rfl⟩).trans (hL (qmap.comp S) ⟨hqz, hproj⟩).symm
    · intro r hr
      apply huniq r
      apply Subtype.ext
      exact (congrArg (fun k : C(_, E) => k z) hr).symm


section RelativeCoordinates

open P202.RelativeSingularChains

private def relativeCoordinates (P : Pair.{v}) (n : ℕ) :
    (ordinary ℤ ℤ P).X (n : ℤ) ≃ₗ[ℤ] (Outside P n →₀ ℤ) :=
  (ordinaryDegreeIso ℤ ℤ P n).toLinearEquiv.trans
    ((quotient_coordinates ℤ ℤ P n).choose)

private lemma relativeCoordinates_class (P : Pair.{v}) (n : ℕ) (s : Simplex P.space n) :
    relativeCoordinates P n (simplexClass P n s) =
      outsideProjection ℤ ℤ P n (Finsupp.single s 1) := by
  let c : Chains ℤ P.space n := Finsupp.single s 1
  let e := ordinaryNonnegativeIso ℤ ℤ P.space n
  have h := congrArg (fun f => f (e.inv c)) (ordinary_degree ℤ ℤ P n)
  change (ordinaryDegreeIso ℤ ℤ P n).hom (simplexClass P n s) =
    (projection (chainFunctor ℤ ℤ) P).f n (e.hom (e.inv c)) at h
  dsimp only [relativeCoordinates, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
  have he : e.hom (e.inv c) = c := e.toLinearEquiv.apply_symm_apply c
  rw [h, he]
  exact (quotient_coordinates ℤ ℤ P n).choose_spec c

private lemma relativeCoordinates_outside (P : Pair.{v}) (n : ℕ) (s : Outside P n) :
    relativeCoordinates P n (simplexClass P n s.val) = Finsupp.single s 1 := by
  rw [relativeCoordinates_class]
  classical
  ext t
  change (Finsupp.single s.val (1 : ℤ)) t.val = (Finsupp.single s 1) t
  simp [Finsupp.single_apply, Subtype.ext_iff]

private lemma simplexClass_inside (P : Pair.{v}) (n : ℕ) (s : Simplex P.space n)
    (h : InSubspace P n s) : simplexClass P n s = 0 := by
  classical
  apply (relativeCoordinates P n).injective
  rw [relativeCoordinates_class, map_zero]
  ext t
  change (Finsupp.single s (1 : ℤ)) t.val = 0
  have hne : s ≠ t.val := fun ht => t.property (by simpa only [← ht] using h)
  simp [Finsupp.single_apply, hne]

private def relativeBasis (P : Pair.{v}) (n : ℕ) :
    Module.Basis (Outside P n) ℤ ((ordinary ℤ ℤ P).X (n : ℤ)) :=
  Module.Basis.ofRepr (relativeCoordinates P n)

private lemma relativeBasis_apply (P : Pair.{v}) (n : ℕ) (s : Outside P n) :
    relativeBasis P n s = simplexClass P n s.val := by
  apply (relativeCoordinates P n).injective
  rw [relativeCoordinates_outside]
  exact (relativeBasis P n).repr_self s

private lemma simplexClass_map {P T : Pair.{v}} (f : P ⟶ T) (n : ℕ)
    (s : Simplex P.space n) :
    (integralRelativeFunctor.map f).f (n : ℤ) (simplexClass P n s) =
      simplexClass T n ((TopCat.toSSet.map f.map).app (op ⦋n⦌) s) :=
  P202.Homology.CellularDegrees.relativeSimplexChain_map ℤ ℤ f n s 1

end RelativeCoordinates

section CellularExact

open P202Specs.ChainLES P202.Cellular

private lemma relativeMap_injective {P W : Pair.{v}} (f : P ⟶ W)
    (hf : Function.Injective f.map) (hA : ∀ x, f.map x ∈ W.subspace ↔ x ∈ P.subspace)
    (i : ℤ) : Function.Injective ((integralRelativeFunctor.map f).f i) := by
  classical
  cases i with
  | ofNat n =>
    let sMap := (TopCat.toSSet.map f.map).app (op ⦋n⦌)
    have hS (s : Simplex P.space n) :
        InSubspace W n (sMap s) ↔ InSubspace P n s :=
      forall_congr' (fun z => hA (simplexEquiv P.space n s z))
    let embeds : Outside P n → Outside W n :=
      fun s => ⟨sMap s.val, (hS s.val).not.mpr s.property⟩
    have hEmb : Function.Injective embeds := by
      intro s t hst
      apply Subtype.ext
      apply (simplexEquiv P.space n).injective
      ext x
      exact hf (congrArg (fun z : Outside W n => (simplexEquiv W.space n) z.val x) hst)
    let F := Finsupp.lmapDomain ℤ ℤ embeds
    have hF : Function.Injective F := Finsupp.mapDomain_injective hEmb
    change Function.Injective ((integralRelativeFunctor.map f).f (n : ℤ))
    let g := (integralRelativeFunctor.map f).f (n : ℤ)
    have hComm :
        (relativeCoordinates W n).toLinearMap.comp g.hom =
          F.comp (relativeCoordinates P n).toLinearMap := by
      apply (relativeBasis P n).ext
      intro s
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, relativeBasis_apply]
      change relativeCoordinates W n
        ((integralRelativeFunctor.map f).f (n : ℤ) (simplexClass P n s.val)) =
        F (relativeCoordinates P n (simplexClass P n s.val))
      rw [simplexClass_map, relativeCoordinates_outside P n s]
      exact (relativeCoordinates_outside W n (embeds s)).trans
        (Finsupp.mapDomain_single (f := embeds) (a := s) (b := (1 : ℤ))).symm
    intro x y hxy
    apply (relativeCoordinates P n).injective
    apply hF
    exact (congrFun (congrArg DFunLike.coe hComm) x).symm.trans
      ((congrArg (relativeCoordinates W n) hxy).trans
        (congrFun (congrArg DFunLike.coe hComm) y))
  | negSucc n =>
    have h0 := (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P (Int.negSucc n) (by omega)).1
    have : Subsingleton ((ordinary ℤ ℤ P).X (Int.negSucc n)) :=
      ModuleCat.isZero_iff_subsingleton.mp h0
    change Function.Injective (fun x : (ordinary ℤ ℤ P).X (Int.negSucc n) =>
      (integralRelativeFunctor.map f).f (Int.negSucc n) x)
    exact Function.injective_of_subsingleton _

private lemma stageMap_injective {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p)
    {S T : Set Y} (h : S ⊆ T) (A : Set Y) (i : ℤ) :
    Function.Injective ((stageMap p a h A).f i) :=
  relativeMap_injective (stageInclusion p h A) (fun x y hxy => Subtype.ext (congrArg (fun z : (stagePair p T A).space => z.val) hxy))
    (fun _ => Iff.rfl) i

theorem stageToTotalMap_injective {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p) (S A : Set Y) (i : ℤ) :
    Function.Injective ((stageToTotalMap p a S A).f i) :=
  relativeMap_injective (stageToTotal p S A) Subtype.val_injective (fun _ => Iff.rfl) i

theorem stageMap_comp_toTotal {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p)
    {S T : Set Y} (h : S ⊆ T) (A : Set Y) :
    stageMap p a h A ≫ stageToTotalMap p a T A = stageToTotalMap p a S A := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have heq : integralRelativeFunctor.map (stageInclusion p h A) ≫
      integralRelativeFunctor.map (stageToTotal p T A) =
    integralRelativeFunctor.map (stageToTotal p S A) :=
    (integralRelativeFunctor.map_comp (stageInclusion p h A) (stageToTotal p T A)).symm
  exact congrArg (fun f => f.f i x) heq

theorem cellularExact : CellularExact.{u,v,w} := by
  intro Y E p Q _ a _ A n
  let f := stageMap p a (P202Specs.CellularChains.skeletonLT_subset Y (Nat.le_succ n)) A.carrier
  have h : Mono f := mono_of_mono_f f fun i =>
    (ModuleCat.mono_iff_injective _).mpr (stageMap_injective p a _ _ i)
  apply (shortExact_iff_degreewise_shortExact _).mp
  exact { exact := ShortComplex.cokernelSequence_exact f
          mono_f := h
          epi_g := inferInstanceAs (Epi (cokernel.π f)) }

end CellularExact


section GroupRingBasis

/-- An integral basis indexed by the free translates of chosen generators
gives a group-ring basis on those generators. -/
theorem groupRingBasisOfTranslates {Q : Type w} [Group Q] {I J : Type*}
    (V : ModuleCat.{v} ℤ[Q])
    (b : Module.Basis J ℤ ((ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])).obj V))
    (e : (Σ _ : I, Q) ≃ J) (x : I → V)
    (hx : ∀ (i : I) (q : Q), b (e ⟨i,q⟩) = MonoidAlgebra.of ℤ Q q • x i) :
    ∃ b' : Module.Basis I ℤ[Q] V, ∀ i, b' i = x i := by
  classical
  let W := (ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])).obj V
  let F : (I →₀ ℤ[Q]) →ₗ[ℤ[Q]] V := Finsupp.linearCombination ℤ[Q] x
  let B : Module.Basis (Σ _ : I, Q) ℤ (I →₀ ℤ[Q]) :=
    Finsupp.basis (fun _ : I => MonoidAlgebra.basis Q ℤ)
  let Fadd : (I →₀ ℤ[Q]) →+ W := F.toAddMonoidHom
  let Fz : (I →₀ ℤ[Q]) →ₗ[ℤ] W :=
    { Fadd with
      map_smul' := fun z y =>
        (congrArg Fadd (int_smul_eq_zsmul _ z y)).trans
          ((Fadd.map_zsmul z y).trans (int_smul_eq_zsmul _ z (Fadd y)).symm) }
  have hFz : Fz = (B.equiv b e).toLinearMap := by
    apply B.ext
    rintro ⟨i,q⟩
    change Fz (B ⟨i,q⟩) = B.equiv b e (B ⟨i,q⟩)
    rw [Module.Basis.equiv_apply, hx]
    change F (B ⟨i,q⟩) = MonoidAlgebra.of ℤ Q q • x i
    simp only [B, Finsupp.coe_basis, MonoidAlgebra.basis_apply, F,
      Finsupp.linearCombination_single, MonoidAlgebra.of_apply]
  have hF : Function.Bijective F := by
    change Function.Bijective Fz
    rw [hFz]
    exact (B.equiv b e).bijective
  let b' := Module.Basis.ofRepr (LinearEquiv.ofBijective F hF).symm
  exact ⟨b', fun i => by
    change F (Finsupp.single i 1) = _
    rw [Finsupp.linearCombination_single, one_smul]⟩

end GroupRingBasis

section SingularFree

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
variable {Q : Type w} [Group Q] (a : Q →* deck p)
variable (A : Set Y) (n : ℕ)

private def deckSimplex (q : Q) (s : Simplex E n) : Simplex E n :=
  (TopCat.toSSet.map (TopCat.ofHom ⟨(a q).val, (a q).val.continuous⟩)).app (op ⦋n⦌) s

private lemma deckSimplex_continuousMap (q : Q) (s : Simplex E n) :
    simplexEquiv E n (deckSimplex p a n q s) =
      (⟨(a q).val, (a q).val.continuous⟩ : C(E, E)).comp (simplexEquiv E n s) := rfl

private lemma projectedSimplex_deck (q : Q) (s : Simplex E n) :
    projectedSimplex p n (deckSimplex p a n q s) = projectedSimplex p n s := by
  apply (simplexEquiv Y n).symm.injective.eq_iff.mpr
  ext x
  exact deck_projection p (a q) (simplexEquiv E n s x)

private lemma projectedSimplex_inSubspace (s : Simplex E n) :
    InSubspace (downstairsPair A) n (projectedSimplex p n s) ↔
      InSubspace (liftedPair p A) n s := by
  change (∀ x, simplexEquiv Y n ((simplexEquiv Y n).symm
      (p.comp (simplexEquiv E n s))) x ∈ A) ↔
    (∀ x, p (simplexEquiv E n s x) ∈ A)
  rw [Equiv.apply_symm_apply]
  rfl

private def coveredClass (s : Simplex E n) : (singularChains p a A).X (n : ℤ) :=
  simplexClass (liftedPair p A) n s

private lemma deck_smul_simplexClass (q : Q) (s : Simplex E n) :
    MonoidAlgebra.of ℤ Q q • coveredClass p a A n s =
      coveredClass p a A n (deckSimplex p a n q s) := by
  let ρ := (Functor.mapEnd (liftedPair p A) integralRelativeFunctor).comp (liftedPairAction p a A)
  exact (represented_smul_group (degreeAction ρ (n : ℤ)) q (coveredClass p a A n s)).trans
    (simplexClass_map ((liftedPairAction p a A q).asHom) n s)

private lemma singularBasis (h : IsRegular p a) :
    ∃ b : Module.Basis (Outside (downstairsPair A) n) ℤ[Q] ((singularChains p a A).X (n : ℤ)),
      ∀ s, ∃ t : Simplex E n, projectedSimplex p n t = s.val ∧
        b s = simplexClass (liftedPair p A) n t := by
  classical
  obtain ⟨surj, torsor⟩ := simplexLifts p a h n
  let D := Outside (downstairsPair A) n
  let U := Outside (liftedPair p A) n
  let L (s : D) := (surj s.val).choose
  have hL (s : D) : projectedSimplex p n (L s) = s.val := (surj s.val).choose_spec
  let projection (s : U) : D :=
    ⟨projectedSimplex p n s.val, fun hs => s.property ((projectedSimplex_inSubspace p A n _).mp hs)⟩
  let orbit (s : Σ _ : D, Q) : U :=
    ⟨deckSimplex p a n s.2 (L s.1), fun hs => s.1.property (by
      rw [← hL s.1, ← projectedSimplex_deck p a n s.2 (L s.1)]
      exact (projectedSimplex_inSubspace p A n _).mpr hs)⟩
  have horbit (s : Σ _ : D, Q) : projection (orbit s) = s.1 :=
    Subtype.ext ((projectedSimplex_deck p a n s.2 (L s.1)).trans (hL s.1))
  have hOrbit : Function.Bijective orbit := by
    constructor
    · rintro ⟨s,q⟩ ⟨t,r⟩ hqr
      have hst : s = t := (horbit ⟨s,q⟩).symm.trans
        ((congrArg projection hqr).trans (horbit ⟨t,r⟩))
      subst t
      have hh := torsor (L s) (orbit ⟨s,q⟩).val
        ((projectedSimplex_deck p a n q (L s)).symm)
      obtain ⟨z, _, huz⟩ := hh
      have hq : q = z := huz q (deckSimplex_continuousMap p a n q (L s))
      have hr : r = z := huz r ((congrArg (fun x : U => simplexEquiv E n x.val) hqr).trans
        (deckSimplex_continuousMap p a n r (L s)))
      cases hq.trans hr.symm
      rfl
    · intro t
      let s := projection t
      have hp : projectedSimplex p n (L s) = projectedSimplex p n t.val := hL s
      obtain ⟨q, hq, _⟩ := torsor (L s) t.val hp
      refine ⟨⟨s,q⟩, Subtype.ext ((simplexEquiv E n).injective ?_)⟩
      exact (deckSimplex_continuousMap p a n q (L s)).trans hq.symm
  let e := Equiv.ofBijective orbit hOrbit
  let ρ := (Functor.mapEnd (liftedPair p A) integralRelativeFunctor).comp (liftedPairAction p a A)
  let i := integralScalarsIso (degreeAction ρ (n : ℤ))
  let B := (relativeBasis (liftedPair p A) n).map i.symm.toLinearEquiv
  obtain ⟨b,hb⟩ := groupRingBasisOfTranslates ((singularChains p a A).X (n : ℤ))
    B e (fun s => coveredClass p a A n (L s)) (by
      intro s q
      change i.inv (relativeBasis (liftedPair p A) n (e ⟨s,q⟩)) = _
      rw [relativeBasis_apply]
      exact (deck_smul_simplexClass p a A n q (L s)).symm)
  exact ⟨b, fun s => ⟨L s, hL s, hb s⟩⟩

theorem singularFree : SingularFree.{u,v,w} := by
  intro Y E p Q _ a h A n
  exact singularBasis p a A n h

end SingularFree


section TensorCoordinates

open DirectSum

private def tensorChange {R : Type w} [Ring R] {M : Type*} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] {V V' : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] (e : V ≃ₗ[R] V') :
    Tensor R M V ≃+ Tensor R M V' := by
  let f := P103.BalancedTensor.map (LinearMap.id : M →ₗ[Rᵐᵒᵖ] M) e.toLinearMap
  let g := P103.BalancedTensor.map (LinearMap.id : M →ₗ[Rᵐᵒᵖ] M) e.symm.toLinearMap
  have hgf : g.comp f = AddMonoidHom.id _ := by
    apply P103.BalancedTensor.hom_ext
    intro m x
    simp [f, g]
  have hfg : f.comp g = AddMonoidHom.id _ := by
    apply P103.BalancedTensor.hom_ext
    intro m x
    simp [f, g]
  exact { f with
    invFun := g
    left_inv := fun x => DFunLike.congr_fun hgf x
    right_inv := fun x => DFunLike.congr_fun hfg x }

@[simp] private theorem tensorChange_tmul {R : Type w} [Ring R] {M : Type*} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] {V V' : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] (e : V ≃ₗ[R] V') (m : M) (x : V) :
    tensorChange e (tmul R m x) = tmul R m (e x) := rfl

private def tensorFreeEquiv (R : Type w) [Ring R] (M : Type*) [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (I : Type*) [DecidableEq I] :
    Tensor R M (I →₀ R) ≃+ (I →₀ M) :=
  (tensorChange (finsuppLEquivDirectSum R R I)).trans
    (directSumRight.trans
      ((congrAddEquiv (fun _ : I => rightUnit (R := R) (A := M))).trans
        (finsuppLEquivDirectSum ℤ M I).symm.toAddEquiv))

@[simp] private theorem tensorFreeEquiv_single (R : Type w) [Ring R] (M : Type*) [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (I : Type*) [DecidableEq I] (i : I) (m : M) (r : R) :
    tensorFreeEquiv R M I (tmul R m (Finsupp.single i r)) =
      Finsupp.single i (MulOpposite.op r • m) := by
  simp only [tensorFreeEquiv, AddEquiv.trans_apply, tensorChange_tmul,
    finsuppLEquivDirectSum_single, DirectSum.lof_eq_of, directSumRight_tmul_of]
  change (finsuppLEquivDirectSum ℤ M I).symm
    (DirectSum.map (fun _ : I => (rightUnit (R := R) (A := M)).toAddMonoidHom)
      (DirectSum.of (fun _ : I => Tensor R M R) i (tmul R m r))) = _
  rw [DirectSum.map_of]
  change (finsuppLEquivDirectSum ℤ M I).symm
    (DirectSum.of (fun _ : I => M) i ((rightUnit (R := R)) (tmul R m r))) = _
  rw [rightUnit_tmul, ← DirectSum.lof_eq_of ℤ, finsuppLEquivDirectSum_symm_lof]

end TensorCoordinates

section TrivialCoefficients

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
variable {Q : Type w} [Group Q] (a : Q →* deck p)
variable (A : Set Y)

local instance : Module ℤ[Q]ᵐᵒᵖ ℤ := trivialRight (Q := Q)

private lemma trivialRight_group (q : Q) :
    MulOpposite.op (MonoidAlgebra.of ℤ Q q) • (1 : ℤ) = 1 := by
  change ((augmentation (Q := Q)) ((MonoidAlgebra.of ℤ Q) q)) * 1 = 1
  simp [CoverHomologySpec.augmentation]

private def projectionDegree (h : IsRegular p a) (n : ℕ) :
    (localSingularChains p a ℤ A).X (n : ℤ) ≃+ (ordinary ℤ ℤ (downstairsPair A)).X (n : ℤ) := by
  classical
  let b := (singularBasis p a A n h).choose
  exact (tensorChange b.repr).trans
    ((tensorFreeEquiv ℤ[Q] ℤ (Outside (downstairsPair A) n)).trans
      (relativeCoordinates (downstairsPair A) n).symm.toAddEquiv)

private theorem projectionDegree_class (h : IsRegular p a) (n : ℕ) (s : Simplex E n) :
    projectionDegree p a A h n (tmul ℤ[Q] (1 : ℤ) (coveredClass p a A n s)) =
      simplexClass (downstairsPair A) n (projectedSimplex p n s) := by
  classical
  by_cases hs : InSubspace (liftedPair p A) n s
  · have hz : coveredClass p a A n s = 0 := simplexClass_inside _ _ _ hs
    rw [hz, tmul_zero, map_zero,
      simplexClass_inside _ _ _ ((projectedSimplex_inSubspace p A n s).mpr hs)]
  · let d : Outside (downstairsPair A) n :=
      ⟨projectedSimplex p n s, fun hd => hs ((projectedSimplex_inSubspace p A n s).mp hd)⟩
    let b := (singularBasis p a A n h).choose
    obtain ⟨t, ht, hbt⟩ := (singularBasis p a A n h).choose_spec d
    obtain ⟨q, hq, _⟩ := (simplexLifts p a h n).2 t s ht
    have hsDeck : s = deckSimplex p a n q t :=
      (simplexEquiv E n).injective (hq.trans (deckSimplex_continuousMap p a n q t).symm)
    have hm : coveredClass p a A n s = MonoidAlgebra.of ℤ Q q • b d := by
      rw [hsDeck, ← deck_smul_simplexClass]
      exact congrArg _ hbt.symm
    rw [hm, ← balance, trivialRight_group]
    change (relativeCoordinates (downstairsPair A) n).symm
      (tensorFreeEquiv ℤ[Q] ℤ _ (tensorChange b.repr (tmul ℤ[Q] 1 (b d)))) = _
    rw [tensorChange_tmul, Module.Basis.repr_self, tensorFreeEquiv_single, MulOpposite.op_one,
      one_smul]
    exact (relativeCoordinates (downstairsPair A) n).symm_apply_eq.mpr
      (relativeCoordinates_outside (downstairsPair A) n d).symm

private lemma simplexClass_boundary (P : Pair.{v}) (n : ℕ) (s : Simplex P.space (n+1)) :
    (ordinary ℤ ℤ P).d ((n+1 : ℕ) : ℤ) (n : ℤ) (simplexClass P (n+1) s) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • simplexClass P n (face i s) := by
  let e₀ := ordinaryNonnegativeIso ℤ ℤ P.space n
  let e₁ := ordinaryNonnegativeIso ℤ ℤ P.space (n+1)
  let x : Chains ℤ P.space (n+1) := Finsupp.single s 1
  let π := projection (ordinaryFunctor ℤ ℤ) P
  have h := congrArg (fun f => f (e₁.inv x)) (π.comm ((n+1 : ℕ) : ℤ) (n : ℤ))
  change (ordinary ℤ ℤ P).d _ _ (simplexClass P (n+1) s) =
    π.f _ ((ordinaryComplex ℤ ℤ P.space).d _ _ (e₁.inv x)) at h
  have hb := congrArg (fun f => f x) (P202.SingularChains.ordinary_boundary ℤ ℤ P.space n)
  simp only [ModuleCat.comp_apply] at hb
  have h' : (ordinaryComplex ℤ ℤ P.space).d ((n+1 : ℕ) : ℤ) (n : ℤ) (e₁.inv x) =
      e₀.inv (boundary ℤ ℤ P.space n x) :=
    e₀.toLinearEquiv.injective
      (hb.trans (e₀.toLinearEquiv.apply_symm_apply (boundary ℤ ℤ P.space n x)).symm)
  rw [h, h', P202.SingularChains.boundary_single]
  let f : Chains ℤ P.space n →+ (ordinary ℤ ℤ P).X (n : ℤ) :=
    (π.f (n : ℤ)).hom.toAddMonoidHom.comp e₀.inv.hom.toAddMonoidHom
  change f (∑ i : Fin (n+2), (-1 : ℤ)^i.val • Finsupp.single (face i s) 1) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => f.map_zsmul _ _)

private lemma projectedSimplex_face (n : ℕ) (i : Fin (n+2)) (s : Simplex E (n+1)) :
    projectedSimplex p n (face i s) = face i (projectedSimplex p (n+1) s) := by
  apply (simplexEquiv Y n).injective
  ext z
  change (simplexEquiv Y n ((simplexEquiv Y n).symm
      (p.comp (simplexEquiv E n (face i s))))) z =
    simplexEquiv Y n (face i (projectedSimplex p (n+1) s)) z
  rw [Equiv.apply_symm_apply]
  change p (simplexEquiv E n (face i s) z) = _
  simp only [simplexEquiv, TopCat.toSSetObjEquiv_δ_apply]
  change p (simplexEquiv E (n+1) s _) =
    simplexEquiv Y (n+1) (projectedSimplex p (n+1) s) _
  simp only [projectedSimplex, Equiv.apply_symm_apply]
  rfl

private abbrev upLocal :=
  ((ModuleCat.uliftFunctor.{u,v} ℤ).mapHomologicalComplex (ComplexShape.down ℤ)).obj
    (localSingularChains p a ℤ A)

private abbrev upBase :=
  ((ModuleCat.uliftFunctor.{v,u} ℤ).mapHomologicalComplex (ComplexShape.down ℤ)).obj
    (ordinary ℤ ℤ (downstairsPair A))

private lemma upBase_negative (i : ℤ) (hi : i < 0) : IsZero ((upBase.{u,v} A).X i) :=
  (ModuleCat.uliftFunctor.{v,u} ℤ).map_isZero
    (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (downstairsPair A) _ hi).1

private lemma upLocal_negative (i : ℤ) (hi : i < 0) : IsZero ((upLocal p a A).X i) := by
  have hs : Subsingleton ((ordinary ℤ ℤ (liftedPair p A)).X i) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (liftedPair p A) _ hi).1
  have hz : IsZero ((singularChains p a A).X i) :=
    ModuleCat.isZero_iff_subsingleton.mpr hs
  exact (ModuleCat.uliftFunctor.{u,v} ℤ).map_isZero ((rightTensor ℤ[Q] ℤ).map_isZero hz)

private def projectionIsoAt (h : IsRegular p a) (i : ℤ) :
    (upLocal p a A).X i ≅ (upBase.{u,v} A).X i := by
  cases i with
  | ofNat n =>
    let e : (upLocal p a A).X n ≃+ (upBase.{u,v} A).X n :=
      AddEquiv.ulift.trans ((projectionDegree p a A h n).trans AddEquiv.ulift.symm)
    exact e.toIntLinearEquiv.toModuleIso
  | negSucc n =>
    exact (upLocal_negative p a A _ (by omega)).iso (upBase_negative A _ (by omega))

private lemma projectionIsoAt_class (h : IsRegular p a) (n : ℕ) (s : Simplex E n) :
    (projectionIsoAt p a A h (n : ℤ)).hom
        (ULift.up (tmul ℤ[Q] (1 : ℤ) (coveredClass p a A n s))) =
      ULift.up (simplexClass (downstairsPair A) n (projectedSimplex p n s)) :=
  ULift.ext (projectionDegree_class p a A h n s)

private lemma local_d_single (n : ℕ) (s : Simplex E (n+1)) :
    (upLocal p a A).d ((n+1 : ℕ) : ℤ) (n : ℤ)
        (ULift.up (tmul ℤ[Q] (1 : ℤ) (coveredClass p a A (n+1) s))) =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val •
        (ULift.up (tmul ℤ[Q] (1 : ℤ) (coveredClass p a A n (face j s))) :
          (upLocal p a A).X (n : ℤ)) := by
  let d := (ordinary ℤ ℤ (liftedPair p A)).d ((n+1 : ℕ) : ℤ) (n : ℤ)
  let f : (ordinary ℤ ℤ (liftedPair p A)).X (n : ℤ) →+ (upLocal p a A).X (n : ℤ) :=
    AddEquiv.ulift.symm.toAddMonoidHom.comp ((pairing (R := ℤ[Q]) (A := ℤ)
      (B := (singularChains p a A).X (n : ℤ))).toBiadditive (1 : ℤ))
  change f (d (simplexClass _ _ s)) = _
  rw [simplexClass_boundary, map_sum]
  exact Finset.sum_congr rfl (fun j _ => f.map_zsmul _ _)

private lemma upLocal_hom_ext {W : ModuleCat.{max u v} ℤ} (n : ℕ)
    (f g : (upLocal p a A).X (n : ℤ) ⟶ W)
    (h : ∀ s : Simplex E n,
      f (ULift.up (tmul ℤ[Q] (1 : ℤ) (coveredClass p a A n s))) =
      g (ULift.up (tmul ℤ[Q] (1 : ℤ) (coveredClass p a A n s)))) : f = g := by
  let V := (singularChains p a A).X (n : ℤ)
  let T := Tensor ℤ[Q] ℤ V
  let kAdd (k : (upLocal p a A).X (n : ℤ) ⟶ W) : T →+ W :=
    k.hom.toAddMonoidHom.comp AddEquiv.ulift.symm.toAddMonoidHom
  let onePartner : (ordinary ℤ ℤ (liftedPair p A)).X (n : ℤ) →+ T :=
    (pairing (R := ℤ[Q]) (A := ℤ) (B := V)).toBiadditive (1 : ℤ)
  let toOne (k : (upLocal p a A).X (n : ℤ) ⟶ W) :
      (ordinary ℤ ℤ (liftedPair p A)).X (n : ℤ) →ₗ[ℤ] W :=
    let j := (kAdd k).comp onePartner
    { j with
      map_smul' := fun z x =>
        (congrArg j (int_smul_eq_zsmul _ z x)).trans
          ((j.map_zsmul z x).trans (int_smul_eq_zsmul _ z (j x)).symm) }
  have hunits : toOne f = toOne g := by
    apply (relativeBasis (liftedPair p A) n).ext
    intro t
    rw [relativeBasis_apply]
    exact h t.val
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  change kAdd f x = kAdd g x
  induction x using P103.BalancedTensor.induction_on with
  | h0 => rw [map_zero, map_zero]
  | ht m x =>
    have hx : kAdd f (tmul ℤ[Q] (1 : ℤ) x) = kAdd g (tmul ℤ[Q] (1 : ℤ) x) :=
      LinearMap.congr_fun hunits x
    let j := (pairing (R := ℤ[Q]) (A := ℤ) (B := V)).toBiadditive
    have hz : tmul ℤ[Q] m x = m • tmul ℤ[Q] (1 : ℤ) x := by
      calc
        tmul ℤ[Q] m x = j (m • (1 : ℤ)) x := by simp [j]
        _ = (m • j 1) x := congrArg (fun k : V →+ T => k x) (j.map_zsmul m 1)
        _ = _ := rfl
    rw [hz, map_zsmul, map_zsmul, hx]
  | ha x y hx hy => rw [map_add, map_add, hx, hy]

theorem trivialComparison : TrivialComparison.{u,v,w} := by
  intro Y E p Q _ a h A
  let e : upLocal p a A ≅ upBase.{u,v} A := Hom.isoOfComponents (projectionIsoAt p a A h) (by
    intro i j hij
    change j + 1 = i at hij
    subst i
    cases j with
    | negSucc j =>
      exact (upBase_negative A _ (by omega)).eq_of_tgt _ _
    | ofNat n =>
      change (projectionIsoAt p a A h ((n+1 : ℕ) : ℤ)).hom ≫
        (upBase.{u,v} A).d ((n+1 : ℕ) : ℤ) n =
        (upLocal p a A).d ((n+1 : ℕ) : ℤ) n ≫ (projectionIsoAt p a A h (n : ℤ)).hom
      apply upLocal_hom_ext p a A (n+1)
      intro s
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, projectionIsoAt_class,
        local_d_single, map_sum]
      change ULift.up ((ordinary ℤ ℤ (downstairsPair A)).d ((n+1 : ℕ) : ℤ) n
        (simplexClass (downstairsPair A) (n+1) (projectedSimplex p (n+1) s))) = _
      rw [simplexClass_boundary]
      simp only [map_zsmul, projectionIsoAt_class, projectedSimplex_face]
      let e : (ordinary ℤ ℤ (downstairsPair A)).X (n : ℤ) ≃+ (upBase.{u,v} A).X (n : ℤ) :=
        AddEquiv.ulift.symm
      change e (∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        simplexClass (downstairsPair A) n (face i (projectedSimplex p (n+1) s))) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => e.toAddMonoidHom.map_zsmul _ _))
  exact ⟨e, projectionIsoAt_class p a A h⟩

end TrivialCoefficients


section CharacteristicLifting

open P202.Cellular

/-- A characteristic disk lifts with any specified value in the fiber over
the chosen point of the disk. -/
theorem characteristicLifts {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    (h : Covering p) [CWStructure Y] (n : ℕ) (c : Cell Y n) (z : Disk n)
    (e : E) (he : p e = characteristic Y n c z) :
    ∃! L : C(Disk n, E), L z = e ∧ p.comp L = characteristic Y n c := by
  have : LocallyPathConnectedSpace (Disk n) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).locallyPathConnectedSpace
  have : ContractibleSpace (Disk n) := Metric.contractibleSpace_closedBall (by norm_num)
  obtain ⟨L, hL, hu⟩ :=
    (P202.Topology.covering_to_library h).existsUnique_continuousMap_lifts
      (characteristic Y n c) z e he
  exact ⟨L, ⟨hL.1, DFunLike.coe_injective hL.2⟩, fun K hK => hu K
    ⟨hK.1, congrArg DFunLike.coe hK.2⟩⟩

end CharacteristicLifting


section CharacteristicChains

open P202.Cellular P202Specs.CellularChains

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
variable {Q : Type w} [Group Q] (a : Q →* deck p)
variable [CWStructure Y] (A : Subcomplex Y)

private abbrev forgetComplex :=
  (ModuleCat.restrictScalars.{v} (Int.castRingHom ℤ[Q])).mapHomologicalComplex (ComplexShape.down ℤ)

private def stageIntegralIso (S : Set Y) :
    (forgetComplex (Q := Q)).obj (stageChains p a S A.carrier) ≅
      ordinary ℤ ℤ (stagePair p S A.carrier) :=
  Hom.isoOfComponents (fun i => integralScalarsIso
    (degreeAction ((Functor.mapEnd (stagePair p S A.carrier) integralRelativeFunctor).comp
      (stageAction p a S A.carrier)) i)) (by
    intro i j _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

private lemma stageIntegralIso_natural {S T : Set Y} (h : S ⊆ T) :
    (integralRelativeFunctor.map (stageInclusion p h A.carrier)) ≫
        (stageIntegralIso p a A T).inv =
      (stageIntegralIso p a A S).inv ≫ (forgetComplex (Q := Q)).map (stageMap p a h A.carrier) := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private def characteristicBoundaryToStage (n : ℕ) (c : Cell Y n)
    (L : C(Disk n, E)) (hL : p.comp L = characteristic Y n c) :
    (referenceDiskPair.{v} n).sub ⟶ (stagePair p (skeletonLT Y n) A.carrier).space :=
  let f : C((referenceDiskPair.{v} n).sub, (p ⁻¹' skeletonLT Y n : Set E)) := {
    toFun := fun z => by
      let x : Disk n := z.val.down
      have hx : x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        by simpa only [Metric.mem_sphere, dist_zero_right] using
          (show ‖x.val‖ = 1 from z.property)
      have hb : characteristic Y n c x ∈ skeletonLT Y n :=
        CWStructure.boundary_lands n c (x := ⟨x.val, hx⟩) (Set.mem_univ _)
      exact ⟨L x, (congrArg (fun y => y ∈ skeletonLT Y n)
        (congrArg (fun f : C(Disk n, Y) => f x) hL)).mpr hb⟩
    continuous_toFun := ((L.continuous.comp continuous_uliftDown).comp
      continuous_subtype_val).subtype_mk _ }
  TopCat.ofHom f

private def absoluteDiskToLayer (n : ℕ) (c : Cell Y n)
    (L : C(Disk n, E)) (hL : p.comp L = characteristic Y n c) :
    ordinaryComplex ℤ ℤ (referenceDiskPair.{v} n).space ⟶
      (forgetComplex (Q := Q)).obj (layer p a A n) :=
  (ordinaryFunctor ℤ ℤ).map (characteristicToStage p A n c L hL) ≫
    projection (ordinaryFunctor ℤ ℤ) (stagePair p (skeletonLT Y (n+1)) A.carrier) ≫
    (stageIntegralIso p a A (skeletonLT Y (n+1))).inv ≫
    (forgetComplex (Q := Q)).map (cellularSequence p a A n).g

private lemma absoluteDiskToLayer_boundary (n : ℕ) (c : Cell Y n)
    (L : C(Disk n, E)) (hL : p.comp L = characteristic Y n c) :
    inclusion (ordinaryFunctor ℤ ℤ) (referenceDiskPair.{v} n) ≫
      absoluteDiskToLayer p a A n c L hL = 0 := by
  let s := P202Specs.CellularChains.skeletonLT_subset Y (Nat.le_succ n)
  let f := stageInclusion p s A.carrier
  let d := characteristicBoundaryToStage p A n c L hL
  have hsq : (referenceDiskPair.{v} n).inclusion ≫ characteristicToStage p A n c L hL =
      d ≫ f.map := rfl
  have hn := projection_map (ordinaryFunctor ℤ ℤ) f
  dsimp only [absoluteDiskToLayer, inclusion]
  rw [← Functor.map_comp_assoc, hsq, Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((ordinaryFunctor ℤ ℤ).map f.map), ← hn, Category.assoc]
  have hc : relativeMap (ordinaryFunctor ℤ ℤ) f ≫
      (stageIntegralIso p a A (skeletonLT Y (n+1))).inv =
    (stageIntegralIso p a A (skeletonLT Y n)).inv ≫
      (forgetComplex (Q := Q)).map (stageMap p a s A.carrier) :=
    stageIntegralIso_natural p a A s
  rw [← Category.assoc (relativeMap (ordinaryFunctor ℤ ℤ) f), hc]
  simp only [Category.assoc]
  have hz : (forgetComplex (Q := Q)).map (stageMap p a s A.carrier) ≫
      (forgetComplex (Q := Q)).map (cellularSequence p a A n).g = 0 := by
    rw [← Functor.map_comp]
    exact ((forgetComplex (Q := Q)).congr_map (cellularSequence p a A n).zero).trans
      ((forgetComplex (Q := Q)).map_zero _ _)
  simp only [← Category.assoc _ ((forgetComplex (Q := Q)).map (stageMap p a s A.carrier)),
    hz, comp_zero]

/-- The map on relative singular chains from a lifted characteristic disk
to its associated skeletal layer. It kills the boundary in the lower stage. -/
def liftedDiskToLayer (n : ℕ) (c : Cell Y n)
    (L : C(Disk n, E)) (hL : p.comp L = characteristic Y n c) :
    ordinary ℤ ℤ (referenceDiskPair.{v} n) ⟶ (forgetComplex (Q := Q)).obj (layer p a A n) :=
  cokernel.desc _ (absoluteDiskToLayer p a A n c L hL)
    (absoluteDiskToLayer_boundary p a A n c L hL)

theorem liftedDiskToLayer_apply (n : ℕ) (c : Cell Y n)
    (L : C(Disk n, E)) (hL : p.comp L = characteristic Y n c)
    (i : ℤ) (z : (ordinaryComplex ℤ ℤ (referenceDiskPair.{v} n).space).X i) :
    let D := referenceDiskPair.{v} n
    (liftedDiskToLayer p a A n c L hL).f i ((projection (ordinaryFunctor ℤ ℤ) D).f i z) =
      (cellularSequence p a A n).g.f i
        ((projection (ordinaryFunctor ℤ ℤ) (stagePair p (skeletonLT Y (n+1)) A.carrier)).f i
          (((ordinaryFunctor ℤ ℤ).map (characteristicToStage p A n c L hL)).f i z)) := by
  let D := referenceDiskPair.{v} n
  exact congrArg (fun f : ordinaryComplex ℤ ℤ D.space ⟶
    (forgetComplex (Q := Q)).obj (layer p a A n) => f.f i z)
      (cokernel.π_desc (inclusion (ordinaryFunctor ℤ ℤ) D)
        (absoluteDiskToLayer p a A n c L hL) (absoluteDiskToLayer_boundary p a A n c L hL))

/-- Forgetting the group-ring scalars commutes with homology. -/
def integralHomologyIso (K : ChainComplex (ModuleCat.{v} ℤ[Q]) ℤ) (i : ℤ) :
    ((forgetComplex (Q := Q)).obj K).homology i ≅
      (ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])).obj (K.homology i) :=
  (K.sc i).mapHomologyIso (ModuleCat.restrictScalars (Int.castRingHom ℤ[Q]))

/-- The class of the specified oriented disk in the equivariant skeletal
layer. It is calculated by the induced relative singular homology map. -/
def characteristicClass (n : ℕ) (c : Cell Y n)
    (L : C(Disk n, E)) (hL : p.comp L = characteristic Y n c)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{v} n) (n : ℤ)) :
    (cellularChains p a A).X n :=
  (integralHomologyIso (layer p a A n) (n : ℤ)).hom
    (homologyMap (liftedDiskToLayer p a A n c L hL) (n : ℤ) ω)

private lemma characteristicClass_congr (n : ℕ) {c c' : Cell Y n} {L L' : C(Disk n,E)}
    (hc : c = c') (hL : L = L') (hp : p.comp L = characteristic Y n c)
    (hp' : p.comp L' = characteristic Y n c')
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{v} n) (n : ℤ)) :
    characteristicClass p a A n c L hp ω = characteristicClass p a A n c' L' hp' ω := by
  cases hc
  cases hL
  rfl

theorem characteristicClass_spec (n : ℕ) (c : Cell Y n)
    (L : C(Disk n, E)) (hL : p.comp L = characteristic Y n c)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{v} n) (n : ℤ)) :
    IsCharacteristicClass p a A n c L hL ω (characteristicClass p a A n c L hL ω) := by
  let i : ℤ := n
  let K := layer p a A n
  let S := K.sc i
  let U := ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])
  let D := S.leftHomologyData.map U
  let F := liftedDiskToLayer p a A n c L hL
  refine ⟨F, liftedDiskToLayer_apply p a A n c L hL, ?_⟩
  intro z hz
  let y := cyclesMap F i z
  let y' : K.cycles i := D.cyclesIso.hom y
  refine ⟨y', ?_, ?_⟩
  · have h₁ := congrArg (fun f => f y) D.cyclesIso_hom_comp_i
    have h₂ := congrArg (fun f => f z) (cyclesMap_i F i)
    exact h₁.trans h₂
  · have h₁ := congrArg (fun f => f y) D.homologyπ_comp_homologyIso_hom
    have h₂ := congrArg (fun f => f z) (homologyπ_naturality F i)
    change homologyMap F i ((ordinary ℤ ℤ (referenceDiskPair.{v} n)).homologyπ i z) =
      (S.map U).homologyπ y at h₂
    rw [hz] at h₂
    have h₃ : K.homologyπ i y' =
        U.map S.leftHomologyIso.hom (U.map S.leftHomologyπ y') :=
      congrArg (fun f => f y') (U.map_comp S.leftHomologyπ S.leftHomologyIso.hom)
    change D.homologyIso.hom ((S.map U).homologyπ y) = U.map S.leftHomologyπ y' at h₁
    rw [h₃, ← h₁, ← h₂]
    change _ = (S.mapHomologyIso U).hom _
    rw [S.leftHomologyData.mapHomologyIso_eq U,
      ShortComplex.LeftHomologyData.homologyIso_leftHomologyData]
    rfl

private def integralScalar (r : ℤ[Q]) :
    (ModuleCat.restrictScalars.{v} (Int.castRingHom ℤ[Q])) ⟶
      ModuleCat.restrictScalars.{v} (Int.castRingHom ℤ[Q]) where
  app V := by
    let U := ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])
    let f : U.obj V →+ U.obj V := DistribSMul.toAddMonoidHom V r
    let g : U.obj V →ₗ[ℤ] U.obj V :=
      { f with
        map_smul' := fun z x =>
          (congrArg f (int_smul_eq_zsmul _ z x)).trans
            ((f.map_zsmul z x).trans (int_smul_eq_zsmul _ z (f x)).symm) }
    exact ModuleCat.ofHom (X := U.obj V) (Y := U.obj V) g
  naturality V W f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (f.hom.map_smul r x).symm

private abbrev integralChainScalar (r : ℤ[Q]) :=
  (integralScalar.{v,w} r).mapHomologicalComplex (ComplexShape.down ℤ)

private lemma integralHomologyIso_comm_scalar (K : ChainComplex (ModuleCat.{v} ℤ[Q]) ℤ)
    (r : ℤ[Q]) (i : ℤ) :
    homologyMap ((integralChainScalar r).app K) i ≫ (integralHomologyIso K i).hom =
      (integralHomologyIso K i).hom ≫ (integralScalar r).app (K.homology i) := by
  have h := (integralScalar.{v,w} r).app_homology (K.sc i)
  change (integralScalar r).app (K.homology i) =
    (integralHomologyIso K i).inv ≫ homologyMap ((integralChainScalar r).app K) i ≫
      (integralHomologyIso K i).hom at h
  rw [h, Iso.hom_inv_id_assoc]

private def translateLift (q : Q) {n : ℕ} (L : C(Disk n,E)) : C(Disk n,E) :=
  (⟨(a q).val, (a q).val.continuous⟩ : C(E,E)).comp L

private lemma translateLift_projects (q : Q) {n : ℕ} (c : Cell Y n)
    (L : C(Disk n,E)) (hL : p.comp L = characteristic Y n c) :
    p.comp (translateLift p a q L) = characteristic Y n c := by
  ext z
  exact (deck_projection p (a q) (L z)).trans (congrArg (fun f : C(Disk n,Y) => f z) hL)

private lemma stageIntegral_deck (S : Set Y) (q : Q) :
    integralRelativeFunctor.map ((stageAction p a S A.carrier q).asHom) ≫
        (stageIntegralIso p a A S).inv =
      (stageIntegralIso p a A S).inv ≫
        (integralChainScalar (MonoidAlgebra.of ℤ Q q)).app (stageChains p a S A.carrier) := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let ρ := (Functor.mapEnd (stagePair p S A.carrier) integralRelativeFunctor).comp
    (stageAction p a S A.carrier)
  change ((degreeAction ρ i q).asHom) x =
    (MonoidAlgebra.of ℤ Q q • (show representedModule (degreeAction ρ i) from x) :
      representedModule (degreeAction ρ i))
  exact (represented_smul_group (degreeAction ρ i) q x).symm

private lemma liftedDiskToLayer_translate (q : Q) (n : ℕ) (c : Cell Y n)
    (L : C(Disk n,E)) (hL : p.comp L = characteristic Y n c) :
    liftedDiskToLayer p a A n c (translateLift p a q L) (translateLift_projects p a q c L hL) =
      liftedDiskToLayer p a A n c L hL ≫
        (integralChainScalar (MonoidAlgebra.of ℤ Q q)).app (layer p a A n) := by
  let D := referenceDiskPair.{v} n
  let S := skeletonLT Y (n+1)
  let P := stagePair p S A.carrier
  let γ := (stageAction p a S A.carrier q).asHom
  let r := MonoidAlgebra.of ℤ Q q
  have hchar : characteristicToStage p A n c (translateLift p a q L)
      (translateLift_projects p a q c L hL) =
    characteristicToStage p A n c L hL ≫ γ.map := rfl
  have hπ : (projection (ordinaryFunctor ℤ ℤ) P) ≫ integralRelativeFunctor.map γ =
      (ordinaryFunctor ℤ ℤ).map γ.map ≫ projection (ordinaryFunctor ℤ ℤ) P :=
    projection_map (ordinaryFunctor ℤ ℤ) γ
  have hn := (integralChainScalar r).naturality (cellularSequence p a A n).g
  let π := projection (ordinaryFunctor ℤ ℤ) D
  have hπF (L' : C(Disk n,E)) (hL' : p.comp L' = characteristic Y n c) :
      π ≫ liftedDiskToLayer p a A n c L' hL' = absoluteDiskToLayer p a A n c L' hL' :=
    cokernel.π_desc _ _ _
  apply (cancel_epi π).mp
  rw [hπF, ← Category.assoc, hπF]
  unfold absoluteDiskToLayer
  rw [hchar, Functor.map_comp, Category.assoc, ← Category.assoc ((ordinaryFunctor ℤ ℤ).map γ.map),
    ← hπ, Category.assoc, ← Category.assoc (integralRelativeFunctor.map γ),
    stageIntegral_deck p a A S q]
  simp only [Category.assoc]
  exact congrArg (fun k => (ordinaryFunctor ℤ ℤ).map (characteristicToStage p A n c L hL) ≫
    projection (ordinaryFunctor ℤ ℤ) P ≫ (stageIntegralIso p a A S).inv ≫ k) hn.symm

/-- Translating the chosen lift of an oriented disk translates its class by
the same group-ring generator. -/
theorem characteristicClass_translate (q : Q) (n : ℕ) (c : Cell Y n)
    (L : C(Disk n,E)) (hL : p.comp L = characteristic Y n c)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{v} n) (n : ℤ)) :
    characteristicClass p a A n c (translateLift p a q L) (translateLift_projects p a q c L hL) ω =
      MonoidAlgebra.of ℤ Q q • characteristicClass p a A n c L hL ω := by
  unfold characteristicClass
  rw [liftedDiskToLayer_translate p a A q n c L hL, homologyMap_comp]
  have he := congrArg (fun f => f (homologyMap (liftedDiskToLayer p a A n c L hL) (n : ℤ) ω))
    (integralHomologyIso_comm_scalar (layer p a A n) (MonoidAlgebra.of ℤ Q q) n)
  exact he

end CharacteristicChains


section LiftedCells

open P202.Cellular Set

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
variable [CWStructure Y]

private def openDiskCenter (n : ℕ) : OpenDisk n :=
  ⟨0, Metric.mem_ball_self (by norm_num)⟩

private abbrev diskCenter (n : ℕ) : Disk n :=
  interiorInclusion n (openDiskCenter n)

private lemma center_mem_openCell (n : ℕ) (c : Cell Y n) :
    characteristic Y n c (diskCenter n) ∈ openCell Y n c :=
  ⟨openDiskCenter n, rfl⟩

private lemma center_injective (n : ℕ) :
    Function.Injective (fun c : Cell Y n => characteristic Y n c (diskCenter n)) := by
  intro c d h
  change characteristic Y n c (diskCenter n) = characteristic Y n d (diskCenter n) at h
  have hd : characteristic Y n c (diskCenter n) ∈ openCell Y n d := by
    rw [h]
    exact center_mem_openCell n d
  have hs : (⟨n, c⟩ : Σ j, Cell Y j) = ⟨n,d⟩ := by
    by_contra hne
    exact (Set.disjoint_left.mp
      (CWStructure.disjoint_interiors (X := Y) (Set.mem_univ _) (Set.mem_univ _) hne))
      (center_mem_openCell n c) hd
  exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2

/-- Index a lift by the value of its center. This keeps the cell labels in
the universe of the cover, even when the base lies in a larger universe. -/
def LiftedCell (n : ℕ) :=
  {e : E // ∃ c : Cell Y n, p e = characteristic Y n c (diskCenter n)}

def baseCell {n : ℕ} (e : LiftedCell p n) : Cell Y n :=
  e.property.choose

private lemma baseCell_center {n : ℕ} (e : LiftedCell p n) :
    p e.val = characteristic Y n (baseCell p e) (diskCenter n) :=
  e.property.choose_spec

variable (h : Covering p)

/-- Take the lift of the indicated characteristic map sending the center
of its disk to the center encoded in the lifted cell label. -/
def liftedCharacteristic {n : ℕ} (e : LiftedCell p n) : C(Disk n, E) :=
  (characteristicLifts p h n (baseCell p e) (diskCenter n) e.val (baseCell_center p e)).exists.choose

private lemma liftedCharacteristic_center {n : ℕ} (e : LiftedCell p n) :
    liftedCharacteristic p h e (diskCenter n) = e.val :=
  (characteristicLifts p h n (baseCell p e) (diskCenter n) e.val (baseCell_center p e)).exists.choose_spec.1

private lemma liftedCharacteristic_projects {n : ℕ} (e : LiftedCell p n) :
    p.comp (liftedCharacteristic p h e) = characteristic Y n (baseCell p e) :=
  (characteristicLifts p h n (baseCell p e) (diskCenter n) e.val (baseCell_center p e)).exists.choose_spec.2

/-- The candidate cell structure with the actual lifts as its characteristic maps. -/
@[instance_reducible] def liftedCellStructure : CellStructure E where
  Cell := LiftedCell p
  characteristic _ e := liftedCharacteristic p h e

include h in
private lemma disk_lift_eq {n : ℕ} {L K : C(Disk n, E)}
    (heq : p.comp L = p.comp K) (z : Disk n) (hz : L z = K z) : L = K := by
  have : ContractibleSpace (Disk n) := Metric.contractibleSpace_closedBall (by norm_num)
  exact DFunLike.coe_injective ((P202.Topology.covering_to_library h).eq_of_comp_eq
    L.continuous K.continuous (congrArg DFunLike.coe heq) z hz)

private lemma liftedCharacteristic_label (n : ℕ) (c : Cell Y n) (L : C(Disk n, E))
    (hL : p.comp L = characteristic Y n c) :
    ∃ e : LiftedCell p n, baseCell p e = c ∧ liftedCharacteristic p h e = L := by
  let e : LiftedCell p n := ⟨L (diskCenter n), c,
    congrArg (fun f : C(Disk n, Y) => f (diskCenter n)) hL⟩
  have hc : baseCell p e = c := center_injective n ((baseCell_center p e).symm.trans
    (congrArg (fun f : C(Disk n, Y) => f (diskCenter n)) hL))
  refine ⟨e, hc, disk_lift_eq p h ?_ (diskCenter n) (liftedCharacteristic_center p h e)⟩
  rw [liftedCharacteristic_projects, hc, hL]

private lemma liftedInterior_projection (n : ℕ) (e : LiftedCell p n) :
    letI := liftedCellStructure p h
    p ∘ interiorMap E n e = interiorMap Y n (baseCell p e) := by
  funext z
  exact congrArg (fun f : C(Disk n, Y) => f (interiorInclusion n z))
    (liftedCharacteristic_projects p h e)

theorem liftedCellStructure_embedding (n : ℕ) (e : LiftedCell p n) :
    letI := liftedCellStructure p h
    Topology.IsEmbedding (interiorMap E n e) := by
  letI := liftedCellStructure p h
  have hc : Continuous (interiorMap E n e) :=
    (liftedCharacteristic p h e).continuous.comp (continuous_subtype_val.subtype_mk _)
  have hb := CWStructure.interior_embedding n (baseCell p e)
  exact Topology.IsEmbedding.of_comp hc p.continuous
    ((liftedInterior_projection p h n e).symm ▸ hb)

theorem liftedCellStructure_openCells (n : ℕ) :
    letI := liftedCellStructure p h
    (⋃ e : LiftedCell p n, openCell E n e) = p ⁻¹' (⋃ c : Cell Y n, openCell Y n c) := by
  letI := liftedCellStructure p h
  ext x
  constructor
  · intro hx
    obtain ⟨e, z, hz⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨baseCell p e, z, ?_⟩
    exact (congrFun (liftedInterior_projection p h n e) z).symm.trans (congrArg p hz)
  · intro hx
    obtain ⟨c, z, hz⟩ := mem_iUnion.mp hx
    obtain ⟨L, hL, _⟩ := characteristicLifts p h n c (interiorInclusion n z) x hz.symm
    obtain ⟨e, _, he⟩ := liftedCharacteristic_label p h n c L hL.2
    exact mem_iUnion.mpr ⟨e, z,
      (congrArg (fun f : C(Disk n, E) => f (interiorInclusion n z)) he).trans hL.1⟩

theorem liftedCellStructure_skeleton (n : ℕ) :
    letI := liftedCellStructure p h
    skeletonLT E n = p ⁻¹' skeletonLT Y n := by
  letI := liftedCellStructure p h
  calc
    skeletonLT E n = ⋃ m : ℕ, ⋃ (_ : m < n), p ⁻¹' (⋃ c : Cell Y m, openCell Y m c) := by
      change (⋃ m : ℕ, ⋃ (_ : m < n), ⋃ e : LiftedCell p m, openCell E m e) = _
      simp_rw [liftedCellStructure_openCells p h]
    _ = _ := by simp only [skeletonLT, preimage_iUnion]

theorem liftedCellStructure_cover :
    letI := liftedCellStructure p h
    (⋃ n : ℕ, ⋃ e : LiftedCell p n, openCell E n e) = univ := by
  letI := liftedCellStructure p h
  simp_rw [liftedCellStructure_openCells p h]
  rw [← preimage_iUnion, CWStructure.cover, preimage_univ]

theorem liftedCellStructure_boundary (n : ℕ) (e : LiftedCell p n) :
    letI := liftedCellStructure p h
    MapsTo (boundaryMap E n e) univ (skeletonLT E n) := by
  letI := liftedCellStructure p h
  intro z hz
  rw [liftedCellStructure_skeleton p h]
  change p (liftedCharacteristic p h e (boundaryInclusion n z)) ∈ skeletonLT Y n
  rw [show p (liftedCharacteristic p h e (boundaryInclusion n z)) =
      characteristic Y n (baseCell p e) (boundaryInclusion n z) from
    congrArg (fun f : C(Disk n, Y) => f (boundaryInclusion n z))
      (liftedCharacteristic_projects p h e)]
  exact CWStructure.boundary_lands n (baseCell p e) hz

theorem liftedCellStructure_disjoint :
    letI := liftedCellStructure p h
    (univ : Set (Σ n, LiftedCell p n)).PairwiseDisjoint (fun e => openCell E e.1 e.2) := by
  letI := liftedCellStructure p h
  rintro ⟨n, e⟩ _ ⟨m, f⟩ _ hne
  apply Set.disjoint_left.mpr
  intro x he hf
  obtain ⟨z, hz⟩ := he
  obtain ⟨t, ht⟩ := hf
  have hz' : interiorMap Y n (baseCell p e) z = p x :=
    (congrFun (liftedInterior_projection p h n e) z).symm.trans (congrArg p hz)
  have ht' : interiorMap Y m (baseCell p f) t = p x :=
    (congrFun (liftedInterior_projection p h m f) t).symm.trans (congrArg p ht)
  have hs : (⟨n, baseCell p e⟩ : Σ j, Cell Y j) = ⟨m, baseCell p f⟩ := by
    by_contra hn
    exact (Set.disjoint_left.mp
      (CWStructure.disjoint_interiors (X := Y) (Set.mem_univ _) (Set.mem_univ _) hn))
      (show p x ∈ openCell Y n (baseCell p e) from ⟨z, hz'⟩)
      (show p x ∈ openCell Y m (baseCell p f) from ⟨t, ht'⟩)
  have hm := (Sigma.mk.inj_iff.mp hs).1
  subst m
  have hc : baseCell p e = baseCell p f := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  rw [← hc] at ht'
  have hzt : z = t := (CWStructure.interior_embedding n (baseCell p e)).injective
    (hz'.trans ht'.symm)
  subst t
  have hl : liftedCharacteristic p h e = liftedCharacteristic p h f := by
    apply disk_lift_eq p h _ (interiorInclusion n z) (hz.trans ht.symm)
    change p.comp (liftedCharacteristic p h e) = p.comp (liftedCharacteristic p h f)
    rw [liftedCharacteristic_projects, liftedCharacteristic_projects, hc]
  apply hne
  congr 1
  apply Subtype.ext
  exact (liftedCharacteristic_center p h e).symm.trans
    ((congrArg (fun L : C(Disk n, E) => L (diskCenter n)) hl).trans
      (liftedCharacteristic_center p h f))

include h in
theorem coveringHausdorff : T2Space E := by
  refine ⟨fun e f hef => ?_⟩
  by_cases hp : p e = p f
  · exact (P202.Topology.covering_to_library h).isSeparatedMap e f hp hef
  · obtain ⟨U,V,hU,hV,he,hf,hUV⟩ := t2_separation hp
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage p.continuous, hV.preimage p.continuous,
      he, hf, Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hUV hx hy)⟩

open Filter in
private lemma liftedCellStructure_open (B : Set E)
    (hB : ∀ n (e : LiftedCell p n), IsOpen (liftedCharacteristic p h e ⁻¹' B)) :
    IsOpen B := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨w, hw, hp⟩ := (P202.Topology.covering_to_library h).isLocalHomeomorph x
  let C := p '' (B ∩ w.source)
  have hC : IsOpen C := by
    apply isClosed_compl_iff.mp
    apply (CWStructure.weak_topology Cᶜ).mpr
    intro n c
    rw [Set.preimage_compl]
    apply IsOpen.isClosed_compl
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨e, ⟨heB, heW⟩, he⟩ := hz
    obtain ⟨L, hL, _⟩ := characteristicLifts p h n c z e he
    obtain ⟨d, _, hd⟩ := liftedCharacteristic_label p h n c L hL.2
    have ho : IsOpen (L ⁻¹' B) := hd ▸ hB n d
    have ho' : IsOpen (L ⁻¹' w.source) := w.open_source.preimage L.continuous
    apply Filter.mem_of_superset ((ho.inter ho').mem_nhds
      (show z ∈ L ⁻¹' B ∩ L ⁻¹' w.source by
        change L z ∈ B ∧ L z ∈ w.source
        rw [hL.1]
        exact ⟨heB, heW⟩))
    intro t ht
    exact ⟨L t, ht, congrArg (fun f : C(Disk n, Y) => f t) hL.2⟩
  have hm : x ∈ w.source ∩ p ⁻¹' C := ⟨hw, ⟨x, ⟨hx,hw⟩,rfl⟩⟩
  apply Filter.mem_of_superset ((w.open_source.inter (hC.preimage p.continuous)).mem_nhds hm)
  rintro y ⟨hy, e, ⟨heB, heW⟩, hye⟩
  have hEq : e = y := w.injOn heW hy ((congrFun hp e).symm.trans
    (hye.trans (congrFun hp y)))
  exact hEq ▸ heB

theorem liftedCellStructure_weak (B : Set E) :
    IsClosed B ↔ ∀ n (e : LiftedCell p n), IsClosed (liftedCharacteristic p h e ⁻¹' B) := by
  refine ⟨fun hB n e => hB.preimage (liftedCharacteristic p h e).continuous, ?_⟩
  intro hB
  apply isOpen_compl_iff.mp
  exact liftedCellStructure_open p h Bᶜ (fun n e => by
    rw [Set.preimage_compl]
    exact (hB n e).isOpen_compl)

/-- For one fixed downstairs cell, only finitely many open lifts are needed
to cover the points in a compact set over that open cell. The compact
pullback of the characteristic disk admits an open cover by the lift graphs. -/
private lemma compact_lifted_cells (K : Set E) (hK : IsCompact K) (n : ℕ) (c : Cell Y n) :
    letI := liftedCellStructure p h
    ∃ F : Finset (LiftedCell p n),
      K ∩ p ⁻¹' openCell Y n c ⊆ ⋃ e ∈ F, openCell E n e := by
  classical
  letI := liftedCellStructure p h
  have : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T : Set (Disk n × E) := {z | p z.2 = characteristic Y n c z.1} ∩ (univ ×ˢ K)
  have ht : IsCompact T :=
    ((isCompact_univ (X := Disk n)).prod hK).inter_left
      (isClosed_eq (p.continuous.comp continuous_snd)
        ((characteristic Y n c).continuous.comp continuous_fst))
  haveI : CompactSpace T := isCompact_iff_compactSpace.mp ht
  let I := {e : LiftedCell p n // baseCell p e = c}
  let U (e : I) : Set T := {z | liftedCharacteristic p h e.val z.val.1 = z.val.2}
  have hu (e : I) : IsOpen (U e) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨chart, hchart, hc⟩ :=
      (P202.Topology.covering_to_library h).isLocalHomeomorph z.val.2
    let f : T → E := fun t => liftedCharacteristic p h e.val t.val.1
    let g : T → E := fun t => t.val.2
    have hf : Continuous f :=
      (liftedCharacteristic p h e.val).continuous.comp (continuous_fst.comp continuous_subtype_val)
    have hg : Continuous g := continuous_snd.comp continuous_subtype_val
    have hz' : z ∈ f ⁻¹' chart.source ∩ g ⁻¹' chart.source := by
      change f z ∈ chart.source ∧ g z ∈ chart.source
      change f z = g z at hz
      exact ⟨hz.symm ▸ hchart, hchart⟩
    apply Filter.mem_of_superset
      ((chart.open_source.preimage hf |>.inter (chart.open_source.preimage hg)).mem_nhds hz')
    intro t htU
    have hL : p.comp (liftedCharacteristic p h e.val) = characteristic Y n c :=
      (liftedCharacteristic_projects p h e.val).trans
        (congrArg (characteristic Y n) e.property)
    have hp' : p (f t) = p (g t) :=
      (congrArg (fun k : C(Disk n, Y) => k t.val.1) hL).trans t.property.1.symm
    exact chart.injOn htU.1 htU.2 ((congrFun hc (f t)).symm.trans
      (hp'.trans (congrFun hc (g t))))
  have hcov : (univ : Set T) ⊆ ⋃ e, U e := by
    intro z _
    obtain ⟨L, hL, _⟩ :=
      characteristicLifts p h n c z.val.1 z.val.2 z.property.1
    obtain ⟨e, he, hchar⟩ := liftedCharacteristic_label p h n c L hL.2
    exact mem_iUnion.mpr ⟨⟨e,he⟩,
      (congrArg (fun k : C(Disk n, E) => k z.val.1) hchar).trans hL.1⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hu hcov
  refine ⟨F.map ⟨Subtype.val, Subtype.val_injective⟩, ?_⟩
  rintro x ⟨hx,z,hzx⟩
  let t : T := ⟨(interiorInclusion n z,x), hzx.symm, mem_univ _, hx⟩
  obtain ⟨e, he⟩ := mem_iUnion.mp (hF (mem_univ t))
  obtain ⟨heF, heU⟩ := mem_iUnion.mp he
  refine mem_iUnion.mpr ⟨e.val, mem_iUnion.mpr
    ⟨Finset.mem_map.mpr ⟨e, heF, rfl⟩, ?_⟩⟩
  exact ⟨z, heU⟩

theorem liftedCellStructure_closureFinite (n : ℕ) (e : LiftedCell p n) :
    letI := liftedCellStructure p h
    ∃ F : Finset (Σ m, LiftedCell p m),
      closedCell E n e ⊆ ⋃ d ∈ F, openCell E d.1 d.2 := by
  classical
  letI := liftedCellStructure p h
  have : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K := closedCell E n e
  have hK : IsCompact K := isCompact_range (liftedCharacteristic p h e).continuous
  obtain ⟨F, hF⟩ := CWStructure.closure_finite n (baseCell p e)
  let G (d : Σ m, Cell Y m) := (compact_lifted_cells p h K hK d.1 d.2).choose
  refine ⟨F.biUnion (fun d => (G d).map ⟨Sigma.mk d.1, fun _ _ hh => eq_of_heq (Sigma.mk.inj_iff.mp hh).2⟩), ?_⟩
  intro x hx
  have hx' : p x ∈ closedCell Y n (baseCell p e) := by
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, (congrArg (fun f : C(Disk n, Y) => f z)
      (liftedCharacteristic_projects p h e)).symm.trans (congrArg p hz)⟩
  obtain ⟨d, hd⟩ := mem_iUnion.mp (hF hx')
  obtain ⟨hdF, hdopen⟩ := mem_iUnion.mp hd
  have hG := (compact_lifted_cells p h K hK d.1 d.2).choose_spec
  obtain ⟨f, hf⟩ := mem_iUnion.mp (hG ⟨hx, hdopen⟩)
  obtain ⟨hfG, hfopen⟩ := mem_iUnion.mp hf
  exact mem_iUnion.mpr ⟨⟨d.1,f⟩, mem_iUnion.mpr
    ⟨Finset.mem_biUnion.mpr ⟨d, hdF, Finset.mem_map.mpr ⟨f, hfG, rfl⟩⟩, hfopen⟩⟩

/-- A covering of a CW space carries the CW structure of lifted characteristic
disks, with the lifted skeleta given by the inverse images of the base skeleta. -/
@[instance_reducible] def liftedCWStructure : CWStructure E := by
  letI := liftedCellStructure p h
  haveI := coveringHausdorff p h
  exact P202.Topology.cwStructureOfWeak (liftedCellStructure_embedding p h)
    (liftedCellStructure_disjoint p h) (liftedCellStructure_cover p h)
    (liftedCellStructure_boundary p h) (liftedCellStructure_closureFinite p h)
    (liftedCellStructure_weak p h)

include h in
/-- Any relative singular chain is contained in the inverse image of some
finite-dimensional base skeleton. The choice depends on the chain. -/
theorem filtration_chainSupport {Q : Type w} [Group Q] (a : Q →* deck p)
    (A : Subcomplex Y) (i : ℤ) (x : (singularChains p a A.carrier).X i) :
    ∃ m, ∃ z : (filtration p a A m).X i,
      (stageToTotalMap p a (skeletonLT Y m) A.carrier).f i z = x := by
  letI := liftedCWStructure p h
  let P := liftedPair p A.carrier
  let π := projection (ordinaryFunctor ℤ ℤ) P
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (π.f i)).mp inferInstance
    (show (ordinary ℤ ℤ P).X i from x)
  obtain ⟨m,b,hb⟩ := P202.Homology.CellularComparison.ordinaryChainSupport E ℤ ℤ i y
  let T := stagePair p (skeletonLT Y m) A.carrier
  let H : P202Specs.CellularChains.skeletalSpace E m ⟶ T.space :=
    TopCat.ofHom ⟨fun z => ⟨z.val, (liftedCellStructure_skeleton p h m) ▸ z.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let b' := ((ordinaryFunctor ℤ ℤ).map H).f i b
  let πT := projection (ordinaryFunctor ℤ ℤ) T
  refine ⟨m,πT.f i b',?_⟩
  let f := stageToTotal p (skeletonLT Y m) A.carrier
  have hn := congrArg (fun k => k.f i b') (projection_map (ordinaryFunctor ℤ ℤ) f)
  change ((integralRelativeFunctor.map f).f i) (πT.f i b') =
    π.f i (((ordinaryFunctor ℤ ℤ).map f.map).f i b') at hn
  change (integralRelativeFunctor.map f).f i (πT.f i b') = x
  have hb' : ((ordinaryFunctor ℤ ℤ).map f.map).f i b' = y := by
    have hcomp : H ≫ f.map = P202Specs.CellularComparison.skeletonToSpace E m := by
      ext z
      rfl
    have hh := congrArg (fun k => k.f i b) ((ordinaryFunctor ℤ ℤ).map_comp H f.map)
    change ((ordinaryFunctor ℤ ℤ).map (H ≫ f.map)).f i b =
      ((ordinaryFunctor ℤ ℤ).map f.map).f i b' at hh
    rw [hcomp] at hh
    exact hh.symm.trans hb
  rw [hn, hb', hy]

end LiftedCells

section LiftedSubcomplex

open P202.Cellular Set
open private cell_selected from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
open private closedCell_in_subcomplex from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.IntegralSkeletalLayers

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y)) [CWStructure Y] (h : Covering p)
variable (A : Subcomplex Y)

private lemma lifted_openCell_projection (n : ℕ) (e : LiftedCell p n) (x : E) :
    letI := liftedCellStructure p h
    x ∈ openCell E n e → p x ∈ openCell Y n (baseCell p e) := by
  letI := liftedCellStructure p h
  rintro ⟨z,hz⟩
  exact ⟨z,(congrFun (liftedInterior_projection p h n e) z).symm.trans (congrArg p hz)⟩

private lemma selected_lifted_cells :
    letI := liftedCellStructure p h
    (⋃ n : ℕ, ⋃ e : {e : LiftedCell p n // baseCell p e ∈ A.cells n}, openCell E n e.val) =
      p ⁻¹' A.carrier := by
  letI := liftedCellStructure p h
  ext x
  constructor
  · intro hx
    obtain ⟨n,e,he⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n,⟨baseCell p e.val,e.property⟩,
      lifted_openCell_projection p h n e.val x he⟩
  · intro hx
    have hw : x ∈ ⋃ n : ℕ, ⋃ e : LiftedCell p n, openCell E n e := by
      rw [liftedCellStructure_cover p h]
      trivial
    obtain ⟨n,e,he⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨n,⟨e,cell_selected hx (lifted_openCell_projection p h n e x he)⟩,he⟩

/-- Take precisely the lifts of the selected cells of a subcomplex. -/
def liftedSubcomplex :
    letI := liftedCWStructure p h
    Subcomplex E := by
  letI := liftedCWStructure p h
  refine ⟨fun n => {e | baseCell p e ∈ A.cells n}, ?_⟩
  intro n e he
  change closure (openCell E n e) ⊆
    ⋃ m : ℕ, ⋃ d : {d : LiftedCell p m // baseCell p d ∈ A.cells m}, openCell E m d.val
  rw [selected_lifted_cells p h A, P202.Topology.closureOpenCell]
  rintro _ ⟨z,rfl⟩
  have hp := congrArg (fun f : C(Disk n,Y) => f z) (liftedCharacteristic_projects p h e)
  change p (liftedCharacteristic p h e z) ∈ A.carrier
  rw [show p (liftedCharacteristic p h e z) = characteristic Y n (baseCell p e) z from hp]
  exact closedCell_in_subcomplex A ⟨baseCell p e,he⟩ ⟨z,rfl⟩

theorem liftedSubcomplex_carrier :
    letI := liftedCWStructure p h
    (liftedSubcomplex p h A).carrier = p ⁻¹' A.carrier :=
  selected_lifted_cells p h A

/-- Deck transformations act on lifted cells by applying the deck map
to the center of the chosen characteristic disk. -/
def deckLiftedCell (d : deck p) {n : ℕ} (e : LiftedCell p n) : LiftedCell p n :=
  ⟨d.val e.val, ⟨baseCell p e, (deck_projection p d e.val).trans (baseCell_center p e)⟩⟩

theorem deckLiftedCell_base (d : deck p) {n : ℕ} (e : LiftedCell p n) :
    baseCell p (deckLiftedCell p d e) = baseCell p e :=
  center_injective n ((baseCell_center p (deckLiftedCell p d e)).symm.trans
    ((deck_projection p d e.val).trans (baseCell_center p e)))

theorem liftedCharacteristic_deck (d : deck p) {n : ℕ} (e : LiftedCell p n) :
    liftedCharacteristic p h (deckLiftedCell p d e) =
      (⟨d.val, d.val.continuous⟩ : C(E,E)).comp (liftedCharacteristic p h e) := by
  refine disk_lift_eq p h ?_ (diskCenter n) ?_
  · rw [liftedCharacteristic_projects, deckLiftedCell_base]
    ext z
    exact ((deck_projection p d (liftedCharacteristic p h e z)).trans
      (congrArg (fun f : C(Disk n,Y) => f z) (liftedCharacteristic_projects p h e))).symm
  · rw [liftedCharacteristic_center]
    change d.val e.val = d.val (liftedCharacteristic p h e (diskCenter n))
    rw [liftedCharacteristic_center]

theorem liftedCell_torsor {Q : Type w} [Group Q] (a : Q →* deck p)
    (ha : IsRegular p a) {n : ℕ} (e f : LiftedCell p n)
    (hf : baseCell p e = baseCell p f) : ∃! q : Q, deckLiftedCell p (a q) e = f := by
  let t := characteristic Y n (baseCell p e) (diskCenter n)
  have hpt : p f.val = t :=
    (baseCell_center p f).trans (congrArg (fun c => characteristic Y n c (diskCenter n)) hf.symm)
  obtain ⟨q,hq,hu⟩ := ha.2 t ⟨e.val,baseCell_center p e⟩ ⟨f.val,hpt⟩
  refine ⟨q, Subtype.ext (congrArg (fun z : Fiber p t => z.val) hq), ?_⟩
  intro r hr
  exact hu r (Subtype.ext (congrArg (fun z : LiftedCell p n => z.val) hr))

end LiftedSubcomplex

section ForgetLiftedLayer

open Set P202.Cellular P202Specs.CellularChains
open IntegralSkeletalLayers (skeletalSubcomplexPair skeletalSubcomplexInclusion integralSkeletalLayer)

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y)) [CWStructure Y] (h : Covering p)
variable {Q : Type w} [Group Q] (a : Q →* deck p)
variable (A : Subcomplex Y)

private abbrev liftStage (m : ℕ) : Pair.{v} :=
  letI := liftedCWStructure p h
  skeletalSubcomplexPair E (liftedSubcomplex p h A) m

private abbrev liftStageInclusion (m : ℕ) : liftStage p h A m ⟶ liftStage p h A (m+1) :=
  letI := liftedCWStructure p h
  skeletalSubcomplexInclusion E (liftedSubcomplex p h A) m

private def liftStageIso (m : ℕ) :
    stagePair p (skeletonLT Y m) A.carrier ≅ liftStage p h A m := by
  letI := liftedCWStructure p h
  let e := Homeomorph.setCongr (liftedCellStructure_skeleton p h m).symm
  refine P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ e (fun x => ?_)
  change p x.val ∈ A.carrier ↔ x.val ∈ (liftedSubcomplex p h A).carrier
  rw [liftedSubcomplex_carrier]
  rfl

private def stageOrdinaryIso (m : ℕ) :
    (forgetComplex (Q := Q)).obj (filtration p a A m) ≅
      integralRelativeFunctor.obj (liftStage p h A m) :=
  stageIntegralIso p a A (skeletonLT Y m) ≪≫ integralRelativeFunctor.mapIso (liftStageIso p h A m)

private lemma stageOrdinaryIso_natural (m : ℕ) :
    (forgetComplex (Q := Q)).map (cellularSequence p a A m).f ≫
        (stageOrdinaryIso p h a A (m+1)).hom =
      (stageOrdinaryIso p h a A m).hom ≫ integralRelativeFunctor.map (liftStageInclusion p h A m) := by
  let s := skeletonLT_subset Y (Nat.le_succ m)
  let f := stageInclusion p s A.carrier
  have hs : f ≫ (liftStageIso p h A (m+1)).hom =
    (liftStageIso p h A m).hom ≫ liftStageInclusion p h A m := by
    apply PairMap.ext
    ext x
    rfl
  have h₁ : (forgetComplex (Q := Q)).map (stageMap p a s A.carrier) ≫
      (stageIntegralIso p a A (skeletonLT Y (m+1))).hom =
    (stageIntegralIso p a A (skeletonLT Y m)).hom ≫ integralRelativeFunctor.map f := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  change (forgetComplex (Q := Q)).map (stageMap p a s A.carrier) ≫
      (stageOrdinaryIso p h a A (m+1)).hom = _
  simp only [stageOrdinaryIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc ((forgetComplex (Q := Q)).map (stageMap p a s A.carrier)), h₁,
    Category.assoc, ← Functor.map_comp, hs, Functor.map_comp]

/-- Scalar restriction identifies the layer with the integral relative layer
on the actual lifted CW pair. The map is induced by the skeletal inclusions. -/
def layerIntegralIso (m : ℕ) :
    letI := liftedCWStructure p h
    (forgetComplex (Q := Q)).obj (layer p a A m) ≅ integralSkeletalLayer E (liftedSubcomplex p h A) m :=
  PreservesCokernel.iso (forgetComplex (Q := Q)) (cellularSequence p a A m).f ≪≫
    cokernel.mapIso _ _ (stageOrdinaryIso p h a A m) (stageOrdinaryIso p h a A (m+1))
      (stageOrdinaryIso_natural p h a A m)

theorem layerIntegralIso_projection (m : ℕ) :
    (forgetComplex (Q := Q)).map (cellularSequence p a A m).g ≫ (layerIntegralIso p h a A m).hom =
      (stageOrdinaryIso p h a A (m+1)).hom ≫
        cokernel.π (integralRelativeFunctor.map (liftStageInclusion p h A m)) := by
  change (forgetComplex (Q := Q)).map (cokernel.π (cellularSequence p a A m).f) ≫
    (layerIntegralIso p h a A m).hom = _
  rw [layerIntegralIso, Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom]
  simp only [cokernel.mapIso_hom, cokernel.π_desc]

/-- The comparison of layers carries the relative singular chain map of
each lifted disk to the relative singular chain map of the corresponding
cell of the lifted CW structure. -/
theorem layerIntegralIso_disk (n : ℕ) (d : LiftedCell p n)
    (F : letI := liftedCWStructure p h
      ordinary ℤ ℤ (referenceDiskPair.{v} n) ⟶ integralSkeletalLayer E (liftedSubcomplex p h A) n)
    (hF : letI := liftedCWStructure p h
      projection (ordinaryFunctor ℤ ℤ) (referenceDiskPair.{v} n) ≫ F =
        (ordinaryFunctor ℤ ℤ).map
          (characteristicPairMap (X := E) n d).map ≫
        projection (ordinaryFunctor ℤ ℤ) (liftStage p h A (n+1)) ≫
          cokernel.π (integralRelativeFunctor.map (liftStageInclusion p h A n))) :
    liftedDiskToLayer p a A n (baseCell p d) (liftedCharacteristic p h d)
      (liftedCharacteristic_projects p h d) ≫ (layerIntegralIso p h a A n).hom = F := by
  letI := liftedCWStructure p h
  let S := skeletonLT Y (n+1)
  let γ := (liftStageIso p h A (n+1)).hom
  let f := characteristicToStage p A n (baseCell p d) (liftedCharacteristic p h d)
    (liftedCharacteristic_projects p h d)
  have hf : f ≫ γ.map = (characteristicPairMap (X := E) n d).map := by
    ext z
    rfl
  let P := stagePair p S A.carrier
  let D := referenceDiskPair.{v} n
  let π := projection (ordinaryFunctor ℤ ℤ) D
  have hπ : π ≫ liftedDiskToLayer p a A n (baseCell p d) (liftedCharacteristic p h d)
      (liftedCharacteristic_projects p h d) =
    absoluteDiskToLayer p a A n (baseCell p d) (liftedCharacteristic p h d)
      (liftedCharacteristic_projects p h d) :=
    cokernel.π_desc _ _ _
  apply (cancel_epi π).mp
  rw [← Category.assoc, hπ]
  change absoluteDiskToLayer p a A n (baseCell p d) (liftedCharacteristic p h d)
      (liftedCharacteristic_projects p h d) ≫ _ = π ≫ F
  rw [hF]
  unfold absoluteDiskToLayer
  simp only [Category.assoc, layerIntegralIso_projection, stageOrdinaryIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.inv_hom_id_assoc]
  have hp : projection (ordinaryFunctor ℤ ℤ) P ≫ integralRelativeFunctor.map γ =
      (ordinaryFunctor ℤ ℤ).map γ.map ≫
        projection (ordinaryFunctor ℤ ℤ) (liftStage p h A (n+1)) :=
    projection_map (ordinaryFunctor ℤ ℤ) γ
  rw [← Category.assoc (projection (ordinaryFunctor ℤ ℤ) P), hp]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hf]

private def layerIntegralHomologyIso (m : ℕ) (i : ℤ) :
    letI := liftedCWStructure p h
    (ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])).obj ((layer p a A m).homology i) ≅
      (integralSkeletalLayer E (liftedSubcomplex p h A) m).homology i :=
  (integralHomologyIso (layer p a A m) i).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ i).mapIso (layerIntegralIso p h a A m)

include h in
private theorem characteristicLiftFamily (n : ℕ) :
    ∃ L : {c : Cell Y n // c ∉ A.cells n} → C(Disk n,E),
      ∀ c, p.comp (L c) = characteristic Y n c.val := by
  have he (c : {c : Cell Y n // c ∉ A.cells n}) :
      ∃ L : C(Disk n,E), p.comp L = characteristic Y n c.val := by
    obtain ⟨e,he⟩ := h.1 (characteristic Y n c.val (diskCenter n))
    obtain ⟨L,hL,_⟩ := characteristicLifts p h n c.val (diskCenter n) e he
    exact ⟨L,hL.2⟩
  exact ⟨fun c => (he c).choose, fun c => (he c).choose_spec⟩

/-- Transfer the ordinary skeletal layer calculation to the free group-ring
basis by identifying the orbit of each chosen lifted characteristic disk. -/
theorem cellularLayers : CellularLayers.{u,v,w} := by
  classical
  intro Y E p Q _ a hp _ A n
  let h := hp.1
  letI := liftedCWStructure p h
  let B := liftedSubcomplex p h A
  have hc := IntegralSkeletalLayers.integralLayerCalculation E B n
  refine ⟨?_, characteristicLiftFamily p h A n, ?_⟩
  · intro g L hL
    let I := {c : Cell Y n // c ∉ A.cells n}
    let J := {d : LiftedCell p n // baseCell p d ∉ A.cells n}
    let W := (cellularChains p a A).X n
    obtain ⟨b,hb⟩ := hc.1 g
    let H := layerIntegralHomologyIso p h a A n (n : ℤ)
    let b' : Module.Basis J ℤ ((ModuleCat.restrictScalars (Int.castRingHom ℤ[Q])).obj W) :=
      b.map H.symm.toLinearEquiv
    have hb' (d : J) :
        b' d = characteristicClass p a A n (baseCell p d.val) (liftedCharacteristic p h d.val)
          (liftedCharacteristic_projects p h d.val) (g 1) := by
      obtain ⟨F,hF,hbF⟩ := hb d
      have hα := layerIntegralIso_disk p h a A n d.val F hF
      apply H.toLinearEquiv.injective
      change H.hom (H.inv (b d)) =
        H.hom (characteristicClass p a A n (baseCell p d.val) (liftedCharacteristic p h d.val)
          (liftedCharacteristic_projects p h d.val) (g 1))
      rw [Iso.inv_hom_id_apply, hbF]
      change _ = (homologyMap (layerIntegralIso p h a A n).hom (n : ℤ))
        ((integralHomologyIso (layer p a A n) (n : ℤ)).inv
          (characteristicClass p a A n (baseCell p d.val) (liftedCharacteristic p h d.val)
            (liftedCharacteristic_projects p h d.val) (g 1)))
      unfold characteristicClass
      rw [Iso.hom_inv_id_apply, ← ModuleCat.comp_apply, ← homologyMap_comp, hα]
    let e (c : I) := (liftedCharacteristic_label p h n c.val (L c) (hL c)).choose
    have he (c : I) : baseCell p (e c) = c.val ∧ liftedCharacteristic p h (e c) = L c :=
      (liftedCharacteristic_label p h n c.val (L c) (hL c)).choose_spec
    let proj (d : J) : I := ⟨baseCell p d.val, d.property⟩
    let φ (z : Σ _ : I, Q) : J := ⟨deckLiftedCell p (a z.2) (e z.1), by
      rw [deckLiftedCell_base, (he z.1).1]
      exact z.1.property⟩
    have hφ (z : Σ _ : I, Q) : proj (φ z) = z.1 :=
      Subtype.ext ((deckLiftedCell_base p (a z.2) (e z.1)).trans (he z.1).1)
    have hbij : Function.Bijective φ := by
      constructor
      · rintro ⟨c,q⟩ ⟨c',r⟩ hqr
        have hcc' : c = c' := (hφ ⟨c,q⟩).symm.trans
          ((congrArg proj hqr).trans (hφ ⟨c',r⟩))
        subst c'
        obtain ⟨_,_,hu⟩ := liftedCell_torsor p a hp (e c) (φ ⟨c,q⟩).val
          (deckLiftedCell_base p (a q) (e c)).symm
        have eq : q = r := (hu q rfl).trans
          (hu r (congrArg (fun d : J => d.val) hqr).symm).symm
        subst r
        rfl
      · intro d
        obtain ⟨q,hq,_⟩ := liftedCell_torsor p a hp (e (proj d)) d.val (he (proj d)).1
        exact ⟨⟨proj d,q⟩,Subtype.ext hq⟩
    let x (c : I) : W := characteristicClass p a A n c.val (L c) (hL c) (g 1)
    obtain ⟨b'',hb''⟩ := groupRingBasisOfTranslates W b' (Equiv.ofBijective φ hbij) x (by
      intro c q
      change b' (φ ⟨c,q⟩) = _
      rw [hb']
      have hbase := (he c).1
      have hd := deckLiftedCell_base p (a q) (e c)
      have hl := liftedCharacteristic_deck p h (a q) (e c)
      have hx : x c = characteristicClass p a A n (baseCell p (e c)) (liftedCharacteristic p h (e c))
          (liftedCharacteristic_projects p h (e c)) (g 1) := by
        exact characteristicClass_congr p a A n hbase.symm (he c).2.symm _ _ _
      rw [hx]
      calc
        _ = characteristicClass p a A n (baseCell p (e c)) (translateLift p a q (liftedCharacteristic p h (e c)))
              (translateLift_projects p a q (baseCell p (e c)) _ (liftedCharacteristic_projects p h (e c)))
              (g 1) := characteristicClass_congr p a A n hd hl _ _ _
        _ = _ := characteristicClass_translate p a A q n (baseCell p (e c)) _
          (liftedCharacteristic_projects p h (e c)) (g 1))
    exact ⟨b'',fun c => (hb'' c).symm ▸ characteristicClass_spec p a A n c.val (L c) (hL c) (g 1)⟩
  · intro j hj
    have hz := (layerIntegralHomologyIso p h a A n j).isZero_iff.mpr (hc.2 j hj)
    have hs := ModuleCat.isZero_iff_subsingleton.mp hz
    exact ModuleCat.isZero_iff_subsingleton.mpr hs

end ForgetLiftedLayer

section FiltrationProperties

open P202.Cellular

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
variable {Q : Type w} [Group Q] (a : Q →* deck p)

/-- The equivariant relative singular complex has zero groups below degree zero. -/
theorem singularChains_negative (A : Set Y) (n : ℤ) (hn : n < 0) :
    IsZero ((singularChains p a A).X n) := by
  have hs : Subsingleton ((ordinary ℤ ℤ (liftedPair p A)).X n) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (liftedPair p A) n hn).1
  exact ModuleCat.isZero_iff_subsingleton.mpr hs

theorem singularChains_projective (hp : IsRegular p a) (A : Set Y) (i : ℤ) :
    Projective ((singularChains p a A).X i) := by
  cases i with
  | ofNat n =>
    obtain ⟨b,_⟩ := singularFree p a hp A n
    haveI : Module.Projective ℤ[Q] ((singularChains p a A).X (n : ℤ)) :=
      Module.Projective.of_basis b
    exact inferInstance
  | negSucc n =>
    exact (singularChains_negative p a A _ (by omega)).projective

theorem filtration_zero [CWStructure Y] (A : Subcomplex Y) (i : ℤ) :
    IsZero ((filtration p a A 0).X i) := by
  let P := stagePair p (skeletonLT Y 0) A.carrier
  haveI : IsEmpty P.space := ⟨fun x => by
    have hx := x.property
    change p x.val ∈ skeletonLT Y 0 at hx
    simpa [skeletonLT] using hx⟩
  have hz : IsZero ((ordinary ℤ ℤ P).X i) :=
    P202.RelativeSingularChains.relative_isZero_of_middle_isZero (ordinaryFunctor ℤ ℤ) P i
      (P202.SingularDegreeZero.emptyOrdinaryX ℤ ℤ P.space i)
  have hs : Subsingleton ((ordinary ℤ ℤ P).X i) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact ModuleCat.isZero_iff_subsingleton.mpr hs

end FiltrationProperties

section ProjectiveComparison

private def degreeInclusion : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun n => (n : ℤ))
    (by intro i j h; change (i : ℤ) = (j : ℤ) at h; exact_mod_cast h)
    (by intro i j; change j + 1 = i ↔ (j : ℤ) + 1 = i; omega)

private instance : degreeInclusion.IsRelIff := by
  unfold degreeInclusion
  infer_instance

private lemma degreeInclusion_apply (n : ℕ) : degreeInclusion.f n = (n : ℤ) := rfl

variable {C : Type*} [Category* C] [Abelian C]

private def nonnegativeIsoAt (K : ChainComplex C ℤ)
    (hK : ∀ i : ℤ, i < 0 → IsZero (K.X i)) (i : ℤ) :
    (K.stupidTrunc degreeInclusion).X i ≅ K.X i := by
  cases i with
  | ofNat n => exact K.stupidTruncXIso degreeInclusion (degreeInclusion_apply n)
  | negSucc n =>
    exact (K.isZero_stupidTrunc_X degreeInclusion _ (fun m hm => by
      rw [degreeInclusion_apply] at hm
      omega)).iso (hK _ (by omega))

private def nonnegativeIso (K : ChainComplex C ℤ)
    (hK : ∀ i : ℤ, i < 0 → IsZero (K.X i)) :
    K.stupidTrunc degreeInclusion ≅ K :=
  Hom.isoOfComponents (nonnegativeIsoAt K hK) (by
    intro i j hij
    cases i with
    | negSucc i =>
      exact (K.isZero_stupidTrunc_X degreeInclusion _ (fun m hm => by
        rw [degreeInclusion_apply] at hm
        omega)).eq_of_src _ _
    | ofNat i =>
      cases j with
      | negSucc j => exact (hK _ (by omega)).eq_of_tgt _ _
      | ofNat j =>
        change (K.stupidTruncXIso degreeInclusion (degreeInclusion_apply i)).hom ≫ K.d _ _ =
          (K.stupidTrunc degreeInclusion).d (i : ℤ) (j : ℤ) ≫
            (K.stupidTruncXIso degreeInclusion (degreeInclusion_apply j)).hom
        unfold HomologicalComplex.stupidTruncXIso HomologicalComplex.stupidTrunc
        rw [HomologicalComplex.extend_d_eq _ _ (degreeInclusion_apply i) (degreeInclusion_apply j),
          Iso.trans_hom, Iso.trans_hom]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        simp only [degreeInclusion_apply, eqToIso.hom, eqToHom_refl, Category.id_comp,
          Category.comp_id, HomologicalComplex.restriction_d])

private lemma nonnegativeIso_natural {K L : ChainComplex C ℤ} (f : K ⟶ L)
    (hK : ∀ i : ℤ, i < 0 → IsZero (K.X i))
    (hL : ∀ i : ℤ, i < 0 → IsZero (L.X i)) :
    stupidTruncMap f degreeInclusion ≫ (nonnegativeIso L hL).hom =
      (nonnegativeIso K hK).hom ≫ f := by
  ext i : 1
  cases i with
  | ofNat i =>
    exact stupidTruncMap_stupidTruncXIso_hom f _ (degreeInclusion_apply i)
  | negSucc i =>
    exact (hL _ (by omega)).eq_of_tgt _ _

/-- A quasi-isomorphism of nonnegative projective chain complexes is preserved
by any additive functor. In particular a right tensor needs no flatness
hypothesis for such a comparison map. -/
theorem mapQuasiIso_of_projectives {K L : ChainComplex C ℤ} (f : K ⟶ L)
    (hK : ∀ i : ℤ, i < 0 → IsZero (K.X i))
    (hL : ∀ i : ℤ, i < 0 → IsZero (L.X i))
    (pK : ∀ n : ℕ, Projective (K.X (n : ℤ)))
    (pL : ∀ n : ℕ, Projective (L.X (n : ℤ)))
    (hf : QuasiIso f) {D : Type*} [Category* D] [Abelian D]
    (G : C ⥤ D) [G.Additive] :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.down ℤ)).map f) := by
  let e := degreeInclusion
  let r := restrictionMap f e
  have hq : QuasiIso (extendMap r e) := by
    have hIso : Arrow.mk (extendMap r e) ≅ Arrow.mk f :=
      Arrow.isoMk (nonnegativeIso K hK) (nonnegativeIso L hL) (nonnegativeIso_natural f hK hL).symm
    exact (quasiIso_iff_of_arrow_mk_iso _ _ hIso).mpr hf
  haveI : ∀ i, Projective ((K.restriction e).X i) := fun i =>
    (pK i).of_iso (K.restrictionXIso e (degreeInclusion_apply i)).symm
  haveI : ∀ i, Projective ((L.restriction e).X i) := fun i =>
    (pL i).of_iso (L.restrictionXIso e (degreeInclusion_apply i)).symm
  have hH := (ChainComplex.quasiIso_iff_of_projective r).mp ((quasiIso_extendMap_iff r e).mp hq)
  have hH' := (homotopyEquivalences_extendMap_iff r e).mpr hH
  have hg := G.homotopyEquivalences_mapHomologicalComplex_map (extendMap r e) hH'
  let H := G.mapHomologicalComplex (ComplexShape.down ℤ)
  have hIso : Arrow.mk (H.map (extendMap r e)) ≅ Arrow.mk (H.map f) :=
    Arrow.isoMk (H.mapIso (nonnegativeIso K hK)) (H.mapIso (nonnegativeIso L hL)) (by
      change H.map (nonnegativeIso K hK).hom ≫ H.map f =
        H.map (stupidTruncMap f degreeInclusion) ≫ H.map (nonnegativeIso L hL).hom
      rw [← H.map_comp, ← H.map_comp, nonnegativeIso_natural f hK hL])
  exact (quasiIso_iff_of_arrow_mk_iso _ _ hIso).mp
    (homotopyEquivalences_le_quasiIso D _ _ hg)

end ProjectiveComparison

/-- The comparison before applying local coefficients. The degreewise
representatives express the identity on the relative skeletal homology. -/
def EquivariantComparison : Prop :=
  ∀ {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
    {Q : Type w} [Group Q] (a : Q →* deck p), IsRegular p a →
    ∀ [P202.Cellular.CWStructure Y] (A : P202.Cellular.Subcomplex Y),
    ∃ F : cellularIntegralGraded p a A ⟶ singularChains p a A.carrier,
      (∀ n : ℕ, ∃ lift : (cellularChains p a A).X n ⟶
          (filtration p a A (n + 1)).X (n : ℤ),
        F.f (n : ℤ) = (cellularDegreeIso p a A n).hom ≫ lift ≫
          (stageToTotalMap p a (P202.Cellular.skeletonLT Y (n + 1)) A.carrier).f (n : ℤ) ∧
        ∃ z : (cellularChains p a A).X n ⟶ (layer p a A n).cycles (n : ℤ),
          z ≫ (layer p a A n).iCycles (n : ℤ) =
            lift ≫ (cellularSequence p a A n).g.f (n : ℤ) ∧
          z ≫ (layer p a A n).homologyπ (n : ℤ) = 𝟙 _) ∧ QuasiIso F

section FilteredComparison

open P202.Cellular P202Specs.CellularChains
open FilteredChainComparisonSpec

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y))
variable {Q : Type w} [Group Q] (a : Q →* deck p)
variable [CWStructure Y] (A : Subcomplex Y)

private def coverFiltration (h : Covering p) : Filtration (singularChains p a A.carrier) where
  stage := filtration p a A
  step n := stageMap p a (skeletonLT_subset Y (Nat.le_succ n)) A.carrier
  incl n := stageToTotalMap p a (skeletonLT Y n) A.carrier
  step_incl n := stageMap_comp_toTotal p a (skeletonLT_subset Y (Nat.le_succ n)) A.carrier
  step_injective n := stageMap_injective p a (skeletonLT_subset Y (Nat.le_succ n)) A.carrier
  incl_injective n := stageToTotalMap_injective p a (skeletonLT Y n) A.carrier
  exhaustive := filtration_chainSupport p h a A
  zero_stage := filtration_zero p a A
  negative := singularChains_negative p a A.carrier

private theorem coverFiltration_boundary (h : Covering p) (n : ℕ) :
    (coverFiltration p a A h).boundary n = cellularBoundary p a A n := by
  change _ = CoverHomologySpec.cellularBoundary p a A n
  unfold CoverHomologySpec.cellularBoundary CoverHomologySpec.cellularConnecting
  rw [dite_eq_left (cellularExact p a A (n + 1))]
  rfl

/-- The abstract filtered complex has the same cellular groups and the same
connecting differential as the complex defined from the cover. -/
private def coverCellularIso (h : Covering p) :
    cellularChains p a A ≅ (coverFiltration p a A h).cellular :=
  Hom.isoOfComponents (fun n => Iso.refl ((cellularChains p a A).X n)) (by
    intro i j hij
    change j + 1 = i at hij
    subst i
    simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id, Filtration.cellular,
      CoverHomologySpec.cellularChains, ChainComplex.of_d] using
      coverFiltration_boundary p a A h j)

private def coverCellularIntIso (h : Covering p) :
    cellularIntegralGraded p a A ≅ (coverFiltration p a A h).cellularInt :=
  ((degreeEmbedding 0).extendFunctor (ModuleCat.{v} ℤ[Q])).mapIso (coverCellularIso p a A h)

private theorem coverCellularIntIso_degree (h : Covering p) (n : ℕ) :
    (coverCellularIntIso p a A h).hom.f (n : ℤ) ≫ ((coverFiltration p a A h).degreeIso n).hom =
      (cellularDegreeIso p a A n).hom := by
  have hn : (degreeEmbedding 0).f n = (n : ℤ) := by
    change (0 : ℤ) + n = n
    simp
  change (extendMap (coverCellularIso p a A h).hom (degreeEmbedding 0)).f (n : ℤ) ≫
    ((coverFiltration p a A h).degreeIso n).hom = (cellularDegreeIso p a A n).hom
  rw [extendMap_f _ _ hn]
  change (cellularDegreeIso p a A n).hom ≫ 𝟙 _ ≫
      ((coverFiltration p a A h).degreeIso n).inv ≫
        ((coverFiltration p a A h).degreeIso n).hom = _
  simp

private theorem cellularProjective (h : IsRegular p a) (n : ℕ) :
    Module.Projective ℤ[Q] ((cellularChains p a A).X n) := by
  obtain ⟨g⟩ := (P202.Homology.DiskBridge.referenceDiskHomology ℤ ℤ n n).1 rfl
  obtain ⟨hBasis, ⟨L, hL⟩, _⟩ := cellularLayers p a h A n
  obtain ⟨b, _⟩ := hBasis g.symm L hL
  exact Module.Projective.of_basis b

theorem equivariantComparison : EquivariantComparison.{u,v,w} := by
  intro Y E p Q _ a hp _ A
  let T := coverFiltration p a A hp.1
  obtain ⟨F, hF, hq⟩ := FilteredChainComparison.comparison T
    (fun n => (cellularLayers p a hp A n).2.2) (cellularProjective p a A hp)
  let e := coverCellularIntIso p a A hp.1
  refine ⟨e.hom ≫ F, ?_, inferInstance⟩
  intro n
  obtain ⟨lift, hLift, z, hz, hClass⟩ := hF n
  refine ⟨lift, ?_, z, hz, hClass⟩
  change e.hom.f (n : ℤ) ≫ F.f (n : ℤ) = _
  rw [hLift, ← Category.assoc, coverCellularIntIso_degree]
  rfl

end FilteredComparison

theorem localComparison : LocalComparison.{u,v,w,t} := by
  intro Y E p Q _ a hp _ A
  obtain ⟨F, hF, hq⟩ := equivariantComparison p a hp A
  refine ⟨F, hF, ?_⟩
  intro M _ _
  apply mapQuasiIso_of_projectives F _ (singularChains_negative p a A.carrier) _
    (fun n => singularChains_projective p a hp A.carrier n) hq (rightTensor ℤ[Q] M)
  · intro i hi
    exact HomologicalComplex.isZero_extend_X _ _ _ (fun n hn => by
      change (0 : ℤ) + n = i at hn
      omega)
  · intro n
    have : Module.Projective ℤ[Q] ((cellularChains p a A).X n) :=
      cellularProjective p a A hp n
    have hP : Projective ((cellularChains p a A).X n) := inferInstance
    exact hP.of_iso (cellularDegreeIso p a A n).symm

theorem localHomologyComparison : LocalHomologyComparison.{u,v,w,t} := by
  intro Y E p Q _ a hp _ A M _ _ i
  obtain ⟨F, _, hF⟩ := localComparison p a hp A
  have := hF M
  exact ⟨asIso (homologyMap
    (((rightTensor ℤ[Q] M).mapHomologicalComplex (ComplexShape.down ℤ)).map F) i)⟩

end KTheoryFoundations.CoverHomology
