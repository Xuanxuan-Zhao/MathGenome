import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatPullbackOfChowProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOnChow
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowMovingLemma
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.SerreFlatTransfer
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.FlatPullbackOfChowProducts

open ChowCycleSpecs
open Specs.SchemeFoundations.FlatPullbackOfChowProducts
open Specs.SchemeFoundations.ChowIntersectionRing

open private fibre_stalk_ker from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
open private pointDim_add_coheight from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private pointDim_residue_trdeg pointDim_add_fiber eq_of_generic_specializes
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations quotientPull)
open Specs.SchemeFoundations.CartierRestrictionOfCycles (noetherianSource)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (flatTorBaseChangeEquiv)
open P103.Ch11.ExtTorDefinitions (resolutionFamily)

open private support_pullback supportDim_le_of_pointDim_le pointDim_preimage_le
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private torCongr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntersectionDiagonalTor
open private moduleCycle_eq_of_stalkLength from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatCycleFunctoriality
open private properIn_iff_dim range_reducedClosureι reducedClosure_moduleSupport
  reducedClosure_moduleSupport_dim
  cycleProductLeft cycleProductRight addHom_eq_on_cycle
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections

set_option linter.style.haveILetI false

attribute [local instance] specializationOrder

/-- At a generic point of a fibre the local fibre has Krull dimension zero. -/
private theorem fibre_generic_stalk_dimension {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Flat f] (y : Y) (z : f.fiber y) (hz : z ∈ genericPoints (f.fiber y)) :
    ringKrullDim (X.presheaf.stalk (f.fiberι y z)) = ringKrullDim (Y.presheaf.stalk y) := by
  let x := f.fiberι y z
  let h : f x = y := (f.fiberHomeo y z).property
  let A := Y.presheaf.stalk y
  let B := X.presheaf.stalk x
  let C := (f.fiber y).presheaf.stalk z
  let α := Y.presheaf.stalkCongr (Inseparable.of_eq h.symm)
  let φ : A ⟶ B := α.hom ≫ f.stalkMap x
  let ψ : B ⟶ C := (f.fiberι y).stalkMap z
  have hc : ringKrullDim C = 0 := by
    rw [ringKrullDim_stalk_eq_coheight]
    have hzero : Order.coheight z = 0 := Order.coheight_eq_zero.mpr fun w hw =>
      (eq_of_generic_specializes hz hw).le
    rw [hzero]
    rfl
  let I := (IsLocalRing.maximalIdeal A).map φ.hom
  have hker : RingHom.ker ψ.hom = I := fibre_stalk_ker f y z
  have hquot : ringKrullDim (B ⧸ I) = 0 := by
    rw [← hker, ringKrullDim_eq_of_ringEquiv
      (ψ.hom.quotientKerEquivOfSurjective ((f.fiberι y).stalkMap_surjective z))]
    exact hc
  letI : Algebra A B := φ.hom.toAlgebra
  haveI : IsLocalHom α.hom.hom :=
    IsLocalHom.of_surjective _ α.commRingCatIsoToRingEquiv.surjective
  haveI : IsLocalHom φ.hom := by
    change IsLocalHom ((f.stalkMap x).hom.comp α.hom.hom)
    exact RingHom.isLocalHom_comp _ _
  haveI : Module.Flat A B :=
    (RingHom.Flat.of_bijective α.commRingCatIsoToRingEquiv.bijective).comp (Flat.stalkMap f x)
  have hh := (AdvCommAlg.CohenMacaulay.SerreFlatTransfer.flatLocal_ring_formulas A B).1
  change ringKrullDim B = ringKrullDim A + ringKrullDim (B ⧸ I) at hh
  rwa [hquot, add_zero] at hh

theorem pureRelativeDimension_conditional : pureRelativeDimensionType.{u} := by
  intro k _ _ X Y _ _ p q _ _ hp hq f _ hcomm nx ny hx hy
  letI : IsProper p := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  letI : IsProper q := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  letI : IsProper (f ≫ q) := hcomm.symm ▸ ‹IsProper p›
  letI : IsProper f := IsProper.of_comp f q
  letI := noetherianSource q
  letI := noetherianSource f
  have fibre_dim (x : X) (hz : f.asFiber x ∈ genericPoints (f.fiber (f x))) :
      ∃ m : ℕ, ny + m = nx ∧ pointDim (f.asFiber x) = (m : WithBot ℕ∞) := by
    obtain ⟨a, b, ha, hb, hab⟩ := pointDim_add_coheight (f ≫ q) nx hx x
    obtain ⟨c, d, hc, hd, hcd⟩ := pointDim_add_coheight q ny hy (f x)
    have hbd := fibre_generic_stalk_dimension f (f x) (f.asFiber x) hz
    rw [f.fiberι_asFiber] at hbd
    rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hb, hd] at hbd
    have hbd' : b = d := by exact_mod_cast hbd
    let s := f.fiberToSpecResidueField (f x)
    haveI : LocallyOfFiniteType s := by
      change LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField (f x)))
      infer_instance
    haveI : QuasiCompact s := by
      change QuasiCompact (Limits.pullback.snd f (Y.fromSpecResidueField (f x)))
      infer_instance
    obtain ⟨m, hm, _⟩ := @pointDim_residue_trdeg (f.fiber (f x)) (Y.residueField (f x) : Type u) _ s
      ‹LocallyOfFiniteType s›
      ‹QuasiCompact s› (f.asFiber x)
    have hdim : a = c + m := by
      have h := ha.symm.trans (pointDim_add_fiber q f x hc hm)
      exact_mod_cast h
    exact ⟨m, by omega, hm⟩
  have hgeneric : f.asFiber (genericPoint X) ∈ genericPoints (f.fiber (f (genericPoint X))) :=
    FlatCycleFunctoriality.asFiber_generic f _ (by rw [genericPoints_eq_singleton]; rfl)
  obtain ⟨m, hm, _⟩ := fibre_dim _ hgeneric
  refine ⟨m, hm, ?_⟩
  intro y z hz
  have h : f (f.fiberι y z) = y := (f.fiberHomeo y z).property
  generalize hx₀ : f.fiberι y z = x at h
  subst y
  have hz₁ : f.asFiber x = z := (f.fiberι _).isEmbedding.injective
    (by rw [f.fiberι_asFiber, hx₀])
  obtain ⟨l, hl, hdim⟩ := fibre_dim x (hz₁ ▸ hz)
  rwa [hz₁, show l = m by omega] at hdim

private theorem componentFactorization {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {ι κ : Type u} (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [Flat f] (i : ι) :
    ∃ (a : κ) (g : EX.scheme i ⟶ EY.scheme a), Flat g ∧
      g ≫ EY.inclusion a = EX.inclusion i ≫ f := by
  letI := EX.integral i
  letI := EX.isOpen i
  let h := EX.inclusion i ≫ f
  have hη : h (genericPoint (EX.scheme i)) ∈ ⋃ a, Set.range (EY.inclusion a) := by
    rw [EY.cover]
    exact Set.mem_univ _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hη
  letI := EY.isOpen a
  letI := EY.isClosed a
  have hs : Set.range h ⊆ Set.range (EY.inclusion a) := by
    rintro _ ⟨x, rfl⟩
    exact ((genericPoint_specializes x).map h.continuous).mem_closed
      (EY.inclusion a).isClosedEmbedding.isClosed_range ha
  let g := IsOpenImmersion.lift (EY.inclusion a) h hs
  have hg : g ≫ EY.inclusion a = h := IsOpenImmersion.lift_fac ..
  have pb := (IsOpenImmersion.isPullback_lift_id h (EY.inclusion a) hs).flip
  exact ⟨a, g, MorphismProperty.of_isPullback (P := @Flat) pb (inferInstance : Flat h), hg⟩

theorem componentwiseRingPullback_of_integral (hIntegral : gradedRingPullbackType.{u}) :
    componentwiseRingPullbackType.{u} := by
  classical
  intro k _ _ X Y p q ι κ _ _ EX EY f _ hf RX RY hRX hRY
  letI (i : ι) := EX.noetherian i
  letI (a : κ) := EY.noetherian a
  choose t g hg hfac using componentFactorization EX EY f
  have hcomponent (i : ι) :
      ∃ (e : ℕ) (hd : EY.dim (t i) + e = EX.dim i) (he : PureRelativeDimension (g i) e)
        (F : ∀ j, ComponentChow EY (t i) j →+ ComponentChow EX i j),
        letI := hg i
        IsGradedFlatPull (g i) hd he F ∧
        (∀ (j l : ℤ) (a : ComponentChow EY (t i) j) (b : ComponentChow EY (t i) l),
          F (j + l) ((RY (t i)).mul a b) = (RX i).mul (F j a) (F l b)) ∧
        F 0 (RY (t i)).one = (RX i).one := by
    letI := EX.noetherian i
    letI := EY.noetherian (t i)
    letI := EX.integral i
    letI := EY.integral (t i)
    letI := EX.smooth i
    letI := EY.smooth (t i)
    letI := hg i
    refine hIntegral (EX.inclusion i ≫ p) (EY.inclusion (t i) ≫ q) (EX.projective i)
      (EY.projective (t i)) (g i) ?_ (EX.dim i) (EY.dim (t i)) (EX.dimension i)
      (EY.dimension (t i)) (RX i) (RY (t i)) (hRX i) (hRY (t i))
    rw [← Category.assoc, hfac, Category.assoc, hf]
  choose e hd he G hG using hcomponent
  refine ⟨t, g, hg, e, hd, he, hfac, ?_⟩
  let F (j : ℤ) : (∀ a, ComponentChow EY a j) →+ (∀ i, ComponentChow EX i j) :=
    { toFun := fun b i => G i j (b (t i))
      map_zero' := funext fun i => (G i j).map_zero
      map_add' := fun a b => funext fun i => (G i j).map_add (a (t i)) (b (t i)) }
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i j b
    exact (hG i).1 j (b (t i))
  · intro j l a b i
    exact (hG i).2.1 j l (a (t i)) (b (t i))
  · intro i
    exact (hG i).2.2

private theorem cycleClass_cast {X : Scheme.{u}} [IsNoetherian X] {r s : ℤ}
    (h : r = s) (a : Cycles X r) :
    cast (congrArg (Chow X) h) (cycleClass _ a) =
      cycleClass _ (cast (congrArg (Cycles X) h) a) := by
  subst s
  rfl

private noncomputable def gradedChowPull {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [Flat f] {nx ny e : ℕ} (hd : ny + e = nx)
    (he : PureRelativeDimension f e) (h : ∀ r, PreservesRelations f r e he)
    (j : ℤ) : GradedChow Y ny j →+ GradedChow X nx j :=
  (AddEquiv.cast (M := Chow X) (show (ny : ℤ) - j + e = (nx : ℤ) - j by omega)).toAddMonoidHom.comp
    (quotientPull f ((ny : ℤ) - j) e he (h _))

private theorem gradedChowPull_isFlatPull {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [Flat f] {nx ny e : ℕ} (hd : ny + e = nx)
    (he : PureRelativeDimension f e) (h : ∀ r, PreservesRelations f r e he) :
    IsGradedFlatPull f hd he (gradedChowPull f hd he h) := by
  intro j c
  change cast (congrArg (Chow X) (by omega)) (cycleClass _ (flatPull f _ e he c)) = _
  exact cycleClass_cast (by omega) _

private theorem reducedClosureIdeal_generic {X : Scheme.{u}} [IsIntegral X] :
    reducedClosureIdeal (genericPoint X) = ⊥ := by
  unfold reducedClosureIdeal
  have hk : (TopologicalSpace.Closeds.closure {genericPoint X} : Closeds X) = ⊤ :=
    SetLike.coe_injective (genericPoint_closure X)
  rw [hk, Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]

private theorem closedCycle_cast {X Z : Scheme.{u}} [IsNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] {r s : ℤ} (h : r = s) :
    cast (congrArg (Cycles X) h) (closedCycle r i) = closedCycle s i := by
  subst s
  rfl

theorem gradedCyclePull_fundamental
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [Flat f] {nx ny e : ℕ} (hd : ny + e = nx)
    (he : PureRelativeDimension f e) (hx : topologicalKrullDim X = (nx : WithBot ℕ∞))
    (hy : topologicalKrullDim Y = (ny : WithBot ℕ∞)) :
    gradedCyclePull f hd he 0 (fundamentalCycle ny hy) = fundamentalCycle nx hx := by
  unfold gradedCyclePull
  rw [fundamentalCycle, ChowCycleGroups.flatPullSingle]
  let I := inverseImageClosure f (genericPoint Y)
  refine (closedCycle_cast I.subschemeι (show (ny : ℤ) - 0 + e = (nx : ℤ) - 0 by omega)).trans ?_
  change closedCycle _ ((reducedClosureIdeal (genericPoint Y)).comap f).subschemeι = _
  rw [reducedClosureIdeal_generic, Scheme.IdealSheafData.comap_bot, ← reducedClosureIdeal_generic (X := X)]
  exact AssociativityOfProperIntersections.moduleCycle_reducedClosure ⟨genericPoint X, by
    unfold HasDimension pointDim
    constructor
    · omega
    · rw [genericPoint_closure]
      exact ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _).trans hx⟩

private theorem flat_preimage_dimension_bound
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e)
    {S : Set Y} (d : ℤ) (hS : IsClosed S) (hd : topologicalKrullDim S ≤ dimBound d) :
    topologicalKrullDim (f ⁻¹' S : Set X) ≤ dimBound (d + e) := by
  apply supportDim_le_of_pointDim_le (hS.preimage f.continuous)
  intro x hx
  by_cases hn : 0 ≤ d
  · rw [dimBound, ite_eq_left hn] at hd
    rw [dimBound, ite_eq_left (by omega : 0 ≤ d + e)]
    have hs : (d + (e : ℤ)).toNat = d.toNat + e := by omega
    rw [hs]
    exact pointDim_preimage_le p f e he hS d.toNat hd x hx
  · exfalso
    rw [dimBound, ite_eq_right hn] at hd
    have hd₀ : 0 ≤ topologicalKrullDim S := by
      letI : Nonempty (IrreducibleCloseds S) :=
        ⟨⟨closure {⟨f x, hx⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact Order.krullDim_nonneg
    exact (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞))) (hd₀.trans hd)

private theorem pullbackTorStalk
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    (F G T : Y.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] [T.IsQuasicoherent]
    {q : ℕ} (h : IsTorSheaf F G T q) (x : X) :
    Nonempty (ModuleStalk ((Scheme.Modules.pullback f).obj T) x ≃ₗ[X.presheaf.stalk x]
      stalkTor ((Scheme.Modules.pullback f).obj F) ((Scheme.Modules.pullback f).obj G) x q) := by
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
  letI : Module.Flat A B := Flat.stalkMap f x
  let P := resolutionFamily A (stalkModule F (f x))
  obtain ⟨eT⟩ := CartierRestrictionStalks.pullbackStalkTensor f T x
  obtain ⟨eF⟩ := CartierRestrictionStalks.pullbackStalkTensor f F x
  obtain ⟨eG⟩ := CartierRestrictionStalks.pullbackStalkTensor f G x
  obtain ⟨e⟩ := h.2.2 (f x)
  let t := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) e
  let w := flatTorBaseChangeEquiv (S := B) (stalkModule F (f x)) (stalkModule G (f x))
    P.val P.property q
  let EF : ModuleCat.of B (B ⊗[A] ModuleStalk F (f x)) ≅
      stalkModule ((Scheme.Modules.pullback f).obj F) x := eF.symm.toModuleIso
  let EG : ModuleCat.of B (B ⊗[A] ModuleStalk G (f x)) ≅
      stalkModule ((Scheme.Modules.pullback f).obj G) x := eG.symm.toModuleIso
  exact ⟨eT.trans (t.trans (w.trans (torCongr EF EG q)))⟩

private theorem moduleCycle_zero_of_subsingleton {P : Scheme.{u}} [IsNoetherian P]
    (d : ℤ) (T : P.Modules) (h : ∀ x, Subsingleton (ModuleStalk T x)) :
    moduleCycle d T = 0 := by
  classical
  ext x
  haveI := h x.1
  change (if _ then ((Module.length (P.presheaf.stalk x.1) (ModuleStalk T x.1)).toNat : ℤ)
    else 0) = 0
  simp

private theorem moduleCycle_cast {X : Scheme.{u}} [IsNoetherian X] {r s : ℤ}
    (h : r = s) (T : X.Modules) :
    cast (congrArg (Cycles X) h) (moduleCycle r T) = moduleCycle s T := by
  subst s
  rfl

open ProperIntersectionTorCycle (coherentProduct coherentTor smoothStalks stalkTorVanishes)
open CartierRestrictionStalks (coherentPullback)
open CartierRestrictionOfCycles (flatModuleCycle)
open ChowCycleGroups (moduleSupportClosed)

private theorem coherentFlatProduct
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f] [Smooth (f ≫ p)] [IsSeparated (f ≫ p)]
    [IsNoetherian X] [IsNoetherian Y]
    (e nx ny : ℕ) (he : PureRelativeDimension f e) (hd : ny + e = nx)
    (hx : topologicalKrullDim X = (nx : WithBot ℕ∞)) (hy : topologicalKrullDim Y = (ny : WithBot ℕ∞))
    (F G : Y.Modules) (r s : ℤ) (hF : IsCoherent F) (hG : IsCoherent G)
    (hr : topologicalKrullDim (moduleSupport F) ≤ dimBound r)
    (hs : topologicalKrullDim (moduleSupport G) ≤ dimBound s)
    (hrs : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤ dimBound (r + s - ny)) :
    let c := flatPull f r e he (moduleCycle r F)
    let b := flatPull f s e he (moduleCycle s G)
    CyclesMeetProperly nx c b ∧
    cycleProduct nx c b =
      cast (congrArg (Cycles X) (show r + s - (ny : ℤ) + e = r + e + (s + e) - (nx : ℤ) by omega))
        (flatPull f (r + s - ny) e he (cycleProduct ny (moduleCycle r F) (moduleCycle s G))) := by
  classical
  let U := (Scheme.Modules.pullback f).obj F
  let V := (Scheme.Modules.pullback f).obj G
  let d : ℤ := r + s - ny
  let d' : ℤ := (r + e) + (s + e) - nx
  have hgrade : d + e = d' := by dsimp [d, d']; omega
  have hU := coherentPullback f F hF
  have hV := coherentPullback f G hG
  have hsupU : moduleSupport U = f ⁻¹' moduleSupport F := support_pullback f F hF
  have hsupV : moduleSupport V = f ⁻¹' moduleSupport G := support_pullback f G hG
  have hUdim : topologicalKrullDim (moduleSupport U) ≤ dimBound (r + e) := by
    rw [hsupU]
    exact flat_preimage_dimension_bound p f e he r (moduleSupportClosed F hF) hr
  have hVdim : topologicalKrullDim (moduleSupport V) ≤ dimBound (s + e) := by
    rw [hsupV]
    exact flat_preimage_dimension_bound p f e he s (moduleSupportClosed G hG) hs
  have hUVdim : topologicalKrullDim ↥(moduleSupport U ∩ moduleSupport V) ≤ dimBound d' := by
    rw [hsupU, hsupV, ← Set.preimage_inter, ← hgrade]
    exact flat_preimage_dimension_bound p f e he d ((moduleSupportClosed F hF).inter (moduleSupportClosed G hG)) hrs
  choose T hT using fun q => coherentTor F G q hF hG
  choose W hW using fun q => coherentTor U V q hU hV
  have hTY := coherentProduct p ny hy F G r s hF hG hr hs hrs T (fun q => (hT q).1)
  have hWX := coherentProduct (f ≫ p) nx hx U V (r + e) (s + e) hU hV hUdim hVdim hUVdim W
    (fun q => (hW q).1)
  have hcycles (q : ℕ) : moduleCycle d' (W q) =
      cast (congrArg (Cycles X) hgrade) (flatPull f d e he (moduleCycle d (T q))) := by
    have htdim : topologicalKrullDim (moduleSupport (T q)) ≤ dimBound d :=
      (IsEmbedding.inclusion (hT q).2).isInducing.topologicalKrullDim_le.trans hrs
    rw [← flatModuleCycle p f e he (T q) d (hT q).1.1 htdim]
    have heq : moduleCycle d' (W q) =
        moduleCycle d' ((Scheme.Modules.pullback f).obj (T q)) := by
      apply moduleCycle_eq_of_stalkLength
      intro x
      letI := coherent_isQuasicoherent hF
      letI := coherent_isQuasicoherent hG
      letI := coherent_isQuasicoherent (hT q).1.1
      obtain ⟨a⟩ := (hW q).1.2.2 x
      obtain ⟨b⟩ := pullbackTorStalk f F G (T q) (hT q).1 x
      exact (a.trans b.symm).length_eq
    rw [heq]
    exact (moduleCycle_cast hgrade _).symm
  -- Above the target dimension the Tor terms vanish, so both Euler sums
  -- can use the source dimension as their cutoff.
  have hlarge (q : ℕ) (hq : ny < q) : moduleCycle d (T q) = 0 := by
    apply moduleCycle_zero_of_subsingleton
    intro y
    letI := smoothStalks p y
    obtain ⟨n, h, t, hn, hh, _, hsum⟩ := IntegralSchemeDimension.stalk_dimension k Y p y
    have hn' : n = ny := by exact_mod_cast hn.symm.trans hy
    have hcast : ((IsLocalRing.maximalIdeal (Y.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        (h : WithBot ℕ∞) := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := Y.presheaf.stalk y)).trans hh
    have hh' : (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)).spanFinrank = h := by
      exact_mod_cast hcast
    have hz := stalkTorVanishes p F G y hF q (by omega)
    obtain ⟨e⟩ := (hT q).1.2.2 y
    exact ⟨fun a b => e.injective (hz.elim _ _)⟩
  let D : Cycles X (d + e) ≃+ Cycles X d' := AddEquiv.cast hgrade
  have hsum :
      (∑ q ∈ Finset.range (ny + 1), ((-1 : ℤ) ^ q) • moduleCycle d (T q)) =
        ∑ q ∈ Finset.range (nx + 1), ((-1 : ℤ) ^ q) • moduleCycle d (T q) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro q _ hq
    rw [hlarge q (by simpa using hq), smul_zero]
  change CyclesMeetProperly nx _ _ ∧ cycleProduct nx _ _ = D (flatPull f d e he _)
  rw [← flatModuleCycle p f e he F r hF hr, ← flatModuleCycle p f e he G s hG hs]
  refine ⟨hWX.1, ?_⟩
  rw [hWX.2, hTY.2, hsum]
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun q _ => congrArg (((-1 : ℤ) ^ q) • ·) (hcycles q)

private theorem mem_support_flatPull {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) [Flat f] (r : ℤ) (e : ℕ) (he : PureRelativeDimension f e)
    (a : Cycles Y r) (x : CyclePoint X (r + e)) (hx : x ∈ (flatPull f r e he a).support) :
    ∃ y ∈ a.support, x ∈ (flatPull f r e he (Finsupp.single y 1)).support := by
  classical
  by_contra! h
  apply Finsupp.mem_support_iff.mp hx
  change (Finsupp.liftAddHom _ a : Cycles X (r + e)) x = 0
  simp only [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    zmultiplesHom_apply, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id]
  apply Finset.sum_eq_zero
  intro y hy
  have hz := Finsupp.notMem_support_iff.mp (h y hy)
  rw [ChowCycleGroups.flatPullSingle] at hz
  rw [hz, mul_zero]

private theorem flatPull_cast {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) [Flat f] (e : ℕ) (he : PureRelativeDimension f e) {r s : ℤ}
    (h : r = s) (a : Cycles Y r) :
    flatPull f s e he (cast (congrArg (Cycles Y) h) a) =
      cast (congrArg (Cycles X) (congrArg (· + (e : ℤ)) h)) (flatPull f r e he a) := by
  subst s
  rfl

private theorem cycleProduct_cast {X : Scheme.{u}} [IsNoetherian X] (n : ℕ)
    {r s r' s' : ℤ} (hr : r = r') (hs : s = s') (a : Cycles X r) (b : Cycles X s) :
    cycleProduct n (cast (congrArg (Cycles X) hr) a) (cast (congrArg (Cycles X) hs) b) =
      cast (congrArg (Cycles X) (show r + s - (n : ℤ) = r' + s' - n by omega))
        (cycleProduct n a b) := by
  subst r'
  subst s'
  rfl

private theorem cyclesMeetProperly_cast {X : Scheme.{u}} (n : ℕ)
    {r s r' s' : ℤ} (hr : r = r') (hs : s = s') (a : Cycles X r) (b : Cycles X s)
    (h : CyclesMeetProperly n a b) :
    CyclesMeetProperly n (cast (congrArg (Cycles X) hr) a) (cast (congrArg (Cycles X) hs) b) := by
  subst r'
  subst s'
  exact h

private theorem gradedCycleProduct_pullback_of_dims {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [Flat f] {nx ny e : ℕ} (hd : ny + e = nx) (he : PureRelativeDimension f e)
    {i j : ℤ} (a : Cycles Y ((ny : ℤ) - i)) (b : Cycles Y ((ny : ℤ) - j))
    (hp : CyclesMeetProperly nx (flatPull f ((ny : ℤ) - i) e he a)
      (flatPull f ((ny : ℤ) - j) e he b))
    (h : cycleProduct nx (flatPull f ((ny : ℤ) - i) e he a) (flatPull f ((ny : ℤ) - j) e he b) =
      cast (congrArg (Cycles X) (by omega))
        (flatPull f (((ny : ℤ) - i) + ((ny : ℤ) - j) - ny) e he (cycleProduct ny a b))) :
    CyclesMeetProperly nx (gradedCyclePull f hd he i a) (gradedCyclePull f hd he j b) ∧
    gradedCycleProduct nx (gradedCyclePull f hd he i a) (gradedCyclePull f hd he j b) =
      gradedCyclePull f hd he (i + j) (gradedCycleProduct ny a b) := by
  have hi : (ny : ℤ) - i + e = (nx : ℤ) - i := by omega
  have hj : (ny : ℤ) - j + e = (nx : ℤ) - j := by omega
  have hij : ((ny : ℤ) - i) + ((ny : ℤ) - j) - ny = (ny : ℤ) - (i + j) := by omega
  refine ⟨cyclesMeetProperly_cast nx hi hj _ _ hp, ?_⟩
  unfold gradedCycleProduct gradedCyclePull
  rw [cycleProduct_cast nx hi hj, h, flatPull_cast f e he hij]
  simp only [cast_cast]

private theorem flatPull_product_of_generators {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [Flat f] {e nx ny : ℕ} (he : PureRelativeDimension f e) (hd : ny + e = nx)
    {r s : ℤ} (a : Cycles Y r) (b : Cycles Y s)
    (hgen : ∀ x ∈ a.support, ∀ y ∈ b.support,
      let A := Finsupp.single x (1 : ℤ)
      let B := Finsupp.single y (1 : ℤ)
      let a' := flatPull f r e he A
      let b' := flatPull f s e he B
      CyclesMeetProperly nx a' b' ∧ cycleProduct nx a' b' =
        cast (congrArg (Cycles X) (show r + s - (ny : ℤ) + e = r + e + (s + e) - (nx : ℤ) by omega))
          (flatPull f (r + s - ny) e he (cycleProduct ny A B))) :
    let a' := flatPull f r e he a
    let b' := flatPull f s e he b
    CyclesMeetProperly nx a' b' ∧ cycleProduct nx a' b' =
      cast (congrArg (Cycles X) (show r + s - (ny : ℤ) + e = r + e + (s + e) - (nx : ℤ) by omega))
        (flatPull f (r + s - ny) e he (cycleProduct ny a b)) := by
  constructor
  · intro x hx y hy
    obtain ⟨v, hv, hvx⟩ := mem_support_flatPull f r e he a x hx
    obtain ⟨w, hw, hwy⟩ := mem_support_flatPull f s e he b y hy
    exact (hgen v hv w hw).1 x hvx y hwy
  · let L := flatPull f r e he
    let R := flatPull f s e he
    let C := (AddEquiv.cast (M := Cycles X) (show r + s - (ny : ℤ) + e =
      r + e + (s + e) - (nx : ℤ) by omega)).toAddMonoidHom.comp (flatPull f (r + s - ny) e he)
    have h₁ := addHom_eq_on_cycle ((cycleProductLeft ProperIntersectionTorCycle.cycleProductAddLeft nx (R b)).comp L)
      (C.comp (cycleProductLeft ProperIntersectionTorCycle.cycleProductAddLeft ny b)) a
    simp only [AddMonoidHom.comp_apply, cycleProductLeft] at h₁
    apply h₁
    intro v hv
    have h₂ := addHom_eq_on_cycle ((cycleProductRight ProperIntersectionTorCycle.cycleProductAddRight nx (L (Finsupp.single v 1))).comp R)
      (C.comp (cycleProductRight ProperIntersectionTorCycle.cycleProductAddRight ny (Finsupp.single v 1))) b
    simp only [AddMonoidHom.comp_apply, cycleProductRight] at h₂
    exact h₂ fun w hw => (hgen v hv w hw).2

/-- Flat pullback of properly intersecting cycles, expressed in codimension grading. -/
theorem gradedCycleProduct_pullback
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsNoetherian X] [IsNoetherian Y]
    (p : Y ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f] [Smooth (f ≫ p)]
    [IsSeparated (f ≫ p)]
    {nx ny e : ℕ} (hd : ny + e = nx) (he : PureRelativeDimension f e)
    (hx : topologicalKrullDim X = (nx : WithBot ℕ∞)) (hy : topologicalKrullDim Y = (ny : WithBot ℕ∞))
    {i j : ℤ} (a : Cycles Y ((ny : ℤ) - i)) (b : Cycles Y ((ny : ℤ) - j))
    (hab : CyclesMeetProperly ny a b) :
    CyclesMeetProperly nx (gradedCyclePull f hd he i a) (gradedCyclePull f hd he j b) ∧
    gradedCycleProduct nx (gradedCyclePull f hd he i a) (gradedCyclePull f hd he j b) =
      gradedCyclePull f hd he (i + j) (gradedCycleProduct ny a b) := by
  obtain ⟨hm, hp⟩ := flatPull_product_of_generators f he hd a b (fun x hx' y hy' => by
    let F := closedModule (reducedClosureι x.1)
    let G := closedModule (reducedClosureι y.1)
    have hFG : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤
        dimBound (((ny : ℤ) - i) + ((ny : ℤ) - j) - ny) := by
      change topologicalKrullDim ↥(moduleSupport (closedModule (reducedClosureι x.1)) ∩
        moduleSupport (closedModule (reducedClosureι y.1))) ≤ _
      rw [reducedClosure_moduleSupport x.1, reducedClosure_moduleSupport y.1]
      exact (properIn_iff_dim (isClosed_closure.inter isClosed_closure)).mp (hab x hx' y hy')
    have h := coherentFlatProduct p f e nx ny he hd hx hy F G _ _
      (ChowCycleGroups.closedModuleCoherent _) (ChowCycleGroups.closedModuleCoherent _)
      (reducedClosure_moduleSupport_dim x) (reducedClosure_moduleSupport_dim y) hFG
    simpa only [F, G, AssociativityOfProperIntersections.moduleCycle_reducedClosure] using h)
  exact gradedCycleProduct_pullback_of_dims f hd he a b hm hp

open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.MovingByProjectiveTranslation (TestSubvariety)
open Specs.SchemeFoundations.MovingProjectionResidualCycle (P projectiveSpace)

/-- Move the first cycle against the reduced closures of the finitely many points
in the support of the second cycle. -/
private theorem moveAgainstCycle
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    (q : Y ⟶ Spec (.of k)) [Smooth q] (hq : ClassicallyProjective q)
    (n : ℕ) (hn : topologicalKrullDim Y = (n : WithBot ℕ∞))
    {r s : ℤ} (a : Cycles Y r) (b : Cycles Y s) :
    ∃ A : Cycles Y r, cycleClass _ A = cycleClass _ a ∧ CyclesMeetProperly n A b := by
  obtain ⟨N, i, hi, hq₀⟩ := hq
  letI := hi
  obtain ⟨E⟩ := RelativeProjectiveSpace.fieldModel k N
  let e : _ ≅ P k N := (Over.forget _).mapIso E
  let j := i ≫ e.hom
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (i ≫ e.hom))
  have hj : j ≫ (projectiveSpace k N).hom = q := by
    unfold j
    rw [Category.assoc, show e.hom ≫ (projectiveSpace k N).hom = _ from Over.w E.hom, hq₀]
  letI : Smooth (j ≫ (projectiveSpace k N).hom) := hj.symm ▸ ‹Smooth q›
  let T (y : ↥b.support) : TestSubvariety Y :=
    { scheme := reducedClosure y.1.1
      ι := reducedClosureι y.1.1
      closed := inferInstance
      integral := ChowCycleGroups.reducedClosureIntegral y.1.1
      dim := s.toNat
      dimension := (ChowCycleGroups.reducedClosureDimension y.1.1).trans y.1.2.2 }
  obtain ⟨A, hA, hclass⟩ := ChowMovingLemma.movingLemma k N n j hn T r a
  refine ⟨A, hclass, ?_⟩
  intro x hx y hy
  apply (properIn_iff_dim (isClosed_closure.inter isClosed_closure)).mpr
  have hxy := hA x hx ⟨y, hy⟩
  change topologicalKrullDim ↥(closure ({x.1} : Set Y) ∩ Set.range (reducedClosureι y.1)) ≤
    dimBound (r + (s.toNat : ℤ) - n) at hxy
  rwa [range_reducedClosureι, Int.toNat_of_nonneg y.2.1] at hxy

/-- Flat pullback preserves multiplication on arbitrary classes by the moving lemma. -/
theorem gradedRingPullback_conditional : gradedRingPullbackType.{u} := by
  intro k _ _ X Y _ _ p q _ _ hp hq f _ hcomm nx ny hx hy _ _ RX RY hRX hRY
  letI : IsProper p := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  letI : IsProper q := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  letI : IsProper (f ≫ q) := hcomm.symm ▸ ‹IsProper p›
  letI : IsProper f := IsProper.of_comp f q
  letI : Smooth (f ≫ q) := hcomm.symm ▸ ‹Smooth p›
  obtain ⟨e, hd, he⟩ := pureRelativeDimension_conditional p q hp hq f hcomm nx ny hx hy
  let F := gradedChowPull f hd he (FlatPullbackOnChow.preservesRelations q f e he)
  have hF : IsGradedFlatPull f hd he F := gradedChowPull_isFlatPull f hd he (FlatPullbackOnChow.preservesRelations q f e he)
  refine ⟨e, hd, he, F, hF, ?_, ?_⟩
  · intro i j a b
    obtain ⟨a', ha'⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence Y ((ny : ℤ) - i)) a
    change cycleClass _ a' = a at ha'
    obtain ⟨b', hb'⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence Y ((ny : ℤ) - j)) b
    change cycleClass _ b' = b at hb'
    obtain ⟨A, hA, hab⟩ := moveAgainstCycle q hq ny hy a' b'
    have hf := gradedCycleProduct_pullback q f hd he hx hy A b' hab
    rw [← hA.trans ha', ← hb', hRY.1 i j A b' hab, hF, hF, hF, hRX.1 i j _ _ hf.1, hf.2]
  · rw [hRY.2, hRX.2]
    unfold fundamentalClass
    rw [hF, gradedCyclePull_fundamental f hd he hx hy]

theorem componentwiseRingPullback_conditional : componentwiseRingPullbackType.{u} :=
  componentwiseRingPullback_of_integral gradedRingPullback_conditional

open private pointDim_closed_image closedCyclePoint restrictCycles restrictCycles_apply
  push_restrict_sum from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing

private theorem pureRelativeDimension_openImmersion {U X : Scheme.{u}} (i : U ⟶ X)
    [IsOpenImmersion i] : PureRelativeDimension i 0 := by
  intro x z _
  haveI : Subsingleton (i.fiber x) := ⟨fun a b =>
    (i.fiberι x).isEmbedding.injective (i.isOpenEmbedding.injective
      ((i.fiberHomeo x a).property.trans (i.fiberHomeo x b).property.symm))⟩
  let S := closure ({z} : Set (i.fiber x))
  let w : S := ⟨z, subset_closure (Set.mem_singleton z)⟩
  letI : Nonempty (IrreducibleCloseds S) :=
    ⟨⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  haveI : Subsingleton (IrreducibleCloseds S) := ⟨fun a b => by
    apply SetLike.coe_injective
    exact a.2.nonempty.eq_univ.trans b.2.nonempty.eq_univ.symm⟩
  change Order.krullDim (IrreducibleCloseds S) = (0 : WithBot ℕ∞)
  exact Order.krullDim_eq_zero

/-- Open restriction preserves the radical ideal of a closed subset. -/
private theorem comap_vanishingIdeal_open {U X : Scheme.{u}} (i : U ⟶ X)
    [IsOpenImmersion i] (Z : Closeds X) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap i =
      Scheme.IdealSheafData.vanishingIdeal (Z.preimage i.continuous) := by
  let J := Scheme.IdealSheafData.vanishingIdeal Z
  have hrad : (J.comap i).radical = J.comap i := by
    apply Scheme.IdealSheafData.ext
    funext V
    rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      ← Ideal.comap_radical, Scheme.IdealSheafData.vanishingIdeal_ideal,
      (PrimeSpectrum.isRadical_vanishingIdeal _).radical]
  have hs : J.support = Z :=
    SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)
  change J.comap i = _
  rw [← hs, ← Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.vanishingIdeal_support, hrad]

private theorem clopen_inverseImageClosure_of_mem {U X : Scheme.{u}} (i : U ⟶ X)
    [IsOpenImmersion i] [IsClosedImmersion i] (z : U) :
    inverseImageClosure i (i z) = reducedClosureIdeal z := by
  unfold inverseImageClosure reducedClosureIdeal
  rw [comap_vanishingIdeal_open]
  congr 1
  apply SetLike.coe_injective
  change i ⁻¹' closure {i z} = closure {z}
  rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq,
    Set.preimage_image_eq _ i.isOpenEmbedding.injective]

private theorem clopen_inverseImageClosure_of_not_mem {U X : Scheme.{u}} (i : U ⟶ X)
    [IsOpenImmersion i] (x : X) (hx : x ∉ Set.range i) :
    inverseImageClosure i x = ⊤ := by
  unfold inverseImageClosure reducedClosureIdeal
  rw [comap_vanishingIdeal_open]
  have h : (Closeds.closure ({x} : Set X)).preimage i.continuous = ⊥ := by
    apply SetLike.coe_injective
    change i ⁻¹' closure {x} = ∅
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hsub : closure ({x} : Set X) ⊆ (Set.range i)ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hx) i.isOpenEmbedding.isOpen_range.isClosed_compl
    exact hsub hz ⟨z, rfl⟩
  rw [h, Scheme.IdealSheafData.vanishingIdeal_bot]

/-- The actual inverse-image cycle for a clopen inclusion is cycle restriction. -/
private theorem flatPull_clopen {U X : Scheme.{u}} [IsNoetherian U] (i : U ⟶ X)
    [IsOpenImmersion i] [IsClosedImmersion i] (r : ℤ) (a : Cycles X r) :
    cast (congrArg (Cycles U) (show r + (↑(0 : ℕ) : ℤ) = r by simp))
      (flatPull i r 0 (pureRelativeDimension_openImmersion i) a) = restrictCycles i r a := by
  classical
  let h : r + (↑(0 : ℕ) : ℤ) = r := by simp
  change ((AddEquiv.cast (M := Cycles U) h).toAddMonoidHom.comp
      (flatPull i r 0 (pureRelativeDimension_openImmersion i))) a = _
  congr 1
  apply Finsupp.addHom_ext
  intro x m
  rw [← Finsupp.smul_single_one x m, map_zsmul, map_zsmul]
  congr 1
  rw [AddMonoidHom.comp_apply, ChowCycleGroups.flatPullSingle]
  change cast (congrArg (Cycles U) h) (closedCycle _ (inverseImageClosure i x.1).subschemeι) = _
  rw [closedCycle_cast _ h]
  by_cases hx : x.1 ∈ Set.range i
  · obtain ⟨z, hz⟩ := hx
    let w : CyclePoint U r := ⟨z, by rw [← pointDim_closed_image i z, hz]; exact x.2⟩
    have hw : closedCyclePoint i r w = x := Subtype.ext hz
    rw [← hw]
    change closedCycle r (inverseImageClosure i (i z)).subschemeι = _
    rw [clopen_inverseImageClosure_of_mem, closedCycle,
      AssociativityOfProperIntersections.moduleCycle_reducedClosure w]
    ext y
    rw [restrictCycles_apply]
    simp only [Finsupp.single_apply, (closedCyclePoint i r).injective.eq_iff]
  · rw [clopen_inverseImageClosure_of_not_mem i x.1 hx]
    have hzero : closedCycle r (⊤ : U.IdealSheafData).subschemeι = 0 := by
      apply ChowCycleGroups.moduleCycleZero _ _ (ChowCycleGroups.closedModuleCoherent _)
      intro y
      rw [ChowCycleGroups.closedModuleSupport, Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.support_top]
      simp [genericPointsIn]
    rw [hzero]
    ext y
    rw [restrictCycles_apply, Finsupp.zero_apply, Finsupp.single_apply]
    exact (ite_eq_right (fun e => hx ⟨y.1, congrArg Subtype.val e.symm⟩)).symm

private theorem chowDecomposition_coordinate {k : Type u} [Field k] {X : Scheme.{u}}
    [IsNoetherian X] {p : X ⟶ Spec (.of k)} {ι : Type u} [Finite ι]
    (E : ComponentPresentation p ι)
    (D : ∀ r : ℤ, Chow X r ≃+ (∀ i : ι, @Chow (E.scheme i) (E.noetherian i) r))
    (hD : IsChowDecomposition E D) (i : ι) (r : ℤ) (a : Cycles X r) :
    letI := E.noetherian i
    letI := E.isClosed i
    D r (cycleClass r a) i = cycleClass r (restrictCycles (E.inclusion i) r a) := by
  classical
  letI := Fintype.ofFinite ι
  letI (j : ι) := E.noetherian j
  letI (j : ι) := E.isClosed j
  calc
    D r (cycleClass r a) i =
        D r (cycleClass r (∑ j, properPush (E.inclusion j) r
          (restrictCycles (E.inclusion j) r a))) i :=
      congrArg (fun c => D r (cycleClass r c) i) (push_restrict_sum E r a).symm
    _ = cycleClass r (restrictCycles (E.inclusion i) r a) := by
      rw [map_sum, map_sum, Finset.sum_apply]
      simp_rw [hD r]
      simpa only [Finset.sum_apply] using congrFun (Finset.univ_sum_single
        (fun j => cycleClass r (restrictCycles (E.inclusion j) r a))) i

/-- The dimensional Chow decomposition projects by flat restriction. -/
private theorem chowDecomposition_flatPull {k : Type u} [Field k] {X : Scheme.{u}}
    [IsNoetherian X] {p : X ⟶ Spec (.of k)} {ι : Type u} [Finite ι]
    (E : ComponentPresentation p ι)
    (D : ∀ r : ℤ, Chow X r ≃+ (∀ i : ι, @Chow (E.scheme i) (E.noetherian i) r))
    (hD : IsChowDecomposition E D) (i : ι) (r : ℤ) (v : Chow X r) :
    letI := E.noetherian i
    letI := E.isOpen i
    ∀ h : PreservesRelations (E.inclusion i) r 0 (pureRelativeDimension_openImmersion (E.inclusion i)),
      cast (congrArg (Chow (E.scheme i)) (show r + (↑(0 : ℕ) : ℤ) = r by simp))
        (quotientPull (E.inclusion i) r 0 _ h v) = D r v i := by
  letI := E.noetherian i
  letI := E.isOpen i
  letI := E.isClosed i
  intro h
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) v
  change cast (congrArg (Chow (E.scheme i)) (show r + (↑(0 : ℕ) : ℤ) = r by simp)) (cycleClass _
    (flatPull (E.inclusion i) r 0 _ a)) = D r (cycleClass r a) i
  rw [cycleClass_cast (show r + (↑(0 : ℕ) : ℤ) = r by simp),
    flatPull_clopen, chowDecomposition_coordinate E D hD]

private theorem quotientPull_castGrade {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [Flat f] (e : ℕ) (he : PureRelativeDimension f e)
    {a b : ℤ} (h : a = b) (ha : PreservesRelations f a e he) (hb : PreservesRelations f b e he)
    (v : Chow Y a) :
    cast (congrArg (Chow X) (congrArg (fun r : ℤ => r + (e : ℤ)) h))
        (quotientPull f a e he ha v) =
      quotientPull f b e he hb (cast (congrArg (Chow Y) h) v) := by
  subst b
  rfl

private theorem quotientPull_castShift {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [Flat f] (r : ℤ) {d e : ℕ} (h : d = e)
    (hd : PureRelativeDimension f d) (he : PureRelativeDimension f e)
    (hrd : PreservesRelations f r d hd) (hre : PreservesRelations f r e he) (v : Chow Y r) :
    cast (congrArg (Chow X) (congrArg (fun n : ℕ => r + (n : ℤ)) h))
        (quotientPull f r d hd hrd v) = quotientPull f r e he hre v := by
  subst e
  rfl

private theorem quotientPull_targetClopen
    {k : Type u} [Field k] {X U Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian U] [IsNoetherian Y]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (g : X ⟶ U) [Flat g] [LocallyOfFiniteType g] [QuasiCompact g]
    (i : U ⟶ Y) [IsOpenImmersion i] [QuasiCompact i]
    (e : ℕ) (heg : PureRelativeDimension g e)
    (h : PureRelativeDimension (g ≫ i) e) (r : ℤ) (v : Chow Y r)
    (hgi : PreservesRelations (g ≫ i) r e h)
    (hi : PreservesRelations i r 0 (pureRelativeDimension_openImmersion i))
    (hg : ∀ s, PreservesRelations g s e heg) :
    quotientPull (g ≫ i) r e h hgi v =
      quotientPull g r e heg (hg r)
        (cast (congrArg (Chow U) (show r + (↑(0 : ℕ) : ℤ) = r by simp))
          (quotientPull i r 0 _ hi v)) := by
  have he : 0 + e = e := Nat.zero_add e
  have hcomp : PureRelativeDimension (g ≫ i) (0 + e) := he.symm ▸ h
  have hrel : PreservesRelations (g ≫ i) r (0 + e) hcomp := by
    simpa only [Nat.zero_add] using hgi
  have eq := FlatPullbackOnChow.chowPullbackComp q g i e 0 heg
    (pureRelativeDimension_openImmersion i) hcomp r (hg _) hi hrel v
  let h₀ : r + (↑(0 : ℕ) : ℤ) = r := by simp
  have hw := congrArg (cast (congrArg (Chow X) (congrArg (fun s : ℤ => s + (e : ℤ)) h₀))) eq
  rw [cast_cast, quotientPull_castGrade g e heg h₀ (hg _) (hg r)] at hw
  exact (quotientPull_castShift (g ≫ i) r he hcomp h hrel hgi v).symm.trans hw

private theorem quotientPull_congrHom {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    {f g : X ⟶ Y} [Flat f] [Flat g] (h : f = g) (e : ℕ) (r : ℤ)
    (hf : PureRelativeDimension f e) (hg : PureRelativeDimension g e)
    (hrf : PreservesRelations f r e hf) (hrg : PreservesRelations g r e hg) (v : Chow Y r) :
    quotientPull f r e hf hrf v = quotientPull g r e hg hrg v := by
  subst g
  rfl

private theorem ambientFlatPull_of_components
    {k : Type u} [Field k] {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} [LocallyOfFiniteType q] [QuasiCompact q]
    {ι κ : Type u} [Finite ι] [Finite κ]
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [Flat f] [IsProper f]
    (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i)) (hg : ∀ i, Flat (g i))
    (e : ι → ℕ) (hd : ∀ i, EY.dim (t i) + e i = EX.dim i)
    (he : ∀ i, PureRelativeDimension (g i) (e i))
    (hfac : ∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f)
    (F : ∀ j : ℤ, (∀ a, ComponentChow EY a j) →+ (∀ i, ComponentChow EX i j))
    (hF : ∀ (i : ι) (j : ℤ) (b : ∀ a, Cycles (EY.scheme a) ((EY.dim a : ℤ) - j)),
      letI := hg i
      letI (a : κ) := EY.noetherian a
      letI (i : ι) := EX.noetherian i
      F j (fun a => cycleClass _ (b a)) i =
        cycleClass _ (gradedCyclePull (g i) (hd i) (he i) j (b (t i)))) :
    IsAmbientFlatPull EX EY f t e hd F := by
  classical
  letI (i : ι) := EX.noetherian i
  letI (a : κ) := EY.noetherian a
  letI (i : ι) := EX.isOpen i
  letI (a : κ) := EY.isOpen a
  letI (i : ι) := EX.isClosed i
  letI (a : κ) := EY.isClosed a
  haveI (i : ι) : LocallyOfFiniteType (g i) := by
    haveI : LocallyOfFiniteType (g i ≫ EY.inclusion (t i)) := hfac i ▸ inferInstance
    exact locallyOfFiniteType_of_comp (g i) (EY.inclusion (t i))
  haveI (i : ι) : IsProper (g i) := by
    haveI : IsProper (g i ≫ EY.inclusion (t i)) := hfac i ▸ inferInstance
    exact IsProper.of_comp (g i) (EY.inclusion (t i))
  obtain ⟨DX, hDX⟩ := ChowIntersectionRing.chowDecomposition EX
  obtain ⟨DY, hDY⟩ := ChowIntersectionRing.chowDecomposition EY
  have H (i : ι) : PureRelativeDimension (g i ≫ EY.inclusion (t i)) (e i) := by
    letI := hg i
    simpa only [Nat.zero_add] using
      FlatPullbackOnChow.pureRelativeDimensionComp (g i) (EY.inclusion (t i)) (e i) 0
        (he i) (pureRelativeDimension_openImmersion (EY.inclusion (t i)))
  have hc (i : ι) : PureRelativeDimension (EX.inclusion i ≫ f) (e i) := hfac i ▸ H i
  have hr (i : ι) (r : ℤ) : PreservesRelations (EX.inclusion i ≫ f) r (e i) (hc i) :=
    FlatPullbackOnChow.preservesRelations q _ (e i) (hc i) r
  refine ⟨DX, DY, hDX, hDY, hc, hr, ?_, ?_⟩
  · intro i j b v hb
    letI := hg i
    let a := t i
    let r : ℤ := (EY.dim a : ℤ) - j
    let l := EY.inclusion a
    have hl := pureRelativeDimension_openImmersion l
    have hrl := FlatPullbackOnChow.preservesRelations q l 0 hl r
    have hrg := FlatPullbackOnChow.preservesRelations (l ≫ q) (g i) (e i) (he i)
    have hrlg := FlatPullbackOnChow.preservesRelations q (g i ≫ l) (e i) (H i) r
    have eq := (quotientPull_congrHom (hfac i).symm (e i) r (hc i) (H i) (hr i r)
      hrlg v).trans (quotientPull_targetClopen q (g i) l (e i) (he i) (H i) r v hrlg hrl hrg)
    have hcoordinate := chowDecomposition_flatPull EY DY hDY a r v hrl
    rw [hcoordinate, ← hb] at eq
    choose c hcs using fun s =>
      QuotientAddGroup.mk'_surjective (RationalEquivalence (EY.scheme s) ((EY.dim s : ℤ) - j)) (b s)
    have hclass (s : κ) : cycleClass _ (c s) = b s := hcs s
    have ht : (fun s => cycleClass _ (c s)) = b := funext hclass
    rw [eq, ← ht, hF]
    have hgrade : r + (e i : ℤ) = (EX.dim i : ℤ) - j := by
      dsimp [r, a]
      have := hd i
      omega
    change cycleClass _ (gradedCyclePull (g i) (hd i) (he i) j (c a)) =
      cast (congrArg (Chow (EX.scheme i)) hgrade)
        (cycleClass _ (flatPull (g i) r (e i) (he i) (c a)))
    rw [cycleClass_cast hgrade]
    rfl
  · intro d hfd hrel
    have hcomp (i : ι) : PureRelativeDimension (EX.inclusion i ≫ f) d :=
      FlatPullbackOnChow.pureRelativeDimensionComp (EX.inclusion i) f 0 d
        (pureRelativeDimension_openImmersion (EX.inclusion i)) hfd
    have hs (i : ι) : e i = d := by
      letI := EX.integral i
      let m := EX.inclusion i ≫ f
      let x := genericPoint (EX.scheme i)
      have hx := FlatCycleFunctoriality.asFiber_generic m x
        (by rw [genericPoints_eq_singleton]; rfl)
      have heq := (hc i _ _ hx).symm.trans (hcomp i _ _ hx)
      exact_mod_cast heq
    refine ⟨hs, ?_⟩
    intro i r v
    let inc := EX.inclusion i
    have hrelcomp := FlatPullbackOnChow.preservesRelations q (inc ≫ f) d (hcomp i) r
    have hrelinc := FlatPullbackOnChow.preservesRelations (f ≫ q) inc 0
      (pureRelativeDimension_openImmersion inc) (r + (d : ℤ))
    rw [quotientPull_castShift (inc ≫ f) r (hs i) (hc i) (hcomp i) (hr i r) hrelcomp]
    have hq := FlatPullbackOnChow.chowPullbackComp q inc f 0 d
      (pureRelativeDimension_openImmersion inc) hfd (hcomp i) r hrelinc (hrel r) hrelcomp v
    have h := (congrArg (cast (congrArg (Chow (EX.scheme i))
      (show (r + (d : ℤ)) + (↑(0 : ℕ) : ℤ) = r + (d : ℤ) by simp))) hq).trans
      (chowDecomposition_flatPull EX DX hDX i _ _ hrelinc)
    simpa only [cast_cast, cast_eq, Nat.add_zero] using h

theorem ambientRingPullback : ambientRingPullbackType.{u} := by
  intro k _ _ X Y _ _ p q _ _ hp hq ι κ _ _ EX EY f _ hf RX RY hRX hRY
  haveI : IsProper p := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  haveI : IsProper q := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  haveI : IsProper (f ≫ q) := hf ▸ ‹IsProper p›
  haveI : IsProper f := IsProper.of_comp f q
  obtain ⟨t, g, hg, e, hd, he, hfac, F, hF, hmul, hone⟩ :=
    componentwiseRingPullback_conditional EX EY f hf RX RY hRX hRY
  exact ⟨t, g, hg, e, hd, he, hfac, F, hF, hmul, hone,
    ambientFlatPull_of_components EX EY f t g hg e hd he hfac F hF⟩

end SchemeFoundations.FlatPullbackOfChowProducts

universe v8_closure_28c567b3e5d5bd24_u0
theorem _root_.«SchemeFoundations».«FlatPullbackOfChowProducts».«componentwiseRingPullback» : _root_.«Specs».«SchemeFoundations».«FlatPullbackOfChowProducts».«componentwiseRingPullbackType».{v8_closure_28c567b3e5d5bd24_u0} :=
  @_root_.«SchemeFoundations».«FlatPullbackOfChowProducts».«componentwiseRingPullback_conditional».{v8_closure_28c567b3e5d5bd24_u0}
theorem _root_.«SchemeFoundations».«FlatPullbackOfChowProducts».«gradedRingPullback» : _root_.«Specs».«SchemeFoundations».«FlatPullbackOfChowProducts».«gradedRingPullbackType».{v8_closure_28c567b3e5d5bd24_u0} :=
  @_root_.«SchemeFoundations».«FlatPullbackOfChowProducts».«gradedRingPullback_conditional».{v8_closure_28c567b3e5d5bd24_u0}
theorem _root_.«SchemeFoundations».«FlatPullbackOfChowProducts».«pureRelativeDimension» : _root_.«Specs».«SchemeFoundations».«FlatPullbackOfChowProducts».«pureRelativeDimensionType».{v8_closure_28c567b3e5d5bd24_u0} :=
  @_root_.«SchemeFoundations».«FlatPullbackOfChowProducts».«pureRelativeDimension_conditional».{v8_closure_28c567b3e5d5bd24_u0}
