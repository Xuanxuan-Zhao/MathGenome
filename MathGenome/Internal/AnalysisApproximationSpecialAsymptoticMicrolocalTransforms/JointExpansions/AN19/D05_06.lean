import Mathlib.Analysis.RCLike.Extend
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ConormalTest
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D05_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D05_05
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Batteries.Tactic.OpenPrivate
noncomputable section
universe u
open CategoryTheory TopologicalSpace FourVolumes.AN05 Topology
open scoped Manifold ContDiff
namespace JointExpansions.AN19.Comparison
open SheafSpec AnalyticSpec SolutionSpec DivisorSol FiltrationSpec Horizontal Connection
attribute [local instance] SolutionSpec.vecFiltered
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open HomologicalComplex
open ConormalSpec Filter Opposite TopCat.Presheaf
theorem localSystems : realSystems.{u} := localSystemSS
theorem closed : realClosed.{u} := closedSS

variable {n : ℕ}
lemma pair_single (ζ : Cn n) (j : Fin n) (c : ℂ) :
    cotangentPairing ζ (Pi.single j c) = ζ j * c := by
  simp [cotangentPairing, Pi.single_apply]

theorem identify : identification.{u} := by
  intro n
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a b h
    have eq (v : Cn n) : (cotangentPairing a v).re = (cotangentPairing b v).re :=
      DFunLike.congr_fun h (ULift.up v)
    funext j
    apply Complex.ext
    · simpa [pair_single] using eq (Pi.single j 1)
    · simpa [pair_single] using eq (Pi.single j Complex.I)
  · intro f
    let g : Module.Dual ℝ (Cn n) :=
      f.toLinearMap.comp (LinearIsometryEquiv.ulift ℝ (Cn n)).symm.toLinearEquiv.toLinearMap
    let l : Module.Dual ℂ (Cn n) := g.extendRCLike
    refine ⟨fun j => l (Pi.single j 1),?_⟩
    ext v
    change (∑ j, l (Pi.single j 1) * v.down j).re = g v.down
    have e := congrArg l (Connection.expand v.down)
    simp only [map_sum,map_smul,smul_eq_mul] at e
    simp_rw [mul_comm (l _)]
    rw [e]
    exact Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) g _
  · intro ζ P
    constructor
    · intro h v hv
      apply Complex.ext
      · exact h v hv
      · have eq : cotangentPairing ζ (Complex.I • v) = Complex.I * cotangentPairing ζ v := by
          simp [cotangentPairing,Finset.mul_sum,mul_left_comm]
        have hi : (cotangentPairing ζ (Complex.I • v)).re = 0 :=
          h _ (P.smul_mem _ hv)
        simpa [eq] using hi
    · intro h v hv
      change (cotangentPairing ζ v).re = 0
      rw [h v hv]; rfl

variable {X : TopCat.{u}} {A : ComplexAtlas X}
lemma embedding (e : coordinateChart A n) {U : Opens X} (h : U ≤ chartDomain e) :
    IsOpenEmbedding (coords e U) := by
  let j : subspace U → e.val.source := fun x => ⟨x.val,h x.property⟩
  have hj : IsOpenEmbedding j :=
    (IsOpenEmbedding.of_comp_iff j e.val.open_source.isOpenEmbedding_subtypeVal).mp U.isOpenEmbedding
  exact (LinearIsometryEquiv.ulift ℝ (Cn n)).symm.toHomeomorph.isOpenEmbedding.comp
    (e.val.isOpenEmbedding_restrict.comp hj)

open private compareInjectives from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SupportPair
attribute [local instance] supportAdd
open CategoryTheory.Limits
section
variable [EnoughInjectives (VectorSheaf X)] (E : Type u) [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) 1 X]
/-- Quasi-isomorphic complexes give isomorphic supported stalk cohomology, even when their chosen lower bounds differ. -/
lemma ssMap {K L : VectorCochains X} (a : K ⟶ L) [QuasiIso a] (b c : ℤ)
    [K.IsStrictlyGE b] [L.IsStrictlyGE c] :
    MicroSpec.microsupport E K b = MicroSpec.microsupport E L c := by
  obtain ⟨i,hi,ii,hb⟩ := resolution_spec K b
  obtain ⟨j,hj,ij,hc⟩ := resolution_spec L c
  have := CochainComplex.isKInjective_of_injective (MicroSpec.resolution.{u} K b) b
  have := CochainComplex.isKInjective_of_injective (MicroSpec.resolution.{u} L c) c
  have h (Z : Set X) (x : X) (q : ℤ) :
      IsZero (MicroSpec.localCohomology K b Z x q) ↔ IsZero (MicroSpec.localCohomology L c Z x q) := by
    obtain ⟨d⟩ := compareInjectives i (a ≫ j)
      (MicroSpec.supportedStalk ⟨interior Zᶜ,isOpen_interior⟩ x) q
    exact ⟨fun t => t.of_iso d.symm,fun t => t.of_iso d⟩
  simp only [MicroSpec.microsupport,h]

abbrev natSS (K : CochainComplex (VectorSheaf X) ℕ) :=
  MicroSpec.microsupport E (K.extend ComplexShape.embeddingUpNat) 0

lemma natMap {K L : CochainComplex (VectorSheaf X) ℕ} (a : K ⟶ L) [QuasiIso a] :
    natSS E K = natSS E L := by
  have := (quasiIso_extendMap_iff a ComplexShape.embeddingUpNat).mpr inferInstance
  exact ssMap E (extendMap a ComplexShape.embeddingUpNat) 0 0

/-- After extension by zero, the degree-k single is the shift by -k of the degree-zero sheaf. -/
lemma natSingle (F : VectorSheaf X) (k : ℕ) :
    natSS E ((single _ up k).obj F) = MicroSpec.sheafMicrosupport E F := by
  let K := (CochainComplex.singleFunctor _ 0).obj F
  let i : (CochainComplex.singleFunctor _ (k : ℤ)).obj F ≅ K⟦-(k : ℤ)⟧ :=
    ((CochainComplex.singleFunctors _).shiftIso (-(k : ℤ)) k 0 (by simp)).symm.app F
  let d := extendSingleIso ComplexShape.embeddingUpNat F k (k : ℤ) rfl ≪≫ i
  have : (K⟦-(k : ℤ)⟧).IsStrictlyGE (k : ℤ) := K.isStrictlyGE_shift 0 _ _ (by simp)
  exact (ssMap E d.hom 0 k).trans (shiftSupport E K 0 _ _)
end

section
variable {V : Type u} [AddCommGroup V] [Module ℂ V]
  {F : VectorSheaf X} {Y : Set X} {U : Opens X}

/-- A sectionwise embedding in locally constant functions is onto if it realizes constants. Glue on fibers and the complement of the closed subset. -/
lemma fromValues (hy : IsClosed Y)
    (a : ∀ W : Opens X, W ≤ U →
      ↥(F.obj.obj (op W)) →ₗ[ℂ] (↥((W : Set X) ∩ Y) → V))
    (inj : ∀ W h, Function.Injective (a W h))
    (res : ∀ (W D : Opens X) (h : W ≤ U) (i : D ≤ W) s (x : ↥((D : Set X) ∩ Y)),
      a D (i.trans h) (F.obj.map (homOfLE i).op s) x =
        a W h s ⟨x.val,i x.property.1,x.property.2⟩)
    (lc : ∀ W h s, IsLocallyConstant (a W h s))
    (cst : ∀ W h (v : V), ∃ s, ∀ x, a W h s x = v) :
    constantOn F Y U V := by
  refine ⟨a,inj,?_,res⟩
  intro W h f
  refine ⟨by rintro ⟨s,rfl⟩; exact lc _ _ _,fun hf => ?_⟩
  have loc (x : W) : ∃ (D : Opens X) (i : D ≤ W), x.val ∈ D ∧
      ∃ s, ∀ y, a D (i.trans h) s y = f ⟨y.val,i y.property.1,y.property.2⟩ := by
    by_cases hx : x.val ∈ Y
    · let z : ↥((W : Set X) ∩ Y) := ⟨x.val,x.property,hx⟩
      obtain ⟨B,hB,e⟩ := isOpen_induced_iff.mp (hf.isOpen_fiber (f z))
      let D : Opens X := W ⊓ ⟨B,hB⟩
      obtain ⟨s,hs⟩ := cst D (inf_le_left.trans h) (f z)
      refine ⟨D,inf_le_left,⟨x.property,show z ∈ Subtype.val ⁻¹' B by rw [e]; rfl⟩,s,fun y => ?_⟩
      rw [hs]
      symm
      show (⟨y.val,y.property.1.1,y.property.2⟩ : ↥((W : Set X) ∩ Y)) ∈ {t | f t = f z}
      rw [← e]
      exact y.property.1.2
    · exact ⟨W ⊓ ⟨Yᶜ,hy.isOpen_compl⟩,inf_le_left,⟨x.property,hx⟩,0,
        fun y => (y.property.1.2 y.property.2).elim⟩
  choose D i m s hs using loc
  have hc : W ≤ iSup D := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,m ⟨x,hx⟩⟩
  have he : IsCompatible F.obj D s := by
    intro x y
    apply inj (D x ⊓ D y) (inf_le_left.trans ((i x).trans h))
    funext z
    exact (res _ _ ((i x).trans h) inf_le_left (s x) z).trans ((hs x _).trans
      ((hs y ⟨z.val,z.property.1.2,z.property.2⟩).symm.trans
        (res _ _ ((i y).trans h) inf_le_right (s y) z).symm))
  obtain ⟨t,ht,_⟩ := TopCat.Sheaf.existsUnique_gluing' F D W (fun x => homOfLE (i x)) hc s he
  refine ⟨t,funext fun z => ?_⟩
  let x : W := ⟨z.val,z.property.1⟩
  have et : F.obj.map (homOfLE (i x)).op t = s x := ht x
  exact (res _ _ h (i x) t ⟨z.val,m x,z.property.2⟩).symm.trans (by rw [et,hs])
end

/-- Global sections giving a basis-free trivialization on the closed locus determine the direct-image description. -/
lemma viaStalks (F : VectorSheaf X) (Y : Set X) (hy : IsClosed Y)
    (a : ULift.{u} ℂ →ₗ[ℂ] ↥(F.obj.obj (op ⊤)))
    (onY : ∀ x ∈ Y, Function.Bijective (fun c => germ F.obj ⊤ x trivial (a c)))
    (off : ∀ x ∉ Y, ∀ t : vectorStalk F x, t = 0) :
    constantOn F Y ⊤ (ULift.{u} ℂ) := by
  let d (x : X) (hx : x ∈ Y) : ULift.{u} ℂ ≃ₗ[ℂ] ↥(vectorStalk F x) :=
    LinearEquiv.ofBijective ((germ F.obj ⊤ x trivial).hom.comp a) (onY x hx)
  let val (W : Opens X) (_ : W ≤ ⊤) :
      ↥(F.obj.obj (op W)) →ₗ[ℂ] (↥((W : Set X) ∩ Y) → ULift.{u} ℂ) :=
    LinearMap.pi fun x => (d x.val x.property.2).symm.toLinearMap.comp
      (germ F.obj W x.val x.property.1).hom
  apply fromValues hy val
  · intro W h s t e
    apply section_ext F W
    intro x hx
    by_cases m : x ∈ Y
    · exact (d x m).symm.injective (congrFun e ⟨x,hx,m⟩)
    · exact (off x m _).trans (off x m _).symm
  · intro W D h i s x
    exact congrArg (d x.val x.property.2).symm (germ_res_apply F.obj (homOfLE i) _ _ s)
  · intro W h s
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    let c := val W h s x
    have ec : germ F.obj W x.val x.property.1 s = germ F.obj ⊤ x.val trivial (a c) :=
      ((d _ x.property.2).apply_symm_apply _).symm
    obtain ⟨B,m,i,j,eq⟩ := germ_eq F.obj _ _ _ s _ ec
    filter_upwards [continuous_subtype_val.continuousAt.eventually (B.isOpen.eventually_mem m)] with y hy
    apply (d y.val y.property.2).symm_apply_eq.mpr
    exact (germ_res_apply F.obj i y.val hy s).symm.trans (by rw [eq,germ_res_apply]; rfl)
  · intro W h v
    refine ⟨F.obj.map (homOfLE h).op (a v),fun x => ?_⟩
    apply (d x.val x.property.2).symm_apply_eq.mpr
    exact germ_res_apply F.obj (homOfLE h) _ _ _

open LocalPair
section
variable (D : LocalConnection A) (R : Reduction D) (b : Connection.Bundle D)
  {L : VectorSheaf X} (hd : IsDual (cover D R) L)
include b hd

/-- Evaluate in one parallel frame. A constant row extends to all overlapping frames by right multiplication by the transition matrices. -/
lemma dualChart (U : Opens X) (x : U) :
    ∃ W : Opens (subspace U), x ∈ W ∧
      constantOn ((restrictVectors X U).obj L) Set.univ W (ULift.{u} (Cn (D.rank x.val))) := by
  obtain ⟨a,ha,res⟩ := hd
  let i := x.val
  let W := (Opens.map U.inclusion').obj (R.V i)
  have mem {B : Opens (subspace U)} (h : B ≤ W) (y : img B) : y.val ∈ R.V i := by
    obtain ⟨z,hz,e⟩ := y.property
    rw [← e]
    exact h hz
  let pt {B : Opens (subspace U)} (y : ↥((B : Set (subspace U)) ∩ Set.univ)) : img B :=
    ⟨y.val.val,y.val,y.property.1,rfl⟩
  let val (B : Opens (subspace U)) (h : B ≤ W) :
      ↥(L.obj.obj (op (img B))) →ₗ[ℂ]
        (↥((B : Set (subspace U)) ∩ Set.univ) → ULift.{u} (Cn (D.rank i))) :=
    { toFun := fun s y => ⟨a (img B) s i (pt y) ⟨mem h (pt y)⟩⟩
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have dual (B : Opens (subspace U)) (s : ↥(L.obj.obj (op (img B)))) :
      Dual (cover D R) (img B) (a (img B) s) := by
    exact (show a (img B) s ∈ {t | Dual (cover D R) (img B) t} by rw [← (ha _).2]; exact ⟨s,rfl⟩)
  refine ⟨W,(R.valid i).1,?_⟩
  apply fromValues isClosed_univ val
  · intro B h s t eq
    apply (ha _).1
    funext j y g l
    rw [(dual B s).2 i j y ⟨mem h y⟩ g,(dual B t).2 i j y ⟨mem h y⟩ g]
    have e : a (img B) s i y ⟨mem h y⟩ = a (img B) t i y ⟨mem h y⟩ := by
      rcases y with ⟨_,z,hz,rfl⟩
      exact congrArg ULift.down (congrFun eq ⟨z,hz,trivial⟩)
    rw [e]
  · intro B C h j s y
    exact congrArg ULift.up (res _ _ (U.isOpenEmbedding.functor.map (homOfLE j)) s i (pt y)
      ⟨mem (j.trans h) (pt y)⟩)
  · intro B h s
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    obtain ⟨G,m,e⟩ := (dual B s).1 i (pt y) ⟨mem h (pt y)⟩
    have co : Continuous (fun t : ↥((B : Set (subspace U)) ∩ Set.univ) => t.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    filter_upwards [co.continuousAt.eventually (G.isOpen.eventually_mem m)] with z hz
    exact congrArg ULift.up (e (pt z) _ hz)
  · intro B h v
    let t : DualData (cover D R) (img B) :=
      fun j y _ l => ∑ p, v.down p * entry D R.F i j y.val p l
    have ht : Dual (cover D R) (img B) t := by
      constructor
      · intro j y g
        obtain ⟨G,r,o,m⟩ := mem_nhds_iff.mp (R.lc i j y.val (mem h y) g.down)
        refine ⟨⟨G,o⟩,m,fun z _ hz => ?_⟩
        have eq : entry D R.F i j z.val = entry D R.F i j y.val := r hz
        simp only [t,eq]
      · intro j k y g f l
        change (∑ p, v.down p * entry D R.F i k y.val p l) =
          ∑ q, (∑ p, v.down p * entry D R.F i j y.val p q) * entry D R.F j k y.val q l
        simp_rw [Connection.product D R b i j k y.val (mem h y) g.down f.down,
          Finset.mul_sum,Finset.sum_mul,mul_assoc]
        exact Finset.sum_comm
    obtain ⟨s,hs⟩ := (show t ∈ Set.range (a (img B)) by rw [(ha _).2]; exact ht)
    refine ⟨s,fun y => ?_⟩
    change ULift.up (a (img B) s i (pt y) _) = v
    rw [hs]
    apply ULift.ext
    funext l
    simp [t,entry,b.1 i (pt y).val ((R.valid i).2.1 (mem h (pt y))),Pi.single_apply]
end

lemma rankSupport {D : LocalConnection A} {R : Reduction D} (b : Connection.Bundle D)
    {L : VectorSheaf X} (hd : IsDual (cover D R) L) (U : Opens X) (x : U) :
    x ∈ vectorSupport ((restrictVectors X U).obj L) ↔ D.rank x.val ≠ 0 := by
  obtain ⟨W,m,h⟩ := dualChart D R b hd U x
  constructor
  · intro hn hz
    have : IsEmpty (Fin (D.rank x.val)) := by rw [hz]; infer_instance
    obtain ⟨a,inj,_⟩ := h
    let F := (restrictVectors X U).obj L
    have z (s : vectorStalk F x) : s = 0 := by
      obtain ⟨B,i,hx,t,rfl⟩ := exists_le_germ_eq F.obj s m
      rw [(inj B i).subsingleton.elim t 0,map_zero]
    obtain ⟨s,t,ne⟩ := hn
    exact ne ((z s).trans (z t).symm)
  · intro hn
    have : Nonempty (Fin (D.rank x.val)) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
    exact nonzeroLocal h m trivial

lemma zeroModel {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℕ)
    (h : ∀ k : ℕ, K.ExactAt (k+1)) :
    ∃ a : (single _ up 0).obj (K.homology 0) ⟶ K, QuasiIso a := by
  let g := K.isoHomologyπ₀
  let a := mkHomFromSingle (K := K) (j := 0) (g.inv ≫ K.iCycles 0)
    (by intro i _; rw [Category.assoc,iCycles_d,comp_zero])
  refine ⟨a,(quasiIso_iff _).mpr ?_⟩
  rintro (_|k)
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have e : cyclesMap a 0 = (singleObjCyclesSelfIso up 0 _).hom ≫ g.inv := by
      apply (cancel_mono (K.iCycles 0)).mp
      rw [cyclesMap_i,singleObjCyclesSelfIso_hom]
      simp only [a,mkHomFromSingle_f,Category.assoc]
    have E : homologyMap a 0 = (singleObjHomologySelfIso up 0 _).hom := by
      apply (cancel_epi (((single C up 0).obj (K.homology 0)).homologyπ 0)).mp
      rw [homologyπ_naturality,e,Category.assoc,homologyπ_singleObjHomologySelfIso_hom]
      change _ ≫ g.inv ≫ g.hom = _
      rw [Iso.inv_hom_id,Category.comp_id,singleObjCyclesSelfIso_hom]
    rw [E]
    infer_instance
  · exact (quasiIsoAt_iff_exactAt a _ (exactAt_single_obj up 0 _ _ (Nat.succ_ne_zero k))).mpr (h k)

lemma flatSS {D : LocalConnection A} {R : Reduction D} (b : Connection.Bundle D)
    (K : CochainComplex (VectorSheaf X) ℕ) (hK : ∀ k, K.ExactAt (k+1))
    (hd : IsDual (cover D R) (K.homology 0))
    (e : coordinateChart A n) (U : Opens X) (h : U ≤ chartDomain e)
    [EnoughInjectives (VectorSheaf (subspace U))] (x : U) (ζ : Cn n) :
    inSS e U (((restrictVectors X U).mapHomologicalComplex up).obj K) x ζ ↔
      D.rank x.val ≠ 0 ∧ ζ = 0 := by
  let H := embedding e h
  let : Nonempty (subspace U) := ⟨x⟩
  let := H.singletonChartedSpace
  let : IsManifold 𝓘(ℝ,Model.{u} n) ∞ (subspace U) := H.isManifold_singleton
  let T := restrictVectors X U
  let L := T.obj (K.homology 0)
  have lc : locallyConstant L := by
    intro y
    obtain ⟨W,m,c⟩ := dualChart D R b hd U y
    exact ⟨W,m,_,_,_,c⟩
  obtain ⟨a,qa⟩ := zeroModel K hK
  let d := (singleMapHomologicalComplex T up 0).app (K.homology 0)
  let f := d.inv ≫ (T.mapHomologicalComplex up).map a
  have : PreservesFiniteLimits T := inferInstanceAs (PreservesFiniteLimits (restrictVectors X U))
  have : PreservesFiniteColimits T := inferInstanceAs (PreservesFiniteColimits (restrictVectors X U))
  have : QuasiIso ((T.mapHomologicalComplex up).map a) := quasiIso_map_of_preservesHomology a T
  have q : QuasiIso f := by unfold f; infer_instance
  have eq : natSS (Model.{u} n) ((T.mapHomologicalComplex up).obj K) =
      {p | p.proj ∈ vectorSupport L ∧ p.snd = 0} :=
    (natMap _ f).symm.trans ((natSingle _ L 0).trans (localSystemSS _ _ L lc))
  have z : realCov.{u} (0 : Cn n) = 0 := by
    ext v
    change (cotangentPairing 0 v.down).re = 0
    simp [cotangentPairing]
  unfold inSS
  rw [exists_prop_of_true H]
  change (⟨x,realCov ζ⟩ : MicroSpec.Cotangent (Model.{u} n) (subspace U)) ∈
    natSS _ ((T.mapHomologicalComplex up).obj K) ↔ _
  rw [eq]
  change (x ∈ vectorSupport L ∧ realCov.{u} ζ = 0) ↔ _
  exact and_congr (rankSupport b hd U x) (by rw [← z,(identify.{u} n).1.injective.eq_iff])

/-- In the preferred chart the inverse derivative is the identity. Thus the half-space test is precisely annihilation of the tangent subspace on the closed locus. -/
lemma chartTest [EnoughInjectives (VectorSheaf X)]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    (Y : Set X) (hy : IsClosed Y) (F : VectorSheaf X)
    (hc : constantOn F Y ⊤ (ULift.{u} ℂ)) (x : X) (ξ : E →L[ℝ] ℝ)
    (P : Submodule ℝ E)
    (hp : x ∈ Y → ∀ z : X, z ∈ Y ↔ chartAt E x z - chartAt E x x ∈ P) :
    (⟨x,ξ⟩ : MicroSpec.Cotangent E X) ∈ MicroSpec.sheafMicrosupport E F ↔
      x ∈ Y ∧ ∀ v ∈ P, ξ v = 0 := by
  let e := chartAt E x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ e.source := mem_chart_source E x
  have fr (v : E) : frame e v x = v := by
    have q : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x v = v := by
      rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ,E)) hx]
      exact tangentCoordChange_self (I := 𝓘(ℝ,E)) (v := v) (mem_extChartAt_source (I := 𝓘(ℝ,E)) x)
    exact (congrArg (fun w => frame e w x) q.symm).trans (frame_surj he hx v)
  constructor
  · intro hm
    have m : x ∈ Y := by
      by_contra hn
      exact excludeAboveZero (U := ⟨Yᶜ,hy.isOpen_compl⟩) (F := F)
        (⟨x,ξ⟩ : MicroSpec.Cotangent E X) hn (fun _ hz => offY hy hc trivial hz) hm
    refine ⟨m,fun v hv => ?_⟩
    by_contra hn
    exact LocalPair.exclude hy hc he hx trivial P (fun z _ => hp m z) ξ ⟨v,hv⟩
      (by change ξ (frame e v x) ≠ 0; rw [fr]; exact hn) hm
  · rintro ⟨m,q⟩
    apply conormal_subset E hc
    apply normalOfFrame he hx m P (fun z _ => hp m z)
    intro v
    change ξ (frame e v.val x) = 0
    rw [fr]
    exact q _ v.property

lemma plane (ζ : Cn (n+1)) :
    (∀ v : Model.{u} (n+1), v.down 0 = 0 → realCov ζ v = 0) ↔
      ∃ c, ζ = Pi.single 0 c := by
  let P : Submodule ℂ (Cn (n+1)) := LinearMap.ker (LinearMap.proj 0)
  constructor
  · intro h
    have t := ((identify.{u} _).2 ζ P).mp (fun v hv => h ⟨v⟩ hv)
    refine ⟨ζ 0,?_⟩
    funext j
    by_cases hj : j = 0
    · simp [hj]
    · have q := t (Pi.single j 1) (show (Pi.single j 1 : Cn (n+1)) 0 = 0 by simp [Ne.symm hj])
      simpa [pair_single,hj] using q
  · rintro ⟨c,rfl⟩ v hv
    change (cotangentPairing (Pi.single 0 c) v.down).re = 0
    simp [cotangentPairing,Pi.single_apply,hv]

theorem flatComparison : flatType.{u} := by
  intro X B O D b
  obtain ⟨R,M,r,c,geom,soln⟩ := flatConnection O D b
  refine ⟨R,M,r,c,?_⟩
  intro T I
  obtain ⟨hk,hd⟩ := soln T I
  refine ⟨hd,?_⟩
  intro n e U h _ x ζ
  have ss := flatSS b _ hk hd e U h x ζ
  refine ⟨ss,fun F g => ?_⟩
  rw [geom F U g e]
  exact ss.trans ⟨fun t => ⟨x.property,t⟩,fun t => t.2⟩

lemma divisorSS (e : coordinateChart A (n+1)) (U : Opens X) (h : U ≤ chartDomain e)
    [EnoughInjectives (VectorSheaf (subspace U))]
    (K L : CochainComplex (VectorSheaf (subspace U)) ℕ)
    (a : K ⟶ L) (b : (single _ up 1).obj (supported e U) ⟶ L)
    [QuasiIso a] [QuasiIso b]
    (hc : IsClosed {x : subspace U | e.val x.val 0 = 0} →
      constantOn (supported e U) {x | e.val x.val 0 = 0} ⊤ (ULift.{u} ℂ))
    (x : subspace U) (ζ : Cn (n+1)) :
    inSS e U K x ζ ↔ e.val x.val 0 = 0 ∧ ∃ c, ζ = Pi.single 0 c := by
  let H := embedding e h
  let : Nonempty (subspace U) := ⟨x⟩
  let := H.singletonChartedSpace
  let : IsManifold 𝓘(ℝ,Model.{u} (n+1)) ∞ (subspace U) := H.isManifold_singleton
  let Y : Set (subspace U) := {y | e.val y.val 0 = 0}
  have hy : IsClosed Y :=
    isClosed_eq ((continuous_apply 0).comp (continuous_uliftDown.comp H.continuous)) continuous_const
  let P : Submodule ℝ (Model.{u} (n+1)) :=
    LinearMap.ker ((LinearMap.proj 0 : (Fin (n+1) → ℂ) →ₗ[ℝ] ℂ).comp
      (LinearIsometryEquiv.ulift ℝ (Cn (n+1))).toLinearEquiv.toLinearMap)
  have hp (m : x ∈ Y) (z : subspace U) :
      z ∈ Y ↔ chartAt (Model.{u} (n+1)) x z - chartAt (Model.{u} (n+1)) x x ∈ P := by
    change e.val z.val 0 = 0 ↔ e.val z.val 0 - e.val x.val 0 = 0
    rw [show e.val x.val 0 = 0 from m,sub_zero]
  unfold inSS
  rw [exists_prop_of_true H]
  change (⟨x,realCov ζ⟩ : MicroSpec.Cotangent (Model.{u} (n+1)) (subspace U)) ∈
    natSS (Model.{u} (n+1)) K ↔ _
  rw [natMap _ a,← natMap _ b,natSingle]
  exact (chartTest Y hy _ (hc hy) x (realCov ζ) P hp).trans (and_congr Iff.rfl (plane.{u} ζ))

/-- Use the sheafification unit to produce constant sections, then identify their germs on and off the closed locus. -/
lemma constantPush (S : X → Prop) (hs : IsClosed {x | S x}) :
    constantOn (pushConst S) {x | S x} ⊤ (ULift.{u} ℂ) := by
  apply viaStalks _ _ hs ((restrictC S).app (op ⊤)).hom _ (off_locus S hs)
  intro x hx
  let y : locusSpace S := ⟨x,hx⟩
  have eq : (fun c : ULift.{u} ℂ =>
      germ (pushConst S).obj ⊤ x trivial ((restrictC S).app (op ⊤) c)) =
      ((vs X x).map (restrictConstant S)) ∘ element x ∘ ULift.down := by
    funext c
    exact (extendConst_element _ (restrictC S) x c.down).symm
  refine (congrArg Function.Bijective eq).mpr ?_
  exact (at_locus S y).comp ((element_bij x).comp Equiv.ulift.bijective)

theorem divisorComparison : divisorType.{u} := by
  intro X A O n e U h
  obtain ⟨z,Z,P,hz,hm,hp,geom,soln⟩ := Hypersurface.divisor O e U h
  refine ⟨z,Z,P,hz,hm,hp,geom,?_⟩
  intro T I
  obtain ⟨K,a,b,qa,qb⟩ := soln T I
  refine ⟨K,a,b,qa,qb,?_⟩
  intro _ x ζ
  have ss := divisorSS e U h _ K a b (constantPush (fun y : subspace U => e.val y.val 0 = 0)) x ζ
  have c := ss.trans (geom x ζ).1.symm
  exact ⟨c,fun F hf => c.trans ((geom x ζ).2 F hf).symm⟩

end JointExpansions.AN19.Comparison
