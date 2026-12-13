import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GraphPullbackAndChowProjection
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotProduct
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Moving
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotChowDescent
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open scoped TensorProduct AlgebraicGeometry

universe u
noncomputable section
namespace GeoVolumeTwo.MotProduct
open MotChowDescent

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] {n : ℕ} {f : Y ⟶ X}

/-- The auxiliary finiteness fields in a variety follow from its structure morphism. -/
def varietyOfSmoothProjective {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [Smooth p]
    (hp : ClassicallyProjective p) (n : ℕ) (hd : PureDimensional X n) : Variety k :=
  letI := SchemeFoundations.ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  ⟨X, p, inferInstance, hp, inferInstance,
    Specs.SchemeFoundations.CartierRestrictionOfCycles.noetherianSource p, n, hd⟩

theorem pull_unique {r : ℤ} (A B : Pull f r) : A = B := by
  have h : A.integral = B.integral := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) x
    exact DFunLike.congr_fun (A.lifts.trans B.lifts.symm) a
  cases A
  cases B
  congr

theorem pull_class {r : ℤ} (A : Pull f r) (a : Cycles X r) :
    A.map (1 ⊗ₜ[ℤ] cycleClass r a) = 1 ⊗ₜ[ℤ] cycleClass r (extendCycles f r a) :=
  congrArg (fun u : Chow Y r => (1 : ℚ) ⊗ₜ[ℤ] u) (DFunLike.congr_fun A.lifts a)

section
variable (P : ∀ i, Pull f i) (inj : ∀ i, Function.Injective (P i).map)
  {m : Multiplication X n} {t : Multiplication Y n}

include inj in
theorem reflect_grade {r s : ℤ} (h : r = s) {a : ChowQ X r} {b : ChowQ X s}
    (e : HEq ((P r).map a) ((P s).map b)) : HEq a b := by
  subst s
  exact heq_of_eq (inj _ (eq_of_heq e))

include inj in
theorem descend_proper (h : Compatible f m t) (ht : ProperFormula t)
    (hc : CycleComparison f n) : ProperFormula m := by
  intro i j a b hab
  apply inj _
  rw [h i j (P i) (P j) (P _), pull_class, pull_class, pull_class,
    ht i j _ _ (hc i j a b hab).1, (hc i j a b hab).2]

include inj in
theorem descend_laws (h : Compatible f m t) (ht : Laws t)
    (hc : CycleComparison f n)
    (hu : extendCycles f n (closedCycle n (𝟙 X)) = closedCycle n (𝟙 Y)) :
    Laws m := by
  refine ⟨descend_proper P inj h ht.proper hc, ?_, ?_, ?_⟩
  · intro i j a b
    apply reflect_grade P inj (by omega)
    rw [h i j (P i) (P j) (P _), h j i (P j) (P i) (P _)]
    exact ht.comm _ _ _ _
  · intro i j l a b c
    apply reflect_grade P inj (by omega)
    rw [h _ l (P _) (P l) (P _), h i (j+l-n) (P i) (P _) (P _),
      h i j (P i) (P j) (P _), h j l (P j) (P l) (P _)]
    exact ht.assoc _ _ _ _ _ _
  · intro i a
    apply reflect_grade P inj (by omega)
    rw [h n i (P n) (P i) (P _), pull_class, hu]
    exact ht.unit _ _

include inj in
theorem lift_product (t : Multiplication Y n)
    (stable : ∀ i j a b, t i j ((P i).map a) ((P j).map b) ∈
      LinearMap.range (P (i+j-n)).map) :
    ∃! m : Multiplication X n, Compatible f m t := by
  choose d hd using fun i j a b => LinearMap.mem_range.mp (stable i j a b)
  let m : Multiplication X n := fun i j =>
    { toFun := fun a =>
        { toFun := d i j a
          map_add' := by
            intro b c
            apply inj _
            simp only [hd, map_add]
          map_smul' := by
            intro q b
            apply inj _
            simp only [RingHom.id_apply, hd, map_smul] }
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro c
        apply inj _
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hd, map_add]
      map_smul' := by
        intro q a
        apply LinearMap.ext
        intro c
        apply inj _
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          hd, map_smul] }
  refine ⟨m, ?_, ?_⟩
  · intro i j A B C a b
    rw [pull_unique A (P i), pull_unique B (P j), pull_unique C (P _)]
    exact hd i j a b
  · intro m' hm'
    funext i j
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact inj _ ((hm' i j (P i) (P j) (P _) a b).trans (hd i j a b).symm)
end

/-- The image of each base Chow group consists of the fixed classes.
Equivariance puts products of two such classes back in the image. -/
theorem descend_product {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
    (D : ∀ r, Diagram p K r) (hD : ∀ r, Descent (D r))
    (t : Multiplication (stage p K) n)
    (equivariance : ∀ σ : K ≃ₐ[k] K, Compatible (change p σ.toAlgHom) t t) :
    ∃! m : Multiplication X n, Compatible (proj p K) m t := by
  apply lift_product (fun i => (D i).base) (fun i => (hD i).1)
  intro i j a b
  apply ((hD _).2 _).mpr
  intro σ
  have fixed (r : ℤ) (x : ChowQ X r) : Fixed (D r) ((D r).base.map x) :=
    ((hD r).2 _).mp ⟨x, rfl⟩
  rw [equivariance σ i j ((D i).action σ) ((D j).action σ) ((D _).action σ),
      fixed i a σ, fixed j b σ]

open TopologicalSpace
open private genericDimensionOverFieldExtension from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange
open private flat_generalizing from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private genericPointsIn_iff exists_generic_specializes pointDim_mono dim_le_of_closureDim_le from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles

theorem pure_stage (V : Variety k) (K : Type u) [Field K] [Algebra k K] :
    PureDimensional (stage V.p K) V.dim := by
  have := flatProj V.p K
  intro z hz
  rw [genericDimensionOverFieldExtension k K V.p _ _
    (IsPullback.of_hasPullback V.p (specMap k K)) z hz]
  exact V.pure _ (SchemeFoundations.FlatCycleFunctoriality.genericMapsToGeneric
    (proj V.p K) (flat_generalizing _) z hz)

abbrev overField (V : Variety k) (K : Type u) [Field K] [Algebra k K] : Variety K :=
  ⟨_, pullback.snd V.p (specMap k K), inferInstance,
    SchemeFoundations.ProjectiveMorphismCalculus.classicallyProjective_baseChange
      (IsPullback.of_hasPullback _ _) V.projective,
    inferInstance, inferInstance, V.dim, pure_stage V K⟩

omit [AlgebraicGeometry.IsNoetherian X] in
theorem support_image [Flat f] {r : ℤ} (a : Cycles X r) (x : CyclePoint Y r)
    (hx : x ∈ (extendCycles f r a).support) :
    ∃ y ∈ a.support, f x.val = y.val := by
  by_contra! h
  apply Finsupp.mem_support_iff.mp hx
  apply extendOff
  intro y e
  exact Finsupp.notMem_support_iff.mp (fun hy => h y hy e)

omit [AlgebraicGeometry.IsNoetherian X] in
theorem extend_meet [Flat f] (dim : ∀ z, pointDim z ≤ pointDim (f z))
    {i j : ℤ} {a : Cycles X i} {b : Cycles X j} (hab : CyclesMeetProperly n a b) :
    CyclesMeetProperly n (extendCycles f i a) (extendCycles f j b) := by
  intro x hx y hy z hz
  obtain ⟨u, hu, hxu⟩ := support_image a x hx
  obtain ⟨v, hv, hyv⟩ := support_image b y hy
  have mem := ((genericPointsIn_iff (isClosed_closure.inter isClosed_closure) z).mp hz).1
  apply (dim z).trans
  let S := closure ({u.val} : Set X) ∩ closure ({v.val} : Set X)
  have hs : IsClosed S := isClosed_closure.inter isClosed_closure
  have h : f z ∈ S := by
    unfold S
    rw [← hxu, ← hyv]
    exact ⟨((specializes_iff_mem_closure.mpr mem.1).map f.continuous).mem_closure,
      ((specializes_iff_mem_closure.mpr mem.2).map f.continuous).mem_closure⟩
  have : QuasiSober S := hs.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨w, hw, hwz⟩ := exists_generic_specializes (⟨f z,h⟩ : S)
  have sp : w.val ⤳ f z := Topology.IsInducing.subtypeVal.specializes_iff.mpr hwz
  apply le_trans _ (hab u hu v hv w.val ⟨w,hw,rfl⟩)
  exact pointDim_mono sp

theorem descend_from_closure [IsAlgClosure k K] (V : Variety k)
    (t : Multiplication (stage V.p K) V.dim) (ht : Laws t)
    (equivariance : ∀ σ : K ≃ₐ[k] K, Compatible (change V.p σ.toAlgHom) t t)
    (hc : CycleComparison (proj V.p K) V.dim)
    (hu : extendCycles (proj V.p K) V.dim (closedCycle V.dim (𝟙 V.space)) =
      closedCycle V.dim (𝟙 (stage V.p K))) :
    ∃! m : Multiplication V.space V.dim, Compatible (proj V.p K) m t ∧ Laws m := by
  choose D hD using fun r => descent (K := K) V.p r
  obtain ⟨m, hm, unique⟩ := descend_product D (fun r => (hD r).2.2) t equivariance
  exact ⟨m, ⟨hm, descend_laws (fun r => (D r).base) (fun r => (hD r).2.2.1)
    hm ht hc hu⟩, fun m' h => unique m' h.1⟩

open private closedCycle_iso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

theorem whole_cycle (r : ℤ) :
    closedCycle r (𝟙 X) = closedCycle r (⊥ : X.IdealSheafData).subschemeι := by
  let i := (⊥ : X.IdealSheafData).subschemeι
  have : IsIso i := by unfold i; infer_instance
  exact closedCycle_iso i (𝟙 X) (asIso i).symm (IsIso.inv_hom_id i) r

theorem extend_unit (hc : PreservesClosed f) (hd : PureDimensional X n) :
    extendCycles f n (closedCycle n (𝟙 X)) = closedCycle n (𝟙 Y) := by
  have dim : topologicalKrullDim X ≤ (n : WithBot ℕ∞) := by
    apply dim_le_of_closureDim_le
    intro x
    obtain ⟨y,hy,h⟩ := exists_generic_specializes x
    exact (pointDim_mono h).trans (hd y hy).le
  have bound : topologicalKrullDim (⊥ : X.IdealSheafData).subscheme ≤ dimBound n := by
    let i := (⊥ : X.IdealSheafData).subschemeι
    have : IsIso i := by unfold i; infer_instance
    have e : topologicalKrullDim (⊥ : X.IdealSheafData).subscheme = topologicalKrullDim X :=
      i.homeomorph.isHomeomorph.topologicalKrullDim_eq _
    simpa [e,dimBound] using dim
  rw [whole_cycle, hc _ _ bound]
  exact (congrArg (fun I : Y.IdealSheafData => closedCycle n I.subschemeι)
    (Scheme.IdealSheafData.comap_bot f)).trans (whole_cycle _).symm

/-- Moving one argument suffices, even for semilinear changes of field. -/
def CanMove (X : Scheme.{u}) [IsNoetherian X] (n : ℕ) : Prop :=
  ∀ {i j : ℤ} (a : Cycles X i) (b : Cycles X j),
    ∃ c, cycleClass i c = cycleClass i a ∧ CyclesMeetProperly n c b

open private moveAgainstCycle from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts

theorem integral_move [IsAlgClosed k] [IsIntegral X] (p : X ⟶ Spec (.of k))
    [Smooth p] (hp : ClassicallyProjective p) (hd : PureDimensional X n) :
    CanMove X n := by
  have h := hd (genericPoint X) (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
  rw [pointDim, genericPoint_closure] at h
  intro i j a b
  exact moveAgainstCycle p hp n
    (((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _).symm.trans h) a b

theorem representatives (move : CanMove X n) {i j : ℤ} (x : ChowQ X i) (y : ChowQ X j) :
    ∃ (q r : ℚ) (a : Cycles X i) (b : Cycles X j), CyclesMeetProperly n a b ∧
      x = q • ((1 : ℚ) ⊗ₜ[ℤ] cycleClass i a) ∧ y = r • ((1 : ℚ) ⊗ₜ[ℤ] cycleClass j b) := by
  obtain ⟨q, u, rfl⟩ := Moving.singleFraction x
  obtain ⟨r, v, rfl⟩ := Moving.singleFraction y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X i) u
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X j) v
  obtain ⟨c, e, h⟩ := move a b
  refine ⟨q,r,c,b,h,?_,?_⟩
  · rw [e, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
  · rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl

theorem compatible_of_move {m : Multiplication X n} {t : Multiplication Y n}
    (move : CanMove X n) (hm : ProperFormula m) (ht : ProperFormula t)
    (hc : CycleComparison f n) : Compatible f m t := by
  intro i j A B C x y
  obtain ⟨q,r,a,b,hab,rfl,rfl⟩ := representatives move x y
  simp only [map_smul, LinearMap.smul_apply, hm i j a b hab, pull_class,
    ht i j _ _ (hc i j a b hab).1, (hc i j a b hab).2]

theorem product_unique (move : CanMove X n) {m t : Multiplication X n}
    (hm : ProperFormula m) (ht : ProperFormula t) : m = t := by
  funext i j
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨q,r,a,b,hab,rfl,rfl⟩ := representatives move x y
  simp only [map_smul, LinearMap.smul_apply, hm i j a b hab, ht i j a b hab]

open Specs.SchemeFoundations.ChowIntersectionRing (ComponentPresentation)
open private pointDim_closed_image closedCyclePoint restrictCycles restrictCycles_apply
  restrict_push_same restrict_push_other push_restrict_sum closedChowPush from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing
open private properIn_iff_pointwise from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections

section Components
attribute [local instance] ComponentPresentation.isOpen ComponentPresentation.isClosed
  ComponentPresentation.noetherian ComponentPresentation.integral ComponentPresentation.smooth
variable {p : X ⟶ Spec (.of k)} {ι : Type u} (E : ComponentPresentation p ι)

omit [AlgebraicGeometry.IsNoetherian X] in
theorem lift_specialization (l : ι) {r : ℤ} (a : Cycles X r) (x : CyclePoint X r)
    (hx : x ∈ a.support) (z : E.scheme l) (hz : x.val ⤳ E.inclusion l z) :
    ∃ u ∈ (restrictCycles (E.inclusion l) r a).support, u.val ⤳ z := by
  obtain ⟨w,hw⟩ := hz.mem_open (E.inclusion l).isOpenEmbedding.isOpen_range ⟨z,rfl⟩
  let u : CyclePoint (E.scheme l) r := ⟨w, by
    rw [← pointDim_closed_image (E.inclusion l), hw]
    exact x.property⟩
  refine ⟨u, ?_, (E.inclusion l).isEmbedding.isInducing.specializes_iff.mp ?_⟩
  · rw [Finsupp.mem_support_iff, restrictCycles_apply,
      show closedCyclePoint (E.inclusion l) r u = x from Subtype.ext hw]
    exact Finsupp.mem_support_iff.mp hx
  · change E.inclusion l w ⤳ _
    rwa [hw]

omit [AlgebraicGeometry.IsNoetherian X] in
theorem meet_of_components {i j : ℤ} (a : Cycles X i) (b : Cycles X j)
    (h : ∀ l, CyclesMeetProperly n (restrictCycles (E.inclusion l) i a)
      (restrictCycles (E.inclusion l) j b)) : CyclesMeetProperly n a b := by
  intro x hx y hy
  apply (properIn_iff_pointwise (isClosed_closure.inter isClosed_closure)).mpr
  intro z hz
  have mem : z ∈ ⋃ l, Set.range (E.inclusion l) := by rw [E.cover]; trivial
  obtain ⟨l,w,rfl⟩ := Set.mem_iUnion.mp mem
  obtain ⟨u,hu,hw⟩ := lift_specialization E l a x hx w (specializes_iff_mem_closure.mpr hz.1)
  obtain ⟨v,hv,hw'⟩ := lift_specialization E l b y hy w (specializes_iff_mem_closure.mpr hz.2)
  rw [pointDim_closed_image]
  exact (properIn_iff_pointwise (isClosed_closure.inter isClosed_closure)).mp
    (h l u hu v hv) w ⟨hw.mem_closure,hw'.mem_closure⟩

include E in
theorem move_components [Finite ι] (move : ∀ l, CanMove (E.scheme l) n) :
    CanMove X n := by
  classical
  let := Fintype.ofFinite ι
  intro i j a b
  choose c eq meet using fun l => move l (restrictCycles (E.inclusion l) i a)
    (restrictCycles (E.inclusion l) j b)
  refine ⟨∑ l, properPush (E.inclusion l) i (c l), ?_, ?_⟩
  · conv_rhs => rw [← push_restrict_sum E i a]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => congrArg (closedChowPush (E.inclusion l) i) (eq l)
  · apply meet_of_components E
    intro l
    rw [map_sum, Finset.sum_eq_single l, restrict_push_same]
    · exact meet l
    · exact fun t _ h => restrict_push_other E h i _
    · simp

omit [AlgebraicGeometry.IsNoetherian X] in
theorem component_pure (hd : PureDimensional X n) (l : ι) :
    PureDimensional (E.scheme l) n := by
  intro z hz
  rw [← pointDim_closed_image (E.inclusion l)]
  exact hd _ (SchemeFoundations.FlatCycleFunctoriality.genericMapsToGeneric _
    (flat_generalizing (E.inclusion l)) z hz)

theorem move_closed [IsAlgClosed k] (V : Variety k) : CanMove V.space V.dim := by
  obtain ⟨ι,hι,⟨E⟩⟩ := SchemeFoundations.ChowIntersectionRing.smoothProjectiveComponents
    V.p V.projective
  exact move_components E (fun l => integral_move _ (E.projective l) (component_pure E V.pure l))

end Components

open SchemeFoundations.ChowCycleGroups (moduleSupportClosed closedModuleCoherent)
open SchemeFoundations.ProperIntersectionTorCycle (moduleCycle_eq_length coherentTor
  smoothStalks stalkTorVanishes coherentProduct)
open SchemeFoundations.CartierRestrictionStalks (coherentPullback)
open private support_pullback supportDim_le_of_pointDim_le pointDim_le_of_mem_closed
  pullbackStalkLength inverseImageClosureStalkLength from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private intersectionCycle_apply_eq_torCoefficient from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open private properIn_iff_dim range_reducedClosureι reducedClosure_moduleSupport
  reducedClosure_moduleSupport_dim cycleProductLeft cycleProductRight addHom_eq_on_cycle from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections
open private pullbackTorStalk from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts
open private coherent_isQuasicoherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private moduleCycle_eq_of_stalkLength from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatCycleFunctoriality

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] in
theorem dim_preimage (d : ∀ z, pointDim z ≤ pointDim (f z)) {S : Set X} (hs : IsClosed S)
    {r : ℤ} (hd : topologicalKrullDim S ≤ dimBound r) :
    topologicalKrullDim (f ⁻¹' S) ≤ dimBound r :=
  supportDim_le_of_pointDim_le (hs.preimage f.continuous) _ fun z hz =>
    (d z).trans ((pointDim_le_of_mem_closed hs hz).trans hd)

section Extension
variable {L : Type u} [Field L] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
  [QuasiCompact p] (q : Y ⟶ Spec (.of L)) [LocallyOfFiniteType q] [QuasiCompact q]

/- The projection from an algebraic closure need not be locally of finite type.
The stalk length formula supplies the multiplicity at each generic point of
the inverse image, including when this inverse image is nonreduced. -/
include p q in
theorem extend_module [Flat f] (d : ∀ z, pointDim z ≤ pointDim (f z))
    (F : X.Modules) (hF : IsCoherent F) (r : ℤ)
    (hd : topologicalKrullDim (moduleSupport F) ≤ dimBound r) :
    extendCycles f r (moduleCycle r F) = moduleCycle r ((Scheme.Modules.pullback f).obj F) := by
  let G := (Scheme.Modules.pullback f).obj F
  have hs := moduleSupportClosed F hF
  have hg : topologicalKrullDim (moduleSupport G) ≤ dimBound r := by
    unfold G
    rw [support_pullback f F hF]
    exact dim_preimage d hs hd
  ext x
  rw [moduleCycle_eq_length q _ _ (coherentPullback f F hF) hg x,
    pullbackStalkLength f F hF x.val, inverseImageClosureStalkLength, ENat.toNat_mul, Nat.cast_mul]
  by_cases h : HasDimension (pointDim (f x.val)) r
  · let y : CyclePoint X r := ⟨f x.val,h⟩
    rw [extendAt f _ d x y rfl, moduleCycle_eq_length p _ _ hF hd y]
  · have off : f x.val ∉ moduleSupport F := by
      intro mem
      apply h
      refine ⟨x.property.1, le_antisymm ?_ (x.property.2 ▸ d _)⟩
      rw [dimBound, ite_eq_left x.property.1] at hd
      exact (pointDim_le_of_mem_closed hs mem).trans hd
    have : Subsingleton (ModuleStalk F (f x.val)) := not_nontrivial_iff_subsingleton.mp off
    rw [extendOff f _ x (fun y e => (h (e.symm ▸ y.property)).elim)]
    simp [Module.length_eq_zero]

open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler
  (cutoffEuler_eq_of_vanishes_above ringKrullDim_eq_regularLocalDimension)

include p in
theorem euler_cycle [Smooth p] (hn : topologicalKrullDim X ≤ (n : WithBot ℕ∞))
    (F G : X.Modules) (hF : IsCoherent F) (r : ℤ)
    (hd : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤ dimBound r)
    (T : ℕ → X.Modules) (hT : ∀ l, IsTorSheaf F G (T l) l ∧
      moduleSupport (T l) ⊆ moduleSupport F ∩ moduleSupport G) (x : CyclePoint X r) :
    (∑ l ∈ Finset.range (n+1), ((-1 : ℤ)^l) • moduleCycle r (T l)) x =
      torCoefficient F G x.val := by
  let : PartialOrder X := specializationOrder X
  have := smoothStalks p x.val
  let H := (IsLocalRing.maximalIdeal (X.presheaf.stalk x.val)).spanFinrank
  have bound : H ≤ n := by
    have h : (H : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
      apply le_trans _ hn
      have e : ringKrullDim (X.presheaf.stalk x.val) = (H : WithBot ℕ∞) :=
        ringKrullDim_eq_regularLocalDimension _
      rw [← e, ringKrullDim_stalk_eq_coheight]
      have hle := Order.coheight_le_krullDim x.val
      rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at hle
      exact hle
    exact_mod_cast h
  change _ = CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.cutoffEuler (stalkModule F x.val) (stalkModule G x.val) H
  rw [← cutoffEuler_eq_of_vanishes_above (stalkModule F x.val) (stalkModule G x.val)
    H n bound (fun l hl => stalkTorVanishes p F G x.val hF l hl)]
  change _ = ∑ l ∈ Finset.range (n+1), (-1 : ℤ)^l *
    ((Module.length (X.presheaf.stalk x.val) (stalkTor F G x.val l)).toNat : ℤ)
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨e⟩ := (hT l).1.2.2 x.val
  rw [moduleCycle_eq_length p _ _ (hT l).1.1
    ((Topology.IsEmbedding.inclusion (hT l).2).isInducing.topologicalKrullDim_le.trans hd), e.length_eq]
  simp

include p q in
theorem extend_tor [Flat f] (d : ∀ z, pointDim z ≤ pointDim (f z))
    (F G T : X.Modules) (hF : IsCoherent F) (hG : IsCoherent G)
    (l : ℕ) (hT : IsTorSheaf F G T l) (r : ℤ)
    (hd : topologicalKrullDim (moduleSupport T) ≤ dimBound r)
    (W : Y.Modules) (hW : IsTorSheaf ((Scheme.Modules.pullback f).obj F)
      ((Scheme.Modules.pullback f).obj G) W l) :
    extendCycles f r (moduleCycle r T) = moduleCycle r W := by
  rw [extend_module p q d T hT.1 r hd]
  apply moduleCycle_eq_of_stalkLength
  intro y
  have := coherent_isQuasicoherent hF
  have := coherent_isQuasicoherent hG
  have := coherent_isQuasicoherent hT.1
  obtain ⟨e⟩ := pullbackTorStalk f F G T hT y
  obtain ⟨e'⟩ := hW.2.2 y
  exact (e.trans e'.symm).length_eq

/- Only the upper scheme here needs to be integral and over an algebraically
closed field. Downstairs the two generators already come from reduced
closures. Upstairs the coherent product theorem accounts for all components
and their lengths. The two sums use the same ambient dimension cutoff. -/
include p q in
theorem extend_generators [Smooth p] [Smooth q] [IsSeparated q] [IsIntegral Y]
    [IsAlgClosed L] [Flat f] (d : ∀ z, pointDim z ≤ pointDim (f z))
    (hn : topologicalKrullDim X ≤ (n : WithBot ℕ∞))
    (hy : topologicalKrullDim Y = (n : WithBot ℕ∞)) {i j : ℤ}
    (x : CyclePoint X i) (y : CyclePoint X j)
    (h : ProperIn (closure ({x.val} : Set X) ∩ closure ({y.val} : Set X)) (i+j-n)) :
    extendCycles f _ (cycleProduct n (Finsupp.single x 1) (Finsupp.single y 1)) =
      cycleProduct n (extendCycles f i (Finsupp.single x 1))
        (extendCycles f j (Finsupp.single y 1)) := by
  classical
  let F := closedModule (reducedClosureι x.val)
  let G := closedModule (reducedClosureι y.val)
  let U := (Scheme.Modules.pullback f).obj F
  let V := (Scheme.Modules.pullback f).obj G
  have hF : IsCoherent F := closedModuleCoherent _
  have hG : IsCoherent G := closedModuleCoherent _
  have hU := coherentPullback f F hF
  have hV := coherentPullback f G hG
  have hFG : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤ dimBound (i+j-n) := by
    unfold F G
    rw [reducedClosure_moduleSupport, reducedClosure_moduleSupport]
    exact (properIn_iff_dim (isClosed_closure.inter isClosed_closure)).mp h
  have hUV : topologicalKrullDim ↥(moduleSupport U ∩ moduleSupport V) ≤ dimBound (i+j-n) := by
    unfold U V
    rw [support_pullback f F hF, support_pullback f G hG, ← Set.preimage_inter]
    exact dim_preimage d ((moduleSupportClosed F hF).inter (moduleSupportClosed G hG)) hFG
  have hu : topologicalKrullDim (moduleSupport U) ≤ dimBound i := by
    unfold U
    rw [support_pullback f F hF]
    exact dim_preimage d (moduleSupportClosed F hF) (reducedClosure_moduleSupport_dim x)
  have hv : topologicalKrullDim (moduleSupport V) ≤ dimBound j := by
    unfold V
    rw [support_pullback f G hG]
    exact dim_preimage d (moduleSupportClosed G hG) (reducedClosure_moduleSupport_dim y)
  choose T hT using fun l => coherentTor F G l hF hG
  choose W hW using fun l => coherentTor U V l hU hV
  have downstairs : cycleProduct n (Finsupp.single x 1) (Finsupp.single y 1) =
      ∑ l ∈ Finset.range (n+1), ((-1 : ℤ)^l) • moduleCycle (i+j-n) (T l) := by
    have hd : topologicalKrullDim (IntersectionSupport (reducedClosureι x.val)
        (reducedClosureι y.val)) ≤ dimBound (i+j-n) := by
      unfold IntersectionSupport
      rw [range_reducedClosureι, range_reducedClosureι]
      exact (properIn_iff_dim (isClosed_closure.inter isClosed_closure)).mp h
    ext z
    rw [euler_cycle p hn F G hF _ hFG T hT z]
    simpa [cycleProduct, F, G] using
      intersectionCycle_apply_eq_torCoefficient p _ _ _ hd z
  have left : extendCycles f i (Finsupp.single x 1) = moduleCycle i U := by
    rw [← SchemeFoundations.AssociativityOfProperIntersections.moduleCycle_reducedClosure x]
    exact extend_module p q d F hF i (reducedClosure_moduleSupport_dim x)
  have right : extendCycles f j (Finsupp.single y 1) = moduleCycle j V := by
    rw [← SchemeFoundations.AssociativityOfProperIntersections.moduleCycle_reducedClosure y]
    exact extend_module p q d G hG j (reducedClosure_moduleSupport_dim y)
  rw [downstairs, left, right, (coherentProduct q n hy U V i j hU hV hu hv hUV W
    (fun l => (hW l).1)).2, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_zsmul, extend_tor p q d F G _ hF hG l (hT l).1 _
    ((Topology.IsEmbedding.inclusion (hT l).2).isInducing.topologicalKrullDim_le.trans hFG)
    _ (hW l).1]

open SchemeFoundations.ProperIntersectionTorCycle (cycleProductAddLeft cycleProductAddRight)

include p q in
theorem comparison_integral [Smooth p] [Smooth q] [IsSeparated q] [IsIntegral Y]
    [IsAlgClosed L] [Flat f] (d : ∀ z, pointDim z ≤ pointDim (f z))
    (hn : topologicalKrullDim X ≤ (n : WithBot ℕ∞))
    (hy : topologicalKrullDim Y = (n : WithBot ℕ∞)) : CycleComparison f n := by
  intro i j a b h
  refine ⟨extend_meet d h, ?_⟩
  apply addHom_eq_on_cycle
    ((extendCycles f _).comp (cycleProductLeft cycleProductAddLeft n b))
    ((cycleProductLeft cycleProductAddLeft n (extendCycles f _ b)).comp (extendCycles f i)) a
  intro x hx
  apply addHom_eq_on_cycle
    ((extendCycles f _).comp (cycleProductRight cycleProductAddRight n (Finsupp.single x 1)))
    ((cycleProductRight cycleProductAddRight n (extendCycles f i (Finsupp.single x 1))).comp
      (extendCycles f j)) b
  intro y hy'
  exact extend_generators p q d hn hy x y (h x hx y hy')

end Extension

omit [AlgebraicGeometry.IsNoetherian X] in
theorem pure_bound (hd : PureDimensional X n) : topologicalKrullDim X ≤ (n : WithBot ℕ∞) := by
  apply dim_le_of_closureDim_le
  intro x
  obtain ⟨y,hy,h⟩ := exists_generic_specializes x
  exact (pointDim_mono h).trans (hd y hy).le

omit [AlgebraicGeometry.IsNoetherian X] in
theorem pure_eq [IsIntegral X] (hd : PureDimensional X n) :
    topologicalKrullDim X = (n : WithBot ℕ∞) := by
  have h := hd (genericPoint X) (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
  rw [pointDim, genericPoint_closure] at h
  exact ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _).symm.trans h

open private flatPull_clopen pureRelativeDimension_openImmersion from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts

omit [AlgebraicGeometry.IsNoetherian X] in
theorem extend_clopen (f : Y ⟶ X) [IsOpenImmersion f] [IsClosedImmersion f]
    (r : ℤ) (a : Cycles X r) : extendCycles f r a = restrictCycles f r a := by
  have h := flatPull_clopen f r a
  let v (s : ℤ) : Cycles Y s := (Finsupp.liftAddHom (fun x : CyclePoint X r =>
    zmultiplesHom _ (closedCycle s (inverseImageClosure f x.val).subschemeι))) a
  have eq (s : ℤ) (e : s = r) : cast (congrArg (Cycles Y) e) (v s) = v r := by subst s; rfl
  exact (eq _ (show r + ((0 : ℕ) : ℤ) = r from add_zero r)).symm.trans h

section
attribute [local instance] ComponentPresentation.isOpen ComponentPresentation.isClosed
  ComponentPresentation.noetherian ComponentPresentation.integral ComponentPresentation.smooth

omit [Algebra k K] in
theorem comparison [IsAlgClosed K] (V : Variety k) (W : Variety K)
    (f : W.space ⟶ V.space) [Flat f] (d : ∀ z, pointDim z ≤ pointDim (f z))
    (he : W.dim = V.dim) : CycleComparison f V.dim := by
  classical
  obtain ⟨ι,hι,⟨E⟩⟩ := SchemeFoundations.ChowIntersectionRing.smoothProjectiveComponents
    W.p W.projective
  let := Fintype.ofFinite ι
  intro i j a b h
  refine ⟨extend_meet d h, ?_⟩
  suffices H : ∀ l, restrictCycles (E.inclusion l) _ (extendCycles f _ (cycleProduct V.dim a b)) =
      restrictCycles (E.inclusion l) _ (cycleProduct V.dim (extendCycles f i a) (extendCycles f j b)) by
    exact (push_restrict_sum E _ _).symm.trans ((Finset.sum_congr rfl
      (fun l _ => congrArg (properPush (E.inclusion l) _) (H l))).trans (push_restrict_sum E _ _))
  intro l
  let u := E.inclusion l
  have du (z : E.scheme l) : pointDim z ≤ pointDim (u z) := (pointDim_closed_image u z).symm.le
  have isP := SchemeFoundations.ProjectiveMorphismCalculus.isProper_of_classicallyProjective _
    (E.projective l)
  have hd : PureDimensional W.space V.dim := he ▸ W.pure
  have dl := pure_eq (component_pure E hd l)
  have c := comparison_integral W.p (u ≫ W.p) du (pure_bound hd) dl
  have du' (z : E.scheme l) : pointDim z ≤ pointDim ((u ≫ f) z) := (du z).trans (d _)
  have c' := comparison_integral V.p (u ≫ W.p) du' (pure_bound V.pure) dl
  have comp {r : ℤ} (z : Cycles V.space r) :
      extendCycles u r (extendCycles f r z) = extendCycles (u ≫ f) r z :=
    cycleComp rfl d (preservesClosedOfDim u du) z
  rw [← extend_clopen, ← extend_clopen, (c _ _ _ _ (extend_meet d h)).2,
    comp, comp, comp, (c' _ _ a b h).2]

end

theorem closure_comparison [IsAlgClosed K] (V : Variety k) :
    CycleComparison (proj V.p K) V.dim := by
  have := flatProj V.p K
  exact comparison V (overField V K) (proj V.p K)
    (pointDim_proj_le (IsPullback.of_hasPullback V.p (specMap k K))) rfl

theorem automorphism_comparison [IsAlgClosed K] (V : Variety k) (σ : K ≃ₐ[k] K) :
    CycleComparison (change V.p σ.toAlgHom) V.dim := by
  have := flatChange (p := V.p) σ.toAlgHom
  exact comparison (overField V K) (overField V K) (change V.p σ.toAlgHom)
    (dimChange σ.toAlgHom) rfl

theorem equivariant [IsAlgClosed K] (V : Variety k)
    {t : Multiplication (stage V.p K) V.dim} (ht : ProperFormula t) (σ : K ≃ₐ[k] K) :
    Compatible (change V.p σ.toAlgHom) t t :=
  compatible_of_move (move_closed (overField V K)) ht ht (automorphism_comparison V σ)

theorem descend_ring [IsAlgClosure k K] (V : Variety k)
    (t : Multiplication (stage V.p K) V.dim) (ht : Laws t) :
    ∃! m : Multiplication V.space V.dim, Compatible (proj V.p K) m t ∧ Laws m := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  exact descend_from_closure V t ht (equivariant V ht.proper) (closure_comparison V)
    (extend_unit (preservesClosed K) V.pure)

open Specs.SchemeFoundations.ChowIntersectionRing
  (IsIntersectionRing GradedChow fundamentalCycle fundamentalClass gradedCycleProduct)
open private reducedClosureIdeal_generic from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts
open private cast_cycleClass from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing

def tag (n : ℕ) {r : ℤ} (a : Chow X r) : GradedMonoid (GradedChow X n) :=
  GradedMonoid.mk ((n : ℤ)-r) (cast (congrArg (Chow X) (show r = n - ((n : ℤ)-r) by omega)) a)

theorem tag_heq {r s : ℤ} (a : Chow X r) (b : GradedChow X n s)
    (h : r = (n : ℤ) - s) (e : HEq a b) :
    tag n a = GradedMonoid.mk (A := GradedChow X n) s b := by
  apply Sigma.ext (show (n : ℤ)-r = s by omega)
  exact (cast_heq _ a).trans e

theorem tag_injective (n : ℕ) {r : ℤ} : Function.Injective (tag (X := X) n (r := r)) := by
  intro a b h
  have e := (Sigma.mk.inj h).2
  exact eq_of_heq (((cast_heq _ a).symm.trans e).trans (cast_heq _ b))

theorem tagged_pair [IsIntegral X] {hn : topologicalKrullDim X = (n : WithBot ℕ∞)}
    (R : DirectSum.GCommRing (GradedChow X n)) (hr : IsIntersectionRing n hn R)
    (i j : ℤ) : ∃ m : Chow X i →+ Chow X j →+ Chow X (i+j-n),
      (∀ a b, tag n (m a b) = tag n a * tag n b) ∧
      ∀ a b, CyclesMeetProperly n a b →
        m (cycleClass i a) (cycleClass j b) = cycleClass _ (cycleProduct n a b) := by
  obtain ⟨u,rfl⟩ : ∃ u : ℤ, i = n-u := ⟨n-i, by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v : ℤ, j = n-v := ⟨n-j, by omega⟩
  have h : (n : ℤ)-(u+v) = n-u+(n-v)-n := by omega
  let g := DirectSum.gMulHom (GradedChow X n) (i := u) (j := v)
  let e := (AddEquiv.cast (M := Chow X) h).toAddMonoidHom
  refine ⟨(AddMonoidHom.compHom e).comp g, ?_, ?_⟩
  · intro a b
    rw [tag_heq a (n := n) (s := u) a rfl HEq.rfl, tag_heq b (n := n) (s := v) b rfl HEq.rfl]
    exact tag_heq _ (s := u+v) (R.mul (i := u) (j := v) a b) h.symm (cast_heq _ _)
  · intro a b hab
    change cast (congrArg (Chow X) h) (R.mul (i := u) (j := v) _ _) = _
    rw [hr.1 u v a b hab, gradedCycleProduct, cast_cycleClass, cast_cast]
    exact cast_eq _ _
    omega

theorem tagged_equal {i j : ℤ} {a : Chow X i} {b : Chow X j}
    (h : tag n a = tag n b) {q r : ℚ} (e : q = r) :
    HEq (q ⊗ₜ[ℤ] a) (r ⊗ₜ[ℤ] b) := by
  have he : (n : ℤ)-i = n-j := congrArg Sigma.fst h
  have : i = j := by omega
  subst j
  rw [tag_injective n h, e]

theorem tagged_unit [IsIntegral X] {hn : topologicalKrullDim X = (n : WithBot ℕ∞)}
    (R : DirectSum.GCommRing (GradedChow X n)) (hr : IsIntersectionRing n hn R) :
    tag n (cycleClass _ (closedCycle n (𝟙 X))) = 1 := by
  have C (r : ℤ) : closedCycle r (𝟙 X) = closedCycle r (reducedClosureι (genericPoint X)) := by
    rw [whole_cycle]
    exact congrArg (fun I : X.IdealSheafData => closedCycle r I.subschemeι)
      reducedClosureIdeal_generic.symm
  have e : closedCycle ((n : ℤ)-0) (𝟙 X) = fundamentalCycle n hn := by
    rw [C]
    exact SchemeFoundations.AssociativityOfProperIntersections.moduleCycle_reducedClosure
      ⟨genericPoint X, by
        unfold HasDimension pointDim
        refine ⟨by omega, ?_⟩
        rw [genericPoint_closure]
        exact ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _).trans hn⟩
  change _ = GradedMonoid.mk (A := GradedChow X n) 0 R.one
  rw [hr.2, fundamentalClass, ← e]
  apply tag_heq _ _ (by omega)
  exact (show ∀ i j : ℤ, i = j →
      HEq (cycleClass i (closedCycle i (𝟙 X))) (cycleClass j (closedCycle j (𝟙 X))) from
    by rintro i j rfl; rfl) _ _ (by omega)

theorem integral_product [IsAlgClosed k] [IsIntegral X] (p : X ⟶ Spec (.of k))
    [Smooth p] (hp : ClassicallyProjective p) (hd : PureDimensional X n) :
    ∃ m : Multiplication X n, Laws m := by
  obtain ⟨_, R, hr⟩ := SchemeFoundations.ChowIntersectionRing.intersectionRing p hp n (pure_eq hd)
  choose m hm using tagged_pair R hr
  refine ⟨fun i j => Moving.rationalPairing (m i j), ?_, ?_, ?_, ?_⟩
  · intro i j a b hab
    rw [Moving.rationalPairing_tmul, one_mul, (hm i j).2 a b hab]
  · intro i j a b
    obtain ⟨s,x,rfl⟩ := Moving.singleFraction a
    obtain ⟨t,y,rfl⟩ := Moving.singleFraction b
    rw [Moving.rationalPairing_tmul, Moving.rationalPairing_tmul]
    apply tagged_equal (n := n) _ (mul_comm s t)
    rw [(hm i j).1, (hm j i).1, mul_comm]
  · intro i j l a b c
    obtain ⟨s,x,rfl⟩ := Moving.singleFraction a
    obtain ⟨t,y,rfl⟩ := Moving.singleFraction b
    obtain ⟨u,z,rfl⟩ := Moving.singleFraction c
    simp only [Moving.rationalPairing_tmul]
    apply tagged_equal (n := n) _ (mul_assoc s t u)
    rw [(hm _ l).1, (hm i j).1, (hm i _).1, (hm j l).1, mul_assoc]
  · intro i a
    obtain ⟨s,x,rfl⟩ := Moving.singleFraction a
    rw [Moving.rationalPairing_tmul]
    apply tagged_equal (n := n) _ (one_mul s)
    rw [(hm _ i).1, tagged_unit R hr, one_mul]

open private clopenChowRestrict from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing

section Assembly
attribute [local instance] ComponentPresentation.isOpen ComponentPresentation.isClosed
  ComponentPresentation.noetherian ComponentPresentation.integral ComponentPresentation.smooth
variable {p : X ⟶ Spec (.of k)} {ι : Type u} (E : ComponentPresentation p ι)

def res (l : ι) (r : ℤ) : Pull (E.inclusion l) r where
  integral := clopenChowRestrict _ _
  lifts := by
    apply AddMonoidHom.ext
    intro a
    change cycleClass r (restrictCycles (E.inclusion l) r a) =
      cycleClass r (extendCycles (E.inclusion l) r a)
    rw [extend_clopen]

abbrev inc (l : ι) (r : ℤ) := rationalMap (closedChowPush (E.inclusion l) r)

theorem assemble [Fintype ι] (r : ℤ) (x : ChowQ X r) :
    ∑ l, inc E l r ((res E l r).map x) = x := by
  obtain ⟨q,u,rfl⟩ := Moving.singleFraction x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) u
  change ∑ l, q ⊗ₜ[ℤ] (cycleClass r (properPush (E.inclusion l) r
    (restrictCycles (E.inclusion l) r a))) = _
  rw [← TensorProduct.tmul_sum, ← map_sum, push_restrict_sum]
  rfl

theorem decompose [Fintype ι] (r : ℤ) (a : ∀ l, ChowQ (E.scheme l) r) (l : ι) :
    (res E l r).map (∑ t, inc E t r (a t)) = a l := by
  classical
  rw [map_sum, Finset.sum_eq_single l]
  · generalize a l = z
    obtain ⟨q,u,rfl⟩ := Moving.singleFraction z
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence _ r) u
    change q ⊗ₜ[ℤ] cycleClass r (restrictCycles (E.inclusion l) r
      (properPush (E.inclusion l) r b)) = _
    rw [restrict_push_same]
    rfl
  · intro t _ h
    generalize a t = z
    obtain ⟨q,u,rfl⟩ := Moving.singleFraction z
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence _ r) u
    change q ⊗ₜ[ℤ] cycleClass r (restrictCycles (E.inclusion l) r
      (properPush (E.inclusion t) r b)) = _
    rw [restrict_push_other E h, map_zero, TensorProduct.tmul_zero]
  · simp

theorem joint [Fintype ι] {i j : ℤ} (eq : i = j) {a : ChowQ X i} {b : ChowQ X j}
    (h : ∀ l, HEq ((res E l i).map a) ((res E l j).map b)) : HEq a b := by
  subst j
  apply heq_of_eq
  exact (assemble E i a).symm.trans ((Finset.sum_congr rfl (fun l _ =>
    congrArg (inc E l i) (eq_of_heq (h l)))).trans (assemble E i b))

theorem closed_product [IsAlgClosed k] (V : Variety k) :
    ∃ m : Multiplication V.space V.dim, Laws m := by
  classical
  obtain ⟨ι,hι,⟨E⟩⟩ := SchemeFoundations.ChowIntersectionRing.smoothProjectiveComponents
    V.p V.projective
  let := Fintype.ofFinite ι
  choose t ht using fun l => integral_product _ (E.projective l) (component_pure E V.pure l)
  let m : Multiplication V.space V.dim := fun i j => ∑ l,
    ((t l i j).compl₁₂ (res E l i).map (res E l j).map).compr₂ (inc E l _)
  have coord (l : ι) (i j : ℤ) (x : ChowQ V.space i) (y : ChowQ V.space j) :
      (res E l _).map (m i j x y) = t l i j ((res E l i).map x) ((res E l j).map y) := by
    simp only [m, LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
    exact decompose E _ (fun t' => t t' i j ((res E t' i).map x) ((res E t' j).map y)) l
  have dim (l : ι) (z : E.scheme l) : pointDim z ≤ pointDim (E.inclusion l z) :=
    (pointDim_closed_image _ z).symm.le
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro i j a b hab
    apply eq_of_heq
    apply joint E rfl
    intro l
    have := SchemeFoundations.ProjectiveMorphismCalculus.isProper_of_classicallyProjective _
      (E.projective l)
    have c := comparison_integral V.p (E.inclusion l ≫ V.p) (dim l) (pure_bound V.pure)
      (pure_eq (component_pure E V.pure l)) i j a b hab
    rw [coord, pull_class, pull_class, pull_class, (ht l).proper _ _ _ _ c.1, c.2]
  · intro i j a b
    apply joint E (by omega)
    intro l
    rw [coord, coord]
    exact (ht l).comm _ _ _ _
  · intro i j r a b c
    apply joint E (by omega)
    intro l
    simp only [coord]
    exact (ht l).assoc _ _ _ _ _ _
  · intro i a
    apply joint E (by omega)
    intro l
    rw [coord, pull_class, extend_unit (preservesClosedOfDim _ (dim l)) V.pure]
    exact (ht l).unit _ _

end Assembly

theorem transfer_compatibility {L : Type u} [Field L] [Algebra k L] [IsAlgClosure k L]
    [IsAlgClosure k K] (V : Variety k) {m : Multiplication V.space V.dim}
    {s : Multiplication (stage V.p L) V.dim} {t : Multiplication (stage V.p K) V.dim}
    (hs : ProperFormula s) (ht : ProperFormula t) (h : Compatible (proj V.p L) m s) :
    Compatible (proj V.p K) m t := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let e := IsAlgClosure.equiv k L K
  let g := change V.p e.toAlgHom
  have : Flat g := flatChange e.toAlgHom
  have c : CycleComparison g V.dim := comparison (overField V L) (overField V K)
    g (dimChange e.toAlgHom) rfl
  have hc := compatible_of_move (move_closed (overField V L)) hs ht c
  choose D _ using fun r => descent (K := L) V.p r
  let G (r : ℤ) : Pull g r := pullChange e.toAlgHom (RingHom.Finite.of_surjective _ e.surjective)
  have w : g ≫ proj V.p L = proj V.p K := pullback.lift_fst _ _ _
  have tri {r : ℤ} (A : Pull (proj V.p K) r) (x : ChowQ V.space r) :
      (G r).map ((D r).base.map x) = A.map x :=
    pullComp w (pointDim_proj_le (IsPullback.of_hasPullback V.p (specMap k L)))
      (preservesChange e.toAlgHom) _ _ _ x
  intro i j A B C a b
  rw [← tri C, h i j (D i).base (D j).base (D _).base, hc i j (G i) (G j) (G _), tri A, tri B]

theorem product_exists (V : Variety k) :
    ∃ m : Multiplication V.space V.dim, Laws m ∧
      ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
        (t : Multiplication (stage V.p K) V.dim), ProperFormula t → Compatible (proj V.p K) m t := by
  obtain ⟨s,hs⟩ := closed_product (overField V (AlgebraicClosure k))
  obtain ⟨m,⟨h,hm⟩,_⟩ := descend_ring (K := AlgebraicClosure k) V s hs
  exact ⟨m,hm,fun K _ _ _ _ ht => transfer_compatibility V hs.proper ht h⟩

def multiplication : Family.{u} := fun V => (product_exists V).choose

theorem laws (V : Variety k) : Laws (multiplication V) := (product_exists V).choose_spec.1

theorem extension [IsAlgClosure k K] (V : Variety k) : Extension multiplication V K := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let W := overField V K
  exact ⟨W.projective, W.pure, closure_comparison V,
    (product_exists V).choose_spec.2 K _ (laws W).proper,
    fun σ => ⟨automorphism_comparison V σ, equivariant V (laws W).proper σ⟩⟩

theorem base_change : Specs.GeoVolumeTwo.Cycles.rationalBaseChangeType.{u} :=
  GeoVolumeTwo.Cycles.rationalBaseChange

open Specs.SchemeFoundations.GraphPullbackAndChowProjection
open Specs.SchemeFoundations.ChowIntersectionRing (IsChowDecomposition ComponentChow)
open Specs.SchemeFoundations.ChowProjectionForFlatProperMaps (dimensionProduct)
open Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations quotientPull)
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open private dimensionProduct_cycleClass dimensionCycleProduct from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowProjectionForFlatProperMaps
open private chowDecomposition_coordinate from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts
open private componentRingsExist from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GraphPullbackAndChowProjection

section Coordinates
attribute [local instance] ComponentPresentation.isOpen ComponentPresentation.isClosed
  ComponentPresentation.noetherian ComponentPresentation.integral ComponentPresentation.smooth

variable {ι κ : Type u} {V W : Variety k}
  {E : ComponentPresentation V.p ι} {D : ComponentPresentation W.p κ}

theorem component_dim (E : ComponentPresentation V.p ι) (l : ι) : E.dim l = V.dim := by
  exact_mod_cast (E.dimension l).symm.trans (pure_eq (component_pure E V.pure l))

/-- Match a dimension-graded class with its codimension-graded coordinates. -/
def Reads (E : ComponentPresentation V.p ι) {r j : ℤ} (a : Chow V.space r)
    (b : ∀ l, ComponentChow E l j) : Prop :=
  r = (V.dim : ℤ) - j ∧ ∀ l, HEq (clopenChowRestrict (E.inclusion l) r a) (b l)

theorem read_exists (E : ComponentPresentation V.p ι) {r j : ℤ} (a : Chow V.space r)
    (h : r = (V.dim : ℤ) - j) : ∃ b : ∀ l, ComponentChow E l j, Reads E a b :=
  ⟨fun l => cast (congrArg (Chow (E.scheme l)) (show r = (E.dim l : ℤ) - j by
    rw [component_dim, h])) (clopenChowRestrict _ r a), h, fun _ => (cast_heq _ _).symm⟩

theorem coordinate [Finite ι] (A : ChowSplitting E) (hA : IsChowDecomposition E A)
    (l : ι) {r : ℤ} (a : Chow V.space r) :
    A r a l = clopenChowRestrict (E.inclusion l) r a := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence _ r) a
  exact chowDecomposition_coordinate E A hA l r a

theorem read_inj [Finite ι] {r s j : ℤ} {a : Chow V.space r} {b : Chow V.space s}
    {c : ∀ l, ComponentChow E l j} (ha : Reads E a c) (hb : Reads E b c) : HEq a b := by
  have e := ha.1.trans hb.1.symm
  subst s
  obtain ⟨A,hA⟩ := SchemeFoundations.ChowIntersectionRing.chowDecomposition E
  apply heq_of_eq
  apply (A r).injective
  funext l
  rw [coordinate A hA, coordinate A hA]
  exact eq_of_heq ((ha.2 l).trans (hb.2 l).symm)

theorem read_unique {r j : ℤ} {a : Chow V.space r}
    {b c : ∀ l, ComponentChow E l j} (hb : Reads E a b) (hc : Reads E a c) : b = c := by
  funext l
  exact eq_of_heq ((hb.2 l).symm.trans (hc.2 l))

theorem dim_mul {r i j : ℤ} (R : DirectSum.GCommRing (GradedChow X n))
    (a : Chow X r) (b : GradedChow X n i) (c : GradedChow X n j)
    (h : r = (n : ℤ)-i) (e : HEq a b) :
    HEq (dimensionProduct R a c) (R.mul b c) := by
  subst r
  rw [eq_of_heq e]
  unfold dimensionProduct
  refine (cast_heq _ _).trans ?_
  have aux (l : ℤ) (hl : (n : ℤ) - i = n - l) (h' : l = i) :
      HEq (R.mul (i := l) (j := j) (cast (congrArg (Chow X) hl) b) c)
        (R.mul (i := i) (j := j) b c) := by subst l; rfl
  exact aux _ (by omega) (by omega)

theorem read_product [Finite ι] (R : ComponentRings E) (A : ChowSplitting E)
    (hA : IsChowDecomposition E A) {r i j : ℤ} {a : Chow V.space r}
    {b : ∀ l, ComponentChow E l i} (ha : Reads E a b) (c : ∀ l, ComponentChow E l j) :
    Reads E (ambientDimensionProduct R A a c)
      (j := i+j) (fun l => (R.ring l).mul (b l) (c l)) := by
  refine ⟨by have := ha.1; omega, ?_⟩
  intro l
  rw [← coordinate A hA, ambientDimensionProduct, AddEquiv.apply_symm_apply, coordinate A hA]
  exact dim_mul _ _ _ _ (by rw [component_dim, ha.1]) (ha.2 l)

theorem dim_cycle [IsIntegral X] {hn : topologicalKrullDim X = (n : WithBot ℕ∞)}
    (R : DirectSum.GCommRing (GradedChow X n)) (hr : IsIntersectionRing n hn R)
    {r s j : ℤ} (a : Cycles X r) (b : Cycles X s) (c : GradedChow X n j)
    (h : s = (n : ℤ)-j) (e : HEq (cycleClass _ b) c) (hab : CyclesMeetProperly n a b) :
    HEq (dimensionProduct R (cycleClass _ a) c) (cycleClass _ (cycleProduct n a b)) := by
  subst s
  rw [← eq_of_heq e, dimensionProduct_cycleClass hr _ _ hab, dimensionCycleProduct, cast_cycleClass]
  exact cast_heq _ _
  omega

theorem ambient_mul [IsAlgClosed k] [Finite ι] (R : ComponentRings E) (A : ChowSplitting E)
    (hA : IsChowDecomposition E A) {r s j : ℤ} (a : Chow V.space r) (b : Chow V.space s)
    {c : ∀ l, ComponentChow E l j} (hb : Reads E b c) (u v : ℚ) :
    HEq (multiplication V r s (u ⊗ₜ[ℤ] a) (v ⊗ₜ[ℤ] b))
      ((u*v) ⊗ₜ[ℤ] ambientDimensionProduct R A a c) := by
  classical
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence _ r) a
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence _ s) b
  obtain ⟨z,hz,hy⟩ := move_closed V x y
  change HEq (multiplication V r s (u ⊗ₜ[ℤ] cycleClass r x) (v ⊗ₜ[ℤ] cycleClass s y))
    ((u*v) ⊗ₜ[ℤ] ambientDimensionProduct R A (cycleClass r x) c)
  rw [← hz]
  have eq : HEq (cycleClass _ (cycleProduct V.dim z y))
      (ambientDimensionProduct R A (cycleClass r z) c) := by
    have aux {i l : ℤ} (e : i = l) (x : Chow V.space i) (y : Chow V.space l)
        (h : ∀ t, HEq (A i x t) (A l y t)) : HEq x y := by
      subst l
      exact heq_of_eq ((A i).injective (funext (fun t => eq_of_heq (h t))))
    apply aux (by have := hb.1; omega)
    intro t
    let f := E.inclusion t
    have := SchemeFoundations.ProjectiveMorphismCalculus.isProper_of_classicallyProjective _
      (E.projective t)
    have hd (w : E.scheme t) : pointDim w ≤ pointDim (f w) := (pointDim_closed_image f w).symm.le
    have h := comparison_integral V.p (f ≫ V.p) hd (pure_bound V.pure)
      (pure_eq (component_pure E V.pure t)) _ _ z y hy
    simp only [extend_clopen] at h
    rw [ambientDimensionProduct, AddEquiv.apply_symm_apply, chowDecomposition_coordinate E A hA,
      chowDecomposition_coordinate E A hA, h.2]
    have e : HEq (cycleClass _ (restrictCycles f s y)) (c t) := hb.2 t
    have hh := h.1
    rw [← component_dim E t] at hh ⊢
    exact (dim_cycle _ (R.isIntersectionRing t) _ _ (c t)
      (by rw [component_dim, hb.1]) e hh).symm
  have scalar {i : ℤ} (q : ℚ) (x : Chow V.space i) :
      q ⊗ₜ[ℤ] x = q • ((1 : ℚ) ⊗ₜ[ℤ] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [scalar u, scalar v, map_smul (multiplication V r s), LinearMap.smul_apply, map_smul,
    (laws V).proper _ _ z y hy, ← mul_smul, ← scalar]
  have aux {i l : ℤ} (e : i = l) (x : Chow V.space i) (y : Chow V.space l)
      (h : HEq x y) : HEq ((u*v) ⊗ₜ[ℤ] x) ((u*v) ⊗ₜ[ℤ] y) := by
    subst l
    rw [eq_of_heq h]
  exact aux (by have := hb.1; omega) _ _ eq

theorem read_flat [Finite ι] [Finite κ] (f : V.space ⟶ W.space) [Flat f]
    (e : ℕ) (h : PureRelativeDimension f e) (hd : V.dim = W.dim + e)
    (H : ∀ r, PreservesRelations f r e h)
    {F : ∀ j, (∀ l, ComponentChow D l j) →+ (∀ l, ComponentChow E l j)}
    (hF : IsActualGradedFlatPull E D f F)
    {r j : ℤ} {a : Chow W.space r} {b : ∀ l, ComponentChow D l j} (ha : Reads D a b) :
    Reads E (quotientPull f r e h (H r) a) (F j b) := by
  obtain ⟨t,g,d,eq,_,A,B,hA,hB,hc,hr,h1,h2⟩ := hF
  obtain ⟨he,h2⟩ := h2 e h H
  refine ⟨by have := ha.1; omega, ?_⟩
  intro l
  have er : r = (D.dim (t l) : ℤ)-j := by rw [component_dim, ha.1]
  subst r
  have hb := (ha.2 (t l)).symm
  rw [← coordinate A hA, ← h2 l _ a, h1 l j b a (by rw [coordinate B hB]; exact eq_of_heq hb)]
  exact (cast_heq _ _).trans (cast_heq _ _).symm

theorem graded_flat [IsAlgClosed k] [Finite ι] [Finite κ] (R : ComponentRings E)
    (S : ComponentRings D) (f : V.space ⟶ W.space) [Flat f] (w : f ≫ W.p = V.p) :
    ∃ F : ∀ j, (∀ l, ComponentChow D l j) →+ (∀ l, ComponentChow E l j),
      IsActualGradedFlatPull E D f F ∧
      ∀ i j (a : ∀ l, ComponentChow D l i) (b : ∀ l, ComponentChow D l j),
        F (i+j) (fun l => (S.ring l).mul (a l) (b l)) =
          fun l => (R.ring l).mul (F i a l) (F j b l) := by
  obtain ⟨t,g,_,e,hd,_,hw,F,_,hm,_,hF⟩ :=
    SchemeFoundations.FlatPullbackOfChowProducts.ambientRingPullback V.projective W.projective
      E D f w R.ring S.ring R.isIntersectionRing S.isIntersectionRing
  exact ⟨F,⟨t,g,e,hd,hw,hF⟩,fun i j a b => funext (hm i j a b)⟩

theorem id_reads [Finite ι]
    {F : ∀ j, (∀ l, ComponentChow E l j) →+ (∀ l, ComponentChow E l j)}
    (hF : IsActualGradedFlatPull E E (𝟙 V.space) F)
    {r j : ℤ} {a : Chow V.space r} {b : ∀ l, ComponentChow E l j} (ha : Reads E a b) :
    F j b = b := by
  have h := pureRelativeDimension_openImmersion (𝟙 V.space)
  have H := SchemeFoundations.FlatPullbackOnChow.preservesRelations V.p (𝟙 V.space) 0 h
  have aux := read_flat (𝟙 V.space) 0 h rfl H hF ha
  have e : HEq (quotientPull (𝟙 V.space) r 0 h (H r) a) a := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence _ r) a
    have hy := flatPull_clopen (𝟙 V.space) r x
    have he : restrictCycles (𝟙 V.space) r x = x := by
      ext y
      rw [restrictCycles_apply, show closedCyclePoint (𝟙 V.space) r y = y from Subtype.ext rfl]
    rw [he] at hy
    have aux {s : ℤ} (z : Cycles V.space s) (e : s = r)
        (hz : cast (congrArg (Cycles V.space) e) z = x) :
        HEq (cycleClass s z) (cycleClass r x) := by subst s; rw [← hz]; rfl
    exact aux _ (show r + ((0 : ℕ) : ℤ) = r by omega) hy
  have eq {s : ℤ} {z : Chow V.space s} (h : s = r) (hz : HEq z a) (hread : Reads E z (F j b)) :
      F j b = b := by
    subst s
    rw [eq_of_heq hz] at hread
    exact read_unique hread ha
  exact eq (by omega) e aux

theorem rational_heq {r s : ℤ} (eq : r = s) {x : Chow X r} {y : Chow X s}
    (h : HEq x y) (u : ℚ) : HEq (u ⊗ₜ[ℤ] x) (u ⊗ₜ[ℤ] y) := by
  subst s
  rw [eq_of_heq h]

theorem linear_heq {r s : ℤ} (eq : r = s) {x : ChowQ X r} {y : ChowQ X s}
    (h : HEq x y) {M : ℤ → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]
    (g : ∀ i, ChowQ X i →ₗ[ℚ] M i) : HEq (g r x) (g s y) := by
  subst s
  rw [eq_of_heq h]

open SchemeFoundations.GraphPullbackAndChowProjection (ambientProductChowExists
  ambientProjectionFormula ambientCompFlat ambientAgreesWithFlat)
open Specs.SchemeFoundations.CartierRestrictionOfCycles (noetherianSource)

theorem left_mul [IsAlgClosed k] [Finite ι] (R : ComponentRings E) (A : ChowSplitting E)
    (hA : IsChowDecomposition E A) {r s j : ℤ} (a : Chow V.space r) (b : Chow V.space s)
    {c : ∀ l, ComponentChow E l j} (ha : Reads E a c) (u v : ℚ) :
    HEq (multiplication V r s (u ⊗ₜ[ℤ] a) (v ⊗ₜ[ℤ] b))
      ((v*u) ⊗ₜ[ℤ] ambientDimensionProduct R A b c) :=
  ((laws V).comm _ _ _ _).trans (ambient_mul R A hA b a ha v u)

theorem rational_apply {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (q : ℚ) (a : A) : rationalMap f (q ⊗ₜ[ℤ] a) = q ⊗ₜ[ℤ] f a := rfl

set_option maxHeartbeats 1200000 in
theorem projection_closed [IsAlgClosed k] (V W : Variety k) (f : V.space ⟶ W.space)
    [Flat f] [IsProper f] (w : f ≫ W.p = V.p)
    (e : ℕ) (h : PureRelativeDimension f e) (hd : V.dim = W.dim + e) :
    Projection multiplication V W f e h := by
  obtain ⟨ι,hι,⟨E⟩⟩ := SchemeFoundations.ChowIntersectionRing.smoothProjectiveComponents
    V.p V.projective
  obtain ⟨κ,hκ,⟨D⟩⟩ := SchemeFoundations.ChowIntersectionRing.smoothProjectiveComponents
    W.p W.projective
  obtain ⟨R⟩ := componentRingsExist E
  obtain ⟨S⟩ := componentRingsExist D
  have := noetherianSource (pullback.fst V.p W.p)
  obtain ⟨T⟩ := ambientProductChowExists R S V.projective W.projective
  obtain ⟨B,hB⟩ := SchemeFoundations.ChowIntersectionRing.chowDecomposition D
  obtain ⟨F,hF,mF⟩ := graded_flat R S f w
  intro i j x y z H P hP
  dsimp only
  obtain ⟨u,a,rfl⟩ := Moving.singleFraction x
  obtain ⟨v,b,rfl⟩ := Moving.singleFraction y
  obtain ⟨t,c,rfl⟩ := Moving.singleFraction z
  let I : ℤ := W.dim-i
  let J : ℤ := W.dim-j
  obtain ⟨a',ha⟩ := read_exists (j := I) D a (by unfold I; omega)
  obtain ⟨b',hb⟩ := read_exists (j := J) D b (by unfold J; omega)
  have hfa := read_flat f e h hd H hF ha
  have hfb := read_flat f e h hd H hF hb
  have hi := ha.1
  have hj := hb.1
  refine ⟨?_, ?_, ?_⟩
  · have l := read_flat f e h hd H hF (read_product S B hB ha b')
    rw [mF] at l
    have r := read_product R T.sourceCoordinates T.sourceDecomposition hfa (F J b')
    refine (linear_heq (M := fun r => ChowQ V.space (r+e)) (by omega)
      (ambient_mul S B hB a b hb u v) (fun r => rationalMap (quotientPull f r e h (H r)))).trans ?_
    simp only [rational_apply]
    exact (rational_heq (by omega) (read_inj l r) (u*v)).trans
      (ambient_mul R T.sourceCoordinates T.sourceDecomposition _ _ hfb u v).symm
  · have hp := ambientProjectionFormula T V.projective W.projective f w P hP B hB j I c a'
    rw [ambientAgreesWithFlat T V.projective W.projective f w F hF] at hp
    rw [rational_apply, rational_apply]
    refine (linear_heq (M := ChowQ W.space) (by omega)
      (left_mul R T.sourceCoordinates T.sourceDecomposition _ c hfa u t)
      (fun r => rationalMap (P r))).trans ?_
    rw [rational_apply, hp]
    exact (left_mul S B hB a _ ha u t).symm
  · intro s hs sw Q hQ
    have sp : s ≫ V.p = W.p := by rw [← w, ← Category.assoc, sw, Category.id_comp]
    have := noetherianSource (pullback.fst W.p V.p)
    obtain ⟨U⟩ := ambientProductChowExists S R W.projective V.projective
    obtain ⟨G,hG,_⟩ := graded_flat S S (𝟙 W.space) (Category.id_comp _)
    have hc : U.pullback s sp I (F I a') = a' := by
      have flat : Flat (s ≫ f) := sw.symm ▸ inferInstanceAs (Flat (𝟙 W.space))
      have hg : IsActualGradedFlatPull D D (s ≫ f) G := by
        generalize_proofs
        simpa only [sw] using hG
      exact (ambientCompFlat U W.projective V.projective W.projective s f sp w F G hF hg I a').trans
        (id_reads hG ha)
    have hp := ambientProjectionFormula U W.projective V.projective s sp Q hQ
      T.sourceCoordinates T.sourceDecomposition j I b (F I a')
    rw [hc] at hp
    rw [rational_apply, rational_apply]
    refine (left_mul R T.sourceCoordinates T.sourceDecomposition _ _ hfa u v).trans ?_
    rw [← hp]
    exact (linear_heq (M := ChowQ V.space) (by omega)
      (left_mul S U.sourceCoordinates U.sourceDecomposition a b ha u v)
      (fun r => rationalMap (Q r))).symm

end Coordinates

/- The closed section formula applies in particular to a diagonal section
of a product projection. Both the projection and its section are transported
in Cartesian squares, then the equality is reflected by injectivity. -/
section ProjectionDescent
variable {V W : Variety k}

theorem map_stage (K : Type u) [Field K] [Algebra k K]
    (f : V.space ⟶ W.space) (w : f ≫ W.p = V.p) :
    ∃ g : stage V.p K ⟶ stage W.p K,
      IsPullback (proj V.p K) g f (proj W.p K) ∧
      g ≫ (overField W K).p = (overField V K).p := by
  have eq : (proj V.p K ≫ f) ≫ W.p = (overField V K).p ≫ specMap k K := by
    rw [Category.assoc,w]
    exact pullback.condition
  let g := pullback.lift _ _ eq
  have hg : g ≫ pullback.snd W.p (specMap k K) = pullback.snd V.p (specMap k K) :=
    pullback.lift_snd _ _ _
  refine ⟨g, ?_, hg⟩
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback W.p (specMap k K))
  rw [w,hg]
  exact IsPullback.of_hasPullback _ _

theorem push_unique {f : X ⟶ Y} [IsProper f] {r : ℤ}
    {P Q : Chow X r →+ Chow Y r} (hP : LiftsProperPush f r P) (hQ : LiftsProperPush f r Q) :
    P = Q := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) x
  exact DFunLike.congr_fun (hP.trans hQ.symm) c

variable [IsAlgClosure k K]
  (A : ∀ r, Pull (proj V.p K) r) (B : ∀ r, Pull (proj W.p K) r)
  {f : V.space ⟶ W.space} {g : stage V.p K ⟶ stage W.p K}

theorem push_stage [IsProper f] [IsProper g] (w : f ≫ W.p = V.p)
    (sq : IsPullback (proj V.p K) g f (proj W.p K))
    (wg : g ≫ (overField W K).p = (overField V K).p)
    (P : ∀ r, Chow V.space r →+ Chow W.space r) (hp : ∀ r, LiftsProperPush f r (P r)) :
    ∃ Q : ∀ r, Chow (stage V.p K) r →+ Chow (stage W.p K) r,
      (∀ r, LiftsProperPush g r (Q r)) ∧
      ∀ r x, (B r).map (rationalMap (P r) x) = rationalMap (Q r) ((A r).map x) := by
  choose P' Q hP hQ comm using fun r =>
    (operations V.p W.p f g sq w wg r (B r)).1 (A r)
  refine ⟨Q,hQ,fun r x => ?_⟩
  rw [push_unique (hp r) (hP r)]
  exact DFunLike.congr_fun (comm r) x

theorem flat_stage [Flat f] [Flat g] (w : f ≫ W.p = V.p)
    (sq : IsPullback (proj V.p K) g f (proj W.p K))
    (wg : g ≫ (overField W K).p = (overField V K).p)
    (e : ℕ) (h : PureRelativeDimension f e) (H : ∀ r, PreservesRelations f r e h) :
    ∃ (h' : PureRelativeDimension g e) (H' : ∀ r, PreservesRelations g r e h'),
      ∀ r x, (A _).map (rationalMap (quotientPull f r e h (H r)) x) =
        rationalMap (quotientPull g r e h' (H' r)) ((B r).map x) := by
  have aux (r : ℤ) := (operations V.p W.p f g sq w wg r (B r)).2 e h (A _)
  obtain ⟨h',_⟩ := aux 0
  have H' (r : ℤ) : PreservesRelations g r e h' := by
    obtain ⟨_,_,b,_⟩ := aux r
    exact b
  refine ⟨h', H', fun r x => ?_⟩
  obtain ⟨_,_,_,comm⟩ := aux r
  exact DFunLike.congr_fun comm x

theorem mult_stage (V : Variety k) (A : ∀ r, Pull (proj V.p K) r) (i j : ℤ) (a b) :
    (A _).map (multiplication V i j a b) =
      multiplication (overField V K) i j ((A i).map a) ((A j).map b) :=
  (product_exists V).choose_spec.2 K _ (laws (overField V K)).proper i j _ _ _ a b

set_option maxHeartbeats 1200000 in
theorem projection (V W : Variety k) (f : V.space ⟶ W.space)
    [Flat f] [IsProper f] (w : f ≫ W.p = V.p)
    (e : ℕ) (h : PureRelativeDimension f e) (hd : V.dim = W.dim + e) :
    Projection multiplication V W f e h := by
  let L := AlgebraicClosure k
  obtain ⟨g,sq,wg⟩ := map_stage L f w
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) sq inferInstance
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  choose D hD using fun r => descent (K := L) V.p r
  choose E hE using fun r => descent (K := L) W.p r
  let A := fun r => (D r).base
  let B := fun r => (E r).base
  have injA (r : ℤ) : Function.Injective (A r).map := (hD r).2.2.1
  have injB (r : ℤ) : Function.Injective (B r).map := (hE r).2.2.1
  intro i j a b c H P hp
  dsimp only
  obtain ⟨Q,hQ,push⟩ := push_stage A B w sq wg P hp
  obtain ⟨h',H',flat⟩ := flat_stage A B w sq wg e h H
  obtain ⟨mul,pf,section_rule⟩ := projection_closed (overField V L) (overField W L) g wg e h' hd
    i j ((B i).map a) ((B j).map b) ((A j).map c) H' Q hQ
  refine ⟨?_,?_,?_⟩
  · apply reflect_grade A injA (by omega)
    rw [flat, mult_stage W B, mult_stage V A, flat, flat]
    exact mul
  · apply reflect_grade B injB (by omega)
    rw [push, mult_stage V A, flat, mult_stage W B, push]
    exact pf
  · intro s hs sw S hS
    have ws : s ≫ V.p = W.p := by rw [← w, ← Category.assoc, sw, Category.id_comp]
    obtain ⟨t,st,wt⟩ := map_stage L s ws
    have : IsClosedImmersion t :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) st inferInstance
    have tw : t ≫ g = 𝟙 _ := by
      apply pullback.hom_ext
      · change (t ≫ g) ≫ proj W.p L = _
        rw [Category.assoc, ← sq.w, ← Category.assoc, ← st.w,
          Category.assoc, sw, Category.comp_id, Category.id_comp]
      · change (t ≫ g) ≫ (overField W L).p = _
        rw [Category.assoc, wg, wt, Category.id_comp]
    obtain ⟨T,hT,spush⟩ := push_stage B A ws st wt S hS
    apply reflect_grade A injA (by omega)
    rw [mult_stage V A, flat, spush, spush, mult_stage W B]
    exact section_rule t tw T hT

end ProjectionDescent

theorem product : Specs.GeoVolumeTwo.MotProduct.productType.{u} :=
  ⟨⟨@multiplication, fun V => ⟨laws V, fun _ _ _ _ => extension V,
    fun W f _ _ w e h hd => projection V W f w e h hd⟩⟩, base_change⟩

end GeoVolumeTwo.MotProduct
