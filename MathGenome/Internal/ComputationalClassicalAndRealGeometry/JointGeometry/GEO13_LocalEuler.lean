import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Homology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LocalEuler
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LocalOrientation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Set
open P202Specs.RelativeSingularChains (PairMap)
open P202.LocalOrientation (localPairIsoOfHomeomorph)
universe v

namespace JointGeometry.LocalEuler

open Homology.Specs
open JointGeometry.LocalEuler.Specs

private def excisionData {X : Type v} [TopologicalSpace X] (a : X)
    (hc : IsClosed ({a} : Set X)) (U : Set X) (ha : a ∈ interior U) :
    P202Specs.Excision.Data.{v} where
  pair := puncturedPair X a
  removed := Uᶜ
  subset := fun x hx he => hx (he.symm ▸ interior_subset ha)
  closure_subset := by
    change closure Uᶜ ⊆ interior ({a}ᶜ : Set X)
    rw [closure_compl, hc.isOpen_compl.interior_eq]
    intro x hx he
    exact hx ((Set.mem_singleton_iff.mp he).symm ▸ ha)

private def excisionPairIso {X : Type v} [TopologicalSpace X] (a : X)
    (hc : IsClosed ({a} : Set X)) (U : Set X) (ha : a ∈ interior U) :
    puncturedPair U ⟨a, interior_subset ha⟩ ≅ (excisionData a hc U ha).excised where
  hom := ⟨TopCat.ofHom ⟨fun x => ⟨x.val, by
    change ¬ x.val ∉ U
    exact not_not_intro x.property⟩, continuous_subtype_val.subtype_mk _⟩,
    fun _ hx he => hx (Subtype.ext he)⟩
  inv := ⟨TopCat.ofHom ⟨fun x => ⟨x.val, by
    have hx : ¬ x.val ∉ U := x.property
    exact not_not.mp hx⟩, continuous_subtype_val.subtype_mk _⟩,
    fun _ hx he => hx (congrArg Subtype.val he)⟩
  hom_inv_id := PairMap.ext _ _ rfl
  inv_hom_id := PairMap.ext _ _ rfl

theorem neighborhood_isIso : Expected.neighborhood_isIso.{v} := by
  intro X _ a hc U ha n
  cases n with
  | ofNat n =>
    let D := excisionData a hc U ha
    let e := excisionPairIso a hc U ha
    have := P202.LocalOrientation.excision_integer F D n
    have he : e.hom ≫ D.inclusion = neighborhoodInclusion U (interior_subset ha) :=
      PairMap.ext _ _ rfl
    let G := relativeHomologyFunctor F (n : ℤ)
    change IsIso (G.map (neighborhoodInclusion U (interior_subset ha)))
    exact (congrArg G.map he).symm ▸ (G.map_comp e.hom D.inclusion).symm ▸
      (inferInstance : IsIso (G.map e.hom ≫ G.map D.inclusion))
  | negSucc n =>
    exact isIso_of_source_target_iso_zero _
      (P202.RelativeSingularChains.ordinary_negative F F _ _ (Int.negSucc_lt_zero n)).2.isoZero
      (P202.RelativeSingularChains.ordinary_negative F F _ _ (Int.negSucc_lt_zero n)).2.isoZero

/-- Excision followed by transport along a pointed homeomorphism. -/
def neighborhoodHomologyIso {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X) (b : Y) (hc : IsClosed ({a} : Set X)) (U : Set X) (ha : a ∈ interior U)
    (e : U ≃ₜ Y) (he : e ⟨a, interior_subset ha⟩ = b) (n : ℤ) :
    HR F (puncturedPair X a) n ≅ HR F (puncturedPair Y b) n := by
  subst b
  haveI := neighborhood_isIso X a hc U ha n
  let G := relativeHomologyFunctor F n
  exact (asIso (G.map (neighborhoodInclusion U (interior_subset ha)))).symm ≪≫
    G.mapIso (localPairIsoOfHomeomorph e ⟨a, interior_subset ha⟩)

/-- The relative homology of the ambient punctured pairs is the same in each degree. -/
def germIso {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (a : X) (b : Y)
    (hc : IsClosed ({a} : Set X)) (hd : IsClosed ({b} : Set Y))
    (U : Set X) (V : Set Y) (ha : a ∈ interior U) (hb : b ∈ interior V)
    (e : U ≃ₜ V) (he : e ⟨a, interior_subset ha⟩ = ⟨b, interior_subset hb⟩) (n : ℤ) :
    HR F (puncturedPair X a) n ≅ HR F (puncturedPair Y b) n := by
  haveI := neighborhood_isIso Y b hd V hb n
  exact neighborhoodHomologyIso a ⟨b, interior_subset hb⟩ hc U ha e he n ≪≫
    asIso ((relativeHomologyFunctor F n).map (neighborhoodInclusion V (interior_subset hb)))

theorem germHomologyIso : Expected.germHomologyIso.{v} := by
  intro X Y _ _ a b hc hd U V ha hb e he n
  exact ⟨germIso a b hc hd U V ha hb e he n⟩

private theorem finiteType_of_iso {A B : ℕ → ModuleCat.{v} F}
    (e : ∀ n, A n ≅ B n) (hA : FiniteType F A) : FiniteType F B := by
  refine ⟨fun n => ?_, ?_⟩
  · let := hA.1 n
    exact FiniteDimensional.of_surjective (e n).toLinearEquiv.toLinearMap
      (e n).toLinearEquiv.surjective
  · obtain ⟨N, hN⟩ := hA.2
    exact ⟨N, fun n hn => (e n).isZero_iff.mp (hN n hn)⟩

private theorem euler_eq_of_iso {A B : ℕ → ModuleCat.{v} F}
    (e : ∀ n, A n ≅ B n) (hA : FiniteType F A) (hB : FiniteType F B) :
    eulerNumber F A hA = eulerNumber F B hB := by
  unfold Homology.Specs.eulerNumber
  congr 1
  funext n
  rw [(e n).toLinearEquiv.finrank_eq]

theorem germEuler : Expected.germEuler.{v} := by
  intro X Y _ _ a b hc hd U V ha hb e he hX
  let E := fun n : ℕ => germIso a b hc hd U V ha hb e he (n : ℤ)
  exact ⟨finiteType_of_iso E hX, euler_eq_of_iso E hX _⟩

theorem isolatedBetti : Expected.isolatedBetti.{v} := by
  intro X _ a hc ho
  have ha : a ∈ interior ({a} : Set X) := by rw [ho.interior_eq]; exact mem_singleton a
  let x : ({a} : Set X) := ⟨a, interior_subset ha⟩
  let P := puncturedPair ({a} : Set X) x
  let : Subsingleton P.space := inferInstanceAs (Subsingleton ({a} : Set X))
  let : IsEmpty P.sub := ⟨fun y => y.property (Subsingleton.elim y.val x)⟩
  let E (n : ℤ) : H F P.space n ≅ HR F (puncturedPair X a) n := by
    let f := neighborhoodInclusion ({a} : Set X) (interior_subset ha)
    haveI : IsIso ((relativeHomologyFunctor F n).map f) :=
      neighborhood_isIso X a hc {a} ha n
    let e := asIso ((relativeHomologyFunctor F n).map f)
    exact P202.LocalOrientation.emptySubspaceHomologyIso F P n ≪≫ e
  constructor
  · exact ⟨(E 0).symm ≪≫
      ((P202.SingularDegreeZero.totallyDisconnectedZero F F P.space).trans
        ((Finsupp.uniqueLinearEquiv F F x).trans
          (ULift.moduleEquiv : ULift.{v} F ≃ₗ[F] F).symm)).toModuleIso⟩
  · intro n hn
    exact (E n).isZero_iff.mp
      (P202.SingularDegreeZero.totallyDisconnectedHomology F F P.space n hn)


section Cone

variable {L : Type v} [TopologicalSpace L]

open Topology

private theorem coneQuotient_isQuotientMap :
    IsQuotientMap (coneQuotient L) := by
  refine (isQuotientMap_iff _).mpr ⟨⟨rfl⟩, ?_⟩
  intro z
  cases z with
  | none => exact ⟨.inl PUnit.unit, rfl⟩
  | some p => exact ⟨.inr (p.1, p.2.val), by simp [coneQuotient, p.2.property]⟩

/-- For a nonempty link the cylinder itself presents the cone as a quotient. -/
theorem coneCylinder_isQuotientMap [Nonempty L] :
    IsQuotientMap (fun p : L × unitInterval => coneQuotient L (.inr p)) := by
  refine (isQuotientMap_iff _).mpr ⟨.of_isOpen_preimage_iff_isOpen (fun s => ?_), ?_⟩
  · rw [← (coneQuotient_isQuotientMap (L := L)).isOpen_preimage, isOpen_sum_iff]
    exact ⟨fun h => ⟨isOpen_discrete _, h⟩, And.right⟩
  · intro z
    cases z with
    | none =>
      obtain ⟨x⟩ := ‹Nonempty L›
      exact ⟨(x, 0), by simp [coneQuotient]⟩
    | some p => exact ⟨(p.1, p.2.val), by simp [coneQuotient, p.2.property]⟩

private def scaleCone (p : unitInterval × ClosedCone L) : ClosedCone L :=
  match p.2 with
  | none => vertex L
  | some (x, t) => coneQuotient L (.inr (x, p.1 * t.val))

private theorem scaleCone_continuous : Continuous (scaleCone (L := L)) := by
  apply coneQuotient_isQuotientMap.continuous_lift_prod_right
  let E := (Homeomorph.prodSumDistrib :
    unitInterval × (PUnit.{v+1} ⊕ (L × unitInterval)) ≃ₜ
      (unitInterval × PUnit.{v+1}) ⊕ (unitInterval × (L × unitInterval)))
  apply E.symm.comp_continuous_iff'.mp
  apply continuous_sum_dom.mpr
  constructor
  · exact continuous_const
  · have he : (fun p : unitInterval × (L × unitInterval) =>
        scaleCone ((E.symm (.inr p)).1, coneQuotient L (E.symm (.inr p)).2)) =
        fun p => coneQuotient L (.inr (p.2.1, p.1 * p.2.2)) := by
      funext p
      rcases p with ⟨s, x, t⟩
      change scaleCone (s, coneQuotient L (.inr (x, t))) = _
      by_cases h : t = 0
      · simp [coneQuotient, h, scaleCone, vertex]
      · simp [coneQuotient, h, scaleCone]
    change Continuous (fun p => scaleCone ((E.symm (.inr p)).1,
      coneQuotient L (E.symm (.inr p)).2))
    rw [he]
    apply coneQuotient_isQuotientMap.continuous.comp
    apply continuous_inr.comp
    refine continuous_snd.fst.prodMk ?_
    exact (continuous_subtype_val.comp continuous_fst |>.mul
      (continuous_subtype_val.comp continuous_snd.snd)).subtype_mk _

private theorem cone_contractible : ContractibleSpace (ClosedCone L) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨vertex L, ⟨(show ContinuousMap.Homotopy (ContinuousMap.const _ (vertex L))
      (ContinuousMap.id _) from
    { toFun := scaleCone
      continuous_toFun := scaleCone_continuous
      map_zero_left := fun z => by
        cases z with
        | none => rfl
        | some p => rcases p with ⟨x, t⟩; simp [scaleCone, coneQuotient, vertex]
      map_one_left := fun z => by
        cases z with
        | none => rfl
        | some p =>
          rcases p with ⟨x, t⟩
          simp [scaleCone, coneQuotient, t.property] }).symm⟩⟩

private def puncturedConeEquiv :
    (L × PositiveHeight) ≃ (puncturedPair (ClosedCone L) (vertex L)).sub where
  toFun p := ⟨some p, Option.some_ne_none _⟩
  invFun p := Option.get p.val (by
    have hp : p.val ≠ none := p.property
    cases h : p.val with
    | none => exact (hp h).elim
    | some _ => rfl)
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | none => exact (hp rfl).elim
    | some p => rfl

private def puncturedConeHomeomorph :
    (L × PositiveHeight) ≃ₜ (puncturedPair (ClosedCone L) (vertex L)).sub := by
  refine puncturedConeEquiv.toHomeomorphOfContinuousOpen ?_ ?_
  · have he : (fun p : L × PositiveHeight => (puncturedConeEquiv p).val) =
        fun p => coneQuotient L (.inr (p.1, p.2.val)) := by
      funext p
      simp [puncturedConeEquiv, coneQuotient, p.2.property]
    apply continuous_induced_rng.mpr
    change Continuous (fun p : L × PositiveHeight => (puncturedConeEquiv p).val)
    rw [he]
    exact coneQuotient_isQuotientMap.continuous.comp
      (continuous_inr.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  · intro s hs
    let S : Set (ClosedCone L) := (fun p : L × PositiveHeight => some p) '' s
    have hnone : (none : ClosedCone L) ∉ S := by
      rintro ⟨p, _, hp⟩
      exact Option.some_ne_none p hp
    have hS : IsOpen S := by
      apply (coneQuotient_isQuotientMap (L := L)).isOpen_preimage.mpr
      apply isOpen_sum_iff.mpr
      constructor
      · have : Sum.inl ⁻¹' (coneQuotient L ⁻¹' S) = ∅ := by
          ext y
          exact ⟨fun h => hnone h, False.elim⟩
        rw [this]
        exact isOpen_empty
      · let f : L × PositiveHeight → L × unitInterval := Prod.map id Subtype.val
        have hopen : IsOpen ({0}ᶜ : Set unitInterval) := isClosed_singleton.isOpen_compl
        have hf : IsOpenMap f :=
          (IsOpenEmbedding.id.prodMap hopen.isOpenEmbedding_subtypeVal).isOpenMap
        have he : Sum.inr ⁻¹' (coneQuotient L ⁻¹' S) = f '' s := by
          ext ⟨x, t⟩
          change coneQuotient L (.inr (x, t)) ∈ S ↔ (x, t) ∈ f '' s
          by_cases ht : t = 0
          · subst t
            have hz : coneQuotient L (.inr (x, 0)) = none := by
              simp [coneQuotient]
            rw [hz]
            exact ⟨fun h => (hnone h).elim, fun ⟨p, _, he⟩ =>
              (p.2.property (congrArg (fun q : L × unitInterval => q.2) he)).elim⟩
          · have hz : coneQuotient L (.inr (x, t)) = some (x, ⟨t, ht⟩) := by
              simp [coneQuotient, ht]
            rw [hz]
            constructor
            · rintro ⟨p, hp, he⟩
              have h := congrArg f (Option.some.inj he)
              exact ⟨p, hp, h⟩
            · rintro ⟨p, hp, he⟩
              exact ⟨p, hp, congrArg some (Prod.ext (congrArg (fun q : L × unitInterval => q.1) he)
                (Subtype.ext (congrArg (fun q : L × unitInterval => q.2) he)))⟩
        rw [he]
        exact hf s hs
    have he : puncturedConeEquiv '' s = Subtype.val ⁻¹' S := by
      have hS' : S = Subtype.val '' (puncturedConeEquiv '' s) := by
        rw [image_image]
        rfl
      rw [hS', preimage_image_eq _ Subtype.val_injective]
    rw [he]
    exact hS.preimage continuous_subtype_val

end Cone


private def homologyIsoOfHomotopyEquiv {X Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℤ) :
    H F (TopCat.of X) n ≅ H F (TopCat.of Y) n := by
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  have hfg : TopCat.Homotopy (f ≫ g) (𝟙 _) := e.left_inv.some
  have hgf : TopCat.Homotopy (g ≫ f) (𝟙 _) := e.right_inv.some
  haveI := (P202.PrismHomotopy.homologyIso F F f g hfg hgf n).1
  exact asIso ((homologyFunctor F n).map f)

private def point : TopCat.{v} := P202Specs.SingularDegreeZero.point

private def contractibleHomologyIso (X : Type v) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℤ) : H F (TopCat.of X) n ≅ H F point n :=
  homologyIsoOfHomotopyEquiv ((Classical.choice (ContractibleSpace.hequiv_unit X)).trans
    (Homeomorph.homeomorphOfUnique Unit PUnit.{v+1}).toHomotopyEquiv) n

private def pointH0 : H F (point : TopCat.{v}) 0 ≃ₗ[F] F :=
  Classical.choice (P202.SingularDegreeZero.pointOrdinaryZero F F)

private theorem pointOther (n : ℤ) (hn : n ≠ 0) :
    IsZero (H F (point : TopCat.{v}) n) :=
  P202.SingularDegreeZero.pointOrdinaryOther F F n hn

private theorem contractibleEuler (X : Type v) [TopologicalSpace X] [ContractibleSpace X] :
    ∃ h : FiniteType F (fun n : ℕ => H F (TopCat.of X) (n : ℤ)),
      ordinaryEuler F (TopCat.of X) h = 1 := by
  let A := fun n : ℕ => H F (point : TopCat.{v}) (n : ℤ)
  have hzero (n : ℕ) (hn : 1 ≤ n) : IsZero (A n) :=
    pointOther _ (by omega)
  have hA : FiniteType F A := by
    refine ⟨?_, 1, hzero⟩
    intro n
    cases n with
    | zero => exact FiniteDimensional.of_injective pointH0.toLinearMap pointH0.injective
    | succ n =>
      let := ModuleCat.subsingleton_of_isZero (hzero (n+1) (by omega))
      infer_instance
  let E := fun n : ℕ => (contractibleHomologyIso X n).symm
  refine ⟨finiteType_of_iso E hA, (euler_eq_of_iso E hA _).symm.trans ?_⟩
  rw [Homology.eulerNumber_eq_sum F A hA 1 hzero]
  simp [A, pointH0.finrank_eq, Module.finrank_self]

section Cone

variable {L : Type v} [TopologicalSpace L]

private def positiveHeightHomeomorph :
    PositiveHeight ≃ₜ Set.Ioc (0 : ℝ) 1 where
  toFun t := ⟨t.val.val, lt_of_le_of_ne t.val.property.1 (Ne.symm
    (fun h => t.property (Subtype.ext h))), t.val.property.2⟩
  invFun t := ⟨⟨t.val, t.property.1.le, t.property.2⟩,
    fun h => t.property.1.ne' (congrArg (fun x : unitInterval => x.val) h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def puncturedConeHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (puncturedPair (ClosedCone L) (vertex L)).sub L := by
  letI : ContractibleSpace PositiveHeight := by
    have : ContractibleSpace (Set.Ioc (0 : ℝ) 1) :=
      (convex_Ioc 0 1).contractibleSpace ⟨1, by norm_num, le_rfl⟩
    exact positiveHeightHomeomorph.contractibleSpace
  exact puncturedConeHomeomorph.symm.toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl L).prodCongr
      (Classical.choice (ContractibleSpace.hequiv_unit PositiveHeight))).trans
      (Homeomorph.prodUnique L Unit).toHomotopyEquiv)

end Cone

section PairEuler

open HomologicalComplex
open P202Specs.ChainLES (connecting)
open P202Specs.RelativeSingularChains (sequence)

private theorem finite_of_module_exact {A B C : ModuleCat.{v} F} (f : A ⟶ B) (g : B ⟶ C)
    (he : f.hom.range = g.hom.ker) [FiniteDimensional F A] [FiniteDimensional F C] :
    FiniteDimensional F B := by
  apply Module.Finite.of_exact (f := f.hom) (g := g.hom.rangeRestrict)
  · exact LinearMap.exact_iff.mpr (by rw [LinearMap.ker_rangeRestrict]; exact he.symm)
  · exact LinearMap.surjective_rangeRestrict _

private theorem zero_of_module_exact {A B C : ModuleCat.{v} F} (f : A ⟶ B) (g : B ⟶ C)
    (he : f.hom.range = g.hom.ker) (hA : IsZero A) (hC : IsZero C) :
    IsZero B := by
  have hf : f = 0 := hA.eq_of_src _ _
  have hg : g = 0 := hC.eq_of_tgt _ _
  rw [hf, hg, ModuleCat.hom_zero, ModuleCat.hom_zero,
    LinearMap.range_zero, LinearMap.ker_zero] at he
  have hz (x : B) : x = 0 := (Submodule.mem_bot F).mp (he.symm ▸ Submodule.mem_top)
  let : Subsingleton B := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact ModuleCat.isZero_of_subsingleton B

/-- Euler characteristic of a pair with finite-type space and subspace. -/
private theorem pairEuler (P : Pair.{v})
    (hA : FiniteType F (fun n : ℕ => H F P.sub (n : ℤ)))
    (hB : FiniteType F (fun n : ℕ => H F P.space (n : ℤ))) :
    ∃ hR : FiniteType F (fun n : ℕ => HR F P (n : ℤ)),
      relativeEuler F P hR = ordinaryEuler F P.space hB - ordinaryEuler F P.sub hA := by
  obtain ⟨les, hles, _⟩ := P202.RelativeSingularChains.ordinary_les F F
  let Q := sequence (chains F) P
  let AN (n : ℕ) := H F P.sub (n : ℤ)
  let BN (n : ℕ) := H F P.space (n : ℤ)
  let RN (n : ℕ) := HR F P (n : ℤ)
  let i (n : ℕ) : AN n ⟶ BN n := homologyMap Q.f (n : ℤ)
  let j (n : ℕ) : BN n ⟶ RN n := homologyMap Q.g (n : ℤ)
  have rel (n : ℕ) : (ComplexShape.down ℤ).Rel ((n+1 : ℕ) : ℤ) (n : ℤ) := by
    change (n : ℤ) + 1 = ((n+1 : ℕ) : ℤ)
    simp
  let δ (n : ℕ) : RN (n+1) ⟶ AN n := connecting (les P) ((n+1 : ℕ) : ℤ) (n : ℤ) (rel n)
  have hij (n : ℕ) : (i n).hom.range = (j n).hom.ker :=
    ((hles P).1 n).exact 0 |>.moduleCat_range_eq_ker
  have hjδ (n : ℕ) : (j (n+1)).hom.range = (δ n).hom.ker :=
    ((hles P).2.1 _ _ (rel n)).exact 1 |>.moduleCat_range_eq_ker
  have hδi (n : ℕ) : (δ n).hom.range = (i n).hom.ker :=
    ((hles P).2.1 _ _ (rel n)).exact 2 |>.moduleCat_range_eq_ker
  have hsurj : Function.Surjective (j 0).hom := by
    have : Epi (j 0) := P202.RelativeSingularChains.ordinary_endpoint F F P
    exact (ModuleCat.epi_iff_surjective (j 0)).mp this
  have hfR (n : ℕ) : FiniteDimensional F (RN n) := by
    cases n with
    | zero =>
      let : FiniteDimensional F (BN 0) := hB.1 0
      exact FiniteDimensional.of_surjective (j 0).hom hsurj
    | succ n =>
      let : FiniteDimensional F (BN (n+1)) := hB.1 (n+1)
      let : FiniteDimensional F (AN n) := hA.1 n
      exact finite_of_module_exact (j (n+1)) (δ n) (hjδ n)
  obtain ⟨NA, hzA⟩ := hA.2
  obtain ⟨NB, hzB⟩ := hB.2
  let N := max NA NB
  have hzR (n : ℕ) (hn : N+1 ≤ n) : IsZero (RN n) := by
    cases n with
    | zero => omega
    | succ n =>
      have hNA : NA ≤ N := le_max_left _ _
      have hNB : NB ≤ N := le_max_right _ _
      exact zero_of_module_exact (j (n+1)) (δ n) (hjδ n)
        (hzB (n+1) (by omega)) (hzA n (by omega))
  let hR : FiniteType F RN := ⟨hfR, N+1, hzR⟩
  refine ⟨hR, ?_⟩
  let a (n : ℕ) : ℤ := Module.finrank F (AN n)
  let b (n : ℕ) : ℤ := Module.finrank F (BN n)
  let r (n : ℕ) : ℤ := Module.finrank F (RN n)
  let d (n : ℕ) : ℤ := Module.finrank F (δ n).hom.range
  let ir (n : ℕ) : ℤ := Module.finrank F (i n).hom.range
  let jr (n : ℕ) : ℤ := Module.finrank F (j n).hom.range
  have ha (n : ℕ) : a n = ir n + d n := by
    let : FiniteDimensional F (AN n) := hA.1 n
    have hr := (i n).hom.finrank_range_add_finrank_ker
    rw [← hδi n] at hr
    dsimp only [a, ir, d]
    exact_mod_cast hr.symm
  have hb (n : ℕ) : b n = jr n + ir n := by
    let : FiniteDimensional F (BN n) := hB.1 n
    have hr := (j n).hom.finrank_range_add_finrank_ker
    rw [← hij n] at hr
    dsimp only [b, jr, ir]
    exact_mod_cast hr.symm
  have hr0 : r 0 = jr 0 := by
    have ht := LinearMap.range_eq_top.mpr hsurj
    change (Module.finrank F (RN 0) : ℤ) = (Module.finrank F (j 0).hom.range : ℤ)
    rw [ht, finrank_top]
  have hrs (n : ℕ) : r (n+1) = d n + jr (n+1) := by
    let : FiniteDimensional F (RN (n+1)) := hfR (n+1)
    have hr := (δ n).hom.finrank_range_add_finrank_ker
    rw [← hjδ n] at hr
    dsimp only [r, d, jr]
    exact_mod_cast hr.symm
  have telescope (k : ℕ) :
      ∑ n ∈ Finset.range (k+1), (-1 : ℤ)^n * (r n - b n + a n) = (-1 : ℤ)^k * d k := by
    induction k with
    | zero => simp [hr0, ha 0, hb 0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, hrs k, hb (k+1), ha (k+1)]
      ring
  have hd : d N = 0 := by
    let : Subsingleton (AN N) := ModuleCat.subsingleton_of_isZero (hzA N (le_max_left _ _))
    change (Module.finrank F (δ N).hom.range : ℤ) = 0
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have htel := telescope N
  rw [hd, mul_zero] at htel
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at htel
  change eulerNumber F RN hR = eulerNumber F BN hB - eulerNumber F AN hA
  rw [Homology.eulerNumber_eq_sum F RN hR (N+1) hzR,
    Homology.eulerNumber_eq_sum F BN hB (N+1)
      (fun n hn => hzB n ((le_max_right NA NB).trans (Nat.le_of_succ_le hn))),
    Homology.eulerNumber_eq_sum F AN hA (N+1)
      (fun n hn => hzA n ((le_max_left NA NB).trans (Nat.le_of_succ_le hn)))]
  change (∑ n ∈ Finset.range (N+1), (-1 : ℤ)^n * r n) =
    (∑ n ∈ Finset.range (N+1), (-1 : ℤ)^n * b n) -
      (∑ n ∈ Finset.range (N+1), (-1 : ℤ)^n * a n)
  omega

end PairEuler

theorem emptyEuler : Expected.emptyEuler.{v} := by
  intro L _ hEmpty
  let : IsEmpty (TopCat.of L) := hEmpty
  let A := fun n : ℕ => H F (TopCat.of L) (n : ℤ)
  have hz (n : ℕ) : IsZero (A n) := P202.SingularDegreeZero.emptyOrdinary F F (TopCat.of L) n
  have hA : FiniteType F A := by
    refine ⟨fun n => ?_, 0, fun n _ => hz n⟩
    let : Subsingleton (A n) := ModuleCat.subsingleton_of_isZero (hz n)
    infer_instance
  refine ⟨hA, ?_⟩
  exact (Homology.eulerNumber_eq_sum F A hA 0 (fun n _ => hz n)).trans (by simp)

theorem coneEuler : Expected.coneEuler.{v} := by
  intro X L _ _ _ a hc U ha e he hL
  let P := puncturedPair (ClosedCone L) (vertex L)
  let E := fun n : ℕ => homologyIsoOfHomotopyEquiv (puncturedConeHomotopyEquiv (L := L)) n
  have hA : FiniteType F (fun n : ℕ => H F P.sub (n : ℤ)) :=
    finiteType_of_iso (fun n => (E n).symm) hL
  let := cone_contractible (L := L)
  obtain ⟨hB, heB⟩ := contractibleEuler (ClosedCone L)
  obtain ⟨hR, heR⟩ := pairEuler P hA hB
  let eR := fun n : ℕ => neighborhoodHomologyIso a (vertex L) hc U ha e he (n : ℤ)
  have hX : LocalFinite a := finiteType_of_iso (fun n => (eR n).symm) hR
  refine ⟨hX, (euler_eq_of_iso eR hX hR).trans ?_⟩
  change relativeEuler F P hR = _
  rw [heR]
  change ordinaryEuler F (TopCat.of (ClosedCone L)) hB - _ = _
  rw [heB]
  exact congrArg (fun z : ℤ => 1 - z) (euler_eq_of_iso E hA hL)

end JointGeometry.LocalEuler
