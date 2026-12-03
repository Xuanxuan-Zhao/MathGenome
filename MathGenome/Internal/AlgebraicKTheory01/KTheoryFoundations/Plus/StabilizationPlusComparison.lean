import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.StabilizationPlusComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.RingPlusModel
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.FreeStabilization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomologyComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.GroupClassifyingSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.WhiteheadLemma
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCategory
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.HurewiczOne
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.FundamentalGroupoid

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open P202.Cellular P202Specs.Topology
open scoped unitInterval

universe u

namespace KTheoryFoundations.Plus

open PlusCellModelSpec PlusExtensionSpec GroupClassifyingSpec TopologyModelSpec
open FreeStabilizationSpec StabilizationPlusComparisonSpec CoverHomologyComparisonSpec

private abbrev plusCW {R : Type u} [Ring R] (M : PlusPair R) : CWStructure M.space :=
  letI := M.bgCW
  letI := M.twoCW.cw
  M.threeCW.cw

private theorem plusInclusionEmbedding {R : Type u} [Ring R] (M : PlusPair R) :
    IsEmbedding M.incl := by
  letI := M.bgCW
  letI := M.twoCW.cw
  exact M.threeCW.oldEmbedding.isEmbedding.comp M.twoCW.oldEmbedding.isEmbedding

/-- Transport a based homotopy on the original classifying space to a
homotopy of extensions on the plus pair. -/
private theorem homotopicExtensions {R : Type u} [Ring R] (M : PlusPair R)
    {Y : TopCat.{u}} [CWStructure Y] [PathConnectedSpace Y] {y : Y}
    (hext : PlusExtensionSpec.plusExtension.{u,u}) (f g : BasedMap M.point y)
    (hkill : ∀ j : P R, (g.comp M.basedIncl).induced (sourcePiOne M.piBG j.val) = 1)
    (h : (f.map.comp M.incl).HomotopicRel (g.map.comp M.incl) {bgPoint (G R)}) :
    f.map.HomotopicRel g.map {M.point} := by
  letI := M.bgCW
  letI := M.twoCW.cw
  letI : CWStructure M.space := plusCW M
  let A : Subcomplex M.space := M.original
  let i := P202Specs.Topology.HomotopyExtension.subcomplexInclusion A
  let e : BG (G R) ≃ₜ A :=
    (plusInclusionEmbedding M).toHomeomorph.trans (Homeomorph.setCongr M.original_carrier.symm)
  have he : ∀ x, i (e x) = M.incl x := fun _ => rfl
  have hei : M.incl.comp ⟨e.symm, e.symm.continuous⟩ = i := by
    ext a
    change M.incl (e.symm a) = i a
    rw [← he, e.apply_symm_apply]
  obtain ⟨H⟩ := h
  let Hₐ : (f.map.comp i).Homotopy (g.map.comp i) :=
    (H.toHomotopy.compContinuousMap ⟨e.symm, e.symm.continuous⟩).cast
      (by rw [ContinuousMap.comp_assoc, hei]) (by rw [ContinuousMap.comp_assoc, hei])
  obtain ⟨F, K, hK⟩ := P202.Topology.cwHomotopyExtensionSelf
    M.space Y A f.map (g.map.comp i) Hₐ
  have hKₐ (t : I) (x : BG (G R)) : K (t, M.incl x) = H (t, x) := by
    calc
      K (t, M.incl x) = K (t, i (e x)) := by rw [he]
      _ = Hₐ (t, e x) := hK t (e x)
      _ = H (t, x) := by
        change H (t, e.symm (e x)) = H (t, x)
        rw [e.symm_apply_apply]
  have hpoint (t : I) : K (t, M.point) = f.map M.point :=
    (hKₐ t _).trans (H.eq_fst t (mem_singleton _))
  let F' : BasedMap M.point y := ⟨F, by rw [← K.apply_one, hpoint, f.point]⟩
  have hF : F'.map.comp M.incl = (g.comp M.basedIncl).map := by
    ext x
    exact (K.apply_one (M.incl x)).symm.trans ((hKₐ 1 x).trans (H.apply_one x))
  obtain ⟨L⟩ := (hext R M Y y (g.comp M.basedIncl) hkill).2 F' g hF rfl
  refine (show f.map.HomotopicRel F'.map {M.point} from ⟨⟨K, ?_⟩⟩).trans ⟨⟨L.toHomotopy, ?_⟩⟩
  · intro t x hx
    have hx' : x = M.point := mem_singleton_iff.mp hx
    subst x
    exact hpoint t
  · intro t x hx
    exact L.eq_fst t (mem_singleton_iff.mp hx ▸ mem_range_self (bgPoint (G R)))

private theorem basedMap_ext {X Y : TopCat.{u}} {x : X} {y : Y}
    {f g : BasedMap x y} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem inducedBijectiveAtImage {X Y : TopCat.{u}} {x : X} {y : Y}
    (f : BasedMap x y) (hf : Function.Bijective f.induced) :
    Function.Bijective (⟨f.map, rfl⟩ : BasedMap x (f.map x)).induced := by
  cases f with
  | mk f point =>
    subst y
    exact hf

private theorem extensionInduced {R : Type u} [Ring R] [HasFiniteBiproducts (Projectives R)]
    (M : PlusPair R) (d : Comparison R) (F : BasedMap M.point (zeroPoint R))
    (hF : F.map.comp M.incl = d.map.map) :
    F.induced.comp M.basedIncl.induced = d.map.induced := by
  rw [← P202.Topology.induced_comp]
  exact congrArg PointedMap.induced (basedMap_ext (X := BG (G R)) (Y := ZeroSpace R) hF)

open ALG02GroupTheory.IntegralBar SimplicialHomologySpec
open CoverSpec CoverHomologySpec RingPlusModelSpec P103.BalancedTensor
open scoped MonoidAlgebra

private theorem finiteMatricesInCommonBlock {R : Type u} [Ring R] (s : Finset (G R)) :
    ∃ n : ℕ, ∀ g ∈ s, ∃ a : FiniteGL R n, StableGL.ofFinite n a = g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert g s hg ih =>
    obtain ⟨m, a, ha⟩ := StableGL.exists_ofFinite g
    obtain ⟨n, hn⟩ := ih
    refine ⟨max m n, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨blockGL (le_max_left _ _) a, (StableGL.ofFinite_blockGL _ _).trans ha.symm⟩
    · obtain ⟨b, hb⟩ := hn x hx
      exact ⟨blockGL (le_max_right _ _) b, (StableGL.ofFinite_blockGL _ _).trans hb⟩

/-- On any prescribed finite set, stable conjugation agrees with conjugation
by a single elementary matrix. The inverse block occupies disjoint columns. -/
private theorem finiteConjugation {R : Type u} [Ring R] (g : G R) (s : Finset (G R)) :
    ∃ e : P R, ∀ a ∈ s, (e : G R) * a * (e : G R)⁻¹ = g * a * g⁻¹ := by
  classical
  obtain ⟨n, hn⟩ := finiteMatricesInCommonBlock (insert g s)
  obtain ⟨b, hb⟩ := hn g (Finset.mem_insert_self _ _)
  let e := ElementaryBlockFactorization.blockDiagonal b b⁻¹
  refine ⟨⟨StableGL.ofFinite (n + n) e, mem_elementarySubgroup.mpr
    ⟨n + n, e, ElementaryBlockFactorization.blockDiagonal_inv_mem b, rfl⟩⟩, ?_⟩
  intro a ha
  obtain ⟨c, hc⟩ := hn a (Finset.mem_insert_of_mem ha)
  have hblock : StableGL.ofFinite (n + n)
      (ElementaryBlockFactorization.blockDiagonal c (1 : FiniteGL R n)) = a := by
    rw [ElementaryBlockFactorization.blockDiagonal_one, StableGL.ofFinite_blockGL, hc]
  have hconj : StableGL.ofFinite (n + n)
      (ElementaryBlockFactorization.blockDiagonal (b * c * b⁻¹) (1 : FiniteGL R n)) =
      g * a * g⁻¹ := by
    rw [ElementaryBlockFactorization.blockDiagonal_one, StableGL.ofFinite_blockGL,
      map_mul, map_mul, map_inv, hb, hc]
  change StableGL.ofFinite (n + n) e * a * (StableGL.ofFinite (n + n) e)⁻¹ = _
  rw [← hconj, ← hblock, ← map_inv, ← map_mul, ← map_mul]
  apply congrArg (StableGL.ofFinite (n + n))
  symm
  apply (eq_mul_inv_iff_mul_eq).mpr
  -- Compare the same two block products before cancelling the elementary matrix.
  dsimp [e]
  rw [ElementaryBlockFactorization.blockDiagonal_mul,
    ElementaryBlockFactorization.blockDiagonal_mul]
  simp [mul_assoc]

private theorem barChainsAgreeOnSupport {R : Type u} [Ring R] [(P R).Normal]
    (g : G R) (n : ℕ) (c : (chains (P R)).X n) :
    ∃ e : P R,
      (chainsMap (subgroupConjugation (P R) g)).f n c =
        (chainsMap (subgroupConjugation (P R) (e : G R))).f n c := by
  classical
  change (Fin n → P R) →₀ Integers.{u} at c
  let s : Finset (G R) := c.support.biUnion fun x => Finset.univ.image fun i => (x i).val
  obtain ⟨e, he⟩ := finiteConjugation g s
  refine ⟨e, ?_⟩
  conv_lhs => rw [← Finsupp.sum_single c]
  conv_rhs => rw [← Finsupp.sum_single c]
  change (chainsMap (subgroupConjugation (P R) g)).f n
      (∑ x ∈ c.support, Finsupp.single x (c x)) =
    (chainsMap (subgroupConjugation (P R) (e : G R))).f n
      (∑ x ∈ c.support, Finsupp.single x (c x))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [groupHomology.chainsMap_f_single, groupHomology.chainsMap_f_single]
  congr 1
  funext i
  apply Subtype.ext
  exact (he (x i).val (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)).symm

/-- The finite support argument applies to each homology class, using a cycle
representative in the actual bar complex. -/
private theorem barHomologyAgreeOnClass {R : Type u} [Ring R] [(P R).Normal]
    (g : G R) (n : ℕ) (z : homology (P R) n) :
    ∃ e : P R,
      homologyMap (subgroupConjugation (P R) g) n z =
        homologyMap (subgroupConjugation (P R) (e : G R)) n z := by
  let K := chains (P R)
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance z
  obtain ⟨e, he⟩ := barChainsAgreeOnSupport g n (K.iCycles n c)
  refine ⟨e, ?_⟩
  let f := chainsMap (subgroupConjugation (P R) g)
  let k := chainsMap (subgroupConjugation (P R) (e : G R))
  have hc : HomologicalComplex.cyclesMap f n c = HomologicalComplex.cyclesMap k n c := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    change (HomologicalComplex.cyclesMap f n ≫ K.iCycles n) c =
      (HomologicalComplex.cyclesMap k n ≫ K.iCycles n) c
    rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i]
    exact he
  change (K.homologyπ n ≫ HomologicalComplex.homologyMap f n) c =
    (K.homologyπ n ≫ HomologicalComplex.homologyMap k n) c
  rw [HomologicalComplex.homologyπ_naturality, HomologicalComplex.homologyπ_naturality]
  exact congrArg (K.homologyπ n) hc

private def unliftGroupCategory (G : Type u) [Group G] : GroupCategory G ⥤ SingleObj G where
  obj x := x.down
  map f := f

private def liftGroupCategory (G : Type u) [Group G] : SingleObj G ⥤ GroupCategory G where
  obj x := ULift.up x
  map f := f

private def unliftNerve (G : Type u) [Group G] :
    nerve (GroupCategory G) ≅ groupNerve (GrpCat.of G) :=
  NatIso.ofComponents (fun _ =>
    { hom := ↾fun z => z ⋙ unliftGroupCategory G
      inv := ↾fun z => z ⋙ liftGroupCategory G
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

private def unliftBG (G : Type u) [Group G] :
    BG G ≅ realization.obj (groupNerve (GrpCat.of G)) :=
  realization.mapIso (unliftNerve G)

private theorem unliftBG_natural {G H : Type u} [Group G] [Group H] (f : G →* H) :
    classifyingSpace.map (groupFunctor f).toCatHom ≫ (unliftBG H).hom =
      (unliftBG G).hom ≫ realization.map (groupNerveMap (GrpCat.ofHom f)) := by
  change realization.map (nerveMap (groupFunctor f)) ≫ realization.map (unliftNerve H).hom =
    realization.map (unliftNerve G).hom ≫ realization.map (groupNerveMap (GrpCat.ofHom f))
  simp only [← Functor.map_comp]
  apply congrArg realization.map
  ext Δ : 1
  apply TypeCat.Hom.ext
  apply TypeCat.Fun.ext
  funext z
  change z ⋙ (groupFunctor f ⋙ unliftGroupCategory H) =
    z ⋙ (unliftGroupCategory G ⋙ f.toFunctor)
  apply congrArg (fun F => z ⋙ F)
  apply CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)

private theorem integralHomology_map_homotopic {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (n : ℤ) :
    (integralHomology n).map f = (integralHomology n).map g := by
  obtain ⟨H⟩ := h
  exact (P202.PrismHomotopy.homology ℤ ℤ (f := f) (g := g) H n).1

private theorem ordinaryHomologyNegative (X : TopCat.{u}) (n : ℤ) (hn : n < 0) :
    IsZero ((integralHomology n).obj X) := by
  open P202Specs.SingularChains in
  let K := (complex ℤ ℤ X).extend (degreeEmbedding 0)
  change IsZero (K.sc n).homology
  apply ShortComplex.isZero_homology_of_isZero_X₂
  change IsZero (K.X n)
  apply HomologicalComplex.isZero_extend_X
  intro i
  change (0 : ℤ) + i ≠ n
  omega

private theorem barConjugationInner {R : Type u} [Ring R] [(P R).Normal]
    (a : P R) (n : ℕ) :
    homologyMap (subgroupConjugation (P R) (a : G R)) n =
      𝟙 (homology (P R) n) := by
  let N := P R
  let f := subgroupConjugation N (a : G R)
  let F := groupFunctor f
  let A : F ⟶ 𝟭 (GroupCategory N) :=
    { app := fun _ => (show N from a⁻¹)
      naturality := by
        intro x y k
        apply Subtype.ext
        change (a : G R)⁻¹ * ((a : G R) * k.val * (a : G R)⁻¹) =
          k.val * (a : G R)⁻¹
        simp [mul_assoc] }
  let B := integralHomology (n : ℤ)
  have h₁ : B.map (classifyingSpace.map F.toCatHom) = 𝟙 (B.obj (BG N)) := by
    rw [← B.map_id, ← classifyingSpace.map_id]
    exact integralHomology_map_homotopic (KTheoryFoundations.Topology.classifyingNatTrans A) n
  have hs : B.map (realization.map (groupNerveMap (GrpCat.ofHom f))) =
      𝟙 (B.obj (realization.obj (groupNerve (GrpCat.of N)))) := by
    let i := B.map (unliftBG N).hom
    haveI : IsIso i := by dsimp [i]; infer_instance
    have hh : B.map (classifyingSpace.map F.toCatHom) ≫ i =
        i ≫ B.map (realization.map (groupNerveMap (GrpCat.ofHom f))) := by
      simpa only [Functor.map_comp] using congrArg B.map (unliftBG_natural f)
    rw [h₁, Category.id_comp] at hh
    apply (cancel_epi i).mp
    rw [Category.comp_id, ← hh]
  obtain ⟨e, he⟩ := KTheoryFoundations.SimplicialHomology.groupRealizationComparison.{u} n
  have hf := he (GrpCat.ofHom f)
  rw [hs, Category.id_comp] at hf
  change (e (GrpCat.of N)).hom = (e (GrpCat.of N)).hom ≫ integralRestriction.map (homologyMap f n) at hf
  change homologyMap f n = _
  apply integralRestriction.map_injective
  rw [integralRestriction.{u}.map_id]
  apply (cancel_epi (e (GrpCat.of N)).hom).mp
  rw [Category.comp_id, ← hf]

private theorem conjugationHomologyTrivial {R : Type u} [Ring R] [(P R).Normal]
    (g : G R) (n : ℤ) :
    (integralHomology n).map
        (classifyingSpace.map (groupFunctor (subgroupConjugation (P R) g)).toCatHom) =
      𝟙 ((integralHomology n).obj (BG (P R))) := by
  cases n with
  | negSucc n =>
    exact (ordinaryHomologyNegative _ _ (by omega)).eq_of_src _ _
  | ofNat n =>
    let f := subgroupConjugation (P R) g
    have h : homologyMap f n = 𝟙 (homology (P R) n) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      obtain ⟨e, he⟩ := barHomologyAgreeOnClass g n z
      exact he.trans (congrArg (fun k : homology (P R) n ⟶ homology (P R) n => k z) (barConjugationInner e n))
    obtain ⟨e, he⟩ := KTheoryFoundations.SimplicialHomology.groupRealizationComparison.{u} n
    have hf := he (GrpCat.ofHom f)
    change _ ≫ _ = _ ≫ integralRestriction.map (homologyMap f n) at hf
    rw [h, integralRestriction.{u}.map_id, Category.comp_id] at hf
    have hh : (integralHomology (n : ℤ)).map
        (realization.map (groupNerveMap (GrpCat.ofHom f))) = 𝟙 _ := by
      apply (cancel_mono (e (GrpCat.of (P R))).hom).mp
      rw [Category.id_comp, hf]
    let B := integralHomology (n : ℤ)
    have hu : B.map (classifyingSpace.map (groupFunctor f).toCatHom) ≫ B.map (unliftBG (P R)).hom =
        B.map (unliftBG (P R)).hom ≫ B.map (realization.map (groupNerveMap (GrpCat.ofHom f))) := by
      simpa only [Functor.map_comp] using congrArg B.map (unliftBG_natural f)
    change B.map (classifyingSpace.map (groupFunctor f).toCatHom) = _
    apply (cancel_mono (B.map (unliftBG (P R)).hom)).mp
    rw [hu, hh, Category.comp_id]
    exact (Category.id_comp _).symm

/-- The degree-one homology calculation identifies the map of fundamental
groups with the elementary quotient once the target group is commutative. -/
private theorem elementaryQuotientOnPiOne {R : Type u} [Ring R]
    [HasFiniteBiproducts (Projectives R)] (M : PlusPair R) (d : Comparison R)
    [IsMulCommutative (Pi1 (ZeroSpace R) (zeroPoint R))]
    (h : Function.Bijective (Abelianization.map d.map.induced)) :
    letI := M.normal
    ∃ e : Q R ≃* Pi1 (ZeroSpace R) (zeroPoint R),
      ∀ g : G R, d.map.induced (sourcePiOne M.piBG g) = e (QuotientGroup.mk' (P R) g) := by
  letI := M.normal
  let B := Pi1 (ZeroSpace R) (zeroPoint R)
  let l : Abelianization B →* B := Abelianization.lift (MonoidHom.id B)
  let eB : Abelianization B ≃* B :=
    { l with
      invFun := Abelianization.of
      left_inv := by
        intro x
        induction x using QuotientGroup.induction_on with
        | H x => rfl
      right_inv := fun _ => rfl }
  let e₁ : Q R ≃* Abelianization (G R) :=
    QuotientGroup.quotientMulEquivOfEq (elementarySubgroup_eq_commutator R)
  let e₂ := (sourcePiOne M.piBG).abelianizationCongr
  let e₃ := MulEquiv.ofBijective (Abelianization.map d.map.induced) h
  refine ⟨e₁.trans (e₂.trans (e₃.trans eB)), fun g => ?_⟩
  change d.map.induced (sourcePiOne M.piBG g) =
    eB (Abelianization.map d.map.induced (e₂ (Abelianization.of g)))
  rfl

private theorem mapIsIsoOfSquare {C D : Type*} [Category C] [Category D]
    (H : C ⥤ D) {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y)
    (i : A ≅ X) (j : B ≅ Y) (h : f ≫ j.hom = i.hom ≫ g)
    [IsIso (H.map f)] : IsIso (H.map g) := by
  have hs : H.map f ≫ H.map j.hom = H.map i.hom ≫ H.map g :=
    (H.map_comp f j.hom).symm.trans ((congrArg H.map h).trans (H.map_comp i.hom g))
  haveI : IsIso (H.map i.hom) := inferInstanceAs (IsIso (H.mapIso i).hom)
  haveI : IsIso (H.map j.hom) := inferInstanceAs (IsIso (H.mapIso j).hom)
  have hIso : IsIso (H.map f ≫ H.map j.hom) := inferInstance
  haveI : IsIso (H.map i.hom ≫ H.map g) := hs ▸ hIso
  exact IsIso.of_isIso_comp_left (H.map i.hom) (H.map g)

private def regularRepresentedModuleIso {D : Type u} [Group D]
    {V : ModuleCat.{u} ℤ} (a : D →* End V) :
    (rightTensor ℤ[D] ℤ[D]).obj (representedModule a) ≅ V :=
  (show Tensor ℤ[D] ℤ[D] (representedModule a) ≃+ (representedModule a)
    from leftUnit).toIntLinearEquiv.toModuleIso

private theorem regularRepresentedModuleIso_natural {D : Type u} [Group D]
    {V W : ModuleCat.{u} ℤ} {a : D →* End V} {b : D →* End W} (f : V ⟶ W)
    (h : ∀ q, (a q).asHom ≫ f = f ≫ (b q).asHom) :
    (rightTensor ℤ[D] ℤ[D]).map (representedMap f h) ≫
      (regularRepresentedModuleIso b).hom = (regularRepresentedModuleIso a).hom ≫ f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact leftUnit_natural (representedMap f h).hom z

private def regularRepresentedComplexIso {D : Type u} [Group D]
    {K : ChainComplex (ModuleCat.{u} ℤ) ℤ} (a : D →* End K) :
    ((rightTensor ℤ[D] ℤ[D]).mapHomologicalComplex (ComplexShape.down ℤ)).obj
      (representedComplex a) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun i => regularRepresentedModuleIso (degreeAction a i))
    (fun i j _ => (regularRepresentedModuleIso_natural
      (a := degreeAction a i) (b := degreeAction a j) (K.d i j)
      (fun q => (a q).asHom.comm i j)).symm)

private theorem regularRepresentedComplexIso_natural {D : Type u} [Group D]
    {K L : ChainComplex (ModuleCat.{u} ℤ) ℤ} {a : D →* End K} {b : D →* End L}
    (f : K ⟶ L) (h : ∀ q, (a q).asHom ≫ f = f ≫ (b q).asHom) :
    ((rightTensor ℤ[D] ℤ[D]).mapHomologicalComplex (ComplexShape.down ℤ)).map
        (representedChainMap f h) ≫ (regularRepresentedComplexIso b).hom =
      (regularRepresentedComplexIso a).hom ≫ f := by
  apply HomologicalComplex.hom_ext
  intro i
  exact regularRepresentedModuleIso_natural (a := degreeAction a i) (b := degreeAction b i)
    (f.f i) (fun q => congrArg (fun k : K ⟶ L => k.f i) (h q))

set_option maxHeartbeats 800000 in
/-- The regular-coefficient homology isomorphism of C06 is the actual
homology map of the lift from the pullback cover to the universal cover. -/
private theorem liftHomologyIsoOfRegularCoefficients {R : Type u} [Ring R]
    (hRing : RingPlusModelSpec.ringPlusModel.{u,u}) (M : PlusPair R) (n : ℤ) :
    IsIso ((integralHomology n).map (TopCat.ofHom (pullbackLift M.incl M.universalPlus.projection.map))) := by
  letI := M.normal
  let p := M.universalPlus.projection.map
  let D := TopCat.of (CoverPullback M.incl p)
  let L : D ⟶ M.universalPlus.space := TopCat.ofHom (pullbackLift M.incl p)
  let a := (M.piPlus.trans M.universalPlus.deckEquiv).toMonoidHom
  let a₀ := (pullbackDeck M.incl p).comp a
  let K := integralChains.obj D
  let K' := integralChains.obj M.universalPlus.space
  let ρ : Q R →* End K :=
    (Functor.mapEnd D integralChains).comp
      (deckSpaceAction (E := D) (pullbackProjection M.incl p) a₀)
  let targetAction : Q R →* End K' :=
    (Functor.mapEnd M.universalPlus.space integralChains).comp (deckSpaceAction p a)
  let T := (rightTensor ℤ[Q R] ℤ[Q R]).mapHomologicalComplex (ComplexShape.down ℤ)
  have hNat (q : Q R) : (ρ q).asHom ≫ integralChains.map L =
      integralChains.map L ≫ (targetAction q).asHom := by
    change integralChains.map (deckSpaceAction (E := D) (pullbackProjection M.incl p) a₀ q).asHom ≫
      integralChains.map L = integralChains.map L ≫ integralChains.map (deckSpaceAction p a q).asHom
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hs : T.map (pullbackChainMap M.incl p a) ≫ (regularRepresentedComplexIso targetAction).hom =
      (regularRepresentedComplexIso ρ).hom ≫ integralChains.map L := by
    exact regularRepresentedComplexIso_natural (integralChains.map L) hNat
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) n
  haveI : IsIso (H.map (T.map (pullbackChainMap M.incl p a))) := (hRing.2 R M).2.2.2 ℤ[Q R] n
  exact mapIsIsoOfSquare H (T.map (pullbackChainMap M.incl p a)) (integralChains.map L)
    (regularRepresentedComplexIso ρ) (regularRepresentedComplexIso targetAction) hs

open private universalProjection homologyFixed_of_commutes homotopyEquiv_homologyIso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomologyComparison
open private simplyConnected_range_eq_bot from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Covers

private def deckMap {Y E : TopCat.{u}} {p : C(E, Y)} (d : deck p) : E ⟶ E :=
  TopCat.ofHom ⟨d.val, d.val.continuous⟩

private theorem quotientModelDeckTrivial {R : Type u} [Ring R] [(P R).Normal]
    (M : PlusPair R) (g : G R) (n : ℤ) :
    let T := QuotientModel (P R)
    (integralHomology n).map
        (classifyingSpace.map (rightTranslation (QuotientGroup.mk' (P R))
          (QuotientGroup.mk' (P R) g)).toCatHom) =
      𝟙 ((integralHomology n).obj T) := by
  obtain ⟨b, hb⟩ := KTheoryFoundations.Topology.subgroupModel (N := P R)
  let e : ContinuousMap.HomotopyEquiv (BG (P R)) (QuotientModel (P R)) :=
    ⟨b.forward.map, b.backward.map, ⟨b.left.toHomotopy⟩, ⟨b.right.toHomotopy⟩⟩
  let j := (integralHomology n).map (classifyingSpace.map (subgroupInclusion (P R)).toCatHom)
  haveI : IsIso j := by
    have h := homotopyEquiv_homologyIso (X := BG (P R)) (Y := QuotientModel (P R)) e n
    exact congrArg (fun f => IsIso ((integralHomology n).map (TopCat.ofHom f))) hb ▸ h
  obtain ⟨_, Φ, hΦ, _, hconj⟩ := KTheoryFoundations.Topology.quotientDeckConjugation (P R) M.piBG M.edges
  have h := hconj g n
  dsimp only at h
  rw [hΦ, conjugationHomologyTrivial, Category.id_comp] at h
  apply (cancel_epi j).mp
  exact h.trans (Category.comp_id j).symm

/-- Triviality of the deck maps for the labelled universal cover of the
plus pair follows by transport of stable conjugation from the original cover. -/
private theorem plusModelCoverDeckTrivial {R : Type u} [Ring R]
    (hRing : RingPlusModelSpec.ringPlusModel.{u,u}) (M : PlusPair R)
    (d : deck M.universalPlus.projection.map) (n : ℤ) :
    (integralHomology n).map (deckMap (Y := M.space) d) = 𝟙 _ := by
  letI := M.normal
  let U := M.universalPlus
  letI : SimplyConnectedSpace U.space := U.simplyConnected
  let p := U.projection.map
  let D := TopCat.of (CoverPullback M.incl p)
  let H := integralHomology n
  have hi := (hRing.2 R M).2.1
  obtain ⟨e, he₀, he⟩ := KTheoryFoundations.Topology.quotientPullback
    (P R) M.piBG M.edges M.basedIncl U.projection U.regular.1 M.piPlus hi
  obtain ⟨q, rfl⟩ := (M.piPlus.trans U.deckEquiv).surjective d
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (P R) q
  let d := U.deckEquiv (M.piPlus (QuotientGroup.mk' (P R) g))
  have hd := KTheoryFoundations.Topology.pullbackDeckComparison
    (P R) M.piBG M.edges M.basedIncl U.projection U.regular.1 e he₀ he g d (by
      rw [hi]
      exact U.monodromy _)
  let L : D ⟶ U.space := TopCat.ofHom (pullbackLift M.incl p)
  let J : QuotientModel (P R) ⟶ D := (TopCat.isoOfHomeo e).hom
  let A := classifyingSpace.map
    (rightTranslation (QuotientGroup.mk' (P R)) (QuotientGroup.mk' (P R) g)).toCatHom
  have hcomm : A ≫ (J ≫ L) = (J ≫ L) ≫ deckMap (Y := M.space) d := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    exact congrArg (pullbackLift M.incl p) (hd z)
  haveI : IsIso (H.map L) := liftHomologyIsoOfRegularCoefficients hRing M n
  haveI : IsIso (H.map J) := by dsimp [J]; infer_instance
  haveI : IsIso (H.map (J ≫ L)) := by rw [H.map_comp]; infer_instance
  change H.map (deckMap (Y := M.space) d) = _
  apply (cancel_epi (H.map (J ≫ L))).mp
  have h := congrArg H.map hcomm
  rw [H.map_comp A, H.map_comp (J ≫ L), quotientModelDeckTrivial M g n, Category.id_comp] at h
  exact h.symm.trans (Category.comp_id _).symm

private theorem plusUniversalDeckTrivial {R : Type u} [Ring R]
    (hRing : RingPlusModelSpec.ringPlusModel.{u,u}) (M : PlusPair R) : TrivialUniversalDeckAction M.point := by
  letI : CWStructure M.space := plusCW M
  letI : PathConnectedSpace M.space := M.connected
  letI : LocallyPathConnectedSpace M.space :=
    (KTheoryFoundations.Topology.cwCoveringConditions M.space).1
  let E := TopCat.of (UniversalCover M.point)
  let q := universalProjection M.space M.point
  have ⟨hq, hsim⟩ := KTheoryFoundations.Topology.universalCovering M.space M.point
  letI : SimplyConnectedSpace E := hsim
  let q₀ : BasedMap (universalPoint M.point) M.point := ⟨q, rfl⟩
  let U := M.universalPlus
  letI : SimplyConnectedSpace U.space := U.simplyConnected
  let p := U.projection.map
  obtain ⟨e, _, he⟩ :=
    (P202.Topology.CoveringClassification.pointedIsomorphismCriterion E U.space M.space
      (universalPoint M.point) U.point M.point q₀ U.projection hq U.regular.1).mp
      ((simplyConnected_range_eq_bot q₀).trans (simplyConnected_range_eq_bot U.projection).symm)
  intro d n
  let d' : deck p :=
    ⟨(e.symm.trans d.val).trans e, by
      funext z
      change p (e (d.val (e.symm z))) = p z
      rw [he, show q (d.val (e.symm z)) = q (e.symm z) from congrFun d.property _, ← he, e.apply_symm_apply]⟩
  let J : E ⟶ U.space := (TopCat.isoOfHomeo e).hom
  haveI : IsIso ((integralHomology n).map J) := by dsimp [J]; infer_instance
  let a : E ⟶ E := deckMap (p := q) d
  refine homologyFixed_of_commutes J a (deckMap d') ?_ n
    (plusModelCoverDeckTrivial hRing M d' n)
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  change e (d.val x) = e (d.val (e.symm (e x)))
  rw [e.symm_apply_apply]

open private cell_pathComponent_preimage from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations

section Component
variable {X : Type u} [TopologicalSpace X] [CWStructure X] (x : X)

private abbrev ComponentCell (n : ℕ) :=
  {c : Cell X n // MapsTo (characteristic X n c) univ (pathComponent x)}

private theorem cell_mem_component (n : ℕ) (c : Cell X n)
    {z : X} (h : z ∈ openCell X n c) (hz : z ∈ pathComponent x) :
    MapsTo (characteristic X n c) univ (pathComponent x) := by
  obtain ⟨t, rfl⟩ := h
  rcases cell_pathComponent_preimage x n c with he | he
  · have h' : interiorInclusion n t ∈ characteristic X n c ⁻¹' pathComponent x := hz
    rw [he] at h'
    exact h'.elim
  · intro p _
    change p ∈ characteristic X n c ⁻¹' pathComponent x
    rw [he]
    trivial

@[instance_reducible] private def componentCellStructure : CellStructure (pathComponent x) where
  Cell := ComponentCell x
  characteristic n c :=
    ⟨fun t => ⟨characteristic X n c.val t, c.property (mem_univ t)⟩,
      (characteristic X n c.val).continuous.subtype_mk _⟩

local instance : CellStructure (pathComponent x) := componentCellStructure x

private theorem componentOpenCell (n : ℕ) (c : Cell (pathComponent x) n) :
    openCell (pathComponent x) n c = Subtype.val ⁻¹' openCell X n c.val := by
  ext p
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, congrArg Subtype.val hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, Subtype.ext hq⟩

/-- The actual component subspace has the CW structure inherited from the
characteristic disks contained in it. -/
@[instance_reducible] private def componentCW : CWStructure (pathComponent x) := by
  classical
  let forget : (Σ n, Cell (pathComponent x) n) → (Σ n, Cell X n) :=
    Sigma.map id (fun _ => Subtype.val)
  have hforget : Function.Injective forget :=
    Function.Injective.sigma_map Function.injective_id (fun _ => Subtype.val_injective)
  refine P202.Topology.cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_
  · intro n c
    apply (IsEmbedding.of_comp_iff (f := interiorMap (pathComponent x) n c)
      (g := (Subtype.val : pathComponent x → X)) IsEmbedding.subtypeVal).mp
    exact CWStructure.interior_embedding n c.val
  · intro a _ b _ h
    change Disjoint (openCell _ a.1 a.2) (openCell _ b.1 b.2)
    rw [componentOpenCell, componentOpenCell]
    exact (CWStructure.disjoint_interiors (mem_univ (forget a)) (mem_univ (forget b))
      (fun e => h (hforget e))).preimage _
  · apply eq_univ_of_forall
    intro p
    have hp : p.val ∈ (⋃ (n : ℕ) (c : Cell X n), openCell X n c) := by
      rw [CWStructure.cover]
      trivial
    obtain ⟨n, c, hc⟩ := mem_iUnion₂.mp hp
    refine mem_iUnion₂.mpr ⟨n, ⟨c, cell_mem_component x n c hc p.property⟩, ?_⟩
    rwa [componentOpenCell]
  · intro n c t _
    let p := boundaryMap (pathComponent x) n c t
    have hp : p.val ∈ skeletonLT X n := CWStructure.boundary_lands n c.val (mem_univ t)
    obtain ⟨m, hm, a, ha⟩ := by simpa only [skeletonLT, mem_iUnion] using hp
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, mem_iUnion.mpr
      ⟨⟨a, cell_mem_component x m a ha p.property⟩, ?_⟩⟩⟩
    rwa [componentOpenCell]
  · intro n c
    obtain ⟨F, hF⟩ := CWStructure.closure_finite n c.val
    have hfinite : (forget ⁻¹' (F : Set (Σ m, Cell X m))).Finite :=
      Set.Finite.preimage (fun _ _ _ _ h => hforget h) F.finite_toSet
    refine ⟨hfinite.toFinset, ?_⟩
    rintro p ⟨t, ht⟩
    obtain ⟨d, hd, hp⟩ := mem_iUnion₂.mp (hF ⟨t, congrArg Subtype.val ht⟩)
    let a : Σ n, Cell (pathComponent x) n := ⟨d.1, ⟨d.2, cell_mem_component x d.1 d.2 hp p.property⟩⟩
    refine mem_iUnion₂.mpr ⟨a, hfinite.mem_toFinset.mpr hd, ?_⟩
    rwa [componentOpenCell]
  · intro B
    constructor
    · intro h n c
      exact h.preimage (characteristic (pathComponent x) n c).continuous
    · intro h
      let A : Set X := Subtype.val '' B
      have hA : IsClosed A := (CWStructure.weak_topology A).mpr (fun n c => by
        rcases cell_pathComponent_preimage x n c with hc | hc
        · have hs : characteristic X n c ⁻¹' A ⊆ characteristic X n c ⁻¹' pathComponent x := by
            rintro t ⟨p, _, hp⟩
            change characteristic X n c t ∈ pathComponent x
            exact hp ▸ p.property
          rw [hc] at hs
          rw [subset_empty_iff.mp hs]
          exact isClosed_empty
        · let c' : Cell (pathComponent x) n := ⟨c, fun t _ => by
            change t ∈ characteristic X n c ⁻¹' pathComponent x
            rw [hc]
            trivial⟩
          have heq : characteristic X n c ⁻¹' A = characteristic (pathComponent x) n c' ⁻¹' B := by
            ext t
            constructor
            · rintro ⟨p, hp, he⟩
              have : p = characteristic (pathComponent x) n c' t := Subtype.ext he
              change characteristic (pathComponent x) n c' t ∈ B
              exact this ▸ hp
            · intro ht
              exact ⟨characteristic (pathComponent x) n c' t, ht, rfl⟩
          rw [heq]
          exact h n c')
      have heq : (Subtype.val : pathComponent x → X) ⁻¹' A = B :=
        preimage_image_eq B Subtype.val_injective
      rw [← heq]
      exact hA.preimage continuous_subtype_val

end Component

@[instance_reducible] private def zeroSpaceCW (R : Type u) [Ring R]
    [HasFiniteBiproducts (Projectives R)] : CWStructure (ZeroSpace R) := by
  classical
  letI : CWStructure (FractionSpace R) := (KTheoryFoundations.Topology.realizationCW
    (nerve (ProjectiveFractions R))).choose
  exact componentCW (TopologyModelSpec.classifyingVertex (zeroPair R))

open private integralCoeffLiftIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology

private def freeIntegralHomologyIso (n : ℕ) :
    integralHomology.{u} (n : ℤ) ≅ integralH.{u} n := by
  let K := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  let e : normalizedIntegralChains.{u} ≅
      (SimplicialHomologySpec.normalizedChains ℤ).obj integralCoefficients :=
    Functor.isoWhiskerRight ((SimplicialObject.whiskering _ _).mapIso integralCoeffLiftIso)
      (AlgebraicTopology.normalizedMooreComplex _)
  exact KTheoryFoundations.Topology.normalizedSingularHomologyIso n ≪≫
    Functor.isoWhiskerLeft TopCat.toSSet (Functor.isoWhiskerRight e K)

private theorem freeOrdinaryHomologyIso {R : Type u} [Ring R]
    [HasFiniteBiproducts (Projectives R)] (d : Comparison R) (hd : d.Homology) (n : ℤ) :
    IsIso ((integralHomology n).map (TopCat.ofHom d.map.map)) := by
  let f : BG (G R) ⟶ ZeroSpace R := TopCat.ofHom d.map.map
  cases n with
  | negSucc n =>
    exact (ordinaryHomologyNegative (BG (G R)) _ (by omega)).isIso
      (ordinaryHomologyNegative (ZeroSpace R) _ (by omega)) ((integralHomology _).map f)
  | ofNat n =>
    let i := freeIntegralHomologyIso n
    haveI : IsIso ((integralH n).map f) := (hd n).1
    haveI : IsIso ((integralHomology (n : ℤ)).map f ≫ i.hom.app (ZeroSpace R)) := by
      rw [i.hom.naturality f]
      infer_instance
    exact IsIso.of_isIso_comp_right ((integralHomology (n : ℤ)).map f) (i.hom.app (ZeroSpace R))

section HurewiczNaturality

open Opposite P202Specs.SingularChains P202Specs.HurewiczOne P202.HurewiczOne
open scoped Simplicial

private theorem cycleClass_eq_nonnegative (X : TopCat.{u}) (z : Chains ℤ X 1)
    (hz : boundary ℤ ℤ X 0 z = 0) :
    let K := complex ℤ ℤ X
    let e := K.extendHomologyIso (degreeEmbedding 0) (j := 1) (j' := (1 : ℤ)) (by rfl)
    e.hom (cycleClass X z hz) = K.homologyπ 1 (K.cyclesMk z 0 (by simp) hz) := by
  let K := complex ℤ ℤ X
  let S := K.sc' 2 1 0
  let hA := K.extendHomologyIso (degreeEmbedding 0) (j := 1) (j' := (1 : ℤ)) (by rfl)
  let hB := K.homologyIsoSc' 2 1 0 (by simp) (by simp)
  let hC := S.moduleCatHomologyIso
  let C₀ := K.cyclesIsoSc' 2 1 0 (by simp) (by simp)
  let C₁ := S.moduleCatCyclesIso
  let w := K.cyclesMk z 0 (by simp) hz
  change hA.hom (cycleClass X z hz) = K.homologyπ 1 w
  have hw : C₁.hom (C₀.hom w) = ⟨z, hz⟩ := by
    apply Subtype.ext
    have h₁ := S.moduleCatCyclesIso_hom_i
    have h₀ := K.cyclesIsoSc'_hom_iCycles 2 1 0 (by simp) (by simp)
    change ((C₀.hom ≫ C₁.hom ≫ S.moduleCatLeftHomologyData.i) w) = z
    rw [show C₁.hom ≫ S.moduleCatLeftHomologyData.i = S.iCycles from h₁, h₀]
    exact K.i_cyclesMk z 0 (by simp) hz
  apply (hB.trans hC).toLinearEquiv.injective
  change (hA ≪≫ hB ≪≫ hC).hom (cycleClass X z hz) =
    (hB.hom ≫ hC.hom) (K.homologyπ 1 w)
  have hleft : (hA ≪≫ hB ≪≫ hC).hom (cycleClass X z hz) =
      (LinearMap.range (boundaryToCycles X)).mkQ ⟨z, hz⟩ :=
    (homologyQuotientEquiv X).apply_symm_apply _
  rw [hleft]
  change _ = (K.homologyπ 1 ≫ hB.hom ≫ hC.hom) w
  rw [← Category.assoc, HomologicalComplex.π_homologyIsoSc'_hom, Category.assoc,
    ShortComplex.π_moduleCatCyclesIso_hom]
  change _ = (S.moduleCatLeftHomologyData.π) (C₁.hom (C₀.hom w))
  rw [hw]
  rfl

private theorem map_pathChain {X Y : TopCat.{u}} {x : X} {y : Y} (f : BasedMap x y)
    (a : Path x x) :
    (chainMap ℤ ℤ (TopCat.ofHom f.map)).f 1 (pathChain a) =
      pathChain ((a.map f.map.continuous).cast f.point.symm f.point.symm) := by
  change Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom f.map)).app (op ⦋1⦌))
      (Finsupp.single (pathSimplex a) (1 : ℤ)) = _
  rw [Finsupp.mapDomain_single]
  rfl

private theorem abelianizedHurewicz_natural {X Y : TopCat.{u}} {x : X} {y : Y}
    (f : BasedMap x y) (g : Abelianization (Pi1 X x)) :
    (integralHomology 1).map (TopCat.ofHom f.map) (abelianizedHurewicz x (Additive.ofMul g)) =
      abelianizedHurewicz y (Additive.ofMul (Abelianization.map f.induced g)) := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨a, rfl⟩ := P202.Topology.loopClass_surjective g
    let b := (a.map f.map.continuous).cast f.point.symm f.point.symm
    change (integralHomology 1).map (TopCat.ofHom f.map)
      (abelianizedHurewicz x (Additive.ofMul (Abelianization.of (loopClass a)))) =
      abelianizedHurewicz y (Additive.ofMul (Abelianization.of (f.induced (loopClass a))))
    rw [P202.Topology.inducedFormula, abelianizedHurewicz_loop, abelianizedHurewicz_loop]
    let K := complex ℤ ℤ X
    let L := complex ℤ ℤ Y
    let F := chainMap ℤ ℤ (TopCat.ofHom f.map)
    let eX := K.extendHomologyIso (degreeEmbedding 0) (j := 1) (j' := (1 : ℤ)) (by rfl)
    let eY := L.extendHomologyIso (degreeEmbedding 0) (j := 1) (j' := (1 : ℤ)) (by rfl)
    let c := K.cyclesMk (pathChain a) 0 (by simp) (loop_is_cycle x a)
    let d := L.cyclesMk (pathChain b) 0 (by simp) (loop_is_cycle y b)
    have hc : HomologicalComplex.cyclesMap F 1 c = d := by
      apply (ModuleCat.mono_iff_injective (L.iCycles 1)).mp inferInstance
      change (HomologicalComplex.cyclesMap F 1 ≫ L.iCycles 1) c = L.iCycles 1 d
      rw [HomologicalComplex.cyclesMap_i]
      change F.f 1 (K.iCycles 1 c) = L.iCycles 1 d
      have hx := K.i_cyclesMk (pathChain a) 0 (by simp) (loop_is_cycle x a)
      have hy := L.i_cyclesMk (pathChain b) 0 (by simp) (loop_is_cycle y b)
      change K.iCycles 1 c = _ at hx
      change L.iCycles 1 d = _ at hy
      rw [hx, hy]
      exact map_pathChain f a
    apply eY.toLinearEquiv.injective
    change (HomologicalComplex.homologyMap
      (HomologicalComplex.extendMap F (degreeEmbedding 0)) 1 ≫ eY.hom)
      (cycleClass X (pathChain a) _) = eY.hom (cycleClass Y (pathChain b) _)
    have he : HomologicalComplex.homologyMap (HomologicalComplex.extendMap F (degreeEmbedding 0)) 1 ≫ eY.hom =
        eX.hom ≫ HomologicalComplex.homologyMap F 1 :=
      HomologicalComplex.extendHomologyIso_hom_naturality F (degreeEmbedding 0)
        (j := 1) (j' := (1 : ℤ)) (by rfl)
    rw [he]
    change HomologicalComplex.homologyMap F 1 (eX.hom (cycleClass X (pathChain a) _)) = _
    rw [cycleClass_eq_nonnegative, cycleClass_eq_nonnegative]
    change (K.homologyπ 1 ≫ HomologicalComplex.homologyMap F 1) c = L.homologyπ 1 d
    rw [HomologicalComplex.homologyπ_naturality]
    exact congrArg (L.homologyπ 1) hc

private theorem abelianizationIsoOfHomology {X Y : TopCat.{u}} [PathConnectedSpace X]
    [PathConnectedSpace Y] {x : X} {y : Y} (f : BasedMap x y)
    [IsIso ((integralHomology 1).map (TopCat.ofHom f.map))] :
    Function.Bijective (Abelianization.map f.induced) := by
  let pathsX (z : X) := PathConnectedSpace.somePath x z
  let pathsY (z : Y) := PathConnectedSpace.somePath y z
  let ex : Additive (Abelianization (Pi1 X x)) ≃ ((integralHomology 1).obj X) :=
    ⟨abelianizedHurewicz x, inverseOnHomology pathsX, inverse_left pathsX, inverse_right pathsX⟩
  let ey : Additive (Abelianization (Pi1 Y y)) ≃ ((integralHomology 1).obj Y) :=
    ⟨abelianizedHurewicz y, inverseOnHomology pathsY, inverse_left pathsY, inverse_right pathsY⟩
  let J := (asIso ((integralHomology 1).map (TopCat.ofHom f.map))).toLinearEquiv
  have h : (Abelianization.map f.induced : _ → _) =
      (fun z => (ey.symm (J (ex (Additive.ofMul z)))).toMul) := by
    funext z
    apply Additive.ofMul.injective
    apply ey.injective
    change ey (Additive.ofMul (Abelianization.map f.induced z)) =
      ey (ey.symm (J (ex (Additive.ofMul z))))
    exact (abelianizedHurewicz_natural f z).symm.trans (ey.apply_symm_apply _).symm
  rw [h]
  exact ey.symm.bijective.comp (J.bijective.comp ex.bijective)

end HurewiczNaturality

section HomotopyTraces

open scoped unitInterval

private theorem evalAt_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g k : C(X, Y)} (H : f.Homotopy g) (K : g.Homotopy k) (x : X) :
    (H.trans K).evalAt x = (H.evalAt x).trans (K.evalAt x) := by
  ext t
  change (H.trans K) (t, x) = _
  rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

private theorem evalAt_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (x : X) :
    H.symm.evalAt x = (H.evalAt x).symm := by
  ext t
  rfl

private theorem changeBasepoint_cast {X : Type u} [TopologicalSpace X] {x y z : X}
    (h : z = y) (p : Path x y) (b : Path y y) :
    changeBasepoint (p.cast rfl h) (loopClass (b.cast h h)) =
      changeBasepoint p (loopClass b) := by
  subst z
  rfl

/-- The family obtained by varying the second factor of multiplication gives
a homotopy of the identity whose trace at the unit can realize any loop class. -/
private theorem loopClassesOfUnitHomotopies {X : Type u} [TopologicalSpace X] (x : X)
    (l r : C(X, X)) (hlr : l x = r x)
    (hl : (ContinuousMap.id X).Homotopy l) (hr : (ContinuousMap.id X).Homotopy r)
    (m : ∀ a : Path x x, r.Homotopy r)
    (hm : ∀ (a : Path x x) (t : I), m a (t, x) = l (a t)) :
    ∀ g : Pi1 X x, ∃ H : (ContinuousMap.id X).Homotopy (ContinuousMap.id X),
      loopClass (H.evalAt x) = g := by
  intro g
  let p : Path x (r x) := hr.evalAt x
  let q : Path x (r x) := (hl.evalAt x).cast rfl hlr.symm
  obtain ⟨a, ha⟩ := P202.Topology.loopClass_surjective (changeBasepoint q ((changeBasepoint p).symm g))
  let b : Path (r x) (r x) := ((a.map l.continuous).cast hlr.symm hlr.symm)
  have hb : (m a).evalAt x = b := by
    ext t
    exact hm a t
  have htransport : loopClass a = changeBasepoint q (loopClass b) := by
    have h := P202.Topology.unbasedHomotopy X X (ContinuousMap.id X) l hl x a
    change loopClass (a.map continuous_id) = _ at h
    rw [Path.map_id] at h
    exact h.trans (changeBasepoint_cast hlr.symm (hl.evalAt x) (a.map l.continuous)).symm
  have hbclass : loopClass b = (changeBasepoint p).symm g :=
    (changeBasepoint q).injective (htransport.symm.trans ha)
  let H := (hr.trans (m a)).trans hr.symm
  refine ⟨H, ?_⟩
  have htrace : H.evalAt x = (p.trans b).trans p.symm := by
    dsimp [H, p]
    rw [evalAt_trans, evalAt_trans, evalAt_symm, hb]
    rfl
  rw [htrace]
  apply P202.Topology.pathClass_injective
  change ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk b)).trans
      (Path.Homotopic.Quotient.mk p.symm) = pathClass g
  have h₁ : changeBasepoint p (loopClass b) = g :=
    (congrArg (changeBasepoint p) hbclass).trans ((changeBasepoint p).apply_symm_apply g)
  exact (P202.Topology.changeBasepoint_pathClass p (loopClass b)).symm.trans
    (congrArg pathClass h₁)

private theorem piOneCommutativeOfHomotopyTraces {X : Type u} [TopologicalSpace X] (x : X)
    (he : ∀ g : Pi1 X x, ∃ H : (ContinuousMap.id X).Homotopy (ContinuousMap.id X),
      loopClass (H.evalAt x) = g) :
    IsMulCommutative (Pi1 X x) := by
  constructor
  constructor
  intro g h
  obtain ⟨H, hH⟩ := he h
  obtain ⟨a, rfl⟩ := P202.Topology.loopClass_surjective g
  let b : Path x x := H.evalAt x
  have hH' : loopClass b = h := hH
  have e := Path.Homotopic.map_trans_evalAt H a
  change ((a.map continuous_id).trans b).Homotopic
    (b.trans (a.map continuous_id)) at e
  rw [Path.map_id] at e
  have hh := congrArg MulOpposite.op
    (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr e))
  change loopClass a * loopClass b = loopClass b * loopClass a at hh
  rwa [hH'] at hh

/-- Lifting an identity homotopy whose trace has the prescribed monodromy
joins the identity to the corresponding universal-cover deck transformation. -/
private theorem universalDeckTrivialOfHomotopyTraces {Y : TopCat.{u}}
    [CWStructure Y] [PathConnectedSpace Y] (y : Y)
    (he : ∀ g : Pi1 Y y, ∃ H : (ContinuousMap.id Y).Homotopy (ContinuousMap.id Y),
      loopClass (H.evalAt y) = g) : TrivialUniversalDeckAction y := by
  letI : LocallyPathConnectedSpace Y := (KTheoryFoundations.Topology.cwCoveringConditions Y).1
  obtain ⟨hp, hconn⟩ := KTheoryFoundations.Topology.universalCovering Y y
  let E := TopCat.of (UniversalCover y)
  letI : SimplyConnectedSpace E := hconn
  let p := universalProjection Y y
  let e := universalPoint y
  let e₀ : Fiber p y := ⟨e, rfl⟩
  obtain ⟨φ, hφ, _⟩ := KTheoryFoundations.Topology.universalDeck p hp y e₀
  intro d n
  obtain ⟨g, rfl⟩ := φ.surjective d
  obtain ⟨H, hg⟩ := he g
  let F : C(I × E, Y) := H.toContinuousMap.comp (ContinuousMap.prodMap (ContinuousMap.id I) p)
  have hF (z : E) : F (0, z) = p ((ContinuousMap.id E) z) := H.apply_zero (p z)
  let hc := P202.Topology.covering_to_library hp
  let K := hc.liftHomotopy F (ContinuousMap.id E) hF
  have hK (t : I) (z : E) : p (K (t, z)) = H (t, p z) :=
    congrFun (hc.liftHomotopy_lifts F (ContinuousMap.id E) hF) (t, z)
  let L : C(I, E) := K.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I e))
  have hL : L 1 = (φ g).val e := by
    let b : Path y y := H.evalAt y
    have h := P202.Topology.monodromyEndpointFormula E Y p hp y e₀ b L
      (fun t => hK t e) (hc.liftHomotopy_zero F (ContinuousMap.id E) hF e)
    have hg' : loopClass b = g := hg
    rw [hg', ← hφ] at h
    exact h.symm
  let dmap : C(E, E) := ⟨(φ g).val, (φ g).val.continuous⟩
  let K₁ : C(E, E) := K.comp ((ContinuousMap.const E (1 : I)).prodMk (ContinuousMap.id E))
  have hEq : K₁ = dmap := P202.Topology.coveringLiftUnique E Y E (dmap e) y e
    ⟨p, congrFun (φ g).property e⟩ hp ⟨p, rfl⟩ K₁ dmap
    ⟨fun z => (hK 1 z).trans (H.apply_one (p z)), hL⟩
    ⟨fun z => congrFun (φ g).property z, rfl⟩
  have h : (ContinuousMap.id E).Homotopy dmap :=
    ⟨K, hc.liftHomotopy_zero F (ContinuousMap.id E) hF,
      fun z => DFunLike.congr_fun hEq z⟩
  have hH := integralHomology_map_homotopic
    (f := (𝟙 E)) (g := TopCat.ofHom dmap) ⟨h⟩ n
  exact hH.symm.trans ((integralHomology n).map_id E)

end HomotopyTraces

section RealizedMultiplication
open CartesianMonoidalCategory
open scoped Simplicial MonoidalCategory unitInterval ZeroObject
open private productInverse productInverseCurried productInverse_projection realizationMap_const
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private pathComponent_clopen componentRetraction componentRetraction_apply from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EdgePresentation

section Monoidal
variable (D : Type u) [Category.{u} D] [MonoidalCategory D]

private abbrev N := nerve D
private abbrev B := realization.obj (N D)

private def nerveMultiplication : N D ⊗ N D ⟶ N D where
  app _ := ↾fun p => p.1.prod' p.2 ⋙ MonoidalCategory.tensor D
  naturality _ _ _ := rfl

private def classifyingProduct : C(B D, C(B D, B D)) :=
  ⟨fun x => (realization.map (nerveMultiplication D)).hom.comp (productInverseCurried (N D) (N D) x),
    (ContinuousMap.continuous_postcomp (realization.map (nerveMultiplication D)).hom).comp
      (productInverseCurried (N D) (N D)).continuous⟩

private abbrev multiplyRight (a : D) : D ⥤ D :=
  ((𝟭 D).prod' ((Functor.const D).obj a)) ⋙ MonoidalCategory.tensor D

private abbrev multiplyLeft (a : D) : D ⥤ D :=
  (((Functor.const D).obj a).prod' (𝟭 D)) ⋙ MonoidalCategory.tensor D

private abbrev baseVertex (a : D) : B D :=
  vertex (show (N D) _⦋0⦌ from ComposableArrows.mk₀ a)

private theorem realizationProduct_lift {Z : SSet.{u}} (f g : Z ⟶ N D) (x : realization.obj Z) :
    realization.map (lift f g) x = productInverse (realization.map f x, realization.map g x) := by
  let j := lift f g
  have h₀ : realization.map (fst (N D) (N D)) (realization.map j x) = realization.map f x :=
    congrArg (fun k : realization.obj Z ⟶ B D => k x)
      ((realization.map_comp j (fst (N D) (N D))).symm.trans
        (congrArg realization.map (lift_fst f g)))
  have h₁ : realization.map (snd (N D) (N D)) (realization.map j x) = realization.map g x :=
    congrArg (fun k : realization.obj Z ⟶ B D => k x)
      ((realization.map_comp j (snd (N D) (N D))).symm.trans
        (congrArg realization.map (lift_snd f g)))
  have hp := productInverse_projection (N D) (N D) (realization.map j x)
  change productInverse
    (realization.map (fst (N D) (N D)) (realization.map j x),
      realization.map (snd (N D) (N D)) (realization.map j x)) = _ at hp
  rw [h₀, h₁] at hp
  exact hp.symm

private theorem classifyingProduct_right (a : D) (x : B D) :
    classifyingProduct D x (baseVertex D a) = classifyingSpace.map (multiplyRight D a).toCatHom x := by
  let a₀ : (N D) _⦋0⦌ := ComposableArrows.mk₀ a
  let j := lift (𝟙 (N D)) (SSet.const a₀)
  have h := realizationProduct_lift D (𝟙 (N D)) (SSet.const a₀) x
  rw [realization.map_id, realizationMap_const, TopCat.id_app] at h
  change realization.map (nerveMultiplication D) (productInverse (x, vertex a₀)) = _
  rw [← h]
  change (realization.map j ≫ realization.map (nerveMultiplication D)) x = _
  rw [← realization.map_comp]
  rfl

private theorem classifyingProduct_left (a : D) (x : B D) :
    classifyingProduct D (baseVertex D a) x = classifyingSpace.map (multiplyLeft D a).toCatHom x := by
  let a₀ : (N D) _⦋0⦌ := ComposableArrows.mk₀ a
  let j := lift (SSet.const a₀) (𝟙 (N D))
  have h := realizationProduct_lift D (SSet.const a₀) (𝟙 (N D)) x
  rw [realization.map_id, realizationMap_const, TopCat.id_app] at h
  change realization.map (nerveMultiplication D) (productInverse (vertex a₀, x)) = _
  rw [← h]
  change (realization.map j ≫ realization.map (nerveMultiplication D)) x = _
  rw [← realization.map_comp]
  rfl

private def rightUnitTransformation {a : D} (e : a ≅ 𝟙_ D) : multiplyRight D a ⟶ 𝟭 D where
  app x := (𝟙 x ⊗ₘ e.hom) ≫ (ρ_ x).hom
  naturality x y f := by
    change (f ⊗ₘ 𝟙 a) ≫ (𝟙 y ⊗ₘ e.hom) ≫ (ρ_ y).hom =
      ((𝟙 x ⊗ₘ e.hom) ≫ (ρ_ x).hom) ≫ f
    rw [Category.assoc, ← MonoidalCategory.rightUnitor_naturality, ← Category.assoc,
      ← Category.assoc, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
    simp

private def leftUnitTransformation {a : D} (e : a ≅ 𝟙_ D) : multiplyLeft D a ⟶ 𝟭 D where
  app x := (e.hom ⊗ₘ 𝟙 x) ≫ (λ_ x).hom
  naturality x y f := by
    change (𝟙 a ⊗ₘ f) ≫ (e.hom ⊗ₘ 𝟙 y) ≫ (λ_ y).hom =
      ((e.hom ⊗ₘ 𝟙 x) ≫ (λ_ x).hom) ≫ f
    rw [Category.assoc, ← MonoidalCategory.leftUnitor_naturality, ← Category.assoc,
      ← Category.assoc, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
    simp

private theorem componentHasHomotopyTraces {a : D} (e : a ≅ 𝟙_ D)
    [CWStructure (B D)] :
    let X := ↥(pathComponent (baseVertex D a))
    let x : X := ⟨_, Joined.refl _⟩
    ∀ g : Pi1 X x, ∃ H : (ContinuousMap.id X).Homotopy (ContinuousMap.id X),
      loopClass (H.evalAt x) = g := by
  let y := baseVertex D a
  let X := ↥(pathComponent y)
  let x : X := ⟨y, Joined.refl _⟩
  let i : C(X, B D) := ⟨Subtype.val, continuous_subtype_val⟩
  let ret := componentRetraction y (pathComponent_clopen y)
  let μ := classifyingProduct D
  let l : C(X, X) := (ret.comp (μ y)).comp i
  let r : C(X, X) := ⟨fun z => ret (μ (i z) y),
    ret.continuous.comp ((continuous_eval_const y).comp (μ.continuous.comp i.continuous))⟩
  classical
  have hid : ret.comp i = ContinuousMap.id X := by
    apply ContinuousMap.ext
    intro z
    exact componentRetraction_apply y (pathComponent_clopen y) z.property
  have hl : (ContinuousMap.id X).Homotopy l := by
    let L := (KTheoryFoundations.Topology.classifyingNatTrans (leftUnitTransformation D e)).some
    let L' := (ContinuousMap.Homotopy.refl ret).comp (L.compContinuousMap i)
    refine (L'.cast ?_ ?_).symm
    · apply ContinuousMap.ext
      intro z
      exact congrArg ret (classifyingProduct_left D a (i z)).symm
    · rw [show (𝟭 D).toCatHom = 𝟙 (Cat.of D) from rfl, classifyingSpace.map_id]
      exact hid
  have hr : (ContinuousMap.id X).Homotopy r := by
    let R := (KTheoryFoundations.Topology.classifyingNatTrans (rightUnitTransformation D e)).some
    let R' := (ContinuousMap.Homotopy.refl ret).comp (R.compContinuousMap i)
    refine (R'.cast ?_ ?_).symm
    · apply ContinuousMap.ext
      intro z
      exact congrArg ret (classifyingProduct_right D a (i z)).symm
    · rw [show (𝟭 D).toCatHom = 𝟙 (Cat.of D) from rfl, classifyingSpace.map_id]
      exact hid
  let m (a : Path x x) : r.Homotopy r := by
    let c : C(X, C(I, B D)) :=
      ⟨fun z => (μ (i z)).comp (i.comp a.toContinuousMap),
        (ContinuousMap.continuous_precomp (i.comp a.toContinuousMap)).comp
          (μ.continuous.comp i.continuous)⟩
    refine ⟨⟨fun p => ret (c p.2 p.1),
      ret.continuous.comp ((ContinuousMap.continuous_uncurry_of_continuous c).comp continuous_swap)⟩,
      ?_, ?_⟩
    · intro z
      change ret (μ (i z) (i (a 0))) = ret (μ (i z) y)
      rw [a.source]
      rfl
    · intro z
      change ret (μ (i z) (i (a 1))) = ret (μ (i z) y)
      rw [a.target]
      rfl
  exact loopClassesOfUnitHomotopies x l r rfl hl hr m (fun _ _ => rfl)

end Monoidal

private theorem zeroComponentHasHomotopyTraces {R : Type u} [Ring R]
    [HasFiniteBiproducts (Projectives R)] (d : Comparison R) :
    ∀ g : Pi1 (ZeroSpace R) (zeroPoint R),
      ∃ H : (ContinuousMap.id (ZeroSpace R)).Homotopy (ContinuousMap.id (ZeroSpace R)),
        loopClass (H.evalAt (zeroPoint R)) = g := by
  classical
  let D := ProjectiveFractions R
  let a := zeroPair R
  letI : CWStructure (B D) := (KTheoryFoundations.Topology.realizationCW (N D)).choose
  let e : a ≅ 𝟙_ D := Specs.C07.Slots.slotIso (fun b => by
    cases b <;> change freeObject R 0 ≅ (0 : Projectives R) <;>
      exact d.zeroFree.iso (isZero_zero (Projectives R)))
  exact componentHasHomotopyTraces D e

end RealizedMultiplication

section TrivialCoefficients

open P202Specs.RelativeSingularChains P202Specs.SingularChains
open scoped Simplicial
open private upLocal_hom_ext simplexClass_map from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology
open private pullback_regular from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomologyComparison

private abbrev emptyPair (X : TopCat.{u}) : Pair.{u} := ⟨X, ∅⟩

private abbrev emptyPairMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    emptyPair X ⟶ emptyPair Y := ⟨f, fun _ hx => hx.elim⟩

private theorem emptyPairProjectionIso (X : TopCat.{u}) :
    IsIso (projection integralChains (emptyPair X)) := by
  have hzero : ∀ i : ℤ, IsZero ((integralChains.obj (emptyPair X).sub).X i) := by
    intro i
    cases i with
    | ofNat n =>
      let e := ordinaryNonnegativeIso ℤ ℤ (emptyPair X).sub n
      refine IsZero.of_iso ?_ e
      apply ModuleCat.isZero_iff_subsingleton.mpr
      haveI : IsEmpty (Simplex (emptyPair X).sub n) := ⟨fun s =>
        ((simplexEquiv _ n s) (Convexity.StdSimplex.single 0)).property⟩
      exact inferInstanceAs (Subsingleton (Simplex (emptyPair X).sub n →₀ ℤ))
    | negSucc n =>
      apply HomologicalComplex.isZero_extend_X
      intro i
      change (0 : ℤ) + i ≠ Int.negSucc n
      omega
  have hz : integralChains.map (emptyPair X).inclusion = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    exact (hzero i).eq_of_src _ _
  change IsIso (cokernel.π (integralChains.map (emptyPair X).inclusion))
  rw [hz]
  infer_instance

private def emptyCoverProjection {Y E : TopCat.{u}} (p : C(E, Y))
    {D : Type u} [Group D] (a : D →* deck p) :
    absoluteCoverChains p a ⟶ singularChains p a ∅ :=
  representedChainMap (projection integralChains (emptyPair E)) (fun q =>
    (projection_map integralChains ((liftedPairAction p a ∅) q).asHom).symm)

private instance emptyCoverProjection_isIso {Y E : TopCat.{u}} (p : C(E, Y))
    {D : Type u} [Group D] (a : D →* deck p) :
    IsIso (emptyCoverProjection p a) := by
  haveI := emptyPairProjectionIso E
  haveI (i : ℤ) : IsIso ((emptyCoverProjection p a).f i) := by
    let g := (projection integralChains (emptyPair E)).f i
    haveI : IsIso g := by dsimp [g]; infer_instance
    haveI : Mono ((emptyCoverProjection p a).f i) :=
      (ModuleCat.mono_iff_injective _).mpr ((ModuleCat.mono_iff_injective g).mp inferInstance)
    haveI : Epi ((emptyCoverProjection p a).f i) :=
      (ModuleCat.epi_iff_surjective _).mpr ((ModuleCat.epi_iff_surjective g).mp inferInstance)
    exact isIso_of_mono_of_epi _
  exact HomologicalComplex.Hom.isIso_of_components _

private abbrev emptyCoverLiftPairMap {X Y E : TopCat.{u}} (f : C(X, Y)) (p : C(E, Y)) :
    liftedPair (E := TopCat.of (CoverPullback f p)) (pullbackProjection f p) ∅ ⟶
      liftedPair p ∅ :=
  emptyPairMap (TopCat.ofHom (pullbackLift f p))

private def emptyCoverLiftMap {X Y E : TopCat.{u}} (f : C(X, Y)) (p : C(E, Y))
    {D : Type u} [Group D] (a : D →* deck p) :
    singularChains (E := TopCat.of (CoverPullback f p)) (pullbackProjection f p)
      ((pullbackDeck f p).comp a) ∅ ⟶ singularChains p a ∅ :=
  representedChainMap (integralRelativeFunctor.map (emptyCoverLiftPairMap f p)) (fun q => by
    change integralRelativeFunctor.map ((liftedPairAction (E := TopCat.of (CoverPullback f p))
      (pullbackProjection f p) ((pullbackDeck f p).comp a) ∅ q).asHom) ≫ _ =
      _ ≫ integralRelativeFunctor.map ((liftedPairAction p a ∅ q).asHom)
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg integralRelativeFunctor.map
    apply PairMap.ext
    rfl)

private theorem emptyCoverProjection_natural {X Y E : TopCat.{u}}
    (f : C(X, Y)) (p : C(E, Y)) {D : Type u} [Group D] (a : D →* deck p) :
    pullbackChainMap f p a ≫ emptyCoverProjection p a =
      emptyCoverProjection (E := TopCat.of (CoverPullback f p)) (pullbackProjection f p)
          ((pullbackDeck f p).comp a) ≫ emptyCoverLiftMap f p a := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact congrArg (fun k => k.f i z) (projection_map integralChains (emptyCoverLiftPairMap f p)).symm

private theorem emptyCoverLiftMap_simplex {X Y E : TopCat.{u}}
    (f : C(X, Y)) (p : C(E, Y)) {D : Type u} [Group D] (a : D →* deck p) (n : ℕ)
    (s : Simplex (TopCat.of (CoverPullback f p)) n) :
    (emptyCoverLiftMap f p a).f (n : ℤ)
      (simplexClass (liftedPair (E := TopCat.of (CoverPullback f p)) (pullbackProjection f p) ∅) n s) =
    simplexClass (liftedPair p ∅) n (projectedSimplex
      (Y := E) (E := TopCat.of (CoverPullback f p)) (pullbackLift f p) n s) := by
  exact simplexClass_map (emptyCoverLiftPairMap f p) n s

private theorem trivialComparison_natural {X Y E : TopCat.{u}}
    (f : C(X, Y)) (p : C(E, Y)) {D : Type u} [Group D] (a : D →* deck p)
    (h : IsRegular p a)
    (h' : IsRegular (E := TopCat.of (CoverPullback f p)) (pullbackProjection f p) ((pullbackDeck f p).comp a)) :
    letI := trivialRight (Q := D)
    let U := (ModuleCat.uliftFunctor.{u,u} ℤ).mapHomologicalComplex (ComplexShape.down ℤ)
    let T := (rightTensor ℤ[D] ℤ).mapHomologicalComplex (ComplexShape.down ℤ)
    ∃ (e : U.obj (T.obj (singularChains p a ∅)) ≅ U.obj (integralRelativeFunctor.obj (emptyPair Y)))
      (e' : U.obj (T.obj (singularChains (E := TopCat.of (CoverPullback f p))
        (pullbackProjection f p) ((pullbackDeck f p).comp a) ∅)) ≅
        U.obj (integralRelativeFunctor.obj (emptyPair X))),
      U.map (T.map (emptyCoverLiftMap f p a)) ≫ e.hom =
        e'.hom ≫ U.map (integralRelativeFunctor.map (emptyPairMap (TopCat.ofHom f))) := by
  letI := trivialRight (Q := D)
  let E' := TopCat.of (CoverPullback f p)
  let p' : C(E', X) := pullbackProjection f p
  let a' := (pullbackDeck f p).comp a
  let F : emptyPair X ⟶ emptyPair Y := emptyPairMap (TopCat.ofHom f)
  obtain ⟨e, he⟩ := CoverHomology.trivialComparison p a h ∅
  obtain ⟨e', he'⟩ := CoverHomology.trivialComparison p' a' h' ∅
  refine ⟨e, e', ?_⟩
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | negSucc n =>
    apply IsZero.eq_of_tgt
    exact (ModuleCat.uliftFunctor.{u,u} ℤ).map_isZero
      (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (emptyPair Y) _ (by omega)).1
  | ofNat n =>
    apply upLocal_hom_ext p' a' ∅ n
    intro s
    change e.hom.f (n : ℤ) (ULift.up (tmul ℤ[D] (1 : ℤ)
      ((emptyCoverLiftMap f p a).f (n : ℤ) (simplexClass (liftedPair p' ∅) n s)))) =
      ULift.up ((integralRelativeFunctor.map F).f (n : ℤ)
        ((e'.hom.f (n : ℤ) (ULift.up (tmul ℤ[D] (1 : ℤ) (simplexClass (liftedPair p' ∅) n s)))).down))
    rw [emptyCoverLiftMap_simplex, he, he']
    apply ULift.ext
    change simplexClass (emptyPair Y) n (projectedSimplex p n (projectedSimplex (pullbackLift f p) n s)) =
      (integralRelativeFunctor.map F).f (n : ℤ) (simplexClass (emptyPair X) n (projectedSimplex p' n s))
    rw [simplexClass_map F]
    congr 1
    apply (simplexEquiv Y n).injective
    simp only [projectedSimplex, Equiv.apply_symm_apply]
    ext t
    exact ((simplexEquiv E' n s) t).property

private def uliftChainIso :
    (ModuleCat.uliftFunctor.{u,u} ℤ).mapHomologicalComplex (ComplexShape.down ℤ) ≅
      𝟭 (ChainComplex (ModuleCat.{u} ℤ) ℤ) := by
  let e (M : ModuleCat.{u} ℤ) : (ModuleCat.uliftFunctor.{u,u} ℤ).obj M ≅ M :=
    ULift.moduleEquiv.toModuleIso
  refine NatIso.ofComponents (fun K =>
    HomologicalComplex.Hom.isoOfComponents (fun i => e (K.X i))
      (fun _ _ _ => by ext x; rfl)) ?_
  intro K L f
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private theorem regularReindex {X E : TopCat.{u}} {p : C(E, X)}
    {D D' : Type u} [Group D] [Group D'] {a : D →* deck p}
    (h : IsRegular p a) (e : D' ≃* D) :
    IsRegular p (a.comp e.toMonoidHom) := by
  refine ⟨h.1, fun y x x' => ?_⟩
  obtain ⟨d, hd, hd'⟩ := h.2 y x x'
  refine ⟨e.symm d, ?_, fun d' h' => ?_⟩
  · exact (congrArg (fun z => deckFiber p y (a z) x) (e.apply_symm_apply d)).trans hd
  · exact e.injective ((hd' (e d') h').trans (e.apply_symm_apply d).symm)

private theorem regularPullback {X Y E : TopCat.{u}} (f : C(X, Y)) (p : C(E, Y))
    {D : Type u} [Group D] (e : D ≃* deck p) (h : IsRegular p e.toMonoidHom) :
    IsRegular (E := TopCat.of (CoverPullback f p)) (pullbackProjection f p)
      ((pullbackDeck f p).comp e.toMonoidHom) := by
  have he := regularReindex h e.symm
  have hid : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id (deck p) := by
    exact MonoidHom.ext e.apply_symm_apply
  rw [hid] at he
  exact regularReindex (pullback_regular f p he) e

private abbrev liftedTrivialRight (D : Type u) [Group D] :
    Module ℤ[D]ᵐᵒᵖ (ULift.{u} ℤ) :=
  Module.compHom _ ((augmentation (Q := D)).fromOpposite (fun _ _ => Commute.all _ _))

private def trivialRightLiftIso (D : Type u) [Group D] :
    letI := trivialRight (Q := D)
    letI := liftedTrivialRight D
    (rightTensor ℤ[D] (ULift.{u} ℤ) : ModuleCat.{u} ℤ[D] ⥤ ModuleCat.{u} ℤ) ≅
      rightTensor ℤ[D] ℤ := by
  letI := trivialRight (Q := D)
  letI := liftedTrivialRight D
  let E : ULift.{u} ℤ ≃ₗ[ℤ[D]ᵐᵒᵖ] ℤ := { AddEquiv.ulift with map_smul' := fun _ _ => rfl }
  let J (N : ModuleCat.{u} ℤ[D]) :
      (rightTensor ℤ[D] (ULift.{u} ℤ)).obj N ≅ (rightTensor ℤ[D] ℤ).obj N :=
    { hom := ModuleCat.ofHom (P103.BalancedTensor.map E.toLinearMap LinearMap.id).toIntLinearMap
      inv := ModuleCat.ofHom (P103.BalancedTensor.map E.symm.toLinearMap LinearMap.id).toIntLinearMap
      hom_inv_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        change P103.BalancedTensor.map E.symm.toLinearMap LinearMap.id
          (P103.BalancedTensor.map E.toLinearMap LinearMap.id z) = z
        induction z using P103.BalancedTensor.induction_on with
        | h0 => simp
        | ht a x => simp
        | ha x y hx hy => simp [hx, hy]
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        change P103.BalancedTensor.map E.toLinearMap LinearMap.id
          (P103.BalancedTensor.map E.symm.toLinearMap LinearMap.id z) = z
        induction z using P103.BalancedTensor.induction_on with
        | h0 => simp
        | ht a x => simp
        | ha x y hx hy => simp [hx, hy] }
  refine NatIso.ofComponents J ?_
  intro N N' f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change P103.BalancedTensor.map E.toLinearMap LinearMap.id
      (P103.BalancedTensor.map LinearMap.id f.hom z) =
    P103.BalancedTensor.map LinearMap.id f.hom
      (P103.BalancedTensor.map E.toLinearMap LinearMap.id z)
  induction z using P103.BalancedTensor.induction_on with
  | h0 => simp
  | ht a x => simp
  | ha x y hx hy => simp [hx, hy]

private def trivialRightChainLiftIso (D : Type u) [Group D] :
    letI := trivialRight (Q := D)
    letI := liftedTrivialRight D
    ((rightTensor ℤ[D] (ULift.{u} ℤ)).mapHomologicalComplex (ComplexShape.down ℤ)) ≅
      ((rightTensor ℤ[D] ℤ).mapHomologicalComplex (ComplexShape.down ℤ)) := by
  letI := trivialRight (Q := D)
  letI := liftedTrivialRight D
  let e := trivialRightLiftIso D
  refine NatIso.ofComponents (fun K => HomologicalComplex.Hom.isoOfComponents
    (fun i => e.app (K.X i)) (fun i j _ => (e.hom.naturality (K.d i j)).symm)) ?_
  intro K L f
  apply HomologicalComplex.hom_ext
  intro i
  exact e.hom.naturality (f.f i)

private theorem downstairsHomologyIsoOfTrivialCoefficients {X Y E : TopCat.{u}}
    (f : C(X, Y)) (p : C(E, Y)) {D : Type u} [Group D] (a : D ≃* deck p)
    (hp : IsRegular p a.toMonoidHom) (n : ℤ)
    (hf : letI := liftedTrivialRight D
      IsIso (HomologicalComplex.homologyMap
        (((rightTensor ℤ[D] (ULift.{u} ℤ)).mapHomologicalComplex (ComplexShape.down ℤ)).map
          (pullbackChainMap f p a.toMonoidHom)) n)) :
    IsIso ((integralHomology n).map (TopCat.ofHom f)) := by
  letI := trivialRight (Q := D)
  letI := liftedTrivialRight D
  let E' := TopCat.of (CoverPullback f p)
  let p' : C(E', X) := pullbackProjection f p
  let a' := (pullbackDeck f p).comp a.toMonoidHom
  let T := (rightTensor ℤ[D] ℤ).mapHomologicalComplex (ComplexShape.down ℤ)
  let T' := (rightTensor ℤ[D] (ULift.{u} ℤ)).mapHomologicalComplex (ComplexShape.down ℤ)
  let V := (ModuleCat.uliftFunctor.{u,u} ℤ).mapHomologicalComplex (ComplexShape.down ℤ)
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) n
  let F := pullbackChainMap f p a.toMonoidHom
  let G := emptyCoverLiftMap f p a.toMonoidHom
  let j := integralRelativeFunctor.map (emptyPairMap (TopCat.ofHom f))
  haveI : IsIso (H.map (T'.map F)) := hf
  let i := trivialRightChainLiftIso D
  haveI : IsIso (H.map (T.map F)) :=
    mapIsIsoOfSquare H (T'.map F) (T.map F) (i.app _) (i.app _) (i.hom.naturality F)
  let eX := T.mapIso (asIso (emptyCoverProjection p' a'))
  let eY := T.mapIso (asIso (emptyCoverProjection p a.toMonoidHom))
  have hSquare : T.map F ≫ eY.hom = eX.hom ≫ T.map G := by
    change T.map F ≫ T.map (emptyCoverProjection p a.toMonoidHom) =
      T.map (emptyCoverProjection p' a') ≫ T.map G
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg T.map (emptyCoverProjection_natural f p a.toMonoidHom)
  haveI : IsIso (H.map (T.map G)) := mapIsIsoOfSquare H _ _ eX eY hSquare
  haveI : IsIso (H.map (V.map (T.map G))) := by
    let i := uliftChainIso.{u}.symm
    exact mapIsIsoOfSquare H (T.map G) (V.map (T.map G)) (i.app _) (i.app _)
      (i.hom.naturality (T.map G))
  obtain ⟨iY, iX, he⟩ := trivialComparison_natural f p a.toMonoidHom hp (regularPullback f p a hp)
  haveI : IsIso (H.map (V.map j)) := mapIsIsoOfSquare H _ _ iX iY he
  haveI : IsIso (H.map j) := by
    let i := uliftChainIso.{u}
    exact mapIsIsoOfSquare H (V.map j) j (i.app _) (i.app _) (i.hom.naturality j)
  let πX := projection integralChains (emptyPair X)
  let πY := projection integralChains (emptyPair Y)
  haveI : IsIso πX := emptyPairProjectionIso X
  haveI : IsIso πY := emptyPairProjectionIso Y
  let e₀ := (asIso πX).symm
  let e₁ := (asIso πY).symm
  have hπ : πX ≫ j = integralChains.map (TopCat.ofHom f) ≫ πY :=
    projection_map integralChains (emptyPairMap (TopCat.ofHom f))
  have hs : j ≫ e₁.hom = e₀.hom ≫ integralChains.map (TopCat.ofHom f) := by
    have h : (e₀.inv ≫ j) ≫ e₁.hom = integralChains.map (TopCat.ofHom f) :=
      e₁.eq_comp_inv.mp hπ
    exact e₀.inv_comp_eq.mp ((Category.assoc e₀.inv j e₁.hom).symm.trans h)
  exact mapIsIsoOfSquare H j (integralChains.map (TopCat.ofHom f)) e₀ e₁ hs

/-- Augmentation coefficients compute the ordinary homology map of the
specified inclusion. -/
private theorem plusInclusionHomologyIso {R : Type u} [Ring R] (M : PlusPair R)
    (hRing : RingPlusModelSpec.ringPlusModel.{u,u}) (n : ℤ) :
    IsIso ((integralHomology n).map (TopCat.ofHom M.incl)) := by
  letI := M.normal
  let U := M.universalPlus
  let a := M.piPlus.trans U.deckEquiv
  letI := liftedTrivialRight (Q R)
  exact downstairsHomologyIsoOfTrivialCoefficients M.incl U.projection.map a
    (regularReindex U.regular M.piPlus) n ((hRing.2 R M).2.2.2 (ULift.{u} ℤ) n)

end TrivialCoefficients

private theorem extendEquivalence {R : Type u} [Ring R]
    [HasFiniteBiproducts (Projectives R)] (M : PlusPair R) (d : Comparison R)
    [CWStructure (ZeroSpace R)] [PathConnectedSpace (ZeroSpace R)]
    (hext : PlusExtensionSpec.plusExtension.{u,u})
    (hPlusPi : ∀ g : G R, letI := M.normal
      M.basedIncl.induced (sourcePiOne M.piBG g) = M.piPlus (QuotientGroup.mk' (P R) g))
    (e : letI := M.normal; Q R ≃* Pi1 (ZeroSpace R) (zeroPoint R))
    (he : ∀ g : G R, letI := M.normal
      d.map.induced (sourcePiOne M.piBG g) = e (QuotientGroup.mk' (P R) g))
    (hPlus : ∀ n : ℤ, IsIso ((integralHomology n).map (TopCat.ofHom M.incl)))
    (hd : ∀ n : ℤ, IsIso ((integralHomology n).map (TopCat.ofHom d.map.map)))
    (hX : TrivialUniversalDeckAction M.point)
    (hY : TrivialUniversalDeckAction (X := ZeroSpace R) (zeroPoint R)) :
    ∃ F : BasedMap M.point (zeroPoint R), Compares M d F := by
  letI := M.normal
  letI : CWStructure M.space := plusCW M
  letI : PathConnectedSpace M.space := M.connected
  obtain ⟨F, hF⟩ := (hext R M (ZeroSpace R) (zeroPoint R) d.map (fun j => by
    have hj : QuotientGroup.mk' (P R) j.val = 1 := (QuotientGroup.eq_one_iff _).2 j.property
    rw [he, hj, map_one])).1
  have hπ (q : Q R) : F.induced (M.piPlus q) = e q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (P R) q
    rw [← hPlusPi]
    exact (DFunLike.congr_fun (extensionInduced M d F hF)
      (sourcePiOne M.piBG g)).trans (he g)
  let f : M.space ⟶ ZeroSpace R := TopCat.ofHom F.map
  have hhom (n : ℤ) : IsIso ((integralHomology n).map f) := by
    have h : (integralHomology n).map (TopCat.ofHom M.incl) ≫ (integralHomology n).map f =
        (integralHomology n).map (TopCat.ofHom d.map.map) := by
      rw [← Functor.map_comp]
      exact congrArg ((integralHomology n).map) (congrArg TopCat.ofHom hF)
    haveI := hPlus n
    haveI := hd n
    haveI : IsIso ((integralHomology n).map (TopCat.ofHom M.incl) ≫
      (integralHomology n).map f) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_left ((integralHomology n).map (TopCat.ofHom M.incl)) _
  have hbij : Function.Bijective F.induced := by
    have h : (F.induced : Pi1 M.space M.point → Pi1 (ZeroSpace R) (zeroPoint R)) =
        e ∘ M.piPlus.symm := by
      funext p
      simpa using hπ (M.piPlus.symm p)
    rw [h]
    exact e.bijective.comp M.piPlus.symm.bijective
  have hweak : IsWeakEquivalence F.map :=
    KTheoryFoundations.CoverHomologyComparison.coverHomologyComparison M.space (ZeroSpace R) f M.point
      (inducedBijectiveAtImage F hbij) hhom hX
      (F.point.symm ▸ hY)
  exact ⟨F, hF, ⟨e, he, hπ⟩, hhom, hX, hY,
    P202.Topology.whitehead F.map ((KTheoryFoundations.Topology.whiteheadCompatibility F.map).1 hweak)⟩

/-- Once the individual maps are constructed, the based homotopy on BG
determines the naturality square on their plus extensions. -/
private theorem assembleComparison
    (hext : PlusExtensionSpec.plusExtension.{u,u}) (hnat : PlusExtensionSpec.ringNaturality.{u})
    (hπ : ∀ (R : Type u) [Ring R] (M : PlusPair R) (j : P R),
      M.basedIncl.induced (sourcePiOne M.piBG j.val) = 1)
    (cw : ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)], CWStructure (ZeroSpace R))
    (localComparison :
      ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)]
        (M : PlusPair R) (d : Comparison R), d.Homology →
        ∃ F : BasedMap M.point (zeroPoint R), Compares M d F) :
    stabilizationPlusComparison.{u} := by
  classical
  intro M d hd hn
  let F (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)] :=
    (localComparison R (M R) (d R) (hd R)).choose
  have hF (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)] :
      Compares (M R) (d R) (F R) :=
    (localComparison R (M R) (d R) (hd R)).choose_spec
  obtain ⟨maps, hmaps, hid, hcomp⟩ := hnat M
  refine ⟨F, maps, hF, @hmaps, hid, @hcomp, ?_⟩
  intro R S _ _ _ _ f
  obtain ⟨a, h⟩ := hn f
  refine ⟨a, h, ?_⟩
  letI : CWStructure (ZeroSpace S) := cw S
  letI : PathConnectedSpace (ZeroSpace S) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_pathComponent (x := classifyingVertex (zeroPair S)))
  let left := a.onZeroComponent.comp (F R)
  let right := (F S).comp (maps f)
  change left.map.HomotopicRel right.map _
  apply homotopicExtensions (M R) (Y := ZeroSpace S) (y := zeroPoint S) hext left right
  · intro j
    rw [P202.Topology.induced_comp, MonoidHom.comp_apply, hπ, map_one]
  · have hleft : left.map.comp (M R).incl = a.onZeroComponent.map.comp (d R).map.map := by
      apply ContinuousMap.ext
      intro x
      exact congrArg a.onZeroComponent.map (DFunLike.congr_fun (hF R).1 x)
    have hright : right.map.comp (M R).incl = (d S).map.map.comp (classifyingRingMap f) := by
      apply ContinuousMap.ext
      intro x
      exact (congrArg (F S).map (DFunLike.congr_fun (hmaps f) x)).trans
        (DFunLike.congr_fun (hF S).1 (classifyingRingMap f x))
    rw [hleft, hright]
    exact h

open private bgPathConnected from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.GroupClassifyingSpace

/-- The actual plus-cell inclusion and the free-stage map determine a
homotopy equivalence natural up to based homotopy. -/
theorem stabilizationPlusComparison :
    StabilizationPlusComparisonSpec.stabilizationPlusComparison.{u} := by
  have hRing : RingPlusModelSpec.ringPlusModel.{u,u} := KTheoryFoundations.Plus.ringPlusModel
  have hext : PlusExtensionSpec.plusExtension.{u,u} := KTheoryFoundations.Plus.plusExtension
  refine assembleComparison hext KTheoryFoundations.Plus.ringNaturality ?_ zeroSpaceCW ?_
  · intro R _ M j
    letI := M.normal
    have hj : QuotientGroup.mk' (P R) j.val = 1 := (QuotientGroup.eq_one_iff _).2 j.property
    exact ((hRing.2 R M).2.1 j.val).trans (by rw [hj, map_one])
  · intro R _ _ M d hd
    letI : CWStructure (ZeroSpace R) := zeroSpaceCW R
    letI : PathConnectedSpace (ZeroSpace R) := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_pathComponent (x := classifyingVertex (zeroPair R)))
    letI : PathConnectedSpace (BG (G R)) := bgPathConnected (G R)
    have htrace := zeroComponentHasHomotopyTraces d
    letI : IsMulCommutative (Pi1 (ZeroSpace R) (zeroPoint R)) :=
      piOneCommutativeOfHomotopyTraces (zeroPoint R) htrace
    haveI : IsIso ((integralHomology 1).map (TopCat.ofHom d.map.map)) :=
      freeOrdinaryHomologyIso d hd 1
    obtain ⟨e, he⟩ := elementaryQuotientOnPiOne M d
      (abelianizationIsoOfHomology (X := BG (G R)) (Y := ZeroSpace R) d.map)
    exact extendEquivalence M d hext (hRing.2 R M).2.1 e he
      (plusInclusionHomologyIso M hRing) (freeOrdinaryHomologyIso d hd)
      (plusUniversalDeckTrivial hRing M)
      (universalDeckTrivialOfHomotopyTraces (Y := ZeroSpace R) (zeroPoint R) htrace)


/-- The compatible comparisons exist for the plus constructions and free-stage
maps of all unital rings. -/
theorem stabilizationPlusComparison_exists :
    StabilizationPlusComparisonSpec.stabilizationPlusComparisonExists.{u} := by
  let M (R : Type u) [Ring R] : PlusPair R := Classical.choice (plusPairExists R)
  obtain ⟨d, hd, hn⟩ := KTheoryFoundations.FreeStabilization.freeComparison.{u}
  exact ⟨M, d, hd, stabilizationPlusComparison M d hd @hn⟩

end KTheoryFoundations.Plus
