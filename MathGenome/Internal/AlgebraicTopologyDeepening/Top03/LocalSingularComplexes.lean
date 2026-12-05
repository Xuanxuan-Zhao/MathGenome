import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSingularComplexes
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.LocalSystems
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import Batteries.Tactic.OpenPrivate

/-! Proposition 2.3. -/

noncomputable section
open Classical
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial DirectSum
open Convexity
open P202Specs.SingularChains (Simplex simplexEquiv face degreeEmbedding)
open P202Specs.RelativeSingularChains (Pair inclusion)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.checkUnivs false
set_option linter.style.haveILetI false

namespace Top03.LocalSingular
universe u v w

open private domainContractible
  from MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSingularComplexes

abbrev straightPath : Top03Specs.LocalSingular.straightPathType := @Top03Specs.LocalSingular.straightPath
abbrev Index : Top03Specs.LocalSingular.IndexType.{u} := @Top03Specs.LocalSingular.Index.{u}
abbrev vertex : Top03Specs.LocalSingular.vertexType.{u} := @Top03Specs.LocalSingular.vertex.{u}
abbrev Fiber : Top03Specs.LocalSingular.FiberType.{u,v} := @Top03Specs.LocalSingular.Fiber.{u,v}
abbrev ChainTerm : Top03Specs.LocalSingular.ChainTermType.{u,v} := @Top03Specs.LocalSingular.ChainTerm.{u,v}
abbrev CochainTerm : Top03Specs.LocalSingular.CochainTermType.{u,v} := @Top03Specs.LocalSingular.CochainTerm.{u,v}
abbrev generator : Top03Specs.LocalSingular.generatorType.{u,v} := @Top03Specs.LocalSingular.generator.{u,v}
abbrev edge : Top03Specs.LocalSingular.edgeType.{u} := @Top03Specs.LocalSingular.edge.{u}
abbrev faceTransport : Top03Specs.LocalSingular.faceTransportType.{u,v} := @Top03Specs.LocalSingular.faceTransport.{u,v}
abbrev chainsNat : Top03Specs.LocalSingular.chainsNatType.{u,v} := @Top03Specs.LocalSingular.chainsNat.{u,v}
abbrev cochainsNat : Top03Specs.LocalSingular.cochainsNatType.{u,v} := @Top03Specs.LocalSingular.cochainsNat.{u,v}
abbrev chains : Top03Specs.LocalSingular.chainsType.{u,v} := @Top03Specs.LocalSingular.chains.{u,v}
abbrev cochains : Top03Specs.LocalSingular.cochainsType.{u,v} := @Top03Specs.LocalSingular.cochains.{u,v}
abbrev chainDegree : Top03Specs.LocalSingular.chainDegreeType.{u,v} := @Top03Specs.LocalSingular.chainDegree.{u,v}
abbrev cochainDegree : Top03Specs.LocalSingular.cochainDegreeType.{u,v} := @Top03Specs.LocalSingular.cochainDegree.{u,v}
abbrev pullback : Top03Specs.LocalSingular.pullbackType.{u,v} := @Top03Specs.LocalSingular.pullback.{u,v}
abbrev chainsPostcompose : Top03Specs.LocalSingular.chainsPostcomposeType.{u,v} := @Top03Specs.LocalSingular.chainsPostcompose.{u,v}
abbrev cochainsRestrict : Top03Specs.LocalSingular.cochainsRestrictType.{u,v} := @Top03Specs.LocalSingular.cochainsRestrict.{u,v}
abbrev chainsCoeff : Top03Specs.LocalSingular.chainsCoeffType.{u,v} := @Top03Specs.LocalSingular.chainsCoeff.{u,v}
abbrev cochainsCoeff : Top03Specs.LocalSingular.cochainsCoeffType.{u,v} := @Top03Specs.LocalSingular.cochainsCoeff.{u,v}
abbrev chainInclusion : Top03Specs.LocalSingular.chainInclusionType.{u,v} := @Top03Specs.LocalSingular.chainInclusion.{u,v}
abbrev cochainRestriction : Top03Specs.LocalSingular.cochainRestrictionType.{u,v} := @Top03Specs.LocalSingular.cochainRestriction.{u,v}
abbrev relativeChains : Top03Specs.LocalSingular.relativeChainsType.{u,v} := @Top03Specs.LocalSingular.relativeChains.{u,v}
abbrev relativeCochains : Top03Specs.LocalSingular.relativeCochainsType.{u,v} := @Top03Specs.LocalSingular.relativeCochains.{u,v}
abbrev chainProjection : Top03Specs.LocalSingular.chainProjectionType.{u,v} := @Top03Specs.LocalSingular.chainProjection.{u,v}
abbrev cochainInclusion : Top03Specs.LocalSingular.cochainInclusionType.{u,v} := @Top03Specs.LocalSingular.cochainInclusion.{u,v}
abbrev relativeChainsCoeff : Top03Specs.LocalSingular.relativeChainsCoeffType.{u,v} := @Top03Specs.LocalSingular.relativeChainsCoeff.{u,v}
abbrev relativeCochainsCoeff : Top03Specs.LocalSingular.relativeCochainsCoeffType.{u,v} := @Top03Specs.LocalSingular.relativeCochainsCoeff.{u,v}
abbrev relativeChainDegree : Top03Specs.LocalSingular.relativeChainDegreeType.{u,v} := @Top03Specs.LocalSingular.relativeChainDegree.{u,v}
abbrev homology : Top03Specs.LocalSingular.homologyType.{u,v} := @Top03Specs.LocalSingular.homology.{u,v}
abbrev cohomology : Top03Specs.LocalSingular.cohomologyType.{u,v} := @Top03Specs.LocalSingular.cohomology.{u,v}
abbrev relativeHomology : Top03Specs.LocalSingular.relativeHomologyType.{u,v} := @Top03Specs.LocalSingular.relativeHomology.{u,v}
abbrev relativeCohomology : Top03Specs.LocalSingular.relativeCohomologyType.{u,v} := @Top03Specs.LocalSingular.relativeCohomology.{u,v}

open Top03Specs.LocalSingular hiding straightPath Index vertex Fiber ChainTerm CochainTerm generator edge faceTransport chainsNat cochainsNat chains cochains chainDegree cochainDegree pullback chainsPostcompose cochainsRestrict chainsCoeff cochainsCoeff chainInclusion cochainRestriction relativeChains relativeCochains chainProjection cochainInclusion relativeChainsCoeff relativeCochainsCoeff relativeChainDegree homology cohomology relativeHomology relativeCohomology

theorem edge_comp : Top03Specs.LocalSingular.edgeCompositionType.{u} := by
  intro X n s i j k
  letI := domainContractible (op ⦋n⦌)
  let f := FundamentalGroupoid.map (simplexEquiv X n s)
  let p (a b : Fin (n + 1)) :
      FundamentalGroupoid.mk (StdSimplex.single a : Domain (op ⦋n⦌)) ⟶
        FundamentalGroupoid.mk (StdSimplex.single b : Domain (op ⦋n⦌)) :=
    FundamentalGroupoid.fromPath ⟦straightPath (n := op ⦋n⦌) (StdSimplex.single a) (StdSimplex.single b)⟧
  change f.map (p i j) ≫ f.map (p j k) = f.map (p i k)
  rw [← f.map_comp]
  exact congrArg f.map (Subsingleton.elim (α := Path.Homotopic.Quotient
    (StdSimplex.single i : Domain (op ⦋n⦌)) (StdSimplex.single k)) _ _)

private theorem transport_simplify {X : TopCat.{u}} (L : LocalSystem.{u,v} X)
    {n : SimplexCategoryᵒᵖ} (s : Index X n) (x y z : Domain n) (h : y = z) :
    HEq (LocalSystem.transport L ⟦(straightPath x y).map (realize s).continuous⟧)
      (LocalSystem.transport L ⟦(straightPath x z).map (realize s).continuous⟧) := by
  subst z
  rfl

theorem face_transport : Top03Specs.LocalSingular.faceTransportFormula.{u,v} := by
  intro X L n s
  let a := initial (op ⦋n + 1⦌)
  let b (i : Fin (n + 2)) := P202Specs.SingularChains.faceInclusion i (initial (op ⦋n⦌))
  have hb (i : Fin (n+2)) : b i = StdSimplex.single (i.succAbove 0) :=
    P202.SingularChains.faceInclusion_vertex i 0
  constructor
  · change HEq (LocalSystem.transport L ⟦(straightPath a (b 0)).map (realize s).continuous⟧)
      (LocalSystem.transport L ⟦(straightPath a (StdSimplex.single 1)).map (realize s).continuous⟧)
    exact transport_simplify L s a (b 0) _ (by rw [hb]; rfl)
  · intro i hi
    have h : b i = a := by
      rw [hb]
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp [a]
    refine HEq.trans (transport_simplify L s a (b i) a h) ?_
    letI := domainContractible (op ⦋n + 1⦌)
    have hp : (⟦straightPath a a⟧ : Path.Homotopic.Quotient a a) =
        Path.Homotopic.Quotient.refl a :=
      Subsingleton.elim (α := Path.Homotopic.Quotient a a) _ _
    change HEq (LocalSystem.transport L (Path.Homotopic.Quotient.map (⟦straightPath a a⟧ :
      Path.Homotopic.Quotient a a) (realize s))) _
    rw [hp]
    exact heq_of_eq (Top03.LocalSystem.transport_refl L (realize s a))

private theorem alternating_sum_apply {A B : ModuleCat.{w} ℤ} {m : ℕ}
    (f : Fin m → (A ⟶ B)) (a : A) :
    (∑ i : Fin m, (-1 : ℤ) ^ i.val • f i) a =
      ∑ i : Fin m, (-1 : ℤ) ^ i.val • f i a := by
  change (∑ i : Fin m, (-1 : ℤ) ^ i.val • f i : A ⟶ B).hom a = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply]
  rfl

theorem differential : Top03Specs.LocalSingular.differentialType.{u,v} := by
  intro X L n s a b
  constructor
  · unfold Top03Specs.LocalSingular.chains
    rw [HomologicalComplex.extend_d_eq (chainsNat L) (degreeEmbedding 0)
      (i := n + 1) (j := n) (Int.zero_add _) (Int.zero_add _)]
    simp only [ModuleCat.comp_apply]
    change (chainDegree L n).hom ((chainDegree L n).inv
      ((chainsNat L).d (n+1) n ((chainDegree L (n+1)).hom
        ((chainDegree L (n+1)).inv (generator L s a))))) = _
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
    rw [show (chainsNat L).d (n+1) n = _ from
      AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq (simplicialChains L) n]
    change (∑ i : Fin (n+2), (-1 : ℤ) ^ i.val •
      (ModuleCat.ofHom (chainOperator L (SimplexCategory.δ i).op))) (generator L s a) = _
    rw [alternating_sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    change chainOperator L (SimplexCategory.δ i).op (generator L s a) = _
    rw [chainOperator_generator]
    rfl
  · have hd : (cochains L).d (n : ℤ) ((n+1 : ℕ) : ℤ) =
        (cochainDegree L n).hom ≫ (cochainsNat L).d n (n+1) ≫
          (cochainDegree L (n+1)).inv :=
      HomologicalComplex.extend_d_eq (cochainsNat L) cochainEmbedding
        (i := n) (j := n + 1) (i' := (n : ℤ)) (j' := ((n+1 : ℕ) : ℤ)) rfl rfl
    rw [hd]
    simp only [ModuleCat.comp_apply]
    change ((cochainDegree L (n+1)).hom ((cochainDegree L (n+1)).inv
      ((cochainsNat L).d n (n+1) ((cochainDegree L n).hom ((cochainDegree L n).inv b))))) s = _
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
    have hd : (cochainsNat L).d n (n+1) =
        AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicialCochains L) n :=
      CochainComplex.of_d (fun i ↦ (cosimplicialCochains L).obj ⦋i⦌)
        (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicialCochains L)) n
    rw [hd]
    change ((∑ i : Fin (n+2), (-1 : ℤ) ^ i.val •
      ModuleCat.ofHom (cochainOperator L (SimplexCategory.δ i).op)) b) s = _
    rw [alternating_sum_apply]
    simp only [Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    change cochainOperator L (SimplexCategory.δ i).op b s = _
    rw [cochainOperator_apply]
    change L.map (inv (simplexArrow (SimplexCategory.δ i).op s)) (b (face i s)) =
      L.map (Groupoid.inv (simplexArrow (SimplexCategory.δ i).op s)) (b (face i s))
    rw [Groupoid.inv_eq_inv]

theorem zero_terms : Top03Specs.LocalSingular.zeroTermsType.{u,v} := by
  intro X L
  constructor
  · intro n
    apply HomologicalComplex.extend_d_from_eq_zero (chainsNat L) (degreeEmbedding 0) 0 n 0 rfl
    simp [ComplexShape.down_Rel]
  · intro n hn
    constructor
    · apply HomologicalComplex.isZero_extend_X
      intro i h
      change (0 : ℤ) + i = n at h
      omega
    · apply HomologicalComplex.isZero_extend_X
      intro i h
      change (i : ℤ) = n at h
      omega

private theorem chainsPostcompose_term_injective {X Y : TopCat.{u}} (f : X ⟶ Y)
    (L : LocalSystem.{u,v} Y) (i : SimplexCategoryᵒᵖ)
    (hf : Function.Injective (postcompose (i := i) f)) :
    Function.Injective (chainsPostcomposeTerm f L i) := by
  let p : Index X i → Index Y i := postcompose f
  let r : ChainTerm L i →ₗ[ℤ] ChainTerm (pullback f L) i :=
    { toFun := DFinsupp.comapDomain p hf
      map_add' := DFinsupp.comapDomain_add p hf
      map_smul' := fun c z ↦ DFinsupp.comapDomain_smul p hf c z }
  have h : r.comp (chainsPostcomposeTerm f L i) = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro s
    ext a : 1
    change r (chainsPostcomposeTerm f L i (generator (pullback f L) s a)) =
      generator (pullback f L) s a
    rw [chainsPostcomposeTerm_generator]
    exact DFinsupp.comapDomain_single (β := fun t : Index Y i ↦ Fiber L t) p hf s a
  apply Function.LeftInverse.injective (g := r)
  intro z
  exact congrArg (fun g : ChainTerm (pullback f L) i →ₗ[ℤ] ChainTerm (pullback f L) i ↦ g z) h

theorem chain_inclusion_mono : Top03Specs.LocalSingular.chainInclusionMono.{u,v} := by
  intro P L q
  by_cases hq : 0 ≤ q
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    let f := (AlgebraicTopology.alternatingFaceMapComplex _).map
      (simplicialPostcompose P.inclusion L)
    change Mono ((extendMap f (degreeEmbedding 0)).f (n : ℤ))
    rw [extendMap_f _ _ (i := n) (i' := (n : ℤ)) (Int.zero_add _)]
    haveI : Mono (f.f n) :=
      (ModuleCat.mono_iff_injective _).mpr (chainsPostcompose_term_injective P.inclusion L
        (op ⦋n⦌) (P202.RelativeSingularChains.simplex_injective P n))
    infer_instance
  · exact ((zero_terms P.sub (subspaceSystem P L)).2 q (by omega)).1.mono _

private theorem cochain_restriction_degree (P : Pair.{u}) (L : LocalSystem.{u,v} P.space)
    (n : ℕ) (a : CochainTerm L (op ⦋n⦌)) :
    (cochainDegree (subspaceSystem P L) n).hom
        ((cochainRestriction P L).f (n : ℤ) ((cochainDegree L n).inv a)) =
      cochainsRestrictTerm P.inclusion L (op ⦋n⦌) a := by
  let f := (AlgebraicTopology.alternatingCofaceMapComplex _).map
    (cosimplicialRestrict P.inclusion L)
  have hf : (cochainRestriction P L).f (n : ℤ) =
      (cochainDegree L n).hom ≫ f.f n ≫ (cochainDegree (subspaceSystem P L) n).inv :=
    extendMap_f f cochainEmbedding (i := n) (i' := (n : ℤ)) rfl
  rw [hf]
  change (cochainDegree (subspaceSystem P L) n).hom ((cochainDegree (subspaceSystem P L) n).inv
    (f.f n ((cochainDegree L n).hom ((cochainDegree L n).inv a)))) = _
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  rfl

theorem relative_cochains_vanishing : Top03Specs.LocalSingular.vanishingType.{u,v} := by
  intro P L n a
  let restr := cochainRestriction P L
  let e := HomologicalComplex.eval (ModuleCat.{max u v} ℤ) (ComplexShape.up ℤ) (n : ℤ)
  let k : (relativeCochains P L).X (n : ℤ) ≅
      @ModuleCat.of ℤ _ (restr.f (n : ℤ)).hom.ker _ (restr.f (n : ℤ)).hom.ker.module :=
    PreservesKernel.iso e restr ≪≫ ModuleCat.kernelIsoKer (restr.f (n : ℤ))
  have hk : k.hom ≫ @ModuleCat.ofHom ℤ _ _ _ _ (restr.f (n : ℤ)).hom.ker.module _ _
      (restr.f (n : ℤ)).hom.ker.subtype =
      (cochainInclusion P L).f (n : ℤ) := by
    change ((PreservesKernel.iso e restr).hom ≫ (ModuleCat.kernelIsoKer (restr.f (n : ℤ))).hom) ≫ _ = _
    rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι restr e
  have mem : IsVanishing P L n a ↔ restr.f (n : ℤ) ((cochainDegree L n).inv a) = 0 := by
    rw [← (cochainDegree (subspaceSystem P L) n).toLinearEquiv.injective.eq_iff]
    simp only [map_zero]
    change IsVanishing P L n a ↔ (cochainDegree (subspaceSystem P L) n).hom
      ((cochainRestriction P L).f (n : ℤ) ((cochainDegree L n).inv a)) = 0
    rw [cochain_restriction_degree]
    constructor
    · intro ha
      funext t
      exact ha _ ((P202.RelativeSingularChains.simplex_image P n _).mp ⟨t, rfl⟩)
    · intro ha s hs
      obtain ⟨t, rfl⟩ := (P202.RelativeSingularChains.simplex_image P n s).mpr hs
      exact congrFun ha t
  rw [mem]
  constructor
  · rintro ⟨b, hb⟩
    rw [← hb, Iso.hom_inv_id_apply, ← hk, ModuleCat.comp_apply]
    exact (k.hom b).property
  · intro ha
    let c : (restr.f (n : ℤ)).hom.ker := ⟨(cochainDegree L n).inv a, ha⟩
    refine ⟨k.inv c, ?_⟩
    rw [← hk]
    change (cochainDegree L n).hom (↑(k.hom (k.inv c)) : (cochains L).X (n : ℤ)) = a
    have h : k.hom (k.inv c) = c := Iso.inv_hom_id_apply k c
    rw [h]
    exact Iso.inv_hom_id_apply (cochainDegree L n) a

section Constant
open P202Specs.SingularChains (Chains complex chainFunctor chainMap ordinaryComplex ordinaryFunctor
  ordinaryNonnegativeIso)
open P202Specs.CohomologyPairs (ordinaryCochains ordinaryCochainsEquiv restriction relativeToAbsolute
  quotientCochainsEquiv dualComplexFunctor)

private def constantSimplicialIso (X : TopCat.{u}) :
    simplicialChains (LocalSystem.constant X) ≅ P202Specs.SingularChains.simplicialChains ℤ ℤ X :=
  NatIso.ofComponents (fun i ↦ (finsuppLEquivDirectSum ℤ ℤ (Index X i)).symm.toModuleIso)
    (by
      intro i j g
      apply ModuleCat.hom_ext
      apply DirectSum.linearMap_ext
      intro s
      apply LinearMap.ext
      intro a
      change (finsuppLEquivDirectSum ℤ ℤ (Index X j)).symm
        (chainOperator (LocalSystem.constant X) g (generator (LocalSystem.constant X) s a)) =
        Finsupp.lmapDomain ℤ ℤ (precompose g)
          ((finsuppLEquivDirectSum ℤ ℤ (Index X i)).symm (generator (LocalSystem.constant X) s a))
      rw [chainOperator_generator]
      change (finsuppLEquivDirectSum ℤ ℤ (Index X j)).symm
        (DirectSum.lof ℤ (Index X j) (fun _ ↦ ℤ) (precompose g s) a) =
        Finsupp.lmapDomain ℤ ℤ (precompose g)
          ((finsuppLEquivDirectSum ℤ ℤ (Index X i)).symm
            (DirectSum.lof ℤ (Index X i) (fun _ ↦ ℤ) s a))
      simp)

private def constantChainNatIso (X : TopCat.{u}) :
    chainsNat (LocalSystem.constant X) ≅ complex ℤ ℤ X :=
  (AlgebraicTopology.alternatingFaceMapComplex _).mapIso (constantSimplicialIso X)

/-- On a generator this keeps its simplex and its integer coefficient. -/
def constantChainIso (X : TopCat.{u}) :
    chains (LocalSystem.constant X) ≅ ordinaryComplex ℤ ℤ X :=
  ((degreeEmbedding 0).extendFunctor _).mapIso (constantChainNatIso X)

theorem constant_chain_generator (X : TopCat.{u}) (n : ℕ) (s : Simplex X n) (a : ℤ) :
    (ordinaryNonnegativeIso ℤ ℤ X n).hom ((constantChainIso X).hom.f (n : ℤ)
      ((chainDegree (LocalSystem.constant X) n).inv (generator (LocalSystem.constant X) s a))) =
      Finsupp.single s a := by
  have h : (constantChainIso X).hom.f (n : ℤ) =
      (chainDegree (LocalSystem.constant X) n).hom ≫ (constantChainNatIso X).hom.f n ≫
        (ordinaryNonnegativeIso ℤ ℤ X n).inv :=
    extendMap_f (constantChainNatIso X).hom (degreeEmbedding 0)
      (i := n) (i' := (n : ℤ)) (Int.zero_add _)
  rw [h]
  change (ordinaryNonnegativeIso ℤ ℤ X n).hom ((ordinaryNonnegativeIso ℤ ℤ X n).inv
    ((constantChainNatIso X).hom.f n ((chainDegree (LocalSystem.constant X) n).hom
      ((chainDegree (LocalSystem.constant X) n).inv (generator (LocalSystem.constant X) s a))))) = _
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact finsuppLEquivDirectSum_symm_lof ℤ ℤ _ s a

private theorem constant_chain_square_nat {X Y : TopCat.{u}} (f : X ⟶ Y) :
    simplicialPostcompose f (LocalSystem.constant Y) ≫ (constantSimplicialIso Y).hom =
      (constantSimplicialIso X).hom ≫
        ((SimplicialObject.whiskering _ _).obj
          (P202Specs.SingularChains.finsuppFunctor ℤ ℤ)).map (TopCat.toSSet.map f) := by
  apply NatTrans.ext
  funext i
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro s
  apply LinearMap.ext
  intro a
  change (finsuppLEquivDirectSum ℤ ℤ (Index Y i)).symm
    (chainsPostcomposeTerm f (LocalSystem.constant Y) i
      (generator (pullback f (LocalSystem.constant Y)) s a)) =
    Finsupp.lmapDomain ℤ ℤ (postcompose f)
      ((finsuppLEquivDirectSum ℤ ℤ (Index X i)).symm (generator (LocalSystem.constant X) s a))
  rw [chainsPostcomposeTerm_generator]
  change (finsuppLEquivDirectSum ℤ ℤ (Index Y i)).symm
    (DirectSum.lof ℤ (Index Y i) (fun _ ↦ ℤ) (postcompose f s) a) =
    Finsupp.lmapDomain ℤ ℤ (postcompose f)
      ((finsuppLEquivDirectSum ℤ ℤ (Index X i)).symm (DirectSum.lof ℤ (Index X i) (fun _ ↦ ℤ) s a))
  simp

theorem constant_chain_natural {X Y : TopCat.{u}} (f : X ⟶ Y) :
    chainsPostcompose f (LocalSystem.constant Y) ≫ (constantChainIso Y).hom =
      (constantChainIso X).hom ≫ (ordinaryFunctor ℤ ℤ).map f := by
  let F := AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} ℤ) ⋙
    (degreeEmbedding 0).extendFunctor _
  change F.map (simplicialPostcompose f (LocalSystem.constant Y)) ≫ F.map (constantSimplicialIso Y).hom =
    F.map (constantSimplicialIso X).hom ≫ F.map _
  rw [← F.map_comp, ← F.map_comp, constant_chain_square_nat]

def constantRelativeChainIso (P : Pair.{u}) :
    relativeChains P (LocalSystem.constant P.space) ≅
      P202Specs.RelativeSingularChains.ordinary ℤ ℤ P :=
  cokernel.mapIso _ _ (constantChainIso P.sub) (constantChainIso P.space)
    (constant_chain_natural P.inclusion)


private def constantCochainTerm (X : TopCat.{u}) (n : ℕ) :
    CochainTerm (LocalSystem.constant X) (op ⦋n⦌) ≃ₗ[ℤ] (Chains ℤ X n →ₗ[ℤ] ℤ) :=
  Finsupp.llift ℤ ℤ ℤ (Simplex X n)

private theorem constant_cochain_eval_single (X : TopCat.{u}) (n : ℕ)
    (a : CochainTerm (LocalSystem.constant X) (op ⦋n⦌)) (s : Simplex X n) (r : ℤ) :
    constantCochainTerm X n a (Finsupp.single s r) = r • a s := by
  simp [constantCochainTerm, Finsupp.llift, Finsupp.lift_apply]

private def constantCochainDegree (X : TopCat.{u}) (q : ℤ) :
    (cochains (LocalSystem.constant X)).X q ≅ (ordinaryCochains ℤ ℤ X).X q :=
  match q with
  | .ofNat n => cochainDegree (LocalSystem.constant X) n ≪≫
      (constantCochainTerm X n).toModuleIso ≪≫ (ordinaryCochainsEquiv ℤ ℤ X n).symm.toModuleIso
  | .negSucc n => IsZero.iso ((zero_terms X (LocalSystem.constant X)).2 _ (by omega)).2
      ((P202.CohomologyPairs.negative ℤ ℤ).1 X _ (by omega)).1

private theorem constant_cochain_degree_eval (X : TopCat.{u}) (n : ℕ)
    (b : (cochains (LocalSystem.constant X)).X (n : ℤ)) (s : Simplex X n) (r : ℤ) :
    ordinaryCochainsEquiv ℤ ℤ X n ((constantCochainDegree X (n : ℤ)).hom b)
      (Finsupp.single s r) = r • (cochainDegree (LocalSystem.constant X) n).hom b s := by
  change ordinaryCochainsEquiv ℤ ℤ X n ((ordinaryCochainsEquiv ℤ ℤ X n).symm
    (constantCochainTerm X n ((cochainDegree (LocalSystem.constant X) n).hom b)))
    (Finsupp.single s r) = _
  rw [LinearEquiv.apply_symm_apply, constant_cochain_eval_single]

/-- The full dual is obtained by extending values on simplex generators linearly. -/
def constantCochainIso (X : TopCat.{u}) :
    cochains (LocalSystem.constant X) ≅ ordinaryCochains ℤ ℤ X :=
  Hom.isoOfComponents (constantCochainDegree X) (by
    intro i j hij
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have hj : j = ((n + 1 : ℕ) : ℤ) := by
        change (n : ℤ) + 1 = j at hij
        omega
      clear hij
      subst j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro b
      obtain ⟨a, rfl⟩ := (cochainDegree (LocalSystem.constant X) n).symm.toLinearEquiv.surjective b
      apply (ordinaryCochainsEquiv ℤ ℤ X (n+1)).injective
      apply Finsupp.lhom_ext
      intro s r
      change ordinaryCochainsEquiv ℤ ℤ X (n+1) ((ordinaryCochains ℤ ℤ X).d (n : ℤ)
        ((n+1 : ℕ) : ℤ) ((ordinaryCochainsEquiv ℤ ℤ X n).symm (constantCochainTerm X n
          ((cochainDegree (LocalSystem.constant X) n).hom
            ((cochainDegree (LocalSystem.constant X) n).inv a)))))
          (Finsupp.single s r) =
        ordinaryCochainsEquiv ℤ ℤ X (n+1) ((constantCochainDegree X _).hom
          ((cochains (LocalSystem.constant X)).d (n : ℤ) ((n+1 : ℕ) : ℤ)
            ((cochainDegree (LocalSystem.constant X) n).inv a))) (Finsupp.single s r)
      rw [Iso.inv_hom_id_apply, P202.CohomologyPairs.natural_coboundary ℤ ℤ X n, P202.SingularChains.boundary_single,
        map_sum, constant_cochain_degree_eval, (differential X (LocalSystem.constant X) n s 0 a).2,
        Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_zsmul, constant_cochain_eval_single]
      change (-1 : ℤ) ^ k.val • (r • a (face k s)) =
        r • ((-1 : ℤ) ^ k.val • a (face k s))
      exact smul_comm _ _ _
    · exact ((zero_terms X (LocalSystem.constant X)).2 i (by omega)).2.eq_of_src _ _)

private theorem native_restrict_eval (P : Pair.{u}) (n : ℕ)
    (b : (ordinaryCochains ℤ ℤ P.space).X (n : ℤ)) (s : Simplex P.sub n) (r : ℤ) :
    ordinaryCochainsEquiv ℤ ℤ P.sub n ((restriction ℤ ℤ P).f (n : ℤ) b) (Finsupp.single s r) =
      ordinaryCochainsEquiv ℤ ℤ P.space n b (Finsupp.single (postcompose P.inclusion s) r) := by
  change (ordinaryComplex ℤ ℤ P.space).X (n : ℤ) →ₗ[ℤ] ℤ at b
  change b ((inclusion (ordinaryFunctor ℤ ℤ) P).f (n : ℤ)
    ((ordinaryNonnegativeIso ℤ ℤ P.sub n).inv (Finsupp.single s r))) =
    b ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv (Finsupp.single (postcompose P.inclusion s) r))
  apply congrArg b
  apply (ordinaryNonnegativeIso ℤ ℤ P.space n).toLinearEquiv.injective
  change (ordinaryNonnegativeIso ℤ ℤ P.space n).hom
    ((inclusion (ordinaryFunctor ℤ ℤ) P).f (n : ℤ)
      ((ordinaryNonnegativeIso ℤ ℤ P.sub n).inv (Finsupp.single s r))) =
    (ordinaryNonnegativeIso ℤ ℤ P.space n).hom
      ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv (Finsupp.single (postcompose P.inclusion s) r))
  have h := congrArg (fun f : (ordinaryComplex ℤ ℤ P.sub).X (n : ℤ) ⟶ (complex ℤ ℤ P.space).X n ↦
    f ((ordinaryNonnegativeIso ℤ ℤ P.sub n).inv (Finsupp.single s r)))
    (P202Specs.RelativeSingularChains.ordinary_inclusion_degree ℤ ℤ P n)
  exact h.trans (by
    change (chainMap ℤ ℤ P.inclusion).f n
      ((ordinaryNonnegativeIso ℤ ℤ P.sub n).hom
        ((ordinaryNonnegativeIso ℤ ℤ P.sub n).inv (Finsupp.single s r))) = _
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
    exact P202.SingularChains.chainMap_single ℤ ℤ P.inclusion n s r)

theorem constant_cochain_restriction (P : Pair.{u}) :
    (constantCochainIso P.space).hom ≫ restriction ℤ ℤ P =
      cochainRestriction P (LocalSystem.constant P.space) ≫ (constantCochainIso P.sub).hom := by
  apply HomologicalComplex.Hom.ext
  funext q
  by_cases hq : 0 ≤ q
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    obtain ⟨a, rfl⟩ :=
      (cochainDegree (LocalSystem.constant P.space) n).symm.toLinearEquiv.surjective b
    apply (ordinaryCochainsEquiv ℤ ℤ P.sub n).injective
    apply Finsupp.lhom_ext
    intro s r
    change ordinaryCochainsEquiv ℤ ℤ P.sub n ((restriction ℤ ℤ P).f (n : ℤ)
      ((constantCochainDegree P.space (n : ℤ)).hom
        ((cochainDegree (LocalSystem.constant P.space) n).inv a))) (Finsupp.single s r) =
      ordinaryCochainsEquiv ℤ ℤ P.sub n ((constantCochainDegree P.sub (n : ℤ)).hom
        ((cochainRestriction P (LocalSystem.constant P.space)).f (n : ℤ)
          ((cochainDegree (LocalSystem.constant P.space) n).inv a))) (Finsupp.single s r)
    rw [native_restrict_eval, constant_cochain_degree_eval, constant_cochain_degree_eval,
      Iso.inv_hom_id_apply]
    exact congrArg (fun z : CochainTerm (LocalSystem.constant P.sub) (op ⦋n⦌) ↦ r • z s)
      (cochain_restriction_degree P (LocalSystem.constant P.space) n a).symm
  · exact ((zero_terms P.space (LocalSystem.constant P.space)).2 q (by omega)).2.eq_of_src _ _

private def nativeRelativeKernelIso (P : Pair.{u}) :
    kernel (restriction ℤ ℤ P) ≅ P202Specs.CohomologyPairs.relativeCochains ℤ ℤ P :=
  (limit.isoLimitCone ⟨_, (shortExact_of_degreewise_shortExact _
    (P202.CohomologyPairs.short_exact ℤ ℤ P)).fIsKernel⟩)

private theorem nativeRelativeKernelIso_comm (P : Pair.{u}) :
    (nativeRelativeKernelIso P).hom ≫ relativeToAbsolute ℤ ℤ P =
      kernel.ι (restriction ℤ ℤ P) := by
  exact limit.isoLimitCone_hom_π _ WalkingParallelPair.zero

def constantRelativeCochainIso (P : Pair.{u}) :
    relativeCochains P (LocalSystem.constant P.space) ≅
      P202Specs.CohomologyPairs.relativeCochains ℤ ℤ P :=
  kernel.mapIso _ _ (constantCochainIso P.space) (constantCochainIso P.sub)
    (constant_cochain_restriction P).symm ≪≫ nativeRelativeKernelIso P

private theorem constant_relative_cochain_comm (P : Pair.{u}) :
    (constantRelativeCochainIso P).hom ≫ relativeToAbsolute ℤ ℤ P =
      cochainInclusion P (LocalSystem.constant P.space) ≫ (constantCochainIso P.space).hom := by
  change (kernel.mapIso _ _ _ _ (constant_cochain_restriction P).symm).hom ≫
    (nativeRelativeKernelIso P).hom ≫ relativeToAbsolute ℤ ℤ P = _
  rw [nativeRelativeKernelIso_comm]
  exact kernel.lift_ι _ _ _

theorem constant_comparison : Top03Specs.LocalSingular.ConstantComparison.statement.{u} := by
  refine ⟨constantChainIso, constantCochainIso, constantRelativeChainIso,
    constantRelativeCochainIso, constant_chain_generator, ?_, ?_, ?_⟩
  · intro X n a s
    change ordinaryCochainsEquiv ℤ ℤ X n ((constantCochainDegree X (n : ℤ)).hom
      ((cochainDegree (LocalSystem.constant X) n).inv a)) (Finsupp.single s 1) = a s
    rw [constant_cochain_degree_eval, Iso.inv_hom_id_apply, one_smul]
  · intro P n b s
    change quotientCochainsEquiv ℤ ℤ P n ((constantRelativeCochainIso P).hom.f (n : ℤ) b)
      (Submodule.Quotient.mk (Finsupp.single s 1)) = _
    rw [P202.CohomologyPairs.quotient_identification ℤ ℤ P n]
    have h := congrArg (fun f : relativeCochains P (LocalSystem.constant P.space) ⟶
      ordinaryCochains ℤ ℤ P.space ↦ f.f (n : ℤ) b) (constant_relative_cochain_comm P)
    change (relativeToAbsolute ℤ ℤ P).f (n : ℤ) ((constantRelativeCochainIso P).hom.f (n : ℤ) b) =
      (constantCochainDegree P.space (n : ℤ)).hom
        ((cochainInclusion P (LocalSystem.constant P.space)).f (n : ℤ) b) at h
    rw [h, constant_cochain_degree_eval, one_smul]
  · intro P
    refine ⟨constant_chain_natural P.inclusion, ?_, constant_cochain_restriction P,
      constant_relative_cochain_comm P⟩
    simp [constantRelativeChainIso]

end Constant

end Top03.LocalSingular
