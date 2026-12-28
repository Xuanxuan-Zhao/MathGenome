import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.EZ
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.EilenbergZilber
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.RelativeCupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.AlexanderWhitney P202Specs.ShuffleModel P202Specs.EilenbergZilber
open P202Specs.RelativeCupProduct P202.RelativeCupProduct
open P202Specs.PrismHomotopy P202.PrismHomotopy
namespace JointTopology.EZ
open EZSpec
universe u w
variable (R : Type u) [CommRing R]

theorem naturalComparison : EZSpec.naturalComparison_type.{u,w} :=
  P202.EilenbergZilber.naturalComparison
theorem naturalHomotopies : EZSpec.naturalHomotopies_type.{u,w} :=
  P202.EilenbergZilber.naturalHomotopies
theorem equivalence : EZSpec.equivalence_type.{u,w} :=
  P202.EilenbergZilber.equivalence
theorem relativeCompatibility : EZSpec.relativeCompatibility_type.{u,w} :=
  P202.EilenbergZilber.relativeCompatibility

theorem tensorSign : tensorSign_type.{u,w} := by
  intro R _ X Y n z i
  simp only [tensorComplex, ChainComplex.of_d]
  rfl

private lemma range_factor {X Y Z : TopCat.{w}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (a : X ⟶ Y) (ha : a ≫ g = f) (n : ℕ) :
    ((chainMap R R f).f n).hom.range ≤ ((chainMap R R g).f n).hom.range := by
  rw [← ha, P202.SingularChains.chainMap_comp, comp_f, ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range _ _

theorem productRange : productRange_type.{u,w} := by
  intro R _ X Y A B n
  refine (sumInclusion_post_range R (sides X Y A B) n).trans ?_
  unfold sumChains productPair
  congr 1
  · apply le_antisymm
    · exact range_factor R (sides X Y A B).leftPair.inclusion (productMap (subspaceInclusion X A) (𝟙 Y)) (TopCat.ofHom ⟨fun z => (⟨z.val.1,z.property⟩,z.val.2),
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)⟩) rfl n
    · exact range_factor R (productMap (subspaceInclusion X A) (𝟙 Y)) (sides X Y A B).leftPair.inclusion (TopCat.ofHom ⟨fun z => ⟨(z.1.val,z.2),z.1.property⟩,
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩) rfl n
  · apply le_antisymm
    · exact range_factor R (sides X Y A B).rightPair.inclusion (productMap (𝟙 X) (subspaceInclusion Y B)) (TopCat.ofHom ⟨fun z => (z.val.1,⟨z.val.2,z.property⟩),
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩) rfl n
    · exact range_factor R (productMap (𝟙 X) (subspaceInclusion Y B)) (sides X Y A B).rightPair.inclusion (TopCat.ofHom ⟨fun z => ⟨(z.1,z.2.val),z.2.property⟩,
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩) rfl n

section Descent
variable {R} {ι : Type*} {c : ComplexShape ι}
  {A B C D : HomologicalComplex (ModuleCat.{w} R) c}
  (a : A ⟶ C) (b : B ⟶ D)

private def descend (f : C ⟶ D)
    (hf : ∀ i, (a.f i).hom.range.map (f.f i).hom ≤ (b.f i).hom.range) :
    cokernel a ⟶ cokernel b :=
  cokernel.desc a (f ≫ cokernel.π b) (by
    rw [← Category.assoc]
    apply range_cokernel_condition
    intro i
    rw [comp_f, ModuleCat.hom_comp, LinearMap.range_comp]
    exact hf i)

private lemma projection_descend (f : C ⟶ D) (hf) :
    cokernel.π a ≫ descend a b f hf = f ≫ cokernel.π b := cokernel.π_desc _ _ _

/-- A homotopy descends as soon as its components preserve the images.
No lift to homotopies between the presenting domains is necessary. -/
private def descendHomotopy {f g : C ⟶ C} (h : Homotopy f g)
    (hh : ∀ i j, (a.f i).hom.range.map (h.hom i j).hom ≤ (a.f j).hom.range)
    (F G : cokernel a ⟶ cokernel a)
    (hF : cokernel.π a ≫ F = f ≫ cokernel.π a)
    (hG : cokernel.π a ≫ G = g ≫ cokernel.π a) : Homotopy F G := by
  let p := cokernel.π a
  have hz (i j) : a.f i ≫ h.hom i j ≫ p.f j = 0 := by
    ext x
    obtain ⟨y, hy⟩ := hh i j ⟨_, ⟨x, rfl⟩, rfl⟩
    change p.f j (h.hom i j (a.f i x)) = 0
    rw [← hy]
    exact congrArg (fun k => k.f j y) (cokernel.condition a)
  let k := fun i j => (PreservesCokernel.iso (HomologicalComplex.eval (ModuleCat R) c i) a).hom ≫
    cokernel.desc (a.f i) (h.hom i j ≫ p.f j) (hz i j)
  have hk (i j) : p.f i ≫ k i j = h.hom i j ≫ p.f j := by
    dsimp only [k]
    rw [← Category.assoc]
    change ((HomologicalComplex.eval _ c i).map (cokernel.π a) ≫
      (PreservesCokernel.iso _ _).hom) ≫ _ = _
    rw [PreservesCokernel.π_iso_hom]
    exact cokernel.π_desc _ _ _
  refine ⟨k, ?_, ?_⟩
  · intro i j hij
    apply (cancel_epi (p.f i)).mp
    rw [hk, h.zero i j hij, zero_comp, comp_zero]
  · intro i
    apply (cancel_epi (p.f i)).mp
    have hf : p.f i ≫ F.f i = f.f i ≫ p.f i := congrArg (fun m => m.f i) hF
    have hg : p.f i ≫ G.f i = g.f i ≫ p.f i := congrArg (fun m => m.f i) hG
    rw [hf, Preadditive.comp_add, Preadditive.comp_add, hg, ← dNext_comp_left, ← prevD_comp_left]
    simp_rw [hk]
    rw [dNext_comp_right, prevD_comp_right, ← Preadditive.add_comp, ← Preadditive.add_comp, ← h.comm]
end Descent


/-- In the opposite category the ordinary complexes become bounded below
cochain complexes of injectives. Transport both homotopies back. -/
private theorem upgrade {C D : ChainComplex (ModuleCat.{w} R) ℤ}
    [∀ n, Projective (C.X n)] [∀ n, Projective (D.X n)]
    (hC : ∀ n : ℤ, n < 0 → IsZero (C.X n))
    (hD : ∀ n : ℤ, n < 0 → IsZero (D.X n))
    (f : C ⟶ D) [QuasiIso f] : ∃ e : HomotopyEquiv C D, e.hom = f := by
  have hc : CochainComplex.IsStrictlyGE C.op 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => (hC n hn).op
  have hd : CochainComplex.IsStrictlyGE D.op 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => (hD n hn).op
  have (n : ℤ) : Injective (C.op.X n) := inferInstanceAs (Injective (op (C.X n)))
  have (n : ℤ) : Injective (D.op.X n) := inferInstanceAs (Injective (op (D.X n)))
  have := CochainComplex.isKInjective_of_injective C.op 0
  have := CochainComplex.isKInjective_of_injective D.op 0
  let fo : D.op ⟶ C.op := (opFunctor (ModuleCat.{w} R) (.down ℤ)).map f.op
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff fo).mp inferInstance
  exact ⟨⟨(unopFunctor _ (.up ℤ)).map e.hom.op, (unopFunctor _ (.up ℤ)).map e.inv.op,
    e.homotopyInvHomId.unop, e.homotopyHomInvId.unop⟩,
    congrArg (fun m => (unopFunctor _ (.up ℤ)).map m.op) he⟩

private theorem compares_of_quasi (P : TwoSubspaces.{w}) [QuasiIso (sumToUnion R P)] :
    Compares R P := by
  let (n : ℤ) := ordinary_relative_projective R P.unionPair n
  exact upgrade R (sumQuotient_negative R P)
    (fun n hn => (P202.RelativeSingularChains.ordinary_negative R R P.unionPair n hn).1)
    (sumToUnion R P)

theorem openComparison : openComparison_type.{u,w} := by
  intro R _ P h
  have := sumToUnion_quasiIso R P h
  exact compares_of_quasi R P

theorem excisiveComparison : excisiveComparison_type.{u,w} := by
  rintro R _ P ⟨K,i,hi,hq,hr⟩
  let j := i ≫ inclusion (ordinaryFunctor R R) P.unionPair
  let S := ShortComplex.mk j (sumProjection R P)
    (range_cokernel_condition R j (sumInclusion R P) (fun n => (hr n).le))
  have hs : S.ShortExact := shortExact_of_equal_range R j (sumInclusion R P) hr
  have ht : (sequence (ordinaryFunctor R R) P.unionPair).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _,
      mono_f := inferInstanceAs (Mono (inclusion (ordinaryFunctor R R) P.unionPair)),
      epi_g := inferInstance }
  let m : S ⟶ sequence (ordinaryFunctor R R) P.unionPair :=
    ShortComplex.Hom.mk i (𝟙 _) (sumToUnion R P)
      (Category.comp_id j).symm (cokernel.π_desc _ _ _).symm
  have : QuasiIso (sumToUnion R P) := HomologySequence.quasiIso_τ₃ m hs ht hq
    (inferInstanceAs (QuasiIso (𝟙 _)))
  exact compares_of_quasi R P
theorem relativeEquivalence : relativeEquivalence_type.{u,w} := by
  intro R _ X Y A B
  obtain ⟨h,k,_⟩ := naturalHomotopies.{u,w} R
  let a := biprod.desc
    (chainMap R R (productMap (subspaceInclusion X A) (𝟙 Y)))
    (chainMap R R (productMap (𝟙 X) (subspaceInclusion Y B)))
  let b := biprod.desc
    (P202.AlexanderWhitney.tensorChainMap R (subspaceInclusion X A) (𝟙 Y))
    (P202.AlexanderWhitney.tensorChainMap R (𝟙 X) (subspaceInclusion Y B))
  have ha (i : ℕ) : (a.f i).hom.range = productPair R X Y A B i :=
    range_biprod_desc_f R _ _ i
  have hb (i : ℕ) : (b.f i).hom.range = tensorPair R X Y A B i :=
    range_biprod_desc_f R _ _ i
  let E := P202.EilenbergZilber.equivalenceOfHomotopies R h k X Y
  have hc := relativeCompatibility R h k X Y A B
  let F := descend a b E.hom (by
    intro i
    rw [ha, hb]
    exact (hc i).1)
  let G := descend b a E.inv (by
    intro i
    rw [hb, ha]
    exact (hc i).2.1)
  have hf : cokernel.π a ≫ F = E.hom ≫ cokernel.π b := projection_descend _ _ _ _
  have hg : cokernel.π b ≫ G = E.inv ≫ cokernel.π a := projection_descend _ _ _ _
  let H := descendHomotopy a E.homotopyHomInvId (by
    intro i j
    by_cases e : i+1 = j
    · subst j
      rw [ha, ha]
      simpa only [E, P202.EilenbergZilber.equivalenceOfHomotopies,
        P202.EilenbergZilber.productHomotopy, P202.EilenbergZilber.homotopyOfComponents,
        dite_true, eqToHom_refl, Category.comp_id, ModuleCat.hom_ofHom] using (hc i).2.2.1
    · rw [E.homotopyHomInvId.zero _ _ e]
      simp) (F ≫ G) (𝟙 _) (by rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc])
        (by rw [Category.comp_id, Category.id_comp])
  let K := descendHomotopy b E.homotopyInvHomId (by
    intro i j
    by_cases e : i+1 = j
    · subst j
      rw [hb, hb]
      simpa only [E, P202.EilenbergZilber.equivalenceOfHomotopies,
        P202.EilenbergZilber.tensorHomotopy, P202.EilenbergZilber.homotopyOfComponents,
        dite_true, eqToHom_refl, Category.comp_id, ModuleCat.hom_ofHom] using (hc i).2.2.2
    · rw [E.homotopyInvHomId.zero _ _ e]
      simp) (G ≫ F) (𝟙 _) (by rw [← Category.assoc, hg, Category.assoc, hf, Category.assoc])
        (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
  refine ⟨_, _, cokernel.π a, cokernel.π b, ⟨F,G,H,K⟩, inferInstance, inferInstance, ?_⟩
  intro n
  refine ⟨?_, ?_, congrArg (fun t => t.f n) hf, congrArg (fun t => t.f n) hg⟩
  · exact (((ShortComplex.cokernelSequence_exact a).map
      (HomologicalComplex.eval (ModuleCat R) _ n)).moduleCat_range_eq_ker).symm.trans (ha n)
  · exact (((ShortComplex.cokernelSequence_exact b).map
      (HomologicalComplex.eval (ModuleCat R) _ n)).moduleCat_range_eq_ker).symm.trans (hb n)

private theorem retractComparison {A B C D : ChainComplex (ModuleCat.{w} R) ℤ}
    (p : A ⟶ B) (q : C ⟶ D) (i : A ⟶ C) (j : B ⟶ D)
    (r : C ⟶ A) (s : D ⟶ B) (hi : i ≫ q = p ≫ j) (hr : r ≫ p = q ≫ s)
    (ha : Homotopy (i ≫ r) (𝟙 A)) (hb : Homotopy (j ≫ s) (𝟙 B))
    (hq : ∃ e : HomotopyEquiv C D, e.hom = q) :
    ∃ e : HomotopyEquiv A B, e.hom = p := by
  obtain ⟨e,rfl⟩ := hq
  refine ⟨⟨p, j ≫ e.inv ≫ r, ?_, ?_⟩, rfl⟩
  · rw [← Category.assoc, ← hi, Category.assoc, ← Category.assoc e.hom]
    exact ((e.homotopyHomInvId.compRightId r).compLeft i).trans ha
  · rw [Category.assoc, Category.assoc, hr, ← Category.assoc e.inv]
    exact ((e.homotopyInvHomId.compRightId s).compLeft j).trans hb

private lemma prismRange {P : Pair.{w}} {a b : P ⟶ P}
    (H : PairHomotopy a b) (i j : ℤ) :
    ((inclusion (ordinaryFunctor R R) P).f i).hom.range.map
      ((ordinaryPrism R R H.homotopy).hom i j).hom ≤
        ((inclusion (ordinaryFunctor R R) P).f j).hom.range := by
  rintro _ ⟨_, ⟨x,rfl⟩, rfl⟩
  exact ⟨_, congrArg (fun m => m x) (ordinaryPrism_subspace R R H i j).symm⟩

theorem deformationComparison : deformationComparison_type.{u,w} := by
  intro R _ P Q f g H hl hr hQ
  have hq : Compares R Q := hQ.elim (openComparison R Q) (excisiveComparison R Q)
  apply retractComparison R (sumToUnion R P) (sumToUnion R Q)
    (sumChainMap R f) (relativeMap (ordinaryFunctor R R) f.unionMap)
    (sumChainMap R g) (relativeMap (ordinaryFunctor R R) g.unionMap)
    (sumChainMap_union R f) (sumChainMap_union R g) _ _ hq
  · let L : PairHomotopy (𝟙 P.leftPair) (f.leftMap ≫ g.leftMap) := ⟨H,hl⟩
    let T : PairHomotopy (𝟙 P.rightPair) (f.rightMap ≫ g.rightMap) := ⟨H,hr⟩
    refine descendHomotopy (sumInclusion R P) (ordinaryPrism R R H) ?_ _ _ ?_ ?_
    · intro i j
      rw [sumInclusion, range_biprod_desc_f, range_biprod_desc_f, Submodule.map_sup]
      exact sup_le_sup (prismRange R L i j) (prismRange R T i j)
    · change sumProjection R P ≫ _ = _ ≫ sumProjection R P
      rw [sumProjection_map_assoc, sumProjection_map, Functor.map_comp, Category.assoc]
    · rw [(ordinaryFunctor R R).map_id, Category.id_comp, Category.comp_id]
  · let U : PairHomotopy (𝟙 P.unionPair) (f.unionMap ≫ g.unionMap) :=
      ⟨H, by
        intro t x
        rcases x.property with hx | hx
        · exact Or.inl (hl t ⟨x.val,hx⟩)
        · exact Or.inr (hr t ⟨x.val,hx⟩)⟩
    let h := quotientPrism (ordinaryFunctor R R) (ordinaryPrism R R U.homotopy)
      (ordinaryPrism R R (restrictHomotopy U)) (ordinaryPrism_subspace R R U)
    change Homotopy ((relativeFunctor (ordinaryFunctor R R)).map f.unionMap ≫
      (relativeFunctor (ordinaryFunctor R R)).map g.unionMap) (𝟙 _)
    rw [← Functor.map_comp]
    exact h.trans (Homotopy.ofEq ((relativeFunctor (ordinaryFunctor R R)).map_id P.unionPair))

end JointTopology.EZ
