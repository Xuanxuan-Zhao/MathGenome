import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SHandleBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.BoundaryClass
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
namespace JointTopology.HandleBoundary
open CategoryTheory HomologicalComplex Set HandleData SurgeryData
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.ChainLES
open P202Specs.RelativeFundamentalClass P202Specs.RelativeFundamentalClass.Triple

theorem attaching : attachingFormula := by
  intro X _ A D h e P c
  obtain ⟨b,_⟩ := Singular.ordinary_les.{0,0,0} ℤ ℤ
  refine ⟨b P,?_⟩
  intro i j r
  let φ := sequenceMap K c ≫ pairToTripleMap K h (Subset.rfl : D ⊆ D)
  have nat := HomologySequence.δ_naturality φ
    (shortExact_of_degreewise_shortExact _ (b P))
    (shortExact_of_degreewise_shortExact _ e) i j r
  have eq : φ.τ₃ = relativeMap K c := by
    change (relativeFunctor K).map c ≫ (relativeFunctor K).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id,Category.comp_id]
    rfl
  have eq' : φ.τ₁ = K.map c.restrict ≫ projection K (subspacePair A D) := by
    change K.map c.restrict ≫ K.map (𝟙 _) ≫ _ = _
    rw [CategoryTheory.Functor.map_id,Category.id_comp]
  rw [eq,eq'] at nat
  exact nat.symm

theorem outward : outwardFormula := by
  intro q M _ _ B hB c AI AB o hc
  obtain ⟨_,_,⟨a,ha,_⟩,hb⟩ := BoundaryClass.positive ℤ q M B hB c AI AB o hc
  obtain ⟨_,_,he⟩ := hb a ha
  exact ⟨a,ha,fun _ => he⟩

theorem slide : collarProjection := by
  intro d M W Y F G f ext X B E _ _ _ p hp j hj a ha l hl
  obtain ⟨u,hu,hu0,hu1⟩ : ∃ u : C(X × unitInterval,Y.X),
      (∀ z, u z = atLevel ext (a z.1) (unitInterval.symm z.2)) ∧
      (∀ x, u (x,0) = G.map (a x)) ∧ ∀ x, u (x,1) = f (F.map (a x)) := by
    cases ext with
    | skip =>
      obtain ⟨e,he⟩ := F.embedding.2.2.2
      have cf : Continuous F.incl := by
        rw [show F.incl = Subtype.val ∘ e from (funext he).symm]
        exact continuous_subtype_val.comp e.continuous
      exact ⟨⟨fun z => F.map (a z.1),continuous_subtype_val.comp
        (cf.comp (ha.comp continuous_fst))⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    | strip G s bot top =>
      refine ⟨⟨fun z => s.strip (a z.1,unitInterval.symm z.2),
        s.stripEmb.continuous.comp ((ha.comp continuous_fst).prodMk
          (unitInterval.continuous_symm.comp continuous_snd))⟩,fun _ => rfl,?_,?_⟩
      · intro x
        simp only [ContinuousMap.coe_mk,unitInterval.symm_zero,top]
      · intro x
        simp only [ContinuousMap.coe_mk,unitInterval.symm_one,s.bottom,bot]
  obtain ⟨H,⟨hH,h0⟩,_⟩ := Homotopy.HCover.homotopyLifting E B X p hp.1
    ⟨j ∘ u,hj.comp u.continuous⟩ l (fun x => (hl x).trans (congrArg j (hu0 x).symm))
  exact ⟨H,h0,fun z => (hH z).trans (congrArg j (hu z)),fun x => (hH (x,1)).trans (congrArg j (hu1 x))⟩

def flatten {B E : Type} [TopologicalSpace E] (p : E → B) (A D : Set B) :
    subspacePair (stageSet p (range id) A) (stageSet p (range id) D) ≅ liftedPair p D A where
  hom := ⟨TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,fun _ h => h⟩
  inv := ⟨TopCat.ofHom ⟨fun x => ⟨⟨x.val,⟨_,rfl⟩⟩,x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩,fun _ h => h⟩
  hom_inv_id := by rfl
  inv_hom_id := by rfl

private lemma middle (S : ShortComplex ComplexZ.{0}) (h : DegreewiseShortExact S)
    (n : ℤ) : Function.Exact (homologyMap S.f n) (homologyMap S.g n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((shortExact_of_degreewise_shortExact S h).homology_exact₂ n)

private lemma inj (S : ShortComplex ComplexZ.{0}) (h : DegreewiseShortExact S)
    (n : ℤ) (hz : Subsingleton (S.X₁.homology n)) :
    Function.Injective (homologyMap S.g n) := by
  apply (LinearMap.injective_iff_eq_zero_of_exact
    (f := (homologyMap S.f n).hom) (g := (homologyMap S.g n).hom) (middle S h n)).mpr
  ext x
  rw [hz.elim x 0,map_zero]
  rfl

theorem compute : computation := by
  intro d k L M C T E _ _ p hp
  let : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  let V := range (id : C.W.X → C.W.X)
  let D := range T.upper.old
  let A := T.upper.old '' range T.lower.old
  have sub : A ⊆ D := image_subset_range _ _
  let S := liftedSequence p V sub
  let i : ℤ := ↑(k+1 : ℕ)
  let j : ℤ := k
  have ne : i ≠ j := by simp [i,j]
  have r : (ComplexShape.down ℤ).Rel i j := by simp [i,j]
  have emb := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding
  have lo (n : ℤ) (hn : n ≠ j) : Subsingleton (S.X₁.homology n) := by
    have hz := (OneLayer.diskCell hp T.lower (.inl T.initial.compact) emb).1 n hn
    let e := ((relativeHomologyFunctor ℤ ℤ n).mapIso (flatten p A D)).toLinearEquiv
    exact ⟨fun x y => e.injective (hz.elim _ _)⟩
  have hi (n : ℤ) (hn : n ≠ i) : Subsingleton (S.X₃.homology n) := by
    have hz := (OneLayer.diskCell hp T.upper (.inl T.intermediate.compact)
      (j := id) Topology.IsEmbedding.id).1 n hn
    rw [Set.image_id] at hz
    exact hz
  obtain ⟨_,h,_,_,_,hf,hg,hd⟩ := Surgery.SDeckHomology.deckTriple p
    (MonoidHom.id (deckGroup p)) V A D sub
  have se := shortExact_of_degreewise_shortExact S h
  refine ⟨h,hf j,hg i,hd i j r,inj S h i (lo i ne),?_,?_,?_,?_⟩
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (se.homology_exact₃ i j r)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (se.homology_exact₁ i j r)
  · intro x
    exact (middle S h j x).mp ((hi j ne.symm).elim _ _)
  · intro n hn hm
    exact ⟨fun x y => inj S h n (lo n hm) ((hi n hn).elim _ _)⟩

end JointTopology.HandleBoundary
