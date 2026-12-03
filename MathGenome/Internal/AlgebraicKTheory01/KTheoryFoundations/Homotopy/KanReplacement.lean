import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.KanReplacement
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.RealizedHornDeformation
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.RealizedHornAttachments
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.NonsingularColimit
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Order.Preorder.Finite

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite
open CategoryTheory.Functor CategoryTheory.NatTrans
open scoped Simplicial

universe u v

namespace KTheoryFoundations.Homotopy

/-- The natural last-vertex map of subdivision. -/
noncomputable def subdivisionLastVertex : SSet.sd.{u} ⟶ 𝟭 SSet.{u} :=
  KanReplacementSpec.subdivisionLastVertex

/-- The comparison with `Ex`, adjoint to the last-vertex map. -/
noncomputable def exUnit : 𝟭 SSet.{u} ⟶ SSet.ex.{u} :=
  KanReplacementSpec.exUnit

section LastVertex

open PartialOrder

open private lastVertexOrderHom lastVertexOnPartOrd stdSimplexIsoNerve
  from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.KanReplacement

private def initialSegment (a : SimplexCategory) :
    ULift.{u} (Fin (a.len + 1)) →o
      NonemptyFiniteChains (ULift.{u} (Fin (a.len + 1))) where
  toFun i :=
    { finset := Finset.univ.filter (· ≤ i)
      nonempty := ⟨i, by simp⟩
      comparable := fun j k => le_total j k }
  monotone' i j hij := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans hij

private theorem lastVertex_initialSegment (a : SimplexCategory)
    (i : ULift.{u} (Fin (a.len + 1))) :
    lastVertexOrderHom a (initialSegment a i) = i := by
  apply (Finset.max'_eq_iff _ (initialSegment a i).nonempty _).2
  constructor
  · change i ∈ Finset.univ.filter (· ≤ i)
    simp
  · intro v hv
    change v ∈ Finset.univ.filter (· ≤ i) at hv
    simpa using hv

set_option backward.isDefEq.respectTransparency false in
/-- The last-vertex map on each subdivided standard simplex has a section. -/
theorem subdivisionLastVertex_stdSimplex_splitEpi (a : SimplexCategory) :
    IsSplitEpi (subdivisionLastVertex.{u}.app (SSet.stdSimplex.obj a)) := by
  let sec : SimplexCategory.toPartOrd.{u}.obj a ⟶
      (SimplexCategory.toPartOrd.{u} ⋙ PartOrd.nonemptyFiniteChainsFunctor).obj a :=
    PartOrd.ofHom (initialSegment a)
  have hsec : sec ≫ lastVertexOnPartOrd.app a = 𝟙 _ := by
    apply PartOrd.hom_ext
    apply OrderHom.ext
    funext i
    exact lastVertex_initialSegment a i
  have hfac :
      SSet.stdSimplex.sdIso.inv.app a ≫
        subdivisionLastVertex.{u}.app (SSet.stdSimplex.obj a) =
      PartOrd.nerveFunctor.map (lastVertexOnPartOrd.app a) ≫
        stdSimplexIsoNerve.inv.app a :=
    Functor.descOfIsLeftKanExtension_fac_app SSet.sd SSet.stdSimplex.sdIso.inv _ _ a
  exact ⟨⟨{
    section_ := stdSimplexIsoNerve.hom.app a ≫
      PartOrd.nerveFunctor.map sec ≫ SSet.stdSimplex.sdIso.inv.app a
    id := by
      simp only [Category.assoc, hfac]
      rw [← Category.assoc (PartOrd.nerveFunctor.map sec), ← Functor.map_comp, hsec]
      rw [PartOrd.nerveFunctor.map_id, Category.id_comp]
      exact (stdSimplexIsoNerve.app a).hom_inv_id }⟩⟩

/-- Under the subdivision adjunction, composition with the `Ex` comparison
is precomposition by the last-vertex map. -/
theorem exUnit_adjunction {A X : SSet.{u}} (f : A ⟶ X) :
    (SSet.sdExAdjunction.homEquiv A X).symm (f ≫ exUnit.app X) =
      subdivisionLastVertex.app A ≫ f := by
  rw [SSet.sdExAdjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_counit,
    ← Category.assoc]
  have h := conjugateEquiv_counit Adjunction.id SSet.sdExAdjunction
    subdivisionLastVertex X
  simp only [Adjunction.id_counit, NatTrans.id_app] at h
  change SSet.sd.map (exUnit.app X) ≫ _ = _ at h
  rw [Category.assoc, h]
  exact subdivisionLastVertex.naturality f

/-- The last-vertex comparison into `Ex` is degreewise injective. -/
theorem mono_exUnit_app (X : SSet.{u}) : Mono (exUnit.app X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro a
  rw [mono_iff_injective]
  intro x y h
  have he : SSet.yonedaEquiv.symm x ≫ exUnit.app X =
      SSet.yonedaEquiv.symm y ≫ exUnit.app X := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h
  have := subdivisionLastVertex_stdSimplex_splitEpi.{u} a.unop
  apply SSet.yonedaEquiv.symm.injective
  rw [← cancel_epi (subdivisionLastVertex.{u}.app (SSet.stdSimplex.obj a.unop))]
  simpa only [exUnit_adjunction] using
    congrArg (SSet.sdExAdjunction.homEquiv (SSet.stdSimplex.obj a.unop) X).symm he

end LastVertex

export KanReplacementSpec (exIterate exSequence)

/-- The colimit of the sequence of `Ex` iterates. -/
noncomputable def exInfinity : SSet.{u} ⥤ SSet.{u} :=
  KanReplacementSpec.exInfinity

/-- The map to the colimit from the initial iterate. -/
noncomputable def exInfinityUnit : 𝟭 SSet.{u} ⟶ exInfinity :=
  KanReplacementSpec.exInfinityUnit

private instance exIterate_preservesLimits (n : ℕ) : PreservesLimits (exIterate.{u} n) := by
  induction n with
  | zero => exact inferInstanceAs (PreservesLimits (𝟭 SSet.{u}))
  | succ n ih => exact inferInstanceAs (PreservesLimits (exIterate.{u} n ⋙ SSet.ex))

/-- Taking the colimit of the `Ex` tower preserves finite limits. -/
theorem exSequence_colimit_preservesFiniteLimits (j : 𝟭 SSet.{u} ⟶ SSet.ex.{u}) :
    PreservesFiniteLimits (colimit (exSequence j)) := by
  constructor
  intro J _ _
  let : PreservesLimitsOfShape J (exSequence j).flip :=
    preservesLimitsOfShape_of_evaluation _ J fun n => by
      change PreservesLimitsOfShape J (exIterate n)
      infer_instance
  let : PreservesLimitsOfShape J (colim : (ℕ ⥤ Type u) ⥤ Type u) :=
    PreservesFiniteLimits.preservesFiniteLimits _
  exact preservesLimitsOfShape_of_natIso (colimitIsoFlipCompColim (exSequence j)).symm


/-- A second subdivision map extending the subdivided last-vertex map of a horn
gives a filler after applying the last-vertex comparison at `Ex X`. -/
theorem exHornExtension_of_subdivision
    (h : ∀ (n : ℕ) (k : Fin (n + 2)),
      ∃ r : SSet.sd.{u}.obj (SSet.sd.obj (Δ[n + 1] : SSet.{u})) ⟶
          SSet.sd.obj (SSet.horn (n + 1) k : SSet.{u}),
        SSet.sd.map (SSet.sd.map (SSet.horn (n + 1) k).ι) ≫ r =
          SSet.sd.map (subdivisionLastVertex.app (SSet.horn (n + 1) k : SSet.{u}))) :
    KanReplacementSpec.exHornExtension.{u} := by
  intro X n k f
  obtain ⟨r, hr⟩ := h n k
  let i := (SSet.horn (n + 1) k).ι
  let adj := SSet.sdExAdjunction
  let a := (adj.homEquiv _ _).symm f
  refine ⟨(adj.homEquiv _ _) ((adj.homEquiv _ _) (r ≫ a)), ?_⟩
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  change SSet.sd.map i ≫ _ = (adj.homEquiv _ _).symm (f ≫ exUnit.app (SSet.ex.obj X))
  rw [exUnit_adjunction]
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm,
    Equiv.symm_apply_apply, ← Category.assoc, hr]
  rfl

section NerveSubdivision

open PartialOrder

private def nerveSimplexVertices {P : Type u} [PartialOrder P] {n : SimplexCategory}
    (a : (nerve P).obj (op n)) : ULift.{u} (Fin (n.len + 1)) →o P :=
  a.toOrderHom.comp ULift.orderIso.toOrderEmbedding.toOrderHom

set_option backward.isDefEq.respectTransparency false in
private noncomputable def nerveChainsComparison (P : Type u) [PartialOrder P] :
    nerve P ⟶ SSet.ex.obj (nerve (NonemptyFiniteChains P)) where
  app n := ↾fun a => ULift.up (PartOrd.nerveFunctor.map
    (PartOrd.ofHom (NonemptyFiniteChains.orderHomMap (nerveSimplexVertices a))))
  naturality n m f := by
    classical
    ext a
    apply ULift.down_injective
    change PartOrd.nerveFunctor.map (PartOrd.ofHom _) =
      SimplexCategory.sd.map f.unop ≫ PartOrd.nerveFunctor.map (PartOrd.ofHom _)
    change PartOrd.nerveFunctor.map (PartOrd.ofHom _) =
      PartOrd.nerveFunctor.map (PartOrd.nonemptyFiniteChainsFunctor.map
        (SimplexCategory.toPartOrd.map f.unop)) ≫ PartOrd.nerveFunctor.map (PartOrd.ofHom _)
    rw [← PartOrd.nerveFunctor.map_comp]
    congr 1
    apply PartOrd.hom_ext
    apply OrderHom.ext
    funext A
    apply NonemptyFiniteChains.ext
    change (A.map (nerveSimplexVertices ((nerve P).map f a))).finset =
      ((A.map (SimplexCategory.toPartOrd.map f.unop).hom).map (nerveSimplexVertices a)).finset
    simp only [NonemptyFiniteChains.map, Finset.image_image]
    rfl

/-- The canonical comparison from subdivision of a poset nerve to the nerve
of its partially ordered type of nonempty finite chains. -/
noncomputable def subdivisionNerveComparison (P : Type u) [PartialOrder P] :
    SSet.sd.obj (nerve P) ⟶ nerve (NonemptyFiniteChains P) :=
  (SSet.sdExAdjunction.homEquiv _ _).symm (nerveChainsComparison P)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem subdivisionNerveComparison_onSimplex {P : Type u} [PartialOrder P]
    {n : SimplexCategory} (a : (nerve P).obj (op n)) :
    SSet.stdSimplex.sdIso.inv.app n ≫ SSet.sd.map (SSet.yonedaEquiv.symm a) ≫
      subdivisionNerveComparison P =
        PartOrd.nerveFunctor.map (PartOrd.ofHom
          (NonemptyFiniteChains.orderHomMap (nerveSimplexVertices a))) := by
  have h := congrArg (fun t : nerve P ⟶ SSet.ex.obj (nerve (NonemptyFiniteChains P)) =>
    (t.app (op n) a).down)
    ((SSet.sdExAdjunction.homEquiv _ _).apply_symm_apply (nerveChainsComparison P))
  change (((Presheaf.uliftYonedaAdjunction.{0}
    (SSet.stdSimplex.{u}.leftKanExtension SimplexCategory.sd.{u})
    (SSet.stdSimplex.{u}.leftKanExtensionUnit SimplexCategory.sd.{u})).homEquiv
      (nerve P) (nerve (NonemptyFiniteChains P)) (subdivisionNerveComparison P)).app
        (op n) a).down = _ at h
  rw [Presheaf.uliftYonedaAdjunction_homEquiv_app] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem subdivisionNerveComparison_naturality
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : P →o Q) :
    SSet.sd.map (nerveMap f.monotone.functor) ≫ subdivisionNerveComparison Q =
      subdivisionNerveComparison P ≫ nerveMap (NonemptyFiniteChains.orderHomMap f).monotone.functor := by
  apply (SSet.sdExAdjunction.homEquiv _ _).injective
  rw [SSet.sdExAdjunction.homEquiv_naturality_left, SSet.sdExAdjunction.homEquiv_naturality_right]
  simp only [subdivisionNerveComparison, Equiv.apply_symm_apply]
  ext n a
  classical
  apply ULift.down_injective
  change PartOrd.nerveFunctor.map (PartOrd.ofHom _) =
    PartOrd.nerveFunctor.map (PartOrd.ofHom _) ≫
      PartOrd.nerveFunctor.map (PartOrd.ofHom (NonemptyFiniteChains.orderHomMap f))
  rw [← PartOrd.nerveFunctor.map_comp]
  congr 1
  apply PartOrd.hom_ext
  apply OrderHom.ext
  funext A
  apply NonemptyFiniteChains.ext
  change (A.map (nerveSimplexVertices ((nerveMap f.monotone.functor).app n a))).finset =
    ((A.map (nerveSimplexVertices a)).map f).finset
  simp only [NonemptyFiniteChains.map, Finset.image_image]
  rfl

private theorem orderHomMap_le_iff {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (e : P ↪o Q) (A B : NonemptyFiniteChains P) :
    A.map e.toOrderHom ≤ B.map e.toOrderHom ↔ A ≤ B := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, he⟩ := (B.mem_map_iff e.toOrderHom (e x)).mp
      (h ((A.mem_map_iff e.toOrderHom (e x)).mpr ⟨x, hx, rfl⟩))
    exact e.injective he ▸ hy
  · exact fun h => (NonemptyFiniteChains.orderHomMap e.toOrderHom).monotone h

/-- The induced embedding of the partially ordered types of nonempty finite chains. -/
noncomputable def chainOrderEmbedding {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (e : P ↪o Q) : NonemptyFiniteChains P ↪o NonemptyFiniteChains Q where
  toFun A := A.map e.toOrderHom
  inj' := fun A B h => le_antisymm ((orderHomMap_le_iff e A B).1 h.le)
    ((orderHomMap_le_iff e B A).1 h.ge)
  map_rel_iff' := orderHomMap_le_iff e _ _

theorem chainOrderEmbedding_range_iff {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (e : P ↪o Q) (B : NonemptyFiniteChains Q) :
    B ∈ Set.range (chainOrderEmbedding e) ↔ ↑B.finset ⊆ Set.range e := by
  classical
  constructor
  · rintro ⟨A, rfl⟩ x hx
    obtain ⟨y, _, h⟩ := (A.mem_map_iff e.toOrderHom x).mp hx
    exact ⟨y, h⟩
  · intro h
    let lift (b : B.finset) : P := (h b.prop).choose
    have hlift (b : B.finset) : e (lift b) = b := (h b.prop).choose_spec
    let A : NonemptyFiniteChains P :=
      { finset := B.finset.attach.image lift
        nonempty := B.nonempty.attach.image _
        comparable := by
          intro a b
          obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp a.prop
          obtain ⟨b', _, hb'⟩ := Finset.mem_image.mp b.prop
          have ha : e a = a' := (congrArg e ha').symm.trans (hlift a')
          have hb : e b = b' := (congrArg e hb').symm.trans (hlift b')
          rcases B.comparable a' b' with hab | hba
          · exact Or.inl (e.le_iff_le.mp (ha.symm ▸ hb.symm ▸ hab))
          · exact Or.inr (e.le_iff_le.mp (ha.symm ▸ hb.symm ▸ hba)) }
    refine ⟨A, NonemptyFiniteChains.ext (Finset.ext fun x => ?_)⟩
    change x ∈ (A.map e.toOrderHom).finset ↔ x ∈ B.finset
    rw [A.mem_map_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
      change e (lift a') ∈ B.finset
      rw [hlift a']
      exact a'.prop
    · intro hx
      exact ⟨lift ⟨x, hx⟩, Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩,
        hlift ⟨x, hx⟩⟩

private theorem nerveMap_orderEmbedding_app_injective
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ↪o Q)
    (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((nerveMap e.monotone.functor).app n) := by
  intro a b h
  refine ComposableArrows.ext (fun i => e.injective (Functor.congr_obj h i)) ?_
  intros
  apply Subsingleton.elim

private theorem nerveMap_orderEmbedding_app_range_iff
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ↪o Q)
    (n : SimplexCategoryᵒᵖ) (x : (nerve Q).obj n) :
    x ∈ Set.range ((nerveMap e.monotone.functor).app n) ↔
      Set.range x.obj ⊆ Set.range e := by
  constructor
  · rintro ⟨a, rfl⟩ _ ⟨i, rfl⟩
    exact ⟨a.obj i, rfl⟩
  · intro h
    classical
    choose v hv using fun i => h (Set.mem_range_self (f := x.obj) i)
    have hv' : Monotone v := fun i j hij => e.le_iff_le.mp (by
      rw [hv, hv]
      exact x.monotone hij)
    refine ⟨hv'.functor, ?_⟩
    exact ComposableArrows.ext hv (fun _ _ => Subsingleton.elim _ _)

private theorem exists_nondegenerate_nerve_with_vertices {P : Type u} [PartialOrder P]
    (A : NonemptyFiniteChains P) :
    ∃ x : (nerve P).N, Set.range x.simplex.obj = ↑A.finset := by
  classical
  let L : LinearOrder A.finset :=
    { (inferInstance : PartialOrder A.finset) with
      le_total := A.comparable
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _ }
  have hcard := Finset.card_pos.mpr A.nonempty
  let n := A.finset.card - 1
  let e : Fin (n + 1) ≃o A.finset := monoEquivOfFin _ (by
    rw [Fintype.card_coe]
    omega)
  let f : Fin (n + 1) ↪o P := e.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ A.finset))
  have hn : f.monotone.functor ∈ (nerve P).nonDegenerate n :=
    (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mpr f.strictMono
  refine ⟨SSet.N.mk _ hn, ?_⟩
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).prop
  · intro hy
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    exact ⟨i, congrArg Subtype.val hi⟩

private noncomputable def subdivisionChart {X : SSet.{u}} (x : X.N) :
    SimplexCategory.sd.{u}.obj ⦋x.dim⦌ ⟶ SSet.sd.obj X :=
  SSet.stdSimplex.sdIso.inv.app _ ≫ SSet.sd.map (SSet.yonedaEquiv.symm x.simplex)

set_option backward.isDefEq.respectTransparency false in
private theorem subdivisionChart_le {X : SSet.{u}} [X.Nonsingular] {x y : X.N} (h : x ≤ y) :
    SimplexCategory.sd.map (SSet.N.monoOfLE h) ≫ subdivisionChart y =
      subdivisionChart x := by
  dsimp only [subdivisionChart]
  rw [← Category.assoc, SSet.stdSimplex.sdIso.inv.naturality, Category.assoc]
  change _ ≫ SSet.sd.map (SSet.stdSimplex.map (SSet.N.monoOfLE h)) ≫ _ = _
  rw [← SSet.sd.map_comp, SSet.N.stdSimplex_map_monoOfLE_yonedaEquiv_symm_simplex]

private theorem subdivisionChart_covers {X : SSet.{u}} [X.Nonsingular]
    {n : SimplexCategoryᵒᵖ} (a : (SSet.sd.obj X).obj n) :
    ∃ (x : X.N) (b : (SimplexCategory.sd.{u}.obj ⦋x.dim⦌).obj n),
      (subdivisionChart x).app n b = a := by
  have hc := isColimitOfPreserves SSet.sd X.isColimitCoconeN'
  obtain ⟨x, b, hb⟩ :=
    Types.jointly_surjective_of_isColimit (isColimitOfPreserves ((evaluation _ _).obj n) hc) a
  exact ⟨x, (SSet.stdSimplex.sdIso.hom.app ⦋x.dim⦌).app n b, by
    change ((SSet.stdSimplex.sdIso.hom.app ⦋x.dim⦌ ≫ subdivisionChart x).app n) b = a
    simp only [subdivisionChart, Iso.hom_inv_id_app_assoc]
    exact hb⟩

private def nerveVertexEmbedding {P : Type u} [PartialOrder P] (x : (nerve P).N) :
    ULift.{u} (Fin (x.dim + 1)) ↪o P :=
  ULift.orderIso.toOrderEmbedding.trans
    (OrderEmbedding.ofStrictMono x.simplex.obj
      ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono x.simplex).mp x.nonDegenerate))

set_option backward.isDefEq.respectTransparency false in
private theorem subdivisionChart_nerveComparison {P : Type u} [PartialOrder P]
    (x : (nerve P).N) :
    subdivisionChart x ≫ subdivisionNerveComparison P =
      nerveMap (chainOrderEmbedding (nerveVertexEmbedding x)).monotone.functor :=
  by
    rw [subdivisionChart, Category.assoc, subdivisionNerveComparison_onSimplex]
    ext n a
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem subdivisionChart_nerveComparison_range_iff {P : Type u} [PartialOrder P]
    (x : (nerve P).N) (n : SimplexCategoryᵒᵖ)
    (c : (nerve (NonemptyFiniteChains P)).obj n) :
    c ∈ Set.range ((subdivisionChart x ≫ subdivisionNerveComparison P).app n) ↔
      (∀ i, ↑(c.obj i).finset ⊆ Set.range x.simplex.obj) := by
  rw [subdivisionChart_nerveComparison]
  refine (nerveMap_orderEmbedding_app_range_iff _ n c).trans ?_
  have he : Set.range (nerveVertexEmbedding x) = Set.range x.simplex.obj := by
    ext z
    exact ⟨fun ⟨i, hi⟩ => ⟨i.down, hi⟩, fun ⟨i, hi⟩ => ⟨ULift.up i, hi⟩⟩
  constructor
  · intro h i
    simpa only [he] using (chainOrderEmbedding_range_iff (nerveVertexEmbedding x) (c.obj i)).mp
      (h (Set.mem_range_self i))
  · rintro h _ ⟨i, rfl⟩
    exact (chainOrderEmbedding_range_iff _ _).mpr (by simpa only [he] using h i)

set_option backward.isDefEq.respectTransparency false in
/-- Subdivision of the nerve of a poset is the nerve of its nonempty finite chains. -/
theorem subdivisionNerveComparison_isIso (P : Type u) [PartialOrder P] :
    IsIso (subdivisionNerveComparison P) := by
  have chartInjective (x : (nerve P).N) (n : SimplexCategoryᵒᵖ) :
      Function.Injective ((subdivisionChart x ≫ subdivisionNerveComparison P).app n) := by
    rw [subdivisionChart_nerveComparison]
    exact nerveMap_orderEmbedding_app_injective _ _
  have hmax (n : SimplexCategoryᵒᵖ) (c : (nerve (NonemptyFiniteChains P)).obj n) :
      ∃ (x : (nerve P).N), Set.range x.simplex.obj =
        ↑(c.obj (Fin.last n.unop.len)).finset := by
    exact exists_nondegenerate_nerve_with_vertices _
  have happ (n : SimplexCategoryᵒᵖ) : IsIso ((subdivisionNerveComparison P).app n) := by
    apply (isIso_iff_bijective _).2
    constructor
    · intro a b hab
      obtain ⟨x, ax, rfl⟩ := subdivisionChart_covers a
      obtain ⟨y, by', rfl⟩ := subdivisionChart_covers b
      let c := (subdivisionChart x ≫ subdivisionNerveComparison P).app n ax
      obtain ⟨z, hz⟩ := hmax n c
      have hx : c ∈ Set.range ((subdivisionChart x ≫ subdivisionNerveComparison P).app n) :=
        ⟨ax, rfl⟩
      have hy : c ∈ Set.range ((subdivisionChart y ≫ subdivisionNerveComparison P).app n) :=
        ⟨by', hab.symm⟩
      have hz_x : z ≤ x := by
        apply SSet.N.le_iff.mpr
        apply (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).mpr
        rw [hz]
        exact (subdivisionChart_nerveComparison_range_iff x n c).mp hx _
      have hz_y : z ≤ y := by
        apply SSet.N.le_iff.mpr
        apply (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).mpr
        rw [hz]
        exact (subdivisionChart_nerveComparison_range_iff y n c).mp hy _
      obtain ⟨w, hw⟩ := (subdivisionChart_nerveComparison_range_iff z n c).mpr
        (fun i => by
          rw [hz]
          exact c.monotone (Fin.le_last i))
      have ha : (SimplexCategory.sd.map (SSet.N.monoOfLE hz_x)).app n w = ax := by
        apply chartInjective x n
        change ((SimplexCategory.sd.map (SSet.N.monoOfLE hz_x) ≫
          subdivisionChart x ≫ subdivisionNerveComparison P).app n) w = c
        rwa [← Category.assoc, subdivisionChart_le hz_x]
      have hb : (SimplexCategory.sd.map (SSet.N.monoOfLE hz_y)).app n w = by' := by
        apply chartInjective y n
        change ((SimplexCategory.sd.map (SSet.N.monoOfLE hz_y) ≫
          subdivisionChart y ≫ subdivisionNerveComparison P).app n) w = _
        rw [← Category.assoc, subdivisionChart_le hz_y]
        exact hw.trans hab
      have hz' (t : (nerve P).N) (ht : z ≤ t) :
          (subdivisionChart t).app n ((SimplexCategory.sd.map (SSet.N.monoOfLE ht)).app n w) =
            (subdivisionChart z).app n w :=
        congrArg (fun f : SimplexCategory.sd.{u}.obj ⦋z.dim⦌ ⟶ _ => f.app n w)
          (subdivisionChart_le ht)
      rw [← ha, ← hb, hz' x hz_x, hz' y hz_y]
    · intro c
      obtain ⟨z, hz⟩ := hmax n c
      obtain ⟨w, hw⟩ := (subdivisionChart_nerveComparison_range_iff z n c).mpr
        (fun i => by
          rw [hz]
          exact c.monotone (Fin.le_last i))
      exact ⟨(subdivisionChart z).app n w, hw⟩
  exact NatIso.isIso_of_isIso_app _

private def nerveLabel {X : SSet.{u}} {P : Type u} [PartialOrder P] (i : X ⟶ nerve P)
    [Mono i] (x : X.N) : (nerve P).N :=
  SSet.N.mk (i.app _ x.simplex) ((SSet.nonDegenerate_iff_of_mono i x.simplex).2 x.nonDegenerate)

set_option backward.isDefEq.respectTransparency false in
private theorem subdivisionChart_nerveLabel {X : SSet.{u}} {P : Type u} [PartialOrder P]
    (i : X ⟶ nerve P) [Mono i] (x : X.N) :
    subdivisionChart x ≫ SSet.sd.map i = subdivisionChart (nerveLabel i x) := by
  simp only [subdivisionChart, Category.assoc, ← SSet.sd.map_comp, SSet.yonedaEquiv_symm_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nerveLabel_lift_of_le {X : SSet.{u}} {P : Type u} [PartialOrder P]
    (i : X ⟶ nerve P) [Mono i] {x : X.N} {z : (nerve P).N} (h : z ≤ nerveLabel i x) :
    ∃ y : X.N, y ≤ x ∧ nerveLabel i y = z := by
  obtain ⟨f, hf, he⟩ := SSet.N.le_iff_exists_mono.mp h
  let a := X.map f.op x.simplex
  have ha : i.app _ a = z.simplex := by
    refine (i.naturality_apply f.op x.simplex).trans ?_
    exact he
  have hna : a ∈ X.nonDegenerate z.dim :=
    (SSet.nonDegenerate_iff_of_mono i a).1 (ha.symm ▸ z.nonDegenerate)
  refine ⟨SSet.N.mk a hna, SSet.N.le_iff_exists_mono.mpr ⟨f, hf, rfl⟩, ?_⟩
  apply (SSet.N.ext_iff _ _).2
  cases z
  exact congrArg (SSet.S.mk (X := nerve P)) ha

private theorem nerveLabel_le_iff {X : SSet.{u}} {P : Type u} [PartialOrder P]
    (i : X ⟶ nerve P) [Mono i] (x y : X.N) :
    nerveLabel i x ≤ nerveLabel i y ↔ x ≤ y := by
  change SSet.Subcomplex.ofSimplex (i.app _ x.simplex) ≤
    SSet.Subcomplex.ofSimplex (i.app _ y.simplex) ↔
      SSet.Subcomplex.ofSimplex x.simplex ≤ SSet.Subcomplex.ofSimplex y.simplex
  rw [← SSet.Subcomplex.image_ofSimplex, ← SSet.Subcomplex.image_ofSimplex]
  exact SSet.Subcomplex.image_le_image_iff i

set_option backward.isDefEq.respectTransparency false in
/-- The image of the subdivision of a simplicial subset of a poset nerve
consists of the flags whose largest member is an allowed face. -/
theorem subdivisionIntoNerve_range_iff {X : SSet.{u}} {P : Type u} [PartialOrder P]
    (i : X ⟶ nerve P) [Mono i] (n : SimplexCategoryᵒᵖ)
    (c : (nerve (NonemptyFiniteChains P)).obj n) :
    c ∈ Set.range ((SSet.sd.map i ≫ subdivisionNerveComparison P).app n) ↔
      ∃ x : X.N, Set.range (nerveLabel i x).simplex.obj =
        ↑(c.obj (Fin.last n.unop.len)).finset := by
  have := SSet.Nonsingular.of_mono i
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, y, rfl⟩ := subdivisionChart_covers a
    let b := ((subdivisionChart (nerveLabel i x)) ≫ subdivisionNerveComparison P).app n y
    have hb : b = (SSet.sd.map i ≫ subdivisionNerveComparison P).app n
        ((subdivisionChart x).app n y) := by
      change ((subdivisionChart (nerveLabel i x) ≫ subdivisionNerveComparison P).app n) y =
        ((subdivisionChart x ≫ SSet.sd.map i ≫ subdivisionNerveComparison P).app n) y
      rw [← Category.assoc, subdivisionChart_nerveLabel]
      rfl
    obtain ⟨z, hz⟩ := exists_nondegenerate_nerve_with_vertices (b.obj (Fin.last n.unop.len))
    have hzx : z ≤ nerveLabel i x := by
      apply SSet.N.le_iff.mpr
      apply (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).mpr
      rw [hz]
      exact (subdivisionChart_nerveComparison_range_iff (nerveLabel i x) n b).mp ⟨y, rfl⟩ _
    obtain ⟨w, _, hw⟩ := nerveLabel_lift_of_le i hzx
    exact ⟨w, by rw [hw, hz, hb]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (subdivisionChart_nerveComparison_range_iff (nerveLabel i x) n c).mpr
      (fun j => by rw [hx]; exact c.monotone (Fin.le_last j))
    refine ⟨(subdivisionChart x).app n y, ?_⟩
    change ((subdivisionChart x ≫ SSet.sd.map i ≫ subdivisionNerveComparison P).app n) y = c
    rwa [← Category.assoc, subdivisionChart_nerveLabel]

set_option backward.isDefEq.respectTransparency false in
/-- Subdivision preserves monomorphisms into poset nerves. -/
theorem mono_subdivisionIntoNerve {X : SSet.{u}} {P : Type u} [PartialOrder P]
    (i : X ⟶ nerve P) [Mono i] : Mono (SSet.sd.map i ≫ subdivisionNerveComparison P) := by
  have := SSet.Nonsingular.of_mono i
  let f := SSet.sd.map i ≫ subdivisionNerveComparison P
  have hchart (x : X.N) :
      subdivisionChart x ≫ f = subdivisionChart (nerveLabel i x) ≫ subdivisionNerveComparison P := by
    dsimp only [f]
    rw [← Category.assoc, subdivisionChart_nerveLabel]
  have chartInjective (x : X.N) (n : SimplexCategoryᵒᵖ) :
      Function.Injective ((subdivisionChart x ≫ f).app n) := by
    rw [hchart, subdivisionChart_nerveComparison]
    exact nerveMap_orderEmbedding_app_injective _ _
  change Mono f
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro a b hab
  obtain ⟨x, ax, rfl⟩ := subdivisionChart_covers a
  obtain ⟨y, by', rfl⟩ := subdivisionChart_covers b
  let c := (subdivisionChart x ≫ f).app n ax
  have he : c = (subdivisionChart y ≫ f).app n by' := hab
  obtain ⟨w, hw⟩ := (subdivisionIntoNerve_range_iff i n c).mp ⟨_, rfl⟩
  have hwle (z : X.N) (hz : c ∈ Set.range ((subdivisionChart z ≫ f).app n)) : w ≤ z := by
    apply (nerveLabel_le_iff i w z).1
    apply SSet.N.le_iff.mpr
    apply (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).mpr
    rw [hw]
    rw [hchart] at hz
    exact (subdivisionChart_nerveComparison_range_iff (nerveLabel i z) n c).mp hz _
  have hx := hwle x ⟨ax, rfl⟩
  have hy := hwle y ⟨by', he.symm⟩
  obtain ⟨t, ht⟩ := (subdivisionChart_nerveComparison_range_iff (nerveLabel i w) n c).mpr
    (fun j => by rw [hw]; exact c.monotone (Fin.le_last j))
  have ht' : (subdivisionChart w ≫ f).app n t = c := by rwa [hchart]
  have hfactor (z : X.N) (hz : w ≤ z) (v : (SimplexCategory.sd.{u}.obj ⦋z.dim⦌).obj n)
      (hv : (subdivisionChart z ≫ f).app n v = c) :
      (subdivisionChart z).app n v = (subdivisionChart w).app n t := by
    have ht_z : (SimplexCategory.sd.map (SSet.N.monoOfLE hz)).app n t = v := by
      apply chartInjective z n
      change ((SimplexCategory.sd.map (SSet.N.monoOfLE hz) ≫ subdivisionChart z ≫ f).app n) t = _
      rw [← Category.assoc, subdivisionChart_le hz, ht', hv]
    rw [← ht_z]
    exact congrArg (fun j : SimplexCategory.sd.{u}.obj ⦋w.dim⦌ ⟶ _ => j.app n t)
      (subdivisionChart_le hz)
  exact (hfactor x hx ax rfl).trans (hfactor y hy by' he.symm).symm

private def chainLastVertex (P : Type u) [LinearOrder P] : NonemptyFiniteChains P →o P where
  toFun A := A.finset.max' A.nonempty
  monotone' _ B h := Finset.le_max' B.finset _ (h (Finset.max'_mem _ _))

private theorem chainLastVertex_map {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : P →o Q) (A : NonemptyFiniteChains P) :
    chainLastVertex Q (A.map f) = f (chainLastVertex P A) := by
  change (A.map f).finset.max' (A.map f).nonempty = f (A.finset.max' A.nonempty)
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := (A.mem_map_iff f _).mp (Finset.max'_mem _ _)
    rw [← he]
    exact f.monotone (Finset.le_max' _ _ hx)
  · apply Finset.le_max'
    exact (A.mem_map_iff f _).2 ⟨_, Finset.max'_mem _ _, rfl⟩

open private lastVertexOrderHom lastVertexOnPartOrd stdSimplexIsoNerve
  from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.KanReplacement

set_option backward.isDefEq.respectTransparency false in
private theorem subdivisionLastVertex_onNerve (P : Type u) [LinearOrder P] :
    subdivisionLastVertex.app (nerve P) =
      subdivisionNerveComparison P ≫ nerveMap (chainLastVertex P).monotone.functor := by
  have hchart (x : (nerve P).N) :
      subdivisionChart x ≫ subdivisionLastVertex.app (nerve P) =
        subdivisionChart x ≫ subdivisionNerveComparison P ≫
          nerveMap (chainLastVertex P).monotone.functor := by
    have hfac :
        SSet.stdSimplex.sdIso.inv.app ⦋x.dim⦌ ≫
          subdivisionLastVertex.{u}.app (Δ[x.dim] : SSet.{u}) =
        PartOrd.nerveFunctor.map (lastVertexOnPartOrd.app ⦋x.dim⦌) ≫
          stdSimplexIsoNerve.inv.app ⦋x.dim⦌ :=
      Functor.descOfIsLeftKanExtension_fac_app SSet.sd SSet.stdSimplex.sdIso.inv _ _ _
    have hn := subdivisionLastVertex.naturality (SSet.yonedaEquiv.symm x.simplex)
    simp only [subdivisionChart, Category.assoc]
    change _ ≫ (SSet.sd.map (SSet.yonedaEquiv.symm x.simplex) ≫ _) = _
    rw [hn]
    change _ ≫ (_ ≫ SSet.yonedaEquiv.symm x.simplex) = _
    rw [← Category.assoc, hfac, Category.assoc, subdivisionNerveComparison_onSimplex_assoc]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    refine ComposableArrows.ext (fun j => ?_) (fun _ _ => Subsingleton.elim _ _)
    exact (chainLastVertex_map (nerveSimplexVertices x.simplex) (a.obj j)).symm
  ext n a
  obtain ⟨x, b, rfl⟩ := subdivisionChart_covers a
  exact congrArg (fun t : SimplexCategory.sd.{u}.obj ⦋x.dim⦌ ⟶ nerve P => t.app n b) (hchart x)

section NondegenerateNerveFlags

variable {P : Type u} [PartialOrder P]

private noncomputable def simplexFlag (x : (nerve P).N) : NonemptyFiniteChains P := by
  classical
  refine ⟨Finset.univ.image x.simplex.obj, (Finset.univ_nonempty).image _, ?_⟩
  intro a b
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.prop
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp b.prop
  change a.val ≤ b.val ∨ b.val ≤ a.val
  rw [← hi, ← hj]
  rcases le_total i j with h | h
  · exact .inl (x.simplex.monotone h)
  · exact .inr (x.simplex.monotone h)

private theorem simplexFlag_vertices (x : (nerve P).N) :
    ↑(simplexFlag x).finset = Set.range x.simplex.obj := by
  classical
  ext a
  simp [simplexFlag]

private theorem simplexFlag_card (x : (nerve P).N) :
    (simplexFlag x).finset.card = x.dim + 1 := by
  classical
  simp only [simplexFlag]
  rw [Finset.card_image_of_injective _ ((PartialOrder.mem_nerve_nonDegenerate_iff_injective _).mp
      x.nonDegenerate), Finset.card_univ, Fintype.card_fin]

private noncomputable def nerveFlags (P : Type u) [PartialOrder P] :
    (nerve P).N ≃o NonemptyFiniteChains P :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff simplexFlag (fun x y => by
    have h := PartialOrder.nerve_ofSimplex_le_ofSimplex_iff x.simplex y.simplex
    change (simplexFlag x).finset ⊆ (simplexFlag y).finset ↔ x ≤ y
    rw [← Finset.coe_subset, simplexFlag_vertices, simplexFlag_vertices]
    exact h.symm)) (by
      intro A
      obtain ⟨x, hx⟩ := exists_nondegenerate_nerve_with_vertices A
      exact ⟨x, NonemptyFiniteChains.ext (Finset.coe_injective ((simplexFlag_vertices x).trans hx))⟩)

private theorem nerveFlags_card (x : (nerve P).N) :
    ((nerveFlags P x).finset).card = x.dim + 1 :=
  simplexFlag_card x

private theorem nerveFlag_uniquelyCodimOne {x y : (nerve P).N}
    (h : nerveFlags P x ≤ nerveFlags P y)
    (hc : (nerveFlags P y).finset.card = (nerveFlags P x).finset.card + 1) :
    SSet.S.IsUniquelyCodimOneFace x.toS y.toS :=
  ⟨by simp only [nerveFlags_card] at hc; omega,
    SSet.N.existsUnique_of_le ((nerveFlags P).le_iff_le.mp h)⟩

end NondegenerateNerveFlags

end NerveSubdivision

section HornFacePosets

open PartialOrder

variable {α : Type u} [LinearOrder α]

/-- The faces of a simplex that belong to the horn at `i`. -/
def IsHornFace (i : α) (A : NonemptyFiniteChains α) : Prop :=
  ∃ k : α, k ≠ i ∧ k ∉ A.finset

/-- A face in the horn contributes its last vertex, and each of the two
excluded faces contributes the distinguished vertex of the horn. -/
noncomputable def hornFaceVertex (i : α) (A : NonemptyFiniteChains α) : α := by
  classical
  exact if IsHornFace i A then A.finset.max' A.nonempty else i

private theorem max_hornFace_in_chain (i : α)
    (C : NonemptyFiniteChains (NonemptyFiniteChains α))
    (h : ∃ A ∈ C.finset, IsHornFace i A) :
    ∃ B ∈ C.finset, IsHornFace i B ∧
      ∀ A ∈ C.finset, IsHornFace i A → A ≤ B := by
  classical
  obtain ⟨A, hA, hAi⟩ := h
  let faces := C.finset.filter (IsHornFace i)
  have hn : faces.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hA, hAi⟩⟩
  obtain ⟨B, hB⟩ := Finset.exists_maximal hn
  have hBi := Finset.mem_filter.mp hB.1
  refine ⟨B, hBi.1, hBi.2, fun F hF hFi => ?_⟩
  rcases C.comparable ⟨F, hF⟩ ⟨B, hBi.1⟩ with hFB | hBF
  · exact hFB
  · exact hB.2 (Finset.mem_filter.mpr ⟨hF, hFi⟩) hBF

/-- The face-poset map used to extend a horn across a second subdivision. -/
noncomputable def twiceSubdividedHornMap (i : α) (h : ∃ k : α, k ≠ i) :
    NonemptyFiniteChains (NonemptyFiniteChains α) →o
      {A : NonemptyFiniteChains α // IsHornFace i A} where
  toFun C := by
    classical
    let vertices : NonemptyFiniteChains α :=
      { finset := C.finset.image (hornFaceVertex i)
        nonempty := C.nonempty.image _
        comparable := fun a b => le_total a b }
    use vertices
    by_cases he : ∃ A ∈ C.finset, IsHornFace i A
    · obtain ⟨B, _, hBi, hmax⟩ := max_hornFace_in_chain i C he
      obtain ⟨k, hk, hkB⟩ := hBi
      refine ⟨k, hk, fun hmem => ?_⟩
      obtain ⟨A, hA, hval⟩ := Finset.mem_image.mp hmem
      by_cases hAi : IsHornFace i A
      · have hlast : A.finset.max' A.nonempty ∈ B.finset :=
          hmax A hA hAi (Finset.max'_mem _ _)
        have hv : A.finset.max' A.nonempty = k := by
          simpa [hornFaceVertex, hAi] using hval
        exact hkB (hv ▸ hlast)
      · exact hk (by simpa [hornFaceVertex, hAi, eq_comm] using hval)
    · obtain ⟨k, hk⟩ := h
      refine ⟨k, hk, fun hmem => ?_⟩
      obtain ⟨A, hA, hval⟩ := Finset.mem_image.mp hmem
      have hAi : ¬ IsHornFace i A := fun hA' => he ⟨A, hA, hA'⟩
      exact hk (by simpa [hornFaceVertex, hAi, eq_comm] using hval)
  monotone' C D hCD := by
    classical
    change C.finset.image _ ⊆ D.finset.image _
    exact Finset.image_subset_image hCD

/-- On a chain of horn faces the extension formula collects the ordinary last vertices. -/
theorem twiceSubdividedHornMap_finset_on_horn (i : α) (h : ∃ k : α, k ≠ i)
    (C : NonemptyFiniteChains (NonemptyFiniteChains α))
    (hC : ∀ A ∈ C.finset, IsHornFace i A) :
    (twiceSubdividedHornMap i h C).val.finset =
      C.finset.image (fun A => A.finset.max' A.nonempty) := by
  classical
  exact Finset.image_congr (fun A hA => by simp [hornFaceVertex, hC A hA])

private theorem isHornFace_downward (i : α) {A B : NonemptyFiniteChains α}
    (h : A ≤ B) (hB : IsHornFace i B) : IsHornFace i A := by
  obtain ⟨k, hk, hkB⟩ := hB
  exact ⟨k, hk, fun hkA => hkB (h hkA)⟩

private abbrev HornVertices (n : ℕ) := ULift.{u} (Fin (n + 2))

private abbrev HornFaces (n : ℕ) (k : Fin (n + 2)) :=
  {A : NonemptyFiniteChains (HornVertices.{u} n) // IsHornFace (ULift.up k) A}

private def hornIntoNerve (n : ℕ) (k : Fin (n + 2)) :
    (SSet.horn (n + 1) k : SSet.{u}) ⟶ nerve (HornVertices.{u} n) :=
  (SSet.horn (n + 1) k).ι ≫ (SSet.stdSimplex.isoNerve (n + 1)).hom

private instance (n : ℕ) (k : Fin (n + 2)) : Mono (hornIntoNerve.{u} n k) :=
  mono_comp _ _

private theorem horn_iff_omitted_vertex {n d : ℕ} (k : Fin (n + 2))
    (a : (Δ[n + 1] : SSet.{u}) _⦋d⦌) :
    a ∈ (SSet.horn (n + 1) k).obj (op ⦋d⦌) ↔
      ∃ j : HornVertices.{u} n, j ≠ ULift.up k ∧
        j ∉ Set.range (((SSet.stdSimplex.isoNerve (n + 1)).hom.app (op ⦋d⦌)) a).obj := by
  classical
  rw [SSet.mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨j, hj, hne⟩
    refine ⟨ULift.up j, fun h => hne (ULift.up_injective h), ?_⟩
    rintro ⟨i, hi⟩
    rw [SSet.stdSimplex.isoNerve_hom_app_apply] at hi
    exact hj ⟨i, ULift.up_injective hi⟩
  · rintro ⟨⟨j⟩, hne, hj⟩
    refine ⟨j, ?_, fun h => hne (congrArg ULift.up h)⟩
    rintro ⟨i, rfl⟩
    exact hj ⟨i, SSet.stdSimplex.isoNerve_hom_app_apply a i⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_hornNerveLabel_iff {n : ℕ} (k : Fin (n + 2))
    (A : NonemptyFiniteChains (HornVertices.{u} n)) :
    (∃ x : (SSet.horn.{u} (n + 1) k : SSet.{u}).N,
       Set.range (nerveLabel (hornIntoNerve n k) x).simplex.obj = ↑A.finset) ↔
      IsHornFace (ULift.up k) A := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨j, hj, hmiss⟩ := (horn_iff_omitted_vertex k x.simplex.val).mp x.simplex.prop
    exact ⟨j, hj, fun h => hmiss (hx.symm ▸ h)⟩
  · intro hA
    obtain ⟨z, hz⟩ := exists_nondegenerate_nerve_with_vertices A
    let e := SSet.stdSimplex.isoNerve.{u} (n + 1)
    let a := e.inv.app (op ⦋z.dim⦌) z.simplex
    have haa : e.hom.app (op ⦋z.dim⦌) a = z.simplex :=
      congrArg (fun f : _ ⟶ nerve (HornVertices.{u} n) => f.app (op ⦋z.dim⦌) z.simplex) e.inv_hom_id
    have ha : a ∈ (SSet.horn (n + 1) k).obj (op ⦋z.dim⦌) := by
      rw [horn_iff_omitted_vertex, haa, hz]
      exact hA
    let x : (SSet.horn (n + 1) k : SSet.{u}) _⦋z.dim⦌ := ⟨a, ha⟩
    have hx : x ∈ (SSet.horn (n + 1) k : SSet.{u}).nonDegenerate _ :=
      (SSet.nonDegenerate_iff_of_mono (hornIntoNerve n k) x).1 (haa.symm ▸ z.nonDegenerate)
    refine ⟨SSet.N.mk x hx, ?_⟩
    change Set.range (e.hom.app (op ⦋z.dim⦌) a).obj = _
    rw [haa, hz]

private def hornFacesInclusion (n : ℕ) (k : Fin (n + 2)) :
    nerve (HornFaces.{u} n k) ⟶ nerve (NonemptyFiniteChains (HornVertices.{u} n)) :=
  nerveMap (OrderEmbedding.subtype _).monotone.functor

set_option backward.isDefEq.respectTransparency false in
private theorem subdividedHornRange (n : ℕ) (k : Fin (n + 2)) :
    SSet.Subcomplex.range (SSet.sd.map (hornIntoNerve.{u} n k) ≫
        subdivisionNerveComparison (HornVertices.{u} n)) =
      SSet.Subcomplex.range (hornFacesInclusion n k) := by
  ext a c
  change c ∈ Set.range _ ↔ c ∈ Set.range _
  rw [subdivisionIntoNerve_range_iff, exists_hornNerveLabel_iff]
  change _ ↔ c ∈ Set.range ((nerveMap (OrderEmbedding.subtype (IsHornFace (ULift.up k))).monotone.functor).app a)
  rw [nerveMap_orderEmbedding_app_range_iff]
  constructor
  · rintro h _ ⟨j, rfl⟩
    refine ⟨⟨_, isHornFace_downward _ (c.monotone (Fin.le_last j)) h⟩, rfl⟩
  · intro h
    obtain ⟨x, hx⟩ := h (Set.mem_range_self (Fin.last a.unop.len))
    exact hx ▸ x.prop

private instance (n : ℕ) (k : Fin (n + 2)) : Mono (hornFacesInclusion.{u} n k) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  exact (mono_iff_injective _).2 (nerveMap_orderEmbedding_app_injective _ _)

private noncomputable def subdivisionHornIso (n : ℕ) (k : Fin (n + 2)) :
    SSet.sd.obj (SSet.horn (n + 1) k : SSet.{u}) ≅ nerve (HornFaces.{u} n k) := by
  let f := SSet.sd.map (hornIntoNerve.{u} n k) ≫ subdivisionNerveComparison (HornVertices.{u} n)
  have : Mono f := mono_subdivisionIntoNerve _
  exact asIso (Subfunctor.toRange f) ≪≫
    SSet.Subcomplex.toSSetFunctor.mapIso (eqToIso (subdividedHornRange n k)) ≪≫
    (asIso (Subfunctor.toRange (hornFacesInclusion n k))).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem subdivisionHornIso_fac (n : ℕ) (k : Fin (n + 2)) :
    (subdivisionHornIso.{u} n k).hom ≫ hornFacesInclusion n k =
      SSet.sd.map (hornIntoNerve n k) ≫ subdivisionNerveComparison (HornVertices.{u} n) := by
  unfold subdivisionHornIso
  simp only [Iso.trans_hom, Category.assoc, Iso.symm_hom, asIso_hom, asIso_inv]
  change Subfunctor.toRange _ ≫ _ ≫ inv (Subfunctor.toRange (hornFacesInclusion n k)) ≫ _ = _
  have hinv : inv (Subfunctor.toRange (hornFacesInclusion.{u} n k)) ≫
      hornFacesInclusion n k = (SSet.Subcomplex.range (hornFacesInclusion n k)).ι :=
    (IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι _).symm
  have he' {A B : (nerve (NonemptyFiniteChains (HornVertices.{u} n))).Subcomplex} (h : A = B) :
      SSet.Subcomplex.toSSetFunctor.map (eqToHom h) ≫ B.ι = A.ι := by
    subst B
    rw [eqToHom_refl, SSet.Subcomplex.toSSetFunctor.map_id, Category.id_comp]
  rw [hinv, Functor.mapIso_hom, eqToIso.hom, he', Subfunctor.toRange_ι]

private noncomputable def simplexSubdivisionIso (n : ℕ) :
    SSet.sd.obj (Δ[n + 1] : SSet.{u}) ≅ nerve (NonemptyFiniteChains (HornVertices.{u} n)) :=
  letI := subdivisionNerveComparison_isIso (HornVertices.{u} n)
  SSet.sd.mapIso (SSet.stdSimplex.isoNerve (n + 1)) ≪≫
    asIso (subdivisionNerveComparison (HornVertices.{u} n))

set_option backward.isDefEq.respectTransparency false in
private theorem subdivision_horn_ι (n : ℕ) (k : Fin (n + 2)) :
    SSet.sd.map (SSet.horn (n + 1) k).ι ≫ (simplexSubdivisionIso.{u} n).hom =
      (subdivisionHornIso n k).hom ≫ hornFacesInclusion n k := by
  rw [subdivisionHornIso_fac]
  change _ ≫ (SSet.sd.map (SSet.stdSimplex.isoNerve (n + 1)).hom ≫ _) = _
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

private def hornLastVertex (n : ℕ) (k : Fin (n + 2)) :
    HornFaces.{u} n k →o HornVertices.{u} n :=
  (chainLastVertex _).comp (OrderHom.Subtype.val _)

set_option backward.isDefEq.respectTransparency false in
private theorem hornLastVertex_fac (n : ℕ) (k : Fin (n + 2)) :
    subdivisionLastVertex.app (SSet.horn (n + 1) k : SSet.{u}) ≫ hornIntoNerve n k =
      (subdivisionHornIso n k).hom ≫ nerveMap (hornLastVertex n k).monotone.functor := by
  have h := subdivisionLastVertex.naturality (hornIntoNerve.{u} n k)
  change SSet.sd.map (hornIntoNerve.{u} n k) ≫ subdivisionLastVertex.app (nerve (HornVertices.{u} n)) =
    subdivisionLastVertex.app (SSet.horn (n + 1) k : SSet.{u}) ≫ hornIntoNerve n k at h
  rw [← h, subdivisionLastVertex_onNerve, ← Category.assoc, ← subdivisionHornIso_fac,
    Category.assoc]
  rfl

private theorem hornFaceVertex_exists_other (n : ℕ) (k : Fin (n + 2)) :
    ∃ j : HornVertices.{u} n, j ≠ ULift.up k := by
  obtain ⟨j, hj⟩ := exists_ne k
  exact ⟨ULift.up j, fun h => hj (ULift.up_injective h)⟩

private noncomputable def hornSubdivisionExtension (n : ℕ) (k : Fin (n + 2)) :
    NonemptyFiniteChains (NonemptyFiniteChains (HornVertices.{u} n)) →o HornFaces.{u} n k :=
  twiceSubdividedHornMap _ (hornFaceVertex_exists_other n k)

set_option backward.isDefEq.respectTransparency false in
private theorem hornSubdivisionExtension_fac (n : ℕ) (k : Fin (n + 2)) :
    nerveMap (NonemptyFiniteChains.orderHomMap (OrderHom.Subtype.val (IsHornFace (ULift.up k)))).monotone.functor ≫
        nerveMap (hornSubdivisionExtension.{u} n k).monotone.functor ≫ hornFacesInclusion n k =
      nerveMap (NonemptyFiniteChains.orderHomMap (hornLastVertex n k)).monotone.functor := by
  classical
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  refine ComposableArrows.ext (fun j => ?_) (fun _ _ => Subsingleton.elim _ _)
  apply NonemptyFiniteChains.ext
  let A := a.obj j
  change (hornSubdivisionExtension n k
    (A.map (OrderHom.Subtype.val (IsHornFace (ULift.up k))))).val.finset =
      (A.map (hornLastVertex n k)).finset
  rw [hornSubdivisionExtension, twiceSubdividedHornMap_finset_on_horn]
  · simp only [NonemptyFiniteChains.map, Finset.image_image]
    ext x
    simp only [Finset.mem_image]
    rfl
  · intro B hB
    obtain ⟨a, _, rfl⟩ := (A.mem_map_iff _ _).mp hB
    exact a.prop

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every horn in `Ex X` extends to a simplex in `Ex (Ex X)` after the last-vertex comparison. -/
theorem exHornExtension : KanReplacementSpec.exHornExtension.{u} := by
  apply exHornExtension_of_subdivision
  intro n k
  let eH := (subdivisionHornIso.{u} n k)
  let eD := (simplexSubdivisionIso.{u} n)
  let H := HornFaces.{u} n k
  let P := HornVertices.{u} n
  let D := NonemptyFiniteChains P
  let i := (SSet.horn (n + 1) k).ι
  let j := subdivisionLastVertex.app (SSet.horn (n + 1) k : SSet.{u})
  let inc := hornFacesInclusion.{u} n k
  let mapH := subdivisionNerveComparison H
  let mapD := subdivisionNerveComparison D
  let last := subdivisionNerveComparison P
  let f := nerveMap (hornSubdivisionExtension.{u} n k).monotone.functor
  refine ⟨SSet.sd.map eD.hom ≫ mapD ≫ f ≫ eH.inv, ?_⟩
  change SSet.sd.map (SSet.sd.map i) ≫ SSet.sd.map eD.hom ≫ mapD ≫ f ≫ eH.inv =
    SSet.sd.map j
  rw [← cancel_mono (eH.hom ≫ inc)]
  have hD : SSet.sd.map i ≫ eD.hom = eH.hom ≫ inc := subdivision_horn_ι n k
  have hH : eH.hom ≫ inc = SSet.sd.map (hornIntoNerve n k) ≫ last :=
    subdivisionHornIso_fac n k
  have hL : j ≫ hornIntoNerve n k = eH.hom ≫
    nerveMap (hornLastVertex n k).monotone.functor := hornLastVertex_fac n k
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← SSet.sd.map_comp_assoc, hD, SSet.sd.map_comp_assoc]
  have hinat : SSet.sd.map inc ≫ mapD =
      mapH ≫ nerveMap (NonemptyFiniteChains.orderHomMap
        (OrderHom.Subtype.val (IsHornFace (ULift.up k)))).monotone.functor :=
    subdivisionNerveComparison_naturality (OrderHom.Subtype.val (IsHornFace (ULift.up k)))
  rw [reassoc_of% hinat, hornSubdivisionExtension_fac]
  -- Compare in the common nerve after the horn inclusion.
  change _ = SSet.sd.map j ≫ eH.hom ≫ inc
  rw [hH, ← SSet.sd.map_comp_assoc, hL, SSet.sd.map_comp_assoc,
    subdivisionNerveComparison_naturality]

end HornFacePosets

section SubdividedHornPairing

open PartialOrder

variable {V : Type u} [LinearOrder V]

private abbrev Face (V : Type u) [LinearOrder V] := NonemptyFiniteChains V

private abbrev Flag (V : Type u) [LinearOrder V] := NonemptyFiniteChains (Face V)

private def flagOutsideHorn (i : V) (C : Flag V) : Prop :=
  ∃ A ∈ C.finset, ¬ IsHornFace i A

/-- The faces occurring before the first face containing the distinguished vertex. -/
private noncomputable def facesWithoutVertex (i : V) (C : Flag V) : Finset (Face V) := by
  classical
  exact C.finset.filter (fun A => i ∉ A.finset)

private theorem mem_facesWithoutVertex {i : V} {C : Flag V} {A : Face V} :
    A ∈ facesWithoutVertex i C ↔ A ∈ C.finset ∧ i ∉ A.finset := by
  classical
  exact Finset.mem_filter

/-- Moss's pairing inserts the distinguished vertex into the largest face
that omits it. The union is empty if every face contains the vertex. -/
private noncomputable def hornPairingPivot (i : V) (C : Flag V) : Face V := by
  classical
  exact ⟨insert i ((facesWithoutVertex i C).biUnion NonemptyFiniteChains.finset), Finset.insert_nonempty _ _,
    fun a b => le_total a b⟩

private theorem mem_hornPairingPivot {i v : V} {C : Flag V} :
    v ∈ (hornPairingPivot i C).finset ↔
      v = i ∨ ∃ A ∈ facesWithoutVertex i C, v ∈ A.finset := by
  classical
  simp [hornPairingPivot]

private theorem distinguished_mem_hornPairingPivot (i : V) (C : Flag V) :
    i ∈ (hornPairingPivot i C).finset :=
  mem_hornPairingPivot.mpr (.inl rfl)

private theorem hornPairingPivot_comparable (i : V) (C : Flag V) (A : Face V)
    (hA : A ∈ C.finset) : hornPairingPivot i C ≤ A ∨ A ≤ hornPairingPivot i C := by
  by_cases hi : i ∈ A.finset
  · left
    intro v hv
    rcases mem_hornPairingPivot.mp hv with rfl | ⟨B, hB, hvB⟩
    · exact hi
    · obtain ⟨hBC, hiB⟩ := mem_facesWithoutVertex.mp hB
      rcases C.comparable ⟨B, hBC⟩ ⟨A, hA⟩ with h | h
      · exact h hvB
      · exact (hiB (h hi)).elim
  · exact Or.inr (fun v hv => mem_hornPairingPivot.mpr (.inr ⟨A,
      mem_facesWithoutVertex.mpr ⟨hA, hi⟩, hv⟩))

private theorem hornPairingPivot_eq_of_filtered_eq (i : V) {C D : Flag V}
    (h : facesWithoutVertex i C = facesWithoutVertex i D) :
    hornPairingPivot i C = hornPairingPivot i D := by
  apply NonemptyFiniteChains.ext
  classical
  change insert i ((facesWithoutVertex i C).biUnion NonemptyFiniteChains.finset) =
    insert i ((facesWithoutVertex i D).biUnion NonemptyFiniteChains.finset)
  rw [h]

private theorem exists_bad_face_other_than_pivot [Nontrivial V] (i : V) (C : Flag V)
    (hC : flagOutsideHorn i C) :
    ∃ A ∈ C.finset, ¬ IsHornFace i A ∧ A ≠ hornPairingPivot i C := by
  obtain ⟨A, hA, hbad⟩ := hC
  by_cases h : A = hornPairingPivot i C
  · have hbad' : ¬ IsHornFace i (hornPairingPivot i C) := h ▸ hbad
    let B := facesWithoutVertex i C
    have hB : B.Nonempty := by
      obtain ⟨j, hj⟩ := exists_ne i
      by_contra! hn
      exact hbad' ⟨j, hj, fun hj' => by
        rcases mem_hornPairingPivot.mp hj' with he | ⟨A', hA', _⟩
        · exact hj he
        · change A' ∈ B at hA'
          simp [hn] at hA'⟩
    obtain ⟨A', hmax⟩ := Finset.exists_maximal hB
    obtain ⟨hA', hiA'⟩ := mem_facesWithoutVertex.mp hmax.1
    refine ⟨A', hA', ?_, fun he => hiA' (he ▸ distinguished_mem_hornPairingPivot i C)⟩
    rintro ⟨j, hji, hjA'⟩
    apply hbad'
    refine ⟨j, hji, fun hmem => ?_⟩
    rcases mem_hornPairingPivot.mp hmem with he | ⟨D, hD, hjD⟩
    · exact hji he
    · have hDA' : D ≤ A' := by
        rcases C.comparable ⟨D, (mem_facesWithoutVertex.mp hD).1⟩ ⟨A', hA'⟩ with hl | hl
        · exact hl
        · exact hmax.2 hD hl
      exact hjA' (hDA' hjD)
  · exact ⟨A, hA, hbad, h⟩

/-- Insert the pivot in a flag, which preserves membership in the complement of the horn. -/
private noncomputable def insertHornPairingPivot (i : V) (C : Flag V) : Flag V := by
  classical
  refine ⟨insert (hornPairingPivot i C) C.finset, Finset.insert_nonempty _ _, ?_⟩
  intro a b
  rcases Finset.mem_insert.mp a.prop with ha | ha
  · rcases Finset.mem_insert.mp b.prop with hb | hb
    · exact Or.inl (by change a.val ≤ b.val; rw [ha, hb])
    · change a.val ≤ b.val ∨ b.val ≤ a.val
      simpa only [ha] using hornPairingPivot_comparable i C b.val hb
  · rcases Finset.mem_insert.mp b.prop with hb | hb
    · change a.val ≤ b.val ∨ b.val ≤ a.val
      simpa only [hb] using (hornPairingPivot_comparable i C a.val ha).symm
    · exact C.comparable ⟨_, ha⟩ ⟨_, hb⟩

/-- Erase the pivot of a flag in the complement. Another face keeps the flag outside the horn. -/
private noncomputable def eraseHornPairingPivot [Nontrivial V] (i : V) (C : Flag V)
    (hC : flagOutsideHorn i C) : Flag V := by
  classical
  refine ⟨C.finset.erase (hornPairingPivot i C), ?_, ?_⟩
  · obtain ⟨A, hA, _, hne⟩ := exists_bad_face_other_than_pivot i C hC
    exact ⟨A, Finset.mem_erase.mpr ⟨hne, hA⟩⟩
  · exact fun a b => C.comparable ⟨a.val, Finset.mem_of_mem_erase a.prop⟩
      ⟨b.val, Finset.mem_of_mem_erase b.prop⟩

private theorem withoutVertex_insertPivot (i : V) (C : Flag V) :
    facesWithoutVertex i (insertHornPairingPivot i C) = facesWithoutVertex i C := by
  classical
  ext A
  simp only [mem_facesWithoutVertex]
  change (A ∈ insert (hornPairingPivot i C) C.finset ∧ i ∉ A.finset) ↔ _
  rw [Finset.mem_insert]
  constructor
  · rintro ⟨rfl | ha, hia⟩
    · exact (hia (distinguished_mem_hornPairingPivot i C)).elim
    · exact ⟨ha, hia⟩
  · exact fun ⟨ha, hia⟩ => ⟨Or.inr ha, hia⟩

private theorem withoutVertex_erasePivot [Nontrivial V] (i : V) (C : Flag V)
    (hC : flagOutsideHorn i C) :
    facesWithoutVertex i (eraseHornPairingPivot i C hC) = facesWithoutVertex i C := by
  classical
  ext A
  simp only [mem_facesWithoutVertex]
  change (A ∈ C.finset.erase (hornPairingPivot i C) ∧ i ∉ A.finset) ↔ _
  rw [Finset.mem_erase]
  constructor
  · exact fun ⟨⟨_, ha⟩, hia⟩ => ⟨ha, hia⟩
  · refine fun ⟨ha, hia⟩ => ⟨⟨fun he => hia (he ▸ distinguished_mem_hornPairingPivot i C), ha⟩, hia⟩

private def hornFaceNerveInclusion (i : V) :
    nerve {A : Face V // IsHornFace i A} ⟶ nerve (Face V) :=
  nerveMap (OrderEmbedding.subtype _).monotone.functor

private abbrev hornFaceNerveRange (i : V) :=
  SSet.Subcomplex.range (hornFaceNerveInclusion i)

private theorem simplexFlag_outside_iff (i : V) (x : (nerve (Face V)).N) :
    flagOutsideHorn i (nerveFlags (Face V) x) ↔
      x.simplex ∉ (hornFaceNerveRange i).obj (op ⦋x.dim⦌) := by
  classical
  let d := op ⦋x.dim⦌
  change _ ↔ x.simplex ∉ Set.range ((hornFaceNerveInclusion i).app d)
  rw [hornFaceNerveInclusion, nerveMap_orderEmbedding_app_range_iff]
  change (∃ A ∈ (simplexFlag x).finset, ¬ IsHornFace i A) ↔ _
  simp only [← Finset.mem_coe, simplexFlag_vertices]
  constructor
  · rintro ⟨A, ha, hbad⟩ h
    obtain ⟨B, he⟩ := h ha
    exact hbad (he ▸ B.prop)
  · intro h
    by_contra! h'
    apply h
    intro A ha
    exact ⟨⟨A, h' A ha⟩, rfl⟩

private noncomputable def missingHornFlags (i : V) :
    (hornFaceNerveRange i).N ≃o {C : Flag V // flagOutsideHorn i C} where
  toFun a := ⟨nerveFlags (Face V) a.toN, (simplexFlag_outside_iff i a.toN).mpr a.notMem⟩
  invFun C := SSet.Subcomplex.N.mk' ((nerveFlags (Face V)).symm C.val) (by
    rw [← simplexFlag_outside_iff, OrderIso.apply_symm_apply]
    exact C.prop)
  left_inv a := (SSet.Subcomplex.N.ext_iff ..).mpr (OrderIso.symm_apply_apply _ a.toN)
  right_inv C := Subtype.ext (OrderIso.apply_symm_apply _ C.val)
  map_rel_iff' := (nerveFlags (Face V)).le_iff_le

private noncomputable def hornFlagEquiv [Nontrivial V] (i : V) :
    {C : {C : Flag V // flagOutsideHorn i C} // hornPairingPivot i C.val ∉ C.val.finset} ≃
    {C : {C : Flag V // flagOutsideHorn i C} // hornPairingPivot i C.val ∈ C.val.finset} where
  toFun C := by
    classical
    let D := insertHornPairingPivot i C.val
    have hD : flagOutsideHorn i D := by
      obtain ⟨A, hA, hbad⟩ := C.val.prop
      exact ⟨A, Finset.mem_insert_of_mem hA, hbad⟩
    refine ⟨⟨D, hD⟩, ?_⟩
    change hornPairingPivot i D ∈ insert (hornPairingPivot i C.val) C.val.val.finset
    rw [hornPairingPivot_eq_of_filtered_eq i (withoutVertex_insertPivot i C.val)]
    exact Finset.mem_insert_self _ _
  invFun C := by
    classical
    let D := eraseHornPairingPivot i C.val C.val.prop
    have hD : flagOutsideHorn i D := by
      obtain ⟨A, hA, hbad, hne⟩ := exists_bad_face_other_than_pivot i C.val C.val.prop
      exact ⟨A, Finset.mem_erase.mpr ⟨hne, hA⟩, hbad⟩
    refine ⟨⟨D, hD⟩, ?_⟩
    change hornPairingPivot i D ∉ C.val.val.finset.erase (hornPairingPivot i C.val)
    rw [hornPairingPivot_eq_of_filtered_eq i (withoutVertex_erasePivot i C.val C.val.prop)]
    exact Finset.notMem_erase _ _
  left_inv C := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    apply NonemptyFiniteChains.ext
    change (insert (hornPairingPivot i C.val) C.val.val.finset).erase
      (hornPairingPivot i (insertHornPairingPivot i C.val)) = _
    rw [hornPairingPivot_eq_of_filtered_eq i (withoutVertex_insertPivot i C.val),
      Finset.erase_insert C.prop]
  right_inv C := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    apply NonemptyFiniteChains.ext
    change insert (hornPairingPivot i (eraseHornPairingPivot i C.val C.val.prop))
      (C.val.val.finset.erase (hornPairingPivot i C.val)) = _
    rw [hornPairingPivot_eq_of_filtered_eq i (withoutVertex_erasePivot i C.val C.val.prop),
      Finset.insert_erase C.prop]

private noncomputable def subdividedHornPairing [Nontrivial V] (i : V) :
    (hornFaceNerveRange i).Pairing where
  I := {x | hornPairingPivot i (missingHornFlags i x).val ∈ (missingHornFlags i x).val.finset}
  II := {x | hornPairingPivot i (missingHornFlags i x).val ∉ (missingHornFlags i x).val.finset}
  inter := by ext x; simp
  union := by ext x; simp [em]
  p := ((missingHornFlags i).toEquiv.subtypeEquiv (fun _ => Iff.rfl)).trans
    ((hornFlagEquiv i).trans
      ((missingHornFlags i).toEquiv.subtypeEquiv (fun _ => Iff.rfl)).symm)

private theorem subdividedHornPairing_insert [Nontrivial V] (i : V)
    (x : (subdividedHornPairing i).II) :
    (missingHornFlags i ((subdividedHornPairing i).p x).val).val =
      insertHornPairingPivot i (missingHornFlags i x.val).val := by
  change (((missingHornFlags i)
    ((missingHornFlags i).symm
      ((hornFlagEquiv i) ⟨missingHornFlags i x.val, x.prop⟩).val))).val = _
  rw [OrderIso.apply_symm_apply]
  rfl

private theorem subdividedHornPairing_proper [Nontrivial V] (i : V) :
    (subdividedHornPairing i).IsProper := by
  classical
  constructor
  intro x
  apply nerveFlag_uniquelyCodimOne
  · change (missingHornFlags i x.val).val ≤
      (missingHornFlags i ((subdividedHornPairing i).p x).val).val
    rw [subdividedHornPairing_insert]
    exact fun _ ha => Finset.mem_insert_of_mem ha
  · change (missingHornFlags i ((subdividedHornPairing i).p x).val).val.finset.card =
      (missingHornFlags i x.val).val.finset.card + 1
    rw [subdividedHornPairing_insert]
    exact Finset.card_insert_of_notMem x.prop

private theorem subdividedHornPairing_regular [Nontrivial V] (i : V) :
    (subdividedHornPairing i).IsRegular := by
  classical
  let P := subdividedHornPairing i
  let flag (x : P.II) := (missingHornFlags i x.val).val
  let rank (x : P.II) := ((facesWithoutVertex i (flag x)).card, (flag x).finset.card)
  refine { toIsProper := subdividedHornPairing_proper i, wf := ?_ }
  refine Subrelation.wf ?_ (InvImage.wf rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  intro x y h
  have hxy : (flag x).finset ⊆ insert (hornPairingPivot i (flag y)) (flag y).finset := by
    have hle := (missingHornFlags i).monotone h.2.le
    change flag x ≤ (missingHornFlags i (P.p y).val).val at hle
    rw [subdividedHornPairing_insert] at hle
    exact hle
  have hwithout : facesWithoutVertex i (flag x) ⊆ facesWithoutVertex i (flag y) := by
    intro A ha
    obtain ⟨hAx, hni⟩ := mem_facesWithoutVertex.mp ha
    rcases Finset.mem_insert.mp (hxy hAx) with he | hAy
    · exact (hni (he ▸ distinguished_mem_hornPairingPivot i (flag y))).elim
    · exact mem_facesWithoutVertex.mpr ⟨hAy, hni⟩
  obtain hcard | hcard := (Finset.card_le_card hwithout).lt_or_eq
  · exact Prod.Lex.left _ _ hcard
  · have he := Finset.eq_of_subset_of_card_le hwithout hcard.ge
    have hpivot := hornPairingPivot_eq_of_filtered_eq i he
    have hle : (flag x).finset ⊆ (flag y).finset := by
      intro A ha
      rcases Finset.mem_insert.mp (hxy ha) with hA | hA
      · exact (x.prop (hpivot.symm ▸ hA ▸ ha)).elim
      · exact hA
    have hne : (flag x).finset ≠ (flag y).finset := by
      intro hf
      apply h.1
      apply Subtype.ext
      apply (missingHornFlags i).injective
      exact Subtype.ext (NonemptyFiniteChains.ext hf)
    have hr := Finset.card_lt_card (lt_of_le_of_ne hle hne)
    change Prod.Lex (· < ·) (· < ·) (rank x) (rank y)
    simp only [rank, hcard]
    exact Prod.Lex.right _ hr

private theorem anodyne_hornFaceNerveInclusion [Nontrivial V] (i : V) :
    SSet.anodyneExtensions (hornFaceNerveInclusion i) := by
  have hm : Mono (hornFaceNerveInclusion i) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    exact (mono_iff_injective _).2 (nerveMap_orderEmbedding_app_injective _ _)
  have := subdividedHornPairing_regular i
  rw [← Subfunctor.toRange_ι (hornFaceNerveInclusion i)]
  apply (SSet.anodyneExtensions.cancel_left_of_respectsIso _ _).mpr
  exact (subdividedHornPairing i).anodyneExtensions

/-- Subdivision carries each positive-dimensional horn inclusion to an anodyne extension. -/
theorem subdividedHornsAnodyne : KanReplacementSpec.subdividedHornsAnodyne.{u} := by
  intro n k
  apply (SSet.anodyneExtensions.cancel_right_of_respectsIso _
    (simplexSubdivisionIso.{u} n).hom).mp
  rw [subdivision_horn_ι]
  apply (SSet.anodyneExtensions.cancel_left_of_respectsIso _ _).mpr
  exact anodyne_hornFaceNerveInclusion (ULift.up k)

end SubdividedHornPairing

section ExPairingRelations

/-!
On finite subsets of an ordinal, a union-preserving map is specified by the
image of each singleton. Use relations on natural numbers to describe those
images. The equations below are the ordinal calculations in Moss's proof.
-/

private def initialSegmentRelation (k a b : ℕ) : Prop :=
  (a ≤ k ∧ a = b) ∨ (k < a ∧ b ≤ a)

private def expansionRelation (k a b : ℕ) : Prop :=
  (a ≤ k ∧ a = b) ∨ (a = k + 1 ∧ b ≤ k) ∨ (k + 1 < a ∧ b + 1 = a)

private def cofaceRelation (i a b : ℕ) : Prop :=
  (a < i ∧ a = b) ∨ (i ≤ a ∧ a + 1 = b)

private def codegeneracyRelation (i a b : ℕ) : Prop :=
  (a ≤ i ∧ a = b) ∨ (i < a ∧ a = b + 1)

local infixr:75 " ⋆ " => Relation.Comp

private theorem coface_expansionRelation (k a b : ℕ) :
    (cofaceRelation (k + 1) ⋆ expansionRelation k) a b ↔ a = b := by
  unfold Relation.Comp cofaceRelation expansionRelation
  constructor
  · rintro ⟨c, h, h'⟩
    omega
  · rintro rfl
    by_cases h : a ≤ k
    · exact ⟨a, by omega, by omega⟩
    · exact ⟨a + 1, by omega, by omega⟩

private theorem initialSegmentRelation_comp {k l a b : ℕ} (hkl : k ≤ l) :
    (initialSegmentRelation l ⋆ initialSegmentRelation k) a b ↔
      initialSegmentRelation k a b := by
  unfold Relation.Comp initialSegmentRelation
  constructor
  · rintro ⟨c, h, h'⟩
    omega
  · intro h
    exact ⟨a, by omega, h⟩

private theorem initialSegmentRelation_comp' {k l a b : ℕ} (hkl : k ≤ l) :
    (initialSegmentRelation k ⋆ initialSegmentRelation l) a b ↔
      initialSegmentRelation k a b := by
  unfold Relation.Comp initialSegmentRelation
  constructor
  · rintro ⟨c, h, h'⟩
    omega
  · intro h
    exact ⟨b, h, by omega⟩

private theorem initialSegment_coface_low {i k a b : ℕ} (hi : i ≤ k + 1) :
    (initialSegmentRelation k ⋆ cofaceRelation i ⋆ expansionRelation (k + 1) ⋆
      initialSegmentRelation (k + 1)) a b ↔
    (cofaceRelation i ⋆ expansionRelation (k + 1) ⋆ initialSegmentRelation (k + 1)) a b := by
  unfold Relation.Comp initialSegmentRelation cofaceRelation expansionRelation
  constructor
  · rintro ⟨z, hz, x, hx, y, hy, hb⟩
    by_cases ha : a ≤ k
    · exact ⟨x, by omega, y, hy, hb⟩
    · by_cases ha' : a = k + 1
      · exact ⟨a + 1, by omega, y, by omega, hb⟩
      · exact ⟨a + 1, by omega, a, by omega, by omega⟩
  · intro h
    exact ⟨a, by omega, h⟩

private theorem expansion_coface_high {i k a b : ℕ} (hi : k + 1 ≤ i) :
    (cofaceRelation (i + 1) ⋆ expansionRelation k) a b ↔
    (expansionRelation k ⋆ cofaceRelation i) a b := by
  unfold Relation.Comp cofaceRelation expansionRelation
  constructor
  · rintro ⟨x, hx, hxb⟩
    rcases lt_trichotomy a (k + 1) with h | h | h
    · exact ⟨a, by omega, by omega⟩
    · exact ⟨b, by omega, by omega⟩
    · exact ⟨a - 1, by omega, by omega⟩
  · rintro ⟨x, hx, hxb⟩
    by_cases h : a ≤ i
    · exact ⟨a, by omega, by omega⟩
    · exact ⟨a + 1, by omega, by omega⟩

private theorem initialSegment_expansion {h k a b : ℕ} (hk : h ≤ k) :
    (initialSegmentRelation h ⋆ expansionRelation k) a b ↔
    (expansionRelation k ⋆ initialSegmentRelation h) a b := by
  unfold Relation.Comp initialSegmentRelation expansionRelation
  constructor
  · rintro ⟨x, hx, hxb⟩
    rcases lt_trichotomy a (k + 1) with ha | ha | ha
    · exact ⟨a, by omega, by omega⟩
    · exact ⟨b, by omega, by omega⟩
    · exact ⟨a - 1, by omega, by omega⟩
  · rintro ⟨x, hx, hxb⟩
    by_cases ha : a ≤ h
    · exact ⟨a, by omega, by omega⟩
    · rcases lt_trichotomy a (k + 1) with ha' | ha' | ha'
      · exact ⟨b, by omega, by omega⟩
      · exact ⟨a, by omega, by omega⟩
      · by_cases hb : b ≤ k
        · exact ⟨b, by omega, by omega⟩
        · exact ⟨b + 1, by omega, by omega⟩

private theorem initialSegment_coface {i k a b : ℕ} :
    (initialSegmentRelation k ⋆ cofaceRelation i ⋆ initialSegmentRelation k) a b ↔
    (cofaceRelation i ⋆ initialSegmentRelation k) a b := by
  unfold Relation.Comp initialSegmentRelation cofaceRelation
  constructor
  · rintro ⟨x, hx, y, hy, hb⟩
    by_cases hi : i ≤ a
    · exact ⟨a + 1, by omega, by omega⟩
    · exact ⟨a, by omega, by omega⟩
  · intro h
    exact ⟨a, by omega, h⟩

private theorem expansion_eq_codegeneracy {h k a b : ℕ} (hk : h < k) :
    (expansionRelation k ⋆ initialSegmentRelation h) a b ↔
    (codegeneracyRelation k ⋆ initialSegmentRelation h) a b := by
  unfold Relation.Comp initialSegmentRelation expansionRelation codegeneracyRelation
  constructor
  · rintro ⟨x, hx, hxb⟩
    by_cases ha : a ≤ k
    · exact ⟨a, by omega, by omega⟩
    · exact ⟨a - 1, by omega, by omega⟩
  · rintro ⟨x, hx, hxb⟩
    exact ⟨x, by omega, hxb⟩

private theorem two_expansions {k a b : ℕ} :
    (expansionRelation k ⋆ expansionRelation k ⋆ initialSegmentRelation k) a b ↔
    (codegeneracyRelation (k + 1) ⋆ expansionRelation k ⋆ initialSegmentRelation k) a b := by
  unfold Relation.Comp initialSegmentRelation expansionRelation codegeneracyRelation
  constructor
  · rintro ⟨x, hx, y, hy, hb⟩
    rcases lt_trichotomy a (k + 1) with ha | ha | ha
    · exact ⟨a, by omega, a, by omega, by omega⟩
    · exact ⟨a, by omega, y, by omega, hb⟩
    · exact ⟨a - 1, by omega, y, by omega, hb⟩
  · rintro ⟨x, hx, y, hy, hb⟩
    rcases lt_trichotomy a (k + 1) with ha | ha | ha
    · exact ⟨a, by omega, a, by omega, by omega⟩
    · exact ⟨y, by omega, y, by omega, hb⟩
    · exact ⟨a - 1, by omega, y, by omega, hb⟩

private theorem expansion_codegeneracy_low {h k a b : ℕ} (hh : h ≤ k) :
    (expansionRelation (k + 1) ⋆ initialSegmentRelation (k + 1) ⋆ codegeneracyRelation h) a b ↔
    (codegeneracyRelation h ⋆ expansionRelation k ⋆ initialSegmentRelation k) a b := by
  unfold Relation.Comp initialSegmentRelation expansionRelation codegeneracyRelation
  constructor
  · rintro ⟨x, hx, y, hy, hb⟩
    by_cases ha : a ≤ h
    · exact ⟨a, by omega, a, by omega, by omega⟩
    · rcases lt_trichotomy a (k + 2) with ha' | ha' | ha'
      · exact ⟨a - 1, by omega, a - 1, by omega, by omega⟩
      · exact ⟨a - 1, by omega, b, by omega, by omega⟩
      · exact ⟨a - 1, by omega, a - 2, by omega, by omega⟩
  · rintro ⟨x, hx, y, hy, hb⟩
    rcases lt_trichotomy a (k + 2) with ha | ha | ha
    · exact ⟨a, by omega, a, by omega, by omega⟩
    · by_cases hb' : b ≤ h
      · exact ⟨b, by omega, b, by omega, by omega⟩
      · exact ⟨b + 1, by omega, b + 1, by omega, by omega⟩
    · by_cases hb' : b ≤ h
      · exact ⟨a - 1, by omega, b, by omega, by omega⟩
      · exact ⟨a - 1, by omega, b + 1, by omega, by omega⟩

private theorem expansion_codegeneracy_high {h k a b : ℕ} (hk : k ≤ h) :
    (expansionRelation k ⋆ initialSegmentRelation k ⋆ codegeneracyRelation h) a b ↔
    (codegeneracyRelation (h + 1) ⋆ expansionRelation k ⋆ initialSegmentRelation k) a b := by
  unfold Relation.Comp initialSegmentRelation expansionRelation codegeneracyRelation
  constructor
  · rintro ⟨x, hx, y, hy, hb⟩
    by_cases ha : a ≤ h + 1
    · rcases lt_trichotomy a (k + 1) with ha' | ha' | ha'
      · exact ⟨a, by omega, a, by omega, by omega⟩
      · exact ⟨a, by omega, b, by omega, by omega⟩
      · exact ⟨a, by omega, a - 1, by omega, by omega⟩
    · by_cases ha' : a = k + 2
      · exact ⟨a - 1, by omega, b, by omega, by omega⟩
      · exact ⟨a - 1, by omega, a - 2, by omega, by omega⟩
  · rintro ⟨x, hx, y, hy, hb⟩
    rcases lt_trichotomy a (k + 1) with ha | ha | ha
    · exact ⟨a, by omega, a, by omega, by omega⟩
    · exact ⟨b, by omega, b, by omega, by omega⟩
    · by_cases hb' : b ≤ h
      · exact ⟨a - 1, by omega, b, by omega, by omega⟩
      · exact ⟨a - 1, by omega, b + 1, by omega, by omega⟩

open PartialOrder

open private lastVertexOrderHom lastVertexOnPartOrd stdSimplexIsoNerve
  from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.KanReplacement

private structure OrdinalRelation (n m : ℕ) where
  relates : ℕ → ℕ → Prop
  bounded : ∀ {a b}, a ≤ n → relates a b → b ≤ m
  total : ∀ {a}, a ≤ n → ∃ b, relates a b

private def OrdinalRelation.comp {m n p : ℕ} (r : OrdinalRelation m n) (s : OrdinalRelation n p) :
    OrdinalRelation m p where
  relates := r.relates ⋆ s.relates
  bounded ha := fun ⟨_, hr, hs⟩ => s.bounded (r.bounded ha hr) hs
  total ha := by
    obtain ⟨b, hr⟩ := r.total ha
    obtain ⟨c, hs⟩ := s.total (r.bounded ha hr)
    exact ⟨c, b, hr, hs⟩

private noncomputable def OrdinalRelation.orderHom {n m : ℕ} (r : OrdinalRelation n m) :
    NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) →o
      NonemptyFiniteChains (ULift.{u} (Fin (m + 1))) where
  toFun A := by
    classical
    refine ⟨Finset.univ.filter (fun b => ∃ a ∈ A.finset, r.relates a.down.val b.down.val),
      ?_, fun a b => le_total a b⟩
    obtain ⟨a, ha⟩ := A.nonempty
    obtain ⟨b, hb⟩ := r.total (Nat.le_of_lt_succ a.down.isLt)
    exact ⟨⟨⟨b, Nat.lt_succ_of_le (r.bounded (Nat.le_of_lt_succ a.down.isLt) hb)⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hb⟩⟩
  monotone' A B h := by
    classical
    intro b hb
    have ⟨a, ha, hr⟩ := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, h ha, hr⟩

private theorem OrdinalRelation.mem_orderHom {n m : ℕ} (r : OrdinalRelation n m)
    {A : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))} {b : ULift.{u} (Fin (m + 1))} :
    b ∈ (r.orderHom A).finset ↔ ∃ a ∈ A.finset, r.relates a.down.val b.down.val := by
  classical
  change b ∈ Finset.univ.filter (fun c => ∃ a ∈ A.finset, r.relates a.down.val c.down.val) ↔ _
  simp

private theorem OrdinalRelation.orderHom_comp {l n m : ℕ}
    (r : OrdinalRelation l n) (s : OrdinalRelation n m) :
    (r.comp s).orderHom.{u} = s.orderHom.comp r.orderHom := by
  apply OrderHom.ext
  funext A
  apply NonemptyFiniteChains.ext
  ext c
  change c ∈ ((r.comp s).orderHom A).finset ↔ c ∈ (s.orderHom (r.orderHom A)).finset
  simp only [OrdinalRelation.mem_orderHom, OrdinalRelation.comp, Relation.Comp]
  constructor
  · rintro ⟨a, ha, b, hab, hbc⟩
    exact ⟨ULift.up ⟨b, Nat.lt_succ_of_le (r.bounded (Nat.le_of_lt_succ a.down.isLt) hab)⟩,
      ⟨a, ha, hab⟩, hbc⟩
  · rintro ⟨b, ⟨a, ha, hab⟩, hbc⟩
    exact ⟨a, ha, b.down.val, hab, hbc⟩

private noncomputable def OrdinalRelation.simplicialMap {n m : ℕ} (r : OrdinalRelation n m) :
    SimplexCategory.sd.{u}.obj ⦋n⦌ ⟶ SimplexCategory.sd.{u}.obj ⦋m⦌ :=
  PartOrd.nerveFunctor.map (PartOrd.ofHom r.orderHom)

set_option backward.isDefEq.respectTransparency false in
private theorem OrdinalRelation.simplicialMap_comp {l n m : ℕ}
    (r : OrdinalRelation l n) (s : OrdinalRelation n m) :
    (r.comp s).simplicialMap.{u} = r.simplicialMap ≫ s.simplicialMap := by
  unfold OrdinalRelation.simplicialMap
  rw [← PartOrd.nerveFunctor.map_comp, OrdinalRelation.orderHom_comp]
  rfl

private theorem OrdinalRelation.simplicialMap_congr {n m : ℕ} {r s : OrdinalRelation n m}
    (h : ∀ a b, a ≤ n → b ≤ m → (r.relates a b ↔ s.relates a b)) :
    r.simplicialMap.{u} = s.simplicialMap := by
  have he : r.orderHom.{u} = s.orderHom.{u} := by
    apply OrderHom.ext
    funext A
    apply NonemptyFiniteChains.ext
    ext b
    rw [OrdinalRelation.mem_orderHom, OrdinalRelation.mem_orderHom]
    exact exists_congr (fun a => and_congr_right fun _ =>
      h _ _ (Nat.le_of_lt_succ a.down.isLt) (Nat.le_of_lt_succ b.down.isLt))
  unfold OrdinalRelation.simplicialMap
  rw [he]

private def identityOrdinalRelation (n : ℕ) : OrdinalRelation n n where
  relates := Eq
  bounded ha h := h ▸ ha
  total _ := ⟨_, rfl⟩

private theorem identityOrdinalRelation_simplicialMap (n : ℕ) :
    (identityOrdinalRelation n).simplicialMap.{u} = 𝟙 _ := by
  have he : (identityOrdinalRelation n).orderHom.{u} = OrderHom.id := by
    apply OrderHom.ext
    funext A
    apply NonemptyFiniteChains.ext
    ext b
    rw [OrdinalRelation.mem_orderHom]
    constructor
    · rintro ⟨a, ha, hab⟩
      have h : a = b := ULift.down_injective (Fin.ext hab)
      exact h ▸ ha
    · exact fun hb => ⟨b, hb, rfl⟩
  unfold OrdinalRelation.simplicialMap
  rw [he]
  exact PartOrd.nerveFunctor.map_id _

private def filtrationOrdinalRelation (n k : ℕ) : OrdinalRelation n n where
  relates := initialSegmentRelation k
  bounded ha hb := by unfold initialSegmentRelation at hb; omega
  total {a} _ := ⟨a, by unfold initialSegmentRelation; omega⟩

private def expansionOrdinalRelation (n k : ℕ) (hk : k ≤ n) : OrdinalRelation (n + 1) n where
  relates := expansionRelation k
  bounded ha hb := by unfold expansionRelation at hb; omega
  total {a} _ := by
    unfold expansionRelation
    by_cases h : a ≤ k
    · exact ⟨a, by omega⟩
    · exact ⟨a - 1, by omega⟩

private def cofaceOrdinalRelation (n : ℕ) (i : Fin (n + 2)) : OrdinalRelation n (n + 1) where
  relates := cofaceRelation i.val
  bounded ha hb := by unfold cofaceRelation at hb; omega
  total {a} _ := by
    unfold cofaceRelation
    by_cases h : a < i.val
    · exact ⟨a, by omega⟩
    · exact ⟨a + 1, by omega⟩

private def codegeneracyOrdinalRelation (n : ℕ) (i : Fin (n + 1)) : OrdinalRelation (n + 1) n where
  relates := codegeneracyRelation i.val
  bounded ha hb := by
    have := i.isLt
    unfold codegeneracyRelation at hb
    omega
  total {a} _ := by
    unfold codegeneracyRelation
    by_cases h : a ≤ i.val
    · exact ⟨a, by omega⟩
    · exact ⟨a - 1, by omega⟩

private def mapOrdinalRelation {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) : OrdinalRelation n m where
  relates a b := ∃ h : a < n + 1, (f ⟨a, h⟩).val = b
  bounded _ := fun ⟨h, e⟩ => e ▸ Nat.le_of_lt_succ (f ⟨_, h⟩).isLt
  total h := ⟨_, Nat.lt_succ_of_le h, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem mapOrdinalRelation_simplicialMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    (mapOrdinalRelation f).simplicialMap.{u} = SimplexCategory.sd.map f := by
  unfold OrdinalRelation.simplicialMap SimplexCategory.sd
  change PartOrd.nerveFunctor.map _ = PartOrd.nerveFunctor.map _
  congr 1
  apply PartOrd.hom_ext
  apply OrderHom.ext
  funext A
  apply NonemptyFiniteChains.ext
  change (((mapOrdinalRelation f).orderHom A).finset) =
    (A.map (SimplexCategory.toPartOrd.{u}.map f).hom).finset
  ext b
  rw [OrdinalRelation.mem_orderHom, NonemptyFiniteChains.mem_map_iff]
  apply exists_congr
  rintro ⟨a⟩
  apply and_congr_right
  intro _
  change (∃ h : a.val < n + 1, (f ⟨a.val, h⟩).val = b.down.val) ↔ _
  change _ ↔ ULift.up (f a) = b
  exact ⟨fun ⟨_, h⟩ => ULift.down_injective (Fin.ext h),
    fun h => ⟨a.isLt, congrArg (fun t => t.down.val) h⟩⟩

private theorem cofaceOrdinalRelation_simplicialMap {n : ℕ} (i : Fin (n + 2)) :
    (cofaceOrdinalRelation n i).simplicialMap.{u} = SimplexCategory.sd.map (SimplexCategory.δ i) := by
  rw [← mapOrdinalRelation_simplicialMap]
  apply OrdinalRelation.simplicialMap_congr
  intro a b ha hb
  change cofaceRelation i.val a b ↔ ∃ h : a < n + 1, (SimplexCategory.δ i ⟨a, h⟩).val = b
  let h := Nat.lt_succ_of_le ha
  suffices cofaceRelation i.val a b ↔ (i.succAbove ⟨a, h⟩).val = b by
    exact this.trans ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩
  unfold Fin.succAbove cofaceRelation
  split <;> simp_all [Fin.lt_def]

private theorem codegeneracyOrdinalRelation_simplicialMap {n : ℕ} (i : Fin (n + 1)) :
    (codegeneracyOrdinalRelation n i).simplicialMap.{u} =
      SimplexCategory.sd.map (SimplexCategory.σ i) := by
  rw [← mapOrdinalRelation_simplicialMap]
  apply OrdinalRelation.simplicialMap_congr
  intro a b ha hb
  change codegeneracyRelation i.val a b ↔ ∃ h : a < n + 2, (SimplexCategory.σ i ⟨a, h⟩).val = b
  let h := Nat.lt_succ_of_le ha
  suffices codegeneracyRelation i.val a b ↔ (i.predAbove ⟨a, h⟩).val = b by
    exact this.trans ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩
  unfold Fin.predAbove codegeneracyRelation
  split
  · rename_i hc
    change i.val < a at hc
    change (a ≤ i.val ∧ a = b) ∨ (i.val < a ∧ a = b + 1) ↔ a - 1 = b
    omega
  · rename_i hc
    change ¬ i.val < a at hc
    change (a ≤ i.val ∧ a = b) ∨ (i.val < a ∧ a = b + 1) ↔ a = b
    omega

/-- The initial-segment filtration map on a subdivided simplex. -/
private noncomputable abbrev filtrationMap (n k : ℕ) :=
  (filtrationOrdinalRelation n k).simplicialMap.{u}

/-- The expansion map accompanying one step of the initial-segment filtration. -/
private noncomputable abbrev expansionMap (n k : ℕ) (hk : k ≤ n) :=
  (expansionOrdinalRelation n k hk).simplicialMap.{u}

private theorem expansionMap_congr {n k l : ℕ} (h : k = l) (hk : k ≤ n) (hl : l ≤ n) :
    expansionMap.{u} n k hk = expansionMap n l hl := by
  subst l
  rfl

private theorem filtrationMap_eq_id (n k : ℕ) (hk : n ≤ k) :
    filtrationMap.{u} n k = 𝟙 _ := by
  rw [← identityOrdinalRelation_simplicialMap]
  apply OrdinalRelation.simplicialMap_congr
  intro a b ha hb
  change initialSegmentRelation k a b ↔ a = b
  unfold initialSegmentRelation
  omega

private theorem filtrationMap_comp {n k l : ℕ} (hkl : k ≤ l) :
    filtrationMap.{u} n l ≫ filtrationMap n k = filtrationMap n k := by
  rw [← OrdinalRelation.simplicialMap_comp]
  apply OrdinalRelation.simplicialMap_congr
  exact fun a b _ _ => initialSegmentRelation_comp (a := a) (b := b) hkl

private theorem filtrationMap_comp' {n k l : ℕ} (hkl : k ≤ l) :
    filtrationMap.{u} n k ≫ filtrationMap n l = filtrationMap n k := by
  rw [← OrdinalRelation.simplicialMap_comp]
  apply OrdinalRelation.simplicialMap_congr
  exact fun a b _ _ => initialSegmentRelation_comp' (a := a) (b := b) hkl

private theorem coface_expansionMap {n k : ℕ} (hk : k ≤ n) :
    SimplexCategory.sd.{u}.map (SimplexCategory.δ ⟨k + 1, by omega⟩) ≫ expansionMap n k hk =
      𝟙 _ := by
  rw [← cofaceOrdinalRelation_simplicialMap, ← OrdinalRelation.simplicialMap_comp,
    ← identityOrdinalRelation_simplicialMap]
  apply OrdinalRelation.simplicialMap_congr
  exact fun a b _ _ => coface_expansionRelation k a b

private theorem filtration_coface_low {n k : ℕ} (hk : k + 1 ≤ n)
    (i : Fin (n + 2)) (hi : i.val ≤ k + 1) :
    filtrationMap.{u} n k ≫ SimplexCategory.sd.map (SimplexCategory.δ i) ≫
        expansionMap n (k + 1) hk ≫ filtrationMap n (k + 1) =
      SimplexCategory.sd.map (SimplexCategory.δ i) ≫
        expansionMap n (k + 1) hk ≫ filtrationMap n (k + 1) := by
  rw [← cofaceOrdinalRelation_simplicialMap]
  simp only [← OrdinalRelation.simplicialMap_comp]
  apply OrdinalRelation.simplicialMap_congr
  exact fun _ _ _ _ => initialSegment_coface_low hi

private theorem expansionMap_coface_high {n k : ℕ} (hk : k ≤ n) (i : Fin (n + 2))
    (hi : k + 1 ≤ i.val) :
    SimplexCategory.sd.{u}.map (SimplexCategory.δ i.succ) ≫ expansionMap (n + 1) k (by omega) =
      expansionMap n k hk ≫ SimplexCategory.sd.map (SimplexCategory.δ i) := by
  simp only [← cofaceOrdinalRelation_simplicialMap, ← OrdinalRelation.simplicialMap_comp]
  apply OrdinalRelation.simplicialMap_congr
  exact fun _ _ _ _ => expansion_coface_high hi

private theorem filtration_expansionMap {n k h : ℕ} (hk : k ≤ n) (hh : h ≤ k) :
    filtrationMap.{u} (n + 1) h ≫ expansionMap n k hk =
      expansionMap n k hk ≫ filtrationMap n h := by
  simp only [← OrdinalRelation.simplicialMap_comp]
  apply OrdinalRelation.simplicialMap_congr
  exact fun _ _ _ _ => initialSegment_expansion hh

private theorem filtration_coface {n k : ℕ} (i : Fin (n + 2)) :
    filtrationMap.{u} n k ≫ SimplexCategory.sd.map (SimplexCategory.δ i) ≫ filtrationMap (n + 1) k =
      SimplexCategory.sd.map (SimplexCategory.δ i) ≫ filtrationMap (n + 1) k := by
  simp only [← cofaceOrdinalRelation_simplicialMap, ← OrdinalRelation.simplicialMap_comp]
  apply OrdinalRelation.simplicialMap_congr
  exact fun _ _ _ _ => initialSegment_coface

private theorem expansionMap_eq_codegeneracy {n k h : ℕ} (hk : k ≤ n) (hh : h < k) :
    expansionMap.{u} n k hk ≫ filtrationMap n h =
      SimplexCategory.sd.map (SimplexCategory.σ ⟨k, by omega⟩) ≫ filtrationMap n h := by
  simp only [← codegeneracyOrdinalRelation_simplicialMap, ← OrdinalRelation.simplicialMap_comp]
  apply OrdinalRelation.simplicialMap_congr
  exact fun _ _ _ _ => expansion_eq_codegeneracy hh

private theorem expansionMap_twice {n k : ℕ} (hk : k ≤ n) :
    expansionMap.{u} (n + 1) k (by omega) ≫ expansionMap n k hk ≫ filtrationMap n k =
      SimplexCategory.sd.map (SimplexCategory.σ ⟨k + 1, by omega⟩) ≫
        expansionMap n k hk ≫ filtrationMap n k := by
  simp only [← codegeneracyOrdinalRelation_simplicialMap, ← OrdinalRelation.simplicialMap_comp]
  apply OrdinalRelation.simplicialMap_congr
  exact fun _ _ _ _ => two_expansions

private theorem expansionMap_codegeneracy_low {n k : ℕ} (hk : k ≤ n)
    (i : Fin (n + 1)) (hi : i.val ≤ k) :
    expansionMap.{u} (n + 1) (k + 1) (by omega) ≫ filtrationMap (n + 1) (k + 1) ≫
        SimplexCategory.sd.map (SimplexCategory.σ i) =
      SimplexCategory.sd.map (SimplexCategory.σ i.castSucc) ≫ expansionMap n k hk ≫
        filtrationMap n k := by
  simp only [← codegeneracyOrdinalRelation_simplicialMap, ← OrdinalRelation.simplicialMap_comp]
  apply OrdinalRelation.simplicialMap_congr
  exact fun _ _ _ _ => expansion_codegeneracy_low hi

private theorem expansionMap_codegeneracy_high {n k : ℕ} (hk : k ≤ n)
    (i : Fin (n + 1)) (hi : k ≤ i.val) :
    expansionMap.{u} (n + 1) k (by omega) ≫ filtrationMap (n + 1) k ≫
        SimplexCategory.sd.map (SimplexCategory.σ i) =
      SimplexCategory.sd.map (SimplexCategory.σ i.succ) ≫ expansionMap n k hk ≫
        filtrationMap n k := by
  simp only [← codegeneracyOrdinalRelation_simplicialMap, ← OrdinalRelation.simplicialMap_comp]
  apply OrdinalRelation.simplicialMap_congr
  exact fun _ _ _ _ => expansion_codegeneracy_high hi

private abbrev ExSimplex (X : SSet.{u}) (n : ℕ) :=
  SimplexCategory.sd.{u}.obj ⦋n⦌ ⟶ X

private abbrev exSimplexHom {X : SSet.{u}} {n : ℕ} (a : (SSet.ex.obj X) _⦋n⦌) :
    ExSimplex X n :=
  a.down

private theorem exSimplexHom_map {X : SSet.{u}} {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (a : (SSet.ex.obj X) _⦋m⦌) :
    exSimplexHom ((SSet.ex.obj X).map f.op a) =
      SimplexCategory.sd.map f ≫ exSimplexHom a :=
  rfl

private def exFiltration {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n) (k : ℕ) : Prop :=
  filtrationMap n k ≫ a = a

private theorem exFiltration_top {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n) :
    exFiltration a n := by
  unfold exFiltration
  rw [filtrationMap_eq_id n n le_rfl, Category.id_comp]

private theorem exFiltration_mono {X : SSet.{u}} {n k l : ℕ} {a : ExSimplex X n}
    (h : k ≤ l) (ha : exFiltration a k) : exFiltration a l := by
  unfold exFiltration at ha ⊢
  calc
    filtrationMap n l ≫ a = filtrationMap n l ≫ filtrationMap n k ≫ a :=
      congrArg (fun b => filtrationMap n l ≫ b) ha.symm
    _ = a := by rw [← Category.assoc, filtrationMap_comp h, ha]

private noncomputable def exComplexity {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n) : ℕ := by
  classical
  exact Nat.find (show ∃ k, exFiltration a k from ⟨n, exFiltration_top a⟩)

private theorem exComplexity_spec {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n) :
    exFiltration a (exComplexity a) := by
  classical
  exact Nat.find_spec _

private theorem exComplexity_le {X : SSet.{u}} {n k : ℕ} (a : ExSimplex X n) :
    exComplexity a ≤ k ↔ exFiltration a k := by
  classical
  exact ⟨fun h => exFiltration_mono h (exComplexity_spec a), fun h => Nat.find_min' _ h⟩

private theorem exComplexity_le_dim {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n) :
    exComplexity a ≤ n :=
  (exComplexity_le a).2 (exFiltration_top a)

private theorem exComplexity_face {X : SSet.{u}} {n : ℕ} (a : ExSimplex X (n + 1))
    (i : Fin (n + 2)) :
    exComplexity (SimplexCategory.sd.map (SimplexCategory.δ i) ≫ a) ≤ exComplexity a := by
  let k := exComplexity a
  apply (exComplexity_le _).2
  unfold exFiltration
  have hk : filtrationMap (n + 1) k ≫ a = a := exComplexity_spec a
  calc
    _ = (filtrationMap n k ≫ SimplexCategory.sd.map (SimplexCategory.δ i) ≫
      filtrationMap (n + 1) k) ≫ a := by
        simp only [Category.assoc, hk]
        rfl
    _ = _ := by rw [filtration_coface, Category.assoc, hk]

private noncomputable def exExpand {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n) :
    ExSimplex X (n + 1) :=
  expansionMap n (exComplexity a) (exComplexity_le_dim a) ≫ a

private theorem exExpand_face {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n) :
    SimplexCategory.sd.map (SimplexCategory.δ ⟨exComplexity a + 1, by
      have := exComplexity_le_dim a
      omega⟩) ≫ exExpand a = a := by
  unfold exExpand
  rw [← Category.assoc, coface_expansionMap, Category.id_comp]

private theorem exExpand_complexity {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n) :
    exComplexity (exExpand a) = exComplexity a := by
  apply le_antisymm
  · apply (exComplexity_le _).2
    unfold exFiltration exExpand
    rw [← Category.assoc, filtration_expansionMap (exComplexity_le_dim a) le_rfl,
      Category.assoc, exComplexity_spec a]
  · have h := exComplexity_face (exExpand a) ⟨exComplexity a + 1, by
      have := exComplexity_le_dim a
      omega⟩
    rwa [exExpand_face] at h

private def IsExNondegenerate {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n) : Prop :=
  (ULift.up a : (SSet.ex.obj X) _⦋n⦌) ∈ (SSet.ex.obj X).nonDegenerate n

set_option backward.isDefEq.respectTransparency false in
private theorem not_isExNondegenerate_iff {X : SSet.{u}} {n : ℕ} {a : ExSimplex X (n + 1)} :
    ¬ IsExNondegenerate a ↔ ∃ (i : Fin (n + 1)) (b : ExSimplex X n),
      a = SimplexCategory.sd.map (SimplexCategory.σ i) ≫ b := by
  classical
  unfold IsExNondegenerate
  rw [← SSet.mem_degenerate_iff_notMem_nonDegenerate, SSet.degenerate_eq_iUnion_range_σ]
  simp only [Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, ⟨b⟩, hb⟩
    exact ⟨i, b, (congrArg ULift.down hb).symm⟩
  · rintro ⟨i, b, rfl⟩
    exact ⟨i, ULift.up b, rfl⟩

private theorem exExpand_of_degenerate {X : SSet.{u}} {n : ℕ} (a : ExSimplex X (n + 1))
    (ha : ¬ IsExNondegenerate a) : ¬ IsExNondegenerate (exExpand a) := by
  obtain ⟨i, b, hb⟩ := not_isExNondegenerate_iff.mp ha
  let k := exComplexity a
  have hk : k ≤ n + 1 := exComplexity_le_dim a
  have ha' : filtrationMap (n + 1) k ≫ a = a := exComplexity_spec a
  apply not_isExNondegenerate_iff.mpr
  have he : exExpand a =
      expansionMap (n + 1) k hk ≫ filtrationMap (n + 1) k ≫
        SimplexCategory.sd.map (SimplexCategory.σ i) ≫ b := by
    rw [← hb, ha']
    rfl
  by_cases hi : i.val < k
  · obtain ⟨l, hl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have hh : l ≤ n := by omega
    have hi' : i.val ≤ l := by omega
    refine ⟨i.castSucc, expansionMap n l hh ≫ filtrationMap n l ≫ b, ?_⟩
    rw [he, expansionMap_congr hl hk (by omega), hl]
    simpa only [Category.assoc] using
      congrArg (fun f => f ≫ b) (expansionMap_codegeneracy_low hh i hi')
  · have hk' : k ≤ n := by omega
    refine ⟨i.succ, expansionMap n k hk' ≫ filtrationMap n k ≫ b, ?_⟩
    rw [he]
    simpa only [Category.assoc] using
      congrArg (fun f => f ≫ b) (expansionMap_codegeneracy_high hk' i (by omega))

private theorem exExpand_twice_degenerate {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n) :
    ¬ IsExNondegenerate (exExpand (exExpand a)) := by
  let k := exComplexity a
  have hk : k ≤ n := exComplexity_le_dim a
  have ha : filtrationMap n k ≫ a = a := exComplexity_spec a
  apply not_isExNondegenerate_iff.mpr
  refine ⟨⟨k + 1, by omega⟩, expansionMap n k hk ≫ a, ?_⟩
  have he : exExpand (exExpand a) =
      expansionMap (n + 1) k (by omega) ≫ expansionMap n k hk ≫ a := by
    change expansionMap (n + 1) (exComplexity (exExpand a)) _ ≫
      expansionMap n k hk ≫ a = _
    rw [expansionMap_congr (exExpand_complexity a) _ (by omega)]
  rw [he]
  have h := congrArg (fun f => f ≫ a) (expansionMap_twice hk)
  simpa only [Category.assoc, ha] using h

private def IsExExpansion {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n) : Prop :=
  match n with
  | 0 => False
  | n + 1 => ∃ b : ExSimplex X n, exExpand b = a

private theorem exExpand_injective {X : SSet.{u}} {n : ℕ} :
    Function.Injective (exExpand (X := X) (n := n)) := by
  intro a b h
  have he : exComplexity a = exComplexity b := by
    rw [← exExpand_complexity a, ← exExpand_complexity b, h]
  have hi : (⟨exComplexity a + 1, by have := exComplexity_le_dim a; omega⟩ : Fin (n + 2)) =
      ⟨exComplexity b + 1, by have := exComplexity_le_dim b; omega⟩ :=
    Fin.ext (congrArg (· + 1) he)
  calc
    a = SimplexCategory.sd.map (SimplexCategory.δ _) ≫ exExpand a := (exExpand_face a).symm
    _ = SimplexCategory.sd.map (SimplexCategory.δ _) ≫ exExpand b := by rw [hi, h]
    _ = b := exExpand_face b

private theorem exExpand_face_low {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n)
    (i : Fin (n + 2)) (hk : 0 < exComplexity a) (hi : i.val ≤ exComplexity a) :
    exComplexity (SimplexCategory.sd.map (SimplexCategory.δ i) ≫ exExpand a) < exComplexity a := by
  let k := exComplexity a
  obtain ⟨l, hl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hkn : l + 1 ≤ n := hl ▸ exComplexity_le_dim a
  have hif : i.val ≤ l + 1 := by omega
  have hspec : filtrationMap n (l + 1) ≫ a = a := by
    rw [← hl]
    exact exComplexity_spec a
  have hb : exComplexity (SimplexCategory.sd.map (SimplexCategory.δ i) ≫ exExpand a) ≤ l := by
    apply (exComplexity_le _).2
    unfold exFiltration exExpand
    rw [expansionMap_congr hl (exComplexity_le_dim a) hkn]
    simpa only [Category.assoc, hspec] using
      congrArg (fun f => f ≫ a) (filtration_coface_low hkn i hif)
  omega

private theorem exExpand_face_high {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n)
    (i : Fin (n + 2)) (hi : exComplexity a + 2 ≤ i.val) :
    let b := SimplexCategory.sd.map (SimplexCategory.δ i) ≫ exExpand a
    IsExExpansion b ∨ ¬ IsExNondegenerate b := by
  cases n with
  | zero =>
    have := exComplexity_le_dim a
    have := i.isLt
    omega
  | succ n =>
    let k := exComplexity a
    have hk : k ≤ n := by
      have := i.isLt
      omega
    let j := i.pred (by intro h; subst i; simp at hi)
    have hj : k + 1 ≤ j.val := by
      change k + 2 ≤ i.val at hi
      change k + 1 ≤ i.val - 1
      omega
    let c := SimplexCategory.sd.map (SimplexCategory.δ j) ≫ a
    have hface : SimplexCategory.sd.map (SimplexCategory.δ i) ≫ exExpand a =
        expansionMap n k hk ≫ c := by
      have he : j.succ = i := Fin.succ_pred _ _
      unfold exExpand
      change _ ≫ expansionMap (n + 1) k _ ≫ _ = _
      rw [← Category.assoc]
      conv_lhs => rw [← he, expansionMap_coface_high hk j hj]
      exact Category.assoc _ _ _
    dsimp only
    rw [hface]
    have hc := exComplexity_face a j
    change exComplexity c ≤ k at hc
    rcases hc.lt_or_eq with hlt | heq
    · right
      have h := congrArg (fun f => f ≫ c) (expansionMap_eq_codegeneracy hk hlt)
      have hf : filtrationMap n (exComplexity c) ≫ c = c := exComplexity_spec c
      apply not_isExNondegenerate_iff.mpr
      refine ⟨⟨k, by omega⟩, c, ?_⟩
      simpa only [Category.assoc, hf] using h
    · left
      refine ⟨c, ?_⟩
      unfold exExpand
      rw [expansionMap_congr heq _ hk]

private theorem exExpand_unique_face {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n)
    (hk : 0 < exComplexity a) (ha : IsExNondegenerate a) (hI : ¬ IsExExpansion a)
    (i : Fin (n + 2)) (hi : SimplexCategory.sd.map (SimplexCategory.δ i) ≫ exExpand a = a) :
    i.val = exComplexity a + 1 := by
  by_cases hlo : i.val ≤ exComplexity a
  · have h := exExpand_face_low a i hk hlo
    rw [hi] at h
    exact (lt_irrefl _ h).elim
  · by_contra hne
    rcases exExpand_face_high a i (by omega) with h | h
    · exact hI (hi ▸ h)
    · exact h (hi.symm ▸ ha)

private theorem exExpand_nondegenerate {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n)
    (hk : 0 < exComplexity a) (ha : IsExNondegenerate a) (hI : ¬ IsExExpansion a) :
    IsExNondegenerate (exExpand a) := by
  by_contra hd
  obtain ⟨j, b, hb⟩ := not_isExNondegenerate_iff.mp hd
  let i : Fin (n + 2) := ⟨exComplexity a + 1, by have := exComplexity_le_dim a; omega⟩
  let f := SimplexCategory.δ i ≫ SimplexCategory.σ j
  have hf : SimplexCategory.sd.map f ≫ b = a := by
    change SimplexCategory.sd.map (SimplexCategory.δ i ≫ SimplexCategory.σ j) ≫ b = a
    rw [SimplexCategory.sd.map_comp, Category.assoc, ← hb]
    exact exExpand_face a
  have hm : Mono f := by
    refine (SSet.ex.obj X).mono_of_nonDegenerate ⟨ULift.up a, ha⟩ f (ULift.up b) ?_
    exact congrArg ULift.up hf
  have hba : b = a := by rwa [SimplexCategory.eq_id_of_mono f, SimplexCategory.sd.map_id,
    Category.id_comp] at hf
  have both (l : Fin (n + 2)) (hl : SimplexCategory.δ l ≫ SimplexCategory.σ j = 𝟙 _) :
      l.val = exComplexity a + 1 := by
    apply exExpand_unique_face a hk ha hI l
    rw [hb, ← Category.assoc, ← SimplexCategory.sd.map_comp, hl, SimplexCategory.sd.map_id,
      Category.id_comp, hba]
  have h₀ := both j.castSucc SimplexCategory.δ_comp_σ_self
  have h₁ := both j.succ SimplexCategory.δ_comp_σ_succ
  change j.val = exComplexity a + 1 at h₀
  change j.val + 1 = exComplexity a + 1 at h₁
  omega

private theorem filtrationMap_zero (n : ℕ) :
    filtrationMap.{u} n 0 =
      PartOrd.nerveFunctor.map (PartOrd.ofHom
        ((initialSegment ⦋n⦌).comp (lastVertexOrderHom ⦋n⦌))) := by
  unfold filtrationMap OrdinalRelation.simplicialMap
  congr 1
  apply PartOrd.hom_ext
  apply OrderHom.ext
  apply funext
  change ∀ A : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))), _
  intro A
  apply NonemptyFiniteChains.ext
  ext (b : ULift.{u} (Fin (n + 1)))
  change b ∈ ((filtrationOrdinalRelation n 0).orderHom A).finset ↔
    b ∈ Finset.univ.filter (· ≤ A.finset.max' A.nonempty)
  rw [OrdinalRelation.mem_orderHom]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, filtrationOrdinalRelation]
  constructor
  · rintro ⟨a, ha, h⟩
    have hba : b ≤ a := by
      change b.down.val ≤ a.down.val
      unfold initialSegmentRelation at h
      omega
    exact hba.trans (Finset.le_max' _ _ ha)
  · intro hb
    refine ⟨A.finset.max' A.nonempty, Finset.max'_mem _ _, ?_⟩
    change b.down.val ≤ (A.finset.max' A.nonempty).down.val at hb
    unfold initialSegmentRelation
    omega

private noncomputable def standardLastVertex (n : ℕ) :
    SimplexCategory.sd.{u}.obj ⦋n⦌ ⟶ (Δ[n] : SSet.{u}) :=
  PartOrd.nerveFunctor.map (lastVertexOnPartOrd.app ⦋n⦌) ≫ stdSimplexIsoNerve.inv.app ⦋n⦌

private noncomputable def standardInitialSegment (n : ℕ) :
    (Δ[n] : SSet.{u}) ⟶ SimplexCategory.sd.{u}.obj ⦋n⦌ :=
  stdSimplexIsoNerve.hom.app ⦋n⦌ ≫ PartOrd.nerveFunctor.map (PartOrd.ofHom (initialSegment ⦋n⦌))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem standardInitialSegment_comp (n : ℕ) :
    standardInitialSegment.{u} n ≫ standardLastVertex n = 𝟙 _ := by
  have hsec : PartOrd.ofHom (initialSegment.{u} ⦋n⦌) ≫ lastVertexOnPartOrd.app ⦋n⦌ =
      𝟙 (SimplexCategory.toPartOrd.{u}.obj ⦋n⦌) := by
    apply PartOrd.hom_ext
    apply OrderHom.ext
    funext x
    exact lastVertex_initialSegment ⦋n⦌ x
  unfold standardInitialSegment standardLastVertex
  rw [Category.assoc, ← Category.assoc (PartOrd.nerveFunctor.map _),
    ← PartOrd.nerveFunctor.map_comp, hsec, PartOrd.nerveFunctor.map_id, Category.id_comp]
  exact (stdSimplexIsoNerve.app ⦋n⦌).hom_inv_id

set_option backward.isDefEq.respectTransparency false in
private theorem standardLastVertex_comp (n : ℕ) :
    standardLastVertex.{u} n ≫ standardInitialSegment n = filtrationMap n 0 := by
  unfold standardLastVertex standardInitialSegment
  rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← PartOrd.nerveFunctor.map_comp, filtrationMap_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exUnit_onSimplex {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) :
    exSimplexHom ((exUnit.app X).app (op ⦋n⦌) x) =
      standardLastVertex n ≫ SSet.yonedaEquiv.symm x := by
  let f := SSet.yonedaEquiv.symm x
  have h := (SSet.sdExAdjunction.homEquiv _ _).symm_apply_eq.mp (exUnit_adjunction f)
  have h' := congrArg (fun t : (Δ[n] : SSet.{u}) ⟶ SSet.ex.obj X =>
    (SSet.yonedaEquiv t).down) h
  change (SSet.yonedaEquiv (f ≫ exUnit.app X)).down = _ at h'
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
  have hformula := Presheaf.uliftYonedaAdjunction_homEquiv_app.{0}
    (L := SSet.stdSimplex.{u}.leftKanExtension SimplexCategory.sd.{u})
    (α := SSet.stdSimplex.{u}.leftKanExtensionUnit SimplexCategory.sd.{u})
    (P := (Δ[n] : SSet.{u})) (subdivisionLastVertex.app (Δ[n] : SSet.{u}) ≫ f)
    (Z := op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  have h'' := congrArg ULift.down hformula
  change (SSet.yonedaEquiv ((SSet.sdExAdjunction.homEquiv _ _) _)).down =
    SSet.stdSimplex.sdIso.inv.app ⦋n⦌ ≫
      SSet.sd.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) ≫
        subdivisionLastVertex.app (Δ[n] : SSet.{u}) ≫ f at h''
  simp only [Equiv.symm_apply_apply, SSet.sd.map_id] at h''
  have hfac : SSet.stdSimplex.sdIso.inv.app ⦋n⦌ ≫
      subdivisionLastVertex.{u}.app (Δ[n] : SSet.{u}) = standardLastVertex n :=
    Functor.descOfIsLeftKanExtension_fac_app SSet.sd SSet.stdSimplex.sdIso.inv _ _ _
  exact h'.trans (h''.trans ((reassoc_of% hfac) f))

set_option backward.isDefEq.respectTransparency false in
private theorem exUnit_range_iff_complexity_zero {X : SSet.{u}} {n : ℕ}
    (a : (SSet.ex.obj X) _⦋n⦌) :
    a ∈ Set.range ((exUnit.app X).app (op ⦋n⦌)) ↔ exComplexity (exSimplexHom a) = 0 := by
  rw [← Nat.le_zero, exComplexity_le]
  unfold exFiltration
  rw [← standardLastVertex_comp]
  constructor
  · rintro ⟨x, rfl⟩
    rw [exUnit_onSimplex, Category.assoc, standardInitialSegment_comp_assoc]
  · intro h
    let f := standardInitialSegment n ≫ exSimplexHom a
    refine ⟨SSet.yonedaEquiv f, ULift.down_injective ?_⟩
    change exSimplexHom ((exUnit.app X).app (op ⦋n⦌) (SSet.yonedaEquiv f)) = exSimplexHom a
    rw [exUnit_onSimplex]
    exact (congrArg (fun g => standardLastVertex n ≫ g)
      (SSet.yonedaEquiv.symm_apply_apply f)).trans ((Category.assoc ..).symm.trans h)

private noncomputable abbrev exUnitRange (X : SSet.{u}) := SSet.Subcomplex.range (exUnit.app X)

private theorem exOutside_positive {X : SSet.{u}} (x : (exUnitRange X).N) :
    0 < exComplexity (exSimplexHom x.simplex) := by
  exact Nat.pos_of_ne_zero fun h =>
    x.notMem ((exUnit_range_iff_complexity_zero x.simplex).mpr h)

private theorem exNotMem_of_positive {X : SSet.{u}} {n : ℕ} (a : ExSimplex X n)
    (ha : 0 < exComplexity a) :
    (ULift.up a : (SSet.ex.obj X) _⦋n⦌) ∉ (exUnitRange X).obj (op ⦋n⦌) := by
  exact fun hm => ha.ne' ((exUnit_range_iff_complexity_zero (ULift.up a)).mp hm)

private def exTypeI {X : SSet.{u}} : Set (exUnitRange X).N :=
  {x | IsExExpansion (exSimplexHom x.simplex)}

private def exTypeII {X : SSet.{u}} : Set (exUnitRange X).N :=
  {x | ¬ IsExExpansion (exSimplexHom x.simplex)}

private noncomputable def exTypeII_partner {X : SSet.{u}} (x : exTypeII (X := X)) :
    exTypeI (X := X) := by
  let a := exSimplexHom x.val.simplex
  have hp := exOutside_positive x.val
  have hnd : IsExNondegenerate (exExpand a) := exExpand_nondegenerate a hp x.val.nonDegenerate x.prop
  have hpos : 0 < exComplexity (exExpand a) := by
    rw [exExpand_complexity]
    exact hp
  exact ⟨SSet.Subcomplex.N.mk (ULift.up (exExpand a)) hnd (exNotMem_of_positive _ hpos),
    ⟨a, rfl⟩⟩

private theorem exTypeII_partner_dim {X : SSet.{u}} (x : exTypeII (X := X)) :
    (exTypeII_partner x).val.dim = x.val.dim + 1 := rfl

private theorem exTypeII_partner_simplex {X : SSet.{u}} (x : exTypeII (X := X)) :
    exSimplexHom (exTypeII_partner x).val.simplex = exExpand (exSimplexHom x.val.simplex) := rfl

private noncomputable def exExpandPacked {X : SSet.{u}} (x : (SSet.ex.obj X).S) :
    (SSet.ex.obj X).S :=
  SSet.S.mk (ULift.up (exExpand (exSimplexHom x.simplex)))

private theorem exExpandPacked_injective (X : SSet.{u}) :
    Function.Injective (exExpandPacked (X := X)) := by
  intro x y h
  have hd : x.dim + 1 = y.dim + 1 := SSet.S.dim_eq_of_eq h
  obtain ⟨n, a, rfl⟩ := x.mk_surjective
  obtain ⟨m, b, rfl⟩ := y.mk_surjective
  obtain rfl : n = m := Nat.add_right_cancel hd
  have h' : SSet.S.mk (X := SSet.ex.obj X) (ULift.up (exExpand (exSimplexHom a))) =
      SSet.S.mk (X := SSet.ex.obj X) (ULift.up (exExpand (exSimplexHom b))) := h
  have hab := congrArg ULift.down ((SSet.S.ext_iff ..).mp h')
  exact (SSet.S.ext_iff ..).mpr (ULift.down_injective (exExpand_injective hab))

private theorem exTypeII_partner_injective {X : SSet.{u}} :
    Function.Injective (exTypeII_partner (X := X)) := by
  intro x y h
  apply Subtype.ext
  apply (SSet.Subcomplex.N.eq_iff_sMk_eq ..).mpr
  apply exExpandPacked_injective X
  exact congrArg (fun z : exTypeI (X := X) => z.val.toS) h

private theorem exTypeII_partner_surjective {X : SSet.{u}} :
    Function.Surjective (exTypeII_partner (X := X)) := by
  rintro ⟨y, hy⟩
  obtain ⟨n, a, ha₁, ha₂, rfl⟩ := SSet.Subcomplex.N.mk_surjective y
  cases n with
  | zero => exact (False.elim hy)
  | succ n =>
    obtain ⟨b, hb⟩ := hy
    change exExpand b = exSimplexHom a at hb
    have ha : IsExNondegenerate (exExpand b) := hb.symm ▸ ha₁
    have hb₁ : IsExNondegenerate b := by
      cases n with
      | zero =>
        unfold IsExNondegenerate
        rw [SSet.nonDegenerate_zero]
        trivial
      | succ n => exact Classical.not_not.mp (fun h => exExpand_of_degenerate b h ha)
    have hb₂ : ¬ IsExExpansion b := by
      intro h
      cases n with
      | zero => exact h
      | succ n =>
        obtain ⟨c, hc⟩ := h
        exact exExpand_twice_degenerate c (hc.symm ▸ ha)
    have hpos := exOutside_positive (SSet.Subcomplex.N.mk a ha₁ ha₂)
    change 0 < exComplexity (exSimplexHom a) at hpos
    rw [← hb, exExpand_complexity] at hpos
    let x : exTypeII (X := X) := ⟨SSet.Subcomplex.N.mk (ULift.up b) hb₁
      (exNotMem_of_positive b hpos), hb₂⟩
    refine ⟨x, Subtype.ext ((SSet.Subcomplex.N.eq_iff_sMk_eq ..).mpr ?_)⟩
    apply (SSet.S.ext_iff ..).mpr
    exact ULift.down_injective hb

private noncomputable def exUnitPairing (X : SSet.{u}) : (exUnitRange X).Pairing where
  I := exTypeI
  II := exTypeII
  inter := by ext x; simp [exTypeI, exTypeII]
  union := by ext x; simp [exTypeI, exTypeII, em]
  p := Equiv.ofBijective exTypeII_partner ⟨exTypeII_partner_injective, exTypeII_partner_surjective⟩

private theorem exUnitPairing_proper (X : SSet.{u}) : (exUnitPairing X).IsProper := by
  constructor
  intro x
  let a := exSimplexHom x.val.simplex
  change SSet.S.IsUniquelyCodimOneFace
    (SSet.S.mk (X := SSet.ex.obj X) (ULift.up a))
    (SSet.S.mk (X := SSet.ex.obj X) (ULift.up (exExpand a)))
  apply (SSet.S.IsUniquelyCodimOneFace.iff _ _).mpr
  let i : Fin (x.val.dim + 2) := ⟨exComplexity a + 1, by have := exComplexity_le_dim a; omega⟩
  refine ⟨i, congrArg ULift.up (exExpand_face a), fun j hj => Fin.ext ?_⟩
  exact exExpand_unique_face a (exOutside_positive x.val) x.val.nonDegenerate x.prop j
    (congrArg ULift.down hj)

private theorem exTypeII_other_face {X : SSet.{u}} {n : ℕ}
    (a b : ExSimplex X n) (hk : 0 < exComplexity b)
    (ha : IsExNondegenerate a) (hII : ¬ IsExExpansion a) (hne : a ≠ b)
    (i : Fin (n + 2)) (he : SimplexCategory.sd.map (SimplexCategory.δ i) ≫ exExpand b = a) :
    exComplexity a < exComplexity b := by
  have hne' : i.val ≠ exComplexity b + 1 := by
    intro h
    have hi : i = ⟨exComplexity b + 1, by have := exComplexity_le_dim b; omega⟩ := Fin.ext h
    rw [hi, exExpand_face] at he
    exact hne he.symm
  by_cases hlo : i.val ≤ exComplexity b
  · rw [← he]
    exact exExpand_face_low b i hk hlo
  · rcases exExpand_face_high b i (by omega) with hi | hi
    · exact (hII (he ▸ hi)).elim
    · exact (hi (he.symm ▸ ha)).elim

set_option backward.isDefEq.respectTransparency false in
private theorem exUnitPairing_regular (X : SSet.{u}) : (exUnitPairing X).IsRegular := by
  let P := exUnitPairing X
  let rank (x : P.II) := (x.val.dim, exComplexity (exSimplexHom x.val.simplex))
  have hp := exUnitPairing_proper X
  refine { toIsProper := hp, wf := ?_ }
  refine Subrelation.wf ?_ (InvImage.wf rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  intro x y h
  rcases h.dim_le.lt_or_eq with hlt | heq
  · exact Prod.Lex.left _ _ hlt
  · have h' := h.2.le
    have hx : x.val.dim = y.val.dim := heq
    have hne := h.1
    obtain ⟨n, a, ha₁, ha₂, ha₃⟩ := SSet.Subcomplex.N.mk_surjective x.val
    obtain ⟨m, b, hb₁, hb₂, hb₃⟩ := SSet.Subcomplex.N.mk_surjective y.val
    have hnm : n = m := by
      rw [ha₃, hb₃] at hx
      exact hx
    subst m
    have haI : ¬ IsExExpansion (exSimplexHom a) := by
      have t := x.prop
      change ¬ IsExExpansion (exSimplexHom x.val.simplex) at t
      rwa [ha₃] at t
    have hbI : ¬ IsExExpansion (exSimplexHom b) := by
      have t := y.prop
      change ¬ IsExExpansion (exSimplexHom y.val.simplex) at t
      rwa [hb₃] at t
    let a' : P.II := ⟨SSet.Subcomplex.N.mk a ha₁ ha₂, haI⟩
    let b' : P.II := ⟨SSet.Subcomplex.N.mk b hb₁ hb₂, hbI⟩
    have hxa : x = a' := Subtype.ext ha₃
    have hyb : y = b' := Subtype.ext hb₃
    rw [hxa, hyb] at hne h' ⊢
    obtain ⟨f, hf, hmap⟩ := SSet.N.le_iff_exists_mono.mp (SSet.Subcomplex.N.le_iff.mp h')
    obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono f
    have hab : exSimplexHom a ≠ exSimplexHom b := by
      intro h
      obtain rfl : a = b := ULift.down_injective h
      exact hne rfl
    have hpos : 0 < exComplexity (exSimplexHom b) := exOutside_positive b'.val
    have hm : SimplexCategory.sd.map (SimplexCategory.δ i) ≫ exExpand (exSimplexHom b) =
        exSimplexHom a := congrArg ULift.down hmap
    exact Prod.Lex.right _ (exTypeII_other_face _ _ hpos ha₁ haI hab i hm)

open KTheoryFoundations.Topology MorphismProperty in
/-- The last-vertex comparison is a realized weak equivalence through its
presentation by sequential horn attachments. -/
theorem exUnitWeakEquivalence : KanReplacementSpec.exUnitWeakEquivalence.{u} := by
  intro X
  have := mono_exUnit_app X
  let P := exUnitPairing X
  have : P.IsRegular := exUnitPairing_regular X
  let cells := P.rankFunction.relativeCellComplex
  have hCells : transfiniteCompositionsOfShape
      (coproducts.{u} SSet.modelCategoryQuillen.J.{u}).pushouts ℕ (exUnitRange X).ι :=
    ⟨cells.transfiniteCompositionOfShape' (fun s =>
      SSet.modelCategoryQuillen.horn_ι_mem_J _ s.i.index)⟩
  have hRange := weakEquivalence_realizedHornAttachments (by
    intro n i
    obtain ⟨r, hr, ⟨H⟩⟩ := realizedHorn_deformationRetraction n i
    exact ⟨r, hr, H.toHomotopy, fun t x => H.eq_fst t ⟨x, rfl⟩⟩) _ hCells
  change TopologyModelSpec.IsWeakEquivalence (realization.map (exUnit.app X)).hom
  rw [← Subfunctor.toRange_ι (exUnit.app X), Functor.map_comp]
  exact (whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_comp _ _
    (P202.Topology.homeomorph_weakHomotopyEquivalence
      (TopCat.homeoOfIso (realization.mapIso (asIso (Subfunctor.toRange (exUnit.app X))))))
    ((whiteheadCompatibility _).mp hRange))

end ExPairingRelations

section FilteredLifting

open SSet.modelCategoryQuillen

private theorem finiteSourceLiftsAtStage {D : ℕ ⥤ SSet.{u}} {c : Cocone D}
    (hc : IsColimit c) {A : SSet.{u}} [SSet.Finite A] (f : A ⟶ c.pt) :
    ∃ (n : ℕ) (g : A ⟶ D.obj n), g ≫ c.ι.app n = f := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  exact IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u} hc f

private theorem finiteSourceEqualAtStage {D : ℕ ⥤ SSet.{u}} {c : Cocone D}
    (hc : IsColimit c) {A : SSet.{u}} [SSet.Finite A] {n : ℕ}
    (f g : A ⟶ D.obj n) (h : f ≫ c.ι.app n = g ≫ c.ι.app n) :
    ∃ (m : ℕ) (a : n ⟶ m), f ≫ D.map a = g ≫ D.map a := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  exact IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u} hc f g h

/-- Right lifting against a finite simplicial inclusion is preserved by sequential colimits. -/
private theorem hasLiftingProperty_of_sequence {A B : SSet.{u}}
    [SSet.Finite A] [SSet.Finite B] (i : A ⟶ B)
    {D E : ℕ ⥤ SSet.{u}} {c : Cocone D} {d : Cocone E}
    (hc : IsColimit c) (hd : IsColimit d) (p : D ⟶ E) (q : c.pt ⟶ d.pt)
    (hq : ∀ n, c.ι.app n ≫ q = p.app n ≫ d.ι.app n)
    (hp : ∀ n, HasLiftingProperty i (p.app n)) : HasLiftingProperty i q := by
  constructor
  intro f g sq
  obtain ⟨a, fa, hfa⟩ := finiteSourceLiftsAtStage hc f
  obtain ⟨b, gb, hgb⟩ := finiteSourceLiftsAtStage hd g
  let n := max a b
  let u : a ⟶ n := homOfLE (le_max_left a b)
  let v : b ⟶ n := homOfLE (le_max_right a b)
  let fn := fa ≫ D.map u
  let gn := gb ≫ E.map v
  have hfn : fn ≫ c.ι.app n = f := by
    dsimp [fn]
    rw [Category.assoc, c.w, hfa]
  have hgn : gn ≫ d.ι.app n = g := by
    dsimp [gn]
    rw [Category.assoc, d.w, hgb]
  have hw : (fn ≫ p.app n) ≫ d.ι.app n = (i ≫ gn) ≫ d.ι.app n := by
    rw [Category.assoc, ← hq, ← Category.assoc, hfn, sq.w, Category.assoc, hgn]
  obtain ⟨m, a', hm⟩ := finiteSourceEqualAtStage hd _ _ hw
  have sq' : CommSq (fn ≫ D.map a') i (p.app m) (gn ≫ E.map a') :=
    ⟨by
      rw [Category.assoc, p.naturality, ← Category.assoc, hm, Category.assoc]⟩
  have := hp m
  exact ⟨⟨{
    l := sq'.lift ≫ c.ι.app m
    fac_left := by rw [← Category.assoc, sq'.fac_left, Category.assoc, c.w, hfn]
    fac_right := by rw [Category.assoc, hq, ← Category.assoc, sq'.fac_right,
      Category.assoc, d.w, hgn] }⟩⟩

/-- Kan fibrations are closed under sequential colimits in simplicial sets. -/
theorem fibration_colimMap {D E : ℕ ⥤ SSet.{u}} (p : D ⟶ E)
    (hp : ∀ n, Fibration (p.app n)) : Fibration (colimMap p) := by
  rw [fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact hasLiftingProperty_of_sequence _ (colimit.isColimit D) (colimit.isColimit E)
    p _ (fun n => by simp) (fun n => (fibration_iff _).1 (hp n) _ (horn_ι_mem_J _ _))


/-- Right lifting against horns is preserved by `Ex` whenever every subdivided horn
lifts against the original map. -/
theorem fibration_ex_of_subdivided_horns {X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ (n : ℕ) (k : Fin (n + 2)),
      HasLiftingProperty (SSet.sd.map (SSet.horn (n + 1) k).ι) p) :
    Fibration (SSet.ex.map p) := by
  rw [fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact (SSet.sdExAdjunction.hasLiftingProperty_iff _ _).mp (h n k)

private noncomputable def exSequenceCocone (j : 𝟭 SSet.{u} ⟶ SSet.ex.{u}) (X : SSet.{u}) :
    Cocone ((exSequence j).flip.obj X) :=
  ((evaluation _ _).obj X).mapCocone (colimit.cocone (exSequence j))

private noncomputable def exSequenceCoconeIsColimit (j : 𝟭 SSet.{u} ⟶ SSet.ex.{u})
    (X : SSet.{u}) :
    IsColimit (exSequenceCocone j X) :=
  isColimitOfPreserves ((evaluation _ _).obj X) (colimit.isColimit (exSequence j))

/-- If `Ex` preserves Kan fibrations, its sequential iteration does as well.
This reduction uses finite presentability of both sides of every horn inclusion. -/
theorem fibration_exSequence_colimit (j : 𝟭 SSet.{u} ⟶ SSet.ex.{u})
    (h : ∀ {X Y : SSet.{u}} (p : X ⟶ Y), Fibration p → Fibration (SSet.ex.map p))
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : Fibration p) :
    Fibration ((colimit (exSequence j)).map p) := by
  have stageFibration (n : ℕ) : Fibration ((exIterate n).map p) := by
    induction n with
    | zero => exact hp
    | succ n ih =>
        rw [exIterate]
        exact h _ ih
  have hlift (n : ℕ) (k : Fin (n + 2)) :
      HasLiftingProperty (SSet.horn (n + 1) k).ι ((colimit (exSequence j)).map p) :=
    hasLiftingProperty_of_sequence _ (exSequenceCoconeIsColimit j X)
      (exSequenceCoconeIsColimit j Y) ((exSequence j).flip.map p) _
      (fun m => ((colimit.ι (exSequence j) m).naturality p).symm)
      (fun m => (SSet.modelCategoryQuillen.fibration_iff _).1 (stageFibration m) _
        (horn_ι_mem_J _ _))
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact hlift n k

@[reassoc]
private theorem exSequenceCocone_succ (j : 𝟭 SSet.{u} ⟶ SSet.ex.{u})
    (X : SSet.{u}) (n : ℕ) :
    j.app ((exIterate n).obj X) ≫ (exSequenceCocone j X).ι.app (n + 1) =
      (exSequenceCocone j X).ι.app n := by
  have h := (exSequenceCocone j X).w (homOfLE (Nat.le_add_right n 1))
  change ((exSequence j).map (homOfLE (Nat.le_add_right n 1))).app X ≫ _ = _ at h
  simp only [exSequence, Functor.ofSequence_map_homOfLE_succ] at h
  change (𝟙 _ ≫ j.app ((exIterate n).obj X)) ≫ _ = _ at h
  simpa only [Category.id_comp] using h

set_option backward.isDefEq.respectTransparency false in
/-- A horn extension in two consecutive iterates makes the sequential colimit a Kan complex. -/
theorem kanComplex_exSequence_colimit (j : 𝟭 SSet.{u} ⟶ SSet.ex.{u})
    (h : ∀ (X : SSet.{u}) (n : ℕ) (k : Fin (n + 2))
      (f : (SSet.horn (n + 1) k : SSet.{u}) ⟶ SSet.ex.obj X),
        ∃ g : Δ[n + 1] ⟶ SSet.ex.obj (SSet.ex.obj X),
          (SSet.horn (n + 1) k).ι ≫ g = f ≫ j.app (SSet.ex.obj X))
    (X : SSet.{u}) : SSet.KanComplex ((colimit (exSequence j)).obj X) := by
  change Fibration (terminal.from _)
  have hlift (n : ℕ) (k : Fin (n + 2)) :
      HasLiftingProperty (SSet.horn (n + 1) k).ι
        (terminal.from ((colimit (exSequence j)).obj X)) := by
    constructor
    intro f g _
    let c := exSequenceCocone j X
    obtain ⟨m, a, ha⟩ := finiteSourceLiftsAtStage (exSequenceCoconeIsColimit j X) f
    let Xₘ := (exIterate m).obj X
    change _ ⟶ Xₘ at a
    obtain ⟨b, hb⟩ := h Xₘ n k (a ≫ j.app Xₘ)
    exact ⟨⟨{
      l := b ≫ c.ι.app (m + 2)
      fac_left := calc
        _ = ((SSet.horn (n + 1) k).ι ≫ b) ≫ c.ι.app (m + 2) := (Category.assoc ..).symm
        _ = ((a ≫ j.app Xₘ) ≫ j.app (SSet.ex.obj Xₘ)) ≫ c.ι.app (m + 2) :=
          congrArg (fun t => t ≫ c.ι.app (m + 2)) hb
        _ = (a ≫ j.app Xₘ) ≫ c.ι.app (m + 1) := by
          exact Category.assoc _ _ _ |>.trans
            (congrArg _ (exSequenceCocone_succ j X (m + 1)))
        _ = f := by
          exact Eq.trans (Category.assoc _ _ _)
            (Eq.trans (congrArg (fun t => a ≫ t) (exSequenceCocone_succ j X m)) ha)
      fac_right := Subsingleton.elim _ _ }⟩⟩
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact hlift n k

end FilteredLifting

section RealizedSequentialColimits

open KTheoryFoundations.Topology

private theorem exSequence_map_succ (j : 𝟭 SSet.{u} ⟶ SSet.ex.{u}) (X : SSet.{u})
    (n : ℕ) :
    ((exSequence j).flip.obj X).map (homOfLE (Nat.le_add_right n 1)) =
      j.app ((exIterate n).obj X) := by
  change ((exSequence j).map (homOfLE (Nat.le_add_right n 1))).app X = _
  simp only [exSequence, Functor.ofSequence_map_homOfLE_succ]
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
private theorem exSequence_map_mono (X : SSet.{u}) {i j : ℕ} (a : i ⟶ j) :
    Mono (((exSequence exUnit).flip.obj X).map a) := by
  have hle := leOfHom a
  rw [Subsingleton.elim a (homOfLE hle)]
  clear a
  induction j, hle using Nat.le_induction with
  | base =>
      rw [show homOfLE (show i ≤ i from le_rfl) = 𝟙 i from Subsingleton.elim _ _,
        ((exSequence exUnit).flip.obj X).map_id]
      infer_instance
  | succ n hin ih =>
      rw [← homOfLE_comp hin (Nat.le_add_right n 1), Functor.map_comp, exSequence_map_succ]
      have := mono_exUnit_app (exIterate n |>.obj X)
      exact mono_comp (((exSequence exUnit).flip.obj X).map (homOfLE hin)) _

set_option backward.isDefEq.respectTransparency false in
/-- If the comparison into `Ex` is a weak equivalence, so is the comparison
into its sequential colimit. -/
theorem exInfinityUnitWeakEquivalence_of_exUnitWeakEquivalence
    (h : KanReplacementSpec.exUnitWeakEquivalence.{u}) (X : SSet.{u}) :
    KanReplacementSpec.IsWeakEquivalence (exInfinityUnit.app X) := by
  apply weakEquivalence_realizedColimit_stageZero (exSequenceCoconeIsColimit exUnit X)
    (fun _ _ a => exSequence_map_mono X a)
  intro n
  induction n with
  | zero =>
      rw [show homOfLE (Nat.zero_le 0) = 𝟙 0 from Subsingleton.elim _ _,
        ((exSequence exUnit).flip.obj X).map_id]
      change IsWeakEquivalence (realization.map (𝟙 X)).hom
      rw [realization.map_id]
      exact (whiteheadCompatibility _).2 (P202.Topology.homeomorph_weakHomotopyEquivalence
        (Homeomorph.refl _))
  | succ n ih =>
      rw [← homOfLE_comp (Nat.zero_le n) (Nat.le_add_right n 1), Functor.map_comp,
        exSequence_map_succ]
      change IsWeakEquivalence (realization.map
        (((exSequence exUnit).flip.obj X).map (homOfLE (Nat.zero_le n)) ≫
          exUnit.app ((exIterate n).obj X))).hom
      rw [realization.map_comp]
      exact (whiteheadCompatibility _).2 (P202.Topology.weakHomotopyEquivalence_comp _ _
        ((whiteheadCompatibility _).1 ih) ((whiteheadCompatibility _).1 (h _)))

end RealizedSequentialColimits

/-- The actual sequential replacement produces a Kan complex on every simplicial set. -/
theorem exInfinityKan (X : SSet.{u}) : SSet.KanComplex (exInfinity.obj X) :=
  kanComplex_exSequence_colimit exUnit exHornExtension X

/-- The actual sequential replacement preserves finite limits. -/
theorem exInfinityPreservesFiniteLimits : PreservesFiniteLimits exInfinity.{u} :=
  exSequence_colimit_preservesFiniteLimits exUnit

open SSet.modelCategoryQuillen in
/-- The subdivided horn lifting property implies preservation of all Kan fibrations by `Ex`. -/
theorem exPreservesFibrations {X Y : SSet.{u}} (f : X ⟶ Y) (hf : Fibration f) :
    Fibration (SSet.ex.map f) := by
  apply fibration_ex_of_subdivided_horns f
  intro n k
  exact subdividedHornsAnodyne n k f ((HomotopicalAlgebra.fibration_iff _).mp hf)

open SSet.modelCategoryQuillen in
/-- The sequential replacement preserves Kan fibrations over arbitrary bases. -/
theorem exInfinityPreservesFibrations {X Y : SSet.{u}} (f : X ⟶ Y) (hf : Fibration f) :
    Fibration (exInfinity.map f) :=
  fibration_exSequence_colimit exUnit exPreservesFibrations f hf

/-- The weak equivalence into one `Ex` stage suffices for the comparison into
the colimit, completing the replacement properties. -/
theorem functorialKanReplacement_of_exUnitWeakEquivalence
    (hweak : KanReplacementSpec.exUnitWeakEquivalence.{u}) :
    KanReplacementSpec.functorialKanReplacement.{u} :=
  ⟨exInfinityKan, exInfinityUnitWeakEquivalence_of_exUnitWeakEquivalence hweak,
    exInfinityPreservesFiniteLimits, exInfinityPreservesFibrations⟩

/-- The sequential colimit of `Ex` gives the specified functorial Kan replacement. -/
theorem functorialKanReplacement : KanReplacementSpec.functorialKanReplacement.{u} :=
  functorialKanReplacement_of_exUnitWeakEquivalence exUnitWeakEquivalence

end KTheoryFoundations.Homotopy
