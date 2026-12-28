import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HOrbitWFS
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitFactor
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HKanQuillen
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory MorphismProperty HomotopicalAlgebra Limits Opposite
open SSet.modelCategoryQuillen (I J)
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial.OrbitWFS
open Factor
open private liftMono seeInj transitive from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitPushout
open private stageMono from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitFactor

variable {G : Type u} [Group G] {C : Type (u+1)} [Category.{u} C]
  (E : Orbit G → C ⥤ SSet.{u}) (T : Orbit G → SSet.{u} ⥤ C)

private abbrev cells (P : MorphismProperty C) :=
  (coproducts.{u} P).pushouts.transfiniteCompositionsOfShape ℕ

private theorem ordinaryWeak (M : ModelCategory SSet.{u}) (h : Spec.IsKanQuillen M)
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : J.rlp.llp f) : Spec.realizationWeak f := by
  let _ := M
  have he : fibrations SSet.{u} = J.rlp := by ext; exact h.2.1 _
  rw [← he, llp_eq_of_wfs (trivialCofibrations _) _] at hf
  exact (h.1 _).mp hf.2

private theorem cancelWeak (M : ModelCategory SSet.{u}) (h : Spec.IsKanQuillen M)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : weak E f) (hfg : weak E (f ≫ g)) :
    weak E g := by
  let _ := M
  intro A
  have t := (h.1 _).mpr (hfg A)
  rw [Functor.map_comp] at t
  exact (h.1 _).mp ((weakEquivalences _).of_precomp _ _ ((h.1 _).mpr (hf A)) t)

private theorem build (M : ModelCategory SSet.{u}) (h : Spec.IsKanQuillen M)
    (hb : conclusion boundaries T E) (hj : conclusion horns T E)
    (test : ∀ A, cells (generators horns T) ≤ J.rlp.llp.inverseImage (E A)) :
    systems E T := by
  let _ := M
  have b : (generators boundaries T).rlp = fib E ⊓ weak E := by
    ext X Y p
    rw [hb.2 p]
    have e (A : Orbit G) : I.rlp ((E A).map p) ↔
        J.rlp ((E A).map p) ∧ Spec.realizationWeak ((E A).map p) := by
      rw [← h.2.2]
      exact and_congr (h.2.1 _) (h.1 _)
    constructor
    · intro hp
      have a (A) := (e A).mp (by rintro _ _ _ ⟨n⟩; exact hp A n)
      exact ⟨fun A => (a A).1, fun A => (a A).2⟩
    · exact fun hp A n => (e A).mpr ⟨hp.1 A,hp.2 A⟩ _ ⟨n⟩
  have j : (generators horns T).rlp = fib E := by
    ext X Y p
    rw [hj.2 p]
    constructor
    · intro hp A U V i hi
      simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hi
      obtain ⟨n,⟨k⟩⟩ := hi
      exact hp A ⟨n,k⟩
    · exact fun hp A k => hp A _ (SSet.modelCategoryQuillen.horn_ι_mem_J (k.1+1) k.2)
  have ib : cells (generators boundaries T) ≤ cof E := by
    unfold cof
    rw [← b]
    exact transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp _ _
  have ij : cells (generators horns T) ≤ (fib E).llp := by
    rw [← j]
    exact transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp _ _
  -- Boundary injectives lift against all ordinary monos. Transfer the
  -- horn lifts back along the tensor adjunction in the factorization test.
  have hornsLift : fib E ⊓ weak E ≤ (generators horns T).rlp := by
    intro X Y p hp
    apply (hj.2 p).mpr
    intro A k
    have ht : I.rlp ((E A).map p) := (h.2.2 _).mp
      ⟨(h.2.1 _).mpr (hp.1 A), (h.1 _).mpr (hp.2 A)⟩
    rw [← SSet.rlp_monomorphisms] at ht
    exact ht _ (SSet.modelCategoryQuillen.J_le_monomorphisms _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (k.1+1) k.2))
  have good : cells (generators horns T) ≤ cof E ⊓ weak E :=
    fun _ _ i hi => ⟨fun _ _ p hp => ij i hi p (j ▸ hornsLift p hp),
      fun A => ordinaryWeak M h _ (test A i hi)⟩
  have lift : cof E ⊓ weak E ≤ (fib E).llp := by
    intro X Y f hf
    let d := hj.1.some.factorizationData f
    have wp : weak E d.p := cancelWeak E M h d.i d.p (good _ d.hi).2 (d.fac.symm ▸ hf.2)
    have : HasLiftingProperty f d.p := hf.1 _ ⟨j ▸ d.hp, wp⟩
    exact of_retract (RetractArrow.ofLeftLiftingProperty d.fac) (ij _ d.hi)
  have : HasFunctorialFactorization (cof E) (fib E ⊓ weak E) :=
    ⟨⟨hb.1.some.ofLE ib b.le⟩⟩
  have : HasFunctorialFactorization (cof E ⊓ weak E) (fib E) :=
    ⟨⟨hj.1.some.ofLE good j.le⟩⟩
  have : (fib E ⊓ weak E).IsStableUnderRetracts := by rw [← b]; infer_instance
  have : (fib E).IsStableUnderRetracts := by rw [← j]; infer_instance
  have eq : cof E ⊓ weak E = (generators horns T).rlp.llp := by
    refine le_antisymm (by rw [j]; exact lift) ?_
    intro X Y f hf
    let d := hj.1.some.factorizationData f
    have := hf _ d.hp
    have w : weak E f := by
      intro A
      apply (h.1 _).mp
      exact of_retract ((RetractArrow.ofLeftLiftingProperty d.fac).map (E A))
        ((h.1 _).mpr ((good _ d.hi).2 A))
    rw [j] at hf
    exact ⟨fun _ _ p hp => hf p hp.1,w⟩
  have : (cof E ⊓ weak E).IsStableUnderRetracts := by rw [eq]; infer_instance
  have : (cof E).IsStableUnderRetracts := by unfold cof; infer_instance
  exact ⟨.mk' _ _ (fun i p hi hp => hi p hp),
    .mk' _ _ (fun i p hi hp => lift i hi p hp), good, lift⟩

-- A map from a transitive orbit into a disjoint union lands in a single summand.
private theorem fixedSums (K : Orbit G) (D : Type u) :
    PreservesColimitsOfShape (Discrete D) (Cells.test K) := by
  have h (F : D → GSSet G) : PreservesColimit (Discrete.functor F) (Cells.test K) := by
    apply preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct F)
    apply evaluationJointlyReflectsColimits
    intro n
    let ev := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj n
    let U := Action.forget SSet.{u} G ⋙ ev
    have hc := isColimitOfHasCoproductOfPreservesColimit U F
    let V := Cells.test K ⋙ ev
    apply (isColimitMapCoconeCofanMkEquiv V F (Sigma.ι F)).symm _
    apply Nonempty.some
    rw [← Cofan.isColimit_cofanTypes_iff]
    apply CofanTypes.isColimit_mk
    · intro z
      obtain ⟨i,x,hx⟩ := Cofan.inj_jointly_surjective_of_isColimit hc (z.val (base K.subgroup))
      obtain ⟨y,hy⟩ := liftMono (Sigma.ι F i) (Cofan.inj_injective_of_isColimit hc i)
        z (q := base K.subgroup) ⟨x,hx⟩
      exact ⟨i,y,hy⟩
    · intro i
      exact seeInj K (Sigma.ι F i) (Cofan.inj_injective_of_isColimit hc i)
    · intro i j x y e
      exact Cofan.eq_of_inj_apply_eq_of_isColimit hc (i₁ := i) (i₂ := j)
        (x.val (base K.subgroup)) (y.val (base K.subgroup))
        (congrFun (congrArg Subtype.val e) _)
  exact preservesColimitsOfShape_of_discrete _

private theorem sums (U : C ⥤ SSet.{u}) [∀ D : Type u, PreservesColimitsOfShape (Discrete D) U]
    (P : MorphismProperty C) (hi : P ≤ J.rlp.llp.inverseImage U) :
    coproducts.{u} P ≤ J.rlp.llp.inverseImage U := by
  intro X Y p hp
  obtain ⟨D,hd⟩ := (coproducts_iff _ _).mp hp
  obtain ⟨F,H,c,d,hc,hd,g,hg⟩ := hd
  refine coproducts_le.{u} J.rlp.llp (U.map _) ?_
  apply colimitsOfShape_le_coproducts _ D
  refine colimitsOfShape.mk' _ _ _ _ (isColimitOfPreserves U hc)
    (isColimitOfPreserves U hd) (Functor.whiskerRight g U) (fun j => hi _ (hg j)) _ ?_
  intro j
  simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← U.map_comp,
    hc.fac, NatTrans.comp_app]

private def inc {D : Type u} (X : SSet.{u}) (d : D) : X ⟶ copies D X where
  app _ := ↾fun x => (d,x)
  naturality _ _ _ := rfl

private def copiesColimit (D : Type u) (X : SSet.{u}) :
    IsColimit (Cofan.mk (copies D X) (inc X) : Cofan fun _ : D => X) := by
  apply evaluationJointlyReflectsColimits
  intro n
  let U := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  apply (isColimitMapCoconeCofanMkEquiv U (fun _ : D => X) (inc X)).symm _
  apply Nonempty.some
  rw [← Cofan.isColimit_cofanTypes_iff]
  exact CofanTypes.isColimit_mk _ (fun ⟨d,x⟩ => ⟨d,x,rfl⟩)
    (fun _ _ _ e => congrArg Prod.snd e) (fun _ _ _ _ e => congrArg Prod.fst e)

private theorem copiesLift (D : Type u) {X Y : SSet.{u}} (f : X ⟶ Y) (hf : J f) :
    J.rlp.llp (copiesMap (id : D → D) f) := by
  apply coproducts_le.{u} J.rlp.llp
  apply colimitsOfShape_le_coproducts _ D
  exact colimitsOfShape.mk' _ _ _ _ (copiesColimit D X) (copiesColimit D Y)
    (Discrete.natTrans (fun _ => f)) (fun _ => J.le_llp_rlp f hf) _ (fun _ => rfl)

private def fixedIso (K A : Orbit G) (X : SSet.{u}) :
    copies (K ⟶ A) X ≅ (Cells.test K).obj ((orbitTensor A).obj X) := by
  let t : copies (K ⟶ A) X ⟶ (Cells.test K).obj ((orbitTensor A).obj X) := {
    app n := ↾fun p => ⟨fun q => (p.1.val q,p.2),fun g q => by
      dsimp only
      rw [p.1.property]
      rfl⟩
    naturality _ _ _ := rfl }
  have ht (n) : Function.Bijective (t.app n) := by
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ e
      have h (q) : (a.val q,x) = (b.val q,y) := congrFun (congrArg Subtype.val e) q
      have ha : a = b := Subtype.ext (funext fun q => congrArg Prod.fst (h q))
      have hx : x = y := congrArg Prod.snd (h (base K.subgroup))
      rw [ha,hx]
    · intro z
      let a : K ⟶ A := ⟨fun q => (z.val q).1, fun g q => congrArg Prod.fst (z.property g q)⟩
      refine ⟨(a,(z.val (base K.subgroup)).2), Subtype.ext (funext fun q => ?_)⟩
      obtain ⟨g,rfl⟩ := transitive K q
      exact Prod.ext rfl (congrArg Prod.snd (z.property g (base K.subgroup))).symm
  exact NatIso.ofComponents (fun n => (Equiv.ofBijective _ (ht n)).toIso) (fun _ => rfl)

private theorem fixedGenerators (K : Orbit G) :
    generators horns orbitTensor ≤ J.rlp.llp.inverseImage (Cells.test K) := by
  rintro _ _ _ ⟨⟨A,k⟩⟩
  let f := (horns k).hom
  have h := copiesLift (K ⟶ A) f (SSet.modelCategoryQuillen.horn_ι_mem_J (k.1+1) k.2)
  exact (arrow_mk_iso_iff J.rlp.llp
    (Arrow.isoMk (fixedIso K A _) (fixedIso K A _) (by rfl))).mp h

private theorem diagramGenerators (K : Orbit G) :
    generators horns diagramTensor ≤ J.rlp.llp.inverseImage (evaluation K) := by
  rintro _ _ _ ⟨⟨A,k⟩⟩
  exact copiesLift (K ⟶ A) (horns k).hom (SSet.modelCategoryQuillen.horn_ι_mem_J (k.1+1) k.2)

private theorem diagramCells (K : Orbit G) :
    cells (generators horns diagramTensor) ≤ J.rlp.llp.inverseImage (evaluation K) := by
  have step : (coproducts.{u} (generators horns diagramTensor)).pushouts ≤
      J.rlp.llp.inverseImage (evaluation K) := by
    rintro X Y p ⟨B,D,i,b,d,hi,sq⟩
    exact of_isPushout (P := J.rlp.llp) (sq.map (evaluation K)) (sums _ _ (diagramGenerators K) i hi)
  rintro X Y f ⟨h⟩
  have : PreservesWellOrderContinuousOfShape ℕ (evaluation K) := by
    constructor
    infer_instance
  exact J.rlp.llp.transfiniteCompositionsOfShape_le ℕ _ (h.ofLE step).map.mem

private theorem fixedCells (K : Orbit G) :
    cells (generators horns orbitTensor) ≤ J.rlp.llp.inverseImage (Cells.test K) := by
  have mono := stageMono horns K (by
    intro k
    change Mono (SSet.horn (k.1+1) k.2).ι
    infer_instance)
  have : ∀ D : Type u, PreservesColimitsOfShape (Discrete D) (Cells.test K) := fixedSums K
  have step : (coproducts.{u} (generators horns orbitTensor)).pushouts ≤
      J.rlp.llp.inverseImage (Cells.test K) := by
    rintro X Y p ⟨B,D,i,b,d,hi,sq⟩
    have hm : Mono i.hom := mono i (le_pushouts _ i hi)
    have s := ((Cells.preservesAttachments.{u,0} K).1 i b d p hm sq.flip).2.2.2
    exact of_isPushout (P := J.rlp.llp) s.flip (sums _ _ (fixedGenerators K) i hi)
  rintro X Y f ⟨h⟩
  have : IsStableUnderTransfiniteComposition.{0} (monomorphisms SSet.{u}) := by
    constructor
    infer_instance
  have : PreservesWellOrderContinuousOfShape ℕ (Action.forget SSet.{u} G) := by
    constructor
    infer_instance
  let t := (h.ofLE mono).map
  let U := Cells.test K
  let hc := ((Cells.preservesAttachments.{u,0} K).2.1 h.F _
    (fun g => t.mem_map g) h.isColimit).2.some
  have hl : J.rlp.llp (U.map (h.incl.app ⊥)) := fun _ _ p hp =>
    HasLiftingProperty.transfiniteComposition.hasLiftingProperty_ι_app_bot
      hc (fun j hj => step _ (h.map_mem j hj) p hp)
  change J.rlp.llp (U.map f)
  exact (arrow_mk_iso_iff J.rlp.llp
    (Arrow.isoMk (U.mapIso h.isoBot.symm) (Iso.refl _) (by
      simp only [CategoryTheory.Arrow.mk_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.refl_hom, Category.comp_id,
        ← Functor.map_comp, h.fac]))).2 hl

theorem orbitSystems : statement.{u} := by
  intro M h G _ _
  obtain ⟨b,j⟩ := orbitFactorization G
  exact ⟨build _ _ M h b.1 j.1 diagramCells, build _ _ M h b.2 j.2 fixedCells⟩

end JointTopology.Homotopy.Equivariant.Simplicial.OrbitWFS
