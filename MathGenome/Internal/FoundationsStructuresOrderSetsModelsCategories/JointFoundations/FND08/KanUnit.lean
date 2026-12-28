import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanUnit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SingularCell
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FiniteSupport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FiniteTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SingularKan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells

noncomputable section
open CategoryTheory Limits Convexity SSet
open scoped Simplicial
open Specs.JointFoundations.FND08
namespace JointFoundations.FND08
universe u
namespace UnitProof
set_option backward.isDefEq.respectTransparency false

abbrev η (P : SSet.{u}) : P ⟶ Singular.obj |P| := sSetTopAdj.unit.app P

lemma nat {P Q : SSet.{u}} (f : P ⟶ Q) :
    f ≫ η Q = η P ≫ Singular.map (SSet.toTop.map f) :=
  sSetTopAdj.unit.naturality f

lemma compact (X : SSet.{u}) [X.Finite] : CompactSpace |X| := by
  constructor
  have eq : Set.univ = ⋃ i : X.N, Set.range (Support.ev i.simplex) := by
    refine Set.eq_univ_of_forall (fun z => ?_) |>.symm
    obtain ⟨⟨n,x,t⟩,rfl⟩ := (JointFoundations.FND08.uniqueInterior X).2 z
    exact Set.mem_iUnion.mpr ⟨N.mk x.val x.property,t.val,rfl⟩
  rw [eq]
  exact isCompact_iUnion fun i => isCompact_range (Support.ev_cont i.simplex)

lemma factor {D P : SSet.{u}} [D.Finite] (t : D ⟶ Singular.obj |P|) :
    ∃ A : P.Subcomplex, A.toSSet.Finite ∧
      ∃ b : D ⟶ Singular.obj |A.toSSet|, b ≫ Singular.map (SSet.toTop.map A.ι) = t := by
  let q := (sSetTopAdj.homEquiv D |P|).symm t
  let := compact D
  obtain ⟨A,hA,h⟩ := JointFoundations.FND08.compactSupport P _ (isCompact_range q.hom.continuous)
  choose g hg using (fun x : |D| => h (show q x ∈ Set.range q from ⟨x,rfl⟩))
  have cg : Continuous g := (JointFoundations.FND08.subspaceRealization P A).isInducing.continuous_iff.mpr
      (by rw [show SSet.toTop.map A.ι ∘ g = q from funext hg]; exact q.hom.continuous)
  let r : |D| ⟶ |A.toSSet| := TopCat.ofHom ⟨g,cg⟩
  have e : r ≫ SSet.toTop.map A.ι = q := by ext x; exact hg x
  refine ⟨A,hA,sSetTopAdj.homEquiv D _ r,?_⟩
  change _ ≫ TopCat.toSSet.map _ = _
  rw [← sSetTopAdj.homEquiv_naturality_right,e]
  exact Equiv.apply_symm_apply _ _

lemma general (fin : ∀ X : SSet.{u}, X.Finite → KanTest (η X)) (P : SSet.{u}) :
    KanTest (η P) := by
  let : IsKanComplex (Singular.obj |P|) := singularKan _
  obtain ⟨_,⟨p,ep,_,hp⟩,hz,_⟩ := hornStages (η P) (singularKan _)
  let : IsKanComplex (HornStages.Z (η P)) := hz
  refine (JointFoundations.FND08.finiteTest (η P) p ep hp ?_).2.2
  intro C D _ _ j _ s t e
  obtain ⟨A,hA,b,hb⟩ := factor (P := P) t
  let U : Bool → P.Subcomplex := fun i => if i then A else Subcomplex.range s
  let B := ⨆ i, U i
  have hB : B.toSSet.Finite := (finite_iSup_iff U).mpr (by
    intro i
    cases i
    · exact finite_range s
    · exact hA)
  let a := Subcomplex.lift s (show Subcomplex.range s ≤ B from le_iSup U false)
  let k := Subcomplex.homOfLE (show A ≤ B from le_iSup U true)
  let v := Singular.map (SSet.toTop.map B.ι)
  let d := b ≫ Singular.map (SSet.toTop.map k)
  have hd : d ≫ v = t := by
    unfold d v
    rw [Category.assoc,← Functor.map_comp,← Functor.map_comp]
    exact hb
  have ha : a ≫ B.ι = s := by simp [a]
  have : Mono v := CellProof.sMono _ (Support.top_inj B)
  have eq : a ≫ η B.toSSet = j ≫ d := by
    apply (cancel_mono v).mp
    rw [Category.assoc,Category.assoc,hd]
    unfold v
    rw [← nat,← Category.assoc,ha,e]
  have : Mono (η B.toSSet) := JointFoundations.FND08.unitMono _
  have : HasLiftingProperty (η B.toSSet) p :=
    JointFoundations.FND08.kanTestLift _ _ (fin _ hB) hp
  have sq : CommSq (B.ι ≫ HornStages.i (η P)) (η B.toSSet) p v :=
    ⟨by rw [Category.assoc,ep]; exact nat B.ι⟩
  refine ⟨d ≫ sq.lift,?_,?_⟩
  · rw [← Category.assoc,← eq,Category.assoc,sq.fac_left,← Category.assoc,ha]
  · rw [Category.assoc,sq.fac_right,hd]

lemma simplex (m : ℕ) : KanTest (η (Δ[m] : SSet.{u})) := by
  let a : (Δ[m] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let b : (Δ[0] : SSet.{u}) ⟶ Δ[m] := SSet.const (stdSimplex.const m 0 _)
  let c : Singular.obj |(Δ[m] : SSet.{u})| ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have h : SimpliciallyHomotopic (a ≫ b) (𝟙 _) := by
    refine .rel _ _ ⟨KanProof.makeHom (RowProof.ordinary m) ?_ ?_⟩
    all_goals
      ext n x
      apply SSet.stdSimplex.ext
      intro i
      rfl
  apply JointFoundations.FND08.kanTestOfHomotopyEquivalence
  refine ⟨c ≫ b,?_,?_⟩
  · rw [← Category.assoc,stdSimplex.isTerminalObj₀.hom_ext (η Δ[m] ≫ c) a]
    exact h
  · have e : c ≫ η Δ[0] = Singular.map (SSet.toTop.map a) := by
      ext n x
      apply (TopCat.toSSetObjEquiv _ _).injective
      ext t
      exact Subsingleton.elim _ _
    rw [Category.assoc,nat,← Category.assoc,e,← Functor.map_comp,← Functor.map_comp]
    obtain ⟨H⟩ := JointFoundations.FND08.realizationHomotopy h
    unfold Specs.JointFoundations.FND08.Realization at H
    rw [SSet.toTop.map_id] at H
    rw [← Singular.map_id]
    exact .rel _ _ (JointFoundations.FND08.singularHomotopy H)

abbrev diskIso (m : ℕ) : |(Δ[m] : SSet.{u})| ≅ TopCat.of (cellDisk m) :=
  SSet.toTopSimplex.app ⦋m⦌

abbrev boundaryMap (m : ℕ) : |(∂Δ[m] : SSet.{u})| ⟶ TopCat.of (cellDisk m) :=
  SSet.toTop.map ∂Δ[m].ι ≫ (diskIso m).hom

lemma image (m : ℕ) : Set.range (boundaryMap.{u} m) = cellBoundary m := by
  ext t
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨n,x,s,rfl⟩ := Support.cover z
    obtain ⟨i,hi⟩ := (mem_boundary_iff_notMem_range x.val).mp x.property
    refine ⟨i,?_⟩
    have e : (boundaryMap m (Support.ev x s)).down = s.map x.val :=
      Stair.project _ x ∂Δ[m].ι s
    rw [e]
    exact (StdSimplex.mem_range_map_iff _ _).mp ⟨s,rfl⟩ i hi
  · rintro ⟨i,hi⟩
    obtain ⟨n,f,_,s,hs⟩ := Support.face t.down
    have hn : i ∉ Set.range f := by
      rintro ⟨j,rfl⟩
      have h := Support.hit f s j
      rw [hs,hi] at h
      exact lt_irrefl _ h
    let x : (∂Δ[m] : SSet.{u}) _⦋n⦌ := ⟨stdSimplex.objEquiv.symm f,
      (mem_boundary_iff_notMem_range _).mpr ⟨i,hn⟩⟩
    refine ⟨Support.ev x s.val,ULift.ext ?_⟩
    exact (Stair.project _ x ∂Δ[m].ι s.val).trans hs

lemma boundaryIso (m : ℕ) :
    ∃ e : |(∂Δ[m] : SSet.{u})| ≅ TopCat.of (cellBoundary m),
      boundaryMap m = e.hom ≫ cellInclusion m := by
  have h : Topology.IsEmbedding (boundaryMap.{u} m) :=
    (TopCat.homeoOfIso (diskIso m)).isEmbedding.comp
      (JointFoundations.FND08.subspaceRealization _ ∂Δ[m])
  let e := Equiv.ofInjective _ h.injective
  let d : |(∂Δ[m] : SSet.{u})| ≃ₜ Set.range (boundaryMap m) :=
    { toEquiv := e
      continuous_toFun := h.continuous.subtype_mk _
      continuous_invFun := h.isInducing.continuous_iff.mpr (by
        have eq : boundaryMap m ∘ e.invFun = Subtype.val :=
          funext fun x => congrArg Subtype.val (e.apply_symm_apply x)
        rw [eq]
        exact continuous_subtype_val) }
  exact ⟨TopCat.isoOfHomeo (d.trans (Homeomorph.setCongr (image m))),rfl⟩

lemma cell (m : ℕ) {X Y W V : TopCat.{u}}
    (f : W ⟶ X) (q : W ⟶ V) (l : X ⟶ Y) (r : V ⟶ Y)
    (po : IsPushout f q l r) (e : W ≅ TopCat.of (cellBoundary m))
    (d : V ≅ TopCat.of (cellDisk m)) (eq : q ≫ d.hom = e.hom ≫ cellInclusion m)
    {P : SSet.{u}} (a : Singular.obj X ⟶ P) (b : Singular.obj V ⟶ P)
    (ps : IsPushout (Singular.map f) (Singular.map q) a b)
    (p : P ⟶ Singular.obj Y) (ha : a ≫ p = Singular.map l) (hb : b ≫ p = Singular.map r) :
    KanTest p := by
  have pt : IsPushout (e.inv ≫ f) (cellInclusion m) l (d.inv ≫ r) :=
    po.of_iso e (.refl _) d (.refl _) (by simp) eq (by simp) (by simp)
  refine JointFoundations.FND08.singularCell m _ _ _ pt a (Singular.map d.inv ≫ b) ?_ p ha ?_
  · apply ps.of_iso (Singular.mapIso e) (.refl _) (Singular.mapIso d) (.refl _)
    · simp [← Functor.map_comp]
    · change Singular.map q ≫ Singular.map d.hom = Singular.map e.hom ≫ _
      rw [← Functor.map_comp,eq,Functor.map_comp]
    · simp
    · simp
  · rw [Category.assoc,hb,Functor.map_comp]

abbrev F := SSet.toTop.{u} ⋙ Singular

lemma attach (m : ℕ) {A B : SSet.{u}} (f : (∂Δ[m] : SSet) ⟶ A) (l : A ⟶ B) (g : Δ[m] ⟶ B)
    (po : IsPushout f ∂Δ[m].ι l g)
    (ha : KanTest (η A)) (hb : KanTest (η (∂Δ[m] : SSet.{u}))) :
    KanTest (η B) := by
  let q : (∂Δ[m] : SSet.{u}) ⟶ Δ[m] := ∂Δ[m].ι
  have hq : Mono (F.map q) := CellProof.sMono _ (Support.top_inj ∂Δ[m])
  let a := pushout.inl (F.map f) (F.map q)
  let b := pushout.inr (F.map f) (F.map q)
  have ps : IsPushout (F.map f) (F.map q) a b := IsPushout.of_hasPushout _ _
  have h : F.map f ≫ F.map l = F.map q ≫ F.map g := by
    rw [← Functor.map_comp,← Functor.map_comp,po.w]
  let p := ps.desc _ _ h
  obtain ⟨e,he⟩ := boundaryIso.{u} m
  have hp : KanTest p := cell m _ _ _ _ (po.map SSet.toTop) e (diskIso m) he
    a b ps p (ps.inl_desc _ _ _) (ps.inr_desc _ _ _)
  have h' : f ≫ η A ≫ a = q ≫ η Δ[m] ≫ b := by
    rw [← Category.assoc,nat,← Category.assoc q,nat,Category.assoc,Category.assoc]
    exact congrArg (η _ ≫ ·) ps.w
  let k := po.desc _ _ h'
  have hk : KanTest k := JointFoundations.FND08.kanTestPushout po ps _ _ _ _
    (nat f) (nat q) (po.inl_desc _ _ _) (po.inr_desc _ _ _) ha (simplex m) hb
  have eq : k ≫ p = η B := by
    apply po.hom_ext
    · unfold k p
      rw [← Category.assoc,po.inl_desc,Category.assoc,ps.inl_desc]
      exact (nat l).symm
    · unfold k p
      rw [← Category.assoc,po.inr_desc,Category.assoc,ps.inr_desc]
      exact (nat g).symm
  rw [← eq]
  exact (JointFoundations.FND08.kanTestTwoOfThree k p).1 hk hp

lemma empty (X : SSet.{u}) : KanTest (η (⊥ : X.Subcomplex).toSSet) := by
  let E := (⊥ : X.Subcomplex).toSSet
  have noPoint (z : |E|) : False := by
    obtain ⟨_,x,_,_⟩ := Support.cover z
    exact x.property
  have app (n : SimplexCategoryᵒᵖ) : IsIso ((η E).app n) := by
    apply (isIso_iff_bijective _).mpr
    constructor
    · intro x
      exact False.elim x.property
    · intro y
      exact False.elim (noPoint ((TopCat.toSSetObjEquiv |E| n y) (StdSimplex.single 0)))
  have : IsIso (η E) := NatIso.isIso_of_isIso_app _
  exact JointFoundations.FND08.kanTestOfHomotopyEquivalence _ (TestProof.iso (asIso (η E)))

lemma transfer {X Y : SSet.{u}} (e : X ≅ Y) (h : KanTest (η X)) : KanTest (η Y) := by
  apply (JointFoundations.FND08.kanTestTwoOfThree e.hom (η Y)).2.1
    (JointFoundations.FND08.kanTestOfHomotopyEquivalence _ (TestProof.iso e))
  rw [nat]
  exact (JointFoundations.FND08.kanTestTwoOfThree _ _).1 h
    (JointFoundations.FND08.kanTestOfHomotopyEquivalence _ (TestProof.iso (F.mapIso e)))

lemma bounded (d : ℕ) (X : SSet.{u}) [X.Finite] [X.HasDimensionLT d] : KanTest (η X) := by
  induction d using Nat.strong_induction_on generalizing X with
  | h d ih =>
    let j := (⊥ : X.Subcomplex).ι
    obtain ⟨N,top,stages⟩ := JointFoundations.FND08.finiteBoundaryStages j
    have step (n : ℕ) (hn : n < N) (base : KanTest (η (skeletonOfMono j n).toSSet)) :
        KanTest (η (skeletonOfMono j (n+1)).toSSet) := by
      have chain := stages n hn
      generalize skeletonOfMono j (n+1) = B at chain ⊢
      induction chain with
      | refl => exact base
      | tail _ link prev =>
        obtain ⟨c,_,_,f,g,_,po⟩ := link
        have lt := X.dim_lt_of_nonDegenerate ⟨c.simplex,c.nonDegenerate⟩ d
        exact attach n f _ g po prev (ih n lt _)
    have all (k : ℕ) (hk : k ≤ N) : KanTest (η (skeletonOfMono j k).toSSet) := by
      induction k with
      | zero =>
        have bot : Subcomplex.range j = ⊥ := by
          apply le_bot_iff.mp
          rintro n x ⟨y,_⟩
          exact False.elim y.property
        rw [skeletonOfMono_zero,bot]
        exact empty X
      | succ k prev => exact step k hk (prev (Nat.le_of_succ_le hk))
    have h := all N le_rfl
    rw [top] at h
    exact transfer (Subcomplex.topIso X) h

end UnitProof

theorem unitKanTest : Specs.JointFoundations.FND08.unitKanTestType.{u} := by
  apply UnitProof.general
  intro X h
  obtain ⟨d,hd⟩ := X.hasDimensionLT_of_finite
  exact UnitProof.bounded d X

theorem kanUnit : Specs.JointFoundations.FND08.kanUnitType.{u} := by
  intro P h
  have : IsKanComplex (Singular.obj |P|) := singularKan |P|
  exact JointFoundations.FND08.kanTestDetect (UnitProof.η P) (unitKanTest P)

end JointFoundations.FND08
