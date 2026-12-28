import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.HornStages
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanProduct
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanTest
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

open CategoryTheory Limits SmallObject MonoidalCategory MonoidalClosed HomotopicalAlgebra
open scoped Simplicial
open SSet SSet.modelCategoryQuillen Specs.JointFoundations.FND08.HornStages
noncomputable section
namespace JointFoundations.FND08
universe u
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {A B : SSet.{u}} (f : A ⟶ B)

private lemma step_inc (n : ℕ) : step f n ≫ inc f (n+1) = inc f n := by
  have h := colimit.w (diagram f) (homOfLE (Nat.le_add_right n 1))
  unfold diagram at h
  rw [Functor.ofSequence_map_homOfLE_succ] at h
  exact h

private def tower (W : MorphismProperty SSet.{u})
    [W.IsStableUnderCobaseChange] [MorphismProperty.IsStableUnderCoproducts.{u} W]
    (h : ∀ j, W (hornMap j)) : W.TransfiniteCompositionOfShape ℕ (i f) where
  F := diagram f
  isoBot := Iso.refl _
  incl := (colimit.cocone (diagram f)).ι
  isColimit := colimit.isColimit _
  fac := Category.id_comp _
  map_mem n _ := by
    change W ((Functor.ofSequence (step f)).map (homOfLE (Nat.le_add_right n 1)))
    rw [Functor.ofSequence_map_homOfLE_succ]
    refine W.of_isPushout (functorObj_isPushout hornMap (stage f n).2) ?_
    exact MorphismProperty.colimMap _ (fun ⟨x⟩ => h x.i)

private lemma monoInc (n : ℕ) : Mono (inc f n) := by
  let W := MorphismProperty.monomorphisms SSet.{u}
  let t := tower f W (fun j => inferInstanceAs (Mono (hornMap j)))
  let : OrderBot (Set.Ici n) := Set.Ici.orderBot
  exact W.transfiniteCompositionsOfShape_le _ _ (t.ici n).mem

private lemma anodyneI : anodyneExtensions (i f) :=
  anodyneExtensions.transfiniteCompositionsOfShape_le ℕ _
    (tower f anodyneExtensions (fun j => anodyneExtensions.horn_ι j.2)).mem

private lemma trivialRestrict {X Y : SSet.{u}} (j : X ⟶ Y) (hj : anodyneExtensions j)
    (L : SSet.{u}) [KanComplex L] : IsTrivialKanFibration (ExponentialPrecomp j L) := by
  have e : Arrow.mk ((pre j).app L) ≅ Arrow.mk (ExponentialPrecomp j L) := by
    refine Arrow.isoMk (kanExponentialIso Y L) (kanExponentialIso X L) ?_
    ext n x
    exact kanExponentialIso_pre j n.unop.len x
  intro n
  rw [← HasLiftingProperty.iff_of_arrow_iso_right _ e]
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j (BoundaryInclusion n)
  refine (internalHomAdjunction₂.hasLiftingProperty_iff sq
    (Functor.PullbackObjObj.ofIsTerminal internalHom j (terminal.from L) terminalIsTerminal)).mp ?_
  exact anodyneExtensions_pushoutObjObjι' sq hj _ ((HomotopicalAlgebra.fibration_iff _).mp
    (inferInstanceAs (Fibration (terminal.from L))))

private lemma test_of_trivial {X Y : SSet.{u}} (p : X ⟶ Y) (hp : IsTrivialKanFibration p) :
    SimplicialHomotopyEquivalence p := by
  obtain ⟨s,hs,H,h₀,h₁,_⟩ := sectionHomotopy p hp
  refine ⟨s, .rel _ _ ⟨⟨H,h₀,h₁,?_⟩⟩, hs.symm ▸ ?_⟩
  · ext n x
    exact False.elim x.1.property
  · exact Relation.EqvGen.refl _

private def projection : Z f ⟶ B :=
  colimit.desc (diagram f) ⟨B, NatTrans.ofSequence (fun n => (stage f n).2) (by
    intro n
    simp only [diagram, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    exact (ιFunctorObj_πFunctorObj hornMap (stage f n).2).trans (Category.comp_id _).symm)⟩

private lemma inc_proj (n : ℕ) : inc f n ≫ projection f = (stage f n).2 :=
  colimit.ι_desc _ _

private lemma chooseFinite {X : SSet.{u}} {J : Type*} (U : X.Subcomplex)
    (V : J → X.Subcomplex) (K : X.Subcomplex) [K.toSSet.Finite]
    (h : K ≤ U ⊔ ⨆ j, V j) :
    ∃ s : Finset J, K ≤ U ⊔ ⨆ j ∈ s, V j := by
  classical
  let T := K.toSSet.N
  have aux (s : Finset T) : ∃ t : Finset J, ∀ a ∈ s,
      a.simplex.val ∈ (U ⊔ ⨆ j ∈ t, V j).obj _ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨t,ht⟩ := ih
      have ha := h _ a.simplex.property
      simp only [Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union, Set.mem_iUnion] at ha
      rcases ha with hu | ⟨j,hj⟩
      · exact ⟨t, fun b hb => (Finset.mem_insert.mp hb).elim
          (fun e => e.symm ▸ Or.inl hu) (ht b)⟩
      · refine ⟨insert j t, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · right
          simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨j,by simp,hj⟩
        · have hbt := ht b hb
          simp only [Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union, Set.mem_iUnion] at hbt ⊢
          exact hbt.imp_right fun ⟨k,hk,hk2⟩ => ⟨k,Finset.mem_insert_of_mem hk,hk2⟩
  let := Fintype.ofFinite T
  obtain ⟨s,hs⟩ := aux Finset.univ
  refine ⟨s, (Subcomplex.le_iff_contains_nonDegenerate _ _).mpr fun n x hx => ?_⟩
  exact hs (SSet.N.mk ⟨x.val,hx⟩ ((K.mem_nonDegenerate_iff _).mpr x.property)) (by simp)

private lemma inStage (K : (Z f).Subcomplex) [K.toSSet.Finite] :
    ∃ n, K ≤ Subcomplex.range (inc f n) := by
  have top : (⨆ n, Subcomplex.range (inc f n)) = ⊤ :=
    iSup_range_eq_top_of_isColimit (colimit.isColimit (diagram f))
  obtain ⟨s,hs⟩ := chooseFinite ⊥ _ K (by rw [top]; simp)
  rw [bot_sup_eq] at hs
  refine ⟨s.sup id, hs.trans (iSup₂_le fun n hn => ?_)⟩
  have h : n ≤ s.sup id := Finset.le_sup (f := id) hn
  have w : (diagram f).map (homOfLE h) ≫ inc f _ = inc f n := colimit.w _ _
  intro m x hx
  obtain ⟨y,rfl⟩ := hx
  exact ⟨((diagram f).map (homOfLE h)).app m y, congr($(w).app m y)⟩

private lemma projKan : IsKanFibration (projection f) := by
  intro d k
  constructor
  intro a b sq
  obtain ⟨n,hn⟩ := inStage f (Subcomplex.range a)
  have := monoInc f n
  let t := Subcomplex.lift a hn ≫ inv (Subfunctor.toRange (inc f n))
  have ht : t ≫ inc f n = a := by
    dsimp [t]
    conv_lhs => arg 2; rw [← Subcomplex.toRange_ι (inc f n)]
    rw [Category.assoc, Subcomplex.toRange, IsIso.inv_hom_id_assoc]
    rfl
  have w : CommSq t (hornMap ⟨d,k⟩) (stage f n).2 b :=
    ⟨by rw [← inc_proj, ← Category.assoc, ht]; exact sq.w⟩
  obtain ⟨l,hl,hl'⟩ := ιFunctorObj_extension hornMap.{u} (i := ⟨d,k⟩) t b w
  refine ⟨⟨⟨l ≫ inc f (n+1), ?_, ?_⟩⟩⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inc f (n+1)) hl).trans
      ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (step_inc f n)).trans ht)))
  · erw [Category.assoc, inc_proj]
    exact hl'

-- A degreewise function extends naturally by testing all restrictions.
private def probes (m : SimplexCategoryᵒᵖ) (T : Type u) : SSet.{u} where
  obj q := (q ⟶ m) → T
  map r := ↾fun a g => a (r ≫ g)
  map_id := by intros; ext; simp
  map_comp := by intros; ext; simp

private def probe {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} {T : Type u}
    (p : X.obj m → T) : X ⟶ probes m T where
  app _ := ↾fun x g => p (X.map g x)
  naturality := by
    intro i j r
    ext x
    funext g
    exact congrArg p (congr($(X.map_comp r g) x)).symm

private lemma distinguish {X : SSet.{u}} (q : X ⟶ B) (m : SimplexCategoryᵒᵖ) :
    let J := FunctorObjIndex hornMap q
    let D := functorObjTgtFamily hornMap q
    ∃ r : (functorObj hornMap q).obj m → Option (Σ x : J, (D x).obj m),
      (∀ a, r ((ιFunctorObj hornMap q).app m a) = none) ∧
      (∀ (x : J) (a : (D x).obj m), a ∉ Λ[x.i.1+1,x.i.2].obj m →
        r ((Sigma.ι D x ≫ ρFunctorObj hornMap q).app m a) = some ⟨x,a⟩) := by
  classical
  intro J D
  let T := Option (Σ x : J, (D x).obj m)
  let p (x : J) (a : (D x).obj m) : T :=
    if a ∈ Λ[x.i.1+1,x.i.2].obj m then none else some ⟨x,a⟩
  let g : X ⟶ probes m T := probe (fun _ => none)
  let b : ∐ D ⟶ probes m T := Sigma.desc (fun x => probe (p x))
  have w : functorObjTop hornMap q ≫ g = functorObjLeft hornMap q ≫ b := by
    apply Sigma.hom_ext
    intro x
    simp only [functorObjTop, functorObjLeft, b, Sigma.ι_comp_desc_assoc,
      Sigma.ι_map_assoc, Sigma.ι_comp_desc]
    ext n y
    funext a
    change none = p x (((D x).map a) y.val)
    exact (ite_eq_left (Λ[x.i.1+1,x.i.2].map a y.property)).symm
  let l := pushout.desc g b w
  refine ⟨fun z => l.app m z (𝟙 m), fun a => ?_, fun x a ha => ?_⟩
  · have h : ιFunctorObj hornMap q ≫ l = g := pushout.inl_desc _ _ _
    exact congr($(h).app m a (𝟙 m))
  · have h : (Sigma.ι D x ≫ ρFunctorObj hornMap q) ≫ l = probe (p x) := by
      simp [l,ρFunctorObj,b]
    refine congr($(h).app m a (𝟙 m)).trans ?_
    change p x ((D x).map (𝟙 m) a) = _
    simp [p,ha]

private lemma front (n : ℕ) (x : Problem f n) :
    hornMap x.i ≫ cell f n x = x.t ≫ inc f n := by
  unfold cell
  erw [← Category.assoc, ← Category.assoc, Category.assoc (hornMap x.i),
    FunctorObjIndex.comm, Category.assoc]
  exact congrArg (x.t ≫ ·) (step_inc f n)

private lemma cover (n : ℕ) : Subcomplex.range (inc f (n+1)) ≤
    Subcomplex.range (inc f n) ⊔ ⨆ x, Subcomplex.range (cell f n x) := by
  intro m z hz
  obtain ⟨y,rfl⟩ := hz
  obtain ⟨a,ha⟩ | ⟨b,hb⟩ := Types.eq_or_eq_of_isPushout
    ((functorObj_isPushout hornMap (stage f n).2).map ((evaluation _ _).obj m)) y
  · left
    exact ⟨a,(congr($(step_inc f n).app m a)).symm.trans (congrArg ((inc f (n+1)).app m) ha)⟩
  · right
    rw [← range_eq_iSup_sigma_ι (ρFunctorObj hornMap (stage f n).2 ≫ inc f (n+1))]
    exact ⟨b,congrArg ((inc f (n+1)).app m) hb⟩

private lemma fresh (n : ℕ) (s : Finset (Problem f n)) (x : Problem f n) (hx : x ∉ s)
    (m : SimplexCategoryᵒᵖ) (a : Δ[x.i.1+1].obj m) (ha : a ∉ Λ[x.i.1+1,x.i.2].obj m) :
    (cell f n x).app m a ∉ (Subcomplex.range (inc f n) ⊔
      ⨆ y ∈ s, Subcomplex.range (cell f n y)).obj m ∧
    ∀ b, b ∉ Λ[x.i.1+1,x.i.2].obj m → (cell f n x).app m a = (cell f n x).app m b → a = b := by
  obtain ⟨r,hr,hr'⟩ := distinguish (stage f n).2 m
  have := monoInc f (n+1)
  have inj := (mono_iff_injective ((inc f (n+1)).app m)).mp inferInstance
  have old (z) (e : (inc f n).app m z = (cell f n x).app m a) : False := by
    have h := congrArg r (inj ((congr($(step_inc f n).app m z)).trans e))
    have bad := (hr z).symm.trans (h.trans (hr' x a ha))
    contradiction
  constructor
  · rintro (⟨z,e⟩|h)
    · exact old z e
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
    obtain ⟨y,hy,b,hb⟩ := h
    by_cases h : b ∈ Λ[y.i.1+1,y.i.2].obj m
    · exact old _ ((congr($(front f n y).app m ⟨b,h⟩)).symm.trans hb)
    have he := (hr' y b h).symm.trans ((congrArg r (inj hb)).trans (hr' x a ha))
    have ey : y = x := congrArg Sigma.fst (Option.some.inj he)
    exact hx (ey ▸ hy)
  · intro b hb e
    have he := (hr' x a ha).symm.trans ((congrArg r (inj e)).trans (hr' x b hb))
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2

private lemma attach (n : ℕ) (s : Finset (Problem f n)) (x : Problem f n) (hx : x ∉ s)
    (U : (Z f).Subcomplex)
    (hu : U ≤ Subcomplex.range (inc f n) ⊔ ⨆ y ∈ s, Subcomplex.range (cell f n y))
    (hh : Subcomplex.range (x.t ≫ inc f n) ≤ U) :
    Retain f U (U ⊔ Subcomplex.range (cell f n x)) := by
  rw [← front] at hh
  let V := U ⊔ Subcomplex.range (cell f n x)
  let a := Subcomplex.lift _ hh
  let b : Δ[x.i.1+1] ⟶ V := Subcomplex.lift (cell f n x) le_sup_right
  let j : (U : SSet) ⟶ V := Subcomplex.homOfLE le_sup_left
  have w : a ≫ j = hornMap x.i ≫ b := rfl
  refine ⟨n,x,le_sup_left,a,b,rfl,⟨w⟩,⟨evaluationJointlyReflectsColimits _
    (fun m => ?_)⟩⟩
  refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
  apply Types.isPushout_of_isPullback_of_mono'
  · rw [Types.isPullback_iff]
    refine ⟨congr($(w).app m),fun p q h => Subtype.ext h.2, ?_⟩
    rintro ⟨z,hz⟩ y h
    have he : z = (cell f n x).app m y := congrArg Subtype.val h
    subst z
    have hy : y ∈ Λ[x.i.1+1,x.i.2].obj m := by
      by_contra hc
      exact (fresh f n s x hx m y hc).1 (hu m hz)
    exact ⟨⟨y,hy⟩,rfl,rfl⟩
  · ext ⟨z,hz⟩
    refine iff_of_true ?_ trivial
    rcases hz with hz | ⟨y,rfl⟩
    · exact Or.inl ⟨⟨z,hz⟩,rfl⟩
    · exact Or.inr ⟨y,rfl⟩
  · intro y z hy hz h
    exact (fresh f n s x hx m y (fun h => hy ⟨⟨y,h⟩,rfl⟩)).2 z
      (fun h => hz ⟨⟨z,h⟩,rfl⟩) (congrArg Subtype.val h)

private lemma finiteJoin {X : SSet.{u}} (U V : X.Subcomplex)
    [U.toSSet.Finite] [V.toSSet.Finite] : (U ⊔ V : X.Subcomplex).toSSet.Finite := by
  let g : Bool → X.Subcomplex := fun b => if b then U else V
  have h : (⨆ b, g b) = U ⊔ V := by simp [iSup_bool_eq, g]
  rw [← h, finite_iSup_iff]
  rintro (_|_) <;> simp [g] <;> infer_instance

private lemma finiteFamily {X : SSet.{u}} {J : Type*} (g : J → X.Subcomplex)
    (h : ∀ j, (g j).toSSet.Finite) (s : Finset J) :
    (⨆ j ∈ s, g j : X.Subcomplex).toSSet.Finite := by
  rw [iSup_subtype' (p := fun j => j ∈ s) (f := fun j _ => g j), finite_iSup_iff]
  exact fun j => h j

private lemma many (n : ℕ) (U : (Z f).Subcomplex) (hu : U ≤ Subcomplex.range (inc f n))
    (s : Finset (Problem f n)) (hs : ∀ x ∈ s, Subcomplex.range (x.t ≫ inc f n) ≤ U) :
    Relation.ReflTransGen (Retain f) U (U ⊔ ⨆ x ∈ s, Subcomplex.range (cell f n x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .refl
  | @insert x s hx ih =>
    rw [Finset.iSup_insert, ← sup_assoc, sup_right_comm]
    exact (ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))).tail
      (attach f n s x hx _ (sup_le_sup hu le_rfl)
        ((hs x (Finset.mem_insert_self ..)).trans le_sup_left))

private lemma supportAt (n : ℕ) (K : (Z f).Subcomplex) [K.toSSet.Finite]
    (hk : K ≤ Subcomplex.range (inc f n)) :
    ∃ (C : A.Subcomplex) (D : (Z f).Subcomplex),
      C.toSSet.Finite ∧ D.toSSet.Finite ∧ K ≤ D ∧ D ≤ Subcomplex.range (inc f n) ∧
      Relation.ReflTransGen (Retain f) (Subcomplex.range (C.ι ≫ i f)) D := by
  induction n generalizing K with
  | zero =>
    have : Mono (i f) := monoInc f 0
    have hk' : Subcomplex.range K.ι ≤ Subcomplex.range (i f) :=
      (Subfunctor.range_ι K).le.trans hk
    let a : (K : SSet) ⟶ A := Subcomplex.lift K.ι hk' ≫ inv (Subfunctor.toRange (i f))
    have ha : a ≫ i f = K.ι := by
      dsimp [a]
      conv_lhs => arg 2; rw [← Subcomplex.toRange_ι (i f)]
      rw [Category.assoc, Subcomplex.toRange, IsIso.inv_hom_id_assoc]
      rfl
    refine ⟨Subcomplex.range a, K, inferInstance, inferInstance, le_rfl,hk,?_⟩
    rw [← Subcomplex.image_eq_range, ← Subcomplex.range_comp, ha, show Subcomplex.range K.ι = K from Subfunctor.range_ι K]
  | succ n ih =>
    obtain ⟨s,hs⟩ := chooseFinite _ _ K (hk.trans (cover f n))
    let P := Subcomplex.range (inc f n)
    let H (x : Problem f n) := Subcomplex.range (x.t ≫ inc f n)
    let R := (K ⊓ P) ⊔ ⨆ x ∈ s, H x
    have hfin : (K ⊓ P : (Z f).Subcomplex).toSSet.Finite :=
      finite_of_mono (Subcomplex.homOfLE inf_le_left)
    have hfin' := finiteFamily H (fun x => by unfold H; infer_instance) s
    have hR : R.toSSet.Finite := finiteJoin _ _
    have hr : R ≤ P := sup_le (inf_le_right) (iSup₂_le fun x _ =>
      Subfunctor.range_comp_le _ _)
    obtain ⟨C,U,hC,hU,hRU,hu,hchain⟩ := ih R hr
    let G := cell f n
    let Q := ⨆ x ∈ s, Subcomplex.range (G x)
    have hQ : Q.toSSet.Finite := finiteFamily (fun x => Subcomplex.range (G x))
      (fun x => by infer_instance) s
    refine ⟨C,U ⊔ Q,hC,finiteJoin _ _,?_,?_,hchain.trans (many f n U hu s ?_)⟩
    · intro m z hz
      rcases hs m hz with hp | hq
      · exact Or.inl (hRU m (Or.inl ⟨hz,hp⟩))
      · exact Or.inr hq
    · apply sup_le
      · refine hu.trans ?_
        rw [← step_inc f n]
        exact Subfunctor.range_comp_le _ _
      · refine iSup₂_le fun x _ => ?_
        intro m z hz
        obtain ⟨y,rfl⟩ := hz
        exact ⟨_,rfl⟩
    · intro x hx
      exact (show H x ≤ R from le_sup_of_le_right (le_iSup₂_of_le x hx le_rfl)).trans hRU

theorem hornStages : Specs.JointFoundations.FND08.HornStages.result.{u} := by
  intro A B f hB
  have hp := projKan f
  have := (kanFibration_iff_fibration _).mp hp
  have tr := fun (L : SSet.{u}) (hL : IsKanComplex L) => trivialRestrict (i f) (anodyneI f) L
  refine ⟨monoInc f, ⟨projection f,inc_proj f 0,inc_proj f,hp⟩,
    isFibrant_of_fibration (projection f), tr,
    fun L hL => test_of_trivial _ (tr L hL), ?_⟩
  intro K hK
  obtain ⟨n,hn⟩ := inStage f K
  obtain ⟨C,D,hC,hD,hKD,_,hc⟩ := supportAt f n K hn
  exact ⟨C,D,hC,hD,hKD,hc⟩

end JointFoundations.FND08
