import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OrderedFamilies

noncomputable section
open CategoryTheory HomotopicalAlgebra Opposite SSet SSet.modelCategoryQuillen
open scoped Simplicial
namespace IndexGeometry.TOP08
open Ordered
set_option backward.isDefEq.respectTransparency false
abbrev BG : BGType := Ordered.BG

theorem prisms : Prisms := by
  intro E X p hp
  have h := (HomotopicalAlgebra.fibration_iff p).mp hp
  exact ⟨fun Y A i => anodyneExtensions_unionProd_ι A _ (.horn_ι i) p h,
    fun n i => anodyneExtensions_unionProd_ι' _ _ (.horn_ι i) p h⟩

theorem uniqueOrder : UniqueOrder := by
  intro A B s t hs ht
  constructor
  intro f g
  ext a
  obtain ⟨⟨o,h⟩,rfl⟩ := (Ordinal.enum s).surjective a
  exact (Ordinal.relIso_enum f o h).trans (Ordinal.relIso_enum g o h).symm

variable {X Y : Base} {r : Rank}

private theorem data_ext {D E : Data X} (a : D.size = E.size)
    (b : ∀ {i j} (g : i ⟶ j) x, D.act g x = E.act g x) : D = E := by
  cases D; cases E
  congr
  funext i j g x
  exact b g x

private def topCell (i : C) : (SSet.stdSimplex.obj i.unop : Base).obj i :=
  stdSimplex.objEquiv.symm (𝟙 _)

def glue (f : X ⟶ BG r) : Data X where
  size i x := (f.app i x).val.size i (topCell i)
  act {i _j} g x := (f.app i x).val.act g (topCell i)

private lemma eval_chart {n : SimplexCategory} (u : SSet.stdSimplex.obj n ⟶ X)
    (i : C) (x : (SSet.stdSimplex.obj n : Base).obj i) :
    u.app i x = X.map (stdSimplex.objEquiv x).op (yonedaEquiv u) := by
  change u.app i x = (yonedaEquiv.symm (yonedaEquiv u)).app i x
  rw [Equiv.symm_apply_apply]

private lemma glue_chart (f : X ⟶ BG r) (n : SimplexCategory)
    (b : SSet.stdSimplex.obj n ⟶ X) :
    (glue f).pull b = (yonedaEquiv (b ≫ f)).val := by
  let D := yonedaEquiv (b ≫ f)
  have e (i : C) (x : (SSet.stdSimplex.obj n : Base).obj i) :
      f.app i (b.app i x) = pull D (SSet.stdSimplex.map (stdSimplex.objEquiv x)) := by
    change (b ≫ f).app i x = (BG r).map (stdSimplex.objEquiv x).op D
    exact eval_chart (b ≫ f) i x
  have ev (i : C) (x : (SSet.stdSimplex.obj n : Base).obj i) :
      (SSet.stdSimplex.map (stdSimplex.objEquiv x)).app i (topCell i) = x := by
    change stdSimplex.objEquiv.symm (𝟙 _ ≫ stdSimplex.objEquiv x) = x
    rw [Category.id_comp, Equiv.symm_apply_apply]
  apply data_ext
  · funext i x
    change (f.app i (b.app i x)).val.size i (topCell i) = _
    rw [e]
    exact congrArg (D.val.size i) (ev i x)
  · intro i j g x
    change (f.app i (b.app i x)).val.act g (topCell i) = _
    rw [e]
    exact congrArg (D.val.act g) (ev i x)

def decode (f : X ⟶ BG r) : Family r X :=
  ⟨glue f, by
    refine ⟨?_, ?_, ?_⟩
    · intro n b
      rw [glue_chart]
      exact (yonedaEquiv (b ≫ f)).property.localLaw n (𝟙 _)
    · intro n b
      rw [glue_chart]
      exact (yonedaEquiv (b ≫ f)).property.localKan n (𝟙 _)
    · intro b
      generalize_proofs h
      revert h
      rw [glue_chart]
      intro h
      exact (yonedaEquiv (b ≫ f)).property.sphere (𝟙 _)⟩

def classify (D : Family r X) : X ⟶ BG r where
  app i := ↾fun x => pull D (yonedaEquiv.symm x)
  naturality i j g := by
    apply ConcreteCategory.hom_ext
    intro x
    change pull D (yonedaEquiv.symm (X.map g x)) =
      pull D (SSet.stdSimplex.map g.unop ≫ yonedaEquiv.symm x)
    congr 1
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change X.map g x = (yonedaEquiv.symm x).app j
      (stdSimplex.objEquiv.symm (𝟙 _ ≫ g.unop))
    rw [Category.id_comp]
    rfl

theorem classifies : Classifies := by
  intro r
  refine ⟨decode (𝟙 (BG r)), ?_⟩
  intro X D
  refine ⟨classify D, ?_, ?_⟩
  · apply Subtype.ext
    apply data_ext
    · funext i x
      exact congrArg (D.val.size i) (yonedaEquiv.apply_symm_apply x)
    · intro i j g x
      exact congrArg (D.val.act g) (yonedaEquiv.apply_symm_apply x)
  · intro f hf
    subst D
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (f.app i x).val = (glue f).pull (yonedaEquiv.symm x)
    rw [glue_chart, yonedaEquiv_symm_comp, Equiv.apply_symm_apply]

theorem global : Global := by
  intro r X D
  constructor
  · have H (i : C) (x : X.obj i) := D.property.localLaw i.unop (yonedaEquiv.symm x)
    have eval (i : C) (x : X.obj i) : (yonedaEquiv.symm x).app i (topCell i) = x :=
      yonedaEquiv.apply_symm_apply x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j g x a ha
      have h := (H i x).bound g (topCell i) a
      simp only [Data.pull, NatTrans.naturality_apply, eval] at h
      exact h ha
    · intro i j g x a ha
      have h := (H i x).outside g (topCell i) a
      simp only [Data.pull, eval] at h
      exact h ha
    · intro i x a ha
      have h := (H i x).unit i (topCell i) a
      simp only [Data.pull, eval] at h
      exact h ha
    · intro i j k g l x a ha
      have h := (H i x).comp g l (topCell i) a
      simp only [Data.pull, NatTrans.naturality_apply, eval] at h
      exact h ha
  · intro n i b s
    obtain ⟨t,h⟩ := D.property.localKan _ b n i (𝟙 _) ⟨s.val,s.bound,s.nat⟩
    exact ⟨⟨t.val,t.bound,t.nat⟩,h⟩

private lemma coord_eq {A : Type} (s : A → A → Prop) [IsWellOrder A s]
    {o : O} (e : s ≃r ((· < ·) : Set.Iio o → _ → Prop)) :
    o = Ordinal.type s ∧ ∀ a, (e a).val = Ordinal.typein s a := by
  have h : o = Ordinal.type s := by
    have he := e.ordinal_lift_type_eq
    rw [Ordinal.type_lt_Iio] at he
    simpa using he.symm
  subst o
  refine ⟨rfl, fun a => ?_⟩
  have he := (uniqueOrder A A s s).elim (e.trans (Ordinal.enum s)) (RelIso.refl s)
  have ha : Ordinal.enum s (e a) = a := DFunLike.congr_fun he a
  exact (Ordinal.typein_enum s (e a).property).symm.trans (congrArg (Ordinal.typein s) ha)

theorem normalize : Normalize := by
  intro X P
  let _ := P.wo
  let D : Data X := {
    size := fun i x => Ordinal.type (P.lt i x)
    act := fun {i j} g x a => if h : a < Ordinal.type (P.lt i x) then
      Ordinal.typein (P.lt j _) (P.restrict g x (Ordinal.enum (P.lt i x) ⟨a,h⟩)) else 0 }
  refine ⟨D, ⟨?_, ⟨⟨fun i x => (Ordinal.enum (P.lt i x)).symm, ?_⟩⟩⟩, ?_⟩
  · intro i j g x a h
    exact dite_eq_right h
  · intro i j g x a
    dsimp [D]
    simp only [Ordinal.enum_symm_apply_coe, dite_eq_left (Ordinal.typein_lt_type _ _), Ordinal.enum_typein]
  · rintro E ⟨out, ⟨e⟩⟩
    have h (i : C) (x : X.obj i) := coord_eq (P.lt i x) (e.val i x)
    apply data_ext
    · exact funext fun i => funext fun x => (h i x).1
    · intro i j g x
      funext a
      dsimp [D]
      split
      next ha =>
        have he := e.property g x (Ordinal.enum (P.lt i x) ⟨a,ha⟩)
        rw [(h j _).2, (h i x).2, Ordinal.typein_enum] at he
        exact he.symm
      next ha =>
        exact out g x a (by rwa [(h i x).1])

abbrev Cells (D : Data X) (i : C) := Σ x, Set.Iio (D.size i x)

private lemma cells_ext {D : Data X} {i : C} {a b : Cells D i}
    (h : a.1 = b.1) (e : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨x,a⟩
  rcases b with ⟨y,b⟩
  change x = y at h
  subst y
  exact congrArg (Sigma.mk x) (Subtype.ext e)

def total (D : Family r X) : Base where
  obj := Cells D.val
  map g := ↾fun a => ⟨X.map g a.1, D.val.act g a.1 a.2.val,
    (global r X D).1.bound g _ _ a.2.property⟩
  map_id i := by
    apply ConcreteCategory.hom_ext
    intro a
    apply cells_ext (D := D.val) (i := i)
    · exact ConcreteCategory.congr_hom (X.map_id i) a.1
    · exact (global r X D).1.unit i _ _ a.2.property
  map_comp {i j k} g h := by
    apply ConcreteCategory.hom_ext
    intro a
    apply cells_ext (D := D.val) (i := k)
    · exact ConcreteCategory.congr_hom (X.map_comp g h) a.1
    · exact (global r X D).1.comp g h _ _ a.2.property

def proj (D : Family r X) : total D ⟶ X where
  app _ := ↾fun a => a.1
  naturality _ _ _ := rfl

def sectionFrom (D : Family r X) (f : Y ⟶ total D) (b : Y ⟶ X)
    (w : f ≫ proj D = b) : SectionOf D.val b where
  val i y := (f.app i y).2.val
  bound i y := by
    subst b
    exact (f.app i y).2.property
  nat {i j} g y := by
    subst b
    exact congrArg (fun z : Cells D.val j => z.2.val) (f.naturality_apply g y)

def sectionTo (D : Family r X) (b : Y ⟶ X) (s : SectionOf D.val b) : Y ⟶ total D where
  app i := ↾fun y => ⟨b.app i y, s.val i y, s.bound i y⟩
  naturality i j g := by
    apply ConcreteCategory.hom_ext
    intro y
    apply cells_ext (D := D.val) (i := j)
    · exact b.naturality_apply g y
    · exact s.nat g y

theorem proj_fibration (D : Family r X) : Fibration (proj D) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B u hu
  simp only [J, MorphismProperty.iSup_iff] at hu
  obtain ⟨n,⟨i⟩⟩ := hu
  constructor
  intro f b sq
  obtain ⟨t,ht⟩ := (global r _ D).2 n i b (sectionFrom D f _ sq.w)
  refine ⟨⟨sectionTo D b t, ?_, ?_⟩⟩
  · apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    intro y
    apply cells_ext (D := D.val) (i := j)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w.symm j) y
    · exact ht j y
  · rfl

theorem projection : Projection := by
  intro r X D
  exact ⟨total D, proj D, proj_fibration D, fun _ => Equiv.refl _, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- The local tests impose no additional conditions on a global Kan family. -/
theorem good_of_global (D : Data X) (h : Laws D) (k : Kan D)
    (s : ∀ (b : Δ[0] ⟶ X) (l : Laws (D.pull b)),
      SameType (atPoint (D.pull b) l) (Sphere r)) : Good r D := by
  refine ⟨?_, ?_, fun b => s b _⟩
  · intro n b
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j g x a ha
      simp only [Data.pull, NatTrans.naturality_apply]
      exact h.bound g _ _ ha
    · intro i j g x a ha
      exact h.outside g _ _ ha
    · intro i x a ha
      exact h.unit i _ _ ha
    · intro i j l g f x a ha
      simp only [Data.pull, NatTrans.naturality_apply]
      exact h.comp g f _ _ ha
  · intro n b m i c u
    obtain ⟨t,e⟩ := k m i (c ≫ b) ⟨u.val,u.bound,u.nat⟩
    exact ⟨⟨t.val,t.bound,t.nat⟩,e⟩

/-- Isomorphism over the base, including preservation of all lift orders. -/
def OrderedIso (P Q : Presentation X) :=
  { e : ∀ i x, P.lt i x ≃r Q.lt i x //
    ∀ {i j} (g : i ⟶ j) x a, e j _ (P.restrict g x a) = Q.restrict g x (e i x a) }

theorem iso_unique (P Q : Presentation X) : Subsingleton (OrderedIso P Q) := by
  let _ := P.wo
  let _ := Q.wo
  constructor
  intro e f
  apply Subtype.ext
  funext i x
  exact (uniqueOrder _ _ (P.lt i x) (Q.lt i x)).elim _ _

theorem same_code_iff {P Q : Presentation X} {D E : Family r X}
    (p : Coordinates P D.val) (q : Coordinates Q E.val) :
    D = E ↔ Nonempty (OrderedIso P Q) := by
  constructor
  · rintro rfl
    refine ⟨⟨fun i x => (p.val i x).trans (q.val i x).symm, ?_⟩⟩
    intro i j g x a
    apply (q.val j _).injective
    apply Subtype.ext
    simp only [RelIso.trans_apply, RelIso.apply_symm_apply, q.property, p.property]
  · rintro ⟨e⟩
    have t : Coordinates P E.val := by
      refine ⟨fun i x => (e.val i x).trans (q.val i x), ?_⟩
      intro i j g x a
      simp only [RelIso.trans_apply, e.property, q.property]
    exact Subtype.ext ((normalize X P).unique
      ⟨(global r X D).1.outside, ⟨p⟩⟩ ⟨(global r X E).1.outside, ⟨t⟩⟩)

/-- Every code has a presentation by small sets, even though its ordinal
coordinates live in the next universe. -/
theorem small_presentation (D : Family r X) :
    ∃ P : Presentation X, Nonempty (Coordinates P D.val) := by
  let P : Presentation X := {
    lifts := fun i x => (D.val.size i x).ToType
    lt := fun _ _ => (· < ·)
    wo := fun _ _ => inferInstance
    restrict := fun {i j} g x a =>
      let z := Ordinal.ToType.mk.symm a
      Ordinal.ToType.mk ⟨D.val.act g x z.val, (global r X D).1.bound g x _ z.property⟩ }
  refine ⟨P, ⟨⟨fun i x => (Ordinal.ToType.mk (o := D.val.size i x)).symm.toRelIsoLT, ?_⟩⟩⟩
  intro i j g x a
  dsimp [P]
  simp

/-- Restricting the tautological family to a simplex recovers that simplex. -/
theorem tautological_chart (n : SimplexCategory) (D : (BG r).obj (op n)) :
    pull (decode (𝟙 (BG r))) (yonedaEquiv.symm D) = D := by
  apply Subtype.ext
  change (glue (𝟙 (BG r))).pull _ = _
  rw [glue_chart, Category.comp_id, Equiv.apply_symm_apply]

end IndexGeometry.TOP08
