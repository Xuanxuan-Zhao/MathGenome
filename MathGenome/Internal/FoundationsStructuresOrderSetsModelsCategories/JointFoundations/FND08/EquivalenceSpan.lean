import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EquivalenceSpan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_A02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Prism
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RealizationHomotopy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.QEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial
open Specs.JointFoundations.FND08 Span Prism
noncomputable section
universe u
namespace JointFoundations.FND08
namespace SpanProof
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y Z : SSet.{u}} {n : ℕ}

lemma diagram (m : ℕ) :
    Subcomplex.MulticoequalizerDiagram (boundary.{u} m)
      (ι := Fin (m+1)) (fun j => stdSimplex.face {j}ᶜ)
      (fun j k => stdSimplex.face {j,k}ᶜ) where
  iSup_eq := by rw [boundary_eq_iSup]
  eq_inf j k := by rw [stdSimplex.face_inter_face]; congr; aesop

def Compatible (f : Fin (n+2) → (Δ[n] ⟶ X)) : Prop :=
  match n with
  | 0 => True
  | k+1 => ∀ i j : Fin (k+3), ∀ h : i < j,
      stdSimplex.δ (j.pred (Fin.ne_zero_of_lt h)) ≫ f i =
      stdSimplex.δ (i.castPred (Fin.ne_last_of_lt h)) ≫ f j

open stdSimplex in
lemma glue (f : Fin (n+2) → (Δ[n] ⟶ X)) (hf : Compatible f) :
    ∃ g : (∂Δ[n+1] : SSet) ⟶ X, ∀ j, boundary.ι j ≫ g = f j := by
  let c : Multicofork ((diagram.{u} (n+1)).multispanIndex.toLinearOrder.map
      Subcomplex.toSSetFunctor) :=
    Multicofork.ofπ _ X (fun j => (faceSingletonComplIso j).inv ≫ f j) (by
      cases n with
      | zero =>
        rintro ⟨⟨i,j⟩,h : i < j⟩
        apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro a
        have e : ({i,j}ᶜ : Finset (Fin 2)) = ∅ := by
          fin_cases i <;> fin_cases j <;> first | decide | omega
        have ha : a.val ∈ (face {i,j}ᶜ).obj t := a.property
        rw [e,face_empty] at ha
        exact False.elim ha
      | succ k =>
        rintro ⟨⟨i,j⟩,h : i < j⟩
        dsimp
        rw [homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred_assoc _ _ h,
          homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred_assoc _ _ h,
          show _ = _ from hf i j h])
  let L := (diagram.{u} (n+1)).isColimit'
  refine ⟨L.desc c, fun j => ?_⟩
  rw [← cancel_epi (faceSingletonComplIso j).inv]
  simpa using! L.fac c (.right j)

open EdgeProof
variable {x y : X _⦋0⦌}

def faces (a : (∂Δ[n] : SSet) ⟶ MapR x y) : Fin (n+2) → (Δ[n] ⟶ X) :=
  match n with
  | 0 => fun j => if j = 0 then SSet.const y else SSet.const x
  | k+1 => fun j => if h : j = Fin.last (k+2) then SSet.const x else
      raw (SSet.yonedaEquiv (boundary.ι (j.castPred h) ≫ a))

lemma faces_cast (a : (∂Δ[n+1] : SSet) ⟶ MapR x y) (i : Fin (n+2)) :
    faces a i.castSucc = raw (SSet.yonedaEquiv (boundary.ι i ≫ a)) := by simp [faces]

lemma compat (a : (∂Δ[n] : SSet) ⟶ MapR x y) : Compatible (faces a) := by
  cases n with
  | zero => trivial
  | succ n =>
    intro i j h
    obtain ⟨i,rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
    rw [faces_cast]
    by_cases e : j = Fin.last (n+2)
    · subst j
      rw [show faces a (Fin.last (n+2)) = SSet.const x by simp [faces], comp_const]
      exact base _
    obtain ⟨j,rfl⟩ := j.eq_castSucc_of_ne_last e
    rw [faces_cast]
    have lt := Fin.castSucc_lt_castSucc_iff.mp h
    cases n with
    | zero =>
      have ei : i = 0 := by apply Fin.ext; change _ = (0 : ℕ); omega
      have ej : j = 1 := by apply Fin.ext; change _ = (1 : ℕ); omega
      subst i j
      have t (k : Fin 2) := tip (SSet.yonedaEquiv (boundary.ι k ≫ a))
      simp only [right_zero] at t
      exact (t 0).trans (t 1).symm
    | succ n =>
      have c : stdSimplex.δ (j.pred (Fin.ne_zero_of_lt lt)) ≫ boundary.ι i ≫ a =
          stdSimplex.δ (i.castPred (Fin.ne_last_of_lt lt)) ≫ boundary.ι j ≫ a := by
        rw [← Category.assoc,← Category.assoc]
        congr 1
        obtain ⟨i,rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt lt)
        obtain ⟨j,rfl⟩ := j.eq_succ_of_ne_zero (Fin.ne_zero_of_lt lt)
        rw [← cancel_mono (boundary _).ι, Category.assoc, Category.assoc,
          boundary.ι_ι,boundary.ι_ι,Fin.pred_succ,Fin.castPred_castSucc,
          stdSimplex.δ_comp_δ (by grind)]
      apply_fun SSet.yonedaEquiv at c
      rw [stdSimplex.yonedaEquiv_δ_comp,stdSimplex.yonedaEquiv_δ_comp] at c
      have d := congrArg raw c
      rw [face,face] at d
      exact d

lemma rawPost (p : X ⟶ Y) (t : (MapR x y) _⦋n⦌) :
    raw ((MapRPost x y p).app _ t) = raw t ≫ p := by
  change 𝟙 _ ≫ raw t ≫ p = _
  rw [Category.id_comp]

lemma sideSquare (p : X ⟶ Y) (a : (∂Δ[n] : SSet) ⟶ MapR x y)
    (g : (∂Δ[n+1] : SSet) ⟶ X) (hg : ∀ j, boundary.ι j ≫ g = faces a j)
    (d : Δ[n] ⟶ MapR (p.app _ x) (p.app _ y))
    (h : a ≫ MapRPost x y p = ∂Δ[n].ι ≫ d) :
    g ≫ p = ∂Δ[n+1].ι ≫ raw (SSet.yonedaEquiv d) := by
  apply boundary.hom_ext
  intro j
  rw [← Category.assoc,hg,← Category.assoc,boundary.ι_ι]
  by_cases e : j = Fin.last (n+1)
  · subst j
    rw [show faces a (Fin.last (n+1)) = SSet.const x by cases n <;> simp [faces,Fin.last],
      const_comp,base]
  obtain ⟨j,rfl⟩ := j.eq_castSucc_of_ne_last e
  cases n with
  | zero =>
    fin_cases j
    have t := tip (SSet.yonedaEquiv d)
    rw [right_zero] at t
    change SSet.const y ≫ p = _
    rw [const_comp]
    exact t.symm
  | succ n =>
    rw [faces_cast,← rawPost,← face]
    congr 1
    rw [← stdSimplex.yonedaEquiv_δ_comp,← boundary.ι_ι,Category.assoc,← h,
      ← Category.assoc]
    rfl

lemma realize (a : (∂Δ[n] : SSet) ⟶ MapR x y)
    (z : Δ[n+1] ⟶ X) (hz : ∀ j, stdSimplex.δ j ≫ z = faces a j) :
    ∃ t : (MapR x y) _⦋n⦌, raw t = z ∧ ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm t = a := by
  have l := hz (Fin.last _)
  rw [show faces a (Fin.last (n+1)) = SSet.const x by cases n <;> simp [faces,Fin.last]] at l
  have r : SSet.stdSimplex.map (Blocks.right ⦋n⦌ ⦋0⦌) ≫ z = SSet.const y := by
    cases n with
    | zero => rw [right_zero]; exact hz 0
    | succ n =>
      have e := hz (Fin.castSucc 0)
      rw [faces_cast] at e
      exact tip_of_face z 0 _ e
  obtain ⟨t,ht⟩ := makePoint z l r
  refine ⟨t,ht,?_⟩
  cases n with
  | zero => exact boundary.hom_ext₀
  | succ n =>
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc,boundary.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply raw_inj
    rw [face,ht,hz,faces_cast]

def un (f : X ⟶ Ar Y) : X ⊗ Δ[1] ⟶ Y := f ▷ Δ[1] ≫ run Y

lemma un_eq (f : X ⟶ Ar Y) : un f = (β_ _ _).hom ≫ uncurry f := by
  rw [un,run,uncurry_eq,← Category.assoc,BraidedCategory.braiding_naturality_left,Category.assoc]

lemma un_trans (H : X ⊗ Δ[1] ⟶ Y) : un (Span.transpose H) = H := by
  rw [un_eq,Span.transpose,uncurry_curry,SymmetricCategory.braiding_swap_eq_inv_braiding]
  simp

lemma un_pre (p : Z ⟶ X) (f : X ⟶ Ar Y) : un (p ≫ f) = p ▷ Δ[1] ≫ un f := by
  simp [un]

lemma un_inj : Function.Injective (un (X := X) (Y := Y)) := by
  intro f g h
  rw [un_eq,un_eq] at h
  exact uncurry_injective ((cancel_epi _).mp h)

lemma atEnd (f : X ⟶ Ar Y) (b : Bool) : f ≫ ev Y b = endAt X b ≫ un f := by
  cases b <;> simp [ev,endAt,un,← Category.assoc,ι₀_comp,ι₁_comp]

variable {m : ℕ}
def wall (m : ℕ) (b : Bool) :
    (∂Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ (stage m b 0 : SSet) :=
  Subcomplex.lift (∂Δ[m].ι ▷ Δ[1]) (by
    rintro t _ ⟨z,rfl⟩
    exact Or.inl z.1.property)

def floorMap (m : ℕ) (b : Bool) : Δ[m] ⟶ (stage.{u} m b 0 : SSet) :=
  Subcomplex.lift (endAt _ b) (by
    rintro t _ ⟨z,rfl⟩
    exact Or.inr (fun i h => False.elim (h (by cases b <;> rfl))))

lemma assemble (b : Bool) (f : (∂Δ[m] : SSet) ⊗ Δ[1] ⟶ Y) (d : Δ[m] ⟶ Y)
    (e : endAt _ b ≫ f = ∂Δ[m].ι ≫ d) :
    ∃ w : (stage m b 0 : SSet) ⟶ Y, wall m b ≫ w = f ∧ floorMap m b ≫ w = d := by
  classical
  let A := (stage.{u} m b 0).toSSet
  let val (t : SimplexCategoryᵒᵖ) (z : A.obj t) : Y.obj t :=
    if h : z.val.1 ∈ (boundary m).obj t then f.app _ (⟨z.val.1,h⟩,z.val.2)
    else d.app _ z.val.1
  have side (t) (z : ((∂Δ[m] : SSet) ⊗ Δ[1]).obj t) :
      val t ((wall m b).app t z) = f.app t z := by
    dsimp only [val]
    split
    · rfl
    · rename_i h; exact False.elim (h z.1.property)
  have bottom (t) (z : (Δ[m] : SSet).obj t) :
      val t ((floorMap m b).app t z) = d.app t z := by
    dsimp only [val]
    split
    · rename_i h
      cases b <;> exact congr($(e).app t (⟨z,h⟩ : (∂Δ[m] : SSet).obj t))
    · cases b <;> rfl
  let w : A ⟶ Y := {
    app t := TypeCat.ofHom (val t)
    naturality := by
      intro t s k
      apply ConcreteCategory.hom_ext
      intro z
      change val s (A.map k z) = Y.map k (val t z)
      rcases z.property with h|h
      · let a : ((∂Δ[m] : SSet) ⊗ Δ[1]).obj t := (⟨z.val.1,h⟩,z.val.2)
        rw [show z = (wall m b).app t a from rfl,← NatTrans.naturality_apply,side,side,
          NatTrans.naturality_apply]
      · have hz : z = (floorMap m b).app t z.val.1 := by
          apply Subtype.ext
          apply Prod.ext
          · cases b <;> rfl
          · obtain ⟨⟨r⟩⟩ := t
            ext i
            have hi : stdSimplex.asOrderHom z.val.2 i = time b := by
              by_contra hn
              exact Nat.not_lt_zero _ (h i hn)
            cases b <;> exact congrArg Fin.val hi
        rw [hz,← NatTrans.naturality_apply,bottom,bottom,NatTrans.naturality_apply] }
  exact ⟨w,NatTrans.ext (funext fun t => ConcreteCategory.hom_ext _ _ (side t)),
    NatTrans.ext (funext fun t => ConcreteCategory.hom_ext _ _ (bottom t))⟩

lemma verticalData (a : (∂Δ[n] : SSet) ⟶ MapR x y)
    (g : (∂Δ[n+1] : SSet) ⟶ X) (hg : ∀ j, boundary.ι j ≫ g = faces a j)
    (b : Bool) :
    ∃ k : Δ[1] ⟶ (∂Δ[n+1] : SSet),
      lift (k ≫ ∂Δ[n+1].ι) (𝟙 Δ[1]) =
        vertical (if b then Fin.last (n+1) else (0 : Fin (n+2))) ∧
      k ≫ g = SSet.const (if b then y else x) := by
  cases b with
  | false =>
    let c := SimplexCategory.const ⦋1⦌ ⦋n⦌ 0
    refine ⟨SSet.stdSimplex.map c ≫ boundary.ι (Fin.last _),?_,?_⟩
    · rw [Category.assoc,boundary.ι_ι]
      exact rfl
    · rw [Category.assoc,hg,show faces a (Fin.last (n+1)) = SSet.const x by
        cases n <;> simp [faces,Fin.last],comp_const]
      rfl
  | true =>
    let c := SimplexCategory.const ⦋1⦌ ⦋n⦌ (Fin.last n)
    refine ⟨SSet.stdSimplex.map c ≫ boundary.ι 0,?_,?_⟩
    · rw [Category.assoc,boundary.ι_ι]
      change lift (SSet.stdSimplex.map c ≫ SSet.stdSimplex.map (SimplexCategory.δ _)) _ = _
      rw [← Functor.map_comp]
      unfold vertical
      congr 2
    · rw [Category.assoc,hg]
      cases n with
      | zero => exact comp_const _ _
      | succ n =>
        have e : c = toPoint ⦋1⦌ ≫ Blocks.right ⦋n⦌ ⦋0⦌ := rfl
        rw [e,Functor.map_comp,Category.assoc]
        have h := faces_cast a (0 : Fin (n+2))
        change faces a 0 = _ at h
        rw [h,tip,comp_const]
        rfl

lemma fill [Quasicategory Y] (b : Bool) (g : (∂Δ[m] : SSet) ⟶ Ar Y)
    (d : Δ[m] ⟶ Y) (h : g ≫ ev Y b = ∂Δ[m].ι ≫ d) (hm : 0 < m)
    (k : Δ[1] ⟶ (∂Δ[m] : SSet))
    (hk : lift (k ≫ ∂Δ[m].ι) (𝟙 Δ[1]) =
        vertical (if b then Fin.last m else (0 : Fin (m+1))))
    (v : (Ar Y) _⦋0⦌) (hv : k ≫ g = SSet.const v)
    (hi : InvertibleSegment (segment v)) :
    ∃ z : Δ[m] ⟶ Ar Y, ∂Δ[m].ι ≫ z = g ∧ z ≫ ev Y b = d := by
  rw [atEnd] at h
  obtain ⟨w,hw,he⟩ := assemble b (un g) d h
  have qc := Outer.qcPoint (terminalIsTerminal (C := SSet.{u}))
  have edge : ∃ e : Δ[1] ⟶ (stage m b 0 : SSet),
      e ≫ (stage m b 0).ι = vertical (if b then Fin.last m else (0 : Fin (m+1))) ∧
      InvertibleSegment (e ≫ w) := by
    refine ⟨lift k (𝟙 _) ≫ wall m b,?_,?_⟩
    · exact hk
    · rw [Category.assoc,hw,un,← Category.assoc,
        show lift k (𝟙 _) ≫ g ▷ Δ[1] = lift (k ≫ g) (𝟙 _) from rfl,hv]
      exact hi
  obtain ⟨z,hz,_⟩ := prismExtensions.1 (terminal.from Y) inferInstance m hm b w
    (terminal.from _) (by subsingleton) edge
  refine ⟨Span.transpose z,un_inj ?_,?_⟩
  · rw [un_pre,un_trans,← hw,← hz]
    rfl
  · rw [atEnd,un_trans,← he,← hz]
    rfl

lemma lifts [Quasicategory Y] (u v : (Ar Y) _⦋0⦌)
    (hu : InvertibleSegment (segment u)) (hv : InvertibleSegment (segment v)) (b : Bool) :
    IsTrivialKanFibration (MapRPost u v (ev Y b)) := by
  intro n
  constructor
  intro a d sq
  obtain ⟨g,hg⟩ := glue _ (compat a)
  have h := sideSquare (ev Y b) a g hg d sq.w
  obtain ⟨k,hk,ek⟩ := verticalData a g hg b
  obtain ⟨z,hz,ez⟩ := fill b g _ h (Nat.succ_pos _) k hk _ ek (by cases b <;> assumption)
  have f (j : Fin (n+2)) : stdSimplex.δ j ≫ z = faces a j := by
    rw [← boundary.ι_ι,Category.assoc,hz,hg]
  obtain ⟨t,ht,et⟩ := realize a z f
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm t,et,?_⟩
  rw [SSet.yonedaEquiv_symm_comp]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply raw_inj
  rw [rawPost,ht,ez]

lemma weak (p : X ⟶ Y) (h : IsTrivialKanFibration p) : WeakHomotopyEquivalence p := by
  obtain ⟨s,hs,H,h₀,h₁,_⟩ := sectionHomotopy p h
  apply homotopyEquivalenceWeak
  refine ⟨s,Relation.EqvGen.rel _ _ ⟨⟨H,h₀,h₁,?_⟩⟩,hs ▸ ?_⟩
  · ext t a
    exact False.elim a.1.property
  · exact Relation.EqvGen.refl _

lemma compHEq (x y : X _⦋0⦌) (f : X ⟶ Y) (g : Y ⟶ Z) (r : X ⟶ Z) (e : f ≫ g = r) :
    HEq (MapRPost x y f ≫ MapRPost _ _ g) (MapRPost x y r) := by
  subst r
  apply heq_of_eq
  apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro a
  obtain ⟨⟨n⟩⟩ := t
  apply raw_inj
  change raw ((MapRPost _ _ g).app _ ((MapRPost x y f).app _ a)) = _
  rw [rawPost,rawPost,Category.assoc]
  exact (rawPost (f ≫ g) a).symm

lemma run_post (p : Y ⟶ Z) :
    ((ihom (Δ[1] : SSet)).map p) ▷ Δ[1] ≫ run Z = run Y ≫ p := by
  change un _ = _
  rw [un_eq,uncurry_ihom_map,run,Category.assoc]

lemma seg_post (p : Y ⟶ Z) (a : (Ar Y) _⦋0⦌) :
    segment (((ihom (Δ[1] : SSet)).map p).app _ a) = segment a ≫ p := by
  let q := (ihom (Δ[1] : SSet)).map p
  unfold Span.segment
  rw [Category.assoc,← run_post,← Category.assoc,
    show lift (SSet.const a) (𝟙 Δ[1]) ≫ q ▷ Δ[1] =
      lift (SSet.const a ≫ q) (𝟙 Δ[1]) from rfl,const_comp]

end SpanProof
open SpanProof
set_option backward.isDefEq.respectTransparency false

theorem spanEvaluations : Evaluations.{u} := by
  intro Y _
  refine ⟨inferInstance,?_⟩
  intro a c ha hc b
  exact ⟨lifts a c ha hc b, weak _ (lifts a c ha hc b)⟩

theorem spanNaturality : Naturality.{u} := by
  intro Y Z _ _ p q
  constructor
  · intro a ha
    rw [seg_post]
    obtain ⟨x,y,e,h,hi⟩ := ha
    refine ⟨_,_,e.map p,?_,?_⟩
    · rw [← h,SSet.yonedaEquiv_symm_comp]
      rfl
    · rw [← edgeTheory.push_class]
      exact (edgeTheory.map p).map_isIso (edgeClass e)
  · intro b
    have h : ev Y b ≫ p = q ≫ ev Z b := by
      rw [atEnd q,ev,Category.assoc,un,run_post]
    refine ⟨h,fun a c => ?_⟩
    exact (compHEq a c _ _ _ h).trans (compHEq a c q (ev Z b) _ rfl).symm

theorem spanSimultaneous : Simultaneous.{u} := by
  intro X Y _ _ F G H h T
  have h₀ : T ≫ ev Y false = F := by rw [atEnd,un_trans]; exact h.1
  have h₁ : T ≫ ev Y true = G := by rw [atEnd,un_trans]; exact h.2.1
  refine ⟨h₀,h₁,?_,fun x y => ⟨compHEq x y _ _ _ h₀,compHEq x y _ _ _ h₁⟩⟩
  intro x
  obtain ⟨e,he,hi⟩ := h.2.2 x
  refine ⟨_,_,e,he.trans ?_,hi⟩
  have t : T ▷ Δ[1] ≫ run Y = H := un_trans H
  unfold Span.segment
  rw [← t,← Category.assoc,
    show lift (SSet.const x) (𝟙 Δ[1]) ≫ T ▷ Δ[1] =
      lift (SSet.const x ≫ T) (𝟙 Δ[1]) from rfl,const_comp]

end JointFoundations.FND08
