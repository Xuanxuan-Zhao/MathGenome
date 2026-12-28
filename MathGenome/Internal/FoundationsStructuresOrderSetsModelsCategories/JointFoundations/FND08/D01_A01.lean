import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_A01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RightIso
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SliceRestriction

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial
open Specs.JointFoundations.FND08 Blocks Gluing SliceJoinProof
open stdSimplex (objEquiv)
noncomputable section
universe u
namespace JointFoundations.FND08
namespace Outer
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : SSet.{u}}

lemma transfer [Quasicategory X] {x y : X _⦋0⦌} (g : Edge x y)
    (h : InvertibleSegment (yonedaEquiv.symm g.edge)) : IsIso (edgeClass g) := by
  obtain ⟨a,b,e,he,hi⟩ := h
  have eq := SSet.yonedaEquiv.symm.injective he
  have ha := e.src_eq.symm.trans ((congrArg (X.δ 1) eq).trans g.src_eq)
  have hb := e.tgt_eq.symm.trans ((congrArg (X.δ 0) eq).trans g.tgt_eq)
  subst a b
  rwa [← Edge.ext eq]


lemma qcRight [Quasicategory Y] (p : X ⟶ Y) (h : IsRightFibration p) :
    Quasicategory X := by
  have : InnerFibration p := ⟨fun _ _ _ ⟨i,lo,hi⟩ => h _ i lo⟩
  exact quasicategory_of_innerFibration p

lemma reflectRight [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
    (h : IsRightFibration p) (a : Δ[1] ⟶ X) (ha : InvertibleSegment (a ≫ p)) :
    InvertibleSegment a := by
  let g := Edge.mk (yonedaEquiv a) rfl rfl
  refine ⟨_,_,g,Equiv.symm_apply_apply _ _,IsoProof.rightReflect p h g (transfer _ ?_)⟩
  change InvertibleSegment (yonedaEquiv.symm (p.app _ (yonedaEquiv a)))
  rwa [← SSet.yonedaEquiv_symm_comp,Equiv.symm_apply_apply]

lemma liftRight [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
    (h : IsRightFibration p) (a : (Λ[1,0] : SSet) ⟶ X) (b : Δ[1] ⟶ Y)
    (sq : a ≫ p = Λ[1,0].ι ≫ b) (hb : InvertibleSegment b) :
    ∃ z : Δ[1] ⟶ X, Λ[1,0].ι ≫ z = a ∧ z ≫ p = b := by
  let v := horn.ι (0 : Fin 2) 1 (by decide) ≫ a
  have hv : v ≫ p = stdSimplex.δ 1 ≫ b := by
    unfold v
    rw [Category.assoc,sq,horn.ι_ι_assoc]
  have e : Y.δ 1 (yonedaEquiv b) = p.app _ (yonedaEquiv v) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm,← SSet.yonedaEquiv_symm_comp,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply,hv]
  let f := Edge.mk (yonedaEquiv b) e rfl
  obtain ⟨_,g,_,hg,_⟩ := (rightIso p h).2.1 _ _ f
    (transfer _ (by change InvertibleSegment (yonedaEquiv.symm (yonedaEquiv b)); simpa))
  refine ⟨yonedaEquiv.symm g.edge,?_,?_⟩
  · apply horn.hom_ext'
    intro k hk
    have : k = 1 := by fin_cases k <;> simp_all
    subst k
    rw [horn.ι_ι_assoc,stdSimplex.δ_comp_yonedaEquiv_symm,g.src_eq,Equiv.symm_apply_apply]
  · rw [SSet.yonedaEquiv_symm_comp]
    change yonedaEquiv.symm (g.map p).edge = _
    rw [hg]
    exact Equiv.symm_apply_apply _ _


lemma qcLeft [Quasicategory Y] (p : X ⟶ Y) (h : IsLeftFibration p) :
    Quasicategory X := by
  have : InnerFibration p := ⟨fun _ _ _ ⟨i,lo,hi⟩ => h _ i hi⟩
  exact quasicategory_of_innerFibration p

lemma reflectLeft [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
    (h : IsLeftFibration p) (a : Δ[1] ⟶ X) (ha : InvertibleSegment (a ≫ p)) :
    InvertibleSegment a := by
  let g := Edge.mk (yonedaEquiv a) rfl rfl
  refine ⟨_,_,g,Equiv.symm_apply_apply _ _,IsoProof.leftReflect p h g (transfer _ ?_)⟩
  change InvertibleSegment (yonedaEquiv.symm (p.app _ (yonedaEquiv a)))
  rwa [← SSet.yonedaEquiv_symm_comp,Equiv.symm_apply_apply]

lemma liftLeft [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
    (h : IsLeftFibration p) (a : (Λ[1,1] : SSet) ⟶ X) (b : Δ[1] ⟶ Y)
    (sq : a ≫ p = Λ[1,1].ι ≫ b) (hb : InvertibleSegment b) :
    ∃ z : Δ[1] ⟶ X, Λ[1,1].ι ≫ z = a ∧ z ≫ p = b := by
  let v := horn.ι (1 : Fin 2) 0 (by decide) ≫ a
  have hv : v ≫ p = stdSimplex.δ 0 ≫ b := by
    unfold v
    rw [Category.assoc,sq,horn.ι_ι_assoc]
  have e : Y.δ 0 (yonedaEquiv b) = p.app _ (yonedaEquiv v) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm,← SSet.yonedaEquiv_symm_comp,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply,hv]
  let f := Edge.mk (yonedaEquiv b) rfl e
  obtain ⟨_,g,_,hg,_⟩ := (leftIso p h).2.2 _ _ f
    (transfer _ (by change InvertibleSegment (yonedaEquiv.symm (yonedaEquiv b)); simpa))
  refine ⟨yonedaEquiv.symm g.edge,?_,?_⟩
  · apply horn.hom_ext'
    intro k hk
    have : k = 0 := by fin_cases k <;> simp_all
    subst k
    rw [horn.ι_ι_assoc,stdSimplex.δ_comp_yonedaEquiv_symm,g.tgt_eq,Equiv.symm_apply_apply]
  · rw [SSet.yonedaEquiv_symm_comp]
    change yonedaEquiv.symm (g.map p).edge = _
    rw [hg]
    exact Equiv.symm_apply_apply _ _


open R in
lemma boxRight [Quasicategory X] [Quasicategory Y] (π : X ⟶ Y)
    (hp : InnerFibration π) (r : ℕ)
    (l : Join (Λ[1,0] : SSet) Δ[r] ⟶ X)
    (b : Join Δ[1] ∂Δ[r] ⟶ X)
    (y : Join Δ[1] Δ[r] ⟶ Y)
    (h : JoinMap (𝟙 _) ∂Δ[r].ι ≫ l = JoinMap Λ[1,0].ι (𝟙 _) ≫ b)
    (hl : l ≫ π = JoinMap Λ[1,0].ι (𝟙 _) ≫ y)
    (hb : b ≫ π = JoinMap (𝟙 _) ∂Δ[r].ι ≫ y)
    (hi : InvertibleSegment (JoinLeft _ _ ≫ b)) :
    ∃ z, JoinMap Λ[1,0].ι (𝟙 _) ≫ z = l ∧ JoinMap (𝟙 _) ∂Δ[r].ι ≫ z = b ∧ z ≫ π = y := by
    let f := JoinRight _ _ ≫ l
    let u := cur f l rfl
    have eb : JoinRight _ _ ≫ b = ∂Δ[r].ι ≫ f := by
      have e := congrArg (fun g => JoinRight _ _ ≫ g) h
      simp only [right_map_assoc,Category.id_comp] at e
      exact e.symm
    have ey : JoinRight _ _ ≫ y = f ≫ π := by
      unfold f
      rw [Category.assoc,hl,right_map_assoc,Category.id_comp]
    let v := cur (∂Δ[r].ι ≫ f) b eb
    let w := cur (f ≫ π) y ey
    have cv : v ≫ SlicePost (∂Δ[r].ι ≫ f) π = w ≫ SliceRestrict (f ≫ π) ∂Δ[r].ι := by
      apply unc_inj
      unfold v w
      rw [post,res,unc_cur,unc_cur,hb]
    let m := pullback.lift v w cv
    have h₁ := sliceProjectionRight (X := X) inferInstance (∂Δ[r].ι ≫ f)
    have h₂ := relativeTargetRight π inferInstance r f
    have h₃ := sliceBoundaryComparison π hp r f
    have := qcRight _ h₁
    have := qcRight _ h₂
    have := qcRight _ h₃
    have hm : InvertibleSegment m := by
      apply reflectRight _ h₂
      unfold m
      rw [pullback.lift_fst]
      apply reflectRight _ h₁
      rw [← proj]
      unfold v
      rwa [unc_cur]
    have sq : u ≫ SliceBoundaryComparison π r f = Λ[1,0].ι ≫ m := by
      unfold SliceBoundaryComparison m
      apply pullback.hom_ext
      · rw [Category.assoc u,Category.assoc (horn _ _).ι,pullback.lift_fst,pullback.lift_fst]
        apply unc_inj
        unfold u v
        rw [res,pre,unc_cur,unc_cur,h]
      · rw [Category.assoc u,Category.assoc (horn _ _).ι,pullback.lift_snd,pullback.lift_snd]
        apply unc_inj
        unfold u w
        rw [post,pre,unc_cur,unc_cur,hl]
    obtain ⟨z,hz,he⟩ := liftRight _ h₃ u m sq hm
    unfold SliceBoundaryComparison m at he
    have hv := congrArg (fun t => t ≫ pullback.fst _ _) he
    have hw := congrArg (fun t => t ≫ pullback.snd _ _) he
    rw [Category.assoc z,pullback.lift_fst,pullback.lift_fst] at hv
    rw [Category.assoc z,pullback.lift_snd,pullback.lift_snd] at hw
    unfold u at hz
    unfold v at hv
    unfold w at hw
    refine ⟨unc z,?_,?_,by rw [← post,hw,unc_cur]⟩
    · rw [← pre,hz,unc_cur]
    · rw [← res,hv,unc_cur]


open L in
lemma boxLeft [Quasicategory X] [Quasicategory Y] (π : X ⟶ Y)
    (hp : InnerFibration π) (r : ℕ)
    (l : Join ∂Δ[r] Δ[1] ⟶ X)
    (b : Join Δ[r] (Λ[1,1] : SSet) ⟶ X)
    (y : Join Δ[r] Δ[1] ⟶ Y)
    (h : JoinMap (𝟙 _) Λ[1,1].ι ≫ l = JoinMap ∂Δ[r].ι (𝟙 _) ≫ b)
    (hl : l ≫ π = JoinMap ∂Δ[r].ι (𝟙 _) ≫ y)
    (hb : b ≫ π = JoinMap (𝟙 _) Λ[1,1].ι ≫ y)
    (hi : InvertibleSegment (JoinRight _ _ ≫ l)) :
    ∃ z, JoinMap ∂Δ[r].ι (𝟙 _) ≫ z = l ∧ JoinMap (𝟙 _) Λ[1,1].ι ≫ z = b ∧ z ≫ π = y := by
    let f := JoinLeft _ _ ≫ b
    let u := cur f b rfl
    have eb : JoinLeft _ _ ≫ l = ∂Δ[r].ι ≫ f := by
      have e := congrArg (fun g => JoinLeft _ _ ≫ g) h
      simp only [left_map_assoc,Category.id_comp] at e
      exact e
    have ey : JoinLeft _ _ ≫ y = f ≫ π := by
      unfold f
      rw [Category.assoc,hb,left_map_assoc,Category.id_comp]
    let v := cur (∂Δ[r].ι ≫ f) l eb
    let w := cur (f ≫ π) y ey
    have cv : v ≫ DualSlicePost (∂Δ[r].ι ≫ f) π = w ≫ DualSliceRestrict (f ≫ π) ∂Δ[r].ι := by
      apply unc_inj
      unfold v w
      rw [post,res,unc_cur,unc_cur,hl]
    let m := pullback.lift v w cv
    have h₁ := dualSliceProjectionLeft (X := X) inferInstance (∂Δ[r].ι ≫ f)
    have h₂ := relativeTargetLeft π inferInstance r f
    have h₃ := dualSliceBoundaryComparison π hp r f
    have := qcLeft _ h₁
    have := qcLeft _ h₂
    have := qcLeft _ h₃
    have hm : InvertibleSegment m := by
      apply reflectLeft _ h₂
      unfold m
      rw [pullback.lift_fst]
      apply reflectLeft _ h₁
      rw [← proj]
      unfold v
      rwa [unc_cur]
    have sq : u ≫ DualSliceBoundaryComparison π r f = Λ[1,1].ι ≫ m := by
      unfold DualSliceBoundaryComparison m
      apply pullback.hom_ext
      · rw [Category.assoc u,Category.assoc (horn _ _).ι,pullback.lift_fst,pullback.lift_fst]
        apply unc_inj
        unfold u v
        rw [res,pre,unc_cur,unc_cur,h]
      · rw [Category.assoc u,Category.assoc (horn _ _).ι,pullback.lift_snd,pullback.lift_snd]
        apply unc_inj
        unfold u w
        rw [post,pre,unc_cur,unc_cur,hb]
    obtain ⟨z,hz,he⟩ := liftLeft _ h₃ u m sq hm
    unfold DualSliceBoundaryComparison m at he
    have hv := congrArg (fun t => t ≫ pullback.fst _ _) he
    have hw := congrArg (fun t => t ≫ pullback.snd _ _) he
    rw [Category.assoc z,pullback.lift_fst,pullback.lift_fst] at hv
    rw [Category.assoc z,pullback.lift_snd,pullback.lift_snd] at hw
    unfold u at hz
    unfold v at hv
    unfold w at hw
    refine ⟨unc z,?_,?_,by rw [← post,hw,unc_cur]⟩
    · rw [← res,hv,unc_cur]
    · rw [← pre,hz,unc_cur]

section
variable {p q : SimplexCategory} (U : (Std.{u} p).Subcomplex) (V : (Std.{u} q).Subcomplex)
  (i : Fin ((cat p q).len+1))

structure Omissions : Prop where
  L : ∀ {r} (a : r ⟶ p), objEquiv.symm a ∈ U.obj (op r) ↔
    ∃ j, (left p q).toOrderHom j ≠ i ∧ j ∉ Set.range a.toOrderHom
  R : ∀ {s} (c : s ⟶ q), objEquiv.symm c ∈ V.obj (op s) ↔
    ∃ j, (right p q).toOrderHom j ≠ i ∧ j ∉ Set.range c.toOrderHom
  front : ∃ j, (left p q).toOrderHom j ≠ i
  back : ∃ j, (right p q).toOrderHom j ≠ i

lemma cover (h : Omissions U V i) (t : SimplexCategory) (a : t ⟶ cat p q) :
    (∃ x, Rel (flat U.ι (𝟙 (Std q))) (flat (𝟙 (Std p)) V.ι) a x) ↔
      objEquiv.{u}.symm a ∈ (horn _ i).obj (op t) := by
  rw [mem_horn_iff_notMem_range]
  simp only [exists_prop]
  change _ ↔ ∃ j, j ≠ i ∧ j ∉ Set.range a.toOrderHom
  induction t,a using splitMap with
  | l t a =>
    obtain ⟨j,hj⟩ := h.back
    exact iff_of_true ⟨_,.inr ⟨F (objEquiv.symm a),rfl,rfl⟩⟩
      ⟨_,hj,fun ⟨k,e⟩ => disjointLR (a.toOrderHom k) j e⟩
  | b t a =>
    obtain ⟨j,hj⟩ := h.front
    exact iff_of_true ⟨_,.inl ⟨G (objEquiv.symm a),rfl,rfl⟩⟩
      ⟨_,hj,fun ⟨k,e⟩ => disjointLR j (a.toOrderHom k) e.symm⟩
  | m r s a c =>
    simp only [relM, exists_or, exists_comm (α := (Std _).obj _) (β := _), exists_eq',
      exists_prop, and_true]
    rw [h.L,h.R]
    constructor
    · rintro (⟨j,hj,e⟩|⟨j,hj,e⟩)
      · exact ⟨_,hj,mt (rangeL a c j).mp e⟩
      · exact ⟨_,hj,mt (rangeR a c j).mp e⟩
    · rintro ⟨j,hj,e⟩
      rcases decomp j with ⟨k,rfl⟩|⟨k,rfl⟩
      · exact .inl ⟨_,hj,mt (rangeL a c k).mpr e⟩
      · exact .inr ⟨_,hj,mt (rangeR a c k).mpr e⟩

lemma pieces (h : Omissions U V i) :
    ∃ (l : Join U (Std q) ⟶ (horn _ i : SSet))
      (b : Join (Std p) V ⟶ (horn _ i : SSet)),
      l ≫ (horn _ i).ι = flat U.ι (𝟙 (Std q)) ∧
      b ≫ (horn _ i).ι = flat (𝟙 (Std p)) V.ι ∧
      JoinMap (𝟙 _) V.ι ≫ l = JoinMap U.ι (𝟙 _) ≫ b ∧
      ∀ (X : SSet.{u}) (s t : (horn _ i : SSet) ⟶ X),
        l ≫ s = l ≫ t → b ≫ s = b ≫ t → s = t := by
  let H := horn.{u} _ i
  let l : Join U (Std q) ⟶ H := Subcomplex.lift (flat U.ι (𝟙 (Std q))) (by
    rintro t _ ⟨z,rfl⟩
    exact (cover U V i h t.unop _).mp ⟨_,.inl ⟨z,rfl,rfl⟩⟩)
  let b : Join (Std p) V ⟶ H := Subcomplex.lift (flat (𝟙 (Std p)) V.ι) (by
    rintro t _ ⟨z,rfl⟩
    exact (cover U V i h t.unop _).mp ⟨_,.inr ⟨z,rfl,rfl⟩⟩)
  have hl : l ≫ H.ι = flat U.ι (𝟙 (Std q)) := rfl
  have hb : b ≫ H.ι = flat (𝟙 (Std p)) V.ι := rfl
  refine ⟨l,b,hl,hb,?_,?_⟩
  · apply (cancel_mono H.ι).mp
    rw [Category.assoc,Category.assoc,hl,hb]
    simp only [flat,← Category.assoc,join_comp,Category.id_comp,Category.comp_id]
  · intro X s t el eb
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro x
    obtain ⟨_,e⟩ := (cover U V i h k.unop (objEquiv x.val)).mpr
      (by rw [Equiv.symm_apply_apply]; exact x.property)
    rcases e with ⟨z,ez,_⟩|⟨z,ez,_⟩
    · have ex : l.app k z = x := Subtype.ext (objEquiv.injective ez)
      rw [← ex]
      exact congrArg (fun g : Join U (Std q) ⟶ X => NatTrans.app g k z) el
    · have ex : b.app k z = x := Subtype.ext (objEquiv.injective ez)
      rw [← ex]
      exact congrArg (fun g : Join (Std p) V ⟶ X => NatTrans.app g k z) eb
end

lemma firstPieces (r : ℕ) :
    Omissions.{u} (p := ⦋1⦌) (q := ⦋r⦌) Λ[1,0] ∂Δ[r] 0 := by
  constructor
  · intro t a
    rw [mem_horn_iff_notMem_range]
    simp only [exists_prop]
    constructor
    · rintro ⟨j,h,e⟩; exact ⟨j,fun he => h (injL (show _ = (left ⦋1⦌ ⦋r⦌).toOrderHom 0 from he)),e⟩
    · rintro ⟨j,h,e⟩; exact ⟨j,fun he => h (by rw [he]; rfl),e⟩
  · intro t a
    rw [mem_boundary_iff_notMem_range]
    have h (j : Fin (r+1)) : (right ⦋1⦌ ⦋r⦌).toOrderHom j ≠ 0 :=
      (disjointLR 0 j).symm
    simp only [h,ne_eq,not_false_eq_true,true_and]
    rfl
  · exact ⟨1,fun e => Nat.one_ne_zero (congrArg Fin.val e)⟩
  · exact ⟨0,(disjointLR 0 0).symm⟩

lemma lastPieces (r : ℕ) :
    Omissions.{u} (p := ⦋r⦌) (q := ⦋1⦌) ∂Δ[r] Λ[1,1] (Fin.last _) := by
  change Omissions _ _ ((right ⦋r⦌ ⦋1⦌).toOrderHom 1)
  constructor
  · intro t a
    rw [mem_boundary_iff_notMem_range]
    constructor
    · rintro ⟨j,e⟩; exact ⟨j,disjointLR _ _,e⟩
    · rintro ⟨j,_,e⟩; exact ⟨j,e⟩
  · intro t a
    rw [mem_horn_iff_notMem_range]
    simp only [exists_prop]
    constructor
    · rintro ⟨j,h,e⟩; exact ⟨j,fun he => h (injR he),e⟩
    · rintro ⟨j,h,e⟩; exact ⟨j,fun he => h (by rw [he]),e⟩
  · exact ⟨0,disjointLR _ _⟩
  · exact ⟨0,fun e => zero_ne_one (injR e)⟩

lemma bothOuter [Quasicategory X] [Quasicategory Y] (π : X ⟶ Y)
    (hp : InnerFibration π) : BothOuter π := by
  intro r
  constructor
  · intro a y sq e he hi
    obtain ⟨l,b,hl,hb,h,ext⟩ := pieces _ _ _ (firstPieces.{u} r)
    let E := JoinSimplexIso.{u} ⦋1⦌ ⦋r⦌
    have eq : JoinLeft _ _ ≫ b = e := by
      apply (cancel_mono (horn _ 0).ι).mp
      rw [Category.assoc,hb,he]
      rfl
    obtain ⟨z,zl,zb,zy⟩ := boxRight π hp r (l ≫ a) (b ≫ a) (E.hom ≫ y)
      (by rw [← Category.assoc,h,Category.assoc])
      (by rw [Category.assoc,sq,← Category.assoc,hl]; rfl)
      (by rw [Category.assoc,sq,← Category.assoc,hb]; rfl)
      (by rw [← Category.assoc,eq]; exact hi)
    refine ⟨E.inv ≫ z,ext _ _ _ ?_ ?_,by rw [Category.assoc,zy,Iso.inv_hom_id_assoc]⟩
    · rw [← Category.assoc,hl]
      unfold flat
      rw [Category.assoc,Iso.hom_inv_id_assoc,zl]
    · rw [← Category.assoc,hb]
      unfold flat
      rw [Category.assoc,Iso.hom_inv_id_assoc,zb]
  · intro a y sq e he hi
    obtain ⟨l,b,hl,hb,h,ext⟩ := pieces _ _ _ (lastPieces.{u} r)
    let E := JoinSimplexIso.{u} ⦋r⦌ ⦋1⦌
    have eq : JoinRight _ _ ≫ l = e := by
      apply (cancel_mono (horn _ (Fin.last _)).ι).mp
      erw [Category.assoc,hl,he]
      rfl
    obtain ⟨z,zl,zb,zy⟩ := boxLeft π hp r (l ≫ a) (b ≫ a) (E.hom ≫ y)
      (by erw [← Category.assoc,h,Category.assoc])
      (by erw [Category.assoc,sq,← Category.assoc,hl]; rfl)
      (by erw [Category.assoc,sq,← Category.assoc,hb]; rfl)
      (by erw [← Category.assoc,eq]; exact hi)
    refine ⟨E.inv ≫ z,ext _ _ _ ?_ ?_,by erw [Category.assoc,zy,Iso.inv_hom_id_assoc]⟩
    · erw [← Category.assoc,hl]
      unfold flat
      erw [Category.assoc,Iso.hom_inv_id_assoc,zl]
    · erw [← Category.assoc,hb]
      unfold flat
      erw [Category.assoc,Iso.hom_inv_id_assoc,zb]

lemma qcPoint (h : IsTerminal Y) : Quasicategory Y := by
  apply (quasicategory_iff_of_isTerminal (𝟙 Y) h).mpr
  exact ⟨fun _ _ _ _ => by infer_instance⟩

lemma absolute (X : SSet.{u}) [Quasicategory X] : BothOuter (terminal.from X) := by
  have := qcPoint (terminalIsTerminal (C := SSet.{u}))
  exact bothOuter _ inferInstance

lemma rightKan (π : X ⟶ Y) (hp : IsRightFibration π) (h : IsTerminal Y) :
    KanComplex X := by
  have := qcPoint h
  have := qcRight π hp
  have allEdges (a : Δ[1] ⟶ X) : InvertibleSegment a := by
    apply reflectRight π hp
    let x := yonedaEquiv (h.from Δ[0])
    exact ⟨x,x,.id x,h.hom_ext _ _,by rw [edgeTheory.unit]; infer_instance⟩
  have first (r : ℕ) (a : (Λ[2+r,0] : SSet) ⟶ X) :
      ∃ z : Δ[2+r] ⟶ X, Λ[2+r,0].ι ≫ z = a := by
    obtain ⟨_,b,_,hb,_⟩ := pieces _ _ _ (firstPieces.{u} r)
    obtain ⟨z,hz,_⟩ := (absolute X r).1 a (terminal.from _) (by subsingleton)
      (JoinLeft _ _ ≫ b) (by rw [Category.assoc,hb]; rfl) (allEdges _)
    exact ⟨z,hz⟩
  have fill (n : ℕ) (i : Fin (n+2)) (a : (Λ[n+1,i] : SSet) ⟶ X) :
      ∃ z : Δ[n+1] ⟶ X, Λ[n+1,i].ι ≫ z = a := by
    by_cases e : i = 0
    · subst i
      cases n with
      | zero =>
        let v := horn.ι (0 : Fin 2) 1 (by decide) ≫ a
        refine ⟨stdSimplex.σ 0 ≫ v,horn.hom_ext' ?_⟩
        intro j hj
        have : j = 1 := by fin_cases j <;> simp_all
        subst j
        rw [horn.ι_ι_assoc,← Category.assoc]
        rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ stdSimplex.σ 0) (𝟙 _),
          Category.id_comp]
      | succ r =>
        have aux (k : ℕ) (hk : k = 2+r) (b : (Λ[k,0] : SSet) ⟶ X) :
            ∃ z : Δ[k] ⟶ X, Λ[k,0].ι ≫ z = b := by
          subst k
          exact first r b
        exact aux _ (by omega) a
    · have : HasLiftingProperty Λ[n+1,i].ι π := hp n i (Fin.pos_of_ne_zero e)
      have sq : CommSq a Λ[n+1,i].ι π (h.from _) := ⟨h.hom_ext _ _⟩
      exact ⟨sq.lift,sq.fac_left⟩
  apply KanComplex.iff.mpr
  intro n i f hf
  obtain ⟨z,hz⟩ := fill n i hf.desc
  refine ⟨z,fun j hj => ?_⟩
  rw [← horn.ι_ι_assoc i j hj,hz,hf.ι_desc]

end Outer

theorem oneSidedLifts : OneSidedLifts.{u} := by
  refine ⟨fun p hp => (rightIso p hp).1,fun p hp => Outer.bothOuter p hp,
    fun X => Outer.absolute X,?_⟩
  intro X Y p hp y
  apply Outer.rightKan (pullback.snd p y) _ stdSimplex.isTerminalObj₀
  intro n i hi
  have := hp n i hi
  infer_instance

end JointFoundations.FND08
