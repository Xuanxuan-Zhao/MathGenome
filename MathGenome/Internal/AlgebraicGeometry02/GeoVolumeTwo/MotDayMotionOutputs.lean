import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayStrongTransitions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayMixedTransport
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayMotionOutputs
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayRelativeInterpolation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open Mot Mot.SmallCategories MotYonedaFree MotMappingCore MotMappingCore.Pointwise
open SSet SSet.HomotopyCategory Opposite Long

variable {A B D U V : SSet.{v}}
abbrev SpaceOf (A B : SSet.{v}) := (core (Mapping A B)).toSSet
variable {m : SimplexCategory}
abbrev act (d : U ⟶ SpaceOf A D) (z : U.obj (op m)) (x : A.obj (op m)) :=
  (uncurry (d ≫ (core _).ι)).app _ (x,z)

lemma actExt {d e : U ⟶ SpaceOf A D}
    (h : ∀ m (z : U.obj (op m)) x, act d z x = act e z x) : d = e := by
  apply (cancel_mono (core _).ι).mp
  suffices uncurry (d ≫ (core _).ι) = uncurry (e ≫ (core _).ι) by
    simpa only [curry_uncurry] using congrArg curry this
  ext l z
  exact h l.unop z.2 z.1

lemma actPull (d : U ⟶ SpaceOf A D) (f : V ⟶ U) (z : V.obj (op m)) x :
    act (f ≫ d) z x = act d (f.app _ z) x := by
  unfold act
  rw [Category.assoc,uncurry_natural_left]
  rfl

lemma actEncode (d : U ⟶ SpaceOf A D) (z : U.obj (op m)) :
    act d z = run (Core.family (d.app _ z).val) := by
  have h : SSet.yonedaEquiv.symm (d.app _ z).val =
      SSet.yonedaEquiv.symm z ≫ d ≫ (core _).ι := by
    rw [SSet.yonedaEquiv_symm_comp]
    rfl
  unfold Core.family
  rw [h,uncurry_natural_left]
  funext x
  change _ = (uncurry (d ≫ (core _).ι)).app _ (x,(SSet.yonedaEquiv.symm z).app _
    (stdSimplex.objEquiv.symm (𝟙 m)))
  rw [show (SSet.yonedaEquiv.symm z).app _ (stdSimplex.objEquiv.symm (𝟙 m)) = z from
    SSet.yonedaEquiv.apply_symm_apply z]

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open SSet Mot Mot.SmallCategories MotMappingCore MotKan Opposite
variable {U V A B D : SSet.{v}}

/-- Replace the end of a path by moving backwards along another path.
The deformation stays constant over the prescribed subcomplex. -/
lemma correctEnd [B.KanComplex] (S : U.Subcomplex) (K L : U ⊗ Δ[1] ⟶ B)
    (e : ι₁ ≫ L = ι₁ ≫ K) (h : (S.ι ▷ _) ≫ L = fst _ _ ≫ S.ι ≫ ι₁ ≫ K) :
    ∃ R : U ⊗ Δ[1] ⟶ B, ι₀ ≫ R = ι₀ ≫ K ∧ ι₁ ≫ R = ι₀ ≫ L ∧
      (S.ι ▷ _) ≫ R = (S.ι ▷ _) ≫ K := by
  let P := Subcomplex.unionProd.isPushout S ∂Δ[1]
  let Q := P.map (tensorRight Δ[1])
  let a := interchange U ≫ both (fst _ _ ≫ ι₀ ≫ K) L
  let b := fst ((S : SSet) ⊗ Δ[1]) Δ[1] ≫ (S.ι ▷ _) ≫ K
  have w : ((S.ι ▷ (∂Δ[1] : SSet)) ▷ Δ[1]) ≫ a =
      (((S : SSet) ◁ ∂Δ[1].ι) ▷ Δ[1]) ≫ b := by
    apply sideExt
    · rfl
    · exact h
  let c := Q.desc _ _ w
  let j := Subcomplex.unionProd.ι₁ S ∂Δ[1]
  let k := Subcomplex.unionProd.ι₂ S ∂Δ[1]
  have cj : (j ▷ _) ≫ c = a := Q.inl_desc _ _ w
  have ck : (k ▷ _) ≫ c = b := Q.inr_desc _ _ w
  let T := S.unionProd ∂Δ[1]
  have agree : ι₁ ≫ c = T.ι ≫ K := by
    apply P.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₁_comp_assoc,cj]
      apply both_ext
      · rfl
      · exact e
    · change k ≫ _ = k ≫ _
      rw [← ι₁_comp_assoc,ck]
      rfl
  obtain ⟨W,_,fac,_⟩ := prism T (terminal.from B) 1 K c (terminal.from _)
    (by simp) (by simp) agree
  refine ⟨ι₀ ≫ W,?_,?_,?_⟩
  · change (ins U 0 ≫ j ≫ T.ι) ≫ ι₀ ≫ W = _
    rw [Category.assoc,Category.assoc,← ι₀_comp_assoc,fac,← ι₀_comp_assoc,cj]
    rfl
  · change (ins U 1 ≫ j ≫ T.ι) ≫ ι₀ ≫ W = _
    rw [Category.assoc,Category.assoc,← ι₀_comp_assoc,fac,← ι₀_comp_assoc,cj]
    rfl
  · change (k ≫ T.ι) ≫ ι₀ ≫ W = _
    rw [Category.assoc,← ι₀_comp_assoc,fac,← ι₀_comp_assoc,ck]
    rfl

/-- Relative path lifting for the orientation in which the projected action
comes last. The opposite endpoint is prescribed on the entire parameter. -/
lemma liftEnd [A.Quasicategory] [B.Quasicategory] {p : A ⟶ B}
    (hp : CategoricalEquivalence p) (S : U.Subcomplex)
    (a : (S : SSet) ⟶ (core A).toSSet) (b : U ⟶ (core B).toSSet)
    (H : (S : SSet) ⊗ Δ[1] ⟶ (core B).toSSet)
    (l : ι₀ ≫ H = S.ι ≫ b) (r : ι₁ ≫ H = a ≫ Core.induced p) :
    ∃ (d : U ⟶ (core A).toSSet) (K : U ⊗ Δ[1] ⟶ (core B).toSSet),
      S.ι ≫ d = a ∧ (S.ι ▷ _) ≫ K = H ∧ ι₀ ≫ K = b ∧ ι₁ ≫ K = d ≫ Core.induced p := by
  have : (core B).toSSet.KanComplex := Invariance.coreKan
  obtain ⟨K,start,side,_⟩ := prism S (terminal.from (core B).toSSet) 0 b H
    (terminal.from _) (by simp) (by simp) l
  have eq : S.ι ≫ ι₁ ≫ K = a ≫ Core.induced p := by rw [← ι₁_comp_assoc,side,r]
  let C := curry (snd Δ[1] (S : SSet) ≫ a ≫ Core.induced p)
  have ev (i : Fin 2) : C ≫ evalAt _ 1 i = a ≫ Core.induced p := by
    rw [← end_uncurry]
    unfold C
    rw [uncurry_curry]
    rfl
  obtain ⟨d,L,da,ss,ll,rr⟩ := Invariance.liftComparison hp S.ι a (ι₁ ≫ K) C
    (ev 0) ((ev 1).trans eq.symm)
  let R := (β_ U Δ[1]).hom ≫ uncurry L
  have E : ι₁ ≫ R = ι₁ ≫ K := (end_uncurry L 1).trans rr
  have sideR : (S.ι ▷ _) ≫ R = fst _ _ ≫ S.ι ≫ ι₁ ≫ K := by
    unfold R
    rw [← Category.assoc,BraidedCategory.braiding_naturality_left,Category.assoc,
      ← uncurry_natural_left,ss,eq]
    unfold C
    rw [uncurry_curry]
    rfl
  obtain ⟨D,left,right,wall⟩ := correctEnd S K R E sideR
  exact ⟨d,D,da,wall.trans side,left.trans start,right.trans ((end_uncurry L 0).trans ll)⟩


abbrev post (A : SSet.{v}) (p : B ⟶ D) := Core.induced ((ihom A).map p)

lemma actPost (a : U ⟶ SpaceOf A B) (p : B ⟶ D)
    {m : SimplexCategory} (z : U.obj (op m)) x :
    act (a ≫ post A p) z x = p.app _ (act a z x) := by
  unfold act
  change (uncurry ((a ≫ (core _).ι) ≫ (ihom A).map p)).app _ (x,z) = _
  rw [uncurry_natural_right]
  rfl

variable {k : ℕ}
lemma combinePost [D.Quasicategory] (a : Fin k → (U ⟶ SpaceOf A D)) (j : Fin k) :
    Core.combine a ≫ post A (Operations.entry D k j) = a j := by
  apply actExt
  intro m z x
  rw [actPost,actEncode,actEncode]
  change run (Core.family (Core.encode (Operations.collect fun i =>
    Core.family ((a i).app _ z).val))) x j = _
  rw [Core.family_encode]
  rfl

lemma combineSegal [D.Quasicategory] (a : U ⟶ SpaceOf A B) (p : Fin k → (B ⟶ D)) :
    Core.combine (fun i => a ≫ post A (p i)) = a ≫ post A (Operations.collect p) := by
  apply actExt
  intro m z x
  funext j
  have e := congrArg (fun f : U ⟶ SpaceOf A D => act f z x)
    (combinePost (fun i => a ≫ post A (p i)) j)
  dsimp only at e
  rw [actPost,actPost] at e
  rw [actPost]
  exact e

/-- Lift a whole family of projected paths at once, including an empty family.
Only the map to the product must be an equivalence. -/
lemma liftOutputs [B.Quasicategory] [D.Quasicategory]
    (p : Fin k → (B ⟶ D)) (hp : CategoricalEquivalence (Operations.collect p))
    (S : U.Subcomplex) (a : (S : SSet) ⟶ SpaceOf A B)
    (b : Fin k → (U ⟶ SpaceOf A D))
    (H : Fin k → ((S : SSet) ⊗ Δ[1] ⟶ SpaceOf A D))
    (l : ∀ i, ι₀ ≫ H i = S.ι ≫ b i)
    (r : ∀ i, ι₁ ≫ H i = a ≫ post A (p i)) :
    ∃ (d : U ⟶ SpaceOf A B) (K : Fin k → (U ⊗ Δ[1] ⟶ SpaceOf A D)),
      S.ι ≫ d = a ∧ ∀ i, (S.ι ▷ _) ≫ K i = H i ∧ ι₀ ≫ K i = b i ∧
        ι₁ ≫ K i = d ≫ post A (p i) := by
  have := Core.powerQuasi D k
  have left : ι₀ ≫ Core.combine H = S.ι ≫ Core.combine b := by
    rw [Core.combine_pre,Core.combine_pre,funext l]
  have right : ι₁ ≫ Core.combine H = a ≫ post A (Operations.collect p) := by
    rw [Core.combine_pre,funext r,combineSegal]
  obtain ⟨d,K,da,w,e,f⟩ := liftEnd (Invariance.postCat hp A) S a
    (Core.combine b) (Core.combine H) left right
  refine ⟨d,fun i => K ≫ post A (Operations.entry D k i),da,fun i => ⟨?_,?_,?_⟩⟩
  · rw [← Category.assoc,w,combinePost]
  · rw [← Category.assoc,e,combinePost]
  · rw [← Category.assoc,f]
    change (d ≫ post A (Operations.collect p)) ≫ _ = _
    rw [← combineSegal,combinePost]

lemma segalLift (E : SymmetricMonoidal.{v}) (k : ℕ)
    (S : U.Subcomplex) (a : (S : SSet) ⟶ SpaceOf A (value E.val k))
    (b : Fin k → (U ⟶ SpaceOf A (value E.val 1)))
    (H : Fin k → ((S : SSet) ⊗ Δ[1] ⟶ SpaceOf A (value E.val 1)))
    (l : ∀ i, ι₀ ≫ H i = S.ι ≫ b i)
    (r : ∀ i, ι₁ ≫ H i = a ≫ post A (projection E.val k i)) :
    ∃ (d : U ⟶ SpaceOf A (value E.val k))
      (K : Fin k → (U ⊗ Δ[1] ⟶ SpaceOf A (value E.val 1))),
      S.ι ≫ d = a ∧ ∀ i, (S.ι ▷ _) ≫ K i = H i ∧ ι₀ ≫ K i = b i ∧
        ι₁ ≫ K i = d ≫ post A (projection E.val k i) := by
  have q (i : ℕ) : (value E.val i).Quasicategory :=
    ((E.val.app _ (nerveEquiv.symm ⟨i⟩) : CoherentSimplex SSet.Quasicategory true ⦋0⦌).ob 0).property
  have := q k
  have := q 1
  exact liftOutputs (projection E.val k) (E.property k) S a b H l r
end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open SSet Mot Mot.SmallCategories MotMappingCore MotKan Opposite

open MotMappingCore.LongHom
variable {n m : SimplexCategory} {j k : Index n}

lemma beforeLast (adj : j.val + 1 = k.val) : j < k := Fin.lt_def.mpr (Nat.lt_of_succ_le adj.le)

/-- Append the last vertex, with the penultimate vertex controlled by a bit. -/
def append (hj : 0 < j) (adj : j.val + 1 = k.val) :
    Core.flags.{v} 0 j ⊗ Δ[1] ⟶ Core.flags 0 k where
  app _ := ↾fun z => ⟨⟨fun t => insert k {x | x ∈ z.1.down.val t ∧
      (x ≠ j ∨ stdSimplex.asOrderHom z.2 t = 1)}, by
    constructor
    · intro t u h x hx
      rcases hx with e|⟨g,d⟩
      · exact Or.inl e
      · refine Or.inr ⟨z.1.down.property.1 h g, d.imp_right fun e => ?_⟩
        exact le_antisymm (Fin.le_last _) (e ▸ (stdSimplex.asOrderHom z.2).monotone h)
    · intro t
      refine ⟨Or.inr ⟨(z.1.down.property.2 t).1, Or.inl hj.ne⟩,Or.inl rfl,?_⟩
      rintro x (rfl|⟨g,_⟩)
      · exact ⟨Fin.zero_le _,le_rfl⟩
      · exact ⟨Fin.zero_le _,((z.1.down.property.2 t).2.2 g).2.trans (beforeLast adj).le⟩⟩⟩
  naturality := by intros; rfl

def forgetLast (hj : 0 < j) (adj : j.val + 1 = k.val) :
    Core.flags.{v} 0 k ⟶ Core.flags 0 j where
  app _ := ↾fun z => ⟨⟨fun t => insert j {x | x ∈ z.down.val t ∧ x < j}, by
    constructor
    · intro t u h x hx
      exact hx.imp_right fun g => ⟨z.down.property.1 h g.1,g.2⟩
    · intro t
      refine ⟨Or.inr ⟨(z.down.property.2 t).1,hj⟩,Or.inl rfl,?_⟩
      rintro x (rfl|⟨_,l⟩)
      · exact ⟨Fin.zero_le _,le_rfl⟩
      · exact ⟨Fin.zero_le _,l.le⟩⟩⟩
  naturality := by intros; rfl

open Classical in
def member (j k : Index n) : Core.flags.{v} 0 k ⟶ Δ[1] where
  app _ := ↾fun z => stdSimplex.objMk ⟨fun t => if j ∈ z.down.val t then 1 else 0,by
    intro t u h
    dsimp
    split_ifs with a b
    · exact le_rfl
    · exact False.elim (b (z.down.property.1 h a))
    all_goals exact Fin.zero_le _⟩
  naturality := by intros; rfl

lemma member_one (z : (Core.flags.{v} 0 k).obj (op m)) (i : Index m) :
    stdSimplex.asOrderHom ((member j k).app _ z) i = 1 ↔ j ∈ z.down.val i := by
  classical
  change (if j ∈ z.down.val i then (1 : Fin 2) else 0) = 1 ↔ _
  split <;> simp_all

def lastCube (hj : 0 < j) (adj : j.val + 1 = k.val) :
    Core.flags.{v} 0 j ⊗ Δ[1] ≅ Core.flags 0 k where
  hom := append hj adj
  inv := CartesianMonoidalCategory.lift (forgetLast hj adj) (member j k)
  hom_inv_id := by
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro z
    apply Prod.ext
    · apply ULift.ext
      apply Subtype.ext
      funext t
      ext x
      change (x = j ∨ (x = k ∨ x ∈ z.1.down.val t ∧
        (x ≠ j ∨ stdSimplex.asOrderHom z.2 t = 1)) ∧ x < j) ↔ x ∈ z.1.down.val t
      have h := beforeLast adj
      constructor
      · rintro (rfl|⟨rfl|⟨g,_⟩,l⟩)
        · exact (z.1.down.property.2 t).2.1
        · exact False.elim (h.not_ge l.le)
        · exact g
      · intro g
        rcases (((z.1.down.property.2 t).2.2 g).2).eq_or_lt with e|lt
        · exact Or.inl e
        · exact Or.inr ⟨Or.inr ⟨g,Or.inl lt.ne⟩,lt⟩
    · apply stdSimplex.ext
      intro t
      have e := member_one (j := j) ((append hj adj).app l z) t
      change _ ↔ j = k ∨ j ∈ z.1.down.val t ∧
        (j ≠ j ∨ stdSimplex.asOrderHom z.2 t = 1) at e
      simp only [(beforeLast adj).ne,ne_eq,not_true_eq_false,false_or,
        (z.1.down.property.2 t).2.1,true_and] at e
      exact (show ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b by decide) _ _ e
  inv_hom_id := by
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro z
    apply ULift.ext
    apply Subtype.ext
    funext t
    ext x
    change (x = k ∨ (x = j ∨ x ∈ z.down.val t ∧ x < j) ∧
      (x ≠ j ∨ stdSimplex.asOrderHom ((member j k).app l z) t = 1)) ↔ x ∈ z.down.val t
    rw [member_one]
    constructor
    · rintro (rfl|⟨rfl|⟨g,_⟩,w⟩)
      · exact (z.down.property.2 t).2.1
      · exact w.resolve_left (not_not.mpr rfl)
      · exact g
    · intro g
      have hx : x ≤ k := ((z.down.property.2 t).2.2 g).2
      by_cases e : x = k
      · exact Or.inl e
      by_cases q : x = j
      · exact Or.inr ⟨Or.inl q,Or.inr (q ▸ g)⟩
      exact Or.inr ⟨Or.inr ⟨g,lt_of_le_of_ne (Fin.le_def.mpr (Nat.le_of_succ_le_succ ((Fin.lt_def.mp (lt_of_le_of_ne hx e)).trans_eq adj.symm))) q⟩,Or.inl q⟩

/-- In a last horn the compulsory part of either long row consists of
shared internal vertices strictly before j, or omitted vertices up to j. -/
lemma cutIff (hj : 0 < j) (adj : j.val + 1 = k.val) (last : k = Fin.last n.len)
    {b : Index n} (_jb : j ≤ b) {s : Flag n m} (h : Admissible 0 b s) :
    Nonempty (Cut k 0 b s) ↔ (∃ r, 0 < r ∧ r < j ∧ ∀ t, r ∈ s t) ∨
      ∃ r, 0 < r ∧ r ≤ j ∧ ∀ t, r ∉ s t := by
  have le (r : Index n) (ne : r ≠ k) : r ≤ j := by
    have l : r < k := lt_of_le_of_ne (last.symm ▸ Fin.le_last _) ne
    exact Fin.le_def.mpr (Nat.le_of_succ_le_succ ((Fin.lt_def.mp l).trans_eq adj.symm))
  have z := hj.trans (beforeLast adj)
  constructor
  · rintro ⟨c⟩
    by_cases left : c.j = 0
    · obtain ⟨r,ne,miss⟩ := c.right
      have mr : ∀ t, r ∉ s t := fun t u => miss t
        ⟨u,left.symm ▸ Fin.zero_le _,((h.2 t).2.2 u).2⟩
      exact Or.inr ⟨r,Fin.pos_of_ne_zero (fun e => mr 0 (e.symm ▸ (h.2 0).1)),le r ne,mr⟩
    rcases lt_or_ge c.j j with l|l
    · exact Or.inl ⟨_,Fin.pos_of_ne_zero left,l,c.mem⟩
    obtain ⟨r,ne,miss⟩ := c.left
    have mr : ∀ t, r ∉ s t := fun t u => miss t ⟨u,Fin.zero_le _,(le r ne).trans l⟩
    exact Or.inr ⟨r,Fin.pos_of_ne_zero (fun e => mr 0 (e.symm ▸ (h.2 0).1)),le r ne,mr⟩
  · rintro (⟨r,lr,rj,mem⟩|⟨r,lr,rj,miss⟩)
    · exact ⟨⟨r,mem,⟨j,(beforeLast adj).ne,fun _ e => rj.not_ge e.2.2⟩,
        ⟨0,z.ne,fun _ e => lr.not_ge e.2.1⟩⟩⟩
    · exact ⟨atStart h ⟨r,(rj.trans_lt (beforeLast adj)).ne,miss⟩⟩

lemma rimIff (hj : 0 < j) (adj : j.val + 1 = k.val) (last : k = Fin.last n.len)
    (z : (Core.flags.{v} 0 j).obj (op m)) :
    Nonempty (Cut k 0 j z.down.val) ↔ z ∈ (box 0 j 0).obj (op m) := by
  rw [cutIff hj adj last le_rfl z.down.property]
  constructor
  · rintro (⟨r,l,b,v⟩|⟨r,l,b,w⟩)
    · exact ⟨r,l,b,Or.inl v⟩
    · exact ⟨r,l,lt_of_le_of_ne b (fun e => w 0 (e.symm ▸ (z.down.property.2 0).2.1)),
        Or.inr ⟨l.ne',w⟩⟩
  · rintro ⟨r,l,b,v|⟨_,w⟩⟩
    · exact Or.inl ⟨r,l,b,v⟩
    · exact Or.inr ⟨r,l,b.le,w⟩

lemma wallIff (hj : 0 < j) (adj : j.val + 1 = k.val) (last : k = Fin.last n.len)
    (z : (Core.flags.{v} 0 j).obj (op m)) (u : (Δ[1] : SSet.{v}).obj (op m)) :
    Nonempty (Cut k 0 k ((append hj adj).app _ (z,u)).down.val) ↔
    z ∈ (box 0 j 0).obj (op m) ∨ u = stdSimplex.const 1 0 _ := by
  let s := ((append hj adj).app _ (z,u)).down.val
  have small (r : Index n) (hr : r < j) (t) : r ∈ s t ↔ r ∈ z.down.val t :=
    ⟨fun e => (e.resolve_left (hr.trans (beforeLast adj)).ne).1,
      fun e => Or.inr ⟨e,Or.inl hr.ne⟩⟩
  have eq (t) : j ∈ s t ↔ stdSimplex.asOrderHom u t = 1 :=
    ⟨fun e => ((e.resolve_left (beforeLast adj).ne).2).resolve_left (not_not.mpr rfl),
      fun e => Or.inr ⟨(z.down.property.2 t).2.1,Or.inr e⟩⟩
  rw [cutIff hj adj last (beforeLast adj).le ((append hj adj).app _ (z,u)).down.property]
  constructor
  · rintro (⟨r,l,b,v⟩|⟨r,l,b,w⟩)
    · exact Or.inl ⟨r,l,b,Or.inl fun t => (small r b t).mp (v t)⟩
    rcases b.eq_or_lt with e|lt
    · subst r
      right
      apply stdSimplex.ext
      intro t
      exact (show ∀ i : Fin 2, i ≠ 1 → i = 0 by decide) _ (fun e => w t ((eq t).mpr e))
    · exact Or.inl ⟨r,l,lt,Or.inr ⟨l.ne',fun t h => w t ((small r lt t).mpr h)⟩⟩
  · rintro (⟨r,l,b,v|⟨_,w⟩⟩|rfl)
    · exact Or.inl ⟨r,l,b,fun t => (small r b t).mpr (v t)⟩
    · exact Or.inr ⟨r,l,b.le,fun t h => w t ((small r b t).mp h)⟩
    · exact Or.inr ⟨j,hj,le_rfl,fun t h => (show (0 : Fin 2) ≠ 1 by decide) ((eq t).mp h)⟩
end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open SSet Mot MotKan
variable {U A B D : SSet.{v}} {k : ℕ}

/-- The first interval is motion time and the second records membership of
the penultimate vertex. Glue the entire bit paths at both motion endpoints
to those on the rim before doing the simultaneous lift. -/
lemma liftRim [B.Quasicategory] [D.Quasicategory]
    (p : Fin k → (B ⟶ D)) (hp : CategoricalEquivalence (Operations.collect p))
    (S : U.Subcomplex)
    (a : (S : SSet) ⊗ Δ[1] ⟶ SpaceOf A B)
    (e : Fin 2 → (U ⟶ SpaceOf A B))
    (b : Fin k → (U ⊗ Δ[1] ⟶ SpaceOf A D))
    (H : Fin k → (((S : SSet) ⊗ Δ[1]) ⊗ Δ[1] ⟶ SpaceOf A D))
    (L : Fin k → Fin 2 → (U ⊗ Δ[1] ⟶ SpaceOf A D))
    (ea : ∀ t, MotKan.endpoint _ t ≫ a = S.ι ≫ e t)
    (eh : ∀ i t, (MotKan.endpoint _ t ▷ _) ≫ H i = (S.ι ▷ _) ≫ L i t)
    (lh : ∀ i, ι₀ ≫ H i = (S.ι ▷ _) ≫ b i)
    (rh : ∀ i, ι₁ ≫ H i = a ≫ post A (p i))
    (ll : ∀ i t, ι₀ ≫ L i t = MotKan.endpoint _ t ≫ b i)
    (rl : ∀ i t, ι₁ ≫ L i t = e t ≫ post A (p i)) :
    ∃ (d : U ⊗ Δ[1] ⟶ SpaceOf A B)
      (K : Fin k → ((U ⊗ Δ[1]) ⊗ Δ[1] ⟶ SpaceOf A D)),
      (S.ι ▷ _) ≫ d = a ∧ (∀ t, MotKan.endpoint _ t ≫ d = e t) ∧
      ∀ i, ((S.ι ▷ _) ▷ _) ≫ K i = H i ∧
        (∀ t, (MotKan.endpoint _ t ▷ _) ≫ K i = L i t) ∧
        ι₀ ≫ K i = b i ∧ ι₁ ≫ K i = d ≫ post A (p i) := by
  let P := Subcomplex.unionProd.isPushout S ∂Δ[1]
  let Q := P.map (tensorRight Δ[1])
  let T := S.unionProd ∂Δ[1]
  let j := Subcomplex.unionProd.ι₁ S ∂Δ[1]
  let r := Subcomplex.unionProd.ι₂ S ∂Δ[1]
  have w : (S.ι ▷ (∂Δ[1] : SSet)) ≫ both (e 0) (e 1) =
      ((S : SSet) ◁ ∂Δ[1].ι) ≫ a := by
    apply both_ext
    · exact (ea 0).symm
    · exact (ea 1).symm
  let c := P.desc _ _ w
  have cj : j ≫ c = both (e 0) (e 1) := P.inl_desc _ _ w
  have cr : r ≫ c = a := P.inr_desc _ _ w
  let f (i) := interchange U ≫ both (L i 0) (L i 1)
  have g (i) : ((S.ι ▷ (∂Δ[1] : SSet)) ▷ Δ[1]) ≫ f i =
      (((S : SSet) ◁ ∂Δ[1].ι) ▷ Δ[1]) ≫ H i := by
    apply sideExt
    · exact (eh i 0).symm
    · exact (eh i 1).symm
  let h (i) := Q.desc _ _ (g i)
  have hj (i) : (j ▷ _) ≫ h i = f i := Q.inl_desc _ _ (g i)
  have hr (i) : (r ▷ _) ≫ h i = H i := Q.inr_desc _ _ (g i)
  have left (i) : ι₀ ≫ h i = T.ι ≫ b i := by
    apply P.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₀_comp_assoc,hj]
      apply both_ext
      · exact ll i 0
      · exact ll i 1
    · change r ≫ _ = r ≫ _
      rw [← ι₀_comp_assoc,hr]
      exact lh i
  have right (i) : ι₁ ≫ h i = c ≫ post A (p i) := by
    apply P.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₁_comp_assoc,hj,← Category.assoc j,cj]
      apply both_ext
      · exact rl i 0
      · exact rl i 1
    · change r ≫ _ = r ≫ _
      rw [← ι₁_comp_assoc,hr,← Category.assoc,cr,rh]
  obtain ⟨d,K,dc,hK⟩ := liftOutputs p hp T c b h left right
  refine ⟨d,K,?_,?_,fun i => ⟨?_,?_,(hK i).2⟩⟩
  · exact (congrArg (r ≫ ·) dc).trans cr
  · intro t
    have eq := (congrArg (j ≫ ·) dc).trans cj
    fin_cases t
    · exact congrArg (ins U 0 ≫ ·) eq
    · exact congrArg (ins U 1 ≫ ·) eq
  · exact (congrArg ((r ▷ Δ[1]) ≫ ·) (hK i).1).trans (hr i)
  · intro t
    have eq := (congrArg ((j ▷ Δ[1]) ≫ ·) (hK i).1).trans (hj i)
    fin_cases t
    · exact congrArg ((ins U 0 ▷ Δ[1]) ≫ ·) eq
    · exact congrArg ((ins U 1 ▷ Δ[1]) ≫ ·) eq

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open SSet Mot Mot.Day Opposite Long Gluing Transitions MotMappingCore
variable {F G E : SymmetricMonoidal.{v}} {J : Vertex (strong F G)}
    {N d k : ℕ} {b : Δ[N] ⟶ strong F E}
    {h : Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}

lemma atTwo (hh : Family.{u,v} J b h) {n : SimplexCategory}
    (x : base.obj (op n)) (w : (Δ[N] : SSet.{v+1}).obj (op n)) :
    tile h x (n.const ⦋2⦌ 2) w = E.val.app _ x := by
  have e := congrArg (fun f => uncurry (uncurry f)) hh.2.1
  dsimp only [edgeRestriction] at e
  rw [uncurry_pre_app,uncurry_natural_left] at e
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app e (op n))
    (show (base ⊗ (Δ[1] ⊗ Δ[N])).obj (op n) from
      (x,stdSimplex.const 1 1 _,w))
  have p := (prismEquiv Δ[N] F.val E.val b).property.2
  have r := (ConcreteCategory.congr_hom (NatTrans.congr_app p (op n)) (show (base ⊗ Δ[N]).obj (op n) from (x,w)))
  exact q.trans r

lemma lastTime {y : (domain.{v} Δ[N]) _⦋d⦌} (hy : Relevant y) :
    stdSimplex.asOrderHom y.1 (Fin.last d) = 2 := by
  obtain ⟨r,hr⟩ := hy.2.2.1
  exact le_antisymm (Fin.le_last _) (hr ▸ (stdSimplex.asOrderHom y.1).monotone (Fin.le_last r))

lemma crossing {y : (domain.{v} Δ[N]) _⦋d⦌} (hy : Relevant y) :
    0 < d ∧ stdSimplex.asOrderHom y.1 0 < 2 := by
  obtain ⟨r,hr⟩ := hy.2.1
  have le := (stdSimplex.asOrderHom y.1).monotone (Fin.zero_le r)
  rw [hr] at le
  have lt := le.trans_lt (show (1 : Fin 3) < 2 by decide)
  refine ⟨Nat.pos_of_ne_zero ?_,lt⟩
  intro e
  subst d
  exact lt.ne (lastTime hy)

lemma appendedEdge (hh : Family.{u,v} J b h)
    {y : (domain.{v} Δ[N]) _⦋d⦌} (hy : Relevant y) {i : Fin k}
    {z : (domain.{v} Δ[N]) _⦋d+1⦌} (hz : Appended y i z) :
    (tile h z.2.1 (stdSimplex.objEquiv z.1) z.2.2).restrict (lastEdge d) =
      arrow E.val k i := by
  have t : lastEdge d ≫ stdSimplex.objEquiv z.1 = ⦋1⦌.const ⦋2⦌ 2 := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext a
    fin_cases a
    · have q := lastTime hy
      rw [← hz.1] at q
      change stdSimplex.asOrderHom z.1 ((Fin.last (d+1)).succAbove (Fin.last d)) = 2 at q
      rw [Fin.succAbove_last] at q
      exact q
    · exact hz.2.1
  rw [Outer.tileFace,t,hz.2.2.2,atTwo hh]
  rfl

lemma projectionRealized (hh : Family.{u,v} J b h)
    {y : (domain.{v} Δ[N]) _⦋d⦌} (hy : Relevant y) {i : Fin k}
    {z : (domain.{v} Δ[N]) _⦋d+1⦌} (hz : Appended y i z) :
    Monoidal.Realizes
      ((tile h z.2.1 (stdSimplex.objEquiv z.1) z.2.2).restrict (lastEdge d))
      (projection E.val k i) := by
  rw [appendedEdge hh hy hz]
  exact moveRealizes E.val (n := k) (k := 1) (inert k i)

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open SSet Mot Mot.Day Opposite Long Gluing Transitions Interpolation
variable {N d k : ℕ} {l m : SimplexCategory}
  {h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})}
  {S : (Δ[d] : SSet.{v+1}).Subcomplex} {y : (domain.{v} Δ[N]) _⦋d⦌}

abbrev Inside (S : (Δ[d] : SSet.{v}).Subcomplex) (p : l ⟶ ⦋d⦌) :=
  stdSimplex.objEquiv.symm p ∈ S.obj (op l)

structure Prescription (h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v}))
    (S : (Δ[d] : SSet.{v+1}).Subcomplex) (y : (domain.{v} Δ[N]) _⦋d⦌) where
  get : ∀ {l : SimplexCategory} (p : l ⟶ ⦋d⦌), Inside S p → Track.{v} l
  natural : ∀ {l m} (p : l ⟶ ⦋d⦌) e (f : m ⟶ l) g,
    (get p e).restrict f = get (f ≫ p) g
  ends : ∀ {l} (p : l ⟶ ⦋d⦌) e j, (get p e).atTime j = (endsAt h y j).restrict p
  stable : ∀ {l} (p : l ⟶ ⦋d⦌) e, (get p e).Stable (p ≫ stdSimplex.objEquiv y.1)

def prescribe (a : (S : SSet) ⟶ total h)
    (w : a ≫ proj h = S.ι ≫ SSet.yonedaEquiv.symm y) : Prescription h S y where
  get p e := (a.app _ ⟨stdSimplex.objEquiv.symm p,e⟩).val.2
  natural p e f g := by
    have eq := NatTrans.naturality_apply a f.op ⟨stdSimplex.objEquiv.symm p,e⟩
    exact congrArg (fun z : Data h _ => z.val.2) eq.symm
  ends p e j := by
    let z : (S : SSet).obj _ := ⟨stdSimplex.objEquiv.symm p,e⟩
    have eq : (a.app _ z).val.1 = (domain Δ[N]).map p.op y :=
      congrArg (fun f : (S : SSet) ⟶ domain Δ[N] => f.app _ z) w
    exact ((a.app _ z).property.2 j).trans
      ((congrArg (fun t => endsAt h t j) eq).trans
        (Outer.tileFace (h j) y.2.1 (stdSimplex.objEquiv y.1) y.2.2 p).symm)
  stable p e := by
    let z : (S : SSet).obj _ := ⟨stdSimplex.objEquiv.symm p,e⟩
    have eq : (a.app _ z).val.1 = (domain Δ[N]).map p.op y :=
      congrArg (fun f : (S : SSet) ⟶ domain Δ[N] => f.app _ z) w
    have st := (a.app _ z).property.1
    rw [eq] at st
    exact st

structure Solution (P : Prescription h S y) where
  track : Track.{v} ⦋d⦌
  stable : track.Stable (stdSimplex.objEquiv y.1)
  ends : ∀ j, track.atTime j = endsAt h y j
  restrict : ∀ {l} (p : l ⟶ ⦋d⦌) e, track.restrict p = P.get p e

def Solution.map {P : Prescription h S y} (X : Solution P) : Δ[d] ⟶ total h :=
  SSet.yonedaEquiv.symm (show (total h) _⦋d⦌ from ⟨(y,X.track),X.stable,X.ends⟩)

lemma Solution.agree {a : (S : SSet) ⟶ total h}
    {w : a ≫ proj h = S.ι ≫ SSet.yonedaEquiv.symm y} (X : Solution (prescribe a w)) :
    S.ι ≫ X.map = a := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨s,hs⟩
  obtain ⟨p,rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg (fun f : (S : SSet) ⟶ domain Δ[N] =>
      f.app m ⟨stdSimplex.objEquiv.symm p,hs⟩) w).symm
  · exact X.restrict p hs

abbrev skip (d : ℕ) := SimplexCategory.δ (Fin.last (d+1))
abbrev capHorn (d : ℕ) := horn.{v} (d+1) (Fin.last (d+1))

lemma inCap (p : l ⟶ ⦋d⦌) (e : Inside (∂Δ[d] : (Δ[d] : SSet.{v}).Subcomplex) p) :
    Inside (capHorn.{v} d) (p ≫ skip d) :=
  ((lastRim d).app _ ⟨stdSimplex.objEquiv.symm p,e⟩).property

lemma commonRim {z : (domain.{v} Δ[N]) _⦋d+1⦌}
    {a : (∂Δ[d] : SSet) ⟶ total h} {b : (capHorn d : SSet) ⟶ total h}
    (w : a ≫ proj h = ∂Δ[d].ι ≫ SSet.yonedaEquiv.symm y)
    (u : b ≫ proj h = (capHorn d).ι ≫ SSet.yonedaEquiv.symm z)
    (r : lastRim d ≫ b = a) (p : l ⟶ ⦋d⦌) (e : Inside ∂Δ[d] p) :
    (prescribe b u).get (p ≫ skip d) (inCap p e) = (prescribe a w).get p e :=
  congrArg (fun f : (∂Δ[d] : SSet) ⟶ total h =>
    (f.app _ ⟨stdSimplex.objEquiv.symm p,e⟩).val.2) r

lemma commonFace {z : (domain.{v} Δ[N]) _⦋d+1⦌} {i : Fin k}
    (hz : Appended y i z) {P : Prescription h ∂Δ[d] y} {Q : Prescription h (capHorn d) z}
    (X : Solution P) (Y : Solution Q) (eq : Y.track.restrict (skip d) = X.track) :
    stdSimplex.δ (Fin.last (d+1)) ≫ Y.map = X.map := by
  unfold Solution.map
  rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  apply congrArg SSet.yonedaEquiv.symm
  apply Subtype.ext
  apply Prod.ext
  · exact hz.1
  · exact eq

/-- The boundary datum remains part of the simultaneous problem even
when the target arity vanishes. -/
def SolveTracks (h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})) : Prop :=
  ∀ {d : ℕ} (y : (domain.{v} Δ[N]) _⦋d⦌), Relevant y →
    ∀ k : ℕ, (y.2.1.obj (Fin.last d)).size = k → k ≠ 1 →
    ∀ z : Fin k → (domain Δ[N]) _⦋d+1⦌, (∀ i, Appended y i (z i)) →
    ∀ (P : Prescription h ∂Δ[d] y)
      (Q : ∀ i, Prescription h (capHorn d) (z i)),
    (∀ i {l} (p : l ⟶ ⦋d⦌) e, (Q i).get (p ≫ skip d) (inCap p e) = P.get p e) →
    ∃ (X : Solution P) (Y : ∀ i, Solution (Q i)),
      ∀ i, (Y i).track.restrict (skip d) = X.track

lemma ofTracks (solve : SolveTracks h) : OutputLift (proj h) := by
  intro d y hy k size ne z hz a b w u r
  obtain ⟨X,Y,eq⟩ := solve y hy k size ne z hz (prescribe a w)
    (fun i => prescribe (b i) (u i)) (fun i _ p e => commonRim w (u i) (r i) p e)
  exact ⟨X.map,fun i => (Y i).map,X.agree,rfl,
    fun i => ⟨(Y i).agree,rfl,commonFace (hz i) X (Y i) (eq i)⟩⟩

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open Mot SSet MotMappingCore.LongHom MotMappingCore.Pointwise Opposite
variable {n m : SimplexCategory} {a b c : Index n} {i : Index n → Prop} {s : Flag n m}
  {O : Index n → InfinityCategory.{v}}


open Interpolation MotCategoriesQuasi MotMappingCore
/-- A flag is prescribed if its support is contained in any one of
the specified faces. Use every face for the common simplex. -/
def Seen (i : Index n → Prop) (s : Flag n m) : Prop :=
  ∃ j, i j ∧ ∀ t, j ∉ s t

lemma seenPull (v : Seen i s) {l} (f : l ⟶ m) : Seen i (s ∘ f.toOrderHom) := by
  obtain ⟨j,e,d⟩ := v
  exact ⟨j,e,fun _ => d _⟩

structure Seam (i : Index n → Prop) (a b : Index n) (s : Flag n m) where
  j : Index n
  mem : ∀ t, j ∈ s t
  left : Seen i (part s a j)
  right : Seen i (part s j b)

lemma Seam.lhs (d : Seam i a b s) (h : Admissible a b s) : Admissible a d.j (part s a d.j) :=
  part_ok h.1 (fun t => (h.2 t).1) d.mem ((h.2 0).2.2 (d.mem 0)).1

lemma Seam.rhs (d : Seam i a b s) (h : Admissible a b s) : Admissible d.j b (part s d.j b) :=
  part_ok h.1 d.mem (fun t => (h.2 t).2.1) ((h.2 0).2.2 (d.mem 0)).2

def Seam.restrict (d : Seam i a b s) {l} (f : l ⟶ m) : Seam i a b (s ∘ f.toOrderHom) :=
  ⟨d.j,fun _ => d.mem _,seenPull d.left f,seenPull d.right f⟩

def startSeam (h : Admissible a b s) (v : Seen i s) : Seam i a b s :=
  ⟨a,fun t => (h.2 t).1,by obtain ⟨j,e,d⟩ := v; exact ⟨j,e,fun t z => d t z.1⟩,
    by obtain ⟨j,e,d⟩ := v; exact ⟨j,e,fun t z => d t z.1⟩⟩

abbrev Time (m : SimplexCategory) := (Δ[1] : SSet.{v}).obj (op m)
abbrev Input (O : Index n → InfinityCategory.{v}) (a : Index n) (m : SimplexCategory) :=
  (O a).val.obj (op m)

/-- Endpoint actions in common object coordinates. -/
structure EndData (O : Index n → InfinityCategory.{v}) where
  map : ∀ a b, cube a b ⊗ (O a).val ⟶ (O b).val
  good : ∀ a b (z : (cube a b) _⦋1⦌) (x : Vertex (O a).val),
    Good ((map a b).app _ (z,(O a).val.σ 0 x))
  comp : ∀ a b c m (s t r : Flag n m) (h : Admissible a b s)
    (g : Admissible b c t) (d : Admissible a c r), (∀ j, r j = s j ∪ t j) →
    ∀ x, (map a c).app (op m) (⟨⟨r,d⟩⟩,x) =
      (map b c).app (op m) (⟨⟨t,g⟩⟩,(map a b).app (op m) (⟨⟨s,h⟩⟩,x))

abbrev EndData.eval (R : EndData O) (h : Admissible a b s) (x : Input O a m) :=
  (R.map a b).app (op m) (⟨⟨s,h⟩⟩,x)

structure PartialRows (i : Index n → Prop) (O : Index n → InfinityCategory.{v})
    (R : Fin 2 → EndData O) where
  act : ∀ a b m (s : Flag n m), Admissible a b s → Seen i s →
    Time.{v} m → Input O a m → Input O b m
  nat : ∀ a b m s h k (l : SimplexCategory) (f : l ⟶ m)
    (g : Admissible a b (s ∘ f.toOrderHom)) u x,
    act a b l _ g (seenPull k f) (Δ[1].map f.op u) ((O a).val.map f.op x) =
      (O b).val.map f.op (act a b m s h k u x)
  good : ∀ a b s h k u x, Good x → Good (act a b ⦋1⦌ s h k u x)
  unit : ∀ a m s h k u x, act a a m s h k u x = x
  comp : ∀ a b c m s t r h g d p q w u, (∀ j, r j = s j ∪ t j) →
    ∀ x, act a c m r d w u x = act b c m t g q u (act a b m s h p u x)
  ends : ∀ a b m s h k j x, act a b m s h k (stdSimplex.const 1 j _) x =
    (R j).eval h x

variable {R : Fin 2 → EndData O} (P : PartialRows i O R)
namespace PartialRows

def cutAction (h : Admissible a b s) (d : Seam i a b s) (u : Time.{v} m)
    (x : Input O a m) : Input O b m :=
  P.act _ _ _ _ (d.rhs h) d.right u (P.act _ _ _ _ (d.lhs h) d.left u x)

lemma changeCut (h : Admissible a b s) (d e : Seam i a b s) u x :
    P.cutAction h d u x = P.cutAction h e u x := by
  wlog l : d.j ≤ e.j generalizing d e
  · exact (this e d (le_of_not_ge l)).symm
  have mid := part_ok h.1 d.mem e.mem l
  have v : Seen i (part s d.j e.j) := by
    obtain ⟨j,hj,hx⟩ := e.left
    exact ⟨j,hj,fun t z => hx t ⟨z.1,((h.2 t).2.2 (d.mem t)).1.trans z.2.1,z.2.2⟩⟩
  unfold cutAction
  rw [P.comp _ _ _ _ _ _ _ mid (e.rhs h) (d.rhs h) v e.right d.right u
      (part_join s l ((h.2 0).2.2 (e.mem 0)).2),
    P.comp _ _ _ _ _ _ _ (d.lhs h) mid (e.lhs h) d.left v e.left u
      (part_join s ((h.2 0).2.2 (d.mem 0)).1 l)]

lemma splitAtCut (h : Admissible a b s) (d : Seam i a b s) (t : Index m) :
    s t = part s a d.j t ∪ part s d.j b t := by
  obtain ⟨l,r⟩ := (h.2 t).2.2 (d.mem t)
  rw [← part_join s l r]
  exact (Set.inter_eq_self_of_subset_left (h.2 t).2.2).symm

lemma agrees (h : Admissible a b s) (d : Seam i a b s) (k : Seen i s) u x :
    P.cutAction h d u x = P.act _ _ _ _ h k u x :=
  (P.comp _ _ _ _ _ _ _ (d.lhs h) (d.rhs h) h d.left d.right k u (splitAtCut h d) x).symm

lemma atEnd (h : Admissible a b s) (d : Seam i a b s) j x :
    P.cutAction h d (stdSimplex.const 1 j _) x = (R j).eval h x := by
  unfold cutAction
  rw [P.ends,P.ends]
  exact ((R j).comp _ _ _ _ _ _ _ (d.lhs h) (d.rhs h) h (splitAtCut h d) x).symm

lemma cutNatural (h : Admissible a b s) (d : Seam i a b s) {l : SimplexCategory} (f : l ⟶ m)
    (g : Admissible a b (s ∘ f.toOrderHom)) (e : Seam i a b (s ∘ f.toOrderHom)) u x :
    P.cutAction g e (Δ[1].map f.op u) ((O a).val.map f.op x) =
      (O b).val.map f.op (P.cutAction h d u x) := by
  rw [P.changeCut g e (d.restrict f)]
  unfold cutAction
  rw [← P.nat _ _ _ _ (d.rhs h) d.right _ f ((d.restrict f).rhs g),
    ← P.nat _ _ _ _ (d.lhs h) d.left _ f ((d.restrict f).lhs g)]
  rfl

abbrev clock {m : SimplexCategory} (u : Index m →o Fin 2) : Time.{v} m :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk u)

end PartialRows
open MotCategoriesQuasi Interpolation

/-- Read an actual endpoint diagram without choosing representatives of its actions. -/
def EndData.ofCell (X : Cell.{v} n) : EndData X.ob where
  map a b :=
    { app := fun l => ↾fun z => run (X.act a b _ _ z.1.down.property) z.2
      naturality := by
        intro l m f
        ext z
        change run (X.act a b m.unop _ ((cube a b).map f z.1).down.property)
          ((X.ob a).val.map f z.2) = _
        erw [X.natural _ _ _ _ z.1.down.property _ f.unop ((cube a b).map f z.1).down.property]
        exact NatTrans.naturality_apply (X.act a b _ _ z.1.down.property) f
          (show (stdSimplex.obj l.unop ⊗ (X.ob a).val).obj l from
            (stdSimplex.objEquiv.symm (𝟙 _),z.2)) }
  good _ _ z x := X.inv _ _ _ _ z.down.property rfl (𝟙 _) x
  comp _ _ _ _ _ _ _ h g d := X.comp _ _ _ _ _ _ _ h g d

def EndData.Represents (W : EndData O) (X : Cell.{v} n) : Prop :=
  O = X.ob ∧ ∀ a b m (s : Flag n m) (h : Admissible a b s),
    HEq (W.eval h) (evaluateFlag X h)

lemma endRows (D : Fin 2 → Cell.{v} n) (o : ∀ j, O = (D j).ob) :
    ∃ R : Fin 2 → EndData O, ∀ j, (R j).Represents (D j) := by
  suffices ∀ j, ∃ W : EndData O, W.Represents (D j) from Classical.axiomOfChoice this
  intro j
  generalize hx : D j = X
  have h := (o j).trans (congrArg CoherentSimplex.ob hx)
  subst O
  exact ⟨EndData.ofCell X,rfl,fun _ _ _ _ _ => HEq.rfl⟩

abbrev readTrack (X : Track.{v} n) (h : Admissible a b s) (u : Index m →o Fin 2) :=
  run (X.act _ _ _ _ h u)

lemma stillOfRun (X : Track.{v} n) (a b : Index n)
    (e : ∀ m (s : Flag n m) (h : Admissible a b s) u w, readTrack X h u = readTrack X h w) :
    X.Still a b := by
  intro m s h u w
  ext l z
  let f := stdSimplex.objEquiv z.1
  have k : Admissible a b (s ∘ f.toOrderHom) := ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩
  have t := e _ _ k (u.comp f.toOrderHom) (w.comp f.toOrderHom)
  unfold readTrack at t
  rw [X.natural _ _ _ _ h u _ f k,X.natural _ _ _ _ h w _ f k] at t
  have ht := congrFun t z.2
  change (X.act a b m s h u).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) =
    (X.act a b m s h w).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) at ht
  rw [Category.id_comp,show stdSimplex.objEquiv.{v}.symm f = z.1 from
    stdSimplex.objEquiv.symm_apply_apply _] at ht
  exact ht

def Lands (i : Index n → Prop) {l : SimplexCategory} (p : l ⟶ n) :=
  ∃ j, i j ∧ ∀ x, p.toOrderHom x ≠ j


lemma chooseFixer (h : Admissible a b s) (v : Seen i s) :
    ∃ p : n ⟶ n, Lands i p ∧ Fixes p s ∧ ∀ r : n ⟶ n, Fixes r s → p ≫ r = p := by
  obtain ⟨j,e,d⟩ := v
  obtain ⟨p,f,w⟩ := retractFlag h
  refine ⟨p,⟨j,e,?_⟩,f,?_⟩
  · intro x hx
    obtain ⟨t,ht⟩ := w x
    exact d t (hx ▸ ht)
  · intro r g
    ext : 2
    funext x
    obtain ⟨t,ht⟩ := w x
    exact g t _ ht

lemma fixRange {l} (p : l ⟶ n) (v : Lands i p) :
    ∃ r : n ⟶ n, Lands i r ∧ ∀ x, r.toOrderHom (p.toOrderHom x) = p.toOrderHom x := by
  let s : Flag n l := fun _ => Set.range p.toOrderHom
  have h : Admissible (p.toOrderHom 0) (p.toOrderHom (Fin.last l.len)) s :=
    ⟨monotone_const,fun _ => ⟨⟨_,rfl⟩,⟨_,rfl⟩,by
      rintro _ ⟨x,rfl⟩
      exact ⟨p.toOrderHom.monotone (Fin.zero_le _),p.toOrderHom.monotone (Fin.le_last _)⟩⟩⟩
  obtain ⟨j,e,d⟩ := v
  have vis : Seen i s := ⟨j,e,by rintro _ ⟨x,hx⟩; exact d x hx⟩
  obtain ⟨r,u,k,_⟩ := chooseFixer h vis
  exact ⟨r,u,fun x => k 0 _ ⟨x,rfl⟩⟩

structure Lower (i : Index n → Prop) (t : n ⟶ ⦋2⦌) (D : Fin 2 → Cell.{v} n) where
  atOp : ∀ {l : SimplexCategory} (p : l ⟶ n), Lands i p → Track.{v} l
  natural : ∀ {l k : SimplexCategory} (p : l ⟶ n) (e : Lands i p)
    (f : k ⟶ l) (g : Lands i (f ≫ p)), (atOp p e).restrict f = atOp _ g
  ends : ∀ {l} (p : l ⟶ n) e j, (atOp p e).atTime j = (D j).restrict p
  stable : ∀ {l} (p : l ⟶ n) e, (atOp p e).Stable (p ≫ t)

namespace Lower
variable {t : n ⟶ ⦋2⦌} {D : Fin 2 → Cell.{v} n} (B : Lower i t D)

lemma obj {p : n ⟶ n} (e : Lands i p) (j : Fin 2) (a : Index n)
    (h : p.toOrderHom a = a) : (D j).ob a = (B.atOp p e).ob a := by
  have eq : (B.atOp p e).ob a = (D j).ob (p.toOrderHom a) :=
    congrArg (fun X => X.ob a) (B.ends p e j)
  rw [h] at eq
  exact eq.symm

lemma fixTrack (X : Track.{v} n) (h : Admissible a b s) u {p : n ⟶ n} (f : Fixes p s) :
    HEq (readTrack (X.restrict p) h u) (readTrack X h u) := by
  have aux {j k : Index n} {z : Flag n m} (g : Admissible j k z)
      (ej : j = a) (ek : k = b) (ez : z = s) :
      HEq (readTrack X g u) (readTrack X h u) := by subst_vars; rfl
  exact aux (admissible_image p h) (f 0 _ (h.2 0).1) (f 0 _ (h.2 0).2.1) (fix_image f)

lemma common (h : Admissible a b s) (v : Seen i s) (u : Time.{v} m) :
    ∃ g : Action ((D 0).ob a) ((D 0).ob b) m,
      ∀ r (d : Lands i (l := n) r), Fixes r s →
        HEq g (readTrack (B.atOp r d) h (stdSimplex.asOrderHom u)) := by
  obtain ⟨p,e,f,w⟩ := chooseFixer h v
  have eq : Action ((D 0).ob a) ((D 0).ob b) m =
      Action ((B.atOp p e).ob a) ((B.atOp p e).ob b) m := by
    rw [B.obj e 0 a (f 0 _ (h.2 0).1),B.obj e 0 b (f 0 _ (h.2 0).2.1)]
  refine ⟨cast eq.symm (readTrack (B.atOp p e) h (stdSimplex.asOrderHom u)),?_⟩
  intro r d k
  have ep := w r k
  have same : (B.atOp r d).restrict p = B.atOp p e := by
    rw [B.natural r d p (show Lands i (p ≫ r) by rw [ep]; exact e)]
    exact (by congr 1)
  refine (cast_heq _ _).trans ?_
  rw [← same]
  exact fixTrack _ h _ f

lemma visibleRows {E : Fin 2 → EndData (D 0).ob} (hr : ∀ j, (E j).Represents (D j)) :
    ∃ P : PartialRows i (D 0).ob E,
      (∀ a b m s h k u r (d : Lands i (l := n) r), Fixes r s →
        HEq (P.act a b m s h k u) (readTrack (B.atOp r d) h (stdSimplex.asOrderHom u))) ∧
      ∀ a b, (t.toOrderHom b < 2 ∨ ¬ t.toOrderHom a < 2) →
        ∀ m s h k u w, P.act a b m s h k u = P.act a b m s h k w := by
  choose A ha using fun a b m (s : Flag n m) (h : Admissible a b s) k u => B.common h k u
  refine ⟨⟨A,?_,?_,?_,?_,?_⟩,ha,?_⟩
  · intro a b m s h k l f g u
    obtain ⟨r,d,w,_⟩ := chooseFixer h k
    refine moveNat f (B.obj d 0 a (w 0 _ (h.2 0).1)) (B.obj d 0 b (w 0 _ (h.2 0).2.1))
      (ha _ _ _ _ h k u r d w)
      (ha _ _ _ _ g (seenPull k f) _ r d (fun _ => w _)) ?_
    intro x
    unfold readTrack
    erw [(B.atOp r d).natural _ _ _ _ h (stdSimplex.asOrderHom u) _ f g]
    exact NatTrans.naturality_apply ((B.atOp r d).act _ _ _ _ h (stdSimplex.asOrderHom u)) f.op
      (show (stdSimplex.obj m ⊗ ((B.atOp r d).ob a).val).obj (op m) from
        (stdSimplex.objEquiv.symm (𝟙 m),x))
  · intro a b s h k u
    obtain ⟨r,d,w,_⟩ := chooseFixer h k
    exact transportGood (B.obj d 0 a (w 0 _ (h.2 0).1)) (B.obj d 0 b (w 0 _ (h.2 0).2.1))
      (ha _ _ _ _ h k u r d w) (runGood _ ((B.atOp r d).inv _ _ _ _ h _))
  · intro a m s h k u
    obtain ⟨r,d,w,_⟩ := chooseFixer h k
    exact moveUnit (B.obj d 0 a (w 0 _ (h.2 0).1)) (ha _ _ _ _ h k u r d w)
      ((B.atOp r d).unit _ _ _ h _)
  · intro a b c m s z y h g j k l p u e
    obtain ⟨r,d,w,_⟩ := chooseFixer j p
    have ws : Fixes r s := fun x q hq => w x q (by rw [e]; exact Or.inl hq)
    have wz : Fixes r z := fun x q hq => w x q (by rw [e]; exact Or.inr hq)
    exact moveComp (B.obj d 0 a (ws 0 _ (h.2 0).1)) (B.obj d 0 b (wz 0 _ (g.2 0).1))
      (B.obj d 0 c (wz 0 _ (g.2 0).2.1)) (ha _ _ _ _ h k u r d ws)
      (ha _ _ _ _ g l u r d wz) (ha _ _ _ _ j p u r d w)
      ((B.atOp r d).comp _ _ _ _ _ _ _ h g j _ e)
  · intro a b m s h k j x
    obtain ⟨r,d,w,_⟩ := chooseFixer h k
    have he : HEq (A a b m s h k (stdSimplex.const 1 j _))
        (evaluateFlag ((B.atOp r d).atTime j) h) :=
      ha _ _ _ _ h k _ r d w
    erw [B.ends] at he
    exact congrFun (eq_of_heq (he.trans ((fixedAction (D j) h w).trans
      ((hr j).2 a b m s h).symm))) x
  · intro a b e m s h k u y
    obtain ⟨r,d,w,_⟩ := chooseFixer h k
    have cond : (r ≫ t).toOrderHom b < 2 ∨ ¬ (r ≫ t).toOrderHom a < 2 := by
      change t.toOrderHom (r.toOrderHom b) < 2 ∨ ¬ t.toOrderHom (r.toOrderHom a) < 2
      rw [w 0 _ (h.2 0).1,w 0 _ (h.2 0).2.1]
      exact e
    apply eq_of_heq
    refine (ha _ _ _ _ h k u r d w).trans (HEq.trans ?_ (ha _ _ _ _ h k y r d w).symm)
    exact heq_of_eq (congrArg run (B.stable r d a b cond m s h _ _))


lemma trackExt {l : SimplexCategory} (X Y : Track.{v} l) (o : X.ob = Y.ob)
    (e : ∀ a b m (s : Flag l m) (h : Admissible a b s) u,
      HEq (readTrack X h u) (readTrack Y h u)) : X = Y := by
  cases X with
  | mk ob act inv nat unit comp =>
    cases Y with
    | mk ob' act' inv' nat' unit' comp' =>
      change ob = ob' at o
      subst ob'
      suffices act = act' by subst act'; rfl
      funext a b m s h u
      ext k z
      let f := stdSimplex.objEquiv z.1
      have g : Admissible a b (s ∘ f.toOrderHom) :=
        ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩
      have w : run (act a b k.unop _ g (u.comp f.toOrderHom)) =
          run (act' a b k.unop _ g (u.comp f.toOrderHom)) := eq_of_heq (e _ _ _ _ g _)
      rw [nat _ _ _ _ h u _ f g,nat' _ _ _ _ h u _ f g] at w
      have ht := congrFun w z.2
      change (act a b m s h u).app k (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) =
        (act' a b m s h u).app k (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) at ht
      rw [Category.id_comp,show stdSimplex.objEquiv.{v}.symm f = z.1 from
        stdSimplex.objEquiv.symm_apply_apply _] at ht
      exact ht

lemma ofVisible {E : Fin 2 → EndData (D 0).ob} (P : PartialRows i (D 0).ob E)
    (matchP : ∀ a b m s h k u r (d : Lands i (l := n) r), Fixes r s →
        HEq (P.act a b m s h k u) (readTrack (B.atOp r d) h (stdSimplex.asOrderHom u)))
    (X : Track.{v} n) (o : X.ob = (D 0).ob)
    (vis : ∀ a b m (s : Flag n m) (h : Admissible a b s) k u,
      HEq (readTrack X h u) (P.act a b m s h k (PartialRows.clock u))) :
    ∀ {l} (p : l ⟶ n) (d : Lands i p), X.restrict p = B.atOp p d := by
  intro l p d
  obtain ⟨r,e,w⟩ := fixRange p d
  have eq : p ≫ r = p := by
    ext : 2
    exact funext w
  have same : (B.atOp r e).restrict p = B.atOp p d := by
    rw [B.natural r e p (show Lands i (p ≫ r) by rw [eq]; exact d)]
    congr 1
  rw [← same]
  apply trackExt
  · funext a
    exact (congrFun o (p.toOrderHom a)).trans (B.obj e 0 _ (w a))
  intro a b m s h u
  have k : Seen i (imageFlag p s) := by
    obtain ⟨j,hj,hx⟩ := d
    exact ⟨j,hj,fun _ z => by obtain ⟨x,_,he⟩ := z; exact hx x he⟩
  have f : Fixes r (imageFlag p s) := by
    rintro _ _ ⟨x,_,rfl⟩
    exact w x
  exact (vis _ _ _ _ (admissible_image p h) k u).trans
    (matchP _ _ _ _ (admissible_image p h) k (PartialRows.clock u) r e f)

end Lower
open Mot.SmallCategories
variable {U : SSet.{v}} {R : Fin 2 → EndData O} (F : PartialRows i O R)

abbrev HasCuts (i : Index n → Prop) (r : U ⟶ Core.flags a b) : Prop :=
  ∀ (m : SimplexCategory) (z : U.obj (op m)),
    Nonempty (Seam i a b (r.app _ z).down.val)

lemma cutMap (r : U ⟶ Core.flags a b) (h : HasCuts i r) :
    ∃ d : U ⊗ Δ[1] ⟶ SpaceOf (O a).val (O b).val,
      ∀ m (z : U.obj (op m)) (c : Seam i a b (r.app _ z).down.val) u x,
        act d (m := m) (z,u) x = F.cutAction (r.app _ z).down.property c u x := by
  have : (O b).val.Quasicategory := (O b).property
  let p : (O a).val ⊗ (U ⊗ Δ[1]) ⟶ (O b).val :=
    { app := fun l => ↾fun z => F.cutAction (r.app _ z.2.1).down.property
        (h l.unop z.2.1).some z.2.2 z.1
      naturality := by
        intro l t f
        ext z
        let y := r.app _ z.2.1
        have aux (y' : (Core.flags.{v} a b).obj t) (e : y' = (Core.flags a b).map f y)
            (c : Seam i a b y'.down.val) :
            F.cutAction y'.down.property c (Δ[1].map f z.2.2) ((O a).val.map f z.1) =
              (O b).val.map f (F.cutAction y.down.property (h l.unop z.2.1).some z.2.2 z.1) := by
          subst y'
          exact F.cutNatural _ _ f.unop _ _ _ _
        exact aux _ (NatTrans.naturality_apply r f z.2.1) (h t.unop (U.map f z.2.1)).some }
  have hp : ∀ z, Good ((curry p).app (op ⦋1⦌) z) := by
    intro z
    apply detect
    intro x
    rw [MotCategoriesQuasi.evalParam,uncurry_curry]
    let c := (h ⦋1⦌ z.1).some
    let g := (r.app _ z.1).down.property
    exact F.good _ _ _ (c.rhs g) c.right _ _
      (F.good _ _ _ (c.lhs g) c.left _ _ (goodConstant _ x))
  refine ⟨MotCategoriesQuasi.toCore (curry p) hp,?_⟩
  intro m z c u x
  change (uncurry (curry p)).app _ (x,(z,u)) = _
  rw [uncurry_curry]
  exact F.changeCut _ _ c u x


abbrev Row (O : Index n → InfinityCategory.{v}) (a b : Index n) :=
  Core.flags a b ⊗ Δ[1] ⟶ SpaceOf (O a).val (O b).val

def Matches (L : Row O a b) : Prop :=
  (∀ m (z : (Core.flags.{v} a b).obj (op m)) u x (c : Seam i a b z.down.val),
    act L (m := m) (z,u) x = F.cutAction z.down.property c u x) ∧
  (∀ l m (z : (Core.flags.{v} a b).obj (op m)) x,
    act L (m := m) (z,stdSimplex.const 1 l _) x = (R l).eval z.down.property x)


open PartialRows

lemma forced (all : ∀ m (s : Flag n m), Admissible a b s → Seen i s) :
    ∃ q : Row O a b, Matches F q := by
  have h : HasCuts i (𝟙 (Core.flags.{v} a b)) := fun _ z =>
    ⟨startSeam z.down.property (all _ _ z.down.property)⟩
  obtain ⟨q,hq⟩ := cutMap F _ h
  refine ⟨q,fun m z u x c => hq m z c u x,?_⟩
  intro l m z x
  exact (hq m z (h m z).some _ x).trans (F.atEnd _ _ l x)

abbrev read (f : Actions O) (h : Admissible a b s) u :=
  run (Interpolation.readAction (f a b) h u)

lemma readEq (f : Actions O) (h : Admissible a b s) u :
    read f h u = act (f a b) (m := m) (⟨⟨s,h⟩⟩,clock u) :=
  (actEncode _ _).symm

variable (f : Actions O) (matchRows : ∀ a b, Matches F (f a b))

include matchRows in
lemma readVis (h : Admissible a b s) (v : Seen i s) u x :
    read f h u x = F.act _ _ _ _ h v (clock u) x := by
  rw [readEq]
  exact ((matchRows a b).1 m ⟨⟨s,h⟩⟩ _ x (startSeam h v)).trans (F.agrees h _ v _ _)

lemma recoverAct (X : Track.{v} n) (e : Recovers X f)
    (h : Admissible a b s) u : HEq (readTrack X h u) (read f h u) := by
  obtain ⟨o,hf⟩ := e
  subst O
  have w := eq_of_heq (hf a b m ⟨⟨s,h⟩⟩ (clock u))
  have v := congrArg Core.family w
  rw [Core.family_encode] at v
  exact heq_of_eq (congrArg run v)

include matchRows in
lemma unitRows (one : ∀ a m (s : Flag n m), Admissible a a s → Seen i s) : Unital f := by
  intro a m s h u x
  exact (readVis F f matchRows h (one _ _ _ h) u x).trans (F.unit _ _ _ _ _ _ _)

def Exceptional (i : Index n → Prop) (f : Actions O) : Prop :=
  ∀ a b c, a < b → b < c → ∀ m (s t r : Flag n m)
    (h : Admissible a b s) (g : Admissible b c t) (d : Admissible a c r) u,
    (∀ z, r z = s z ∪ t z) → ¬ (Seen i s ∧ Seen i t) →
    ∀ x, read f d u x = read f g u (read f h u x)

include matchRows in
lemma composeRows (unit : Unital f) (exc : Exceptional i f) : Composable f := by
  intro a b c m s t r h g d u e x
  by_cases l : a = b
  · subst b
    have eq : r = t := by
      funext z
      rw [e z,singletonFlag h z,Set.union_eq_self_of_subset_left
        (Set.singleton_subset_iff.mpr (g.2 z).1)]
    subst r
    rw [unit _ _ _ h u]
  by_cases w : b = c
  · subst c
    have eq : r = s := by
      funext z
      rw [e z,singletonFlag g z,Set.union_eq_self_of_subset_right
        (Set.singleton_subset_iff.mpr (h.2 z).2.1)]
    subst r
    rw [unit _ _ _ g u]
  have ab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 l
  have bc := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 w
  by_cases v : Seen i s ∧ Seen i t
  · obtain ⟨hs,ht⟩ := parts_of_union h g e
    subst s t
    let cut : Seam i a c r := ⟨b,fun z => ((h.2 z).2.1).1,v.1,v.2⟩
    change read f d u x = read f g u (read f h u x)
    rw [readVis F f matchRows h v.1,readVis F f matchRows g v.2,readEq]
    exact (matchRows a c).1 m ⟨⟨r,d⟩⟩ _ x cut
  exact exc _ _ _ ab bc m _ _ _ h g d u e v x

variable {t : n ⟶ ⦋2⦌} {D : Fin 2 → Cell.{v} n}

structure Prepared (B : Lower i t D) where
  R : Fin 2 → EndData (D 0).ob
  hr : ∀ j, (R j).Represents (D j)
  P : PartialRows i (D 0).ob R
  lower : ∀ a b m s h k u r (d : Lands i (l := n) r), Fixes r s →
    HEq (P.act a b m s h k u) (readTrack (B.atOp r d) h (stdSimplex.asOrderHom u))
  still : ∀ a b, (t.toOrderHom b < 2 ∨ ¬ t.toOrderHom a < 2) →
    ∀ m s h k u w, P.act a b m s h k u = P.act a b m s h k w

lemma prepare (B : Lower i t D) (one : ∀ a, Lands i (n.const n a)) :
    Nonempty (Prepared B) := by
  obtain ⟨R,hr⟩ := endRows (O := (D 0).ob) D (by
    intro l
    funext a
    exact (B.obj (one a) 0 a rfl).trans (B.obj (one a) l a rfl).symm)
  obtain ⟨P,matchP,still⟩ := B.visibleRows hr
  exact ⟨⟨R,hr,P,matchP,still⟩⟩

lemma realizeRows (assemble : Interpolation.Expected.assemble.{v})
    {B : Lower i t D} (W : Prepared B)
    (q : Actions (D 0).ob) (hq : ∀ a b, Matches W.P (q a b))
    (exc : Exceptional i q)
    (seen : ∀ a b, (t.toOrderHom b < 2 ∨ ¬ t.toOrderHom a < 2) →
      ∀ m (s : Flag n m), Admissible a b s → Seen i s) :
    ∃ Y : Track.{v} n, Recovers Y q ∧ Y.Stable t ∧ (∀ l, Y.atTime l = D l) ∧
      ∀ {l} (p : l ⟶ n) (d : Lands i p), Y.restrict p = B.atOp p d := by
  have un := unitRows W.P q hq (fun a => seen a a (em _))
  obtain ⟨Y,recov,_⟩ := assemble q un (composeRows W.P q hq un exc)
  have vis : ∀ a b m (s : Flag n m) (h : Admissible a b s) k u,
      HEq (readTrack Y h u) (W.P.act a b m s h k (clock u)) :=
    fun _ _ _ _ h k u => (recoverAct q Y recov h u).trans
      (heq_of_eq (funext (readVis W.P q hq h k u)))
  refine ⟨Y,recov,?_,?_,B.ofVisible W.P W.lower Y recov.1 vis⟩
  · intro a b e
    apply stillOfRun
    intro m s h u w
    let v := seen a b e m s h
    exact eq_of_heq ((vis _ _ _ _ h v u).trans
      ((heq_of_eq (W.still _ _ e _ _ _ v _ _)).trans (vis _ _ _ _ h v w).symm))
  · intro l
    apply MotCategoriesQuasi.diagram_ext _ _ (recov.1.trans (W.hr l).1)
    intro a b m s h
    refine (recoverAct q Y recov h (OrderHom.const _ l)).trans (HEq.trans ?_ ((W.hr l).2 _ _ _ _ h))
    apply heq_of_eq
    rw [readEq]
    exact funext ((hq a b).2 l m ⟨⟨s,h⟩⟩)

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open SSet Mot Mot.Day Opposite Gluing Transitions Interpolation MotMappingCore MotMappingCore.LongHom
open Mot.SmallCategories MotMappingCore.Pointwise MotCategoriesQuasi
variable {n m : SimplexCategory} {a b : Index n} {i : Index n → Prop}
  {O : Index n → InfinityCategory.{v}} {R : Fin 2 → EndData O}

def rim (i : Index n → Prop) (a b : Index n) : (Core.flags.{v} a b).Subcomplex where
  obj _ := { z | Nonempty (Seam i a b z.down.val) }
  map f := by
    rintro _ ⟨d⟩
    exact ⟨d.restrict f.unop⟩

def EndData.row (E : EndData O) (a b : Index n) :
    Core.flags a b ⟶ SpaceOf (O a).val (O b).val := by
  have : (O b).val.Quasicategory := (O b).property
  refine MotCategoriesQuasi.toCore (curry ((β_ (O a).val (Core.flags a b)).hom ≫ E.map a b)) ?_
  intro z
  apply detect
  intro x
  rw [evalParam,uncurry_curry]
  exact E.good _ _ z x

lemma EndData.row_eval (E : EndData O) (z : (Core.flags.{v} a b).obj (op m)) x :
    act (E.row a b) z x = E.eval z.down.property x := by
  change (uncurry (curry ((β_ (O a).val (Core.flags a b)).hom ≫ E.map a b))).app _ (x,z) = _
  rw [uncurry_curry]
  rfl

variable (P : PartialRows i O R)
def OnRim (g : (rim i a b : SSet) ⊗ Δ[1] ⟶ SpaceOf (O a).val (O b).val) : Prop :=
  ∀ m (z : (rim i a b : SSet.{v}).obj (op m)) u x (d : Seam i a b z.val.down.val),
    act g (m := m) (z,u) x = P.cutAction z.val.down.property d u x

lemma rimData (a b : Index n) :
    ∃ g : (rim i a b : SSet) ⊗ Δ[1] ⟶ SpaceOf (O a).val (O b).val,
      OnRim P g ∧ ∀ t, MotKan.endpoint _ t ≫ g = (rim i a b).ι ≫ (R t).row a b := by
  obtain ⟨g,hg⟩ := cutMap P (rim i a b).ι (fun _ z => z.property)
  refine ⟨g,fun m z u x d => hg m z d u x,?_⟩
  intro t
  apply actExt
  intro m z x
  rw [actPull,actPull,EndData.row_eval]
  let d := (show Nonempty (Seam i a b z.val.down.val) from z.property).some
  exact (hg m z d _ x).trans (P.atEnd _ d t x)

lemma matchesOfRim {g : (rim i a b : SSet) ⊗ Δ[1] ⟶ SpaceOf (O a).val (O b).val}
    (hg : OnRim P g) (q : Row O a b) (side : ((rim i a b).ι ▷ _) ≫ q = g)
    (ends : ∀ t, MotKan.endpoint _ t ≫ q = (R t).row a b) : Matches P q := by
  constructor
  · intro m z u x c
    have w := hg m ⟨z,⟨c⟩⟩ u x c
    erw [← side,actPull] at w
    exact w
  · intro t m z x
    have w := (R t).row_eval z x
    rw [← ends,actPull] at w
    exact w

lemma emptyRow (a b : Index n) (E : SymmetricMonoidal.{v})
    (e : (O b).val = value E.val 0) : ∃ q : Row O a b, Matches P q := by
  obtain ⟨g,hg,ends⟩ := rimData P a b
  suffices ∀ (B : SSet.{v}), B = value E.val 0 →
      ∀ (g : (rim i a b : SSet) ⊗ Δ[1] ⟶ SpaceOf (O a).val B)
        (r : Fin 2 → (Core.flags a b ⟶ SpaceOf (O a).val B)),
      (∀ t, MotKan.endpoint _ t ≫ g = (rim i a b).ι ≫ r t) →
      ∃ q : Core.flags a b ⊗ Δ[1] ⟶ SpaceOf (O a).val B,
        ((rim i a b).ι ▷ _) ≫ q = g ∧ ∀ t, MotKan.endpoint _ t ≫ q = r t by
    obtain ⟨q,s,t⟩ := this _ e g (fun t => (R t).row a b) ends
    exact ⟨q,matchesOfRim P hg q s t⟩
  rintro B rfl' g' r h
  subst B
  have q (j : ℕ) : (value E.val j).Quasicategory :=
    ((E.val.app _ (nerveEquiv.symm ⟨j⟩) : Cell.{v} ⦋0⦌).ob 0).property
  have := q 0
  have := q 1
  obtain ⟨d,_,s,t,_⟩ := liftRim (projection E.val 0) (E.property 0) (rim i a b) g' r
    Fin.elim0 Fin.elim0 Fin.elim0 h (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  exact ⟨d,s,t⟩

variable {N d k : ℕ} {h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})}
  {y : (domain.{v} Δ[N]) _⦋d⦌}

abbrev every (n : SimplexCategory) : Index n → Prop := fun _ => True

lemma onBoundary {l : SimplexCategory} (p : l ⟶ ⦋d⦌) :
    Inside (∂Δ[d] : (Δ[d] : SSet.{v}).Subcomplex) p ↔ Lands (every _) p := by
  unfold Inside
  rw [mem_boundary_iff_notMem_range]
  exact ⟨fun ⟨j,w⟩ => ⟨j,trivial,fun x e => w ⟨x,e⟩⟩,
    fun ⟨j,_,w⟩ => ⟨j,fun ⟨x,e⟩ => w x e⟩⟩

def boundaryLower (P : Prescription h ∂Δ[d] y) :
    Lower (every _) (stdSimplex.objEquiv y.1) (endsAt h y) where
  atOp p e := P.get p ((onBoundary p).mpr e)
  natural _ _ _ _ := P.natural _ _ _ _
  ends _ _ _ := P.ends _ _ _
  stable _ _ := P.stable _ _

lemma boundarySeen (g : Admissible a b (n := n) (m := m) s)
    (e : a ≠ 0 ∨ b ≠ Fin.last n.len) : Seen (every n) s := by
  rcases e with e|e
  · exact ⟨0,trivial,fun t ht => e (le_antisymm ((g.2 t).2.2 ht).1 (Fin.zero_le _))⟩
  · exact ⟨Fin.last _,trivial,fun t ht => e (le_antisymm (Fin.le_last _) ((g.2 t).2.2 ht).2)⟩

lemma prepareBoundary (hy : Relevant y) (P : Prescription h ∂Δ[d] y) :
    Nonempty (Prepared (boundaryLower P)) := by
  apply prepare
  intro a
  by_cases e : a = 0
  · exact ⟨Fin.last d,trivial,fun _ => e ▸ (show (0 : Index ⦋d⦌) < Fin.last d from
      Fin.lt_def.mpr (crossing hy).1).ne⟩
  exact ⟨0,trivial,fun _ => e⟩

lemma commonSolution (hy : Relevant y) {P : Prescription h ∂Δ[d] y}
    (W : Prepared (boundaryLower P))
    (q : Row (endsAt h y 0).ob 0 (Fin.last d)) (hq : Matches W.P q) :
    ∃ X : Solution P, ∀ m (s : Flag ⦋d⦌ m) (g : Admissible 0 (Fin.last d) s) u,
      HEq (readTrack X.track g u) (run (readAction q g u)) := by
  have each (a b : Index ⦋d⦌) :
      ∃ L : Row (endsAt h y 0).ob a b, Matches W.P L ∧
        (a = 0 → b = Fin.last d → HEq L q) := by
    by_cases e : a = 0 ∧ b = Fin.last d
    · obtain ⟨rfl,rfl⟩ := e
      exact ⟨q,hq,fun _ _ => HEq.rfl⟩
    obtain ⟨L,hL⟩ := forced W.P (a := a) (b := b)
      (fun _ _ g => boundarySeen g (not_and_or.mp e))
    exact ⟨L,hL,fun l r => (e ⟨l,r⟩).elim⟩
  choose f hf eq using each
  have exc : Exceptional (every _) f := by
    intro a b c ab bc m s t r g j _ _ _ no
    exact (no ⟨boundarySeen g (Or.inr (bc.trans_le (Fin.le_last _)).ne),
      boundarySeen j (Or.inl ((Fin.zero_le _).trans_lt ab).ne')⟩).elim
  have seen : ∀ a b, ((stdSimplex.objEquiv y.1).toOrderHom b < 2 ∨
      ¬ (stdSimplex.objEquiv y.1).toOrderHom a < 2) →
      ∀ m (s : Flag ⦋d⦌ m), Admissible a b s → Seen (every _) s := by
    intro a b e m s g
    apply boundarySeen g
    apply not_and_or.mp
    rintro ⟨rfl,rfl⟩
    exact (e.resolve_right (not_not.mpr (crossing hy).2)).ne (lastTime hy)
  obtain ⟨X,recov,st,en,lo⟩ := realizeRows assemble W f hf exc seen
  refine ⟨⟨X,st,en,fun p e => lo p ((onBoundary p).mp e)⟩,?_⟩
  intro m s g u
  refine (recoverAct f X recov g u).trans ?_
  unfold read
  rw [eq_of_heq (eq 0 (Fin.last d) rfl rfl)]

lemma terminalObject {F G E : SymmetricMonoidal.{v}} {J : Vertex (strong F G)}
    {b : Δ[N] ⟶ strong F E} (hh : ∀ j, Family.{u,v} J b (h j))
    (hy : Relevant y) (size : (y.2.1.obj (Fin.last d)).size = k) :
    ((endsAt h y 0).ob (Fin.last d)).val = value E.val k := by
  let p := ⦋0⦌.const ⦋d⦌ (Fin.last d)
  have t : p ≫ stdSimplex.objEquiv y.1 = ⦋0⦌.const ⦋2⦌ 2 := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    exact funext fun _ => lastTime hy
  have a : base.map p.op y.2.1 = nerveEquiv.symm ⟨k⟩ := by
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply]
    subst k
    rfl
  have e := Outer.tileFace (h 0) y.2.1 (stdSimplex.objEquiv y.1) y.2.2 p
  erw [t,a,atTwo (hh 0)] at e
  exact congrArg (fun X : Cell.{v} ⦋0⦌ => (X.ob 0).val) e

lemma zeroSolution {F G E : SymmetricMonoidal.{v}} {J : Vertex (strong F G)}
    {b : Δ[N] ⟶ strong F E} (hh : ∀ j, Family.{u,v} J b (h j))
    (hy : Relevant y) (size : (y.2.1.obj (Fin.last d)).size = 0)
    (P : Prescription h ∂Δ[d] y) : Nonempty (Solution P) := by
  obtain ⟨W⟩ := prepareBoundary hy P
  obtain ⟨q,hq⟩ := emptyRow W.P 0 (Fin.last d) E (terminalObject hh hy size)
  obtain ⟨X,_⟩ := commonSolution hy W q hq
  exact ⟨X⟩

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open SSet Mot Mot.Day Opposite Gluing Transitions Interpolation MotMappingCore MotMappingCore.LongHom
open Mot.SmallCategories MotMappingCore.Pointwise MotCategoriesQuasi
variable {n m : SimplexCategory} {a b : Index n} {i : Index n → Prop}
  {O : Index n → InfinityCategory.{v}} {R : Fin 2 → EndData O}
abbrev exceptLast (n : SimplexCategory) : Index n → Prop := fun x => x ≠ Fin.last n.len
variable {j k : Index n} {s : Flag n m}

lemma capSeen (adj : j.val + 1 = k.val) (last : k = Fin.last n.len)
    (h : Admissible a b s) (e : a ≠ 0 ∨ b < j) : Seen (exceptLast n) s := by
  rcases e with e|e
  · exact ⟨0,by rw [exceptLast,← last]; exact ((Fin.zero_le j).trans_lt (beforeLast adj)).ne,
      fun t ht => e (le_antisymm ((h.2 t).2.2 ht).1 (Fin.zero_le _))⟩
  exact ⟨j,by rw [exceptLast,← last]; exact (beforeLast adj).ne,
    fun t ht => e.not_ge ((h.2 t).2.2 ht).2⟩

variable {R' : Fin 2 → EndData O} (P : PartialRows (exceptLast n) O R')

def Linked (L : Row O 0 j) (M : Row O 0 k) : Prop :=
  ∀ m (s t r : Flag n m) (h : Admissible 0 j s) (g : Admissible j k t)
    (d : Admissible 0 k r) (u : Time m), (∀ z, r z = s z ∪ t z) → ∀ x,
    act M (m := m) (⟨⟨r,d⟩⟩,u) x =
      (R' 0).eval g (act L (m := m) (⟨⟨s,h⟩⟩,u) x)

lemma splitLast (adj : j.val + 1 = k.val) (last : k = Fin.last n.len)
    (b : Index n) : b < j ∨ b = j ∨ b = k := by
  have h : b.val ≤ k.val := Fin.le_def.mp (last.symm ▸ Fin.le_last _)
  simp only [Fin.lt_def,Fin.ext_iff]
  omega

lemma capActions (adj : j.val + 1 = k.val) (last : k = Fin.last n.len)
    (L : Row O 0 j) (M : Row O 0 k) (hl : Matches P L) (hm : Matches P M) :
    ∃ f : Actions O, (∀ a b, Matches P (f a b)) ∧ f 0 j = L ∧ f 0 k = M := by
  have each (a b : Index n) :
      ∃ q : Row O a b, Matches P q ∧ (a = 0 → b = j → HEq q L) ∧
        (a = 0 → b = k → HEq q M) := by
    by_cases z : a = 0 ∧ b = j
    · obtain ⟨rfl,rfl⟩ := z
      exact ⟨L,hl,fun _ _ => HEq.rfl,fun _ e => ((beforeLast adj).ne e).elim⟩
    by_cases w : a = 0 ∧ b = k
    · obtain ⟨rfl,rfl⟩ := w
      exact ⟨M,hm,fun _ e => ((beforeLast adj).ne' e).elim,fun _ _ => HEq.rfl⟩
    have e : a ≠ 0 ∨ b < j := by
      by_cases e : a = 0
      · exact Or.inr ((splitLast adj last b).resolve_right
          (fun v => v.elim (fun r => z ⟨e,r⟩) (fun r => w ⟨e,r⟩)))
      exact Or.inl e
    obtain ⟨q,hq⟩ := forced P (a := a) (b := b) (fun _ _ g => capSeen adj last g e)
    exact ⟨q,hq,fun l r => (z ⟨l,r⟩).elim,fun l r => (w ⟨l,r⟩).elim⟩
  choose f hf eq₁ eq₂ using each
  exact ⟨f,hf,eq_of_heq (eq₁ 0 j rfl rfl),eq_of_heq (eq₂ 0 k rfl rfl)⟩

lemma capExceptional (adj : j.val + 1 = k.val) (last : k = Fin.last n.len)
    (f : Actions O) (hf : ∀ a b, Matches P (f a b))
    (link : Linked (R' := R') (f 0 j) (f 0 k))
    (fixed : ∀ m s h v u x, P.act j k m s h v u x = (R' 0).eval h x) :
    Exceptional (exceptLast n) f := by
  intro a b c ab bc m s t r h g d u e no x
  have v := capSeen adj last g (Or.inl ((Fin.zero_le _).trans_lt ab).ne')
  have az : a = 0 := by
    by_contra h'
    exact no ⟨capSeen adj last h (Or.inl h'),v⟩
  subst a
  have bj : b = j := by
    rcases splitLast adj last b with l|l|l
    · exact (no ⟨capSeen adj last h (Or.inr l),v⟩).elim
    · exact l
    · exact (bc.not_ge (l.symm ▸ last.symm ▸ Fin.le_last _)).elim
  subst b
  have ck : c = k := by
    rcases splitLast adj last c with l|l|l
    · exact (bc.asymm l).elim
    · exact (bc.ne' l).elim
    · exact l
  subst c
  rw [readVis P f hf g v,fixed,readEq,readEq]
  exact link m s t r h g d _ e x


variable {N d r : ℕ} {h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})}
    {y : (domain.{v} Δ[N]) _⦋d⦌} {z : (domain.{v} Δ[N]) _⦋d+1⦌} {o : Fin r}
abbrev pen (d : ℕ) := (Fin.last d).castSucc
abbrev tip (d : ℕ) := Fin.last (d+1)

lemma onCap {l : SimplexCategory} (p : l ⟶ ⦋d+1⦌) :
    Inside (capHorn.{v} d) p ↔ Lands (exceptLast _) p := by
  unfold Inside capHorn
  rw [mem_horn_iff_notMem_range]
  exact ⟨fun ⟨j,e,w⟩ => ⟨j,e,fun x g => w ⟨x,g⟩⟩,
    fun ⟨j,e,w⟩ => ⟨j,e,fun ⟨x,g⟩ => w x g⟩⟩

def capLower (Q : Prescription h (capHorn d) z) :
    Lower (exceptLast _) (stdSimplex.objEquiv z.1) (endsAt h z) where
  atOp p e := Q.get p ((onCap p).mpr e)
  natural _ _ _ _ := Q.natural _ _ _ _
  ends _ _ _ := Q.ends _ _ _
  stable _ _ := Q.stable _ _

lemma penPos (hy : Relevant y) : 0 < pen d := Fin.lt_def.mpr (crossing hy).1

lemma prepareCap (hy : Relevant y) (Q : Prescription h (capHorn d) z) :
    Nonempty (Prepared (capLower Q)) := by
  apply prepare
  intro a
  by_cases e : a = 0
  · exact ⟨pen d,(Fin.castSucc_lt_last _).ne,fun _ => e ▸ (penPos hy).ne⟩
  exact ⟨0,(Fin.castSucc_lt_last (0 : Fin (d+1))).ne,fun _ => e⟩

lemma capTimes (hy : Relevant y) (hz : Appended y o z) :
    stdSimplex.asOrderHom z.1 0 < 2 ∧ stdSimplex.asOrderHom z.1 (pen d) = 2 := by
  have l := (crossing hy).2
  have r := lastTime hy
  rw [← hz.1] at l r
  change stdSimplex.asOrderHom z.1 ((tip d).succAbove 0) < 2 at l
  change stdSimplex.asOrderHom z.1 ((tip d).succAbove (Fin.last d)) = 2 at r
  unfold tip at l r
  rw [Fin.succAbove_last] at l r
  exact ⟨l,r⟩

lemma capSolution (hy : Relevant y) (hz : Appended y o z)
    {Q : Prescription h (capHorn d) z} (W : Prepared (capLower Q))
    (L : Row (endsAt h z 0).ob 0 (pen d)) (M : Row (endsAt h z 0).ob 0 (tip d))
    (hl : Matches W.P L) (hm : Matches W.P M) (link : Linked (R' := W.R) L M) :
    ∃ Y : Solution Q, ∀ m (s : Flag ⦋d+1⦌ m) (g : Admissible 0 (pen d) s) u,
      HEq (readTrack Y.track g u) (run (readAction L g u)) := by
  obtain ⟨f,hf,l,r⟩ := capActions W.P rfl rfl L M hl hm
  obtain ⟨lo,hi⟩ := capTimes hy hz
  have exc : Exceptional (exceptLast _) f := by
    apply capExceptional W.P (j := pen d) (k := tip d) rfl rfl f hf
    · rw [l,r]; exact link
    intro m s g v u x
    have e : ¬ (stdSimplex.objEquiv z.1).toOrderHom (pen d) < 2 := not_lt.mpr hi.ge
    rw [W.still _ _ (Or.inr e) _ _ _ _ u (stdSimplex.const 1 0 _)]
    exact W.P.ends _ _ _ _ _ _ _ _
  have seen : ∀ a b, ((stdSimplex.objEquiv z.1).toOrderHom b < 2 ∨
      ¬ (stdSimplex.objEquiv z.1).toOrderHom a < 2) →
      ∀ m (s : Flag ⦋d+1⦌ m), Admissible a b s → Seen (exceptLast _) s := by
    intro a b e m s g
    apply capSeen (j := pen d) (k := tip d) rfl rfl g
    by_cases a0 : a = 0
    · subst a
      right
      exact lt_of_not_ge fun p => (e.resolve_right (not_not.mpr lo)).not_ge
        (hi.ge.trans ((stdSimplex.asOrderHom z.1).monotone p))
    exact Or.inl a0
  obtain ⟨X,recov,st,en,low⟩ := realizeRows assemble W f hf exc seen
  refine ⟨⟨X,st,en,fun p e => low p ((onCap p).mp e)⟩,?_⟩
  intro m s g u
  refine (recoverAct f X recov g u).trans ?_
  unfold read
  rw [l]

lemma sameTrack {P : Prescription h ∂Δ[d] y} {Q : Prescription h (capHorn d) z}
    (hy : Relevant y) (eq : ∀ {l} (p : l ⟶ ⦋d⦌) e,
      Q.get (p ≫ skip d) (inCap p e) = P.get p e)
    (X : Solution P) (Y : Solution Q)
    (long : ∀ m (s : Flag ⦋d⦌ m) (g : Admissible 0 (Fin.last d) s) u,
      HEq (readTrack (Y.track.restrict (skip d)) g u) (readTrack X.track g u)) :
    Y.track.restrict (skip d) = X.track := by
  have lower (p : ⦋d⦌ ⟶ ⦋d⦌) (e : Lands (every _) p) :
      (Y.track.restrict (skip d)).restrict p = X.track.restrict p := by
    have a := (onBoundary.{v+1} p).mpr e
    rw [← trackComp,Y.restrict _ (inCap p a),eq,X.restrict _ a]
  apply Lower.trackExt
  · funext a
    have l : Lands (every _) (⦋d⦌.const ⦋d⦌ a) := by
      by_cases e : a = 0
      · exact ⟨Fin.last d,trivial,fun _ => e ▸
          (show (0 : Index ⦋d⦌) < Fin.last d from Fin.lt_def.mpr (crossing hy).1).ne⟩
      exact ⟨0,trivial,fun _ => e⟩
    exact congrArg (fun Z => Z.ob a) (lower _ l)
  intro a b m s g u
  by_cases e : a = 0 ∧ b = Fin.last d
  · obtain ⟨rfl,rfl⟩ := e
    exact long m s g u
  obtain ⟨p,d,w,_⟩ := chooseFixer g (boundarySeen g (not_and_or.mp e))
  refine (Lower.fixTrack _ g u w).symm.trans ?_
  rw [lower p d]
  exact Lower.fixTrack _ g u w

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open SSet Mot Mot.Day Opposite Gluing Transitions Interpolation MotMappingCore MotMappingCore.LongHom
open Mot.SmallCategories MotMappingCore.Pointwise MotCategoriesQuasi
variable {n m : SimplexCategory} {a b : Index n} {i : Index n → Prop}
  {O : Index n → InfinityCategory.{v}} {R : Fin 2 → EndData O}
variable {d : ℕ}
abbrev last (d : ℕ) := Fin.last d
abbrev inc (d : ℕ) := (skip d).toOrderHom
lemma incEq (x : Index ⦋d⦌) : inc d x = x.castSucc := congrFun Fin.succAbove_last _
lemma incZero (d : ℕ) : inc d 0 = 0 := incEq _
lemma incLast (d : ℕ) : inc d (last d) = pen d := incEq _
lemma incMono (d : ℕ) : StrictMono (inc d) := by
  intro a b l
  rw [incEq,incEq]
  exact Fin.castSucc_lt_castSucc_iff.mpr l

abbrev Flags (d : ℕ) := Core.flags.{v} (0 : Index ⦋d⦌) (last d)
abbrev Prefix (d : ℕ) := Core.flags.{v} (0 : Index ⦋d+1⦌) (pen d)
abbrev Full (d : ℕ) := Core.flags.{v} (0 : Index ⦋d+1⦌) (tip d)

lemma pushOk {s : Flag ⦋d⦌ m} (g : Admissible 0 (last d) s) :
    Admissible 0 (pen d) (imageFlag (skip d) s) := by
  have w : Admissible (inc d 0) (inc d (last d)) _ := admissible_image (skip d) g
  rw [incZero,incLast] at w
  exact w

def push (d : ℕ) : Flags.{v} d ⟶ Prefix d where
  app _ := ↾fun s => ⟨⟨_,pushOk s.down.property⟩⟩
  naturality := by intros; rfl

lemma pushMem (s : (Flags.{v} d).obj (op m)) (x : Index ⦋d⦌) (t) :
    inc d x ∈ ((push d).app _ s).down.val t ↔ x ∈ s.down.val t :=
  ⟨fun ⟨_,g,e⟩ => (incMono d).injective e ▸ g, fun g => ⟨x,g,rfl⟩⟩

lemma preInc (x : Index ⦋d+1⦌) (l : x ≤ pen d) : ∃ a, inc d a = x := by
  refine ⟨⟨x.val,Nat.lt_succ_of_le (Fin.le_def.mp l)⟩,?_⟩
  rw [incEq]
  rfl

def pull (d : ℕ) : Prefix.{v} d ⟶ Flags d where
  app _ := ↾fun s => ⟨⟨fun t => (inc d) ⁻¹' s.down.val t,
    fun _ _ l _ g => s.down.property.1 l g,fun t =>
    ⟨by rw [Set.mem_preimage,incZero]; exact (s.down.property.2 t).1,
     by rw [Set.mem_preimage,incLast]; exact (s.down.property.2 t).2.1,
     fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩⟩
  naturality := by intros; rfl

def shift (d : ℕ) : Flags.{v} d ≅ Prefix d where
  hom := push d
  inv := pull d
  hom_inv_id := by
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro z
    apply ULift.ext
    apply Subtype.ext
    funext t
    ext x
    exact pushMem z x t
  inv_hom_id := by
    apply NatTrans.ext
    funext l
    apply ConcreteCategory.hom_ext
    intro z
    apply ULift.ext
    apply Subtype.ext
    funext t
    ext x
    constructor
    · rintro ⟨a,g,rfl⟩
      exact g
    intro g
    obtain ⟨a,rfl⟩ := preInc x ((z.down.property.2 t).2.2 g).2
    exact ⟨a,g,rfl⟩

abbrev border (d : ℕ) : (Flags.{v} d).Subcomplex := rim (every _) 0 (last d)

lemma borderIff (z : (Flags.{v} d).obj (op m)) :
    z ∈ (border d).obj (op m) ↔ z ∈ (box 0 (last d) 0).obj (op m) := by
  constructor
  · rintro ⟨c⟩
    by_cases h : c.j = 0
    · obtain ⟨x,_,miss⟩ := c.right
      have w (t) : x ∉ z.down.val t := fun g => miss t ⟨g,h.symm ▸ Fin.zero_le _,Fin.le_last _⟩
      have l := Fin.pos_of_ne_zero (show x ≠ 0 from fun e => w 0 (e.symm ▸ (z.down.property.2 0).1))
      exact ⟨x,l,lt_of_le_of_ne (Fin.le_last _) (fun e =>
        w 0 (e.symm ▸ (z.down.property.2 0).2.1)),Or.inr ⟨l.ne',w⟩⟩
    by_cases e : c.j = last d
    · obtain ⟨x,_,miss⟩ := c.left
      have w (t) : x ∉ z.down.val t := fun g => miss t ⟨g,Fin.zero_le _,e.symm ▸ Fin.le_last _⟩
      have l := Fin.pos_of_ne_zero (show x ≠ 0 from fun e => w 0 (e.symm ▸ (z.down.property.2 0).1))
      exact ⟨x,l,lt_of_le_of_ne (Fin.le_last _) (fun e =>
        w 0 (e.symm ▸ (z.down.property.2 0).2.1)),Or.inr ⟨l.ne',w⟩⟩
    exact ⟨c.j,Fin.pos_of_ne_zero h,lt_of_le_of_ne (Fin.le_last _) e,Or.inl c.mem⟩
  · rintro ⟨x,l,r,w|⟨_,w⟩⟩
    · exact ⟨⟨x,w,⟨last d,trivial,fun _ h => r.not_ge h.2.2⟩,
        ⟨0,trivial,fun _ h => l.not_ge h.2.1⟩⟩⟩
    exact ⟨startSeam z.down.property ⟨x,trivial,w⟩⟩

lemma pushBox (z : (Flags.{v} d).obj (op m)) :
    (push d).app _ z ∈ (box 0 (pen d) 0).obj (op m) ↔ z ∈ (border d).obj (op m) := by
  rw [borderIff]
  constructor
  · rintro ⟨x,l,r,w⟩
    obtain ⟨a,rfl⟩ := preInc x r.le
    rw [← incZero d,(incMono d).lt_iff_lt] at l
    rw [← incLast d,(incMono d).lt_iff_lt] at r
    refine ⟨a,l,r,?_⟩
    rcases w with w|⟨_,w⟩
    · exact Or.inl fun t => (pushMem z a t).mp (w t)
    exact Or.inr ⟨l.ne',fun t e => w t ((pushMem z a t).mpr e)⟩
  · rintro ⟨x,l,r,w⟩
    have h := incMono d l
    have e : inc d x < inc d (last d) := incMono d r
    rw [incZero] at h
    rw [incLast] at e
    refine ⟨inc d x,h,e,?_⟩
    rcases w with w|⟨_,w⟩
    · exact Or.inl fun t => (pushMem z x t).mpr (w t)
    exact Or.inr ⟨h.ne',fun t g => w t ((pushMem z x t).mp g)⟩

variable {N : ℕ} {h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})}
    {y : (domain.{v} Δ[N]) _⦋d⦌} {z : (domain.{v} Δ[N]) _⦋d+1⦌}
    {P : Prescription h ∂Δ[d] y} {Q : Prescription h (capHorn d) z}
    (V : Prepared (boundaryLower P)) (W : Prepared (capLower Q))

def Shared (P : Prescription h ∂Δ[d] y) (Q : Prescription h (capHorn d) z) : Prop :=
  ∀ {l} (p : l ⟶ ⦋d⦌) e, Q.get (p ≫ skip d) (inCap p e) = P.get p e

lemma liftSeen {s : Flag ⦋d⦌ m} (v : Seen (every _) s) :
    Seen (exceptLast _) (imageFlag (skip d) s) := by
  obtain ⟨x,_,w⟩ := v
  refine ⟨inc d x,by rw [incEq]; exact (Fin.castSucc_lt_last _).ne,?_⟩
  rintro t ⟨a,g,e⟩
  exact w t ((incMono d).injective e ▸ g)

lemma sharedEval (sh : Shared P Q) {a b : Index ⦋d⦌} {s : Flag ⦋d⦌ m}
    (g : Admissible a b s) (v : Seen (every _) s) (u : Time.{v} m) :
    HEq (V.P.act a b m s g v u)
      (W.P.act _ _ m _ (admissible_image (skip d) g) (liftSeen v) u) := by
  obtain ⟨p,e,f,_⟩ := chooseFixer g v
  have l := (onBoundary.{v+1} p).mpr e
  obtain ⟨r,w,fix⟩ := fixRange _ ((onCap _).mp (inCap p l))
  have eq : (p ≫ skip d) ≫ r = (p ≫ skip d) := by ext : 2; exact funext fix
  have same : ((capLower Q).atOp r w).restrict (p ≫ skip d) =
      (boundaryLower P).atOp p e := by
    rw [(capLower Q).natural r w _ (show Lands _ ((p ≫ skip d) ≫ r) by
      rw [eq]; exact (onCap _).mp (inCap p l))]
    refine Eq.trans ?_ (sh p l)
    change (capLower Q).atOp _ _ = (capLower Q).atOp (p ≫ skip d) ((onCap _).mp (inCap p l))
    congr 1
  have fixed : Fixes r (imageFlag (skip d) s) := by
    rintro t _ ⟨x,hx,rfl⟩
    have q := fix x
    change r.toOrderHom (inc d (p.toOrderHom x)) = inc d (p.toOrderHom x) at q
    rw [f t x hx] at q
    exact q
  refine (V.lower _ _ _ _ g v u p e f).trans (HEq.trans ?_
    (W.lower _ _ _ _ _ _ u r w fixed).symm)
  rw [← same,trackComp]
  exact Lower.fixTrack _ g _ f

lemma sharedObjects (face : (domain Δ[N]).δ (tip d) z = y)
    (a : Index ⦋d⦌) :
    (endsAt h y 0).ob a = (endsAt h z 0).ob (inc d a) := by
  subst y
  exact congrArg (fun X => X.ob a) (Outer.tileFace (h 0) z.2.1
    (stdSimplex.objEquiv z.1) z.2.2 (skip d)).symm

lemma imagePart (s : Flag ⦋d⦌ m) (a b : Index ⦋d⦌) :
    imageFlag (skip d) (part s a b) =
      part (imageFlag (skip d) s) (inc d a) (inc d b) := by
  funext t
  ext x
  constructor
  · rintro ⟨q,⟨u,l,r⟩,rfl⟩
    exact ⟨⟨q,u,rfl⟩,(incMono d).monotone l,(incMono d).monotone r⟩
  rintro ⟨⟨q,u,rfl⟩,l,r⟩
  exact ⟨q,⟨u,(incMono d).le_iff_le.mp l,(incMono d).le_iff_le.mp r⟩,rfl⟩

def liftSeam {a b : Index ⦋d⦌} {s : Flag ⦋d⦌ m} (c : Seam (every _) a b s) :
    Seam (exceptLast _) (inc d a) (inc d b) (imageFlag (skip d) s) :=
  ⟨inc d c.j,fun t => ⟨_,c.mem t,rfl⟩,
    by rw [← imagePart]; exact liftSeen c.left,by rw [← imagePart]; exact liftSeen c.right⟩

lemma compHEq {X Y Z X' Y' Z' : InfinityCategory.{v}}
    (hx : X = X') (hy : Y = Y') (hz : Z = Z')
    {f : Action X Y m} {g : Action Y Z m} {f' : Action X' Y' m} {g' : Action Y' Z' m}
    (a : HEq f f') (b : HEq g g') :
    HEq (fun x => g (f x)) (fun x => g' (f' x)) := by
  cases hx; cases hy; cases hz; cases a; cases b; rfl

lemma sharedCut (sh : Shared P Q) (face : (domain Δ[N]).δ (tip d) z = y)
    {a b : Index ⦋d⦌} {s : Flag ⦋d⦌ m}
    (g : Admissible a b s) (c : Seam (every _) a b s) (u : Time.{v} m) :
    HEq (V.P.cutAction g c u)
      (W.P.cutAction (admissible_image (skip d) g) (liftSeam c) u) := by
  refine compHEq (sharedObjects (h := h) face a) (sharedObjects (h := h) face c.j)
    (sharedObjects (h := h) face b) ?_ ?_
  · refine (sharedEval V W sh (c.lhs g) c.left u).trans ?_
    apply heq_of_eq
    congr 1
    exact imagePart _ _ _
  · refine (sharedEval V W sh (c.rhs g) c.right u).trans ?_
    apply heq_of_eq
    congr 1
    exact imagePart _ _ _

lemma sameCut {a b a' b' : Index ⦋d+1⦌} {s : Flag ⦋d+1⦌ m}
    (g : Admissible a b s) (g' : Admissible a' b' s)
    (c : Seam (exceptLast _) a b s) (c' : Seam (exceptLast _) a' b' s) (u : Time.{v} m)
    (e : a = a') (f : b = b') :
    HEq (W.P.cutAction g c u) (W.P.cutAction g' c' u) := by
  subst a' b'
  exact heq_of_eq (funext (W.P.changeCut g c c' u))

lemma sharedRim (sh : Shared P Q) (face : (domain Δ[N]).δ (tip d) z = y)
    (w : (Flags d).obj (op m)) (c : Seam (every _) 0 (last d) w.down.val)
    (e : Seam (exceptLast _) 0 (pen d) ((push d).app _ w).down.val) (u : Time.{v} m) :
    HEq (V.P.cutAction w.down.property c u)
      (W.P.cutAction ((push d).app _ w).down.property e u) :=
  (sharedCut V W sh face w.down.property c u).trans
    (sameCut W _ _ _ e u (incZero d) (incLast d))

lemma sharedEnd (face : (domain Δ[N]).δ (tip d) z = y)
    (w : (Flags.{v} d).obj (op m)) (t : Fin 2) :
    HEq ((V.R t).eval w.down.property) ((W.R t).eval ((push d).app _ w).down.property) := by
  have eq : endsAt h y t = (endsAt h z t).restrict (skip d) := by
    subst y
    exact (Outer.tileFace (h t) _ _ _ _).symm
  refine ((V.hr t).2 _ _ _ _ w.down.property).trans
    (HEq.trans ?_ ((W.hr t).2 _ _ _ _ ((push d).app _ w).down.property).symm)
  rw [eq]
  have aux {a b : Index ⦋d+1⦌} (g : Admissible a b (imageFlag (skip d) w.down.val))
      (l : a = 0) (r : b = pen d) :
      HEq (evaluateFlag (endsAt h z t) g)
        (evaluateFlag (endsAt h z t) ((push d).app _ w).down.property) := by
    subst a b
    rfl
  exact aux (admissible_image (skip d) w.down.property) (incZero d) (incLast d)

lemma sourceEq (face : (domain Δ[N]).δ (tip d) z = y) :
    ((endsAt h y 0).ob 0).val = ((endsAt h z 0).ob 0).val := by
  have e := sharedObjects (h := h) face 0
  rw [incZero] at e
  exact congrArg Subtype.val e

lemma targetEq (face : (domain Δ[N]).δ (tip d) z = y) :
    ((endsAt h y 0).ob (last d)).val = ((endsAt h z 0).ob (pen d)).val := by
  have e := sharedObjects (h := h) face (last d)
  rw [incLast] at e
  exact congrArg Subtype.val e

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open SSet Mot Mot.Day Opposite Gluing Transitions Interpolation MotMappingCore MotMappingCore.LongHom
open Mot.SmallCategories MotMappingCore.Pointwise MotCategoriesQuasi
variable {n m : SimplexCategory} {a b : Index n} {i : Index n → Prop}
  {O : Index n → InfinityCategory.{v}} {R : Fin 2 → EndData O}
variable {j k : Index n} {s t r : Flag n m}
open Long

def pairFlag (j k : Index n) : Flag n m := fun _ => {j,k}

lemma pairOk (l : j ≤ k) : Admissible (m := m) j k (pairFlag j k) :=
  ⟨monotone_const,fun _ => ⟨Or.inl rfl,Or.inr rfl,by
    rintro _ (rfl|rfl)
    · exact ⟨le_rfl,l⟩
    · exact ⟨l,le_rfl⟩⟩⟩

lemma pairOnly (adj : j.val + 1 = k.val) (g : Admissible j k t) :
    t = pairFlag j k := by
  funext z
  ext x
  change _ ↔ x = j ∨ x = k
  constructor
  · intro h
    have ⟨l,r⟩ := (g.2 z).2.2 h
    change j.val ≤ x.val at l
    change x.val ≤ k.val at r
    simp only [Fin.ext_iff]
    omega
  rintro (rfl|rfl)
  · exact (g.2 z).1
  · exact (g.2 z).2.1

lemma edgeEval (X : Cell.{v} n) (p : j ≤ k) (m : SimplexCategory) x :
    evaluateFlag X (pairOk (m := m) p) x =
      (edgeFunctor (X.restrict (line p))).app (op m) x := by
  let f := m.const ⦋0⦌ 0
  let s : Flag n ⦋0⦌ := imageFlag (line p) (fun _ => Set.univ)
  have eq : s ∘ f.toOrderHom = pairFlag (m := m) j k := by
    funext t
    ext y
    change (∃ a : Fin 2, a ∈ Set.univ ∧ (if a = 0 then j else k) = y) ↔
      y ∈ ({j,k} : Set _)
    constructor
    · rintro ⟨a,_,rfl⟩
      fin_cases a <;> simp
    · rintro (e|e)
      · exact ⟨0,Set.mem_univ _,e.symm⟩
      · exact ⟨1,Set.mem_univ _,(show y = k from e).symm⟩
  have hs : Admissible j k s := admissible_image (line p)
    (i := 0) (j := 1) (s := fun _ => Set.univ) ⟨monotone_const,
    fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  have g : Admissible j k (s ∘ f.toOrderHom) := eq.symm ▸ pairOk p
  have w : evaluateFlag X g = evaluateFlag X (pairOk (m := m) p) := by
    unfold evaluateFlag
    congr 2
  rw [← w,evaluateFlag,X.natural _ _ _ _ hs _ f g]
  change (X.act j k _ _ hs).app _ (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),x) = _
  rw [Category.id_comp]
  rfl

lemma shorten (hj : 0 < j) (h : Admissible 0 j s) (d : Seam (exceptLast _) 0 j s) :
    ∃ e : Seam (exceptLast _) 0 j s, e.j < j := by
  rcases (((h.2 0).2.2 (d.mem 0)).2).eq_or_lt with eq|lt
  · have v : Seen (exceptLast _) s := by
      obtain ⟨x,l,w⟩ := d.left
      exact ⟨x,l,fun u g => w u ⟨g,Fin.zero_le _,eq.symm ▸ ((h.2 u).2.2 g).2⟩⟩
    exact ⟨startSeam h v,hj⟩
  exact ⟨d,lt⟩

lemma tipCut (F : PartialRows (exceptLast n) O R)
    (hj : 0 < j) (last : k = Fin.last n.len) (adj : j.val + 1 = k.val)
    (h : Admissible 0 j s) (g : Admissible 0 k r)
    (union : ∀ z, r z = insert k (s z)) (d : Seam (exceptLast _) 0 j s)
    (c : Seam (exceptLast _) 0 k r) (v : Seen (exceptLast _) (pairFlag (m := m) j k)) u x :
    F.cutAction g c u x = F.act _ _ _ _ (pairOk (beforeLast adj).le) v u
      (F.cutAction h d u x) := by
  obtain ⟨e,l⟩ := shorten hj h d
  rw [F.changeCut h d e]
  have jk := beforeLast adj
  have left : part r 0 e.j = part s 0 e.j := by
    funext z
    ext y
    rw [part,part,union]
    exact ⟨fun w => ⟨w.1.resolve_left (fun p => (l.trans jk).not_ge (p ▸ w.2.2)),w.2⟩,
      fun w => ⟨Or.inr w.1,w.2⟩⟩
  have right : ∀ z, part r e.j k z = part s e.j j z ∪ pairFlag j k z := by
    intro z
    ext y
    simp only [part,union,pairFlag,Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_Icc,
      Set.mem_union,Set.mem_singleton_iff]
    constructor
    · rintro ⟨p|p,w,_⟩
      · exact Or.inr (Or.inr p)
      · exact Or.inl ⟨p,w,((h.2 z).2.2 p).2⟩
    · rintro (⟨p,w,q⟩|rfl|rfl)
      · exact ⟨Or.inr p,w,q.trans jk.le⟩
      · exact ⟨Or.inr (h.2 z).2.1,l.le,jk.le⟩
      · exact ⟨Or.inl rfl,(l.trans jk).le,le_rfl⟩
  have vis : Seen (exceptLast _) (part r e.j k) := by
    obtain ⟨y,hy,miss⟩ := e.right
    refine ⟨y,hy,fun z w => ?_⟩
    rw [right] at w
    rcases w with w|p|p
    · exact miss z w
    · exact miss z (p.symm ▸ show j ∈ part s e.j j z from ⟨(h.2 z).2.1,l.le,le_rfl⟩)
    · exact hy ((show y = k from p).trans last)
  let f : Seam (exceptLast _) 0 k r := ⟨e.j,fun z => by rw [union]; exact Or.inr (e.mem z),
    by rw [left]; exact e.left,vis⟩
  rw [F.changeCut g c f]
  unfold PartialRows.cutAction
  rw [F.comp _ _ _ _ _ _ _ (e.rhs h) (pairOk jk.le) (f.rhs g) e.right v f.right u right]
  have eq : F.act 0 e.j m _ (f.lhs g) f.left u = F.act 0 e.j m _ (e.lhs h) e.left u := by
    congr 1
  rw [eq]

variable {d : ℕ}
abbrev addBit (hj : 0 < pen d) :=
  (push.{v} d ▷ Δ[1]) ≫ append (k := tip d) hj rfl

lemma bitOne (hj : 0 < pen d) (w : (Flags.{v} d).obj (op m)) (x : Index m) :
    ((addBit hj).app _ (w,stdSimplex.const 1 1 _)).down.val x =
      insert (tip d) (((push d).app _ w).down.val x) := by
  ext a
  change (a = tip d ∨ a ∈ ((push d).app _ w).down.val x ∧
    (a ≠ pen d ∨ (1 : Fin 2) = 1)) ↔ _
  simp

lemma seamIff {a b : Index n} {s : Flag n m} :
    Nonempty (Seam (exceptLast _) a b s) ↔ Nonempty (Cut (Fin.last _) a b s) :=
  ⟨fun ⟨c⟩ => ⟨⟨c.j,c.mem,c.left,c.right⟩⟩,fun ⟨c⟩ => ⟨⟨c.j,c.mem,c.left,c.right⟩⟩⟩

lemma bitRim (hj : 0 < pen d) (w : (Flags.{v} d).obj (op m)) (u : Time.{v} m) :
    Nonempty (Seam (exceptLast _) 0 (tip d) ((addBit hj).app _ (w,u)).down.val) ↔
      w ∈ (border d).obj (op m) ∨ u = stdSimplex.const 1 0 _ := by
  rw [seamIff,← pushBox]
  exact wallIff hj (k := tip d) rfl rfl ((push d).app _ w) u

lemma prefixRim (hj : 0 < pen d) (w : (Flags.{v} d).obj (op m)) :
    Nonempty (Seam (exceptLast _) 0 (pen d) ((push d).app _ w).down.val) ↔
      w ∈ (border d).obj (op m) := by
  rw [seamIff,← pushBox]
  exact rimIff hj (k := tip d) rfl rfl ((push d).app _ w)

def swap (U : SSet.{v}) : (U ⊗ Δ[1]) ⊗ Δ[1] ⟶ (U ⊗ Δ[1]) ⊗ Δ[1] where
  app _ := ↾fun z => ((z.1.1,z.2),z.1.2)
  naturality := by intros; rfl

abbrev coordinates (hj : 0 < pen d) : Flags.{v} d ⊗ Δ[1] ≅ Full d :=
  ((tensorRight Δ[1]).mapIso (shift d)) ≪≫ lastCube hj rfl

lemma actOn {A B U : SSet.{v}} (f : U ⟶ SpaceOf A B)
    (z : U.obj (op m)) (x : A.obj (op m)) :
    act f z x = run (Core.family (f.app _ z).val) x := congrFun (actEncode f z) x

variable {O' : Index ⦋d+1⦌ → InfinityCategory.{v}} {R' : Fin 2 → EndData O'}
    (P : PartialRows (exceptLast _) O' R')

abbrev A0 (O : Index n → InfinityCategory.{v}) := (O 0).val
abbrev B0 (O : Index ⦋d+1⦌ → InfinityCategory.{v}) := (O (pen d)).val
abbrev D0 (O : Index ⦋d+1⦌ → InfinityCategory.{v}) := (O (tip d)).val

def unpack (hj : 0 < pen d) (K : (Flags d ⊗ Δ[1]) ⊗ Δ[1] ⟶ SpaceOf (A0 O') (D0 O')) :
    Row O' 0 (tip d) := ((coordinates hj).inv ▷ _) ≫ swap _ ≫ K

def prior (q : Flags d ⊗ Δ[1] ⟶ SpaceOf (A0 O') (B0 O')) : Row O' 0 (pen d) :=
  (pull d ▷ _) ≫ q

lemma priorAct (q : Flags d ⊗ Δ[1] ⟶ SpaceOf (A0 O') (B0 O'))
    (z : (Flags d).obj (op m)) (u : Time m) x :
    act (prior (O' := O') q) (m := m) ((push d).app _ z,u) x =
      act q (m := m) (z,u) x := by
  have e : (push d ▷ Δ[1]) ≫ prior (O' := O') q = q := by
    change ((shift d).hom ▷ Δ[1]) ≫ ((shift d).inv ▷ Δ[1]) ≫ q = q
    rw [← Category.assoc,← MonoidalCategory.comp_whiskerRight,Iso.hom_inv_id]
    simp
  have w := congrArg (fun f => act f (m := m) (z,u) x) e
  dsimp only at w
  erw [actPull (prior (O' := O') q)] at w
  exact w

lemma unpackAct (hj : 0 < pen d)
    (K : (Flags d ⊗ Δ[1]) ⊗ Δ[1] ⟶ SpaceOf (A0 O') (D0 O'))
    (z : (Flags d).obj (op m)) (u v : Time m) x :
    act (unpack (O' := O') hj K) (m := m) ((addBit hj).app _ (z,v),u) x =
      act K (m := m) ((z,u),v) x := by
  have e : ((coordinates hj).hom ▷ Δ[1]) ≫ unpack (O' := O') hj K = swap _ ≫ K := by
    unfold unpack
    rw [← Category.assoc,← MonoidalCategory.comp_whiskerRight,Iso.hom_inv_id]
    simp
  have w := congrArg (fun f => act f (m := m) ((z,v),u) x) e
  dsimp only at w
  have l := actPull (unpack (O' := O') hj K) ((coordinates hj).hom ▷ Δ[1]) (m := m) ((z,v),u) x
  have r := actPull K (swap _) (m := m) ((z,v),u) x
  exact (l.symm.trans w).trans r

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open SSet Mot Mot.Day Opposite Gluing Transitions Interpolation MotMappingCore MotMappingCore.LongHom
open Mot.SmallCategories MotMappingCore.Pointwise MotCategoriesQuasi
variable {n m : SimplexCategory} {a b : Index n} {i : Index n → Prop}
  {O : Index n → InfinityCategory.{v}} {R : Fin 2 → EndData O}
variable {d : ℕ} {O' : Index ⦋d+1⦌ → InfinityCategory.{v}} {R' : Fin 2 → EndData O'}
    (P : PartialRows (exceptLast _) O' R')

lemma pushOnto (w : (Prefix.{v} d).obj (op m)) :
    ∃ z, (push d).app _ z = w :=
  ⟨(pull d).app _ w,ConcreteCategory.congr_hom (NatTrans.congr_app (shift d).inv_hom_id _) w⟩

lemma addOnto (hj : 0 < pen d) (w : (Full.{v} d).obj (op m)) :
    ∃ z u, (addBit hj).app _ (z,u) = w :=
  ⟨_,_,ConcreteCategory.congr_hom (NatTrans.congr_app (coordinates hj).inv_hom_id _) w⟩

abbrev EdgeOf (O' : Index ⦋d+1⦌ → InfinityCategory.{v}) := B0 O' ⟶ D0 O'
def IsEdge (R' : Fin 2 → EndData O') (p : EdgeOf O') : Prop :=
  ∀ t m (s : Flag ⦋d+1⦌ m) (g : Admissible (pen d) (tip d) s) x,
    (R' t).eval g x = p.app _ x

abbrev MotionRow (d : ℕ) (A B : SSet.{v}) := Flags d ⊗ Δ[1] ⟶ SpaceOf A B
abbrev MotionRim (d : ℕ) (A B : SSet.{v}) := (border d : SSet) ⊗ Δ[1] ⟶ SpaceOf A B
abbrev Ends (d : ℕ) (A B : SSet.{v}) := Fin 2 → (Flags d ⟶ SpaceOf A B)
abbrev PathRow (d : ℕ) (A B : SSet.{v}) := (Flags d ⊗ Δ[1]) ⊗ Δ[1] ⟶ SpaceOf A B
abbrev PathRim (d : ℕ) (A B : SSet.{v}) := ((border d : SSet) ⊗ Δ[1]) ⊗ Δ[1] ⟶ SpaceOf A B

structure PrefixData (a : MotionRim d (A0 O') (B0 O')) (e : Ends d (A0 O') (B0 O')) : Prop where
  side : ∀ m (z : (border d : SSet).obj (op m)) (u : Time m) x
    (c : Seam (exceptLast _) 0 (pen d) ((push d).app _ z.val).down.val),
    act a (m := m) (z,u) x = P.cutAction ((push d).app _ z.val).down.property c u x
  ends : ∀ t m (z : (Flags d).obj (op m)) x,
    act (e t) z x = (R' t).eval ((push d).app _ z).down.property x

lemma priorMatches (hj : 0 < pen d)
    {a : MotionRim d (A0 O') (B0 O')} {e : Ends d (A0 O') (B0 O')}
    (data : PrefixData P a e) (q : MotionRow d (A0 O') (B0 O'))
    (side : ((border d).ι ▷ _) ≫ q = a) (ends : ∀ t, MotKan.endpoint _ t ≫ q = e t) :
    Matches P (prior (O' := O') q) := by
  constructor
  · intro m w u x c
    obtain ⟨z,rfl⟩ := pushOnto w
    rw [priorAct]
    have l := data.side m ⟨z,(prefixRim hj z).mp ⟨c⟩⟩ u x c
    erw [← side,actPull q] at l
    exact l
  · intro t m w x
    obtain ⟨z,rfl⟩ := pushOnto w
    rw [priorAct]
    have l := data.ends t m z x
    erw [← ends,actPull q] at l
    exact l

lemma linkedOfPost (hj : 0 < pen d) (p : EdgeOf O') (hp : IsEdge R' p)
    (q : MotionRow d (A0 O') (B0 O')) (K : PathRow d (A0 O') (D0 O'))
    (eq : ι₁ ≫ K = q ≫ post _ p) :
    Linked (R' := R') (prior (O' := O') q) (unpack (O' := O') hj K) := by
  intro m s t r g w l u join x
  have step (z : (Prefix d).obj (op m)) (es : z.down.val = s) :
      act (unpack (O' := O') hj K) (m := m) (⟨⟨r,l⟩⟩,u) x =
        (R' 0).eval w (act (prior (O' := O') q) (m := m) (z,u) x) := by
    obtain ⟨z,rfl⟩ := pushOnto z
    subst s
    have e : (⟨⟨r,l⟩⟩ : (Full.{v} d).obj (op m)) =
        (addBit hj).app _ (z,stdSimplex.const 1 1 _) := by
      apply ULift.ext
      apply Subtype.ext
      funext b
      rw [bitOne]
      change r b = _
      rw [join,pairOnly (j := pen d) (k := tip d) rfl w]
      ext y
      have h := (g.2 b).2.1
      simp only [pairFlag,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
      grind
    rw [e,unpackAct,priorAct,hp]
    have l := congrArg (fun f => act f (m := m) (z,u) x) eq
    dsimp only at l
    have a := actPull K ι₁ (m := m) (z,u) x
    have b := actPost q p (m := m) (z,u) x
    exact (a.symm.trans l).trans b
  exact step ⟨⟨s,g⟩⟩ rfl

structure Paths (hj : 0 < pen d) where
  b : MotionRow d (A0 O') (D0 O')
  H : PathRim d (A0 O') (D0 O')
  L : Fin 2 → MotionRow d (A0 O') (D0 O')
  floor : ∀ m (z : (Flags d).obj (op m)) (u : Time m) x
    (c : Seam (exceptLast _) 0 (tip d) ((addBit hj).app _ (z,stdSimplex.const 1 0 _)).down.val),
    act b (m := m) (z,u) x =
      P.cutAction ((addBit hj).app _ (z,stdSimplex.const 1 0 _)).down.property c u x
  side : ∀ m (z : (border d : SSet).obj (op m)) (u v : Time m) x
    (c : Seam (exceptLast _) 0 (tip d) ((addBit hj).app _ (z.val,v)).down.val),
    act H (m := m) ((z,u),v) x = P.cutAction ((addBit hj).app _ (z.val,v)).down.property c u x
  ends : ∀ t m (z : (Flags d).obj (op m)) (v : Time m) x,
    act (L t) (m := m) (z,v) x = (R' t).eval ((addBit hj).app _ (z,v)).down.property x

lemma paths (hj : 0 < pen d) : Nonempty (Paths P hj) := by
  let f := ι₀ ≫ addBit.{v} hj
  let g := ((border d).ι ▷ Δ[1]) ≫ addBit.{v} hj
  obtain ⟨b,hb⟩ := cutMap P f (fun _ z => (bitRim hj z _).mpr (Or.inr rfl))
  obtain ⟨H,hH⟩ := cutMap P g (fun _ z => (bitRim hj z.1.val z.2).mpr (Or.inl z.1.property))
  refine ⟨⟨b,swap _ ≫ H,fun t => addBit hj ≫ (R' t).row 0 (tip d),
    fun m z u x c => hb m z c u x,?_,?_⟩⟩
  · intro m z u v x c
    exact (actPull H (swap _) (m := m) ((z,u),v) x).trans (hH m (z,v) c u x)
  · intro t m z v x
    exact (actPull _ (addBit hj) (m := m) (z,v) x).trans ((R' t).row_eval _ x)

variable {P} {hj : 0 < pen d} (D : Paths P hj)

lemma Paths.eh (t : Fin 2) : (MotKan.endpoint _ t ▷ _) ≫ D.H =
    ((border d).ι ▷ _) ≫ D.L t := by
  apply actExt
  intro m z x
  let c := ((bitRim hj z.1.val z.2).mpr (Or.inl z.1.property)).some
  rw [actPull,actPull]
  exact (D.side m z.1 _ z.2 x c).trans
    ((P.atEnd _ c t x).trans (D.ends t m z.1.val z.2 x).symm)

lemma Paths.lh : ι₀ ≫ D.H = ((border d).ι ▷ _) ≫ D.b := by
  apply actExt
  intro m z x
  let c := ((bitRim hj z.1.val _).mpr (Or.inr rfl)).some
  rw [actPull,actPull]
  exact (D.side m z.1 z.2 _ x c).trans (D.floor m z.1.val z.2 x c).symm

lemma Paths.ll (t : Fin 2) : ι₀ ≫ D.L t = MotKan.endpoint _ t ≫ D.b := by
  apply actExt
  intro m z x
  let c := ((bitRim hj z _).mpr (Or.inr rfl)).some
  rw [actPull,actPull]
  exact (D.ends t m z _ x).trans ((P.atEnd _ c t x).symm.trans (D.floor m z _ x c).symm)

variable {a : MotionRim d (A0 O') (B0 O')} {e : Ends d (A0 O') (B0 O')}
    (data : PrefixData P a e) {p : EdgeOf O'} (hp : IsEdge R' p)

lemma unionBit (hj : 0 < pen d) (z : (Flags.{v} d).obj (op m)) (t : Index m) :
    ((addBit hj).app _ (z,stdSimplex.const 1 1 _)).down.val t =
      ((push d).app _ z).down.val t ∪ pairFlag (pen d) (tip d) t := by
  rw [bitOne]
  ext y
  have h := (((push d).app _ z).down.property.2 t).2.1
  simp only [pairFlag,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
  grind

include data hp in
lemma Paths.rl (t : Fin 2) : ι₁ ≫ D.L t = e t ≫ post _ p := by
  apply actExt
  intro m z x
  let g := pairOk (m := m) (Fin.le_last (pen d))
  have eq := (R' t).comp _ _ _ _ _ _ _ ((push d).app _ z).down.property g
    ((addBit hj).app _ (z,stdSimplex.const 1 1 _)).down.property (unionBit hj z) x
  rw [actPull,actPost,data.ends,← hp t m _ g]
  exact (D.ends t m z _ x).trans eq

include data hp in
lemma Paths.rh
    (fix : ∀ m s h v u x, P.act (pen d) (tip d) m s h v u x = (R' 0).eval h x) :
    ι₁ ≫ D.H = a ≫ post _ p := by
  apply actExt
  intro m z x
  let c := ((bitRim hj z.1.val (stdSimplex.const 1 1 _)).mpr (Or.inl z.1.property)).some
  let w := ((prefixRim hj z.1.val).mpr z.1.property).some
  let g := pairOk (m := m) (Fin.le_last (pen d))
  have v := capSeen (j := pen d) (k := tip d) rfl rfl g (Or.inl hj.ne')
  rw [actPull,actPost]
  refine Eq.trans ?_ (congrArg (fun y => p.app _ y) (data.side m z.1 z.2 x w).symm)
  refine (D.side m z.1 z.2 _ x c).trans ?_
  rw [tipCut P hj rfl rfl _ _ (bitOne hj z.1.val) w c v,fix,hp]

lemma Paths.matches (K : PathRow d (A0 O') (D0 O'))
    (side : (((border d).ι ▷ _) ▷ _) ≫ K = D.H)
    (ends : ∀ t, (MotKan.endpoint _ t ▷ _) ≫ K = D.L t)
    (floor : ι₀ ≫ K = D.b) : Matches P (unpack (O' := O') hj K) := by
  constructor
  · intro m w u x c
    obtain ⟨z,v,rfl⟩ := addOnto hj w
    rw [unpackAct]
    rcases (bitRim hj z v).mp ⟨c⟩ with e|rfl
    · have eq := D.side m ⟨z,e⟩ u v x c
      erw [← side,actPull K] at eq
      exact eq
    · have eq := D.floor m z u x c
      erw [← floor,actPull K] at eq
      exact eq
  · intro t m w x
    obtain ⟨z,v,rfl⟩ := addOnto hj w
    rw [unpackAct]
    have eq := D.ends t m z v x
    erw [← ends,actPull K] at eq
    exact eq

variable {N k : ℕ} {h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})}
    {y : (domain.{v} Δ[N]) _⦋d⦌} {z : (domain.{v} Δ[N]) _⦋d+1⦌}
    {Q : Prescription h (capHorn d) z} {o : Fin k} (W : Prepared (capLower Q))

lemma finalFixed (hy : Relevant y) (hz : Appended y o z)
    (m s g v u x) :
    W.P.act (pen d) (tip d) m s g v u x = (W.R 0).eval g x := by
  have e : ¬ (stdSimplex.objEquiv z.1).toOrderHom (pen d) < 2 :=
    not_lt.mpr (capTimes hy hz).2.ge
  rw [W.still _ _ (Or.inr e) _ _ _ _ u (stdSimplex.const 1 0 _)]
  exact W.P.ends _ _ _ _ _ _ _ _

abbrev finalEdge (h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v}))
    (z : (domain.{v} Δ[N]) _⦋d+1⦌) :=
  edgeFunctor ((endsAt h z 0).restrict (lastEdge d))

lemma actualEdge (hy : Relevant y) (hz : Appended y o z) :
    IsEdge W.R (finalEdge h z) := by
  intro t m s g x
  have v := capSeen (j := pen d) (k := tip d) rfl rfl g (Or.inl (penPos hy).ne')
  rw [← W.P.ends _ _ _ _ g v t,finalFixed W hy hz]
  have eq := eq_of_heq ((W.hr 0).2 _ _ _ _ g)
  rw [eq]
  obtain rfl := pairOnly (j := pen d) (k := tip d) rfl g
  exact edgeEval _ (Fin.le_last (pen d)) m x

def ExtendsRow {A B : SSet.{v}} (Q : Prescription h (capHorn d) z)
    (q : MotionRow d A B) : Prop :=
  ∃ Y : Solution Q, ∀ m (s : Flag ⦋d⦌ m) (g : Admissible 0 (last d) s) u,
    HEq (readTrack (Y.track.restrict (skip d)) g u) (run (readAction q g u))

lemma extendsPrior (Y : Solution Q)
    (q : MotionRow d (A0 (endsAt h z 0).ob) (B0 (endsAt h z 0).ob))
    (long : ∀ m s (g : Admissible 0 (pen d) (m := m) s) u,
      HEq (readTrack Y.track g u)
        (run (readAction (prior (O' := (endsAt h z 0).ob) q) g u))) :
    ExtendsRow Q q := by
  refine ⟨Y,?_⟩
  intro m s g u
  have w : HEq (readTrack (Y.track.restrict (skip d)) g u)
      (readTrack Y.track (pushOk g) u) := by
    have aux {a b} (v : Admissible a b (imageFlag (skip d) s)) (l : a = 0) (r : b = pen d) :
        HEq (readTrack Y.track v u) (readTrack Y.track (pushOk g) u) := by subst a b; rfl
    exact aux (admissible_image (skip d) g) (incZero d) (incLast d)
  refine w.trans ((long _ _ (pushOk g) u).trans ?_)
  apply heq_of_eq
  have a := funext (priorAct (O' := (endsAt h z 0).ob) q (m := m) ⟨⟨s,g⟩⟩ (PartialRows.clock u))
  erw [actEncode,actEncode] at a
  exact a

structure Request (Q : Prescription h (capHorn d) z) {A B D : SSet.{v}}
    (a : MotionRim d A B) (e : Ends d A B) (p : B ⟶ D) where
  b : MotionRow d A D
  H : PathRim d A D
  L : Fin 2 → MotionRow d A D
  eh : ∀ t, (MotKan.endpoint _ t ▷ _) ≫ H = ((border d).ι ▷ _) ≫ L t
  lh : ι₀ ≫ H = ((border d).ι ▷ _) ≫ b
  rh : ι₁ ≫ H = a ≫ post _ p
  ll : ∀ t, ι₀ ≫ L t = MotKan.endpoint _ t ≫ b
  rl : ∀ t, ι₁ ≫ L t = e t ≫ post _ p
  finish : ∀ (q : MotionRow d A B) (K : PathRow d A D),
    ((border d).ι ▷ _) ≫ q = a → (∀ t, MotKan.endpoint _ t ≫ q = e t) →
    (((border d).ι ▷ _) ▷ _) ≫ K = H →
    (∀ t, (MotKan.endpoint _ t ▷ _) ≫ K = L t) →
    ι₀ ≫ K = b → ι₁ ≫ K = q ≫ post _ p → ExtendsRow Q q

lemma localRequest (hy : Relevant y) (hz : Appended y o z)
    {a : MotionRim d (A0 (endsAt h z 0).ob) (B0 (endsAt h z 0).ob)}
    {e : Ends d (A0 (endsAt h z 0).ob) (B0 (endsAt h z 0).ob)}
    (data : PrefixData W.P a e) : Nonempty (Request Q a e (finalEdge h z)) := by
  have hp := actualEdge W hy hz
  obtain ⟨D⟩ := paths W.P (penPos hy)
  refine ⟨⟨D.b,D.H,D.L,D.eh,D.lh,D.rh data hp (finalFixed W hy hz),D.ll,D.rl data hp,?_⟩⟩
  intro q K s t w x l r
  obtain ⟨Y,long⟩ := capSolution hy hz W _ _ (priorMatches W.P (penPos hy) data q s t)
    (D.matches K w x l) (linkedOfPost (penPos hy) _ hp q K r)
  exact extendsPrior Y q long

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs
open SSet Mot Mot.Day Opposite Gluing Transitions Interpolation MotMappingCore MotMappingCore.LongHom
open Mot.SmallCategories MotMappingCore.Pointwise MotCategoriesQuasi
variable {d N k : ℕ} {h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})}
    {y : (domain.{v} Δ[N]) _⦋d⦌} {z : (domain.{v} Δ[N]) _⦋d+1⦌}
    {P : Prescription h ∂Δ[d] y} {Q : Prescription h (capHorn d) z}
    {A B D A' B' D' : SSet.{v}}

lemma transportRequest {p : B ⟶ D} {p' : B' ⟶ D'} (s : A = A') (t : B = B')
    (u : D' = D) (hp : eqToHom t ≫ p' ≫ eqToHom u = p)
    (a : MotionRim d A B) (e : Ends d A B)
    (ok : ∀ (a' : MotionRim d A' B') (e' : Ends d A' B'),
      HEq a a' → HEq e e' → Nonempty (Request Q a' e' p')) :
    Nonempty (Request Q a e p) := by
  subst A' B' D'
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id] at hp
  subst p'
  exact ok a e HEq.rfl HEq.rfl

lemma actTransport {U : SSet.{v}} {m : SimplexCategory}
    (s : A = A') (t : B = B') {a : U ⟶ SpaceOf A B} {a' : U ⟶ SpaceOf A' B'}
    (eq : HEq a a') (z : U.obj (op m)) : HEq (act a z) (act a' z) := by
  subst A' B'
  cases eq
  rfl

lemma endTransport {m : SimplexCategory}
    (s : A = A') (t : B = B') {e : Ends d A B} {e' : Ends d A' B'}
    (eq : HEq e e') (l : Fin 2) (z : (Flags d).obj (op m)) :
    HEq (act (e l) z) (act (e' l) z) := by
  subst A' B'
  cases eq
  rfl

abbrev Src (h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v}))
    (y : (domain.{v} Δ[N]) _⦋d⦌) := ((endsAt h y 0).ob 0).val
abbrev Tgt (h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v}))
    (y : (domain.{v} Δ[N]) _⦋d⦌) := ((endsAt h y 0).ob (last d)).val

variable {F G E : SymmetricMonoidal.{v}} {J : Vertex (strong F G)}
    {b : Δ[N] ⟶ strong F E} {o : Fin k}

lemma requestAt (hh : ∀ j, Family.{u,v} J b (h j)) (hy : Relevant y)
    (size : (y.2.1.obj (Fin.last d)).size = k) (hz : Appended y o z)
    (sh : Shared P Q) (V : Prepared (boundaryLower P))
    (a : MotionRim d (Src h y) (Tgt h y)) (ha : OnRim V.P a) :
    Nonempty (Request Q a (fun t => (V.R t).row 0 (last d))
      (eqToHom (terminalObject hh hy size) ≫ projection E.val k o)) := by
  obtain ⟨W⟩ := prepareCap hy Q
  have s := sourceEq (h := h) hz.1
  have t := targetEq (h := h) hz.1
  obtain ⟨l,r,eq⟩ := projectionRealized (hh 0) hy hz
  refine transportRequest (p' := finalEdge h z) s t r ?_ _ _ ?_
  · rw [← eq,eqToHom_trans_assoc]
    rfl
  intro a' e' ea ee
  apply localRequest W hy hz
  constructor
  · intro m w u x c
    let d' := (show Nonempty (Seam (every _) 0 (last d) w.val.down.val) from w.property).some
    have aeq := actTransport s t (a := a) (a' := a') ea (m := m) (w,u)
    exact congrFun (eq_of_heq (aeq.symm.trans ((heq_of_eq (funext (fun x => ha m w u x d'))).trans
      (sharedRim V W sh hz.1 w.val d' c u)))) x
  · intro j m w x
    have aeq := endTransport s t (e := fun t => (V.R t).row 0 (last d)) (e' := e') ee j w
    exact congrFun (eq_of_heq (aeq.symm.trans ((heq_of_eq (funext ((V.R j).row_eval w))).trans
      (sharedEnd V W hz.1 w j)))) x

lemma solveRequests (E : SymmetricMonoidal.{v}) (t : B = value E.val k)
    (z : Fin k → (domain.{v} Δ[N]) _⦋d+1⦌)
    (Q : ∀ i, Prescription h (capHorn d) (z i))
    (a : MotionRim d A B) (e : Ends d A B)
    (ea : ∀ j, MotKan.endpoint _ j ≫ a = (border d).ι ≫ e j)
    (requests : ∀ i, Nonempty (Request (Q i) a e (eqToHom t ≫ projection E.val k i))) :
    ∃ q : MotionRow d A B, ((border d).ι ▷ _) ≫ q = a ∧
      (∀ j, MotKan.endpoint _ j ≫ q = e j) ∧ ∀ i, ExtendsRow (Q i) q := by
  subst B
  simp only [eqToHom_refl,Category.id_comp] at requests
  let req := fun i => (requests i).some
  have quasi (j : ℕ) : (value E.val j).Quasicategory :=
    ((E.val.app _ (nerveEquiv.symm ⟨j⟩) : Cell.{v} ⦋0⦌).ob 0).property
  have := quasi k
  have := quasi 1
  obtain ⟨q,K,s,w,g⟩ := liftRim (projection E.val k) (E.property k) (border d) a e
    (fun i => (req i).b) (fun i => (req i).H) (fun i => (req i).L) ea
    (fun i => (req i).eh) (fun i => (req i).lh) (fun i => (req i).rh)
    (fun i => (req i).ll) (fun i => (req i).rl)
  refine ⟨q,s,w,fun i => ?_⟩
  obtain ⟨l,r,u,v⟩ := g i
  exact (req i).finish q (K i) s w l r u v

lemma simultaneous (hh : ∀ j, Family.{u,v} J b (h j)) : SolveTracks h := by
  intro d y hy k size _ z hz P Q sh
  obtain ⟨V⟩ := prepareBoundary hy P
  obtain ⟨a,ha,ea⟩ := rimData V.P 0 (last d)
  obtain ⟨q,s,t,lifted⟩ := solveRequests E (terminalObject hh hy size) z Q a
    (fun t => (V.R t).row 0 (last d)) ea
    (fun i => requestAt hh hy size (hz i) (sh i) V a ha)
  obtain ⟨X,hX⟩ := commonSolution hy V q (matchesOfRim V.P ha q s t)
  have each (i : Fin k) : ∃ Y : Solution (Q i), Y.track.restrict (skip d) = X.track := by
    obtain ⟨Y,hY⟩ := lifted i
    exact ⟨Y,sameTrack hy (sh i) X Y (fun m s g u =>
      (hY m s g u).trans (hX m s g u).symm)⟩
  obtain ⟨Y,r⟩ := Classical.axiomOfChoice each
  exact ⟨X,Y,r⟩

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outputs

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing

theorem outputs_conditional : Expected.outputs.{u,v} := by
  intro F G E J N b h hh
  exact Outputs.ofTracks (Outputs.simultaneous hh)

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing

theorem _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«outputs» : _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«Expected».«outputs» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«outputs_conditional»
