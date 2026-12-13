import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotKan

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotKan
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.Kan SSet
variable {A B E S : SSet.{u}}

theorem boundary : Expected.boundary.{u} := by
  intro E S p
  unfold Trivial
  rw [rlp_monomorphisms]
  exact ⟨fun h _ _ _ ⟨n⟩ => h n, fun h n => h _ (modelCategoryQuillen.boundary_ι_mem_I n)⟩

theorem factorization : Expected.factorization.{u} := by
  change MorphismProperty.HasFunctorialFactorization
    modelCategoryQuillen.J.{u}.rlp.llp modelCategoryQuillen.J.rlp
  infer_instance

theorem replacement : Expected.replacement.{u} := by
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let T : SSet.{u} ⥤ Arrow SSet.{u} :=
    { obj := fun X => Arrow.mk (terminal.from X)
      map := fun f => Arrow.homMk f (𝟙 _) (by simp) }
  let η : 𝟭 _ ⟶ T ⋙ F.Z := { app := fun X => F.i.app (T.obj X)
                             naturality := fun _ _ f => F.i.naturality (T.map f) }
  refine ⟨_, η, fun X => ?_⟩
  have h : anodyneExtensions (η.app X) := F.hi _
  have k : (F.Z.obj (T.obj X)).KanComplex := by
    have hp : Fibration (F.p.app (T.obj X)) := (HomotopicalAlgebra.fibration_iff _).2 (F.hp _)
    apply (isFibrant_iff _).mpr
    have e : terminal.from (F.Z.obj (T.obj X)) = F.p.app (T.obj X) := terminal.hom_ext _ _
    rw [e]; exact hp
  refine ⟨h, k, ⟨_, k⟩, ⟨_, k⟩, η.app X, 𝟙 _, 𝟙 _, h,
    anodyneExtensions.of_isIso _, rfl, ?_, ?_⟩
  · rw [show mapπ₀ (𝟙 (F.Z.obj (T.obj X))) = id from funext mapπ₀_id_apply]
    exact Function.bijective_id
  · intro n x
    have e : onGroup (𝟙 _) (n+1) x = id := by
      funext a
      induction a using Quot.inductionOn with
      | _ b => exact congrArg (Quot.mk _) (Subtype.ext (Category.comp_id b.val))
    rw [e]
    exact Function.bijective_id

open MonoidalClosed in
theorem restriction : Expected.restriction.{u} := by
  intro A B E S i p hi hp q
  refine ⟨fibration_pullbackObjObjπ q, fun h => ?_⟩
  apply (boundary _).mp
  intro n
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i (SSet.boundary n).ι
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff t]
  rcases h with ha | ht
  · exact anodyneExtensions_pushoutObjObjι' t ha _ ((HomotopicalAlgebra.fibration_iff _).mp hp)
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk t.ι ≅ Arrow.mk t.flipTensor.ι from Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let q' := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (SSet.boundary n).ι p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ q',
    HasLiftingProperty.iff_of_arrow_iso_left
      (show Arrow.mk i ≅ Arrow.mk (Subcomplex.range i).ι from
        Arrow.isoMk (asIso (Subcomplex.toRange i)) (Iso.refl _)),
    ← internalHomAdjunction₂.hasLiftingProperty_iff (Subcomplex.unionProd.pushoutObjObj _ _),
    Subcomplex.unionProd.pushoutObjObj_ι]
  exact ht _ (show Mono (Subcomplex.ι ((SSet.boundary n).unionProd (Subcomplex.range i))) by infer_instance)

def endpoint (X : SSet.{u}) (i : Fin 2) : X ⟶ X ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))

lemma horn_val (i : Fin 2) {m : SimplexCategoryᵒᵖ} (z : (Λ[1,i] : SSet.{u}).obj m) :
    z.val = stdSimplex.const 1 i m := by
  apply stdSimplex.ext
  intro k
  change stdSimplex.asOrderHom z.val k = i
  by_contra h
  apply z.property
  rw [Set.eq_univ_iff_forall]
  intro j
  by_cases e : j = i
  · exact Or.inr e
  · exact Or.inl ⟨k, by omega⟩

def hornPoint (i : Fin 2) : Vertex (Λ[1,i] : SSet.{u}) :=
  ⟨stdSimplex.const 1 i _, by
    rw [mem_horn_iff, ne_eq, Set.eq_univ_iff_forall]
    intro h
    rcases h (1-i) with ⟨k,hk⟩ | hk
    · change i = 1-i at hk
      omega
    · change 1-i = i at hk
      omega⟩

/-- Lift a homotopy relative to a subcomplex, starting at either endpoint. -/
lemma prism {X : SSet.{u}} (D : X.Subcomplex) (p : E ⟶ S) [Fibration p]
    (i : Fin 2) (d : X ⟶ E) (a : (D : SSet) ⊗ Δ[1] ⟶ E) (b : X ⊗ Δ[1] ⟶ S)
    (hd : d ≫ p = endpoint X i ≫ b)
    (ha : a ≫ p = (D.ι ▷ _) ≫ b)
    (he : endpoint _ i ≫ a = D.ι ≫ d) :
    ∃ H : X ⊗ Δ[1] ⟶ E, endpoint _ i ≫ H = d ∧ (D.ι ▷ _) ≫ H = a ∧ H ≫ p = b := by
  let T := horn 1 i
  have eq (Y : SSet.{u}) : Y ◁ T.ι = fst _ _ ≫ endpoint Y i := by
    ext m z <;> first | rfl | exact horn_val i z.2
  let s := Subcomplex.unionProd.isPushout D T
  have w : (D.ι ▷ (T : SSet)) ≫ fst _ _ ≫ d = (D : SSet) ◁ T.ι ≫ a := by
    rw [eq, Category.assoc, he]
    rfl
  let u := s.desc _ _ w
  have sq : CommSq u (D.unionProd T).ι p b := by
    constructor
    apply s.hom_ext
    · dsimp [u, s]
      rw [← Category.assoc, IsPushout.inl_desc, Category.assoc, hd,
        ← Category.assoc (Subcomplex.unionProd.ι₁ _ _) _ b, Subcomplex.unionProd.ι₁_ι, eq,
        Category.assoc]
    · dsimp [u, s]
      rw [← Category.assoc, IsPushout.inr_desc, ha, Subcomplex.unionProd.ι₂_ι_assoc]
  have : HasLiftingProperty (D.unionProd T).ι p :=
    anodyneExtensions_unionProd_ι D T (anodyneExtensions.horn_ι i) _
      ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · let j : X ⟶ X ⊗ (T : SSet) := CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (hornPoint i))
    change (j ≫ Subcomplex.unionProd.ι₁ D T ≫ (D.unionProd T).ι) ≫ sq.lift = d
    rw [Category.assoc, Category.assoc, sq.fac_left]
    dsimp [u, s]
    rw [IsPushout.inl_desc]
    rfl
  · rw [← Subcomplex.unionProd.ι₂_ι D T, Category.assoc, sq.fac_left]
    exact s.inr_desc _ _ w

def shrink (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) where
  app m := ↾fun z => stdSimplex.objMk
    ⟨fun j => if stdSimplex.asOrderHom z.2 j = 0 then 0 else stdSimplex.asOrderHom z.1 j, by
      intro j k h
      have hx := (stdSimplex.asOrderHom z.1).monotone h
      have h₂ := (stdSimplex.asOrderHom z.2).monotone h
      dsimp only
      split_ifs with h₀ hk hj
      · exact le_rfl
      · exact Fin.zero_le _
      · exact False.elim (h₀ (le_antisymm (h₂.trans_eq hj) (Fin.zero_le _)))
      · exact hx⟩
  naturality := by intros; rfl

lemma shrink_zero (n : ℕ) : ι₀ ≫ shrink.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext m z
  apply stdSimplex.ext
  intro k
  rfl

lemma shrink_one (n : ℕ) : ι₁ ≫ shrink.{u} n = 𝟙 _ := by
  ext m z
  apply stdSimplex.ext
  intro k
  rfl

lemma transport (p : E ⟶ S) [Fibration p] (X : SSet.{u}) (i : Fin 2)
    (d : X ⟶ E) (b : X ⊗ Δ[1] ⟶ S) (hd : d ≫ p = endpoint X i ≫ b) :
    ∃ H : X ⊗ Δ[1] ⟶ E, endpoint _ i ≫ H = d ∧ H ≫ p = b := by
  obtain ⟨H,h,_,k⟩ := prism (⊥ : X.Subcomplex) p i d
    (fst _ _ ≫ Subcomplex.ι ⊥ ≫ d) b hd (by
      ext m x
      exact False.elim x.1.property) (by rfl)
  exact ⟨H,h,k⟩

lemma fiberTest (p : E ⟶ S) : Fibers p ↔
    ∀ (y : Vertex S) (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ E), a ≫ p = SSet.const y →
    ∃ d : Δ[n] ⟶ E, ∂Δ[n].ι ≫ d = a ∧ d ≫ p = SSet.const y := by
  constructor
  · intro h y n a e
    let f : (∂Δ[n] : SSet) ⟶ fiberProduct p (SSet.const (X := 𝟙_ SSet) y) :=
      { app := fun m => ↾fun x => ⟨(a.app m x, PUnit.unit), ConcreteCategory.congr_hom
          (NatTrans.congr_app e m) x⟩
        naturality := by
          intro m l g
          ext x
          apply Subtype.ext; apply Prod.ext; exact NatTrans.naturality_apply a g x; rfl }
    obtain ⟨d,hd⟩ := h y n f
    refine ⟨d ≫ first _ _, by rw [← Category.assoc, hd]; rfl, ?_⟩
    ext m x
    exact (d.app m x).property
  · intro h y n f
    obtain ⟨d,hd,k⟩ := h y n (f ≫ first _ _) (by ext m x; exact (f.app m x).property)
    refine ⟨{ app := fun m => ↾fun x => ⟨(d.app m x, PUnit.unit),
                ConcreteCategory.congr_hom (NatTrans.congr_app k m) x⟩
              naturality := by
                intro m l g
                ext x
                apply Subtype.ext; apply Prod.ext; exact NatTrans.naturality_apply d g x; rfl }, ?_⟩
    ext m x
    apply Subtype.ext; apply Prod.ext; swap; · rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hd m) x

/-- To solve a boundary problem, contract the base simplex to its first vertex,
transport the boundary there, fill in that fiber, and lift back relative to the boundary. -/
theorem fibers : Expected.fibers.{u} := by
  intro E S p hp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h n
    constructor
    intro a b sq
    obtain ⟨d,H,hd,h₀,h₁,k⟩ := h n a b sq.w
    obtain ⟨g,_,hg,hp'⟩ := prism (SSet.boundary n) p 0 d (fst _ _ ≫ a) H
      h₀.symm (by rw [Category.assoc, k]) (by change a = _; exact hd.symm)
    exact ⟨⟨ι₁ ≫ g, by rw [← ι₁_comp_assoc, hg, ι₁_fst_assoc], by rw [Category.assoc,hp',h₁]⟩⟩
  · intro h n a b e
    have := h n
    let sq : CommSq a ∂Δ[n].ι p b := ⟨e⟩
    exact ⟨sq.lift, fst _ _ ≫ b, sq.fac_left, by rw [sq.fac_right]; rfl,
      by rfl, by rw [e]; rfl⟩
  · intro h
    apply (fiberTest _).mpr
    intro y n a e
    have := h n
    let sq : CommSq a ∂Δ[n].ι p (SSet.const y) := ⟨by rw [e, comp_const]⟩
    exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩
  · intro h n
    constructor
    intro a b sq
    let D := SSet.boundary.{u} n
    let H := shrink n ≫ b
    have h₁ : ι₁ ≫ H = b := by unfold H; rw [← Category.assoc, shrink_one, Category.id_comp]
    obtain ⟨g,hg,k⟩ := transport p D 1 a ((D.ι ▷ _) ≫ H)
      (by change a ≫ p = ι₁ ≫ _; rw [ι₁_comp_assoc,h₁]; exact sq.w)
    have h₀ : ι₀ ≫ H = SSet.const (b.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
      unfold H; rw [← Category.assoc, shrink_zero, const_comp]
    obtain ⟨d,hd,e⟩ := (fiberTest _).mp h _ n (ι₀ ≫ g)
      (by rw [Category.assoc,k,ι₀_comp_assoc,h₀,comp_const])
    obtain ⟨f,_,hf,l⟩ := prism D p 0 d g H (e.trans h₀.symm) k hd.symm
    exact ⟨⟨ι₁ ≫ f, by rw [← ι₁_comp_assoc,hf]; exact hg, by rw [Category.assoc,l,h₁]⟩⟩

def SphereIso (p : E ⟶ S) :=
  Function.Bijective (mapπ₀ p) ∧ ∀ n (x : Vertex E), Function.Bijective (onGroup p (n+1) x)

lemma edgePath {x y : Vertex E} (e : Edge x y) :
    ∃ H : Δ[0] ⊗ Δ[1] ⟶ E, ι₀ ≫ H = SSet.const x ∧ ι₁ ≫ H = SSet.const y := by
  refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_⟩
  · rw [← Category.assoc,ι₀_snd,← stdSimplex.δ_one_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm,e.src_eq,yonedaEquiv_symm_zero]
  · rw [← Category.assoc,ι₁_snd,← stdSimplex.δ_zero_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm,e.tgt_eq,yonedaEquiv_symm_zero]

lemma pathEq {x y : Vertex E} (H : Δ[0] ⊗ Δ[1] ⟶ E)
    (h : ι₀ ≫ H = SSet.const x) (k : ι₁ ≫ H = SSet.const y) :
    π₀.mk x = π₀.mk y := by
  let f : Δ[1] ⟶ E := CartesianMonoidalCategory.lift
    (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H
  have a : E.δ 1 (SSet.yonedaEquiv f) = x := by
    rw [show E.δ 1 = E.map (SimplexCategory.δ 1).op from rfl, SSet.yonedaEquiv_naturality]
    rw [show stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ f = ι₀ ≫ H by
      change stdSimplex.δ 1 ≫ f = _; rw [stdSimplex.δ_one_eq_const]; unfold f; rw [← Category.assoc]; congr 1; ext m z; rfl]
    rw [h, yonedaEquiv_const]
  have b : E.δ 0 (SSet.yonedaEquiv f) = y := by
    rw [show E.δ 0 = E.map (SimplexCategory.δ 0).op from rfl, SSet.yonedaEquiv_naturality]
    rw [show stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ f = ι₁ ≫ H by
      change stdSimplex.δ 0 ≫ f = _; rw [stdSimplex.δ_zero_eq_const]; unfold f; rw [← Category.assoc]; congr 1; ext m z; rfl]
    rw [k, yonedaEquiv_const]
  exact π₀.sound ⟨_,a,b⟩

lemma emptyBoundary (a b : (∂Δ[0] : SSet) ⟶ E) : a = b := by
  ext

lemma zeroSimplex (a : Δ[0] ⟶ E) : a = SSet.const (SSet.yonedaEquiv a) := by
  rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

def pointClass (x y : Vertex E) : homotopyGroup 0 x :=
  Quot.mk _ ⟨SSet.const y, emptyBoundary _ _⟩

/-- In dimension zero the relative sphere quotient agrees with the edge quotient. -/
lemma point_eq (x y z : Vertex E) :
    pointClass x y = pointClass x z ↔ π₀.mk y = π₀.mk z := by
  rw [π₀.mk_eq_mk_iff]
  constructor
  · intro h
    apply Quot.eq.mp at h
    suffices ∀ a b : sphereRep 0 x, Relation.EqvGen relHomotopic a b →
        Relation.EqvGen π₀Rel (SSet.yonedaEquiv a.val) (SSet.yonedaEquiv b.val) by
      simpa only [yonedaEquiv_const] using this _ _ h
    intro a b r
    induction r with
    | rel a b h =>
      obtain ⟨H,h₀,h₁,_⟩ := h
      exact (π₀.mk_eq_mk_iff _ _).mp (pathEq H (h₀.trans (zeroSimplex _)) (h₁.trans (zeroSimplex _)))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨H,h₀,h₁⟩ := edgePath h.some
      exact Quot.sound ⟨H,h₀,h₁,by
        ext m z
        exact False.elim (z.1.property (fun j => ⟨0, Fin.ext (by omega)⟩))⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik

lemma point_surj (x : Vertex E) : Function.Surjective (pointClass x) := by
  intro a
  induction a using Quot.inductionOn with
  | _ b => exact ⟨_, congrArg (Quot.mk _) (Subtype.ext (zeroSimplex b.val).symm)⟩

lemma onPoint (p : E ⟶ S) (x y : Vertex E) :
    onGroup p 0 x (pointClass x y) = pointClass (p.app _ x) (p.app _ y) :=
  congrArg (Quot.mk _) (Subtype.ext (const_comp y p))

lemma SphereIso.all {p : E ⟶ S} (h : SphereIso p) (n : ℕ) (x : Vertex E) :
    Function.Bijective (onGroup p n x) := by
  cases n with
  | succ n => exact h.2 n x
  | zero =>
    constructor
    · intro a b e
      obtain ⟨y,rfl⟩ := point_surj x a
      obtain ⟨z,rfl⟩ := point_surj x b
      rw [onPoint,onPoint,point_eq] at e
      exact (point_eq _ _ _).mpr (h.1.1 e)
    · intro a
      obtain ⟨y,rfl⟩ := point_surj _ a
      obtain ⟨b,e⟩ := h.1.2 (π₀.mk y)
      obtain ⟨z,rfl⟩ := π₀.mk_surjective b
      exact ⟨pointClass x z, by rw [onPoint,point_eq]; exact e⟩

def side {m : SimplexCategoryᵒᵖ} (t : (∂Δ[1] : SSet.{u}).obj m) :=
  stdSimplex.asOrderHom t.val 0

lemma side_eq {m : SimplexCategoryᵒᵖ} (t : (∂Δ[1] : SSet.{u}).obj m)
    (j : Fin (m.unop.len+1)) : stdSimplex.asOrderHom t.val j = side t := by
  by_contra e
  apply t.property
  intro i
  by_cases h : i = side t
  · exact ⟨0,h.symm⟩
  · exact ⟨j,by omega⟩

def both (a b : A ⟶ B) : A ⊗ (∂Δ[1] : SSet) ⟶ B where
  app m := ↾fun z => if side z.2 = 0 then a.app m z.1 else b.app m z.1
  naturality := by
    intro m l f
    ext z
    have e : side ((∂Δ[1] : SSet).map f z.2) = side z.2 :=
      side_eq z.2 (f.unop.toOrderHom 0)
    change (if side ((∂Δ[1] : SSet).map f z.2) = 0 then a.app l (A.map f z.1)
      else b.app l (A.map f z.1)) = B.map f (if side z.2 = 0 then a.app m z.1 else b.app m z.1)
    rw [e]
    split <;> apply NatTrans.naturality_apply

def ins (A : SSet.{u}) (i : Fin 2) : A ⟶ A ⊗ (∂Δ[1] : SSet) :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const ⟨stdSimplex.const 1 i _,by
    intro h
    obtain ⟨j,hj⟩ := h (1-i)
    change i = 1-i at hj
    omega⟩)

lemma both_ext {a b : A ⊗ (∂Δ[1] : SSet) ⟶ B}
    (h : ins _ 0 ≫ a = ins _ 0 ≫ b) (k : ins _ 1 ≫ a = ins _ 1 ≫ b) : a = b := by
  ext m z
  have e : (ins A (side z.2)).app m z.1 = z := by
    apply Prod.ext
    · rfl
    apply Subtype.ext
    apply stdSimplex.ext
    exact fun j => (side_eq z.2 j).symm
  have w : ins _ (side z.2) ≫ a = ins _ (side z.2) ≫ b := by
    rcases show side z.2 = 0 ∨ side z.2 = 1 by exact (show ∀ j : Fin 2, j = 0 ∨ j = 1 from by decide) _ with r|r
    · rw [r,h]
    · rw [r,k]
  have v := ConcreteCategory.congr_hom (NatTrans.congr_app w m) z.1
  simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,e] at v
  exact v

lemma relativePath (i : A ⟶ B) (p : E ⟶ S)
    (t : (curriedTensor SSet).PushoutObjObj i ∂Δ[1].ι) [HasLiftingProperty t.ι p]
    (a b : B ⟶ E) (c : A ⟶ E) (H : B ⊗ Δ[1] ⟶ S)
    (ha : i ≫ a = c) (hb : i ≫ b = c)
    (h₀ : ι₀ ≫ H = a ≫ p) (h₁ : ι₁ ≫ H = b ≫ p)
    (hc : (i ▷ _) ≫ H = fst _ _ ≫ c ≫ p) :
    ∃ K : B ⊗ Δ[1] ⟶ E, ι₀ ≫ K = a ∧ ι₁ ≫ K = b ∧
      (i ▷ _) ≫ K = fst _ _ ≫ c ∧ K ≫ p = H := by
  have w : (i ▷ (∂Δ[1] : SSet)) ≫ both a b = A ◁ ∂Δ[1].ι ≫ fst _ _ ≫ c := by
    apply both_ext
    · change i ≫ a = c
      exact ha
    · change i ≫ b = c
      exact hb
  let u := t.isPushout.desc _ _ w
  have sq : CommSq u t.ι p H := by
    constructor
    apply t.isPushout.hom_ext
    · unfold u
      rw [← Category.assoc,IsPushout.inl_desc,← Category.assoc t.inl,t.inl_ι]
      apply both_ext
      · exact h₀.symm
      · exact h₁.symm
    · unfold u
      rw [← Category.assoc,IsPushout.inr_desc,← Category.assoc t.inr,t.inr_ι]
      exact (Category.assoc _ _ _).trans hc.symm
  have l : B ◁ ∂Δ[1].ι ≫ sq.lift = both a b := by
    change (curriedTensor SSet |>.obj B).map _ ≫ _ = _
    rw [← t.inl_ι, Category.assoc,sq.fac_left]
    exact t.isPushout.inl_desc _ _ w
  refine ⟨sq.lift, congrArg (ins B 0 ≫ ·) l, congrArg (ins B 1 ≫ ·) l, ?_,sq.fac_right⟩
  change ((curriedTensor SSet).map i).app _ ≫ _ = _
  rw [← t.inr_ι, Category.assoc,sq.fac_left]
  exact t.isPushout.inr_desc _ _ w

lemma deform [A.KanComplex] [B.KanComplex] (i : A ⟶ B) (hi : anodyneExtensions i) :
    ∃ (r : B ⟶ A) (H : B ⊗ Δ[1] ⟶ B), i ≫ r = 𝟙 _ ∧ ι₀ ≫ H = 𝟙 _ ∧
      ι₁ ≫ H = r ≫ i ∧ (i ▷ _) ≫ H = fst _ _ ≫ i := by
  have : HasLiftingProperty i (terminal.from A) :=
    hi _ ((HomotopicalAlgebra.fibration_iff _).mp (inferInstanceAs A.KanComplex))
  let s : CommSq (𝟙 A) i (terminal.from A) (terminal.from B) := ⟨by simp⟩
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i ∂Δ[1].ι
  have : HasLiftingProperty t.ι (terminal.from B) :=
    anodyneExtensions_pushoutObjObjι' t hi _
      ((HomotopicalAlgebra.fibration_iff _).mp (inferInstanceAs B.KanComplex))
  obtain ⟨H,h,k,e,_⟩ := relativePath i (terminal.from B) t (𝟙 _) (s.lift ≫ i) i
    (terminal.from _) (by simp) (by rw [← Category.assoc,s.fac_left,Category.id_comp])
    (by simp) (by simp) (by simp)
  exact ⟨_,H,s.fac_left,h,k,e⟩

lemma groupComp (f : A ⟶ B) (g : B ⟶ E) (n : ℕ) (x : Vertex A) :
    onGroup (f ≫ g) n x = onGroup g n (f.app _ x) ∘ onGroup f n x := by
  funext a
  induction a using Quot.inductionOn with
  | _ a => exact congrArg (Quot.mk _) (Subtype.ext (Category.assoc a.val f g))

lemma groupId (n : ℕ) (x : Vertex A) : onGroup (𝟙 _) n x = id := by
  funext a
  induction a using Quot.inductionOn with
  | _ a => exact congrArg (Quot.mk _) (Subtype.ext (Category.comp_id a.val))

lemma compZero (f : A ⟶ B) (g : B ⟶ E) : mapπ₀ (f ≫ g) = mapπ₀ g ∘ mapπ₀ f :=
  funext (mapπ₀_comp_apply f g)

/-- A deformation retraction relative to the image preserves all pointed sphere classes. -/
lemma splitIso (i : A ⟶ B) (r : B ⟶ A) (H : B ⊗ Δ[1] ⟶ B) (hi : i ≫ r = 𝟙 _)
    (h₀ : ι₀ ≫ H = 𝟙 _) (h₁ : ι₁ ≫ H = r ≫ i) (he : (i ▷ _) ≫ H = fst _ _ ≫ i) :
    SphereIso i := by
  have h : Function.Bijective (mapπ₀ (i ≫ r)) := by
    rw [hi, show mapπ₀ (𝟙 A) = id from funext mapπ₀_id_apply]
    exact Function.bijective_id
  rw [compZero] at h
  refine ⟨⟨Function.Injective.of_comp h.1, ?_⟩, ?_⟩
  · intro a
    obtain ⟨x,rfl⟩ := π₀.mk_surjective a
    refine ⟨π₀.mk (r.app _ x), Eq.symm (pathEq ((SSet.const x ▷ _) ≫ H) ?_ ?_)⟩
    · rw [ι₀_comp_assoc,h₀,Category.comp_id]
    · rw [ι₁_comp_assoc,h₁,const_comp]; rfl
  · intro n x
    have k : Function.Bijective (onGroup (i ≫ r) (n+1) x) := by
      rw [hi,groupId]; exact Function.bijective_id
    rw [groupComp] at k
    refine ⟨Function.Injective.of_comp k.1, ?_⟩
    intro a
    induction a using Quot.inductionOn with
    | _ a =>
      let b : sphereRep (n+1) x := ⟨a.val ≫ r, by
        rw [← Category.assoc,a.property,← const_comp x i,Category.assoc,hi,Category.comp_id]⟩
      refine ⟨Quot.mk _ b, Eq.symm (Quot.sound ⟨(a.val ▷ _) ≫ H, ?_, ?_, ?_⟩)⟩
      · rw [ι₀_comp_assoc,h₀,Category.comp_id]
      · rw [ι₁_comp_assoc,h₁,← Category.assoc]; rfl
      · rw [← Category.assoc,← comp_whiskerRight,a.property,← const_comp x i,
          comp_whiskerRight,Category.assoc,he]
        rw [← Category.assoc]
        change ((fst _ _ ≫ SSet.const x) ≫ i) = _
        rw [comp_const,const_comp]

lemma anodyneIso [A.KanComplex] [B.KanComplex] (i : A ⟶ B) (hi : anodyneExtensions i) :
    SphereIso i := by
  obtain ⟨r,H,e,h,k,l⟩ := deform i hi
  exact splitIso i r H e h k l

lemma trivialFib (p : E ⟶ S) (ht : Trivial p) : Fibration p := by
  rw [modelCategoryQuillen.fibration_iff]
  exact fun _ _ i hi => ht _ (modelCategoryQuillen.J_le_monomorphisms i hi)

open MonoidalClosed in
lemma sectionIso (p : E ⟶ S) (ht : Trivial p) (s : S ⟶ E) (hs : s ≫ p = 𝟙 _) :
    SphereIso s := by
  have : Mono s := mono_of_mono_fac hs
  have : Fibration p := trivialFib p ht
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) s ∂Δ[1].ι
  let q := Functor.PullbackObjObj.ofHasPullback internalHom s p
  have : HasLiftingProperty t.ι p := by
    rw [internalHomAdjunction₂.hasLiftingProperty_iff _ q]
    exact (boundary _).mpr ((restriction s p q).2 (.inr ht)) 1
  obtain ⟨H,h,k,e,_⟩ := relativePath s p t (𝟙 _) (p ≫ s) s (fst _ _ ≫ p)
    (by simp) (by rw [← Category.assoc,hs,Category.id_comp])
    (by simp) (by simp [hs]) (by rfl)
  exact splitIso s p H hs h k e

lemma SphereIso.comp {i : A ⟶ B} {p : B ⟶ S} (hi : SphereIso i) (hp : SphereIso p) :
    SphereIso (i ≫ p) := by
  constructor
  · rw [compZero]; exact hp.1.comp hi.1
  · intro n x; rw [groupComp]; exact (hp.2 _ _).comp (hi.2 _ _)

lemma trivialIso (p : E ⟶ S) (ht : Trivial p) : SphereIso p := by
  have aux : ∀ s : S ⟶ E, s ≫ p = 𝟙 _ → SphereIso (s ≫ p) := by
    intro s h
    rw [h]
    exact ⟨by rw [show mapπ₀ (𝟙 S) = id from funext mapπ₀_id_apply]; exact Function.bijective_id,
      fun n x => by rw [groupId]; exact Function.bijective_id⟩
  constructor
  · have : HasLiftingProperty (initial.to S) p :=
      ht _ (MorphismProperty.monomorphisms.infer_property _)
    let q : CommSq (initial.to E) (initial.to S) p (𝟙 S) := ⟨by simp⟩
    have h := (aux _ q.fac_right).1
    rw [compZero] at h
    exact (Function.Bijective.of_comp_iff _ (sectionIso p ht _ q.fac_right).1).mp h
  · intro n x
    let j : Δ[0] ⟶ S := SSet.const (p.app _ x)
    have : Mono j := by
      constructor
      intro Z f g _
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have : HasLiftingProperty j p := ht _ (show Mono j from inferInstance)
    let q : CommSq (SSet.const x) j p (𝟙 S) := ⟨by rw [const_comp,Category.comp_id]⟩
    have h := (aux _ q.fac_right).2 n (p.app _ x)
    rw [groupComp] at h
    have e := (Function.Bijective.of_comp_iff _ ((sectionIso p ht _ q.fac_right).2 n _)).mp h
    have w : q.lift.app _ (p.app _ x) = x := by
      have k := q.fac_left
      unfold j at k
      rw [const_comp] at k
      simpa only [yonedaEquiv_const] using congrArg SSet.yonedaEquiv k
    rw [← w]; exact e

lemma weakIso [A.KanComplex] [B.KanComplex] (i : A ⟶ B) :
    Mot.WeakEquivalence i ↔ SphereIso i := by
  constructor
  · rintro ⟨X,Y,j,k,p,hj,hk,e,h,g⟩
    have : X.val.KanComplex := X.property
    have : Y.val.KanComplex := Y.property
    have w := (anodyneIso _ hj).comp (show SphereIso p from ⟨h,g⟩)
    rw [e] at w
    have l := anodyneIso _ hk
    constructor
    · have t := w.1
      rwa [compZero,Function.Bijective.of_comp_iff' l.1] at t
    · intro n x
      have t := w.2 n x
      rwa [groupComp,Function.Bijective.of_comp_iff' (l.2 _ _)] at t
  · exact fun h => ⟨⟨A,inferInstance⟩,⟨B,inferInstance⟩,𝟙 _,𝟙 _,i,
      anodyneExtensions.of_isIso _,anodyneExtensions.of_isIso _,by simp,h.1,h.2⟩

variable {n : ℕ}

def Good (p : E ⟶ S) (a : (∂Δ[n] : SSet) ⟶ E) : Prop :=
  ∀ b : Δ[n] ⟶ S, a ≫ p = ∂Δ[n].ι ≫ b →
    ∃ d : Δ[n] ⟶ E, ∂Δ[n].ι ≫ d = a ∧ d ≫ p = b

/-- Solvability for every bottom simplex is invariant under moving the top map. -/
lemma goodMove [S.KanComplex] (p : E ⟶ S) [Fibration p]
    (H : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ E) (i j : Fin 2)
    (h : Good p (endpoint _ i ≫ H)) : Good p (endpoint _ j ≫ H) := by
  intro b e
  obtain ⟨K,k,l,_⟩ := prism (SSet.boundary n) (terminal.from S) j b (H ≫ p)
    (terminal.from _) (by simp) (by simp) (by rwa [← Category.assoc])
  obtain ⟨d,hd,hp⟩ := h (endpoint _ i ≫ K) (by
    rw [Category.assoc,← l,← Category.assoc]
    rfl)
  obtain ⟨L,_,m,r⟩ := prism (SSet.boundary n) p i d H K hp l.symm hd.symm
  exact ⟨endpoint _ j ≫ L, by rw [← Category.assoc]; change
      (endpoint _ j ≫ (∂Δ[n].ι ▷ _)) ≫ L = _; rw [Category.assoc,m],
    by rw [Category.assoc,r,k]⟩

lemma goodPath [S.KanComplex] (p : E ⟶ S) [Fibration p]
    {a b : (∂Δ[n] : SSet) ⟶ E} (H : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ E)
    (h₀ : ι₀ ≫ H = a) (h₁ : ι₁ ≫ H = b) : Good p a ↔ Good p b := by
  rw [← h₀,← h₁]
  exact ⟨goodMove p H 0 1,goodMove p H 1 0⟩

lemma liftAlong (p : E ⟶ S) [Fibration p] (x : Vertex E)
    {a b : sphereRep n (p.app _ x)} (r : relHomotopic a b) :
    (∃ d : sphereRep n x, onRep p d = a) ↔ ∃ d : sphereRep n x, onRep p d = b := by
  obtain ⟨H,h,k,e⟩ := r
  have aux (i j : Fin 2) (d : sphereRep n x) (hd : d.val ≫ p = endpoint _ i ≫ H) :
      ∃ f : sphereRep n x, f.val ≫ p = endpoint _ j ≫ H := by
    obtain ⟨K,_,l,m⟩ := prism (SSet.boundary n) p i d.val (SSet.const x) H hd
      (by rw [const_comp,e]) (by rw [comp_const,d.property])
    refine ⟨⟨endpoint _ j ≫ K, ?_⟩, (Category.assoc _ _ _).trans (by rw [m])⟩
    rw [← Category.assoc]
    change (endpoint _ j ≫ (∂Δ[n].ι ▷ _)) ≫ K = _
    rw [Category.assoc,l,comp_const]
  constructor
  · rintro ⟨d,rfl⟩
    obtain ⟨f,hf⟩ := aux 0 1 d h.symm
    exact ⟨f,Subtype.ext (hf.trans k)⟩
  · rintro ⟨d,rfl⟩
    obtain ⟨f,hf⟩ := aux 1 0 d k.symm
    exact ⟨f,Subtype.ext (hf.trans h)⟩

lemma goodConst (p : E ⟶ S) [Fibration p] (x : Vertex E)
    (h : Function.Surjective (onGroup p n x)) : Good (n := n) p (SSet.const x) := by
  intro b e
  let t : sphereRep n (p.app _ x) := ⟨b, by rw [← e,const_comp]⟩
  obtain ⟨z,hz⟩ := h (Quot.mk _ t)
  obtain ⟨d,rfl⟩ := Quot.mk_surjective z
  have aux : ∀ a b : sphereRep n (p.app _ x), Relation.EqvGen relHomotopic a b →
      ((∃ f : sphereRep n x, onRep p f = a) ↔ ∃ f : sphereRep n x, onRep p f = b) := by
    intro a b r
    induction r with
    | rel a b h => exact liftAlong p x h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  obtain ⟨f,hf⟩ := (aux (onRep p d) t (Quot.eq.mp hz)).mp ⟨d,rfl⟩
  exact ⟨f.val,f.property,congrArg Subtype.val hf⟩

lemma vertexLift (p : E ⟶ S) [Fibration p] (h : Function.Surjective (mapπ₀ p))
    (y : Vertex S) : ∃ x, p.app _ x = y := by
  obtain ⟨a,ha⟩ := h (π₀.mk y)
  obtain ⟨x,rfl⟩ := π₀.mk_surjective a
  have aux : ∀ a b : Vertex S, Relation.EqvGen π₀Rel a b →
      ((∃ z, p.app _ z = a) ↔ ∃ z, p.app _ z = b) := by
    intro a b r
    induction r with
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
    | rel a b e =>
      obtain ⟨H,l,k⟩ := edgePath e.some
      have tr (i j : Fin 2) (z : Vertex E) (w : SSet.const (p.app _ z) = endpoint _ i ≫ H) :
          ∃ d : Δ[0] ⟶ E, d ≫ p = endpoint _ j ≫ H := by
        obtain ⟨K,_,m⟩ := transport p _ i (SSet.const z) H (by rw [const_comp,w])
        exact ⟨endpoint _ j ≫ K,by rw [Category.assoc,m]⟩
      constructor
      · rintro ⟨z,rfl⟩
        obtain ⟨d,hd⟩ := tr 0 1 z l.symm
        exact ⟨SSet.yonedaEquiv d,by rw [← SSet.yonedaEquiv_comp,hd.trans k,yonedaEquiv_const]⟩
      · rintro ⟨z,rfl⟩
        obtain ⟨d,hd⟩ := tr 1 0 z k.symm
        exact ⟨SSet.yonedaEquiv d,by rw [← SSet.yonedaEquiv_comp,hd.trans l,yonedaEquiv_const]⟩
  exact (aux _ _ ((π₀.mk_eq_mk_iff _ _).mp ha)).mp ⟨x,rfl⟩

abbrev hornZero (n : ℕ) := horn.{u} (n+1) 0
abbrev faceZero (n : ℕ) := stdSimplex.face.{u} (n := n+1) {0}ᶜ

lemma cover (n : ℕ) :
    Subcomplex.BicartSq (hornZero.{u} n ⊓ faceZero n) (hornZero n)
      (faceZero n) (SSet.boundary (n+1)) where
  inf_eq := rfl
  sup_eq := by
    unfold hornZero faceZero
    rw [horn_eq_iSup,boundary_eq_iSup]
    apply le_antisymm
    · exact sup_le (iSup_le fun j => le_iSup (fun i : Fin (n+2) => stdSimplex.face {i}ᶜ) j.val) (le_iSup (fun i : Fin (n+2) => stdSimplex.face {i}ᶜ) 0)
    · apply iSup_le
      intro j
      by_cases h : j = 0
      · subst j; exact le_sup_right
      · exact le_sup_of_le_left (le_iSup (fun i : ({0}ᶜ : Set (Fin (n+2))) => stdSimplex.face {i.val}ᶜ) (⟨j,h⟩ : ({0}ᶜ : Set (Fin (n+2)))))

abbrev inc (n : ℕ) := Subcomplex.homOfLE (cover.{u} n).le₂₄
abbrev front (n : ℕ) := SSet.boundary.ι.{u} (0 : Fin (n+2))

lemma front_mem {m : SimplexCategoryᵒᵖ} (z : (Δ[n] : SSet.{u}).obj m) :
    (stdSimplex.δ (0 : Fin (n+2))).app m z ∈ (hornZero n).obj m ↔
      z ∈ (SSet.boundary n).obj m := by
  change Set.range (fun k => (0 : Fin (n+2)).succAbove (stdSimplex.asOrderHom z k)) ∪
    {0} ≠ Set.univ ↔ ¬ Function.Surjective (stdSimplex.asOrderHom z)
  simp only [Fin.succAbove_zero]
  apply not_congr
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro h j
    rcases h j.succ with ⟨k,hk⟩|hk
    · exact ⟨k,Fin.succ_injective _ hk⟩
    · exact False.elim (Fin.succ_ne_zero _ hk)
  · intro h j
    cases j using Fin.cases with
    | zero => exact Or.inr rfl
    | succ j =>
      obtain ⟨k,hk⟩ := h j
      exact Or.inl ⟨k,congrArg Fin.succ hk⟩

def rim (n : ℕ) : (∂Δ[n] : SSet.{u}) ⟶ hornZero n :=
  Subcomplex.lift (∂Δ[n].ι ≫ stdSimplex.δ 0) (by
    intro m _ h
    obtain ⟨z,rfl⟩ := h
    exact (front_mem z.val).mpr z.property)

lemma onHorn {m : SimplexCategoryᵒᵖ} (z : (hornZero n : SSet.{u}).obj m)
    (t : (Δ[1] : SSet.{u}).obj m) :
    (shrink (n+1)).app m (z.val,t) ∈ (hornZero n).obj m := by
  intro h
  apply z.property
  rw [Set.eq_univ_iff_forall] at h ⊢
  intro j
  rcases h j with ⟨k,hk⟩|hk
  · change (if stdSimplex.asOrderHom t k = 0 then 0 else stdSimplex.asOrderHom z.val k) = j at hk
    split at hk
    · exact Or.inr hk.symm
    · exact Or.inl ⟨k,hk⟩
  · exact Or.inr hk

def contractHorn (n : ℕ) : (hornZero n : SSet.{u}) ⊗ Δ[1] ⟶ hornZero n :=
  Subcomplex.lift (((hornZero n).ι ▷ _) ≫ shrink (n+1)) (by
    intro m _ h
    obtain ⟨z,rfl⟩ := h
    exact onHorn z.1 z.2)

def origin (n : ℕ) : Vertex (hornZero n : SSet.{u}) :=
  ⟨stdSimplex.obj₀Equiv.symm 0,by
    intro h
    rw [Set.eq_univ_iff_forall] at h
    rcases h 1 with ⟨k,hk⟩|hk
    · exact zero_ne_one hk
    · exact one_ne_zero hk⟩

lemma contractZero (n : ℕ) : ι₀ ≫ contractHorn.{u} n = SSet.const (origin n) := by
  rw [← cancel_mono (hornZero n).ι,Category.assoc,show contractHorn n ≫ (hornZero n).ι = ((hornZero n).ι ▷ _) ≫ shrink (n+1) from rfl,
    ι₀_comp_assoc,shrink_zero,comp_const,const_comp]
  rfl

lemma contractOne (n : ℕ) : ι₁ ≫ contractHorn.{u} n = 𝟙 _ := by
  rw [← cancel_mono (hornZero n).ι,Category.assoc,show contractHorn n ≫ (hornZero n).ι = ((hornZero n).ι ▷ _) ≫ shrink (n+1) from rfl,
    ι₁_comp_assoc,shrink_one,Category.comp_id,Category.id_comp]

lemma extendHomotopy [E.KanComplex] (j : A ⟶ B) [Mono j] (a : B ⟶ E)
    (H : A ⊗ Δ[1] ⟶ E) (h : ι₁ ≫ H = j ≫ a) :
    ∃ K : B ⊗ Δ[1] ⟶ E, ι₁ ≫ K = a ∧ (j ▷ _) ≫ K = H := by
  let e := asIso (Subcomplex.toRange j)
  obtain ⟨K,hK,k,_⟩ := prism (Subcomplex.range j) (terminal.from E) 1 a
    ((e.inv ▷ _) ≫ H) (terminal.from _) (by simp) (by simp) (by
      change ι₁ ≫ _ = _
      rw [ι₁_comp_assoc,h,← Category.assoc]
      congr 1
      rw [← cancel_epi e.hom,e.hom_inv_id_assoc]
      rfl)
  refine ⟨K,hK,?_⟩
  change ((e.hom ≫ (Subcomplex.range j).ι) ▷ _) ≫ K = _
  rw [comp_whiskerRight,Category.assoc,k,← Category.assoc,← comp_whiskerRight,
    e.hom_inv_id,id_whiskerRight,Category.id_comp]

/-- Contract the zeroth horn inside itself and extend that homotopy over the boundary. -/
lemma normalize [E.KanComplex] (a : (∂Δ[n+1] : SSet) ⟶ E) :
    ∃ (H : (∂Δ[n+1] : SSet) ⊗ Δ[1] ⟶ E) (x : Vertex E),
      ι₁ ≫ H = a ∧ inc n ≫ ι₀ ≫ H = SSet.const x := by
  have : Mono (inc n) := by unfold inc; infer_instance
  obtain ⟨H,k,l⟩ := extendHomotopy (inc n) a (contractHorn n ≫ inc n ≫ a)
    (by rw [← Category.assoc,contractOne,Category.id_comp])
  refine ⟨H,(inc n ≫ a).app _ (origin n),k,?_⟩
  rw [← ι₀_comp_assoc,l,← Category.assoc,contractZero,const_comp]

abbrev faceIso (n : ℕ) := stdSimplex.faceSingletonComplIso.{u} (0 : Fin (n+2))

abbrev overlap (n : ℕ) := Subcomplex.homOfLE (cover.{u} n).le₁₃ ≫ (faceIso n).inv

lemma overlapRange (n : ℕ) : Subcomplex.range (overlap.{u} n) ≤ SSet.boundary n := by
  intro m z hz
  obtain ⟨t,rfl⟩ := hz
  apply (front_mem _).mp
  have e : overlap n ≫ stdSimplex.δ 0 = (hornZero n ⊓ faceZero n).ι := by
    unfold overlap
    rw [← stdSimplex.faceSingletonComplIso_hom_ι,Category.assoc]
    change _ ≫ (faceIso n).inv ≫ (faceIso n).hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc]
    rfl
  change ((overlap n ≫ stdSimplex.δ 0).app m t) ∈ _
  rw [e]
  exact t.property.1

lemma pastePath {x : Vertex E} {a b : (∂Δ[n+1] : SSet) ⟶ E}
    (ha : inc n ≫ a = SSet.const x) (hb : inc n ≫ b = SSet.const x)
    (H : Δ[n] ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ H = front n ≫ a) (h₁ : ι₁ ≫ H = front n ≫ b)
    (h : (∂Δ[n].ι ▷ _) ≫ H = SSet.const x) :
    ∃ K : (∂Δ[n+1] : SSet) ⊗ Δ[1] ⟶ E, ι₀ ≫ K = a ∧ ι₁ ≫ K = b := by
  let s := Subcomplex.BicartSq.isPushout (cover.{u} n)
  let t := s.map (tensorRight Δ[1])
  let l := Subcomplex.lift _ (overlapRange.{u} n)
  have w : (Subcomplex.homOfLE (cover n).le₁₂ ▷ Δ[1]) ≫ SSet.const x =
      (Subcomplex.homOfLE (cover n).le₁₃ ▷ Δ[1]) ≫ ((faceIso n).inv ▷ _) ≫ H := by
    rw [comp_const,← Category.assoc,← comp_whiskerRight]
    change _ = ((l ≫ ∂Δ[n].ι) ▷ _) ≫ H
    rw [comp_whiskerRight,Category.assoc,h,comp_const]
  let K := t.desc _ _ w
  have e : (inc n ▷ _) ≫ K = SSet.const x := t.inl_desc _ _ w
  have f : (Subcomplex.homOfLE (cover n).le₃₄ ▷ _) ≫ K = ((faceIso n).inv ▷ _) ≫ H :=
    t.inr_desc _ _ w
  have g : (faceIso n).inv ≫ front n = Subcomplex.homOfLE (cover n).le₃₄ :=
    SSet.boundary.faceSingletonComplIso_inv_ι _
  refine ⟨K,?_,?_⟩
  · apply s.hom_ext
    · rw [← ι₀_comp_assoc,e,comp_const]; exact ha.symm
    · rw [← ι₀_comp_assoc,f,ι₀_comp_assoc,h₀,← Category.assoc,g]
  · apply s.hom_ext
    · rw [← ι₁_comp_assoc,e,comp_const]; exact hb.symm
    · rw [← ι₁_comp_assoc,f,ι₁_comp_assoc,h₁,← Category.assoc,g]

lemma pasteSphere {x : Vertex A} (d : sphereRep n x) :
    ∃ a : (∂Δ[n+1] : SSet) ⟶ A, inc n ≫ a = SSet.const x ∧ front n ≫ a = d.val := by
  let s := Subcomplex.BicartSq.isPushout (cover.{u} n)
  let l := Subcomplex.lift _ (overlapRange.{u} n)
  have w : Subcomplex.homOfLE (cover n).le₁₂ ≫ SSet.const x =
      Subcomplex.homOfLE (cover n).le₁₃ ≫ (faceIso n).inv ≫ d.val := by
    rw [comp_const,← Category.assoc]
    change _ = (l ≫ ∂Δ[n].ι) ≫ d.val
    rw [Category.assoc,d.property,comp_const]
  refine ⟨s.desc _ _ w,s.inl_desc _ _ w,?_⟩
  rw [← cancel_epi (faceIso n).inv,← Category.assoc,
    show (faceIso n).inv ≫ front n = Subcomplex.homOfLE (cover n).le₃₄ from
      SSet.boundary.faceSingletonComplIso_inv_ι _]
  exact s.inr_desc _ _ w

def nullSphere (n : ℕ) (x : Vertex A) : sphereRep n x :=
  ⟨SSet.const x,comp_const _ _⟩

/-- Transport solvability along a zigzag of homotopies of the remaining face,
keeping the horn constant. -/
lemma pastedGood [S.KanComplex] (i : A ⟶ E) (p : E ⟶ S) [Fibration p]
    {x : Vertex A} (a : (∂Δ[n+1] : SSet) ⟶ A) (ha : inc n ≫ a = SSet.const x)
    (d : sphereRep n x) (hd : front n ≫ a = d.val)
    (h : Quot.mk relHomotopic d = Quot.mk _ (nullSphere n x))
    (hc : Good (n := n+1) p (SSet.const (i.app _ x))) : Good p (a ≫ i) := by
  let P : sphereRep n x → Prop := fun f =>
    ∀ b : (∂Δ[n+1] : SSet) ⟶ A, inc n ≫ b = SSet.const x → front n ≫ b = f.val → Good p (b ≫ i)
  have aux : ∀ d e : sphereRep n x, Relation.EqvGen relHomotopic d e → (P d ↔ P e) := by
    intro f g r
    induction r with
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
    | rel f g r =>
      obtain ⟨H,h₀,h₁,k⟩ := r
      constructor
      · intro hf b hb eb
        obtain ⟨c,hc,ec⟩ := pasteSphere f
        obtain ⟨K,l,m⟩ := pastePath hc hb H (h₀.trans ec.symm) (h₁.trans eb.symm) k
        exact (goodPath p (K ≫ i) (by rw [← Category.assoc,l])
          (by rw [← Category.assoc,m])).mp (hf c hc ec)
      · intro hg b hb eb
        obtain ⟨c,hc,ec⟩ := pasteSphere g
        obtain ⟨K,l,m⟩ := pastePath hb hc H (h₀.trans eb.symm) (h₁.trans ec.symm) k
        exact (goodPath p (K ≫ i) (by rw [← Category.assoc,l])
          (by rw [← Category.assoc,m])).mpr (hg c hc ec)
  have hn : P (nullSphere n x) := by
    intro b hb eb
    have e : b = SSet.const x := by
      apply (Subcomplex.BicartSq.isPushout (cover n)).hom_ext
      · rw [comp_const]; exact hb
      · rw [← show (faceIso n).inv ≫ front n = Subcomplex.homOfLE (cover n).le₃₄ from
          SSet.boundary.faceSingletonComplIso_inv_ι _,Category.assoc,eb]
        change _ ≫ SSet.const x = _
        rw [comp_const,comp_const]
    rw [e,const_comp]; exact hc
  exact ((aux _ _ (Quot.eq.mp h)).mpr hn) a ha hd

lemma zeroClass {x : Vertex S} (b : Δ[n+1] ⟶ S) (h : (hornZero n).ι ≫ b = SSet.const x)
    (d : sphereRep n x) (hd : d.val = stdSimplex.δ 0 ≫ b) :
    Quot.mk relHomotopic d = Quot.mk _ (nullSphere n x) := by
  symm
  apply Quot.sound
  refine ⟨(stdSimplex.δ 0 ▷ _) ≫ shrink (n+1) ≫ b,?_,?_,?_⟩
  · rw [ι₀_comp_assoc,← Category.assoc (ι₀ : Δ[n+1] ⟶ _) _ b,shrink_zero,← Category.assoc,comp_const]
    change (SSet.const (origin n) ≫ (hornZero n).ι) ≫ b = _
    rw [Category.assoc,h,comp_const]
    rfl
  · rw [ι₁_comp_assoc,← Category.assoc (ι₁ : Δ[n+1] ⟶ _) _ b,shrink_one,Category.id_comp,hd]
  · change (rim n ▷ _) ≫ contractHorn n ≫ (hornZero n).ι ≫ b = _
    rw [h,comp_const,comp_const]

/-- The bottom simplex kills the class of the remaining face. Injectivity kills it
upstairs too. Surjectivity in the next dimension solves the constant boundary problem. -/
lemma normalizedGood [S.KanComplex] (i : A ⟶ E) (p : E ⟶ S) [Fibration p]
    (hi : SphereIso i) (h : SphereIso (i ≫ p))
    {x : Vertex A} (a : (∂Δ[n+1] : SSet) ⟶ A) (ha : inc n ≫ a = SSet.const x) :
    Good p (a ≫ i) := by
  intro b e
  let d : sphereRep n x := ⟨front n ≫ a, by
    rw [← Category.assoc]
    change (rim n ≫ inc n) ≫ a = _
    rw [Category.assoc,ha,comp_const]⟩
  have null : Quot.mk relHomotopic d = Quot.mk _ (nullSphere n x) := by
    apply (h.all n x).1
    have w : (hornZero n).ι ≫ b = SSet.const ((i ≫ p).app _ x) := by
      change (inc n ≫ ∂Δ[n+1].ι) ≫ b = _
      rw [Category.assoc,← e,Category.assoc a,← Category.assoc,ha,const_comp]
    have l := zeroClass b w (onRep (i ≫ p) d) (by
      change (front n ≫ a) ≫ i ≫ p = _
      rw [Category.assoc,← Category.assoc a,e,← Category.assoc]
      rfl)
    exact l.trans (congrArg (Quot.mk _) (show nullSphere n ((i ≫ p).app _ x) =
      onRep (i ≫ p) (nullSphere n x) from Subtype.ext (const_comp x (i ≫ p)).symm))
  have k := h.all (n+1) x
  rw [groupComp] at k
  exact pastedGood i p a ha d rfl null
    (goodConst _ _ ((Function.Bijective.of_comp_iff _ (hi.all _ _)).mp k).2) b e

/-- First deform the top map into the image of the anodyne replacement.
Then use the sphere tests at base points coming from its domain. -/
lemma liftComposite [A.KanComplex] [S.KanComplex] (i : A ⟶ E) (p : E ⟶ S)
    [Fibration p] (hi : anodyneExtensions i) (h : SphereIso (i ≫ p)) : Trivial p := by
  have : E.KanComplex := isFibrant_of_fibration p
  have iso := anodyneIso i hi
  apply (boundary _).mp
  intro n
  constructor
  intro a b sq
  suffices Good p a by
    obtain ⟨d,hd,hp⟩ := this b sq.w
    exact ⟨⟨d,hd,hp⟩⟩
  cases n with
  | zero =>
    intro c _
    have sur := h.1
    rw [compZero] at sur
    obtain ⟨x,hx⟩ := vertexLift p (Function.Surjective.of_comp sur.2) (SSet.yonedaEquiv c)
    exact ⟨SSet.const x,emptyBoundary _ _,by rw [const_comp,hx,← zeroSimplex]⟩
  | succ n =>
    obtain ⟨r,H,_,h₀,h₁,_⟩ := deform i hi
    have e : Good p a ↔ Good p ((a ≫ r) ≫ i) :=
      goodPath p ((a ▷ _) ≫ H) (by rw [ι₀_comp_assoc,h₀,Category.comp_id])
        (by rw [ι₁_comp_assoc,h₁,Category.assoc])
    obtain ⟨K,x,hk,k⟩ := normalize (a ≫ r)
    exact e.mpr ((goodPath p (K ≫ i) (by rw [← Category.assoc])
      (by rw [← Category.assoc,hk])).mp (normalizedGood i p iso h _ k))

theorem equivalence : Expected.equivalence.{u} := by
  intro E S _ _ p
  rw [weakIso]
  constructor
  · exact fun h => ⟨trivialFib p h,trivialIso p h⟩
  · rintro ⟨hp,h⟩
    exact liftComposite (𝟙 _) p (anodyneExtensions.of_isIso _) (by rw [Category.id_comp]; exact h)

theorem homotopyFibers : Expected.homotopyFibers.{u} := by
  intro X E S _ _ i p hp hi
  have : E.KanComplex := isFibrant_of_fibration p
  obtain ⟨h,k⟩ := fibers p
  refine ⟨h.trans k,?_⟩
  rw [← k,boundary,weakIso]
  exact ⟨fun ht => (anodyneIso i hi).comp (trivialIso p ht),liftComposite i p hi⟩


lemma homotopySuffices [A.KanComplex] [S.KanComplex] (i : A ⟶ E) (p : E ⟶ S)
    [Fibration p] (hi : anodyneExtensions i) (h : HomotopyTest (i ≫ p)) : Trivial p := by
  have : E.KanComplex := isFibrant_of_fibration p
  obtain ⟨r,H,_,h₀,h₁,_⟩ := deform i hi
  apply (boundary _).mp
  intro n
  constructor
  intro a b sq
  suffices Good p a by
    obtain ⟨d,hd,hp⟩ := this b sq.w
    exact ⟨⟨d,hd,hp⟩⟩
  have e : Good p a ↔ Good p ((a ≫ r) ≫ i) :=
    goodPath p ((a ▷ _) ≫ H) (by rw [ι₀_comp_assoc,h₀,Category.comp_id])
      (by rw [ι₁_comp_assoc,h₁,Category.assoc])
  apply e.mpr
  intro c hc
  obtain ⟨d,K,l,k,m,j⟩ := h n (a ≫ r) c (fst _ _ ≫ ((a ≫ r) ≫ i) ≫ p)
    (by rw [ι₀_fst_assoc,Category.assoc]) (by rw [ι₁_fst_assoc,hc])
  obtain ⟨L,_,w,v⟩ := prism (SSet.boundary n) p 0 (d ≫ i) (fst _ _ ≫ (a ≫ r) ≫ i) K
    (by rw [Category.assoc]; exact k.symm) (by rw [j,Category.assoc,Category.assoc])
    (by rw [← Category.assoc ∂Δ[n].ι,l]; rfl)
  exact ⟨ι₁ ≫ L,by rw [← ι₁_comp_assoc,w,ι₁_fst_assoc],
    by rw [Category.assoc,v,m]⟩

def interchange (X : SSet.{u}) : (X ⊗ (∂Δ[1] : SSet)) ⊗ Δ[1] ⟶
    (X ⊗ Δ[1]) ⊗ (∂Δ[1] : SSet) where
  app _ := ↾fun z => ((z.1.1,z.2),z.1.2)
  naturality := by intros; rfl

lemma sideExt {f g : (A ⊗ (∂Δ[1] : SSet)) ⊗ Δ[1] ⟶ B}
    (h : (ins _ 0 ▷ _) ≫ f = (ins _ 0 ▷ _) ≫ g)
    (k : (ins _ 1 ▷ _) ≫ f = (ins _ 1 ▷ _) ≫ g) : f = g := by
  ext m z
  have e : (ins A (side z.1.2) ▷ Δ[1]).app m (z.1.1,z.2) = z := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      apply Subtype.ext
      apply stdSimplex.ext
      exact fun j => (side_eq z.1.2 j).symm
    rfl
  have w : (ins _ (side z.1.2) ▷ _) ≫ f = (ins _ (side z.1.2) ▷ _) ≫ g := by
    rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 from by decide) (side z.1.2) with r|r
    · rw [r,h]
    · rw [r,k]
  have v := ConcreteCategory.congr_hom (NatTrans.congr_app w m) ((z.1.1,z.2) : (A ⊗ Δ[1]).obj m)
  exact (congrArg (fun t => f.app m t) e.symm).trans
    (v.trans (congrArg (fun t => g.app m t) e))

/-- Move the starting map of a homotopy while fixing the end and the sides. -/
lemma moveStart [S.KanComplex] (D : A.Subcomplex) (K L : A ⊗ Δ[1] ⟶ S)
    (e : ι₀ ≫ L = ι₀ ≫ K)
    (h : (D.ι ▷ _) ≫ L = fst _ _ ≫ D.ι ≫ ι₀ ≫ K) :
    ∃ R : A ⊗ Δ[1] ⟶ S, ι₀ ≫ R = ι₁ ≫ L ∧ ι₁ ≫ R = ι₁ ≫ K ∧
      (D.ι ▷ _) ≫ R = (D.ι ▷ _) ≫ K := by
  let T := SSet.boundary.{u} 1
  let U := D.unionProd T
  let j := Subcomplex.unionProd.ι₁ D T
  let k := Subcomplex.unionProd.ι₂ D T
  let s := Subcomplex.unionProd.isPushout D T
  let t := s.map (tensorRight Δ[1])
  let F := interchange A ≫ both L (fst _ _ ≫ ι₁ ≫ K)
  let G := fst ((D : SSet) ⊗ Δ[1]) Δ[1] ≫ (D.ι ▷ _) ≫ K
  have w : ((D.ι ▷ (T : SSet)) ▷ Δ[1]) ≫ F = (((D : SSet) ◁ T.ι) ▷ Δ[1]) ≫ G := by
    apply sideExt
    · exact h
    · rfl
  let V := t.desc _ _ w
  have vj : (j ▷ _) ≫ V = F := t.inl_desc _ _ w
  have vk : (k ▷ _) ≫ V = G := t.inr_desc _ _ w
  have v : ι₀ ≫ V = U.ι ≫ K := by
    apply s.hom_ext
    · change j ≫ _ = j ≫ _
      rw [← ι₀_comp_assoc,vj]
      apply both_ext
      · exact e
      · rfl
    · change k ≫ _ = k ≫ _
      rw [← ι₀_comp_assoc,vk]
      rfl
  obtain ⟨M,_,m,_⟩ := prism U (terminal.from S) 0 K V (terminal.from _)
    (by simp) (by simp) v
  refine ⟨ι₁ ≫ M,?_,?_,?_⟩
  · change (ins A 0 ≫ j ≫ U.ι) ≫ ι₁ ≫ M = _
    rw [Category.assoc,Category.assoc,← ι₁_comp_assoc,m,← ι₁_comp_assoc,vj]
    rfl
  · change (ins A 1 ≫ j ≫ U.ι) ≫ ι₁ ≫ M = _
    rw [Category.assoc,Category.assoc,← ι₁_comp_assoc,m,← ι₁_comp_assoc,vj]
    rfl
  · change (k ≫ U.ι) ≫ ι₁ ≫ M = _
    rw [Category.assoc,← ι₁_comp_assoc,m,← ι₁_comp_assoc,vk]
    rfl

/-- Extend the prescribed homotopy backwards, lift its starting simplex, and
use the deformation retraction to correct the lift while fixing the given data. -/
lemma solveHomotopy [A.KanComplex] [S.KanComplex] (i : A ⟶ E) (p : E ⟶ S)
    [Fibration p] (hi : anodyneExtensions i) (ht : Trivial p) : HomotopyTest (i ≫ p) := by
  have : E.KanComplex := isFibrant_of_fibration p
  obtain ⟨r,F,hr,h₀,h₁,hF⟩ := deform i hi
  intro n a b H h k
  obtain ⟨K,hK,kK,_⟩ := prism (SSet.boundary n) (terminal.from S) 1 b H (terminal.from _)
    (by simp) (by simp) k
  let q : CommSq (a ≫ i) ∂Δ[n].ι p (ι₀ ≫ K) :=
    ⟨by rw [Category.assoc,← ι₀_comp_assoc,kK,h]⟩
  have := (boundary _).mpr ht n
  let L := (q.lift ▷ Δ[1]) ≫ F ≫ p
  have e : ι₀ ≫ L = ι₀ ≫ K := by
    unfold L
    rw [ι₀_comp_assoc,← Category.assoc ι₀,h₀,Category.id_comp,q.fac_right]
  have l : (∂Δ[n].ι ▷ _) ≫ L = fst _ _ ≫ ∂Δ[n].ι ≫ ι₀ ≫ K := by
    unfold L
    rw [← Category.assoc,← comp_whiskerRight,q.fac_left,comp_whiskerRight,
      Category.assoc,← Category.assoc (i ▷ _) F,hF,← ι₀_comp_assoc,kK,h]
    rfl
  obtain ⟨R,hR,kR,w⟩ := moveStart (SSet.boundary n) K L e l
  refine ⟨q.lift ≫ r,R,?_,?_,kR.trans hK,w.trans kK⟩
  · rw [← Category.assoc,q.fac_left,Category.assoc,hr,Category.comp_id]
  · rw [hR]
    unfold L
    rw [ι₁_comp_assoc,← Category.assoc ι₁,h₁,Category.assoc,Category.assoc]

theorem homotopyTest : Expected.homotopyTest.{u} := by
  intro X S _ _ f
  let : MorphismProperty.HasFunctorialFactorization anodyneExtensions
      (fibrations SSet.{u}) := factorization
  let F := MorphismProperty.functorialFactorizationData anodyneExtensions (fibrations SSet.{u})
  let q := F.factorizationData f
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have e : q.i ≫ q.p = f := q.fac
  have aux : HomotopyTest (q.i ≫ q.p) ↔ Mot.WeakEquivalence (q.i ≫ q.p) := by
    rw [← (homotopyFibers q.i q.p q.hi).2,← (fibers q.p).2,boundary]
    exact ⟨homotopySuffices _ _ q.hi,solveHomotopy _ _ q.hi⟩
  rwa [e] at aux

end GeoVolumeTwo.MotKan
