import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomPathTriangles

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.GeometricRoute.Selection.TrianglesOfPaths
open ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
open CategoryTheory.MorphismProperty
set_option maxHeartbeats 1500000

theorem triangle_exists [ModelCategory Sp.{0}] {Y : Sp.{0}} [IsFibrant Y] (J : PathObject Y) [J.IsGood] :
    Nonempty (Triangle J) := by
  let c := prod.lift (pullback.fst J.p₁ J.p₀ ≫ J.p₀) (pullback.snd J.p₁ J.p₀ ≫ J.p₁)
  let r := prod.lift (pullback.fst J.p₀ J.p₀ ≫ J.p₁) (pullback.snd J.p₀ J.p₀ ≫ J.p₁)
  let f := pullback.fst c J.p
  let b := pullback.snd c J.p
  let a := f ≫ pullback.fst J.p₁ J.p₀
  let t := f ≫ pullback.snd J.p₁ J.p₀
  have ab : a ≫ J.p₀ = b ≫ J.p₀ := by
    simpa [a,f,b,c] using congrArg (· ≫ prod.fst) (pullback.condition (f := c) (g := J.p))
  have tb : t ≫ J.p₁ = b ≫ J.p₁ := by
    simpa [t,f,b,c] using congrArg (· ≫ prod.snd) (pullback.condition (f := c) (g := J.p))
  have hab : a ≫ J.p₁ = t ≫ J.p₀ := by simp [a,t,pullback.condition]
  let g := pullback.lift a b ab
  let u := pullback.lift g t (show g ≫ r = t ≫ J.p by
    apply prod.hom_ext <;> simp [g,r,hab,tb])
  let q := pullback.fst r J.p
  let l := pullback.snd r J.p
  let x := q ≫ pullback.fst J.p₀ J.p₀
  let y := q ≫ pullback.snd J.p₀ J.p₀
  have xl : x ≫ J.p₁ = l ≫ J.p₀ := by
    simpa [x,q,l,r] using congrArg (· ≫ prod.fst) (pullback.condition (f := r) (g := J.p))
  have yl : y ≫ J.p₁ = l ≫ J.p₁ := by
    simpa [y,q,l,r] using congrArg (· ≫ prod.snd) (pullback.condition (f := r) (g := J.p))
  have xy : x ≫ J.p₀ = y ≫ J.p₀ := by simp [x,y,pullback.condition]
  let k := pullback.lift x l xl
  let v := pullback.lift k y (show k ≫ c = y ≫ J.p by
    apply prod.hom_ext <;> simp [k,c,xy,yl])
  have iu : IsIso u := by
    refine ⟨v,?_,?_⟩
    · apply pullback.hom_ext
      · apply pullback.hom_ext <;> simp [v,k,x,q,u,g,a,t,f,l]
      · simp [v,y,q,u,g,b]
    · apply pullback.hom_ext
      · apply pullback.hom_ext <;> simp [u,g,a,b,f,v,k,x,y,q]
      · simp [u,t,f,v,k,l]
  have fg : Fibration g := by
    rw [show g = u ≫ q by simp [u,q]]
    unfold q
    infer_instance
  let s := pullback.lift (𝟙 J.P) (J.p₁ ≫ J.ι)
    (show 𝟙 J.P ≫ J.p₁ = (J.p₁ ≫ J.ι) ≫ J.p₀ by simp)
  let d := pullback.lift s (𝟙 J.P) (show s ≫ c = 𝟙 J.P ≫ J.p by
    apply prod.hom_ext <;> simp [s,c])
  let m := factorizationData (trivialCofibrations _) (fibrations _) d
  have da : m.i ≫ m.p ≫ a = 𝟙 _ := by rw [← Category.assoc,m.fac]; simp [d,a,f,s]
  have db : m.i ≫ m.p ≫ b = 𝟙 _ := by rw [← Category.assoc,m.fac]; simp [d,b]
  have dt : m.i ≫ m.p ≫ t = J.p₁ ≫ J.ι := by rw [← Category.assoc,m.fac]; simp [d,t,f,s]
  have wa : WeakEquivalence (m.p ≫ a) := weakEquivalence_of_precomp_of_fac da
  have e : (m.p ≫ a) ≫ J.p₁ = (m.p ≫ t) ≫ J.p₀ := by simp [hab]
  have e' : (m.p ≫ a) ≫ J.p₀ = (m.p ≫ b) ≫ J.p₀ := by simp [ab]
  have ec : pullback.lift _ _ e = m.p ≫ f := by apply pullback.hom_ext <;> simp [a,t]
  have er : pullback.lift _ _ e' = m.p ≫ g := by apply pullback.hom_ext <;> simp [g]
  refine ⟨⟨_,_,_,_,e',e,by simp [tb],?_,?_,?_,?_,m.i,da,db,dt⟩⟩
  · rw [ec]; unfold f; infer_instance
  · exact weakEquivalence_of_postcomp_of_fac (pullback.lift_fst _ _ e)
  · rw [er]; infer_instance
  · exact weakEquivalence_of_postcomp_of_fac (pullback.lift_fst _ _ e')

private lemma liftMap [ModelCategory Sp.{0}] {A B H : Sp.{0}} [IsCofibrant H]
    (q : A ⟶ B) [Fibration q] [WeakEquivalence q] (a : H ⟶ B) :
    ∃ u, u ≫ q = a := by
  have sq : CommSq (initial.to _) (initial.to H) q a := ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨sq.lift,sq.fac_right⟩

theorem fills_of_start [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    [IsCofibrant H] (x y : H ⟶ J.P) (e : x ≫ J.p₀ = y ≫ J.p₀) :
    ∃ l, T.Fills x l y := by
  have := T.fibR
  have := T.weakR
  obtain ⟨u,hu⟩ := liftMap (pullback.lift T.a T.b T.ab) (pullback.lift x y e)
  exact ⟨u ≫ T.t,u,by simpa using congrArg (· ≫ pullback.fst _ _) hu,rfl,
    by simpa using congrArg (· ≫ pullback.snd _ _) hu⟩

theorem fills_of_composable [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    [IsCofibrant H] (x l : H ⟶ J.P) (e : x ≫ J.p₁ = l ≫ J.p₀) :
    ∃ y, T.Fills x l y := by
  have := T.fibC
  have := T.weakC
  obtain ⟨u,hu⟩ := liftMap (pullback.lift T.a T.t T.at₀) (pullback.lift x l e)
  exact ⟨u ≫ T.b,u,by simpa using congrArg (· ≫ pullback.fst _ _) hu,
    by simpa using congrArg (· ≫ pullback.snd _ _) hu,rfl⟩

theorem fills_precomp [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    {x l y : H ⟶ J.P} (h : T.Fills x l y) {L : Sp.{0}} (u : L ⟶ H) :
    T.Fills (u ≫ x) (u ≫ l) (u ≫ y) := by
  obtain ⟨v,rfl,rfl,rfl⟩ := h
  exact ⟨u ≫ v,Category.assoc _ _ _,Category.assoc _ _ _,Category.assoc _ _ _⟩

theorem fills_endpoints [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    {x l y : H ⟶ J.P} (h : T.Fills x l y) :
    x ≫ J.p₀ = y ≫ J.p₀ ∧ x ≫ J.p₁ = l ≫ J.p₀ ∧ y ≫ J.p₁ = l ≫ J.p₁ := by
  obtain ⟨v,rfl,rfl,rfl⟩ := h
  simp [T.ab,T.at₀,T.bt]

theorem fills_loop [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    {x l y : H ⟶ J.P} (h : T.Fills x l y) (e : x ≫ J.p₁ = y ≫ J.p₁) :
    l ≫ J.p₀ = x ≫ J.p₁ ∧ l ≫ J.p₁ = x ≫ J.p₁ := by
  obtain ⟨_,a,b⟩ := fills_endpoints T h
  exact ⟨a.symm,b.symm.trans e.symm⟩

section
variable [ModelCategory Sp.{0}] {Y H : Sp.{0}} {J : PathObject Y}

private lemma stationary (x : H ⟶ J.P) : Move J.p x x :=
  ⟨_,_,𝟙 H,inferInstance,inferInstance,x,x ≫ J.p,by simp,𝟙 _,𝟙 _,rfl,
    by simp,by simp⟩

private lemma alongCylinder {x x' : H ⟶ J.P} (m : Move J.p x x')
    (I : Cylinder H) [I.IsVeryGood] :
    ∃ z : I.I ⟶ J.P, I.i₀ ≫ z = x ∧ I.i₁ ≫ z = x' ∧ z ≫ J.p = I.π ≫ x ≫ J.p := by
  obtain ⟨A,B,q,hq,wq,g,b,e,u,v,h,rfl,rfl⟩ := m
  have sq : CommSq (coprod.desc u v) I.i q (I.π ≫ u ≫ q) := by
    constructor
    apply coprod.hom_ext <;> simp [h]
  refine ⟨sq.lift ≫ g,?_,?_,?_⟩
  · rw [← I.inl_i,Category.assoc,← Category.assoc I.i,sq.fac_left]; simp
  · rw [← I.inr_i,Category.assoc,← Category.assoc I.i,sq.fac_left]; simp
  · rw [Category.assoc,e,← Category.assoc,sq.fac_right]
    simp [e]

private lemma fillsMove (T : Triangle J) [IsCofibrant H] {x l y x' l' y' : H ⟶ J.P}
    (h : T.Fills x l y) (h' : T.Fills x' l' y')
    (mx : Move J.p x x') (ml : Move J.p l l') : Vertical J.p y y' := by
  have e := (fills_endpoints T h).2.1
  obtain ⟨u,ua,ut,rfl⟩ := h
  obtain ⟨v,va,vt,rfl⟩ := h'
  obtain ⟨I,hI⟩ := Cylinder.exists_very_good H
  obtain ⟨z,z₀,z₁,ez⟩ := alongCylinder mx I
  obtain ⟨w,w₀,w₁,ew⟩ := alongCylinder ml I
  have za : z ≫ J.p₀ = I.π ≫ x ≫ J.p₀ := by simpa using congrArg (· ≫ prod.fst) ez
  have zb : z ≫ J.p₁ = I.π ≫ x ≫ J.p₁ := by simpa using congrArg (· ≫ prod.snd) ez
  have wa : w ≫ J.p₀ = I.π ≫ l ≫ J.p₀ := by simpa using congrArg (· ≫ prod.fst) ew
  have wb : w ≫ J.p₁ = I.π ≫ l ≫ J.p₁ := by simpa using congrArg (· ≫ prod.snd) ew
  let r := pullback.lift z w (show z ≫ J.p₁ = w ≫ J.p₀ by rw [zb,wa,e])
  let q := pullback.lift T.a T.t T.at₀
  have fq : Fibration q := T.fibC
  have wq : WeakEquivalence q := T.weakC
  have sq : CommSq (coprod.desc u v) I.i q r := by
    constructor
    apply coprod.hom_ext
    · rw [← Category.assoc,← Category.assoc,coprod.inl_desc,I.inl_i]
      apply pullback.hom_ext <;> simp [q,r,ua,ut,z₀,w₀]
    · rw [← Category.assoc,← Category.assoc,coprod.inr_desc,I.inr_i]
      apply pullback.hom_ext <;> simp [q,r,va,vt,z₁,w₁]
  have sa : sq.lift ≫ T.a = z := by
    simpa only [q,r,Category.assoc,pullback.lift_fst,pullback.lift_snd] using congrArg (· ≫ pullback.fst _ _) sq.fac_right
  have st : sq.lift ≫ T.t = w := by
    simpa only [q,r,Category.assoc,pullback.lift_fst,pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) sq.fac_right
  refine .single ⟨_,H,I.π,inferInstance,inferInstance,sq.lift ≫ T.b,
    prod.lift (x ≫ J.p₀) (l ≫ J.p₁),?_,I.i₀,I.i₁,by simp,?_,?_⟩
  · apply prod.hom_ext
    · simp only [Category.assoc,PrepathObject.p_fst,prod.lift_fst,← T.ab]
      rw [← Category.assoc,sa,za]
    · simp only [Category.assoc,PrepathObject.p_snd,prod.lift_snd,T.bt]
      rw [← Category.assoc,st,wb]
  · rw [← I.inl_i,Category.assoc,← Category.assoc I.i,sq.fac_left]; simp
  · rw [← I.inr_i,Category.assoc,← Category.assoc I.i,sq.fac_left]; simp

private lemma moveBase {x x' : H ⟶ J.P} (m : Move J.p x x') : x ≫ J.p = x' ≫ J.p := by
  obtain ⟨A,B,q,hq,wq,g,b,e,u,v,h,rfl,rfl⟩ := m
  rw [Category.assoc,Category.assoc,e,← Category.assoc,h,Category.assoc]

end

theorem fills_congr [ModelCategory Sp.{0}] {Y : Sp.{0}} {J : PathObject Y} (T : Triangle J) {H : Sp.{0}}
    [IsCofibrant H] {x l y x' l' y' : H ⟶ J.P}
    (h : T.Fills x l y) (h' : T.Fills x' l' y')
    (hx : Vertical J.p x x') (hl : Vertical J.p l l') :
    Vertical J.p y y' := by
  induction hl generalizing y' with
  | refl =>
    induction hx generalizing y' with
    | refl => exact fillsMove T h h' (stationary _) (stationary _)
    | @tail z w _ m ih =>
      have ez : z ≫ J.p₁ = w ≫ J.p₁ := by
        simpa using congrArg (· ≫ prod.snd) (moveBase m)
      obtain ⟨b,hb⟩ := fills_of_composable T z l (ez.trans (fills_endpoints T h').2.1)
      exact Relation.ReflTransGen.trans (ih hb) (fillsMove T hb h' m (stationary _))
  | @tail z w _ m ih =>
    have ez : z ≫ J.p₀ = w ≫ J.p₀ := by
      simpa using congrArg (· ≫ prod.fst) (moveBase m)
    obtain ⟨b,hb⟩ := fills_of_composable T x' z ((fills_endpoints T h').2.1.trans ez.symm)
    exact Relation.ReflTransGen.trans (ih hb) (fillsMove T hb h' (stationary _) m)

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.GeometricRoute.Selection.TrianglesOfPaths
