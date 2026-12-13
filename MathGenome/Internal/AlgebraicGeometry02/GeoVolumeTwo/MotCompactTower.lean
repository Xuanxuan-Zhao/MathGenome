import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactTower
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactTransport

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotCompactTower
open Mot Mot.MappingUniversal MotMappingCore Pointwise Comparison Mot.Kan SSet
open MotMappingPointwise MotMappingPointwise.Border MotFilteredCompactClosure
open MotCompactTests.Expected MotCompactTransport
variable {J C K U T A B Z W : SSet.{u}}
set_option maxHeartbeats 600000

lemma works_iff (f : J ⟶ C) (c : Vertex (cocones f)) (K : SSet.{u}) :
    Works f c K ↔ ∀ D : K ⟶ C, (∀ k : Vertex K, PreservesAt (D.app _ k) f c) →
      PreservesAt (Named D) (f ≫ diagonal K C) (mapped f c K) := by
  constructor
  · intro h D hd
    obtain ⟨d,⟨s,t⟩,w⟩ := h D hd
    rwa [← show d = mapped f c K from Subtype.ext (Prod.ext s t)]
  · exact fun h D hd => ⟨_,⟨rfl,rfl⟩,h D hd⟩

/-- A homotopy between lifts that fixes the prescribed boundary and lies over the constant homotopy. -/
def Link (m : A ⟶ B) (p : Z ⟶ W) (a : A ⟶ Z) (b : B ⟶ W) (x y : B ⟶ Z) : Prop :=
  ∃ H : B ⊗ Δ[1] ⟶ Z, ι₀ ≫ H = x ∧ ι₁ ≫ H = y ∧
    (m ▷ _) ≫ H = fst _ _ ≫ a ∧ H ≫ p = fst _ _ ≫ b

lemma liftLink {L M : SSet.{u}} (m : A ⟶ B) [Mono m]
    (p : Z ⟶ W) (q : L ⟶ M) (r : Z ⟶ L) (s : W ⟶ M)
    (h : ∃ e : Z ⟶ fiberProduct q s, e ≫ first _ _ = r ∧ e ≫ second _ _ = p ∧ CanMove e)
    (a : A ⟶ Z) (b : B ⟶ W) (x : B ⟶ Z) (hx : m ≫ x = a) (hp : x ≫ p = b)
    {y : B ⟶ L} (l : Link m q (a ≫ r) (b ≫ s) (x ≫ r) y) :
    ∃ z : B ⟶ Z, m ≫ z = a ∧ z ≫ p = b ∧ z ≫ r = y ∧ Link m p a b x z := by
  obtain ⟨e,e₁,e₂,move⟩ := h
  obtain ⟨H,h₀,h₁,ha,hb⟩ := l
  let d := pairOver H (fst _ _ ≫ b) (by rw [hb,Category.assoc])
  have d₁ : d ≫ first _ _ = H := rfl
  have d₂ : d ≫ second _ _ = fst _ _ ≫ b := rfl
  obtain ⟨g,g₀,ga,gd⟩ := move m 0 x (fst _ _ ≫ a) d
    (by rw [hx]; rfl) (by
      apply over_ext
      · rw [Category.assoc,d₁,Category.assoc,e₁]; exact h₀
      · rw [Category.assoc,d₂,Category.assoc,e₂,hp]; rfl) (by
      apply over_ext
      · simp only [Category.assoc,e₁,d₁,ha]
      · rw [Category.assoc,Category.assoc,e₂,Category.assoc,d₂,← hx,← hp]
        simp)
  have gr : g ≫ r = H := by rw [← e₁,← Category.assoc,gd,d₁]
  have gp : g ≫ p = fst _ _ ≫ b := by rw [← e₂,← Category.assoc,gd,d₂]
  exact ⟨ι₁ ≫ g,by rw [← ι₁_comp_assoc,ga]; rfl,by rw [Category.assoc,gp]; rfl,
    by rw [Category.assoc,gr,h₁],g,g₀,rfl,ga,gp⟩

abbrev Rim (n : ℕ) := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd ∂Δ[1]

lemma rimMap {n : ℕ} (x y : Δ[n] ⟶ Z) (a : (∂Δ[n] : SSet) ⟶ Z)
    (hx : ∂Δ[n].ι ≫ x = a) (hy : ∂Δ[n].ι ≫ y = a) :
    ∃ d : (Rim n : SSet) ⟶ Z,
      Subcomplex.unionProd.ι₁ ∂Δ[n] ∂Δ[1] ≫ d = MotKan.both x y ∧
      Subcomplex.unionProd.ι₂ ∂Δ[n] ∂Δ[1] ≫ d = fst _ _ ≫ a := by
  let q := Subcomplex.unionProd.isPushout ∂Δ[n] ∂Δ[1]
  have w : (∂Δ[n].ι ▷ (∂Δ[1] : SSet)) ≫ MotKan.both x y =
      (∂Δ[n] : SSet) ◁ ∂Δ[1].ι ≫ fst _ _ ≫ a := by
    apply MotKan.both_ext
    · exact hx
    · exact hy
  exact ⟨q.desc _ _ w,q.inl_desc _ _ _,q.inr_desc _ _ _⟩

lemma liftChain {L M : SSet.{u}} (m : A ⟶ B) [Mono m]
    (p : Z ⟶ W) (q : L ⟶ M) (r : Z ⟶ L) (s : W ⟶ M)
    (h : ∃ e : Z ⟶ fiberProduct q s, e ≫ first _ _ = r ∧ e ≫ second _ _ = p ∧ CanMove e)
    (a : A ⟶ Z) (b : B ⟶ W) (x : B ⟶ Z) (hx : m ≫ x = a) (hp : x ≫ p = b)
    {y : B ⟶ L} (l : Relation.ReflTransGen (Link m q (a ≫ r) (b ≫ s)) (x ≫ r) y) :
    ∃ z : B ⟶ Z, m ≫ z = a ∧ z ≫ p = b ∧ z ≫ r = y ∧
      Relation.ReflTransGen (Link m p a b) x z := by
  induction l with
  | refl => exact ⟨_,hx,hp,rfl,.refl⟩
  | tail _ e ih =>
    obtain ⟨z,hz,kz,rfl,c⟩ := ih
    obtain ⟨t,ht,kt,rt,d⟩ := liftLink m p q r s h a b z hz kz e
    exact ⟨_,ht,kt,rt,c.tail d⟩

/-- Keep a finite chain from each original lift to its correction. The next level lifts the adjacent discrepancy followed by this chain. -/
lemma rectify (m : A ⟶ B) [Mono m] {Z W : ℕ → SSet.{u}}
    (p : ∀ i, Z i ⟶ W i) (r : ∀ i, Z (i+1) ⟶ Z i) (s : ∀ i, W (i+1) ⟶ W i)
    (h : ∀ i, ∃ e : Z (i+1) ⟶ fiberProduct (p i) (s i),
      e ≫ first _ _ = r i ∧ e ≫ second _ _ = p (i+1) ∧ CanMove e)
    (a : ∀ i, A ⟶ Z i) (b : ∀ i, B ⟶ W i)
    (ha : ∀ i, a (i+1) ≫ r i = a i) (hb : ∀ i, b (i+1) ≫ s i = b i)
    (x : ∀ i, B ⟶ Z i) (hx : ∀ i, m ≫ x i = a i) (hp : ∀ i, x i ≫ p i = b i)
    (l : ∀ i, Link m (p i) (a i) (b i) (x (i+1) ≫ r i) (x i)) :
    ∃ z : ∀ i, B ⟶ Z i, (∀ i, m ≫ z i = a i) ∧ (∀ i, z i ≫ p i = b i) ∧
      ∀ i, z (i+1) ≫ r i = z i := by
  let S (i : ℕ) := {z : B ⟶ Z i // m ≫ z = a i ∧ z ≫ p i = b i ∧
    Relation.ReflTransGen (Link m (p i) (a i) (b i)) (x i) z}
  have step (i) (z : S i) : ∃ t : S (i+1), t.val ≫ r i = z.val := by
    obtain ⟨t,ht,kt,rt,c⟩ := liftChain m _ _ _ _ (h i) _ _ _ (hx (i+1)) (hp (i+1))
      (y := z.val) (by rw [ha,hb]; exact z.property.2.2.head (l i))
    exact ⟨⟨t,ht,kt,c⟩,rt⟩
  let z : ∀ i, S i := Nat.rec ⟨x 0,hx 0,hp 0,.refl⟩ (fun i t => (step i t).choose)
  exact ⟨fun i => (z i).val,fun i => (z i).property.1,fun i => (z i).property.2.1,
    fun i => (step i (z i)).choose_spec⟩

lemma rimTest {n : ℕ} (d : (Rim n : SSet) ⟶ Z) (x y : Δ[n] ⟶ Z)
    (a : (∂Δ[n] : SSet) ⟶ Z)
    (l : Subcomplex.unionProd.ι₁ ∂Δ[n] ∂Δ[1] ≫ d = MotKan.both x y)
    (r : Subcomplex.unionProd.ι₂ ∂Δ[n] ∂Δ[1] ≫ d = fst _ _ ≫ a)
    (p : Z ⟶ W) (H : Δ[n] ⊗ Δ[1] ⟶ W) :
    (Rim n).ι ≫ H = d ≫ p ↔ ι₀ ≫ H = x ≫ p ∧ ι₁ ≫ H = y ≫ p ∧
      (∂Δ[n].ι ▷ _) ≫ H = fst _ _ ≫ a ≫ p := by
  have left : Subcomplex.unionProd.ι₁ ∂Δ[n] ∂Δ[1] ≫ (Rim n).ι = Δ[n] ◁ ∂Δ[1].ι :=
    Subcomplex.unionProd.ι₁_ι _ _
  have right : Subcomplex.unionProd.ι₂ ∂Δ[n] ∂Δ[1] ≫ (Rim n).ι = ∂Δ[n].ι ▷ Δ[1] :=
    Subcomplex.unionProd.ι₂_ι _ _
  constructor
  · intro e
    have k : (Δ[n] ◁ ∂Δ[1].ι) ≫ H = MotKan.both x y ≫ p := by
      rw [← left,Category.assoc,e,← Category.assoc,l]
    exact ⟨congrArg (MotKan.ins _ 0 ≫ ·) k,congrArg (MotKan.ins _ 1 ≫ ·) k,
      by rw [← right,Category.assoc,e,← Category.assoc,r,Category.assoc]⟩
  · rintro ⟨u,v,w⟩
    apply (Subcomplex.unionProd.isPushout ∂Δ[n] ∂Δ[1]).hom_ext
    · rw [← Category.assoc,left,← Category.assoc _ d,l]
      exact MotKan.both_ext u v
    · rw [← Category.assoc,right,← Category.assoc _ d,r,Category.assoc,w]

variable {f : J ⟶ C} {c : Vertex (cocones f)}

structure Travel (f : J ⟶ C) (c : Vertex (cocones f)) (R : J.Subcomplex) (j : Vertex J) where
  t : ∀ {K : SSet.{u}} (D : K ⟶ C), Part f c D R ⟶ V f c D j
  over : ∀ {K : SSet.{u}} (D : K ⟶ C),
    t D ≫ (coreData f c).stage D j = input f c D R ≫ (coreData f c).q D
  slide : ∀ {K : SSet.{u}} (D : K ⟶ C),
    Slide ((coreData f c).q D) (input f c D R) (t D ≫ (coreData f c).inc D j)
  nat : ∀ {K U T : SSet.{u}} (D : K ⟶ C) (i : U ⟶ K)
    (a : T ⟶ Part f c D R) (b : T ⟶ Part f c (i ≫ D) R),
    a ≫ input f c D R ≫ (coreData f c).rx D i = b ≫ input f c (i ≫ D) R →
    a ≫ t D ≫ (coreData f c).rv D i j = b ≫ t (i ≫ D)

lemma travel [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f))
    (R : J.Subcomplex) (u : Vertex (cocones R.ι)) :
    Nonempty (Travel f c R (apex R.ι u)) := by
  obtain ⟨t,h⟩ := transportData f c R u
  refine ⟨⟨t,fun D => (h D).1,fun D => (h D).2.1,?_⟩⟩
  intro K U T D i a b e
  apply (h D).2.2 i a b _ e
  apply (cancel_mono R.ι).mp
  rw [Category.assoc,Category.assoc,(fiberProductSquare _ _).w,(fiberProductSquare _ _).w]
  have g := congrArg (· ≫ π f c (i ≫ D)) e
  simpa only [Category.assoc,rxP,input] using g

variable {R : J.Subcomplex} {j : Vertex J}

def partIn (R : J.Subcomplex) (D : K ⟶ C) :
    (R.preimage (π f c D) : SSet) ⟶ Part f c D R :=
  pairOver (R.fromPreimage _) (R.preimage _).ι rfl

lemma slidePre {p : Z ⟶ W} {x y : A ⟶ Z} (h : Slide p x y) (m : T ⟶ A) :
    Slide p (m ≫ x) ((m ≫ y)) := by
  obtain ⟨H,h₀,h₁,w⟩ := h
  exact ⟨(m ▷ _) ≫ H,by rw [ι₀_comp_assoc,h₀],by rw [ι₁_comp_assoc,h₁],
    by rw [Category.assoc,w]; simp⟩

lemma Travel.solve [C.Quasicategory] (t : Travel f c R j) (D : K ⟶ C)
    {m : A ⟶ B} {a : A ⟶ X f c D} {b : B ⟶ Y f c D}
    (h : StrictSupport (π f c D) ((coreData f c).q D) m a b R) :
    ∃ (d : A ⟶ Part f c D R) (x : B ⟶ V f c D j),
      d ≫ input f c D R = a ∧ m ≫ x = d ≫ t.t D ∧ x ≫ (coreData f c).stage D j = b := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨x,hx,hb⟩ := h ⟨_,((geometryData f c D).2.2 j).1⟩
    (partIn R D ≫ t.t D) _ (moveStage f c D j)
    (by rw [Category.assoc,t.over,← Category.assoc]; rfl)
  exact ⟨d ≫ partIn R D,x,hd,(hx.trans (Category.assoc _ _ _).symm),hb⟩

section Union
variable (L : ℕ →o K.Subcomplex) (cover : (⨆ i, L i) = ⊤)
abbrev step (i : ℕ) := Subcomplex.homOfLE (L.monotone (Nat.le_succ i))
include cover

lemma tensorExt {a b : K ⊗ T ⟶ Z}
    (h : ∀ i, ((L i).ι ▷ T) ≫ a = ((L i).ι ▷ T) ≫ b) : a = b := by
  ext n z
  have hz : z.1 ∈ (⨆ i, L i).obj n := by rw [cover]; trivial
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (by simpa only [Subfunctor.iSup_obj] using hz :
    z.1 ∈ ⋃ i, (L i).obj n)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) n) ((⟨z.1,hi⟩,z.2) : ((L i : SSet) ⊗ T).obj n)

lemma tensorGlue (a : ∀ i, (L i : SSet) ⊗ T ⟶ Z)
    (h : ∀ i, (step L i ▷ T) ≫ a (i+1) = a i) :
    ∃ b : K ⊗ T ⟶ Z, ∀ i, ((L i).ι ▷ T) ≫ b = a i := by
  have sub (i j : ℕ) (e : i ≤ j) :
      (Subcomplex.homOfLE (L.monotone e) ▷ T) ≫ a j = a i := by
    induction e with
    | refl => rfl
    | @step j e ih =>
      rw [← ih,← h j]; rfl
  have hit (n) (x : K.obj n) : ∃ i, x ∈ (L i).obj n := by
    have hx : x ∈ (⨆ i, L i).obj n := by rw [cover]; trivial
    simpa using hx
  choose k hk using hit
  let val (n) (z : (K ⊗ T).obj n) := (a (k n z.1)).app n ((⟨z.1,hk n z.1⟩,z.2) : ((L (k n z.1) : SSet) ⊗ T).obj n)
  have eq (n) (z : (K ⊗ T).obj n) (i : ℕ) (e : z.1 ∈ (L i).obj n) :
      val n z = (a i).app n ((⟨z.1,e⟩,z.2) : ((L i : SSet) ⊗ T).obj n) := by
    let j := max (k n z.1) i
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (sub _ j (le_max_left _ _)) n)
      ((⟨z.1,hk n z.1⟩,z.2) : ((L (k n z.1) : SSet) ⊗ T).obj n)).symm.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (sub i j (le_max_right _ _)) n) ((⟨z.1,e⟩,z.2) : ((L i : SSet) ⊗ T).obj n))
  refine ⟨{app := fun n => ↾(val n)
           naturality := ?_},?_⟩
  · intro n l g
    ext z
    exact (eq l ((K ⊗ T).map g z) (k n z.1) ((L (k n z.1)).map g (hk n z.1))).trans
      (NatTrans.naturality_apply (a (k n z.1)) g ((⟨z.1,hk n z.1⟩,z.2) : ((L (k n z.1) : SSet) ⊗ T).obj n))
  · intro i
    ext n z
    exact eq n (z.1.val,z.2) i z.1.property
end Union

section Assembly
variable (L : ℕ →o K.Subcomplex) (cover : (⨆ i, L i) = ⊤)
include cover

lemma preExt {a b : T ⟶ Mapping K Z}
    (h : ∀ i, a ≫ (pre (L i).ι).app Z = b ≫ (pre (L i).ι).app Z) : a = b := by
  apply uncurry_injective
  apply tensorExt L cover
  intro i
  rw [← uncurry_pre_app,← uncurry_pre_app,h]

lemma edgeExt {a b : T ⟶ Arr (Mapping K Z)}
    (h : ∀ i, a ≫ post ((pre (L i).ι).app Z) = b ≫ post ((pre (L i).ι).app Z)) :
    a = b := by
  apply swapInj
  apply tensorExt L cover
  intro i
  rw [← swapPre,← swapPre]
  exact congrArg MotMappingPointwise.Border.swap (h i)

lemma vDetect (D : K ⟶ C) {a b : T ⟶ V f c D j}
    (h : ∀ i, a ≫ (coreData f c).rv D (L i).ι j = b ≫ (coreData f c).rv D (L i).ι j) : a = b := by
  apply vExt
  apply edgeExt L cover
  intro i
  rw [Category.assoc,Category.assoc,← rvE,← Category.assoc,← Category.assoc,h]

lemma yDetect (D : K ⟶ C) {a b : T ⟶ Y f c D}
    (h : ∀ i, a ≫ (coreData f c).ry D (L i).ι = b ≫ (coreData f c).ry D (L i).ι) : a = b := by
  apply yExt
  apply edgeExt L cover
  intro i
  rw [Category.assoc,Category.assoc,← ryE,← Category.assoc,← Category.assoc,h]

/-- Exchange the diagram and path variables, glue over the union, then check both endpoints by restriction. -/
lemma assemble (D : K ⟶ C)
    (z : ∀ i, T ⟶ V f c ((L i).ι ≫ D) j)
    (h : ∀ i, z (i+1) ≫ (coreData f c).rv ((L (i+1)).ι ≫ D) (step L i) j = z i) :
    ∃ a : T ⟶ V f c D j, ∀ i, a ≫ (coreData f c).rv D (L i).ι j = z i := by
  let g i := z i ≫ forgetV f c ((L i).ι ≫ D) j
  have coh (i) : g (i+1) ≫ act ((pre (step L i)).app (E C)) = g i := by
    unfold g
    rw [Category.assoc]
    have w : (coreData f c).rv ((L (i+1)).ι ≫ D) (step L i) j ≫ forgetV f c ((L i).ι ≫ D) j =
        forgetV f c ((L (i+1)).ι ≫ D) j ≫ act ((pre (step L i)).app (E C)) :=
      rvE f c ((L (i+1)).ι ≫ D) (step L i) j
    rw [← w]
    exact (congrArg (· ≫ forgetV f c ((L i).ι ≫ D) j) (h i))
  obtain ⟨d,hd⟩ := tensorGlue L cover (fun i => MotMappingPointwise.Border.swap (g i))
    (fun i => by rw [← swapPre,coh])
  obtain ⟨e,rfl⟩ := swapSurj d
  have res (i) : e ≫ act ((pre (L i).ι).app (E C)) = g i := by
    apply swapInj
    rw [swapPre,hd]
  have left : e ≫ src _ = SSet.const (startD D) := by
    apply preExt L cover
    intro i
    rw [src,← ev,res,startD,cutName]
    exact (Mot.MappingUniversal.mem (z i)).1
  have right : e ≫ tgt _ = SSet.const ((finishD f c K).app _ j) := by
    apply preExt L cover
    intro i
    rw [tgt,← ev,res,← const_comp j (finishD f c K),Category.assoc (SSet.const j),finishD,cutDiag,const_comp]
    exact (Mot.MappingUniversal.mem (z i)).2
  refine ⟨restrictTo e left right,fun i => ?_⟩
  apply vExt
  rw [Category.assoc,rvE,← Category.assoc]
  exact res i
end Assembly

lemma rvStage (D : K ⟶ C) (i : U ⟶ K) (j : Vertex J) :
    (coreData f c).rv D i j ≫ (coreData f c).stage (i ≫ D) j = (coreData f c).stage D j ≫ (coreData f c).ry D i := by
  have h := (naturalData f c).2 D i
  rw [Data.stage,← Category.assoc,h.2.2.2.2.1,Category.assoc,h.2.2.2.1,← Category.assoc]

lemma common [C.Quasicategory] {κ : Cardinal.{v}} (reg : κ.IsRegular)
    (unc : Cardinal.aleph0 < κ) (fil : FilteredAt κ J)
    {K : ℕ → SSet.{u}} (D : ∀ i, K i ⟶ C)
    (hp : ∀ i, Mot.WeakEquivalence ((coreData f c).q (D i)))
    [A.Finite] [B.Finite] (m : A ⟶ B) [Mono m]
    (a : ∀ i, A ⟶ X f c (D i)) (b : ∀ i, B ⟶ Y f c (D i))
    (w : ∀ i, a i ≫ (coreData f c).q (D i) = m ≫ b i) :
    ∃ (R : J.Subcomplex) (j : Vertex J) (t : Travel f c R j)
      (d : ∀ i, A ⟶ Part f c (D i) R) (x : ∀ i, B ⟶ V f c (D i) j),
      ∀ i, d i ≫ input f c (D i) R = a i ∧ m ≫ x i = d i ≫ t.t (D i) ∧
        x i ≫ (coreData f c).stage (D i) j = b i := by
  have small : HasCardinalLT ℕ κ := by simpa [HasCardinalLT] using unc
  have : ∀ i, (Y f c (D i)).KanComplex := fun i => (geometryData f c (D i)).2.1
  obtain ⟨R,_,⟨u⟩,h⟩ := Tests.strictCommon reg small fil (fun i => π f c (D i))
    (fun i => (coreData f c).q (D i)) hp m a b w
  obtain ⟨t⟩ := travel f c R u
  choose d x hx using fun i => t.solve (D i) (h i)
  exact ⟨R,_,t,d,x,hx⟩

/-- Level zero supplies a factorization of the common index map. Transport the entire boundary once for all levels. -/
lemma firstPass [C.Quasicategory] {κ : Cardinal.{v}} (reg : κ.IsRegular)
    (unc : Cardinal.aleph0 < κ) (fil : FilteredAt κ J)
    (D : K ⟶ C) (L : ℕ →o K.Subcomplex)
    (hp : ∀ i, Mot.WeakEquivalence ((coreData f c).q ((L i).ι ≫ D)))
    [A.Finite] [B.Finite] (m : A ⟶ B) [Mono m]
    (a : A ⟶ X f c D) (b : B ⟶ Y f c D) (w : a ≫ (coreData f c).q D = m ≫ b) :
    ∃ (j : Vertex J) (z : A ⟶ V f c D j) (x : ∀ i, B ⟶ V f c ((L i).ι ≫ D) j),
      Slide ((coreData f c).q D) a (z ≫ (coreData f c).inc D j) ∧
      (∀ i, m ≫ x i = z ≫ (coreData f c).rv D (L i).ι j) ∧
      ∀ i, x i ≫ (coreData f c).stage ((L i).ι ≫ D) j = b ≫ (coreData f c).ry D (L i).ι := by
  obtain ⟨R,j,t,d,x,h⟩ := common reg unc fil (fun i => (L i).ι ≫ D) hp m
    (fun i => a ≫ (coreData f c).rx D (L i).ι) (fun i => b ≫ (coreData f c).ry D (L i).ι)
    (fun i => by rw [Category.assoc,((naturalData f c).2 D (L i).ι).2.2.2.1,
      ← Category.assoc,w,Category.assoc])
  have k : (d 0 ≫ idx f c ((L 0).ι ≫ D) R) ≫ R.ι = a ≫ π f c D := by
    rw [Category.assoc,idx,(fiberProductSquare _ _).w,← Category.assoc]
    exact (congrArg (· ≫ π f c ((L 0).ι ≫ D)) (h 0).1).trans
      (by rw [Category.assoc,rxP])
  let u := pairOver _ _ k
  have hu : u ≫ input f c D R = a := rfl
  refine ⟨j,u ≫ t.t D,x,?_,?_,fun i => (h i).2.2⟩
  · simpa only [hu,← Category.assoc] using slidePre (t.slide D) u
  · intro i
    rw [(h i).2.1,Category.assoc]
    exact (t.nat D (L i).ι u (d i) (by rw [← Category.assoc,hu,(h i).1])).symm

def fixedPart (D : K ⟶ C) (k : Vertex (R : SSet)) (e : R.ι.app _ k = j) :
    V f c D j ⟶ Part f c D R :=
  pairOver (SSet.const k) ((coreData f c).inc D j) (by rw [const_comp,e,incP])

variable {l : Vertex J}
abbrev changeStage (t : Travel f c R l) (k : Vertex (R : SSet)) (e : R.ι.app _ k = j)
    (D : K ⟶ C) := fixedPart D k e ≫ t.t D

lemma changeOver (t : Travel f c R l) (k : Vertex (R : SSet)) (e : R.ι.app _ k = j)
    (D : K ⟶ C) :
    changeStage t k e D ≫ (coreData f c).stage D l = (coreData f c).stage D j := by
  rw [changeStage,Category.assoc,t.over,← Category.assoc]; rfl

lemma changeNat (t : Travel f c R l) (k : Vertex (R : SSet)) (e : R.ι.app _ k = j)
    (D : K ⟶ C) (i : U ⟶ K) :
    changeStage t k e D ≫ (coreData f c).rv D i l = (coreData f c).rv D i j ≫ changeStage t k e (i ≫ D) := by
  rw [changeStage,Category.assoc,changeStage,← Category.assoc ((coreData f c).rv D i j)]
  apply t.nat
  exact (((naturalData f c).2 D i).2.2.2.2.1 j).symm

lemma inputMono (D : K ⟶ C) {a b : T ⟶ Part f c D R}
    (e : a ≫ input f c D R = b ≫ input f c D R) : a = b := by
  apply over_ext _ e
  apply (cancel_mono R.ι).mp
  rw [Category.assoc,Category.assoc,(fiberProductSquare _ _).w,← Category.assoc,
    ← Category.assoc b]
  exact congrArg (· ≫ π f c D) e

/-- Apply the common lifting test to the union of the two ends and the side of each cylinder. A vertex of the rim detects the old stage in the new region, even for n = 0. -/
lemma linkPass [C.Quasicategory] {κ : Cardinal.{v}} (reg : κ.IsRegular)
    (unc : Cardinal.aleph0 < κ) (fil : FilteredAt κ J)
    {K : ℕ → SSet.{u}} (D : ∀ i, K i ⟶ C)
    (hp : ∀ i, Mot.WeakEquivalence ((coreData f c).q (D i))) {n : ℕ}
    (a : ∀ i, (∂Δ[n] : SSet) ⟶ V f c (D i) j) (b : ∀ i, Δ[n] ⟶ Y f c (D i))
    (x y : ∀ i, Δ[n] ⟶ V f c (D i) j)
    (hx : ∀ i, ∂Δ[n].ι ≫ x i = a i) (hy : ∀ i, ∂Δ[n].ι ≫ y i = a i)
    (px : ∀ i, x i ≫ (coreData f c).stage (D i) j = b i) (py : ∀ i, y i ≫ (coreData f c).stage (D i) j = b i) :
    ∃ (R : J.Subcomplex) (l : Vertex J) (t : Travel f c R l)
      (k : Vertex (R : SSet)) (e : R.ι.app _ k = j),
      ∀ i, Link ∂Δ[n].ι ((coreData f c).stage (D i) l) (a i ≫ changeStage t k e (D i)) (b i)
        (x i ≫ changeStage t k e (D i)) (y i ≫ changeStage t k e (D i)) := by
  choose u left right using fun i => rimMap (x i) (y i) (a i) (hx i) (hy i)
  have test (i) {W : SSet.{u}} := rimTest (W := W) (u i) (x i) (y i) (a i) (left i) (right i)
  have sq (i) : (u i ≫ (coreData f c).inc (D i) j) ≫ (coreData f c).q (D i) =
      (Rim n).ι ≫ fst _ _ ≫ b i := by
    apply Eq.symm
    apply (test i ((coreData f c).stage (D i) j) (fst _ _ ≫ b i)).mpr
    refine ⟨by rw [px]; rfl,by rw [py]; rfl,?_⟩
    rw [← hx i,Category.assoc,px]
    simp
  obtain ⟨R,l,t,d,H,h⟩ := common reg unc fil D hp (Rim n).ι
    (fun i => u i ≫ (coreData f c).inc (D i) j) (fun i => fst _ _ ≫ b i) sq
  let v : Vertex (Rim n : SSet.{u}) :=
    (MotKan.ins Δ[n] 0 ≫ Subcomplex.unionProd.ι₁ ∂Δ[n] ∂Δ[1]).app _
      (stdSimplex.obj₀Equiv.symm 0)
  let k := (d 0 ≫ idx f c (D 0) R).app _ v
  have e : R.ι.app _ k = j := by
    have g : (d 0 ≫ idx f c (D 0) R) ≫ R.ι = SSet.const j := by
      rw [Category.assoc,idx,(fiberProductSquare _ _).w,← Category.assoc]
      erw [(h 0).1,Category.assoc,incP,comp_const]
    have z := ConcreteCategory.congr_hom (NatTrans.congr_app g _) v
    exact z.trans (constVertex j v)
  refine ⟨R,l,t,k,e,fun i => ?_⟩
  have eq : d i = u i ≫ fixedPart (f := f) (c := c) (D i) k e :=
    inputMono (D i) (h i).1
  have he := (test i (changeStage t k e (D i)) (H i)).mp (by
    rw [(h i).2.1,eq,Category.assoc])
  exact ⟨H i,he.1,he.2.1,he.2.2,(h i).2.2⟩

/-- Transport the first lifts together, rectify adjacent restrictions, and glue the resulting compatible family. -/
lemma secondPass [C.Quasicategory] {κ : Cardinal.{v}} (reg : κ.IsRegular)
    (unc : Cardinal.aleph0 < κ) (fil : FilteredAt κ J)
    (D : K ⟶ C) (L : ℕ →o K.Subcomplex) (cover : (⨆ i, L i) = ⊤)
    (hp : ∀ i, Mot.WeakEquivalence ((coreData f c).q ((L i).ι ≫ D))) {n : ℕ}
    (a : (∂Δ[n] : SSet) ⟶ V f c D j) (b : Δ[n] ⟶ Y f c D)
    (x : ∀ i, Δ[n] ⟶ V f c ((L i).ι ≫ D) j)
    (hx : ∀ i, ∂Δ[n].ι ≫ x i = a ≫ (coreData f c).rv D (L i).ι j)
    (px : ∀ i, x i ≫ (coreData f c).stage ((L i).ι ≫ D) j = b ≫ (coreData f c).ry D (L i).ι) :
    ∃ z : Δ[n] ⟶ X f c D, Slide ((coreData f c).q D) (a ≫ (coreData f c).inc D j) (∂Δ[n].ι ≫ z) ∧ z ≫ (coreData f c).q D = b := by
  let F i := (L i).ι ≫ D
  let r (k : Vertex J) (i : ℕ) : V f c (F (i+1)) k ⟶ V f c (F i) k := (coreData f c).rv (F (i+1)) (step L i) k
  let s (i : ℕ) : Y f c (F (i+1)) ⟶ Y f c (F i) := (coreData f c).ry (F (i+1)) (step L i)
  have rv (k : Vertex J) (i : ℕ) :
      (coreData f c).rv D (L (i+1)).ι k ≫ r k i = (coreData f c).rv D (L i).ι k :=
    (((naturalData f c).2 D (L (i+1)).ι).2.2.2.2.2 (step L i)).2.2 k
  have ry (i : ℕ) : (coreData f c).ry D (L (i+1)).ι ≫ s i = (coreData f c).ry D (L i).ι :=
    (((naturalData f c).2 D (L (i+1)).ι).2.2.2.2.2 (step L i)).2.1
  obtain ⟨R,l,t,k,e,h⟩ := linkPass reg unc fil F hp (fun i => a ≫ (coreData f c).rv D (L i).ι j)
    (fun i => b ≫ (coreData f c).ry D (L i).ι) (fun i => x (i+1) ≫ r j i) x
    (fun i => by rw [← Category.assoc,hx,Category.assoc,rv]) hx
    (fun i => by
      rw [Category.assoc]
      have rs : r j i ≫ (coreData f c).stage (F i) j = (coreData f c).stage (F (i+1)) j ≫ s i :=
        rvStage (f := f) (c := c) (F (i+1)) (step L i) j
      rw [rs,← Category.assoc,show x (i+1) ≫ (coreData f c).stage (F (i+1)) j = _ from px (i+1),
        Category.assoc,ry]) px
  let u := a ≫ changeStage t k e D
  have ua (i : ℕ) : u ≫ (coreData f c).rv D (L i).ι l = (a ≫ (coreData f c).rv D (L i).ι j) ≫ changeStage t k e (F i) := by
    unfold u; rw [Category.assoc,changeNat,← Category.assoc]
  obtain ⟨z,hz,pz,rz⟩ := rectify ∂Δ[n].ι (fun i => (coreData f c).stage (F i) l) (r l) s
    (fun i => relative f c (F (i+1)) (step L i) l)
    (fun i => u ≫ (coreData f c).rv D (L i).ι l) (fun i => b ≫ (coreData f c).ry D (L i).ι)
    (fun i => by rw [Category.assoc,rv]) (fun i => by rw [Category.assoc,ry])
    (fun i => x i ≫ changeStage t k e (F i))
    (fun i => by rw [← Category.assoc,hx,ua])
    (fun i => by rw [Category.assoc,changeOver]; exact px i)
    (fun i => by
      rw [ua,Category.assoc (x (i+1))]
      have rc : changeStage t k e (F (i+1)) ≫ r l i = r j i ≫ changeStage t k e (F i) :=
        changeNat t k e (F (i+1)) (step L i)
      rw [rc,← Category.assoc]
      exact h i)
  obtain ⟨g,hg⟩ := assemble L cover D z rz
  have ag : ∂Δ[n].ι ≫ g = u := vDetect L cover D (fun i => by rw [Category.assoc,hg,hz])
  refine ⟨g ≫ (coreData f c).inc D l,?_,?_⟩
  · rw [← Category.assoc,ag]
    exact slidePre (t.slide D) (a ≫ fixedPart D k e)
  · change g ≫ (coreData f c).stage D l = b
    apply yDetect L cover D
    intro i
    rw [Category.assoc,← rvStage,← Category.assoc,hg]
    exact pz i

theorem towers : expected.{u,v} := by
  intro κ reg C _ J _ fil f c unc K _ L cover good
  apply (works_iff f c K).mpr
  intro D hd
  apply (squarePreserves f c D).mpr
  have hp (i : ℕ) : Mot.WeakEquivalence ((coreData f c).q ((L i).ι ≫ D)) :=
    (squarePreserves f c _).mp ((works_iff f c _).mp (good i) _ (fun x => hd ((L i).ι.app _ x)))
  have : (Y f c D).KanComplex := (geometryData f c D).2.1
  apply Tests.twoSlides ((coreData f c).q D) (π f c D)
  · intro R fin
    have small : HasCardinalLT R.toSSet.N κ := hasCardinalLT_of_finite _ _ reg.aleph0_le
    obtain ⟨u⟩ := fil.2 _ small R.ι
    obtain ⟨t⟩ := travel f c R u
    obtain ⟨H,h₀,h₁,_⟩ := slidePre (t.slide D) (partIn R D)
    exact ⟨⟨_,((geometryData f c D).2.2 (apex R.ι u)).1⟩,(coreData f c).inc D _,
      partIn R D ≫ t.t D,H,h₀,h₁⟩
  · intro n a b w
    obtain ⟨j,z,x,slide,hx,px⟩ := firstPass reg unc fil D L hp ∂Δ[n].ι a b w
    obtain ⟨g,hg,pg⟩ := secondPass reg unc fil D L cover hp z b x hx px
    exact ⟨_,g,slide,hg,pg⟩

end GeoVolumeTwo.MotCompactTower

