import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CharacterProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CharacterStages

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP05.CharacterProducts
open Products ProductSpec PeriodicSpec PeriodicTheory BundleKSpec CharacterSpec ChernSpec GluingSpec
open CharacterSpec (pb times)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

section
open CategoryTheory P202Specs.CohomologyPairs P202Specs.CupProduct
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (ν : QRing)

lemma composite (f : C(X,Y)) (g : C(Y,Z)) (a : Q Z) :
    pb ν f (pb ν g a) = pb ν (g.comp f) a := by
  unfold CharacterSpec.pb
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | of n a =>
    rw [ν.pullback_homogeneous,ν.pullback_homogeneous,ν.pullback_homogeneous]
    congr 1
    let F := ordinaryCohomologyFunctor ℚ ℚ (n : ℤ)
    exact congrArg (fun m : F.obj (Opposite.op (TopCat.of Z)) ⟶ F.obj (Opposite.op (TopCat.of X)) =>
      m.hom a) (F.map_comp (TopCat.ofHom g).op (TopCat.ofHom f).op).symm

lemma ident (a : Q X) : pb ν (ContinuousMap.id X) a = a := by
  unfold CharacterSpec.pb
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero]
  | add _ _ h k => rw [map_add,h,k]
  | of n a =>
    rw [ν.pullback_homogeneous]
    congr 1
    let F := ordinaryCohomologyFunctor ℚ ℚ (n : ℤ)
    exact congrArg (fun m : F.obj (Opposite.op (TopCat.of X)) ⟶ F.obj (Opposite.op (TopCat.of X)) =>
      m.hom a) (F.map_id _)

lemma pullBox (f : C(X,Y × Z)) (a : Q Y) (b : Q Z) :
    pb ν f (box ν a b) = times ν (pb ν (ContinuousMap.fst.comp f) a)
      (pb ν (ContinuousMap.snd.comp f) b) := by
  rw [← composite,← composite]
  letI := (ν.ring (TopCat.of X)).gradedRing
  letI := (ν.ring (TopCat.of (Y × Z))).gradedRing
  exact map_mul (ν.pullback (TopCat.ofHom f)) _ _

lemma assoc (a b c : Q X) : times ν (times ν a b) c = times ν a (times ν b c) := by
  letI := (ν.ring (TopCat.of X)).gradedRing
  exact mul_assoc a b c

lemma crossSign {u : Q Loop} (hu : Positive u) {A : B} {q : ℤ} {a : Q A}
    (ha : Range ν A q a) (f : C(X,A)) (g : C(X,Loop)) :
    times ν (pb ν f a) (pb ν g u) =
      (-1 : ℤ)^q.natAbs • times ν (pb ν g u) (pb ν f a) := by
  classical
  letI := (ν.ring (TopCat.of X)).gradedRing
  obtain ⟨v,_,_,rfl,_⟩ := hu
  unfold CharacterSpec.times CharacterSpec.pb
  rw [ν.pullback_homogeneous,← DirectSum.sum_support_of a,map_sum,Finset.sum_mul,
    Finset.mul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hv : Valid q i := by
    by_contra h
    exact (DFinsupp.mem_support_iff.mp hi) (ha.2 i h)
  have hs : (-1 : ℤ)^(i*1) = (-1 : ℤ)^q.natAbs := by
    rw [mul_one,neg_one_pow_eq_pow_mod_two i,neg_one_pow_eq_pow_mod_two q.natAbs]
    congr 1
    unfold Valid at hv
    omega
  rw [ν.pullback_homogeneous,DirectSum.of_mul_of,DirectSum.of_mul_of,
    (ν.ring _).product_eq,(ν.ring _).product_eq,← hs,← map_zsmul]
  exact DirectSum.of_eq_of_gradedMonoid_eq ((ν.ring _).graded_commutative _ _ _ _)
end
variable {ν : QRing} {u : Q Loop} {X Y Z : B}
abbrev Cancel (ν : QRing) (u : Q Loop) :=
  ∀ (Y : Type) [TopologicalSpace Y], Function.Injective (fun x : Q Y => box ν u x)

lemma loopCases (w : Loop) : w = Loop.point ∨ ∃ t : I, w = suspMk S0 t (Sum.inl ()) := by
  obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep w
  cases x with
  | inl x => exact .inr ⟨t,rfl⟩
  | inr x => exact .inl (suspMk_eq_point (.inr (.inr rfl)))

def leftMap (f : C(Loop × X,suspension X)) : C(Loop × X × Y,suspension X × Y) :=
  ⟨fun z => (f (z.1,z.2.1),z.2.2),by fun_prop⟩
def rightMap (f : C(Loop × Y,suspension Y)) : C(Loop × X × Y,X × suspension Y) :=
  ⟨fun z => (z.2.1,f (z.1,z.2.2)),by fun_prop⟩

lemma transport {A : Type} [TopologicalSpace A] {F : C(X × Y,Z)}
    {G : C(A,suspension Z)} {L : C(Loop × X × Y,A)}
    {c : Q Z} {c' : Q (suspension Z)} (hc : Suspends ν u Z c c')
    (sq : ∀ t x y, G (L (suspMk S0 t (Sum.inl ()),x,y)) = suspMk Z t (F (x,y)))
    (pt : ∀ x y, G (L (Loop.point,x,y)) = (suspension Z).point) :
    box ν u (pb ν F c) = pb ν L (pb ν G c') := by
  obtain ⟨f,h,k,e⟩ := hc
  let R := (ContinuousMap.id Loop).prodMap F
  have E : G.comp L = f.comp R := by
    apply ContinuousMap.ext
    rintro ⟨w,x,y⟩
    rcases loopCases w with rfl|⟨t,rfl⟩
    · exact (pt x y).trans (k _).symm
    exact (sq t x y).trans (h _ _).symm
  rw [composite,E,← composite,e,pullBox]
  unfold CharacterSpec.box
  rw [composite]
  rfl

lemma scale {A D : Type} [TopologicalSpace A] [TopologicalSpace D] (f : C(A,D))
    (n : ℤ) (a : Q D) : pb ν f (n • a) = n • pb ν f a :=
  map_zsmul (ν.pullback (TopCat.ofHom f)) _ _

lemma scaleBox {A : Type} [TopologicalSpace A] (n : ℤ) (a : Q A) :
    box ν u (n • a) = n • box ν u a := by
  letI := (ν.ring (TopCat.of (Loop × A))).gradedRing
  unfold CharacterSpec.box CharacterSpec.times
  rw [scale,mul_smul_comm]

lemma cancelLeft (inj : Cancel ν u) {F : C(X × Y,Z)}
    {G : C(suspension X × Y,suspension Z)}
    (sq : ∀ t x y, G (suspMk X t x,y) = suspMk Z t (F (x,y)))
    (pt : ∀ y, G ((suspension X).point,y) = (suspension Z).point)
    {a : Q X} {a' : Q (suspension X)} {b : Q Y} {c : Q Z} {c' : Q (suspension Z)}
    (ha : Suspends ν u X a a') (hc : Suspends ν u Z c c') (n : ℤ)
    (e : pb ν G c' = n • box ν a' b) :
    pb ν F c = n • box ν a b := by
  obtain ⟨f,h,k,d⟩ := ha
  let L := leftMap (Y := Y) f
  have E : box ν u (pb ν F c) = pb ν L (pb ν G c') := by
    apply transport hc
    · intro t x y
      change G (f (_,x),y) = _
      rw [h,sq]
    · intro x y
      change G (f (_,x),y) = _
      rw [k,pt]
  apply inj _
  dsimp only
  rw [E,e,scale,scaleBox,pullBox]
  congr 1
  let R : C(Loop × X × Y,Loop × X) := ⟨fun z => (z.1,z.2.1),by fun_prop⟩
  change times ν (pb ν (f.comp R) a') _ = _
  rw [← composite,d,pullBox,assoc]
  unfold CharacterSpec.box
  change _ = times ν _ (pb ν ContinuousMap.snd (box ν a b))
  rw [pullBox]
  rfl

lemma cancelRight (inj : Cancel ν u) (hu : Positive u) {F : C(X × Y,Z)}
    {G : C(X × suspension Y,suspension Z)}
    (sq : ∀ t x y, G (x,suspMk Y t y) = suspMk Z t (F (x,y)))
    (pt : ∀ x, G (x,(suspension Y).point) = (suspension Z).point)
    {q : ℤ} {a : Q X} {b : Q Y} {b' : Q (suspension Y)} {c : Q Z} {c' : Q (suspension Z)}
    (ha : Range ν X q a) (hb : Suspends ν u Y b b') (hc : Suspends ν u Z c c')
    (e : pb ν G c' = (-1 : ℤ)^q.natAbs • box ν a b') :
    pb ν F c = box ν a b := by
  obtain ⟨f,h,k,d⟩ := hb
  let L := rightMap (X := X) f
  have E : box ν u (pb ν F c) = pb ν L (pb ν G c') := by
    apply transport hc
    · intro t x y
      change G (x,f (_,y)) = _
      rw [h,sq]
    · intro x y
      change G (x,f (_,y)) = _
      rw [k,pt]
  apply inj _
  dsimp only
  rw [E,e,scale,pullBox]
  let R : C(Loop × X × Y,Loop × Y) := ⟨fun z => (z.1,z.2.2),by fun_prop⟩
  change _ • times ν _ (pb ν (f.comp R) b') = _
  rw [← composite ν R f,d,pullBox,← assoc,crossSign ν hu ha]
  have sn (v w : Q (Loop × X × Y)) (n : ℤ) :
      times ν (n • v) w = n • times ν v w := by
    letI := (ν.ring (TopCat.of (Loop × X × Y))).gradedRing
    exact smul_mul_assoc n v w
  rw [sn,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,assoc]
  unfold CharacterSpec.box
  change _ = times ν _ (pb ν ContinuousMap.snd (box ν a b))
  rw [pullBox]
  rfl

def Up (ν : QRing) (u : Q Loop) : ∀ (n : ℕ) (X : B), Q X → Q (suspended n X) → Prop
  | 0, _, a, b => a = b
  | n+1, X, a, b => ∃ v, Suspends ν u X a v ∧ Up ν u n (suspension X) v b

variable {t : Binary.{0}} {b : Raise} {c : Chart} {p : Pulls} {s : Shift}
  {a : Absolute} {ch : Family}

lemma periodic (st : Stable ν a u c p s ch) (X : B) (h : Nice X) (k : FiniteBased X)
    (n : ℕ) (z : G n X) (q r : ℤ) (v : Valid q n) (w : Valid r n) :
    ch q X h k (c X h q n v z) = ch r X h k (c X h r n w z) := by
  have aux (i j : ℤ) (l : i ≤ j) (vi : Valid i n) (vj : Valid j n) :
      ch i X h k (c X h i n vi z) = ch j X h k (c X h j n vj z) := by
    obtain ⟨m,hm⟩ : ∃ m : ℕ, j = i + 2*m := by
      refine ⟨((j-i)/2).toNat,?_⟩
      unfold Valid at *
      omega
    subst j
    clear l
    induction m with
    | zero => revert vj; rw [show i + 2*↑(0 : ℕ) = i by simp]; intro; rfl
    | succ m ih =>
      have V : Valid (i + 2*↑(m+1) - 2) n := by unfold Valid at *; omega
      refine Eq.trans ?_ (st.period _ X h k n vj V z)
      generalize e : i + 2*↑(m+1) - 2 = d at V ⊢
      have : d = i + 2*m := by omega
      clear e
      subst d
      exact ih _
  rcases le_total q r with h|h
  · exact aux q r h v w
  exact (aux r q h w v).symm

lemma rise (ex : Extension t b c p s) (st : Stable ν a u c p s ch)
    (n : ℕ) (X : B) (h : Nice X) (k : FiniteBased X) (q : ℤ) (v : Valid q n) (z : G n X) :
    ∃ (H : Nice (suspended n X)) (K : FiniteBased (suspended n X)),
      letI := H.1
      letI := H.2
      Up ν u n X (ch q X h k (c X h q n v z)) (a _ ⟨K.2.some.val⟩ z.val) := by
  induction n generalizing X q with
  | zero =>
    refine ⟨h,k,?_⟩
    change ch q X h k (c X h q 0 v z) = _
    rw [periodic st X h k 0 z q 0 v (by unfold Valid; decide)]
    have E : c X h 0 0 (by unfold Valid; decide) = AddEquiv.refl _ := ex.norm X h 0 _
    rw [E]
    exact st.zero X h k _ z
  | succ n ih =>
    obtain ⟨l,m,hs,_⟩ := st.boundary q X h k (c X h q _ v z)
    have w : Valid (q+1) n := by unfold Valid at *; omega
    rw [ex.shift q X h l n v w] at hs
    obtain ⟨H,K,r⟩ := ih _ l m (q+1) w z
    exact ⟨H,K,_,hs,r⟩

open private compact_meets_finitely_many_cells from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
lemma finiteIndex (X : Type) [TopologicalSpace X] [CompactSpace X] [CWStructure X] :
    Finite (KuTensor.Cells.Idx X) := by
  apply Set.finite_univ_iff.mp
  apply (compact_meets_finitely_many_cells (Set.univ : Set X) isCompact_univ).subset
  intro d _
  exact ⟨_,Set.mem_univ _,⟨⟨0,Metric.mem_ball_self (by norm_num)⟩,rfl⟩⟩

lemma degreeZero {μ : ZRing} (ab : AbsoluteLaws μ ν t a)
    (X Y Z : B) (hx : Nice X) (hy : Nice Y) (hz : Nice Z)
    (kx : FiniteBased X) (ky : FiniteBased Y) (kz : FiniteBased Z)
    (F : C(X × Y,Z)) (n : ℤ) (x : reduced ℂ X) (y : reduced ℂ Y) (z : reduced ℂ Z)
    (E : ∀ [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
        [CompactSpace Z] [T2Space Z] l r d,
        BundleGroup.Pulls (ContinuousMap.fst : C(X × Y,X)) l →
        BundleGroup.Pulls (ContinuousMap.snd : C(X × Y,Y)) r →
        BundleGroup.Pulls F d → d z.val = n • t _ (l x.val) (r y.val)) :
    letI := hx.1
    letI := hx.2
    letI := hy.1
    letI := hy.2
    letI := hz.1
    letI := hz.2
    pb ν F (a Z ⟨kz.2.some.val⟩ z.val) =
      n • box ν (a X ⟨kx.2.some.val⟩ x.val) (a Y ⟨ky.2.some.val⟩ y.val) := by
  letI := hx.1
  letI := hx.2
  letI := hy.1
  letI := hy.2
  letI := hz.1
  letI := hz.2
  letI := kx.2.some.val
  letI := ky.2.some.val
  letI := finiteIndex X
  letI := finiteIndex Y
  have K : Nonempty (CWStructure (X × Y)) := ⟨KuRelativeTensor.productCW X Y⟩
  have e := E _ _ _ (Products.pb_of _) (Products.pb_of _) (Products.pb_of _)
  rw [← ab.2.2.1 K _ F _ (Products.pb_of F),e,map_zsmul, (ab.2.1 _ K).2.2,
    ab.2.2.1 K ⟨kx.2.some.val⟩ _ _ (Products.pb_of _),
    ab.2.2.1 K ⟨ky.2.some.val⟩ _ _ (Products.pb_of _)]
  rfl

variable {P R : Pair.{0}}
abbrev FMap (P R : Pair.{0}) (i j : ℕ) :=
  C(suspended i (space P) × suspended j (space R),suspended (i+j) (space (prod P R)))
structure Good (P R : Pair.{0}) (i j : ℕ) (F : FMap P R i j) : Prop where
  fst : ∀ x, F (x,(suspended j (space R)).point) = (suspended (i+j) (space (prod P R))).point
  snd : ∀ y, F ((suspended i (space P)).point,y) = (suspended (i+j) (space (prod P R))).point
  val : ∀ v w x y, F (Products.insert (space P) i v (collapse P.sub P.closed x),
        Products.insert (space R) j w (collapse R.sub R.closed y)) =
        Products.insert (space (prod P R)) (i+j) (Fin.append v w)
          (collapse (prod P R).sub (prod P R).closed (x,y))

lemma unique {F G : FMap P R 0 0} (f : Good P R 0 0 F) (g : Good P R 0 0 G) :
    F = G := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  rcases (spaceModel P).onto x with rfl|⟨x,rfl⟩
  · exact (f.snd _).trans (g.snd _).symm
  rcases (spaceModel R).onto y with rfl|⟨y,rfl⟩
  · exact (f.fst _).trans (g.fst _).symm
  exact (f.val 0 0 x y).trans (g.val 0 0 x y).symm

lemma base (X : B) (t : I) : suspMk X t X.point = (suspension X).point :=
  suspMk_eq_point (.inr (.inr rfl))

lemma rightSquare {F : FMap P R 0 0} {G : FMap P R 0 1}
    (f : Good P R 0 0 F) (g : Good P R 0 1 G) (t : I) (x : space P) (y : space R) :
    G (x,suspMk _ t y) = suspMk (space (prod P R)) t (F (x,y)) := by
  rcases (spaceModel P).onto x with rfl|⟨x,rfl⟩
  · erw [g.snd,f.snd]; exact (base _ _).symm
  rcases (spaceModel R).onto y with rfl|⟨y,rfl⟩
  · erw [base,g.fst,f.fst]; exact (base _ _).symm

  exact (g.val 0 (fun _ => t) x y).trans (congrArg (suspMk _ t) (f.val 0 0 x y)).symm

lemma leftSquare0 {F : FMap P R 0 0} {G : FMap P R 1 0}
    (f : Good P R 0 0 F) (g : Good P R 1 0 G) (t : I) (x : space P) (y : suspended 0 (space R)) :
    G (suspMk _ t x,y) = suspMk (suspended 0 (space (prod P R))) t (F (x,y)) := by
  rcases (spaceModel P).onto x with rfl|⟨x,rfl⟩
  · erw [base,g.snd,f.snd]; exact (base _ _).symm
  rcases (cubeModel R 0).onto y with rfl|⟨⟨v,y⟩,rfl⟩
  · erw [g.fst,f.fst]; exact (base _ _).symm
  exact (g.val (fun _ => t) v x y).trans (congrArg (suspMk _ t) (f.val 0 v x y)).symm

lemma leftSquare1 {F : FMap P R 0 1} {G : FMap P R 1 1}
    (f : Good P R 0 1 F) (g : Good P R 1 1 G) (t : I) (x : space P) (y : suspended 1 (space R)) :
    G (suspMk _ t x,y) = suspMk (suspended 1 (space (prod P R))) t (F (x,y)) := by
  rcases (spaceModel P).onto x with rfl|⟨x,rfl⟩
  · erw [base,g.snd,f.snd]; exact (base _ _).symm
  rcases (cubeModel R 1).onto y with rfl|⟨⟨v,y⟩,rfl⟩
  · erw [g.fst,f.fst]; exact (base _ _).symm
  exact (g.val (fun _ => t) v x y).trans (congrArg (suspMk _ t) (f.val 0 v x y)).symm

lemma descend (inj : Cancel ν u) (hu : Positive u)
    {F : FMap P R 0 0} (f : Good P R 0 0 F)
    {M : FMap P R 0 1} (m : Good P R 0 1 M)
    {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1)
    {G : FMap P R i j} (g : Good P R i j G)
    {q : ℤ} (v : Valid q i)
    {x : Q (space P)} {y : Q (space R)} {z : Q (space (prod P R))}
    {x' : Q (suspended i (space P))} {y' : Q (suspended j (space R))}
    {z' : Q (suspended (i+j) (space (prod P R)))}
    (hx : Range ν (space P) q x) (a : Up ν u i (space P) x x')
    (b : Up ν u j (space R) y y') (c : Up ν u (i+j) (space (prod P R)) z z')
    (e : pb ν G z' = Products.sign i j • box ν x' y') :
    pb ν F z = box ν x y := by
  have sg : (-1 : ℤ)^q.natAbs = (-1 : ℤ)^i := by
    rw [neg_one_pow_eq_pow_mod_two q.natAbs,neg_one_pow_eq_pow_mod_two i]
    congr 1
    unfold Valid at v
    omega
  interval_cases i <;> interval_cases j
  · change x = x' at a
    change y = y' at b
    change z = z' at c
    rw [unique f g,a,b,c]
    simpa [Products.sign] using e
  · change x = x' at a
    obtain ⟨w,hw,rfl⟩ := b
    obtain ⟨d,hd,rfl⟩ := c
    apply cancelRight inj hu (rightSquare f g) g.fst hx hw hd
    rw [sg,a]
    exact e
  · change y = y' at b
    obtain ⟨w,hw,rfl⟩ := a
    obtain ⟨d,hd,rfl⟩ := c
    rw [b]
    simpa [Products.sign] using cancelLeft inj (leftSquare0 f g) g.snd hw hd _ e
  · obtain ⟨w,hw,rfl⟩ := a
    obtain ⟨r,hr,rfl⟩ := b
    obtain ⟨d,hd,l,hl,rfl⟩ := c
    apply cancelRight inj hu (rightSquare f m) m.fst hx hr hd
    rw [sg]
    exact cancelLeft inj (leftSquare1 m g) g.snd hw hl _ e

lemma chartSmall (q : ℤ) : ∃ i : ℕ, i ≤ 1 ∧ Valid q i :=
  ⟨(q%2).toNat,by omega,by unfold Valid; omega⟩

lemma chartPull {e : Compare.{0}} {r : ProductSpec.Pull.{0}} {h : PairNice}
    (ex : Extension t b c p s) (st : Stable ν a u c p s ch)
    (k : FiniteBased (space P)) (l : FiniteBased (space R))
    (f : C(P.space,R.space)) (hf : Set.MapsTo f P.sub R.sub)
    (g : BasedMap (space P) (space R))
    (pg : ∀ q x, p q (h P) (h R) g x = Products.pull e r P R q.natAbs f hf x)
    (q : ℤ) (n : ℕ) (v : Valid q n) (z : D R n) :
    ch q _ (h P) k (c _ (h P) q n v (Products.pull e r P R n f hf z)) =
      pb ν g.hom (ch q _ (h R) l (c _ (h R) q n v z)) := by
  obtain ⟨i,hi⟩ : ∃ i : ℤ, n = i.natAbs := ⟨n,by simp⟩
  subst n
  have vi : Valid i i.natAbs := by unfold Valid; omega
  rw [periodic st _ (h P) k _ _ q i v vi, periodic st _ (h R) l _ _ q i v vi,
    ex.norm,ex.norm]
  exact (congrArg (ch i _ (h P) k) (pg i z).symm).trans (st.natural i _ _ k l g z)

theorem multiplicative : CharacterProductsSpec.result := by
  intro t b c p s h e r m d w ex maps stage fin out inside μ ν a u ch ab st inj
  have external (P R : Pair.{0}) (k : FiniteBased (space P)) (l : FiniteBased (space R))
      (o : FiniteBased (space (prod P R))) :
      ∃ F : FMap P R 0 0, Good P R 0 0 F ∧
        ∀ q v x y, pb ν F (ch (q+v) _ (h (prod P R)) o (w P R q v x y)) =
          box ν (ch q _ (h P) k x) (ch v _ (h R) l y) := by
    obtain ⟨F,f₁,f₂,f₃,_⟩ := stage P R k l o 0 0 (by decide) (by decide)
    obtain ⟨M,m₁,m₂,m₃,_⟩ := stage P R k l o 0 1 (by decide) (by decide)
    have f : Good P R 0 0 F := ⟨f₁,f₂,f₃⟩
    have g : Good P R 0 1 M := ⟨m₁,m₂,m₃⟩
    refine ⟨F,f,?_⟩
    intro q v x y
    obtain ⟨i,hi,vi⟩ := chartSmall q
    obtain ⟨j,hj,vj⟩ := chartSmall v
    have ij : Valid (q+v) (i+j) := by unfold Valid at *; omega
    obtain ⟨x,rfl⟩ := (c _ (h P) q i vi).surjective x
    obtain ⟨y,rfl⟩ := (c _ (h R) v j vj).surjective y
    rw [out P R q v i j vi vj ij]
    obtain ⟨G,g₁,g₂,g₃,E⟩ := stage P R k l o i j hi hj
    obtain ⟨hx,kx,ax⟩ := rise ex st i _ (h P) k q vi x
    obtain ⟨hy,ky,ay⟩ := rise ex st j _ (h R) l v vj y
    obtain ⟨hz,kz,az⟩ := rise ex st _ _ (h (prod P R)) o _ ij (Products.ext e r m P R i j x y)
    refine descend inj st.positive f g hi hj (G := G) ⟨g₁,g₂,g₃⟩ vi
      (st.range _ _ _ _ _) ax ay az ?_
    exact degreeZero ab _ _ _ hx hy hz kx ky kz G _ x y _ (by
      intro _ _ _ _ _ _ L B D hl hb hd
      exact E L B D hl hb hd x y)
  constructor
  · intro P k q v x y
    obtain ⟨F,f,E⟩ := external P P k k (fin P k)
    let Δ : C(P.space,(prod P P).space) := ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩
    have hΔ : Set.MapsTo Δ P.sub (prod P P).sub := fun _ hx => Or.inl hx
    obtain ⟨g,hg,pg,_⟩ := maps P _ Δ hΔ
    let δ : C(space P,space P × space P) := ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩
    have square : g.hom = F.comp δ := by
      apply ContinuousMap.ext
      intro z
      rcases (spaceModel P).onto z with rfl|⟨z,rfl⟩
      · exact g.point_eq.trans (f.snd _).symm
      exact (hg z).trans (f.val 0 0 z z).symm
    obtain ⟨i,hi,vi⟩ := chartSmall q
    obtain ⟨j,hj,vj⟩ := chartSmall v
    have ij : Valid (q+v) (i+j) := by unfold Valid at *; omega
    obtain ⟨x,rfl⟩ := (c _ (h P) q i vi).surjective x
    obtain ⟨y,rfl⟩ := (c _ (h P) v j vj).surjective y
    rw [inside P q v i j vi vj ij]
    unfold Products.cup
    rw [chartPull (h := h) ex st k (fin P k) Δ hΔ g pg,square,← composite,
      ← out P P q v i j vi vj ij,E,pullBox]
    change times ν (pb ν (ContinuousMap.id _) _) (pb ν (ContinuousMap.id _) _) = _
    rw [ident,ident]
  · intro P R k l o
    obtain ⟨F,f,E⟩ := external P R k l o
    exact ⟨F,fun x y => f.val 0 0 x y,f.fst,f.snd,E⟩
end IndexGeometry.TOP05.CharacterProducts
