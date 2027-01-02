import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DiagonalRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationRestriction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
open CategoryTheory Opposite
open scoped Simplicial OnePoint
namespace IndexGeometry.TOP05.Diagonal
open PermutationSpec SymmetricSpec DiagonalSpec
variable {R : Sim} {a b c d n : ℕ} {p q : Deg}

@[simp] lemma bl (e : E a c) (f : E b d) (i : Fin a) :
    block e f (Fin.castAdd b i) = Fin.castAdd d (e i) := by simp [block]
@[simp] lemma br (e : E a c) (f : E b d) (i : Fin b) :
    block e f (Fin.natAdd a i) = Fin.natAdd c (f i) := by simp [block]
@[simp] lemma sl (i : Fin b) :
    swapBlocks a b (Fin.castAdd a i) = Fin.natAdd a i := by simp [swapBlocks]
@[simp] lemma sr (i : Fin a) :
    swapBlocks a b (Fin.natAdd b i) = Fin.castAdd b i := by simp [swapBlocks]
@[simp] lemma sh1 (i : Fin a) :
    shuffle a b c d (Fin.castAdd (c+d) (Fin.castAdd b i)) =
    Fin.castAdd (b+d) (Fin.castAdd c i) := by
  simp [shuffle,Equiv.sumSumSumComm]
@[simp] lemma sh2 (i : Fin b) :
    shuffle a b c d (Fin.castAdd (c+d) (Fin.natAdd a i)) =
    Fin.natAdd (a+c) (Fin.castAdd d i) := by
  simp [shuffle,Equiv.sumSumSumComm]
@[simp] lemma sh3 (i : Fin c) :
    shuffle a b c d (Fin.natAdd (a+b) (Fin.castAdd d i)) =
    Fin.castAdd (b+d) (Fin.natAdd a i) := by
  simp [shuffle,Equiv.sumSumSumComm]
@[simp] lemma sh4 (i : Fin d) :
    shuffle a b c d (Fin.natAdd (a+b) (Fin.natAdd c i)) =
    Fin.natAdd (a+c) (Fin.natAdd b i) := by
  simp [shuffle,Equiv.sumSumSumComm]

abbrev A (a b c : ℕ) := finCongr (Nat.add_assoc a b c).symm
lemma al (i : Fin a) : A a b c (Fin.castAdd (b+c) i) =
    Fin.castAdd c (Fin.castAdd b i) := Fin.ext rfl
lemma am (i : Fin b) : A a b c (Fin.natAdd a (Fin.castAdd c i)) =
    Fin.castAdd c (Fin.natAdd a i) := Fin.ext rfl
lemma ar (i : Fin c) : A a b c (Fin.natAdd a (Fin.natAdd b i)) =
    Fin.natAdd (a+b) i := by ext; simp [A,Nat.add_assoc]

section
open OrthogonalSpec ConvolutionSpec IndexGeometry.TOP05.Convolution
private lemma jl (x : OrthogonalSpec.V a) (y : OrthogonalSpec.V b) (i : Fin a) :
    joinV x y (Fin.castAdd b i) = x i := by
  exact congrArg (fun v => v i) (fstJoin x y)
private lemma jr (x : OrthogonalSpec.V a) (y : OrthogonalSpec.V b) (i : Fin b) :
    joinV x y (Fin.natAdd a i) = y i := by
  exact congrArg (fun v => v i) (sndJoin x y)

private lemma sp (e : E a b) (x : OrthogonalSpec.V a) (y : OrthogonalSpec.V b)
    (h : ∀ i, x i = y (e i)) : sends (permutation e) x y := by
  refine ⟨_,rfl,?_⟩
  change 0 + LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x = y
  rw [zero_add]
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  change x (e.symm (e i)) = y (e i)
  exact (congrArg (fun k => x k) (e.symm_apply_apply i)).trans (h i)

private lemma move (e : E a b) (x : OrthogonalSpec.V a) :
    ∃ y, sends (permutation e) x y ∧ ∀ i, x i = y (e i) := by
  let y := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x
  have h (i) : x i = y (e i) := by
    change x i = x (e.symm (e i))
    simp
  exact ⟨y,sp e x y h,h⟩

lemma permBlock (e : E a c) (f : E b d) :
    permutation (DiagonalSpec.block e f) = directSum (permutation e) (permutation f) := by
  apply jext
  intro v
  obtain ⟨x,y,rfl⟩ := decomp v
  obtain ⟨u,hu,eu⟩ := move e x
  obtain ⟨w,hw,ew⟩ := move f y
  refine ⟨_,?_,hu.ds hw⟩
  apply sp
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [bl,jl,jl,eu]
  · rw [br,jr,jr,ew]

lemma permComp (e : E a b) (f : E b c) :
    permutation (e.trans f) = compose (permutation f) (permutation e) := by
  apply jext
  intro x
  obtain ⟨y,h,k⟩ := move e x
  obtain ⟨z,g,l⟩ := move f y
  exact ⟨_,sp _ _ _ (fun i => (k i).trans (l _)),h.comp g⟩

lemma permId : permutation (Equiv.refl (Fin a)) = unit a :=
  jext fun x => ⟨_,sp _ x x (fun _ => rfl),sUnit x⟩
end

abbrev P (R : Sim) {q : Deg} (e : E a b) (y : V R a q) := R.act (perm q e) y
lemma pid (y : V R a q) : P R (Equiv.refl _) y = y := by
  have h : perm q (Equiv.refl (Fin a)) = ⟨_,.identArrow⟩ := by
    apply Subtype.ext
    ext t : 1
    exact permId
  unfold P
  rw [h,R.ident]
lemma pc (e : E a b) (f : E b c) (y : V R a q) :
    P R f (P R e y) = P R (e.trans f) y :=
  (R.comp _ _ _ (fun _ => permComp e f) y).symm
lemma pn (g : p ⟶ q) (e : E a b) (y : V R a p) :
    (R.level b).obj.map g (P R e y) = P R e ((R.level a).obj.map g y) :=
  R.nat g (perm p e) y

variable (r : SymRing R) (x : ClassMap R)
lemma pm (e : E a c) (f : E b d) (y : V R a q) (z : V R b q) :
    r.pair q c d (P R e y) (P R f z) = P R (block e f) (r.pair q a b y z) :=
  r.nat _ _ _ (fun _ => permBlock e f) y z
lemma pl (e : E a c) (y : V R a q) (z : V R b q) :
    r.pair q c b (P R e y) z = P R (block e (Equiv.refl _)) (r.pair q a b y z) := by
  simpa only [pid] using pm r e (Equiv.refl _) y z
lemma pr (f : E b d) (y : V R a q) (z : V R b q) :
    r.pair q a d y (P R f z) = P R (block (Equiv.refl _) f) (r.pair q a b y z) := by
  simpa only [pid] using pm r (Equiv.refl _) f y z
lemma pa (y : V R a q) (z : V R b q) (w : V R c q) :
    r.pair q _ _ (r.pair q a b y z) w =
    P R (A a b c) (r.pair q _ _ y (r.pair q b c z w)) := r.assoc _ _ _ _ _ _ _
lemma ps (y : V R a q) (z : V R b q) :
    r.pair q a b y z = P R (swapBlocks a b) (r.pair q b a z y) := r.comm _ _ _ _ _

lemma rev (e : E a b) (y : V R a q) : P R e.symm (P R e y) = y := by
  rw [pc,Equiv.self_trans_symm,pid]
lemma ua (y : V R a q) (z : V R b q) (w : V R c q) :
    r.pair q _ _ y (r.pair q b c z w) =
    P R (A a b c).symm (r.pair q _ _ (r.pair q a b y z) w) := by
  rw [pa,rev]

lemma il (i : Fin a) : (A a b c).symm (Fin.castAdd c (Fin.castAdd b i)) =
    Fin.castAdd (b+c) i := by rw [← al,Equiv.symm_apply_apply]
lemma im (i : Fin b) : (A a b c).symm (Fin.castAdd c (Fin.natAdd a i)) =
    Fin.natAdd a (Fin.castAdd c i) := by rw [← am,Equiv.symm_apply_apply]
lemma ir (i : Fin c) : (A a b c).symm (Fin.natAdd (a+b) i) =
    Fin.natAdd a (Fin.natAdd b i) := by rw [← ar,Equiv.symm_apply_apply]

local macro "diagonal_slots" : tactic => `(tactic| (
  apply Equiv.ext
  repeat' (apply Fin.addCases)
  all_goals intro i
  all_goals simp only [Equiv.trans_apply,Equiv.refl_apply,bl,br,sl,sr,al,am,ar,il,im,ir,sh1,sh2,sh3,sh4]))

/-- Interchange the middle two factors. The output coordinates are
grouped by stage and spectrum index, respectively. -/
lemma exchange (u : V R a q) (v : V R b q) (w : V R c q) (z : V R d q) :
    r.pair q _ _ (r.pair q _ _ u w) (r.pair q _ _ v z) =
      P R (shuffle a b c d) (r.pair q _ _ (r.pair q _ _ u v) (r.pair q _ _ w z)) := by
  rw [pa,pa r u v,ua r w v,ua r v w,ps r w v,pl,pc,pr,pr,pc,pc,pc]
  congr 1
  diagonal_slots

lemma powNat (g : p ⟶ q) (s : Args n p) :
    (R.level n).obj.map g (power r x p n s) = power r x q n (res g ∘ s) := by
  induction n with
  | zero => exact r.oneNat g
  | succ n ih =>
    simp only [power] at *
    rw [r.simpNat,ih,x.nat]
    rfl

lemma powBase (s : Args n q) (h : ∃ i, bad (s i)) :
    power r x q n s = (R.level n).pt q := by
  obtain ⟨i,h⟩ := h
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change r.pair q n 1 (power r x q n (s ∘ Fin.castSucc)) (x.val q (s (Fin.last n))) = _
    cases i using Fin.lastCases with
    | last => rw [x.base _ _ h,r.right]
    | cast i => rw [ih _ i h,r.left]

lemma powAdd (s : Args (a+b) q) :
    power r x q (a+b) s = r.pair q a b (power r x q a (s ∘ Fin.castAdd b))
      (power r x q b (s ∘ Fin.natAdd a)) := by
  induction b with
  | zero => exact (r.rightUnit _ _ _).symm
  | succ b ih =>
    change r.pair q (a+b) 1 (power r x q (a+b) (s ∘ Fin.castSucc))
      (x.val q (s (Fin.last (a+b)))) =
      r.pair q a (b+1) _ (r.pair q b 1 (power r x q b _) (x.val q _))
    rw [ih,pa]
    have e : A a b 1 = Equiv.refl (Fin (a+(b+1))) := by ext; rfl
    rw [e,pid]
    rfl

def Good (e : E n n) : Prop :=
  ∀ (q : Deg) (s : Args n q), P R e (power r x q n (s ∘ e)) = power r x q n s
lemma goodId (n) : Good r x (Equiv.refl (Fin n)) := fun _ _ => pid _
lemma goodBlock {e : E a a} {f : E b b} (h : Good r x e) (k : Good r x f) :
    Good r x (block e f) := by
  intro q s
  rw [powAdd,powAdd r x s,← pm]
  have l : (s ∘ block e f) ∘ Fin.castAdd b = (s ∘ Fin.castAdd b) ∘ e := by
    funext i; simp
  have t : (s ∘ block e f) ∘ Fin.natAdd a = (s ∘ Fin.natAdd a) ∘ f := by
    funext i; simp
  rw [l,t,h q,k q]

lemma goodTwo : Good r x (swapBlocks 1 1) := by
  intro q s
  rw [powAdd,powAdd r x s,← ps]
  rfl

lemma goodAdj (i : Fin n) : Good r x (Equiv.swap i.castSucc i.succ) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.lastCases with
    | last =>
      have h : Equiv.swap (Fin.last n).castSucc (Fin.last n).succ =
          block (Equiv.refl (Fin n)) (swapBlocks 1 1) := by
        apply Equiv.ext
        intro j
        refine Fin.addCases (m := n) (n := 2) (fun k => ?_) (fun k => ?_) j
        · rw [bl,Equiv.refl_apply,Equiv.swap_apply_of_ne_of_ne] <;> simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ, Fin.val_last] <;> omega
        · rw [br]
          fin_cases k
          · exact Equiv.swap_apply_left _ _
          · exact Equiv.swap_apply_right _ _
      rw [h]
      exact goodBlock r x (goodId r x n) (goodTwo r x)
    | cast i =>
      have h : Equiv.swap i.castSucc.castSucc i.castSucc.succ =
          block (Equiv.swap i.castSucc i.succ) (Equiv.refl (Fin 1)) := by
        apply Equiv.ext
        intro j
        refine Fin.addCases (m := n+1) (n := 1) (fun k => ?_) (fun k => ?_) j
        · rw [bl]
          simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> rfl
        · rw [br,Equiv.refl_apply,Equiv.swap_apply_of_ne_of_ne] <;> simp only [Ne, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_natAdd] <;> omega
      rw [h]
      exact goodBlock r x (ih i) (goodId r x 1)

/-- The iterated central class is equivariant. Adjacent swaps suffice,
and only the transposition of the final two factors needs commutativity. -/
lemma powPerm (e : E a b) (s : Args b q) :
    P R e (power r x q a (s ∘ e)) = power r x q b s := by
  have hab : a = b := by simpa using Fintype.card_congr e
  subst b
  suffices Good r x e from this q s
  clear s
  cases a with
  | zero =>
    rw [Subsingleton.elim e (Equiv.refl _)]
    exact goodId r x _
  | succ n =>
    have h : e ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction h using Submonoid.closure_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact goodAdj r x i
    | one => exact goodId r x _
    | mul e f _ _ he hf =>
      intro t u
      change P R (f.trans e) (power r x t _ ((u ∘ e) ∘ f)) = _
      rw [← pc,hf t,he t]

section
open OrthogonalSpec ConvolutionSpec IndexGeometry.TOP05.Convolution
open scoped unitInterval
/-- Compare the front suspension in the indexing category with right
multiplication by the suspension of the unit. -/
lemma rotateStep (t : I) : circle n t =
    compose (permutation (finRotate (n+1))) (directSum (unit n) (circle 0 t)) := by
  unfold circle
  split
  · rename_i h
    let u := (orderIsoIooNegOneOne ℝ).symm ⟨_,h⟩
    apply jext
    intro v
    have h1 := (sUnit v).ds (sSome (standard 0 u) 0)
    rw [show joinV v (0 : OrthogonalSpec.V 0) = v from joinZero _ _] at h1
    refine ⟨_,sSome (standard n u) v,h1.comp (sp _ _ _ ?_)⟩
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [finRotate_last,show Fin.last n = Fin.natAdd n (0 : Fin 1) from rfl,jr]
      simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner]
    | cast i =>
      rw [show i.castSucc = Fin.castAdd 1 i from rfl,jl]
      rw [show finRotate (n+1) (Fin.castAdd 1 i) = i.succ from finRotate_of_lt i.isLt]
      simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single]
  · rw [dsInfR,compose_infty]

lemma stepPair (s : Edge q) (y : DiagonalSpec.V R n q) :
    R.act ⟨_,.susp s⟩ y = P R (finRotate (n+1)) (r.pair q n 1 y (susp r q s)) := by
  let k : Arrow q (n+0) (n+1) := ⟨_,.sum (.identArrow (n := n)) (.susp (n := 0) s)
    (Enriched.dsC.comp (continuous_const.prodMk (step 0 s).continuous))⟩
  have h := r.nat (⟨_,.identArrow⟩ : Arrow q n n) (⟨_,.susp s⟩ : Arrow q 0 1)
    k (fun _ => rfl) y (r.one q)
  rw [R.ident,r.rightUnit] at h
  unfold susp P
  rw [h]
  exact R.comp k _ _ (fun t => rotateStep (time s t)) y
end

abbrev Lv := DiagonalSpec.Level
def action (e : E a b) (y : Lv R a p) : Lv R b p where
  ev q f s := P R (block e e) (y.ev q f (s ∘ e))
  base q f s h := by
    obtain ⟨i,hi⟩ := h
    have h' : ∃ j, bad ((s ∘ e) j) := ⟨e.symm i,by simpa using hi⟩
    rw [y.base _ _ _ h']
    exact R.base _
  nat f g s := by rw [pn,y.nat]; rfl

def mul (y : Lv R a p) (z : Lv R b p) : Lv R (a+b) p where
  ev q f s := P R (shuffle a a b b)
    (r.pair q _ _ (y.ev q f (s ∘ Fin.castAdd b)) (z.ev q f (s ∘ Fin.natAdd a)))
  base q f s h := by
    obtain ⟨i,hi⟩ := h
    cases i using Fin.addCases with
    | left i => rw [y.base _ _ _ ⟨i,hi⟩,r.left]; exact R.base _
    | right i => rw [z.base _ _ _ ⟨i,hi⟩,r.right]; exact R.base _
  nat f g s := by rw [pn,r.simpNat,y.nat,z.nat]; rfl

def loc (y : V R a p) : Lv R a p where
  ev q f s := r.pair q a a (power r x q a s) ((R.level a).obj.map f y)
  base q f s h := by rw [powBase r x s h,r.left]
  nat f g s := by rw [r.simpNat,powNat,Functor.map_comp]; rfl

def data : Data R where
  act := action
  mul := mul r
  loc := loc r x
  one q := loc r x (r.one q)
  unit q s := loc r x (susp r q s)

lemma equiv (e : E a c) (f : E b d) (y : Lv R a p) (z : Lv R b p) :
    mul r (action e y) (action f z) = action (block e f) (mul r y z) := by
  ext q g s
  dsimp only [mul,action]
  have l : (s ∘ block e f) ∘ Fin.castAdd b = (s ∘ Fin.castAdd d) ∘ e := by
    funext i; simp
  have t : (s ∘ block e f) ∘ Fin.natAdd a = (s ∘ Fin.natAdd c) ∘ f := by
    funext i; simp
  rw [l,t,pm,pc,pc]
  congr 1
  diagonal_slots

lemma switch (y : Lv R a p) (z : Lv R b p) :
    mul r y z = action (swapBlocks a b) (mul r z y) := by
  ext q g s
  dsimp only [mul,action]
  have l : (s ∘ swapBlocks a b) ∘ Fin.castAdd a = s ∘ Fin.natAdd a := by
    funext i; simp
  have t : (s ∘ swapBlocks a b) ∘ Fin.natAdd b = s ∘ Fin.castAdd b := by
    funext i; simp
  rw [l,t,ps,pc,pc]
  congr 1
  diagonal_slots

lemma assoc (y : Lv R a p) (z : Lv R b p) (w : Lv R c p) :
    mul r (mul r y z) w = action (A a b c) (mul r y (mul r z w)) := by
  ext q g s
  dsimp only [mul,action]
  have l : (s ∘ A a b c) ∘ Fin.castAdd (b+c) = (s ∘ Fin.castAdd c) ∘ Fin.castAdd b := by
    funext i; simp only [Function.comp_apply,al]
  have m : ((s ∘ A a b c) ∘ Fin.natAdd a) ∘ Fin.castAdd c =
      (s ∘ Fin.castAdd c) ∘ Fin.natAdd a := by
    funext i; simp only [Function.comp_apply,am]
  have t : ((s ∘ A a b c) ∘ Fin.natAdd a) ∘ Fin.natAdd b = s ∘ Fin.natAdd (a+b) := by
    funext i; simp only [Function.comp_apply,ar]
  rw [l,m,t,pl,pr,pa,pc,pc,pc,pc]
  congr 1
  diagonal_slots

lemma rightUnit (y : Lv R a p) : mul r y (loc r x (r.one p)) = y := by
  ext q g s
  dsimp only [mul,loc]
  have h : shuffle a a 0 0 = Equiv.refl (Fin (a+a)) := by
    apply Equiv.ext
    intro i
    refine Fin.addCases (m := a) (n := a) (fun j => ?_) (fun j => ?_) i
    · exact sh1 (a := a) (b := a) (c := 0) (d := 0) j
    · exact sh2 (a := a) (b := a) (c := 0) (d := 0) j
  rw [r.oneNat,r.rightUnit,h]
  exact (pid (R := R) (r.pair q (a+a) 0 (y.ev q g s) (r.one q))).trans (r.rightUnit _ _ _)

lemma locAct (e : E a b) (y : V R a p) :
    loc r x (P R e y) = action e (loc r x y) := by
  ext q f s
  dsimp only [loc,action]
  rw [pn,← pm,powPerm]

lemma locMul (y : V R a p) (z : V R b p) :
    loc r x (r.pair p a b y z) = mul r (loc r x y) (loc r x z) := by
  ext q f s
  dsimp only [loc,mul]
  rw [r.simpNat,powAdd,exchange]

lemma locNat (f : p ⟶ q) (y : V R a p) :
    rest f (loc r x y) = loc r x ((R.level a).obj.map f y) := by
  ext t g s
  dsimp only [rest,loc]
  rw [Functor.map_comp]; rfl
lemma locPt (a p) : loc r x ((R.level a).pt p) = pt R a p := by
  ext q f s
  dsimp only [loc,pt]
  rw [Based.nat,r.right]

open PermutationRestriction.Realize

theorem laws : Laws r x (data r x) where
  restId y := by ext; simp [rest]
  restComp f g y := by ext; simp [rest]
  action := by intros; rfl
  product := by intros; rfl
  formula := by intros; rfl
  id := by
    intro a p y
    ext q f s
    dsimp only [data,action]
    have h : block (Equiv.refl (Fin a)) (Equiv.refl (Fin a)) = Equiv.refl _ := by diagonal_slots
    rw [h,pid]; rfl
  comp := by
    intro a b c p e f y
    ext q g s
    dsimp only [data,action]
    rw [pc]
    have h : (block e e).trans (block f f) = block (e.trans f) (e.trans f) := by diagonal_slots
    rw [h]; rfl
  actNat := by intros; rfl
  actPt := by
    intro a b p e
    ext q g s
    exact R.base _
  mulNat := by intros; rfl
  left := by
    intro a b p y
    ext q g s
    dsimp only [data,mul,pt]
    rw [r.left]
    exact R.base _
  right := by
    intro a b p y
    ext q g s
    dsimp only [data,mul,pt]
    rw [r.right]
    exact R.base _
  equiv := equiv r
  oneNat := by
    intro p q f
    dsimp only [data]
    rw [locNat,r.oneNat]
  rightUnit := rightUnit r x
  leftUnit := by
    intro a p y
    dsimp only [data]
    rw [switch,rightUnit]
  assoc := assoc r
  switch := switch r
  unitNat := by
    intro p q f s
    dsimp only [data,susp]
    rw [locNat,R.nat,step_nat,r.oneNat]
  ends := by
    intro p i
    dsimp only [data,susp,endpt]
    rw [step_end,R.zero,locPt]
  locNat := locNat r x
  locPt := locPt r x
  locAct := locAct r x
  locMul := locMul r x
  locOne := by intros; rfl
  locUnit := by intros; rfl
  stepMap := by
    intro a p s y
    dsimp only [data]
    rw [stepPair r,locAct,locMul]

theorem localization : DiagonalSpec.result :=
  fun _ r x => ⟨data r x,laws r x⟩

end IndexGeometry.TOP05.Diagonal
