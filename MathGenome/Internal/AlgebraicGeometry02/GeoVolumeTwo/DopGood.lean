import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DOP01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopGood
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.DopGood
open GeoVolumeTwo.Differential DOP01
set_option backward.isDefEq.respectTransparency false
variable {X : Space} {L : LeftModule X} {B C U V W : X.left.Opens}
  {F H : Steps L} {i j : ℤ} {P Q : Op X U}

lemma restrictOp (h : V ≤ U) (a : orderLE i P) : orderLE i (res h P) :=
  fRes (m := (i+1).toNat) h a

lemma zeroOp : orderLE i (0 : Op X U) := fZero _
lemma valid (a : orderLE i P) : P ∈ operators X U :=
  ⟨i.toNat, fNat.mpr (fMono (m := (i+1).toNat) a (by omega))⟩

lemma prodOp (a : orderLE i P) (b : orderLE j Q) :
    orderLE (i+j) (P*Q) ∧ orderLE (i+j-1) (P*Q-Q*P) := by
  by_cases hi : i < 0
  · have e : DOP01.F 0 P := by simpa [orderLE,DOP01.F,show (i+1).toNat = 0 by omega] using a
    rw [f0 e, zero_mul, mul_zero, sub_self]
    exact ⟨zeroOp,zeroOp⟩
  by_cases hj : j < 0
  · have e : DOP01.F 0 Q := by simpa [orderLE,DOP01.F,show (j+1).toNat = 0 by omega] using b
    rw [f0 e, zero_mul, mul_zero, sub_self]
    exact ⟨zeroOp,zeroOp⟩
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
  rw [← Nat.cast_add]
  exact ⟨fNat.mpr (fProd (fNat.mp a) (fNat.mp b)), fPrev.mpr (fLie (fNat.mp a) (fNat.mp b))⟩

def restriction (h : V ≤ U) : Op X U →+* Op X V where
  toFun := res h
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl

lemma rest_comp (h : V ≤ U) (k : W ≤ V) (s : Sections L U) :
    rest L k (rest L h s) = rest L (k.trans h) s := by
  unfold rest
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma rest_self (s : Sections L U) : rest L le_rfl s = s := by
  unfold rest
  change L.M.presheaf.map (𝟙 _) s = s
  rw [L.M.presheaf.map_id]
  rfl

lemma indexBound {n : ℕ} (a : Fin n → ℤ) :
    ∃ c : ℤ, 0 ≤ c ∧ ∀ i, a i ≤ c := by
  obtain ⟨c,hc⟩ := (Set.finite_range a).bddAbove
  exact ⟨max 0 c,le_max_left ..,fun i => (hc (Set.mem_range_self i)).trans (le_max_right ..)⟩

lemma shift (f : Good F B) (g : Good H C) {x : X.left} (hx : x ∈ B ⊓ C) :
    ∃ U, U ≤ B ⊓ C ∧ x ∈ U ∧ ∃ c : ℤ, 0 ≤ c ∧ Bound F H U c := by
  obtain ⟨A,ha,xa,n,d,v,_,gen⟩ := f.2.1 x hx.1
  obtain ⟨D,hd,xd,l,low⟩ := f.1.2.2.2.2.1 x hx.1
  let U := (A ⊓ D) ⊓ C
  have ua : U ≤ A := inf_le_left.trans inf_le_left
  have ud : U ≤ D := inf_le_left.trans inf_le_right
  have uc : U ≤ C := inf_le_right
  have ub := ua.trans ha
  choose b hb using fun i => g.1.2.2.2.1 U uc (rest L ua (v i))
  obtain ⟨c,hc,bc⟩ := indexBound (fun i => b i - d i)
  refine ⟨U,le_inf ub uc,⟨⟨xa,xd⟩,hx.2⟩,c,hc,?_⟩
  suffices ∀ r : ℕ, ∀ t : ℤ, t ≤ l+r → ∀ V, V ≤ U → F V t ≤ H V (t+c) from
    fun V h t => this (t-l).toNat t (by omega) V h
  intro r
  induction r with
  | zero =>
    intro t ht V h
    exact (f.1.1 V (h.trans ub) (show t ≤ l by omega)).trans
      ((low V (h.trans ud)).le.trans bot_le)
  | succ r ih =>
    intro t ht V h s hs
    apply g.1.2.2.1 V (h.trans uc)
    intro y hy
    obtain ⟨W,k,hy',a,oa,err⟩ := gen V (h.trans ua) t s hs y hy
    have w := k.trans h
    refine ⟨W,k,hy',?_⟩
    have he := ih (t-1) (by omega) W w err
    have mono := g.1.1 W (w.trans uc)
    apply (H W (t+c)).sub_mem_iff_left _ |>.mp
    · exact mono (show t-1+c ≤ t+c by omega) he
    · apply Submodule.sum_mem
      intro i _
      have e := g.1.2.1 U uc _ _ (hb i) W w
      rw [rest_comp] at e
      have z := g.1.2.2.2.2.2 W (w.trans uc) (t-d i) _ (a i) (oa i) _ e
      exact mono (show t-d i+b i ≤ t+c by have := bc i; omega) z


lemma bounds (f : Good F B) (g : Good H C) {x : X.left} (hx : x ∈ B ⊓ C) :
    ∃ U, U ≤ B ⊓ C ∧ x ∈ U ∧ ∃ c : ℤ, 0 ≤ c ∧ Bound F H U c ∧ Bound H F U c := by
  obtain ⟨A,ha,xa,a,pa,fa⟩ := shift f g hx
  obtain ⟨D,hd,xd,b,pb,gb⟩ := shift g f (x := x) ⟨hx.2,hx.1⟩
  refine ⟨A ⊓ D,inf_le_left.trans ha,⟨xa,xd⟩,a+b,by omega,?_,?_⟩
  · intro V h j
    have k := h.trans inf_le_left
    exact (fa V k j).trans (g.1.1 V (k.trans (ha.trans inf_le_right)) (by omega))
  · intro V h j
    have k := h.trans inf_le_right
    exact (gb V k j).trans (f.1.1 V (k.trans (hd.trans inf_le_right)) (by omega))

lemma oneOp : orderLE 0 (1 : Op X U) := by
  have e : mult (X := X) (U := U) 1 = 1 := by
    funext V
    ext s
    change X.left.presheaf.map _ 1 * s = s
    rw [map_one,one_mul]
  rw [← e]
  exact fMult _

lemma powerOp (a : orderLE i P) (r : ℕ) : orderLE (r*i) (P^r) := by
  induction r with
  | zero => simpa using (oneOp (X := X) (U := U))
  | succ r ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (prodOp ih a).1

lemma powerDrop (p : orderLE i P) (f : Kills F i P) (r : ℕ) (h : V ≤ U)
    (j : ℤ) (s : Sections L V) (hs : s ∈ F V j) :
    L.act (res h (P^r)) s ∈ F V (r*i+j-r) := by
  change L.act (restriction h (P^r)) s ∈ _
  induction r with
  | zero =>
    rw [pow_zero,map_one,Nat.cast_zero,zero_mul,zero_add,sub_zero]
    have e : mult (X := X) (U := V) 1 = 1 := by
      funext W
      ext z
      change X.left.presheaf.map _ 1 * z = z
      rw [map_one,one_mul]
    rw [← e,L.functions,one_smul]
    exact hs
  | succ r ih =>
    rw [pow_succ',map_mul,L.comp (restriction h P) (restriction h (P^r)) (valid (restrictOp h p)) (valid (restrictOp h (powerOp p r)))]
    rw [show (↑(r+1) : ℤ)*i+j-↑(r+1) = i+(r*i+j-r)-1 by push_cast; ring]
    exact f V h _ _ ih

lemma transfer (f : Good F B) (g : Good H C) {x : X.left} (hx : x ∈ B ⊓ C)
    (p : orderLE i P) (rad : Radical F x i P) : Radical H x i P := by
  obtain ⟨D,hd,xd,c,hc,fh,hf⟩ := bounds f g hx
  obtain ⟨A,ha,xa,r,hr,k⟩ := rad
  let n := (2*c).toNat + 1
  refine ⟨A ⊓ D,inf_le_left.trans ha,⟨xa,xd⟩,r*n,Nat.mul_pos hr (Nat.succ_pos _),?_⟩
  intro V h j s hs
  have vd := h.trans inf_le_right
  have va := h.trans inf_le_left
  have z := fh V vd _ (powerDrop (powerOp (restrictOp ha p) r) k n va _ s (hf V vd _ hs))
  rw [← pow_mul, show res va (res ha P ^ (r*n)) = restriction va (res ha P ^ (r*n)) from rfl,
    map_pow] at z
  change L.act (restriction h (_ ^ _)) s ∈ _
  rw [map_pow]
  apply g.1.1 V (vd.trans (hd.trans inf_le_right)) _ z
  rw [Nat.cast_mul, ← mul_assoc, mul_comm (n : ℤ) (r : ℤ)]
  unfold n
  omega

theorem comparison : Specs.GeoVolumeTwo.DopGood.comparison := by
  intro X _ L F H B C f g x hx
  exact ⟨bounds f g hx,fun _ _ _ _ _ p =>
    ⟨transfer f g hx p,transfer g f ⟨hx.2,hx.1⟩ p⟩⟩


lemma commuteDrop (f : Compatible F B) (u : U ≤ B)
    (p : orderLE i P) (q : orderLE j Q) {t : ℤ} {s : Sections L U}
    (hs : s ∈ F U t) (hp : L.act P s ∈ F U (i+t-1)) :
    L.act P (L.act Q s) ∈ F U (i+(j+t)-1) := by
  have a := f.2.2.2.2.2 U u _ _ _ (prodOp p q).2 _ hs
  have b := f.2.2.2.2.2 U u _ _ _ q _ hp
  rw [show i+j-1+t = i+(j+t)-1 by omega] at a
  rw [show j+(i+t-1) = i+(j+t)-1 by omega] at b
  have e := L.add (P*Q-Q*P) (Q*P) (valid (prodOp p q).2) (valid (prodOp q p).1)
  rw [sub_add_cancel,L.comp _ _ (valid p) (valid q),L.comp _ _ (valid q) (valid p)] at e
  change (L.act P * L.act Q) s ∈ _
  rw [e]
  exact Submodule.add_mem _ a b

lemma killGenerators (f : Compatible F B) (u : U ≤ B)
    {n : ℕ} {d : Fin n → ℤ} {v : Fin n → Sections L U}
    (hv : ∀ l, v l ∈ F U (d l)) (gen : Generates (associatedGraded F) d v)
    (k : V ≤ U) {R : Op X V} (p : orderLE i R)
    (hp : ∀ l, L.act R (rest L k (v l)) ∈ F V (i+d l-1)) : Kills F i R := by
  intro W h t s hs
  apply f.2.2.1 W ((h.trans k).trans u)
  intro x hx
  obtain ⟨Z,a,xz,b,ob,err⟩ := gen W (h.trans k) t s hs x hx
  have z := a.trans h
  have zu := z.trans k
  have zb := zu.trans u
  refine ⟨Z,a,xz,?_⟩
  unfold rest
  rw [L.natural _ _ (valid (restrictOp h p))]
  have pr := restrictOp z p
  have e := f.2.2.2.2.2 Z zb i (t-1) _ pr _ err
  rw [map_sub,map_sum, show i+(t-1) = i+t-1 by omega] at e
  apply (Submodule.sub_mem_iff_left _ _).mp e
  apply Submodule.sum_mem
  intro l _
  have m := f.2.1 V (k.trans u) _ _ (hp l) Z z
  unfold rest at m
  rw [L.natural _ _ (valid p)] at m
  change L.act (res z R) (rest L z (rest L k (v l))) ∈ _ at m
  rw [rest_comp] at m
  have y := commuteDrop f zb pr (show orderLE (t-d l) (b l) from ob l)
    (f.2.1 U u _ _ (hv l) Z zu) m
  rw [sub_add_cancel] at y
  exact y

universe u
variable {K : Type u} [Field K] {p : SymbolPoint X K}

lemma avoid (f : Good F B) (xp : p.x ∈ B) (no : p ∉ symbolSupport F B K) :
    ∃ U, U ≤ B ∧ ∃ h : p.x ∈ U, ∃ i, ∃ R : Op X U,
      orderLE i R ∧ p.eval h i R ≠ 0 ∧ Kills F i R := by
  classical
  obtain ⟨A,ha,xa,n,d,v,hv,gen⟩ := f.2.1 p.x xp
  have aux (s : Finset (Fin n)) :
      ∃ U, ∃ k : U ≤ A, ∃ h : p.x ∈ U, ∃ i, ∃ R : Op X U,
        orderLE i R ∧ p.eval h i R ≠ 0 ∧
        ∀ l ∈ s, L.act R (rest L k (v l)) ∈ F U (i+d l-1) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨A,le_rfl,xa,0,1,oneOp,by rw [p.one]; exact one_ne_zero,by simp⟩
    | @insert l s _ ih =>
      obtain ⟨D,k,xd,i,R,pr,er,hr⟩ := ih
      have ex : ¬ ∀ V (a : V ≤ A) (h : p.x ∈ V) j (Q : Op X V), orderLE j Q →
          L.act Q (rest L a (v l)) ∈ F V (j+d l-1) → p.eval h j Q = 0 :=
        fun e => no ⟨A,ha,xa,d l,v l,hv l,e⟩
      push Not at ex
      obtain ⟨E,b,xe,j,Q,pq,hq,eq⟩ := ex
      let Z := D ⊓ E
      have zd : Z ≤ D := inf_le_left
      have ze : Z ≤ E := inf_le_right
      have za := zd.trans k
      have zb := za.trans ha
      have xz : p.x ∈ Z := ⟨xd,xe⟩
      have r := restrictOp zd pr
      have q := restrictOp ze pq
      refine ⟨Z,za,xz,i+j,_,(prodOp r q).1,?_,?_⟩
      · rw [p.mul _ _ _ _ _ r q,p.natural _ _ _ _ pr,p.natural _ _ _ _ pq]
        exact mul_ne_zero er eq
      intro m hm
      rw [L.comp _ _ (valid r) (valid q)]
      rcases Finset.mem_insert.mp hm with e|e
      · subst m
        have y := f.1.2.1 E (b.trans ha) _ _ hq Z ze
        unfold rest at y
        rw [L.natural _ _ (valid pq)] at y
        change L.act (res ze Q) (rest L ze (rest L b (v l))) ∈ _ at y
        rw [rest_comp] at y
        rw [show i+j+d l-1 = i+(j+d l-1) by omega]
        exact f.1.2.2.2.2.2 Z zb _ _ _ r _ y
      · have y := f.1.2.1 D (k.trans ha) _ _ (hr m e) Z zd
        unfold rest at y
        rw [L.natural _ _ (valid pr)] at y
        change L.act (res zd R) (rest L zd (rest L k (v m))) ∈ _ at y
        rw [rest_comp] at y
        rw [add_assoc]
        exact commuteDrop f.1 zb r q (f.1.2.1 A ha (d m) _ (hv m) Z za) y
  obtain ⟨D,k,xd,i,R,pr,er,hr⟩ := aux Finset.univ
  exact ⟨D,k.trans ha,xd,i,R,pr,er,killGenerators f.1 ha hv gen k pr fun l => hr l (Finset.mem_univ _)⟩


lemma evalPow (h : p.x ∈ U) (a : orderLE i P) (r : ℕ) :
    p.eval h (r*i) (P^r) = (p.eval h i P)^r := by
  induction r with
  | zero => simp [p.one]
  | succ r ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul,p.mul _ _ _ _ _ (powerOp a r) a,ih]

lemma vanish (f : Good F B) (xp : p.x ∈ B) (h : p.x ∈ U) (a : orderLE i P)
    (k : Kills F i P) (mem : p ∈ characteristic L K) : p.eval h i P = 0 := by
  obtain ⟨C,H,g,D,dc,xd,t,s,hs,z⟩ := mem
  have rad : Radical F p.x i P := by
    refine ⟨U,le_rfl,h,1,by decide,?_⟩
    rw [pow_one,Nat.cast_one,one_mul]
    exact k
  obtain ⟨A,b,xa,r,_,kill⟩ := transfer f g (x := p.x) ⟨xp,dc xd⟩ a rad
  have ad : A ⊓ D ≤ D := inf_le_right
  have aa : A ⊓ D ≤ A := inf_le_left
  have e := z _ ad ⟨xa,xd⟩ _ _ (restrictOp aa (powerOp (restrictOp b a) r))
    (kill _ aa _ _ (g.1.2.1 D (by assumption) t s hs _ ad))
  rw [p.natural _ _ _ _ (powerOp (restrictOp b a) r),evalPow _ (restrictOp b a),
    p.natural _ _ _ _ a] at e
  exact eq_zero_of_pow_eq_zero e

theorem supportOfExistence (ex : Specs.GeoVolumeTwo.DopGood.existence) :
    Specs.GeoVolumeTwo.DopGood.support.{u} := by
  intro X sm L coh K inst
  constructor
  · intro B F f
    ext p
    constructor
    · intro m
      refine ⟨?_,B,F,f,m⟩
      obtain ⟨U,h,hx,_⟩ := m
      exact h hx
    · rintro ⟨hx,hp⟩
      by_contra hn
      obtain ⟨U,_,h,i,P,a,e,k⟩ := avoid f hx hn
      exact e (vanish f hx h a k hp)
  · intro p hn
    obtain ⟨B,x,F,f,_⟩ := ex X sm L coh p.x
    obtain ⟨U,h,hx,i,P,a,e,k⟩ := avoid f x (p := p) (fun m => hn ⟨B,F,f,m⟩)
    exact ⟨U,hx,i,P,a,e,fun q m y => vanish f (h y) y a k m⟩


variable {n : ℕ} {v : Fin n → Sections L B}
def expression (v : Fin n → Sections L B) (h : U ≤ B) (j : ℤ) (s : Sections L U) : Prop :=
  ∃ a : Fin n → Op X U, (∀ i, orderLE j (a i)) ∧ s = ∑ i, L.act (a i) (rest L h (v i))

lemma exprRest (h : U ≤ B) (k : V ≤ U) {s : Sections L U} (a : expression v h j s) :
    expression v (k.trans h) j (rest L k s) := by
  obtain ⟨b,ob,rfl⟩ := a
  refine ⟨fun i => res k (b i),fun i => restrictOp k (ob i),?_⟩
  unfold rest
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [L.natural _ _ (valid (ob i))]
  exact congrArg _ (rest_comp h k (v i))

lemma exprAct (h : U ≤ B) {s : Sections L U} (a : expression v h j s)
    (p : orderLE i P) : expression v h (i+j) (L.act P s) := by
  obtain ⟨b,ob,rfl⟩ := a
  refine ⟨fun l => P*b l,fun l => (prodOp p (ob l)).1,?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [L.comp _ _ (valid p) (valid (ob l))]
  rfl

lemma actZero (s : Sections L U) : L.act (0 : Op X U) s = 0 := by
  have z := valid (zeroOp (X := X) (U := U) (i := 0))
  have e := L.add 0 0 z z
  rw [zero_add] at e
  rw [show L.act (0 : Op X U) = 0 from (add_left_cancel (e.symm.trans (add_zero _).symm))]
  rfl

def generated (v : Fin n → Sections L B) : Steps L := fun U j =>
  { carrier := {s | ∀ h : U ≤ B, ∀ x ∈ U, ∃ V, ∃ k : V ≤ U, x ∈ V ∧
      expression v (k.trans h) j (rest L k s)}
    zero_mem' := by
      intro h x hx
      refine ⟨U,le_rfl,hx,fun _ => 0,fun _ => zeroOp,?_⟩
      simp [rest_self,actZero]
    add_mem' := by
      intro s t a b h x hx
      obtain ⟨D,k,xd,e⟩ := a h x hx
      obtain ⟨E,l,xe,g⟩ := b h x hx
      have zd : D ⊓ E ≤ D := inf_le_left
      have ze : D ⊓ E ≤ E := inf_le_right
      have m := exprRest _ zd e
      have r := exprRest _ ze g
      rw [rest_comp] at m r
      obtain ⟨c,oc,ec⟩ := m
      obtain ⟨d,od,ed⟩ := r
      refine ⟨D ⊓ E,zd.trans k,⟨xd,xe⟩,fun i => c i+d i,
        fun i => (fBin (m := (j+1).toNat) (oc i) (od i)).2,?_⟩
      rw [show rest L (zd.trans k) (s+t) = rest L (zd.trans k) s + rest L (ze.trans l) t
        by unfold rest; rw [map_add],ec,ed,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [L.add _ _ (valid (oc i)) (valid (od i))]
      rfl
    smul_mem' := by
      intro a s m h x hx
      obtain ⟨D,k,xd,e⟩ := m h x hx
      refine ⟨D,k,xd,?_⟩
      have r := exprAct _ e (show orderLE 0 (mult (X.left.presheaf.map (homOfLE k).op a)) from fMult _)
      rw [zero_add,L.functions] at r
      unfold rest
      rw [Scheme.Modules.map_smul]
      exact r }

lemma genMono (h : U ≤ B) : Monotone (generated v U) := by
  intro i j ij s m g x hx
  obtain ⟨D,k,xd,a,oa,e⟩ := m h x hx
  exact ⟨D,k,xd,a,fun l => fMono (m := (i+1).toNat) (n := (j+1).toNat) (oa l) (by omega),e⟩

lemma genRest (h : U ≤ B) (k : V ≤ U) {s : Sections L U} (m : s ∈ generated v U j) :
    rest L k s ∈ generated v V j := by
  intro g x hx
  obtain ⟨D,l,xd,e⟩ := m h x (k hx)
  have zd : D ⊓ V ≤ D := inf_le_left
  refine ⟨D ⊓ V,inf_le_right,⟨xd,hx⟩,?_⟩
  have r := exprRest _ zd e
  rw [rest_comp] at r ⊢
  exact r

lemma genLocal (h : U ≤ B) {s : Sections L U}
    (m : ∀ x ∈ U, ∃ V, ∃ k : V ≤ U, x ∈ V ∧ rest L k s ∈ generated v V j) :
    s ∈ generated v U j := by
  intro g x hx
  obtain ⟨D,k,xd,e⟩ := m x hx
  obtain ⟨E,l,xe,r⟩ := e (k.trans h) x xd
  rw [rest_comp] at r
  exact ⟨E,l.trans k,xe,r⟩



lemma genLow (h : U ≤ B) : generated v U (-1) = ⊥ := by
  classical
  apply le_bot_iff.mp
  intro s m
  rw [Submodule.mem_bot]
  choose D k xd e using fun x : U => m h x x.property
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_,L.M.isSheaf⟩ D U (fun x => homOfLE (k x)) ?_ s 0 ?_
  · intro y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y,hy⟩,xd ⟨y,hy⟩⟩
  · intro x
    obtain ⟨a,oa,eq⟩ := e x
    have az (l) : a l = 0 := f0 (oa l)
    change rest L (k x) s = rest L (k x) 0
    rw [eq]
    simp [az,actZero,rest]

lemma genExhaust (sm : SmoothVariety X) (gen : Generates (ordinary L) (fun _ => 0) v)
    (h : U ≤ B) (s : Sections L U) : ∃ j, s ∈ generated v U j := by
  classical
  have := sm.2.2.1
  have := sm.2.2.2
  have : CompactSpace X.left := ⟨QuasiCompact.isCompact_preimage (f := X.hom) Set.univ isOpen_univ isCompact_univ⟩
  have : AlgebraicGeometry.IsNoetherian X.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian X.hom }
  have loc (x : U) : ∃ D, ∃ k : D ≤ U, x.val ∈ D ∧
      ∃ j, expression v (k.trans h) j (rest L k s) := by
    obtain ⟨D,k,xd,a,oa,e⟩ := gen U h 0 s trivial x x.property
    choose b hb using (show ∀ l, ∃ m : ℕ, orderLE m (a l) from oa)
    obtain ⟨c,_,bc⟩ := indexBound fun l => b l
    refine ⟨D,k,xd,c,a,fun l => fMono (m := (↑(b l)+1 : ℤ).toNat)
      (n := (c+1).toNat) (hb l) (by have := bc l; omega),sub_eq_zero.mp e⟩
  choose D k xd j m using loc
  obtain ⟨t,ht⟩ := (TopologicalSpace.NoetherianSpace.isCompact (U : Set X.left)).elim_finite_subcover
    (fun x => (D x : Set X.left)) (fun x => (D x).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,xd ⟨x,hx⟩⟩)
  obtain ⟨c,hc⟩ := (t.finite_toSet.image j).bddAbove
  refine ⟨c,?_⟩
  intro g y hy
  obtain ⟨x,xt,yx⟩ := Set.mem_iUnion₂.mp (ht hy)
  obtain ⟨a,oa,e⟩ := m x
  have b : j x ≤ c := hc ⟨x,xt,rfl⟩
  exact ⟨D x,k x,yx,a,fun l => fMono (m := (j x+1).toNat) (n := (c+1).toNat)
    (oa l) (by omega),e⟩

lemma genCompatible (sm : SmoothVariety X) (gen : Generates (ordinary L) (fun _ => 0) v) :
    Compatible (generated v) B := by
  refine ⟨fun _ h => genMono h,fun _ h _ _ e _ k => genRest h k e,
    fun _ h _ _ => genLocal h,fun _ h => genExhaust sm gen h,
    fun x hx => ⟨B,le_rfl,hx,-1,fun _ h => genLow h⟩,?_⟩
  intro U h i j P p s m g x hx
  obtain ⟨D,k,xd,e⟩ := m h x hx
  refine ⟨D,k,xd,?_⟩
  unfold rest
  rw [L.natural _ _ (valid p)]
  exact exprAct _ e (restrictOp k p)

lemma genVec (v : Fin n → Sections L B) (l : Fin n) : v l ∈ generated v B 0 := by
  intro h x hx
  refine ⟨B,le_rfl,hx,fun i => if i = l then 1 else 0,?_,?_⟩
  · intro i
    dsimp
    split
    · exact oneOp
    · exact zeroOp
  · rw [Finset.sum_eq_single l]
    · simp only [ite_true,rest_self]
      have e : mult (X := X) (U := B) 1 = 1 := by
        funext W
        ext z
        change X.left.presheaf.map _ 1 * z = z
        rw [map_one,one_mul]
      rw [← e,L.functions,one_smul]
    · intro i _ hi
      simp [hi,actZero]
    · simp

lemma genGraded (v : Fin n → Sections L B) :
    Generates (associatedGraded (generated v)) (fun _ => 0) v := by
  intro U h t s hs x hx
  obtain ⟨V,k,xv,a,oa,e⟩ := (show s ∈ generated v U t from hs) h x hx
  refine ⟨V,k,xv,a,by simpa [associatedGraded] using oa,?_⟩
  rw [e,sub_self]
  exact Submodule.zero_mem _






open MvPolynomial
variable {m : ℕ} {D : Fin n → Op X U}
def mu (U : X.left.Opens) : R X U →+* Op X U where
  toFun := mult
  map_zero' := by funext W; ext z; change rs W.property 0 * z = 0; simp
  map_one' := by funext W; ext z; change rs W.property 1 * z = z; simp
  map_add' a b := by
    funext W; ext z
    change rs W.property (a+b)*z = rs W.property a*z + rs W.property b*z
    rw [map_add,add_mul]
  map_mul' a b := by
    funext W; ext z
    change rs W.property (a*b)*z = rs W.property a*(rs W.property b*z)
    rw [map_mul,mul_assoc]

abbrev Pol (n : ℕ) (X : Space) (U : X.left.Opens) := MvPolynomial (Fin n) (R X U)
def wt (a : Fin n →₀ ℕ) : ℤ := total a
def slice (D : Fin n → Op X U) (t : ℤ) : Pol n X U →+ Op X U :=
  { toFun := fun p => (AddMonoidAlgebra.coeff p).sum fun a f =>
      if wt a = t then mu U f * powerWord D a else 0
    map_zero' := by simp
    map_add' := by
      intro p q
      rw [AddMonoidAlgebra.coeff_add]
      apply Finsupp.sum_add_index'
      · intro a; simp
      · intro a f g
        split <;> simp [add_mul] }

lemma sliceMono (a : Fin n →₀ ℕ) (f : R X U) :
    slice D i (monomial a f) = if wt a = i then mu U f * powerWord D a else 0 := by
  change (Finsupp.single a f).sum (fun b g => if wt b = i then mu U g * powerWord D b else 0) = _
  rw [Finsupp.sum_single_index]
  simp

lemma sliceOrd (hd : frame D) (p : Pol n X U) : orderLE i (slice D i p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q a b =>
    rw [map_add]
    exact (fBin (m := (i+1).toNat) a b).2
  | monomial a f =>
    rw [sliceMono]
    split
    · next e =>
      subst i
      have z := (prodOp (show orderLE 0 (mu U f) from fMult _) (fNat.mpr (fPow hd a))).1
      rw [zero_add] at z
      exact z
    · exact zeroOp



def Represents (D : Fin n → Op X U) (i : ℤ) (P : Op X U) (p : Pol n X U) : Prop :=
  ∀ j (q : Pol n X U), orderLE (j-1) (slice D j (q*p) - slice D (j-i) q * P)

lemma representsMono (hd : frame D) (a : Fin n →₀ ℕ) (f : R X U) :
    Represents D (wt a) (mu U f * powerWord D a) (monomial a f) := by
  intro j q
  induction q using MvPolynomial.induction_on' with
  | add p q ap aq =>
    rw [add_mul,map_add,map_add,add_mul,add_sub_add_comm]
    exact (fBin (m := (j-1+1).toNat) ap aq).2
  | monomial b g =>
    rw [monomial_mul_monomial,sliceMono,sliceMono]
    have e : wt (b+a) = wt b + wt a := by simp [wt,total,Finset.sum_add_distrib]
    simp only [e,← eq_sub_iff_add_eq]
    split
    · next h =>
      rw [← eq_sub_iff_add_eq.mp h]
      have z := (rulesThm hd).1 b a g f
      rw [Nat.cast_add] at z
      have r := (fBin (m := (wt b+wt a-1+1).toNat) zeroOp z).1
      rw [zero_sub,neg_sub] at r
      exact r
    · rw [zero_mul,sub_self]; exact zeroOp

lemma represents (hd : gradedFrame D) (a : orderLE i P) :
    ∃ p, Represents D i P p := by
  by_cases hi : i < 0
  · have e : DOP01.F 0 P := by simpa [orderLE,DOP01.F,show (i+1).toNat = 0 by omega] using a
    refine ⟨0,fun j q => ?_⟩
    rw [f0 e,mul_zero,map_zero,mul_zero,sub_self]
    exact zeroOp
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  obtain ⟨c,⟨hc,low⟩,_⟩ := hd.2.2 m P a
  let b (l : Fin n → ℕ) := Finsupp.equivFunOnFinite.symm l
  have eb (l) : ⇑(b l) = l := Finsupp.equivFunOnFinite.apply_symm_apply l
  refine ⟨∑ l ∈ c.support, monomial (b l) (c l),fun j q => ?_⟩
  have z : orderLE (j-1) (slice D j (q * ∑ l ∈ c.support, monomial (b l) (c l)) -
      slice D (j-m) q * act D c) := by
    unfold act Finsupp.sum
    rw [Finset.mul_sum,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply fSum (m := (j-1+1).toNat)
    intro l hl
    have r := representsMono hd.1 (b l) (c l) j q
    unfold wt at r
    rw [eb,hc l hl] at r
    exact r
  have w := (prodOp (sliceOrd (i := j-m) hd.1 q) low).1
  rw [show j-m+(m-1 : ℤ) = j-1 by omega] at w
  have r := (fBin (m := (j-1+1).toNat) z w).1
  rw [mul_sub,sub_sub_sub_cancel_right] at r
  exact r

lemma finiteSpan {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [_root_.IsNoetherian A M] (s : Set M) :
    ∃ r : ℕ, ∃ b : Fin r → M, (∀ l, b l ∈ s) ∧ ∀ x ∈ s, ∃ c : Fin r → A,
      ∑ l, c l • b l = x := by
  classical
  obtain ⟨t,ht,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) s).mp
    (IsNoetherian.noetherian _)
  let b := fun i => ((Fintype.equivFin t).symm i).val
  refine ⟨_,b,fun i => ht (Subtype.property _),fun x hx =>
    (Submodule.mem_span_range_iff_exists_fun A).mp ?_⟩
  have h : Set.range b = (t : Set M) := by
    ext y
    exact ⟨by rintro ⟨i,rfl⟩; exact Subtype.property _,fun hy =>
      ⟨Fintype.equivFin t ⟨y,hy⟩,by simp [b]⟩⟩
  rw [h,← e]
  exact Submodule.subset_span hx


lemma finiteSymbols (hd : gradedFrame D) [IsNoetherianRing (R X U)]
    (d : Fin m → ℤ) (S : ℤ → (Fin m → Op X U) → Prop)
    (hS : ∀ t a, S t a → ∀ l, orderLE (t-d l) (a l)) :
    ∃ r : ℕ, ∃ e : Fin r → ℤ, ∃ b : Fin r → Fin m → Op X U,
      (∀ j, S (e j) (b j)) ∧ ∀ t a, S t a → ∃ c : Fin r → Op X U,
      (∀ j, orderLE (t-e j) (c j)) ∧
      ∀ l, orderLE (t-d l-1) (a l - ∑ j, c j * b j l) := by
  classical
  let T : Set (Fin m → Pol n X U) := {p | ∃ t a, S t a ∧
    ∀ l, Represents D (t-d l) (a l) (p l)}
  obtain ⟨r,w,hw,span⟩ := finiteSpan (A := Pol n X U) T
  choose e b hb rep using (show ∀ j, ∃ t a, S t a ∧
    ∀ l, Represents D (t-d l) (a l) (w j l) from hw)
  refine ⟨r,e,b,hb,?_⟩
  intro t a ha
  choose p hp using fun l => represents hd (hS t a ha l)
  obtain ⟨q,hq⟩ := span p ⟨t,a,ha,hp⟩
  refine ⟨fun j => slice D (t-e j) (q j),fun j => sliceOrd hd.1 _,?_⟩
  intro l
  have z := hp l (t-d l) 1
  have one : slice D 0 1 = 1 := by
    rw [one_def,sliceMono]
    simp [wt,total,powerZero]
  rw [one_mul,sub_self,one,one_mul] at z
  have wq : ∑ j, q j * w j l = p l := by
    rw [← hq,Finset.sum_apply]; rfl
  have h := fSum (m := (t-d l-1+1).toNat) Finset.univ
    (fun j => slice D (t-d l) (q j * w j l) - slice D (t-e j) (q j) * b j l)
    (fun j _ => by
      have a' := rep j l (t-d l) (q j)
      rw [show t-d l-(e j-d l) = t-e j by omega] at a'
      exact a')
  rw [Finset.sum_sub_distrib,← map_sum,wq] at h
  have y := (fBin h z).1
  rw [sub_sub_sub_cancel_left] at y
  exact y




open Filter Specs.GeoVolumeTwo.DopParts

abbrev basic (f : R X U) := X.left.basicOpen f
abbrev incB (f : R X U) : basic f ≤ U := X.left.basicOpen_le f

lemma clearCoeff (hu : IsAffineOpen U) (f : R X U) (a : R X (basic f)) :
    ∀ᶠ r : ℕ in atTop, ∃ b : R X U, rs (incB f) b = rs (incB f) f ^ r * a := by
  have := hu.isLocalization_basicOpen f
  obtain ⟨k,b,e⟩ := IsLocalization.Away.surj f a
  change a * rs (incB f) f ^ k = rs (incB f) b at e
  filter_upwards [eventually_ge_atTop k] with r hr
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  exact ⟨b*f^s,by rw [map_mul,map_pow,← e,pow_add]; ring⟩

lemma killCoeff (hu : IsAffineOpen U) (f a : R X U) (ha : rs (incB f) a = 0) :
    ∀ᶠ r : ℕ in atTop, f^r*a = 0 := by
  have := hu.isLocalization_basicOpen f
  obtain ⟨k,e⟩ := IsLocalization.Away.exists_of_eq (S := R X (basic f)) f
    (a := a) (b := 0) (by rw [map_zero]; exact ha)
  rw [mul_zero] at e
  filter_upwards [eventually_ge_atTop k] with r hr
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [add_comm,pow_add,mul_assoc,e,mul_zero]

lemma unitB (hu : IsAffineOpen U) (f : R X U) : IsUnit (rs (incB f) f) := by
  have := hu.isLocalization_basicOpen f
  exact IsLocalization.Away.algebraMap_isUnit f (S := R X (basic f))

lemma resMu (h : V ≤ U) (a : R X U) : restriction h (mu U a) = mu V (rs h a) := by
  funext W
  ext z
  change rs (W.property.trans h) a * z = rs W.property (rs h a) * z
  rw [transRs]

lemma muOrd (a : R X U) (p : orderLE i P) : orderLE i (mu U a * P) := by
  simpa only [zero_add] using (prodOp (show orderLE 0 (mu U a) from fMult _) p).1

lemma muValid (a : R X U) (p : P ∈ operators X U) : mu U a * P ∈ operators X U := by
  obtain ⟨i,hi⟩ := p
  exact ⟨i,muOrd a hi⟩

lemma clearOp (hu : IsAffineOpen U) (hd : frame D) (f : R X U)
    (hn : normal (fun i => res (incB f) (D i))) {T : Op X (basic f)}
    (ht : T ∈ operators X (basic f)) :
    ∀ᶠ r : ℕ in atTop, ∃ A : Op X U, A ∈ operators X U ∧
      res (incB f) A = mu _ (rs (incB f) f ^ r) * T := by
  classical
  obtain ⟨k,hk⟩ := ht
  obtain ⟨c,⟨hc,rfl⟩,_⟩ := (hn k T).mp hk
  filter_upwards [(eventually_all_finset c.support).mpr (fun a _ => clearCoeff hu f (c a))] with r hr
  choose! b hb using hr
  refine ⟨∑ a ∈ c.support, mu U (b a) * powerWord D a,⟨k,?_⟩,?_⟩
  · apply fNat.mpr
    apply fSum
    intro a ha
    exact fMono (fNat.mp (muOrd (b a) (fNat.mpr (fPow hd a)))) (Nat.succ_le_succ (hc a ha))
  · change restriction (incB f) (∑ a ∈ c.support, mu U (b a) * powerWord D a) = _
    unfold act Finsupp.sum
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [map_mul,resMu,hb a ha,map_mul,mul_assoc]
    simp only [powerWord,map_list_prod,List.map_ofFn,Function.comp_def,map_pow]
    rfl

variable {g : Poly n →+* R X U}

lemma lowerOrder (hu : IsAffineOpen U) (hd : frame D) (hp : partialFrame g D)
    (hn : normal D) (f : R X U) (p : P ∈ operators X U)
    (e : orderLE i (res (incB f) P)) :
    ∀ᶠ r : ℕ in atTop, orderLE i (mu U (f^r) * P) := by
  classical
  obtain ⟨k,hk⟩ := p
  obtain ⟨c,⟨hc,rfl⟩,_⟩ := (hn k P).mp hk
  let := sectionAlgebra X U
  have aux (a : Fin n → ℕ) : ∀ᶠ r : ℕ in atTop, (i+1).toNat ≤ total a → f^r*c a = 0 := by
    by_cases h : (i+1).toNat ≤ total a
    · have z := probeNat g hk.1 (incB f) a
      rw [probeAct hd hp,probeLow _ (m := (i+1).toNat) e a h,map_mul] at z
      have w := ((facUnit (R X U) a).map (rs (incB f))).mul_left_inj.mp
        (z.trans (zero_mul _).symm)
      exact (killCoeff hu f _ w).mono fun _ he _ => he
    · exact Eventually.of_forall fun _ ha => (h ha).elim
  filter_upwards [(eventually_all_finset c.support).mpr (fun a _ => aux a)] with r hr
  unfold act Finsupp.sum
  rw [Finset.mul_sum]
  apply fSum (m := (i+1).toNat)
  intro a ha
  change DOP01.F _ (mu U _ * (mu U (c a) * _))
  rw [← mul_assoc,← map_mul]
  rcases le_or_gt (i+1).toNat (total a) with h|h
  · rw [hr a ha h,map_zero,zero_mul]; exact fZero _
  · exact fMono (fNat.mp (muOrd _ (fNat.mpr (fPow hd a)))) h



lemma opMul (p : P ∈ operators X U) (q : Q ∈ operators X U) : P*Q ∈ operators X U := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  exact valid (prodOp a b).1

lemma opSumAt (t : Finset (Fin n)) {a : Fin n → Op X U} (ha : ∀ l, a l ∈ operators X U) :
    ∑ l ∈ t, a l ∈ operators X U := by
  choose b hb using (show ∀ l, ∃ i : ℕ, orderLE i (a l) from ha)
  obtain ⟨c,_,hc⟩ := indexBound fun l => b l
  exact valid (i := c) (fSum (m := (c+1).toNat) _ _ fun l _ =>
    fMono (fNat.mp (hb l)) (by have := hc l; omega))

lemma actSum {a : Fin n → Op X U} (ha : ∀ l, a l ∈ operators X U)
    (s : Sections L U) : L.act (∑ l, a l) s = ∑ l, L.act (a l) s := by
  classical
  suffices ∀ t : Finset (Fin n), L.act (∑ l ∈ t, a l) s = ∑ l ∈ t, L.act (a l) s from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [actZero]
  | insert l t h ih =>
    have b : ∑ i ∈ t, a i ∈ operators X U := by
      exact opSumAt t ha
    rw [Finset.sum_insert h,Finset.sum_insert h,L.add _ _ (ha l) b]
    exact congrArg (L.act (a l) s + ·) ih

def Rel (v : Fin n → Sections L B) (h : U ≤ B) (a : Fin n → Op X U) : Prop :=
  (∀ l, a l ∈ operators X U) ∧ ∑ l, L.act (a l) (rest L h (v l)) = 0

lemma relRest {a : Fin n → Op X U} {h : U ≤ B} (e : Rel v h a) (k : V ≤ U) :
    Rel v (k.trans h) (fun l => res k (a l)) := by
  refine ⟨fun l => ?_,?_⟩
  · obtain ⟨i,p⟩ := e.1 l
    exact ⟨i,restrictOp k p⟩
  · have r := congrArg (rest L k) e.2
    unfold rest at r
    rw [map_sum,map_zero] at r
    refine Eq.trans (Finset.sum_congr rfl ?_) r
    intro l _
    rw [L.natural _ _ (e.1 l)]
    exact congrArg _ (rest_comp h k (v l)).symm

lemma relCombo {h : U ≤ B} {a : Fin m → Fin n → Op X U} {c : Fin m → Op X U}
    (ha : ∀ j, Rel v h (a j)) (hc : ∀ j, c j ∈ operators X U) :
    Rel v h (fun l => ∑ j, c j * a j l) := by
  have b (l j) := opMul (hc j) ((ha j).1 l)
  refine ⟨fun l => opSumAt _ (b l),?_⟩
  simp only [actSum (b _)]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp only [L.comp _ _ (hc j) ((ha j).1 _)]
  change ∑ l, L.act (c j) (L.act (a j l) (rest L h (v l))) = 0
  rw [← map_sum,(ha j).2,map_zero]

lemma relScale {h : U ≤ B} {a : Fin n → Op X U} (ha : Rel v h a) (f : R X U) :
    Rel v h (fun l => mu U f * a l) := by
  have z := valid (show orderLE 0 (mu U f) from fMult _)
  refine ⟨fun l => muValid f (ha.1 l),?_⟩
  simp only [L.comp _ _ z (ha.1 _)]
  change ∑ l, L.act (mu U f) (L.act (a l) (rest L h (v l))) = 0
  rw [← map_sum,ha.2,map_zero]


def BRel (v : Fin n → Sections L B) (h : U ≤ B) (d : Fin n → ℤ)
    (t : ℤ) (a : Fin n → Op X U) : Prop :=
  Rel v h a ∧ ∀ l, orderLE (t-d l) (a l)

lemma extendCombo {r : ℕ} {h : U ≤ B} (hu : IsAffineOpen U)
    (hd : frame D) (hp : partialFrame g D) (hn : normal D)
    (f : R X U) (hn' : normal (fun i => res (incB f) (D i)))
    {d : Fin m → ℤ} {t : ℤ} {w : Fin m → Sections L B}
    {a : Fin m → Op X (basic f)} {b : Fin r → Fin m → Op X U}
    {c : Fin r → Op X (basic f)}
    (hb : ∀ j, Rel w h (b j)) (hc : ∀ j, c j ∈ operators X (basic f))
    (e : ∀ l, a l = ∑ j, c j * res (incB f) (b j l))
    (o : ∀ l, orderLE (t-d l) (a l)) :
    ∃ A, BRel w h d t A ∧ ∃ u : R X (basic f), ∀ l, a l = mu _ u * res (incB f) (A l) := by
  classical
  obtain ⟨k,hk⟩ := (eventually_all.mpr fun j => clearOp hu hd f hn' (hc j)).exists
  choose C hv he using hk
  let T := fun l => ∑ j, C j * b j l
  have ht : Rel w h T := relCombo hb hv
  let z := rs (incB f) f
  have rt (l) : restriction (incB f) (T l) = mu _ (z^k) * a l := by
    unfold T
    rw [map_sum,e l,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,← mul_assoc]
    exact congrArg (· * res (incB f) (b j l)) (he j)
  have ot (l) : orderLE (t-d l) (res (incB f) (T l)) := by
    change orderLE _ (restriction (incB f) (T l))
    rw [rt]
    exact muOrd _ (o l)
  obtain ⟨s,hs⟩ := (eventually_all.mpr fun l =>
    lowerOrder hu hd hp hn f (ht.1 l) (ot l)).exists
  obtain ⟨u,eu⟩ := (((unitB hu f).pow s).mul ((unitB hu f).pow k)).exists_left_inv
  refine ⟨_,⟨relScale ht (f^s),hs⟩,u,?_⟩
  intro l
  change a l = mu _ u * restriction (incB f) (mu U (f^s) * T l)
  rw [map_mul,resMu,map_pow,rt,← mul_assoc (mu _ (_ ^ _)),← map_mul,← mul_assoc,← map_mul,eu,map_one,one_mul]

lemma chartAround (sm : SmoothVariety X) {x : X.left} (hx : x ∈ U) :
    ∃ V, V ≤ U ∧ x ∈ V ∧ ∃ n g, chart X V n g := by
  obtain ⟨A,xa,n,g,hg⟩ := (DOP01.symbols X sm).1 x
  obtain ⟨f,hf,xf⟩ := hg.1.exists_basicOpen_le ⟨x,hx⟩ xa
  exact ⟨_,hf,xf,n,_,subChart hg (incB f) (hg.1.basicOpen f)⟩


lemma boundedKernel (sm : SmoothVariety X) (coh : Coherent L)
    (d : Fin m → ℤ) (w : Fin m → Sections L B) (x : X.left) (hx : x ∈ B) :
    ∃ U, ∃ h : U ≤ B, x ∈ U ∧ ∃ r : ℕ, ∃ e : Fin r → ℤ,
    ∃ b : Fin r → Fin m → Op X U,
      (∀ j, BRel w h d (e j) (b j)) ∧
      ∀ W (k : W ≤ U) t a, BRel w (k.trans h) d t a →
        ∀ y ∈ W, ∃ Z, ∃ l : Z ≤ W, y ∈ Z ∧ ∃ c : Fin r → Op X Z,
          (∀ j, orderLE (t-e j) (c j)) ∧
          ∀ i, orderLE (t-d i-1) (res l (a i) - ∑ j, c j * res (l.trans k) (b j i)) := by
  classical
  obtain ⟨E,eb,xe,s,_,u,hu,span⟩ := coh.2 B le_top m d w (fun _ => trivial) x hx
  obtain ⟨A,ae,xa,n,g,hg⟩ := chartAround sm xe
  obtain ⟨D,⟨hp,hd⟩,_⟩ := (DOP01.symbols X sm).2 A n g (.inl hg)
  have hdA : normal D ∧ gradedFrame D := hd A le_rfl
  have := sm.2.2.1
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherianRing (R X A) := IsLocallyNoetherian.component_noetherian (X := X.left) ⟨A,hg.1⟩
  have ab := ae.trans eb
  obtain ⟨r,e,b,hb,gen⟩ := finiteSymbols hdA.2 d (BRel w ab d) (fun _ _ h => h.2)
  refine ⟨A,ab,xa,r,e,b,hb,?_⟩
  intro W k t a ha y hy
  obtain ⟨Y,l,yY,c,hc,ec⟩ := span W (k.trans ae) t a ha.1 y hy
  obtain ⟨f,fY,yf⟩ := hg.1.exists_basicOpen_le ⟨y,yY⟩ (k (l yY))
  have fw := fY.trans l
  let b' := fun j i => res ae (u j i)
  have hb' (j) : Rel w ab (b' j) := relRest (show Rel w eb (u j) from hu j) ae
  have hc' (j) : res fY (c j) ∈ operators X (basic f) := by
    obtain ⟨i,p⟩ := (show c j ∈ operators X Y from hc j)
    exact ⟨i,restrictOp fY p⟩
  have ec' (i) : res fw (a i) = ∑ j, res fY (c j) * res (incB f) (b' j i) := by
    have z := congrArg (restriction fY) (sub_eq_zero.mp (show
      res l (a i) - ∑ j, c j * res (l.trans (k.trans ae)) (u j i) = 0 from ec i))
    rw [map_sum] at z
    simp only [map_mul] at z
    exact z
  obtain ⟨T,hT,z,hz⟩ := extendCombo (d := d) (t := t) hg.1 hdA.2.1 hp hdA.1 f
    (hd _ (incB f)).1 hb' hc' ec' (fun i => restrictOp fw (ha.2 i))
  obtain ⟨q,hq,eq⟩ := gen t T hT
  refine ⟨_,fw,yf,fun j => mu _ z * res (incB f) (q j),
    fun j => muOrd _ (restrictOp _ (hq j)),?_⟩
  intro i
  have low := muOrd z (restrictOp (incB f) (eq i))
  change orderLE _ (mu _ z * restriction (incB f) (T i - ∑ j, q j * b j i)) at low
  rw [map_sub,map_sum,mul_sub,Finset.mul_sum] at low
  simp only [map_mul,← mul_assoc] at low
  rw [hz i]
  exact low



variable {d : Fin m → ℤ} {w : Fin m → Sections L U}

def combined (v : Fin n → Sections L B) (h : U ≤ B) (w : Fin m → Sections L U) :=
  Fin.append w (fun j => -rest L h (v j))

lemma sumCombined (h : U ≤ B) (k : V ≤ U) (a : Fin (m+n) → Op X V) :
    ∑ i, L.act (a i) (rest L k (combined v h w i)) =
    (∑ i, L.act (a (Fin.castAdd n i)) (rest L k (w i))) -
    ∑ j, L.act (a (Fin.natAdd m j)) (rest L (k.trans h) (v j)) := by
  rw [Fin.sum_univ_add]
  have neg (s : Sections L U) : rest L k (-s) = -rest L k s := by unfold rest; rw [map_neg]
  simp only [combined,Fin.append_left,Fin.append_right,neg,rest_comp,map_neg,Finset.sum_neg_distrib,
    sub_eq_add_neg]

lemma projectRel (h : U ≤ B) (k : V ≤ U) {t : ℤ} {a : Fin (m+n) → Op X V}
    (ha : BRel (combined v h w) k (Fin.append d (fun _ => 1)) t a) :
    Relation (associatedGraded (generated v)) d w k t (fun i => a (Fin.castAdd n i)) := by
  constructor
  · intro i
    simpa only [Fin.append_left,associatedGraded] using ha.2 (Fin.castAdd n i)
  · have e := ha.1.2
    rw [sumCombined,sub_eq_zero] at e
    change (∑ i, L.act (a (Fin.castAdd n i)) (rest L k (w i))) ∈ generated v V (t-1)
    intro g x hx
    refine ⟨V,le_rfl,hx,fun j => a (Fin.natAdd m j),?_,?_⟩
    · intro j
      simpa only [Fin.append_right] using ha.2 (Fin.natAdd m j)
    · rw [rest_self]
      exact e

lemma liftRel (h : U ≤ B) (k : V ≤ U) {t : ℤ} {a : Fin m → Op X V}
    (ha : Relation (associatedGraded (generated v)) d w k t a) (y : X.left) (hy : y ∈ V) :
    ∃ Z, ∃ l : Z ≤ V, y ∈ Z ∧ ∃ b : Fin n → Op X Z,
      BRel (combined v h w) (l.trans k) (Fin.append d (fun _ => 1)) t
        (Fin.append (fun i => res l (a i)) b) := by
  have e : (∑ i, L.act (a i) (rest L k (w i))) ∈ generated v V (t-1) := ha.2
  obtain ⟨Z,l,yz,b,ob,eq⟩ := e (k.trans h) y hy
  have oa (i) : orderLE (t-d i) (a i) := ha.1 i
  have ord (i : Fin (m+n)) : orderLE (t-Fin.append d (fun _ => 1) i)
      (Fin.append (fun j => res l (a j)) b i) := by
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using restrictOp l (oa i)
    | right j => simpa only [Fin.append_right] using ob j
  refine ⟨Z,l,yz,b,⟨fun i => valid (ord i),?_⟩,ord⟩
  rw [sumCombined,sub_eq_zero]
  simp only [Fin.append_left,Fin.append_right]
  refine Eq.trans ?_ eq
  unfold rest
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [L.natural _ _ (valid (oa i))]
  exact congrArg _ (rest_comp k l (w i)).symm

lemma genKernel (sm : SmoothVariety X) (coh : Coherent L) (h : U ≤ B)
    (v : Fin n → Sections L B) (d : Fin m → ℤ) (w : Fin m → Sections L U) :
    FiniteKernel (associatedGraded (generated v)) d w := by
  intro x hx
  obtain ⟨A,k,xa,r,e,b,hb,span⟩ := boundedKernel sm coh (Fin.append d (fun _ => 1))
    (combined v h w) x hx
  refine ⟨A,k,xa,r,e,fun j i => b j (Fin.castAdd n i),fun j => projectRel h k (hb j),?_⟩
  intro W l t a ha y hy
  obtain ⟨Z,g,yz,u,hu⟩ := liftRel h (l.trans k) ha y hy
  obtain ⟨D,p,yd,c,hc,eq⟩ := span Z (g.trans l) t _ hu y yz
  refine ⟨D,p.trans g,yd,c,hc,?_⟩
  intro i
  have z := eq (Fin.castAdd n i)
  simp only [Fin.append_left] at z
  exact z

theorem existence : Specs.GeoVolumeTwo.DopGood.existence := by
  intro X sm L coh x
  obtain ⟨B,_,hx,n,d,v,_,hv⟩ := coh.1 x (show x ∈ (⊤ : X.left.Opens) from trivial)
  have gen : Generates (ordinary L) (fun _ => 0) v := by
    intro V h t s hs y hy
    exact hv V h t s hs y hy
  refine ⟨B,hx,generated v,⟨genCompatible sm gen,?_,?_⟩,n,v,?_⟩
  · exact fun y hy => ⟨B,le_rfl,hy,n,fun _ => 0,v,genVec v,genGraded v⟩
  · exact fun _ h _ d w _ => genKernel sm coh h v d w
  · intro U h j s
    exact ⟨fun e => e h, fun e _ => e⟩

theorem support : Specs.GeoVolumeTwo.DopGood.support.{u} := supportOfExistence existence
end GeoVolumeTwo.DopGood


