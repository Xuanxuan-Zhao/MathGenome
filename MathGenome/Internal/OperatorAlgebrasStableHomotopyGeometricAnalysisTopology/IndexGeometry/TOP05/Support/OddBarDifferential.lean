import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddBarDifferential
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Products
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Module.End

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
namespace IndexGeometry.TOP05.UniversalOddUpperBound
open UniversalHomologySpec
namespace Expansion
variable {p n : ℕ} {R : Type*} [Ring R] (L T : Word → R)

def value (l : List Word) := (l.map L).prod

lemma cons (a : Word) (l : List Word) : value L (a::l) = L a * value L l := by
  simp [value]

variable (cross : ∀ a b, T a * L b = (-1 : R) ^ (degree p n a * degree p n b) * (L b * T a))
include cross

lemma move (a : Word) (l : List Word) :
    T a * value L l = (-1 : R) ^ (degree p n a * total p n l) * (value L l * T a) := by
  induction l with
  | nil => simp [value,total]
  | cons b l ih =>
    have h : total p n (b::l) = degree p n b + total p n l := rfl
    rw [cons,h,Nat.mul_add,pow_add,← mul_assoc,cross,mul_assoc,mul_assoc,ih,
      ← mul_assoc (L b),(Commute.neg_one_left (L b)).pow_left _ |>.eq.symm]
    simp only [mul_assoc]

lemma expand (l : List Word) :
    value (fun a => L a + T a) l =
      ((Cobar.splits p n l).map fun (u,v,e) =>
        (-1 : R)^e * (value L u * value T v)).sum := by
  induction l with
  | nil => simp [Cobar.splits,value]
  | cons a l ih =>
    rw [cons,ih,Cobar.splits,List.map_flatMap]
    generalize Cobar.splits p n l = s
    induction s with
    | nil => simp
    | cons t s hs =>
      rcases t with ⟨u,v,e⟩
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.sum_append,
        List.map_nil,List.sum_nil,add_zero]
      rw [mul_add,hs]
      congr 1
      rw [add_mul,cons,cons,← mul_assoc (L a),← mul_assoc (T a),
        ((Commute.neg_one_left (L a)).pow_left e).eq.symm,
        ((Commute.neg_one_left (T a)).pow_left e).eq.symm,
        mul_assoc,mul_assoc _ (T a),mul_assoc (T a) (value L u) (value T v) |>.symm]
      rw [move L T cross,pow_add]
      simp only [mul_assoc]

end Expansion
end IndexGeometry.TOP05.UniversalOddUpperBound
namespace IndexGeometry.TOP05.UniversalOddUpperBound
open UniversalHomologySpec
namespace Cobar
variable {p n d : ℕ}

lemma split_sublists {l a b : List Word} {e : ℕ} (h : (a,b,e) ∈ splits p n l) :
    a.Sublist l ∧ b.Sublist l ∧ total p n a + total p n b = total p n l := by
  induction l generalizing a b e with
  | nil =>
    simp [splits] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [total]
  | cons w l ih =>
    rw [splits,List.mem_flatMap] at h
    obtain ⟨⟨u,v,k⟩,hu,h⟩ := h
    obtain ⟨ha,hb,ht⟩ := ih hu
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · refine ⟨ha.cons_cons _,hb.cons _,?_⟩
      simp only [total,List.map_cons,List.sum_cons] at *
      omega
    · refine ⟨ha.cons _,hb.cons_cons _,?_⟩
      simp only [total,List.map_cons,List.sum_cons] at *
      omega

lemma pack_sublist (m : Monomial p n d) (a : List Word) (ha : a.Sublist m.val)
    (hne : a ≠ []) :
    ∃ u : Slot p n, pack p n a = some u ∧ u.1 = total p n a ∧ u.2.val = a := by
  have h : a ≠ [] ∧ (∀ w ∈ a, admissible p w ∧ strict p n w) ∧ a.Pairwise (ordered p n) :=
    ⟨hne,fun w hw => m.property.2.1 w (ha.subset hw),m.property.2.2.1.sublist ha⟩
  rw [pack,dite_eq_left h]
  exact ⟨_,rfl,rfl,rfl⟩

end Cobar
end IndexGeometry.TOP05.UniversalOddUpperBound
namespace IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
/- Left multiplication on ℤ ⊕ (⨁ i, D i) gives a faithful representation
   of the graded product. The extra summand supplies a test vector for
   injectivity even though reduced cohomology has no chosen unit. -/
namespace Reg
set_option backward.isDefEq.respectTransparency false
variable {D : ℕ → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module ℤ (D i)]
  (b : ∀ i j, D i →ₗ[ℤ] D j →ₗ[ℤ] D (i+j))
abbrev Carrier (D : ℕ → Type*) [∀ i, AddCommGroup (D i)] := ℤ × DirectSum ℕ D
abbrev R (D : ℕ → Type*) [∀ i, AddCommGroup (D i)] := AddMonoid.End (Carrier D)

def actL {i} (a : D i) : DirectSum ℕ D →+ DirectSum ℕ D :=
  DirectSum.toAddMonoid fun j =>
    (DirectSum.of D (i+j)).comp (b i j a).toAddMonoidHom

def op {i} (a : D i) : R D where
  toFun v := (0, v.1 • DirectSum.of D i a + actL b a v.2)
  map_zero' := by simp
  map_add' := by intros; simp [add_smul, add_add_add_comm]

lemma test {i} (a : D i) : op b a (1,0) = (0,DirectSum.of D i a) := by
  change (0, (1 : ℤ) • _ + actL b a 0) = _
  simp

lemma gen {i j} (a : D i) (y : D j) :
    op b a (0,DirectSum.of D j y) = (0,DirectSum.of D (i+j) (b i j a y)) := by
  change (0, (0 : ℤ) • _ + actL b a _) = _
  simp [actL]

lemma inj (i) : Function.Injective (fun a : D i => op b a) := by
  intro a a' h
  have e := DFunLike.congr_fun h (1,0)
  rw [test,test] at e
  exact DirectSum.of_injective i (congrArg Prod.snd e)

omit [∀ i, Module ℤ (D i)] in
lemma extR {f g : R D} (h : f (1,0) = g (1,0))
    (k : ∀ j (y : D j), f (0,DirectSum.of D j y) = g (0,DirectSum.of D j y)) : f = g := by
  have e : f.comp (AddMonoidHom.inr ℤ (DirectSum ℕ D)) =
      g.comp (AddMonoidHom.inr ℤ (DirectSum ℕ D)) := DirectSum.addHom_ext k
  apply AddMonoidHom.ext
  rintro ⟨m,v⟩
  have hv : f (0,v) = g (0,v) := DFunLike.congr_fun e v
  change (f : Carrier D →+ Carrier D) (m,v) = (g : Carrier D →+ Carrier D) (m,v)
  rw [show (m,v) = m • ((1,0) : Carrier D) + (0,v) by simp, map_add,map_add,
    map_zsmul,map_zsmul,h,hv]

def emb (i) : D i →+ R D where
  toFun := op b
  map_zero' := by apply extR <;> intros <;> simp [test,gen]
  map_add' := by
    intro a y
    have h (v : Carrier D) : (op b a + op b y) v = op b a v + op b y v := rfl
    apply extR <;> intros <;> simp [h,test,gen,Prod.mk_add_mk]

lemma mul (ha : ∀ i j k a y z,
    DirectSum.of D (i+j+k) (b _ _ (b i j a y) z) =
    DirectSum.of D (i+(j+k)) (b _ _ a (b j k y z)))
    {i j} (a : D i) (y : D j) :
    emb b (i+j) (b i j a y) = emb b i a * emb b j y := by
  change op b _ = op b _ * op b _
  have h (v : Carrier D) : (op b a * op b y) v = op b a (op b y v) := rfl
  apply extR
  · rw [h,test,test,gen]
  · intro k z
    rw [h,gen,gen,gen,ha]
end Reg
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
open JointGeometry.Spectra.Specs SmashSpec Cobar
open private val_injective cup_pull pull_grade from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarEvaluation
open OrdinaryProducts
variable {p n i j k : ℕ} {X Y : BasedSpace.{0}}

private lemma cast_rep {l : ℕ} (e : i = l)
    (a : (RC (pt X) (ZMod p)).cycles (i : ℤ)) :
    ∃ a' : (RC (pt X) (ZMod p)).cycles (l : ℤ),
      rVal (pt X) _ l a' = shiftCo e (rVal (pt X) _ i a) ∧
      rClass (pt X) _ l a' = regrade e (rClass (pt X) _ i a) := by
  subst l
  exact ⟨a,rfl,rfl⟩

variable (b : Cups p (pt X))

lemma cup_assoc (hb : IsCup b) (a : H X (ZMod p) i) (y : H X (ZMod p) j)
    (z : H X (ZMod p) k) :
    regrade (Nat.add_assoc i j k) (b _ _ (b _ _ a y) z) = b _ _ a (b _ _ y z) := by
  obtain ⟨u,rfl⟩ := RelativeLaws.reps (pt X) (ZMod p) i a
  obtain ⟨v,rfl⟩ := RelativeLaws.reps (pt X) (ZMod p) j y
  obtain ⟨w,rfl⟩ := RelativeLaws.reps (pt X) (ZMod p) k z
  obtain ⟨s,hs,es⟩ := hb i j u v
  obtain ⟨t,ht,et⟩ := hb j k v w
  obtain ⟨l,hl,el⟩ := hb (i+j) k s w
  obtain ⟨r,hr,er⟩ := hb i (j+k) u t
  obtain ⟨l',hl',el'⟩ := cast_rep (X := X) (p := p) (Nat.add_assoc i j k) l
  rw [← es,← et,← el,← er,← el']
  apply congrArg (rClass (pt X) (ZMod p) _)
  apply val_injective
  rw [hl',hl,hr,hs,ht,OrdinaryProducts.shift_cup]
  let m := LinearMap.mul ℤ (ZMod p)
  exact OrdinaryProducts.cupAssoc _ _ _ _ _ _ _ m m m m mul_assoc i j k _ _ _

private lemma supported_zero (a : Co (pt X).space i (ZMod p))
    (ha : pull (pt X).inclusion a = 0) (y : Co (pt X).space j (ZMod p))
    (z : (RC (pt X) (ZMod p)).cycles (k : ℤ))
    (hz : (k = 0 → rVal (pt X) _ k z = 0) ∧
      ∀ l (e : k = l+1), ∃ c : Co (pt X).space l (ZMod p), supported a y c ∧
        ProductSpec.d c = (e ▸ rVal (pt X) _ k z)) :
    rClass (pt X) _ k z = 0 := by
  cases k with
  | zero =>
    have h : z = 0 := val_injective X p 0 ((hz.1 rfl).trans (map_zero _).symm)
    rw [h,map_zero]
  | succ k =>
    obtain ⟨c,hc,he⟩ := hz.2 k rfl
    exact RelativeLaws.relative_primitive (pt X) z c (hc _ (.inl ha)) he

lemma cup_swap (hb : IsCup b) (a : H X (ZMod p) i) (y : H X (ZMod p) j) :
    b _ _ a y = (-1 : ℤ)^(i*j) • regrade (Nat.add_comm j i) (b _ _ y a) := by
  obtain ⟨u,rfl⟩ := RelativeLaws.reps (pt X) (ZMod p) i a
  obtain ⟨v,rfl⟩ := RelativeLaws.reps (pt X) (ZMod p) j y
  obtain ⟨s,hs,es⟩ := hb i j u v
  obtain ⟨t,ht,et⟩ := hb j i v u
  obtain ⟨r,hr,er⟩ := cast_rep (X := X) (p := p) (Nat.add_comm j i) t
  rw [← es,← et,← er]
  apply sub_eq_zero.mp
  rw [← map_zsmul,← map_sub]
  apply supported_zero (X := X) (rVal (pt X) _ i u) (rel_restrict _ _) (rVal (pt X) _ j v)
  rw [map_sub,map_zsmul,hs,hr,ht,OrdinaryProducts.shift_cup]
  let m := LinearMap.mul ℤ (ZMod p)
  have e : m.flip = m := by ext a b; exact mul_comm b a
  have h := (gradedCup (pt X).space _ _ _ m i j _ rfl _ _
    (RelativeLaws.closed (pt X) u) (RelativeLaws.closed (pt X) v)).2
  rw [e] at h
  exact h

abbrev AlgebraR (p : ℕ) (X : BasedSpace.{0}) := Reg.R (fun d => ↥(H X (ZMod p) d))
abbrev embed (i : ℕ) : H X (ZMod p) i →+ AlgebraR p X :=
  Reg.emb (D := fun d => ↥(H X (ZMod p) d)) b i

lemma embed_cast (e : i = j) (a : H X (ZMod p) i) :
    embed b j (regrade e a) = embed b i a := by subst j; rfl

lemma embed_mul (hb : IsCup b) (a : H X (ZMod p) i) (y : H X (ZMod p) j) :
    embed b (i+j) (b _ _ a y) = embed b i a * embed b j y := by
  apply Reg.mul
  intro r s t x y z
  rw [← cup_assoc b hb]
  exact (show ∀ {l l'} (e : l = l') (w : H X (ZMod p) l),
    DirectSum.of (fun d => ↥(H X (ZMod p) d)) l w =
    DirectSum.of (fun d => ↥(H X (ZMod p) d)) l' (regrade e w) from by
      intro l l' e w; subst l'; rfl) _ _

lemma embed_swap (hb : IsCup b) (a : H X (ZMod p) i) (y : H X (ZMod p) j) :
    embed b i a * embed b j y = (-1 : AlgebraR p X)^(i*j) * (embed b j y * embed b i a) := by
  rw [← embed_mul b hb, ← embed_mul b hb, cup_swap b hb a y, map_zsmul,
    embed_cast, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
namespace Faces
variable {p n : ℕ} {R : Type*} [Ring R]
abbrev Split := List Word × List Word × ℕ

lemma lone (l : List Word) (f : Split → R)
    (h : ∀ w a b e, f (w::a,b,e) = 0) :
    ((splits p n l).map f).sum = f ([],l,0) := by
  induction l generalizing f with
  | nil => simp [splits]
  | cons w l ih =>
    rw [splits,List.map_flatMap]
    let g : Split → R := fun t => f (t.1,w::t.2.1,t.2.2 + degree p n w * total p n t.1)
    refine Eq.trans ?_ ((ih g (by intros; apply h)).trans (by simp [g,total]))
    generalize splits p n l = s
    induction s with
    | nil => simp
    | cons t s hs =>
      rcases t with ⟨a,b,e⟩
      rw [List.flatMap_cons,List.sum_append,hs]
      simp only [List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,zero_add,add_zero,h,g]

lemma rone (l : List Word) (f : Split → R)
    (h : ∀ w a b e, f (a,w::b,e) = 0) :
    ((splits p n l).map f).sum = f (l,[],0) := by
  induction l generalizing f with
  | nil => simp [splits]
  | cons w l ih =>
    rw [splits,List.map_flatMap]
    let g : Split → R := fun t => f (w::t.1,t.2.1,t.2.2)
    refine Eq.trans ?_ (ih g (by intros; apply h))
    generalize splits p n l = s
    induction s with
    | nil => simp
    | cons t s hs =>
      rcases t with ⟨a,b,e⟩
      rw [List.flatMap_cons,List.sum_append,hs]
      simp only [List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,add_zero,h,g]

def proper (f : Split → R) (t : Split) :=
  if t.1 = [] ∨ t.2.1 = [] then 0 else f t

lemma ends (l : List Word) (hl : l ≠ []) (f : Split → R) :
    ((splits p n l).map f).sum =
      ((splits p n l).map (proper f)).sum + f ([],l,0) + f (l,[],0) := by
  let g : Split → R := fun t => if t.1 = [] then f t else 0
  let h : Split → R := fun t => if t.2.1 = [] ∧ t.1 ≠ [] then f t else 0
  have e : f = fun t => proper f t + g t + h t := by
    funext t
    by_cases a : t.1 = [] <;> by_cases b : t.2.1 = [] <;> simp [proper,g,h,a,b]
  conv => lhs; rw [e]
  rw [List.sum_map_add,List.sum_map_add,lone l g (by simp [g]),rone l h (by simp [h])]
  simp [g,h,hl]

variable (W : ℕ → Word → R)

def row : ℕ → List (Slot p n) → R
  | _, [] => 1
  | k, s::l => Expansion.value (W k) s.2.val * row (k+1) l

lemma append (k : ℕ) (l m : List (Slot p n)) :
    row W k (l++m) = row W k l * row W (k+l.length) m := by
  induction l generalizing k with
  | nil => simp [row]
  | cons a l ih =>
    rw [List.cons_append,row,row,ih,mul_assoc,List.length_cons,show k+1+l.length=k+(l.length+1) by omega]

def face (r k : ℕ) (w : Word) :=
  (if k < r then W k w else 0) + (if r ≤ k+1 then W (k+1) w else 0)

lemma shift (r k : ℕ) (h : r ≤ k) (l : List (Slot p n)) :
    row (face W r) k l = row W (k+1) l := by
  induction l generalizing k with
  | nil => rfl
  | cons s l ih =>
    have e : face W r k = W (k+1) := by
      funext w
      simp [face, Nat.not_lt.mpr h,show r ≤ k+1 by omega]
    rw [row,row,e,ih _ (by omega)]

def alt (k : ℕ) (l : List (Slot p n)) :=
  ∑ r ∈ Finset.range (l.length+2), (-1 : R)^(k+r) * row (face W (k+r)) k l

lemma alt_nil (k : ℕ) : alt W k ([] : List (Slot p n)) = 0 := by
  simp [alt,Finset.sum_range_succ,row,pow_succ]

def piece (k : ℕ) (t : Split) :=
  (-1 : R)^t.2.2 * (Expansion.value (W k) t.1 * Expansion.value (W (k+1)) t.2.1)

/-- Peel off the first slot. The first face cancels its all-right term,
and the all-left term supplies the initial face of the shorter row. -/
lemma alt_cons (cross : ∀ k a b, W (k+1) a * W k b =
    (-1 : R)^(degree p n a * degree p n b) * (W k b * W (k+1) a))
    (k : ℕ) (s : Slot p n) (l : List (Slot p n)) :
    alt W k (s::l) =
      (-1 : R)^(k+1) * (((splits p n s.2.val).map (proper (piece W k))).sum *
        row W (k+2) l) + Expansion.value (W k) s.2.val * alt W (k+1) l := by
  let a := Expansion.value (W k) s.2.val
  let t := Expansion.value (W (k+1)) s.2.val
  let z := row W (k+2) l
  let u := ((splits p n s.2.val).map (proper (piece W k))).sum
  have mid : Expansion.value (face W (k+1) k) s.2.val = u + t + a := by
    have e : face W (k+1) k = fun w => W k w + W (k+1) w := by funext w; simp [face]
    rw [e,Expansion.expand _ _ (cross k)]
    change ((splits p n s.2.val).map (piece W k)).sum = _
    rw [ends _ s.2.property.1]
    simp [u,piece,Expansion.value,a,t]
  have late (r : ℕ) :
      (-1 : R)^(k+(r+1+1)) * row (face W (k+(r+1+1))) k (s::l) =
        a * ((-1 : R)^(k+1+(r+1)) * row (face W (k+1+(r+1))) (k+1) l) := by
    have e : face W (k+1+(r+1)) k = W k := by
      funext w
      simp [face,show k < k+1+(r+1) by omega,show ¬ k+1+(r+1) ≤ k+1 by omega]
    rw [show k+(r+1+1) = k+1+(r+1) by omega,row,e,← mul_assoc,
      ((Commute.neg_one_left a).pow_left _).eq,mul_assoc]
  unfold alt
  rw [List.length_cons,Finset.sum_range_succ',Finset.sum_range_succ',
    Finset.sum_range_succ' (n := l.length+1) (f := fun r =>
      (-1 : R)^(k+1+r) * row (face W (k+1+r)) (k+1) l)]
  simp only [late,← Finset.mul_sum,Nat.add_zero,shift W k k le_rfl,
    shift W (k+1) (k+1) le_rfl]
  rw [row,row,mid,shift W (k+1) (k+1) le_rfl]
  generalize (∑ r ∈ Finset.range (l.length+1), (-1 : R)^(k+1+(r+1)) *
    row (face W (k+1+(r+1))) (k+1) l) = S
  change a*S + (-1 : R)^(k+1)*((u+t+a)*z) + (-1 : R)^k*(t*z) =
    (-1 : R)^(k+1)*(u*z) + a*(S + (-1 : R)^(k+1)*z)
  rw [mul_add a,← mul_assoc a _ z,((Commute.neg_one_left a).pow_left _).eq.symm,
    mul_assoc _ a z,pow_succ]
  simp only [mul_neg,mul_one,neg_mul,add_mul,mul_add]
  abel
end Faces

open Faces
variable (c : Cups p (space p n)) (A : Action p n) (x : Group p n n)
  (W : ℕ → Word → AlgebraR p X)

lemma product_image (hc : IsCup c) (hb : IsCup b) (q : BasedMap X (K (ZMod p) n))
    (l : List Word) (hl : l ≠ []) :
    embed b _ (pullH q (ZMod p) _ (UniversalHomologySpec.product c A x l)) =
      Expansion.value (fun w => embed b _ (pullH q (ZMod p) _ (act A x w))) l := by
  induction l with
  | nil => contradiction
  | cons w l ih =>
    cases l with
    | nil =>
      rw [UniversalHomologySpec.product, pull_grade, embed_cast]
      simp [Expansion.value]
    | cons v l =>
      rw [UniversalHomologySpec.product]
      have h := cup_pull c b hc hb q (degree p n w) (total p n (v::l)) (act A x w) (UniversalHomologySpec.product c A x (v::l))
      refine (congrArg (embed b _) h).trans ?_
      rw [embed_mul b hb, ih (by simp)]
      simp [Expansion.value]

lemma mono_image (hc : IsCup c) (hb : IsCup b) (q : BasedMap X (K (ZMod p) n))
    (s : Slot p n) (k : ℕ)
    (h : ∀ w, embed b _ (pullH q (ZMod p) _ (act A x w)) = W k w) :
    embed b _ (pullH q (ZMod p) _ (monomialValue c A x s.2)) =
      Expansion.value (W k) s.2.val := by
  rw [monomialValue,pull_grade,embed_cast,product_image b c A x hc hb q _ s.2.property.1,
    funext h]

lemma slots_image (hc : IsCup c) (hb : IsCup b) (l : List (Slot p n)) (hl : l ≠ [])
    (q : Fin l.length → BasedMap X (K (ZMod p) n)) (k : ℕ)
    (h : ∀ t w, embed b _ (pullH (q t) (ZMod p) _ (act A x w)) = W (k+t.val) w) :
    embed b _ (slots c A x b l q) = row W k l := by
  induction l generalizing k with
  | nil => contradiction
  | cons s l ih =>
    have h0 : ∀ w, embed b _ (pullH (q 0) (ZMod p) _ (act A x w)) = W k w := h 0
    cases l with
    | nil =>
      rw [slots,embed_cast,mono_image b c A x W hc hb _ s k h0,row,row,mul_one]
    | cons t l =>
      rw [slots]
      refine (embed_mul b hb (pullH (q 0) (ZMod p) s.1 (monomialValue c A x s.2))
        (slots c A x b (t::l) (fun r => q r.succ))).trans ?_
      rw [mono_image b c A x W hc hb _ s k h0,row]
      congr 1
      apply ih (by simp)
      intro r w
      rw [h,Fin.val_succ,show k+(r.val+1) = k+1+r.val by omega]

variable (π : Fin i → BasedMap X (K (ZMod p) n))

lemma value_image (hc : IsCup c) (hb : IsCup b)
    (h : ∀ t w, embed b _ (pullH (π t) (ZMod p) _ (act A x w)) = W t.val w)
    (hj : 0 < j) (u : Basis p n i j) :
    embed b j (value c A x b π u) = row W 0 u.val := by
  have hn : u.val ≠ [] := by
    intro he
    have ht := u.property.2
    rw [he,List.map_nil,List.sum_nil] at ht
    omega
  rw [value,embed_cast]
  apply slots_image b c A x W hc hb _ hn
  intro t w
  rw [h,Fin.val_cast,Nat.zero_add]

def encoded (hp : Nat.Prime p) : V p n i j →+ AlgebraR p X :=
  (embed b j).comp (evalHom c A x b π hp)

lemma signed (hp : Nat.Prime p) (u : Basis p n i j) (e : ℕ) :
    encoded b c A x π hp (Finsupp.single u ((-1 : ZMod p)^e)) =
      (-1 : AlgebraR p X)^e * embed b j (value c A x b π u) := by
  have h : Finsupp.single u ((-1 : ZMod p)^e) =
      (-1 : ℤ)^e • (Finsupp.single u 1 : V p n i j) := by
    rw [Finsupp.smul_single, zsmul_eq_mul, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [h,map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  change _ * embed b j (eval c A x b π _) = _
  rw [eval_single c A x b π hp]

namespace Faces
variable {R : Type*} [Ring R] (U : ℕ → Word → R)
  (E : V p n (i+1) j →+ R)
  (hE : ∀ (l : List (Slot p n)) (e : ℕ), l.length = i+1 → (l.map Sigma.fst).sum = j →
    E (term (i+1) j l e) = (-1 : R)^e * row U 0 l)
include hE

lemma single_piece (pre : List (Slot p n)) (s : Slot p n) (l : List (Slot p n))
    (hi : (pre ++ s::l).length = i) (hj : ((pre ++ s::l).map Sigma.fst).sum = j)
    (t : Split) (ht : t ∈ splits p n s.2.val) :
    E (match pack p n t.1, pack p n t.2.1 with
      | some u, some v => term (i+1) j (pre ++ u :: v :: l) (pre.length+1+t.2.2)
      | _, _ => 0) =
    row U 0 pre * ((-1 : R)^(pre.length+1) *
      (proper (piece U pre.length) t * row U (pre.length+2) l)) := by
  rcases t with ⟨a,d,e⟩
  obtain ⟨ha,hd,hs⟩ := split_sublists ht
  by_cases h : a = []
  · subst a
    simp [pack,proper]
  by_cases g : d = []
  · subst d
    simp [pack,proper]
  obtain ⟨u,hu,eu,fu⟩ := pack_sublist s.2 a ha h
  obtain ⟨v,hv,ev,fv⟩ := pack_sublist s.2 d hd g
  simp only [hu,hv,proper,h,g,or_self,ite_false,piece]
  have ht' := s.2.property.2.2.2
  rw [hE,append,row,row,fu,fv,Nat.zero_add,pow_add]
  · rw [mul_assoc,← mul_assoc ((-1 : R)^e),
      ((Commute.neg_one_left (row U 0 pre)).pow_left e).eq,mul_assoc,
      ← mul_assoc,((Commute.neg_one_left (row U 0 pre)).pow_left _).eq]
    simp only [mul_assoc]
  · simp only [List.length_append,List.length_cons] at *
    omega
  · simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hj ⊢
    omega

/-- A processed prefix contributes its unchanged product. The remaining
faces carry signs offset by the length of that prefix. -/
lemma scan_image (cross : ∀ k a b, U (k+1) a * U k b =
    (-1 : R)^(degree p n a * degree p n b) * (U k b * U (k+1) a))
    (pre l : List (Slot p n)) (hi : (pre ++ l).length = i)
    (hj : ((pre ++ l).map Sigma.fst).sum = j) :
    E (scan i j pre l) = row U 0 pre * alt U pre.length l := by
  induction l generalizing pre with
  | nil => rw [scan,map_zero,alt_nil,mul_zero]
  | cons s l ih =>
    rw [scan,map_add,map_list_sum,List.map_map]
    have h := single_piece U E hE pre s l hi hj
    simp only [Function.comp_def]
    refine Eq.trans (congrArg (fun a : List R => a.sum + E (scan i j (pre ++ [s]) l))
      (List.map_congr_left (g := fun t => row U 0 pre * ((-1 : R)^(pre.length+1) *
        (proper (piece U pre.length) t * row U (pre.length+2) l))) ?_)) ?_
    · rintro ⟨a,b,e⟩ ht
      exact h (a,b,e) ht
    rw [List.sum_map_mul_left,List.sum_map_mul_left,List.sum_map_mul_right,
      ih _ (by simpa using hi) (by simpa using hj),alt_cons U cross,append,
      List.length_append,List.length_singleton,row,row,mul_one,Nat.zero_add,mul_add]
    simp only [mul_assoc]
end Faces

lemma basis_differential (hp : Nat.Prime p) (hc : IsCup c) (hb : IsCup b)
    (b' : Cups p (pt Y)) (hb' : IsCup b')
    (π' : Fin (i+1) → BasedMap Y (K (ZMod p) n))
    (d : Fin (i+2) → BasedMap Y X)
    (hd : ∀ (r : Fin (i+2)) (t : Fin i) (w : Word),
      pullH (d r) (ZMod p) _ (pullH (π t) (ZMod p) _ (act A x w)) =
        (if t.val < r.val then pullH (π' t.castSucc) (ZMod p) _ (act A x w) else 0) +
        (if r.val ≤ t.val+1 then pullH (π' t.succ) (ZMod p) _ (act A x w) else 0))
    (hj : 0 < j) (u : Basis p n i j) :
    eval c A x b' π' (scan i j [] u.val) =
      ∑ r : Fin (i+2), (-1 : ℤ)^r.val • pullH (d r) (ZMod p) j (value c A x b π u) := by
  let q : ℕ → BasedMap Y (K (ZMod p) n) := fun k => π' (if h : k < i+1 then ⟨k,h⟩ else 0)
  have eq (t : Fin (i+1)) : q t.val = π' t := by unfold q; rw [dite_eq_left t.isLt]
  let U : ℕ → Word → AlgebraR p Y := fun k w =>
    embed b' _ (pullH (q k) (ZMod p) _ (act A x w))
  have cross : ∀ k a y, U (k+1) a * U k y =
      (-1 : AlgebraR p Y)^(degree p n a * degree p n y) * (U k y * U (k+1) a) :=
    fun k a y => embed_swap b' hb' _ _
  let E : V p n (i+1) j →+ AlgebraR p Y := encoded b' c A x π' hp
  have hE (l : List (Slot p n)) (e : ℕ) (hi : l.length = i+1)
      (hl : (l.map Sigma.fst).sum = j) :
      E (term (i+1) j l e) = (-1 : AlgebraR p Y)^e * row U 0 l := by
    unfold E
    rw [term,dite_eq_left ⟨hi,hl⟩,signed,value_image b' c A x U π' hc hb'
      (by intro t w; unfold U; rw [eq]) hj]
  have hf (r : Fin (i+2)) :
      embed b' j (pullH (d r) (ZMod p) j (value c A x b π u)) =
        row (face U r.val) 0 u.val := by
    rw [value_natural c A x b π b' hb hb']
    apply value_image b' c A x _ _ hc hb' _ hj
    intro t w
    rw [EMNormalization.pull_comp,hd,map_add]
    have e₁ : q t.val = π' t.castSucc := eq t.castSucc
    have e₂ : q (t.val+1) = π' t.succ := eq t.succ
    simp only [face,U,e₁,e₂,apply_ite (embed b' _),map_zero]
  apply Reg.inj (D := fun k => ↥(H Y (ZMod p) k)) b' j
  change E (scan i j [] u.val) = embed b' j _
  rw [scan_image U E hE cross [] u.val u.property.1 u.property.2,row,one_mul,
    alt,List.length_nil,u.property.1,← Fin.sum_univ_eq_sum_range,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_zsmul,hf,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Nat.zero_add]

lemma eval_nsmul (hp : Nat.Prime p) (m : ℕ) (v : V p n i j) :
    eval c A x b π (m • v) = m • eval c A x b π v :=
  map_nsmul (evalHom c A x b π hp) m v

theorem differential :
  ∀ {p n : ℕ} (c : Cups p (space p n)) (A : Action p n) (x : Group p n n)
    (X : ℕ → BasedSpace.{0}) (b : ∀ i, Cups p (pt (X i)))
    (π : ∀ i, Fin i → BasedMap (X i) (K (ZMod p) n))
    (d : ∀ i, Fin (i+2) → BasedMap (X (i+1)) (X i)),
    Nat.Prime p → IsCup c → (∀ i, IsCup (b i)) →
    (∀ i (r : Fin (i+2)) (t : Fin i) (w : Word),
      pullH (d i r) (ZMod p) _ (pullH (π i t) (ZMod p) _ (act A x w)) =
        (if t.val < r.val then pullH (π (i+1) t.castSucc) (ZMod p) _ (act A x w) else 0) +
        (if r.val ≤ t.val+1 then pullH (π (i+1) t.succ) (ZMod p) _ (act A x w) else 0)) →
    ∀ j : ℕ, 0 < j → ∀ i (v : V p n i j),
      eval c A x (b (i+1)) (π (i+1)) (δ p n i j v) =
        ∑ r : Fin (i+2), (-1 : ℤ)^r.val • pullH (d i r) (ZMod p) j (eval c A x (b i) (π i) v) := by
  intro p n c A x X b π d hp hc hb hd j hj i v
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,eval_zero,eval_zero]
    symm
    apply Finset.sum_eq_zero
    intro r _
    rw [map_zero]
    exact zsmul_zero (α := ↥(H (X (i+1)) (ZMod p) j)) ((-1 : ℤ)^r.val)
  | add v w hv hw =>
    rw [map_add,eval_add _ _ _ _ _ hp,eval_add _ _ _ _ _ hp,hv,hw]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_add]
    exact (zsmul_add (pullH (d i r) (ZMod p) j (eval c A x (b i) (π i) v))
      (pullH (d i r) (ZMod p) j (eval c A x (b i) (π i) w)) ((-1 : ℤ)^r.val)).symm
  | single u a =>
    let : NeZero p := ⟨hp.ne_zero⟩
    have e : Finsupp.single u a = a.val • (Finsupp.single u 1 : V p n i j) := by
      rw [Finsupp.smul_single,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    rw [e,map_nsmul,eval_nsmul _ _ _ _ _ hp,eval_nsmul _ _ _ _ _ hp,
      eval_single _ _ _ _ _ hp,δ,Finsupp.linearCombination_single,one_smul,
      basis_differential (b i) c A x (π i) hp hc (hb i) (b (i+1)) (hb _) (π _) (d i)
        (hd i) hj,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_nsmul,smul_comm]

end IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
