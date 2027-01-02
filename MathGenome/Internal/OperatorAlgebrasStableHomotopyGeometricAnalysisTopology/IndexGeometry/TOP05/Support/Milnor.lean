import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Milnor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SteenrodBasis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorConvolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorDetection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorExpansion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dual Steenrod algebra

The homology classes are maps into the derived smash of two copies of the
coefficient spectrum. Finite duality gives coordinates on them. The word
pairing uses the expansion of arbitrary composites, so that a cut through a
tower can be evaluated even when the pieces of a Cartan splitting are not
admissible.

For the basis it suffices to know the pairing on products up to a unit.
For the diagonal one needs exact coefficients. We use a coherent family
of sphere splittings, calculate the sign of their interchange, and compare
Cartan on the same inputs with each factor in turn replaced by a unit.
-/

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.Milnor
open MilnorSpec UniversalHomologySpec ModOperationsSpec SteenrodBasisSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {p : ℕ}

lemma geom (hp : 0 < p) (k : ℕ) :
    p^(k+1) - 1 = p^k * (p-1) + (p^k - 1) := by
  have : 0 < p^k := pow_pos hp _
  rw [pow_succ, Nat.mul_sub, mul_one]
  have h := Nat.mul_le_mul_left (p^k) (show 1 ≤ p from hp)
  rw [mul_one] at h
  omega

namespace Exponents
open MilnorConvolutionSpec (Lists mass indices)
open MilnorConvolution (need followsNeed)
def Valid (p : ℕ) (l : Lists) : Prop :=
  (∀ i ∈ l.1, 0 < i) ∧ l.1.Pairwise (· ≤ ·) ∧ l.2.Pairwise (· < ·) ∧
  (p = 2 → l.2 = [])

def deg (p : ℕ) (l : Lists) := (l.1.map (xiDeg p)).sum + (l.2.map (tauDeg p)).sum
def step (r : ℕ) (l : Lists) : Lists :=
  (List.replicate r 1 ++ l.1.map Nat.succ,l.2.map Nat.succ)

variable {l : Lists} {w : Word}

lemma step_valid (h : Valid p l) (r : ℕ) : Valid p (step r l) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · simp [step]; rintro _ (⟨_,rfl⟩|⟨i,_,rfl⟩) <;> omega
  · simp [step,List.pairwise_append,List.pairwise_map,hb]
  · simpa [step,List.pairwise_map]
  · intro h2; simp [step,hd h2]

def factor (p : ℕ) := if p = 2 then 1 else 2*(p-1)

lemma factor_pos (hp : p.Prime) : 0 < factor p := by
  have := hp.two_le
  unfold factor
  split <;> omega

lemma step_degree (hp : p.Prime) (r : ℕ) (l : Lists) (hl : p = 2 → l.2 = []) :
    deg p (step r l) = factor p * (r + mass p l) + deg p l := by
  have aux (f : ℕ → ℕ) (h : ∀ i, f (i+1) = factor p * p^i + f i) (s : List ℕ) :
      ((s.map Nat.succ).map f).sum = factor p * (s.map (p^·)).sum + (s.map f).sum := by
    induction s with
    | nil => simp
    | cons i s ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih,h]
      simp only [List.map_cons,List.sum_cons]
      ring
  have hx (i : ℕ) : xiDeg p (i+1) = factor p * p^i + xiDeg p i := by
    by_cases e : p = 2
    · subst p; simp [xiDeg,factor,geom hp.pos i]
    simp only [xiDeg,factor,ite_eq_right e,geom hp.pos i]
    ring
  have ht (s : List ℕ) (h : p = 2 → s = []) :
      ((s.map Nat.succ).map (tauDeg p)).sum =
        factor p * (s.map (p^·)).sum + (s.map (tauDeg p)).sum := by
    by_cases e : p = 2
    · simp [h e]
    apply aux
    intro i
    have he (j : ℕ) : tauDeg p j = xiDeg p j + 1 := by
      rw [tauDeg,xiDeg,ite_eq_right e]
      have := pow_pos hp.pos j
      omega
    rw [he,he,hx,add_assoc]
  have one : xiDeg p 1 = factor p := by simp [xiDeg,factor]
  unfold deg step mass
  simp only [List.map_append,List.sum_append,aux _ hx,ht _ hl,List.map_replicate,one,
    List.sum_replicate]
  simp
  ring

lemma shift_eq {i : ℕ} (hi : i ≠ 0) :
    UniversalHomologySpec.shift p i = factor p * i := by
  unfold UniversalHomologySpec.shift factor
  by_cases e : p = 2
  · simp [e]
  rw [ite_eq_right e,ite_eq_right hi,ite_eq_right e]; ring

lemma positive_tail (h : w.headD 1 ≠ 0) :
    ∀ i ∈ (indices p w).2, 0 < i := by
  rcases w with _|⟨_|i,w⟩
  · simp [indices]
  · simp at h
  · simp [indices]

lemma encode_good (hp : p.Prime) (h : admissible p w) :
    Valid p (indices p w) ∧ mass p (indices p w) = need p w ∧
    deg p (indices p w) = weight p w := by
  induction w with
  | nil => simp [Valid,indices,mass,need,deg,weight]
  | cons i w ih =>
    obtain ⟨hv,hm,hd⟩ := ih h.2
    cases i with
    | zero =>
      have ⟨h2,hw⟩ : p ≠ 2 ∧ w.headD 1 ≠ 0 := by simpa using h.1
      have eq := MilnorConvolution.totalMass h
      rw [indices,weight,need]
      refine ⟨⟨hv.1,hv.2.1,List.pairwise_cons.mpr ⟨positive_tail hw,hv.2.2.1⟩,fun e => (h2 e).elim⟩,?_,?_⟩
      · exact eq
      · simp [deg,tauDeg,UniversalHomologySpec.shift,h2] at hd ⊢
        omega
    | succ i =>
      have hi : need p w ≤ i+1 := (followsNeed _ _ _).mp (by simpa using h.1)
      let r := i+1 - mass p (indices p w)
      refine ⟨step_valid hv r,MilnorConvolution.totalMass h,?_⟩
      change deg p (step (i+1 - mass p (indices p w)) (indices p w)) = _
      rw [step_degree hp _ _ hv.2.2.2,hm,Nat.sub_add_cancel hi,hd,weight,shift_eq (by omega)]

lemma zero_test (p : ℕ) (w : Word) : 0 ∈ (indices p w).2 ↔ w.headD 1 = 0 := by
  rcases w with _|⟨_|i,w⟩ <;> simp [indices]

lemma step_inj {l' : Lists} {r r' : ℕ} (h : Valid p l) (h' : Valid p l')
    (e : step r l = step r' l') : l = l' := by
  have count (x : Lists) (hx : Valid p x) (n : ℕ) :
      (step n x).1.count 1 = n := by
    have hz : 1 ∉ x.1.map Nat.succ := by
      intro hh
      obtain ⟨i,hi,he⟩ := List.mem_map.mp hh
      have := hx.1 i hi
      omega
    simp [step,List.count_eq_zero_of_not_mem hz]
  have hr := congrArg (fun x : Lists => x.1.count 1) e
  change (step r l).1.count 1 = (step r' l').1.count 1 at hr
  rw [count l h,count l' h'] at hr
  subst r'
  simp [step] at e
  exact Prod.ext (List.map_injective_iff.mpr Nat.succ_injective e.1)
    (List.map_injective_iff.mpr Nat.succ_injective e.2)

lemma need_pos (hp : p.Prime) (i : ℕ) (w : Word) : 0 < need p (i::w) := by
  cases i with
  | zero => simp [need]
  | succ i => exact Nat.mul_pos hp.pos (Nat.succ_pos i)

lemma encode_inj (hp : p.Prime) {v : Word} (h : admissible p w)
    (g : admissible p v) (e : indices p w = indices p v) : w = v := by
  have m : need p w = need p v := by
    rw [← (encode_good hp h).2.1,e,(encode_good hp g).2.1]
  have z : w.headD 1 = 0 ↔ v.headD 1 = 0 := by rw [← zero_test p,← zero_test p v,e]
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons i v => exact False.elim ((need_pos hp i v).ne m)
  | cons i w ih =>
    cases v with
    | nil => exact False.elim ((need_pos hp i w).ne m.symm)
    | cons j v =>
      have aux (eq : indices p w = indices p v) : w = v := by
        refine ih h.2 g.2 eq ?_ ?_
        · rw [← (encode_good hp h.2).2.1,eq,(encode_good hp g.2).2.1]
        · rw [← zero_test p,← zero_test p v,eq]
      cases i <;> cases j
      · simp [indices] at e
        exact congrArg (0 :: ·) (aux (Prod.ext e.1 e.2))
      · simp at z
      · simp at z
      · rename_i i j
        rw [need,need] at m
        rw [indices,indices] at e
        exact congr (congrArg List.cons (Nat.eq_of_mul_eq_mul_left hp.pos m))
          (aux (step_inj (r := i+1 - mass p (indices p w)) (r' := j+1 - mass p (indices p v))
            (encode_good hp h.2).1 (encode_good hp g.2).1 e))

lemma peel_xi {s : List ℕ} (h : ∀ i ∈ s, 0 < i) (hs : s.Pairwise (· ≤ ·)) :
    ∃ (r : ℕ) (t : List ℕ), (∀ i ∈ t, 0 < i) ∧ t.Pairwise (· ≤ ·) ∧
      s = List.replicate r 1 ++ t.map Nat.succ := by
  induction s with
  | nil => exact ⟨0,[],by simp⟩
  | cons i s ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
    have hi := h i (by simp)
    by_cases e : i = 1
    · obtain ⟨r,t,ht,hp,eq⟩ := ih (fun j hj => h j (by simp [hj])) hb
      exact ⟨r+1,t,ht,hp,by rw [e,eq,List.replicate_succ,List.cons_append]⟩
    refine ⟨0,(i :: s).map Nat.pred,?_,?_,?_⟩
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      rw [Nat.pred_eq_sub_one]
      rcases List.mem_cons.mp hk with rfl|hk
      · omega
      · have := ha k hk; omega
    · rw [List.pairwise_map]
      exact hs.imp fun {_ _} h => Nat.pred_le_pred h
    · simp only [List.replicate_zero,List.nil_append,List.map_map]
      exact (List.map_congr_left (f := Nat.succ ∘ Nat.pred) (g := id)
        (l := i :: s) (fun j hj => Nat.succ_pred_eq_of_pos (h j hj))).trans
          (List.map_id _) |>.symm

lemma peel {l : Lists} (h : Valid p l) (hz : 0 ∉ l.2) :
    ∃ r t, Valid p t ∧ l = step r t := by
  obtain ⟨r,t,ht,hp,eq⟩ := peel_xi h.1 h.2.1
  refine ⟨r,(t,l.2.map Nat.pred),⟨ht,hp,?_,?_⟩,Prod.ext eq ?_⟩
  · change (l.2.map Nat.pred).Pairwise _
    rw [List.pairwise_map]
    apply h.2.2.1.imp_of_mem
    intro i j hi hj hij
    simp only [Nat.pred_eq_sub_one]
    have : i ≠ 0 := by rintro rfl; contradiction
    omega
  · intro e
    simp [h.2.2.2 e]
  · change l.2 = (l.2.map Nat.pred).map Nat.succ
    rw [List.map_map]
    symm
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i hi
    have : i ≠ 0 := by rintro rfl; contradiction
    exact Nat.succ_pred_eq_of_pos (by omega)

lemma mass_zero (hp : p.Prime) (l : Lists) (h : mass p l = 0) : l = ([],[]) := by
  have aux (s : List ℕ) (hs : (s.map (p^·)).sum = 0) : s = [] := by
    cases s with
    | nil => rfl
    | cons i s =>
      rw [List.map_cons,List.sum_cons] at hs
      have := pow_pos hp.pos i
      omega
  unfold mass at h
  exact Prod.ext (aux _ (by omega)) (aux _ (by omega))

lemma encode_surj (hp : p.Prime) (l : Lists) (h : Valid p l) :
    ∃ w, admissible p w ∧ indices p w = l := by
  induction l using WellFounded.induction (measure (deg p)).wf with
  | h l ih =>
  by_cases hz : 0 ∈ l.2
  · obtain ⟨s,t⟩ := l
    change 0 ∈ t at hz
    cases t with
    | nil => simp at hz
    | cons i t =>
      have ⟨ha,hb⟩ := List.pairwise_cons.mp h.2.2.1
      have hi : 0 = i := by
        rcases List.mem_cons.mp hz with h' | h'
        · exact h'
        · have := ha 0 h'; omega
      subst i
      have h2 : p ≠ 2 := fun e => List.cons_ne_nil _ _ (h.2.2.2 e)
      obtain ⟨w,hw,ew⟩ := ih (s,t) (by
        change deg p (s,t) < deg p (s,0::t)
        simp [deg,tauDeg]) ⟨h.1,h.2.1,hb,fun e => (h2 e).elim⟩
      have h0 : w.headD 1 ≠ 0 := by
        rw [Ne,← zero_test p w,ew]
        exact fun h' => (lt_irrefl 0) (ha _ h')
      exact ⟨0::w,⟨by rw [ite_eq_left rfl]; exact ⟨h2,h0⟩,hw⟩,by rw [indices,ew]⟩
  obtain ⟨r,t,ht,rfl⟩ := peel h hz
  by_cases hn : r + mass p t = 0
  · have he := mass_zero hp t (by omega)
    have hr : r = 0 := by omega
    exact ⟨[],trivial,by rw [hr,he]; rfl⟩
  obtain ⟨w,hw,ew⟩ := ih t (by
    change deg p t < deg p (step r t)
    rw [step_degree hp _ _ ht.2.2.2]
    have := Nat.mul_pos (factor_pos hp) (Nat.pos_of_ne_zero hn)
    omega) ht
  have hm : need p w = mass p t := by rw [← (encode_good hp hw).2.1,ew]
  refine ⟨(r + mass p t)::w,⟨?_,hw⟩,?_⟩
  · rw [ite_eq_right hn,followsNeed,hm]; omega
  · generalize hi : r + mass p t = i at hn ⊢
    cases i with
    | zero => contradiction
    | succ i =>
      rw [indices,ew,show i+1 - mass p t = r by omega]
      rfl

def correspondence (hp : p.Prime) (d : ℕ) : StableWord p d ≃ Index p d := by
  let f : StableWord p d → Index p d := fun w =>
    let h := encode_good hp w.property.1
    ⟨indices p w.val,h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2.2.trans w.property.2⟩
  refine Equiv.ofBijective f ⟨fun w v h =>
    Subtype.ext (encode_inj hp w.property.1 v.property.1 (congrArg Subtype.val h)),?_⟩
  rintro ⟨l,h1,h2,h3,h4,hd⟩
  obtain ⟨w,hw,rfl⟩ := encode_surj hp l ⟨h1,h2,h3,h4⟩
  exact ⟨⟨w,hw,(encode_good hp hw).2.2.symm.trans hd⟩,rfl⟩

end Exponents

lemma tower_weight (hp : p.Prime) (k : ℕ) :
    weight p (tower p k) = xiDeg p k := by
  induction k with
  | zero => simp [tower,weight,xiDeg]
  | succ k ih =>
    rw [tower,weight,ih,UniversalHomologySpec.shift,xiDeg,xiDeg]
    by_cases h : p = 2
    · subst p
      simp [geom (p := 2) (by decide) k]
    · simp only [ite_eq_right h, ite_eq_right (pow_ne_zero k hp.ne_zero),geom hp.pos k]
      ring

lemma tower_admissible (hp : p.Prime) (k : ℕ) (b : Word)
    (hb : b = [] ∨ (p ≠ 2 ∧ b = [0])) : admissible p (tower p k ++ b) := by
  induction k with
  | zero =>
    rcases hb with rfl|⟨h,rfl⟩ <;> simp_all [tower,admissible]
  | succ k ih =>
    rw [tower,List.cons_append,admissible,ite_eq_right (pow_ne_zero k hp.ne_zero)]
    refine ⟨?_,ih⟩
    cases k with
    | zero =>
      rcases hb with rfl|⟨_,rfl⟩ <;> simp [tower,follows]
    | succ k =>
      rw [tower,List.cons_append,follows,ite_eq_right (pow_ne_zero k hp.ne_zero),pow_succ']

def xiWord (hp : p.Prime) (k : ℕ) : StableWord p (xiDeg p k) :=
  ⟨tower p k, by simpa using tower_admissible hp k [] (.inl rfl), tower_weight hp k⟩

def tauWord (hp : p.Prime) (h : p ≠ 2) (k : ℕ) : StableWord p (tauDeg p k) :=
  ⟨tower p k ++ [0], tower_admissible hp k _ (.inr ⟨h,rfl⟩), by
    have hw (l : Word) : weight p (l ++ [0]) = weight p l + 1 := by
      induction l with
      | nil => simp [weight,UniversalHomologySpec.shift,h]
      | cons i l ih => simp [weight,ih,Nat.add_assoc]
    rw [hw,tower_weight hp,xiDeg,ite_eq_right h,tauDeg]
    have := pow_pos hp.pos k
    omega⟩

lemma split_power (hp : 0 < p) {i k : ℕ} (hi : i ≤ k) :
    p^i * (p^(k-i)-1) + (p^i-1) = p^k-1 := by
  rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hi]
  have := Nat.pow_le_pow_right hp hi
  have := pow_pos hp i
  omega

lemma xi_split (hp : p.Prime) (k : ℕ) (i : Fin (k+1)) :
    p^i.val * xiDeg p (k-i.val) + xiDeg p i.val = xiDeg p k := by
  have h := split_power hp.pos (Nat.le_of_lt_succ i.isLt)
  by_cases e : p = 2
  · subst p; simpa [xiDeg] using h
  simp only [xiDeg,ite_eq_right e]
  rw [mul_left_comm,← mul_add,h]

lemma tau_split (hp : p.Prime) (e : p ≠ 2) (k : ℕ) (i : Fin (k+1)) :
    p^i.val * xiDeg p (k-i.val) + tauDeg p i.val = tauDeg p k := by
  have h (j : ℕ) : tauDeg p j = xiDeg p j + 1 := by
    rw [tauDeg,xiDeg,ite_eq_right e]
    have := pow_pos hp.pos j
    omega
  rw [h,h,← add_assoc,xi_split hp]

section
variable {V : Type*} [AddCommGroup V] [Fact p.Prime]

/-- Finite operation groups make the evaluation map onto the additive bidual
surjective, even when no finiteness of homology was given. -/
lemma represent [Module (ZMod p) V] [Finite (V →+ ZMod p)]
    (f : (V →+ ZMod p) →+ ZMod p) : ∃! x : V, ∀ g, g x = f g := by
  let e := AddMonoidHom.toZModLinearMapEquiv p (M := V) (M₁ := ZMod p)
  let : Finite (Module.Dual (ZMod p) V) := Finite.of_surjective e.toEquiv e.surjective
  let : Module.Finite (ZMod p) V := (Module.finite_dual_iff (ZMod p)).mp inferInstance
  let L := (f.comp e.symm.toAddMonoidHom).toZModLinearMap p
  let D := Module.evalEquiv (ZMod p) V
  have eq (x : V) : (∀ g : V →+ ZMod p, g x = f g) ↔ D x = L := by
    constructor
    · intro h
      apply LinearMap.ext
      intro g
      exact h (e.symm g)
    · intro h g
      exact DFunLike.congr_fun h (e g)
  exact ⟨D.symm L,(eq _).mpr (D.apply_symm_apply _),fun x hx =>
    D.injective ((eq x).mp hx |>.trans (D.apply_symm_apply _).symm)⟩
end

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}

lemma annihilated (hd : Duality E S (field.{0} p)) (i : ℤ) (x : S i ⟶ E ⊗ E) :
    p • x = 0 := by
  obtain ⟨c,_⟩ := hd.2 i
  let η := (ρ_ (S i)).inv ≫ S i ◁ (MonObj.one (X := E))
  have h : p • η = 0 := (c.trans AddEquiv.ulift).injective (by
    rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,zero_smul])
  rw [← RightBasis.onGenerator x,← Category.assoc,← Preadditive.nsmul_comp,h,Limits.zero_comp]

def lower (V : Type 1) [AddCommGroup V] :
    (V →+ field.{0} p) ≃+ (V →+ ZMod p) where
  toFun g := AddEquiv.ulift.toAddMonoidHom.comp g
  invFun g := AddEquiv.ulift.symm.toAddMonoidHom.comp g
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma kronecker [Fact p.Prime] (hd : Duality E S (field.{0} p)) (j : ℤ)
    [Finite (E ⟶ S j ⊗ E)] (f : (E ⟶ S j ⊗ E) →+ (S j ⟶ S j ⊗ E)) :
    ∃! x : S j ⟶ E ⊗ E, ∀ a, x ≫ evalMap E a = f a := by
  obtain ⟨c,_,h⟩ := hd.2 j
  obtain ⟨d,hd'⟩ := h E
  let D := d.trans (lower _)
  let b := c.trans AddEquiv.ulift
  let L := b.toAddMonoidHom.comp (f.comp D.symm.toAddMonoidHom)
  let : Finite ((S j ⟶ E ⊗ E) →+ ZMod p) := Finite.of_surjective D D.surjective
  let modV : Module (ZMod p) (S j ⟶ E ⊗ E) := AddCommGroup.zmodModule (annihilated hd j)
  obtain ⟨x,hx,hu⟩ := represent L
  have eq (a : E ⟶ S j ⊗ E) (y : S j ⟶ E ⊗ E) :
      D a y = L (D a) ↔ y ≫ evalMap E a = f a := by
    change (d a y).down = b (f (D.symm (D a))) ↔ _
    rw [hd', D.symm_apply_apply]
    exact b.injective.eq_iff
  refine ⟨x,fun a => (eq a x).mp (hx _),fun y hy => hu y ?_⟩
  intro g
  obtain ⟨a,rfl⟩ := D.surjective g
  exact (eq a y).mpr (hy a)

/-- Once the stable words are transported additively, each coordinate
functional lifts to a cooperation with the prescribed Kronecker values. -/
lemma realizeWord [Fact p.Prime] (hd : Duality E S (field.{0} p)) (a : Words E S p)
    (j : ℕ) [Finite (E ⟶ S j ⊗ E)]
    (e : (E ⟶ S j ⊗ E) ≃+ CoefficientsAt p j)
    (he : ∀ v, e (a j v) = Finsupp.single v 1) (w : StableWord p j) :
    ∃ x : HH E S j, dualTo E S p a x w.val := by
  classical
  obtain ⟨c,_⟩ := hd.2 j
  let b := c.trans AddEquiv.ulift
  let η := (ρ_ (S j)).inv ≫ S j ◁ (MonObj.one (X := E))
  let f : (E ⟶ S j ⊗ E) →+ (S j ⟶ S j ⊗ E) :=
    { toFun z := b.symm (e z w * b η)
      map_zero' := by simp
      map_add' x y := by simp [add_mul] }
  obtain ⟨x,hx,_⟩ := kronecker hd j f
  refine ⟨x,fun v => ?_⟩
  rw [hx]
  change b.symm (e (a j v) w * b η) = _
  rw [he,Finsupp.single_apply]
  by_cases h : v = w
  · subst v; simp [η]
  · have hv : v.val ≠ w.val := fun h' => h (Subtype.ext h')
    simp [h,hv]

end

open JointGeometry.Spectra.Specs HomologicalComplex EMNormalization EMRepresentSpec
open ProductSpec SmashSpec

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {X : BasedSpace.{0}} {n j : ℕ}

lemma change_cancel (e : A ≃+ B) (x : H X A n) :
    changeH e.symm.toAddMonoidHom.toIntLinearMap X n (changeH e.toAddMonoidHom.toIntLinearMap X n x) = x := by
  have hc : coeffCochains e.toAddMonoidHom.toIntLinearMap X ≫ coeffCochains e.symm.toAddMonoidHom.toIntLinearMap X =
      𝟙 (RC (pt X) A) := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    apply LinearMap.ext
    intro v
    exact e.symm_apply_apply ((show (OrdinarySpec.red X).X i →ₗ[ℤ] A from g) v)
  change (homologyMap (coeffCochains e.toAddMonoidHom.toIntLinearMap X) (n : ℤ) ≫
    homologyMap (coeffCochains e.symm.toAddMonoidHom.toIntLinearMap X) _) x = _
  rw [← homologyMap_comp,hc,homologyMap_id]
  rfl

def coeff (e : A ≃+ B) (X : BasedSpace.{0}) (n : ℕ) : H X A n ≃+ H X B n where
  toFun := changeH e.toAddMonoidHom.toIntLinearMap X n
  invFun := changeH e.symm.toAddMonoidHom.toIntLinearMap X n
  left_inv := change_cancel e
  right_inv := change_cancel e.symm
  map_add' := map_add (changeH e.toAddMonoidHom.toIntLinearMap X n).hom

lemma lifted (x : H X (ZMod p) n) :
    liftClass x (coeff AddEquiv.ulift.symm X n x) := by
  let m : ZMod p →ₗ[ℤ] field.{0} p := AddEquiv.ulift.symm.toAddMonoidHom.toIntLinearMap
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((RC (pt X) (ZMod p)).homologyπ (n : ℤ))).mp inferInstance x
  refine ⟨a,cyclesMap (coeffCochains m X) (n : ℤ) a,rfl,?_,?_⟩
  · exact (congrArg (fun f => f a) (homologyπ_naturality (coeffCochains m X) (n : ℤ))).symm
  · intro z
    rw [coeff_val]
    rfl

abbrev StableOps (A : Type) [AddCommGroup A] (j : ℕ) :=
  {t : Values A A 0 j // Stable A A 0 j t}

def conjugate (e : A ≃+ B) (t : StableOps A j) : StableOps B j := by
  refine ⟨fun n X h x => coeff e X _ (t.val n X h (coeff e.symm X _ x)),?_,?_⟩
  · intro n X Y hx hy f x
    change changeH _ _ _ (t.val _ _ _ (changeH _ _ _ (pullH _ _ _ _))) = _
    rw [coeff_natural,t.property.1,coeff_natural]
    rfl
  · intro n X hx hs x y h
    exact susp_change _ hx (t.property.2 n X hx hs _ _ (susp_change _ hx h))

lemma conjugate_cancel (e : A ≃+ B) (t : StableOps A j) :
    conjugate e.symm (conjugate e t) = t := by
  apply Subtype.ext
  funext n X h x
  change coeff e.symm X _ (coeff e X _ (t.val n X h (coeff e.symm X _ (coeff e X _ x)))) = _
  change (coeff e X _).symm (coeff e X _ (t.val n X h ((coeff e X _).symm (coeff e X _ x)))) = _
  rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]

def fieldOps (p j : ℕ) : StableOps (field.{0} p) j ≃ Ops p j :=
  let e : field.{0} p ≃+ ZMod p := AddEquiv.ulift
  let c : StableOps (field.{0} p) j ≃ StableOps (ZMod p) j :=
    ⟨conjugate e,conjugate e.symm,conjugate_cancel e,conjugate_cancel e.symm⟩
  c.trans {
    toFun := fun t => ⟨turn _ _ _ _ t.val,(ModOperations.turnIff _).mpr t.property⟩
    invFun := fun t => ⟨turn _ _ _ _ t.val, (ModOperations.turnIff _).mp
      (by rw [ModOperations.turnTwice]; exact t.property)⟩
    left_inv := fun t => Subtype.ext (ModOperations.turnTwice t.val)
    right_inv := fun t => Subtype.ext (ModOperations.turnTwice t.val) }

end
section
open UniversalOddIndependence (transport)
open SteenrodBasis (sequenceOf)
variable {j : ℕ} {ι : Family.{0}} {A : ∀ n, Action p n}

lemma sums_add [NeZero p] {G : Type} [AddCommGroup G] (v : StableWord p j → G)
    (a b : CoefficientsAt p j) (hk : ∀ x : G, p • x = 0) :
    (a+b).sum (fun w r => r.val • v w) =
      a.sum (fun w r => r.val • v w) + b.sum (fun w r => r.val • v w) := by
  refine Finsupp.sum_add_index' (fun i => by simp) ?_
  intro i x y
  rw [← add_smul]
  rw [ZMod.val_add]
  exact (show ∀ n : ℕ, (n % p) • v i = n • v i from fun n => by
    calc
      _ = (n % p + p * (n / p)) • v i := by
        rw [add_smul,mul_comm p,mul_smul,hk,smul_zero,add_zero]
      _ = _ := by rw [Nat.mod_add_div]) _

lemma zadd {G : Type} [AddCommGroup G] (r : ℤ) (x y : G) :
    r • (x+y) = r • x + r • y := smul_add _ _ _

lemma sequence_add [NeZero p] (a b : CoefficientsAt p j) (n : ℕ) :
    sequenceOf ι A (a+b) n = sequenceOf ι A a n + sequenceOf ι A b n := by
  let v := fun w : StableWord p j => stableValue (A (0+n)) (ι (ZMod p) (0+n)) w
  have add := sums_add v a b UniversalSquareStep.annihilated
  let t := transport (U := UniversalHomologySpec.space p (0+n)) p (Nat.add_comm (0+n) j)
  let s := transport (U := UniversalHomologySpec.space p (0+n)) p
    (show j+(0+n)=j+n by omega)
  exact (congrArg (fun z => s (orient (0+n) • t z)) add).trans
    (by rw [map_add,zadd,map_add]; rfl)

lemma coordinatesOfMaps [NeZero p] {V : Type 1} [AddCommGroup V]
    (hb : Basis ι A) (hs : ∀ n, 0 < n → StableBasis (A n) (ι (ZMod p) n))
    (w : V ≃ StableOps (field.{0} p) j)
    (ha : ∀ a b n X hx x, (w (a+b)).val n X hx x =
      (w a).val n X hx x + (w b).val n X hx x) :
    Finite V ∧ ∃ e : V ≃+ CoefficientsAt p j,
      ∀ a n (hx : Nonempty (Spaces.basedCells (K (ZMod p) (0+n)))),
        (w a).val n _ hx (coeff AddEquiv.ulift.symm _ _ (ι (ZMod p) (0+n))) =
          orient (j+n) • coeff AddEquiv.ulift.symm _ _ (sequenceOf ι A (e a) n) := by
  obtain ⟨_,hf,b,hb'⟩ := hb j
  let W := w.trans (fieldOps p j)
  let e := W.trans b.symm
  have eq (a : V) (n : ℕ) (hx : Nonempty (Spaces.basedCells (K (ZMod p) (0+n)))) :
      orient (j+n) • coeff AddEquiv.ulift _ _
        ((w a).val n _ hx (coeff AddEquiv.ulift.symm _ _ (ι (ZMod p) (0+n)))) =
        sequenceOf ι A (e a) n := by
    have h := hb' (e a) n hx
    rw [show b (e a) = W a from b.apply_symm_apply _] at h
    change orient (j+n) • coeff AddEquiv.ulift _ _
      ((w a).val n _ hx (coeff AddEquiv.ulift.symm _ _
        (orient (0+n) • orient (0+n) • ι (ZMod p) (0+n)))) = _ at h
    rw [ModOperations.orient_cancel] at h
    exact h
  have add (a d : V) : e (a+d) = e a + e d := by
    apply (SteenrodBasis.coord_bij hs (Nat.lt_succ_self j)).1
    let hx := EMLetters.cells (ZMod p) (0+(j+1))
    change sequenceOf ι A _ _ = sequenceOf ι A _ _
    rw [sequence_add,← eq _ _ hx,← eq _ _ hx,← eq _ _ hx,ha,map_add,zadd]
  refine ⟨Finite.of_injective W W.injective,⟨e,add⟩,?_⟩
  intro a n hx
  change _ = orient (j+n) • coeff AddEquiv.ulift.symm _ _ (sequenceOf ι A (e a) n)
  rw [← eq a n hx,map_zsmul,ModOperations.orient_cancel]
  exact ((coeff (AddEquiv.ulift : field.{0} p ≃+ ZMod p) _ _).symm_apply_apply _).symm

end
section
open Cohomology
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}

omit [SymmetricCategory C] [MonObj E] in
lemma action_add [∀ X : C, (tensorLeft X).Additive]
    {D : CW.{0} → C}
    (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))
    (m : Grades S) (w : Operations E S (field.{0} p))
    (act : ∀ k l a n (X : CW.{0}) x,
      e (l+n) X ((w k l a).val n X.val X.property.2 x) =
        composeOp E a (e (k+n) X x) ≫ (m (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E)
    (j : ℕ) (a b : E ⟶ S ((j : ℤ) - ↑(0 : ℕ)) ⊗ E) n X hx x :
    (w 0 j (a+b)).val n X hx x = (w 0 j a).val n X hx x + (w 0 j b).val n X hx x := by
  let Y : CW.{0} := ⟨X,ModOperations.Circle.convenient hx,hx⟩
  apply (e (j+n) Y).injective
  have add : S (↑(0+n : ℕ)) ◁ (a+b) = S (↑(0+n : ℕ)) ◁ a + S (↑(0+n : ℕ)) ◁ b :=
    (tensorLeft (S (↑(0+n : ℕ)))).map_add (f := a) (g := b)
  rw [map_add (e (j+n) Y)]
  erw [act 0 j (a+b) n Y x,act 0 j a n Y x,act 0 j b n Y x]
  simp only [composeOp,add,Preadditive.add_comp,Preadditive.comp_add]

/-- A test on the singletons suffices because the additive group of
the prime field is generated by one. -/
lemma singleton_ext {I G : Type*} [AddCommGroup G] {f g : (I →₀ ZMod p) →+ G}
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) : f = g := by
  apply Finsupp.addHom_ext
  intro i r
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective r
  have hr : Finsupp.single i r = z • Finsupp.single i (1 : ZMod p) := by
    change Finsupp.singleAddHom i r = z • Finsupp.singleAddHom i (1 : ZMod p)
    rw [← map_zsmul,zsmul_one,hz]
  rw [hr,map_zsmul,map_zsmul,h]

/-- The evaluation matrix against all admissible words gives coordinates
on homology. This uses the finite-dimensional bidual in the surjectivity
and the injectivity arguments. -/
lemma dualBasis [(tensorRight E).Additive] [Fact p.Prime] (hd : Duality E S (field.{0} p)) (a : Words E S p)
    (j : ℕ) [Finite (E ⟶ S j ⊗ E)]
    (e : (E ⟶ S j ⊗ E) ≃+ CoefficientsAt p j)
    (he : ∀ v, e (a j v) = Finsupp.single v 1) :
    ∃ (c : (S j ⟶ S j ⊗ E) ≃+ ZMod p)
      (d : HH E S j ≃+ (StableWord p j → ZMod p)),
      c ((ρ_ (S j)).inv ≫ S j ◁ MonObj.one) = 1 ∧
      ∀ x v, d x v = c (x ≫ evalMap E (a j v)) := by
  obtain ⟨c,_,hc⟩ := hd.2 j
  obtain ⟨b,hb⟩ := hc E
  obtain ⟨r,hr⟩ := ModOperations.normalize (c.trans AddEquiv.ulift)
  let F : HH E S j →+ (StableWord p j → ZMod p) :=
    { toFun x v := r (x ≫ evalMap E (a j v))
      map_zero' := by ext v; simp
      map_add' x y := by ext v; simp only [Preadditive.add_comp,map_add,Pi.add_apply] }
  have inj : Function.Injective F := by
    intro x y h
    let g (z : HH E S j) : CoefficientsAt p j →+ field.{0} p :=
      { toFun t := b (e.symm t) z
        map_zero' := by simp
        map_add' s t := by simp }
    have ge : g x = g y := by
      apply singleton_ext
      intro v
      rw [← he]
      change b (e.symm (e _)) _ = b (e.symm (e _)) _
      rw [e.symm_apply_apply,hb,hb]
      exact congrArg c (r.injective (congrFun h v))
    let L := c.symm.toAddMonoidHom.comp ((g x).comp e.toAddMonoidHom)
    obtain ⟨z,_,hu⟩ := kronecker hd j L
    have hz (t : HH E S j) (ht : g x = g t) : t = z := by
      apply hu
      intro u
      change _ = c.symm (g x (e u))
      rw [ht]
      change _ = c.symm (b (e.symm (e u)) t)
      rw [e.symm_apply_apply,hb,c.symm_apply_apply]
    exact (hz x rfl).trans (hz y ge).symm
  have sur : Function.Surjective F := by
    intro y
    let f (i : StableWord p j) : ZMod p →+ ZMod p :=
      { toFun z := z * y i
        map_zero' := zero_mul _
        map_add' _ _ := add_mul _ _ _ }
    let L := r.symm.toAddMonoidHom.comp ((Finsupp.liftAddHom f).comp e.toAddMonoidHom)
    obtain ⟨x,hx,_⟩ := kronecker hd j L
    refine ⟨x,funext fun i => ?_⟩
    change r (x ≫ evalMap E (a j i)) = y i
    rw [hx]
    change r (r.symm (Finsupp.liftAddHom f (e (a j i)))) = _
    rw [r.apply_symm_apply,he,Finsupp.liftAddHom_apply_single]
    exact one_mul _
  exact ⟨r,AddEquiv.ofBijective F ⟨inj,sur⟩,hr,fun _ _ => rfl⟩

lemma dualGenerators [(tensorRight E).Additive] [Fact p.Prime] (hd : Duality E S (field.{0} p))
    (ι : Family.{0}) (A : ∀ n, Action p n)
    (hb : Basis ι A) (hs : ∀ n, 0 < n → StableBasis (A n) (ι (ZMod p) n))
    (w : ∀ j : ℕ, (E ⟶ S j ⊗ E) ≃ StableOps (field.{0} p) j)
    (ha : ∀ j a b n X hx x, (w j (a+b)).val n X hx x =
      (w j a).val n X hx x + (w j b).val n X hx x) :
    ∃ (a : Words E S p) (ξ : ∀ k, HH E S (xiDeg p k)) (τ : ∀ k, HH E S (tauDeg p k)),
      (∀ j, ∃ (c : (S (j : ℕ) ⟶ S j ⊗ E) ≃+ ZMod p)
        (d : HH E S j ≃+ (StableWord p j → ZMod p)),
        c ((ρ_ (S j)).inv ≫ S j ◁ MonObj.one) = 1 ∧
        ∀ x v, d x v = c (x ≫ evalMap E (a j v))) ∧
      (∀ j v n (hx : Nonempty (Spaces.basedCells (K (ZMod p) (0+n)))),
        (w j (a j v)).val n _ hx (coeff AddEquiv.ulift.symm _ _ (ι (ZMod p) (0+n))) =
          orient (j+n) • coeff AddEquiv.ulift.symm _ _
            (SteenrodBasis.sequenceOf ι A (Finsupp.single v 1) n)) ∧
      (∀ k, dualTo E S p a (ξ k) (tower p k)) ∧
      (p ≠ 2 → ∀ k, dualTo E S p a (τ k) (tower p k ++ [0])) := by
  have h := fun j => coordinatesOfMaps hb hs (w j) (ha j)
  choose e he using fun j => (h j).2
  let a : Words E S p := fun j v => (e j).symm (Finsupp.single v 1)
  have ea (j) v : e j (a j v) = Finsupp.single v 1 := (e j).apply_symm_apply _
  have get (j) (v : StableWord p j) : ∃ x : HH E S j, dualTo E S p a x v.val := by
    let := (h j).1
    exact realizeWord hd a j (e j) (ea j) v
  have hp : p.Prime := Fact.out
  choose ξ hξ using fun k => get _ (xiWord hp k)
  have tt : ∃ τ : ∀ k, HH E S (tauDeg p k),
      p ≠ 2 → ∀ k, dualTo E S p a (τ k) (tower p k ++ [0]) := by
    by_cases h2 : p = 2
    · exact ⟨fun _ => 0,fun h' => (h' h2).elim⟩
    choose τ hτ using fun k => get _ (tauWord hp h2 k)
    exact ⟨τ,fun _ => hτ⟩
  obtain ⟨τ,hτ⟩ := tt
  have bases := fun j => let _ := (h j).1; dualBasis hd a j (e j) (ea j)
  refine ⟨a,ξ,τ,bases,?_,hξ,hτ⟩
  intro j v n hx
  rw [he j,ea]
end

open TheoriesSpec Cohomology IndexGeometry.TOP05.Sequential CategoryTheory.Limits
open OrdinarySpectrumSpec

namespace Split
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {T : ℕ → C} (u : T 0 ≅ 𝟙_ C) (s : ∀ n, T (n+1) ≅ T n ⊗ T 1)

def join (i : ℕ) : ∀ j : ℕ, T (i+j) ≅ T i ⊗ T j
  | 0 => (ρ_ (T i)).symm ≪≫ tensorIso (Iso.refl _) u.symm
  | j+1 => s (i+j) ≪≫ tensorIso (join i j) (Iso.refl _) ≪≫
      (α_ (T i) (T j) (T 1)) ≪≫ tensorIso (Iso.refl _) (s j).symm

lemma zero (i : ℕ) : (join u s i 0).hom = (ρ_ (T i)).inv ≫ T i ◁ u.inv := by
  simp [join]

lemma succ (i j : ℕ) :
    (join u s i (j+1)).hom = (s (i+j)).hom ≫ (join u s i j).hom ▷ T 1 ≫
      (α_ _ _ _).hom ≫ T i ◁ (s j).inv := by simp [join]

lemma move {n m : ℕ} (h : n = m) :
    eqToHom (congrArg T (congrArg Nat.succ h)) ≫ (s m).hom =
      (s n).hom ≫ (eqToHom (congrArg T h)) ▷ T 1 := by subst m; simp

lemma assoc (i j k : ℕ) :
    eqToHom (congrArg T (Nat.add_assoc i j k).symm) ≫ (join u s (i+j) k).hom ≫
      (join u s i j).hom ▷ T k ≫ (α_ _ _ _).hom =
    (join u s i (j+k)).hom ≫ T i ◁ (join u s j k).hom := by
  induction k with
  | zero =>
    simp only [Nat.add_zero,eqToHom_refl,Category.id_comp,zero,whiskerLeft_comp,Category.assoc]
    rw [whisker_exchange_assoc,← rightUnitor_inv_naturality_assoc,
        associator_naturality_right,rightUnitor_tensor_inv]
    simp
  | succ k ih =>
    erw [succ u s (i+j) k,succ u s i (j+k),succ u s j k,Category.assoc,← Category.assoc,move s (Nat.add_assoc i j k).symm]
    simp only [Category.assoc,whiskerLeft_comp]
    rw [whisker_exchange_assoc, associator_naturality_right,
      ← associator_naturality_left_assoc, ← pentagon_assoc,
      ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
      ← associator_naturality_middle_assoc]
    simp only [← comp_whiskerRight_assoc]
    rw [ih]

variable {B : C} [MonObj B]
def times {i j : ℕ} (x : T i ⟶ B) (y : T j ⟶ B) : T (i+j) ⟶ B :=
  (join u s i j).hom ≫ (x ⊗ₘ y) ≫ MonObj.mul

lemma times_unit {i : ℕ} (x : T i ⟶ B) :
    times u s x (u.hom ≫ MonObj.one) = x := by
  rw [times,zero,Category.assoc,MonoidalCategory.tensorHom_def,Category.assoc,whisker_exchange_assoc,whiskerLeft_comp,Category.assoc,
      ← whiskerLeft_comp_assoc,Iso.inv_hom_id,
      whiskerLeft_id,Category.id_comp,MonObj.mul_one]
  rw [rightUnitor_naturality]
  simp

lemma times_assoc {i j k : ℕ} (x : T i ⟶ B) (y : T j ⟶ B) (z : T k ⟶ B) :
    eqToHom (congrArg T (Nat.add_assoc i j k).symm) ≫ times u s (times u s x y) z =
      times u s x (times u s y z) := by
  have left {W X Y : C} (f : W ⟶ X) (g : X ⟶ B) (h : Y ⟶ B) :
      ((f ≫ g) ⊗ₘ h) = f ▷ Y ≫ (g ⊗ₘ h) := by
    simp only [MonoidalCategory.tensorHom_def,comp_whiskerRight,Category.assoc]
  have right {W X Y : C} (f : W ⟶ X) (g : X ⟶ B) (h : Y ⟶ B) :
      (h ⊗ₘ (f ≫ g)) = Y ◁ f ≫ (h ⊗ₘ g) := by
    simp only [MonoidalCategory.tensorHom_def,whiskerLeft_comp,whisker_exchange_assoc]
  simp only [times,left,right,Category.assoc]
  have l : (x ⊗ₘ y) ▷ T k ≫ (MonObj.mul (X := B) ⊗ₘ z) =
      ((x ⊗ₘ y) ⊗ₘ z) ≫ MonObj.mul ▷ B := by
    rw [MonoidalCategory.tensorHom_def (MonObj.mul (X := B)),MonoidalCategory.tensorHom_def (x ⊗ₘ y),Category.assoc,whisker_exchange]
  have r : T i ◁ (y ⊗ₘ z) ≫ (x ⊗ₘ MonObj.mul (X := B)) =
      (x ⊗ₘ y ⊗ₘ z) ≫ B ◁ MonObj.mul := by
    rw [MonoidalCategory.tensorHom_def x,MonoidalCategory.tensorHom_def x,Category.assoc,whisker_exchange_assoc]
  rw [← Category.assoc _ (MonObj.mul ⊗ₘ z),l,← Category.assoc _ (x ⊗ₘ MonObj.mul),r,
    Category.assoc,Category.assoc,MonObj.mul_assoc,associator_naturality_assoc]
  simp only [← Category.assoc]
  have h := assoc u s i j k
  simp only [← Category.assoc] at h
  rw [h]
end Split

section
set_option linter.unusedSectionVars false

namespace Split
open BraidedCategory
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {T : ℕ → C} (u : T 0 ≅ 𝟙_ C) (s : ∀ n, T (n+1) ≅ T n ⊗ T 1)

def part (i j n : ℕ) (h : n = i+j) : T n ≅ T i ⊗ T j :=
  eqToIso (congrArg T h) ≪≫ join u s i j

@[reassoc] lemma part_assoc (i j k ij jk n : ℕ) (a : ij = i+j) (b : jk = j+k)
    (c : n = ij+k) (d : n = i+jk) :
    (part u s ij k n c).hom ≫ (part u s i j ij a).hom ▷ T k ≫ (α_ _ _ _).hom =
    (part u s i jk n d).hom ≫ T i ◁ (part u s j k jk b).hom := by
  subst ij jk
  subst_vars
  simp only [part,Iso.trans_hom,eqToIso.hom,eqToHom_refl,Category.id_comp,Category.assoc]
  rw [← assoc u s i j k,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]

variable [SymmetricCategory C] [Preadditive C] (E : C)
def Related {X Y : C} (z : ℤ) (f g : X ⟶ Y) : Prop :=
  f ▷ E = z • g ▷ E

variable {E} {X Y A B : C} {z z' : ℤ} {f g : X ⟶ Y}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]

lemma Related.pre (h : Related E z f g) (a : A ⟶ X) : Related E z (a ≫ f) (a ≫ g) := by
  unfold Related at *
  rw [comp_whiskerRight,comp_whiskerRight,h,Preadditive.comp_zsmul]

lemma Related.post (h : Related E z f g) (b : Y ⟶ B) : Related E z (f ≫ b) (g ≫ b) := by
  unfold Related at *
  rw [comp_whiskerRight,comp_whiskerRight,h,Preadditive.zsmul_comp]

lemma Related.left (h : Related E z f g) (A : C) : Related E z (A ◁ f) (A ◁ g) := by
  unfold Related at *
  rw [← cancel_mono (α_ A Y E).hom,associator_naturality_middle,
    Preadditive.zsmul_comp,associator_naturality_middle,h]
  have H : A ◁ (z • g ▷ E) = z • A ◁ g ▷ E := (tensorLeft A).map_zsmul
  rw [H,Preadditive.comp_zsmul]

lemma Related.right (h : Related E z f g) (A : C) : Related E z (f ▷ A) (g ▷ A) := by
  have q := ((h.left A).pre (β_ X A).hom).post (β_ A Y).hom
  simp only [Category.assoc,braiding_naturality_right] at q
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding X A,Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc] at q
  exact q

lemma Related.chain {h : X ⟶ Y} (a : Related E z f g) (b : Related E z' g h) :
    Related E (z*z') f h := by
  unfold Related at *
  rw [a,b,mul_smul]

def Comm (E : C) (i j : ℕ) : Prop :=
  ∀ n (a : n = i+j) (b : n = j+i),
  Related E ((-1 : ℤ)^(i*j)) ((part u s i j n a).hom ≫ (β_ _ _).hom)
    (part u s j i n b).hom

lemma Comm.symm {i j : ℕ} (h : Comm u s E i j) : Comm u s E j i := by
  intro n a b
  have q := (h n b a).post (β_ (T j) (T i)).hom
  rw [Category.assoc,SymmetricCategory.braiding_swap_eq_inv_braiding (T i) (T j),Iso.hom_inv_id,Category.comp_id] at q
  unfold Related at *
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding (T i) (T j),mul_comm j,q,← mul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

lemma Comm.add {i j k : ℕ} (h : Comm u s E i j) (g : Comm u s E i k) :
    Comm u s E i (j+k) := by
  intro n a b
  let d := part u s j k (j+k) rfl
  have q := (((h (i+j) rfl (Nat.add_comm i j)).right (T k)).pre
    (part u s (i+j) k n (by omega)).hom).post
      ((α_ (T j) (T i) (T k)).hom ≫ T j ◁ (β_ (T i) (T k)).hom)
  have r := ((g (i+k) rfl (Nat.add_comm i k)).left (T j)).pre
    (part u s j (i+k) n (by omega)).hom
  simp only [comp_whiskerRight,Category.assoc] at q
  simp only [whiskerLeft_comp] at r
  rw [part_assoc_assoc u s j i k (i+j) (i+k) n (by omega) rfl (by omega) (by omega)] at q
  have hqr := q.chain r
  rw [← part_assoc u s j k i (j+k) (i+k) n rfl (by omega) b (by omega)] at hqr
  have aux {X Y Z : C} {f g : X ⟶ Y} (d : Y ⟶ Z) [IsIso d] (r : ℤ)
      (h : Related E r (f ≫ d) (g ≫ d)) : Related E r f g := by
    have a := h.post (inv d)
    simpa only [Category.assoc,IsIso.hom_inv_id,Category.comp_id] using a
  rw [mul_add,pow_add]
  apply aux (d.hom ▷ T i ≫ (α_ _ _ _).hom)
  rw [Category.assoc,← braiding_naturality_right_assoc,braiding_tensor_right_hom,
      Category.assoc,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  unfold d
  rw [← part_assoc_assoc u s i j k (i+j) (j+k) n rfl rfl (by omega) a,
    Iso.hom_inv_id_assoc]
  exact hqr

lemma left_join (i : ℕ) :
    (part u s 0 i i (by omega)).hom = (λ_ (T i)).inv ≫ u.inv ▷ T i := by
  have faithful {X Y : C} {f g : X ⟶ Y} (h : T 0 ◁ f = T 0 ◁ g) : f = g := by
    have q := congrArg (fun z => u.inv ▷ X ≫ z ≫ (u.hom ▷ Y) ≫ (λ_ Y).hom) h
    simp only [whisker_exchange_assoc,← comp_whiskerRight_assoc,Iso.inv_hom_id,
      id_whiskerRight,Category.id_comp,leftUnitor_naturality] at q
    exact (cancel_epi (λ_ X).hom).mp q
  apply faithful
  have q := part_assoc u s 0 0 i 0 i i rfl (by omega) (by omega) (by omega)
  apply (cancel_epi (part u s 0 i i (by omega)).hom).mp
  rw [← q]
  congr 1
  simp only [part,Iso.trans_hom,eqToIso.hom,eqToHom_refl,Category.id_comp]
  rw [zero,comp_whiskerRight,Category.assoc,associator_naturality_middle,whiskerLeft_comp,
    ← cancel_epi ((ρ_ (T 0)).hom ▷ T i),← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,Category.id_comp,← triangle_assoc,← whiskerLeft_comp_assoc,Iso.hom_inv_id,whiskerLeft_id,Category.id_comp]

lemma Comm.zero (i : ℕ) : Comm u s E i 0 := by
  intro n a b
  subst n
  unfold Related
  change ((part u s i 0 i rfl).hom ≫ (β_ (T i) (T 0)).hom) ▷ E = (-1 : ℤ)^(i*0) • (part u s 0 i i b).hom ▷ E
  rw [left_join u s i,mul_zero,pow_zero,one_smul]
  simp only [part,Iso.trans_hom,eqToIso.hom,eqToHom_refl,Category.id_comp,Split.zero,Category.assoc]
  rw [braiding_naturality_right,braiding_tensorUnit_right,Category.assoc,Iso.inv_hom_id_assoc]

lemma comm_all (hs : (β_ (T 1) (T 1)).hom ▷ E = -𝟙 _) (i j : ℕ) : Comm u s E i j := by
  have one : Comm u s E 1 1 := by
    intro n a b
    unfold Related
    rw [comp_whiskerRight,hs,Preadditive.comp_neg,Category.comp_id,mul_one,pow_one,neg_one_smul]
  have first (k : ℕ) : Comm u s E 1 k := by
    induction k with
    | zero => exact Comm.zero u s 1
    | succ k ih => exact Comm.add u s ih one
  induction j with
  | zero => exact Comm.zero u s i
  | succ j ih => exact Comm.add u s ih (Comm.symm u s (first i))
end Split
end

section Algebra
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  {E : C} [MonObj E] {S : ℤ → C}

lemma unit_tensor (u : S 0 ≅ 𝟙_ C) :
    unit E S u = u.hom ≫ MonObj.one (X := E ⊗ E) := by
  simp only [unit,RightBasisSpec.etaL,MonObj.tensorObj.one_def,MonoidalCategory.tensorHom_def]
  rw [rightUnitor_inv_naturality_assoc,unitors_inv_equal]

lemma mul_tensor (m : Join S) {i j : ℕ} (x : HH E S i) (y : HH E S j) :
    mul E S m x y = (m i j).hom ≫ (x ⊗ₘ y) ≫ MonObj.mul := by
  simp only [mul,homCross,MonObj.tensorObj.mul_def,MonoidalCategory.tensorHom_def,Category.assoc]

omit [MonoidalCategory C] [SymmetricCategory C] in
lemma cast_grade {i j : ℕ} (h : i = j) (Y : C) (x : S i ⟶ Y) :
    castGrade S h x = eqToHom (congrArg (fun n : ℕ => S n) h.symm) ≫ x := by
  subst j
  simp [castGrade]

def coherentJoin (u : S 0 ≅ 𝟙_ C) (t : Join S) : Join S :=
  Split.join (T := fun i : ℕ => S i) u (fun i => t i 1)

omit [SymmetricCategory C] in
lemma test_related [Preadditive C] {X Y B : C} {f g : X ⟶ Y} {z : ℤ}
    (h : Split.Related E z f g) (x : Y ⟶ B ⊗ E) : f ≫ x = z • (g ≫ x) := by
  have test (a : X ⟶ Y) : a ≫ x = (ρ_ X).inv ≫ X ◁ MonObj.one ≫
      a ▷ E ≫ RightBasisSpec.extend E x := by
    rw [whisker_exchange_assoc,← rightUnitor_inv_naturality_assoc,RightBasis.onGenerator]
  unfold Split.Related at h
  rw [test f,test g,h,Preadditive.zsmul_comp,Preadditive.comp_zsmul,Preadditive.comp_zsmul]

lemma mul_graded [Preadditive C] [IsCommMonObj E]
    [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
    (u : S 0 ≅ 𝟙_ C) (t : Join S)
    (hs : (β_ (S 1) (S 1)).hom ▷ E = -𝟙 _)
    (i j : ℕ) (x : HH E S i) (y : HH E S j) :
    mul E S (coherentJoin u t) x y =
      (-1 : ℤ)^(i*j) • castGrade S (Nat.add_comm j i) (mul E S (coherentJoin u t) y x) := by
  have h := Split.comm_all (T := fun i : ℕ => S i) u (fun i => t i 1) hs i j
    (i+j) rfl (Nat.add_comm i j)
  have q := test_related h ((y ⊗ₘ x) ≫ MonObj.mul (X := E ⊗ E))
  rw [Category.assoc,← BraidedCategory.braiding_naturality_assoc,IsCommMonObj.mul_comm] at q
  simp only [Split.part,Iso.trans_hom,eqToIso.hom,eqToHom_refl,Category.id_comp,Category.assoc] at q
  rw [mul_tensor,cast_grade,mul_tensor]
  exact q

lemma mul_assoc (u : S 0 ≅ 𝟙_ C) (t : Join S)
    (i j k : ℕ) (x : HH E S i) (y : HH E S j) (z : HH E S k) :
    let m := coherentJoin u t
    castGrade S (Nat.add_assoc i j k) (mul E S m (mul E S m x y) z) =
      mul E S m x (mul E S m y z) := by
  simp only [cast_grade,mul_tensor]
  exact Split.times_assoc (T := fun i : ℕ => S i) u (fun i => t i 1) x y z

lemma mul_unit (u : S 0 ≅ 𝟙_ C) (t : Join S) (i : ℕ) (x : HH E S i) :
    mul E S (coherentJoin u t) x (unit E S u) = x := by
  rw [unit_tensor,mul_tensor]
  exact Split.times_unit (T := fun i : ℕ => S i) u (fun i => t i 1) x

def identityOp (E : C) (u : S 0 ≅ 𝟙_ C) : E ⟶ S 0 ⊗ E :=
  (λ_ E).inv ≫ u.inv ▷ E

lemma unit_eval (u : S 0 ≅ 𝟙_ C) :
    unit E S u ≫ evalMap E (identityOp E u) =
      (ρ_ (S 0)).inv ≫ S 0 ◁ MonObj.one := by
  have h : unit E S u = u.hom ≫ MonObj.one ≫ (λ_ E).inv ≫ MonObj.one ▷ E := by
    rw [unit_tensor,MonObj.tensorObj.one_def,MonoidalCategory.tensorHom_def',
      leftUnitor_inv_naturality_assoc (MonObj.one (X := E))]
  rw [h,Category.assoc,Category.assoc,Category.assoc,ModOperations.evalUnit,identityOp,
    leftUnitor_inv_naturality_assoc,whisker_exchange,unitors_inv_equal,
    ← rightUnitor_inv_naturality_assoc u.inv]
  simp

omit [SymmetricCategory C] [MonObj E] in
lemma compose_identity {X Y : C} (u : S 0 ≅ 𝟙_ C) (x : X ⟶ Y ⊗ E) :
    composeOp E (identityOp E u) x ≫ (Y ◁ u.hom ≫ (ρ_ Y).hom) ▷ E = x := by
  simp only [composeOp,identityOp,comp_whiskerRight,whiskerLeft_comp,Category.assoc]
  rw [← associator_inv_naturality_middle_assoc,← whiskerLeft_comp_assoc Y (u.inv ▷ E),
    ← comp_whiskerRight,Iso.inv_hom_id]
  simp
end Algebra

section Shift
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [Preadditive C]
  {S : ℤ → C} {E : C} {D : CW.{0} → C}

def signedIso {U V : C} (f : U ≅ V) (i : ℕ) : U ≅ V where
  hom := orient i • f.hom
  inv := orient i • f.inv
  hom_inv_id := by
    rw [Preadditive.zsmul_comp,Preadditive.comp_zsmul,ModOperations.orient_cancel,f.hom_inv_id]
  inv_hom_id := by
    rw [Preadditive.zsmul_comp,Preadditive.comp_zsmul,ModOperations.orient_cancel,f.inv_hom_id]

variable (ι : Family.{0}) (A : ∀ n, Action p n)
  (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))
  (a : Words E S p)

abbrev universalSpace (p n : ℕ) : CW.{0} :=
  ⟨K (ZMod p) n,ModOperations.Circle.convenient (EMLetters.cells _ _),EMLetters.cells _ _⟩

def operationComparison (t : Join S) : Prop :=
  ∀ n, ∃ hx : IsObject (K (ZMod p) n),
    let X : CW.{0} := ⟨K (ZMod p) n,hx⟩
    ∃ x : H X.val (field.{0} p) n, liftClass (ι (ZMod p) n) x ∧
      ∀ j (v : StableWord p j), ∃ y : H X.val (field.{0} p) (n+j),
        liftClass (stableValue (A n) (ι (ZMod p) n) v) y ∧
        e (n+j) X y = composeOp E (a j v) (e n X x) ≫ (t n j).inv ▷ E

abbrev stageValue (n j : ℕ) (v : StableWord p j) :=
  stableValue (A n) (ι (ZMod p) n) v

lemma singleton_sequence [Fact p.Prime] (n j : ℕ) (v : StableWord p j) :
    SteenrodBasis.sequenceOf ι A (Finsupp.single v 1) n =
      regrade (show (0+n)+j = j+n by omega) (orient (0+n) • stageValue ι A (0+n) j v) := by
  have move {b c d : ℕ} (h : b = c) (k : c = d) (x : Group p (0+n) b) :
      regrade k (orient (0+n) • regrade h x) =
        regrade (h.trans k) (orient (0+n) • x) := by subst c; subst d; rfl
  unfold SteenrodBasis.sequenceOf coordinates
  rw [move,Finsupp.sum_single_index (by simp),ZMod.val_one,one_smul]

end Shift

section Normalize
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {S : ℤ → C} {E : C} [MonObj E] {D : CW.{0} → C}

def normWords (u : S 0 ≅ 𝟙_ C) (a : Words E S p) : Words E S p
  | 0, _ => identityOp E u
  | j+1, v => a (j+1) v

def normJoin (u : S 0 ≅ 𝟙_ C) (t : Join S) (i : ℕ) : ∀ j, S (↑(i+j : ℕ)) ≅ S i ⊗ S j
  | 0 => (ρ_ (S i)).symm ≪≫ tensorIso (Iso.refl _) u.symm
  | j+1 => t i (j+1)

def normXi (u : S 0 ≅ 𝟙_ C) (ξ : ∀ k, HH E S (xiDeg p k)) :
    ∀ k, HH E S (xiDeg p k)
  | 0 => castGrade S (show 0 = xiDeg p 0 by simp [xiDeg]) (unit E S u)
  | k+1 => ξ (k+1)

omit [Preadditive C] [SymmetricCategory C] in
lemma normXi_zero (u : S 0 ≅ 𝟙_ C) (ξ : ∀ k, HH E S (xiDeg p k)) :
    castGrade S (show xiDeg p 0 = 0 by simp [xiDeg]) (normXi (p := p) u ξ 0) = unit E S u := by
  rw [normXi,cast_grade,cast_grade,← Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp]

lemma dual_zero (hp : p.Prime) (u : S 0 ≅ 𝟙_ C) (a : Words E S p) :
    dualTo E S p (normWords u a) (unit E S u) [] := by
  intro v
  rw [UniversalHomology.zero_word hp.two_le v,ite_eq_left rfl,normWords,unit_eval]
  rfl

lemma dual_cast {i j : ℕ} (h : i = j) (a : Words E S p) (x : HH E S i) (w : Word) :
    dualTo E S p a (castGrade S h x) w ↔ dualTo E S p a x w := by
  subst j
  rfl

lemma dual_pos {i : ℕ} (hi : 0 < i) (u : S 0 ≅ 𝟙_ C) (a : Words E S p)
    (x : HH E S i) (w : Word) :
    dualTo E S p (normWords u a) x w ↔ dualTo E S p a x w := by
  cases i with
  | zero => omega
  | succ i => rfl

lemma xi_pos (hp : p.Prime) (k : ℕ) : 0 < xiDeg p (k+1) := by
  have h := Nat.one_lt_pow (show k+1 ≠ 0 by omega) hp.one_lt
  by_cases h2 : p = 2
  · subst p; simp only [xiDeg,ite_true]; omega
  rw [xiDeg,ite_eq_right h2]
  omega

lemma tau_pos (hp : p.Prime) (k : ℕ) : 0 < tauDeg p k := by
  have := pow_pos hp.pos k
  unfold tauDeg
  omega

omit [SymmetricCategory C] [MonObj E] in
lemma normComparison (hp : p.Prime) (ι : Family.{0}) (A : ∀ n, Action p n)
    (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))
    (a : Words E S p) (t : Join S) (h : operationComparison ι A e a t)
    (u : S 0 ≅ 𝟙_ C) :
    operationComparison ι A e (normWords u a) (normJoin u t) := by
  intro n
  obtain ⟨hx,x,hx',hv⟩ := h n
  refine ⟨hx,x,hx',?_⟩
  intro j v
  cases j with
  | succ j => exact hv (j+1) v
  | zero =>
    have eq : stableValue (A n) (ι (ZMod p) n) v = ι (ZMod p) n := by
      obtain ⟨w,hw⟩ := v
      have he : w = [] := UniversalHomology.zero_word hp.two_le ⟨w,hw⟩
      subst w
      rfl
    rw [eq]
    refine ⟨x,hx',?_⟩
    simp only [normWords,normJoin,Iso.trans_inv,tensorIso_inv,Iso.symm_inv,Iso.refl_inv,
      id_tensorHom,compose_identity]
    rfl

lemma normBases (hp : p.Prime) (u : S 0 ≅ 𝟙_ C) {a : Words E S p}
    (ha : MilnorDetectionSpec.CoordinatesOnWords a) : MilnorDetectionSpec.CoordinatesOnWords (normWords u a) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rintro (_|j)
  · obtain ⟨c,d,hc,_⟩ := ha 0
    let v : StableWord p 0 := ⟨[],trivial,rfl⟩
    have : Unique (StableWord p 0) := ⟨⟨v⟩,fun w => Subtype.ext (UniversalHomology.zero_word hp.two_le w)⟩
    let F : HH E S 0 →+ (StableWord p 0 → ZMod p) :=
      { toFun x _ := c (x ≫ evalMap E (identityOp E u))
        map_zero' := by ext; simp
        map_add' x y := by ext; simp only [Preadditive.add_comp,map_add,Pi.add_apply] }
    have h1 : F (unit E S u) v = 1 := by
      change c (unit E S u ≫ evalMap E (identityOp E u)) = 1
      rw [unit_eval]
      exact hc
    have sur : Function.Surjective F := by
      intro f
      obtain ⟨z,hz⟩ := ZMod.intCast_surjective (f v)
      refine ⟨z • unit E S u,?_⟩
      rw [map_zsmul]
      funext w
      rw [Subsingleton.elim w v,Pi.smul_apply,h1,zsmul_one,hz]
    have inj : Function.Injective (F ∘ d.symm) := Finite.injective_iff_surjective.mpr (sur.comp d.symm.surjective)
    exact ⟨c,AddEquiv.ofBijective F ⟨fun x y h => d.injective (inj (by
      simp only [Function.comp_apply,d.symm_apply_apply,h])),sur⟩,hc,fun _ _ => rfl⟩
  · exact ha (j+1)

end Normalize

lemma negative_ops {ι : Family.{0}} (hr : Represents ι) (p k : ℕ) (hk : 0 < k) :
    Subsingleton {t : Values (field.{0} p) (field.{0} p) k 0 //
      Stable (field.{0} p) (field.{0} p) k 0 t} := by
  let e : field.{0} p ≃+ ZMod p := AddEquiv.ulift
  refine ⟨fun a b => Subtype.ext ?_⟩
  funext n X hx x
  obtain ⟨f,hf⟩ := ModOperations.representative hr hx (coeff e X (k+n) x)
  let Y := K (ZMod p) (k+n)
  let hy := EMLetters.cells (ZMod p) (k+n)
  let z := coeff e.symm Y (k+n) (ι (ZMod p) (k+n))
  have h : pullH f (field.{0} p) (k+n) z = x := by
    change pullH _ _ _ (changeH _ _ _ _) = _
    rw [← coeff_natural]
    unfold ev at hf
    rw [hf]
    exact change_cancel e x
  rw [← h,a.property.1 n X Y hx hy,b.property.1 n X Y hx hy]
  apply congrArg (pullH f (field.{0} p) (0+n))
  apply (coeff e Y (0+n)).injective
  exact (UniversalHomology.below (show 0+n < k+n by omega) _).trans
    (UniversalHomology.below (show 0+n < k+n by omega) _).symm

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}

lemma negative_homology [Fact p.Prime] {ι : Family.{0}} (hr : Represents ι)
    (hd : Duality E S (field.{0} p)) (w : Operations E S (field.{0} p))
    (i : ℤ) (hi : i < 0) : Subsingleton (S i ⟶ E ⊗ E) := by
  let k := (-i).toNat
  have hk : 0 < k := by unfold k; omega
  have sm : Subsingleton (E ⟶ S i ⊗ E) := by
    let := negative_ops hr p k hk
    rw [show i = ↑(0 : ℕ) - (k : ℤ) by unfold k; omega]
    exact (w k 0).injective.subsingleton
  obtain ⟨z,hz,hu⟩ := kronecker hd i 0
  have all (x : S i ⟶ E ⊗ E) : x = z := by
    apply hu
    intro a
    have ha : a = 0 := Subsingleton.elim _ _
    obtain ⟨c,_,hc⟩ := hd.2 i
    obtain ⟨d,h⟩ := hc E
    apply c.injective
    rw [← h,ha,map_zero]
    exact (map_zero c).symm
  exact ⟨fun x y => (all x).trans (all y).symm⟩
end

namespace SphereSwap
open EMAssembly ModOperations.Models ConvolutionSpec OrthogonalSpec
open OrthogonalComparison HomotopicalAlgebra EMSphereAssembly
open private smashQ from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3000000

lemma box_swap (P : Presentation.{0}) (X : CW.{0})
    (h : Nonempty (Spaces.basedCells (smash X.val X.val))) :
    letI := P.strict
    letI := P.sym
    (β_ (F₀ X) (F₀ X)).hom ≫ (box P X X h).hom =
      (box P X X h).hom ≫ Fmap (Y := sm X X h) (Z := sm X X h) (BH.swap X.val X.val).map := by
  let := P.strict
  let := P.sym
  obtain ⟨j,hj,sw⟩ := P.braid 0 0
  have hj' : j = OrthogonalSpec.unit 0 := by
    apply Convolution.jext
    intro v
    have he : joinV (0 : V 0) (0 : V 0) = v := by ext i; exact Fin.elim0 i
    have hv := Convolution.ofReal (hj 0 0)
    rw [he] at hv
    exact ⟨v,hv,Convolution.sUnit v⟩
  subst j
  rw [← cancel_mono (box P X X h).inv,← cancel_epi (box P X X h).inv]
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.inv_hom_id_assoc]
  apply Enriched.freeEquiv.injective
  apply BasedMap.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ X.val X.val).surjective z
  let g x y := (show Map _ _ from (box P X X h).inv).level 0
    (Enriched.generator (ExactSpec.space (sm X X h)) 0 (SpaceBridge.smashPoint _ _ x y))
  change (show Map _ _ from (β_ (F₀ X) (F₀ X)).hom).level 0 (g x y) = g y x
  unfold g
  erw [boxGen P h,boxGen P h,sw]
  exact (F₀ X ⊗ F₀ X).property.identity 0 _

lemma smash_swap (P : Presentation.{0}) (X : CW.{0})
    (h : Nonempty (Spaces.basedCells (smash X.val X.val))) :
    letI := P.derived
    letI := P.braiding
    (β_ (imageCW P X) (imageCW P X)).hom ≫ (smashIso P X X h).hom =
      (smashIso P X X h).hom ≫ pushCW P (sm X X h) (sm X X h) (BH.swap X.val X.val).map := by
  let := P.model
  let := P.strict
  let := P.sym
  let := P.closedCof
  let := P.derived
  let := P.braiding
  let := P.descent
  let Y := sm X X h
  let f := (BH.swap X.val X.val).map
  let W : CofibrantObject Sp.{0} := ⟨F₀ X,freeCof P X⟩
  have hd : (β_ (orthQ.obj (F₀ X)) (orthQ.obj (F₀ X))).hom ≫ (descentIso P X X).hom =
      (descentIso P X X).hom ≫ orthQ.map (β_ (F₀ X) (F₀ X)).hom :=
    (Functor.LaxBraided.braided (F := CofibrantObject.ι ⋙ orthQ) W W).symm
  have hs : (sigmaIso P Y).inv ≫ pushCW P Y Y f =
      orthQ.map (Fmap (Y := Y) (Z := Y) f) ≫ (sigmaIso P Y).inv := by
    rw [← cancel_mono (sigmaIso P Y).hom,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    erw [sigma_nat P (Y := Y) (Z := Y),Iso.inv_hom_id_assoc]
  simp only [smashIso,Iso.trans_hom,tensorIso_hom,Functor.mapIso_hom,Iso.symm_hom,Category.assoc]
  rw [hs,← Category.assoc,← BraidedCategory.braiding_naturality,Category.assoc,
    ← Category.assoc (β_ _ _).hom,hd,Category.assoc,← Functor.map_comp_assoc,
    box_swap P X h,Functor.map_comp_assoc]

open ModOperations RightBasisSpec
section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}

lemma sign_on_free [Fact p.Prime] [∀ Z : C, (tensorRight Z).Additive]
    (hd : Duality E S (field.{0} p)) {T : C} {i : ℤ} (m : T ⊗ T ≅ S i)
    (x : T ⊗ T ⟶ S i ⊗ E) (hx : x ≠ 0) (hs : (β_ T T).hom ≫ x = -x) :
    (β_ T T).hom ▷ E = -𝟙 ((T ⊗ T) ⊗ E) := by
  obtain ⟨c,_⟩ := hd.2 i
  let d := (preIso m.symm (S i ⊗ E)).trans (c.trans AddEquiv.ulift)
  have hn : d x ≠ 0 := (map_ne_zero_iff d d.injective).mpr hx
  have all (y : T ⊗ T ⟶ S i ⊗ E) : (β_ T T).hom ≫ y = -y := by
    obtain ⟨r,h⟩ := ZMod.intCast_surjective (d y / d x)
    have e : y = r • x := d.injective (by
      rw [map_zsmul,zsmul_eq_mul,h,div_mul_cancel₀ _ hn])
    rw [e,Preadditive.comp_zsmul,hs,smul_neg]
  let η := (ρ_ (S i)).inv ≫ (S i) ◁ (MonObj.one (X := E))
  have he (a : T ⊗ T ⟶ S i) : extend E (a ≫ η) = a ▷ E := by
    unfold RightBasisSpec.extend
    rw [comp_whiskerRight,Category.assoc]
    change a ▷ E ≫ extend E η = _
    unfold η; rw [RightBasis.extendGenerator,Category.comp_id]
  have h := congrArg (extend E) (all (m.hom ≫ η))
  rw [← Category.assoc,he,comp_whiskerRight,← neg_one_smul ℤ,Pairings.extendScalar,he,neg_one_smul] at h
  rw [← cancel_mono (m.hom ▷ E),h,Preadditive.neg_comp,Category.id_comp]
end

open EMHomologyRigidity (sphereCW)
open ModOperations.Coefficients

lemma sphere_sign {ι : Family.{0}} (hr : Represents ι) (hsu : SuspensionLaw ι) (hp : Products ι)
    (P : Presentation.{0}) [Preadditive Ho.{0}] (p : ℕ) [Fact p.Prime]
    (S : ℤ → Ho.{0}) :
    letI := P.derived
    letI := P.braiding
    let A := field.{0} p
    let R := OrthogonalSpec.restrict (EMSpec.HSp (Linearize.spectrum A))
    let E := underlying P R
    ∀ [MonObj E] [∀ Z : Ho.{0}, (tensorRight Z).Additive], Duality E S A →
    ∀ (_q : Coordinates (localizeSpectrum ⋙ P.comparison.functor) S),
      (β_ (S 1) (S 1)).hom ▷ E = -𝟙 ((S 1 ⊗ S 1) ⊗ E) := by
  let := P.derived
  let := P.braiding
  intro A R E inst add hd q
  obtain ⟨e,_,ne⟩ := spaceCoordinates P ι A hr hsu
    (fun n => S n ⊗ E) (fun n => q.expand n R)
  let X := sphereCW.{0} 1
  let h := joinCells.{0} 1 1
  let Y := sm X X h
  let f := (BH.swap X.val X.val).map
  obtain ⟨z,hz,hne⟩ := Pairings.firstProduct (A := A) hr hp 1 1
  have flip : (LinearMap.mul ℤ A).flip = LinearMap.mul ℤ A := by
    ext a b
    exact mul_comm _ _
  have hs := Circle.swap X.property.2 X.property.2 hz (t := z) (by rw [flip]; exact hz)
  change z = (-1 : ℤ)^(1*1) • pullH f A 2 z at hs
  rw [mul_one,pow_one,SteenrodBasis.neg_scalar] at hs
  have hs' : pushCW P Y Y f ≫ e 2 Y z = -e 2 Y z := by
    erw [← ne 2 Y Y f,← map_neg]
    exact congrArg (e 2 Y) (neg_eq_iff_eq_neg.mp hs.symm)
  let r : imageCW P X ≅ S 1 := sphereImage P S q 1
  let b := tensorIso r r
  let t : S 1 ⊗ S 1 ≅ S 2 := q.mul 1 1 2 (by decide)
  let y := (smashIso P X X h).hom ≫ e 2 Y z
  have hy : y ≠ 0 := by
    intro he
    apply hne
    apply (e 2 Y).injective
    rw [map_zero,← cancel_epi (smashIso P X X h).hom,comp_zero]
    exact he
  have hy' : (β_ (imageCW P X) (imageCW P X)).hom ≫ y = -y := by
    unfold y
    rw [← Category.assoc,smash_swap,Category.assoc,hs',Preadditive.comp_neg]
  apply sign_on_free hd t (b.inv ≫ y)
  · intro he
    exact hy (by rw [← cancel_epi b.inv,he,comp_zero])
  · rw [← Category.assoc,tensorIso_inv,← BraidedCategory.braiding_naturality,
      Category.assoc,hy',Preadditive.comp_neg]

end SphereSwap
lemma odd_square_zero {G : Type*} [AddCommGroup G] {d : ℕ} (ho : Odd p)
    (hd : Odd d) (x : G) (hk : p • x = 0)
    (hs : x = (-1 : ℤ)^(d*d) • x) : x = 0 := by
  rw [(hd.mul hd).neg_one_pow,neg_one_smul] at hs
  have h2 : (2 : ℕ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hs
  obtain ⟨k,h⟩ := ho
  rw [h,add_smul,mul_comm 2,mul_smul,h2,smul_zero,one_smul,zero_add] at hk
  exact hk

lemma odd_tau (hp : p.Prime) (k : ℕ) : Odd (tauDeg p k) := by
  have := pow_pos hp.pos k
  exact ⟨p^k-1,by unfold tauDeg; omega⟩

/-- Triangularity suffices with arbitrary nonzero diagonal, allowing signs
and changes of basis for spheres. -/
lemma triangular {I : Type} [Finite I] {G : Type*} [AddCommGroup G]
    [Fact p.Prime] {L : Type*} [LinearOrder L] (rank : I → L)
    (d : G ≃+ (I → ZMod p)) (v : I → G)
    (diag : ∀ i, d (v i) i ≠ 0)
    (bound : ∀ i j, d (v i) j ≠ 0 → i = j ∨ rank j < rank i) :
    Function.Bijective (fun a : I →₀ ZMod p => a.sum fun i r => r.val • v i) := by
  classical
  let f : (I →₀ ZMod p) → G := fun a => a.sum fun i r => r.val • v i
  have row (a : I →₀ ZMod p) (j : I) :
      d (f a) j = ∑ i ∈ a.support, a i * d (v i) j := by
    simp only [f,Finsupp.sum,map_sum,Finset.sum_apply,map_nsmul,Pi.smul_apply]
    simp only [nsmul_eq_mul,
      ZMod.natCast_zmod_val]
  have inj : Function.Injective f := by
    intro a b h
    have eq (j) : ∑ i ∈ (a-b).support, (a-b) i * d (v i) j = 0 := by
      let m (i : I) (r : ZMod p) := r * d (v i) j
      let t : (I →₀ ZMod p) →+ ZMod p :=
        { toFun c := c.sum m
          map_zero' := by simp
          map_add' _ _ := Finsupp.sum_add_index' (by simp [m]) (by simp [m,add_mul]) }
      change t (a-b) = _
      rw [map_sub,sub_eq_zero]
      exact (row a j).symm.trans ((congrArg (fun x => d x j) h).trans (row b j))
    by_contra hab
    obtain ⟨j,hj,hmax⟩ := (a-b).support.exists_max_image rank
      (Finsupp.support_nonempty_iff.mpr (sub_ne_zero.mpr hab))
    specialize eq j
    rw [Finset.sum_eq_single_of_mem j hj] at eq
    · exact (mul_ne_zero (Finsupp.mem_support_iff.mp hj) (diag j)) eq
    · intro i hi hij
      have hz : d (v i) j = 0 := by
        by_contra hn
        exact (hmax i hi).not_gt ((bound _ _ hn).resolve_left hij)
      rw [hz,mul_zero]
  let e := d.toEquiv.trans Finsupp.equivFunOnFinite.symm
  let : Finite (I →₀ ZMod p) := Finite.of_injective _ Finsupp.equivFunOnFinite.injective
  have hsur : Function.Surjective (e ∘ f) :=
    Finite.injective_iff_surjective.mp (e.injective.comp inj)
  exact ⟨inj,fun y => by
    obtain ⟨x,hx⟩ := hsur (e y)
    exact ⟨x,e.injective hx⟩⟩

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}

def monomial (u : S 0 ≅ 𝟙_ C) (m : Join S)
    (ξ : ∀ k, HH E S (xiDeg p k)) (τ : ∀ k, HH E S (tauDeg p k))
    {j : ℕ} (l : Index p j) : HH E S j :=
  castGrade S l.property.2.2.2.2
    (mul E S m (MilnorSpec.prod E S u m ξ l.val.1) (MilnorSpec.prod E S u m τ l.val.2))

end

open ExactSpec OddPowerSpec MilnorExpansionSpec MilnorProduct ModOperations.Pairings
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace Pair
open MilnorConvolutionSpec (Fn delta convolution indices test)
lemma valid {d : ℕ} (w : StableWord p d) : p = 2 → 0 ∉ w.val := by
  intro h
  subst p
  have hw := w.property.1
  generalize w.val = W at *
  induction W with
  | nil => simp
  | cons i W ih =>
    have hi : i ≠ 0 := by intro e; simp [admissible,e] at hw
    simp [hi.symm,ih hw.2]

variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive] [Fact p.Prime]
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p}
  (ex : Expansion ι A) (coord : MilnorDetectionSpec.CoordinatesOnWords a)

lemma movePair {i j : ℕ} (h : i = j) (x : HH E S i) :
    wordPair ex coord (castGrade S h x) = wordPair ex coord x := by subst j; rfl

/-- The expansion theorem determines the tower coefficient on every word. -/
lemma dual {i : ℕ} (x : HH E S i) (w : StableWord p i)
    (hw : ∃ k, w.val = tower p k ∨ (p ≠ 2 ∧ w.val = tower p k ++ [0]))
    (hx : dualTo E S p a x w.val) : wordPair ex coord x = delta p w.val := by
  classical
  funext W
  by_cases h : weight p W = i ∧ (p = 2 → 0 ∉ W)
  · obtain ⟨rfl,hv⟩ := h
    obtain ⟨_,hc,_⟩ := (coord (weight p W)).choose_spec
    unfold wordPair MilnorProductSpec.wordPair
    rw [dite_eq_left hv,dite_eq_left rfl]
    have q := (ex W hv).choose_spec
    have sum : (ex W hv).choose.sum (fun v r =>
        r * (coord _).choose (x ≫ evalMap E (a _ v))) = (ex W hv).choose w := by
      rw [Finsupp.sum]
      simp only [hx _]
      rw [Finset.sum_eq_single w]
      · rw [ite_eq_left rfl,hc,mul_one]
      · intro v _ hne
        simp [show v.val ≠ w.val from fun e => hne (Subtype.ext e)]
      · intro hn
        rw [Finsupp.notMem_support_iff.mp hn,zero_mul]
    refine sum.trans ?_
    obtain ⟨k,hk|⟨hp,hk⟩⟩ := hw
    · rw [q.2.2.1 k w hk,delta,hk]
    · rw [q.2.2.2 hp k w hk,delta,hk]
  · have he : W ≠ w.val := by rintro rfl; exact h ⟨w.property.2,valid w⟩
    rw [delta,ite_eq_right he]
    exact not_ne_iff.mp (mt (supported ex coord x W) h)

def Multiplicative (m : Join S) : Prop :=
  ∀ i j (x : HH E S i) (y : HH E S j),
    ∃ r : ZMod p, r ≠ 0 ∧ ∀ W, wordPair ex coord (mul E S m x y) W =
      r * convolution p (wordPair ex coord x) (wordPair ex coord y) W

def EvenProduct (m : Join S) : Prop :=
  ∀ i j (x : HH E S i) (y : HH E S j), (p = 2 ∨ (Even i ∧ Even j)) →
    wordPair ex coord (mul E S m x y) = convolution p (wordPair ex coord x) (wordPair ex coord y)

def Proportional {i : ℕ} (x : HH E S i) (f : Fn p) : Prop :=
  ∃ r : ZMod p, r ≠ 0 ∧ ∀ W, wordPair ex coord x W = r * f W

variable {m : Join S}
lemma times (hm : Multiplicative ex coord m)
    {i j : ℕ} {x : HH E S i} {y : HH E S j} {f g : Fn p}
    (hx : Proportional ex coord x f) (hy : Proportional ex coord y g) :
    Proportional ex coord (mul E S m x y) (convolution p f g) := by
  obtain ⟨r,hr,h⟩ := hm i j x y
  obtain ⟨s,hs,h'⟩ := hx
  obtain ⟨z,hz,h''⟩ := hy
  refine ⟨r*(s*z),mul_ne_zero hr (mul_ne_zero hs hz),fun W => ?_⟩
  rw [h,convolution,convolution, _root_.mul_assoc]
  simp only [h',h'',mul_mul_mul_comm s _ z,splitScale]

lemma list (hm : Multiplicative ex coord m) (u : S 0 ≅ 𝟙_ C)
    {d : ℕ → ℕ} (x : ∀ i, HH E S (d i)) (f : ℕ → Fn p)
    (l : List ℕ) (hx : ∀ i ∈ l, wordPair ex coord (x i) = f i) :
    Proportional ex coord (MilnorSpec.prod E S u m x l) (MilnorConvolutionSpec.prod p f l) := by
  induction l with
  | nil => exact MilnorProduct.unitLaw ex coord u
  | cons i l ih =>
    rw [MilnorSpec.prod,MilnorConvolutionSpec.prod]
    refine times ex coord hm ⟨1,one_ne_zero,fun W => ?_⟩ (ih fun j hj => hx j (by simp [hj]))
    rw [hx i (by simp),one_mul]

lemma tests (hp : p.Prime) (hm : Multiplicative ex coord m) (u : S 0 ≅ 𝟙_ C)
    {ξ : ∀ k, HH E S (xiDeg p k)} {τ : ∀ k, HH E S (tauDeg p k)}
    (hξ : ∀ k, wordPair ex coord (ξ k) = delta p (tower p k))
    (hτ : p ≠ 2 → ∀ k, wordPair ex coord (τ k) = delta p (tower p k ++ [0]))
    (j : ℕ) (w z : StableWord p j) :
    (monomial u m ξ τ (Exponents.correspondence hp j w) ≫ evalMap E (a j z) = 0 ↔
      test p (indices p w.val) z.val = 0) := by
  let b := Exponents.correspondence hp j w
  have h : b.val = indices p w.val := rfl
  have ht : Proportional ex coord (monomial u m ξ τ b) (test p b.val) := by
    unfold Proportional monomial
    rw [movePair]
    refine times ex coord hm
      (list ex coord hm u ξ (fun i => delta p (tower p i)) _ (fun i _ => hξ i))
      (list ex coord hm u τ (fun i => delta p (tower p i ++ [0])) _ ?_)
    intro i hi
    exact hτ (fun h2 => by rw [b.property.2.2.2.1 h2] at hi; contradiction) i
  obtain ⟨r,hr,he⟩ := ht
  rw [← h,← map_eq_zero_iff (coord j).choose (coord j).choose.injective,← stablePair ex coord,
    he,mul_eq_zero,or_iff_right hr]

lemma powers (hm : EvenProduct ex coord m) (u : S 0 ≅ 𝟙_ C)
    (hu : wordPair ex coord (unit E S u) = delta p [])
    {k : ℕ} {x : HH E S (xiDeg p k)} (hx : wordPair ex coord x = delta p (tower p k))
    (i : ℕ) : wordPair ex coord (MilnorSpec.power E S u m x (p^i)) =
      delta p ((tower p k).map (p^i * ·)) := by
  rw [← MilnorConvolution.frobeniusTower p Fact.out k i]
  generalize p^i = n
  induction n with
  | zero => rw [MilnorSpec.power, movePair,hu]; rfl
  | succ n ih =>
    rw [MilnorSpec.power, movePair,hm,ih,hx]; · rfl
    by_cases h : p = 2
    · exact Or.inl h
    have ev : Even (xiDeg p k) := by rw [xiDeg,ite_eq_right h]; exact even_two.mul_right _
    exact Or.inr ⟨ev.mul_left n,ev⟩
end Pair

namespace Split
open BraidedCategory
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C]
  {T : ℕ → C} (u : T 0 ≅ 𝟙_ C) (s : ∀ n, T (n+1) ≅ T n ⊗ T 1)

@[reassoc] lemma fuse (i j k ij jk n : ℕ) (a : ij = i+j) (b : jk = j+k)
    (c : n = ij+k) (d : n = i+jk) :
    T i ◁ (part u s j k jk b).inv ≫ (part u s i jk n d).inv =
    (α_ _ _ _).inv ≫ (part u s i j ij a).inv ▷ T k ≫ (part u s ij k n c).inv := by
  rw [← cancel_epi ((part u s i jk n d).hom ≫ T i ◁ (part u s j k jk b).hom)]
  conv_rhs => rw [← part_assoc u s i j k ij jk n a b c d]
  simp only [Category.assoc,← whiskerLeft_comp_assoc,← comp_whiskerRight_assoc,
    Iso.hom_inv_id,whiskerLeft_id,id_whiskerRight,Category.id_comp,Iso.hom_inv_id_assoc]

variable [SymmetricCategory C] [Preadditive C] {E : C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]

/-- Interchanging the two middle spheres contributes the twist of just those spheres. -/
lemma cross_fuse (hs : (β_ (T 1) (T 1)).hom ▷ E = -𝟙 _) (n l i j d : ℕ)
    (a : d = n+l+(i+j)) (b : d = n+i+(l+j)) :
    Related E ((-1 : ℤ)^(i*l))
      (tensorμ (T n) (T i) (T l) (T j) ≫
        ((join u s n l).inv ⊗ₘ (join u s i j).inv) ≫
          (part u s (n+l) (i+j) d a).inv)
      (((join u s n i).inv ⊗ₘ (join u s l j).inv) ≫
          (part u s (n+i) (l+j) d b).inv) := by
  have h := ((comm_all u s hs i l (i+l) rfl (by omega)).pre
    (part u s i l (i+l) rfl).inv).post (part u s l i (i+l) (by omega)).inv
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.inv_hom_id_assoc] at h
  have q := (((h.right (T j)).post (part u s (i+l) j (i+l+j) rfl).inv).left (T n)).post
    (part u s n (i+l+j) d (by omega)).inv
  have q' := q.pre ((α_ (T n) (T i) (T l ⊗ T j)).hom ≫ T n ◁ (α_ (T i) (T l) (T j)).inv)
  have r (i l w : ℕ) (g : w = i+l) (e : d = n+i+(l+j)) :
      ((join u s n i).inv ⊗ₘ (join u s l j).inv) ≫ (part u s (n+i) (l+j) d e).inv =
        (α_ (T n) (T i) (T l ⊗ T j)).hom ≫
          T n ◁ ((T i ◁ (join u s l j).inv) ≫ (part u s i (l+j) (w+j) (by omega)).inv) ≫
          (part u s n (w+j) d (by omega)).inv := by
    rw [MonoidalCategory.tensorHom_def',whiskerLeft_comp,Category.assoc,
      Category.assoc,← associator_naturality_right_assoc,fuse u s n i (l+j) (n+i) (w+j) d rfl (by omega) e (by omega),
      Iso.hom_inv_id_assoc]
    simp [part]
  rw [r l i (i+l) (by omega) a,r i l (i+l) rfl b,tensorμ]
  have step (i l w : ℕ) (g : w = i+l) :
      (T i ◁ (join u s l j).inv) ≫ (part u s i (l+j) (w+j) (by omega)).inv =
        (α_ _ _ _).inv ≫ (part u s i l w g).inv ▷ T j ≫ (part u s w j (w+j) rfl).inv := by
    simpa [part] using fuse u s i l j w (l+j) (w+j) g rfl rfl (by omega)
  rw [step i l (i+l) rfl,step l i (i+l) (by omega)]
  simp only [Category.assoc,whiskerLeft_comp,comp_whiskerRight,Iso.inv_hom_id_assoc] at q' ⊢
  rw [← whiskerLeft_comp_assoc _ (α_ _ _ _).hom,Iso.hom_inv_id,whiskerLeft_id,Category.id_comp]
  exact q'
end Split

namespace Pair
open MilnorConvolutionSpec (delta)
def high (p k i : ℕ) := (tower p (k-i)).map (p^i * ·)

lemma tower_len (p k : ℕ) : (tower p k).length = k := by
  induction k <;> simp_all [tower]

lemma cut (p k i : ℕ) (hi : i ≤ k) :
    high p k i ++ tower p i = tower p k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [high, Nat.add_sub_cancel_left]
  clear hi
  induction r with
  | zero => simp [tower]
  | succ r ih =>
    rw [← Nat.add_assoc, tower,List.map_cons,List.cons_append,ih,
      tower,pow_add]

lemma split_iff {k i : ℕ} (h : i ≤ k) (v w b : Word) :
    (v = high p k i ∧ w = tower p i ++ b) ↔
      v ++ w = tower p k ++ b ∧ w.length = i + b.length := by
  constructor
  · rintro ⟨rfl,rfl⟩
    rw [← List.append_assoc,cut p k i h,List.length_append,tower_len]
    exact ⟨rfl,rfl⟩
  rintro ⟨e,g⟩
  have len : v.length = k-i := by
    have f := congrArg List.length e
    simp only [List.length_append,tower_len] at f
    omega
  rw [← cut p k i h,List.append_assoc] at e
  exact List.append_inj e (by simp [high,tower_len,len])

variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive] [Fact p.Prime]
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p}
  (ex : Expansion ι A) (coord : MilnorDetectionSpec.CoordinatesOnWords a)
variable (u : S 0 ≅ 𝟙_ C) (t : Join S)

abbrev slice (m : Join S) (i j n : ℕ) (h : n = i+j) : S (n : ℕ) ≅ S i ⊗ S j :=
  eqToIso (congrArg (fun k : ℕ => S k) h) ≪≫ m i j

def Composition (m : Join S) : Prop :=
  ∀ n (x : HH E S n) i j (e : i+j = n) (v : StableWord p i) (w : StableWord p j),
    (x ≫ coact E E) ≫ contract E (a i v) (a j w) =
      (wordPair ex coord x (v.val ++ w.val)).val •
        ((slice m j i n (by omega)).hom ≫ gen _ E)

lemma two_neg : (-1 : ZMod 2) = 1 := by decide

include coord in
lemma sign_gen {i j n : ℕ} (h : n = i+j)
    (hs : (β_ (S 1) (S 1)).hom ▷ E = -𝟙 _)
    (he : p = 2 ∨ Even i ∨ Even j) :
    (slice (coherentJoin u t) i j n h).hom ≫ (β_ (S i) (S j)).hom ≫ gen _ E =
      (slice (coherentJoin u t) j i n (by omega)).hom ≫ gen _ E := by
  have H := Split.comm_all (T := fun i : ℕ => S i) u (fun i => t i 1) hs i j n h (by omega)
  have e := test_related H (gen _ E)
  rw [Category.assoc] at e
  refine e.trans ?_
  have g : (-1 : ZMod p)^(i*j) = 1 := by
    rcases he with rfl|h'|h'
    · rw [two_neg,one_pow]
    · exact (h'.mul_right j).neg_one_pow
    · exact (h'.mul_left i).neg_one_pow
  let f := (slice (coherentJoin u t) j i n (by omega)).inv
  rw [← cancel_mono (f ▷ E),Preadditive.zsmul_comp]
  apply (coord n).choose.injective
  rw [map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,g,one_mul]
  rfl

variable [IsCommMonObj E]

lemma singleTerm (hd : Duality E S (field.{0} p))
    (hs : (β_ (S 1) (S 1)).hom ▷ E = -𝟙 _)
    {i j n k l : ℕ} (x : HH E S i) (y : HH E S j) (e : i+j = n)
    (he : p = 2 ∨ Even i ∨ Even j)
    {X Y : Word} (hx : wordPair ex coord x = delta p X) (hy : wordPair ex coord y = delta p Y)
    (v : StableWord p k) (w : StableWord p l) (h : k+l = n) :
    pureTensor E S (coherentJoin u t) x y e ≫ contract E (a k v) (a l w) =
      if v.val = X ∧ w.val = Y then
        (slice (coherentJoin u t) l k n (by omega)).hom ≫ gen _ E else 0 := by
  by_cases q : i ≠ k ∨ j ≠ l
  · rw [MilnorDetection.mismatch hd a _ x y e v w q,ite_eq_right]
    rintro ⟨rfl,rfl⟩
    have h1 := (supported ex coord x v.val (by rw [hx]; simp [delta])).1
    have h2 := (supported ex coord y w.val (by rw [hy]; simp [delta])).1
    exact q.elim (fun g => g (h1.symm.trans v.property.2)) (fun g => g (h2.symm.trans w.property.2))
  push Not at q
  obtain ⟨rfl,rfl⟩ := q
  obtain ⟨_,hc,_⟩ := (coord i).choose_spec
  obtain ⟨_,hd',_⟩ := (coord j).choose_spec
  rw [MilnorDetection.matching a _ x y e v w _ _ hc hd',← stablePair ex coord,
    ← stablePair ex coord,hx,hy,cast_grade]
  by_cases b : v.val = X
  · by_cases c : w.val = Y
    · rw [ite_eq_left ⟨b,c⟩,delta,delta,ite_eq_left b,ite_eq_left c,
        ZMod.val_one,mul_one,one_smul]
      erw [← Category.assoc]
      exact sign_gen (coord := coord) u t e.symm hs he
    · simp [delta,c]
  · simp [delta,b]

/-- A nonzero summand is determined by the length of the right word.
The suffix is empty for ξ and consists of one Bockstein for τ. -/
lemma sumTerms (hd : Duality E S (field.{0} p))
    (hs : (β_ (S 1) (S 1)).hom ▷ E = -𝟙 _)
    (k n : ℕ) (b : Word) (d : ℕ → ℕ)
    (x : ∀ i : Fin (k+1), HH E S (p^i.val * xiDeg p (k-i.val)))
    (y : ∀ i, HH E S (d i))
    (h : ∀ i : Fin (k+1), p^i.val * xiDeg p (k-i.val) + d i.val = n)
    (hx : ∀ i, wordPair ex coord (x i) = delta p (high p k i.val))
    (hy : ∀ i, wordPair ex coord (y i) = delta p (tower p i ++ b))
    {r s : ℕ} (v : StableWord p r) (w : StableWord p s) (e : r+s = n) :
    (∑ i : Fin (k+1), pureTensor E S (coherentJoin u t) (x i) (y i.val) (h i)) ≫
      contract E (a r v) (a s w) =
      if v.val ++ w.val = tower p k ++ b ∧ b.length ≤ w.val.length then
        (slice (coherentJoin u t) s r n (by omega)).hom ≫ gen _ E else 0 := by
  rw [Preadditive.sum_comp]
  have ev (i : Fin (k+1)) : p = 2 ∨ Even (p^i.val * xiDeg p (k-i.val)) ∨ Even (d i.val) := by
    by_cases hp : p = 2
    · exact Or.inl hp
    rw [xiDeg,ite_eq_right hp]
    exact Or.inr (Or.inl ((even_two.mul_right _).mul_left _))
  have term (i : Fin (k+1)) := singleTerm ex coord u t hd hs (x i) (y i.val) (h i) (ev i) (hx i) (hy i.val) v w e
  have hit (i : Fin (k+1)) := split_iff (p := p) (Nat.le_of_lt_succ i.isLt) v.val w.val b
  simp_rw [term,hit]
  split
  · next hw =>
      have f := congrArg List.length hw.1
      rw [List.length_append,List.length_append,tower_len] at f
      let i : Fin (k+1) := ⟨w.val.length - b.length,by omega⟩
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),ite_eq_left ⟨hw.1,by dsimp [i];omega⟩]
      intro l _ hl
      apply ite_eq_right
      intro g
      exact hl (Fin.ext (by dsimp [i];omega))
  · next hw =>
      apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right (fun ⟨g,f⟩ => hw ⟨g,by omega⟩)

lemma coproducts (hd : Duality E S (field.{0} p))
    (hs : (β_ (S 1) (S 1)).hom ▷ E = -𝟙 _)
    (mul : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j)))
    (neg : ∀ i : ℤ, i < 0 → Subsingleton (S i ⟶ E ⊗ E))
    (fin : ∀ j, Finite (StableWord p j))
    (hp : p.Prime)
    (hc : Composition ex coord (coherentJoin u t))
    {ξ : ∀ k, HH E S (xiDeg p k)} {τ : ∀ k, HH E S (tauDeg p k)}
    (hu : wordPair ex coord (unit E S u) = delta p [])
    (hξ : ∀ k, wordPair ex coord (ξ k) = delta p (tower p k))
    (hτ : p ≠ 2 → ∀ k, wordPair ex coord (τ k) = delta p (tower p k ++ [0]))
    (hm : EvenProduct ex coord (coherentJoin u t)) :
    let m := coherentJoin u t
    (∀ k, ξ k ≫ coact E E = ∑ i : Fin (k+1),
        pureTensor E S m (power E S u m (ξ (k-i.val)) (p^i.val)) (ξ i.val) (xi_split hp k i)) ∧
    (∀ h : p ≠ 2, ∀ k, τ k ≫ coact E E = pureTensor E S m (τ k) (unit E S u) rfl +
        ∑ i : Fin (k+1),
          pureTensor E S m (power E S u m (ξ (k-i.val)) (p^i.val)) (τ i.val) (tau_split hp h k i)) := by
  let m := coherentJoin u t
  let x (k) (i : Fin (k+1)) := power E S u m (ξ (k-i.val)) (p^i.val)
  have hx (k) (i : Fin (k+1)) : wordPair ex coord (x k i) = delta p (high p k i.val) :=
    powers ex coord hm u hu (hξ _) _
  have det := MilnorDetection.detection hd ⟨u⟩ mul neg a coord fin
  constructor
  · intro k
    apply det
    intro i j e v w
    have g := sumTerms ex coord u t hd hs k _ [] _ (x k) ξ (xi_split hp k) (hx k)
      (fun i => by rw [List.append_nil,hξ]) v w e
    rw [hc _ _ _ _ e,hξ,g]
    by_cases h : v.val ++ w.val = tower p k <;> simp [delta,h,ZMod.val_one]
  intro h k
  apply det
  intro i j e v w
  have g := sumTerms ex coord u t hd hs k _ [0] _ (x k) τ (tau_split hp h k) (hx k) (hτ h) v w e
  rw [hc _ _ _ _ e,hτ h,Preadditive.add_comp,g,
    singleTerm ex coord u t hd hs (τ k) (unit E S u) rfl
      (Or.inr (Or.inr (Even.zero))) (hτ h k) hu v w e]
  by_cases b : w.val = []
  · by_cases c : v.val = tower p k ++ [0] <;> simp [delta,ZMod.val_one,b,c]
  · have hw : 1 ≤ w.val.length := List.length_pos_of_ne_nil b
    by_cases c : v.val ++ w.val = tower p k ++ [0] <;> simp [delta,ZMod.val_one,b,c,hw]
end Pair

namespace Pair
open ModOperations.Coefficients
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive] [Fact p.Prime]
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p}
  (ex : Expansion ι A) (coord : MilnorDetectionSpec.CoordinatesOnWords a)

variable {D : CW.{0} → C} {T : WordAction p} {m : Join S}
  (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))

def Acts (a : Words E S p) (m : Join S) (T : WordAction p) : Prop :=
  ∀ n (X : CW.{0}) (y : H X.val (field.{0} p) n) W (hv : p = 2 → 0 ∉ W),
    e (n+weight p W) X (liftedWord T y W) =
      composeOp E (expanded ex a W hv) (e n X y) ≫ (m n (weight p W)).inv ▷ E

def LiftAt {d : ℕ} (x : HH E S d) (n : ℕ) : Prop :=
  let X := classifyingSpace (field.{0} p) n
  ∃ (y : H X.val (field.{0} p) n) (r : S n ⊗ S d ⟶ D X ⊗ E), Lifts (e n X y) x r

def LiftAll : Prop := ∀ d (x : HH E S d), ∃ n, LiftAt e x n

lemma expanded_of_adm (a : Words E S p) (W : Word) (hw : admissible p W)
    (hv : p = 2 → 0 ∉ W) :
    expanded ex a W hv = a _ ⟨W,hw,rfl⟩ := by
  have eq : (ex W hv).choose =
      Finsupp.single (⟨W,hw,rfl⟩ : StableWord p (weight p W)) 1 := by
    ext v
    rw [(ex W hv).choose_spec.2.1 v hw,Finsupp.single_apply]
    simp only [Subtype.ext_iff,eq_comm]
  rw [expanded,eq,Finsupp.sum_single_index (by simp),ZMod.val_one,one_smul]

lemma chain {X : CW.{0}} {n : ℕ} (hi : WordId T) (hc : WordCons T)
    (y : H X.val (field.{0} p) n) (R W : Word)
    (h : degree p (degree p n W) R = degree p n (R++W)) :
    liftedWord T y (R++W) = regrade h (liftedWord T (liftedWord T y W) R) := by
  classical
  let z := liftedWord T y (R++W)
  let L (d : ℕ) (x : H X.val (field.{0} p) d) :=
    if g : d = degree p n (R++W) then if regrade g x = z then (1 : ZMod p) else 0 else 0
  have f := chainLift hi hc y R W L
  have r : L _ z = 1 := by simp [L,regrade]
  have g := f.symm.trans r
  unfold L at g
  rw [dite_eq_left h] at g
  split at g
  · exact Eq.symm (by assumption : regrade h _ = z)
  · exact (zero_ne_one g).elim

lemma weight_append (p : ℕ) (R W : Word) : weight p (R++W) = weight p R + weight p W := by
  induction R with
  | nil => simp [weight]
  | cons i R ih => simp [weight,ih,Nat.add_assoc]

lemma regrade_action {n j d : ℕ} {X : CW.{0}}
    {y : H X.val (field.{0} p) (n+j)} (z : D X ⟶ (S n ⊗ S j) ⊗ E)
    (h : e (n+j) X y = z ≫ (m n j).inv ▷ E) (f : n+j = d) :
    e d X (regrade f y) = z ≫ (slice m n j d f.symm).inv ▷ E := by
  subst d
  simpa [slice,regrade] using h

lemma action_chain (u : S 0 ≅ 𝟙_ C) (t : Join S)
    (ha : Acts ex e a (coherentJoin u t) T) (hi : WordId T) (hc : WordCons T)
    {n : ℕ} {X : CW.{0}} (y : H X.val (field.{0} p) n)
    (R W : Word) (hr : p = 2 → 0 ∉ R) (hw : p = 2 → 0 ∉ W)
    (h : p = 2 → 0 ∉ R++W) :
    let i := weight p R
    let j := weight p W
    let d := weight p (R++W)
    let m := coherentJoin u t
    let z := composeOp E (expanded ex a R hr) (expanded ex a W hw) ≫
      (slice m j i d (by dsimp only [i,j,d];rw [weight_append,Nat.add_comm])).inv ▷ E
    composeOp E (expanded ex a (R++W) h) (e n X y) ≫ (m n d).inv ▷ E =
      composeOp E z (e n X y) ≫ (m n d).inv ▷ E := by
  intro i j d m z
  have f : j+i = d := (Nat.add_comm j i).trans (weight_append p R W).symm
  have g : n+j+i = n+d := by omega
  have step := ha (n+j) X (liftedWord T y W) R hr
  rw [ha n X y W hw] at step
  rw [← ha n X y (R++W) h,chain (X := X) hi hc y R W g,regrade_action e _ step g]
  symm
  apply composeCoordinates
  simpa only [Split.part,Iso.trans_inv,eqToIso.inv,eqToHom_refl,Category.comp_id]
    using! Split.fuse (T := fun k : ℕ => S k) u (fun k => t k 1) n j i (n+j) d (n+d)
      rfl f.symm g.symm rfl

/-- Lift the class to a universal input and compute the two operations there.
Cancellation of its sphere shift recovers the test on the original class. -/
lemma composition (u : S 0 ≅ 𝟙_ C) (t : Join S)
    (m' : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j)))
    (ha : Acts ex e a (coherentJoin u t) T) (hi : WordId T) (hc : WordCons T)
    (hl : LiftAll e) : Composition ex coord (coherentJoin u t) := by
  rintro d x i j g ⟨R,hr,rfl⟩ ⟨W,hw,rfl⟩
  have hR := valid (p := p) (⟨R,hr,rfl⟩ : StableWord p (weight p R))
  have hW := valid (p := p) (⟨W,hw,rfl⟩ : StableWord p (weight p W))
  have h : p = 2 → 0 ∉ R++W := by
    intro hp
    exact fun f => (List.mem_append.mp f).elim (hR hp) (hW hp)
  have eq := (weight_append p R W).trans g
  subst eq
  obtain ⟨n,y,r,hr'⟩ := hl _ x
  let X := classifyingSpace (field.{0} p) n
  let m := coherentJoin u t
  let b := slice m (weight p W) (weight p R) (weight p (R++W)) (by omega)
  have H := action_chain ex e u t ha hi hc y R W hR hW h
  have hh := congrArg (fun f => r ≫ RightBasisSpec.extend E f) H
  erw [operate hr' (m n (weight p (R++W))).symm,operate hr' (m n (weight p (R++W))).symm,shifted,shifted,cancel_mono] at hh
  let q := (m' (-(n : ℤ)) n).some ≪≫ eqToIso (congrArg S (neg_add_cancel _)) ≪≫ u
  let q' := (m' n (-(n : ℤ))).some ≪≫ eqToIso (congrArg S (add_neg_cancel _)) ≪≫ u
  let F := CategoryTheory.Equivalence.mk _ _ (tensorCancel q).symm (tensorCancel q')
  have he : x ≫ evalMap E (expanded ex a (R++W) h) =
      x ≫ evalMap E (composeOp E (expanded ex a R hR) (expanded ex a W hW) ≫ b.inv ▷ E) :=
    F.functor.map_injective hh
  erw [expanded_of_adm ex a R hr,expanded_of_adm ex a W hw,evaluated ex coord x h,evalMap,
    RightBasis.natural,← Category.assoc (β_ E E).hom,← evalMap,ModOperations.composition] at he
  rw [← cancel_mono (b.inv ▷ E),Preadditive.nsmul_comp,Category.assoc _ (gen _ _),genNat,
    Iso.hom_inv_id_assoc]
  simp only [Category.assoc] at he ⊢
  exact he.symm
end Pair

namespace Pair
open ModOperations.Coefficients ModOperations.Models
open MilnorConvolutionSpec (delta convolution)
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive] [Fact p.Prime]
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p}
  (ex : Expansion ι A) (coord : MilnorDetectionSpec.CoordinatesOnWords a)

variable {D : CW.{0} → C} {T : WordAction p} {m : Join S}
  (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))

def ComparesProducts (m : Join S) (c : ℕ → ℕ → ℤ) : Prop :=
  ∀ (X Y : CW.{0}) (h : Nonempty (Spaces.basedCells (smash X.val Y.val))),
  ∃ k : D X ⊗ D Y ⟶ D (sm X Y h), ∀ n l (x : H X.val (field.{0} p) n)
      (y : H Y.val (field.{0} p) l) z, Exterior (fieldMul p) x y z →
    k ≫ e (n+l) (sm X Y h) z =
      c n l • (ModOperationsSpec.cross E (e n X x) (e l Y y) ≫ (m n l).inv ▷ E)

abbrev inside (m : Join S) (n l i j : ℕ) :=
  ((m n i).symm ⊗ᵢ (m l j).symm) ≪≫ (m (n+i) (l+j)).symm

lemma gridValue (u : S 0 ≅ 𝟙_ C) (t : Join S)
    (hs : (β_ (S 1) (S 1)).hom ▷ E = -𝟙 _) (n l i j d : ℕ) (a : d = n+l+(i+j))
    (L : ∀ r : ℕ, (Slots S n l i j ⟶ S r ⊗ E) →+ ZMod p) :
    let m := coherentJoin u t
    L d (tensorμ (S n) (S i) (S l) (S j) ≫
      ((m n l).inv ⊗ₘ (m i j).inv) ≫ (slice m (n+l) (i+j) d a).inv ≫ gen _ E) =
      (-1 : ZMod p)^(i*l) * L (n+i+(l+j)) ((inside m n l i j).hom ≫ gen _ E) := by
  let m := coherentJoin u t
  have r := Split.cross_fuse (T := fun k : ℕ => S k) u (fun k => t k 1) hs n l i j d a (by omega)
  have g := test_related r (gen _ E)
  simp only [Category.assoc] at g
  unfold Split.part at g
  have eq : d = n+i+(l+j) := by omega
  subst eq
  intro
  erw [g,map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  simp only [inside,Iso.trans_hom,Iso.symm_hom,tensorIso_hom,Iso.trans_inv,eqToIso.inv,
    eqToHom_refl,Category.comp_id,Category.assoc]
  rfl

lemma outerValue (u : S 0 ≅ 𝟙_ C) (t : Join S)
    (hs : (β_ (S 1) (S 1)).hom ▷ E = -𝟙 _) (n l : ℕ)
    {i j : ℕ} (x : HH E S i) (y : HH E S j)
    (L : ∀ r : ℕ, (Slots S n l i j ⟶ S r ⊗ E) →+ ZMod p)
    (W : Word) (hv : p = 2 → 0 ∉ W) (hw : weight p W = i+j) :
    let m := coherentJoin u t
    L (n+l+weight p W) (tensorμ (S n) (S i) (S l) (S j) ≫
      shifted ((tensorRight (S (weight p W))).mapIso (m n l).symm ≪≫ (m (n+l) (weight p W)).symm)
        ((x ⊗ₘ y) ≫ homCross E E E ≫ E ◁ MonObj.mul ≫ evalMap E (expanded ex a W hv))) =
      (-1 : ZMod p)^(i*l) * L (n+i+(l+j)) ((inside m n l i j).hom ≫ gen _ E) *
        wordPair ex coord (mul E S m x y) W := by
  intro m
  suffices ∀ d (f : d = i+j) (b : E ⟶ S (d : ℕ) ⊗ E) (r : ZMod p),
      mul E S m x y ≫ evalMap E (moveOp (S := S) (congrArg Nat.cast f) b) = r.val • gen _ E →
      L (n+l+d) (tensorμ (S n) (S i) (S l) (S j) ≫
        shifted ((tensorRight (S d)).mapIso (m n l).symm ≪≫ (m (n+l) d).symm)
          ((x ⊗ₘ y) ≫ homCross E E E ≫ E ◁ MonObj.mul ≫ evalMap E b)) =
        (-1 : ZMod p)^(i*l) * L (n+i+(l+j)) ((inside m n l i j).hom ≫ gen _ E) * r from
    this _ hw _ _ (evalAtDegree ex coord (mul E S m x y) W hv hw)
  intro d f b r h
  subst d
  have g := shiftedEval (S := S) (k := (↑(i+j : ℕ) : ℤ)) rfl
    ((tensorRight (S (↑(i+j : ℕ)))).mapIso (m n l).symm ≪≫ (m (n+l) (i+j)).symm)
    (m i j).symm (mul E S m x y) b r h
  simp only [moveOp,MilnorSpec.mul,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc] at g
  rw [g,Preadditive.comp_zsmul,map_zsmul,zsmul_eq_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val,mul_comm r,← gridValue u t hs n l i j _ rfl L]
  simp only [moveIso,slice,Iso.trans_inv,eqToIso.inv,eqToHom_refl,Category.comp_id,
    Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,MonoidalCategory.tensorHom_def',Category.assoc]
  rfl

lemma innerValue (hd : Duality E S (field.{0} p)) (m : Join S) (n l : ℕ)
    {i j : ℕ} (x : HH E S i) (y : HH E S j)
    (L : ∀ r : ℕ, (Slots S n l i j ⟶ S r ⊗ E) →+ ZMod p)
    (U V : Word) (hu : p = 2 → 0 ∉ U) (hv : p = 2 → 0 ∉ V) :
    L (n+weight p U+(l+weight p V)) (ModOperationsSpec.cross E
      (shifted (m n (weight p U)).symm (x ≫ evalMap E (expanded ex a U hu)))
      (shifted (m l (weight p V)).symm (y ≫ evalMap E (expanded ex a V hv))) ≫
        (m (n+weight p U) (l+weight p V)).inv ▷ E) =
    L (n+i+(l+j)) ((inside m n l i j).hom ≫ gen _ E) *
      (wordPair ex coord x U * wordPair ex coord y V) := by
  have val (n : ℕ) (W : Word) (h : p = 2 → 0 ∉ W) (x : HH E S (weight p W)) :
      shifted (m n (weight p W)).symm (x ≫ evalMap E (expanded ex a W h)) =
      ((wordPair ex coord x W).val : ℤ) • ((m n (weight p W)).inv ≫ gen _ E) := by
    rw [evaluated ex coord x h,← natCast_zsmul,shiftScalar,shiftGen]
    rfl
  have off (n : ℕ) (W : Word) (h : p = 2 → 0 ∉ W) {d : ℕ} (x : HH E S d)
      (ne : weight p W ≠ d) :
      shifted (m n (weight p W)).symm (x ≫ evalMap E (expanded ex a W h)) = 0 := by
    have hz : S n ◁ (0 : S d ⟶ S (weight p W) ⊗ E) = 0 := (tensorLeft _).map_zero _ _
    rw [offDegree ex hd x W h ne,shifted,hz,Limits.zero_comp]
  by_cases hi : weight p U = i
  · by_cases hj : weight p V = j
    · subst i j
      rw [val,val]
      exact testCross (m _ _).symm (m _ _).symm (m _ _).symm _ _ _
    · have hz := not_ne_iff.mp (mt (fun h => (supported ex coord y V h).1) hj)
      rw [off l V hv y hj,crossRightZero,Limits.zero_comp,map_zero,hz,mul_zero,mul_zero]
  · have hz := not_ne_iff.mp (mt (fun h => (supported ex coord x U h).1) hi)
    rw [off n U hu x hi,crossLeftZero,Limits.zero_comp,map_zero,hz,zero_mul,mul_zero]

variable [IsCommMonObj E]

/-- Compare the two sides of Cartan before eliminating the scale factors.
The same function c works for every choice of classes and lifts. -/
lemma atLifts (hd : Duality E S (field.{0} p))
    (u : S 0 ≅ 𝟙_ C) (t : Join S)
    (hs : (β_ (S 1) (S 1)).hom ▷ E = -𝟙 _)
    (ha : Acts ex e a (coherentJoin u t) T) (hi : WordId T) (he : ExteriorCartan T)
    (c : ℕ → ℕ → ℤ) (hc : ComparesProducts e (coherentJoin u t) c)
    {i j n l : ℕ} {x : HH E S i} {y : HH E S j}
    (hx : LiftAt e x n) (hy : LiftAt e y l) (ei : Even i) (ej : Even j)
    (W : Word) (hw : weight p W = i+j) (hv : p = 2 → 0 ∉ W) :
    (c n l : ZMod p) * wordPair ex coord (mul E S (coherentJoin u t) x y) W =
      (c (n+i) (l+j) : ZMod p) * convolution p (wordPair ex coord x) (wordPair ex coord y) W := by
  obtain ⟨b,r,hr⟩ := hx
  obtain ⟨d,s,hs'⟩ := hy
  let m := coherentJoin u t
  let X := classifyingSpace (field.{0} p) n
  let Y := classifyingSpace (field.{0} p) l
  let hz := smashCells (field.{0} p) n l
  let Z := sm X Y hz
  obtain ⟨k,hk⟩ := hc X Y hz
  obtain ⟨L,hL⟩ := allTests hd (Slots S n l i j)
  let z := L (n+i+(l+j)) ((inside m n l i j).hom ≫ gen _ E)
  have nz : z ≠ 0 := hL _ _
  let q := ModOperationsSpec.cross E r s ≫ k ▷ E
  let F (a : ℕ) := (L a).comp ((value q (S a)).comp (e a Z).toAddMonoidHom)
  let f := probe X.property.2 Y.property.2 T b d F
  let B := validProbe p f
  have out : B W [] [] = z * ((c n l : ZMod p) * wordPair ex coord (mul E S m x y) W) := by
    simp only [B,validProbe,List.not_mem_nil,not_false_eq_true,imp_true_iff,and_self,ite_true,f,
      probe,liftedNil hi,F,AddMonoidHom.comp_apply]
    let z₀ := exteriorClass X.property.2 Y.property.2 b d
    have h := hk n l b d z₀ (exteriorClass_spec X.property.2 Y.property.2 _ _)
    have g := congrArg (L (n+l+weight p W))
      (evalMul hr hs' (m n l).symm (m (n+l) (weight p W)).symm (expanded ex a W hv) h)
    erw [ha (n+l) Z z₀ W hv,g,map_zsmul,outerValue ex coord u t hs n l x y L W hv hw,
      (ei.mul_right l).neg_one_pow,one_mul,zsmul_eq_mul,mul_left_comm]
  have inn (U V : Word) : signRight p n V * B [] U V =
      (z * (c (n+i) (l+j) : ZMod p)) * (wordPair ex coord x U * wordPair ex coord y V) := by
    unfold B validProbe
    split
    · next huv =>
      obtain ⟨hu,hv'⟩ := huv
      let z₀ := exteriorClass X.property.2 Y.property.2 (liftedWord T b U) (liftedWord T d V)
      have h := hk _ _ (liftedWord T b U) (liftedWord T d V) z₀
        (exteriorClass_spec X.property.2 Y.property.2 _ _)
      erw [ha n X b U hu,ha l Y d V hv'] at h
      have g := congrArg (L (n+weight p U+(l+weight p V)))
        (evalTerm hr hs' (m n (weight p U)).symm (m l (weight p V)).symm
          (m (n+weight p U) (l+weight p V)).symm (expanded ex a U hu) (expanded ex a V hv') h)
      simp only [f,probe,liftedNil hi,F,AddMonoidHom.comp_apply]
      erw [g,map_zsmul,innerValue ex coord hd m n l x y L U V hu hv',zsmul_eq_mul]
      by_cases hh : wordPair ex coord x U * wordPair ex coord y V = 0
      · simp only [hh,mul_zero]
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hh
      rw [signRight,degree,degree,(supported ex coord x U h₁).1,(supported ex coord y V h₂).1,
        (ej.mul_left n).neg_one_pow,one_mul,mul_left_comm,← _root_.mul_assoc]
    · next h =>
      have hh : wordPair ex coord x U * wordPair ex coord y V = 0 := by
        by_contra hn
        obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
        exact h ⟨(supported ex coord x U h₁).2,(supported ex coord y V h₂).2⟩
      rw [hh,mul_zero,mul_zero]
  have q' : LetterCartan p n B := validity (he X.property.2 Y.property.2 b d F)
  have a' := iterateCartan q' W hv []
  simp only [List.nil_append,out,inn,splitScale,_root_.mul_assoc] at a'
  exact mul_left_cancel₀ nz a'

lemma two_unit : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide

/-- The two comparisons with a degree-zero factor determine the same
normalization constants as the product on a pair of even classes. -/
lemma evenProduct (hd : Duality E S (field.{0} p))
    (u : S 0 ≅ 𝟙_ C) (t : Join S)
    (hs : (β_ (S 1) (S 1)).hom ▷ E = -𝟙 _)
    (ha : Acts ex e a (coherentJoin u t) T) (hi : WordId T) (he : ExteriorCartan T)
    (c : ℕ → ℕ → ℤ) (hn : ∀ n l, (c n l : ZMod p) ≠ 0)
    (hc : ComparesProducts e (coherentJoin u t) c)
    (hl : LiftAll e) (hu : ∀ n, LiftAt e (unit E S u) n)
    (id : wordPair ex coord (unit E S u) = delta p [])
    (hm : Multiplicative ex coord (coherentJoin u t)) :
    EvenProduct ex coord (coherentJoin u t) := by
  intro i j x y h
  obtain ⟨r,hr,hr'⟩ := hm i j x y
  rcases h with rfl|⟨ei,ej⟩
  · have f : ∀ a : ZMod 2, a ≠ 0 → a = 1 := two_unit
    funext W
    rw [hr',f r hr,one_mul]
  obtain ⟨n,hx⟩ := hl i x
  obtain ⟨l,hy⟩ := hl j y
  have g := atLifts ex coord e hd u t hs ha hi he c hc hx hy ei ej
  funext W
  by_cases hw : convolution p (wordPair ex coord x) (wordPair ex coord y) W = 0
  · rw [hr',hw,mul_zero]
  have sx := supported ex coord x
  have sy := supported ex coord y
  obtain ⟨sw,sv⟩ := (MilnorConvolution.closure p Fact.out _ _ _ _ sx sy).1 W hw
  have x' : ∃ U, wordPair ex coord x U ≠ 0 := by
    by_contra! h
    exact hw (by rw [show wordPair ex coord x = 0 from funext h,MilnorConvolution.left0];rfl)
  have y' : ∃ V, wordPair ex coord y V ≠ 0 := by
    by_contra! h
    exact hw (by rw [show wordPair ex coord y = 0 from funext h,MilnorConvolution.right0];rfl)
  obtain ⟨U,hu'⟩ := x'
  obtain ⟨V,hv'⟩ := y'
  obtain ⟨u₁,u₂⟩ := sx U hu'
  obtain ⟨v₁,v₂⟩ := sy V hv'
  have g₁ := atLifts ex coord e hd u t hs ha hi he c hc hx (hu l) ei Even.zero U u₁ u₂
  have g₂ := atLifts ex coord e hd u t hs ha hi he c hc (hu (n+i)) hy Even.zero ej V
    (v₁.trans (Nat.zero_add j).symm) v₂
  have left : wordPair ex coord (mul E S (coherentJoin u t) (unit E S u) y) =
      wordPair ex coord y := by
    rw [mul_graded u t hs,zero_mul,pow_zero,one_smul,movePair,mul_unit]
  rw [mul_unit,id,(MilnorConvolution.closure p Fact.out _ _ _ _ sx sy).2.2] at g₁
  rw [left,id,(MilnorConvolution.closure p Fact.out _ _ _ _ sy sx).2.1] at g₂
  have f : (c n l : ZMod p) = c (n+i) (l+j) :=
    (mul_right_cancel₀ hu' g₁).trans (mul_right_cancel₀ hv' g₂)
  apply mul_left_cancel₀ (hn n l)
  rw [g W sw sv,f]

end Pair

namespace Align
open ModOperations.Coefficients
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C]
  {S : ℤ → C} (u : S 0 ≅ 𝟙_ C) (t : Join S)

abbrev part (i j r : ℕ) (h : r = i+j) :=
  Split.part (T := fun k : ℕ => S k) u (fun k => t k 1) i j r h

variable {D : C} (f : S 1 ≅ D)
def step (i : ℕ) : S (↑(i+1 : ℕ)) ≅ D ⊗ S i :=
  part u t 1 i (i+1) (by omega) ≪≫ (tensorRight (S i)).mapIso f

lemma step_fuse (i j r : ℕ) (h : r = i+j) :
    (step u t f i).hom ▷ S j ≫ (α_ D (S i) (S j)).hom ≫
      D ◁ (part u t i j r h).inv ≫ (step u t f r).inv =
      (part u t (i+1) j (r+1) (by omega)).inv := by
  simp only [step,Iso.trans_hom,Iso.trans_inv,Functor.mapIso_hom,Functor.mapIso_inv,
    comp_whiskerRight,Category.assoc]
  change (part u t 1 i (i+1) _).hom ▷ S j ≫ (f.hom ▷ S i) ▷ S j ≫ _ ≫
    _ ≫ f.inv ▷ S r ≫ _ = _
  rw [associator_naturality_left_assoc,whisker_exchange_assoc,← comp_whiskerRight_assoc,
    Iso.hom_inv_id,id_whiskerRight,Category.id_comp]
  erw [Split.fuse (T := fun k : ℕ => S k) u (fun k => t k 1) 1 i j (i+1) r (r+1) (by omega) h (by omega) (by omega),
    Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,Category.id_comp]

variable (m : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j)))

/-- Align the sphere isomorphisms used by stable operations with the fixed
splittings. A change of the output sphere in degree j works for every input
degree by the recursion for the forward shift. -/
lemma calibrate (j : ℕ) :
    ∃ z : S j ≅ S j, ∀ (n r : ℕ) (h : r = n+j),
      S n ◁ z.hom ≫ (sphereMaps S m (step u t f) n j r (by omega)).hom =
        (part u t n j r h).inv := by
  let b := (m (-(0:ℤ)) 0).some ≪≫ eqToIso (congrArg S (neg_add_cancel _)) ≪≫ u
  let d := (m 0 (-(0:ℤ))).some ≪≫ eqToIso (congrArg S (add_neg_cancel _)) ≪≫ u
  let F := CategoryTheory.Equivalence.mk _ _ (tensorCancel b).symm (tensorCancel d)
  let a := (part u t 0 j j (by omega)).symm ≪≫
    (sphereMaps S m (step u t f) 0 j j (by omega)).symm
  let z := F.fullyFaithfulFunctor.preimageIso a
  refine ⟨z,?_⟩
  intro n
  induction n with
  | zero =>
    intro r h
    have e : r = j := by omega
    subst e
    change F.functor.map (F.fullyFaithfulFunctor.preimage a.hom) ≫ _ = _
    rw [Functor.FullyFaithful.map_preimage]
    simp [a]
  | succ n ih =>
    rintro (_|r) h
    · omega
    rw [sphereMaps,advance_hom,whisker_exchange_assoc,associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc,ih r (by omega)]
    exact step_fuse u t f n j r (by omega)

variable {E : C}

def translate [Preadditive C] (z : S (j : ℕ) ≅ S j) :
    (E ⟶ S j ⊗ E) ≃+ (E ⟶ S j ⊗ E) where
  toFun x := x ≫ z.hom ▷ E
  invFun x := x ≫ z.inv ▷ E
  left_inv x := by simp
  right_inv x := by simp
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _

lemma translated {X : C} {j n r : ℕ} (b : E ⟶ S j ⊗ E) (x : X ⟶ S n ⊗ E)
    (z : S j ≅ S j) (g : S n ⊗ S j ≅ S r) (h : r = n+j)
    (he : S n ◁ z.hom ≫ g.hom = (part u t n j r h).inv) :
    composeOp E (b ≫ z.hom ▷ E) x ≫ g.hom ▷ E =
    composeOp E b x ≫ (part u t n j r h).inv ▷ E := by
  rw [← he,comp_whiskerRight]
  simp only [composeOp,whiskerLeft_comp,Category.assoc,associator_inv_naturality_middle_assoc]

end Align

namespace Align
open ModOperations.Coefficients
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive] [Fact p.Prime]
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p}
  (ex : Expansion ι A) (coord : MilnorDetectionSpec.CoordinatesOnWords a)
variable {D : CW.{0} → C} {T : WordAction p} {m : Join S}
  (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))

def oriented (n : ℕ) (X : CW.{0}) :=
  (ModOperations.Pairings.sign _ n).trans (e n X)

lemma oriented_eq (n : ℕ) (X : CW.{0}) (x : H X.val (field.{0} p) n) :
    oriented e n X x = orient n • e n X x := map_zsmul (e n X) _ _

lemma convert (cmp : operationComparison ι A (oriented e) a m) :
    operationComparison ι A e a (fun n j => signedIso (signedIso (m n j) n) (n+j)) := by
  intro n
  obtain ⟨hx,x,hx',h⟩ := cmp n
  refine ⟨hx,x,hx',?_⟩
  intro j v
  obtain ⟨y,hy,hh⟩ := h j v
  refine ⟨y,hy,?_⟩
  have wh (z : ℤ) (g : S n ⊗ S j ⟶ S (↑(n+j : ℕ))) :
      (z • g) ▷ E = z • (g ▷ E) := (tensorRight E).map_zsmul
  erw [oriented_eq e (n+j) ⟨_,hx⟩ y,oriented_eq e n ⟨_,hx⟩ x,composeOp,Preadditive.zsmul_comp,Preadditive.zsmul_comp] at hh
  simp only [signedIso,wh,composeOp,Preadditive.comp_zsmul]
  erw [← hh,ModOperations.orient_cancel]

lemma read_stage (ι : Family.{0}) (A : ∀ n, Action p n) (a : Words E S p)
    (u : S 0 ≅ 𝟙_ C) (t : Join S) {n j r : ℕ} (hr : n+j = r) (v : StableWord p j)
    (h : e r (universalSpace p n) (orient r • coeff AddEquiv.ulift.symm _ _
        (regrade hr (orient n • stageValue ι A n j v))) =
      composeOp E (a j v) (e n (universalSpace p n)
        (coeff AddEquiv.ulift.symm _ _ (ι (ZMod p) n))) ≫ (part u t n j r hr.symm).inv ▷ E) :
    oriented e (n+j) (universalSpace p n)
        (coeff AddEquiv.ulift.symm _ _ (stageValue ι A n j v)) =
      composeOp E (a j v) (oriented e n (universalSpace p n)
        (coeff AddEquiv.ulift.symm _ _ (ι (ZMod p) n))) ≫ (coherentJoin u t n j).inv ▷ E := by
  subst r
  simp only [regrade,map_zsmul,part,Split.part,Iso.trans_inv,eqToIso.inv,eqToHom_refl,
    Category.comp_id] at h
  rw [oriented_eq,oriented_eq,composeOp,Preadditive.zsmul_comp,Preadditive.zsmul_comp]
  rw [smul_comm] at h
  erw [← h,ModOperations.orient_cancel]

lemma aligned (ι : Family.{0}) (A : ∀ n, Action p n)
    (u : S 0 ≅ 𝟙_ C) (t : Join S)
    (g : Grades S) (w : Operations E S (field.{0} p))
    (act : ∀ k l b n (X : CW.{0}) x,
      e (l+n) X ((w k l b).val n X.val X.property.2 x) =
        composeOp E b (e (k+n) X x) ≫ (g (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E)
    (z : ∀ j : ℕ, S j ≅ S j)
    (hz : ∀ (j n r : ℕ) (h : r = n+j), S n ◁ (z j).hom ≫ (g n j r (by omega)).hom =
      (part u t n j r h).inv)
    (a : Words E S p)
    (ha : ∀ j v n (hx : Nonempty (Spaces.basedCells (K (ZMod p) (0+n)))),
      (w 0 j (a j v ≫ (z j).hom ▷ E)).val n _ hx
        (coeff AddEquiv.ulift.symm _ _ (ι (ZMod p) (0+n))) =
        orient (j+n) • coeff AddEquiv.ulift.symm _ _
          (SteenrodBasis.sequenceOf ι A (Finsupp.single v 1) n)) :
    operationComparison ι A (oriented e) a (coherentJoin u t) := by
  refine fun n => ⟨(universalSpace p n).property,_,lifted _,?_⟩
  intro j v
  refine ⟨_,lifted _,?_⟩
  have h := act 0 j (a j v ≫ (z j).hom ▷ E) n (universalSpace p (0+n))
    (coeff AddEquiv.ulift.symm _ _ (ι (ZMod p) (0+n)))
  erw [ha j v n (EMLetters.cells _ _),singleton_sequence,
    translated u t (a j v) _ _ _ _ (hz j (0+n) (j+n) (by omega))] at h
  have hr := read_stage e ι A a u t (show (0+n)+j = j+n by omega) v h
  rw [Nat.zero_add] at hr
  exact hr

lemma coordinates (hd : Duality E S (field.{0} p))
    (hb : Basis ι A) (hs : ∀ n, 0 < n → StableBasis (A n) (ι (ZMod p) n))
    (u : S 0 ≅ 𝟙_ C) (t : Join S)
    (g : Grades S) (w : Operations E S (field.{0} p))
    (act : ∀ k l b n (X : CW.{0}) x,
      e (l+n) X ((w k l b).val n X.val X.property.2 x) =
        composeOp E b (e (k+n) X x) ≫ (g (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E)
    (h : ∀ j : ℕ, ∃ z : S j ≅ S j, ∀ (n r : ℕ) (h : r = n+j),
      S n ◁ z.hom ≫ (g n j r (by omega)).hom = (part u t n j r h).inv) :
    ∃ (a : Words E S p) (ξ : ∀ k, HH E S (xiDeg p k)) (τ : ∀ k, HH E S (tauDeg p k)),
      MilnorDetectionSpec.CoordinatesOnWords a ∧
      operationComparison ι A (oriented e) a (coherentJoin u t) ∧
      castGrade S (show xiDeg p 0 = 0 by simp [xiDeg]) (ξ 0) = unit E S u ∧
      (∀ k, dualTo E S p a (ξ k) (tower p k)) ∧
      (p ≠ 2 → ∀ k, dualTo E S p a (τ k) (tower p k ++ [0])) := by
  choose z hz using h
  let w' (j : ℕ) := (translate (E := E) (z j)).toEquiv.trans (w 0 j)
  have add : ∀ j a b n X hx x, (w' j (a+b)).val n X hx x =
      (w' j a).val n X hx x + (w' j b).val n X hx x := by
    intro j a b n X hx x
    change (w 0 j ((a+b) ≫ (z j).hom ▷ E)).val n X hx x = _
    rw [Preadditive.add_comp]
    exact action_add e g w act j (a ≫ (z j).hom ▷ E) (b ≫ (z j).hom ▷ E) n X hx x
  obtain ⟨a,ξ,τ,coord,ha,hξ,hτ⟩ := dualGenerators hd ι A hb hs w' add
  have cmp := aligned e ι A u t g w act z hz a ha
  have hp : p.Prime := Fact.out
  have hn : normJoin u (coherentJoin u t) = coherentJoin u t := by
    funext i j
    cases j <;> rfl
  have cmp' := normComparison hp ι A _ _ _ cmp u
  rw [hn] at cmp'
  refine ⟨normWords u a,normXi (p := p) u ξ,τ,normBases hp u coord,cmp',
    normXi_zero u ξ,?_,fun h k => (dual_pos (tau_pos hp k) u a _ _).mpr (hτ h k)⟩
  rintro (_|k)
  · rw [normXi,dual_cast]
    exact dual_zero hp u a
  · exact (dual_pos (xi_pos hp k) u a _ _).mpr (hξ _)

end Align

namespace Pair
open ModOperations.Coefficients ModOperations.Models EMNormalization
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive] [Fact p.Prime]
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p}
  (ex : Expansion ι A) (coord : MilnorDetectionSpec.CoordinatesOnWords a)
variable {D : CW.{0} → C} {T : WordAction p} {m : Join S}
  (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))

def Natural : Prop :=
  ∀ (X Y : CW.{0}) (f : BasedMap X.val Y.val), ∃ g : D X ⟶ D Y,
    ∀ (n : ℕ) (x : H Y.val (field.{0} p) n),
      e n X (pullH f (field.{0} p) n x) = g ≫ e n Y x

lemma naturalActs (hr : Represents ι) (ht : PullsWords A T)
    (he : Natural e) (cmp : operationComparison ι A e a m) :
    Acts ex e a m T := by
  intro n X y W hv
  obtain ⟨hx,x,hl,h⟩ := cmp n
  let Y : CW.{0} := ⟨_,hx⟩
  obtain ⟨f,hf⟩ := ModOperations.representative hr X.property.2 (changeH (downCoeff p) X.val n y)
  change pullH f (ZMod p) n (ι (ZMod p) n) = _ at hf
  have hy : y = pullH f (field.{0} p) n x :=
    (up_down y).symm.trans ((congrArg (changeH (upCoeff p) X.val n) hf.symm).trans
      ((coeff_natural _ f _).trans (congrArg (pullH f (field.{0} p) n) (lift_eq hl))))
  obtain ⟨g,hg⟩ := he X Y f
  have q := universalExpanded ex (fun j => e (n+j) Y) (e n Y x) m h W hv
  unfold liftedWord
  rw [← hf,ht f,coeff_natural]
  erw [hg _ _,q]
  conv_rhs => rw [hy,hg]
  simp only [composeOp,Category.assoc]

/-- Realize the unit in every input degree by representing the free generator
on a sphere and pulling back from the classifying space. -/
lemma unitAt (hr : Represents ι) (he : Natural e)
    (u : S 0 ≅ 𝟙_ C) (n : ℕ) (X : CW.{0}) (q : D X ≅ S n) :
    LiftAt e (unit E S u) n := by
  let Y := classifyingSpace (field.{0} p) n
  obtain ⟨x,hx⟩ := (e n X).surjective (q.hom ≫ gen (S n) E)
  obtain ⟨f,hf⟩ := ModOperations.representative hr X.property.2 x
  obtain ⟨g,hg⟩ := he X Y f
  have h : g ≫ e n Y (ι (field.{0} p) n) = q.hom ≫ gen _ E :=
    (hg _ _).symm.trans ((congrArg (e n X) hf).trans hx)
  obtain ⟨r,hr⟩ := makeLift (unit E S u)
    (u.hom ≫ MonObj.one ≫ (ρ_ E).inv) (MonObj.one (X := E))
    (q ≪≫ (ρ_ _).symm) (by simp only [unit,RightBasisSpec.etaL,Category.assoc])
  refine ⟨ι (field.{0} p) n,r ≫ g ▷ E,?_⟩
  unfold Lifts at *
  rw [Category.assoc,← comp_whiskerRight_assoc,h]
  simpa only [gen,Iso.trans_hom,Iso.symm_hom,Category.assoc] using hr

end Pair

namespace Pair
open ModOperations.Coefficients ModOperations.Models
open MilnorConvolutionSpec (delta indices test)
open UniversalOddIndependence (key)
section BasisTest
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}

/-- Only the zero pattern on and above the diagonal is needed. -/
lemma basis (hp : p.Prime) (a : Words E S p) (ha : MilnorDetectionSpec.CoordinatesOnWords a)
    {j : ℕ} [Finite (Index p j)] (v : Index p j → HH E S j)
    (ht : ∀ w z : StableWord p j, key w.val ≤ key z.val →
      (v (Exponents.correspondence hp j w) ≫ evalMap E (a j z) = 0 ↔
        test p (indices p w.val) z.val = 0)) :
    Function.Bijective (fun c : Index p j →₀ ZMod p =>
      c.sum fun l r => r.val • v l) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,d,_,hd⟩ := ha j
  let f := Exponents.correspondence hp j
  let reindex : (StableWord p j → ZMod p) ≃+ (Index p j → ZMod p) :=
    { toFun y i := y (f.symm i)
      invFun y w := y (f w)
      left_inv y := by funext; simp
      right_inv y := by funext; simp
      map_add' _ _ := rfl }
  let D := d.trans reindex
  have eq (w z : StableWord p j) (h : key w.val ≤ key z.val) :
      D (v (f w)) (f z) = 0 ↔ test p (indices p w.val) z.val = 0 := by
    change d (v (f w)) (f.symm (f z)) = 0 ↔ _
    rw [f.symm_apply_apply,hd,map_eq_zero_iff c c.injective]
    exact ht _ _ h
  apply triangular (fun i => key (f.symm i).val) D
  · intro i
    obtain ⟨w,rfl⟩ := f.surjective i
    exact mt (eq w w le_rfl).mp (MilnorConvolution.triangular p hp _ w.property.1).1
  · intro i k h
    obtain ⟨w,rfl⟩ := f.surjective i
    obtain ⟨z,rfl⟩ := f.surjective k
    simp only [f.symm_apply_apply]
    rcases lt_trichotomy (key w.val) (key z.val) with lt|e|gt
    · exact (h ((eq w z lt.le).mpr ((MilnorConvolution.triangular p hp _ w.property.1).2 _ z.property.1
        (z.property.2.trans w.property.2.symm) lt))).elim
    · exact Or.inl (congrArg f (Subtype.ext (UniversalOddIndependence.key_injective e)))
    · exact Or.inr gt

end BasisTest
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive] [Fact p.Prime]
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words E S p}
  (ex : Expansion ι A) (coord : MilnorDetectionSpec.CoordinatesOnWords a)

def grades (m : Join S) (g : Grades S) : Grades S
  | n, .ofNat j, r, h => (slice m n j r (by change (n : ℤ) + ↑j = ↑r at h;omega)).symm
  | n, .negSucc j, r, h => g n (.negSucc j) r h

lemma sumIso_eq (m : Join S) (g : Grades S) (n l : ℕ) :
    (sumIso S (grades m g) n l).hom = (m n l).inv := by
  change (slice m n l (n+l) rfl).inv = _
  simp [slice]

variable [IsCommMonObj E] {D : CW.{0} → C} {T : WordAction p}
  (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ E))

lemma assemble (hd : Duality E S (field.{0} p))
    (u : S 0 ≅ 𝟙_ C) (t : Join S)
    (hs : (β_ (S 1) (S 1)).hom ▷ E = -𝟙 _)
    (ms : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j)))
    (neg : ∀ i : ℤ, i < 0 → Subsingleton (S i ⟶ E ⊗ E))
    (fin : ∀ j, Finite (StableWord p j))
    (ha : Acts ex e a (coherentJoin u t) T) (hi : WordId T) (hw : WordCons T)
    (he : ExteriorCartan T)
    (c : ℕ → ℕ → ℤ) (hn : ∀ n l, (c n l : ZMod p) ≠ 0)
    (hc : ComparesProducts e (coherentJoin u t) c)
    (hl : LiftAll e) (hu : ∀ n, LiftAt e (unit E S u) n)
    (hm : Multiplicative ex coord (coherentJoin u t))
    {ξ : ∀ k, HH E S (xiDeg p k)} {τ : ∀ k, HH E S (tauDeg p k)}
    (h0 : castGrade S (show xiDeg p 0 = 0 by simp [xiDeg]) (ξ 0) = unit E S u)
    (hξ : ∀ k, dualTo E S p a (ξ k) (tower p k))
    (hτ : p ≠ 2 → ∀ k, dualTo E S p a (τ k) (tower p k ++ [0])) :
    presentation E S u (coherentJoin u t) p a := by
  have hp : p.Prime := Fact.out
  have xi (k : ℕ) : wordPair ex coord (ξ k) = delta p (tower p k) :=
    dual ex coord (ξ k) (xiWord hp k) ⟨k,Or.inl rfl⟩ (hξ k)
  have tau (h : p ≠ 2) (k : ℕ) : wordPair ex coord (τ k) = delta p (tower p k ++ [0]) :=
    dual ex coord (τ k) (tauWord hp h k) ⟨k,Or.inr ⟨h,rfl⟩⟩ (hτ h k)
  have one : wordPair ex coord (unit E S u) = delta p [] := by
    rw [← h0,movePair,xi,tower]
  have ev := evenProduct ex coord e hd u t hs ha hi he c hn hc hl hu one hm
  obtain ⟨dx,dt⟩ := coproducts ex coord u t hd hs ms neg fin hp
    (composition ex coord e u t ms ha hi hw hl) one xi tau ev
  have comm := mul_graded (E := E) u t hs
  refine ⟨neg,fun j => annihilated hd j,comm,mul_assoc u t,mul_unit u t,ξ,τ,h0,hξ,?_,?_,
    fun k => ⟨_,dx k⟩,fun h k => ⟨_,dt h k⟩⟩
  · intro h k
    exact ⟨hτ h k,odd_square_zero (hp.odd_of_ne_two h) (odd_tau hp k) _
      (annihilated hd _ _) (comm _ _ (τ k) (τ k))⟩
  intro j
  let : Finite (Index p j) := Finite.of_injective _ (Exponents.correspondence hp j).symm.injective
  exact basis hp a coord _ (fun w z _ => tests ex coord hp hm u xi tau j w z)
end Pair

open ModOperations.Coefficients ModOperations.Models
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000

/-- Construct the operations, normalized dual generators and ring presentation
using the same realization of the coefficient spectrum throughout. -/
lemma compute [Fact p.Prime] {ι : Family.{0}} (hr : Represents ι) (hι : SuspensionLaw ι) (hpι : Products ι)
    (hp : p.Prime) {A : ∀ n, Action p n}
    (hb : Basis ι A) (hs : ∀ n, 0 < n → StableBasis (A n) (ι (ZMod p) n))
    (ex : Expansion ι A) (prod : MilnorProductSpec.ProductLaw ι A)
    {T : WordAction p} (ht : PullsWords A T) (hi : WordId T) (hw : WordCons T)
    (hext : ExteriorCartan T) : computation ι p A := by
  obtain ⟨P,pre,M,c,S,π,nat,ms,z,d,hd,_,sh⟩ := coefficientData.{0} p hp
  let := P.derived
  let := P.braiding
  obtain ⟨q₀⟩ := ModOperations.chooseCoordinates P S ms z sh
  let u := q₀.z
  let t : Join S := fun i j => eqToIso (congrArg S (Nat.cast_add i j)) ≪≫ (ms i j).some.symm
  let m := coherentJoin u t
  let f : S 1 ≅ q₀.D := q₀.d 0 ≪≫ (tensorLeft _).mapIso u ≪≫ ρ_ _
  let q : Coordinates (localizeSpectrum ⋙ P.comparison.functor) S :=
    {q₀ with d := Align.step u t f}
  let V := field.{0} p
  let h := Linearize.spectrum V
  let R := OrthogonalSpec.restrict (EMSpec.HSp h)
  let E := underlying P R
  let : MonObj ((localizeSpectrum ⋙ P.comparison.functor).obj R) := M
  let : IsCommMonObj ((localizeSpectrum ⋙ P.comparison.functor).obj R) := c
  let := RightBasis.coproducts.{0}
  let : HasCoproducts.{0} Ho.{0} := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence P.comparison.inverse
  let adj := RightBasis.leftAdjoints P
  let addR := fun Y : Ho.{0} => RightBasis.additiveTensor (tensorRight Y)
  let adjL (Y : Ho.{0}) : (tensorLeft Y).IsLeftAdjoint :=
    ((Adjunction.ofIsLeftAdjoint (tensorRight Y)).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight Y).symm).isLeftAdjoint
  let addL := fun Y : Ho.{0} => RightBasis.additiveTensor (tensorLeft Y)
  let s (n : ℕ) := q.expand n R
  obtain ⟨e,hev,ne⟩ := spaceCoordinates P ι V hr hι (fun n : ℕ => S n ⊗ E) s
  choose w hact using fun k l => ModOperations.compareDegree hr hι P V S π nat k l hd q e hev
  have act (k l : ℕ) a n (X : CW.{0}) x :
      e (l+n) X ((w k l a).val n X.val X.property.2 x) =
        composeOp E a (e (k+n) X x) ≫ (q.mul (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ E :=
    universalAction P hr V E S k l e ne
      (fun i => q.mul (k+i) ((l : ℤ) - k) (l+i) (by omega)) a _ (w k l a).property
      (hact k l a) n X x
  have hc := cartanTransfer hr hpι P p S π nat hd q e w hev ne (fun n r a => act n r a 0)
  obtain ⟨a,ξ,τ,coord,cmp,h0,hξ,hτ⟩ := Align.coordinates e hd hb hs u t q.mul w act
    (Align.calibrate u t f q.m)
  have cmp' := Align.convert e cmp
  have hm : Pair.Multiplicative ex coord m :=
    prod ex P h S π u a s e q.mul w _ nat ms d hd hev act hc cmp' coord m
  refine ⟨P,pre,h,M,c,S,π,u,m,a,s,e,_,nat,d,hd,hev,cmp',?_⟩
  let er := Align.oriented (S := S) (p := p) (D := imageCW P) (E := E) e
  have ner (n : ℕ) (X Y : CW.{0}) (f : BasedMap X.val Y.val) (x : H Y.val V n) :
      er n X (pullH f V n x) = pushCW P X Y f ≫ er n Y x := by
    change e n X (orient n • pullH f V n x) = _ ≫ e n Y (orient n • x)
    rw [← map_zsmul,ne n X Y]
  have ne' : Pair.Natural (S := S) (p := p) (D := imageCW P) (E := E) er := fun X Y f => ⟨_,fun n => ner n X Y f⟩
  obtain ⟨b,hn,hb'⟩ := compareProducts hr hpι P p E S hd (sphereImage P S q)
    (Pair.grades m q.mul) er ner
  have cross : Pair.ComparesProducts (D := imageCW P) (p := p) (E := E) er m b := by
    intro X Y hz
    refine ⟨(smashIso P X Y hz).hom,fun n l x y z h => ?_⟩
    have h' := hb' n l X Y hz x y z h
    rw [Pair.sumIso_eq] at h'
    exact h'
  have all : Pair.LiftAll (S := S) (p := p) (D := imageCW P) (E := E) er := by
    intro i x
    obtain ⟨n,_,r,h⟩ := liftUniversal hr P V S π nat q e hev 1 i x
    refine ⟨n,orient n • ι V n,r,?_⟩
    change Lifts (e n (classifyingSpace V n) (orient n • orient n • ι V n)) x r
    rw [ModOperations.orient_cancel]
    exact h
  have units (n : ℕ) : Pair.LiftAt er (unit E S u) n :=
    Pair.unitAt (D := imageCW P) (p := p) er hr ne' u n (EMHomologyRigidity.sphereCW n) (sphereImage P S q n)
  have twist := SphereSwap.sphere_sign hr hι hpι P p S hd q
  exact Pair.assemble (D := imageCW P) (T := T) (ξ := ξ) (τ := τ) ex coord er hd u t twist ms (negative_homology hr hd w) (fun j => (hb j).1)
    (Pair.naturalActs ex er hr ht ne' cmp) hi hw hext b hn cross all units hm h0 hξ hτ

theorem result : MilnorSpec.result := by
  obtain ⟨ι,h0,hr,_,hs,_,hm⟩ := EMRepresent.classification.{0}
  obtain ⟨sq,odd⟩ := SteenrodBasis.result ι hr hs
  obtain ⟨e₂,ep⟩ := MilnorExpansion.result ι h0 hr hs hm
  obtain ⟨m₂,mp⟩ := MilnorProduct.result ι h0 hr hs hm
  refine ⟨ι,h0,hr,hs,hm,?_,?_⟩
  · intro Q
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact compute hr hs hm Nat.prime_two (sq Q)
      (fun n hn => ((UniversalHomology.calculation ι hr n hn).1 Q).2)
      (e₂ Q) (m₂ Q) (pullsTwo Q) (fun _ => rfl) (sqCons Q)
      (exteriorOfSingle (fun _ => rfl) (sqCons Q) (sqAdd Q)
        (Detection.singleOfBase (Detection.baseTwo Q)))
  · intro p hp ho h P B hP hB
    let : Fact p.Prime := ⟨hp⟩
    exact compute hr hs hm hp (odd p hp ho h P B hP hB)
      (fun n hn => ((UniversalHomology.calculation ι hr n hn).2 p hp ho P B hP hB).2)
      (ep p hp ho h P B hP hB) (mp p hp ho h P B hP hB)
      (pullsOdd h hP hB) (fun _ => rfl) (oddCons P B h)
      (exteriorOfSingle (fun _ => rfl) (oddCons P B h)
        (fun x y W => UniversalOddIndependence.testAct_add h x y W)
        (Detection.singleOfBase (Detection.baseOdd h hP hB)))
end IndexGeometry.TOP05.Milnor
