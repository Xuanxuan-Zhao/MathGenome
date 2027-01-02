import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisCarryModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisQuotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.CharP.Lemmas

noncomputable section
namespace IndexGeometry.TOP05.MargolisNilpotence
open MargolisLineSpec MargolisLine
variable {p : ℕ} {A : Steenrod p} {C : Set (Op p)} {x : Op p}
open MargolisLine.Cartan MilnorConvolutionSpec UniversalHomologySpec
open MilnorSpec (tower)
open scoped Classical
variable [Fact p.Prime]

def scaled (p u k : ℕ) := (tower p u).map (p^k * ·)

theorem exists_index (p : ℕ) [Fact p.Prime] (u k : ℕ) :
    ∃ i : Op p, i.2.val = (List.replicate (p^k) u,[]) ∧ ev i = delta p (scaled p u k) ∨
      u = 0 ∧ i = oneOp p ∧ ev i = delta p (scaled p u k) := by
  cases u with
  | zero => exact ⟨oneOp p,.inr ⟨rfl,rfl,one_ev⟩⟩
  | succ u =>
    obtain ⟨i,hi⟩ := Profile.repr_power (p := p) (u+1) k (by omega)
    exact ⟨i,.inl hi⟩

def idx (p : ℕ) [Fact p.Prime] (u k : ℕ) := (exists_index p u k).choose

theorem idx_ev (p : ℕ) [Fact p.Prime] (u k : ℕ) :
    ev (idx p u k) = delta p (scaled p u k) := by
  rcases (exists_index p u k).choose_spec with h | h
  · exact h.2
  · exact h.2.2

theorem idx_val (p : ℕ) [Fact p.Prime] {u : ℕ} (k : ℕ) (hu : 0 < u) :
    (idx p u k).2.val = (List.replicate (p^k) u,[]) := by
  rcases (exists_index p u k).choose_spec with h | h
  · exact h.1
  · exact (hu.ne' h.1).elim

theorem idx_word (A : Steenrod p) (u k : ℕ) (w : Word) (hw : valid p w) :
    A.word w (idx p u k) = delta p (scaled p u k) w := by
  rw [A.pairing _ hw]
  exact congrFun (idx_ev p u k) w

theorem split_scaled (p u k j : ℕ) (hj : j ≤ u) :
    scaled p u k = scaled p (u-j) (k+j) ++ scaled p j k := by
  have cut := congrArg (List.map (p^k * ·)) (Milnor.Pair.cut p u j hj)
  simpa [scaled,Milnor.Pair.high,List.map_map,Function.comp_def,pow_add,mul_assoc] using cut.symm

omit [Fact p.Prime] in
theorem delta_split (p u k : ℕ) (a b : Word) :
    delta p (scaled p u k) (a++b) =
      ∑ j ∈ Finset.range (u+1), delta p (scaled p (u-j) (k+j)) a *
        delta p (scaled p j k) b := by
  have len (u k : ℕ) : (scaled p u k).length = u := by simp [scaled,Milnor.Pair.tower_len]
  by_cases h : b.length ≤ u
  · rw [Finset.sum_eq_single_of_mem b.length (Finset.mem_range.mpr (by omega))]
    · rw [split_scaled p u k b.length h]
      have he : a ++ b = scaled p (u-b.length) (k+b.length) ++ scaled p b.length k ↔
          a = scaled p (u-b.length) (k+b.length) ∧ b = scaled p b.length k := by
        constructor
        · intro e
          have el := congrArg List.length e
          simp only [List.length_append,len] at el
          exact List.append_inj e (by rw [len]; omega)
        · rintro ⟨rfl,hb⟩
          exact congrArg (_ ++ ·) hb
      simp [delta,he,ite_and]; split_ifs <;> rfl
    · intro j _ hn
      have ne : b ≠ scaled p j k := fun e => hn ((congrArg List.length e).trans (len j k)).symm
      simp [delta,ne]
  · have ne : a ++ b ≠ scaled p u k := by
      intro e
      have := congrArg List.length e
      rw [List.length_append,len] at this
      omega
    rw [show delta p (scaled p u k) (a++b) = 0 by simp [delta,ne]]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have hn : b ≠ scaled p j k := fun e => by
      have := (congrArg List.length e).trans (len j k)
      omega
    simp [delta,hn]

/-- The coproduct of a Frobenius power of a Milnor generator,
evaluated on any two operations. -/
theorem mul_idx (A : Steenrod p) (u k : ℕ) (v w : Alg p) :
    A.mul v w (idx p u k) =
      ∑ j ∈ Finset.range (u+1), v (idx p (u-j) (k+j)) * w (idx p j k) := by
  let evl (i : Op p) : Alg p →ₗ[ZMod p] ZMod p := Finsupp.lapply i
  have aux (a : Word) (ha : valid p a) :
      A.mul (A.word a) w (idx p u k) =
        ∑ j ∈ Finset.range (u+1), A.word a (idx p (u-j) (k+j)) * w (idx p j k) := by
    let L := ∑ j ∈ Finset.range (u+1), A.word a (idx p (u-j) (k+j)) • evl (idx p j k)
    refine (by_words A ((evl (idx p u k)).comp (A.mul (A.word a))) L ?_ w).trans ?_
    · intro b hb
      have hab : valid p (a++b) := fun e => by simp [ha e,hb e]
      simp only [L,evl,LinearMap.comp_apply,Finsupp.lapply_apply,A.composite _ _ hab,
        LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,idx_word A _ _ _ hab,
        idx_word A _ _ _ ha,idx_word A _ _ _ hb]
      exact delta_split p u k a b
    · simp [L,evl,LinearMap.sum_apply]
  let L := ∑ j ∈ Finset.range (u+1), (evl (idx p (u-j) (k+j))).smulRight (w (idx p j k))
  refine (by_words A ((evl (idx p u k)).comp (A.mul.flip w)) L ?_ v).trans ?_
  · intro a ha
    simpa [L,evl,LinearMap.sum_apply] using aux a ha
  · simp [L,evl,LinearMap.sum_apply]

theorem idx_zero (p : ℕ) [Fact p.Prime] (k : ℕ) : idx p 0 k = oneOp p := by
  rcases (exists_index p 0 k).choose_spec with h | h
  · have hi := (idx p 0 k).2.property.1
    have hm : 0 ∈ (idx p 0 k).2.val.1 := by
      rw [idx,h.1]
      simp [(Fact.out : p.Prime).ne_zero]
    exact (lt_irrefl _ (hi 0 hm)).elim
  · exact h.2.1

variable {u k r : ℕ}

theorem selected_min (hs : Selected A C x r) (hx : x.2.val = (List.replicate (p^k) u,[])) :
    ∀ i ∈ C, ∀ j ∈ i.2.val.1, u ≤ j := by
  rcases hs.2 with ⟨j,_,h,_⟩ | ⟨v,m,_,h,_,lo⟩
  · simp [hx] at h
  have hm : u ∈ x.2.val.1 := by rw [hx]; simp [(Fact.out : p.Prime).ne_zero]
  rw [h] at hm
  have he := (List.mem_replicate.mp hm).2
  subst v
  exact fun i hi => (lo i hi).1

theorem small_zero (hs : Selected A C x r) (hx : x.2.val = (List.replicate (p^k) u,[]))
    {i : Op p} (hi : i ∈ C) (hn : i ≠ oneOp p) {m : ℕ} (hm : m < u) (a : ℕ) :
    basis p i (idx p m a) = 0 := by
  have ne : idx p m a ≠ i := by
    by_cases h : m = 0
    · rw [h,idx_zero]; exact hn.symm
    intro e
    have he := selected_min hs hx i hi m (by
      rw [← e,idx_val p a (by omega)]
      simp [(Fact.out : p.Prime).ne_zero])
    omega
  simp [basis,ne]

theorem primitive (hs : Selected A C x r) (hx : x.2.val = (List.replicate (p^k) u,[]))
    (hu : 0 < u) {i j : Op p} (hi : i ∈ C) (hj : j ∈ C)
    (ni : i ≠ oneOp p) (nj : j ≠ oneOp p) (a : ℕ) :
    A.mul (basis p i) (basis p j) (idx p u a) = 0 := by
  rw [mul_idx]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b < u
  · rw [small_zero hs hx hj nj hb,mul_zero]
  · rw [small_zero hs hx hi ni (show u-b < u by omega),zero_mul]

/-- The normalized bar coboundary of the coordinate dual to
ξ_{2u}^{p^(k-u)} is, up to sign, the cup of h_k with h_{k-u}. -/
theorem reduced_coproduct (hs : Selected A C x r)
    (hx : x.2.val = (List.replicate (p^k) u,[])) (hu : 0 < u) (hk : u ≤ k)
    {i j : Op p} (hi : i ∈ C) (hj : j ∈ C)
    (ni : i ≠ oneOp p) (nj : j ≠ oneOp p) :
    A.mul (basis p i) (basis p j) (idx p (u+u) (k-u)) =
      basis p i x * basis p j (idx p u (k-u)) := by
  rw [mul_idx,Finset.sum_eq_single_of_mem u (Finset.mem_range.mpr (by omega))]
  · rw [Nat.add_sub_cancel,Nat.sub_add_cancel hk,Profile.op_ext (idx p u k) x
      ((idx_val p k hu).trans hx.symm)]
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with h | h
    · rw [small_zero hs hx hj nj h,mul_zero]
    · rw [small_zero hs hx hi ni (show u+u-b < u by omega),zero_mul]

theorem next_missing (hs : Selected A C x r)
    (hx : x.2.val = (List.replicate (p^k) u,[])) (hu : 0 < u) :
    idx p u (k+1) ∉ C := by
  have hp : p.Prime := Fact.out
  rcases hs.2 with ⟨j,_,h,_⟩ | ⟨v,m,_,h,_,lo⟩
  · simp [hx] at h
  have hm : u ∈ x.2.val.1 := by rw [hx]; simp [hp.ne_zero]
  rw [h] at hm
  have he := (List.mem_replicate.mp hm).2
  subst v
  have hl := congrArg (fun z : List ℕ × List ℕ => z.1.length) (hx.symm.trans h)
  simp only [List.length_replicate] at hl
  have hk := (pow_right_strictMono₀ hp.one_lt).injective hl
  subst m
  intro hi
  have hb := (lo _ hi).2.2
  rw [idx_val p _ hu] at hb
  simp at hb

end IndexGeometry.TOP05.MargolisNilpotence

namespace IndexGeometry.TOP05.MargolisCarryModel
open MargolisLineSpec MargolisLine MargolisNilpotence MargolisCarryModelSpec
open MargolisLine.Cartan Selected Resolution MilnorConvolutionSpec MilnorConvolution
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {A : Steenrod p} {C : Set (Op p)}
  {x : Op p} {u k : ℕ}
set_option maxHeartbeats 900000
abbrev Poly (p : ℕ) := MvPolynomial Bool (ZMod p)
abbrev Y (p : ℕ) : Poly p := MvPolynomial.X false
abbrev Z (p : ℕ) : Poly p := MvPolynomial.X true

theorem powD (A : Steenrod p) (h2 : p ≠ 2) {a b : Op p} {n m : ℕ}
    (ha : a.2.val = (List.replicate m u,[]))
    (hb : b.2.val = (List.replicate (m*n) u,[])) :
    D A a ^ n = D A b := by
  let f := fun n => prod p (X p) (List.replicate (m*n) u)
  have e (c : Op p) (n : ℕ) (hc : c.2.val = (List.replicate (m*n) u,[])) :
      ev c = f n := by
    unfold ev test
    rw [hc]
    exact right_unit _ (fun h => (h2 h).elim)
  have ex := e a 1 (by simpa using ha)
  have aux (n : ℕ) (j : Op p) (w : UniversalHomologySpec.Word) (hw : valid p w) :
      (D A a ^ n) (A.word w) j = Cartan.C p (f n) (ev j) w := by
    induction n generalizing w with
    | zero =>
      rw [show f 0 = U p by simp [f]; rfl,left_unit _ (ev_clean j)]
      exact A.pairing _ hw _
    | succ n ih =>
      rw [pow_succ,Module.End.mul_apply]
      refine (D_word A a ((Finsupp.lapply j : Alg p →ₗ[ZMod p] ZMod p).comp (D A a ^ n)) _ ih w hw).trans ?_
      rw [← Cartan.assoc,ex]
      have cat : Cartan.C p (f 1) (f n) = f (n+1) := by
        unfold f
        rw [cat_prod _ _ _ (fun h => (h2 h).elim),← List.replicate_add,
          Nat.mul_one,Nat.mul_succ,Nat.add_comm]
      rw [cat]
  apply LinearMap.ext
  intro v
  ext j
  refine by_words A ((Finsupp.lapply j : Alg p →ₗ[ZMod p] ZMod p).comp (D A a ^ n))
    ((Finsupp.lapply j : Alg p →ₗ[ZMod p] ZMod p).comp (D A b)) ?_ v
  intro w hw
  refine (aux n j w hw).trans ?_
  rw [← e b n hb]
  exact (D_word A b (Finsupp.lapply j) (ev j) (fun t ht => A.pairing t ht j) w hw).symm

theorem operators (A : Steenrod p) (h2 : p ≠ 2) (a b : Op p)
    (ha : a.2.val.2 = []) (hb : b.2.val.2 = []) :
    ∃ F : Poly p →ₐ[ZMod p] Module.End (ZMod p) (Alg p),
      F (Y p) = D A a ∧ F (Z p) = D A b := by
  have comm : Cartan.C p (ev a) (ev b) = Cartan.C p (ev b) (ev a) := by
    unfold ev test
    rw [ha,hb]
    change Cartan.C p (Cartan.C p (prod p (X p) _) (U p)) (Cartan.C p (prod p (X p) _) (U p)) = Cartan.C p (Cartan.C p (prod p (X p) _) (U p)) (Cartan.C p (prod p (X p) _) (U p))
    simp only [right_unit _ (fun h => (h2 h).elim)]
    exact prod_comm (X p) (X p) _ _ (fun h => (h2 h).elim) (fun h => (h2 h).elim) (fun i j => swap_X Fact.out i (MilnorSpec.tower p j))
  have cd : Commute (D A a) (D A b) := by
    apply LinearMap.ext
    intro v
    ext j
    have aux (s t : Op p) (w) (hw : valid p w) :
        (D A s * D A t) (A.word w) j = Cartan.C p (Cartan.C p (ev t) (ev s)) (ev j) w := by
      rw [Cartan.assoc]
      exact D_word A t ((Finsupp.lapply j : Alg p →ₗ[ZMod p] ZMod p).comp (D A s))
        _ (D_word A s (Finsupp.lapply j) (ev j) (fun r hr => A.pairing r hr j)) w hw
    refine by_words A ((Finsupp.lapply j : Alg p →ₗ[ZMod p] ZMod p).comp (D A a * D A b))
      ((Finsupp.lapply j : Alg p →ₗ[ZMod p] ZMod p).comp (D A b * D A a)) ?_ v
    intro w hw
    exact (aux a b w hw).trans (by rw [← comm]; exact (aux b a w hw).symm)
  let f : Bool → Module.End (ZMod p) (Alg p) := fun i => if i then D A b else D A a
  let S := Algebra.adjoin (ZMod p) (Set.range f)
  let commS : IsMulCommutative S := Algebra.isMulCommutative_adjoin _ (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    cases i <;> cases j
    · exact Commute.refl _
    · exact cd
    · exact cd.symm
    · exact Commute.refl _)
  let : CommSemiring S := { (inferInstance : Semiring S) with mul_comm := fun a b => commS.is_comm.comm a b }
  let g : Bool → S := fun i => ⟨f i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  refine ⟨S.val.comp (MvPolynomial.aeval g), ?_, ?_⟩ <;>
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X] <;> rfl

open Restriction
def cut (x : Op p) : Square p →ₗ[ZMod p] Alg p :=
  Finsupp.lcomapDomain (Prod.mk x) (fun _ _ e => congrArg Prod.snd e)

theorem cut_basis (x i j : Op p) :
    cut x (basis p (i,j)) = basis p i x • basis p j := by
  ext k
  change basis p (i,j) (x,k) = _
  rw [Finsupp.smul_apply]
  simp [basis,Finsupp.single_apply,ite_and]
  split_ifs <;> rfl

theorem cut_tensor (x : Op p) (v w : Alg p) :
    cut x (tensor v w) = v x • w := by
  ext k
  exact tensor_apply v w x k

theorem left_mem (hc : FiniteHopf A C) {v : Alg p} (hv : v ∈ space C)
    (r : Op p × Op p) (hr : diag A v r ≠ 0) : r.1 ∈ C := by
  by_contra hn
  apply hr
  apply Cartan.agree ((Finsupp.lapply r).comp (diag A)) 0 v
  intro i hi
  by_contra h
  have hh := Profile.support_left A i r h
  exact hn (hc.2.2.2 i (hv i hi) _ hh.1 hh.2)

theorem leibniz (hc : FiniteHopf A C) (a b c : Op p) (t : ZMod p)
    (ha : Even a.1) (hc' : Even c.1)
    (hp : ∀ i ∈ C, ∀ j ∈ C, A.mul (basis p i) (basis p j) a =
      basis p i a * basis p j (oneOp p) + basis p i (oneOp p) * basis p j a +
      t * (basis p i b * basis p j c))
    (v w : Alg p) (hv : v ∈ space C) (hw : w ∈ space C) :
    D A a (A.mul v w) = A.mul (D A a v) w + A.mul v (D A a w) +
      t • A.mul (D A b v) (D A c w) := by
  let e := oneOp p
  let l := diag A v
  let m := diag A w
  have el : cut e l = v := by ext j; exact (counit A j _).2
  have em : cut e m = w := by ext j; exact (counit A j _).2
  change cut a (diag A (A.mul v w)) =
    A.mul (cut a l) w + A.mul v (cut a m) + t • A.mul (cut b l) (cut c m)
  rw [diag_mul]
  suffices cut a (box A l m) = A.mul (cut a l) (cut e m) +
      A.mul (cut e l) (cut a m) + t • A.mul (cut b l) (cut c m) by rwa [el,em] at this
  apply Cartan.agree ((cut a).comp ((box A).flip m))
    (((A.mul.flip (cut e m)).comp (cut a)) + ((A.mul.flip (cut a m)).comp (cut e)) +
      t • ((A.mul.flip (cut c m)).comp (cut b))) l
  rintro ⟨i,j⟩ hi
  have hmi := left_mem hc hv (i,j) hi
  let r := basis p (i,j)
  apply Cartan.agree ((cut a).comp (box A r))
    (((A.mul (cut a r)).comp (cut e)) + ((A.mul (cut e r)).comp (cut a)) +
      t • ((A.mul (cut b r)).comp (cut c))) m
  rintro ⟨f,g⟩ hf
  have hmf := left_mem hc hw (f,g) hf
  have signEq (s : Op p) (hs : Even s.1) :
      (-1:ZMod p)^(j.1*f.1) * basis p f s = basis p f s := by
    by_cases h : s = f
    · subst f; rw [(hs.mul_left _).neg_one_pow,one_mul]
    · simp [basis,h]
  simp only [LinearMap.comp_apply,LinearMap.add_apply,r,box,lin_basis,cross,
    cut_tensor,hp i hmi f hmf,cut_basis,map_smul,LinearMap.smul_apply,
    smul_smul,add_smul,e]
  simp only [← add_smul,smul_smul]
  congr 1
  linear_combination basis p i a * signEq (oneOp p) (by exact ⟨0,rfl⟩) +
    basis p i (oneOp p) * signEq a ha + t * basis p i b * signEq c hc'

section
variable {B : Type} [CommRing B] [Algebra (ZMod p) B]
local notation "K" => ZMod p
open Algebra.TensorProduct

theorem frob_sum (a b : B ⊗[K] B) (n : ℕ) :
    (a+b)^(p^n) = a^(p^n) + b^(p^n) := by
  nontriviality B ⊗[K] B
  let : CharP (B ⊗[K] B) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap K _) p (Fact.out : p.Prime).ne_zero
  exact add_pow_char_pow a b p n

theorem prim_pow (y : B) (n : ℕ) :
    (y ⊗ₜ[K] (1:B) + (1:B) ⊗ₜ[K] y)^(p^n) =
      (y^(p^n)) ⊗ₜ[K] (1:B) + (1:B) ⊗ₜ[K] (y^(p^n)) := by
  rw [frob_sum,tmul_pow,tmul_pow,one_pow]

theorem coalgebra (q : Poly p →ₐ[K] B) (sur : Function.Surjective q)
    (ker : ∀ a, q a = 0 ↔ ((Y p)^(p^u))^p ∣ a) :
    ∃ d : B →ₐ[K] B ⊗[K] B, coassoc d ∧
      (q (Y p)^(p^u))^p = 0 ∧
      d (q (Y p)) = q (Y p) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] q (Y p) ∧
      d (q (Z p)) = q (Z p) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] q (Z p) + (q (Y p)^(p^u)) ⊗ₜ[K] q (Y p) := by
  let y := q (Y p)
  let z := q (Z p)
  have nil : (y^(p^u))^p = 0 := by
    unfold y
    rw [← map_pow,← map_pow,ker]
  let f : Bool → B ⊗[K] B := fun i => if i then
    z ⊗ₜ[K] 1 + 1 ⊗ₜ[K] z + (y^(p^u)) ⊗ₜ[K] y else y ⊗ₜ[K] 1 + 1 ⊗ₜ[K] y
  let g : Poly p →ₐ[K] B ⊗[K] B := MvPolynomial.aeval f
  have gy : g (Y p) = y ⊗ₜ[K] 1 + 1 ⊗ₜ[K] y := MvPolynomial.aeval_X f false
  have gz : g (Z p) = z ⊗ₜ[K] 1 + 1 ⊗ₜ[K] z + (y^(p^u)) ⊗ₜ[K] y := MvPolynomial.aeval_X f true
  have zero : g ((Y p ^ (p^u))^p) = 0 := by
    rw [map_pow,map_pow,gy,← pow_mul,← pow_succ,prim_pow,pow_succ,pow_mul,nil]
    simp
  have inc : RingHom.ker q ≤ RingHom.ker g := by
    intro a ha
    obtain ⟨b,rfl⟩ := (ker a).mp ha
    change g _ = 0
    rw [map_mul,zero,zero_mul]
  let d := AlgHom.liftOfSurjective q sur g inc
  have dq (a) : d (q a) = g a := by
    exact AlgHom.liftOfSurjective_apply q sur g inc a
  have dy : d y = y ⊗ₜ[K] 1 + 1 ⊗ₜ[K] y := (dq _).trans gy
  have dz : d z = z ⊗ₜ[K] 1 + 1 ⊗ₜ[K] z + (y^(p^u)) ⊗ₜ[K] y := (dq _).trans gz
  refine ⟨d,?_,nil,dy,dz⟩
  have dx : d (y^(p^u)) = (y^(p^u)) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (y^(p^u)) := by
    rw [map_pow,dy,prim_pow]
  let l := ((Algebra.TensorProduct.assoc K K K B B B).toAlgHom.comp
    (Algebra.TensorProduct.map d (AlgHom.id K B))).comp d
  let r := (Algebra.TensorProduct.map (AlgHom.id K B) d).comp d
  have eq : l.comp q = r.comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · change l y = r y
      simp only [l,r,AlgHom.comp_apply,dy,map_add,map_tmul,AlgHom.id_apply,map_one,
        TensorProduct.add_tmul,TensorProduct.tmul_add,AlgEquiv.coe_toAlgHom,assoc_tmul,
        one_def]
      abel
    · change l z = r z
      simp only [l,r,AlgHom.comp_apply,dz,map_add,map_tmul,AlgHom.id_apply,map_one,
        dx,dy,TensorProduct.add_tmul,TensorProduct.tmul_add,AlgEquiv.coe_toAlgHom,assoc_tmul,
        one_def]
      abel
  intro a
  obtain ⟨b,rfl⟩ := sur a
  exact DFunLike.congr_fun eq b
end

local notation "K" => ZMod p
variable {B : Type} [CommRing B] [Algebra (ZMod p) B]

theorem evaluation (q : Poly p →ₐ[K] B) (sur : Function.Surjective q)
    (ker : ∀ a, q a = 0 ↔ ((Y p)^(p^u))^p ∣ a)
    (F : Poly p →ₐ[K] Module.End K (Alg p))
    (nil : ∀ v ∈ space C, F ((Y p ^ (p^u))^p) v = 0) :
    ∃ E : B →ₗ[K] Alg p →ₗ[K] K,
      ∀ a v, v ∈ space C → E (q a) v = F a v (oneOp p) := by
  obtain ⟨s,hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  let E : B →ₗ[K] Alg p →ₗ[K] K :=
    { toFun := fun a => (Finsupp.lapply (oneOp p) : Alg p →ₗ[K] K).comp (F (s a))
      map_add' := by intros; apply LinearMap.ext; intro v; simp
      map_smul' := by intros; apply LinearMap.ext; intro v; simp }
  refine ⟨E,?_⟩
  intro a v hv
  have eq : q (s (q a)) = q a := DFunLike.congr_fun hs (q a)
  obtain ⟨b,hb⟩ := (ker (s (q a) - a)).mp (by rw [map_sub,eq,sub_self])
  have h : F (s (q a) - a) v = 0 := by
    rw [hb,mul_comm,map_mul,Module.End.mul_apply,nil v hv,map_zero]
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at h
  exact congrArg (fun z : Alg p => z (oneOp p)) h

theorem space_mul (hc : FiniteHopf A C) {v w : Alg p}
    (hv : v ∈ space C) (hw : w ∈ space C) : A.mul v w ∈ space C := by
  refine (show v ∈ (space C).comap (A.mul.flip w) from basis_span v ?_)
  intro i hi
  exact L_mem hc (hv i hi) hw

theorem pair_shift (E : B →ₗ[K] Alg p →ₗ[K] K) (v w v' w' : Alg p) (a b : B)
    (ha : ∀ s, E (s*a) v = E s v') (hb : ∀ s, E (s*b) w = E s w')
    (m : B ⊗[K] B) :
    pairing (E.flip v) (E.flip w) (m * (a ⊗ₜ[K] b)) = pairing (E.flip v') (E.flip w') m := by
  induction m using TensorProduct.inductionOn with
  | add s t hs ht => rw [add_mul,map_add,map_add,hs,ht]
  | tmul s t =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul,pairing,TensorProduct.lift.tmul,
      LinearMap.smulRight_apply,LinearMap.smul_apply,LinearMap.flip_apply,ha,hb]

theorem pair_law (hc : FiniteHopf A C) (q : Poly p →ₐ[K] B) (sur : Function.Surjective q)
    (F : Poly p →ₐ[K] Module.End K (Alg p))
    (E : B →ₗ[K] Alg p →ₗ[K] K)
    (he : ∀ a v, v ∈ space C → E (q a) v = F a v (oneOp p))
    (d : B →ₐ[K] B ⊗[K] B)
    (a b : Op p)
    (fy : F (Y p) = D A a) (fz : F (Z p) = D A b)
    (fx : F (Y p ^ (p^u)) = D A x)
    (dy : d (q (Y p)) = q (Y p) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] q (Y p))
    (dz : d (q (Z p)) = q (Z p) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] q (Z p) +
      (q (Y p)^(p^u)) ⊗ₜ[K] q (Y p))
    (ly : ∀ v w, v ∈ space C → w ∈ space C →
      D A a (A.mul v w) = A.mul (D A a v) w + A.mul v (D A a w))
    (lz : ∀ v w, v ∈ space C → w ∈ space C →
      D A b (A.mul v w) = A.mul (D A b v) w + A.mul v (D A b w) + A.mul (D A x v) (D A a w)) :
    ∀ s v w, v ∈ space C → w ∈ space C →
      E s (A.mul v w) = pairing (E.flip v) (E.flip w) (d s) := by
  have shift (r : Poly p) (i : Op p) (hr : F r = D A i) (v) (hv : v ∈ space C) (s) :
      E (s * q r) v = E s (D A i v) := by
    obtain ⟨m,rfl⟩ := sur s
    rw [← map_mul,he _ _ hv,he _ _ (D_mem hc i hv),map_mul,hr,Module.End.mul_apply]
  have unit (v : Alg p) (s : B) : E (s*1) v = E s v := by rw [mul_one]
  have one (v) (hv : v ∈ space C) : E 1 v = v (oneOp p) := by
    simpa using he 1 v hv
  intro s
  obtain ⟨r,rfl⟩ := sur s
  induction r using MvPolynomial.induction_on with
  | C c =>
    intro v w hv hw
    change E (q (algebraMap K (Poly p) c)) _ = pairing (E.flip v) (E.flip w) (d (q (algebraMap K (Poly p) c)))
    rw [AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,map_smul,
      one _ (space_mul hc hv hw),Algebra.TensorProduct.one_def]
    simp only [pairing,TensorProduct.lift.tmul,LinearMap.smulRight_apply,LinearMap.smul_apply,
      LinearMap.flip_apply,one v hv,one w hw,smul_eq_mul]
    congr 1; simpa [idx_zero] using mul_idx A 0 0 v w
  | add r s hr hs =>
    intro v w hv hw
    rw [map_add,map_add,LinearMap.add_apply,map_add,map_add,hr _ _ hv hw,hs _ _ hv hw]
  | mul_X r i ih =>
    intro v w hv hw
    rw [map_mul q,map_mul d]
    cases i
    · rw [shift _ _ fy _ (space_mul hc hv hw),ly _ _ hv hw,map_add,dy,mul_add,map_add,
        pair_shift E _ _ _ _ _ _ (shift _ _ fy v hv) (unit w),
        pair_shift E _ _ _ _ _ _ (unit v) (shift _ _ fy w hw),
        ih _ _ (D_mem hc a hv) hw,ih _ _ hv (D_mem hc a hw)]
    · rw [shift _ _ fz _ (space_mul hc hv hw),lz _ _ hv hw,map_add,map_add,dz,mul_add,mul_add,
        map_add,map_add,← map_pow q,
        pair_shift E _ _ _ _ _ _ (shift _ _ fz v hv) (unit w),
        pair_shift E _ _ _ _ _ _ (unit v) (shift _ _ fz w hw),
        pair_shift E _ _ _ _ _ _ (shift _ _ fx v hv) (shift _ _ fy w hw),
        ih _ _ (D_mem hc b hv) hw,ih _ _ hv (D_mem hc b hw),
        ih _ _ (D_mem hc x hv) (D_mem hc a hw)]

theorem full_formula {a b c : Op p} (na : a ≠ oneOp p) (nb : b ≠ oneOp p) (nc : c ≠ oneOp p)
    (t : K) (h : ∀ i ∈ C, ∀ j ∈ C, i ≠ oneOp p → j ≠ oneOp p →
      A.mul (basis p i) (basis p j) a = t * (basis p i b * basis p j c)) :
    ∀ i ∈ C, ∀ j ∈ C, A.mul (basis p i) (basis p j) a =
      basis p i a * basis p j (oneOp p) + basis p i (oneOp p) * basis p j a +
      t * (basis p i b * basis p j c) := by
  intro i hi j hj
  by_cases ni : i = oneOp p
  · subst i; rw [(A.unit _).1]; simp [basis,na,nb]
  by_cases nj : j = oneOp p
  · subst j; rw [(A.unit _).2]; simp [basis,na,nc]
  rw [h i hi j hj ni nj]
  simp [basis,Ne.symm ni,Ne.symm nj]

theorem properties (h2 : p ≠ 2) {i : Op p} (hi : i.2.val = (List.replicate (p^k) u,[])) :
    i ≠ oneOp p ∧ Even i.1 := by
  constructor
  · intro e
    subst i
    have h := congrArg (fun z : List ℕ × List ℕ => z.1.length) hi
    simp [oneOp] at h
    exact pow_ne_zero k (Fact.out : p.Prime).ne_zero h.symm
  · have hd := i.2.property.2.2.2.2
    rw [hi] at hd
    simp [MilnorSpec.xiDeg,h2] at hd
    rw [← hd]
    exact Even.mul_left (even_two.mul_right _) _

theorem result : MargolisCarryModelSpec.result := by
  intro p inst A C x u k h2 hc hs hu hk hx
  let a := idx p u (k-u)
  let b := idx p (u+u) (k-u)
  have ha : a.2.val = (List.replicate (p^(k-u)) u,[]) := idx_val p _ hu
  have hb : b.2.val = (List.replicate (p^(k-u)) (u+u),[]) := idx_val p _ (by omega)
  obtain ⟨na,ea⟩ := properties h2 ha
  obtain ⟨nb,eb⟩ := properties h2 hb
  have nx := (properties h2 hx).1
  obtain ⟨F,fy,fz⟩ := operators A h2 a b (by rw [ha]) (by rw [hb])
  have fx : F (Y p ^ (p^u)) = D A x := by
    rw [map_pow,fy]
    exact powD A h2 ha (by rw [← pow_add,Nat.sub_add_cancel hk,hx])
  have nil : ∀ v ∈ space C, F ((Y p ^ (p^u))^p) v = 0 := by
    intro v hv
    have eq : D A x ^ p = D A (idx p u (k+1)) :=
      powD A h2 hx (by rw [idx_val p _ hu,pow_succ])
    rw [map_pow,fx,eq]
    apply Cartan.agree (D A _) 0 v
    intro i hi
    apply D_rest
    intro hd
    exact next_missing hs hx hu (hc.2.2.2 i (hv i hi) _ hd.1 hd.2)
  let I : Ideal (Poly p) := Ideal.span {((Y p)^(p^u))^p}
  let B := Poly p ⧸ I
  let q : Poly p →ₐ[ZMod p] B := Ideal.Quotient.mkₐ _ I
  have sur : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ I
  have ker (r) : q r = 0 ↔ ((Y p)^(p^u))^p ∣ r :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  obtain ⟨d,co,h0,dy,dz⟩ := coalgebra q sur ker
  obtain ⟨E,he⟩ := evaluation q sur ker F nil
  refine ⟨B,inferInstance,inferInstance,d,q (Y p),q (Z p),E,co,h0,dy,dz,?_,?_,?_⟩
  · intro i hi
    simpa using he 1 _ (basic hi)
  · have hy := leibniz hc a x a 0 ea ea (full_formula na nx na 0 (by
      intro i hi j hj ni nj
      rw [zero_mul]
      exact MargolisNilpotence.primitive hs hx hu hi hj ni nj _))
    have hz := leibniz hc b x a 1 eb ea (full_formula nb nx na 1 (by
      intro i hi j hj ni nj
      rw [one_mul]
      exact reduced_coproduct hs hx hu hk hi hj ni nj))
    simp only [zero_smul,add_zero] at hy
    simp only [one_smul] at hz
    intro s i hi j hj
    exact pair_law hc q sur F E he d a b fy fz fx dy dz hy hz s _ _ (basic hi) (basic hj)
  · intro i _ _
    obtain ⟨c,hc'⟩ : ∃ c : Op p, c.2.val = (List.replicate (p^k*i) u,[]) := by
      refine ⟨⟨_,(List.replicate (p^k*i) u,[]), ?_,List.pairwise_replicate_of_refl,
        by simp,fun _ => rfl,rfl⟩,rfl⟩
      intro j hj
      exact (List.mem_replicate.mp hj).2.symm ▸ hu
    refine ⟨c,hc',?_⟩
    intro j hj
    change E ((q (Y p) ^ (p^u)) ^ i) _ = _
    rw [← map_pow q,← map_pow q,he _ _ (basic hj),map_pow F,fx,powD A h2 hx hc']
    exact (counit A c _).1

end IndexGeometry.TOP05.MargolisCarryModel
