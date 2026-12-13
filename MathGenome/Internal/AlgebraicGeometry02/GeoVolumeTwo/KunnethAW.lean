import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.KunnethAW
open CategoryTheory Opposite LinearAlgebraicGroups.Specs.OrderedCechComparison
open scoped TensorProduct DirectSum
noncomputable section
universe u
namespace GeoVolumeTwo.KunnethAW
set_option backward.isDefEq.respectTransparency false
variable {k D E I : Type u} [Field k] [CompleteLattice D] [CompleteLattice E] [LinearOrder I]
  (U : I → D) (V : I → E) (P : Dᵒᵖ ⥤ ModuleCat.{u} k) (Q : Eᵒᵖ ⥤ ModuleCat.{u} k)
theorem tuple_pair (n : ℕ) (t : Fin (n+1) ↪o I) :
  tupleOpen (pair U V) t = (tupleOpen U t, tupleOpen V t)
  := le_antisymm (pair_le U V t) (le_iInf fun i => ⟨iInf_le _ i,iInf_le _ i⟩)

theorem aw_pure
    (p q : ℕ) (x : term U P p) (y : term V Q q) :
  aw U V P Q (inc (cechComplex U P) p x ⊗ₜ[k] inc (cechComplex V Q) q y) =
    inc (joint U V P Q) (p+q) (fun t =>
      ev U P t (front p q) (pair_le U V t).1 x ⊗ₜ[k]
      ev V Q t (back p q) (pair_le U V t).2 y)

  := by
  simp only [aw, inc, TensorProduct.lift.tmul, DirectSum.toModule_lof, LinearMap.flip_apply,
    TensorProduct.curry_apply, LinearMap.comp_apply]
  rfl

def pull {p n} (a : Fin (p+1) ↪o Fin (n+1)) : term U P p →ₗ[k] term U P n :=
  LinearMap.pi fun t => ev U P t a le_rfl

abbrev d (p : ℕ) : term U P p →ₗ[k] term U P (p+1) :=
  ((cechComplex U P).d p (p+1)).hom

lemma d_eq (p : ℕ) :
    d U P p = ∑ i : Fin (p+2), (-1:k)^i.val • pull U P i.succAboveOrderEmb := by
  simp only [d, cechComplex, CochainComplex.of_d, differential, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_smul_eq_zsmul k]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

lemma ev_pull {p m n} (a : Fin (p+1) ↪o Fin (m+1)) (b : Fin (m+1) ↪o Fin (n+1))
    (t : Fin (n+1) ↪o I) {W} (h : W ≤ tupleOpen U t) (x : term U P p) :
    ev U P t b h (pull U P a x) = ev U P t (a.trans b) h x := by
  change P.map _ (P.map _ (x (a.trans (b.trans t)))) = P.map _ _
  rw [← ModuleCat.comp_apply, ← P.map_comp]
  rfl


def cup {p q n} (a : Fin (p+1) ↪o Fin (n+1)) (b : Fin (q+1) ↪o Fin (n+1)) :
    term U P p →ₗ[k] term V Q q →ₗ[k] term (pair U V) (box P Q) n :=
  TensorProduct.curry (LinearMap.pi fun t => TensorProduct.map
    (ev U P t a (pair_le U V t).1) (ev V Q t b (pair_le U V t).2))

variable {p q m n : ℕ}

lemma cup_apply (a : Fin (p+1) ↪o Fin (n+1)) (b : Fin (q+1) ↪o Fin (n+1))
    (x : term U P p) (y : term V Q q) (t : Fin (n+1) ↪o I) :
    cup U V P Q a b x y t =
      ev U P t a (pair_le U V t).1 x ⊗ₜ[k] ev V Q t b (pair_le U V t).2 y := rfl

lemma pull_cup (a : Fin (p+1) ↪o Fin (m+1)) (b : Fin (q+1) ↪o Fin (m+1))
    (c : Fin (m+1) ↪o Fin (n+1)) (x : term U P p) (y : term V Q q) :
    pull (pair U V) (box P Q) c (cup U V P Q a b x y) =
      cup U V P Q (a.trans c) (b.trans c) x y := by
  funext t
  rw [cup_apply]
  change P.map _ (P.map _ (x (a.trans (c.trans t)))) ⊗ₜ[k]
    Q.map _ (Q.map _ (y (b.trans (c.trans t)))) = _
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← P.map_comp, ← Q.map_comp]
  rfl

lemma cup_left (a : Fin (m+1) ↪o Fin (n+1)) (b : Fin (q+1) ↪o Fin (n+1))
    (c : Fin (p+1) ↪o Fin (m+1)) (x : term U P p) (y : term V Q q) :
    cup U V P Q a b (pull U P c x) y = cup U V P Q (c.trans a) b x y := by
  funext t
  rw [cup_apply, cup_apply, ev_pull]

lemma cup_right (a : Fin (p+1) ↪o Fin (n+1)) (b : Fin (m+1) ↪o Fin (n+1))
    (c : Fin (q+1) ↪o Fin (m+1)) (x : term U P p) (y : term V Q q) :
    cup U V P Q a b x (pull V Q c y) = cup U V P Q a (c.trans b) x y := by
  funext t
  rw [cup_apply, cup_apply, ev_pull]

def li (q : ℕ) (i : Fin (p+1)) : Fin (p+q+2) := ⟨i.val,by omega⟩
def ri (p : ℕ) (i : Fin (q+1)) : Fin (p+q+2) := ⟨p+1+i.val,by omega⟩

/-- Split after vertex p. The last left face and first right face cancel. -/
lemma split_faces {M : Type u} [AddCommGroup M] [Module k M]
    (F : Fin (p+q+2) → M) (G : Fin (p+2) → M) (H : Fin (q+2) → M)
    (hl : ∀ i, F (li q i) = G i.castSucc) (hr : ∀ i, F (ri p i) = H i.succ)
    (hc : G (Fin.last _) = H 0) :
    ∑ i, (-1:k)^i.val • F i =
      (∑ i, (-1:k)^i.val • G i) + (-1:k)^p • ∑ i, (-1:k)^i.val • H i := by
  have hs (f : Fin (p+q+2) → M) : ∑ i, f i =
      (∑ i, f (li q i)) + ∑ i, f (ri p i) := by
    let e := finCongr (show p+1+(q+1) = p+q+2 by omega)
    rw [← Equiv.sum_comp e f, Fin.sum_univ_add (a := p+1) (b := q+1)]
    rfl
  rw [hs, Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := q+1), smul_add,
    Finset.smul_sum]
  simp only [hl, hr, hc, Fin.val_last, Fin.val_zero, pow_zero, one_smul, Fin.val_castSucc,
    Fin.val_succ, smul_smul, ← pow_add]
  have e (i : Fin (q+1)) : (ri p i).val = p + (i.val+1) := by unfold ri; dsimp; omega
  simp only [e, show ∀ i : Fin (p+1), (li q i).val = i.val from fun _ => rfl,
    pow_succ (-1:k) p, mul_neg_one, neg_smul]
  abel

def firstLong (p q : ℕ) : Fin (p+2) ↪o Fin (p+q+2) := Fin.castLEOrderEmb (by omega)
def lastShort (p q : ℕ) : Fin (q+1) ↪o Fin (p+q+2) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨p+1+i.val, by omega⟩)
    (by intro i j h; exact Nat.add_lt_add_left h _)

lemma front_val (i : Fin (p+1)) : (front p q i).val = i.val := rfl
lemma back_val (i : Fin (q+1)) : (back p q i).val = p+i.val := rfl
lemma first_val (i : Fin (p+2)) : (firstLong p q i).val = i.val := rfl
lemma last_val (i : Fin (q+1)) : (lastShort p q i).val = p+1+i.val := rfl

def short (p q : ℕ) : Fin (p+1) ↪o Fin (p+q+2) := front p (q+1)
def long (p q : ℕ) : Fin (q+2) ↪o Fin (p+q+2) := back p (q+1)
lemma short_val (i : Fin (p+1)) : (short p q i).val = i.val := rfl
lemma long_val (i : Fin (q+2)) : (long p q i).val = p+i.val := rfl

/-- The Alexander–Whitney product obeys the graded Leibniz rule. -/
lemma leibniz (x : term U P p) (y : term V Q q) :
    d (pair U V) (box P Q) (p+q) (cup U V P Q (front p q) (back p q) x y) =
    cup U V P Q (firstLong p q) (lastShort p q) (d U P p x) y +
    (-1:k)^p • cup U V P Q (short p q) (long p q) x (d V Q q y) := by
  simp only [d_eq, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    pull_cup, cup_left, cup_right]
  refine split_faces (p := p) (q := q) _ _ _ ?_ ?_ ?_
  all_goals try intro i
  all_goals congr 3
  all_goals
    ext j
    simp only [RelEmbedding.trans_apply, Fin.coe_succAboveOrderEmb, Fin.succAbove,
      Fin.lt_def, Fin.val_castSucc, Fin.val_succ, front_val, back_val, first_val, last_val, short_val, long_val, li, ri, Fin.val_last, Fin.val_zero]
    (try split_ifs) <;> (try simp only [Fin.val_castSucc, Fin.val_succ, front_val, back_val]) <;> omega

/-- Express a homogeneous product in any equal degree using the vertex indices. -/
lemma aw_degree (x : term U P p) (y : term V Q q) (hn : p+q = n)
    (a : Fin (p+1) ↪o Fin (n+1)) (b : Fin (q+1) ↪o Fin (n+1))
    (ha : ∀ i, (a i).val = i.val) (hb : ∀ i, (b i).val = p+i.val) :
    aw U V P Q (inc (cechComplex U P) p x ⊗ₜ[k] inc (cechComplex V Q) q y) =
      inc (joint U V P Q) n (cup U V P Q a b x y) := by
  subst n
  have ea : a = front p q := by ext i; exact ha i
  have eb : b = back p q := by ext i; exact hb i
  subst a b
  exact aw_pure U V P Q p q x y

variable (K : CochainComplex (ModuleCat.{u} k) ℕ)
lemma δ_inc (i : ℕ) (x : K.X i) : δ K (inc K i x) = inc K (i+1) (K.d i (i+1) x) := by
  rw [δ, inc, DirectSum.toModule_lof]; rfl

lemma ε_inc (i : ℕ) (x : K.X i) : ε K (inc K i x) = (-1:k)^i • inc K i x := by
  simp only [ε, inc, DirectSum.lmap_lof, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

lemma comm_pure (x : term U P p) (y : term V Q q) :
    δ (joint U V P Q) (aw U V P Q
      (inc (cechComplex U P) p x ⊗ₜ[k] inc (cechComplex V Q) q y)) =
    aw U V P Q (dTensor (cechComplex U P) (cechComplex V Q)
      (inc (cechComplex U P) p x ⊗ₜ[k] inc (cechComplex V Q) q y)) := by
  rw [aw_degree U V P Q x y rfl (front p q) (back p q) (fun _ => rfl) (fun _ => rfl),
    δ_inc, dTensor, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, δ_inc, ε_inc, δ_inc, ← TensorProduct.smul_tmul', map_add, map_smul]
  erw [aw_degree U V P Q (d U P p x) y (show p+1+q = p+q+1 by omega)
        (firstLong p q) (lastShort p q) (fun _ => rfl) (fun _ => rfl),
      aw_degree U V P Q x (d V Q q y) rfl (short p q) (long p q)
        (fun _ => rfl) (fun _ => rfl)]
  exact (congrArg (inc (joint U V P Q) (p+q+1)) (leibniz U V P Q x y)).trans
    (by rw [map_add, map_smul]; rfl)

theorem aw_comm :
    δ (joint U V P Q) ∘ₗ aw U V P Q =
    aw U V P Q ∘ₗ dTensor (cechComplex U P) (cechComplex V Q) := by
  apply TensorProduct.ext'
  intro x y
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add c e hc he => rw [TensorProduct.tmul_add, map_add, map_add, hc, he]
    | of j b => exact comm_pure U V P Q (p := i) (q := j) a b

end GeoVolumeTwo.KunnethAW
