import Mathlib.Order.Preorder.Finite
import Mathlib.FieldTheory.Finite.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerFaceDiagonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerDiagonal

noncomputable section
open CategoryTheory P202Specs.SingularChains
open P202Specs.AlexanderWhitney (interval)
open scoped Simplicial
universe w
namespace IndexGeometry.TOP05.OddFace
open OddDiagonalSpec ProductSpec OddDiagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
variable {n m k p r : ℕ}

abbrev Emb (m n : ℕ) := Fin (m+1) ↪o Fin (n+1)
def arr (f : Emb m n) : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk f.toOrderHom
def sim (f : Emb m n) : Simplex (Model.{w} n) m :=
  ULift.up (SimplexCategory.toTop.map (arr f))

lemma sim_inj : Function.Injective (sim.{w} (m:=m) (n:=n)) := by
  intro f g e
  ext i
  have h := congrArg (fun s => (simplexEquiv (Model.{w} n) m s (Convexity.StdSimplex.single i)).down) e
  change (Convexity.StdSimplex.single (R:=ℝ) i).map f = (Convexity.StdSimplex.single i).map g at h
  simp only [Convexity.StdSimplex.map_single] at h
  exact congrArg Fin.val (Convexity.StdSimplex.single_injective h)

def skip (i : Fin (m+2)) : Emb m (m+1) :=
  OrderEmbedding.ofStrictMono _ (Fin.strictMono_succAbove i)

lemma face_sim (f : Emb (m+1) n) (i : Fin (m+2)) :
    face i (sim.{w} f) = sim ((skip i).trans f) := by
  change ULift.up (SimplexCategory.toTop.map (arr (skip i)) ≫ SimplexCategory.toTop.map (arr f)) = _
  rw [← Functor.map_comp]
  rfl

def apex (n : ℕ) : Emb 0 n :=
  OrderEmbedding.ofStrictMono _ (show StrictMono (fun _ : Fin 1 => (0 : Fin (n+1))) from fun a b h => by omega)

def cone (f : Emb m n) (hf : f 0 ≠ 0) : Emb (m+1) n :=
  OrderEmbedding.ofStrictMono _ (show StrictMono (Fin.cons (0 : Fin (n+1)) (fun i => f i) : Fin (m+2) → Fin (n+1)) from by
    intro a b h
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact False.elim (lt_irrefl _ h)
      | succ b => simpa using (Fin.pos_of_ne_zero hf).trans_le (f.monotone (Fin.zero_le b))
    | succ a =>
      cases b using Fin.cases with
      | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) h)
      | succ b => simpa using f.strictMono (Fin.succ_lt_succ_iff.mp h))

@[simp] lemma cone_zero (f : Emb m n) (hf : f 0 ≠ 0) : cone f hf 0 = 0 := by simp [cone]
@[simp] lemma cone_succ (f : Emb m n) (hf : f 0 ≠ 0) (i : Fin (m+1)) :
    cone f hf i.succ = f i := by simp [cone]


@[simp] lemma skip_apply (i : Fin (m+2)) (j : Fin (m+1)) : skip i j = i.succAbove j := rfl

def h (n m : ℕ) : Chains ℤ (Model.{w} n) m →ₗ[ℤ] Chains ℤ (Model.{w} n) (m+1) :=
  extend (Function.extend sim (fun f : Emb m n =>
    if e : f 0 ≠ 0 then gen (sim (cone f e)) else 0) (fun _ => 0))

lemma h_sim (f : Emb m n) :
    h.{w} n m (gen (sim f)) = if e : f 0 ≠ 0 then gen (sim (cone f e)) else 0 := by
  rw [h,gen,extend_single,sim_inj.extend_apply]

lemma bd_sim (f : Emb (m+1) n) :
    bd _ m (gen (sim.{w} f)) = gen (sim ((skip 0).trans f)) -
      ∑ i : Fin (m+1), (-1 : ℤ)^i.val • gen (sim ((skip i.succ).trans f)) := by
  refine (P202.SingularChains.boundary_single ℤ ℤ _ m (sim f) 1).trans ?_
  simp only [Fin.sum_univ_succ,face_sim,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,
    pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg,gen]

lemma drop_cone (f : Emb m n) (e : f 0 ≠ 0) : (skip 0).trans (cone f e) = f := by
  ext j : 1
  simp

lemma h_zero (f : Emb 0 n) : bd _ 0 (h.{w} n 0 (gen (sim f))) =
    gen (sim f) - gen (sim (apex n)) := by
  rw [h_sim]
  split
  next e =>
    have he : (skip (m:=0) (Fin.succ 0)).trans (cone f e) = apex n := by
      ext j : 1
      rw [show j = 0 by omega]
      simp [apex]
    rw [bd_sim,drop_cone]
    simp only [Nat.reduceAdd,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul]
    rw [he]
  next e =>
    have he : f = apex n := by
      ext j : 1
      rw [show j = 0 by omega]
      exact not_ne_iff.mp e
    rw [he,map_zero,sub_self]

lemma h_pos (f : Emb (m+1) n) : bd _ (m+1) (h.{w} n (m+1) (gen (sim f))) =
    gen (sim f) - h n m (bd _ m (gen (sim f))) := by
  by_cases e : f 0 = 0
  · have he : ((skip 0).trans f) 0 ≠ 0 := by
      apply ne_of_gt
      nth_rw 1 [← e]
      exact f.strictMono (by simp)
    have hd : cone ((skip 0).trans f) he = f := by
      ext j : 1
      cases j using Fin.cases <;> simp [e]
    have hz (i : Fin (m+1)) : ((skip i.succ).trans f) 0 = 0 := by
      simp [e]
    rw [h_sim,dite_eq_right (not_not.mpr e),map_zero,bd_sim,map_sub,h_sim,dite_eq_left he,hd]
    simp [map_sum,h_sim,hz]
  · rw [h_sim,dite_eq_left e,bd_sim,drop_cone]
    congr 1
    refine Eq.symm ((congrArg (h n m) (P202.SingularChains.boundary_single ℤ ℤ _ m (sim f) 1)).trans ?_)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : ((skip i).trans f) 0 ≠ 0 :=
      ne_of_gt ((Fin.pos_of_ne_zero e).trans_le (f.monotone (Fin.zero_le _)))
    have hd : cone ((skip i).trans f) hi = (skip i.succ).trans (cone f e) := by
      ext j : 1
      cases j using Fin.cases <;> simp
    rw [map_zsmul,face_sim]
    change _ • h n m (gen _) = _
    rw [h_sim,dite_eq_left hi,hd]

/-- Prefer the specified face cone whenever it fills the required boundary. -/
def fill (n m : ℕ) (z : Chains ℤ (Model.{w} n) m) (s : Simplex (Model.{w} n) m) : Chains ℤ (Model.{w} n) (m+1) :=
  by
    classical
    exact if bd _ m (h n m (gen s)) = z then h n m (gen s)
      else if e : ∃ y, bd _ m y = z then e.choose else 0

lemma fills {z : Chains ℤ (Model.{w} n) m} (s : Simplex (Model.{w} n) m)
    (he : ∃ y, bd _ m y = z) : bd _ m (fill n m z s) = z := by
  unfold fill
  split_ifs with h1
  · exact h1
  · exact he.choose_spec

lemma adapted (n : ℕ) : ∃ C : Cone (Model.{w} n), C.base = sim (apex n) ∧
    ∀ m (f : Emb m n), C.c m (gen (sim f)) = h n m (gen (sim f)) := by
  let X := Model.{w} n
  let : ContractibleSpace X := P202.CupProduct.DiagonalModels.model_contractible n
  let b : Simplex X 0 := sim (apex n)
  let c : ∀ m, Chains ℤ X m →ₗ[ℤ] Chains ℤ X (m+1) :=
    Nat.rec (extend fun s => fill n 0 (gen s - gen b) s) fun m u =>
      extend fun s => fill n (m+1) (gen s - u (bd X m (gen s))) s
  have c0 (s : Simplex X 0) : c 0 (gen s) = fill n 0 (gen s - gen b) s := extend_single _ _
  have cs (m) (s : Simplex X (m+1)) :
      c (m+1) (gen s) = fill n (m+1) (gen s - c m (bd X m (gen s))) s := extend_single _ _
  have hz (s : Simplex X 0) : bd X 0 (c 0 (gen s)) = gen s - gen b := by
    obtain ⟨_,u,hu⟩ := cone_base X
    rw [c0]
    apply fills
    exact ⟨u (gen s) - u (gen b), by rw [map_sub,hu,hu]; abel⟩
  have hs (m : ℕ) (z : Chains ℤ X (m+1)) :
      bd X (m+1) (c (m+1) z) = z - c m (bd X m z) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      suffices e : (bd X (m+1)).comp (c (m+1)) = LinearMap.id - (c m).comp (bd X m) from
        DFunLike.congr_fun e z
      apply on_basis
      intro s
      change bd X _ (c _ (gen s)) = gen s - c _ (bd X _ (gen s))
      rw [cs]
      apply fills
      apply positive_fill X
      rw [map_sub]
      cases m with
      | zero =>
        have e : bd X 0 (gen s) = gen (face 0 s) - gen (face 1 s) :=
          (P202.SingularChains.boundary_single ℤ ℤ X 0 s 1).trans (by simp [gen,Fin.sum_univ_two,sub_eq_add_neg])
        rw [e,map_sub,map_sub,hz,hz]
        abel
      | succ m =>
        have e : bd X m (bd X (m+1) (gen s)) = 0 :=
          DFunLike.congr_fun (P202.SingularChains.boundary_squared ℤ ℤ X m) (gen s)
        rw [ih m (by omega),e,map_zero,sub_zero,sub_self]
  refine ⟨⟨b,c,hz,hs⟩,rfl,?_⟩
  change ∀ m (f : Emb m n), c m (gen (sim f)) = _
  intro m
  induction m with
  | zero =>
    intro f
    rw [c0,fill,ite_eq_left (h_zero f)]
  | succ m ih =>
    intro f
    have eq : c m (bd X m (gen (sim f))) = h n m (bd X m (gen (sim f))) := by
      rw [bd_sim]
      simp only [map_sub,map_sum,map_zsmul,ih]
    rw [cs,eq,fill,ite_eq_left (h_pos f)]


def Good (a : Cell (Model.{w} n)) := ∃ f : Emb a.1 n, a.2 = sim f
def Faces (l : Word (Model.{w} n)) := ∀ a ∈ l, Good a
def block (n k m : ℕ) : Submodule ℤ (Tensor (Model.{w} n)) :=
  Finsupp.supported ℤ ℤ {l | l.length = k ∧ degree l = m ∧ Faces l}

lemma basis_mem {l : Word (Model.{w} n)} (hk : l.length = k) (hm : degree l = m)
    (hf : Faces l) : pureWord l ∈ block n k m :=
  Finsupp.single_mem_supported ℤ 1 ⟨hk,hm,hf⟩

lemma induction_block {z : Tensor (Model.{w} n)} (hz : z ∈ block n k m)
    {P : Tensor (Model.{w} n) → Prop} (zero : P 0)
    (basis : ∀ l : Word (Model.{w} n), l.length = k → degree l = m → Faces l → P (pureWord l))
    (add : ∀ a b, P a → P b → P (a+b)) (mul : ∀ (r : ℤ) a, P a → P (r • a)) : P z := by
  rw [block,Finsupp.supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,rfl⟩ := hx
    exact basis l hl.1 hl.2.1 hl.2.2
  | zero => exact zero
  | add _ _ _ _ ha hb => exact add _ _ ha hb
  | smul r a _ h => exact mul r a h

lemma block_piece {z : Tensor (Model.{w} n)} (hz : z ∈ block n k m) :
    z ∈ piece _ k m :=
  induction_block hz (zero_mem _) (fun l a b _ => piece_pure l a b)
    (fun _ _ => add_mem) (fun r _ => Submodule.smul_mem _ r)

lemma map_block {z : Tensor (Model.{w} n)} {u v w' : ℕ} (hz : z ∈ block n k m)
    (L : Tensor (Model.{w} n) →ₗ[ℤ] Tensor (Model.{w} u))
    (hb : ∀ l : Word (Model.{w} n), l.length = k → degree l = m → Faces l →
      L (pureWord l) ∈ block u v w') : L z ∈ block u v w' :=
  induction_block hz (P := fun a => L a ∈ block u v w') (by simp) hb
    (fun _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r _ ha => by rw [map_zsmul]; exact Submodule.smul_mem _ r ha)

@[simp] lemma faces_cons (a : Cell (Model.{w} n)) (l : Word (Model.{w} n)) :
    Faces (a :: l) ↔ Good a ∧ Faces l := by simp [Faces]

@[simp] lemma faces_append (l u : Word (Model.{w} n)) :
    Faces (l ++ u) ↔ Faces l ∧ Faces u := by simp [Faces,or_imp,forall_and]

@[simp] lemma good_sim (f : Emb m n) : Good (n:=n) (⟨m,sim.{w} f⟩) := ⟨f,rfl⟩

lemma push_block {z : Tensor (Model.{w} n)} (hz : z ∈ block n k m) :
    cofaces n z ∈ block (n+1) k m := by
  rw [cofaces,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [LinearMap.smul_apply]
  apply Submodule.smul_mem
  apply map_block hz
  intro l hl hd hf
  rw [push_pure]
  refine basis_mem (by simpa) (by simpa) ?_
  intro a ha
  obtain ⟨⟨d,s⟩,hs,rfl⟩ := List.mem_map.mp ha
  obtain ⟨f,he⟩ := hf _ hs
  change s = sim f at he
  rw [he]
  refine ⟨f.trans (skip i),?_⟩
  change ULift.up (SimplexCategory.toTop.map (arr f) ≫ SimplexCategory.toTop.map (arr (skip i))) = _
  rw [← Functor.map_comp]
  rfl

lemma rot_block {z : Tensor (Model.{w} n)} (hz : z ∈ block n k m) :
    t _ z ∈ block n k m := by
  apply map_block hz
  intro l hl hd hf
  cases l with
  | nil =>
    rw [t,pureWord,extend_single,rotateWord]
    exact basis_mem hl hd hf
  | cons a l =>
    rw [t_cons,snoc_pure]
    apply Submodule.smul_mem
    rw [faces_cons] at hf
    exact basis_mem (by simpa) (by simpa [add_comm] using hd)
      (by simp [hf.1,hf.2,show Faces ([] : Word (Model.{w} n)) by simp [Faces]])

def Carried (p r : ℕ) (x : Family.{w}) := ∀ n, x n ∈ block n p (n+r)
variable {x : Family.{w}}
lemma grade (hx : Carried p r x) : homogeneous p r x := fun n => block_piece (hx n)

lemma cyclic (j : ℕ) (hx : Carried p r x) : Carried p r (coeff p j x) := by
  intro n
  simp only [coeff,step]
  split
  · exact sub_mem (rot_block (hx n)) (hx n)
  · rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i hi
    clear hi
    induction i with
    | zero => exact hx n
    | succ i ih => rw [pow_succ',Module.End.mul_apply]; exact rot_block ih


lemma front_block (f : Emb m n) (l : Word (Model.{w} n)) (hl : Faces l) :
    front (m+1) (h n m (gen (sim f))) (pureWord l) ∈
      block n (l.length+1) (m + degree l + 1) := by
  rw [h_sim]
  split
  · rw [front_gen,prepend_pure]
    exact basis_mem rfl (by simp; omega) (by simp [hl])
  · simp

lemma contraction (n : ℕ) : ∃ H : Module.End ℤ (Tensor (Model.{w} n)),
    ∀ k m z, z ∈ block n k m →
      H z ∈ block n k (m+1) ∧ (0 < m → dT _ z = 0 → dT _ (H z) = z) := by
  obtain ⟨C,hb,hs⟩ := adapted.{w} n
  have hw (l : Word (Model.{w} n)) (hl : Faces l) :
      C.homWord l ∈ block n l.length (degree l + 1) := by
    induction l with
    | nil => simp [Cone.homWord]
    | cons a l ih =>
      rw [faces_cons] at hl
      obtain ⟨d,s⟩ := a
      obtain ⟨f,e⟩ := hl.1
      change s = sim f at e
      rw [e]
      cases d with
      | zero =>
        rw [Cone.homWord,hs,hb]
        apply add_mem (front_block f l hl.2)
        simp only [zero_add]
        apply map_block (ih hl.2)
        intro u hu hd hf
        rw [prepend_pure]
        exact basis_mem (by simp [hu]) (by simp [hd]) (by simp [hf])
      | succ d =>
        rw [Cone.homWord,hs]
        exact front_block f l hl.2
  refine ⟨C.hom,fun k m z hz => ⟨?_,?_⟩⟩
  · apply map_block hz
    intro l hl hd hf
    rw [C.hom_pure,← hl,← hd]
    exact hw l hf
  · intro hm hc
    let L := (dT _).comp C.hom + C.hom.comp (dT _)
    suffices L z = z by simpa [L,hc] using this
    refine induction_block hz (P := fun v => L v = v) (map_zero _) ?_
      (fun a b ha hb => by rw [map_add,ha,hb]) (fun a b hb => by rw [map_zsmul,hb])
    intro l _ hd _
    simp only [L,LinearMap.add_apply,LinearMap.comp_apply,C.hom_pure,d_pure]
    exact C.hom_eq _ (hd.symm ▸ hm)

lemma lift_faces (hx : Carried p r x) (hc : diff r x = 0) (hz : x 0 = 0) :
    ∃ y, Carried p (r+1) y ∧ diff (r+1) y = x := by
  choose H hH using contraction.{w}
  let y : Family.{w} := Nat.rec 0 fun n b =>
    H (n+1) (x (n+1) + (-1 : ℤ)^(r+1) • cofaces n b)
  have hY (n : ℕ) : y n ∈ block n p (n+(r+1)) ∧ diff (r+1) y n = x n := by
    induction n with
    | zero => exact ⟨zero_mem _,(map_zero (dT _)).trans hz.symm⟩
    | succ n ih =>
      have he : cofaces n (dT _ (y n)) = cofaces n (x n) := by
        rw [← ih.2]
        cases n with
        | zero => rfl
        | succ n => simp only [diff,map_sub,map_zsmul,cofaces_squared,smul_zero,sub_zero]
      let a := x (n+1) + (-1 : ℤ)^(r+1) • cofaces n (y n)
      have ha : a ∈ block (n+1) p (n+1+r) := by
        apply add_mem (hx _)
        apply Submodule.smul_mem
        rw [show n+1+r = n+(r+1) by omega]
        exact push_block ih.1
      have hda : dT _ a = 0 := by
        dsimp only [a]
        rw [map_add,map_zsmul,d_cofaces,he,pow_succ,mul_neg_one,neg_smul,← sub_eq_add_neg]
        exact congrFun hc (n+1)
      have h := hH _ _ _ a ha
      exact ⟨h.1,sub_eq_iff_eq_add.mpr (h.2 (by omega) hda)⟩
  exact ⟨y,fun n => (hY n).1,funext fun n => (hY n).2⟩

lemma interval_sim (f : Emb m n) (a d : ℕ) (hd : a+d ≤ m) :
    ∃ g : Emb d n, interval (sim.{w} f) a d hd = sim g := by
  let u : Emb d m := OrderEmbedding.ofStrictMono (fun j => ⟨a+j.val,by omega⟩)
    (fun i j hij => Nat.add_lt_add_left hij a)
  refine ⟨u.trans f,?_⟩
  change ULift.up (SimplexCategory.toTop.map (arr u) ≫ SimplexCategory.toTop.map (arr f)) = _
  rw [← Functor.map_comp]
  rfl

lemma aw_faces (k : ℕ) (f : Emb m n) :
    awIter _ k m (gen (sim.{w} f)) ∈ block n (k+1) m := by
  induction k generalizing m with
  | zero =>
    rw [awIter,gen,extend_single]
    exact basis_mem rfl (by simp) (by simp [show Faces ([] : Word (Model.{w} n)) by simp [Faces]])
  | succ k ih =>
    rw [awIter,LinearMap.sum_apply,gen]
    apply Submodule.sum_mem
    intro i _
    rw [RelativeLaws.cup_single,LinearMap.id_apply]
    obtain ⟨u,hu⟩ := interval_sim.{w} f 0 i.val.1 (by have := i.property; omega)
    obtain ⟨v,hv⟩ := interval_sim.{w} f i.val.1 i.val.2 (by have := i.property; omega)
    rw [hu,hv]
    change snoc ⟨_,sim v⟩ (awIter _ k _ (gen (sim u))) ∈ _
    apply map_block (ih u)
    intro l hl hd hf
    rw [snoc_pure]
    exact basis_mem (by simp [hl]) (by simp [hd,i.property])
      (by simp [hf,show Faces ([] : Word (Model.{w} n)) by simp [Faces]])


def unitCell (n : ℕ) : Cell (Model.{w} n) := ⟨n,ULift.up (𝟙 _)⟩

lemma sim_id (n : ℕ) :
    sim.{w} (m:=n) (n:=n) (OrderEmbedding.ofStrictMono id strictMono_id) = ULift.up (𝟙 _) := by
  change ULift.up (SimplexCategory.toTop.map (𝟙 ⦋n⦌)) = _
  rw [SimplexCategory.toTop.map_id]
  rfl

lemma word_bound {l : Word (Model.{w} n)} (hl : Faces l) :
    degree l ≤ n * l.length ∧ (degree l = n * l.length →
      l = List.replicate l.length (unitCell n)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [faces_cons] at hl
    obtain ⟨hb,he⟩ := ih hl.2
    obtain ⟨d,s⟩ := a
    obtain ⟨f,hf⟩ := hl.1
    change Emb d n at f
    change s = sim f at hf
    have hd : d ≤ n := by
      have := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at this
      omega
    simp only [degree_cons,List.length_cons,Nat.mul_succ]
    refine ⟨by omega,fun h => ?_⟩
    have eq : d = n := by omega
    subst d
    have ef : f = OrderEmbedding.ofStrictMono id strictMono_id := by
      ext i : 1
      exact congrFun f.strictMono.eq_id i
    rw [ef,sim_id] at hf
    rw [hf,List.replicate_succ]
    exact congrArg (List.cons (unitCell n)) (he (by omega))

lemma vanish (hx : Carried p r x) (hr : n*(p-1) < r) (hp : 0 < p) : x n = 0 := by
  have he : n * p = n * (p-1) + n := by rw [← Nat.mul_succ,show (p-1).succ = p by omega]
  refine induction_block (hx n) (P := fun z => z = 0) rfl ?_
    (fun _ _ a b => by rw [a,b,add_zero]) (fun _ _ a => by rw [a,smul_zero])
  intro l hl hd hf
  have := (word_bound hf).1
  rw [hl,hd] at this
  omega

lemma top_word (hx : Carried p (n*(p-1)) x) (hp : 0 < p) :
    ∃ z : ℤ, x n = z • pureWord (List.replicate p (unitCell n)) := by
  refine induction_block (hx n)
    (P := fun a => ∃ z : ℤ, a = z • pureWord (List.replicate p (unitCell n)))
    ⟨0,by simp⟩ ?_ ?_ ?_
  · intro l hl hd hf
    have e := (word_bound hf).2 (by rw [hd,hl,add_comm,← Nat.mul_succ,show (p-1).succ = p by omega])
    rw [hl] at e
    exact ⟨1,by rw [one_smul,e]⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,(add_smul _ _ _).symm⟩
  · rintro c _ ⟨a,rfl⟩
    exact ⟨c*a,(mul_smul _ _ _).symm⟩

def Stage (p r : ℕ) := {a : Family.{w} // Carried p r a ∧
    diff r (coeff p r a) = 0 ∧ coeff p r a 0 = 0}

lemma next_stage (hp : 0 < p) (r : ℕ) (a : Stage.{w} p r) :
    ∃ b : Stage.{w} p (r+1), diff (r+1) b.val = coeff p r a.val := by
  obtain ⟨b,hb,e⟩ := lift_faces (cyclic r a.property.1) a.property.2.1 a.property.2.2
  refine ⟨⟨b,hb,?_,?_⟩,e⟩
  · rw [diff_coeff,e,coeff_sq _ (grade a.property.1)]
  · exact vanish (cyclic _ hb) (by simp) hp

lemma carried_diagonal (hp : p.Prime) (hc : diff 0 (start.{w} p) = 0) :
    ∃ B : Diagonal.{w} p, ∀ r, Carried p r (B.D r) := by
  have hs : Carried p 0 (start.{w} p) := by
    intro n
    have h := aw_faces.{w} (p-1) (n:=n) (m:=n) (OrderEmbedding.ofStrictMono id strictMono_id)
    rw [sim_id,Nat.sub_add_cancel hp.pos] at h
    exact h
  let a : Stage.{w} p 0 := ⟨start p,hs,by rw [diff_coeff,hc,coeff_zero],
    sub_eq_zero.mpr (start_fixed p)⟩
  let s : ∀ r, Stage.{w} p r := Nat.rec a fun i b => (next_stage hp.pos i b).choose
  exact ⟨⟨fun r => (s r).val,fun r => grade (s r).property.1,rfl,hc,
    fun r => (next_stage hp.pos r (s r)).choose_spec⟩,fun r => (s r).property.1⟩

lemma scalar_eval (hp : p.Prime) (z : ℤ)
    (hz : x n = z • pureWord (List.replicate p (unitCell n)))
    {X : TopCat.{w}} (a : Co X n (ZMod p)) :
    (evaluate a).comp (realize x X n) = (z : ZMod p) • a := by
  let : Fact p.Prime := ⟨hp⟩
  apply on_basis
  intro s
  have ht : transport s.down (unitCell n) = (⟨n,s⟩ : Cell X) := by
    change (⟨n,ULift.up (𝟙 _ ≫ s.down)⟩ : Cell X) = _
    rw [Category.id_comp]
    rfl
  rw [LinearMap.comp_apply,realize,extend_single,value,hz,map_zsmul,push_pure,
    List.map_replicate,ht,map_zsmul,evaluate,pureWord,extend_single,List.map_replicate,
    List.prod_replicate,ZMod.pow_card]
  simp [evalCell,zsmul_eq_mul]

lemma coefficients (hp : p.Prime) (B : Diagonal.{w} p) (hb : ∀ r, Carried p r (B.D r)) :
    ∃ c : ℕ → ZMod p, c 0 = 1 ∧ ∀ n {X : TopCat.{w}} (a : Co X n (ZMod p)),
      (evaluate a).comp (realize (B.D (n*(p-1))) X n) = c n • a := by
  have hw (n : ℕ) : ∃ z : ℤ, (n = 0 → z = 1) ∧
      B.D (n*(p-1)) n = z • pureWord (List.replicate p (unitCell n)) := by
    cases n with
    | zero =>
      refine ⟨1,fun _ => rfl,?_⟩
      rw [zero_mul,B.initial,one_smul]
      let s : Simplex (Model.{w} 0) 0 := ULift.up (𝟙 _)
      change awIter _ (p-1) 0 (gen s) = _
      rw [aw_zero,Nat.sub_add_cancel hp.pos]
      rfl
    | succ n =>
      obtain ⟨z,hz⟩ := top_word (hb ((n+1)*(p-1))) hp.pos
      exact ⟨z,by simp,hz⟩
  choose z hz he using hw
  exact ⟨fun n => (z n : ZMod p),by simp [hz 0 rfl],fun n _ a => scalar_eval hp _ (he n) a⟩

theorem existence : OddFaceSpec.existence.{w} := by
  intro p hp _
  obtain ⟨B,hB⟩ := carried_diagonal.{w} hp (start_chain OrdinaryProducts.cupLeibniz p)
  exact ⟨B,fun n r hr => vanish (hB r) hr hp.pos,coefficients hp B hB⟩

end IndexGeometry.TOP05.OddFace
