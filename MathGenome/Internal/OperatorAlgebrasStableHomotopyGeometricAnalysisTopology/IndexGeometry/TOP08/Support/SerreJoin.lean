import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SerreJoin
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains

noncomputable section
open Classical Convexity
open P202Specs.SingularChains (face simplexEquiv boundary)
namespace IndexGeometry.TOP08.SerreJoin
open DualCells
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
abbrev Model.Simplex := @SerreJoin.Simplex
abbrev Model.σ := @SerreJoin.Simplex.σ
abbrev Model.hFace := @SerreJoin.Simplex.hFace
abbrev Model.vFace := @SerreJoin.Simplex.vFace
abbrev Model.extra := @SerreJoin.Simplex.extra
abbrev Model.seed := @SerreJoin.Simplex.seed
abbrev Model.left := @SerreJoin.left
abbrev Model.right := @SerreJoin.right
abbrev Model.J := @SerreJoin.J
abbrev Model.gen := @SerreJoin.gen
abbrev Model.h := @SerreJoin.h
abbrev Model.v := @SerreJoin.v
abbrev Model.ε := @SerreJoin.ε
open Simplex
variable {R : C(P,Y)} {B : Set P} {i j : ℕ}
@[ext] lemma Simplex.ext {s t : Simplex R i j} (ht : s.τ = t.τ) (he : s.θ = t.θ) : s = t := by
  cases s; cases t; congr

lemma pull_face (s : S P (j+1)) (a : Fin (j+2)) :
    face a s = pull a.succAbove s := by
  apply (simplexEquiv (TopCat.of P) j).injective
  ext x
  change eval _ x = eval _ x
  rw [eval_pull]
  rfl

private def skipN (a x : ℕ) := if x < a then x else x+1
private lemma doubleSkip (a b x : ℕ) (h : b ≤ a) :
    skipN b (skipN a x) = skipN (a+1) (skipN b x) := by
  unfold skipN
  split_ifs <;> omega

private lemma valAbove {n : ℕ} (a : Fin (n+1)) (x : Fin n) :
    (a.succAbove x).val = skipN a.val x.val := by
  simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc,skipN]
  split <;> rfl

local macro "vertex_eq" : tactic => `(tactic|
  (funext x; apply Fin.ext
   simp only [Function.comp_apply,delH,delV,skipVertex,dup,left,right,start,
     Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Fin.val_last]
   split_ifs <;> (try simp only [Fin.val_castSucc,Fin.val_succ] at *) <;> omega))

lemma pull_square {l m n : ℕ} (s : S Y n)
    (f f' : Fin (m+1) → Fin (n+1)) (g g' : Fin (l+1) → Fin (m+1))
    (e : ∀ x, (f (g x)).val = (f' (g' x)).val) :
    pull g (pull f s) = pull g' (pull f' s) := by
  have h : f ∘ g = f' ∘ g' := funext fun x => Fin.ext (e x)
  rw [pull_pull,pull_pull,h]

variable (R)
lemma tauH (s : Simplex R (i+1) j) (a : Fin (i+2)) : (hFace a s).τ = s.τ := rfl
lemma thetaH (s : Simplex R (i+1) j) (a : Fin (i+2)) :
    (hFace a s).θ = pull (delH j a) s.θ := rfl

theorem h_h (s : Simplex R (i+2) j) (a b : Fin (i+2)) (hab : b ≤ a) :
    hFace a (hFace b.castSucc s) = hFace b (hFace a.succ s) := by
  apply Simplex.ext
  · exact ((tauH R _ a).trans (tauH R s b.castSucc)).trans
      ((tauH R _ b).trans (tauH R s a.succ)).symm
  rw [thetaH,thetaH,thetaH,thetaH]
  exact pull_square s.θ (delH j b.castSucc) (delH j a.succ) (delH j a) (delH j b) (fun x => by
    exact doubleSkip a.val b.val x.val hab)

theorem v_v (s : Simplex R i (j+2)) (a b : Fin (j+2)) (hab : b ≤ a) :
    vFace a (vFace b.castSucc s) = vFace b (vFace a.succ s) := by
  apply Simplex.ext
  · simp only [vFace,pull_face,pull_pull]
    apply congrArg (fun f => pull f s.τ)
    funext x; apply Fin.ext
    simp only [Function.comp_apply,valAbove,Fin.val_castSucc,Fin.val_succ]
    exact doubleSkip a.val b.val x.val hab
  · simp only [vFace,pull_pull]
    apply congrArg (fun f => pull f s.θ)
    funext x; apply Fin.ext
    simp only [Function.comp_apply,delV,skipVertex,Fin.val_castSucc,Fin.val_succ,← Nat.add_assoc]
    exact doubleSkip (i+1+a.val) (i+1+b.val) x.val (by omega)

theorem h_v (s : Simplex R (i+1) (j+1)) (a : Fin (i+2)) (b : Fin (j+2)) :
    hFace a (vFace b s) = vFace b (hFace a s) := by
  refine Simplex.ext rfl ?_
  simp only [hFace,vFace,pull_pull]
  apply congrArg (fun f => pull f s.θ)
  funext x; apply Fin.ext
  have e : i+1+1+b.val = i+1+b.val+1 := by omega
  simp only [Function.comp_apply,delH,delV,skipVertex,e]
  exact (doubleSkip (i+1+b.val) a.val x.val (by omega)).symm

theorem σ_h (s : Simplex R (i+1) j) (a : Fin (i+2)) :
    (hFace a s).σ = face a s.σ := by
  simp only [σ,hFace,pull_face,pull_pull]
  apply congrArg (fun f => pull f s.θ)
  vertex_eq

theorem σ_v (s : Simplex R i (j+1)) (a : Fin (j+2)) :
    (vFace a s).σ = s.σ := by
  simp only [σ,vFace,pull_pull]
  apply congrArg (fun f => pull f s.θ)
  vertex_eq

variable (B)
lemma extend_single {A G : Type} [AddCommGroup G] (f : A → G) (a : A) (m : ℤ) :
    extend f (Finsupp.single a m) = m • f a := by
  rw [extend,Finsupp.liftAddHom_apply_single]; rfl

theorem gen_zero (s : Simplex R i j) (ht : inside B s.τ) : gen B s = 0 := by
  simp [gen,ht]

lemma gen_kept (s : Kept R B i j) : gen B s.val = Finsupp.single s 1 := by
  simp [gen,s.property]

theorem expansion (x : J R B i j) : x = ∑ s ∈ x.support, x s • gen B s.val := by
  simp only [gen_kept,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact (Finsupp.sum_single x).symm

theorem h_gen (s : Simplex R (i+1) j) : h R B i j (gen B s) =
    ∑ a : Fin (i+2), (-1 : ℤ)^a.val • gen B (hFace a s) := by
  by_cases ht : inside B s.τ
  · simp [gen,hFace,ht]
  simp [gen,h,ht,extend_single]

theorem v_gen (s : Simplex R i (j+1)) : v R B i j (gen B s) =
    (-1 : ℤ)^i • ∑ a : Fin (j+2), (-1 : ℤ)^a.val • gen B (vFace a s) := by
  by_cases ht : inside B s.τ
  · have H (a : Fin (j+2)) : inside B (vFace a s).τ := fun x =>
      ht (P202Specs.SingularChains.faceInclusion a x)
    simp [gen_zero R B s ht,gen_zero R B _ (H _)]
  rw [gen,dite_eq_right ht,v,extend_single,one_smul]

theorem ε_gen (s : Simplex R 0 j) : ε R B j (gen B s) =
    if inside B s.τ then 0 else Finsupp.single s.τ 1 := by
  by_cases ht : inside B s.τ <;> simp [gen,ht,ε,extend_single]

/-- Pair the terms on opposite sides of the diagonal as in Mathlib's
alternatingFaceMapComplex.d_squared. -/
lemma cancel {G : Type} [AddCommGroup G] {n : ℕ} (f : Fin (n+1) → Fin (n+2) → G)
    (hf : ∀ a b : Fin (n+1), b ≤ a → f a b.castSucc = f b a.succ) :
    (∑ b : Fin (n+2), (-1 : ℤ)^b.val • ∑ a : Fin (n+1), (-1 : ℤ)^a.val • f a b) = 0 := by
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm,← Finset.sum_product',Finset.univ_product_univ]
  let T := Fin (n+1) × Fin (n+2)
  let U : Finset T := {p | p.2.val ≤ p.1.val}
  rw [← Finset.sum_add_sum_compl U,← eq_neg_iff_add_eq_zero,← Finset.sum_neg_distrib]
  let φ : ∀ p : T, p ∈ U → T := fun p hp =>
    (⟨p.2.val,lt_of_le_of_lt (Finset.mem_filter.mp hp).2 p.1.isLt⟩,p.1.succ)
  apply Finset.sum_bij φ
  · intro p hp
    simpa [U,φ] using hp
  · rintro ⟨a,b⟩ h ⟨c,d⟩ k e
    refine Prod.ext (Fin.succ_injective _ (congrArg Prod.snd e)) ?_
    exact Fin.ext (congrArg (fun p : T => p.1.val) e)
  · rintro ⟨a,b⟩ h
    simp [U] at h
    refine ⟨(⟨b.val-1,by omega⟩,a.castSucc),by simp [U]; omega,?_⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext; simp only [φ,Fin.val_succ]; omega
  · rintro ⟨a,b⟩ h
    have le : b.val ≤ a.val := (Finset.mem_filter.mp h).2
    let c : Fin (n+1) := ⟨b.val,by omega⟩
    change ((-1 : ℤ)^b.val * (-1)^a.val) • f a c.castSucc =
      - (((-1 : ℤ)^(a.val+1) * (-1)^b.val) • f c a.succ)
    rw [hf a c le,pow_succ,mul_neg_one,neg_mul,neg_smul,neg_neg,mul_comm]

theorem hh (i j : ℕ) (x : J R B (i+2) j) :
    h R B i j (h R B (i+1) j x) = 0 := by
  rw [expansion R B x,map_sum,map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_zsmul,map_zsmul]
  simp only [h_gen,map_sum,map_zsmul]
  rw [cancel (fun a b => gen B (hFace a (hFace b s.val)))
    (fun a b hab => congrArg (gen B) (h_h R s.val a b hab)),smul_zero]

theorem vv (i j : ℕ) (x : J R B i (j+2)) :
    v R B i j (v R B i (j+1) x) = 0 := by
  rw [expansion R B x,map_sum,map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_zsmul,map_zsmul]
  simp only [v_gen,map_sum,map_zsmul]
  have scale (f : Fin (j+2) → J R B i j) :
      (-1 : ℤ)^i • (∑ a, (-1 : ℤ)^a.val • f a) =
        ∑ a, (-1 : ℤ)^a.val • ((-1 : ℤ)^i • f a) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  simp_rw [scale]
  rw [cancel (fun a b => (-1 : ℤ)^i • gen B (vFace a (vFace b s.val)))
    (fun a b hab => by rw [v_v R s.val a b hab]),smul_zero,smul_zero]

theorem hv (i j : ℕ) (x : J R B (i+1) (j+1)) :
    h R B i j (v R B (i+1) j x) + v R B i j (h R B i (j+1) x) = 0 := by
  rw [expansion R B x,map_sum,map_sum,map_sum,map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [map_zsmul,← smul_add]
  suffices h R B i j (v R B (i+1) j (gen B s.val)) +
      v R B i j (h R B i (j+1) (gen B s.val)) = 0 by rw [this,smul_zero]
  simp only [v_gen,h_gen,map_sum,map_zsmul,Finset.smul_sum,smul_smul,h_v]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← add_smul, pow_succ]
  convert zero_smul ℤ _ using 2
  ring

lemma h_extra_last (s : Simplex R i j) : hFace (Fin.last (i+1)) s.extra = s := by
  refine Simplex.ext rfl ?_
  simp only [hFace,extra,pull_pull]
  have e : dup i j ∘ delH j (Fin.last (i+1)) = id := by
    funext x; apply Fin.ext
    simp only [Function.comp_apply,dup,delH,skipVertex,Fin.val_last,id]
    split_ifs <;> omega
  rw [e]
  apply (simplexEquiv (TopCat.of Y) _).injective
  ext x
  change eval _ x = eval _ x
  rw [eval_pull,StdSimplex.map_id]

lemma h_extra (s : Simplex R (i+1) j) (a : Fin (i+2)) :
    hFace a.castSucc s.extra = (hFace a s).extra := by
  refine Simplex.ext rfl ?_
  simp only [hFace,extra,pull_pull]
  apply congrArg (fun f => pull f s.θ)
  vertex_eq

lemma h_extra_first (s : Simplex R 0 j) : hFace 0 s.extra = seed R s.τ := by
  refine Simplex.ext rfl ?_
  simp only [hFace,extra,seed,pull_pull]
  have e : dup 0 j ∘ delH j (0 : Fin 2) = right 0 j ∘ start j := by
    funext x; apply Fin.ext
    simp only [Function.comp_apply,dup,delH,skipVertex,Fin.val_zero,right,start]
    split_ifs <;> omega
  rw [e,← pull_pull]
  congr 1
  apply (simplexEquiv (TopCat.of Y) _).injective
  rw [Equiv.apply_symm_apply]
  ext x
  change eval _ x = R (eval _ x)
  rw [eval_pull,s.back]

def raise (i j : ℕ) : J R B i j →+ J R B (i+1) j :=
  extend fun s => gen B s.val.extra

def sectionMap (j : ℕ) : ZChain P j →+ J R B 0 j :=
  extend fun t => gen B (seed R t)

lemma raise_gen (s : Simplex R i j) : raise R B i j (gen B s) = gen B s.extra := by
  by_cases ht : inside B s.τ
  · rw [gen_zero R B s ht,map_zero,gen_zero R B s.extra ht]
  rw [gen,dite_eq_right ht,raise,extend_single,one_smul]

lemma section_zero (x : ZChain P j) (hx : supported B x) : sectionMap R B j x = 0 := by
  rw [← Finsupp.sum_single x,Finsupp.sum,map_sum]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [sectionMap,extend_single,gen_zero R B (seed R t) (hx t ht),smul_zero]

lemma contract₀ (x : J R B 0 j) :
    h R B 0 j (raise R B 0 j x) = sectionMap R B j (ε R B j x) - x := by
  rw [expansion R B x,map_sum,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,← smul_sub,raise_gen,h_gen,
    Fin.sum_univ_two,h_extra_first,show hFace 1 s.val.extra = s.val from h_extra_last R s.val,ε_gen,ite_eq_right s.property,
    sectionMap,extend_single]
  simp [sub_eq_add_neg]

lemma contractS (x : J R B (i+1) j) :
    h R B (i+1) j (raise R B (i+1) j x) =
    raise R B i j (h R B i j x) + (-1 : ℤ)^(i+2) • x := by
  rw [expansion R B x,map_sum,map_sum,map_sum,map_sum,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,smul_comm ((-1 : ℤ)^(i+2)),
    ← smul_add,raise_gen,h_gen,Fin.sum_univ_castSucc,h_extra_last,h_gen,map_sum]
  simp only [Fin.val_last,Fin.val_castSucc,h_extra,map_zsmul,raise_gen]

theorem exact₀ (j : ℕ) (x : J R B 0 j) (hx : supported B (ε R B j x)) :
    ∃ z, h R B 0 j z = x := by
  refine ⟨-raise R B 0 j x,?_⟩
  rw [map_neg,contract₀,section_zero R B _ hx,zero_sub,neg_neg]

theorem exactS (i j : ℕ) (x : J R B (i+1) j) (hx : h R B i j x = 0) :
    ∃ z, h R B (i+1) j z = x := by
  refine ⟨(-1 : ℤ)^(i+2) • raise R B (i+1) j x,?_⟩
  rw [map_zsmul,contractS,hx,map_zero,zero_add,smul_smul,← mul_pow]
  simp

def coeff (t : S P j) : ZChain P j →+ ℤ where
  toFun x := x t
  map_zero' := rfl
  map_add' _ _ := rfl

lemma supported_of_coeff {x y : ZChain P j}
    (he : ∀ t, ¬inside B t → coeff t x = coeff t y) : supported B (x-y) := by
  intro t ht
  by_contra h
  exact (Finsupp.mem_support_iff.mp ht) (sub_eq_zero.mpr (he t h))

lemma coeff_gen (t : S P j) (ht : ¬inside B t) (s : Simplex R 0 j) :
    coeff t (ε R B j (gen B s)) = coeff t (Finsupp.single s.τ 1) := by
  rw [ε_gen]
  split
  · rename_i hs
    have hne : s.τ ≠ t := fun e => ht (e ▸ hs)
    simp [coeff,hne]
  · rfl

theorem onto (j : ℕ) (z : ZChain P j) : ∃ y, supported B (ε R B j y - z) := by
  refine ⟨sectionMap R B j z,supported_of_coeff B ?_⟩
  intro t ht
  rw [← Finsupp.sum_single z,Finsupp.sum,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sectionMap,extend_single,map_zsmul,map_zsmul,coeff_gen R B t ht]
  change z s • (Finsupp.single s (1 : ℤ)) t = (Finsupp.single s (z s)) t
  simp [Finsupp.single_apply]

theorem horizontal (j : ℕ) (y : J R B 1 j) : ε R B j (h R B 0 j y) = 0 := by
  rw [expansion R B y,map_sum,map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp [map_zsmul,h_gen,Fin.sum_univ_two,ε_gen,hFace]

theorem vertical (j : ℕ) (y : J R B 0 (j+1)) :
    supported B (ε R B j (v R B 0 j y) - bd P j (ε R B (j+1) y)) := by
  apply supported_of_coeff
  intro t ht
  rw [expansion R B y]
  simp only [map_sum,map_zsmul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have H : bd P j (Finsupp.single s.val.τ 1) =
      ∑ a : Fin (j+2), (-1 : ℤ)^a.val • Finsupp.single (face a s.val.τ) 1 :=
    P202.SingularChains.boundary_single ℤ ℤ _ _ _ _
  rw [v_gen,pow_zero,one_smul,ε_gen R B s.val,ite_eq_right s.property,H]
  simp only [map_sum,map_zsmul,coeff_gen R B t ht]
  rfl

end IndexGeometry.TOP08.SerreJoin
