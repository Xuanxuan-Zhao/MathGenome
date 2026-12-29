import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.StrongCone
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FormCalculus
import Mathlib.Tactic.Module

noncomputable section
open Finset
open scoped ComplexConjugate
namespace FourVolumes.AN05.StrongCone
open FormCalculus
variable {n m : ℕ}
abbrev Form (n : ℕ) := CoordForm n ℂ
def w : Form n →ₗ[ℂ] Form n →ₗ[ℂ] Form n := wedgeBilin (LinearMap.mul ℂ ℂ) n

lemma basisW (I J K L : Finset (Fin n)) (h : Disjoint I K) (g : Disjoint J L) :
    w (basisForm I J) (basisForm K L) =
    shuffle I J K L • basisForm (I ∪ K) (J ∪ L) := by
  funext S T
  change formWedge _ _ S T = _
  unfold formWedge wedgeWith
  by_cases e : S = I ∪ K ∧ T = J ∪ L
  · obtain ⟨rfl,rfl⟩ := e
    rw [sum_eq_single_of_mem I (mem_powerset.mpr subset_union_left),
      sum_eq_single_of_mem J (mem_powerset.mpr subset_union_left)]
    · simp [basisForm, union_sdiff_cancel_left h, union_sdiff_cancel_left g, shuffle]
    · intros; simp_all [basisForm]
    · intros; simp_all [basisForm]
  · simp only [Pi.smul_apply, basisForm, ite_eq_right e, smul_zero]
    apply sum_eq_zero
    intro A ha
    apply sum_eq_zero
    intro B hb
    by_cases d : A = I ∧ B = J
    · obtain ⟨rfl,rfl⟩ := d
      have ne : ¬ (S \ A = K ∧ T \ B = L) := by
        rintro ⟨rfl,rfl⟩
        exact e ⟨(union_sdiff_of_subset (mem_powerset.mp ha)).symm,
          (union_sdiff_of_subset (mem_powerset.mp hb)).symm⟩
      simp [ne]
    · simp [d]

lemma cross (i j : Fin n) : w (dz i) (dzBar j) = basisForm {i} {j} := by
  simpa [dz,dzBar,shuffle, formInversions] using
    basisW ({i} : Finset (Fin n)) ∅ ∅ {j} (by simp) (by simp)

abbrev Letter (n : ℕ) := Fin n × Fin n × Fin 4
def phase : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]
def vec (i j : Fin n) (z : ℂ) : Cn n :=
  fun k => (if i = k then 1 else 0) + (if j = k then z else 0)
def letter (x : Letter n) := vec x.1 x.2.1 (phase x.2.2)
def B (i j : Fin n) := Complex.I • basisForm {i} {j}

lemma expand (i j : Fin n) (z : ℂ) :
    positivePair (vec i j z) =
    B i i + conj z • B i j + z • B j i + (z * conj z) • B j j := by
  have l : ∑ k, vec i j z k • dz k = dz i + z • dz j := by
    simp [vec,add_smul,sum_add_distrib,ite_smul]
  have r : ∑ k, conj (vec i j z k) • dzBar k = dzBar i + conj z • dzBar j := by
    simp [vec,add_smul,sum_add_distrib,ite_smul,apply_ite (conj : ℂ → ℂ)]
  unfold positivePair
  rw [l,r]
  change Complex.I • w _ _ = _
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,cross,B]
  module

lemma block (i j : Fin n) :
    ∑ k, positivePair (letter (i,j,k)) = (4 : ℂ) • (B i i + B j j) := by
  simp [Fin.sum_univ_succ,letter,phase,expand,Complex.I_mul_I]
  module

lemma polar (i j : Fin n) :
    positivePair (letter (i,j,0)) - positivePair (letter (i,j,1)) +
      Complex.I • (positivePair (letter (i,j,2)) - positivePair (letter (i,j,3))) =
    (4 : ℂ) • B i j := by
  simp [letter,phase,expand,Complex.I_mul_I,smul_sub,smul_add,smul_smul]
  module

lemma total (n : ℕ) :
    ∑ x : Letter n, positivePair (letter x) = (8 * n : ℂ) • beta n := by
  have hb : beta n = ∑ i : Fin n, B i i := by
    apply sum_congr rfl
    intro i _
    change Complex.I • w (dz i) (dzBar i) = _
    rw [cross]; rfl
  rw [hb]
  simp only [Letter,Fintype.sum_prod_type,block,← smul_sum,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin]
  module

lemma barB (i j : Fin n) : barForm (B i j) = B j i := by
  funext S T
  by_cases e : T = {i} ∧ S = {j}
  · obtain ⟨rfl,rfl⟩ := e
    simp [barForm,B,basisForm]
  · simp [barForm,B,basisForm,e, show ¬(S = {j} ∧ T = {i}) from fun h => e h.symm]

lemma bar_add (u v : Form n) : barForm (u + v) = barForm u + barForm v := by
  funext S T
  simp [barForm,mul_add]
lemma bar_smul (c : ℂ) (u : Form n) : barForm (c • u) = conj c • barForm u := by
  funext S T
  simp [barForm,mul_left_comm]
lemma realLetter (x : Letter n) :
    barForm (positivePair (letter x)) = positivePair (letter x) := by
  simp only [letter,expand,bar_add,bar_smul,barB,map_mul,starRingEnd_self_apply]
  rw [mul_comm]; abel

abbrev Word (n m : ℕ) := Fin m → Letter n
def prodForm (a : Word n m) := elementaryProduct (letter ∘ a)
def space (n m : ℕ) := Submodule.span ℂ (Set.range (prodForm (n := n) (m := m)))

lemma prodCons (x : Letter n) (a : Word n m) :
    prodForm (m := m+1) (Fin.cons x a) = w (positivePair (letter x)) (prodForm a) := by
  simp [prodForm,elementaryProduct,wedgeProduct,List.ofFn_succ]
  rfl

lemma realProd (a : Word n m) : barForm (prodForm a) = prodForm a := by
  induction m with
  | zero =>
    have e : prodForm a = unitForm n := by simp [prodForm,elementaryProduct,wedgeProduct]
    rw [e]
    funext S T
    by_cases h : S = ∅ ∧ T = ∅
    · obtain ⟨rfl,rfl⟩ := h
      simp [unitForm,basisForm,barForm]
    · simp [unitForm,basisForm,barForm,h,show ¬(T = ∅ ∧ S = ∅) from fun g => h g.symm]
  | succ m ih =>
    induction a using Fin.consCases with
    | cons x a =>
      rw [prodCons]
      change barForm (formWedge _ _) = _
      rw [bar_wedge,realLetter,ih]; rfl

lemma prodSum (n m : ℕ) :
    ∑ a : Word n m, prodForm a = (8 * n : ℂ)^m • wedgePower (beta n) m := by
  induction m with
  | zero => simp [Word,prodForm,elementaryProduct,wedgePower,wedgeProduct]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m+1) => Letter n), Fintype.sum_prod_type]
    change ∑ x : Letter n, ∑ y : Word n m, prodForm (m := m+1) (Fin.cons x y) = _
    simp only [prodCons,← map_sum,ih]
    rw [← LinearMap.sum_apply, ← map_sum,total, map_smul,map_smul,LinearMap.smul_apply,
      smul_smul,pow_succ]
    simp [wedgePower,wedgeProduct,List.ofFn_succ]
    rfl

lemma letterMem (x : Letter n) {f : Form n} (hf : f ∈ space n m) :
    w (positivePair (letter x)) f ∈ space n (m+1) := by
  suffices space n m ≤ (space n (m+1)).comap (w (positivePair (letter x))) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  apply Submodule.mem_comap.mpr
  exact Submodule.subset_span ⟨Fin.cons x a,prodCons x a⟩

lemma cancelMem (S : Submodule ℂ (Form n)) {c : ℂ} (hc : c ≠ 0) {f : Form n}
    (h : c • f ∈ S) : f ∈ S := by
  simpa [smul_smul,hc] using S.smul_mem c⁻¹ h

lemma crossMem (i j : Fin n) {f : Form n} (hf : f ∈ space n m) :
    w (basisForm {i} {j}) f ∈ space n (m+1) := by
  apply cancelMem _ Complex.I_ne_zero
  apply cancelMem _ (show (4 : ℂ) ≠ 0 by norm_num)
  have h := congrArg (fun u => w u f) (polar i j)
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,B] at h
  rw [← h]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (letterMem _ hf) (letterMem _ hf))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (letterMem _ hf) (letterMem _ hf)))

lemma basisMem (I J : Finset (Fin n)) (hi : I.card = m) (hj : J.card = m) :
    basisForm I J ∈ space n m := by
  induction m generalizing I J with
  | zero =>
    rw [card_eq_zero.mp hi,card_eq_zero.mp hj]
    apply Submodule.subset_span
    exact ⟨Fin.elim0, by simp [prodForm,elementaryProduct,wedgeProduct,unitForm]⟩
  | succ m ih =>
    obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < I.card by omega)
    obtain ⟨j,hj'⟩ := card_pos.mp (show 0 < J.card by omega)
    have h := crossMem i j (ih (I.erase i) (J.erase j)
      (by rw [card_erase_of_mem hi',hi]; rfl) (by rw [card_erase_of_mem hj',hj]; rfl))
    rw [basisW _ _ _ _ (by simp) (by simp),singleton_union,singleton_union,
      insert_erase hi',insert_erase hj'] at h
    exact cancelMem _ (by unfold shuffle; simp) h

lemma complexMem (f : Form n) (hf : HasBidegree m m f) : f ∈ space n m := by
  rw [decomposition f]
  apply Submodule.sum_mem
  intro I _
  apply Submodule.sum_mem
  intro J _
  by_cases h : f I J = 0
  · simp [h]
  exact Submodule.smul_mem _ _ (basisMem _ _ (hf I J h).1 (hf I J h).2)

def realSpace (n m : ℕ) := Submodule.span ℝ (Set.range (prodForm (n := n) (m := m)))

lemma symMem {f : Form n} (h : f ∈ space n m) :
    ∀ c : ℂ, c • f + barForm (c • f) ∈ realSpace n m := by
  unfold space at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    intro c
    rw [bar_smul,realProd,← add_smul]
    have e : c + conj c = ((2*c.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    rw [e,Complex.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  | zero =>
    intro c
    have e : barForm (0 : Form n) = 0 := by funext I J; simp [barForm]
    simp [e]
  | add x y _ _ hx hy =>
    intro c
    rw [smul_add,bar_add,add_add_add_comm]
    exact Submodule.add_mem _ (hx c) (hy c)
  | smul a x _ hx =>
    intro c
    rw [smul_smul]
    exact hx _

lemma realMem (f : Form n) (hf : HasBidegree m m f) (hr : barForm f = f) :
    f ∈ realSpace n m := by
  have h := symMem (complexMem f hf) 1
  rw [one_smul,hr,← two_smul ℝ] at h
  simpa [smul_smul] using (realSpace n m).smul_mem (2:ℝ)⁻¹ h

lemma dominated (a : Word n m) :
    StronglyPositive m ((8 * n : ℂ)^m • wedgePower (beta n) m - prodForm a) := by
  classical
  rw [← prodSum,← sum_erase_eq_sub (mem_univ a)]
  let s := univ.erase a
  let e := (Fintype.equivFin s).symm
  refine ⟨_, fun _ => 1, fun k => letter ∘ (e k).val, fun _ => zero_le_one, ?_⟩
  simp only [Complex.ofReal_one,one_smul]
  exact (sum_attach s prodForm).symm.trans
    (e.sum_comp (fun b : s => prodForm b.val)).symm

theorem exists_spanningFamily : spanningFamily := by
  intro n m hn _
  let e := (Fintype.equivFin (Word n m)).symm
  refine ⟨_, fun k => letter ∘ e k, (8 * n : ℝ)^m, ?_, ?_, ?_⟩
  · exact pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn)) _
  · intro k
    push_cast
    exact dominated (e k)
  · have h : (Set.range fun k => elementaryProduct (letter ∘ e k)) =
        Set.range (prodForm (n := n) (m := m)) := by
      ext y
      constructor
      · rintro ⟨k,rfl⟩
        exact ⟨e k,rfl⟩
      · rintro ⟨a,rfl⟩
        obtain ⟨k,rfl⟩ := e.surjective a
        exact ⟨k,rfl⟩
    rw [h]
    exact ⟨complexMem,realMem⟩

end FourVolumes.AN05.StrongCone
