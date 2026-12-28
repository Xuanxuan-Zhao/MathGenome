import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PoleFiltration
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FrobeniusBasis

noncomputable section
namespace JointFoundations.FND03.Valued
open Set Submodule
universe u
namespace Chains
variable {k R : Type u} [Field k] [Field R] [Algebra k R]
  [IsAlgClosed k] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

lemma span_powers (k : Type u) [Field k] [IsAlgClosed k] [Algebra k R] (s : Set R) :
    (span k ((fun x : R => x ^ p) '' s) : Set R) =
      (fun x : R => x ^ p) '' (span k s : Set R) := by
  ext x
  constructor
  · intro hx
    change x ∈ span k _ at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z,hz,rfl⟩ := hy
      exact ⟨z,subset_span hz,rfl⟩
    | zero => exact ⟨0,zero_mem _,zero_pow hp.out.ne_zero⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨a+b,add_mem ha hb,add_pow_char ..⟩
    | smul c y _ hy =>
      obtain ⟨a,ha,rfl⟩ := hy
      obtain ⟨d,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
      exact ⟨d • a,smul_mem _ _ ha,by simp [Algebra.smul_def,mul_pow]⟩
  · rintro ⟨y,hy,rfl⟩
    change y ∈ span k s at hy
    change y ^ p ∈ span k _
    induction hy using Submodule.span_induction with
    | mem y hy => exact subset_span (mem_image_of_mem _ hy)
    | zero => rw [zero_pow hp.out.ne_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_pow_char]; exact add_mem hx hy
    | smul c y _ hy =>
      simpa [Algebra.smul_def,mul_pow] using smul_mem _ (c^p) hy

variable {V : ℕ → Submodule k R} {h : R → ℕ}
  (hv : ∀ n x, x ∈ V n ↔ h x ≤ n) (hf : ∀ x, h (x ^ p) = p * h x)
include hv hf in
lemma power_indep {m : ℕ} (hm : 0 < m) {s : Set R}
    (hs : PoleLayer V m s) :
    LinearIndepOn k (V (p*m-1)).mkQ ((fun x : R => x ^ p) '' s) := by
  rw [linearIndepOn_iff_notMem_span]
  rintro _ ⟨x,hx,rfl⟩ he
  apply linearIndepOn_iff_notMem_span.mp hs.2.1 x hx
  have sub : ((fun x : R => x ^ p) '' s) \ {x^p} ⊆
      (fun x : R => x ^ p) '' (s \ {x}) := by
    rintro _ ⟨⟨y,hy,rfl⟩,hne⟩
    exact ⟨y,⟨hy,fun eq => hne (congrArg (fun t : R => t ^ p) (show y = x from eq))⟩,rfl⟩
  rw [← map_span] at he ⊢
  obtain ⟨z,hz,heq⟩ := he
  have hz' := span_mono (R := k) sub hz
  change z ∈ (span k ((fun t : R => t ^ p) '' (s \ {x})) : Set R) at hz'
  rw [span_powers] at hz'
  obtain ⟨y,hy,rfl⟩ := hz'
  refine ⟨y,hy,?_⟩
  simp only [mkQ_apply,Submodule.Quotient.eq] at heq ⊢
  rw [← sub_pow_char,hv,hf] at heq
  rw [hv]
  have lt : p * h (y-x) < p*m := by have := Nat.mul_pos hp.out.pos hm; omega
  have := lt_of_mul_lt_mul_left lt (Nat.zero_le p)
  omega

include hv hf in
lemma layers : ∃ S : ℕ → Set R, S 0 = ∅ ∧ (∀ n, PoleLayer V n (S n)) ∧
    ∀ n, (fun x : R => x ^ p) '' S n ⊆ S (p*n) := by
  let L := fun n => {s : Set R // PoleLayer V n s}
  have step : ∀ n (f : ∀ m, m < n → L m), ∃ b : L n,
      (n = 0 → b.val = ∅) ∧ ∀ m (lt : m < n), p*m = n →
        (fun x : R => x ^ p) '' (f m lt).val ⊆ b.val := by
    intro n f
    by_cases hn : n = 0
    · subst n
      refine ⟨⟨∅,empty_subset _,linearIndepOn_empty _ _,?_⟩,fun _ => rfl,
        fun m lt => (Nat.not_lt_zero m lt).elim⟩
      rintro _ ⟨x,hx,rfl⟩
      rw [mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hx]
      exact zero_mem _
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => hn (by rw [h0,mul_zero])
      have lt : m < p*m := by
        simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt hm
      have hL := (f m lt).property
      have sub : (fun x : R => x ^ p) '' (f m lt).val ⊆ (V (p*m) : Set R) := by
        rintro _ ⟨x,hx,rfl⟩
        rw [SetLike.mem_coe,hv,hf]
        exact Nat.mul_le_mul_left p ((hv m x).mp (hL.1 hx))
      obtain ⟨b,hb,inc,sp,li⟩ := exists_linearIndepOn_extension (power_indep hv hf hm hL) sub
      refine ⟨⟨b,hb,li,sp⟩,fun eq => (hn eq).elim,?_⟩
      intro i hi eq
      have := Nat.eq_of_mul_eq_mul_left hp.out.pos eq
      subst i
      exact inc
    · have li : LinearIndepOn k (V (n-1)).mkQ (∅ : Set R) := linearIndepOn_empty _ _
      obtain ⟨b,hb,_,sp,lin⟩ := exists_linearIndepOn_extension li (empty_subset (V n : Set R))
      exact ⟨⟨b,hb,lin,sp⟩,fun eq => (hn eq).elim,fun i _ eq => (hd ⟨i,eq.symm⟩).elim⟩
  let F := fun n f => (step n f).choose
  let G := fun n => Nat.strongRecOn (motive := L) n F
  have spec (n : ℕ) : (n = 0 → (G n).val = ∅) ∧
      ∀ m, m < n → p*m = n → (fun x : R => x ^ p) '' (G m).val ⊆ (G n).val := by
    have eq : G n = F n (fun m _ => G m) := Nat.strongRecOn_eq F n
    rw [eq]
    exact (step n (fun m _ => G m)).choose_spec
  refine ⟨fun n => (G n).val,(spec 0).1 rfl,fun n => (G n).property,?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [(spec 0).1 rfl]
  exact (spec (p*n)).2 n (by simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt (Nat.pos_of_ne_zero hn)) rfl

omit [IsAlgClosed k] in
lemma assemble {S : ℕ → Set R} (hs : ∀ n, PoleLayer V n (S n))
    (hs0 : S 0 = ∅) (monoV : Monotone V) (ex : ∀ x, ∃ n, x ∈ V n)
    (base : ∀ x, x ∈ V 0 ↔ x ∈ range (algebraMap k R)) :
    LinearIndepOn k id (insert 1 (⋃ n, S n)) ∧ span k (insert 1 (⋃ n, S n)) = ⊤ := by
  let T := fun n : ℕ => insert (1 : R) {x | ∃ m ≤ n, x ∈ S m}
  have mon : Monotone T := by
    intro n m hnm x hx
    rcases hx with rfl | ⟨i,hi,hx⟩
    · exact Or.inl rfl
    exact Or.inr ⟨i,hi.trans hnm,hx⟩
  have sub (n) : T n ⊆ (V n : Set R) := by
    rintro x (rfl | ⟨m,hm,hx⟩)
    · exact monoV (Nat.zero_le n) ((base 1).mpr ⟨1,map_one _⟩)
    exact monoV hm ((hs m).1 hx)
  have claim (n) : LinearIndepOn k id (T n) ∧ V n ≤ span k (T n) := by
    induction n with
    | zero =>
      have ez : T 0 = {1} := by ext; simp [T,hs0]
      rw [ez]
      refine ⟨(linearIndepOn_singleton_iff k).mpr one_ne_zero,?_⟩
      intro x hx
      obtain ⟨c,rfl⟩ := (base x).mp hx
      exact mem_span_singleton.mpr ⟨c,by simp [Algebra.smul_def]⟩
    | succ n ih =>
      have eq : T (n+1) = T n ∪ S (n+1) := by
        ext x
        constructor
        · rintro (rfl | ⟨m,hm,hx⟩)
          · exact Or.inl (Or.inl rfl)
          rcases Nat.eq_or_lt_of_le hm with rfl | hl
          · exact Or.inr hx
          exact Or.inl (Or.inr ⟨m,by omega,hx⟩)
        rintro (hx | hx)
        · exact mon (Nat.le_succ n) hx
        exact Or.inr ⟨_,le_rfl,hx⟩
      rw [eq]
      refine ⟨LinearIndepOn.union_id_of_quotient (sub n) ih.1 (hs (n+1)).2.1,?_⟩
      intro x hx
      have hq := (hs (n+1)).2.2 (mem_image_of_mem _ hx)
      rw [← map_span] at hq
      obtain ⟨y,hy,e⟩ := hq
      have hd : x-y ∈ V n := (Submodule.Quotient.eq _).mp e.symm
      exact sub_add_cancel x y ▸ (show x-y+y ∈ span k (T n ∪ S (n+1)) from
        add_mem (span_mono subset_union_left (ih.2 hd)) (span_mono subset_union_right hy))
  have eq : insert 1 (⋃ n, S n) = ⋃ n, T n := by
    ext x
    simp only [mem_insert_iff,mem_iUnion,T,mem_ofPred_eq]
    exact ⟨by
      rintro (h1 | ⟨m,hm⟩)
      · exact ⟨0,Or.inl h1⟩
      exact ⟨m,Or.inr ⟨m,le_rfl,hm⟩⟩,by
      rintro ⟨n,h1 | ⟨m,_,hm⟩⟩
      · exact Or.inl h1
      exact Or.inr ⟨m,hm⟩⟩
  rw [eq]
  refine ⟨linearIndepOn_iUnion_of_directed mon.directed_le (fun n => (claim n).1),top_unique ?_⟩
  intro x _
  obtain ⟨n,hn⟩ := ex x
  exact span_mono (subset_iUnion T n) ((claim n).2 hn)

include hf in
lemma decompose {B : Set R} (one : (1 : R) ∈ B) (closed : ∀ x ∈ B, x^p ∈ B)
    (pos : ∀ x ∈ B, x ≠ 1 → 0 < h x) :
    BijOn (fun z : R × ℕ => z.1 ^ (p ^ z.2))
      ((B \ ((fun x : R => x ^ p) '' B)) ×ˢ univ) (B \ {1}) := by
  let D := B \ ((fun x : R => x ^ p) '' B)
  have inj : Function.Injective (fun x : R => x^p) := frobenius_inj R p
  have stays (x : R) (hx : x ∈ B) (n : ℕ) : x^(p^n) ∈ B := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ,pow_mul]; exact closed _ ih
  have maps (x) (hx : x ∈ D) (n : ℕ) : x^(p^n) ∈ B \ {1} := by
    refine ⟨stays x hx.1 n,?_⟩
    change x^(p^n) ≠ 1
    induction n with
    | zero =>
      simp only [pow_zero,pow_one]
      exact fun eq => hx.2 ⟨1,one,(one_pow p).trans eq.symm⟩
    | succ n ih =>
      rw [pow_succ,pow_mul]
      exact fun eq => ih (inj (eq.trans (one_pow p).symm))
  refine ⟨fun z hz => maps z.1 hz.1 z.2,?_,?_⟩
  · rintro ⟨x,n⟩ hx ⟨y,m⟩ hy eq
    have dx : x ∈ D := hx.1
    have dy : y ∈ D := hy.1
    change x^(p^n) = y^(p^m) at eq
    clear hx hy
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => simp at eq; rw [eq]
      | succ m =>
        rw [pow_zero,pow_one,pow_succ,pow_mul] at eq
        exact (dx.2 ⟨_,stays y dy.1 m,eq.symm⟩).elim
    | succ n ih =>
      cases m with
      | zero =>
        rw [pow_zero,pow_one,pow_succ,pow_mul] at eq
        exact (dy.2 ⟨_,stays x dx.1 n,eq⟩).elim
      | succ m =>
        rw [pow_succ,pow_mul,pow_succ p m,pow_mul] at eq
        exact congrArg (fun z : R × ℕ => (z.1,z.2+1)) (ih m (inj eq))
  · intro x hx
    induction x using WellFounded.induction (measure h).wf with
    | h x ih =>
      by_cases hd : x ∈ (fun x : R => x^p) '' B
      · obtain ⟨y,hy,rfl⟩ := hd
        have ne : y ≠ 1 := fun eq => hx.2 (show y^p = 1 by rw [eq,one_pow])
        have lt : h y < h (y^p) := by
          rw [hf]
          simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt (pos y hy ne)
        obtain ⟨⟨b,n⟩,hb,he⟩ := ih y lt ⟨hy,ne⟩
        change b^(p^n) = y at he
        exact ⟨(b,n+1),⟨hb.1,mem_univ _⟩,by change b^(p^(n+1)) = y^p; rw [pow_succ,pow_mul,he]⟩
      exact ⟨(x,0),⟨⟨hx.1,hd⟩,mem_univ _⟩,by simp⟩
end Chains

theorem frobenius_basis : Laws.frobenius_basis.{u} := by
  intro k R _ _ _ p hp _ _ _ _ _ _
  let _ : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  obtain ⟨_,_,_,_,_,e,V,h,bound,monoV,ex,base,hv,hf⟩ := pole_filtration k R p
  obtain ⟨S,hs0,hs,inc⟩ := Chains.layers hv hf
  let B := insert (1 : R) (⋃ n, S n)
  obtain ⟨li,sp⟩ := Chains.assemble hs hs0 monoV ex base
  have one : (1 : R) ∈ B := mem_insert _ _
  have closed : ∀ x ∈ B, x^p ∈ B := by
    rintro x (rfl | hx)
    · rw [one_pow]; exact one
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact Or.inr (mem_iUnion.mpr ⟨p*n,inc n (mem_image_of_mem _ hn)⟩)
  have nc : ∀ x ∈ B, x ≠ 1 → x ∉ range (algebraMap k R) := by
    intro x hx ne hc
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hx.resolve_left ne)
    apply (hs n).2.1.ne_zero hn
    rw [mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact monoV (Nat.zero_le _) ((base x).mpr hc)
  refine ⟨e,V,S,B,bound,hs0,hs,inc,rfl,li,sp,nc,Chains.decompose hf one closed ?_,?_⟩
  · intro x hx ne
    exact lt_of_not_ge fun le => nc x hx ne ((base x).mp ((hv 0 x).mpr le))
  · have hm : (1 : R) ∈ (fun x : R => x^p) '' B := ⟨1,one,one_pow p⟩
    change span k B = ⊤ at sp
    rw [insert_eq_of_mem hm,Chains.span_powers,sp]
    simp
end JointFoundations.FND03.Valued
