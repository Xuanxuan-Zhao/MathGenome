import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhStalk

noncomputable section
namespace GeoVolumeTwo.RhStalk
open RhBlocks Module
set_option backward.isDefEq.respectTransparency false
variable {X Y : ModuleCat.{0} ℂ}

private lemma simple (f : ℕ → ℂ) (x : X) (C R : ℝ) (hc : 0 ≤ C) (hr : 1 ≤ R)
    (h : ∀ n, ‖f n‖ ≤ C * R^n) : (fun n => f n • x) ∈ series X :=
  Submodule.subset_span ⟨f,x,C,R,hc,hr,h,rfl⟩

private def coeffMap (b : Y →ₗ[ℂ] X) : Germ Y →ₗ[ℂ] Germ X where
  toFun f := ⟨fun n => b (f.val n), by
    have hf := f.property
    unfold series at hf
    generalize f.val = u at hf ⊢
    induction hf using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g,x,C,R,hc,hr,h,rfl⟩ := hu
      simp only [map_smul]
      exact simple (X := X) g (b x) C R hc hr h
    | zero => simp only [Pi.zero_apply,map_zero]; exact (series X).zero_mem
    | add u v _ _ hu hv => simpa [Pi.add_def] using (series X).add_mem hu hv
    | smul c u _ hu => simpa [Pi.smul_def] using (series X).smul_mem c hu⟩
  map_add' f g := by ext n; exact map_add b _ _
  map_smul' c f := by ext n; exact map_smul b c _

variable (X)
private def tail : Germ X →ₗ[ℂ] Germ X where
  toFun f := ⟨fun n => f.val (n+1), by
    have hf := f.property
    unfold series at hf
    generalize f.val = u at hf ⊢
    induction hf using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g,x,C,R,hc,hr,h,rfl⟩ := hu
      refine simple (X := X) (fun n => g (n+1)) x (C*R) R (by positivity) hr ?_
      intro n
      simpa [pow_succ',mul_assoc] using h (n+1)
    | zero => exact (series X).zero_mem
    | add u v _ _ hu hv => exact (series X).add_mem hu hv
    | smul c u _ hu => exact (series X).smul_mem c hu⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def shift : Germ X →ₗ[ℂ] Germ X where
  toFun f := ⟨fun n => Nat.casesOn n 0 (fun i => f.val i), by
    have hf := f.property
    unfold series at hf
    generalize f.val = u at hf ⊢
    induction hf using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g,x,C,R,hc,hr,h,rfl⟩ := hu
      convert simple (X := X) (fun n => Nat.casesOn n 0 g) x C R hc hr (by
        intro n
        cases n with
        | zero => simpa using hc
        | succ n => exact (h n).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hr (Nat.le_succ n)) hc)) using 1
      funext n
      cases n <;> simp
    | zero =>
      convert (series X).zero_mem using 1
      funext n; cases n <;> rfl
    | add u v _ _ hu hv =>
      convert (series X).add_mem hu hv using 1
      funext n; cases n <;> simp
    | smul c u _ hu =>
      convert (series X).smul_mem c hu using 1
      funext n; cases n <;> simp⟩
  map_add' f g := by ext n; cases n <;> simp
  map_smul' c f := by ext n; cases n <;> simp

private def hd : Germ X →ₗ[ℂ] X where
  toFun f := f.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def constG : X →ₗ[ℂ] Germ X where
  toFun x := ⟨fun n => (if n = 0 then (1:ℂ) else 0) • x,
    simple (X := X) _ x 1 1 (by norm_num) (le_refl _) (by intro n; split <;> simp)⟩
  map_add' x y := by ext n; exact smul_add _ _ _
  map_smul' c x := by ext n; exact smul_comm _ _ _

@[simp] private lemma hc (x : X) : hd X (constG X x) = x := by
  simp [hd,constG]
@[simp] private lemma tc (x : X) : tail X (constG X x) = 0 := by
  ext n; simp [tail,constG]
private lemma splitG (f : Germ X) : constG X (hd X f) + shift X (tail X f) = f := by
  ext n; cases n <;> simp [constG,hd,shift,tail]

variable {X}
private def atom (X Y : ModuleCat.{0} ℂ) (n : ℕ) : Y →ₗ[ℂ] Sections X Y :=
  LinearMap.prod 0 (Finsupp.lsingle n)

private def liftG (b : Y →ₗ[ℂ] X) : ℕ → Germ Y →ₗ[ℂ] Sections X Y
  | 0 => (atom X Y 0).comp (hd Y) + ((coeffMap (X := X) (Y := Y) b).comp (tail Y)).prod 0
  | n+1 => (atom X Y (n+1)).comp (hd Y) + (liftG b n).comp (tail Y)


private lemma hs (f : Germ X) : hd X (shift X f) = 0 := rfl
private lemma ts (f : Germ X) : tail X (shift X f) = f := rfl

theorem analytic : Specs.GeoVolumeTwo.RhStalk.analytic := by
  intro X Y b
  let L := liftG (X := X) (Y := Y) b
  let B := coeffMap (X := X) (Y := Y) b
  have hcL (n : ℕ) (x : Y) : L n (constG Y x) = atom X Y n x := by
    cases n <;> simp [L,liftG,hc,tc]
  have hz (f : Germ Y) : L 0 (shift Y f) = (B f,0) := by
    simp [L,liftG,hs,ts,B]
  have hn (n : ℕ) (f : Germ Y) : L (n+1) (shift Y f) = L n f := by
    simp [L,liftG,hs,ts]
  refine ⟨shift Y,B,L,fun f => ⟨rfl,fun _ => rfl⟩,fun _ _ => rfl,?_,hz,hn,?_⟩
  · intro n f h
    have t : tail Y f = 0 := by ext i; exact h _ (Nat.succ_pos i)
    have e := splitG Y f
    rw [t,map_zero,add_zero] at e
    exact (congrArg (L n) e.symm).trans (hcL n (hd Y f))
  intro T p q h0 h1
  let r : Parts Y →ₗ[ℂ] T := Finsupp.lsum ℂ (fun n => (q n).comp (constG Y))
  let H := p.coprod r
  have hp (f : Germ X) : H (f,0) = p f := by simp [H]
  have ha (n : ℕ) (x : Y) : H (atom X Y n x) = q n (constG Y x) := by
    change H (0,Finsupp.single n x) = _
    simp [H,r,Finsupp.lsum_single]
  refine ⟨H,⟨hp,?_⟩,?_⟩
  · intro n
    induction n with
    | zero =>
      intro f
      rw [← splitG Y f,map_add,map_add,hcL,ha,hz,hp,map_add,h0]
    | succ n ih =>
      intro f
      rw [← splitG Y f,map_add,map_add,hcL,ha,hn,ih,map_add,h1]
  · rintro G ⟨gp,gq⟩
    have eq (v : Parts Y) : G (0,v) = H (0,v) := by
      induction v using Finsupp.induction_linear with
      | zero => exact (map_zero G).trans (map_zero H).symm
      | add u v hu hv =>
        rw [show ((0,u+v) : Sections X Y) = (0,u)+(0,v) by simp,map_add,map_add,hu,hv]
      | single n x =>
        change G (atom X Y n x) = H (atom X Y n x)
        rw [ha,← hcL,gq]
    apply LinearMap.ext
    rintro ⟨f,v⟩
    rw [show ((f,v) : Sections X Y) = (f,0)+(0,v) by simp,map_add,map_add,gp,hp,eq]

private lemma mult_mem (c : ℕ → ℂ) (C R : ℝ) (hc : 0 ≤ C) (hr : 1 ≤ R)
    (h : ∀ n, ‖c n‖ ≤ C * R^n) {u : ℕ → X} (hu : u ∈ series X) :
    (fun n => c n • u n) ∈ series X := by
  unfold series at hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g,x,A,S,ha,hs,hg,rfl⟩ := hv
    simp only [smul_smul]
    refine simple (X := X) (fun n => c n * g n) x (C*A) (R*S)
      (by positivity) (one_le_mul_of_one_le_of_one_le hr hs) ?_
    intro n
    rw [norm_mul,mul_pow,mul_mul_mul_comm C]
    exact mul_le_mul (h n) (hg n) (norm_nonneg _) (by positivity)
  | zero => simp only [Pi.zero_apply,smul_zero]; exact (series X).zero_mem
  | add u v _ _ hu hv => simpa [Pi.add_def,smul_add] using (series X).add_mem hu hv
  | smul a u _ hu =>
    simp only [Pi.smul_apply,smul_comm (c _) a]
    exact (series X).smul_mem a hu

private lemma scalar_bij (N : End ℂ X) (hn : IsNilpotent N) (c : ℂ) (h : c ≠ 0)
    (fin : FiniteDimensional ℂ X) : Function.Bijective (step (X := X) N c) := by
  let F : End ℂ X := c • (LinearMap.id : End ℂ X) + N
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have e : N x = -c • x := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right hx
    have aux (k : ℕ) : (N^k) x = (-c)^k • x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ',End.mul_apply,ih,map_smul,e,smul_smul,pow_succ]
    obtain ⟨k,hk⟩ := hn
    have hk' := aux k
    rw [hk,LinearMap.zero_apply] at hk'
    exact (smul_eq_zero.mp hk'.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr h))
  exact ⟨inj,LinearMap.surjective_of_injective inj⟩

private lemma solve_mem (N : End ℂ X) (hn : IsNilpotent N) (c : ℕ → ℂ)
    (h : ∀ n, 1 ≤ ‖c n‖) (x : ℕ → X)
    (hx : (fun n => step (X := X) N (c n) (x n)) ∈ series X) : x ∈ series X := by
  obtain ⟨k,hk⟩ := hn
  suffices aux : ∀ (m : ℕ) (u : ℕ → X), (∀ n, (N^m) (u n) = 0) →
      (fun n => step (X := X) N (c n) (u n)) ∈ series X → u ∈ series X from
    aux k x (by simp [hk]) hx
  intro m
  induction m with
  | zero =>
    intro u hu _
    have e : u = 0 := by funext n; simpa using hu n
    rw [e]; exact (series X).zero_mem
  | succ m ih =>
    intro u hu hv
    have hn' : (fun n => N (u n)) ∈ series X := by
      apply ih
      · intro n; simpa [pow_succ,End.mul_apply] using hu n
      · have hh := (coeffMap (X := X) (Y := X) N ⟨_,hv⟩).property
        change (fun n => N (step (X := X) N (c n) (u n))) ∈ series X at hh
        simpa [step] using hh
    have he : (fun n => c n • u n) ∈ series X := by
      simpa [Pi.sub_def,step] using (series X).sub_mem hv hn'
    have hi (n : ℕ) : ‖(c n)⁻¹‖ ≤ 1 * (1:ℝ)^n := by
      simpa [norm_inv] using inv_le_one_of_one_le₀ (h n)
    have nz (n : ℕ) : c n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (h n))
    simpa [inv_smul_smul₀,nz] using mult_mem (X := X) _ 1 1 zero_le_one le_rfl hi he

private lemma pos_norm (α : ℂ) (ha : 0 ≤ α.re) (n : ℕ) :
    1 ≤ ‖α+n+1‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp; positivity

private lemma upper_mem (α : ℂ) (N : End ℂ X) (u : Germ X) :
    (fun n : ℕ => step (X := X) N (α+n+1) (u.val n)) ∈ series X := by
  have h (n : ℕ) : ‖α+n+1‖ ≤ (‖α‖+1)*2^n := by
    induction n with
    | zero => simpa using norm_add_le α 1
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      have h2 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      have h3 := mul_nonneg (norm_nonneg α) (show 0 ≤ (2:ℝ)^n by positivity)
      have e := norm_add_le (α+n+1) 1
      rw [norm_one] at e
      rw [pow_succ]
      linarith
  exact (series X).add_mem (mult_mem (X := X) _ _ _ (by positivity) (by norm_num) h u.property)
    (coeffMap (X := X) (Y := X) N u).property

private def upper (α : ℂ) (N : End ℂ X) : End ℂ (Germ X) where
  toFun u := ⟨_,upper_mem (X := X) α N u⟩
  map_add' u v := by ext n; simp [step,smul_add]; abel
  map_smul' a u := by ext n; simp [step,smul_add,smul_comm _ a]

private def lower (α : ℂ) (N : End ℂ X) : End ℂ (Parts X) where
  toFun v := Finsupp.onFinset v.support (fun n => step (X := X) N (α-n-1) (v n))
    (by intro n h; exact Finsupp.mem_support_iff.mpr (fun e => h (by simp [e,step])))
  map_add' u v := by ext n; simp [step,smul_add]; abel
  map_smul' a u := by ext n; simp [step,smul_add,smul_comm _ a]

private lemma upper_bij (α : ℂ) (ha : 0 ≤ α.re) (N : End ℂ X)
    (hn : IsNilpotent N) (fin : FiniteDimensional ℂ X) :
    Function.Bijective (upper (X := X) α N) := by
  have h (n : ℕ) := scalar_bij (X := X) N hn (α+n+1)
    (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (pos_norm α ha n))) fin
  constructor
  · intro u v e
    apply Subtype.ext
    funext n
    exact (h n).1 (congrArg (fun w : Germ X => w.val n) e)
  · intro v
    choose x hx using fun n => (h n).2 (v.val n)
    have hm : x ∈ series X := by
      apply solve_mem (X := X) N hn (fun n : ℕ => α+n+1) (pos_norm α ha)
      exact (funext hx).symm ▸ v.property
    exact ⟨⟨x,hm⟩,Subtype.ext (funext hx)⟩

private lemma lower_bij (α : ℂ) (ha : α.re < 1) (N : End ℂ X)
    (hn : IsNilpotent N) (fin : FiniteDimensional ℂ X) :
    Function.Bijective (lower (X := X) α N) := by
  have h (n : ℕ) := scalar_bij (X := X) N hn (α-n-1) (by
    intro e
    have g := congrArg Complex.re e
    simp at g
    linarith [Nat.cast_nonneg (α := ℝ) n]) fin
  constructor
  · intro u v e
    ext n
    exact (h n).1 (DFunLike.congr_fun e n)
  · intro v
    choose x hx using fun n => (h n).2 (v n)
    have hm (n : ℕ) (e : x n ≠ 0) : n ∈ v.support := by
      apply Finsupp.mem_support_iff.mpr
      intro he
      apply e
      apply (h n).1
      rw [hx,he]
      simp [step]
    exact ⟨Finsupp.onFinset v.support x hm,Finsupp.ext hx⟩

variable {A B : ModuleCat.{0} ℂ}
private def diff (a : A →ₗ[ℂ] B) (P : End ℂ X) (Q : End ℂ Y) (α : ℂ) :
    Term X Y A →ₗ[ℂ] Term X Y B :=
  a.prodMap ((upper (X := X) α P).prodMap (lower (X := Y) α Q))

private lemma reduces_aux (a : A →ₗ[ℂ] B) (P : End ℂ X) (Q : End ℂ Y)
    (hp : IsNilpotent P) (hq : IsNilpotent Q)
    (fx : FiniteDimensional ℂ X) (fy : FiniteDimensional ℂ Y) :
    Reduces (X := X) (Y := Y) (A := A) (B := B) a P Q 0 := by
  refine ⟨diff (X := X) (Y := Y) (A := A) (B := B) a P Q 0,
    fun _ => ⟨rfl,fun _ => rfl,fun _ => rfl⟩,?_,?_⟩
  · intro x
    simp [diff]
  · exact (upper_bij (X := X) 0 le_rfl P hp fx).prodMap
      (lower_bij (X := Y) 0 zero_lt_one Q hq fy)

theorem nonintegral : Specs.GeoVolumeTwo.RhStalk.nonintegral := by
  intro D α
  let V := D.V α
  have ha := Int.floor_eq_zero_iff.mp α.property.1
  refine ⟨diff (X := V) (Y := V) (A := V) (B := V)
    (α.val • (LinearMap.id : End ℂ V) + D.N α) (D.N α) (D.N α) α.val,?_,
    fun _ => ⟨rfl,fun _ => rfl,fun _ => rfl⟩⟩
  exact (scalar_bij (X := V) _ (D.nil α) α.val α.property.2 (D.finV α)).prodMap
    ((upper_bij (X := V) α.val ha.1 _ (D.nil α) (D.finV α)).prodMap
      (lower_bij (X := V) α.val ha.2 _ (D.nil α) (D.finV α)))

theorem integer : Specs.GeoVolumeTwo.RhStalk.integer := by
  intro D
  refine ⟨reduces_aux (X := D.U) (Y := D.W) (A := D.U) (B := D.W)
    D.a _ _ D.ba D.ab D.finU D.finW,
    reduces_aux (X := D.U) (Y := D.U) (A := D.U) (B := D.U)
    _ _ _ D.ba D.ba D.finU D.finU,?_⟩
  let r : Sections D.U D.W →ₗ[ℂ] Sections D.U D.U :=
    LinearMap.prodMap LinearMap.id (Finsupp.mapRange.linearMap D.b)
  refine ⟨LinearMap.prodMap LinearMap.id r,D.b.prodMap r,
    fun _ => ⟨rfl,rfl,fun _ => rfl⟩,fun _ => ⟨rfl,rfl,fun _ => rfl⟩,?_⟩
  rintro s t ⟨h,hp,hq⟩
  refine ⟨congrArg D.b h,hp,?_⟩
  intro n
  change D.b (t.2.2 n) = step (X := D.U) _ _ (D.b (s.2.2 n))
  rw [hq]
  simp [step]


variable (X Y)
def sectionCoords : Sections X Y ≃ₗ[ℂ] Term X Y X :=
  LinearEquiv.ofBijective
    (show Sections X Y →ₗ[ℂ] Term X Y X from
      { toFun := fun v => (hd X v.1,tail X v.1,v.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) (by
      constructor
      · rintro ⟨f,u⟩ ⟨g,v⟩ h
        change (hd X f,tail X f,u) = (hd X g,tail X g,v) at h
        obtain ⟨h₀,h₁,h₂⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
        rw [← splitG X f,h₀,h₁,splitG,h₂]
      · rintro ⟨x,f,u⟩
        refine ⟨(constG X x + shift X f,u),?_⟩
        change (hd X _,tail X _,u) = _
        simp [hc,tc,hs,ts])

def formCoords : Sections X Y ≃ₗ[ℂ] Term X Y Y :=
  LinearEquiv.ofBijective
    (show Sections X Y →ₗ[ℂ] Term X Y Y from
      { toFun := fun v => (v.2 0,v.1,v.2.comapDomain Nat.succ Nat.succ_injective.injOn)
        map_add' := by intro u v; ext <;> rfl
        map_smul' := by intro c u; ext <;> rfl }) (by
      constructor
      · intro u v h
        refine Prod.ext (congrArg (fun t : Term X Y Y => t.2.1) h) ?_
        ext n
        cases n with
        | zero => exact congrArg Prod.fst h
        | succ n => exact congrArg (fun t : Term X Y Y => t.2.2 n) h
      · rintro ⟨x,f,u⟩
        let w : ℕ → Y := fun n => Nat.casesOn n x u
        have hw (n : ℕ) (hn : w n ≠ 0) : n ∈ insert 0 (u.support.image Nat.succ) := by
          cases n with
          | zero => simp
          | succ n => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Nat.succ (Finsupp.mem_support_iff.mpr hn))
        refine ⟨(f,Finsupp.onFinset _ w hw),Prod.ext rfl (Prod.ext rfl ?_)⟩
        ext; rfl)

variable {X Y}
private theorem leibniz_aux (a : X →ₗ[ℂ] Y) (b : Y →ₗ[ℂ] X)
    (P : End ℂ X) (Q : End ℂ Y) (α : ℂ)
    (p : ∀ x, b (a x) = α • x + P x) (q : ∀ y, a (b y) = α • y + Q y) :
    Leibniz X Y a b P Q α := by
  let d := (formCoords X Y).symm.toLinearMap.comp
    ((diff (A := X) (B := Y) (X := X) (Y := Y) a P Q α).comp (sectionCoords X Y).toLinearMap)
  have h (v : Sections X Y) :
      (d v).2 0 = a (v.1.val 0) ∧
      (∀ n : ℕ, (d v).1.val n = step (X := X) P (α+n+1) (v.1.val (n+1))) ∧
      ∀ n : ℕ, (d v).2 (n+1) = step (X := Y) Q (α-n-1) (v.2 n) := by
    have e : formCoords X Y (d v) =
        diff (A := X) (B := Y) (X := X) (Y := Y) a P Q α (sectionCoords X Y v) :=
      LinearEquiv.apply_symm_apply _ _
    exact ⟨congrArg Prod.fst e,fun n => congrArg (fun t => t.2.1.val n) e,
      fun n => congrArg (fun t => t.2.2 n) e⟩
  refine ⟨d,?_,?_,h⟩
  · intro f
    obtain ⟨h₀,h₁,h₂⟩ := h (f,0)
    constructor
    · ext n
      cases n with
      | zero => simpa using h₀
      | succ n => simp [h₂,step]
    · intro n
      rw [h₁,p]
      simp [step,add_smul]
      abel
  · intro n w
    obtain ⟨h₀,h₁,h₂⟩ := h (0,Finsupp.single n w)
    apply Prod.ext
    · ext k
      simp [h₁,step]
    · ext k
      cases k with
      | zero => simp [h₀]
      | succ k =>
        by_cases ek : n = k
        · subst k
          simp [h₂,step,q,sub_smul]
          abel
        · simp [h₂,step,ek]

theorem spencer : Specs.GeoVolumeTwo.RhStalk.spencer := by
  refine ⟨fun X Y => ⟨sectionCoords X Y,formCoords X Y,
    fun _ => ⟨rfl,fun _ => rfl,rfl⟩,fun _ => ⟨rfl,rfl,fun _ => rfl⟩⟩,?_,?_⟩
  · intro D
    exact leibniz_aux (X := D.U) (Y := D.W) D.a D.b _ _ 0
      (by simp) (by simp)
  · intro X N α
    exact leibniz_aux (X := X) (Y := X) _ _ N N α (fun _ => rfl) (fun _ => rfl)


variable (X Y : ModuleCat.{0} ℂ) (b : Y →ₗ[ℂ] X)

/-- Ordinary localization sends the principal coefficients through b. -/
def toLaurent : Sections X Y →ₗ[ℂ] Sections X X :=
  LinearMap.prodMap LinearMap.id (Finsupp.mapRange.linearMap b)

/-- Multiplication by the coordinate, including the exceptional edge. -/
def timesZ : End ℂ (Sections X Y) :=
  (sectionCoords X Y).symm.toLinearMap.comp
    ((b.prodMap (LinearMap.id : End ℂ (Sections X Y))).comp (formCoords X Y).toLinearMap)

private lemma z_eq (v : Sections X Y) :
    sectionCoords X Y (timesZ X Y b v) = (b (v.2 0),v.1,(formCoords X Y v).2.2) :=
  LinearEquiv.apply_symm_apply _ _

private lemma clearParts (v : Sections X Y) :
    ∃ n : ℕ, ((timesZ X Y b ^ n) v).2 = 0 := by
  have aux (n k : ℕ) : ((timesZ X Y b ^ n) v).2 k = v.2 (k+n) := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',End.mul_apply]
      have e := congrArg (fun t : Term X Y X => t.2.2 k)
        (z_eq X Y b ((timesZ X Y b ^ n) v))
      exact e.trans ((ih (k+1)).trans (by rw [show k+1+n = k+n.succ by omega]))
  obtain ⟨n,hn⟩ := v.2.support.exists_nat_subset_range
  refine ⟨n,?_⟩
  ext k
  rw [aux,Finsupp.zero_apply]
  exact by_contra fun h => (Nat.not_lt_of_ge (Nat.le_add_left n k))
    (Finset.mem_range.mp (hn (Finsupp.mem_support_iff.mpr h)))

theorem localizationCriterion :
    let z := timesZ X Y b
    let Z := timesZ X X LinearMap.id
    let f := toLaurent X Y b
    Function.Bijective Z ∧ (∀ v, f (z v) = Z (f v)) ∧
    (∀ v, f v = 0 ↔ ∃ n : ℕ, (z^n) v = 0) ∧
    ∀ w, ∃ n : ℕ, (Z^n) w ∈ Set.range f := by
  intro z Z f
  have hz : Function.Bijective Z :=
    (sectionCoords X X).symm.bijective.comp (formCoords X X).bijective
  have comm (v : Sections X Y) : f (z v) = Z (f v) := by
    apply (sectionCoords X X).injective
    change (LinearMap.id.prodMap f) (sectionCoords X Y (timesZ X Y b v)) =
      sectionCoords X X (timesZ X X LinearMap.id (f v))
    rw [z_eq,z_eq]
    exact Prod.ext rfl (Prod.ext rfl (Finsupp.ext fun _ => rfl))
  have powers (n : ℕ) (v : Sections X Y) : f ((z^n) v) = (Z^n) (f v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ' Z,End.mul_apply,End.mul_apply,comm,ih]
  refine ⟨hz,comm,?_,?_⟩
  · intro v
    constructor
    · intro hv
      obtain ⟨n,hn⟩ := clearParts X Y b v
      have e := powers n v
      rw [hv,map_zero] at e
      exact ⟨n,Prod.ext (congrArg (fun u : Sections X X => u.1) e) hn⟩
    · rintro ⟨n,hn⟩
      have e := powers n v
      rw [hn,map_zero] at e
      clear hn
      induction n with
      | zero => exact e.symm
      | succ n ih =>
        rw [pow_succ',End.mul_apply] at e
        exact ih (hz.1 ((map_zero Z).trans e))
  · intro w
    obtain ⟨n,hn⟩ := clearParts X X LinearMap.id w
    refine ⟨n,(((Z^n) w).1,0),Prod.ext rfl ?_⟩
    exact (map_zero (Finsupp.mapRange.linearMap (α := ℕ) b)).trans hn.symm


open Filter Topology FormalMultilinearSeries
open scoped NNReal ENNReal
private def Delta : End ℂ ScalarSeries :=
  (upper (X := CLine) 0 0).comp (tail CLine)

private lemma delta_val (c : ScalarSeries) (n : ℕ) :
    (Delta c).val n = ((n:ℂ)+1) • c.val (n+1) := by
  simp [Delta, upper, step, tail]

private lemma taylor_iff (f : ℂ → ℂ) (c : ScalarSeries) :
    Taylor f c ↔ HasFPowerSeriesAt f (ofScalars ℂ (c.val : ℕ → ℂ)) 0 := by
  simp only [hasFPowerSeriesAt_iff, zero_add, coeff_ofScalars, smul_eq_mul, Taylor]

private lemma taylor_add {f g c e} (h : Taylor f c) (k : Taylor g e) :
    Taylor (f+g) (c+e) := by
  filter_upwards [h,k] with z hz kz
  simpa [mul_add] using hz.add kz

private lemma taylor_smul (r : ℂ) {f c} (h : Taylor f c) :
    Taylor (r • f) (r • c) := by
  filter_upwards [h] with z hz
  simpa [smul_eq_mul, mul_left_comm r] using hz.mul_left r

private lemma realizes (c : ScalarSeries) : ∃ f, Taylor f c := by
  obtain ⟨u,hu⟩ := c
  unfold series at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨g,x,C,R,hc,hr,h,rfl⟩ := hu
    let p := ofScalars ℂ g
    have pos : 0 < R := lt_of_lt_of_le zero_lt_one hr
    let r : ℝ≥0 := ⟨R⁻¹, by positivity⟩
    have hp : 0 < p.radius := by
      refine lt_of_lt_of_le (show 0 < (r : ℝ≥0∞) from ENNReal.coe_pos.mpr (show 0 < R⁻¹ from inv_pos.mpr pos)) (p.le_radius_of_bound C ?_)
      intro n
      rw [norm_apply_eq_norm_coef,show p.coeff n = g n from coeff_ofScalars]
      change ‖g n‖ * R⁻¹ ^ n ≤ C
      rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      exact h n
    refine ⟨fun z => p.sum z * (x : ℂ),?_⟩
    filter_upwards [hasFPowerSeriesAt_iff.mp (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt] with z hz
    simpa [p,smul_eq_mul,mul_assoc] using hz.mul_right (x : ℂ)
  | zero => exact ⟨0,by simp [Taylor]⟩
  | add u v _ _ hu hv =>
    obtain ⟨f,hf⟩ := hu
    obtain ⟨g,hg⟩ := hv
    exact ⟨_,taylor_add (c := ⟨u,by assumption⟩) (e := ⟨v,by assumption⟩) hf hg⟩
  | smul a u _ hu =>
    obtain ⟨f,hf⟩ := hu
    exact ⟨_,taylor_smul a (c := ⟨u,by assumption⟩) hf⟩

private lemma chart : TaylorChart (shift CLine) Delta := by
  refine ⟨?_,realizes,?_,fun _ _ _ _ => taylor_add,fun r _ _ => taylor_smul r,?_,
    fun _ => ⟨rfl,fun _ => rfl⟩,delta_val⟩
  · intro f
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨C,R,hc,hr,h⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
      have hm : p.coeff ∈ series CLine := by
        have e := simple (X := CLine) p.coeff (1 : ℂ) C (max R 1) hc.le (le_max_right _ _) (by
          intro n
          rw [← norm_apply_eq_norm_coef]
          exact (h n).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hr.le (le_max_left _ _) n) hc.le))
        simpa [smul_eq_mul] using e
      exact ⟨⟨_,hm⟩,by simpa [Taylor, smul_eq_mul] using hasFPowerSeriesAt_iff.mp hp⟩
    · rintro ⟨c,h⟩
      exact ⟨_,(taylor_iff _ _).mp h⟩
  · intro f g c e h k
    constructor
    · rintro rfl
      filter_upwards [h,k] with z hz kz
      exact hz.unique kz
    · intro eq
      have t := ((taylor_iff _ _).mp h).eq_formalMultilinearSeries_of_eventually
        ((taylor_iff _ _).mp k) eq
      exact Subtype.ext ((ofScalars_series_eq_iff ℂ _ _).mp t)
  · intro f c h
    constructor
    · filter_upwards [h] with z hz
      apply (hasSum_nat_add_iff' 1).mp
      simpa [shift,pow_succ',mul_assoc] using hz.mul_left z
    · obtain ⟨r,hr⟩ := (taylor_iff _ _).mp h
      have k := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall hr.fderiv
      filter_upwards [hasFPowerSeriesAt_iff.mp k.hasFPowerSeriesAt] with z hz
      simp only [zero_add,Function.comp_apply,ContinuousLinearMap.apply_apply] at hz
      convert hz using 1
      funext n
      rw [delta_val]
      change z^n * (((n:ℂ)+1) * c.val (n+1)) =
        z^n * ((ofScalars ℂ (c.val : ℕ → ℂ)).derivSeries.coeff n 1)
      simp [nsmul_eq_mul]
      rfl

variable (V : ModuleCat.{0} ℂ)

private def pureG : Pairing V (Germ V) where
  toFun c := {
    toFun := fun x => coeffMap (Y := CLine) (X := V) (LinearMap.toSpanSingleton ℂ V x) c
    map_add' := by intro x y; ext n; exact smul_add (c.val n : ℂ) x y
    map_smul' := by intro a x; ext n; exact smul_comm (c.val n : ℂ) a x }
  map_add' := by intro c e; ext x n; exact add_smul (c.val n : ℂ) (e.val n : ℂ) x
  map_smul' := by intro a c; ext x n; exact mul_smul a (c.val n : ℂ) x

private lemma tensorG [FiniteDimensional ℂ V] : FreeGerms V (pureG V) := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro T q
  let B := Module.finBasis ℂ V
  let f := fun i => coeffMap (Y := V) (X := CLine) (B.coord i)
  let h := ∑ i, (q.flip (B i)).comp (f i)
  have fac (c : ScalarSeries) (x : V) : h (pureG V c x) = q c x := by
    have e (i) : f i (pureG V c x) = B.repr x i • c := by
      ext n
      change B.coord i ((c.val n : ℂ) • x) = B.repr x i * (c.val n : ℂ)
      rw [map_smul,smul_eq_mul,mul_comm]
      rfl
    simp only [h,LinearMap.sum_apply,LinearMap.comp_apply,e,map_smul,LinearMap.flip_apply]
    simpa only [map_sum,map_smul] using congrArg (q c) (B.sum_repr x)
  refine ⟨h,fac,?_⟩
  intro g hg
  apply LinearMap.ext
  intro u
  have e : ∑ i, pureG V (f i u) (B i) = u := by
    apply Subtype.ext
    change (series V).subtype _ = _
    rw [map_sum]
    funext n
    rw [Finset.sum_apply]
    exact B.sum_repr (u.val n)
  rw [← e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => (hg _ _).trans (fac _ _).symm

private def pairs {T : Type} [AddCommGroup T] [Module ℂ T]
    (u : Germ V →ₗ[ℂ] T) : Pairing V T where
  toFun c := u.comp (pureG V c)
  map_add' := by intros; rw [map_add,LinearMap.comp_add]
  map_smul' := by intros; ext; simp

private def posG := pairs X (LinearMap.inl ℂ (Germ X) (Parts Y))
private def negG (n : ℕ) := pairs Y (liftG (X := X) (Y := Y) b n)
private def oneG := constG CLine (1 : ℂ)
private lemma expandG (c : ScalarSeries) :
    (c.val 0 : ℂ) • oneG + shift CLine (tail CLine c) = c := by
  unfold oneG
  rw [← map_smul,smul_eq_mul,mul_one]
  exact splitG _ _

private lemma negOne (n : ℕ) (y : Y) :
    negG X Y b n oneG y = (0,Finsupp.single n y) := by
  change liftG (X := X) (Y := Y) b n (pureG Y oneG y) = _
  have e : pureG Y oneG y = constG Y y := by
    ext k
    change ((if k = 0 then (1:ℂ) else 0) * 1) • y = _
    rw [mul_one]
    rfl
  rw [e]
  cases n <;> simp [liftG,atom]

private lemma Zpure (c : ScalarSeries) (y : V) :
    pureG V (shift CLine c) y = shift V (pureG V c y) := by
  ext n
  cases n with
  | zero => exact zero_smul ℂ y
  | succ n => rfl

private lemma negZero (c : ScalarSeries) (y : Y) :
    negG X Y b 0 (shift CLine c) y = posG X Y c (b y) := by
  change liftG (X := X) (Y := Y) b 0 (pureG Y (shift CLine c) y) = (pureG X c (b y),0)
  rw [Zpure]
  simp only [liftG,LinearMap.add_apply,LinearMap.comp_apply,hs,map_zero,zero_add,
    LinearMap.prod_apply]
  exact Prod.ext (Subtype.ext (funext fun n => map_smul b (c.val n : ℂ) y)) rfl

private lemma negSucc (n : ℕ) (c : ScalarSeries) (y : Y) :
    negG X Y b (n+1) (shift CLine c) y = negG X Y b n c y := by
  change liftG (X := X) (Y := Y) b (n+1) (pureG Y (shift CLine c) y) = _
  rw [Zpure]
  simp only [liftG,LinearMap.add_apply,LinearMap.comp_apply,hs,map_zero,zero_add,ts]
  rfl

private lemma block [FiniteDimensional ℂ X] :
    BlockStalk X Y b (shift CLine) (posG X Y) (negG X Y b) := by
  refine ⟨negZero X Y b,negSucc X Y b,?_⟩
  intro T u v h0 h1
  obtain ⟨P,hp,uniq⟩ := (tensorG X).2 T u
  let r : Parts Y →ₗ[ℂ] T := Finsupp.lsum ℂ (fun n => v n oneG)
  let H := P.coprod r
  have ha (n : ℕ) (y : Y) : H (negG X Y b n oneG y) = v n oneG y := by
    rw [negOne]
    simp [H,r,Finsupp.lsum_single]
  have he (c : ScalarSeries) (x : X) : H (posG X Y c x) = u c x := by
    change H (pureG X c x,0) = _
    simp [H,hp]
  refine ⟨H,⟨he,?_⟩,?_⟩
  · intro n
    induction n with
    | zero =>
      intro c y
      rw [← expandG c]
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,ha,negZero,he,h0]
    | succ n ih =>
      intro c y
      rw [← expandG c]
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,ha,negSucc,ih,h1]
  · rintro G ⟨gp,gq⟩
    have e := uniq (G.comp (LinearMap.inl ℂ (Germ X) (Parts Y))) gp
    have ge (f : Germ X) : G (f,0) = H (f,0) := by
      simpa [H] using LinearMap.congr_fun e f
    have ga (w : Parts Y) : G (0,w) = H (0,w) := by
      induction w using Finsupp.induction_linear with
      | zero => exact (map_zero G).trans (map_zero H).symm
      | add u v hu hv =>
        rw [show ((0,u+v) : Sections X Y) = (0,u)+(0,v) by simp,map_add,map_add,hu,hv]
      | single n x => rw [← negOne X Y b,gq,ha]
    apply LinearMap.ext
    rintro ⟨f,w⟩
    rw [show ((f,w) : Sections X Y) = (f,0)+(0,w) by simp,map_add,map_add,ge,ga]

private lemma deltaOne : Delta oneG = 0 := by
  ext n
  rw [delta_val]
  simp [oneG,constG]

private lemma deltaShift (c : ScalarSeries) :
    Delta (shift CLine c) = c + shift CLine (Delta c) := by
  ext n
  rw [delta_val]
  cases n with
  | zero => simp [shift]
  | succ n =>
    change ((↑(n+1 : ℕ):ℂ)+1) • c.val (n+1) = c.val (n+1) + (Delta c).val n
    rw [delta_val,Nat.cast_succ,add_smul,one_smul,add_comm]

variable (a : X →ₗ[ℂ] Y)
private lemma actual [FiniteDimensional ℂ X] :
    AtZero X Y a b (shift CLine) Delta (posG X Y) (negG X Y b) := by
  obtain ⟨d,hp,hq,hdiff⟩ := leibniz_aux (X := X) (Y := Y) a b (b.comp a) (a.comp b)
    0 (by simp) (by simp)
  have dp (c : ScalarSeries) (x : X) :
      d (posG X Y c x) = posG X Y (Delta c) x + negG X Y b 0 c (a x) := by
    obtain ⟨h₀,h₁⟩ := hp (pureG X c x)
    change d (pureG X c x,0) = (pureG X (Delta c) x,0) +
      liftG (X := X) (Y := Y) b 0 (pureG Y c (a x))
    apply Prod.ext
    · ext n
      rw [h₁]
      change ((n:ℂ)+1) • ((c.val (n+1) : ℂ) • x) + b (a ((c.val (n+1) : ℂ) • x)) =
        (Delta c).val n • x + (0 + b ((c.val (n+1) : ℂ) • a x))
      rw [delta_val]
      simp [smul_smul]
    · rw [h₀]
      change Finsupp.single 0 (a ((c.val 0 : ℂ) • x)) =
        0 + (Finsupp.single 0 ((c.val 0 : ℂ) • a x) + 0)
      simp
  refine ⟨block X Y b,d,dp,?_,?_⟩
  · let A := fun (n : ℕ) (y : Y) => (-(n:ℂ)-1) • y + a (b y)
    have dz (n : ℕ) (c : ScalarSeries) (y : Y) :
        d (negG X Y b n (shift CLine c) y) =
        negG X Y b n (Delta (shift CLine c)) y + negG X Y b (n+1) (shift CLine c) (A n y) := by
      induction n generalizing c with
      | zero =>
        rw [negZero,dp,deltaShift,map_add,LinearMap.add_apply,negZero,negSucc]
        simp [A]
        abel
      | succ n ih =>
        rw [negSucc,deltaShift,map_add,LinearMap.add_apply,negSucc,negSucc]
        have h (u : ScalarSeries) : d (negG X Y b n u y) =
            negG X Y b n (Delta u) y + negG X Y b (n+1) u (A n y) := by
          rw [← expandG u]
          simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,ih,deltaOne,
            smul_zero,zero_add]
          rw [negOne,negOne,hq]
          exact add_left_comm _ _ _
        rw [h]
        have e : A (n+1) y = A n y - y := by
          simp [A,sub_smul,add_smul]
          abel
        rw [e,map_sub]
        abel
    intro n c y
    change d (negG X Y b n c y) = negG X Y b n (Delta c) y + negG X Y b (n+1) c (A n y)
    rw [← expandG c]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,dz,deltaOne,
      smul_zero,zero_add]
    rw [negOne,negOne,hq]
    exact add_left_comm _ _ _
  · intro v
    obtain ⟨h,h₁,h₂⟩ := hdiff v
    exact ⟨h,fun n => by simpa [step] using h₁ n,fun n => by simpa [step] using h₂ n⟩

theorem comparison : Specs.GeoVolumeTwo.RhStalk.comparison := by
  refine ⟨shift CLine,Delta,chart,?_⟩
  intro X Y fx fy a b
  refine ⟨_,_,_,_,actual X Y b a,actual X X LinearMap.id (b.comp a),?_⟩
  intro l
  have hp (c : ScalarSeries) (x : X) : l (posG X Y c x) = posG X X c x :=
    Prod.ext rfl (map_zero (Finsupp.mapRange.linearMap (α := ℕ) b))
  refine ⟨hp,?_⟩
  have he (n : ℕ) (y : Y) : l (negG X Y b n oneG y) =
      negG X X LinearMap.id n oneG (b y) := by
    rw [negOne,negOne]
    simp [l]
  intro n
  induction n with
  | zero =>
    intro c y
    rw [← expandG c]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,he,negZero,hp,
      LinearMap.id_apply]
  | succ n ih =>
    intro c y
    rw [← expandG c]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,he,negSucc,ih]

end GeoVolumeTwo.RhStalk
