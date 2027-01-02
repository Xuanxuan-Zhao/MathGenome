import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PreferredBasis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.Preferred
open SimpleMaps
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {C D E : Chains G}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def LocalSplit (C : Chains G) (i : ℤ) : Prop :=
  ∃ (s : C.V i →ₗ[ℤ[G]] C.V (i+1)) (t : C.V (i+1) →ₗ[ℤ[G]] C.V (i+1+1)),
    ∀ x, C.d (i+1) (t x) + s (C.d i x) = x

theorem LocalSplit.exactAt {i : ℤ} (h : LocalSplit C i) : ExactAt C i := by
  obtain ⟨s,t,h⟩ := h
  intro x hx
  exact ⟨t x, by simpa [hx] using h x⟩

theorem bottom {k : ℤ} (h : Below C k) (i : ℤ) (hi : i+1 < k) : LocalSplit C i := by
  obtain ⟨l,_,hb⟩ := C.bounded
  have step (j : ℤ) (hj : j+1 < k) (s : C.V j →ₗ[ℤ[G]] C.V (j+1))
      (hs : ∀ x, C.d j (s (C.d j x)) = C.d j x) : LocalSplit C j := by
    let p := LinearMap.id - s ∘ₗ C.d j
    have hp (x) : p x ∈ LinearMap.range (C.d (j+1)) := by
      apply h j hj
      change C.d j (x - s (C.d j x)) = 0
      rw [map_sub, hs, sub_self]
    obtain ⟨t,ht⟩ := Module.projective_lifting_property (C.d (j+1)).rangeRestrict
      (p.codRestrict _ hp) (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
    refine ⟨s,t,fun x => ?_⟩
    have he : C.d (j+1) (t x) = x - s (C.d j x) :=
      congrArg Subtype.val (DFunLike.congr_fun ht x)
    rw [he, sub_add_cancel]
  have base (j : ℤ) (hj : j ≤ l-1) (hk : j+1 < k) : LocalSplit C j := by
    apply step j hk 0
    intro x
    funext a
    have := a.isLt
    have := hb j (.inl (by omega))
    omega
  by_cases il : i ≤ l-1
  · exact base i il hi
  have aux (n : ℕ) (hn : l-1+n+1 < k) : LocalSplit C (l-1+n) := by
    induction n with
    | zero => exact base _ (by omega) hn
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc] at hn ⊢
      obtain ⟨s,t,ht⟩ := ih (by omega)
      apply step _ hn t
      intro x
      simpa only [C.dd,map_zero,add_zero] using ht (C.d (l-1+n+1) x)
  have he : l-1+((i-l+1).toNat : ℤ) = i := by omega
  exact he ▸ aux (i-l+1).toNat (by omega)

theorem transfer {i : ℤ} (f : Map C D) (g : Map D C)
    (h : Homotopic (comp g f) (identity C)) (a : LocalSplit D i) : LocalSplit C i := by
  obtain ⟨s,t,ht⟩ := a
  obtain ⟨u,hu⟩ := h
  refine ⟨g.app (i+1) ∘ₗ s ∘ₗ f.app i + u i,
    g.app (i+1+1) ∘ₗ t ∘ₗ f.app (i+1) + u (i+1), fun x => ?_⟩
  have eq := hu i x
  change x = g.app _ (f.app _ x) + _ + _ at eq
  simp only [LinearMap.add_apply,LinearMap.comp_apply,map_add,g.comm,← f.comm]
  conv_rhs => rw [eq, ← ht (f.app (i+1) x), map_add]
  abel

section
open Quadratic
variable {a b c d : ℕ}

theorem eval_swap (σ : Fin a ≃ Fin b) (x : Fin a → ℤ[G]) (y : Fin b → ℤ[G]) :
    evalAt σ.symm y x = bar (evalAt σ x y) := by
  unfold evalAt
  rw [map_sum, ← Equiv.sum_comp σ]
  simp [bar_mul]

def adjoint (σ : Fin a ≃ Fin b) (τ : Fin c ≃ Fin d)
    (s : (Fin a → ℤ[G]) →ₗ[ℤ[G]] (Fin c → ℤ[G])) :
    (Fin d → ℤ[G]) →ₗ[ℤ[G]] (Fin b → ℤ[G]) where
  toFun y j := evalAt τ.symm y (s (Pi.single (σ.symm j) 1))
  map_add' x y := by ext1 j; simp [evalAt,add_mul,Finset.sum_add_distrib]
  map_smul' r y := by ext1 j; simp [evalAt,Finset.mul_sum,mul_assoc]

theorem adjoint_eval (σ : Fin a ≃ Fin b) (τ : Fin c ≃ Fin d)
    (s : (Fin a → ℤ[G]) →ₗ[ℤ[G]] (Fin c → ℤ[G])) (x y) :
    evalAt σ x (adjoint σ τ s y) = evalAt τ (s x) y := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : Fin a → ℤ[G]) := by
    ext1 j
    simp [Pi.single_apply]
  conv_rhs => rw [hx,map_sum]
  change (∑ i, x i * bar (evalAt τ.symm y (s (Pi.single (σ.symm (σ i)) 1)))) = _
  simp only [Equiv.symm_apply_apply,eval_swap,bar_bar]
  simp only [evalAt,Finset.mul_sum,
    Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem eval_ext (σ : Fin a ≃ Fin b) {y z : Fin b → ℤ[G]}
    (h : ∀ x, evalAt σ x y = evalAt σ x z) : y = z := by
  ext1 j
  obtain ⟨i,rfl⟩ := σ.surjective j
  apply bar.injective
  simpa [evalAt,Pi.single_apply] using h (Pi.single i 1)
end


def Dual.swap {d : ℤ} (p : Dual d D E) : Dual d E D where
  index i j _ := (p.index j i (by omega)).symm
  adj i j h x y := by
    rw [eval_swap, eval_swap, p.adj j i (by omega)]

theorem dualSplit {d i j : ℤ} (p : Dual d D E) (h : i+1+(j+1) = d)
    (a : LocalSplit D i) : LocalSplit E j := by
  obtain ⟨s,t,ht⟩ := a
  let σ := p.index i (j+1+1) (by omega)
  let τ := p.index (i+1) (j+1) h
  let υ := p.index (i+1+1) j (by omega)
  refine ⟨adjoint τ υ t, adjoint σ τ s, fun y => eval_ext τ (fun x => ?_)⟩
  have add (v w : E.V (j+1)) : evalAt τ x (v+w) = evalAt τ x v + evalAt τ x w := by
    simp [evalAt,mul_add,Finset.sum_add_distrib]
  rw [add, ← p.adj i (j+1) (by omega), adjoint_eval, adjoint_eval,
    ← p.adj (i+1) j (by omega)]
  conv_rhs => rw [← ht x]
  simp [τ,evalAt,add_mul,Finset.sum_add_distrib,add_comm]

def SplitAway (C : Chains G) (k : ℤ) := ∀ i, i+1 ≠ k → LocalSplit C i

theorem bothEnds {k l : ℤ} (p : Dual (k+l) D E) (f : Map E C) (hf : Equivalence f)
    (hc : Below C k) (hd : Below D l) : SplitAway C k ∧ SplitAway D l := by
  obtain ⟨g,hg,hf⟩ := hf
  constructor
  · intro i hi
    rcases lt_or_gt_of_ne hi with h|h
    · exact bottom hc i h
    exact transfer g f hf (dualSplit (i := k+l-i-2) p (by omega) (bottom hd _ (by omega)))
  · intro i hi
    rcases lt_or_gt_of_ne hi with h|h
    · exact bottom hd i h
    exact dualSplit (i := k+l-i-2) p.swap (by omega) (transfer f g hg (bottom hc _ (by omega)))


theorem regular {k : ℤ} (h : SplitAway C k) (i : ℤ) :
    ∃ s : C.V i →ₗ[ℤ[G]] C.V (i+1), ∀ x, C.d i (s (C.d i x)) = C.d i x := by
  by_cases e : i+1 ≠ k
  · obtain ⟨s,t,ht⟩ := h i e
    exact ⟨s, fun x => by simpa only [map_add,C.dd,zero_add] using congrArg (C.d i) (ht x)⟩
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
  obtain ⟨s,t,ht⟩ := h j (by omega)
  exact ⟨t, fun x => by simpa only [C.dd,map_zero,add_zero] using ht (C.d (j+1) x)⟩

section
variable {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module ℤ[G] M] [Module ℤ[G] N] [Module ℤ[G] P]

private def combine (G : Type u) [Group G] (a b : ℕ) :
    ((Fin a → ℤ[G]) × (Fin b → ℤ[G])) ≃ₗ[ℤ[G]] (Fin (a+b) → ℤ[G]) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).symm.trans
    (LinearEquiv.funCongrLeft _ _ finSumFinEquiv.symm)

theorem stableFree (G : Type u) [Group G] (n : ℕ) : Stable G (Fin n → ℤ[G]) :=
  ⟨0,n+0,⟨combine G n 0⟩⟩

theorem stableCancel (e : (M × N) ≃ₗ[ℤ[G]] P) (hn : Stable G N) (hp : Stable G P) :
    Stable G M := by
  obtain ⟨a,b,⟨f⟩⟩ := hn
  obtain ⟨c,d,⟨g⟩⟩ := hp
  refine ⟨b+c,d+a,⟨?_⟩⟩
  exact (LinearEquiv.prodCongr (LinearEquiv.refl _ M) (combine G b c).symm) ≪≫ₗ
    (LinearEquiv.prodAssoc _ _ _ _).symm ≪≫ₗ
    (LinearEquiv.prodCongr ((LinearEquiv.prodCongr (LinearEquiv.refl _ M) f.symm) ≪≫ₗ
      (LinearEquiv.prodAssoc _ _ _ _).symm ≪≫ₗ
      (LinearEquiv.prodCongr e (LinearEquiv.refl _ _))) (LinearEquiv.refl _ _)) ≪≫ₗ
    (LinearEquiv.prodAssoc _ _ _ _) ≪≫ₗ
    (LinearEquiv.prodCongr (LinearEquiv.refl _ _) (LinearEquiv.prodComm _ _ _)) ≪≫ₗ
    (LinearEquiv.prodAssoc _ _ _ _).symm ≪≫ₗ
    (LinearEquiv.prodCongr g (LinearEquiv.refl _ _)) ≪≫ₗ combine G d a

private def decompose (f : M →ₗ[ℤ[G]] N) (s : N →ₗ[ℤ[G]] M)
    (hs : ∀ x, f (s (f x)) = f x) (K : Submodule ℤ[G] M) (hk : K = LinearMap.ker f) :
    (K × LinearMap.range f) ≃ₗ[ℤ[G]] M where
  toLinearMap := K.subtype.coprod (s ∘ₗ (LinearMap.range f).subtype)
  invFun x := (⟨x - s (f x),by rw [hk,LinearMap.mem_ker,map_sub,hs,sub_self]⟩, f.rangeRestrict x)
  left_inv := by
    rintro ⟨⟨x,hx⟩,⟨_,y,rfl⟩⟩
    rw [hk,LinearMap.mem_ker] at hx
    apply Prod.ext <;> apply Subtype.ext
    · change x + s (f y) - s (f (x + s (f y))) = x
      rw [map_add,hx,zero_add,hs,add_sub_cancel_right]
    · change f (x + s (f y)) = f y
      rw [map_add,hx,zero_add,hs]
  right_inv x := sub_add_cancel x _
end

theorem stableBoundary {k : ℤ} (h : SplitAway C k) (i : ℤ) :
    Stable G (LinearMap.range (C.d i)) := by
  obtain ⟨l,u,hb⟩ := C.bounded
  let B := fun j => LinearMap.range (C.d j)
  have base (j : ℤ) (hj : j < l ∨ u < j) : Stable G (B j) := by
    let : Subsingleton (B j) := ⟨by
      intro x y
      apply Subtype.ext
      funext t
      have := t.isLt
      have := hb j hj
      omega⟩
    exact ⟨0,0,⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  have pair (j : ℤ) (hj : j+1 ≠ k) : Nonempty (((B (j+1)) × B j) ≃ₗ[ℤ[G]] C.V (j+1)) := by
    obtain ⟨s,hs⟩ := regular h j
    refine ⟨decompose (C.d j) s hs _ ?_⟩
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact C.dd j y, (h j hj).exactAt x⟩
  by_cases ik : i < k
  · have aux (n : ℕ) (hn : l-1+n < k) : Stable G (B (l-1+n)) := by
      induction n with
      | zero => exact base _ (by omega)
      | succ n ih =>
        rw [Nat.cast_succ,← add_assoc] at hn ⊢
        exact stableCancel (pair _ hn.ne).some (ih (by omega)) (stableFree G _)
    by_cases il : i < l
    · exact base _ (.inl il)
    have he : l-1+((i-l+1).toNat : ℤ) = i := by omega
    rw [← he]
    exact aux _ (by omega)
  · have aux (n : ℕ) (hn : k ≤ u+1-n) : Stable G (B (u+1-n)) := by
      induction n with
      | zero => exact base _ (by omega)
      | succ n ih =>
        obtain ⟨e⟩ := pair (u+1-(n.succ : ℤ)) (by omega)
        refine stableCancel ((LinearEquiv.prodComm _ _ _) ≪≫ₗ e) ?_ (stableFree G _)
        rw [show u+1-(n.succ : ℤ)+1 = u+1-n by omega]
        exact ih (by omega)
    by_cases iu : u < i
    · exact base _ (.inr iu)
    have he : u+1-((u+1-i).toNat : ℤ) = i := by omega
    rw [← he]
    exact aux _ (by omega)


private theorem stableMiddle {k : ℤ} (h : SplitAway C k) (i : ℤ)
    (H : Submodule ℤ[G] (C.V (i+1)))
    (sup : H ⊔ LinearMap.range (C.d (i+1)) = LinearMap.ker (C.d i))
    (dis : Disjoint H (LinearMap.range (C.d (i+1)))) : Stable G H := by
  let Z := LinearMap.ker (C.d i)
  let B := LinearMap.range (C.d (i+1))
  obtain ⟨s,hs⟩ := regular h i
  have hz : Stable G Z :=
    stableCancel (decompose _ s hs Z rfl) (stableBoundary h i) (stableFree G _)
  have bz : B ≤ Z := by rintro _ ⟨x,rfl⟩; exact C.dd i x
  have hzH : H ≤ Z := le_sup_left.trans sup.le
  let a := (H.subtype.coprod B.subtype).codRestrict Z (by
    rintro ⟨x,y⟩
    exact Z.add_mem (hzH x.property) (bz y.property))
  suffices Function.Bijective a from
    stableCancel (LinearEquiv.ofBijective a this) (stableBoundary h (i+1)) hz
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ he
    have e : x.val + y.val = 0 := congrArg Subtype.val he
    have xy := eq_neg_of_add_eq_zero_left e
    have hx : x.val = 0 := (Submodule.disjoint_def.mp dis) x.val x.property
      (by rw [xy]; exact B.neg_mem y.property)
    rw [hx,zero_add] at e
    exact Prod.ext (Subtype.ext hx) (Subtype.ext e)
  · rintro ⟨z,hz'⟩
    change z ∈ LinearMap.ker (C.d i) at hz'
    rw [← sup] at hz'
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hz'
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext he⟩


open private shiftExists joinRows joinBasis from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

structure Retraction (C : Chains G) (k : ℤ) where
  s : ∀ i, C.V i →ₗ[ℤ[G]] C.V (i+1)
  p : ∀ i, C.V i →ₗ[ℤ[G]] C.V i
  hom : ∀ i x, p (i+1) x + C.d (i+1) (s (i+1) x) + s i (C.d i x) = x
  cycle : ∀ i x, C.d i (p (i+1) x) = 0
  kill : ∀ i x, p i (C.d i x) = 0
  idem : ∀ i x, p i (p i x) = p i x
  away : ∀ i, i ≠ k → ∀ x, p i x = 0

theorem retract {k : ℤ} (h : SplitAway C k) : Nonempty (Retraction C k) := by
  choose t ht using regular h
  let s := fun i => t i - C.d (i+1) ∘ₗ t (i+1) ∘ₗ t i
  have ds (i : ℤ) x : C.d i (s i x) = C.d i (t i x) := by
    simp only [s,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,C.dd,sub_zero]
  have hs (i : ℤ) x : C.d i (s i (C.d i x)) = C.d i x := (ds i _).trans (ht i x)
  have norm (i : ℤ) x : C.d (i+1) (s (i+1) (s i x)) = 0 := by
    rw [ds]
    simp only [s,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,ht,sub_self]
  obtain ⟨p,hp⟩ := shiftExists (fun i => C.V i →ₗ[ℤ[G]] C.V i)
    (fun i => LinearMap.id - C.d (i+1) ∘ₗ s (i+1) - s i ∘ₗ C.d i)
  have eq (i : ℤ) x : p (i+1) x = x - C.d (i+1) (s (i+1) x) - s i (C.d i x) := by
    rw [hp]; rfl
  have cyc (i : ℤ) x : C.d i (p (i+1) x) = 0 := by
    rw [eq,map_sub,map_sub,C.dd,hs,sub_zero,sub_self]
  have kill (i : ℤ) x : p i (C.d i x) = 0 := by
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
    rw [eq,hs,C.dd,map_zero,sub_self,sub_zero]
  have idem (i : ℤ) x : p i (p i x) = p i x := by
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
    have hz : C.d (j+1) (s (j+1) (p (j+1) x)) = 0 := by
      rw [eq,map_sub,map_sub,map_sub,map_sub,hs,norm,sub_self,sub_zero]
    rw [eq j (p (j+1) x),hz,cyc,map_zero,sub_zero,sub_zero]
  refine ⟨⟨s,p,fun i x => by rw [eq]; abel,cyc,kill,idem,?_⟩⟩
  intro i hi x
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
  obtain ⟨y,hy⟩ := (h j hi).exactAt _ (cyc j x)
  rw [← idem,← hy,kill]

theorem Retraction.split {k : ℤ} (r : Retraction C k) (i : ℤ) :
    LinearMap.range (r.p (i+1)) ⊔ LinearMap.range (C.d (i+1)) = LinearMap.ker (C.d i) ∧
    Disjoint (LinearMap.range (r.p (i+1))) (LinearMap.range (C.d (i+1))) := by
  constructor
  · refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro _ ⟨x,rfl⟩; exact r.cycle i x
    · rintro _ ⟨x,rfl⟩; exact C.dd i x
    · intro x hx
      have e := r.hom i x
      rw [LinearMap.mem_ker] at hx
      rw [hx,map_zero,add_zero] at e
      exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨r.s (i+1) x,rfl⟩,e⟩
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    rw [← r.idem,← hy,r.kill]

theorem concentratedOfSplit {k : ℤ} (h : SplitAway C k) : Concentrated C k := by
  obtain ⟨r⟩ := retract h
  refine ⟨fun i hi => (h i hi).exactAt,fun i => ⟨stableBoundary h i,regular h i⟩,?_⟩
  intro i _
  obtain ⟨sup,dis⟩ := r.split i
  exact ⟨_,stableMiddle h i _ sup dis,sup,dis⟩

theorem concentration {k l : ℤ} (p : Dual (k+l) D E) (f : Map E C)
    (hf : Equivalence f) (hc : Below C k) (hd : Below D l) :
    Concentrated C k ∧ Concentrated D l := by
  obtain ⟨a,b⟩ := bothEnds p f hf hc hd
  exact ⟨concentratedOfSplit a,concentratedOfSplit b⟩


open BasedComplex KTheoryFoundations
variable {K : BasedComplex G}

private def oneParity (p : Bool) (q : ℤ) (hp : q % 2 = (if p then 1 else 0))
    (only : ∀ i, i % 2 = (if p then 1 else 0) → i ≠ q → K.r i = 0) :
    Fin (K.r q) ≃ Fin (K.size p) :=
  (Equiv.ofBijective (fun t : Fin (K.r q) =>
    (⟨⟨q,hp⟩,t⟩ : Σ i : {i : ℤ // i % 2 = (if p then 1 else 0)}, Fin (K.r i))) (by
      constructor
      · intro x y h
        simpa using h
      · rintro ⟨⟨i,hi⟩,x⟩
        have e : i = q := by
          by_contra hn
          have := only i hi hn
          have : x.val < K.r i := x.isLt
          omega
        subst i
        exact ⟨x,rfl⟩)).trans (K.order p).symm

private def leftOnly {a b n : ℕ} (σ : Fin a ⊕ Fin b ≃ Fin n) (hb : b = 0) :
    Fin a ≃ Fin n :=
  Equiv.ofBijective (fun x => σ (.inl x)) (by
    constructor
    · intro x y e
      exact Sum.inl.inj (σ.injective e)
    · intro z
      obtain ⟨x,rfl⟩ := σ.surjective z
      cases x with
      | inl t => exact ⟨t,rfl⟩
      | inr t => have := t.isLt; omega)

private theorem stalkTwo {k : ℤ} (hc : Stalk C k) (hd : Stalk D k)
    {f : Map C D} (a : Cone f K) : K.Two k := by
  intro i hi hj
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
  obtain ⟨σ,_⟩ := a.basis j
  have e := Fintype.card_congr σ
  simpa [hd _ hi,hc j (by omega)] using e.symm

private theorem leftEntry {a b n : ℕ}
    (e : ((Fin a → ℤ[G]) × (Fin b → ℤ[G])) ≃ₗ[ℤ[G]] (Fin n → ℤ[G]))
    (σ : Fin a ⊕ Fin b ≃ Fin n)
    (he : ∀ j, e (Pi.single j 1,0) = Pi.single (σ (.inl j)) 1)
    (x : Fin a → ℤ[G]) (j : Fin a) : e (x,0) (σ (.inl j)) = x j := by
  have hx : (x,0) = ∑ i, x i • ((Pi.single i 1,0) :
      (Fin a → ℤ[G]) × (Fin b → ℤ[G])) := by
    apply Prod.ext
    · funext t
      simp [Prod.fst_sum,Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hx,map_sum]
  simp only [map_smul,he]
  simp [Finset.sum_apply,Pi.single_apply]


open private putSingle allowedPerm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
open private allowedZero clmul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_4

private theorem rowTransfer {a b n m : ℕ} (e : n = m)
    (M : Matrix (Fin n) (Fin m) ℤ[G]) (U : FiniteGL ℤ[G] n)
    (hu : U.val = square e M) (hz : classOf U = 0)
    (f : (Fin a → ℤ[G]) →ₗ[ℤ[G]] (Fin b → ℤ[G]))
    (s : Fin a ≃ Fin n) (t : Fin b ≃ Fin m)
    (h : ∀ i j, f (Pi.single i 1) j = M (s i) (t j)) : SimpleRows f := by
  subst m
  obtain rfl := Fin.equiv_iff_eq.mp ⟨s⟩
  change U.val = M at hu
  subst M
  let P := Matrix.of fun i j => (Pi.single (s i) 1 : Fin a → ℤ[G]) j
  obtain ⟨V,hv,hz'⟩ := allowedZero (allowedPerm s P (fun _ _ => rfl))
  refine ⟨t,V * U,show classOf (V * U) = 0 by rw [clmul,hz,hz',zero_add],?_⟩
  intro i j
  rw [h,Units.val_mul,hv]
  simp [P,Matrix.mul_apply,Pi.single_apply]

private theorem stalkEntry {i : ℤ} (hc : Stalk C (i+1)) (hd : Stalk D (i+1))
    {f : Map C D} (a : Cone f K) (p : Bool)
    (ht : (i+1+1) % 2 = (if p then 1 else 0))
    (hb : (i+1) % 2 = (if !p then 1 else 0)) :
    ∃ (s : Fin (C.r (i+1)) ≃ Fin (K.size p)) (t : Fin (D.r (i+1)) ≃ Fin (K.size (!p))),
      ∀ x y, f.app (i+1) (Pi.single x 1) y =
        (K.blockMap K.D p).toMatrixRight' (s x) (t y) := by
  have two := stalkTwo hc hd a
  obtain ⟨σ,_,hσ⟩ := a.basis (i+1)
  obtain ⟨τ,hτ,_⟩ := a.basis i
  let s := leftOnly ((Equiv.sumComm _ _).trans σ) (hd _ (by omega))
  let t := leftOnly τ (hc _ (by omega))
  let u := oneParity (K := K) p _ ht (by
    intro j hj he
    apply two _ _ he
    omega)
  let v := oneParity (K := K) (!p) _ hb (by
    intro j hj he
    apply two _ he
    omega)
  refine ⟨s.trans u,t.trans v,fun x y => ?_⟩
  have hu : K.order p (u (s x)) = ⟨⟨i+1+1,ht⟩,σ (.inr x)⟩ :=
    (K.order p).apply_symm_apply _
  have hv : K.order (!p) (v (t y)) = ⟨⟨i+1,hb⟩,τ (.inl y)⟩ :=
    (K.order (!p)).apply_symm_apply _
  change _ = K.read (!p) (K.D (K.put p (Pi.single (u (s x)) 1))) (v (t y))
  rw [putSingle,hu]
  change _ = K.D (Pi.single (i+1+1) (Pi.single (σ (.inr x)) 1))
    (K.order (!p) (v (t y))).1.val (K.order (!p) (v (t y))).2
  rw [hv]
  change _ = K.d (i+1) ((Pi.single (i+1+1) (Pi.single (σ (.inr x)) 1) : K.Total) (i+1+1)) (τ (.inl y))
  have dz : C.d i (Pi.single x 1) = 0 := by
    funext j
    have := j.isLt
    have := hc i (by omega)
    omega
  rw [Pi.single_eq_same,← hσ,a.boundary,map_zero,zero_add,dz,neg_zero,leftEntry _ τ hτ]

theorem simpleStalk {k : ℤ} (hc : Stalk C k) (hd : Stalk D k)
    {f : Map C D} (h : SimpleMaps.torsion f 0) : SimpleRows (f.app k) := by
  obtain ⟨K,a,L,P,hz⟩ := h
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, k = i+1 := ⟨k-1,by omega⟩
  have sg := adjacentSign L P _ (stalkTwo hc hd a)
  split at sg
  · obtain ⟨U,hu,he⟩ := sg
    obtain ⟨s,t,ht⟩ := stalkEntry hc hd a true (by simp;omega) (by simp;omega)
    exact rowTransfer P.ranks _ U hu (he.symm.trans hz) _ s t ht
  · obtain ⟨U,hu,he⟩ := sg
    obtain ⟨s,t,ht⟩ := stalkEntry hc hd a false (by simp;omega) (by simp;omega)
    exact rowTransfer P.ranks.symm _ U hu (neg_eq_zero.mp (he.symm.trans hz)) _ s t ht

theorem uniqueProof : Unique.{u} := by
  intro G _ T F H k hf hh f g r tf tg h₁ h₂
  apply simpleStalk hf hh
  simpa using chainCompositionProof r g 0 0 (chainInverseProof f r h₁ h₂ tf) tg


def point (G : Type u) [Group G] (k : ℤ) (n : ℕ) : Chains G where
  r j := if j = k then n else 0
  bounded := ⟨k,k,fun i hi => ite_eq_right (by omega)⟩
  d _ := 0
  dd _ _ := rfl

theorem pointStalk (G : Type u) [Group G] (k : ℤ) (n : ℕ) :
    Stalk (point G k n) k := fun _ h => ite_eq_right h

theorem Stalk.zero {P : Chains G} {k : ℤ} (h : Stalk P k) (i : ℤ) (hi : i ≠ k) (x : P.V i) : x = 0 := by
  funext t
  have := h i hi
  have := t.isLt
  omega

theorem Stalk.diff {P : Chains G} {k : ℤ} (h : Stalk P k) (i : ℤ) x : P.d i x = 0 := by
  by_cases hi : i = k
  · rw [h.zero (i+1) (by omega) x,map_zero]
  exact h.zero i hi _

theorem sumWithStalk (C : Chains G) {A : Chains G} {k : ℤ} (hA : Stalk A k) :
    ∃ (T : Chains G) (S : KernelSpec.Seq C T A),
      ∀ i x y, T.d i (S.e (i+1) (x,y)) = S.e i (C.d i x,0) := by
  let r := fun i => C.r i + A.r i
  have hb : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0 := by
    obtain ⟨l,h,b⟩ := C.bounded
    refine ⟨min l k,max h k,fun i hi => ?_⟩
    unfold r
    rw [b i (by omega),show A.r i = 0 from hA i (by omega)]
  let e := fun i => joinRows (G := G)
    (finSumFinEquiv : Fin (C.r i) ⊕ Fin (A.r i) ≃ Fin (r i))
  let d := fun i => (e i).toLinearMap ∘ₗ LinearMap.inl _ _ _ ∘ₗ C.d i ∘ₗ
    LinearMap.fst _ _ _ ∘ₗ (e (i+1)).symm.toLinearMap
  have bd (i : ℤ) x y : d i (e (i+1) (x,y)) = e i (C.d i x,0) := by simp [d]
  have dd (i : ℤ) z : d i (d (i+1) z) = 0 := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (e (i+1+1)).surjective z
    rw [bd,bd,C.dd]
    exact map_zero (e i)
  refine ⟨⟨r,hb,d,dd⟩,⟨e,fun i => ⟨_,joinBasis _⟩,fun i x => bd i x 0,?_⟩,bd⟩
  intro i x y
  rw [hA.diff]
  change ((e i).symm (d i (e (i+1) (x,y)))).2 = 0
  rw [bd,LinearEquiv.symm_apply_apply]

theorem splitSum (C : Chains G) (k : ℤ) (n : ℕ) :
    ∃ (T : Chains G) (S : KernelSpec.Seq C T (point G k n)),
      ∀ i x y, T.d i (S.e (i+1) (x,y)) = S.e i (C.d i x,0) :=
  sumWithStalk C (pointStalk G k n)

theorem freeComparison {k : ℤ} (r : Retraction C k) {n m : ℕ}
    (S : KernelSpec.Seq C D (point G k n))
    (bd : ∀ i x y, D.d i (S.e (i+1) (x,y)) = S.e i (C.d i x,0))
    (u : ∀ i, (LinearMap.range (r.p i) × (point G k n).V i) ≃ₗ[ℤ[G]] (point G k m).V i) :
    ∃ f : Map D (point G k m), SimpleMaps.Equivalence f := by
  let A := point G k n
  let F := point G k m
  let a := fun i => (u i).toLinearMap ∘ₗ
    ((r.p i).rangeRestrict.prodMap (LinearMap.id (M := A.V i))) ∘ₗ (S.e i).symm.toLinearMap
  let b := fun i => (S.e i).toLinearMap ∘ₗ
    ((LinearMap.range (r.p i)).subtype.prodMap (LinearMap.id (M := A.V i))) ∘ₗ
      (u i).symm.toLinearMap
  have ae (i) x y : a i (S.e i (x,y)) = u i ((r.p i).rangeRestrict x,y) := by
    change u i (((r.p i).rangeRestrict.prodMap (LinearMap.id (M := A.V i))) ((S.e i).symm (S.e i (x,y)))) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  have be (i) x y : b i (u i (x,y)) = S.e i (x.val,y) := by
    change S.e i (((LinearMap.range (r.p i)).subtype.prodMap (LinearMap.id (M := A.V i))) ((u i).symm (u i (x,y)))) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  have ac (i) z : F.d i (a (i+1) z) = a i (D.d i z) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (S.e (i+1)).surjective z
    have hz : (r.p i).rangeRestrict (C.d i x) = 0 := Subtype.ext (r.kill i x)
    rw [bd,ae i,hz]
    exact (map_zero (u i)).symm
  have bc (i) z : D.d i (b (i+1) z) = b i (F.d i z) := by
    obtain ⟨⟨⟨_,x,rfl⟩,y⟩,rfl⟩ := (u (i+1)).surjective z
    rw [be,bd]
    change S.e i (C.d i (r.p (i+1) x),0) = b i 0
    rw [r.cycle,map_zero]
    exact map_zero (S.e i)
  let h := fun i => (S.e (i+1)).toLinearMap ∘ₗ LinearMap.inl _ _ _ ∘ₗ
    r.s i ∘ₗ LinearMap.fst _ _ _ ∘ₗ (S.e i).symm.toLinearMap
  have he (i) x y : h i (S.e i (x,y)) = S.e (i+1) (r.s i x,0) := by simp [h]
  refine ⟨⟨a,ac⟩,⟨b,bc⟩,⟨h,?_⟩,⟨fun _ => 0,?_⟩⟩
  · intro i z
    change z = b _ (a _ z) + D.d _ (h _ z) + h i (D.d i z)
    obtain ⟨⟨x,y⟩,rfl⟩ := (S.e (i+1)).surjective z
    rw [ae,be,he,bd,bd,he,← map_add,← map_add]
    apply congrArg (S.e _)
    exact Prod.ext (r.hom i x).symm (by simp)
  · intro i z
    change z = a _ (b _ z) + F.d _ 0 + 0
    obtain ⟨⟨⟨_,x,rfl⟩,y⟩,rfl⟩ := (u (i+1)).surjective z
    rw [map_zero,add_zero,add_zero,be,ae]
    exact congrArg (u _) (Prod.ext (Subtype.ext (r.idem _ x).symm) rfl)


private def pointCoord (G : Type u) [Group G] (k i : ℤ) (a b : ℕ) (h : (point G k a).r i = b) :
    (point G k a).V i ≃ₗ[ℤ[G]] (Fin b → ℤ[G]) := LinearEquiv.funCongrLeft _ _ (finCongr h.symm)

theorem evenModel {k : ℤ} (h : SplitAway C k) (N : ℕ) :
    ∃ (n m : ℕ) (T : Chains G) (S : KernelSpec.Seq C T (point G k (n+n)))
      (f : Map T (point G k m)), N ≤ n ∧
      (∀ i x y, T.d i (S.e (i+1) (x,y)) = S.e i (C.d i x,0)) ∧
      SimpleMaps.Equivalence f := by
  obtain ⟨r⟩ := retract h
  have st : Stable G (LinearMap.range (r.p k)) := by
    obtain ⟨i,rfl⟩ : ∃ i : ℤ, k = i+1 := ⟨k-1,by omega⟩
    exact stableMiddle h i _ (r.split i).1 (r.split i).2
  obtain ⟨a,b,⟨u⟩⟩ := st
  let n := N+a
  let d := n+n-a
  let m := b+d
  obtain ⟨T,S,bd⟩ := splitSum C k (n+n)
  have family (i : ℤ) : Nonempty ((LinearMap.range (r.p i) × (point G k (n+n)).V i)
      ≃ₗ[ℤ[G]] (point G k m).V i) := by
    by_cases hi : i = k
    · subst i
      let v := pointCoord G k k (n+n) (a+d) (by simp [point]; unfold d n;omega)
      let w := pointCoord G k k m m (by simp [point])
      exact ⟨(LinearEquiv.prodCongr (LinearEquiv.refl _ _) (v ≪≫ₗ (combine G a d).symm)) ≪≫ₗ
        (LinearEquiv.prodAssoc _ _ _ _).symm ≪≫ₗ
        (LinearEquiv.prodCongr u (LinearEquiv.refl _ _)) ≪≫ₗ combine G b d ≪≫ₗ w.symm⟩
    · let : Subsingleton (LinearMap.range (r.p i)) := ⟨by
        rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
        exact Subtype.ext ((r.away i hi x).trans (r.away i hi y).symm)⟩
      let v := pointCoord G k i (n+n) 0 (pointStalk G k _ _ hi)
      let w := pointCoord G k i m 0 (pointStalk G k _ _ hi)
      exact ⟨(LinearEquiv.prodCongr (LinearEquiv.refl _ _) v) ≪≫ₗ
        (LinearEquiv.ofSubsingleton _ _) ≪≫ₗ w.symm⟩
  obtain ⟨f,hf⟩ := freeComparison r S bd (fun i => (family i).some)
  exact ⟨n,m,T,S,f,by unfold n;omega,bd,hf⟩


open private middleExact idZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
open private succAll from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
open SimpleMaps.Double
open private addition stdStack inclusion sectionMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

private abbrev down (A : BasedComplex G) : Chains G where
  r i := A.r (i+1)
  bounded := by
    obtain ⟨l,h,b⟩ := A.bounded
    exact ⟨l-1,h-1,fun i hi => b _ (by omega)⟩
  d i := -A.d (i+1)
  dd i x := by
    simp only [LinearMap.neg_apply,map_neg,neg_neg]
    apply LinearMap.mem_ker.mp
    rw [A.exactAt]
    exact ⟨x,rfl⟩

private def fiberOfCone {f : Map C D} (a : Cone f K) : KernelSpec.Fiber f (down K) where
  e := a.e
  basis := a.basis
  bd i y x := by
    change -(K.d (i+1) (a.e (i+1) (y,x))) = a.e i (-(D.d (i+1) y + f.app (i+1) x),C.d i x)
    rw [a.boundary,← map_neg]
    simp

set_option maxHeartbeats 800000 in
theorem triangular {A B U V : Chains G} (S : KernelSpec.Seq A C B)
    (T : KernelSpec.Seq U D V) (a : Map A U) (f : Map C D) (b : Map B V)
    (hi : ∀ i x, f.app i (S.e i (x,0)) = T.e i (a.app i x,0))
    (hp : ∀ i x y, ((T.e i).symm (f.app i (S.e i (x,y)))).2 = b.app i y)
    {s t : Wh G} (ha : SimpleMaps.torsion a s) (hb : SimpleMaps.torsion b t) :
    SimpleMaps.torsion f (s+t) := by
  obtain ⟨L,l,X,P,hx⟩ := ha
  obtain ⟨R,r,Y,Q,hy⟩ := hb
  obtain ⟨M,⟨m⟩⟩ := Kernel.existsFiberProof f
  obtain ⟨W,_⟩ := Kernel.sequencesProof S T a f b hi hp (fiberOfCone l) m (fiberOfCone r)
  let n := fun i => L.r i + R.r i
  have bound : ∃ u v : ℤ, ∀ i, i < u ∨ v < i → n i = 0 := by
    obtain ⟨u,v,h⟩ := L.bounded
    obtain ⟨w,z,g⟩ := R.bounded
    refine ⟨min u w,max v z,fun i hi => ?_⟩
    unfold n
    rw [h _ (by omega),g _ (by omega)]
  let e := fun i => joinRows (G := G)
    (finSumFinEquiv : Fin (L.r i) ⊕ Fin (R.r i) ≃ Fin (n i))
  let j := fun i => (W.e i).symm.trans (e (i+1))
  have je (i : ℤ) x y : j i (W.e i (x,y)) = e (i+1) (x,y) := by simp [j]
  obtain ⟨d,hd⟩ := shiftExists
    (fun i => (Fin (n (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (n i) → ℤ[G]))
    (fun i => (j i).toLinearMap ∘ₗ (-M.d i) ∘ₗ (j (i+1)).symm.toLinearMap)
  have dj (i : ℤ) x : d (i+1) (j (i+1) x) = j i (-M.d i x) := by
    rw [hd]
    exact congrArg (fun z => j i (-M.d i z)) ((j (i+1)).symm_apply_apply x)
  have dd : ∀ i x, d i (d (i+1) x) = 0 := by
    apply succAll
    intro i x
    obtain ⟨z,rfl⟩ := (j (i+1+1)).surjective x
    rw [dj,dj,map_neg (M.d i),M.dd,neg_zero,neg_zero,map_zero]
  have ci : ∀ i x, d i (e (i+1) (x,0)) = e i (L.d i x,0) := by
    apply succAll
    intro i x
    rw [← je (i+1),dj,W.inc,← map_neg,je]
    change e _ (- -L.d (i+1) x,-(0 : R.V (i+1))) = _
    rw [neg_neg,neg_zero]
  have cq : ∀ i x y, ((e i).symm (d i (e (i+1) (x,y)))).2 = R.d i y := by
    apply succAll
    intro i x y
    rw [← je (i+1),dj]
    simp only [j,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,map_neg,
      Prod.snd_neg,W.proj]
    change - -R.d (i+1) y = _
    rw [neg_neg]
  let J := ofBounded n bound d (middleExact (A := L) (B := R) d e dd ci cq)
  obtain ⟨Z⟩ := hasSplit J
  obtain ⟨H⟩ := hasPresentation Z
  refine ⟨J,⟨fun i => (m.e i).trans (j i),?_,?_⟩,Z,H,?_⟩
  · intro i
    obtain ⟨σ,hl,hr⟩ := W.basis i
    obtain ⟨τ,hu,hv⟩ := m.basis i
    let ρ : Fin (M.r i) ≃ Fin (n (i+1)) := σ.symm.trans finSumFinEquiv
    have perm (x) : j i (Pi.single x 1) = Pi.single (ρ x) 1 := by
      obtain ⟨x,rfl⟩ := σ.surjective x
      cases x with
      | inl x =>
        rw [← hl,je]
        simpa only [ρ,Equiv.trans_apply,Equiv.symm_apply_apply] using
          (joinBasis (G := G) (n := L.r (i+1)) (m := R.r (i+1)) finSumFinEquiv).1 x
      | inr x =>
        rw [← hr,je]
        simpa only [ρ,Equiv.trans_apply,Equiv.symm_apply_apply] using
          (joinBasis (G := G) (n := L.r (i+1)) (m := R.r (i+1)) finSumFinEquiv).2 x
    exact ⟨τ.trans ρ,fun x => by rw [LinearEquiv.trans_apply,hu];exact perm _,
      fun x => by rw [LinearEquiv.trans_apply,hv];exact perm _⟩
  · intro i y x
    change d (i+1) (j (i+1) (m.e (i+1) (y,x))) = j i (m.e i _)
    rw [dj,m.bd,← map_neg]
    simp
  · rw [addition (A := L) (B := R) (T := J) e ci cq _ X Z Y P H Q,hx,hy]
    exact stdStack _ _ (fun _ => ⟨_,joinBasis _⟩)


private theorem rowClass {a n m : ℕ} (e : n = m)
    (M : Matrix (Fin n) (Fin m) ℤ[G]) (U : FiniteGL ℤ[G] n)
    (hu : U.val = square e M) (V : FiniteGL ℤ[G] a)
    (s : Fin a ≃ Fin n) (t : Fin a ≃ Fin m)
    (h : ∀ i j, V.val i j = M (s i) (t j)) : classOf U = classOf V := by
  subst m
  obtain rfl := Fin.equiv_iff_eq.mp ⟨s⟩
  change U.val = M at hu
  subst M
  let P := Matrix.of fun i j => (Pi.single (s i) 1 : Fin a → ℤ[G]) j
  let Q := Matrix.of fun i j => (Pi.single (t i) 1 : Fin a → ℤ[G]) j
  obtain ⟨X,hx,zx⟩ := allowedZero (allowedPerm s P (fun _ _ => rfl))
  obtain ⟨Y,hy,zy⟩ := allowedZero (allowedPerm t Q (fun _ _ => rfl))
  have eq : X * U = V * Y := by
    apply Units.ext
    ext i j
    obtain ⟨j,rfl⟩ := t.surjective j
    rw [Units.val_mul,Units.val_mul,hx,hy]
    simp [P,Q,Matrix.mul_apply,Pi.single_apply,h]
  simpa only [clmul,zx,zy,zero_add,add_zero] using congrArg classOf eq

theorem stalkClass {k : ℤ} (hc : Stalk C k) (f : Map C C)
    (U : FiniteGL ℤ[G] (C.r k))
    (hu : ∀ i j, f.app k (Pi.single i 1) j = U.val i j)
    {t : Wh G} (h : SimpleMaps.torsion f t) :
    t = if k % 2 = 0 then classOf U else -classOf U := by
  obtain ⟨K,a,L,P,hz⟩ := h
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, k = i+1 := ⟨k-1,by omega⟩
  have sg := adjacentSign L P _ (stalkTwo hc hc a)
  split at sg
  · obtain ⟨V,hv,he⟩ := sg
    obtain ⟨s,w,ht⟩ := stalkEntry hc hc a true (by simp;omega) (by simp;omega)
    rw [← hz, he,ite_eq_left (by assumption)]
    exact rowClass P.ranks _ V hv U s w (fun x y => (hu x y).symm.trans (ht x y))
  · obtain ⟨V,hv,he⟩ := sg
    obtain ⟨s,w,ht⟩ := stalkEntry hc hc a false (by simp;omega) (by simp;omega)
    rw [← hz, he,ite_eq_right (by assumption)]
    exact congrArg Neg.neg (rowClass P.ranks.symm _ V hv U s w
      (fun x y => (hu x y).symm.trans (ht x y)))

theorem realize (G : Type u) [Group G] (k : ℤ) (t : Wh G) :
    ∃ (n : ℕ) (g : Map (point G k (n+n)) (point G k (n+n))), SimpleMaps.torsion g t := by
  let z := if k % 2 = 0 then t else -t
  obtain ⟨x,hx⟩ : ∃ x, WhiteheadGroup.mk G x = z.toMul := QuotientGroup.mk_surjective _
  obtain ⟨y,rfl⟩ : ∃ y, KOne.of y = x := QuotientGroup.mk_surjective _
  obtain ⟨n,U,rfl⟩ := StableGL.exists_ofFinite y
  let A := point G k (n+n)
  have hle : n ≤ A.r k := by simp [A,point]
  let V := blockGL hle U
  have hv : classOf V = z := by
    unfold classOf V
    rw [StableGL.ofFinite_blockGL]
    exact congrArg Additive.ofMul hx
  let w : A.V k ≃ₗ[ℤ[G]] A.V k := Matrix.toLinearEquivRight'OfInv V.inv_val V.val_inv
  let e : ∀ i, A.V i ≃ₗ[ℤ[G]] A.V i := fun i =>
    if h : i = k then h.symm ▸ w else LinearEquiv.refl _ _
  let g : Map A A := ⟨fun i => (e i).toLinearMap, by
    intro i x
    change 0 = (e i).toLinearMap 0
    rw [map_zero]⟩
  let b : Map A A := ⟨fun i => (e i).symm.toLinearMap, by
    intro i x
    change 0 = (e i).symm.toLinearMap 0
    rw [map_zero]⟩
  have hg : SimpleMaps.Equivalence g := by
    refine ⟨b,⟨fun _ => 0,?_⟩,⟨fun _ => 0,?_⟩⟩ <;>
      intros <;> simp [comp,identity,b,g]
  obtain ⟨s,hs⟩ := (torsionExistsIff g).mpr hg
  have he : e k = w := by simp [e]
  have entry (i j) : g.app k (Pi.single i 1) j = V.val i j := by
    change e k (Pi.single i 1) j = _
    rw [he]
    exact congrFun (Matrix.single_one_vecMul i V.val) j
  have st := stalkClass (pointStalk G k _) g V entry hs
  rw [hv] at st
  have eq : s = t := by rw [st]; unfold z; split <;> simp_all only [↓reduceIte,neg_neg]
  exact ⟨n,g,eq ▸ hs⟩


private theorem rankSum {A B : Chains G} (S : KernelSpec.Seq A C B) (i) :
    C.r i = A.r i + B.r i := by
  obtain ⟨σ,_⟩ := S.basis i
  simpa using (Fintype.card_congr σ).symm

private theorem sumStalk {A B : Chains G} (S : KernelSpec.Seq A C B) {k : ℤ}
    (a : Stalk A k) (b : Stalk B k) : Stalk C k := by
  intro i hi
  rw [rankSum S,a i hi,b i hi]

private def Flat {A B : Chains G} (S : KernelSpec.Seq A C B) :=
  ∀ i x y, C.d i (S.e (i+1) (x,y)) = S.e i (A.d i x,0)

private theorem reassociate {A B F : Chains G} (S : KernelSpec.Seq C D A)
    (T : KernelSpec.Seq D E B) (V : KernelSpec.Seq A F B)
    (hs : Flat S) (ht : Flat T) (hv : Flat V) (ha : ∀ i x, A.d i x = 0) :
    ∃ W : KernelSpec.Seq C E F, Flat W := by
  let e := fun i => ((LinearEquiv.refl ℤ[G] (C.V i)).prodCongr (V.e i).symm) ≪≫ₗ
    (LinearEquiv.prodAssoc _ _ _ _).symm ≪≫ₗ
    ((S.e i).prodCongr (LinearEquiv.refl _ _)) ≪≫ₗ T.e i
  have eq (i) x y z : e i (x,V.e i (y,z)) = T.e i (S.e i (x,y),z) := by simp [e]; exact ⟨rfl,rfl⟩
  have zero (i) x : e i (x,0) = T.e i (S.e i (x,0),0) := by
    simpa only [show V.e i (0,0) = 0 from map_zero _] using eq i x 0 0
  have bd (i) x y : E.d i (e (i+1) (x,y)) = e i (C.d i x,0) := by
    obtain ⟨⟨u,v⟩,rfl⟩ := (V.e (i+1)).surjective y
    rw [eq,ht,hs,zero]
  refine ⟨⟨e,?_,fun i x => bd i x 0,?_⟩,bd⟩
  · intro i
    obtain ⟨s,sl,sr⟩ := S.basis i
    obtain ⟨t,tl,tr⟩ := T.basis i
    obtain ⟨v,vl,vr⟩ := V.basis i
    let σ := (Equiv.sumCongr (Equiv.refl _) v.symm).trans
      ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr s (Equiv.refl _)).trans t))
    refine ⟨σ,fun j => by rw [zero,sl,tl]; rfl,?_⟩
    intro j
    obtain ⟨j,rfl⟩ := v.surjective j
    cases j with
    | inl j => rw [← vl,eq,sr,tl];simp [σ]
    | inr j => rw [← vr,eq,show S.e i (0,0) = 0 from map_zero _,tr];simp [σ]
  · intro i x y
    obtain ⟨⟨u,v⟩,rfl⟩ := (V.e (i+1)).surjective y
    rw [bd,LinearEquiv.symm_apply_apply,hv,ha]
    exact (map_zero (V.e i)).symm

private theorem sumTorsion {A F : Chains G} (S : KernelSpec.Seq C D A)
    (T : KernelSpec.Seq E F A) (hs : Flat S) (ht : Flat T)
    (f : Map C E) (g : Map A A) {t : Wh G}
    (hf : SimpleMaps.torsion f t) (hg : SimpleMaps.torsion g (-t)) :
    ∃ q : Map D F, SimpleMaps.torsion q 0 := by
  let a := fun i => (T.e i).toLinearMap ∘ₗ ((f.app i).prodMap (g.app i)) ∘ₗ (S.e i).symm.toLinearMap
  have eq (i) x y : a i (S.e i (x,y)) = T.e i (f.app i x,g.app i y) := by simp [a]
  have comm (i) z : F.d i (a (i+1) z) = a i (D.d i z) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (S.e (i+1)).surjective z
    rw [eq,ht,hs,eq,f.comm,map_zero]
  have ta := triangular S T f ⟨a,comm⟩ g
    (fun i x => by simpa only [map_zero] using eq i x 0)
    (fun i x y => by change ((T.e i).symm (a i _)).2 = _; rw [eq,LinearEquiv.symm_apply_apply]) hf hg
  exact ⟨⟨a,comm⟩,by simpa using ta⟩


theorem hasBasisOfSplit {k : ℤ} (h : SplitAway C k) : HasBasis C k := by
  intro N
  obtain ⟨n,m,T,S,f,hn,hs,hf⟩ := evenModel h N
  obtain ⟨t,tf⟩ := (torsionExistsIff f).mpr hf
  obtain ⟨l,g,tg⟩ := realize G k (-t)
  obtain ⟨D,U,hu⟩ := splitSum T k (l+l)
  obtain ⟨F,V,hv⟩ := splitSum (point G k m) k (l+l)
  obtain ⟨A,W,hw⟩ := splitSum (point G k (n+n)) k (l+l)
  obtain ⟨R,hr⟩ := reassociate S U W hs hu hw (fun _ _ => rfl)
  obtain ⟨q,tq⟩ := sumTorsion U V hu hv f g tf tg
  refine ⟨n+l,A,D,F,R,q,by omega,sumStalk W (pointStalk _ _ _) (pointStalk _ _ _),
    ?_,?_,sumStalk V (pointStalk _ _ _) (pointStalk _ _ _),
    (torsionExistsIff q).mp ⟨0,tq⟩,tq⟩
  · rw [rankSum W]
    simp [point]
    omega
  · intro i y
    obtain ⟨⟨x,z⟩,rfl⟩ := (W.e (i+1)).surjective y
    rw [hr,map_zero,hw,show (point G k (n+n)).d i x = 0 from rfl,
      show W.e i (0,0) = 0 from map_zero _]

theorem reductionProof : Reduction.{u} := by
  intro G _ C D E k l p f tf hc hd
  obtain ⟨a,b⟩ := bothEnds p f ((torsionExistsIff f).mp ⟨0,tf⟩) hc hd
  exact ⟨concentratedOfSplit a,concentratedOfSplit b,hasBasisOfSplit a,hasBasisOfSplit b⟩


private def Acyclic (C : Chains G) := ∀ i, ExactAt C i

private theorem downExact (L : BasedComplex G) : Acyclic (down L) := by
  intro i x h
  change -L.d (i+1) x = 0 at h
  have hx := LinearMap.mem_ker.mpr (neg_eq_zero.mp h)
  rw [L.exactAt] at hx
  obtain ⟨y,rfl⟩ := hx
  exact ⟨-y,by change -L.d (i+1+1) (-y) = _;rw [map_neg,neg_neg]⟩

private theorem subExact (S : KernelSpec.Seq C D E) (hd : Acyclic D) (he : Acyclic E) :
    Acyclic C := by
  intro i x hx
  obtain ⟨z,hz⟩ := hd i (S.e (i+1) (x,0)) (by rw [S.inc,hx];exact map_zero _)
  obtain ⟨⟨u,v⟩,rfl⟩ := (S.e (i+1+1)).surjective z
  have hv := S.proj (i+1) u v
  rw [hz,LinearEquiv.symm_apply_apply] at hv
  obtain ⟨w,hw⟩ := he (i+1) v hv.symm
  obtain ⟨⟨a,b⟩,hab⟩ := (S.e (i+1+1)).surjective (D.d (i+1+1) (S.e _ (0,w)))
  have hb := S.proj (i+1+1) 0 w
  rw [← hab,LinearEquiv.symm_apply_apply,hw] at hb
  change b = v at hb
  subst b
  have ed : D.d (i+1) (S.e (i+1+1) (a,v)) = 0 := by rw [hab,D.dd]
  refine ⟨u-a,?_⟩
  have eq := congrArg (D.d (i+1)) (show S.e (i+1+1) (u-a,0) =
      S.e (i+1+1) (u,v) - S.e (i+1+1) (a,v) by rw [← map_sub]; simp)
  rw [S.inc,map_sub (D.d (i+1)),hz,ed,sub_zero] at eq
  exact congrArg Prod.fst ((S.e _).injective eq)

private theorem fiberEquiv {f : Map C D} (a : KernelSpec.Fiber f E)
    (h : Acyclic E) : SimpleMaps.Equivalence f := by
  let n := fun i : ℤ => E.r (i-1)
  have hn : ∃ l u : ℤ, ∀ i, i < l ∨ u < i → n i = 0 := by
    obtain ⟨l,u,hb⟩ := E.bounded
    exact ⟨l+1,u+1,fun i hi => hb _ (by omega)⟩
  let σ := fun i => finCongr (show E.r i = n (i+1) by simp [n])
  let j := fun i => LinearEquiv.funCongrLeft ℤ[G] ℤ[G] (σ i).symm
  obtain ⟨d,hd⟩ := shiftExists
    (fun i => (Fin (n (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (n i) → ℤ[G]))
    (fun i => (j i).toLinearMap ∘ₗ (-E.d i) ∘ₗ (j (i+1)).symm.toLinearMap)
  have dj (i : ℤ) x : d (i+1) (j (i+1) x) = j i (-E.d i x) := by
    rw [hd]
    exact congrArg (fun z => j i (-E.d i z)) ((j (i+1)).symm_apply_apply x)
  have ex : ∀ i, LinearMap.ker (d i) = LinearMap.range (d (i+1)) := by
    apply succAll
    intro i
    ext z
    obtain ⟨x,rfl⟩ := (j (i+1)).surjective z
    rw [LinearMap.mem_ker,dj,map_eq_zero_iff _ (j i).injective,neg_eq_zero]
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := h i x hx
      exact ⟨j _ (-y),by rw [dj,map_neg (E.d (i+1)),neg_neg,hy]⟩
    · rintro ⟨y,hy⟩
      obtain ⟨v,rfl⟩ := (j (i+1+1)).surjective y
      rw [dj] at hy
      rw [← (j (i+1)).injective hy,map_neg,E.dd,neg_zero]
  apply equivalenceOfCone (K := ofBounded n hn d ex)
  refine ⟨fun i => (a.e i).trans (j i),?_,?_⟩
  · intro i
    obtain ⟨τ,hl,hr⟩ := a.basis i
    have perm (x) : j i (Pi.single x 1) = Pi.single (σ i x) 1 := by
      funext y
      obtain ⟨v,rfl⟩ := (σ i).surjective y
      change (Pi.single x 1 : E.V i) ((σ i).symm (σ i v)) = _
      simp [Pi.single_apply]
    exact ⟨τ.trans (σ i),fun x => by rw [LinearEquiv.trans_apply,hl];exact perm _,
      fun x => by rw [LinearEquiv.trans_apply,hr];exact perm _⟩
  · intro i y x
    change d (i+1) (j (i+1) (a.e (i+1) (y,x))) = j i (a.e i _)
    rw [dj,a.bd,← map_neg]
    simp

theorem cancelRight {A B U V : Chains G} (S : KernelSpec.Seq A C B)
    (T : KernelSpec.Seq U D V) (a : Map A U) (f : Map C D) (b : Map B V)
    (hi : ∀ i x, f.app i (S.e i (x,0)) = T.e i (a.app i x,0))
    (hp : ∀ i x y, ((T.e i).symm (f.app i (S.e i (x,y)))).2 = b.app i y)
    (hf : SimpleMaps.torsion f 0) (hb : SimpleMaps.torsion b 0) :
    SimpleMaps.torsion a 0 := by
  have ea : SimpleMaps.Equivalence a := by
    obtain ⟨M,m,_⟩ := hf
    obtain ⟨R,r,_⟩ := hb
    obtain ⟨L,⟨l⟩⟩ := Kernel.existsFiberProof a
    obtain ⟨W,_⟩ := Kernel.sequencesProof S T a f b hi hp l (fiberOfCone m) (fiberOfCone r)
    exact fiberEquiv l (subExact W (downExact M) (downExact R))
  obtain ⟨t,ht⟩ := (torsionExistsIff a).mpr ea
  have e := torsionUnique (triangular S T a f b hi hp ht hb) hf
  rw [add_zero] at e
  exact e ▸ ht


variable {A B M P Q : Chains G} {k : ℤ}

private theorem stalkEq {f g : Map C Q} (hq : Stalk Q k)
    (h : ∀ x, f.app k x = g.app k x) : f = g := by
  have e : f.app = g.app := by
    funext i
    apply LinearMap.ext
    intro x
    by_cases hi : i = k
    · subst i;exact h x
    exact (hq.zero i hi _).trans (hq.zero i hi _).symm
  cases f; cases g;congr

open private minus minusEquiv flat pairZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

private theorem negSimple (hp : Stalk P k) :
    ∃ f : Map P P, SimpleMaps.torsion f 0 ∧ ∀ i x, f.app i x = -x := by
  have e : P = flat P := by
    have d : P.d = fun _ => 0 := by
      funext i
      exact LinearMap.ext (hp.diff i)
    cases P
    simp only [flat] at *
    congr
  suffices ∀ X : Chains G, X = flat P →
      ∃ f : Map X X, SimpleMaps.torsion f 0 ∧ ∀ i x, f.app i x = -x from this P e
  rintro _ rfl
  obtain ⟨K,⟨a⟩⟩ := coneExists (minusEquiv P)
  obtain ⟨L,V,hv⟩ := pairZero a
  exact ⟨minus P,⟨K,a,L,V,hv⟩,fun _ _ => rfl⟩

private def includeMap (S : KernelSpec.Seq A C B) : Map A C :=
  ⟨fun i => (S.e i).toLinearMap ∘ₗ LinearMap.inl _ _ _,S.inc⟩

private def quotient (S : KernelSpec.Seq A C B) (c : Map C Q) (r : Map M A) : Map M Q :=
  comp c (comp (includeMap S) r)

private theorem sectionExists (S : KernelSpec.Seq A C B) (hq : Stalk Q k)
    (hp : Stalk P (k+1)) (a : Map A M) (c : Map C Q) (b : Map P B) (r : Map M A)
    (tc : SimpleMaps.torsion c 0) (tb : SimpleMaps.torsion b 0)
    (hr : Homotopic (comp r a) (identity A)) :
    ∃ s : Q.V k →ₗ[ℤ[G]] M.V k, ∀ y, (quotient S c r).app k (s y) = y := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, k = i+1 := ⟨k-1,by omega⟩
  obtain ⟨g,_,⟨v,hv⟩⟩ := (torsionExistsIff c).mp ⟨0,tc⟩
  obtain ⟨u,_,⟨w,hw⟩⟩ := (torsionExistsIff b).mp ⟨0,tb⟩
  obtain ⟨t,ht⟩ := hr
  suffices Function.Surjective ((quotient S c r).app (i+1)) by
    obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr this)
    exact ⟨s,fun y => DFunLike.congr_fun hs y⟩
  intro y
  have e := hv i y
  change y = c.app _ (g.app _ y) + _ + _ at e
  rw [hq.diff,hq.diff,map_zero,add_zero,add_zero] at e
  have gy := g.comm i y
  rw [hq.diff,map_zero] at gy
  obtain ⟨⟨x,z⟩,hx⟩ := (S.e (i+1)).surjective (g.app (i+1) y)
  have dz := S.proj i x z
  rw [hx,gy,map_zero,Prod.snd_zero] at dz
  have ew := hw i z
  change z = b.app _ (u.app _ z) + _ + _ at ew
  rw [hp.zero (i+1) (by omega) (u.app (i+1) z),map_zero,← dz,map_zero,zero_add,add_zero] at ew
  let l := S.e (i+1+1) (0,w (i+1) z)
  let m := g.app (i+1) y - C.d (i+1) l
  have hz : ((S.e (i+1)).symm m).2 = 0 := by
    unfold m l
    rw [map_sub,Prod.snd_sub,← hx,LinearEquiv.symm_apply_apply,S.proj]
    exact sub_eq_zero.mpr ew
  obtain ⟨⟨p,q⟩,he⟩ := (S.e (i+1)).surjective m
  rw [← he,LinearEquiv.symm_apply_apply] at hz
  change q = 0 at hz
  subst q
  have dp : A.d i p = 0 := by
    have h := S.inc i p
    rw [he,show C.d i m = 0 by unfold m;rw [map_sub,gy,C.dd,sub_zero]] at h
    exact congrArg Prod.fst ((S.e i).injective (h.symm.trans (map_zero _).symm))
  have et := ht i p
  change p = r.app _ (a.app _ p) + _ + _ at et
  rw [dp,map_zero,add_zero] at et
  refine ⟨a.app _ p,?_⟩
  change c.app _ (S.e (i+1) (r.app _ (a.app _ p),0)) = y
  have cp := congrArg (c.app (i+1)) he
  unfold m at cp
  rw [map_sub,← c.comm,hq.diff,sub_zero,← e] at cp
  have cp' := congrArg ((comp c (includeMap S)).app (i+1)) et
  rw [map_add,← (comp c (includeMap S)).comm,hq.diff,add_zero] at cp'
  exact cp'.symm.trans cp


private def prev (P : Chains G) : Chains G where
  r i := P.r (i+1)
  bounded := by
    obtain ⟨l,u,h⟩ := P.bounded
    exact ⟨l-1,u-1,fun i hi => h _ (by omega)⟩
  d _ := 0
  dd _ _ := rfl

private def swapLast (X Y Z : Type u) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℤ[G] X] [Module ℤ[G] Y] [Module ℤ[G] Z] :
    ((X × Y) × Z) ≃ₗ[ℤ[G]] ((X × Z) × Y) :=
  (LinearEquiv.prodAssoc _ _ _ _) ≪≫ₗ
    ((LinearEquiv.refl _ _).prodCongr (LinearEquiv.prodComm _ _ _)) ≪≫ₗ
    (LinearEquiv.prodAssoc _ _ _ _).symm

private def swapIndexLast (X Y Z : Type) : ((X ⊕ Y) ⊕ Z) ≃ ((X ⊕ Z) ⊕ Y) :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
    (Equiv.sumAssoc _ _ _).symm)

private theorem standardSequence (hp : Stalk P (k+1)) (hq : Stalk Q k) :
    ∃ (L T : Chains G) (W : KernelSpec.Seq (prev P) L Q)
      (V : KernelSpec.Seq L T P) (q : Map T Q),
      Stalk L k ∧ SimpleMaps.torsion q 0 ∧
      (∀ i x y z, T.d i (V.e (i+1) (W.e (i+1) (x,y),z)) =
        V.e i (W.e i (z,0),0)) ∧
      ∀ i x y z, q.app i (V.e i (W.e i (x,y),z)) = y := by
  obtain ⟨f,hf,neg⟩ := negSimple hp
  obtain ⟨D,⟨a⟩⟩ := Kernel.existsFiberProof f
  obtain ⟨T,U,hu⟩ := sumWithStalk D hq
  obtain ⟨L,W,hw⟩ := sumWithStalk (prev P) hq
  have hl := sumStalk W (show Stalk (prev P) k from fun i hi => hp _ (by omega)) hq
  let e := fun i => ((W.e i).symm.prodCongr (LinearEquiv.refl _ (P.V i))) ≪≫ₗ
    (swapLast (G := G) _ _ _) ≪≫ₗ
    ((a.e i).prodCongr (LinearEquiv.refl _ _)) ≪≫ₗ U.e i
  have eq (i) x y z : e i (W.e i (x,y),z) = U.e i (a.e i (x,z),y) := by
    simp only [e,LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,
      LinearEquiv.symm_apply_apply,LinearEquiv.refl_apply]
    rfl
  have bd (i) x y z : T.d i (e (i+1) (W.e (i+1) (x,y),z)) =
      e i (W.e i (z,0),0) := by
    rw [eq,eq,hu,a.bd,hp.diff,hp.diff,neg,zero_add,neg_neg]
  have base (i) : KernelSpec.Standard (e i) := by
    obtain ⟨w,wl,wr⟩ := W.basis i
    obtain ⟨v,vl,vr⟩ := a.basis i
    obtain ⟨u,ul,ur⟩ := U.basis i
    let σ := (Equiv.sumCongr w.symm (Equiv.refl (Fin (P.r i)))).trans
      ((swapIndexLast _ _ _).trans ((Equiv.sumCongr v (Equiv.refl _)).trans u))
    refine ⟨σ,?_,?_⟩
    · intro j
      obtain ⟨j,rfl⟩ := w.surjective j
      cases j with
      | inl j =>
        rw [← wl,eq,vl,ul]
        simp only [σ,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
        rfl
      | inr j =>
        rw [← wr,eq,show a.e i (0,0) = 0 from map_zero _,ur]
        simp only [σ,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
        rfl
    · intro j
      rw [← show W.e i (0,0) = 0 from map_zero _,eq,vr,ul]
      rfl
  refine ⟨L,T,W,⟨e,base,?_,?_⟩,U.quot,hl,Kernel.deletionProof f hf a U,bd,?_⟩
  · intro i x
    obtain ⟨⟨x,y⟩,rfl⟩ := (W.e (i+1)).surjective x
    rw [bd,hl.diff,show W.e i (0,0) = 0 from map_zero _]
  · intro i x z
    obtain ⟨⟨x,y⟩,rfl⟩ := (W.e (i+1)).surjective x
    rw [bd,LinearEquiv.symm_apply_apply,hp.diff]
  · intro i x y z
    change ((U.e i).symm (e i (W.e i (x,y),z))).2 = y
    rw [eq,LinearEquiv.symm_apply_apply]


private theorem basisResult {n m a b : ℕ}
    (w : ((Fin a → ℤ[G]) × (Fin b → ℤ[G])) ≃ₗ[ℤ[G]] (Fin n → ℤ[G]))
    (hw : KernelSpec.Standard w)
    (f : (Fin n → ℤ[G]) →ₗ[ℤ[G]] (Fin m → ℤ[G]))
    (hf : SimpleRows f) (bij : Function.Bijective f) :
    ∃ e : ((Fin a → ℤ[G]) × (Fin b → ℤ[G])) ≃ₗ[ℤ[G]] (Fin m → ℤ[G]),
      (∀ x y, e (x,y) = f (w (x,y))) ∧
      ∃ t : ((Fin a → ℤ[G]) × (Fin b → ℤ[G])) ≃ₗ[ℤ[G]] (Fin m → ℤ[G]),
        KernelSpec.Standard t ∧ SimpleRows (t.symm.trans e).toLinearMap := by
  have eq : m = n := Fin.equiv_iff_eq.mp ⟨hf.choose⟩
  subst m
  refine ⟨w.trans (LinearEquiv.ofBijective f bij),fun _ _ => rfl,w,hw,?_⟩
  convert hf using 1
  apply LinearMap.ext
  intro x
  change f (w (w.symm x)) = f x
  rw [LinearEquiv.apply_symm_apply]

private theorem stalkBijective (hc : Stalk C k) (hd : Stalk D k) (f : Map C D)
    (hf : SimpleMaps.torsion f 0) : Function.Bijective (f.app k) := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, k = i+1 := ⟨k-1,by omega⟩
  obtain ⟨g,⟨u,hu⟩,⟨v,hv⟩⟩ := (torsionExistsIff f).mp ⟨0,hf⟩
  have hl : Function.LeftInverse (g.app (i+1)) (f.app (i+1)) := by
    intro x
    have e := hu i x
    rw [hc.diff,hc.diff,map_zero,add_zero,add_zero] at e
    exact e.symm
  have hr : Function.RightInverse (g.app (i+1)) (f.app (i+1)) := by
    intro x
    have e := hv i x
    rw [hd.diff,hd.diff,map_zero,add_zero,add_zero] at e
    exact e.symm
  exact ⟨hl.injective,hr.surjective⟩

private theorem cancelComposite (f : Map C D) (g : Map D E) (tg : SimpleMaps.torsion g 0)
    (h : SimpleMaps.torsion (comp g f) 0) : SimpleMaps.torsion f 0 := by
  have ef := leftCancelEquivalence f g ((torsionExistsIff _).mp ⟨0,tg⟩)
    ((torsionExistsIff _).mp ⟨0,h⟩)
  obtain ⟨t,ht⟩ := (torsionExistsIff _).mpr ef
  have e := torsionUnique (chainCompositionProof _ _ _ _ ht tg) h
  rw [zero_add] at e
  exact e ▸ ht

private def connecting (S : KernelSpec.Seq A C B) (b : Map P B) (i : ℤ) :
    P.V (i+1) →ₗ[ℤ[G]] A.V i :=
  LinearMap.fst _ _ _ ∘ₗ (S.e i).symm.toLinearMap ∘ₗ C.d i ∘ₗ
    (S.e (i+1)).toLinearMap ∘ₗ LinearMap.inr _ _ _ ∘ₗ b.app (i+1)

private theorem compareBased (S : KernelSpec.Seq A C B) (hm : Stalk M k) (hq : Stalk Q k)
    (hp : Stalk P (k+1)) (a : Map A M) (c : Map C Q) (b : Map P B) (r : Map M A)
    (ta : SimpleMaps.torsion a 0) (tc : SimpleMaps.torsion c 0) (tb : SimpleMaps.torsion b 0)
    (s : Q.V k →ₗ[ℤ[G]] M.V k) (hs : ∀ y, (quotient S c r).app k (s y) = y) :
    ∃ (L : Chains G) (W : KernelSpec.Seq (prev P) L Q) (f : Map L M),
      Stalk L k ∧ SimpleMaps.torsion f 0 ∧
      ∀ x y, f.app k (W.e k (x,y)) = a.app k (connecting S b k x) + a.app k (r.app k (s y)) := by
  obtain ⟨L,T,W,V,q,hl,tq,bd,qe⟩ := standardSequence hp hq
  let u : ∀ i, Q.V i →ₗ[ℤ[G]] M.V i := fun i => if h : i = k then h.symm ▸ s else 0
  have uk : u k = s := by simp [u]
  let j := connecting S b
  have je (i : ℤ) x : S.e i (j i x,0) = C.d i (S.e (i+1) (0,b.app (i+1) x)) := by
    have e := S.proj i 0 (b.app (i+1) x)
    rw [b.comm,hp.diff,map_zero] at e
    apply (S.e i).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact Prod.ext rfl e.symm
  have dj (i : ℤ) x : A.d i (j (i+1) x) = 0 := by
    have e := S.inc i (j (i+1) x)
    rw [je,C.dd] at e
    exact congrArg Prod.fst ((S.e i).injective (e.symm.trans (map_zero _).symm))
  let l := fun i => ((j i).coprod (r.app i ∘ₗ u i)) ∘ₗ (W.e i).symm.toLinearMap
  have leq (i) x y : l i (W.e i (x,y)) = j i x + r.app i (u i y) := by
    change ((j i).coprod (r.app i ∘ₗ u i)) ((W.e i).symm (W.e i (x,y))) = _
    rw [LinearEquiv.symm_apply_apply];rfl
  have lc (i) x : A.d i (l (i+1) x) = l i (L.d i x) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (W.e (i+1)).surjective x
    rw [hl.diff,map_zero,leq,map_add,dj,r.comm,hm.diff,map_zero,add_zero]
  let g := fun i => (S.e i).toLinearMap ∘ₗ ((l i).prodMap (b.app i)) ∘ₗ (V.e i).symm.toLinearMap
  have ge (i) x y : g i (V.e i (x,y)) = S.e i (l i x,b.app i y) := by simp [g]
  have inc (i) x : g i (V.e i (x,0)) = S.e i (l i x,0) := by rw [ge,map_zero]
  have gc (i) v : C.d i (g (i+1) v) = g i (T.d i v) := by
    obtain ⟨⟨w,z⟩,rfl⟩ := (V.e (i+1)).surjective v
    obtain ⟨⟨x,y⟩,rfl⟩ := (W.e (i+1)).surjective w
    rw [bd,inc,leq,map_zero,map_zero,add_zero,je,ge]
    have sum (p : A.V (i+1)) : S.e (i+1) (p,b.app (i+1) z) =
        S.e (i+1) (p,0) + S.e (i+1) (0,b.app (i+1) z) := by rw [← map_add];simp
    rw [sum,map_add,S.inc,lc,hl.diff,map_zero,show S.e i (0,0) = 0 from map_zero _,zero_add]
  let F : Map T C := ⟨g,gc⟩
  have cmp : comp c F = q := by
    apply stalkEq hq
    intro v
    obtain ⟨⟨w,z⟩,rfl⟩ := (V.e k).surjective v
    obtain ⟨⟨x,y⟩,rfl⟩ := (W.e k).surjective w
    change c.app k (g k _) = _
    rw [qe,hp.zero k (by omega) z,inc,leq,uk]
    have sum (p v : A.V k) : S.e k (p+v,0) = S.e k (p,0) + S.e k (v,0) := by
      rw [← map_add];simp
    rw [sum,map_add,je,← c.comm,hq.diff,zero_add]
    exact hs y
  have tf := cancelComposite F c tc (cmp.symm ▸ tq)
  let R : Map L A := ⟨l,lc⟩
  have tr : SimpleMaps.torsion R 0 := by
    apply cancelRight V S R F b inc _ tf tb
    intro i x y
    change ((S.e i).symm (g i _)).2 = _
    rw [ge,LinearEquiv.symm_apply_apply]
  refine ⟨L,W,comp a R,hl,by simpa using chainCompositionProof R a 0 0 tr ta,?_⟩
  intro x y
  change a.app k (l k _) = _
  rw [leq,uk,map_add]


theorem compatibleProof : Compatible.{u} := by
  intro G _ A C B M Q P S k hm hq hp a c b r ta tc tb h₁ h₂
  refine ⟨sectionExists S hq hp a c b r tc tb h₁,?_⟩
  intro s hs
  obtain ⟨L,W,f,hl,tf,eq⟩ := compareBased S hm hq hp a c b r ta tc tb s hs
  obtain ⟨e,he,t,ht,hz⟩ := basisResult (W.e k) (W.basis k) (f.app k)
    (simpleStalk hl hm tf) (stalkBijective hl hm f tf)
  refine ⟨e,?_,t,ht,hz⟩
  intro x y
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, k = i+1 := ⟨k-1,by omega⟩
  obtain ⟨v,hv⟩ := h₂
  have ar := hv i (s y)
  rw [hm.diff,hm.diff,map_zero,add_zero,add_zero] at ar
  change s y = a.app _ (r.app _ (s y)) at ar
  exact (he x y).trans ((eq x y).trans (congrArg (_ + ·) ar.symm))

end IndexGeometry.TOP08.Preferred

