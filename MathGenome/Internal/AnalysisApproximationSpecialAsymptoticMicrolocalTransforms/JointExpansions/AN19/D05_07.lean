import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AnalyticFlatness
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.JetExtension
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D05_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_07
noncomputable section
open scoped TensorProduct
namespace JointExpansions.AN19.Change
open AlgebraicSpec ExtensionSpec JetExtension
set_option maxHeartbeats 1000000
section
variable {D S M N : Type} [Ring D] [Ring S] [AddCommGroup M] [Module D M]
  [AddCommGroup N] (e : D →+* S)

def unitM : M →+ AlgebraicSpec.extendLeft e M where
  toFun m := Submodule.Quotient.mk (Finsupp.single m 1)
  map_zero' := by
    have h : Finsupp.single ((0:M)+0) (1:S) - Finsupp.single 0 1 - Finsupp.single 0 1 ∈
        AlgebraicSpec.extensionRelations e M := Submodule.subset_span (.inl ⟨0,0,rfl⟩)
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    simpa using (AlgebraicSpec.extensionRelations e M).neg_mem h
  map_add' m l := by
    apply sub_eq_zero.mp
    rw [← sub_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.subset_span (.inl ⟨m,l,rfl⟩)

lemma singleM (m : M) (s : S) :
    (Submodule.Quotient.mk (Finsupp.single m s) : AlgebraicSpec.extendLeft e M) = s • unitM e m := by
  change _ = Submodule.Quotient.mk (s • Finsupp.single m 1)
  rw [Finsupp.smul_single,smul_eq_mul,mul_one]

lemma balanceM (a : D) (m : M) : unitM e (a • m) = e a • unitM e m := by
  rw [← singleM]
  apply sub_eq_zero.mp
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.subset_span (.inr ⟨a,m,rfl⟩)

lemma indM {p : AlgebraicSpec.extendLeft e M → Prop} (x : AlgebraicSpec.extendLeft e M) (z : p 0)
    (a : ∀ x y, p x → p y → p (x+y)) (s : ∀ (b : S) (m : M), p (b • unitM e m)) : p x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction x using Finsupp.induction_linear with
    | zero => exact z
    | add x y hx hy => exact a _ _ hx hy
    | single m b => rw [singleM]; exact s _ _

/-- Descend an additive balanced pairing through the defining relations of extension of scalars, allowing a noncommutative operator ring. -/
lemma descM (f : M → S →+ N) (ha : ∀ m l b, f (m+l) b = f m b + f l b)
    (hb : ∀ a m b, f (a • m) b = f m (b * e a)) :
    ∃ L : AlgebraicSpec.extendLeft e M →+ N, ∀ b m, L (b • unitM e m) = f m b := by
  let g := Finsupp.liftAddHom f
  have hs (m : M) (b t : S) : g (b • Finsupp.single m t) = f m (b*t) := by
    simp [g,Finsupp.smul_single]
  have h : (AlgebraicSpec.extensionRelations e M).toAddSubgroup ≤ g.ker := by
    intro x hx
    change x ∈ Submodule.span S _ at hx
    suffices ∀ b : S, g (b • x) = 0 by simpa using this 1
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rintro b
      rcases hx with (⟨m,l,rfl⟩|⟨a,m,rfl⟩) <;>
        simp only [smul_sub,map_sub,hs,mul_one,ha,hb] <;> abel
    | zero => simp
    | add x y _ _ hx hy => intro b; rw [smul_add,map_add,hx,hy,add_zero]
    | smul a x _ hx => intro b; rw [smul_smul,hx]
  refine ⟨QuotientAddGroup.lift _ g h, fun b m => ?_⟩
  rw [← singleM]
  change g (Finsupp.single m b) = _
  simp [g]
end
variable {A B : Type} [CommRing A] [CommRing B] (c : ℂ →+* A)
  (φ : A →+* B) (E : AlgebraicSpec.localOperators c →+* AlgebraicSpec.localOperators (φ.comp c))
  (sc : ∀ a P, E (scale c a P) = pureOp c φ E (φ a) P)
  (ft : filteredTensor c φ E)
  {M : Type} [AddCommGroup M] [Module (AlgebraicSpec.localOperators c) M]

lemma coeff_mul (a : A) (P : AlgebraicSpec.localOperators c) : coeff c a * P = scale c a P := rfl

include ft in
lemma opInd {p : AlgebraicSpec.localOperators (φ.comp c) → Prop} (k : ℤ) (Q) (hQ : Q ∈ AlgebraicSpec.localOrder (φ.comp c) k)
    (z : p 0) (a : ∀ x y, p x → p y → p (x+y)) (n : ∀ x, p x → p (-x))
    (s : ∀ b P, P ∈ AlgebraicSpec.localOrder c k → p (pureOp c φ E b P)) : p Q := by
  rw [ft.2.2] at hQ
  exact AddSubgroup.closure_induction (fun x ⟨b,P,h,e⟩ => e.symm ▸ s b P h) z
    (fun x y _ _ => a x y) (fun x _ => n x) hQ

include sc ft in
/-- Use the right operator action to descend the inverse on b ⊗ P acting on m to b ⊗ (P • m). -/
lemma base (M : Type) [AddCommGroup M] [Module (AlgebraicSpec.localOperators c) M] :
    letI := φ.toAlgebra
    letI := Module.compHom M (coeff c)
    ∃ T : B ⊗[A] M ≃+ AlgebraicSpec.extendLeft E M, ∀ b m, T (b ⊗ₜ[A] m) = pureM c φ E b m := by
  let := φ.toAlgebra
  let := Module.compHom M (coeff c)
  let f : B →+ M →+ AlgebraicSpec.extendLeft E M := AddMonoidHom.mk'
    (fun b => AddMonoidHom.mk' (fun m => coeff (φ.comp c) b • unitM E m)
      (by intros; rw [map_add,smul_add]))
    (by intros; ext m; exact (congrArg (· • unitM E m) (map_add (coeff _) _ _)).trans (add_smul _ _ _))
  have hf (a : A) (b : B) (m : M) : f (a • b) m = f b (a • m) := by
    change coeff (φ.comp c) (φ a * b) • unitM E m = coeff (φ.comp c) b • unitM E (coeff c a • m)
    have h : E (coeff c a) = coeff (φ.comp c) (φ a) := by
      unfold coeff
      change E (scale c a 1) = scale _ _ 1
      rw [sc,pureOp,map_one]
    rw [balanceM,h,mul_comm,map_mul,mul_smul]
  let T := TensorProduct.liftAddHom f hf
  have H (m : M) : ∃ L : AlgebraicSpec.localOperators (φ.comp c) →+ B ⊗[A] M,
      ∀ b P, L (pureOp c φ E b P) = b ⊗ₜ[A] (P • m) := by
    let g : B →+ AlgebraicSpec.localOperators c →+ B ⊗[A] M := AddMonoidHom.mk'
      (fun b => AddMonoidHom.mk' (fun P => b ⊗ₜ[A] (P • m))
        (by intros; rw [add_smul,TensorProduct.tmul_add]))
      (by intros; ext P; exact TensorProduct.add_tmul _ _ _)
    apply (ft.1 _ g ?_).exists
    intro b a P
    change (b * φ a) ⊗ₜ[A] (P • m) = b ⊗ₜ[A] (scale c a P • m)
    rw [mul_comm,← coeff_mul,mul_smul]
    exact TensorProduct.smul_tmul a b (P • m)
  choose L hL using H
  have extL (u v : AlgebraicSpec.localOperators (φ.comp c) →+ B ⊗[A] M)
      (h : ∀ b P, u (pureOp c φ E b P) = v (pureOp c φ E b P)) : u = v := by
    apply AddMonoidHom.ext; intro Q
    obtain ⟨k,hk⟩ := exhaust _ Q
    refine opInd c φ E ft (p := fun Q => u Q = v Q) k Q hk ?_ ?_ ?_ (fun b P _ => h b P)
    · simp
    · intro x y hx hy; rw [map_add,map_add,hx,hy]
    · intro x hx; rw [map_neg,map_neg,hx]
  obtain ⟨U,hU⟩ := descM E L (by
    intro m l b
    have e : L (m+l) = L m + L l := extL _ _ (by
      intro t P; rw [AddMonoidHom.add_apply,hL,hL,hL,smul_add,TensorProduct.tmul_add])
    rw [e]; rfl) (by
    intro a m b
    have e : L (a • m) = (L m).comp (AddMonoid.End.mulRight (E a)) := extL _ _ (by
      intro t P
      change _ = L m (pureOp c φ E t P * E a)
      rw [← ft.2.1,hL,hL,mul_smul])
    rw [e]; rfl)
  have ht (b : B) (m : M) : T (b ⊗ₜ[A] m) = coeff (φ.comp c) b • unitM E m := rfl
  refine ⟨AddEquiv.mk' ⟨T,U,?_,?_⟩ (map_add T),fun _ _ => rfl⟩
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul b m =>
      rw [ht,hU]
      have e := hL m b 1
      rw [one_smul,pureOp,map_one] at e
      exact e
  · intro x
    refine indM E (p := fun y => T (U y) = y) x (by simp) (by intros; simp_all only [map_add]) ?_
    intro Q m
    rw [hU]
    obtain ⟨k,hk⟩ := exhaust _ Q
    refine opInd c φ E ft (p := fun Q => T (L m Q) = Q • unitM E m) k Q hk (by simp) ?_ ?_ ?_
    · intro x y hx hy; rw [map_add,map_add,add_smul,hx,hy]
    · intro x hx; rw [map_neg,map_neg,neg_smul,hx]
    · intro b P _
      rw [hL,ht,balanceM,← mul_smul,coeff_mul]; rfl

section
variable {D S L N : Type} [Ring D] [Ring S] [AddCommGroup L] [Module D L]
  [AddCommGroup N] [Module D N] (e : D →+* S)
lemma induce (f : L →ₗ[D] N) : ∃ F : AlgebraicSpec.extendLeft e L →ₗ[S] AlgebraicSpec.extendLeft e N,
    ∀ m, F (unitM e m) = unitM e (f m) := by
  let g : L → S →+ AlgebraicSpec.extendLeft e N := fun m =>
    AddMonoidHom.mk' (fun b => b • unitM e (f m)) (fun x y => add_smul x y _)
  obtain ⟨T,hT⟩ := descM e g (by
    intros; simp [g,smul_add]) (by intros; simp [g,balanceM,mul_smul])
  have t (b : S) (m : L) : T (b • unitM e m) = b • unitM e (f m) := hT _ _
  have lin (b : S) (x : AlgebraicSpec.extendLeft e L) : T (b • x) = b • T x := by
    refine indM e (p := fun y => T (b • y) = b • T y) x (by simp) ?_ ?_
    · intro y z hy hz; rw [smul_add,map_add,hy,hz,map_add,smul_add]
    · intro a m; rw [← mul_smul,t,t,mul_smul]
  refine ⟨⟨T,lin⟩,fun m => ?_⟩
  simpa using t 1 m
end

include sc ft in
lemma exactBase (flat : RingHom.Flat φ) : exactChange c φ E := by
  intro L M N _ _ _ _ _ _ f g h
  obtain ⟨F,hF⟩ := induce E f
  obtain ⟨G,hG⟩ := induce E g
  refine ⟨F,G,hF,hG,?_⟩
  let := φ.toAlgebra
  let : Module.Flat A B := flat
  let := Module.compHom L (coeff c)
  let := Module.compHom M (coeff c)
  let := Module.compHom N (coeff c)
  let u : L →ₗ[A] M := ⟨f.toAddMonoidHom,fun a l => f.map_smul (coeff c a) l⟩
  let w : M →ₗ[A] N := ⟨g.toAddMonoidHom,fun a m => g.map_smul (coeff c a) m⟩
  have ex := Module.Flat.lTensor_exact B (f := u) (g := w) h
  obtain ⟨X,hX⟩ := base c φ E sc ft L
  obtain ⟨Y,hY⟩ := base c φ E sc ft M
  obtain ⟨Z,hZ⟩ := base c φ E sc ft N
  have a (x) : F (X x) = Y (u.lTensor B x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul b l =>
      rw [hX,LinearMap.lTensor_tmul,hY,pureM,pureM,map_smul]
      exact congrArg (_ • ·) (hF l)
  have b (y) : G (Y y) = Z (w.lTensor B y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul b m =>
      rw [hY,LinearMap.lTensor_tmul,hZ,pureM,pureM,map_smul]
      exact congrArg (_ • ·) (hG m)
  intro m
  obtain ⟨y,rfl⟩ := Y.surjective m
  rw [b,map_eq_zero_iff _ Z.injective,ex]
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨X x,a x⟩
  · rintro ⟨l,hl⟩
    obtain ⟨x,rfl⟩ := X.surjective l
    exact ⟨x,Y.injective ((a x).symm.trans hl)⟩

variable (F : ℤ → AddSubgroup M)

lemma negOrder (k : ℤ) (h : k < 0) (P) (hp : P ∈ AlgebraicSpec.localOrder c k) : P = 0 := by
  change P.val ∈ OperatorSpec.below (k+1).toNat at hp
  rw [show (k+1).toNat = 0 by omega] at hp
  exact Subtype.ext hp

lemma orderCalc (k l : ℤ) (P Q) (hp : P ∈ AlgebraicSpec.localOrder c k) (hq : Q ∈ AlgebraicSpec.localOrder c l) :
    P*Q ∈ AlgebraicSpec.localOrder c (k+l) ∧ P*Q-Q*P ∈ AlgebraicSpec.localOrder c (k+l-1) := by
  by_cases a : k < 0
  · rw [negOrder c k a P hp]; simp
  by_cases b : l < 0
  · rw [negOrder c l b Q hq]; simp
  have u := OperatorSpec.below_product (k+1).toNat (l+1).toNat (P := P.val) (Q := Q.val) hp hq
  have v := Symbols.dropAux (R := A) mul_comm (k+1).toNat (l+1).toNat P.val Q.val hp hq
  rw [show (k+1).toNat + (l+1).toNat - 1 = (k+l+1).toNat by omega] at u
  rw [show (k+1).toNat + (l+1).toNat - 2 = (k+l-1+1).toNat by omega] at v
  exact ⟨u,v⟩

lemma orderOne : (1 : AlgebraicSpec.localOperators c) ∈ AlgebraicSpec.localOrder c 0 := by
  change (1 : AddMonoid.End A) ∈ OperatorSpec.below 1
  intro a
  change (1 : AddMonoid.End A) * _ - _ * 1 = 0
  rw [one_mul,mul_one,sub_self]

lemma unitPiece (k : ℤ) (m : M) (hm : m ∈ F k) :
    unitM E m ∈ piece c φ E F k :=
  AddSubgroup.subset_closure ⟨0,1,m,orderOne _,by simpa, (one_smul _ _).symm⟩

lemma applyPiece : compatible (φ.comp c) (piece c φ E F) := by
  intro k d P hp x hx
  induction hx using AddSubgroup.closure_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [smul_neg]; exact AddSubgroup.neg_mem _ hx
  | mem x hx =>
    obtain ⟨l,Q,m,hq,hm,rfl⟩ := hx
    exact AddSubgroup.subset_closure ⟨d+l,P*Q,m,(orderCalc _ _ _ _ _ hp hq).1,
      by rwa [show k+d-(d+l) = k-l by omega],(mul_smul _ _ _).symm⟩

lemma applyCoeff (h : compatible c F) (k : ℤ) (a : A) (m : M) (hm : m ∈ F k) :
    coeff c a • m ∈ F k := by
  simpa only [add_zero] using h k 0 (coeff c a) (scale_mem c 0 1 a (orderOne c)) m hm

lemma purePiece (k : ℤ) (b : B) (m : M) (hm : m ∈ F k) :
    pureM c φ E b m ∈ piece c φ E F k :=
  applyCoeff _ _ (applyPiece c φ E F) k b _ (unitPiece c φ E F k m hm)

include ft in
lemma pieceInd (hc : compatible c F) (k : ℤ) (x) (hx : x ∈ piece c φ E F k)
    {p : AlgebraicSpec.extendLeft E M → Prop} (z : p 0) (a : ∀ x y, p x → p y → p (x+y))
    (n : ∀ x, p x → p (-x)) (s : ∀ b m, m ∈ F k → p (pureM c φ E b m)) : p x := by
  induction hx using AddSubgroup.closure_induction with
  | zero => exact z
  | add x y _ _ hx hy => exact a x y hx hy
  | neg x _ hx => exact n x hx
  | mem x hx =>
    obtain ⟨d,Q,m,hq,hm,rfl⟩ := hx
    refine opInd c φ E ft (p := fun Q => p (Q • unitM E m)) d Q hq
      (by simpa) (fun x y hx hy => by rw [add_smul]; exact a _ _ hx hy)
      (fun x hx => by rw [neg_smul]; exact n _ hx) ?_
    intro b P hp
    have r := s b (P • m) (by simpa using hc _ _ P hp m hm)
    change p (coeff (φ.comp c) b • unitM E (P • m)) at r
    rw [balanceM,← mul_smul] at r
    exact r

variable (he : ∀ k P, P ∈ AlgebraicSpec.localOrder c k → E P ∈ AlgebraicSpec.localOrder (φ.comp c) k)
include ft he in
lemma goodBase (h : good c F) : good (φ.comp c) (piece c φ E F) := by
  obtain ⟨mono,⟨l,hl⟩,ex,hc,r,d,s,hs,genS⟩ := h
  let G := piece c φ E F
  have mon : Monotone G := by
    intro i j hij x hx
    exact pieceInd c φ E ft F hc i x hx (p := fun x => x ∈ G j) (G j).zero_mem
      (fun _ _ => (G j).add_mem) (fun _ => (G j).neg_mem)
      (fun b m hm => purePiece c φ E F j b m (mono (by exact hij) hm))
  refine ⟨mon,⟨l,?_⟩,?_,applyPiece c φ E F,r,d,fun j => unitM E (s j),
    fun j => unitPiece c φ E F _ _ (hs j),?_⟩
  · apply eq_bot_iff.mpr
    intro x hx
    refine pieceInd c φ E ft F hc l x hx (p := fun y => y = 0) rfl
      (by intros; simp_all only [add_zero]) (by intros; simp_all only [neg_zero]) ?_
    intro b m hm
    rw [hl,AddSubgroup.mem_bot] at hm
    change coeff (φ.comp c) b • unitM E m = 0
    rw [hm,map_zero,smul_zero]
  · intro x
    refine indM E (p := fun x => ∃ k, x ∈ G k) x ⟨0,(G 0).zero_mem⟩ ?_ ?_
    · rintro x y ⟨i,hi⟩ ⟨j,hj⟩
      exact ⟨max i j, (G _).add_mem (mon (le_max_left _ _) hi) (mon (le_max_right _ _) hj)⟩
    · intro Q m
      obtain ⟨k,hk⟩ := exhaust _ Q
      obtain ⟨i,hi⟩ := ex m
      exact ⟨_,applyPiece c φ E F i k Q hk _ (unitPiece c φ E F i m hi)⟩
  · intro k x hx
    let t := fun j => unitM E (s j)
    let R := fun y : AlgebraicSpec.extendLeft E M => ∃ a : Fin r → AlgebraicSpec.localOperators (φ.comp c),
      (∀ j, a j ∈ AlgebraicSpec.localOrder (φ.comp c) (k-d j)) ∧ y - ∑ j, a j • t j ∈ G (k-1)
    refine pieceInd c φ E ft F hc k x hx (p := R) ?_ ?_ ?_ ?_
    · exact ⟨0,fun j => AddSubgroup.zero_mem _,by simp⟩
    · rintro x y ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
      refine ⟨fun j => a j + b j,fun j => AddSubgroup.add_mem _ (ha j) (hb j),?_⟩
      simp only [add_smul,Finset.sum_add_distrib,add_sub_add_comm]
      exact AddSubgroup.add_mem _ ea eb
    · rintro x ⟨a,ha,ea⟩
      refine ⟨fun j => -a j,fun j => AddSubgroup.neg_mem _ (ha j),?_⟩
      simp only [neg_smul,Finset.sum_neg_distrib,← neg_sub']
      exact AddSubgroup.neg_mem _ ea
    · intro b m hm
      obtain ⟨a,ha,ea⟩ := genS k m hm
      refine ⟨fun j => pureOp c φ E b (a j),fun j => scale_mem _ _ _ b (he _ _ (ha j)),?_⟩
      have w := purePiece c φ E F (k-1) b _ ea
      change coeff (φ.comp c) b • unitM E (m - ∑ j, a j • s j) ∈ _ at w
      simp only [map_sub,map_sum,balanceM,smul_sub,Finset.smul_sum,← mul_smul] at w
      exact w

def subF (hc : compatible c F) (k : ℤ) :
    letI := Module.compHom M (coeff c)
    Submodule A M :=
  let := Module.compHom M (coeff c)
  { (F k) with smul_mem' := fun a {m} hm => applyCoeff c F hc k a m hm }

section
variable (hc : compatible c F)
include ft in
lemma pieceRange :
    letI := φ.toAlgebra
    letI := Module.compHom M (coeff c)
    ∀ T : B ⊗[A] M ≃+ AlgebraicSpec.extendLeft E M,
    (∀ b m, T (b ⊗ₜ[A] m) = pureM c φ E b m) →
    ∀ k x, x ∈ piece c φ E F k ↔ ∃ y, T ((subF c F hc k).subtype.lTensor B y) = x := by
  let := φ.toAlgebra
  let := Module.compHom M (coeff c)
  intro T hT k x
  let i := (subF c F hc k).subtype.lTensor B
  constructor
  · intro hx
    refine pieceInd c φ E ft F hc k x hx (p := fun x => ∃ y, T (i y) = x)
      ⟨0,by simp⟩ ?_ ?_ ?_
    · rintro x y ⟨u,rfl⟩ ⟨v,rfl⟩; exact ⟨u+v,by simp⟩
    · rintro x ⟨u,rfl⟩; exact ⟨-u,by simp⟩
    · intro b m hm; exact ⟨b ⊗ₜ[A] (⟨m,hm⟩ : subF c F hc k),hT b m⟩
  · rintro ⟨y,rfl⟩
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add]; exact AddSubgroup.add_mem _ hx hy
    | tmul b m => rw [LinearMap.lTensor_tmul,hT]; exact purePiece c φ E F k b m.val m.property

include ft in
lemma pieceZero (flat : RingHom.Flat φ) :
    letI := φ.toAlgebra
    letI := Module.compHom M (coeff c)
    ∀ T : B ⊗[A] M ≃+ AlgebraicSpec.extendLeft E M,
    (∀ b m, T (b ⊗ₜ[A] m) = pureM c φ E b m) →
    ∀ k y, T y ∈ piece c φ E F k ↔ (subF c F hc k).mkQ.lTensor B y = 0 := by
  let := φ.toAlgebra
  let : Module.Flat A B := flat
  let := Module.compHom M (coeff c)
  intro T hT k y
  rw [pieceRange c φ E ft F hc T hT,
    Module.Flat.lTensor_exact B (LinearMap.exact_subtype_mkQ (subF c F hc k)) y]
  simp only [T.injective.eq_iff,Set.mem_range]
end

include sc ft in
lemma gradedBase (flat : RingHom.Flat φ) (hc : compatible c F) :
    filteredChange c φ E F := by
  let := φ.toAlgebra
  let : Module.Flat A B := flat
  let := Module.compHom M (coeff c)
  obtain ⟨T,hT⟩ := base c φ E sc ft M
  let U := subF c F hc
  refine ⟨T,hT,U,fun _ => rfl,fun k =>
    ⟨Module.Flat.lTensor_preserves_injective_linearMap _ (U k).subtype_injective,
      pieceRange c φ E ft F hc T hT k,?_,LinearMap.lTensor_surjective B (Submodule.mkQ_surjective _)⟩⟩
  intro y
  let V := (U (k-1)).comap (U k).subtype
  let g := (U (k-1)).mkQ.comp (U k).subtype
  have ex : Function.Exact V.subtype g := by
    intro x
    change (U (k-1)).mkQ x.val = 0 ↔ ∃ z : V, z.val = x
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.property⟩
  rw [pieceZero c φ E ft F hc flat T hT]
  rw [← LinearMap.lTensor_comp_apply]
  change g.lTensor B y = 0 ↔ V.mkQ.lTensor B y = 0
  rw [Module.Flat.lTensor_exact B ex y,Module.Flat.lTensor_exact B (LinearMap.exact_subtype_mkQ V) y]

/-- A functional vanishing on pure tensors from a finite intersection of kernels vanishes on the intersection of the extended kernels. Each induction step uses flatness for one kernel. -/
lemma finiteTest {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {ι : Type} (N : ι → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (t : Finset ι) {V : Type} [AddCommGroup V] [Module R V]
    (f : ∀ i, V →ₗ[R] N i) (W : S ⊗[R] V →+ ℂ)
    (w : ∀ b v, (∀ i ∈ t, f i v = 0) → W (b ⊗ₜ[R] v) = 0)
    (y : S ⊗[R] V) (hy : ∀ i ∈ t, (f i).lTensor S y = 0) : W y = 0 := by
  classical
  induction t using Finset.induction_on generalizing V with
  | empty =>
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul b v => exact w b v (by simp)
    | add x y hx hy => rw [map_add,hx,hy,add_zero]
  | @insert j t hj ih =>
    let i := (f j).ker.subtype
    obtain ⟨z,rfl⟩ := (Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map (f j)) y).mp
      (hy j (Finset.mem_insert_self _ _))
    refine ih (V := (f j).ker) (fun l => (f l).comp i)
      (W.comp (i.lTensor S).toAddMonoidHom) ?_ z ?_
    · intro b v hv
      apply w b (i v)
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl|hl
      · exact v.property
      · exact hv l hl
    · intro l hl
      rw [LinearMap.lTensor_comp_apply]
      exact hy l (Finset.mem_insert_of_mem hl)

lemma recover {N : Type} [AddCommGroup N] (H : AddSubgroup N) {x y : N} (hy : y ∈ H) (h : x-y ∈ H) : x ∈ H := by
  simpa only [sub_add_cancel] using H.add_mem h hy

/-- Moving the operator past a coefficient of a graded generator costs one order. Hence testing the generators suffices. -/
lemma killsOfGenerators (hc : compatible c F) (d : ℕ) (P) (hp : P ∈ AlgebraicSpec.localOrder c d)
    {r : ℕ} (l : Fin r → ℤ) (s : Fin r → M)
    (hg : ∀ k, ∀ m ∈ F k, ∃ a : Fin r → AlgebraicSpec.localOperators c,
      (∀ j, a j ∈ AlgebraicSpec.localOrder c (k - l j)) ∧ m - ∑ j, a j • s j ∈ F (k-1))
    (hs : ∀ j, s j ∈ F (l j)) (h : ∀ j, P • s j ∈ F (l j+d-1)) : kills c F d P := by
  intro k m hm
  obtain ⟨a,ha,ea⟩ := hg k m hm
  have w := hc _ _ P hp _ ea
  rw [show k-1+(d:ℤ) = k+d-1 by omega,smul_sub,Finset.smul_sum] at w
  refine recover _ ?_ w
  apply AddSubgroup.sum_mem
  intro j _
  have u := hc _ _ _ (ha j) _ (h j)
  have v := hc _ _ _ (orderCalc c _ _ _ _ hp (ha j)).2 _ (hs j)
  rw [show l j + (d:ℤ) - 1 + (k-l j) = k+d-1 by omega] at u
  rw [show l j + ((d:ℤ)+(k-l j)-1) = k+d-1 by omega,sub_smul,mul_smul,mul_smul] at v
  exact recover _ u v

include ft he in
lemma pushKills (hc : compatible c F) (d : ℕ) (P) (hp : P ∈ AlgebraicSpec.localOrder c d)
    (h : kills c F d P) : kills (φ.comp c) (piece c φ E F) d (E P) := by
  intro k x hx
  let G := piece c φ E F
  refine pieceInd c φ E ft F hc k x hx (p := fun y => E P • y ∈ G (k+d-1)) (by simp)
    (by intro x y hx hy; rw [smul_add]; exact AddSubgroup.add_mem _ hx hy)
    (by intro x hx; rw [smul_neg]; exact AddSubgroup.neg_mem _ hx) ?_
  intro b m hm
  let Q := coeff (φ.comp c) b
  have hq : Q ∈ AlgebraicSpec.localOrder (φ.comp c) 0 := scale_mem _ _ _ _ (orderOne _)
  have r := applyPiece c φ E F k _ _ (orderCalc _ _ _ _ _ (he _ _ hp) hq).2 _
    (unitPiece c φ E F k m hm)
  rw [show k+((d:ℤ)+0-1) = k+d-1 by omega,sub_smul,mul_smul,mul_smul,← balanceM] at r
  exact recover _ (purePiece c φ E F _ b _ (h k m hm)) r

include sc ft in
lemma orderLift (d : ℕ) (Q) (hq : Q ∈ AlgebraicSpec.localOrder (φ.comp c) d) :
    letI := φ.toAlgebra
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module A V) (j : V →+ AlgebraicSpec.localOperators c)
      (L : B ⊗[A] V →+ AlgebraicSpec.localOperators (φ.comp c)),
      (∀ v, j v ∈ AlgebraicSpec.localOrder c d) ∧ (∀ a v, j (a • v) = scale c a (j v)) ∧
      (∀ b v, L (b ⊗ₜ[A] v) = pureOp c φ E b (j v)) ∧ ∃ y, L y = Q := by
  let := φ.toAlgebra
  let := Module.compHom (AlgebraicSpec.localOperators c) (coeff c)
  let V : Submodule A (AlgebraicSpec.localOperators c) :=
    { (AlgebraicSpec.localOrder c d) with smul_mem' := fun a {P} h => scale_mem c _ _ a h }
  let j := V.subtype.toAddMonoidHom
  let g : B →+ V →+ AlgebraicSpec.localOperators (φ.comp c) := AddMonoidHom.mk'
    (fun b => AddMonoidHom.mk' (fun v => coeff (φ.comp c) b * E (j v))
      (by intros; rw [map_add,map_add,mul_add]))
    (by intro b t; apply AddMonoidHom.ext; intro v
        exact (congrArg (· * E (j v)) (map_add (coeff (φ.comp c)) b t)).trans (add_mul _ _ _))
  have bal (a : A) (b : B) (v : V) : g (a • b) v = g b (a • v) := by
    change coeff (φ.comp c) (φ a * b) * E (j v) =
      coeff (φ.comp c) b * E (scale c a (j v))
    rw [sc,mul_comm (φ a),map_mul,mul_assoc]; rfl
  let L := TensorProduct.liftAddHom g bal
  refine ⟨V,inferInstance,inferInstance,j,L,fun v => v.property,fun _ _ => rfl,
    fun _ _ => rfl,?_⟩
  refine opInd c φ E ft (p := fun Q => ∃ y, L y = Q) d Q hq ⟨0,map_zero _⟩ ?_ ?_ ?_
  · rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,map_add _ _ _⟩
  · rintro x ⟨a,rfl⟩; exact ⟨-a,map_neg _ _⟩
  · intro b P hp; exact ⟨b ⊗ₜ[A] (⟨P,hp⟩ : V),rfl⟩

variable (act : ∀ P a, (E P).val (φ a) = φ (P.val a))

include sc ft he act in
/-- For an analytic annihilator lift Q, write Q as a tensor of bounded algebraic operators. The tests are action on each graded generator modulo the preceding piece. Apply finiteTest to evaluation of the symbol. -/
lemma charBase (flat : RingHom.Flat φ) (v : B →+* ℂ) (h : good c F) (u : A) :
    characteristic c F (v.comp φ) u ↔ characteristic (φ.comp c) (piece c φ E F) v (φ u) := by
  obtain ⟨_,_,_,hc,r,l,s,hs,hg⟩ := h
  constructor
  · intro H d Q hq hkill
    letI := φ.toAlgebra
    letI : Module.Flat A B := flat
    letI := Module.compHom M (coeff c)
    obtain ⟨T,hT⟩ := base c φ E sc ft M
    obtain ⟨V,va,vm,j,L,hj,sm,hl,y,rfl⟩ := orderLift c φ E sc ft d Q hq
    let W : B ⊗[A] V →+ ℂ := AddMonoidHom.mk' (fun x => v ((L x).val (φ u ^ d))) (by
      intro x y
      rw [map_add]
      exact map_add v _ _)
    let U := fun i => subF c F hc (l i+d-1)
    let g : Fin r → V →ₗ[A] M := fun i =>
      { toFun := fun x => j x • s i
        map_add' := by intro x y; rw [map_add,add_smul]
        map_smul' := by
          intro a x
          rw [sm,← coeff_mul,mul_smul]
          rfl }
    let f := fun i => (U i).mkQ.comp (g i)
    refine finiteTest (R := A) (S := B) (fun i => M ⧸ U i) Finset.univ f W ?_ y ?_
    · intro b x hx
      have kill : kills c F d (j x) := by
        refine killsOfGenerators c F hc d _ (hj x) l s hg hs ?_
        intro i
        have e : (U i).mkQ (j x • s i) = 0 := hx i (Finset.mem_univ _)
        exact (Submodule.Quotient.mk_eq_zero _).mp e
      have z : v (φ ((j x).val (u^d))) = 0 := H d (j x) (hj x) kill
      change v ((L (b ⊗ₜ[A] x)).val (φ u ^ d)) = 0
      rw [hl,← map_pow]
      change v (b * (E (j x)).val (φ (u^d))) = 0
      rw [act,map_mul,z,mul_zero]
    · intro i _
      have eq (z) : T ((g i).lTensor B z) = L z • unitM E (s i) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,add_smul]
        | tmul b x =>
          rw [LinearMap.lTensor_tmul,hT,hl]
          change coeff (φ.comp c) b • unitM E (j x • s i) = _
          rw [balanceM,← mul_smul]; rfl
      unfold f
      rw [LinearMap.lTensor_comp_apply]
      apply (pieceZero c φ E ft F hc flat T hT (l i+d-1) _).mp
      rw [eq]
      exact hkill _ _ (unitPiece c φ E F _ _ (hs i))
  · intro H d P hp hk
    have e := H d (E P) (he _ _ hp) (pushKills c φ E ft F he hc d P hp hk)
    rw [← map_pow,act] at e
    exact e

include sc ft he act in
lemma comparisonResult (flat : RingHom.Flat φ) (v : B →+* ℂ) : result c φ E v := by
  refine ⟨exactBase c φ E sc ft flat,?_⟩
  intro M _ _ F h
  refine ⟨goodBase c φ E ft F he h,gradedBase c φ E sc ft F flat h.2.2.2.1,
    ?_,?_⟩
  · intro k d P hp m hm b
    have r := applyPiece c φ E F k _ _
      (orderCalc _ _ _ _ _ (he _ _ hp) (show coeff (φ.comp c) b ∈ AlgebraicSpec.localOrder (φ.comp c) 0 from
        scale_mem _ _ _ _ (orderOne _))).2 _ (unitPiece c φ E F k m hm)
    rw [show k+(d+0-1) = k+d-1 by omega,sub_smul,mul_smul,mul_smul,← balanceM] at r
    exact r
  · intro m z
    ext ζ
    have a := charBase c φ E sc ft F he act flat v h (∑ i, c (ζ i) * z i)
    rw [map_sum] at a
    simp only [map_mul] at a
    exact a

end JointExpansions.AN19.Change

namespace JointExpansions.AN19
open Change FourVolumes.AN05

private theorem residue {n : ℕ} (p : AlgebraicSpec.affinePoint n) :
    ∃ v : AlgebraicSpec.analyticLocal p →+* ℂ,
      ∀ b, v (Ideal.Quotient.mk _ b) = germValue 0 b := by
  have le : (AlgebraicSpec.localEquations p).map (AlgebraicSpec.ambientComparison p.1) ≤
      RingHom.ker (germValue 0) := by
    rw [← Parameters.comparison_max p]
    exact Ideal.map_mono (Parameters.equations_le p)
  exact ⟨Ideal.Quotient.lift _ (germValue 0) (fun _ h => le h),fun _ => rfl⟩

set_option maxHeartbeats 5000000 in
theorem analytificationComparison : Change.analytificationType := by
  intro n p hp
  refine (jetExtension p hp).elim fun m hm => hm.elim fun r hr =>
    hr.elim fun e he => he.elim fun g hg => ?_
  refine hg.2.2.2.2.elim fun E hE => ?_
  refine (residue p).elim fun v hv => ⟨E,v,hv,?_⟩
  apply comparisonResult
  · exact hE.choose_spec.2.2.1
  · exact hE.choose_spec.2.2.2
  · exact E.property.2
  · exact E.property.1
  · exact analyticFlatness p hp

end JointExpansions.AN19
