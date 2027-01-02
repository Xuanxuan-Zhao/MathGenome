import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result5_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.FredholmBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Fredholm
import Mathlib.Analysis.Convex.PartitionOfUnity

noncomputable section
namespace IndexGeometry.TOP05.FamilyIndex
open ExpandedFA.Fredholm FredholmBundle BundleKSpec BundleGroup
open scoped unitInterval
universe u v w z t
set_option maxHeartbeats 1200000
variable {X : Type u} [TopologicalSpace X]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Z : Type*} [TopologicalSpace Z]

lemma kernelGood {D : X → E →L[ℂ] F} (B : FredholmBundle.KernelBundle D)
    (x : Z → X) (hx : Continuous x) (a : ∀ z, B.bundle.Fiber (x z)) :
    Good B.bundle x a ↔ Continuous (fun z => (B.equiv (x z) (a z)).val) := by
  unfold Good
  rw [B.embedding.continuous_iff]
  exact ⟨fun h => h.snd, fun h => hx.prodMk h⟩

def coords (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A] :
    (Fin (Module.finrank ℂ A) → ℂ) ≃L[ℂ] A :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

section
variable [CompactSpace X] [T2Space X]
lemma select {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (s : X → Set A)
    (hs : ∀ x r, r ∈ s x → ∀ q, q ∈ s x → ∀ a b : ℂ, a + b = 1 → a • r + b • q ∈ s x)
    (h : ∀ x, ∃ U ∈ nhds x, ∃ g : X → A, ContinuousOn g U ∧ ∀ y ∈ U, g y ∈ s y) :
    ∃ g : C(X,A), ∀ x, g x ∈ s x := by
  let _ := NormedSpace.restrictScalars ℝ ℂ A
  refine exists_continuous_forall_mem_convex_of_local (t := s) ?_ h
  intro x r hr q hq a b _ _ hab
  exact hs x r hr q hq (algebraMap ℝ ℂ a) (algebraMap ℝ ℂ b) (by rw [← map_add, hab, map_one])
lemma split {T : X → E →L[ℂ] F} {V : Submodule ℂ F}
    (h : ∀ a : X, ∃ U : Set X, IsOpen U ∧ a ∈ U ∧
      ∃ R : X → (F →L[ℂ] (E × V)), ContinuousOn R U ∧
        ∀ x ∈ U, Function.RightInverse (R x) (augment (T x) V)) :
    ∃ R : C(X,F →L[ℂ] (E × V)), ∀ x, Function.RightInverse (R x) (augment (T x) V) := by
  apply select (fun x => {r : F →L[ℂ] (E × V) | Function.RightInverse r (augment (T x) V)})
  · intro x r hr s hs a b hab y
    change augment (T x) V (a • r y + b • s y) = y
    rw [map_add, map_smul, map_smul, hr y, hs y, ← add_smul, hab, one_smul]
  · intro x
    obtain ⟨U,ho,hx,g,hg,he⟩ := h x
    exact ⟨U,ho.mem_nhds hx,g,hg,he⟩
end

theorem point : Spec.point := by
  intro X _ _ _ E _ _ _ F _ _ _ T ht hf k hk x
  obtain ⟨V,hv,hs,B,rfl⟩ := hk
  rw [map_sub]
  change ((B.bundle.rank x : ℤ) - 0) - ((Module.finrank ℂ V : ℤ) - 0) = _
  rw [sub_zero, sub_zero, B.rank_eq]
  exact (pointIndex (T x) (hf x) V (hs x)).2

theorem natural : Spec.natural := by
  intro X _ _ _ E _ _ _ F _ _ _ T ht hf Y _ _ _ f p hp k hk
  obtain ⟨V,hv,hs,B,rfl⟩ := hk
  obtain ⟨D⟩ := (kernels (T ∘ f) (ht.comp f.continuous) (fun y => hf (f y))
    V hv (fun y => hs (f y))).1
  refine ⟨V,hv,fun y => hs (f y),D,?_⟩
  rw [map_sub,hp,hp]
  congr 1
  · apply BundleK.ofBundle_iso
    apply isoOf (fun y => (B.equiv (f y)).trans (D.equiv y).symm)
    intro Z _ x hx a
    refine (pulled B.bundle f x hx a).trans ?_
    erw [kernelGood B _ (f.continuous.comp hx),kernelGood D _ hx]
    exact iff_of_eq (congrArg Continuous (funext fun z => congrArg Subtype.val
      ((D.equiv (x z)).apply_symm_apply (B.equiv (f (x z)) (a z))).symm))
  · apply BundleK.ofBundle_iso
    let n := Module.finrank ℂ V
    apply isoOf (fun _ => LinearEquiv.refl ℂ (Fin n → ℂ))
    intro Z _ x hx a
    exact (pulled (.trivial ℂ X n) f x hx a).trans ((trivialGood n _ (f.continuous.comp hx) a).trans
      (trivialGood n x hx a).symm)

section
variable {T : X → E →L[ℂ] F} {V W : Submodule ℂ F}
local notation "Tr" A => PlaneBundle.trivial ℂ X (Module.finrank ℂ A)

def extendEquiv (B : FredholmBundle.KernelBundle (fun x => augment (T x) V))
    (W : Submodule ℂ F) [FiniteDimensional ℂ W] (x : X) :
    (B.bundle.sum (Tr W)).Fiber x ≃ₗ[ℂ] ((augment (T x) V).ker × W) :=
  (BundleGroup.join _ _ x).symm.trans ((B.equiv x).prodCongr (coords W).toLinearEquiv)

lemma extendGood (B : FredholmBundle.KernelBundle (fun x => augment (T x) V))
    (W : Submodule ℂ F) [FiniteDimensional ℂ W] (x : Z → X) (hx : Continuous x)
    (a : ∀ z, (B.bundle.sum (Tr W)).Fiber (x z)) :
    Good _ x a ↔ Continuous (fun z => (extendEquiv B W (x z) (a z)).1.val) ∧
      Continuous (fun z => (extendEquiv B W (x z) (a z)).2) := by
  erw [parts _ _ x hx, kernelGood B _ hx, trivialGood _ _ hx]
  exact and_congr Iff.rfl (coords W).toHomeomorph.isEmbedding.continuous_iff

variable (A : E →L[ℂ] F) (R : F →L[ℂ] (E × V)) (Q : F →L[ℂ] (E × W))
    (hr : Function.RightInverse R (augment A V)) (hq : Function.RightInverse Q (augment A W))

/-- Split the kernel of (h,v,w) ↦ A h + v + w in two orders. First subtract
R w from the stabilized pair, then absorb its new auxiliary coordinate via Q. -/
def cross (hr : Function.RightInverse R (augment A V)) (hq : Function.RightInverse Q (augment A W)) :
    ((augment A V).ker × W) →ₗ[ℂ] ((augment A W).ker × V) where
  toFun p :=
    let d := p.1.val - R p.2.val
    (⟨(d.1,p.2) + Q d.2.val, by
      change augment A W _ = 0
      rw [map_add, hq]
      have hp : A p.1.val.1 + p.1.val.2.val = 0 := p.1.property
      have he : A (R p.2.val).1 + (R p.2.val).2.val = p.2.val := hr p.2.val
      change A (p.1.val.1 - (R p.2.val).1) + p.2.val +
        (p.1.val.2.val - (R p.2.val).2.val) = 0
      rw [map_sub]
      calc
        _ = (A p.1.val.1 + p.1.val.2.val) + (p.2.val - (A (R p.2.val).1 + (R p.2.val).2.val)) := by abel
        _ = 0 := by rw [hp, he, sub_self, add_zero]⟩,d.2)
  map_add' := by
    intro p q
    ext <;> simp [map_add] <;> abel
  map_smul' := by
    intro c p
    ext <;> simp [smul_sub,smul_add]

include hr hq in
lemma cross_inv (p : (augment A V).ker × W) :
    cross A Q R hq hr (cross A R Q hr hq p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    simp [cross]
    exact sub_add_cancel _ _
  · simp [cross]

def switch (hr : Function.RightInverse R (augment A V)) (hq : Function.RightInverse Q (augment A W)) :
    ((augment A V).ker × W) ≃ₗ[ℂ] ((augment A W).ker × V) :=
  { cross A R Q hr hq with
    invFun := cross A Q R hq hr
    left_inv := cross_inv A R Q hr hq
    right_inv := cross_inv A Q R hq hr }

lemma crossCont (R : C(X,F →L[ℂ] (E × V))) (Q : C(X,F →L[ℂ] (E × W)))
    (hr : ∀ x, Function.RightInverse (R x) (augment (T x) V))
    (hq : ∀ x, Function.RightInverse (Q x) (augment (T x) W))
    (x : Z → X) (hx : Continuous x) (p : ∀ z, (augment (T (x z)) V).ker × W)
    (hp : Continuous (fun z => (p z).1.val) ∧ Continuous (fun z => (p z).2)) :
    let q := fun z => cross (T (x z)) (R (x z)) (Q (x z)) (hr _) (hq _) (p z)
    Continuous (fun z => (q z).1.val) ∧ Continuous (fun z => (q z).2) := by
  have hd := hp.1.sub ((R.continuous.comp hx).clm_apply (continuous_subtype_val.comp hp.2))
  exact ⟨(hd.fst.prodMk hp.2).add ((Q.continuous.comp hx).clm_apply
    (continuous_subtype_val.comp hd.snd)),hd.snd⟩

lemma compare [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (B : FredholmBundle.KernelBundle (fun x => augment (T x) V))
    (D : FredholmBundle.KernelBundle (fun x => augment (T x) W))
    (R : C(X,F →L[ℂ] (E × V))) (Q : C(X,F →L[ℂ] (E × W)))
    (hr : ∀ x, Function.RightInverse (R x) (augment (T x) V))
    (hq : ∀ x, Function.RightInverse (Q x) (augment (T x) W)) :
    ofBundle B.bundle - ofBundle (Tr V) =
      ofBundle D.bundle - ofBundle (Tr W) := by
  rw [sub_eq_sub_iff_add_eq_add, ← BundleK.ofBundle_sum, ← BundleK.ofBundle_sum]
  apply BundleK.ofBundle_iso
  let e := fun x => switch (T x) (R x) (Q x) (hr x) (hq x)
  apply isoOf (fun x => (extendEquiv B W x).trans ((e x).trans (extendEquiv D V x).symm))
  intro Z _ x hx a
  rw [extendGood B W x hx,extendGood D V x hx]
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  let p := fun z => extendEquiv B W (x z) (a z)
  refine ⟨crossCont R Q hr hq x hx p,fun h => ?_⟩
  have hh := crossCont Q R hq hr x hx (fun z => e (x z) (p z)) h
  dsimp only at hh
  change Continuous (fun z => ((e (x z)).symm (e (x z) (p z))).1.val) ∧
    Continuous (fun z => ((e (x z)).symm (e (x z) (p z))).2) at hh
  simp only [LinearEquiv.symm_apply_apply] at hh
  exact hh
end

theorem unique : Spec.unique := by
  intro X _ _ _ E _ _ _ F _ _ _ T ht hf
  obtain ⟨V,hv,hs⟩ := stabilization T ht hf
  obtain ⟨⟨B⟩,hb⟩ := kernels T ht hf V hv hs
  refine ⟨_,⟨V,hv,hs,B,rfl⟩,?_⟩
  rintro k ⟨W,hw,htw,D,rfl⟩
  obtain ⟨R,hr⟩ := split (T := T) (V := V) hb
  obtain ⟨Q,hq⟩ := split (T := T) (V := W) (kernels T ht hf W hw htw).2
  exact compare D B Q R hq hr

theorem homotopy : Spec.homotopy := by
  intro X _ _ _ E _ _ _ F _ _ _ T ht hf k l hk hl
  obtain ⟨a,ha,_⟩ := unique T ht hf
  let f (i : I) : C(X,X × I) := ⟨fun x => (x,i),continuous_id.prodMk continuous_const⟩
  obtain ⟨p,hp,_⟩ := pull (f 0)
  obtain ⟨q,hq,_⟩ := pull (f 1)
  have e : p = q := BundleGroup.homotopy _ _ _ _
    ⟨{ toFun := Prod.swap
       continuous_toFun := continuous_swap
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩ hp hq
  have he (i : I) := unique (T ∘ f i) (ht.comp (f i).continuous) (fun x => hf _)
  exact ((he 0).unique hk (natural T ht hf _ p hp a ha)).trans
    ((congrArg (fun g : K0 (X × I) →+ K0 X => g a) e).trans
      ((he 1).unique (natural T ht hf _ q hq a ha) hl))

lemma trivialSum (X : Type*) [TopologicalSpace X] (m n : ℕ) :
    ofBundle (.trivial ℂ X m) + ofBundle (.trivial ℂ X n) =
      ofBundle (.trivial ℂ X (m+n)) := by
  rw [← BundleK.ofBundle_sum]
  let e : ((Fin m → ℂ) × (Fin n → ℂ)) ≃L[ℂ] (Fin (m+n) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  apply BundleK.ofBundle_iso
  apply isoOf (fun x => (BundleGroup.join _ _ x).symm.trans e.toLinearEquiv)
  intro Z _ x hx a
  erw [parts _ _ x hx, trivialGood m x hx, trivialGood n x hx, trivialGood (m+n) x hx]
  exact continuous_prodMk.symm.trans e.toHomeomorph.isEmbedding.continuous_iff

section
variable {G H L M : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup L] [NormedSpace ℂ L] [NormedAddCommGroup M] [NormedSpace ℂ M]
    {A : X → E →L[ℂ] F} {B : X → G →L[ℂ] H} {D : X → L →L[ℂ] M}

def pairKer (p : Submodule ℂ E) (q : Submodule ℂ G) :
    (p × q) ≃ₗ[ℂ] (p.prod q) where
  toFun v := ⟨(v.1.val,v.2.val),v.1.property,v.2.property⟩
  invFun v := (⟨v.val.1,v.property.1⟩,⟨v.val.2,v.property.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- A fixed change of ambient coordinates intertwining the operators identifies
the sum of the two kernel bundles with the kernel bundle of the sum. -/
lemma kernelSum (P : FredholmBundle.KernelBundle A) (Q : FredholmBundle.KernelBundle B)
    (R : FredholmBundle.KernelBundle D)
    (e : (E × G) ≃L[ℂ] L) (b : (F × H) ≃L[ℂ] M)
    (comm : ∀ x p, D x (e p) = b (A x p.1,B x p.2)) :
    ofBundle P.bundle + ofBundle Q.bundle = ofBundle R.bundle := by
  have he (x : X) : ((A x).ker.prod (B x).ker).map e.toLinearEquiv.toLinearMap = (D x).ker := by
    ext y
    obtain ⟨p,rfl⟩ := e.surjective y
    change (∃ z, z ∈ _ ∧ e z = e p) ↔ D x (e p) = 0
    simp only [e.injective.eq_iff, exists_eq_right, comm, map_eq_zero_iff _ b.injective]
    rw [Prod.ext_iff]
    rfl
  let l (x : X) := ((P.equiv x).prodCongr (Q.equiv x)).trans
    ((pairKer _ _).trans (e.toLinearEquiv.ofSubmodules _ _ (he x)))
  rw [← BundleK.ofBundle_sum]
  apply BundleK.ofBundle_iso
  apply isoOf (fun x => (BundleGroup.join P.bundle Q.bundle x).symm.trans
    ((l x).trans (R.equiv x).symm))
  intro Z _ x hx a
  rw [parts _ _ x hx, kernelGood P x hx, kernelGood Q x hx, kernelGood R x hx]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact continuous_prodMk.symm.trans e.toHomeomorph.isEmbedding.continuous_iff
end

theorem additive : Spec.additive := by
  intro X _ _ _ E _ _ _ F _ _ _ G _ _ _ H _ _ _ T ht hf S hs hg k l hk hl
  intro a b U
  have hc : Continuous U := by
    have h := (ContinuousLinearMap.prodMapL ℂ E F G H).continuous.comp (ht.prodMk hs)
    change Continuous (fun x => (T x).prodMap (S x)) at h
    unfold U
    fun_prop
  have hu : ∀ x, IsFredholm (U x) := fun x =>
    (AN10.Fredholm.hilbertSumIndex (T x) (hf x) (S x) (hg x)).choose
  refine ⟨hc,hu,?_⟩
  obtain ⟨V,hv,hT,P,rfl⟩ := hk
  obtain ⟨W,hw,hS,Q,rfl⟩ := hl
  let J := (V.prod W).map b.toLinearEquiv.toLinearMap
  let c : (V × W) ≃ₗ[ℂ] J :=
    (pairKer V W).trans (b.toLinearEquiv.submoduleMap (V.prod W))
  letI : FiniteDimensional ℂ J := c.finiteDimensional
  let e := (ContinuousLinearEquiv.prodProdProdComm ℂ E V G W).trans
    (a.symm.prodCongr c.toContinuousLinearEquiv)
  have comm (x : X) (p : (E × V) × G × W) :
      augment (U x) J (e p) = b (augment (T x) V p.1,augment (S x) W p.2) := by
    change b (((T x).prodMap (S x)) (a (a.symm (p.1.1,p.2.1)))) +
      b (p.1.2.val,p.2.2.val) = _
    rw [a.apply_symm_apply, ← map_add]
    rfl
  have hj (x : X) : Function.Surjective (augment (U x) J) := by
    intro y
    obtain ⟨⟨r,s⟩,rfl⟩ := b.surjective y
    obtain ⟨p,rfl⟩ := hT x r
    obtain ⟨q,rfl⟩ := hS x s
    exact ⟨e (p,q),comm x (p,q)⟩
  obtain ⟨R⟩ := (kernels U hc hu J inferInstance hj).1
  refine ⟨J,inferInstance,hj,R,?_⟩
  rw [sub_add_sub_comm, kernelSum P Q R e b comm, trivialSum,
    ← c.finrank_eq, Module.finrank_prod]

end IndexGeometry.TOP05.FamilyIndex
