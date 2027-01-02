import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamMiddleAlgebra
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ConeSwitch

noncomputable section
namespace IndexGeometry.TOP08.SeamMiddleAlgebra
open SimpleMaps KernelSpec Preferred TubeSpec
open SeamTopSpec hiding sign
open KernelDualitySpec hiding Geometric
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {G : Type} [Group G] {k m : ℕ} {U V T A C Q R : Chains G}

theorem quotientDetects (s : Seq Q A R) (hq : Stalk Q 0)
    (a : Map U A) (ha : torsion a 0) (g : Map V R) (u : Map U V)
    (hn : Homotopic (comp g u) (comp s.quot a)) (i : ℤ) (hi : i+1 ≠ 0)
    (x : U.V (i+1)) (hx : U.d i x = 0) (w : V.V (i+1+1))
    (hw : u.app (i+1) x = V.d (i+1) w) : ∃ z, x = U.d (i+1) z := by
  obtain ⟨b,⟨H,hH⟩,_⟩ := (torsionExistsIff a).mp ⟨_,ha⟩
  obtain ⟨K,hK⟩ := hn
  have h := hK i x
  change s.quot.app _ (a.app _ x) = g.app _ (u.app _ x) + _ + _ at h
  rw [hx,map_zero,add_zero,hw,← g.comm,← map_add] at h
  let t := s.e (i+1+1) (0,g.app _ w + K _ x)
  have he : a.app (i+1) x = A.d (i+1) t := by
    apply (s.e (i+1)).symm.injective
    apply Prod.ext
    · exact (hq.zero _ hi _).trans (hq.zero _ hi _).symm
    · rw [show t = _ from rfl,s.proj]
      exact h
  refine ⟨b.app _ t + H _ x,?_⟩
  have e := hH i x
  change x = b.app _ (a.app _ x) + _ + _ at e
  rwa [hx,map_zero,add_zero,he,← b.comm,← map_add] at e

open SmoothPD.Adjoint (sign sign_sq)
open Quadratic (bar bar_mul bar_bar)
lemma signedAdj {n : ℕ} (p : SmoothPDSpec.Dual n A V) (i j : ℤ) (h : i+(j+1)=n) x y :
    evalAt (p.index (i+1) j (by omega)) x (V.d j y) =
    sign (i+1) • evalAt (p.index i (j+1) h) (A.d i x) y := by
  apply bar.injective
  rw [map_zsmul]
  simp only [evalAt,map_sum,bar_mul,bar_bar]
  exact KernelDuality.ev_d p i j h y x

lemma pullAdj {n : ℕ} (p : SmoothPDSpec.Dual n A V) (q : SmoothPDSpec.Dual n C U)
    (f : Map A C) (u : Map U V) (hu : Pull p q f u) (i j : ℤ) (h : i+j=n) x y :
    evalAt (p.index i j h) x (u.app j y) = evalAt (q.index i j h) (f.app i x) y := by
  apply bar.injective
  simp only [evalAt,map_sum,bar_mul,bar_bar]
  have e := KernelDuality.ev_natural (q.index i j h) (p.index i j h)
    (f.app i) (u.app j) 1 (by intro a b; rw [one_smul,hu i j h]) y x
  rw [one_smul] at e
  exact e

variable {B D : Arrow G}
lemma evalAdd {a b : ℕ} (e : Fin a ≃ Fin b) (x z : Fin a → ℤ[G]) y :
    evalAt e (x+z) y = evalAt e x y + evalAt e z y := by
  simp [evalAt,add_mul,Finset.sum_add_distrib]

lemma evalScale {a b : ℕ} (e : Fin a ≃ Fin b) (x : Fin a → ℤ[G]) y (r : ℤ) :
    evalAt e x (r • y) = r • evalAt e x y := by
  simp only [evalAt,Pi.smul_apply,map_zsmul,mul_smul_comm,Finset.smul_sum]

theorem removeTarget {n : ℕ} {E : Chains G} (a : Dual (n : ℤ) B.ker E)
    (p : SmoothPDSpec.Dual n B.src V) (q : SmoothPDSpec.Dual n B.dst U)
    (u : Map U V) (hu : Pull p q B.chain u)
    (i j : ℤ) (h : i+(j+1+1)=n)
    (inj : ∀ x, U.d j x = 0 → ∀ w, u.app (j+1) x = V.d (j+1) w → ∃ z, x = U.d (j+1) z)
    (y : E.V (j+1+1)) (hy : E.d (j+1) y = 0) :
    ∃ w, ∀ t, evalAt (a.index i (j+1+1) h) (B.model.e i (t,0))
      (y - E.d (j+1+1) w) = 0 := by
  let σ := a.index i (j+1+1) h
  let τ := q.index (i+1) (j+1) (by omega)
  let ρ := p.index i (j+1+1) h
  let d := (B.model.e i).toLinearMap ∘ₗ LinearMap.inl _ _ _
  let c := (B.model.e i).toLinearMap ∘ₗ LinearMap.inr _ _ _
  let x := adjoint τ σ d y
  let b := adjoint ρ σ c y
  have ex (t) : evalAt τ t x = evalAt σ (B.model.e i (t,0)) y :=
    adjoint_eval τ σ d t y
  have eb (t) : evalAt ρ t b = evalAt σ (B.model.e i (0,t)) y :=
    adjoint_eval ρ σ c t y
  have cycle (t v) : evalAt τ (B.dst.d (i+1) t + B.chain.app (i+1) v) x =
      evalAt ρ (B.src.d i v) b := by
    have e := a.adj i (j+1) (by omega) (B.model.e (i+1) (t,v)) y
    rw [hy,B.model.bd] at e
    rw [ex,eb]
    let r := B.dst.d (i+1) t + B.chain.app (i+1) v
    rw [show (-r,B.src.d i v) = (0,B.src.d i v) + -(r,0) by simp,map_add,map_neg,evalAdd] at e
    have neg (z) : evalAt σ (-z) y = -evalAt σ z y := by
      simp [evalAt,neg_mul,Finset.sum_neg_distrib]
    rw [neg,← sub_eq_add_neg] at e
    exact (sub_eq_zero.mp (e.trans (by simp [evalAt]))).symm
  have hx : U.d j x = 0 := by
    apply eval_ext (q.index (i+1+1) j (by omega))
    intro t
    rw [signedAdj q (i+1) j (by omega)]
    have e := cycle t 0
    rw [map_zero,add_zero,map_zero] at e
    rw [e]
    simp [evalAt]
  have hb : u.app (j+1) x = V.d (j+1) (sign (i+1) • b) := by
    apply eval_ext (p.index (i+1) (j+1) (by omega))
    intro t
    rw [pullAdj p q _ _ hu, signedAdj p i (j+1) h,evalScale,smul_smul,sign_sq,one_smul]
    simpa only [map_zero,zero_add] using cycle 0 t
  obtain ⟨z,hz⟩ := inj x hx _ hb
  -- Shift the index of the primitive to match the fibre splitting.
  obtain ⟨i',hi'⟩ : ∃ i', i = i'+1 := ⟨i-1,by omega⟩
  subst i
  let l' := LinearMap.fst _ _ _ ∘ₗ (B.model.e i').symm.toLinearMap
  let μ' := a.index i' (j+1+1+1) (by omega)
  let ν := q.index (i'+1) (j+1+1) (by omega)
  refine ⟨adjoint μ' ν l' (-(sign (i'+1+1) • z)),fun t => ?_⟩
  have sub (v w) : evalAt σ (B.model.e (i'+1) (t,0)) (v-w) =
      evalAt σ (B.model.e (i'+1) (t,0)) v - evalAt σ (B.model.e (i'+1) (t,0)) w := by
    simp [evalAt,mul_sub,Finset.sum_sub_distrib]
  rw [sub,← ex,hz,signedAdj q (i'+1) (j+1) (by omega),← a.adj i' (j+1+1) (by omega),
    B.model.bd,adjoint_eval]
  simp only [l',ν,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,LinearMap.fst_apply,map_zero,add_zero,evalAt,Pi.neg_apply,Pi.smul_apply,map_neg,map_zsmul,neg_mul,mul_neg,smul_neg,neg_neg,mul_smul_comm,Finset.smul_sum,sub_self]

lemma barEval {a b : ℕ} (e : Fin a ≃ Fin b) (x : Fin a → ℤ[G]) y :
    bar (evalAt e x y) = ev e y x := by
  simp only [evalAt,map_sum,bar_mul,bar_bar]
  rfl

lemma pureIff (a : Switch T B.ker D.ker k) (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (x : V.V ((k : ℤ)+1)) (y : a.E.V ((k : ℤ)+1)) :
    Pure a p k ((k : ℤ)+1) (by omega) x y ↔ a.E.d k y = 0 ∧ ∀ t v,
      evalAt (a.dual.index k ((k : ℤ)+1) (by omega)) (B.model.e k (t,v)) y =
      evalAt (p.index k ((k : ℤ)+1) (by omega)) v x := by
  simp only [SeamTopSpec.Pure,KernelGeneratorsSpec.out_zero,sub_self,show SeamTopSpec.sign 0 = 1 by rfl,
    one_smul,← barEval,EmbeddingLike.apply_eq_iff_eq]

def PureRepresentatives (a : Switch T B.ker D.ker k)
    (p : SmoothPDSpec.Dual (2*k+1) B.src V) : Prop :=
  ∀ y, a.E.d k y = 0 → ∃ x w, V.d k x = 0 ∧
    Pure a p k ((k : ℤ)+1) (by omega) x (y - a.E.d ((k : ℤ)+1) w)

theorem pureOfTransfer (hk : 2 ≤ k) (a : Switch T B.ker D.ker k)
    (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (q : SmoothPDSpec.Dual (2*k+1) B.dst U)
    (u : Map U V) (hu : Pull p q B.chain u)
    (s : Seq Q A R) (hq : Stalk Q 0)
    (f : Map U A) (hf : torsion f 0) (g : Map V R)
    (hn : Homotopic (comp g u) (comp s.quot f)) : PureRepresentatives a p := by
  have he : 2*(k : ℤ)+1 = ((2*k+1 : ℕ) : ℤ) := by omega
  let ad : Dual ((2*k+1 : ℕ) : ℤ) B.ker a.E := ⟨fun i j h => a.dual.index i j (by omega),fun i j h => a.dual.adj i j (by omega)⟩
  have red (j : ℤ) (hj : j ≠ 0) (e : (k : ℤ)+(j+1)=((2*k+1 : ℕ) : ℤ))
      (y : a.E.V (j+1)) (hy : a.E.d j y = 0) :
      ∃ w, ∀ t, evalAt (a.dual.index k (j+1) (by omega)) (B.model.e k (t,0))
        (y - a.E.d (j+1) w) = 0 := by
    obtain ⟨l,rfl⟩ : ∃ l, j = l+1 := ⟨j-1,by omega⟩
    have ee : ad.index k (l+1+1) e = a.dual.index k (l+1+1) (by omega) := by
      rfl
    rw [← ee]
    exact removeTarget ad p q u hu k l e (quotientDetects s hq f hf g u hn l hj) y hy
  intro y hy
  obtain ⟨w,hw⟩ := red k (by omega) (by omega) y hy
  let z := y - a.E.d ((k : ℤ)+1) w
  let σ := a.dual.index k ((k : ℤ)+1) (by omega)
  let τ := p.index k ((k : ℤ)+1) (by omega)
  let d := (B.model.e k).toLinearMap ∘ₗ LinearMap.inr _ _ _
  let x := adjoint τ σ d z
  have hz : a.E.d k z = 0 := by simp [z,hy,a.E.dd]
  have pureZ : ∀ t v, evalAt σ (B.model.e k (t,v)) z = evalAt τ v x := by
    intro t v
    rw [show (t,v) = (t,0)+(0,v) by simp,map_add,evalAdd,hw,zero_add]
    exact (adjoint_eval τ σ d v z).symm
  refine ⟨x,w,?_,(pureIff a p x z).mpr ⟨hz,pureZ⟩⟩
  apply eval_ext (p.index ((k : ℤ)+1) k (by omega))
  intro v
  have e := a.dual.adj k k (by omega) (B.model.e ((k : ℤ)+1) (0,v)) z
  rw [B.model.bd,pureZ,hz] at e
  rw [signedAdj p k k (by omega),e]
  simp [evalAt]

variable {s R' L : Arrow G}

def source (B : Arrow G) : Map B.ker B.src :=
  ⟨fun i => LinearMap.snd _ _ _ ∘ₗ (B.model.e i).symm.toLinearMap, by
    intro i z
    obtain ⟨⟨u,v⟩,rfl⟩ := (B.model.e (i+1)).surjective z
    simp [B.model.bd]⟩

@[simp] lemma source_apply (i : ℤ) u v :
    (source B).app i (B.model.e i (u,v)) = v := by simp [source]

lemma source_split {r : Seq s.ker B.ker R'.ker} {q : Diagram s B R'} (hr : Induced q r)
    (i : ℤ) x y :
    (source B).app i (r.e i (x,y)) =
    q.src.e i ((source s).app i x,(source R').app i y) := by
  obtain ⟨⟨u,x⟩,rfl⟩ := (s.model.e i).surjective x
  obtain ⟨⟨v,y⟩,rfl⟩ := (R'.model.e i).surjective y
  rw [hr,source_apply,source_apply,source_apply]

lemma source_quot {r : Seq s.ker B.ker R'.ker} {q : Diagram s B R'} (hr : Induced q r)
    (i : ℤ) x : (source R').app i (r.quot.app i x) =
      q.src.quot.app i ((source B).app i x) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (r.e i).surjective x
  simp [source_split hr,Seq.quot]

def connecting (r : Seq A C R) (i : ℤ) (v : R.V (i+1)) :=
  ((r.e i).symm (C.d i (r.e (i+1) (0,v)))).1

lemma source_connecting {r : Seq s.ker B.ker R'.ker} {q : Diagram s B R'} (hr : Induced q r)
    (i : ℤ) v : (source s).app i (connecting r i v) =
      connecting q.src i ((source R').app (i+1) v) := by
  unfold connecting
  have e (x) : (source s).app i ((r.e i).symm x).1 =
      ((q.src.e i).symm ((source B).app i x)).1 := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (r.e i).surjective x
    rw [source_split hr,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rw [e,← (source B).comm,source_split hr,map_zero]

lemma pullValue {n : ℕ} (p : SmoothPDSpec.Dual n B.src V)
    (i j : ℤ) (h : i+j=n) (z : B.dst.V i) (pull : V.V j)
    (hp : ∀ t, pull (p.index i j h t) =
      ∑ l, z l * DeckSpec.bar (B.chain.app i (Pi.single t 1) l)) (x : B.src.V i) :
    evalAt (p.index i j h) x pull =
      evalAt (Equiv.refl _) (B.chain.app i x) z := by
  rw [← adjoint_eval (p.index i j h)]
  congr 1
  funext t
  obtain ⟨t,rfl⟩ := (p.index i j h).surjective t
  rw [hp]
  simp only [adjoint,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]
  rfl

lemma closedValue (i : ℤ) (z : B.dst.V i)
    (hz : ∀ t : Fin (B.dst.r (i+1)),
      (∑ l, z l * DeckSpec.bar (B.dst.d i (Pi.single t 1) l)) = 0) (w : B.dst.V (i+1)) :
    evalAt (Equiv.refl _) (B.dst.d i w) z = 0 := by
  rw [← adjoint_eval (Equiv.refl _)]
  have e : adjoint (Equiv.refl _) (Equiv.refl _) (B.dst.d i) z = 0 := by
    funext t
    exact hz t
  rw [e]
  simp [evalAt]

lemma pullZero {n : ℕ} (p : SmoothPDSpec.Dual n B.src V)
    (i j : ℤ) (h : i+j=n) (z : B.dst.V i) (pull : V.V j)
    (hz : ∀ t : Fin (B.dst.r (i+1)),
      (∑ l, z l * DeckSpec.bar (B.dst.d i (Pi.single t 1) l)) = 0)
    (hp : ∀ t, pull (p.index i j h t) =
      ∑ l, z l * DeckSpec.bar (B.chain.app i (Pi.single t 1) l))
    (x : B.ker.V i) (hx : B.chain.app i ((source B).app i x) =
      B.dst.d i (-((B.model.e i).symm x).1)) :
    evalAt (p.index i j h) ((source B).app i x) pull = 0 := by
  rw [pullValue p i j h z pull hp,hx,closedValue (B := B) i z hz]

lemma pushedCycle (i : ℤ) (x : B.ker.V (i+1)) (hx : B.ker.d i x = 0) :
    B.chain.app (i+1) ((source B).app (i+1) x) =
      B.dst.d (i+1) (-((B.model.e (i+1)).symm x).1) := by
  obtain ⟨⟨t,v⟩,rfl⟩ := (B.model.e (i+1)).surjective x
  rw [B.model.bd] at hx
  have e := congrArg Prod.fst ((B.model.e i).injective (hx.trans (map_zero _).symm))
  change -(B.dst.d (i+1) t + B.chain.app (i+1) v) = 0 at e
  rw [source_apply,LinearEquiv.symm_apply_apply,map_neg]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm (B.chain.app (i+1) v)]; exact neg_eq_zero.mp e)

lemma pullClosed (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (z : B.dst.V k) (pull : V.V ((k : ℤ)+1))
    (hz : ∀ t : Fin (B.dst.r ((k : ℤ)+1)),
      (∑ l, z l * DeckSpec.bar (B.dst.d k (Pi.single t 1) l)) = 0)
    (hp : ∀ t, pull (p.index k ((k : ℤ)+1) (by omega) t) =
      ∑ l, z l * DeckSpec.bar (B.chain.app k (Pi.single t 1) l)) :
    V.d k pull = 0 := by
  apply eval_ext (p.index ((k : ℤ)+1) k (by omega))
  intro t
  rw [signedAdj p k k (by omega),pullValue p _ _ _ z pull hp,← B.chain.comm,
    closedValue (B := B) k z hz]
  simp [evalAt]

lemma cycleFacts (a : Switch T B.ker D.ker k) (r : Seq A B.ker R)
    (f : Map C A) (hf : ∀ i, C.d i = 0) (i j : ℤ) (h : i+j=2*(k : ℤ)+1)
    (z : C.V i) (w : a.E.V (j+1)) :
    let t := r.e i (f.app i z,0)
    B.chain.app i ((source B).app i t) = B.dst.d i (-((B.model.e i).symm t).1) ∧
    evalAt (a.dual.index i j h) t (a.E.d j w) = 0 := by
  obtain ⟨l,rfl⟩ : ∃ l, i = l+1 := ⟨i-1,by omega⟩
  intro t
  have ht : B.ker.d l t = 0 := by
    unfold t
    rw [r.inc,f.comm,hf,LinearMap.zero_apply,map_zero]
    exact map_zero (r.e l)
  refine ⟨pushedCycle l t ht,?_⟩
  rw [← a.dual.adj l j (by omega),ht]
  simp [evalAt]

def SourcePairing (q : Diagram s B R') (l : Diagram L R' D)
    (c : SeamTopSpec.Product s.ker k m) (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (cap : Map V D.src) : Prop :=
  ∃ ε : ℤˣ, ∀ u, V.d k u = 0 → ∀ v, R'.src.d k v = 0 →
    (∃ w, l.src.quot.app ((k : ℤ)+1) v = cap.app ((k : ℤ)+1) u + D.src.d ((k : ℤ)+1) w) →
    ∀ x, (∃ w, connecting q.src k v = (source s).app k (c.middle x) + s.src.d k w) →
    ∀ z, (Quadratic.hyperbolic G k m).pairing (col x) (col z) =
      (ε : ℤ) • bar (evalAt (p.index k ((k : ℤ)+1) (by omega))
        (q.src.e k ((source s).app k (c.middle z),0)) u)

lemma reduceEvaluation (a : Switch T B.ker D.ker k)
    (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (r : Seq A B.ker R) (c : SeamTopSpec.Product A k m)
    (y : a.E.V ((k : ℤ)+1)) (w : a.E.V ((k : ℤ)+1+1)) (u : V.V ((k : ℤ)+1))
    (pureY : Pure a p k ((k : ℤ)+1) (by omega) u (y - a.E.d ((k : ℤ)+1) w))
    (b : B.dst.V k) (pull : V.V ((k : ℤ)+1))
    (hb : ∀ t : Fin (B.dst.r ((k : ℤ)+1)),
      (∑ l, b l * DeckSpec.bar (B.dst.d k (Pi.single t 1) l)) = 0)
    (hp : ∀ t, pull (p.index k ((k : ℤ)+1) (by omega) t) =
      ∑ l, b l * DeckSpec.bar (B.chain.app k (Pi.single t 1) l))
    (z : Fin (m+m) → ℤ[G]) :
    let t := r.e k (c.middle z,0)
    evalAt (p.index k ((k : ℤ)+1) (by omega)) ((source B).app k t) (u+pull) =
      evalAt (a.dual.index k ((k : ℤ)+1) (by omega)) t y := by
  intro t
  obtain ⟨hpush,he⟩ := cycleFacts a r c.map c.zero k ((k : ℤ)+1) (by omega)
    (c.split.e k (0,z ∘ c.midIndex.symm)) w
  have hp0 := pullZero p k _ (by omega) b pull hb hp t hpush
  have eq := ((pureIff a p _ _).mp pureY).2 ((B.model.e k).symm t).1 ((B.model.e k).symm t).2
  rw [Prod.mk.eta,LinearEquiv.apply_symm_apply] at eq
  change evalAt _ t _ = evalAt _ ((source B).app k t) u at eq
  change evalAt _ t _ = 0 at he
  simp only [evalAt,Pi.sub_apply,map_sub,mul_sub,Finset.sum_sub_distrib] at eq
  unfold evalAt at he
  rw [he,sub_zero] at eq
  simp only [evalAt,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
  unfold evalAt at hp0
  rw [hp0,add_zero,eq]

lemma connecting_sub (q : Seq A C R) (i : ℤ) (v w : R.V (i+1)) :
    connecting q i (v-w) = connecting q i v - connecting q i w := by
  unfold connecting
  rw [show ((0,v-w) : A.V (i+1) × R.V (i+1)) = (0,v)-(0,w) by simp,
    map_sub,map_sub,map_sub,Prod.fst_sub]

lemma connecting_boundary (q : Seq A C R) (i : ℤ) (w : R.V (i+1+1)) :
    connecting q i (R.d (i+1) w) = -A.d i (connecting q (i+1) w) := by
  let a := connecting q (i+1) w
  have he : q.e (i+1) (a,R.d (i+1) w) = C.d (i+1) (q.e (i+1+1) (0,w)) := by
    apply (q.e (i+1)).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact Prod.ext rfl (q.proj _ _ _).symm
  have h := congrArg (C.d i) he
  rw [show (a,R.d (i+1) w) = (a,0)+(0,R.d (i+1) w) by simp,
    map_add,map_add,q.inc,C.dd] at h
  unfold connecting
  rw [eq_neg_of_add_eq_zero_right h,map_neg,LinearEquiv.symm_apply_apply]
  rfl

/-- It suffices to compute the seam of an exact lift of the cap chain.
Changing the representative by a relative boundary changes the seam by a boundary. -/
theorem sourcePairingOfLift (q : Diagram s B R') (l : Diagram L R' D)
    (c : SeamTopSpec.Product s.ker k m) (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (cap : Map V D.src) (ε : ℤˣ)
    (hlift : ∀ u, V.d k u = 0 → ∀ t, R'.src.d k (q.src.quot.app ((k : ℤ)+1) t) = 0 →
      l.src.quot.app ((k : ℤ)+1) (q.src.quot.app ((k : ℤ)+1) t) = cap.app ((k : ℤ)+1) u →
      ∀ x, (∃ w, ((q.src.e k).symm (B.src.d k t)).1 =
        (source s).app k (c.middle x) + s.src.d k w) →
      ∀ z, (Quadratic.hyperbolic G k m).pairing (col x) (col z) =
        (ε : ℤ) • bar (evalAt (p.index k ((k : ℤ)+1) (by omega))
          (q.src.e k ((source s).app k (c.middle z),0)) u)) :
    SourcePairing q l c p cap := by
  refine ⟨ε,?_⟩
  rintro u hu v hv ⟨w,hw⟩ x ⟨b,hb⟩
  let n := (k : ℤ)+1
  let W := l.src.e (n+1) (0,w)
  let v' := v - R'.src.d n W
  let t := q.src.e n (0,v')
  have ht : q.src.quot.app n t = v' := by simp [Seq.quot,t]
  apply hlift u hu t
  · rw [ht]
    simp [v',n,hv,R'.src.dd]
  · rw [ht,show v' = _ from rfl,map_sub,← l.src.quot.comm,hw,
      show l.src.quot.app (n+1) W = w by simp [Seq.quot,W],add_sub_cancel_right]
  · refine ⟨b + connecting q.src n W,?_⟩
    change connecting q.src k (v - R'.src.d ((k : ℤ)+1) W) = _
    rw [connecting_sub,connecting_boundary,hb,sub_neg_eq_add,map_add,add_assoc]

lemma pairingOfFactors {a b : ℕ} (σ : Fin a ≃ Fin b) (u : Fin b → ℤ[G])
    (f : (Fin (m+m) → ℤ[G]) →ₗ[ℤ[G]] (Fin a → ℤ[G]))
    (x : Fin (m+m) → ℤ[G]) (ε : ℤˣ)
    (he : ∀ i : Fin m, Quadratic.epsilon G k * x (Fin.natAdd m i) =
      (ε : ℤ) • bar (evalAt σ (f (Pi.single (Fin.castAdd m i) 1)) u))
    (hf : ∀ i : Fin m, x (Fin.castAdd m i) =
      (ε : ℤ) • bar (evalAt σ (f (Pi.single (Fin.natAdd m i) 1)) u))
    (z : Fin (m+m) → ℤ[G]) :
    (Quadratic.hyperbolic G k m).pairing (col x) (col z) =
      (ε : ℤ) • bar (evalAt σ (f z) u) := by
  have hz : z = ∑ i, z i • (Pi.single i 1 : Fin (m+m) → ℤ[G]) := by
    ext1 j
    simp [Pi.single_apply]
  have ex : evalAt σ (f z) u =
      ∑ i, z i * evalAt σ (f (Pi.single i 1)) u := by
    conv_lhs => rw [hz,map_sum]
    simp only [evalAt,Finset.sum_apply,Finset.sum_mul,map_smul,Pi.smul_apply,
      smul_eq_mul,mul_assoc,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [ex,map_sum,Finset.smul_sum,Fin.sum_univ_add]
  conv_rhs => rw [add_comm]
  change Quadratic.crossTerm (col x) (col z) +
    Quadratic.epsilon G k * bar (Quadratic.crossTerm (col z) (col x)) = _
  simp only [Quadratic.crossTerm,col,show @DeckSpec.bar G _ = @Quadratic.bar G _ from rfl,bar_bar,map_sum,bar_mul,Finset.mul_sum,
    ← mul_assoc,← smul_mul_assoc,← he,← hf]

def factorMap (q : Diagram s B R') (c : SeamTopSpec.Product s.ker k m) :
    (Fin (m+m) → ℤ[G]) →ₗ[ℤ[G]] B.src.V k :=
  (q.src.e k).toLinearMap ∘ₗ LinearMap.inl _ _ _ ∘ₗ (source s).app k ∘ₗ c.middle

section Orientation
open KernelDuality (signed signed_app signed_simple coord_std)
variable (c : SeamTopSpec.Product A k m) (d : Fin m → ℤ)

/-- Change the orientations of the meridians only. -/
def rowSign (d : Fin m → ℤ) : Fin (m+m) → ℤ := Fin.append d (fun _ => 0)

def turn (d : Fin m → ℤ) (x : Fin (m+m) → ℤ[G]) : Fin (m+m) → ℤ[G] :=
  fun j => sign (rowSign d j) • x j

lemma turn_single (j : Fin (m+m)) :
    turn d (Pi.single j (1 : ℤ[G])) = sign (rowSign d j) • Pi.single j 1 := by
  ext1 i
  by_cases h : i = j
  · subst i; rfl
  · simp [turn,Pi.single_eq_of_ne h]

def positions := (coord_std (c.split.e k) (c.split.basis k)).choose

def degrees (i : ℤ) : Fin (c.sum.r i) → ℤ :=
  if h : i = (k : ℤ) then h.symm ▸
    (fun j : Fin (c.sum.r k) => Sum.elim (fun _ => 0) (rowSign d ∘ c.midIndex.symm)
      ((positions c).symm j)) else fun _ => 0

def flipMap : Map c.sum c.sum :=
  ⟨fun i => signed (Equiv.refl _) (degrees c d i), by
    intros; simp [c.zero]⟩

def orient : SeamTopSpec.Product A k m :=
  { c with map := comp c.map (flipMap c d)
           simple := by
             have ht : torsion (flipMap c d) 0 :=
               signed_simple _ (fun i => ⟨Equiv.refl _,degrees c d i,rfl⟩)
             simpa using chainCompositionProof _ _ _ _ ht c.simple }

lemma flipAt (i : ℤ) x j :
    (flipMap c d).app i x j = sign (degrees c d i j) • x j :=
  signed_app (Equiv.refl _) (degrees c d i) x j

lemma middleScale (r : ℤ) (z : Fin (m+m) → ℤ[G]) : c.middle (r • z) = r • c.middle z := by
  exact map_zsmul c.middle r z

lemma orientedMiddle (x : Fin (m+m) → ℤ[G]) :
    (orient c d).middle x = c.middle (turn d x) := by
  change c.map.app k ((flipMap c d).app k (c.split.e k (0,x ∘ c.midIndex.symm))) =
    c.map.app k (c.split.e k (0,turn d x ∘ c.midIndex.symm))
  congr 1
  ext1 j
  obtain ⟨i,rfl⟩ := (positions c).surjective j
  have e : ∀ x y, (∀ j, c.split.e k (x,y) (positions c (.inl j)) = x j) ∧
      ∀ j, c.split.e k (x,y) (positions c (.inr j)) = y j :=
    (coord_std (c.split.e k) (c.split.basis k)).choose_spec
  rw [flipAt]
  cases i with
  | inl i => rw [(e _ _).1,(e _ _).1]; simp
  | inr i => rw [(e _ _).2,(e _ _).2]; simp [degrees,turn]

private lemma mapEq {M N : Chains G} (f g : Map M N) (h : ∀ i x, f.app i x = g.app i x) :
    f = g := by
  cases f; cases g
  congr 1
  exact funext fun i => LinearMap.ext (h i)

lemma orientedTop : (orient c d).inTop = c.inTop := by
  apply mapEq
  intro i x
  change c.map.app i ((flipMap c d).app i (c.split.e i (x,0))) = c.map.app i (c.split.e i (x,0))
  congr 1
  ext1 j
  rw [flipAt]
  by_cases hi : i = (k : ℤ)
  · subst i
    obtain ⟨u,rfl⟩ := (positions c).surjective j
    have e : ∀ j, c.split.e k (x,0) (positions c (.inr j)) = 0 :=
      ((coord_std (c.split.e k) (c.split.basis k)).choose_spec x 0).2
    cases u with
    | inl u => simp [degrees,sign]
    | inr u => rw [e,smul_zero]
  · simp [degrees,hi,sign]

end Orientation

section Geometry
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages
open P202Specs.RelativeSingularChains P202Specs.SingularChains CategoryTheory
variable {N : Manifold} {Y : Type} [TopologicalSpace Y] [CWStructure Y] {b : Y}

open DualCells
lemma reverseGenerator {X : Type} [TopologicalSpace X] {n : ℕ} {x : ZChain X n}
    (hx : Generator x) : Generator (-x) := by
  obtain ⟨h,v,o,hv,hz⟩ := hx
  refine ⟨?_, -v,(LinearEquiv.neg ℤ).trans o,?_,?_⟩
  · cases n with
    | zero => trivial
    | succ n =>
      simp only [relCycle,supported,map_neg] at h ⊢
      intro s hs
      apply h s
      rw [Finsupp.mem_support_iff] at hs ⊢
      exact neg_ne_zero.mp hs
  · simp [hv]
  · simp [hz]

lemma negReading {I M : Type} [AddCommGroup M] (z : I →₀ ℤ) (a : I → M) :
    (-z).sum (fun i r => r • a i) = -(z.sum fun i r => r • a i) := by
  simp only [Finsupp.sum,Finsupp.support_neg,Finsupp.neg_apply,neg_smul,Finset.sum_neg_distrib]

theorem orientedGeometric [CWStructure N] {a : Fin m → Tube N (k+1) (k+1)}
    {S : Subcomplex N} {ω : Orientations} {h : C(N,Y)}
    {s : Arrow (Pi1 Y b)} {γ : Bases N b s} {c : SeamTopSpec.Product s.ker k m}
    {v : Fin m → Y} {idx : Fin m ≃ Fin (s.dst.r 0)}
    (hg : Geometric a S ω h γ c v idx) (d : Fin m → ℤ) :
    Geometric a S ω h γ (orient c d) v idx := by
  let := subcomplexCWStructure S
  obtain ⟨l,cw,P,e,hγ,hg⟩ := hg
  let := cw
  refine ⟨l,cw,P,e,hγ,?_⟩
  dsimp only at hg ⊢
  intro i
  obtain ⟨w,u,o,x,y,t,hv,hl,hx,hy,ht,he,hf,hg'⟩ := hg i
  let x' := if sign (d i) = 1 then x else -x
  refine ⟨w,u,o,x',y,t,hv,hl,?_,hy,ht,?_,?_,?_⟩
  · unfold x'
    split
    · exact hx
    · exact reverseGenerator hx
  · rw [orientedMiddle,turn_single,show rowSign d (Fin.castAdd m i) = d i by simp [rowSign],
      middleScale,he]
    rcases Int.emod_two_eq_zero_or_one (d i) with h|h
    · simp only [x',sign,h,Int.toNat_zero,pow_zero,ite_true,one_smul]
    · rw [show x' = -x by simp [x',sign,h],show sign (d i) = -1 by simp [sign,h],
        neg_one_smul,← map_neg,map_neg (SmoothPDSpec.push _ _)]
      apply congrArg (s.model.e k)
      apply Prod.ext
      · exact neg_zero
      · funext j
        exact (negReading _ _).symm
  · rw [orientedMiddle,turn_single,show sign (rowSign d (Fin.natAdd m i)) = 1 by
      rw [rowSign,Fin.append_right]; rfl,one_smul,hf]
  · unfold SeamTopSpec.Product.fund
    rw [orientedTop]
    exact hg'


theorem vertices [CWStructure N] {S : Subcomplex N} {Q : Subcomplex Y}
    {ω : Orientations} {h : C(N,Y)} {s : Arrow (Pi1 Y b)} {γ : Bases N b s}
    (hq : Q.carrier ⊆ skeleton Y 0) (hr : Restriction ω h S Q γ) :
    Stalk s.dst 0 := by
  have part : TubeModelsSpec.Part ω h S Q (⟨s,γ.1,γ.2⟩ : TubeModelsSpec.Marked N b) := hr
  exact (TubeLocalKernels.partRanks part hq).2

end Geometry

lemma coordinateMap (c : SeamTopSpec.Product s.ker k m) (hq : Stalk s.dst 0) :
    ∃ p : s.src.V k →ₗ[ℤ[G]] (Fin (m+m) → ℤ[G]),
      (∀ x, p ((source s).app k (c.middle x)) = x) ∧
      ∀ w, p (s.src.d k w) = 0 := by
  obtain ⟨g,⟨H,hH⟩,_⟩ := (torsionExistsIff c.map).mp ⟨_,c.simple⟩
  have inv (i : ℤ) (x : c.sum.V i) : g.app i (c.map.app i x) = x := by
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    have e := hH j x
    simp only [c.zero,LinearMap.zero_apply,map_zero,add_zero] at e
    exact e.symm
  let a := (s.model.e k).toLinearMap ∘ₗ LinearMap.inr _ _ _
  let b := LinearMap.snd _ _ _ ∘ₗ (c.split.e k).symm.toLinearMap ∘ₗ g.app k ∘ₗ a
  refine ⟨LinearMap.pi (fun j => LinearMap.proj (c.midIndex j) ∘ₗ b),?_,?_⟩
  · intro x
    have e (t : s.ker.V k) : a ((source s).app k t) = t := by
      obtain ⟨⟨u,v⟩,rfl⟩ := (s.model.e k).surjective t
      rw [source_apply,hq.zero _ (by omega) u]
      rfl
    ext1 j
    simp only [LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    simp [b,e,SeamTopSpec.Product.middle,inv]
  · intro w
    have e : a (s.src.d k w) = s.ker.d k (s.model.e ((k : ℤ)+1) (0,w)) := by
      rw [s.model.bd,hq.zero ((k : ℤ)+1) (by omega) (-(s.dst.d _ 0 + _))]
      rfl
    have hb : b (s.src.d k w) = 0 := by
      simp only [b,LinearMap.comp_apply,e,← g.comm,c.zero,LinearMap.zero_apply,map_zero]
    ext1 j
    exact congrFun hb (c.midIndex j)

/-- Local cap calculation, before choosing orientations. The sign may
vary between components but must agree for the two tests on one component. -/
def FactorTests (q : Diagram s B R') (l : Diagram L R' D)
    (c : SeamTopSpec.Product s.ker k m) (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (cap : Map V D.src) (a : s.src.V k →ₗ[ℤ[G]] (Fin (m+m) → ℤ[G]))
    (d : Fin m → ℤ) : Prop :=
  ∀ u, V.d k u = 0 → ∀ t, R'.src.d k (q.src.quot.app ((k : ℤ)+1) t) = 0 →
    l.src.quot.app ((k : ℤ)+1) (q.src.quot.app ((k : ℤ)+1) t) = cap.app ((k : ℤ)+1) u →
    let x := a (((q.src.e k).symm (B.src.d k t)).1)
    let ev := fun j => bar (evalAt (p.index k ((k : ℤ)+1) (by omega))
      (factorMap q c (Pi.single j 1)) u)
    ∀ i : Fin m,
      Quadratic.epsilon G k * x (Fin.natAdd m i) = sign (d i) • ev (Fin.castAdd m i) ∧
      x (Fin.castAdd m i) = sign (d i) • ev (Fin.natAdd m i)

lemma orientedFactor (q : Diagram s B R') (c : SeamTopSpec.Product s.ker k m)
    (d : Fin m → ℤ) (j : Fin (m+m)) :
    factorMap q (orient c d) (Pi.single j 1) =
      sign (rowSign d j) • factorMap q c (Pi.single j 1) := by
  change q.src.e k ((source s).app k ((orient c d).middle _),0) = _
  rw [orientedMiddle,turn_single]
  rw [middleScale,map_zsmul]
  change _ = _ • q.src.e k ((source s).app k (c.middle _),0)
  rw [← map_zsmul (q.src.e k),Prod.smul_mk,smul_zero]

theorem pairingOfTests (q : Diagram s B R') (l : Diagram L R' D)
    (c : SeamTopSpec.Product s.ker k m) (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (cap : Map V D.src) (a : s.src.V k →ₗ[ℤ[G]] (Fin (m+m) → ℤ[G]))
    (ha : ∀ x, a ((source s).app k (c.middle x)) = x)
    (hb : ∀ w, a (s.src.d k w) = 0)
    (d : Fin m → ℤ) (htest : FactorTests q l c p cap a d) :
    SourcePairing q l (orient c d) p cap := by
  apply sourcePairingOfLift _ _ _ _ _ 1
  rintro u hu t ht hcap x ⟨w,hw⟩ z
  have h := htest u hu t ht hcap
  dsimp only at h
  rw [hw,orientedMiddle,map_add,ha,hb,add_zero] at h
  refine pairingOfFactors (k := k) (p.index k ((k : ℤ)+1) (by omega)) u
    (factorMap q (orient c d)) x 1 ?_ ?_ z
  · intro i
    have e := (h i).1
    rw [orientedFactor,rowSign,Fin.append_left,Units.val_one,one_smul]
    have es {a b : ℕ} (σ : Fin a ≃ Fin b) (x : Fin a → ℤ[G]) y (r : ℤ) :
        evalAt σ (r • x) y = r • evalAt σ x y := by
      simp only [evalAt,Pi.smul_apply,smul_mul_assoc,Finset.smul_sum]
    rw [es,map_zsmul,← e]
    rw [turn,rowSign,Fin.append_right,show sign 0 = 1 by rfl,one_smul]
  · intro i
    have e := (h i).2
    rw [turn,rowSign,Fin.append_left] at e
    rw [orientedFactor,rowSign,Fin.append_right,show sign 0 = 1 by rfl,one_smul,
      Units.val_one,one_smul]
    have h' := congrArg (fun v : ℤ[G] => sign (d i) • v) e
    simpa only [smul_smul,sign_sq,one_smul] using h'

section Transfer
open KernelDuality.Faces DualCells
variable {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]

theorem pureOfTables (hk : 2 ≤ k) (a : Switch T B.ker D.ker k)
    (p : SmoothPDSpec.Dual (2*k+1) B.src V) (q : SmoothPDSpec.Dual (2*k+1) B.dst U)
    (s : Seq Q A D.dst) (hq : Stalk Q 0)
    (lo : ∀ i, i < 0 → B.dst.r i = 0) (hi : ∀ i, i < 0 → D.dst.r i = 0)
    (w : ZChain Z (2*k+1)) (z : ZChain W (2*k+1))
    (x : Read Z B.src) (y : Read W B.dst) (v : Read Z D.src) (t : Read W A)
    (hc : KernelDuality.Faces.Simple p (entries w x v))
    (ha : KernelDuality.Faces.Simple q (entries z y t))
    (hn : ∃ h, Change (entries z y (relabel s.quot t))
      (entries w (relabel B.chain x) (relabel D.chain v)) h) : PureRepresentatives a p := by
  obtain ⟨u,hu⟩ := KernelDuality.pull_exists p q B.chain
  obtain ⟨c,_,ec⟩ := hc
  obtain ⟨f,hf,ef⟩ := ha
  obtain ⟨h,hh⟩ := hn
  apply pureOfTransfer hk a p q u hu s hq f hf (comp D.chain c)
  refine ConeSwitch.tableHomotopy q lo hi _ _ ?_ ?_ hh
  · intro i j e l
    exact KernelDuality.pushedEntries p q B.chain D.chain u c hu w i j (by omega)
      (fun r => x i (front e r)) (fun r => v j (back e r)) (ec i j e) l
  · intro i j e l m
    have row : f.app j (Pi.single (q.index i j (by omega) l) 1) =
        z.sum fun r g => g • (bar (y i (front e r) l) • t j (back e r)) := by
      ext1 b
      rw [ef i j e]
      simp only [entries,pair,component,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rfl
    change s.quot.app j (f.app j _) m = _
    rw [row]
    simp only [Finsupp.sum,map_sum,map_zsmul,map_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,entries,pair,component,relabel]
    rfl
end Transfer
section Projection
open KernelDuality.Faces DualCells ConeSwitch
open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec
open CategoryTheory KTheoryFoundations.EquivariantPrismChainsSpec
open SmoothPDSpec (push)

theorem pureOfProjection {X Y : TopCat.{0}} [CWStructure Y] [ConnectedSpace Y]
    (φ : X ⟶ Y) (b : Y) (R L : Set X) (O N H : Set Y)
    {B D : Arrow (Pi1 Y b)} {T V U Q A : Chains (Pi1 Y b)}
    (hk : 2 ≤ k) (a : Switch T B.ker D.ker k)
    (p : SmoothPDSpec.Dual (2*k+1) B.src V) (q : SmoothPDSpec.Dual (2*k+1) B.dst U)
    (s : Seq Q A D.dst) (hq : Stalk Q 0)
    (lo : ∀ i, i < 0 → B.dst.r i = 0) (hi : ∀ i, i < 0 → D.dst.r i = 0)
    (w : ZChain (DeckSpec.Space φ.hom b) (2*k+1)) (z : ZChain (IdSpace b) (2*k+1))
    (x : Read (DeckSpec.Space φ.hom b) B.src) (y : Read (IdSpace b) B.dst)
    (v : Read (DeckSpec.Space φ.hom b) D.src) (t : Read (IdSpace b) A)
    (r : Read (IdSpace b) D.dst)
    (hc : KernelDuality.Faces.Simple p (entries w x v))
    (ha : KernelDuality.Faces.Simple q (entries z y t))
    (hx : Comm x) (hy : Comm y) (hr : Comm r)
    (gy : ∀ i j, Good (X := Y) (Y := Y) (f := ContinuousMap.id Y) (b := b)
      O (component (y i) j))
    (gr : ∀ i j, Good (X := Y) (Y := Y) (f := ContinuousMap.id Y) (b := b)
      N (component (r i) j))
    (fa : TrackOver φ b R (preRead φ b y) (relabel B.chain x))
    (fd : TrackOver φ b L (preRead φ b r) (relabel D.chain v))
    (ft : TrackOver (𝟙 Y) b H r (relabel s.quot t))
    (hw : push (down (X := X) (Y := Y) φ.hom b) (2*k+1) w ∈ PDSpec.cycles (X := X) L (2*k+1))
    (hz : push (down (X := Y) (Y := Y) (ContinuousMap.id Y) b) (2*k+1) z ∈
      PDSpec.cycles (X := Y) H (2*k+1))
    (u d : TubeTarget.Cy N (2*k+1))
    (eu : u.val = push φ.hom (2*k+1) (push (down (X := X) (Y := Y) φ.hom b) (2*k+1) w))
    (ed : d.val = push (down (X := Y) (Y := Y) (ContinuousMap.id Y) b) (2*k+1) z)
    (e : PDSpec.cls u = PDSpec.cls d) : PureRepresentatives a p := by
  apply pureOfTables hk a p q s hq lo hi w z x y v t hc ha
  obtain ⟨c,hc'⟩ := projectedFilling (Y := Y) (b := b) N
    (push (upMap (X := X) (Y := Y) φ.hom b) (2*k+1) w) z u d
    ((push_lift (X := X) (Y := Y) φ.hom b w).trans eu.symm) ed.symm e
  refine naturality y r _ _ _ hy hr (through_comm B.chain hx) ?_ fa fd N O gy gr H ft
    w z c hw hz hc'
  intro i j
  funext σ
  exact congrFun (hr i j) (SmoothCapTorsion.post (upMap (X := X) (Y := Y) φ.hom b) σ)
end Projection
section ExteriorTransfer
open KernelDuality.Faces DualCells ConeSwitch
open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec
open CategoryTheory KTheoryFoundations.EquivariantPrismChainsSpec
open KTheoryFoundations.RelativeObstructionStages
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion HRel.Spec C1_2.Spec
set_option maxHeartbeats 4000000

theorem exteriorPure :
  ∀ {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    [Finite (Σ n, Cell Y n)] {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ},
    2 ≤ k → 0 < m →
    ∀ (A Q : Subcomplex Y) (z : FundamentalClass A.carrier (2*k+1)),
    SmoothPDSpec.simplePair A _ z → Disjoint Q.carrier A.carrier →
    Q.carrier ⊆ skeleton Y 0 →
    ∀ (P : Representative (2*k+1) ξ) (a : Fin m → Tube P.M (k+1) (k+1))
      (v : Fin m → Y), Function.Injective v → Q.carrier = Set.range v →
    Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2) →
    ∀ (g h : C(P.M,Y)), (∀ i x, g (attach (a i) x) = v i) →
    PDSpec.pairDegreeOne (X := space P.M) (Y := TopCat.of Y) (TopCat.ofHom g) P.z z →
    ∀ J : g.Homotopy h, (∀ t i x, J (t,attach (a i) x) = g (attach (a i) x)) →
    (∀ t x, x ∈ bd P.M → J (t,x) ∈ A.carrier) →
    ∀ T : SimpleSpec.SmoothPair P.M (bd P.M), letI := T.cw
    Finite (Σ n, Cell P.M n) →
    ∀ (U S V : Subcomplex P.M), U.carrier = unionTubes a → S.carrier = seam a →
    V.carrier = exterior a → ∀ (b : Y) (ω : Orientations) (B D : Arrow (Pi1 Y b))
      (δ : Bases P.M b B) (σ : Bases P.M b D),
    ExteriorMap ω h V ∅ ∅ δ →
    ExteriorMap ω h V (S.carrier ∪ T.sub.carrier) (Q.carrier ∪ A.carrier) σ →
    ∀ {T' Z : Chains (Pi1 Y b)} (a' : Switch T' B.ker D.ker k)
      (p : SmoothPDSpec.Dual (2*k+1) B.src Z), PureRepresentatives a' p := by
  intro Y ty cy conn fin X ξ k m hk hm A Q z hz sep sk P a v iv hq hi g h hg deg J ht hbd T
  let := T.cw
  intro fm U S V hu hs hv b ω B D δ σ hB hD T' Z sw p
  let cv := subcomplexCWStructure V
  rcases hD with ⟨L,N,hL,hN,_,_,l,r,c,d,M,W,i,j,rows,ir,he,_⟩
  rcases hB with ⟨R,O,hR,hO,_,_,u,t,e,f,E,F,I,J',absRows,absIr,absHe,_⟩
  let φ : TopCat.of V ⟶ TopCat.of Y := TopCat.ofHom (h.comp (inclusion V))
  obtain ⟨C,K,s,t',f',F',J'',st,_,pushQ⟩ :=
    targetQuotient (cwR := d) (A := A) (Q := Q) (N := N) j sep hN sk v iv hq
  obtain ⟨Z',⟨q⟩⟩ := SmoothPD.Adjoint.dualExists (2*k+1) B.dst
  obtain ⟨x,y,ey,hx,xN,yN,ex,ey',eq⟩ :=
    CutExteriorClass.projected hk hm A Q z sep sk P a v iv hq hi g h hg deg
      J ht hbd T fm U S V hu hs hv L N hL hN
  obtain ⟨w,hw⟩ := KernelDuality.liftChain (X := TopCat.of V) (Y := TopCat.of Y) φ.hom b x.val
  obtain ⟨w',hw'⟩ := KernelDuality.liftChain (X := TopCat.of Y) (Y := TopCat.of Y)
    (ContinuousMap.id Y) b y.val
  refine pureOfProjection φ b R.carrier L.carrier O.carrier N.carrier A.carrier hk sw p q s st
    (by let := f; exact J'.negative) (by let := d; exact j.negative) w w'
    (CapFrameChangeSpec.value (X := TopCat.of V) (Y := TopCat.of Y) e I)
    (CapFrameChangeSpec.value (X := TopCat.of Y) (Y := TopCat.of Y) f J')
    (CapFrameChangeSpec.value (X := TopCat.of V) (Y := TopCat.of Y) c i)
    (CapFrameChangeSpec.value (X := TopCat.of Y) (Y := TopCat.of Y) f' J'')
    (CapFrameChangeSpec.value (X := TopCat.of Y) (Y := TopCat.of Y) d j)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ xN yN ?_ ?_ eq
  · exact CapFrameChange.independent (X := TopCat.of V) (Y := TopCat.of Y)
      L _ φ.hom b R hR ω x w hw
      (CutExteriorCap.simple hk hm A Q z hz sep sk P a v iv hq hi g h hg deg
        J ht hbd T fm U S V hu hs hv L hL x hx b w hw R hR ω)
      u l e c E M I i p
  · refine CapFrameChange.independent (X := TopCat.of Y) (Y := TopCat.of Y)
      A _ (ContinuousMap.id Y) b O hO ω y w' hw' ?_ t t' f f' F F' J' J'' q
    intro t₁ t₂ cw P₁ P₂ _ _ _ m₁ m₂ q'
    exact cover_simple (X := TopCat.of Y) (Y := TopCat.of Y) A _ z (ContinuousMap.id Y)
      b hz O A (.inl ⟨hO,rfl⟩) ω t₁ t₂ P₁ P₂ m₁ m₂ q' w' y ey hw'
  · exact @read_comm (TopCat.of V) (TopCat.of Y) cv b R ω φ.hom u e E B.src I
  · exact @read_comm (TopCat.of Y) (TopCat.of Y) cy b O ω (ContinuousMap.id Y) t f F B.dst J'
  · exact @read_comm (TopCat.of Y) (TopCat.of Y) cy b N ω (ContinuousMap.id Y) r d W D.dst j
  · exact @read_good (TopCat.of Y) (TopCat.of Y) cy b O ω (ContinuousMap.id Y) t f F B.dst J'
  · exact @read_good (TopCat.of Y) (TopCat.of Y) cy b N ω (ContinuousMap.id Y) r d W D.dst j
  · exact @rowTrack (TopCat.of V) (TopCat.of Y) cv cy φ b R O ω u t e f
      E F B.src B.dst I J' B.chain absRows absIr absHe
  · exact @rowTrack (TopCat.of V) (TopCat.of Y) cv cy φ b L N ω l r c d
      M W D.src D.dst i j D.chain rows ir he
  · exact @quotientTrack (TopCat.of Y) cy b A N ω t' r f' d F' W K D.dst J'' j s.quot pushQ
  · erw [hw]; exact x.property
  · erw [hw']; exact y.property
  · erw [hw]; exact ex
  · erw [hw']; exact ey'
end ExteriorTransfer


def project (a : Switch T A C k) : Map a.E C :=
  ⟨fun i => LinearMap.fst _ _ _ ∘ₗ (a.split.e i).symm.toLinearMap ∘ₗ a.toSplit.app i, by
    intro i x
    simp only [LinearMap.comp_apply,LinearMap.fst_apply,LinearEquiv.coe_coe,← a.toSplit.comm]
    obtain ⟨⟨u,v⟩,e⟩ := (a.split.e (i+1)).surjective (a.toSplit.app (i+1) x)
    rw [← e,a.bd,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]⟩

lemma liftCycle {f : Map A C} (hf : SimpleMaps.Equivalence f) (i : ℤ)
    (x : C.V (i+1)) (hx : C.d i x = 0) :
    ∃ y w, A.d i y = 0 ∧ f.app (i+1) y = x + C.d (i+1) w := by
  obtain ⟨g,_,H,h⟩ := hf
  refine ⟨g.app _ x,-H _ x,by rw [g.comm,hx,map_zero],?_⟩
  have e := h i x
  change x = f.app _ (g.app _ x) + _ + _ at e
  rw [hx,map_zero,add_zero] at e
  rw [map_neg,← sub_eq_add_neg,eq_sub_iff_add_eq]
  exact e.symm

lemma projectCycle (a : Switch T A C k) (i : ℤ) (x : C.V (i+1)) (hx : C.d i x = 0) :
    ∃ y w, a.E.d i y = 0 ∧ a.proj (i+1) y = x + C.d (i+1) w := by
  obtain ⟨y,w,hy,hw⟩ := liftCycle a.equiv i (a.split.e (i+1) (x,0))
    (by rw [a.bd,hx]; exact map_zero _)
  obtain ⟨⟨u,v⟩,rfl⟩ := (a.split.e (i+1+1)).surjective w
  refine ⟨y,u,hy,?_⟩
  rw [Switch.proj,hw,a.bd,map_add,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

lemma seamCycle (r : Seq A C R) (i : ℤ) (y : R.V (i+1)) (hy : R.d i y = 0)
    (l : ℤ) (hl : i = l+1) : KernelGeneratorsSpec.out A i (connecting r i y) = 0 := by
  subst i
  apply (KernelGeneratorsSpec.out_zero _ _ _).mpr
  have e : r.e (l+1) (connecting r (l+1) y,0) = C.d (l+1) (r.e (l+1+1) (0,y)) := by
    apply (r.e (l+1)).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact Prod.ext rfl ((r.proj _ _ _).trans hy).symm
  have h := congrArg (C.d l) e
  rw [r.inc,C.dd] at h
  exact congrArg Prod.fst ((r.e l).injective (h.trans (map_zero _).symm))

lemma representMiddle (hk : 2 ≤ k) (c : SeamTopSpec.Product A k m)
    (x : A.V k) (hx : KernelGeneratorsSpec.out A k x = 0) :
    ∃ u v, x = c.middle u + A.d k v := by
  have lift (i : ℤ) (z : A.V i) (hz : KernelGeneratorsSpec.out A i z = 0) :
      ∃ t w, z = c.map.app i t + A.d i w := by
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    obtain ⟨g,_,H,h⟩ := (torsionExistsIff c.map).mp ⟨_,c.simple⟩
    have e := h j z
    rw [(KernelGeneratorsSpec.out_zero _ _ _).mp hz,map_zero,add_zero] at e
    exact ⟨g.app _ z,H _ z,e⟩
  obtain ⟨t,w,ht⟩ := lift k x hx
  obtain ⟨⟨u,v⟩,rfl⟩ := (c.split.e k).surjective t
  rw [c.top.zero k (by omega) u] at ht
  refine ⟨v ∘ c.midIndex,w,?_⟩
  change x = c.map.app k (c.split.e k (0,(v ∘ c.midIndex) ∘ c.midIndex.symm)) + _
  simpa [Function.comp_def] using ht

theorem middleOfSource {q : Diagram s B R'} {l : Diagram L R' D}
    {r : Seq s.ker B.ker R'.ker} {j : Seq L.ker R'.ker D.ker}
    (hk : 2 ≤ k) (hr : Induced q r) (hj : Induced l j) (hsj : torsion j.quot 0)
    (c : SeamTopSpec.Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0))
    (a : Switch c.T B.ker D.ker k) (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (cap : Map V D.src) (hc : CapBoundary q l c idx a p cap)
    (hp : PureRepresentatives a p) (hs : SourcePairing q l c p cap) :
    Middle r j.quot c a := by
  constructor
  · intro x hx
    obtain ⟨ξ,w,hξ,hw⟩ := projectCycle a k x hx
    obtain ⟨y,b,hy,hb⟩ := liftCycle ((torsionExistsIff j.quot).mp ⟨_,hsj⟩) k x hx
    obtain ⟨u,v,hv⟩ := representMiddle hk c _ (seamCycle r k y hy ((k : ℤ)-1) (by omega))
    exact ⟨ξ,y,u,w,hξ,hw,hy,⟨b,hb⟩,v,hv⟩
  obtain ⟨ε,he⟩ := hs
  obtain ⟨δ,hδ⟩ : ∃ δ : ℤ, SeamTopSpec.sign δ = (ε : ℤ) := by
    rcases Int.units_eq_one_or ε with h|h
    · exact ⟨0,by rw [h]; rfl⟩
    · exact ⟨1,by rw [h]; rfl⟩
  refine ⟨δ,?_⟩
  rintro y hy v x ⟨hv,⟨t,ht⟩,f,hf⟩ z
  obtain ⟨u,w,hu,hpure⟩ := hp y hy
  obtain ⟨b,pull,d,hb,hpull,hd'⟩ := (hc.1 u hu).2 _ hpure
  let n := (k : ℤ)+1
  have e : l.src.quot.app n ((source R').app n v) =
      cap.app n (u+pull) +
      D.src.d n (d + (source D).app (n+1) ((project a).app (n+1) w + t)) := by
    change (source D).app n ((project a).app n (y - a.E.d n w)) =
      cap.app n (u+pull) + D.src.d n d at hd'
    change j.quot.app n v = (project a).app n y + D.ker.d n t at ht
    rw [map_sub,← (project a).comm,map_sub,← (source D).comm] at hd'
    rw [← source_quot hj,ht,map_add,← (source D).comm,
       map_add (D.src.d n),map_add ((source D).app (n+1)),map_add (D.src.d n),
       ← add_assoc (cap.app n _) (D.src.d n d),← hd',← add_assoc (_ - _ : D.src.V n),sub_add_cancel]
  have e' : connecting q.src k ((source R').app n v) =
      (source s).app k (c.middle x) + s.src.d k ((source s).app n f) := by
    change connecting r k v = _ at hf
    rw [← source_connecting hr,hf,map_add,← (source s).comm]
  have hz := he (u+pull) (by rw [map_add,hu,pullClosed p b pull hb hpull,add_zero])
    ((source R').app n v) (by rw [(source R').comm,hv,map_zero]) ⟨_,e⟩ x ⟨_,e'⟩ z
  have ez := reduceEvaluation a p r c y w u hpure b pull hb hpull z
  dsimp only at ez
  rw [source_split hr,map_zero] at ez
  rw [hz,ez,barEval,hδ]
  rfl

lemma orientedBoundary (q : Diagram s B R') (l : Diagram L R' D)
    (c : SeamTopSpec.Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0))
    (a : Switch c.T B.ker D.ker k) (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (cap : Map V D.src) (hc : CapBoundary q l c idx a p cap) (d : Fin m → ℤ) :
    CapBoundary q l (orient c d) idx a p cap := by
  have ef (i : Fin m) : (orient c d).fund i = c.fund i := by
    unfold SeamTopSpec.Product.fund
    rw [orientedTop]
    rfl
  obtain ⟨h,t,ht,he⟩ := hc
  refine ⟨h,t,ht,?_⟩
  intro u hu i
  rw [ef]
  exact he u hu i

set_option maxHeartbeats 4000000 in
theorem finish : SeamMiddleAlgebraSpec.statement := by
  intro Y ty cy conn fin X ξ k m hk hm A Q z hz sep sk P a v iv hq hi g h hg deg J ht hbd T
  let := T.cw
  intro fm U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l hS hB hR hL hD cq cl
    r j hr hj sj _ _ c idx sw geom data adj Z p cap hcap tests
  have hp := exteriorPure hk hm A Q z hz sep sk P a v iv hq hi g h hg deg J ht hbd T
    fm U S V hu hs hv b ω B D δ σ hB hD sw p
  obtain ⟨f,hf,hb⟩ := coordinateMap c (vertices sk hS)
  obtain ⟨d,hd⟩ := tests f hb hf
  refine ⟨orient c d,idx,sw,orientedGeometric geom d,?_,?_,?_⟩
  · let := KTheoryFoundations.RelativeObstructionStages.subcomplexCWStructure V
    obtain ⟨O,K,hO,hK,x,w,u,v',cw,M,C,r0,e,Z',p',cap',hx,hw,hδ,hσ,tc,mat,cb⟩ := data
    exact ⟨O,K,hO,hK,x,w,u,v',cw,M,C,r0,e,Z',p',cap',hx,hw,hδ,hσ,tc,mat,
      orientedBoundary q l c idx sw p' cap' cb d⟩
  · rw [orientedTop]
    exact adj
  · exact middleOfSource hk hr hj sj (orient c d) idx sw p cap
      (orientedBoundary q l c idx sw p cap hcap d) hp
      (pairingOfTests q l c p cap f hf hb d hd)

end IndexGeometry.TOP08.SeamMiddleAlgebra
