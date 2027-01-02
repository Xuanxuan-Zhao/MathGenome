import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelBlockSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelInducedRead
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CapSection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SmoothPD
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.KernelDuality
open SimpleMaps KernelSpec SmoothPDSpec DeckSpec KernelDualitySpec
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {G : Type} [Group G] {A B C D U V K L : Chains G}

open SmoothCapTorsion (cover evaluate evaluate_diagonal evaluate_left evaluate_right row_apply)
open P202Specs.CupProduct P202Specs.AlexanderWhitney

theorem boundary : Boundary := by
  intro X _ _ b A B C D P Q p q n w e j k
  have he := DFunLike.congr_fun (P202.CupProduct.chainDiagonal_boundary ℤ (cover b) n) w
  have hz := congrArg (fun z : Total ℤ (cover b) (cover b) n =>
    evaluate P Q j k (z ⟨(p,q),e⟩)) he
  change evaluate P Q j k (leftBoundary ℤ (cover b) (cover b) p q
      (chainDiagonal ℤ (cover b) (n+1) w ⟨(p+1,q),by omega⟩) +
    (-1 : ℤ)^p • rightBoundary ℤ (cover b) (cover b) p q
      (chainDiagonal ℤ (cover b) (n+1) w ⟨(p,q+1),by omega⟩)) = _ at hz
  rw [map_add,map_smul,evaluate_left,evaluate_right] at hz
  simpa only [cover,LinearMap.comp_apply,evaluate_diagonal] using hz

theorem orthogonal : Orthogonal := by
  intro G _ A B U V K n p k E F u hu s i e a y x ha hx
  rw [LinearMap.mem_ker,k.bd,← map_zero (k.e s),(k.e s).injective.eq_iff] at hx
  have hp : p.app (s+1) x = - B.d (s+1) y := by
    have h := congrArg Prod.fst hx
    simp only [Prod.fst_zero,neg_eq_zero] at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  let J := F.index (s+1) (i+1) e
  have closed (t : Fin (B.r (s+1+1))) :
      ∑ j, a (J j) * bar (B.d (s+1) (Pi.single t 1) j) = 0 := by
    have h := congrFun ha (F.index (s+1+1) i (by omega) t)
    rw [row_apply,← Equiv.sum_comp J] at h
    change (∑ j, a (J j) * U.d i (Pi.single (F.index (s+1) (i+1) e j) 1) _) = 0 at h
    simp only [F.diff,mul_smul_comm,← Finset.smul_sum] at h
    rcases show (s+1+1)%2 = 0 ∨ (s+1+1)%2 = 1 by omega with h'|h' <;>
      simpa [h'] using h
  calc
    _ = ∑ j, a (J j) * bar (p.app (s+1) x j) := by
      simp_rw [row_apply (u.app _) a,← Equiv.sum_comp J,Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [J,hu (s+1) (i+1) e,row_apply (p.app _) x,map_sum,DeckChains.bar_mul,Finset.mul_sum,mul_assoc]
    _ = 0 := by
      rw [hp]
      simp only [Pi.neg_apply,map_neg,mul_neg,Finset.sum_neg_distrib,row_apply (B.d _) y,
        map_sum,DeckChains.bar_mul,Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,closed,zero_mul,Finset.sum_const_zero,neg_zero]

open BasedComplex SimpleMaps.Double
open private joinRows joinBasis succAll shiftExists addition shearedStack inclusion sectionMap
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
open private middleExact idZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel

section Filter
variable {P Q : BasedComplex G}

def tilt (r : Graded P Q) (i : ℤ) :
    (P.V i × Q.V i) ≃ₗ[ℤ[G]] (P.V i × Q.V i) :=
  (LinearEquiv.prodComm _ _ _).trans
    ((shear (r i)).symm.trans (LinearEquiv.prodComm _ _ _))

/-- Assemble a cone from two acyclic subquotients, allowing one triangular
change in the compatible bases. -/
theorem filtered (f : Map C D)
    (M : P.Split) (N : Q.Split) (m : Presentation M) (n : Presentation N)
    (hm : value M m = 0) (hn : value N n = 0)
    (r : Graded P Q)
    (a : ∀ i, (D.V (i+1) × C.V i) ≃ₗ[ℤ[G]] (P.V (i+1) × Q.V (i+1)))
    (std : ∀ i, Standard ((a i).trans (joinRows finSumFinEquiv)))
    (b : ∀ i, (P.V (i+1) × Q.V (i+1)) ≃ₗ[ℤ[G]] (D.V (i+1) × C.V i))
    (hb : ∀ i x y, a i (b i (x,y)) = (x,y + r (i+1) x))
    (bd : ∀ i x y, ∃ z, (y = 0 → z = P.d (i+1) x) ∧
      coneD (C.d i) (D.d (i+1)) (f.app (i+1)) (b (i+1) (x,y)) =
        b i (z,Q.d (i+1) y)) : torsion f 0 := by
  let R := fun i => P.r i + Q.r i
  have hR : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → R i = 0 := by
    obtain ⟨s,t,u⟩ := P.bounded
    obtain ⟨v,w,z⟩ := Q.bounded
    refine ⟨min s v,max t w,fun i hi => ?_⟩
    unfold R
    rw [u _ (by omega),z _ (by omega)]
  let e := fun i => joinRows (G := G)
    (finSumFinEquiv : Fin (P.r i) ⊕ Fin (Q.r i) ≃ Fin (R i))
  let w := fun i => (a i).trans (e (i+1))
  let t := fun i => (tilt r i).trans (e i)
  have wt (i : ℤ) x y : w i (b i (x,y)) = t (i+1) (x,y) := by
    change e _ (a i _) = _
    rw [hb]
    rfl
  obtain ⟨d,hd⟩ := shiftExists
    (fun i => (Fin (R (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (R i) → ℤ[G]))
    (fun i => (w i).toLinearMap ∘ₗ coneD (C.d i) (D.d (i+1)) (f.app (i+1))
      ∘ₗ (w (i+1)).symm.toLinearMap)
  have db (i : ℤ) z : d (i+1) (w (i+1) z) =
      w i (D.d (i+1) z.1 + f.app (i+1) z.2,-C.d i z.2) := by
    rw [hd]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    erw [LinearEquiv.symm_apply_apply]
    rfl
  have dt (i : ℤ) x y : ∃ z, (y = 0 → z = P.d (i+1) x) ∧
      d (i+1) (t (i+1+1) (x,y)) = t (i+1) (z,Q.d (i+1) y) := by
    obtain ⟨z,hz,h⟩ := bd i x y
    refine ⟨z,hz,?_⟩
    rw [← wt,← wt,db,← h]
    rfl
  have dd : ∀ i x, d i (d (i+1) x) = 0 := by
    apply succAll
    intro i x
    obtain ⟨⟨y,z⟩,rfl⟩ := (w (i+1+1)).surjective x
    rw [db,db]
    simp [D.dd,C.dd,f.comm]
    exact map_zero (w i)
  have ci : ∀ i x, d i (t (i+1) (x,0)) = t i (P.d i x,0) := by
    apply succAll
    intro i x
    obtain ⟨z,hz,h⟩ := dt i x 0
    rwa [hz rfl,map_zero] at h
  have cq : ∀ i x y, ((t i).symm (d i (t (i+1) (x,y)))).2 = Q.d i y := by
    apply succAll
    intro i x y
    obtain ⟨z,_,h⟩ := dt i x y
    rw [h,LinearEquiv.symm_apply_apply]
  let T := BasedComplex.ofBounded R hR d (middleExact (A := P) (B := Q) d t dd ci cq)
  obtain ⟨O⟩ := hasSplit T
  obtain ⟨W⟩ := hasPresentation O
  refine ⟨T,⟨w,std,fun i y x => db i (y,x)⟩,O,W,?_⟩
  rw [addition (A := P) (B := Q) (T := T) t ci cq _ M O N m W n,hm,hn,add_zero]
  exact shearedStack (T := T) e (fun i => ⟨_,joinBasis _⟩) r t (fun _ _ _ => rfl)

end Filter

section Perm
local notation "R" => ℤ[G]
local notation:max "W" n:max => (Fin n → R)
variable {a b c d m n s t : ℕ}

def exchange (A B C D : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [Module R A] [Module R B] [Module R C] [Module R D] :
    ((A × B) × (C × D)) ≃ₗ[R] ((C × B) × (A × D)) where
  toFun z := ((z.2.1,z.1.2),(z.1.1,z.2.2))
  invFun z := ((z.2.1,z.1.2),(z.1.1,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def exchangeIdx (A B C D : Type) : ((A ⊕ B) ⊕ (C ⊕ D)) ≃ ((C ⊕ B) ⊕ (A ⊕ D)) where
  toFun
    | .inl (.inl x) => .inr (.inl x)
    | .inl (.inr x) => .inl (.inr x)
    | .inr (.inl x) => .inl (.inl x)
    | .inr (.inr x) => .inr (.inr x)
  invFun
    | .inl (.inl x) => .inr (.inl x)
    | .inl (.inr x) => .inl (.inr x)
    | .inr (.inl x) => .inl (.inl x)
    | .inr (.inr x) => .inr (.inr x)
  left_inv := by rintro ((_|_)|(_|_)) <;> rfl
  right_inv := by rintro ((_|_)|(_|_)) <;> rfl

lemma interleave (l : (W a × W b) ≃ₗ[R] W m) (k : (W c × W d) ≃ₗ[R] W n)
    (p : (W a × W c) ≃ₗ[R] W s) (q : (W b × W d) ≃ₗ[R] W t)
    (h : (W m × W n) ≃ₗ[R] (W s × W t))
    (hl : Standard l) (hk : Standard k) (hp : Standard p) (hq : Standard q)
    (hh : ∀ a b c d, h (l (a,b),k (c,d)) = (p (a,c),q (b,d))) :
    Standard (h.trans (joinRows finSumFinEquiv)) := by
  obtain ⟨L,la,lb⟩ := hl
  obtain ⟨K,kc,kd⟩ := hk
  obtain ⟨P,pa,pc⟩ := hp
  obtain ⟨Q,qb,qd⟩ := hq
  obtain ⟨jl,jr⟩ := joinBasis (G := G) (finSumFinEquiv : Fin s ⊕ Fin t ≃ Fin (s+t))
  have lz : l (0,0) = 0 := map_zero _
  have kz : k (0,0) = 0 := map_zero _
  have pz : p (0,0) = 0 := map_zero _
  have qz : q (0,0) = 0 := map_zero _
  let σ := (Equiv.sumCongr L.symm K.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.sumCongr P Q).trans finSumFinEquiv))
  refine ⟨σ,?_,?_⟩
  · intro j
    obtain ⟨j,rfl⟩ := L.surjective j
    rw [LinearEquiv.trans_apply,← kz]
    cases j with
    | inl j => rw [← la,hh,pa,qz,jl]; simp [σ]
    | inr j => rw [← lb,hh,qb,pz,jr]; simp [σ]
  · intro j
    obtain ⟨j,rfl⟩ := K.surjective j
    rw [LinearEquiv.trans_apply,← lz]
    cases j with
    | inl j => rw [← kc,hh,pc,qz,jl]; simp [σ]
    | inr j => rw [← kd,hh,qd,pz,jr]; simp [σ]

lemma interchange (l : (W a × W b) ≃ₗ[R] W m) (k : (W c × W d) ≃ₗ[R] W n)
    (p : (W c × W b) ≃ₗ[R] W s) (q : (W a × W d) ≃ₗ[R] W t)
    (h : (W m × W n) ≃ₗ[R] (W s × W t))
    (hl : Standard l) (hk : Standard k) (hp : Standard p) (hq : Standard q)
    (hh : ∀ a b c d, h (l (a,b),k (c,d)) = (p (c,b),q (a,d))) :
    Standard (h.trans (joinRows finSumFinEquiv)) := by
  obtain ⟨L,la,lb⟩ := hl
  obtain ⟨K,kc,kd⟩ := hk
  obtain ⟨P,pc,pb⟩ := hp
  obtain ⟨Q,qa,qd⟩ := hq
  obtain ⟨jl,jr⟩ := joinBasis (G := G) (finSumFinEquiv : Fin s ⊕ Fin t ≃ Fin (s+t))
  have lz : l (0,0) = 0 := map_zero _
  have kz : k (0,0) = 0 := map_zero _
  have pz : p (0,0) = 0 := map_zero _
  have qz : q (0,0) = 0 := map_zero _
  let σ := (Equiv.sumCongr L.symm K.symm).trans
    ((exchangeIdx _ _ _ _).trans ((Equiv.sumCongr P Q).trans finSumFinEquiv))
  refine ⟨σ,?_,?_⟩
  · intro j
    obtain ⟨j,rfl⟩ := L.surjective j
    rw [LinearEquiv.trans_apply,← kz]
    cases j with
    | inl j => rw [← la,hh,qa,pz,jr]; simp [σ,exchangeIdx]
    | inr j => rw [← lb,hh,pb,qz,jl]; simp [σ,exchangeIdx]
  · intro j
    obtain ⟨j,rfl⟩ := K.surjective j
    rw [LinearEquiv.trans_apply,← lz]
    cases j with
    | inl j => rw [← kc,hh,pc,qz,jl]; simp [σ,exchangeIdx]
    | inr j => rw [← kd,hh,qd,pz,jr]; simp [σ,exchangeIdx]
end Perm

variable {H : Chains G} (h : Map V C) (r : Map C D)
    (k : Fiber r K) (a : Fiber (comp r h) H)

def forward : Map H K where
  app i := (k.e i).toLinearMap ∘ₗ
    ((LinearMap.id.prodMap (h.app i)) ∘ₗ (a.e i).symm.toLinearMap)
  comm := by
    intro i z
    obtain ⟨⟨y,x⟩,rfl⟩ := (a.e (i+1)).surjective z
    simp [a.bd,k.bd,h.comm,comp]

lemma forward_eq (i : ℤ) y x :
    (forward h r k a).app i (a.e i (y,x)) = k.e i (y,h.app i x) := by
  simp [forward]

include k a in
theorem forward_simple (hh : torsion h 0) : torsion (forward h r k a) 0 := by
  obtain ⟨P,p,M,m,hm⟩ := idZero (Kernel.desuspend D)
  obtain ⟨Q,q,N,n,hn⟩ := hh
  let t := fun i => ((k.e (i+1)).symm.prodCongr (a.e i).symm).trans
    ((LinearEquiv.prodProdProdComm _ _ _ _ _).trans ((p.e i).prodCongr (q.e i)))
  have te (i : ℤ) y x b v : t i (k.e (i+1) (y,x),a.e i (b,v)) =
      (p.e i (y,b),q.e i (x,v)) := by simp [t]
  have tb (i : ℤ) y b x v : (t i).symm (p.e i (y,b),q.e i (x,v)) =
      (k.e (i+1) (y,x),a.e i (b,v)) := (t i).symm_apply_eq.mpr (te _ _ _ _ _).symm
  refine filtered (forward h r k a) M N m n hm hn (fun _ => 0) t
    (fun i => interleave _ _ _ _ _ (k.basis _) (a.basis _) (p.basis i) (q.basis i) (te i))
    (fun i => (t i).symm) (by simp) ?_
  intro i z w
  obtain ⟨⟨y,b⟩,rfl⟩ := (p.e (i+1)).surjective z
  obtain ⟨⟨x,v⟩,rfl⟩ := (q.e (i+1)).surjective w
  refine ⟨p.e i (-(D.d (i+1+1) y + r.app (i+1+1) x) + b,
    D.d (i+1) b + r.app (i+1) (h.app (i+1) v)),?_,?_⟩
  · intro hw
    have hw' := (q.e (i+1)).injective (hw.trans (map_zero _).symm)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hw'
    simp [p.boundary,Kernel.desuspend,identity]
  rw [tb,q.boundary,tb]
  change (K.d _ _ + (forward h r k a).app _ _, -H.d _ _) = _
  simp only [LinearMap.fst_apply,LinearMap.snd_apply]
  rw [k.bd,forward_eq,a.bd,← map_add,← map_neg]
  simp [comp]

variable (u : Map U V) (l : CoFiber u L)

include a l in
theorem backward_exists : ∃ f : Map H L, ∀ i y x,
    f.app (i+1) (a.e (i+1) (y,x)) = l.e i (x,0) := by
  obtain ⟨b,hb⟩ := shiftExists (fun i => H.V i →ₗ[ℤ[G]] L.V i)
    (fun j => (l.e j).toLinearMap ∘ₗ LinearMap.inl _ _ _ ∘ₗ
      LinearMap.snd _ _ _ ∘ₗ (a.e (j+1)).symm.toLinearMap)
  have be (i : ℤ) y x : b (i+1) (a.e (i+1) (y,x)) = l.e i (x,0) := by
    rw [hb]
    simp
  refine ⟨⟨b,?_⟩,be⟩
  apply succAll
  intro i z
  obtain ⟨⟨y,x⟩,rfl⟩ := (a.e (i+1+1)).surjective z
  rw [be,l.bd,a.bd,be]
  simp

theorem backward_simple (f : Map H L)
    (hf : ∀ i y x, f.app (i+1) (a.e (i+1) (y,x)) = l.e i (x,0))
    (hg : torsion (comp r (comp h u)) 0) : torsion f 0 := by
  obtain ⟨P,p,M,m,hm⟩ := hg
  obtain ⟨Q,q,N,n,hn⟩ := idZero V
  let t := fun i => ((l.e i).symm.prodCongr (a.e i).symm).trans
    ((exchange _ _ _ _).trans ((p.e i).prodCongr (q.e i)))
  have te (i : ℤ) z b y v : t i (l.e i (z,b),a.e i (y,v)) =
      (p.e i (y,b),q.e i (z,v)) := by simp [t,exchange]
  obtain ⟨s,hs⟩ := shiftExists (fun i => P.V i →ₗ[ℤ[G]] Q.V i)
    (fun i => (q.e i).toLinearMap ∘ₗ LinearMap.inr _ _ _ ∘ₗ u.app i ∘ₗ
      LinearMap.snd _ _ _ ∘ₗ (p.e i).symm.toLinearMap)
  have se (i : ℤ) y b : s (i+1) (p.e i (y,b)) = q.e i (0,u.app i b) := by
    rw [hs]
    simp
  let c := fun i => (tilt s (i+1)).trans (t i).symm
  have tc (i : ℤ) x y : t i (c i (x,y)) = (x,y + s (i+1) x) := by
    simp [c,tilt,shear]
  have ce (i : ℤ) y b z v : c i (p.e i (y,b),q.e i (z,v)) =
      (l.e i (z,b),a.e i (y,v + u.app i b)) := by
    apply (t i).injective
    rw [tc,te,se,← map_add]
    simp
  refine filtered f M N m n hm hn s t
    (fun i => interchange _ _ _ _ _ (l.basis _) (a.basis _) (p.basis i) (q.basis i) (te i))
    c tc ?_
  intro i x w
  obtain ⟨⟨y,b⟩,rfl⟩ := (p.e (i+1)).surjective x
  obtain ⟨⟨z,v⟩,rfl⟩ := (q.e (i+1)).surjective w
  refine ⟨p.e i (D.d (i+1) y + (comp r h).app (i+1) (v + u.app (i+1) b),-U.d i b),?_,?_⟩
  · intro hw
    have hw' := (q.e (i+1)).injective (hw.trans (map_zero _).symm)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hw'
    simp [p.boundary,comp]
  rw [ce,q.boundary,ce]
  change (L.d _ _ + f.app _ _, -H.d _ _) = _
  simp only [LinearMap.fst_apply,LinearMap.snd_apply]
  rw [l.bd,hf,a.bd,← map_add,← map_neg (a.e i)]
  rw [Prod.neg_mk]
  simp only [Prod.mk_add_mk,neg_neg,map_add,map_neg,u.comm,identity,LinearMap.id_apply,add_zero]
  simp only [Prod.mk.injEq,(l.e i).injective.eq_iff,(a.e i).injective.eq_iff]
  all_goals repeat' first | constructor | abel

theorem comparison : Comparison := by
  intro G _ U V C D K L u h r g k l hh hg hnat
  have ht := (chainHomotopyProof _ _ hnat 0).mpr hg
  obtain ⟨d,_,hd⟩ := (torsionExistsIff _).mp ⟨0,ht⟩
  obtain ⟨H,⟨a⟩⟩ := Kernel.existsFiberProof (comp r h)
  obtain ⟨f,hf⟩ := backward_exists h r a u l
  have ft := backward_simple h r a u l f hf ht
  obtain ⟨e,he,he'⟩ := (torsionExistsIff _).mp ⟨0,ft⟩
  have et := chainInverseProof f e he he' ft
  let j := comp (comp h u) d
  let b := comp (forward h r k a) e
  have bt : torsion b 0 := by
    simpa only [add_zero] using chainCompositionProof _ _ _ _ et (forward_simple h r k a hh)
  refine ⟨j,b,CapSection.strictify r k j hd,bt,?_⟩
  intro i v y hv hy
  let z := a.e (i+1) (y,v)
  have hz : H.d i z = 0 := by
    unfold z
    rw [a.bd,hv,show (comp r h).app (i+1) v = r.app (i+1) (h.app (i+1) v) from rfl,hy]
    rw [neg_zero]; exact map_zero _
  obtain ⟨s,hs⟩ := he
  have hh' := hs i z
  rw [hz,map_zero,add_zero] at hh'
  change z = e.app _ (f.app _ (a.e (i+1) (y,v))) + _ at hh'
  rw [hf] at hh'
  refine ⟨-(forward h r k a).app (i+1+1) (s (i+1) z),?_⟩
  change (forward h r k a).app (i+1) (e.app _ _) = _
  rw [map_neg,(forward h r k a).comm,← forward_eq h r k a,← sub_eq_add_neg,← map_sub]
  exact congrArg ((forward h r k a).app _) (eq_sub_of_add_eq hh'.symm)

section Duality
open SmoothPD.Adjoint
variable {n : ℕ} {T : Chains G}

theorem cofiber_exists (u : Map U V) : ∃ L, Nonempty (CoFiber u L) := by
  let R := fun i => V.r i + U.r (i-1)
  have hr : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → R i = 0 := by
    obtain ⟨s,t,a⟩ := U.bounded
    obtain ⟨v,w,b⟩ := V.bounded
    refine ⟨min (s+1) v,max (t+1) w,fun i hi => ?_⟩
    unfold R
    rw [a _ (by omega),b _ (by omega)]
  let σ := fun i => (finSumFinEquiv : Fin (V.r (i+1)) ⊕ Fin (U.r i) ≃ _).trans
    (finCongr (show V.r (i+1) + U.r i = R (i+1) by simp [R]))
  let e := fun i => joinRows (G := G) (σ i)
  obtain ⟨d,hd⟩ := shiftExists (fun i =>
    (Fin (R (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (R i) → ℤ[G]))
    (fun i => (e i).toLinearMap ∘ₗ coneD (U.d i) (V.d (i+1)) (-u.app (i+1))
      ∘ₗ (e (i+1)).symm.toLinearMap)
  have db (i : ℤ) v a : d (i+1) (e (i+1) (v,a)) =
      e i (V.d (i+1) v - u.app (i+1) a,-U.d i a) := by
    rw [hd]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    erw [LinearEquiv.symm_apply_apply]
    rw [sub_eq_add_neg]
    rfl
  have dd : ∀ i x, d i (d (i+1) x) = 0 := by
    apply succAll
    intro i x
    obtain ⟨⟨v,a⟩,rfl⟩ := (e (i+1+1)).surjective x
    rw [db,db]
    simp [V.dd,U.dd,u.comm]
  exact ⟨⟨R,hr,d,dd⟩,⟨⟨e,fun i => ⟨σ i,joinBasis _⟩,db⟩⟩⟩

theorem pull_exists (E : Dual n A V) (F : Dual n B U) (p : Map A B) :
    ∃ u, Pull E F p u := by
  have rows (i : ℤ) : ∃ b : U.V i →ₗ[ℤ[G]] V.V i,
      ∀ (s : ℤ) (e : s+i=n) j k, b (Pi.single (F.index s i e j) 1) (E.index s i e k) =
        bar (p.app s (Pi.single k 1) j) := by
    let s : ℤ := n-i
    have e : s+i=n := by dsimp [s];omega
    obtain ⟨b,hb⟩ := byEntries (fun j k =>
      bar (p.app s (Pi.single ((E.index s i e).symm k) 1) ((F.index s i e).symm j)))
    refine ⟨b,?_⟩
    intro t ht j k
    have : t = s := by omega
    subst t
    rw [hb,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  choose b hb using rows
  refine ⟨⟨b,?_⟩,fun s i => hb i s⟩
  intro i x
  suffices (V.d i).comp (b (i+1)) = (b i).comp (U.d i) from DFunLike.congr_fun this x
  apply extRows
  intro j k
  let s : ℤ := n-(i+1)
  have e : s+(i+1)=n := by dsimp [s];omega
  obtain ⟨a,rfl⟩ := (F.index s (i+1) e).surjective j
  obtain ⟨c,rfl⟩ := (E.index (s+1) i (by omega)).surjective k
  have hc := congrFun (p.comm s (Pi.single c 1)) a
  rw [row_apply (B.d s),row_apply (p.app s)] at hc
  have H := congrArg (fun z => sign (s+1) • bar z) hc.symm
  simp only [map_sum,Finset.smul_sum,DeckChains.bar_mul] at H
  rw [LinearMap.comp_apply,LinearMap.comp_apply,row_apply (V.d i),row_apply (b i),
    ← Equiv.sum_comp (E.index s (i+1) e),← Equiv.sum_comp (F.index (s+1) i (by omega))]
  simp only [hb _ s e,hb i (s+1) (by omega),E.diff s i e,F.diff s i e,
    smul_mul_assoc,mul_smul_comm]
  exact H

def ev {m l : ℕ} (e : Fin m ≃ Fin l) (v : Fin l → ℤ[G]) (x : Fin m → ℤ[G]) :=
  ∑ j, v (e j) * bar (x j)

lemma ev_ext {m l : ℕ} (e : Fin m ≃ Fin l) (v w : Fin l → ℤ[G])
    (h : ∀ x, ev e v x = ev e w x) : v = w := by
  funext j
  obtain ⟨j,rfl⟩ := e.surjective j
  have one : bar (1 : ℤ[G]) = 1 := by
    rw [MonoidAlgebra.one_def]
    simp [bar]
  simpa [ev,Pi.single_apply,apply_ite bar,one] using h (Pi.single j 1)

lemma ev_natural {m n l t : ℕ} (e : Fin m ≃ Fin l) (f : Fin n ≃ Fin t)
    (p : (Fin n → ℤ[G]) →ₗ[ℤ[G]] (Fin m → ℤ[G]))
    (b : (Fin l → ℤ[G]) →ₗ[ℤ[G]] (Fin t → ℤ[G])) (s : ℤ)
    (h : ∀ j k, b (Pi.single (e j) 1) (f k) = s • bar (p (Pi.single k 1) j))
    (v : Fin l → ℤ[G]) (x : Fin n → ℤ[G]) :
    ev f (b v) x = s • ev e v (p x) := by
  unfold ev
  simp_rw [row_apply b v,← Equiv.sum_comp e,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [h,row_apply p x,map_sum,DeckChains.bar_mul,Finset.mul_sum,
    mul_smul_comm,smul_mul_assoc,Finset.smul_sum,mul_assoc]

lemma ev_d (E : Dual n A V) (s i : ℤ) (h : s+(i+1)=n) v x :
    ev (E.index (s+1) i (by omega)) (V.d i v) x =
      sign (s+1) • ev (E.index s (i+1) h) v (A.d s x) :=
  ev_natural _ _ _ _ _ (E.diff s i h) v x

lemma coord_std {m n l : ℕ}
    (e : ((Fin m → ℤ[G]) × (Fin n → ℤ[G])) ≃ₗ[ℤ[G]] (Fin l → ℤ[G]))
    (he : Standard e) :
    ∃ σ : (Fin m ⊕ Fin n) ≃ Fin l, ∀ x y,
      (∀ j, e (x,y) (σ (.inl j)) = x j) ∧ ∀ j, e (x,y) (σ (.inr j)) = y j := by
  obtain ⟨σ,hx,hy⟩ := he
  refine ⟨σ,fun x y => ?_⟩
  have expand {r : ℕ} (a : Fin r → ℤ[G]) : a = ∑ j, a j • Pi.single j (1 : ℤ[G]) := by
    ext j : 1
    simp [Finset.sum_apply,Pi.single_apply]
  have aux : e (x,y) = ∑ j, x j • Pi.single (σ (.inl j)) (1 : ℤ[G]) +
      ∑ j, y j • Pi.single (σ (.inr j)) (1 : ℤ[G]) := by
    rw [show (x,y) = (x,0) + (0,y) by simp,map_add]
    congr 1
    · conv_lhs => rw [expand x]
      simp only [← hx,← map_smul,← map_sum,Prod.smul_mk,smul_zero]
      congr 1; apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum]
    · conv_lhs => rw [expand y]
      simp only [← hy,← map_smul,← map_sum,Prod.smul_mk,smul_zero]
      congr 1; apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum]
  simp [aux,Finset.sum_apply,Pi.single_apply]

def signed {m l : ℕ} (σ : Fin m ≃ Fin l) (δ : Fin m → ℤ) :
    (Fin m → ℤ[G]) →ₗ[ℤ[G]] (Fin l → ℤ[G]) :=
  LinearMap.pi fun j => sign (δ (σ.symm j)) • LinearMap.proj (σ.symm j)

lemma signed_app {m l : ℕ} (σ : Fin m ≃ Fin l) (δ : Fin m → ℤ) (x : Fin m → ℤ[G]) j :
    signed σ δ x (σ j) = sign (δ j) • x j := by
  change sign (δ (σ.symm (σ j))) • x (σ.symm (σ j)) = _
  rw [Equiv.symm_apply_apply]

lemma signed_simple {T : Chains G} (t : Map L T)
    (h : ∀ i, ∃ (σ : Fin (L.r i) ≃ Fin (T.r i)) (δ : Fin (L.r i) → ℤ),
       t.app i = signed σ δ) : torsion t 0 := by
  choose σ δ ht using h
  apply Transport.monoTorsion t σ (fun i j => weight G (δ i j))
  intro i j
  funext k
  obtain ⟨k,rfl⟩ := (σ i).surjective k
  rw [ht,signed_app,unit_weight]
  by_cases h : k = j
  · subst k
    simp
  have hne : σ i k ≠ σ i j := fun he => h ((σ i).injective he)
  simp [Pi.single_eq_of_ne h,Pi.single_eq_of_ne hne]

variable (p : Map A B) (k : Fiber p K) (E : Dual n A V) (F : Dual n B U) (J : Dual n K T)

theorem dualRows (s i : ℤ) (h : s+(i+1)=n) :
    ∃ (σ : Fin (L.r (i+1)) ≃ Fin (T.r (i+1))) (δ : Fin (L.r (i+1)) → ℤ),
      ∀ v a y x, ev (J.index s (i+1) h) (signed σ δ (l.e i (v,a))) (k.e s (y,x)) =
        ev (E.index s (i+1) h) v x +
        sign (s+1) • ev (F.index (s+1) i (by omega)) a y := by
  obtain ⟨α,hα⟩ := coord_std _ (l.basis i)
  obtain ⟨β,hβ⟩ := coord_std _ (k.basis s)
  let e := E.index s (i+1) h
  let f := F.index (s+1) i (by omega)
  let j := J.index s (i+1) h
  let σ := α.symm.trans ((Equiv.sumComm _ _).trans
    ((Equiv.sumCongr f.symm e.symm).trans (β.trans j)))
  let δ := fun z => Sum.elim (fun _ => (0 : ℤ)) (fun _ => s+1) (α.symm z)
  refine ⟨σ,δ,?_⟩
  intro v a y x
  have left (b) : j (β (.inl b)) = σ (α (.inr (f b))) := by simp [σ]
  have right (c) : j (β (.inr c)) = σ (α (.inl (e c))) := by simp [σ]
  unfold ev
  rw [← Equiv.sum_comp β,Fintype.sum_sum_type,add_comm,Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro c _
    rw [(hβ y x).2,right,signed_app,(hα v a).1]
    simp [δ,sign,e]
  · apply Finset.sum_congr rfl
    intro b _
    rw [(hβ y x).1,left,signed_app,(hα v a).2,smul_mul_assoc]
    simp [δ,f]

lemma ev_sub {m l : ℕ} (e : Fin m ≃ Fin l) (v w : Fin l → ℤ[G]) x :
    ev e (v-w) x = ev e v x - ev e w x := by
  simp [ev,sub_mul,Finset.sum_sub_distrib]

lemma ev_neg {m l : ℕ} (e : Fin m ≃ Fin l) (v : Fin l → ℤ[G]) x :
    ev e (-v) x = -ev e v x := by simp [ev,Finset.sum_neg_distrib]

theorem dualModel : DualModel := by
  intro G _ A B U V K n p k E F
  obtain ⟨u,hu⟩ := pull_exists E F p
  obtain ⟨L,⟨l⟩⟩ := cofiber_exists u
  obtain ⟨T,⟨J⟩⟩ := dualExists n K
  have rows (j : ℤ) : ∃ (σ : Fin (L.r j) ≃ Fin (T.r j)) (δ : Fin (L.r j) → ℤ),
      ∀ (i s : ℤ) (e : i+1=j) (h : s+(i+1)=n) v a y x,
        ev (J.index s (i+1) h)
          ((e.symm ▸ signed (G := G) σ δ : L.V (i+1) →ₗ[ℤ[G]] T.V (i+1)) (l.e i (v,a)))
          (k.e s (y,x)) =
        ev (E.index s (i+1) h) v x + sign (s+1) • ev (F.index (s+1) i (by omega)) a y := by
    revert j
    apply succAll
    intro i
    let s : ℤ := n-(i+1)
    have hs : s+(i+1)=n := by dsimp [s];omega
    obtain ⟨σ,δ,h⟩ := dualRows u l p k E F J s i hs
    refine ⟨σ,δ,?_⟩
    intro j t hj ht
    have : j = i := by omega
    subst j
    have : t = s := by omega
    subst t
    exact h
  choose σ δ he using rows
  let b := fun i => signed (G := G) (σ i) (δ i)
  have be (s i : ℤ) (h : s+(i+1)=n) v a y x :
      ev (J.index s (i+1) h) (b (i+1) (l.e i (v,a))) (k.e s (y,x)) =
        ev (E.index s (i+1) h) v x + sign (s+1) • ev (F.index (s+1) i (by omega)) a y :=
    he (i+1) i s rfl h v a y x
  refine ⟨u,L,T,l,J,⟨b,?_⟩,hu,signed_simple _ (fun i => ⟨σ i,δ i,rfl⟩),be⟩
  apply succAll
  intro i z
  let s : ℤ := n-(i+1+1)
  have h : s+(i+1+1)=n := by dsimp [s];omega
  obtain ⟨⟨v,a⟩,rfl⟩ := (l.e (i+1)).surjective z
  apply ev_ext (J.index (s+1) (i+1) (by omega))
  intro w
  obtain ⟨⟨y,x⟩,rfl⟩ := (k.e (s+1)).surjective w
  have pu := ev_natural (F.index (s+1) (i+1) (by omega))
    (E.index (s+1) (i+1) (by omega)) (p.app (s+1)) (u.app (i+1)) 1
    (by intro j k; rw [one_smul,hu (s+1) (i+1) (by omega)]) a x
  rw [one_smul] at pu
  rw [ev_d J s (i+1) h,k.bd,l.bd,be,be,ev_sub,pu,ev_d E s (i+1) h,ev_neg,
    ev_d F (s+1) i (by omega)]
  rw [neg_sign (s+1)]
  simp only [ev,Pi.neg_apply,Pi.add_apply,neg_mul,map_neg,map_add,mul_neg,mul_add,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    neg_smul,smul_neg,smul_add,smul_smul,sign_sq,one_smul]
  abel

end Duality

section Geometry
open P202.Cellular P202Specs.Topology DualCells CapSectionSpec LocalSpec CategoryTheory
open JointTopology.Homotopy KTheoryFoundations.EquivariantPrismChainsSpec
open P202Specs.SingularChains (simplexEquiv)
open scoped Classical

variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    {n : ℕ}

omit [CWStructure X] in
theorem liftChain (f : C(X,Y)) (b : Y) (c : ZChain X n) :
    ∃ v : ZChain (DeckSpec.Space f b) n, push
      (⟨projection f b, continuous_fst.comp continuous_subtype_val⟩ :
        C(DeckSpec.Space f b,X)) n v = c := by
  let L := CapSection.Reversed.lifts (X := X) (Y := Y) f b n
  let a : C(DeckSpec.Space f b,X) :=
    ⟨projection f b,continuous_fst.comp continuous_subtype_val⟩
  have ha (s : S X n) : SmoothCapTorsion.post a (L.s s) = s := by
    apply (simplexEquiv X n).injective
    ext x
    exact L.hs s x
  refine ⟨∑ s ∈ c.support, Finsupp.single (L.s s) (c s),?_⟩
  change SmoothCapTorsion.pushL a n _ = _
  rw [map_sum]
  simp only [SmoothCapTorsion.push_single,ha]
  exact c.sum_single

open SmoothCapTorsion (row_apply)

/-- Evaluating a lifted diagonal after applying the two cellular maps.
This is a matrix identity, without a choice of homotopy inverse. -/
theorem pushedEntries {M N : Chains G}
    (E : Dual n M V) (F : Dual n N U) (p : Map M N) (r : Map C D)
    (u : Map U V) (h : Map V C) (hu : Pull E F p u)
    {I : Type} (w : I →₀ ℤ) (s t : ℤ) (e : s+t=n)
    (fronts : I → M.V s) (backs : I → C.V t)
    (hh : ∀ j k, h.app t (Pi.single (E.index s t e j) 1) k =
      w.sum fun x l => l • (bar (fronts x j) * backs x k)) (j k) :
    (comp r (comp h u)).app t (Pi.single (F.index s t e j) 1) k =
      w.sum fun x l => l • (bar (p.app s (fronts x) j) * r.app t (backs x) k) := by
  have aux (i) : (comp h u).app t (Pi.single (F.index s t e j) 1) i =
      w.sum fun x l => l • (bar (p.app s (fronts x) j) * backs x i) := by
    rw [comp,LinearMap.comp_apply,row_apply (h.app t),← Equiv.sum_comp (E.index s t e)]
    simp only [hh,hu s t e,Finsupp.sum,Finset.mul_sum,mul_smul_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [row_apply (p.app s),map_sum,Finset.sum_mul,Finset.smul_sum]
    simp only [DeckChains.bar_mul,mul_assoc]
  change r.app t ((comp h u).app t _) k = _
  rw [row_apply (r.app t)]
  simp only [aux,Finsupp.sum,Finset.sum_mul,smul_mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [row_apply (r.app t),Finset.mul_sum,Finset.smul_sum]
  simp only [mul_assoc]

/-- Uniqueness of the chain map given the lifted entries on the nonzero
degree range, including when the cellular dimension exceeds n. -/
theorem capExt {M : Chains G} (E : Dual n M V) (f g : Map V C)
    (lo : ∀ i, i < 0 → M.r i = 0) (hi : ∀ i, i < 0 → C.r i = 0)
    (he : ∀ (s t : ℕ) (e : s+t=n) j k,
      f.app t (Pi.single (E.index s t (by omega) j) 1) k =
      g.app t (Pi.single (E.index s t (by omega) j) 1) k) : f = g := by
  suffices f.app = g.app by cases f; cases g; congr
  funext i
  apply SmoothPD.Adjoint.extRows
  intro j k
  have ht : 0 ≤ i := by
    by_contra! a
    have := k.isLt
    have := hi i a
    omega
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, (t : ℤ) = i := ⟨i.toNat,by omega⟩
  have hs : t ≤ n := by
    by_contra! a
    have := ((E.index ((n : ℤ)-t) t (by omega)).symm j).isLt
    have := lo ((n : ℤ)-t) (by omega)
    omega
  obtain ⟨j,rfl⟩ := (E.index (n-t : ℕ) t (by omega)).surjective j
  exact he (n-t) t (by omega) j k

/-- Remaining transport of simple cap torsion to the chosen cellular
retractions. The second matrix reads the two faces after pushing them into
the target. This formulation needs no pullback of dualized maps. -/
def FaceTransport : Prop :=
  ∀ {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (A : Subcomplex X) (B : Subcomplex Y) (n : ℕ)
    (z : PDSpec.H A.carrier n) (w : PDSpec.H B.carrier n) (f : X ⟶ Y) (b : Y),
    simplePair A n z → simplePair B n w → PDSpec.pairDegreeOne f z w →
    ∀ (R S' : Subcomplex X) (T W : Subcomplex Y),
    ((R.carrier = ∅ ∧ T.carrier = ∅ ∧ S' = A ∧ W = B) ∨
      (R = A ∧ T = B ∧ S'.carrier = ∅ ∧ W.carrier = ∅)) →
    ∀ (ω : ∀ k, DiskOrientation.{0} k) (a : Choices f.hom b R)
      (c : Choices (ContinuousMap.id Y) b T) (a' : Choices f.hom b S')
      (c' : Choices (ContinuousMap.id Y) b W)
      [CWStructure (DeckSpec.Space f.hom b)] [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
      (P : Frame f.hom b R ω a) (Q : Frame (ContinuousMap.id Y) b T ω c)
      (P' : Frame f.hom b S' ω a') (Q' : Frame (ContinuousMap.id Y) b W ω c')
      {M N C D U V : Chains (Pi1 Y b)}
      (m : Enumeration P M) (d : Enumeration Q N) (m' : Enumeration P' C) (d' : Enumeration Q' D)
      (E : Dual n M V) (F : Dual n N U),
      ∀ (p : Map M N) (r : Map C D), Lift (X := X) (Y := Y) m d p →
        Lift (X := X) (Y := Y) m' d' r →
      ∀ (v : ZChain (DeckSpec.Space f.hom b) n) (z' : PDSpec.cycles A.carrier n),
        (∃ y : PDSpec.cycles B.carrier n, PDSpec.cls y = w ∧ push f.hom n z'.val = y.val) →
        PDSpec.cls z' = z → push (⟨projection f.hom b,
          continuous_fst.comp continuous_subtype_val⟩ : C(DeckSpec.Space f.hom b,X)) n v = z'.val →
      ∃ (h : Map V C) (g : Map U D), torsion h 0 ∧ torsion g 0 ∧
        (∀ (s t : ℕ) (e : s+t=n) j k,
          h.app t (Pi.single (E.index s t (by omega) j) 1) k =
          v.sum fun x l => l • (bar (readFace (X := X) (Y := Y) m s (front e x) j) *
            readFace (X := X) (Y := Y) m' t (back e x) k)) ∧
        ∀ (s t : ℕ) (e : s+t=n) j k,
          g.app t (Pi.single (F.index s t (by omega) j) 1) k =
          v.sum fun x l => l • (bar (p.app s (readFace (X := X) (Y := Y) m s (front e x)) j) *
            r.app t (readFace (X := X) (Y := Y) m' t (back e x)) k)

theorem geometricOfTransport (ht : FaceTransport) : Geometric := by
  intro X Y _ _ _ A B n z w f b hA hB hf R S' T W hp ω a c a' c' _ _ P Q P' Q' M N C D U V m d m' d' E F
  have hp₁ : ((R.carrier = ∅ ∧ T.carrier = ∅ ∧ W.carrier = B.carrier) ∨
      (R = A ∧ T = B ∧ W.carrier = ∅)) := by
    rcases hp with ⟨l,k,_,rfl⟩ | ⟨l,k,_,v⟩
    · exact .inl ⟨l,k,rfl⟩
    · exact .inr ⟨l,k,v⟩
  have hp₂ : ((S'.carrier = ∅ ∧ W.carrier = ∅ ∧ T.carrier = B.carrier) ∨
      (S' = A ∧ W = B ∧ T.carrier = ∅)) := by
    rcases hp with ⟨_,k,l,v⟩ | ⟨_,rfl,l,v⟩
    · exact .inr ⟨l,v,k⟩
    · exact .inl ⟨l,v,rfl⟩
  obtain ⟨a₁,b₁,p,_,_,e₁,h₁,_⟩ := CapSection.continuousSections A B n z w f b
    hA.1 hB.1 hf R T W.carrier hp₁ ω a c P Q m d
  obtain ⟨a₂,b₂,r,_,_,e₂,h₂,_⟩ := CapSection.continuousSections A B n z w f b
    hA.1 hB.1 hf S' W T.carrier hp₂ ω a' c' P' Q' m' d'
  have lp : Lift (X := X) (Y := Y) m d p := ⟨a₁,b₁,e₁,h₁⟩
  have lr : Lift (X := X) (Y := Y) m' d' r := ⟨a₂,b₂,e₂,h₂⟩
  obtain ⟨z',y,hz,hy,hzy⟩ := hf.2
  obtain ⟨v,hv⟩ := liftChain (X := X) (Y := Y) f.hom b z'.val
  obtain ⟨h,g,hh,hg,eh,eg⟩ := ht A B n z w f b hA hB hf R S' T W hp ω a c a' c'
    P Q P' Q' m d m' d' E F p r lp lr v z' ⟨y,hy,hzy⟩ hz hv
  refine ⟨p,r,h,v,z',lp,lr,hz,hv,eh,hh,?_⟩
  intro u hu
  suffices comp r (comp h u) = g by rwa [this]
  apply capExt F _ _ d.negative d'.negative
  intro s t e j k
  rw [eg s t e]
  exact pushedEntries E F p r u h hu v s t (by omega)
    (fun x => readFace (X := X) (Y := Y) m s (front e x))
    (fun x => readFace (X := X) (Y := Y) m' t (back e x)) (eh s t e) j k

end Geometry

/-- The algebraic duality on actual fibres. A cocycle whose cap projects
to a boundary represents a kernel class. Its evaluation on the other
kernel is unchanged by restriction. Both directions are simple. -/
theorem kernelCap {n : ℕ} {R : Chains G} (p : Map A B) (r : Map C D)
    (k : Fiber p K) (l : Fiber r R) (E : Dual n A V) (F : Dual n B U)
    (h : Map V C) (hh : torsion h 0)
    (hg : ∀ u, Pull E F p u → torsion (comp r (comp h u)) 0) :
    ∃ (T : Chains G) (J : Dual n K T) (b : Map T R) (c : Map R T),
      torsion b 0 ∧ torsion c 0 ∧ Homotopic (comp c b) (identity T) ∧
      Homotopic (comp b c) (identity R) ∧
      ∀ (s i : ℤ) (e : s+(i+1)=n) (v : V.V (i+1)) (y : D.V (i+1+1)),
        V.d i v = 0 → D.d (i+1) y + r.app (i+1) (h.app (i+1) v) = 0 →
        ∃ z : T.V (i+1), T.d i z = 0 ∧
          (∃ w, b.app (i+1) z = l.e (i+1) (y,h.app (i+1) v) + R.d (i+1) w) ∧
          ∀ d x, ev (J.index s (i+1) e) z (k.e s (d,x)) = ev (E.index s (i+1) e) v x := by
  obtain ⟨u,L,T,a,J,t,hu,ht,et⟩ := dualModel p k E F
  obtain ⟨q,hq,hq'⟩ := (torsionExistsIff t).mp ⟨0,ht⟩
  have tq := chainInverseProof _ _ hq hq' ht
  have reflH : Homotopic (comp r (comp h u)) (comp r (comp h u)) :=
    ⟨fun _ => 0,by intros; simp⟩
  obtain ⟨_,f,_,tf,hf⟩ := comparison u h r _ l a hh (hg u hu) reflH
  let b := comp f q
  have tb : torsion b 0 := by simpa using chainCompositionProof _ _ _ _ tq tf
  obtain ⟨c,hc,hc'⟩ := (torsionExistsIff b).mp ⟨0,tb⟩
  refine ⟨T,J,b,c,tb,chainInverseProof _ _ hc hc' tb,hc,hc',?_⟩
  intro s i e v y hv hy
  let w := a.e i (v,0)
  have hw : L.d i w = 0 := by
    suffices ∀ (j : ℤ) (x : V.V (j+1)), V.d j x = 0 → L.d j (a.e j (x,0)) = 0 from
      this i v hv
    apply succAll
    intro j v hv
    rw [a.bd,hv]
    simp
  refine ⟨t.app (i+1) w,by rw [t.comm,hw,map_zero],?_,?_⟩
  · obtain ⟨d,hd⟩ := hf i v y hv hy
    obtain ⟨H,hH⟩ := hq
    have he := hH i w
    change w = q.app _ (t.app _ w) + _ + _ at he
    rw [hw,map_zero,add_zero] at he
    refine ⟨d - f.app (i+1+1) (H (i+1) w),?_⟩
    change f.app _ (q.app _ (t.app _ w)) = _
    rw [map_sub,f.comm,← add_sub_assoc,← hd,← map_sub]
    exact congrArg (f.app _) (eq_sub_of_add_eq he.symm)
  · intro d x
    unfold ev w
    rw [et s i e]
    simp


section BoundaryPairing
open DualCells P202.Cellular P202Specs.Topology
variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X} {A B : Subcomplex X}
    {C D : Chains (Pi1 X b)} {p q n : ℕ}

def capRow (P : Model A b C) (Q : Model B b D)
    (w : ZChain (IdSpace b) n) (e : p+q=n) (v : C.V p) : D.V q :=
  fun k => ∑ j, v j * entry P Q w p q e j k

/-- Capping a closed absolute cochain then taking the boundary is capping
its restriction with the induced boundary cycle, with the front-cap sign.
The equation holds on the lifted chains before passing to homology. -/
theorem capRow_boundary (P : Model A b C) (Q : Model B b D)
    (w : ZChain (IdSpace b) (n+1)) (e : p+q=n) (v : C.V p)
    (closed : ∀ l : Fin (C.r (p+1)),
      ∑ j, v j * bar (C.d p (Pi.single l 1) j) = 0) :
    (-1 : ℤ)^p • D.d q (capRow P Q w (p := p) (q := q+1) (by omega) v) =
      capRow P Q (chainBoundary ℤ (TopCat.of (IdSpace b)) n w) e v := by
  funext k
  have h := congrArg (fun f : Fin (C.r p) → RingOf (Pi1 X b) => ∑ j, v j * f j)
    (funext fun j => boundary P Q w e j k)
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,← mul_assoc,
    mul_smul_comm,← Finset.smul_sum] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_mul,closed,zero_mul,Finset.sum_const_zero,zero_add] at h
  rw [Pi.smul_apply,row_apply]
  unfold capRow
  rw [← h]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

end BoundaryPairing
end IndexGeometry.TOP08.KernelDuality

namespace IndexGeometry.TOP08.KernelDuality.Faces
open SimpleMaps SmoothPDSpec DeckSpec DualCells
open P202Specs.AlexanderWhitney
open P202Specs.SingularChains (face)
open scoped MonoidAlgebra TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {G : Type} [Group G] {C D U : Chains G} {n p q : ℕ}

abbrev Table (n : ℕ) (C D : Chains G) :=
  ∀ p q : ℕ, p+q=n → Fin (C.r p) → Fin (D.r q) → RingOf G

def Simple (E : Dual n C U) (m : Table n C D) : Prop :=
  ∃ h : Map U D, torsion h 0 ∧ ∀ p q (e : p+q=n) j k,
    h.app q (Pi.single (E.index p q (by omega) j) 1) k = m p q e j k

def Change (m l : Table n C D) (a : Table (n+1) C D) : Prop :=
  ∀ p q (e : p+q=n) j k,
    m p q e j k = l p q e j k +
      (-1 : ℤ)^p • (∑ t : Fin (D.r (q+1)), a p (q+1) (by omega) j t *
        D.d q (Pi.single t 1) k) +
      ∑ t : Fin (C.r (p+1)), bar (C.d p (Pi.single t 1) j) * a (p+1) q (by omega) t k

open SmoothCapTorsion (row_apply changeMap)

lemma indexed (E : Dual n C U) (F : ∀ i, U.V i →ₗ[ℤ[G]] D.V i)
    {i : ℤ} (t : i=q) (e : p+q=n) (j : Fin (C.r p)) (k : Fin (D.r q)) :
    F i (Pi.single (E.index p i (by omega) j) 1) (Fin.cast (congrArg D.r t.symm) k) =
      F q (Pi.single (E.index p q (by omega) j) 1) k := by
  subst i
  rfl

lemma realize (E : Dual n C U) (a : Table (n+1) C D) (i : ℤ) :
    ∃ b : U.V i →ₗ[ℤ[G]] D.V (i+1), ∀ p q (e : p+q=n+1) (t : i+1=q) j k,
      b (Pi.single (E.index p i (by omega) j) 1) (Fin.cast (congrArg D.r t.symm) k) =
        (-1 : ℤ)^p • a p q e j k := by
  by_cases ok : ∃ p q : ℕ, p+q=n+1 ∧ i+1=q
  · obtain ⟨p,q,e,t⟩ := ok
    let A := E.index p i (by omega)
    let B := finCongr (congrArg D.r t.symm)
    obtain ⟨b,hb⟩ := SmoothPD.Adjoint.byEntries
      (fun j k => (-1 : ℤ)^p • a p q e (A.symm j) (B.symm k))
    refine ⟨b,?_⟩
    intro r s h hs j k
    obtain rfl : s = q := by omega
    obtain rfl : r = p := by omega
    change b (Pi.single (A j) 1) (B k) = _
    rw [hb,A.symm_apply_apply,B.symm_apply_apply]
  · exact ⟨0,fun p q e t => (ok ⟨p,q,e,t⟩).elim⟩

theorem Simple.change {E : Dual n C U} {m l : Table n C D} (hm : Simple E m)
    (a : Table (n+1) C D) (ha : Change m l a) : Simple E l := by
  obtain ⟨f,hf,em⟩ := hm
  choose H hH using realize E a
  obtain ⟨g,hg⟩ := changeMap f H
  refine ⟨g,(chainHomotopyProof g f ⟨H,hg⟩ 0).mpr hf,?_⟩
  intro p q e j k
  obtain ⟨i,t⟩ : ∃ i : ℤ, i+1=q := ⟨q-1,by omega⟩
  have eq := congrFun (hg i (Pi.single (E.index p (i+1) (by omega) j) 1))
    (Fin.cast (congrArg D.r t.symm) k)
  rw [Pi.add_apply,Pi.add_apply,indexed E f.app t e j k,
    indexed E g.app t e j k] at eq
  have ih := indexed (D := D) E (fun i => (D.d i).comp (H i)) t e j k
  simp only [LinearMap.comp_apply] at ih
  rw [ih,em p q e,
    ha p q e] at eq
  have dh : D.d q (H q (Pi.single (E.index p q (by omega) j) 1)) k =
      (-1 : ℤ)^p • (∑ r : Fin (D.r (q+1)), a p (q+1) (by omega) j r *
        D.d q (Pi.single r 1) k) := by
    rw [row_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hh := hH q p (q+1) (by omega) rfl j r
    change H q (Pi.single (E.index p q (by omega) j) 1) r = _ at hh
    rw [hh,smul_mul_assoc]
  rw [dh] at eq
  have hd : H i (U.d i (Pi.single (E.index p (i+1) (by omega) j) 1))
      (Fin.cast (congrArg D.r t.symm) k) =
      ∑ r : Fin (C.r (p+1)), bar (C.d p (Pi.single r 1) j) * a (p+1) q (by omega) r k := by
    rw [row_apply,← Equiv.sum_comp (E.index (p+1) i (by omega))]
    apply Finset.sum_congr rfl
    intro r _
    erw [E.diff p i (by omega) j r,hH i (p+1) q (by omega) t r k]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,← SmoothPD.Adjoint.sign_nat (p+1),
      Nat.cast_succ]
    erw [SmoothPD.Adjoint.sign_sq (p+1),one_smul]
  rw [hd] at eq
  exact (add_right_cancel (add_right_cancel eq)).symm

section Diagonal
variable {Z : Type} [TopologicalSpace Z]

abbrev Test (Z : Type) [TopologicalSpace Z] (G : Type) [Group G] (p : ℕ) :=
  S Z p → RingOf G

def cob (u : Test Z G p) : Test Z G (p+1) :=
  fun s => ∑ i : Fin (p+2), (-1 : ℤ)^i.val • u (face i s)

def pair (w : ZChain Z n) (e : p+q=n) (u : Test Z G p) (v : Test Z G q) :=
  w.sum fun x l => l • (bar (u (front e x)) * v (back e x))

lemma pair_add_left (w : ZChain Z n) (e : p+q=n) (u u' : Test Z G p) (v : Test Z G q) :
    pair w e (u+u') v = pair w e u v + pair w e u' v := by
  simp [pair,Finsupp.sum,add_mul,smul_add,Finset.sum_add_distrib]

lemma pair_add_right (w : ZChain Z n) (e : p+q=n) (u : Test Z G p) (v v' : Test Z G q) :
    pair w e u (v+v') = pair w e u v + pair w e u v' := by
  simp [pair,Finsupp.sum,mul_add,smul_add,Finset.sum_add_distrib]

lemma pair_boundary (w : ZChain Z (p+q+1)) (u : Test Z G p) (v : Test Z G q) :
    pair w (by omega : p+1+q=p+q+1) (cob u) v +
      (-1 : ℤ)^p • pair w (by omega : p+(q+1)=p+q+1) u (cob v) =
    pair (P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of Z) (p+q) w) rfl u v := by
  let φ : ZChain Z p →ₗ[ℤ] ZChain Z q →ₗ[ℤ] RingOf G :=
    Finsupp.llift _ ℤ ℤ _ fun x => Finsupp.llift _ ℤ ℤ _ fun y => bar (u x) * v y
  have ht (x : S Z p) (y : S Z q) :
      TensorProduct.lift φ ((Finsupp.single x 1) ⊗ₜ[ℤ] (Finsupp.single y 1)) =
        bar (u x) * v y := by simp [φ,Finsupp.llift_apply]
  let A : ZChain Z (p+q+1) →ₗ[ℤ] RingOf G :=
    Finsupp.llift _ ℤ ℤ _ fun s => bar (cob u (front (by omega : p+1+q=p+q+1) s)) *
      v (back (by omega : p+1+q=p+q+1) s)
  let B : ZChain Z (p+q+1) →ₗ[ℤ] RingOf G :=
    Finsupp.llift _ ℤ ℤ _ fun s => bar (u (front (by omega : p+(q+1)=p+q+1) s)) *
      cob v (back (by omega : p+(q+1)=p+q+1) s)
  let C : ZChain Z (p+q) →ₗ[ℤ] RingOf G :=
    Finsupp.llift _ ℤ ℤ _ fun s => bar (u (front rfl s)) * v (back rfl s)
  let d := P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of Z) (p+q)
  have eq : A + (-1 : ℤ)^p • B = C.comp d := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (ZChain Z (p+q+1))).ext
    intro s
    have h := P202.AlexanderWhitney.component_identity ℤ (TopCat.of Z) (TopCat.of Z) p q s s
    rw [P202.AlexanderWhitney.leftBoundary_basis,P202.AlexanderWhitney.rightBoundary_basis] at h
    have hh := congrArg (TensorProduct.lift φ) h
    simp only [map_add,map_sum,map_zsmul,ht] at hh
    change A (Finsupp.single s 1) + (-1 : ℤ)^p • B (Finsupp.single s 1) =
      C (d (Finsupp.single s 1))
    unfold d; rw [P202.SingularChains.boundary_single,map_sum]
    simp only [A,B,C,Finsupp.llift_apply,Finsupp.lift_apply,map_zsmul]
    simp only [Finsupp.sum_single_index,zero_smul,one_smul]
    simp only [map_zsmul,front,back,cob,map_sum,Finset.sum_mul,Finset.mul_sum,
      smul_mul_assoc,mul_smul_comm,Finset.smul_sum] at hh ⊢
    exact hh
  simpa only [A,B,C,d,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    Finsupp.llift_apply,Finsupp.lift_apply,pair] using! DFunLike.congr_fun eq w

abbrev Read (Z : Type) [TopologicalSpace Z] (C : Chains G) :=
  ∀ i : ℕ, S Z i → C.V i

abbrev Track (Z : Type) [TopologicalSpace Z] (C : Chains G) :=
  ∀ i : ℕ, S Z i → C.V (i+1)

def component {r : ℕ} (u : S Z p → Fin r → RingOf G) (j : Fin r) : Test Z G p :=
  fun x => u x j

def Comm (u : Read Z C) : Prop :=
  ∀ (p : ℕ) j, component (fun x => C.d p (u (p+1) x)) j =
    cob (component (u p) j)

def Between (u u' : Read Z C) (a : Track Z C) : Prop :=
  (∀ j, component (u 0) j = component (u' 0) j +
    component (fun x => C.d 0 (a 0 x)) j) ∧
  ∀ (p : ℕ) j, component (u (p+1)) j = component (u' (p+1)) j +
    component (fun x => C.d (p+1) (a (p+1) x)) j + cob (component (a p) j)

def entries (w : ZChain Z n) (u : Read Z C) (v : Read Z D) : Table n C D :=
  fun p q e j k => pair w e (component (u p) j) (component (v q) k)

def fstH (w : ZChain Z n) (a : Track Z C) (v : Read Z D) : Table (n+1) C D
  | 0, _, _, _, _ => 0
  | p+1, q, e, j, k => pair w (by omega : p+q=n) (component (a p) j) (component (v q) k)

def sndH (w : ZChain Z n) (u : Read Z C) (b : Track Z D) : Table (n+1) C D
  | _, 0, _, _, _ => 0
  | p, q+1, e, j, k => (-1 : ℤ)^p • pair w (by omega : p+q=n)
      (component (u p) j) (component (b q) k)

def Stokes (w : ZChain Z n) (u : Test Z G p) (v : Test Z G q) (e : p+q+1=n) : Prop :=
  pair w (by omega : p+1+q=n) (cob u) v +
    (-1 : ℤ)^p • pair w (by omega : p+(q+1)=n) u (cob v) = 0

lemma pair_d_left (w : ZChain Z n) (e : p+q=n) (r : ℤ)
    (u : S Z p → C.V (r+1)) (v : Test Z G q) j :
    pair w e (component (fun x => C.d r (u x)) j) v =
      ∑ t, bar (C.d r (Pi.single t 1) j) * pair w e (component u t) v := by
  simp only [pair,Finsupp.sum,component,row_apply (C.d r) (u _),map_sum,
    DeckChains.bar_mul,Finset.sum_mul,mul_assoc,Finset.smul_sum,
    Finset.mul_sum,mul_smul_comm]
  rw [Finset.sum_comm]

lemma pair_d_right (w : ZChain Z n) (e : p+q=n) (r : ℤ)
    (u : Test Z G p) (v : S Z q → D.V (r+1)) k :
    pair w e u (component (fun x => D.d r (v x)) k) =
      ∑ t, pair w e u (component v t) * D.d r (Pi.single t 1) k := by
  simp only [pair,Finsupp.sum,component,row_apply (D.d r) (v _),Finset.mul_sum,
    mul_assoc,Finset.smul_sum,Finset.sum_mul,smul_mul_assoc]
  rw [Finset.sum_comm]

theorem front_change (w : ZChain Z n) {u u' : Read Z C} {v : Read Z D}
    {a : Track Z C} (ha : Between u u' a) (hv : Comm v)
    (hs : ∀ p q (e : p+q+1=n) j k, Stokes w (component (a p) j) (component (v q) k) e) :
    Change (entries w u v) (entries w u' v) (fstH w a v) := by
  intro p q e j k
  cases p with
  | zero =>
    simp only [entries,ha.1,pair_add_left,pair_d_left,fstH,zero_mul,
      Finset.sum_const_zero,smul_zero,add_zero]
    rfl
  | succ p =>
    have h := hs p q (by omega) j k
    unfold Stokes at h
    rw [← hv,pair_d_right] at h
    simp only [entries,ha.2,pair_add_left,pair_d_left,fstH,pow_succ,mul_neg_one,neg_smul]
    rw [eq_neg_of_add_eq_zero_left h]
    rw [add_right_comm]
    rfl

theorem back_change (w : ZChain Z n) {v v' : Read Z D} {u : Read Z C}
    {b : Track Z D} (hb : Between v v' b) (hu : Comm u)
    (hs : ∀ p q (e : p+q+1=n) j k, Stokes w (component (u p) j) (component (b q) k) e) :
    Change (entries w u v) (entries w u v') (sndH w u b) := by
  intro p q e j k
  have dd (x : RingOf G) : (-1 : ℤ)^p • (-1 : ℤ)^p • x = x := by
    rw [smul_smul,← mul_pow]; simp
  cases q with
  | zero =>
    simp only [entries,hb.1,pair_add_right,pair_d_right,sndH,mul_zero,
      Finset.sum_const_zero,add_zero,smul_mul_assoc,← Finset.smul_sum,dd]
    rfl
  | succ q =>
    have h := hs p q e j k
    unfold Stokes at h
    rw [← hu,pair_d_left] at h
    have h' := congrArg (fun x => (-1 : ℤ)^p • x) h
    simp only [smul_add,dd,smul_zero] at h'
    simp only [entries,hb.2,pair_add_right,pair_d_right,sndH,
      smul_mul_assoc,mul_neg,Finset.sum_neg_distrib,mul_smul_comm,← Finset.smul_sum,dd,pow_succ,neg_smul,mul_one]
    rw [eq_neg_of_add_eq_zero_right h']
    rfl

end Diagonal

section Descent
open CapSection.Reversed LocalSpec P202.Cellular P202Specs.Topology
open P202Specs.SingularChains (simplexEquiv)
open CategoryTheory
variable {X Y : TopCat.{0}} {f : C(X,Y)} {b : Y} {A B : Set X}

def down (f : C(X,Y)) (b : Y) : C(DeckSpec.Space f b,X) :=
  ⟨projection f b,continuous_fst.comp continuous_subtype_val⟩

def upMap (f : C(X,Y)) (b : Y) :
    C(DeckSpec.Space f b,DeckSpec.Space (ContinuousMap.id Y) b) :=
  ⟨fun x => ⟨(f x.val.1,x.val.2),x.property⟩, by
    apply Continuous.subtype_mk
    exact (f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)⟩

def Good (A : Set X) (u : Test (DeckSpec.Space f b) (Pi1 Y b) p) : Prop :=
  (∀ x, (∀ r, (DualCells.eval x r).val.1 ∈ A) → u x = 0) ∧
  ∀ x y g, Related (X := X) (Y := Y) (f := f) (b := b) x y g →
    u y = unitG b g * u x

lemma unchanged {u : Test (DeckSpec.Space f b) (Pi1 Y b) p}
    {v : Test (DeckSpec.Space f b) (Pi1 Y b) q} (hu : Good (X := X) (Y := Y) A u)
    (hv : Good (X := X) (Y := Y) B v) (e : p+q=n)
    {x y : S (DeckSpec.Space f b) n} {g : Pi1 Y b}
    (hr : Related (X := X) (Y := Y) (f := f) (b := b) x y g) :
    bar (u (front e y)) * v (back e y) = bar (u (front e x)) * v (back e x) := by
  erw [hu.2 _ _ _ (hr.restrict (intervalInclusion 0 p n (by omega))),
    hv.2 _ _ _ (hr.restrict (intervalInclusion p q n e.le)),DeckChains.bar_mul]
  unfold unitG
  rw [DeckChains.bar_single,mul_assoc,← mul_assoc (MonoidAlgebra.single g⁻¹ _),
    MonoidAlgebra.single_mul_single,inv_mul_cancel,one_mul,← MonoidAlgebra.one_def,one_mul]
  rfl

lemma push_basis {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    (F : C(Z,W)) (s : S Z n) (m : ℤ) :
    push F n (Finsupp.single s m) = Finsupp.single (SmoothCapTorsion.post F s) m :=
  SmoothCapTorsion.push_single F s m

lemma pair_map {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    (F : C(Z,W)) (w : ZChain Z n) (e : p+q=n) (u : Test W G p) (v : Test W G q) :
    pair (push F n w) e u v =
    pair w e (u ∘ SmoothCapTorsion.post F) (v ∘ SmoothCapTorsion.post F) := by
  let L : ZChain W n →ₗ[ℤ] RingOf G :=
    Finsupp.llift _ ℤ ℤ _ fun s => bar (u (front e s)) * v (back e s)
  have eq := congrArg L (congrArg (push F n) w.sum_single.symm)
  conv_rhs at eq => rw [Finsupp.sum,map_sum,map_sum]
  simp only [push_basis] at eq
  simp only [L,Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum_single_index,zero_smul] at eq
  exact eq

variable [CWStructure Y] [ConnectedSpace Y]

lemma descend {R : Set X} {u : Test (DeckSpec.Space f b) (Pi1 Y b) p}
    {v : Test (DeckSpec.Space f b) (Pi1 Y b) q} (hu : Good (X := X) (Y := Y) A u)
    (hv : Good (X := X) (Y := Y) B v) (hR : R ⊆ A ∨ R ⊆ B)
    (e : p+q=n) (w : ZChain (DeckSpec.Space f b) n)
    (hz : Singular.π X R n (push (down (X := X) (Y := Y) f b) n w) = 0) :
    pair w e u v = 0 := by
  let L := lifts (X := X) (Y := Y) f b n
  let D := down (X := X) (Y := Y) f b
  let F := upMap (X := X) (Y := Y) f b
  let a : ZChain X n →ₗ[ℤ] RingOf (Pi1 Y b) :=
    Finsupp.llift _ ℤ ℤ _ fun s => bar (u (front e (L.s s))) * v (back e (L.s s))
  have h (s : S (DeckSpec.Space f b) n) :
      bar (u (front e (L.s (SmoothCapTorsion.post D s)))) *
      v (back e (L.s (SmoothCapTorsion.post D s))) = bar (u (front e s)) * v (back e s) := by
    obtain ⟨g,hg,_⟩ := lifts_related L (SmoothCapTorsion.post D s) s
      (SmoothCapTorsion.post F s) (fun _ => rfl) (fun _ => rfl)
    exact (unchanged hu hv e hg).symm
  have eq : a (push D n w) = pair w e u v := by
    conv_lhs => rw [← w.sum_single,Finsupp.sum,map_sum,map_sum]
    simp only [push_basis,a,Finsupp.llift_apply,Finsupp.lift_apply,
      Finsupp.sum_single_index,zero_smul,h]
    rfl
  rw [← eq]
  change Singular.π X R n (push D n w) = 0 at hz
  rw [proj_zero] at hz
  simp only [a,Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hi : PDSpec.inside R s := by
    by_contra h
    exact Finsupp.mem_support_iff.mp hs (hz s h)
  have hl (t) : (DualCells.eval (L.s s) t).val.1 ∈ R := (L.hs s t).symm ▸ hi t
  rcases hR with hR|hR
  · rw [hu.1 _ (fun y => hR (hl ((SimplexCategory.toTop₀.map
      (intervalInclusion 0 p n (by omega))).hom y))),map_zero,zero_mul,smul_zero]
  · rw [hv.1 _ (fun y => hR (hl ((SimplexCategory.toTop₀.map
      (intervalInclusion p q n e.le)).hom y))),mul_zero,smul_zero]

lemma stokes {R : Set X} {u : Test (DeckSpec.Space f b) (Pi1 Y b) p}
    {v : Test (DeckSpec.Space f b) (Pi1 Y b) q} (hu : Good (X := X) (Y := Y) A u)
    (hv : Good (X := X) (Y := Y) B v) (hR : R ⊆ A ∨ R ⊆ B)
    (w : ZChain (DeckSpec.Space f b) n) (e : p+q+1=n)
    (hw : push (down (X := X) (Y := Y) f b) n w ∈ PDSpec.cycles R n) :
    Stokes w u v e := by
  subst n
  unfold Stokes
  rw [pair_boundary]
  apply descend hu hv hR
  have he := congrArg (fun h => ModuleCat.Hom.hom h w)
    (P202.SingularChains.chainMap_boundary ℤ ℤ
      (TopCat.ofHom (down (X := X) (Y := Y) f b)) (p+q)).symm
  erw [he]
  exact hw

end Descent

section Comparison
open CapSection.Reversed LocalSpec P202.Cellular P202Specs.Topology
open CategoryTheory CapSectionSpec KernelDualitySpec JointTopology.Homotopy
open KTheoryFoundations.EquivariantPrismChainsSpec JointTopology.CellComparison
open SimpleMaps.Transport

variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] {b : Y}
    {R : Subcomplex X} {T : Subcomplex Y} {ω : ∀ n, DiskOrientation.{0} n}
    {f : C(X,Y)} {a : Choices f b R} [CWStructure (DeckSpec.Space f b)]
    {P : Frame f b R ω a} {M N : Chains (Pi1 Y b)}

def read (m : Enumeration P M) : Read (DeckSpec.Space f b) M :=
  fun i => readFace (X := X) (Y := Y) m i

omit [CWStructure Y] in
lemma read_comm (m : Enumeration P M) :
    Comm (read (X := X) (Y := Y) m) := by
  intro p j
  funext x
  change M.d p (mainTest P m (p+1) x) j =
    ∑ i : Fin (p+2), (-1 : ℤ)^i.val • mainTest P m p (face i x) j
  have hh : M.d p (mainTest P m (p+1) x) = testDiff (mainTest P m p) x := by
    rw [mainTest,test_diff]
    change M.d p (coord m (p+1) _) = _
    rw [coord_boundary]
    exact congrArg (coord m p) (congrArg (fun z => z (gen P x)) (P.cmp.e.inv.comm (p+1) p))
  rw [hh]
  simp [testDiff,Finset.sum_apply]

omit [CWStructure Y] in
lemma read_good (m : Enumeration P M) (p : ℕ) j :
    Good (X := X) (Y := Y) R.carrier
      (component (read (X := X) (Y := Y) m p) j) := by
  change Good (X := X) (Y := Y) R.carrier (component (mainTest P m p) j)
  constructor
  · intro x hx
    unfold component mainTest
    rw [test_zero P P m _ x hx]
    rfl
  intro x y g h
  exact congrFun (test_equiv P P m (P.cmp.e.inv.f p)
    (fun t => P.cmp.backward t p) x y g h) j

def through (p : Map M N) (u : Read (DeckSpec.Space f b) M) :
    Read (DeckSpec.Space f b) N := fun i x => p.app i (u i x)

lemma through_comm {Z : Type} [TopologicalSpace Z] (l : Map C D)
    {u : Read Z C} (hu : Comm u) :
    Comm (C := D) (fun i x => l.app i (u i x)) := by
  intro p j
  funext x
  have h : C.d p (u (p+1) x) = ∑ i : Fin (p+2), (-1 : ℤ)^i.val • u p (face i x) := by
    funext k
    simpa only [component,cob,Finset.sum_apply,Pi.smul_apply] using congrFun (hu p k) x
  change D.d p (l.app (p+1) (u (p+1) x)) j =
    ∑ i : Fin (p+2), (-1 : ℤ)^i.val • l.app p (u p (face i x)) j
  rw [l.comm,h,map_sum]
  simp only [map_zsmul,Finset.sum_apply,Pi.smul_apply]

variable {φ : X ⟶ Y}
    {l : Choices φ.hom b R} {r : Choices (ContinuousMap.id Y) b T}
    [CWStructure (DeckSpec.Space φ.hom b)]
    [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
    {P₁ : Frame φ.hom b R ω l} {Q : Frame (ContinuousMap.id Y) b T ω r}

def along (φ : X ⟶ Y) (d : Enumeration Q N) : Read (DeckSpec.Space φ.hom b) N :=
  fun i x => read (X := Y) (Y := Y) d i
    (SmoothCapTorsion.post (upMap (X := X) (Y := Y) φ.hom b) x)

omit [CWStructure X] [CWStructure (DeckSpec.Space φ.hom b)] in
lemma along_comm (d : Enumeration Q N) : Comm (along (X := X) (Y := Y) φ d) := by
  intro i j
  funext x
  exact congrFun (read_comm (X := Y) (Y := Y) d i j)
    (SmoothCapTorsion.post (upMap (X := X) (Y := Y) φ.hom b) x)

lemma along_track (m : Enumeration P₁ M) (d : Enumeration Q N) (p : Map M N)
    (hp : Lift (X := X) (Y := Y) m d p) :
    ∃ H : Track (DeckSpec.Space φ.hom b) N,
      Between (along (X := X) (Y := Y) φ d)
        (through (X := X) (Y := Y) p (read (X := X) (Y := Y) m)) H ∧
      (∀ i j, Good (X := X) (Y := Y) R.carrier (component (H i) j)) ∧
      (∀ i j, Good (X := X) (Y := Y) R.carrier
        (component (along (X := X) (Y := Y) φ d i) j)) ∧
      (∀ i j, Good (X := X) (Y := Y) R.carrier
        (component (through (X := X) (Y := Y) p (read (X := X) (Y := Y) m) i) j)) := by
  obtain ⟨F,hF,hf,hr⟩ := hp
  have eq (g : Pi1 Y b) x : F ((P₁.action.act g).map x) = (Q.action.act g).map (F x) := by
    rw [P₁.acts,Q.acts]
    apply Subtype.ext
    rw [hf]
    change _ = ((F x).val.1,_)
    rw [hf]
    rfl
  let R' := P₁.cmp.e.hom ≫ continuousPush P₁.B Q.B F hF ≫ Q.cmp.e.inv
  obtain ⟨_,H,hH⟩ := CapSection.transportPush P₁.cmp Q.cmp F hF eq
  have he (i : ℕ) (x : S (DeckSpec.Space φ.hom b) i) :
      along (X := X) (Y := Y) φ d i x = pushTest P₁ Q d F hF i x := by
    let t := TopCat.ofHom F
    have h := congrArg (fun z => z.f i (Finsupp.single x (1 : ℤ)))
      (P202Specs.RelativeSingularChains.projection_map
        (P202Specs.SingularChains.chainFunctor ℤ ℤ) (continuousPair P₁.B Q.B F hF))
    change (continuousPush P₁.B Q.B F hF).f i (gen P₁ x) =
      Singular.π (Z b) Q.B.carrier i
        (Finsupp.mapDomain (post (n := i) t) (Finsupp.single x 1)) at h
    rw [Finsupp.mapDomain_single] at h
    have hh : F = upMap (X := X) (Y := Y) φ.hom b :=
      ContinuousMap.ext fun z => Subtype.ext (hf z)
    subst F
    exact congrArg (fun z => coord d i (Q.cmp.e.inv.f i z)) h.symm
  refine ⟨backTest P₁ Q d F hF R' H,⟨?_,?_⟩,?_,?_,?_⟩
  · intro j
    funext x
    simp only [component,Pi.add_apply,he]
    exact congrFun (equationZero P₁ Q m d F hF p R' hr H x) j
  · intro i j
    funext x
    have h := congrFun (equation P₁ Q m d F hF p R' hr H x) j
    simp only [Pi.add_apply,testDiff,Finset.sum_apply,Pi.smul_apply] at h
    simp only [component,Pi.add_apply,he]
    exact h
  · intro i j
    constructor
    · intro x hx
      unfold component backTest
      rw [test_zero P₁ Q d _ x hx]
      rfl
    intro x y g h
    exact congrFun (test_equiv P₁ Q d _ (fun z => hH z i (i+1)) x y g h) j
  · intro i j
    constructor
    · intro x hx
      unfold component
      rw [he,pushTest,test_zero P₁ Q d _ x hx]
      rfl
    intro x y g h
    have h' : Related (X := Y) (Y := Y) (f := ContinuousMap.id Y) (b := b)
        (SmoothCapTorsion.post (upMap (X := X) (Y := Y) φ.hom b) x)
        (SmoothCapTorsion.post (upMap (X := X) (Y := Y) φ.hom b) y) g := by
      intro t
      exact congrArg (upMap (X := X) (Y := Y) φ.hom b) (h t)
    exact (read_good (X := Y) (Y := Y) d i j).2 _ _ _ h'
  · intro i j
    constructor
    · intro x hx
      change p.app i (mainTest P₁ m i x) j = _
      rw [mainTest,test_zero P₁ P₁ m _ x hx,map_zero]
      rfl
    intro x y g h
    change p.app i (mainTest P₁ m i y) j = unitG b g * p.app i (mainTest P₁ m i x) j
    rw [mainTest,test_equiv P₁ P₁ m _ (fun z => P₁.cmp.backward z i) x y g h,map_smul]
    rfl
end Comparison

open P202.Cellular P202Specs.Topology CategoryTheory KernelDualitySpec
open JointTopology.Homotopy KTheoryFoundations.EquivariantPrismChainsSpec

/-- Zero cap torsion for one pair with arbitrary induced cover. -/
def CoverSimple : Prop :=
  ∀ {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (A : Subcomplex X) (n : ℕ) (z : PDSpec.H A.carrier n) (f : C(X,Y)) (b : Y),
    simplePair A n z → ∀ (R S' : Subcomplex X),
    ((R.carrier = ∅ ∧ S' = A) ∨ (R = A ∧ S'.carrier = ∅)) →
    ∀ (ω : ∀ k, DiskOrientation.{0} k) (a : Choices f b R) (a' : Choices f b S')
      [CWStructure (DeckSpec.Space f b)]
      (P : Frame f b R ω a) (P' : Frame f b S' ω a')
      {M C V : Chains (Pi1 Y b)} (m : Enumeration P M) (m' : Enumeration P' C)
      (E : Dual n M V) (v : ZChain (DeckSpec.Space f b) n)
      (z' : PDSpec.cycles A.carrier n), PDSpec.cls z' = z →
      push (down (X := X) (Y := Y) f b) n v = z'.val →
      Simple E (entries v (read (X := X) (Y := Y) m) (read (X := X) (Y := Y) m'))

lemma push_lift {X Y : TopCat.{0}} (f : C(X,Y)) (b : Y)
    (v : ZChain (DeckSpec.Space f b) n) :
    push (down (X := Y) (Y := Y) (ContinuousMap.id Y) b) n
      (push (upMap (X := X) (Y := Y) f b) n v) =
    push f n (push (down (X := X) (Y := Y) f b) n v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single x l =>
    simp only [push,P202.SingularChains.chainMap_single]
    rfl

theorem transport (h : CoverSimple) : FaceTransport := by
  intro X Y _ _ _ A B n z w f b hA hB hf R S' T W hp ω a c a' c' _ _ P Q P' Q'
    M N C D U V m d m' d' E F p r lp lr v z' ht hz hv
  have hX : (R.carrier = ∅ ∧ S' = A) ∨ (R = A ∧ S'.carrier = ∅) :=
    hp.imp (fun a => ⟨a.1,a.2.2.1⟩) (fun a => ⟨a.1,a.2.2.1⟩)
  have hY : (T.carrier = ∅ ∧ W = B) ∨ (T = B ∧ W.carrier = ∅) :=
    hp.imp (fun a => ⟨a.2.1,a.2.2.2⟩) (fun a => ⟨a.2.1,a.2.2.2⟩)
  have ha : A.carrier ⊆ R.carrier ∨ A.carrier ⊆ S'.carrier := by
    rcases hX with ⟨_,rfl⟩|⟨rfl,_⟩
    · exact .inr Set.Subset.rfl
    · exact .inl Set.Subset.rfl
  obtain ⟨y,hy,hy'⟩ := ht
  obtain ⟨g,tg,eg⟩ := h A n z f.hom b hA R S' hX ω a a' P P' m m' E v z' hz hv
  let F' := upMap (X := X) (Y := Y) f.hom b
  have h₀ := h B n w (ContinuousMap.id Y) b hB T W hY ω c c' Q Q' d d' F (push F' n v)
    y hy (by rw [push_lift f.hom b v]; exact (congrArg (push f.hom n) hv).trans hy')
  have h₁ : Simple F (entries v (along f d) (along f d')) := by
    convert h₀ using 1
    funext i j e k t
    exact (pair_map F' v e (component (read (X := Y) (Y := Y) d i) k)
      (component (read (X := Y) (Y := Y) d' j) t)).symm
  obtain ⟨J,hJ,gj,_,gm⟩ := along_track (φ := f) m d p lp
  obtain ⟨K,hK,gk,gd,_⟩ := along_track (φ := f) m' d' r lr
  have hc : push (down (X := X) (Y := Y) f.hom b) n v ∈ PDSpec.cycles A.carrier n := by
    rw [show push (down (X := X) (Y := Y) f.hom b) n v = z'.val from hv]
    exact z'.property
  have h₂ := h₁.change _ (front_change v hJ (along_comm (φ := f) d')
    (fun i j e k t => stokes (gj i k) (gd j t) ha v e hc))
  have h₃ := h₂.change _ (back_change v hK
    (through_comm p (read_comm (X := X) (Y := Y) m))
    (fun i j e k t => stokes (gm i k) (gk j t) ha v e hc))
  obtain ⟨l,tl,el⟩ := h₃
  exact ⟨g,l,tg,tl,eg,el⟩

theorem geometricOfCoverSimple (h : CoverSimple) : KernelDualitySpec.Geometric :=
  geometricOfTransport (transport h)

end IndexGeometry.TOP08.KernelDuality.Faces

namespace IndexGeometry.TOP08.KernelDuality.Extend
open SimpleMaps SmoothPDSpec DeckSpec
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open SmoothCapTorsion (row_apply)
open private joinRows joinBasis from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
open BasedComplex
open private project_succ on_boundary from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_3
variable {G H : Type} [Group G] [Group H] (φ : G →* H)
local notation "ρ" => MonoidAlgebra.mapDomainRingHom ℤ
variable {m n : ℕ} {C D : Chains G}

open KernelInducedReadSpec (vec extend)

@[simp] lemma vec_add (x y : Fin m → ℤ[G]) :
    vec φ (x+y) = vec φ x + vec φ y := by ext k : 1; exact map_add (ρ φ) _ _

@[simp] lemma vec_neg (x : Fin m → ℤ[G]) : vec φ (-x) = -vec φ x := by
  ext k : 1; exact map_neg (ρ φ) _

@[simp] lemma vec_zero : vec (m := m) φ 0 = 0 := by ext k : 1; simp [vec]

lemma lift_single (f : (Fin m → ℤ[G]) →ₗ[ℤ[G]] (Fin n → ℤ[G])) (j) :
    extend φ f (Pi.single j 1) = vec φ (f (Pi.single j 1)) := by
  rw [← Pi.basisFun_apply,extend,Module.Basis.constr_basis]

lemma lift_vec (f : (Fin m → ℤ[G]) →ₗ[ℤ[G]] (Fin n → ℤ[G])) (x) :
    extend φ f (vec φ x) = vec φ (f x) := by
  funext j
  rw [row_apply]
  simp only [lift_single,vec,row_apply f x,map_sum,map_mul]

lemma basis {M : Type} [AddCommGroup M] [Module ℤ[H] M]
    (f g : (Fin m → ℤ[H]) →ₗ[ℤ[H]] M)
    (h : ∀ x, f (vec φ x) = g (vec φ x)) (x) : f x = g x := by
  suffices f = g by rw [this]
  apply (Pi.basisFun ℤ[H] (Fin m)).ext
  intro j
  simpa only [KernelInducedRead.singleVec,Pi.basisFun_apply] using h (Pi.single j 1)

def chains (C : Chains G) : Chains H where
  r := C.r
  bounded := C.bounded
  d i := extend φ (C.d i)
  dd i x := by
    apply basis φ ((extend φ (C.d i)).comp (extend φ (C.d (i+1)))) 0 _ x
    intro y
    simp only [LinearMap.comp_apply,lift_vec,C.dd,vec_zero,LinearMap.zero_apply]

def map (f : Map C D) : Map (chains φ C) (chains φ D) where
  app i := extend φ (f.app i)
  comm i x := by
    apply basis φ ((extend φ (D.d i)).comp (extend φ (f.app (i+1))))
      ((extend φ (f.app i)).comp (extend φ (C.d i))) _ x
    intro y
    simp only [LinearMap.comp_apply,lift_vec,f.comm]

variable {K : BasedComplex G}

theorem exact (L : K.Split) (i : ℤ) :
    LinearMap.ker (extend φ (K.d i)) = LinearMap.range (extend φ (K.d (i+1))) := by
  let h := fun j => (L.lift j).comp (L.project j)
  have eq (x : K.V (i+1)) :
      K.d (i+1) (h (i+1) x) + h i (K.d i x) = x := by
    unfold h
    rw [LinearMap.comp_apply,L.right,project_succ,LinearMap.comp_apply]
    change _ + L.lift i (L.project i (K.bd i x).val) = _
    rw [on_boundary,sub_add_cancel]
  have c (x) : extend φ (K.d (i+1)) (extend φ (h (i+1)) x) +
      extend φ (h i) (extend φ (K.d i) x) = x := by
    apply basis φ (((extend φ (K.d (i+1))).comp (extend φ (h (i+1)))) +
      ((extend φ (h i)).comp (extend φ (K.d i)))) LinearMap.id _ x
    intro y
    simp only [LinearMap.comp_apply,LinearMap.add_apply,lift_vec,← vec_add,eq,LinearMap.id_apply]
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hx
    exact ⟨extend φ (h (i+1)) x,by simpa only [hx,map_zero,add_zero] using c x⟩
  · rintro ⟨y,rfl⟩
    apply basis φ ((extend φ (K.d i)).comp (extend φ (K.d (i+1)))) 0 _ y
    intro z
    have hz : K.d i (K.d (i+1) z) = 0 := by
      rw [← LinearMap.mem_ker,K.exactAt]
      exact ⟨z,rfl⟩
    simp only [LinearMap.comp_apply,lift_vec,hz,vec_zero,LinearMap.zero_apply]

def acyclic (L : K.Split) : BasedComplex H where
  r := K.r
  bounded := K.bounded
  d i := extend φ (K.d i)
  exactAt := exact φ L
  size := K.size
  order := K.order

def change (L : K.Split) : Transport.Change φ K (acyclic φ L) where
  idx _ := Equiv.refl _
  w _ _ := (1,1)
  bd i j k := by
    have h : Transport.unit ((1,1) : Transport.Weight H) = 1 := rfl
    simp only [h,one_mul,mul_one]
    exact congrFun (lift_single φ (K.d i) j) k

lemma extend_pair {k : ℕ}
    (a : ((Fin m → ℤ[G]) × (Fin n → ℤ[G])) ≃ₗ[ℤ[G]] (Fin k → ℤ[G]))
    (ha : KernelSpec.Standard a) :
    ∃ b : ((Fin m → ℤ[H]) × (Fin n → ℤ[H])) ≃ₗ[ℤ[H]] (Fin k → ℤ[H]),
      KernelSpec.Standard b ∧ ∀ x y, b (vec φ x,vec φ y) = vec φ (a (x,y)) := by
  obtain ⟨σ,hx,hy⟩ := ha
  have he : a = joinRows σ := by
    apply LinearEquiv.toLinearMap_injective
    have e₁ : a.toLinearMap.comp (LinearMap.inl _ _ _) =
        (joinRows σ).toLinearMap.comp (LinearMap.inl _ _ _) := by
      apply (Pi.basisFun ℤ[G] (Fin m)).ext
      intro i
      rw [Pi.basisFun_apply]
      exact (hx i).trans ((joinBasis σ).1 i).symm
    have e₂ : a.toLinearMap.comp (LinearMap.inr _ _ _) =
        (joinRows σ).toLinearMap.comp (LinearMap.inr _ _ _) := by
      apply (Pi.basisFun ℤ[G] (Fin n)).ext
      intro i
      rw [Pi.basisFun_apply]
      exact (hy i).trans ((joinBasis σ).2 i).symm
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [show (x,y) = (x,0)+(0,y) by simp,map_add,map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun e₁ x) (DFunLike.congr_fun e₂ y)
  subst a
  refine ⟨joinRows σ,⟨σ,joinBasis _⟩,?_⟩
  intro x y
  funext j
  obtain ⟨j,rfl⟩ := σ.surjective j
  cases j <;> simp [joinRows,vec]

lemma transfer_cone {f : Map C D} (a : Cone f K) (L : K.Split) :
    Nonempty (Cone (map φ f) (acyclic φ L)) := by
  choose b hb he using fun i => extend_pair φ (a.e i) (a.basis i)
  refine ⟨⟨b,hb,?_⟩⟩
  intro i y x
  let lhs := (extend φ (K.d (i+1))).comp (b (i+1)).toLinearMap
  let rhs := (b i).toLinearMap.comp (coneD (extend φ (C.d i)) (extend φ (D.d (i+1)))
    (extend φ (f.app (i+1))))
  have eq (y x) : lhs (vec φ y,vec φ x) = rhs (vec φ y,vec φ x) := by
    change extend φ (K.d (i+1)) (b (i+1) (vec φ y,vec φ x)) =
      b i (extend φ (D.d (i+1)) (vec φ y) + extend φ (f.app (i+1)) (vec φ x),
        -extend φ (C.d i) (vec φ x))
    rw [he,lift_vec,a.boundary,lift_vec,lift_vec,lift_vec,← vec_add,← vec_neg,he]
  change lhs (y,x) = rhs (y,x)
  rw [show (y,x) = (y,0)+(0,x) by simp,map_add,map_add]
  apply congrArg₂ (· + ·)
  · apply basis φ (lhs.comp (LinearMap.inl _ _ _)) (rhs.comp (LinearMap.inl _ _ _)) _ y
    intro z
    simpa only [vec_zero] using! eq z 0
  · apply basis φ (lhs.comp (LinearMap.inr _ _ _)) (rhs.comp (LinearMap.inr _ _ _)) _ x
    intro z
    simpa only [vec_zero] using! eq 0 z

theorem torsion_map (f : Map C D) (t : Wh G) (ht : torsion f t) :
    torsion (map φ f) (Wh.map φ t) := by
  obtain ⟨K,a,L,P,rfl⟩ := ht
  obtain ⟨b⟩ := transfer_cone φ a L
  obtain ⟨M⟩ := hasSplit (acyclic φ L)
  obtain ⟨Q⟩ := hasPresentation M
  exact ⟨_,b,M,Q,((change φ L).value_eq L P M Q).symm⟩

theorem simple_map (f : Map C D) (ht : torsion f 0) : torsion (map φ f) 0 := by
  simpa using torsion_map φ f 0 ht

lemma bar_map (x : ℤ[G]) : ρ φ (bar x) = bar (ρ φ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single g a =>
    have hs (s : G) : ρ φ (MonoidAlgebra.single s a) =
        MonoidAlgebra.single (φ s) a := MonoidAlgebra.mapDomain_single (f := ⇑φ)
    rw [DeckChains.bar_single,hs,hs,DeckChains.bar_single,map_inv]

def dual (E : Dual n C D) : Dual n (chains φ C) (chains φ D) where
  index := E.index
  diff p i e j k := by
    change extend φ (D.d i) (Pi.single _ 1) _ =
      _ • bar (extend φ (C.d p) (Pi.single k 1) j)
    rw [lift_single,lift_single]
    unfold vec
    erw [E.diff p i e j k,map_zsmul,bar_map]

end IndexGeometry.TOP08.KernelDuality.Extend

namespace IndexGeometry.TOP08.KernelDuality.Faces
open SimpleMaps SmoothPDSpec DeckSpec DualCells
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
variable {G H : Type} [Group G] [Group H] {n : ℕ}
    {C U D : Chains G} {Z : Type} [TopologicalSpace Z]

/-- The comparison is valid for any group homomorphism. -/
theorem Simple.extend {E : Dual n C U} {u : Read Z C} {v : Read Z D}
    {w : ZChain Z n} (hm : Simple E (entries w u v)) (φ : G →* H) :
    Simple (Extend.dual φ E) (entries (D := Extend.chains φ D) w
      (fun i x => KernelInducedReadSpec.vec φ (u i x)) (fun i x => KernelInducedReadSpec.vec φ (v i x))) := by
  obtain ⟨h,ht,he⟩ := hm
  refine ⟨Extend.map φ h,Extend.simple_map φ h ht,?_⟩
  intro p q e j k
  change KernelInducedReadSpec.extend φ (h.app q) (Pi.single (E.index p q (by omega) j) 1) k = _
  rw [Extend.lift_single]
  unfold KernelInducedReadSpec.vec
  erw [he p q e j k]
  simp only [entries,pair,component,Finsupp.sum,map_sum,map_zsmul,map_mul,Extend.bar_map]

open P202.Cellular P202Specs.Topology
theorem model_extension {X : Type} [TopologicalSpace X] [CWStructure X] {b : X}
    {A B : Subcomplex X} {C D U : Chains (Pi1 X b)}
    (P : Model A b C) (Q : Model B b D) (w : ZChain (IdSpace b) n)
    (E : Dual n C U) (f : Map U D) (hf : capMatrix false P Q w E f)
    (ht : torsion f 0) (φ : Pi1 X b →* H) :
    Simple (Extend.dual φ E) (entries (D := Extend.chains φ D) w
      (fun i x => KernelInducedReadSpec.vec φ (P.read i (Finsupp.single x 1)))
      (fun i x => KernelInducedReadSpec.vec φ (Q.read i (Finsupp.single x 1)))) := by
  exact Simple.extend (E := E) (u := fun i x => P.read i (Finsupp.single x 1))
    (v := fun i x => Q.read i (Finsupp.single x 1)) (w := w)
    ⟨f,ht,fun p q e j k => hf p q e j k⟩ φ

end IndexGeometry.TOP08.KernelDuality.Faces

namespace IndexGeometry.TOP08.KernelDuality.Faces
open SimpleMaps SmoothPDSpec DeckSpec KernelDualitySpec DualCells
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G : Type} [Group G] {C D V M N U : Chains G} {n : ℕ}
    {Z : Type} [TopologicalSpace Z]

def relabel (p : Map C M) (u : Read Z C) : Read Z M := fun i s => p.app i (u i s)

lemma pull_simple (E : Dual n C V) (F : Dual n M U) (p : Map C M)
    (hp : Transport.Monomial p) (a : Map U V) (ha : Pull E F p a) : torsion a 0 := by
  obtain ⟨e,w,h⟩ := hp
  let s := fun i : ℤ => (n : ℤ) - i
  have hs (i) : s i + i = n := by dsimp [s]; omega
  let d := fun i => (F.index (s i) i (hs i)).symm.trans (e (s i)).symm
  let J := fun i => (d i).trans (E.index (s i) i (hs i))
  let W : ∀ i, Fin (U.r i) → Transport.Weight G :=
    fun i j => ((w (s i) (d i j)).1,(w (s i) (d i j)).2⁻¹)
  apply Transport.monoTorsion a J W
  intro i j
  funext k
  obtain ⟨x,rfl⟩ := (F.index (s i) i (hs i)).surjective j
  obtain ⟨y,rfl⟩ := (E.index (s i) i (hs i)).surjective k
  obtain ⟨x,rfl⟩ := (e (s i)).surjective x
  rw [ha (s i) i (hs i),h]
  by_cases he : x = y
  · subst y
    simp [W,J,d,Transport.unit]
  simp [W,J,d,he,Ne.symm he]

theorem Simple.relabel {E : Dual n C V} {u : Read Z C} {v : Read Z D} {w : ZChain Z n}
    (h : Simple E (entries w u v)) (F : Dual n M U) (p : Map C M) (r : Map D N)
    (hp : Transport.Monomial p) (hr : Transport.Monomial r) :
    Simple F (entries w (Faces.relabel p u) (Faces.relabel r v)) := by
  obtain ⟨a,ha⟩ := pull_exists E F p
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨e,l,hl⟩ := hr
  have ht := chainCompositionProof _ _ _ _
    (chainCompositionProof _ _ _ _ (pull_simple E F p hp a ha) hf) (Transport.monoTorsion r e l hl)
  refine ⟨comp r (comp f a),by simpa using ht,?_⟩
  intro i j e x y
  exact pushedEntries E F p r a f ha w i j (by omega)
    (fun z => u i (front e z)) (fun z => v j (back e z)) (he i j e) x y
end IndexGeometry.TOP08.KernelDuality.Faces

namespace IndexGeometry.TOP08.KernelDuality.Faces
open SimpleMaps SmoothPDSpec DeckSpec DualCells
open P202Specs.AlexanderWhitney
open P202Specs.SingularChains (face)
open scoped MonoidAlgebra TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {G : Type} [Group G] {C D U : Chains G} {n p q : ℕ}

open P202.Cellular P202Specs.Topology SmoothCapTorsion
variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X} {A B : Subcomplex X}
    {φ : Pi1 X b →* G}

def Via (φ : Pi1 X b →* G) (A : Subcomplex X) (u : Test (IdSpace b) G p) : Prop :=
  (∀ s, (∀ x, (eval s x).val.1 ∈ A.carrier) → u s = 0) ∧
  ∀ s g, u (post (DeckChains.moving (ContinuousMap.id X) b g) s) =
    MonoidAlgebra.single (φ g) 1 * u s

def BoundaryOver (A B : Subcomplex X) (w : ZChain (IdSpace b) n) :=
  ∀ m (e : m+1=n),
    let z := push (SmoothCapTorsion.down b) m
      (P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of (IdSpace b)) m (e.symm ▸ w))
    supported A.carrier z ∨ supported B.carrier z

theorem Via.stokes {u : Test (IdSpace b) G p} {v : Test (IdSpace b) G q}
    (hu : Via φ A u) (hv : Via φ B v) {w : ZChain (IdSpace b) n}
    (hw : BoundaryOver A B w) (e : p+q+1=n) : Stokes w u v e := by
  subst n
  unfold Stokes
  rw [pair_boundary]
  let L : ZChain (IdSpace b) (p+q) →ₗ[ℤ] RingOf G :=
    Finsupp.llift _ ℤ ℤ _ fun s => bar (u (front (show p+q=p+q from rfl) s)) * v (back (show p+q=p+q from rfl) s)
  refine descent (A := A) (B := B) L ?_ ?_ _ (hw (p+q) rfl)
  · intro s t h
    obtain ⟨g,rfl⟩ := same_projection h
    simp only [L,Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum_single_index,
      zero_smul,one_smul]
    let F := DeckChains.moving (ContinuousMap.id X) b g
    change _ = bar (u (post F (front (p := p) (q := q) rfl s))) *
      v (post F (back (p := p) (q := q) rfl s))
    rw [hu.2,hv.2,DeckChains.bar_mul,DeckChains.bar_single,mul_assoc,
      ← mul_assoc (MonoidAlgebra.single (φ g)⁻¹ _),MonoidAlgebra.single_mul_single,
      inv_mul_cancel,one_mul,← MonoidAlgebra.one_def,one_mul]
  · intro s hs
    simp only [L,Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum_single_index,
      zero_smul,one_smul]
    rcases hs with h|h
    · rw [hu.1 _ (fun x => h ((SimplexCategory.toTop₀.map
        (intervalInclusion 0 p (p+q) (by omega))).hom x)),map_zero,zero_mul]
    · rw [hv.1 _ (fun x => h ((SimplexCategory.toTop₀.map
        (intervalInclusion p q (p+q) (by omega))).hom x)),mul_zero]

theorem Simple.changeVia {u u' : Read (IdSpace b) C} {v v' : Read (IdSpace b) D}
    {a : Track (IdSpace b) C} {d : Track (IdSpace b) D}
    {E : Dual n C U} {w : ZChain (IdSpace b) n} (h : Simple E (entries w u v))
    (hw : BoundaryOver A B w) (hu : Comm u') (hv : Comm v)
    (ha : Between u u' a) (hd : Between v v' d)
    (ga : ∀ i j, Via φ A (component (a i) j)) (gv : ∀ i j, Via φ B (component (v i) j))
    (gu : ∀ i j, Via φ A (component (u' i) j)) (gd : ∀ i j, Via φ B (component (d i) j)) :
    Simple E (entries w u' v') := by
  have h' := h.change _ (front_change w ha hv
    (fun i j e k t => (ga i k).stokes (gv j t) hw e))
  exact h'.change _ (back_change w hd hu
    (fun i j e k t => (gu i k).stokes (gd j t) hw e))

end IndexGeometry.TOP08.KernelDuality.Faces

namespace IndexGeometry.TOP08.KernelDuality.Faces
open P202.Cellular P202Specs.Topology SimpleMaps DeckSpec SmoothPDSpec DualCells
open SmoothCapTorsion (pushL cover diagonal tensor_vanishes evaluate_diagonal
  lift_chain boundary_supported)
open P202Specs.CupProduct FlagComparison
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X : Type} [TopologicalSpace X] [CWStructure X] {b : X} {n : ℕ}
    {A B R T : Subcomplex X} {C D U : Chains (Pi1 X b)}

abbrev project (b : X) := SmoothCapTorsion.down b

/-- A relative filling downstairs lifts modulo the other components. -/
lemma lift_filling (ha : (connectedComponent b)ᶜ ⊆ R.carrier)
    (w v : ZChain (IdSpace b) n)
    (he : relZero R.carrier (pushL (project b) n w - pushL (project b) n v)) :
    ∃ c : ZChain (IdSpace b) (n+1), supported R.carrier
      (pushL (project b) n (w-v-chainBoundary ℤ (cover b) n c)) := by
  obtain ⟨y,hy⟩ := he
  obtain ⟨c,hc⟩ := lift_chain b y
  refine ⟨c,?_⟩
  have h := boundary_supported R.carrier _ (sup_mono ha hc)
  change supported R.carrier (pushL (project b) n w - pushL (project b) n v -
    chainBoundary ℤ (TopCat.of X) n y) at hy
  have hd : pushL (project b) n (chainBoundary ℤ (cover b) n c) =
      chainBoundary ℤ (TopCat.of X) n (pushL (project b) (n+1) c) :=
    congrArg (fun f => ModuleCat.Hom.hom f c)
      (P202.SingularChains.chainMap_boundary ℤ ℤ (TopCat.ofHom (project b)) n).symm
  rw [map_sub,map_sub,hd]
  rw [map_sub] at h
  have h' := sup_add hy h
  rw [sub_add_sub_cancel] at h'
  exact h'

def modelTable (P : Model A b C) (Q : Model B b D) (w : ZChain (IdSpace b) n) :
    Table n C D := entry P Q w

theorem Simple.replace {P : Model A b C} {Q : Model B b D}
    {w v : ZChain (IdSpace b) n} {E : Dual n C U}
    (h : Simple E (modelTable P Q w)) (ha : (connectedComponent b)ᶜ ⊆ R.carrier)
    (hr : R = A ∨ R = B)
    (he : relZero R.carrier (pushL (project b) n w - pushL (project b) n v)) :
    Simple E (modelTable P Q v) := by
  obtain ⟨c,hc⟩ := lift_filling ha w v he
  apply h.change (modelTable P Q c)
  intro p q e j k
  have hv := tensor_vanishes P Q (diagonal n) e j k
    (w-v-chainBoundary ℤ (cover b) n c) (by
                                          rcases hr with rfl|rfl
                                          · exact .inl hc
                                          · exact .inr hc)
  rw [map_sub,map_sub,sub_eq_zero] at hv
  have ht (y : ZChain (IdSpace b) n) :
      SmoothCapTorsion.tensor P Q (diagonal n) e j k y = entry P Q y p q e j k :=
    evaluate_diagonal P Q y e j k
  rw [ht,ht,ht,← boundary P Q c e j k] at hv
  unfold modelTable
  rw [sub_eq_iff_eq_add.mp hv]
  abel

/-- Normalize the zero-torsion witness at a prescribed lifted representative.
Only its projection on the chosen component is specified. -/
theorem component_simple (A : Subcomplex X)
    (y : PDSpec.cycles (X := TopCat.of X) A.carrier n) (b : X) (r : Bool)
    (h : zeroAt A (PDSpec.cls y) b r false) (v : ZChain (IdSpace b) n)
    (hv : supported (connectedComponent b)ᶜ (y.val - pushL (project b) n v)) :
    ∃ (R T : Subcomplex X), R.carrier = A.carrier ∪ (connectedComponent b)ᶜ ∧
      T.carrier = (connectedComponent b)ᶜ ∧
      BoundaryOver (if r then R else T) (if r then T else R) v ∧
      ∃ (C D U : Chains (Pi1 X b)) (P : Model (if r then R else T) b C)
        (Q : Model (if r then T else R) b D) (E : Dual n C U),
        Simple E (modelTable P Q v) := by
  obtain ⟨R,T,hR,hT,z,w,hz,hw,C,D,U,P,Q,E,f,hf,ht⟩ := h
  refine ⟨R,T,hR,hT,?_,C,D,U,P,Q,E,?_⟩
  · intro m e
    subst n
    have h := SmoothPD.projected_cycle_side hR y _ hv T r
    have hd : pushL (project b) m (chainBoundary ℤ (cover b) m v) =
        chainBoundary ℤ (TopCat.of X) m (pushL (project b) (m+1) v) :=
      congrArg (fun f => ModuleCat.Hom.hom f v)
        (P202.SingularChains.chainMap_boundary ℤ ℤ (TopCat.ofHom (project b)) m).symm
    change supported _ (pushL (project b) m (chainBoundary ℤ (cover b) m v)) ∨
      supported _ (pushL (project b) m (chainBoundary ℤ (cover b) m v))
    rw [hd]
    exact h
  · have hs : Simple E (modelTable P Q w) := ⟨f,ht,fun p q e => hf p q e⟩
    have ha : A.carrier ⊆ R.carrier := by rw [hR]; exact Set.subset_union_left
    have hb : (connectedComponent b)ᶜ ⊆ R.carrier := by rw [hR]; exact Set.subset_union_right
    apply hs.replace hb (by cases r <;> simp)
    have hy := SmoothBoundaryOrientation.representative_difference y z hz.symm
    have hd := relZero_sub (relZero_sub (relZero_of_sup (sup_mono hb hv))
      (relZero_mono ha hy)) (relZero_of_sup (sup_mono hb hw))
    convert hd using 1
    change pushL (project b) n w - pushL (project b) n v =
      y.val - pushL (project b) n v - (y.val-z.val) - (z.val - pushL (project b) n w)
    abel

end IndexGeometry.TOP08.KernelDuality.Faces

namespace IndexGeometry.TOP08.KernelDuality.Faces
open SimpleMaps SmoothPDSpec DeckSpec DualCells
open SmoothCapTorsion (row_apply)
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {G : Type} [Group G] {C D M N U V : Chains G} {n : ℕ}
  {I : Type} [Fintype I]

/-- Push a local cap table through two based inclusions. On the dual side
the coefficients act by the adjoint of the inclusion. -/
def block (p : Map C M) (r : Map D N) (l : Table n C D) : Table n M N :=
  fun s t e j k => ∑ a, ∑ b, bar (p.app s (Pi.single a 1) j) * l s t e a b *
    r.app t (Pi.single b 1) k

lemma block_entries {Z : Type} [TopologicalSpace Z] (p : Map C M) (r : Map D N)
    (w : ZChain Z n) (u : Read Z C) (v : Read Z D) :
    block p r (entries w u v) = entries w (relabel p u) (relabel r v) := by
  funext s t e j k
  simp only [block,entries,pair,component,relabel,Finsupp.sum,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [row_apply (p.app s),row_apply (r.app t),map_sum,Finset.sum_mul,Finset.smul_sum]
  simp only [Finset.mul_sum,Finset.smul_sum,DeckChains.bar_mul,mul_assoc]

def totalTable (l : I → Table n C D) : Table n C D :=
  fun s t e j k => ∑ i, l i s t e j k

theorem simple_blocks {L R W : I → Chains G} (p : ∀ i, Map (L i) M)
    (r : ∀ i, Map (R i) N) (hp : KernelBlockSum.Partition p) (hr : KernelBlockSum.Partition r)
    (E : ∀ i, Dual n (L i) (W i)) (F : Dual n M V)
    (l : ∀ i, Table n (L i) (R i)) (h : ∀ i, Simple (E i) (l i)) :
    Simple F (totalTable fun i => block (p i) (r i) (l i)) := by
  unfold Simple at h
  choose a ht ha using h
  obtain ⟨g,hg,he⟩ := KernelBlockSum.simpleSum p r hp hr E F a ht
  refine ⟨g,hg,?_⟩
  intro s t e j k
  rw [he s t (by omega)]
  simp only [totalTable,block,ha _ s t e]

lemma Change.trans {l m o : Table n C D} {a b : Table (n+1) C D}
    (h : Change l m a) (h' : Change m o b) : Change l o (fun i j e k t => a i j e k t + b i j e k t) := by
  intro s t e j k
  rw [h,h']
  simp only [add_mul,mul_add,Finset.sum_add_distrib,smul_add]
  abel

lemma total_change {l m : I → Table n C D} {a : I → Table (n+1) C D}
    (h : ∀ i, Change (l i) (m i) (a i)) :
    Change (totalTable l) (totalTable m) (totalTable a) := by
  intro s t e j k
  simp only [totalTable,fun i => h i s t e j k,Finset.sum_add_distrib,← Finset.smul_sum,
    Finset.sum_mul,Finset.mul_sum]
  exact congrArg₂ (· + ·) (congrArg (fun z : RingOf G => totalTable m s t e j k +
      (-1 : ℤ)^s • z) (Finset.sum_comm)) Finset.sum_comm

lemma total_entries {Z : Type} [TopologicalSpace Z] (w : I → ZChain Z n)
    (u : Read Z C) (v : Read Z D) :
    totalTable (fun i => entries (w i) u v) = entries (∑ i, w i) u v := by
  funext p q e j k
  let L : ZChain Z n →ₗ[ℤ] RingOf G :=
    Finsupp.llift _ ℤ ℤ _ fun s => bar (u p (front e s) j) * v q (back e s) k
  exact (map_sum L w Finset.univ).symm

end IndexGeometry.TOP08.KernelDuality.Faces

namespace IndexGeometry.TOP08.KernelDuality.Faces
open P202.Cellular P202Specs.Topology SimpleMaps DeckSpec SmoothPDSpec DualCells
open SmoothCapTorsion (post pushL)
open KernelModelReadSpec
open P202Specs.SingularChains (face)
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X : Type} [TopologicalSpace X] [CWStructure X] {x : X} {n : ℕ}
    {G : Type} [Group G] {A B : Subcomplex X} {C : Chains (Pi1 X x)}
    {M N : Chains G} {φ : Pi1 X x →* G}

def extended (φ : Pi1 X x →* G) (P : Model A x C) :
    Read (IdSpace x) (Extend.chains φ C) :=
  fun i s => KernelInducedReadSpec.vec φ (P.read i (Finsupp.single s 1))

lemma extended_comm (φ : Pi1 X x →* G) (P : Model A x C) : Comm (extended φ P) := by
  intro p j
  funext s
  change KernelInducedReadSpec.extend φ (C.d p) (KernelInducedReadSpec.vec φ (P.read (p+1) (Finsupp.single s 1))) j =
    ∑ i : Fin (p+2), (-1 : ℤ)^i.val • KernelInducedReadSpec.vec φ (P.read p (Finsupp.single (face i s) 1)) j
  rw [Extend.lift_vec,P.comm,P202.SingularChains.boundary_single,map_sum]
  simp only [KernelInducedReadSpec.vec,Finset.sum_apply,Pi.smul_apply,map_zsmul,map_sum]

lemma extended_via (P : Model A x C) (p : Map (Extend.chains φ C) M) (n : ℕ) j :
    Via φ A (component (relabel p (extended φ P) n) j) := by
  constructor
  · intro s hs
    have e := P.lower n s (fun y => Or.inl (hs y))
    simp only [component,relabel,extended,e,Extend.vec_zero,map_zero,Pi.zero_apply]
  intro s g
  let t := post (DeckChains.moving (ContinuousMap.id X) x g) s
  have eq : KernelInducedReadSpec.vec φ (P.read n (Finsupp.single t 1)) =
      MonoidAlgebra.single (φ g) (1 : ℤ) • KernelInducedReadSpec.vec φ (P.read n (Finsupp.single s 1)) := by
    rw [P.deck n g s t (fun _ => rfl)]
    funext k
    simp only [KernelInducedReadSpec.vec,Pi.smul_apply,smul_eq_mul,LocalSpec.unitG,map_mul,
      show MonoidAlgebra.mapDomainRingHom ℤ φ (MonoidAlgebra.single g 1) = MonoidAlgebra.single (φ g) 1 from MonoidAlgebra.mapDomain_single]
  change p.app n (KernelInducedReadSpec.vec φ (P.read n (Finsupp.single t 1))) j = _
  rw [eq,map_smul]
  rfl

lemma tracks {u v : Read (IdSpace x) M} (h : ReadHomotopy (C := M) A x φ u v) :
    ∃ a : Track (IdSpace x) M, Between u v a ∧
      ∀ i j, Via φ A (component (a i) j) := by
  obtain ⟨a,ha,he,hz,hs⟩ := h
  refine ⟨a,⟨?_,?_⟩,?_⟩
  · intro j
    funext s
    exact congrFun (sub_eq_iff_eq_add'.mp (hz s)) j
  · intro p j
    funext s
    have h := congrFun (sub_eq_iff_eq_add'.mp (hs p s)) j
    simpa only [component,cob,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,add_assoc] using h
  · intro i j
    constructor
    · intro s h
      exact congrFun (ha i s h) j
    intro s g
    exact congrFun (he i g s (post (DeckChains.moving (ContinuousMap.id X) x g) s)
      (fun _ => rfl)) j

lemma over_mem (z : IdSpace x) : z.val.1 ∈ connectedComponent x := by
  let := JointTopology.CWTopology.localPaths X
  rw [← pathComponent_eq_connectedComponent,mem_pathComponent_iff]
  have he : z.val.1 = z.val.2.1 := z.property
  change Joined x z.val.1
  rw [he]
  exact ⟨z.val.2.2.out.out⟩

end IndexGeometry.TOP08.KernelDuality.Faces

namespace IndexGeometry.TOP08.KernelDuality.Faces
open P202.Cellular P202Specs.Topology SimpleMaps DeckSpec SmoothPDSpec DualCells
open SmoothCapTorsion (post pushL)
open KernelModelReadSpec KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Components
variable {X : Type} [TopologicalSpace X] [CWStructure X] {n : ℕ}

lemma finite_components (hf : Finite (Σ n, Cell X n)) : Finite (ConnectedComponents X) := by
  let z (n : ℕ) : Disk n := ⟨0,by simp⟩
  let c : (Σ n, Cell X n) → ConnectedComponents X :=
    fun a => ConnectedComponents.mk (characteristic X a.1 a.2 (z a.1))
  apply Finite.of_surjective c
  intro t
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe t
  have hy : y ∈ ⋃ (n : ℕ) (a : Cell X n), openCell X n a := by
    rw [CWStructure.cover]; trivial
  obtain ⟨n,h⟩ := Set.mem_iUnion.mp hy
  obtain ⟨a,v,rfl⟩ := Set.mem_iUnion.mp h
  refine ⟨⟨n,a⟩,ConnectedComponents.coe_eq_coe'.mpr ?_⟩
  let : PreconnectedSpace (Disk n) := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected
  exact (isPreconnected_range (characteristic X n a).continuous).subset_connectedComponent
    (Set.mem_range_self (interiorInclusion n v)) (Set.mem_range_self (z n))

lemma representatives (hf : Finite (Σ n, Cell X n)) :
    ∃ (I : Type) (_ : Fintype I) (x : I → X), ∀ y : X, ∃! i, y ∈ connectedComponent (x i) := by
  let := finite_components hf
  choose x hx using (ConnectedComponents.surjective_coe (α := X))
  refine ⟨ConnectedComponents X,Fintype.ofFinite _,x,fun y => ⟨ConnectedComponents.mk y,?_,?_⟩⟩
  · exact ConnectedComponents.coe_eq_coe'.mp (hx _).symm
  intro i hi
  exact (hx i).symm.trans (ConnectedComponents.coe_eq_coe'.mpr hi).symm

lemma project_support (x : X) (w : ZChain (IdSpace x) n) :
    supported (connectedComponent x) (pushL (SmoothCapTorsion.down x) n w) := by
  intro s hs
  obtain ⟨u,_,hu⟩ := FlagComparison.map_support _ _ hs
  rw [SmoothCapTorsion.push_single,Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at hu
  subst s
  exact fun y => over_mem (eval u y)

omit [CWStructure X] in
lemma sum_projections {I : Type} [Fintype I] (x : I → X)
    (hx : ∀ y : X, ∃! i, y ∈ connectedComponent (x i))
    (c : ZChain X n) (v : I → ZChain X n)
    (hc : ∀ i, supported (connectedComponent (x i))ᶜ (c - v i))
    (hv : ∀ i, supported (connectedComponent (x i)) (v i)) :
    ∑ i, v i = c := by
  ext s
  obtain ⟨i,hi,huniq⟩ := hx (eval s (base n))
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single i]
  · have h : s ∉ (c - v i).support := fun h => hc i s h (base n) hi
    rw [Finsupp.notMem_support_iff,Finsupp.sub_apply,sub_eq_zero] at h
    exact h.symm
  · intro j _ h
    by_contra hn
    exact h (huniq j (hv j s (Finsupp.mem_support_iff.mpr hn) (base n)))
  · simp

end Components

section
variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] {b : Y}
    {R A : Subcomplex X} {ω : ∀ n, DiskOrientation.{0} n}
    {f : C(X,Y)} {a : Choices f b R} [CWStructure (DeckSpec.Space f b)]
    {P : Frame f b R ω a} {M : Chains (Pi1 Y b)}
    {x : X} {φ : Pi1 X x →* Pi1 Y b} (F : Transport.Over (ContinuousMap.id X) f x b φ)

def restricted (m : Enumeration P M) : Read (IdSpace x) M :=
  fun i s => read (X := X) (Y := Y) m i (post F.map s)

omit [CWStructure Y] in
lemma restricted_comm (m : Enumeration P M) :
    Comm (restricted (X := X) (Y := Y) F m) := by
  intro i j
  funext s
  exact congrFun (read_comm (X := X) (Y := Y) m i j) (post F.map s)

omit [CWStructure Y] in
lemma restricted_via (m : Enumeration P M)
    (hA : A.carrier = R.carrier ∪ (connectedComponent x)ᶜ) (n : ℕ) j :
    Via φ A (component (restricted (X := X) (Y := Y) F m n) j) := by
  have h := read_good (X := X) (Y := Y) m n j
  constructor
  · intro s hs
    apply h.1 (post F.map s)
    intro y
    change (F.map (eval s y)).val.1 ∈ R.carrier
    rw [F.base]
    have he := hs y
    rw [hA] at he
    exact he.resolve_right (fun hn => hn (over_mem _))
  intro s g
  exact h.2 (post F.map s) (post F.map (post (DeckChains.moving (ContinuousMap.id X) x g) s))
    (φ g) (fun y => F.equiv g (eval s y))

omit [CWStructure X] [CWStructure Y] [CWStructure (DeckSpec.Space f b)] in
lemma push_over {n : ℕ} (w : ZChain (IdSpace x) n) :
    pushL (down (X := X) (Y := Y) f b) n (push F.map n w) =
      push (SmoothCapTorsion.down x) n w := by
  exact SmoothCapTorsion.Cell.push_comp F.map (down (X := X) (Y := Y) f b)
    (SmoothCapTorsion.down x) F.base w
end

end IndexGeometry.TOP08.KernelDuality.Faces

namespace IndexGeometry.TOP08.KernelDuality.Faces
open P202.Cellular P202Specs.Topology SimpleMaps DeckSpec SmoothPDSpec DualCells
open KernelModelReadSpec KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] {b : Y}
    {R A : Subcomplex X} {ω : ∀ n, DiskOrientation.{0} n}
    {f : C(X,Y)} {a : Choices f b R} [CWStructure (DeckSpec.Space f b)]
    {P : Frame f b R ω a} {M C : Chains (Pi1 Y b)}

/-- A signed inclusion identifying the based rows by their underlying cells. -/
structure Aligned (m : Enumeration P M) (x : X) (p : Map C M) where
  S : Subcomplex X
  carrier : S.carrier = R.carrier ∪ (connectedComponent x)ᶜ
  negative : ∀ i, i < 0 → C.r i = 0
  enum : ∀ n : ℕ, Fin (C.r n) ≃ RelCell S n
  σ : ∀ i, Fin (C.r i) → Fin (M.r i)
  cell : ∀ (n : ℕ) j, (m.index n (σ n j)).val = (enum n j).val
  w : ∀ i, Fin (C.r i) → Transport.Weight (Pi1 Y b)
  basis : ∀ i j, p.app i (Pi.single j 1) = Transport.unit (w i j) • Pi.single (σ i j) 1

def partition {I : Type} [Finite I] (x : I → X)
    (hx : ∀ y : X, ∃! i, y ∈ connectedComponent (x i))
    {L : I → Chains (Pi1 Y b)} (m : Enumeration P M) (p : ∀ i, Map (L i) M)
    (h : ∀ i, Aligned (X := X) (Y := Y) m (x i) (p i)) :
    KernelBlockSum.Partition p := by
  let σ (s : ℤ) (z : Σ i, Fin ((L i).r s)) := (h z.1).σ s z.2
  have he (s : ℤ) : Function.Bijective (σ s) := by
    by_cases hs : s < 0
    · have em (z : Σ i, Fin ((L i).r s)) : False := by
        have h0 := (h z.1).negative s hs
        have h1 := z.2.isLt
        omega
      exact ⟨fun z _ _ => (em z).elim,fun j => False.elim (by
        have := m.negative s hs
        have := j.isLt
        omega)⟩
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n : ℤ) = s := ⟨s.toNat,by omega⟩
    exact KernelInducedRead.partition x hx R (fun i => (h i).S)
      (fun i => (h i).carrier) n (r := fun i => (L i).r n) (fun i => (h i).enum n)
      (m.index n) (fun i => (h i).σ n) (fun i => (h i).cell n)
  exact ⟨fun s => Equiv.ofBijective (σ s) (he s),fun s i => (h i).w s,
    fun s i => (h i).basis s⟩

variable {x : X} {φ : Pi1 X x →* Pi1 Y b} {L : Chains (Pi1 X x)}
  {F : Transport.Over (ContinuousMap.id X) f x b φ}

omit [CWStructure Y] in
theorem make_aligned (m : Enumeration P M)
    (hA : A.carrier = R.carrier ∪ (connectedComponent x)ᶜ) (Q : Model A x L)
    (I : ∀ i, (Fin (L.r i) → ℤ[Pi1 Y b]) →ₗ[ℤ[Pi1 Y b]] M.V i)
    (σ : ∀ i, Fin (L.r i) → Fin (M.r i))
    (hi : letI := Q.cw
          ∀ (n : ℕ) j, (m.index n (σ n j)).val = (Q.enum.index n j).val)
    (hw : ∀ i j, ∃ w : Transport.Weight (Pi1 Y b),
      I i (Pi.single j 1) = Transport.unit w • (Pi.single (σ i j) 1 : M.V i))
    (hd : ∀ i z, M.d i (I (i+1) z) = I i (KernelInducedReadSpec.extend φ (L.d i) z))
    (ht : ReadHomotopy (C := M) A x φ (fun p s => I p (extended φ Q p s))
      (restricted (X := X) (Y := Y) F m)) :
    ∃ p : Map (Extend.chains φ L) M, Nonempty (Aligned (X := X) (Y := Y) m x p) ∧
      ReadHomotopy (C := M) A x φ (relabel p (extended φ Q))
        (restricted (X := X) (Y := Y) F m) := by
  let := Q.cw
  choose w hw using hw
  exact ⟨⟨I,hd⟩,⟨⟨A,hA,Q.enum.negative,Q.enum.index,σ,hi,w,hw⟩⟩,ht⟩

end IndexGeometry.TOP08.KernelDuality.Faces

namespace IndexGeometry.TOP08.KernelDuality.Faces
open P202.Cellular P202Specs.Topology SimpleMaps DeckSpec SmoothPDSpec DualCells
open KernelModelReadSpec KTheoryFoundations.EquivariantPrismChainsSpec
open SmoothCapTorsion (pushL)
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section
variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] {b : Y}
    {R S A B : Subcomplex X} {ω : ∀ n, DiskOrientation.{0} n}
    {f : C(X,Y)} {a : Choices f b R} {a' : Choices f b S}
    [CWStructure (DeckSpec.Space f b)]
    {P : Frame f b R ω a} {Q : Frame f b S ω a'}
    {M N : Chains (Pi1 Y b)} {n : ℕ}
    (m : Enumeration P M) (d : Enumeration Q N)

/-- The cap comparison on one component, together with its contribution
to the global homotopy. Its lifted chain projects to the required part
of the given cycle. -/
structure Piece (m : Enumeration P M) (d : Enumeration Q N) (x : X) (c : ZChain X n) where
  L : Chains (Pi1 Y b)
  K : Chains (Pi1 Y b)
  W : Chains (Pi1 Y b)
  E : Dual n L W
  p : Map L M
  r : Map K N
  left : Aligned (X := X) (Y := Y) m x p
  right : Aligned (X := X) (Y := Y) d x r
  table : Table n L K
  simple : Simple E table
  v : ZChain (DeckSpec.Space f b) n
  complement : supported (connectedComponent x)ᶜ
    (c - pushL (down (X := X) (Y := Y) f b) n v)
  support : supported (connectedComponent x) (pushL (down (X := X) (Y := Y) f b) n v)
  h : Table (n+1) M N
  change : Change (block p r table)
    (entries v (read (X := X) (Y := Y) m) (read (X := X) (Y := Y) d)) h

variable {x : X} {φ : Pi1 X x →* Pi1 Y b}
    {L K W : Chains (Pi1 X x)} (F : Transport.Over (ContinuousMap.id X) f x b φ)

omit [CWStructure Y] in
lemma component_change (hA : A.carrier = R.carrier ∪ (connectedComponent x)ᶜ)
    (T : Model A x L) (T' : Model B x K)
    (p : Map (Extend.chains φ L) M) (r : Map (Extend.chains φ K) N)
    (hp : ReadHomotopy (C := M) A x φ (relabel p (extended φ T))
      (restricted (X := X) (Y := Y) F m))
    (hr : ReadHomotopy (C := N) B x φ (relabel r (extended φ T'))
      (restricted (X := X) (Y := Y) F d))
    (v : ZChain (IdSpace x) n) (hv : BoundaryOver A B v) :
    ∃ h : Table (n+1) M N, Change (block p r (entries v (extended φ T) (extended φ T')))
      (entries (push F.map n v) (read (X := X) (Y := Y) m) (read (X := X) (Y := Y) d)) h := by
  obtain ⟨u,hu,gu⟩ := tracks hp
  obtain ⟨w,hw,gw⟩ := tracks hr
  have h₁ := front_change v hu (through_comm r (extended_comm φ T'))
    (fun i j e k l => (gu i k).stokes (extended_via T' r j l) hv e)
  have h₂ := back_change v hw (restricted_comm (X := X) (Y := Y) F m)
    (fun i j e k l => (restricted_via (X := X) (Y := Y) F m hA i k).stokes (gw j l) hv e)
  have he : entries (push F.map n v) (read (X := X) (Y := Y) m) (read (X := X) (Y := Y) d) =
      entries v (restricted (X := X) (Y := Y) F m) (restricted (X := X) (Y := Y) F d) := by
    funext i j e k l
    exact pair_map F.map v e (component (read (X := X) (Y := Y) m i) k)
      (component (read (X := X) (Y := Y) d j) l)
  rw [block_entries,he]
  exact ⟨_,h₁.trans h₂⟩

variable [ConnectedSpace Y]

theorem make_piece (x : X) (c : ZChain X n)
    (hA : A.carrier = R.carrier ∪ (connectedComponent x)ᶜ)
    (hB : B.carrier = S.carrier ∪ (connectedComponent x)ᶜ)
    {L K W : Chains (Pi1 X x)} (T : Model A x L) (T' : Model B x K)
    (v : ZChain (IdSpace x) n) (hv : BoundaryOver A B v)
    (hc : supported (connectedComponent x)ᶜ (c - pushL (SmoothCapTorsion.down x) n v))
    (E : Dual n L W) (hs : Simple E (modelTable T T' v)) :
    Nonempty (Piece (X := X) (Y := Y) m d x c) := by
  obtain ⟨φ,F,hF⟩ := KernelInducedRead.comparison f b x
  obtain ⟨i,σ,hi,wi,di,ti⟩ := hF hA T m
  obtain ⟨j,τ,hj,wj,dj,tj⟩ := hF hB T' d
  obtain ⟨p,⟨ap⟩,hp⟩ := make_aligned (X := X) (Y := Y) (F := F) m hA T i σ hi wi di ti
  obtain ⟨r,⟨ar⟩,hr⟩ := make_aligned (X := X) (Y := Y) (F := F) d hB T' j τ hj wj dj tj
  obtain ⟨h,hh⟩ := component_change (X := X) (Y := Y) m d F hA T T' p r hp hr v hv
  have ha : Simple (Extend.dual φ E) (entries v (extended φ T) (extended φ T')) :=
    Simple.extend (E := E) (u := fun k s => T.read k (Finsupp.single s 1))
      (v := fun k s => T'.read k (Finsupp.single s 1)) (w := v) hs φ
  refine ⟨⟨_,_,_,Extend.dual φ E,p,r,ap,ar,_,ha,push F.map n v,?_,?_,h,hh⟩⟩
  · exact (congrArg (fun z : ZChain X n => supported (connectedComponent x)ᶜ (c - z))
      (push_over (X := X) (Y := Y) F v)).mpr hc
  · exact (congrArg (fun z : ZChain X n => supported (connectedComponent x) z)
      (push_over (X := X) (Y := Y) F v)).mpr (project_support x v)

theorem get_piece (A : Subcomplex X)
    (y : PDSpec.cycles (X := X) A.carrier n)
    (h : simplePair A n (PDSpec.cls y))
    (hr : (R.carrier = ∅ ∧ S = A) ∨ (R = A ∧ S.carrier = ∅)) (x : X) :
    Nonempty (Piece (X := X) (Y := Y) m d x y.val) := by
  obtain ⟨v,hv⟩ := SmoothCapTorsion.lift_chain x y.val
  rcases hr with ⟨hR,hS⟩|⟨hR,hS⟩
  · obtain ⟨J,T,hJ,hT,hb,L,K,W,U,U',E,hs⟩ := component_simple A y x false (h.2.2 x) v hv
    have he : T.carrier = R.carrier ∪ (connectedComponent x)ᶜ := by
      rw [hT,hR,Set.empty_union]
    rw [← hS] at hJ
    exact make_piece (X := X) (Y := Y) m d x y.val he hJ U U' v hb hv E hs
  · obtain ⟨J,T,hJ,hT,hb,L,K,W,U,U',E,hs⟩ := component_simple A y x true (h.2.1 x) v hv
    have he : T.carrier = S.carrier ∪ (connectedComponent x)ᶜ := by
      rw [hT,hS,Set.empty_union]
    rw [← hR] at hJ
    exact make_piece (X := X) (Y := Y) m d x y.val hJ he U U' v hb hv E hs

lemma replace_lift (v w : ZChain (DeckSpec.Space f b) n)
    (h : push (down (X := X) (Y := Y) f b) n v = push (down (X := X) (Y := Y) f b) n w) :
    entries v (read (X := X) (Y := Y) m) (read (X := X) (Y := Y) d) =
      entries w (read (X := X) (Y := Y) m) (read (X := X) (Y := Y) d) := by
  funext i j e k l
  let u := component (read (X := X) (Y := Y) m i) k
  let t := component (read (X := X) (Y := Y) d j) l
  let a : ZChain (DeckSpec.Space f b) n →ₗ[ℤ] RingOf (Pi1 Y b) :=
    Finsupp.llift _ ℤ ℤ _ fun s => bar (u (front e s)) * t (back e s)
  change a v = a w
  rw [← sub_eq_zero,← map_sub]
  refine descend (X := X) (Y := Y) (R := R.carrier)
    (read_good (X := X) (Y := Y) m i k) (read_good (X := X) (Y := Y) d j l)
    (.inl Set.Subset.rfl) e (v-w) ?_
  rw [map_sub,h,sub_self,map_zero]

/-- Sum the simple local maps using the cell partitions. The two face
homotopies give a change of the sum even if the inverse comparisons
do not preserve cells component by component. -/
theorem assemble {I : Type} [Fintype I] (x : I → X)
    (hx : ∀ y : X, ∃! i, y ∈ connectedComponent (x i))
    (c : ZChain X n) (z : ∀ i, Piece (X := X) (Y := Y) m d (x i) c)
    {V : Chains (Pi1 Y b)} (E : Dual n M V) (v : ZChain (DeckSpec.Space f b) n)
    (hv : push (down (X := X) (Y := Y) f b) n v = c) :
    Simple E (entries v (read (X := X) (Y := Y) m) (read (X := X) (Y := Y) d)) := by
  have hp := partition (X := X) (Y := Y) x hx (L := fun i => (z i).L) m
    (fun i => (z i).p) (fun i => (z i).left)
  have hr := partition (X := X) (Y := Y) x hx (L := fun i => (z i).K) d
    (fun i => (z i).r) (fun i => (z i).right)
  have hs := simple_blocks (W := fun i => (z i).W) (fun i => (z i).p) (fun i => (z i).r)
    hp hr (fun i => (z i).E) E (fun i => (z i).table) (fun i => (z i).simple)
  have hc := total_change (fun i => (z i).change)
  have ht := hs.change _ hc
  rw [total_entries] at ht
  have he : push (down (X := X) (Y := Y) f b) n (∑ i, (z i).v) = c := by
    rw [map_sum]
    exact sum_projections x hx c _ (fun i => (z i).complement) (fun i => (z i).support)
  rw [replace_lift (X := X) (Y := Y) m d v _ (hv.trans he.symm)]
  exact ht

end

theorem cover_simple : CoverSimple := by
  intro X Y _ _ _ A n z f b h R S hr ω a a' _ P Q M N V m d E v y hy hv
  subst z
  obtain ⟨I,inst,x,hx⟩ := representatives (X := X) h.1.1
  exact assemble (X := X) (Y := Y) m d x hx y.val
    (fun i => (get_piece (X := X) (Y := Y) m d A y h hr (x i)).some) E v hv

end IndexGeometry.TOP08.KernelDuality.Faces

namespace IndexGeometry.TOP08.KernelDuality

theorem geometric : KernelDualitySpec.Geometric :=
  Faces.geometricOfCoverSimple Faces.cover_simple

end IndexGeometry.TOP08.KernelDuality
