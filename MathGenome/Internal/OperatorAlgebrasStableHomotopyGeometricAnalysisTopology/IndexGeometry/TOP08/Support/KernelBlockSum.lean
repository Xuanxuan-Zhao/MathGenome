import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelBlockSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.KernelBlockSum
open SimpleMaps DeckSpec SmoothPDSpec
open scoped MonoidAlgebra
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] {A B C D V N : Chains G}
open private joinRows joinBasis from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

def join (A B : Chains G) (i : ℤ) :=
  joinRows (G := G) (finSumFinEquiv : Fin (A.r i) ⊕ Fin (B.r i) ≃ _)

abbrev pair (A B : Chains G) : Chains G where
  r i := A.r i + B.r i
  bounded := by
    obtain ⟨l,h,a⟩ := A.bounded
    obtain ⟨s,t,b⟩ := B.bounded
    refine ⟨min l s,max h t,fun i hi => ?_⟩
    rw [a _ (by omega),b _ (by omega)]
  d i := (join A B i).toLinearMap ∘ₗ (A.d i).prodMap (B.d i) ∘ₗ
    (join A B (i+1)).symm.toLinearMap
  dd := by
    intro i x
    simp [A.dd,B.dd]

lemma bd (i : ℤ) x y : (pair A B).d i (join A B (i+1) (x,y)) =
    join A B i (A.d i x,B.d i y) := by simp [pair]

def diag (f : Map A C) (g : Map B D) : Map (pair A B) (pair C D) where
  app i := (join C D i).toLinearMap ∘ₗ (f.app i).prodMap (g.app i) ∘ₗ
    (join A B i).symm.toLinearMap
  comm := by
    intro i x
    obtain ⟨⟨u,v⟩,rfl⟩ := (join A B (i+1)).surjective x
    simp [f.comm,g.comm]

lemma diag_apply (f : Map A C) (g : Map B D) (i : ℤ) x y :
    (diag f g).app i (join A B i (x,y)) =
      join C D i (f.app i x,g.app i y) := by simp [diag]

open BasedComplex SimpleMaps.Double
open private sumExists SumData addition stdStack inclusion sectionMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

theorem diag_simple {f : Map A C} {g : Map B D} (hf : torsion f 0) (hg : torsion g 0) :
    torsion (diag f g) 0 := by
  obtain ⟨X,a,L,P,ha⟩ := hf
  obtain ⟨Y,b,R,W,hb⟩ := hg
  obtain ⟨T,⟨⟨se,st,sbd⟩⟩⟩ := sumExists X Y
  obtain ⟨M⟩ := hasSplit T
  obtain ⟨Q⟩ := hasPresentation M
  have val := addition se (by intro i x; rw [sbd,map_zero])
    (by intro i x y; rw [sbd,LinearEquiv.symm_apply_apply])
    (stdStack _ _ st) L M R P Q W
  rw [ha,hb,zero_add] at val
  let e := fun i => (((join C D (i+1)).symm.prodCongr (join A B i).symm).trans
    (LinearEquiv.prodProdProdComm _ _ _ _ _)).trans
    (((a.e i).prodCongr (b.e i)).trans (se (i+1)))
  have eq (i : ℤ) u v x y : e i (join C D (i+1) (u,v),join A B i (x,y)) =
      se (i+1) (a.e i (u,x), b.e i (v,y)) := by simp [e]
  refine ⟨T,⟨e,?_,?_⟩,M,Q,val⟩
  · intro i
    obtain ⟨p,pu,px⟩ := a.basis i
    obtain ⟨q,qv,qy⟩ := b.basis i
    obtain ⟨w,wl,wr⟩ := st (i+1)
    let t := (finSumFinEquiv : Fin (C.r (i+1)) ⊕ Fin (D.r (i+1)) ≃ _)
    let s := (finSumFinEquiv : Fin (A.r i) ⊕ Fin (B.r i) ≃ _)
    let σ := (Equiv.sumCongr t.symm s.symm).trans
      ((Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.sumCongr p q).trans w))
    have az : a.e i (0,0) = 0 := map_zero _
    have bz : b.e i (0,0) = 0 := map_zero _
    have sz : join A B i (0,0) = 0 := map_zero _
    have tz : join C D (i+1) (0,0) = 0 := map_zero _
    obtain ⟨tu,tv⟩ := joinBasis (G := G) t
    obtain ⟨sx,sy⟩ := joinBasis (G := G) s
    refine ⟨σ,?_,?_⟩
    · intro j
      obtain ⟨j,rfl⟩ := t.surjective j
      rw [← sz]
      cases j with
      | inl j => erw [← tu,eq,pu,bz,wl]; simp [σ]
      | inr j => erw [← tv,eq,qv,az,wr]; simp [σ]
    · intro j
      obtain ⟨j,rfl⟩ := s.surjective j
      rw [← tz]
      cases j with
      | inl j => erw [← sx,eq,px,bz,wl]; simp [σ]
      | inr j => erw [← sy,eq,qy,az,wr]; simp [σ]
  · intro i u x
    obtain ⟨⟨u,v⟩,rfl⟩ := (join C D (i+1+1)).surjective u
    obtain ⟨⟨x,y⟩,rfl⟩ := (join A B (i+1)).surjective x
    rw [eq,sbd,a.boundary,b.boundary,bd,bd,diag_apply,← map_add,← map_neg (join A B i)]
    exact (eq _ _ _ _ _).symm

def into (q : Map V A) (r : Map V B) : Map V (pair A B) where
  app i := (join A B i).toLinearMap ∘ₗ (q.app i).prod (r.app i)
  comm := by intro i x; simp [q.comm,r.comm]

def out (q : Map A N) (r : Map B N) : Map (pair A B) N where
  app i := (q.app i).coprod (r.app i) ∘ₗ (join A B i).symm.toLinearMap
  comm := by
    intro i x
    obtain ⟨⟨u,v⟩,rfl⟩ := (join A B (i+1)).surjective x
    simp [q.comm,r.comm]

lemma out_apply (q : Map A N) (r : Map B N) i x y :
    (out q r).app i (join A B i (x,y)) = q.app i x + r.app i y := by simp [out]

def splitOpt {I : Type} (P : Option I → Type) :
    (Σ i, P i) ≃ P none ⊕ (Σ i, P (some i)) where
  toFun
    | ⟨none,a⟩ => .inl a
    | ⟨some i,a⟩ => .inr ⟨i,a⟩
  invFun
    | .inl a => ⟨none,a⟩
    | .inr ⟨i,a⟩ => ⟨some i,a⟩
  left_inv := by rintro ⟨_|i,a⟩ <;> rfl
  right_inv := by rintro (a|⟨i,a⟩) <;> rfl

abbrev Ix {I : Type} (U : I → Chains G) (A : Chains G) :=
  ∀ t, (Σ i, Fin ((U i).r t)) ≃ Fin (A.r t)

def extendIx {I : Type} (U : Option I → Chains G) (a : Ix (fun i => U (some i)) A) :
    Ix U (pair (U none) A) := fun t =>
  (splitOpt (fun i => Fin ((U i).r t))).trans
    ((Equiv.sumCongr (Equiv.refl _) (a t)).trans finSumFinEquiv)

def vacant (G : Type) [Group G] : Chains G :=
  ⟨fun _ => 0, ⟨0,0,fun _ _ => rfl⟩, fun _ => 0, by simp⟩

def Assembly (G : Type) [Group G] (I : Type) : Prop :=
  ∀ {V N : Chains G} {U D : I → Chains G}
    (q : ∀ i, Map V (U i)) (r : ∀ i, Map (D i) N)
    (h : ∀ i, Map (U i) (D i)), (∀ i, torsion (h i) 0) →
    ∃ (A B : Chains G) (a : Ix U A) (b : Ix D B)
      (l : Map V A) (m : Map A B) (u : Map B N), torsion m 0 ∧
      (∀ t i j x, l.app t x (a t ⟨i,j⟩) = (q i).app t x j) ∧
      (∀ t i j, u.app t (Pi.single (b t ⟨i,j⟩) 1) = (r i).app t (Pi.single j 1)) ∧
      (∀ t i j, u.app t (m.app t (Pi.single (a t ⟨i,j⟩) 1)) =
        (r i).app t ((h i).app t (Pi.single j 1)))

lemma back {I J : Type} {P : J → Type} (e : I ≃ J) (z : I) (j : P (e z)) :
    (Equiv.sigmaCongrLeft (β := P) e).symm ⟨e z,j⟩ = ⟨z,j⟩ :=
  (Equiv.sigmaCongrLeft e).symm_apply_apply ⟨z,j⟩

lemma assemble (I : Type) [Finite I] : Assembly G I := by
  refine Finite.induction_empty_option (P := Assembly G) ?_ ?_ ?_ I
  · intro J K e ih V N U D q r h hh
    obtain ⟨A,B,a,b,l,m,u,hm,hl,hu,hmu⟩ := ih
      (U := fun j => U (e j)) (D := fun j => D (e j))
      (fun j => q (e j)) (fun j => r (e j)) (fun j => h (e j)) (fun j => hh (e j))
    refine ⟨A,B,fun t => (Equiv.sigmaCongrLeft e).symm.trans (a t),
      fun t => (Equiv.sigmaCongrLeft e).symm.trans (b t),l,m,u,hm,?_,?_,?_⟩
    all_goals
      intro t i j
      obtain ⟨z,rfl⟩ := e.surjective i
      simp only [Equiv.trans_apply, back]
    · exact hl t z j
    · exact hu t z j
    · exact hmu t z j
  · intro V N U D q r h hh
    refine ⟨vacant G,vacant G,fun _ => Equiv.equivOfIsEmpty _ (Fin 0),
      fun _ => Equiv.equivOfIsEmpty _ (Fin 0),⟨fun _ => 0,by simp⟩,identity _,
      ⟨fun _ => 0,by simp⟩,?_,(fun _ i => nomatch i),(fun _ i => nomatch i),(fun _ i => nomatch i)⟩
    exact Transport.monoTorsion _ (fun _ => Equiv.refl _) (fun _ j => Fin.elim0 j)
      (fun _ j => Fin.elim0 j)
  · intro J _ ih V N U D q r h hh
    obtain ⟨A,B,a,b,l,m,u,hm,hl,hu,hmu⟩ := ih
      (U := fun j => U (some j)) (D := fun j => D (some j))
      (fun j => q (some j)) (fun j => r (some j)) (fun j => h (some j)) (fun j => hh (some j))
    refine ⟨_,_,extendIx U a,extendIx D b,into (q none) l,diag (h none) m,
      out (r none) u,diag_simple (hh none) hm,?_,?_,?_⟩
    · intro t i j x
      cases i <;> simp [into,join,joinRows,extendIx,splitOpt,hl]
    · intro t i j
      obtain ⟨s,d⟩ := joinBasis (G := G)
        (finSumFinEquiv : Fin ((D none).r t) ⊕ Fin (B.r t) ≃ _)
      cases i with
      | none =>
        erw [← s,out_apply,map_zero,add_zero]; rfl
      | some i =>
        erw [← d,out_apply,map_zero,zero_add,hu]
    · intro t i j
      obtain ⟨s,d⟩ := joinBasis (G := G)
        (finSumFinEquiv : Fin ((U none).r t) ⊕ Fin (A.r t) ≃ _)
      cases i with
      | none =>
        erw [← s,diag_apply,out_apply,map_zero,map_zero,add_zero]; rfl
      | some i =>
        erw [← d,diag_apply,out_apply,map_zero,map_zero,zero_add,hmu]

lemma row {n m : ℕ} (f : (Fin n → ℤ[G]) →ₗ[ℤ[G]] (Fin m → ℤ[G])) x j :
    f x j = ∑ a, x a * f (Pi.single a 1) j := by
  have h : x = ∑ i, x i • (Pi.single i 1 : Fin n → ℤ[G]) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [h]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

variable {n : ℕ}
lemma pull (E : Dual n A B) (F : Dual n C V) (p : Map A C) :
    ∃ q : Map V B, ∀ (s t : ℤ) (e : s+t=n) j a,
      q.app t (Pi.single (F.index s t e j) 1) (E.index s t e a) =
        bar (p.app s (Pi.single a 1) j) := by
  let s := fun t : ℤ => (n : ℤ)-t
  have es (t) : s t + t = n := by dsimp [s]; omega
  let T := fun t => Matrix.of (fun j a =>
    bar (p.app (s t) (Pi.single ((E.index _ t (es t)).symm a) 1)
      ((F.index _ t (es t)).symm j)))
  let q := fun t => (T t).toLinearMapRight'
  have ent (u t : ℤ) (e : u+t=n) j a :
      q t (Pi.single (F.index u t e j) 1) (E.index u t e a) =
        bar (p.app u (Pi.single a 1) j) := by
    have : u = s t := by dsimp [s]; omega
    subst u
    change LinearMap.toMatrixRight' ((T t).toLinearMapRight') _ _ = _
    rw [show LinearMap.toMatrixRight' ((T t).toLinearMapRight') = T t from
      LinearEquiv.apply_symm_apply _ _]
    simp [T]
  refine ⟨⟨q,?_⟩,ent⟩
  intro t x
  suffices (B.d t).comp (q (t+1)) = (q t).comp (V.d t) from DFunLike.congr_fun this x
  apply (Pi.basisFun ℤ[G] _).ext
  intro j
  rw [Pi.basisFun_apply]
  funext k
  let u := s (t+1)
  have e : u+(t+1)=n := es _
  have e' : (u+1)+t=n := by omega
  obtain ⟨j,rfl⟩ := (F.index u (t+1) e).surjective j
  obtain ⟨k,rfl⟩ := (E.index (u+1) t e').surjective k
  have hc := congrFun (p.comm u (Pi.single k 1)) j
  rw [row (C.d u),row (p.app u)] at hc
  have h := congrArg (fun z => ((-1 : ℤ)^((u+1)%2).toNat) • bar z) hc.symm
  simp only [map_sum,Finset.smul_sum,DeckChains.bar_mul] at h
  rw [LinearMap.comp_apply,LinearMap.comp_apply,row (B.d t),row (q t),
    ← Equiv.sum_comp (E.index u (t+1) e),← Equiv.sum_comp (F.index (u+1) t e')]
  simp only [ent u (t+1) e,ent (u+1) t e',E.diff u t e,F.diff u t e,
    smul_mul_assoc,mul_smul_comm]
  exact h

lemma mono {f : Map A B} (h : ∀ t, ∃ (e : Fin (A.r t) ≃ Fin (B.r t))
    (w : Fin (A.r t) → Transport.Weight G), ∀ j, f.app t (Pi.single j 1) =
      Transport.unit (w j) • Pi.single (e j) 1) : torsion f 0 := by
  choose e w hw using h
  exact Transport.monoTorsion f e w hw

lemma simpleComp {f : Map A B} {g : Map B C} (hf : torsion f 0) (hg : torsion g 0) :
    torsion (comp g f) 0 := by
  simpa using chainCompositionProof f g _ _ hf hg

theorem simpleSum : SimpleSum := by
  intro G I _ _ n C D U M N V p r P R E F h hh
  choose q hq using fun i => pull (E i) F (p i)
  obtain ⟨A,B,a,b,l,m,u,hm,hl,hu,hmu⟩ := assemble I q r h hh
  have right : torsion u 0 := by
    apply mono
    intro t
    refine ⟨(b t).symm.trans (R.idx t),fun j =>
      R.w t ((b t).symm j).1 ((b t).symm j).2,?_⟩
    intro j
    obtain ⟨⟨i,k⟩,rfl⟩ := (b t).surjective j
    simp only [hu,R.basis,Equiv.trans_apply,Equiv.symm_apply_apply]
    erw [(b t).symm_apply_apply]
  have left : torsion l 0 := by
    apply mono
    intro t
    let s : ℤ := n-t
    have e : s+t=n := by dsimp [s]; omega
    let X := (P.idx s).trans (F.index s t e)
    let Y := (Equiv.sigmaCongrRight fun i => (E i).index s t e).trans (a t)
    let w := fun z : Σ i, Fin ((C i).r s) => P.w s z.1 z.2
    refine ⟨X.symm.trans Y,fun j => ((w (X.symm j)).1,(w (X.symm j)).2⁻¹),?_⟩
    intro j
    obtain ⟨z,rfl⟩ := X.surjective j
    simp only [Equiv.trans_apply X.symm Y, X.symm_apply_apply]
    funext k
    obtain ⟨⟨i,c⟩,rfl⟩ := Y.surjective k
    change l.app t (Pi.single (F.index s t e (P.idx s z)) 1)
      (a t ⟨i,(E i).index s t e c⟩) = _
    rw [hl,hq i s t e,P.basis]
    classical
    by_cases hz : z = ⟨i,c⟩
    · subst z
      simp [Transport.unit,w]
    · simp [hz, Ne.symm hz]
  refine ⟨comp (comp u m) l,simpleComp left (simpleComp hm right),?_⟩
  intro s t e j k
  rw [show (comp (comp u m) l).app t _ _ =
    (comp u m).app t (l.app t (Pi.single (F.index s t e j) 1)) k from rfl,
    row ((comp u m).app t),← Equiv.sum_comp (a t),Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp ((E i).index s t e)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hl,hq i s t e]
  simp only [comp,LinearMap.comp_apply,hmu]
  rw [row ((r i).app t),Finset.mul_sum]
  simp only [mul_assoc]

end IndexGeometry.TOP08.KernelBlockSum
