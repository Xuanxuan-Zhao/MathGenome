import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeTargetModels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeTargetLifts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeTargetAlgebra
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.TubeTarget.Models
open SimpleMaps KernelSpec
open scoped MonoidAlgebra
open private joinRows joinBasis from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
open private idZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Edges
variable (G : Type) [Group G] (m : ℕ)
def rank (j : ℤ) := if j = 0 ∨ j = 1 then m else 0
def d (j : ℤ) : (Fin (rank m (j+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (rank m j) → ℤ[G]) :=
  if h : j = 0 then by subst j; exact LinearMap.id else 0

lemma d_zero : d G m 0 = LinearMap.id := by simp [d]

lemma exactAt (j : ℤ) : LinearMap.ker (d G m j) = LinearMap.range (d G m (j+1)) := by
  by_cases h : j = 0
  · subst j
    rw [d_zero]
    simp [d]
  by_cases k : j+1 = 0
  · have : j = -1 := by omega
    subst j
    change LinearMap.ker (d G m (-1)) = LinearMap.range (d G m 0)
    rw [d_zero]
    simp [d]
  have hr : rank m (j+1) = 0 := ite_eq_right (by omega)
  have : IsEmpty (Fin (rank m (j+1))) := hr.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
  exact Subsingleton.elim _ _

variable (ε : ℤ)
/-- Free endpoints in degree zero, forward prisms in degree one. -/
def extra : Chains G where
  r := rank m
  bounded := ⟨0,1,fun i h => ite_eq_right (by omega)⟩
  d i := ε • d G m i
  dd i x := by
    change ε • d G m i (ε • d G m (i+1) x) = 0
    rw [map_zsmul]
    suffices d G m i (d G m (i+1) x) = 0 by rw [this,smul_zero,smul_zero]
    exact LinearMap.mem_ker.mp (by rw [exactAt]; exact ⟨x,rfl⟩)

def single : Chains G where
  r i := if i = 1 then m else 0
  bounded := ⟨1,1,fun i h => ite_eq_right (by omega)⟩
  d _ := 0
  dd _ _ := rfl

def labels (i : ℤ) :
    Fin ((single G m).r (i+1)) ⊕ Fin ((single G m).r i) ≃ Fin ((extra G m ε).r i) :=
  finSumFinEquiv.trans (finCongr (by
    simp only [extra,rank,single]
    split_ifs <;> omega))

lemma labels_zero (a : Fin m) : labels G m ε 0 (.inl a) = a := by
  apply Fin.ext
  rfl

lemma labels_one (a : Fin m) : labels G m ε 1 (.inr a) = a := by
  apply Fin.ext
  change 0 + a.val = a.val
  simp

lemma trivialV {C : Chains G} {i : ℤ} (h : C.r i = 0) (x y : C.V i) : x = y := by
  funext j
  have := j.isLt
  omega


def signed : Map (single G m) (single G m) where
  app _ := (-ε) • LinearMap.id
  comm _ _ := by simp [single]

lemma signed_zero (h : ε = 1 ∨ ε = -1) : torsion (signed G m ε) 0 := by
  rcases h with rfl|rfl
  · apply Transport.monoTorsion _ (fun _ => Equiv.refl _) (fun _ _ => (-1,1))
    intros
    simp [signed,Transport.unit,MonoidAlgebra.single_neg,← MonoidAlgebra.one_def]
  · convert idZero (single G m) using 2
    simp [signed,identity]

def fiber : Fiber (signed G m ε) (extra G m ε) where
  e i := joinRows (labels G m ε i)
  basis i := ⟨_,joinBasis _⟩
  bd i y x := by
    by_cases hi : i = 0
    · subst i
      have hy : y = 0 := trivialV G (C := single G m) (i := 2) rfl _ _
      subst y
      have h₀ (x : Fin m → ℤ[G]) : joinRows (G := G) (labels G m ε 0) (x,0) = x := by
        funext j
        have h : (labels G m ε 0).symm j = .inl j :=
          (labels G m ε 0).symm_apply_eq.mpr (labels_zero G m ε j).symm
        change Sum.elim x (0 : Fin ((single G m).r 0) → ℤ[G]) ((labels G m ε 0).symm j) = _
        rw [h]; rfl
      have h₁ (x : Fin m → ℤ[G]) : joinRows (G := G) (labels G m ε 1) (0,x) = x := by
        funext j
        have h : (labels G m ε 1).symm j = .inr j :=
          (labels G m ε 1).symm_apply_eq.mpr (labels_one G m ε j).symm
        change Sum.elim (0 : Fin ((single G m).r 2) → ℤ[G]) x ((labels G m ε 1).symm j) = _
        rw [h]; rfl
      rw [map_zero,zero_add ((signed G m ε).app (0+1) x)]
      change ε • (d G m 0 (joinRows (G := G) (labels G m ε 1) (0,x))) =
        joinRows (G := G) (labels G m ε 0) (-((-ε) • x),0)
      rw [h₀,h₁,d_zero,neg_smul]
      simp; rfl
    by_cases h : i = 1
    · subst i
      have hy : y = 0 := trivialV G (C := single G m) (i := 3) rfl _ _
      have hx : x = 0 := trivialV G (C := single G m) (i := 2) rfl _ _
      subst x y
      simp only [map_zero,add_zero,neg_zero]
      erw [map_zero,map_zero,map_zero]
    exact trivialV G (C := extra G m ε) (i := i) (ite_eq_right (by omega)) _ _

def nil : Chains G := ⟨fun _ => 0,⟨0,0,fun _ _ => rfl⟩,fun _ => 0,fun _ _ => rfl⟩

def rightEmpty (C : Chains G) : Seq C C (nil G) where
  e i := joinRows (Equiv.sumEmpty (Fin (C.r i)) (Fin 0))
  basis _i := ⟨_,joinBasis _⟩
  inc _ _ := rfl
  proj i _ _ := trivialV G (C := nil G) (i := i) rfl _ _


lemma insertZero (h : ε = 1 ∨ ε = -1) :
    ∃ g : Map (nil G) (extra G m ε), torsion g 0 := by
  let t := rightEmpty G (extra G m ε)
  have ht := Kernel.deletionProof _ (signed_zero G m ε h) (fiber G m ε) t
  obtain ⟨g,hg,hg'⟩ := (torsionExistsIff _).mp ⟨_,ht⟩
  exact ⟨g,chainInverseProof _ _ hg hg' ht⟩
end Edges

section Algebra
variable {G : Type} [Group G] {C D : Chains G} {m : ℕ}
lemma byBasis {n : ℕ} {V : Type} [AddCommGroup V] [Module ℤ[G] V]
    (a b : (Fin n → ℤ[G]) →ₗ[ℤ[G]] V)
    (h : ∀ j, a (Pi.single j 1) = b (Pi.single j 1)) :
    ∀ x, a x = b x := by
  have e : a = b := by
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    rw [Pi.basisFun_apply]
    exact h j
  rw [e]; exact fun _ => rfl
theorem simpleInclusion (ext : TubeSpec.extensionTorsion)
    (i : Map D C) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (σ : ∀ j, (Fin (D.r j) ⊕ Fin (Edges.rank m j)) ≃ Fin (C.r j))
    (hi : ∀ j a, i.app j (Pi.single a 1) = Pi.single (σ j (.inl a)) 1)
    (hd : ∀ a : Fin m, ∃ x, C.d 0 (Pi.single (σ 1 (.inr a)) 1) =
        i.app 0 x + ε • Pi.single (σ 0 (.inr a)) 1) : torsion i 0 := by
  let e := fun j => joinRows (G := G) (σ j)
  have he (j) (x : D.V j) : e j (x,0) = i.app j x := by
    apply byBasis ((e j).toLinearMap ∘ₗ LinearMap.inl _ _ _) (i.app j) _ x
    intro a
    exact ((joinBasis (G := G) (σ j)).1 a).trans (hi j a).symm
  have inc (j) (x : D.V (j+1)) :
      C.d j (e (j+1) (x,0)) = e j (D.d j x,0) := by rw [he,i.comm,he]
  let q := fun j => LinearMap.snd _ _ _ ∘ₗ (e j).symm.toLinearMap
  have pr (j) (x : D.V j) (y : (Edges.extra G m ε).V j) : q j (e j (x,y)) = y := by
    simp [q]
  have p (j) (y : (Edges.extra G m ε).V (j+1)) :
      q j (C.d j (e (j+1) (0,y))) = (Edges.extra G m ε).d j y := by
    by_cases hj : j = 0
    · subst j
      apply byBasis (q 0 ∘ₗ C.d 0 ∘ₗ (e 1).toLinearMap ∘ₗ LinearMap.inr _ _ _)
        ((Edges.extra G m ε).d 0) _ y
      intro a
      obtain ⟨x,hx⟩ := hd a
      change q 0 (C.d 0 (e 1 (0,Pi.single a 1))) = ε • (Edges.d G m 0 (Pi.single a 1))
      rw [show e 1 (0,Pi.single a 1) = _ from (joinBasis (G := G) (σ 1)).2 a,
        hx,← he,← (joinBasis (G := G) (σ 0)).2 a, map_add,map_zsmul,pr,pr,Edges.d_zero,zero_add]
      rfl
    by_cases h : j = 1
    · subst j
      rw [Edges.trivialV G (C := Edges.extra G m ε) (i := 2) rfl y 0]
      rw [map_zero]; erw [map_zero,map_zero,map_zero]
    exact Edges.trivialV G (C := Edges.extra G m ε) (i := j) (ite_eq_right (by omega)) _ _
  let s : Seq D C (Edges.extra G m ε) := {
    e := e
    basis := fun j => ⟨σ j,joinBasis _⟩
    inc := inc
    proj := by
      intro j x y
      change q j (C.d j (e (j+1) (x,y))) = _
      rw [show (x,y) = (x,0) + (0,y) by simp,map_add,map_add,map_add,inc,pr,p,zero_add] }
  obtain ⟨g,hg⟩ := Edges.insertZero G m ε hε
  have H := ext (Edges.rightEmpty G D) s (identity D) i g
    (fun j x => (he j x).symm) (by
      intro j x y
      have hy := Edges.trivialV G (C := Edges.nil G) (i := j) rfl y 0
      subst y
      change q j (i.app j x) = g.app j 0
      rw [← he,pr,map_zero]) _ _ (idZero D) hg
  rwa [zero_add] at H
end Algebra

open JointTopology.Homotopy P202.Cellular P202Specs.Topology DeckSpec SmoothPDSpec
open KTheoryFoundations.EquivariantPrismChainsSpec DualCells
open scoped Classical
section Comparison
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ}

lemma pushOne (f : C(X,Y)) (s : S X n) :
    push f n (Finsupp.single s 1) = Finsupp.single (Cap.post f s) 1 :=
  Finsupp.mapDomain_single

lemma naturalD (f : C(X,Y)) (n : ℕ) (z : ZChain X (n+1)) :
    P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of Y) n (push f _ z) =
      push f n (P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of X) n z) :=
  CategoryTheory.ConcreteCategory.congr_hom
    ((P202Specs.SingularChains.chainMap ℤ ℤ (TopCat.ofHom f)).comm (n+1) n) z

variable [CWStructure X] [CWStructure Y]
  {i : C(X,Y)} {r : C(Y,X)} {c : Y} {A : Subcomplex X} {T : Subcomplex Y}
  {C : Chains (Pi1 X (r c))} {D : Chains (Pi1 Y c)}
  (l : Lifts.Data i r c) (P : Model A (r c) C) (Q : Model T c D)
  (a : Map (Scalars.chains l.φ C) D) (δ : ℤ)

abbrev sendZ {V W : Type} [TopologicalSpace V] [TopologicalSpace W] (f : C(V,W)) (k : ℕ) :
    ZChain V k →ₗ[ℤ] ZChain W k := push f k

def corrected (k : ℕ) : ZChain (IdSpace c) k →ₗ[ℤ] D.V k :=
  let R := (Scalars.row l.φ (C.r k)).toAddMonoidHom.toIntLinearMap
  (a.app k).restrictScalars ℤ ∘ₗ R ∘ₗ P.read k ∘ₗ sendZ l.s k +
    δ • (Q.read k - Q.read k ∘ₗ sendZ l.j k ∘ₗ sendZ l.s k)

lemma corrected_eq (k : ℕ) (z : ZChain (IdSpace c) k) :
    corrected l P Q a δ k z =
    a.app k (Scalars.row l.φ _ (P.read k (push l.s k z))) +
      δ • (Q.read k z - Q.read k (push l.j k (push l.s k z))) := rfl

lemma corrected_comm (k : ℕ) (z : ZChain (IdSpace c) (k+1)) :
    D.d k (corrected l P Q a δ (k+1) z) =
    corrected l P Q a δ k (P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of (IdSpace c)) k z) := by
  rw [corrected_eq,corrected_eq,map_add,map_zsmul,map_sub,Q.comm,Q.comm,
    naturalD,naturalD]
  change D.d k (a.app ((k : ℤ)+1) _) + _ = _
  rw [a.comm]
  congr 2
  exact (Scalars.apply_row l.φ (C.d k) _).trans (by rw [P.comm,naturalD]; rfl)

lemma corrected_lower
    (hi : ∀ n, Set.MapsTo i (A.carrier ∪ skeletonLT X n) (T.carrier ∪ skeletonLT Y n))
    (hr : ∀ n, Set.MapsTo r (T.carrier ∪ skeletonLT Y n) (A.carrier ∪ skeletonLT X n))
    (k : ℕ) (s : S (IdSpace c) k)
    (hs : inside (projection (.id Y) c ⁻¹' (T.carrier ∪ skeletonLT Y k)) s) :
    corrected l P Q a δ k (Finsupp.single s 1) = 0 := by
  have h : inside (projection (.id X) (r c) ⁻¹' (A.carrier ∪ skeletonLT X k))
      (Cap.post l.s s) := by
    intro u
    change projection (.id X) (r c) (l.s (eval s u)) ∈ A.carrier ∪ skeletonLT X k
    rw [l.proj_s]
    exact hr k (hs u)
  have h' : inside (projection (.id Y) c ⁻¹' (T.carrier ∪ skeletonLT Y k))
      (Cap.post l.j (Cap.post l.s s)) := by
    intro u
    change projection (.id Y) c (l.j (eval (Cap.post l.s s) u)) ∈ T.carrier ∪ skeletonLT Y k
    rw [l.proj_j]
    exact hi k (h u)
  rw [corrected_eq,pushOne,pushOne,P.lower _ _ h,Q.lower _ _ hs,Q.lower _ _ h',
    map_zero,map_zero,sub_zero,smul_zero,add_zero]

lemma corrected_deck (k : ℕ) (g : Pi1 Y c) (s t : S (IdSpace c) k)
    (h : ∀ u, eval t u = move g (eval s u)) :
    corrected l P Q a δ k (Finsupp.single t 1) =
    LocalSpec.unitG c g • corrected l P Q a δ k (Finsupp.single s 1) := by
  have hs : ∀ u, eval (Cap.post l.s t) u = move (l.φ.symm g) (eval (Cap.post l.s s) u) :=
    fun u => (congrArg l.s (h u)).trans (l.s_move _ _)
  have hj : ∀ u, eval (Cap.post l.j (Cap.post l.s t)) u =
      move g (eval (Cap.post l.j (Cap.post l.s s)) u) := by
    intro u
    change l.j (eval (Cap.post l.s t) u) = _
    rw [hs,l.j_move,l.φ.apply_symm_apply]
    rfl
  have hu : Scalars.coeff l.φ (LocalSpec.unitG (r c) (l.φ.symm g)) =
      LocalSpec.unitG c g := by
    simp only [Scalars.coeff,LocalSpec.unitG,MonoidAlgebra.mapDomainRingEquiv_single,
      MulEquiv.apply_symm_apply]
  simp only [corrected_eq,pushOne,P.deck _ _ _ _ hs,Q.deck _ _ _ _ h,
    Q.deck _ _ _ _ hj,Scalars.row_mul,hu,map_smul,smul_add,smul_sub]
  rw [smul_comm δ,smul_comm δ]

lemma corrected_old (k : ℕ) (z : ZChain (IdSpace (r c)) k) :
    corrected l P Q a δ k (push l.j k z) =
      a.app k (Scalars.row l.φ _ (P.read k z)) := by
  have hz : push l.s k (push l.j k z) = z := by
    change Finsupp.mapDomain (fun s => Cap.post l.s s)
      (Finsupp.mapDomain (fun s => Cap.post l.j s) z) = _
    rw [← Finsupp.mapDomain_comp]
    have e : (fun s : S (IdSpace c) k => Cap.post l.s s) ∘
        (fun s => Cap.post l.j s) = id := by
      funext s
      apply (P202Specs.SingularChains.simplexEquiv _ _).injective
      exact ContinuousMap.ext fun u => l.sj (eval s u)
    rw [e,Finsupp.mapDomain_id]
  rw [corrected_eq,hz,sub_self,smul_zero,add_zero]

abbrev diskLift {V : Type} [TopologicalSpace V] [CWStructure V]
    {B : Subcomplex V} {b : V} {K : Chains (Pi1 V b)}
    (R : Model B b K) (k : ℕ) (u : Fin (K.r k)) :=
  letI := R.cw
  (R.lifts k (R.enum.index k u)).val

lemma neg_generator {k : ℕ} {z : ZChain (Disk k) k}
    (h : diskGenerator k z) : diskGenerator k (-z) := by
  obtain ⟨hc,hu⟩ := h
  constructor
  · cases k with
    | zero => trivial
    | succ k =>
      rw [relCycle] at hc ⊢
      intro s hs
      apply hc
      rwa [map_neg,Finsupp.support_neg] at hs
  intro y hy
  obtain ⟨m,hm,H⟩ := hu y hy
  refine ⟨-m,by dsimp only; rwa [neg_smul,smul_neg,neg_neg],?_⟩
  intro t ht
  have ht' := H (-t) (by dsimp only; rw [neg_smul,← smul_neg]; exact ht)
  omega

lemma corrected_new_degree (hδ : δ = 1 ∨ δ = -1)
    (k : ℕ) (v : Fin (D.r k))
    (agree : ∀ z : ZChain (Disk k) k,
      let x := push l.s k (push (diskLift Q k v) k z)
      a.app k (Scalars.row l.φ _ (P.read k x)) = δ • Q.read k (push l.j k x)) :
    ∃ z : ZChain (Disk k) k, diskGenerator k z ∧
      corrected l P Q a δ k (push (diskLift Q k v) k z) = Pi.single v 1 := by
  obtain ⟨z,hz,H⟩ := Q.degree k v
  change Q.read k (push (diskLift Q k v) k z) = _ at H
  have e : corrected l P Q a δ k (push (diskLift Q k v) k z) = δ • Pi.single v 1 := by
    rw [corrected_eq,agree z,H,smul_sub]
    abel
  rcases hδ with rfl|rfl
  · exact ⟨z,hz,by rw [e,one_smul]⟩
  · exact ⟨-z,neg_generator hz,by rw [map_neg,map_neg,e,neg_smul,one_smul,neg_neg]⟩


lemma corrected_old_degree (k : ℕ) (u : Fin (C.r k)) (v : Fin (D.r k))
    (hv : diskLift Q k v = l.j.comp (diskLift P k u))
    (ha : a.app k (Pi.single u 1) = Pi.single v 1) :
    ∃ z : ZChain (Disk k) k, diskGenerator k z ∧
      corrected l P Q a δ k (push (diskLift Q k v) k z) = Pi.single v 1 := by
  obtain ⟨z,hz,H⟩ := P.degree k u
  refine ⟨z,hz,?_⟩
  have E : push (l.j.comp (diskLift P k u)) k z =
      push l.j k (push (diskLift P k u) k z) :=
    (SmoothPD.Skeletal.push_comp _ _ z).symm
  change P.read k (push (diskLift P k u) k z) = _ at H
  rw [hv,E,corrected_old,H,Scalars.row_single]
  exact ha

def oldIndex {m : ℕ}
    (σ : ∀ j, (Fin (C.r j) ⊕ Fin (Edges.rank m j)) ≃ Fin (D.r j))
    (k : ℕ) (v : Fin (D.r k)) : Option (Fin (C.r k)) :=
  ((σ k).symm v).getLeft?

theorem assemble (ext : TubeSpec.extensionTorsion)
    (hi : ∀ n, Set.MapsTo i (A.carrier ∪ skeletonLT X n) (T.carrier ∪ skeletonLT Y n))
    (hr : ∀ n, Set.MapsTo r (T.carrier ∪ skeletonLT Y n) (A.carrier ∪ skeletonLT X n))
    {m : ℕ} (σ : ∀ j, (Fin (C.r j) ⊕ Fin (Edges.rank m j)) ≃ Fin (D.r j))
    (ha : ∀ j u, a.app j (Pi.single u 1) = Pi.single (σ j (.inl u)) 1)
    (htop : ∀ (k : ℕ) u, diskLift Q k (σ k (.inl u)) = l.j.comp (diskLift P k u))
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hd : ∀ u : Fin m, ∃ x, D.d 0 (Pi.single (σ 1 (.inr u)) 1) =
        a.app 0 x + ε • Pi.single (σ 0 (.inr u)) 1)
    (hnew : ∀ (k : ℕ) u, ∃ z : ZChain (Disk k) k, diskGenerator k z ∧
      corrected l P Q a δ k (push (diskLift Q k (σ k (.inr u))) k z) =
        Pi.single (σ k (.inr u)) 1) :
    Nonempty (Cap.Enlargement l.j l.φ P T) := by
  have padEq (k : ℕ) (x : (Scalars.chains l.φ C).V k) (v : Fin (D.r k)) :
      a.app k x v = Cap.pad x (oldIndex (C := C) (D := D) σ k v) := by
    have he : joinRows (G := Pi1 Y c) (σ k) (x,0) = a.app k x := by
      apply byBasis ((joinRows (σ k)).toLinearMap ∘ₗ LinearMap.inl _ _ _) (a.app k) _ x
      intro u
      exact ((joinBasis (G := Pi1 Y c) (σ k)).1 u).trans (ha k u).symm
    rw [← he]
    change Sum.elim x (0 : Fin (Edges.rank m k) → RingOf (Pi1 Y c)) ((σ k).symm v) =
      Cap.pad x ((σ k).symm v).getLeft?
    cases (σ k).symm v <;> rfl
  let R : Model T c D := { Q with
    read := corrected l P Q a δ
    comm := corrected_comm l P Q a δ
    deck := corrected_deck l P Q a δ
    lower := corrected_lower l P Q a δ hi hr
    degree := by
      intro k v
      change ∃ z : ZChain (Disk k) k, diskGenerator k z ∧ corrected l P Q a δ k (push (diskLift Q k v) k z) = Pi.single v 1
      obtain ⟨u,rfl⟩ := (σ k).surjective v
      cases u with
      | inl u => exact corrected_old_degree l P Q a δ k u (σ k (.inl u)) (htop k u) (ha k u)
      | inr u => exact hnew k u }
  refine ⟨⟨D,R,oldIndex (C := C) (D := D) σ,
    ⟨a,simpleInclusion ext a ε hε σ ha hd,padEq⟩,?_⟩⟩
  intro k s v
  change corrected l P Q a δ k (Finsupp.single (Cap.post l.j s) 1) v = _
  rw [← pushOne,corrected_old,padEq]
  cases oldIndex (C := C) (D := D) σ k v with
  | none => exact (map_zero (Scalars.coeff l.φ)).symm
  | some u => rfl
end Comparison
end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open P202.Cellular P202Specs.Topology P202.Topology.MappingCylinder
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] (f : C(X,Y)) (hf : IsCellular f)
include hf
theorem collapseCellular :
    letI := Cells.cwStructure f hf
    IsCellular (retract f) := by
  letI := Cells.cwStructure f hf
  intro n z hz
  obtain ⟨j,hj,hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨c,hc⟩ := mem_iUnion.mp hz
  change CellLabel X Y j at c
  cases c with
  | top a =>
    erw [Cells.openCell_top] at hc
    obtain ⟨w,hw,rfl⟩ := hc
    exact mem_iUnion₂.mpr ⟨_,hj,mem_iUnion.mpr ⟨a,hw⟩⟩
  | bottom a =>
    erw [Cells.openCell_bottom] at hc
    obtain ⟨w,hw,rfl⟩ := hc
    exact hf n (mem_iUnion₂.mpr ⟨_,hj,mem_iUnion.mpr ⟨a,hw⟩⟩)
  | @prism j a =>
    erw [Cells.openCell_prism] at hc
    obtain ⟨w,hw,rfl⟩ := hc
    exact hf n (mem_iUnion₂.mpr ⟨j,by omega,mem_iUnion.mpr ⟨a,hw.1⟩⟩)

lemma cellMembership (A : Subcomplex Y) :
    letI := Cells.cwStructure f hf
    ∀ T : Subcomplex (Space f), T.carrier = top f '' A.carrier →
    ∀ (n : ℕ) (u : Cell (Space f) n),
      u ∈ T.cells n ↔ ∃ a ∈ A.cells n, u = CellLabel.top a := by
  letI := Cells.cwStructure f hf
  intro T h n u
  let z : OpenDisk n := ⟨0,by simp⟩
  rw [DeckChains.cell_mem T u z,h]
  constructor
  · rintro ⟨y,hy,eq⟩
    obtain ⟨j,a,w,hw⟩ := mem_iUnion₂.mp hy
    have E : (⟨j,CellLabel.top a.val⟩ : Σ l, Cell (Space f) l) = ⟨n,u⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
        ⟨w,(congrArg (top f) hw).trans eq⟩ ⟨z,rfl⟩
    have je : j = n := congrArg Sigma.fst E
    subst j
    exact ⟨a.val,a.property,(eq_of_heq (Sigma.mk.inj E).2).symm⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(DeckChains.cell_mem A a z).mp ha,rfl⟩

open DeckSpec in
theorem relativeLabels {m : ℕ} (b : Fin m ≃ Cell X 0)
    (hX : ∀ n, 0 < n → IsEmpty (Cell X n)) (A : Subcomplex Y) :
    letI := Cells.cwStructure f hf
    ∀ T : Subcomplex (Space f), T.carrier = top f '' A.carrier →
    ∃ e : ∀ n : ℕ, (RelCell A n ⊕ Fin (Edges.rank m n)) ≃ RelCell T n,
      (∀ n u, (e n (.inl u)).val = CellLabel.top u.val) ∧
      (∀ u : Fin m, (e 0 (.inr u)).val = CellLabel.bottom (b u)) ∧
      (∀ u : Fin m, (e 1 (.inr u)).val = CellLabel.prism (b u)) := by
  letI := Cells.cwStructure f hf
  intro T ht
  have mem := cellMembership f hf A T ht
  let old (n) (u : RelCell A n) : RelCell T n := ⟨CellLabel.top u.val,by
    rw [mem]
    rintro ⟨a,ha,h⟩
    exact u.property ((CellLabel.top.inj h).symm ▸ ha)⟩
  let new : ∀ n : ℕ, Fin (Edges.rank m n) → RelCell T n := by
    intro n
    match n with
    | 0 => exact fun u => ⟨CellLabel.bottom (b u),by
        rw [mem]; rintro ⟨a,_,h⟩; cases h⟩
    | 1 => exact fun u => ⟨CellLabel.prism (b u),by
        rw [mem]; rintro ⟨a,_,h⟩; cases h⟩
    | j+2 =>
      have h : Edges.rank m (j+2 : ℕ) = 0 := ite_eq_right (by omega)
      exact fun u => False.elim (by have := u.isLt; omega)
  have bij (n) : Function.Bijective (Sum.elim (old n) (new n)) := by
    constructor
    · rintro (u|u) (v|v) h <;> have H := congrArg Subtype.val h
      · exact congrArg Sum.inl (Subtype.ext (CellLabel.top.inj H))
      · match n with
        | 0 | 1 => cases H
        | j+2 =>
          have : Edges.rank m (j+2 : ℕ) = 0 := ite_eq_right (by omega)
          have := v.isLt
          omega
      · match n with
        | 0 | 1 => cases H
        | j+2 =>
          have : Edges.rank m (j+2 : ℕ) = 0 := ite_eq_right (by omega)
          have := u.isLt
          omega
      · match n with
        | 0 => exact congrArg Sum.inr (b.injective (CellLabel.bottom.inj H))
        | 1 => exact congrArg Sum.inr (b.injective (CellLabel.prism.inj H))
        | j+2 =>
          have : Edges.rank m (j+2 : ℕ) = 0 := ite_eq_right (by omega)
          have := u.isLt
          omega
    · rintro ⟨a,ha⟩
      rw [mem] at ha
      change CellLabel X Y n at a
      cases a with
      | top d => exact ⟨.inl ⟨d,fun hd => ha ⟨_,hd,rfl⟩⟩,rfl⟩
      | bottom d =>
        cases n with
        | zero =>
          obtain ⟨u,rfl⟩ := b.surjective d
          exact ⟨.inr u,rfl⟩
        | succ j => exact ((hX _ (by omega)).false d).elim
      | @prism j d =>
        cases j with
        | zero =>
          obtain ⟨u,rfl⟩ := b.surjective d
          exact ⟨.inr u,rfl⟩
        | succ j => exact ((hX _ (by omega)).false d).elim
  exact ⟨fun n => Equiv.ofBijective _ (bij n),fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open JointTopology.Homotopy P202.Cellular P202Specs.Topology DeckSpec
open P202.Topology HCover.Spec SimpleMaps SmoothPDSpec
open private related free from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeTargetLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
  {i : C(X,Y)} {r : C(Y,X)} {c : Y} (l : Lifts.Data i r c)

/-- A lift of the collapse determines a homeomorphism onto its pullback.
The inverse chooses lifts on every new disk with prescribed collapsed lift. -/
theorem pullbackSection :
    ∃ u : C(Space r (r c),IdSpace c), ∀ z,
      (u z).val.1 = z.val.1 ∧ (l.s (u z)).val.2 = z.val.2 := by
  let F : C(IdSpace c,Space r (r c)) :=
    ⟨fun z => ⟨(z.val.1,(l.s z).val.2),(l.proj_s z).symm.trans (l.s z).property⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
       (continuous_snd.comp (continuous_subtype_val.comp l.s.continuous))).subtype_mk _⟩
  have p := Covering.pullCovering (ContinuousMap.id Y) (((Covering.cw Y).2.2.2 c).2.1.1)
  have q := Covering.pullCovering r (((Covering.cw X).2.2.2 (r c)).2.1.1)
  have hl : IsLocalHomeomorph (projection r (r c) ∘ F) :=
    (covering_to_library p).isLocalHomeomorph
  have hf := hl.of_comp (covering_to_library q).isLocalHomeomorph F.continuous
  have equiv (g z) : F (move g z) = move (l.φ.symm g) (F z) :=
    Subtype.ext (Prod.ext rfl (congrArg (fun y : IdSpace (r c) => y.val.2) (l.s_move g z)))
  have bij : Function.Bijective F := by
    constructor
    · intro y z h
      obtain ⟨g,rfl⟩ := related (y := y) (z := z) (congrArg (projection r (r c)) h)
      rw [equiv] at h
      have hg := l.φ.symm.injective ((free h.symm).trans (map_one l.φ.symm).symm)
      rw [hg,DeckChains.move_one]
    · intro z
      obtain ⟨y,hy⟩ := p.1 z.val.1
      obtain ⟨g,hg⟩ := related (y := F y) (z := z) hy
      exact ⟨move (l.φ g) y,by rw [equiv,l.φ.symm_apply_apply,hg]⟩
  let e := hf.toHomeomorphOfBijective bij
  refine ⟨⟨e.symm,e.symm.continuous⟩,fun z => ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply z)
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

variable {A : Subcomplex X} {T : Subcomplex Y}
  {C : Chains (Pi1 X (r c))} (P : Model A (r c) C)

theorem liftChoices {m : ℕ}
    (e : ∀ n : ℕ, (RelCell A n ⊕ Fin (Edges.rank m n)) ≃ RelCell T n)
    (z : IdSpace (r c))
    (hold : ∀ n a w, characteristic Y n (e n (.inl a)).val w =
        i (characteristic X n a.val w))
    (hnew : ∀ n a w, r (characteristic Y n (e n (.inr a)).val w) = z.val.1) :
    ∃ t : Choices (.id Y) c T,
      (∀ n a, (t n (e n (.inl a))).val = l.j.comp (P.lifts n a).val) ∧
      (∀ n a w, l.s ((t n (e n (.inr a))).val w) = z) := by
  obtain ⟨u,hu⟩ := pullbackSection l
  let L (n : ℕ) (a : RelCell A n) : Lift (.id Y) c (e n (.inl a)).val :=
    ⟨l.j.comp (P.lifts n a).val,fun w =>
      (l.proj_j _).trans ((congrArg i ((P.lifts n a).property w)).trans (hold n a w).symm)⟩
  let K (n : ℕ) (a : Fin (Edges.rank m n)) : C(Disk n,Space r (r c)) :=
    ⟨fun w => ⟨(characteristic Y n (e n (.inr a)).val w,z.val.2),
      (hnew n a w).trans z.property⟩,
      ((characteristic Y n (e n (.inr a)).val).continuous.prodMk continuous_const).subtype_mk _⟩
  let R (n : ℕ) (a : Fin (Edges.rank m n)) : Lift (.id Y) c (e n (.inr a)).val :=
    ⟨u.comp (K n a),fun w => (hu (K n a w)).1⟩
  let F (n : ℕ) (a : RelCell A n ⊕ Fin (Edges.rank m n)) :
      Lift (.id Y) c (e n a).val :=
    match a with
    | .inl x => L n x
    | .inr x => R n x
  let t : Choices (.id Y) c T := fun n =>
    Equiv.piCongrLeft (fun d : RelCell T n => Lift (.id Y) c d.val) (e n) (F n)
  have ht (n a) : t n (e n a) = F n a := by simp [t]
  refine ⟨t,fun n a => by rw [ht],?_⟩
  intro n a w
  rw [ht]
  apply Subtype.ext
  refine Prod.ext ?_ (hu (K n a w)).2
  exact (l.proj_s _).trans ((congrArg r ((R n a).property w)).trans (hnew n a w))

theorem realizeChoices [Finite (Σ n, Cell Y n)] (t : Choices (.id Y) c T) :
    ∃ (D : Chains (Pi1 Y c)) (Q : Model T c D), Q.ω = P.ω ∧ Q.lifts = t := by
  have hp := (((Covering.cw Y).2.2.2 c).2.1.1)
  obtain ⟨W,hW⟩ := DeckChains.frames (.id Y) c hp
  obtain ⟨R⟩ := hW T P.ω t
  obtain ⟨D,⟨d⟩⟩ := GeometryRows.enumerate R
  exact ⟨D,SmoothPD.Skeletal.model R d,rfl,rfl⟩
end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open SimpleMaps DeckSpec GeometryRows
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

lemma semilinear_rows {G H : Type} [Group G] [Group H] (φ : G ≃* H)
    {n m : ℕ} (L : (Fin n → ℤ[G]) →+ (Fin m → ℤ[H]))
    (a : (Fin n → ℤ[H]) →ₗ[ℤ[H]] (Fin m → ℤ[H]))
    (h : ∀ g x, L (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single (φ g) (1 : ℤ) • L x)
    (ha : ∀ u, L (Pi.single u 1) = a (Pi.single u 1)) (x : Fin n → ℤ[G]) :
    L x = a (Scalars.row φ n x) := by
  have hs (r : ℤ[G]) (y : Fin n → ℤ[G]) :
      L (r • y) = Scalars.coeff φ r • L y := by
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      change L (MonoidAlgebra.single g (1 : ℤ) • y) =
        Scalars.coeff φ (MonoidAlgebra.single g 1) • L y
      rw [h,Scalars.coeff,MonoidAlgebra.mapDomainRingEquiv_single]
    | add s t ih jh => rw [add_smul,map_add,ih,jh,map_add,add_smul]
    | smul z s ih => rw [smul_assoc,map_zsmul,ih,map_zsmul,smul_assoc]
  let B := Pi.basisFun ℤ[G] (Fin n)
  rw [← B.sum_repr x,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [hs,Scalars.row_mul,map_smul]
  simp only [B,Pi.basisFun_apply,ha,Scalars.row_single]
end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open SimpleMaps DeckSpec GeometryRows P202.Cellular P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec DeckChains
open JointTopology.Homotopy JointTopology.CellChains JointTopology.CellComparison
open CategoryTheory P202Specs.RelativeSingularChains Set
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {b : X} {c : Y}
  {A : Subcomplex X} {T : Subcomplex Y}
  {ω : ∀ n, DiskOrientation.{0} n}
  {p : Choices (.id X) b A} {q : Choices (.id Y) c T}
  [CWStructure (IdSpace b)] [CWStructure (IdSpace c)]
  {P : Frame (.id X) b A ω p} {Q : Frame (.id Y) c T ω q}
  {C : Chains (Pi1 X b)} {D : Chains (Pi1 Y c)}
  (e : Enumeration P C) (d : Enumeration Q D)

def layerRow (n : ℕ) : group P.B ℤ ℤ n ≃+ C.V n :=
  (P.coord n).trans (readRows (b := b) (e.index n)).toAddEquiv

lemma layer_gen (n : ℕ) (u : Fin (C.r n)) :
    layerRow e n (diskClass P.B n (P.idx n ⟨e.index n u,p n (e.index n u)⟩) (ω n)) =
      Pi.single u 1 :=
  (congrArg (readRows (b := b) (e.index n)) (P.gen n (e.index n u))).trans
    (readRows_single (b := b) (e.index n) u)

lemma layer_deck (n : ℕ) (g : Pi1 X b) (z : group P.B ℤ ℤ n) :
    layerRow e n (leftC P.action g n z) = MonoidAlgebra.single g (1 : ℤ) • layerRow e n z := by
  change readRows (e.index n) (P.coord n _) = _
  rw [P.equivariant,map_smul]
  rfl

variable (φ : Pi1 X b ≃* Pi1 Y c) (F : CellularMap (IdSpace b) (IdSpace c))
  (h : MapsTo F.map P.B.carrier Q.B.carrier)
  (hm : ∀ g z, F.map (move g z) = move (φ g) (F.map z))
include hm

lemma layer_natural (n : ℕ)
    (a : (Fin (C.r n) → ℤ[Pi1 Y c]) →ₗ[ℤ[Pi1 Y c]] D.V n)
    (t : Fin (C.r n) → Fin (D.r n))
    (ha : ∀ u, a (Pi.single u 1) = Pi.single (t u) 1)
    (ht : ∀ u w, F.map ((p n (e.index n u)).val w) = (q n (d.index n (t u))).val w)
    (x : group P.B ℤ ℤ n) :
    layerRow d n (layerPush P.B Q.B F h n x) =
      a (Scalars.row φ _ (layerRow e n x)) := by
  let J := layerPush P.B Q.B F h n
  let L := (layerRow d n).toAddMonoidHom.comp
    (J.hom.toAddMonoidHom.comp (layerRow e n).symm.toAddMonoidHom)
  have eq (y) : L (layerRow e n y) = layerRow d n (J y) := by
    change layerRow d n (J ((layerRow e n).symm (layerRow e n y))) = _
    rw [AddEquiv.symm_apply_apply]
  change layerRow d n (J x) = _
  rw [← eq]
  apply semilinear_rows φ L a
  · intro g y
    obtain ⟨z,rfl⟩ := (layerRow e n).surjective y
    rw [← layer_deck,eq,eq,← layer_deck]
    have E : leftC P.action g n ≫ J = J ≫ leftC Q.action (φ g) n := by
      unfold J leftC layerPush
      rw [← Functor.map_comp,← Functor.map_comp]
      congr 1
      apply PairMap.ext
      ext w
      apply Subtype.ext
      change F.map ((P.action.act g).map w.val) = (Q.action.act (φ g)).map (F.map w.val)
      rw [P.acts,Q.acts,hm]
    exact congrArg (layerRow d n) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom E) z)
  · intro u
    rw [ha,← layer_gen e,eq,← layer_gen d]
    apply congrArg (layerRow d n)
    apply push_disk
    intro w
    rw [P.chart,Q.chart]
    exact ht u w

omit hm in
lemma layer_diff (n : ℕ) (x : group P.B ℤ ℤ (n+1)) :
    C.d n (layerRow e (n+1) x) = layerRow e n (boundary P.B ℤ ℤ n x) := by
  change C.d n (readRows (e.index (n+1)) (P.coord _ x)) = _
  rw [enumBoundary,P.boundary_eq]
  rfl

open private joinRows joinBasis from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

include h in
theorem inclusion {m : ℕ}
    (σ : ∀ j, (Fin (C.r j) ⊕ Fin (Edges.rank m j)) ≃ Fin (D.r j))
    (ht : ∀ (n : ℕ) u w, F.map ((p n (e.index n u)).val w) =
        (q n (d.index n (σ n (.inl u)))).val w) :
    ∃ a : SimpleMaps.Map (Scalars.chains φ C) D,
      ∀ j u, a.app j (Pi.single u 1) = Pi.single (σ j (.inl u)) 1 := by
  let a : ∀ j, (Scalars.chains φ C).V j →ₗ[ℤ[Pi1 Y c]] D.V j :=
    fun j => (joinRows (σ j)).toLinearMap ∘ₗ LinearMap.inl _ _ _
  have ha (j u) : a j (Pi.single u 1) = Pi.single (σ j (.inl u)) 1 :=
    (joinBasis (G := Pi1 Y c) (σ j)).1 u
  have hr (n : ℕ) (x : group P.B ℤ ℤ n) :
      layerRow d n (layerPush P.B Q.B F h n x) =
        a n (Scalars.row φ _ (layerRow e n x)) :=
    layer_natural e d φ F h hm n (a n) (fun u => σ n (.inl u)) (ha n) (ht n) x
  refine ⟨⟨a,?_⟩,ha⟩
  rintro (n|n) x
  · obtain ⟨y,rfl⟩ := (Scalars.row φ (C.r (n+1 : ℕ))).surjective x
    obtain ⟨z,rfl⟩ := (layerRow e (n+1)).surjective y
    change D.d n (a (n+1 : ℕ) (Scalars.row φ _ (layerRow e (n+1) z))) =
      a n (Scalars.matrix φ (C.d n) (Scalars.row φ _ (layerRow e (n+1) z)))
    rw [← hr,layer_diff,Scalars.apply_row,layer_diff]
    refine Eq.trans ?_ (hr n (boundary P.B ℤ ℤ n z))
    exact congrArg (layerRow d n)
      (Sweep.top_boundary (chainMapOf P.B Q.B ℤ ℤ F h) n z)
  · exact Edges.trivialV _ (C := D) (d.negative _ (by omega)) _ _
end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open SimpleMaps DeckSpec SmoothPDSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy DualCells
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

lemma point_multiple (s : S (Disk 0) 0) (x : ZChain (Disk 0) 0) :
    x = x s • Finsupp.single s 1 := by
  have sub (t : S (Disk 0) 0) : t = s := by
    apply (P202Specs.SingularChains.simplexEquiv _ _).injective
    refine ContinuousMap.ext fun w => Subtype.ext ?_
    apply PiLp.ext
    intro i
    exact Fin.elim0 i
  ext t
  rw [sub t,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {b : X} {A : Subcomplex X}
  {C : Chains (Pi1 X b)}

lemma vertex_unit (P : Model A b C) (u : Fin (C.r 0)) (s : S (Disk 0) 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ x : ZChain (Disk 0) 0,
      P.read 0 (push (diskLift P 0 u) 0 x) = x s • ε • Pi.single u 1 := by
  obtain ⟨z,_,hz⟩ := P.degree 0 u
  let v := P.read 0 (push (diskLift P 0 u) 0 (Finsupp.single s 1))
  change P.read 0 (push (diskLift P 0 u) 0 z) = Pi.single u 1 at hz
  rw [point_multiple s z,map_zsmul,map_zsmul] at hz
  change z s • v = Pi.single u 1 at hz
  have H : z s * (v u).coeff 1 = 1 := by
    have h := congrArg (fun w : C.V 0 => (w u).coeff 1) hz
    change (z s • v u).coeff 1 = ((Pi.single u 1 : C.V 0) u).coeff 1 at h
    rw [MonoidAlgebra.coeff_smul_apply,Pi.single_eq_same] at h
    simpa [MonoidAlgebra.one_def] using h
  have hs : z s = 1 ∨ z s = -1 := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ H)
  have hv : v = z s • Pi.single u 1 := by
    rw [← hz,smul_smul]
    rcases hs with h|h <;> simp [h]
  refine ⟨z s,hs,fun x => ?_⟩
  conv_lhs => rw [point_multiple s x,map_zsmul,map_zsmul]
  exact congrArg (fun w : C.V 0 => x s • w) hv

end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open SimpleMaps DeckSpec GeometryRows P202.Cellular P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec DeckChains
open JointTopology.Homotopy JointTopology.CellChains JointTopology.CellComparison
open CategoryTheory P202Specs.RelativeSingularChains Set
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

lemma orientations {n : ℕ} (α β : DiskOrientation.{0} n) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ α 1 = s • β 1 := by
  let s := β.symm (α 1)
  let t := α.symm (β 1)
  have hs : α 1 = s • β 1 := by rw [← map_zsmul,smul_eq_mul,mul_one]; exact (β.apply_symm_apply _).symm
  have ht : β 1 = t • α 1 := by rw [← map_zsmul,smul_eq_mul,mul_one]; exact (α.apply_symm_apply _).symm
  have h : s * t = 1 := by
    apply α.injective
    calc
      α (s*t) = (s*t) • α 1 := by rw [← map_zsmul,smul_eq_mul,mul_one]
      _ = α 1 := by rw [← smul_smul,← ht,← hs]
  exact ⟨s,Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h),hs⟩

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
  [CWStructure W] [CWStructure Y] {c : Y} {T : Subcomplex Y} {B : Subcomplex W}
  {ω : ∀ n, DiskOrientation.{0} n} {q : Choices (.id Y) c T}
  [CWStructure (IdSpace c)]
  {Q : Frame (.id Y) c T ω q} {D U : Chains (Pi1 Y c)}
  (d : Enumeration Q D)

theorem edgeColumns {m : ℕ} (a : SimpleMaps.Map U D) (H : Track B Q.B)
    (j : Fin m → RelCell B 0) (v : Fin m → Fin (D.r 0)) (w : Fin m → Fin (D.r 1))
    (hv : ∀ u x, (H.ends false).map (characteristic W 0 (j u).val x) =
      (q 0 (d.index 0 (v u))).val x)
    (hw : ∀ u x, let y := P202.Topology.DiskCylinder.parametrization 0 x;
                  H.path (y.2, characteristic W 0 (j u).val y.1) =
                    (q 1 (d.index 1 (w u))).val x)
    (ht : ∀ u, ∃ x, layerRow d 0
      (layerPush B Q.B (H.ends true) (H.stable true) 0 (diskClass B 0 (j u) (ω 0))) =
      a.app 0 x) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u, ∃ x, D.d 0 (Pi.single (w u) 1) =
      a.app 0 x + ε • Pi.single (v u) 1 := by
  obtain ⟨η,hη⟩ := DeckChains.cellularPrism ω
  obtain ⟨p,_,hzero,hp⟩ := hη H
  obtain ⟨s,hs,he⟩ := orientations (ω 1) (η 0)
  refine ⟨-s,by rcases hs with h|h <;> simp [h],?_⟩
  intro u
  obtain ⟨x,hx⟩ := ht u
  let z := diskClass B 0 (j u) (ω 0)
  let k := Q.idx 1 ⟨d.index 1 (w u),q 1 (d.index 1 (w u))⟩
  have h₁ : p 0 z = diskClass Q.B 1 k (η 0) := by
    apply hp
    intro y
    dsimp only [k]
    rw [Q.chart]
    exact hw u y
  have h₂ : diskClass Q.B 1 k (ω 1) = s • p 0 z := by
    rw [h₁]
    unfold diskClass
    rw [he,map_zsmul]
  have h₀ : layerRow d 0 (layerPush B Q.B (H.ends false) (H.stable false) 0 z) =
      Pi.single (v u) 1 := by
    rw [← layer_gen d]
    apply congrArg (layerRow d 0)
    apply push_disk
    intro y
    rw [Q.chart]
    exact hv u y
  refine ⟨s • x,?_⟩
  have hw' : Pi.single (w u) 1 = layerRow d 1 (s • p 0 z) := by
    rw [← h₂]; exact (layer_gen d 1 (w u)).symm
  rw [hw']
  erw [layer_diff d 0,map_zsmul,hzero,map_zsmul,map_sub,h₀,hx,map_zsmul,neg_smul,smul_sub,sub_eq_add_neg]
end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open SimpleMaps DeckSpec SmoothPDSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy DualCells Set
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y]
  {i : C(X,Y)} {r : C(Y,X)} {c : Y} {A : Subcomplex X} {T : Subcomplex Y}
  {C : Chains (Pi1 X (r c))} {D : Chains (Pi1 Y c)}
  (l : Lifts.Data i r c) (P : Model A (r c) C) (Q : Model T c D)
  (a : Map (Scalars.chains l.φ C) D)

lemma lower_disk {V : Type} [TopologicalSpace V] [CWStructure V]
    {B : Subcomplex V} {b : V} {K : Chains (Pi1 V b)}
    (R : Model B b K) (k : ℕ) (f : C(Disk k,IdSpace b))
    (hf : ∀ w, projection (.id V) b (f w) ∈ B.carrier ∪ skeletonLT V k)
    (z : ZChain (Disk k) k) : R.read k (push f k z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single s m =>
    have h : inside (projection (.id V) b ⁻¹' (B.carrier ∪ skeletonLT V k)) (Cap.post f s) :=
      fun u => hf (eval s u)
    rw [show Finsupp.single s m = m • Finsupp.single s 1 by
          rw [Finsupp.smul_single,smul_eq_mul,mul_one],
        map_zsmul,map_zsmul,pushOne,R.lower _ _ h,smul_zero]

lemma vertex_sign (u : Fin (C.r 0)) (v : Fin (D.r 0))
    (ha : a.app 0 (Pi.single u 1) = Pi.single v 1)
    (he : diskLift Q 0 v = l.j.comp (diskLift P 0 u)) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ ∀ z : ZChain (Disk 0) 0,
      a.app 0 (Scalars.row l.φ _ (P.read 0 (push (diskLift P 0 u) 0 z))) =
        δ • Q.read 0 (push (l.j.comp (diskLift P 0 u)) 0 z) := by
  let s : S (Disk 0) 0 := (P202Specs.SingularChains.simplexEquiv _ _).symm
    (ContinuousMap.const _ (⟨0,Metric.mem_closedBall_self zero_le_one⟩ : Disk 0))
  obtain ⟨α,hα,hu⟩ := vertex_unit P u s
  obtain ⟨β,hβ,hv⟩ := vertex_unit Q v s
  refine ⟨α*β,by rcases hα with h|h <;> rcases hβ with g|g <;> simp [h,g],?_⟩
  intro z
  rw [← he,hu,hv]
  simp only [map_zsmul,Scalars.row_single,ha]
  rcases hα with h|h <;> rcases hβ with g|g <;> simp [h,g]

lemma sign_at_point (z : IdSpace (r c))
    (hz : z.val.1 ∈ A.carrier ∨
      ∃ (u : Fin (C.r 0)) (v : Fin (D.r 0)),
        (∀ w, diskLift P 0 u w = z) ∧ a.app 0 (Pi.single u 1) = Pi.single v 1 ∧
        diskLift Q 0 v = l.j.comp (diskLift P 0 u))
    (hs : ∀ k : ℕ, 0 < k → z.val.1 ∈ skeletonLT X k)
    (hi : ∀ n, MapsTo i (A.carrier ∪ skeletonLT X n) (T.carrier ∪ skeletonLT Y n)) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ ∀ k (f : C(Disk k,IdSpace (r c))), (∀ w, f w = z) →
      ∀ y : ZChain (Disk k) k,
      a.app k (Scalars.row l.φ _ (P.read k (push f k y))) =
        δ • Q.read k (push (l.j.comp f) k y) := by
  have lower (δ : ℤ) (k : ℕ) (hk : z.val.1 ∈ A.carrier ∪ skeletonLT X k)
      (f : C(Disk k,IdSpace (r c))) (hf : ∀ w, f w = z) (y : ZChain (Disk k) k) :
      a.app k (Scalars.row l.φ _ (P.read k (push f k y))) =
        δ • Q.read k (push (l.j.comp f) k y) := by
    have h (w) : projection (.id X) (r c) (f w) ∈ A.carrier ∪ skeletonLT X k := by
      rw [hf]; exact hk
    have h' (w) : projection (.id Y) c ((l.j.comp f) w) ∈ T.carrier ∪ skeletonLT Y k := by
      rw [ContinuousMap.comp_apply,l.proj_j]
      exact hi k (h w)
    rw [lower_disk P k f h,lower_disk Q k _ h',map_zero,map_zero,smul_zero]
  rcases hz with h|⟨u,v,hu,ha,he⟩
  · exact ⟨1,Or.inl rfl,fun k => lower 1 k (Or.inl h)⟩
  obtain ⟨δ,hδ,h⟩ := vertex_sign l P Q a u v ha he
  refine ⟨δ,hδ,?_⟩
  intro k
  cases k with
  | zero =>
    intro f hf
    rw [show f = diskLift P 0 u from ContinuousMap.ext fun w => (hf w).trans (hu w).symm]
    exact h
  | succ k => exact lower δ _ (Or.inr (hs _ (by omega)))
end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open SimpleMaps GeometryRows DeckSpec SmoothPDSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy DualCells Set
open KTheoryFoundations.EquivariantPrismChainsSpec
open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y]
  {i : C(X,Y)} {r : C(Y,X)} {c : Y} {A : Subcomplex X} {T : Subcomplex Y}
  {C : Chains (Pi1 X (r c))} {D : Chains (Pi1 Y c)}
  (l : Lifts.Data i r c) (P : Model A (r c) C)
  [CWStructure (IdSpace c)] {q : Choices (.id Y) c T}
  {Q : Frame (.id Y) c T P.ω q} (d : Enumeration Q D)

theorem matchCells {m : ℕ}
    (e : ∀ n : ℕ, (RelCell A n ⊕ Fin (Edges.rank m n)) ≃ RelCell T n)
    (h : ∀ n a, (q n (e n (.inl a))).val = l.j.comp (P.lifts n a).val)
    (hi : MapsTo i A.carrier T.carrier)
    (hs : ∀ n, MapsTo i (skeletonLT X n) (skeletonLT Y n)) :
    ∃ (σ : ∀ j, (Fin (C.r j) ⊕ Fin (Edges.rank m j)) ≃ Fin (D.r j))
      (a : Map (Scalars.chains l.φ C) D),
      (∀ j u, a.app j (Pi.single u 1) = Pi.single (σ j (.inl u)) 1) ∧
      (∀ (n : ℕ) u, (q n (d.index n (σ n (.inl u)))).val = l.j.comp (diskLift P n u)) ∧
      (∀ (n : ℕ) u, d.index n (σ n (.inr u)) = e n (.inr u)) := by
  letI := P.cw
  let σ : ∀ j, (Fin (C.r j) ⊕ Fin (Edges.rank m j)) ≃ Fin (D.r j) := by
    rintro (n|n)
    · exact (((P.enum.index n).sumCongr (Equiv.refl _)).trans (e n)).trans (d.index n).symm
    · have hc := P.enum.negative (.negSucc n) (by omega)
      have hd := d.negative (.negSucc n) (by omega)
      have hr : Edges.rank m (.negSucc n) = 0 := ite_eq_right (by omega)
      exact finSumFinEquiv.trans (finCongr (by omega))
  have left (n : ℕ) u : d.index n (σ n (.inl u)) = e n (.inl (P.enum.index n u)) :=
    (d.index n).apply_symm_apply _
  have top (n : ℕ) u : (q n (d.index n (σ n (.inl u)))).val = l.j.comp (diskLift P n u) := by
    rw [left,h]
  let F : CellularMap (IdSpace (r c)) (IdSpace c) := ⟨l.j,by
    intro n z hz
    apply (skeletal Q n _).mpr
    change projection (.id Y) c (l.j z) ∈ skeletonLT Y n
    rw [l.proj_j]
    exact hs n ((skeletal P.frame n z).mp hz)⟩
  have hF : MapsTo F.map P.frame.B.carrier Q.B.carrier := by
    rw [P.frame.carrier,Q.carrier]
    intro z hz
    change projection (.id Y) c (l.j z) ∈ T.carrier
    rw [l.proj_j]
    exact hi hz
  obtain ⟨a,ha⟩ := inclusion P.enum d l.φ F hF l.j_move σ
    (fun n u w => (DFunLike.congr_fun (top n u) w).symm)
  exact ⟨σ,a,ha,top,fun n u => (d.index n).apply_symm_apply _⟩
end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open SimpleMaps GeometryRows DeckSpec SmoothPDSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy DualCells Set P202.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec
open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
open private related free from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeTargetLifts
open scoped MonoidAlgebra Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [CWStructure X] [CWStructure Y] [CWStructure W]
  {i : C(X,Y)} {r : C(Y,X)} {c : Y} {A : Subcomplex X} {T : Subcomplex Y}
  {C : Chains (Pi1 X (r c))} {D : Chains (Pi1 Y c)}
  (l : Lifts.Data i r c)

lemma uniqueLift {y y' : IdSpace c} (hp : y.val.1 = y'.val.1)
    (hs : l.s y = l.s y') : y = y' := by
  obtain ⟨g,rfl⟩ := related (y := y) (z := y') hp
  rw [l.s_move] at hs
  have hg := l.φ.symm.injective ((free hs.symm).trans (map_one l.φ.symm).symm)
  rw [hg,DeckChains.move_one]

variable [CWStructure (IdSpace c)] {q : Choices (.id Y) c T}
  {ω : ∀ n, DiskOrientation.{0} n} (Q : Frame (.id Y) c T ω q)

theorem liftedTrack [ConnectedSpace X] [ConnectedSpace Y]
    (z : IdSpace (r c)) (B : C(I × W,Y))
    (hz : ∀ w, r (B w) = z.val.1)
    (he : ∀ b n w, w ∈ skeletonLT W n →
      B (CellularApproximation.Cylinder.endpoint b,w) ∈ skeletonLT Y n)
    (hr : ∀ n t w, w ∈ skeletonLT W n → B (t,w) ∈ skeletonLT Y (n+1)) :
    ∃ H : Track (emptySubcomplex W) Q.B, ∀ w,
      (H.path w).val.1 = B w ∧ l.s (H.path w) = z := by
  obtain ⟨u,hu⟩ := pullbackSection l
  let K : C(I × W,Space r (r c)) :=
    ⟨fun w => ⟨(B w,z.val.2),(hz w).trans z.property⟩,
      (B.continuous.prodMk continuous_const).subtype_mk _⟩
  let L := u.comp K
  have h (w) : (L w).val.1 = B w := (hu (K w)).1
  let H : Track (emptySubcomplex W) Q.B := {
    path := L
    ends := fun b => ⟨⟨fun w => L (CellularApproximation.Cylinder.endpoint b,w),
      L.continuous.comp (continuous_const.prodMk continuous_id)⟩,by
        intro n w hw
        apply (skeletal Q n _).mpr
        change (L _).val.1 ∈ skeletonLT Y n
        rw [h]
        exact he b n w hw⟩
    stable := by intro b; rw [emptySubcomplex_carrier]; exact mapsTo_empty _ _
    endpoint_eq := fun _ _ => rfl
    raises := by
      intro n t w hw
      rcases hw with hw|hw
      · rw [emptySubcomplex_carrier] at hw
        exact hw.elim
      refine Or.inr ((skeletal Q (n+1) _).mpr ?_)
      rw [h]
      exact hr n t w hw }
  refine ⟨H,fun w => ⟨h w,Subtype.ext (Prod.ext ?_ (hu (K w)).2)⟩⟩
  exact (l.proj_s (L w)).trans ((congrArg r (h w)).trans (hz w))

omit [CWStructure (IdSpace c)] in
theorem vertexLift [ConnectedSpace X] (P : Model A (r c) C) (x : X)
    (hx : x ∈ skeleton X 0) :
    ∃ z : IdSpace (r c), z.val.1 = x ∧
      (x ∈ A.carrier ∨ ∃ u, ∀ w, diskLift P 0 u w = z) := by
  letI := P.cw
  by_cases h : x ∈ A.carrier
  · have hp := Covering.pullCovering (ContinuousMap.id X) (((Covering.cw X).2.2.2 (r c)).2.1.1)
    obtain ⟨z,hz⟩ := hp.1 x
    exact ⟨z,hz,Or.inl h⟩
  obtain ⟨n,hn,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨v,w,hw⟩ := mem_iUnion.mp hx
  have : n = 0 := by omega
  subst n
  let a : RelCell A 0 := ⟨v,fun ha => h (hw ▸ (DeckChains.cell_mem A v w).mp ha)⟩
  obtain ⟨u,hu⟩ := (P.enum.index 0).surjective a
  let p := interiorInclusion 0 w
  refine ⟨diskLift P 0 u p,?_,Or.inr ⟨u,fun y => congrArg (diskLift P 0 u) ?_⟩⟩
  · exact ((P.lifts 0 (P.enum.index 0 u)).property p).trans (by rw [hu]; exact hw)
  · apply Subtype.ext
    apply PiLp.ext
    intro j
    exact Fin.elim0 j
end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open SimpleMaps GeometryRows DeckSpec SmoothPDSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy Set P202.Topology JointTopology.CellComparison
open JointTopology.CellChains KTheoryFoundations.EquivariantPrismChainsSpec
open P202Specs.SingularChains P202Specs.RelativeSingularChains CategoryTheory
open scoped MonoidAlgebra Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [CWStructure X] [CWStructure Y] [CWStructure W]
  {i : C(X,Y)} {r : C(Y,X)} {c : Y} {A : Subcomplex X} {T : Subcomplex Y}
  {C : SimpleMaps.Chains (Pi1 X (r c))} {D : SimpleMaps.Chains (Pi1 Y c)}
  (l : Lifts.Data i r c) (P : Model A (r c) C)
  [CWStructure (IdSpace c)] {q : Choices (.id Y) c T}
  {Q : Frame (.id Y) c T P.ω q} (d : Enumeration Q D)

lemma endColumn (a : SimpleMaps.Map (Scalars.chains l.φ C) D)
    (H : Track (emptySubcomplex W) Q.B) (j : RelCell (emptySubcomplex W) 0)
    (z : IdSpace (r c)) (he : ∀ w, (H.ends true).map w = l.j z)
    (hi : MapsTo i A.carrier T.carrier)
    (hz : z.val.1 ∈ A.carrier ∨
      ∃ (u : Fin (C.r 0)) (v : Fin (D.r 0)),
        (∀ w, diskLift P 0 u w = z) ∧ a.app 0 (Pi.single u 1) = Pi.single v 1 ∧
        (q 0 (d.index 0 v)).val = l.j.comp (diskLift P 0 u)) :
    ∃ x, layerRow d 0 (layerPush _ Q.B (H.ends true) (H.stable true) 0
      (diskClass _ 0 j (P.ω 0))) = a.app 0 x := by
  rcases hz with h | ⟨u,v,hu,ha,hq⟩
  · have ht (w) : (H.ends true).map w ∈ Q.B.carrier := by
      rw [he,Q.carrier,mem_preimage,l.proj_j]
      exact hi h
    let F := onLayer _ Q.B (H.ends true) (H.stable true) 0
    have eq := P202.Homology.CellularDegrees.relativeMap_zero_of_range_in_subspace F
      (fun w => Or.inl (ht w.val)) (ordinaryFunctor ℤ ℤ)
    have hv : layerPush _ Q.B (H.ends true) (H.stable true) 0 = 0 := by
      change HomologicalComplex.homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) F) (0 : ℤ) = _
      rw [eq,HomologicalComplex.homologyMap_zero]
    refine ⟨0,?_⟩
    rw [hv,map_zero]
    exact map_zero (layerRow d 0)
  · refine ⟨Pi.single u 1,?_⟩
    rw [ha,← layer_gen d]
    apply congrArg (layerRow d 0)
    apply DeckChains.push_disk
    intro w
    rw [he,Q.chart]
    change l.j z = (q 0 (d.index 0 v)).val w
    rw [hq,ContinuousMap.comp_apply,hu]
end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open SimpleMaps GeometryRows DeckSpec SmoothPDSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy Set P202.Topology JointTopology.CellComparison
open JointTopology.CellChains KTheoryFoundations.EquivariantPrismChainsSpec
open scoped MonoidAlgebra Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [CWStructure X] [CWStructure Y] [CWStructure W] [ConnectedSpace X] [ConnectedSpace Y]
  {i : C(X,Y)} {r : C(Y,X)} {c : Y} {A : Subcomplex X} {T : Subcomplex Y}
  {C : Chains (Pi1 X (r c))}
  (l : Lifts.Data i r c) (P : Model A (r c) C)

theorem fromTracks [Finite (Σ n, Cell Y n)] (ext : TubeSpec.extensionTorsion)
    (hi : MapsTo i A.carrier T.carrier) (hr : MapsTo r T.carrier A.carrier)
    (his : ∀ n, MapsTo i (skeletonLT X n) (skeletonLT Y n))
    (hrs : ∀ n, MapsTo r (skeletonLT Y n) (skeletonLT X n))
    (x : X) (hx : x ∈ skeleton X 0) {m : ℕ}
    (e : ∀ n : ℕ, (RelCell A n ⊕ Fin (Edges.rank m n)) ≃ RelCell T n)
    (hold : ∀ n a w, characteristic Y n (e n (.inl a)).val w =
        i (characteristic X n a.val w))
    (hnew : ∀ n a w, r (characteristic Y n (e n (.inr a)).val w) = x)
    (B : C(I × W,Y))
    (hb : ∀ w, r (B w) = x)
    (he : ∀ b n w, w ∈ skeletonLT W n →
      B (CellularApproximation.Cylinder.endpoint b,w) ∈ skeletonLT Y n)
    (hraise : ∀ n t w, w ∈ skeletonLT W n → B (t,w) ∈ skeletonLT Y (n+1))
    (j : Fin m → RelCell (emptySubcomplex W) 0)
    (hend : ∀ w, B (1,w) = i x)
    (hv : ∀ u w, B (0,characteristic W 0 (j u).val w) =
      characteristic Y 0 (e 0 (.inr u)).val w)
    (hw : ∀ u w, let y := DiskCylinder.parametrization 0 w;
      B (y.2,characteristic W 0 (j u).val y.1) =
      characteristic Y 1 (e 1 (.inr u)).val w) :
    Nonempty (Cap.Enlargement l.j l.φ P T) := by
  obtain ⟨z,hz,hz'⟩ := vertexLift P x hx
  obtain ⟨q,hq,hq'⟩ := liftChoices l P e z hold (by intros; rw [hz,hnew])
  have hp := (((Covering.cw Y).2.2.2 c).2.1.1)
  obtain ⟨V,hV⟩ := DeckChains.frames (.id Y) c hp
  obtain ⟨Q⟩ := hV T P.ω q
  obtain ⟨D,⟨d⟩⟩ := enumerate Q
  let R := SmoothPD.Skeletal.model Q d
  obtain ⟨ordr,a,ha,htop,hex⟩ := matchCells l P d e hq hi his
  obtain ⟨H,hH⟩ := liftedTrack l Q z B (fun w => (hb w).trans hz.symm) he hraise
  have point : z.val.1 ∈ A.carrier ∨
      ∃ (u : Fin (C.r 0)) (v : Fin (D.r 0)),
        (∀ w, diskLift P 0 u w = z) ∧ a.app 0 (Pi.single u 1) = Pi.single v 1 ∧
        (q 0 (d.index 0 v)).val = l.j.comp (diskLift P 0 u) := by
    rw [hz]
    rcases hz' with h|⟨u,hu⟩
    · exact Or.inl h
    · exact Or.inr ⟨u,_,hu,ha 0 u,htop 0 u⟩
  have top (w) : (H.ends true).map w = l.j z := by
    rw [← H.endpoint_eq]
    change H.path (1,w) = _
    exact uniqueLift l ((hH _).1.trans ((hend w).trans
      ((congrArg i hz.symm).trans (l.proj_j z).symm))) ((hH _).2.trans (l.sj z).symm)
  have bottom (u w) : (H.ends false).map (characteristic W 0 (j u).val w) =
      (q 0 (d.index 0 (ordr 0 (.inr u)))).val w := by
    erw [← H.endpoint_eq,hex 0 u]
    exact uniqueLift l ((hH _).1.trans ((hv u w).trans ((q 0 (e 0 (.inr u))).property w).symm))
      ((hH _).2.trans (hq' _ _ _).symm)
  have edge (u w) : let y := DiskCylinder.parametrization 0 w;
      H.path (y.2,characteristic W 0 (j u).val y.1) =
      (q 1 (d.index 1 (ordr 1 (.inr u)))).val w := by
    dsimp only
    erw [hex 1 u]
    exact uniqueLift l ((hH _).1.trans ((hw u w).trans ((q 1 (e 1 (.inr u))).property w).symm))
      ((hH _).2.trans (hq' _ _ _).symm)
  obtain ⟨ε,hε,hd⟩ := edgeColumns d a H j (fun u => ordr 0 (.inr u)) (fun u => ordr 1 (.inr u))
    bottom edge (fun u => endColumn l P d a H (j u) z top hi point)
  have hs (k : ℕ) (hk : 0 < k) : z.val.1 ∈ skeletonLT X k := by
    rw [hz]
    obtain ⟨n,hn,hn'⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n,by omega,hn'⟩
  have hi' (k) := hi.union_union (his k)
  obtain ⟨δ,hδ,hagree⟩ := sign_at_point l P R a z point hs hi'
  apply assemble l P R a δ ext hi' (fun k => hr.union_union (hrs k)) ordr ha htop ε hε hd
  intro k u
  apply corrected_new_degree l P R a δ hδ
  intro y
  let f := diskLift R k (ordr k (.inr u))
  have hf (w) : (l.s.comp f) w = z := by
    change l.s ((q k (d.index k (ordr k (.inr u)))).val w) = z
    rw [hex]
    exact hq' _ _ _
  have h₁ : push l.s k (push f k y) = push (l.s.comp f) k y :=
    SmoothPD.Skeletal.push_comp f l.s y
  have h₂ : push l.j k (push (l.s.comp f) k y) = push (l.j.comp (l.s.comp f)) k y :=
    SmoothPD.Skeletal.push_comp _ _ y
  dsimp only
  rw [h₁,h₂]
  exact hagree k _ hf y
end IndexGeometry.TOP08.TubeTarget.Models

namespace IndexGeometry.TOP08.TubeTarget.Models
open P202.Cellular P202Specs.Topology P202.Topology P202.Topology.MappingCylinder
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem enlarge : statement := by
  intro ext X _ _ _ _ m _ x f hx hX hb hf
  letI := Cells.cwStructure f hf
  intro fin c
  obtain ⟨l⟩ := Lifts.exists_data m x hx hX hb hf fin c
  refine ⟨l,?_⟩
  intro A T hT C P
  haveI : ConnectedSpace (Space f) := by
    refine connectedSpace_iff_connectedComponent.mpr ⟨top f x,eq_univ_of_forall fun z => ?_⟩
    have ht : top f (retract f z) ∈ connectedComponent (top f x) :=
      (top f).continuous.mapsTo_connectedComponent x (by simp)
    rw [connectedComponent_eq ht]
    let p : C(unitInterval,Space f) := ⟨fun t => slide f (t,z),by fun_prop⟩
    have h := p.continuous.mapsTo_connectedComponent 1
      (show (0 : unitInterval) ∈ connectedComponent (1 : unitInterval) by simp)
    rw [show p 1 = top f (retract f z) from (slide f).apply_one z,
        show p 0 = z from (slide f).apply_zero z] at h
    exact h
  obtain ⟨b,_⟩ := hb
  obtain ⟨e,et,ev,ew⟩ := relativeLabels f hf b hX A T hT
  have hi : MapsTo (top f) A.carrier T.carrier := by
    rw [hT]; exact mapsTo_image _ _
  have hr : MapsTo (retract f) T.carrier A.carrier := by
    rw [hT]
    rintro _ ⟨a,ha,rfl⟩
    exact ha
  let j : Fin m → DeckSpec.RelCell (emptySubcomplex (Fin m)) 0 :=
    fun u => ⟨b u,fun h => h⟩
  refine fromTracks l P ext hi hr (fun _ _ h => Cells.top_skeletonLT f h)
    (fun _ _ h => Cells.cellular_skeletonLT _ (collapseCellular f hf) h) x hx e ?_ ?_
    ((cylinder f).comp ⟨Prod.swap,continuous_swap⟩) (fun _ => rfl) ?_
    (fun _ t _ h => Cells.cylinder_skeletonLT f hf h t) j (cylinder_one f) ?_ ?_
  · intro n a w
    rw [et]
    cases n <;> rfl
  · intro n a w
    match n with
    | 0 => rw [ev]; rfl
    | 1 => rw [ew]; rfl
    | n+2 =>
      have h : Edges.rank m (n+2 : ℕ) = 0 := ite_eq_right (by omega)
      have := a.isLt
      omega
  · intro t n w hw
    cases t
    · exact Cells.bottom_skeletonLT f hw
    · change cylinder f (w,1) ∈ skeletonLT _ n
      rw [cylinder_one]
      exact Cells.top_skeletonLT f (Cells.cellular_skeletonLT f hf hw)
  · intro u w
    rw [ev]; rfl
  · intro u w
    dsimp only
    rw [ew]; rfl
end IndexGeometry.TOP08.TubeTarget.Models
