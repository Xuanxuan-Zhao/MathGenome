import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DeckChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftEquivalence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftHomotopySquare
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.FundamentalGroupoid
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SimpleMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_4

noncomputable section
namespace IndexGeometry.TOP08.SimpleMaps
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {C D E : Chains G}

private theorem transfer {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [P202.Cellular.CWStructure X] [P202.Cellular.CWStructure Y]
    {f g : C(X,Y)} (h : f.Homotopic g) (b : Y) (t : Wh (P202Specs.Topology.Pi1 Y b))
    (hf : SimpleSpec.torsion f b t) : SimpleSpec.torsion g b t := by
  obtain ⟨a,c,d,e,⟨F,rfl⟩,k,hk,hf,hτ⟩ := hf
  refine ⟨a,c,d,e,⟨⟨g,F.invFun,?_,?_⟩,rfl⟩,k,hk,h.symm.trans hf,hτ⟩
  · exact (ContinuousMap.Homotopic.comp (.refl _) h.symm).trans F.left_inv
  · exact (ContinuousMap.Homotopic.comp h.symm (.refl _)).trans F.right_inv

theorem invarianceProof : Invariance.{u} := by
  intro X Y _ _ _ _ f g h b t
  exact ⟨transfer h b t,transfer h.symm b t⟩


private def succAll {P : ℤ → Sort*} (h : ∀ i, P (i+1)) (i : ℤ) : P i :=
  (show i-1+1 = i by omega) ▸ h (i-1)

private theorem coneExact {f : Map C D} (hf : Equivalence f)
    (i : ℤ) (y : D.V (i+1+1)) (x : C.V (i+1))
    (hy : D.d (i+1) y + f.app (i+1) x = 0) (hx : C.d i x = 0) :
    ∃ (u : D.V (i+1+1+1)) (v : C.V (i+1+1)),
      D.d (i+1+1) u + f.app (i+1+1) v = y ∧ -C.d (i+1) v = x := by
  obtain ⟨g,⟨h,hh⟩,⟨k,hk⟩⟩ := hf
  let w := h (i+1) x - g.app (i+1+1) y
  have hw : C.d (i+1) w = x := by
    have eq := hh i x
    change x = g.app (i+1) (f.app (i+1) x) + _ + _ at eq
    rw [hx,map_zero,add_zero] at eq
    unfold w
    rw [map_sub,g.comm,eq_neg_of_add_eq_zero_left hy,map_neg,sub_neg_eq_add,add_comm (C.d _ _)]
    exact eq.symm
  let z := y + f.app (i+1+1) w
  have hz : D.d (i+1) z = 0 := by
    unfold z
    rw [map_add,f.comm,hw,hy]
  refine ⟨k (i+1+1) z,g.app (i+1+1) z - w,?_,?_⟩
  · have eq := hk (i+1) z
    change z = f.app _ (g.app _ z) + _ + _ at eq
    rw [hz,map_zero,add_zero] at eq
    rw [map_sub,← add_sub_assoc,add_comm (D.d _ _),← eq]
    exact add_sub_cancel_right _ _
  · rw [map_sub,g.comm,hz,map_zero,hw,zero_sub,neg_neg]

private theorem shiftExists (P : ℤ → Sort*) (h : ∀ i, P (i+1)) :
    ∃ a : ∀ i, P i, ∀ i, a (i+1) = h i := by
  let b := fun (i j : ℤ) (e : j+1 = i) => e ▸ h j
  refine ⟨fun i => b i (i-1) (by omega),fun i => ?_⟩
  have aux (i j : ℤ) (e : j+1 = i+1) : b (i+1) j e = h i := by
    have : j = i := by omega
    subst j
    rfl
  exact aux i _ _

private def joinRows {n m k : ℕ} (σ : (Fin n ⊕ Fin m) ≃ Fin k) :
    ((Fin n → ℤ[G]) × (Fin m → ℤ[G])) ≃ₗ[ℤ[G]] (Fin k → ℤ[G]) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).symm.trans
    (LinearEquiv.funCongrLeft _ _ σ.symm)

private theorem joinBasis {n m k : ℕ} (σ : (Fin n ⊕ Fin m) ≃ Fin k) :
    (∀ j, joinRows (G := G) σ (Pi.single j 1,0) = Pi.single (σ (.inl j)) 1) ∧
    ∀ j, joinRows (G := G) σ (0,Pi.single j 1) = Pi.single (σ (.inr j)) 1 := by
  constructor <;> intro j <;> funext i <;> obtain ⟨a,rfl⟩ := σ.surjective i <;>
    cases a <;> simp [joinRows,Pi.single_apply]

theorem coneExists {f : Map C D} (hf : Equivalence f) :
    ∃ K : BasedComplex G, Nonempty (Cone f K) := by
  let r := fun i : ℤ => D.r i + C.r (i-1)
  have hr : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0 := by
    obtain ⟨l,h,c⟩ := C.bounded
    obtain ⟨a,b,d⟩ := D.bounded
    refine ⟨min l a,max (h+1) b, fun i hi => ?_⟩
    unfold r
    rw [c _ (by omega),d _ (by omega)]
  let σ := fun i : ℤ => finSumFinEquiv.trans
    (finCongr (show D.r (i+1) + C.r i = r (i+1) by simp [r]))
  let e := fun i => joinRows (G := G) (σ i)
  obtain ⟨d,hd⟩ := shiftExists
    (fun i => (Fin (r (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (r i) → ℤ[G]))
    (fun i => (e i).toLinearMap ∘ₗ DeckSpec.coneD (C.d i) (D.d (i+1)) (f.app (i+1))
      ∘ₗ (e (i+1)).symm.toLinearMap)
  have db (i : ℤ) y x : d (i+1) (e (i+1) (y,x)) =
      e i (D.d (i+1) y + f.app (i+1) x,-C.d i x) := by
    rw [hd]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  have exactAt : ∀ i, LinearMap.ker (d i) = LinearMap.range (d (i+1)) := by
    apply succAll
    intro i
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    constructor
    · obtain ⟨⟨y,x⟩,rfl⟩ := (e (i+1)).surjective z
      rw [db, map_eq_zero_iff _ (e i).injective, Prod.mk_eq_zero, neg_eq_zero]
      rintro ⟨hy,hx⟩
      obtain ⟨u,v,hu,hv⟩ := coneExact hf i y x hy hx
      exact ⟨e (i+1+1) (u,v), by rw [db,hu,hv]⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨⟨y,x⟩,rfl⟩ := (e (i+1+1)).surjective w
      rw [db,db,map_add,D.dd,f.comm,map_neg,map_neg,C.dd]
      simp
  exact ⟨BasedComplex.ofBounded r hr d exactAt,⟨⟨e,fun i => ⟨σ i,joinBasis _⟩,db⟩⟩⟩

open KTheoryFoundations
variable {A B : BasedComplex G}

private theorem allowedPerm {n m : ℕ} (σ : Fin n ≃ Fin m)
    (M : Matrix (Fin n) (Fin m) ℤ[G])
    (h : ∀ i j, M i j = (Pi.single (σ i) 1 : Fin m → ℤ[G]) j) : BasedComplex.Allowed M := by
  obtain rfl := Fin.equiv_iff_eq.mp ⟨σ⟩
  refine ⟨rfl,FiniteGL.map (Int.castRingHom ℤ[G]) n (MatrixCriterion.perm σ),?_,?_⟩
  · apply Matrix.ext; intro i j
    change (Int.castRingHom ℤ[G]) (Equiv.Perm.permMatrix ℤ σ i j) = M i j
    rw [h,Pi.single_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply]
    change (Int.castRingHom ℤ[G]) (if some (σ i) = some j then 1 else 0) = _
    simp [eq_comm]
  · exact (show Subgroup.closure _ ≤ MatrixCriterion.operations G n from le_sup_right)
      (Subgroup.subset_closure (Or.inr ⟨σ,rfl⟩))

private theorem permParity (F : BasedComplex.Graded A B)
    (σ : ∀ i, Fin (A.r i) ≃ Fin (B.r i))
    (h : ∀ i j, F i (Pi.single j 1) = Pi.single (σ i j) 1)
    (p : Bool) : BasedComplex.Allowed (BasedComplex.parityMat F p) := by
  have re (i : ℤ) (x : A.V i) (j : Fin (A.r i)) : F i x (σ i j) = x j := by
    have eq : F i = (LinearEquiv.funCongrLeft ℤ[G] ℤ[G] (σ i).symm).toLinearMap := by
      apply (Pi.basisFun ℤ[G] (Fin (A.r i))).ext
      intro a
      rw [Pi.basisFun_apply,h]
      funext b
      change _ = (Pi.single a 1 : A.V i) ((σ i).symm b)
      simp [Pi.single_apply,Equiv.symm_apply_eq]
    rw [eq]
    change x ((σ i).symm (σ i j)) = x j
    rw [Equiv.symm_apply_apply]
  let τ := (A.order p).trans ((Equiv.sigmaCongrRight fun i : {i : ℤ // i % 2 = (if p then 1 else 0)} => σ i.val).trans (B.order p).symm)
  apply allowedPerm τ
  intro a b
  change F _ (A.put p (Pi.single a 1) (B.order p b).1.val) (B.order p b).2 = _
  obtain ⟨c,rfl⟩ := τ.surjective b
  have e : B.order p (τ c) =
      ⟨(A.order p c).1,σ _ (A.order p c).2⟩ := (B.order p).apply_symm_apply _
  rw [e]
  simp only [re,BasedComplex.put,LinearMap.pi_apply, dite_eq_left (A.order p c).1.property,
    LinearMap.proj_apply, Pi.single_apply,Equiv.apply_eq_iff_eq]
  simp [show (A.order p).symm ⟨⟨(A.order p c).1.val,(A.order p c).1.property⟩,(A.order p c).2⟩ = c from (A.order p).symm_apply_apply c]

theorem torsionUnique {f : Map C D} {s t : Wh G} (hs : torsion f s) (ht : torsion f t) :
    s = t := by
  obtain ⟨K,a,L,P,rfl⟩ := hs
  obtain ⟨J,b,M,Q,rfl⟩ := ht
  obtain ⟨F,hF⟩ := shiftExists (fun i => K.V i →ₗ[ℤ[G]] J.V i)
    (fun i => ((a.e i).symm.trans (b.e i)).toLinearMap)
  have onE (i : ℤ) x : F (i+1) (a.e i x) = b.e i x := by
    rw [hF]
    simp
  have chain : BasedComplex.Chain F := by
    unfold BasedComplex.Chain
    apply succAll
    intro i x
    obtain ⟨⟨y,z⟩,rfl⟩ := (a.e (i+1)).surjective x
    rw [onE,b.boundary,a.boundary,onE]
  have per : ∀ i, ∃ σ : Fin (K.r i) ≃ Fin (J.r i),
      ∀ j, F i (Pi.single j 1) = Pi.single (σ j) 1 := by
    apply succAll
    intro i
    obtain ⟨u,hu,ku⟩ := a.basis i
    obtain ⟨v,hv,kv⟩ := b.basis i
    refine ⟨u.symm.trans v,fun j => ?_⟩
    obtain ⟨w,rfl⟩ := u.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    cases w with
    | inl j => rw [← hu,onE,hv]
    | inr j => rw [← ku,onE,kv]
  choose σ h using per
  exact BasedComplex.ChangeProof F chain (permParity F σ h) L M P Q

theorem chainExistenceProof : ChainExistence.{u} := by
  intro G _ C D f hf
  obtain ⟨K,⟨a⟩⟩ := coneExists hf
  obtain ⟨L⟩ := BasedComplex.hasSplit K
  obtain ⟨P⟩ := BasedComplex.hasPresentation L
  have h : torsion f (BasedComplex.value L P) := ⟨K,a,L,P,rfl⟩
  exact ⟨_,h,fun _ k => torsionUnique k h⟩

private theorem shearAllowed {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ[G])
    (h : ∀ i j k, N i j ≠ 0 → N j k = 0) : BasedComplex.Allowed (1 + N) := by
  classical
  let t := fun a : Fin n × Fin n => Matrix.single a.1 a.2 (N a.1 a.2)
  have sub (s : Finset (Fin n × Fin n)) :
      ∃ U : FiniteGL ℤ[G] n, U.val = 1 + ∑ a ∈ s, t a ∧ U ∈ FiniteElementarySubgroup ℤ[G] n := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,Subgroup.one_mem _⟩
    | @insert a s ha ih =>
      obtain ⟨i,j⟩ := a
      obtain ⟨U,hU,mU⟩ := ih
      rw [Finset.sum_insert ha]
      by_cases e : N i j = 0
      · exact ⟨U,by simpa [t,e] using hU,mU⟩
      have ne : i ≠ j := by rintro rfl; exact e (h i i i e)
      have zero : t (i,j) * (∑ a ∈ s, t a) = 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_eq_zero
        rintro ⟨k,l⟩ _
        by_cases q : j = k
        · subst k
          simp [t,h i j l e]
        · simp [t,q]
      refine ⟨finiteTransvection i j ne (N i j) * U,?_,Subgroup.mul_mem _
        (Subgroup.subset_closure ⟨i,j,ne,N i j,rfl⟩) mU⟩
      change (1 + t (i,j)) * U.val = _
      rw [hU,add_mul,one_mul,mul_add,mul_one,zero,add_zero]
      abel
  obtain ⟨U,hU,mU⟩ := sub Finset.univ
  rw [Fintype.sum_prod_type] at hU
  change U.val = 1 + ∑ i, ∑ j, Matrix.single i j (N i j) at hU
  rw [← Matrix.matrix_eq_sum_single] at hU
  exact ⟨rfl,U,hU,le_sup_left (a := FiniteElementarySubgroup ℤ[G] n) mU⟩

private theorem putSingle (A : BasedComplex G) (p : Bool) (a : Fin (A.size p)) :
    A.put p (Pi.single a 1) =
      Pi.single (A.order p a).1.val (Pi.single (A.order p a).2 1) := by
  obtain ⟨⟨⟨i,hi⟩,j⟩,rfl⟩ := (A.order p).symm.surjective a
  rw [Equiv.apply_symm_apply]
  funext k l
  by_cases h : k = i
  · subst k
    simp [BasedComplex.put,hi,Pi.single_apply]
  · rw [Pi.single_eq_of_ne h]
    simp only [BasedComplex.put,LinearMap.pi_apply]
    by_cases hk : k % 2 = (if p then 1 else 0)
    · rw [dite_eq_left hk,LinearMap.proj_apply,Pi.single_eq_of_ne]
      · rfl
      intro he
      exact h (congrArg (fun z => z.1.val) ((A.order p).symm.injective he))
    · simp [hk]

private theorem shearParity (F : BasedComplex.Graded A A)
    (h : ∀ i (x : A.V i) j, F i x j ≠ x j → F i (Pi.single j 1) = Pi.single j 1)
    (p : Bool) : BasedComplex.Allowed (BasedComplex.parityMat F p) := by
  let M := BasedComplex.parityMat F p
  have ent (a b : Fin (A.size p)) :
      (M - 1) a b = F (A.order p b).1.val
        (A.put p (Pi.single a 1) (A.order p b).1.val) (A.order p b).2 -
        A.put p (Pi.single a 1) (A.order p b).1.val (A.order p b).2 := by
    rw [Matrix.sub_apply]
    congr 1
    simp [BasedComplex.put,(A.order p b).1.property,Matrix.one_apply,Pi.single_apply,
      show (A.order p).symm ⟨⟨(A.order p b).1.val,(A.order p b).1.property⟩,
        (A.order p b).2⟩ = b from (A.order p).symm_apply_apply b,eq_comm]
  have aux : BasedComplex.Allowed (1 + (M - 1)) := by
    apply shearAllowed
    intro a b c hab
    rw [ent,sub_ne_zero] at hab
    have fix := h _ _ _ hab
    have eq (i : ℤ) : F i (A.put p (Pi.single b 1) i) = A.put p (Pi.single b 1) i := by
      rw [putSingle]
      by_cases he : i = (A.order p b).1.val
      · subst i
        rw [Pi.single_eq_same]
        exact fix
      rw [Pi.single_eq_of_ne he,map_zero]
    rw [ent,eq,sub_self]
  rwa [add_comm,sub_add_cancel] at aux

private def twist (A : BasedComplex G) (F : ∀ i, A.V i ≃ₗ[ℤ[G]] A.V i) :
    BasedComplex G where
  r := A.r
  bounded := A.bounded
  d i := (F i).toLinearMap ∘ₗ A.d i ∘ₗ (F (i+1)).symm.toLinearMap
  size := A.size
  order := A.order
  exactAt i := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,map_eq_zero_iff _ (F i).injective]
    rw [← LinearMap.mem_ker,A.exactAt,LinearMap.mem_range]
    constructor
    · rintro ⟨z,h⟩
      exact ⟨F _ z,by rw [LinearEquiv.symm_apply_apply,h,LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,(LinearEquiv.symm_apply_apply _ _).symm⟩

private theorem transportTorsion {f g : Map C D} (H : Homotopic f g)
    {t : Wh G} (ht : torsion f t) : torsion g t := by
  obtain ⟨K,a,L,P,rfl⟩ := ht
  obtain ⟨h,hh⟩ := H
  obtain ⟨F,hF⟩ := shiftExists (fun i => K.V i ≃ₗ[ℤ[G]] K.V i)
    (fun i => ((a.e i).symm.trans (DeckSpec.shear (h i))).trans (a.e i))
  have onE (i : ℤ) y x : F (i+1) (a.e i (y,x)) = a.e i (y - h i x,x) := by
    rw [hF]
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  have onI (i : ℤ) y x : (F (i+1)).symm (a.e i (y,x)) = a.e i (y + h i x,x) := by
    apply (F (i+1)).injective
    rw [LinearEquiv.apply_symm_apply,onE,add_sub_cancel_right]
  let J := twist K F
  have db (i : ℤ) y x : J.d (i+1) (a.e (i+1) (y,x)) =
      a.e i (D.d (i+1) y + g.app (i+1) x,-C.d i x) := by
    change F (i+1) (K.d (i+1) ((F (i+1+1)).symm (a.e (i+1) (y,x)))) = _
    rw [onI,a.boundary,onE,hh,map_add,map_neg]
    congr 2
    abel
  have hs : ∀ i (x : K.V i) j, F i x j ≠ x j → F i (Pi.single j 1) = Pi.single j 1 := by
    apply succAll
    intro i x j
    obtain ⟨⟨y,z⟩,rfl⟩ := (a.e i).surjective x
    obtain ⟨σ,h₁,h₂⟩ := a.basis i
    obtain ⟨w,rfl⟩ := σ.surjective j
    cases w with
    | inl j =>
      intro _
      rw [← h₁,onE,map_zero,sub_zero]
    | inr j =>
      intro ne
      exfalso
      apply ne
      rw [onE]
      have eq : (fun u : D.V (i+1) => a.e i (u,0) (σ (.inr j))) = 0 := by
        let m := LinearMap.proj (R := ℤ[G]) (φ := fun _ : Fin (K.r (i+1)) => ℤ[G]) (σ (.inr j))
          ∘ₗ (a.e i).toLinearMap ∘ₗ LinearMap.inl ℤ[G] (D.V (i+1)) (C.V i)
        have hm : m = 0 := by
          apply (Pi.basisFun ℤ[G] _).ext
          intro k
          rw [Pi.basisFun_apply]
          change a.e i (Pi.single k 1,0) (σ (.inr j)) = 0
          rw [h₁,Pi.single_eq_of_ne (by simp)]
        exact congrArg DFunLike.coe hm
      rw [show (y - h i z,z) = (y,z) - (h i z,0) by simp,map_sub,Pi.sub_apply]
      exact sub_eq_self.mpr (congrFun eq _)
  obtain ⟨M⟩ := BasedComplex.hasSplit J
  obtain ⟨Q⟩ := BasedComplex.hasPresentation M
  refine ⟨J,⟨a.e,a.basis,db⟩,M,Q,Eq.symm ?_⟩
  refine BasedComplex.ChangeProof (A := K) (C := J) (fun i => (F i).toLinearMap) ?_ ?_ L M P Q
  · intro i x
    change F i (K.d i ((F (i+1)).symm (F (i+1) x))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · exact shearParity (fun i => (F i).toLinearMap) hs

theorem chainHomotopyProof : ChainHomotopy.{u} := by
  intro G _ C D f g H t
  refine ⟨transportTorsion H,transportTorsion ?_⟩
  obtain ⟨h,hh⟩ := H
  refine ⟨fun i => -h i,fun i x => ?_⟩
  rw [hh,LinearMap.neg_apply,LinearMap.neg_apply,map_neg]
  abel

/-- The inverse law needs no separate normalization theorem once addition holds. -/
theorem chainInverseOfComposition (add : ChainComposition.{u}) : ChainInverse.{u} := by
  intro G _ C D f g l r ht
  obtain ⟨t,hg,_⟩ := chainExistenceProof g ⟨f,r,l⟩
  have hi := (chainHomotopyProof _ _ l _).mp (add f g 0 t ht hg)
  rw [add_zero] at hi
  have eq : comp (identity C) (identity C) = identity C := by
    unfold comp identity
    rfl
  have h := add _ _ _ _ hi hi
  rw [eq] at h
  have z : t = 0 := add_left_cancel ((torsionUnique h hi).trans (add_zero t).symm)
  exact z ▸ hg

open P202.Cellular P202.Topology P202Specs.Topology

theorem existenceOfCylinder (cyl : Cylinder.{u}) : Existence.{u} := by
  intro X Y _ _ _ _ _ _ _ _ f b
  have hon : IsCellularOn f.toFun (emptySubcomplex X) := by
    intro n x hx
    simpa using hx.1
  obtain ⟨g,hg,⟨H⟩⟩ := cellularApproximation (emptySubcomplex X) f.toFun hon
  have h : f.toFun.Homotopic g := ⟨H.toHomotopy⟩
  let F : ContinuousMap.HomotopyEquiv X Y :=
    ⟨g,f.invFun,(ContinuousMap.Homotopic.comp (.refl _) h.symm).trans f.left_inv,
      (ContinuousMap.Homotopic.comp h.symm (.refl _)).trans f.right_inv⟩
  obtain ⟨⟨C,D,a,ha⟩,all⟩ := cyl F hg b
  obtain ⟨he,heq⟩ := all a ha
  have iff (t) : SimpleSpec.torsion f.toFun b t ↔ torsion a t :=
    (invarianceProof _ _ h b t).trans (heq t).2.symm
  obtain ⟨t,ht,hu⟩ := chainExistenceProof a he
  exact ⟨t,(iff t).mpr ht, fun s hs => hu s ((iff s).mp hs)⟩

theorem inverseOnComponent (existence : Existence.{u}) (add : Composition.{u})
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (f : ContinuousMap.HomotopyEquiv X Y)
    (b : Y) (h : SimpleSpec.torsion f.toFun b 0) :
    SimpleSpec.torsion f.invFun (f.invFun b) 0 := by
  obtain ⟨finX,finY,conX,conY,_⟩ := id h
  obtain ⟨t,ht,_⟩ := existence f.symm (f.invFun b)
  have w := add f.toFun f.invFun b 0 t h ht
  rw [map_zero,add_zero] at w
  have hi := (invarianceProof _ _ f.left_inv _ _).mp w
  have h2 := add _ _ _ _ _ hi hi
  have uniq := (existence (ContinuousMap.HomotopyEquiv.refl X) (f.invFun b))
  have eq : t + Wh.map ((PointedMap.id (f.invFun b)).induced) t = t :=
    uniq.unique h2 hi
  have idmap : Wh.map ((PointedMap.id (f.invFun b)).induced) t = t := by
    rw [P202.Topology.induced_id,Wh.map_id]
    rfl
  rw [idmap] at eq
  have z : t = 0 := add_left_cancel (eq.trans (add_zero t).symm)
  exact z ▸ ht

open scoped unitInterval
private theorem track {X : Type u} [TopologicalSpace X] {f : C(X,X)}
    (H : ContinuousMap.Homotopy f (ContinuousMap.id X)) (t : I) (x : X) :
    H (t,x) ∈ connectedComponent x := by
  let p : C(I,X) := ⟨fun s => H (s,x),by fun_prop⟩
  have h := p.continuous.mapsTo_connectedComponent 1 (show t ∈ connectedComponent (1 : I) by simp [PreconnectedSpace.connectedComponent_eq_univ])
  have e : p 1 = x := H.map_one_left x
  rw [e] at h
  exact h

private theorem restrictHomotopy {X : Type u} [TopologicalSpace X] {f : C(X,X)}
    (H : ContinuousMap.Homotopy f (ContinuousMap.id X)) {S : Set X}
    {x : X} (hs : S = connectedComponent x) (g : C(S,S))
    (hg : ∀ a, (g a).val = f a.val) : g.Homotopic (ContinuousMap.id S) := by
  have mem (t : I) (a : S) : H (t,a.val) ∈ S := by
    have e : S = connectedComponent a.val :=
      hs.trans (connectedComponent_eq (hs ▸ a.property : a.val ∈ connectedComponent x))
    exact (Set.ext_iff.mp e _).mpr (track H t a.val)
  refine ⟨⟨⟨fun z => ⟨H (z.1,z.2.val),mem _ _⟩,by fun_prop⟩,?_,?_⟩⟩
  · intro a
    exact Subtype.ext ((H.map_zero_left _).trans (hg a).symm)
  · intro a
    exact Subtype.ext (H.map_one_left _)

theorem inverseOfComposition (existence : Existence.{u}) (add : Composition.{u}) :
    Inverse.{u} := by
  intro X Y _ _ _ _ f hf
  obtain ⟨fx,fy,_,hs⟩ := hf
  refine ⟨fy,fx,⟨f.symm,rfl⟩,fun x => ?_⟩
  obtain ⟨A,B,hB,hA,g,b,hg,ht⟩ := hs (f.toFun x)
  letI := KTheoryFoundations.RelativeObstructionStages.subcomplexCWStructure A
  letI := KTheoryFoundations.RelativeObstructionStages.subcomplexCWStructure B
  have cA : ConnectedSpace A := ht.2.2.1
  have aeq : A.carrier = connectedComponent x := by
    apply Set.Subset.antisymm
    · apply (isConnected_iff_connectedSpace.mpr cA).subset_connectedComponent
      rw [hA,hB]
      exact mem_connectedComponent
    · rw [hA,hB]
      exact f.toFun.continuous.mapsTo_connectedComponent x
  obtain ⟨R⟩ := f.right_inv
  obtain ⟨L⟩ := f.left_inv
  have beq : B.carrier = f.invFun ⁻¹' A.carrier := by
    rw [hA,hB]
    ext y
    have e := track R 0 y
    change R.toFun (0,y) ∈ connectedComponent y at e
    rw [R.map_zero_left] at e
    change y ∈ connectedComponent (f.toFun x) ↔
      (f.toFun.comp f.invFun) y ∈ connectedComponent (f.toFun x)
    rw [← connectedComponent_eq_iff_mem,← connectedComponent_eq_iff_mem,← connectedComponent_eq e]
  let k : C(B,A) := ⟨fun y => ⟨f.invFun y.val,show y.val ∈ f.invFun ⁻¹' A.carrier by
    rw [← beq]; exact y.property⟩,by fun_prop⟩
  have l : (k.comp g).Homotopic (ContinuousMap.id A) :=
    restrictHomotopy L aeq _ fun a => congrArg f.invFun (hg a)
  have r : (g.comp k).Homotopic (ContinuousMap.id B) :=
    restrictHomotopy R hB _ fun y => hg (k y)
  let F : ContinuousMap.HomotopyEquiv A B := ⟨g,k,l,r⟩
  exact ⟨B,A,aeq,beq,k,k b,fun _ => rfl,inverseOnComponent existence add F b ht⟩

open private project_succ on_boundary from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_3

/-- Recover the homotopy inverse from the lower left block of a contraction. -/
theorem equivalenceOfCone {f : Map C D} {K : BasedComplex G} (a : Cone f K) :
    Equivalence f := by
  obtain ⟨L⟩ := BasedComplex.hasSplit K
  let s := fun i => (L.lift i).comp (L.project i)
  have hs (i : ℤ) (z : K.V (i+1)) :
      K.d (i+1) (s (i+1) z) + s i (K.d i z) = z := by
    change K.d (i+1) (L.lift _ _) + L.lift i (L.project i (K.bd i z).val) = z
    rw [L.right,project_succ,on_boundary,sub_add_cancel]
  let u := fun i => (a.e (i+1)).symm.toLinearMap ∘ₗ s (i+1) ∘ₗ (a.e i).toLinearMap
  have hu (i : ℤ) (z : D.V (i+1) × C.V i) :
      s (i+1) (a.e i z) = a.e (i+1) (u i z) := by simp [u]
  have eq (i : ℤ) y x :
      (D.d (i+1+1) (u (i+1) (y,x)).1 + f.app (i+1+1) (u (i+1) (y,x)).2,
        -C.d (i+1) (u (i+1) (y,x)).2) + u i (D.d (i+1) y + f.app (i+1) x,-C.d i x) =
        (y,x) := by
    apply (a.e (i+1)).injective
    have e := hs (i+1) (a.e (i+1) (y,x))
    rw [hu,a.boundary,a.boundary,hu] at e
    rw [map_add]
    exact e
  obtain ⟨g,hg⟩ := shiftExists (fun i => D.V i →ₗ[ℤ[G]] C.V i)
    (fun i => LinearMap.snd _ _ _ ∘ₗ u i ∘ₗ LinearMap.inl _ _ _)
  have ge (i : ℤ) y : g (i+1) y = (u i (y,0)).2 := by rw [hg]; rfl
  have gc : ∀ i x, C.d i (g (i+1) x) = g i (D.d i x) := by
    apply succAll
    intro i y
    have e := congrArg Prod.snd (eq i y 0)
    simp only [Prod.snd_add,map_zero,add_zero,neg_zero] at e
    rw [ge,ge]
    exact (neg_add_eq_zero.mp e)
  obtain ⟨k,hk⟩ := shiftExists (fun i => D.V i →ₗ[ℤ[G]] D.V (i+1))
    (fun i => LinearMap.fst _ _ _ ∘ₗ u i ∘ₗ LinearMap.inl _ _ _)
  let h := fun i => -(LinearMap.snd _ _ _ ∘ₗ u i ∘ₗ LinearMap.inr _ _ _)
  refine ⟨⟨g,gc⟩,⟨h,?_⟩,⟨k,?_⟩⟩
  · intro i x
    change x = g _ (f.app _ x) + C.d _ (-(u _ (0,x)).2) + -(u i (0,C.d i x)).2
    have e := congrArg Prod.snd (eq i 0 x)
    rw [map_zero,zero_add,show (f.app (i+1) x,-C.d i x) =
      (f.app (i+1) x,0) - (0,C.d i x) by simp,map_sub] at e
    simp only [Prod.snd_add,Prod.snd_sub] at e
    rw [ge,map_neg]
    exact e.symm.trans (by abel)
  · apply succAll
    intro i y
    have e := congrArg Prod.fst (eq i y 0)
    simp only [Prod.fst_add,map_zero,add_zero,neg_zero] at e
    change y = f.app _ (g _ y) + D.d _ (k _ y) + k _ (D.d _ y)
    rw [ge,hk,hk]
    exact (by rw [add_comm (f.app _ _)]; exact e.symm)

theorem compEquivalence {f : Map C D} {g : Map D E} (hf : Equivalence f)
    (hg : Equivalence g) : Equivalence (comp g f) := by
  obtain ⟨a,⟨p,hp⟩,⟨q,hq⟩⟩ := hf
  obtain ⟨b,⟨r,hr⟩,⟨s,hs⟩⟩ := hg
  refine ⟨comp a b,⟨fun i => p i + a.app (i+1) ∘ₗ r i ∘ₗ f.app i,?_⟩,
    ⟨fun i => s i + g.app (i+1) ∘ₗ q i ∘ₗ b.app i,?_⟩⟩
  · intro i x
    have h := hp i x
    have e := congrArg (a.app (i+1)) (hr i (f.app (i+1) x))
    simp only [identity,comp,LinearMap.id_apply,LinearMap.comp_apply,map_add,f.comm] at h e
    simp only [identity,comp,LinearMap.id_apply,LinearMap.comp_apply,LinearMap.add_apply,
      map_add,a.comm]
    exact h.trans (by rw [e]; abel)
  · intro i x
    have h := hs i x
    have e := congrArg (g.app (i+1)) (hq i (b.app (i+1) x))
    simp only [identity,comp,LinearMap.id_apply,LinearMap.comp_apply,map_add,b.comm] at h e
    simp only [identity,comp,LinearMap.id_apply,LinearMap.comp_apply,LinearMap.add_apply,
      map_add,g.comm]
    exact h.trans (by rw [e]; abel)

theorem torsionExistsIff (f : Map C D) : (∃ t, torsion f t) ↔ Equivalence f := by
  constructor
  · rintro ⟨_,K,a,_⟩
    exact equivalenceOfCone a
  · exact fun h => (chainExistenceProof f h).exists

theorem compositeHasTorsion {f : Map C D} {g : Map D E} {s t : Wh G}
    (hf : torsion f s) (hg : torsion g t) : ∃! u, torsion (comp g f) u :=
  chainExistenceProof _ (compEquivalence ((torsionExistsIff f).mp ⟨s,hf⟩)
    ((torsionExistsIff g).mp ⟨t,hg⟩))


namespace Double
open BasedComplex
open private S_succ read_put from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_3
open private putTotal stack stackMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_4
open private killed from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_2

private theorem negAllowed (G : Type u) [Group G] (n : ℕ) :
    (-1 : FiniteGL ℤ[G] n) ∈ MatrixCriterion.operations G n := by
  classical
  have aux (s : Finset (Fin n)) :
      ∃ U : FiniteGL ℤ[G] n, U ∈ MatrixCriterion.operations G n ∧
        ∀ i j, U.val i j = if j ∈ s then -(1 : Matrix (Fin n) (Fin n) ℤ[G]) i j
          else (1 : Matrix (Fin n) (Fin n) ℤ[G]) i j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,Subgroup.one_mem _,by simp⟩
    | @insert k s hk ih =>
      obtain ⟨U,hU,e⟩ := ih
      refine ⟨U * WhiteheadGroup.signedBasisChange G k (-1,1),Subgroup.mul_mem _ hU
        ((show Subgroup.closure _ ≤ MatrixCriterion.operations G n from le_sup_right) (Subgroup.subset_closure (Or.inl ⟨k,(-1,1),rfl⟩))),?_⟩
      intro i j
      rw [WhiteheadGroup.mul_signedBasisChange_apply,e]
      by_cases h : j = k
      · subst j
        have neg : MonoidAlgebra.single (1 : G) ((↑(-1 : ℤˣ)) : ℤ) = -(1 : ℤ[G]) := by
          change MonoidAlgebra.single (1 : G) (-(1 : ℤ)) = -MonoidAlgebra.single 1 1
          simp
        simp [hk,show MonoidAlgebra.single (1 : G) (1 : ℤ) = 1 from rfl]
      · simp [h]
  obtain ⟨U,h,e⟩ := aux Finset.univ
  have he : U = -1 := Units.ext (Matrix.ext fun i j => by simpa using e i j)
  exact he ▸ h

private theorem zeroOfNegRows {n : ℕ} (U : FiniteGL ℤ[G] n)
    (h : ∀ i, ∃ j, ∀ k, U.val i k = -(Pi.single j 1 : Fin n → ℤ[G]) k) :
    classOf U = 0 := by
  choose permIdx hpermIdx using h
  have inj : Function.Injective permIdx := by
    intro i j eq
    have he : (U.val * U.inv) i i = (U.val * U.inv) j i := by
      simp only [Matrix.mul_apply,hpermIdx,eq]
    rw [U.val_inv,Matrix.one_apply_eq,Matrix.one_apply] at he
    by_contra ne
    simp [Ne.symm ne] at he
  let e := Equiv.ofBijective permIdx ((Finite.injective_iff_bijective).mp inj)
  obtain ⟨_,V,hV,hv⟩ := allowedPerm e (-U.val) (by
    intro i j
    rw [Matrix.neg_apply,hpermIdx,neg_neg]
    rfl)
  change V.val = -U.val at hV
  have eq : (-1) * V = U := Units.ext (by rw [Units.val_mul,hV]; simp)
  have mem : U ∈ MatrixCriterion.operations G n := eq ▸
    Subgroup.mul_mem _ (negAllowed G n) hv
  exact congrArg Additive.ofMul (killed mem)

private abbrev flat (C : Chains G) : Chains G :=
  ⟨C.r,C.bounded,fun _ => 0,fun _ _ => rfl⟩

private def minus (C : Chains G) : SimpleMaps.Map (flat C) (flat C) :=
  ⟨fun _ => -LinearMap.id,by intro i x; change 0 = (-LinearMap.id : C.V i →ₗ[ℤ[G]] C.V i) 0; rw [map_zero]⟩

private theorem minusEquiv (C : Chains G) : SimpleMaps.Equivalence (minus C) := by
  refine ⟨minus C,⟨fun _ => 0,?_⟩,⟨fun _ => 0,?_⟩⟩ <;>
    intros <;> simp [minus,comp,identity]

variable {T : BasedComplex G}
private theorem bdMinus (a : Cone (minus C) T) (i : ℤ) (y : C.V (i+1+1)) (x : C.V (i+1)) :
    T.d (i+1) (a.e (i+1) (y,x)) = a.e i (-x,0) := by
  rw [a.boundary i y x]
  simp [minus,flat]



private theorem pairSplit (a : Cone (minus C) T) :
    ∃ L : T.Split, ∀ (i : ℤ) (y : C.V (i+1)) (x : C.V i),
      L.lift (i+1) (L.project (i+1) (a.e i (y,x))) = a.e (i+1) (0,-y) := by
  obtain ⟨s,hs⟩ := shiftExists (fun i => T.V i →ₗ[ℤ[G]] T.V (i+1))
    (fun i => (a.e (i+1)).toLinearMap ∘ₗ LinearMap.inr _ _ _ ∘ₗ
      (-LinearMap.fst _ _ _) ∘ₗ (a.e i).symm.toLinearMap)
  have se (i : ℤ) (y : C.V (i+1)) (x : C.V i) :
      s (i+1) (a.e i (y,x)) = a.e (i+1) (0,-y) := by
    rw [hs]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rfl
  have ds : ∀ i (x : T.B i), T.d i (s i x.val) = x.val := by
    apply succAll
    rintro i ⟨_,z,rfl⟩
    obtain ⟨⟨y,x⟩,rfl⟩ := (a.e (i+1)).surjective z
    simp only [bdMinus a,se,neg_neg]
  let L : T.Split := ⟨fun i => s i ∘ₗ (T.B i).subtype,ds⟩
  have ss : ∀ i z, s (i+1) (s i z) = 0 := by
    apply succAll
    intro i z
    obtain ⟨⟨y,x⟩,rfl⟩ := (a.e i).surjective z
    rw [se,se,neg_zero,show ((0,0) : C.V (i+1+1+1) × C.V (i+1+1)) = 0 from rfl,map_zero]
  refine ⟨L,fun i y x => ?_⟩
  change s (i+1) (L.project _ _).val = _
  rw [project_succ,map_sub]
  change _ - s (i+1) (s i _) = _
  rw [ss,sub_zero,se]

private theorem singleD (i : ℤ) (x : T.V (i+1)) :
    T.D (Pi.single (i+1) x) = Pi.single i (T.d i x) := by
  funext k
  change T.d k (Pi.single (i+1) x (k+1)) = _
  by_cases h : k = i
  · subst k; rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne (show k+1 ≠ i+1 by omega),Pi.single_eq_of_ne h,map_zero]

private theorem singleS (L : T.Split) (i : ℤ) (x : T.V i) :
    L.S (Pi.single i x) = Pi.single (i+1) (L.lift i (L.project i x)) := by
  funext k
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, k = j+1 := ⟨k-1,by omega⟩
  rw [S_succ]
  by_cases h : j = i
  · subst j; rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne (show j+1 ≠ i+1 by omega),map_zero,map_zero]


private theorem readSingle (T : BasedComplex G) (p : Bool) (i : ℤ)
    (hi : i % 2 = (if p then 1 else 0)) (j : Fin (T.r i)) :
    T.read p (Pi.single i (Pi.single j 1)) =
      Pi.single ((T.order p).symm ⟨⟨i,hi⟩,j⟩) 1 := by
  have e := putSingle T p ((T.order p).symm ⟨⟨i,hi⟩,j⟩)
  rw [Equiv.apply_symm_apply] at e
  exact (congrArg (T.read p) e.symm).trans (read_put _ _)

private theorem negPresentation {n m : ℕ} (e : n = m)
    (U : FiniteGL ℤ[G] n) (M : Matrix (Fin n) (Fin m) ℤ[G]) (h : U.val = square e M)
    (k : ∀ i, ∃ j, ∀ l, M i l = -(Pi.single j 1 : Fin m → ℤ[G]) l) : classOf U = 0 := by
  subst m
  change U.val = M at h
  subst M
  exact zeroOfNegRows U k

private theorem pairZero (a : Cone (minus C) T) :
    ∃ (L : T.Split) (P : Presentation L), value L P = 0 := by
  obtain ⟨L,hL⟩ := pairSplit a
  obtain ⟨P⟩ := hasPresentation L
  refine ⟨L,P,negPresentation P.ranks P.unit _ P.forward ?_⟩
  intro j
  suffices ∃ k, T.read false ((T.D + L.S) (T.put true (Pi.single j 1))) =
      -(Pi.single k 1 : T.Coord false) by
    obtain ⟨k,h⟩ := this
    exact ⟨k, fun l => congrFun h l⟩
  rw [putSingle]
  generalize T.order true j = z
  obtain ⟨⟨i,hi⟩,l⟩ := z
  obtain ⟨i,rfl⟩ : ∃ b : ℤ, i = b+1+1 := ⟨i-2,by omega⟩
  simp only [ite_true] at hi
  obtain ⟨permIdx,hl,hr⟩ := a.basis (i+1)
  obtain ⟨w,rfl⟩ := permIdx.surjective l
  rw [LinearMap.add_apply,singleD,singleS]
  cases w with
  | inl j =>
    obtain ⟨τ,_,ht⟩ := a.basis (i+1+1)
    have hp : (i+1+1+1) % 2 = (if false = true then 1 else 0) := by simp; omega
    rw [← hl,bdMinus a,hL,neg_zero,show (0,0) = (0 : C.V (i+1) × C.V i) from rfl,
      map_zero,Pi.single_zero,zero_add,
      show (0,-(Pi.single j 1 : C.V (i+1+1))) =
        -((0,Pi.single j 1) : C.V (i+1+1+1) × C.V (i+1+1)) by simp,
      map_neg,ht,Pi.single_neg,map_neg,readSingle T false _ hp]
    exact ⟨_,rfl⟩
  | inr j =>
    obtain ⟨τ,ht,_⟩ := a.basis i
    have hp : (i+1) % 2 = (if false = true then 1 else 0) := by simp; omega
    rw [← hr,bdMinus a,hL,neg_zero,
      show (0,0) = (0 : C.V (i+1+1+1) × C.V (i+1+1)) from rfl,
      map_zero,Pi.single_zero,add_zero,
      show (-(Pi.single j 1 : C.V (i+1)),0) =
        -((Pi.single j 1,0) : C.V (i+1) × C.V i) by simp,
      map_neg,ht,Pi.single_neg,map_neg,readSingle T false _ hp]
    exact ⟨_,rfl⟩


private def Standard (inc : Graded A T) (J : Graded B T) : Prop :=
  ∀ i, ∃ e : (Fin (A.r i) ⊕ Fin (B.r i)) ≃ Fin (T.r i),
    (∀ j, inc i (Pi.single j 1) = Pi.single (e (.inl j)) 1) ∧
    (∀ j, J i (Pi.single j 1) = Pi.single (e (.inr j)) 1)

private theorem entry (inc : Graded A T) (p : Bool) (j : Fin (A.size p))
    (l : Fin (T.r (A.order p j).1.val))
    (h : inc _ (Pi.single (A.order p j).2 1) = Pi.single l 1) (k : Fin (T.size p)) :
    parityMat inc p j k = (Pi.single ((T.order p).symm ⟨(A.order p j).1,l⟩) 1 : T.Coord p) k := by
  change T.read p (totalMap inc (A.put p (Pi.single j 1))) k = _
  rw [putSingle]
  have e : totalMap inc (Pi.single (A.order p j).1.val (Pi.single (A.order p j).2 1)) =
      Pi.single (A.order p j).1.val (Pi.single l 1) := by
    funext i
    change inc i _ = _
    rw [LinearMap.proj_apply]
    by_cases hi : i = (A.order p j).1.val
    · subst i; rw [Pi.single_eq_same,Pi.single_eq_same,h]
    rw [Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hi,map_zero]
  rw [e,readSingle _ _ _ (A.order p j).1.property]

private theorem stdStack (inc : Graded A T) (J : Graded B T) (h : Standard inc J)
    (p : Bool) : Allowed (stack (parityMat inc p) (parityMat J p)) := by
  choose e l r using h
  let P := {i : ℤ // i % 2 = (if p then 1 else 0)}
  let perm := finSumFinEquiv.symm.trans ((Equiv.sumCongr (A.order p) (B.order p)).trans
    ((Equiv.sigmaSumDistrib (fun i : P => Fin (A.r i.val)) (fun i => Fin (B.r i.val))).symm.trans
      ((Equiv.sigmaCongrRight fun i : P => e i.val).trans (T.order p).symm)))
  apply allowedPerm perm
  intro i k
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (A.size p) ⊕ Fin (B.size p) ≃ _).surjective i
  unfold stack perm
  simp only [Matrix.submatrix_apply,Equiv.trans_apply,Equiv.symm_apply_apply,id_eq]
  cases j with
  | inl j => exact entry inc p j _ (l _ _) k
  | inr j => exact entry J p j _ (r _ _) k


private theorem parityPost (inc : Graded A T) (F : Graded T T) (p : Bool) :
    parityMat (A := A) (C := T) (fun i => (F i).comp (inc i)) p =
      parityMat inc p * parityMat F p := by
  unfold parityMat
  rw [← LinearMap.toMatrixRight'_comp]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,putTotal]
  rfl

private theorem postStack (inc : Graded A T) (J : Graded B T) (h : Standard inc J)
    (F : Graded T T) (hf : ∀ p, Allowed (parityMat F p)) (p : Bool) :
    Allowed (stack (parityMat (A := A) (C := T) (fun i => (F i).comp (inc i)) p)
      (parityMat (A := B) (C := T) (fun i => (F i).comp (J i)) p)) := by
  rw [parityPost,parityPost,← stackMul]
  have mul {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ[G]) (Y : Matrix (Fin m) (Fin m) ℤ[G])
      (hx : Allowed X) (hy : Allowed Y) : Allowed (X * Y) := by
    obtain ⟨rfl,U,hu,mu⟩ := hx
    obtain ⟨_,V,hv,mv⟩ := hy
    exact ⟨rfl,U*V,by rw [Units.val_mul,hu,hv]; rfl,Subgroup.mul_mem _ mu mv⟩
  exact mul _ _ (stdStack inc J h p) (hf p)

private structure SumData (A B T : BasedComplex G) where
  e : ∀ i, (A.V i × B.V i) ≃ₗ[ℤ[G]] T.V i
  std : ∀ i, ∃ b : (Fin (A.r i) ⊕ Fin (B.r i)) ≃ Fin (T.r i),
    (∀ j, e i (Pi.single j 1,0) = Pi.single (b (.inl j)) 1) ∧
    (∀ j, e i (0,Pi.single j 1) = Pi.single (b (.inr j)) 1)
  bd : ∀ i x y, T.d i (e (i+1) (x,y)) = e i (A.d i x,B.d i y)

private theorem sumExists (A B : BasedComplex G) : ∃ T, Nonempty (SumData A B T) := by
  let r := fun i => A.r i + B.r i
  have b : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0 := by
    obtain ⟨l,h,c⟩ := A.bounded
    obtain ⟨a,k,d⟩ := B.bounded
    refine ⟨min l a,max h k,fun i hi => ?_⟩
    unfold r
    rw [c _ (by omega),d _ (by omega)]
  let e := fun i => joinRows (G := G) (finSumFinEquiv : Fin (A.r i) ⊕ Fin (B.r i) ≃ Fin (r i))
  let d := fun i => (e i).toLinearMap ∘ₗ (A.d i).prodMap (B.d i) ∘ₗ
    (e (i+1)).symm.toLinearMap
  have db (i : ℤ) x y : d i (e (i+1) (x,y)) = e i (A.d i x,B.d i y) := by simp [d]
  have ex : ∀ i, LinearMap.ker (d i) = LinearMap.range (d (i+1)) := by
    intro i
    ext z
    obtain ⟨⟨x,y⟩,rfl⟩ := (e (i+1)).surjective z
    rw [LinearMap.mem_ker,db,map_eq_zero_iff _ (e i).injective,Prod.mk_eq_zero,
      ← LinearMap.mem_ker,← LinearMap.mem_ker,A.exactAt,B.exactAt]
    constructor
    · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
      exact ⟨e _ (a,b),db _ _ _⟩
    · rintro ⟨w,h⟩
      obtain ⟨⟨a,b⟩,rfl⟩ := (e (i+1+1)).surjective w
      rw [db] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((e _).injective h)
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
  exact ⟨ofBounded r b d ex,⟨⟨e,fun _ => ⟨_,joinBasis _⟩,db⟩⟩⟩


private def inclusion (e : ∀ i, (A.V i × B.V i) ≃ₗ[ℤ[G]] T.V i) : Graded A T :=
  fun i => (e i).toLinearMap ∘ₗ LinearMap.inl _ _ _
private def sectionMap (e : ∀ i, (A.V i × B.V i) ≃ₗ[ℤ[G]] T.V i) : Graded B T :=
  fun i => (e i).toLinearMap ∘ₗ LinearMap.inr _ _ _

private theorem addition (e : ∀ i, (A.V i × B.V i) ≃ₗ[ℤ[G]] T.V i)
    (ci : ∀ i x, T.d i (e (i+1) (x,0)) = e i (A.d i x,0))
    (cq : ∀ i x y, ((e i).symm (T.d i (e (i+1) (x,y)))).2 = B.d i y)
    (base : ∀ p, Allowed (stack (parityMat (inclusion e) p) (parityMat (sectionMap e) p)))
    (L : A.Split) (M : T.Split) (R : B.Split)
    (P : Presentation L) (Q : Presentation M) (V : Presentation R) :
    value M Q = value L P + value R V := by
  let extn : Extension A T B := {
    incl := inclusion e
    sec := sectionMap e
    quot := fun i => LinearMap.snd _ _ _ ∘ₗ (e i).symm.toLinearMap
    ret := fun i => LinearMap.fst _ _ _ ∘ₗ (e i).symm.toLinearMap
    ci := ci
    cq := by
      intro i z
      obtain ⟨⟨x,y⟩,rfl⟩ := (e (i+1)).surjective z
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
        LinearMap.snd_apply]
      exact (cq i x y).symm
    ri := by simp [inclusion]
    qi := by simp [inclusion]
    qs := by simp [sectionMap]
    rs := by simp [sectionMap]
    decomp := by
      intro i z
      obtain ⟨⟨x,y⟩,rfl⟩ := (e i).surjective z
      simp [inclusion,sectionMap,← map_add] }
  exact AdditionProof extn base L M R P Q V


private theorem shearedStack (e : ∀ i, (A.V i × B.V i) ≃ₗ[ℤ[G]] T.V i)
    (std : Standard (inclusion e) (sectionMap e))
    (r : Graded A B)
    (u : ∀ i, (A.V i × B.V i) ≃ₗ[ℤ[G]] T.V i)
    (eq : ∀ i x y, u i (x,y) = e i (x,y + r i x))
    (p : Bool) :
    Allowed (stack (parityMat (inclusion u) p) (parityMat (sectionMap u) p)) := by
  let F : Graded T T := fun i => (u i).toLinearMap ∘ₗ (e i).symm.toLinearMap
  have onE (i : ℤ) x y : F i (e i (x,y)) = e i (x,y + r i x) := by simp [F,eq]
  have hf : ∀ i (z : T.V i) j, F i z j ≠ z j → F i (Pi.single j 1) = Pi.single j 1 := by
    intro i z j
    obtain ⟨⟨x,y⟩,rfl⟩ := (e i).surjective z
    obtain ⟨perm,hl,hr⟩ := std i
    change ∀ j, e i (Pi.single j 1,0) = Pi.single (perm (.inl j)) 1 at hl
    change ∀ j, e i (0,Pi.single j 1) = Pi.single (perm (.inr j)) 1 at hr
    obtain ⟨a,rfl⟩ := perm.surjective j
    cases a with
    | inr k =>
      intro _
      rw [← hr,onE,map_zero,add_zero]
    | inl k =>
      intro ne
      exfalso
      apply ne
      have zero : (LinearMap.proj (R := ℤ[G]) (φ := fun _ : Fin (T.r i) => ℤ[G])
          (perm (.inl k))) ∘ₗ sectionMap e i = 0 := by
        apply (Pi.basisFun ℤ[G] _).ext
        intro j
        rw [Pi.basisFun_apply]
        change e i (0,Pi.single j 1) (perm (.inl k)) = 0
        rw [hr,Pi.single_eq_of_ne (by simp)]
      have hz : e i (0,r i x) (perm (.inl k)) = 0 := DFunLike.congr_fun zero _
      rw [onE, show (x,y + r i x) = (x,y) + (0,r i x) by simp,map_add,Pi.add_apply,hz,add_zero]
  have he : inclusion u = (fun i => (F i).comp (inclusion e i)) := by
    funext i
    apply LinearMap.ext
    intro x
    simp [inclusion,F]
  have hj : sectionMap u = (fun i => (F i).comp (sectionMap e i)) := by
    funext i
    apply LinearMap.ext
    intro x
    simp [sectionMap,F]
  rw [he,hj]
  exact postStack _ _ std F (shearParity F hf) p


private def exchange (Y X Z V : Type) : (Y ⊕ X) ⊕ (Z ⊕ V) ≃ (Z ⊕ X) ⊕ (Y ⊕ V) where
  toFun
    | .inl (.inl y) => .inr (.inl y)
    | .inl (.inr x) => .inl (.inr x)
    | .inr (.inl z) => .inl (.inl z)
    | .inr (.inr v) => .inr (.inr v)
  invFun
    | .inl (.inl z) => .inr (.inl z)
    | .inl (.inr x) => .inl (.inr x)
    | .inr (.inl y) => .inl (.inl y)
    | .inr (.inr v) => .inr (.inr v)
  left_inv := by rintro ((_|_)|(_|_)) <;> rfl
  right_inv := by rintro ((_|_)|(_|_)) <;> rfl

variable {f : SimpleMaps.Map C D} {g : SimpleMaps.Map D E}
  {H K : BasedComplex G} (a : Cone f A) (b : Cone g B) (c : Cone (comp g f) H)
  (q : Cone (minus D) K) (S : SumData H K T)

private def reorder (C D E : Chains G) (i : ℤ) :
    ((D.V (i+1) × C.V i) × (E.V (i+1) × D.V i)) ≃ₗ[ℤ[G]]
      ((E.V (i+1) × C.V i) × (D.V (i+1) × D.V i)) where
  toFun p := ((p.2.1,p.1.2),(p.1.1,p.2.2))
  invFun p := ((p.2.1,p.1.2),(p.1.1,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include a b c q S in
private theorem reordered :
    ∃ e : ∀ i, (A.V i × B.V i) ≃ₗ[ℤ[G]] T.V i,
      Standard (inclusion e) (sectionMap e) ∧
      ∀ i y x z v, e (i+1) (a.e i (y,x),b.e i (z,v)) =
        S.e (i+1) (c.e i (z,x),q.e i (y,v)) := by
  obtain ⟨e,he⟩ := shiftExists (fun i => (A.V i × B.V i) ≃ₗ[ℤ[G]] T.V i)
    (fun i => (((a.e i).symm.prodCongr (b.e i).symm).trans (reorder C D E i)).trans
      (((c.e i).prodCongr (q.e i)).trans (S.e (i+1))))
  have formula (i : ℤ) y x z v : e (i+1) (a.e i (y,x),b.e i (z,v)) =
      S.e (i+1) (c.e i (z,x),q.e i (y,v)) := by
    rw [he]
    simp [reorder]
  refine ⟨e,?_,formula⟩
  unfold Standard
  apply succAll
  intro i
  obtain ⟨u,uy,ux⟩ := a.basis i
  obtain ⟨w,wz,wv⟩ := b.basis i
  obtain ⟨r,rz,rx⟩ := c.basis i
  obtain ⟨s,sy,sv⟩ := q.basis i
  obtain ⟨m,ml,mr⟩ := S.std (i+1)
  let idx := (Equiv.sumCongr u.symm w.symm).trans
    ((exchange _ _ _ _).trans ((Equiv.sumCongr r s).trans m))
  refine ⟨idx,?_,?_⟩
  · intro j
    obtain ⟨l,rfl⟩ := u.surjective j
    change e (i+1) (Pi.single (u l) 1,0) = _
    have bz : b.e i (0,0) = 0 := map_zero (b.e i)
    rw [← bz]
    cases l with
    | inl j =>
      rw [← uy,formula,sy,show c.e i (0,0) = 0 from map_zero _,mr]
      simp [idx,exchange]
    | inr j =>
      rw [← ux,formula,rx,show q.e i (0,0) = 0 from map_zero _,ml]
      simp [idx,exchange]
  · intro j
    obtain ⟨l,rfl⟩ := w.surjective j
    change e (i+1) (0,Pi.single (w l) 1) = _
    have az : a.e i (0,0) = 0 := map_zero (a.e i)
    rw [← az]
    cases l with
    | inl j =>
      rw [← wz,formula,rz,show q.e i (0,0) = 0 from map_zero _,ml]
      simp [idx,exchange]
    | inr j =>
      rw [← wv,formula,sv,show c.e i (0,0) = 0 from map_zero _,mr]
      simp [idx,exchange]


private def lowerShear {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module ℤ[G] X] [Module ℤ[G] Y] (r : X →ₗ[ℤ[G]] Y) :
    (X × Y) ≃ₗ[ℤ[G]] (X × Y) where
  toFun p := (p.1,p.2 + r p.1)
  invFun p := (p.1,p.2 - r p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' x y := by simp [add_add_add_comm]
  map_smul' t x := by simp [smul_add]

include a b c q S in
private theorem doubleData :
    ∃ u : ∀ i, (A.V i × B.V i) ≃ₗ[ℤ[G]] T.V i,
      (∀ p, Allowed (stack (parityMat (inclusion u) p) (parityMat (sectionMap u) p))) ∧
      ∀ i y x z v, u (i+1) (a.e i (y,x),b.e i (z,v)) =
        S.e (i+1) (c.e i (z + g.app (i+1) y,x),q.e i (y,v - (D.d i y + f.app i x))) := by
  obtain ⟨e,std,he⟩ := reordered a b c q S
  obtain ⟨r,hr⟩ := shiftExists (fun i => A.V i →ₗ[ℤ[G]] B.V i)
    (fun i => (b.e i).toLinearMap ∘ₗ
      (((g.app (i+1)).comp (LinearMap.fst _ _ _)).prod
        (-(D.d i ∘ₗ LinearMap.fst _ _ _ + f.app i ∘ₗ LinearMap.snd _ _ _))) ∘ₗ
      (a.e i).symm.toLinearMap)
  let u := fun i => (lowerShear (r i)).trans (e i)
  refine ⟨u,shearedStack e std r u (by intros; rfl),?_⟩
  intro i y x z v
  have eq : r (i+1) (a.e i (y,x)) = b.e i (g.app (i+1) y,-(D.d i y + f.app i x)) := by
    rw [hr]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rfl
  change e (i+1) (a.e i (y,x),b.e i (z,v) + r (i+1) (a.e i (y,x))) = _
  rw [eq,← map_add,Prod.mk_add_mk,he,sub_eq_add_neg]


include a b c q S in
private theorem doubleAddition (L : A.Split) (M : T.Split) (R : B.Split)
    (P : Presentation L) (Q : Presentation M) (V : Presentation R) :
    value M Q = value L P + value R V := by
  obtain ⟨u,hbase,hu⟩ := doubleData a b c q S
  have du (i : ℤ) y x z v :
      T.d (i+1) (u (i+1+1) (a.e (i+1) (y,x),b.e (i+1) (z,v))) =
        u (i+1) (a.e i (D.d (i+1) y + f.app (i+1) x - v,-C.d i x),
          B.d (i+1) (b.e (i+1) (z,v))) := by
    rw [hu,S.bd,c.boundary,bdMinus q,b.boundary,hu]
    simp only [comp,LinearMap.comp_apply,map_add,g.comm,map_sub,map_neg,D.dd,f.comm]
    congr 3 <;> abel
  refine addition u ?_ ?_ hbase L M R P Q V
  · apply succAll
    intro i w
    obtain ⟨⟨y,x⟩,rfl⟩ := (a.e (i+1)).surjective w
    have hb : b.e (i+1) (0,0) = 0 := map_zero _
    have eq := du i y x 0 0
    rw [hb,map_zero,sub_zero,← a.boundary] at eq
    exact eq
  · apply succAll
    intro i w t
    obtain ⟨⟨y,x⟩,rfl⟩ := (a.e (i+1)).surjective w
    obtain ⟨⟨z,v⟩,rfl⟩ := (b.e (i+1)).surjective t
    rw [du,LinearEquiv.symm_apply_apply]

theorem formula {s t w : Wh G} (hs : SimpleMaps.torsion f s) (ht : SimpleMaps.torsion g t)
    (hw : SimpleMaps.torsion (comp g f) w) : w = t + s := by
  obtain ⟨A,a,L,P,rfl⟩ := hs
  obtain ⟨B,b,R,V,rfl⟩ := ht
  obtain ⟨H,c,N,W,rfl⟩ := hw
  obtain ⟨K,⟨q⟩⟩ := coneExists (minusEquiv D)
  obtain ⟨J,Z,hz⟩ := pairZero q
  obtain ⟨T,⟨S⟩⟩ := sumExists H K
  obtain ⟨M⟩ := hasSplit T
  obtain ⟨Q⟩ := hasPresentation M
  have eq := doubleAddition a b c q S L M R P Q V
  have eq' := addition S.e
    (by intro i x; rw [S.bd,map_zero])
    (by intro i x y; rw [S.bd,LinearEquiv.symm_apply_apply])
    (stdStack _ _ S.std) N M J W Q Z
  rw [hz,add_zero] at eq'
  exact eq'.symm.trans (eq.trans (add_comm _ _))

end Double

theorem chainCompositionProof : ChainComposition.{u} := by
  intro G _ C D E f g s t hs ht
  obtain ⟨w,hw,_⟩ := compositeHasTorsion hs ht
  exact (Double.formula hs ht hw) ▸ hw

theorem chainInverseProof : ChainInverse.{u} :=
  chainInverseOfComposition chainCompositionProof


namespace GeometryRows
open DeckSpec JointTopology.CellChains JointTopology.Homotopy
open KTheoryFoundations.EquivariantPrismChainsSpec
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {b : Z} {A : Subcomplex X}
    {ω : ∀ n, DiskOrientation.{u} n} {l : Choices p b A}
    [CWStructure (DeckSpec.Space p b)]

variable {U V : Chains (Pi1 Z b)} {P : Frame p b A ω l}
    {q : C(Y,Z)} {B : Subcomplex Y} {k : Choices q b B}
    [CWStructure (DeckSpec.Space q b)] {R : Frame q b B ω k}

private theorem rowIndex {n m : ℕ}
    (F : (Fin m → ℤ[Pi1 Z b]) ≃ₗ[ℤ[Pi1 Z b]] Rows b A n)
    (h : ∀ i, ∃ j, F (Pi.single i 1) = Finsupp.single j 1) :
    ∃ e : Fin m ≃ RelCell A n, ∀ x i, F x (e i) = x i := by
  classical
  choose t ht using h
  have inj : Function.Injective t := by
    intro i j eq
    have e := F.injective ((ht i).trans (by rw [eq,ht]))
    by_contra ne
    have g := congrFun e i
    simp [Pi.single_eq_of_ne ne] at g
  have sur : Function.Surjective t := by
    intro c
    by_contra hc
    have z : (Finsupp.lapply c).comp F.toLinearMap = (0 : _ →ₗ[ℤ[Pi1 Z b]] ℤ[Pi1 Z b]) := by
      apply (Pi.basisFun ℤ[Pi1 Z b] _).ext
      intro j
      have ne : t j ≠ c := fun eq => hc ⟨j,eq⟩
      simp [ht,ne]
    obtain ⟨x,hx⟩ := F.surjective (Finsupp.single c 1)
    have e : F x c = 0 := DFunLike.congr_fun z x
    simp [hx] at e
  refine ⟨Equiv.ofBijective t ⟨inj,sur⟩,fun x i => ?_⟩
  have eq : (Finsupp.lapply (t i)).comp F.toLinearMap = LinearMap.proj i := by
    apply (Pi.basisFun ℤ[Pi1 Z b] _).ext
    intro j
    simp [ht,Finsupp.single_apply,Pi.single_apply,inj.eq_iff,eq_comm]
  exact DFunLike.congr_fun eq x

theorem toPresents {T : BasedComplex (Pi1 Z b)} (P : Frame p b A ω l)
    (hn : ∀ i, i < 0 → T.r i = 0)
    (F : ∀ n : ℕ, T.V n ≃ₗ[ℤ[Pi1 Z b]] Rows b A n)
    (base : ∀ (n : ℕ) i, ∃ j, F n (Pi.single i 1) = Finsupp.single j 1)
    (bd : ∀ (n : ℕ) x, F n (T.d n x) = P.diff n (F (n+1) x)) :
    SimpleSpec.Presents A p b T := by
  choose e he using fun n => rowIndex (F n) (base n)
  refine ⟨hn,ω,l,‹CWStructure (DeckSpec.Space p b)›,P,e,fun _ _ => 1,?_⟩
  intro n i j
  have eq : F (n+1) (Pi.single i 1) = Finsupp.single (e (n+1) i) 1 := by
    classical
    ext1 k
    obtain ⟨a,rfl⟩ := (e (n+1)).surjective k
    simp [he,Pi.single_apply,Finsupp.single_apply,eq_comm]
  rw [← he n (T.d n (Pi.single i 1)) j,bd,eq]
  simp

variable {W : Type u} [TopologicalSpace W] [CWStructure W] {w : C(W,Z)}
  {J : Subcomplex W} {s : Choices w b J} [CWStructure (DeckSpec.Space w b)]

set_option maxHeartbeats 3000000 in
theorem conePresents (e : Enumeration P U) (d : Enumeration R V)
    (Q : Frame w b J ω s)
    (m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Z b]] Rows b B n)
    (a : SimpleMaps.Map U V)
    (ha : ∀ (n : ℕ) i j, a.app n (Pi.single i 1) j =
      m n (Finsupp.single (e.index n i) 1) (d.index n j))
    (t : ∀ n, RelCell B n → RelCell J n)
    (r : ∀ n, RelCell A n → RelCell J (n+1))
    (E₀ : Rows b B 0 ≃ₗ[ℤ[Pi1 Z b]] Rows b J 0)
    (E : ∀ n, (Rows b B (n+1) × Rows b A n) ≃ₗ[ℤ[Pi1 Z b]] Rows b J (n+1))
    (h₀ : ∀ c, E₀ (Finsupp.single c 1) = Finsupp.single (t 0 c) 1)
    (ht : ∀ n c, E n (Finsupp.single c 1,0) = Finsupp.single (t (n+1) c) 1)
    (hr : ∀ n c, E n (0,Finsupp.single c 1) = Finsupp.single (r n c) 1)
    (d₀ : ∀ y x, E₀.symm (Q.diff 0 (E 0 (y,x))) = R.diff 0 y + m 0 x)
    (ds : ∀ n y x, (E n).symm (Q.diff (n+1) (E (n+1) (y,x))) =
      (R.diff (n+1) y + m (n+1) x,-P.diff n x))
    {T : BasedComplex (Pi1 Z b)} (c : Cone a T) : SimpleSpec.Presents J w b T := by
  have neg (i : ℤ) (hi : i < 0) : T.r i = 0 := by
    obtain ⟨i,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
    obtain ⟨perm,_⟩ := c.basis i
    have he := Fintype.card_congr perm
    simp [d.negative _ hi,e.negative i (by omega)] at he
    exact he.symm
  letI : IsEmpty (Fin (U.r (-1))) := by rw [e.negative _ (by omega)]; infer_instance
  letI : Unique (U.V (-1)) := inferInstanceAs (Unique (Fin (U.r (-1)) → ℤ[Pi1 Z b]))
  let Z₀ : T.V 0 ≃ₗ[ℤ[Pi1 Z b]] V.V 0 :=
    (c.e (-1)).symm.trans LinearEquiv.prodUnique
  let F : ∀ n : ℕ, T.V n ≃ₗ[ℤ[Pi1 Z b]] Rows b J n
    | 0 => (Z₀.trans (readRows (d.index 0)).symm).trans E₀
    | n+1 => ((c.e n).symm.trans (((readRows (d.index (n+1))).symm).prodCongr
        (readRows (e.index n)).symm)).trans (E n)
  have hz (y : V.V 0) (x : U.V (-1)) :
      F 0 (c.e (-1) (y,x)) = E₀ ((readRows (d.index 0)).symm y) := by
    change E₀ ((readRows (d.index 0)).symm ((c.e (-1)).symm (c.e (-1) (y,x))).1) = _
    rw [LinearEquiv.symm_apply_apply]
  have he (n : ℕ) y x : F (n+1) (c.e n (y,x)) =
      E n ((readRows (d.index (n+1))).symm y,(readRows (e.index n)).symm x) := by
    simp [F]
  apply toPresents Q neg F
  · rintro (_|n) j
    · obtain ⟨perm,hl,_⟩ := c.basis (-1)
      obtain ⟨i,rfl⟩ := perm.surjective j
      cases i with
      | inl i => erw [← hl,hz,writeSingle,h₀]; exact ⟨_,rfl⟩
      | inr i => exact isEmptyElim i
    · obtain ⟨perm,hl,hk⟩ := c.basis n
      obtain ⟨i,rfl⟩ := perm.surjective j
      cases i with
      | inl i => erw [← hl,he,writeSingle,map_zero,ht]; exact ⟨_,rfl⟩
      | inr i => erw [← hk,he,writeSingle,map_zero,hr]; exact ⟨_,rfl⟩
  · intro n v
    obtain ⟨⟨y,x⟩,rfl⟩ := (c.e n).surjective v
    obtain ⟨y,rfl⟩ := (readRows (b := b) (d.index (n+1))).surjective y
    obtain ⟨x,rfl⟩ := (readRows (b := b) (e.index n)).surjective x
    rw [he,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    cases n with
    | zero =>
      erw [c.boundary (-1),hz,enumBoundary d 0,enumApp e d m a ha 0,← map_add,
        LinearEquiv.symm_apply_apply,← d₀,LinearEquiv.apply_symm_apply]
    | succ n =>
      erw [c.boundary n,he,enumBoundary d (n+1),enumApp e d m a ha (n+1),
        enumBoundary e n,← map_add,LinearEquiv.symm_apply_apply,map_neg,
        LinearEquiv.symm_apply_apply,← ds,LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 2000000 in
theorem compatibleLift [ConnectedSpace Y] [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (f : C(X,Y)) (hf : IsCellular f) (b : Y) :
    ∃ (U V : Chains (Pi1 Y b)) (a : SimpleMaps.Map U V), lifted f b a ∧
      ∀ {T : BasedComplex (Pi1 Y b)}, Cone a T →
        letI := MappingCylinder.Cells.cwStructure f hf
        SimpleSpec.Presents (MappingCylinder.bottomSubcomplex f hf) (MappingCylinder.retract f) b T := by
  have hp := ((Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨ω,hω⟩ := DeckChains.coneCoordinates.{u}
  let A := emptySubcomplex X
  let B := emptySubcomplex Y
  obtain ⟨W,l,⟨P⟩⟩ := frameExists f b A hp ω
  obtain ⟨W',k,⟨R⟩⟩ := frameExists (ContinuousMap.id Y) b B hp ω
  obtain ⟨U,⟨e⟩⟩ := enumerate P
  obtain ⟨V,⟨d⟩⟩ := enumerate R
  letI : CWStructure (DeckSpec.Space ((ContinuousMap.id Y).comp f) b) := W
  obtain ⟨cw,s,Q,t,r,m,E₀,E,hm,_,_,_,_,h₀,ht,hr,d₀,ds⟩ := hω f hf (ContinuousMap.id Y) b A B hp
    emptySubcomplex_carrier emptySubcomplex_carrier l k P R
  obtain ⟨a,ha⟩ := enumerateMap e d m hm.2
  refine ⟨U,V,a,⟨A,B,emptySubcomplex_carrier,emptySubcomplex_carrier,ω,l,k,W,W',P,R,e,d,m,hm,ha⟩,?_⟩
  intro T c
  letI := MappingCylinder.Cells.cwStructure f hf
  exact conePresents e d Q m a ha t r E₀ E h₀ ht hr d₀ ds c



open CategoryTheory JointTopology.CellComparison P202Specs.RelativeSingularChains
open MappingCylinder

theorem inducedComposite {Q : Frame w b J ω s} {f : C(X,Y)} {g : C(Y,W)}
    {m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Z b]] Rows b B n}
    {h : ∀ n, Rows b B n →ₗ[ℤ[Pi1 Z b]] Rows b J n}
    (hm : inducedRows P R f m) (hh : inducedRows R Q g h) :
    inducedRows P Q (g.comp f) (fun n => (h n).comp (m n)) := by
  obtain ⟨⟨F,hF,ef,eqf⟩,df⟩ := hm
  obtain ⟨⟨H,hH,eh,eqh⟩,dh⟩ := hh
  have st : Set.MapsTo (H.comp F).map P.B.carrier Q.B.carrier := hH.comp hF
  refine ⟨⟨H.comp F,st,?_,?_⟩,?_⟩
  · intro x
    change (H.map (F.map x)).val = _
    rw [eh,ef]
    rfl
  · intro n x
    have eq : layerPush P.B Q.B (H.comp F) st n =
        layerPush P.B R.B F hF n ≫ layerPush R.B Q.B H hH n := by
      unfold layerPush
      rw [← Functor.map_comp]
      exact congrArg _ (PairMap.ext _ _ (by ext; rfl))
    erw [LinearMap.comp_apply,eqf,eqh,eq]
    rfl
  · intro n x
    simp only [LinearMap.comp_apply,dh,df]

theorem compositeEntries {Q : Frame w b J ω s} {L : Chains (Pi1 Z b)}
    (e : Enumeration P U) (d : Enumeration R V) (j : Enumeration Q L)
    (m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Z b]] Rows b B n)
    (h : ∀ n, Rows b B n →ₗ[ℤ[Pi1 Z b]] Rows b J n)
    (a : SimpleMaps.Map U V) (c : SimpleMaps.Map V L)
    (ha : ∀ (n : ℕ) i j, a.app n (Pi.single i 1) j =
      m n (Finsupp.single (e.index n i) 1) (d.index n j))
    (hc : ∀ (n : ℕ) i k, c.app n (Pi.single i 1) k =
      h n (Finsupp.single (d.index n i) 1) (j.index n k)) :
    ∀ (n : ℕ) i k, (comp c a).app n (Pi.single i 1) k =
      ((h n).comp (m n)) (Finsupp.single (e.index n i) 1) (j.index n k) := by
  intro n i k
  change c.app n (a.app n (Pi.single i 1)) k = _
  rw [← readRows_single (b := b) (e.index n) i,enumApp e d m a ha,enumApp d j h c hc]
  rfl

set_option maxHeartbeats 4000000 in
theorem compatibleComposite [CWStructure Z] [ConnectedSpace Z]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)] [Finite (Σ n, Cell Z n)]
    (f : C(X,Y)) (hf : IsCellular f) (g : C(Y,Z)) (hg : IsCellular g) (z : Z) :
    ∃ (U V L : Chains (Pi1 Z z)) (a : SimpleMaps.Map U V) (c : SimpleMaps.Map V L),
      lifted g z c ∧ lifted (g.comp f) z (comp c a) ∧
      ∀ {T : BasedComplex (Pi1 Z z)}, Cone a T →
        letI := Cells.cwStructure f hf
        SimpleSpec.Presents (bottomSubcomplex f hf) (g.comp (retract f)) z T := by
  have hp := ((Covering.cw Z).2.2.2 z).2.1.1
  obtain ⟨ω,hω⟩ := DeckChains.coneCoordinates.{u}
  let A := emptySubcomplex X
  let B := emptySubcomplex Y
  let J := emptySubcomplex Z
  obtain ⟨W₁,l,⟨P⟩⟩ := frameExists (g.comp f) z A hp ω
  obtain ⟨W₂,k,⟨R⟩⟩ := frameExists g z B hp ω
  obtain ⟨W₃,s,⟨Q⟩⟩ := frameExists (ContinuousMap.id Z) z J hp ω
  obtain ⟨U,⟨e⟩⟩ := enumerate P
  obtain ⟨V,⟨d⟩⟩ := enumerate R
  obtain ⟨L,⟨j⟩⟩ := enumerate Q
  obtain ⟨cw,_,M,t,r,m,E₀,E,hm,_,_,_,_,h₀,ht,hr,d₀,ds⟩ := hω f hf g z A B hp
    emptySubcomplex_carrier emptySubcomplex_carrier l k P R
  letI : CWStructure (DeckSpec.Space ((ContinuousMap.id Z).comp g) z) := W₂
  obtain ⟨_,_,_,_,_,h,_,_,hh,_⟩ := hω g hg (ContinuousMap.id Z) z B J hp
    emptySubcomplex_carrier emptySubcomplex_carrier k s R Q
  obtain ⟨a,ha⟩ := enumerateMap e d m hm.2
  obtain ⟨c,hc⟩ := enumerateMap d j h hh.2
  refine ⟨U,V,L,a,c,
    ⟨B,J,emptySubcomplex_carrier,emptySubcomplex_carrier,ω,k,s,W₂,W₃,R,Q,d,j,h,hh,hc⟩,
    ⟨A,J,emptySubcomplex_carrier,emptySubcomplex_carrier,ω,l,s,W₁,W₃,P,Q,e,j,
      fun n => (h n).comp (m n),inducedComposite hm hh,compositeEntries e d j m h a c ha hc⟩,?_⟩
  intro T cone
  letI := Cells.cwStructure f hf
  exact conePresents e d M m a ha t r E₀ E h₀ ht hr d₀ ds cone


end GeometryRows

theorem leftCancelEquivalence (a : Map C D) (c : Map D E) (hc : Equivalence c)
    (hca : Equivalence (comp c a)) : Equivalence a := by
  obtain ⟨r,hl,hr⟩ := hc
  obtain ⟨t,ht,_⟩ := chainExistenceProof _ (compEquivalence hca
    (show Equivalence r from ⟨c,hr,hl⟩))
  have h : Homotopic (comp r (comp c a)) a := by
    obtain ⟨k,hk⟩ := hl
    refine ⟨fun i => (k i).comp (a.app i),?_⟩
    intro i x
    simpa only [identity,comp,LinearMap.id_apply,LinearMap.comp_apply,a.comm]
      using hk i (a.app (i+1) x)
  exact (torsionExistsIff a).mp ⟨t,(chainHomotopyProof _ _ h t).mp ht⟩

open MappingCylinder

/-- With coefficients already pulled to Z, the first summand can be computed
on the relative complex for f. No chosen lifts need to agree in advance. -/
theorem compositionOverTarget (cyl : Cylinder.{u})
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] [CWStructure Z]
    [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)] [Finite (Σ n, Cell Z n)]
    (f : ContinuousMap.HomotopyEquiv X Y) (hf : IsCellular f.toFun)
    (g : ContinuousMap.HomotopyEquiv Y Z) (hg : IsCellular g.toFun)
    (z : Z) (t : Wh (Pi1 Z z)) (ht : SimpleSpec.torsion g.toFun z t) :
    letI := Cells.cwStructure f.toFun hf
    ∃ s, SimpleSpec.relative (bottomSubcomplex f.toFun hf) (g.toFun.comp (retract f.toFun)) z s ∧
      SimpleSpec.torsion (g.toFun.comp f.toFun) z (t+s) := by
  obtain ⟨U,V,L,a,c,hc,hca,ha⟩ :=
    GeometryRows.compatibleComposite f.toFun hf g.toFun hg z
  have hfg : IsCellular (f.trans g).toFun := by
    intro n x hx
    exact hg n (hf n hx)
  obtain ⟨ec,tc⟩ := (cyl g hg z).2 c hc
  obtain ⟨eca,tca⟩ := (cyl (f.trans g) hfg z).2 _ hca
  obtain ⟨s,hs,_⟩ := chainExistenceProof a (leftCancelEquivalence a c ec eca)
  refine ⟨s,?_,(tca _).2.mp (chainCompositionProof a c _ _ hs ((tc _).2.mpr ht))⟩
  obtain ⟨T,k,L',P,eq⟩ := hs
  exact ⟨T,ha k,L',P,eq⟩
end IndexGeometry.TOP08.SimpleMaps
noncomputable section
namespace IndexGeometry.TOP08.SimpleMaps
open KTheoryFoundations
open scoped MonoidAlgebra
universe u

namespace Transport
open BasedComplex
open private PairData PairData.mk PairData.rank PairData.present PairData.xz PairData.dz PairData.ex PairData.de PairData.ed pairData comparePair dm putD from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_4
variable {G H : Type u} [Group G] [Group H]
local notation "ρ" => MonoidAlgebra.mapDomainRingHom ℤ

def mono {n m : ℕ} (e : Fin n ≃ Fin m) (w : Fin n → Weight H) :
    Matrix (Fin n) (Fin m) ℤ[H] :=
  Matrix.of fun i j => if j = e i then unit (w i) else 0

theorem monoAllowed {n m : ℕ} (e : Fin n ≃ Fin m) (w : Fin n → Weight H) :
    Allowed (mono e w) := by
  classical
  obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
  let X : Matrix (Fin n) (Fin n) ℤ[H] := Matrix.of fun i j => if j = e i then 1 else 0
  obtain ⟨_,U,hU,hu⟩ := allowedPerm e X (by intros; simp [X,Pi.single_apply])
  change U.val = X at hU
  have aux (s : Finset (Fin n)) : ∃ V : FiniteGL ℤ[H] n, V ∈ MatrixCriterion.operations H n ∧
      ∀ i j, V.val i j = if j ∈ s then mono e w i j else X i j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨U,hu,by simp [hU]⟩
    | @insert j s hj ih =>
      obtain ⟨V,hv,h⟩ := ih
      refine ⟨V * WhiteheadGroup.signedBasisChange H j (w (e.symm j)),Subgroup.mul_mem _ hv
        ((show Subgroup.closure _ ≤ MatrixCriterion.operations H n from le_sup_right)
          (Subgroup.subset_closure (Or.inl ⟨_,_,rfl⟩))),?_⟩
      intro i k
      rw [WhiteheadGroup.mul_signedBasisChange_apply,h]
      by_cases hk : k = j
      · subst k
        by_cases hi : j = e i
        · subst j; simp [hj,mono,X,unit]
        · simp [hj,mono,X,hi]
      · simp [hk]
  obtain ⟨V,hv,h⟩ := aux Finset.univ
  refine ⟨rfl,V,?_,hv⟩
  change V.val = mono e w
  exact Matrix.ext fun i j => by simpa using h i j

private theorem mapPair (φ : G →* H) {n m : ℕ}
    {X D : Matrix (Fin n) (Fin m) ℤ[G]} {Y E : Matrix (Fin m) (Fin n) ℤ[G]} {t : Wh G}
    (a : PairData X D Y E t) :
    PairData (X.map (ρ φ)) (D.map (ρ φ)) (Y.map (ρ φ)) (E.map (ρ φ)) (Wh.map φ t) := by
  obtain rfl := PairData.rank a
  obtain ⟨U,h,rfl⟩ := PairData.present a
  change U.val = X at h
  subst X
  have ma (A B : Matrix (Fin n) (Fin n) ℤ[G]) : (A+B).map (ρ φ) = A.map (ρ φ) + B.map (ρ φ) := Matrix.ext fun i j => map_add (ρ φ) (A i j) (B i j)
  refine PairData.mk rfl ⟨FiniteGL.map (ρ φ) n U,rfl,?_⟩ ?_ ?_ ?_ ?_ ?_
  · unfold classOf
    rw [Wh.map_ofStable,StableGL.map_ofFinite]
  · simpa using congrArg (fun M => M.map (ρ φ)) (PairData.xz a)
  · simpa [ma] using congrArg (fun M => M.map (ρ φ)) (PairData.dz a)
  · simpa [ma] using congrArg (fun M => M.map (ρ φ)) (PairData.ex a)
  · simpa using congrArg (fun M => M.map (ρ φ)) (PairData.de a)
  · simpa using congrArg (fun M => M.map (ρ φ)) (PairData.ed a)

variable {K : BasedComplex G} {J : BasedComplex H}

structure Change (φ : G →* H) (K : BasedComplex G) (J : BasedComplex H) where
  idx : ∀ i, Fin (K.r i) ≃ Fin (J.r i)
  w : ∀ i, Fin (K.r i) → Weight H
  bd : ∀ i j k,
    unit (w (i+1) j) * J.d i (Pi.single (idx (i+1) j) 1) (idx i k) =
      ρ φ (K.d i (Pi.single j 1) k) * unit (w i k)

variable {φ : G →* H} (a : Change φ K J)

def Change.perm (p : Bool) : Fin (K.size p) ≃ Fin (J.size p) :=
  (K.order p).trans ((Equiv.sigmaCongrRight fun i : {i : ℤ // i % 2 = (if p then 1 else 0)}
    => a.idx i.val).trans (J.order p).symm)

def Change.wt (p : Bool) (j : Fin (K.size p)) := a.w (K.order p j).1.val (K.order p j).2

theorem Change.entry (p : Bool) (j : Fin (K.size p)) (k : Fin (K.size (!p))) :
    unit (a.wt p j) * dm J p (a.perm p j) (a.perm (!p) k) =
      ρ φ (dm K p j k) * unit (a.wt (!p) k) := by
  have eq (p : Bool) (j : Fin (K.size p)) : J.order p (a.perm p j) =
      ⟨(K.order p j).1,a.idx _ (K.order p j).2⟩ := (J.order p).apply_symm_apply _
  have ent {L : Type u} [Group L] (B : BasedComplex L) (i : Fin (B.size p)) (l : Fin (B.size (!p))) :
      dm B p i l = B.d (B.order (!p) l).1.val
        (B.put p (Pi.single i 1) ((B.order (!p) l).1.val+1)) (B.order (!p) l).2 := rfl
  rw [ent,ent,putSingle,putSingle,eq,eq]
  unfold Change.wt
  generalize K.order p j = x
  generalize K.order (!p) k = y
  obtain ⟨⟨i,hi⟩,j⟩ := x
  obtain ⟨⟨l,hl⟩,k⟩ := y
  dsimp only
  by_cases e : l+1 = i
  · subst i
    rw [Pi.single_eq_same,Pi.single_eq_same]
    exact a.bd l j k
  rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,map_zero,map_zero]; simp


theorem Change.comm (p : Bool) :
    mono (a.perm p) (a.wt p) * dm J p =
      (dm K p).map (ρ φ) * mono (a.perm (!p)) (a.wt (!p)) := by
  apply Matrix.ext
  intro j l
  obtain ⟨k,rfl⟩ := (a.perm (!p)).surjective l
  simp [Matrix.mul_apply,mono,ite_mul,mul_ite,a.entry]

include a in
theorem Change.value_eq (L : K.Split) (P : Presentation L) (M : J.Split) (Q : Presentation M) :
    Wh.map φ (value L P) = value M Q :=
  comparePair (mapPair φ (pairData L P)) (pairData M Q)
    (monoAllowed (a.perm true) (a.wt true)) (monoAllowed (a.perm false) (a.wt false))
    (a.comm true) (a.comm false)

end Transport


open P202.Cellular P202Specs.Topology P202.Topology
open JointTopology.Homotopy JointTopology.CellComparison JointTopology.CellChains
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open CategoryTheory DeckSpec SubgroupCover

namespace Transport
local notation "ρ" => MonoidAlgebra.mapDomainRingHom ℤ
variable {X Y Z : Type u} [TopologicalSpace X] [CWStructure X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : C(X,Y)} {q : C(X,Z)} {b : Y} {c : Z}
    {A : Subcomplex X} {ω η : ∀ n, DiskOrientation.{u} n}
    {l : Choices p b A} {k : Choices q c A}

variable {φ : Pi1 Y b →* Pi1 Z c}
section
variable [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q c)]
    (P : Frame p b A ω l) (Q : Frame q c A η k)
    (F : Over p q b c φ)

set_option backward.isDefEq.respectTransparency false in
theorem pushCoordinates (w : ∀ n, RelCell A n → Weight (Pi1 Z c))
    (hw : ∀ n i, Q.coord n (push P Q F n ((P.coord n).symm (Finsupp.single i 1))) =
      Finsupp.single i (unit (w n i))) (n : ℕ) (x : Rows b A n) (j : RelCell A n) :
    Q.coord n (push P Q F n ((P.coord n).symm x)) j =
      ρ φ (x j) * unit (w n j) := by
  classical
  let T : Rows b A n →+ Rows c A n :=
    (Q.coord n).toAddMonoidHom.comp
      ((push P Q F n).hom.toAddMonoidHom.comp (P.coord n).symm.toAddMonoidHom)
  have equiv (g : Pi1 Y b) (y : Rows b A n) :
      T (MonoidAlgebra.single g (1 : ℤ) • y) =
        MonoidAlgebra.single (φ g) (1 : ℤ) • T y := by
    obtain ⟨z,rfl⟩ := (P.coord n).surjective y
    rw [← P.equivariant]
    change Q.coord n (push P Q F n ((P.coord n).symm _)) =
      _ • Q.coord n (push P Q F n ((P.coord n).symm _))
    rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,← Q.equivariant]
    exact congrArg (Q.coord n)
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (pushEquiv P Q F n g)) z)
  change T x j = _
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy,add_mul]
  | single i r =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [Finsupp.single_add,map_add,Finsupp.add_apply,hx,hy,add_mul]
    | single g z =>
      have eq : Finsupp.single i (MonoidAlgebra.single g z) =
          z • MonoidAlgebra.single g (1 : ℤ) • (Finsupp.single i 1 : Rows b A n) := by
        rw [Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.smul_single,
          MonoidAlgebra.smul_single',mul_one]
      have he : T (Finsupp.single i 1) = _ := hw n i
      rw [eq,map_zsmul,equiv,he,Finsupp.smul_apply,Finsupp.smul_apply,
        Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,map_zsmul,map_mul,
        show ρ φ (MonoidAlgebra.single g 1) = MonoidAlgebra.single (φ g) 1 from MonoidAlgebra.mapDomain_single]
      by_cases h : i = j
      · subst i; rw [Finsupp.single_eq_same,Finsupp.single_eq_same,map_one,mul_one,smul_mul_assoc]
      · simp [h]


include F in
set_option backward.isDefEq.respectTransparency false in
theorem diffWeights (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Z c)))) :
    ∃ w : ∀ n, RelCell A n → Weight (Pi1 Z c), ∀ n i j,
      unit (w (n+1) i) * Q.diff n (Finsupp.single i 1) j =
        ρ φ (P.diff n (Finsupp.single i 1) j) * unit (w n j) := by
  choose w hw using generator P Q F hp
  refine ⟨w,fun n i j => ?_⟩
  have eq := pushCoordinates P Q F w hw n (P.diff n (Finsupp.single i 1)) j
  let x := (P.coord (n+1)).symm (Finsupp.single i 1)
  have h : P.diff n (Finsupp.single i 1) =
      P.coord n (boundary P.B ℤ ℤ n x) := by
    rw [← P.boundary_eq]
    simp [x]
  have bd : push P Q F n (boundary P.B ℤ ℤ n x) =
      boundary Q.B ℤ ℤ n (push P Q F (n+1) x) :=
    (DeckChains.Sweep.top_boundary (chainMapOf P.B Q.B ℤ ℤ (Over.cell P Q F)
      (Over.stable P Q F)) n x).symm
  refine Eq.trans ?_ eq
  rw [h,AddEquiv.symm_apply_apply,bd,← Q.boundary_eq]
  unfold x
  rw [hw,show (Finsupp.single i (unit (w (n+1) i)) : Rows c A (n+1)) =
    unit (w (n+1) i) • Finsupp.single i 1 by rw [Finsupp.smul_single,smul_eq_mul,mul_one],
    map_smul,Finsupp.smul_apply,smul_eq_mul]


def adjust {H : Type u} (s t : ℤˣ) (w : Weight H) : Weight H :=
  (s*t⁻¹*w.1,w.2)

theorem adjust_unit {H : Type u} [Group H] (s t : ℤˣ) (w : Weight H) :
    unit (adjust s t w) = ((s*t⁻¹ : ℤˣ) : ℤ) • unit w := by
  unfold unit adjust
  rw [MonoidAlgebra.smul_single']
  rfl

theorem adjust_eq {G H : Type u} [Group G] [Group H] (φ : G →* H) (s t l r : ℤˣ)
    (u v : Weight H) (x : ℤ[G]) (y : ℤ[H])
    (h : unit u * y = ρ φ x * unit v) :
    unit (adjust s t u) * ((↑(r⁻¹) : ℤ) • ((↑t : ℤ) • y)) =
      ρ φ ((↑(l⁻¹) : ℤ) • ((↑s : ℤ) • x)) * unit (adjust l r v) := by
  rw [adjust_unit,adjust_unit,map_zsmul,map_zsmul,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,h,smul_mul_assoc,smul_mul_assoc,mul_smul_comm]
  simp only [smul_smul,← Units.val_mul]
  have eq : s*t⁻¹*(r⁻¹*t) = l⁻¹*(s*(l*r⁻¹)) := by
    rw [mul_comm (r⁻¹),← mul_assoc,mul_assoc s,inv_mul_cancel,mul_one]
    rw [← mul_assoc s,mul_comm s l,mul_assoc l,← mul_assoc,inv_mul_cancel,one_mul]
  rw [eq]

private theorem signedEntry {H : Type u} [Group H] {I J : Type u}
    (f : (I →₀ ℤ[H]) →ₗ[ℤ[H]] (J →₀ ℤ[H])) (i : I) (j : J) (s : ℤˣ) :
    f (Finsupp.single i ((s : ℤ) • (1 : ℤ[H]))) j =
      (s : ℤ) • f (Finsupp.single i 1) j := by
  rw [← Finsupp.smul_single,map_zsmul,Finsupp.smul_apply]


end
variable (F : Over p q b c φ)
include F in
set_option maxHeartbeats 1200000 in
theorem comparePresentations (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Z c))))
    {K : BasedComplex (Pi1 Y b)} {J : BasedComplex (Pi1 Z c)}
    (hK : SimpleSpec.Presents A p b K) (hJ : SimpleSpec.Presents A q c J) :
    Nonempty (Change φ K J) := by
  obtain ⟨neg,ω,l,W,P,e,s,db⟩ := hK
  obtain ⟨neg',η,k,W',Q,d,t,db'⟩ := hJ
  obtain ⟨w,hw⟩ := diffWeights P Q F hp
  let idx : ∀ i, Fin (K.r i) ≃ Fin (J.r i)
    | .ofNat n => (e n).trans (d n).symm
    | .negSucc n => finCongr ((neg _ (by omega)).trans (neg' _ (by omega)).symm)
  let v : ∀ i, Fin (K.r i) → Weight (Pi1 Z c)
    | .ofNat n => fun j => adjust (s n j) (t n (idx n j)) (w n (e n j))
    | .negSucc _ => fun _ => (1,1)
  refine ⟨⟨idx,v,?_⟩⟩
  rintro (n|n) j i
  · change unit (adjust (s (n+1) j) (t (n+1) (idx (n+1) j)) (w (n+1) (e (n+1) j))) *
      J.d n (Pi.single (idx (n+1) j) 1) (idx n i) =
      ρ φ (K.d n (Pi.single j 1) i) * unit (adjust (s n i) (t n (idx n i)) (w n (e n i)))
    have h (a : ℕ) (x) : d a (idx a x) = e a x := (d a).apply_symm_apply _
    rw [db,db',h,show d (n+1) (idx (↑n+1) j) = e (n+1) j from h (n+1) j]
    erw [signedEntry (P.diff n) _ _ (s (n+1) j),signedEntry (Q.diff n) _ _ (t (n+1) (idx (↑n+1) j))]
    exact adjust_eq φ _ _ _ _ _ _ _ _ (hw _ _ _)
  · exact False.elim (by have he := neg (Int.negSucc n) (by omega); have hi := i.isLt; omega)

include F in
theorem relativeMap (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Z c))))
    {t : Wh (Pi1 Y b)} {u : Wh (Pi1 Z c)}
    (ht : SimpleSpec.relative A p b t) (hu : SimpleSpec.relative A q c u) :
    Wh.map φ t = u := by
  obtain ⟨K,hK,L,P,rfl⟩ := ht
  obtain ⟨J,hJ,M,Q,rfl⟩ := hu
  obtain ⟨a⟩ := comparePresentations F hp hK hJ
  exact a.value_eq L P M Q

theorem relativeUnique [CWStructure Y] [ConnectedSpace Y] {s t : Wh (Pi1 Y b)}
    (hs : SimpleSpec.relative A p b s) (ht : SimpleSpec.relative A p b t) : s = t := by
  let f : Over p p b b (MonoidHom.id _) := ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩
  simpa [Wh.map_id] using relativeMap f ((Covering.cw Y).2.2.2 b).2.1.1 hs ht


open scoped unitInterval
open HCover.Spec

theorem post [CWStructure Y] [ConnectedSpace Y] (g : C(Y,Z)) :
    Nonempty (Over p (g.comp p) b (g b) (inducedAt g b)) := by
  obtain ⟨L,hL,eL,_⟩ := DeckChains.pathLift g b
  let j : C(DeckSpec.Space p b,IdSpace b) :=
    ⟨fun z => ⟨(p z.val.1,z.val.2),z.property⟩,by fun_prop⟩
  have h (z) : g (p z.val.1) = endpoint (⊥ : Subgroup (Pi1 Z (g b))) (L (j z)).val.2 := by
    exact (congrArg g (hL (j z))).symm.trans (L (j z)).property
  refine ⟨⟨⟨fun z => ⟨(z.val.1,(L (j z)).val.2),h z⟩,by fun_prop⟩,fun _ => rfl,?_⟩⟩
  intro a z
  exact Subtype.ext (Prod.ext rfl (congrArg (fun u => u.val.2) (eL a (j z))))

theorem track {r : C(X,Z)} (H : q.Homotopic r)
    (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Z c)))) :
    Nonempty (Over q r c c (MonoidHom.id _)) := by
  obtain ⟨H⟩ := H
  let L : C(I × DeckSpec.Space q c,Z) :=
    ⟨fun z => H (z.1,z.2.val.1),by fun_prop⟩
  let j : C(DeckSpec.Space q c,_) := ⟨fun z => z.val.2,continuous_snd.comp continuous_subtype_val⟩
  have cov := P202.Topology.covering_to_library hp
  have h0 (x) : L (0,x) = endpoint (⊥ : Subgroup (Pi1 Z c)) (j x) :=
    (H.apply_zero _).trans x.property
  let T := cov.liftHomotopy L j h0
  have hT (t) (x) : endpoint (⊥ : Subgroup (Pi1 Z c)) (T (t,x)) = H (t,x.val.1) :=
    congrFun (cov.liftHomotopy_lifts L j h0) (t,x)
  have zT (x) : T (0,x) = x.val.2 := cov.liftHomotopy_zero L j h0 x
  refine ⟨⟨⟨fun z => ⟨(z.val.1,T (1,z)), ((hT 1 z).trans (H.apply_one _)).symm⟩,
    by fun_prop⟩,fun _ => rfl,?_⟩⟩
  intro a z
  have eq : (fun u : I => T (u,move a z)) = fun u : I => prepend a (T (u,z)) := by
    apply cov.eq_of_comp_eq (T.continuous.comp (continuous_id.prodMk continuous_const))
      ((HCover.continuous_prepend a).comp (T.continuous.comp (continuous_id.prodMk continuous_const))) _ 0
    · change T (0,move a z) = prepend a (T (0,z))
      rw [zT,zT]; rfl
    · funext u
      exact (hT u (move a z)).trans (hT u z).symm
  exact Subtype.ext (Prod.ext rfl (congrFun eq 1))


theorem postRelative [CWStructure Y] [ConnectedSpace Y] [CWStructure Z] [ConnectedSpace Z]
    {g g' : C(Y,Z)} (h : g.Homotopic g') {s : Wh (Pi1 Y b)} {t : Wh (Pi1 Z (g b))}
    (hs : SimpleSpec.relative A p b s) (ht : SimpleSpec.relative A (g'.comp p) (g b) t) :
    Wh.map (inducedAt g b) s = t := by
  have hp := ((Covering.cw Z).2.2.2 (g b)).2.1.1
  obtain ⟨U⟩ := post (p := p) (b := b) g
  obtain ⟨V⟩ := track (h.comp (.refl p)) hp
  apply relativeMap (φ := inducedAt g b) _ hp hs ht
  refine ⟨V.map.comp U.map,fun z => (V.base _).trans (U.base z),?_⟩
  intro a z
  simp only [ContinuousMap.comp_apply,U.equiv,V.equiv,MonoidHom.id_apply]

def replace (f : ContinuousMap.HomotopyEquiv X Y) {k : C(X,Y)} (h : f.toFun.Homotopic k) :
    ContinuousMap.HomotopyEquiv X Y :=
  ⟨k,f.invFun,(ContinuousMap.Homotopic.comp (.refl _) h.symm).trans f.left_inv,
    (ContinuousMap.Homotopic.comp h.symm (.refl _)).trans f.right_inv⟩
end Transport

open MappingCylinder
theorem compositionOfCylinder (cyl : Cylinder.{u}) : Composition.{u} := by
  intro X Y Z _ _ _ _ _ _ f g b s t hs ht
  obtain ⟨_,_,_,_,⟨F,rfl⟩,k,hk,hF,rs⟩ := hs
  obtain ⟨_,_,_,_,⟨G,rfl⟩,l,hl,hG,rt⟩ := ht
  let K := Transport.replace F hF
  let L := Transport.replace G hG
  obtain ⟨v,hv,htv⟩ := compositionOverTarget cyl K hk L hl (G.toFun b) t
    (HasWhiteheadTorsion.of_cellular L hl _ _ rt)
  letI := Cells.cwStructure k hk
  have e := Transport.postRelative (A := bottomSubcomplex k hk) (p := retract k)
    (b := b) hG rs hv
  rw [e]
  exact (invarianceProof _ _ (hG.comp hF) _ _).mpr htv

end IndexGeometry.TOP08.SimpleMaps
namespace IndexGeometry.TOP08.SimpleMaps
open P202.Cellular P202Specs.Topology P202.Topology.MappingCylinder
open JointTopology.Homotopy
universe u

section
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (f : ContinuousMap.HomotopyEquiv X Y) (hf : IsCellular f.toFun) (b : Y)
    {C D : Chains (Pi1 Y b)} (a : Map C D)

/-- A common cone value suffices, even when lifts use unrelated orientations. -/
theorem compareRelative
    (compare : ∀ {U V : Chains (Pi1 Y b)} (d : Map U V), lifted f.toFun b d →
      ∃ s, torsion a s ∧ torsion d s) :
    letI := Cells.cwStructure f.toFun hf
    Equivalence a ∧ ∀ t, SimpleSpec.relative (bottomSubcomplex f.toFun hf)
      (retract f.toFun) b t ↔ torsion a t := by
  obtain ⟨U,V,d,hd,pres⟩ := GeometryRows.compatibleLift f.toFun hf b
  obtain ⟨s,hs,T,c,L,P,e⟩ := compare d hd
  letI := Cells.cwStructure f.toFun hf
  have rs : SimpleSpec.relative (bottomSubcomplex f.toFun hf) (retract f.toFun) b s :=
    ⟨T,pres c,L,P,e⟩
  refine ⟨(torsionExistsIff a).mp ⟨s,hs⟩,fun t => ⟨fun ht => ?_,fun ht => ?_⟩⟩
  · exact Transport.relativeUnique rs ht ▸ hs
  · exact torsionUnique hs ht ▸ rs
end

theorem cylinderOfComparison
    (compare : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
      [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
      (f g : ContinuousMap.HomotopyEquiv X Y), IsCellular f.toFun → IsCellular g.toFun →
      f.toFun.Homotopic g.toFun → ∀ (b : Y) {C D U V : Chains (Pi1 Y b)}
        (a : Map C D) (d : Map U V), lifted f.toFun b a → lifted g.toFun b d →
        ∃ s, torsion a s ∧ torsion d s) : Cylinder.{u} := by
  intro X Y _ _ _ _ _ _ _ _ f hf b
  obtain ⟨C,D,a,ha,_⟩ := GeometryRows.compatibleLift f.toFun hf b
  refine ⟨⟨C,D,a,ha⟩,?_⟩
  intro U V d hd
  obtain ⟨he,hrel⟩ := compareRelative f hf b d
    (fun k hk => compare f f hf hf (.refl _) b d k hd hk)
  refine ⟨he,fun t => ⟨hrel t,fun ht =>
    HasWhiteheadTorsion.of_cellular f hf b t ((hrel t).mpr ht),?_⟩⟩
  rintro ⟨_,_,_,_,_,k,hk,h,r⟩
  let g := Transport.replace f h
  obtain ⟨M,N,m,hm,_⟩ := GeometryRows.compatibleLift k hk b
  have ht := (compareRelative g hk b m
    (fun j hj => compare g g hk hk (.refl _) b m j hm hj)).2 t |>.mp r
  obtain ⟨s,hs,hs'⟩ := compare f g hf hk h b d m hd hm
  exact torsionUnique hs' ht ▸ hs

end IndexGeometry.TOP08.SimpleMaps
noncomputable section
namespace IndexGeometry.TOP08.SimpleMaps
namespace Transport
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {C D : Chains G}

theorem monoParity {A B : BasedComplex G} (F : BasedComplex.Graded A B)
    (e : ∀ i, Fin (A.r i) ≃ Fin (B.r i)) (w : ∀ i, Fin (A.r i) → Weight G)
    (h : ∀ i j, F i (Pi.single j 1) = unit (w i j) • Pi.single (e i j) 1)
    (p : Bool) : BasedComplex.Allowed (BasedComplex.parityMat F p) := by
  let σ := (A.order p).trans ((Equiv.sigmaCongrRight fun i : {i : ℤ // i % 2 = (if p then 1 else 0)} => e i.val).trans (B.order p).symm)
  let v := fun j => w _ (A.order p j).2
  suffices BasedComplex.parityMat F p = mono σ v by rw [this]; exact monoAllowed _ _
  ext j k : 1
  obtain ⟨k,rfl⟩ := σ.surjective k
  change F _ (A.put p (Pi.single j 1) (B.order p (σ k)).1.val) (B.order p (σ k)).2 =
    if σ k = σ j then unit (v j) else 0
  classical
  simp only [show σ k = σ j ↔ A.order p k = A.order p j from σ.injective.eq_iff.trans (A.order p).injective.eq_iff.symm]
  rw [
    show B.order p (σ k) = ⟨(A.order p k).1,e _ (A.order p k).2⟩ from (B.order p).apply_symm_apply _,
    putSingle]
  unfold v
  generalize A.order p j = x
  generalize A.order p k = y
  obtain ⟨⟨i,hi⟩,j⟩ := x
  obtain ⟨⟨a,ha⟩,k⟩ := y
  dsimp only
  by_cases he : a = i
  · subst a
    simp [h,Pi.single_apply]
  rw [Pi.single_eq_of_ne he,map_zero]
  split
  · next H => exact (he (congrArg (fun s => s.1.val) H)).elim
  · rfl


theorem monoTorsion (f : Map C D) (e : ∀ i, Fin (C.r i) ≃ Fin (D.r i))
    (w : ∀ i, Fin (C.r i) → Weight G)
    (h : ∀ i j, f.app i (Pi.single j 1) = unit (w i j) • Pi.single (e i j) 1) :
    torsion f 0 := by
  have idE : Equivalence (identity D) := by
    refine ⟨identity D,⟨fun _ => 0,?_⟩,⟨fun _ => 0,?_⟩⟩ <;> intros <;> simp [comp,identity]
  obtain ⟨t,ht,_⟩ := chainExistenceProof (identity D) idE
  have z : t = 0 := add_left_cancel ((torsionUnique
    (show torsion (identity D) (t+t) from chainCompositionProof _ _ _ _ ht ht) ht).trans
    (add_zero t).symm)
  obtain ⟨s,hs,_⟩ := chainExistenceProof f (monoEquiv f e w h)
  suffices s = t from (this.trans z) ▸ hs
  obtain ⟨K,a,L,P,rfl⟩ := hs
  obtain ⟨J,b,M,Q,rfl⟩ := ht
  obtain ⟨F,hF⟩ := shiftExists (fun i => K.V i →ₗ[ℤ[G]] J.V i)
    (fun i => (b.e i).toLinearMap ∘ₗ LinearMap.id.prodMap (f.app i) ∘ₗ
      (a.e i).symm.toLinearMap)
  have onE (i : ℤ) y x : F (i+1) (a.e i (y,x)) = b.e i (y,f.app i x) := by
    rw [hF]
    simp
  have chain : BasedComplex.Chain F := by
    unfold BasedComplex.Chain
    apply succAll
    intro i x
    obtain ⟨⟨y,r⟩,rfl⟩ := (a.e (i+1)).surjective x
    rw [onE,b.boundary,a.boundary,onE,map_neg,f.comm]
    rfl
  have per : ∀ i, ∃ (σ : Fin (K.r i) ≃ Fin (J.r i)) (v : Fin (K.r i) → Weight G),
      ∀ j, F i (Pi.single j 1) = unit (v j) • Pi.single (σ j) 1 := by
    apply succAll
    intro i
    obtain ⟨u,hu,ku⟩ := a.basis i
    obtain ⟨v,hv,kv⟩ := b.basis i
    refine ⟨u.symm.trans ((Equiv.sumCongr (Equiv.refl _) (e i)).trans v),
      fun j => Sum.elim (fun _ => (1,1)) (w i) (u.symm j), fun j => ?_⟩
    obtain ⟨r,rfl⟩ := u.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    cases r with
    | inl j =>
      rw [← hu,onE,map_zero,hv]
      simp [unit,← MonoidAlgebra.one_def]
    | inr j =>
      rw [← ku,onE,h]
      change b.e i _ = unit (w i j) • Pi.single (v (.inr (e i j))) 1
      rw [← kv,← map_smul]
      simp
  choose σ v hv using per
  exact BasedComplex.ChangeProof F chain (monoParity F σ v hv) L M P Q

end Transport

universe u

/-- In the comparison square the vertical maps are signed changes of lifted
bases. Their torsions vanish, so either route gives the same cone value. -/
theorem cylinderProof : Cylinder.{u} := by
  apply cylinderOfComparison
  intro X Y _ _ _ _ _ _ _ _ f g hf hg H b C D U V a d ha hd
  obtain ⟨t,ht,_⟩ := chainExistenceProof a (liftEquivalenceProof f hf b a ha)
  obtain ⟨v,hv,_⟩ := chainExistenceProof d (liftEquivalenceProof g hg b d hd)
  obtain ⟨r,s,⟨er,wr,hr⟩,⟨es,ws,hs⟩,h⟩ := liftHomotopySquare f g hf hg H b a d ha hd
  have left := chainCompositionProof a s t 0 ht (Transport.monoTorsion s es ws hs)
  have right := chainCompositionProof r d 0 v (Transport.monoTorsion r er wr hr) hv
  have eq := torsionUnique ((chainHomotopyProof _ _ h _).mp left) right
  rw [zero_add,add_zero] at eq
  exact ⟨v,eq ▸ ht,hv⟩

theorem existenceProof : Existence.{u} := existenceOfCylinder cylinderProof

theorem compositionProof : Composition.{u} := compositionOfCylinder cylinderProof

theorem inverseProof : Inverse.{u} := inverseOfComposition existenceProof compositionProof

end IndexGeometry.TOP08.SimpleMaps
