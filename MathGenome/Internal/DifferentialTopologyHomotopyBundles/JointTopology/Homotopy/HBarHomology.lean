import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRealize
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBarHomology

noncomputable section
open CategoryTheory
open scoped Simplicial
namespace JointTopology.Homotopy.Bar.Normalized
universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G H : Type u} [Group G] [Group H] (R : Type v) [CommRing R]
  (M : Type w) [AddCommGroup M] [Module R M]

lemma atom_nd {n : ℕ} {x : (orbits G) _⦋n⦌} (hx : x ∈ (orbits G).nonDegenerate n) (m : M) :
    atom G R M x m = Finsupp.single ⟨x,hx⟩ m := by
  simp [atom,hx]

lemma d_single (n : ℕ) (x : (orbits G).nonDegenerate (n+1)) (m : M) :
    d G R M n (Finsupp.single x m) = faces G R M n x.val m := by
  simp [d]

def induced (f : G →* H) : orbits G ⟶ orbits H where
  app N := TypeCat.ofHom (Quotient.map (fun y : Fin (N.unop.len+1) → G => f ∘ y) (by
    rintro a b ⟨g,h⟩
    exact ⟨f g, fun i => (map_mul f (a i) g).symm.trans (congrArg f (h i))⟩))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Quotient.inductionOn x fun _ => rfl

lemma induced_inj (f : G →* H) (hf : Function.Injective f) (N : SimplexCategoryᵒᵖ) :
    Function.Injective ((induced f).app N) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  obtain ⟨g,hg⟩ := Quotient.exact h
  change ∀ i, f (a i) * g = f (b i) at hg
  apply Quotient.sound
  refine ⟨(a 0)⁻¹ * b 0, fun i => hf ?_⟩
  rw [map_mul, map_mul, map_inv, ← hg 0, inv_mul_cancel_left, hg]

lemma induced_mono (f : G →* H) (hf : Function.Injective f) : Mono (induced f) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun N => (mono_iff_injective _).mpr (induced_inj f hf N)

lemma push_single (f : G →* H) (n : ℕ) (x : (orbits G).nonDegenerate n) (m : M) :
    push G R M f n (Finsupp.single x m) = atom H R M ((induced f).app _ x.val) m := by
  rw [push,Finsupp.lsum_single]
  rfl

lemma push_atom (f : G →* H) (hf : Function.Injective f) {n : ℕ}
    (x : (orbits G) _⦋n⦌) (m : M) :
    push G R M f n (atom G R M x m) = atom H R M ((induced f).app _ x) m := by
  have := induced_mono f hf
  by_cases hx : x ∈ (orbits G).nonDegenerate n
  · rw [atom_nd R M hx,push_single]
  simp [atom,SSet.nonDegenerate_iff_of_mono,hx]

lemma push_inj (f : G →* H) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (push G R M f n) := by
  have := induced_mono f hf
  let j : (orbits G).nonDegenerate n → (orbits H).nonDegenerate n := fun x =>
    ⟨(induced f).app _ x.val, (SSet.nonDegenerate_iff_of_mono _ _).mpr x.property⟩
  have hj : Function.Injective j := fun _ _ h =>
    Subtype.ext (induced_inj f hf _ (congrArg Subtype.val h))
  have eq : push G R M f n = Finsupp.lmapDomain M R j := by
    apply Finsupp.lhom_ext
    intro x m
    rw [push_single,atom_nd R M (j x).property,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rw [eq]
  exact Finsupp.mapDomain_injective hj

lemma push_d (f : G →* H) (hf : Function.Injective f) (n : ℕ) (x : C G M (n+1)) :
    d H R M n (push G R M f (n+1) x) = push G R M f n (d G R M n x) := by
  have := induced_mono f hf
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single x m =>
    rw [push_single,atom_nd R M ((SSet.nonDegenerate_iff_of_mono (induced f) _).mpr x.property),
      d_single,d_single]
    simp only [faces,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_zsmul,push_atom R M f hf]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun y => (-1 : ℤ)^i.val • atom H R M y m)
      (ConcreteCategory.congr_hom ((induced f).naturality (SimplexCategory.δ i).op) x.val).symm

lemma push_stage {A B : Subgroup G} (h : A ≤ B) (n : ℕ) (x : C A M n) :
    push B R M B.subtype n (push A R M (Subgroup.inclusion h) n x) =
    push A R M A.subtype n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single x m =>
    rw [push_single,push_atom R M _ B.subtype_injective,push_single]
    generalize x.val = a
    exact Quotient.inductionOn a fun _ => rfl

lemma descend {I : Type t} [Nonempty I] (L : I → Subgroup G) (hd : Directed (· ≤ ·) L)
    (hc : ∀ g, ∃ i, g ∈ L i) (n : ℕ) (x : C G M n) :
    ∃ i y, push (L i) R M (L i).subtype n y = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨Classical.arbitrary I,0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨i,a,rfl⟩ := hx
    obtain ⟨j,b,rfl⟩ := hy
    obtain ⟨k,hi,hj⟩ := hd i j
    refine ⟨k,push _ R M (Subgroup.inclusion hi) n a + push _ R M (Subgroup.inclusion hj) n b,?_⟩
    rw [map_add,push_stage,push_stage]
  | single x m =>
    rw [← atom_nd R M x.property]
    obtain ⟨a,ha⟩ := Quotient.exists_rep x.val
    rw [← ha]
    choose i hi using hc
    obtain ⟨k,hk⟩ := hd.finite_le (fun j => i (a j))
    let b : Fin (n+1) → L k := fun j => ⟨a j,hk j (hi (a j))⟩
    refine ⟨k,atom (L k) R M (q _ b) m,?_⟩
    rw [push_atom R M _ (L k).subtype_injective]
    rfl

theorem filteredTheorem : filteredSpec.{u,v,w,t} := by
  intro G _ R _ M _ _ I _ L hd hc n
  refine ⟨fun i => push_d R M _ (L i).subtype_injective n,?_,?_⟩
  · intro x
    obtain ⟨i,y,rfl⟩ := descend R M L hd hc n x
    refine ⟨i,y,rfl,?_⟩
    cases n with
    | zero => exact fun _ => trivial
    | succ n =>
      simp only [Cycle,push_d R M _ (L i).subtype_injective]
      exact fun h => push_inj R M _ (L i).subtype_injective n (h.trans (map_zero _).symm)
  intro i j x y z hz
  obtain ⟨l,a,rfl⟩ := descend R M L hd hc _ z
  obtain ⟨r,hi,hj⟩ := hd i j
  obtain ⟨k,hr,hl⟩ := hd r l
  refine ⟨k,hi.trans hr,hj.trans hr,push _ R M (Subgroup.inclusion hl) _ a,?_⟩
  apply push_inj R M _ (L k).subtype_injective n
  rw [map_sub,push_stage,push_stage,← push_d R M _ (L k).subtype_injective,push_stage,hz]

section Average
variable [Fintype G]

def insertSum (n : ℕ) (x : (orbits G) _⦋n⦌) : M →ₗ[R] C G M (n+1) :=
  Quotient.lift (fun a : Fin (n+1) → G => ∑ g : G, atom G R M (q G (Fin.cons g a))) (by
    rintro a b ⟨k,hk⟩
    rw [← Equiv.sum_comp (Equiv.mulRight k) (fun g => atom G R M (q G (Fin.cons g b)))]
    apply Finset.sum_congr rfl
    intro g _
    apply congrArg (atom G R M)
    apply Quotient.sound
    refine ⟨k,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simpa using hk i) x

def totalInsert (n : ℕ) : C G M n →ₗ[R] C G M (n+1) :=
  Finsupp.lsum R fun x => insertSum R M n x.val

lemma insert_deg (n : ℕ) (x : (orbits G) _⦋n⦌) (hx : x ∈ (orbits G).degenerate n) :
    insertSum R M n x = 0 := by
  cases n with
  | zero => simp at hx
  | succ n =>
    rw [SSet.degenerate_eq_iUnion_range_σ,Set.mem_iUnion] at hx
    obtain ⟨i,y,rfl⟩ := hx
    obtain ⟨a,rfl⟩ := Quotient.exists_rep y
    change (∑ g : G, atom G R M (q G (Fin.cons g (fun j => a (i.predAbove j))))) = 0
    apply Finset.sum_eq_zero
    intro g _
    have eq : q G (Fin.cons g (fun j => a (i.predAbove j))) =
        (orbits G).σ i.succ (q G (Fin.cons g a)) := by
      apply Quotient.sound
      refine ⟨1,fun j => ?_⟩
      change Fin.cons (α := fun _ => G) g (fun j => a (i.predAbove j)) j * 1 =
        Fin.cons (α := fun _ => G) g a (i.succ.predAbove j)
      cases j using Fin.cases <;> simp [Fin.succ_predAbove_succ]
    rw [eq]
    exact dite_eq_right ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).mp
      ((orbits G).σ_mem_degenerate _ _))

lemma total_atom (n : ℕ) (a : Fin (n+1) → G) (m : M) :
    totalInsert R M n (atom G R M (q G a) m) =
      ∑ g : G, atom G R M (q G (Fin.cons g a)) m := by
  have e : insertSum R M n (q G a) m = ∑ g : G, atom G R M (q G (Fin.cons g a)) m :=
    LinearMap.sum_apply _ _ _
  rw [← e]
  by_cases h : q G a ∈ (orbits G).nonDegenerate n
  · rw [atom_nd R M h,totalInsert,Finsupp.lsum_single]
  rw [insert_deg R M _ _ ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).mpr h)]
  simp [atom,h]

omit [Fintype G] in
lemma head_face (n : ℕ) (a : Fin (n+1) → G) (g : G) :
    (orbits G).δ 0 (q G (Fin.cons g a)) = q G a := by
  apply Quotient.sound
  exact ⟨1,fun i => by change Fin.cons (α := fun _ => G) g a i.succ * 1 = a i; simp⟩

omit [Fintype G] in
lemma tail_face (n : ℕ) (a : Fin (n+2) → G) (g : G) (i : Fin (n+2)) :
    (orbits G).δ i.succ (q G (Fin.cons (α := fun _ => G) g a)) =
      q G (Fin.cons (α := fun _ => G) g (fun j => a (i.succAbove j))) := by
  apply Quotient.sound
  refine ⟨1,fun j => ?_⟩
  change Fin.cons (α := fun _ => G) g a (i.succ.succAbove j) * 1 = Fin.cons (α := fun _ => G) g (fun k => a (i.succAbove k)) j
  cases j using Fin.cases <;> simp

omit [Fintype G] in
lemma face_sum (n : ℕ) (x : (orbits G) _⦋n+1⦌) (m : M) :
    faces G R M n x m = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • atom G R M ((orbits G).δ i x) m := by
  simp only [faces,LinearMap.sum_apply,LinearMap.smul_apply]

variable (hd : ∀ n x m, d G R M n (atom G R M x m) = faces G R M n x m)
include hd in
lemma total_pos (n : ℕ) (x : C G M (n+1)) :
    d G R M (n+1) (totalInsert R M (n+1) x) + totalInsert R M n (d G R M n x) =
      (Fintype.card G : R) • x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,add_add_add_comm,hx,hy,smul_add]
  | single x m =>
    rw [← atom_nd R M x.property]
    obtain ⟨a,ha⟩ := Quotient.exists_rep x.val
    rw [← ha]
    change d G R M (n+1) (totalInsert R M (n+1) (atom G R M (q G a) m)) +
      totalInsert R M n (d G R M n (atom G R M (q G a) m)) = _
    rw [total_atom,map_sum,hd,face_sum,map_sum]
    simp only [hd,face_sum,map_zsmul]
    simp_rw [Fin.sum_univ_succ (n := n+2),head_face,tail_face,Fin.val_succ,pow_succ,
      mul_neg_one,neg_smul,Finset.sum_neg_distrib]
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_comm]
    simp only [Fin.val_zero,pow_zero,one_smul,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
    suffices (∑ i : Fin (n+2), (-1 : ℤ)^i.val • totalInsert R M n
        (atom G R M ((orbits G).δ i (q G a)) m)) =
        ∑ i : Fin (n+2), ∑ g : G, (-1 : ℤ)^i.val •
          atom G R M (q G (Fin.cons g (fun j => a (i.succAbove j)))) m by
      rw [this,add_assoc,neg_add_cancel,add_zero]; rfl
    apply Finset.sum_congr rfl
    intro i _
    change (-1 : ℤ)^i.val • totalInsert R M n
      (atom G R M (q G (fun j => a (i.succAbove j))) m) = _
    rw [total_atom,Finset.smul_sum]

omit [Fintype G] in
lemma vertex_eq (x : (orbits G) _⦋0⦌) : x = q G (fun _ : Fin 1 => 1) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep x
  apply Quotient.sound
  exact ⟨(a 0)⁻¹,fun i => by rw [@Subsingleton.elim (Fin 1) _ i 0]; exact mul_inv_cancel _⟩

omit [Fintype G] in
lemma d_zero (x : C G M 1) : d G R M 0 x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add,hx,hy,add_zero]
  | single x m =>
    rw [d_single,face_sum,Fin.sum_univ_two,vertex_eq ((orbits G).δ 0 x.val),
      vertex_eq ((orbits G).δ 1 x.val)]
    simp

include hd in
lemma contract (h : IsUnit (Fintype.card G : R)) :
    ∃ (s : ∀ n, C G M n →ₗ[R] C G M (n+1)) (a : M →ₗ[R] C G M 0),
      (∀ n (x : Fin (n+1) → G) m, s n (atom G R M (q G x) m) =
        (↑(h.unit⁻¹) : R) • ∑ g : G, atom G R M (q G (Fin.cons g x)) m) ∧
      (∀ m, a m = atom G R M (q G (fun _ : Fin 1 => 1)) m) ∧
      (∀ m, aug G R M (a m) = m) ∧
      (∀ x, d G R M 0 (s 0 x) + a (aug G R M x) = x) ∧
      ∀ n x, d G R M (n+1) (s (n+1) x) + s n (d G R M n x) = x := by
  let v := q G (fun _ : Fin 1 => 1)
  have hv : v ∈ (orbits G).nonDegenerate 0 := by simp
  refine ⟨fun n => (↑(h.unit⁻¹) : R) • totalInsert R M n,atom G R M v,?_,fun _ => rfl,?_,?_,?_⟩
  · intro n x m
    rw [LinearMap.smul_apply,total_atom]
  · intro m
    rw [atom_nd R M hv,aug,Finsupp.lsum_single]; rfl
  · intro x
    rw [d_zero,zero_add]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single x m =>
      rw [aug,Finsupp.lsum_single,atom_nd R M hv]
      exact congrArg (fun z => Finsupp.single z m) (Subtype.ext (vertex_eq x.val).symm)
  · intro n x
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,← smul_add,total_pos R M hd,
      smul_smul,show (↑(h.unit⁻¹) : R) * (Fintype.card G : R) = 1 from h.unit.inv_val,one_smul]

end Average

open P202.Cellular P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202Specs.CellularDegrees P202Specs.SpheresDisks
open P202.Homology.CellularDegrees P202.Homology CategoryTheory.Limits Opposite
open HomologicalComplex
set_option backward.defeqAttrib.useBackward true
section Classes
variable {K L : ChainComplex (ModuleCat.{u} R) ℤ}
lemma mappedClass (f : K ⟶ L) (n : ℤ) (z : K.X n) (hz : K.d n (n-1) z = 0)
    (y : L.X n) (hy : f.f n z = y) :
    ∃ h : L.d n (n-1) y = 0,
      homologyMap f n (classOf R K n z hz) = classOf R L n y h := by
  subst y
  have h : L.d n (n-1) (f.f n z) = 0 := by
    rw [← ModuleCat.comp_apply,f.comm,ModuleCat.comp_apply,hz,map_zero]
  exact ⟨h,homologyMap_classOf R f n z hz h⟩

lemma signedClasses {ι : Type*} [Fintype ι] (n : ℤ) (a : ι → ℤ) (y : ι → L.X n)
    (hy : ∀ i, L.d n (n-1) (y i) = 0) (z : K.X n) (hz : K.d n (n-1) z = 0)
    (f : K ⟶ L) (e : f.f n z = ∑ i, a i • y i) :
    homologyMap f n (classOf R K n z hz) =
      ∑ i, a i • classOf R L n (y i) (hy i) := by
  obtain ⟨h,eq⟩ := mappedClass R f n z hz _ e
  rw [eq]
  let c (i : ι) : L.cycles n := L.cyclesMk (y i) (n-1) ((ComplexShape.down ℤ).next_eq' (by simp)) (hy i)
  change L.homologyπ n (L.cyclesMk _ (n-1) _ h) = ∑ i, a i • L.homologyπ n (c i)
  simp_rw [← map_zsmul,← map_sum]
  apply congrArg (L.homologyπ n)
  apply (ModuleCat.mono_iff_injective (L.iCycles n)).mp inferInstance
  have hc (i : ι) : L.iCycles n (c i) = y i := L.i_cyclesMk _ _ _ _
  refine (show L.iCycles n (L.cyclesMk _ (n-1) _ h) = _ from L.i_cyclesMk _ _ _ _).trans ?_
  simp only [map_sum,map_zsmul,hc]
end Classes

def refHome (n : ℕ) (e : Disk n ≃ₜ StandardSimplex n) :
    simplex n ≃ₜ (referenceDiskPair.{u} n).space :=
  e.symm.trans (referenceDiskHomeomorph n).symm

lemma refGenerator (n : ℕ) (e : Disk n ≃ₜ StandardSimplex n)
    (he : ∀ t, e t ∈ standardSimplexInterior n ↔ ‖t.val‖ < 1) :
    ∃ g : M ≃ₗ[R] relativeHomology R M (referenceDiskPair.{u} n) (n : ℤ),
      ∀ m, ∃ h, g m = classOf R (ordinary R M (referenceDiskPair.{u} n)) (n : ℤ)
        (relativeSimplexChain R M _ n
          (DiskBridge.simplexTransport (refHome n e) n (affineSimplex n)) m) h := by
  let E := refHome.{u} n e
  have hb (x : simplex n) : x ∈ (simplexPair n).subspace ↔
      E x ∈ (referenceDiskPair.{u} n).subspace := by
    have hx : ‖(e.symm x).val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using (e.symm x).property
    have hi := he (e.symm x)
    rw [e.apply_symm_apply] at hi
    change x ∈ (simplexPair n).subspace ↔ ‖(e.symm x).val‖ = 1
    rw [P202.SpheresDisks.simplex_boundary_iff,hi]
    exact ⟨fun h => le_antisymm hx (not_lt.mp h),fun h => by simp [h]⟩
  let B : (simplexPair n).sub ≃ₜ (referenceDiskPair.{u} n).sub :=
    E.subtype hb
  let T := DiskBridge.relativeTransport R M (P := simplexPair n) (Q := referenceDiskPair.{u} n)
    E B (fun _ => rfl)
  obtain ⟨hz,b,hb'⟩ := P202.SpheresDisks.simplexGenerator R (ULift.{u} M) n
  let H := (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso T
  refine ⟨(ULift.moduleEquiv : ULift.{u} M ≃ₗ[R] M).symm.trans (b.symm.trans H.toLinearEquiv),?_⟩
  intro m
  change ∃ h, homologyMap T.hom (n : ℤ) (b.symm (ULift.up m)) = _
  rw [show b.symm (ULift.up m) = _ from b.symm_apply_eq.mpr (hb' (ULift.up m)).symm]
  apply mappedClass
  have hp : P202Specs.RelativeSingularChains.projection (ordinaryFunctor R (ULift.{u} M)) (simplexPair n) ≫ T.hom =
      (DiskBridge.ordinaryTransport R M E).hom ≫
      P202Specs.RelativeSingularChains.projection (ordinaryFunctor R M) (referenceDiskPair.{u} n) :=
    cokernel.π_desc _ _ _
  have hc := congrArg (fun f => f.f (n : ℤ) (affineChainZ R (ULift.{u} M) n (ULift.up m))) hp
  refine hc.trans ?_
  exact congrArg ((P202Specs.RelativeSingularChains.projection (ordinaryFunctor R M) (referenceDiskPair.{u} n)).f (n : ℤ))
    (ordinaryTransport_simplexChainZ R M E n (affineSimplex n) m)


lemma connectingFaces (P : Pair.{u}) (n : ℕ) (s : Simplex P.space (n+1))
    (r : Fin (n+2) → Simplex P.sub n)
    (hr : ∀ i, (TopCat.toSSet.map P.inclusion).app _ (r i) = face i s) (m : M)
    (hs : (ordinary R M P).d ((n+1 : ℕ) : ℤ) (((n+1 : ℕ) : ℤ)-1)
      (relativeSimplexChain R M P (n+1) s m) = 0) :
    let z := ∑ i : Fin (n+2), (-1 : ℤ)^i.val • simplexChainZ R M P.sub n (r i) m
    ∃ h, pairConnecting R M P n (classOf R (ordinary R M P) _
      (relativeSimplexChain R M P (n+1) s m) hs) =
      classOf R (ordinaryComplex R M P.sub) (n : ℤ) z h := by
  intro z
  let f := inclusion (ordinaryFunctor R M) P
  have eq : f.f (n : ℤ) z = (ordinaryComplex R M P.space).d ((n+1 : ℕ) : ℤ) (n : ℤ)
      (simplexChainZ R M P.space (n+1) s m) := by
    change ((ordinaryFunctor R M).map P.inclusion).f (n : ℤ) z = _
    simp only [z,map_sum,map_zsmul,simplexChainZ_map,hr]
    apply (ordinaryNonnegativeIso R M P.space n).toLinearEquiv.injective
    have hd := congrArg (fun f => f (Finsupp.single s m))
      (P202.SingularChains.ordinary_boundary R M P.space n)
    simp only [ModuleCat.comp_apply] at hd
    refine Eq.trans ?_ hd.symm
    simp only [simplexChainZ,map_sum,map_zsmul,Iso.toLinearEquiv_apply,Iso.inv_hom_id_apply]
    exact (P202.SingularChains.boundary_single R M P.space n s m).symm
  have hz : (ordinaryComplex R M P.sub).d (n : ℤ) ((n : ℤ)-1) z = 0 := by
    apply (ModuleCat.mono_iff_injective (f.f ((n : ℤ)-1))).mp inferInstance
    change f.f _ (((ordinaryFunctor R M).obj P.sub).d (n : ℤ) _ z) = _
    rw [map_zero,← ModuleCat.comp_apply,← f.comm,ModuleCat.comp_apply,eq]
    exact congrArg (fun k => k (simplexChainZ R M P.space (n+1) s m))
      ((ordinaryComplex R M P.space).d_comp_d ((n+1 : ℕ) : ℤ) (n : ℤ) ((n : ℤ)-1))
  refine ⟨hz,?_⟩
  let h := P202.RelativeSingularChains.ordinary_short_exact R M P
  rw [pairConnecting_eq R M P n h]
  have hs' : (ordinary R M P).d ((n+1 : ℕ) : ℤ) (n : ℤ)
      (relativeSimplexChain R M P (n+1) s m) = 0 := by rw [show (((n+1 : ℕ) : ℤ)-1) = (n : ℤ) by omega] at hs; exact hs
  exact P202.ChainLES.lift_formula _ h ((n+1 : ℕ) : ℤ) (n : ℤ) (by simp)
    (relativeSimplexChain R M P (n+1) s m) hs'
    (simplexChainZ R M P.space (n+1) s m) rfl z eq (by
      change (ordinaryComplex R M P.sub).d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ)) z = 0
      rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel (n : ℤ) ((n : ℤ)-1) by simp)]
      exact hz)

open JointTopology.Realization
structure Charts (X : SSet.{u}) [CWStructure |X|] where
  e : ∀ n, Disk n ≃ₜ StandardSimplex n
  he : ∀ n t, e n t ∈ standardSimplexInterior n ↔ ‖t.val‖ < 1
  idx : ∀ n, Cell |X| n ≃ X.nonDegenerate n
  hc : ∀ n c t, characteristic |X| n c t = chart X n (idx n c).val (e n t)

namespace Charts
variable {X : SSet.{u}} [CWStructure |X|] (A : Charts X)
include A
lemma skel (y : |X|) {n : ℕ} (hy : (coord X y).1 < n) : y ∈ skeletonLT |X| n := by
  rw [← eval_coord X y]
  generalize coord X y = a at *
  obtain ⟨k,x,t⟩ := a
  let z := (A.e k).symm t.val
  have hz := (A.he k z).mp (by simp [z])
  refine Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hy, Set.mem_iUnion.mpr
    ⟨(A.idx k).symm x, ⟨⟨z.val,by simpa only [Metric.mem_ball,dist_zero_right] using hz⟩,?_⟩⟩⟩⟩
  change characteristic |X| k _ z = chart X k x.val t.val
  rw [A.hc,Equiv.apply_symm_apply]
  simp [z]

lemma lands (n : ℕ) (x : X _⦋n⦌) (t : StandardSimplex n) :
    chart X n x t ∈ skeletonLT |X| (n+1) :=
  A.skel _ (Nat.lt_succ_of_le (dim_chart X n x t))

def diskMap (n : ℕ) (x : X _⦋n⦌) : referenceDiskPair.{u} n ⟶ skeletalPair |X| n where
  map := TopCat.ofHom ⟨fun z => ⟨chart X n x (A.e n z.down), A.lands n x _⟩,
    ((chart X n x).continuous.comp ((A.e n).continuous.comp continuous_uliftDown)).subtype_mk _⟩
  mapsTo := by
    intro z hz
    change ‖z.down.val‖ = 1 at hz
    apply A.skel
    apply dim_boundary
    exact fun h => (lt_irrefl (1 : ℝ)) (hz ▸ (A.he n z.down).mp h)

def singular (n : ℕ) (x : X _⦋n⦌) : Simplex (skeletalPair |X| n).space n :=
  (simplexEquiv _ n).symm ⟨fun t => ⟨chart X n x t,A.lands n x t⟩,
    (chart X n x).continuous.subtype_mk _⟩

def onFace (n : ℕ) (x : X _⦋n+1⦌) (i : Fin (n+2)) :
    Simplex (skeletalPair |X| (n+1)).sub n :=
  (TopCat.toSSet.map (TopCat.ofHom
    ⟨(lowerHomeomorph |X| (n+1)).symm,(lowerHomeomorph |X| (n+1)).symm.continuous⟩ :
    skeletalSpace |X| (n+1) ⟶ (skeletalPair |X| (n+1)).sub)).app _ (A.singular n (X.δ i x))

lemma onFace_eq (n : ℕ) (x : X _⦋n+1⦌) (i : Fin (n+2)) :
    (TopCat.toSSet.map (skeletalPair |X| (n+1)).inclusion).app _ (A.onFace n x i) =
      P202Specs.SingularChains.face i (A.singular (n+1) x) := by
  apply (simplexEquiv _ n).injective
  rw [onFace,P202.SingularChains.simplexEquiv_postcomp,P202.SingularChains.simplexEquiv_postcomp,
    P202.SingularChains.simplexEquiv_face,singular,singular,Equiv.apply_symm_apply]
  erw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  exact Subtype.ext (chart_map (SimplexCategory.δ i) x t)

lemma disk_eq (n : ℕ) (x : X _⦋n⦌) :
    (TopCat.toSSet.map (A.diskMap n x).map).app _
      (DiskBridge.simplexTransport (refHome n (A.e n)) n (affineSimplex n)) =
      A.singular n x := by
  apply (simplexEquiv _ n).injective
  rw [P202.SingularChains.simplexEquiv_postcomp,singular,Equiv.apply_symm_apply]
  simp only [DiskBridge.simplexTransport,Equiv.trans_apply,affineSimplex,Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  exact Subtype.ext (congrArg (chart X n x) ((A.e n).apply_symm_apply t))

lemma disk_cell (n : ℕ) (c : Cell |X| n) :
    A.diskMap n (A.idx n c).val = characteristicPairMap n c := by
  apply PairMap.ext
  apply ConcreteCategory.hom_ext
  intro z
  exact Subtype.ext (A.hc n c z.down).symm

lemma disk_degenerate (n : ℕ) (x : X _⦋n⦌) (hx : x ∈ X.degenerate n) :
    relativeMap (ordinaryFunctor R M) (A.diskMap n x) = 0 := by
  apply relativeMap_zero_of_range_in_subspace
  intro z
  obtain ⟨k,hk,f,y,rfl⟩ := hx
  change chart X n (X.map f.op y) (A.e n z.down) ∈ skeletonLT |X| n
  rw [chart_map]
  exact A.skel _ (lt_of_le_of_lt (dim_chart X k y _) hk)

lemma lower_face (n : ℕ) (x : X _⦋n+1⦌) (i : Fin (n+2)) :
    (TopCat.toSSet.map (lowerMap |X| (n+1))).app _ (A.onFace n x i) =
      A.singular n (X.δ i x) := by
  apply (simplexEquiv _ n).injective
  rw [onFace,P202.SingularChains.simplexEquiv_postcomp,P202.SingularChains.simplexEquiv_postcomp]
  rfl

lemma diskClasses (n : ℕ) :
    ∃ g : M ≃ₗ[R] relativeHomology R M (referenceDiskPair.{u} n) (n : ℤ),
    ∀ x m, ∃ h,
      (relativeHomologyFunctor R M (n : ℤ)).map (A.diskMap n x) (g m) =
      classOf R (ordinary R M (skeletalPair |X| n)) (n : ℤ)
        (relativeSimplexChain R M _ n (A.singular n x) m) h := by
  obtain ⟨g,hg⟩ := refGenerator.{u} R M n (A.e n) (A.he n)
  refine ⟨g,fun x m => ?_⟩
  obtain ⟨h,hm⟩ := hg m
  rw [hm]
  apply mappedClass R (relativeMap (ordinaryFunctor R M) (A.diskMap n x))
  rw [relativeSimplexChain_map,A.disk_eq]

lemma boundaryClasses (n : ℕ) (x : X _⦋n+1⦌) (m : M)
    (h : ∀ k y, (ordinary R M (skeletalPair |X| k)).d (k : ℤ) ((k : ℤ)-1)
        (relativeSimplexChain R M _ k (A.singular k y) m) = 0) :
    differential |X| R M n (classOf R (ordinary R M (skeletalPair |X| (n+1))) _
        (relativeSimplexChain R M _ _ (A.singular _ x) m) (h _ x)) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • classOf R (ordinary R M (skeletalPair |X| n)) _
        (relativeSimplexChain R M _ n (A.singular n (X.δ i x)) m) (h n _) := by
  obtain ⟨hz,eq⟩ := connectingFaces R M _ n (A.singular _ x) (A.onFace n x)
    (A.onFace_eq n x) m (h _ x)
  rw [differential,ModuleCat.comp_apply,eq]
  let f := (ordinaryFunctor R M).map (lowerMap |X| (n+1))
  let p := P202Specs.RelativeSingularChains.projection (ordinaryFunctor R M) (skeletalPair |X| n)
  change (homologyMap f (n : ℤ) ≫ homologyMap p (n : ℤ)) _ = _
  rw [← homologyMap_comp]
  apply signedClasses R _ (fun i : Fin (n+2) => (-1 : ℤ)^i.val)
    (fun i => relativeSimplexChain R M _ n (A.singular n (X.δ i x)) m)
    (fun i => h n (X.δ i x))
  rw [HomologicalComplex.comp_f,ModuleCat.comp_apply]
  simp only [f,map_sum,map_zsmul,simplexChainZ_map,A.lower_face]
  rfl
end Charts

theorem cellularTheorem : cellularSpec.{u,v,w} := by
  intro G _ R _ M _ _
  obtain ⟨e,he,hw⟩ := cwTheorem.{u}
  obtain ⟨W,idx,hc,_⟩ := hw (orbits G)
  let : CWStructure (BG G) := W
  let A : Charts (orbits G) := ⟨e,he,idx,hc⟩
  choose g hg using A.diskClasses R M
  choose hz hclass using hg
  choose b₀ hb₀ using fun n => cellularOrientedCoordinates (BG G) R M n (g n)
  let b (n : ℕ) : chainGroup (BG G) R M n ≃ₗ[R] C G M n :=
    (b₀ n).trans (Finsupp.mapDomain.linearEquiv M R (A.idx n))
  have hb (n : ℕ) (c : Cell (BG G) n) (m : M) :
      b n (cellClass (BG G) R M n c (g n m)) = Finsupp.single (A.idx n c) m := by
    simp only [b,LinearEquiv.trans_apply,cellClass,hb₀,Finsupp.mapDomain.coe_linearEquiv,
      Finsupp.mapDomain_single]
  let z (n : ℕ) (x : (orbits G) _⦋n⦌) (m : M) : chainGroup (BG G) R M n :=
    classOf R (ordinary R M (skeletalPair (BG G) n)) _
      (relativeSimplexChain R M _ n (A.singular n x) m) (hz n x m)
  have bz (n : ℕ) (x : (orbits G) _⦋n⦌) (m : M) :
      b n (z n x m) = atom G R M x m := by
    unfold z
    rw [← hclass]
    by_cases hx : x ∈ (orbits G).nonDegenerate n
    · obtain ⟨c,eq⟩ := (A.idx n).surjective ⟨x,hx⟩
      have hmap : A.diskMap n x = characteristicPairMap n c :=
        (congrArg (A.diskMap n) (congrArg Subtype.val eq).symm).trans (A.disk_cell n c)
      rw [hmap,atom_nd R M hx,← eq]
      exact hb n c m
    · change b n (homologyMap (relativeMap (ordinaryFunctor R M) (A.diskMap n x))
        (n : ℤ) (g n m)) = _
      rw [A.disk_degenerate R M n x
        ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).mpr hx)]
      simp [atom,hx]
  have column (n : ℕ) (x : (orbits G) _⦋n+1⦌) (m : M) :
      b n (differential (BG G) R M n (z (n+1) x m)) = faces G R M n x m := by
    have h : differential (BG G) R M n (z (n+1) x m) =
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • z n ((orbits G).δ i x) m :=
      A.boundaryClasses R M n x m (fun k y => hz k y m)
    rw [h,face_sum]
    simp only [map_sum,map_zsmul,bz]
  have comm (n : ℕ) (x : chainGroup (BG G) R M (n+1)) :
      b n (differential (BG G) R M n x) = d G R M n (b (n+1) x) := by
    obtain ⟨y,rfl⟩ := (b (n+1)).symm.surjective x
    rw [LinearEquiv.apply_symm_apply]
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | single x m =>
      have eq : (b (n+1)).symm (Finsupp.single x m) = z (n+1) x.val m :=
        (b (n+1)).symm_apply_eq.mpr ((bz _ _ _).trans (atom_nd R M x.property m)).symm
      rw [eq,column,d_single]
  refine ⟨W,e,idx,b,hc,fun n => ⟨g n,hb n⟩,comm,?_⟩
  intro n x m
  rw [← bz,← comm,column]

theorem contractionTheorem : contractionSpec.{u,v,w} := by
  intro G _ _ R _ M _ _ h
  obtain ⟨_,_,_,_,_,_,_,hd⟩ := cellularTheorem G R M
  exact contract R M hd h

end JointTopology.Homotopy.Bar.Normalized
