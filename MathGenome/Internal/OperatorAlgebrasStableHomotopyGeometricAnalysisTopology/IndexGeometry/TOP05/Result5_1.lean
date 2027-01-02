import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result5_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Projectives

noncomputable section
namespace IndexGeometry.TOP05.Swan
open PlaneBundle BundleGroup Transport Projectives
open scoped TensorProduct
universe u v
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
local notation "B" => PlaneBundle ℂ
variable {E F : B X} {N : ℕ}
set_option maxHeartbeats 1200000

lemma good_iff (r : Realization E N) (s : Fields E) :
    Good E id s ↔ Continuous (fun x => r.i x (s x)) := by
  refine ⟨r.ci id continuous_id s, fun h => ?_⟩
  have a := r.cp id continuous_id _ h
  simpa only [id_eq, r.left] using a

def sectionsOf (r : Realization E N) : Sections E where
  space := {
    carrier := {s | Good E id s}
    zero_mem' := (good_iff r 0).mpr (by simp only [Pi.zero_apply,map_zero]; exact continuous_const)
    add_mem' := by
      intro s t hs ht
      apply (good_iff r (s+t)).mpr
      simp only [Pi.add_apply,map_add]
      exact ((good_iff r s).mp hs).add ((good_iff r t).mp ht)
    smul_mem' := by
      intro a s hs
      apply (good_iff r (a • s)).mpr
      change Continuous (fun x => r.i x (a x • s x))
      simp only [map_smul]
      exact a.continuous.smul ((good_iff r s).mp hs) }
  mem _ := Iff.rfl

variable (S : Sections E) (T : Sections F)
lemma cont (s : Γ S) : Good E id s.val := (S.mem _).mp s.property
lemma extS {s t : Γ S} (h : ∀ x, s.val x = t.val x) : s = t := Subtype.ext (funext h)

def embed (r : Realization E N) : Γ S →ₗ[C(X,ℂ)] Columns X N where
  toFun s j := ⟨fun x => r.i x (s.val x) j,
    (continuous_apply j).comp ((good_iff r _).mp (cont S s))⟩
  map_add' s t := by
    funext j
    ext x
    exact congrFun (map_add (r.i x) (s.val x) (t.val x)) j
  map_smul' a s := by
    funext j
    ext x
    exact congrFun (map_smul (r.i x) (a x) (s.val x)) j

def retract (r : Realization E N) : Columns X N →ₗ[C(X,ℂ)] Γ S where
  toFun v := ⟨fun x => r.p x (fun j => v j x), (S.mem _).mpr
    (r.cp id continuous_id (fun x j => v j x) (continuous_pi fun j => (v j).continuous))⟩
  map_add' v w := extS S fun x => map_add (r.p x) (fun j => v j x) (fun j => w j x)
  map_smul' a v := extS S fun x => map_smul (r.p x) (a x) (fun j => v j x)

lemma split (r : Realization E N) (s : Γ S) : retract S r (embed S r s) = s :=
  extS S fun x => r.left x _

theorem finite : finiteType.{u} := by
  intro X _ _ _ E
  obtain ⟨n,⟨r⟩⟩ := realization E
  exact ⟨⟨sectionsOf r⟩, fun S =>
    ⟨Module.Finite.of_surjective (retract S r) (fun s => ⟨_,split S r s⟩),
     Module.Projective.of_split (embed S r) (retract S r) (LinearMap.ext (split S r))⟩⟩

theorem sum : sumType.{u} := by
  intro X _ _ _ E F S T U
  let e : (Γ S × Γ T) →ₗ[C(X,ℂ)] Γ U := {
    toFun := fun p => ⟨fun x => join E F x (p.1.val x,p.2.val x),
      (U.mem _).mpr ((joinCont E F id continuous_id _ _).mpr ⟨cont S p.1,cont T p.2⟩)⟩
    map_add' := fun p q => extS U fun x => map_add (join E F x)
      (p.1.val x,p.2.val x) (q.1.val x,q.2.val x)
    map_smul' := fun a p => extS U fun x => map_smul (join E F x) (a x) (p.1.val x,p.2.val x) }
  have bij : Function.Bijective e := by
    constructor
    · intro p q h
      have eq (x : X) := (join E F x).injective
        (show join E F x (p.1.val x,p.2.val x) = join E F x (q.1.val x,q.2.val x)
          from congrArg (fun s : Γ U => s.val x) h)
      exact Prod.ext (extS S fun x => congrArg Prod.fst (eq x))
        (extS T fun x => congrArg Prod.snd (eq x))
    · intro u
      obtain ⟨h,k⟩ := (parts E F id continuous_id _).mp (cont U u)
      exact ⟨(⟨_,(S.mem _).mpr h⟩,⟨_,(T.mem _).mpr k⟩),
        extS U fun x => (join E F x).apply_symm_apply _⟩
  exact ⟨LinearEquiv.ofBijective e bij,fun _ _ _ => rfl⟩

theorem essential : essentialType.{u,v} := by
  intro X _ _ _ M _ _ hf hp
  obtain ⟨n,A,i,p,ha,hi,_,hr⟩ := (presentation M).mp ⟨hf,hp⟩
  obtain ⟨E,j,k,hl,hj,hk,hc⟩ := kernel (fun x => LinearMap.range (A x).mulVecLin)
    (Complement.image A ha).1.1
  obtain ⟨S⟩ := (finite E).1
  have mem (m : M) := (Projectives.sections A ha).1 (i m) |>.mp
    (by rw [← hr]; exact ⟨m,rfl⟩)
  let e : M →ₗ[C(X,ℂ)] Γ S := {
    toFun := fun m => ⟨fun x => k x (fun l => i m l x), (S.mem _).mpr (by
      apply (hc id continuous_id _).mpr
      simp only [id_eq, hk _ _ (mem m _)]
      exact continuous_pi fun l => (i m l).continuous)⟩
    map_add' := by
      intro a b
      apply extS S
      intro x
      change k x (fun l => i (a+b) l x) = _ + _
      rw [map_add]
      exact map_add (k x) (fun l => i a l x) (fun l => i b l x)
    map_smul' := by
      intro a b
      apply extS S
      intro x
      change k x (fun l => i (a • b) l x) = _
      rw [map_smul]
      exact map_smul (k x) (a x) (fun l => i b l x) }
  have eq (m : M) (x : X) : j x ((e m).val x) = fun l => i m l x := hk _ _ (mem m x)
  refine ⟨E,S,⟨LinearEquiv.ofBijective e ⟨?_,?_⟩⟩⟩
  · intro a b h
    apply Function.LeftInverse.injective (f := i) (g := p) (fun m => DFunLike.congr_fun hi m)
    funext l
    ext x
    exact congrFun ((eq a x).symm.trans (by rw [h,eq])) l
  · intro s
    have c := (hc id continuous_id _).mp (cont S s)
    let z : Columns X n := fun l => ⟨fun x => j x (s.val x) l,(continuous_apply l).comp c⟩
    have hz : z ∈ LinearMap.range i := by
      rw [hr]
      exact ((Projectives.sections A ha).1 z).mpr fun x => hj x _
    obtain ⟨m,hm⟩ := hz
    refine ⟨m,extS S fun x => ?_⟩
    change k x (fun l => i m l x) = _
    rw [hm]
    exact hl x _

def ev (x : X) : Γ S →+ E.Fiber x where
  toFun s := s.val x
  map_zero' := rfl
  map_add' _ _ := rfl

def gen (r : Realization E N) (j : Fin N) : Γ S :=
  retract S r (Pi.basisFun C(X,ℂ) (Fin N) j)

lemma expansion (r : Realization E N) (s : Γ S) :
    ∑ j, embed S r s j • gen S r j = s := by
  have h := (Pi.basisFun C(X,ℂ) (Fin N)).sum_repr (embed S r s)
  simpa only [Pi.basisFun_repr,map_sum,map_smul,split,gen] using
    congrArg (retract S r) h

lemma evalSurj (r : Realization E N) (x : X) : Function.Surjective (ev S x) :=
  fun v => ⟨retract S r (fun j => .const X (r.i x v j)), r.left x v⟩

def act (h : E.Hom F) : Γ S →ₗ[C(X,ℂ)] Γ T where
  toFun s := ⟨fun x => h.linear x (s.val x),(T.mem _).mpr (hom_cont h id _ (cont S s))⟩
  map_add' _ _ := extS T fun x => map_add (h.linear x) _ _
  map_smul' a s := extS T fun x => map_smul (h.linear x) (a x) (s.val x)

def coord (r : Realization E N) (x : X) (j : Fin N) : E.Fiber x →ₗ[ℂ] ℂ :=
  (LinearMap.proj j).comp (r.i x)

def fiberMap (r : Realization E N) (L : Γ S →ₗ[C(X,ℂ)] Γ T) (x : X) :
    E.Fiber x →ₗ[ℂ] F.Fiber x :=
  ∑ j, (coord r x j).smulRight ((L (gen S r j)).val x)

lemma fiberEq (r : Realization E N) (L : Γ S →ₗ[C(X,ℂ)] Γ T) (x : X) (s : Γ S) :
    fiberMap S T r L x (s.val x) = (L s).val x := by
  have h := congrArg (ev T x) (congrArg L (expansion S r s))
  simp only [map_sum,map_smul] at h
  unfold fiberMap
  rw [LinearMap.sum_apply]
  exact h

theorem full : fullType.{u} := by
  intro X _ _ _ E F S T
  obtain ⟨n,⟨r⟩⟩ := realization E
  obtain ⟨m,⟨q⟩⟩ := realization F
  refine ⟨Equiv.ofBijective (act S T) ⟨?_,?_⟩, fun _ _ _ => rfl⟩
  · intro a b h
    have e : a.linear = b.linear := by
      funext x
      apply LinearMap.ext
      intro v
      obtain ⟨s,hs⟩ := evalSurj S r x v
      rw [← hs]
      exact congrArg (fun L : Γ S →ₗ[C(X,ℂ)] Γ T => (L s).val x) h
    cases a
    cases b
    congr
  · intro L
    have c : Continuous (fun p : E.Total =>
        F.point (E.proj p) (fiberMap S T r L (E.proj p) (E.vector p))) := by
      have a := r.ci E.proj (proj_cont E) E.vector (taut E)
      have b := q.cp E.proj (proj_cont E)
        (fun p => q.i (E.proj p) (fiberMap S T r L (E.proj p) (E.vector p))) (by
          simp only [fiberMap,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,map_smul]
          apply continuous_finsetSum
          intro j _
          exact ((continuous_apply j).comp a).smul
            (((good_iff q _).mp (cont T (L (gen S r j)))).comp (proj_cont E)))
      simpa only [Good,q.left] using b
    exact ⟨⟨fiberMap S T r L,c⟩,LinearMap.ext fun s => extS T fun x => fiberEq S T r L x s⟩

lemma fiberExpansion (r : Realization E N) (x : X) (v : E.Fiber x) :
    ∑ j, coord r x j v • (gen S r j).val x = v := by
  obtain ⟨s,rfl⟩ := evalSurj S r x v
  have h := congrArg (ev S x) (expansion S r s)
  rw [map_sum] at h
  exact h

open TensorProduct

theorem pull : pullType.{u,v} := by
  intro X _ _ _ Y _ _ _ f E S T
  obtain ⟨n,⟨r⟩⟩ := realization E
  let := (ContinuousMap.compRightAlgHom ℂ ℂ f).toRingHom.toAlgebra
  let : Module C(X,ℂ) (Γ T) := Module.compHom _ (algebraMap C(X,ℂ) C(Y,ℂ))
  let : IsScalarTower C(X,ℂ) C(Y,ℂ) (Γ T) := ⟨fun a b s =>
    mul_smul (algebraMap C(X,ℂ) C(Y,ℂ) a) b s⟩
  let g : Γ S →ₗ[C(X,ℂ)] Γ T := {
    toFun := fun s => ⟨fun y => s.val (f y),(T.mem _).mpr
      ((pulled E f id continuous_id _).mpr (((S.mem _).mp s.property).comp f.continuous))⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let e : (C(Y,ℂ) ⊗[C(X,ℂ)] Γ S) →ₗ[C(Y,ℂ)] Γ T :=
    AlgebraTensorModule.lift ((LinearMap.id : C(Y,ℂ) →ₗ[C(Y,ℂ)] C(Y,ℂ)).smulRight g)
  have ce (s : Γ T) : Continuous (fun y => r.i (f y) (s.val y)) :=
    (r.ci E.proj (proj_cont E) E.vector (taut E)).comp
      ((pulled E f id continuous_id _).mp (cont T s))
  let c (j : Fin n) : Γ T →ₗ[C(Y,ℂ)] C(Y,ℂ) := {
    toFun := fun s => ⟨fun y => coord r (f y) j (s.val y),(continuous_apply j).comp (ce s)⟩
    map_add' := fun s t => ContinuousMap.ext fun y =>
      map_add (coord r (f y) j) (s.val y) (t.val y)
    map_smul' := fun a s => ContinuousMap.ext fun y =>
      map_smul (coord r (f y) j) (a y) (s.val y) }
  let d : Γ T →ₗ[C(Y,ℂ)] (C(Y,ℂ) ⊗[C(X,ℂ)] Γ S) :=
    ∑ j, ((AlgebraTensorModule.mk C(X,ℂ) C(Y,ℂ) C(Y,ℂ) (Γ S)).flip (gen S r j)).comp (c j)
  have de : d.comp e = LinearMap.id := by
    apply AlgebraTensorModule.ext
    intro a s
    rw [LinearMap.comp_apply]
    unfold d
    rw [LinearMap.sum_apply]
    change ∑ j, (c j (a • g s)) ⊗ₜ[C(X,ℂ)] gen S r j = a ⊗ₜ[C(X,ℂ)] s
    have eq (j : Fin n) : c j (a • g s) = (embed S r s j) • a := by
      ext y
      change coord r (f y) j (a y • s.val (f y)) = (coord r (f y) j (s.val (f y))) * a y
      rw [map_smul,smul_eq_mul,mul_comm]
    simp_rw [eq,smul_tmul,← tmul_sum,expansion]
  have ed (s : Γ T) : e (d s) = s := by
    apply extS T
    intro y
    change ev T y (e (d s)) = _
    unfold d
    rw [LinearMap.sum_apply,map_sum,map_sum]
    exact fiberExpansion S r (f y) (s.val y)
  exact ⟨LinearEquiv.ofBijective e
    ⟨Function.LeftInverse.injective (g := d) (fun z => DFunLike.congr_fun de z),
     fun s => ⟨_,ed s⟩⟩,fun _ _ _ => rfl⟩

open JointTopology JointTopology.Bundles.Operations Bundle Filter Topology
open scoped Bundle
set_option backward.isDefEq.respectTransparency false

lemma homSection (V W : VBundle ℂ X) (l : ∀ x, V.E x →L[ℂ] W.E x)
    (h : ∀ x (v : ∀ y, V.E y), ContinuousAt (fun y => (⟨y,v y⟩ : V.Total)) x →
      ContinuousAt (fun y => (⟨y,l y (v y)⟩ : W.Total)) x) :
    Continuous (fun x => (⟨x,l x⟩ : (V.hom W).Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id,?_⟩
  change ContinuousAt (fun y => (show V.F →L[ℂ] W.F from
    (chart (V.hom W) x ⟨y,l y⟩).2)) x
  rw [continuousAt_clm_apply]
  intro u
  let e := chart V x
  let d := chart W x
  have a : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have b : x ∈ d.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let v := fun y => e.symm y u
  have hv : ContinuousAt (fun y => (⟨y,v y⟩ : V.Total)) x := by
    apply (e.continuousAt_symm_prodMk_left (v := u) a).congr
    filter_upwards [e.open_baseSet.mem_nhds a] with y hy
    exact (e.mk_symm hy _).symm
  apply ((FiberBundle.continuousAt_totalSpace W.F _).mp (h x v hv)).2.congr
  filter_upwards [e.open_baseSet.mem_nhds a,d.open_baseSet.mem_nhds b] with y hy ky
  have eq : (e ⟨y,v y⟩).2 = u :=
    (e.continuousLinearEquivAt ℂ y hy).apply_symm_apply u
  have he := homEval V W x y ⟨hy,ky⟩ (l y) (v y)
  change (show V.F →L[ℂ] W.F from (chart (V.hom W) x ⟨y,l y⟩).2) (e ⟨y,v y⟩).2 = _ at he
  rw [eq] at he
  exact he.symm

lemma pureCont (V W : VBundle ℂ X) (s : ∀ x, V.E x) (t : ∀ x, W.E x)
    (hs : Continuous (fun x => (⟨x,s x⟩ : V.Total)))
    (ht : Continuous (fun x => (⟨x,t x⟩ : W.Total))) :
    Continuous (fun x => (⟨x,V.tensorEquiv W x (s x ⊗ₜ[ℂ] t x)⟩ : (V.tensor W).Total)) := by
  apply homSection V.dual W
  intro x v hv
  change ∀ y, V.E y →L[ℂ] ℂ at v
  have h := ContinuousAt.clm_bundle_apply (𝕜 := ℂ) (F₁ := V.F) (F₂ := ℂ)
    (E₁ := V.E) (E₂ := Bundle.Trivial X ℂ) (b := id) (ϕ := v) (v := s) hv hs.continuousAt
  have c : ContinuousAt (fun y => v y (s y)) x :=
    ((Trivial.homeomorphProd X ℂ).continuous.continuousAt.comp h).snd
  change ContinuousAt (fun y => (⟨y,v y (s y) • t y⟩ : W.Total)) x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id,?_⟩
  apply (c.smul ((FiberBundle.continuousAt_totalSpace W.F _).mp
    (ht.continuousAt (x := x))).2).congr
  let e := chart W x
  filter_upwards [e.open_baseSet.mem_nhds (show x ∈ e.baseSet from
    FiberBundle.mem_baseSet_trivializationAt _ _ _)] with y hy
  exact (map_smul (e.continuousLinearEquivAt ℂ y hy) (v y (s y)) (t y)).symm

variable (E F)
abbrev Joint (i : ℕ × ℕ) := Level (E.rank.prodMk F.rank) i
abbrev D (i : ℕ × ℕ) := (jointLeft E F i).tensor (jointRight E F i)
variable {i : ℕ × ℕ}
def leftAt (p : Joint E F i) : E.Fiber p.val ≃ₗ[ℂ] (jointLeft E F i).E p :=
  atLevel E _ ⟨p.val,congrArg Prod.fst p.property⟩
def rightAt (p : Joint E F i) : F.Fiber p.val ≃ₗ[ℂ] (jointRight E F i).E p :=
  atLevel F _ ⟨p.val,congrArg Prod.snd p.property⟩

lemma leftGood (s : Fields E) (hs : Good E id s) (i : ℕ × ℕ) :
    Continuous (fun p : Joint E F i =>
      (⟨p,leftAt E F p (s p.val)⟩ : (jointLeft E F i).Total)) := by
  let l : Joint E F i → Level E.rank i.1 := fun p => ⟨p.val,congrArg Prod.fst p.property⟩
  exact (inducing_pullbackTotalSpaceEmbedding (E.part i.1).F (E.part i.1).E l).continuous_iff.mpr
    (continuous_id.prodMk ((level_cont E _ l _).mp (hs.comp continuous_subtype_val)))

lemma rightGood (s : Fields F) (i : ℕ × ℕ) :
    Continuous (fun p : Joint E F i =>
      (⟨p,rightAt E F p (s p.val)⟩ : (jointRight E F i).Total)) ↔
    Continuous (fun p : Joint E F i => F.point p.val (s p.val)) := by
  let l : Joint E F i → Level F.rank i.2 := fun p => ⟨p.val,congrArg Prod.snd p.property⟩
  rw [level_cont F _ l (fun p => s p.val)]
  exact ⟨fun h => (Pullback.continuous_lift (F.part i.2).F (F.part i.2).E l).comp h,
    fun h => (inducing_pullbackTotalSpaceEmbedding (F.part i.2).F (F.part i.2).E l
      ).continuous_iff.mpr (continuous_id.prodMk h)⟩

def raw (p : Joint E F i) : (E.tensor F).Fiber p.val ≃ₗ[ℂ] (D E F i).E p := by
  obtain ⟨x,h⟩ := p
  subst i
  exact (Assembly.fiberEquiv (E.rank.prodMk F.rank) (D E F) x).toLinearEquiv.symm

lemma rawGood (s : Fields (E.tensor F)) (i : ℕ × ℕ) :
    Continuous (fun p : Joint E F i => (⟨p,raw E F p (s p.val)⟩ : (D E F i).Total)) ↔
    Continuous (fun p : Joint E F i => (E.tensor F).point p.val (s p.val)) := by
  let f := E.rank.prodMk F.rank
  let d := D E F
  let y : Joint E F i → Assembly.Base f d (d i).rank :=
    fun p => ⟨p.val,congrArg (fun j => (d j).rank) p.property⟩
  let z (p : Joint E F i) : ((E.tensor F).part (d i).rank).Total :=
    ⟨y p,coordinates (d i) _ rfl (VectorBundle.continuousLinearEquivAt ℂ (d i).F
      (d i).E p (raw E F p (s p.val)))⟩
  have eq (p : Joint E F i) : (E.tensor F).point p.val (s p.val) = ⟨(d i).rank,z p⟩ := by
    obtain ⟨x,h⟩ := p
    subst i
    exact congrArg ((E.tensor F).point x)
      ((Assembly.fiberEquiv f d x).apply_symm_apply (s x)).symm
  simp_rw [eq]
  exact (assemblyCont f d i id continuous_id (fun p => raw E F p (s p.val))).trans
    ((Topology.IsEmbedding.sigmaMk («σ» := fun j => ((E.tensor F).part j).Total)
      (i := (d i).rank)).isInducing.continuous_iff (f := z))

lemma pureGood (s : Fields E) (t : Fields F) (hs : Good E id s) (ht : Good F id t) :
    Good (E.tensor F) id (fun x => E.tensorEquiv F x (s x ⊗ₜ[ℂ] t x)) := by
  apply discreteLocal (E.rank.prodMk F.rank)
  intro i
  apply (rawGood E F (fun x => E.tensorEquiv F x (s x ⊗ₜ[ℂ] t x)) i).mp
  have a := pureCont (jointLeft E F i) (jointRight E F i)
    (fun p => leftAt E F p (s p.val)) (fun p => rightAt E F p (t p.val))
    (leftGood E F s hs i) ((rightGood E F t i).mpr (ht.comp continuous_subtype_val))
  apply a.congr
  rintro ⟨x,h⟩
  subst i
  let p : Joint E F (E.rank x,F.rank x) := ⟨x,rfl⟩
  let u := (jointLeft E F _).tensorEquiv (jointRight E F _) p (s x ⊗ₜ[ℂ] t x)
  exact congrArg (fun w => (⟨p,w⟩ : (D E F _).Total))
    ((Assembly.fiberEquiv (E.rank.prodMk F.rank) (D E F) x).symm_apply_apply u).symm

variable {E F}
def localCoord (r : Realization E N) (j : Fin N) (p : Joint E F i) :
    (jointLeft E F i).E p →L[ℂ] ℂ :=
  ((coord r p.val j).comp (leftAt E F p).symm.toLinearMap).toContinuousLinearMap

lemma localCoordCont (r : Realization E N) (j : Fin N) (i : ℕ × ℕ) :
    Continuous (fun p : Joint E F i =>
      (⟨p,localCoord r j p⟩ : (jointLeft E F i).dual.Total)) := by
  apply homSection (jointLeft E F i) (VBundle.scalar ℂ _)
  intro p v hv
  let l : Joint E F i → Level E.rank i.1 := fun q => ⟨q.val,congrArg Prod.fst q.property⟩
  have a := (Pullback.continuous_lift (E.part i.1).F (E.part i.1).E l).continuousAt.comp hv
  have b : ContinuousAt (fun q : Joint E F i =>
      E.point q.val ((leftAt E F q).symm (v q))) p := by
    apply (continuous_sigmaMk.continuousAt.comp a).congr
    filter_upwards [] with q
    change _ = E.point (l q).val ((leftAt E F q).symm (v q))
    rw [level_point E _ (l q)]
    exact congrArg (fun w => (⟨i.1,⟨l q,w⟩⟩ : E.Total)) ((leftAt E F q).apply_symm_apply (v q)).symm
  have c : ContinuousAt (fun q => localCoord r j q (v q)) p :=
    (continuous_apply j).continuousAt.comp
      ((r.ci E.proj (proj_cont E) E.vector (taut E)).continuousAt.comp b)
  exact (Trivial.homeomorphProd (Joint E F i) ℂ).symm.continuous.continuousAt.comp
    (continuousAt_id.prodMk_nhds c)

def contractionAt (F : B X) (r : Realization E N) (j : Fin N) (x : X) :
    (E.tensor F).Fiber x →ₗ[ℂ] F.Fiber x :=
  let p : Joint E F (E.rank x,F.rank x) := ⟨x,rfl⟩
  { toFun := fun w =>
      (show (jointLeft E F _).dual.E p →L[ℂ] (jointRight E F _).E p from
        raw E F p w) (localCoord r j p)
    map_add' := by intro a b; rw [map_add]; rfl
    map_smul' := by intro a b; rw [map_smul]; rfl }

lemma contractionGood (r : Realization E N) (j : Fin N) (s : Fields (E.tensor F))
    (hs : Good (E.tensor F) id s) :
    Good F id (fun x => contractionAt F r j x (s x)) := by
  apply discreteLocal (E.rank.prodMk F.rank)
  intro i
  apply (rightGood E F (fun x => contractionAt F r j x (s x)) i).mp
  have a := (rawGood E F s i).mpr (hs.comp continuous_subtype_val)
  let V := (jointLeft E F i).dual
  let W := jointRight E F i
  have c := Continuous.clm_bundle_apply (𝕜 := ℂ) (F₁ := V.F) (F₂ := W.F)
    (E₁ := V.E) (E₂ := W.E) (b := id) (ϕ := fun p => raw E F p (s p.val))
    (v := fun p => localCoord r j p) a (localCoordCont r j i)
  apply c.congr
  rintro ⟨x,h⟩
  subst i
  rfl

lemma contractionPure (r : Realization E N) (j : Fin N) (x : X) (v : E.Fiber x) (w : F.Fiber x) :
    contractionAt F r j x (E.tensorEquiv F x (v ⊗ₜ[ℂ] w)) = coord r x j v • w := by
  let p : Joint E F (E.rank x,F.rank x) := ⟨x,rfl⟩
  let u := (jointLeft E F _).tensorEquiv (jointRight E F _) p (v ⊗ₜ[ℂ] w)
  exact congrArg (fun a : (jointLeft E F _).dual.E p →L[ℂ] (jointRight E F _).E p =>
    a (localCoord r j p))
    ((Assembly.fiberEquiv (E.rank.prodMk F.rank) (D E F) x).symm_apply_apply u)

lemma tensorExpansion (r : Realization E N) (x : X) (z : (E.tensor F).Fiber x) :
    ∑ j, E.tensorEquiv F x ((gen S r j).val x ⊗ₜ[ℂ] contractionAt F r j x z) = z := by
  obtain ⟨a,rfl⟩ := (E.tensorEquiv F x).surjective z
  induction a using TensorProduct.inductionOn with
  | tmul v w =>
    simp_rw [contractionPure,← smul_tmul,← map_sum,← sum_tmul,fiberExpansion]
  | add a b ha hb =>
    simp only [map_add,tmul_add,Finset.sum_add_distrib,ha,hb]

variable (U : Sections (E.tensor F))

def pureSection (s : Γ S) (t : Γ T) : Γ U :=
  ⟨fun x => E.tensorEquiv F x (s.val x ⊗ₜ[ℂ] t.val x),
    (U.mem _).mpr (pureGood E F _ _ (cont S s) (cont T t))⟩

def tensorMap : (Γ S ⊗[C(X,ℂ)] Γ T) →ₗ[C(X,ℂ)] Γ U :=
  TensorProduct.lift (LinearMap.mk₂ C(X,ℂ) (pureSection S T U)
    (by
      intro a b t
      apply extS U
      intro x
      change E.tensorEquiv F x ((a.val x + b.val x) ⊗ₜ[ℂ] t.val x) = _
      rw [add_tmul,map_add]
      rfl)
    (by
      intro a s t
      apply extS U
      intro x
      change E.tensorEquiv F x ((a x • s.val x) ⊗ₜ[ℂ] t.val x) = _
      rw [← smul_tmul',map_smul]
      rfl)
    (by
      intro s a b
      apply extS U
      intro x
      change E.tensorEquiv F x (s.val x ⊗ₜ[ℂ] (a.val x + b.val x)) = _
      rw [tmul_add,map_add]
      rfl)
    (by
      intro a s t
      apply extS U
      intro x
      change E.tensorEquiv F x (s.val x ⊗ₜ[ℂ] (a x • t.val x)) = _
      rw [tmul_smul,map_smul]
      rfl))

def contractSection (r : Realization E N) (j : Fin N) : Γ U →ₗ[C(X,ℂ)] Γ T where
  toFun s := ⟨fun x => contractionAt F r j x (s.val x),
    (T.mem _).mpr (contractionGood r j _ (cont U s))⟩
  map_add' s t := extS T fun x => map_add (contractionAt F r j x) (s.val x) (t.val x)
  map_smul' a s := extS T fun x => map_smul (contractionAt F r j x) (a x) (s.val x)

theorem tensor : tensorType.{u} := by
  intro X _ _ _ E F S T U
  obtain ⟨n,⟨r⟩⟩ := realization E
  let e := tensorMap S T U
  let d : Γ U →ₗ[C(X,ℂ)] (Γ S ⊗[C(X,ℂ)] Γ T) :=
    ∑ j, (TensorProduct.mk C(X,ℂ) (Γ S) (Γ T) (gen S r j)).comp (contractSection T U r j)
  have de : d.comp e = LinearMap.id := by
    apply TensorProduct.ext'
    intro s t
    rw [LinearMap.comp_apply]
    unfold d
    rw [LinearMap.sum_apply]
    change ∑ j, gen S r j ⊗ₜ[C(X,ℂ)] contractSection T U r j (e (s ⊗ₜ[C(X,ℂ)] t)) =
      s ⊗ₜ[C(X,ℂ)] t
    have eq (j : Fin n) : contractSection T U r j (e (s ⊗ₜ[C(X,ℂ)] t)) = embed S r s j • t :=
      extS T fun x => contractionPure r j x (s.val x) (t.val x)
    simp_rw [eq,← smul_tmul,← sum_tmul,expansion]
  have ed (s : Γ U) : e (d s) = s := by
    apply extS U
    intro x
    change ev U x (e (d s)) = _
    unfold d
    rw [LinearMap.sum_apply,map_sum,map_sum]
    exact tensorExpansion S r x (s.val x)
  exact ⟨LinearEquiv.ofBijective e
    ⟨Function.LeftInverse.injective (g := d) (fun z => DFunLike.congr_fun de z),
     fun s => ⟨_,ed s⟩⟩,fun _ _ _ => rfl⟩

end IndexGeometry.TOP05.Swan
