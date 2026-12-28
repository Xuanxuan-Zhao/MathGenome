import Mathlib.LinearAlgebra.Basis.SMul
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCellCoh
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveProducts
import Mathlib.LinearAlgebra.DirectSum.Basis
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCells

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
open CategoryTheory P202Specs P202Specs.CupProduct P202.Cellular
open JointTopology.Bundles.Grass JointTopology.Bundles.Projective
open JointTopology.Homotopy JointTopology.Homotopy.HCG JointTopology.ProjectiveRingSpec
namespace JointTopology.ProjectiveProducts
open Set Schubert
abbrev WeakProduct (K : Type) [RCLike K] (r : ℕ) :=
  JointTopology.Homotopy.HCG.K (Fin r → Line K)

/-- Use the product CW structure on the compactly generated refinement. Every
cell below the first omitted dimension lies in the finite subcomplex. -/
theorem productCells (K : Type) [RCLike K] (r : ℕ) :
    ∃ _ : CWStructure (WeakProduct K r), ∀ n : ℕ,
      ∃ D : Subcomplex (WeakProduct K r),
        (∀ x, x ∈ D.carrier ↔ forgetK x ∈ range (stages K n r)) ∧
        ∀ k, k < Module.finrank ℝ K * (n+1) →
          ∀ c : Cell (WeakProduct K r) k, openCell _ k c ⊆ D.carrier := by
  obtain ⟨M, _⟩ := Schubert.ordinary K
  letI := (M 1).cw
  let F := fun _ : Fin r => Line K
  obtain ⟨q,hq,_⟩ := HCells.disks
  obtain ⟨cw,a,_,ha,sub⟩ := HCells.product F q hq
    (fun k c => (HCells.ordering _ _ c.property).some)
  refine ⟨cw, ?_⟩
  intro n
  obtain ⟨A,hA,hc,_⟩ := (M 1).stages (n+1)
  obtain ⟨_,D,_,hd,_⟩ := sub (fun _ => A)
  refine ⟨D, ?_, ?_⟩
  · intro x
    rw [hd]
    simp only [hA]
    constructor
    · intro h
      choose y hy using h
      exact ⟨y, funext hy⟩
    · rintro ⟨y,hy⟩ i
      exact ⟨y i, congrFun hy i⟩
  · intro k hk c
    obtain ⟨b,rfl⟩ := (a k).surjective c
    intro x hx
    apply (hd x).mpr
    intro i
    have hi := (ha k b x).mp hx i
    have le : (b.val i).1 ≤ k := by
      refine le_trans ?_ b.property.le
      exact Finset.single_le_sum (f := HCells.dim F b.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have sel : (b.val i).2 ∈ A.cells (b.val i).1 := by
      apply (hc _ _).mpr
      intro j
      have hdim := (M 1).dimension _ (b.val i).2
      simp only [dim, Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero] at hdim
      rw [Subsingleton.elim j (0 : Fin 1)]
      exact lt_of_mul_lt_mul_left (hdim.trans_lt (le.trans_lt hk)) (Nat.zero_le _)
    exact mem_iUnion₂.mpr ⟨_, ⟨_,sel⟩, hi⟩

theorem weak : weakType := by
  intro K _ r
  obtain ⟨cw,_⟩ := productCells K r
  exact ⟨⟨cw⟩, HCGMaps.simplices _⟩
section Transfer
def exponentEquiv {r d k n : ℕ} (hd : 0 < d) (hn : k ≤ n) :
    Exponents r d k (· ≤ n) ≃ Exponents r d k (fun _ => True) where
  toFun a := ⟨a.val,fun _ => trivial,a.property.2⟩
  invFun a := ⟨a.val,fun i => by
    have h : d * a.val i ≤ ∑ j, d * a.val j :=
      Finset.single_le_sum (f := fun j => d * a.val j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [a.property.2] at h
    exact (Nat.le_mul_of_pos_left _ hd).trans (h.trans hn),a.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {K R : Type} [RCLike K] [CommRing R] {d : ℕ}
  (μ : NaturalCohomologyRing.{0,0} R) (v : H R (infinite K) d)

/-- In degree k the truncations on exponents are vacuous once n ≥ k. -/
theorem productsOfStages (hd : 0 < d)
    (stable : ∀ r k, ∃ n, k ≤ n ∧ Function.Bijective (hPullback R (stages K n r) k))
    (finite : ∀ r n, Presentation μ (hPullback R (stage K n) d v) r (· ≤ n)) :
    Products μ v := by
  intro r
  let Y := power (infinite K) r
  let Z := fun n => power (X K n) r
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  letI : ∀ n, DirectSum.GRing (H R (Z n)) := fun n => (μ.ring (Z n)).gradedRing
  letI : ∀ n, DirectSum.GAlgebra R (H R (Z n)) := fun n => (μ.ring (Z n)).algebra
  let x := fun i : Fin r => DirectSum.of (H R Y) d (hPullback R (proj (infinite K) i) d v)
  let y := fun n (i : Fin r) => DirectSum.of (H R (Z n)) d
    (hPullback R (proj (X K n) i) d (hPullback R (stage K n) d v))
  have res (n) (i : Fin r) : μ.pullback (stages K n r) (x i) = y n i := by
    dsimp only [x,y]
    rw [μ.pullback_homogeneous, LerayHirsch.compH, LerayHirsch.compH]
    rfl
  refine ⟨⟨?_,fun _ _ h => False.elim (h trivial),?_⟩,finite r⟩
  · intro i j
    obtain ⟨n,_,hn⟩ := stable r (d+d)
    have h : μ.pullback (stages K n r) (x i * x j) =
        μ.pullback (stages K n r) (x j * x i) := by
      rw [map_mul,map_mul,res,res]
      exact (finite r n).1 i j
    change x i * x j = x j * x i
    dsimp only [x] at h ⊢
    rw [DirectSum.of_mul_of,DirectSum.of_mul_of,μ.pullback_homogeneous,
      μ.pullback_homogeneous] at h
    rw [DirectSum.of_mul_of,DirectSum.of_mul_of]
    exact congrArg _ (hn.1 (DirectSum.of_injective _ h))
  · intro k
    obtain ⟨n,kn,hn⟩ := stable r k
    obtain ⟨b,hb⟩ := (finite r n).2.2 k
    let e := LinearEquiv.ofBijective _ hn
    let t := exponentEquiv (r := r) hd kn
    refine ⟨(b.map e.symm).reindex t, ?_⟩
    intro a
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    have h := hb (t.symm a)
    have eq : μ.pullback (stages K n r) ((List.ofFn fun i => x i ^ a.val i).prod) =
        DirectSum.of _ k (b (t.symm a)) := by
      rw [map_list_prod, List.map_ofFn, h]
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext i
      rw [Function.comp_apply, map_pow, res]
      rfl
    -- The ordered product is homogeneous of the stated degree.
    have hom : ∃ z : H R Y k, (List.ofFn fun i => x i ^ a.val i).prod =
        DirectSum.of _ k z := by
      let w := fun i : Fin r => hPullback R (proj (infinite K) i) d v
      let deg := fun i : Fin r => a.val i • d
      have he : (List.finRange r).dProdIndex deg = k := by
        rw [List.dProdIndex_eq_map_sum, ← List.ofFn_eq_map, Fin.sum_ofFn]
        simpa only [deg, smul_eq_mul, mul_comm] using a.property.2
      dsimp only [x]
      simp_rw [DirectSum.ofPow]
      rw [DirectSum.list_prod_ofFn_of_eq_dProd]
      generalize hz : (List.finRange r).dProd deg (fun i =>
        GradedMonoid.GMonoid.gnpow (a.val i) (w i)) = z
      have shift {i j : ℕ} (hij : i = j) (w : H R Y i) :
          ∃ u : H R Y j, DirectSum.of _ i w = DirectSum.of _ j u := by
        subst j
        exact ⟨w,rfl⟩
      exact shift he z
    obtain ⟨z,hz⟩ := hom
    rw [hz,μ.pullback_homogeneous] at eq
    change _ = (List.ofFn fun i => x i ^ a.val i).prod
    rw [hz]
    exact congrArg _ (e.symm_apply_eq.mpr (DirectSum.of_injective _ eq).symm)
end Transfer
section Products
abbrev Slot (d n k : ℕ) := {i : ℕ × Fin (n+1) // i.1 + d * i.2.val = k}
abbrev Block (r d n k : ℕ) :=
  Σ i : Slot d n k, Exponents r d i.val.1 (· ≤ n)
def appendExponent {r d n k : ℕ} (a : Block r d n k) :
    Exponents (r+1) d k (· ≤ n) :=
  ⟨Fin.snoc a.2.val a.1.val.2.val,by
    intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact Nat.le_of_lt_succ a.1.val.2.isLt
    | cast i => rw [Fin.snoc_castSucc]; exact a.2.property.1 i,by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, a.2.property.2]
    exact a.1.property⟩

def appendEquiv (r d n k : ℕ) : Block r d n k ≃ Exponents (r+1) d k (· ≤ n) :=
  Equiv.ofBijective appendExponent (by
    constructor
    · rintro ⟨⟨⟨p,j⟩,hp⟩,a⟩ ⟨⟨⟨q,l⟩,hq⟩,b⟩ eq
      have h := congrArg Subtype.val eq
      change (Fin.snoc a.val j.val : Fin (r+1) → ℕ) = Fin.snoc b.val l.val at h
      have hj := congrFun h (Fin.last r)
      simp only [Fin.snoc_last] at hj
      cases Fin.ext hj
      have pq : p = q := Nat.add_right_cancel (hp.trans hq.symm)
      subst q
      have ab : a = b := Subtype.ext (funext fun i => by
        simpa only [Fin.snoc_castSucc] using congrFun h i.castSucc)
      subst b
      rfl
    · intro a
      let j : Fin (n+1) := ⟨a.val (Fin.last r),Nat.lt_succ_of_le (a.property.1 _)⟩
      let p := ∑ i : Fin r, d * a.val i.castSucc
      have hp : p + d * j.val = k := by
        have h := a.property.2
        rw [Fin.sum_univ_castSucc] at h
        exact h
      refine ⟨⟨⟨(p,j),hp⟩,⟨fun i => a.val i.castSucc,fun i => a.property.1 _,rfl⟩⟩,?_⟩
      apply Subtype.ext
      funext i
      change (Fin.snoc (fun t : Fin r => a.val t.castSucc) j.val : Fin (r+1) → ℕ) i = _
      cases i using Fin.lastCases with
      | last => exact Fin.snoc_last _ _
      | cast i => exact Fin.snoc_castSucc _ _ _)

lemma basisSingle {ι R : Type} [CommRing R] [DecidableEq ι] {M : ι → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {η : ι → Type}
    (b : ∀ i, Module.Basis (η i) R (M i)) (i : ι) (j : η i) :
    DFinsupp.basis b ⟨i,j⟩ = DirectSum.lof R ι M i (b i j) := by
  apply (DFinsupp.basis b).repr.injective
  rw [Module.Basis.repr_self]
  change _ = (DFinsupp.basis b).repr (DFinsupp.single i (b i j))
  simp [DFinsupp.basis]
  rw [Equiv.eq_symm_apply, sigmaFinsuppEquivDFinsupp_single]

def initMap (Y : TopCat.{0}) (r : ℕ) : power Y (r+1) ⟶ power Y r :=
  TopCat.ofHom ⟨fun x i => x i.castSucc, continuous_pi fun i => continuous_apply _⟩

def join (Y : TopCat.{0}) (r : ℕ) : ((Fin r → Y) × Y) ≃ₜ (Fin (r+1) → Y) where
  toFun x := Fin.snoc x.1 x.2
  invFun x := (fun i => x i.castSucc, x (Fin.last r))
  left_inv x := by simp
  right_inv x := Fin.snoc_init_self x
  continuous_toFun := by
    apply continuous_pi
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using
        (continuous_snd : Continuous (fun x : (Fin r → Y) × Y => x.2))
    | cast i => simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_fst
  continuous_invFun := (continuous_pi fun i => continuous_apply _).prodMk (continuous_apply _)
variable {R : Type} [CommRing R] {Y : TopCat.{0}} {d n r : ℕ}
    (μ : NaturalCohomologyRing.{0,0} R) (v : H R Y d)

def Monomials (r n : ℕ) : Prop :=
  letI := (μ.ring (power Y r)).gradedRing
  let x := fun i : Fin r => DirectSum.of (H R (power Y r)) d (hPullback R (proj Y i) d v)
  ∀ k, ∃ b : Module.Basis (Exponents r d k (· ≤ n)) R (H R (power Y r) k),
    ∀ a, DirectSum.of _ k (b a) = (List.ofFn fun i => x i ^ a.val i).prod

abbrev Pieces (R : Type) [CommRing R] (Y : TopCat.{0}) (d n k : ℕ) (i : Slot d n k) :=
  H R Y i.val.1

lemma monomialStep (h : Monomials μ v r n)
    (w : ∀ j : Fin (n+1), H R Y (d * j.val))
    (hw : letI := (μ.ring Y).gradedRing
          ∀ j, DirectSum.of _ _ (w j) = (DirectSum.of _ d v)^j.val)
    (formula : ∀ k, ∃ e : DirectSum (Slot d n k) (Pieces R (power Y r) d n k) ≃ₗ[R]
        H R (power Y (r+1)) k,
      ∀ (p : ℕ) (j : Fin (n+1)) (hp : p + d * j.val = k) (a : H R (power Y r) p),
        e (DirectSum.lof R _ (Pieces R (power Y r) d n k) ⟨(p,j), hp⟩ a) =
          hp ▸ (μ.ring (power Y (r+1))).product p (d*j.val) (hPullback R (initMap Y r) p a)
            (hPullback R (proj Y (Fin.last r)) _ (w j))) :
    Monomials μ v (r+1) n := by
  classical
  let U := power Y r
  let W := power Y (r+1)
  letI := (μ.ring U).gradedRing
  letI := (μ.ring U).algebra
  letI := (μ.ring W).gradedRing
  letI := (μ.ring W).algebra
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  let x := fun i : Fin r => DirectSum.of (H R U) d (hPullback R (proj Y i) d v)
  let y := fun i : Fin (r+1) => DirectSum.of (H R W) d (hPullback R (proj Y i) d v)
  change ∀ k, ∃ b : Module.Basis (Exponents r d k (· ≤ n)) R (H R U k),
    ∀ a, DirectSum.of _ k (b a) = (List.ofFn fun i => x i ^ a.val i).prod at h
  choose b hb using h
  intro k
  obtain ⟨e,he⟩ := formula k
  let B := fun i : Slot d n k => b i.val.1
  refine ⟨((DFinsupp.basis B).map e).reindex (appendEquiv r d n k), ?_⟩
  intro a
  obtain ⟨⟨⟨⟨p,j⟩,hp⟩,u⟩,rfl⟩ := (appendEquiv r d n k).surjective a
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply, basisSingle]
  change p + d * j.val = k at hp
  subst k
  refine (congrArg (DirectSum.of (H R W) _) (he p j rfl (b p u))).trans ?_
  change DirectSum.of _ _ ((μ.ring W).product _ _ _ _) =
    (List.ofFn fun i => y i ^ (Fin.snoc u.val j.val : Fin (r+1) → ℕ) i).prod
  rw [← (μ.ring W).product_eq, ← DirectSum.of_mul_of, ← μ.pullback_homogeneous,
    ← μ.pullback_homogeneous,hw, map_pow,μ.pullback_homogeneous (proj Y (Fin.last r)),List.ofFn_succ',List.prod_concat]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  congr 1
  change μ.pullback (initMap Y r) (DirectSum.of _ p (b p u)) = _
  rw [hb,map_list_prod,List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  rw [Function.comp_apply,map_pow]
  dsimp only [x,y]
  rw [μ.pullback_homogeneous,LerayHirsch.compH]
  rfl

open P202.Cellular P202Specs.AlexanderWhitney

lemma zeroFactors
    (unitBasis : letI := (μ.ring (power Y 0)).gradedRing
                 Function.Bijective (fun a : R => a • (1 : HStar R (power Y 0)))) :
    Monomials μ v 0 n := by
  let U := power Y 0
  letI := (μ.ring U).gradedRing
  let g := (GradedMonoid.GOne.one : H R U 0)
  have one : DirectSum.of _ 0 g = (1 : HStar R U) := rfl
  intro k
  by_cases hk : k = 0
  · subst k
    let I := Exponents 0 d 0 (· ≤ n)
    letI : Unique I := ⟨⟨⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩⟩,fun _ => Subsingleton.elim _ _⟩
    let f : R →ₗ[R] H R U 0 := (LinearMap.id : R →ₗ[R] R).smulRight g
    have hf (a : R) : DirectSum.of _ 0 (f a) = a • (1 : HStar R U) := by
      change DirectSum.of _ 0 (a • g) = _
      rw [DirectSum.of_smul,one]
    have bij : Function.Bijective f := by
      constructor
      · intro a b h
        apply unitBasis.1
        exact (hf a).symm.trans ((congrArg _ h).trans (hf b))
      · intro z
        obtain ⟨a,ha⟩ := unitBasis.2 (DirectSum.of _ 0 z)
        exact ⟨a,DirectSum.of_injective _ ((hf a).trans ha)⟩
    refine ⟨(Module.Basis.singleton I R).map (LinearEquiv.ofBijective f bij),?_⟩
    intro a
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply,List.ofFn_zero,List.prod_nil]
    exact (hf 1).trans (one_smul _ _)
  · haveI : IsEmpty (Exponents 0 d k (· ≤ n)) :=
      ⟨fun a => hk (by simpa using a.property.2.symm)⟩
    have hz (z : H R U k) : z = 0 := by
      obtain ⟨a,ha⟩ := unitBasis.2 (DirectSum.of _ k z)
      change a • (1 : HStar R U) = _ at ha
      rw [← one,← DirectSum.of_smul] at ha
      have h := congrArg (DirectSum.component R ℕ (H R U) k) ha
      change DirectSum.component R ℕ (H R U) k (DirectSum.lof R ℕ (H R U) 0 (a • g)) =
        DirectSum.component R ℕ (H R U) k (DirectSum.lof R ℕ (H R U) k z) at h
      rw [DirectSum.component.lof_self, DirectSum.component.of, dite_eq_right (Ne.symm hk)] at h
      exact h.symm
    letI : Subsingleton (H R U k) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact ⟨Module.Basis.empty _,fun a => isEmptyElim a⟩

open JointTopology.Bundles.Projective JointTopology.Bundles.Grass
open JointTopology.ProjectiveRingSpec
lemma emptyUnit (Y : TopCat.{0}) :
    letI := (μ.ring (power Y 0)).gradedRing
    Function.Bijective (fun a : R => a • (1 : HStar R (power Y 0))) := by
  letI := (μ.ring (power Y 0)).gradedRing
  letI := (μ.ring (power Y 0)).algebra
  letI := (μ.ring (X ℂ 0)).gradedRing
  letI := (μ.ring (X ℂ 0)).algebra
  obtain ⟨c⟩ := P202.CupProduct.cohomologyRing.{0,0} ℤ
  obtain ⟨e,he,_⟩ := exists_complexComparison
  obtain ⟨u,_,_,_,_,hu⟩ := ProjectiveRing.complex c 0 (e 0) (he 0)
  obtain ⟨w,_,bij⟩ := ProjectiveRing.coefficients 0 u (c.ring _) hu R (μ.ring _)
  let pe : R ≃ (Fin 1 → R) := (Equiv.funUnique (Fin 1) R).symm
  have hb : Function.Bijective (fun a : R => a • (1 : HStar R (X ℂ 0))) := by
    have h := bij.comp pe.bijective
    have heq : (fun a : R => ∑ i : Fin 1, pe a i • (DirectSum.of _ 2 w)^i.val) =
        (fun a : R => a • (1 : HStar R (X ℂ 0))) := by
      funext a
      rw [Fin.sum_univ_one,Fin.val_zero,pow_zero]
      rfl
    rw [← heq]
    exact h
  letI : Unique (Lines ℂ 0) := ((Schubert.start ℂ).2 1).some
  let t : (Fin 0 → Y) ≃ₜ Lines ℂ 0 :=
    { toFun := fun _ => default
      invFun := fun _ => Fin.elim0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  let i : power Y 0 ≅ X ℂ 0 := TopCat.isoOfHomeo t
  have h := (LerayHirsch.starEquiv μ i).bijective.comp hb
  change Function.Bijective (fun a : R => μ.pullback i.hom (a • (1 : HStar R (X ℂ 0)))) at h
  simpa only [map_smul,map_one] using h

/-- Append one projective factor and use the powers from the last projection
as the fibre basis in the product case of Leray–Hirsch. -/
lemma finiteInduction [CWStructure Y] [Finite (Σ i, Cell Y i)]
    (w : ∀ j : Fin (n+1), H R Y (d * j.val))
    (hw : letI := (μ.ring Y).gradedRing
          ∀ j, DirectSum.of _ _ (w j) = (DirectSum.of _ d v)^j.val)
    (basis : Module.Basis (Fin (n+1)) R (HStar R Y))
    (hb : ∀ j, basis j = DirectSum.of _ _ (w j)) (m : ℕ) :
    Monomials μ v m n := by
  induction m with
  | zero => exact zeroFactors μ v (emptyUnit μ Y)
  | succ m ih =>
    apply monomialStep μ v ih w hw
    let e : productSpace (power Y m) Y ≅ power Y (m+1) := TopCat.isoOfHomeo (join Y m)
    have he : e.hom ≫ initMap Y m = firstProjection _ _ := by
      ext z i
      change (Fin.snoc z.1 z.2 : Fin (m+1) → Y) i.castSucc = z.1 i
      exact Fin.snoc_castSucc _ _ _
    apply LerayHirsch.formulaOfProduct μ (Module.Free.of_basis basis)
      (Module.Finite.of_basis basis) (initMap Y m) (fun j : Fin (n+1) => d * j.val)
      (fun j => hPullback R (proj Y (Fin.last m)) _ (w j)) e he
    intro x
    refine ⟨basis, fun j => ?_⟩
    have iden : (BLerayLocal.fiber (power Y m) Y x ≫ e.hom) ≫ proj Y (Fin.last m) = 𝟙 Y := by
      ext z
      change (Fin.snoc x z : Fin (m+1) → Y) (Fin.last m) = z
      exact Fin.snoc_last _ _
    rw [LerayHirsch.compH, iden, hb]
    unfold hPullback
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl

lemma finitePresentation (mon : Monomials μ v r n)
    (sign : (-1 : R)^(d*d) = 1)
    (nil : letI := (μ.ring Y).gradedRing
           (DirectSum.of _ d v)^(n+1) = 0) :
    Presentation μ v r (· ≤ n) := by
  let U := power Y r
  letI := (μ.ring U).gradedRing
  letI := (μ.ring U).algebra
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  refine ⟨?_, ?_, mon⟩
  · intro i j
    let a := hPullback R (proj Y i) d v
    let b := hPullback R (proj Y j) d v
    change DirectSum.of _ d a * DirectSum.of _ d b = DirectSum.of _ d b * DirectSum.of _ d a
    rw [DirectSum.of_mul_of, DirectSum.of_mul_of, (μ.ring U).product_eq,
      (μ.ring U).product_eq]
    refine (DirectSum.of_eq_of_gradedMonoid_eq ((μ.ring U).graded_commutative d d a b)).trans ?_
    rw [← Int.cast_smul_eq_zsmul R,Int.cast_pow,Int.cast_neg,Int.cast_one,sign,one_smul]
  · intro i m hm
    change DirectSum.of _ d (hPullback R (proj Y i) d v) ^ m = 0
    have le : n+1 ≤ m := Nat.lt_of_not_ge hm
    rw [← μ.pullback_homogeneous, ← map_pow, pow_eq_zero_of_le le nil,
      map_zero]

lemma powers (i : ℕ) :
    letI := (μ.ring Y).gradedRing
    ∃ z : H R Y (d*i), DirectSum.of _ _ z = (DirectSum.of _ d v)^i := by
  letI := (μ.ring Y).gradedRing
  rw [DirectSum.ofPow]
  have shift {a b : ℕ} (h : a = b) (u : H R Y a) :
      ∃ z : H R Y b, DirectSum.of _ _ z = DirectSum.of _ _ u := by
    subst b
    exact ⟨u,rfl⟩
  exact shift (by rw [smul_eq_mul,mul_comm]) _

def PowerBasis (n : ℕ) : Prop :=
  letI := (μ.ring Y).gradedRing
  Function.Bijective (fun c : Fin (n+1) → R => ∑ i, c i • (DirectSum.of _ d v)^i.val)

lemma powerBasisData (h : PowerBasis μ v n) :
    letI := (μ.ring Y).gradedRing
    ∃ b : Module.Basis (Fin (n+1)) R (HStar R Y),
      ∀ i, b i = (DirectSum.of _ d v)^i.val := by
  letI := (μ.ring Y).gradedRing
  let f : (Fin (n+1) → R) →ₗ[R] HStar R Y :=
    { toFun c := ∑ i, c i • (DirectSum.of _ d v)^i.val
      map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
      map_smul' a b := by simp [Finset.smul_sum,smul_smul] }
  let e := LinearEquiv.ofBijective f h
  refine ⟨(Pi.basisFun R (Fin (n+1))).map e, fun i => ?_⟩
  rw [Module.Basis.map_apply,Pi.basisFun_apply]
  change (∑ j : Fin (n+1), (Pi.single i (1 : R) : Fin (n+1) → R) j • (DirectSum.of _ d v)^j.val) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

lemma powerNil (hd : 0 < d) (h : PowerBasis μ v n) :
    letI := (μ.ring Y).gradedRing
    (DirectSum.of _ d v)^(n+1) = 0 := by
  letI := (μ.ring Y).gradedRing
  obtain ⟨z,hz⟩ := powers μ v (n+1)
  obtain ⟨a,ha⟩ := h.2 (DirectSum.of _ _ z)
  let p := DirectSum.component R ℕ (H R Y) (d*(n+1))
  have van (i : Fin (n+1)) : p ((DirectSum.of _ d v)^i.val) = 0 := by
    obtain ⟨x,hx⟩ := powers μ v i.val
    rw [← hx]
    change p (DirectSum.lof R ℕ (H R Y) _ x) = 0
    exact (DirectSum.component.of R (d*(n+1)) (d*i.val) x).trans
      (dite_eq_right (Nat.mul_lt_mul_of_pos_left i.isLt hd).ne)
  have hh := congrArg p ha
  change p (∑ i, a i • (DirectSum.of _ d v)^i.val) =
    p (DirectSum.lof R ℕ (H R Y) _ z) at hh
  simp only [map_sum,map_smul,van,smul_zero,Finset.sum_const_zero] at hh
  rw [← hz, show z = 0 from (DirectSum.component.lof_self R _ z).symm.trans hh.symm, map_zero]

theorem finitePowers [CWStructure Y] [Finite (Σ i, Cell Y i)]
    (hd : 0 < d) (sign : (-1 : R)^(d*d) = 1) (h : PowerBasis μ v n) (m : ℕ) :
    Presentation μ v m (· ≤ n) := by
  letI := (μ.ring Y).gradedRing
  obtain ⟨b,hb⟩ := powerBasisData μ v h
  choose w hw using fun i : Fin (n+1) => powers μ v i.val
  apply finitePresentation μ v _ sign (powerNil μ v hd h)
  exact finiteInduction μ v w hw b (fun i => (hb i).trans (hw i).symm) m

theorem allPowers {K : Type} [RCLike K] (x : H R (infinite K) d)
    (hd : 0 < d) (sign : (-1 : R)^(d*d) = 1)
    (stable : ∀ r k, ∃ n, k ≤ n ∧ Function.Bijective (hPullback R (stages K n r) k))
    (basis : ∀ n, PowerBasis μ (hPullback R (stage K n) d x) n) :
    Products μ x := by
  obtain ⟨cw,l,_,_⟩ := ProjectiveRing.cells K
  apply productsOfStages μ x hd stable
  intro m n
  letI := cw n
  letI : Finite (Σ k, Cell (X K n) k) := Finite.of_equiv _ (l n).symm
  exact finitePowers μ _ hd sign (basis n) m
end Products

/-- Restriction is injective below the first omitted dimension. Surjectivity
requires the next degree to be below that dimension as well. -/
def RangeIso {A B : Type} (p : Prop) (f : A → B) :=
  Function.Injective f ∧ (p → Function.Surjective f)

lemma RangeIso.compose {A B C : Type} {p : Prop} {g : B → C} {f : A → B}
    (hg : RangeIso p g) (hf : RangeIso p f) : RangeIso p (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun h => (hg.2 h).comp (hf.2 h)⟩

lemma rangeOfBijective {A B : Type} {p : Prop} {f : A → B} (h : Function.Bijective f) :
    RangeIso p f := ⟨h.1,fun _ => h.2⟩

section Stability
open CategoryTheory.Limits HomologicalComplex CohomologyPairs SingularChains
open CellChains CellComparison BCellCoh
variable {T : Type} [TopologicalSpace T] [CWStructure T] (A : Subcomplex T)
variable (R : Type) [CommRing R]

lemma relativeZero (q : ℕ) (h : ∀ c : Cell T q, openCell T q c ⊆ A.carrier) :
    IsZero (relativeCohomology ℤ R (total A) (q : ℤ)) := by
  haveI : IsEmpty (CellQuotients.Index A q) := by
    refine ⟨fun c => ?_⟩
    let z : OpenDisk q := ⟨0, Metric.mem_ball_self one_pos⟩
    have hz : interiorMap T q c.val z ∈ openCell T q c.val := ⟨z,rfl⟩
    exact c.property (P202.Topology.HomotopyExtension.selected_of_openCell_mem A c.val hz (h _ hz))
  obtain ⟨e,_⟩ := (CellChains.columns ℤ ℤ A q).2.2
  have hc : IsZero ((CCell A).X q) := ModuleCat.isZero_iff_subsingleton.mpr
    ⟨fun x y => e.injective (Finsupp.ext fun i => isEmptyElim i)⟩
  have hz : IsZero ((cells A).X (q : ℤ)) :=
    (atNat (CCell A) q).isZero_iff.mpr hc
  obtain ⟨m⟩ := BCellCoh.models A
  letI := (BCellCoh.isomorphism m).2 R (q : ℤ)
  apply (asIso (comparison R m (q : ℤ))).isZero_iff.mpr
  exact ((cellular R A).sc (q : ℤ)).isZero_homology_of_isZero_X₂
    (P202.CohomologyPairs.dual_isZero ℤ R _ hz)

lemma restrictIntegral (q b : ℕ) (hq : q < b)
    (h : ∀ i, i < b → ∀ c : Cell T i, openCell T i c ⊆ A.carrier) :
    RangeIso (q+1 < b) ((ordinaryCohomologyFunctor ℤ R (q : ℤ)).map (total A).inclusion.op) := by
  let S := cochainSequence ℤ R (total A)
  have hs : S.ShortExact := shortExact_of_degreewise_shortExact _
    (P202.CohomologyPairs.short_exact ℤ R (total A))
  have h0 := relativeZero A R q (h q (by omega))
  haveI : Mono (homologyMap S.g (q : ℤ)) :=
    (hs.homology_exact₂ (q : ℤ)).mono_g (h0.eq_zero_of_src _)
  refine ⟨(ModuleCat.mono_iff_injective (homologyMap S.g (q : ℤ))).mp inferInstance, ?_⟩
  intro hb
  have h1 := relativeZero A R (q+1) (h _ hb)
  haveI : Epi (homologyMap S.g (q : ℤ)) :=
    (hs.homology_exact₃ (q : ℤ) ((q+1 : ℕ) : ℤ) (by simp)).epi_f (h1.eq_zero_of_tgt _)
  exact (ModuleCat.epi_iff_surjective (homologyMap S.g (q : ℤ))).mp inferInstance
end Stability

section Coefficients
open HomologicalComplex CohomologyPairs SingularChains UniversalCoefficientsCohomology
open P202.UniversalCoefficientsCohomology (cycleClass_surjective cycleClass_map)
open scoped Simplicial
variable {U V : TopCat.{0}} (R : Type) [CommRing R]

lemma evalPull (S : Type) [CommRing S] [Module S R] (f : U ⟶ V) (n : ℕ)
    (a : (ordinaryCochains S R V).X (n : ℤ)) (s : Simplex U n) :
    ordinaryCochainsEquiv S R U n (((ordinaryCochainFunctor S R).map f.op).f (n : ℤ) a)
        (Finsupp.single s 1) =
      ordinaryCochainsEquiv S R V n a
        (Finsupp.single ((TopCat.toSSet.map f).app (.op ⦋n⦌) s) 1) := by
  change (ordinaryComplex S S V).X (n : ℤ) →ₗ[S] R at a
  change a (((ordinaryFunctor S S).map f).f (n : ℤ)
    ((ordinaryNonnegativeIso S S U n).inv (Finsupp.single s 1))) = _
  have h := ConcreteCategory.congr_hom (P202.CupProduct.ordinary_chainMap_degree S f n)
    (Finsupp.single s 1)
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at h
  refine (congrArg a h).trans ?_
  erw [P202.SingularChains.chainMap_single S S f n s 1]
  rfl

/-- Naturality on basis simplices transfers the integral-chain calculation
to cochains taken over the coefficient ring itself. -/
lemma coefficientsBijective {p : Prop} (f : U ⟶ V) (n : ℕ)
    (h : RangeIso p ((ordinaryCohomologyFunctor ℤ R (n : ℤ)).map f.op)) :
    RangeIso p (hPullback R f n) := by
  let q := (n : ℤ)
  let d := (ordinaryCochainFunctor R R).map f.op
  let g := (ordinaryCochainFunctor ℤ R).map f.op
  obtain ⟨eU,hu⟩ := ProjectiveRing.descend _ _ (ProjectiveRing.compareTerms R U)
    (ProjectiveRing.compare_d R U) q
  obtain ⟨eV,hv⟩ := ProjectiveRing.descend _ _ (ProjectiveRing.compareTerms R V)
    (ProjectiveRing.compare_d R V) q
  have eq (x : H R V n) : eU (hPullback R f n x) = homologyMap g q (eV x) := by
    obtain ⟨a,rfl⟩ := cycleClass_surjective R (ordinaryCochains R R V) q x
    obtain ⟨b,hb,eb⟩ := hv a
    obtain ⟨c,hc,ec⟩ := hu (Algebraic.cyclesMap d q a)
    change eU (homologyMap d q _) = _
    rw [cycleClass_map,ec,eb,cycleClass_map]
    apply congrArg (cycleClass ℤ _ q)
    apply Subtype.ext
    rw [hc]
    change ProjectiveRing.compareTerms R U q (d.f q a.val) = g.f q b.val
    rw [hb]
    apply (ordinaryCochainsEquiv ℤ R U n).injective
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ U n)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne,d,g,q,ProjectiveRing.compare_single,evalPull]
  have hg : RangeIso p (homologyMap g q) := h
  have he : ⇑(hPullback R f n) = eU.symm ∘ (homologyMap g q) ∘ eV := by
    funext x
    exact (eU.eq_symm_apply).mpr (eq x)
  rw [he]
  exact (rangeOfBijective eU.symm.bijective).compose (hg.compose (rangeOfBijective eV.bijective))
end Coefficients

section Weak
open HomologicalComplex CohomologyPairs SingularChains
open scoped Simplicial

variable {Y : Type} [TopologicalSpace Y]
abbrev refineSpace (Y : Type) [TopologicalSpace Y] := JointTopology.Homotopy.HCG.K Y
def forgetMap (Y : Type) [TopologicalSpace Y] : TopCat.of (refineSpace Y) ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨forgetK, HCGMaps.forgetContinuous⟩

lemma simplexBijective (n : ℕ) :
    Function.Bijective ((TopCat.toSSet.map (forgetMap Y)).app (.op ⦋n⦌)) := by
  constructor
  · intro s t h
    apply (simplexEquiv _ _).injective
    ext x
    apply (forgetK (X := Y)).injective
    have eq := congrArg (simplexEquiv (TopCat.of Y) n) h
    rw [P202.SingularChains.simplexEquiv_postcomp,
      P202.SingularChains.simplexEquiv_postcomp] at eq
    exact DFunLike.congr_fun eq x
  · intro t
    let a := simplexEquiv (TopCat.of Y) n t
    letI : T2Space (Convexity.StdSimplex ℝ (Fin (n+1))) :=
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space
    let b : C(Convexity.StdSimplex ℝ (Fin (n+1)),refineSpace Y) :=
      ⟨forgetK.symm ∘ a,HCGMaps.liftContinuous a.continuous⟩
    refine ⟨(simplexEquiv _ n).symm b,?_⟩
    apply (simplexEquiv _ _).injective
    rw [P202.SingularChains.simplexEquiv_postcomp,Equiv.apply_symm_apply]
    rfl

lemma forgetBijective (R : Type) [CommRing R] (q : ℕ) :
    Function.Bijective (hPullback R (forgetMap Y) q) := by
  let f := forgetMap Y
  haveI hc : ∀ n, IsIso ((chainMap R R f).f n) := by
    intro n
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let e := Equiv.ofBijective _ (simplexBijective (Y := Y) n)
    change Function.Bijective (Finsupp.mapDomain e : Chains R (TopCat.of (refineSpace Y)) n →
      Chains R (TopCat.of Y) n)
    have he : (Finsupp.mapDomain e : Chains R (TopCat.of (refineSpace Y)) n →
        Chains R (TopCat.of Y) n) = Finsupp.domCongr e := by
      funext v
      exact (Finsupp.equivMapDomain_eq_mapDomain _ _).symm
    rw [he]
    exact AddEquiv.bijective _
  haveI : IsIso ((chainFunctor R R).map f) := Hom.isIso_of_components _
  haveI : IsIso ((ordinaryFunctor R R).map f) :=
    Functor.map_isIso ((degreeEmbedding 0).extendFunctor _) _
  haveI : IsIso ((ordinaryCochainFunctor R R).map f.op) :=
    Functor.map_isIso (dualComplexFunctor R R (.down ℤ)) (((ordinaryFunctor R R).map f).op)
  haveI : IsIso ((ordinaryCohomologyFunctor R R (q : ℤ)).map f.op) :=
    Functor.map_isIso (HomologicalComplex.homologyFunctor _ _ _) ((ordinaryCochainFunctor R R).map f.op)
  exact ConcreteCategory.bijective_of_isIso ((ordinaryCohomologyFunctor R R (q : ℤ)).map f.op)
end Weak

section TransferStage
open CohomologyPairs CellChains
variable {K : Type} [RCLike K] {r n : ℕ}

lemma stageHomeo [CWStructure (WeakProduct K r)] (A : Subcomplex (WeakProduct K r))
    (hr : ∀ x, x ∈ A.carrier ↔ forgetK x ∈ range (stages K n r)) :
    ∃ i : power (X K n) r ≅ (total A).sub,
      stages K n r = (i.hom ≫ (total A).inclusion) ≫ forgetMap (Fin r → Line K) := by
  letI : CompactSpace (Lines K n) := Schubert.compact_planes K 1 (n+1)
  letI : T2Space (Line K) := Schubert.union_t2 K 1
  letI : T2Space (Lines K n) := (Schubert.embedding_plane K 1 (n+1)).t2Space
  letI : T2Space (WeakProduct K r) :=
    T2Space.of_injective_continuous (forgetK (X := Fin r → Line K)).injective
      HCGMaps.forgetContinuous
  let f : (Fin r → Lines K n) → WeakProduct K r := forgetK.symm ∘ stages K n r
  have hf : Continuous f := HCGMaps.liftContinuous (stages K n r).hom.continuous
  let g : (Fin r → Lines K n) → A.carrier :=
    fun x => ⟨f x, (hr _).mpr ⟨x,rfl⟩⟩
  have hg : Continuous g := hf.subtype_mk _
  have hb : Function.Bijective g := by
    constructor
    · intro x y h
      have he : stages K n r x = stages K n r y := congrArg (fun z => forgetK z.val) h
      funext j
      exact (Schubert.embedding_plane K 1 (n+1)).injective (congrFun he j)
    · intro z
      obtain ⟨x,hx⟩ := (hr _).mp z.property
      exact ⟨x, Subtype.ext (forgetK.injective hx)⟩
  let e := (Equiv.ofBijective g hb).toHomeomorphOfContinuousClosed hg hg.isClosedMap
  exact ⟨TopCat.isoOfHomeo e, rfl⟩

theorem stagesRange : ∀ (K : Type) [RCLike K] (R : Type) [CommRing R] (r n k : ℕ),
    k < Module.finrank ℝ K * (n+1) →
    RangeIso (k+1 < Module.finrank ℝ K * (n+1)) (hPullback R (stages K n r) k) := by
  intro K _ R _ r n k hk
  obtain ⟨cw,D⟩ := productCells K r
  obtain ⟨A,ha,hc⟩ := D n
  obtain ⟨e,he⟩ := stageHomeo A ha
  have hi := restrictIntegral A R k _ hk hc
  have hr := coefficientsBijective R (total A).inclusion k hi
  have hb : Function.Bijective (hPullback R e.hom k) :=
    ConcreteCategory.bijective_of_isIso ((ordinaryCohomologyFunctor R R (k : ℤ)).map e.hom.op)
  have hw := forgetBijective (Y := Fin r → Line K) R k
  rw [he]
  have eq : ⇑(hPullback R ((e.hom ≫ (total A).inclusion) ≫ forgetMap (Fin r → Line K)) k) =
      hPullback R e.hom k ∘ hPullback R (total A).inclusion k ∘
        hPullback R (forgetMap (Fin r → Line K)) k := by
    funext x
    simp only [Function.comp_apply,hPullback,op_comp,CategoryTheory.Functor.map_comp]
    rfl
  rw [eq]
  exact (rangeOfBijective hb).compose (hr.compose (rangeOfBijective hw))

theorem stability : stabilityType := by
  intro K _ R _ r n k hk
  have h := stagesRange K R r n k (by omega)
  exact ⟨h.1,h.2 hk⟩
end TransferStage

section Single
open CohomologyPairs
def coordIso (Y : TopCat.{0}) : power Y 1 ≅ Y where
  hom := proj Y 0
  inv := TopCat.ofHom ⟨fun y _ => y,continuous_pi fun _ => continuous_id⟩
  hom_inv_id := by
    ext x i
    exact congrArg x (Subsingleton.elim 0 i)
  inv_hom_id := rfl

lemma oneRange (K : Type) [RCLike K] (R : Type) [CommRing R] (n k : ℕ)
    (hk : k < Module.finrank ℝ K * (n+1)) :
    RangeIso (k+1 < Module.finrank ℝ K * (n+1)) (hPullback R (stage K n) k) := by
  have h := stagesRange K R 1 n k hk
  let e := coordIso (X K n)
  let i := coordIso (infinite K)
  have e1 : Function.Bijective (hPullback R e.inv k) :=
    ConcreteCategory.bijective_of_isIso ((ordinaryCohomologyFunctor R R (k : ℤ)).map e.inv.op)
  have e2 : Function.Bijective (hPullback R i.hom k) :=
    ConcreteCategory.bijective_of_isIso ((ordinaryCohomologyFunctor R R (k : ℤ)).map i.hom.op)
  have eq : ⇑(hPullback R (stage K n) k) =
      hPullback R e.inv k ∘ hPullback R (stages K n 1) k ∘ hPullback R i.hom k := by
    change ⇑(hPullback R ((e.inv ≫ stages K n 1) ≫ i.hom) k) = _
    funext x
    simp only [Function.comp_apply,hPullback,op_comp,CategoryTheory.Functor.map_comp]
    rfl
  rw [eq]
  exact (rangeOfBijective e1).compose (h.compose (rangeOfBijective e2))

lemma eventuallyStable (K : Type) [RCLike K] (R : Type) [CommRing R] (r k : ℕ) :
    ∃ n, k ≤ n ∧ Function.Bijective (hPullback R (stages K n r) k) :=
  ⟨k+1,Nat.le_succ _,stability K R r _ k
    ((Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ Module.finrank_pos))⟩
end Single

section Generators
variable {R : Type} [CommRing R] {Y : TopCat.{0}} {d n : ℕ}
    (μ : NaturalCohomologyRing.{0,0} R) (v : H R Y d)

lemma ofPowerBasis (b : Module.Basis (Fin (n+1)) R (HStar R Y))
    (hb : letI := (μ.ring Y).gradedRing
          ∀ i, b i = (DirectSum.of _ d v)^i.val) : PowerBasis μ v n := by
  letI := (μ.ring Y).gradedRing
  have eq : ⇑b.equivFun.symm = fun c : Fin (n+1) → R =>
      ∑ i, c i • (DirectSum.of _ d v)^i.val := by
    funext c
    simp only [Module.Basis.equivFun_symm_apply,hb]
  exact (congrArg Function.Bijective eq).mp b.equivFun.symm.bijective

lemma basisGenerator (hd : 0 < d) (hn : 0 < n) (h : PowerBasis μ v n) :
    Function.Bijective (fun a : R => a • v) := by
  letI := (μ.ring Y).gradedRing
  obtain ⟨b,hb⟩ := powerBasisData μ v h
  let j : Fin (n+1) := ⟨1, by omega⟩
  have bj : b j = DirectSum.of _ d v := (hb j).trans (pow_one _)
  constructor
  · intro a c hac
    change a • v = c • v at hac
    have he : a • b j = c • b j := by
      rw [bj,← DirectSum.of_smul,← DirectSum.of_smul,hac]
    simpa using congrArg (b.coord j) he
  · intro z
    let p := DirectSum.component R ℕ (H R Y) d
    obtain ⟨c,hc⟩ := h.2 (DirectSum.of _ d z)
    have he := congrArg p hc
    have hp (w : H R Y d) : p (DirectSum.of _ d w) = w := DirectSum.component.lof_self R d w
    change p (∑ i, c i • (DirectSum.of _ d v)^i.val) = p (DirectSum.of _ d z) at he
    rw [hp] at he
    rw [map_sum,Finset.sum_eq_single j] at he
    · refine ⟨c j,?_⟩
      rw [map_smul,← hb,bj,hp] at he
      exact he
    · intro i _ hi
      obtain ⟨u,hu⟩ := powers μ v i.val
      have hne : d * i.val ≠ d := by
        intro e
        apply hi
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd (e.trans (Nat.mul_one d).symm))
      rw [map_smul,← hu]
      have h0 : p (DirectSum.of _ _ u) = 0 :=
        (DirectSum.component.of R d (d*i.val) u).trans (dite_eq_right hne)
      rw [h0,smul_zero]
    · simp

lemma replaceGenerator (hd : 0 < d) (h : PowerBasis μ v n) (x : H R Y d)
    (hx : 0 < n → Function.Surjective (fun a : R => a • x)) : PowerBasis μ x n := by
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  obtain ⟨b,hb⟩ := powerBasisData μ v h
  by_cases hn : 0 < n
  · have hg := basisGenerator μ v hd hn h
    obtain ⟨a,ha⟩ := hg.2 x
    obtain ⟨c,hc⟩ := hx hn v
    change a • v = x at ha
    change c • x = v at hc
    subst x
    have hca : c * a = 1 := hg.1 (by simp only [mul_smul,hc,one_smul])
    let u : Rˣ := ⟨a,c,(mul_comm _ _).trans hca,hca⟩
    apply ofPowerBasis μ _ (b.unitsSMul (fun i => u^i.val))
    intro i
    rw [Module.Basis.unitsSMul_apply,hb,DirectSum.of_smul,smul_pow]
    simp only [Units.smul_def,Units.val_pow_eq_pow_val]
    rfl
  · apply ofPowerBasis μ _ b
    intro i
    rw [hb,show i.val = 0 by omega,pow_zero,pow_zero]
end Generators

section Real
open RealProjectiveRing P202.Cohomology.RealProjectiveRing CohomologyPairs

lemma realFinite (μ : NaturalCohomologyRing.{0,0} (ZMod 2)) (n : ℕ) :
    ∃ v : H (ZMod 2) (X ℝ n) 1, PowerBasis μ v n ∧
      (0 < n → Function.Bijective (fun a : ZMod 2 => a • v)) := by
  obtain ⟨e,he,_⟩ := exists_realComparison
  obtain ⟨v,_,_,_,gen,_⟩ := ProjectiveRing.real μ n (e n) (he n)
  refine ⟨v,?_,fun hn => ?_⟩
  · have above (k : ℕ) (hk : n < k) (x : H (ZMod 2) (X ℝ n) k) : x = 0 := by
      let f : TopCat.of (RealProjectiveHomology.Space n) ≅ X ℝ n := TopCat.isoOfHomeo (e n)
      have h : Function.Injective (hPullback (ZMod 2) f.hom k) :=
        (ConcreteCategory.bijective_of_isIso
          ((ordinaryCohomologyFunctor (ZMod 2) (ZMod 2) (k : ℤ)).map f.hom.op)).1
      apply h
      rw [map_zero]
      exact modTwoCohomologyAboveDimension n k hk _
    obtain ⟨b,hb⟩ := finiteGradedBasis (ZMod 2) (H (ZMod 2) (X ℝ n)) n
      (cupPower (μ.ring _) v) gen above
    exact ofPowerBasis μ v b (fun i =>
      (hb i).trans (cupPower_homogeneous _ (μ.ring _) v i.val).symm)
  · have h := gen 1 hn
    rwa [cupPower_one] at h

/-- Lift from RP² and use injectivity at RP¹ to detect the line generator. -/
theorem real : JointTopology.ProjectiveProducts.realType := by
  intro μ
  obtain ⟨w,_,hw⟩ := realFinite μ 2
  have hs := oneRange ℝ (ZMod 2) 2 1 (by simp)
  obtain ⟨v,hv⟩ := hs.2 (by simp) w
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hv
    exact zero_ne_one ((hw (by decide)).1 (by simp [← hv]))
  have hn (n : ℕ) (h : 0 < n) : hPullback (ZMod 2) (stage ℝ n) 1 v ≠ 0 := by
    have hi := (oneRange ℝ (ZMod 2) n 1 (by simp [h])).1
    exact fun he => hv0 (hi (he.trans (map_zero _).symm))
  refine ⟨v,?_,?_⟩
  · intro D
    apply (ProjectiveRing.realEuler 1).2 D
    intro h
    obtain ⟨u,_,hu⟩ := realFinite μ 1
    have he := ProjectiveRing.real_detection 1 (-(hPullback _ (stage ℝ 1) 1 v)) u
      (fun h' => neg_ne_zero.mpr (hn 1 h')) hu
    rw [he]
    exact hu h
  · apply allPowers μ v (by decide) (by decide) (eventuallyStable ℝ (ZMod 2))
    intro n
    obtain ⟨u,hu,hg⟩ := realFinite μ n
    rw [ProjectiveRing.real_detection n _ u (hn n) hg]
    exact hu
end Real

section Complex
lemma complexFinite (R : Type) [CommRing R] (μ : NaturalCohomologyRing.{0,0} R) (n : ℕ) :
    ∃ (v : H R (X ℂ n) 2) (u : H ℤ (X ℂ n) 2), PowerBasis μ v n ∧
      (∀ D : ComplexData n, Matches D u) ∧
      (∀ f, Rep u f → Rep v (fun s => (f s : R))) := by
  obtain ⟨c⟩ := P202.CupProduct.cohomologyRing.{0,0} ℤ
  obtain ⟨e,he,_⟩ := exists_complexComparison
  obtain ⟨u,_,hg,_,_,hu⟩ := ProjectiveRing.complex c n (e n) (he n)
  obtain ⟨w,hw,bij⟩ := ProjectiveRing.coefficients n u (c.ring _) hu R (μ.ring _)
  exact ⟨w,u,bij,fun D => (ProjectiveRing.complexEuler n).2 D u (e n) (he n) _ hg,hw⟩

/-- The dual line is positive on CP¹. Lift its negative for the tautological class. -/
theorem complex : JointTopology.ProjectiveProducts.complexType := by
  intro R _ μ
  have h (n : ℕ) (hn : 0 < n) : Function.Bijective (hPullback R (stage ℂ n) 2) := by
    have h1 : 2+1 < Module.finrank ℝ ℂ * (n+1) := by rw [Complex.finrank_real_complex]; omega
    have hr := oneRange ℂ R n 2 (by omega)
    exact ⟨hr.1,hr.2 h1⟩
  obtain ⟨w,u,hw,hu,rep⟩ := complexFinite R μ 1
  obtain ⟨v,hv⟩ := (h 1 (by decide)).2 (-w)
  refine ⟨v,u,hu,?_,?_⟩
  · rw [hv,neg_neg]
    exact rep
  · apply allPowers μ v (by decide) (by norm_num) (eventuallyStable ℂ R)
    intro n
    obtain ⟨y,_,hy,_⟩ := complexFinite R μ n
    apply replaceGenerator μ y (by decide) hy
    intro hn z
    obtain ⟨a,rfl⟩ := (h n hn).2 z
    obtain ⟨c,hc⟩ := (basisGenerator μ w (by decide) (by decide) hw).2
      (hPullback R (stage ℂ 1) 2 a)
    change c • w = _ at hc
    have he : (-c) • v = a := by
      apply (h 1 (by decide)).1
      rw [map_smul,hv,neg_smul,smul_neg,neg_neg,hc]
    exact ⟨-c,(map_smul (hPullback R (stage ℂ n) 2) (-c) v).symm.trans (congrArg _ he)⟩
end Complex
end JointTopology.ProjectiveProducts
