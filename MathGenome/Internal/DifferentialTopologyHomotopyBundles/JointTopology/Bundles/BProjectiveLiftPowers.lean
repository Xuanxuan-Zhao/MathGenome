import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveLiftPowers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

noncomputable section
open P202.Cellular P202Specs.SingularChains P202Specs.CupProduct
namespace JointTopology.ProjectiveLiftPowers
universe u w
open P202Specs.CohomologyPairs P202Specs.AlexanderWhitney P202.CupProduct
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 900000
variable (S : Type u) [CommRing S] (A : Type) [TopologicalSpace A]
abbrev lifted := TopCat.of (ULift.{w} A)
local notation "X" => TopCat.of A

def simplices (n : ℕ) : Simplex (lifted.{w} A) n ≃ Simplex X n where
  toFun := downSimplex
  invFun s := (simplexEquiv (lifted.{w} A) n).symm
    ((⟨ULift.up, Homeomorph.ulift.symm.continuous⟩ : C(A, ULift.{w} A)).comp (simplexEquiv _ n s))
  left_inv s := by
    apply (simplexEquiv _ n).injective
    simp only [downSimplex,Equiv.apply_symm_apply]
    rfl
  right_inv s := by
    apply (simplexEquiv _ n).injective
    simp only [downSimplex,Equiv.apply_symm_apply]
    rfl

/-- Precompose cochains with the linear extension of simplex descent. -/
def co (n : ℕ) : Cochain S X n ≃ₗ[S] Cochain S (lifted.{w} A) n :=
  (Finsupp.domLCongr (M := S) (R := S) (simplices.{w} A n)).symm.arrowCongr
    (LinearEquiv.refl S S)

lemma single (n : ℕ) (a : Cochain S X n) (t : Simplex (lifted.{w} A) n) :
    co S A n a (Finsupp.single t 1) = a (Finsupp.single (downSimplex t) 1) := by
  change a (Finsupp.domLCongr (R := S) (simplices A n) (Finsupp.single t 1)) = _
  rw [Finsupp.domLCongr_single]
  rfl

lemma diff (n : ℕ) (a : Cochain S X n) :
    co S A (n+1) (delta S X n a) = delta S (lifted.{w} A) n (co S A n a) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ S (Chains S (lifted.{w} A) (n+1))).ext
  intro t
  rw [Finsupp.coe_basisSingleOne,single]
  change a (P202Specs.SingularChains.boundary S S X n _) = co S A n a (P202Specs.SingularChains.boundary S S (lifted.{w} A) n _)
  simp only [P202.SingularChains.boundary_single,map_sum,map_zsmul,single]
  rfl

abbrev Cyc (T : TopCat.{w}) (n : ℕ) := (ordinaryCochains S S T).cycles (n : ℤ)
abbrev proj (T : TopCat.{w}) (n : ℕ) : Cyc S T n →ₗ[S] H S T n :=
  ((ordinaryCochains S S T).homologyπ (n : ℤ)).hom

lemma onto (T : TopCat.{w}) (n : ℕ) : Function.Surjective (proj S T n) :=
  (ModuleCat.epi_iff_surjective ((ordinaryCochains S S T).homologyπ (n : ℤ))).mp inferInstance

def cycles (n : ℕ) : Cyc S X n ≃ₗ[S] Cyc S (lifted.{w} A) n :=
  (cycleCochainEquiv S X n).trans
    (((co S A n).ofSubmodules (delta S X n).ker (delta S (lifted.{w} A) n).ker (by
      ext b
      constructor
      · rintro ⟨a,ha,rfl⟩
        change delta S (lifted.{w} A) n (co S A n a) = 0
        rw [← diff,show delta S X n a = 0 from ha,map_zero]
      · intro h
        refine ⟨(co S A n).symm b,?_,LinearEquiv.apply_symm_apply _ _⟩
        change delta S X n ((co S A n).symm b) = 0
        apply (co.{u,w} S A (n+1)).injective
        rw [diff,LinearEquiv.apply_symm_apply,map_zero]
        exact h)).trans (cycleCochainEquiv S (lifted.{w} A) n).symm)

lemma val_cycles (n : ℕ) (a : Cyc S X n) :
    cocycleValue S (lifted.{w} A) n (cycles S A n a) = co S A n (cocycleValue S X n a) := by
  unfold cycles
  simp only [LinearEquiv.trans_apply]
  exact congrArg Subtype.val ((cycleCochainEquiv S (lifted.{w} A) n).apply_symm_apply _)

/-- In degree zero there are no boundaries. In positive degree,
transport primitives in either direction through the cochain equivalence. -/
lemma kernel (n : ℕ) (a : Cyc S X n) :
    proj S X n a = 0 ↔ proj S (lifted.{w} A) n (cycles S A n a) = 0 := by
  cases n with
  | zero =>
    exact (homologyπ_eq_zero_iff_zero S X a).trans
      (((map_eq_zero_iff _ (cycles S A 0).injective).symm).trans
        (homologyπ_eq_zero_iff_zero S (lifted.{w} A) _).symm)
  | succ n =>
    refine (homologyπ_eq_zero_iff_positive S X n a).trans
      (Iff.trans ?_ (homologyπ_eq_zero_iff_positive S (lifted.{w} A) n _).symm)
    rw [val_cycles]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨co S A n b, by rw [← diff,hb]⟩
    · rintro ⟨b,hb⟩
      refine ⟨(co S A n).symm b, (co S A (n+1)).injective ?_⟩
      rw [diff,LinearEquiv.apply_symm_apply,hb]

def descend (n : ℕ) : H S X n →ₗ[S] H S (lifted.{w} A) n :=
  LinearMap.liftOfSurjective (onto S X n)
    ⟨(proj S (lifted.{w} A) n).comp (cycles S A n).toLinearMap, fun a => (kernel S A n a).mp⟩

lemma descend_proj (n : ℕ) (a : Cyc S X n) :
    descend S A n (proj S X n a) = proj S (lifted.{w} A) n (cycles S A n a) :=
  LinearMap.equivOfSurjective_apply (onto S X n)
    (g := (proj S (lifted.{w} A) n).comp (cycles S A n).toLinearMap)
    (fun z => (kernel S A n z).mp)

def degreeEquiv (n : ℕ) : H S X n ≃ₗ[S] H S (lifted.{w} A) n :=
  LinearEquiv.ofBijective (descend S A n) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x
      obtain ⟨a,rfl⟩ := onto S X n x
      rw [descend_proj]
      exact (kernel S A n a).mpr
    · intro y
      obtain ⟨b,rfl⟩ := onto S (lifted.{w} A) n y
      obtain ⟨a,rfl⟩ := (cycles S A n).surjective b
      exact ⟨_,descend_proj S A n a⟩)

lemma degree_proj (n : ℕ) (a : Cyc S X n) :
    degreeEquiv S A n (proj S X n a) = proj S (lifted.{w} A) n (cycles S A n a) :=
  descend_proj S A n a

lemma rep {n : ℕ} (v : H S X n) (f : Simplex X n → S) (h : ProjectiveFormula.Rep v f) :
    ProjectiveFormula.Rep (degreeEquiv.{u,w} S A n v) (fun t => f (downSimplex t)) := by
  obtain ⟨a,rfl,h⟩ := h
  exact ⟨cycles S A n a,(degree_proj S A n a).symm,fun t => by rw [val_cycles,single,h]⟩

/-- Restricting to either interval face commutes definitionally with descent. -/
lemma co_cup (p q : ℕ) (a : Cochain S X p) (b : Cochain S X q) :
    co S A (p+q) (cup S X p q a b) = cup S (lifted.{w} A) p q (co S A p a) (co S A q b) := by
  apply (Finsupp.basisSingleOne : Module.Basis _ S (Chains S (lifted.{w} A) (p+q))).ext
  intro t
  simp only [Finsupp.coe_basisSingleOne,single,cup_single]
  rfl

variable (μ : NaturalCohomologyRing.{u,0} S) (ν : NaturalCohomologyRing.{u,w} S)

lemma degree_product (p q : ℕ) (a : H S X p) (b : H S X q) :
    degreeEquiv S A (p+q) ((μ.ring X).product p q a b) =
    (ν.ring (lifted.{w} A)).product p q (degreeEquiv S A p a) (degreeEquiv S A q b) := by
  obtain ⟨x,rfl⟩ := onto S X p a
  obtain ⟨y,rfl⟩ := onto S X q b
  obtain ⟨z,hz,ez⟩ := (μ.ring X).represents p q x y
  obtain ⟨t,ht,et⟩ := (ν.ring (lifted.{w} A)).represents p q (cycles S A p x) (cycles S A q y)
  have e : cycles S A (p+q) z = t := by
    apply cocycleValue_injective S (lifted.{w} A) (p+q)
    rw [ht,val_cycles,val_cycles,val_cycles,hz,co_cup]
  rw [degree_proj,degree_proj]
  exact (congrArg (degreeEquiv S A (p+q)) ez).trans
    ((degree_proj S A _ z).trans ((congrArg (proj S (lifted.{w} A) _) e).trans et.symm))

def total : HStar S X ≃ₗ[S] HStar S (lifted.{w} A) :=
  DirectSum.congrLinearEquiv (degreeEquiv S A)

lemma total_of (n : ℕ) (a : H S X n) :
    total S A (DirectSum.of (H S X) n a) =
      DirectSum.of (H S (lifted.{w} A)) n (degreeEquiv S A n a) := by
  rw [total,DirectSum.coe_congrLinearEquiv,DirectSum.lmap_of]
  rfl

lemma total_one :
    letI := (μ.ring X).gradedRing
    letI := (ν.ring (lifted.{w} A)).gradedRing
    total S A 1 = 1 := by
  letI := (μ.ring X).gradedRing
  letI := (ν.ring (lifted.{w} A)).gradedRing
  obtain ⟨a,ha,ea⟩ := (μ.ring X).unit_represents
  obtain ⟨b,hb,eb⟩ := (ν.ring (lifted.{w} A)).unit_represents
  have e : cycles S A 0 a = b := by
    apply cocycleValue_injective S (lifted.{w} A) 0
    rw [val_cycles,ha,hb]
    apply (Finsupp.basisSingleOne : Module.Basis _ S (Chains S (lifted.{w} A) 0)).ext
    intro t
    rw [Finsupp.coe_basisSingleOne,single,oneCochain,oneCochain,
      P202.SingularChains.augmentationLinear_single,P202.SingularChains.augmentationLinear_single]
  rw [DirectSum.one_def,DirectSum.one_def,total_of,ea,eb]
  exact congrArg (DirectSum.of (H S (lifted.{w} A)) 0)
    ((degree_proj S A 0 a).trans (congrArg (proj S (lifted.{w} A) 0) e))

lemma total_pow (d : ℕ) (v : H S X d) (j : ℕ) :
    letI := (μ.ring X).gradedRing
    letI := (ν.ring (lifted.{w} A)).gradedRing
    total S A ((DirectSum.of (H S X) d v)^j) =
      (DirectSum.of (H S (lifted.{w} A)) d (degreeEquiv S A d v))^j := by
  letI := (μ.ring X).gradedRing
  letI := (ν.ring (lifted.{w} A)).gradedRing
  induction j with
  | zero => rw [pow_zero,pow_zero,total_one S A μ ν]
  | succ j ih =>
    rw [pow_succ,pow_succ,← ih]
    generalize (DirectSum.of (H S X) d v)^j = z
    induction z using DirectSum.induction_on with
    | zero => rw [zero_mul,map_zero,zero_mul]
    | add a b ha hb => rw [add_mul,map_add,map_add,add_mul,ha,hb]
    | of p a =>
      rw [DirectSum.of_mul_of,(μ.ring X).product_eq,total_of,total_of,
        DirectSum.of_mul_of,(ν.ring (lifted.{w} A)).product_eq,degree_product S A μ ν]

lemma powers (d : ℕ) (v : H S X d) (r : ℕ) (h : PowerBasis μ v r) :
    PowerBasis ν (degreeEquiv.{u,w} S A d v) r := by
  letI := (μ.ring X).gradedRing
  letI := (ν.ring (lifted.{w} A)).gradedRing
  unfold PowerBasis at *
  convert (total.{u,w} S A).bijective.comp h using 1
  funext c
  simp only [Function.comp_apply,map_sum,map_smul,total_pow S A μ ν]

theorem transport : Expected.transport.{u,w} := by
  intro R _ B _ d
  exact ⟨degreeEquiv R B d,rep R B,fun m n => powers R B m n d⟩

open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem cells : Expected.cells.{w} := by
  classical
  intro B _ _ _
  let F := ULift.{w} B
  let h : F ≃ₜ B := Homeomorph.ulift
  letI cs : CellStructure F := {
    Cell := fun n => ULift.{w} (Cell B n)
    characteristic := fun n c =>
      ⟨h.symm ∘ characteristic B n c.down, h.symm.continuous.comp (characteristic B n c.down).continuous⟩ }
  let e : (Σ n, Cell F n) ≃ (Σ n, Cell B n) :=
    Equiv.sigmaCongrRight (fun n => Equiv.ulift)
  haveI fin : Finite (Σ n, Cell F n) := Finite.of_injective e e.injective
  have op (n : ℕ) (c : Cell F n) (x : F) :
      x ∈ openCell F n c ↔ h x ∈ openCell B n c.down := by
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t,rfl⟩
    · rintro ⟨t,ht⟩
      exact ⟨t,h.injective ht⟩
  have cov (x : F) : ∃ n c, x ∈ openCell F n c := by
    have hx : h x ∈ ⋃ n, ⋃ c, openCell B n c := by rw [CWStructure.cover]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨n,c,hc⟩ := hx
    exact ⟨n,ULift.up c,(op _ _ _).mpr hc⟩
  have sk (n : ℕ) (x : F) : x ∈ skeletonLT F n ↔ h x ∈ skeletonLT B n := by
    simp only [skeletonLT,mem_iUnion]
    constructor
    · rintro ⟨m,hm,c,hc⟩
      exact ⟨m,hm,c.down,(op _ _ _).mp hc⟩
    · rintro ⟨m,hm,c,hc⟩
      exact ⟨m,hm,ULift.up c,(op _ _ _).mpr hc⟩
  have bd : ∀ n (c : Cell F n), MapsTo (boundaryMap F n c) univ (skeletonLT F n) :=
    fun n c x hx => (sk n _).mpr (CWStructure.boundary_lands n c.down hx)
  refine ⟨{ toCellStructure := cs
            hausdorff := h.isEmbedding.t2Space
            interior_embedding := fun n c =>
              h.symm.isEmbedding.comp (CWStructure.interior_embedding n c.down)
            disjoint_interiors := ?_
            cover := ?_
            boundary_lands := bd
            closure_finite := ?_
            weak_topology := ?_
            attachment_quotient := ?_ },fin⟩
  · intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact Set.disjoint_left.mp (CWStructure.disjoint_interiors
      (mem_univ (e i)) (mem_univ (e j)) (e.injective.ne hij))
        ((op _ _ x).mp hi) ((op _ _ x).mp hj)
  · exact eq_univ_of_forall fun x => by simpa only [mem_iUnion] using cov x
  · intro n c
    letI := Fintype.ofFinite (Σ n, Cell F n)
    refine ⟨Finset.univ,fun x _ => ?_⟩
    obtain ⟨m,b,hb⟩ := cov x
    exact mem_iUnion.mpr ⟨⟨m,b⟩,mem_iUnion.mpr ⟨Finset.mem_univ _,hb⟩⟩
  · intro U
    constructor
    · exact fun hu n c => hu.preimage (characteristic F n c).continuous
    · intro hu
      apply h.symm.isClosed_preimage.mp
      exact (CWStructure.weak_topology _).mpr fun n c => hu n (ULift.up c)
  · intro n
    let k (m : ℕ) : skeletonLT F m ≃ₜ skeletonLT B m := h.subtype (sk m)
    let l : (Σ _ : Cell F n, Disk n) ≃ₜ (Σ _ : Cell B n, Disk n) := {
      toFun := fun z => ⟨z.1.down,z.2⟩
      invFun := fun z => ⟨ULift.up z.1,z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_sigma_iff.mpr fun i =>
        continuous_sigmaMk (σ := fun _ : Cell B n => Disk n) (i := i.down)
      continuous_invFun := continuous_sigma_iff.mpr fun i =>
        continuous_sigmaMk (σ := fun _ : Cell F n => Disk n) (i := ULift.up i) }
    -- Conjugate the original attaching projection by the two homeomorphisms.
    have eq : attachmentProjection F bd n =
        (k (n+1)).symm ∘ attachmentProjection B CWStructure.boundary_lands n ∘
          (k n).sumCongr l := by
      funext z
      cases z <;> rfl
    rw [eq]
    exact (k (n+1)).symm.isQuotientMap.comp
      ((CWStructure.attachment_quotient n).comp ((k n).sumCongr l).isQuotientMap)

end JointTopology.ProjectiveLiftPowers
