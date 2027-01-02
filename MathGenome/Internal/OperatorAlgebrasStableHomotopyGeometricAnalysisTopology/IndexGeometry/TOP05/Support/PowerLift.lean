import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsReducedKunneth
import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PowerLift
import Mathlib.Topology.Homotopy.Lifting
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains P202Specs.RelativeCupProduct
open P202Specs.PrismHomotopy
namespace IndexGeometry.TOP05.PowerLift
open PowerLiftSpec SmashSpec
open scoped TensorProduct
universe u
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

lemma comp {P Q R : Pair.{u}} (f : P ⟶ Q) (g : Q ⟶ R) (n : ℕ) (z : H R n) :
    pull f n (pull g n z) = pull (f ≫ g) n z :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((P202.CohomologyPairs.functoriality k k).2.2.2 f g n).symm) z

theorem natural : PowerLiftSpec.natural.{u} := by
  intro D B φ l f hl hf
  let L : Total D → Total B := fun z => (l z.1, f z.2)
  have hc : Continuous L := (l.continuous.comp continuous_fst).prodMk
    (f.hom.continuous.comp continuous_snd)
  let F : Orbit D → Orbit B := Quotient.map L (by
    rintro z w ⟨g,rfl⟩
    exact ⟨φ g, Prod.ext (hl g w.1).symm (hf g w.2).symm⟩)
  have hF : Continuous F := isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_quotient_mk'.comp hc)
  let m : borel D ⟶ borel B := ⟨TopCat.ofHom ⟨F,hF⟩,by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨L z, (congrArg f (show z.2 = D.W.point from hz)).trans f.point_eq,rfl⟩⟩
  refine ⟨m,fun _ _ => rfl,?_⟩
  intro d e b
  rw [comp,comp]
  rfl

theorem pairing : PowerLiftSpec.pairing.{u} := by
  intro X Y x y S T hs ht i a b f g ha hb p q r s
  let μ := P202.RelativeCupProduct.cupProductOfComparison k P202.RelativeCupProduct.comparison
  refine (μ.naturality S T hs ht i p q (pull a p r) (pull b q s)).trans ?_
  change μ.product S hs p q ((pull i.leftMap p (pull a p r)) ⊗ₜ[k]
    (pull i.rightMap q (pull b q s))) = _
  rw [comp,comp,ha,hb,comp,comp]

open P202Specs.SingularChains
open scoped Simplicial
open Filter Topology
variable (A : Data.{u})

lemma covering : IsQuotientCoveringMap (π A) A.G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint z := by
    have aux (g : A.G) : ∃ U ∈ 𝓝 z, ∀ w ∈ U, g • w ∈ U → g = 1 := by
      by_cases hg : g = 1
      · exact ⟨Set.univ,univ_mem,fun _ _ _ => hg⟩
      have h : g • z.1 ≠ z.1 := fun H =>
        hg (IsCancelSMul.right_cancel g 1 z.1 (H.trans (one_smul _ _).symm))
      obtain ⟨U,V,hu,hv,hd⟩ := t2_separation_nhds h
      exact ⟨_, inter_mem (continuous_fst.continuousAt hv)
        (((continuous_const_smul g).comp continuous_fst).continuousAt hu),
        fun w hw hw' => (Set.disjoint_left.mp hd hw.2 hw'.1).elim⟩
    choose U hu h using aux
    refine ⟨⋂ g, U g, iInter_mem.mpr hu, ?_⟩
    rintro g ⟨_,⟨w,hw,rfl⟩,hw'⟩
    exact h g w (Set.mem_iInter.mp hw g) (Set.mem_iInter.mp hw' g)

def deck (g : A.G) : up A ⟶ up A :=
  ⟨TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩, by
    intro z hz
    exact (congrArg (g • ·) (show z.2 = A.W.point from hz)).trans (A.fixed g)⟩

def down : up A ⟶ pt A.W :=
  ⟨TopCat.ofHom ⟨Prod.snd,continuous_snd⟩, fun _ h => h⟩

lemma retract (e : A.E) : Nonempty (PairHomotopy (𝟙 (up A)) (down A ≫ inc A e)) := by
  obtain ⟨c,⟨H⟩⟩ := id_nullhomotopic A.E
  let p := PathConnectedSpace.somePath c e
  let K : (ContinuousMap.const A.E c).Homotopy (ContinuousMap.const A.E e) :=
    ⟨⟨fun z => p z.1,p.continuous.comp continuous_fst⟩,fun _ => p.source,fun _ => p.target⟩
  let L := H.trans K
  refine ⟨⟨⟨⟨fun z => (L (z.1,z.2.1),z.2.2), ?_⟩,?_,?_⟩,fun _ z => z.property⟩⟩
  · exact (L.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  · intro z; exact Prod.ext (L.map_zero_left z.1) rfl
  · intro z; exact Prod.ext (L.map_one_left z.1) rfl

abbrev Δ (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))
local instance deltaContract (n : ℕ) : ContractibleSpace (Δ n) := by
  exact @Homeomorph.contractibleSpace _ _ _ _ (P202.CupProduct.DiagonalModels.model_contractible.{0} n) (Homeomorph.ulift : P202.CupProduct.DiagonalModels.model.{0} n ≃ₜ Δ n).symm

abbrev Cn (P : Pair.{u}) := ordinary k k P
abbrev V (P : Pair.{u}) (i : ℤ) := (Cn P).X i
abbrev push {P Q : Pair.{u}} (f : P ⟶ Q) := relativeMap (ordinaryFunctor k k) f
abbrev lin {P Q : Pair.{u}} (f : P ⟶ Q) (i : ℤ) := ((push f).f i).hom

def basis (P : Pair.{u}) (n : ℕ) : Module.Basis (Outside P n) k (V P n) :=
  ((P202.RelativeSingularChains.quotient_basis k P n).choose).map
    (ordinaryDegreeIso k k P n).symm.toLinearEquiv

lemma basis_eq (P : Pair.{u}) (n : ℕ) (s : Outside P n) :
    basis P n s = ((projection (ordinaryFunctor k k) P).f n)
      ((ordinaryNonnegativeIso k k P.space n).inv (Finsupp.single s.val 1)) := by
  apply (ordinaryDegreeIso k k P n).toLinearEquiv.injective
  rw [basis,Module.Basis.map_apply]
  change (ordinaryDegreeIso k k P n).hom ((ordinaryDegreeIso k k P n).inv _) = _
  rw [← ModuleCat.comp_apply,CategoryTheory.Iso.inv_hom_id,ModuleCat.id_apply,
    (P202.RelativeSingularChains.quotient_basis k P n).choose_spec]
  change _ = (ordinaryDegreeIso k k P n).hom ((projection (ordinaryFunctor k k) P).f n _)
  rw [← ModuleCat.comp_apply,P202.RelativeSingularChains.ordinary_degree k k, ModuleCat.comp_apply]
  congr 1
  exact ((ordinaryNonnegativeIso k k P.space n).toLinearEquiv.apply_symm_apply _).symm

lemma basis_map {P Q : Pair.{u}} (f : P ⟶ Q) (n : ℕ) (s : Outside P n) (t : Outside Q n)
    (h : ∀ x, f.map (simplexEquiv P.space n s.val x) = simplexEquiv Q.space n t.val x) :
    lin f n (basis P n s) = basis Q n t := by
  have ht : (TopCat.toSSet.map f.map).app (Opposite.op ⦋n⦌) s.val = t.val := by
    apply (simplexEquiv Q.space n).injective
    rw [P202.SingularChains.simplexEquiv_postcomp]
    exact ContinuousMap.ext h
  have eq : (projection (ordinaryFunctor k k) P).f (n : ℤ) ≫ (push f).f n =
      ((ordinaryFunctor k k).map f.map).f n ≫ (projection (ordinaryFunctor k k) Q).f n :=
    congrArg (fun m => m.f (n : ℤ)) (projection_map (ordinaryFunctor k k) f)
  have nat : (ordinaryNonnegativeIso k k P.space n).inv ≫
      ((ordinaryFunctor k k).map f.map).f n =
      (chainMap k k f.map).f n ≫ (ordinaryNonnegativeIso k k Q.space n).inv := by
    change _ ≫ (HomologicalComplex.extendMap (chainMap k k f.map) (degreeEmbedding 0)).f _ = _
    rw [HomologicalComplex.extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) by
      change (0 : ℤ) + n = n; omega)]
    simp [ordinaryNonnegativeIso]
  rw [basis_eq,basis_eq]
  change (push f).f (n : ℤ) ((projection (ordinaryFunctor k k) P).f n _) = _
  rw [← ModuleCat.comp_apply,eq,ModuleCat.comp_apply]
  congr 1
  erw [← ModuleCat.comp_apply,nat,
    ModuleCat.comp_apply]
  congr 1
  exact (P202.SingularChains.chainMap_single k k f.map n s.val 1).trans (by rw [ht])

lemma liftSimplex {n : ℕ} (s : C(Δ n, Orbit A)) : ∃ t : C(Δ n, Total A), π A ∘ t = s := by
  obtain ⟨x,⟨H⟩⟩ := id_nullhomotopic (Δ n)
  obtain ⟨a,ha⟩ := (covering A).surjective (s x)
  let L := s.comp H.symm.toContinuousMap
  have h : ∀ z, L (0,z) = π A ((ContinuousMap.const (Δ n) a) z) := fun z =>
    (congrArg s (H.symm.map_zero_left z)).trans ha.symm
  let K := (covering A).isCoveringMap.liftHomotopy L _ h
  refine ⟨⟨fun z => K (1,z),K.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  funext z
  exact (congrFun ((covering A).isCoveringMap.liftHomotopy_lifts L _ h) (1,z)).trans
    (congrArg s (H.symm.map_one_left z))

abbrev σ {P : Pair.{u}} {n : ℕ} (s : Outside P n) := simplexEquiv P.space n s.val
abbrev J (n : ℕ) := Outside (borel A) n
def liftS {n : ℕ} (s : J A n) := (liftSimplex A (σ s)).choose
lemma lift_eq {n : ℕ} (s : J A n) (x : Δ n) : π A (liftS A s x) = σ s x :=
  congrFun (liftSimplex A (σ s)).choose_spec x

def tr {n : ℕ} (z : A.G × J A n) : C(Δ n, Total A) :=
  ⟨fun x => z.1 • liftS A z.2 x,(continuous_const_smul _).comp (liftS A z.2).continuous⟩
lemma tr_proj {n : ℕ} (z : A.G × J A n) (x : Δ n) : π A (tr A z x) = σ z.2 x :=
  (Quotient.sound (s := MulAction.orbitRel A.G (Total A))
    (show tr A z x ∈ MulAction.orbit A.G (liftS A z.2 x) from ⟨z.1,rfl⟩)).trans (lift_eq A z.2 x)

def idx {n : ℕ} (z : A.G × J A n) : Outside (up A) n := by
  refine ⟨(simplexEquiv _ n).symm (tr A z),?_⟩
  intro h
  apply z.2.property
  intro x
  change σ z.2 x ∈ (borel A).subspace
  rw [← tr_proj A z]
  apply (proj A).mapsTo
  simpa only [Equiv.apply_symm_apply] using h x
lemma idx_eq {n : ℕ} (z : A.G × J A n) (x : Δ n) : σ (idx A z) x = tr A z x :=
  DFunLike.congr_fun ((simplexEquiv (up A).space n).apply_symm_apply (tr A z)) x

lemma idx_bij (n : ℕ) : Function.Bijective (idx A (n := n)) := by
  let a : Δ n := Convexity.StdSimplex.single 0
  constructor
  · rintro ⟨g,s⟩ ⟨h,t⟩ he
    have eq (x : Δ n) := (idx_eq A (g,s) x).symm.trans
      ((congrArg (fun u : Outside (up A) n => σ u x) he).trans (idx_eq A (h,t) x))
    have est : s = t := Subtype.ext ((simplexEquiv _ n).injective (ContinuousMap.ext fun x =>
      (tr_proj A (g,s) x).symm.trans ((congrArg (π A) (eq x)).trans (tr_proj A (h,t) x))))
    subst t
    exact Prod.ext (IsCancelSMul.right_cancel g h (liftS A s a).1 (congrArg Prod.fst (eq a))) rfl
  · intro s
    let t : J A n := ⟨(simplexEquiv _ n).symm ((proj A).map.hom.comp (σ s)),by
      intro ht
      apply s.property
      intro x
      have hx : π A (σ s x) ∈ (borel A).subspace := by
        have aux := ht x
        rw [Equiv.apply_symm_apply] at aux
        exact aux
      obtain ⟨w,hw,hw'⟩ := hx
      obtain ⟨g,hg⟩ := (covering A).apply_eq_iff_mem_orbit.mp hw'.symm
      rw [show simplexEquiv _ _ s.val x = g • w from hg.symm]
      exact (deck A g).mapsTo hw⟩
    have ht (x : Δ n) : σ t x = π A (σ s x) :=
      DFunLike.congr_fun ((simplexEquiv _ n).apply_symm_apply ((proj A).map.hom.comp (σ s))) x
    obtain ⟨g,hg⟩ := (covering A).apply_eq_iff_mem_orbit.mp
      ((ht a).symm.trans (lift_eq A t a).symm)
    refine ⟨(g,t),Subtype.ext ((simplexEquiv _ n).injective ?_)⟩
    apply DFunLike.coe_injective
    apply (covering A).isCoveringMap.eq_of_comp_eq (σ (idx A (g,t))).continuous (σ s).continuous _ a
    · exact (idx_eq A (g,t) a).trans hg
    · exact funext fun x => (congrArg (π A) (idx_eq A (g,t) x)).trans
        ((tr_proj A (g,t) x).trans (ht x))

abbrev U (i : ℤ) := V (up A) i
abbrev B (i : ℤ) := V (borel A) i
abbrev ρ (g : A.G) (i : ℤ) := lin (deck A g) i
abbrev pr (i : ℤ) := lin (proj A) i
def β (n : ℕ) : Module.Basis (A.G × J A n) k (U A n) :=
  (basis (up A) n).reindex (Equiv.ofBijective _ (idx_bij A n)).symm
lemma βeq (n : ℕ) (z : A.G × J A n) : β A n z = basis (up A) n (idx A z) := by
  rw [β, Module.Basis.reindex_apply]; rfl
lemma βpr (n : ℕ) (z : A.G × J A n) : pr A n (β A n z) = basis (borel A) n z.2 := by
  rw [βeq]
  exact basis_map _ _ _ _ fun x => (congrArg (π A) (idx_eq A z x)).trans (tr_proj A z x)
lemma βact (n : ℕ) (g : A.G) (z : A.G × J A n) :
    ρ A g n (β A n z) = β A n (g*z.1,z.2) := by
  rw [βeq,βeq]
  apply basis_map
  intro x
  change g • σ (idx A z) x = σ (idx A (g*z.1,z.2)) x
  rw [idx_eq,idx_eq]
  exact (mul_smul g z.1 (liftS A z.2 x)).symm

lemma descend (n : ℕ) {M : Type*} [AddCommGroup M] [Module k M]
    (f : U A n →ₗ[k] M) (h : ∀ g z, f (ρ A g n z) = f z) :
    ∃ l : B A n →ₗ[k] M, ∀ z, l (pr A n z) = f z := by
  let l := (basis (borel A) n).constr k (fun s => f (β A n (1,s)))
  refine ⟨l,LinearMap.congr_fun (show l.comp (pr A n) = f from ?_)⟩
  apply (β A n).ext
  rintro ⟨g,s⟩
  rw [LinearMap.comp_apply,βpr]
  dsimp only [l]
  rw [Module.Basis.constr_basis,← h g,βact,mul_one]


lemma surj (n : ℕ) : Function.Surjective (pr A n) := by
  let l := (basis (borel A) n).constr k (fun s => β A n (1,s))
  have hl : (pr A n).comp l = LinearMap.id := by
    apply (basis (borel A) n).ext
    intro s
    rw [LinearMap.comp_apply,LinearMap.id_apply]
    dsimp only [l]
    rw [Module.Basis.constr_basis,βpr]
  exact fun x => ⟨l x,LinearMap.congr_fun hl x⟩

abbrev D (P : Pair.{u}) (i j : ℤ) := ((Cn P).d i j).hom
lemma commute {P Q : Pair.{u}} (f : P ⟶ Q) (i j : ℤ) (x : V P i) :
    D Q i j (lin f i x) = lin f j (D P i j x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((push f).comm i j)) x

lemma square (P : Pair.{u}) (i j l : ℤ) (x : V P i) :
    D P j l (D P i j x) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((Cn P).d_comp_d i j l)) x

lemma lin_comp {P Q R : Pair.{u}} (f : P ⟶ Q) (g : Q ⟶ R) (i : ℤ) (x : V P i) :
    lin g i (lin f i x) = lin (f ≫ g) i x :=
  DFunLike.congr_fun (congrArg (fun m => (m.f i).hom)
    ((relativeFunctor (ordinaryFunctor k k)).map_comp f g).symm) x

lemma mul (g h : A.G) (i : ℤ) (x : U A i) :
    ρ A g i (ρ A h i x) = ρ A (g*h) i x := by
  have he : deck A h ≫ deck A g = deck A (g*h) :=
    PairMap.ext _ _ (TopCat.ext fun z => (mul_smul g h z).symm)
  exact (lin_comp _ _ _ _).trans (congrArg (fun m : up A ⟶ up A => lin m i x) he)

lemma invariant (g : A.G) (i : ℤ) (x : U A i) : pr A i (ρ A g i x) = pr A i x := by
  have he : deck A g ≫ proj A = proj A :=
    PairMap.ext _ _ (TopCat.ext fun z => (covering A).apply_eq_iff_mem_orbit.mpr ⟨g,rfl⟩)
  exact (lin_comp _ _ _ _).trans (congrArg (fun m : up A ⟶ borel A => lin m i x) he)

open P202Specs.UniversalCoefficientsCohomology
open P202.UniversalCoefficientsCohomology
open P103.Specs.Ch10.Complexes (cycles homologyClass)
lemma vanishing (d : ℕ) (hd : Bottom A d) (n : ℕ) (hn : n < d) :
    Subsingleton ((Cn (up A)).homology (n : ℤ)) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty A.E)
  let F := relativeHomologyFunctor k k (n : ℤ)
  have he : 𝟙 (F.obj (up A)) = F.map (down A) ≫ F.map (inc A e) := by
    rw [← F.map_id,← F.map_comp]
    exact (P202.PrismHomotopy.relativeHomology k k (retract A e).some n).1
  have : Subsingleton (F.obj (pt A.W)) := hd.2 n hn
  refine ⟨fun x y => ?_⟩
  change (𝟙 (F.obj (up A))) x = (𝟙 (F.obj (up A))) y
  rw [he,ModuleCat.comp_apply,ModuleCat.comp_apply,Subsingleton.elim (F.map (down A) x)
    (F.map (down A) y)]

lemma fill (d : ℕ) (hd : Bottom A d) (n : ℕ) (hn : n < d) (x : U A n)
    (hx : D (up A) n (n-1) x = 0) : ∃ y, D (up A) (n+1) n y = x := by
  let z : cycles (Cn (up A)) (n : ℤ) := ⟨x, by
    change D (up A) n ((ComplexShape.down ℤ).next n) x = 0
    rw [ChainComplex.next]; exact hx⟩
  have := vanishing A d hd n hn
  have hz : homologyClass (Cn (up A)) (n : ℤ) z = 0 := by
    apply (quotientHomologyEquiv k (Cn (up A)) (n : ℤ)).symm.injective
    exact Subsingleton.elim _ _
  have hh := (Submodule.Quotient.mk_eq_zero _).mp hz
  change ∃ y, D (up A) ((ComplexShape.down ℤ).prev n) n y = x at hh
  rw [ChainComplex.prev] at hh
  exact hh

/-- Contract in the exact range by lifting the projected free generators. -/
lemma splitting (d : ℕ) (hd : Bottom A d) (n : ℕ) (hn : n ≤ d) :
    ∃ s : U A (n-1) →ₗ[k] U A n,
      (∀ g x, s (ρ A g (n-1) x) = ρ A g n (s x)) ∧
      ∀ x, D (up A) (n-1) (n-1-1) x = 0 → D (up A) n (n-1) (s x) = x := by
  induction n with
  | zero =>
    have := ModuleCat.subsingleton_of_isZero
      (P202.RelativeSingularChains.ordinary_negative k k (up A) ((0 : ℕ)-1 : ℤ) (by norm_num)).1
    exact ⟨0,fun g _ => (map_zero (ρ A g 0)).symm,fun _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨s,hs,ds⟩ := ih (by omega)
    rw [Nat.cast_succ,add_sub_cancel_right]
    let r : U A n →ₗ[k] U A n := LinearMap.id - s.comp (D (up A) n (n-1))
    have dr (x : U A n) : D (up A) n (n-1) (r x) = 0 := by
      change D (up A) n (n-1) (x - s _) = 0
      rw [map_sub,ds _ (square _ _ _ _ _),sub_self]
    have hr (g : A.G) (x : U A n) : r (ρ A g n x) = ρ A g n (r x) := by
      simp only [r,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
      rw [commute (deck A g),hs]
    choose b hb using fun j : J A n => fill A d hd n hn _ (dr (β A n (1,j)))
    let t := (β A n).constr k fun z => ρ A z.1 (n+1) (b z.2)
    refine ⟨t,?_,?_⟩
    · intro g
      apply LinearMap.congr_fun (show t.comp (ρ A g n) = (ρ A g (n+1)).comp t from ?_)
      apply (β A n).ext
      intro z
      rw [LinearMap.comp_apply,LinearMap.comp_apply,βact]
      dsimp only [t]
      rw [Module.Basis.constr_basis,Module.Basis.constr_basis,mul]
    · have dt : (D (up A) (n+1) n).comp t = r := by
        apply (β A n).ext
        rintro ⟨g,j⟩
        rw [LinearMap.comp_apply]
        dsimp only [t]
        rw [Module.Basis.constr_basis,commute (deck A g),hb,← hr,βact,mul_one]
      intro x hx
      refine (LinearMap.congr_fun dt x).trans ?_
      simp [r,hx]

abbrev Z (P : Pair.{u}) (n : ℕ) := cycles (Cn P) (n : ℤ)
lemma cycle {P : Pair.{u}} {n : ℕ} (x : V P n) :
    x ∈ Z P n ↔ D P n (n-1) x = 0 := by
  change D P n ((ComplexShape.down ℤ).next n) x = 0 ↔ _
  rw [ChainComplex.next]

lemma cycleLift (n : ℕ) (hn : Bottom A n) (y : Z (borel A) n) :
    ∃ x : Z (up A) n, pr A n x.val = y.val := by
  obtain ⟨s,hs,ds⟩ := splitting A n hn n le_rfl
  have aux (i : ℤ) (hi : 0 ≤ i) (f : U A i →ₗ[k] B A n)
      (hf : ∀ g x, f (ρ A g i x) = f x) :
      ∃ l : B A i →ₗ[k] B A n, ∀ z, l (pr A i z) = f z := by
    lift i to ℕ using hi
    exact descend A i f hf
  obtain ⟨l,hl⟩ := aux (n-1) (by have := hn.1; omega) ((pr A n).comp s) (by
    intro g x
    rw [LinearMap.comp_apply,hs,invariant,LinearMap.comp_apply])
  obtain ⟨z,hz⟩ := surj A n y.val
  refine ⟨⟨z - s (D (up A) n (n-1) z),(cycle _).mpr ?_⟩,?_⟩
  · rw [map_sub,ds _ (square _ _ _ _ _),sub_self]
  · change pr A n (z - s _) = y.val
    rw [map_sub,hz,← LinearMap.comp_apply,← hl,← commute (proj A),hz,
      (cycle _).mp y.property,map_zero,sub_zero]

abbrev DualC (P : Pair.{u}) := dualChain k k (Cn P)
abbrev CoZ (P : Pair.{u}) (n : ℕ) := cycles (DualC P) (n : ℤ)
abbrev val {P : Pair.{u}} {n : ℕ} (a : CoZ P n) : V P n →ₗ[k] k := a.val
abbrev cls {P : Pair.{u}} {n : ℕ} (a : CoZ P n) : H P n :=
  cycleClass k (DualC P) (n : ℤ) a

lemma closed {P : Pair.{u}} {n : ℕ} (a : V P n →ₗ[k] k) :
    a ∈ CoZ P n ↔ ∀ x, a (D P (n+1) n x) = 0 := by
  change ((DualC P).d n ((ComplexShape.up ℤ).next n)).hom a = 0 ↔ _
  rw [CochainComplex.next]
  exact LinearMap.ext_iff

lemma cls_eq {P : Pair.{u}} {n : ℕ} (a b : CoZ P n) :
    cls a = cls b ↔ ∀ x : Z P n, val a x.val = val b x.val := by
  constructor
  · intro h x
    exact (evaluation_formula k k _ _ a x).symm.trans
      ((congrArg (fun t : H P n => evaluation k k (Cn P) n t (cycleClass k (Cn P) n x)) h).trans
      (evaluation_formula k k _ _ b x))
  · intro h
    apply (P202.UniversalCoefficients.evaluation_bijective k (Cn P) n).1
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := cycleClass_surjective k (Cn P) n z
    exact (evaluation_formula k k _ _ a x).trans ((h x).trans (evaluation_formula k k _ _ b x).symm)

def pre {P Q : Pair.{u}} (f : P ⟶ Q) {n : ℕ} (a : CoZ Q n) : CoZ P n :=
  P103.Specs.Ch10.Complexes.cyclesMap
    ((P202Specs.CohomologyPairs.relativeCochainFunctor k k).map f.op) (n : ℤ) a
lemma pre_val {P Q : Pair.{u}} (f : P ⟶ Q) {n : ℕ} (a : CoZ Q n) (x : V P n) :
    val (pre f a) x = val a (lin f n x) := rfl
lemma pre_cls {P Q : Pair.{u}} (f : P ⟶ Q) {n : ℕ} (a : CoZ Q n) :
    pull f n (cls a) = cls (pre f a) :=
  cycleClass_map k ((P202Specs.CohomologyPairs.relativeCochainFunctor k k).map f.op) _ _

lemma proj_inj (n : ℕ) (hn : Bottom A n) : Function.Injective (pull (proj A) n) := by
  intro u v
  obtain ⟨a,rfl⟩ := cycleClass_surjective k (DualC (borel A)) n u
  obtain ⟨b,rfl⟩ := cycleClass_surjective k (DualC (borel A)) n v
  change pull (proj A) n (cls a) = pull (proj A) n (cls b) → cls a = cls b
  rw [pre_cls,pre_cls,cls_eq,cls_eq]
  intro h y
  obtain ⟨x,hx⟩ := cycleLift A n hn y
  rw [← hx]
  exact h x

lemma proj_lift (n : ℕ) (hn : Bottom A n) (u : H (up A) n)
    (hu : ∀ g, pull (deck A g) n u = u) : ∃ v, pull (proj A) n v = u := by
  obtain ⟨a,rfl⟩ := cycleClass_surjective k (DualC (up A)) n u
  have ha (g : A.G) (x : Z (up A) n) : val a (ρ A g n x.val) = val a x.val :=
    (cls_eq (pre (deck A g) a) a).mp ((pre_cls _ _).symm.trans (hu g)) x
  obtain ⟨s,hs,ds⟩ := splitting A n hn n le_rfl
  let r : U A n →ₗ[k] U A n := LinearMap.id - s.comp (D (up A) n (n-1))
  have dr (x : U A n) : D (up A) n (n-1) (r x) = 0 := by
    change D (up A) n (n-1) (x - s _) = 0
    rw [map_sub,ds _ (square _ _ _ _ _),sub_self]
  have hr (g : A.G) (x : U A n) : r (ρ A g n x) = ρ A g n (r x) := by
    simp only [r,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
    rw [commute (deck A g),hs]
  have hr' (x : U A n) (hx : D (up A) n (n-1) x = 0) : r x = x := by
    simp [r,hx]
  obtain ⟨b,hb⟩ := descend A n ((val a).comp r) (by
    intro g x
    rw [LinearMap.comp_apply,hr,LinearMap.comp_apply]
    exact ha g ⟨r x,(cycle _).mpr (dr x)⟩)
  have hc : b ∈ CoZ (borel A) n := by
    apply (closed _).mpr
    intro y
    have sur : Function.Surjective (pr A ((n : ℤ)+1)) := by
      rw [← Nat.cast_succ]; exact surj A _
    obtain ⟨x,rfl⟩ := sur y
    rw [commute (proj A),hb,LinearMap.comp_apply,hr' _ (square _ _ _ _ _)]
    exact (closed (val a)).mp a.property x
  refine ⟨cls ⟨b,hc⟩,?_⟩
  rw [pre_cls]
  apply (cls_eq _ a).mpr
  intro x
  change b (pr A n x.val) = val a x.val
  rw [hb,LinearMap.comp_apply,hr' _ ((cycle _).mp x.property)]

lemma inc_down (e : A.E) (n : ℕ) (u : H (pt A.W) n) :
    pull (inc A e) n (pull (down A) n u) = u := by
  rw [comp]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((P202.CohomologyPairs.functoriality k k).2.2.1 (pt A.W) n)) u

lemma down_inc (e : A.E) (n : ℕ) (u : H (up A) n) :
    pull (down A) n (pull (inc A e) n u) = u := by
  rw [comp]
  have h := (P202.CohomologyPairs.homotopy_invariant k k).2 (retract A e).some n
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (h.symm.trans ((P202.CohomologyPairs.functoriality k k).2.2.1 (up A) n))) u

theorem restriction : PowerLiftSpec.restriction.{u} := by
  intro X n hn e
  constructor
  · intro a b hab
    apply proj_inj X n hn
    rw [← down_inc X e n (pull (proj X) n a),← down_inc X e n (pull (proj X) n b),
      comp (inc X e),comp (inc X e)]
    exact congrArg (pull (down X) n) hab
  · intro a
    constructor
    · intro ha
      obtain ⟨b,hb⟩ := proj_lift X n hn (pull (down X) n a) (by
        intro g
        have h : deck X g ≫ down X = down X ≫ act X g := rfl
        rw [comp,h,← comp,ha g])
      exact ⟨b,(comp (inc X e) (proj X) n b).symm.trans
        ((congrArg (pull (inc X e) n) hb).trans (inc_down X e n a))⟩
    · rintro ⟨b,rfl⟩ g
      have h : deck X g ≫ proj X = proj X :=
        PairMap.ext _ _ (TopCat.ext fun z => (covering X).apply_eq_iff_mem_orbit.mpr ⟨g,rfl⟩)
      have h' : inc X e ≫ deck X g ≫ down X = act X g := rfl
      unfold fiber
      rw [← comp,← h',← comp,← comp,down_inc,comp (deck X g),h]

open Top03.Products.Expected (productPairMap fstPairMap sndPairMap)

lemma exterior_restriction (X Y : Data.{u}) (x : X.E) (y : Y.E)
    (p q : ℕ) (a : H (borel X) p) (b : H (borel Y) q) :
    pull (productPairMap (collarMap (fiber X x)) (collarMap (fiber Y y))).unionMap
      (p+q) (exterior (borel X) (borel Y) p q a b) =
    exterior (pt X.W) (pt Y.W) p q (pull (fiber X x) p a) (pull (fiber Y y) q b) := by
  exact pairing X Y x y _ _ (wedgeOpen _ _) (wedgeOpen _ _)
    (productPairMap (collarMap (fiber X x)) (collarMap (fiber Y y)))
    (fstPairMap _ _ ≫ retractCollar _) (sndPairMap _ _ ≫ retractCollar _)
    (fstPairMap _ _ ≫ retractCollar _) (sndPairMap _ _ ≫ retractCollar _)
    rfl rfl p q a b

theorem smashPairing : PowerLiftSpec.smashPairing.{u} := by
  intro X Y x y hx hy p q a b
  obtain ⟨t⟩ := ProductsCoefficients.extended_exists.{0,u} k
  obtain ⟨_,_,hd,_,hc⟩ := ProductsReducedKunneth.isos k X.W Y.W hx hy
  have bd := ProductsReducedKunneth.cb k t.toComparison (downProd X.W Y.W) hd (p+q)
  have bc := ProductsReducedKunneth.cb k t.toComparison (collapse X.W Y.W) hc (p+q)
  obtain ⟨w,hw⟩ := bd.2 (exterior (pt X.W) (pt Y.W) p q
    (pull (fiber X x) p a) (pull (fiber Y y) q b))
  obtain ⟨z,hz⟩ := bc.2 (pull (forgetK X.W Y.W) (p+q) w)
  refine ⟨z,⟨w,hz,hw,hw.trans (exterior_restriction X Y x y p q a b).symm⟩,?_⟩
  rintro z' ⟨w',hz',hw',_⟩
  have ew : w' = w := bd.1 (hw'.trans hw.symm)
  subst w'
  exact bc.1 (hz'.trans hz.symm)


open scoped unitInterval
open P202Specs.GoodPairQuotient (quotientPairMap)
open P202.GoodPairQuotient (relativeMap_isIso_of_absolute nonnegative_homotopy_isIso)
open HomologicalComplex P202.CohomologyExcisionMV

def cylinderGood (P : Pair.{u}) (h : P.subspace.Nonempty) :
    P202Specs.GoodPairQuotient.Data.{u} := by
  let x := h.choose
  have hx := h.choose_spec
  let t : (cylinder P).space → I := fun z => z.val.1
  have ct : Continuous t := continuous_fst.comp continuous_subtype_val
  let U := (collar P).subspace
  have mem (z : U) : z.val.val.2 ∈ P.subspace := (retractCollar P).mapsTo z.property
  refine {
    pair := cylinder P
    nonempty := ⟨⟨(1,x),Or.inr hx⟩,rfl⟩
    closed := isClosed_eq ct continuous_const
    neighborhood := U
    open_neighborhood := isOpen_lt continuous_const (continuous_subtype_val.comp ct)
    subset_neighborhood := ?_
    deformation := ⟨fun p => ⟨⟨(max p.1 (t p.2.val),p.2.val.val.2),Or.inr (mem p.2)⟩,
      lt_of_lt_of_le p.2.property (show (t p.2.val).val ≤ (max p.1 (t p.2.val)).val from
        le_max_right _ _)⟩,?_⟩
    at_zero := ?_
    at_one := ?_
    fixes := ?_ }
  · intro z hz
    change t z = 1 at hz
    change 1/2 < (t z).val
    rw [hz]
    norm_num
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_fst.max (ct.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  · intro z
    exact Subtype.ext (Subtype.ext (Prod.ext (max_eq_right (t z.val).property.1) rfl))
  · intro z
    exact max_eq_left (t z.val).property.2
  · intro s z hz
    change t z.val = 1 at hz
    exact Subtype.ext (Subtype.ext (Prod.ext (max_eq_right (show s ≤ t z.val by
      rw [hz]; exact s.property.2)) rfl))

lemma lower_iso (P : Pair.{u}) (n : ℕ) :
    IsIso (homologyMap (relativeMap (chainFunctor k k) (lower P)) n) := by
  apply relativeMap_isIso_of_absolute
  · let j : P.sub ⟶ (cylinder P).sub :=
      TopCat.ofHom ⟨fun z => ⟨⟨(1,z.val),Or.inr z.property⟩,rfl⟩,
        ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _⟩
    have e : (lower P).restrict ≫ j = 𝟙 (cylinder P).sub :=
      TopCat.ext fun z => Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))
    intro i
    apply nonnegative_homotopy_isIso k _ j
    · rw [e]
      exact ContinuousMap.Homotopy.refl _
    · exact ContinuousMap.Homotopy.refl _
  · let j : P.space ⟶ (cylinder P).space :=
      TopCat.ofHom ⟨fun z => ⟨(0,z),Or.inl rfl⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩
    intro i
    apply nonnegative_homotopy_isIso k _ j
    · refine ⟨⟨fun p => ⟨(min p.1 p.2.val.1,p.2.val.2),p.2.property.imp_left fun a => by
        rw [a]; exact min_eq_right p.1.property.1⟩,?_⟩,?_,?_⟩
      · exact ((continuous_fst.min (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      · intro z
        exact Subtype.ext (Prod.ext (min_eq_left z.val.1.property.1) rfl)
      · intro z
        exact Subtype.ext (Prod.ext (min_eq_right z.val.1.property.2) rfl)
    · exact ContinuousMap.Homotopy.refl _

lemma cohomologyIso {P Q : Pair.{u}} (f : P ⟶ Q)
    (hf : ∀ i, IsIso (homologyMap (relativeMap (chainFunctor k k) f) i)) (n : ℕ) :
    Function.Bijective (pull f n) := by
  have hn : QuasiIso (relativeMap (chainFunctor k k) f) :=
    (quasiIso_iff _).mpr fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (hf i)
  have h : QuasiIso ((relativeExtensionIso k P).hom ≫ push f) := by
    unfold push
    rw [relativeExtensionIso_natural]
    infer_instance
  have hi : QuasiIso (push f) := (quasiIso_iff_comp_left _ _).mp h
  obtain ⟨e,he⟩ := P202.FreeChainDual.homotopy_equivalence (Cn P) (Cn Q)
    ⟨0, fun i l => (P202.RelativeSingularChains.ordinary_negative k k P i l).1⟩
    ⟨0, fun i l => (P202.RelativeSingularChains.ordinary_negative k k Q i l).1⟩ (push f)
  have : QuasiIso ((P202Specs.CohomologyPairs.relativeCochainFunctor k k).map f.op) := by
    have hh := (dualHomotopyEquiv k k e).quasiIso_hom
    change QuasiIso ((P202Specs.CohomologyPairs.dualComplexFunctor k k (.down ℤ)).map e.hom.op) at hh
    rw [he] at hh
    exact hh
  apply (ConcreteCategory.isIso_iff_bijective
    (homologyMap ((P202Specs.CohomologyPairs.relativeCochainFunctor k k).map f.op) (n : ℤ))).mp
  infer_instance

theorem cofiberComparison : PowerLiftSpec.cofiberComparison.{u} := by
  intro P h n
  exact ⟨cohomologyIso _ (lower_iso P) n,cohomologyIso _ (fun i =>
    P202.GoodPairQuotient.relative_quotient_isIso_conditional
      P202.Excision.isomorphism P202.Excision.naturality k (cylinderGood P h) i) n⟩

lemma cylinder_naturality {P Q : Pair.{u}} (f : P ⟶ Q) (n : ℕ) (b : H Q n) :
    pull (cylinderMap f) n (pull (lower Q) n b) = pull (lower P) n (pull f n b) := by
  rw [comp,comp]
  rfl

theorem basedRestriction : PowerLiftSpec.basedRestriction.{u} := by
  intro X d hd e
  have hp : (pt X.W).subspace.Nonempty := ⟨X.W.point,rfl⟩
  have hb : (borel X).subspace.Nonempty := ⟨_,(fiber X e).mapsTo (show X.W.point ∈ (pt X.W).subspace from rfl)⟩
  obtain ⟨hl,hq⟩ := cofiberComparison _ hb d
  have hf := (cofiberComparison _ hp d).1
  obtain ⟨hi,hr⟩ := restriction X d hd e
  dsimp only
  constructor
  · intro a b h
    apply hq.1
    dsimp only at h
    obtain ⟨v,hv⟩ := hl.2 (pull (quotientPairMap (cylinder (borel X))) d a)
    obtain ⟨w,hw⟩ := hl.2 (pull (quotientPairMap (cylinder (borel X))) d b)
    rw [← hv,← hw,cylinder_naturality,cylinder_naturality] at h
    rw [← hv,← hw,hi (hf.1 h)]
  · intro a
    rw [hr]
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨z,hz⟩ := hq.2 (pull (lower (borel X)) d b)
      exact ⟨z,by rw [hz,cylinder_naturality]⟩
    · rintro ⟨b,hb'⟩
      obtain ⟨v,hv⟩ := hl.2 (pull (quotientPairMap (cylinder (borel X))) d b)
      rw [← hv,cylinder_naturality] at hb'
      exact ⟨v,hf.1 hb'⟩

open private compactlyGenerated_kification compactlyGenerated_interval_prod
  compactlyGenerated_prod_compact continuous_to_kification continuous_from_kification_id from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open SpaceBridge (smashPoint)
open SmashComparison (quot kp q)
theorem smashRetraction : PowerLiftSpec.smashRetraction.{u} := by
  constructor
  · intro X h
    obtain ⟨r,hr⟩ := SmashComparison.retract X h
    exact ⟨r,hr⟩
  intro X Y R S
  let L (t : I) (p : kp X Y) : W (smash X Y) :=
    ⟨(max (R.r (t,p.1)).val.1 (S.r (t,p.2)).val.1,
      smashPoint X Y (R.r (t,p.1)).val.2 (S.r (t,p.2)).val.2),by
      rcases (R.r (t,p.1)).property with a|a
      · rcases (S.r (t,p.2)).property with b|b
        · exact .inl (by dsimp only; rw [a,b,max_self])
        · exact .inr ((collapse X Y).mapsTo (show (_,_) ∈ (kFat X Y).subspace from Or.inr b))
      · exact .inr ((collapse X Y).mapsTo (show (_,_) ∈ (kFat X Y).subspace from Or.inl a))⟩
  have c : Continuous (fun z : I × kp X Y => L z.1 z.2) := by
    let : UCompactlyGeneratedSpace.{u} (I × kp X Y) := compactlyGenerated_interval_prod
    have h := (forgetK X Y).map.hom.continuous.comp (continuous_snd (X := I))
    have a := continuous_subtype_val.comp (R.r.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp h)))
    have b := continuous_subtype_val.comp (S.r.continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp h)))
    exact (((continuous_fst.comp a).max (continuous_fst.comp b)).prodMk
      ((quot X Y).continuous.comp (SmashComparison.toK (X := X) (Y := Y)
        (f := fun z : I × kp X Y => ((R.r (z.1,z.2.1)).val.2,(S.r (z.1,z.2.2)).val.2))
        ((continuous_snd.comp a).prodMk (continuous_snd.comp b))))).subtype_mk _
  -- Clamp the time component to t, so that it is t on the collapsed wedge.
  let M (t : I) (p : kp X Y) : W (smash X Y) :=
    ⟨(min t (L t p).val.1,(L t p).val.2),(L t p).property.imp_left fun e =>
      (show min t (L t p).val.1 = 0 by rw [e,min_eq_right (show (0:I) ≤ t from t.property.1)])⟩
  have base (t : I) (p : kp X Y) (h : p ∈ (kFat X Y).subspace) :
      M t p = (⟨(t,(smash X Y).point),Or.inr rfl⟩ : W (smash X Y)) := by
    apply Subtype.ext
    apply Prod.ext
    · apply min_eq_left
      rcases h with h|h
      · exact le_max_of_le_left (le_of_eq (congrArg (fun v : W X => v.val.1)
          (R.fix ⟨(t,p.1),Or.inr h⟩)).symm)
      · exact le_max_of_le_right (le_of_eq (congrArg (fun v : W Y => v.val.1)
          (S.fix ⟨(t,p.2),Or.inr h⟩)).symm)
    · apply (collapse X Y).mapsTo (x := ((R.r (t,p.1)).val.2,(S.r (t,p.2)).val.2))
      exact h.imp (fun e => (congrArg (fun v : W X => v.val.2)
        (R.fix ⟨(t,p.1),Or.inr e⟩)).trans e) (fun e =>
          (congrArg (fun v : W Y => v.val.2) (S.fix ⟨(t,p.2),Or.inr e⟩)).trans e)
  let r : I × smash X Y → W (smash X Y) := fun z => Quot.lift (M z.1)
    (fun a b e => (base _ a e.1).trans (base _ b e.2).symm) z.2
  have cr : Continuous r := by
    apply (quot X Y).continuous_lift_prod_right
    have h := continuous_subtype_val.comp c
    exact ((continuous_fst.min (continuous_fst.comp h)).prodMk (continuous_snd.comp h)).subtype_mk _
  refine ⟨⟨⟨r,cr⟩,?_⟩,fun _ _ _ => rfl⟩
  rintro ⟨⟨t,x⟩,ht|hx⟩
  · change t = 0 at ht
    subst t
    obtain ⟨p,rfl⟩ := (quot X Y).surjective x
    apply Subtype.ext
    exact Prod.ext (min_eq_left (L 0 p).val.1.property.1)
      (congrArg₂ (smashPoint X Y) (congrArg (fun v : W X => v.val.2)
        (R.fix ⟨(0,p.1),Or.inl rfl⟩)) (congrArg (fun v : W Y => v.val.2)
        (S.fix ⟨(0,p.2),Or.inl rfl⟩)))
  · change x = (smash X Y).point at hx
    subst x
    exact base t (X.point,Y.point) (Or.inl rfl)

lemma permAux (D : Data.{u}) {n : ℕ} {X Y : BasedSpace.{u}} {p : (Fin n → X) → Y}
    (h : Permutes D X Y p) (sur : Function.Surjective p)
    (R : Retraction X) (T : Retraction Y)
    (ht : ∀ t x b, (T.r (t,p x)).val.1 ≤ b ↔ ∀ i, min t (R.r (t,x i)).val.1 ≤ b)
    (hp : ∀ t x, (T.r (t,p x)).val.2 = p (fun i => (R.r (t,x i)).val.2)) : Regular D := by
  obtain ⟨e,he,hg⟩ := h
  let r : I × D.W → W D.W := fun z =>
    let v := T.r (z.1,e.symm z.2)
    ⟨(v.val.1,e v.val.2),v.property.imp_right fun l => (congrArg e l).trans he⟩
  have c : Continuous r := by
    have a := continuous_subtype_val.comp (T.r.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
    exact ((continuous_fst.comp a).prodMk (e.continuous.comp (continuous_snd.comp a))).subtype_mk _
  refine ⟨⟨⟨r,c⟩,?_⟩,?_⟩
  swap
  · intro g t z
    obtain ⟨s,hs⟩ := hg g
    obtain ⟨x,rfl⟩ := (e.surjective.comp sur) z
    dsimp only [r,Function.comp_apply,ContinuousMap.coe_mk]
    rw [hs,e.symm_apply_apply,e.symm_apply_apply,hp,hp,hs]
    refine Prod.ext ?_ rfl
    dsimp only
    apply le_antisymm
    · rw [ht]
      exact fun i => (ht t x _).mp le_rfl (s i)
    · rw [ht]
      intro i
      obtain ⟨j,rfl⟩ := s.surjective i
      exact (ht t (x ∘ s) _).mp le_rfl j
  · intro z
    have a : z.val.1 = 0 ∨ e.symm z.val.2 = Y.point :=
      z.property.imp_right fun l => e.symm_apply_eq.mpr (l.trans he.symm)
    apply Subtype.ext
    change ((T.r (z.val.1,e.symm z.val.2)).val.1,e (T.r (z.val.1,e.symm z.val.2)).val.2) = _
    rw [show T.r (z.val.1,e.symm z.val.2) = _ from T.fix ⟨_,a⟩]
    simp

theorem permutationRegular : PowerLiftSpec.permutationRegular.{u} := by
  intro D X h e
  obtain ⟨R⟩ := h
  obtain ⟨S,hs⟩ := smashRetraction.2 X X R R
  rcases e with e|e
  · refine permAux D e ?_ R S ?_ ?_
    · intro z
      obtain ⟨p,rfl⟩ := (quot X X).surjective z
      exact ⟨![p.1,p.2],rfl⟩
    · intro t x b
      simp only [two,hs,min_max_distrib_left,max_le_iff,Fin.forall_fin_succ,
        Fin.forall_fin_zero, and_true]
      rfl
    · intro t x
      rw [two,hs]
      rfl
  · obtain ⟨T,ht⟩ := smashRetraction.2 _ _ S S
    refine permAux D e ?_ R T ?_ ?_
    · intro z
      obtain ⟨⟨a,b⟩,rfl⟩ := (quot (sq X) (sq X)).surjective z
      obtain ⟨p,rfl⟩ := (quot X X).surjective a
      obtain ⟨v,rfl⟩ := (quot X X).surjective b
      exact ⟨![p.1,p.2,v.1,v.2],rfl⟩
    · intro t x b
      simp only [four,ht,hs,min_max_distrib_left,max_le_iff,
        Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,and_assoc]
      simp only [← min_assoc,min_self]
      rfl
    · intro t x
      rw [four,ht,hs,hs]
      rfl

open P202Specs.GoodPairQuotient (quotientPair collapseSetoid)
variable {P Q : Pair.{u}}
abbrev qp (P : Pair.{u}) := quotientPairMap P
lemma qq (P : Pair.{u}) : Topology.IsQuotientMap (qp P).map :=
  @isQuotientMap_quotient_mk' P.space _ (collapseSetoid P)
lemma same {x y : P.space} (hx : x ∈ P.subspace) (hy : y ∈ P.subspace) :
    (qp P).map x = (qp P).map y := Quotient.sound (s := collapseSetoid P) (Or.inr ⟨hx,hy⟩)
def qmap (f : P ⟶ Q) : quotientPair P ⟶ quotientPair Q := by
  let l := Quotient.map (sa := collapseSetoid P) (sb := collapseSetoid Q) f.map
    (by
      intro x y h
      rcases h with rfl|⟨a,b⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨f.mapsTo a,f.mapsTo b⟩)
  exact ⟨TopCat.ofHom (X := (quotientPair P).space) (Y := (quotientPair Q).space)
    ⟨l,(qq P).continuous_iff.mpr ((qq Q).continuous.comp f.map.hom.continuous)⟩,by
      rintro _ ⟨x,h,rfl⟩
      exact (qp Q).mapsTo (f.mapsTo h)⟩

structure CollarRet (P : Pair.{u}) where
  r : C(I × P.space,(cylinder P).space)
  fix : ∀ z : (cylinder P).space, r z.val = z

def CollarRet.j (R : CollarRet P) : P ⟶ cylinder P :=
  ⟨TopCat.ofHom ⟨fun x => R.r (1,x),R.r.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x h => congrArg (fun z : (cylinder P).space => z.val.1) (R.fix ⟨(1,x),Or.inr h⟩)⟩

lemma homPull {f g : P ⟶ Q} (h : PairHomotopy f g) (n : ℕ) (z : H Q n) :
    pull f n z = pull g n z :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((P202.CohomologyPairs.homotopy_invariant k k).2 h n)) z

lemma retPull {f : P ⟶ Q} {g : Q ⟶ P} (h : PairHomotopy (𝟙 P) (f ≫ g))
    (n : ℕ) (z : H P n) : pull f n (pull g n z) = z := by
  rw [comp,← homPull h]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((P202.CohomologyPairs.functoriality k k).2.2.1 P n)) z

def CollarRet.desc (R : CollarRet P) : C(I × (quotientPair P).space,I × (quotientPair P).space) := by
  let L (t : I) (x : P.space) := ((R.r (t,x)).val.1,(qp P).map (R.r (t,x)).val.2)
  have h (t : I) (x : P.space) (hx : x ∈ P.subspace) : L t x = (t,(qp P).map x) :=
    congrArg (fun z : (cylinder P).space => (z.val.1,(qp P).map z.val.2))
      (R.fix ⟨(t,x),Or.inr hx⟩)
  let M : I × (quotientPair P).space → I × (quotientPair P).space :=
    fun z => Quotient.lift (s := collapseSetoid P) (L z.1) (by
      intro x y e
      rcases e with rfl|⟨a,b⟩
      · rfl
      · rw [h _ _ a,h _ _ b,same a b]) z.2
  refine ⟨M,(qq P).continuous_lift_prod_right ?_⟩
  have c := continuous_subtype_val.comp R.r.continuous
  exact (continuous_fst.comp c).prodMk ((qq P).continuous.comp (continuous_snd.comp c))

lemma CollarRet.desc_fix (R : CollarRet P) (t : I) (x : P.space) (hx : x ∈ P.subspace) :
    R.desc (t,(qp P).map x) = (t,(qp P).map x) :=
  congrArg (fun z : (cylinder P).space => (z.val.1,(qp P).map z.val.2))
      (R.fix ⟨(t,x),Or.inr hx⟩)

lemma quotientIso (R : CollarRet P) (hp : P.subspace.Nonempty) (n : ℕ) :
    Function.Bijective (pull (qp P) n) := by
  have h : PairHomotopy (𝟙 P) (R.j ≫ lower P) := {
    homotopy := {
      toFun := fun z => (R.r z).val.2
      continuous_toFun := continuous_snd.comp (continuous_subtype_val.comp R.r.continuous)
      map_zero_left := fun x => congrArg (fun z : (cylinder P).space => z.val.2)
        (R.fix ⟨(0,x),Or.inl rfl⟩)
      map_one_left := fun _ => rfl }
    preserves := fun t x => by
      change (R.r (t,x.val)).val.2 ∈ P.subspace
      rw [show R.r (t,x.val) = _ from R.fix ⟨_,Or.inr x.property⟩]
      exact x.property }
  have hq : PairHomotopy (𝟙 (quotientPair P)) (qmap R.j ≫ qmap (lower P)) := {
    homotopy := {
      toFun := fun z => (R.desc z).2
      continuous_toFun := continuous_snd.comp R.desc.continuous
      map_zero_left := by
        intro z
        obtain ⟨x,rfl⟩ := (qq P).surjective z
        exact congrArg (fun z : (cylinder P).space => (qp P).map z.val.2)
          (R.fix ⟨(0,x),Or.inl rfl⟩)
      map_one_left := by
        intro z
        obtain ⟨x,rfl⟩ := (qq P).surjective z
        rfl }
    preserves := by
      rintro t ⟨_,x,hx,rfl⟩
      change (R.desc (t,(qp P).map x)).2 ∈ _
      rw [R.desc_fix _ _ hx]
      exact (qp P).mapsTo hx }
  have b := (cofiberComparison P hp n).2
  have sq {U V : Pair.{u}} (f : U ⟶ V) (z : H (quotientPair V) n) :
      pull (qp U) n (pull (qmap f) n z) = pull f n (pull (qp V) n z) := by
    rw [comp,comp]; rfl
  constructor
  · intro x y e
    have a : pull (qmap (lower P)) n x = pull (qmap (lower P)) n y := by
      apply b.1
      rw [sq,sq,e]
    exact (retPull hq n x).symm.trans ((congrArg (pull (qmap R.j) n) a).trans (retPull hq n y))
  · intro z
    obtain ⟨x,hx⟩ := b.2 (pull (lower P) n z)
    exact ⟨pull (qmap R.j) n x,(sq _ _).trans ((congrArg (pull R.j n) hx).trans (retPull h n z))⟩
variable (D : Data.{u})
lemma kquot : Topology.IsQuotientMap (kpπ D) := ⟨⟨rfl⟩,Quotient.mk_surjective⟩
local instance kcg : UCompactlyGeneratedSpace.{u} (KT D) :=
  @compactlyGenerated_kification.{u} (Total D) instTopologicalSpaceProd
lemma kforget : Continuous (X := KT D) (Y := Total D) id :=
  @continuous_from_kification_id (Total D) instTopologicalSpaceProd
lemma toKT {T : Type*} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {f : T → KT D} (h : Continuous (Y := Total D) (fun t => ((f t).1,(f t).2))) :
    Continuous f := by
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro K g
  exact @continuous_to_kification (Total D) instTopologicalSpaceProd K ⟨_,h.comp g.continuous⟩

lemma baseMem (t : D.E) : π D (t,D.W.point) ∈ (KB D).subspace :=
  ⟨(t,D.W.point),rfl,rfl⟩

lemma borelRet (h : Regular D) : Nonempty (CollarRet (KB D)) := by
  obtain ⟨R,hr⟩ := h
  let L (t : I) (p : KT D) : (cylinder (KB D)).space :=
    ⟨((R.r (t,p.2)).val.1,π D (p.1,(R.r (t,p.2)).val.2)),
      (R.r (t,p.2)).property.imp_right fun e =>
        (show π D (p.1,(R.r (t,p.2)).val.2) ∈ (KB D).subspace by rw [e]; exact baseMem D _)⟩
  have c : Continuous (fun z : I × KT D => L z.1 z.2) := by
    let : UCompactlyGeneratedSpace.{u} (I × KT D) := compactlyGenerated_interval_prod
    have a := (kforget D).comp (continuous_snd (X := I))
    have b := continuous_subtype_val.comp (R.r.continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp a)))
    have d : Continuous (fun z : I × KT D => (z.2.1,(R.r (z.1,z.2.2)).val.2)) :=
      (continuous_fst.comp a).prodMk (continuous_snd.comp b)
    exact ((continuous_fst.comp b).prodMk ((kquot D).continuous.comp
      (toKT D (f := fun z : I × KT D => (z.2.1,(R.r (z.1,z.2.2)).val.2))
        d))).subtype_mk _
  let r : I × (KB D).space → (cylinder (KB D)).space := fun z =>
    Quotient.lift (s := MulAction.orbitRel D.G (Total D)) (L z.1) (by
      rintro _ p ⟨g,rfl⟩
      apply Subtype.ext
      change ((R.r (z.1,g • p.2)).val.1,π D (g • p.1,(R.r (z.1,g • p.2)).val.2)) = _
      rw [hr]
      exact Prod.ext rfl ((covering D).apply_eq_iff_mem_orbit.mpr ⟨g,rfl⟩)) z.2
  refine ⟨⟨⟨r,(kquot D).continuous_lift_prod_right c⟩,?_⟩⟩
  rintro ⟨⟨t,x⟩,ht|hx⟩
  · obtain ⟨p,rfl⟩ := (kquot D).surjective x
    exact Subtype.ext (congrArg (fun v : W D.W => (v.val.1,π D (p.1,v.val.2)))
      (R.fix ⟨(t,p.2),Or.inl ht⟩))
  · change x ∈ (KB D).subspace at hx
    obtain ⟨p,hp,rfl⟩ := hx
    exact Subtype.ext (congrArg (fun v : W D.W => (v.val.1,π D (p.1,v.val.2)))
      (R.fix ⟨(t,p.2),Or.inr hp⟩))

lemma tagBase (t e : D.E) : tag D t D.W.point = (orbitSpace D e).point :=
  same (baseMem D t) (baseMem D e)

lemma orbitRet (h : Regular D) (e : D.E) : Nonempty (Retraction (orbitSpace D e)) := by
  obtain ⟨R⟩ := borelRet D h
  have hh (z : I × (red D).space) :
      (R.desc z).1 = 0 ∨ (R.desc z).2 = (orbitSpace D e).point := by
    obtain ⟨t,x⟩ := z
    obtain ⟨y,rfl⟩ := (qq (KB D)).surjective x
    exact (R.r (t,y)).property.imp_right fun hy => same hy (baseMem D e)
  refine ⟨⟨⟨fun z => ⟨R.desc z,hh z⟩,R.desc.continuous.subtype_mk _⟩,?_⟩⟩
  rintro ⟨⟨t,x⟩,ht|hx⟩
  · obtain ⟨y,rfl⟩ := (qq (KB D)).surjective x
    exact Subtype.ext (congrArg (fun z : (cylinder (KB D)).space =>
      (z.val.1,(qp (KB D)).map z.val.2)) (R.fix ⟨(t,y),Or.inl ht⟩))
  · change x = (orbitSpace D e).point at hx
    subst x
    exact Subtype.ext (R.desc_fix t _ (baseMem D e))

open scoped Simplicial
open OrdinarySpec (sing)
lemma probeLift {n : ℕ} (s : C(Δ n,Orbit D)) :
    ∃ t : C(Δ n,(KB D).space), ∀ x, (forgetB D).map (t x) = s x := by
  obtain ⟨a,ha⟩ := liftSimplex D s
  let : T2Space (Δ n) := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let K := CompHaus.of (ULift.{u} (Δ n))
  have c : Continuous (X := K) (Y := KT D) (fun x => a x.down) :=
    (@continuous_to_kification (Total D) instTopologicalSpaceProd K
      ⟨fun x => a x.down,a.continuous.comp continuous_uliftDown⟩)
  exact ⟨⟨_,(kquot D).continuous.comp (c.comp continuous_uliftUp)⟩,congrFun ha⟩

set_option backward.defeqAttrib.useBackward false in
lemma simplexIso {X Y : TopCat.{u}} (f : X ⟶ Y) (i : Function.Injective f)
    (h : ∀ n (s : C(Δ n,Y)), ∃ t : C(Δ n,X), ∀ x, f (t x) = s x) : IsIso (sing.map f) := by
  have : IsIso (TopCat.toSSet.map f) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro n
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    constructor
    · intro a b e
      apply (X.toSSetObjEquiv n).injective
      ext t
      apply i
      exact congrArg (fun c => Y.toSSetObjEquiv n c t) e
    · intro a
      obtain ⟨t,ht⟩ := h n.unop.len (Y.toSSetObjEquiv n a)
      refine ⟨(X.toSSetObjEquiv n).symm t,?_⟩
      apply (Y.toSSetObjEquiv n).injective
      ext x
      change f (X.toSSetObjEquiv n ((X.toSSetObjEquiv n).symm t) x) = _
      rw [Equiv.apply_symm_apply]
      exact ht x
  dsimp [sing,P202Specs.SingularChains.ordinaryFunctor,P202Specs.SingularChains.chainFunctor]
  infer_instance

open CategoryTheory.Limits
lemma forgetBij (n : ℕ) : Function.Bijective (pull (forgetB D) n) := by
  let f := forgetB D
  have a : IsIso (sing.map f.map) := simplexIso _ (fun _ _ h => h) (fun _ => probeLift D)
  have b : IsIso (sing.map f.restrict) := by
    apply simplexIso _ (fun _ _ h => Subtype.ext (congrArg Subtype.val h))
    intro m s
    obtain ⟨t,ht⟩ := probeLift D (n := m) ⟨_,continuous_subtype_val.comp s.continuous⟩
    have mem (x : Δ m) : t x ∈ (KB D).subspace := by
      change (forgetB D).map (t x) ∈ (borel D).subspace
      rw [ht]
      exact (s x).property
    exact ⟨⟨fun x => ⟨t x,mem x⟩,t.continuous.subtype_mk _⟩,fun x => Subtype.ext (ht x)⟩
  have : IsIso (SmashComparison.F.map f) :=
    (cokernel.mapIso _ _ (asIso (sing.map f.restrict)) (asIso (sing.map f.map))
      (inclusion_square sing f)).isIso_hom
  obtain ⟨t⟩ := ProductsCoefficients.extended_exists.{0,u} k
  exact ProductsReducedKunneth.cb k t.toComparison f (SmashComparison.ofIso f k) n

theorem sectionComparison : PowerLiftSpec.sectionComparison.{u} := by
  intro X h n
  obtain ⟨e⟩ := (inferInstance : Nonempty X.E)
  exact ⟨forgetBij X n,quotientIso (borelRet X h).some ⟨_,baseMem X e⟩ n,orbitRet X h⟩

lemma tagMap [UCompactlyGeneratedSpace.{u} D.W] (e : D.E) :
    ∃ j : pt D.W ⟶ KB D, j ≫ forgetB D = fiber D e ∧
    ∀ x, (qp (KB D)).map (j.map x) = incl D e x := by
  have c : Continuous (Y := KT D) (fun x : D.W => (e,x)) :=
    toKT D (f := fun x : D.W => (e,x)) (continuous_const.prodMk continuous_id)
  exact ⟨⟨TopCat.ofHom (X := D.W) (Y := (KB D).space) ⟨_,(kquot D).continuous.comp c⟩,(fiber D e).mapsTo⟩,rfl,fun _ => rfl⟩

def identify (e : D.E) : pt (orbitSpace D e) ⟶ red D :=
  ⟨𝟙 _,by rintro _ rfl; exact (qp (KB D)).mapsTo (baseMem D e)⟩

def unidentify (e : D.E) : red D ⟶ pt (orbitSpace D e) :=
  ⟨𝟙 _,by rintro _ ⟨x,h,rfl⟩; exact same h (baseMem D e)⟩

theorem orbitRestriction : PowerLiftSpec.orbitRestriction.{u} := by
  intro X _ h d hd e
  obtain ⟨j,hj,he⟩ := tagMap X e
  have eq : j ≫ qp (KB X) ≫ unidentify X e = pointed (incl X e) :=
    PairMap.ext _ _ (TopCat.ext he)
  have eq' : pointed (incl X e) ≫ identify X e = j ≫ qp (KB X) :=
    PairMap.ext _ _ (TopCat.ext fun x => (he x).symm)
  obtain ⟨b,c,_⟩ := sectionComparison X h d
  have u : Function.Bijective (pull (unidentify X e) d) :=
    Function.bijective_iff_has_inverse.mpr ⟨pull (identify X e) d,
      retPull (f := identify X e) (g := unidentify X e)
        ⟨ContinuousMap.Homotopy.refl _,fun _ x => x.property⟩ d,
      retPull (f := unidentify X e) (g := identify X e)
        ⟨ContinuousMap.Homotopy.refl _,fun _ x => x.property⟩ d⟩
  have v := c.comp u
  obtain ⟨hi,hr⟩ := restriction X d hd e
  have ji : Function.Injective (pull j d) := by
    intro x y a
    obtain ⟨s,rfl⟩ := b.2 x
    obtain ⟨t,rfl⟩ := b.2 y
    rw [comp,comp,hj] at a
    rw [hi a]
  constructor
  · intro x y a
    apply v.1
    apply ji
    simpa only [Function.comp_apply,comp,eq] using (show
      pull (j ≫ qp (KB X) ≫ unidentify X e) d x =
      pull (j ≫ qp (KB X) ≫ unidentify X e) d y by rw [eq,a])
  · intro a
    rw [hr]
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨w,hw⟩ := c.2 (pull (forgetB X) d z)
      exact ⟨pull (identify X e) d w,by rw [comp,eq',← comp,hw,comp,hj]⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨w,hw⟩ := b.2 ((pull (qp (KB X)) d (pull (unidentify X e) d z)))
      exact ⟨w,by rw [← hj,← comp,hw,comp,comp,Category.assoc,eq]⟩

lemma tagAct (g : D.G) (t : D.E) (x : D.W) :
    tag D (g • t) (g • x) = tag D t x :=
  congrArg (qp (KB D)).map ((covering D).apply_eq_iff_mem_orbit.mpr ⟨g,rfl⟩)

lemma descendOrbit (e : D.E) (Z : BasedSpace.{u}) (L : D.E → D.W → Z)
    (c : Continuous (fun p : KT D => L p.1 p.2))
    (h : ∀ g : D.G, ∀ t x, L (g • t) (g • x) = L t x)
    (b : ∀ t, L t D.W.point = Z.point) :
    ∃ F : BasedMap (orbitSpace D e) Z, ∀ t x, F (tag D t x) = L t x := by
  let M : (KB D).space → Z := Quotient.lift (s := MulAction.orbitRel D.G (Total D))
    (fun p => L p.1 p.2) (by rintro _ p ⟨g,rfl⟩; exact h g _ _)
  have a (x : (KB D).space) (hx : x ∈ (KB D).subspace) : M x = Z.point := by
    obtain ⟨⟨t,w⟩,hw,rfl⟩ := hx
    change w = D.W.point at hw
    subst w
    exact b t
  let N : (red D).space → Z := Quotient.lift (s := collapseSetoid (KB D)) M (by
    intro x y hxy
    rcases hxy with rfl|⟨u,v⟩
    · rfl
    · exact (a x u).trans (a y v).symm)
  exact ⟨⟨⟨N,(qq _).continuous_iff.mpr (show Continuous M from
    (kquot D).continuous_iff.mpr c)⟩,b e⟩,fun _ _ => rfl⟩

theorem orbitNatural : PowerLiftSpec.orbitNatural.{u} := by
  intro X Y _ _ φ l f hl hf e
  let L (t : X.E) (x : X.W) := tag Y (l t) (f x)
  have c : Continuous (fun p : KT X => L p.1 p.2) := by
    have a := kforget X
    have b : Continuous (fun p : KT X => (l p.1,f p.2)) :=
      (l.continuous.comp (continuous_fst.comp a)).prodMk
        (f.hom.continuous.comp (continuous_snd.comp a))
    exact (qq (KB Y)).continuous.comp ((kquot Y).continuous.comp
      (toKT Y (f := fun p : KT X => (l p.1,f p.2)) b))
  obtain ⟨F,hF⟩ := descendOrbit X e (orbitSpace Y (l e)) L c
    (by intro g t x; unfold L; rw [hl,hf,tagAct])
    (by intro t; unfold L; rw [f.point_eq,tagBase Y _ (l e)])
  refine ⟨F,hF,?_⟩
  intro d b
  have he : pointed (incl X e) ≫ pointed F = pointed f ≫ pointed (incl Y (l e)) :=
    PairMap.ext _ _ (TopCat.ext (hF e))
  rw [comp,comp,he]

open SmashComparison (sm km pm ph isoPair)
open Top03.Products.Expected (productPairMap fstPairMap sndPairMap)
variable {X Y U V : BasedSpace.{u}}

lemma uniqueProduct (rx : Nonempty (Retraction X)) (ry : Nonempty (Retraction Y))
    (p q : ℕ) (a : H (pt X) p) (b : H (pt Y) q) :
    ∃! z, ProductClass X Y p q a b z := by
  obtain ⟨x⟩ := rx
  obtain ⟨y⟩ := ry
  let R : SmashComparison.Ret X := ⟨x.r,x.fix⟩
  let S : SmashComparison.Ret Y := ⟨y.r,y.fix⟩
  obtain ⟨t⟩ := ProductsCoefficients.extended_exists.{0,u} k
  have bd := ProductsReducedKunneth.cb k t.toComparison (downProd X Y)
    (isoPair (downProd X Y) (pm R.lift S.lift) (ph R.big S.big) (ph R.small S.small) k) (p+q)
  have bc := ProductsReducedKunneth.cb k t.toComparison (collapse X Y)
    (SmashComparison.smashIso R S k) (p+q)
  obtain ⟨w,hw⟩ := bd.2 (exterior (pt X) (pt Y) p q a b)
  obtain ⟨z,hz⟩ := bc.2 (pull (forgetK X Y) (p+q) w)
  refine ⟨z,⟨w,hz,hw⟩,?_⟩
  rintro z' ⟨w',hz',hw'⟩
  have ew : w' = w := bd.1 (hw'.trans hw.symm)
  subst w'
  exact bc.1 (hz'.trans hz.symm)

open scoped TensorProduct
lemma productPull (f : BasedMap X U) (g : BasedMap Y V)
    (p q : ℕ) (a : H (pt U) p) (b : H (pt V) q) {z}
    (hz : ProductClass U V p q a b z) :
    ProductClass X Y p q (pull (pointed f) p a) (pull (pointed g) q b)
      (pull (pointed (sm f g)) (p+q) z) := by
  obtain ⟨w,hw,he⟩ := hz
  refine ⟨pull (fatMap f g) (p+q) w,?_,?_⟩
  · have h : collapse X Y ≫ pointed (sm f g) = km f g ≫ collapse U V := rfl
    rw [comp,h,← comp,hw,comp,comp]; rfl
  · let i := productPairMap (collarMap (pointed f)) (collarMap (pointed g))
    have h : downProd X Y ≫ fatMap f g = i.unionMap ≫ downProd U V := rfl
    rw [comp,h,← comp]
    erw [he]
    let μ := P202.RelativeCupProduct.cupProductOfComparison k P202.RelativeCupProduct.comparison
    refine (μ.naturality _ _ (wedgeOpen (pt X) (pt Y)) (wedgeOpen (pt U) (pt V)) i p q
      (pull (fstPairMap _ _ ≫ retractCollar (pt U)) p a)
      (pull (sndPairMap _ _ ≫ retractCollar (pt V)) q b)).trans ?_
    unfold exterior
    rw [comp,comp,comp,comp]
    rfl

def atParam (D : Data.{u}) [UCompactlyGeneratedSpace.{u} D.W] (e t : D.E) :
    BasedMap D.W (orbitSpace D e) :=
  ⟨(incl D t).hom,tagBase D t e⟩

lemma tagContinuous {T : Type*} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (l : T → D.E) (x : T → D.W) (hl : Continuous l) (hx : Continuous x) :
    Continuous (fun t => tag D (l t) (x t)) :=
  (qq (KB D)).continuous.comp ((kquot D).continuous.comp
    (toKT D (f := fun t => (l t,x t)) (hl.prodMk hx)))

lemma jointSmash (A B : Data.{u}) [UCompactlyGeneratedSpace.{u} A.W]
    [UCompactlyGeneratedSpace.{u} B.W] (a : A.E) (b : B.E)
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (l : C(K,A.E)) (m : C(K,B.E)) :
    Continuous (fun z : K × smash A.W B.W =>
      sm (atParam A a (l z.1)) (atParam B b (m z.1)) z.2) := by
  refine (quot A.W B.W).continuous_lift_prod_right (Y := K) ?_
  let T := kp A.W B.W
  let : UCompactlyGeneratedSpace.{u} (T × K) := compactlyGenerated_prod_compact K
  have cg : UCompactlyGeneratedSpace.{u} (K × T) := by
    apply uCompactlyGeneratedSpace_of_continuous_maps
    intro Z _ f hf
    have c : Continuous (fun x : T × K => f (x.2,x.1)) := by
      apply continuous_from_uCompactlyGeneratedSpace.{u}
      intro L g
      exact hf L ⟨_,continuous_swap.comp g.continuous⟩
    exact c.comp continuous_swap
  have c := (forgetK A.W B.W).map.hom.continuous.comp (continuous_snd (X := K))
  have ca := tagContinuous A (fun z : K × T => l z.1) (fun z => z.2.1)
    (l.continuous.comp continuous_fst) (continuous_fst.comp c)
  have cb := tagContinuous B (fun z : K × T => m z.1) (fun z => z.2.2)
    (m.continuous.comp continuous_fst) (continuous_snd.comp c)
  exact (quot (orbitSpace A a) (orbitSpace B b)).continuous.comp
    (SmashComparison.toK (X := orbitSpace A a) (Y := orbitSpace B b)
      (f := fun z : K × T => (tag A (l z.1) z.2.1,tag B (m z.1) z.2.2)) (ca.prodMk cb))

theorem sharedProduct : PowerLiftSpec.sharedProduct.{u} := by
  intro Z A B _ _ _ ha hb φ ψ l m f hl hm hf e
  let i := incl A (l e)
  let j := incl B (m e)
  let L (t : Z.E) (w : Z.W) :=
    sm (atParam A (l e) (l t)) (atParam B (m e) (m t)) (f w)
  have formula (t : Z.E) (w : Z.W) (x : A.W) (y : B.W)
      (h : f w = smashPoint A.W B.W x y) :
      L t w = smashPoint (orbitSpace A (l e)) (orbitSpace B (m e))
        (tag A (l t) x) (tag B (m t) y) := by
    unfold L
    rw [h]
    rfl
  have c : Continuous (fun z : KT Z => L z.1 z.2) := by
    apply continuous_from_uCompactlyGeneratedSpace.{u}
    intro K g
    have h := (kforget Z).comp g.continuous
    let t : C(K,Z.E) := ⟨_,continuous_fst.comp h⟩
    have result := (jointSmash A B (l e) (m e) K (l.comp t) (m.comp t)).comp
      (continuous_id.prodMk (f.hom.continuous.comp (continuous_snd.comp h)))
    exact result
  have inv (g : Z.G) (t : Z.E) (w : Z.W) : L (g • t) (g • w) = L t w := by
    obtain ⟨⟨x,y⟩,h⟩ := (quot A.W B.W).surjective (f w)
    have a : f w = smashPoint A.W B.W x y := h.symm
    rw [formula _ _ _ _ (hf g w x y a),formula _ _ _ _ a,hl,hm,tagAct,tagAct]
  obtain ⟨F,hF⟩ := descendOrbit Z e (smash (orbitSpace A (l e)) (orbitSpace B (m e))) L
    c inv (by intro t; unfold L; rw [f.point_eq]; exact BasedMap.point_eq _)
  refine ⟨F,fun t w x y h => (hF t w).trans (formula t w x y h),?_⟩
  intro p q a b
  obtain ⟨z,hz,uz⟩ := uniqueProduct (orbitRet A ha (l e)) (orbitRet B hb (m e)) p q a b
  have sqr : pointed (incl Z e) ≫ pointed F = pointed f ≫ pointed (sm i j) :=
    PairMap.ext _ _ (TopCat.ext (hF e))
  have h := productPull i j p q a b hz
  obtain ⟨ra,_⟩ := ha
  obtain ⟨rb,_⟩ := hb
  have un := uniqueProduct ⟨ra⟩ ⟨rb⟩ p q (pull (pointed i) p a) (pull (pointed j) q b)
  exact ⟨z,⟨hz,⟨_,⟨h,by rw [comp,comp,sqr]⟩,fun _ hv => un.unique hv.1 h⟩⟩,
    fun _ hv => uz _ hv.1⟩

def smashLift (X Y : BasedSpace.{u}) {T : Type*} (f : X → Y → T) (b : T)
    (h : ∀ x y, x = X.point ∨ y = Y.point → f x y = b) : smash X Y → T :=
  Quot.lift (fun p : X × Y => f p.1 p.2) (fun _ _ e => (h _ _ e.1).trans (h _ _ e.2).symm)

lemma wedgeEq (X Y : BasedSpace.{u}) (x : X) (y : Y) (h : x = X.point ∨ y = Y.point) :
    smashPoint X Y x y = (smash X Y).point := (collapse X Y).mapsTo (x := (x,y)) h

lemma contPoint {T : Type*} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (X Y : BasedSpace.{u}) {f : T → X} {g : T → Y} (a : Continuous f) (b : Continuous g) :
    Continuous (fun t => smashPoint X Y (f t) (g t)) :=
  (quot X Y).continuous.comp (SmashComparison.toK (X := X) (Y := Y)
    (f := fun t => (f t,g t)) (a.prodMk b))

lemma cgProbe (K : CompHaus.{u}) : UCompactlyGeneratedSpace.{u} K := by
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Y _ f h
  exact h K (ContinuousMap.id _)

lemma compactLocal (T : Type u) [TopologicalSpace T] [CompactSpace T] [T2Space T] :
    LocallyCompactSpace T := inferInstance

lemma probeSecond {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {Z : Type u} [TopologicalSpace Z] (X Y : BasedSpace.{u}) (f : T → smash X Y → Z)
    (h : ∀ (K : CompHaus.{u}) (a : C(K,T)) (b : C(K,kp X Y)),
      Continuous (fun t => f (a t) (q X Y (b t)))) (a : C(T,smash X Y)) :
    Continuous (fun t => f t (a t)) := by
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro K g
  have c : Continuous (fun z : K × smash X Y => f (g z.1) z.2) := by
    let : LocallyCompactSpace K := compactLocal K
    refine (quot X Y).continuous_lift_prod_right (Y := K) ?_
    let : UCompactlyGeneratedSpace.{u} (kp X Y × K) := compactlyGenerated_prod_compact K
    have d : Continuous (fun z : kp X Y × K => f (g z.2) (q X Y z.1)) := by
      apply continuous_from_uCompactlyGeneratedSpace.{u}
      intro L l
      exact h L ⟨_,g.continuous.comp (continuous_snd.comp l.continuous)⟩
        ⟨_,continuous_fst.comp l.continuous⟩
    exact d.comp continuous_swap
  exact c.comp (continuous_id.prodMk (a.continuous.comp g.continuous))

lemma rowMap (X Y : BasedSpace.{u}) :
    ∃ L : smash X Y → smash X Y → smash (sq X) (sq Y),
      (∀ x y a b, L (smashPoint X Y x y) (smashPoint X Y a b) =
        smashPoint _ _ (smashPoint X X x a) (smashPoint Y Y y b)) ∧
      ∀ r s, r = (smash X Y).point ∨ s = (smash X Y).point →
        L r s = (smash (sq X) (sq Y)).point := by
  let b := (smash (sq X) (sq Y)).point
  let G (x : X) (y : Y) (a : X) (c : Y) :=
    smashPoint (sq X) (sq Y) (smashPoint X X x a) (smashPoint Y Y y c)
  have h (x : X) (y : Y) (a : X) (c : Y)
      (e : (x = X.point ∨ y = Y.point) ∨ (a = X.point ∨ c = Y.point)) :
      G x y a c = b := by
    apply wedgeEq
    rcases e with (e|e)|(e|e)
    · exact Or.inl (wedgeEq _ _ _ _ (Or.inl e))
    · exact Or.inr (wedgeEq _ _ _ _ (Or.inl e))
    · exact Or.inl (wedgeEq _ _ _ _ (Or.inr e))
    · exact Or.inr (wedgeEq _ _ _ _ (Or.inr e))
  let H (x : X) (y : Y) := smashLift X Y (G x y) b (fun a c e => h x y a c (.inr e))
  have hH (x : X) (y : Y) (e : x = X.point ∨ y = Y.point) : H x y = fun _ => b := by
    funext z
    obtain ⟨p,rfl⟩ := (quot X Y).surjective z
    exact h x y p.1 p.2 (.inl e)
  refine ⟨smashLift X Y H (fun _ => b) hH,fun _ _ _ _ => rfl,?_⟩
  rintro r s (rfl|rfl)
  · exact congrFun (hH X.point Y.point (.inl rfl)) s
  · obtain ⟨p,rfl⟩ := (quot X Y).surjective r
    exact h p.1 p.2 X.point Y.point (.inr (.inl rfl))

theorem rearrangement : PowerLiftSpec.rearrangement.{u} := by
  constructor
  · intro A
    let f := smashLift A A (fun x y => smashPoint A A y x) (sq A).point
      (fun _ _ h => wedgeEq _ _ _ _ h.symm)
    have c : Continuous f := by
      apply (quot A A).continuous_iff.mpr
      have h := (forgetK A A).map.hom.continuous
      exact contPoint A A (continuous_snd.comp h) (continuous_fst.comp h)
    exact ⟨⟨⟨f,c⟩,rfl⟩,fun _ _ => rfl⟩
  intro A B
  obtain ⟨L,hl,hb⟩ := rowMap A B
  let R := smash A B
  let F := smashLift R R L (smash (sq A) (sq B)).point hb
  have c : Continuous F := by
    apply (quot R R).continuous_iff.mpr
    have a := (forgetK R R).map.hom.continuous
    refine probeSecond A B (fun z : kp R R => L z.1) ?_ ⟨_,continuous_snd.comp a⟩
    intro K u v
    let : UCompactlyGeneratedSpace.{u} K := cgProbe K
    refine probeSecond A B (fun t : K => fun w => L w (q A B (v t))) ?_
      ⟨_,continuous_fst.comp (a.comp u.continuous)⟩
    intro J l m
    let : UCompactlyGeneratedSpace.{u} J := cgProbe J
    have d := (forgetK A B).map.hom.continuous.comp m.continuous
    have e := (forgetK A B).map.hom.continuous.comp (v.continuous.comp l.continuous)
    have hh := contPoint (sq A) (sq B)
      (contPoint A A (continuous_fst.comp d) (continuous_fst.comp e))
      (contPoint B B (continuous_snd.comp d) (continuous_snd.comp e))
    exact hh.congr (fun t => (hl (m t).1 (m t).2 (v (l t)).1 (v (l t)).2).symm)
  let f : BasedMap (sq R) (smash (sq A) (sq B)) := ⟨⟨F,c⟩,hb _ _ (.inl rfl)⟩
  refine ⟨f,hl,?_⟩
  intro s u v hs hu hv w x y h
  have a : f (s w) = sm u v (f w) := by
    obtain ⟨⟨p,r⟩,rfl⟩ := (quot R R).surjective w
    obtain ⟨z,rfl⟩ := (quot A B).surjective p
    obtain ⟨t,rfl⟩ := (quot A B).surjective r
    change f (s (smashPoint R R (q A B z) (q A B t))) = sm u v (L (q A B z) (q A B t))
    rw [hs]
    change L (smashPoint A B t.1 t.2) (smashPoint A B z.1 z.2) =
      sm u v (L (smashPoint A B z.1 z.2) (smashPoint A B t.1 t.2))
    rw [hl,hl]
    exact congrArg₂ (smashPoint (sq A) (sq B)) (hu _ _).symm (hv _ _).symm
  rw [a,h]
  rfl
end IndexGeometry.TOP05.PowerLift
