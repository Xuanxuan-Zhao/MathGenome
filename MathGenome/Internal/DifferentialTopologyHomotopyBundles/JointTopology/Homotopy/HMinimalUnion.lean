import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMinimalUnion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMinimalStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HConnectedHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_9
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
namespace JointTopology.Homotopy.HMinimalUnion
open P202.Cellular HTrunc.Spec HPi.Spec PL PL.Integration HUniversalPrimitive.Spec
open HUniversalPrimitive HReplacements.Spec HHirschDisk HHirschLayer Twist
open HFreeAlgebra HMinimalStage
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- Index n records the stage through degree n+1. -/
structure Sequence (B : CDGA.{u}) where
  A : ℕ → CDGA.{u}
  M : ∀ n, Minimal (A n)
  l : ∀ n, CDGA.Hom (A n) (A (n+1))
  f : ∀ n, CDGA.Hom (A n) B
  compat : ∀ n x, (f (n+1)).toAlgHom ((l n).toAlgHom x) = (f n).toAlgHom x
  bound : ∀ n i, n+1 < i → Subsingleton ((M n).V i)
  e : ∀ n i, i ≤ n+1 → (M n).V i ≃ₗ[ℚ] (M (n+1)).V i
  letter : ∀ n i h x, (l n).toAlgHom ((M n).e (generator _ i x)) =
    (M (n+1)).e (generator _ i (e n i h x))

namespace Sequence
variable {B : CDGA.{u}} (s : Sequence B)
/-- Use a generator space the first time it occurs. -/
abbrev U (i : ℕ) := (s.M (i-1)).V i
abbrev R := plain s.U

def eqv (i n : ℕ) (h : i ≤ n+1) : s.U i ≃ₗ[ℚ] (s.M n).V i :=
  Nat.leRec (motive := fun k _ => s.U i ≃ₗ[ℚ] (s.M k).V i)
    (LinearEquiv.refl _ _) (fun ⦃k⦄ hk E => E.trans (s.e k i (by omega)))
    (show i-1 ≤ n by omega)

def up (n i : ℕ) : (s.M n).V i →ₗ[ℚ] s.U i :=
  if h : i ≤ n+1 then (s.eqv i n h).symm.toLinearMap else 0

def down (n i : ℕ) : s.U i →ₗ[ℚ] (s.M n).V i :=
  if h : i ≤ n+1 then (s.eqv i n h).toLinearMap else 0

lemma embed (n : ℕ) :
    ∃ t : s.A n →ₐ[ℚ] s.R, Function.Injective t ∧
      (∀ i a, a ∈ (s.A n).grade i → t a ∈ s.R.grade i) ∧
      ∀ i x, t ((s.M n).e (generator _ i x)) = generator s.U i (s.up n i x) := by
  let M := s.M n
  let p i := (generator s.U i).comp (s.up n i)
  let q i := (generator M.V i).comp (s.down n i)
  obtain ⟨F,hF,_⟩ := universal M.V s.R p (fun i j x y => swap s.U i j _ _)
  obtain ⟨G,hG,_⟩ := universal s.U (Lambda M.V) q (fun i j x y => swap M.V i j _ _)
  have gf : G.comp F = AlgHom.id ℚ (Lambda M.V) := by
    apply gen_ext
    intro i x
    rw [AlgHom.comp_apply,hF]
    change G (generator s.U i (s.up n i x)) = generator M.V i x
    rw [hG]
    change generator M.V i (s.down n i (s.up n i x)) = _
    congr 1
    by_cases h : i ≤ n+1
    · simp [down,up,h]
    · exact (s.bound n i (by omega)).elim _ _
  have inj : Function.Injective F := Function.LeftInverse.injective
    (g := G) (fun x => DFunLike.congr_fun gf x)
  refine ⟨F.comp M.e.symm.toAlgHom,inj.comp M.e.symm.injective,?_,?_⟩
  · intro i a ha
    exact gradedMap (A := s.R) F (fun j x => by rw [hF]; exact gen_mem s.U _ _) i
      (M.e.symm a) ((M.graded _ _).mp (by simpa using ha))
  · intro i x
    change F (M.e.symm (M.e _)) = _
    rw [AlgEquiv.symm_apply_apply,hF]; rfl

def t (n : ℕ) := (s.embed n).choose
lemma inj (n) : Function.Injective (s.t n) := (s.embed n).choose_spec.1
lemma gr (n i a) (h : a ∈ (s.A n).grade i) : s.t n a ∈ s.R.grade i :=
  (s.embed n).choose_spec.2.1 i a h
lemma gen (n i x) : s.t n ((s.M n).e (generator _ i x)) = generator s.U i (s.up n i x) :=
  (s.embed n).choose_spec.2.2 i x

lemma triangle (n x) : s.t (n+1) ((s.l n).toAlgHom x) = s.t n x := by
  have E : ((s.t (n+1)).comp (s.l n).toAlgHom).comp (s.M n).e.toAlgHom =
      (s.t n).comp (s.M n).e.toAlgHom := by
    apply gen_ext
    intro i a
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
    by_cases h : i ≤ n+1
    · rw [s.letter n i h,s.gen,s.gen]
      have h' : i ≤ n+1+1 := by omega
      have he : s.eqv i (n+1) h' = (s.eqv i n h).trans (s.e n i h) := by
        unfold eqv
        rw [Nat.leRec_succ _ _ (show i-1 ≤ n by omega)]
      simp [up,h,h',he]
    · have := s.bound n i (by omega)
      rw [Subsingleton.elim a 0]
      simp
  obtain ⟨a,rfl⟩ := (s.M n).e.surjective x
  exact DFunLike.congr_fun E a

lemma cover (n i : ℕ) (hi : i ≤ n+1) (a : s.R) (ha : a ∈ s.R.grade i) :
    ∃ x ∈ (s.A n).grade i, s.t n x = a := by
  change a ∈ lambdaGrade s.U i at ha
  induction ha using Submodule.span_induction with
  | zero => exact ⟨0,zero_mem _,map_zero _⟩
  | add _ _ _ _ h k =>
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨y,hy,rfl⟩ := k
    exact ⟨x+y,add_mem hx hy,map_add _ _ _⟩
  | smul c _ _ h =>
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨c • x,Submodule.smul_mem _ _ hx,map_smul _ _ _⟩
  | mem z h =>
    change Monomial s.U i z at h
    induction h with
    | unit => exact ⟨1,SetLike.one_mem_graded _,map_one _⟩
    | cons j x _ ih =>
      obtain ⟨y,hy,rfl⟩ := ih (by omega)
      have hj : j ≤ n+1 := by omega
      refine ⟨_,SetLike.mul_mem_graded (((s.M n).graded j _).mpr
        (gen_mem _ j (s.eqv j n hj x))) hy,?_⟩
      rw [map_mul,s.gen]
      simp [up,hj]

open Filter
lemma large (a : s.R) : ∀ᶠ n in atTop, ∃ x, s.t n x = a := by
  induction a using DirectSum.Decomposition.inductionOn s.R.grade with
  | zero => exact Eventually.of_forall fun n => ⟨0,map_zero _⟩
  | add _ _ h k =>
    filter_upwards [h,k] with n hn kn
    obtain ⟨x,rfl⟩ := hn
    obtain ⟨y,rfl⟩ := kn
    exact ⟨x+y,map_add _ _ _⟩
  | @homogeneous i a =>
    filter_upwards [eventually_ge_atTop i] with n hn
    obtain ⟨x,_,hx⟩ := s.cover n i (by omega) _ a.property
    exact ⟨x,hx⟩

/-- Equality at one stage persists at every later stage, so compatible linear maps descend. -/
lemma glue {W : Type u} [AddCommGroup W] [Module ℚ W]
    (g : ∀ n, s.A n →ₗ[ℚ] W)
    (hg : ∀ n x, g (n+1) ((s.l n).toAlgHom x) = g n x) :
    ∃ G : s.R →ₗ[ℚ] W, ∀ n x, G (s.t n x) = g n x := by
  have stable (n x) : ∀ᶠ m in atTop, ∃ y, s.t m y = s.t n x ∧ g m y = g n x := by
    filter_upwards [eventually_ge_atTop n] with m h
    induction h with
    | refl => exact ⟨x,rfl,rfl⟩
    | @step m _ ih =>
      obtain ⟨y,hy,ey⟩ := ih
      exact ⟨_,(s.triangle m y).trans hy,(hg m y).trans ey⟩
  have ex (a : s.R) : ∃ b, ∀ᶠ n in atTop, ∃ x, s.t n x = a ∧ g n x = b := by
    obtain ⟨n,x,rfl⟩ := (s.large a).exists
    exact ⟨_,stable n x⟩
  choose G hG using ex
  have eq (n x) : G (s.t n x) = g n x := by
    obtain ⟨m,⟨y,hy,ey⟩,z,hz,ez⟩ := ((hG _).and (stable n x)).exists
    exact ey.symm.trans ((congrArg (g m) (s.inj m (hy.trans hz.symm))).trans ez)
  refine ⟨{ toFun := G, map_add' := ?_, map_smul' := ?_ },eq⟩
  · intro a b
    obtain ⟨n,⟨x,rfl⟩,y,rfl⟩ := ((s.large a).and (s.large b)).exists
    rw [← map_add,eq,eq,eq,map_add]
  · intro c a
    obtain ⟨n,x,rfl⟩ := (s.large a).exists
    rw [← map_smul,eq,eq,map_smul]; rfl

lemma differential : ∃ d : s.R →ₗ[ℚ] s.R, ∀ n x, d (s.t n x) = s.t n ((s.A n).d x) := by
  apply s.glue (fun n => (s.t n).toLinearMap.comp (s.A n).d)
  intro n x
  change s.t (n+1) ((s.A (n+1)).d ((s.l n).toAlgHom x)) = _
  rw [← (s.l n).chain,s.triangle]; rfl

def D := s.differential.choose

lemma Dt (n x) : s.D (s.t n x) = s.t n ((s.A n).d x) := s.differential.choose_spec n x

lemma sign (n x) : parity s.R.grade (s.t n x) = s.t n (parity (s.A n).grade x) := by
  induction x using DirectSum.Decomposition.inductionOn (s.A n).grade with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | @homogeneous i x =>
    rw [s.R.parity_mem (s.gr n i _ x.property),(s.A n).parity_mem x.property,map_smul]

def total : CDGA.{u} :=
  { s.R with
    d := s.D
    degree := by
      intro i a ha
      obtain ⟨x,hx,rfl⟩ := s.cover i i (by omega) a ha
      rw [s.Dt]
      exact s.gr _ _ _ ((s.A i).degree hx)
    square := by
      intro a
      obtain ⟨n,x,rfl⟩ := (s.large a).exists
      rw [s.Dt,s.Dt,(s.A n).square,map_zero]
    leibniz := by
      intro a b
      obtain ⟨n,⟨x,rfl⟩,y,rfl⟩ := ((s.large a).and (s.large b)).exists
      rw [← map_mul,s.Dt,s.Dt,s.Dt,(s.A n).leibniz,s.sign,map_add,map_mul,map_mul] }

def inc (n) : CDGA.Hom (s.A n) s.total where
  toAlgHom := s.t n
  graded := s.gr n _ _
  chain x := (s.Dt n x).symm

lemma prod_mem (n i x) (h : x ∈ products (s.A n) i) : s.t n x ∈ products s.total i := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem z h =>
    obtain ⟨j,k,hj,hk,e,a,ha,b,hb,rfl⟩ := h
    rw [map_mul]
    exact Submodule.subset_span ⟨j,k,hj,hk,e,_,s.gr n j _ ha,_,s.gr n k _ hb,rfl⟩

def minimal : Minimal s.total where
  V := s.U
  low i := (s.M (i-1)).low i
  e := AlgEquiv.refl
  graded _ _ := Iff.rfl
  decomposable := by
    intro i x
    have hi : i ≤ i+1 := by omega
    have h := s.prod_mem i (i+1) _ ((s.M i).decomposable i (s.eqv i i hi x))
    rw [← s.Dt,s.gen] at h
    simp only [up,dite_eq_left hi,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at h
    exact h

lemma evaluation : ∃ F : CDGA.Hom s.total B, ∀ n x, F.toAlgHom (s.t n x) = (s.f n).toAlgHom x := by
  obtain ⟨G,hG⟩ := s.glue (fun n => (s.f n).toAlgHom.toLinearMap) s.compat
  change ∀ n x, G (s.t n x) = (s.f n).toAlgHom x at hG
  have one : G 1 = 1 := by rw [← map_one (s.t 0),hG,map_one]
  have mul (a b : s.R) : G (a*b) = G a * G b := by
    obtain ⟨n,⟨x,rfl⟩,y,rfl⟩ := ((s.large a).and (s.large b)).exists
    rw [← map_mul,hG,hG,hG,map_mul]
  let F : s.R →ₐ[ℚ] B := AlgHom.ofLinearMap G one mul
  refine ⟨{ toAlgHom := F, graded := ?_, chain := ?_ },hG⟩
  · intro i a ha
    obtain ⟨x,hx,rfl⟩ := s.cover i i (by omega) a ha
    change G (s.t i x) ∈ B.grade i
    rw [hG]
    exact (s.f i).graded hx
  · intro a
    obtain ⟨n,x,rfl⟩ := (s.large a).exists
    change G (s.D (s.t n x)) = B.d (G (s.t n x))
    rw [s.Dt,hG,hG,(s.f n).chain]

end Sequence

variable {A B C : CDGA.{u}}

/-- Injectivity and surjectivity on homogeneous cycles modulo total boundaries. -/
def CohomologyIsoAt (f : CDGA.Hom A B) (i : ℕ) : Prop :=
  (∀ x ∈ A.grade i, A.d x = 0 → ∀ y, f.toAlgHom x = B.d y → ∃ a, x = A.d a) ∧
  (∀ y ∈ B.grade i, B.d y = 0 → ∃ x, A.d x = 0 ∧ ∃ b, y - f.toAlgHom x = B.d b)

lemma projZero (A : CDGA.{u}) (a : A) : pr A 0 (A.d a) = 0 := by
  induction a using DirectSum.Decomposition.inductionOn A.grade with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k,add_zero]
  | @homogeneous i a =>
    simp only [pr,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_ne _
      (A.degree a.property) (Nat.succ_ne_zero i)]

lemma gradedQuasi (f : CDGA.Hom A B) (h : ∀ i, CohomologyIsoAt f i) : f.IsQuasiIso := by
  classical
  rw [quasi_iff]
  simp only [IsoH,Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,sub_eq_zero,
    AlgHom.toLinearMap_apply]
  constructor
  · intro x hx y hy
    have part (i) : pr A i x ∈ LinearMap.range A.d := by
      have hd : A.d (pr A i x) = 0 := (graded_d A i x).trans (by rw [hx,map_zero])
      have hp : ∃ b, f.toAlgHom (pr A i x) = B.d b := by
        rw [← pr_map,hy]
        cases i with
        | zero => exact ⟨0,by rw [projZero,map_zero]⟩
        | succ j => exact ⟨_,(graded_d B j y).symm⟩
      obtain ⟨b,hb⟩ := hp
      obtain ⟨a,ha⟩ := (h i).1 _ (DirectSum.decompose A.grade x i).property hd b hb
      exact ⟨a,ha.symm⟩
    have mem : x ∈ LinearMap.range A.d := by
      simpa only [DirectSum.sum_support_decompose] using
        (Submodule.sum_mem (LinearMap.range A.d)
          (f := fun i => (DirectSum.decompose A.grade x i : A))
          (t := (DirectSum.decompose A.grade x).support) (fun i _ => part i))
    obtain ⟨a,ha⟩ := mem
    exact ⟨a,ha.symm⟩
  · intro y hy
    refine cycle_induction B (fun z => ∃ x, A.d x = 0 ∧ ∃ b, z - f.toAlgHom x = B.d b)
      ⟨0,map_zero _,0,by simp⟩ ?_ (fun i z => (h i).2 _ z.property) y hy
    rintro a b ⟨x,hx,c,hc⟩ ⟨y,hy,d,hd⟩
    exact ⟨x+y,by rw [map_add,hx,hy,add_zero],c+d,by rw [map_add,map_add,← hc,← hd]; abel⟩

lemma CohomologyIsoAt.pre {f : CDGA.Hom A B} {g : CDGA.Hom B C}
    (hf : f.IsQuasiIso) {i} (hg : CohomologyIsoAt g i) : CohomologyIsoAt (compose g f) i := by
  rw [quasi_iff] at hf
  simp only [IsoH,Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,sub_eq_zero,
    AlgHom.toLinearMap_apply] at hf
  constructor
  · intro x hx dx y hy
    obtain ⟨b,hb⟩ := hg.1 _ (f.graded hx) (by rw [← f.chain,dx,map_zero]) y hy
    exact hf.1 x dx b hb
  · intro z hz dz
    obtain ⟨y,dy,c,hc⟩ := hg.2 z hz dz
    obtain ⟨x,dx,b,hb⟩ := hf.2 y dy
    refine ⟨x,dx,c + g.toAlgHom b,?_⟩
    change z - g.toAlgHom (f.toAlgHom x) = _
    rw [map_add,← g.chain,← hb,map_sub,← hc]; abel

/-- Test degree i at the (i+2)-nd truncation. Injectivity uses the algebra
embedding of that stage, while surjectivity needs only its map to B. -/
lemma Sequence.model (s : Sequence B) (h : ∀ i, CohomologyIsoAt (s.f (i+1)) i) :
    ∃ L : PL.Model.{u,u} B, ∀ i, Nonempty (L.minimal.V i ≃ₗ[ℚ] s.U i) := by
  obtain ⟨F,hF⟩ := s.evaluation
  refine ⟨⟨s.total,s.minimal,F,gradedQuasi F ?_⟩,fun _ => ⟨LinearEquiv.refl _ _⟩⟩
  intro i
  constructor
  · intro x hx dx y hy
    obtain ⟨a,ha,rfl⟩ := s.cover (i+1) i (by omega) x hx
    have da : (s.A (i+1)).d a = 0 := s.inj _ (by rw [← s.Dt,map_zero]; exact dx)
    rw [hF] at hy
    obtain ⟨b,rfl⟩ := (h i).1 a ha da y hy
    exact ⟨_,(s.inc _).chain b⟩
  · intro y hy dy
    obtain ⟨a,da,b,hb⟩ := (h i).2 y hy dy
    refine ⟨s.t _ a,?_,b,by rw [hF,hb]⟩
    change s.D _ = 0
    rw [s.Dt,da,map_zero]

open CategoryTheory HomologicalComplex P202Specs.SingularChains P202Specs.CupProduct
open P202Specs.UniversalCoefficients
set_option synthInstance.maxHeartbeats 150000
set_option backward.defeqAttrib.useBackward true

lemma duality {X Y : TopCat.{u}} (f : X ⟶ Y) (i : ℕ)
    (h : IsIso (homologyMap (chainMap ℚ ℚ f) i)) :
    Function.Bijective (hPullback ℚ f i) := by
  let F := (ordinaryFunctor ℚ ℚ).map f
  have he : IsIso (homologyMap F (i : ℤ)) := by
    apply (quasiIsoAt_iff_isIso_homologyMap F _).mp
    apply (quasiIsoAt_extendMap_iff (chainMap ℚ ℚ f) (degreeEmbedding 0)
      (j := i) (j' := (i : ℤ)) (by simp [degreeEmbedding])).mpr
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr h
  let e := (asIso (homologyMap F (i : ℤ))).toLinearEquiv
  have eq : evaluation ℚ ℚ (ordinaryComplex ℚ ℚ X) (i : ℤ) ∘ hPullback ℚ f i =
      e.dualMap ∘ evaluation ℚ ℚ (ordinaryComplex ℚ ℚ Y) (i : ℤ) := by
    funext a
    apply LinearMap.ext
    intro z
    exact P202.UniversalCoefficientsCohomology.evaluation_natural ℚ ℚ ℚ F
      LinearMap.id (i : ℤ) a z
  apply ((P202.UniversalCoefficients.evaluation_bijective ℚ (ordinaryComplex ℚ ℚ X) (i : ℤ)).of_comp_iff' (hPullback ℚ f i)).mp
  rw [eq]
  exact e.dualMap.bijective.comp (P202.UniversalCoefficients.evaluation_bijective ℚ _ _)

open HHirschDisk.Bridge
variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

lemma pullGood (f : C(X,Y)) (i : ℕ)
    (h : IsIso (homologyMap (chainMap ℚ ℚ (TopCat.ofHom f)) i)) :
    CohomologyIsoAt (pull P f) i := by
  obtain ⟨J,hJ⟩ := (DeRham.comparisonTheorem P).1
  obtain ⟨G,_,_,hc,hn,_,_,_,_,ha⟩ := (DeRham.comparisonTheorem P).2 J hJ
  let d : IntegrationData P := ⟨G,hc,hn,fun T => (ha T (Layers.absSub T)).1,
    fun T => (ha T (Layers.absSub T)).2⟩
  have bij := duality (TopCat.ofHom f) i h
  constructor
  · intro a ha da b hb
    obtain ⟨x,hx⟩ := realize d (X := Y) (n := i) ⟨a,ha⟩ (Subtype.ext da)
    have zero : hPullback ℚ (TopCat.ofHom f) i x = 0 := by
      apply inj d X i
      rw [natural,eval_rep d hx,map_zero]
      apply (Ideal.Quotient.eq_zero_iff_mem).mpr
      exact ⟨b,hb.symm⟩
    have ex := (class_exact d hx).mpr (bij.injective (zero.trans (map_zero _).symm))
    obtain ⟨c,hc⟩ := (Ideal.Quotient.eq_zero_iff_mem).mp ex
    exact ⟨c,hc.symm⟩
  · intro a ha da
    obtain ⟨x,hx⟩ := realize d (X := X) (n := i) ⟨a,ha⟩ (Subtype.ext da)
    obtain ⟨y,rfl⟩ := bij.surjective x
    obtain ⟨b,hb⟩ := lift_class d y
    have he := natural d f y
    rw [eval_rep d hx,eval_rep d hb] at he
    let u : (Alg P X).cycles := ⟨a,da⟩
    let v : (Alg P Y).cycles := ⟨b.val,congrArg Subtype.val hb.1⟩
    have hz : classes (Alg P X) (u - (pull P f).onCycles v) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact he
    obtain ⟨c,hc⟩ := (Ideal.Quotient.eq_zero_iff_mem).mp hz
    exact ⟨b.val,congrArg Subtype.val hb.1,c,hc.symm⟩

open P202Specs.Topology
variable [CWStructure X] [SimplyConnectedSpace X]

lemma projection (x : X) (i : ℕ) (T : Stage x 0 (i+2)) : CohomologyIsoAt (pull P T.i) i := by
  have := HChangeLimit.trivialPi x
  have := HChangeLimit.simple ((T.low 0 (by omega)).2.subsingleton)
  let f : PointedMap X T.space x (T.i x) := ⟨T.i,rfl⟩
  apply pullGood
  exact HChangeLimit.lowHomology ℚ f _ (by omega) T.high T.low i (by omega)

/-- Build the compatible sequence over a rational space, pulling each stage
model back along its truncation map. -/
lemma rationalModel (x : ↥(skeleton X 0))
    [∀ r : ℕ, Module ℚ (additivePi (r+1) X x.val)]
    [∀ r : ℕ, FiniteDimensional ℚ (additivePi (r+1) X x.val)] :
    ∃ L : PL.Model.{u,u} (Alg P X), ∀ r : ℕ,
      Nonempty (L.minimal.V (r+2) ≃ₗ[ℚ] (additivePi (r+1) X x.val →ₗ[ℚ] ℚ)) := by
  obtain ⟨J,hJ⟩ := (DeRham.comparisonTheorem P).1
  obtain ⟨T,q,hq,⟨L₀,lo,_⟩,step⟩ := HMinimalStage.tower P J hJ x.val x.property
    (HChangeLimit.trivialPi x.val)
  let State (n : ℕ) := {L : PL.Model.{u,u} (Alg P (T (n+1)).space) //
    ∀ i, n+1 < i → Subsingleton (L.minimal.V i)}
  have next (n : ℕ) (L : State n) :
      ∃ (N : State (n+1)) (l : CDGA.Hom L.val.source N.val.source),
        Nonempty (N.val.minimal.V (n+2) ≃ₗ[ℚ] (additivePi (n+1) X x.val →ₗ[ℚ] ℚ)) ∧
        (∀ i, i ≤ n+1 → ∃ e : L.val.minimal.V i ≃ₗ[ℚ] N.val.minimal.V i,
          ∀ v, l.toAlgHom (L.val.minimal.e (generator _ i v)) =
            N.val.minimal.e (generator _ i (e v))) ∧
        ∀ a, N.val.map.toAlgHom (l.toAlgHom a) =
          (pull P (q (n+1))).toAlgHom (L.val.map.toAlgHom a) := by
    obtain ⟨N,l,hi,lab,old,eq⟩ := step n L.val L.property
    refine ⟨⟨N,hi⟩,l,lab,?_,eq⟩
    intro i h
    obtain ⟨e,he⟩ := old i (by omega)
    exact ⟨e,fun v => (he v).symm⟩
  choose advance link cert using next
  let L : ∀ n, State n := Nat.rec (motive := State) ⟨L₀,fun i _ => lo i⟩ advance
  choose E hE using fun n => (cert n (L n)).2.1
  let s : Sequence (Alg P X) :=
    { A := fun n => (L n).val.source
      M := fun n => (L n).val.minimal
      l := fun n => link n (L n)
      f := fun n => compose (pull P (T (n+1)).i) (L n).val.map
      bound := fun n => (L n).property
      e := E
      letter := hE
      compat := by
        intro n a
        change (pull P (T (n+2)).i).toAlgHom
          ((advance n (L n)).val.map.toAlgHom ((link n (L n)).toAlgHom a)) = _
        rw [(cert n (L n)).2.2,pull_comp,(hq (n+1)).2]
        rfl }
  have good (i : ℕ) : CohomologyIsoAt (s.f (i+1)) i :=
    CohomologyIsoAt.pre (L (i+1)).val.quasi (projection P x.val i (T (i+2)))
  obtain ⟨M,hm⟩ := s.model good
  refine ⟨M,fun r => ?_⟩
  obtain ⟨e⟩ := hm (r+2)
  obtain ⟨l⟩ := (cert r (L r)).1
  exact ⟨e.trans l⟩

open HLocalData.Spec HStageData.Spec
open private integralComparison from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_6

/-- Apply the coefficient change construction directly with the localization
ℚ, retaining both the homology comparison and the labels at all degrees. -/
theorem existence : Spec.existence.{u} := by
  intro S P X _ _ _ x fin
  let G (r : ℕ) := additivePi (r+1) X x.val
  let D (r : ℕ) := scalarExtension ℚ (G r)
  let φ (r : ℕ) := (tensorMap ℚ (G r)).toAddMonoidHom
  let swap (r : ℕ) : D r ≃+ (ℚ ⊗[ℤ] G r) := (TensorProduct.comm ℤ _ _).toAddEquiv
  have hs : stageHypotheses ℚ x.val x.property D φ := by
    intro r
    constructor
    · intro U V _ _ _ _ K L f hf
      exact ((@C5_4.localization Set.univ ℚ _ HLocalData.rational (G r)).2.2 r U V K L).2 f hf
    · let : Module ℚ (D r) := (swap r).module ℚ
      exact @integralComparison ℚ _ (D r) _ _
  obtain ⟨Y,tY,cY,y,f,hy,sc,hf,lab,_⟩ := C5_5.change ℚ x.val x.property D φ hs
  let e (r : ℕ) : additivePi (r+1) Y y ≃+ (ℚ ⊗[ℤ] G r) :=
    (MulEquiv.toAdditiveLeft (lab r).choose).trans (swap r)
  let : ∀ r : ℕ, Module ℚ (additivePi (r+1) Y y) := fun r => (e r).module ℚ
  let : ∀ r : ℕ, FiniteDimensional ℚ (additivePi (r+1) Y y) := fun r => by
    have : FiniteDimensional ℚ (ℚ ⊗[ℤ] G r) := fin r
    exact Module.Finite.equiv ((e r).linearEquiv ℚ).symm
  obtain ⟨M,gen⟩ := rationalModel P (X := Y) ⟨y,hy⟩
  have q : (pull P f.map).IsQuasiIso :=
    gradedQuasi _ fun i => pullGood P f.map i ((HChangeLimit.allHomology ℚ f).mp hf i)
  refine ⟨⟨M.source,M.minimal,compose (pull P f.map) M.map,
    HMinimalStage.quasiCompose q M.quasi⟩,fun r => ?_⟩
  obtain ⟨a⟩ := gen r
  exact ⟨a.trans ((e r).linearEquiv ℚ).symm.dualMap⟩

end JointTopology.Homotopy.HMinimalUnion
