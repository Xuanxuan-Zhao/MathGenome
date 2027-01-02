import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.IntersectionReciprocity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.IntersectionFundamental
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.IntersectionReciprocity
open IntersectionSpec IndexGeometry.TOP08.Geometry JointTopology.Homotopy.HCover.Spec
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open P202Specs.CupProduct P202.CupProduct CategoryTheory
open JointTopology.DiskSpec (Represents Same push)
open private supported act decompose cycle_bd RelCycle from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {p q n : ℕ} {X : TopCat.{0}}

private def evalCup (h : p+q=n) (a : Cochain ℤ X p) (b : Cochain ℤ X q) :=
  (totalPairing ℤ a b n h).comp (chainDiagonal ℤ X n)

private lemma cap_eval (a : Cochain ℤ X p) (b : Cochain ℤ X q)
    (z : P202Specs.AlexanderWhitney.Summand ℤ X X p q) :
    b (TensorProduct.lid ℤ _ (TensorProduct.map a LinearMap.id z)) =
      tensorPairing ℤ a b z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change b (a x • y) = a x * b y
    rw [map_smul,smul_eq_mul]

private def Vanish (P : Pair.{0}) (a : Cochain ℤ P.space p) :=
  ∀ z, a (act ℤ P.inclusion p z) = 0

private lemma vanish_of_support {Y : Type} [TopologicalSpace Y] {K L : Set Y}
    (i : K ⊆ L) (a : Cochain ℤ (TopCat.of Y) p)
    (ha : ∀ σ, Set.range (simplexEquiv (TopCat.of Y) p σ) ⊆ Kᶜ →
      a (Finsupp.single σ 1) = 0) : Vanish (supportedPair Y L) a := by
  intro z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  | single σ r =>
    let P := supportedPair Y L
    have e : Finsupp.single σ r = r • Finsupp.single σ (1:ℤ) := by
      simp [Finsupp.smul_single]
    rw [e,map_zsmul,map_zsmul]
    unfold act
    erw [P202.SingularChains.chainMap_single ℤ ℤ P.inclusion p σ (1:ℤ)]
    erw [ha,smul_zero]
    erw [P202.SingularChains.simplexEquiv_postcomp]
    rintro _ ⟨t,rfl⟩ hk
    exact (simplexEquiv P.sub p σ t).property (i hk)

private lemma total_zero {P : Pair.{0}} (h : p+q=n)
    {a : Cochain ℤ P.space p} (b : Cochain ℤ P.space q) (ha : Vanish P a)
    (z : P202Specs.AlexanderWhitney.Total ℤ P.sub P.sub n) :
    totalPairing ℤ a b n h
      (P202Specs.AlexanderWhitney.totalMap ℤ P.inclusion P.inclusion n z) = 0 := by
  change tensorPairing ℤ a b (TensorProduct.map (act ℤ P.inclusion p)
    (act ℤ P.inclusion q) (z ⟨(p,q),h⟩)) = 0
  generalize z _ = w
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  | tmul x y =>
    change a (act ℤ P.inclusion p x) * b (act ℤ P.inclusion q y) = 0
    rw [ha x,zero_mul]

private lemma eval_same {P : Pair.{0}} (h : p+q=n)
    {a : Cochain ℤ P.space p} {b : Cochain ℤ P.space q}
    (ha : delta ℤ P.space p a = 0) (hb : delta ℤ P.space q b = 0)
    (hv : Vanish P a) {c d : Chains ℤ P.space n} (hs : Same ℤ P c d) :
    evalCup h a b c = evalCup h a b d := by
  obtain ⟨z,w,⟨v,rfl⟩,e⟩ := decompose ℤ hs
  rw [← sub_eq_zero, ← map_sub,e,map_add]
  unfold evalCup
  simp only [LinearMap.comp_apply]
  have ed := LinearMap.congr_fun (chainDiagonal_boundary ℤ P.space n) z
  have en := LinearMap.congr_fun (chainDiagonal_natural ℤ P.inclusion n) v
  simp only [LinearMap.comp_apply,chainBoundary] at ed en
  unfold act
  erw [← ed,← en,totalPairing_boundary ℤ a b ha hb,total_zero h b hv,add_zero]

private lemma eval_swap {P : Pair.{0}} (h : p+q=n)
    {a : Cochain ℤ P.space p} {b : Cochain ℤ P.space q}
    (ha : delta ℤ P.space p a = 0) (hb : delta ℤ P.space q b = 0)
    (hv : Vanish P a) {c : Chains ℤ P.space n} (hc : RelCycle ℤ P c) :
    evalCup h a b c = (-1:ℤ)^(p*q) * evalCup ((Nat.add_comm q p).trans h) b a c := by
  obtain ⟨H⟩ := P202.CupProduct.diagonalHomotopy.{0,0} ℤ
  unfold evalCup
  simp only [LinearMap.comp_apply]
  rw [← smul_eq_mul, ← totalPairing_interchange ℤ a b n h, ← sub_eq_zero, ← map_sub]
  cases n with
  | zero =>
    have e := LinearMap.congr_fun (H.zero P.space) c
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at e
    rw [e,totalPairing_boundary ℤ a b ha hb]
  | succ k =>
    have e := LinearMap.congr_fun (H.succ P.space k) c
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,chainBoundary] at e
    rw [e,map_add,totalPairing_boundary ℤ a b ha hb,zero_add]
    obtain ⟨z,hz⟩ := cycle_bd ℤ hc
    have en := LinearMap.congr_fun (H.naturality P.inclusion k) z
    simp only [LinearMap.comp_apply] at en
    unfold act at hz
    erw [← hz, ← en,total_zero h b hv]

set_option maxHeartbeats 2500000
variable {M : Space} [ConnectedSpace M] {b : M} {o : GEO12.Orientation M}

private lemma dual_eval {h : p+q=M.dim} {y : Cn (Total b) q}
    {a : Cochain ℤ (TopCat.of (Total b)) p} (hd : Dual o h y a) :
    delta ℤ (TopCat.of (Total b)) p a = 0 ∧
    ∃ K : Set (Total b), IsCompact K ∧ K ⊆ interiorLift b ∧
      ∀ L : Set (Total b), K ⊆ L →
        Vanish (supportedPair (Total b) L) a ∧
        ∀ (c : Cn (Total b) M.dim) (u : SupportedGroup ℤ (Total b) L M.dim),
        Represents ℤ (supportedPair (Total b) L) c u → (∀ x ∈ L, localFund o c x) →
        ∀ d : Cochain ℤ (TopCat.of (Total b)) q, delta ℤ (TopCat.of (Total b)) q d = 0 →
          d y = evalCup h a d c := by
  obtain ⟨K,hK,hi,ha,hv,t,⟨v,ht⟩,hf,w,hw⟩ := hd
  have da : delta ℤ (TopCat.of (Total b)) p a = 0 := LinearMap.ext ha
  refine ⟨da,K,hK,hi,?_⟩
  intro L i
  refine ⟨vanish_of_support i a hv,?_⟩
  intro c u hc hl d dd
  have hs : Same ℤ (supportedPair (Total b) K) t c := by
    have hr := JointTopology.DiskProduct.represents_push ℤ (supportMap i) hc
    unfold push supportMap at hr
    dsimp only at hr
    rw [P202.SingularChains.chainMap_id] at hr
    have eq := (IntersectionFundamental.compactClass M b o K hK hi).unique
      (y₁ := v) ⟨t,ht,hf⟩ ⟨c,hr,fun x hx => hl x (i hx)⟩
    exact ⟨v,ht,eq.symm ▸ hr⟩
  refine Eq.trans ?_ (eval_same (P := supportedPair (Total b) K) (a:=a) (b:=d) (c:=t) (d:=c) h da dd (vanish_of_support (show K ⊆ K from Set.Subset.rfl) a hv) hs)
  have e : d (boundary ℤ ℤ (TopCat.of (Total b)) q w) = 0 := LinearMap.congr_fun dd w
  erw [hw,map_sub,sub_eq_zero] at e
  exact e.trans (cap_eval a d (LocalSpec.Singular.awPart (TopCat.of (Total b)) h t))

theorem swap : IntersectionReciprocitySpec.swap := by
  intro M _ b o p q h x y _ _ φ ψ hφ hψ
  obtain ⟨da,K,hK,i,f⟩ := dual_eval hφ
  obtain ⟨db,L,hL,j,g⟩ := dual_eval hψ
  obtain ⟨u,⟨c,hc,hf⟩,_⟩ := IntersectionFundamental.compactClass M b o (K ∪ L)
    (hK.union hL) (Set.union_subset i j)
  obtain ⟨_,e⟩ := f (K ∪ L) Set.subset_union_left
  obtain ⟨v,e'⟩ := g (K ∪ L) Set.subset_union_right
  rw [e' c u hc hf φ da,e c u hc hf ψ db,Nat.mul_comm p q]
  exact eval_swap (P := supportedPair (Total b) (K ∪ L)) (a:=ψ) (b:=φ) (c:=c) ((Nat.add_comm q p).trans h) db da v hc.choose

end IndexGeometry.TOP08.IntersectionReciprocity
