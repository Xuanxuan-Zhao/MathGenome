import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_09
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureRadial
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureWordModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureLocalOperator
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureLocalDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSpinForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SupertraceDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParallelFrames
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.D01_09
open _root_.IndexGeometry.GEO12.Geometry Forms DeRhamCompare SignatureTrace Characteristic Roots
set_option maxHeartbeats 1200000

theorem signaturePolynomials : polynomials := by
  constructor
  · intro m a
    exact (spinProducts m m (fun i => root (a i))).2.2 rfl
  · intro n a
    dsimp only
    rw [(realRoots n 4 a).2.1, degreeEight _ (fun i => root (a i)),
      (realRoots n 2 a).2.2, (realRoots n 1 a).2.2]
    ring

variable {M : Manifold}

/-- In degree eight this is an equality of actual alternating curvature forms,
including the normalization of the square term by polarization. -/
theorem degreeEightForm (hc : Closed M) (hd : M.dim = 8)
    (g : RiemannianMetric M) (o : Orientation M) :
    evaluate (tangentMatrix g) 4 (fun _ A =>
      (7 * ((-1 : ℂ)^2 * chernPoly 4 A) - ((-1 : ℂ)^1 * chernPoly 2 A)^2)/45) =
      lForm g 4 := by
  have he : Even M.dim := ⟨4, hd⟩
  have patch := (LocalSpinForms.densitiesProof hc g o he false).2.2.2
  have hm : M.dim / 2 = 4 := by omega
  specialize patch (fun _ A =>
    (7 * ((-1 : ℂ)^2 * chernPoly 4 A) - ((-1 : ℂ)^1 * chernPoly 2 A)^2)/45)
  suffices hp : ∀ x A B a, LocalSpinForms.adapted (LocalSpinForms.metricMatrix g x) A B a →
      (7 * ((-1 : ℂ)^2 * chernPoly 4 A) - ((-1 : ℂ)^1 * chernPoly 2 A)^2)/45 =
        LocalSpinForms.localValue g o false x B a by
    exact Eq.mp (congrArg (fun j => evaluate (tangentMatrix g) j (fun _ A =>
      (7 * ((-1 : ℂ)^2 * chernPoly 4 A) - ((-1 : ℂ)^1 * chernPoly 2 A)^2)/45) =
        lForm g j) hm) (patch hp)
  intro x A B a h
  have hu := (Matrix.isUnit_iff_isUnit_det B).mpr h.2.1
  obtain ⟨U, rfl⟩ := hu
  have eq : U.val * A * U.inv = rotation M.dim a := by
    rw [h.2.2, Matrix.mul_assoc, U.val_inv, mul_one]
  have inv (j : ℕ) : chernPoly j (rotation M.dim a) = chernPoly j A := by
    rw [← eq]
    exact ChernTransgression.detInvariant U A
  change _ = LocalSpinForms.product false _ a
  rw [LocalSpinForms.productSignature, hm, ← inv, ← inv, ← signaturePolynomials.2]
  ring

namespace FormBundle
open SignatureTrace.DeRhamBundle Support.HodgeSquare
open scoped _root_.Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Retaining the zero fibers in high degrees makes transposition to
SignatureTrace.Total independent of any truncation choices. -/
abbrev AllAt (x : M) := ∀ p : ℕ, FormAt x ℂ p
abbrev Labels (N : Manifold) :=
  Σ i : Fin (N.dim+1), Fin (bundle N i.val).rank

def number (N : Manifold) := Fintype.equivFin (Labels N)

def splitCoord (a x : M) : AllAt x ≃ₗ[ℂ] (Labels M → ℂ) where
  toFun u i := (bundle M i.1.val).coord a x (u i.1.val) i.2
  invFun v p := if h : p < M.dim+1 then
    ((bundle M p).coord a x).symm (fun j => v ⟨⟨p,h⟩,j⟩) else 0
  left_inv u := by
    funext p
    dsimp
    split
    · exact ((bundle M p).coord a x).symm_apply_apply _
    · exact (above (by omega : M.dim < p) (u p)).symm
  right_inv v := by
    funext i
    rcases i with ⟨⟨p,h⟩,j⟩
    dsimp
    rw [dite_eq_left h, LinearEquiv.apply_symm_apply]
  map_add' u v := by
    funext i
    exact congrFun (map_add ((bundle M i.1.val).coord a x) (u _) (v _)) i.2
  map_smul' c u := by
    funext i
    exact congrFun (map_smul ((bundle M i.1.val).coord a x) c (u _)) i.2

def coordinates (a x : M) :=
  (splitCoord a x).trans (LinearEquiv.funCongrLeft ℂ ℂ (number M).symm)

lemma atLabel (a x : M) (u : AllAt x) (i : Labels M) :
    coordinates a x u (number M i) = (bundle M i.1.val).coord a x (u i.1.val) i.2 := by
  change splitCoord a x u ((number M).symm (number M i)) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma invCoord (a x : M) (v : Fin (Fintype.card (Labels M)) → ℂ)
    (i : Fin (M.dim+1)) :
    (coordinates a x).symm v i.val = ((bundle M i.val).coord a x).symm
      (fun j => v (number M ⟨i,j⟩)) := by
  apply ((bundle M i.val).coord a x).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  exact (atLabel a x _ ⟨i,j⟩).symm.trans
    (congrFun ((coordinates a x).apply_symm_apply v) _)

abbrev total (N : Manifold) : SmoothBundle N ℂ where
  rank := Fintype.card (Labels N)
  fiber := AllAt
  patch := chartDomain
  opened := isOpen_extChartAt_source
  covers := mem_extChartAt_source
  coord := coordinates
  transition a b v i := by
    obtain ⟨⟨p,j⟩,rfl⟩ := (number N).surjective i
    simp only [atLabel,invCoord]
    exact (bundle N p.val).transition a b (fun k => v (number N ⟨p,k⟩)) j

def unpack (s : Sec (total M)) : Total M := fun p x => s x p

lemma sectionOn {U : Set M} (s : Sec (total M)) :
    (total M).SectionOn U s ↔ ∀ p, (bundle M p).SectionOn U (unpack s p) := by
  constructor
  · intro h p a j
    by_cases hp : p < M.dim + 1
    · have H := h a (number M ⟨⟨p,hp⟩,j⟩)
      change ScalarOn M (U ∩ chartDomain a) (fun x => coordinates a x (s x)
        (number M ⟨⟨p,hp⟩,j⟩)) at H
      simp only [atLabel] at H
      exact H
    · have hz : unpack s p = 0 := funext fun x => above (by omega) _
      rw [hz]
      simp only [Pi.zero_apply,map_zero]
      exact contMDiffOn_const
  · intro h a i
    change Fin (Fintype.card (Labels M)) at i
    obtain ⟨⟨p,j⟩,rfl⟩ := (number M).surjective i
    change ScalarOn M (U ∩ chartDomain a) (fun x => coordinates a x (s x) (number M ⟨p,j⟩))
    simp only [atLabel]
    exact h p.val a j

lemma smooth (s : Sec (total M)) :
    s ∈ (total M).sections ↔ ∀ p, SmoothScalar (unpack s p) :=
  (sectionOn s).trans (forall_congr' fun p => section_iff (unpack s p))

/-- Hermitian direct sum of the normalized form metrics. -/
def metric (g : RiemannianMetric M) (b : ∀ x : M, Frame M x)
    (hb : ∀ x, orthonormal g x (b x)) : (total M).Metric :=
  let h := ScalarAdjoint.metric g b hb
  { h := fun x u v => ∑ i : Fin (M.dim+1), (h i.val).h x (u i.val) (v i.val)
    add := by
      intro x u v w
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (h i.val).add x _ _ _
    linear := by
      intro x c v w
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (h i.val).linear x c _ _
    hermitian := by
      intro x u v
      rw [star_sum]
      exact Finset.sum_congr rfl fun i _ => (h i.val).hermitian x _ _
    positive := by
      intro x u hu
      rw [map_sum]
      apply Finset.sum_pos'
      · intro i _
        by_cases hi : u i.val = 0
        · have hz := (h i.val).linear x 0 (u i.val) (u i.val)
          rw [zero_smul,zero_mul] at hz
          rw [← hi] at hz
          rw [hz,map_zero]
        · exact ((h i.val).positive x _ hi).le
      · by_contra hn
        apply hu
        funext p
        by_cases hp : p < M.dim + 1
        · by_contra hu'
          exact hn ⟨⟨p,hp⟩,Finset.mem_univ _,(h p).positive x _ hu'⟩
        · exact above (by omega) _
    smooth := by
      intro U ho s t hs ht x hx
      apply ContMDiffAt.contMDiffWithinAt
      apply ContMDiffAt.sum
      intro i _
      exact ((h i.val).smooth U ho _ _ ((sectionOn s).mp hs i.val)
        ((sectionOn t).mp ht i.val)).contMDiffAt (ho.mem_nhds hx) }

variable (g : RiemannianMetric M) (o : Orientation M) (k : ℕ)

def dualAt (x : M) {p q : ℕ} (e : p+q=M.dim) : FormAt x ℂ p →ₗ[ℂ] FormAt x ℂ q :=
  let t := fun u : FormAt x ℂ p => (starSquare g o x e u).1.exists.choose
  have ht : ∀ u, hodgeStar g o x e u (t u) :=
    fun u => (starSquare g o x e u).1.exists.choose_spec
  { toFun := t
    map_add' := by
      intro u v
      apply uniqueStar o e _ (ht _)
      intro b hb
      simp only [_root_.add_apply, ht u b hb, ht v b hb, smul_add]
    map_smul' := by
      intro c u
      apply uniqueStar o e _ (ht _)
      intro b hb
      simp only [RingHom.id_apply,_root_.smul_apply,ht u b hb]
      rw [smul_comm] }

lemma dualAt_spec (x : M) {p q : ℕ} (e : p+q=M.dim) (u : FormAt x ℂ p) :
    hodgeStar g o x e u (dualAt g o x e u) :=
  (starSquare g o x e u).1.exists.choose_spec

def chirality (x : M) : Module.End ℂ (AllAt x) :=
  LinearMap.pi fun q =>
    if h : q ≤ M.dim then
      (Complex.I^(2*k) * phase (M.dim-q)) •
        ((dualAt g o x (show M.dim-q+q = M.dim by omega)).comp
          (LinearMap.proj (M.dim-q)))
    else 0

lemma chiAt (x : M) (u : AllAt x) {p q : ℕ} (e : p+q=M.dim) :
    chirality g o k x u q = (Complex.I^(2*k) * phase p) • dualAt g o x e (u p) := by
  obtain rfl : p = M.dim-q := by omega
  simp only [chirality, LinearMap.pi_apply, dite_eq_left (show q ≤ M.dim by omega),
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

lemma graph (s : Sec (total M)) :
    Gamma g o k (unpack s) (unpack (fun x => chirality g o k x (s x))) := by
  refine ⟨fun q h => funext fun _ => above h _,?_⟩
  intro p q e
  exact ⟨fun x => dualAt g o x e (s x p),fun x => dualAt_spec g o x e _,
    funext fun x => chiAt g o k x (s x) e⟩

lemma chiSquare (hd : M.dim = 4*k) (x : M) :
    chirality g o k x * chirality g o k x = 1 := by
  apply LinearMap.ext
  intro u
  let s : Sec (total M) := fun y => (coordinates x y).symm (coordinates x x u)
  have hx : s x = u := (coordinates x x).symm_apply_apply _
  have eq := gamma_square hd (fun p h => funext fun _ => above h _)
    (graph g o k s) (graph g o k (fun y => chirality g o k y (s y)))
  funext p
  change chirality g o k x (chirality g o k x u) p = u p
  rw [← hx]
  exact congrFun (congrFun eq p) x

lemma chiSmoothGlobal (s : Sec (total M)) (hs : s ∈ (total M).sections) :
    (fun x => chirality g o k x (s x)) ∈ (total M).sections := by
  apply (smooth _).mpr
  intro q
  by_cases hq : q ≤ M.dim
  · obtain ⟨a,ha,h⟩ := (graph g o k s).2 (M.dim-q) q (by omega)
    rw [h]
    have hmem := (section_iff a).mpr (scalar_star_smooth ((smooth s).mp hs _ ) ha)
    exact (section_iff _).mp ((bundle M q).sections.smul_mem _ hmem)
  · rw [(graph g o k s).1 q (by omega)]
    exact (section_iff _).mp (bundle M q).sections.zero_mem

lemma chiSmooth (U : Set M) (ho : IsOpen U) (s : Sec (total M))
    (hs : (total M).SectionOn U s) :
    (total M).SectionOn U (fun x => chirality g o k x (s x)) := by
  intro a j x hx
  obtain ⟨t,ht⟩ := ParallelFrames.globalGerm ho hx.1 hs
  have h := chiSmoothGlobal g o k t.val t.property
  apply ContMDiffAt.contMDiffWithinAt
  apply ((h a j).contMDiffAt ((isOpen_univ.inter ((total M).opened a)).mem_nhds
    ⟨Set.mem_univ _,hx.2⟩)).congr_of_eventuallyEq
  filter_upwards [ht] with y hy
  rw [hy]

variable (H : Submodule ℂ (Total M)) (hH : ∀ u, u ∈ H ↔ SignatureTrace.Kernel g o u)
include hH in
def toSections : H →ₗ[ℂ] (total M).sections where
  toFun u := ⟨fun x p => u.val p x,(smooth _).mpr ((hH _).mp u.property).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inj : Function.Injective (toSections g o H hH) := by
  intro u v huv
  exact Subtype.ext (congrArg (fun s : (total M).sections => unpack s.val) huv)

lemma range (s : (total M).sections) :
    s ∈ (toSections g o H hH).range ↔ SignatureTrace.Kernel g o (unpack s.val) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact (hH _).mp u.property
  · exact fun h => ⟨⟨unpack s.val,(hH _).mpr h⟩,rfl⟩

lemma intertwine (G : Module.End ℂ H) (hG : ∀ u : H, Gamma g o k u.val (G u).val)
    (u : H) (x : M) :
    chirality g o k x ((toSections g o H hH u).val x) =
      (toSections g o H hH (G u)).val x := by
  funext q
  by_cases hq : q ≤ M.dim
  · have e : M.dim-q+q=M.dim := by omega
    obtain ⟨a,ha,h⟩ := (hG u).2 (M.dim-q) q e
    rw [chiAt g o k _ _ e]
    change _ = (G u).val q x
    rw [h,Pi.smul_apply]
    exact congrArg (fun w => (Complex.I^(2*k)*phase (M.dim-q)) • w)
      (uniqueStar o e _ (dualAt_spec g o x e _) (ha x))
  · exact (above (by omega : M.dim < q) _).trans (above (by omega : M.dim < q) _).symm

open ScalarAdjoint
open scoped ComplexConjugate

/-- Count complementary ordered tuples in a common orthonormal frame.
The two orientation signs cancel and the two multiplicities explain
the factorials in the form metric. -/
lemma dualPair (x : M) (b : Frame M x) (hb : orthonormal g x b)
    {p q : ℕ} (e : p+q=M.dim) (u v : FormAt x ℂ p) :
    (q.factorial : ℂ)⁻¹ * sumPair x b (dualAt g o x e u) (dualAt g o x e v) =
      (p.factorial : ℂ)⁻¹ * sumPair x b u v := by
  let A : (Fin p ⊕ Fin q) ≃ Fin M.dim := finSumFinEquiv.trans (finCongr e)
  let F := fun t : Fin p → Fin M.dim => u (b ∘ t) * conj (v (b ∘ t))
  let D := fun t : Fin q → Fin M.dim =>
    dualAt g o x e u (b ∘ t) * conj (dualAt g o x e v (b ∘ t))
  have hp := Support.HodgeAdjoint.countExtensions A F (by
    intro t ht
    unfold F
    rw [u.map_eq_zero_of_not_injective _ (fun h => ht h.of_comp),zero_mul])
  have hq := Support.HodgeAdjoint.countExtensions ((Equiv.sumComm _ _).trans A) D (by
    intro t ht
    unfold D
    rw [(dualAt g o x e u).map_eq_zero_of_not_injective _ (fun h => ht h.of_comp),zero_mul])
  have hh : (p.factorial : ℂ) * ∑ t, D t = (q.factorial : ℂ) * ∑ t, F t := by
    rw [← hp,← hq]
    apply Finset.sum_congr rfl
    intro σ _
    let c := b.reindex σ.symm
    have hc : orthonormal g x c := reindexON hb σ
    have ec : ⇑c = ⇑b ∘ σ := by funext i; simp [c]
    have H (a : FormAt x ℂ p) := dualAt_spec g o x e a c hc
    change dualAt g o x e u (⇑b ∘ σ ∘ fun j => Fin.cast e (Fin.natAdd p j)) *
      conj (dualAt g o x e v (⇑b ∘ σ ∘ fun j => Fin.cast e (Fin.natAdd p j))) =
      u (⇑b ∘ σ ∘ fun i => Fin.cast e (Fin.castAdd q i)) *
      conj (v (⇑b ∘ σ ∘ fun i => Fin.cast e (Fin.castAdd q i)))
    simp only [ec,Function.comp_def] at H
    simp only [Function.comp_def,H]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (o.unit x c) with h|h <;> simp [h]
  change (q.factorial : ℂ)⁻¹ * ∑ t, D t = (p.factorial : ℂ)⁻¹ * ∑ t, F t
  rw [inv_mul_eq_div,inv_mul_eq_div,div_eq_div_iff
    (by exact_mod_cast (Nat.factorial_pos q).ne') (by exact_mod_cast (Nat.factorial_pos p).ne'),
    mul_comm _ (p.factorial : ℂ),mul_comm _ (q.factorial : ℂ)]
  exact hh

lemma chiPair (b : ∀ x : M, Frame M x) (hb : ∀ x, orthonormal g x (b x))
    (x : M) (u v : AllAt x) :
    (metric g b hb).h x (chirality g o k x u) (chirality g o k x v) =
      (metric g b hb).h x u v := by
  let rev : Equiv.Perm (Fin (M.dim+1)) := ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  unfold metric ScalarAdjoint.metric
  dsimp only
  apply Fintype.sum_equiv rev
  intro i
  have e := reversed_degree i
  rw [chiAt g o k x u e, chiAt g o k x v e]
  refine Eq.trans ?_ (dualPair g o x (b x) (hb x) e (u i.rev.val) (v i.rev.val))
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  let c := Complex.I^(2*k) * phase i.rev.val
  have hc : c * conj c = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [c,phase]
  simp only [_root_.smul_apply,smul_eq_mul,map_mul]
  rw [mul_mul_mul_comm, ← map_mul, hc,one_mul]

lemma chiSymmetric (hd : M.dim = 4*k) (b : ∀ x : M, Frame M x)
    (hb : ∀ x, orthonormal g x (b x)) (x : M) (u v : AllAt x) :
    (metric g b hb).h x (chirality g o k x u) v =
      (metric g b hb).h x u (chirality g o k x v) := by
  have h := chiPair g o k b hb x u (chirality g o k x v)
  have eq : chirality g o k x (chirality g o k x v) = v :=
    LinearMap.congr_fun (chiSquare g o k hd x) v
  rwa [eq] at h

end FormBundle

namespace FormBundle
open private square from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_03
open SignatureTrace.DeRhamBundle
open scoped _root_.Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {x : M} (g : RiemannianMetric M)

def flat (w : Tangent M x) := Complex.ofRealCLM.toLinearMap.comp (g.g x w)

def create (w : Tangent M x) (u : AllAt x) : AllAt x
  | 0 => 0
  | p+1 => (Support.exteriorMultiply_existsUnique (K := ℂ) (V := ℂ)
      (flat g w) (u p)).exists.choose

lemma createSpec (w : Tangent M x) (u : AllAt x) (p : ℕ) :
    ExteriorMultiply (V := ℂ) (flat g w) (u p) (create g w u (p+1)) :=
  (Support.exteriorMultiply_existsUnique (K := ℂ) (V := ℂ) (flat g w) (u p)).exists.choose_spec

lemma createEval (w : Tangent M x) (u : AllAt x) (p : ℕ) (v : Fin (p+1) → Tangent M x) :
    create g w u (p+1) v = ∑ i : Fin (p+1), ((-1:ℂ)^i.val * (g.g x w (v i) : ℂ)) *
      u p (fun j => v (i.succAbove j)) :=
  createSpec g w u p v

def raiseOp : Tangent M x →ₗ[ℝ] Module.End ℂ (AllAt x) where
  toFun w :=
    { toFun := create g w
      map_add' := by
        intro u v
        funext p
        cases p with
        | zero => exact (add_zero _).symm
        | succ p =>
          apply AlternatingMap.ext
          intro t
          simp only [Pi.add_apply,_root_.add_apply,createEval,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        funext p
        cases p with
        | zero => exact (smul_zero c).symm
        | succ p =>
          apply AlternatingMap.ext
          intro t
          simp only [Pi.smul_apply,_root_.smul_apply,createEval,RingHom.id_apply,smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  map_add' := by
    intro w z
    apply LinearMap.ext
    intro u
    funext p
    cases p with
    | zero => exact (add_zero _).symm
    | succ p =>
      apply AlternatingMap.ext
      intro t
      change create g (w+z) u (p+1) t = create g w u (p+1) t + create g z u (p+1) t
      simp only [createEval,map_add,LinearMap.add_apply,Complex.ofReal_add,mul_add,add_mul,
        Finset.sum_add_distrib]
  map_smul' := by
    intro r w
    apply LinearMap.ext
    intro u
    funext p
    cases p with
    | zero => exact (smul_zero r).symm
    | succ p =>
      apply AlternatingMap.ext
      intro t
      change create g (r • w) u (p+1) t = r • create g w u (p+1) t
      simp only [createEval,map_smul,LinearMap.smul_apply,Complex.real_smul,smul_eq_mul,
        Complex.ofReal_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

def lowerOp : Tangent M x →ₗ[ℝ] Module.End ℂ (AllAt x) where
  toFun w :=
    { toFun := fun u p => (u (p+1)).curryLeft w
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_add' := by
    intro w z
    exact LinearMap.ext fun u => funext fun p => map_add (u (p+1)).curryLeft w z
  map_smul' := by
    intro r w
    exact LinearMap.ext fun u => funext fun p => map_smul (u (p+1)).curryLeft r w

def action : Spin.Action (total M) := fun _ => raiseOp g - lowerOp

lemma raise_square (w : Tangent M x) (u : AllAt x) : raiseOp g w (raiseOp g w u) = 0 := by
  funext p
  change create g w (create g w u) p = 0
  match p with
  | 0 => rfl
  | 1 =>
    apply AlternatingMap.ext
    intro t
    rw [createEval]
    simp [create]
  | p+2 =>
    exact (Support.exteriorMultiply_existsUnique (V := ℂ) (flat g w)
      (create g w u (p+1))).unique (createSpec g w _ _) (square (createSpec g w u p))

lemma lower_square (w : Tangent M x) (u : AllAt x) : lowerOp w (lowerOp w u) = 0 := by
  funext p
  apply AlternatingMap.ext
  intro t
  exact (u (p+2)).map_eq_zero_of_eq (Fin.cons w (Fin.cons w t))
    (i := 0) (j := (0 : Fin (p+1)).succ) (by simp) (by simp)

lemma mixed (w z : Tangent M x) (u : AllAt x) :
    lowerOp w (raiseOp g z u) + raiseOp g z (lowerOp w u) = (g.g x z w : ℂ) • u := by
  funext p
  apply AlternatingMap.ext
  intro t
  change create g z u (p+1) (Fin.cons w t) + create g z (lowerOp w u) p t =
    (g.g x z w : ℂ) * u p t
  rw [createEval,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.cons_zero,Fin.zero_succAbove,Fin.cons_succ,
    Fin.val_succ,pow_succ,mul_neg_one,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg]
  cases p with
  | zero => simp [create]
  | succ p =>
    rw [createEval]
    rw [sub_add_eq_add_sub,add_sub_assoc,add_eq_left,sub_eq_zero]
    symm
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun v => ((-1:ℂ)^i.val * (g.g x z (t i) : ℂ)) * u (p+1) v)
      (Fin.cons_comp_succ_succAbove w t i)

lemma action_square (w : Tangent M x) (u : AllAt x) :
    action g x w (action g x w u) = -((g.g x w w : ℂ) • u) := by
  change (raiseOp g w - lowerOp w) ((raiseOp g w - lowerOp w) u) = _
  simp only [LinearMap.sub_apply,map_sub,raise_square,lower_square,← mixed g w w u]
  abel

lemma clifford (x : M) (w z : Tangent M x) :
    action g x w * action g x z + action g x z * action g x w =
      ((-2 : ℂ) * (g.g x w z : ℂ)) • (1 : Module.End ℂ ((total M).fiber x)) := by
  apply LinearMap.ext
  intro u
  have h := action_square g (w+z) u
  rw [map_add, LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,action_square,
    action_square,map_add (g.g x),LinearMap.add_apply,map_add,map_add,g.symm x z w] at h
  change action g x w (action g x z u) + action g x z (action g x w u) =
    ((-2:ℂ) * (g.g x w z : ℂ)) • u
  simp only [Complex.ofReal_add,add_smul] at h
  rw [neg_mul,neg_smul,mul_smul,two_smul]
  apply add_left_cancel (a := -((g.g x w w : ℂ) • u) - ((g.g x z z : ℂ) • u))
  calc
    _ = -((g.g x w w : ℂ) • u) + action g x w (action g x z u) +
        (action g x z (action g x w u) + -((g.g x z z : ℂ) • u)) := by abel
    _ = _ := h.trans (by abel)

lemma lowerSmooth (U : Set M) (ho : IsOpen U) (X : TangentField M) (s : Sec (total M))
    (hX : VectorFieldOn M U X) (hs : (total M).SectionOn U s) :
    (total M).SectionOn U (fun y => lowerOp (X y) (s y)) := by
  apply (sectionOn _).mpr
  intro p
  apply (sectionOn_iff ho _).mpr
  intro V hv hVU Y hY
  have hu (j) := (sectionOn_iff ho _).mp ((sectionOn s).mp hs j)
  have hdown : ScalarOn M V (fun y => (lowerOp (X y) (s y) p) (fun i => Y i y)) := by
    let Z : Fin (p+1) → TangentField M := Fin.cons X Y
    have hZ : ∀ i, VectorFieldOn M V (Z i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact hX.mono hVU
      | succ i => exact hY i
    have eq (y : M) : (fun i => Z i y) = Fin.cons (X y) (fun i => Y i y) := by
      funext i
      cases i using Fin.cases <;> rfl
    have h := hu (p+1) V hv hVU Z hZ
    simp only [eq] at h
    exact h
  exact hdown

lemma raiseSmooth (U : Set M) (ho : IsOpen U) (X : TangentField M) (s : Sec (total M))
    (hX : VectorFieldOn M U X) (hs : (total M).SectionOn U s) :
    (total M).SectionOn U (fun y => raiseOp g (X y) (s y)) := by
  apply (sectionOn _).mpr
  intro p
  apply (sectionOn_iff ho _).mpr
  intro V hv hVU Y hY
  have hu (j) := (sectionOn_iff ho _).mp ((sectionOn s).mp hs j)
  have hup : ScalarOn M V (fun y => create g (X y) (s y) p (fun i => Y i y)) := by
    cases p with
    | zero => exact contMDiffOn_const
    | succ p =>
      simp_rw [createEval]
      intro y hy
      apply ContMDiffAt.contMDiffWithinAt
      apply ContMDiffAt.sum
      intro i _
      have hw := (g.smooth V hv X (Y i) (hX.mono hVU) (hY i)).contMDiffAt (hv.mem_nhds hy)
      have ha := (hu p V hv hVU (fun j => Y (i.succAbove j)) (fun j => hY _)).contMDiffAt
        (hv.mem_nhds hy)
      refine ContMDiffAt.clm_apply
        (g := fun y => ContinuousLinearMap.mul ℝ ℂ (((-1:ℂ)^i.val) * (g.g y (X y) (Y i y) : ℂ)))
        (f := fun y => s y p (fun j => Y (i.succAbove j) y)) ?_ ha
      exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff _).comp y
        (((ContinuousLinearMap.mul ℝ ℂ ((-1:ℂ)^i.val)).contMDiff _).comp y
          ((Complex.ofRealCLM.contMDiff _).comp y hw))
  exact hup

lemma actionSmooth (U : Set M) (ho : IsOpen U) (X : TangentField M) (s : Sec (total M))
    (hX : VectorFieldOn M U X) (hs : (total M).SectionOn U s) :
    (total M).SectionOn U (fun y => action g y (X y) (s y)) := by
  intro a i
  simp only [action,LinearMap.sub_apply,map_sub,Pi.sub_apply]
  exact (raiseSmooth g U ho X s hX hs a i).sub (lowerSmooth U ho X s hX hs a i)

open scoped ComplexConjugate
open ScalarAdjoint Support.HodgeSquare

lemma slot (b : Frame M x) (hb : orthonormal g x b) (w : Tangent M x)
    (u v : AllAt x) (p : ℕ) (i : Fin (p+1)) :
    (∑ t : Fin (p+1) → Fin M.dim, ((-1:ℂ)^i.val * (g.g x w (b (t i)) : ℂ)) *
        u p (fun j => b (t (i.succAbove j))) * conj (v (p+1) (b ∘ t))) =
      sumPair x b (u p) (lowerOp w v p) := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (p+1) => Fin M.dim) i),
    Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have ex : (lowerOp w v p) (b ∘ t) =
      ∑ j, (g.g x w (b j) : ℂ) * v (p+1) (Fin.cons (b j) (b ∘ t)) := by
    change (v (p+1)).curryLeft w (b ∘ t) = _
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum,_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,_root_.smul_apply,coord hb,g.symm x,Complex.real_smul]
    rfl
  rw [ex,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let r : Fin (p+1) → Fin M.dim := i.insertNth j t
  have H : v (p+1) (Fin.cons (b j) (b ∘ t)) = (-1:ℂ)^i.val * v (p+1) (b ∘ r) := by
    have e : Fin.cons (b j) (b ∘ t) = (b ∘ r) ∘ i.cycleRange.symm := by
      rw [Function.comp_assoc]
      simp only [r,Fin.insertNth_comp_cycleRange_symm]
      funext l
      cases l using Fin.cases <;> rfl
    rw [e,AlternatingMap.map_perm,Equiv.Perm.sign_symm,Fin.sign_cycleRange]
    simp only [Units.smul_def,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
      ← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one,smul_eq_mul]
  rw [H]
  simp only [Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove,map_mul,map_pow,map_neg,map_one,Complex.conj_ofReal]
  unfold r
  rw [show (fun j => b (t j)) = (⇑b ∘ t) from rfl]
  ring

lemma adjointDegree (b : Frame M x) (hb : orthonormal g x b) (w : Tangent M x)
    (u v : AllAt x) (p : ℕ) :
    ((p+1).factorial : ℂ)⁻¹ * sumPair x b (raiseOp g w u (p+1)) (v (p+1)) =
      (p.factorial : ℂ)⁻¹ * sumPair x b (u p) (lowerOp w v p) := by
  have h : sumPair x b (raiseOp g w u (p+1)) (v (p+1)) =
      ((p+1 : ℕ) : ℂ) * sumPair x b (u p) (lowerOp w v p) := by
    change sumPair x b (create g w u (p+1)) (v (p+1)) = _
    unfold sumPair
    simp only [createEval,Finset.sum_mul,Function.comp_apply]
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl (fun i _ => slot g b hb w u v p i)).trans
      (by simp [sumPair])
  rw [h,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev, mul_assoc,inv_mul_cancel_left₀ (by
    exact_mod_cast (Nat.succ_ne_zero p))]

lemma adjoint (b : ∀ y : M, Frame M y) (hb : ∀ y, orthonormal g y (b y))
    (w : Tangent M x) (u v : AllAt x) :
    (metric g b hb).h x (raiseOp g w u) v = (metric g b hb).h x u (lowerOp w v) := by
  let A (p : ℕ) := (p.factorial : ℂ)⁻¹ * sumPair x (b x) (raiseOp g w u p) (v p)
  let B (p : ℕ) := (p.factorial : ℂ)⁻¹ * sumPair x (b x) (u p) (lowerOp w v p)
  change (∑ i : Fin (M.dim+1), A i.val) = ∑ i : Fin (M.dim+1), B i.val
  have hz : A 0 = 0 := by
    change _ * sumPair x (b x) (0 : FormAt x ℂ 0) (v 0) = 0
    simp [sumPair]
  have ht : B M.dim = 0 := by
    have e : lowerOp w v M.dim = 0 := by
      change (v (M.dim+1)).curryLeft w = 0
      rw [above (Nat.lt_succ_self _) (v (M.dim+1))]
      rfl
    simp [B,e,sumPair]
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_zero,hz,zero_add,Fin.val_last,ht,add_zero]
  exact Finset.sum_congr rfl fun i _ => adjointDegree g (b x) (hb x) w u v i.val

lemma skew (b : ∀ y : M, Frame M y) (hb : ∀ y, orthonormal g y (b y))
    (x : M) (w : Tangent M x) (u v : AllAt x) :
    (metric g b hb).h x (action g x w u) v = -(metric g b hb).h x u (action g x w v) := by
  let h := metric g b hb
  have sub (r s t : AllAt x) : h.h x (r-s) t = h.h x r t - h.h x s t := by
    rw [sub_eq_add_neg, h.add,← neg_one_smul ℂ s,h.linear,neg_one_mul,sub_eq_add_neg]
  change h.h x (raiseOp g w u - lowerOp w u) v = -h.h x u (raiseOp g w v - lowerOp w v)
  rw [sub,h.hermitian x (raiseOp g w v - lowerOp w v),sub,star_sub,
    adjoint g b hb w u v,adjoint g b hb w v u,← h.hermitian,← h.hermitian,neg_sub]

open Equiv

/-- Reorder the first p+1 vectors by moving slot j to the end, leaving
the other p in increasing order. -/
def shift {n p : ℕ} (h : p < n) (j : Fin (p+1)) : Perm (Fin n) :=
  (⟨j.val,by omega⟩ : Fin n).cycleRange.symm * (⟨p,h⟩ : Fin n).cycleRange

lemma shift_last {n p : ℕ} (h : p < n) (j : Fin (p+1)) :
    shift h j ⟨p,h⟩ = ⟨j.val,by omega⟩ := by
  haveI : NeZero n := ⟨by omega⟩
  rw [shift,Perm.mul_apply,Fin.cycleRange_self,Fin.cycleRange_symm_zero]

lemma shift_above {n p : ℕ} (h : p < n) (j : Fin (p+1)) (i : Fin n) (hi : p < i.val) :
    shift h j i = i := by
  rw [shift,Perm.mul_apply,Fin.cycleRange_of_gt (show (⟨p,h⟩ : Fin n) < i from hi)]
  rw [Equiv.symm_apply_eq,Fin.cycleRange_of_gt (by change j.val < i.val; omega)]

lemma shift_below {n p : ℕ} (h : p < n) (j : Fin (p+1)) (i : Fin p) :
    shift h j ⟨i.val,by omega⟩ = ⟨(j.succAbove i).val,by omega⟩ := by
  rw [shift,Perm.mul_apply,Equiv.symm_apply_eq]
  apply Fin.ext
  rw [Fin.coe_cycleRange_of_lt (show (⟨i.val,by omega⟩ : Fin n) < ⟨p,h⟩ from i.isLt)]
  by_cases hi : i.castSucc < j
  · simp only [Fin.succAbove_of_castSucc_lt _ _ hi,Fin.val_castSucc]
    exact (Fin.coe_cycleRange_of_lt (show (⟨i.val,by omega⟩ : Fin n) <
      ⟨j.val,by omega⟩ from hi)).symm
  · simp only [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hi),Fin.val_succ]
    rw [Fin.cycleRange_of_gt (by change j.val < i.val+1; simp [Fin.lt_def] at hi; omega)]

lemma dualInsert (o : Orientation M) (b : Frame M x) (hb : orthonormal g x b)
    {p q : ℕ} (e : p+(q+1) = M.dim) (u : FormAt x ℂ p) (j : Fin (p+1)) :
    let T := fun i : Fin q => b ⟨p+1+i.val,by omega⟩
    dualAt g o x e u (Fin.cons (b ⟨j.val,by omega⟩) T) =
      ((-1:ℂ)^j.val * (-1:ℂ)^p) * ((o.sign x b : ℂ) *
        u (fun i => b ⟨(j.succAbove i).val,by omega⟩)) := by
  intro T
  have h : p < M.dim := by omega
  let σ := shift h j
  let c := b.reindex σ.symm
  have hc : orthonormal g x c := reindexON hb σ
  have e₁ : (fun i : Fin p => c (Fin.cast e (Fin.castAdd (q+1) i))) =
      fun i => b ⟨(j.succAbove i).val,by omega⟩ := by
    funext i
    simp only [c,Module.Basis.reindex_apply,Equiv.symm_symm]
    exact congrArg b (shift_below h j i)
  have e₂ : (fun i : Fin (q+1) => c (Fin.cast e (Fin.natAdd p i))) =
      Fin.cons (b ⟨j.val,by omega⟩) T := by
    funext i
    simp only [c,Module.Basis.reindex_apply,Equiv.symm_symm]
    cases i using Fin.cases with
    | zero => exact congrArg b (shift_last h j)
    | succ i =>
      rw [Fin.cons_succ,show σ _ = _ from shift_above h j (Fin.cast e (Fin.natAdd p i.succ))
        (by simp)]
      exact congrArg b (Fin.ext (by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]))
  have H := dualAt_spec g o x e u c hc
  rw [e₁,e₂,← vol o hb hc,show ⇑c = ⇑b ∘ σ by funext i; simp [c],
    b.det.map_perm,Module.Basis.det_self] at H
  rw [H]
  simp only [σ,shift,map_mul,Perm.sign_symm,Fin.sign_cycleRange,Units.smul_def,
    Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
    ← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_intCast,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_neg]
  ring

lemma dualInsertSum (o : Orientation M) (b : Frame M x) (hb : orthonormal g x b)
    {p q : ℕ} (e : p+(q+1) = M.dim) (u : AllAt x) (w : Tangent M x) :
    let T := fun i : Fin q => b ⟨p+1+i.val,by omega⟩
    let V := fun i : Fin (p+1) => b ⟨i.val,by omega⟩
    (dualAt g o x e (u p)).curryLeft w T =
      ((-1:ℂ)^p * o.sign x b) * create g w u (p+1) V := by
  intro T V
  let r : Fin (p+1) → Fin M.dim := fun i => ⟨i.val,by omega⟩
  have inj : Function.Injective r := fun _ _ h => Fin.ext (congrArg (@Fin.val M.dim) h)
  let a := dualAt g o x e (u p)
  let F := fun i => (b.repr w i) • a.curryLeft (b i) T
  have eq : a.curryLeft w T = ∑ i, F i := by
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,F]
  have hz (i) (hi : i ∉ Set.range r) : F i = 0 := by
    have lt : p < i.val := by
      by_contra! h
      exact hi ⟨⟨i.val,by omega⟩,rfl⟩
    let j : Fin q := ⟨i.val-(p+1),by omega⟩
    have hT : T j = b i := congrArg b (Fin.ext (by dsimp [j]; omega))
    have ha : a (Fin.cons (b i) T) = 0 :=
      a.map_eq_zero_of_eq _ (i:=0) (j:=j.succ) (by simp [hT]) (Ne.symm (Fin.succ_ne_zero j))
    exact (congrArg (fun z => b.repr w i • z) ha).trans (smul_zero _)
  rw [show dualAt g o x e (u p) = a from rfl,eq,createEval,Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective r inj _ _ hz
  intro j
  change _ = b.repr w (r j) • dualAt g o x e (u p) (Fin.cons (b ⟨j.val,by omega⟩) T)
  rw [dualInsert g o b hb e (u p) j,coord hb,g.symm x,Complex.real_smul]
  dsimp only [V,r]
  ring

lemma dualRaise (o : Orientation M) {p q : ℕ} (e : p+(q+1) = M.dim)
    (d : p+1+q=M.dim) (u : AllAt x) (w : Tangent M x) :
    (dualAt g o x e (u p)).curryLeft w =
      ((-1:ℂ)^p) • dualAt g o x d (create g w u (p+1)) := by
  have sq : (-1:ℂ)^p * (-1)^p = 1 := by rw [← mul_pow, neg_mul_neg,one_mul,one_pow]
  have h : ((-1:ℂ)^p) • (dualAt g o x e (u p)).curryLeft w =
      dualAt g o x d (create g w u (p+1)) := by
    apply uniqueStar o d _ _ (dualAt_spec g o x d _)
    intro b hb
    have H := dualInsertSum g o b hb e u w
    dsimp only at H
    rw [_root_.smul_apply,Complex.real_smul]
    change (-1:ℂ)^p * (dualAt g o x e (u p)).curryLeft w
      (fun i => b ⟨p+1+i.val,by omega⟩) = _
    rw [H,← mul_assoc,← mul_assoc,sq,one_mul]
    rfl
  rw [← h,smul_smul,sq,one_smul]

lemma chiRaise (o : Orientation M) (k : ℕ) (u : AllAt x) (w : Tangent M x) :
    chirality g o k x (raiseOp g w u) = lowerOp w (chirality g o k x u) := by
  funext q
  by_cases hq : q < M.dim
  · let p := M.dim-(q+1)
    have e : p+(q+1)=M.dim := by dsimp [p]; omega
    have d : p+1+q=M.dim := by omega
    change chirality g o k x (raiseOp g w u) q = (chirality g o k x u (q+1)).curryLeft w
    rw [chiAt g o k _ _ d,chiAt g o k _ _ e,phase_succ]
    have eq (a : FormAt x ℂ (q+1)) (z : ℂ) :
        (z • a).curryLeft w = z • a.curryLeft w := rfl
    rw [eq,dualRaise g o e d u w,smul_smul,mul_comm ((-1 : ℂ)^p),mul_assoc]
    rfl
  · have z : lowerOp w (chirality g o k x u) q = 0 := by
      change (chirality g o k x u (q+1)).curryLeft w = 0
      rw [above (by omega : M.dim < q+1) (chirality g o k x u (q+1))]
      rfl
    rw [z]
    by_cases hq' : M.dim < q
    · exact above hq' _
    · rw [chiAt g o k _ _ (show 0+q=M.dim by omega),
        show raiseOp g w u 0 = 0 from rfl,map_zero,smul_zero]

lemma odd (o : Orientation M) (k : ℕ) (hd : M.dim = 4*k)
    (x : M) (w : Tangent M x) :
    chirality g o k x * action g x w = -(action g x w * chirality g o k x) := by
  have sq (u : AllAt x) : chirality g o k x (chirality g o k x u) = u :=
    LinearMap.congr_fun (chiSquare g o k hd x) u
  apply LinearMap.ext
  intro u
  have h := congrArg (chirality g o k x) (chiRaise g o k (chirality g o k x u) w)
  rw [sq,sq] at h
  change chirality g o k x (raiseOp g w u - lowerOp w u) =
    -(raiseOp g w (chirality g o k x u) - lowerOp w (chirality g o k x u))
  rw [map_sub,chiRaise,← h,neg_sub]

end FormBundle

namespace FormBundle
open SignatureTrace.DeRhamBundle Support.HodgeSquare
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The raising part of Clifford contraction with a connection. -/
def dPlus (g : RiemannianMetric M) (D : (total M).Connection) (s : Sec (total M)) :=
  Spin.contraction g (fun _ => raiseOp g) D s

def ExtendsD (g : RiemannianMetric M) (D : (total M).Connection) :=
  ∀ s : (total M).sections, ∀ p, DeRham (unpack s.val p) (unpack (dPlus g D s.val) (p+1))

open scoped _root_.Manifold
open TensorCalculus Transport.Native

/-- The coordinate formula for the induced connection on alternating tensors. -/
def Induced (g : RiemannianMetric M) (D : (total M).Connection) : Prop :=
  ∀ s : (total M).sections, ∀ (x : M) (u : Tangent M x) (p : ℕ) (v : Fin p → Tangent M x),
    covD D s.val x u p v =
      mvfderiv M.model (fun y => s.val y p (fun i => extend x (v i) y)) x u -
      ∑ i, s.val x p (Function.update v i (leviCivita g (extend x (v i)) x u))

lemma connectionCancel (g : RiemannianMetric M) (x : M) (p : ℕ) (a : FormAt x ℂ p)
    (v : Fin (p+1) → Tangent M x) :
    ∑ i : Fin (p+1), (-1:ℂ)^i.val *
      ∑ j, a (Function.update (i.removeNth v) j
        (leviCivita g (extend x (i.removeNth v j)) x (v i))) = 0 := by
  cases p with
  | zero => simp
  | succ p =>
    have h := DeRhamSquare.cancel (fun u w (t : Fin p → Tangent M x) =>
      a (Matrix.vecCons (leviCivita g (extend x w) x u) t))
      (fun u w t => by rw [coordinate_symmetry]) v
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← Fin.insertNth_removeNth,AlternatingMap.map_insertNth]

lemma resolveMetric (g : RiemannianMetric M) (x : M) (w : Tangent M x)
    (f : Tangent M x →ₗ[ℝ] ℂ) (z : ℂ) :
    (∑ i, ∑ j, ((gram g x (basis x))⁻¹ i j : ℂ) *
      ((z * (g.g x (basis x i) w : ℂ)) * f (basis x j))) = z * f w := by
  have ht : ((gram g x (basis x))⁻¹).transpose = (gram g x (basis x))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    exact g.symm x _ _
  rw [Finset.sum_comm]
  conv_rhs => rw [← (basis x).sum_repr w, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,Complex.real_smul,← Module.Basis.coord_apply,coord_inverse g,
    Complex.ofReal_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have H : (gram g x (basis x))⁻¹ i j = (gram g x (basis x))⁻¹ j i :=
    congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A j i) ht
  rw [H,g.symm x _ w,Complex.ofReal_mul]
  ring

def readSlot (x : M) (p : ℕ) (v : Fin p → Tangent M x) :
    (total M).fiber x →ₗ[ℂ] ℂ where
  toFun a := a p v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dPlusEval (g : RiemannianMetric M) (D : (total M).Connection) (s : Sec (total M))
    (x : M) (p : ℕ) (v : Fin (p+1) → Tangent M x) :
    unpack (dPlus g D s) (p+1) x v =
      ∑ l : Fin (p+1), (-1:ℂ)^l.val * covD D s x (v l) p (l.removeNth v) := by
  change readSlot x _ v (dPlus g D s x) = _
  simp only [dPlus,Spin.contraction,map_sum,map_smul,smul_eq_mul]
  have H (w : Tangent M x) (a : AllAt x) :
      readSlot x _ v (raiseOp g w a) = ∑ l : Fin (p+1),
        ((-1:ℂ)^l.val * (g.g x w (v l) : ℂ)) * a p (l.removeNth v) :=
    createEval g w a p v
  simp only [H,Finset.mul_sum]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  let f : Tangent M x →ₗ[ℝ] ℂ :=
    { toFun := fun u => covD D s x u p (l.removeNth v)
      map_add' := by intro u w; unfold covD; rw [map_add]; rfl
      map_smul' := by intro r u; unfold covD; rw [map_smul]; rfl }
  exact resolveMetric g x (v l) f _

lemma inducedExtends (hc : Closed M) (g : RiemannianMetric M) (D : (total M).Connection)
    (h : Induced g D) : ExtendsD g D := by
  intro s p
  obtain ⟨a,⟨ha,_⟩,_⟩ := DeRhamSquare.scalarSquare hc _ ((smooth s.val).mp s.property p)
  suffices unpack (dPlus g D s.val) (p+1) = a by rw [this]; exact ha
  funext x
  apply AlternatingMap.ext
  intro v
  rw [dPlusEval,ha.2.2]
  simp only [h s,mul_sub,Finset.sum_sub_distrib,connectionCancel,sub_zero]
  rfl

open DeRhamSquare Filter Topology
open scoped ContDiff

def tangentD (g : RiemannianMetric M) (x : M) (Y : TangentField M) (hy : DiffField x Y) :
    Tangent M x →ₗ[ℝ] Tangent M x where
  toFun := leviCivita g Y x
  map_add' u w := by
    have h := nabla_add_left g (diff_extend u) (diff_extend w) hy
    simpa only [nabla,Pi.add_apply,extend_self] using h
  map_smul' r u := by
    have h := nabla_smul_left g (f := fun _ => r) (mdifferentiableAt_const) (diff_extend u) hy
    simpa only [nabla,Pi.smul_apply',extend_self,RingHom.id_apply] using h

/-- The sum of insertions of an endomorphism in the covariant slots. -/
def insertAll (x : M) (A : Module.End ℝ (Tangent M x)) :
    ∀ {p : ℕ}, FormAt x ℂ p → FormAt x ℂ p
  | 0, _ => 0
  | _+1, a => AlternatingMap.alternatizeUncurryFin (a.curryLeft.comp A)

lemma insertAll_apply (x : M) (A : Module.End ℝ (Tangent M x)) {p : ℕ}
    (a : FormAt x ℂ p) (v : Fin p → Tangent M x) :
    insertAll x A a v = ∑ i, a (Function.update v i (A (v i))) := by
  cases p with
  | zero => simp [insertAll]
  | succ p =>
    rw [insertAll,AlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.insertNth_removeNth,AlternatingMap.map_insertNth]
    rfl

def raw (g : RiemannianMetric M) (s : Sec (total M)) (x : M) (u : Tangent M x)
    (p : ℕ) (v : Fin p → Tangent M x) : ℂ :=
  mvfderiv M.model (fun y => s y p (fun i => extend x (v i) y)) x u -
    ∑ i, s x p (Function.update v i (leviCivita g (extend x (v i)) x u))

def derivAt (g : RiemannianMetric M) (s : (total M).sections) (x : M) (u : Tangent M x)
    (p : ℕ) : FormAt x ℂ p :=
  (scalarCalc M ℂ).first scalar_homogeneous (α := unpack s.val p)
    ((smooth s.val).mp s.property p) x u -
  insertAll x (tangentD g x (extend x u) (diff_extend u)) (s.val x p)

lemma derivAt_apply (g : RiemannianMetric M) (s : (total M).sections) (x : M)
    (u : Tangent M x) (p : ℕ) (v : Fin p → Tangent M x) :
    derivAt g s x u p v = raw g s.val x u p v := by
  unfold derivAt raw
  rw [_root_.sub_apply,insertAll_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordinate_symmetry]
  rfl

abbrev DerivSpace (x : M) :=
  Tangent M x →ₗ[ℝ] (RestrictScalars ℝ ℂ ((total M).fiber x))

def globalD (g : RiemannianMetric M) (s : (total M).sections) (x : M) : DerivSpace x where
  toFun := derivAt g s x
  map_add' u w := by
    change derivAt g s x (u+w) = derivAt g s x u + derivAt g s x w
    funext p
    apply AlternatingMap.ext
    intro v
    simp only [Pi.add_apply,_root_.add_apply,derivAt_apply,raw,map_add]
    have h (i : Fin p) : leviCivita g (extend x (v i)) x (u+w) =
        leviCivita g (extend x (v i)) x u + leviCivita g (extend x (v i)) x w :=
      map_add (tangentD g x _ (diff_extend (v i))) u w
    simp only [h,AlternatingMap.map_update_add,Finset.sum_add_distrib]
    abel
  map_smul' r u := by
    change derivAt g s x (r • u) = r • derivAt g s x u
    funext p
    apply AlternatingMap.ext
    intro v
    simp only [Pi.smul_apply,_root_.smul_apply,derivAt_apply,raw,map_smul]
    have h (i : Fin p) : leviCivita g (extend x (v i)) x (r • u) =
        r • leviCivita g (extend x (v i)) x u :=
      map_smul (tangentD g x _ (diff_extend (v i))) r u
    simp only [h,AlternatingMap.map_update_smul,smul_sub,Finset.smul_sum]

def inducedD (g : RiemannianMetric M) (s : Sec (total M)) (x : M) : DerivSpace x := by
  classical
  exact if h : ∃ t : (total M).sections, ∀ᶠ y in 𝓝 x, t.val y = s y then globalD g h.choose x else 0

lemma inducedEval (g : RiemannianMetric M) {U : Set M} (ho : IsOpen U)
    {s : Sec (total M)} (hs : (total M).SectionOn U s) {x : M} (hx : x ∈ U)
    (u : Tangent M x) (p : ℕ) (v : Fin p → Tangent M x) :
    @id ((total M).fiber x) (inducedD g s x u) p v = raw g s x u p v := by
  have h : ∃ t : (total M).sections, ∀ᶠ y in 𝓝 x, t.val y = s y := ParallelFrames.globalGerm ho hx hs
  unfold inducedD
  rw [dif_pos h]
  change derivAt g h.choose x u p v = _
  rw [derivAt_apply]
  have e : (fun y => h.choose.val y p (fun i => extend x (v i) y)) =ᶠ[𝓝 x]
      (fun y => s y p (fun i => extend x (v i) y)) :=
    h.choose_spec.mono fun y hy => by simp only [hy]
  unfold raw
  rw [mem_of_mem_nhds h.choose_spec]
  congr 1
  exact DFunLike.congr_fun (e.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℂ))) u

lemma inducedFields (g : RiemannianMetric M) {U : Set M} (ho : IsOpen U)
    {s : Sec (total M)} (hs : (total M).SectionOn U s) {x : M} (hx : x ∈ U)
    (u : Tangent M x) (p : ℕ) (Y : Fin p → TangentField M)
    (hy : ∀ i, VectorFieldOn M U (Y i)) :
    @id ((total M).fiber x) (inducedD g s x u) p (fun i => Y i x) =
      mvfderiv M.model (fun y => s y p (fun i => Y i y)) x u -
      ∑ i, s x p (Function.update (fun j => Y j x) i (leviCivita g (Y i) x u)) := by
  obtain ⟨t,ht⟩ := ParallelFrames.globalGerm ho hx hs
  have eq := mem_of_mem_nhds ht
  have et : inducedD g s x u = inducedD g t.val x u := by
    change @id ((total M).fiber x) (inducedD g s x u) = @id ((total M).fiber x) (inducedD g t.val x u)
    funext q
    apply AlternatingMap.ext
    intro v
    rw [inducedEval g ho hs hx,inducedEval g isOpen_univ t.property (Set.mem_univ x)]
    have H : (fun y => t.val y q (fun i => extend x (v i) y)) =ᶠ[𝓝 x]
        (fun y => s y q (fun i => extend x (v i) y)) :=
      ht.mono fun y hy => by simp only [hy]
    unfold raw
    rw [eq]
    congr 1
    exact (DFunLike.congr_fun (H.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℂ))) u).symm
  have E : (fun y => t.val y p (fun i => Y i y)) =ᶠ[𝓝 x]
      (fun y => s y p (fun i => Y i y)) := ht.mono fun y hy => by simp only [hy]
  have ed : mvfderiv M.model (fun y => t.val y p (fun i => Y i y)) x u =
      mvfderiv M.model (fun y => s y p (fun i => Y i y)) x u :=
    DFunLike.congr_fun (E.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℂ))) u
  rw [et,inducedEval g isOpen_univ t.property (Set.mem_univ x),← ed,← eq]
  have h := (scalarCalc M ℂ).chain scalar_product ho hx (α := unpack t.val p)
    ((smooth t.val).mp t.property p) Y hy u
  change mvfderiv M.model (fun y => t.val y p (fun i => Y i y)) x u =
    mvfderiv M.model (fun y => t.val y p (fun i => extend x (Y i x) y)) x u +
    ∑ i, t.val x p (Function.update (fun j => Y j x) i (delta x u (Y i))) at h
  have he (i : Fin p) : leviCivita g (Y i) x u =
      delta x u (Y i) + leviCivita g (extend x (Y i x)) x u := by
    have H := torsionFree M g _ (ho.inter (isOpen_extChartAt_source x)) (extend x u) (Y i)
      ((extend_smooth x u).mono Set.inter_subset_right) ((hy i).mono Set.inter_subset_left)
      x ⟨hx,mem_extChartAt_source x⟩
    simp only [nabla,extend_self] at H
    rw [coordinate_symmetry]
    exact (sub_eq_iff_eq_add.mp H)
  unfold raw
  rw [h]
  simp only [he,AlternatingMap.map_update_add,Finset.sum_add_distrib]
  abel

lemma inducedSmooth (g : RiemannianMetric M) (U : Set M) (ho : IsOpen U)
    (s : Sec (total M)) (X : TangentField M) (hs : (total M).SectionOn U s)
    (hX : VectorFieldOn M U X) :
    (total M).SectionOn U (fun x => inducedD g s x (X x)) := by
  apply (sectionOn _).mpr
  intro p
  apply (sectionOn_iff ho _).mpr
  intro V hv hsub Y hy
  have he := (sectionOn_iff ho _).mp ((sectionOn s).mp hs p) V hv hsub
  have hb := dir_smooth hv (he Y hy) (hX.mono hsub)
  have ht (i : Fin p) : ScalarOn M V (fun y =>
      s y p (Function.update (fun j => Y j y) i (leviCivita g (Y i) y (X y)))) := by
    apply (he (Function.update Y i (nabla g X (Y i))) (by
      intro j
      by_cases h : j = i
      · subst j; rw [Function.update_self]; exact nabla_smooth g hv (hX.mono hsub) (hy i)
      · rw [Function.update_of_ne h]; exact hy j)).congr
    intro y _
    change s y p _ = s y p _
    congr 1
    funext j
    by_cases h : j = i <;> simp [h,nabla]
  intro x hx
  have H := (hb.contMDiffAt (hv.mem_nhds hx)).sub (ContMDiffAt.sum (t := Finset.univ)
    fun i _ => (ht i).contMDiffAt (hv.mem_nhds hx))
  apply H.contMDiffWithinAt.congr
  · intro y hyV
    exact inducedFields g hv (s := s) (fun a i => (hs a i).mono
      fun _ h => ⟨hsub h.1,h.2⟩) hyV (X y) p Y hy
  · exact inducedFields g hv (s := s) (fun a i => (hs a i).mono
      fun _ h => ⟨hsub h.1,h.2⟩) hx (X x) p Y hy

open ChernLocalFrames in
lemma frozenDiff {U : Set M} (ho : IsOpen U) {s : Sec (total M)}
    (hs : (total M).SectionOn U s) {x : M} (hx : x ∈ U)
    (p : ℕ) (v : Fin p → Tangent M x) :
    CD x (fun y => s y p (fun i => extend x (v i) y)) :=
  cdOf (ho.inter (isOpen_extChartAt_source x)) ⟨hx,mem_extChartAt_source x⟩
    ((sectionOn_iff ho _).mp ((sectionOn s).mp hs p) _ (ho.inter (isOpen_extChartAt_source x))
      Set.inter_subset_left _ (fun i => (extend_smooth x (v i)).mono Set.inter_subset_right))

open ChernLocalFrames in
def connection (g : RiemannianMetric M) : (total M).Connection where
  D := inducedD g
  smooth := inducedSmooth g
  locality := by
    intro U ho s t hs ht he x hx
    apply LinearMap.ext
    intro u
    change @id ((total M).fiber x) (inducedD g s x u) = @id ((total M).fiber x) (inducedD g t x u)
    funext p
    apply AlternatingMap.ext
    intro v
    rw [inducedEval g ho hs hx, inducedEval g ho ht hx]
    have e : (fun y => s y p (fun i => extend x (v i) y)) =ᶠ[𝓝 x]
        (fun y => t y p (fun i => extend x (v i) y)) := by
      filter_upwards [ho.mem_nhds hx] with y hy using by simp only [he y hy]
    unfold raw
    rw [he x hx]
    congr 1
    exact DFunLike.congr_fun (e.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℂ))) u
  add := by
    intro U ho s t hs ht x hx
    have ha : (total M).SectionOn U (fun y => s y + t y) := by
      intro a i
      simp only [map_add,Pi.add_apply]
      exact (hs a i).add (ht a i)
    apply LinearMap.ext
    intro u
    change @id ((total M).fiber x) (inducedD g (fun y => s y + t y) x u) =
      @id ((total M).fiber x) (inducedD g s x u) + @id ((total M).fiber x) (inducedD g t x u)
    funext p
    apply AlternatingMap.ext
    intro v
    rw [Pi.add_apply,_root_.add_apply,inducedEval g ho ha hx,inducedEval g ho hs hx,
      inducedEval g ho ht hx]
    have H := cadd (frozenDiff ho hs hx p v) (frozenDiff ho ht hx p v) u
    simp only [raw,Pi.add_apply,_root_.add_apply,Finset.sum_add_distrib]
    simp only [show ∀ f : M → ℂ, mvfderiv M.model f x u = diff f x u from fun _ => rfl,H]
    abel
  leibniz := by
    intro U ho f s hf hs x hx u
    have ha : (total M).SectionOn U (fun y => f y • s y) := by
      intro a i y hy
      simp only [map_smul,Pi.smul_apply,smul_eq_mul]
      exact (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp y
        (hf.contMDiffAt (ho.mem_nhds hy.1))).clm_apply
        ((hs a i).contMDiffAt ((ho.inter ((total M).opened a)).mem_nhds hy))).contMDiffWithinAt
    change @id ((total M).fiber x) (inducedD g (fun y => f y • s y) x u) =
      (diff f x u) • s x + f x • @id ((total M).fiber x) (inducedD g s x u)
    funext p
    apply AlternatingMap.ext
    intro v
    rw [Pi.add_apply,_root_.add_apply,Pi.smul_apply,Pi.smul_apply,_root_.smul_apply,
      _root_.smul_apply,inducedEval g ho ha hx,inducedEval g ho hs hx]
    have H := cmul (cdOf ho hx hf) (frozenDiff ho hs hx p v) u
    simp only [extend_self] at H
    simp only [raw,Pi.smul_apply,_root_.smul_apply,smul_eq_mul,← Finset.mul_sum]
    simp only [show ∀ f : M → ℂ, mvfderiv M.model f x u = diff f x u from fun _ => rfl,H]
    ring

lemma connectionInduced (g : RiemannianMetric M) : Induced g (connection g) :=
  fun s x u p v => inducedEval g isOpen_univ s.property (Set.mem_univ x) u p v

variable (g : RiemannianMetric M)

lemma lowerDeriv {U : Set M} (ho : IsOpen U) {X : TangentField M} {s : Sec (total M)}
    (hX : VectorFieldOn M U X) (hs : (total M).SectionOn U s) {x : M} (hx : x ∈ U)
    (u : Tangent M x) :
    covD (connection g) (fun y => lowerOp (X y) (s y)) x u =
      lowerOp (leviCivita g X x u) (s x) + lowerOp (X x) (covD (connection g) s x u) := by
  funext p
  apply AlternatingMap.ext
  intro v
  let Y : Fin (p+1) → TangentField M := Fin.cons X (fun j => extend x (v j))
  have hy (i) : VectorFieldOn M (U ∩ (extChartAt M.model x).source) (Y i) := by
    cases i using Fin.cases
    · exact hX.mono Set.inter_subset_left
    · exact (extend_smooth x _).mono Set.inter_subset_right
  have e (y : M) : (fun i => Y i y) = Fin.cons (X y) (fun j => extend x (v j) y) := by
    funext i
    cases i using Fin.cases <;> rfl
  have H := inducedFields g (ho.inter (isOpen_extChartAt_source x)) (s := s)
    (fun a i => (hs a i).mono fun _ h => ⟨h.1.1,h.2⟩) ⟨hx,mem_extChartAt_source x⟩ u _ Y hy
  simp only [e,extend_self,Fin.sum_univ_succ,Fin.update_cons_zero,← Fin.cons_update,
    Y,Fin.cons_zero,Fin.cons_succ] at H
  have h := inducedEval g ho (lowerSmooth U ho X s hX hs) hx u p v
  unfold raw at h
  change _ = s x (p+1) (Fin.cons (leviCivita g X x u) v) +
    @id ((total M).fiber x) (inducedD g s x u) (p+1) (Fin.cons (X x) v)
  rw [H]
  exact h.trans (by
    change mvfderiv M.model (fun y => s y (p+1) (Fin.cons (X y) (fun j => extend x (v j) y))) x u - ∑ i, s x (p+1) (Fin.cons (X x) (Function.update v i
      (leviCivita g (extend x (v i)) x u))) = _
    abel)

lemma testSection (E : SmoothBundle M ℂ) (x : M) (w : E.fiber x) :
    ∃ t : E.Section, t.val x = w := by
  let s : Sec E := fun y => (E.coord x y).symm (E.coord x x w)
  have hs : E.SectionOn (E.patch x) s :=
    fun a i => (E.transition a x _ i).mono fun _ h => ⟨h.2,h.1⟩
  obtain ⟨t,ht⟩ := ParallelFrames.globalGerm (E.opened x) (E.covers x) hs
  exact ⟨t,(mem_of_mem_nhds ht).trans ((E.coord x x).symm_apply_apply w)⟩

lemma raiseDeriv (b : ∀ y : M, Frame M y) (hb : ∀ y, orthonormal g y (b y))
    (hu : Spin.Unitary (metric g b hb) (connection g))
    {U : Set M} (ho : IsOpen U) {X : TangentField M} {s : Sec (total M)}
    (hX : VectorFieldOn M U X) (hs : (total M).SectionOn U s) {x : M} (hx : x ∈ U)
    (u : Tangent M x) :
    covD (connection g) (fun y => raiseOp g (X y) (s y)) x u =
      raiseOp g (leviCivita g X x u) (s x) + raiseOp g (X x) (covD (connection g) s x u) := by
  let h := metric g b hb
  suffices ∀ a c : (total M).fiber x, (∀ t : (total M).Section, h.h x a (t.val x) =
      h.h x c (t.val x)) → a = c by
    apply this
    intro t
    have ht : (total M).SectionOn U t.val :=
      fun a i => (t.property a i).mono fun _ e => ⟨Set.mem_univ _,e.2⟩
    have H := hu U ho _ _ (raiseSmooth g U ho X s hX hs) ht x hx u
    have K := hu U ho _ _ hs (lowerSmooth U ho X t.val hX ht) x hx u
    have add (a c d : (total M).fiber x) : h.h x a (c+d) = h.h x a c + h.h x a d := by
      rw [h.hermitian,h.add,star_add,← h.hermitian,← h.hermitian]
    simp only [adjoint g b hb] at H
    rw [lowerDeriv g ho hX ht hx,add] at K
    rw [h.add,adjoint g b hb,adjoint g b hb]
    exact add_right_cancel ((H.symm.trans K).trans (by abel))
  intro a c H
  by_contra ne
  obtain ⟨t,ht⟩ := testSection (total M) x (a-c)
  have eq := H t
  rw [ht] at eq
  have z : h.h x (a-c) (a-c) = 0 := by
    rw [show a-c = a + (-1:ℂ) • c by simp [sub_eq_add_neg],h.add,h.linear,neg_one_mul,
      ← sub_eq_add_neg,sub_eq_zero]
    simpa [sub_eq_add_neg] using eq
  have hh := h.positive x _ (sub_ne_zero.mpr ne)
  rw [z,map_zero] at hh
  exact lt_irrefl _ hh

lemma actionDeriv (b : ∀ y : M, Frame M y) (hb : ∀ y, orthonormal g y (b y))
    (hu : Spin.Unitary (metric g b hb) (connection g))
    (U : Set M) (ho : IsOpen U) (X : TangentField M) (s : Sec (total M))
    (hX : VectorFieldOn M U X) (hs : (total M).SectionOn U s) (x : M) (hx : x ∈ U)
    (u : Tangent M x) :
    covD (connection g) (fun y => action g y (X y) (s y)) x u =
      action g x (leviCivita g X x u) (s x) + action g x (X x) (covD (connection g) s x u) := by
  have H := (connection g).add U ho _ _ (actionSmooth g U ho X s hX hs)
    (lowerSmooth U ho X s hX hs) x hx
  have eq (y : M) : action g y (X y) (s y) + lowerOp (X y) (s y) = raiseOp g (X y) (s y) :=
    sub_add_cancel _ _
  simp only [eq] at H
  have hh : covD (connection g) (fun y => raiseOp g (X y) (s y)) x u =
      covD (connection g) (fun y => action g y (X y) (s y)) x u +
      covD (connection g) (fun y => lowerOp (X y) (s y)) x u := LinearMap.congr_fun H u
  rw [lowerDeriv g ho hX hs hx,raiseDeriv g b hb hu ho hX hs hx] at hh
  rw [eq_sub_iff_add_eq.mpr hh.symm]
  simp only [action,LinearMap.sub_apply]
  abel

section Unitary
open ScalarAdjoint Support.HodgeAdjoint ChernLocalFrames
open scoped ComplexConjugate
variable (b : ∀ y : M, Frame M y) (hb : ∀ y, orthonormal g y (b y))

def pairAt (x : M) (p : ℕ) (s t : AllAt x) := sumPair x (b x) (s p) (t p)

lemma pairAdd (x : M) (p : ℕ) (a c d : AllAt x) :
    pairAt b x p (a+c) d = pairAt b x p a d + pairAt b x p c d ∧
    pairAt b x p d (a+c) = pairAt b x p d a + pairAt b x p d c := by
  simp [pairAt,sumPair,add_mul,mul_add,Finset.sum_add_distrib]

  
lemma pairStep (x : M) (p : ℕ) (s t : AllAt x) {c : Frame M x}
    (hc : orthonormal g x c) (hb : orthonormal g x (b x)) :
    pairAt b x (p+1) s t = ∑ i, pairAt b x p (lowerOp (c i) s) (lowerOp (c i) t) := by
  classical
  have eq (q : ℕ) (a d : AllAt x) :
      pairAt b x q a d = sumPair x c (a q) (d q) := by
    let A : ScalarForm M ℂ q := fun y => if h : x = y then h ▸ a q else 0
    let B : ScalarForm M ℂ q := fun y => if h : x = y then h ▸ d q else 0
    have H : sumPair x (b x) (A x) (B x) = sumPair x c (A x) (B x) :=
      frameInvariant (q := q) (lineMetric M) A B hb hc
    simpa only [pairAt,A,B,dif_pos rfl] using H
  simp_rw [eq]
  unfold sumPair
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (p+1) => Fin M.dim)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
  have h : c ∘ Fin.cons i v = Fin.cons (c i) (c ∘ v) := by
    funext j
    cases j using Fin.cases <;> rfl
  change s (p+1) (c ∘ Fin.cons i v) * conj (t (p+1) (c ∘ Fin.cons i v)) = _
  rw [h]
  rfl

lemma pairSkew (x : M) (p : ℕ) (s t : AllAt x) {c : Frame M x}
    (hc : orthonormal g x c) (A : Fin M.dim → Tangent M x)
    (ha : ∀ i j, g.g x (A i) (c j) + g.g x (c i) (A j) = 0) :
    (∑ i, pairAt b x p (lowerOp (A i) s) (lowerOp (c i) t)) +
    (∑ i, pairAt b x p (lowerOp (c i) s) (lowerOp (A i) t)) = 0 := by
  have ex (w : Tangent M x) (u : AllAt x) (v : Fin p → Tangent M x) :
      lowerOp w u p v = ∑ j, (g.g x (c j) w : ℂ) * lowerOp (c j) u p v := by
    change (u (p+1)).curryLeft w v = _
    conv_lhs => rw [← c.sum_repr w]
    rw [map_sum,_root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,_root_.smul_apply,coord hc,Complex.real_smul]
    rfl
  unfold pairAt sumPair
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i v =>
    lowerOp (c i) s p (b x ∘ v) * conj (lowerOp (A i) t p (b x ∘ v))),← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  have exA (i) := ex (A i)
  simp only [exA,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [g.symm x (c j) (A i),eq_neg_of_add_eq_zero_left (ha i j),Complex.ofReal_neg]
  ring

lemma frameSkew {V : Set M} (ho : IsOpen V) {x : M} (hx : x ∈ V)
    (c : ∀ y : M, Frame M y) (hs : FrameOn M V c)
    (hc : ∀ y ∈ V, orthonormal g y (c y)) (u : Tangent M x) (i j : Fin M.dim) :
    g.g x (leviCivita g (fun y => c y i) x u) (c x j) +
      g.g x (c x i) (leviCivita g (fun y => c y j) x u) = 0 := by
  have H := TensorCalculus.compatible M g _ (ho.inter (isOpen_extChartAt_source x))
    (extend x u) _ _ ((extend_smooth x u).mono Set.inter_subset_right)
    ((hs i).mono Set.inter_subset_left) ((hs j).mono Set.inter_subset_left)
    x ⟨hx,mem_extChartAt_source x⟩
  have e : (fun y => g.g y (c y i) (c y j)) =ᶠ[𝓝 x] (fun _ => if i=j then 1 else 0) :=
    by filter_upwards [ho.mem_nhds hx] with y hy using on_iff.mp (hc y hy) i j
  simp only [nabla,extend_self,d,e.mfderiv_eq,mfderiv_const] at H
  exact H.symm

include hb in
lemma pairDiff {U : Set M} (ho : IsOpen U) {s t : Sec (total M)}
    (hs : (total M).SectionOn U s) (ht : (total M).SectionOn U t)
    {x : M} (hx : x ∈ U) (p : ℕ) :
    CD x (fun y => pairAt b y p (s y) (t y)) :=
  cdOf ho hx (smoothSum g b hb ho ((sectionOn s).mp hs p) ((sectionOn t).mp ht p))

include hb in
lemma pairDeriv (p : ℕ) {U : Set M} (ho : IsOpen U) {s t : Sec (total M)}
    (hs : (total M).SectionOn U s) (ht : (total M).SectionOn U t)
    {x : M} (hx : x ∈ U) (u : Tangent M x) :
    diff (fun y => pairAt b y p (s y) (t y)) x u =
      pairAt b x p (covD (connection g) s x u) (t x) +
      pairAt b x p (s x) (covD (connection g) t x u) := by
  induction p generalizing U s t with
  | zero =>
    let v : Fin 0 → Tangent M x := Fin.elim0
    let f := fun y => s y 0 (fun i => extend x (v i) y)
    let a := fun y => t y 0 (fun i => extend x (v i) y)
    let C := Complex.conjCLE.toContinuousLinearMap
    have hf : CD x f := frozenDiff ho hs hx 0 v
    have ha : CD x a := frozenDiff ho ht hx 0 v
    have hc : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) C (a x) :=
      (C.contMDiff (n := ∞) _).mdifferentiableAt (by simp)
    have h : diff (C ∘ a) x u = C (diff a x u) := by
      unfold diff
      rw [mfderiv_comp x hc ha,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
      rfl
    have e (y : M) (r w : AllAt y) :
        pairAt b y 0 r w = r 0 (fun i => extend x (v i) y) *
          C (w 0 (fun i => extend x (v i) y)) := by
      unfold pairAt sumPair
      rw [Fintype.sum_unique,show b y ∘ (default : Fin 0 → Fin M.dim) =
        (fun i => extend x (v i) y) from Subsingleton.elim _ _]
      rfl
    simp only [e,extend_self]
    have H (r : Sec (total M)) (hr : (total M).SectionOn U r) :
        covD (connection g) r x u 0 v =
        diff (fun y => r y 0 (fun i => extend x (v i) y)) x u := by
      have hh := inducedEval g ho hr hx u 0 v
      simp only [raw,Finset.univ_eq_empty,Finset.sum_empty,sub_zero] at hh
      exact hh
    rw [H s hs,H t ht]
    have h' := cmul hf (hc.comp x ha) u
    rw [h] at h'
    simpa only [Function.comp_apply,f,a,extend_self] using h'
  | succ p ih =>
    obtain ⟨V,hv,hxv,c,hsC,hc⟩ := localFrameON g x
    let W := U ∩ V
    have hw : IsOpen W := ho.inter hv
    have hxw : x ∈ W := ⟨hx,hxv⟩
    let X := fun i (y : M) => c y i
    let L := fun i (r : Sec (total M)) (y : M) => lowerOp (X i y) (r y)
    have hl (i) (r : Sec (total M)) (hr : (total M).SectionOn U r) :
        (total M).SectionOn W (L i r) :=
      lowerSmooth W hw _ _ ((hsC i).mono Set.inter_subset_right)
        (fun a j => (hr a j).mono fun _ h => ⟨h.1.1,h.2⟩)
    let F := fun i (y : M) => pairAt b y p (L i s y) (L i t y)
    have e : (fun y => pairAt b y (p+1) (s y) (t y)) =ᶠ[𝓝 x] (fun y => ∑ i, F i y) := by
      filter_upwards [hv.mem_nhds hxv] with y hy using pairStep g b y p _ _ (hc y hy) (hb y)
    unfold diff
    rw [e.mfderiv_eq]
    have hD (i) (r : Sec (total M)) (hr : (total M).SectionOn U r) :
        covD (connection g) (L i r) x u = lowerOp (leviCivita g (X i) x u) (r x) +
          lowerOp (c x i) (covD (connection g) r x u) :=
      lowerDeriv g hw ((hsC i).mono Set.inter_subset_right)
        (fun a j => (hr a j).mono fun _ h => ⟨h.1.1,h.2⟩) hxw u
    have hF (i) : diff (F i) x u =
        pairAt b x p (covD (connection g) (L i s) x u) (L i t x) +
        pairAt b x p (L i s x) (covD (connection g) (L i t) x u) :=
      ih hw (hl i s hs) (hl i t ht) hxw
    refine (csum Finset.univ F (fun i => pairDiff g b hb hw (hl i s hs) (hl i t ht) hxw p) u).trans ?_
    rw [pairStep g b x p _ _ (hc x hxv) (hb x),pairStep g b x p _ _ (hc x hxv) (hb x)]
    simp only [hF,hD _ s hs,hD _ t ht,(fun a c d => (pairAdd b x p a c d).1),(fun a c d => (pairAdd b x p a c d).2),
      Finset.sum_add_distrib]
    have hz := pairSkew g b x p (s x) (t x) (hc x hxv)
      (fun i => leviCivita g (X i) x u) (frameSkew g hv hxv c hsC hc u)
    dsimp only [L,X] at *
    rw [add_add_add_comm,hz,zero_add]


lemma unitary : Spin.Unitary (metric g b hb) (connection g) := by
  intro U ho s t hs ht x hx u
  let z := fun i : Fin (M.dim+1) => (i.val.factorial : ℂ)⁻¹
  let F := fun (i : Fin (M.dim+1)) (y : M) => pairAt b y i.val (s y) (t y)
  have hf (i) : CD x (F i) := pairDiff g b hb ho hs ht hx i.val
  have hz (i) : CD x (fun _ => z i) := mdifferentiableAt_const
  have hd (i) : CD x (fun y => z i * F i y) := ((hz i).hasMFDerivAt.mul'
    (hf i).hasMFDerivAt).mdifferentiableAt
  refine (csum Finset.univ _ hd u).trans ?_
  change _ = (∑ i, z i * pairAt b x i.val (covD (connection g) s x u) (t x)) +
    ∑ i, z i * pairAt b x i.val (s x) (covD (connection g) t x u)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cmul (hz i) (hf i),show diff (fun _ => z i) x u = 0 by unfold diff; rw [mfderiv_const]; rfl,
    zero_mul,zero_add,← mul_add]
  exact congrArg (z i * ·) (pairDeriv g b hb i.val ho hs ht hx u)
end Unitary

section Parallel
open Support.HodgeAdjoint ChernLocalFrames
variable (o : Orientation M) (k : ℕ)

lemma chiZero (x : M) (s : AllAt x) (c : Frame M x) (hc : orthonormal g x c)
    (w : Fin 0 → Tangent M x) :
    chirality g o k x s 0 w = (Complex.I^(2*k) * phase M.dim * (o.sign x c : ℂ)) *
      s M.dim c := by
  rw [chiAt g o k x s (Nat.add_zero M.dim),_root_.smul_apply,smul_eq_mul]
  have H := dualAt_spec g o x (Nat.add_zero M.dim) (s M.dim) c hc
  rw [Subsingleton.elim w (fun j => c (Fin.cast (Nat.add_zero M.dim) (Fin.natAdd M.dim j))),
    H,Complex.real_smul,← mul_assoc]
  congr 2

lemma topSlot {x : M} (c : Frame M x) (hc : orthonormal g x c)
    (a : FormAt x ℂ M.dim) (i : Fin M.dim) (w : Tangent M x) (h : g.g x (c i) w = 0) :
    a (Function.update (⇑c) i w) = 0 := by
  rw [← c.sum_repr w,a.map_update_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [a.map_update_smul,coord hc]
  by_cases e : i = j
  · subst j; rw [h,zero_smul]
  · rw [a.map_update_self _ e,smul_zero]

lemma parallelZero {U : Set M} (ho : IsOpen U) {s : Sec (total M)}
    (hs : (total M).SectionOn U s) {x : M} (hx : x ∈ U) (u : Tangent M x) :
    covD (connection g) (fun y => chirality g o k y (s y)) x u 0 =
      chirality g o k x (covD (connection g) s x u) 0 := by
  obtain ⟨V,hv,hxv,c,hsC,hc⟩ := localFrameON g x
  have hn := ((o.continuous V hv c hsC).continuousAt (hv.mem_nhds hxv)).eventually_ne
    (show o.sign x (c x) ≠ -o.sign x (c x) by
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (o.unit x (c x)) with h|h <;> norm_num [h])
  let W := U ∩ V
  have hw : IsOpen W := ho.inter hv
  have hxw : x ∈ W := ⟨hx,hxv⟩
  let Y := fun i (y : M) => c y i
  have hy : ∀ i, VectorFieldOn M W (Y i) := fun i => (hsC i).mono Set.inter_subset_right
  have H := inducedFields g hw (s := s) (fun a i => (hs a i).mono fun _ h => ⟨h.1.1,h.2⟩)
    hxw u M.dim Y hy
  have hz (i) : s x M.dim (Function.update (fun j => Y j x) i (leviCivita g (Y i) x u)) = 0 := by
    apply topSlot g (c x) (hc x hxv)
    have he := frameSkew g hv hxv c hsC hc u i i
    rw [g.symm x _ (c x i)] at he
    exact (add_self_eq_zero.mp he)
  rw [Finset.sum_eq_zero (fun i _ => hz i),sub_zero] at H
  let f := fun y => s y M.dim (c y)
  have hf : CD x f := cdOf hw hxw ((sectionOn_iff ho _).mp ((sectionOn s).mp hs M.dim)
    W hw Set.inter_subset_left Y hy)
  let z := Complex.I^(2*k) * phase M.dim * (o.sign x (c x) : ℂ)
  apply AlternatingMap.ext
  intro v
  have e : (fun y => chirality g o k y (s y) 0 (fun i => extend x (v i) y)) =ᶠ[𝓝 x]
      (fun y => z * f y) := by
    filter_upwards [hv.mem_nhds hxv,hn] with y hy hn'
    change o.sign y (c y) ≠ -o.sign x (c x) at hn'
    have eq := (abs_eq_abs.mp ((o.unit y (c y)).trans (o.unit x (c x)).symm)).resolve_right hn'
    rw [chiZero g o k y _ (c y) (hc y hy),eq]
  have K := inducedEval g ho (chiSmooth g o k U ho s hs) hx u 0 v
  simp only [raw,Finset.univ_eq_empty,Finset.sum_empty,sub_zero] at K
  refine K.trans ?_
  rw [chiZero g o k x _ (c x) (hc x hxv)]
  change diff (fun y => chirality g o k y (s y) 0 (fun i => extend x (v i) y)) x u = z * @id ((total M).fiber x) (inducedD g s x u) M.dim (c x)
  have hd : diff (fun y => chirality g o k y (s y) 0 (fun i => extend x (v i) y)) x u =
      diff (fun y => z * f y) x u := DFunLike.congr_fun (e.mfderiv_eq (I := M.model)
        (I' := 𝓘(ℝ,ℂ))) u
  change @id ((total M).fiber x) (inducedD g s x u) M.dim (c x) = diff f x u at H
  rw [hd,H,cmul (f := fun _ => z) mdifferentiableAt_const hf,
    show diff (fun _ => z) x u = 0 by unfold diff; rw [mfderiv_const]; rfl,zero_mul,zero_add]

/-- Differentiate the identity exchanging exterior multiplication and
contraction. Testing the output with a first vector reduces its degree. -/
lemma parallelChi (b : ∀ y : M, Frame M y) (hb : ∀ y, orthonormal g y (b y))
    (U : Set M) (ho : IsOpen U) (s : Sec (total M)) (hs : (total M).SectionOn U s)
    (x : M) (hx : x ∈ U) (u : Tangent M x) :
    covD (connection g) (fun y => chirality g o k y (s y)) x u =
      chirality g o k x (covD (connection g) s x u) := by
  funext p
  induction p generalizing U s with
  | zero => exact parallelZero g o k ho hs hx u
  | succ p ih =>
    apply AlternatingMap.ext
    intro v
    let X := extend x (v 0)
    let W := U ∩ (extChartAt M.model x).source
    have hw : IsOpen W := ho.inter (isOpen_extChartAt_source x)
    have hxw : x ∈ W := ⟨hx,mem_extChartAt_source x⟩
    have hX : VectorFieldOn M W X := (extend_smooth x _).mono Set.inter_subset_right
    have hs' : (total M).SectionOn W s :=
      fun a i => (hs a i).mono fun _ h => ⟨h.1.1,h.2⟩
    have H := ih W hw _ (raiseSmooth g W hw X s hX hs') hxw
    have e : (fun y => chirality g o k y (raiseOp g (X y) (s y))) =
        (fun y => lowerOp (X y) (chirality g o k y (s y))) :=
      funext fun y => chiRaise g o k _ _
    rw [e, lowerDeriv g hw hX (chiSmooth g o k W hw s hs') hxw,
      raiseDeriv g b hb (unitary g b hb) hw hX hs' hxw, map_add, chiRaise, chiRaise,
      Pi.add_apply,Pi.add_apply] at H
    have h := DFunLike.congr_fun (add_left_cancel H) (Fin.tail v)
    change covD (connection g) (fun y => chirality g o k y (s y)) x u (p+1)
      (Fin.cons (X x) (Fin.tail v)) =
      chirality g o k x (covD (connection g) s x u) (p+1) (Fin.cons (X x) (Fin.tail v)) at h
    rwa [show X x = v 0 from extend_self x _,Fin.cons_self_tail] at h

end Parallel

def cliffordBundle (hc : Closed M) (b : ∀ y : M, Frame M y)
    (hb : ∀ y, orthonormal g y (b y)) (hu : Spin.Unitary (metric g b hb) (connection g)) :
    Spin.CliffordModule g (total M) where
  closed := hc
  h := metric g b hb
  D := connection g
  unitary := hu
  c := action g
  smooth := actionSmooth g
  clifford := clifford g
  skew := skew g b hb
  compatible := actionDeriv g b hb hu

lemma dPlusZero (g : RiemannianMetric M) (D : (total M).Connection) (s : Sec (total M)) :
    unpack (dPlus g D s) 0 = 0 := by
  funext x
  let π : (total M).fiber x →ₗ[ℂ] FormAt x ℂ 0 :=
    (LinearMap.proj 0 : AllAt x →ₗ[ℂ] FormAt x ℂ 0)
  change π (dPlus g D s x) = 0
  simp only [dPlus, Spin.contraction, map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [show ∀ (w : Tangent M x) (u : AllAt x), π (raiseOp g w u) = 0 from fun _ _ => rfl,
    smul_zero]

variable (g : RiemannianMetric M) (o : Orientation M) (k : ℕ)

def applyChi (s : Sec (total M)) : Sec (total M) := fun y => chirality g o k y (s y)

lemma diracSplit (hd : M.dim = 4*k) (C : Spin.CliffordModule g (total M))
    (ha : C.c = action g) (s : (total M).sections)
    (hp : ∀ y v, covD C.D (applyChi g o k s.val) y v =
      chirality g o k y (covD C.D s.val y v)) :
    Spin.dirac C s.val = dPlus g C.D s.val -
      applyChi g o k (dPlus g C.D (applyChi g o k s.val)) := by
  funext y
  have eq (u : AllAt y) : chirality g o k y (chirality g o k y u) = u :=
    LinearMap.congr_fun (chiSquare g o k hd y) u
  change Spin.contraction g C.c C.D s.val y = dPlus g C.D s.val y -
    chirality g o k y (dPlus g C.D (applyChi g o k s.val) y)
  rw [ha]
  simp only [dPlus,Spin.contraction,map_sum,map_smul,hp,chiRaise,eq,action,
    LinearMap.sub_apply,smul_sub,Finset.sum_sub_distrib]

lemma phaseComplement (hd : M.dim = 4*k) {p q : ℕ} (e : p+q+1=M.dim) :
    (Complex.I^(2*k)*phase (p+1)) * (Complex.I^(2*k)*phase (q+1)) = 1 := by
  have hi : Complex.I^(2*k) * Complex.I^(2*k) = 1 := by
    rw [← pow_add,show 2*k+2*k=4*k by omega,pow_mul,show Complex.I^4=1 by
      rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num,one_pow]
  rw [mul_mul_mul_comm,hi,one_mul]
  have h := phase_add (p+1) (q+1)
  rw [show p+1+(q+1) = 4*k+1 by omega,phase_succ (4*k),phase_four,
      Even.neg_one_pow (show Even (4*k) from ⟨2*k,by omega⟩),one_mul] at h
  have he : Even ((p+1)*(q+1)) := by
    rcases Nat.even_or_odd p with a|a
    · have b : Even (q+1) := by obtain ⟨r,hr⟩ := a; exact ⟨2*k-r,by omega⟩
      exact b.mul_left _
    · have b : Even (p+1) := by obtain ⟨r,hr⟩ := a; exact ⟨r+1,by omega⟩
      exact b.mul_right _
  rw [he.neg_one_pow,mul_one] at h
  exact h.symm

lemma dScale (hc : Closed M) {p : ℕ} (z : ℂ)
    {a : ScalarForm M ℂ p} {b : ScalarForm M ℂ (p+1)} (h : DeRham a b) :
    DeRham (z • a) (z • b) := by
  obtain ⟨R⟩ := DeRhamBundle.realization hc
  let s : (bundle M p).sections := ⟨a,(section_iff a).mpr h.1⟩
  have e : b = ((R.D p).act s).val := DeRhamSquare.scalar_unique h (R.graph p s)
  have H := R.graph p (z • s)
  rw [map_smul] at H
  rw [e]
  exact H

lemma lowerGraph (hc : Closed M) (hd : M.dim = 4*k)
    (D : (total M).Connection) (hD : ExtendsD g D) (s : (total M).sections)
    (q : ℕ) (hq : q ≤ M.dim) (v : ScalarForm M ℂ q) :
    let t := applyChi g o k (dPlus g D (applyChi g o k s.val))
    (if h : q < M.dim then
      ∃ (a : ScalarForm M ℂ (M.dim-(q+1))) (b : ScalarForm M ℂ (M.dim-(q+1)+1)),
        StarPair g o (by omega) (unpack s.val (q+1)) a ∧ DeRham a b ∧ StarPair g o (by omega) b v
     else v = 0) ↔ v = unpack t q := by
  intro t
  let r : (total M).sections := ⟨applyChi g o k s.val,chiSmoothGlobal g o k _ s.property⟩
  split
  next lt =>
    let p := M.dim-(q+1)
    have e : q+1+p=M.dim := by dsimp [p]; omega
    have d : p+1+q=M.dim := by omega
    obtain ⟨a,ha,he⟩ := (graph g o k s.val).2 _ _ e
    obtain ⟨b,⟨db,_⟩,_⟩ := DeRhamSquare.scalarSquare hc a (scalar_star_smooth
      ((smooth s.val).mp s.property _) ha)
    have dr := hD r p
    change DeRham (unpack (applyChi g o k s.val) p) _ at dr
    unfold applyChi at dr
    rw [he] at dr
    have ed := DeRhamSquare.scalar_unique dr (dScale hc _ db)
    have ht : StarPair g o d b (unpack t q) := by
      intro x
      change hodgeStar g o x d (b x)
        (chirality g o k x (dPlus g D r.val x) q)
      rw [chiAt g o k _ _ d]
      have hpoint : dPlus g D r.val x (p+1) = (Complex.I^(2*k)*phase (q+1)) • b x :=
        congrFun ed x
      rw [hpoint,map_smul,smul_smul,phaseComplement k hd (by omega : p+q+1=M.dim),one_smul]
      exact dualAt_spec g o x d _
    constructor
    · rintro ⟨a',b',ha',db',ht'⟩
      have ea : a' = a := funext fun x => uniqueStar o e _ (ha' x) (ha x)
      subst a'
      have eb := DeRhamSquare.scalar_unique db' db
      subst b'
      exact funext fun x => uniqueStar o d _ (ht' x) (ht x)
    · rintro rfl
      exact ⟨a,b,ha,db,ht⟩
  next lt =>
    have d : 0+q=M.dim := by omega
    have z : unpack t q = 0 := by
      funext x
      change chirality g o k x (dPlus g D r.val x) q = 0
      have h : dPlus g D r.val x 0 = 0 := congrFun (dPlusZero g D r.val) x
      rw [chiAt g o k _ _ d,h,map_zero,smul_zero]
    rw [z]

lemma kernelComparison (hc : Closed M) (hd : M.dim = 4*k)
    (C : Spin.CliffordModule g (total M)) (ha : C.c = action g)
    (hp : ∀ U, IsOpen U → ∀ s, (total M).SectionOn U s → ∀ y ∈ U, ∀ v,
      covD C.D (fun z => chirality g o k z (s z)) y v = chirality g o k y (covD C.D s y v))
    (hD : ExtendsD g C.D) (s : (total M).sections) :
    SignatureTrace.Kernel g o (unpack s.val) ↔ Spin.dirac C s.val = 0 := by
  rw [diracSplit g o k hd C ha s (fun y => hp Set.univ isOpen_univ _ s.property y
    (Set.mem_univ _)),sub_eq_zero]
  let t := applyChi g o k (dPlus g C.D (applyChi g o k s.val))
  constructor
  · intro h
    funext x q
    by_cases hq : q ≤ M.dim
    · obtain ⟨v,hu,hv⟩ := h.2.2 q hq
      have he := (lowerGraph g o k hc hd C.D hD s q hq v).mp hv
      have eq : unpack (dPlus g C.D s.val) q = v := by
        cases q with
        | zero => exact (dPlusZero _ _ _).trans (show v = 0 from hu).symm
        | succ p => exact DeRhamSquare.scalar_unique (hD s p) hu
      exact congrFun (eq.trans he) x
    · exact (above (by omega : M.dim < q) _).trans (above (by omega : M.dim < q) _).symm
  · intro eq
    refine ⟨(smooth s.val).mp s.property,fun p h => funext fun x => above h _,?_⟩
    intro q hq
    refine ⟨unpack (dPlus g C.D s.val) q,?_,(lowerGraph g o k hc hd C.D hD s q hq _).mpr
      (congrArg (fun a => unpack a q) eq)⟩
    cases q with
    | zero => exact dPlusZero g C.D s.val
    | succ p => exact hD s p

end FormBundle

section HeatLimit
open Spin Heat Heat.Spectrum Heat.C03_01 SupertraceDensity MeasureTheory Filter
open scoped Topology
local instance baseMeas (N : Manifold) : MeasurableSpace N := borel N
open private basisDense multiplier from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_05

/-- Integrate the O(t) remainder against the finite volume measure. -/
lemma integral_limit {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℝ → α → ℂ} {d : α → ℂ} {a : ℂ} (hi : Integrable d μ)
    (he : ∀ t, 0 < t → Integrable (f t) μ ∧ a = ∫ x, f t x ∂μ)
    (hb : ∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧ ∀ t ∈ Set.Ioc (0:ℝ) δ, ∀ x,
      ‖f t x - d x‖ ≤ c*t) : a = ∫ x, d x ∂μ := by
  obtain ⟨c,δ,_,hδ,bd⟩ := hb
  have lim : Tendsto (fun t : ℝ => c*t*μ.real Set.univ) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun t : ℝ => c*t*μ.real Set.univ) (Set.Ioi 0) 0 :=
      (continuous_const.mul continuous_id |>.mul continuous_const).continuousWithinAt
    simpa only [mul_zero,zero_mul] using hc.tendsto
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
  rw [(he t ht.1).2, ← integral_sub (he t ht.1).1 hi]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall (bd t ht))

variable {g : RiemannianMetric M} {E : SmoothBundle M ℂ}

/-- Use a single spectral construction for both the McKean–Singer identity
and the normal-coordinate supertrace estimate. -/
theorem integratedLocalSpin (C : CliffordModule g E) (G : Grading C) (h : 1 ≤ M.dim)
    {m r : ℕ} (hd : M.dim = 2*m) (B : ∀ p, LocalSpin G m r p)
    (μ : Volume g) (hv : C05_02.Volume g μ.ν)
    (hi : Integrable (fun p => density (B p).Q (B p).s) μ.ν.μ) :
    ∃ D J : Module.End ℂ E.sections,
      (∀ s, (D s).val = dirac C s.val) ∧
      (∀ s x, (J s).val x = G.gamma x (s.val x)) ∧
      (((Module.finrank ℂ (C05_05.nullSpace D J 1) : ℤ) -
        Module.finrank ℂ (C05_05.nullSpace D J (-1)) : ℤ) : ℂ) =
        ∫ p, density (B p).Q (B p).s ∂μ.ν.μ := by
  let A := diracData C h
  letI : IsFiniteMeasure μ.ν.μ := hv.1
  obtain ⟨P⟩ := Sobolev.Scale.partition_exists C.closed E
  obtain ⟨H,n,i,cH,⟨Q⟩⟩ := existsPresentation A μ
  obtain ⟨⟨a,ha⟩,hb⟩ := exists_basis A
  obtain ⟨ι,hι,b,e,φ,diag,hr,hfin,hest⟩ := hb μ P Q
  obtain ⟨W⟩ := exists_resolution Q P
  have est := hest a ha
  obtain ⟨T,ht⟩ := dynamics b e est.1 (est.2.1 (M.dim+1) (by omega))
  let K := seriesKernel e A est
  have rep (f : E.sections) : Represents A μ f.val (Q.dist (W.j f)).val :=
    smoothRep f ((W.regular f _).mpr rfl)
  have hj (l) : W.j (φ l) = b l := (W.regular _ _).mp (hr l).1.2.2
  have coords : C05_05.Coordinates C μ W.j := by
    refine ⟨W.inj,?_,fun f v => Q.inner _ _ _ _ (rep f) (rep v)⟩
    apply (basisDense b).mono
    change (Submodule.span ℂ (Set.range b) : Set H) ⊆ (W.j.range : Set H)
    exact Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩; exact ⟨φ l,hj l⟩)
  have spec : C05_05.Spectral C W.j T K := by
    refine ⟨ι,hι,b,e,φ,?_,fun s => (hfin s).subset (fun l hl => le_of_eq hl),?_⟩
    · intro l
      refine ⟨hj l,?_⟩
      exact (funext fun x => (diracData_L C h _ isOpen_univ _ (φ l).property x
        (Set.mem_univ x)).symm).trans (hr l).2
    intro t ht'
    refine ⟨?_,multiplier b _ _ (ht.1 t ht'.le).2,?_⟩
    · simpa only [Complex.norm_of_nonneg (Real.exp_pos _).le] using
        (ht.2.2.2.2 t ht').2.1.summable.norm
    · intro x y v F
      simpa only [term,LinearMap.smul_apply,LinearMap.smulRight_apply,map_smul,smul_eq_mul,
        mul_assoc] using! kernelWeak e A est ht' x y v F
  obtain ⟨D,J,_,hD,hJ,_,_,_,hs⟩ :=
    C05_05.mckeanSinger G ⟨m,by omega⟩ μ hv W.j coords T K spec
  have bound := SupertraceDensity.uniform A C G rfl (diracData_L C h) hd B μ Q T K
    (Heat.C03_01.action b e W diag (fun l => (hr l).1) ha est ht)
    (evolution b e W diag (fun l => (hr l).1) ha est ht)
  refine ⟨D,J,hD,hJ,integral_limit (f := fun t p => supertrace G p (K t p p)) hi ?_ bound⟩
  intro t ht'
  obtain ⟨_,hint,h₁,h₂⟩ := hs t ht'
  exact ⟨hint,h₁.trans h₂⟩

open Set Sobolev.Scale
local instance baseBorel (N : Manifold) : BorelSpace N := ⟨rfl⟩

lemma chartIntegral (hc : Closed M) {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d)
    (P : ChartPartition M) (f : M → ℂ) (hf : Continuous f) (w : M → M → ℂ)
    (hw : ∀ a x : M, x ∈ chartDomain a → Sobolev.rho d a x • f x = w a x) :
    (∫ x, f x ∂ν.μ) = ∑' i : P.indices,
      ∫ y in (Sobolev.chart (P.center i)) '' P.piece i,
        w (P.center i) ((Sobolev.chart (P.center i)).symm y) := by
  letI : CompactSpace M := hc.1
  letI : IsFiniteMeasure ν.μ := finiteDensity hc ν
  have hi := hf.integrable_of_hasCompactSupport (μ := ν.μ) (HasCompactSupport.of_compactSpace f)
  rw [← setIntegral_univ, ← P.covers, integral_iUnion P.borel P.disjoint hi.integrableOn]
  apply tsum_congr
  intro i
  let c := openChart hc (P.center i)
  rw [ScalarAdjoint.chartPiece ν hc _ _ (P.borel i) (P.subordinate i) f hf]
  apply integral_congr_ae
  have he : c '' P.piece i ⊆ c.target := image_subset_iff.mpr
    (fun _ hx => c.map_source (P.subordinate i hx))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset he
    (ae_restrict_mem c.open_target.measurableSet)] with y hy
  exact hw _ _ (c.map_target hy)

lemma volumeExists (hc : Closed M) (g : RiemannianMetric M) :
    ∃ μ : Volume g, C05_02.Volume g μ.ν ∧
      ∀ a x : M, x ∈ chartDomain a → Sobolev.rho μ.d a x = Integration.weight g a x := by
  obtain ⟨d,hd,⟨ν⟩,hw⟩ := riemannian_density M hc g
  refine ⟨⟨d,funext fun x => funext (hd x),ν⟩,⟨finiteDensity hc ν,?_⟩,fun a x h => (hw a x h).1⟩
  intro G hG f
  obtain ⟨P⟩ := ScalarAdjoint.partition hc
  rw [Support.Integration.volumeComparison M g G hG P f]
  have eq := chartIntegral hc ν P (fun x => (f x : ℂ)) (Complex.continuous_ofReal.comp f.continuous)
    (fun a x => ((f x * Integration.weight g a x : ℝ) : ℂ)) (by
      intro a x hx
      rw [(hw a x hx).1,Complex.real_smul,Complex.ofReal_mul,mul_comm])
  simp only [integral_complex_ofReal, ← Complex.ofReal_tsum] at eq
  exact Complex.ofReal_injective eq

lemma traceOfKernel {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (G : Module.End ℂ U) (hs : ∀ u, G (G u) = u)
    (D J : Module.End ℂ E.sections) (f : U →ₗ[ℂ] E.sections)
    (hf : Function.Injective f) (hr : f.range = D.ker) (hj : ∀ u, J (f u) = f (G u)) :
    LinearMap.trace ℂ U G =
      (((Module.finrank ℂ (C05_05.nullSpace D J 1) : ℤ) -
        Module.finrank ℂ (C05_05.nullSpace D J (-1)) : ℤ) : ℂ) := by
  have dim (z : ℂ) : Module.finrank ℂ (C05_05.nullSpace D J z) =
      Module.finrank ℂ (Module.End.eigenspace G z) := by
    have eq : C05_05.nullSpace D J z = (Module.End.eigenspace G z).map f := by
      ext s
      rw [C05_05.nullSpace, ← hr, Submodule.mem_inf]
      constructor
      · rintro ⟨⟨u,rfl⟩,hu⟩
        refine ⟨u,Module.End.mem_eigenspace_iff.mpr (hf ?_),rfl⟩
        rw [← hj,map_smul,Module.End.mem_eigenspace_iff.mp hu]
      · rintro ⟨u,hu,rfl⟩
        exact ⟨⟨u,rfl⟩,Module.End.mem_eigenspace_iff.mpr
          (by rw [hj,Module.End.mem_eigenspace_iff.mp hu,map_smul])⟩
    rw [eq]
    exact (Submodule.equivMapOfInjective f hf _).symm.finrank_eq
  have plus : Module.End.eigenspace G 1 = (G - LinearMap.id).ker := by
    ext u
    simp [sub_eq_zero]
  have minus : Module.End.eigenspace G (-1) = (G + LinearMap.id).ker := by
    ext u
    simp [eq_neg_iff_add_eq_zero]
  rw [trace_involution G hs,dim,dim,plus,minus]
  push_cast
  rfl

section Points
open scoped _root_.Manifold ContDiff

lemma lAtZero (g : RiemannianMetric M) (x : M) (v : Fin 0 → Tangent M x) :
    lForm g 0 x v = 1 := by
  have lp (A : Characteristic.Mat M.dim) : lPoly 0 A = 1 := by simp [lPoly,sqrtUnit]
  simp [lForm,evaluate,polarize,lp,MultilinearMap.alternatization_apply,
    MultilinearMap.mkPiRing_apply, MultilinearMap.domDomCongr_apply]

lemma discreteSmooth [DiscreteTopology M] {j : ℕ} (a : ScalarForm M ℂ j) :
    SmoothScalar a := by
  intro U _ X _ x _
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_const (c := a x (fun i => X i x))).congr_of_eventuallyEq
  rw [nhds_discrete]
  exact Filter.eventually_pure.mpr rfl

lemma pointTrace (hd : M.dim = 0) [DiscreteTopology M] [Fintype M]
    (g : RiemannianMetric M) (o : Orientation M)
    (H : Submodule ℂ (Total M)) (G : Module.End ℂ H)
    (hH : ∀ u, u ∈ H ↔ SignatureTrace.Kernel g o u)
    (hG : ∀ u : H, Gamma g o 0 u.val (G u).val) :
    LinearMap.trace ℂ H G = ∑ x : M, (o.sign x (basis x) : ℂ) := by
  classical
  let f : H →ₗ[ℂ] (M → ℂ) :=
    { toFun := fun u x => u.val 0 x Fin.elim0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    funext j
    by_cases hj : M.dim < j
    · rw [((hH _).mp u.property).2.1 _ hj, ((hH _).mp v.property).2.1 _ hj]
    · obtain rfl : j = 0 := by omega
      funext x
      apply AlternatingMap.ext
      intro w
      rw [Subsingleton.elim w Fin.elim0]
      exact congrFun he x
  have sur : Function.Surjective f := by
    intro a
    let u : Total M := fun j => match j with
      | 0 => fun x => a x • lForm g 0 x
      | _+1 => 0
    have hu : u ∈ H := by
      refine (hH u).mpr ⟨fun _ => discreteSmooth _,?_,?_⟩
      · rintro (_|j) h
        · omega
        · rfl
      · intro q h
        obtain rfl : q = 0 := by omega
        exact ⟨0,rfl,by simp [hd]⟩
    refine ⟨⟨u,hu⟩,funext fun x => ?_⟩
    change (a x • lForm g 0 x : FormAt x ℂ 0) Fin.elim0 = a x
    simp only [smul_apply,smul_eq_mul]
    rw [lAtZero,mul_one]
  let b := Module.Basis.ofEquivFun (LinearEquiv.ofBijective f ⟨inj,sur⟩)
  rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
  apply Finset.sum_congr rfl
  intro x _
  change b.repr (G (b x)) x = _
  rw [Module.Basis.ofEquivFun_repr_apply]
  change f (G (b x)) x = _
  have hx : f (b x) x = 1 := by
    change (LinearEquiv.ofBijective f ⟨inj,sur⟩) (b x) x = _
    simp [b,Module.Basis.coe_ofEquivFun]
  obtain ⟨v,hv,e⟩ := (hG (b x)).2 0 0 (by omega)
  haveI : IsEmpty (Fin M.dim) := by rw [hd]; infer_instance
  have ho : orthonormal g x (basis x) := Subsingleton.elim _ _
  have h := hv x (basis x) ho
  have h' : v x Fin.elim0 = o.sign x (basis x) • f (b x) x := by
    have he (w : Fin 0 → Tangent M x) : w = Fin.elim0 := Subsingleton.elim _ _
    simp only [he] at h
    exact h
  change (G (b x)).val 0 x Fin.elim0 = _
  rw [e]
  simp [phase,h',hx,Complex.real_smul]

lemma pointIntegral (hc : Closed M) (hd : M.dim = 0) [DiscreteTopology M] [Fintype M]
    (g : RiemannianMetric M) (o : Orientation M) (P : ChartPartition M) :
    (∑ x : M, (o.sign x (basis x) : ℂ)) =
      integrateForm o P (hd.symm ▸ lForm g 0 : ScalarForm M ℂ M.dim) := by
  haveI : IsEmpty (Fin M.dim) := by rw [hd]; infer_instance
  have val (j : ℕ) (e : 0 = j) (x : M) (v : Fin j → Tangent M x) :
      (e ▸ lForm g 0 : ScalarForm M ℂ j) x v = 1 := by
    subst j
    exact lAtZero _ _ _
  have wt (a x : M) : Integration.weight g a x = 1 := by
    simp [Integration.weight,Matrix.det_isEmpty]
  obtain ⟨μ,hv,hw⟩ := volumeExists hc g
  let f := fun x : M => (o.sign x (basis x) : ℂ)
  have cf : Continuous f := continuous_of_discreteTopology
  letI : IsFiniteMeasure μ.ν.μ := hv.1
  have hi : Integrable f μ.ν.μ := by
    letI : CompactSpace M := hc.1
    exact cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  trans ∫ x, f x ∂μ.ν.μ
  · have cov : (⋃ x : M, ({x} : Set M)) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,rfl⟩
    rw [← setIntegral_univ, ← cov, integral_iUnion_fintype (fun x => measurableSet_singleton x)
      (fun i j h => Set.disjoint_singleton.mpr h) (fun _ => hi.integrableOn)]
    apply Finset.sum_congr rfl
    intro x _
    have hx : x ∈ chartDomain x := mem_extChartAt_source x
    rw [ScalarAdjoint.chartPiece μ.ν hc x _ (measurableSet_singleton x)
      (singleton_subset_iff.mpr hx) f cf, image_singleton]
    classical
    rw [Measure.volume_pi_eq_dirac (Sobolev.chart x x), restrict_dirac, if_pos (by simp), integral_dirac]
    rw [(Sobolev.chart x).left_inv hx,hw x x hx,wt,one_smul]
  · apply chartIntegral hc μ.ν P f cf (fun a x => chartSign o a x •
      (hd.symm ▸ lForm g 0 : ScalarForm M ℂ M.dim) x (chartFrame a x))
    intro a x hx
    rw [hw _ _ hx,wt,val]
    simp [chartSign,Matrix.det_isEmpty,f,Complex.real_smul]

end Points

namespace FormBundle
open Support.HodgeSquare Support.HodgeAdjoint

lemma fromOrthonormal (g : RiemannianMetric M) (o : Orientation M)
    (L : ScalarForm M ℂ M.dim) (sm : SmoothScalar L) (d : M → ℂ)
    (h : ∀ x : M, ∃ b : Frame M x, orthonormal g x b ∧ L x b = o.sign x b • d x) :
    Continuous d ∧ ∀ a x : M, x ∈ chartDomain a →
      Integration.weight g a x • d x = chartSign o a x • L x (chartFrame a x) := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨U,ho,hx,b,hb,hon⟩ := localFrameON g x
    have hu : ContinuousAt (fun y => o.sign y (b y)) x :=
      (o.continuous U ho b hb).continuousAt (ho.mem_nhds hx)
    have hv : ContinuousAt (fun y => L y (b y)) x :=
      (sm U ho (fun i y => b y i) hb).continuousOn.continuousAt (ho.mem_nhds hx)
    apply (hu.smul hv).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx] with y hy
    obtain ⟨c,hc,eq⟩ := h y
    change d y = o.sign y (b y) • L y (b y)
    rw [topTransform c,eq,← mul_smul (c.det _) (o.sign y c), mul_comm (c.det _),vol o hc (hon y hy)]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (o.unit y (b y)) with he|he <;> simp [he]
  · intro a x _
    obtain ⟨b,hb,he⟩ := h x
    rw [topTransform b,he,← chartWeight o a hb, mul_smul,mul_smul]

variable (g : RiemannianMetric M) (o : Orientation M) (k : ℕ)

def grading (hd : M.dim = 4*k) (b : ∀ x : M, Frame M x)
    (hb : ∀ x, orthonormal g x (b x)) (C : CliffordModule g (total M))
    (hm : C.h = metric g b hb)
    (hp : ∀ U, IsOpen U → ∀ s, (total M).SectionOn U s → ∀ x ∈ U, ∀ v,
      covD C.D (fun y => chirality g o k y (s y)) x v = chirality g o k x (covD C.D s x v))
    (ha : ∀ x v, chirality g o k x * C.c x v = -(C.c x v * chirality g o k x)) :
    Grading C where
  gamma := chirality g o k
  smooth := chiSmooth g o k
  square := chiSquare g o k hd
  symmetric := by rw [hm]; exact chiSymmetric g o k hd b hb
  parallel := hp
  odd := ha

end FormBundle

open FormBundle in
private theorem localExterior (hc : Closed M) (k : ℕ) (hd : M.dim = 4*k)
    (hp : 1 ≤ M.dim) (g : RiemannianMetric M) (o : Orientation M)
    (b : ∀ x : M, Frame M x) (hb : ∀ x, orthonormal g x (b x)) :
    let C := cliffordBundle g hc b hb (FormBundle.unitary g b hb)
    ∃ (hpar : ∀ U, IsOpen U → ∀ s, (total M).SectionOn U s → ∀ x ∈ U, ∀ v,
        covD C.D (fun y => chirality g o k y (s y)) x v = chirality g o k x (covD C.D s x v)),
      ∃ (r : ℕ) (B : ∀ p, LocalSpin (grading g o k hd b hb C rfl hpar (FormBundle.odd g o k hd)) (2*k) r p),
        let L : ScalarForm M ℂ M.dim := (show 2*(2*k) = M.dim by omega) ▸
          lForm g (2*k)
        SmoothScalar L ∧ ∀ x : M, ∃ c : Frame M x, orthonormal g x c ∧
          L x c = o.sign x c • density (B x).Q (B x).s := by
  let C := cliffordBundle g hc b hb (FormBundle.unitary g b hb)
  let hpar := parallelChi g o k b hb
  let J := grading g o k hd b hb C rfl hpar (FormBundle.odd g o k hd)
  let T : SignatureLocalOperator.Coordinates (total M) := fun x => LinearEquiv.refl ℂ (AllAt x)
  have H : SignatureLocalOperator.Identities o k J T := by
    constructor
    · intro U ho s hs q Y hY
      exact (DeRhamBundle.sectionOn_iff ho _).mp ((sectionOn s).mp hs q)
        U ho (Set.Subset.refl _) Y hY
    · exact ⟨b,hb,fun _ _ _ => rfl⟩
    · intro x w u
      constructor
      · change (0 : FormAt x ℂ 0) - (u 1).curryLeft w = -(u 1).curryLeft w
        exact zero_sub _
      · intro q v
        change create g w u (q+1) v - u (q+2) (Fin.cons w v) = _
        rw [createEval]
        rfl
    · intro x u a d e
      exact ⟨dualAt g o x e (u a),dualAt_spec g o x e _,chiAt g o k x u e⟩
    · intro U ho s hs x hx w q Y hY
      exact inducedFields g ho hs hx w q Y hY
  let R (p : M) := Classical.choice (SignatureRadial.modelExists hc g o k hd hp p)
  choose B hQ hs using fun p => SignatureLocalOperator.realize hc g o k hd hp p (R p) C J T H
  obtain ⟨sm,hL⟩ := SignatureLocalDensity.density hc g o k hd hp
  refine ⟨hpar,_,B,sm,?_⟩
  intro x
  obtain ⟨U,_,hx,_,hb'⟩ := (R x).frame
  obtain ⟨hon,hpos⟩ := hb' x hx
  refine ⟨(R x).b x,hon,?_⟩
  rw [hpos,one_smul,hQ x,hs x]
  exact hL x (R x)

/-- Assemble the geometric realization. The local density must agree in
every chart, including its orientation sign. -/
private theorem exteriorRealization (hc : Closed M) (k : ℕ) (hd : M.dim = 4*k)
    (hp : 1 ≤ M.dim) (g : RiemannianMetric M) (o : Orientation M)
    (H : Submodule ℂ (Total M)) (G : Module.End ℂ H)
    (hH : ∀ u, u ∈ H ↔ SignatureTrace.Kernel g o u)
    (hG : ∀ u : H, Gamma g o k u.val (G u).val) :
    let L : ScalarForm M ℂ M.dim := (show 2*(2*k) = M.dim by omega) ▸
      lForm g (2*k)
    SmoothScalar L ∧
    ∃ (W : SmoothBundle M ℂ) (C : CliffordModule g W) (J : Grading C)
      (r : ℕ) (B : ∀ p, LocalSpin J (2*k) r p) (f : H →ₗ[ℂ] W.sections),
      Function.Injective f ∧
      (∀ s, s ∈ f.range ↔ dirac C s.val = 0) ∧
      (∀ u x, J.gamma x ((f u).val x) = (f (G u)).val x) ∧
      Continuous (fun p => density (B p).Q (B p).s) ∧
      ∀ a x : M, x ∈ chartDomain a →
        Integration.weight g a x • density (B x).Q (B x).s =
          chartSign o a x • L x (chartFrame a x) := by
  choose b hb using Support.HodgeSquare.existsON g
  obtain ⟨hpar,r,B,sm,loc⟩ := localExterior hc k hd hp g o b hb
  let C := FormBundle.cliffordBundle g hc b hb (FormBundle.unitary g b hb)
  refine ⟨sm,FormBundle.total M,C,FormBundle.grading g o k hd b hb C rfl hpar (FormBundle.odd g o k hd),
    r,B,FormBundle.toSections g o H hH,FormBundle.inj g o H hH,?_,
    FormBundle.intertwine g o k H hH G hG,?_⟩
  · exact fun s => (FormBundle.range g o H hH s).trans (FormBundle.kernelComparison g o k hc hd C rfl hpar
      (FormBundle.inducedExtends hc g _ (FormBundle.connectionInduced g)) s)
  · exact FormBundle.fromOrthonormal g o _ sm (fun x => density (B x).Q (B x).s) loc

/-- Remaining geometric step for the actual kernel and left action. -/
private theorem integratedChirality (hc : Closed M) (k : ℕ) (hd : M.dim = 4*k)
    (g : RiemannianMetric M) (o : Orientation M)
    (H : Submodule ℂ (Total M)) (G : Module.End ℂ H)
    (hfin : FiniteDimensional ℂ H) (hH : ∀ u, u ∈ H ↔ SignatureTrace.Kernel g o u)
    (hG : ∀ u : H, Gamma g o k u.val (G u).val) (hs : ∀ u, G (G u) = u) :
    let L : ScalarForm M ℂ M.dim := (show 2*(2*k) = M.dim by omega) ▸ lForm g (2*k)
    SmoothScalar L ∧ ∀ P : ChartPartition M,
      LinearMap.trace ℂ H G = integrateForm o P L := by
  intro L
  by_cases hp : 1 ≤ M.dim
  · obtain ⟨sm,W,C,J,r,B,f,hf,hr,hj,cont,loc⟩ := exteriorRealization hc k hd hp g o H G hH hG
    obtain ⟨μ,hv,hw⟩ := volumeExists hc g
    letI : CompactSpace M := hc.1
    letI : IsFiniteMeasure μ.ν.μ := hv.1
    have hi := cont.integrable_of_hasCompactSupport (μ := μ.ν.μ)
      (HasCompactSupport.of_compactSpace _)
    obtain ⟨D,J',hD,hJ,index⟩ := integratedLocalSpin C J hp (by omega) B μ hv hi
    have rangeEq : f.range = D.ker := by
      ext s
      rw [hr,LinearMap.mem_ker,← hD]
      exact ⟨fun h => Subtype.ext h,fun h => by rw [h]; rfl⟩
    have inter (u) : J' (f u) = f (G u) :=
      Subtype.ext (funext fun x => (hJ _ x).trans (hj u x))
    refine ⟨sm,fun P => (traceOfKernel G hs D J' f hf rangeEq inter).trans (index.trans ?_)⟩
    exact chartIntegral hc μ.ν P _ cont (fun a x => chartSign o a x • L x (chartFrame a x))
      (fun a x hx => by rw [hw a x hx]; exact loc a x hx)
  · have hz : M.dim = 0 := by omega
    obtain rfl : k = 0 := by omega
    letI : CompactSpace M := hc.1
    haveI : IsEmpty (Fin M.dim) := by rw [hz]; infer_instance
    haveI : DiscreteTopology M := by
      apply discreteTopology_iff_isOpen_singleton.mpr
      intro x
      have e : chartDomain x = {x} := by
        ext y
        exact ⟨fun hy => (extChartAt M.model x).injOn hy (mem_extChartAt_source x)
          (Subsingleton.elim _ _),by rintro rfl; exact mem_extChartAt_source _⟩
      rw [← e]
      exact isOpen_extChartAt_source x
    letI : Finite M := finite_of_compact_of_discrete
    letI := Fintype.ofFinite M
    exact ⟨discreteSmooth L,fun P =>
      (pointTrace hz g o H G hH hG).trans (pointIntegral hc hz g o P)⟩

end HeatLimit

theorem signatureGenus : result := by
  obtain ⟨F,cf,cl⟩ := ChernForms.compare_classes
  refine ⟨F,cf,cl,?_⟩
  intro M hc k hd g o z hz e L
  obtain ⟨V,S,B,H,G,hv,hh,_,_,cup,hH,hG,hs,tr,sg,_⟩ :=
    SignatureTrace.index hc k hd g o z hz
  obtain ⟨sm,integral⟩ := integratedChirality hc k hd g o H G hh hH hG hs
  have sign : (TOP08.signature B : ℂ) = LinearMap.trace ℂ H G := by
    rw [tr, sg, Complex.ofReal_intCast]
  obtain ⟨P⟩ := ScalarAdjoint.partition hc
  obtain ⟨closedL,evalL⟩ := cf.integral M hc o P z hz L sm
  exact ⟨V,B,hv,cup,closedL,sign.trans ((integral P).trans evalL.symm),
    fun Q => sign.trans (integral Q)⟩

end IndexGeometry.GEO12.D01_09
