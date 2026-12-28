import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.LocalSmall
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SmallChainHomology
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory Opposite Classical
open scoped Simplicial DirectSum
open P202Specs.SingularChains (Simplex face faceInclusion simplexEquiv chainMap)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SmallChainHomology (OpenCover smallModule)
open P202Specs.SingularSubdivision (Delta IsSmall)
open P202.SmallChainHomology P202.SingularSubdivision
open Top03Specs.LocalSingular (realize initial straightPath)
open JointTopology.LocalSystems
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
namespace JointTopology.LocalSmall
universe u v w t
variable {R : Type u} [CommRing R] {ι : Type t} {X : TopCat.{w}}
  (U : OpenCover X ι) {n k : ℕ}

abbrev D (n : ℕ) := TopCat.of (Delta n)
abbrev C (n k : ℕ) := Simplex (D n) k →₀ ℤ
def unitS (n : ℕ) : Simplex (D n) n := (simplexEquiv _ _).symm (.id _)
def unitC (n : ℕ) : C n n := Finsupp.single (unitS n) 1
def cover (s : Simplex X n) : OpenCover (D n) ι where
  sets i := realize s ⁻¹' U.sets i
  isOpen i := (U.isOpen i).preimage (realize s).continuous
  covers x := U.covers (realize s x)

lemma eventuallySmall (s : Simplex X n) : ∃ m,
    iterateSubdivision ℤ (D n) n m (unitC n) ∈ smallModule ℤ (cover U s) n :=
  P202.Topology.smallChainEventualSubdivision ℤ (D n) ι _ (cover U s).isOpen
    (cover U s).covers n (unitS n)

def depth : (n : ℕ) → Simplex X n → ℕ := fun n => match n with
  | 0 => fun s => if small U s then 0 else (eventuallySmall U s).choose
  | n+1 => fun s => if small U s then 0 else
      max (eventuallySmall U s).choose (Finset.univ.sup fun i => depth n (face i s))

lemma depth_zero {s : Simplex X n} (h : small U s) : depth U n s = 0 := by
  cases n <;> simp only [depth, h, ite_true]

lemma small_face {s : Simplex X (n+1)} (h : small U s) (i : Fin (n+2)) :
    small U (face i s) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j, fun x => hj (faceInclusion i x)⟩

lemma depth_face (s : Simplex X (n+1)) (i : Fin (n+2)) :
    depth U n (face i s) ≤ depth U (n+1) s := by
  by_cases h : small U s
  · rw [depth_zero U (small_face U h i)]
    exact Nat.zero_le _
  simp only [depth, h, ite_false]
  exact le_max_of_le_right (Finset.le_sup (f := fun i => depth U n (face i s))
    (Finset.mem_univ i))

lemma depth_small (s : Simplex X n) {m : ℕ} (hm : depth U n s ≤ m) :
    iterateSubdivision ℤ (D n) n m (unitC n) ∈ smallModule ℤ (cover U s) n := by
  by_cases h : small U s
  · apply iterateSubdivision_small
    obtain ⟨i, hi⟩ := h
    exact fun q _ => ⟨i, by rintro _ ⟨x,rfl⟩; exact hi _⟩
  apply iterateSubdivision_small_of_le ℤ _ _ _ _ _ _ _ (eventuallySmall U s).choose_spec
  refine le_trans ?_ hm
  cases n <;> simp only [depth, h, ite_false]
  · exact le_rfl
  · exact le_max_left _ _

abbrev prism (s : Simplex X n) := iterateHomotopy ℤ (D n) n (depth U n s) (unitC n)

lemma tail_small (s : Simplex X n) {m : ℕ} (hm : depth U n s ≤ m) :
    iterateHomotopy ℤ (D n) n m (unitC n) - prism U s ∈ smallModule ℤ (cover U s) (n+1) := by
  induction m, hm using Nat.le_induction with
  | base => rw [show iterateHomotopy ℤ (D n) n (depth U n s) (unitC n) = prism U s from rfl,
      sub_self]; exact Submodule.zero_mem _
  | succ m hm ih =>
    rw [iterateHomotopy_succ, add_sub_right_comm]
    exact Submodule.add_mem _ ih (preserves_small ℤ _ _ _ _ (depth_small U s hm)).2

def inc (i : Fin (n+2)) : D n ⟶ D (n+1) := TopCat.ofHom (faceInclusion i)
abbrev injectFace (i : Fin (n+2)) (k : ℕ) : C n k →ₗ[ℤ] C (n+1) k :=
  ((chainMap ℤ ℤ (inc i)).f k).hom

lemma face_prism (i : Fin (n+2)) (m : ℕ) :
    iterateHomotopy ℤ (D (n+1)) n m (Finsupp.single (face i (unitS (n+1))) 1) =
      injectFace i (n+1) (iterateHomotopy ℤ (D n) n m (unitC n)) := by
  have e : Finsupp.single (face i (unitS (n+1))) (1 : ℤ) = injectFace i n (unitC n) := by
    unfold injectFace unitC
    exact (P202.SingularChains.chainMap_single ℤ ℤ (inc i) n (unitS n) 1).symm
  rw [e]
  have h (j : ℕ) : iterateSubdivision ℤ (D (n+1)) n j (injectFace i n (unitC n)) =
      injectFace i n (iterateSubdivision ℤ (D n) n j (unitC n)) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterateSubdivision_succ, ih, iterateSubdivision_succ]; exact subdivision_natural ℤ (inc i) n _
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterateHomotopy_succ, ih, h, iterateHomotopy_succ, map_add]
    exact congrArg (_ + ·) (homotopy_natural ℤ (inc i) n _)

lemma face_small (s : Simplex X (n+1)) (i : Fin (n+2)) (c : C n k)
    (hc : c ∈ smallModule ℤ (cover U (face i s)) k) :
    injectFace i k c ∈ smallModule ℤ (cover U s) k := by
  intro q hq
  change q ∈ (Finsupp.mapDomain ((TopCat.toSSet.map (inc i)).app (op ⦋k⦌)) c).support at hq
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
  obtain ⟨j,hj⟩ := (show IsSmall _ c from hc) r hr
  exact ⟨j, by rintro _ ⟨x,rfl⟩; exact hj ⟨x,rfl⟩⟩

abbrev bd (n k : ℕ) : C n (k+1) →ₗ[ℤ] C n k := chainDifferential ℤ (D n) k

lemma corrected (s : Simplex X (n+1)) :
    unitC (n+1) + bd (n+1) (n+1) (prism U s) +
      (∑ i : Fin (n+2), (-1 : ℤ)^i.val • injectFace i (n+1) (prism U (face i s))) ∈
      smallModule ℤ (cover U s) (n+1) := by
  let m := depth U (n+1) s
  have h := iterateHomotopy_identity ℤ (D (n+1)) n m (unitC (n+1))
  have e : chainDifferential ℤ (D (n+1)) n (unitC (n+1)) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • Finsupp.single (face i (unitS (n+1))) (1:ℤ) :=
    P202.SingularChains.boundary_single ℤ ℤ _ n _ _
  rw [e, map_sum] at h
  simp only [map_zsmul, face_prism] at h
  have ht : (∑ i : Fin (n+2), (-1 : ℤ)^i.val • injectFace i (n+1)
      (iterateHomotopy ℤ (D n) n m (unitC n) - prism U (face i s))) ∈
      smallModule ℤ (cover U s) (n+1) := by
    apply Submodule.sum_mem
    intro i _
    exact (smallModule ℤ (cover U s) (n+1)).toAddSubgroup.zsmul_mem
      (face_small U s i _ (tail_small U _ (depth_face U s i))) _
  simp only [map_sub, smul_sub, Finset.sum_sub_distrib] at ht
  have hs := (smallModule ℤ (cover U s) (n+1)).sub_mem (depth_small U s (m := m) le_rfl) ht
  rw [show iterateSubdivision ℤ (D (n+1)) (n+1) m (unitC (n+1)) = _ from
    (eq_sub_iff_add_eq.mp h).symm] at hs
  unfold prism bd
  unfold m at hs
  convert hs using 1
  abel

lemma corrected_zero (s : Simplex X 0) :
    unitC 0 + bd 0 0 (prism U s) ∈ smallModule ℤ (cover U s) 0 := by
  have h := iterateHomotopy_identity_zero ℤ (D 0) (depth U 0 s) (unitC 0)
  unfold bd prism
  rw [h, add_sub_cancel]
  exact depth_small U s le_rfl

open private domainContractible from MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSingularComplexes
variable (L : System.{u,v} R X)
abbrev post (s : Simplex X n) (q : Simplex (D n) k) : Simplex X k :=
  (simplexEquiv _ _).symm ((realize s).comp (realize q))

abbrev arrow (s : Simplex X n) (q : Simplex (D n) k) :=
  (FundamentalGroupoid.map (realize s)).map
    (FundamentalGroupoid.fromPath
      ⟦straightPath (initial (op ⦋n⦌)) (realize q (initial (op ⦋k⦌)))⟧)

def tr (s : Simplex X n) (q : Simplex (D n) k) :
    Fiber L s ≃ₗ[R] Fiber L (post s q) :=
  (L.mapIso ((Groupoid.isoEquivHom _ _).symm (arrow s q))).toLinearEquiv

lemma arrow_comp {j : ℕ} (s : Simplex X n) (q : Simplex (D n) k) (r : Simplex (D k) j) :
    arrow s q ≫ arrow (post s q) r = arrow s (post q r) := by
  let := domainContractible (op ⦋n⦌)
  change _ ≫ (FundamentalGroupoid.map (realize s)).map (arrow q r) = _
  unfold arrow
  rw [← Functor.map_comp]
  congr 1
  exact @Subsingleton.elim (Path.Homotopic.Quotient (initial (op ⦋n⦌)) (realize q (realize r (initial (op ⦋j⦌))))) _ _ _

lemma tr_comp {j : ℕ} (s : Simplex X n) (q : Simplex (D n) k) (r : Simplex (D k) j)
    (a : Fiber L s) : tr L (post s q) r (tr L s q a) = tr L s (post q r) a := by
  change L.map (arrow (post s q) r) (L.map (arrow s q) a) = L.map (arrow s (post q r)) a
  rw [← arrow_comp, L.map_comp]
  rfl

lemma tr_unit (s : Simplex X n) (a : Fiber L s) : tr L s (unitS n) a = a := by
  have e : arrow s (unitS n) = 𝟙 _ := by
    let := domainContractible (op ⦋n⦌)
    unfold arrow
    rw [← (FundamentalGroupoid.map (realize s)).map_id]
    congr 1
    exact @Subsingleton.elim (Path.Homotopic.Quotient (initial (op ⦋n⦌)) (initial (op ⦋n⦌))) _ _ _
  change L.map (arrow s (unitS n)) a = a
  rw [e, L.map_id]
  rfl

abbrev facet (i : Fin (n+2)) := face i (unitS (n+1))

lemma tr_face (s : Simplex X (n+1)) (i : Fin (n+2)) :
    tr L s (facet i) = faceTransport L i s := rfl

def act (s : Simplex X n) (k : ℕ) : C n k →ₗ[ℤ] (Fiber L s →ₗ[R] Chain L k) :=
  Finsupp.linearCombination ℤ fun q =>
    (generator L (post s q)).comp (tr L s q).toLinearMap

def test (s : Simplex X n) (k : ℕ) : C n k →ₗ[ℤ] (Cochain L k →ₗ[R] Fiber L s) :=
  Finsupp.linearCombination ℤ fun q =>
    (tr L s q).symm.toLinearMap.comp
      (LinearMap.proj (φ := fun t : Simplex X k => Fiber L t) (post s q))

lemma act_single (s : Simplex X n) (q : Simplex (D n) k) (a : Fiber L s) :
    act L s k (Finsupp.single q 1) a = generator L (post s q) (tr L s q a) := by
  unfold act
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

lemma test_single (s : Simplex X n) (q : Simplex (D n) k) (b : Cochain L k) :
    test L s k (Finsupp.single q 1) b = (tr L s q).symm (b (post s q)) := by
  unfold test
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

lemma cint {p : C n k → Prop} (c : C n k) (hz : p 0)
    (ha : ∀ x y, p x → p y → p (x+y))
    (hs : ∀ z : ℤ, ∀ q, p (z • Finsupp.single q 1)) : p c := by
  induction c using Finsupp.induction_linear with
  | zero => exact hz
  | add x y hx hy => exact ha x y hx hy
  | single q z => simpa [← Finsupp.single_smul] using hs z q

lemma act_bd (s : Simplex X n) (c : C n (k+1)) (a : Fiber L s) :
    act L s k (bd n k c) a = boundary L k (act L s (k+1) c a) := by
  induction c using cint with
  | hz => simp
  | ha x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hs z q =>
    have e : bd n k (Finsupp.single q 1) =
        ∑ i : Fin (k+2), (-1:ℤ)^i.val • Finsupp.single (face i q) 1 :=
      P202.SingularChains.boundary_single ℤ ℤ _ _ _ _
    simp only [map_zsmul, LinearMap.smul_apply, e, map_sum, LinearMap.sum_apply, act_single,
      Compare.boundary_gen]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x => (-1:ℤ)^i.val • generator L (face i (post s q)) x)
      (tr_comp L s q (facet i) a).symm

lemma tr_back {j : ℕ} (s : Simplex X n) (q : Simplex (D n) k) (r : Simplex (D k) j)
    (a : Fiber L (post s (post q r))) :
    (tr L s (post q r)).symm a =
      (tr L s q).symm ((tr L (post s q) r).symm a) := by
  apply (tr L s (post q r)).injective
  rw [LinearEquiv.apply_symm_apply, ← tr_comp, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

lemma test_bd (s : Simplex X n) (c : C n (k+1)) (b : Cochain L k) :
    test L s k (bd n k c) b = test L s (k+1) c (coboundary L k b) := by
  induction c using cint with
  | hz => simp
  | ha x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hs z q =>
    have e : bd n k (Finsupp.single q 1) =
        ∑ i : Fin (k+2), (-1:ℤ)^i.val • Finsupp.single (face i q) 1 :=
      P202.SingularChains.boundary_single ℤ ℤ _ _ _ _
    simp only [map_zsmul, LinearMap.smul_apply, e, map_sum, LinearMap.sum_apply, test_single,
      Compare.coboundary_eval]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x : Fiber L s => (-1:ℤ)^i.val • x)
      (tr_back L s q (facet i) (b (post s (face i q))))

lemma inj_single (i : Fin (n+2)) (q : Simplex (D n) k) :
    injectFace i k (Finsupp.single q 1) = Finsupp.single (post (facet i) q) 1 :=
  P202.SingularChains.chainMap_single ℤ ℤ (inc i) k q 1

lemma act_inj (s : Simplex X (n+1)) (i : Fin (n+2)) (c : C n k) (a : Fiber L s) :
    act L s k (injectFace i k c) a = act L (face i s) k c (faceTransport L i s a) := by
  induction c using cint with
  | hz => simp
  | ha x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hs z q =>
    simp only [map_zsmul, LinearMap.smul_apply, inj_single, act_single]
    exact congrArg (fun x => z • generator L (post (face i s) q) x)
      (tr_comp L s (facet i) q a).symm

lemma test_inj (s : Simplex X (n+1)) (i : Fin (n+2)) (c : C n k) (b : Cochain L k) :
    test L s k (injectFace i k c) b = (faceTransport L i s).symm (test L (face i s) k c b) := by
  induction c using cint with
  | hz => simp
  | ha x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hs z q =>
    simp only [map_zsmul, LinearMap.smul_apply, inj_single, test_single]
    exact congrArg (fun x : Fiber L s => z • x)
      (tr_back L s (facet i) q (b (post (face i s) q)))

lemma act_unit (s : Simplex X n) (a : Fiber L s) :
    act L s n (unitC n) a = generator L s a := by
  unfold unitC
  rw [act_single, tr_unit]
  rfl

lemma test_unit (s : Simplex X n) (b : Cochain L n) :
    test L s n (unitC n) b = b s := by
  unfold unitC
  rw [test_single]
  exact (LinearEquiv.symm_apply_eq _).mpr (tr_unit L s (b s)).symm

def H (n : ℕ) : Chain L n →ₗ[R] Chain L (n+1) :=
  DirectSum.toModule (M := fun s : Simplex X n => Fiber L s) R _ _
    fun s => act L s (n+1) (prism U s)

def K (n : ℕ) : Cochain L (n+1) →ₗ[R] Cochain L n :=
  LinearMap.pi (φ := fun s : Simplex X n => Fiber L s)
    fun s => test L s (n+1) (prism U s)

lemma H_gen (s : Simplex X n) (a : Fiber L s) :
    H U L n (generator L s a) = act L s (n+1) (prism U s) a := by
  unfold H generator
  rw [DirectSum.toModule_lof]

lemma K_eval (s : Simplex X n) (b : Cochain L (n+1)) :
    K U L n b s = test L s (n+1) (prism U s) b := rfl

lemma prism_zero {s : Simplex X n} (h : small U s) : prism U s = 0 := by
  unfold prism
  rw [depth_zero U h, iterateHomotopy_zero]

lemma act_mem (s : Simplex X n) (c : C n k) (a : Fiber L s)
    (W : Submodule R (Chain L k))
    (h : ∀ q ∈ c.support, ∀ x, generator L (post s q) x ∈ W) :
    act L s k c a ∈ W := by
  unfold act
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  apply W.sum_mem
  intro q hq
  rw [LinearMap.smul_apply, LinearMap.comp_apply]
  exact W.toAddSubgroup.zsmul_mem (h q hq _) _

lemma test_eq_zero (s : Simplex X n) (c : C n k) (b : Cochain L k)
    (h : ∀ q ∈ c.support, b (post s q) = 0) :
    test L s k c b = 0 := by
  unfold test
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro q hq
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, h q hq,
    map_zero, smul_zero]

lemma small_post (s : Simplex X n) (c : C n k)
    (hc : c ∈ smallModule ℤ (cover U s) k) (q : Simplex (D n) k) (hq : q ∈ c.support) :
    small U (post s q) := by
  obtain ⟨i,hi⟩ := (show IsSmall _ c from hc) q hq
  exact ⟨i, fun x => hi ⟨x,rfl⟩⟩

section Relative
variable (P : Pair.{w}) (V : OpenCover P.space ι) (A : System.{u,v} R P.space)

abbrev Q (n : ℕ) := (supported P A n).mkQ
abbrev d (n : ℕ) := relativeBoundary P A n
abbrev δ (n : ℕ) := relativeCoboundary P A n

def relH (n : ℕ) : RelativeChain P A n →ₗ[R] RelativeChain P A (n+1) :=
  (supported P A n).mapQ (supported P A (n+1)) (H V A n) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,a,rfl⟩
    change H V A n (generator A s a) ∈ supported P A (n+1)
    rw [H_gen]
    apply act_mem
    intro q _ x
    exact Submodule.subset_span ⟨post s q, fun y => hs (realize q y), x, rfl⟩)

def relK (n : ℕ) : RelativeCochain P A (n+1) →ₗ[R] RelativeCochain P A n :=
  (K V A n).restrict (by
    intro b hb s hs
    apply test_eq_zero
    exact fun q _ => hb (post s q) (fun y => hs (realize q y)))

lemma dQ (c : Chain A (n+1)) :
    d P A n (Q P A (n+1) c) = Q P A n (boundary A n c) := rfl

lemma hQ (c : Chain A n) :
    relH P V A n (Q P A n c) = Q P A (n+1) (H V A n c) := rfl

lemma part_gen {s : Simplex P.space n} (hs : small V s) (a : Fiber A s) :
    Q P A n (generator A s a) ∈ part P V A n :=
  Submodule.subset_span ⟨s,hs,a,rfl⟩

lemma part_d : part P V A (n+1) ≤ (part P V A n).comap (d P A n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,a,rfl⟩
  change d P A n (Q P A (n+1) (generator A s a)) ∈ part P V A n
  rw [dQ, Compare.boundary_gen, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul]
  exact (part P V A n).toAddSubgroup.zsmul_mem (part_gen P V A (small_face V hs i) _) _

lemma part_h : part P V A n ≤ LinearMap.ker (relH P V A n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,a,rfl⟩
  change relH P V A n (Q P A n (generator A s a)) = 0
  rw [hQ,H_gen,prism_zero V hs,map_zero,LinearMap.zero_apply,map_zero]

lemma null_d (b : RelativeCochain P A n) (hb : b ∈ nullPart P V A n) :
    δ P A n b ∈ nullPart P V A (n+1) := by
  intro s hs
  change coboundary A n b.val s = 0
  rw [Compare.coboundary_eval]
  apply Finset.sum_eq_zero
  intro i _
  rw [hb _ (small_face V hs i), map_zero, smul_zero]

lemma null_k (b : RelativeCochain P A (n+1)) :
    relK P V A n b ∈ nullPart P V A n := by
  intro s hs
  change test A s (n+1) (prism V s) b.val = 0
  rw [prism_zero V hs,map_zero,LinearMap.zero_apply]

def projC (n : ℕ) : RelativeChain P A n →ₗ[R] RelativeChain P A n :=
  match n with
  | 0 => LinearMap.id + (d P A 0).comp (relH P V A 0)
  | m+1 => LinearMap.id + (d P A (m+1)).comp (relH P V A (m+1)) +
      (relH P V A m).comp (d P A m)

def projB (n : ℕ) : RelativeCochain P A n →ₗ[R] RelativeCochain P A n :=
  match n with
  | 0 => LinearMap.id + (relK P V A 0).comp (δ P A 0)
  | m+1 => LinearMap.id + (relK P V A (m+1)).comp (δ P A (m+1)) +
      (δ P A m).comp (relK P V A m)

lemma act_small (s : Simplex P.space n) (a : Fiber A s) (c : C n n)
    (hc : c ∈ smallModule ℤ (cover V s) n) :
    Q P A n (act A s n c a) ∈ part P V A n :=
  act_mem A s c a ((part P V A n).comap (Q P A n))
    fun q hq x => part_gen P V A (small_post V s c hc q hq) x

lemma proj_gen (s : Simplex P.space n) (a : Fiber A s) :
    projC P V A n (Q P A n (generator A s a)) ∈ part P V A n := by
  cases n with
  | zero =>
    have h := act_small P V A s a _ (corrected_zero V s)
    simp only [map_add, LinearMap.add_apply, act_unit, act_bd] at h
    simp only [projC, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      hQ, H_gen, dQ]
    exact h
  | succ n =>
    have h := act_small P V A s a _ (corrected V s)
    simp only [map_add, LinearMap.add_apply, act_unit, act_bd, map_sum, map_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply, act_inj] at h
    simp only [projC, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      hQ, dQ, H_gen, Compare.boundary_gen, map_sum, map_zsmul]
    exact h

lemma proj_small (c : RelativeChain P A n) : projC P V A n c ∈ part P V A n := by
  obtain ⟨x,rfl⟩ := (supported P A n).mkQ_surjective c
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | of s a => exact proj_gen P V A s a

lemma proj_null (b : RelativeCochain P A n) (hb : b ∈ nullPart P V A n) :
    projB P V A n b = 0 := by
  have he (s : Simplex P.space n) (c : C n n) (hc : c ∈ smallModule ℤ (cover V s) n) :
      test A s n c b.val = 0 :=
    test_eq_zero A s c b.val fun q hq => hb _ (small_post V s c hc q hq)
  apply Subtype.ext
  funext s
  cases n with
  | zero =>
    have h := he s _ (corrected_zero V s)
    simp only [map_add, LinearMap.add_apply, test_unit, test_bd] at h
    exact h
  | succ n =>
    have h := he s _ (corrected V s)
    simp only [map_add, LinearMap.add_apply, test_unit, test_bd, map_sum, map_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply, test_inj] at h
    change b.val s + K V A (n+1) (coboundary A (n+1) b.val) s +
      coboundary A n (K V A n b.val) s = 0
    rw [Compare.coboundary_eval]
    exact h

lemma dd (n : ℕ) (c : RelativeChain P A (n+2)) :
    d P A n (d P A (n+1) c) = 0 :=
  (Compare.pairs P A n).1.2.2.1 c

lemma δδ (n : ℕ) (b : RelativeCochain P A n) :
    δ P A (n+1) (δ P A n b) = 0 :=
  (Compare.pairs P A n).1.2.2.2.1 b

lemma projC_comm (n : ℕ) (c : RelativeChain P A (n+1)) :
    d P A n (projC P V A (n+1) c) = projC P V A n (d P A n c) := by
  cases n <;> simp only [projC, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    map_add, dd, map_zero, add_zero]

lemma projB_comm (n : ℕ) (b : RelativeCochain P A n) :
    δ P A n (projB P V A n b) = projB P V A (n+1) (δ P A n b) := by
  cases n <;> simp only [projB, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    map_add, δδ, map_zero, add_zero]

lemma proj_fix (c : RelativeChain P A n) (hc : c ∈ part P V A n) :
    projC P V A n c = c := by
  have h : relH P V A n c = 0 := part_h P V A hc
  cases n with
  | zero =>
    simp only [projC, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      h, map_zero, add_zero]
  | succ n =>
    have e : relH P V A n (d P A n c) = 0 :=
      part_h P V A (show d P A n c ∈ part P V A n from part_d P V A hc)
    simp only [projC, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      h, e, map_zero, add_zero]

lemma proj_mod (b : RelativeCochain P A n) :
    b - projB P V A n b ∈ nullPart P V A n := by
  cases n with
  | zero =>
    simp only [projB, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      sub_add_cancel_left]
    exact Submodule.neg_mem _ (null_k P V A _)
  | succ n =>
    simp only [projB, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      add_assoc, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.add_mem _ (null_k P V A _)
      (null_d P V A _ (null_k P V A b)))

lemma chains_result : chains P V A := by
  refine ⟨fun _ _ hc => part_d P V A hc, projC P V A, fun n => -relH P V A n,
    fun _ => proj_small P V A, ?_, projC_comm P V A, ?_, ?_⟩
  · intro n c hc
    refine ⟨proj_fix P V A c hc, ?_⟩
    rw [LinearMap.neg_apply, show relH P V A n c = 0 from part_h P V A hc, neg_zero]
  · intro c
    simp only [projC, d, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, map_neg]
    abel
  · intro n c
    simp only [projC, d, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, map_neg]
    abel

lemma cochains_result : cochains P V A := by
  refine ⟨fun _ => null_d P V A, projB P V A, fun n => -relK P V A n,
    fun _ => proj_mod P V A, ?_, fun _ => proj_null P V A, projB_comm P V A, ?_, ?_⟩
  · intro n b
    exact Submodule.neg_mem _ (null_k P V A b)
  · intro b
    simp only [projB, δ, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.neg_apply]
    abel
  · intro n b
    simp only [projB, δ, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, map_neg]
    abel

/-- Coordinates on small simplices outside the subspace. Values on small
simplices in the subspace are forced to be zero. -/
abbrev Outside (n : ℕ) := {s : Simplex P.space n // small V s ∧ ¬ inside P s}

def restriction (n : ℕ) :
    RelativeCochain P A n →ₗ[R] ((s : Outside P V n) → Fiber A s.val) where
  toFun b s := b.val s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restriction_ker (n : ℕ) :
    LinearMap.ker (restriction P V A n) = nullPart P V A n := by
  ext b
  rw [LinearMap.mem_ker]
  constructor
  · intro h s hs
    by_cases ha : inside P s
    · exact b.property s ha
    exact congrFun h ⟨s,hs,ha⟩
  · intro h
    funext s
    exact h _ s.property.1

lemma restriction_surjective (n : ℕ) : Function.Surjective (restriction P V A n) := by
  intro b
  let e : Cochain A n := fun s =>
    if h : small V s ∧ ¬ inside P s then b ⟨s,h⟩ else 0
  have he : e ∈ vanishing P A n := by
    intro s hs
    simp [e, hs]
  refine ⟨⟨e,he⟩, ?_⟩
  funext s
  change e s.val = b s
  simp [e, s.property]

def smallCoordinates (n : ℕ) :
    (RelativeCochain P A n ⧸ nullPart P V A n) ≃ₗ[R]
      ((s : Outside P V n) → Fiber A s.val) :=
  (Submodule.quotEquivOfEq _ _ (restriction_ker P V A n).symm).trans
    ((restriction P V A n).quotKerEquivOfSurjective (restriction_surjective P V A n))

end Relative

theorem comparison : comparisonType.{u,v,w,t} := by
  intro R inst ι P U L
  exact ⟨chains_result P U L, cochains_result P U L⟩

end JointTopology.LocalSmall
