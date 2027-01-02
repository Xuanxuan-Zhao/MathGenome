import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.HurewiczOne
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamBoundarySum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ConeSwitch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamSphereCup
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamBoundaryTests

noncomputable section
namespace IndexGeometry.TOP08.SeamBoundarySum
open SimpleMaps KernelSpec Preferred TubeSpec
open SeamTopSpec hiding sign
open KernelDualitySpec hiding Geometric
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {G : Type} [Group G] {k m : ℕ} {U V T A C Q R : Chains G}
section OnBoundary
open LocalSpec P202.Cellular
open KernelDuality.Faces DualCells DeckSpec P202Specs.Topology
open SmoothPDSpec (push)
open P202Specs.SingularChains (boundary)
variable {X Y : TopCat.{0}} {f : C(X,Y)} {b : Y} {O K : Set X}
/-- Replace the lifted boundary by representatives downstairs, allowing a
filling supported over the relative subcomplex. -/
theorem boundaryReplace [CWStructure Y] [ConnectedSpace Y] (u v : Test (DeckSpec.Space f b) (Pi1 Y b) k)
    (gu : Good (X := X) (Y := Y) O u) (gv : Good (X := X) (Y := Y) O v)
    (hu : cob u = 0) (hv : Good (X := X) (Y := Y) K (cob v))
    (w z : ZChain (DeckSpec.Space f b) (k+k)) (c : ZChain (DeckSpec.Space f b) (k+k+1))
    (hc : Singular.π X K (k+k+1) (push (down (X := X) (Y := Y) f b) (k+k+1) c) = 0)
    (he : Singular.π X O (k+k) (push (down (X := X) (Y := Y) f b) (k+k)
      (w-z-(show ZChain (DeckSpec.Space f b) (k+k) from
        boundary ℤ ℤ (TopCat.of (DeckSpec.Space f b)) (k+k) c))) = 0) :
    pair w rfl u v = pair z rfl u v := by
  have zero := descend gu hv (.inr Set.Subset.rfl) (by omega : k+(k+1)=k+k+1) c hc
  have h := descend gu gv (.inr Set.Subset.rfl) rfl _ he
  let F : ZChain (DeckSpec.Space f b) (k+k) →ₗ[ℤ] RingOf (Pi1 Y b) :=
    Finsupp.llift _ ℤ ℤ _ fun s => DeckSpec.bar (u (front (rfl : k+k=k+k) s)) *
      v (back (rfl : k+k=k+k) s)
  have hF (x) : F x = pair x rfl u v := rfl
  rw [← hF,map_sub,map_sub,hF,hF,hF,← pair_boundary,hu,zero] at h
  simpa [pair,sub_eq_zero] using h
end OnBoundary

section OrientedBoundary
open DualCells FlagComparison SmoothBoundaryOrientation LocalSpec
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open JointTopology.Homotopy KTheoryFoundations.EquivariantPrismChainsSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion HRel.Spec C1_2.Spec
open P202.Cellular P202Specs.Topology KTheoryFoundations.RelativeObstructionStages
open CutExteriorCap

lemma orientedChain {X : Type} [TopologicalSpace X] {K : Set X} {n : ℕ}
    (x : TubeTarget.Cy K (n+1))
    (h : PDSpec.boundaryOrientation.{0,0} (X := TopCat.of X) K (n+1) (PDSpec.cls x)) :
    ∃ (b : TubeTarget.Cy (∅ : Set K) n) (t : ZChain X (n+1)),
      PDSpec.orientedSpace.{0,0} (TopCat.of K) n (PDSpec.cls b) ∧
      Singular.π (TopCat.of X) K (n+1) t = 0 ∧
      integralD X n x.val = includeChain K n b.val + integralD X n t := by
  obtain ⟨_,⟨z,b,hz,rfl,eq⟩,ori⟩ := h
  obtain ⟨w,hw⟩ := representative_difference x z hz.symm
  refine ⟨b,x.val-z.val-integralD X (n+1) w,ori,(support_iff K _).mp hw,?_⟩
  change integralD X n z.val = includeChain K n b.val at eq
  rw [map_sub,map_sub,integralD_squared,eq,sub_zero,add_sub_cancel]

theorem exteriorBoundary {X : TopCat.{0}} {ξ : Oriented X}
    (P : Representative (2*k+1) ξ) (a : Fin m → Tube P.M (k+1) (k+1))
    (hi : Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2))
    (T : SimpleSpec.SmoothPair P.M (bd P.M)) : letI := T.cw
    ∀ (U S V : Subcomplex P.M), U.carrier = unionTubes a → S.carrier = seam a →
    V.carrier = exterior a →
    letI := subcomplexCWStructure V
    ∀ (K : Subcomplex V), K.carrier = (inclusion V) ⁻¹' (S.carrier ∪ T.sub.carrier) →
    ∀ x : TubeTarget.Cy K.carrier (2*k+1), CutExteriorClassSpec.Restricts P U V K x →
    ∃ (b : TubeTarget.Cy (∅ : Set K.carrier) (2*k)) (t : ZChain V (2*k+1)),
      PDSpec.orientedSpace.{0,0} (TopCat.of K.carrier) (2*k) (PDSpec.cls b) ∧
      Singular.π (TopCat.of V) K.carrier (2*k+1) t = 0 ∧
      integralD V (2*k) x.val = includeChain K.carrier (2*k) b.val + integralD V (2*k) t := by
  let := T.cw
  intro U S V hu hs hv
  let := subcomplexCWStructure V
  intro K hK x hx
  rw [T.carrier] at hK
  have fund := restrictedFundamental P a hi U S V hu hs hv K hK x hx
    (ambientFundamental P (by omega))
  let : CompactSpace P.M := P.compact
  let : CompactSpace V := isCompact_iff_compactSpace.mp
    (show IsCompact V.carrier by rw [hv]; exact isClosed_closure.isCompact)
  apply orientedChain x
  suffices hp : Presented (2*k) K from (simpleOfPresented hp x fund).1.2.2
  let tri : Subdivision.Tri P.M := ⟨T.V,T.K,T.finite,T.h,T.cells,T.interiors⟩
  refine presentOfCharts tri V P.dim K T.smooth ?_
  rw [hK,hs]
  obtain ⟨bands,away⟩ := exteriorBands P.dim hi
  intro y
  classical
  exact if hy : y.val ∈ seam a then seamPatch bands away P.dim hi V hv y hy
    else oldPatch P.dim hi V hv y hy
end OrientedBoundary
section LiftBoundary
open KernelDuality.Faces DualCells P202.Cellular P202Specs.Topology LocalSpec FlagComparison
open SmoothPDSpec (push)

theorem pairOnBoundary {X Y : TopCat.{0}} [CWStructure Y] [ConnectedSpace Y]
    {f : C(X,Y)} {b : Y} {O K : Set X}
    (u v : Test (DeckSpec.Space f b) (Pi1 Y b) k)
    (gu : Good (X := X) (Y := Y) O u) (gv : Good (X := X) (Y := Y) O v)
    (hu : cob u = 0) (hv : Good (X := X) (Y := Y) K (cob v))
    (w : ZChain (DeckSpec.Space f b) (k+k+1))
    (z : ZChain (DeckSpec.Space f b) (k+k)) (t : ZChain X (k+k+1))
    (ht : Singular.π X K (k+k+1) t = 0)
    (he : integralD X (k+k) (push (down (X := X) (Y := Y) f b) (k+k+1) w) =
      (show ZChain X (k+k) from push (down (X := X) (Y := Y) f b) (k+k) z) + integralD X (k+k) t) :
    pair (integralD _ (k+k) w) rfl u v = pair z rfl u v := by
  obtain ⟨c,hc⟩ := KernelDuality.liftChain (X := X) (Y := Y) f b t
  let F := down (X := X) (Y := Y) f b
  change push F (k+k+1) c = t at hc
  refine boundaryReplace u v gu gv hu hv _ z c (by erw [hc]; exact ht) ?_
  · have eq (a) : push F (k+k) (integralD _ (k+k) a) =
        integralD X (k+k) (push F (k+k+1) a) := (TubeTarget.abs_d F _ a).symm
    let L : ZChain (DeckSpec.Space f b) (k+k) →ₗ[ℤ] ZChain X (k+k) := push F _
    have hz : L (integralD _ (k+k) w - z - integralD _ (k+k) c) = 0 := by
      have e (a) : L (integralD _ (k+k) a) = integralD X (k+k) (push F (k+k+1) a) := eq a
      rw [map_sub,map_sub,e,e,hc]
      change integralD X (k+k) (push F (k+k+1) w) = L z + integralD X (k+k) t at he
      rw [he,add_sub_cancel_left,sub_self]
    exact (congrArg (Singular.π X O (k+k)) hz).trans (map_zero _)
end LiftBoundary

namespace Components
open DualCells FlagComparison FlagCap P202Specs.SingularChains
open Classical
open P202Specs.AlexanderWhitney CategoryTheory
open scoped Simplicial
variable {X : Type} [TopologicalSpace X] {n : ℕ}

abbrev integers (X : Type) [TopologicalSpace X] := trivialSystem X ℤ
def pack (X : Type) [TopologicalSpace X] (n : ℕ) :
    ZChain X n →ₗ[ℤ] Cn (integers X) n :=
  Finsupp.linearCombination ℤ fun s => incl (integers X) s (1 : ℤ)

def unpack (X : Type) [TopologicalSpace X] (n : ℕ) :
    Cn (integers X) n →ₗ[ℤ] ZChain X n :=
  DirectSum.toModule ℤ _ _ fun s => Finsupp.lsingle s

lemma unpack_incl (s : S X n) (j : ℤ) :
    unpack X n (incl (integers X) s j) = Finsupp.single s j := by
  unfold unpack incl LocalSpec.insertCoeff
  rw [DirectSum.toModule_lof]
  rfl

lemma pack_one (s : S X n) :
    pack X n (Finsupp.single s 1) = incl (integers X) s (1 : ℤ) := by
  rw [pack,Finsupp.linearCombination_single,one_smul]

lemma onSingles {M : Type} [AddCommGroup M] (a b : ZChain X n →ₗ[ℤ] M)
    (h : ∀ s, a (Finsupp.single s 1) = b (Finsupp.single s 1)) :
    a = b := by
  apply Finsupp.lhom_ext
  intro s r
  rw [show Finsupp.single s r = r • Finsupp.single s (1 : ℤ) by simp,
    map_zsmul,map_zsmul,h]

lemma unpack_pack (x : ZChain X n) : unpack X n (pack X n x) = x := by
  have eq : unpack X n ∘ₗ pack X n = LinearMap.id :=
    onSingles _ _ fun s => by rw [LinearMap.comp_apply,pack_one,unpack_incl]; rfl
  exact DFunLike.congr_fun eq x

lemma pack_d (x : ZChain X (n+1)) :
    d (integers X) n (pack X (n+1) x) = pack X n (integralD X n x) := by
  have eq : d (integers X) n ∘ₗ pack X (n+1) = pack X n ∘ₗ integralD X n := by
    apply onSingles
    intro s
    simp only [LinearMap.comp_apply,pack_one,d_incl,integralD_one,map_sum,map_zsmul]
    rfl
  exact DFunLike.congr_fun eq x

lemma unpack_d (x : Cn (integers X) (n+1)) :
    unpack X n (d (integers X) n x) = integralD X n (unpack X (n+1) x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | of s j =>
    change unpack X n (d (integers X) n (incl (integers X) s j)) =
      integralD X n (unpack X (n+1) (incl (integers X) s j))
    rw [d_incl,unpack_incl,map_sum]
    simp only [map_zsmul,unpack_incl]
    exact (P202.SingularChains.boundary_single ℤ ℤ (TopCat.of X) n s j).symm

lemma fullBack (s : S X n) : back (Nat.zero_add n) s = s := by
  have e : intervalInclusion 0 n n (Nat.zero_add n).le = 𝟙 _ := by
    ext i
    change 0 + i.val = i.val
    omega
  unfold back interval
  rw [e,op_id,CategoryTheory.Functor.map_id]
  rfl

def weighted (a : S X 0 → ℤ) (n : ℕ) : ZChain X n →ₗ[ℤ] ZChain X n :=
  Finsupp.linearCombination ℤ fun s => Finsupp.single s (a (front (Nat.zero_add n) s))

lemma unpack_cap (a : S X 0 → ℤ) (z : ZChain X n) :
    unpack X n (PDSpec.cap (X := TopCat.of X) (integers X) (Nat.zero_add n) a z) =
    weighted a n z := by
  rw [SmoothBoundaryOrientation.caps]
  unfold cap
  simp only [Finsupp.sum,map_sum,map_zsmul,term,unpack_incl,fullBack]
  rw [weighted,Finsupp.linearCombination_apply]
  rfl

theorem topSpans (b : TubeTarget.Cy (∅ : Set X) (n+1))
    (hb : PDSpec.orientedSpace.{0,0} (TopCat.of X) (n+1) (PDSpec.cls b))
    (x : ZChain X (n+1)) (hx : integralD X n x = 0) :
    ∃ (a : S X 0 → ℤ) (w : ZChain X (n+2)), (∀ s : S X 1, a (face 0 s) = a (face 1 s)) ∧
      x - weighted a (n+1) b.val = integralD X (n+1) w := by
  have hc : PDSpec.cycle (X := TopCat.of X) (integers X) ∅ (n+1) (pack X (n+1) x) := by
    rw [SmoothBoundaryOrientation.cycles_iff]
    change onSet _ _ (d _ _ _) 
    rw [pack_d,hx,map_zero]
    exact fun _ _ => rfl
  obtain ⟨a,ha,w,hw⟩ :=
    ((hb b rfl (integers X)).1.1 0 (n+1) (Nat.zero_add _)).2 _ hc
  refine ⟨a,unpack X (n+2) w,?_,?_⟩
  · intro s
    have h := congrFun ha.2 s
    change (∑ i : Fin 2, (-1 : ℤ)^i.val • (show ℤ from a (face i s))) = 0 at h
    rw [Fin.sum_univ_two] at h
    apply sub_eq_zero.mp
    simpa [sub_eq_add_neg] using h
  · have h : pack X (n+1) x - PDSpec.cap (X := TopCat.of X) (integers X)
        (Nat.zero_add (n+1)) a b.val = d (integers X) (n+1) w := by
      apply sub_eq_zero.mp
      ext s
      exact hw s (fun h => h (base _))
    have e := congrArg (unpack X (n+1)) h
    rw [map_sub,unpack_pack,unpack_cap,unpack_d] at e
    exact e


open P202.HurewiczOne P202Specs.HurewiczOne

lemma coeff_path (a : S X 0 → ℤ) (ha : ∀ s : S X 1, a (face 0 s) = a (face 1 s))
    (s t : S X 0) (p : Path (pt s) (pt t)) : a s = a t := by
  have he (r : S X 0) : pointSimplex (X := TopCat.of X) (pt r) = r := by
    apply (simplexEquiv (TopCat.of X) 0).injective
    rw [simplexEquiv_point]
    ext x
    rw [zero_unique x]
    rfl
  have e := ha (pathSimplex (X := TopCat.of X) p)
  rw [face_path_zero,face_path_one,he,he] at e
  exact e.symm

def part (A : Set X) (n : ℕ) : ZChain X n →ₗ[ℤ] ZChain X n :=
  Finsupp.linearCombination ℤ fun s => if inside A s then Finsupp.single s 1 else 0

lemma part_one (A : Set X) (s : S X n) :
    part A n (Finsupp.single s 1) = if inside A s then Finsupp.single s 1 else 0 := by
  rw [part,Finsupp.linearCombination_single,one_smul]

lemma part_supported (A : Set X) (x : ZChain X n) : supported A (part A n x) := by
  intro s hs
  by_contra h
  apply (Finsupp.mem_support_iff.mp hs)
  conv_lhs => rw [← x.sum_single,Finsupp.sum,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [part,Finsupp.linearCombination_single]
  by_cases ht : inside A t
  · simp [ht,show t ≠ s from fun e => h (e ▸ ht)]
  simp [ht]

lemma part_eq {A : Set X} {x : ZChain X n} (hx : supported A x) : part A n x = x := by
  conv_lhs => rw [← x.sum_single,Finsupp.sum,map_sum]
  refine Eq.trans ?_ x.sum_single
  apply Finset.sum_congr rfl
  intro s hs
  rw [part,Finsupp.linearCombination_single,ite_eq_left (hx s hs)]
  simp

lemma insideOfPoint {A : Set X} (hA : IsClopen A) (s : S X n)
    (x : DualCells.D n) (hx : eval s x ∈ A) : inside A s := by
  have H := (hA.preimage (eval s).continuous).eq_univ ⟨x,hx⟩
  intro y
  exact (show y ∈ (eval s) ⁻¹' A by rw [H]; trivial)

lemma part_d {A : Set X} (hA : IsClopen A) (x : ZChain X (n+1)) :
    part A n (integralD X n x) = integralD X n (part A (n+1) x) := by
  have eq : part A n ∘ₗ integralD X n = integralD X n ∘ₗ part A (n+1) := by
    apply onSingles
    intro s
    have h (i : Fin (n+2)) : inside A (face i s) ↔ inside A s :=
      ⟨fun e => insideOfPoint hA s (faceInclusion i (base n)) (e (base n)),
       fun e t => e (faceInclusion i t)⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,part_one,integralD_one,map_sum]
    split <;> simp_all only [map_zsmul,part_one,ite_true,ite_false,integralD_one,map_zero,
      smul_zero,Finset.sum_const_zero]
  exact DFunLike.congr_fun eq x

lemma part_weight {A : Set X} [PathConnectedSpace A]
    (a : S X 0 → ℤ) (ha : ∀ s : S X 1, a (face 0 s) = a (face 1 s)) :
    ∃ j : ℤ, ∀ x : ZChain X n, part A n (weighted a n x) = j • part A n x := by
  obtain ⟨y⟩ := (inferInstance : Nonempty A)
  let t := pointSimplex (X := TopCat.of X) y.val
  refine ⟨a t,?_⟩
  have eq : part A n ∘ₗ weighted a n = a t • part A n := by
    apply onSingles
    intro s
    rw [LinearMap.comp_apply,weighted,Finsupp.linearCombination_single,one_smul,
      LinearMap.smul_apply,part_one,part,Finsupp.linearCombination_single]
    split
    next hs =>
        have h₁ : pt (front (Nat.zero_add n) s) ∈ A := hs _
        have h₂ : pt t ∈ A := by
          unfold DualCells.pt DualCells.eval t
          rw [simplexEquiv_point]
          exact y.property
        let p := PathConnectedSpace.somePath (⟨_,h₁⟩ : A) ⟨_,h₂⟩
        rw [coeff_path a ha _ t (p.map continuous_subtype_val)]
    · simp
  exact fun x => DFunLike.congr_fun eq x


open TubeTarget (absPush abs_comp abs_id abs_d)
variable {Z : Type} [TopologicalSpace Z]

def summand {A : Set X} (e : Z ≃ₜ A) : C(Z,X) :=
  ⟨fun z => (e z).val, continuous_subtype_val.comp e.continuous⟩

abbrev sendChain (f : C(Z,X)) (n : ℕ) : ZChain Z n →ₗ[ℤ] ZChain X n := absPush f n
lemma sendChain_d (f : C(Z,X)) (z : ZChain Z (n+1)) :
    integralD X n (sendChain f (n+1) z) = sendChain f n (integralD Z n z) := abs_d f n z
lemma sendChain_comp {W : Type} [TopologicalSpace W] (f : C(Z,X)) (g : C(X,W)) (z : ZChain Z n) :
    sendChain (g.comp f) n z = sendChain g n (sendChain f n z) := abs_comp f g n z
abbrev continuousOf (e : Z ≃ₜ X) : C(Z,X) := ⟨e,e.continuous⟩
lemma push_homeo (e : Z ≃ₜ X) (x : ZChain X n) :
    sendChain (continuousOf e) n (sendChain (continuousOf e.symm) n x) = x := by
  rw [← sendChain_comp,show (continuousOf e).comp (continuousOf e.symm) = ContinuousMap.id X
    from ContinuousMap.ext e.apply_symm_apply]; exact abs_id n x

lemma summand_injective {A : Set X} (e : Z ≃ₜ A) (n : ℕ) :
    Function.Injective (sendChain (summand e) n) := by
  intro x y h
  have eq (v : ZChain Z n) : sendChain (summand e) n v =
      includeChain A n (sendChain (continuousOf e) n v) :=
    abs_comp (continuousOf e) (SmoothBoundaryOrientation.inc A) n v
  have hi : Function.Injective (includeChain A n) :=
    P202.RelativeSingularChains.inclusion_injective ℤ ℤ (subPair A) n
  rw [eq,eq] at h
  have r := congrArg (sendChain (continuousOf e.symm) n) (hi h)
  exact (push_homeo e.symm x).symm.trans (r.trans (push_homeo e.symm y))

lemma summand_lift {A : Set X} (e : Z ≃ₜ A) (x : ZChain X n) :
    ∃ y : ZChain Z n, sendChain (summand e) n y = part A n x := by
  obtain ⟨u,hu⟩ := include_lift (part_supported A x)
  refine ⟨sendChain (continuousOf e.symm) n u,?_⟩
  exact (abs_comp (continuousOf e) (SmoothBoundaryOrientation.inc A) n _).trans
    ((congrArg (includeChain A n) (push_homeo e u)).trans hu)

lemma absoluteClosed (b : TubeTarget.Cy (∅ : Set X) (n+1)) :
    integralD X n b.val = 0 := by
  have h := SmoothBoundaryOrientation.representative_cycle b
  change supported ∅ (integralD X n b.val) at h
  ext s
  exact (sup_iff _).mp h s (fun t => t (base _))

def Spans (z : ZChain Z (n+1)) : Prop :=
  ∀ x : ZChain Z (n+1), integralD Z n x = 0 →
    ∃ (j : ℤ) (w : ZChain Z (n+2)), x - j • z = integralD Z (n+1) w

theorem componentGenerator {A : Set X} [PathConnectedSpace A]
    (hA : IsClopen A) (e : Z ≃ₜ A)
    (b : TubeTarget.Cy (∅ : Set X) (n+1))
    (hb : PDSpec.orientedSpace.{0,0} (TopCat.of X) (n+1) (PDSpec.cls b)) :
    ∃ z : ZChain Z (n+1), sendChain (summand e) (n+1) z = part A (n+1) b.val ∧
      integralD Z n z = 0 ∧ Spans z := by
  obtain ⟨z,hz⟩ := summand_lift e b.val
  refine ⟨z,hz,?_,?_⟩
  · apply summand_injective e n
    rw [← sendChain_d,hz,← part_d hA,absoluteClosed,map_zero,map_zero]
  intro x hx
  have hc : integralD X n (sendChain (summand e) (n+1) x) = 0 := by
    rw [sendChain_d,hx,map_zero]
  obtain ⟨a,w,ha,hw⟩ := topSpans b hb _ hc
  obtain ⟨j,hj⟩ := part_weight (n := n+1) (A := A) a ha
  obtain ⟨v,hv⟩ := summand_lift e w
  refine ⟨j,v,?_⟩
  have hs : supported A (sendChain (summand e) (n+1) x) := by
    have eq : sendChain (summand e) (n+1) x =
        includeChain A (n+1) (sendChain (continuousOf e) (n+1) x) :=
      abs_comp (continuousOf e) (SmoothBoundaryOrientation.inc A) _ x
    rw [eq]
    apply include_supported
  have h := congrArg (part A (n+1)) hw
  rw [map_sub,part_eq hs,hj,part_d hA] at h
  apply summand_injective e (n+1)
  rw [map_sub,map_zsmul,hz,← sendChain_d,hv]
  exact h
lemma partition (B : Set X) (A : Fin m → Set X)
    (h : ∀ i, IsClopen (A i)) (cov : ∀ x, x ∈ B ∨ ∃ i, x ∈ A i)
    (dis : ∀ i, Disjoint B (A i)) (inj : ∀ i j x, x ∈ A i → x ∈ A j → i = j)
    (x : ZChain X n) : x = part B n x + ∑ i, part (A i) n x := by
  have e : (LinearMap.id : ZChain X n →ₗ[ℤ] _) = part B n + ∑ i, part (A i) n := by
    apply onSingles
    intro s
    rw [LinearMap.id_apply,LinearMap.add_apply,LinearMap.sum_apply,part_one]
    by_cases hb : inside B s
    · rw [ite_eq_left hb,Finset.sum_eq_zero,add_zero]
      intro i _
      exact (part_one _ _).trans (ite_eq_right fun hi =>
        Set.disjoint_left.mp (dis i) (hb (base _)) (hi (base _)))
    rw [ite_eq_right hb,zero_add]
    obtain ⟨y,hy⟩ := not_forall.mp hb
    obtain ⟨i,hi⟩ := (cov _).resolve_left hy
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),part_one,
      ite_eq_left (insideOfPoint (h i) _ y hi)]
    intro j _ hji
    exact (part_one _ _).trans (ite_eq_right fun hj => hji (inj j i _ (hj y) hi))
  simpa only [LinearMap.id_apply,LinearMap.add_apply,LinearMap.sum_apply] using
    DFunLike.congr_fun e x

lemma clopenPartition {B : Set X} {A : Fin m → Set X}
    (hB : IsClosed B) (h : ∀ i, IsClosed (A i)) (cov : ∀ x, x ∈ B ∨ ∃ i, x ∈ A i)
    (dis : ∀ i, Disjoint B (A i)) (inj : ∀ i j x, x ∈ A i → x ∈ A j → i = j) :
    IsClopen B ∧ ∀ i, IsClopen (A i) := by
  have be : Bᶜ = ⋃ i, A i := by
    ext x
    rw [Set.mem_compl_iff,Set.mem_iUnion]
    exact ⟨(cov x).resolve_left,fun ⟨i,hi⟩ hx => Set.disjoint_left.mp (dis i) hx hi⟩
  refine ⟨⟨hB,isClosed_compl_iff.mp (by rw [be]; exact isClosed_iUnion_of_finite h)⟩,?_⟩
  intro i
  have ae : (A i)ᶜ = B ∪ ⋃ j : {j // j ≠ i}, A j.val := by
    ext x
    rw [Set.mem_compl_iff,Set.mem_union,Set.mem_iUnion]
    constructor
    · intro hx
      exact (cov x).imp_right fun ⟨j,hj⟩ => ⟨⟨j,fun e => hx (e ▸ hj)⟩,hj⟩
    · rintro (hx | ⟨j,hj⟩) hi
      · exact Set.disjoint_left.mp (dis i) hx hi
      exact j.property (inj _ _ _ hj hi)
  refine ⟨h i,isClosed_compl_iff.mp ?_⟩
  rw [ae]
  exact hB.union (isClosed_iUnion_of_finite fun j => h j.val)

theorem separate [T2Space X] [CompactSpace Z] [PathConnectedSpace Z]
    (B : Set X) (hB : IsClosed B) (i : Fin m → C(Z,X))
    (hi : Function.Injective fun z : Fin m × Z => i z.1 z.2)
    (cov : ∀ x, x ∈ B ∨ ∃ j, x ∈ Set.range (i j))
    (dis : ∀ j, Disjoint B (Set.range (i j)))
    (b : TubeTarget.Cy (∅ : Set X) (n+1))
    (hb : PDSpec.orientedSpace.{0,0} (TopCat.of X) (n+1) (PDSpec.cls b)) :
    ∃ (v : ZChain X (n+1)) (z : Fin m → ZChain Z (n+1)),
      b.val = v + ∑ j, sendChain (i j) (n+1) (z j) ∧ supported B v ∧
      integralD X n v = 0 ∧ ∀ j, integralD Z n (z j) = 0 ∧ Spans (z j) := by
  let A := fun j => Set.range (i j)
  have emb (j) : Topology.IsEmbedding (i j) :=
    ((i j).continuous.isClosedEmbedding (fun x y h =>
      congrArg Prod.snd (@hi (j,x) (j,y) h))).isEmbedding
  have inj (j l) (x : X) (hj : x ∈ A j) (hl : x ∈ A l) : j = l := by
    obtain ⟨u,rfl⟩ := hj
    obtain ⟨v,hv⟩ := hl
    exact congrArg Prod.fst (@hi (j,u) (l,v) hv.symm)
  obtain ⟨cl,h⟩ := clopenPartition hB
    (A := A) (fun j => (isCompact_range (i j).continuous).isClosed) cov dis inj
  have one (j) : ∃ z : ZChain Z (n+1), sendChain (i j) (n+1) z = part (A j) (n+1) b.val ∧
      integralD Z n z = 0 ∧ Spans z := by
    let e : Z ≃ₜ A j := (emb j).toHomeomorph
    let : PathConnectedSpace (A j) := e.pathConnectedSpace
    exact componentGenerator (h j) e b hb
  choose z hz using one
  refine ⟨part B (n+1) b.val,z,?_,part_supported _ _,?_,fun j => (hz j).2⟩
  · conv_lhs => rw [partition B A h cov dis inj b.val]
    simp only [fun j => (hz j).1]
  · rw [← part_d cl,absoluteClosed,map_zero]

section SeamPieces
open scoped ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open CoreSpec NormalSpec NormalMapSpec
variable {M : Manifold}

abbrev SpherePair (k : ℕ) := CoreSpec.Sphere (k+1) × CoreSpec.Sphere (k+1)

theorem seamPieces (hk : 2 ≤ k) (a : Fin m → Tube M (k+1) (k+1))
    (hd : M.dim = 2*k+1)
    (hi : Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2))
    (V : Set M) (hv : V = exterior a) (K : Set V)
    (hK : ∀ x : V, x ∈ K ↔ x.val ∈ seam a ∪ NormalMapSpec.bd M)
    (b : TubeTarget.Cy (∅ : Set K) (n+1))
    (hb : PDSpec.orientedSpace.{0,0} (TopCat.of K) (n+1) (PDSpec.cls b)) :
    ∃ (i : Fin m → C(SpherePair k,K)) (v : ZChain K (n+1))
      (z : Fin m → ZChain (SpherePair k) (n+1)),
      (∀ j t, (i j t).val.val = attach (a j) (t.1,rim t.2)) ∧
      b.val = v + ∑ j, sendChain (i j) (n+1) (z j) ∧
      supported (Set.ofPred fun x : ↥K => x.val.val ∈ NormalMapSpec.bd M) v ∧
      integralD K n v = 0 ∧ ∀ j, integralD (SpherePair k) n (z j) = 0 ∧ Spans (z j) := by
  have pc : PathConnectedSpace (CoreSpec.Sphere (k+1)) := by
    cases k with
    | zero => omega
    | succ l => exact P202.SpheresDisks.sphere_pathConnected l
  obtain ⟨_,_,_,inter,_,_,dis,_⟩ := Tubes.pieces a (by omega) (by omega) hi
  let f (j : Fin m) (t : SpherePair k) := attach (a j) (t.1,rim t.2)
  have seamMem (j) (t) : f j t ∈ seam a := ⟨(j,t),rfl⟩
  have hv' (j) (t) : f j t ∈ V := by
    rw [hv]
    exact (show f j t ∈ unionTubes a ∩ exterior a from inter.symm ▸ seamMem j t).2
  have cf (j) : Continuous (f j) :=
    (a j).embedded.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  let i (j : Fin m) : C(SpherePair k,K) :=
    ⟨fun t => ⟨⟨f j t,hv' j t⟩,(hK _).mpr (.inl (seamMem j t))⟩,
     ((cf j).subtype_mk _).subtype_mk _⟩
  let B := (Set.ofPred fun x : ↥K => x.val.val ∈ NormalMapSpec.bd M)
  have hB : IsClosed B := (M.model.isClosed_boundary (n := ∞) (by simp)).preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  have inj : Function.Injective (fun p : Fin m × SpherePair k => i p.1 p.2) := by
    rintro ⟨j,u,v⟩ ⟨l,x,y⟩ h
    have e := @hi (j,u,rim v) (l,x,rim y) (congrArg (fun t : K => t.val.val) h)
    exact Prod.ext (congrArg (fun t : Fin m × Face (k+1) (k+1) => t.1) e)
      (Prod.ext (congrArg (fun t : Fin m × Face (k+1) (k+1) => t.2.1) e)
        (Subtype.ext (congrArg (fun t : Fin m × Face (k+1) (k+1) => t.2.2.val) e)))
  have cov (x : K) : x ∈ B ∨ ∃ j, x ∈ Set.range (i j) := by
    rcases (hK x.val).mp x.property with ⟨⟨j,t⟩,ht⟩ | hx
    · exact .inr ⟨j,t,Subtype.ext (Subtype.ext ht)⟩
    exact .inl hx
  have sep (j) : Disjoint B (Set.range (i j)) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨t,rfl⟩
    exact Set.disjoint_left.mp dis hx ⟨(j,t.1,rim t.2),rfl⟩
  obtain ⟨v,z,hv',hd',hvz,hz⟩ := separate B hB i inj cov sep b hb
  exact ⟨i,v,z,fun _ _ => rfl,hv',hd',hvz,hz⟩

end SeamPieces

section PairPieces
open KernelDuality.Faces LocalSpec P202.Cellular P202Specs.Topology
variable {M Y : TopCat.{0}} [CWStructure Y] [ConnectedSpace Y]
  {f : C(M,Y)} {b : Y} {O K : Set M}

def evaluate (u v : Test Z G k) : ZChain Z (k+k) →ₗ[ℤ] DeckSpec.RingOf G :=
  Finsupp.llift _ ℤ ℤ _ fun s => DeckSpec.bar (u (front (rfl : k+k=k+k) s)) *
    v (back (rfl : k+k=k+k) s)

theorem pairPieces (u v : Test (DeckSpec.Space f b) (Pi1 Y b) k)
    (gu : Good (X := M) (Y := Y) O u) (gv : Good (X := M) (Y := Y) O v)
    (hu : cob u = 0) (hv : Good (X := M) (Y := Y) K (cob v))
    (w : ZChain (DeckSpec.Space f b) (k+k+1))
    (t : ZChain M (k+k+1)) (ht : Singular.π M K (k+k+1) t = 0)
    (i : Fin m → C(Z,K)) (z : Fin m → ZChain Z (k+k)) (old : ZChain K (k+k))
    (he : integralD M (k+k) (sendChain (down (X := M) (Y := Y) f b) (k+k+1) w) =
      includeChain K (k+k) (old + ∑ j, sendChain (i j) (k+k) (z j)) + integralD M (k+k) t)
    (lift : Fin m → C(Z,DeckSpec.Space f b)) (hl : ∀ j x, (lift j x).val.1 = (i j x).val)
    (r : ZChain (DeckSpec.Space f b) (k+k))
    (hr : sendChain (down (X := M) (Y := Y) f b) (k+k) r = includeChain K (k+k) old) :
    pair (integralD _ (k+k) w) rfl u v =
      pair r rfl u v + ∑ j, pair (z j) rfl (u ∘ SmoothCapTorsion.post (lift j))
        (v ∘ SmoothCapTorsion.post (lift j)) := by
  let F := down (X := M) (Y := Y) f b
  let a := fun j => sendChain (lift j) (k+k) (z j)
  have h (j) : sendChain F (k+k) (a j) = includeChain K (k+k) (sendChain (i j) (k+k) (z j)) := by
    dsimp only [a]
    rw [← sendChain_comp,show F.comp (lift j) = (SmoothBoundaryOrientation.inc K).comp (i j)
      from ContinuousMap.ext (hl j),sendChain_comp]
    rfl
  have e : integralD M (k+k) (sendChain F (k+k+1) w) =
      sendChain F (k+k) (r + ∑ j, a j) + integralD M (k+k) t := by
    rw [he,map_add,map_sum,map_add,map_sum]
    simp only [h,show sendChain F (k+k) r = _ from hr]
  rw [pairOnBoundary u v gu gv hu hv w _ t ht e]
  change evaluate u v (r + ∑ j, a j) = evaluate u v r + _
  rw [map_add,map_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => pair_map (lift j) (z j) rfl u v)
end PairPieces
end Components

open DualCells KernelDuality.Faces LocalSpec P202.Cellular P202Specs.Topology
open FlagComparison Components
open SeamBoundarySpec hiding Test cob
open SmoothPDSpec (push)
section Old
variable {X Y : TopCat.{0}} [CWStructure Y] [ConnectedSpace Y]
  {f : C(X,Y)} {b : Y}

omit [CWStructure Y] [ConnectedSpace Y] in
lemma emptyGood {u : Test (DeckSpec.Space f b) (Pi1 Y b) k}
    (h : equivariant u) : Good (X := X) (Y := Y) ∅ u :=
  ⟨fun _ hs => False.elim (hs (base _)),h⟩

lemma oldZero (A t : Test (DeckSpec.Space f b) (Pi1 Y b) k)
    (gA : Good (X := X) (Y := Y) ∅ A) (gt : Good (X := X) (Y := Y) ∅ t)
    (hA : cob A = 0) (B : Set X)
    (hp : ∃ (n : ℕ) (hn : n+1=k) (p : Test (DeckSpec.Space f b) (Pi1 Y b) n),
      equivariant p ∧ ∀ z, (∀ r, (DualCells.eval z r).val.1 ∈ B) →
        t z = (Eq.mp (congrArg (Test (DeckSpec.Space f b) (Pi1 Y b)) hn) (cob p)) z)
    (v : ZChain (DeckSpec.Space f b) (k+k))
    (hv : push (down (X := X) (Y := Y) f b) (k+k) v ∈ PDSpec.cycles ∅ (k+k))
    (hs : Singular.π X B (k+k) (push (down (X := X) (Y := Y) f b) (k+k) v) = 0) :
    pair v rfl A t = 0 := by
  obtain ⟨n,rfl,p,gp,hp⟩ := hp
  have gc : Good (X := X) (Y := Y) B (t - cob p) := by
    constructor
    · exact fun z hz => sub_eq_zero.mpr (hp z hz)
    intro x y g h
    change t y - cob p y = _ * (t x - cob p x)
    rw [gt.2 x y g h,mul_sub]
    unfold cob
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [gp (P202Specs.SingularChains.face i x) (P202Specs.SingularChains.face i y) g (fun r => h ((SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom r)),
      mul_smul_comm]
  have hd := descend gA gc (.inr Set.Subset.rfl) rfl v hs
  have he := stokes gA (emptyGood (X := X) (Y := Y) gp) (.inl Set.Subset.rfl)
    v rfl hv
  unfold Stokes at he
  rw [hA,show pair v _ (0 : Test _ _ (n+2)) p = 0 by simp [pair],zero_add] at he
  have hz := congrArg ((-1 : ℤ)^(n+1) • ·) he
  rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,smul_zero] at hz
  calc
    _ = pair v rfl A (t - cob p + cob p) := by rw [sub_add_cancel]
    _ = 0 := by rw [pair_add_right,hd,hz,add_zero]
end Old

section Cup
open SeamSphereCupSpec (mer lon value)
lemma axisValue {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (f : C(X,Z)) (g : ZChain X k) (u : Test Z G k) :
    value f g u = integral (pull f u) g := by
  rw [← SeamBoundaryTests.integrate_eq,SeamBoundaryTests.integrate_pull,
    SeamBoundaryTests.integrate_eq]
  rfl

lemma componentCup {l : ℕ} (hk : 2 ≤ l+1)
    (o : CoreSpec.Sphere (l+1+1)) (gm gl : ZChain (CoreSpec.Sphere (l+1+1)) (l+1))
    (hg : generates gm ∧ generates gl)
    (z : ZChain (SpherePair (l+1)) (l+1+(l+1)))
    (hz : integralD _ (l+1+l) z = 0 ∧ Spans z) (G : Type) [Group G] :
    ∃ d : ℤ, ∀ (a b : Test (SpherePair (l+1)) G (l+1)) x y u v,
      axes o gm gl a x y → axes o gm gl b u v →
      pair z rfl a b = SeamTopSpec.sign d •
        (DeckSpec.bar x * v + (-1 : ℤ)^(l+1) • (DeckSpec.bar y * u)) := by
  obtain ⟨d,hd⟩ := SeamSphereCup.statement hk (n := l+1+l) rfl G o gm gl hg.1 hg.2 z hz.1 hz.2
  refine ⟨d,?_⟩
  intro a b x y u v ha hb
  have h := hd a b (fun s => congrFun ha.1 s) (fun s => congrFun hb.1 s)
  rw [axisValue,axisValue,axisValue,axisValue] at h
  unfold mer lon at h
  rw [ha.2.1,ha.2.2,hb.2.1,hb.2.2] at h
  exact h
end Cup

lemma deltaSum (d : Fin m → ℤ) (r : Fin (m+m) → ℤ[G]) (k : ℕ)
    (I : Fin (m+m) → ℤ[G])
    (h : ∀ j, I j = ∑ i, SeamTopSpec.sign (d i) •
      (DeckSpec.bar (r (Fin.castAdd m i)) * (if j = Fin.natAdd m i then 1 else 0) +
       (-1 : ℤ)^k • (DeckSpec.bar (r (Fin.natAdd m i)) *
        (if j = Fin.castAdd m i then 1 else 0)))) (i : Fin m) :
    I (Fin.natAdd m i) = SeamTopSpec.sign (d i) • DeckSpec.bar (r (Fin.castAdd m i)) ∧
    I (Fin.castAdd m i) =
      (-1 : ℤ)^k • (SeamTopSpec.sign (d i) • DeckSpec.bar (r (Fin.natAdd m i))) := by
  have ne (a b : Fin m) : Fin.natAdd m a ≠ Fin.castAdd m b := by
    simp only [ne_eq,Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd]
    omega
  have inj (a b : Fin m) : Fin.natAdd m a = Fin.natAdd m b ↔ a = b := by
    simp [Fin.ext_iff]
  constructor
  · rw [h,Finset.sum_eq_single i]
    · rw [ite_eq_left rfl,ite_eq_right (ne i i),mul_one,mul_zero,smul_zero,add_zero]
    · intro j _ hj
      rw [ite_eq_right (mt (inj i j).mp (Ne.symm hj)),ite_eq_right (ne i j),mul_zero,mul_zero,smul_zero,add_zero,smul_zero]
    · simp
  · rw [h,Finset.sum_eq_single i]
    · rw [ite_eq_right (ne i i).symm,ite_eq_left rfl,mul_zero,mul_one,zero_add,smul_comm]
    · intro j _ hj
      rw [ite_eq_right (ne j i).symm,ite_eq_right (mt Fin.castAdd_inj.mp (Ne.symm hj)),mul_zero,mul_zero,smul_zero,add_zero,smul_zero]
    · simp

open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open JointTopology.Homotopy
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages
open SmoothBoundaryOrientation

set_option maxHeartbeats 3800000 in
theorem sumFormula {Y : Type} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    {M : Manifold} {N : ℕ} (hk : 2 ≤ k) (e : k+k=N)
    (a : Fin m → Tube M (k+1) (k+1)) (hd : M.dim = 2*k+1)
    (hi : Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2))
    (V : Set M) (hv : V = exterior a) (K : Set V)
    (hK : ∀ x : V, x ∈ K ↔ x.val ∈ seam a ∪ NormalMapSpec.bd M)
    (b : Y) (F : C(V,Y)) (w : ZChain (DeckSpec.Space F b) (N+1))
    (c : TubeTarget.Cy (∅ : Set K) N) (q : ZChain V (N+1))
    (hc : PDSpec.orientedSpace.{0,0} (TopCat.of K) N (PDSpec.cls c))
    (hq : Singular.π (TopCat.of V) K (N+1) q = 0)
    (he : integralD V N (sendChain (down (X := TopCat.of V) (Y := TopCat.of Y) F b) (N+1) w) =
      includeChain K N c.val + integralD V N q) :
    let W := DeckSpec.Space F b
    let H := CoreSpec.Sphere (k+1)
    ∀ (L : Fin m → C(H × H,W)) (o : Fin m → H) (gm gl : Fin m → ZChain H k),
    (∀ i z, (L i z).val.1.val = attach (a i) (z.1,rim z.2)) →
    (∀ i, generates (gm i) ∧ generates (gl i)) →
    ∀ t : Fin (m+m) → Test W (Pi1 Y b) k,
    (∀ j, equivariant (t j) ∧ equivariant (cob (t j)) ∧
      (∀ z, (∀ r, (DualCells.eval z r).val.1 ∈ K) → cob (t j) z = 0) ∧
      (∃ (n : ℕ) (hn : n+1=k) (p : Test W (Pi1 Y b) n), equivariant p ∧
        ∀ z, (∀ r, (DualCells.eval z r).val.1.val ∈ NormalMapSpec.bd M) →
          t j z = (Eq.mp (congrArg (Test W (Pi1 Y b)) hn) (cob p)) z) ∧
      ∀ i, axes (o i) (gm i) (gl i) (pull (L i) (t j))
        (if j = Fin.castAdd m i then 1 else 0) (if j = Fin.natAdd m i then 1 else 0)) →
    ∃ d : Fin m → ℤ, ∀ A : Test W (Pi1 Y b) k, equivariant A → cob A = 0 →
      ∀ r : Fin (m+m) → ℤ[Pi1 Y b],
      (∀ i, axes (o i) (gm i) (gl i) (pull (L i) A) (r (Fin.castAdd m i)) (r (Fin.natAdd m i))) →
      ∀ i, pair (integralD W N w) e A (t (Fin.natAdd m i)) =
        SeamTopSpec.sign (d i) • DeckSpec.bar (r (Fin.castAdd m i)) ∧
        pair (integralD W N w) e A (t (Fin.castAdd m i)) =
        (-1 : ℤ)^k • (SeamTopSpec.sign (d i) • DeckSpec.bar (r (Fin.natAdd m i)))
    := by
  subst N
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  intro W H L o gm gl hL hg t ht
  let n := l+1+l
  obtain ⟨i,v,z,hi',hc',hs,hv',hz⟩ := seamPieces (n := n) hk a hd hi V hv K hK c hc
  rw [hc'] at he
  let D := down (X := TopCat.of V) (Y := TopCat.of Y) F b
  obtain ⟨u,hu⟩ := KernelDuality.liftChain (X := TopCat.of V) (Y := TopCat.of Y) F b
    (includeChain K (n+1) v)
  change push D (n+1) u = includeChain K (n+1) v at hu
  have cu : push D (n+1) u ∈ PDSpec.cycles (X := TopCat.of V) ∅ (n+1) := by
    rw [hu]
    change Singular.π (TopCat.of V) ∅ n
      (integralD V n (sendChain (inc K) (n+1) v)) = 0
    rw [sendChain_d,hv',map_zero,map_zero]
  let B : Set V := {x | x.val ∈ NormalMapSpec.bd M}
  have su : Singular.π (TopCat.of V) B (n+1) (push D (n+1) u) = 0 := by
    rw [hu]
    exact (support_iff B _).mp (SmoothCapTorsion.Cell.push_supported (inc K)
      (fun _ h => h) hs)
  choose d hd' using fun j => componentCup hk (o j) (gm j) (gl j) (hg j) (z j) (hz j) (Pi1 Y b)
  refine ⟨d,?_⟩
  intro A gA hA r hr
  refine deltaSum d r (l+1) (fun j => pair (integralD W (l+1+(l+1)) w) (rfl : l+1+(l+1)=l+1+(l+1)) A (t j)) ?_
  intro j
  obtain ⟨gt,gc,hcob,hp,ha⟩ := ht j
  have ga := emptyGood (X := TopCat.of V) (Y := TopCat.of Y) gA
  have gb := emptyGood (X := TopCat.of V) (Y := TopCat.of Y) gt
  have zero := oldZero (X := TopCat.of V) (Y := TopCat.of Y) (k := l+1) A (t j) ga gb hA B hp u cu su
  have eq := pairPieces (M := TopCat.of V) (Y := TopCat.of Y) (k := l+1) (Z := SpherePair (l+1)) A (t j) ga gb hA (K := K) ⟨hcob,gc⟩ w q hq i z v he L
    (fun j x => Subtype.ext ((hL j x).trans (hi' j x).symm)) u hu
  rw [zero,zero_add] at eq
  refine eq.trans ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  exact hd' i (pull (L i) A) (pull (L i) (t j)) _ _ _ _ (hr i) (ha i)

theorem evaluate : SeamBoundarySumSpec.statement := by
  intro Y _ _ _ X ξ k m hk _ P a hi T
  let := T.cw
  dsimp only
  intro fin U S V hu hs hv
  let := subcomplexCWStructure V
  intro K hK x hx b F w hw
  obtain ⟨c,q,hc,hq,he⟩ := exteriorBoundary P a hi T U S V hu hs hv K hK x hx
  rw [← hw] at he
  rw [hs,T.carrier] at hK
  have h := sumFormula hk (by omega : k+k=2*k) a P.dim hi V.carrier hv K.carrier
    (fun y => by rw [hK]; rfl) b F w c q hc hq he
  rw [T.carrier]
  exact h

end IndexGeometry.TOP08.SeamBoundarySum
