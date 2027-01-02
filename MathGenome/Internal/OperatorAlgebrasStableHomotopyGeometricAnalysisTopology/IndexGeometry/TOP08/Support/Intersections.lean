import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LocalCoefficients
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Homotopy.Lifting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.IntersectionFundamental
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.IntersectionDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.IntersectionReciprocity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.IntersectionSheets
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Intersections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.QuadraticAlgebra
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover
import Mathlib.Tactic.Linarith

noncomputable section
namespace IndexGeometry.TOP08.Intersections
open Quadratic IntersectionSpec
open scoped Classical
universe u v
variable {G : Type u} [Group G] {I : Type v}
set_option maxHeartbeats 800000

private def turn (m : Option ℕ) : Lambda G →+ Lambda G :=
  match m with
  | none => AddMonoidHom.id _
  | some k => (AddMonoidHom.mulLeft (epsilon G k)).comp bar.toAddMonoidHom

private def vanishes (m : Option ℕ) (x : Lambda G) : Prop :=
  match m with
  | none => x = 0
  | some k => project k x = 0

private theorem symmetric {m : Option ℕ} {x : Lambda G} (h : vanishes m x) :
    x + turn m x = 0 := by
  cases m with
  | none => simp [turn, show x = 0 from h]
  | some k =>
    obtain ⟨s,hs,_⟩ := symmetrizeProof G k
    change x + epsilon G k * bar x = 0
    rw [← hs,show project k x = 0 from h,map_zero]

private theorem removePair {m : Option ℕ} {x y w : Lambda G}
    (h : vanishes m (x + (y + w))) (e : y = -x ∨ turn m y = -x) :
    vanishes m w := by
  cases m with
  | none =>
    change x + (y + w) = 0 at h
    have hy : y = -x := e.elim id id
    simpa [vanishes,hy] using h
  | some k =>
    change project k (x + (y+w)) = 0 at h
    have hy : project k y = -project k x := by
      rcases e with e|e
      · rw [e,map_neg]
      rw [← proj_eps y,show epsilon G k * bar y = -x from e,map_neg]
    simpa [vanishes,map_add,hy] using h

omit [Group G] in
private theorem atomNonneg (g t : G) (z w : ℤ)
    (hz : z = 1 ∨ z = -1) (hw : w = 1 ∨ w = -1)
    (hn : MonoidAlgebra.single t w ≠ -MonoidAlgebra.single g z) :
    0 ≤ z * (MonoidAlgebra.single t w).coeff g := by
  by_cases ht : t = g
  · subst t
    have he : w ≠ -z := by
      rintro rfl
      simp at hn
    simp only [MonoidAlgebra.coeff_single,Finsupp.single_eq_same]
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;> norm_num at *
  · simp [Ne.symm ht]

private theorem turned (m : Option ℕ) (g : G) (z : ℤ) (hz : z = 1 ∨ z = -1) :
    ∃ t w, (w = (1:ℤ) ∨ w = -1) ∧
      turn m (MonoidAlgebra.single g z) = MonoidAlgebra.single t w := by
  cases m with
  | none => exact ⟨g,z,hz,rfl⟩
  | some k =>
    change ∃ t w, _ ∧ epsilon G k * bar (MonoidAlgebra.single g z) = MonoidAlgebra.single t w
    rcases epsCases G k with he|he
    · exact ⟨g⁻¹,z,hz,by simp [he]⟩
    · exact ⟨g⁻¹,-z,by rcases hz with rfl|rfl <;> simp,by simp [he]⟩


private theorem partner (m : Option ℕ) (s : Finset I) (g : I → G) (z : I → ℤ)
    (hz : ∀ i ∈ s, z i = 1 ∨ z i = -1) (i : I) (hi : i ∈ s)
    (h : vanishes m (∑ j ∈ s, MonoidAlgebra.single (g j) (z j))) :
    ∃ j ∈ s.erase i, MonoidAlgebra.single (g j) (z j) = -MonoidAlgebra.single (g i) (z i) ∨
      turn m (MonoidAlgebra.single (g j) (z j)) = -MonoidAlgebra.single (g i) (z i) := by
  let a := fun j => MonoidAlgebra.single (g j) (z j)
  let t := s.erase i
  change vanishes m (∑ j ∈ s, a j) at h
  rw [← Finset.add_sum_erase s a hi] at h
  change vanishes m (a i + ∑ j ∈ t, a j) at h
  by_contra! bad
  have zi := hz i hi
  have pos : 0 < z i * (a i).coeff (g i) := by
    rcases zi with e|e <;> simp [a,e]
  by_cases ex : turn m (a i) = -a i
  · cases m with
    | none =>
      change a i = -a i at ex
      have e := congrArg (fun x : Lambda G => x.coeff (g i)) ex
      simp [a] at e
      omega
    | some k =>
      change epsilon G k * bar (a i) = -a i at ex
      have e := congrArg (fun x : Lambda G => x.coeff (g i)) ex
      simp only [eps_coeff,MonoidAlgebra.coeff_neg,Finsupp.neg_apply] at e
      have fixg : g i = (g i)⁻¹ := by
        by_contra ne
        simp [a,Ne.symm ne] at e
        omega
      have neg : epsilon G k = -1 := by
        rcases epsCases G k with he|he
        · simp [he,a,← fixg] at ex
          have aux := congrArg (fun x : Lambda G => x.coeff (g i)) ex
          simp at aux
          omega
        exact he
      have zero : (∑ j ∈ t, a j).coeff (g i) = 0 := by
        rw [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro j hj
        have ne : g j ≠ g i := by
          intro eq
          have hjz := hz j (Finset.mem_of_mem_erase hj)
          obtain ⟨h₁,h₂⟩ := bad j hj
          change epsilon G k * bar (a j) ≠ -a i at h₂
          by_cases ze : z j = z i
          · exact h₂ (by simp [a,eq,ze,neg,← fixg])
          exact h₁ (by rw [eq,show z j = -z i by omega,MonoidAlgebra.single_neg])
        simp [a,Ne.symm ne]
      have hd := ((orbitsProof G k (a i + ∑ j ∈ t, a j) 0).mp
        (by rw [map_zero]; exact h) (g i)).2 fixg
      simp only [sub_zero,MonoidAlgebra.coeff_add,Finsupp.add_apply,zero,add_zero] at hd
      rcases neg_one_pow_eq_or ℤ k with he|he <;> rcases zi with zi|zi <;>
        norm_num [he,a,zi] at hd
  · obtain ⟨r,w,hw,er⟩ := turned m (g i) (z i) zi
    have ni : 0 ≤ z i * (turn m (a i)).coeff (g i) := by
      rw [show turn m (a i) = _ from er]
      exact atomNonneg _ _ _ _ zi hw (er ▸ ex)
    have nt : 0 ≤ ∑ j ∈ t, z i * ((a j).coeff (g i) + (turn m (a j)).coeff (g i)) := by
      apply Finset.sum_nonneg
      intro j hj
      rw [mul_add]
      obtain ⟨h₁,h₂⟩ := bad j hj
      have zj := hz j (Finset.mem_of_mem_erase hj)
      obtain ⟨r',w',hw',er'⟩ := turned m (g j) (z j) zj
      rw [show turn m (a j) = _ from er']
      exact add_nonneg (atomNonneg _ _ _ _ zi zj h₁)
        (atomNonneg _ _ _ _ zi hw' (er' ▸ h₂))
    have eq := congrArg (fun x : Lambda G => z i * x.coeff (g i)) (symmetric h)
    simp only [map_add,map_sum,MonoidAlgebra.coeff_add,Finsupp.add_apply,
      MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply,mul_zero,mul_add] at eq
    rw [← Finset.mul_sum,Finset.sum_add_distrib,mul_add] at nt
    linarith

private def value (m : Option ℕ) (b : Bool) (x : Lambda G) : Lambda G :=
  match m with
  | none => x
  | some k => if b then epsilon G k * bar x else x

private theorem pairAll (m : Option ℕ) (s : Finset I) (g : I → G) (z : I → ℤ)
    (hz : ∀ i ∈ s, z i = 1 ∨ z i = -1)
    (h : vanishes m (∑ j ∈ s, MonoidAlgebra.single (g j) (z j))) :
    Paired s (fun i => MonoidAlgebra.single (g i) (z i)) m := by
  let a := fun i => MonoidAlgebra.single (g i) (z i)
  change vanishes m (∑ i ∈ s, a i) at h
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact ⟨id,fun _ => false,by simp⟩
    obtain ⟨j,hj,e⟩ := partner m s g z hz i hi h
    obtain ⟨ji,js⟩ := Finset.mem_erase.mp hj
    rw [← Finset.add_sum_erase s a hi,← Finset.add_sum_erase _ a hj] at h
    have ss := (Finset.erase_subset j (s.erase i)).trans (Finset.erase_subset i s)
    obtain ⟨r,b,H⟩ := ih _ (lt_of_le_of_lt (Finset.erase_subset j _) (Finset.erase_ssubset hi))
      (fun l hl => hz l (ss hl)) (removePair h e)
    have vf (x : Lambda G) : value m false x = x := by cases m <;> rfl
    have sel : ∃ c, (m = none → c = false) ∧ value m c (a j) = -a i := by
      rcases e with e|e
      · exact ⟨false,fun _ => rfl,(vf _).trans e⟩
      cases m with
      | none => exact ⟨false,fun _ => rfl,e⟩
      | some k => exact ⟨true,by simp,e⟩
    obtain ⟨c,hc,ec⟩ := sel
    let R := fun l => if l = i then j else if l = j then i else r l
    let B := fun l => if l = i then false else if l = j then c else b l
    refine ⟨R,B,?_⟩
    intro _ l hl
    change R l ∈ s ∧ R (R l) = l ∧ R l ≠ l ∧ (m = none → B l = false) ∧
      value m (B (R l)) (a (R l)) = -value m (B l) (a l)
    by_cases li : l = i
    · subst l
      simp [R,B,ji,js,vf,ec]
    by_cases lj : l = j
    · subst l
      simp [R,B,ji,ji.symm,hi,vf,ec]
      exact hc
    obtain ⟨hr,inv,ne,hh,eq⟩ := H l (by simp [li,lj,hl])
    obtain ⟨rj,ri,_⟩ := (show r l ≠ j ∧ r l ≠ i ∧ r l ∈ s by simpa using hr)
    change value m (b (r l)) (a (r l)) = -value m (b l) (a l) at eq
    simp only [R,B,li,lj,ri,rj,↓reduceIte]
    exact ⟨ss hr,inv,ne,hh,eq⟩

theorem cancellation : IntersectionSpec.cancellation.{u,v} := by
  intro G _ I s g z hz
  exact ⟨fun h => pairAll none s g z hz h,fun k h => pairAll (some k) s g z hz h⟩

open IndexGeometry.TOP08.Geometry P202Specs.Topology JointTopology.Homotopy.HCover.Spec

private def twoBlocks (n : ℕ) : Fin n × Bool ≃ Fin (n+n) :=
  Equiv.trans
    (show Fin n × Bool ≃ Fin n ⊕ Fin n from
      { toFun := fun x => if x.2 then Sum.inr x.1 else Sum.inl x.1
        invFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
        left_inv := by rintro ⟨i,_|_⟩ <;> rfl
        right_inv := by rintro (i|i) <;> rfl })
    finSumFinEquiv

private theorem blockSwap {M : Space} {n : ℕ} (h : n+n=M.dim)
    (A B : E n →L[ℝ] E M.dim) :
    (block h B A).det = (-1 : ℝ)^n * (block h A B).det := by
  let e := (twoBlocks n).trans (finCongr h)
  let τ := Equiv.prodCongrRight (fun _ : Fin n => Equiv.swap false true)
  let σ := e.permCongr τ
  have hs : Equiv.Perm.sign σ = (-1)^n := by
    simp [σ,τ,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_prodCongrRight]
  have he : block h B A = (block h A B).submatrix id σ := by
    ext i j
    obtain ⟨⟨l,b⟩,rfl⟩ := e.surjective j
    have aux (x) : σ (e x) = e (τ x) := by simp [σ]
    rw [Matrix.submatrix_apply,aux]
    have en : l.addNat n = Fin.natAdd n l := Fin.ext (Nat.add_comm _ _)
    cases b <;> simp [e,τ,block,twoBlocks] <;> rw [en,Fin.append_right]
  rw [he,Matrix.det_permute',hs]
  simp

theorem exchange : IntersectionSpec.exchange := by
  intro M P b h o u f x y a ha hd
  obtain ⟨one,mul,_,_⟩ := JointTopology.Homotopy.HCover.action (b := b)
  have eq : down (f x) = down (f y) := by rw [← ha]; rfl
  refine ⟨by rw [← ha,← mul,inv_mul_cancel,one],?_⟩
  unfold orientedSign baseMap
  rw [eq,blockSwap h (derivative f x) (derivative f y)]
  have cast : (-1 : ℝ)^P.dim = ((-1 : ℤ)^P.dim : ℤ) := by simp
  rw [cast]
  rcases neg_one_pow_eq_or ℤ P.dim with e|e
  · rw [e]
    simp only [Int.cast_one,one_mul]
    ring
  · rw [e]
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul]
    rcases lt_or_gt_of_ne hd with neg|pos
    · rw [sign,sign,ite_eq_left (neg_pos.mpr neg),ite_eq_right neg.not_gt]
      ring
    · rw [sign,sign,ite_eq_right (not_lt.mpr (neg_nonpos.mpr pos.le)),ite_eq_left pos]
      ring

open Set Topology
open JointTopology.Homotopy

theorem finiteTranslates {M : Space} [ConnectedSpace M] {b : M}
    {K L : Set (Total b)} (hK : IsCompact K) (hL : IsCompact L) :
    {g : Pi1 M b | ∃ x ∈ K, prepend g x ∈ L}.Finite := by
  let p : Total b → M := down
  have hp : IsCoveringMap p := IntersectionFundamental.covering b
  let S := {z : Total b × Total b | p z.1 = p z.2}
  have hs : IsCompact ((K ×ˢ L) ∩ S) := (hK.prod hL).inter_right
    (isClosed_eq (hp.continuous.comp continuous_fst) (hp.continuous.comp continuous_snd))
  let U := fun g : Pi1 M b => interior {z : Total b × Total b | z ∈ S → prepend g z.1 = z.2}
  have cov : (K ×ˢ L) ∩ S ⊆ ⋃ g, U g := by
    intro z hz
    obtain ⟨g,hg,_⟩ := HCover.simplyTransitive z.1 z.2 hz.2
    refine mem_iUnion.mpr ⟨g,mem_interior_iff_mem_nhds.mpr ?_⟩
    obtain ⟨V,ho,hv,inj⟩ := hp.isLocalHomeomorph.isLocallyInjective z.2
    have hc := (HCover.action (b := b)).2.2.2 g
    have ha : ∀ᶠ w : Total b × Total b in 𝓝 z, prepend g w.1 ∈ V :=
      (hc.comp continuous_fst).continuousAt (ho.mem_nhds (show prepend g z.1 ∈ V by rw [hg]; exact hv))
    have hb : ∀ᶠ w : Total b × Total b in 𝓝 z, w.2 ∈ V :=
      continuous_snd.continuousAt (ho.mem_nhds hv)
    filter_upwards [ha,hb] with w hw hw' using fun e => inj hw hw' e
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover U (fun _ => isOpen_interior) cov
  apply t.finite_toSet.subset
  rintro g ⟨x,hx,hy⟩
  obtain ⟨a,hat,ha⟩ := mem_iUnion₂.mp (ht (show (x,prepend g x) ∈ (K ×ˢ L) ∩ S from
    ⟨⟨hx,hy⟩,rfl⟩))
  have eq : prepend a x = prepend g x := interior_subset ha rfl
  have ag := (HCover.simplyTransitive x (prepend g x) rfl).unique eq (rfl : prepend g x = _)
  exact ag ▸ hat

/-- Count both orders of all double points once each. -/
theorem orderedSum {M P : Space} {b : M} (h : P.dim+P.dim=M.dim)
    (o : GEO12.Orientation M) (u : GEO12.Orientation P) (f : C(P,Total b))
    (s r : Finset (P × P)) (a : P × P → Pi1 M b)
    (hs : ∀ i ∈ s, i.swap ∈ s)
    (ha : ∀ i ∈ s, prepend (a i) (f i.2) = f i.1)
    (ht : ∀ i ∈ s, (block h (derivative f i.1) (derivative f i.2)).det ≠ 0)
    (hr : r ⊆ s) (ho : ∀ i ∈ s, i ∈ r ↔ i.swap ∉ r) :
    let w := fun i : P × P => MonoidAlgebra.single (a i) (orientedSign h o u f f i.1 i.2)
    (∑ i ∈ s, w i) = (∑ i ∈ r, w i) + epsilon (Pi1 M b) P.dim * bar (∑ i ∈ r, w i) := by
  intro w
  have flip : ∀ i ∈ s, w i.swap = epsilon (Pi1 M b) P.dim * bar (w i) := by
    rintro ⟨x,y⟩ hi
    obtain ⟨inv,sg⟩ := exchange M P b h o u f x y _ (ha _ hi) (ht _ hi)
    have he := congrArg down inv
    have eq : a (y,x) = (a (x,y))⁻¹ :=
      (HCover.simplyTransitive (f x) (f y) he).unique
        (ha _ (hs _ hi)) inv
    change MonoidAlgebra.single (a (y,x)) (orientedSign h o u f f y x) = _
    rw [eq,sg]
    have ep : epsilon (Pi1 M b) P.dim = ((-1 : ℤ)^P.dim : ℤ) := by simp [epsilon]
    rw [ep]
    rcases neg_one_pow_eq_or ℤ P.dim with e|e <;> simp [w,e]
  have rest : (∑ i ∈ s \ r, w i) = epsilon (Pi1 M b) P.dim * bar (∑ i ∈ r, w i) := by
    rw [map_sum,Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun i _ => i.swap) ?_ ?_ ?_ ?_
    · exact fun i hi => Finset.mem_sdiff.mpr ⟨hs i (hr hi),(ho i (hr hi)).mp hi⟩
    · exact fun _ _ _ _ e => Prod.swap_injective e
    · intro i hi
      obtain ⟨is,nr⟩ := Finset.mem_sdiff.mp hi
      exact ⟨i.swap,(ho _ (hs i is)).mpr (by simpa),Prod.swap_swap _⟩
    · exact fun i hi => (flip _ (hr hi)).symm
  rw [← rest,add_comm,Finset.sum_sdiff hr]

open P202Specs.SingularChains CategoryTheory
section Evaluation
variable {M : Space} [ConnectedSpace M] {b : M} {p q : ℕ}
  {h : p+q=M.dim} {o : GEO12.Orientation M} {y : Cn (Total b) q}
  {φ : Cn (Total b) p →ₗ[ℤ] ℤ}

def deck (g : Pi1 M b) : C(Total b,Total b) :=
  ⟨prepend g,(HCover.action (b := b)).2.2.2 g⟩

abbrev moveChain (g : Pi1 M b) : Cn (Total b) p →ₗ[ℤ] Cn (Total b) p :=
  ((chainMap ℤ ℤ (TopCat.ofHom (deck g))).f p).hom

theorem finiteEvaluation (hy : Dual o h y φ) (x : Cn (Total b) p) :
    (Function.support (fun g : Pi1 M b => φ (moveChain g⁻¹ x))).Finite := by
  obtain ⟨K,hK,_,_,hs,_⟩ := hy
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    apply (hu.union hv).subset
    intro g
    simp only [Function.mem_support,mem_union,map_add]
    exact fun ne => or_iff_not_imp_left.mpr fun h1 h2 => ne (by simp [not_ne_iff.mp h1,h2])
  | single σ z =>
    let c := simplexEquiv (TopCat.of (Total b)) p σ
    apply (finiteTranslates hK (isCompact_range c.continuous)).subset
    intro g
    contrapose!
    intro hg
    rw [Function.notMem_support]
    unfold moveChain
    erw [P202.SingularChains.chainMap_single ℤ ℤ (TopCat.ofHom (deck g⁻¹)) p σ z]
    have hz (τ : Simplex (TopCat.of (Total b)) p) :
        Finsupp.single τ z = z • (Finsupp.single τ (1:ℤ)) := by simp [Finsupp.smul_single]
    rw [hz,map_zsmul,hs,smul_zero]
    rw [P202.SingularChains.simplexEquiv_postcomp]
    rintro _ ⟨t,rfl⟩ hk
    apply hg
    refine ⟨prepend g⁻¹ (c t),hk,t,?_⟩
    obtain ⟨one,mul,_⟩ := HCover.action (b := b)
    rw [← mul,mul_inv_cancel,one]

def capValue (hy : Dual o h y φ) (x : Cn (Total b) p) : Lambda (Pi1 M b) :=
  MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ (finiteEvaluation hy x))

theorem capValue_add (hy : Dual o h y φ) (x x' : Cn (Total b) p) :
    capValue hy (x+x') = capValue hy x + capValue hy x' := by
  apply MonoidAlgebra.coeff_injective
  ext g
  change φ (moveChain g⁻¹ (x+x')) =
    φ (moveChain g⁻¹ x) + φ (moveChain g⁻¹ x')
  rw [map_add,map_add]

theorem capValue_homologous (hy : Dual o h y φ) {x x' : Cn (Total b) p}
    (he : homologous x x') : capValue hy x = capValue hy x' := by
  obtain ⟨w,hw⟩ := he
  apply MonoidAlgebra.coeff_injective
  ext g
  change φ (moveChain g⁻¹ x) = φ (moveChain g⁻¹ x')
  rw [← sub_eq_zero,← map_sub]
  rw [← map_sub,← hw]
  obtain ⟨_,_,_,hc,_⟩ := hy
  have eq := (chainMap ℤ ℤ (TopCat.ofHom (deck g⁻¹))).comm (p+1) p
  have aux := congrArg (fun f => ModuleCat.Hom.hom f w) eq
  exact (congrArg φ aux.symm).trans (hc _)

omit [ConnectedSpace M] in
theorem moveChain_mul (g k : Pi1 M b) (x : Cn (Total b) p) :
    moveChain (g*k) x = moveChain g (moveChain k x) := by
  have e : TopCat.ofHom (deck (g*k)) = TopCat.ofHom (deck k) ≫ TopCat.ofHom (deck g) := by
    ext t
    exact (HCover.action (b := b)).2.1 g k t
  unfold moveChain
  rw [e,P202.SingularChains.chainMap_comp]
  rfl

theorem capValue_right (hy : Dual o h y φ) (x : Cn (Total b) p) (a : Lambda (Pi1 M b)) :
    capValue hy (right deck x a) = bar a * capValue hy x := by
  have e : right deck x a =
      ∑ k ∈ a.coeff.support, a.coeff k • moveChain k⁻¹ x := rfl
  rw [e]
  conv_rhs => lhs; rw [← MonoidAlgebra.sum_coeff_single a]
  unfold Finsupp.sum
  rw [map_sum,Finset.sum_mul]
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  change φ (moveChain g⁻¹ _) = _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul,map_zsmul,bar_single,MonoidAlgebra.coeff_single_mul_apply,inv_inv]
  change _ = a.coeff k * φ (moveChain (k*g)⁻¹ x)
  rw [mul_inv_rev,moveChain_mul,zsmul_eq_mul,Int.cast_id]

omit [ConnectedSpace M] in
theorem cycle_add {x x' : Cn (Total b) p} (hx : cycle x) (hx' : cycle x') :
    cycle (x+x') := by
  intro j
  let d : Cn (Total b) p →ₗ[ℤ] Cn (Total b) j :=
    ((complex ℤ ℤ (TopCat.of (Total b))).d p j).hom
  change d (x+x') = 0
  rw [map_add,show d x = 0 from hx j,show d x' = 0 from hx' j,zero_add]

omit [ConnectedSpace M] in
theorem cycle_right {x : Cn (Total b) p} (hx : cycle x) (a : Lambda (Pi1 M b)) :
    cycle (right deck x a) := by
  intro j
  let d : Cn (Total b) p →ₗ[ℤ] Cn (Total b) j :=
    ((complex ℤ ℤ (TopCat.of (Total b))).d p j).hom
  change d (∑ k ∈ a.coeff.support, a.coeff k • moveChain k⁻¹ x) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  have eq : d (moveChain k⁻¹ x) = moveChain k⁻¹ (d x) :=
    congrArg (fun f => ModuleCat.Hom.hom f x)
      ((chainMap ℤ ℤ (TopCat.ofHom (deck k⁻¹))).comm p j)
  rw [map_zsmul,eq,show d x = 0 from hx j,map_zero,smul_zero]

/-- The remaining cohomological inputs for the module laws are ordinary
compact-support duality and its signed evaluation identity on translates. -/
theorem pairingOfDuality (H : ∀ y : Cn (Total b) q, cycle y → ∃ φ, Dual o h y φ)
    (H' : ∀ x : Cn (Total b) p, cycle x → ∃ ψ, Dual o ((Nat.add_comm q p).trans h) x ψ)
    (swap : ∀ (x : Cn (Total b) p) (y : Cn (Total b) q), cycle x → cycle y →
      ∀ φ ψ, Dual o h y φ → Dual o ((Nat.add_comm q p).trans h) x ψ →
      ∀ g : Pi1 M b, φ (moveChain g⁻¹ x) = (-1:ℤ)^(p*q) * ψ (moveChain g y)) :
    ∃ L : Cn (Total b) p → Cn (Total b) q → Lambda (Pi1 M b), Laws deck L ∧
      ∀ x y, cycle x → cycle y → ∀ φ (hy : Dual o h y φ), L x y = capValue hy x := by
  let L := fun (x : Cn (Total b) p) (y : Cn (Total b) q) =>
    if c : cycle y then capValue (H y c).choose_spec x else 0
  have S (x : Cn (Total b) p) (y : Cn (Total b) q) (cx : cycle x) (cy : cycle y)
      {φ ψ} (hy : Dual o h y φ) (hx : Dual o ((Nat.add_comm q p).trans h) x ψ) :
      capValue hy x = epsilon (Pi1 M b) (p*q) * bar (capValue hx y) := by
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [eps_coeff]
    change φ (moveChain g⁻¹ x) = (-1:ℤ)^(p*q) * ψ (moveChain (g⁻¹)⁻¹ y)
    rw [inv_inv]
    exact swap x y cx cy φ ψ hy hx g
  have B (x y) (cx : cycle x) (cy : cycle y) {ψ}
      (hx : Dual o ((Nat.add_comm q p).trans h) x ψ) :
      L x y = epsilon (Pi1 M b) (p*q) * bar (capValue hx y) := by
    unfold L
    rw [dite_eq_left cy]
    exact S x y cx cy _ hx
  have A (x y) (cx : cycle x) (cy : cycle y) (φ) (hy : Dual o h y φ) :
      L x y = capValue hy x := by
    obtain ⟨ψ,hx⟩ := H' x cx
    exact (B x y cx cy hx).trans (S x y cx cy hy hx).symm
  refine ⟨L,?_,A⟩
  intro x y cx cy
  obtain ⟨φ,hy⟩ := H y cy
  obtain ⟨ψ,hx⟩ := H' x cx
  refine ⟨?_,?_,?_,?_⟩
  · intro x' y' cx' cy' ex ey
    obtain ⟨ψ',hx'⟩ := H' x' cx'
    calc
      L x y = L x' y := by rw [A x y cx cy φ hy,A x' y cx' cy φ hy,capValue_homologous hy ex]
      _ = L x' y' := by rw [B x' y cx' cy hx',B x' y' cx' cy' hx',capValue_homologous hx' ey]
  · intro x' cx'
    rw [A _ _ (cycle_add cx cx') cy φ hy,A x y cx cy φ hy,A x' y cx' cy φ hy,capValue_add]
  · intro y' cy'
    rw [B _ _ cx (cycle_add cy cy') hx,B x y cx cy hx,B x y' cx cy' hx,
      capValue_add,map_add,mul_add]
  · intro a d
    obtain ⟨φ',hy'⟩ := H _ (cycle_right cy d)
    calc
      _ = bar a * L x (right deck y d) := by
        rw [A _ _ (cycle_right cx a) (cycle_right cy d) φ' hy',
          A _ _ cx (cycle_right cy d) φ' hy',capValue_right]
      _ = _ := by
        rw [B _ _ cx (cycle_right cy d) hx,B _ _ cx cy hx,capValue_right,bar_mul,bar_bar]
        simp only [mul_assoc]
end Evaluation

open scoped Manifold ContDiff Matrix
open Filter

section Transverse
variable {M P : Space} {p q : ℕ}

def diffLinear (A : E p →L[ℝ] E M.dim) (B : E q →L[ℝ] E M.dim) :
    E p × E q →L[ℝ] E M.dim :=
  A.comp (ContinuousLinearMap.fst ℝ _ _) - B.comp (ContinuousLinearMap.snd ℝ _ _)

theorem diffLinear_bijective (h : p+q=M.dim)
    (A : E p →L[ℝ] E M.dim) (B : E q →L[ℝ] E M.dim)
    (hd : (block h A B).det ≠ 0) : Function.Bijective (diffLinear (M:=M) A B) := by
  let D := (diffLinear (M:=M) A B).toLinearMap
  have col (j : Fin M.dim) : (block h A B)ᵀ j ∈ LinearMap.range D := by
    obtain ⟨i,rfl⟩ := (finCongr h).surjective j
    refine Fin.addCases (m:=p) (n:=q) ?_ ?_ i
    · intro k
      refine ⟨(Pi.single k 1,0),?_⟩
      ext l
      simp [D,diffLinear,block,finCongr]
    · intro k
      refine ⟨(0,-Pi.single k 1),?_⟩
      ext l
      simp [D,diffLinear,block,finCongr]
  have onto : Function.Surjective D := by
    intro y
    obtain ⟨v,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)) y
    change _ ∈ LinearMap.range D
    rw [Matrix.mulVec_eq_sum]
    apply Submodule.sum_mem
    intro i _
    rw [op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (col i)
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D) ?_).mpr onto,onto⟩
  simp [E,Module.finrank_prod,h]

theorem strictLocalInj {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {F : U → W} {A : U →L[ℝ] W} {x : U} (hf : HasStrictFDerivAt F A x)
    (ha : Function.Injective A) : ∃ s ∈ 𝓝 x, InjOn F s := by
  obtain ⟨L,hL⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ha)
  let B := L.toContinuousLinearMap
  have eq : B.comp A = (ContinuousLinearEquiv.refl ℝ U : U →L[ℝ] U) := by
    ext u
    exact DFunLike.congr_fun hL u
  have hB := B.hasStrictFDerivAt.comp x hf
  rw [eq] at hB
  let e := hB.toOpenPartialHomeomorph _
  have hx : x ∈ e.source := hB.mem_toOpenPartialHomeomorph_source
  exact ⟨e.source,e.open_source.mem_nhds hx,fun _ hu _ hv h => e.injOn hu hv (congrArg B h)⟩

theorem isolatedPair {F : E p → E M.dim} {G : E q → E M.dim}
    {x : E p} {y : E q} (h : p+q=M.dim)
    (hf : ContDiffAt ℝ 1 F x) (hg : ContDiffAt ℝ 1 G y) (eq : F x = G y)
    (det : (block h (fderiv ℝ F x) (fderiv ℝ G y)).det ≠ 0) :
    ∀ᶠ z : E p × E q in 𝓝 (x,y), F z.1 = G z.2 → z = (x,y) := by
  have hd : HasStrictFDerivAt (fun z : E p × E q => F z.1 - G z.2)
      (diffLinear (M:=M) (fderiv ℝ F x) (fderiv ℝ G y)) (x,y) :=
    ((hf.hasStrictFDerivAt one_ne_zero).comp (x,y)
      (ContinuousLinearMap.fst ℝ (E p) (E q)).hasStrictFDerivAt).sub
      ((hg.hasStrictFDerivAt one_ne_zero).comp (x,y)
      (ContinuousLinearMap.snd ℝ (E p) (E q)).hasStrictFDerivAt)
  obtain ⟨s,hs,hi⟩ := strictLocalInj hd (diffLinear_bijective h _ _ det).1
  filter_upwards [hs] with z hz he
  exact hi hz (mem_of_mem_nhds hs) (by simp [eq,he])


theorem finiteIsolated {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (s : Set Z) (hs : ∀ x : Z, ∀ᶠ y in 𝓝 x, y ∈ s → y = x) : s.Finite := by
  let U := fun x => interior {y | y ∈ s → y = x}
  have hu (x) : x ∈ U x := mem_interior_iff_mem_nhds.mpr (hs x)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,hu x⟩)
  apply t.finite_toSet.subset
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact (show x = y from interior_subset hxy hx).symm ▸ hy

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {b : M}

theorem isolatedHit {h : p+q=M.dim} {o : GEO12.Orientation M}
    {f : C(X,Total b)} {g : C(Y,Total b)} {c : Cn X p} {d : Cn Y q}
    {x : X} {y : Y} {z : ℤ} (eq : down (f x) = down (g y)) (hit : Hit h o f g c d x y z) :
    ∀ᶠ i : X × Y in 𝓝 (x,y), down (f i.1) = down (g i.2) → i = (x,y) := by
  obtain ⟨e,l,m,n,we,wl,cf,cg,det,_⟩ := hit
  have ex : x ∈ e.source := we.choose
  have ly : y ∈ l.source := wl.choose
  have hf := IntersectionSheets.chart_regular ex cf
  have hg := IntersectionSheets.chart_regular ly cg
  have heq : IntersectionSheets.chartMap f x e (e x) = IntersectionSheets.chartMap g y l (l y) := by
    simp only [IntersectionSheets.chartMap,e.left_inv ex,l.left_inv ly,eq]
  have te : ContinuousAt (fun i : X × Y => e i.1) (x,y) :=
    (e.continuousAt ex).comp continuousAt_fst
  have tl : ContinuousAt (fun i : X × Y => l i.2) (x,y) :=
    (l.continuousAt ly).comp continuousAt_snd
  filter_upwards [(te.prodMk tl).eventually (isolatedPair h hf hg heq det),
    continuousAt_fst.preimage_mem_nhds (e.open_source.mem_nhds ex),
    continuousAt_snd.preimage_mem_nhds (l.open_source.mem_nhds ly)] with i hi hei hli hi'
  have hpair : (e i.1,l i.2) = (e x,l y) :=
    hi (by simp only [IntersectionSheets.chartMap,e.left_inv hei,l.left_inv hli,eq,hi'])
  exact Prod.ext (e.injOn hei ex (congrArg Prod.fst hpair)) (l.injOn hli ly (congrArg Prod.snd hpair))

theorem finiteHits [ConnectedSpace M] [CompactSpace X] [CompactSpace Y]
    {h : p+q=M.dim} {o : GEO12.Orientation M}
    {f : C(X,Total b)} {g : C(Y,Total b)} {c : Cn X p} {d : Cn Y q} {z : X × Y → ℤ}
    (hits : ∀ i : X × Y, down (f i.1) = down (g i.2) → Hit h o f g c d i.1 i.2 (z i)) :
    {i : X × Y | down (f i.1) = down (g i.2)}.Finite := by
  have hp : IsCoveringMap (down (b:=b)) := IntersectionFundamental.covering b
  apply finiteIsolated
  rintro ⟨x,y⟩
  by_cases e : down (f x) = down (g y)
  · exact isolatedHit e (hits (x,y) e)
  have hc := isClosed_eq (hp.continuous.comp (f.continuous.comp (continuous_fst (Y:=Y))))
    (hp.continuous.comp (g.continuous.comp continuous_snd))
  filter_upwards [hc.isOpen_compl.mem_nhds (show (x,y) ∈ _ from e)] with i hi hi'
  exact (hi hi').elim


abbrev localMap (f : C(P,Total b)) (x : P) : E P.dim → E M.dim :=
  writtenInExtChartAt P.model M.model x (baseMap f)

theorem coordDiff (f : C(P,Total b)) (hf : GEO12.Smooth P M (baseMap f))
    (x : P) (hx : P.model.IsInteriorPoint x) :
    ContDiffAt ℝ 1 (localMap f x) (extChartAt P.model x x) ∧
    fderiv ℝ (localMap f x) (extChartAt P.model x x) = derivative f x := by
  have c : ContMDiffAt P.model M.model 1 (baseMap f) x := (hf x).of_le (by simp)
  have r := range_mem_nhds_isInteriorPoint hx
  refine ⟨(contMDiffAt_iff.mp c).2.contDiffAt r,?_⟩
  have e := (c.mdifferentiableAt one_ne_zero).mfderiv_abuse
  rw [fderivWithin_of_mem_nhds r] at e
  exact e.symm

theorem localMap_chart (f : C(P,Total b)) (x y : P) (hy : y ∈ (extChartAt P.model x).source) :
    localMap f x (extChartAt P.model x y) = extChartAt M.model (baseMap f x) (baseMap f y) := by
  simp only [localMap,writtenInExtChartAt,Function.comp_apply,(extChartAt P.model x).left_inv hy]

theorem immersionInj (f : C(P,Total b)) (hf : GEO12.Immersion P M (baseMap f))
    (x : P) (hx : P.model.IsInteriorPoint x) :
    ∃ s ∈ 𝓝 x, InjOn (baseMap f) s := by
  obtain ⟨c,e⟩ := coordDiff f hf.1 x hx
  have hd := c.hasStrictFDerivAt one_ne_zero
  rw [e] at hd
  obtain ⟨s,hs,hi⟩ := strictLocalInj hd (hf.2 x)
  let a := extChartAt P.model x
  refine ⟨a.source ∩ a ⁻¹' s,inter_mem ((isOpen_extChartAt_source x).mem_nhds
    (mem_extChartAt_source _)) (continuousAt_extChartAt x hs),?_⟩
  intro y hy z hz eq
  exact a.injOn hy.1 hz.1 (hi hy.2 hz.2 (by
    rw [localMap_chart f x y hy.1,localMap_chart f x z hz.1,eq]))

theorem isolatedSmooth (f g : C(P,Total b))
    (hf : GEO12.Smooth P M (baseMap f)) (hg : GEO12.Smooth P M (baseMap g))
    (x y : P) (hx : P.model.IsInteriorPoint x) (hy : P.model.IsInteriorPoint y)
    (h : P.dim+P.dim=M.dim) (eq : baseMap f x = baseMap g y)
    (hd : (block h (derivative f x) (derivative g y)).det ≠ 0) :
    ∀ᶠ i : P × P in 𝓝 (x,y), baseMap f i.1 = baseMap g i.2 → i = (x,y) := by
  obtain ⟨cx,dx⟩ := coordDiff f hf x hx
  obtain ⟨cy,dy⟩ := coordDiff g hg y hy
  rw [← dx,← dy] at hd
  let a := extChartAt P.model x
  let l := extChartAt P.model y
  have ax : x ∈ a.source := mem_extChartAt_source x
  have ly : y ∈ l.source := mem_extChartAt_source y
  have e : localMap f x (a x) = localMap g y (l y) := by
    rw [localMap_chart f x x ax,localMap_chart g y y ly,eq]
  have ca : ContinuousAt (fun i : P × P => a i.1) (x,y) :=
    (continuousAt_extChartAt (I:=P.model) x).comp (f:=Prod.fst) continuousAt_fst
  have cl : ContinuousAt (fun i : P × P => l i.2) (x,y) :=
    (continuousAt_extChartAt (I:=P.model) y).comp (f:=Prod.snd) continuousAt_snd
  filter_upwards [(ca.prodMk cl).eventually (isolatedPair h cx cy e hd),
    continuousAt_fst.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds ax),
    continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_source y).mem_nhds ly)] with i hi ha hl hi'
  have pair : (a i.1,l i.2) = (a x,l y) := hi (by
    rw [localMap_chart f x i.1 ha,localMap_chart g y i.2 hl,eq,hi'])
  exact Prod.ext (a.injOn ha ax (congrArg Prod.fst pair)) (l.injOn hl ly (congrArg Prod.snd pair))

private theorem interior_of_closed (hp : ClosedSpace P) (x : P) : P.model.IsInteriorPoint x := by
  apply (P.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  change x ∉ P.model.boundary P
  simp [hp.2]

theorem finiteDoubles (f : C(P,Total b)) (hp : ClosedSpace P)
    (hf : GEO12.Immersion P M (baseMap f)) (h : P.dim+P.dim=M.dim)
    (ht : ∀ x y, x ≠ y → baseMap f x = baseMap f y →
      (block h (derivative f x) (derivative f y)).det ≠ 0) :
    {i : P × P | i.1 ≠ i.2 ∧ baseMap f i.1 = baseMap f i.2}.Finite := by
  let : CompactSpace P := hp.1
  have int := interior_of_closed hp
  apply finiteIsolated
  rintro ⟨x,y⟩
  by_cases e : x = y
  · subst y
    obtain ⟨s,hs,hi⟩ := immersionInj f hf x (int x)
    filter_upwards [continuousAt_fst.preimage_mem_nhds hs,continuousAt_snd.preimage_mem_nhds hs]
      with i ha hl hi'
    exact (hi'.1 (hi ha hl hi'.2)).elim
  by_cases eq : baseMap f x = baseMap f y
  · exact (isolatedSmooth f f hf.1 hf.1 x y (int x) (int y) h eq (ht x y e eq)).mono
      fun _ he hi => he hi.2
  have c := ContMDiff.continuous hf.1
  have hc := isClosed_eq (c.comp (continuous_fst (Y:=P))) (c.comp continuous_snd)
  filter_upwards [hc.isOpen_compl.mem_nhds (show (x,y) ∈ _ from eq)] with i hi hi'
  exact (hi hi'.2).elim


theorem cycle_image (f : C(X,Y)) {c : Cn X p} (hc : cycle c) :
    cycle (imageChain f c) := by
  intro j
  have aux := congrArg (fun t => ModuleCat.Hom.hom t c)
    ((chainMap ℤ ℤ (TopCat.ofHom f)).comm p j)
  refine aux.trans ?_
  change ((chainMap ℤ ℤ (TopCat.ofHom f)).f j).hom
    (((complex ℤ ℤ (TopCat.of X)).d p j).hom c) = 0
  rw [hc j,map_zero]

theorem label_iff (x y : Total b) (a k : Pi1 M b) (ha : down x = down y → prepend a y = x) :
    prepend k⁻¹ x = y ↔ down x = down y ∧ a = k := by
  obtain ⟨one,mul,_⟩ := HCover.action (b:=b)
  constructor
  · intro e
    have eq := congrArg down e
    refine ⟨eq,(HCover.simplyTransitive y x eq.symm).unique (ha eq) ?_⟩
    rw [← e,← mul,mul_inv_cancel,one]
  · rintro ⟨e,rfl⟩
    rw [← ha e,← mul,inv_mul_cancel,one]

/-- For the coefficient at k, precisely the points labelled k become
coincidences upstairs after translating the first map by k⁻¹. -/
theorem countsFromSheets [ConnectedSpace M] {h : p+q=M.dim} {o : GEO12.Orientation M}
    (sheet : IntersectionSheetsSpec.evaluate)
    (H : ∀ y : Cn (Total b) q, cycle y → ∃ φ, Dual o h y φ)
    {L : Cn (Total b) p → Cn (Total b) q → Lambda (Pi1 M b)}
    (val : ∀ x y, cycle x → cycle y → ∀ φ (hy : Dual o h y φ), L x y = capValue hy x) :
    Counts h o L := by
  intro X Y _ _ _ _ _ _ f g c d hc hd hf hg a z hits
  have fin := finiteHits (f:=f) (g:=g) (z:=z) (fun i e => (hits i e).2)
  let s := fin.toFinset
  have hs (i) : i ∈ s ↔ down (f i.1) = down (g i.2) := fin.mem_toFinset
  refine ⟨s,hs,?_⟩
  obtain ⟨φ,hy⟩ := H _ (cycle_image g hd)
  rw [val _ _ (cycle_image f hc) (cycle_image g hd) φ hy]
  apply MonoidAlgebra.coeff_injective
  ext k
  let F := (deck k⁻¹).comp f
  let t := s.filter (fun i => a i = k)
  have ht (i) : i ∈ t ↔ F i.1 = g i.2 := by
    rw [Finset.mem_filter,hs]
    exact (label_iff _ _ _ _ (fun e => (hits i e).1)).symm
  have tf : range F ⊆ interiorLift b := by
    rintro _ ⟨x,rfl⟩
    have hz := hf (show f x ∈ range f from mem_range_self x)
    exact hz
  have th : ∀ i ∈ t, Hit h o F g c d i.1 i.2 (z i) := by
    intro i hi
    exact (hits i ((hs i).mp (Finset.mem_filter.mp hi).1)).2
  have ev := sheet M b o p q h X Y F g c d hc hd tf hg t z ht th φ hy
  have e : imageChain F c = moveChain k⁻¹ (imageChain f c) := by
    change ((chainMap ℤ ℤ (TopCat.ofHom f ≫ TopCat.ofHom (deck k⁻¹))).f p).hom c = _
    rw [P202.SingularChains.chainMap_comp]
    rfl
  rw [e] at ev
  rw [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  refine ev.trans ?_
  unfold t
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [MonoidAlgebra.coeff_single,Finsupp.single_apply,eq_comm]

end Transverse

section Implicit
variable {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Continue a simple zero, with uniqueness on a full product neighborhood. -/
theorem continueZero (F : ℝ × U → W) (x : U) (e : F (0,x) = 0)
    (c : ContDiffAt ℝ 1 F (0,x)) (A : U →L[ℝ] W)
    (d : HasFDerivAt (fun v => F (0,v)) A x) (ha : Function.Bijective A) :
    ∃ z : ℝ → U, Tendsto z (𝓝 0) (𝓝 x) ∧ (∀ᶠ t in 𝓝 0, F (t,z t) = 0) ∧
      ∀ᶠ w : ℝ × U in 𝓝 (0,x), F w = 0 → w.2 = z w.1 := by
  let D := fderiv ℝ F (0,x)
  let S := ContinuousLinearMap.fst ℝ ℝ U
  let B := S.prod D
  let G : ℝ × U → ℝ × W := fun w => (w.1,F w)
  have hd : HasStrictFDerivAt G B (0,x) :=
    S.hasStrictFDerivAt.prodMk (c.hasStrictFDerivAt one_ne_zero)
  have aux : ∀ u, D (0,u) = A u := by
    have h := (c.hasStrictFDerivAt one_ne_zero).hasFDerivAt.comp x
      (ContinuousLinearMap.inr ℝ ℝ U).hasFDerivAt
    exact fun u => DFunLike.congr_fun (h.unique d) u
  have bij : Function.Bijective B := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨r,u⟩ he
      have hr : r = 0 := congrArg Prod.fst he
      subst r
      have hu : D (0,u) = 0 := congrArg Prod.snd he
      rw [aux] at hu
      rw [ha.1 (hu.trans A.map_zero.symm)]
      rfl
    · rintro ⟨r,y⟩
      obtain ⟨u,hu⟩ := ha.2 (y - D (r,0))
      refine ⟨(r,0)+(0,u),?_⟩
      rw [map_add]
      refine Prod.ext (add_zero r) ?_
      change D (r,0) + D (0,u) = y
      rw [aux,hu,add_sub_cancel]
  let L := (LinearEquiv.ofBijective B.toLinearMap bij).toContinuousLinearEquiv
  have hL : HasStrictFDerivAt G (L : ℝ × U →L[ℝ] ℝ × W) (0,x) := hd
  let R := hL.localInverse G L (0,x)
  have h0 : G (0,x) = (0,0) := Prod.ext rfl e
  have t0 : Tendsto (fun r : ℝ => (r,(0:W))) (𝓝 0) (𝓝 (G (0,x))) := by
    rw [h0]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨fun t => (R (t,0)).2,(show ContinuousAt Prod.snd ((0:ℝ),x) from continuousAt_snd).tendsto.comp (hL.localInverse_tendsto.comp t0),?_,?_⟩
  · filter_upwards [t0.eventually hL.eventually_right_inverse] with t ht
    have hr : (R (t,0)).1 = t := congrArg Prod.fst ht
    have hw : F (R (t,0)) = 0 := congrArg Prod.snd ht
    change F (t,(R (t,0)).2) = 0
    exact (congrArg F (Prod.ext hr.symm rfl : (t,(R (t,0)).2) = R (t,0))).trans hw
  · filter_upwards [hL.eventually_left_inverse] with w hw he
    have ht : R (w.1,0) = w := by rw [← he]; exact hw
    exact (congrArg Prod.snd ht).symm

end Implicit

section Motion
variable {M P : Space} {b : M}
abbrev Motion (P : Space) {M : Space} (b : M) := ℝ → C(P,Total b)
abbrev projectMotion (H : Motion P b) := fun z : ℝ × P => baseMap (H z.1) z.2
abbrev SmoothMotion (H : Motion P b) :=
  ContMDiff (𝓘(ℝ,ℝ).prod P.model) M.model ∞ (projectMotion H)

abbrev movingChart (H : Motion P b) (y : P) :=
  fun z : ℝ × E P.dim => extChartAt M.model (baseMap (H 0) y)
    (baseMap (H z.1) ((extChartAt P.model y).symm z.2))

theorem movingChart_smooth (H : Motion P b) (c : SmoothMotion H)
    (y : P) (hy : P.model.IsInteriorPoint y) :
    ContDiffAt ℝ 1 (movingChart H y) (0,extChartAt P.model y y) := by
  let a := extChartAt P.model y
  let z : ℝ × E P.dim := (0,a y)
  let F := fun w : ℝ × E P.dim => (w.1,a.symm w.2)
  have c₁ : ContMDiffAt 𝓘(ℝ,ℝ × E P.dim) 𝓘(ℝ,ℝ) 1 Prod.fst z :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have c₂ : ContMDiffAt 𝓘(ℝ,ℝ × E P.dim) 𝓘(ℝ,E P.dim) 1 Prod.snd z :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have c₃ : ContMDiffAt 𝓘(ℝ,E P.dim) P.model 1 a.symm (a y) :=
    (contMDiffWithinAt_extChartAt_symm_range_self y).contMDiffAt (range_mem_nhds_isInteriorPoint hy)
  have c₄ : ContMDiffAt 𝓘(ℝ,ℝ × E P.dim) (𝓘(ℝ,ℝ).prod P.model) 1 F z :=
    c₁.prodMk (c₃.comp (f:=Prod.snd) z c₂)
  have c₅ : ContMDiffAt 𝓘(ℝ,ℝ × E P.dim) M.model 1 (projectMotion H ∘ F) z :=
    ((c (F z)).of_le (by simp)).comp (f:=F) z c₄
  have c₆ : ContMDiffAt M.model 𝓘(ℝ,E M.dim) 1 (extChartAt M.model (baseMap (H 0) y))
      ((projectMotion H ∘ F) z) := by
    change ContMDiffAt _ _ _ _ (baseMap (H 0) (a.symm (a y)))
    rw [a.left_inv (mem_extChartAt_source y)]
    exact contMDiffAt_extChartAt
  exact contMDiffAt_iff_contDiffAt.mp (c₆.comp (f:=projectMotion H ∘ F) z c₅)

def crossing (H : Motion P b) (x y : P) (w : ℝ × E P.dim × E P.dim) :=
  localMap (H 0) x w.2.1 - movingChart H y (w.1,w.2.2)

theorem crossingTrack (H : Motion P b) (c : SmoothMotion H)
    (hf : GEO12.Smooth P M (baseMap (H 0))) (x y : P)
    (hx : P.model.IsInteriorPoint x) (hy : P.model.IsInteriorPoint y)
    (h : P.dim+P.dim=M.dim) (eq : baseMap (H 0) x = baseMap (H 0) y)
    (hd : (block h (derivative (H 0) x) (derivative (H 0) y)).det ≠ 0) :
    let r := (extChartAt P.model x x,extChartAt P.model y y)
    ∃ z : ℝ → E P.dim × E P.dim, Tendsto z (𝓝 0) (𝓝 r) ∧
      (∀ᶠ t in 𝓝 0, crossing H x y (t,z t) = 0) ∧
      ∀ᶠ w in 𝓝 ((0:ℝ),r), crossing H x y w = 0 → w.2 = z w.1 := by
  intro r
  obtain ⟨cx,dx⟩ := coordDiff (H 0) hf x hx
  obtain ⟨cy,dy⟩ := coordDiff (H 0) hf y hy
  rw [← dx,← dy] at hd
  refine continueZero _ r ?_ ?_ _ ?_ (diffLinear_bijective h _ _ hd)
  · change localMap (H 0) x (extChartAt P.model x x) -
      localMap (H 0) y (extChartAt P.model y y) = 0
    rw [localMap_chart _ x _ (mem_extChartAt_source _),localMap_chart _ y _ (mem_extChartAt_source _),
      eq,sub_self]
  · exact (cx.comp (f:=fun w : ℝ × E P.dim × E P.dim => w.2.1) (0,r)
      (contDiffAt_fst.comp _ contDiffAt_snd)).sub
      ((movingChart_smooth H c y hy).comp (f:=fun w : ℝ × E P.dim × E P.dim => (w.1,w.2.2))
        (0,r) (contDiffAt_fst.prodMk (contDiffAt_snd.comp _ contDiffAt_snd)))
  · exact ((cx.hasStrictFDerivAt one_ne_zero).hasFDerivAt.comp r
        (ContinuousLinearMap.fst ℝ (E P.dim) (E P.dim)).hasFDerivAt).sub
      ((cy.hasStrictFDerivAt one_ne_zero).hasFDerivAt.comp r
        (ContinuousLinearMap.snd ℝ (E P.dim) (E P.dim)).hasFDerivAt)


def meets (H : Motion P b) (t : ℝ) (i : P × P) : Prop :=
  baseMap (H 0) i.1 = baseMap (H t) i.2

/-- Transfer the inverse in coordinates back to the two source charts. -/
theorem persistentHit (H : Motion P b) (c : SmoothMotion H)
    (hf : GEO12.Smooth P M (baseMap (H 0))) (x y : P)
    (hx : P.model.IsInteriorPoint x) (hy : P.model.IsInteriorPoint y)
    (h : P.dim+P.dim=M.dim) (eq : baseMap (H 0) x = baseMap (H 0) y)
    (hd : (block h (derivative (H 0) x) (derivative (H 0) y)).det ≠ 0) :
    ∃ z : ℝ → P × P, Tendsto z (𝓝 0) (𝓝 (x,y)) ∧ (∀ᶠ t in 𝓝 0, meets H t (z t)) ∧
      ∀ᶠ w : ℝ × P × P in 𝓝 (0,x,y), meets H w.1 w.2 → w.2 = z w.1 := by
  let a := extChartAt P.model x
  let l := extChartAt P.model y
  let m := extChartAt M.model (baseMap (H 0) y)
  have ax : x ∈ a.source := mem_extChartAt_source x
  have ly : y ∈ l.source := mem_extChartAt_source y
  obtain ⟨v,tv,hv,uv⟩ := crossingTrack H c hf x y hx hy h eq hd
  let z := fun t => (a.symm (v t).1,l.symm (v t).2)
  have tx : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
    simpa only [a,(extChartAt P.model x).left_inv ax] using
      (continuousAt_extChartAt_symm (I:=P.model) x).tendsto
  have ty : Tendsto l.symm (𝓝 (l y)) (𝓝 y) := by
    simpa only [l,(extChartAt P.model y).left_inv ly] using
      (continuousAt_extChartAt_symm (I:=P.model) y).tendsto
  have p₁ : ContinuousAt Prod.fst (a x,l y) := continuousAt_fst
  have p₂ : ContinuousAt Prod.snd (a x,l y) := continuousAt_snd
  have tz : Tendsto z (𝓝 0) (𝓝 (x,y)) :=
    (tx.comp (p₁.tendsto.comp tv)).prodMk_nhds (ty.comp (p₂.tendsto.comp tv))
  refine ⟨z,tz,?_,?_⟩
  · have f₁ : Tendsto (fun t => baseMap (H 0) (z t).1) (𝓝 0) (𝓝 (baseMap (H 0) x)) :=
      (hf.continuous.comp continuous_fst).continuousAt.tendsto.comp tz
    have f₂ : Tendsto (fun t => baseMap (H t) (z t).2) (𝓝 0) (𝓝 (baseMap (H 0) y)) :=
      (c.continuous.continuousAt (x:=(0,y))).tendsto.comp
        (tendsto_id.prodMk_nhds (continuousAt_snd.tendsto.comp tz))
    have n : m.source ∈ 𝓝 (baseMap (H 0) y) :=
      (isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)
    rw [eq] at f₁
    filter_upwards [hv,f₁ n,f₂ n] with t he h₁ h₂
    apply m.injOn h₁ h₂
    change extChartAt M.model (baseMap (H 0) x) (baseMap (H 0) (z t).1) -
      m (baseMap (H t) (z t).2) = 0 at he
    rw [eq] at he
    exact sub_eq_zero.mp he
  · let J := fun w : ℝ × P × P => (w.1,a w.2.1,l w.2.2)
    have cj : ContinuousAt J (0,x,y) := continuousAt_fst.prodMk
      (((continuousAt_extChartAt (I:=P.model) x).comp (f:=fun w : ℝ × P × P => w.2.1)
        continuousAt_snd.fst).prodMk
      ((continuousAt_extChartAt (I:=P.model) y).comp (f:=fun w : ℝ × P × P => w.2.2)
        continuousAt_snd.snd))
    filter_upwards [cj.eventually uv,
      continuousAt_snd.fst.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds ax),
      continuousAt_snd.snd.preimage_mem_nhds ((isOpen_extChartAt_source y).mem_nhds ly)]
      with w hw ha hl he
    have E : (a w.2.1,l w.2.2) = v w.1 := by
      apply hw
      change extChartAt M.model (baseMap (H 0) x) (baseMap (H 0) (a.symm (a w.2.1))) -
        m (baseMap (H w.1) (l.symm (l w.2.2))) = 0
      unfold meets at he
      rw [a.left_inv ha,l.left_inv hl,eq,he]
      exact sub_self _
    unfold z
    rw [← E,a.left_inv ha,l.left_inv hl]


def velocity (H : Motion P b) (x : P) : E M.dim :=
  mfderiv 𝓘(ℝ,ℝ) M.model (fun t => baseMap (H t) x) 0 (1 : ℝ)

/-- The time derivative and the spatial derivative are the two restrictions
of the derivative of the moving chart. -/
theorem movingChart_deriv (H : Motion P b) (c : SmoothMotion H)
    (hf : GEO12.Smooth P M (baseMap (H 0))) (x : P) (hx : P.model.IsInteriorPoint x)
    (r : ℝ) (u : E P.dim) :
    fderiv ℝ (movingChart H x) (0,extChartAt P.model x x) (r,u) =
      r • velocity H x + derivative (H 0) x u := by
  let a := extChartAt P.model x
  let D := fderiv ℝ (movingChart H x) (0,a x)
  have hd : HasFDerivAt (movingChart H x) D (0,a x) :=
    ((movingChart_smooth H c x hx).hasStrictFDerivAt one_ne_zero).hasFDerivAt
  have space : D (0,u) = derivative (H 0) x u := by
    obtain ⟨cf,df⟩ := coordDiff (H 0) hf x hx
    have e := hd.comp (a x) (ContinuousLinearMap.inr ℝ ℝ (E P.dim)).hasFDerivAt
    rw [← df]
    exact DFunLike.congr_fun (e.unique ((cf.hasStrictFDerivAt one_ne_zero).hasFDerivAt)) u
  have time : D (1,0) = velocity H x := by
    let path := fun t => baseMap (H t) x
    have cp : ContMDiff 𝓘(ℝ,ℝ) M.model ∞ path :=
      c.comp (f:=fun t : ℝ => (t,x)) (contMDiff_id.prodMk contMDiff_const)
    have dr : HasFDerivAt (fun t : ℝ => (t,a x)) (ContinuousLinearMap.inl ℝ ℝ (E P.dim)) 0 :=
      (hasFDerivAt_id (𝕜:=ℝ) (0:ℝ)).prodMk (hasFDerivAt_const _ _)
    have d := hd.comp 0 dr
    have dr' : HasFDerivAt (fun t => extChartAt M.model (path 0) (path t))
        (D.comp (ContinuousLinearMap.inl ℝ ℝ (E P.dim))) 0 := by
      simpa only [Function.comp_def,movingChart,a,(extChartAt P.model x).left_inv
        (mem_extChartAt_source x),path] using d
    have md := ((cp 0).mdifferentiableAt (by simp)).mfderiv_abuse
    simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,modelWithCornersSelf_coe,
      range_id,fderivWithin_univ,PartialEquiv.refl_symm,PartialEquiv.refl_coe,Function.comp_id] at md
    exact (congrArg (fun L : ℝ →L[ℝ] E M.dim => L 1) dr'.fderiv.symm).trans
      (congrArg (fun L : ℝ →L[ℝ] E M.dim => L 1) md.symm)
  change D (r,u) = _
  rw [show (r,u) = r • ((1:ℝ),(0:E P.dim)) + (0,u) by simp, map_add,map_smul,time,space]

theorem diagonalAvoidance (H : Motion P b) (c : SmoothMotion H)
    (hf : GEO12.Smooth P M (baseMap (H 0))) (x : P) (hx : P.model.IsInteriorPoint x)
    (V : Fin P.dim → P → E M.dim) (fr : Framing (H 0) V)
    (j : Fin P.dim) (vel : velocity H x = V j x) :
    ∀ᶠ w : ℝ × P × P in 𝓝 (0,x,x), 0 < w.1 → ¬meets H w.1 w.2 := by
  let a := extChartAt P.model x
  let D := fderiv ℝ (movingChart H x) (0,a x)
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨r,u⟩ he
    have e : derivative (H 0) x u + ∑ i, (Pi.single j r : E P.dim) i • V i x = 0 := by
      change fderiv ℝ (movingChart H x) (0,a x) (r,u) = 0 at he
      rw [movingChart_deriv H c hf x hx,vel,add_comm] at he
      simpa [Pi.single_apply,ite_smul] using he
    have hz : ((u,Pi.single j r) : E P.dim × E P.dim) = 0 := by
      apply (fr.2 x).1
      simpa using e
    have hu : u = 0 := congrArg Prod.fst hz
    have hr : r = 0 := by simpa using congrFun (congrArg Prod.snd hz) j
    simp [hu,hr]
  obtain ⟨s,hs,hi⟩ := strictLocalInj
    ((movingChart_smooth H c x hx).hasStrictFDerivAt one_ne_zero) inj
  have ax : x ∈ a.source := mem_extChartAt_source _
  have cx : ContinuousAt (fun w : ℝ × P × P => ((0:ℝ),a w.2.1)) (0,x,x) :=
    continuousAt_const.prodMk ((continuousAt_extChartAt (I:=P.model) x).comp
      (f:=fun w : ℝ × P × P => w.2.1) continuousAt_snd.fst)
  have cy : ContinuousAt (fun w : ℝ × P × P => (w.1,a w.2.2)) (0,x,x) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I:=P.model) x).comp
      (f:=fun w : ℝ × P × P => w.2.2) continuousAt_snd.snd)
  filter_upwards [cx hs,cy hs,
    continuousAt_snd.fst.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds ax),
    continuousAt_snd.snd.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds ax)]
    with w h₁ h₂ ha hl ht he
  apply ht.ne
  apply congrArg Prod.fst (hi h₁ h₂ ?_)
  change extChartAt M.model (baseMap (H 0) x) (baseMap (H 0) (a.symm (a w.2.1))) =
    extChartAt M.model (baseMap (H 0) x) (baseMap (H w.1) (a.symm (a w.2.2)))
  rw [a.left_inv ha,a.left_inv hl]
  exact congrArg _ he


/-- For a sufficiently short displacement the only intersections are
continuations of the ordered non-diagonal coincidences. -/
theorem globalTracks (H : Motion P b) (c : SmoothMotion H)
    (hp : ClosedSpace P) (hf : GEO12.Smooth P M (baseMap (H 0)))
    (V : Fin P.dim → P → E M.dim) (fr : Framing (H 0) V)
    (j : Fin P.dim) (vel : ∀ x, velocity H x = V j x)
    (h : P.dim+P.dim=M.dim) (s : Finset (P × P))
    (hs : ∀ i, i ∈ s ↔ i.1 ≠ i.2 ∧ meets H 0 i)
    (hd : ∀ i ∈ s, (block h (derivative (H 0) i.1) (derivative (H 0) i.2)).det ≠ 0) :
    ∃ z : (P × P) → ℝ → P × P, (∀ i ∈ s, Tendsto (z i) (𝓝 0) (𝓝 i)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), InjOn (fun i => z i t) (s : Set (P × P)) ∧
        ∀ w, w ∈ s.image (fun i => z i t) ↔ meets H t w := by
  let : CompactSpace P := hp.1
  have int := interior_of_closed hp
  have tracks (i : P × P) : ∃ u : ℝ → P × P, i ∈ s →
      Tendsto u (𝓝 0) (𝓝 i) ∧ (∀ᶠ t in 𝓝 0, meets H t (u t)) ∧
      ∀ᶠ w : ℝ × P × P in 𝓝 (0,i), meets H w.1 w.2 → w.2 = u w.1 := by
    by_cases hi : i ∈ s
    · obtain ⟨u,hu⟩ := persistentHit H c hf i.1 i.2 (int _) (int _) h
        ((hs i).mp hi).2 (hd i hi)
      exact ⟨u,fun _ => hu⟩
    exact ⟨fun _ => i,fun e => (hi e).elim⟩
  choose z hz using tracks
  refine ⟨z,fun i hi => (hz i hi).1,?_⟩
  have inj : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ s, ∀ k ∈ s, z i t = z k t → i = k := by
    refine (eventually_all_finset s).mpr fun i hi => (eventually_all_finset s).mpr fun k hk => ?_
    by_cases eq : i = k
    · exact Eventually.of_forall fun _ _ => eq
    have cl : IsClosed {w : (P × P) × (P × P) | w.1 = w.2} :=
      isClosed_eq continuous_fst continuous_snd
    have ne := cl.isOpen_compl.mem_nhds (show (i,k) ∈ _ from eq)
    filter_upwards [((hz i hi).1.prodMk_nhds (hz k hk).1) ne] with t ht et
    exact (ht et).elim
  have good : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ s, meets H t (z i t) :=
    (eventually_all_finset s).mpr fun i hi => (hz i hi).2.1
  have cover : ∀ᶠ t in 𝓝 (0:ℝ), ∀ w ∈ (univ : Set (P × P)),
      0 < t → meets H t w → w ∈ s.image (fun i => z i t) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨x,y⟩ _
    by_cases e : x = y
    · subst y
      filter_upwards [diagonalAvoidance H c hf x (int x) V fr j (vel x)] with w hw ht he
      exact (hw ht he).elim
    by_cases eq : meets H 0 (x,y)
    · have hi := (hs (x,y)).mpr ⟨e,eq⟩
      filter_upwards [(hz _ hi).2.2] with w hw _ he
      exact Finset.mem_image.mpr ⟨_,hi,(hw he).symm⟩
    have c₁ : Continuous (fun w : ℝ × P × P => baseMap (H 0) w.2.1) :=
      hf.continuous.comp continuous_snd.fst
    have c₂ : Continuous (fun w : ℝ × P × P => baseMap (H w.1) w.2.2) :=
      c.continuous.comp (continuous_fst.prodMk continuous_snd.snd)
    filter_upwards [(c₁.continuousAt.ne_iff_eventually_ne c₂.continuousAt).mp
      (show baseMap (H 0) x ≠ baseMap (H 0) y from eq)] with w hw _ he
    exact (hw he).elim
  rw [eventually_nhdsWithin_iff]
  filter_upwards [inj,good,cover] with t it gt ct ht
  refine ⟨fun i hi k hk => it i hi k hk,fun w => ⟨?_,ct w (mem_univ w) ht⟩⟩
  intro hw
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
  exact gt i hi

theorem persistentLabel [ConnectedSpace M] (H : Motion P b)
    (lift : Continuous (fun z : ℝ × P => H z.1 z.2))
    (i : P × P) (u : ℝ → P × P) (tu : Tendsto u (𝓝 0) (𝓝 i))
    (a : Pi1 M b) (ha : prepend a (H 0 i.2) = H 0 i.1) :
    ∀ᶠ t in 𝓝 0, meets H t (u t) → prepend a (H t (u t).2) = H 0 (u t).1 := by
  have hp : IsCoveringMap (down (b:=b)) := IntersectionFundamental.covering b
  obtain ⟨W,ho,hw,inj⟩ := hp.isLocalHomeomorph.isLocallyInjective (H 0 i.1)
  have l : Tendsto (fun t => prepend a (H t (u t).2)) (𝓝 0) (𝓝 (prepend a (H 0 i.2))) :=
    (((HCover.action (b:=b)).2.2.2 a).comp lift).continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds (continuousAt_snd.tendsto.comp tu))
  have r : Tendsto (fun t => H 0 (u t).1) (𝓝 0) (𝓝 (H 0 i.1)) :=
    ((H 0).continuous.comp continuous_fst).continuousAt.tendsto.comp tu
  rw [ha] at l
  filter_upwards [l (ho.mem_nhds hw),r (ho.mem_nhds hw)] with t hl hr e
  exact inj hl hr (Eq.symm e)


/-- Local stability of the ordered frame at an intersection. -/
def StableCrossing (h : P.dim+P.dim=M.dim) (o : GEO12.Orientation M)
    (u : GEO12.Orientation P) (H : Motion P b) (i : P × P) : Prop :=
  ∀ᶠ w : ℝ × P × P in 𝓝 (0,i), meets H w.1 w.2 →
    (block h (derivative (H 0) w.2.1) (derivative (H w.1) w.2.2)).det ≠ 0 ∧
    orientedSign h o u (H 0) (H w.1) w.2.1 w.2.2 =
      orientedSign h o u (H 0) (H 0) i.1 i.2

/-- The deck label is determined on the whole ordered locus. -/
def label (H : Motion P b) (i : P × P) : Pi1 M b :=
  if e : meets H 0 i then (HCover.simplyTransitive (H 0 i.2) (H 0 i.1) e.symm).exists.choose
  else 1

theorem label_spec (H : Motion P b) (i : P × P) (hi : meets H 0 i) :
    prepend (label H i) (H 0 i.2) = H 0 i.1 := by
  rw [label,dite_eq_left hi]
  exact (HCover.simplyTransitive (H 0 i.2) (H 0 i.1) hi.symm).exists.choose_spec

theorem pushedCount [ConnectedSpace M] (H : Motion P b) (c : SmoothMotion H)
    (lift : Continuous (fun z : ℝ × P => H z.1 z.2))
    (hp : ClosedSpace P) (hf : GEO12.Smooth P M (baseMap (H 0)))
    (V : Fin P.dim → P → E M.dim) (fr : Framing (H 0) V)
    (j : Fin P.dim) (vel : ∀ x, velocity H x = V j x)
    (h : P.dim+P.dim=M.dim) (o : GEO12.Orientation M) (u : GEO12.Orientation P)
    (s : Finset (P × P)) (hs : ∀ i, i ∈ s ↔ i.1 ≠ i.2 ∧ meets H 0 i)
    (hd : ∀ i ∈ s, (block h (derivative (H 0) i.1) (derivative (H 0) i.2)).det ≠ 0)
    (stable : ∀ i ∈ s, StableCrossing h o u H i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ T : Finset (P × P),
      (∀ i, i ∈ T ↔ meets H t i) ∧
      (∀ i ∈ T, (block h (derivative (H 0) i.1) (derivative (H t) i.2)).det ≠ 0) ∧
      ∀ (r : Finset (P × P)), r ⊆ s → (∀ i ∈ s, i ∈ r ↔ i.swap ∉ r) →
      ∀ a d : P × P → Pi1 M b,
      (∀ i ∈ r, prepend (a i) (H 0 i.2) = H 0 i.1) →
      (∀ i ∈ T, prepend (d i) (H t i.2) = H 0 i.1) →
      let v := ∑ i ∈ r, MonoidAlgebra.single (a i) (orientedSign h o u (H 0) (H 0) i.1 i.2)
      (∑ i ∈ T, MonoidAlgebra.single (d i) (orientedSign h o u (H 0) (H t) i.1 i.2)) =
        v + epsilon (Pi1 M b) P.dim * bar v := by
  have hlabel (i) (hi : i ∈ s) := label_spec H i ((hs i).mp hi).2
  obtain ⟨z,tz,hz⟩ := globalTracks H c hp hf V fr j vel h s hs hd
  have keep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ s, meets H t (z i t) →
      prepend (label H i) (H t (z i t).2) = H 0 (z i t).1 ∧
      (block h (derivative (H 0) (z i t).1) (derivative (H t) (z i t).2)).det ≠ 0 ∧
      orientedSign h o u (H 0) (H t) (z i t).1 (z i t).2 =
        orientedSign h o u (H 0) (H 0) i.1 i.2 := by
    refine (eventually_all_finset s).mpr fun i hi => ?_
    have tend : Tendsto (fun t => (t,z i t)) (𝓝 0) (𝓝 (0,i)) :=
      tendsto_id.prodMk_nhds (tz i hi)
    filter_upwards [persistentLabel H lift i _ (tz i hi) _ (hlabel i hi),
      tend.eventually (stable i hi)] with t ht he e
    exact ⟨ht e,he e⟩
  filter_upwards [hz,keep.filter_mono nhdsWithin_le_nhds] with t ht kt
  let T := s.image (fun i => z i t)
  have mem (i) (hi : i ∈ s) : z i t ∈ T := Finset.mem_image_of_mem _ hi
  have kept (i) (hi : i ∈ s) := kt i hi ((ht.2 _).mp (mem i hi))
  refine ⟨T,ht.2,?_,?_⟩
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact (kept k hk).2.1
  intro r hr ho a d ha hd' v
  have swap (i) (hi : i ∈ s) : i.swap ∈ s :=
    (hs _).mpr ⟨((hs _).mp hi).1.symm,Eq.symm ((hs _).mp hi).2⟩
  have v_eq : v = ∑ i ∈ r, MonoidAlgebra.single (label H i)
      (orientedSign h o u (H 0) (H 0) i.1 i.2) := by
    apply Finset.sum_congr rfl
    intro i hi
    have eq := (HCover.simplyTransitive (H 0 i.2) (H 0 i.1)
      (Eq.symm ((hs i).mp (hr hi)).2)).unique (ha _ hi) (hlabel _ (hr hi))
    rw [eq]
  rw [v_eq]
  refine Eq.trans ?_ (orderedSum h o u (H 0) s r (label H) swap hlabel hd hr ho)
  unfold T
  rw [Finset.sum_image ht.1]
  apply Finset.sum_congr rfl
  intro i hi
  have me := (ht.2 _).mp (mem i hi)
  have eq := (HCover.simplyTransitive (H t (z i t).2) (H 0 (z i t).1)
    (Eq.symm me)).unique (hd' _ (mem i hi)) (kept i hi).1
  rw [eq,(kept i hi).2.2]

end Motion

open IntersectionFundamental (triv coord)

section FrameChange
open IntersectionFundamental (mat mat_comp coord_unit sign_mul frameSign chartSign_eq
  sign_stable frameSign_stable)
set_option backward.isDefEq.respectTransparency false
variable {M P : Space} {p q : ℕ}

theorem block_cols (h : p+q=M.dim) (A : E p →L[ℝ] E M.dim) (B : E q →L[ℝ] E M.dim) :
    block h A B = (Matrix.fromCols (mat A) (mat B)).submatrix id
      (finSumFinEquiv.trans (finCongr h)).symm := by
  ext i j
  obtain ⟨k,rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective j
  rw [Matrix.submatrix_apply,Equiv.symm_apply_apply]
  cases k <;> simp [block,mat,finCongr,LinearMap.toMatrix'_apply]

theorem block_change (h : p+q=M.dim) (A A' : E p →L[ℝ] E M.dim)
    (B B' : E q →L[ℝ] E M.dim) (R : E p →L[ℝ] E p) (S : E q →L[ℝ] E q)
    (T : E M.dim →L[ℝ] E M.dim)
    (ha : T.comp A = A'.comp R) (hb : T.comp B = B'.comp S) :
    (mat T).det * (block h A B).det =
      (block h A' B').det * ((mat R).det * (mat S).det) := by
  let e := (finSumFinEquiv.trans (finCongr h)).symm
  let U := Matrix.fromBlocks (mat R) 0 0 (mat S)
  have eq : mat T * block h A B = block h A' B' * U.submatrix e e := by
    rw [block_cols,block_cols]
    change (mat T).submatrix id (Equiv.refl _) * (Matrix.fromCols (mat A) (mat B)).submatrix
      (Equiv.refl _) e = (Matrix.fromCols (mat A') (mat B')).submatrix id e * U.submatrix e e
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.mul_fromCols,
      ← mat_comp,← mat_comp,ha,hb,mat_comp,mat_comp]
    simp [U,Matrix.fromCols_mul_fromBlocks]
  rw [← Matrix.det_mul,eq,Matrix.det_mul,Matrix.det_submatrix_equiv_self]
  exact congrArg _ (Matrix.det_fromBlocks_zero₂₁ (mat R) 0 (mat S))

variable {b : M}

def movingD (H : Motion P b) (y : P) (w : ℝ × P) : E P.dim →L[ℝ] E M.dim :=
  inTangentCoordinates P.model M.model Prod.snd (projectMotion H)
    (fun z => mfderiv P.model M.model (baseMap (H z.1)) z.2) (0,y) w

theorem movingD_cont (H : Motion P b) (c : SmoothMotion H) (y : P) :
    ContinuousAt (movingD H y) (0,y) := by
  let F := fun w : ℝ × P => baseMap (H w.1)
  let I := 𝓘(ℝ,ℝ).prod P.model
  have d : ContMDiff (I.prod P.model) M.model ∞ (Function.uncurry F) :=
    c.comp (f:=fun w : (ℝ × P) × P => (w.1.1,w.2))
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  have e : ContMDiffAt I P.model ∞ Prod.snd ((0:ℝ),y) := contMDiffAt_snd
  exact ((d ((0,y),y)).mfderiv F Prod.snd e (by simp)).continuousAt

theorem movingD_comp (H : Motion P b) (y : P) (w : ℝ × P)
    (hy : w.2 ∈ (triv y).baseSet) :
    (coord (projectMotion H (0,y)) (projectMotion H w)).comp (derivative (H w.1) w.2) =
      (movingD H y w).comp (coord y w.2) := by
  apply ContinuousLinearMap.ext
  intro v
  have he := (triv y).symmL_continuousLinearMapAt (R:=ℝ) hy v
  exact congrArg (fun z => coord (projectMotion H (0,y)) (projectMotion H w)
    (derivative (H w.1) w.2 z)) he.symm

theorem block_cont (h : p+q=M.dim) :
    Continuous (fun z : (E p →L[ℝ] E M.dim) × (E q →L[ℝ] E M.dim) =>
      (block h z.1 z.2).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  obtain ⟨l,rfl⟩ := (finCongr h).surjective j
  refine Fin.addCases (m:=p) (n:=q) ?_ ?_ l
  · intro k
    simp only [block,Matrix.of_apply,finCongr_apply,Fin.cast_cast,Fin.cast_eq_self,Fin.append_left]
    fun_prop
  · intro k
    simp [block,finCongr]
    fun_prop


theorem sign_transfer {a b r s t : ℝ} (e : t*a = b*(r*s))
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    (a ≠ 0 ↔ b ≠ 0) ∧ (b ≠ 0 → sign a = sign r * sign s * sign t * sign b) := by
  have iff' : a ≠ 0 ↔ b ≠ 0 := by
    simpa [hr,hs,ht] using (show t*a ≠ 0 ↔ b*(r*s) ≠ 0 by rw [e])
  refine ⟨iff',fun hb => ?_⟩
  have eq := congrArg sign e
  rw [sign_mul ht (iff'.mpr hb),sign_mul hb (mul_ne_zero hr hs),sign_mul hr hs] at eq
  have sq : sign t * sign t = 1 := by unfold sign; split <;> norm_num
  calc
    sign a = sign t * (sign t * sign a) := by rw [← mul_assoc,sq,one_mul]
    _ = _ := by rw [eq]; ring

def detPair (h : P.dim+P.dim=M.dim) (z : (E P.dim →L[ℝ] E M.dim) × (E P.dim →L[ℝ] E M.dim)) :=
  (block h z.1 z.2).det

def fixedDet (H : Motion P b) (h : P.dim+P.dim=M.dim) (x y : P) :=
  detPair (P:=P) (M:=M) h ∘ (fun w : ℝ × P × P =>
    (movingD H x (0,w.2.1),movingD H y (w.1,w.2.2)))

theorem fixedDet_cont (H : Motion P b) (c : SmoothMotion H)
    (h : P.dim+P.dim=M.dim) (x y : P) :
    ContinuousAt (fixedDet H h x y) (0,x,y) := by
  have ca := (movingD_cont H c x).comp
    (f:=fun w : ℝ × P × P => ((0:ℝ),w.2.1)) (x:=(0,x,y))
    (continuousAt_const.prodMk continuousAt_snd.fst)
  have cb := (movingD_cont H c y).comp
    (f:=fun w : ℝ × P × P => (w.1,w.2.2)) (x:=(0,x,y))
    (continuousAt_fst.prodMk continuousAt_snd.snd)
  have hd : Continuous (detPair (P:=P) (M:=M) h) := block_cont h
  unfold fixedDet
  exact hd.continuousAt.comp (ca.prodMk cb)

theorem sign_in_frames (H : Motion P b) (h : P.dim+P.dim=M.dim)
    (o : GEO12.Orientation M) (u : GEO12.Orientation P)
    {x y : P} (e : meets H 0 (x,y)) {w : ℝ × P × P} (ew : meets H w.1 w.2)
    (hx : w.2.1 ∈ (triv x).baseSet) (hy : w.2.2 ∈ (triv y).baseSet)
    (hm : baseMap (H 0) w.2.1 ∈ (triv (baseMap (H 0) x)).baseSet) :
    ((block h (derivative (H 0) w.2.1) (derivative (H w.1) w.2.2)).det ≠ 0 ↔
      fixedDet H h x y w ≠ 0) ∧
    (fixedDet H h x y w ≠ 0 →
      orientedSign h o u (H 0) (H w.1) w.2.1 w.2.2 =
        frameSign u x w.2.1 * frameSign u y w.2.2 *
        frameSign o (baseMap (H 0) x) (baseMap (H 0) w.2.1) * sign (fixedDet H h x y w)) := by
  have a := movingD_comp H x (0,w.2.1) hx
  have b' := movingD_comp H y (w.1,w.2.2) hy
  have ep : projectMotion H (0,x) = projectMotion H (0,y) := e
  have ew' : projectMotion H (0,w.2.1) = projectMotion H (w.1,w.2.2) := ew
  rw [← ep,← ew'] at b'
  have eq := block_change h _ _ _ _ _ _ _ a b'
  obtain ⟨iff',sg⟩ := sign_transfer eq (coord_unit hx) (coord_unit hy) (coord_unit hm)
  refine ⟨iff',fun hd => ?_⟩
  unfold orientedSign
  rw [chartSign_eq u hx,chartSign_eq u hy,chartSign_eq o hm,sg hd]
  have sq (r : ℝ) : sign r ^ 2 = 1 := by unfold sign; split <;> norm_num
  change sign (mat (coord x w.2.1)).det * frameSign u x w.2.1 *
      (sign (mat (coord y w.2.2)).det * frameSign u y w.2.2) *
      (sign (mat (coord (baseMap (H 0) x) (baseMap (H 0) w.2.1))).det *
       frameSign o (baseMap (H 0) x) (baseMap (H 0) w.2.1)) *
      (sign (mat (coord x w.2.1)).det * sign (mat (coord y w.2.2)).det *
       sign (mat (coord (baseMap (H 0) x) (baseMap (H 0) w.2.1))).det *
       sign (fixedDet H h x y w)) = _
  ring_nf
  simp only [sq,one_mul,mul_one]

theorem stableCrossing (H : Motion P b) (c : SmoothMotion H)
    (h : P.dim+P.dim=M.dim) (o : GEO12.Orientation M) (u : GEO12.Orientation P)
    (x y : P) (e : meets H 0 (x,y))
    (hd : (block h (derivative (H 0) x) (derivative (H 0) y)).det ≠ 0) :
    StableCrossing h o u H (x,y) := by
  have base (X : Space) (a : X) : a ∈ (triv a).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ _
  have origin := sign_in_frames H h o u e (w:=(0,x,y)) e (base _ x) (base _ y) (base _ _)
  have hn := origin.1.mp hd
  have cm : Continuous (fun w : ℝ × P × P => baseMap (H 0) w.2.1) :=
    c.continuous.comp (continuous_const.prodMk continuous_snd.fst)
  unfold StableCrossing
  filter_upwards [continuousAt_snd.fst.eventually (frameSign_stable u x),
    continuousAt_snd.snd.eventually (frameSign_stable u y),
    (cm.tendsto (0,x,y)).eventually (frameSign_stable o _),
    sign_stable (fixedDet_cont H c h x y) hn] with w hx hy hm hw ew
  have here := sign_in_frames H h o u e (w:=w) ew hx.1 hy.1 hm.1
  refine ⟨here.1.mpr hw.1,?_⟩
  exact (here.2 hw.1).trans ((congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) hx.2 hy.2) hm.2) hw.2).trans (origin.2 hn).symm)


theorem movingD_injective (H : Motion P b) (y : P) (w : ℝ × P)
    (hy : w.2 ∈ (triv y).baseSet)
    (hm : projectMotion H w ∈ (triv (projectMotion H (0,y))).baseSet) :
    Function.Injective (movingD H y w) ↔ Function.Injective (derivative (H w.1) w.2) := by
  constructor
  · intro hi x z he
    have e : coord y w.2 x = coord y w.2 z := by
      apply hi
      have eq := movingD_comp H y w hy
      exact (DFunLike.congr_fun eq x).symm.trans
        ((congrArg (coord (projectMotion H (0,y)) (projectMotion H w)) he).trans
          (DFunLike.congr_fun eq z))
    exact (Function.LeftInverse.injective
      (fun (v : E P.dim) => (triv y).symmL_continuousLinearMapAt (R:=ℝ) hy v)) e
  · intro hi
    let t := triv (projectMotion H (0,y))
    have a := Function.LeftInverse.injective
      (fun v => t.symmL_continuousLinearMapAt (R:=ℝ) hm v)
    have b' := Function.LeftInverse.injective
      (fun v => (triv y).continuousLinearMapAt_symmL (R:=ℝ) hy v)
    exact a.comp (hi.comp b')

theorem immersion_near (H : Motion P b) (c : SmoothMotion H)
    (hp : ClosedSpace P) (hf : GEO12.Immersion P M (baseMap (H 0)))
    (int : range (H 0) ⊆ interiorLift b) :
    ∀ᶠ t in 𝓝 (0:ℝ), range (H t) ⊆ interiorLift b ∧ GEO12.Immersion P M (baseMap (H t)) := by
  let : CompactSpace P := hp.1
  have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ (univ : Set P),
      projectMotion H (t,x) ∈ M.model.interior M ∧ Function.Injective (derivative (H t) x) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    have hy : y ∈ (triv y).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    have hm : projectMotion H (0,y) ∈ (triv (projectMotion H (0,y))).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt _ _ _
    have hj : Function.Injective (movingD H y (0,y)) :=
      (movingD_injective H y _ hy hm).mpr (hf.2 y)
    have ho := (movingD_cont H c y) (ContinuousLinearMap.isOpen_injective.mem_nhds hj)
    have cp := c.continuous.tendsto (0,y)
    have mi : projectMotion H (0,y) ∈ M.model.interior M := int (mem_range_self y)
    filter_upwards [ho,continuousAt_snd ((triv y).open_baseSet.mem_nhds hy),
      cp ((triv _).open_baseSet.mem_nhds hm),
      cp ((M.model.isOpen_interior (n:=∞) (by simp)).mem_nhds mi)] with w hi hy' hm' mi'
    exact ⟨mi',(movingD_injective H y w hy' hm').mp hi⟩
  filter_upwards [all] with t ht
  refine ⟨?_,c.comp (f:=fun x : P => (t,x)) (contMDiff_const.prodMk contMDiff_id),
    fun x => (ht x trivial).2⟩
  rintro _ ⟨x,rfl⟩
  exact (ht x trivial).1

end FrameChange

theorem pushOffOfMotion (build : ∀ (M P : Space) [ConnectedSpace M] (b : M)
    (f : C(P,Total b)) (V : Fin P.dim → P → E M.dim) (j : Fin P.dim),
    ClosedSpace P → range f ⊆ interiorLift b → GEO12.Immersion P M (baseMap f) →
    Framing f V → ∃ H : Motion P b, H 0 = f ∧ Continuous (fun z : ℝ × P => H z.1 z.2) ∧
      SmoothMotion H ∧ ∀ x, velocity H x = V j x) :
    IntersectionSpec.pushOff := by
  intro M P _ b h o u f V j hp int hf fr ht _
  obtain ⟨H,h0,lift,c,vel⟩ := build M P b f V j hp int hf fr
  subst f
  let fin := finiteDoubles (H 0) hp hf h ht
  let s := fin.toFinset
  have hs (i) : i ∈ s ↔ i.1 ≠ i.2 ∧ meets H 0 i := fin.mem_toFinset
  have hd (i) (hi : i ∈ s) := ht i.1 i.2 ((hs i).mp hi).1 ((hs i).mp hi).2
  have stable (i) (hi : i ∈ s) : StableCrossing h o u H i :=
    stableCrossing H c h o u i.1 i.2 ((hs i).mp hi).2 (hd i hi)
  refine ⟨s,hs,H,rfl,lift,c,vel,?_⟩
  filter_upwards [(immersion_near H c hp hf int).filter_mono nhdsWithin_le_nhds,
    pushedCount H c lift hp hf.1 V fr j vel h o u s hs hd stable] with t hi ct
  exact ⟨hi.1,hi.2,ct⟩


section Construction
variable {M P : Space} {b : M}
set_option backward.isDefEq.respectTransparency false

theorem liftFamily [ConnectedSpace M] (f : C(P,Total b)) (F : ℝ × P → M)
    (c : Continuous F) (h : ∀ x, F (0,x) = baseMap f x) :
    ∃ H : Motion P b, H 0 = f ∧ Continuous (fun z : ℝ × P => H z.1 z.2) ∧
      projectMotion H = F := by
  have cov : IsCoveringMap (down (b:=b)) := IntersectionFundamental.covering b
  let G : C(unitInterval × (ℝ × P), M) :=
    ⟨fun z => F (z.1.val * z.2.1,z.2.2), c.comp (by fun_prop)⟩
  let g : C(ℝ × P, Total b) := ⟨fun z => f z.2, f.continuous.comp continuous_snd⟩
  have h0 : ∀ z, G (0,z) = down (g z) := by
    intro z
    change F ((0:ℝ)*z.1,z.2) = baseMap f z.2
    rw [zero_mul,h]
  let L := cov.liftHomotopy G g h0
  have e (s : unitInterval) (t : ℝ) (x : P) : down (L (s,t,x)) = F (s.val*t,x) :=
    congrFun (cov.liftHomotopy_lifts G g h0) (s,t,x)
  refine ⟨fun t => ⟨fun x => L (1,t,x),by fun_prop⟩,?_,L.continuous.comp
    (continuous_const.prodMk continuous_id),?_⟩
  · ext x
    change L (1,0,x) = f x
    have k : Continuous (fun s : unitInterval => L (s,0,x)) := by fun_prop
    refine (cov.const_of_comp k ?_ 1 0).trans (cov.liftHomotopy_zero G g h0 (0,x))
    intro s t
    simp only [e,mul_zero]
  · funext z
    change down (L (1,z.1,z.2)) = F z
    simp [e]


theorem solveLocal {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (D : P → U →L[ℝ] W) (w : P → W) (x : P) (ho : Function.Surjective (D x))
    (hs : ∀ᶠ y in 𝓝 x, ContMDiffAt P.model 𝓘(ℝ,U →L[ℝ] W) ∞ D y ∧
      ContMDiffAt P.model 𝓘(ℝ,W) ∞ w y) :
    ∃ g : P → U, ∀ᶠ y in 𝓝 x, ContMDiffAt P.model 𝓘(ℝ,U) ∞ g y ∧ D y (g y) = w y := by
  obtain ⟨r,hr⟩ := (D x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ho)
  let R := r.toContinuousLinearMap
  let B := fun y => (D y).comp R
  have hb : (B x).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ W,?_⟩
    exact ContinuousLinearMap.ext fun v => (DFunLike.congr_fun hr v).symm
  have cb : ∀ᶠ y in 𝓝 x, ContMDiffAt P.model 𝓘(ℝ,W →L[ℝ] W) ∞ B y :=
    hs.mono fun y h => h.1.clm_comp contMDiffAt_const
  refine ⟨fun y => R ((B y).inverse (w y)),?_⟩
  filter_upwards [hs,cb,cb.self_of_nhds.continuousAt.eventually hb.eventually_nhds]
    with y h c i
  have ci : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (B y) := i.contDiffAt_map_inverse
  exact ⟨contMDiffAt_const.clm_apply ((ci.comp_contMDiffAt c).clm_apply h.2),
    (i.inverse_apply_eq.mp (rfl : (B y).inverse (w y) = _)).symm⟩

def vert (A : MultiJet.Motion M) (y : M) : A.V →L[ℝ] E M.dim :=
  mfderiv 𝓘(ℝ,A.V) M.model (fun p => A.move (p,y)) (0:A.V)

theorem vert_smooth (A : MultiJet.Motion M) (f : P → M)
    (hf : ContMDiff P.model M.model ∞ f) (x : P) (a : M) (ha : f x ∈ (triv a).baseSet) :
    ContMDiffAt P.model 𝓘(ℝ,A.V →L[ℝ] E M.dim) ∞
      (fun y => (coord a (f y)).comp (vert A (f y))) x := by
  let F := fun y v => A.move (v,f y)
  let z := fun _ : P => (0:A.V)
  have c : ContMDiffAt (P.model.prod 𝓘(ℝ,A.V)) M.model ∞ (Function.uncurry F) (x,z x) :=
    (A.smooth (f x)).self_of_nhds.comp (f:=fun p : P × A.V => (p.2,f p.1)) _
      (contMDiffAt_snd.prodMk ((hf x).comp _ contMDiffAt_fst))
  have cz : ContMDiffAt P.model 𝓘(ℝ,A.V) ∞ z x := contMDiffAt_const
  have d := c.mfderiv F z cz (by simp)
  have e : ContMDiffAt P.model 𝓘(ℝ,A.V →L[ℝ] E M.dim) ∞
      (fun y => (coord (f x) (f y)).comp (vert A (f y))) x := by
    apply d.congr_of_eventuallyEq
    filter_upwards with y
    change (coord (f x) (f y)).comp (vert A (f y)) =
      (coord (A.move (0,f x)) (A.move (0,f y))).comp ((vert A (f y)).comp
        ((trivializationAt A.V (TangentSpace 𝓘(ℝ,A.V)) 0).symmL ℝ 0))
    rw [A.zero,A.zero,TangentBundle.symmL_model_space]
    rfl
  have h : f x ∈ (triv (f x)).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply (((hf x).coordChangeL h ha).clm_comp e).congr_of_eventuallyEq
  filter_upwards [(hf x).continuousAt ((triv (f x)).open_baseSet.mem_nhds h),
    (hf x).continuousAt ((triv a).open_baseSet.mem_nhds ha)] with y hy hy'
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply]
  refine Eq.trans ?_ ((triv (f x)).coordChangeL_apply (R:=ℝ) (triv a) (b:=f y) ⟨hy,hy'⟩ (coord (f x) (f y) (vert A (f y) v))).symm
  unfold coord
  rw [← Bundle.Trivialization.symmL_apply (R:=ℝ) _ hy]
  refine ((triv a).continuousLinearMapAt_apply_of_mem (R:=ℝ) hy' (vert A (f y) v)).trans ?_
  exact congrArg (fun u : TangentSpace M.model (f y) => ((triv a) ⟨f y,u⟩).2)
    ((triv (f x)).symmL_continuousLinearMapAt (R:=ℝ) hy (vert A (f y) v)).symm

theorem smoothParameters [CompactSpace P] (A : MultiJet.Motion M) (f : P → M)
    (hf : ContMDiff P.model M.model ∞ f) (W : P → E M.dim)
    (hw : ContMDiff P.model (M.model.prod 𝓘(ℝ,E M.dim)) ∞
      (fun y => (⟨f y,W y⟩ : TangentBundle M.model M)))
    (ho : ∀ x, Function.Surjective (vert A (f x))) :
    ∃ g : P → A.V, ContMDiff P.model 𝓘(ℝ,A.V) ∞ g ∧ ∀ x, vert A (f x) (g x) = W x := by
  let t := fun x => {v : A.V | vert A (f x) v = W x}
  have ht (x : P) : Convex ℝ (t x) := by
    intro a ha b hb r s _ _ e
    change vert A (f x) a = W x at ha
    change vert A (f x) b = W x at hb
    change vert A (f x) _ = _
    rw [map_add,map_smul,map_smul,ha,hb,← add_smul,e,one_smul]
  suffices ∃ g : C^∞⟮P.model, P; 𝓘(ℝ,A.V), A.V⟯, ∀ x, g x ∈ t x by
    obtain ⟨g,hg⟩ := this
    exact ⟨g,g.contMDiff,hg⟩
  apply exists_contMDiffMap_forall_mem_convex_of_local P.model ht
  intro x
  let e := triv (f x)
  let D := fun y => (coord (f x) (f y)).comp (vert A (f y))
  let w := fun y => (e (⟨f y,W y⟩ : TangentBundle M.model M)).2
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hh : ∀ᶠ y in 𝓝 x, f y ∈ e.baseSet := (hf x).continuousAt (e.open_baseSet.mem_nhds hx)
  have hd : Function.Surjective (D x) :=
    (Function.RightInverse.surjective (fun v => e.continuousLinearMapAt_symmL (R:=ℝ) hx v)).comp
      (ho x)
  obtain ⟨g,hg⟩ := solveLocal D w x hd (hh.mono fun y hy =>
    ⟨vert_smooth A f hf y (f x) hy, ((e.contMDiffAt_iff (e.mem_source.mpr hy)).mp (hw y)).2⟩)
  refine ⟨_,hh.and hg,g,fun y hy => hy.2.1.contMDiffWithinAt,?_⟩
  intro y hy
  apply Function.LeftInverse.injective (fun v => e.symmL_continuousLinearMapAt (R:=ℝ) hy.1 v)
  exact hy.2.2.trans (e.continuousLinearMapAt_apply_of_mem (R:=ℝ) hy.1 (W y)).symm

theorem shortTime (q : ℝ → Prop) (h : ∀ᶠ t in 𝓝 0, q t) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ t, q (r t)) ∧ r =ᶠ[𝓝 0] id := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  let w : ContDiffBump (0 : ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun t => w t * t,w.contDiff.mul contDiff_id,?_,?_⟩
  · intro t
    apply sub
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg w.nonneg]
    by_cases ht : |t| < r
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) w.le_one) ht
    · rw [w.zero_of_le_dist (show w.rOut ≤ dist t 0 by simpa [w,Real.dist_eq] using le_of_not_gt ht),
        zero_mul]
      exact hr
  · filter_upwards [w.eventuallyEq_one] with a ha
    rw [show w a = 1 from ha,one_mul]
    rfl

theorem realize [CompactSpace P] (A : MultiJet.Motion M) (f : P → M)
    (hf : ContMDiff P.model M.model ∞ f) (g : P → A.V)
    (hg : ContMDiff P.model 𝓘(ℝ,A.V) ∞ g) :
    ∃ F : ℝ × P → M, ContMDiff (𝓘(ℝ,ℝ).prod P.model) M.model ∞ F ∧
      (∀ x, F (0,x) = f x) ∧ ∀ x,
      mfderiv 𝓘(ℝ,ℝ) M.model (fun t => F (t,x)) 0 (1:ℝ) = vert A (f x) (g x) := by
  let input := fun z : ℝ × P => (z.1 • g z.2,f z.2)
  have ci : ContMDiff (𝓘(ℝ,ℝ).prod P.model) (𝓘(ℝ,A.V).prod M.model) ∞ input :=
    (contMDiff_fst.smul (hg.comp contMDiff_snd)).prodMk (hf.comp contMDiff_snd)
  let q := fun t => ∀ x ∈ (univ : Set P),
    ContMDiffAt (𝓘(ℝ,A.V).prod M.model) M.model ∞ A.move (input (t,x))
  have near : ∀ᶠ t in 𝓝 (0:ℝ), q t := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    apply (ci.continuous.tendsto (0,x)).eventually
    simpa only [input,zero_smul] using A.smooth (f x)
  obtain ⟨r,cr,hq,er⟩ := shortTime q near
  have r0 : r 0 = 0 := er.eq_of_nhds
  refine ⟨fun z => A.move (input (r z.1,z.2)),?_,?_,?_⟩
  · intro z
    exact (hq z.1 z.2 trivial).comp (f:=fun w : ℝ × P => input (r w.1,w.2)) z
      ((ci.comp (((contMDiff_iff_contDiff.mpr cr).comp contMDiff_fst).prodMk contMDiff_snd)) z)
  · intro x
    simp [input,r0,A.zero]
  · intro x
    let L := ContinuousLinearMap.toSpanSingleton ℝ (g x)
    let l := fun t => r t • g x
    have h0 : l 0 = 0 := by simp [l,r0]
    have dl : HasFDerivAt l L 0 := L.hasFDerivAt.congr_of_eventuallyEq
      (er.mono fun t ht => by change r t • g x = t • g x; rw [show r t = t from ht])
    let m := fun v => A.move (v,f x)
    have dm : ContMDiffAt 𝓘(ℝ,A.V) M.model ∞ m (l 0) := by
      rw [h0]
      exact (A.smooth (f x)).self_of_nhds.comp (f:=fun v : A.V => (v,f x)) (0:A.V) (contMDiffAt_id.prodMk contMDiffAt_const)
    have eq := mfderiv_comp (0:ℝ) (g:=m) (f:=l) (dm.mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.mpr dl.differentiableAt)
    rw [mfderiv_eq_fderiv,dl.fderiv] at eq
    refine (DFunLike.congr_fun eq (1:ℝ)).trans ?_
    change (mfderiv 𝓘(ℝ,A.V) M.model m (l 0) (L 1) : E M.dim) = _
    rw [h0,show L 1 = g x from one_smul ℝ _]
    rfl

theorem pushOff : IntersectionSpec.pushOff := by
  apply pushOffOfMotion
  intro M P _ b f V j hp int hf fr
  let : CompactSpace P := hp.1
  have interior : range (baseMap f) ⊆ M.model.interior M := by
    rintro _ ⟨x,rfl⟩
    exact int (mem_range_self x)
  obtain ⟨A,ha⟩ := MultiJet.Motion.of_compact (isCompact_range hf.1.continuous) interior
  have ho (x : P) : Function.Surjective (vert A (baseMap f x)) :=
    MultiJet.Motion.vertical (A.regular_near (interior (mem_range_self x))
      (ha _ (mem_range_self x))).self_of_nhds
  obtain ⟨g,hg,eg⟩ := smoothParameters A (baseMap f) hf.1 (V j) (fr.1 j) ho
  obtain ⟨F,c,h0,d⟩ := realize A (baseMap f) hf.1 g hg
  obtain ⟨H,e,lift,proj⟩ := liftFamily f F c.continuous h0
  subst F
  exact ⟨H,e,lift,c,fun x => (d x).trans (eg x)⟩

end Construction

/-- Assembly of the comparison from compact duality, reciprocity and
local evaluation upstairs. -/
theorem comparisonOfDuality
    (dual : IntersectionDualitySpec.dualExists)
    (swap : ∀ (M : Space) [ConnectedSpace M] (b : M) (o : GEO12.Orientation M)
      (p q : ℕ) (h : p+q=M.dim), ∀ (x : Cn (Total b) p) (y : Cn (Total b) q),
      cycle x → cycle y → ∀ φ ψ, Dual o h y φ → Dual o ((Nat.add_comm q p).trans h) x ψ →
      ∀ g : Pi1 M b, φ (moveChain g⁻¹ x) = (-1:ℤ)^(p*q) * ψ (moveChain g y))
    (sheet : IntersectionSheetsSpec.evaluate) :
    IntersectionSpec.comparison := by
  intro M _ b o p q h
  have H := dual M b o p q h
  obtain ⟨L,laws,val⟩ := pairingOfDuality H (dual M b o q p ((Nat.add_comm q p).trans h))
    (swap M b o p q h)
  refine ⟨deck,L,fun _ _ => rfl,laws,countsFromSheets sheet H val,
    fun y hy => ⟨H y hy,?_⟩⟩
  intro φ hφ x hx g
  rw [val x y hx hy φ hφ]
  rfl


section Transport
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}
  {M : Space} {b : M} {o : GEO12.Orientation M} {h : p+q=M.dim}

theorem weight_map (f : X ≃ₜ Y) {x : X} {e : OpenPartialHomeomorph X (E p)}
    {m : ℤ} {c : Cn X p} (hw : Weight c x e m) :
    Weight (imageChain (⟨f,f.continuous⟩ : C(X,Y)) c) (f x) (f.symm.transOpenPartialHomeomorph e) m := by
  obtain ⟨hx,d,u,hu,hd,he⟩ := hw
  let l := f.symm.transOpenPartialHomeomorph e
  have hl : f x ∈ l.source := by
    change f.symm (f x) ∈ e.source
    rwa [f.symm_apply_apply]
  let a : e.source := ⟨x,hx⟩
  let a' : l.source := ⟨f x,hl⟩
  let k : localPair X x ⟶ localPair Y (f x) :=
    ⟨TopCat.ofHom (⟨f,f.continuous⟩ : C(X,Y)),fun _ h heq => h (f.injective heq)⟩
  let r : e.source → l.source := fun y => ⟨f y.val,by
    change f.symm (f y.val) ∈ e.source
    rw [f.symm_apply_apply]
    exact y.property⟩
  let j : localPair e.source a ⟶ localPair l.source a' :=
    ⟨TopCat.ofHom ⟨r, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩,
      fun _ h heq => h (Subtype.ext (f.injective (congrArg Subtype.val heq)))⟩
  let F := relativeHomologyFunctor ℤ ℤ p
  refine ⟨hl,F.map j d,u,hu,?_,?_⟩
  · have hk := JointTopology.DiskProduct.represents_push ℤ k hd
    dsimp only at hk ⊢
    rw [← ModuleCat.comp_apply,← Functor.map_comp] at hk ⊢
    exact hk
  · dsimp only at he ⊢
    rw [← ModuleCat.comp_apply,← Functor.map_comp]
    refine Eq.trans ?_ he
    apply congrArg (fun r : localPair e.source a ⟶ localPair (E p) 0 => F.map r d)
    apply PairMap.ext
    ext y
    change e (f.symm (f y.val)) - e (f.symm (f x)) = e y.val - e x
    rw [f.symm_apply_apply,f.symm_apply_apply]

def deckHomeo (g : Pi1 M b) : Total b ≃ₜ Total b where
  toFun := deck g
  invFun := deck g⁻¹
  left_inv := by
    intro x
    obtain ⟨one,mul,_⟩ := HCover.action (b:=b)
    change prepend g⁻¹ (prepend g x) = x
    rw [← mul,inv_mul_cancel,one]
  right_inv := by
    intro x
    obtain ⟨one,mul,_⟩ := HCover.action (b:=b)
    change prepend g (prepend g⁻¹ x) = x
    rw [← mul,mul_inv_cancel,one]
  continuous_toFun := (deck g).continuous
  continuous_invFun := (deck g⁻¹).continuous

theorem localFund_move (g : Pi1 M b) {c : Cn (Total b) M.dim} {x : Total b}
    (hc : localFund o c x) : localFund o (moveChain g c) (deck g x) := by
  obtain ⟨e,he,hw⟩ := hc
  refine ⟨(deckHomeo g).symm.transOpenPartialHomeomorph e,?_,weight_map (deckHomeo g) hw⟩
  have ht := (deckHomeo g).symm.continuous.tendsto (deckHomeo g x)
  rw [Homeomorph.symm_apply_apply] at ht
  exact ht.eventually he


open IntersectionSheets (capChain)

theorem move_one (x : Cn (Total b) p) : moveChain 1 x = x := by
  have e : TopCat.ofHom (deck (1 : Pi1 M b)) = 𝟙 (TopCat.of (Total b)) := by
    ext t
    exact (HCover.action (b:=b)).1 t
  unfold moveChain
  rw [e,P202.SingularChains.chainMap_id]
  rfl

theorem cap_move (g : Pi1 M b) (φ : Cn (Total b) p →ₗ[ℤ] ℤ) (c : Cn (Total b) M.dim) :
    capChain h (φ.comp (moveChain g⁻¹)) (moveChain g c) = moveChain g (capChain h φ c) := by
  have hn := LocalCoefficients.Singular.aw_natural (TopCat.ofHom (deck g)) h c
  unfold capChain moveChain
  erw [hn]
  suffices ∀ t : TensorProduct ℤ (Cn (Total b) p) (Cn (Total b) q),
      (TensorProduct.lid ℤ (Cn (Total b) q)) (TensorProduct.map (φ.comp (moveChain g⁻¹)) LinearMap.id
        (TensorProduct.map (moveChain g) (moveChain g) t)) =
      moveChain g ((TensorProduct.lid ℤ (Cn (Total b) q)) (TensorProduct.map φ LinearMap.id t)) from
    this (LocalSpec.Singular.awPart _ h c)
  intro t
  induction t using TensorProduct.inductionOn with
  | add t t' a b => simp only [map_add,a,b]
  | tmul x y =>
    rw [TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
      TensorProduct.lid_tmul,TensorProduct.lid_tmul,LinearMap.comp_apply]
    change φ (moveChain g⁻¹ (moveChain g x)) • moveChain g y = moveChain g (φ x • y)
    rw [← moveChain_mul,inv_mul_cancel,move_one,map_smul]

theorem move_boundary (g : Pi1 M b) (w : Cn (Total b) (p+1)) :
    boundary ℤ ℤ (TopCat.of (Total b)) p (moveChain g w) =
      moveChain g (boundary ℤ ℤ (TopCat.of (Total b)) p w) :=
  (SheetTransfer.image_boundary (deck g) w).symm

theorem dual_move (g : Pi1 M b) {y : Cn (Total b) q} {φ : Cn (Total b) p →ₗ[ℤ] ℤ}
    (hy : Dual o h y φ) : Dual o h (moveChain g y) (φ.comp (moveChain g⁻¹)) := by
  obtain ⟨K,hK,hi,hc,hs,c,⟨u,hu⟩,hl,w,hw⟩ := hy
  let k : supportedPair (Total b) K ⟶ supportedPair (Total b) (deck g '' K) :=
    ⟨TopCat.ofHom (deck g),fun x hx he => by
      obtain ⟨z,hz,ez⟩ := he
      exact hx (((deckHomeo g).injective ez : z = x) ▸ hz)⟩
  refine ⟨deck g '' K,hK.image (deck g).continuous,?_,?_,?_,moveChain g c,
    ⟨_,JointTopology.DiskProduct.represents_push ℤ k hu⟩,?_,moveChain g w,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact @hi z hz
  · intro w'
    rw [LinearMap.comp_apply,← move_boundary]
    exact hc _
  · intro σ hσ
    rw [LinearMap.comp_apply]
    unfold moveChain
    erw [P202.SingularChains.chainMap_single ℤ ℤ (TopCat.ofHom (deck g⁻¹)) p σ (1:ℤ)]
    apply hs
    rw [P202.SingularChains.simplexEquiv_postcomp]
    rintro _ ⟨t,rfl⟩ ht
    exact hσ (mem_range_self t) ⟨_,ht,(deckHomeo g).apply_symm_apply _⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact localFund_move g (hl z hz)
  · change boundary ℤ ℤ _ q _ = moveChain g y - capChain h _ _
    change boundary ℤ ℤ _ q w = y - capChain h φ c at hw
    rw [move_boundary,hw,map_sub,cap_move]

theorem translatedReciprocity
    (swap : ∀ (x : Cn (Total b) p) (y : Cn (Total b) q), cycle x → cycle y →
      ∀ φ ψ, Dual o h y φ → Dual o ((Nat.add_comm q p).trans h) x ψ →
      φ x = (-1:ℤ)^(p*q) * ψ y)
    (x : Cn (Total b) p) (y : Cn (Total b) q) (hx : cycle x) (hy : cycle y)
    (φ ψ) (hφ : Dual o h y φ) (hψ : Dual o ((Nat.add_comm q p).trans h) x ψ)
    (g : Pi1 M b) : φ (moveChain g⁻¹ x) = (-1:ℤ)^(p*q) * ψ (moveChain g y) := by
  have e := swap _ y (cycle_image (deck g⁻¹) hx) hy φ _ hφ (dual_move g⁻¹ hψ)
  rw [inv_inv] at e
  exact e
end Transport

/-- With the front cap convention a dual of the second cycle evaluates
the inverse translate of the first. Deck transport converts ordinary
reciprocity into the identity needed for the right action. -/
theorem comparison : IntersectionSpec.comparison :=
  comparisonOfDuality IntersectionDuality.dualExists
    (fun M _ b o p q h => translatedReciprocity (IntersectionReciprocity.swap M b o p q h))
    IntersectionSheets.evaluate

section Diagonal
open SheetCharts (innerChart)
variable {M P : Space} {b : M}

/-- The singular prism realizes the change of the cycle along the lifted motion. -/
theorem image_homologous {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : ContinuousMap.Homotopy f g) {n : ℕ} {c : Cn X n} (hc : cycle c) :
    homologous (imageChain f c) (imageChain g c) := by
  let R := P202.PrismHomotopy.chainPrism ℤ ℤ
    (show TopCat.Homotopy (TopCat.ofHom g) (TopCat.ofHom f) from H.symm)
  have eq := R.comm n
  rw [dNext_nat,Homotopy.prevD_chainComplex] at eq
  refine ⟨(R.hom n (n+1)).hom c,?_⟩
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) c
  let S : Cn X (n-1) →ₗ[ℤ] Cn Y n := (R.hom (n-1) n).hom
  let B : Cn Y n := boundary ℤ ℤ (TopCat.of Y) n ((R.hom n (n+1)).hom c)
  let dc : Cn X (n-1) := ((complex ℤ ℤ (TopCat.of X)).d n (n-1)).hom c
  change imageChain f c = S dc + B + imageChain g c at e
  rw [show dc = 0 from hc _,map_zero,zero_add] at e
  exact (sub_eq_iff_eq_add.mpr e).symm

section FundamentalCycle
open P202Specs.LocalOrientation P202.LocalOrientation JointTopology.OrientationSpec
open JointTopology.Orientation (domain chartIso inverseChart)
open IntersectionFundamental (asChart H liftGen centered_lift)
open private representative from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem source_local_value (u : GEO12.Orientation P) (a y : P)
    (ha : y ∈ (innerChart a).source) (hy : y ∈ (innerChart y).source)
    (ht : y ∈ (SheetCharts.triv a).baseSet)
    (hs : SheetCharts.frameSign u a y = SheetCharts.frameSign u a a) :
    chartSign u a • IntersectionFundamental.value (asChart (innerChart a)) ⟨y,ha⟩ =
    chartSign u y • IntersectionFundamental.value (asChart (innerChart y)) ⟨y,hy⟩ := by
  let c := asChart (innerChart a)
  let d := asChart (innerChart y)
  let x : c.source := ⟨y,ha⟩
  let z : d.source := ⟨y,hy⟩
  let T := SheetCharts.changeInv a y ht
  have germ := SheetCharts.shift_germ a y ht ha.1 ha.2
  have htend : Tendsto (fun v => (innerChart a).symm (v + innerChart a y)) (𝓝 0) (𝓝 y) := by
    have t := ((innerChart a).continuousAt_symm ((innerChart a).map_source ha)).tendsto
    rw [(innerChart a).left_inv ha] at t
    have h : Tendsto (fun v : E P.dim => v + innerChart a y) (𝓝 0) (𝓝 (0 + innerChart a y)) :=
      tendsto_id.add tendsto_const_nhds
    rw [zero_add] at h
    exact t.comp h
  have oriented (l : Chart P.dim P) (w : l.source) :
      JointTopology.LinearSignSpec.Oriented ℤ (frame P.dim) 1
        ((H P.dim).map (domain l w).cut.inclusion ((H P.dim).map (chartIso l w).hom (liftGen l w))) := by
    rw [← ModuleCat.comp_apply,← Functor.map_comp]
    change JointTopology.LinearSignSpec.Oriented ℤ _ _ ((H P.dim).map (centered l w) _)
    rw [centered_lift]
    simpa using JointTopology.DLinearSign.oriented ℤ (frame P.dim) 1
  have tr := (JointTopology.DChartSign.transition ℤ P.dim _ _ _ T germ
    (domain c x) (domain d z) P y (inverseChart c x) (inverseChart d z) (by
      filter_upwards [htend ((innerChart y).open_source.mem_nhds hy)] with v hv
      intro p hp q hq
      change (innerChart a).symm (id (α:=E P.dim) p.val + innerChart a y) =
        (innerChart y).symm (id (α:=E P.dim) q.val + innerChart y y)
      rw [hp,hq]
      change _ = (innerChart y).symm (innerChart y ((innerChart a).symm (id (α:=E P.dim) v + innerChart a y)) -
        innerChart y y + innerChart y y)
      rw [sub_add_cancel]
      exact ((innerChart y).left_inv hv).symm)
    (frame P.dim) (frame P.dim) 1 1 _ _ (oriented c x) (oriented d z)).1
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,← Functor.map_comp] at tr
  simp only [inverseChart,Iso.hom_inv_id_assoc,Units.val_one,one_mul] at tr
  let s := JointTopology.LinearSignSpec.sign (((frame P.dim).trans T).trans (frame P.dim).symm)
  have he : chartSign u a = s * chartSign u y := SheetCharts.change_sign u a y ht hs
  have sq : s * s = 1 := by unfold s JointTopology.LinearSignSpec.sign; split <;> norm_num
  change IntersectionFundamental.value c x = s • IntersectionFundamental.value d z at tr
  rw [he,tr,smul_smul,mul_right_comm,sq,one_mul]

/-- A class supported on all of X has no relative boundary, since no
simplex can have image in the empty complement. -/
private theorem cycle_of_univ {X : Type} [TopologicalSpace X] {n : ℕ}
    {c : Cn X n} {v : SupportedGroup ℤ X univ n}
    (hc : JointTopology.DiskSpec.Represents ℤ (supportedPair X univ) c v) : cycle c := by
  intro j
  by_cases h : (ComplexShape.down ℕ).Rel n j
  · change j+1 = n at h
    subst n
    have hs := SheetTransfer.boundary_outside hc
    let w : Cn X j := boundary ℤ ℤ (TopCat.of X) j c
    change P202Specs.SingularSubdivision.support w ⊆ (univ : Set X)ᶜ at hs
    change w = 0
    ext σ
    by_contra hn
    exact hs (mem_iUnion₂.mpr ⟨σ,Finsupp.mem_support_iff.mpr hn,
      Convexity.StdSimplex.single 0,rfl⟩) (mem_univ _)
  · rw [(complex ℤ ℤ (TopCat.of X)).shape _ _ h]
    rfl

/-- The oriented parameter cycle exists with the very same ordered cube
normalization as in the transverse count, also for disconnected sources. -/
theorem fundamentalCycle (hp : ClosedSpace P) (u : GEO12.Orientation P) :
    ∃ c : Cn P P.dim, cycle c ∧ ∀ x, Weight c x (innerChart x) (chartSign u x) := by
  let : CompactSpace P := hp.1
  let d := fun x : P => asChart (innerChart x)
  have hx (x : P) : x ∈ (innerChart x).source :=
    ⟨mem_extChartAt_source _,ModelWithCorners.isInteriorPoint_iff.mp (interior_of_closed hp x)⟩
  let A : Manifold P.dim P := ⟨inferInstance,inferInstance,univ,fun x => ⟨d x,mem_univ _,hx x⟩⟩
  let s : LocalChoice ℤ P.dim P := fun x =>
    chartSign u x • IntersectionFundamental.value (d x) ⟨x,hx x⟩
  have gen (x : P) : IsGenerator ℤ (s x) := by
    let t : ℤˣ := if 0 < u.sign x (Pi.basisFun ℝ (Fin P.dim)) then 1 else -1
    have e : chartSign u x = t.val := by unfold chartSign t; split <;> rfl
    have g := IntersectionFundamental.value_gen A (d x) ⟨x,hx x⟩
    have g' := (generator_smul_unit ℤ t (IntersectionFundamental.value (d x) ⟨x,hx x⟩)).mpr g
    unfold s
    rw [← Int.cast_smul_eq_zsmul ℤ,Int.cast_id,e]
    exact g'
  have orient : IsOrientation ℤ A s := by
    refine ⟨gen,?_⟩
    intro x
    obtain ⟨B,eb,hb,hB⟩ := IntersectionFundamental.smallBall A (d x) (mem_univ _) x
      (hx x) (SheetCharts.frameSign_stable u x)
    have eq (y : P) (hy : y ∈ B.interior) :
        chartSign u x • IntersectionFundamental.value B.chart ⟨y,hy.1⟩ = s y := by
      obtain ⟨ht,hs⟩ := hB y hy
      suffices ∀ (l : Chart P.dim P), l = d x → ∀ hm : y ∈ l.source,
          chartSign u x • IntersectionFundamental.value l ⟨y,hm⟩ = s y from this B.chart eb hy.1
      rintro _ rfl hm
      exact source_local_value u x y hm (hx y) ht hs
    let e := ballPointEquiv ballRestriction ℤ B hb
    let g := e.symm (s x)
    have eg : restrictPoint ℤ (B.interior_subset_closed hb) P.dim g = s x := e.apply_symm_apply _
    refine ⟨B,hb,g,(generator_map_iff ℤ e.symm _).mpr (gen x),fun y hy => ?_⟩
    exact (IntersectionFundamental.ballValues A B _ x hb g (eg.trans (eq x hb).symm) y hy).trans
      (eq y hy)
  obtain ⟨v,hv,_⟩ := P202.CompactOrientation.compactClass ℤ P.dim P A ⟨s,orient⟩ univ isCompact_univ
  obtain ⟨c,hc⟩ := representative v
  refine ⟨c,cycle_of_univ hc,fun x => (IntersectionFundamental.weight_iff _ (hx x) _ c).mpr ?_⟩
  have r := IntersectionFundamental.restrict_rep (mem_univ x) hc
  rw [hv x (mem_univ x)] at r
  exact r

end FundamentalCycle

private theorem in_source_chart (hp : ClosedSpace P) (f : C(P,Total b))
    (hf : GEO12.Smooth P M (baseMap f)) (x : P) :
    ContMDiffAt 𝓘(ℝ,E P.dim) M.model 1 (fun v => down (f ((innerChart x).symm v)))
      (innerChart x x) ∧ derivAt f x (innerChart x) = derivative f x := by
  have hi := interior_of_closed hp x
  have a := (contMDiffWithinAt_extChartAt_symm_range_self (I:=P.model) (n:=1) x).contMDiffAt
    (range_mem_nhds_isInteriorPoint hi)
  have c : ContMDiff P.model M.model 1 (baseMap f) := hf.of_le (by simp)
  exact ⟨(c _).comp _ a,(coordDiff f hf x hi).2⟩

/-- The sign of the ordered tangent frame is the local multiplicity used by
the cap comparison for fundamental cycles on the closed parameter space. -/
theorem orientedHit (hp : ClosedSpace P) (h : P.dim+P.dim=M.dim)
    (o : GEO12.Orientation M) (u : GEO12.Orientation P) {c : Cn P P.dim}
    (wc : ∀ x, Weight c x (innerChart x) (chartSign u x))
    {f g : C(P,Total b)} (hf : GEO12.Smooth P M (baseMap f))
    (hg : GEO12.Smooth P M (baseMap g)) (x y : P)
    (hd : (block h (derivative f x) (derivative g y)).det ≠ 0) :
    Hit h o f g c c x y (orientedSign h o u f g x y) := by
  obtain ⟨cf,df⟩ := in_source_chart hp f hf x
  obtain ⟨cg,dg⟩ := in_source_chart hp g hg y
  refine ⟨_,_,_,_,wc x,wc y,cf,cg,?_⟩
  dsimp only
  rw [df,dg]
  exact ⟨hd,rfl⟩

/-- A finite set of representatives with one order and one deck label
per double point. The calculation below works for every such choice. -/
theorem doublePointOrders (h : P.dim+P.dim=M.dim) (f : C(P,Total b)) (hp : ClosedSpace P)
    (hf : GEO12.Immersion P M (baseMap f))
    (ht : ∀ x y, x ≠ y → baseMap f x = baseMap f y →
      (block h (derivative f x) (derivative f y)).det ≠ 0) :
    ∃ r : Finset (P × P),
      (∀ i ∈ r, i.1 ≠ i.2 ∧ baseMap f i.1 = baseMap f i.2) ∧
      (∀ x y, x ≠ y → baseMap f x = baseMap f y → ((x,y) ∈ r ↔ (y,x) ∉ r)) ∧
      ∃ a : P × P → Pi1 M b, ∀ i ∈ r, prepend (a i) (f i.2) = f i.1 := by
  let : LinearOrder P := linearOrderOfSTO WellOrderingRel
  let s := (finiteDoubles f hp hf h ht).toFinset
  have hs (i) : i ∈ s ↔ i.1 ≠ i.2 ∧ baseMap f i.1 = baseMap f i.2 := Set.Finite.mem_toFinset _
  let r := s.filter (fun i => i.1 < i.2)
  have hr (i) (hi : i ∈ r) := (hs i).mp (Finset.mem_filter.mp hi).1
  refine ⟨r,hr,?_,label (fun _ => f),fun i hi => label_spec _ _ (hr i hi).2⟩
  intro x y ne eq
  have xy : (x,y) ∈ s := (hs _).mpr ⟨ne,eq⟩
  have yx : (y,x) ∈ s := (hs _).mpr ⟨ne.symm,eq.symm⟩
  simp only [r,Finset.mem_filter,xy,yx,true_and,not_lt]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h ne⟩

/-- For any choice of one ordering per double point the actual diagonal
of the homology pairing is the signed symmetrization of those labels. -/
theorem selfIntersection [ConnectedSpace M] (h : P.dim+P.dim=M.dim)
    (o : GEO12.Orientation M) (u : GEO12.Orientation P) (f : C(P,Total b))
    (V : Fin P.dim → P → E M.dim) (j : Fin P.dim) (hp : ClosedSpace P)
    (hi : range f ⊆ interiorLift b) (hf : GEO12.Immersion P M (baseMap f)) (fr : Framing f V)
    (ht : ∀ x y, x ≠ y → baseMap f x = baseMap f y →
      (block h (derivative f x) (derivative f y)).det ≠ 0)
    (hn : ∀ x y z, baseMap f x = baseMap f y → baseMap f x = baseMap f z →
      x = y ∨ x = z ∨ y = z)
    {c : Cn P P.dim} (hc : cycle c) (wc : ∀ x, Weight c x (innerChart x) (chartSign u x))
    {D : Pi1 M b → C(Total b,Total b)}
    {L : Cn (Total b) P.dim → Cn (Total b) P.dim → Lambda (Pi1 M b)}
    (laws : Laws D L) (count : Counts h o L)
    (r : Finset (P × P)) (hr : ∀ i ∈ r, i.1 ≠ i.2 ∧ baseMap f i.1 = baseMap f i.2)
    (ord : ∀ x y, x ≠ y → baseMap f x = baseMap f y → ((x,y) ∈ r ↔ (y,x) ∉ r))
    (a : P × P → Pi1 M b) (ha : ∀ i ∈ r, prepend (a i) (f i.2) = f i.1) :
    let v := ∑ i ∈ r, MonoidAlgebra.single (a i) (orientedSign h o u f f i.1 i.2)
    L (imageChain f c) (imageChain f c) = v + epsilon (Pi1 M b) P.dim * bar v := by
  let : CompactSpace P := hp.1
  obtain ⟨s,hs,H,h0,motion,_,_,near⟩ := pushOff M P b h o u f V j hp hi hf fr ht hn
  obtain ⟨t,it,im,T,mem,trans,symmetrize⟩ := near.exists
  let path : ContinuousMap.Homotopy f (H t) :=
    ⟨⟨fun z => H (z.1.val * t) z.2, motion.comp
      (f:=fun z : unitInterval × P => (z.1.val * t,z.2)) (by fun_prop)⟩,
      by intro x; simp [h0],by intro x; simp⟩
  have hfc := cycle_image f hc
  have e := (laws _ _ hfc hfc).1 _ _ hfc (cycle_image (H t) hc)
    ⟨0,by rw [map_zero,sub_self]; rfl⟩ (image_homologous path hc)
  let d := fun i : P × P => if hi : i ∈ T then
    (HCover.simplyTransitive (H t i.2) (f i.1) (Eq.symm ((mem i).mp hi))).exists.choose else 1
  have hd (i) (hi : i ∈ T) : prepend (d i) (H t i.2) = f i.1 := by
    dsimp only [d]
    rw [dite_eq_left hi]
    exact (HCover.simplyTransitive _ _ (Eq.symm ((mem i).mp hi))).exists.choose_spec
  obtain ⟨S,hS,val⟩ := count P P f (H t) c c hc hc hi it d
    (fun i => orientedSign h o u f (H t) i.1 i.2) (fun i eq =>
      ⟨hd i ((mem i).mpr eq),orientedHit hp h o u wc hf.1 im.1 _ _ (trans i ((mem i).mpr eq))⟩)
  have eq : S = T := Finset.ext fun i => (hS i).trans (mem i).symm
  rw [eq] at val
  exact e.trans (val.trans (symmetrize r (fun i h => (hs i).mpr (hr i h))
    (fun i h => ord _ _ ((hs i).mp h).1 ((hs i).mp h).2) a d ha hd))

end Diagonal
end IndexGeometry.TOP08.Intersections
