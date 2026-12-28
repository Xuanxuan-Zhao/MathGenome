import Mathlib.Algebra.Homology.Single
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHirschLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHirschDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOriginalLayer
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead

noncomputable section
universe u v w
namespace JointTopology.Homotopy.HHirschLayer
open P202.Cellular Spec HUniversalPrimitive.Spec HCG.Spec HPrism.Spec PL Twist HHirschDisk.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem mapsKernel :
    ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {B E : Type u} [TopologicalSpace B] [TopologicalSpace E]
    [CWStructure B] (s : C(E,B)) (n : ℕ),
    let D := ↥(skeletonLT B (n+1))
    let A := {x : D | x.val ∈ skeletonLT B n}
    let p := projection s n
    let X := {x : E // s x ∈ skeletonLT B (n+1)}
    ∀ (ι : Type) [Fintype ι] (r : ℕ) (ω : ι → Form P D (r+2)),
    (∀ i, (Alg P D).d (ω i).val = 0) →
    ∀ (U : Extension (Alg P D) (r+1) ω)
      (L : Extension (Alg P ↥A) (r+1) (fun i => res P (incl A) _ (ω i)))
      (R : CDGA.Hom U.T L.T) (F : CDGA.Hom U.T (Alg P X)),
    (∀ a, R.toAlgHom (U.l.toAlgHom a) = L.l.toAlgHom ((pull P (incl A)).toAlgHom a)) →
    (∀ v, R.toAlgHom (U.j v) = L.j v) →
    (∀ a, F.toAlgHom (U.l.toAlgHom a) = (pull P p).toAlgHom a) →
    (∀ x, FreeOnFiber P p x (F.toAlgHom.comp U.j)) →
    let K := LinearMap.ker R.toAlgHom.toLinearMap
    let W := relative P (p ⁻¹' A)
    ∀ z ∈ K, F.toAlgHom z ∈ W := by
  intro S P B E _ _ _ s n D A p X ι _ r ω _ U L R F hl hj hf _
  exact HHirschDisk.relative_map P p A U L R F hl hj hf

abbrev pr (A : CDGA.{u}) := GradedAlgebra.proj A.grade

def Bounded {I : Type v} (A : I → CDGA.{u}) (x : ∀ i, A i) : Prop :=
  ∃ N : ℕ, ∀ i n, N ≤ n → pr (A i) n (x i) = 0

variable {I : Type v} {A B : I → CDGA.{u}} {x y : ∀ i, A i}

lemma Bounded.sub (hx : Bounded A x) (hy : Bounded A y) :
    Bounded A (fun i => x i - y i) := by
  obtain ⟨N,h⟩ := hx
  obtain ⟨M,k⟩ := hy
  exact ⟨max N M, fun i n hn => by rw [map_sub,h i n (le_of_max_le_left hn),
    k i n (le_of_max_le_right hn),sub_zero]⟩

lemma Bounded.diff (hx : Bounded A x) : Bounded A (fun i => (A i).d (x i)) := by
  obtain ⟨N,h⟩ := hx
  refine ⟨N+1,?_⟩
  rintro i (_|n) hn
  · omega
  · rw [← HHirschDisk.graded_d,h i n (by omega),map_zero]

lemma pr_map {C D : CDGA.{u}} (f : CDGA.Hom C D) (n : ℕ) (z : C) :
    pr D n (f.toAlgHom z) = f.toAlgHom (pr C n z) := by
  induction z using DirectSum.Decomposition.inductionOn C.grade with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | @homogeneous i z =>
    by_cases hi : i = n
    · subst i
      simp [pr,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ z.property,
        DirectSum.decompose_of_mem _ (f.graded z.property)]
    · simp only [pr,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_ne _ z.property hi,
        DirectSum.decompose_of_mem_ne _ (f.graded z.property) hi,map_zero]

lemma Bounded.map (hx : Bounded A x) (f : ∀ i, CDGA.Hom (A i) (B i)) :
    Bounded B (fun i => (f i).toAlgHom (x i)) := by
  obtain ⟨N,h⟩ := hx
  exact ⟨N,fun i n hn => by rw [pr_map,h i n hn,map_zero]⟩

lemma bounded_const (C : CDGA.{u}) (z : C) : Bounded (fun _ : I => C) (fun _ => z) := by
  induction z using DirectSum.Decomposition.inductionOn C.grade with
  | zero => exact ⟨0,fun _ _ _ => map_zero _⟩
  | add _ _ h k =>
    obtain ⟨N,h⟩ := h
    obtain ⟨M,k⟩ := k
    exact ⟨max N M,fun i n hn => by rw [map_add,h i n (le_of_max_le_left hn),
      k i n (le_of_max_le_right hn),add_zero]⟩
  | @homogeneous i z =>
    exact ⟨i+1,fun _ n hn => by
      simp only [pr,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_ne _ z.property
        (show i ≠ n by omega)]⟩

def cut (C : CDGA.{u}) (N : ℕ) (z : C) := ∑ i ∈ Finset.range N, pr C i z

lemma cut_eq (C : CDGA.{u}) (N : ℕ) (z : C) (h : ∀ n, N ≤ n → pr C n z = 0) :
    cut C N z = z := by
  classical
  have hs : (DirectSum.decompose C.grade z).support ⊆ Finset.range N := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra! hn
    exact (DFinsupp.mem_support_iff.mp hi) (Subtype.ext (h i hn))
  exact (Finset.sum_subset hs (f := fun i => pr C i z) (by
    intro i _ hi
    have hz := not_not.mp (mt DFinsupp.mem_support_iff.mpr hi)
    exact congrArg Subtype.val hz)).symm.trans (DirectSum.sum_support_decompose C.grade z)

lemma bounded_cut (N : ℕ) (x : ∀ i, A i) : Bounded A (fun i => cut (A i) N (x i)) := by
  refine ⟨N,fun i n hn => ?_⟩
  unfold cut
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have h : pr (A i) j (x i) ∈ (A i).grade j :=
    (DirectSum.decompose (A i).grade (x i) j).property
  exact DirectSum.decompose_of_mem_ne _ h ((Finset.mem_range.mp hj).trans_le hn).ne

lemma cut_map {C D : CDGA.{u}} (f : CDGA.Hom C D) (N : ℕ) (z : C) :
    cut D N (f.toAlgHom z) = f.toAlgHom (cut C N z) := by
  simp only [cut,map_sum,pr_map]

lemma cut_d (C : CDGA.{u}) (N : ℕ) (z : C) :
    cut C (N+1) (C.d z) = C.d (cut C N z) := by
  unfold cut
  rw [Finset.sum_range_succ',HHirschDisk.zero_proj_d,add_zero,map_sum]
  exact Finset.sum_congr rfl fun i _ => (HHirschDisk.graded_d C i z).symm

abbrev ker {C D : CDGA.{u}} (r : CDGA.Hom C D) :=
  LinearMap.ker r.toAlgHom.toLinearMap

lemma cut_mem {C D : CDGA.{u}} (r : CDGA.Hom C D) (N : ℕ) {z : C}
    (h : z ∈ ker r) : cut C N z ∈ ker r := by
  change r.toAlgHom z = 0 at h
  change r.toAlgHom _ = 0
  rw [← cut_map,h]
  simp [cut]

lemma exactPairOfIso {C D : CDGA.{u}} (f : CDGA.Hom C D)
    {U : Submodule ℚ C} {W : Submodule ℚ D}
    (hm : ∀ z ∈ U, f.toAlgHom z ∈ W)
    (h : IsoH C.d D.d f.toAlgHom.toLinearMap U ⊥ W ⊥) :
    ExactPair C.d D.d f.toAlgHom.toLinearMap U W := by
  intro a ha b hb da db
  obtain ⟨c,hc,hac,t,ht,hbt⟩ := liftPair h f.chain hm (by simp) a ha b hb
    (by simpa) (by rw [db,sub_self]; exact zero_mem _)
  rw [Submodule.mem_bot,sub_eq_zero] at hac hbt
  exact ⟨c,hc,hac,t,ht,by rw [← hbt]; abel⟩

/-- A family of disk cone cycles with a common degree bound admits
primitives with a common degree bound, even for infinitely many disks. -/
theorem diskFamilies {C D : I → CDGA.{u}}
    (r : ∀ i, CDGA.Hom (A i) (C i)) (s : ∀ i, CDGA.Hom (B i) (D i))
    (f : ∀ i, CDGA.Hom (A i) (B i))
    (h : ∀ i, ExactPair (A i).d (B i).d (f i).toAlgHom.toLinearMap (ker (r i)) (ker (s i)))
    (x : ∀ i, A i) (y : ∀ i, B i) (hx : Bounded A x) (hy : Bounded B y)
    (rx : ∀ i, x i ∈ ker (r i)) (sy : ∀ i, y i ∈ ker (s i))
    (dx : ∀ i, (A i).d (x i) = 0) (dy : ∀ i, (f i).toAlgHom (x i) = (B i).d (y i)) :
    ∃ a : ∀ i, A i, Bounded A a ∧ (∀ i, a i ∈ ker (r i)) ∧
      (∀ i, x i = (A i).d (a i)) ∧ ∃ b : ∀ i, B i, Bounded B b ∧
      (∀ i, b i ∈ ker (s i)) ∧ ∀ i, y i = (f i).toAlgHom (a i) + (B i).d (b i) := by
  choose a ha da b hb db using fun i => h i _ (rx i) _ (sy i) (dx i) (dy i)
  obtain ⟨N,hN⟩ := hx
  obtain ⟨M,hM⟩ := hy
  let L := max N M
  refine ⟨_,bounded_cut (L+1) a,fun i => cut_mem _ _ (ha i),?_,
    _,bounded_cut L b,fun i => cut_mem _ _ (hb i),?_⟩
  · intro i
    rw [← cut_d,← da i,cut_eq _ _ _ (fun n hn => hN i n (by unfold L at hn; omega))]
  · intro i
    have eq := cut_eq (B i) (L+1) (y i) (fun n hn => hM i n (by unfold L at hn; omega))
    rw [← eq,db i]
    have add (v w : B i) : cut (B i) (L+1) (v+w) =
        cut (B i) (L+1) v + cut (B i) (L+1) w := by
      simp only [cut,map_add,Finset.sum_add_distrib]
    rw [add,AlgHom.toLinearMap_apply,cut_map,cut_d]

/-- Exactness of the cone for a map to the degreewise product of relative complexes. -/
def FamilyComparison {C D : CDGA.{u}} {T : I → CDGA.{u}}
    (r : CDGA.Hom C D) (s : ∀ i, CDGA.Hom (A i) (T i))
    (g : ∀ i, CDGA.Hom C (A i)) : Prop :=
  ∀ z ∈ ker r, ∀ y : ∀ i, A i, Bounded A y → (∀ i, y i ∈ ker (s i)) →
    C.d z = 0 → (∀ i, (g i).toAlgHom z = (A i).d (y i)) →
    ∃ a ∈ ker r, z = C.d a ∧ ∃ b : ∀ i, A i, Bounded A b ∧
      (∀ i, b i ∈ ker (s i)) ∧ ∀ i, y i = (g i).toAlgHom a + (A i).d (b i)

lemma Bounded.add (hx : Bounded A x) (hy : Bounded A y) :
    Bounded A (fun i => x i + y i) := by
  obtain ⟨N,h⟩ := hx
  obtain ⟨M,k⟩ := hy
  exact ⟨max N M, fun i n hn => by rw [map_add,h i n (le_of_max_le_left hn),
    k i n (le_of_max_le_right hn),add_zero]⟩

lemma ker_d {C D : CDGA.{u}} (r : CDGA.Hom C D) {z : C} (h : z ∈ ker r) :
    C.d z ∈ ker r := by
  change r.toAlgHom z = 0 at h
  change r.toAlgHom _ = 0
  rw [r.chain,h,map_zero]

theorem comparisonSquare {C D C' D' : CDGA.{u}} {T U : I → CDGA.{u}}
    (r : CDGA.Hom C C') (s : CDGA.Hom D D')
    (p : ∀ i, CDGA.Hom (A i) (T i)) (q : ∀ i, CDGA.Hom (B i) (U i))
    (g : ∀ i, CDGA.Hom C (A i)) (h : ∀ i, CDGA.Hom D (B i))
    (F : CDGA.Hom C D) (f : ∀ i, CDGA.Hom (A i) (B i))
    (mg : ∀ i z, z ∈ ker r → (g i).toAlgHom z ∈ ker (p i))
    (mh : ∀ i z, z ∈ ker s → (h i).toAlgHom z ∈ ker (q i))
    (mF : ∀ z ∈ ker r, F.toAlgHom z ∈ ker s)
    (mf : ∀ i z, z ∈ ker (p i) → (f i).toAlgHom z ∈ ker (q i))
    (square : ∀ i z, (h i).toAlgHom (F.toAlgHom z) = (f i).toAlgHom ((g i).toAlgHom z))
    (source : FamilyComparison r p g) (target : FamilyComparison s q h)
    (disk : ∀ i, IsoH (A i).d (B i).d (f i).toAlgHom.toLinearMap
      (ker (p i)) ⊥ (ker (q i)) ⊥) :
    IsoH C.d D.d F.toAlgHom.toLinearMap (ker r) ⊥ (ker s) ⊥ := by
  apply pairIso
  intro z hz w hw dz dw
  change F.toAlgHom z = D.d w at dw
  obtain ⟨a,ba,ha,da,b,bb,hb,db⟩ := diskFamilies p q f
    (fun i => exactPairOfIso _ (mf i) (disk i)) _ _
    ((bounded_const C z).map g) ((bounded_const D w).map h)
    (fun i => mg i z hz) (fun i => mh i w hw)
    (fun i => by rw [← (g i).chain,dz,map_zero])
    (fun i => by rw [← square,dw,(h i).chain])
  obtain ⟨c,hc,dc,t,bt,ht,dt⟩ := source z hz a ba ha dz da
  obtain ⟨e,he,de,_⟩ := target (w - F.toAlgHom c) ((ker s).sub_mem hw (mF _ hc))
    _ (bb.add (bt.map f)) (fun i => (ker _).add_mem (hb i) (mf i _ (ht i)))
    (by rw [map_sub,← F.chain,← dc,dw,sub_self]) (by
      intro i
      rw [map_sub,square,db,dt,map_add,(f i).chain,map_add]
      abel)
  exact ⟨c,hc,dc,e,he,by rw [← de,AlgHom.toLinearMap_apply]; abel⟩

section Generator
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (E : Ext.{0,u,u} V) (G : I → Ext.{0,u,u} V)
    {n : ℕ} {J : Type} (b : Module.Basis J ℚ (lambdaGrade V n))

lemma project_term (a : E.A) (v : Lambda V) {k l : ℕ}
    (ha : a ∈ E.A.grade k) (hv : v ∈ lambdaGrade V l) (m : ℕ) :
    pr E.T m (E.term a v) = if k+l = m then E.term a v else 0 := by
  have h : E.term a v ∈ E.T.grade (k+l) :=
    SetLike.mul_mem_graded (E.l.graded ha) (E.rgrade l v hv)
  split
  · subst m
    exact DirectSum.decompose_of_mem_same _ h
  · rename_i ne
    exact DirectSum.decompose_of_mem_ne _ h ne

lemma proj_stage (m : ℕ) (z : E.T) : pr E.T m z ∈ E.F (m+1) := by
  induction z using E.induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ h k => rw [map_add]; exact add_mem h k
  | pure i a ha j v hv =>
    rw [project_term E a v ha hv]
    split
    · exact E.mem (by omega : j < m+1) trivial hv
    · exact zero_mem _

lemma bounded_stage {z : ∀ i, (G i).T} (hz : Bounded (fun i => (G i).T) z) :
    ∃ N, ∀ i, z i ∈ (G i).F N := by
  obtain ⟨N,h⟩ := hz
  refine ⟨N,fun i => ?_⟩
  rw [← cut_eq _ N _ (h i)]
  exact Submodule.sum_mem _ fun j hj =>
    (G i).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) (proj_stage _ _ _)

lemma coeff_proj (j : J) (m : ℕ) (z : E.T) :
    pr E.A m (E.coeff b j z) = E.coeff b j (pr E.T (m+n) z) := by
  induction z using E.induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | pure i a ha k v hv =>
    rw [project_term E a v ha hv]
    by_cases he : k = n
    · subst k
      rw [E.coeff_term,map_smul]
      by_cases h : i = m
      · subst i
        rw [ite_eq_left rfl,E.coeff_term]
        exact congrArg (_ • ·) (show pr E.A m a = a from DirectSum.decompose_of_mem_same _ ha)
      · rw [ite_eq_right (by omega),map_zero,
          show pr E.A m a = 0 from DirectSum.decompose_of_mem_ne _ ha h,smul_zero]
    · have hc : E.coeff b j (E.term a v) = 0 := by
        rw [E.coeff_term]
        have h : Ext.coord b j v = 0 := by
          change b.coord j _ = 0
          rw [← map_zero (b.coord j)]
          apply congrArg (b.coord j)
          exact Subtype.ext (DirectSum.decompose_of_mem_ne _ hv he)
        rw [h,zero_smul]
      split <;> simp only [hc,map_zero]

lemma bounded_coeff {z : ∀ i, (G i).T} (hz : Bounded (fun i => (G i).T) z) (j : J) :
    Bounded (fun i => (G i).A) (fun i => (G i).coeff b j (z i)) := by
  obtain ⟨N,h⟩ := hz
  exact ⟨N,fun i m hm => by rw [coeff_proj,h i _ (by omega),map_zero]⟩

lemma pr_term (a : E.A) (v : Lambda V) (hv : v ∈ lambdaGrade V n) (m : ℕ) :
    pr E.T (m+n) (E.term a v) = E.term (pr E.A m a) v := by
  induction a using DirectSum.Decomposition.inductionOn E.A.grade with
  | zero => simp [Ext.term]
  | add x y h k =>
    unfold Ext.term at *
    rw [map_add,add_mul,map_add,h,k,map_add,map_add,add_mul]
  | @homogeneous i a =>
    rw [project_term E _ _ a.property hv]
    by_cases hi : i = m
    · subst i
      rw [ite_eq_left rfl,show pr E.A m a.val = a.val from DirectSum.decompose_of_mem_same _ a.property]
    · rw [ite_eq_right (by omega),
        show pr E.A m a.val = 0 from DirectSum.decompose_of_mem_ne _ a.property hi]
      simp [Ext.term]

lemma bounded_assemble [Fintype J] (a : ∀ _j : J, ∀ i, (G i).A)
    (ha : ∀ j, Bounded (fun i => (G i).A) (a j)) :
    Bounded (fun i => (G i).T) (fun i => (G i).assemble b Finset.univ (fun j => a j i)) := by
  classical
  choose N h using ha
  refine ⟨Finset.univ.sup N + n,fun i m hm => ?_⟩
  unfold Ext.assemble
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hn : N j ≤ Finset.univ.sup N := Finset.le_sup hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m by omega)
  rw [Nat.add_comm n k,pr_term _ _ _ (b j).property,h j i k (by omega)]
  simp [Ext.term]

variable (L : Ext.{0,u,u} V)
    {r : CDGA.Hom E.A L.A} {R : CDGA.Hom E.T L.T}

lemma coeff_mem (h : E.Over L r R) {z : E.T} (hz : z ∈ ker R) (j : J) :
    E.coeff b j z ∈ ker r := by
  change R.toAlgHom z = 0 at hz
  change r.toAlgHom _ = 0
  rw [← E.coeff_map L b h,hz,map_zero]

lemma assemble_map (h : E.Over L r R) (S : Finset J) (a : J → E.A) :
    R.toAlgHom (E.assemble b S a) = L.assemble b S (fun j => r.toAlgHom (a j)) := by
  unfold Ext.assemble
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => h _ _)

lemma assemble_mem (h : E.Over L r R) (S : Finset J) (a : J → E.A)
    (ha : ∀ j, a j ∈ ker r) : E.assemble b S a ∈ ker R := by
  change ∀ j, r.toAlgHom (a j) = 0 at ha
  change R.toAlgHom _ = 0
  rw [assemble_map E b L h]
  simp [Ext.assemble,Ext.term,ha]

lemma remainder [Fintype J] (low : E.Lowers ⊤) {z : E.T} (hz : z ∈ E.F (n+1))
    (a : J → E.A) (ha : ∀ j, E.coeff b j z = E.A.d (a j)) :
    z - E.T.d (E.assemble b Finset.univ a) ∈ E.F n := by
  obtain ⟨S,hS⟩ := E.expand b hz
  have ht := hS Finset.univ (Finset.subset_univ S)
  simp only [ha] at ht
  change z - E.assemble b Finset.univ (fun j => E.A.d (a j)) ∈ E.F n at ht
  convert (E.F n).sub_mem ht (E.assembled_d b low Finset.univ a) using 1
  abel

lemma remainderRight [Fintype J] (low : L.Lowers ⊤) (h : E.Over L r R)
    {z : L.T} (hz : z ∈ L.F (n+1)) (a : J → E.A) (t : J → L.A)
    (ht : ∀ j, L.coeff b j z = r.toAlgHom (a j) + L.A.d (t j)) :
    z - R.toAlgHom (E.assemble b Finset.univ a) -
      L.T.d (L.assemble b Finset.univ t) ∈ L.F n := by
  obtain ⟨S,hS⟩ := L.expand b hz
  have hv := hS Finset.univ (Finset.subset_univ S)
  simp only [ht,Ext.term,map_add,add_mul,Finset.sum_add_distrib] at hv
  rw [assemble_map E b L h]
  change z - (L.assemble b Finset.univ (fun j => r.toAlgHom (a j)) +
    L.assemble b Finset.univ (fun j => L.A.d (t j))) ∈ L.F n at hv
  convert (L.F n).sub_mem hv (L.assembled_d b low Finset.univ t) using 1
  abel

variable (M : I → Ext.{0,u,u} V)
  {s : ∀ i, CDGA.Hom (G i).A (M i).A} {S : ∀ i, CDGA.Hom (G i).T (M i).T}
  {g : ∀ i, CDGA.Hom E.A (G i).A} {H : ∀ i, CDGA.Hom E.T (G i).T}

include b in
lemma lowerPair [Fintype J]
    (hr : E.Over L r R) (hs : ∀ i, (G i).Over (M i) (s i) (S i))
    (hg : ∀ i, E.Over (G i) (g i) (H i))
    (low : E.Lowers ⊤) (low' : ∀ i, (G i).Lowers ⊤)
    (base : FamilyComparison r s g)
    (z : E.T) (hz : z ∈ ker R) (fz : z ∈ E.F (n+1))
    (w : ∀ i, (G i).T) (bw : Bounded (fun i => (G i).T) w)
    (hw : ∀ i, w i ∈ ker (S i)) (fw : ∀ i, w i ∈ (G i).F (n+1))
    (dz : E.T.d z = 0) (dw : ∀ i, (H i).toAlgHom z = (G i).T.d (w i)) :
    ∃ a ∈ ker R, z - E.T.d a ∈ E.F n ∧
    ∃ t : ∀ i, (G i).T, Bounded (fun i => (G i).T) t ∧
      (∀ i, t i ∈ ker (S i)) ∧
      ∀ i, w i - (H i).toAlgHom a - (G i).T.d (t i) ∈ (G i).F n := by
  have solve (j : J) := base _ (coeff_mem E b L hr hz j) _ (bounded_coeff G b bw j)
    (fun i => coeff_mem _ b _ (hs i) (hw i) j)
    (by rw [← E.coeff_d b low j fz,dz,map_zero])
    (fun i => by rw [← E.coeff_map _ b (hg i),dw,(G i).coeff_d b (low' i) j (fw i)])
  choose a ha da t bt ht dt using solve
  exact ⟨_,assemble_mem E b L hr Finset.univ a ha,remainder E b low fz a da,
    _,bounded_assemble G b t bt,
    fun i => assemble_mem _ b _ (hs i) _ _ (fun j => ht j i),
    fun i => remainderRight E b _ (low' i) (hg i) (fw i) a _ (fun j => dt j i)⟩

theorem generatorComparison
    (hr : E.Over L r R) (hs : ∀ i, (G i).Over (M i) (s i) (S i))
    (hg : ∀ i, E.Over (G i) (g i) (H i))
    (hm : ∀ i z, z ∈ ker R → (H i).toAlgHom z ∈ ker (S i))
    (low : E.Lowers ⊤) (low' : ∀ i, (G i).Lowers ⊤)
    (finite : ∀ k, FiniteDimensional ℚ (lambdaGrade V k))
    (base : FamilyComparison r s g) : FamilyComparison R S H := by
  classical
  intro z hz w bw hw dz dw
  obtain ⟨N,hN⟩ := (E.filtered low).2.2.2 z |>.mp trivial
  obtain ⟨K,hK⟩ := bounded_stage G bw
  have bound : ∃ m, z ∈ E.F m ∧ ∀ i, w i ∈ (G i).F m :=
    ⟨max N K,E.mono (le_max_left ..) hN,fun i => (G i).mono (le_max_right ..) (hK i)⟩
  clear hN hK N K
  obtain ⟨m,fz,fw⟩ := bound
  induction m generalizing z w with
  | zero =>
    rw [Ext.F,Ext.start,Submodule.mem_bot] at fz
    subst z
    refine ⟨0,zero_mem _,(map_zero _).symm,w,bw,hw,fun i => ?_⟩
    have h := fw i
    rw [Ext.F,Ext.start,Submodule.mem_bot] at h
    rw [h,map_zero,map_zero,zero_add]
  | succ m ih =>
    let _ := finite m
    let c := Module.Basis.ofVectorSpace ℚ ↥(lambdaGrade V m)
    let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℚ ↥(lambdaGrade V m))
    obtain ⟨a,ha,fa,t,bt,ht,ft⟩ :=
      lowerPair E G c L M hr hs hg low low' base z hz fz w bw hw fw dz dw
    have bu := (bw.sub ((bounded_const E.T a).map H)).sub bt.diff
    obtain ⟨a',ha',da',t',bt',ht',dt'⟩ :=
      ih _ ((ker R).sub_mem hz (ker_d R ha)) _ bu
        (fun i => (ker (S i)).sub_mem ((ker (S i)).sub_mem (hw i) (hm i a ha)) (ker_d (S i) (ht i)))
        (by rw [map_sub,dz,E.T.square,sub_zero])
        (fun i => by rw [map_sub,(H i).chain,dw,map_sub,map_sub,(G i).T.square,sub_zero])
        fa ft
    refine ⟨a+a',(ker R).add_mem ha ha',by rw [map_add,← da']; abel,
      _,bt.add bt',fun i => (ker (S i)).add_mem (ht i) (ht' i),?_⟩
    intro i
    rw [map_add,map_add]
    have eq := dt' i
    calc
      _ = (H i).toAlgHom a + (G i).T.d (t i) +
          (w i - (H i).toAlgHom a - (G i).T.d (t i)) := by abel
      _ = _ := by rw [eq]; abel
end Generator

section Extension
variable {ι : Type} {m : ℕ} {C D : CDGA.{u}}
  {ω : ι → ↥(C.grade (m+2))} {τ : ι → ↥(D.grade (m+2))}
  (U : Extension C (m+1) ω) (L : Extension D (m+1) τ)

def asExt : Ext.{0,u,u} (V ι (m+1)) where
  A := C
  T := U.T
  l := U.l
  r := U.j
  rg i v := U.graded _ _ (HFreeAlgebra.gen_mem _ i v)
  equiv := U.e
  pure := U.pure

lemma extensionOver (f : CDGA.Hom C D) (g : CDGA.Hom U.T L.T)
    (hl : ∀ a, g.toAlgHom (U.l.toAlgHom a) = L.l.toAlgHom (f.toAlgHom a))
    (hj : ∀ v, g.toAlgHom (U.j v) = L.j v) :
    (asExt U).Over (asExt L) f g := by
  intro a v
  change g.toAlgHom (U.l.toAlgHom a * U.j v) = _
  rw [map_mul,hl,hj]
  rfl

lemma lowered (hω : ∀ i, C.d (ω i).val = 0) : (asExt U).Lowers ⊤ := by
  classical
  have : IsEmpty {_i : ι // 0 = m+1} := ⟨fun x => Nat.zero_ne_add_one m x.property⟩
  have : Subsingleton (V ι (m+1) 0) := by unfold V; infer_instance
  let w : ∀ j, V ι (m+1) j →ₗ[ℚ] C := fun j =>
    Finsupp.linearCombination ℚ (fun i => (ω i.val).val)
  apply (asExt U).lowers
  refine ⟨w,?_,?_,?_⟩
  · intro j x
    change w j x ∈ C.grade (j+1)
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ h k => rw [map_add]; exact add_mem h k
    | single i q =>
      obtain ⟨i,rfl⟩ := i
      simpa [w] using Submodule.smul_mem _ q (ω i).property
  · intro j x
    change C.d (w j x) = 0
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,h,k,add_zero]
    | single i q => simp [w,hω]
  · intro j x
    change U.T.d (U.j (generator _ j x)) = U.l.toAlgHom (w j x)
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => simp only [map_add,h,k]
    | single i q =>
      obtain ⟨i,rfl⟩ := i
      rw [show Finsupp.single (⟨i,rfl⟩ : {_i : ι // m+1 = m+1}) q =
          q • Finsupp.single ⟨i,rfl⟩ (1 : ℚ) by simp]
      simp only [map_smul]
      rw [show U.T.d (U.j (generator _ _ _)) = _ from U.twist i]
      simp [w]

lemma finiteGrade (ι : Type) [Fintype ι] (m : ℕ) :
    ∀ k, FiniteDimensional ℚ (lambdaGrade (V ι (m+1)) k) := by
  classical
  have : IsEmpty {_i : ι // 0 = m+1} := ⟨fun x => Nat.zero_ne_add_one m x.property⟩
  exact HFreeAlgebra.finitePieces _ (by unfold V; infer_instance)
    (fun i => by unfold V; infer_instance)

end Extension

section Degreewise
variable {C D : CDGA.{u}} {T : I → CDGA.{u}}
    (r : CDGA.Hom C D) (s : ∀ i, CDGA.Hom (A i) (T i)) (g : ∀ i, CDGA.Hom C (A i))

def Solved (z : C) (w : ∀ i, A i) : Prop :=
  ∃ a ∈ ker r, z = C.d a ∧ ∃ b : ∀ i, A i, Bounded A b ∧
    (∀ i, b i ∈ ker (s i)) ∧ ∀ i, w i = (g i).toAlgHom a + (A i).d (b i)

lemma solved_add {z z' : C} {w w' : ∀ i, A i} (h : Solved r s g z w)
    (k : Solved r s g z' w') : Solved r s g (z+z') (fun i => w i + w' i) := by
  obtain ⟨a,ha,da,b,bb,hb,db⟩ := h
  obtain ⟨c,hc,dc,t,bt,ht,dt⟩ := k
  exact ⟨a+c,(ker r).add_mem ha hc,by rw [map_add,← da,← dc],
    _,bb.add bt,fun i => (ker (s i)).add_mem (hb i) (ht i),
    fun i => by dsimp only; rw [map_add,map_add,db,dt]; abel⟩

lemma pr_mem {z : C} (hz : z ∈ ker r) (n : ℕ) : pr C n z ∈ ker r := by
  change r.toAlgHom z = 0 at hz
  change r.toAlgHom _ = 0
  rw [← pr_map,hz,map_zero]

lemma pr_grade (n : ℕ) (z : C) : pr C n z ∈ C.grade n :=
  (DirectSum.decompose C.grade z n).property

lemma bounded_grade (n : ℕ) (w : ∀ i, A i) (h : ∀ i, w i ∈ (A i).grade n) :
    Bounded A w :=
  ⟨n+1,fun i _ hn => DirectSum.decompose_of_mem_ne _ (h i) (Nat.ne_of_lt hn)⟩

/-- Reduction to degreewise relative cochain comparison. The first cone degree
only has a source coordinate. -/
theorem ofDegreewise
    (h0 : ∀ z ∈ ker r, z ∈ C.grade 0 → C.d z = 0 →
      (∀ i, (g i).toAlgHom z = 0) → z = 0)
    (h : ∀ n, ∀ z ∈ ker r, z ∈ C.grade (n+1) → ∀ w : ∀ i, A i,
      (∀ i, w i ∈ ker (s i)) → (∀ i, w i ∈ (A i).grade n) →
      C.d z = 0 → (∀ i, (g i).toAlgHom z = (A i).d (w i)) → Solved r s g z w) :
    FamilyComparison r s g := by
  intro z hz w bw hw dz dw
  have step (n : ℕ) : Solved r s g (pr C (n+1) z) (fun i => pr (A i) n (w i)) :=
    h n _ (pr_mem _ hz _) (pr_grade _ _) _ (fun i => pr_mem _ (hw i) _)
      (fun _ => pr_grade _ _) (by rw [HHirschDisk.graded_d,dz,map_zero])
      (fun i => by rw [← pr_map,dw,HHirschDisk.graded_d])
  have start := h0 _ (pr_mem _ hz 0) (pr_grade _ _)
    (by rw [HHirschDisk.graded_d,dz,map_zero])
    (fun i => by rw [← pr_map,dw,HHirschDisk.zero_proj_d])
  have partialSum (N : ℕ) : Solved r s g (cut C (N+1) z) (fun i => cut (A i) N (w i)) := by
    induction N with
    | zero =>
      refine ⟨0,zero_mem _,by rw [cut,Finset.sum_range_succ,start,map_zero]; simp,_,bounded_cut 0 w,
        fun i => cut_mem _ 0 (hw i),fun i => by simp [cut]⟩
    | succ n ih =>
      simpa only [cut,Finset.sum_range_succ] using solved_add r s g ih (step n)
  obtain ⟨N,hN⟩ := bounded_const (I := Unit) C z
  obtain ⟨M,hM⟩ := bw
  have k := partialSum (max N M)
  have e : (fun i => cut (A i) (max N M) (w i)) = w :=
    funext fun i => cut_eq _ _ _ (fun n hn => hM i n (by omega))
  rw [e,cut_eq _ _ _ (fun n hn => hN () n (by omega))] at k
  exact k
end Degreewise

/-- Assemble the two ordinary relative comparisons and the local twisted
comparisons. All restriction and comparison maps are maps of total algebras. -/
theorem assembleLayer {ι : Type} [Fintype ι] {m : ℕ}
    {C D X Y : CDGA.{u}} {Z W : I → CDGA.{u}}
    {ω : ι → ↥(C.grade (m+2))} {τ : ι → ↥(D.grade (m+2))}
    {α : ∀ i, ι → ↥((A i).grade (m+2))} {β : ∀ i, ι → ↥((B i).grade (m+2))}
    (U : Extension C (m+1) ω) (L : Extension D (m+1) τ)
    (G : ∀ i, Extension (A i) (m+1) (α i)) (M : ∀ i, Extension (B i) (m+1) (β i))
    (r : CDGA.Hom C D) (s : ∀ i, CDGA.Hom (A i) (B i))
    (g : ∀ i, CDGA.Hom C (A i))
    (R : CDGA.Hom U.T L.T) (S : ∀ i, CDGA.Hom (G i).T (M i).T)
    (H : ∀ i, CDGA.Hom U.T (G i).T)
    (p : CDGA.Hom X Y) (q : ∀ i, CDGA.Hom (Z i) (W i)) (h : ∀ i, CDGA.Hom X (Z i))
    (F : CDGA.Hom U.T X) (f : ∀ i, CDGA.Hom (G i).T (Z i))
    (closed : ∀ j, C.d (ω j).val = 0)
    (localClosed : ∀ i j, (A i).d (α i j).val = 0)
    (hr : (asExt U).Over (asExt L) r R)
    (hs : ∀ i, (asExt (G i)).Over (asExt (M i)) (s i) (S i))
    (hg : ∀ i, (asExt U).Over (asExt (G i)) (g i) (H i))
    (mH : ∀ i z, z ∈ ker R → (H i).toAlgHom z ∈ ker (S i))
    (mh : ∀ i z, z ∈ ker p → (h i).toAlgHom z ∈ ker (q i))
    (mF : ∀ z ∈ ker R, F.toAlgHom z ∈ ker p)
    (square : ∀ i z, (h i).toAlgHom (F.toAlgHom z) = (f i).toAlgHom ((H i).toAlgHom z))
    (base : FamilyComparison r s g) (total : FamilyComparison p q h)
    (disk : ∀ i, (∀ z ∈ ker (S i), (f i).toAlgHom z ∈ ker (q i)) ∧
      IsoH (G i).T.d (Z i).d (f i).toAlgHom.toLinearMap (ker (S i)) ⊥ (ker (q i)) ⊥) :
    IsoH U.T.d X.d F.toAlgHom.toLinearMap (ker R) ⊥ (ker p) ⊥ := by
  apply comparisonSquare R p S q H h F f mH mh mF (fun i => (disk i).1) square _ total
    (fun i => (disk i).2)
  exact generatorComparison (asExt U) (fun i => asExt (G i)) (asExt L)
    (fun i => asExt (M i)) hr hs hg mH (lowered U closed)
    (fun i => lowered (G i) (localClosed i)) (finiteGrade ι m) base

open HCG (forgetK)
open HReplacements (continuous_toK continuous_forgetK)
open P202Specs.SpheresDisks P202.Topology.DiskCylinder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Geometry
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B)) (n : ℕ) (a : Cell B n)

abbrev TotalDisk := HCG.K {x : E × ↥(Disk n) // s x.1 = characteristic B n a x.2}
abbrev BaseDisk := TotalDisk (ContinuousMap.id B) n a

def diskPoint (z : ↥(Disk n)) : BaseDisk n a :=
  forgetK.symm ⟨(characteristic B n a z,z),rfl⟩

def diskChart : BaseDisk n a ≃ₜ Cube n where
  toFun x := cube n (forgetK x).val.2
  invFun t := diskPoint n a ((cube n).symm t)
  left_inv x := by
    apply forgetK.injective
    apply Subtype.ext
    change (characteristic B n a ((cube n).symm _),(cube n).symm _) = _
    rw [Homeomorph.symm_apply_apply]
    exact Prod.ext (forgetK x).property.symm rfl
  right_inv t := (cube n).apply_symm_apply t
  continuous_toFun := (cube n).continuous.comp (continuous_subtype_val.comp continuous_forgetK).snd
  continuous_invFun := by
    have : Generated (ULift.{u} (Cube n)) := inferInstance
    have h : Continuous (fun t : ULift.{u} (Cube n) =>
        diskPoint n a ((cube n).symm t.down)) := by
      have c : Continuous (fun t : ULift.{u} (Cube n) => (cube n).symm t.down) := (cube n).symm.continuous.comp continuous_uliftDown
      exact continuous_toK (((characteristic B n a).continuous.comp c).prodMk c |>.subtype_mk _)
    exact h.comp continuous_uliftUp

def diskProjection : C(TotalDisk s n a,BaseDisk n a) where
  toFun x := diskPoint n a (forgetK x).val.2
  continuous_toFun := by
    let c := (continuous_subtype_val.comp (continuous_forgetK (X :=
      {x : E × ↥(Disk n) // s x.1 = characteristic B n a x.2}))).snd
    exact continuous_toK (((characteristic B n a).continuous.comp c).prodMk c |>.subtype_mk _)

lemma boundary_base :
    (diskChart n a) ⁻¹' HTransport.Spec.bd n =
      (HOriginalLayer.pull (ContinuousMap.id B) n a).subspace := by
  ext x
  exact cube_boundary n (forgetK x).val.2

lemma boundary_total :
    diskProjection s n a ⁻¹' ((diskChart n a) ⁻¹' HTransport.Spec.bd n) =
      (HOriginalLayer.pull s n a).subspace := by
  ext x
  exact cube_boundary n (forgetK x).val.2


def firstPoint : C(TotalDisk s n a,E) :=
  ⟨fun x => (forgetK x).val.1,(continuous_subtype_val.comp continuous_forgetK).fst⟩

lemma disk_eta (x : BaseDisk n a) : diskPoint n a (forgetK x).val.2 = x := by
  apply forgetK.injective
  exact Subtype.ext (Prod.ext (forgetK x).property.symm rfl)

lemma diskFibration [Generated E] [Generated B]
    (hs : C1_5.Spec.IsHurewiczFibration.{u,u,u} s) :
    C1_5.Spec.IsHurewiczFibration.{u,u,u} (diskProjection s n a) := by
  intro Y _ _ h f h0
  let g := firstPoint (ContinuousMap.id B) n a
  have extensionOver (x : TotalDisk s n a) :
      s (firstPoint s n a x) = g (diskProjection s n a x) := (forgetK x).property
  obtain ⟨L,l0,l⟩ := hs Y (g.comp h) ((firstPoint s n a).comp f)
    (fun y => (extensionOver _).trans (congrArg g (h0 y)))
  let z := fun x => (forgetK (h x)).val.2
  have hz : Continuous z := (continuous_subtype_val.comp (continuous_forgetK.comp h.continuous)).snd
  have he (x : kProd Y ↥unitInterval) : s (L x) = characteristic B n a (z x) := by
    have hl : s (L x) = g (h x) := l (forgetK x).1 (forgetK x).2
    exact hl.trans (forgetK (h x)).property
  let F : C(kProd Y ↥unitInterval,TotalDisk s n a) :=
    ⟨fun x => forgetK.symm ⟨(L x,z x),he x⟩,
      continuous_toK ((L.continuous.prodMk hz).subtype_mk _)⟩
  refine ⟨F,fun y => ?_,fun y t => disk_eta n a _⟩
  apply forgetK.injective
  apply Subtype.ext
  apply Prod.ext
  · exact l0 y
  · exact congrArg (fun x : BaseDisk n a => (forgetK x).val.2) (h0 y).symm


abbrev StageSpace := {x : E // s x ∈ skeletonLT B (n+1)}

lemma stage_mem (x : TotalDisk s n a) : s (firstPoint s n a x) ∈ skeletonLT B (n+1) := by
  change s (forgetK x).val.1 ∈ skeletonLT B (n+1)
  rw [(forgetK x).property]
  exact (diskToSkeleton B CWStructure.boundary_lands n a (forgetK x).val.2).property

def stagePoint : C(TotalDisk s n a,StageSpace s n) :=
  ⟨fun x => ⟨firstPoint s n a x,stage_mem s n a x⟩,
  (firstPoint s n a).continuous.subtype_mk _⟩

abbrev cellMap := stagePoint (ContinuousMap.id B) n a

theorem stageSquare (x : TotalDisk s n a) :
    projection s n (stagePoint s n a x) = cellMap n a (diskProjection s n a x) :=
  Subtype.ext (forgetK x).property

variable (x : BaseDisk n a)

abbrev FiberAt {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Y)) (y : Y) := {t : X // p t = y}

def fiberMap : C(FiberAt (diskProjection s n a) x,
    FiberAt (projection s n) (cellMap n a x)) :=
  ⟨fun z => ⟨stagePoint s n a z.val, (stageSquare s n a z.val).trans
    (congrArg (cellMap n a) z.property)⟩,
    ((stagePoint s n a).continuous.comp continuous_subtype_val).subtype_mk _⟩

def returnPoint (z : FiberAt (projection s n) (cellMap n a x)) :
    FiberAt (diskProjection s n a) x :=
  ⟨forgetK.symm ⟨(z.val.val,(forgetK x).val.2),by
    exact (congrArg Subtype.val z.property).trans (forgetK x).property⟩,disk_eta n a x⟩

def fiberChart [Generated (FiberAt (projection s n) (cellMap n a x))] :
    FiberAt (diskProjection s n a) x ≃ₜ FiberAt (projection s n) (cellMap n a x) where
  toFun := fiberMap s n a x
  invFun := returnPoint s n a x
  left_inv z := by
    apply Subtype.ext
    apply forgetK.injective
    apply Subtype.ext
    exact Prod.ext rfl (congrArg (fun y : BaseDisk n a => (forgetK y).val.2) z.property.symm)
  right_inv _ := rfl
  continuous_toFun := (fiberMap s n a x).continuous
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_toK (((continuous_subtype_val.comp continuous_subtype_val).prodMk
      continuous_const).subtype_mk _)

end Geometry

section Local
open HUniversalPrimitive HHirschDisk
variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {X Y D C : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace D] [TopologicalSpace C]
    {ι : Type} {m : ℕ}

def asMap (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

lemma pullBack (e : X ≃ₜ Y) (a : Alg P X) :
    (pull P (asMap e)).toAlgHom ((pull P (asMap e.symm)).toAlgHom a) = a := by
  rw [pull_comp,show (asMap e.symm).comp (asMap e) = ContinuousMap.id X by
    ext; simp [asMap]]
  exact (C5_11.spaceLaws P).1 _ _

lemma transportFree (p : C(X,D)) (q : C(Y,C)) (x : D) (y : C)
    (j : Lambda (V ι m) →ₐ[ℚ] Alg P X)
    (k : Lambda (V ι m) →ₐ[ℚ] Alg P Y)
    (e : FiberAt q y ≃ₜ FiberAt p x)
    (h : FreeOnFiber P p x j)
    (eq : ∀ v, (pull P (incl {z | q z = y})).toAlgHom (k v) =
      (pull P (asMap e)).toAlgHom ((pull P (incl {z | p z = x})).toAlgHom (j v))) :
    FreeOnFiber P q y k := by
  let b := pull P (asMap e.symm)
  let a := pull P (asMap e)
  let g := (pull P (incl {z | p z = x})).toAlgHom.comp j
  let f := (pull P (incl {z | q z = y})).toAlgHom.comp k
  change ∀ v, f v = a.toAlgHom (g v) at eq
  change (∀ v, (Alg P _).d (g v) = 0) ∧ IsoH _ _ g.toLinearMap _ _ _ _ at h
  change (∀ v, (Alg P _).d (f v) = 0) ∧ IsoH _ _ f.toLinearMap _ _ _ _
  simp only [IsoH,Submodule.mem_bot,Submodule.mem_top,true_implies,true_and,
    LinearMap.zero_apply,sub_zero,sub_eq_zero,AlgHom.toLinearMap_apply] at h ⊢
  refine ⟨fun v => by erw [eq,← a.chain,h.1,map_zero],?_,?_⟩
  · intro v w hv
    apply h.2.1 v (b.toAlgHom w)
    erw [← b.chain,← hv,eq]
    exact (pullBack P e.symm _).symm
  · intro w hw
    obtain ⟨v,t,ht⟩ := h.2.2 (b.toAlgHom w) (by erw [← b.chain,hw,map_zero])
    refine ⟨v,a.toAlgHom t,?_⟩
    erw [eq,← a.chain,← ht,map_sub]
    exact congrArg (· - a.toAlgHom (g v)) (pullBack P e w).symm

variable {ω : ι → Form P D (m+2)}

lemma baseChange (U : Extension (Alg P D) (m+1) ω)
    (hω : ∀ i, (Alg P D).d (ω i).val = 0) (c : C(C,D)) :
    ∃ (G : Extension (Alg P C) (m+1) (fun i => res P c _ (ω i)))
      (H : CDGA.Hom U.T G.T), (asExt U).Over (asExt G) (pull P c) H := by
  have h (i : ι) : (Alg P C).d (res P c _ (ω i)).val = 0 := by
    change (Alg P C).d ((pull P c).toAlgHom _) = 0
    rw [← (pull P c).chain,hω,map_zero]
  obtain ⟨G⟩ := extension_exists (fun i => res P c _ (ω i)) h
  obtain ⟨H,hH,hj⟩ := extension_map U (compose G.l (pull P c))
    (fun i => ⟨_,letter_mem G i⟩) (fun i => G.twist i)
  have eq : H.toAlgHom.comp U.j = G.j := letters_ext hj
  exact ⟨G,H,extensionOver U G (pull P c) H hH (fun v => DFunLike.congr_fun eq v)⟩

lemma kernelBaseChange (A : Set D) (Z : Set C) (c : C(C,D)) (hc : Set.MapsTo c Z A)
    (U : Extension (Alg P D) (m+1) ω)
    (L : Extension (Alg P ↥A) (m+1) (fun i => res P (incl A) _ (ω i)))
    (G : Extension (Alg P C) (m+1) (fun i => res P c _ (ω i)))
    (M : Extension (Alg P ↥Z) (m+1) (fun i => res P (incl Z) _ (res P c _ (ω i))))
    (R : CDGA.Hom U.T L.T) (H : CDGA.Hom U.T G.T) (T : CDGA.Hom G.T M.T)
    (hr : (asExt U).Over (asExt L) (pull P (incl A)) R)
    (hg : (asExt U).Over (asExt G) (pull P c) H)
    (hs : (asExt G).Over (asExt M) (pull P (incl Z)) T) :
    ∀ z ∈ ker R, H.toAlgHom z ∈ ker T := by
  let l : C(↥Z,↥A) := ⟨fun z => ⟨c z.val,hc z.property⟩,
    (c.continuous.comp continuous_subtype_val).subtype_mk _⟩
  apply factors U L R (pull P (incl A)) (Ext.over_left _ _ hr)
    (fun i => Ext.over_right _ _ hr _) (compose T H) (compose M.l (pull P l))
  intro a
  change T.toAlgHom (H.toAlgHom _) = M.l.toAlgHom ((pull P l).toAlgHom _)
  have u : H.toAlgHom (U.l.toAlgHom a) = G.l.toAlgHom ((pull P c).toAlgHom a) := Ext.over_left _ _ hg a
  have v : ∀ b, T.toAlgHom (G.l.toAlgHom b) = M.l.toAlgHom ((pull P (incl Z)).toAlgHom b) := Ext.over_left _ _ hs
  rw [u,v,pull_comp,pull_comp]
  rfl

lemma liftSquare (p : C(X,D)) (q : C(Y,C)) (c : C(C,D)) (t : C(Y,X))
    (comm : ∀ z, p (t z) = c (q z)) (U : Extension (Alg P D) (m+1) ω)
    (G : Extension (Alg P C) (m+1) (fun i => res P c _ (ω i)))
    (H : CDGA.Hom U.T G.T) (hg : (asExt U).Over (asExt G) (pull P c) H)
    (F : CDGA.Hom U.T (Alg P X))
    (hf : ∀ a, F.toAlgHom (U.l.toAlgHom a) = (pull P p).toAlgHom a) :
    ∃ f : CDGA.Hom G.T (Alg P Y),
      (∀ a, f.toAlgHom (G.l.toAlgHom a) = (pull P q).toAlgHom a) ∧
      ∀ z, (pull P t).toAlgHom (F.toAlgHom z) = f.toAlgHom (H.toAlgHom z) := by
  let j := compose (pull P t) F
  have e (a) : j.toAlgHom (U.l.toAlgHom a) =
      (pull P q).toAlgHom ((pull P c).toAlgHom a) := by
    change (pull P t).toAlgHom (F.toAlgHom _) = _
    rw [hf,pull_comp,pull_comp,show p.comp t = c.comp q from ContinuousMap.ext comm]
  obtain ⟨f,fl,fj⟩ := extension_map G (pull P q)
    (fun i => ⟨_,j.graded (letter_mem U i)⟩)
    (fun i => by
      change (Alg P Y).d (j.toAlgHom _) = _
      rw [← j.chain,U.twist,e]
      rfl)
  have hl : ∀ a, H.toAlgHom (U.l.toAlgHom a) = G.l.toAlgHom ((pull P c).toAlgHom a) :=
    Ext.over_left _ _ hg
  have hj : ∀ v, H.toAlgHom (U.j v) = G.j v := Ext.over_right _ _ hg
  have he : j.toAlgHom = f.toAlgHom.comp H.toAlgHom := by
    apply ext_alg U
    · intro a
      rw [AlgHom.comp_apply,hl,fl,e]
    · intro i
      rw [AlgHom.comp_apply,hj,fj]
  exact ⟨f,fl,fun z => DFunLike.congr_fun he z⟩

lemma relativeAlong (c : C(C,D)) (Z : Set C) (A : Set D) (h : Set.MapsTo c Z A) :
    ∀ z ∈ relative P A, (pull P c).toAlgHom z ∈ relative P Z := by
  let v : C(↥Z,↥A) := ⟨fun z => ⟨c z.val,h z.property⟩,
    (c.continuous.comp continuous_subtype_val).subtype_mk _⟩
  intro z hz
  change (pull P (incl A)).toAlgHom z = 0 at hz
  change (pull P (incl Z)).toAlgHom _ = 0
  rw [pull_comp,show c.comp (incl Z) = (incl A).comp v from rfl,← pull_comp,hz,map_zero]

end Local

section Reduction
open HUniversalPrimitive P202Specs.SpheresDisks
variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
    (s : C(E,B)) (n : ℕ)

def lowerStage := {x : StageSpace s n | s x.val ∈ skeletonLT B n}
def rim (a : Cell B n) := (HOriginalLayer.pull s n a).subspace

lemma boundaryMap (a : Cell B n) :
    Set.MapsTo (stagePoint s n a) (rim s n a) (lowerStage s n) := by
  intro z hz
  change s (forgetK z).val.1 ∈ skeletonLT B n
  rw [(forgetK z).property]
  have h : (forgetK z).val.2.val ∈ Sphere n := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact hz
  exact CWStructure.boundary_lands n a (Set.mem_univ ⟨_,h⟩)

def ordinary : Prop :=
  FamilyComparison (pull P (incl (lowerStage s n)))
    (fun a => pull P (incl (rim s n a))) (fun a => pull P (stagePoint s n a))

def OrdinaryComparison : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S)
    {B E : Type u} [TopologicalSpace B] [TopologicalSpace E]
    [Generated B] [Generated E] [CWStructure B] (s : C(E,B)),
    C1_5.Spec.IsHurewiczFibration.{u,u,u} s → ∀ n, ordinary P s n

omit [CWStructure B] in
lemma identityFib [Generated B] :
    C1_5.Spec.IsHurewiczFibration.{u,u,u} (ContinuousMap.id B) :=
  fun _ _ _ h _ h0 => ⟨h,fun y => (h0 y).symm,fun _ _ => rfl⟩

open private skeletonPair from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology

lemma generatedStage [Generated E] : Generated (StageSpace s n) := by
  have hc : IsClosed (skeletonLT B (n+1)) := by
    obtain ⟨L,hL⟩ := skeletonPair B (n+1)
    rw [← hL]
    exact P202.Topology.subcomplexClosed L
  exact HLayer.generatedClosed (hc.preimage s.continuous)

lemma generatedFiber [Generated E] (x : ↥(skeletonLT B (n+1))) :
    Generated (FiberAt (projection s n) x) := by
  let _ := generatedStage s n
  exact HLayer.generatedClosed (isClosed_singleton.preimage (projection s n).continuous)

lemma localFree [Generated E] (a : Cell B n)
    {ι : Type} {m : ℕ}
    (j : Lambda (V ι m) →ₐ[ℚ] Alg P (StageSpace s n))
    (k : Lambda (V ι m) →ₐ[ℚ] Alg P (TotalDisk s n a))
    (hj : ∀ x, FreeOnFiber P (projection s n) x j)
    (hk : ∀ v, (pull P (stagePoint s n a)).toAlgHom (j v) = k v)
    (x : BaseDisk n a) : FreeOnFiber P (diskProjection s n a) x k := by
  let _ := generatedFiber s n (cellMap n a x)
  apply transportFree P _ _ _ _ _ _ (fiberChart s n a x) (hj _)
  intro v
  erw [← hk,pull_comp,pull_comp]
  rfl

theorem ofOrdinary (h : OrdinaryComparison.{u}) : Spec.layerComparison.{u} := by
  intro S P B E _ _ _ _ _ s hs n D A p X ι _ m ω hω U L R F hl hj hf hx
  let b := ContinuousMap.id B
  let c := cellMap (B := B) n
  let t := stagePoint s n
  let d := diskProjection s n
  let Z := rim b n
  let α := fun a i => res P (c a) _ (ω i)
  have closed (a : Cell B n) (i : ι) : (Alg P _).d (α a i).val = 0 := by
    change (Alg P _).d ((pull P (c a)).toAlgHom _) = 0
    rw [← (pull P _).chain]
    exact (congrArg (pull P (c a)).toAlgHom (hω i)).trans (map_zero _)
  choose G H hg using fun a => baseChange P U hω (c a)
  choose M T ht using fun a => baseChange P (G a) (closed a) (incl (Z a))
  choose f fl sq using fun a =>
    liftSquare P p (d a) (c a) (t a) (stageSquare s n a) U (G a) (H a) (hg a) F hf
  have hr := extensionOver U L (pull P (incl A)) R hl hj
  have mF := HHirschDisk.relative_map P p A U L R F hl hj hf
  have mh (a : Cell B n) := kernelBaseChange P A (Z a) (c a) (boundaryMap b n a)
    U L (G a) (M a) R (H a) (T a) hr (hg a) (ht a)
  refine ⟨mF,?_⟩
  apply assembleLayer U L G M (pull P (incl A)) (fun a => pull P (incl (Z a)))
    (fun a => pull P (c a)) R T H (pull P (incl (p ⁻¹' A)))
    (fun a => pull P (incl (rim s n a))) (fun a => pull P (t a)) F f
    hω closed hr ht hg mh
    (fun a => relativeAlong P (t a) _ _ (boundaryMap s n a)) mF sq
    (h P b identityFib n) (h P s hs n)
  intro a
  let x := (diskChart n a).symm 0
  have free := localFree P s n a (F.toAlgHom.comp U.j) ((f a).toAlgHom.comp (G a).j)
    hx (fun v => by
      have e : (H a).toAlgHom (U.j v) = (G a).j v := Ext.over_right _ _ (hg a) _
      rw [AlgHom.comp_apply,AlgHom.comp_apply,sq,e]) x
  have eq := HHirschDisk.diskComparison P n (diskChart n a) (d a) (diskFibration s n a hs)
    x ι m (α a) (closed a)
  dsimp only at eq
  rw [boundary_base] at eq
  have localIso := eq (G a) (M a) (T a) (f a)
    (Ext.over_left _ _ (ht a)) (Ext.over_right _ _ (ht a)) (fl a) free
  have e : d a ⁻¹' (Z a) = rim s n a := by
    rw [show Z a = (diskChart n a) ⁻¹' HTransport.Spec.bd n from (boundary_base n a).symm]
    exact boundary_total s n a
  erw [e] at localIso
  exact localIso

end Reduction
end JointTopology.Homotopy.HHirschLayer

namespace JointTopology.Homotopy.HHirschLayer.Singular
open CategoryTheory HomologicalComplex HLayer
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

abbrev RatObj := ModuleCat.of ℤ (ULift.{u} ℚ)
abbrev Point (n : ℤ) := (single (ModuleCat.{u} ℤ) (.down ℤ) n).obj RatObj.{u}
abbrev pointIso (n : ℤ) := singleObjXSelf (.down ℤ) n RatObj.{u}

variable {K : Cplx.{u}} {n : ℤ}

def read (f : K ⟶ Point n) := f.f n ≫ (pointIso n).hom

lemma read_closed (f : K ⟶ Point n) {m : ℤ} :
    K.d m n ≫ read f = 0 := by
  rw [read,← Category.assoc,← f.comm,single_obj_d,Limits.comp_zero,Limits.zero_comp]

lemma realize (a : K.X n ⟶ RatObj) (ha : K.d (n+1) n ≫ a = 0) :
    ∃ f : K ⟶ Point n, read f = a := by
  let g : ∀ i, K.X i ⟶ (Point n).X i := fun i =>
    if h : i = n then h.symm ▸ (a ≫ (pointIso n).inv) else 0
  have gn : g n = a ≫ (pointIso n).inv := by simp [g]
  have cg (i j : ℤ) (h : (ComplexShape.down ℤ).Rel i j) :
      g i ≫ (Point n).d i j = K.d i j ≫ g j := by
    rw [single_obj_d,Limits.comp_zero]
    by_cases hj : j = n
    · subst j
      have h' : n+1 = i := h
      subst i
      rw [gn,← Category.assoc,ha,Limits.zero_comp]
    · simp [g,hj]
  exact ⟨⟨g,cg⟩,by change g n ≫ _ = _; rw [gn,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩

lemma homotopy_iff {f g : K ⟶ Point n} {m : ℤ} (h : m+1 = n) :
    Nonempty (Homotopy f g) ↔ ∃ b : K.X m ⟶ RatObj, read f - read g = K.d n m ≫ b := by
  have r : (ComplexShape.down ℤ).Rel n m := h
  have t : (ComplexShape.down ℤ).Rel (n+1) n := rfl
  constructor
  · rintro ⟨H⟩
    refine ⟨H.hom m n ≫ (pointIso n).hom,?_⟩
    rw [read,read,H.comm n,dNext_eq _ r,prevD_eq _ t,single_obj_d,Limits.comp_zero,
      add_zero,Preadditive.add_comp,add_sub_cancel_right,Category.assoc]
  · rintro ⟨b,hb⟩
    let w : ∀ i j, (ComplexShape.down ℤ).Rel j i → (K.X i ⟶ (Point n).X j) :=
      fun i j _ => if hi : i = m then if hj : j = n then
        hi.symm ▸ hj.symm ▸ (b ≫ (pointIso n).inv) else 0 else 0
    have eq : f - g = Homotopy.nullHomotopicMap' w := by
      apply to_single_hom_ext
      rw [Homotopy.nullHomotopicMap'_f t r,single_obj_d,Limits.comp_zero,add_zero]
      apply (cancel_mono (pointIso n).hom).mp
      change (f.f n - g.f n) ≫ _ = _
      rw [Preadditive.sub_comp]
      simpa [w,read] using hb
    apply Nonempty.intro
    apply Homotopy.equivSubZero.invFun
    rw [eq]
    exact Homotopy.nullHomotopy' w

variable {I : Type u} {L : I → Cplx.{u}} (p : ∀ i, L i ⟶ K)

def Splitting : Prop :=
  ∀ D : Cplx.{u},
    (∀ g : ∀ i, L i ⟶ D, ∃ f : K ⟶ D, ∀ i, Nonempty (Homotopy (p i ≫ f) (g i))) ∧
    ∀ f g : K ⟶ D, (∀ i, Nonempty (Homotopy (p i ≫ f) (p i ≫ g))) → Nonempty (Homotopy f g)

lemma read_comp (f : K ⟶ Point n) (i : I) :
    read (p i ≫ f) = (p i).f n ≫ read f := Category.assoc _ _ _

lemma descend (h : Splitting p) (a : K.X n ⟶ RatObj) (ha : K.d (n+1) n ≫ a = 0)
    {m : ℤ} (hm : m+1 = n)
    (loc : ∀ i, ∃ b : (L i).X m ⟶ RatObj, (p i).f n ≫ a = (L i).d n m ≫ b) :
    ∃ b : K.X m ⟶ RatObj, a = K.d n m ≫ b := by
  obtain ⟨f,rfl⟩ := realize a ha
  have e : read (0 : K ⟶ Point n) = 0 := by simp [read]
  have z := (h (Point n)).2 f 0 (fun i => (homotopy_iff hm).mpr (by
    rw [read_comp p,read_comp p,e,Limits.comp_zero,sub_zero]
    exact loc i))
  simpa only [e,sub_zero] using (homotopy_iff hm).mp z

lemma glue (h : Splitting p) (y : ∀ i, (L i).X n ⟶ RatObj)
    (hy : ∀ i, (L i).d (n+1) n ≫ y i = 0) {m : ℤ} (hm : m+1 = n) :
    ∃ a : K.X n ⟶ RatObj, K.d (n+1) n ≫ a = 0 ∧
      ∀ i, ∃ b : (L i).X m ⟶ RatObj, (p i).f n ≫ a - y i = (L i).d n m ≫ b := by
  choose g hg using fun i => realize (y i) (hy i)
  obtain ⟨f,hf⟩ := (h (Point n)).1 g
  refine ⟨read f,read_closed f,fun i => ?_⟩
  rw [← read_comp p,← hg i]
  exact (homotopy_iff hm).mp (hf i)

open P202Specs.SingularChains P202Specs.RelativeSingularChains
open CategoryTheory.Limits
abbrev coeff (P : Pair.{u}) (q : ℕ) := (relC P).X (q : ℤ) ⟶ RatObj.{u}
abbrev proj (P : Pair.{u}) (q : ℕ) :=
  (ordinaryNonnegativeIso ℤ ℤ P.space q).inv ≫ (projection (ordinaryFunctor ℤ ℤ) P).f (q : ℤ)

variable (P : Pair.{u}) (q : ℕ)

lemma proj_epi : Epi (proj P q) := by
  unfold proj
  infer_instance

lemma proj_d :
    proj P (q+1) ≫ (relC P).d (q+1 : ℕ) q = (complex ℤ ℤ P.space).d (q+1) q ≫ proj P q := by
  unfold proj
  rw [Category.assoc,Hom.comm,← P202.SingularChains.ordinary_boundary]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rfl

lemma proj_map {Q : Pair.{u}} (f : P ⟶ Q) :
    proj P q ≫ (relativeMap (ordinaryFunctor ℤ ℤ) f).f (q : ℤ) =
      (chainMap ℤ ℤ f.map).f q ≫ proj Q q := by
  have h := congrArg (fun v => v.f (q : ℤ)) (projection_map (ordinaryFunctor ℤ ℤ) f)
  change (projection _ P).f _ ≫ _ = ((ordinaryFunctor ℤ ℤ).map f.map).f _ ≫ _ at h
  unfold proj
  rw [Category.assoc,h]
  change _ ≫ (extendMap (chainMap ℤ ℤ f.map) (degreeEmbedding 0)).f _ ≫ _ = _
  rw [extendMap_f _ _ (show (degreeEmbedding 0).f q = (q : ℤ) by
    change (0 : ℤ) + q = q; omega)]
  simp [ordinaryNonnegativeIso]

lemma proj_sub :
    (chainMap ℤ ℤ P.inclusion).f q ≫ proj P q = 0 := by
  apply (cancel_epi (ordinaryNonnegativeIso ℤ ℤ P.sub q).hom).mp
  have h := congrArg (fun v => v.f (q : ℤ)) (sequence (ordinaryFunctor ℤ ℤ) P).zero
  change (inclusion (ordinaryFunctor ℤ ℤ) P).f _ ≫ (projection (ordinaryFunctor ℤ ℤ) P).f _ = 0 at h
  unfold proj
  rw [← Category.assoc,← ordinary_inclusion_degree,Category.assoc,Iso.hom_inv_id_assoc,
    h,comp_zero]

lemma factor (a : (complex ℤ ℤ P.space).X q ⟶ RatObj.{u})
    (ha : (chainMap ℤ ℤ P.inclusion).f q ≫ a = 0) :
    ∃ b : coeff P q, proj P q ≫ b = a := by
  let K := ordinaryFunctor.{0,0,u} ℤ ℤ
  have h : (inclusion K P).f q ≫ (ordinaryNonnegativeIso ℤ ℤ P.space q).hom ≫ a = 0 := by
    rw [← Category.assoc,ordinary_inclusion_degree,Category.assoc,ha,comp_zero]
  refine ⟨(degreeQuotientIso K P q).hom ≫ cokernel.desc _ _ h,?_⟩
  unfold proj
  rw [Category.assoc,← Category.assoc ((projection _ _).f _)]
  have e : (projection K P).f q ≫ (degreeQuotientIso K P q).hom =
      cokernel.π ((inclusion K P).f q) := by
    exact PreservesCokernel.π_iso_hom (eval _ _ _) _
  rw [e,cokernel.π_desc,Iso.inv_hom_id_assoc]

open HUniversalPrimitive HUniversalPrimitive.Spec SimpCochain DeRham PL Layers Compare
open Opposite
open scoped Simplicial

abbrev subset (P : Pair.{u}) := SSet.Subcomplex.range (TopCat.toSSet.map P.inclusion)
abbrev vals (a : coeff P q) : Chains ℤ P.space q →ₗ[ℤ] ℚ :=
  ULift.moduleEquiv.toLinearMap.comp (proj P q ≫ a).hom

lemma vals_injective : Function.Injective (vals P q) := by
  intro a b e
  let _ := proj_epi P q
  apply (cancel_epi (proj P q)).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact ULift.ext (LinearMap.congr_fun e z)

def readRel (a : coeff P q) : SimpCochain.C (subset P) q := by
  refine ⟨fun x => vals P q a (Finsupp.single x 1),?_⟩
  rintro _ ⟨x,rfl⟩
  have e : (chainMap ℤ ℤ P.inclusion).f q (Finsupp.single x 1) =
      Finsupp.single ((TopCat.toSSet.map P.inclusion).app _ x) (1 : ℤ) :=
    Finsupp.mapDomain_single
  dsimp only
  rw [← e]
  change ULift.down ((((chainMap ℤ ℤ P.inclusion).f q ≫ proj P q) ≫ a)
    (Finsupp.single x 1)) = 0
  rw [proj_sub,zero_comp]
  rfl

lemma readRel_injective : Function.Injective (readRel P q) := by
  intro a b e
  apply vals_injective
  apply co_ext (X := P.space) (n := q)
  exact (congrArg Subtype.val e : (readRel P q a).val = (readRel P q b).val)

lemma readRel_surjective : Function.Surjective (readRel P q) := by
  intro y
  let l : Chains ℤ P.space q →ₗ[ℤ] ℚ := Finsupp.linearCombination ℤ y.val
  let a : (complex ℤ ℤ P.space).X q ⟶ RatObj.{u} :=
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp l)
  have ha : (chainMap ℤ ℤ P.inclusion).f q ≫ a = 0 := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x m
    apply ULift.ext
    change l ((chainMap ℤ ℤ P.inclusion).f q (Finsupp.single x m)) = 0
    have e : (chainMap ℤ ℤ P.inclusion).f q (Finsupp.single x m) =
        Finsupp.single ((TopCat.toSSet.map P.inclusion).app _ x) m :=
      Finsupp.mapDomain_single
    rw [e]
    simp [l,y.property _ (show (TopCat.toSSet.map P.inclusion).app _ x ∈
      (subset P).obj (op ⦋q⦌) from ⟨x,rfl⟩)]
  obtain ⟨b,hb⟩ := factor P q a ha
  refine ⟨b,Subtype.ext (funext fun x => ?_)⟩
  change ULift.down ((proj P q ≫ b) (Finsupp.single x 1)) = _
  rw [hb]
  change l (Finsupp.single x 1) = _
  simp [l]

lemma readRel_d (a : coeff P q) :
    readRel P (q+1) ((relC P).d (q+1 : ℕ) q ≫ a) = δc (subset P) q (readRel P q a) := by
  apply Subtype.ext
  funext x
  refine Eq.trans ?_ (SimpCochain.faces (subset P) q (readRel P q a) x).symm
  change ULift.down ((proj P (q+1) ≫ _ ≫ a) (Finsupp.single x 1)) = _
  rw [← Category.assoc,proj_d,Category.assoc]
  change vals P q a (boundary ℤ ℤ P.space q (Finsupp.single x 1)) = _
  rw [Singular.boundary_single,map_sum]
  simp only [map_zsmul]
  rfl

lemma readRel_sub (a b : coeff P q) :
    readRel P q (a-b) = readRel P q a - readRel P q b := rfl

lemma readRel_zero : readRel P q 0 = 0 := rfl

lemma readRel_map {Q : Pair.{u}} (f : P ⟶ Q) (a : coeff Q q) (x : Simplex P.space q) :
    (readRel P q ((relativeMap (ordinaryFunctor ℤ ℤ) f).f q ≫ a)).val x =
      (readRel Q q a).val ((TopCat.toSSet.map f.map).app _ x) := by
  change ULift.down ((proj P q ≫ _ ≫ a) (Finsupp.single x 1)) = _
  rw [← Category.assoc,proj_map,Category.assoc]
  change vals Q q a ((chainMap ℤ ℤ f.map).f q (Finsupp.single x 1)) = _
  have e : (chainMap ℤ ℤ f.map).f q (Finsupp.single x 1) =
      Finsupp.single ((TopCat.toSSet.map f.map).app _ x) (1 : ℤ) :=
    Finsupp.mapDomain_single
  rw [e]
  rfl

end JointTopology.Homotopy.HHirschLayer.Singular

namespace JointTopology.Homotopy.HHirschLayer.Singular
open CategoryTheory HomologicalComplex HLayer HUniversalPrimitive.Spec HHirschDisk.Spec
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open DeRham PL Integration Layers Compare
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {S : SimplexSystem} {P : PolynomialForms.{u} S}
  {J : Integral S} (M : Compare.Data P J) (Q : Pair.{u}) (q : ℕ)


lemma relative_iff (a : Form P Q.space q) :
    a.val ∈ relative P Q.subspace ↔ fp P q (subset Q).ι a = 0 := by
  change (P.pull (TopCat.toSSet.map Q.inclusion)).toAlgHom a.val = 0 ↔ _
  constructor
  · intro h
    apply Subtype.ext
    change (P.pull (subset Q).ι).toAlgHom a.val = 0
    apply (P.obj _).separate
    rintro m ⟨_,x,rfl⟩
    have e := P.eval_pull (TopCat.toSSet.map Q.inclusion) a.val m x
    rw [h,map_zero] at e
    rw [P.eval_pull,map_zero]
    exact e.symm
  · intro h
    have e : (P.pull (subset Q).ι).toAlgHom a.val = 0 := congrArg Subtype.val h
    rw [← SSet.Subcomplex.toRange_ι (TopCat.toSSet.map Q.inclusion),P.composition,e,map_zero]

abbrev Rep (a : Form P Q.space q) (b : coeff Q q) : Prop :=
  values P M.F q a = (readRel Q q b).val

lemma represent (a : Form P Q.space q) (ha : a.val ∈ relative P Q.subspace)
    (da : (Alg P Q.space).d a.val = 0) :
    ∃ b : coeff Q q, Rep M Q q a b ∧ (relC Q).d ((q : ℤ)+1) q ≫ b = 0 := by
  obtain ⟨y,hy,dy⟩ := relativeCochain (subset Q) M a ((relative_iff Q q a).mp ha)
  obtain ⟨b,rfl⟩ := readRel_surjective Q q y
  refine ⟨b,hy,?_⟩
  have h : df P q (TopCat.toSSet.obj Q.space) a = 0 := Subtype.ext da
  rw [h] at dy
  change (relC Q).d (q+1 : ℕ) q ≫ b = 0
  apply readRel_injective Q (q+1)
  rw [readRel_d,readRel_zero]
  exact Subtype.ext (dy.symm.trans (by simp [values]))

abbrev rm {R Q : Pair.{u}} (f : R ⟶ Q) :=
  relativeMap (ordinaryFunctor ℤ ℤ) f

lemma rep_map {R : Pair.{u}} (f : R ⟶ Q) {a : Form P Q.space q}
    {b : coeff Q q} (h : Rep M Q q a b) :
    Rep M R q (res P f.map.hom q a) ((rm f).f q ≫ b) := by
  funext x
  rw [readRel_map]
  refine Eq.trans ?_ (congrFun h _)
  exact congrArg (fun z : NC q (TopCat.toSSet.obj R.space) => z.val.val x)
    (M.nat (TopCat.toSSet.map f.map) q a)

lemma rep_sub {a b : Form P Q.space q} {x y : coeff Q q}
    (h : Rep M Q q a x) (k : Rep M Q q b y) :
    Rep M Q q (a-b) (x-y) := by
  unfold Rep values at *
  rw [map_sub,readRel_sub]
  exact congrArg₂ (· - ·) h k

def IsBoundary (b : coeff Q q) : Prop :=
  ∃ c : (relC Q).X ((q : ℤ)-1) ⟶ RatObj, b = (relC Q).d q ((q : ℤ)-1) ≫ c

lemma isBoundaryZero {b : coeff Q 0} (h : IsBoundary Q 0 b) : b = 0 := by
  obtain ⟨c,rfl⟩ := h
  rw [(P202.RelativeSingularChains.ordinary_negative ℤ ℤ Q ((0 : ℕ) - 1 : ℤ)
    (by decide)).1.eq_of_src c 0,Limits.comp_zero]

lemma realizeClass (hJ : Laws S J) (b : coeff Q q)
    (hb : (relC Q).d ((q : ℤ)+1) q ≫ b = 0) :
    ∃ a : Form P Q.space q, a.val ∈ relative P Q.subspace ∧ (Alg P Q.space).d a.val = 0 ∧
      ∃ y : coeff Q q, Rep M Q q a y ∧ IsBoundary Q q (y-b) := by
  have hc : δc (subset Q) q (readRel Q q b) = 0 := by
    rw [← readRel_d,show (relC Q).d (q+1 : ℕ) q ≫ b = 0 from hb,readRel_zero]
  have h := classIso (subset Q) M hJ
  cases q with
  | zero =>
    obtain ⟨a,ha,da,ea⟩ := h.2.1 _ hc
    exact ⟨a,(relative_iff Q _ a).mpr ha,congrArg Subtype.val da,b,ea,
      0,by rw [sub_self,Limits.comp_zero]⟩
  | succ n =>
    obtain ⟨a,c,ha,da,ea⟩ := h.2.2.2 n _ hc
    obtain ⟨w,rfl⟩ := readRel_surjective Q n c
    let t := (relC Q).d (n+1 : ℕ) n ≫ w
    refine ⟨a,(relative_iff Q _ a).mpr ha,congrArg Subtype.val da,t+b,?_,?_⟩
    · have e := sub_eq_iff_eq_add.mp ea
      rw [← readRel_d] at e
      exact e
    · unfold IsBoundary
      rw [add_sub_cancel_right,show ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) by omega]
      exact ⟨w,rfl⟩

lemma exactClass (hJ : Laws S J) {a : Form P Q.space q}
    (ha : a.val ∈ relative P Q.subspace) (da : (Alg P Q.space).d a.val = 0)
    {b : coeff Q q} (h : Rep M Q q a b) (hb : IsBoundary Q q b) :
    ∃ t : Form P Q.space (q-1), t.val ∈ relative P Q.subspace ∧
      a.val = (Alg P Q.space).d t.val := by
  have k := classIso (subset Q) M hJ
  have hdf : df P q (TopCat.toSSet.obj Q.space) a = 0 := Subtype.ext da
  cases q with
  | zero =>
    rw [isBoundaryZero Q hb] at h
    unfold Rep at h
    rw [readRel_zero] at h
    have e := k.1 a ((relative_iff Q _ _).mp ha) hdf h
    subst a
    exact ⟨0,zero_mem _,(map_zero _).symm⟩
  | succ n =>
    unfold IsBoundary at hb
    rw [show ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) by omega] at hb
    obtain ⟨c,hc⟩ := hb
    have e : values P M.F (n+1) a = (δc (subset Q) n (readRel Q n c)).val := by
      rw [← readRel_d]
      exact h.trans (congrArg (fun z => (readRel Q (n+1) z).val) hc)
    obtain ⟨t,ht,dt⟩ := k.2.2.1 n a ((relative_iff Q _ _).mp ha) hdf _ e
    exact ⟨t,(relative_iff Q _ _).mpr ht,congrArg Subtype.val dt.symm⟩

lemma rep_exact {a : Form P Q.space (q+1)} {b : coeff Q (q+1)} (h : Rep M Q (q+1) a b)
    (t : Form P Q.space q) (ht : t.val ∈ relative P Q.subspace)
    (dt : a.val = (Alg P Q.space).d t.val) : IsBoundary Q (q+1) b := by
  obtain ⟨y,_,dy⟩ := relativeCochain (subset Q) M t ((relative_iff Q _ _).mp ht)
  obtain ⟨c,rfl⟩ := readRel_surjective Q q y
  unfold IsBoundary
  rw [show ((q+1 : ℕ) : ℤ)-1 = (q : ℤ) by omega]
  refine ⟨c,?_⟩
  apply readRel_injective Q (q+1)
  rw [readRel_d]
  have e : a = df P q _ t := Subtype.ext dt
  subst a
  exact Subtype.ext (h.symm.trans dy)

end JointTopology.Homotopy.HHirschLayer.Singular

namespace JointTopology.Homotopy.HHirschLayer.Singular
open CategoryTheory HomologicalComplex HLayer HUniversalPrimitive.Spec HHirschDisk.Spec
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open DeRham PL Integration Layers Compare
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

variable {S : SimplexSystem} {P : PolynomialForms.{u} S}
  {J : Integral S} (M : Compare.Data P J) (hJ : Laws S J)
  {I : Type u} {Q : Pair.{u}} {R : I → Pair.{u}} (f : ∀ i, R i ⟶ Q)
  (h : Splitting (fun i => rm (f i)))

lemma boundary_add {Q : Pair.{u}} {q : ℕ} {x y : coeff Q q}
    (hx : IsBoundary Q q x) (hy : IsBoundary Q q y) : IsBoundary Q q (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by rw [Preadditive.comp_add,← ha,← hb]⟩

lemma boundary_map {Q R : Pair.{u}} {q : ℕ} (f : R ⟶ Q) {x : coeff Q q}
    (hx : IsBoundary Q q x) : IsBoundary R q ((rm f).f q ≫ x) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨(rm f).f _ ≫ a,by rw [ha,← Category.assoc,Hom.comm,Category.assoc]⟩

include M hJ h

lemma inject_zero (a : Form P Q.space 0) (ha : a.val ∈ relative P Q.subspace)
    (da : (Alg P Q.space).d a.val = 0)
    (loc : ∀ i, (pull P (f i).map.hom).toAlgHom a.val = 0) :
    a.val = 0 := by
  obtain ⟨b,hb,db⟩ := represent M Q 0 a ha da
  have e : IsBoundary Q 0 b := by
    apply descend _ h b db (by omega)
    intro i
    refine ⟨0,?_⟩
    rw [Limits.comp_zero]
    have hb' := rep_map M Q 0 (f i) hb
    have ez : res P (f i).map.hom 0 a = 0 := Subtype.ext (loc i)
    unfold Rep at hb'
    rw [ez] at hb'
    apply readRel_injective (R i) 0
    rw [readRel_zero]
    exact Subtype.ext (hb'.symm.trans (by simp [values]))
  obtain ⟨t,_,dt⟩ := exactClass M Q 0 hJ ha da hb e
  calc
    a.val = pr (Alg P Q.space) 0 a.val := (DirectSum.decompose_of_mem_same _ a.property).symm
    _ = 0 := by rw [dt,HHirschDisk.zero_proj_d]

lemma inject_succ (q : ℕ) (a : Form P Q.space (q+1)) (ha : a.val ∈ relative P Q.subspace)
    (da : (Alg P Q.space).d a.val = 0)
    (w : ∀ i, Form P (R i).space q) (hw : ∀ i, (w i).val ∈ relative P (R i).subspace)
    (dw : ∀ i, (pull P (f i).map.hom).toAlgHom a.val = (Alg P (R i).space).d (w i).val) :
    ∃ t : Form P Q.space q, t.val ∈ relative P Q.subspace ∧ a.val = (Alg P Q.space).d t.val := by
  obtain ⟨b,hb,db⟩ := represent M Q (q+1) a ha da
  have e : IsBoundary Q (q+1) b :=
    descend _ h b db (by omega) (fun i =>
      rep_exact M (R i) q (rep_map M Q (q+1) (f i) hb) (w i) (hw i) (dw i))
  exact exactClass M Q (q+1) hJ ha da hb e

lemma surject (q : ℕ) (w : ∀ i, Form P (R i).space q)
    (hw : ∀ i, (w i).val ∈ relative P (R i).subspace)
    (dw : ∀ i, (Alg P (R i).space).d (w i).val = 0) :
    ∃ a : Form P Q.space q, a.val ∈ relative P Q.subspace ∧ (Alg P Q.space).d a.val = 0 ∧
      ∀ i, ∃ t : Form P (R i).space (q-1), t.val ∈ relative P (R i).subspace ∧
        (w i).val - (pull P (f i).map.hom).toAlgHom a.val = (Alg P (R i).space).d t.val := by
  choose b hb db using fun i => represent M (R i) q (w i) (hw i) (dw i)
  obtain ⟨a,da,ea⟩ := glue _ h b db (m := (q : ℤ)-1) (by omega)
  obtain ⟨v,hv,dv,y,hy,ey⟩ := realizeClass M Q q hJ a da
  refine ⟨v,hv,dv,fun i => ?_⟩
  let c := (f i).map.hom
  have hr : (pull P c).toAlgHom v.val ∈ relative P (R i).subspace :=
    relativeAlong P c _ _ (f i).mapsTo _ hv
  apply exactClass M (R i) q hJ _ _ (rep_sub M (R i) q (hb i) (rep_map M Q q (f i) hy))
  · have e : IsBoundary (R i) q ((rm (f i)).f q ≫ a - b i) := ea i
    have k := boundary_add e (boundary_map (f i) ey)
    rw [Preadditive.comp_sub] at k
    obtain ⟨z,hz⟩ := k
    refine ⟨-z,?_⟩
    rw [Preadditive.comp_neg,← hz]
    abel
  · exact (relative P (R i).subspace).sub_mem (hw i) hr
  · change (Alg P (R i).space).d ((w i).val - (pull P c).toAlgHom v.val) = 0
    rw [map_sub,dw,← (pull P c).chain,dv,map_zero,sub_zero]

theorem relativeForms :
    FamilyComparison (pull P (incl Q.subspace))
      (fun i => pull P (incl (R i).subspace)) (fun i => pull P (f i).map.hom) := by
  apply ofDegreewise
  · intro z hz gz dz loc
    exact inject_zero M hJ f h ⟨z,gz⟩ hz dz loc
  intro q z hz gz w hw gw dz dw
  obtain ⟨t,ht,dt⟩ := inject_succ M hJ f h q ⟨z,gz⟩ hz dz
    (fun i => ⟨w i,gw i⟩) hw dw
  change z = (Alg P Q.space).d t.val at dt
  let c := fun i => pull P (f i).map.hom
  let v : ∀ i, Form P (R i).space q :=
    fun i => ⟨w i - (c i).toAlgHom t.val, ((Alg P (R i).space).grade q).sub_mem
      (gw i) ((c i).graded t.property)⟩
  have hv (i) : (v i).val ∈ relative P (R i).subspace :=
    (relative P (R i).subspace).sub_mem (hw i)
      (relativeAlong P (f i).map.hom _ _ (f i).mapsTo _ ht)
  have dv (i) : (Alg P (R i).space).d (v i).val = 0 := by
    change (Alg P (R i).space).d (w i - (c i).toAlgHom t.val) = 0
    rw [map_sub,← (c i).chain,← dt,← dw,sub_self]
  obtain ⟨a,ha,da,e⟩ := surject M hJ f h q v hv dv
  choose b hb db using e
  refine ⟨t.val+a.val,(relative P Q.subspace).add_mem ht ha,
    by rw [map_add,da,add_zero,← dt],fun i => (b i).val,
    bounded_grade _ _ (fun i => (b i).property),hb,fun i => ?_⟩
  have ei := db i
  change w i - (c i).toAlgHom t.val - (c i).toAlgHom a.val =
    (Alg P (R i).space).d (b i).val at ei
  change w i = (c i).toAlgHom _ + (Alg P (R i).space).d (b i).val
  rw [map_add,← ei]
  abel

end JointTopology.Homotopy.HHirschLayer.Singular

namespace JointTopology.Homotopy.HHirschLayer
open JointTopology.Homotopy.HHirschLayer.Singular PL Compare
theorem ordinaryComparison : OrdinaryComparison.{u} := by
  intro S P B E _ _ _ _ _ s hs n
  obtain ⟨f,hf,h⟩ := HOriginalLayer.comparison s hs n
  obtain ⟨J,hJ⟩ := Integration.existence S
  obtain ⟨G,d,ev,del,ch,nat,_⟩ := Compare.deRham P J hJ
  let M : Compare.Data P J := ⟨G,d,ev,del,ch,nat⟩
  have hc := relativeForms M hJ f h
  have he : (fun i => (f i).map.hom) = stagePoint s n := by
    funext i
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext (hf i z)
  have eq (i) : (f i).map.hom = stagePoint s n i := congrFun he i
  simp only [eq] at hc
  exact hc

theorem layerComparison : Spec.layerComparison.{u} := ofOrdinary ordinaryComparison

end JointTopology.Homotopy.HHirschLayer
