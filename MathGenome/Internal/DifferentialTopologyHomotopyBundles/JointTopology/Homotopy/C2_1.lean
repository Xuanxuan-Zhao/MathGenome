import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk

noncomputable section
open P202.Cellular P202.Topology P202.Topology.HomotopyExtension Set
open scoped unitInterval
universe u v
namespace JointTopology.Homotopy.C2_1

theorem componentWarning : Spec.componentWarning.{v} := by
  rintro X _ x y h ⟨H⟩
  exact h ⟨{ toFun := fun t => H (t,())
             continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
             source' := H.apply_zero ()
             target' := H.apply_one () }⟩

private lemma times : ∃ r : ℕ → I, StrictMono r := by
  have next (a : {t : I // t < 1}) : ∃ b : {t : I // t < 1}, a.val < b.val := by
    obtain ⟨b,h,k⟩ := exists_between a.property
    exact ⟨⟨b,k⟩,h⟩
  let s : ℕ → {t : I // t < 1} := Nat.rec ⟨0,zero_lt_one⟩ (fun _ a => (next a).choose)
  exact ⟨fun n => (s n).val,strictMono_nat_of_lt_succ fun n => (next (s n)).choose_spec⟩

private lemma phase (a b : I) (h : a < b) :
    ∃ p : C(I,I), p a = 0 ∧ ∀ t, b ≤ t → p t = 1 := by
  have pos : 0 < (b : ℝ) - a := sub_pos.mpr h
  refine ⟨⟨fun t => projIcc (0:ℝ) 1 zero_le_one (((t:ℝ)-a)/(b-a)),
    (continuous_projIcc).comp (by fun_prop)⟩, ?_, ?_⟩
  · change projIcc (0:ℝ) 1 zero_le_one (((a:ℝ)-a)/(b-a)) = 0
    rw [sub_self,zero_div,projIcc_left]
    rfl
  intro t ht
  exact projIcc_of_right_le zero_le_one ((one_le_div pos).2 (sub_le_sub (show (b:ℝ) ≤ t from ht) le_rfl))

variable {X : Type v} [TopologicalSpace X] {A : Set X}

private lemma extendDisk (n : ℕ) (a b : I) (hab : a < b)
    (f : C(Disk n,X)) (B : C(Sphere n,C(I,X)))
    (h0 : ∀ z, B z 0 = f (boundaryInclusion n z))
    (h1 : ∀ z, B z 1 ∈ A)
    (hs : ∀ z t, a ≤ t → B z t = B z 1)
    (compress : ∀ F : C(Disk n,X), (∀ z, F (boundaryInclusion n z) ∈ A) →
      (∀ x, Joined (f x) (F x)) →
      ∃ g : C(Disk n,X), range g ⊆ A ∧
        ContinuousMap.HomotopicRel F g {z | z.val ∈ Sphere n}) :
    ∃ d : C(Disk n,C(I,X)), (∀ z, d (boundaryInclusion n z) = B z) ∧
      ∀ x, d x 0 = f x ∧ d x 1 ∈ A ∧ ∀ t, b ≤ t → d x t = d x 1 := by
  obtain ⟨H,H0,Hs⟩ := diskHomotopyExtension n f B.uncurry h0
  let F : C(Disk n,X) := ⟨fun x => H (x,a), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have side (z : Sphere n) : F (boundaryInclusion n z) = B z 1 :=
    (Hs z a).trans (hs z a le_rfl)
  have j (x : Disk n) : Joined (f x) (F x) := by
    refine ⟨{ toFun := fun t => H (x,t*a)
              continuous_toFun := by fun_prop
              source' := by simp [H0]
              target' := by simp [F] }⟩
  obtain ⟨g,hg,⟨G⟩⟩ := compress F (fun z => (side z).symm ▸ h1 z) j
  obtain ⟨p,pa,pb⟩ := phase a b hab
  let D : C(Disk n × I,X) :=
    ⟨fun z => if z.2 ≤ a then H z else G (p z.2,z.1),
      H.continuous.if_le (G.continuous.comp ((p.continuous.comp continuous_snd).prodMk continuous_fst))
        continuous_snd continuous_const (by
          rintro ⟨x,t⟩ (rfl : t = a)
          simp only [pa,G.apply_zero]
          rfl)⟩
  have late (x : Disk n) (t : I) (ht : b ≤ t) : D (x,t) = g x := by
    change (if t ≤ a then H (x,t) else G (p t,x)) = _
    rw [ite_eq_right (hab.trans_le ht).not_ge,pb t ht,G.apply_one]
  refine ⟨D.curry,?_,fun x => ⟨?_,?_,?_⟩⟩
  · intro z
    ext t
    change (if t ≤ a then H (boundaryInclusion n z,t) else G (p t,boundaryInclusion n z)) = _
    split
    · exact Hs z t
    · next h =>
        exact (ContinuousMap.HomotopyRel.eq_fst G _ (show boundaryInclusion n z ∈
          {w : Disk n | w.val ∈ Sphere n} from z.property)).trans
            ((side z).trans (hs z t (le_of_not_ge h)).symm)
  · change (if (0:I) ≤ a then H (x,0) else _) = _
    rw [ite_eq_left (show (0:I) ≤ a from a.property.1),H0]
  · change D (x,1) ∈ A
    rw [late x 1 b.property.2]
    exact hg ⟨x,rfl⟩
  · exact fun t ht => (late x t ht).trans (late x 1 b.property.2).symm

private lemma vertex (F : C(Disk 0,X)) (h : ∀ z, ∃ a : A, Joined (F z) a.val) :
    ∃ g : C(Disk 0,X), range g ⊆ A ∧
      ContinuousMap.HomotopicRel F g {z | z.val ∈ Sphere 0} := by
  let o : Disk 0 := ⟨0,by simp⟩
  obtain ⟨a,⟨p⟩⟩ := h o
  refine ⟨ContinuousMap.const _ a.val,?_,⟨{
    toFun := fun z => p z.1
    continuous_toFun := p.continuous.comp continuous_fst
    map_zero_left := fun x => p.source.trans (congrArg F (Subsingleton.elim o x))
    map_one_left := fun _ => p.target
    prop' := ?_ }⟩⟩
  · rintro _ ⟨x,rfl⟩
    exact a.property
  · intro t z hz
    change z.val ∈ Sphere 0 at hz
    rw [Subsingleton.elim z o] at hz
    simp [o,Sphere] at hz

theorem compression : Spec.compression.{u,v} := by
  intro K _ _ L X _ _ A f hf meet vanish
  obtain ⟨r,hr⟩ := times
  let P (k : K) (p : C(I,X)) : Prop :=
    p 0 = f k ∧ p 1 ∈ A ∧ (k ∈ L.carrier → ∀ t, p t = f k) ∧
      ∀ m, k ∈ skeletonLT K m → ∀ t, r m ≤ t → p t = p 1
  suffices ∃ F : C(K,C(I,X)), ∀ k, P k (F k) by
    obtain ⟨F,hF⟩ := this
    let g : C(K,X) := ⟨fun k => F k 1,F.uncurry.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
    refine ⟨g,?_,⟨{
      toFun := fun z => F z.2 z.1
      continuous_toFun := F.uncurry.continuous.comp continuous_swap
      map_zero_left := fun k => (hF k).1
      map_one_left := fun _ => rfl
      prop' := fun t k hk => (hF k).2.2.1 hk t }⟩⟩
    rintro _ ⟨k,rfl⟩
    exact (hF k).2.1
  apply C1_6.constrainedMap P
  intro n c B hB
  let e := characteristic K n c
  by_cases hc : c ∈ L.cells n
  · let D : C(Disk n × I,X) := ⟨fun z => f (e z.1),
      f.continuous.comp (e.continuous.comp continuous_fst)⟩
    refine ⟨D.curry,?_,fun x => ⟨rfl,hf (selected_disk_mem closureOpenCell L c hc x),
      fun _ _ => rfl,fun _ _ _ _ => rfl⟩⟩
    intro z
    ext t
    exact ((hB z).2.2.1 (selected_disk_mem closureOpenCell L c hc (boundaryInclusion n z)) t).symm
  have stop (z : Sphere n) (t : I) (ht : r n ≤ t) : B z t = B z 1 :=
    (hB z).2.2.2 n (CWStructure.boundary_lands n c (mem_univ z)) t ht
  have comp : ∀ F : C(Disk n,X), (∀ z, F (boundaryInclusion n z) ∈ A) →
      (∀ x, Joined (f (e x)) (F x)) →
      ∃ g : C(Disk n,X), range g ⊆ A ∧
        ContinuousMap.HomotopicRel F g {z | z.val ∈ Sphere n} := by
    intro F hside j
    cases n with
    | zero =>
      apply vertex
      intro z
      obtain ⟨a,ha⟩ := meet (e z)
      exact ⟨a,(j z).symm.trans ha⟩
    | succ m =>
      obtain ⟨d,hd⟩ := HMarkedDisk.charts m
      have side : MapsTo F (HMarkedDisk.Spec.rim m) A :=
        fun {z} hz => hside ⟨z.val,hz⟩
      let a : A := ⟨F (d 0),side ((hd 0).mpr (.inl (.inr rfl)))⟩
      obtain ⟨b,hb⟩ := (HMarkedDisk.comparison m d hd X A a).2.1 F ⟨rfl,side⟩
      exact HMarkedDisk.compressTrivial hd b hb
        ((vanish m c hc a ⟨e (d 0),j (d 0)⟩).allEq _ _)
  obtain ⟨D,bd,good⟩ := extendDisk n (r n) (r (n+1)) (hr n.lt_succ_self)
    (f.comp e) B (fun z => (hB z).1) (fun z => (hB z).2.1) stop comp
  refine ⟨D,bd,?_⟩
  intro x
  rcases disk_point_alternative x with ⟨z,rfl⟩|⟨z,rfl⟩
  · rw [bd]
    exact hB z
  · let y := interiorInclusion n z
    refine ⟨(good y).1,(good y).2.1,fun hl => (hc
      (selected_of_openCell_mem L c ⟨z,rfl⟩ hl)).elim,?_⟩
    intro m hm t ht
    have hn : n < m := by
      by_contra! h
      exact disjoint_left.mp (openCellDisjointSkeletonLT n c) ⟨z,rfl⟩
        (HomotopyExtension.skeletonLT_mono h hm)
    exact (good y).2.2 t ((hr.monotone hn).trans ht)

end JointTopology.Homotopy.C2_1
