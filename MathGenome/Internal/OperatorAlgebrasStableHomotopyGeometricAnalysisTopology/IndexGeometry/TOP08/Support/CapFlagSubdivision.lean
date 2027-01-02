import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CapFlagSubdivision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CapFlagFactor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FilteredSimpleMap

noncomputable section
namespace IndexGeometry.TOP08.CapFlagSubdivision
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells Structures FlagComparison JointTopology.Homotopy FlagCap
open scoped Classical MonoidAlgebra
open Set P202Specs.SingularChains SmoothCapTorsion SmoothCapTorsion.FlagBasis
open SmoothCapTorsion.Cell
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] {b : X} {n m : ℕ}
  {V : Type} {K : Structures.Complex V} {h : Triangulation K X} {F : Finset V}

lemma in_region {s : S X n} (hs : simplex h s) (hf : lastFace h s ⊆ F)
    (x : DualCells.D n) : eval s x ∈ region h F :=
  carrier_face _ _ fun _ hv => coords_zero hs (fun u => hv (hf u)) x

lemma tip_subset {s t : S (IdSpace b) n} (hs : simplex h (projS s))
    (ht : simplex h (projS t)) (e : tip s = tip t) :
    lastFace h (projS s) ⊆ lastFace h (projS t) := by
  intro v hv
  by_contra hn
  have he : eval (projS s) (last n) = eval (projS t) (last n) := congrArg (down b) e
  have hz := coords_zero ht hn (last n)
  rw [← he,last,last_coords hs] at hz
  exact (bary_pos hv).ne' hz

lemma project_lift (r : C(X,IdSpace b)) (hr : ∀ x ∈ region h F, down b (r x) = x)
    {s : S X n} (hs : simplex h s) (hf : lastFace h s ⊆ F) :
    projS (post r s) = s := by
  apply (simplexEquiv _ _).injective
  exact ContinuousMap.ext fun x => hr _ (in_region hs hf x)

lemma lift_support (r : C(X,IdSpace b)) (hr : ∀ x ∈ region h F, down b (r x) = x)
    {P : Finset V → Prop} (hp : ∀ G, P G → G ⊆ F ∧ G.card ≤ m)
    {z : ZChain X n} (hz : z ∈ faceChains h P n) :
    Over h m (pushL r n z) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := push_source _ ht
  obtain ⟨hu,hv⟩ := mem_faceChains.mp hz _ hs
  rw [project_lift r hr hu (hp _ hv).1]
  exact ⟨hu,(hp _ hv).2⟩

variable [CWStructure X]

/-- The retraction onto the final face lifts through the specified tip.
Consequently lifting the downstairs relative filling preserves its entire
prescribed boundary modulo lower faces. -/
lemma fill_sheet {z : ZChain (IdSpace b) n} (hz : graded h m n z)
    (hn : n+1 < m+1) {s} (hs : s ∈ z.support)
    (ht : ∀ t ∈ z.support, tip t = tip s) :
    ∃ w : ZChain (IdSpace b) (n+1), Over h (m+1) w ∧ Over h m (z - integralD _ n w) := by
  let F := lastFace h (projS s)
  obtain ⟨hu,hc⟩ := hz.over s hs
  have hf (t) (ht' : t ∈ z.support) : lastFace h (projS t) = F :=
    Finset.Subset.antisymm (tip_subset (hz.over _ ht').1 hu (ht t ht'))
      (tip_subset hu (hz.over _ ht').1 (ht t ht').symm)
  by_cases he : F.card = m+1
  · obtain ⟨w,hw,hw'⟩ := fill_face (lastFace_mem hu) (hn.trans_eq he.symm)
      _ (slice_cycle hz he hf)
    obtain ⟨r,_,hr,hr'⟩ := lift_retract h (lastFace_mem hu) he
      (ContinuousMap.const (Disk m) (tip s)) (fun _ => in_region hu (Finset.Subset.refl _) (last n))
    have fix : r (down b (tip s)) = tip s :=
      hr' ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    have eq : pushL r n (pushL (down b) n z) = z := by
      rw [basis_expansion z,map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro t htz
      rw [map_smul,map_smul,push_single,push_single]
      have et : post r (projS t) = t := by
        apply tip_inj (project_lift r hr (hz.over _ htz).1 (hf _ htz).subset)
        change r (down b (tip t)) = tip t
        rw [ht t htz,fix]
      rw [show post r (post (down b) t) = t from et]
    refine ⟨pushL r _ w,lift_support r hr (fun G hG =>
      ⟨hG,(Finset.card_le_card hG).trans he.le⟩) hw,?_⟩
    have H := lift_support (m := m) r hr (fun G (hG : G ⊂ F) =>
      ⟨hG.1,by have := Finset.card_lt_card hG; omega⟩) hw'
    rw [map_sub,eq,← push_boundary] at H
    exact H
  refine ⟨0,by simp [Over],?_⟩
  rw [map_zero,sub_zero]
  intro t ht'
  refine ⟨(hz.over t ht').1,?_⟩
  rw [hf t ht']
  change F.card ≤ m+1 at hc
  omega

omit [CWStructure X] in
lemma over_sum {ι : Type} (s : Finset ι) (f : ι → ZChain (IdSpace b) n)
    (hf : ∀ i ∈ s, Over h m (f i)) : Over h m (∑ i ∈ s, f i) := by
  intro t ht
  obtain ⟨i,hi,ht'⟩ := Finsupp.mem_support_finsetSum t ht
  exact hf i hi t ht'

lemma fill_graded {z : ZChain (IdSpace b) n} (hz : graded h m n z) (hn : n+1 < m+1) :
    ∃ w : ZChain (IdSpace b) (n+1), Over h (m+1) w ∧ Over h m (z - integralD _ n w) := by
  let y := fun p : IdSpace b => z.filter (fun t => tip t = p)
  have aux (p : IdSpace b) : ∃ w : ZChain (IdSpace b) (n+1),
      Over h (m+1) w ∧ Over h m (y p - integralD _ n w) := by
    by_cases hp : p ∈ z.support.image tip
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
      exact fill_sheet (hz.slice (tip s)) hn (s := s) (Finset.mem_filter.mpr ⟨hs,rfl⟩)
        (fun _ ht => (Finset.mem_filter.mp ht).2)
    have e : y p = 0 := by
      ext t
      apply Finsupp.notMem_support_iff.mp
      intro ht
      exact hp (Finset.mem_image.mpr ⟨t,Finset.mem_filter.mp ht⟩)
    exact ⟨0,by simp [Over],by simp [Over,e]⟩
  choose w hw hd using aux
  have e : (∑ p ∈ z.support.image tip, y p) = z := by
    ext t
    rw [Finsupp.finsetSum_apply]
    simp only [y,Finsupp.filter_apply,Finset.sum_ite_eq,Finset.mem_image]
    split
    · rfl
    · next hn => exact (Finsupp.notMem_support_iff.mp fun ht => hn ⟨t,ht,rfl⟩).symm
  refine ⟨_,over_sum (z.support.image tip) w (fun p _ => hw p),?_⟩
  have H := over_sum (z.support.image tip) (fun p => y p - integralD _ n (w p)) (fun p _ => hd p)
  rw [Finset.sum_sub_distrib,e,← map_sum] at H
  exact H

variable {A : Subcomplex X} {C : Chains (Pi1 X b)}
variable (J : Subdivision.Tri X) (L : FlagBasis J.h b) (P : Model A b C)

def sourceLevel (C : Chains (Pi1 X b)) : FilteredSimpleMap.Levels C := fun i _ => i.toNat+1

def level : FilteredSimpleMap.Levels L.chains
  | .ofNat q, k => (lastFace J.h (L.enum q k).val).card
  | .negSucc _, _ => 0

def sourceWeight : FilteredSimpleMap.Weights C
  | .ofNat q => cellWeight J L P q
  | .negSucc _ => fun _ => (1,1)

def weightAt : FilteredSimpleMap.Weights L.chains
  | .ofNat q => L.weight last q
  | .negSucc _ => fun _ => (1,1)

lemma low_iff {x : L.Vec n} :
    FilteredSimpleMap.Low (level J L n) (m+1) x ↔ Low J L n m x := by
  constructor
  · intro hx k hk
    exact Nat.le_of_not_gt fun h => hk (hx k h)
  · intro hx k hk
    exact by_contra fun h => Nat.not_succ_le_self m (hk.trans (hx k h))

lemma over_low {x : L.Vec n} (hx : Over J.h m (L.realize n x)) :
    FilteredSimpleMap.Low (level J L n) (m+1) x := by
  apply (low_iff J L).mpr
  intro k hk
  obtain ⟨s,hs,he⟩ := L.nonzero_support x hk
  rw [← he]
  exact (hx s hs).2

lemma zero_low {x : L.Vec n} (hx : FilteredSimpleMap.Low (level J L n) (m+1) x) (hm : m < n+1) :
    x = 0 := by
  funext k
  exact hx k (hm.trans_le (rank_le (L.enum n k).property.1))

/-- Below the face dimension use sheetwise exactness. In that dimension
the read coordinates recover a cycle exactly. Higher flags cannot occur. -/
lemma onto_nat (ha : A.carrier = (connectedComponent b)ᶜ)
    (x : L.Vec n) (hz : graded J.h m n (L.realize n x)) :
    ∃ (c : C.V n) (w : L.Vec (n+1 : ℕ)), FilteredSimpleMap.Low (sourceLevel C n) (m+2) c ∧
      FilteredSimpleMap.Low (level J L (n+1 : ℕ)) (m+2) w ∧
      FilteredSimpleMap.Low (level J L n) (m+1) (x - sectionRows J L P n c - L.diff n w) := by
  rcases lt_trichotomy n m with hn|rfl|hn
  · obtain ⟨u,hu,hd⟩ := fill_graded hz (by omega)
    obtain ⟨w,hw⟩ := L.express u fun t ht => (hu t ht).1
    refine ⟨0,w,fun _ _ => rfl,over_low J L (by rw [hw]; exact hu),over_low J L ?_⟩
    rw [map_zero,sub_zero,map_sub,L.comm,hw]
    exact hd
  · have hl : Layer J.h n (L.realize n x) := by cases n <;> exact hz
    let c := P.read n (L.realize n x)
    have he : sectionRows J L P n c = x :=
      L.injective n (restore_layer J L P ha _ hl)
    refine ⟨c,0,?_,fun _ _ => rfl,?_⟩
    · intro k hk
      change n+2 ≤ n+1 at hk
      omega
    rw [he,sub_self,map_zero,sub_zero]
    exact fun _ _ => rfl
  · have he := zero_low J L (over_low J L hz.over) (by omega)
    refine ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    rw [he,map_zero,map_zero,sub_zero,sub_zero]
    exact fun _ _ => rfl

lemma onto (ha : A.carrier = (connectedComponent b)ᶜ)
    (i : ℤ) (j : ℕ) (x : L.Vec (i+1))
    (hx : FilteredSimpleMap.Low (level J L (i+1)) (j+1) x)
    (hd : FilteredSimpleMap.Low (level J L i) j (L.diff i x)) :
    ∃ (c : C.V (i+1)) (w : L.Vec (i+1+1)),
      FilteredSimpleMap.Low (sourceLevel C (i+1)) (j+1) c ∧
      FilteredSimpleMap.Low (level J L (i+1+1)) (j+1) w ∧
      FilteredSimpleMap.Low (level J L (i+1)) j
        (x - sectionRows J L P (i+1) c - L.diff (i+1) w) := by
  have trivialCase (he : x = 0) :
      FilteredSimpleMap.Low (level J L (i+1)) j
        (x - sectionRows J L P (i+1) 0 - L.diff (i+1) 0) := by
    rw [he,map_zero,map_zero,sub_zero,sub_zero]
    exact fun _ _ => rfl
  rcases i with n|(_|k)
  · cases j with
    | zero =>
      exact ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,
        trivialCase (zero_low (n := n+1) J L hx (by omega))⟩
    | succ m =>
      apply onto_nat (n := n+1) J L P ha x
      refine ⟨low_over J L ((low_iff (n := n+1) J L).mp hx),?_⟩
      rw [← L.comm]
      exact low_over J L ((low_iff (n := n) J L).mp hd)
  · cases j with
    | zero =>
      exact ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,
        trivialCase (zero_low (n := 0) J L hx (by omega))⟩
    | succ m =>
      exact onto_nat (n := 0) (m := m) J L P ha x
        (low_over J L ((low_iff (n := 0) J L).mp hx))
  · refine ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,trivialCase ?_⟩
    funext k'
    have h := L.neg (Int.negSucc (k+1)+1) (by omega)
    have := k'.isLt
    omega

/-- At the source level there are no flags one dimension higher,
so the left inverse of the section detects all graded relations. -/
lemma inject_layer (i : ℤ) (j : ℕ) (c : C.V i) (w : L.Vec (i+1))
    (hc : FilteredSimpleMap.Low (sourceLevel C i) (j+1) c)
    (hw : FilteredSimpleMap.Low (level J L (i+1)) (j+1) w)
    (he : FilteredSimpleMap.Low (level J L i) j (sectionRows J L P i c - L.diff i w)) :
    FilteredSimpleMap.Low (sourceLevel C i) j c := by
  intro k hk
  by_cases hlt : j < sourceLevel C i k
  · exact hc k hlt
  cases i with
  | negSucc n =>
    letI := P.cw
    have := P.enum.negative (Int.negSucc n) (by omega)
    have := k.isLt
    omega
  | ofNat n =>
    change j ≤ n+1 at hk
    have hw' := zero_low (n := n+1) J L hw (by omega)
    rw [hw',map_zero,sub_zero] at he
    have hzero : sectionRows J L P n c = 0 := by
      funext t
      exact he t (hk.trans (rank_le (L.enum n t).property.1))
    have e := section_read J L P n c
    rw [hzero,map_zero] at e
    exact congrFun e.symm k

lemma bounded : ∃ N, (∀ i k, sourceLevel C i k ≤ N) ∧ ∀ i k, level J L i k ≤ N := by
  obtain ⟨_,d,hd⟩ := C.bounded
  obtain ⟨e,he⟩ := (J.finite.image Finset.card).bddAbove
  refine ⟨max (d.toNat+1) e,?_,?_⟩
  · intro i k
    have hi : i ≤ d := by
      by_contra! h
      have := hd i (.inr h)
      have := k.isLt
      omega
    unfold sourceLevel
    omega
  · rintro (n|n) k
    · exact le_max_of_le_right (he ⟨_,lastFace_mem (L.enum n k).property.1,rfl⟩)
    · exact Nat.zero_le _

theorem section_simple (ha : A.carrier = (connectedComponent b)ᶜ) :
    SimpleMaps.torsion (sectionMap J L P (faithful J L P ha)) 0 := by
  apply FilteredSimpleMap.comparison (l := sourceLevel C) (m := level J L)
    (u := sourceWeight J L P) (v := weightAt J L)
  refine ⟨bounded J L,?_,?_,?_,?_,?_,onto J L P ha,inject_layer J L P⟩
  · intro i t k hk
    unfold sourceLevel at hk
    letI := P.cw
    have hi : i < 0 := by omega
    have := P.enum.negative i hi
    have := k.isLt
    omega
  · rintro (n|n) t k hk
    · by_contra hn
      exact hk.not_ge (Finset.card_le_card (L.incidence_order n t k hn).2)
    · exact rfl
  · rintro (n|n) t k hk
    · by_contra hn
      exact hk.not_ge (section_low J L P n (Pi.single t 1) k hn)
    · exact rfl
  · rintro (n|n) t k hk
    · by_cases hn : L.diff n (Pi.single t 1) k = 0
      · change FilteredSimpleMap.Integral _ _ (L.diff n (Pi.single t 1) k)
        rw [hn]
        exact ⟨0,by simp⟩
      exact L.last_integral n t k
        (Finset.eq_of_subset_of_card_le (L.incidence_order n t k hn).2 hk.le).symm
    · exact ⟨0,by change _ * (0 : RingOf (Pi1 X b)) = _; simp⟩
  · rintro (n|n) t k hk
    · exact section_integral J L P n t k
    · exact ⟨0,by change _ * (0 : RingOf (Pi1 X b)) = _; simp⟩

private lemma maps_eq (r s : SimpleMaps.Map L.chains C) (e : r.app = s.app) : r = s := by
  cases r
  cases s
  congr

theorem simple : statement := by
  intro M _ P
  letI := P.cw
  intro b T ha D Q U r hr
  let J : Subdivision.Tri M := ⟨P.V,P.K,P.finite,P.h,P.cells,P.interiors⟩
  obtain ⟨L,rfl⟩ := presentation_eq U
  have e : r = L.readMap Q := by
    apply maps_eq J L
    funext i
    apply LinearMap.ext
    intro x
    cases i with
    | ofNat n => exact (hr n x).trans (L.readRows_apply Q n x).symm
    | negSucc n =>
      funext k
      letI := Q.cw
      have := Q.enum.negative (Int.negSucc n) (by omega)
      have := k.isLt
      omega
  rw [e]
  exact read_simple J L Q (faithful J L Q ha) (section_simple J L Q ha)

end IndexGeometry.TOP08.CapFlagSubdivision
