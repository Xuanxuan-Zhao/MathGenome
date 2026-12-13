import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TRO02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.NewtonCells
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TRO01
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace GeoVolumeTwo.TRO02
open Toric Trop Newton Plane Polynomial Filter Topology
open scoped Classical
universe u
open private survives from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TRO01
private lemma lattice {a b c d : M} {r : ℕ} (hd : primitive d) (e : b-a = r • d)
    (hc : pt c ∈ segment ℝ (pt a) (pt b)) :
    ∃ i ∈ Finset.range (r+1), a + i • d = c := by
  obtain ⟨x,y,h⟩ := hd
  obtain ⟨s,t,hs,ht,st,k⟩ := hc
  have eq (j : Fin 2) : ((c j - a j : ℤ) : ℝ) = t * r * d j := by
    have m := congrFun k j
    simp [pt] at m
    have n := congrFun e j
    simp at n
    have z : (b j : ℝ) - a j = r * (d j : ℝ) := by exact_mod_cast n
    push_cast
    linear_combination -m + a j * st + t * z
  let l := x * (c 0 - a 0) + y * (c 1 - a 1)
  have hl : (l : ℝ) = t*r := by
    unfold l
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul,eq,eq]
    have h' : (x : ℝ)*d 0 + y*d 1 = 1 := by exact_mod_cast h
    linear_combination (t*r) * h'
  have lo : 0 ≤ l := by exact_mod_cast (show (0 : ℝ) ≤ l by rw [hl]; positivity)
  have hi : l ≤ (r : ℤ) := by
    have : (l : ℝ) ≤ r := by rw [hl]; exact mul_le_of_le_one_left (by positivity) (by linarith)
    exact_mod_cast this
  refine ⟨l.toNat, Finset.mem_range.mpr (by omega), ?_⟩
  funext j
  have z := eq j
  rw [← hl] at z
  have z' : c j - a j = l * d j := by exact_mod_cast z
  simp [Int.toNat_of_nonneg lo, ← z']

private lemma factor {k : Type u} [Field k] [IsAlgClosed k] (g : CoordLaurent k 2)
    {a b d : M} {r : ℕ} (hd : primitive d) (e : b-a = r • d)
    (h : ends (g.coeff.support : Set M) a b) : transverse g a d r := by
  obtain ⟨x,y,hxy⟩ := hd
  refine ⟨⟨![-y,x],by simp; linarith⟩,?_⟩
  let m (i : ℕ) := a + i • d
  let I := Finset.range (r+1)
  let p : k[X] := ∑ i ∈ I, monomial i (g.coeff (m i))
  have coeff (j : ℕ) : p.coeff j = if j ∈ I then g.coeff (m j) else 0 := by
    simp [p,finsetSum_coeff,coeff_monomial]
  have c : p.coeff 0 ≠ 0 := by
    rw [coeff,ite_eq_left (by simp [I])]
    simpa [m] using (Finsupp.mem_support_iff.mp h.1)
  have deg : p.natDegree = r := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [coeff,ite_eq_right (by simp [I]; omega)]
    rw [coeff,ite_eq_left (by simp [I]),show m r = b by unfold m; rw [← e]; abel]
    exact Finsupp.mem_support_iff.mp h.2.1
  refine ⟨p,?_,c,deg,?_,(IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans deg,
    finrank_quotient_span_eq_natDegree.trans deg⟩
  · have sub : g.coeff.support ⊆ I.image m := by
      intro j hj
      exact Finset.mem_image.mpr (lattice ⟨x,y,hxy⟩ e (h.2.2.2 j hj))
    have inj : Function.Injective m := by
      intro i j he
      have q : i • d = j • d := add_left_cancel he
      have z (l : Fin 2) := congrFun q l
      simp only [Pi.smul_apply,nsmul_eq_mul] at z
      suffices (i : ℤ) = j by exact_mod_cast this
      linear_combination x * z 0 + y * z 1 + ((j:ℤ)-i) * hxy
    have eq : (∑ j ∈ I.image m, AddMonoidAlgebra.single j (g.coeff j)) = g := by
      rw [← Finset.sum_subset sub]
      · exact AddMonoidAlgebra.sum_coeff_single g
      intro j _ hj
      simp [Finsupp.notMem_support_iff.mp hj]
    rw [Finset.sum_image inj.injOn] at eq
    refine eq.symm.trans ?_
    unfold p
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [aeval_monomial,chi,AddMonoidAlgebra.single_pow,AddMonoidAlgebra.coe_algebraMap,
      AddMonoidAlgebra.single_mul_single,m]
  · intro hz
    exact c ((coeff_zero_eq_eval_zero p).trans (isRoot_of_mem_roots hz))

variable {K : Type u} [Field K] (v : RealVal K) (f : CoordLaurent K 2)

theorem support_initial (x : Fin 2 → Kˣ) (m : M) (h : leastCoeff v (rescale x f) m) :
    ((initialForm v x f m h).coeff.support : Set M) = active v f (vector v x) := by
  ext j
  rw [TRO01.active_iff_leastCoeff]
  refine ⟨?_, fun hj => survives v _ h hj⟩
  let g := rescale x f
  change j ∈ (reduce v (Trop.normalize v g m h)).coeff.support → leastCoeff v g j
  rw [Finsupp.mem_support_iff, reduce, AddMonoidAlgebra.coeff_mapRingHom, ne_eq,
    IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff,not_lt]
  intro hj
  have eq : ((Trop.normalize v g m h).coeff j : K) = g.coeff j / g.coeff m := by
    rw [Trop.normalize, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hj'
      simp [Finsupp.notMem_support_iff.mp hj']
      rfl
  rw [eq,map_div₀,le_div_iff₀ (pos_of_ne_zero (v.ne_zero_iff.mpr h.1)),one_mul] at hj
  refine ⟨?_,fun i => (h.2 i).trans hj⟩
  exact v.ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (pos_of_ne_zero (v.ne_zero_iff.mpr h.1)) hj))

variable [IsAlgClosed K]

private theorem count (hv : ∃ x : Kˣ, unitValue v x ≠ 0) (hf : f ≠ 0)
    (w : P) {a b d : M} {r : ℕ} (hd : primitive d) (e : b-a = r • d)
    (h : ends (active v f w) a b) : multiplicity v f w a d r := by
  constructor
  · obtain ⟨y,hy,he⟩ := Set.Nonempty.of_closure ⟨w,ValuePoints.activeClosure v hv f hf w⟩
    choose x hx using hy
    exact ⟨x,by rw [show vector v x = y from funext hx,he]⟩
  intro x hx
  refine ⟨⟨a,(TRO01.active_iff_leastCoeff v x f a).mp (hx.symm ▸ h.1)⟩,?_⟩
  intro m hm
  let := ValuePoints.residue v
  apply factor _ hd e
  rw [support_initial,hx]
  exact h

omit [IsAlgClosed K] in
private theorem finiteActive (w : P) : (active v f w).Finite :=
  (Finset.finite_toSet f.coeff.support).subset fun _ ha => ha.1

theorem edges : Plane.edges.{u} := by
  intro K _ _ v hv f hf
  obtain ⟨empty,lines,_⟩ := NewtonCells.degeneracies v f hf
  refine ⟨TRO01.kapranov v hv f hf,empty,lines,?_⟩
  intro w hw flatw
  change (active v f w).Nontrivial at hw
  refine ⟨(NewtonCells.directions _ (finiteActive v f w) hw.nonempty).1 flatw hw,?_⟩
  intro a b hab
  obtain ⟨r,d,hr,hd,hn,e,line,loc⟩ := NewtonCells.edgeLine v f hf w hab
  refine ⟨r,d,hr,hd,hn,e,count v f hv hf w hd e hab,line,?_,by simp⟩
  intro n h
  have aux : primitive n ∧ pt n ∈ spanLine (pt (rot d)) := by
    rcases h with rfl | h
    · exact ⟨hn,1,by simp⟩
    change n = -rot d at h
    subst n
    obtain ⟨x,y,hxy⟩ := hn
    refine ⟨⟨-x,-y,by simpa using hxy⟩,-1,?_⟩
    funext i
    simp [pt]
  refine ⟨aux.1,?_⟩
  filter_upwards [loc _ aux.2] with t ht
  exact ⟨ht,count v f hv hf _ hd e (by rw [ht]; exact hab)⟩

theorem balancing : Plane.balancing.{u} := by
  intro K _ _ v hv f hf w nf
  let s := active v f w
  have fin : s.Finite := finiteActive v f w
  have ne : s.Nonempty := ((NewtonCells.subdivision v f hf).2.2 w).1
  obtain ⟨_,corners,inc,_⟩ := ((NewtonCells.directions s fin ne).2.2 nf).1
  have fc : {a | corner s a}.Finite := by
    apply fin.subset
    intro a ha
    obtain ⟨d,he⟩ := ha
    have h : a ∈ face s d := by rw [he]; simp
    exact h.1
  let C := fc.toFinset
  have mem (a) : a ∈ C ↔ corner s a := fc.mem_toFinset
  have out (a) (ha : a ∈ C) := (inc a ((mem a).mp ha)).1.exists
  choose! next hnext using out
  have sides (a b) : side s a b ↔ a ∈ C ∧ next a = b := by
    constructor
    · intro h
      have ca := (corners a b h).1
      have ha := (mem a).mpr ca
      exact ⟨ha,(inc a ca).1.unique (hnext a ha) h⟩
    rintro ⟨ha,rfl⟩
    exact hnext a ha
  have normal (a) (ha : a ∈ C) := NewtonCells.outgoing v f hf w (hnext a ha)
  choose! r d H using normal
  refine ⟨C,next,r,d,mem,sides,?_,?_⟩
  · intro a ha
    obtain ⟨hr,hd,hn,e,loc⟩ := H a ha
    refine ⟨hr,hd,hn,e,?_⟩
    filter_upwards [loc] with t ht
    exact ⟨ht,count v f hv hf _ hd e ht⟩
  have maps (a) (ha : a ∈ C) : next a ∈ C :=
    (mem _).mpr (corners _ _ (hnext a ha)).2
  have perm : ∑ a ∈ C, rot (next a) = ∑ a ∈ C, rot a := by
    refine Finset.sum_bij (fun a _ => next a) maps ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb eq
      apply (inc _ ((mem _).mp (maps a ha))).2.unique (hnext a ha)
      rw [eq]
      exact hnext b hb
    intro b hb
    obtain ⟨a,h⟩ := (inc b ((mem b).mp hb)).2.exists
    exact ⟨a,((sides a b).mp h).1,((sides a b).mp h).2⟩
  calc
    _ = ∑ a ∈ C, (rot (next a) - rot a) := by
      apply Finset.sum_congr rfl
      intro a ha
      have e := (H a ha).2.2.2.1
      calc
        _ = rot (r a • d a) := by funext i; fin_cases i <;> simp [rot]
        _ = _ := by rw [← e]; funext i; fin_cases i <;> simp [rot]; ring
    _ = 0 := by rw [Finset.sum_sub_distrib,perm,sub_self]

end GeoVolumeTwo.TRO02
