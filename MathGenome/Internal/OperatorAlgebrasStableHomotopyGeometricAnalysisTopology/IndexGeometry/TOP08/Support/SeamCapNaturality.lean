import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamCapNaturality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamCapDefect

noncomputable section
namespace IndexGeometry.TOP08.SeamCapNaturality
open SimpleMaps KernelSpec Preferred KernelDualitySpec KernelDuality.Faces DualCells
open P202.Cellular P202Specs.Topology CategoryTheory
open DeckSpec hiding component
open KTheoryFoundations.EquivariantPrismChainsSpec
open SmoothPDSpec (push)
open P202Specs.SingularChains (boundary face)
open CapSection.Reversed P202Specs.AlexanderWhitney
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

section Support
variable {X Y : TopCat.{0}} [CWStructure Y] [ConnectedSpace Y]
    {b : Y} {f : C(X,Y)} {n p q : ℕ} {A B R : Set X}

/-- Descent when the two tests vanish on different components. -/
lemma separate {u : Test (DeckSpec.Space f b) (Pi1 Y b) p}
    {v : Test (DeckSpec.Space f b) (Pi1 Y b) q}
    (hu : Good (X := X) (Y := Y) A u) (hv : Good (X := X) (Y := Y) B v)
    (ca : IsClosed A) (cb : IsClosed B) (dis : Disjoint A B)
    (sub : R ⊆ A ∪ B) (e : p+q=n) (w : ZChain (DeckSpec.Space f b) n)
    (hz : LocalSpec.Singular.π X R n (push (down (X := X) (Y := Y) f b) n w) = 0) :
    pair w e u v = 0 := by
  let l := lifts (X := X) (Y := Y) f b n
  let d := down (X := X) (Y := Y) f b
  let a : ZChain X n →ₗ[ℤ] RingOf (Pi1 Y b) :=
    Finsupp.llift _ ℤ ℤ _ fun s => bar (u (front e (l.s s))) * v (back e (l.s s))
  have eq : a (push d n w) = pair w e u v := by
    have same (s : S (DeckSpec.Space f b) n) :
        bar (u (front e (l.s (SmoothCapTorsion.post d s)))) *
          v (back e (l.s (SmoothCapTorsion.post d s))) = bar (u (front e s)) * v (back e s) := by
      obtain ⟨g,hg,_⟩ := lifts_related l (SmoothCapTorsion.post d s) s
        (SmoothCapTorsion.post (upMap (X := X) (Y := Y) f b) s)
        (fun _ => rfl) (fun _ => rfl)
      exact (unchanged hu hv e hg).symm
    conv_lhs => rw [← w.sum_single,Finsupp.sum,map_sum,map_sum]
    simp only [push_basis,a,Finsupp.llift_apply,Finsupp.lift_apply,
      Finsupp.sum_single_index,zero_smul,same]
    rfl
  rw [← eq]
  change LocalSpec.Singular.π X R n (push d n w) = 0 at hz
  rw [proj_zero] at hz
  simp only [a,Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hi : PDSpec.inside R s := by
    by_contra h
    exact Finsupp.mem_support_iff.mp hs (hz s h)
  have hl (t) : (DualCells.eval (l.s s) t).val.1 ∈ A ∪ B :=
    sub ((l.hs s t).symm ▸ hi t)
  let g := d.comp (DualCells.eval (l.s s))
  have alt : (∀ t, g t ∈ A) ∨ (∀ t, g t ∈ B) := by
    by_contra! bad
    obtain ⟨x,hx⟩ := bad.1
    obtain ⟨y,hy⟩ := bad.2
    obtain ⟨z,_,ha,hb⟩ := isPreconnected_closed_iff.mp (isPreconnected_range g.continuous)
      A B ca cb (Set.range_subset_iff.mpr hl)
      ⟨_,Set.mem_range_self y,(hl y).resolve_right hy⟩
      ⟨_,Set.mem_range_self x,(hl x).resolve_left hx⟩
    exact Set.disjoint_left.mp dis ha hb
  rcases alt with ha|hb
  · rw [hu.1 (front e (l.s s)) (fun y => ha ((SimplexCategory.toTop₀.map
      (intervalInclusion 0 p n (by omega))).hom y)),map_zero,zero_mul,smul_zero]
  · rw [hv.1 (back e (l.s s)) (fun y => hb ((SimplexCategory.toTop₀.map
      (intervalInclusion p q n e.le)).hom y)),mul_zero,smul_zero]

end Support

section Filling
variable {Y : TopCat.{0}} [CWStructure Y] [ConnectedSpace Y] {b : Y}
    {M N : Chains (Pi1 Y b)} {n : ℕ}

lemma filling (hn : 0 < n) (u : Read (IdSpace b) M) (v : Read (IdSpace b) N)
    (hu : Comm u) (hv : Comm v) (Q A R : Set Y)
    (cq : IsClosed Q) (ca : IsClosed A) (dis : Disjoint Q A) (hr : R = Q ∪ A)
    (gu : ∀ i j, Good (X := Y) (Y := Y) (f := ContinuousMap.id Y) (b := b)
      (if i = 0 then ∅ else Q) (component (u i) j))
    (gv : ∀ i j, Good (X := Y) (Y := Y) (f := ContinuousMap.id Y) (b := b)
      (if i = 0 then A else R) (component (v i) j))
    (w z : ZChain (IdSpace b) n) (c : ZChain (IdSpace b) (n+1))
    (hc : LocalSpec.Singular.π Y R n (push (down (X := Y) (Y := Y) (ContinuousMap.id Y) b) n
      (w-z- (show ZChain (IdSpace b) n from boundary ℤ ℤ (TopCat.of (IdSpace b)) n c))) = 0) :
    Change (entries w u v) (entries z u v) (entries c u v) := by
  intro i j e x y
  let L : ZChain (IdSpace b) n →ₗ[ℤ] RingOf (Pi1 Y b) :=
    Finsupp.llift _ ℤ ℤ _ fun s => bar (u i (front e s) x) * v j (back e s) y
  have h : L (w-z- (show ZChain (IdSpace b) n from boundary ℤ ℤ (TopCat.of (IdSpace b)) n c)) = 0 := by
    have a := gu i x
    have d := gv j y
    by_cases hj : j = 0
    · rw [ite_eq_left hj] at d
      rw [ite_eq_right (show i ≠ 0 by omega)] at a
      exact separate a d cq ca dis hr.subset e _ hc
    rw [ite_eq_right hj] at d
    exact descend a d (.inr Set.Subset.rfl) e _ hc
  rw [map_sub,map_sub,sub_eq_zero] at h
  have ht (a) : L a = entries a u v i j e x y := rfl
  rw [ht,ht,ht,ConeSwitch.boundaryTable u v hu hv] at h
  rw [sub_eq_iff_eq_add.mp h]
  abel
end Filling

section Algebra
variable {G : Type} [Group G] {M N V U C D Q H : Chains G} {n : ℕ}
    {T : Type} [TopologicalSpace T]
open SmoothCapTorsion (row_apply)

lemma injective (π : Seq Q H D) (st : Stalk Q 0) (i : ℤ) (hi : i ≠ 0) :
    Function.Injective (π.quot.app i) := by
  intro a b h
  apply (π.e i).symm.injective
  refine Prod.ext ?_ h
  funext j
  have := st i hi
  have := j.isLt
  omega

lemma rightEntry (r : SimpleMaps.Map M H) (x : Read T C) (y : Read T M)
    (w : ZChain T n) (i j : ℕ) (e : i+j=n) (a : Fin (C.r i))
    (v : M.V j) (hv : ∀ b, v b = entries w x y i j e a b) (b) :
    r.app j v b = entries w x (relabel r y) i j e a b := by
  rw [row_apply (r.app j)]
  simp only [hv,entries,relabel,pair,component,Finsupp.sum,Finset.sum_mul,smul_mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [row_apply (r.app j),Finset.mul_sum,Finset.smul_sum]
  simp only [mul_assoc]

lemma low (p : SmoothPDSpec.Dual n M V) (q : SmoothPDSpec.Dual n N U)
    (f : SimpleMaps.Map M N) (r : SimpleMaps.Map M H)
    (u : SimpleMaps.Map U V) (hu : Pull p q f u)
    (w : ZChain T n) (x : Read T M) (L : ∀ i, V.V i →ₗ[ℤ[G]] M.V i)
    (g : SimpleMaps.Map U H)
    (hg : ∀ i j (e : i+j=n) a b, g.app j (Pi.single (q.index i j (by omega) a) 1) b =
      entries w (relabel f x) (relabel r x) i j e a b)
    (i j : ℕ) (e : i+j=n)
    (hL : ∀ a b, L j (Pi.single (p.index i j (by omega) a) 1) b = entries w x x i j e a b)
    (y : U.V j) : g.app j y = r.app j (L j (u.app j y)) := by
  suffices g.app j = r.app j ∘ₗ L j ∘ₗ u.app j by rw [this]; rfl
  apply SmoothPD.Adjoint.extRows
  intro a b
  obtain ⟨a,rfl⟩ := (q.index i j (by omega)).surjective a
  rw [hg i j e]
  symm
  apply rightEntry r (relabel f x) x w i j e a
  intro t
  simp only [LinearMap.comp_apply]
  rw [row_apply (L j),← Equiv.sum_comp (p.index i j (by omega))]
  simp only [hL,hu i j (by omega),entries,pair,component,relabel,Finsupp.sum,Finset.mul_sum,mul_smul_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [row_apply (f.app i),map_sum,Finset.sum_mul,Finset.smul_sum]
  simp only [DeckChains.bar_mul,mul_assoc]

lemma residue (π : Seq Q H D) (st : Stalk Q 0)
    (r : SimpleMaps.Map M H) (u : SimpleMaps.Map U V) (co : CoFiber u C)
    (L : ∀ i, V.V i →ₗ[ℤ[G]] M.V i)
    (g a : SimpleMaps.Map U H) (c : SimpleMaps.Map V D)
    (proj : comp π.quot g = comp c u)
    (lift : ∀ x, π.quot.app (0+1) (r.app (0+1) (L (0+1) x)) = c.app (0+1) x)
    (lo : ∀ y, g.app 0 y = r.app 0 (L 0 (u.app 0 y)))
    (ht : Homotopic g a) :
    ∃ K : ∀ i, U.V i →ₗ[ℤ[G]] D.V (i+1),
      (∀ i y, π.quot.app (i+1) (a.app (i+1) y) =
        c.app (i+1) (u.app (i+1) y) + D.d (i+1) (K (i+1) y) + K i (U.d i y)) ∧
      ∀ x y, C.d 0 (co.e 0 (x,y)) = 0 → ∀ z, π.quot.app (0+1) z =
        c.app (0+1) x + K 0 y →
        a.app 0 y - H.d 0 z = r.app 0 (L 0 (V.d 0 x) - M.d 0 (L (0+1) x)) := by
  obtain ⟨J,hJ⟩ := ht
  refine ⟨fun i => π.quot.app (i+1) ∘ₗ J i,?_,?_⟩
  · intro i y
    have he := congrArg (fun t : SimpleMaps.Map U D => t.app (i+1) y) proj
    simp only [comp,LinearMap.comp_apply] at he
    rw [hJ,map_add,map_add,he,← π.quot.comm]
    rfl
  intro x y h z hz
  change C.d (-1+1) (co.e (-1+1) (x,y)) = 0 at h
  rw [co.bd,← (co.e (-1)).map_zero,(co.e (-1)).injective.eq_iff] at h
  have dx : V.d 0 x = u.app 0 y := sub_eq_zero.mp (congrArg Prod.fst h)
  have dy : U.d (-1) y = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
  have ez : z = r.app (0+1) (L (0+1) x) + J 0 y := by
    apply injective π st _ (by decide)
    rw [hz,map_add,lift]
    rfl
  have eq := hJ (-1) (show U.V (-1+1) from y)
  rw [dy,map_zero,add_zero] at eq
  change a.app 0 y = g.app 0 y + H.d 0 (J 0 y) at eq
  rw [ez,map_add,eq,lo,dx,map_sub,r.comm]
  abel
end Algebra

section Track
variable {X Y : TopCat.{0}} {b : Y} {φ : X ⟶ Y}
    {M H : Chains (Pi1 Y b)} {n : ℕ}
open SeamComparisonsSpec (HomotopyOn)

lemma between {a d : Read (DeckSpec.Space φ.hom b) M}
    {N : Track (DeckSpec.Space φ.hom b) M}
    (h : HomotopyOn φ.hom a d N) (f : SimpleMaps.Map M H) :
    Between (relabel f a) (relabel f d) (fun i x => f.app (i+1) (N i x)) := by
  constructor
  · intro j
    funext x
    have eq := congrArg (f.app 0) (h.2.1 x)
    rw [map_sub,← f.comm] at eq
    exact congrFun (sub_eq_iff_eq_add'.mp eq) j
  intro i j
  funext x
  have eq := congrArg (f.app (i+1)) (h.2.2 i x)
  rw [map_sub,map_add,← f.comm,map_sum] at eq
  have eh := congrFun (sub_eq_iff_eq_add'.mp eq) j
  simpa only [component,relabel,cob,Pi.add_apply,Finset.sum_apply,map_zsmul,Pi.smul_apply,
    add_assoc] using! eh

lemma original {a d : Read (DeckSpec.Space φ.hom b) M}
    {N : Track (DeckSpec.Space φ.hom b) M}
    (h : HomotopyOn φ.hom a d N) : Between a d N :=
  between (φ := φ) h (identity M)

variable [CWStructure Y] [ConnectedSpace Y]
lemma tracks {a d : Read (DeckSpec.Space φ.hom b) M}
    {N : Track (DeckSpec.Space φ.hom b) M}
    (h : HomotopyOn φ.hom a d N) (f : SimpleMaps.Map M H)
    (ha : Comm a) (hd : Comm (relabel f d))
    (A B R : Set X) (ca : IsClosed A) (cb : IsClosed B) (dis : Disjoint A B)
    (sub : R ⊆ A ∪ B)
    (ga : ∀ i j, Good (X := X) (Y := Y) (f := φ.hom) (b := b) ∅ (component (a i) j))
    (gd : ∀ i j, Good (X := X) (Y := Y) (f := φ.hom) (b := b) B (component (relabel f d i) j))
    (na : ∀ i x, (∀ t, (DualCells.eval x t).val.1 ∈ A) → N i x = 0)
    (nb : ∀ (i : ℕ) x, (∀ t, (DualCells.eval x t).val.1 ∈ B) → f.app (i+1) (N i x) = 0)
    (w : ZChain (DeckSpec.Space φ.hom b) n)
    (hw : push (down (X := X) (Y := Y) φ.hom b) n w ∈ PDSpec.cycles (X := X) R n) :
    ∃ t, Change (entries w a (relabel f a)) (entries w d (relabel f d)) t := by
  have gn (i : ℕ) j : Good (X := X) (Y := Y) (f := φ.hom) (b := b) A (component (N i) j) :=
    ⟨fun x hx => congrFun (na i x hx) j,fun x y g he => congrFun (h.1 i x y g he) j⟩
  have gb (i : ℕ) j : Good (X := X) (Y := Y) (f := φ.hom) (b := b) R
      (component (p := i) (fun x => f.app (i+1) (N i x)) j) := by
    constructor
    · intro x hx
      have alt : (∀ t, (DualCells.eval x t).val.1 ∈ A) ∨
          (∀ t, (DualCells.eval x t).val.1 ∈ B) := by
        by_contra! bad
        obtain ⟨s,hs⟩ := bad.1
        obtain ⟨t,ht⟩ := bad.2
        let g := (down (X := X) (Y := Y) φ.hom b).comp (DualCells.eval x)
        obtain ⟨z,_,za,zb⟩ := isPreconnected_closed_iff.mp (isPreconnected_range g.continuous)
          A B ca cb (Set.range_subset_iff.mpr fun r => sub (hx r))
          ⟨_,Set.mem_range_self t,(sub (hx t)).resolve_right ht⟩
          ⟨_,Set.mem_range_self s,(sub (hx s)).resolve_left hs⟩
        exact Set.disjoint_left.mp dis za zb
      rcases alt with ha|hb
      · simp only [component,na i x ha,map_zero,Pi.zero_apply]
      exact congrFun (nb i x hb) j
    intro x y g he
    simp only [component,h.1 i x y g he,map_smul]
    rfl
  have first := back_change w (between (φ := φ) h f) ha
    (fun i j e x y => stokes (ga i x) (gb j y) (.inr Set.Subset.rfl) w e hw)
  refine ⟨_,first.trans (front_change w (original (φ := φ) h) hd ?_)⟩
  intro i j e x y
  subst n
  unfold Stokes
  rw [pair_boundary]
  apply separate (gn i x) (gd j y) ca cb dis sub
  have he := congrArg (fun h => ModuleCat.Hom.hom h w)
    (P202.SingularChains.chainMap_boundary ℤ ℤ
      (TopCat.ofHom (down (X := X) (Y := Y) φ.hom b)) (i+j)).symm
  erw [he]
  exact hw
end Track

section Assembly
variable {G : Type} [Group G] {M N U V H Q D C E : Chains G} {n : ℕ}
    {T W : Type} [TopologicalSpace T] [TopologicalSpace W]

lemma assemble (hn : 0 < n)
    (π : Seq Q H D) (st : Stalk Q 0)
    (p : SmoothPDSpec.Dual n M V) (q : SmoothPDSpec.Dual n N U)
    (f : SimpleMaps.Map M N) (r : SimpleMaps.Map M H)
    (s : SimpleMaps.Map E D) (cap : SimpleMaps.Map V E)
    (a : SimpleMaps.Map U H) (ta : torsion a 0)
    (u : SimpleMaps.Map U V) (hu : Pull p q f u) (co : CoFiber u C)
    (w : ZChain T n) (z : ZChain W n) (x : Read T M) (d : Read T E)
    (y : Read W N) (v : Read W H)
    (negN : ∀ i, i < 0 → N.r i = 0) (negH : ∀ i, i < 0 → H.r i = 0)
    (negD : ∀ i, i < 0 → D.r i = 0)
    (L : ∀ i, V.V i →ₗ[ℤ[G]] M.V i)
    (hL : ∀ i j : ℕ, j ≤ 1 → ∀ (e : i+j=n) a b,
      L j (Pi.single (p.index i j (by omega) a) 1) b = entries w x x i j e a b)
    (hc : ∀ i j (e : i+j=n) a b, cap.app j (Pi.single (p.index i j (by omega) a) 1) b =
      entries w x d i j e a b)
    (ha : ∀ i j (e : i+j=n) l b, a.app j (Pi.single (q.index i j (by omega) l) 1) b =
      entries z y v i j e l b)
    (eq : relabel π.quot (relabel r x) = relabel s d)
    (ht : ∃ t, Change (entries z y v) (entries w (relabel f x) (relabel r x)) t) :
    ∃ K : ∀ i, U.V i →ₗ[ℤ[G]] D.V (i+1),
      (∀ i b, π.quot.app (i+1) (a.app (i+1) b) =
        s.app (i+1) (cap.app (i+1) (u.app (i+1) b)) + D.d (i+1) (K (i+1) b) + K i (U.d i b)) ∧
      ∀ X y, C.d 0 (co.e 0 (X,y)) = 0 → ∀ z, π.quot.app (0+1) z =
        s.app (0+1) (cap.app (0+1) X) + K 0 y →
        a.app 0 y - H.d 0 z = r.app 0 (L 0 (V.d 0 X) - M.d 0 (L (0+1) X)) := by
  obtain ⟨t,ht⟩ := ht
  have simple : KernelDuality.Faces.Simple q (entries z y v) := ⟨a,ta,ha⟩
  obtain ⟨g,_,hg⟩ := simple.change t ht
  refine residue π st r u co L g a (comp s cap) ?_ ?_ ?_
    (ConeSwitch.tableHomotopy q negN negH g a hg ha ht)
  · apply KernelDuality.capExt q _ _ negN negD
    intro i j e l m
    have h := rightEntry π.quot (relabel f x) (relabel r x) w i j e l _ (hg i j e l) m
    rw [eq] at h
    exact h.trans (KernelDuality.pushedEntries p q f s u cap hu w i j (by omega)
      (fun b => x i (front e b)) (fun b => d j (back e b)) (hc i j e) l m).symm
  · suffices he : π.quot.app (0+1) ∘ₗ r.app (0+1) ∘ₗ L (0+1) = (comp s cap).app (0+1) from
      fun b => DFunLike.congr_fun he b
    apply SmoothPD.Adjoint.extRows
    intro l m
    obtain ⟨l,rfl⟩ := (p.index (n-1 : ℕ) 1 (by omega)).surjective l
    have e : n-1+1=n := by omega
    have h := rightEntry (comp π.quot r) x x w _ _ e l _ (hL _ _ le_rfl e l) m
    change _ = entries w x (relabel π.quot (relabel r x)) _ _ e l m at h
    rw [eq] at h
    exact h.trans (rightEntry s x d w _ _ e l _ (hc _ _ e l) m).symm
  · exact low p q f r u hu w x L g hg n 0 rfl (hL n 0 (by decide) rfl)
end Assembly

open TubeSpec TubeSpec.Conclusion
open KTheoryFoundations.RelativeObstructionStages
open JointTopology.Homotopy

set_option maxHeartbeats 8000000 in
theorem naturality : SeamCapNaturalitySpec.statement := by
  intro Y _ _ _ _ X ξ k m hk hm A Q z hz hd hs P a v hv hQ ha g h hg hp J hJ hb T hf U S V hu hS hV b ω s B R L D γ δ ρ ε σ q l _ _ _ _ _ _ _ r j _ _ _ _ _ c idx hc
  intro n F O K hO hK x w u v₀ cw M C r₀ d Z p cap hx hw _ _ _ ec
  intro I st E J' hE hJ' y t z' cy U' T' Z' H e j' k' f π η _ _ _ _ _ _ _ _ blocks rd rj rk sup
  intro L₀ tab y₀ _ proj W p' aY w' hw' ta et u' pull C' co
  let := T.cw
  let := subcomplexCWStructure V
  let := cw
  let := cy
  let X₀ := TopCat.of V
  let Y₀ := TopCat.of Y
  let φ : X₀ ⟶ Y₀ := TopCat.ofHom F
  let rv := read (X := X₀) (Y := Y₀) r₀
  let dv := read (X := X₀) (Y := Y₀) d
  let ry := read (X := Y₀) (Y := Y₀) e
  let ay := read (X := Y₀) (Y := Y₀) j'
  have hn : 0 < n := by unfold n; omega
  refine assemble hn π st p p' B.chain (comp f B.chain) D.chain cap aY ta u' pull co
    w w' rv dv ry ay e.negative j'.negative k'.negative L₀ tab ec et ?_ ?_
  · funext i a
    exact (blocks.2 i (rv i a)).trans (congrArg (D.chain.app i) (rd i a).symm)
  obtain ⟨rS,_,_,_,_,onQ,_,N,hN,ns,no⟩ := sup
  obtain ⟨xN,yN,ex,ey,eq⟩ := proj
  let up := upMap (X := X₀) (Y := Y₀) F b
  obtain ⟨chain,hchain⟩ := ConeSwitch.projectedFilling (Y := Y₀) (b := b) J'.carrier
    (push up n w) w' xN yN
    ((push_lift (X := X₀) (Y := Y₀) F b w).trans
      ((congrArg (push F n) hw).trans ex.symm)) (hw'.trans ey.symm) eq
  have gt (i : ℕ) j : Good (X := Y₀) (Y := Y₀) (f := I) (b := b)
      (if i = 0 then ∅ else Q.carrier) (component (ry i) j) := by
    have h₁ := read_good (X := Y₀) (Y := Y₀) e i j
    split
    · rw [← hE]; exact h₁
    rename_i hi
    refine ⟨?_,h₁.2⟩
    intro a ha
    obtain ⟨l,hl⟩ := onQ i a ha
    have zero : l = 0 := by
      funext j
      have := st i (by omega)
      have := j.isLt
      omega
    change SeamComparisonsSpec.read e i a j = 0
    rw [hl,zero,show q.dst.e i (0,0) = 0 from (q.dst.e i).map_zero]
    rfl
  have gb (i : ℕ) j : Good (X := Y₀) (Y := Y₀) (f := I) (b := b)
      (if i = 0 then A.carrier else J'.carrier) (component (ay i) j) := by
    have h₁ := read_good (X := Y₀) (Y := Y₀) j' i j
    split
    · exact h₁
    rename_i hi
    refine ⟨?_,h₁.2⟩
    intro a ha
    have zero : SeamComparisonsSpec.read j' i a = 0 := by
      apply injective π st i (by omega)
      rw [← rk,map_zero]
      funext j
      exact (read_good (X := Y₀) (Y := Y₀) k' i j).1 a ha
    exact congrFun zero j
  have fill := filling (Y := Y₀) (b := b) hn ry ay
    (read_comm (X := Y₀) (Y := Y₀) e) (read_comm (X := Y₀) (Y := Y₀) j')
    Q.carrier A.carrier J'.carrier (P202.Topology.subcomplexClosed Q)
    (P202.Topology.subcomplexClosed A) hd hJ' gt gb _ _ chain hchain
  let pre := ConeSwitch.preRead φ b ry
  have preEq : relabel f pre = ConeSwitch.preRead φ b ay := by
    funext i s
    exact (rj i (SmoothCapTorsion.post up s)).symm
  have tableEq : entries (push up n w) ry ay = entries w pre (relabel f pre) := by
    rw [preEq]
    funext i j e x y
    exact pair_map up w e (component (ry i) x) (component (ay j) y)
  rw [tableEq] at fill
  let seamV := (inclusion V) ⁻¹' S.carrier
  let oldV := (inclusion V) ⁻¹' T.sub.carrier
  have dis : Disjoint seamV oldV := by
    obtain ⟨_,_,_,_,_,_,dis,_⟩ := Tubes.pieces a (by rw [P.dim]; omega) (by omega) ha
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x.val ∈ S.carrier at hx
    change x.val ∈ T.sub.carrier at hy
    rw [hS] at hx
    rw [T.carrier] at hy
    obtain ⟨⟨i,t,z⟩,he⟩ := hx
    exact Set.disjoint_left.mp dis hy ⟨(i,t,CoreSpec.rim z),he⟩
  have ga (i : ℕ) j : Good (X := X₀) (Y := Y₀) (f := F) (b := b) ∅
      (component (relabel B.chain rv i) j) := by
    constructor
    · intro x hx
      exact (hx (Classical.arbitrary _)).elim
    intro x y g he
    have eq : rv i y = LocalSpec.unitG b g • rv i x := by
      funext j
      exact (read_good (X := X₀) (Y := Y₀) r₀ i j).2 x y g he
    simp only [component,relabel,eq,map_smul]
    rfl
  have gd (i : ℕ) j : Good (X := X₀) (Y := Y₀) (f := F) (b := b) oldV
      (component (relabel f pre i) j) := by
    rw [preEq]
    have ht := read_good (X := Y₀) (Y := Y₀) j' i j
    constructor
    · intro x hx
      apply ht.1 (SmoothCapTorsion.post up x)
      intro t
      have hm : (DualCells.eval x t).val.1.val ∈ T.sub.carrier := hx t
      rw [T.carrier] at hm
      have h' : h (DualCells.eval x t).val.1.val ∈ A.carrier := by simpa using hb 1 _ hm
      exact h'
    intro x y g he
    exact ht.2 (SmoothCapTorsion.post up x) (SmoothCapTorsion.post up y) g
      (fun t => congrArg up (he t))
  have nb (i : ℕ) x (hx : ∀ t, (DualCells.eval x t).val.1 ∈ oldV) :
      f.app (i+1) (N i x) = 0 := by
    obtain ⟨a,h⟩ := no i x hx
    rw [h,blocks.1]
    exact (π.e _).map_zero
  have cd : Comm (relabel f pre) := by
    rw [preEq]
    exact along_comm (φ := φ) j'
  have hw₁ : push (down (X := X₀) (Y := Y₀) F b) n w ∈ PDSpec.cycles (X := X₀) K.carrier n :=
    hw.symm ▸ x.property
  obtain ⟨_,track⟩ := tracks (φ := φ) (a := relabel B.chain rv) (d := pre) (N := N)
    hN f (through_comm B.chain (read_comm (X := X₀) (Y := Y₀) r₀)) cd
    seamV oldV K.carrier ((P202.Topology.subcomplexClosed S).preimage continuous_subtype_val)
    ((P202.Topology.subcomplexClosed T.sub).preimage continuous_subtype_val) dis
    hK.subset ga gd ns nb w hw₁
  exact ConeSwitch.commonTable (a := fun _ _ _ _ _ => 0)
    (by intro i j h x y; simp; rfl) (track.trans fill)

end IndexGeometry.TOP08.SeamCapNaturality
