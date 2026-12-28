import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BAngularNormalize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BObEdges

noncomputable section
namespace JointTopology.EulerOb.Angular
open CategoryTheory P202.Cellular P202Specs.CellularChains P202Specs.SingularChains
open Top03Specs.LocalSingular (postcompose realize)
open JointTopology.LocalSystems JointTopology.Bundles.Loop.Obstruction
open JointTopology.Homotopy Homotopy.C3_7
open P202.Homology.CellLocalization KTheoryFoundations.RelativeObstructionStages
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe w

private lemma contractCycle {K : CochainComplex (ModuleCat.{w} ℤ) ℕ}
    {g : K ⟶ K} (h : _root_.Homotopy g (𝟙 K)) (n : ℕ) (v : K.X (n+1))
    (hv : K.d (n+1) (n+2) v = 0) (hg : g.f (n+1) v = 0) :
    ∃ a : K.X n, K.d n (n+1) a = v := by
  have e := h.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (n+1) (n+2) from rfl),
      prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)] at e
  rw [e] at hg
  simp [hv] at hg
  refine ⟨-(h.hom (n+1) n v), ?_⟩
  rw [map_neg, neg_eq_iff_add_eq_zero]
  exact hg

variable {X : Type w} [TopologicalSpace X] [CWStructure X]

/-- With no cells in the indicated degree the lifted cellular cochain group
vanishes. The comparison homotopy gives an actual singular primitive. -/
private lemma connectedPrimitive [ConnectedSpace X] (n : ℕ)
    (empty : Cell X (n+1) → False) (L : integral.{0,w} X)
    (z : Co L (n+1)) (hz : δ L (n+1) z = 0) :
    ∃ a : Co L n, δ L n a = z := by
  let x : X := Classical.arbitrary _
  obtain ⟨⟨S,⟨B⟩⟩,model⟩ := prove_comparison (skeletalSubcomplex X 0) x L
  obtain ⟨W,_⟩ := model B
  let c : RelativeCochain (CellChains.total (skeletalSubcomplex X 0)) L (n+1) :=
    ⟨z,fun s hs => by
      have h := hs (.single 0)
      change realize s _ ∈ (skeletalSubcomplex X 0).carrier at h
      rw [skeletalSubcomplex_carrier] at h
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
      obtain ⟨lt,_⟩ := Set.mem_iUnion.mp hk
      exact (Nat.not_lt_zero k lt).elim⟩
  let v := (W.z (n+1)).symm c
  have ev : W.z (n+1) v = c := (W.z _).apply_symm_apply _
  have hv : W.co.d (n+1) (n+2) v = 0 := by
    apply (W.z (n+2)).injective
    rw [map_zero,W.dz,ev]
    exact Subtype.ext hz
  have he : W.hom.hom.f (n+1) v = 0 := by
    obtain ⟨b,_⟩ := (HCellularCover.comparison B).2.2.2
      (fun k => ((HCellularCover.comparison B).2.2.1 k).some)
    apply (W.h (n+1)).injective
    apply Subtype.ext
    apply (b (n+1)).ext
    intro i
    exact (empty (((B.label (n+1)).symm i).1.val)).elim
  obtain ⟨a,ha⟩ := contractCycle W.hom.homotopyHomInvId n v hv (by
    change W.hom.inv.f (n+1) (W.hom.hom.f (n+1) v) = 0
    rw [he,map_zero])
  refine ⟨(W.z n a).val,?_⟩
  rw [← ha,W.dz] at ev
  exact congrArg Subtype.val ev

open Components in
private lemma primitive (n : ℕ) (empty : Cell X (n+1) → False)
    (L : integral.{0,w} X) (z : Co L (n+1)) (hz : δ L (n+1) z = 0) :
    ∃ a : Co L n, δ L n a = z := by
  let := Components.cw (X := X)
  let := Components.conn (X := X)
  have h (i : Components.Part X) : ∃ a : Co (Components.coeff L i) n, δ (Components.coeff L i) n a = res z i := by
    apply connectedPrimitive n (fun c => empty (Subtype.val (show (part i).cells (n+1) from c)))
    rw [← res_d,hz]
    rfl
  choose a ha using h
  obtain ⟨b,hb⟩ := glue_co a
  refine ⟨b,res_ext ?_⟩
  intro i
  rw [res_d,hb,ha]

private lemma lowerPrimitive (Y : Type w) [TopologicalSpace Y] [CWStructure Y] (n : ℕ) :
    ∀ (M : System.{0,0,w} ℤ (skeletalSpace Y (n+1))) (z : Cochain M (n+1)),
      coboundary M (n+1) z = 0 → ∃ a : Cochain M n, coboundary M n a = z := by
  unfold skeletalSpace
  rw [← skeletalSubcomplex_carrier]
  let := subcomplexCWStructure (skeletalSubcomplex Y (n+1))
  intro M z hz
  exact primitive (X := (skeletalSubcomplex Y (n+1))) n
    (fun c => (Nat.lt_irrefl (n+1)) (Subtype.property (show (skeletalSubcomplex Y (n+1)).cells (n+1) from c))) M z hz

private lemma extendAlong {A T : TopCat.{w}} (f : A ⟶ T) (hf : Function.Injective f)
    (M : System.{0,0,w} ℤ T) (n : ℕ) (a : Cochain (pullback f M) n) :
    ∃ b : Cochain M n, pull f (K := M) (𝟙 (pullback f M)) n b = a := by
  classical
  let V := fun s : Simplex T n => ↥(Fiber M s)
  have aux (s : Simplex T n) : ∃ v : V s, ∀ t : Simplex A n,
      ∀ e : postcompose f t = s, v = e ▸ (show V (postcompose f t) from a t) := by
    by_cases h : ∃ t, postcompose f t = s
    · obtain ⟨t,rfl⟩ := h
      refine ⟨a t,?_⟩
      intro u e
      have eq : u = t := by
        apply (simplexEquiv _ _).injective
        apply ContinuousMap.ext
        intro x
        exact hf (congrArg (fun p : Simplex T n => realize p x) e)
      subst u
      rfl
    · exact ⟨0,fun t e => (h ⟨t,e⟩).elim⟩
  choose b hb using aux
  exact ⟨b,funext fun t => hb _ t rfl⟩

private def lowerInclusion (Y : Type w) [TopologicalSpace Y] [CWStructure Y] (j : ℕ) :
    skeletalSpace Y j ⟶ skeletalSpace Y (j+1) :=
  TopCat.ofHom ⟨fun x => ⟨x.val,skeletonLT_subset Y (Nat.le_succ j) x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

private lemma liftLower (Y : Type w) [TopologicalSpace Y] [CWStructure Y] (j : ℕ)
    (s : Simplex (skeletalSpace Y (j+1)) j) (hs : inside (skeletalPair Y j) s) :
    ∃ t, postcompose (lowerInclusion Y j) t = s := by
  let f : C(Convexity.StdSimplex ℝ (Fin (j+1)),skeletalSpace Y j) :=
    ⟨fun x => ⟨(realize s x).val,hs x⟩,
      (continuous_subtype_val.comp (realize s).continuous).subtype_mk _⟩
  exact ⟨(simplexEquiv _ _).symm f,rfl⟩

open ThomSpec CupCapSpec in
theorem normalize : normalizeType.{w} := by
  intro Y _ _ j hj
  cases j with
  | zero => exact (Nat.lt_irrefl 0 hj).elim
  | succ n =>
    intro M z hz
    let f := lowerInclusion Y (n+1)
    let N := pullback f M
    let r := fun k => pull f (K := M) (𝟙 N) k
    have dr (k : ℕ) (a : Cochain M k) :
        coboundary N k (r k a) = r (k+1) (coboundary M k a) :=
      ((Compare.maps (K := M) (L := N) f k).2 (𝟙 N)).1.2 a
    have hr : coboundary N (n+1) (r (n+1) z) = 0 := by
      rw [dr,hz,map_zero]
    obtain ⟨a,ha⟩ := lowerPrimitive Y n N _ hr
    have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun x : skeletalSpace Y (n+2) => x.val) e)
    obtain ⟨b,hb⟩ := extendAlong f inj M n a
    change r n b = a at hb
    let d := coboundary M n b - z
    have hd : r (n+1) d = 0 := by
      unfold d
      rw [map_sub,← dr,hb,ha,sub_self]
    have rel : d ∈ vanishing (skeletalPair Y (n+1)) M (n+1) := by
      intro s hs
      obtain ⟨t,rfl⟩ := liftLower Y (n+1) s hs
      exact congrFun hd t
    have closed : coboundary M (n+1) d = 0 := by
      unfold d
      rw [map_sub,(Compare.absolute M n).1.2.2.2,hz,sub_self]
    refine ⟨⟨⟨d,rel⟩,Subtype.ext closed⟩,b,?_,?_⟩
    · constructor <;> exact fun _ h => (h (.single 0)).elim
    · change coboundary M n b = z + (coboundary M n b - z)
      abel

end JointTopology.EulerOb.Angular
