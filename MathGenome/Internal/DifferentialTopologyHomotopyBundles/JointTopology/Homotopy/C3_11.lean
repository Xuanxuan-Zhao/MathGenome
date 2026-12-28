import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTrunc
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
open P202.Cellular P202Specs.Topology P202.Topology Function Topology
open scoped unitInterval
namespace JointTopology.Homotopy.C3_11
open HTrunc.Spec HReplacements.Spec HPi.Spec HCG C1_8.Spec C1_4.Spec
open private vertices start from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
open private preserves from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HKill
set_option maxHeartbeats 800000

variable {X E B : Type u} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace B]

private lemma approximate [CompactlyGeneratedSpace E] (z : E) (x : X) (r : ℕ)
    (pc : PathConnectedSpace E)
    (van : ∀ j, j ≠ r → Subsingleton (positivePi j E z))
    (e : positivePi r E z ≃* positivePi r X x) : Spec.fiberType z x r := by
  let A := PUnit.{u+1}
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨cw,sk⟩ := vertices A
  let a : A := PUnit.unit
  let f := ContinuousMap.const A z
  have bij : Bijective (fun t => ZerothHomotopy.mk (f t)) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨a,Subsingleton.elim _ _⟩⟩
  obtain ⟨W,t,c,i,g,sub,_,ext,w⟩ := C2_2.relative A E f 1 le_rfl
    (start f bij 1 (.inl rfl))
  have v : i a ∈ skeleton W 0 := by
    have ha : a ∈ skeletonLT A 1 := by
      rw [← skeletonIndexing 0]
      exact sk.ge (Set.mem_univ a)
    have hv := preserves sub 1 ha
    rwa [← skeletonIndexing 0] at hv
  have paths : PathConnectedSpace W := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (i a)⟩,w.1.injective.subsingleton⟩
  have eq : g (i a) = z := DFunLike.congr_fun ext a
  let G : PointedMap W E (i a) z := ⟨g,eq⟩
  have bg (j) : Bijective (higherInduced j G) := by
    exact (show ∀ (y : E) (h : g (i a) = y),
      Bijective (higherInduced j (⟨g,h⟩ : PointedMap W E (i a) y)) from
        by rintro _ rfl; exact w.2 j (i a)) z eq
  let M : HEM.Spec.Model (positivePi r X x) r W :=
    ⟨i a,v,inferInstance,(MulEquiv.ofBijective _ (bg r)).trans e,fun j hj => by
      let := van j hj
      exact (bg j).1.subsingleton⟩
  exact ⟨pc,van,e,W,t,c,M,G,w,fun _ => rfl⟩

private lemma strict [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B]
    [PathConnectedSpace E] (p : C(E,B)) (hp : C1_5.Spec.IsSerreFibration p)
    (e : E) (r : ℕ) (hi : Truncated e (r+1)) (hb : Truncated (p e) r)
    (lo : ∀ j, j < r → Bijective (higherInduced j (proj p e))) :
    PathConnectedSpace (F p e) ∧
    (∀ j, j ≠ r → Subsingleton (positivePi j (F p e) (pt p e))) ∧
    Nonempty (positivePi r (F p e) (pt p e) ≃* positivePi r E e) := by
  obtain ⟨L,_,_,_,_,_,d,i,k,l,m,_⟩ := C1_8.sequence p hp e
  have sur (j) : Surjective (higherInduced j (proj p e)) := by
    by_cases h : j < r
    · exact (lo j h).2
    let := hb j (by omega)
    exact fun _ => ⟨1,Subsingleton.elim _ _⟩
  have inj (j) : Injective (higherInduced j (incl (pt p e))) := by
    apply (injective_iff_map_eq_one _).mpr
    intro a ha
    obtain ⟨b,rfl⟩ := (d j a).mpr ha
    exact (k j b).mp (sur (j+1) b)
  refine ⟨pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨ZerothHomotopy.mk (pt p e)⟩,?_⟩,?_,?_⟩
  · have all (a : PathComponents (F p e)) : a = ZerothHomotopy.mk (pt p e) := by
      obtain ⟨b,rfl⟩ := (m a).mpr (Subsingleton.elim _ _)
      exact (l b).mp (sur 0 b)
    exact ⟨fun a b => (all a).trans (all b).symm⟩
  · intro j hj
    rcases lt_or_gt_of_ne hj with h|h
    · have zero (a : positivePi j (F p e) (pt p e)) :
          higherInduced j (proj p e) (higherInduced j (incl (pt p e)) a) = 1 :=
        (i j _).mp ⟨a,rfl⟩
      exact ⟨fun a b => inj j ((lo j h).1 ((zero a).trans (zero b).symm))⟩
    · let : Subsingleton (HigherPi (j+1) E (pt p e).val) := hi j (by omega)
      exact (inj j).subsingleton
  · let := hb r (by omega)
    exact ⟨MulEquiv.ofBijective _ ⟨inj r,fun a => (i r a).mpr (Subsingleton.elim _ _)⟩⟩

/-- Restrict the lifting property to small cubes by changing universe. -/
private lemma serre [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B]
    (p : C(E,B)) (h : C1_5.Spec.IsHurewiczFibration.{u,u,u} p) :
    C1_5.Spec.IsSerreFibration p := by
  intro m H f hf
  let A := Fin m → I
  let D := ULift.{u} A
  let down : C(kProd D I,kProd A I) :=
    ⟨fun z => forgetK.symm ((forgetK z).1.down,(forgetK z).2),
      (HCGMaps.product A I).comp ((continuous_uliftDown.comp
        HCGMaps.forgetContinuous.fst).prodMk HCGMaps.forgetContinuous.snd)⟩
  let up : C(kProd A I,kProd D I) :=
    ⟨fun z => forgetK.symm (ULift.up (forgetK z).1,(forgetK z).2),
      (HCGMaps.product D I).comp ((continuous_uliftUp.comp
        HCGMaps.forgetContinuous.fst).prodMk HCGMaps.forgetContinuous.snd)⟩
  obtain ⟨L,h0,h1⟩ := h D (H.comp down) (f.comp ⟨ULift.down,continuous_uliftDown⟩)
    (fun y => hf y.down)
  exact ⟨L.comp up,fun y => h0 (ULift.up y),fun y t => h1 (ULift.up y) t⟩

private lemma replacement [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B]
    (q : C(E,B)) : ∃ hc : Continuous (constantPath q),
      weakEquivalence ⟨constantPath q,hc⟩ := by
  obtain ⟨hc,hs,_,H,h0,h1,_⟩ := HPathFib.shrink q
  refine ⟨hc,HWeakLaws.ofHomotopyInverse ?_⟩
  refine ⟨⟨_,hs⟩,.refl _,?_⟩
  exact ⟨{ toFun := fun p => H (forgetK.symm (p.2,p.1))
           continuous_toFun := H.continuous.comp
             ((HCGMaps.product (mappingPath q) I).comp continuous_swap)
           map_zero_left := h0
           map_one_left := h1 }⟩

private lemma cancel (i : C(X,E)) (q : C(E,B)) (x : X) (j : ℕ)
    (hi : Bijective (higherInduced j (proj i x)))
    (hc : Bijective (higherInduced j (proj (q.comp i) x))) :
    Bijective (higherInduced j (proj q (i x))) := by
  change Bijective (higherInduced j ((proj q (i x)).comp (proj i x))) at hc
  rw [higherInduced_comp, MonoidHom.coe_comp] at hc
  exact (hi.of_comp_iff _).mp hc

private lemma onFiber [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B]
    [PathConnectedSpace E] (q : C(E,B)) (a : E) (x : X) (r : ℕ)
    (label : positivePi r E a ≃* positivePi r X x)
    (hi : Truncated a (r+1)) (hb : Truncated (q a) r)
    (lo : ∀ j, j < r → Bijective (higherInduced j (proj q a))) :
    Spec.fiberType (F := hofib q (q a)) (forgetK.symm ⟨constantPath q a,rfl⟩) x r := by
  obtain ⟨hc,w⟩ := replacement q
  let c : C(E,mappingPath q) := ⟨_,hc⟩
  obtain ⟨_,hp,hur⟩ := HPathFib.endpoint q
  let p : C(mappingPath q,B) := ⟨_,hp⟩
  let e := c a
  have pc : PathConnectedSpace (mappingPath q) := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk e⟩,w.1.surjective.subsingleton⟩
  have tr : Truncated e (r+1) := by
    intro j hj
    let := hi j hj
    exact (w.2 j a).2.subsingleton
  obtain ⟨paths,van,⟨iso⟩⟩ := strict p (serre p hur) e r tr hb
    (fun j hj => cancel c p a j (w.2 j a) (lo j hj))
  obtain ⟨_,wk⟩ := HCGMaps.weak (F p e)
  let z : K (F p e) := forgetK.symm (pt p e)
  have pk : PathConnectedSpace (K (F p e)) := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk z⟩,wk.1.injective.subsingleton⟩
  refine approximate z x r pk ?_ ((MulEquiv.ofBijective _ (wk.2 r z)).trans
    (iso.trans ((MulEquiv.ofBijective _ (w.2 r a)).symm.trans label)))
  intro j hj
  exact ⟨fun a b => (wk.2 j z).1 ((van j hj).elim _ _)⟩

theorem postnikov_conditional : Spec.postnikov.{u} := by
  intro X _ _ _ x hx
  obtain ⟨P,q,h⟩ := HTrunc.tower X x hx 0 (.inl rfl)
  refine ⟨P,q,fun r => ⟨(h r).1,(h r).2,?_⟩⟩
  let := C1_6.cwGenerated (P (r+1)).space
  let := C1_6.cwGenerated (P r).space
  apply onFiber (q r) ((P (r+1)).i x) x r
    (MulEquiv.ofBijective _ ((P (r+1)).low r le_rfl)).symm (P (r+1)).high
  · change Truncated (((q r).comp (P (r+1)).i) x) r
    rw [(h r).2]
    exact (P r).high
  · intro j hj
    apply cancel (P (r+1)).i (q r) x j ((P (r+1)).low j (by omega))
    rw [(h r).2]
    exact (P r).low j hj

end JointTopology.Homotopy.C3_11

universe v8_closure_4fab7b78a20eb5dc_u0
theorem _root_.«JointTopology».«Homotopy».«C3_11».«postnikov» : _root_.«JointTopology».«Homotopy».«C3_11».«Spec».«postnikov».{v8_closure_4fab7b78a20eb5dc_u0} :=
  @_root_.«JointTopology».«Homotopy».«C3_11».«postnikov_conditional».{v8_closure_4fab7b78a20eb5dc_u0}
