import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCoverFiber
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCoverClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
namespace JointTopology.Bundles.BCoverFiber
open P202.Cellular P202Specs.Topology P202.Topology Function
open JointTopology.Homotopy HPi.Spec HCG HReplacements HUniversal.Spec C3_6.Spec
open BCoverClass.Spec
open scoped unitInterval
open private moveBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y T : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
  {x : X} {y : Y} {t : T}

lemma bij (f : PointedMap X Y x y) (hf : weakEquivalence f.map) (n : ℕ) :
    Bijective (induced n f) := by
  obtain ⟨g,rfl⟩ := f
  exact hf.2 n x

lemma pc (x : X) (h : Subsingleton (PathComponents X)) : PathConnectedSpace X :=
  ⟨⟨x⟩,fun a b => (higherComponents.{u,u}.1 X a b).mp (h.elim _ _)⟩

lemma pathOfWeak [PathConnectedSpace Y] (f : PointedMap X Y x y)
    (hf : weakEquivalence f.map) : PathConnectedSpace X := by
  have := BCoverClass.components (X := Y)
  exact pc x hf.1.injective.subsingleton

lemma weakAt [PathConnectedSpace X] (f : PointedMap X Y x y)
    (h : Subsingleton (PathComponents Y)) (hb : ∀ n, Bijective (induced n f)) :
    weakEquivalence f.map := by
  obtain ⟨g,rfl⟩ := f
  have := BCoverClass.components (X := X)
  refine ⟨⟨fun _ _ _ => Subsingleton.elim _ _,fun a => ⟨ZerothHomotopy.mk x,h.elim _ _⟩⟩,?_⟩
  intro n z
  obtain ⟨d⟩ := PathConnectedSpace.joined x z
  exact moveBij g n d (hb n)

lemma compPi (n : ℕ) (f : PointedMap X Y x y) (g : PointedMap Y T y t) (a) :
    induced n (g.comp f) a = induced n g (induced n f a) :=
  DFunLike.congr_fun (higherInduced_comp n f g) a

/-- The Hurewicz lifting property here is stated in the ambient universe.
Lift the test cube to that universe and restrict the resulting lift back. -/
lemma serre [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y] (p : C(X,Y))
    (hp : JointTopology.Homotopy.C1_5.IsHurewiczFibration.{u,u,u} p) : JointTopology.Homotopy.C1_5.IsSerreFibration p := by
  intro m h f hf
  let D := Fin m → I
  let U := ULift.{u} D
  let d : C(kProd U I,kProd D I) :=
    ⟨fun z => forgetK.symm ((forgetK z).1.down,(forgetK z).2),
      (HCGMaps.product D I).comp ((continuous_uliftDown.comp continuous_forgetK.fst).prodMk
        continuous_forgetK.snd)⟩
  let a : C(kProd D I,kProd U I) :=
    ⟨fun z => forgetK.symm (ULift.up (forgetK z).1,(forgetK z).2),
      (HCGMaps.product U I).comp ((continuous_uliftUp.comp continuous_forgetK.fst).prodMk
        continuous_forgetK.snd)⟩
  obtain ⟨H,h0,h1⟩ := hp U (h.comp d) (f.comp ⟨_,continuous_uliftDown⟩) (fun z => hf z.down)
  exact ⟨H.comp a,fun z => h0 (ULift.up z),fun z => h1 (ULift.up z)⟩

section
open JointTopology.Homotopy.C1_8.Spec JointTopology.Homotopy.C1_4.Spec
variable [CompactlyGeneratedSpace Y] [CompactlyGeneratedSpace T]

/-- Exactness makes the inclusion injective in every positive degree.
At π₁ this uses surjectivity on π₂. The last pointed-set terms give
connectedness because the target has trivial π₁. -/
lemma fiberWeak [PathConnectedSpace X] [PathConnectedSpace Y]
    (p : C(Y,T)) (hp : JointTopology.Homotopy.C1_5.IsSerreFibration p) (e : Y)
    (c : PointedMap X (JointTopology.Homotopy.C1_8.Spec.F p e) x (pt p e))
    (sur : Surjective (induced 1 (proj p e)))
    (van : ∀ j, j ≠ 1 → Subsingleton (positivePi j T (p e)))
    (inj : ∀ n, Injective (induced n ((incl (pt p e)).comp c)))
    (exactness : ∀ n a, induced n (proj p e) a = 1 →
      ∃ z, induced n ((incl (pt p e)).comp c) z = a) :
    weakEquivalence c.map := by
  obtain ⟨L,_,_,_,_,_,d,i,b,_,last,_⟩ := JointTopology.Homotopy.C1_8.sequence p hp e
  have := BCoverClass.components (X := Y)
  apply weakAt c
  · have aux (a : PathComponents (JointTopology.Homotopy.C1_8.Spec.F p e)) : lastMap p e L 1 = a := by
      obtain ⟨z,rfl⟩ := (last a).mpr (Subsingleton.elim _ _)
      rw [(van 0 (by decide)).elim z 1]
    exact ⟨fun a b => (aux a).symm.trans (aux b)⟩
  intro n
  have dz (a) : delta p e L n a = 1 := by
    apply (b n a).mp
    cases n with
    | zero => exact sur a
    | succ m => exact ⟨1,(van (m+2) (by omega)).elim _ _⟩
  have mono : Injective (induced n (incl (pt p e))) := by
    apply (injective_iff_map_eq_one _).mpr
    intro a ha
    obtain ⟨z,rfl⟩ := (d n a).mpr ha
    exact dz z
  constructor
  · intro a b hab
    apply inj n
    rw [compPi,compPi,hab]
  · intro a
    obtain ⟨z,hz⟩ := exactness n _ ((i n _).mp ⟨a,rfl⟩)
    exact ⟨z,mono ((compPi n c _ z).symm.trans hz)⟩
end

section
open JointTopology.Homotopy.C1_8.Spec JointTopology.Homotopy.C1_4.Spec
variable {Z : Type u} [TopologicalSpace Z] [CompactlyGeneratedSpace Z]
  [CompactlyGeneratedSpace T] [PathConnectedSpace X] [PathConnectedSpace Y]

/-- Transport the kernel calculation across the mapping-path retraction. -/
lemma transfer (p : C(Z,T)) (hp : JointTopology.Homotopy.C1_5.IsSerreFibration p) (e : Z)
    (j : PointedMap Y Z y e) (s : PointedMap Z Y e y) (hs : weakEquivalence s.map)
    (sj : s.map.comp j.map = ContinuousMap.id Y)
    (c : PointedMap X (JointTopology.Homotopy.C1_8.Spec.F p e) x (pt p e))
    (k : PointedMap X Y x y) (f : PointedMap Y T y (p e))
    (ck : s.map.comp ((incl (pt p e)).map.comp c.map) = k.map)
    (jf : p.comp j.map = f.map)
    (sur : Surjective (induced 1 f))
    (van : ∀ n, n ≠ 1 → Subsingleton (positivePi n T (p e)))
    (inj : ∀ n, Injective (induced n k))
    (ex : ∀ n a, induced n f a = 1 → ∃ b, induced n k b = a) :
    weakEquivalence c.map := by
  let := pathOfWeak s hs
  have eq {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {a : A} {b : B}
      (g h : PointedMap A B a b) (he : g.map = h.map) : g = h := by
    obtain ⟨g,hg⟩ := g
    obtain ⟨h,hh⟩ := h
    change g = h at he
    subst h
    rfl
  have hj := eq (s.comp j) (.id y) sj
  have hc := eq (s.comp ((incl (pt p e)).comp c)) k ck
  have hf := eq ((proj p e).comp j) f jf
  have ckPi (n) (a) : induced n k a = induced n s (induced n ((incl (pt p e)).comp c) a) := by
    rw [← hc]
    exact compPi n ((incl (pt p e)).comp c) s a
  refine fiberWeak p hp e c ?_ van ?_ ?_
  · intro a
    obtain ⟨b,rfl⟩ := sur a
    rw [← hf]
    exact ⟨induced 1 j b,(compPi 1 j _ b).symm⟩
  · intro n a b h
    apply inj n
    rw [ckPi,ckPi,h]
  · intro n a ha
    have ja : induced n j (induced n s a) = a := by
      apply (bij s hs n).injective
      rw [← compPi,hj]
      exact DFunLike.congr_fun (higherInduced_id n y) _
    have hz : induced n f (induced n s a) = 1 := by
      rw [← hf,compPi,ja,ha]
    obtain ⟨b,hb⟩ := ex n _ hz
    refine ⟨b,(bij s hs n).injective ?_⟩
    exact (ckPi n b).symm.trans hb

end

lemma testLifts (k : C(X,Y)) (f : C(Y,T)) (t : T) (c : C(X,hofib f t))
    (r : C(hofib f t,Y)) (hr : ∀ z, r z = pathSource f (forgetK z).val)
    (h : r.comp c = k) (hc : weakEquivalence c) : Spec.comparison k f t := by
  refine ⟨c,r,hr,h,hc,?_⟩
  subst k
  intro A _ _ g
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨c.comp a,ha⟩
  · rintro ⟨b,hb⟩
    obtain ⟨F,hF,eq⟩ := HWeakLift.free c hc A
    obtain ⟨z,hz⟩ := hF.surjective (Quotient.mk (HWeakLift.Spec.freeSetoid A _) b)
    obtain ⟨a,rfl⟩ := Quotient.exists_rep z
    rw [eq] at hz
    have ha : (c.comp a).Homotopic b := Quotient.exact hz
    exact ⟨a,hb.trans ((ContinuousMap.Homotopic.refl r).comp ha.symm)⟩

/-- Use the nullhomotopy itself as the path coordinate. The LES uses
the ordinary subspace fiber, so we pass to its k-generation at the end. -/
lemma compare [CWStructure X] [CWStructure Y] [CWStructure T]
    [PathConnectedSpace X] [PathConnectedSpace Y]
    (k : PointedMap X Y x y) (f : PointedMap Y T y t)
    (null : (f.map.comp k.map).HomotopicRel (ContinuousMap.const X t) {x})
    (sur : Surjective (induced 1 f))
    (van : ∀ n, n ≠ 1 → Subsingleton (positivePi n T t))
    (inj : ∀ n, Injective (induced n k))
    (ex : ∀ n a, induced n f a = 1 → ∃ b, induced n k b = a) :
    Spec.comparison k.map f.map t := by
  obtain ⟨g,rfl⟩ := f
  let := JointTopology.Homotopy.C1_6.cwGenerated X
  let := JointTopology.Homotopy.C1_6.cwGenerated Y
  let := JointTopology.Homotopy.C1_6.cwGenerated T
  obtain ⟨_,hp,hfib⟩ := HPathFib.endpoint g
  obtain ⟨hj,hs,sj,H,h0,h1,_⟩ := HPathFib.shrink g
  let p : C(mappingPath g,T) := ⟨_,hp⟩
  let e := constantPath g y
  let j : PointedMap Y (mappingPath g) y e := ⟨⟨_,hj⟩,rfl⟩
  let s : PointedMap (mappingPath g) Y e y := ⟨⟨_,hs⟩,rfl⟩
  have ws : weakEquivalence s.map :=
    weakHomotopyEquivalence_of_deformation s.map j.map sj
      (ContinuousMap.Homotopy.symm
        { toFun := fun z => H (forgetK.symm (z.2,z.1))
          continuous_toFun := H.continuous.comp ((HCGMaps.product (mappingPath g) I).comp continuous_swap)
          map_zero_left := h0
          map_one_left := h1 })
  obtain ⟨N⟩ := null
  let a : C(X,pathSpace T) :=
    ⟨fun z => forgetK.symm ⟨fun u => N (u,z),N.continuous.comp
      (continuous_id.prodMk continuous_const)⟩,
      (HCGMaps.paths _).mpr (N.continuous.comp continuous_swap)⟩
  let d : C(X,mappingPath g) :=
    ⟨fun z => forgetK.symm ⟨(k.map z,a z),N.apply_zero z⟩,
      continuous_toK (Continuous.subtype_mk (k.map.continuous.prodMk a.continuous) _)⟩
  have de : d x = e := by
    refine forgetK.injective (Subtype.ext (Prod.ext k.point (forgetK.injective
      (ContinuousMap.ext fun u => ?_))))
    exact N.eq_snd u (Set.mem_singleton x)
  let c : PointedMap X (JointTopology.Homotopy.C1_8.Spec.F p e) x (JointTopology.Homotopy.C1_8.Spec.pt p e) :=
    ⟨⟨fun z => ⟨d z,N.apply_one z⟩,d.continuous.subtype_mk _⟩,Subtype.ext de⟩
  have wc := transfer p (serre p hfib) e j s ws rfl c k ⟨g,rfl⟩ rfl rfl sur van inj ex
  let l : C(X,hofib g (g y)) := ⟨_,continuous_toK c.map.continuous⟩
  obtain ⟨hforget,wforget⟩ := HCGMaps.weak (JointTopology.Homotopy.C1_8.Spec.F p e)
  exact testLifts k.map g (g y) l (HFiberWeak.src g (g y)) (fun _ => rfl) rfl
    (weakHomotopyEquivalence_of_comp l ⟨_,hforget⟩ wforget wc)

/-- Identify the induced map in degree two using naturality of evaluation,
then transport the image and injectivity statements across CW approximations. -/
lemma diagramGroups {W V : Type u} [TopologicalSpace W] [TopologicalSpace V]
    [CWStructure W] [CWStructure V] {w : W} {v : V}
    [PathConnectedSpace X] [PathConnectedSpace Y] [CWStructure T]
    (q : PointedMap X Y x y) (i : PointedMap W X w x) (j : PointedMap V Y v y)
    (k : PointedMap W V w v) (wi : weakEquivalence i.map) (wj : weakEquivalence j.map)
    (sq : (q.map.comp i.map).HomotopicRel (j.map.comp k.map) {w})
    (h : Hure.{u}) (hn : natural h) (a : cohom F.{u} 1 y)
    (M : Model F.{u} 1 T) (b : cohom F.{u} 1 M.point) (f : PointedMap V T v M.point)
    (hb : realizes h M b) (hf : pull f b = pull j a)
    (null : (f.map.comp k.map).HomotopicRel (ContinuousMap.const W M.point) {w})
    (sur : Surjective (value h y a))
    (inj : ∀ n, Injective (induced n q))
    (ex : ∀ n (z : positivePi n Y y),
      (∀ e : n = 1, value h y a (e ▸ z) = 0) → ∃ l, induced n q l = z) :
    Spec.comparison k.map f.map M.point := by
  let := pathOfWeak i wi
  let := pathOfWeak j wj
  obtain ⟨_,_,hr⟩ := C3_6.representability.{u}
  have := (hr F.{u} 1 T M).1
  have ev (z) : (M.label (induced 1 f z)).toAdd = value h y a (induced 1 j z) := by
    rw [← hn V Y v y j a z,← hf,hn V T v M.point f b z]
    exact (hb _).symm
  have comm (n) (z) : induced n q (induced n i z) = induced n j (induced n k z) := by
    rw [← compPi,← compPi]
    exact DFunLike.congr_fun (higherBasedHomotopy n W Y w y (q.comp i) (j.comp k) sq) z
  refine compare k f null ?_ M.vanishes ?_ ?_
  · intro z
    obtain ⟨l,hl⟩ := sur (M.label z).toAdd
    obtain ⟨u,rfl⟩ := (bij j wj 1).surjective l
    exact ⟨u,M.label.injective ((ev u).trans hl)⟩
  · intro n z z' he
    apply (bij i wi n).injective
    apply inj n
    rw [comm,comm,he]
  · intro n z he
    have hz : ∀ e : n = 1, value h y a (e ▸ induced n j z) = 0 := by
      rintro rfl
      rw [← ev,he,map_one]
      rfl
    obtain ⟨l,hl⟩ := ex n _ hz
    obtain ⟨u,rfl⟩ := (bij i wi n).surjective l
    exact ⟨u,(bij j wj n).injective ((comm n u).symm.trans hl)⟩

theorem coverFiber : Spec.result.{u} := by
  intro m n E G _ _ _ _ _ _ S R LS LR p hp hcard e
  obtain ⟨P,Q,D,L,q,χ,h,cP,cQ,a,hP,aP,hQ,aQ,hq,lP,lQ,hL,hs,hk,hn,hnat,he,ha,hz,
    W,V,_,_,_,_,w,v,i,j,k,hw,hv,wi,wj,sq,T,_,_,M,b,f,hb,hr,hf,null⟩ :=
    BCoverClass.coverClass E G S R LS LR p hp hcard e
  refine ⟨P,Q,D,L,q,χ,h,cP,cQ,a,hP,aP,hQ,aQ,hq,lP,lQ,hL,hs,hk,hn,hnat,he,ha,hz,
    W,V,_,_,_,_,w,v,i,j,k,hw,hv,wi,wj,sq,T,_,_,M,b,f,hb,hr,hf,null,?_⟩
  have nat (z) : oneEquiv (1 : G) (L.high 0 (induced 1 q z)) =
      (pointed p).induced (oneEquiv (1 : E) (D.high 0 z)) := by
    rw [(hL 0).2.2]
    exact higherPiOneNaturality E G 1 1 (pointed p) _
  apply diagramGroups q i j k wi wj sq h hnat a M b f hb hf null
  · intro z
    obtain ⟨l,hl⟩ := hs (Multiplicative.ofAdd z.down)
    obtain ⟨u,rfl⟩ := (oneEquiv (1 : G)).surjective l
    obtain ⟨d,rfl⟩ := (hL 0).2.1.surjective u
    exact ⟨d,(he d).trans (by rw [hl]; rfl)⟩
  · rintro (_|_|r) z z' eq
    · exact (lP _).elim _ _
    · apply (hL 0).1.injective
      apply (oneEquiv (1 : E)).injective
      apply BHigherCover.injective E G 1 1 (pointed p) hp
      rw [← nat,← nat,eq]
    · apply (hL (r+1)).1.injective
      apply (BHigherCover.higher (pointed p) hp r).injective
      rw [← (hL (r+1)).2.2,← (hL (r+1)).2.2,eq]
  · rintro (_|_|r) z hz'
    · exact ⟨1,(lQ _).elim _ _⟩
    · have h0 := hz' rfl
      rw [he] at h0
      have mem : oneEquiv (1 : G) (L.high 0 z) ∈ χ.ker :=
        MonoidHom.mem_ker.mpr (congrArg ULift.down h0)
      rw [hk] at mem
      obtain ⟨l,hl⟩ := mem
      obtain ⟨u,rfl⟩ := (oneEquiv (1 : E)).surjective l
      obtain ⟨d,rfl⟩ := (hL 0).1.surjective u
      exact ⟨d,(hL 0).2.1.injective ((oneEquiv (1 : G)).injective ((nat d).trans hl))⟩
    · obtain ⟨l,hl⟩ := (BHigherCover.higher (pointed p) hp r).surjective (L.high (r+1) z)
      obtain ⟨d,rfl⟩ := (hL (r+1)).1.surjective l
      exact ⟨d,(hL (r+1)).2.1.injective (((hL (r+1)).2.2 d).trans hl)⟩

end JointTopology.Bundles.BCoverFiber
