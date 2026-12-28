import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObReturn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObCo
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover

noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObReturn
open P202.Cellular P202Specs.Topology SubgroupCover HCG HCGMaps HTransport.Spec C1_5.Spec
open HObCo.Spec HObChange.Spec Spec
open private shrink from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObCo
local notation "Fib" => HTransport.Spec.Fiber
local notation "ctr" => HObCo.Spec.center
set_option backward.isDefEq.respectTransparency false
variable {X : Type w} [TopologicalSpace X]
  {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {f : C(X,B)} {p : C(E,B)} {b x : X} {m r : ℕ}

section
variable {Z : Type} [TopologicalSpace Z] {a : C(Z,B)} {D : C(Z × I,B)}
private abbrev Pull (p : C(E,B)) (a : C(Z,B)) := K {q : E × Z // p q.1 = a q.2}
private structure Track (p : C(E,B)) (a : C(Z,B)) (D : C(Z × I,B)) where
  H : C(Pull p a × I,E)
  start : ∀ q, H (q,0) = (forgetK q).val.1
  over : ∀ q t, p (H (q,t)) = D ((forgetK q).val.2,t)

private lemma track [HCG.Spec.Generated E] [HCG.Spec.Generated B]
    (hp : IsHurewiczFibration.{u,v,u} p) (h : ∀ z, D (z,0) = a z) :
    Nonempty (Track p a D) := by
  let T := Pull p a
  let e : C(T,E) := ⟨fun z => (forgetK z).val.1,(continuous_subtype_val.comp forgetContinuous).fst⟩
  let x : C(T,Z) := ⟨fun z => (forgetK z).val.2,(continuous_subtype_val.comp forgetContinuous).snd⟩
  let d : C(T × I,B) := ⟨fun z => D (x z.1,z.2),by fun_prop⟩
  have init (z : T) : p (e z) = d (z,0) := (forgetK z).property.trans (h _).symm
  obtain ⟨R,h0,hR⟩ := hp T ⟨_,d.continuous.comp forgetContinuous⟩ e init
  exact ⟨⟨⟨_,R.continuous.comp (product T I)⟩,h0,hR⟩⟩

private def run (T : Track p a D) (z : Z) (e : E) (h : p e = a z) (t : I) :=
  T.H (forgetK.symm ⟨(e,z),h⟩,t)

private lemma start (T : Track p a D) (z : Z) (e : E) (h : p e = a z) :
    run T z e h 0 = e := T.start _
private lemma over (T : Track p a D) (z : Z) (e : E) (h : p e = a z) (t : I) :
    p (run T z e h t) = D (z,t) := T.over _ _

private lemma cont {W : Type w} [TopologicalSpace W] [UCompactlyGeneratedSpace.{u} W]
    (T : Track p a D) {z : W → Z} {e : W → E} {t : W → I}
    (hz : Continuous z) (he : Continuous e) (ht : Continuous t) (h : ∀ i, p (e i) = a (z i)) :
    Continuous fun i => run T (z i) (e i) (h i) (t i) :=
  T.H.continuous.comp ((liftContinuous ((he.prodMk hz).subtype_mk h)).prodMk ht)

private lemma along (T : Track p a D) (z : Z) {y : B} (γ : Path (a z) y)
    (hγ : ∀ t, D (z,t) = γ t) :
    ∃ k, Along p γ k ∧ ∀ i, val (k i) = run T z (val i) (forgetK i).property 1 := by
  let := generatedProduct (Fib p (a z)) I
  let L : C(Fib p (a z) × I,E) := ⟨fun i => run T z (val i.1) (forgetK i.1).property i.2,
    cont T continuous_const ((continuous_subtype_val.comp forgetContinuous).comp continuous_fst)
      continuous_snd (fun i => (forgetK i.1).property)⟩
  have h (i t) : p (L (i,t)) = γ t := (over T z _ (forgetK i).property t).trans (hγ t)
  have h1 (i) : p (L (i,1)) = y := (h i 1).trans γ.target
  exact ⟨⟨fun i => forgetK.symm ⟨_,h1 i⟩,
    liftContinuous ((L.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk h1)⟩,
    ⟨L,fun i => start T z _ (forgetK i).property,h,fun _ => rfl⟩,fun _ => rfl⟩
end

private lemma pathLaw [CWStructure X] [ConnectedSpace X] {y : X}
    (g : PathClass b x) (α : PathClass b y) (γ : Path y x)
    (δ : Path (mkClass ⊥ α) (mkClass ⊥ g)) (hδ : ∀ t, endpoint ⊥ (δ t) = γ t) :
    α.trans (Path.Homotopic.Quotient.mk γ) = g := by
  obtain ⟨hl,_,hs⟩ := HCellCover.localConditions X
  obtain ⟨a,rfl⟩ := Path.Homotopic.Quotient.mk_surjective α
  have pref := P202.Topology.SubgroupCoverConstruction.prefixLift X hs b
  obtain ⟨h,h0,h1,he⟩ := pref y ⊥ a
  let A : Path (SubgroupCover.basepoint (b := b) ⊥)
      (mkClass ⊥ (Path.Homotopic.Quotient.mk a)) := ⟨⟨_,h⟩,h0,h1⟩
  obtain ⟨k,k0,k1,ke⟩ := pref x ⊥ (a.trans γ)
  have eq : (A.trans δ).toContinuousMap = ⟨_,k⟩ := by
    apply (HCover.pathLifting _ X (endpoint ⊥) (HCellCover.deckOrbit b).1
      (a.trans γ).toContinuousMap (SubgroupCover.basepoint ⊥) (by exact (a.trans γ).source.symm)).unique
    · refine ⟨fun t => ?_,(A.trans δ).source⟩
      change endpoint ⊥ ((A.trans δ) t) = (a.trans γ) t
      rw [Path.trans_apply,Path.trans_apply]
      split_ifs
      · exact he _
      · exact hδ _
    · exact ⟨ke,k0⟩
  exact HCover.class_injective (k1.symm.trans ((DFunLike.congr_fun eq 1).symm.trans
    (A.trans δ).target))

private lemma compare (L : System f p r) (g : PathClass b x) (a : Fib p (f b)) (v : M r a)
    (Q : Orientation (r+2)) {k l : C(↥(Sphere (r+3)),Fib p (f x))}
    {y : Fib p (f x)} (i : CubeMap (r+2) y) (hi : i.val = k.comp Q.q)
    (hv : L.T g a y v = Additive.ofMul (cubeClass i)) (h : k.Homotopic l) :
    L.T g a (l Q.pole) v = Additive.ofMul (cubeClass
      (⟨l.comp Q.q,fun t ht => congrArg l ((Q.boundary t).2 ht)⟩ : CubeMap (r+2) (l Q.pole))) := by
  obtain ⟨H⟩ := h
  have hy : k Q.pole = y := by
    let t : UnitCube (r+2) := fun _ => 0
    have ht : t ∈ CubeBoundary (r+2) := ⟨0,Or.inl rfl⟩
    rw [← (Q.boundary t).2 ht]
    exact (DFunLike.congr_fun hi t).symm.trans (i.property t ht)
  subst y
  let d : Path (k Q.pole) (l Q.pole) :=
    ⟨⟨fun t => H (t,Q.pole),by fun_prop⟩,H.apply_zero _,H.apply_one _⟩
  have ha : Along p ((Path.refl x).map f.continuous) (ContinuousMap.id _) :=
    ⟨⟨fun z => val z.1,(continuous_subtype_val.comp forgetContinuous).comp continuous_fst⟩,
      fun _ => rfl,fun z _ => (forgetK z).property,fun _ => rfl⟩
  rw [← Path.Homotopic.Quotient.trans_refl g,L.comp g _ a (k Q.pole),
    AddEquiv.trans_apply,hv]
  apply L.computes (Path.refl x) _ ha _ _ d i
  refine ⟨{ toHomotopy := {
    toFun := fun z => H (z.1,Q.q z.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun t => (H.apply_zero _).trans (DFunLike.congr_fun hi t).symm
    map_one_left := fun t => H.apply_one _ }
            boundary := ?_ }⟩
  intro t z hz
  change H (t,Q.q z) = H (t,Q.pole)
  rw [(Q.boundary z).2 hz]

private lemma hom {y : B} {k l : C(↥(Sphere m),Fib p y)}
    (H : C(↥(Sphere m) × I,E)) (h : ∀ z, p (H z) = y)
    (h0 : ∀ z, H (z,0) = val (k z)) (h1 : ∀ z, H (z,1) = val (l z)) :
    k.Homotopic l := by
  let := raiseProbes.{0,u} (↥(Sphere m) × I)
  let M : C(↥(Sphere m) × I,Fib p y) :=
    ⟨fun z => forgetK.symm ⟨_,h z⟩,liftContinuous (H.continuous.subtype_mk h)⟩
  exact ⟨⟨⟨fun z => M (z.2,z.1),by fun_prop⟩,
    fun z => forgetK.injective (Subtype.ext (h0 z)),
    fun z => forgetK.injective (Subtype.ext (h1 z))⟩⟩

private lemma d0 (z : Disk m) : shrink m (z,0) = z := by ext1; simp [shrink]
private lemma d1 (z : Disk m) : shrink m (z,1) = ctr m := by ext1; simp [shrink,HObCo.Spec.center]
private lemma dc (t : I) : shrink m (ctr m,t) = ctr m := by ext1; simp [shrink,HObCo.Spec.center]
private lemma cb : Continuous (boundaryInclusion m) := continuous_subtype_val.subtype_mk _

private abbrev Radial (p : C(E,B)) (a : C(Disk m,B)) := Track p a (a.comp (shrink m))

private lemma radial_over {a : C(Disk m,B)} (T : Radial p a)
    (z : Disk m) (e : E) (h : p e = a z) :
    p (run T z e h 1) = a (ctr m) := (over T z e h 1).trans (congrArg a (d1 z))

private lemma run_eq {Z : Type} [TopologicalSpace Z] {a : C(Z,B)} {D : C(Z × I,B)}
    (T : Track p a D) {z z' : Z} {e e' : E} {h : p e = a z} {h' : p e' = a z'}
    {t : I} (hz : z = z') (he : e = e') : run T z e h t = run T z' e' h' t := by
  subst z'; subst e'; rfl

private lemma disk_hom {a : C(Disk m,B)} (T : Radial p a)
    {s : C(↥(Sphere m),E)} {k l : C(↥(Sphere m),Fib p (a (ctr m)))}
    (h : Transported a s k) (hs : ∀ z, p (s z) = a (boundaryInclusion m z))
    (hl : ∀ z, val (l z) = run T _ _ (hs z) 1) : k.Homotopic l := by
  obtain ⟨D,H,D0,D1,H0,H1,hH⟩ := h
  let := raiseProbes.{0,u} (↥(Sphere m) × I)
  let := raiseProbes.{0,u} ↥(Sphere m)
  have hk (z) : p (val (k z)) = a (ctr m) := (forgetK (k z)).property
  have ck : Continuous fun z => val (k z) :=
    (continuous_subtype_val.comp forgetContinuous).comp k.continuous
  let j : C(↥(Sphere m),Fib p (a (ctr m))) :=
    ⟨fun z => forgetK.symm ⟨_,radial_over T _ _ (hk z)⟩,
      liftContinuous ((cont T continuous_const ck continuous_const hk).subtype_mk
        (fun z => radial_over T _ _ (hk z)))⟩
  apply ContinuousMap.Homotopic.trans (g := j)
  · exact hom ⟨fun z => run T _ _ (hk z.1) z.2,
      cont T continuous_const (ck.comp continuous_fst) continuous_snd (fun z => hk z.1)⟩
      (fun z => (over T _ _ (hk z.1) z.2).trans (congrArg a (dc z.2)))
      (fun z => start T _ _ (hk z)) (fun _ => rfl)
  · apply ContinuousMap.Homotopic.symm
    refine hom ⟨fun z => run T _ _ (hH z.1 z.2) 1,
      cont T (D.continuous.comp ((cb.comp continuous_fst).prodMk continuous_snd))
        H.continuous continuous_const (fun z => hH z.1 z.2)⟩
      (fun z => radial_over T _ _ (hH z.1 z.2)) ?_ ?_
    · intro z
      rw [hl]
      exact run_eq T (D0 _) (H0 z)
    · intro z
      exact run_eq T (D1 _) (H1 z)

section
variable {a : C(Disk m,B)} {U : C(↥(Sphere m) × I,B)}
private def back (U : C(↥(Sphere m) × I,B)) : C((↥(Sphere m) × I) × I,B) :=
  ⟨fun z => U (z.1.1,z.1.2 * σ z.2),by fun_prop⟩

private def radial (T : Radial p a) (z : ↥(Sphere m)) (e : E)
    (h : p e = a (boundaryInclusion m z)) : Fib p (a (ctr m)) :=
  forgetK.symm ⟨_,radial_over T _ _ h⟩

private lemma radial_cont {W : Type w} [TopologicalSpace W] [UCompactlyGeneratedSpace.{u} W]
    (T : Radial p a) {z : W → ↥(Sphere m)} {e : W → E}
    (hz : Continuous z) (he : Continuous e) (h : ∀ i, p (e i) = a (boundaryInclusion m (z i))) :
    Continuous fun i => radial T (z i) (e i) (h i) :=
  liftContinuous ((cont T (cb.comp hz) he continuous_const h).subtype_mk
    (fun i => radial_over T _ _ (h i)))

private abbrev RetractTrack (p : C(E,B)) (U : C(↥(Sphere m) × I,B)) := Track p U (back U)
variable (T : Radial p a) (V : RetractTrack p U)
    (hU : ∀ z, U (z,0) = a (boundaryInclusion m z))

include hU in
private lemma ends (q : ↥(Sphere m) × I) (e : E) (h : p e = U q) :
    p (run V q e h 1) = a (boundaryInclusion m q.1) := by
  rw [over]
  simpa [back] using hU q.1

private def ret (q : ↥(Sphere m) × I) (e : E) (h : p e = U q) : Fib p (a (ctr m)) :=
  radial T q.1 _ (ends V hU q e h)

private lemma ret_cont {W : Type w} [TopologicalSpace W] [UCompactlyGeneratedSpace.{u} W]
    {q : W → ↥(Sphere m) × I} {e : W → E} (hq : Continuous q) (he : Continuous e)
    (h : ∀ i, p (e i) = U (q i)) :
    Continuous fun i => ret T V hU (q i) (e i) (h i) :=
  radial_cont T hq.fst (cont V hq he continuous_const h) (fun i => ends V hU _ _ (h i))

private lemma cylinder_hom {s : C(↥(Sphere m),E)} {k : C(↥(Sphere m),Fib p (a (ctr m)))}
    (h : Transported a s k) (S : C(↥(Sphere m) × I,E)) (hs : ∀ q, p (S q) = U q)
    (h0 : ∀ z, S (z,0) = s z) (l : C(↥(Sphere m),Fib p (a (ctr m))))
    (hl : ∀ z, l z = ret T V hU _ _ (hs (z,1))) : k.Homotopic l := by
  let := raiseProbes.{0,u} (↥(Sphere m) × I)
  let := raiseProbes.{0,u} ↥(Sphere m)
  have ps (z) : p (s z) = a (boundaryInclusion m z) := by
    rw [← h0,hs,hU]
  let i : C(↥(Sphere m),Fib p (a (ctr m))) :=
    ⟨fun z => radial T z _ (ps z),radial_cont T continuous_id s.continuous ps⟩
  have hi : k.Homotopic i := disk_hom T h ps (fun _ => rfl)
  let J : C(↥(Sphere m) × I,Fib p (a (ctr m))) :=
    ⟨fun z => ret T V hU _ _ (hs z),ret_cont T V hU continuous_id S.continuous hs⟩
  let j : C(↥(Sphere m),Fib p (a (ctr m))) :=
    ⟨fun z => J (z,0),by fun_prop⟩
  have hj : j.Homotopic l :=
    ⟨⟨⟨fun z => J (z.2,z.1),by fun_prop⟩,fun _ => rfl,fun z => (hl z).symm⟩⟩
  refine hi.trans (ContinuousMap.Homotopic.trans ?_ hj)
  have pr (z : ↥(Sphere m) × I) :
      p (run V _ _ (hs (z.1,0)) z.2) = a (boundaryInclusion m z.1) := by
    rw [over]
    simpa [back] using hU z.1
  let W : C(↥(Sphere m) × I,Fib p (a (ctr m))) :=
    ⟨fun z => radial T z.1 _ (pr z),radial_cont T continuous_fst
      (cont V (continuous_fst.prodMk continuous_const)
        (S.continuous.comp (continuous_fst.prodMk continuous_const)) continuous_snd
        (fun z => hs (z.1,0))) pr⟩
  refine ⟨⟨⟨fun z => W (z.2,z.1),by fun_prop⟩,fun z => ?_,fun _ => rfl⟩⟩
  exact forgetK.injective (Subtype.ext (run_eq T rfl ((start V _ _ (hs (z,0))).trans (h0 z))))
end

set_option maxHeartbeats 1200000 in
theorem returnTransport : Spec.returnTransport.{u,v,w} := by
  intro X _ _ _ E B _ _ _ _ f p hp r _ L A b a Q c l g hg G hG hs
  let d := characteristic X (r+3) c.val
  let U : C(↥(Sphere (r+3)) × I,X) := ⟨fun z => endpoint ⊥ (G z),
    (P202.Topology.covering_to_library (HCellCover.deckOrbit b).1).continuous.comp G.continuous⟩
  have zero (z) : U (z,0) = d (boundaryInclusion _ z) :=
    (congrArg (endpoint ⊥) (hG z)).trans (l.property _)
  have hU (z) : (f.comp U) (z,0) = (f.comp d) (boundaryInclusion _ z) := congrArg f (zero z)
  obtain ⟨T⟩ : Nonempty (Radial p (f.comp d)) := track hp (fun z => congrArg (f.comp d) (d0 z))
  obtain ⟨V⟩ : Nonempty (RetractTrack p (f.comp U)) := track hp (by
    intro z
    simp [back])
  let op := fun z e (h : p e = f (tip G z)) => ret T V hU (z,1) e h
  suffices H : ∃ R : Return f p g G, ∀ z e h, R.run z e h = op z e h by
    obtain ⟨R,hR⟩ := H
    refine ⟨R,?_⟩
    intro s o ho
    obtain ⟨k,y,i,tr,hi,rep⟩ := ho.2 c
    apply compare L g a (o c l) Q i hi (rep l g hg)
    let S : C(↥(Sphere (r+3)) × I,E) :=
      s.map.comp ⟨fun z => ⟨U z,hs z⟩,U.continuous.subtype_mk hs⟩
    have ps (z) : p (S z) = (f.comp U) z := s.over _
    refine cylinder_hom T V hU tr S ps ?_ _ (fun z => hR _ _ _)
    intro z
    exact congrArg s.map (Subtype.ext (zero z))
  refine ⟨⟨op,U.continuous.comp (continuous_id.prodMk continuous_const),?_,?_,?_⟩,
    fun _ _ _ => rfl⟩
  · intro Z _ _ z e h
    let := raiseProbes.{0,u} Z
    exact ret_cont T V hU (z.continuous.prodMk continuous_const) e.continuous h
  · intro Z _ _ z e h
    exact ret_cont T V hU (z.continuous.prodMk continuous_const) e.continuous h
  intro z
  let w := boundaryInclusion (r+3) z
  let γ : Path (tip G z) (d w) :=
    ⟨⟨fun t => U (z,σ t),by fun_prop⟩,by simp [U,tip],by simpa using zero z⟩
  let δ : Path (d w) (d (ctr _)) :=
    ⟨⟨fun t => d (shrink _ (w,t)),by fun_prop⟩,congrArg d (d0 w),congrArg d (d1 w)⟩
  obtain ⟨j,hj,ej⟩ := along V (z,1) (γ.map f.continuous) (by
    intro t
    change f (U (z,1 * σ t)) = f (U (z,σ t))
    rw [one_mul])
  obtain ⟨k,hk,ek⟩ := along T w (δ.map f.continuous) (fun _ => rfl)
  refine ⟨γ.trans δ,k.comp j,?_,?_,?_⟩
  · intro y
    apply forgetK.injective
    apply Subtype.ext
    exact (ek (j y)).trans (run_eq T rfl (ej y))
  · rw [Path.map_trans]
    exact (HTransport.transport p hp).2.2.2.1 hj hk
  · intro α hα
    let P : Path (mkClass ⊥ α) (l.val w) :=
      ⟨⟨fun t => G (z,σ t),by fun_prop⟩,by simpa using hα,by simpa using hG z⟩
    let R : Path (l.val w) (mkClass ⊥ g) :=
      ⟨⟨fun t => l.val (shrink _ (w,t)),by fun_prop⟩,congrArg l.val (d0 w),
        (congrArg l.val (d1 w)).trans hg⟩
    apply pathLaw g α _ (P.trans R)
    intro t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · rfl
    · exact l.property _

end JointTopology.Homotopy.HObReturn
