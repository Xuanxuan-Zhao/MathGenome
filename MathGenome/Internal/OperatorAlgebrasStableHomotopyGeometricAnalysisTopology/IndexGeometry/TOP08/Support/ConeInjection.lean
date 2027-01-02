import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ConeInjection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeTarget
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CapSection
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.WhiteheadSubcomplexRetraction

noncomputable section
namespace IndexGeometry.TOP08.ConeInjection
open DualCells LocalSpec FlagComparison P202.Cellular P202Specs.SingularChains
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
variable {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {n : ℕ}

def con (n : ℕ) (x : X) : S X n :=
  (simplexEquiv (TopCat.of X) n).symm (ContinuousMap.const _ x)

lemma split [T2Space X] {B Q : Set X} (hb : IsClosed B) (hq : Q.Finite)
    {s : S X n} (h : inside (B ∪ Q) s) : inside B s ∨ ∃ x ∈ Q, s = con n x := by
  by_cases H : inside B s
  · exact Or.inl H
  unfold inside at H
  push Not at H
  obtain ⟨t,ht⟩ := H
  let x := eval s t
  have hx : x ∈ Q := (h t).resolve_left ht
  refine Or.inr ⟨x,hx,(simplexEquiv _ _).injective (ContinuousMap.ext fun y => ?_)⟩
  change eval s y = x
  by_contra he
  have hh := isPreconnected_closed_iff.mp (isPreconnected_range (eval s).continuous)
    {x} (B ∪ (Q \ {x})) isClosed_singleton (hb.union (hq.sdiff.isClosed))
    (by
      rintro _ ⟨u,rfl⟩
      by_cases e : eval s u = x
      · exact Or.inl e
      exact Or.inr ((h u).imp_right fun hu => ⟨hu,e⟩))
    ⟨x,⟨t,rfl⟩,rfl⟩ ⟨_,⟨y,rfl⟩,(h y).imp_right fun hy => ⟨hy,he⟩⟩
  obtain ⟨z,_,ez,hz⟩ := hh
  change z = x at ez
  subst z
  exact (hz.resolve_left ht).2 rfl

variable (L : System.{0,0} X)

lemma edge_con (x : X) (i : Fin (n+2)) (v : L.F x) :
    (edge L (con (n+1) x) i).symm v = v := by
  apply (edge L (con (n+1) x) i).injective
  rw [AddEquiv.apply_symm_apply]
  let p := PathConnectedSpace.somePath (base (n+1)) (faceInclusion i (base n))
  have he : (Path.Homotopic.Quotient.mk p).map (eval (con (n+1) x)) =
      Path.Homotopic.Quotient.refl x := by
    apply congrArg Path.Homotopic.Quotient.mk
    ext
    rfl
  change v = L.transport ((Path.Homotopic.Quotient.mk p).map (eval (con (n+1) x))) v
  rw [he]
  exact (L.refl x v).symm

lemma delta_con (a : Co L n) (x : X) :
    δ L a (con (n+1) x) = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • a (con n x) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [edge_con]
  rfl

/-- On each isolated vertex, inserting the constant simplex one degree higher
contracts the alternating coface sum in positive degrees. -/
def primitive (Q : Set X) (a : Co L (n+1)) : Co L n := fun s =>
  if pt s ∈ Q then a (con _ (pt s)) else 0

lemma correct [T2Space X] {B Q : Set X} (hb : IsClosed B) (hq : Q.Finite)
    (hd : Disjoint B Q) (a : Co L (n+1)) (ha : vanishes L B a)
    (hc : vanishes L (B ∪ Q) (δ L a)) :
    ∃ b : Co L n, vanishes L B b ∧ vanishes L (B ∪ Q) (a - δ L b) := by
  have hv : vanishes L B (primitive L Q a) := by
    intro s hs
    exact ite_eq_right (Set.disjoint_left.mp hd (hs (base _)))
  refine ⟨_,hv,?_⟩
  intro s hs
  rw [Pi.sub_apply]
  rcases split hb hq hs with h|⟨x,hx,rfl⟩
  · rw [ha _ h,delta_vanishes hv _ h,sub_zero]
  have h := hc (con (n+2) x) (fun _ => Or.inr hx)
  rw [delta_con,Fin.sum_univ_succ] at h
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_smul,Finset.sum_neg_distrib,← sub_eq_add_neg] at h
  rw [delta_con,show primitive L Q a (con n x) = a (con (n+1) x) from ite_eq_left hx]
  exact h


theorem uniqueLift : ConeInjectionSpec.uniqueLift := by
  intro X _ _ L B Q hb hq hd k hk a ha
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1+1 := ⟨k-2,by omega⟩
  obtain ⟨b,hb',hc⟩ := correct L hb hq hd a ha.1 (by
    rw [ha.2]; exact fun _ _ => rfl)
  refine ⟨_,⟨hc,by rw [delta_sub,ha.2,δ_squared,sub_zero]⟩,
    ⟨b,hb',by abel⟩,?_⟩
  rintro t ht ⟨u,hu,he⟩
  have h : δ L (u-b) = a - δ L b - t := by rw [delta_sub,he]; abel
  obtain ⟨w,_,hw⟩ := correct L hb hq hd (u-b)
    (fun s hs => by rw [Pi.sub_apply,hu s hs,hb' s hs,sub_zero])
    (by rw [h]; intro s hs; rw [Pi.sub_apply,hc s hs,ht.1 s hs,sub_zero])
  exact ⟨_,hw,by rw [delta_sub,δ_squared,sub_zero,h]⟩

lemma empty_zero {y : Cn L n} (h : onSet L ∅ y) : y = 0 := by
  apply DFinsupp.ext
  intro s
  exact h s (fun he => he (base n))

lemma fill {y : Cn L n} (h : bounds L ∅ y) : ∃ w, y = d L n w := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,sub_eq_zero.mp (empty_zero L hw)⟩

open TubeTarget.Local SmoothPDSpec
theorem local_surj (f : C(V,X)) {B Q : Set X} {A : Set V} [T2Space X]
    (hb : IsClosed B) (hq : Q.Finite) (hd : Disjoint B Q) (hf : Set.MapsTo f A (B ∪ Q))
    (k : ℕ) (hk : 2 ≤ k) (z : ZChain X (2*k+1)) (v : ZChain V (2*k+1))
    (hz : relCycle B z) (hv : relCycle A v) (he : relZero (B ∪ Q) (ConeInjectionSpec.send f _ v - z))
    (hp : PDSpec.capDuality (X := TopCat.of X) L B ∅ z)
    (y : Cn L (k+1)) (hy : d L k y = 0) :
    ∃ u : Cn (pull f L) (k+1), d (pull f L) k u = 0 ∧
      ∃ w, y - direct f L (k+1) u = d L (k+1) w := by
  have e : k+(k+1) = 2*k+1 := by omega
  obtain ⟨a,ha,hya⟩ := ((TubeTarget.duality_of_cap L B ∅ z hp).1 k (k+1) e).2 y
    (show onSet L ∅ (d L k y) from by rw [hy]; exact fun _ _ => rfl)
  obtain ⟨c,hc,hac,_⟩ := uniqueLift L B Q hb hq hd k hk a ha
  have hr : cocycle (pull f L) A (TubeTarget.Local.restrict f L k c) := by
    refine ⟨fun s hs => hc.1 _ (fun x => hf (hs x)),?_⟩
    exact (restrict_delta f L c).trans (by
      change TubeTarget.Local.restrict f L _ (δ L c) = _
      rw [hc.2,map_zero])
  have nat := direct_cap f L e c v
  rw [SmoothBoundaryOrientation.caps,SmoothBoundaryOrientation.caps] at nat
  refine ⟨_,empty_zero _ (FlagCap.cap_cycle (pull f L) (B := ∅) (.inl Set.Subset.rfl)
    e _ hr v hv),?_⟩
  obtain ⟨w,hw⟩ := fill L hya
  obtain ⟨r,hr'⟩ := fill L (cap_congr (A := B) (.inl Set.Subset.rfl) e z hz hac)
  obtain ⟨t,ht⟩ := fill L (cap_homologous L (.inl Set.Subset.rfl) e c hc _ _ he)
  refine ⟨w+r-t,?_⟩
  rw [nat,map_sub,map_add,← hw,← hr',← ht]
  abel

open CapSection.Reversed P202Specs.Topology JointTopology.Homotopy.HCover.Spec
open scoped Simplicial
variable [CWStructure X] [ConnectedSpace X] (f : C(V,X)) (b : X)

abbrev postS (s : S V n) : S X n :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app (Opposite.op (SimplexCategory.mk n)) s

abbrev pathLift (s : S V n) (q : PathClass b (f (pt s))) :=
  labelled (Y := TopCat.of X) (b := b) (postS f s) q

/-- Pair the given simplex with the path coordinate of its labelled target lift. -/
def sheet (s : S V n) (q : PathClass b (f (pt s))) : S (DeckSpec.Space f b) n :=
  (simplexEquiv (TopCat.of (DeckSpec.Space f b)) n).symm
    ⟨fun x => ⟨(eval s x,(eval (pathLift f b s q) x).val.2),
      ((labelled_spec (Y := TopCat.of X) (b := b) (postS f s) q).1 x).symm.trans
        (eval (pathLift f b s q) x).property⟩,
     ((eval s).continuous.prodMk (continuous_snd.comp (continuous_subtype_val.comp
       (eval (pathLift f b s q)).continuous))).subtype_mk _⟩

lemma post_sheet (s : S V n) (q : PathClass b (f (pt s))) :
    postS (Framed.liftMap b (ContinuousMap.id X) f) (sheet f b s q) = pathLift f b s q := by
  apply (simplexEquiv _ _).injective
  exact ContinuousMap.ext fun x => Subtype.ext (Prod.ext
    ((labelled_spec (Y := TopCat.of X) (b := b) (postS f s) q).1 x).symm rfl)

lemma sheet_face (s : S V (n+1)) (q : PathClass b (f (pt s))) (i : Fin (n+2)) :
    sheet f b (face i s) (q.trans (PDSpec.intoFace (X := TopCat.of X) (postS f s)
      (SimplexCategory.δ i))) = face i (sheet f b s q) := by
  have h := (labelled_spec (Y := TopCat.of X) (b := b) (postS f s) q).restrict (SimplexCategory.δ i)
  have he := (labelled_spec _ _).unique h
  apply (simplexEquiv _ _).injective
  exact ContinuousMap.ext fun x => Subtype.ext (Prod.ext rfl
    (congrArg (fun t : S (DeckSpec.IdSpace b) n => (eval t x).val.2) he))

abbrev reg := pull f (regular b)
def liftChain (n : ℕ) : Cn (reg f b) n →ₗ[ℤ] ZChain (DeckSpec.Space f b) n :=
  DirectSum.toModule ℤ _ _ fun s => Finsupp.lmapDomain ℤ ℤ (sheet f b s)

lemma lift_single (s : S V n) (q : PathClass b (f (pt s))) (m : ℤ) :
    liftChain f b n (incl (reg f b) s (Finsupp.single q m)) =
      Finsupp.single (sheet f b s q) m := by
  unfold liftChain incl insertCoeff
  rw [DirectSum.toModule_lof]
  change Finsupp.mapDomain (sheet f b s) (Finsupp.single q m) = _
  rw [Finsupp.mapDomain_single]

omit [CWStructure X] [ConnectedSpace X] in
lemma induction_reg {M : Cn (reg f b) n → Prop} (hz : M 0)
    (ha : ∀ x y, M x → M y → M (x+y))
    (hc : ∀ (s : S V n) (q : PathClass b (f (pt s))) (m : ℤ),
      M (incl (reg f b) s (Finsupp.single q m))) (x : Cn (reg f b) n) : M x := by
  induction x using DirectSum.induction_on with
  | zero => exact hz
  | add x y hx hy => exact ha _ _ hx hy
  | of s v =>
    change M (incl (reg f b) s v)
    change PathClass b (f (pt s)) →₀ ℤ at v
    induction v using Finsupp.induction_linear with
    | zero => rwa [map_zero]
    | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
    | single q m => exact hc s q m

open ConeInjectionSpec (bd)
lemma lift_d (x : Cn (reg f b) (n+1)) :
    liftChain f b n (d (reg f b) n x) =
      bd _ n (liftChain f b (n+1) x) := by
  induction x using induction_reg f b with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hc s q m =>
    rw [lift_single]
    refine Eq.trans ?_ (P202.SingularChains.boundary_single ℤ ℤ (TopCat.of (DeckSpec.Space f b)) n (sheet f b s q) m).symm
    rw [d_incl,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    let p := PDSpec.intoFace (X := TopCat.of X) (postS f s) (SimplexCategory.δ i)
    change _ • liftChain f b n (incl (reg f b) (face i s)
      (Finsupp.domCongr (appendPath b p) (Finsupp.single q m))) = _
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single,lift_single]
    exact congrArg (fun t : S (DeckSpec.Space f b) n => (-1 : ℤ)^i.val • Finsupp.single t m)
      (sheet_face f b s q i)

lemma lift_push (x : Cn (reg f b) n) :
    push (Framed.liftMap b (ContinuousMap.id X) f) n (liftChain f b n x) =
    upstairs (Y := TopCat.of X) b n (direct f (regular b) n x) := by
  induction x using induction_reg f b with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hc s q m =>
    rw [lift_single]
    change Finsupp.mapDomain (postS (Framed.liftMap b (ContinuousMap.id X) f))
      (Finsupp.single _ m) = upstairs (Y := TopCat.of X) b n
        (direct f (regular b) n (ins (reg f b) s _))
    rw [Finsupp.mapDomain_single,post_sheet f b s q,direct_ins]
    exact (upstairs_cell (Y := TopCat.of X) (b := b) (postS f s) q m).symm

open ConeInjectionSpec (send)
omit [CWStructure X] [ConnectedSpace X] in
lemma cone (k : ℕ) (h : ∀ z : ZChain X (k+1), bd X k z = 0 →
    ∃ u : ZChain V (k+1), bd V k u = 0 ∧
      ∃ w : ZChain X (k+1+1), z - send f (k+1) u = bd X (k+1) w) :
    ConeInjectionSpec.Conclusion f k := by
  refine ⟨h,?_⟩
  rintro y x he ⟨u,rfl⟩
  have e : bd X k (send f (k+1) u) = send f k (bd V k u) :=
    CategoryTheory.ConcreteCategory.congr_hom
      ((chainMap ℤ ℤ (TopCat.ofHom f)).comm (k+1) k) u
  obtain ⟨a,ha,w,hw⟩ := h (y + send f _ u) (by rw [map_add,e,he])
  exact ⟨-w,u-a,by rw [map_neg,map_sub,← hw]; abel,by rw [map_sub,ha,sub_zero]⟩

theorem onCovers : ConeInjectionSpec.onCovers := by
  intro X V _ _ _ _ f b B Q A hb hq hd hf k hk z v hz hv he hp
  apply cone
  intro y hy
  obtain ⟨t,rfl⟩ := upstairs_surj (Y := TopCat.of X) b _ y
  have ht : d (regular b) k t = 0 := by
    have h : upstairs (Y := TopCat.of X) b k (d (regular b) k t) = 0 :=
      (upstairs_d (Y := TopCat.of X) b k t).trans hy
    apply DFinsupp.ext
    intro s
    apply Finsupp.ext
    intro q
    have e := upstairs_coeff (labelled_spec (Y := TopCat.of X) (b := b) s q)
      (d (regular b) k t)
    rw [h] at e
    exact e.symm
  obtain ⟨u,hu,w,hw⟩ := local_surj (regular b) f hb hq hd hf k hk z v hz hv he hp t ht
  refine ⟨liftChain f b _ u,?_,upstairs (Y := TopCat.of X) b _ w,?_⟩
  · exact (lift_d f b u).symm.trans (by rw [hu,map_zero])
  · have eq := congrArg (upstairs (Y := TopCat.of X) b (k+1)) hw
    rw [map_sub] at eq
    exact (congrArg (fun a => upstairs (Y := TopCat.of X) b (k+1) t - a)
      (lift_push f b u)).trans (eq.trans (upstairs_d (Y := TopCat.of X) b _ w))


/-- Specialization to the simple pair and the relative degree identity of 4.A17. -/
theorem exterior (B : Subcomplex X) {Q : Set X} {A : Set V}
    (hq : Q.Finite) (hd : Disjoint B.carrier Q)
    (hf : Set.MapsTo f A (B.carrier ∪ Q)) (k : ℕ) (hk : 2 ≤ k)
    (z : PDSpec.cycles (X := TopCat.of X) B.carrier (2*k+1))
    (v : PDSpec.cycles (X := TopCat.of V) A (2*k+1))
    (hp : simplePair B (2*k+1) (PDSpec.cls z))
    (he : relZero (B.carrier ∪ Q) (send f _ v.val - z.val)) :
    ConeInjectionSpec.Conclusion (Framed.liftMap b (ContinuousMap.id X) f) k :=
  onCovers f b B.carrier Q A
    (P202.Topology.subcomplex_isClosed P202.Topology.closureOpenCell B) hq hd hf k hk z.val v.val
    (SmoothBoundaryOrientation.representative_cycle z)
    (SmoothBoundaryOrientation.representative_cycle v) he (hp.1.2.1 z rfl (regular b)).1

end IndexGeometry.TOP08.ConeInjection
