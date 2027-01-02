import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_10
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_A4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluing

noncomputable section
namespace IndexGeometry.TOP05.RealBott
open RealSpec RealGluingSpec AntipodalSpec EightfoldSpec RealBottSpec
open JointTopology.Bundles.Clutch ClassicalGroups
universe u
set_option maxHeartbeats 800000

lemma compareFixed (P : RealSpec.Pointed.{u}) (hp : Good P)
    (ht : ∀ x, P.action.act x = x) : Comparison P := by
  obtain ⟨B,⟨f,cf,sf⟩,h⟩ := P
  change ∀ x, f x = x at ht
  have he : f = id := funext ht
  subst f
  obtain ⟨c,t⟩ := hp
  change CompactSpace B at c
  change T2Space B at t
  obtain ⟨e,he,hr,_⟩ := (RealGluing.fixed (X := B)).2.2.2
  have hz (x : BundleKSpec.Group ℝ B) :
      x ∈ (BundleKSpec.evaluation ℝ B.point).ker ↔
      e x ∈ (rankAt (fixed B) B.point).ker := by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker,hr,BundleK.evaluation_zero_iff]
  let a : BundleKSpec.reduced ℝ B →+ ↥(rankAt (fixed B) B.point).ker :=
    { toFun := fun x => ⟨e x.val,(hz _).mp x.property⟩
      map_zero' := Subtype.ext (map_zero e)
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val) }
  have bij : Function.Bijective a := by
    constructor
    · intro x y hxy
      exact Subtype.ext (e.injective (congrArg Subtype.val hxy))
    · intro y
      obtain ⟨x,hx⟩ := e.surjective y.val
      exact ⟨⟨x,(hz x).mpr (hx.symm ▸ y.property)⟩,Subtype.ext hx⟩
  exact ⟨rfl,e,AddEquiv.ofBijective a bij,he,fun _ => rfl⟩

lemma staysFixed (n : ℕ) (P : RealSpec.Pointed.{u}) (hp : ∀ x, P.action.act x = x) :
    ∀ x, (neg n P).action.act x = x := by
  induction n generalizing P with
  | zero => exact hp
  | succ n ih =>
    apply ih (susp P)
    rintro ⟨x,y⟩
    change pt P (RealSpec.sphere fixedLine) (P.action.act x) ((RealSpec.sphere fixedLine).action.act y) =
      pt P (RealSpec.sphere fixedLine) x y
    rw [hp]
    induction y using OnePoint.rec <;> rfl

lemma descend (c : reduced D) (P : RealSpec.Pointed.{u})
    (b : ∀ q, q ≤ 0 → Comparison (suspended q P)) (p : ∀ q, Periodic c P q)
    (q : ℤ) : RealBottSpec.Transport c P q := by
  by_cases h : q ≤ 0
  · exact .base q h (b q h)
  · exact .step q (p q) (descend c P b p (q-8))
termination_by q.toNat
decreasing_by omega

theorem periodicity : RealBottSpec.periodicity.{u} := by
  obtain ⟨d,c,hd,_,a⟩ := Eightfold.result.{u}
  refine ⟨d,c,hd,?_⟩
  intro X _ _ _ A ha
  let L : Locus (fixed X) := ⟨A,ha,fun _ h => h⟩
  let P := quotient L
  have good : Good P := ⟨RealGluing.quotient_compact L,RealGluing.quotient_haus L⟩
  have triv : ∀ x, P.action.act x = x := by
    unfold P quotient pairSpace
    by_cases h : L.set.Nonempty
    · rw [dite_eq_left h]
      rintro ⟨x⟩
      rfl
    · rw [dite_eq_right h]
      rintro (x|x) <;> rfl
  have b (q : ℤ) (hq : q ≤ 0) : Comparison (suspended q P) := by
    apply compareFixed _ (Antipodal.suspendedGood q good)
    unfold suspended
    rw [ite_eq_left hq]
    exact staysFixed _ _ triv
  exact ⟨b,fun q => ⟨a L q,descend c P b (a L) q⟩⟩

lemma pointRank : Function.Bijective (BundleKSpec.rankAt ℝ ()) := by
  obtain ⟨e,_,hr,_⟩ := (RealGluing.fixed (X := Unit)).2.2.2
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply e.injective
    rw [map_zero]
    obtain ⟨G,n,h⟩ := RealGluing.normal (e x)
    have r := (hr () x).trans hx
    rw [h,map_sub,RealGluing.rank_of,RealGluing.rank_of,sub_eq_zero] at r
    change (_ : ℤ) = (Module.finrank ℂ (Fin n → ℂ) : ℤ) at r
    obtain ⟨f,hf⟩ := RealGluing.fixedFrame G () n (by simpa using r)
    rw [h,sub_eq_zero]
    symm
    apply RealGluing.of_iso
    exact ⟨fun _ => f,fun _ v => (hf v).symm,
      fun _ _ _ => continuous_of_discreteTopology.continuousOn,
      fun _ _ _ => continuous_of_discreteTopology.continuousOn⟩
  · intro z
    refine ⟨z • BundleKSpec.ofBundle (.trivial ℝ Unit 1),?_⟩
    rw [map_zsmul]
    change z • ((1 : ℤ) - 0) = z
    simp

lemma classify {j n : ℕ} (b : Rim (j+1)) (hn : j+2 ≤ n)
    {G : Type} [AddCommGroup G] (l : T ℝ b n → G)
    (sur : Function.Surjective l) (mul : ∀ g h, l (ClassicalGroups.product g h) = l g + l h)
    (ker : ∀ g h, l g = l h ↔ Nonempty (g.BasedHomotopy h)) :
    Nonempty (red ℝ b ≃+ G) := by
  obtain ⟨k,_,add,hom,_,stable⟩ := (clutching j b).1
  obtain ⟨s,i⟩ := stable n hn
  have ss := s
  choose f hf using ss
  have eq (g) : l (f (k n g)) = l g := (ker _ _).mpr (i _ _ (hf _))
  let a : red ℝ b →+ G := AddMonoidHom.mk' (fun x => l (f x)) (by
    intro x y
    obtain ⟨g,rfl⟩ := s x
    obtain ⟨h,rfl⟩ := s y
    rw [← add,eq,mul,eq,eq])
  refine ⟨AddEquiv.ofBijective a ⟨?_,?_⟩⟩
  · intro x y h
    exact (hf x).symm.trans ((hom n _ _ ((ker _ _).mp h)).trans (hf y))
  · intro x
    obtain ⟨g,rfl⟩ := sur x
    exact ⟨k n g,eq g⟩

lemma vanishes {j n : ℕ} (b : Rim (j+1)) (hn : j+2 ≤ n)
    (h : ∀ g k : T ℝ b n, Nonempty (g.BasedHomotopy k)) : Subsingleton (red ℝ b) := by
  obtain ⟨k,_,_,hom,_,stable⟩ := (clutching j b).1
  obtain ⟨s,_⟩ := stable n hn
  constructor
  intro x y
  obtain ⟨g,rfl⟩ := s x
  obtain ⟨f,rfl⟩ := s y
  exact hom n _ _ (h g f)

lemma circleGroup (b : Rim 1) : Nonempty (red ℝ b ≃+ ZMod 2) := by
  classical
  obtain ⟨c,hc,all,_⟩ := circle b (U ℝ 2)
  have : Finite (Rim 1) := Finite.of_surjective (fun j : Bool => if j then b else c)
    (fun z => (all z).elim (fun h => ⟨true,h.symm⟩) (fun h => ⟨false,h.symm⟩))
  have : DiscreteTopology (Rim 1) := inferInstance
  obtain ⟨paths,signs,a,ha⟩ := LowOrthogonal.result.1 2 (by decide)
  let l (g : T ℝ b 2) : ZMod 2 := if (g.map c).val.det = 1 then 0 else 1
  apply classify (j := 0) b (n := 2) le_rfl l
  · intro x
    have cases2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases cases2 x with rfl|rfl
    · exact ⟨⟨⟨fun _ => 1,continuous_const⟩,rfl⟩,ite_eq_left Matrix.det_one⟩
    · let g : T ℝ b 2 := ⟨⟨fun y => if y = b then 1 else a,continuous_of_discreteTopology⟩,by simp⟩
      have h : g.map c = a := ite_eq_right hc
      exact ⟨g,by norm_num [l,h,ha]⟩
  · intro g h
    have e : (ClassicalGroups.product g h).map c = g.map c * h.map c := rfl
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    rcases signs (g.map c) with u|u <;> rcases signs (h.map c) with v|v <;>
      norm_num [l,e,Matrix.det_mul,u,v,two]
  · intro g h
    constructor
    · intro eq
      have j : Joined (g.map c) (h.map c) := by
        apply (paths _ _).mpr
        rcases signs (g.map c) with u|u <;> rcases signs (h.map c) with v|v <;>
          (rw [u,v]; all_goals norm_num [l,u,v] at eq)
      let p := j.somePath
      refine ⟨{ toFun := fun z => if z.2 = b then 1 else p z.1
                continuous_toFun := ?_
                map_zero_left := ?_
                map_one_left := ?_
                prop' := ?_ }⟩
      · exact continuous_const.if (by
          rw [show {z : unitInterval × Rim 1 | z.2 = b} = Prod.snd ⁻¹' {b} from rfl,
            (IsClopen.preimage (isClopen_discrete _) continuous_snd).frontier_eq]
          simp) (p.continuous.comp continuous_fst)
      · intro x
        rcases all x with rfl|rfl <;> simp [p,hc,g.point]
      · intro x
        rcases all x with rfl|rfl <;> simp [p,hc,h.point]
      · intro t x hx
        obtain rfl : x = b := hx
        simp [g.point]
    · rintro ⟨H⟩
      have e := (paths _ _).mp (show Joined (g.map c) (h.map c) from ⟨H.evalAt c⟩)
      simp only [l,e]

theorem coefficients : RealBottSpec.coefficients := by
  obtain ⟨_,low,three,high⟩ := LowOrthogonal.result
  refine ⟨pointRank,circleGroup,?_,?_,?_,?_⟩
  · intro b
    obtain ⟨l,s,m,k⟩ := (low 3 le_rfl).1 b
    exact classify (j := 1) b le_rfl l s m k
  · intro b
    exact vanishes (j := 2) b le_rfl ((low 4 (by decide)).2 b)
  · intro b
    obtain ⟨l,s,m,k⟩ := three 5 le_rfl b
    exact classify (j := 3) b le_rfl l s m k
  · intro j h k b
    exact vanishes b le_rfl (high j h k (j+2) le_rfl b)

open Antipodal RealGluing.Sequence
open scoped OnePoint Quaternion

abbrev Two := Unit ⊕ PUnit.{1}
def zeroSphere : RealSpec.Pointed.{0} :=
  ⟨JointGeometry.Spectra.Specs.based Two (Sum.inr PUnit.unit),fixed _,rfl⟩

lemma point_eq : pointPair = zeroSphere := by
  unfold pointPair pairSpace
  rw [dite_eq_right (Set.not_nonempty_empty)]
  have h : Sum.map (id : Unit → Unit) (id : PUnit.{1} → PUnit.{1}) = id := by
    funext x
    cases x <;> rfl
  congr 1
  congr 1

lemma goodZero : Good zeroSphere :=
  ⟨inferInstanceAs (CompactSpace Two),inferInstanceAs (T2Space Two)⟩

lemma pointZero : Nonempty (reduced zeroSphere ≃+ BundleKSpec.KO0 Unit) := by
  let x : Two := Sum.inl ()
  let t := fixed Two
  let r := (rankAt t x).comp (rankAt t (Sum.inr PUnit.unit)).ker.subtype
  have inj : Function.Injective r := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have h (y : Two) : rankAt t y z.val = 0 := by
      cases y with
      | inl u => exact hz
      | inr u => exact z.property
    obtain ⟨G,n,hg⟩ := RealGluing.normal z.val
    have hr (y : Two) : Module.finrank ℂ (G.F y) = n := by
      have a := h y
      rw [hg,map_sub,RealGluing.rank_of,RealGluing.rank_of,sub_eq_zero] at a
      change (_ : ℤ) = (Module.finrank ℂ (Fin n → ℂ) : ℤ) at a
      simpa using a
    choose f hf using fun y => RealGluing.fixedFrame G y n (hr y)
    apply Subtype.ext
    change z.val = 0
    rw [hg,sub_eq_zero]
    symm
    apply RealGluing.of_iso
    exact ⟨f,fun y v => (hf y v).symm,
      fun _ _ _ => continuous_of_discreteTopology.continuousOn,
      fun _ _ _ => continuous_of_discreteTopology.continuousOn⟩
  have sur : Function.Surjective r := by
    obtain ⟨e,_,hr,_⟩ := (RealGluing.fixed (X := Two)).2.2.2
    let V : PlaneBundle ℝ Two :=
      { rank := ⟨Sum.elim (fun _ => 1) (fun _ => 0),continuous_of_discreteTopology⟩
        part := fun n => JointTopology.VBundle.trivial ℝ _ n
        dimension := by intro n; change Module.finrank ℝ (Fin n → ℝ) = n; simp }
    let v := BundleKSpec.ofBundle V
    have a : e v ∈ (rankAt t (Sum.inr PUnit.unit)).ker := by
      rw [AddMonoidHom.mem_ker,hr]
      change (0 : ℤ) - 0 = 0
      simp
    let y : ↥(rankAt t (Sum.inr PUnit.unit)).ker := ⟨e v,a⟩
    have b : r y = 1 := by
      change rankAt (fixed Two) x (e v) = 1
      rw [hr]
      change (1 : ℤ) - 0 = 1
      simp
    intro z
    exact ⟨z • y,by rw [map_zsmul,b,smul_eq_mul,mul_one]⟩
  exact ⟨(AddEquiv.ofBijective r ⟨inj,sur⟩).trans
    (AddEquiv.ofBijective _ pointRank).symm⟩

lemma pointChart (n : ℕ) : Nonempty (Chart (Horizontal n) (neg n zeroSphere)) := by
  induction n with
  | zero =>
    let e := Homeomorph.homeomorphOfUnique (Horizontal 0) Unit
    refine ⟨⟨fun v => Sum.inl (e v),Topology.IsOpenEmbedding.inl.comp e.isOpenEmbedding,?_⟩⟩
    ext y
    change Two at y
    cases y with
    | inl y => exact iff_of_true ⟨e.symm y,congrArg Sum.inl (e.apply_symm_apply y)⟩ (fun h => Sum.inl_ne_inr h)
    | inr y =>
      exact iff_of_false (by rintro ⟨v,h⟩; cases h) (fun h => h rfl)
  | succ n ih =>
    obtain ⟨c⟩ := ih
    unfold neg
    rw [Function.iterate_succ_apply']
    let d := c.add fixedLine
    let e : Horizontal (n+1) ≃ₜ Horizontal n × ℝ :=
      (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
        (𝕜 := ℝ) (by simp)).some.toHomeomorph
    exact ⟨⟨d.f ∘ e,d.emb.comp e.isOpenEmbedding,by rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,d.onto]⟩⟩

lemma pointModel (n : ℕ) {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (y : Y) (e : OnePoint (Horizontal n) ≃ₜ Y) (he : e ∞ = y) :
    Nonempty (graded (-↑n) pointPair ≃+ BundleKSpec.reduced ℝ
      (JointGeometry.Spectra.Specs.based Y y)) := by
  rw [point_eq]
  unfold graded suspended
  rw [ite_eq_left (by omega),Int.natAbs_neg,Int.natAbs_natCast]
  let P := neg n zeroSphere
  let Q : RealSpec.Pointed.{0} :=
    ⟨JointGeometry.Spectra.Specs.based Y y,fixed _,rfl⟩
  have hp : Good P := repGood (lineGood fixedLine) n goodZero
  have hq : Good Q := ⟨inferInstanceAs (CompactSpace Y),inferInstanceAs (T2Space Y)⟩
  obtain ⟨c⟩ := pointChart n
  let u := (c.homeo hp).symm.trans e
  let i : Arrow P Q :=
    ⟨⟨⟨u,u.continuous⟩,by
      intro x
      have h : P.action.act x = x := staysFixed n zeroSphere (fun _ => rfl) x
      rw [h]
      rfl⟩,by
      change e ((c.homeo hp).symm P.base.point) = y
      have h : (c.homeo hp).symm P.base.point = ∞ := (c.homeo hp).symm_apply_apply ∞
      rw [h,he]⟩
  obtain ⟨_,_,r,_,_⟩ := compareFixed Q hq (fun _ => rfl)
  obtain ⟨cp,tp⟩ := hp
  obtain ⟨cq,tq⟩ := hq
  exact ⟨(AddEquiv.ofBijective _ (res_bijective i u.bijective)).symm.trans r.symm⟩

theorem pointModels : RealBottSpec.pointModels := by
  refine ⟨?_,?_,?_⟩
  · exact Eq.mpr (congrArg (fun P => Nonempty (reduced P ≃+ BundleKSpec.KO0 Unit)) point_eq) pointZero
  · intro j
    let n := j+1
    let a : Rim n := ⟨⟨(EuclideanSpace.single 0 1,0),by simp⟩,rfl⟩
    have hd : Module.finrank ℝ (SixPlane.Ambient n) = Module.finrank ℝ (Horizontal n) + 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (Horizontal n × ℝ)).finrank_eq]
      simp
    obtain ⟨e,he⟩ := SixPlane.onePointModel n (SixPlane.standard n a.val) hd
    let := sphereCompact n
    exact ⟨a,pointModel n a.val (e.trans (SixPlane.standard n).symm)
      (by rw [Homeomorph.trans_apply,he,Homeomorph.symm_apply_apply])⟩
  · let e : Horizontal 8 ≃ₜ ℍ × ℍ :=
      (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
        (𝕜 := ℝ) (by simp [Quaternion.finrank_eq_four])).some.toHomeomorph
    obtain ⟨r⟩ := pointModel 8 (∞ : S8) e.onePointCongr rfl
    have h : (BundleKSpec.evaluation ℝ (∞ : S8)).ker =
        (BundleKSpec.rankAt ℝ (∞ : S8)).ker := by
      ext z
      exact BundleK.evaluation_zero_iff _ _
    exact ⟨r.trans (AddEquiv.addSubgroupCongr h)⟩

end IndexGeometry.TOP05.RealBott
