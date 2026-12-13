import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricCharts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricOrbits
import Mathlib.Algebra.Module.Projective

noncomputable section
namespace GeoVolumeTwo.ToricOrbits
open Toric
universe u
variable {N : Type u} [AddCommGroup N] {σ τ : Set (RealSpace N)}

lemma commonZero (hs : RationalPolyhedral σ) (F : Set (Character N))
    (sub : F ⊆ chartMonoid σ) (h0 : 0 ∈ F)
    (add : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F) :
    ∃ e ∈ F, ∀ x ∈ σ, extendCharacter N e x = 0 →
      ∀ m ∈ F, extendCharacter N m x = 0 := by
  classical
  obtain ⟨r,w,rfl⟩ := hs
  let v := toReal N ∘ w
  have hv (i) : v i ∈ positiveSpan w := ConeDual.combMem v i
  have aux (s : Finset (Fin r)) : ∃ e ∈ F, ∀ i ∈ s, extendCharacter N e (v i) = 0 →
      ∀ m ∈ F, extendCharacter N m (v i) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,h0,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨e,he,ha⟩ := ih
      by_cases h : ∀ m ∈ F, extendCharacter N m (v i) = 0
      · refine ⟨e,he,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|h'
        · exact fun _ => h
        · exact ha _ h'
      push Not at h
      obtain ⟨m,hm,hn⟩ := h
      refine ⟨e+m,add _ he _ hm,fun j hj hz => ?_⟩
      rw [map_add, LinearMap.add_apply, add_eq_zero_iff_of_nonneg
        (show 0 ≤ extendCharacter N e (v j) from sub he _ (hv j))
        (show 0 ≤ extendCharacter N m (v j) from sub hm _ (hv j))] at hz
      rcases Finset.mem_insert.mp hj with rfl|h'
      · exact (hn hz.2).elim
      · exact ha _ h' hz.1
  obtain ⟨e,he,ha⟩ := aux Finset.univ
  refine ⟨e,he,fun x hx hz m hm => ?_⟩
  have hh : 0 ≤ extendCharacter N e x ∧
      (extendCharacter N e x = 0 → extendCharacter N m x = 0) := by
    apply ConeDual.combInd (v := v) (p := fun y => 0 ≤ extendCharacter N e y ∧
      (extendCharacter N e y = 0 → extendCharacter N m y = 0)) _ _ _ _ hx
    · simp
    · intro a b h g
      rw [map_add,map_add]
      refine ⟨add_nonneg h.1 g.1,fun z => ?_⟩
      obtain ⟨u,t⟩ := (add_eq_zero_iff_of_nonneg h.1 g.1).mp z
      rw [h.2 u,g.2 t,add_zero]
    · intro t a ht h
      simp only [map_smul,smul_eq_mul]
      exact ⟨mul_nonneg ht h.1,fun z => mul_eq_zero.mpr
        ((mul_eq_zero.mp z).imp_right h.2)⟩
    · exact fun i => ⟨sub he _ (hv i),fun z => ha i (Finset.mem_univ i) z m hm⟩
  exact hh.2 hz

lemma reverseFaces (hl : IsLattice N) (hs : RationalPolyhedral σ)
    {ρ : Set (RealSpace N)} (ht : FaceOf τ σ) (hr : FaceOf ρ σ)
    (h : ∀ m ∈ chartMonoid σ, annihilates ρ m → annihilates τ m) : τ ⊆ ρ := by
  obtain ⟨_,e,he,hz,hp⟩ := ConeDual.expose hl hs hr
  intro x hx
  by_contra hn
  exact (hp x ⟨ConeDual.faceSub ht hx,hn⟩).ne' (h e he hz x hx)

theorem faces : ToricOrbitsSpec.faces.{u} := by
  intro N _ hl σ hs F sub h0 ha
  have add := fun a (h : a ∈ F) b (g : b ∈ F) => (ha a (sub h) b (sub g)).mpr ⟨h,g⟩
  obtain ⟨e,he,hz⟩ := commonZero hs.1 F sub h0 add
  let τ := {x ∈ σ | extendCharacter N e x = 0}
  have ht : FaceOf τ σ := ⟨_,sub he,rfl⟩
  have eq : F = {m ∈ chartMonoid σ | annihilates τ m} := by
    ext m
    refine ⟨fun h => ⟨sub h,fun x hx => hz _ hx.1 hx.2 m h⟩,fun h => ?_⟩
    obtain ⟨n,hn⟩ := Gordan.shift hs.1 (sub he) (-m) (by
      intro x hx h'
      rw [map_neg,LinearMap.neg_apply,h.2 x ⟨hx,h'⟩,neg_zero])
    have H : n • e ∈ F := by
      clear hn
      induction n with
      | zero => simpa using h0
      | succ n ih => rw [succ_nsmul]; exact add _ ih _ he
    exact ((ha _ h.1 _ hn).mp (by rw [← add_assoc,add_neg_cancel,zero_add]; exact H)).1
  refine ⟨τ,⟨ht,eq⟩,fun ρ h => ?_⟩
  have E := eq.symm.trans h.2
  exact Set.Subset.antisymm
    (reverseFaces hl hs.1 h.1 ht fun m hm h' =>
      (show m ∈ {m ∈ chartMonoid σ | annihilates ρ m} from E ▸
        (show m ∈ {m ∈ chartMonoid σ | annihilates τ m} from ⟨hm,h'⟩)).2)
    (reverseFaces hl hs.1 ht h.1 fun m hm h' =>
      (show m ∈ {m ∈ chartMonoid σ | annihilates τ m} from E.symm ▸
        (show m ∈ {m ∈ chartMonoid σ | annihilates ρ m} from ⟨hm,h'⟩)).2)

lemma extendComp {P : Type u} [AddCommGroup P] (f : N →ₗ[ℤ] P)
    (m : Character P) (x : RealSpace N) :
    extendCharacter N (m.comp f) x = extendCharacter P m (realMap f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a => rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

lemma annihilatesKer {m : Character N} (h : annihilates τ m) :
    spanLattice τ ≤ LinearMap.ker m := by
  have le : Submodule.span ℝ τ ≤ LinearMap.ker (extendCharacter N m) :=
    Submodule.span_le.mpr (fun _ hx => h _ hx)
  intro a ha
  have hz : pairing (extendCharacter N m) (toReal N a) = 0 := le ha
  rw [pairing_lattice] at hz
  exact_mod_cast (show (m a : ℝ) = 0 from hz)

lemma compInjective (τ : Set (RealSpace N)) :
    Function.Injective (fun n : Character (OrbitLattice τ) => n.comp (spanLattice τ).mkQ) := by
  intro a b h
  apply LinearMap.ext; intro x
  obtain ⟨y,rfl⟩ := (spanLattice τ).mkQ_surjective x
  exact LinearMap.congr_fun h y

theorem characters : ToricOrbitsSpec.characters.{u} := by
  intro N _ hl τ ht
  constructor
  · intro m
    constructor
    · intro h
      refine ⟨(spanLattice τ).liftQ m (annihilatesKer h),rfl,fun n hn => ?_⟩
      exact compInjective τ hn
    · rintro ⟨n,rfl,_⟩ x hx
      rw [extendComp,show realMap (spanLattice τ).mkQ x = 0 from ConeDual.projZero ht hx,
        map_zero]
  · let := (ConeDual.quotientLattice hl τ).2
    obtain ⟨s,hs⟩ := Module.projective_lifting_property _ LinearMap.id
      (spanLattice τ).mkQ_surjective
    refine ⟨Module.Dual.transpose s,fun n => ?_⟩
    change (n.comp (spanLattice τ).mkQ).comp s = n
    rw [LinearMap.comp_assoc,hs,LinearMap.comp_id]

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra
variable {k : Type u} [Field k] {Δ Θ : Set (Set (RealSpace N))}
  {A : Model k Δ} {i : ∀ τ ∈ Δ, torus k (OrbitLattice τ) ⟶ A.X}

lemma orbitChart (H : OrbitFamily A i) (ht : τ ∈ Δ) (hs : σ ∈ Δ) (hts : FaceOf τ σ) :
    ∃ r : chartRing k σ →ₐ[k] Laurent k (Character (OrbitLattice τ)),
      (i τ ht).left = Spec.map (CommRingCat.ofHom r.toRingHom) ≫ A.j σ hs ∧
      ∀ (m : chartMonoid σ) (c : k),
        (annihilates τ m.val → ∃ n : Character (OrbitLattice τ),
          n.comp (spanLattice τ).mkQ = m.val ∧ r (single m c) = single n c) ∧
        (¬ annihilates τ m.val → r (single m c) = 0) := by
  obtain ⟨B,b,_,hb,_,h⟩ := (H.2 τ ht).2.2.1
  obtain ⟨r,_,hr,hp⟩ := h σ hs hts
  let ρ := ConeDual.proj τ '' σ
  have hρ : ρ ∈ star Δ τ := ⟨σ,hs,hts,rfl⟩
  refine ⟨(inclusion k (chartMonoid ρ)).comp r,?_,fun m c => ?_⟩
  · rw [← hb,Over.comp_left,← B.onChart ρ hρ,Category.assoc,hp.w,
      ← Category.assoc,← Spec.map_comp]
    rfl
  · change (_ → ∃ n, _ ∧ inclusion k _ (r (single m c)) = _) ∧
      (_ → inclusion k _ (r (single m c)) = 0)
    rw [show single m c = c • single m (1:k) by simp,map_smul,map_smul]
    constructor
    · intro hm
      obtain ⟨n,hn,e⟩ := (hr m).1 hm
      exact ⟨n.val,hn,by rw [e,inclusion_single]; simp⟩
    · intro hm
      rw [(hr m).2 hm,map_zero,smul_zero]

lemma minimalCone (H : IsFan Θ) (hex : ∃ σ ∈ Θ, τ ⊆ σ) :
    ∃ ρ ∈ Θ, τ ⊆ ρ ∧ ∀ σ ∈ Θ, τ ⊆ σ → ρ ⊆ σ := by
  have hf : {σ ∈ Θ | τ ⊆ σ}.Finite := H.2.1.1.subset fun _ h => h.1
  obtain ⟨s,h,m⟩ := hf.isPWO.exists_minimal (show {σ ∈ Θ | τ ⊆ σ}.Nonempty by
    obtain ⟨a,b,c⟩ := hex; exact ⟨a,b,c⟩)
  refine ⟨s,h.1,h.2,fun σ hs hσ => ?_⟩
  exact Set.Subset.trans (m (y := s ∩ σ)
    ⟨ToricCharts.common H h.1 hs,Set.subset_inter h.2 hσ⟩ Set.inter_subset_left)
    Set.inter_subset_right

lemma quotientMap (h : τ ⊆ σ) :
    ∃ f : OrbitLattice τ →ₗ[ℤ] OrbitLattice σ,
      f.comp (spanLattice τ).mkQ = (spanLattice σ).mkQ := by
  have le : spanLattice τ ≤ LinearMap.ker (spanLattice σ).mkQ := by
    rw [Submodule.ker_mkQ]
    intro a ha
    exact (show toReal N a ∈ Submodule.span ℝ σ from Submodule.span_mono h ha)
  exact ⟨(spanLattice τ).liftQ _ le,rfl⟩

set_option maxHeartbeats 800000 in
theorem refinement : ToricOrbitsSpec.refinement.{u} := by
  intro k _ N _ Δ Θ A B i j hi hj sub p hp τ ht
  obtain ⟨ρ,hr,htr,hmin⟩ := minimalCone B.fan (sub.1 _ ht)
  obtain ⟨f,hf⟩ := quotientMap htr
  refine ⟨ρ,hr,htr,hmin,f,hf,?_⟩
  have h : Set.MapsTo (realMap (LinearMap.id : N →ₗ[ℤ] N)) τ ρ := by
    rw [realMap,LinearMap.baseChange_id]
    exact fun _ hx => htr hx
  obtain ⟨a,ha,ea⟩ := orbitChart hi ht ht (ConeDual.selfFace τ)
  obtain ⟨b,hb,eb⟩ := orbitChart hj hr hr (ConeDual.selfFace ρ)
  obtain ⟨r,er,he⟩ := hp.2.2.1 τ ht ρ hr h
  rw [ha,hb,Category.assoc,he,← Category.assoc,← Category.assoc,← Spec.map_comp,
    ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    change a (r (single m c)) =
      mapDomain (Module.Dual.transpose f).toAddMonoidHom (b (single m c))
    obtain ⟨hm,e⟩ := er m c
    rw [e]
    let t : chartMonoid τ := ⟨m.val,hm⟩
    change a (single t c) = _
    by_cases z : annihilates ρ m.val
    · obtain ⟨n,hn,en⟩ := (eb m c).1 z
      obtain ⟨l,hl,el⟩ := (ea t c).1 (fun x hx => z x (htr hx))
      have eq : l = n.comp f := by
        apply compInjective τ
        change l.comp _ = (n.comp f).comp _
        rw [LinearMap.comp_assoc,hf,hn,hl]
      rw [el,en,mapDomain_single,eq]
      rfl
    · have nz : ¬ annihilates τ t.val := by
        intro hz
        have hu : FaceOf {x ∈ ρ | extendCharacter N m.val x = 0} ρ :=
          ⟨_,m.property,rfl⟩
        have le := hmin _ (B.fan.2.1.2.2.1 _ hr _ hu) (fun x hx => ⟨htr hx,hz x hx⟩)
        exact z fun x hx => (le hx).2
      rw [(ea t c).2 nz,(eb m c).2 z,mapDomain_zero]

open ConeDual
open Classical in
def descend (m : chartMonoid σ) (hm : annihilates τ m.val) :
    chartMonoid (proj τ '' σ) := by
  let n := (spanLattice τ).liftQ m.val (annihilatesKer hm)
  refine ⟨n,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change 0 ≤ extendCharacter _ n (realMap _ x)
  rw [← extendComp]
  exact m.property x hx

lemma annAdd (i : τ ⊆ σ) (a b : chartMonoid σ) :
    annihilates τ (a+b).val ↔ annihilates τ a.val ∧ annihilates τ b.val := by
  have H (x) (hx : x ∈ τ) : extendCharacter N (a+b).val x = 0 ↔
      extendCharacter N a.val x = 0 ∧ extendCharacter N b.val x = 0 := by
    change extendCharacter N (a.val+b.val) x = 0 ↔ _
    rw [map_add,LinearMap.add_apply,add_eq_zero_iff_of_nonneg
      (show 0 ≤ extendCharacter N a.val x from a.property x (i hx))
      (show 0 ≤ extendCharacter N b.val x from b.property x (i hx))]
  exact ⟨fun h => ⟨fun x hx => ((H x hx).mp (h x hx)).1,
    fun x hx => ((H x hx).mp (h x hx)).2⟩,
    fun h x hx => (H x hx).mpr ⟨h.1 x hx,h.2 x hx⟩⟩

variable (k)
open Classical in
def starMonomial (i : τ ⊆ σ) :
    Multiplicative (chartMonoid σ) →* chartRing k (proj τ '' σ) where
  toFun m := if h : annihilates τ m.toAdd.val then single (descend m.toAdd h) 1 else 0
  map_one' := by
    change (if h : annihilates τ (0 : chartMonoid σ).val then
      single (descend 0 h) (1:k) else 0) = 1
    have hz : annihilates τ (0 : chartMonoid σ).val := by
      change annihilates τ 0
      simp [annihilates]
    rw [dite_eq_left hz,show descend 0 hz = 0 from Subtype.ext (compInjective τ rfl),one_def]
  map_mul' a b := by
    rw [show (a*b).toAdd = a.toAdd + b.toAdd from rfl]
    by_cases h : annihilates τ (a.toAdd+b.toAdd).val
    · obtain ⟨ha,hb⟩ := (annAdd i _ _).mp h
      rw [dite_eq_left h,dite_eq_left ha,dite_eq_left hb,single_mul_single,one_mul]
      exact congrArg (fun x => single x (1:k)) (Subtype.ext (compInjective τ rfl))
    rw [dite_eq_right h]
    by_cases ha : annihilates τ a.toAdd.val
    · have hb : ¬ annihilates τ b.toAdd.val := fun hb => h ((annAdd i _ _).mpr ⟨ha,hb⟩)
      rw [dite_eq_right hb,mul_zero]
    rw [dite_eq_right ha,zero_mul]

def starRing (i : τ ⊆ σ) : chartRing k σ →ₐ[k] chartRing k (proj τ '' σ) :=
  AddMonoidAlgebra.lift k _ _ (starMonomial k i)

lemma starLive (i : τ ⊆ σ) (m : chartMonoid σ) (c : k) (h : annihilates τ m.val) :
    starRing k i (single m c) = single (descend m h) c := by
  simp [starRing,lift_single,starMonomial,h]

lemma starDead (i : τ ⊆ σ) (m : chartMonoid σ) (c : k) (h : ¬ annihilates τ m.val) :
    starRing k i (single m c) = 0 := by
  simp [starRing,lift_single,starMonomial,h]

lemma starSurjective (ht : RationalPolyhedral τ) (i : τ ⊆ σ) :
    Function.Surjective (starRing k i) := by
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | single m c =>
    let a := ToricCharts.dualMonoid (spanLattice τ).mkQ
      (show Set.MapsTo (proj τ) σ (proj τ '' σ) from Set.mapsTo_image _ _) m
    have ha : annihilates τ a.val := by
      intro x hx
      change extendCharacter N (m.val.comp (spanLattice τ).mkQ) x = 0
      rw [extendComp,show realMap (spanLattice τ).mkQ x = 0 from projZero ht hx,map_zero]
    exact ⟨single a c,by rw [starLive k i a c ha,
      show descend a ha = m from Subtype.ext (compInjective τ rfl)]⟩

variable {ρ : Set (RealSpace N)}

def starChart (i : τ ⊆ σ) : chartSpec k (proj τ '' σ) ⟶ chartSpec k σ :=
  Spec.map (CommRingCat.ofHom (starRing k i).toRingHom)

set_option maxHeartbeats 700000 in
lemma starCompat (i : τ ⊆ σ) (j : τ ⊆ ρ) (e : σ ⊆ ρ) :
    faceMap k (Set.image_mono (f := proj τ) e) ≫ starChart k j =
      starChart k i ≫ faceMap k e := by
  unfold faceMap starChart
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single m c =>
    change restrictRing k (Set.image_mono e) (starRing k j (single m c)) =
      starRing k i (restrictRing k e (single m c))
    simp only [restrictRing,mapDomainAlgHom_apply,mapDomain_single]
    by_cases h : annihilates τ m.val
    · erw [starLive k j m c h,mapDomain_single,starLive k i (⟨m.val,fun x hx => m.property x (e hx)⟩) c h]
      rfl
    · erw [starDead k j m c h,mapDomain_zero,starDead k i (⟨m.val,fun x hx => m.property x (e hx)⟩) c h]

variable {k}
lemma projReflect (H : IsFan Δ) (ht : τ ∈ Δ) (hs : σ ∈ Δ) (hr : ρ ∈ Δ)
    (i : τ ⊆ σ) (j : τ ⊆ ρ) (e : proj τ '' σ ⊆ proj τ '' ρ) : σ ⊆ ρ := by
  intro x hx
  obtain ⟨y,hy,h⟩ := e ⟨x,hx,rfl⟩
  obtain ⟨a,ha,b,hb,hab⟩ := projLift (H.2.1.2.1 _ ht).1 h.symm
  have hxa : x+a ∈ σ ∩ ρ := by
    refine ⟨(genPrimal (H.2.1.2.1 _ hs).1).closed.add hx (i ha),?_⟩
    rw [hab]
    exact (genPrimal (H.2.1.2.1 _ hr).1).closed.add hy (j hb)
  exact (faceAdd (H.2.1.2.2.2 _ hs _ hr).1 hx (i ha) hxa).2

lemma starGlue (A : Model k Δ) (ht : τ ∈ Δ) (B : Model k (star Δ τ)) :
    ∃ c : B.X ⟶ A.X, ∀ σ (hs : σ ∈ Δ) (e : FaceOf τ σ),
      B.j (proj τ '' σ) ⟨σ,hs,e,rfl⟩ ≫ c.left =
        starChart k (faceSub e) ≫ A.j σ hs := by
  have aux (s : Set (RealSpace (OrbitLattice τ))) (h : s ∈ star Δ τ) :
      ∃ p : chartSpec k s ⟶ A.X.left, ∀ σ (hs : σ ∈ Δ) (e : FaceOf τ σ)
        (d : s = proj τ '' σ), p = eqToHom (congrArg (chartSpec k) d) ≫
          starChart k (faceSub e) ≫ A.j σ hs := by
    obtain ⟨ρ,hr,g,rfl⟩ := h
    refine ⟨starChart k (faceSub g) ≫ A.j ρ hr,fun σ hs e d => ?_⟩
    have eq := Set.Subset.antisymm
      (projReflect A.fan ht hr hs (faceSub g) (faceSub e) d.subset)
      (projReflect A.fan ht hs hr (faceSub e) (faceSub g) d.symm.subset)
    subst σ
    simp
  choose p hp using aux
  have eq (σ) (hs : σ ∈ Δ) (e : FaceOf τ σ) :
      p (proj τ '' σ) ⟨σ,hs,e,rfl⟩ = starChart k (faceSub e) ≫ A.j σ hs := by
    simpa using hp _ ⟨σ,hs,e,rfl⟩ σ hs e rfl
  have compat : ∀ s hs t ht (i : t ⊆ s), faceMap k i ≫ p s hs = p t ht := by
    rintro _ ⟨ρ,hr,g,rfl⟩ _ ⟨σ,hs,e,rfl⟩ i
    have d := projReflect A.fan ht hs hr (faceSub e) (faceSub g) i
    rw [eq ρ hr g,eq σ hs e,← Category.assoc,starCompat k (faceSub e) (faceSub g) d,
      Category.assoc,A.restrict]
  obtain ⟨c,hc,_⟩ := ToricCharts.atlasDesc B.toAtlas p compat
  have over : c ≫ A.X.hom = B.X.hom := by
    apply (ToricCharts.atlasCover B.toAtlas).hom_ext
    rintro ⟨_,⟨σ,hs,e,rfl⟩⟩
    change B.j (proj τ '' σ) ⟨σ,hs,e,rfl⟩ ≫ _ = B.j _ _ ≫ _
    erw [← Category.assoc,hc,eq σ hs e,Category.assoc,A.over,B.over]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (starRing k (faceSub e)).commutes x
  exact ⟨Over.homMk c over,fun σ hs e => (hc _ _).trans (eq σ hs e)⟩

lemma chartOverlap (A : Model k Δ) (hs : σ ∈ Δ) (hr : ρ ∈ Δ)
    (x : chartSpec k σ) :
    A.j σ hs x ∈ Set.range (A.j ρ hr) ↔
      x ∈ Set.range (faceMap k (show σ ∩ ρ ⊆ σ from Set.inter_subset_left)) := by
  have h := ToricCharts.common A.fan hs hr
  have := A.immersion σ hs
  constructor
  · intro hx
    have mem : A.j σ hs x ∈ Set.range (A.j (σ ∩ ρ) h) := by
      rw [← A.overlap _ hs _ hr]
      exact ⟨⟨x,rfl⟩,hx⟩
    obtain ⟨y,hy⟩ := mem
    refine ⟨y,(A.j σ hs).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,A.restrict σ hs _ h]
    exact hy
  · rintro ⟨y,rfl⟩
    refine ⟨faceMap k (show σ ∩ ρ ⊆ ρ from Set.inter_subset_right) y,?_⟩
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,A.restrict ρ hr _ h,
      A.restrict σ hs _ h]

lemma starOverlap (A : Model k Δ) (_ht : τ ∈ Δ) (hs : σ ∈ Δ) (hr : ρ ∈ Δ)
    (i : τ ⊆ σ) (x : chartSpec k (proj τ '' σ))
    (hx : A.j σ hs (starChart k i x) ∈ Set.range (A.j ρ hr)) :
    τ ⊆ ρ ∧ x ∈ Set.range (faceMap k
      (Set.image_mono (f := proj τ) (show σ ∩ ρ ⊆ σ from Set.inter_subset_left))) := by
  have h := ToricCharts.common A.fan hs hr
  obtain ⟨e,he⟩ := ToricCharts.exposing A.fan hs h Set.inter_subset_left
  rw [chartOverlap A hs hr,
    (ToricCharts.exposed k (A.fan.2.1.2.1 _ hs).1 Set.inter_subset_left e he).2] at hx
  change starRing k i (single e 1) ∉ (show PrimeSpectrum _ from x).asIdeal at hx
  have z : annihilates τ e.val := by
    by_contra hn
    rw [starDead k i e 1 hn] at hx
    exact hx (Ideal.zero_mem _)
  refine ⟨fun y hy => ((he y (i hy)).mp (z y hy)).2,?_⟩
  have H : ∀ y ∈ proj τ '' σ, extendCharacter _ (descend e z).val y = 0 ↔
      y ∈ proj τ '' (σ ∩ ρ) := by
    rintro _ ⟨y,hy,rfl⟩
    constructor
    · intro hz
      erw [← extendComp (spanLattice τ).mkQ] at hz
      exact ⟨y,(he y hy).mp hz,rfl⟩
    · rintro ⟨a,ha,eq⟩
      erw [← eq,← extendComp (spanLattice τ).mkQ]
      exact (he _ ha.1).mpr ha
  rw [(ToricCharts.exposed k (imageRat _ (A.fan.2.1.2.1 _ hs).1)
    (Set.image_mono Set.inter_subset_left) (descend e z) H).2]
  rw [starLive k i e 1 z] at hx
  exact hx

lemma fanFace (H : IsFan Δ) (ht : τ ∈ Δ) (hs : σ ∈ Δ) (i : τ ⊆ σ) : FaceOf τ σ := by
  simpa [Set.inter_eq_self_of_subset_right i] using (H.2.1.2.2.2 _ hs _ ht).1

variable {B : Model k (star Δ τ)} {c : B.X ⟶ A.X}

def OnStar (A : Model k Δ) (B : Model k (star Δ τ)) (c : B.X ⟶ A.X) : Prop :=
  ∀ σ (hs : σ ∈ Δ) (e : FaceOf τ σ),
      B.j (proj τ '' σ) ⟨σ,hs,e,rfl⟩ ≫ c.left =
        starChart k (faceSub e) ≫ A.j σ hs

lemma starPreimage (ht : τ ∈ Δ) (hc : OnStar A B c) (hr : ρ ∈ Δ) (x : B.X.left)
    (hx : c.left x ∈ Set.range (A.j ρ hr)) :
    ∃ e : FaceOf τ ρ, x ∈ Set.range (B.j (proj τ '' ρ) ⟨ρ,hr,e,rfl⟩) := by
  obtain ⟨_,⟨σ,hs,g,rfl⟩,y,rfl⟩ := B.covers x
  rw [← Scheme.Hom.comp_apply,hc σ hs g,Scheme.Hom.comp_apply] at hx
  obtain ⟨j,z,hz⟩ := starOverlap A ht hs hr (faceSub g) y hx
  have e := fanFace A.fan ht hr j
  have h := ToricCharts.common A.fan hs hr
  have t := fanFace A.fan ht h (Set.subset_inter (faceSub g) j)
  have w : proj τ '' (σ ∩ ρ) ∈ star Δ τ := ⟨_,h,t,rfl⟩
  refine ⟨e,faceMap k (Set.image_mono (f := proj τ)
    (show σ ∩ ρ ⊆ ρ from Set.inter_subset_right)) z,?_⟩
  subst y
  exact congrArg (fun f : chartSpec k (proj τ '' (σ ∩ ρ)) ⟶ B.X.left => f z)
    ((B.restrict _ ⟨ρ,hr,e,rfl⟩ _ w (Set.image_mono Set.inter_subset_right)).trans
      (B.restrict _ ⟨σ,hs,g,rfl⟩ _ w (Set.image_mono Set.inter_subset_left)).symm)

lemma starPullback (ht : τ ∈ Δ) (hc : OnStar A B c) (hs : σ ∈ Δ) (e : FaceOf τ σ) :
    IsPullback (B.j (proj τ '' σ) ⟨σ,hs,e,rfl⟩) (starChart k (faceSub e)) c.left (A.j σ hs) := by
  have := A.immersion _ hs
  have := B.immersion (proj τ '' σ) ⟨σ,hs,e,rfl⟩
  refine (IsOpenImmersion.isPullback _ _ _ _ (hc σ hs e) ?_).flip
  ext x
  change c.left x ∈ Set.range (A.j σ hs) ↔ x ∈ Set.range (B.j _ _)
  constructor
  · exact fun hx => (starPreimage ht hc hs x hx).choose_spec
  · rintro ⟨y,rfl⟩
    exact ⟨starChart k (faceSub e) y,congrArg
      (fun f : chartSpec k (proj τ '' σ) ⟶ A.X.left => f y) (hc σ hs e).symm⟩

set_option backward.isDefEq.respectTransparency false in
lemma starClosed (ht : τ ∈ Δ) (hc : OnStar A B c) : IsClosedImmersion c.left := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (ToricCharts.atlasCover A.toAtlas)
  rintro ⟨σ,hs⟩
  change IsClosedImmersion (Limits.pullback.snd c.left (A.j σ hs))
  by_cases h : FaceOf τ σ
  · rw [← (starPullback ht hc hs h).isoPullback_inv_snd,
      MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
    exact IsClosedImmersion.spec_of_surjective _
      (starSurjective k (A.fan.2.1.2.1 _ ht).1 (faceSub h))
  · have : IsEmpty (Limits.pullback (C := Scheme) c.left (A.j σ hs)) := by
      apply Scheme.isEmpty_pullback
      rw [← Set.subset_compl_iff_disjoint_left]
      rintro _ hx ⟨x,rfl⟩
      exact h (starPreimage ht hc hs x hx).choose
    infer_instance

lemma starClosure (ht : τ ∈ Δ) (hc : OnStar A B c) :
    Set.range c.left = closure (Set.range (B.embedding ≫ c).left) := by
  have := starClosed ht hc
  change Set.range c.left = closure (Set.range (c.left ∘ B.embedding.left))
  rw [Set.range_comp]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact image_closure_subset_closure_image c.left.continuous ⟨x,B.dense x,rfl⟩
  · exact closure_minimal (Set.image_subset_range _ _) c.left.isClosedEmbedding.isClosed_range

lemma orbitIncidence (ht : τ ∈ Δ) (hc : OnStar A B c) (hs : σ ∈ Δ)
    (x : A.X.left) (hx : x ∈ Set.range (B.embedding ≫ c).left) :
    x ∈ Set.range (A.j σ hs) ↔ τ ⊆ σ := by
  obtain ⟨y,rfl⟩ := hx
  constructor
  · intro h
    exact faceSub (starPreimage ht hc hs (B.embedding.left y) h).choose
  · intro h
    have e := fanFace A.fan ht hs h
    have w : proj τ '' σ ∈ star Δ τ := ⟨σ,hs,e,rfl⟩
    have he : (B.embedding ≫ c).left = ToricCharts.torusIn k (proj τ '' σ) ≫
        starChart k h ≫ A.j σ hs := by
      rw [Over.comp_left,← B.onChart _ w,Category.assoc]
      erw [hc σ hs e]
      rfl
    rw [he]
    exact ⟨_,rfl⟩

lemma minimalChart (A : Model k Δ) (x : A.X.left) :
    ∃ τ, ∃ ht : τ ∈ Δ, x ∈ Set.range (A.j τ ht) ∧
      ∀ σ (hs : σ ∈ Δ), x ∈ Set.range (A.j σ hs) → τ ⊆ σ := by
  let S := {σ | ∃ h : σ ∈ Δ, x ∈ Set.range (A.j σ h)}
  have hf : S.Finite := A.fan.2.1.1.subset fun _ h => h.choose
  obtain ⟨τ,⟨ht,hm⟩,hmin⟩ := hf.isPWO.exists_minimal (A.covers x)
  refine ⟨τ,ht,hm,fun σ hs hx => ?_⟩
  have h := ToricCharts.common A.fan ht hs
  exact Set.Subset.trans (hmin (y := τ ∩ σ) ⟨h,by
    rw [← A.overlap _ ht _ hs]; exact ⟨hm,hx⟩⟩ Set.inter_subset_left) Set.inter_subset_right

lemma minimalVanishing (A : Model k Δ) (ht : τ ∈ Δ) (x : PrimeSpectrum (chartRing k τ))
    (h : ∀ σ (hs : σ ∈ Δ), A.j τ ht x ∈ Set.range (A.j σ hs) → τ ⊆ σ)
    (m : chartMonoid τ) (hm : ¬ annihilates τ m.val) : single m (1:k) ∈ x.asIdeal := by
  by_contra hn
  let σ := {z ∈ τ | extendCharacter N m.val z = 0}
  have e : FaceOf σ τ := ⟨_,m.property,rfl⟩
  have hs := A.fan.2.1.2.2.1 _ ht _ e
  have mem : x ∈ Set.range (faceMap k (faceSub e)) := by
    rw [(ToricCharts.exposed k (A.fan.2.1.2.1 _ ht).1 (faceSub e) m
      (fun z hz => ⟨fun u => ⟨hz,u⟩,fun u => u.2⟩)).2]
    exact hn
  obtain ⟨y,rfl⟩ := mem
  have sub := h _ hs ⟨y,by rw [← Scheme.Hom.comp_apply,A.restrict _ ht _ hs]⟩
  exact hm fun z hz => (sub hz).2

open ToricCharts in
lemma starPoint (x : PrimeSpectrum (chartRing k τ))
    (h : ∀ m : chartMonoid τ, ¬ annihilates τ m.val → single m (1:k) ∈ x.asIdeal) :
    x ∈ Set.range (starChart k (Set.Subset.refl τ)) := by
  let i := Set.Subset.refl τ
  let q := (spanLattice τ).mkQ
  have e : Set.MapsTo (realMap q) τ (proj τ '' τ) := Set.mapsTo_image _ _
  let r := dualRing (RingHom.id k) q e
  refine ⟨PrimeSpectrum.comap r x,PrimeSpectrum.ext ?_⟩
  apply Ideal.ext
  intro a
  change r (starRing k i a) ∈ x.asIdeal ↔ a ∈ x.asIdeal
  let p := Ideal.Quotient.mk x.asIdeal
  have eq : p (r (starRing k i a)) = p a := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | single m c =>
      by_cases hz : annihilates τ m.val
      · rw [starLive k i m c hz]
        unfold r
        rw [dual_single]
        rfl
      · rw [starDead k i m c hz,map_zero,map_zero]
        symm
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [show single m c = single 0 c * single m (1:k) by simp [single_mul_single]]
        exact x.asIdeal.mul_mem_left _ (h m hz)
  rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem,eq]

lemma orbitCoversMinimal (ht : τ ∈ Δ) (hc : OnStar A B c) (x : A.X.left)
    (hx : x ∈ Set.range (A.j τ ht))
    (h : ∀ σ (hs : σ ∈ Δ), x ∈ Set.range (A.j σ hs) → τ ⊆ σ) :
    x ∈ Set.range (B.embedding ≫ c).left := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,hb⟩ := starPoint a (minimalVanishing A ht a h)
  have w : proj τ '' τ ∈ star Δ τ := ⟨_,ht,selfFace τ,rfl⟩
  have ht' := (A.fan.2.1.2.1 _ ht).1
  have eq : proj τ '' τ = {0} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact projZero ht' hy
    · rintro _ rfl
      exact ⟨0,(genPrimal ht').closed.zero,map_zero _⟩
  have : IsIso (ToricCharts.torusIn k (proj τ '' τ)) := by
    rw [eq]
    exact ToricCharts.zero_iso _ _
  have he : (B.embedding ≫ c).left = ToricCharts.torusIn k (proj τ '' τ) ≫
      starChart k (Set.Subset.refl τ) ≫ A.j τ ht := by
    rw [Over.comp_left,← B.onChart _ w,Category.assoc]
    erw [hc τ ht (selfFace τ)]
    rfl
  rw [he]
  refine ⟨inv (ToricCharts.torusIn k (proj τ '' τ)) b,?_⟩
  rw [← Scheme.Hom.comp_apply,IsIso.inv_hom_id_assoc,Scheme.Hom.comp_apply,hb]

open ToricCharts CartesianMonoidalCategory ModObj
open scoped CategoryTheory.Obj

def orbitIn (k : Type u) [Field k] (τ : Set (RealSpace N)) :
    torus k (OrbitLattice τ) ⟶ chartOver k τ :=
  torusChart k (proj τ '' τ) ≫ Over.homMk (starChart k (Set.Subset.refl τ)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact (starRing k (Set.Subset.refl τ)).commutes)

lemma orbitFactor (ht : τ ∈ Δ) (hc : OnStar A B c) :
    B.embedding ≫ c = orbitIn k τ ≫ chartIn A.toAtlas ht := by
  apply Over.OverMorphism.ext
  have w : proj τ '' τ ∈ star Δ τ := ⟨_,ht,selfFace τ,rfl⟩
  rw [Over.comp_left,← B.onChart _ w,Category.assoc]
  erw [hc τ ht (selfFace τ),← Category.assoc]
  rfl

variable {Z : SchemeOverRing k}

lemma orbitEval (y : Z ⟶ torus k (OrbitLattice τ)) (m : chartMonoid τ) :
    evalPoint (y ≫ orbitIn k τ) (.ofAdd m) =
      sectionsMap y.left (inclusion k (chartMonoid (proj τ '' τ))
        (starRing k (Set.Subset.refl τ) (single m 1))) := by
  change sectionsMap (y.left ≫ torusIn k (proj τ '' τ) ≫ starChart k (Set.Subset.refl τ))
    (single m 1) = _
  unfold torusIn starChart
  rw [← Category.assoc,sections_comp,RingHom.comp_apply,sections_comp,RingHom.comp_apply]
  rfl

lemma orbitTranslate (A : Model k Δ) (ht : τ ∈ Δ)
    (d y : Z ⟶ torus k (OrbitLattice τ)) (g : Z ⟶ torus k N)
    (hd : ∀ m, evalPoint d m = 1)
    (hy : ∀ n : Character (OrbitLattice τ), evalPoint y (.ofAdd n) =
      evalPoint g (.ofAdd (n.comp (spanLattice τ).mkQ))) :
    letI := A.group
    letI := A.action
    lift g (d ≫ orbitIn k τ ≫ chartIn A.toAtlas ht) ≫ leftMap _ A.X =
      y ≫ orbitIn k τ ≫ chartIn A.toAtlas ht := by
  let := A.group
  let := A.action
  obtain ⟨z,hz,he⟩ := A.coaction τ ht Z g (d ≫ orbitIn k τ)
  have eq : z = y ≫ orbitIn k τ := by
    apply evalPoint_inj
    apply MonoidHom.ext
    intro a
    let m := a.toAdd
    change evalPoint z (.ofAdd m) = evalPoint (y ≫ orbitIn k τ) (.ofAdd m)
    have e : evalPoint z (.ofAdd m) =
        evalPoint g (.ofAdd m.val) * evalPoint (d ≫ orbitIn k τ) (.ofAdd m) := he m
    rw [e,orbitEval,orbitEval]
    by_cases h : annihilates τ m.val
    · rw [starLive _ _ _ _ h,inclusion_single]
      change evalPoint g (.ofAdd m.val) * evalPoint d (.ofAdd (descend m h).val) =
        evalPoint y (.ofAdd (descend m h).val)
      rw [hd,mul_one,hy]
      rfl
    · rw [starDead _ _ _ _ h,map_zero,map_zero,map_zero,mul_zero]
  subst z
  rw [← Category.assoc d,← Category.assoc y]
  exact Over.OverMorphism.ext hz.symm

lemma transitive (ht : τ ∈ Δ) (hc : OnStar A B c) :
    letI := A.group
    letI := A.action
    ∃ d : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ torus k (OrbitLattice τ),
       (∀ m : Character (OrbitLattice τ), readChar d.left (chi k m) = 1) ∧
       ∀ (Z : SchemeOverRing k) (x : Z ⟶ A.X),
         (∃ y, y ≫ (B.embedding ≫ c) = x) ↔
         ∃ g : Z ⟶ torus k N,
           lift g (Over.homMk Z.hom (by simp) ≫ d ≫ (B.embedding ≫ c)) ≫ leftMap _ A.X = x := by
  let D : SchemeOverRing k := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  obtain ⟨d,hd⟩ := evalPoint_surj (U := D) (M := Character (OrbitLattice τ)) 1
  refine ⟨d,fun m => DFunLike.congr_fun hd (.ofAdd m),fun Z x => ?_⟩
  let u : Z ⟶ D := Over.homMk Z.hom (by simp [D])
  have hu : ∀ m, evalPoint (u ≫ d) m = 1 := by
    intro m
    rw [eval_pre,hd,MonoidHom.one_apply]
    exact map_one (Scheme.Γ.map u.left.op).hom
  rw [orbitFactor ht hc,← Category.assoc (Over.homMk Z.hom _ ) d]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨r,hr⟩ := (characters A.fan.1 (A.fan.2.1.2.1 _ ht).1).2
    obtain ⟨g,hg⟩ := evalPoint_surj ((evalPoint y).comp r.toAddMonoidHom.toMultiplicative)
    refine ⟨g,orbitTranslate A ht _ y g hu ?_⟩
    intro n
    rw [hg]
    change evalPoint y (.ofAdd n) = evalPoint y (.ofAdd (r (n.comp (spanLattice τ).mkQ)))
    rw [hr]
  · rintro ⟨g,rfl⟩
    obtain ⟨y,hy⟩ := evalPoint_surj ((evalPoint g).comp
      (Module.Dual.transpose (spanLattice τ).mkQ).toAddMonoidHom.toMultiplicative)
    refine ⟨y,(orbitTranslate A ht _ y g hu ?_).symm⟩
    intro n
    rw [hy]
    rfl

set_option maxHeartbeats 800000 in
theorem strata : ToricOrbitsSpec.strata.{u} := by
  intro k _ N _ Δ A
  have aux (τ) (ht : τ ∈ Δ) : ∃ B : Model k (star Δ τ), ∃ c : B.X ⟶ A.X,
      OnStar A B c := by
    obtain ⟨B⟩ := construction k (starFan A.fan ht).1
    exact ⟨B,starGlue A ht B⟩
  choose B c hc using aux
  let i := fun τ ht => (B τ ht).embedding ≫ c τ ht
  refine ⟨i,?_,fun τ ht => ?_⟩
  · intro x
    obtain ⟨τ,ht,hx,h⟩ := minimalChart A x
    have H := orbitCoversMinimal ht (hc τ ht) x hx h
    refine ⟨⟨τ,ht⟩,H,?_⟩
    rintro ⟨σ,hs⟩ hy
    exact Subtype.ext (Set.Subset.antisymm
      ((orbitIncidence hs (hc σ hs) ht x hy).mp hx)
      (h σ hs ((orbitIncidence hs (hc σ hs) hs x hy).mpr (Set.Subset.refl σ))))
  · have cl := starClosed ht (hc τ ht)
    refine ⟨?_,fun σ hs => orbitIncidence ht (hc τ ht) hs,
      ⟨B τ ht,c τ ht,cl,rfl,starClosure ht (hc τ ht),?_⟩,transitive ht (hc τ ht)⟩
    · have := (B τ ht).openT
      change IsImmersion ((B τ ht).embedding.left ≫ (c τ ht).left)
      infer_instance
    · intro σ hs e
      refine ⟨starRing k (faceSub e),starSurjective k (A.fan.2.1.2.1 _ ht).1 _,
        fun m => ⟨fun h => ⟨descend m h,rfl,starLive k _ m 1 h⟩,starDead k _ m 1⟩,
        starPullback ht (hc τ ht) hs e⟩

open private clearDenoms from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR01

/-- Localizing a cone chart at all its monomials gives the Laurent algebra. -/
lemma chartLocalization (k : Type u) [Field k] (hl : IsLattice N) (hs : IsCone σ) :
    letI := (inclusion k (chartMonoid σ)).toRingHom.toAlgebra
    IsLocalization (MonoidHom.mrange (AddMonoidAlgebra.of k (chartMonoid σ)))
      (Laurent k (Character N)) := by
  let F := (inclusion k (chartMonoid σ)).toRingHom
  let S := (MonoidHom.mrange (AddMonoidAlgebra.of k (chartMonoid σ)))
  let := F.toAlgebra
  constructor
  constructor
  · rintro ⟨_,m,rfl⟩
    change IsUnit (inclusion k _ (single m.toAdd 1))
    rw [inclusion_single]
    exact chi_isUnit k _
  · apply clearDenoms F S
    intro m c
    obtain ⟨a,ha,b,hb,e⟩ := Gordan.differences hl hs m
    let x : chartMonoid σ := ⟨a,ha⟩
    let y : chartMonoid σ := ⟨b,hb⟩
    refine ⟨(single x c,⟨single y 1,Multiplicative.ofAdd y,rfl⟩),?_⟩
    change single m c * inclusion k _ (single y 1) = inclusion k _ (single x c)
    rw [inclusion_single,inclusion_single,single_mul_single,mul_one]
    exact congrArg (fun t => single t c)
      (show m + b = a from by rw [e,sub_add_cancel])
  · intro x y eq
    exact ⟨1,congrArg ((1 : S).val * ·) (inclusion_injective k _ eq)⟩

/-- The surviving monomials on the star chart are precisely the denominators
in this presentation of the orbit ring. -/
lemma orbitLocalization (k : Type u) [Field k] (H : IsFan Δ) (ht : τ ∈ Δ)
    (hs : σ ∈ Δ) (e : FaceOf τ σ) :
    let ρ := proj τ '' σ
    letI := (inclusion k (chartMonoid ρ)).toRingHom.toAlgebra
    IsLocalization (MonoidHom.mrange (AddMonoidAlgebra.of k (chartMonoid ρ)))
      (Laurent k (Character (OrbitLattice τ))) := by
  have h := (starFan H ht).1
  exact chartLocalization k h.1 (h.2.1.2.1 _ ⟨σ,hs,e,rfl⟩)

end GeoVolumeTwo.ToricOrbits
