import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ChainFan
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.StarProjective
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricSmooth

noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial AddMonoidAlgebra
namespace GeoVolumeTwo.ChainFan
open Toric Chain
universe u
abbrev V (i : ℕ) := toReal N.{u} (v i)
lemma sector_mem {x : RealSpace N.{u}} {i j : ℕ} :
    x ∈ sector i j ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • V i + b • V j := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t 0,t 1,ht _,ht _,by simp [Fin.sum_univ_two,V]⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact ⟨![a,b],by intro z; fin_cases z <;> assumption,by simp [Fin.sum_univ_two,V]⟩

lemma left_mem (i j : ℕ) : V.{u} i ∈ sector i j :=
  sector_mem.mpr ⟨1,0,by norm_num,le_rfl,by simp⟩
lemma right_mem (i j : ℕ) : V.{u} j ∈ sector i j :=
  sector_mem.mpr ⟨0,1,le_rfl,by norm_num,by simp⟩

@[simp] lemma mv (a b : ℤ) (i : ℕ) : m.{u} a b (v i) = a + b*i := by simp [m,v]

lemma dual {i j : ℕ} {t : Character N.{u}} :
    t ∈ chartMonoid (sector i j) ↔ 0 ≤ t (v i) ∧ 0 ≤ t (v j) := by
  constructor
  · intro h
    have a := h _ (left_mem i j)
    have b := h _ (right_mem i j)
    simp only [V,pairing_lattice] at a b
    exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  · rintro ⟨h,g⟩ x hx
    obtain ⟨a,b,ha,hb,rfl⟩ := sector_mem.mp hx
    change 0 ≤ extendCharacter N t _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (by change 0 ≤ pairing _ _; simp [V,h]))
      (mul_nonneg hb (by change 0 ≤ pairing _ _; simp [V,g]))

abbrev S (r : ℕ) := ↥(chartMonoid (sector.{u} 0 r))
def xg (r : ℕ) : S.{u} r := ⟨m 0 1,dual.mpr (by simp)⟩
def yg (r : ℕ) : S.{u} r := ⟨m r (-1),dual.mpr (by simp)⟩
def zg (r : ℕ) : S.{u} r := ⟨m 1 0,dual.mpr (by simp)⟩

def e₂ : N.{u} := ⟨(0,1)⟩
lemma char_ext {s t : Character N.{u}} (h : s (v 0) = t (v 0)) (g : s e₂ = t e₂) :
    s = t := by
  ext z
  have hz : z = z.down.1 • v 0 + z.down.2 • e₂ := by
    apply ULift.ext
    change z.down = z.down.1 • ((1,0) : ℤ × ℤ) + z.down.2 • ((0,1) : ℤ × ℤ)
    simp
  conv_lhs => rw [hz,map_add,map_zsmul,map_zsmul,h,g]
  conv_rhs => rw [hz,map_add,map_zsmul,map_zsmul]

@[simp] lemma me (a b : ℤ) : m.{u} a b e₂ = b := by simp [m,e₂]
lemma value (t : Character N.{u}) (i : ℕ) : t (v i) = t (v 0) + i * t e₂ := by
  have hv : v.{u} i = v 0 + i • e₂ := by
    apply ULift.ext
    change ((1,i) : ℤ × ℤ) = (1,0) + i • ((0,1) : ℤ × ℤ)
    simp
  rw [hv,map_add,map_nsmul,nsmul_eq_mul]

variable {r : ℕ}
def triple (r a b c : ℕ) : S.{u} r := a • xg r + b • yg r + c • zg r
lemma t₁ (r a b c : ℕ) : (triple.{u} r a b c).val (v 0) = b * (r:ℤ) + c := by
  simp [triple,xg,yg,zg]
lemma t₂ (r a b c : ℕ) : (triple.{u} r a b c).val e₂ = (a:ℤ) - b := by
  simp [triple,xg,yg,zg,sub_eq_add_neg]

lemma generate (t : S.{u} r) : ∃ a b c, triple r a b c = t := by
  obtain ⟨h,g⟩ := dual.mp t.property
  rw [value _ r] at g
  by_cases ht : 0 ≤ t.val e₂
  · refine ⟨(t.val e₂).toNat,0,(t.val (v 0)).toNat,Subtype.ext (char_ext ?_ ?_)⟩
    · rw [t₁]; simp [h]
    · rw [t₂]; simp [ht]
  · refine ⟨0,(-t.val e₂).toNat,(t.val (v r)).toNat,Subtype.ext (char_ext ?_ ?_)⟩
    · rw [t₁,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (dual.mp t.property).2,value _ r]
      ring
    · rw [t₂,Int.toNat_of_nonneg (by omega)]; ring

lemma same {A : Type*} [CommMonoid A] {x y z : A} (h : x*y = z^r)
    (a b c d e f : ℕ) (eq : triple.{u} r a b c = triple r d e f) :
    x^a*y^b*z^c = x^d*y^e*z^f := by
  wlog le : a ≤ d generalizing a b c d e f
  · exact (this d e f a b c eq.symm (by omega)).symm
  have h₁ := congrArg (fun t : S r => t.val (v 0)) eq
  have h₂ := congrArg (fun t : S r => t.val e₂) eq
  simp only [t₁] at h₁
  simp only [t₂] at h₂
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  have he : e = b+n := by omega
  subst e
  have hc : c = f + r*n := by
    zify
    push_cast at h₁
    linarith
  rw [hc,pow_add,pow_mul,← h,mul_pow,pow_add,pow_add]
  ac_rfl

lemma descend {A : Type*} [CommMonoid A] {x y z : A} (h : x*y = z^r) :
    ∃ F : Multiplicative (S.{u} r) →* A,
      ∀ a b c, F (.ofAdd (triple r a b c)) = x^a*y^b*z^c := by
  choose a b c hc using (generate.{u} (r := r))
  let g (t : S.{u} r) := x^(a t)*y^(b t)*z^(c t)
  have hg (t : S r) (i j k : ℕ) (he : triple r i j k = t) : g t = x^i*y^j*z^k :=
    same h _ _ _ _ _ _ ((hc t).trans he.symm)
  refine ⟨⟨⟨fun t => g t.toAdd, ?_⟩,?_⟩,fun i j k => hg _ i j k rfl⟩
  · simpa using hg 0 0 0 0 (by simp [triple])
  · intro s t
    change g (s.toAdd + t.toAdd) = g s.toAdd * g t.toAdd
    rw [hg _ (a s.toAdd+a t.toAdd) (b s.toAdd+b t.toAdd) (c s.toAdd+c t.toAdd) (by
      conv_rhs => rw [← hc s.toAdd,← hc t.toAdd]
      simp only [triple,add_smul]; abel)]
    simp only [pow_add,g]
    ac_rfl

variable (k : Type u) [Field k]
def poly (r : ℕ) : P k →ₐ[k] R k r :=
  aeval ![single (xg r) 1, single (yg r) 1, single (zg r) 1]

lemma polyX (r : ℕ) : poly k r (X 0) = single (xg r) 1 := by simp [poly]
lemma polyY (r : ℕ) : poly k r (X 1) = single (yg r) 1 := by simp [poly]
lemma polyZ (r : ℕ) : poly k r (X 2) = single (zg r) 1 := by simp [poly]

lemma onto (r : ℕ) : Function.Surjective (poly k r) := by
  intro p
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | single t d =>
    obtain ⟨a,b,c,rfl⟩ := generate t
    refine ⟨d • (X 0 ^ a * X 1 ^ b * X 2 ^ c),?_⟩
    simp only [map_smul,map_mul,map_pow,polyX,polyY,polyZ,single_pow,single_mul_single,
      one_pow,mul_one,smul_single,smul_eq_mul,triple]

lemma relation (r : ℕ) : xg.{u} r + yg r = r • zg r := by
  apply Subtype.ext
  apply char_ext <;> simp [xg,yg,zg]

lemma kernel (r : ℕ) : RingHom.ker (poly k r) =
    Ideal.span {X 0 * X 1 - X 2 ^ r} := by
  let I : Ideal (P k) := Ideal.span {X 0 * X 1 - X 2 ^ r}
  let q := Ideal.Quotient.mkₐ k I
  have h : q (X 0) * q (X 1) = q (X 2)^r := by
    apply sub_eq_zero.mp
    rw [← map_pow,← map_mul,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨F,hF⟩ := descend.{u} h
  let g := AddMonoidAlgebra.lift k (P k ⧸ I) (S.{u} r) F
  have hg : g.comp (poly k r) = q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simpa [g,poly,lift_single,triple] using hF 1 0 0
    · simpa [g,poly,lift_single,triple] using hF 0 1 0
    · simpa [g,poly,lift_single,triple] using hF 0 0 1
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← hg,AlgHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]
  · rw [Ideal.span_le,Set.singleton_subset_iff]
    change poly k r _ = 0
    rw [map_sub,map_mul,map_pow,polyX,polyY,polyZ,single_mul_single,single_pow,relation]
    simp

lemma inc_single {T : Set (RealSpace N.{u})} (t : chartMonoid T) :
    inclusion k _ (single t 1) = chi k t.val := by
  change mapDomain (chartMonoid T).subtype (single t (1:k)) = _
  rw [mapDomain_single]; rfl

lemma present (r : ℕ) : Presentation k r (poly k r) := by
  refine ⟨?_,?_,?_,onto k r,kernel k r⟩
  · rw [polyX]; exact inc_single k _
  · rw [polyY]; exact inc_single k _
  · rw [polyZ]; exact inc_single k _

theorem presentation : Specs.GeoVolumeTwo.ChainFan.presentation.{u} :=
  fun k _ r _ => ⟨_,present k r⟩

open ConeDual
abbrev D (i : ℕ) := ray (v.{u} i)
abbrev W := RealSpace N.{u}
variable {i j n : ℕ} {F : Set W.{u}}

lemma lattice : IsLattice N.{u} := by
  let e : N.{u} ≃ₗ[ℤ] ℤ × ℤ := ULift.moduleEquiv
  exact ⟨Module.Finite.equiv e.symm,Module.Free.of_equiv e.symm⟩

lemma primitive (i : ℕ) : Primitive (v.{u} i) := by
  constructor
  · intro h
    have := congrArg (fun x : N => x.down.1) h
    exact one_ne_zero (α := ℤ) this
  · intro d z h
    have eq := congrArg (fun x : N => x.down.1) h
    change (1:ℤ) = d • z.down.1 at eq
    rw [nsmul_eq_mul] at eq
    have := congrArg Int.natAbs eq
    rw [Int.natAbs_mul,Int.natAbs_natCast] at this
    exact Nat.eq_one_of_dvd_one ⟨_,this⟩

lemma rat (i j : ℕ) : RationalPolyhedral (sector.{u} i j) := ⟨_,_,rfl⟩
lemma laws (i j : ℕ) : ConeLaws (sector.{u} i j) := (genPrimal (rat i j)).closed
lemma v_ray (i : ℕ) : V.{u} i ∈ D i := ⟨1,zero_le_one,by simp [V]⟩
lemma subL (i j : ℕ) : D.{u} i ⊆ sector i j := by
  rintro _ ⟨a,ha,rfl⟩
  exact (laws i j).scale ha (left_mem i j)
lemma subR (i j : ℕ) : D.{u} j ⊆ sector i j := by
  rintro _ ⟨a,ha,rfl⟩
  exact (laws i j).scale ha (right_mem i j)

lemma ev (a b : ℤ) (i : ℕ) :
    extendCharacter N.{u} (m a b) (V i) = (a:ℝ) + b*i := by
  change pairing _ _ = _
  rw [pairing_lattice,mv]; push_cast; rfl

def cut (i : ℕ) := extendCharacter N.{u} (m (-(i:ℤ)) 1)
@[simp] lemma cutV (i j : ℕ) : cut.{u} i (V j) = (j:ℝ)-i := by
  rw [cut,ev]; push_cast; ring
def ht := extendCharacter N.{u} (m 1 0)
@[simp] lemma htV (i : ℕ) : ht.{u} (V i) = 1 := by simp [ht,ev]

lemma height {x : W.{u}} (hx : x ∈ sector i j) : 0 ≤ ht x ∧ (ht x = 0 ↔ x = 0) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := sector_mem.mp hx
  simp only [map_add,map_smul,htV,smul_eq_mul,mul_one]
  refine ⟨add_nonneg ha hb,fun h => ?_,fun h => ?_⟩
  · simp [show a = 0 by linarith,show b = 0 by linarith]
  · simpa using congrArg ht h

lemma bounds {x : W.{u}} (h : i < j) (hx : x ∈ sector i j) :
    (0 ≤ cut i x ∧ (cut i x = 0 ↔ x ∈ D i)) ∧
    (cut j x ≤ 0 ∧ (cut j x = 0 ↔ x ∈ D j)) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := sector_mem.mp hx
  have lt : (i:ℝ) < j := by exact_mod_cast h
  simp only [map_add,map_smul,cutV,smul_eq_mul,sub_self,mul_zero,zero_add,add_zero]
  refine ⟨⟨mul_nonneg hb (by linarith),fun e => ?_,fun e => ?_⟩,
    ⟨mul_nonpos_of_nonneg_of_nonpos ha (by linarith),fun e => ?_,fun e => ?_⟩⟩
  · have : b = 0 := (mul_eq_zero.mp e).resolve_right (by linarith)
    exact ⟨a,ha,by simp [this,V]⟩
  · obtain ⟨t,_,he⟩ := e
    change _ = t • V i at he
    simpa using congrArg (cut i) he
  · have : a = 0 := (mul_eq_zero.mp e).resolve_right (by linarith)
    exact ⟨b,hb,by simp [this,V]⟩
  · obtain ⟨t,_,he⟩ := e
    change _ = t • V j at he
    simpa using congrArg (cut j) he

lemma faceL (h : i < j) : FaceOf (D.{u} i) (sector i j) :=
  ⟨cut i,fun _ hx => (bounds h hx).1.1,Set.ext fun _ =>
    ⟨fun hx => ⟨subL i j hx,(bounds h (subL i j hx)).1.2.mpr hx⟩,
     fun hx => (bounds h hx.1).1.2.mp hx.2⟩⟩
lemma faceR (h : i < j) : FaceOf (D.{u} j) (sector i j) := by
  refine ⟨-cut j,fun x hx => neg_nonneg.mpr (bounds h hx).2.1,Set.ext fun x => ?_⟩
  simp only [Set.mem_ofPred_eq,pairing,LinearMap.neg_apply,neg_eq_zero]
  exact ⟨fun hx => ⟨subR i j hx,(bounds h (subR i j hx)).2.2.mpr hx⟩,
    fun hx => (bounds h hx.1).2.2.mp hx.2⟩
lemma faceZ (i j : ℕ) : FaceOf ({0} : Set W.{u}) (sector i j) := by
  refine ⟨ht,fun _ hx => (height hx).1,Set.ext fun x => ?_⟩
  exact ⟨fun hx => by rw [Set.mem_singleton_iff.mp hx]; exact ⟨(laws i j).zero,map_zero _⟩,
    fun hx => (height hx.1).2.mp hx.2⟩

lemma overZ (i : ℕ) : coneOver (v.{u} i) {0} = D i := by
  ext x
  simp [coneOver,D,ray]
lemma overD (i j : ℕ) : coneOver (v.{u} i) (D j) = sector i j := by
  ext x
  rw [sector_mem]
  constructor
  · rintro ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a,b,ha,hb,rfl⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩
lemma swap (i j : ℕ) : sector.{u} i j = sector j i := by
  ext x
  rw [sector_mem,sector_mem]
  exact ⟨fun ⟨a,b,h,g,e⟩ => ⟨b,a,g,h,e.trans (add_comm _ _)⟩,
    fun ⟨a,b,h,g,e⟩ => ⟨b,a,g,h,e.trans (add_comm _ _)⟩⟩

lemma zero_only (h : FaceOf F {0}) : F = {0} := by
  refine Set.Subset.antisymm (faceSub h) ?_
  obtain ⟨f,_,rfl⟩ := h
  exact Set.singleton_subset_iff.mpr ⟨rfl,map_zero _⟩

lemma ray_only (h : FaceOf F (D i)) : F = {0} ∨ F = D i := by
  rw [← overZ] at h
  obtain ⟨B,hb,hf⟩ := StarStep.splitFace h (faceGen (rat 0 1) (faceZ 0 1))
  rwa [zero_only hb,overZ] at hf

lemma faces (h : FaceOf F (sector i j)) :
    F = {0} ∨ F = D i ∨ F = D j ∨ F = sector i j := by
  rw [← overD] at h
  obtain ⟨B,hb,hf⟩ := StarStep.splitFace h (faceGen (rat j (j+1)) (faceL (by omega)))
  rcases ray_only hb with rfl|rfl
  · rw [overZ] at hf
    tauto
  · rw [overD] at hf
    tauto

lemma intersect_face {A B C : Set W.{u}} (h : A ⊆ C) (g : FaceOf B C) :
    FaceOf (A ∩ B) A := by
  obtain ⟨f,hf,rfl⟩ := g
  exact ⟨f,fun x hx => hf x (h hx),Set.ext fun x =>
    ⟨fun hx => ⟨hx.1,hx.2.2⟩,fun hx => ⟨hx.1,h hx.1,hx.2⟩⟩⟩

lemma baseFan (hr : 0 < r) : IsFan (base.{u} r) := by
  refine ⟨lattice,⟨?_,?_,?_,?_⟩,faceZ _ _⟩
  · apply (show Set.Finite {{0}, D.{u} 0, D r, sector 0 r} from by simp).subset
    intro A h
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using faces (i := 0) (j := r) h
  · intro A h
    change FaceOf A (sector 0 r) at h
    refine ⟨faceGen (rat _ _) h,fun x hx hn => ?_⟩
    have a := height (faceSub h hx)
    have b := (height (faceSub h hn)).1
    rw [map_neg] at b
    exact a.2.mp (by linarith [a.1])
  · intro A h B g
    rcases faces (i := 0) (j := r) h with rfl|rfl|rfl|rfl
    · rw [zero_only g]; exact faceZ _ _
    · rcases ray_only g with rfl|rfl
      · exact faceZ _ _
      · exact faceL hr
    · rcases ray_only g with rfl|rfl
      · exact faceZ _ _
      · exact faceR hr
    · exact g
  · intro A h B g
    change FaceOf A (sector 0 r) at h
    change FaceOf B (sector 0 r) at g
    exact ⟨intersect_face (faceSub h) g,by rw [Set.inter_comm]; exact intersect_face (faceSub g) h⟩

lemma V_eq (i : ℕ) : V.{u} i = V 0 + (i:ℝ) • toReal N e₂ := by
  have hv : v.{u} i = v 0 + i • e₂ := by
    apply ULift.ext
    change ((1,i) : ℤ × ℤ) = (1,0) + i • ((0,1) : ℤ × ℤ)
    simp
  unfold V
  rw [hv,map_add,map_nsmul,Nat.cast_smul_eq_nsmul]

lemma interp (h : i < j) (g : j < r) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ V.{u} j = a • V i + b • V r := by
  have hi : (i:ℝ) < j := by exact_mod_cast h
  have hj : (j:ℝ) < r := by exact_mod_cast g
  have d := sub_pos.mpr (hi.trans hj)
  let a := ((r:ℝ)-j)/(r-i)
  let b := ((j:ℝ)-i)/(r-i)
  refine ⟨a,b,div_pos (sub_pos.mpr hj) d,div_pos (sub_pos.mpr hi) d,?_⟩
  have s : a+b = 1 := by unfold a b; field_simp; ring
  have t : a*i+b*r = j := by unfold a b; field_simp; ring
  rw [V_eq j,V_eq i,V_eq r,smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,
    ← add_smul,← add_smul,s,t,one_smul]

lemma inside (h : i < j) (g : j < r) : V.{u} j ∈ relint (sector i r) := by
  obtain ⟨a,b,ha,hb,e⟩ := interp.{u} h g
  apply relintOfZero lattice (rat _ _) (sector_mem.mpr ⟨a,b,ha.le,hb.le,e⟩)
  intro f hf hz y hy
  have hi : 0 ≤ f (V i) := hf _ (left_mem _ _)
  have hr : 0 ≤ f (V r) := hf _ (right_mem _ _)
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
  have zi : f (V i) = 0 := by nlinarith [mul_nonneg hb.le hr]
  have zr : f (V r) = 0 := by nlinarith [mul_nonneg ha.le hi]
  obtain ⟨c,d,_,_,rfl⟩ := sector_mem.mp hy
  simp [zi,zr]

def stage (n r : ℕ) := {A : Set W.{u} | A ∈ chain n ∨ FaceOf A (sector n r)}
lemma old (h : F ∈ chain n) : V (n+1) ∉ F := by
  obtain ⟨i,hi,g⟩ := h
  intro hv
  have a := (bounds (Nat.lt_succ_self i) (faceSub g hv)).2.1
  rw [cutV] at a
  have b : (i:ℝ) < n := by exact_mod_cast hi
  push_cast at a
  linarith

lemma off (h : i ≠ j) : V.{u} i ∉ D j := by
  rintro ⟨t,_,he⟩
  change _ = t • V j at he
  have e := congrArg (cut j) he
  simp [sub_eq_zero] at e
  exact h e

lemma step (hr : n+1 < r) (fan : IsFan (stage.{u} n r)) :
    starSubdivision (stage.{u} n r) (v (n+1)) = stage (n+1) r := by
  have hl : n < r := by omega
  have hs : sector.{u} n r ∈ stage n r := Or.inr (selfFace _)
  have hv : V.{u} (n+1) ∈ sector n r := by
    obtain ⟨a,b,ha,hb,e⟩ := interp (Nat.lt_succ_self n) hr
    exact sector_mem.mpr ⟨a,b,ha.le,hb.le,e⟩
  have pl : plane.{u} n ∈ starSubdivision (stage n r) (v (n+1)) :=
    Or.inr ⟨D n,Or.inr (faceL hl),off (by omega),⟨_,hs,hv,subL _ _⟩,
      (swap n (n+1)).trans (overD _ _).symm⟩
  have pr : sector.{u} (n+1) r ∈ starSubdivision (stage n r) (v (n+1)) :=
    Or.inr ⟨D r,Or.inr (faceR hl),off (by omega),⟨_,hs,hv,subR _ _⟩,(overD _ _).symm⟩
  have nf := StarStep.newFan fan (StarStep.latticeNe lattice (primitive (n+1)).1)
  ext C
  constructor
  · rintro (⟨(hc|hc),hn⟩|⟨B,hb,hn,⟨T,ht,hw,hsub⟩,rfl⟩)
    · obtain ⟨s,lt,g⟩ := hc
      exact Or.inl ⟨s,by omega,g⟩
    · rcases faces hc with rfl|rfl|rfl|rfl
      · exact Or.inr (faceZ _ _)
      · exact Or.inl ⟨n,by omega,faceL (Nat.lt_succ_self _)⟩
      · exact Or.inr (faceR hr)
      · exact (hn hv).elim
    · have he : T = sector n r := by
        rcases ht with ho|ho
        · exact (old ho hw).elim
        rcases faces ho with rfl|rfl|rfl|rfl
        · exact (StarStep.latticeNe lattice (primitive _).1 hw).elim
        · exact (off (by omega) hw).elim
        · exact (off (by omega) hw).elim
        · rfl
      subst T
      rcases faces (StarStep.nested fan hb hs hsub) with rfl|rfl|rfl|rfl
      · rw [overZ]; exact Or.inr (faceL hr)
      · rw [overD,swap]; exact Or.inl ⟨n,by omega,selfFace _⟩
      · rw [overD]; exact Or.inr (selfFace _)
      · exact (hn hv).elim
  · rintro (⟨i,hi,hf⟩|hf)
    · by_cases e : i = n
      · subst i; exact nf.2.1.2.2.1 _ pl _ hf
      have ho : C ∈ chain n := ⟨i,by omega,hf⟩
      exact Or.inl ⟨Or.inl ho,old ho⟩
    · exact nf.2.1.2.2.1 _ pr _ hf

lemma stages (hn : n < r) : StarSequence (base.{u} r) (stage n r) ∧ IsFan (stage.{u} n r) := by
  induction n with
  | zero =>
    have h : stage.{u} 0 r = base r := by ext A; simp [stage,chain,base]
    rw [h]
    exact ⟨.refl,baseFan hn⟩
  | succ n ih =>
    obtain ⟨seq,fan⟩ := ih (by omega)
    rw [← step hn fan]
    exact ⟨.next seq (Or.inr (selfFace (sector n r))) (primitive _) (inside (by omega) hn),
      StarStep.newFan fan (StarStep.latticeNe lattice (primitive _).1)⟩

lemma sequence (hr : 0 < r) : StarSequence (base.{u} r) (chain r) ∧ IsFan (chain.{u} r) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have h : stage.{u} n (n+1) = chain (n+1) := by
    ext A
    constructor
    · rintro (⟨i,hi,g⟩|g)
      · exact ⟨i,by omega,g⟩
      · exact ⟨n,by omega,g⟩
    · rintro ⟨i,hi,g⟩
      by_cases e : i = n
      · subst i; exact Or.inr g
      · exact Or.inl ⟨i,by omega,g⟩
  rw [← h]
  exact stages (Nat.lt_succ_self n)

abbrev M (i : ℕ) := ↥(chartMonoid (plane.{u} i))
def ag (i : ℕ) : M.{u} i := ⟨m (i+1) (-1),dual.mpr (by simp)⟩
def bg (i : ℕ) : M.{u} i := ⟨m (-(i:ℤ)) 1,dual.mpr (by simp)⟩

lemma extPlane {x y : Character N.{u}} (i : ℕ)
    (a : x (v i) = y (v i)) (b : x (v (i+1)) = y (v (i+1))) : x = y := by
  rw [value _ i,value y i] at a
  rw [value _ (i+1),value y (i+1)] at b
  push_cast at b
  have h : x e₂ = y e₂ := by linarith
  rw [h] at a
  exact char_ext (add_right_cancel a) h

def fromPair (i : ℕ) : (Fin 2 →₀ ℕ) →+ M.{u} i where
  toFun t := t 0 • ag i + t 1 • bg i
  map_zero' := by simp
  map_add' s t := by simp [add_smul]; abel

lemma evalPair (t : Fin 2 →₀ ℕ) (i : ℕ) :
    (fromPair.{u} i t).val (v i) = (t 0:ℤ) ∧
    (fromPair.{u} i t).val (v (i+1)) = (t 1:ℤ) := by
  simp [fromPair,ag,bg]

lemma pairBij (i : ℕ) : Function.Bijective (fromPair.{u} i) := by
  constructor
  · intro s t h
    have h₁ := (evalPair.{u} s i).1
    have h₂ := (evalPair.{u} s i).2
    rw [h,(evalPair t i).1] at h₁
    rw [h,(evalPair t i).2] at h₂
    ext j
    fin_cases j
    · exact_mod_cast h₁.symm
    · exact_mod_cast h₂.symm
  · intro t
    obtain ⟨a,b⟩ := dual.mp t.property
    let d := Finsupp.equivFunOnFinite.symm ![(t.val (v i)).toNat,(t.val (v (i+1))).toNat]
    refine ⟨d,Subtype.ext (extPlane i ?_ ?_)⟩
    · rw [(evalPair d i).1]; simp [d,a]
    · rw [(evalPair d i).2]; simp [d,b]

def planeEquiv (i : ℕ) : MvPolynomial (Fin 2) k ≃ₐ[k] U k i :=
  domCongr k k (AddEquiv.ofBijective (fromPair i) (pairBij i))

lemma planeX (i : ℕ) : planeEquiv k i (X 0) = single (ag i) 1 := by
  change planeEquiv k i (single (Finsupp.single 0 1) 1) = _
  rw [planeEquiv,domCongr_single]
  change single (fromPair i _) _ = _
  simp [fromPair]
lemma planeY (i : ℕ) : planeEquiv k i (X 1) = single (bg i) 1 := by
  change planeEquiv k i (single (Finsupp.single 1 1) 1) = _
  rw [planeEquiv,domCongr_single]
  change single (fromPair i _) _ = _
  simp [fromPair]

def coords (i : ℕ) : Coordinates k i :=
  ⟨planeEquiv k i,by rw [planeX]; exact inc_single k _,by rw [planeY]; exact inc_single k _⟩

lemma smooth (A : Model k (chain.{u} r)) : Smooth A.X.hom := by
  apply (ToricSmooth.fan A.toAtlas).mpr
  intro T h
  apply (ToricSmooth.chart k A.fan.1 (A.fan.2.1.2.1 T h)).mp
  obtain ⟨i,hi,hf⟩ := h
  have s : Smooth (chartOver k (plane.{u} i)).hom :=
    (ToricSmooth.chart_smooth_iff k _).mpr (Algebra.Smooth.of_equiv (planeEquiv k i))
  obtain ⟨e,he⟩ := ToricCharts.exposing A.fan (show plane i ∈ chain r from ⟨i,hi,selfFace _⟩)
    ⟨i,hi,hf⟩ (faceSub hf)
  have : IsOpenImmersion (faceMap k (faceSub hf)) := (ToricCharts.exposed k (rat _ _) (faceSub hf) e he).1
  rw [← ToricCharts.faceMap_over k (faceSub hf)]
  infer_instance

lemma top_iso (B : Model k (base.{u} r)) :
    IsIso (B.j (sector 0 r) (selfFace _)) := by
  rw [isIso_iff_isOpenImmersion_and_surjective,surjective_iff]
  refine ⟨B.immersion _ _,fun x => ?_⟩
  obtain ⟨T,t,y,rfl⟩ := B.covers x
  change FaceOf T (sector 0 r) at t
  exact ⟨faceMap k (faceSub t) y,congrArg (fun f : chartSpec k T ⟶ B.X.left => f y)
    (B.restrict _ (selfFace _) _ t (faceSub t))⟩

lemma covered (A : Model k (chain.{u} r)) (x : A.X.left) :
    ∃ i < r, ∃ s, x ∈ Set.range (A.j (plane i) s) := by
  obtain ⟨T,t,y,rfl⟩ := A.covers x
  obtain ⟨i,hi,h⟩ := t
  have s : plane.{u} i ∈ chain r := ⟨i,hi,selfFace _⟩
  exact ⟨i,hi,s,faceMap k (faceSub h) y,congrArg (fun f : chartSpec k T ⟶ A.X.left => f y)
    (A.restrict _ s _ ⟨i,hi,h⟩ (faceSub h))⟩

lemma rightCut (r : ℕ) : extendCharacter N.{u} (m r (-1)) = -cut r := by
  unfold cut
  rw [← map_neg]
  congr 1
  apply char_ext <;> simp

lemma leftCut : extendCharacter N.{u} (m 0 1) = cut 0 := by simp [cut]

lemma resolve (hr : 2 ≤ r) : Resolution r (poly k r) := by
  obtain ⟨seq,fan⟩ := sequence.{u} (show 0 < r by omega)
  obtain ⟨A⟩ := ToricCharts.construction k fan
  obtain ⟨B⟩ := ToricCharts.construction k (baseFan.{u} (show 0 < r by omega))
  obtain ⟨_,⟨p,hp,_⟩,H⟩ := StarProjective.projective A B seq
  obtain ⟨proper,_,_,proj,unch⟩ := H p hp
  refine ⟨A,B,p,hp,smooth k A,proper,proj,⟨_,top_iso k B⟩,covered k A,?_⟩
  intro z
  have pos : 0 < r := by omega
  fin_cases z
  · have s : D.{u} 0 ∈ chain r := ⟨0,pos,faceL (by omega)⟩
    refine ⟨subL 0 r,s,faceL pos,?_,unch _ _ _⟩
    change principal _ (poly k r (X 0))
    rw [polyX]
    apply (ToricCharts.exposed k (rat 0 r) (subL 0 r) (xg r) ?_).2
    intro x hx
    change extendCharacter N (m 0 1) x = 0 ↔ _
    rw [leftCut]
    exact (bounds pos hx).1.2
  · have s : D.{u} r ∈ chain r := by
      refine ⟨r-1,by omega,?_⟩
      rw [plane,Nat.sub_add_cancel (by omega : 1 ≤ r)]
      exact faceR (by omega)
    refine ⟨subR 0 r,s,faceR pos,?_,unch _ _ _⟩
    change principal _ (poly k r (X 1))
    rw [polyY]
    apply (ToricCharts.exposed k (rat 0 r) (subR 0 r) (yg r) ?_).2
    intro x hx
    change extendCharacter N (m r (-1)) x = 0 ↔ _
    rw [rightCut,LinearMap.neg_apply,neg_eq_zero]
    exact (bounds pos hx).2.2

lemma inBase (hr : 0 < r) (hi : i ≤ r) : V.{u} i ∈ sector 0 r := by
  rcases eq_or_ne i 0 with rfl|h
  · exact left_mem _ _
  rcases hi.eq_or_lt with rfl|lt
  · exact right_mem _ _
  obtain ⟨a,b,ha,hb,e⟩ := interp (Nat.pos_of_ne_zero h) lt
  exact sector_mem.mpr ⟨a,b,ha.le,hb.le,e⟩

lemma planeSub (hi : i < r) : plane.{u} i ⊆ sector 0 r := by
  intro x hx
  obtain ⟨a,b,ha,hb,rfl⟩ := sector_mem.mp hx
  have h := laws.{u} 0 r
  exact h.add (h.scale ha (inBase (by omega) hi.le)) (h.scale hb (inBase (by omega) hi))

def resExp {T : Set W.{u}} (h : F ⊆ T) (t : chartMonoid T) : chartMonoid F :=
  ⟨t.val,fun x hx => t.property x (h hx)⟩
lemma resSingle {T : Set W.{u}} (h : F ⊆ T) (t : chartMonoid T) :
    restrictRing k h (single t 1) = single (resExp h t) 1 := by
  unfold restrictRing
  change mapDomain _ (single t (1:k)) = _
  rw [mapDomain_single]; rfl

lemma coordA (i : ℕ) : (coords k i).a = single (ag i) 1 := planeX _ _
lemma coordB (i : ℕ) : (coords k i).b = single (bg i) 1 := planeY _ _

lemma fiberIdeal {A : Type*} [CommRing A] (a b : A) (hr : 2 ≤ r) (hi : i < r) :
    Ideal.span {a^i*b^(i+1), a^(r-i)*b^(r-(i+1)), a*b} =
    Ideal.span {if i = 0 then b else if i+1 = r then a else a*b} := by
  have ha : a ∣ a^(r-i) := dvd_pow_self _ (by omega)
  have hb : b ∣ b^(i+1) := dvd_pow_self _ (by omega)
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    apply Ideal.mem_span_singleton.mpr
    rcases hx with rfl|rfl|hx
    · split_ifs with e g
      · exact dvd_mul_of_dvd_right hb _
      · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      · exact mul_dvd_mul (dvd_pow_self _ (by omega)) hb
    · split_ifs with e g
      · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
      · exact dvd_mul_of_dvd_left ha _
      · exact mul_dvd_mul ha (dvd_pow_self _ (by omega))
    · rw [Set.mem_singleton_iff.mp hx]
      split_ifs <;> simp
  · rw [Ideal.span_le,Set.singleton_subset_iff]
    apply Ideal.subset_span
    split_ifs with e g
    · subst i; simp
    · simp [g,show r-i = 1 by omega]
    · simp

lemma localEq (hr : 2 ≤ r) (hi : i < r) :
    let g := (restrictRing k (planeSub hi)).comp (poly k r)
    let a := (coords k i).a
    let b := (coords k i).b
    g (X 0) = a^i*b^(i+1) ∧ g (X 1) = a^(r-i)*b^(r-(i+1)) ∧ g (X 2) = a*b ∧
    Ideal.span {g (X 0), g (X 1), g (X 2)} =
      Ideal.span {if i = 0 then b else if i+1 = r then a else a*b} := by
  dsimp only
  have hx : resExp (planeSub.{u} hi) (xg r) = i • ag i + (i+1) • bg i := by
    apply Subtype.ext
    apply extPlane i <;> simp [resExp,xg,ag,bg]
  have hy : resExp (planeSub.{u} hi) (yg r) = (r-i) • ag i + (r-(i+1)) • bg i := by
    apply Subtype.ext
    apply extPlane i <;> simp [resExp,yg,ag,bg,Nat.cast_sub hi.le,Nat.cast_sub (show i+1 ≤ r from hi)]
    <;> ring
  have hz : resExp (planeSub.{u} hi) (zg r) = ag i + bg i := by
    apply Subtype.ext
    apply extPlane i <;> simp [resExp,zg,ag,bg]
  simp only [AlgHom.comp_apply,polyX,polyY,polyZ,coordA,coordB,resSingle,hx,hy,hz]
  have H := fiberIdeal (single (ag.{u} i) (1:k)) (single (bg i) 1) hr hi
  simp only [single_pow,single_mul_single,one_pow,mul_one] at H ⊢
  exact ⟨trivial,trivial,trivial,H⟩

lemma adjacent (i : ℕ) : plane.{u} i ∩ plane (i+1) = D (i+1) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hl,hr⟩
    have a := (bounds (Nat.lt_succ_self _) hl).2
    have b := (bounds (Nat.lt_succ_self _) hr).1
    exact a.2.mp (le_antisymm a.1 b.1)
  · exact Set.subset_inter (subR _ _) (subL _ _)

lemma apart (h : i+1 < j) : plane.{u} i ∩ plane j = {0} := by
  apply Set.Subset.antisymm
  · rintro x ⟨hl,hr⟩
    have a := (bounds (Nat.lt_succ_self _) hl).2.1
    obtain ⟨s,t,hs,ht',rfl⟩ := sector_mem.mp hr
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,cutV,cutV] at a
    have g : (0:ℝ) < (j:ℝ) - (↑(i+1:ℕ):ℝ) := sub_pos.mpr (by exact_mod_cast h)
    have f : (0:ℝ) < (↑(j+1:ℕ):ℝ) - (↑(i+1:ℕ):ℝ) := sub_pos.mpr (by exact_mod_cast (show i+1 < j+1 by omega))
    have e : s = 0 := by nlinarith [mul_nonneg ht' f.le]
    have d : t = 0 := by nlinarith [mul_nonneg hs g.le]
    simp [e,d]
  · exact Set.singleton_subset_iff.mpr ⟨(laws _ _).zero,(laws _ _).zero⟩

lemma bothOpen (h : F ⊆ plane i) (e : F = {0}) :
    principal h ((coords k i).a * (coords k i).b) := by
  rw [coordA,coordB,single_mul_single,mul_one]
  apply (ToricCharts.exposed k (rat _ _) h (ag i + bg i) ?_).2
  intro x hx
  have he : (ag.{u} i + bg i).val = m 1 0 := by
    apply char_ext <;> simp [ag,bg]
  rw [he,e]
  exact (height hx).2

lemma firstOpen (h : F ⊆ plane i) (e : F = D (i+1)) :
    principal h (coords k i).a := by
  rw [coordA]
  apply (ToricCharts.exposed k (rat _ _) h (ag i) ?_).2
  intro x hx
  have he : (ag.{u} i).val = m (↑(i+1:ℕ)) (-1) := by simp [ag]
  rw [he,rightCut,LinearMap.neg_apply,neg_eq_zero,e]
  exact (bounds (Nat.lt_succ_self _) hx).2.2

lemma secondOpen (h : F ⊆ plane i) (e : F = D i) :
    principal h (coords k i).b := by
  rw [coordB]
  apply (ToricCharts.exposed k (rat _ _) h (bg i) ?_).2
  intro x hx
  rw [e]
  exact (bounds (Nat.lt_succ_self _) hx).1.2

lemma transition (l : F ⊆ plane i) (h : F ⊆ plane (i+1)) :
    restrictRing k l (coords k i).a * restrictRing k h (coords k (i+1)).b = 1 ∧
    restrictRing k h (coords k (i+1)).a =
      restrictRing k l ((coords k i).a^2*(coords k i).b) := by
  have a : resExp l (ag i) + resExp h (bg (i+1)) = 0 := by
    apply Subtype.ext
    apply char_ext <;> simp [ag,bg,resExp]
  have b : resExp h (ag (i+1)) = 2 • resExp l (ag i) + resExp l (bg i) := by
    apply Subtype.ext
    apply char_ext <;> simp [ag,bg,resExp]; ring
  simp only [coordA,coordB,resSingle,single_pow,single_mul_single,
    one_pow,mul_one,a,b,AddMonoidAlgebra.one_def]
  exact ⟨trivial,rfl⟩

lemma axes (hr : 2 ≤ r) : AxisCharts r (poly k r) (coords k) := by
  refine ⟨fun i hi => ⟨planeSub hi,localEq k hr hi⟩,?_,?_⟩
  · intro i _
    dsimp only
    exact ⟨adjacent _,firstOpen k _ (adjacent _),secondOpen k _ (adjacent _),transition k _ _⟩
  · intro i j h _
    exact ⟨apart h,bothOpen k _ (apart h),bothOpen k _ (apart h)⟩

theorem resolution : Specs.GeoVolumeTwo.ChainFan.resolution.{u} := by
  intro k _ r hr
  exact ⟨(sequence (by omega : 0 < r)).1,poly k r,present k r,resolve k hr,coords k,axes k hr⟩

/-- Local equation of the j-th divisor in plane i. The interior indices
are 1 through r-1. The two outer indices describe the boundary divisors. -/
def equation (j i : ℕ) : U k i :=
  if j = i then (coords k i).a else if j = i+1 then (coords k i).b else 1

lemma exceptionalProduct (hr : 2 ≤ r) (hi : i < r) :
    (∏ j ∈ Finset.Ioo 0 r, equation k j i) =
    if i = 0 then (coords k i).b else if i+1 = r then (coords k i).a
      else (coords k i).a * (coords k i).b := by
  have fac (j : ℕ) : equation k j i =
      (if i = j then (coords k i).a else 1) * (if i+1 = j then (coords k i).b else 1) := by
    unfold equation
    split_ifs <;> first | omega | simp
  simp_rw [fac,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_Ioo]
  split_ifs <;> first | omega | simp

lemma unitOnTorus (j : ℕ) (h : F ⊆ plane i) (hf : F ⊆ {0}) :
    IsUnit (restrictRing k h (equation k j i)) := by
  have aux (t : M.{u} i) : IsUnit (restrictRing k h (single t 1)) := by
    rw [resSingle]
    have neg : -t.val ∈ chartMonoid F := by
      intro x hx
      rw [Set.mem_singleton_iff.mp (hf hx)]
      simp [pairing]
    refine isUnit_iff_exists_inv.mpr ⟨single (⟨_,neg⟩ : chartMonoid F) 1,?_⟩
    rw [single_mul_single,show resExp h t + (⟨_,neg⟩ : chartMonoid F) = 0 from
      Subtype.ext (add_neg_cancel _),mul_one,AddMonoidAlgebra.one_def]
  unfold equation
  rw [coordA,coordB]
  split_ifs
  · exact aux _
  · exact aux _
  · simp

lemma equationOverlap (j : ℕ) (l : F ⊆ plane i) (h : F ⊆ plane n) :
    Associated (restrictRing k l (equation k j i)) (restrictRing k h (equation k j n)) := by
  wlog hn : i ≤ n generalizing i n
  · exact (this h l (by omega)).symm
  rcases hn.eq_or_lt with rfl|lt
  · exact Associated.refl _
  rcases (show i+1 ≤ n from lt).eq_or_lt with rfl|gt
  · obtain ⟨inv,tr⟩ := transition k l h
    have a := associated_one_of_mul_eq_one _ inv
    have b := associated_one_of_mul_eq_one _ ((mul_comm _ _).trans inv)
    by_cases e : j = i
    · subst j; simpa [equation,show i ≠ i+1+1 by omega] using a
    by_cases f : j = i+1
    · subst j
      rw [map_mul,map_pow] at tr
      simp [equation,tr]
      exact associated_unit_mul_right _ _ ((associated_one_iff_isUnit.mp a).pow 2)
    by_cases g : j = i+1+1
    · subst j; simpa [equation,e,f] using b.symm
    simp [equation,e,f,g]
  · have hf := Set.subset_inter l h
    rw [apart gt] at hf
    exact (associated_one_iff_isUnit.mpr (unitOnTorus k j l hf)).trans
      (associated_one_iff_isUnit.mpr (unitOnTorus k j h hf)).symm

lemma componentIdeals (j : ℕ) (l : F ⊆ plane i) (h : F ⊆ plane n) :
    Ideal.span {restrictRing k l (equation k j i)} =
      Ideal.span {restrictRing k h (equation k j n)} := by
  obtain ⟨u,e⟩ := equationOverlap k j l h
  rw [← e,mul_comm,Ideal.span_singleton_mul_left_unit u.isUnit]

/-- The ring homomorphism used in localEq induces the actual restriction
of the toric morphism on every maximal chart. -/
lemma chartMap (A : Model k (chain.{u} r)) (B : Model k (base.{u} r))
    (p : A.X.left ⟶ B.X.left) (hp : Induced A B (RingHom.id k) LinearMap.id p) (hi : i < r) :
    A.j (plane i) ⟨i,hi,selfFace _⟩ ≫ p =
      faceMap k (planeSub hi) ≫ B.j (sector 0 r) (selfFace _) := by
  have h : Set.MapsTo (realMap (LinearMap.id : N.{u} →ₗ[ℤ] N)) (plane i) (sector 0 r) := by
    rw [realMap,LinearMap.baseChange_id]
    exact fun _ hx => planeSub hi hx
  obtain ⟨f,hf,e⟩ := hp.2.2.1 _ ⟨i,hi,selfFace _⟩ _ (selfFace (sector 0 r)) h
  have eq : f = (restrictRing k (planeSub hi)).toRingHom := by
    apply RingHom.ext
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single t c =>
      obtain ⟨_,he⟩ := hf t c
      rw [he]
      change _ = mapDomain _ (single t c)
      rw [mapDomain_single]; rfl
  rw [eq] at e
  exact e

lemma exceptionalFiber (hr : 2 ≤ r) (hi : i < r) :
    let g := (restrictRing k (planeSub hi)).comp (poly k r)
    Ideal.span {g (X 0), g (X 1), g (X 2)} =
      Ideal.span {∏ j ∈ Finset.Ioo 0 r, equation k j i} := by
  rw [exceptionalProduct k hr hi]
  exact (localEq k hr hi).2.2.2

/-- On a plane containing two distinct components they are the two
coordinate axes, and every third equation is a unit. -/
lemma crossings {s t : ℕ} (lt : s < t) (hs : ¬ IsUnit (equation k s i))
    (ht' : ¬ IsUnit (equation k t i)) :
    s = i ∧ t = i+1 ∧ equation k s i = (coords k i).a ∧ equation k t i = (coords k i).b ∧
      ∀ j, j ≠ s → j ≠ t → equation k j i = 1 := by
  have only (j : ℕ) (h : ¬ IsUnit (equation k j i)) : j = i ∨ j = i+1 := by
    by_contra! he
    simp [equation,he.1,he.2] at h
  have a := only s hs
  have b := only t ht'
  have e : s = i := by omega
  have f : t = i+1 := by omega
  subst s t
  refine ⟨rfl,rfl,by simp [equation],by simp [equation],?_⟩
  intro j g h
  simp [equation,g,h]

/-- The axis with equation X d = 0 is scheme-theoretically an affine
line with parameter X t. In particular no reduction of the fibre is needed. -/
lemma axisLine (i : ℕ) (d t : Fin 2) (hne : d ≠ t) :
    ∃ q : U k i →ₐ[k] Polynomial k, Function.Surjective q ∧
      q ((coords k i).e (X t)) = Polynomial.X ∧
      RingHom.ker q = Ideal.span {(coords k i).e (X d)} := by
  let e := (coords k i).e
  let q := (aeval (fun j : Fin 2 => if j = d then 0 else (Polynomial.X : Polynomial k))).comp
    e.symm.toAlgHom
  have hd : q (e (X d)) = 0 := by simp [q]
  have ht' : q (e (X t)) = Polynomial.X := by simp [q,hne.symm]
  refine ⟨q,?_,ht',?_⟩
  · have h : q.comp (Polynomial.aeval (e (X t))) = AlgHom.id k (Polynomial k) := by
      apply Polynomial.algHom_ext
      simp [ht']
    exact fun p => ⟨_,DFunLike.congr_fun h p⟩
  · let I : Ideal (U k i) := Ideal.span {e (X d)}
    let π := Ideal.Quotient.mkₐ k I
    let g : Polynomial k →ₐ[k] U k i ⧸ I := Polynomial.aeval (π (e (X t)))
    have hg : (g.comp q).comp e.toAlgHom = π.comp e.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
      rcases (show j = d ∨ j = t by omega) with rfl|rfl
      · rw [hd,map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)).symm
      · rw [ht']; exact Polynomial.aeval_X _
    apply le_antisymm
    · intro p hp
      obtain ⟨x,rfl⟩ := e.surjective p
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change π (e x) = 0
      have h : g (q (e x)) = π (e x) := DFunLike.congr_fun hg x
      rw [← h,RingHom.mem_ker.mp hp,map_zero]
    · rw [Ideal.span_le,Set.singleton_subset_iff]; exact hd

lemma adjacentLines (i : ℕ) :
    (∃ q : U k i →ₐ[k] Polynomial k, Function.Surjective q ∧
      q (coords k i).a = Polynomial.X ∧ RingHom.ker q = Ideal.span {equation k (i+1) i}) ∧
    (∃ q : U k (i+1) →ₐ[k] Polynomial k, Function.Surjective q ∧
      q (coords k (i+1)).b = Polynomial.X ∧
      RingHom.ker q = Ideal.span {equation k (i+1) (i+1)}) := by
  simp only [equation, Nat.succ_ne_self,↓reduceIte]
  exact ⟨axisLine k i 1 0 (by decide),axisLine k (i+1) 0 1 (by decide)⟩

end GeoVolumeTwo.ChainFan
