import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Manifold
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Analysis.Normed.Ring.InfiniteSum
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff
universe u
namespace FourVolumes.AN05.Manifold
abbrev ComplexAtlas := @FourVolumes.AN05.ComplexAtlas.{u}
abbrev ManifoldAnalyticSubset := @FourVolumes.AN05.ManifoldAnalyticSubset.{u}
abbrev chartPredicate := @FourVolumes.AN05.chartPredicate.{u}
abbrev holomorphicPredicate := @FourVolumes.AN05.holomorphicPredicate.{u}
abbrev smoothPredicate := @FourVolumes.AN05.smoothPredicate.{u}
abbrev ManifoldHolomorphicOn := @FourVolumes.AN05.ManifoldHolomorphicOn.{u}
abbrev ManifoldSmoothOn := @FourVolumes.AN05.ManifoldSmoothOn.{u}
abbrev holomorphicSheaf := @FourVolumes.AN05.holomorphicSheaf.{u}
abbrev smoothSheaf := @FourVolumes.AN05.smoothSheaf.{u}
abbrev FunctionRingSheaf := @FourVolumes.AN05.FunctionRingSheaf.{u}
abbrev HolomorphicRingSheaf := @FourVolumes.AN05.HolomorphicRingSheaf.{u}
abbrev SmoothRingSheaf := @FourVolumes.AN05.SmoothRingSheaf.{u}
end FourVolumes.AN05.Manifold
namespace FourVolumes.AN05
variable {n : ℕ}
private def cauchyCoeff (c d : MultiIndex n → ℂ) (a : MultiIndex n) :=
  ∑' p : {p : MultiIndex n × MultiIndex n // p.1 + p.2 = a}, c p.val.1 * d p.val.2

private theorem sumProduct {c d : MultiIndex n → ℂ} {z : Cn n} {x y : ℂ}
    (h : HasSum (fun a => c a * multiPow z a) x)
    (k : HasSum (fun a => d a * multiPow z a) y) :
    HasSum (fun a => cauchyCoeff c d a * multiPow z a) (x*y) := by
  have hc : Summable (fun a => ‖c a * multiPow z a‖) := summable_norm_iff.mpr h.summable
  have hd : Summable (fun a => ‖d a * multiPow z a‖) := summable_norm_iff.mpr k.summable
  have hs := Summable.mul_norm (f := fun a => c a * multiPow z a) (g := fun a => d a * multiPow z a) hc hd
  have hk := h.mul k (summable_norm_iff.mp hs)
  have ht := hk.tsum_fiberwise (fun p => p.1 + p.2)
  refine ht.congr_fun ?_
  intro a
  unfold cauchyCoeff
  rw [← tsum_mul_right]
  apply tsum_congr
  intro p
  have hp : multiPow z a = multiPow z p.val.1 * multiPow z p.val.2 := by
    conv => lhs; rw [← p.property]
    simp [multiPow, pow_add, Finset.prod_mul_distrib]
  rw [hp]
  exact mul_mul_mul_comm _ _ _ _

private theorem normal_iff {c : MultiIndex n → ℂ} (r : Polyradius n) :
    Summable (fun a => ‖c a‖ * radiusPow r a) ↔
    Summable (fun a => c a * multiPow (fun j => (r.val j : ℂ)) a) := by
  rw [← summable_norm_iff (E := ℂ)]
  simp [multiPow, radiusPow, norm_prod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (r.property _)]

private def seriesAt (z : Cn n) (g : Cn n → ℂ) := ∃ r c, HasPolydiscSeries g c z r

private theorem seriesBin {f g : Cn n → ℂ} {z : Cn n}
    (op : ℂ → ℂ → ℂ) (B : (MultiIndex n → ℂ) → (MultiIndex n → ℂ) → MultiIndex n → ℂ)
    (hb : ∀ {c d : MultiIndex n → ℂ} {w : Cn n} {x y : ℂ},
      HasSum (fun a => c a * multiPow w a) x →
      HasSum (fun a => d a * multiPow w a) y →
      HasSum (fun a => B c d a * multiPow w a) (op x y))
    (hf : seriesAt z f) (hg : seriesAt z g) :
    seriesAt z (fun x => op (f x) (g x)) := by
  obtain ⟨r,c,hc,hf⟩ := hf
  obtain ⟨s,d,hd,hg⟩ := hg
  refine ⟨⟨fun j => min (r.val j) (s.val j), fun j => lt_min (r.property j) (s.property j)⟩,
    B c d, ?_, ?_⟩
  · intro t ht
    have h := (normal_iff (c := c) t).mp (hc t fun j => (lt_min_iff.mp (ht j)).1)
    have k := (normal_iff (c := d) t).mp (hd t fun j => (lt_min_iff.mp (ht j)).2)
    exact (normal_iff t).mpr (hb h.hasSum k.hasSum).summable
  · intro w hw
    exact hb (hf w fun j => (lt_min_iff.mp (hw j)).1) (hg w fun j => (lt_min_iff.mp (hw j)).2)

private theorem seriesConst (z : Cn n) (b : ℂ) : seriesAt z (fun _ => b) := by
  classical
  let c : MultiIndex n → ℂ := fun a => if a = 0 then b else 0
  have h (w : Cn n) : HasSum (fun a => c a * multiPow w a) b := by
    refine (hasSum_ite_eq (0 : MultiIndex n) b).congr_fun ?_
    intro a
    by_cases ha : a = 0 <;> simp [c, ha, multiPow]
  exact ⟨⟨fun _ => 1, fun _ => zero_lt_one⟩, c,
    fun t _ => (normal_iff t).mpr (h _).summable, fun w _ => h _⟩

private def seriesRing (z : Cn n) : Subring (Cn n → ℂ) where
  carrier := {g | seriesAt z g}
  zero_mem' := seriesConst z 0
  one_mem' := seriesConst z 1
  add_mem' := by
    intro f g hf hg
    refine seriesBin (· + ·) (· + ·) ?_ hf hg
    intro c d w x y h k
    exact (h.add k).congr_fun fun a => add_mul (c a) (d a) _
  mul_mem' := by
    intro f g hf hg
    exact seriesBin (· * ·) cauchyCoeff (fun h k => sumProduct h k) hf hg
  neg_mem' := by
    intro f hf
    change seriesAt z (-f)
    simpa only [neg_one_mul, Pi.neg_def] using
      (seriesBin (· * ·) cauchyCoeff (fun h k => sumProduct h k) (seriesConst z (-1)) (f := fun _ => -1) (g := f) hf)

private def smoothRing (z : Cn n) : Subring (Cn n → ℂ) where
  carrier := {g | ContDiffAt ℝ ∞ g z}
  zero_mem' := by change ContDiffAt ℝ ∞ (fun _ => (0 : ℂ)) z; exact contDiffAt_const
  one_mem' := by change ContDiffAt ℝ ∞ (fun _ => (1 : ℂ)) z; exact contDiffAt_const
  add_mem' := by simp only [Set.mem_ofPred_eq]; exact fun h k => h.add k
  mul_mem' := by simp only [Set.mem_ofPred_eq]; exact fun h k => h.mul k
  neg_mem' := by simp only [Set.mem_ofPred_eq]; exact fun h => h.neg

variable {X : TopCat.{u}} (A : ComplexAtlas X)
  (R : ∀ n, Cn n → Subring (Cn n → ℂ))

private def localSections := chartPredicate A (fun n g z => g ∈ R n z)

private def sectionRing (U : Opens X) : Subring (U → ℂ) where
  carrier := {f | (localSections A R).pred (U := U) f}
  zero_mem' := fun x n e _ _ => ⟨0, (R n _).zero_mem, ⊤, trivial, fun _ _ => rfl⟩
  one_mem' := fun x n e _ _ => ⟨1, (R n _).one_mem, ⊤, trivial, fun _ _ => rfl⟩
  neg_mem' := by
    intro f h x n e he hx
    obtain ⟨g,hg,V,hv,heq⟩ := h x n e he hx
    exact ⟨-g, (R n _).neg_mem hg, V, hv, fun y hy => congrArg Neg.neg (heq y hy)⟩
  add_mem' := by
    intro f g h k x n e he hx
    obtain ⟨a,ha,V,hv,ea⟩ := h x n e he hx
    obtain ⟨b,hb,W,hw,eb⟩ := k x n e he hx
    exact ⟨a+b, (R n _).add_mem ha hb, V ⊓ W, ⟨hv,hw⟩,
      fun y hy => congrArg₂ (· + ·) (ea y hy.1) (eb y hy.2)⟩
  mul_mem' := by
    intro f g h k x n e he hx
    obtain ⟨a,ha,V,hv,ea⟩ := h x n e he hx
    obtain ⟨b,hb,W,hw,eb⟩ := k x n e he hx
    exact ⟨a*b, (R n _).mul_mem ha hb, V ⊓ W, ⟨hv,hw⟩,
      fun y hy => congrArg₂ (· * ·) (ea y hy.1) (eb y hy.2)⟩

private def sectionPresheaf : X.Presheaf RingCat.{u} where
  obj U := RingCat.of (sectionRing A R U.unop)
  map {U V} i := RingCat.ofHom ({
    toFun := fun f => ⟨fun x => f.val (i.unop x), (localSections A R).res i.unop f.val f.property⟩
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    } : sectionRing A R U.unop →+* sectionRing A R V.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

private def sectionSheaf : Rings X :=
  ⟨sectionPresheaf A R, by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).mpr
    exact TopCat.subpresheafToTypes.isSheaf (localSections A R)⟩

private def presentation : FunctionRingSheaf (localSections A R) where
  ring := sectionSheaf A R
  eval U := (sectionRing A R U).subtype
  inj _ := Subtype.val_injective
  image _U f := ⟨fun ⟨s,h⟩ => h ▸ s.property, fun h => ⟨⟨f,h⟩,rfl⟩⟩
  res _ _ _ := rfl

theorem Manifold.holoRingExists : Expected.holoRingExists.{u} :=
  fun A => ⟨presentation A (fun _ => seriesRing)⟩

theorem Manifold.smoothRingExists : Expected.smoothRingExists.{u} :=
  fun A => ⟨presentation A (fun _ => smoothRing)⟩

end FourVolumes.AN05
