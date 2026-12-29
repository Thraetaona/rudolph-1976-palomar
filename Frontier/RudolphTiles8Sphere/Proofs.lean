module

public import Frontier.RudolphTiles8Sphere.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
open scoped Classical

open Frontier.RudolphSingular
open scoped unitInterval
open Frontier.RudolphTiles8Lift
open scoped OnePoint
namespace Frontier.RudolphTiles8Sphere

def X (t : Δ2) : ℝ := t.val.1
def Y (t : Δ2) : ℝ := t.val.2
def heron (x y : ℝ) := (1-x)*(x-y)*y
def area (t : Δ2) := heron (X t) (Y t)
def Model := {a : Δ2 × ℝ | a.2^2 = area a.1}
abbrev M := ↥Model

theorem nn (t : Δ2) : 0 ≤ area t := by
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr t.val.1.property.2)
    (sub_nonneg.mpr (show Y t ≤ X t from t.property))) t.val.2.property.1

def topFace : Tri M :=
  ⟨fun t => ⟨(t,Real.sqrt (area t)),Real.sq_sqrt (nn t)⟩,by
    unfold area heron X Y; fun_prop⟩

def botFace : Tri M :=
  ⟨fun t => ⟨(t,-Real.sqrt (area t)),(neg_sq _).trans (Real.sq_sqrt (nn t))⟩,by
    unfold area heron X Y; fun_prop⟩

theorem above (u : M) (h : 0 ≤ u.val.2) : u = topFace u.val.1 := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change u.val.2 = Real.sqrt (area u.val.1)
  rw [← u.property,Real.sqrt_sq h]

theorem below (u : M) (h : u.val.2 ≤ 0) : u = botFace u.val.1 := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change u.val.2 = -Real.sqrt (area u.val.1)
  rw [← u.property,Real.sqrt_sq_eq_abs,abs_of_nonpos h,neg_neg]

theorem compactModel : CompactSpace M := by
  let _ : CompactSpace Δ2 := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_snd continuous_fst).isCompact
  have eq : (univ : Set M) = range topFace ∪ range botFace := by
    apply Set.Subset.antisymm _ (subset_univ _)
    intro u _
    rcases le_total 0 u.val.2 with h|h
    · exact Or.inl ⟨_,(above u h).symm⟩
    exact Or.inr ⟨_,(below u h).symm⟩
  rw [← isCompact_univ_iff,eq]
  exact (isCompact_range topFace.continuous).union (isCompact_range botFace.continuous)

def semi (z : ℂ) : ℝ := (‖z‖ + ‖z-1‖ + 1)/2
theorem pos (z : ℂ) : 0 < semi z := by unfold semi; positivity

theorem bounds (z : ℂ) :
    ‖z‖ ≤ semi z ∧ 1 ≤ semi z ∧ semi z - 1 ≤ ‖z‖ := by
  have a := norm_sub_norm_le z 1
  have b := norm_le_norm_add_norm_sub z 1
  have c := norm_sub_le z 1
  rw [norm_one] at a b c
  unfold semi
  exact ⟨by linarith,by linarith,by linarith⟩

theorem repr (z : ℂ) : ‖z‖^2 - ‖z-1‖^2 + 1 = 2*z.re := by
  simp only [Complex.sq_norm,normSq_apply,sub_re,one_re,sub_im,one_im]
  ring

theorem relation (a b r i : ℝ) (h : a^2 - b^2 + 1 = 2*r)
    (k : a^2 = r*r + i*i) :
    i^2 = 4 * ((a+b+1)/2) * ((a+b+1)/2-a) * ((a+b+1)/2-b) * ((a+b+1)/2-1) := by
  linear_combination -k + ((a^2-b^2+1+2*r)/4) * h

theorem normArea (z : ℂ) :
    (z.im/(2*(semi z)^2))^2 = heron (‖z‖/semi z) ((semi z-1)/semi z) := by
  have r := relation ‖z‖ ‖z-1‖ z.re z.im (repr z)
    (by rw [Complex.sq_norm,normSq_apply])
  have ps := pos z
  rw [div_pow,r]
  unfold heron
  field_simp
  unfold semi
  ring

def plane (z : ℂ) : Δ2 :=
  ⟨(⟨‖z‖/semi z,div_nonneg (norm_nonneg _) (pos z).le,(div_le_one (pos z)).mpr (bounds z).1⟩,
     ⟨(semi z-1)/semi z,div_nonneg (sub_nonneg.mpr (bounds z).2.1) (pos z).le,
       (div_le_one (pos z)).mpr (by linarith)⟩),
     div_le_div_of_nonneg_right (bounds z).2.2 (pos z).le⟩

def point (z : ℂ) : M := ⟨(plane z,z.im/(2*(semi z)^2)),normArea z⟩

theorem pointContinuous : Continuous point := by
  have c : Continuous semi := by unfold semi; fun_prop
  have n : ∀ z, semi z ≠ 0 := fun z => (pos z).ne'
  unfold point plane
  fun_prop (disch := intro x; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (n x)))

def recover (x y w : ℝ) : ℂ := ⟨((1+y)*x-2*y)/(1-y)^2, 2*w/(1-y)^2⟩

theorem left (z : ℂ) :
    recover (X (point z).val.1) (Y (point z).val.1) (point z).val.2 = z := by
  let a := ‖z‖
  let b := ‖z-1‖
  let s := semi z
  have ps : 0 < s := pos z
  have nr : 1 - (s-1)/s = 1/s := by field_simp; ring
  have e : 2*z.re = a^2 - b^2 + 1 := (repr z).symm
  change recover (a/s) ((s-1)/s) (z.im/(2*s^2)) = z
  apply Complex.ext
  · change ((1+(s-1)/s)*(a/s)-2*((s-1)/s))/(1-(s-1)/s)^2 = z.re
    rw [nr]
    field_simp
    have es : s = (a+b+1)/2 := rfl
    rw [es]
    linarith
  change 2*(z.im/(2*s^2))/(1-(s-1)/s)^2 = z.im
  rw [nr]
  field_simp


theorem lengths (x y w : ℝ) (hy : y < 1) (hx : 0 ≤ x) (hx' : x ≤ 1+y)
    (hw : w^2 = heron x y) :
    ‖recover x y w‖ = x/(1-y) ∧ ‖recover x y w - 1‖ = (1+y-x)/(1-y) := by
  have c : 0 < 1-y := sub_pos.mpr hy
  have b := sub_nonneg.mpr hx'
  unfold heron at hw
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm,normSq_apply]
    simp only [recover]
    field_simp
    linear_combination 4 * hw
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm,normSq_apply]
  simp only [recover,sub_re,one_re,sub_im,one_im,sub_zero]
  field_simp
  linear_combination 4 * hw

theorem deltaExt {t u : Δ2} (a : X t = X u) (b : Y t = Y u) : t = u :=
  Subtype.ext (Prod.ext (Subtype.ext a) (Subtype.ext b))

theorem right (m : M) (h : Y m.val.1 < 1) :
    point (recover (X m.val.1) (Y m.val.1) m.val.2) = m := by
  let x := X m.val.1
  let y := Y m.val.1
  let w := m.val.2
  let z := recover x y w
  have a : x ≤ 1 := m.val.1.val.1.property.2
  have b : 0 ≤ y := m.val.1.val.2.property.1
  have c : 0 < 1-y := sub_pos.mpr h
  obtain ⟨l,r⟩ := lengths x y w h m.val.1.val.1.property.1 (by linarith) m.property
  have s : semi z = 1/(1-y) := by rw [semi,show z = _ from rfl,l,r];field_simp;ring
  refine Subtype.ext (Prod.ext (deltaExt ?_ ?_) ?_)
  · change ‖z‖/semi z = x
    rw [s,l]
    field_simp
  · change (semi z-1)/semi z = y
    rw [s]
    field_simp
    ring
  change z.im/(2*semi z^2) = w
  rw [s]
  change (2*w/(1-y)^2)/(2*(1/(1-y))^2) = w
  field_simp

theorem ypoint (z : ℂ) : Y (point z).val.1 < 1 :=
  (div_lt_one (pos z)).mpr (by linarith)

theorem emb : IsEmbedding point := by
  let L := {m : M | Y m.val.1 < 1}
  let g : ℂ → ↥L := fun z => ⟨point z,ypoint z⟩
  let k : ↥L → ℂ := fun m => recover (X m.val.val.1) (Y m.val.val.1) m.val.val.2
  have n (m : ↥L) : (1-Y m.val.val.1)^2 ≠ 0 :=
    pow_ne_zero _ (sub_pos.mpr m.property).ne'
  have ck : Continuous k := by
    have c : Continuous fun m : ↥L => X m.val.val.1 := by unfold X; fun_prop
    have u : Continuous fun m : ↥L => Y m.val.val.1 := by unfold Y; fun_prop
    have cr : Continuous fun m => (k m).re := by
      simp only [k,recover]
      exact Continuous.div₀ (by fun_prop) (by fun_prop) n
    have ci : Continuous fun m => (k m).im := by
      simp only [k,recover]
      exact Continuous.div₀ (by fun_prop) (by fun_prop) n
    have eq : k = fun m => ((k m).re:ℂ) + (k m).im * Complex.I :=
      funext fun m => (re_add_im (k m)).symm
    rw [eq]
    fun_prop
  have cg : Continuous g := pointContinuous.subtype_mk _
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_leftInverse (f := k)
    (g := g) left ck cg)

def pole : M := topFace infV

theorem poleEq (m : M) (h : Y m.val.1 = 1) : m = pole := by
  have le : Y m.val.1 ≤ X m.val.1 := m.val.1.property
  have rb : X m.val.1 ≤ 1 := m.val.1.val.1.property.2
  have e : m.val.1 = infV := deltaExt (show X m.val.1 = 1 by linarith) h
  have z : 0 ≤ m.val.2 := by
    have eq : m.val.2^2 = area m.val.1 := m.property
    rw [e] at eq
    norm_num [infV,area,heron,X,Y] at eq
    linarith
  exact (above m z).trans (congrArg topFace e)

theorem ran : range point = {pole}ᶜ := by
  ext m
  constructor
  · rintro ⟨z,rfl⟩ e
    change point z = pole at e
    have h := ypoint z
    rw [e] at h
    exact lt_irrefl (1:ℝ) h
  intro h
  exact ⟨_,right m (lt_of_le_of_ne m.val.1.val.2.property.2
    fun e => h (poleEq m e))⟩


theorem meet (t : Δ2) :
    topFace t = botFace t ↔ Y t = 0 ∨ X t = 1 ∨ X t = Y t := by
  have hz : topFace t = botFace t ↔ area t = 0 := by
    constructor
    · intro he
      have q : Real.sqrt (area t) = -Real.sqrt (area t) :=
        congrArg (fun x : M => x.val.2) he
      have s := Real.sq_sqrt (nn t)
      rw [show Real.sqrt (area t) = 0 by linarith] at s
      linarith
    intro he
    refine Subtype.ext (Prod.ext rfl ?_)
    change Real.sqrt (area t) = -Real.sqrt (area t)
    rw [he,Real.sqrt_zero,neg_zero]
  rw [hz,area,heron,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  constructor
  · rintro ((h|h)|h)
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)
    exact Or.inl h
  rintro (h|h|h)
  · exact Or.inr h
  · exact Or.inl (Or.inl h.symm)
  exact Or.inl (Or.inr h)

theorem sphere : Sphere_Stmt := by
  let _ := compactModel
  let F := OnePoint.equivOfIsEmbeddingOfRangeEq pole point emb ran
  have fz (z : ℂ) : F z = point z :=
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _ _
  have fp : F ∞ = pole := OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty _ _ _ _
  let d : Tri R := ⟨fun t => F.symm (topFace t),F.symm.continuous.comp topFace.continuous⟩
  let e : Tri R := ⟨fun t => F.symm (botFace t),F.symm.continuous.comp botFace.continuous⟩
  let h : C(R,Δ2) := ⟨fun z => (F z).val.1,by fun_prop⟩
  have hd (t) : F (d t) = topFace t := F.apply_symm_apply _
  have he (t) : F (e t) = botFace t := F.apply_symm_apply _
  have dh (t) : h (d t) = t := congrArg (fun a : M => a.val.1) (hd t)
  have eh (t) : h (e t) = t := congrArg (fun a : M => a.val.1) (he t)
  have h0 : h ((0:ℂ):R) = zeroV := by
    change (F ((0:ℂ):R)).val.1 = _
    rw [fz]
    apply deltaExt <;> norm_num [X,Y,point,plane,semi,zeroV]
  have h1 : h ((1:ℂ):R) = oneV := by
    change (F ((1:ℂ):R)).val.1 = _
    rw [fz]
    apply deltaExt <;> norm_num [X,Y,point,plane,semi,oneV]
  have hi : h ∞ = infV := congrArg (fun a : M => a.val.1) fp
  have reg (x : R) (r : regular (h x)) : x ∈ ordinary := by
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      rw [h0] at r
      exact lt_irrefl (0:ℝ) r.1
    · rintro rfl
      rw [h1] at r
      norm_num [regular,oneV] at r
    rintro rfl
    rw [hi] at r
    exact lt_irrefl (1:ℝ) r.2.1
  have eq (t) : d t = e t ↔ Y t = 0 ∨ X t = 1 ∨ X t = Y t := by
    rw [← meet,← hd,← he,F.injective.eq_iff]
  refine ⟨d,e,h,⟨dh,eh,?_,fun t => (eq t).mp⟩,?_,?_,?_,
    fun t ht => reg _ (by rw [dh];exact ht),fun t ht => reg _ (by rw [eh];exact ht),
    h0,h1,hi,?_,?_⟩
  · intro x
    rcases le_total 0 (F x).val.2 with a|a
    · exact Or.inl (F.injective ((above _ a).trans (hd (h x)).symm))
    exact Or.inr (F.injective ((below _ a).trans (he (h x)).symm))
  · exact ContinuousMap.ext fun t => ((eq ⟨(t,0),bot_le⟩).mpr (Or.inl rfl)).symm
  · exact ContinuousMap.ext fun t => ((eq ⟨(1,t),le_top⟩).mpr (Or.inr (Or.inl rfl))).symm
  · exact ContinuousMap.ext fun t => ((eq ⟨(t,t),le_rfl⟩).mpr (Or.inr (Or.inr rfl))).symm
  · intro z hz
    apply F.injective
    rw [hd]
    apply above
    rw [fz]
    exact div_nonneg hz (by positivity)
  intro z hz
  apply F.injective
  rw [he]
  apply below
  rw [fz]
  exact div_nonpos_of_nonpos_of_nonneg hz (by positivity)

end Frontier.RudolphTiles8Sphere
end
